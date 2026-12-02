import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_123943__k12.CertificateKernel
open Prod (fst snd)
open Or (inl inr)
lemma _bAt {a b:Bool}:(a&&b)=true↔a=true∧b=true:=Bool.and_eq_true_iff
lemma _bOt {a b:Bool}:(a||b)=true↔a=true∨b=true:=Bool.or_eq_true_iff
lemma _bFt:(false=true)=False:=Bool.false_eq_true
lemma _bCt {α:Sort _} (a b:α):cond true a b=a:=rfl
lemma _bCf {α:Sort _} (a b:α):cond false a b=b:=rfl
lemma _bNt:(!true)=false:=rfl
lemma _bNf:(!false)=true:=rfl
lemma _bFo {b:Bool}:(false||b)=b:=rfl
lemma _bOf {b:Bool}:(b||false)=b:=Bool.or_false b
lemma _bTa {b:Bool}:(true&&b)=b:=rfl
lemma _bAf {b:Bool}:(b&&false)=false:=Bool.and_false b
noncomputable def _bNc {α:Sort _} {a b:Bool} (h:a=b):Bool.noConfusionType α a b:=Bool.noConfusion h
lemma _dF {p:Prop} [Decidable p]:decide p=false↔¬p:=decide_eq_false_iff_not
lemma _dT {p:Prop} [Decidable p]:(decide p=true)=p:=decide_eq_true_eq
lemma _t2p {n k:Nat}:(2 ^ n - 1).testBit k=decide (k < n):=Nat.testBit_two_pow_sub_one n k
lemma _ta (a b k:Nat):(a&&&b).testBit k=(a.testBit k&&b.testBit k):=Nat.testBit_and a b k
lemma _to (a b k:Nat):(a|||b).testBit k=(a.testBit k||b.testBit k):=Nat.testBit_or a b k
lemma _tx (a b k:Nat):(a^^^b).testBit k=(a.testBit k ^^ b.testBit k):=Nat.testBit_xor a b k
lemma _gDe {α:Type _} {l:List α} {i:Nat} {d:α}:l.getD i d=(l[i]?).getD d:=List.getD_eq_getElem?_getD
lemma _gEl {α:Type _} {l:List α} {i:Nat} (h:i < l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma _mCo {α:Type _} {a:α} (b:α) {l:List α} (h:a ∈ l):a ∈ b :: l:=List.mem_cons_of_mem b h
lemma _mCs {α:Type _} {a:α} {l:List α}:a ∈ a :: l:=List.mem_cons_self
lemma _mTf {α:Type _} [DecidableEq α] {a:α} {l:List α}:a ∈ l.toFinset↔a ∈ l:=List.mem_toFinset
lemma _cNd {α:Type _} [DecidableEq α] {l:List α} (h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma _fMi {α:Type _} [DecidableEq α] {a b:α} {s:Finset α}:a ∈ insert b s↔a=b∨a ∈ s:=Finset.mem_insert
lemma _mFl {α:Type _} {p:α → Bool} {a:α} {l:List α}:a ∈ l.filter p↔a ∈ l∧p a=true:=List.mem_filter
lemma _mMp {α β:Type _} {f:α → β} {b:β} {l:List α}:b ∈ l.map f↔∃ a ∈ l,f a=b:=List.mem_map
lemma _nCs {α:Type _} {a:α} {l:List α}:(a :: l).Nodup↔a ∉ l∧l.Nodup:=List.nodup_cons
lemma _bNe {b:Bool}:((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma _nEq {a b:Nat}:(Nat.beq a b=true)=(a=b):=Nat.beq_eq
lemma _nLt {a b:Nat}:(Nat.blt a b=true)=(a < b):=Nat.blt_eq
lemma _nLe {a b:Nat}:(Nat.ble a b=true)=(a ≤ b):=Nat.ble_eq
lemma _dTt {p:Prop} [Decidable p] (h:p):decide p=true:=decide_eq_true h
lemma _dFf {p:Prop} [Decidable p] (h:¬p):decide p=false:=decide_eq_false h
lemma _fMo {α:Type _} [DecidableEq α] {a b:α} {s:Finset α} (h:a ∈ s):a ∈ insert b s:=Finset.mem_insert_of_mem h
lemma _fMs {α:Type _} [DecidableEq α] (a:α) (s:Finset α):a ∈ insert a s:=Finset.mem_insert_self a s
lemma _tLt {x k:Nat} (h:x < 2 ^ k):x.testBit k=false:=Nat.testBit_lt_two_pow h
lemma _nTb {x y:Nat} (h:∀ i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma _lLe {a b c:Nat} (h1:a < b) (h2:b ≤ c):a < c:=Nat.lt_of_lt_of_le h1 h2
lemma _bEf {b:Bool}:b=false↔¬b=true:=Bool.eq_false_iff
lemma _fCn {α:Type _} [DecidableEq α] {a:α} {s:Finset α} (h:a ∉ s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma _mCn {α:Type _} {a b:α} {l:List α}:a ∈ b :: l↔a=b∨a ∈ l:=List.mem_cons
lemma _pLp {n i j:Nat} (h1:0 < n) (h2:i ≤ j):n ^ i ≤ n ^ j:=Nat.pow_le_pow_right h1 h2
lemma _fCl {α:Type _} [DecidableEq α] (a:α) (s:Finset α):(insert a s).card ≤ s.card+1:=Finset.card_insert_le a s
lemma _lMc {α β:Type _} {f:α → β} {a:α} {l:List α}:(a :: l).map f=f a :: l.map f:=List.map_cons
lemma _fIe {α:Type _} [DecidableEq α] {a:α} {s:Finset α} (h:a ∈ s):insert a s=s:=Finset.insert_eq_of_mem h
lemma _tSl {x n i:Nat}:(x<<<n).testBit i=(decide (i ≥ n)&&x.testBit (i - n)):=Nat.testBit_shiftLeft x
lemma _tSr {x n i:Nat}:(x>>>n).testBit i=x.testBit (n+i):=Nat.testBit_shiftRight x
lemma _sLe {x n:Nat}:x<<<n=x*2 ^ n:=Nat.shiftLeft_eq x n
lemma _mEr {α:Type _} [BEq α] [LawfulBEq α] {a b:α} {l:List α} (h:a≠b):a ∈ l.erase b↔a ∈ l:=List.mem_erase_of_ne h
lemma _lPm {α:Type _} {a:α} {l:List α} (h:a ∈ l):0 < l.length:=List.length_pos_of_mem h
lemma _mMm {α β:Type _} {f:α → β} {a:α} {l:List α} (h:a ∈ l):f a ∈ l.map f:=List.mem_map_of_mem h
lemma _fIs {α:Type _} [DecidableEq α] (a:α) {s t:Finset α} (h:s ⊆ t):insert a s ⊆ insert a t:=Finset.insert_subset_insert a h
lemma _bFa {b:Bool}:(false&&b)=false:=rfl
lemma _eCn {α:Type _} [BEq α] {a b:α} {l:List α}:(a :: l).erase b=if a == b then l else a :: l.erase b:=List.erase_cons
lemma _fCt {α:Type _} {p:α → Bool} {a:α} {l:List α}:(a :: l).filter p=if p a then a :: l.filter p else l.filter p:=List.filter_cons
lemma _gEm {α:Type _} {l:List α} {i:Nat} (h:i < l.length):l[i] ∈ l:=List.getElem_mem h
lemma _mAp {α:Type _} {a:α} {l1 l2:List α}:a ∈ l1 ++ l2↔a ∈ l1∨a ∈ l2:=List.mem_append
lemma _zLs (n:Nat):0 < n+1:=Nat.zero_lt_succ n
lemma _sLs {a b:Nat} (h:a < b):a+1 < b+1:=Nat.succ_lt_succ h
lemma _zLe (n:Nat):0 ≤ n:=Nat.zero_le n
lemma _oSi {α:Type _} {a b:α}:(some a=some b)=(a=b):=Option.some.injEq a b
lemma _pMi {α β:Type _} {a c:α} {b d:β}:((a,b)=(c,d))=(a=c∧b=d):=Prod.mk.injEq a b c d
def vM (gv width qay:Nat):Nat :=
 (gv>>>(width*qay))&&&((1<<<width) - 1)
def treeBlock (uZ count:Nat) (check:Nat → Bool):Bool :=
 (Nat.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
  (fun _ uJ i => check i&&uJ (i+1)) count) uZ
lemma zj {uZ count i:Nat} {check:Nat → Bool} (h:treeBlock uZ count check=true) (lo:uZ ≤ i) (hi:i < uZ+count):check i=true:=by
 induction count generalizing uZ with
 | zero => omega
 | succ count ih =>
  change (check uZ&&treeBlock (uZ+1) count check)=true at h
  rcases _bAt.mp h with ⟨gP,uL⟩
  by_cases eq:i=uZ
  · simpa [eq] using gP
  · exact ih uL (by omega) (by omega)
lemma treeBlock_merge {uZ left right:Nat} {check:Nat → Bool} (a:treeBlock uZ left check=true) (b:treeBlock (uZ+left) right check=true):treeBlock uZ (left+right) check=true:=by
 induction left generalizing uZ with
 | zero => simpa using b
 | succ left ih =>
  rw [Nat.succ_add];change (check uZ&&treeBlock (uZ+1) (left+right) check)=true;change (check uZ&&treeBlock (uZ+1) left check)=true at a
  rcases _bAt.mp a with ⟨gP,uL⟩
  exact _bAt.mpr ⟨gP,ih uL (by
   simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b)⟩
abbrev qa:=Nat
abbrev qA:=Nat × List qa × List (qa × qa × qa)
def qz (base:List qa) (u5:Nat):List qa :=
 List.rec (motive:=fun _ => Nat → List qa) (fun _ => [])
  (fun word _ uJ bits =>
   let uN:=uJ (bits>>>1)
   if bits&&&1 == 0 then uN else word :: uN) base u5
def zE (base:List qa) (fuel u5:Nat):qA :=
 (fuel,qz base u5,[])
def ql (w:qa) (ws:List qa):List qa :=
 List.rec [w] (fun a uN uJ => if w ≤ a then w :: a :: uN else a :: uJ) ws
def q4 (mask u5:Nat) (yf:qA):Option qA :=
 let (fuel,ws,history):=yf
 let uI:=u5 % 4
 let op:=(u5 / 4) % 3
 let a:=u5 / (4*3*64)
 let b:=(u5 / (4*3)) % 64
 if fuel == 0||b ≥ ws.length||(if op == 2 then a != b||uI ≥ 2 else a ≥ b) then none
 else
  let x:=ws.getD a 0
  let y:=ws.getD b 0
  let w:=if op == 0 then x&&&y else if op == 1 then x|||y else mask^^^x
  if w == 0||w == mask||ws.contains w then none
  else
   let uL:=if uI.testBit 0 then ws else ws.erase x
   let uL:=if op == 2||uI.testBit 1 then uL else uL.erase y
   some (fuel - 1,ql w uL,(w,x,y) :: history)
def q9 (a b op uI:Nat):Nat:=((a*64+b)*3+op)*4+uI
abbrev Bound:=Nat × List qa × Nat × qa
def qp (mask word:Nat):Bool :=
 let v:=word&&&mask
 v == 0||v == mask
def qq (mask:Nat) (fX:List qa):Nat :=
 List.rec 0 (fun word _ count => if qp mask word then count+1 else count) fX
def vP (mask:Nat) (uH:List qa) (w:qa):Bool :=
 w == 0||w == mask||uH.contains w
def qi (mask:Nat) (uH:List qa) (word:qa):Prop :=
 word=0∨word=mask∨word ∈ uH
def q0 (mask:Nat) (uH:List qa) (out:qa):Prop :=
 (∃ a,qi mask uH a∧out=mask^^^a) ∨
 (∃ a b,qi mask uH a∧qi mask uH b ∧ (out=a&&&b∨out=a|||b))
def qB (mask:Nat) (roots:List qa):List qa → Prop
 | [] => True
 | w :: ws => q0 mask roots w∧qB mask (w :: roots) ws
def Lower (mask:Nat) (roots:List qa) (uO:qa) (minimum:Nat):Prop :=
 ∀ u7,qB mask roots u7 →
  qi mask (u7 ++ roots) uO → minimum ≤ u7.length
def zC (bounds:List Bound):Prop :=
 ∀ yh ∈ bounds,Lower yh.1 yh.2.1 yh.2.2.2 yh.2.2.1
lemma uw (mask:Nat) (word:qa):word&&&mask&&&mask=word&&&mask:=by
 simp
lemma jo {mask cut:Nat} (fj:mask&&&cut=cut) {roots:List qa} {out:qa} (gate:q0 mask roots out):q0 cut (roots.map (·&&&cut)) (out&&&cut):=by
 have av {word:qa} (ha:qi mask roots word) :
  qi cut (roots.map (·&&&cut)) (word&&&cut):=by
  rcases ha with rfl | rfl | hm
  · exact inl (by simp)
  · exact inr (inl fj)
  · exact inr (inr (_mMm hm))
 rcases gate with ⟨a,ha,rfl⟩ | ⟨a,b,ha,hb,eq | eq⟩
 · refine inl ⟨a&&&cut,av ha,?_⟩
   apply _nTb;intro i;have qaz:=congrArg (fun n:Nat => n.testBit i) fj
   simp only [_ta,_tx] at qaz ⊢
   cases h:cut.testBit i
   · simp
   · simp [h] at qaz
     simp [qaz]
 · subst out
   refine inr ⟨a&&&cut,b&&&cut,av ha,av hb,inl ?_⟩
   apply _nTb;intro i;simp only [_ta]
   cases cut.testBit i <;> simp
 · subst out
   refine inr ⟨a&&&cut,b&&&cut,av ha,av hb,inr ?_⟩
   apply _nTb;intro i;simp only [_ta,_to]
   cases cut.testBit i <;> simp
lemma zg {mask:Nat} {fe big:List qa} {w:qa} (sub:∀ x ∈ fe,qi mask big x) (av:qi mask fe w):qi mask big w:=by
 rcases av with rfl | rfl | h
 · exact inl rfl
 · exact inr (inl rfl)
 · exact sub w h
lemma kF {mask:Nat} {fe big:List qa} {out:qa} (sub:∀ x ∈ fe,qi mask big x) (gate:q0 mask fe out):q0 mask big out:=by
 rcases gate with ⟨a,ha,rfl⟩ | ⟨a,b,ha,hb,eq⟩
 · exact inl ⟨a,zg sub ha,rfl⟩
 · exact inr ⟨a,b,zg sub ha,zg sub hb,eq⟩
def zy (i j:Nat) (word:qa):Prop :=
 word.testBit i=word.testBit j
lemma jW {m n:Nat} (f:qa → qa) (zero:f 0=0) (ones:f m=n) (invert:∀ a,f (m^^^a)=n^^^f a) (meet:∀ a b,f (a&&&b)=f a&&&f b) (join:∀ a b,f (a|||b)=f a|||f b) {roots:List qa} {uH:List qa} (ya:∀ v ∈ roots,qi n uH (f v)) {u7:List qa} (h:qB m roots u7):qB n uH (u7.map f):=by
 have av {uH roots:List qa} {v:qa}
  (src:∀ v ∈ roots,qi n uH (f v))
  (h:qi m roots v):qi n uH (f v):=by
  rcases h with rfl | rfl | hv
  · exact inl zero
  · exact inr (inl ones)
  · exact src _ hv
 induction u7 generalizing roots uH with
 | nil => trivial
 | cons v vs ih =>
  refine ⟨?_,ih ?_ h.2⟩
  · rcases h.1 with ⟨a,ha,eq⟩ | ⟨a,b,ha,hb,eq | eq⟩
    · exact inl ⟨f a,av ya ha,eq▸invert a⟩
    · exact inr ⟨f a,f b,av ya ha,av ya hb,inl (eq▸meet a b)⟩
    · exact inr ⟨f a,f b,av ya ha,av ya hb,inr (eq▸join a b)⟩
  · intro w hw
    rcases _mCn.mp hw with rfl | hw
    · exact inr (inr _mCs)
    · exact zg (fun x hx => inr (inr (_mCo _ hx))) (ya _ hw)
lemma kY {m n:Nat} (f:qa → qa) (zero:f 0=0) (ones:f m=n) (invert:∀ a,f (m^^^a)=n^^^f a) (meet:∀ a b,f (a&&&b)=f a&&&f b) (join:∀ a b,f (a|||b)=f a|||f b) {roots uH:List qa} {goal:qa} {minimum:Nat} (ya:∀ v ∈ roots,qi n uH (f v)) (yh:Lower n uH (f goal) minimum):Lower m roots goal minimum:=by
 intro u7 build hit
 suffices qi n (u7.map f ++ uH) (f goal) by
  simpa using yh (u7.map f) (jW f zero ones invert meet join ya build) this
 rcases hit with rfl | rfl | mem
 · exact inl zero
 · exact inr (inl ones)
 · rcases _mAp.mp mem with hv | hr
   · exact inr (inr (List.mem_append_left _ (_mMm hv)))
   · exact zg (fun w hw => inr (inr (List.mem_append_right _ hw))) (ya _ hr)
lemma jD {mask:Nat} {fe big u7:List qa} (ya:∀ w ∈ fe,qi mask big w) (build:qB mask fe u7):qB mask big u7:=by
 induction u7 generalizing fe big with
 | nil => trivial
 | cons v vs ih =>
  refine ⟨kF ya build.1,ih ?_ build.2⟩
  intro w hw
  rcases _mCn.mp hw with rfl | hw
  · exact inr (inr _mCs)
  · exact zg (fun x hx => inr (inr (_mCo _ hx))) (ya _ hw)
lemma lowerWeaken {mask goal minimum:Nat} {old new:List qa} (lower:Lower mask old goal minimum) (ya:∀ w ∈ new,qi mask old w):Lower mask new goal minimum:=by
 apply kY id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ya
 exact lower
def qs (mask word:qa):Prop:=word≠0∧word≠mask
def qe (isOr:Bool) (a b:qa):qa :=
 if isOr then a|||b else a&&&b
lemma vb (d:Bool) (a b:qa):qe d a b=qe d b a:=by
 cases d <;> simp [qe,Nat.land_comm,Nat.lor_comm]
variable {mask:Nat} {uO:qa}
def LiveWord (mask:Nat) (uO:qa):Nat → Nat → Finset (qa) → Prop
 | 0,t,S => t=0∧S={uO}∧qs mask uO
 | k+1,t,S =>
  (∃ (u:Nat) (U:Finset (qa)) (a:qa),t=u+1∧S=insert a U∧qs mask a ∧ (mask^^^a) ∉ insert a U∧LiveWord mask uO k u (insert ((mask^^^a)) U)) ∨
  (∃ (U:Finset (qa)) (a b:qa) (d:Bool),S=insert a (insert b U)∧qs mask a∧qs mask b∧a≠b ∧ qe d a b ∉ insert a (insert b U)∧LiveWord mask uO k t (insert (qe d a b) U))
lemma LiveWord.stop {uO:qa} (hp:qs mask uO):LiveWord mask uO 0 0 {uO}:=⟨rfl,rfl,hp⟩
lemma LiveWord.unary {uO:qa} {k t:Nat} {U:Finset (qa)} {a:qa} (ha:qs mask a) (yB:(mask^^^a) ∉ insert a U) (uN:LiveWord mask uO k t (insert ((mask^^^a)) U)):LiveWord mask uO (k+1) (t+1) (insert a U) :=
 inl ⟨t,U,a,rfl,rfl,ha,yB,uN⟩
lemma LiveWord.binary {uO:qa} {k t:Nat} {U:Finset (qa)} {a b:qa} {d:Bool} (ha:qs mask a) (hb:qs mask b) (hab:a≠b) (yB:qe d a b ∉ insert a (insert b U)) (uN:LiveWord mask uO k t (insert (qe d a b) U)):LiveWord mask uO (k+1) t (insert a (insert b U)) :=
 inr ⟨U,a,b,d,rfl,ha,hb,hab,yB,uN⟩
lemma LiveWord.ind {uO:qa} {motive:∀ (k t:Nat) (S:Finset (qa)),LiveWord mask uO k t S → Prop} (stop:∀ (hp:qs mask uO),motive 0 0 {uO} (LiveWord.stop hp)) (unary:∀ {k t:Nat} {U:Finset (qa)} {a:qa} (ha:qs mask a) (yB:(mask^^^a) ∉ insert a U) (uN:LiveWord mask uO k t (insert ((mask^^^a)) U)),motive k t (insert ((mask^^^a)) U) uN → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha yB uN)) (binary:∀ {k t:Nat} {U:Finset (qa)} {a b:qa} {d:Bool} (ha:qs mask a) (hb:qs mask b) (hab:a≠b) (yB:qe d a b ∉ insert a (insert b U)) (uN:LiveWord mask uO k t (insert (qe d a b) U)),motive k t (insert (qe d a b) U) uN → motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab yB uN)) {k t:Nat} {S:Finset (qa)} (h:LiveWord mask uO k t S):motive k t S h:=by
 induction k generalizing t S with
 | zero =>
  obtain ⟨rfl,rfl,hp⟩:=h;exact stop hp
 | succ k ih =>
  rcases h with ⟨u,U,a,rfl,rfl,ha,hf,uN⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,uN⟩
  · exact unary ha hf uN (ih uN)
  · exact binary ha hb hab hf uN (ih uN)
lemma vK {k t S} (h:LiveWord mask uO k t S):∀ a ∈ S,qs mask a:=by
 induction h using LiveWord.ind with
 | stop hp => simpa using hp
 | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (_fMo h))
 | binary ha hb hab hf _ ih =>
  simp only [Finset.forall_mem_insert];exact ⟨ha,hb,fun a h => ih a (_fMo h)⟩
lemma zi {k t S} (h:LiveWord mask uO k t S):t ≤ k∧S.card+t ≤ k+1:=by
 induction h using LiveWord.ind with
 | stop hp => simp
 | @unary k t U a ha hf _ ih =>
  have hu:(mask^^^a) ∉ U:=fun hm => hf (_fMo hm)
  rw [_fCn hu] at ih;have hc:=_fCl a U;exact ⟨by omega,by omega⟩
 | @binary k t U a b d ha hb hab hf _ ih =>
  have hu:qe d a b ∉ U:=fun hm => hf (_fMo (_fMo hm))
  rw [_fCn hu] at ih;have h1:=_fCl (a:=a) (s:=insert b U);have h2:=_fCl (a:=b) (s:=U);exact ⟨by omega,by omega⟩
def qD (mask:Nat) (ws:List qa) (w:qa):Prop :=
 w ∈ ws∨¬qs mask w
def ko (mask:Nat) (ws:List qa) (w:qa):Prop :=
 (∃ a ∈ ws,qs mask a∧w=mask^^^a) ∨
 ∃ d a b,a ∈ ws∧b ∈ ws∧qs mask a∧qs mask b ∧
  a≠b∧w=qe d a b
lemma jQ {w:List (qa)} {z:qa} {k t S} (h:LiveWord mask uO k t S) (hz:qD mask w z∨ko mask w z) (sub:∀ a ∈ S,a ∈ w++[z]):∃ k' t' S',k' ≤ k+1∧LiveWord mask uO k' t' S'∧∀ a ∈ S',a ∈ w:=by
 by_cases hm:z ∈ S
 · by_cases hw:z ∈ w
   · refine ⟨k,t,S,by omega,h,?_⟩
     intro a ha;have hu:a ∈ w∨a=z:=by simpa using sub a ha
     rcases hu with hu | rfl
     · exact hu
     · exact hw
   · have hp:=vK h z hm
     rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
     · exact False.elim ((hr.resolve_left hw) hp)
     · subst z
       let U:=S.erase ((mask^^^a));have ht:LiveWord mask uO k t (insert ((mask^^^a)) U):=by simpa [U,Finset.insert_erase hm] using h
       have hu:∀ v ∈ U,v ∈ w:=by
        intro v hv;obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv;simpa [hne] using sub v hm
       have hf:(mask^^^a) ∉ insert a U:=by
        intro hh
        rcases _fMi.mp hh with eq | u
        · exact hw (eq.symm▸ha)
        · exact hw (hu _ u)
       exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
     · subst z
       let U:=S.erase (qe d a b);have ht:LiveWord mask uO k t (insert (qe d a b) U):=by simpa [U,Finset.insert_erase hm] using h
       have hu:∀ v ∈ U,v ∈ w:=by
        intro v hv;obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv;simpa [hne] using sub v hm
       have hf:qe d a b ∉ insert a (insert b U):=by
        intro hh
        rcases _fMi.mp hh with eq | u
        · exact hw (eq.symm▸ha)
        rcases _fMi.mp u with eq | u
        · exact hw (eq.symm▸hb)
        · exact hw (hu _ u)
       exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
 · refine ⟨k,t,S,by omega,h,?_⟩
   intro a ha;have hn:a≠z:=fun hh => hm (hh▸ha)
   simpa [hn] using sub a ha
def qE (mask word:Nat):Prop:=word&&&mask=word
lemma zt {uH:List qa} {word:qa} (all:∀ w ∈ uH,qE mask w) (aw:qi mask uH word):qE mask word:=by
 rcases aw with rfl | rfl | hw
 · simp [qE]
 · simp [qE]
 · exact all _ hw
lemma uq {uH:List qa} {out:qa} (all:∀ w ∈ uH,qE mask w) (g:q0 mask uH out):qE mask out:=by
 rcases g with ⟨a,ha,rfl⟩ | ⟨a,b,ha,hb,ea | ea⟩
 · have h:=jo (mask:=mask) (cut:=mask) (by simp)
    (roots:=uH) (out:=mask^^^a) (inl ⟨a,ha,rfl⟩)
   have ma:=zt all ha;unfold qE at ma ⊢;apply _nTb;intro i;have bit:=congrArg (fun n:Nat => n.testBit i) ma
   simp only [_ta,_tx] at bit ⊢
   cases hm:mask.testBit i <;> simp_all
 · subst out
   have ma:=zt all ha;have mb:=zt all hb;simp only [qE] at ma mb ⊢;rw [Nat.land_assoc,mb]
 · subst out
   have ma:=zt all ha;have mb:=zt all hb;unfold qE at ma mb ⊢;apply _nTb;intro i;have qdk:=congrArg (fun n:Nat => n.testBit i) ma
   have qdl:=congrArg (fun n:Nat => n.testBit i) mb
   simp only [_ta,_to] at qdk qdl ⊢
   cases hm:mask.testBit i <;> simp_all
def uD (mask:Nat) (uH:List qa) (out:qa):Prop :=
 ∃ d a b,a ∈ uH∧b ∈ uH∧qs mask a∧qs mask b ∧
  a≠b∧out=qe d a b
lemma kr {uH:List qa} (all:∀ w ∈ uH,qE mask w) (d:Bool) {a b:qa} (ha:qi mask uH a) (hb:qi mask uH b):qD mask uH (qe d a b)∨uD mask uH (qe d a b):=by
 have c0:qD mask uH 0:=inr fun h => h.1 rfl
 have cm:qD mask uH mask:=inr fun h => h.2 rfl
 have classify {w:qa} (hw:qi mask uH w) :
  w=0∨w=mask∨w ∈ uH∧qs mask w:=by
  by_cases zh:w=0
  · exact inl zh
  by_cases mh:w=mask
  · exact inr (inl mh)
  exact inr (inr ⟨(hw.resolve_left zh).resolve_left mh,zh,mh⟩)
 have ma:a&&&mask=a:=zt all ha
 have mb:b&&&mask=b:=zt all hb
 have qdm:a|||mask=mask:=by
  apply _nTb;intro i;have h:=congrArg (fun n:Nat => n.testBit i) ma
  simp only [_ta,_to] at h ⊢
  cases hm:mask.testBit i <;> simp_all
 have qdn:b|||mask=mask:=by
  apply _nTb;intro i;have h:=congrArg (fun n:Nat => n.testBit i) mb
  simp only [_ta,_to] at h ⊢
  cases hm:mask.testBit i <;> simp_all
 rcases classify ha with rfl | hma | ⟨ha',pa⟩
 · rw [vb]
   cases d
   · exact inl (by simpa [qe] using c0)
   · rcases hb with hz | hm | hv
     · exact inl (by simpa [qe,hz] using c0)
     · exact inl (by simpa [qe,hm] using cm)
     · exact inl (by simpa [qe,qD] using
        (inl hv:qD mask uH b))
 · rw [hma,vb]
   cases d
   · rcases hb with hz | hm | hv
     · exact inl (by simpa [qe,hz] using c0)
     · exact inl (by simpa [qe,hm] using cm)
     · exact inl (by simpa [qe,mb,qD] using
        (inl hv:qD mask uH b))
   · exact inl (by simpa [qe,qdn] using cm)
 rcases classify hb with rfl | hmb | ⟨hb',pb⟩
 · cases d
   · exact inl (by simpa [qe] using c0)
   · exact inl (by simpa [qe,qD] using
      (inl ha':qD mask uH a))
 · rw [hmb]
   cases d
   · exact inl (by simpa [qe,ma,qD] using
      (inl ha':qD mask uH a))
   · exact inl (by simpa [qe,qdm] using cm)
 by_cases eq:a=b
 · subst b
   cases d <;> exact inl (by simpa [qe,qD] using
    (inl ha':qD mask uH a))
 exact inr ⟨d,a,b,ha',hb',pa,pb,eq,rfl⟩
lemma j7 {uH:List qa} {out:qa} (all:∀ w ∈ uH,qE mask w) (gate:q0 mask uH out):qD mask uH out∨ko mask uH out:=by
 have c0:qD mask uH 0:=inr fun h => h.1 rfl
 have cm:qD mask uH mask:=inr fun h => h.2 rfl
 have classify {w:qa} (hw:qi mask uH w) :
  w=0∨w=mask∨w ∈ uH∧qs mask w:=by
  by_cases zh:w=0
  · exact inl zh
  by_cases mh:w=mask
  · exact inr (inl mh)
  exact inr (inr ⟨(hw.resolve_left zh).resolve_left mh,zh,mh⟩)
 rcases gate with ⟨a,ha,rfl⟩ | ⟨a,b,ha,hb,h | h⟩
 · rcases classify ha with rfl | hma | ⟨hm,hp⟩
   · exact inl (by simpa using cm)
   · exact inl (by simpa [hma] using c0)
   · exact inr (inl ⟨a,hm,hp,rfl⟩)
 · subst out;exact (kr all false ha hb).imp id inr
 · subst out;exact (kr all true ha hb).imp id inr
lemma jH {roots u7:List qa} (all:∀ w ∈ roots,qE mask w) (builds:qB mask roots u7) (hit:qi mask (u7 ++ roots) uO) (p:qs mask uO):∃ k t S,k ≤ u7.length∧LiveWord mask uO k t S∧∀ w ∈ S,w ∈ roots:=by
 have hm:=(hit.resolve_left p.1).resolve_left p.2
 induction u7 generalizing roots with
 | nil =>
  exact ⟨0,0,{uO},_zLe _,LiveWord.stop p,by simpa using hm⟩
 | cons w ws ih =>
  have uJ:∀ v ∈ w :: roots,qE mask v:=by
   intro v hv
   rcases _mCn.mp hv with rfl | hv
   · exact uq all builds.1
   · exact all _ hv
  have ht:qi mask (ws ++ w :: roots) uO:=by
   exact inr (inr (by simpa [_mAp,_mCn,or_assoc,or_left_comm] using hm))
  obtain ⟨k,t,S,hk,live,sub⟩ :=
   ih uJ builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
  have qdo:∀ v ∈ S,v ∈ roots ++ [w]:=by
   intro v h;simpa [or_comm] using sub v h
  obtain ⟨k',t',S',hk',hl,yo⟩:=jQ live (j7 all builds.1) qdo;exact ⟨k',t',S',by simp only [List.length_cons];omega,hl,yo⟩
lemma q1 {x w:qa} {ws:List qa}:x ∈ ql w ws↔x=w∨x ∈ ws:=by
 induction ws with
 | nil => simp [ql]
 | cons a uN ih =>
  change x ∈ (if w ≤ a then w :: a :: uN else a :: ql w uN)↔_;split <;> simp [ih,or_assoc,or_left_comm]
lemma kA {w:qa} {ws:List qa} (nd:ws.Nodup) (u8:w ∉ ws):(ql w ws).Nodup:=by
 induction ws with
 | nil => simp [ql]
 | cons a uN ih =>
  change (if w ≤ a then w :: a :: uN else a :: ql w uN).Nodup;split
  · exact _nCs.mpr ⟨u8,nd⟩
  have hn:=_nCs.mp nd;have yH:w≠a∧w ∉ uN:=by simpa using u8
  exact _nCs.mpr ⟨by simp [q1,yH.1.symm,hn.1],ih hn.2 yH.2⟩
lemma kN (w:qa) (ws:List qa):(ql w ws).toFinset=insert w ws.toFinset:=by
 ext x
 simp [q1]
lemma kk {ws:List qa} (nd:ws.Nodup) (w:qa):(ws.erase w).toFinset=ws.toFinset.erase w:=by
 ext x
 simp [nd.mem_erase_iff,and_comm]
lemma zP {a b op uI:Nat} (hb:b < 64) (ho:op < 3) (hk:uI < 4):q9 a b op uI % 4=uI∧q9 a b op uI / 4 % 3=op∧q9 a b op uI / (4*3*64)=a∧q9 a b op uI / (4*3) % 64=b:=by
 unfold q9;omega
def qf (yG:Bool) (w:qa) (ws:List qa):List qa :=
 if yG then ws else ws.erase w
lemma qQ {ws:List qa} (nd:ws.Nodup) (yG:Bool) (w:qa):(qf yG w ws).Nodup:=by
 cases yG
 · exact nd.erase _
 · exact nd
lemma zA (yG:Bool) (w:qa) (ws:List qa):∀ v ∈ qf yG w ws,v ∈ ws:=by
 cases yG
 · exact fun _ h => List.mem_of_mem_erase h
 · exact fun _ h => h
lemma v6 {ws:List qa} (nd:ws.Nodup) {w:qa} {U:Finset qa} (eq:ws.toFinset=insert w U):(qf (decide (w ∈ U)) w ws).toFinset=U:=by
 by_cases hw:w ∈ U
 · simp [qf,hw,eq,_fIe hw]
 · simp [qf,hw,kk nd,eq]
lemma jA {ws:List qa} (nd:ws.Nodup) {a b:qa} {U:Finset qa} (ab:a≠b) (eq:ws.toFinset=insert a (insert b U)):(qf (decide (b ∈ U)) b (qf (decide (a ∈ U)) a ws)).toFinset=U:=by
 have x:decide (a ∈ insert b U)=decide (a ∈ U):=by simp [ab]
 have h:=v6 nd eq;rw [x] at h;exact v6 (qQ nd _ _) h
lemma z2 {ws:List qa} {x:qa} (h:x ∈ ws):ws.getD (ws.idxOf x) 0=x:=by
 have inb:=List.idxOf_lt_length_iff.mpr h
 simpa [_gDe,_gEl inb] using
  List.getElem_idxOf inb
lemma ud {mask fuel a:Nat} {ws:List qa} {history:List (qa × qa × qa)} {x:qa} {uI:Nat} (ha:a < ws.length) (qbw:a < 64) (hf:fuel≠0) (hk:uI < 2) (hx:ws.getD a 0=x) (p:qs mask (mask^^^x)) (u8:mask^^^x ∉ ws):q4 mask (q9 a a 2 uI) (fuel,ws,history)=some (fuel - 1,ql (mask^^^x) (qf (uI.testBit 0) x ws),(mask^^^x,x,x) :: history):=by
 obtain ⟨ke,op,aa,bb⟩:=zP (a:=a) qbw (by decide:2 < 3) (by omega:uI < 4)
 simp only [q4,ke,op,aa,bb,hx];simp [hf,Nat.not_le_of_lt ha,Nat.not_le_of_lt hk,p.1,p.2,u8,qf]
lemma j0 {mask fuel a b:Nat} {ws:List qa} {history:List (qa × qa × qa)} {x y:qa} {uI:Nat} (d:Bool) (hab:a < b) (hb:b < ws.length) (qbx:b < 64) (hf:fuel≠0) (hk:uI < 4) (hx:ws.getD a 0=x) (hy:ws.getD b 0=y) (p:qs mask (qe d x y)) (u8:qe d x y ∉ ws):q4 mask (q9 a b (if d then 1 else 0) uI) (fuel,ws,history)=some (fuel - 1,ql (qe d x y) (qf (uI.testBit 1) y (qf (uI.testBit 0) x ws)),(qe d x y,x,y) :: history):=by
 have oh:(if d then 1 else 0) < 3:=by cases d <;> decide
 obtain ⟨ke,op,aa,bb⟩:=zP (a:=a) qbx oh hk;simp only [q4,ke,op,aa,bb,hx,hy]
 cases d <;>
  simp_all [Nat.not_le_of_lt hab,Nat.not_le_of_lt hb,qf,qe,qs]
def qP (mask:Nat) (uO:qa) (yf:qA):Prop :=
 yf.2.1.Nodup∧∃ k t,k ≤ yf.1∧LiveWord mask uO k t yf.2.1.toFinset
def vY (mask:Nat) (yf yv:qA):Prop :=
 ∃ a b op uI,a < yf.2.1.length ∧
  ((a=b∧op=2∧uI < 2) ∨ (a < b∧b < yf.2.1.length∧op < 2∧uI < 4)) ∧
  q4 mask (q9 a b op uI) yf=some yv
lemma uE {mask fuel k t:Nat} {x uO:qa} {U:Finset qa} {ws:List qa} {history:List (qa × qa × qa)} (nd:ws.Nodup) (wide:ws.length ≤ 64) (hk:k+1 ≤ fuel) (he:ws.toFinset=insert x U) (u8:mask^^^x ∉ insert x U) (uN:LiveWord mask uO k t (insert (mask^^^x) U)):∃ yv,vY mask (fuel,ws,history) yv∧qP mask uO yv:=by
 let a:=ws.idxOf x
 have xm:x ∈ ws:=by
  rw [← _mTf,he];simp
 have ha:a < ws.length:=List.idxOf_lt_length_iff.mpr xm
 have hx:ws.getD a 0=x:=z2 xm
 have p:=vK uN (mask^^^x) (_fMs _ _);let yG:=decide (x ∈ U);let uI:=if yG then 1 else 0;have gx:uI < 2:=by dsimp [uI];split <;> decide
 have qdp:uI.testBit 0=yG:=by
  unfold uI
  cases yG <;> decide
 have fn:mask^^^x ∉ ws:=by simpa [← _mTf,he] using u8
 let uL:=qf yG x ws;let yv:qA:=(fuel - 1,ql (mask^^^x) uL,(mask^^^x,x,x) :: history);refine ⟨yv,⟨a,a,2,uI,ha,inl ⟨rfl,rfl,gx⟩,?_⟩,?_⟩
 · have eq:=ud (fuel:=fuel) (history:=history) ha (by omega) (by omega) gx hx p fn
   rw [qdp] at eq;exact eq
 · refine ⟨kA (qQ nd yG x) (fun h => fn (zA yG x ws _ h)),
    k,t,by change k ≤ fuel - 1;omega,?_⟩
   change LiveWord mask uO k t (ql (mask^^^x) uL).toFinset;rw [kN,v6 nd he];exact uN
lemma ki {mask fuel k t:Nat} {x y uO:qa} {d:Bool} {U:Finset qa} {ws:List qa} {history:List (qa × qa × qa)} (nd:ws.Nodup) (wide:ws.length ≤ 64) (hk:k+1 ≤ fuel) (he:ws.toFinset=insert x (insert y U)) (xy:x≠y) (ordered:ws.idxOf x < ws.idxOf y) (u8:qe d x y ∉ insert x (insert y U)) (uN:LiveWord mask uO k t (insert (qe d x y) U)):∃ yv,vY mask (fuel,ws,history) yv∧qP mask uO yv:=by
 let a:=ws.idxOf x;let b:=ws.idxOf y;have xm:x ∈ ws:=by rw [← _mTf,he];simp
 have ym:y ∈ ws:=by rw [← _mTf,he];simp
 have ha:a < ws.length:=List.idxOf_lt_length_iff.mpr xm
 have hb:b < ws.length:=List.idxOf_lt_length_iff.mpr ym
 have hab:a < b:=ordered
 have hx:ws.getD a 0=x:=z2 xm
 have hy:ws.getD b 0=y:=z2 ym
 let v:=qe d x y;have p:=vK uN v (_fMs _ _);let fY:=decide (x ∈ U);let fZ:=decide (y ∈ U);let uI:=(if fY then 1 else 0)+(if fZ then 2 else 0)
 have qdq:uI < 4∧uI.testBit 0=fY∧uI.testBit 1=fZ:=by
  unfold uI
  cases fY <;> cases fZ <;> decide
 obtain ⟨gx,bx,by'⟩:=qdq;have fn:v ∉ ws:=by simpa [← _mTf,he] using u8
 let uL:=qf fZ y (qf fY x ws);let yv:qA:=(fuel - 1,ql v uL,(v,x,y) :: history);refine ⟨yv,⟨a,b,if d then 1 else 0,uI,ha,inr ⟨hab,hb,?_,gx⟩,?_⟩,?_⟩
 · cases d <;> decide
 · have eq:=j0 (fuel:=fuel) (history:=history) d hab hb (by omega) (by omega) gx hx hy p fn
   rw [bx,by'] at eq;exact eq
 · refine ⟨kA (qQ (qQ nd fY x) fZ y)
    (fun h => fn (zA fY x ws _ (zA fZ y _ _ h))),k,t,by change k ≤ fuel - 1;omega,?_⟩
   change LiveWord mask uO k t (ql v uL).toFinset;rw [kN,jA nd xy he];exact uN
lemma jz {mask:Nat} {uO:qa} {yf:qA} (width:yf.2.1.length ≤ 64) (h:qP mask uO yf):uO ∈ yf.2.1∨∃ yv,vY mask yf yv∧qP mask uO yv:=by
 obtain ⟨fuel,ws,history⟩:=yf;obtain ⟨nd,k,t,cap,live⟩:=h
 cases k with
 | zero =>
  obtain ⟨_,eq,_⟩:=live;left;change ws.toFinset={uO} at eq;rw [← _mTf,eq];simp
 | succ k =>
  right
  rcases live with ⟨u,U,x,_,eq,px,u8,uN⟩ | ⟨U,x,y,d,eq,px,py,xy,u8,uN⟩
  · exact uE nd width cap eq u8 uN
  have xm:x ∈ ws:=by rw [← _mTf,eq];simp
  have ym:y ∈ ws:=by rw [← _mTf,eq];simp
  have diff:ws.idxOf x≠ws.idxOf y:=by
   intro fJ;apply xy;rw [← z2 xm,fJ,z2 ym]
  by_cases h:ws.idxOf x < ws.idxOf y
  · exact ki nd width cap eq xy h u8 uN
  · have eq':ws.toFinset=insert y (insert x U):=by rw [eq,Finset.insert_comm]
    have qdr:qe d y x ∉ insert y (insert x U):=by
     rw [vb d y x,Finset.insert_comm];exact u8
    have qds:LiveWord mask uO k t (insert (qe d y x) U):=by
     rw [vb d y x];exact uN
    exact ki nd width cap eq' xy.symm (by omega) qdr qds
lemma jx (base:List qa) (u5:Nat):(qz base u5).Sublist base:=by
 induction base generalizing u5 with
 | nil => exact List.Sublist.slnil
 | cons w ws ih =>
  change (if u5&&&1 == 0 then qz ws (u5>>>1)
   else w :: qz ws (u5>>>1)).Sublist (w :: ws)
  split
  · exact (ih _).cons _
  · exact (ih _).cons₂ _
lemma uA (base:List qa) (S:Finset qa):∃ u5 < 2 ^ base.length,(qz base u5).toFinset=base.toFinset ∩ S:=by
 induction base with
 | nil => exact ⟨0,by simp,by simp [qz]⟩
 | cons w ws ih =>
  obtain ⟨u5,qdM,ih⟩:=ih;let bit:Nat:=if w ∈ S then 1 else 0;have yb:bit < 2:=by dsimp [bit];split <;> decide
  let uU:=2*u5+bit
  have low:uU&&&1=bit:=by
   rw [show (1:Nat)=2 ^ 1 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod];dsimp [uU];omega
  have qby:uU>>>1=u5:=by
   rw [Nat.shiftRight_eq_div_pow];change uU / 2=u5;dsimp [uU];omega
  refine ⟨uU,?_,?_⟩
  · simp only [List.length_cons,pow_succ]
    dsimp [uU];omega
  · change (if uU&&&1 == 0 then qz ws (uU>>>1)
     else w :: qz ws (uU>>>1)).toFinset=_
    rw [low,qby];by_cases hw:w ∈ S
    · simp [bit,hw,ih]
    · simp [bit,hw,ih]
lemma k7 {i j k t:Nat} {S:Finset qa} (h:LiveWord mask uO k t S) (m:zy i j mask) (all:∀ w ∈ S,zy i j w):zy i j uO:=by
 induction h using LiveWord.ind with
 | stop => exact all _ (Finset.mem_singleton_self _)
 | @unary k t U a pa u8 uN ih =>
  apply ih;intro w hw
  rcases _fMi.mp hw with rfl | hw
  · simp only [zy,_tx]
    rw [show mask.testBit i=mask.testBit j from m,show a.testBit i=a.testBit j from all a (_fMs _ _)]
  · exact all _ (_fMo hw)
 | @binary k t U a b d pa pb ab u8 uN ih =>
  apply ih;intro w hw
  rcases _fMi.mp hw with rfl | hw
  · have aa:a.testBit i=a.testBit j:=all a (_fMs _ _)
    have bb:b.testBit i=b.testBit j:=all b (_fMo (_fMs _ _))
    cases d <;> simp [zy,qe,_ta,_to,aa,bb]
  · exact all _ (_fMo (_fMo hw))
lemma jB {i:Nat} (mt:qE mask uO) (ht:uO.testBit i=true):mask.testBit i=true:=by
 have h:=congrArg (fun n:Nat => n.testBit i) mt
 simpa [_ta,ht] using h
variable {rows:Nat}
def fullMask (rows:Nat):Nat:=2 ^ rows - 1
lemma kH (v:BitVec rows):(~~~v).toNat=fullMask rows^^^v.toNat:=by
 rw [← BitVec.xor_allOnes,BitVec.toNat_xor,Nat.xor_comm,BitVec.toNat_allOnes];rfl
lemma va {uH:List qa} {w:qa} (av:qi mask uH w):q0 mask uH w :=
 inr ⟨w,0,av,inl rfl,inr (by simp)⟩
lemma zF (uH:List (BitVec rows)) (i:Nat):qi (fullMask rows) (uH.map BitVec.toNat) (uH.getD i 0).toNat:=by
 rw [_gDe]
 cases h:uH[i]? with
 | none => exact inl rfl
 | some a => exact inr (inr (_mMm (List.mem_of_getElem? h)))
def zm (m g:qa):Nat → Finset (qa) → Prop
 | 0,s => g ∈ s
 | n+1,s => zm m g n s ∨
  (∃ a ∈ s,zm m g n (insert (m^^^a) s)) ∨
  (∃ a ∈ s,∃ b ∈ s,∃ d,zm m g n (insert (qe d a b) s))
lemma vB {m g:qa} {n s q} (sub:s ⊆ q) (h:zm m g n s):zm m g n q:=by
 induction n generalizing s q with
 | zero => exact sub h
 | succ n ih =>
  rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
  · exact inl (ih sub h)
  · exact inr (inl ⟨a,sub ha,ih (_fIs _ sub) h⟩)
  · exact inr (inr ⟨a,sub ha,b,sub hb,d,ih (_fIs _ sub) h⟩)
abbrev qm (m a:qa):Prop:=a&&&m=0∨a&&&m=m
def qS (m:qa) (s:Finset (qa)):=s.filter (qm m)
def zv (m:qa) (s:Finset (qa)):=s.image fun w => w&&&m
lemma z1 {m a:qa} {s:Finset (qa)} (ha:a ∉ s):(qS m (insert a s)).card=(qS m s).card+(if qm m a then 1 else 0):=by
 by_cases f:qm m a <;> simp [qS,Finset.filter_insert,f,ha]
lemma vF (m a:qa) (s:Finset (qa)):(qS m (insert a s)).card ≤ (qS m s).card+(if qm m a then 1 else 0):=by
 by_cases old:a ∈ s
 · rw [_fIe old]
   omega
 · rw [z1 old]
lemma zw (m a:qa) (s:Finset (qa)):zv m (insert a s)=insert (a&&&m) (zv m s):=Finset.image_insert ..
lemma jf {mask m:Nat} (sub:mask&&&m=m) (a:qa):(mask^^^a)&&&m=m^^^(a&&&m):=by
 apply _nTb;intro i;have h:=congrArg (fun w:Nat => w.testBit i) sub
 simp only [_ta,_tx] at h ⊢
 cases he:m.testBit i
 · simp
 · have hm:mask.testBit i=true:=by simpa [he] using h
   simp [hm]
lemma vV (m a b:qa) (d:Bool):qe d a b&&&m=qe d (a&&&m) (b&&&m):=by
 apply _nTb;intro i
 cases d <;> simp only [qe,_bFt,ite_false,ite_true,_ta,_to] <;>
  cases m.testBit i <;> simp
lemma kz {mask m:Nat} (sub:mask&&&m=m) (a:qa):qm m (mask^^^a)↔qm m a:=by
 unfold qm;rw [jf sub];constructor <;> intro h
 · rcases h with h | h
   · right
     have hh:=congrArg (fun v => m^^^v) h
     simpa [← Nat.xor_assoc] using hh
   · left
     have hh:=congrArg (fun v => m^^^v) h
     simpa [← Nat.xor_assoc] using hh
 · rcases h with h | h <;> simp [h]
lemma j8 {m a b:qa} {d:Bool} (ha:qm m a) (hb:qm m b):qm m (qe d a b):=by
 unfold qm at *
 rw [vV]
 rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
  simp [qe,ha,hb]
lemma jF {m a b:qa} {d:Bool} (h:qm m a∨qm m b):qe d a b&&&m=0∨qe d a b&&&m=m∨qe d a b&&&m=a&&&m∨qe d a b&&&m=b&&&m:=by
 rw [vV]
 have top1 (x:qa):m&&&(x&&&m)=x&&&m:=by
  rw [Nat.land_comm x m,← Nat.land_assoc];simp
 have top2 (x:qa):m|||(x&&&m)=m:=by
  apply _nTb;intro i;simp only [_to,_ta]
  cases x.testBit i <;> cases m.testBit i <;> rfl
 have right1 (x:qa):(x&&&m)&&&m=x&&&m:=uw m x
 have right2 (x:qa):(x&&&m)|||m=m:=by rw [Nat.lor_comm,top2]
 rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
  simp [qe, *,top1,top2,right1,right2]
def qx (m:qa) (s:Finset (qa)):=insert 0 (insert m (zv m s))
lemma kt {goal:qa} {k t s} (run:LiveWord mask goal k t s) (m:qa) (fj:mask&&&m=m) (properGoal:¬ qm m goal):∃ n,n+(qS m s).card ≤ k∧zm m (goal&&&m) n (qx m s):=by
 induction run using LiveWord.ind with
 | stop =>
  refine ⟨0,?_,?_⟩
  · simp only [qS,Finset.filter_singleton,properGoal,ite_false,Finset.card_empty,Nat.add_zero,Nat.le_refl]
  · change goal&&&m ∈ qx m {goal}
    simp [qx,zv]
 | @unary k t u a pa u8 uN ih =>
  obtain ⟨n,cap,y0⟩:=ih;have nn:(mask^^^a) ∉ u:=fun h => u8 (_fMo h)
  rw [z1 nn] at cap;have card:=vF m a u;have old:a&&&m ∈ qx m (insert a u):=by simp [qx,zw]
  have sub:qx m u ⊆ qx m (insert a u):=by
   exact _fIs _ (_fIs _ (Finset.image_subset_image (Finset.subset_insert ..)))
  by_cases f:qm m a
  · have ff:=(kz fj a).mpr f
    simp only [f,ff,ite_true] at cap card;refine ⟨n,by omega,vB ?_ y0⟩
    intro w hw;simp only [qx,zw,_fMi] at hw ⊢
    rcases hw with rfl|rfl|rfl|h
    · exact inl rfl
    · exact inr (inl rfl)
    · rcases ff with e|e
      · exact inl e
      · exact inr (inl e)
    · exact inr (inr (inr h))
  · have nf:=mt (kz fj a).mp f
    simp only [f,nf,ite_false] at cap card;refine ⟨n+1,by omega,inr (inl ⟨_,old,vB ?_ y0⟩)⟩
    intro w hw;simp only [qx,zw,_fMi] at hw ⊢;rw [jf fj] at hw;tauto
 | @binary k t u a b d pa pb ab u8 uN ih =>
  let v:=qe d a b;obtain ⟨n,cap,y0⟩:=ih;have nn:v ∉ u:=fun h => u8 (_fMo (_fMo h))
  change n+(qS m (insert v u)).card ≤ k at cap;rw [z1 nn] at cap;have ca:=vF m a (insert b u);have cb:=vF m b u;by_cases simple:qm m a∨qm m b
  · have qbi:n+(qS m (insert a (insert b u))).card ≤ k+1:=by
     by_cases fa:qm m a <;> by_cases fb:qm m b <;>
      simp only [fa,fb,ite_true,ite_false] at ca cb simple
     all_goals first | have vf:qm m v:=j8 fa fb;simp only [vf,ite_true] at cap;omega | omega | tauto
    refine ⟨n,qbi,vB ?_ y0⟩
    intro w hw;simp only [qx,zw,_fMi] at hw ⊢
    rcases hw with e|e|e|e
    · exact inl e
    · exact inr (inl e)
    · subst w
      have cases:=jF (d:=d) simple;tauto
    · tauto
  · have fa:¬qm m a:=fun h => simple (inl h)
    have fb:¬qm m b:=fun h => simple (inr h)
    simp only [fa,fb,ite_false] at ca cb;refine ⟨n+1,by omega,inr (inr ⟨a&&&m,?_,b&&&m,?_,d,vB ?_ y0⟩)⟩
    · simp [qx,zw]
    · simp [qx,zw]
    · intro w hw
      simp only [qx,zw,_fMi] at hw ⊢;rw [vV] at hw;tauto
lemma jq {mask:Nat} {uH:List qa} {v:qa}:vP mask uH v=true↔qi mask uH v:=by
 simp [vP,qi,or_assoc]
lemma zS (mask:Nat) {fX:List qa} (nodup:fX.Nodup):qq mask fX=(qS mask fX.toFinset).card:=by
 induction fX with
 | nil => rfl
 | cons w ws ih =>
  have nd:=_nCs.mp nodup;have u8:w ∉ ws.toFinset:=by simpa using nd.1
  have qbj:qp mask w=true↔qm mask w:=by
   simp [qp,qm]
  change (if qp mask w then qq mask ws+1 else qq mask ws)=_;rw [List.toFinset_cons,z1 u8,ih nd.2];by_cases h:qm mask w
  · simp [h,qbj.mpr h]
  · have no:qp mask w=false:=_bEf.mpr (fun ht => h (qbj.mp ht))
    simp [h,no]
lemma jO {mask:Nat} {roots first second:List qa} (left:qB mask roots first) (right:qB mask (first ++ roots) second):qB mask roots (first ++ second):=by
 induction first generalizing roots with
 | nil => exact right
 | cons w ws ih =>
  refine ⟨left.1,ih left.2 ?_⟩
  have fJ (uH f0 vals:List qa) (perm:uH.Perm f0)
   (h:qB mask uH vals):qB mask f0 vals:=by
   induction vals generalizing uH f0 with
   | nil => trivial
   | cons v vs ih =>
    exact ⟨kF (fun x hx => inr (inr (perm.mem_iff.mp hx))) h.1,
     ih _ _ (perm.cons v) h.2⟩
  exact fJ _ _ _ (List.perm_middle (a:=w) (l₁:=ws) (l₂:=roots)).symm right
lemma vZ {mask goal n:Nat} {pool:Finset qa} {uH:List qa} (h:zm mask goal n pool) (ya:∀ w ∈ pool,qi mask uH w):∃ u7,u7.length ≤ n∧qB mask uH u7∧qi mask (u7 ++ uH) goal:=by
 induction n generalizing pool uH with
 | zero => exact ⟨[],Nat.le_refl _,trivial,ya _ h⟩
 | succ n ih =>
  have add {w:qa} (g:q0 mask uH w)
   (uN:zm mask goal n (insert w pool)) :
   ∃ u7,u7.length ≤ n+1∧qB mask uH u7 ∧
    qi mask (u7 ++ uH) goal:=by
   have qdt:∀ v ∈ insert w pool,qi mask (w :: uH) v:=by
    intro v hv
    rcases _fMi.mp hv with rfl | hv
    · exact inr (inr _mCs)
    · exact zg (fun _ hh => inr (inr (_mCo _ hh))) (ya _ hv)
   obtain ⟨u7,qbi,build,hit⟩:=ih uN qdt;refine ⟨w :: u7,by simp only [List.length_cons];omega,⟨g,build⟩,?_⟩
   rcases hit with h | h | h
   · exact inl h
   · exact inr (inl h)
   · exact inr (inr (by simp only [_mAp,_mCn] at *;tauto))
  rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
  · obtain ⟨u7,cap,build,hit⟩:=ih h ya
    exact ⟨u7,by omega,build,hit⟩
  · exact add (inl ⟨a,ya a ha,rfl⟩) h
  · apply add (w:=qe d a b) ?_ h
    exact inr ⟨a,b,ya a ha,ya b hb,by cases d <;> simp [qe]⟩
abbrev zV (rows:Nat):=Fin rows → Bool
def qM (f:zV rows):BitVec rows :=
 (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
lemma q6 (f:zV rows) (i:Fin rows):(qM f).getLsbD i.val=f i:=by
 simp only [qM,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,_gDe,List.getElem?_ofFn];simp [i.isLt]
lemma uh (a b:zV rows):qM (fun i => a i&&b i)=qM a&&&qM b:=by
 apply BitVec.eq_of_getLsbD_eq;intro i hi;rw [BitVec.getLsbD_and,q6 a ⟨i,hi⟩,q6 b ⟨i,hi⟩,q6 _ ⟨i,hi⟩]
lemma ju (a b:zV rows):qM (fun i => a i||b i)=qM a|||qM b:=by
 apply BitVec.eq_of_getLsbD_eq;intro i hi;rw [BitVec.getLsbD_or,q6 a ⟨i,hi⟩,q6 b ⟨i,hi⟩,q6 _ ⟨i,hi⟩]
def zK (f:zV rows):qa:=(qM f).toNat
def qy (sourceIndex:Fin rows → Fin rows) (word:qa):qa :=
 zK fun i => word.testBit (sourceIndex i).val
lemma jY:zK (fun _:Fin rows => false)=0:=by
 have eq:qM (fun _:Fin rows => false)=0:=by
  apply BitVec.eq_of_getLsbD_eq;intro i hi;rw [q6 _ ⟨i,hi⟩];simp
 simp [zK,eq]
lemma uk (sourceIndex:Fin rows → Fin rows):qy sourceIndex 0=0:=by
 simpa [qy] using (jY (rows:=rows))
lemma j1 (sourceIndex:Fin rows → Fin rows) (a b:qa):qy sourceIndex (a&&&b)=qy sourceIndex a&&&qy sourceIndex b:=by
 simp only [qy,_ta,zK,uh,BitVec.toNat_and]
lemma jN (sourceIndex:Fin rows → Fin rows) (a b:qa):qy sourceIndex (a|||b)=qy sourceIndex a|||qy sourceIndex b:=by
 simp only [qy,_to,zK,ju,BitVec.toNat_or]
lemma js (sourceIndex:Fin rows → Fin rows) (a b:qa):qy sourceIndex (a^^^b)=qy sourceIndex a^^^qy sourceIndex b:=by
 have eq:qM (fun i => (a^^^b).testBit (sourceIndex i).val) =
  qM (fun i => a.testBit (sourceIndex i).val) ^^^
  qM (fun i => b.testBit (sourceIndex i).val):=by
  apply BitVec.eq_of_getLsbD_eq;intro i hi;rw [BitVec.getLsbD_xor,q6 _ ⟨i,hi⟩,q6 _ ⟨i,hi⟩,q6 _ ⟨i,hi⟩];exact _tx ..
 simpa only [qy,zK,BitVec.toNat_xor] using congrArg BitVec.toNat eq
lemma kS (goal:qa) (D D':Finset qa) (u v w:ℕ) (c:ℕ → ℕ → Bool) (f:ℕ → ℕ → ℕ) (hu:u ∈ D) (hv:v ∈ D) (huv:u≠v) (huD:u ∉ D') (hvD:v ∉ D') (yo:∀ x ∈ D',x≠w → x ∈ D) (hf:∀ e i,goal.testBit e=true → goal.testBit i=false → f e i ∈ D'∧(f e i).testBit e=true∧(f e i).testBit i=false) (hr:∀ e i e' i',goal.testBit e=true → goal.testBit e'=true → goal.testBit i=false → goal.testBit i'=false → f e i=f e' i' → f e i'=f e i) (hcu:∀ e i,w.testBit e=true → w.testBit i=false → c e i=true → u.testBit e=true∧u.testBit i=false) (hcv:∀ e i,w.testBit e=true → w.testBit i=false → c e i=false → v.testBit e=true∧v.testBit i=false) (hc:∀ e i e' i',c e i=c e' i' → c e i'=c e i):∃ g:ℕ → ℕ → ℕ,(∀ e i,goal.testBit e=true → goal.testBit i=false → g e i ∈ D∧(g e i).testBit e=true∧(g e i).testBit i=false)∧(∀ e i e' i',goal.testBit e=true → goal.testBit e'=true → goal.testBit i=false → goal.testBit i'=false → g e i=g e' i' → g e i'=g e i):=by
 have hg:∀ e i,goal.testBit e=true → goal.testBit i=false → f e i=w →
  ((if f e i=w then (cond (c e i) u v) else f e i)=u∧c e i=true) ∨
  ((if f e i=w then (cond (c e i) u v) else f e i)=v∧c e i=false):=by
  intro e i _ _ h;rw [ite_eq_left (h)]
  cases c e i
  · exact inr ⟨rfl,rfl⟩
  · exact inl ⟨rfl,rfl⟩
 refine ⟨fun e i => if f e i=w then (cond (c e i) u v) else f e i,?_,?_⟩
 · intro e i he hi
   obtain ⟨h1,h2,h3⟩:=hf e i he hi
   show (if f e i=w then (cond (c e i) u v) else f e i) ∈ D ∧
    (if f e i=w then (cond (c e i) u v) else f e i).testBit e=true ∧
    (if f e i=w then (cond (c e i) u v) else f e i).testBit i=false
   by_cases hw:f e i=w
   · rw [hw] at h2 h3
     rcases hg e i he hi hw with ⟨hx,hcc⟩ | ⟨hx,hcc⟩
     · rw [hx];exact ⟨hu,hcu e i h2 h3 hcc⟩
     · rw [hx];exact ⟨hv,hcv e i h2 h3 hcc⟩
   · rw [ite_eq_right (hw)];exact ⟨yo _ h1 hw,h2,h3⟩
 · intro e i e' i' he he' hi hi' heq
   show (if f e i'=w then (cond (c e i') u v) else f e i') =
    (if f e i=w then (cond (c e i) u v) else f e i)
   have y4:(if f e i=w then (cond (c e i) u v) else f e i) =
    (if f e' i'=w then (cond (c e' i') u v) else f e' i'):=heq
   by_cases h1:f e i=w
   · by_cases h2:f e' i'=w
     · have h3:f e i'=w:=(hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
       have hcc:c e i=c e' i':=by
        rcases hg e i he hi h1 with ⟨hx,hx'⟩ | ⟨hx,hx'⟩ <;>
         rcases hg e' i' he' hi' h2 with ⟨hy,hy'⟩ | ⟨hy,hy'⟩
        · rw [hx',hy']
        · exact absurd (hx.symm.trans (y4.trans hy)) huv
        · exact absurd (hy.symm.trans (y4.symm.trans hx)) huv
        · rw [hx',hy']
       rw [ite_eq_left (h3),ite_eq_left (h1),hc e i e' i' hcc]
     · exfalso
       rw [ite_eq_right (h2)] at y4;have hm:=(hf e' i' he' hi').1
       rcases hg e i he hi h1 with ⟨hx,_⟩ | ⟨hx,_⟩
       · exact huD (by rw [← hx,y4];exact hm)
       · exact hvD (by rw [← hx,y4];exact hm)
   · by_cases h2:f e' i'=w
     · exfalso
       rw [ite_eq_right (h1)] at y4;have hm:=(hf e i he hi).1
       rcases hg e' i' he' hi' h2 with ⟨hx,_⟩ | ⟨hx,_⟩
       · exact huD (by rw [← hx,← y4];exact hm)
       · exact hvD (by rw [← hx,← y4];exact hm)
     · have h1n:(if f e i=w then (cond (c e i) u v) else f e i)=f e i:=ite_eq_right h1
       have h2n:(if f e' i'=w then (cond (c e' i') u v) else f e' i')=f e' i':=ite_eq_right h2
       rw [h1n,h2n] at y4;have h3:=hr e i e' i' he he' hi hi' y4;have h3n:¬ f e i'=w:=by rw [h3];exact h1
       rw [h1n,ite_eq_right (h3n)];exact h3
lemma kU (u v e i:ℕ) (h1:(u&&&v).testBit e=true) (_h2:(u&&&v).testBit i=false) (h3:(!(u.testBit i))=true):u.testBit e=true∧u.testBit i=false:=by
 rw [_ta] at h1
 cases hue:u.testBit e <;> cases hui:u.testBit i <;> simp_all
lemma kQ (u v e i:ℕ) (h1:(u&&&v).testBit e=true) (h2:(u&&&v).testBit i=false) (h3:(!(u.testBit i))=false):v.testBit e=true∧v.testBit i=false:=by
 rw [_ta] at h1 h2
 cases hue:u.testBit e <;> cases hui:u.testBit i <;> simp_all
lemma kR (u v e i:ℕ) (_h1:(u|||v).testBit e=true) (h2:(u|||v).testBit i=false) (h3:u.testBit e=true):u.testBit e=true∧u.testBit i=false:=by
 rw [_to] at h2
 cases hue:u.testBit e <;> cases hui:u.testBit i <;> simp_all
lemma jd (u v e i:ℕ) (h1:(u|||v).testBit e=true) (h2:(u|||v).testBit i=false) (h3:u.testBit e=false):v.testBit e=true∧v.testBit i=false:=by
 rw [_to] at h1 h2
 cases hue:u.testBit e <;> cases hui:u.testBit i <;> simp_all
def v1 (goal:qa) (ws:Finset qa):Prop :=
 ∃ f:Nat → Nat → qa,
  (∀ e i,goal.testBit e=true → goal.testBit i=false → f e i ∈ ws∧(f e i).testBit e=true∧(f e i).testBit i=false) ∧
  (∀ e i e' i',goal.testBit e=true → goal.testBit e'=true → goal.testBit i=false → goal.testBit i'=false → f e i=f e' i' → f e i'=f e i)
lemma je {mask goal:qa} {k:Nat} {S:Finset qa} (live:LiveWord mask goal k 0 S) (uW:S.card=k+1):v1 goal S:=by
 induction k generalizing S with
 | zero =>
  obtain ⟨_,eq,_⟩:=live;subst S;exact ⟨fun _ _ => goal,fun _ _ hp hn => ⟨by simp,hp,hn⟩,fun _ _ _ _ _ _ _ _ _ => rfl⟩
 | succ k ih =>
  rcases live with ⟨u,U,a,eq,_⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,u8,uN⟩
  · omega
  let w:=qe op a b;have wU:w ∉ U:=fun h => u8 (_fMo (_fMo h))
  have wA:w≠a:=fun eq => u8 (_fMi.mpr (inl eq))
  have wB:w≠b:=fun eq => u8 (_fMo (_fMi.mpr (inl eq)))
  have qbk:=(zi uN).2;change (insert w U).card+0 ≤ k+1 at qbk;rw [_fCn wU] at qbk;have qdR:=_fCl a (insert b U);have qdS:=_fCl b U
  have aU:a ∉ U:=by
   intro h;rw [_fIe (_fMo h)] at uW;omega
  have bU:b ∉ U:=by
   intro h;rw [_fIe h] at uW;have:=_fCl a U;omega
  obtain ⟨f,hf,hr⟩:=ih uN (by
   change (insert w U).card=k+1;rw [_fCn wU];omega)
  have qbl:a ∉ insert w U:=by simp [wA.symm,aU]
  have qbm:b ∉ insert w U:=by simp [wB.symm,bU]
  have f0:∀ x ∈ insert w U,x≠w → x ∈ insert a (insert b U):=by
   intro x hx hn;exact _fMo (_fMo ((_fMi.mp hx).resolve_left hn))
  have ha:a ∈ insert a (insert b U):=_fMs ..
  have hb:b ∈ insert a (insert b U):=_fMo (_fMs ..)
  cases op
  · exact kS goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab qbl qbm f0 hf hr
     (fun e i h1 h2 h3 => kU a b e i h1 h2 h3) (fun e i h1 h2 h3 => kQ a b e i h1 h2 h3)
     (fun _ _ _ _ h => h.symm)
  · exact kS goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab qbl qbm f0 hf hr
     (fun e i h1 h2 h3 => kR a b e i h1 h2 h3) (fun e i h1 h2 h3 => jd a b e i h1 h2 h3)
     (fun _ _ _ _ _ => rfl)
lemma z8 {mask goal:qa} {k:Nat} {S:Finset qa} (live:LiveWord mask goal k 0 S) {p n:Nat} (hp:goal.testBit p=true) (hn:goal.testBit n=false):∃ w ∈ S,w.testBit p=true∧w.testBit n=false:=by
 induction k generalizing S with
 | zero =>
  obtain ⟨_,rfl,_⟩:=live;exact ⟨goal,by simp,hp,hn⟩
 | succ k ih =>
  rcases live with ⟨u,U,a,ueq,_⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,u8,uN⟩
  · omega
  obtain ⟨w,hw,wp,wn⟩:=ih uN
  rcases _fMi.mp hw with eq | hU
  · subst w
    cases op
    · by_cases ha:a.testBit n=false
      · exact ⟨a,_fMs ..,kU a b p n wp wn (by simp [ha])⟩
      · exact ⟨b,_fMo (_fMs ..),
         kQ a b p n wp wn (by cases h:a.testBit n <;> simp_all)⟩
    · by_cases ha:a.testBit p=true
      · exact ⟨a,_fMs ..,kR a b p n wp wn ha⟩
      · exact ⟨b,_fMo (_fMs ..),
         jd a b p n wp wn (by cases h:a.testBit p <;> simp_all)⟩
  · exact ⟨w,_fMo (_fMo hU),wp,wn⟩
namespace PackedRect
lemma tb4095 (i:ℕ):(4095:ℕ).testBit i=decide (i < 12):=by
 have e:(4095:ℕ)=2 ^ 12 - 1:=by norm_num
 rw [e,_t2p]
def tb (w e:ℕ):Bool:=!(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)
lemma tb_eq (w e:ℕ):tb w e=w.testBit e:=by
 have h:Nat.land (Nat.shiftRight w e) 1=1&&&(w>>>e):=Nat.and_comm _ _
 unfold tb Nat.testBit;rw [h];generalize (1&&&w>>>e)=X
 cases X <;> rfl
def rect (x J:ℕ):ℕ → ℕ
 | 0 => 0
 | e+1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
def rectW (x:ℕ):ℕ:=rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12
lemma rect_tb (x J i:ℕ) (hJ:J.testBit i=true):∀ n e:ℕ,e < n → x.testBit e=true → (rect x J n).testBit (12*e+i)=true:=by
 intro n
 induction n with
 | zero => intro e he;omega
 | succ n ih =>
  intro e he hx;show ((cond (tb x n) (J<<<(12*n)) 0)|||rect x J n).testBit (12*e+i)=true;rw [_to];by_cases hen:e=n
  · subst hen
    rw [tb_eq,hx];simp [_tSl,hJ]
  · rw [ih e (by omega) hx]
    simp
lemma rectW_tb (x e i:ℕ) (he:e < 12) (hi:i < 12) (h1:x.testBit e=true) (h2:x.testBit (12+i)=false):(rectW x).testBit (12*e+i)=true:=by
 apply rect_tb _ _ _ _ 12 e he h1;show ((x>>>12)^^^4095).testBit i=true;rw [_tx,_tSr,h2,tb4095];simp [hi]
def full:ℕ:=22300745198530623141535718272648361505980415
lemma full_eq:full=2 ^ 144 - 1:=by norm_num [full]
lemma tb_land (a b q:ℕ):(Nat.land a b).testBit q=(a.testBit q&&b.testBit q) :=
 _ta a b q
lemma tb_lor (a b q:ℕ):(Nat.lor a b).testBit q=(a.testBit q||b.testBit q) :=
 _to a b q
lemma tb_xor (a b q:ℕ):(Nat.xor a b).testBit q=Bool.xor (a.testBit q) (b.testBit q) :=
 _tx a b q
lemma full_tb (q:ℕ):full.testBit q=decide (q < 144):=by
 rw [full_eq,_t2p]
lemma land_sub (h a:ℕ) (H:∀ q,h.testBit q=true → a.testBit q=true):Nat.land h a=h:=by
 apply _nTb;intro q;rw [tb_land]
 cases hh:h.testBit q
 · rfl
 · rw [H q hh];rfl
lemma land_disj (a h:ℕ) (H:∀ q,a.testBit q=true → h.testBit q=true → False):Nat.land a h=0:=by
 apply _nTb;intro q;rw [tb_land,Nat.zero_testBit]
 cases ha:a.testBit q
 · rfl
 · cases hh:h.testBit q
   · rfl
   · exact (H q ha hh).elim
def orS (x s:ℕ):ℕ:=Nat.lor x (Nat.shiftRight x s)
def orSL (x s:ℕ):ℕ:=Nat.lor x (Nat.shiftLeft x s)
lemma orS_tb (x s q:ℕ):(orS x s).testBit q=(x.testBit q||x.testBit (s+q)):=by
 show (x|||x>>>s).testBit q=_
 rw [_to,_tSr]
lemma orSL_tb (x s q:ℕ):(orSL x s).testBit q=(x.testBit q||(decide (s ≤ q)&&x.testBit (q - s))):=by
 show (x|||x<<<s).testBit q=_
 simp only [_to,_tSl,ge_iff_le]
lemma orS_ex (k p x n s:ℕ) (hx:∀ q,x.testBit q=true → ∃ j,j < n∧p.testBit (k*j+q)=true) (q:ℕ) (h:(orS x (k*s)).testBit q=true):∃ j,j < n+s∧p.testBit (k*j+q)=true:=by
 rw [orS_tb,_bOt] at h
 rcases h with h | h
 · obtain ⟨j,hj,hp⟩:=hx q h
   exact ⟨j,by omega,hp⟩
 · obtain ⟨j,hj,hp⟩:=hx _ h
   refine ⟨j+s,by omega,?_⟩
   rw [Nat.mul_add,Nat.add_assoc];exact hp
lemma orSL_ex (k p x n s:ℕ) (hx:∀ q,x.testBit q=true → ∃ j,j < n∧k*j ≤ q∧p.testBit (q - k*j)=true) (q:ℕ) (h:(orSL x (k*s)).testBit q=true):∃ j,j < n+s∧k*j ≤ q∧p.testBit (q - k*j)=true:=by
 rw [orSL_tb,_bOt,_bAt,_dT] at h
 rcases h with h | ⟨hs,h⟩
 · obtain ⟨j,hj,hq,hp⟩:=hx q h
   exact ⟨j,by omega,hq,hp⟩
 · obtain ⟨j,hj,hq,hp⟩:=hx _ h
   have e:q - k*(j+s)=q - k*s - k*j:=by rw [Nat.mul_add];omega
   refine ⟨j+s,by omega,?_,?_⟩
   · rw [Nat.mul_add];omega
   · rw [e];exact hp
def rowM:ℕ:=5445847423328601499764522166702896582657
lemma rowM_tb (q:ℕ) (h:rowM.testBit q=true):q < 144∧q % 12=0:=by
 have hlt:q < 144:=by
  by_contra hq
  have h0:rowM.testBit q=false:=by
   apply _tLt;have h1:rowM < 2 ^ 144:=by norm_num [rowM]
   have h2:(2:ℕ) ^ 144 ≤ 2 ^ q:=_pLp (by norm_num) (by omega)
   omega
  rw [h0] at h;exact _bNc h
 have uR:∀ q:ℕ,q < 144 → rowM.testBit q=true → q % 12=0:=by decide +kernel
 exact ⟨hlt,uR q hlt h⟩
def rowsOf (p:ℕ):ℕ:=Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM
def colsOf (p:ℕ):ℕ:=Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095
def hullC (p:ℕ):ℕ :=
 Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
  (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)
def hull (p:ℕ):ℕ:=hullC (Nat.land p full)
lemma rowsOf_tb (p q:ℕ) (h:(rowsOf p).testBit q=true):(q < 144∧q % 12=0)∧∃ j,j < 12∧p.testBit (j+q)=true:=by
 unfold rowsOf at h;rw [tb_land,_bAt] at h;refine ⟨rowM_tb q h.2,?_⟩
 have h0:∀ q,p.testBit q=true → ∃ j,j < 1∧p.testBit (1*j+q)=true :=
  fun q hq => ⟨0,by norm_num,by simpa using hq⟩
 have h1:=orS_ex 1 p _ 1 6 h0;have h2:=orS_ex 1 p _ _ 3 h1;have h3:=orS_ex 1 p _ _ 1 h2;have h4:=orS_ex 1 p _ _ 1 h3;obtain ⟨j,hj,hp⟩:=h4 q h.1;exact ⟨j,by omega,by simpa using hp⟩
lemma colsOf_tb (p q:ℕ) (h:(colsOf p).testBit q=true):q < 12∧∃ j,j < 16∧p.testBit (12*j+q)=true:=by
 unfold colsOf at h;rw [tb_land,_bAt,tb4095,_dT] at h;refine ⟨h.2,?_⟩
 have h0:∀ q,p.testBit q=true → ∃ j,j < 1∧p.testBit (12*j+q)=true :=
  fun q hq => ⟨0,by norm_num,by simpa using hq⟩
 have h1:=orS_ex 12 p _ 1 8 h0;have h2:=orS_ex 12 p _ _ 4 h1;have h3:=orS_ex 12 p _ _ 2 h2;have h4:=orS_ex 12 p _ _ 1 h3;obtain ⟨j,hj,hp⟩:=h4 q h.1;exact ⟨j,by omega,hp⟩
lemma hullC_spec (p:ℕ) (hp:∀ q,p.testBit q=true → q < 144) (q:ℕ) (h:(hullC p).testBit q=true):q < 144∧∃ i e',i < 12∧e' < 12∧p.testBit (12*(q / 12)+i)=true∧p.testBit (12*e'+q % 12)=true:=by
 unfold hullC at h;rw [tb_land,_bAt] at h;obtain ⟨hR,hC⟩:=h
 have r0:∀ q,(rowsOf p).testBit q=true →
  ∃ j,j < 1∧1*j ≤ q∧(rowsOf p).testBit (q - 1*j)=true :=
  fun q hq => ⟨0,by norm_num,by omega,by simpa using hq⟩
 have r1:=orSL_ex 1 (rowsOf p) _ 1 6 r0;have r2:=orSL_ex 1 (rowsOf p) _ _ 3 r1;have r3:=orSL_ex 1 (rowsOf p) _ _ 1 r2;have r4:=orSL_ex 1 (rowsOf p) _ _ 1 r3;obtain ⟨j,hj,hjq,hr⟩:=r4 q hR;obtain ⟨⟨hb,hm⟩,i,hi,hpi⟩:=rowsOf_tb p _ hr
 have c0:∀ q,(colsOf p).testBit q=true →
  ∃ j,j < 1∧12*j ≤ q∧(colsOf p).testBit (q - 12*j)=true :=
  fun q hq => ⟨0,by norm_num,by omega,by simpa using hq⟩
 have c1:=orSL_ex 12 (colsOf p) _ 1 8 c0;have c2:=orSL_ex 12 (colsOf p) _ _ 4 c1;have c3:=orSL_ex 12 (colsOf p) _ _ 2 c2;have c4:=orSL_ex 12 (colsOf p) _ _ 1 c3;obtain ⟨j',hj',hjq',hc⟩:=c4 q hC;obtain ⟨hlt,e',he',hpe⟩:=colsOf_tb p _ hc;have e1:i+(q - 1*j)=12*(q / 12)+i:=by omega
 have e2:q - 12*j'=q % 12:=by omega
 rw [e1] at hpi;rw [e2] at hpe;have hb':=hp _ hpe;exact ⟨by omega,i,e',hi,by omega,hpi,hpe⟩
lemma qbz (p q:ℕ) (h:(hull p).testBit q=true):q < 144∧∃ i e',i < 12∧e' < 12∧p.testBit (12*(q / 12)+i)=true∧p.testBit (12*e'+q % 12)=true:=by
 have hp:∀ q,(Nat.land p full).testBit q=true → q < 144:=by
  intro q hq;rw [tb_land,full_tb,_bAt,_dT] at hq;exact hq.2
 obtain ⟨h1,i,e',hi,he,ha,hb⟩:=hullC_spec _ hp q h;rw [tb_land,_bAt] at ha hb;exact ⟨h1,i,e',hi,he,ha.1,hb.1⟩
def tw:List ℕ → ℕ → ℕ → ℕ
 | [],_,t => t
 | a :: l,o,t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
def priv (t a:ℕ):ℕ:=hull (Nat.land a (Nat.xor t full))
def hullsOK (t:ℕ):List ℕ → ℕ → Bool
 | [],_ => true
 | a :: l,acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
  (Nat.beq (Nat.land acc (priv t a)) 0&&hullsOK t l (Nat.lor acc (priv t a)))
def avOK1 (as:List ℕ):Bool:=hullsOK (tw as 0 0) as 0
def rectOK1 (l:List ℕ):Bool:=avOK1 (l.map rectW)
def IsRect (R:ℕ → Prop):Prop :=
 ∀ e i e' i':ℕ,e < 12 → i < 12 → e' < 12 → i' < 12 →
  R (12*e+i) → R (12*e'+i') → R (12*e+i')
def Part (zs:List ((ℕ → Prop) × ℕ)):Prop :=
 (∀ z ∈ zs,IsRect z.1) ∧
 (∀ z ∈ zs,∀ q,z.1 q → q < 144) ∧
 (zs.Pairwise (fun z z' => ∀ q,z.1 q → z'.1 q → False)) ∧
 (∀ q,q < 144 → ∃ z ∈ zs,z.1 q) ∧
 (∀ z ∈ zs,∀ q,z.1 q → z.2.testBit q=true)
lemma Part.rect {zs:List ((ℕ → Prop) × ℕ)} (h:Part zs):∀ z ∈ zs,IsRect z.1:=h.1
lemma Part.disj {zs:List ((ℕ → Prop) × ℕ)} (h:Part zs):zs.Pairwise (fun z z' => ∀ q,z.1 q → z'.1 q → False):=h.2.2.1
lemma Part.cov {zs:List ((ℕ → Prop) × ℕ)} (h:Part zs):∀ q,q < 144 → ∃ z ∈ zs,z.1 q:=h.2.2.2.1
lemma Part.sub {zs:List ((ℕ → Prop) × ℕ)} (h:Part zs):∀ z ∈ zs,∀ q,z.1 q → z.2.testBit q=true:=h.2.2.2.2
lemma pw_forall {α:Type} {R:α → α → Prop} (hs:∀ a b,R a b → R b a):∀ l:List α,l.Pairwise R → ∀ a ∈ l,∀ b ∈ l,a≠b → R a b:=by
 intro l
 induction l with
 | nil => intro _ a ha;simp at ha
 | cons x l ih =>
  intro h a ha b hb hab;rw [List.pairwise_cons] at h
  rcases _mCn.mp ha with ha' | ha'
  · rcases _mCn.mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · rw [ha'];exact h.1 b hb'
  · rcases _mCn.mp hb with hb' | hb'
    · rw [hb'];exact hs _ _ (h.1 a ha')
    · exact ih h.2 a ha' b hb' hab
lemma tw_spec (q:ℕ):∀ (as:List ℕ) (o t:ℕ),(tw as o t).testBit q=false → t.testBit q=false∧(o.testBit q=true → ∀ a ∈ as,a.testBit q=false)∧as.Pairwise (fun a b => ¬ (a.testBit q=true∧b.testBit q=true)):=by
 intro as
 induction as with
 | nil => intro o t h;exact ⟨h,fun _ a ha => by simp at ha,List.Pairwise.nil⟩
 | cons a l ih =>
  intro o t h;obtain ⟨h1,h2,h3⟩:=ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h;rw [tb_lor,Bool.or_eq_false_iff,tb_land] at h1;refine ⟨h1.1,?_,?_⟩
  · intro ho b hb
    rcases _mCn.mp hb with rfl | hb
    · have h4:=h1.2
      rw [ho] at h4;simpa using h4
    · exact h2 (by rw [tb_lor,ho];rfl) b hb
  · refine List.pairwise_cons.mpr ⟨?_,h3⟩
    intro b hb hab;have h4:=h2 (by rw [tb_lor,hab.1];simp) b hb
    rw [h4] at hab;exact _bNc hab.2
lemma priv_in {zs:List ((ℕ → Prop) × ℕ)} (hP:Part zs):∀ z ∈ zs,∀ q,(priv (tw (zs.map snd) 0 0) z.2).testBit q=true → z.1 q:=by
 intro z hz q hq;obtain ⟨qbA,i,e',hi,he',ha,hb⟩:=qbz _ q hq
 have key:∀ x,x < 144 →
  (Nat.land z.2 (Nat.xor (tw (zs.map snd) 0 0) full)).testBit x=true → z.1 x:=by
  intro x hx yb;rw [tb_land,tb_xor,full_tb,_bAt] at yb;obtain ⟨hzx,ht⟩:=yb;have ht':(tw (zs.map snd) 0 0).testBit x=false:=by simpa [hx] using ht
  obtain ⟨_,_,hpw⟩:=tw_spec x _ 0 0 ht';rw [List.pairwise_map] at hpw;obtain ⟨z',hz',hzq⟩:=hP.cov x hx;by_cases hzz:z'=z
  · rw [← hzz];exact hzq
  · exfalso
    exact pw_forall (fun a b h h' => h ⟨h'.2,h'.1⟩) zs hpw z' hz' z hz hzz
     ⟨hP.sub z' hz' x hzq,hzx⟩
 have h1:=key _ (by omega) ha
 have h2:=key _ (by omega) hb
 have h3:=hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
  h1 h2
 rwa [Nat.div_add_mod] at h3
lemma hullsOK_sound (t:ℕ):∀ (zs:List ((ℕ → Prop) × ℕ)) (acc:ℕ),(∀ z ∈ zs,∀ q,(priv t z.2).testBit q=true → z.1 q) → (∀ z ∈ zs,∀ q,z.1 q → z.2.testBit q=true) → zs.Pairwise (fun z z' => ∀ q,z.1 q → z'.1 q → False) → (∀ q,acc.testBit q=true → ∀ z ∈ zs,¬ z.1 q) → hullsOK t (zs.map snd) acc=true:=by
 intro zs
 induction zs with
 | nil => intros;rfl
 | cons z zs ih =>
  intro acc hh hs hd ha;rw [List.pairwise_cons] at hd;have hz:=hh z _mCs;have e1:=land_sub _ _ (fun q hq => hs z _mCs q (hz q hq))
  have e2:=land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z _mCs (hz q h2))
  have e3:=ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (_mCo _ hz'))
   (fun z' hz' => hs z' (_mCo _ hz')) hd.2 (fun q hq z' hz' qaJ => by
    rw [tb_lor,_bOt] at hq
    rcases hq with hq | hq
    · exact ha q hq z' (_mCo _ hz') qaJ
    · exact hd.1 z' hz' q (hz q hq) qaJ)
  show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) && (Nat.beq (Nat.land acc (priv t z.2)) 0 && hullsOK t (zs.map snd) (Nat.lor acc (priv t z.2))))=true
  rw [e1,e2,e3,Nat.beq_refl];rfl
lemma avOK1_sound {zs:List ((ℕ → Prop) × ℕ)} (hP:Part zs):avOK1 (zs.map snd)=true :=
 hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)
end PackedRect
open PackedRect (tb_land tb_lor tb_xor)
abbrev qG:={ rows:List Nat // rows.length=24 }
def qW (chart:qG) (i:Nat):Nat :=
 chart.val.getD i 0
def z6 (w:qa) (rows:List Nat):qa :=
 List.rec 0 (fun r _ gv => ((w>>>r)&&&1)|||(gv<<<1)) rows
lemma ua (w:qa) (rows:List Nat) (i:Nat) (hi:i < rows.length):(z6 w rows).testBit i=w.testBit (rows.getD i 0):=by
 induction rows generalizing i with
 | nil => simp at hi
 | cons row rows ih =>
  change (((w>>>row)&&&1)|||(z6 w rows<<<1)).testBit i=_;rw [_to,_ta,_tSr,_tSl]
  cases i with
  | zero => simp
  | succ i =>
   have lt:i < rows.length:=by simpa using hi
   simp [ih i lt,Nat.testBit_succ]
def zG (chart:qG) (w:qa):qa:=z6 w chart.val
def zb (goal:qa) (chart:qG):Prop :=
 (∀ i:Fin 12,goal.testBit (qW chart i.val)=true) ∧
 (∀ i:Fin 12,goal.testBit (qW chart (12+i.val))=false)
lemma k6 (chart:qG) (w:qa) {i:Nat} (hi:i < 24):(zG chart w).testBit i=w.testBit (qW chart i):=by
 exact ua w chart.val i (by rw [chart.property];exact hi)
lemma z9 {goal:qa} {chart:qG} (ok:zb goal chart) {i:Nat} (hi:i < 12):goal.testBit (qW chart i)=true:=ok.1 ⟨i,hi⟩
lemma vk {goal:qa} {chart:qG} (ok:zb goal chart) {i:Nat} (hi:i < 12):goal.testBit (qW chart (12+i))=false:=ok.2 ⟨i,hi⟩
lemma kx {goal:qa} {chart:qG} {ws:List qa} (ok:zb goal chart) (nd:ws.Nodup) (kw:v1 goal ws.toFinset):PackedRect.rectOK1 (ws.map (zG chart))=true:=by
 obtain ⟨f,gC,qaI⟩:=kw;let fG:=fun p n => f (qW chart p) (qW chart (12+n))
 let gy:=fun w => ((fun q:Nat => q < 144∧fG (q/12) (q % 12)=w),
  PackedRect.rectW (zG chart w))
 have qaA:PackedRect.Part (ws.map gy):=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨w,_,rfl⟩:=_mMp.mp hz;intro p n p' n' hp hn hp' hn' h h'
    have divmod (a b:Nat) (lt:b < 12) :
     (12*a+b)/12=a∧(12*a+b)%12=b:=by omega
    have h1:=h.2;have h2:=h'.2;rw [(divmod p n hn).1,(divmod p n hn).2] at h1;rw [(divmod p' n' hn').1,(divmod p' n' hn').2] at h2;refine ⟨by omega,?_⟩
    rw [(divmod p n' hn').1,(divmod p n' hn').2];exact (qaI _ _ _ _ (z9 ok hp) (z9 ok hp') (vk ok hn) (vk ok hn') (h1.trans h2.symm)).trans h1
  · intro z hz q hq
    obtain ⟨w,_,rfl⟩:=_mMp.mp hz;exact hq.1
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
  · intro q hq
    have qaB:=(gC _ _ (z9 ok (show q/12 < 12 by omega))
     (vk ok (Nat.mod_lt q (by decide:0 < 12)))).1
    exact ⟨_,_mMp.mpr ⟨_,_mTf.mp qaB,rfl⟩,hq,rfl⟩
  · intro z hz q hq
    obtain ⟨w,_,rfl⟩:=_mMp.mp hz;obtain ⟨yh,fJ⟩:=hq;have hp:q/12 < 12:=by omega
    have hn:q % 12 < 12:=Nat.mod_lt _ (by decide)
    have h:=(gC _ _ (z9 ok hp) (vk ok hn)).2
    change (fG (q/12) (q % 12)).testBit (qW chart (q/12))=true ∧
     (fG (q/12) (q % 12)).testBit (qW chart (12+q % 12))=false at h
    rw [fJ] at h
    have bit:=PackedRect.rectW_tb (zG chart w) (q/12) (q % 12) hp hn
     ((k6 chart w (by omega)).trans h.1)
     ((k6 chart w (by omega)).trans h.2)
    rwa [Nat.div_add_mod] at bit
 have hw:=PackedRect.avOK1_sound qaA;simpa only [PackedRect.rectOK1,List.map_map,Function.comp_def,gy] using hw
def z5 (mask goal:qa) (S:Finset qa):Prop :=
 ∃ sign:qa → Bool,∀ p n,mask.testBit p=true → mask.testBit n=true →
  goal.testBit p=true → goal.testBit n=false →
  ∃ w ∈ S,w.testBit p=sign w∧w.testBit n=!(sign w)
lemma jC {a b:qa} {op sign:Bool} {p n:Nat} (hp:(qe op a b).testBit p=sign) (hn:(qe op a b).testBit n=!sign):(a.testBit p=sign∧a.testBit n=!sign)∨(b.testBit p=sign∧b.testBit n=!sign):=by
 cases op <;> cases sign <;> cases ha:a.testBit p <;> cases hb:b.testBit p <;>
  cases hc:a.testBit n <;> cases hd:b.testBit n <;> simp_all [qe,_ta,_to]
lemma uz {mask a:qa} {p n:Nat} {sign:Bool} (mp:mask.testBit p=true) (mn:mask.testBit n=true) (hp:(mask^^^a).testBit p=sign) (hn:(mask^^^a).testBit n=!sign):a.testBit p=!sign∧a.testBit n=!(!sign):=by
 cases sign <;> cases ha:a.testBit p <;> cases hb:a.testBit n <;> simp_all [_tx]
lemma kX {mask goal:qa} {k t:Nat} {S:Finset qa} (live:LiveWord mask goal k t S) (uW:S.card+t=k+1):z5 mask goal S:=by
 induction k generalizing t S with
 | zero =>
  obtain ⟨_,rfl,_⟩:=live;exact ⟨fun _ => true,fun _ _ _ _ hp hn => ⟨goal,by simp,hp,hn⟩⟩
 | succ k ih =>
  rcases live with ⟨u,U,a,rfl,rfl,_,u8,uN⟩ | ⟨U,a,b,op,rfl,_,_,ab,u8,uN⟩
  · let w:=mask^^^a
    have wf:w ∉ U:=fun hu => u8 (_fMo hu)
    have cap:=(zi uN).2;change (insert w U).card+u ≤ k+1 at cap;rw [_fCn wf] at cap
    have au:a ∉ U:=by
     intro h;rw [_fIe h] at uW;omega
    rw [_fCn au] at uW;obtain ⟨sg,sep⟩:=ih uN (by change (insert w U).card+u=k+1;rw [_fCn wf];omega)
    refine ⟨fun v => if v=a then !(sg w) else sg v,?_⟩
    intro p n mp mn hp hn;obtain ⟨v,hv,vp,vn⟩:=sep p n mp mn hp hn
    rcases _fMi.mp hv with eq | hu
    · subst v
      refine ⟨a,_fMs ..,?_⟩
      simpa [w] using uz mp mn vp vn
    · exact ⟨v,_fMo hu,by simpa [show v≠a from fun e => au (e▸hu)] using vp,
       by simpa [show v≠a from fun e => au (e▸hu)] using vn⟩
  · let w:=qe op a b
    have wf:w ∉ U:=fun h => u8 (_fMo (_fMo h))
    have cap:=(zi uN).2;change (insert w U).card+t ≤ k+1 at cap;rw [_fCn wf] at cap;have ca:=_fCl a (insert b U);have cb:=_fCl b U
    have au:a ∉ U:=by
     intro h;rw [_fIe (_fMo h)] at uW;omega
    have bu:b ∉ U:=by
     intro h;rw [_fIe h] at uW;have:=_fCl a U;omega
    obtain ⟨sg,sep⟩:=ih uN (by change (insert w U).card+t=k+1;rw [_fCn wf];omega)
    refine ⟨fun v => if v=a∨v=b then sg w else sg v,?_⟩
    intro p n mp mn hp hn;obtain ⟨v,hv,vp,vn⟩:=sep p n mp mn hp hn
    rcases _fMi.mp hv with eq | hu
    · subst v
      rcases jC vp vn with h | h
      · exact ⟨a,_fMs ..,by simpa [w] using h⟩
      · exact ⟨b,_fMo (_fMs ..),by simpa [w] using h⟩
    · have na:v≠a:=fun e => au (e▸hu)
      have nb:v≠b:=fun e => bu (e▸hu)
      exact ⟨v,_fMo (_fMo hu),by simpa [na,nb] using vp,
       by simpa [na,nb] using vn⟩
def qH {rows:Nat} (uH:List (BitVec rows)) (g:PEqualNP.CircuitLowerBounds.Gate):BitVec rows :=
 let qaC:=g.inputs.map fun i => uH.getD i 0
 match g.op with
 | PEqualNP.CircuitLowerBounds.GateOp.and => qaC.foldr (·&&&·) (BitVec.allOnes rows)
 | PEqualNP.CircuitLowerBounds.GateOp.or => qaC.foldr (·|||·) 0
 | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(qaC.headD 0)
 | _ => 0
def hcsStep {rows:Nat} (uH:List (BitVec rows)) (g:PEqualNP.CircuitLowerBounds.Gate):List (BitVec rows) :=
 uH ++ [qH uH g]
lemma hcsGetDBit {rows:Nat} (uH:List (BitVec rows)) (i:Nat) (k:Nat):(uH.getD k 0).getLsbD i=(uH.map fun w => w.getLsbD i).getD k false:=by
 simp only [_gDe,List.getElem?_map]
 cases uH[k]? <;> simp
lemma j6 {rows:Nat} (xs:List (BitVec rows)) (i:Fin rows):(xs.foldr (·&&&·) (BitVec.allOnes rows)).getLsbD i.val=(xs.map fun w => w.getLsbD i.val).all id:=by
 induction xs with
 | nil => simp [i.isLt]
 | cons a t ih => simp only [List.foldr_cons,BitVec.getLsbD_and,_lMc,List.all_cons,id_eq,ih]
lemma uF {rows:Nat} (xs:List (BitVec rows)) (i:Fin rows):(xs.foldr (·|||·) 0).getLsbD i.val=(xs.map fun w => w.getLsbD i.val).any id:=by
 induction xs with
 | nil => simp
 | cons a t ih => simp only [List.foldr_cons,BitVec.getLsbD_or,_lMc,List.any_cons,id_eq,ih]
lemma ug {rows:Nat} (uH:List (BitVec rows)) (i:Fin rows) (g:PEqualNP.CircuitLowerBounds.Gate) (hop:g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,PEqualNP.CircuitLowerBounds.GateOp.or,PEqualNP.CircuitLowerBounds.GateOp.not}:Set PEqualNP.CircuitLowerBounds.GateOp)):(qH uH g).getLsbD i.val=g.op.eval (g.inputs.map fun k => (uH.map fun w => w.getLsbD i.val).getD k false):=by
 obtain ⟨op,ins⟩:=g;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 rcases hop with rfl | rfl | rfl
 · simp only [qH,PEqualNP.CircuitLowerBounds.GateOp.eval,j6,List.map_map]
   congr 1
   apply List.map_congr_left;intro k _;exact hcsGetDBit uH i.val k
 · simp only [qH,PEqualNP.CircuitLowerBounds.GateOp.eval,uF,List.map_map]
   congr 1
   apply List.map_congr_left;intro k _;exact hcsGetDBit uH i.val k
 · simp only [qH,PEqualNP.CircuitLowerBounds.GateOp.eval,BitVec.getLsbD_not,i.isLt,decide_true,_bTa]
   cases ins with
   | nil => simp
   | cons k _ => simp only [_lMc,List.headD_cons,hcsGetDBit]
lemma hcsFoldBits {rows:Nat} (uH:List (BitVec rows)) (i:Fin rows) (gs:List PEqualNP.CircuitLowerBounds.Gate) (f7:∀ g ∈ gs,g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,PEqualNP.CircuitLowerBounds.GateOp.or,PEqualNP.CircuitLowerBounds.GateOp.not}:Set PEqualNP.CircuitLowerBounds.GateOp)∧g.inputs.length ≤ 2):(gs.foldl hcsStep uH).map (fun w => w.getLsbD i.val)=gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) (uH.map fun w => w.getLsbD i.val):=by
 induction gs generalizing uH with
 | nil => rfl
 | cons g gs ih =>
  simp only [List.foldl_cons]
  have yK:(hcsStep uH g).map (fun w => w.getLsbD i.val) =
   (uH.map fun w => w.getLsbD i.val) ++
    [g.op.eval (g.inputs.map fun k => (uH.map fun w => w.getLsbD i.val).getD k false)]:=by
   simp only [hcsStep,List.map_append,_lMc,List.map_nil,ug uH i g (f7 g _mCs).1]
  rw [ih (hcsStep uH g) (fun g' hg' => f7 g' (_mCo _ hg')),yK]
lemma jP {rows:Nat} (uH:List (BitVec rows)) (g:PEqualNP.CircuitLowerBounds.Gate) (hop:g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,PEqualNP.CircuitLowerBounds.GateOp.or,PEqualNP.CircuitLowerBounds.GateOp.not}:Set PEqualNP.CircuitLowerBounds.GateOp)) (yL:g.inputs.length ≤ 2):q0 (fullMask rows) (uH.map BitVec.toNat) (qH uH g).toNat:=by
 obtain ⟨op,ins⟩:=g;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop;have qbn:qi (fullMask rows) (uH.map BitVec.toNat) 0:=inl rfl
 have qdu:qi (fullMask rows) (uH.map BitVec.toNat) (fullMask rows) :=
  inr (inl rfl)
 rcases hop with rfl | rfl | rfl
 · cases ins with
   | nil => exact va (by simpa [qH,fullMask] using qdu)
   | cons a t =>
    cases t with
    | nil => exact va (by simpa [qH] using zF uH a)
    | cons b t =>
     cases t with
     | nil =>
      exact inr ⟨_,_,zF uH a,zF uH b,
       inl (by simp [qH,BitVec.toNat_and])⟩
     | cons c t => simp at yL
 · cases ins with
   | nil => exact va (by simpa [qH] using qbn)
   | cons a t =>
    cases t with
    | nil => exact va (by simpa [qH] using zF uH a)
    | cons b t =>
     cases t with
     | nil =>
      exact inr ⟨_,_,zF uH a,zF uH b,
       inr (by simp [qH,BitVec.toNat_or])⟩
     | cons c t => simp at yL
 · cases ins with
   | nil => exact inl ⟨0,qbn,by simpa [qH] using kH (0:BitVec rows)⟩
   | cons a _ => exact inl ⟨_,zF uH a,by simpa [qH] using kH (uH.getD a 0)⟩
lemma hcsBuilds {rows:Nat} (uH:List (BitVec rows)) (gs:List PEqualNP.CircuitLowerBounds.Gate) (f7:∀ g ∈ gs,g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,PEqualNP.CircuitLowerBounds.GateOp.or,PEqualNP.CircuitLowerBounds.GateOp.not}:Set PEqualNP.CircuitLowerBounds.GateOp)∧g.inputs.length ≤ 2):∃ vs,vs.length=gs.length∧qB (fullMask rows) (uH.map BitVec.toNat) vs∧∀ v ∈ gs.foldl hcsStep uH,v.toNat ∈ vs ++ uH.map BitVec.toNat:=by
 induction gs generalizing uH with
 | nil => exact ⟨[],rfl,trivial,fun _ h => _mMm h⟩
 | cons g gs ih =>
  let v:=qH uH g;have hg:=f7 g _mCs;obtain ⟨xs,len,build,sub⟩:=ih (hcsStep uH g) (fun g' hg' => f7 g' (_mCo _ hg'))
  have eq:(hcsStep uH g).map BitVec.toNat=uH.map BitVec.toNat ++ [v.toNat]:=by
   simp [hcsStep,v]
  rw [eq] at build;refine ⟨v.toNat :: xs,by simp [len],⟨jP uH g hg.1 hg.2,jD ?_ build⟩,?_⟩
  · intro u hu;exact inr (inr (by simpa [or_comm] using hu))
  · intro u hu;have m:=sub u hu;rw [eq] at m
    simpa [_mAp,or_assoc,or_left_comm,or_comm] using m
lemma hcsLowerEq {m1 m2 g1 g2 min:Nat} {b1 b2:List qa} (hm:m1=m2) (hb:b1=b2) (hg:g1=g2) (h:Lower m1 b1 g1 min):Lower m2 b2 g2 min:=by
 subst hm;subst hb;subst hg;exact h
noncomputable section
open Nat (land lor xor beq blt ble add sub mul shiftLeft shiftRight)
lemma land_eq (a b:Nat):land a b=a&&&b:=rfl
lemma lor_eq (a b:Nat):lor a b=a|||b:=rfl
lemma xor_eq (a b:Nat):xor a b=a^^^b:=rfl
lemma add_eq (a b:Nat):add a b=a+b:=rfl
lemma sub_eq (a b:Nat):sub a b=a - b:=rfl
lemma mul_eq (a b:Nat):mul a b=a*b:=rfl
lemma jc (a b:Nat):Nat.div a b=a / b:=rfl
lemma kL (a b:Nat):Nat.mod a b=a % b:=rfl
lemma shl_eq (a b:Nat):shiftLeft a b=a<<<b:=rfl
lemma shr_eq (a b:Nat):shiftRight a b=a>>>b:=rfl
lemma beq_eq_b (a b:Nat):beq a b=(a == b):=rfl
lemma ble_eq_b (a b:Nat):ble a b=decide (a ≤ b):=by
 apply Bool.eq_iff_iff.mpr;simp [_nLe]
lemma blt_eq_b (a b:Nat):blt a b=decide (a < b):=by
 apply Bool.eq_iff_iff.mpr;simp [_nLt]
def qc {α:Type} (w:Nat) (k:Nat → α):α :=
 Nat.rec (k 0) (fun n _ => k (Nat.succ n)) w
lemma qd {α:Type} (w:Nat) (k:Nat → α):qc w k=k w:=by
 cases w <;> rfl
def zq {α:Type} (b:Bool) (k:Bool → α):α :=
 Bool.rec (k false) (k true) b
lemma zB {α:Type} (b:Bool) (k:Bool → α):zq b k=k b:=by
 cases b <;> rfl
def zH {α:Type} (xs:List α) (k:List α → Bool):Bool :=
 (List.rec (motive:=fun _ => (List α → Bool) → Bool) (fun f => f [])
  (fun a _ uJ f => uJ fun uL => f (a :: uL)) xs) k
lemma vl {α:Type} (xs:List α) (k:List α → Bool):zH xs k=k xs:=by
 induction xs generalizing k with
 | nil => rfl
 | cons a xs ih => exact ih _
def ze {α:Type} (xs:List Nat) (k:List Nat → α):α :=
 (List.rec (motive:=fun _ => (List Nat → α) → α) (fun f => f [])
  (fun w _ uJ f => qc w fun v => uJ fun uL => f (v :: uL)) xs) k
lemma z4 {α:Type} (xs:List Nat) (k:List Nat → α):ze xs k=k xs:=by
 induction xs generalizing k with
 | nil => rfl
 | cons w ws ih =>
  change qc w (fun v => ze ws (fun uL => k (v :: uL)))=_
  rw [qd,ih]
def vt {α:Type} (b:Bound) (k:Bound → α):α :=
 let (m,st,lo,g):=b
 qc m fun m => qc lo fun lo => qc g fun g =>
  ze st fun st => k (m,st,lo,g)
lemma jK {α:Type} (b:Bound) (k:Bound → α):vt b k=k b:=by
 rcases b with ⟨m,st,lo,g⟩
 simp only [vt,qd,z4]
def vL {α:Type} (bs:List Bound) (k:List Bound → α):α :=
 (List.rec (motive:=fun _ => (List Bound → α) → α) (fun f => f [])
  (fun b _ uJ f => vt b fun b => uJ fun uL => f (b :: uL)) bs) k
lemma jk {α:Type} (bs:List Bound) (k:List Bound → α):vL bs k=k bs:=by
 induction bs generalizing k with
 | nil => rfl
 | cons b bs ih =>
  change vt b (fun b' => vL bs (fun uL => k (b' :: uL)))=_
  rw [jK,ih]
def qC (gv width qay:Nat):Nat :=
 land (shiftRight gv (mul width qay)) (sub (shiftLeft 1 width) 1)
def tbF (w i:Nat):Bool :=
 !(beq (land (shiftRight w i) 1) 0)
lemma zo (w i:Nat):tbF w i=w.testBit i:=PackedRect.tb_eq w i
def zz (w:Nat) (rs:List Nat):Nat :=
 List.rec 0 (fun r _ acc => lor (land (shiftRight w r) 1) (shiftLeft acc 1)) rs
lemma ue (w:Nat) (rs:List Nat) (j:Nat) (hj:j < rs.length):(zz w rs).testBit j=w.testBit (rs.getD j 0):=by
 induction rs generalizing j with
 | nil => simp at hj
 | cons r rs ih =>
  change (((w>>>r)&&&1)|||(zz w rs<<<1)).testBit j=_;rw [_to,_ta,_tSr,_tSl]
  cases j with
  | zero => simp
  | succ j => simp [ih j (by simpa using hj),Nat.testBit_succ]
lemma k2 (w:Nat) (rs:List Nat):zz w rs < 2 ^ rs.length:=by
 induction rs with
 | nil => simp [zz]
 | cons r rs ih =>
  change (((w>>>r)&&&1)|||(zz w rs<<<1)) < 2 ^ (rs.length+1);apply Nat.or_lt_two_pow
  · have:(w>>>r)&&&1 ≤ 1:=Nat.and_le_right
    have:2 ≤ 2 ^ (rs.length+1):=by rw [Nat.pow_succ];have:=Nat.two_pow_pos rs.length;omega
    omega
  · rw [_sLe,Nat.pow_succ];omega
def zD (qax uK w:Nat) (ps:List Nat):Nat :=
 List.rec 0 (fun p _ acc => lor (cond (tbF w p) qax 0) (shiftLeft acc uK)) ps
lemma uB (uK w:Nat) (ps:List Nat) (i j:Nat) (hi:i < ps.length) (hj:j < uK):(zD (2 ^ uK - 1) uK w ps).testBit (i*uK+j)=w.testBit (ps.getD i 0):=by
 induction ps generalizing i with
 | nil => simp at hi
 | cons p ps ih =>
  change ((cond (tbF w p) (2 ^ uK - 1) 0)|||(zD (2 ^ uK - 1) uK w ps<<<uK)).testBit (i*uK+j)=_;rw [_to,_tSl,zo]
  cases i with
  | zero =>
   have hlt:¬ uK ≤ j:=by omega
   cases hw:w.testBit p <;> simp [hlt,_t2p,hj,hw]
  | succ i =>
   have hge:uK ≤ (i+1)*uK+j:=by rw [Nat.succ_mul];omega
   have yo:(i+1)*uK+j - uK=i*uK+j:=by rw [Nat.succ_mul];omega
   have qbB:¬ (i+1)*uK+j < uK:=by omega
   have h0:(cond (w.testBit p) (2 ^ uK - 1) 0).testBit ((i+1)*uK+j)=false:=by
    cases w.testBit p <;> simp [_t2p,qbB]
   rw [h0,_bFo,_dTt hge,_bTa,yo];exact ih i (by simpa using hi)
lemma jr (uK w:Nat) (ps:List Nat):zD (2 ^ uK - 1) uK w ps < 2 ^ (ps.length*uK):=by
 induction ps with
 | nil => simp [zD]
 | cons p ps ih =>
  change ((cond (tbF w p) (2 ^ uK - 1) 0)|||(zD (2 ^ uK - 1) uK w ps<<<uK)) < 2 ^ ((ps.length+1)*uK);have hp:0 < 2 ^ uK:=Nat.two_pow_pos uK
  have f8:2 ^ ((ps.length+1)*uK)=2 ^ (ps.length*uK)*2 ^ uK:=by
   rw [Nat.add_mul,Nat.one_mul,Nat.pow_add]
  apply Nat.or_lt_two_pow
  · rw [f8]
    have h1:cond (tbF w p) (2 ^ uK - 1) 0 < 2 ^ uK:=by
     cases tbF w p
     · exact hp
     · change 2 ^ uK - 1 < 2 ^ uK;omega
    have h2:1 ≤ 2 ^ (ps.length*uK):=Nat.two_pow_pos _
    calc cond (tbF w p) (2 ^ uK - 1) 0 < 1*2 ^ uK:=by simpa using h1
     _ ≤ 2 ^ (ps.length*uK)*2 ^ uK:=Nat.mul_le_mul_right _ h2
  · rw [f8,_sLe]
    exact Nat.mul_lt_mul_of_pos_right ih hp
def zu (negWord uK:Nat) (ps:List Nat):Nat :=
 List.rec 0 (fun _ _ acc => lor negWord (shiftLeft acc uK)) ps
lemma jT (negWord uK:Nat) (yC:negWord < 2 ^ uK) (ps:List Nat) (i j:Nat) (hi:i < ps.length) (hj:j < uK):(zu negWord uK ps).testBit (i*uK+j)=negWord.testBit j:=by
 induction ps generalizing i with
 | nil => simp at hi
 | cons _ ps ih =>
  change (negWord|||(zu negWord uK ps<<<uK)).testBit (i*uK+j)=_;rw [_to,_tSl]
  cases i with
  | zero =>
   have hlt:¬ uK ≤ j:=by omega
   simp [hlt]
  | succ i =>
   have hge:uK ≤ (i+1)*uK+j:=by rw [Nat.succ_mul];omega
   have yo:(i+1)*uK+j - uK=i*uK+j:=by rw [Nat.succ_mul];omega
   have h0:negWord.testBit ((i+1)*uK+j)=false :=
    _tLt (_lLe yC (_pLp (by decide) hge))
   rw [h0,_bFo,_dTt hge,_bTa,yo];exact ih i (by simpa using hi)
lemma uv (negWord uK:Nat) (yC:negWord < 2 ^ uK) (ps:List Nat):zu negWord uK ps < 2 ^ (ps.length*uK):=by
 induction ps with
 | nil => simp [zu]
 | cons _ ps ih =>
  change (negWord|||(zu negWord uK ps<<<uK)) < 2 ^ ((ps.length+1)*uK);have hp:0 < 2 ^ uK:=Nat.two_pow_pos uK
  have f8:2 ^ ((ps.length+1)*uK)=2 ^ (ps.length*uK)*2 ^ uK:=by
   rw [Nat.add_mul,Nat.one_mul,Nat.pow_add]
  apply Nat.or_lt_two_pow
  · rw [f8]
    have h2:1 ≤ 2 ^ (ps.length*uK):=Nat.two_pow_pos _
    calc negWord < 1*2 ^ uK:=by simpa using yC
     _ ≤ 2 ^ (ps.length*uK)*2 ^ uK:=Nat.mul_le_mul_right _ h2
  · rw [f8,_sLe]
    exact Nat.mul_lt_mul_of_pos_right ih hp
def qb (ps ns:List Nat) (w:Nat):Nat × Nat :=
 (zD (2 ^ ns.length - 1) ns.length w ps,zu (zz w ns) ns.length ps)
lemma qJ (ps ns:List Nat) (w i j:Nat) (hi:i < ps.length) (hj:j < ns.length):(qb ps ns w).1.testBit (i*ns.length+j)=w.testBit (ps.getD i 0) :=
 uB ns.length w ps i j hi hj
lemma qK (ps ns:List Nat) (w i j:Nat) (hi:i < ps.length) (hj:j < ns.length):(qb ps ns w).2.testBit (i*ns.length+j)=w.testBit (ns.getD j 0):=by
 rw [qb,jT _ _ (k2 w ns) ps i j hi hj,ue w ns j hj]
lemma zl (ps ns:List Nat) (w:Nat):(qb ps ns w).1 < 2 ^ (ps.length*ns.length) :=
 jr ns.length w ps
lemma zr (ps ns:List Nat) (w:Nat):(qb ps ns w).2 < 2 ^ (ps.length*ns.length) :=
 uv _ ns.length (k2 w ns) ps
lemma qZ {P N k:Nat} (hk:k < P*N):0 < N∧k / N < P∧k % N < N∧k / N*N+k % N=k:=by
 have hnp:0 < N:=Nat.pos_of_ne_zero fun h => by simp [h] at hk
 exact ⟨hnp,Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]),Nat.mod_lt k hnp,by rw [Nat.mul_comm];exact Nat.div_add_mod k N⟩
lemma ji (ps ns:List Nat) (x y:Nat):qb ps ns (land x y)=(land (qb ps ns x).1 (qb ps ns y).1,land (qb ps ns x).2 (qb ps ns y).2):=by
 apply Prod.ext <;> apply _nTb <;> intro k <;> rw [tb_land]
 · by_cases hk:k < ps.length*ns.length
   · obtain ⟨_,hi,hj,heq⟩:=qZ hk
     rw [← heq,qJ _ _ _ _ _ hi hj,qJ _ _ _ _ _ hi hj,qJ _ _ _ _ _ hi hj,tb_land]
   · have hle:2 ^ (ps.length*ns.length) ≤ 2 ^ k:=_pLp (by decide) (by omega)
     rw [_tLt (_lLe (zl _ _ _) hle),_tLt (_lLe (zl _ _ _) hle),_bFa]
 · by_cases hk:k < ps.length*ns.length
   · obtain ⟨_,hi,hj,heq⟩:=qZ hk
     rw [← heq,qK _ _ _ _ _ hi hj,qK _ _ _ _ _ hi hj,qK _ _ _ _ _ hi hj,tb_land]
   · have hle:2 ^ (ps.length*ns.length) ≤ 2 ^ k:=_pLp (by decide) (by omega)
     rw [_tLt (_lLe (zr _ _ _) hle),_tLt (_lLe (zr _ _ _) hle),_bFa]
lemma kq (ps ns:List Nat) (x y:Nat):qb ps ns (lor x y)=(lor (qb ps ns x).1 (qb ps ns y).1,lor (qb ps ns x).2 (qb ps ns y).2):=by
 apply Prod.ext <;> apply _nTb <;> intro k <;> rw [tb_lor]
 · by_cases hk:k < ps.length*ns.length
   · obtain ⟨_,hi,hj,heq⟩:=qZ hk
     rw [← heq,qJ _ _ _ _ _ hi hj,qJ _ _ _ _ _ hi hj,qJ _ _ _ _ _ hi hj,tb_lor]
   · have hle:2 ^ (ps.length*ns.length) ≤ 2 ^ k:=_pLp (by decide) (by omega)
     rw [_tLt (_lLe (zl _ _ _) hle),_tLt (_lLe (zl _ _ _) hle),_tLt (_lLe (zl _ _ _) hle),_bFo]
 · by_cases hk:k < ps.length*ns.length
   · obtain ⟨_,hi,hj,heq⟩:=qZ hk
     rw [← heq,qK _ _ _ _ _ hi hj,qK _ _ _ _ _ hi hj,qK _ _ _ _ _ hi hj,tb_lor]
   · have hle:2 ^ (ps.length*ns.length) ≤ 2 ^ k:=_pLp (by decide) (by omega)
     rw [_tLt (_lLe (zr _ _ _) hle),_tLt (_lLe (zr _ _ _) hle),_tLt (_lLe (zr _ _ _) hle),_bFo]
lemma ku {mask:Nat} {ps ns:List Nat} (hp:∀ i < ps.length,mask.testBit (ps.getD i 0)=true) (hn:∀ j < ns.length,mask.testBit (ns.getD j 0)=true) (x:Nat):qb ps ns (xor mask x)=(xor (2 ^ (ps.length*ns.length) - 1) (qb ps ns x).1,xor (2 ^ (ps.length*ns.length) - 1) (qb ps ns x).2):=by
 apply Prod.ext <;> apply _nTb <;> intro k <;> rw [tb_xor,_t2p]
 · by_cases hk:k < ps.length*ns.length
   · obtain ⟨_,hi,hj,heq⟩:=qZ hk
     rw [← heq,qJ _ _ _ _ _ hi hj,qJ _ _ _ _ _ hi hj,tb_xor,hp _ hi,heq,_dTt hk]
   · have hle:2 ^ (ps.length*ns.length) ≤ 2 ^ k:=_pLp (by decide) (by omega)
     rw [_tLt (_lLe (zl _ _ _) hle),_tLt (_lLe (zl _ _ _) hle),_dFf hk];rfl
 · by_cases hk:k < ps.length*ns.length
   · obtain ⟨_,hi,hj,heq⟩:=qZ hk
     rw [← heq,qK _ _ _ _ _ hi hj,qK _ _ _ _ _ hi hj,tb_xor,hn _ hj,heq,_dTt hk]
   · have hle:2 ^ (ps.length*ns.length) ≤ 2 ^ k:=_pLp (by decide) (by omega)
     rw [_tLt (_lLe (zr _ _ _) hle),_tLt (_lLe (zr _ _ _) hle),_dFf hk];rfl
def zd (mask op x y:Nat):Nat :=
 cond (beq op 0) (land x y) (cond (beq op 1) (lor x y) (xor mask x))
def qg (w:Nat) (ws:List Nat):Bool :=
 List.rec false (fun a _ uJ => beq w a||uJ) ws
lemma qV (w:Nat) (ws:List Nat):qg w ws=true↔w ∈ ws:=by
 induction ws with
 | nil => simp [qg]
 | cons a ws ih =>
  change (beq w a||qg w ws)=true↔_;simp [ih]
def z3 (w:Nat) (ws:List Nat):List Nat :=
 List.rec [w] (fun a uN uJ => cond (ble w a) (w :: a :: uN) (a :: uJ)) ws
lemma kV (w:Nat) (ws:List Nat):z3 w ws=ql w ws:=by
 induction ws with
 | nil => rfl
 | cons a ws ih =>
  change cond (ble w a) (w :: a :: ws) (a :: z3 w ws) =
   if w ≤ a then w :: a :: ws else a :: ql w ws
  rw [ih,ble_eq_b];by_cases h:w ≤ a <;> simp [h]
def z0 (w:Nat) (ws:List Nat):List Nat :=
 List.rec [] (fun a uN uJ => cond (beq a w) uN (a :: uJ)) ws
lemma kl (w:Nat) (ws:List Nat):z0 w ws=ws.erase w:=by
 induction ws with
 | nil => rfl
 | cons a ws ih =>
  change cond (beq a w) ws (a :: z0 w ws)=(a :: ws).erase w;rw [ih,_eCn,beq_eq_b]
  cases a == w <;> simp
def qo (ws:List Nat) (keep0 keep1:Bool) (x y:Nat):List Nat :=
 let ws1:=cond keep0 ws (z0 x ws)
 cond keep1 ws1 (z0 y ws1)
lemma qL (ws:List Nat) (k0 k1:Bool) (x y:Nat):qo ws k0 k1 x y=qf k1 y (qf k0 x ws):=by
 cases k0 <;> cases k1 <;> simp [qo,qf,kl]
def zO (xs ys:List Nat):Bool :=
 (List.rec (motive:=fun _ => List Nat → Bool)
  (fun ys => List.rec true (fun _ _ _ => false) ys)
  (fun a _ uJ ys => List.rec false (fun b bs _ => beq a b&&uJ bs) ys) xs) ys
lemma ky (xs ys:List Nat):zO xs ys=true↔xs=ys:=by
 induction xs generalizing ys with
 | nil => cases ys <;> simp [zO]
 | cons a xs ih =>
  cases ys with
  | nil => simp [zO]
  | cons b ys =>
   change (beq a b&&zO xs ys)=true↔_;simp [ih]
def vT (mask:Nat) (ws:List Nat):Bool :=
 List.rec true (fun w uN uJ => beq (land w mask) w&&!qg w uN&&uJ) ws
lemma j4 {mask:Nat} {ws:List Nat} (h:vT mask ws=true):ws.Nodup∧∀ w ∈ ws,qE mask w:=by
 induction ws with
 | nil => simp
 | cons w ws ih =>
  change (beq (land w mask) w&&!qg w ws&&vT mask ws)=true at h;simp only [_bAt,_bNe] at h;have ⟨nd,hm⟩:=ih h.2;have yH:w ∉ ws:=fun mem => by rw [(qV w ws).mpr mem] at h;exact _bNc h.1.2
  refine ⟨_nCs.mpr ⟨yH,nd⟩,fun v hv => ?_⟩
  rcases _mCn.mp hv with rfl | hv
  · exact _nEq.mp h.1.1
  · exact hm v hv
def qI (a b op uI:Nat):Nat :=
 let uZ:=sub (mul (mul 4 b) b) (mul 2 b)
 cond (beq a b)
  (add (add uZ (mul 8 b)) uI)
  (add (add (add uZ (mul 8 a)) (mul 4 op)) uI)
def zk (uU:Nat):Nat :=
 (Nat.rec (motive:=fun _ => Nat → Nat) (fun b => b)
  (fun i uJ b =>
   qc (add b (shiftLeft 1 i)) fun c =>
   cond (ble (sub (mul (mul 4 c) c) (mul 2 c)) uU) (uJ c) (uJ b)) 4) 0
lemma ui {a b op uI:Nat} (hb:b < 16) (h:(a=b∧op=2∧uI < 2)∨(a < b∧op < 2∧uI < 4)):zk (qI a b op uI)=b:=by
 have hU:treeBlock 0 16 (fun b =>
  treeBlock 0 2 (fun k => beq (zk (qI b b 2 k)) b))=true:=by
  decide +kernel
 have hB:treeBlock 0 16 (fun b =>
  treeBlock 0 b (fun a =>
   treeBlock 0 2 (fun op =>
    treeBlock 0 4 (fun k => beq (zk (qI a b op k)) b))))=true:=by
  decide +kernel
 rcases h with ⟨rfl,rfl,hk⟩ | ⟨hab,hop,hk⟩
 · have h1:=zj (i:=a) hU (_zLe _) (by omega)
   exact _nEq.mp (zj (i:=uI) h1 (_zLe _) (by omega))
 · have h1:=zj (i:=b) hB (_zLe _) (by omega)
   have h2:=zj (i:=a) h1 (_zLe _) (by omega)
   have h3:=zj (i:=op) h2 (_zLe _) (by omega)
   exact _nEq.mp (zj (i:=uI) h3 (_zLe _) (by omega))
structure PackedRows where
 count:Nat
 parentBits:Nat
 tokenBits:Nat
 tokens:Nat
 word:Nat
 ones:Nat
 zeros:Nat
 offsetBits:Nat
 lengthBits:Nat
 offsets:Nat
 lengths:Nat
 references:Nat
def q5 (k x acc:Nat) (uJ:Nat → Nat → Nat):Nat :=
 qc (shiftRight x k) fun s =>
 cond (beq s 0) (uJ x acc) (uJ s (add acc k))
def kp (x:Nat):Nat :=
 qc x fun x =>
 q5 512 x 0 fun x a =>
 q5 256 x a fun x a =>
 q5 128 x a fun x a =>
 q5 64 x a fun x a =>
 q5 32 x a fun x a =>
 q5 16 x a fun x a =>
 q5 8 x a fun x a =>
 q5 4 x a fun x a =>
 q5 2 x a fun x a =>
 q5 1 x a fun _ a => a
def qw (d:PackedRows) (invert:Bool) (i:Nat):Nat :=
 let qbo:=cond invert d.zeros d.ones
 let width:=add d.parentBits 1
 qc (Nat.div i 8) fun gB =>
 qc (qC qbo width gB) fun uZ =>
 qc (Nat.mod i 8) fun qbv =>
 cond (beq qbv 0) uZ (
  let stop:=qC qbo width (add gB 1)
  qc (sub (shiftLeft 1 (sub stop uZ)) 1) fun mask =>
  let bits:=land (shiftRight d.word uZ) mask
  let uH:=cond invert (xor mask bits) bits
  qc (Nat.rec uH (fun _ q => qc q fun q => land q (sub q 1)) qbv) fun v =>
   add uZ (kp (xor v (sub v 1))))
def vd (ws:List Nat) (idx:Nat):Nat :=
 (List.rec (motive:=fun _ => Nat → Nat) (fun _ => 0)
  (fun a _ uJ k => Nat.casesOn k a (fun k' => uJ k')) ws) idx
lemma j2 (ws:List Nat) (idx:Nat):vd ws idx=ws.getD idx 0:=by
 induction ws generalizing idx with
 | nil => cases idx <;> rfl
 | cons a ws ih => cases idx with | zero => rfl | succ k => exact ih k
def vx (base:List Nat) (u5:Nat):List Nat :=
 (List.rec (motive:=fun _ => Nat → List Nat) (fun _ => [])
  (fun word _ uJ bits =>
   qc (shiftRight bits 1) fun bits' =>
   cond (beq (land bits 1) 0) (uJ bits') (word :: uJ bits')) base) u5
lemma uy (base:List Nat) (u5:Nat):vx base u5=qz base u5:=by
 induction base generalizing u5 with
 | nil => rfl
 | cons w ws ih =>
  change qc (shiftRight u5 1) (fun bits' =>
   cond (beq (land u5 1) 0) (vx ws bits') (w :: vx ws bits')) =
   if (u5&&&1) == 0 then qz ws (u5>>>1) else w :: qz ws (u5>>>1)
  rw [qd,ih,beq_eq_b]
  cases (u5&&&1) == 0 <;> rfl
def qN (mask uY:Nat) (yf:qA):Option qA :=
 let (fuel,ws,history):=yf
 let b:=zk uY
 if fuel == 0||ws.length ≤ b then none
 else
  let off:=uY - (4*b*b - 2*b)
  if off < 8*b then
   let a:=off / 8
   let ok:=off % 8
   let x:=ws.getD a 0
   let y:=ws.getD b 0
   let w:=if ok / 4 == 0 then x&&&y else x|||y
   if w == 0||w == mask||ws.contains w then none
   else
    let uL:=qf (ok.testBit 1) y (qf (ok.testBit 0) x ws)
    some (fuel - 1,ql w uL,(w,x,y) :: history)
  else
   let uI:=off - 8*b
   if 2 ≤ uI then none
   else
    let x:=ws.getD b 0
    let w:=mask^^^x
    if w == 0||w == mask||ws.contains w then none
    else
     let uL:=qf (uI.testBit 0) x ws
     some (fuel - 1,ql w uL,(w,x,x) :: history)
lemma ul {mask a b op uI:Nat} {yf:qA} (gQ:b < 16) (h:(a=b∧op=2∧uI < 2)∨(a < b∧op < 2∧uI < 4)):qN mask (qI a b op uI) yf=q4 mask (q9 a b op uI) yf:=by
 rcases yf with ⟨fuel,ws,history⟩
 have hfb:=ui gQ h
 rcases h with ⟨rfl,rfl,hk⟩ | ⟨hab,hop,hk⟩
 · obtain ⟨f1,f2,f3,f4⟩:=zP (a:=a) (by omega:a < 64) (by decide:2 < 3) (by omega:uI < 4)
   have gR:qI a a 2 uI=4*a*a - 2*a+8*a+uI:=by simp [qI]
   have yR:qI a a 2 uI - (4*a*a - 2*a)=8*a+uI:=by rw [gR];omega
   have qbC:¬ 8*a+uI < 8*a:=by omega
   have yo:8*a+uI - 8*a=uI:=by omega
   have qbD:¬ 2 ≤ uI:=by omega
   simp only [qN,q4,hfb,yR,qbC,ite_false,yo,f1,f2,f3,f4,qf,qbD];simp
 · obtain ⟨f1,f2,f3,f4⟩:=zP (a:=a) (by omega:b < 64) (by omega:op < 3) hk
   have hne:beq a b=false:=_bEf.mpr fun e => by have:=_nEq.mp e;omega
   have gR:qI a b op uI=4*b*b - 2*b+8*a+4*op+uI:=by
    simp [qI,hne]
   have yR:qI a b op uI - (4*b*b - 2*b)=8*a+4*op+uI:=by rw [gR];omega
   have hlt:8*a+4*op+uI < 8*b:=by omega
   have qbE:(8*a+4*op+uI) / 8=a:=by omega
   have qbF:(8*a+4*op+uI) % 8=4*op+uI:=by omega
   have qbG:(4*op+uI) / 4=op:=by omega
   have qbH:(4*op+uI).testBit 0=uI.testBit 0:=by
    have:(4*op+uI) % 2=uI % 2:=by omega
    simp [Nat.testBit_zero,this]
   have qbI:(4*op+uI).testBit 1=uI.testBit 1:=by
    have h1:(4*op+uI) / 2 % 2=uI / 2 % 2:=by omega
    rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_zero,Nat.testBit_zero];simpa [Nat.div_eq_of_lt] using congrArg (· == 1) h1
   have qbJ:¬ b ≤ a:=by omega
   have gS:(op == 2)=false:=by cases op <;> simp_all
   simp only [qN,q4,hfb,yR,hlt,ite_true,qbE,qbF,qbG,qbH,qbI,f1,f2,f3,f4,qf,qbJ,gS,_bFt,_bFo]
   rcases (show op=0∨op=1 by omega) with rfl | rfl <;> simp
def qr (mask:Nat) (stock:List qa) (rootFuel:Nat) (d:PackedRows):Nat → Nat → Option qA
 | 0,_ => none
 | m+1,j =>
  let fr:=qw d false j - j
  let uY:=qC d.tokens d.tokenBits j
  if fr == 0 then
   if uY < 2 ^ stock.length then some (zE stock rootFuel uY) else none
  else
   match qr mask stock rootFuel d m (fr - 1) with
   | none => none
   | some st => qN mask uY st
def qO (mask:Nat) (stock:List qa) (rootFuel:Nat) (d:PackedRows) (i:Nat):Option qA :=
 qr mask stock rootFuel d (rootFuel+1) i
lemma k9 {mask uY:Nat} {st ch:qA} (h:qN mask uY st=some ch):st.1 > 0∧ch.1+1=st.1:=by
 rcases st with ⟨fuel,ws,qaK⟩
 unfold qN at h;generalize zk uY=b at h;dsimp only at h;by_cases h0:fuel=0
 · simp [h0] at h
 · split_ifs at h
   all_goals first | contradiction | (injection h with heq;rw [← heq];exact ⟨by omega,by dsimp;omega⟩)
lemma jE {mask:Nat} {stock:List qa} {rootFuel:Nat} {d:PackedRows}:∀ m i st,qr mask stock rootFuel d m i=some st → qr mask stock rootFuel d (m+1) i=some st:=by
 intro m
 induction m with
 | zero => intro i st h;simp [qr] at h
 | succ m ih =>
  intro i st h;unfold qr at h ⊢;dsimp only at h ⊢;by_cases hp0:(qw d false i - i == 0)=true
  · simp only [hp0,ite_true] at h ⊢;exact h
  · simp only [hp0] at h ⊢
    cases hp:qr mask stock rootFuel d m (qw d false i - i - 1) with
    | none => rw [hp] at h;contradiction
    | some pst => rw [hp] at h;rw [ih _ _ hp];exact h
lemma jM {mask:Nat} {stock:List qa} {rootFuel:Nat} {d:PackedRows} {m m' i:Nat} {st:qA} (hle:m ≤ m') (h:qr mask stock rootFuel d m i=some st):qr mask stock rootFuel d m' i=some st:=by
 induction hle with
 | refl => exact h
 | step _ ih => exact jE _ _ _ ih
lemma ux {mask:Nat} {stock:List qa} {rootFuel:Nat} {d:PackedRows}:∀ m i st,qr mask stock rootFuel d m i=some st → st.1 ≤ rootFuel∧qr mask stock rootFuel d (rootFuel - st.1+1) i=some st:=by
 intro m
 induction m with
 | zero => intro i st h;simp [qr] at h
 | succ m ih =>
  intro i st h;unfold qr at h;dsimp only at h;by_cases hp0:(qw d false i - i == 0)=true
  · simp only [hp0,ite_true] at h
    split at h
    · rename_i hlt
      injection h with heq;subst heq
      refine ⟨Nat.le_refl _,?_⟩
      have hs:rootFuel - (zE stock rootFuel (qC d.tokens d.tokenBits i)).1+1=1:=by
       simp [zE]
      rw [hs];unfold qr;dsimp only;simp only [hp0,hlt,ite_true]
    · contradiction
  · simp only [hp0] at h
    cases hp:qr mask stock rootFuel d m (qw d false i - i - 1) with
    | none => rw [hp] at h;contradiction
    | some pst =>
     rw [hp] at h;obtain ⟨hple,qbK⟩:=ih _ _ hp;obtain ⟨yc,yK⟩:=k9 h;refine ⟨by omega,?_⟩
     have heq:rootFuel - st.1+1=(rootFuel - pst.1+1)+1:=by omega
     rw [heq];unfold qr;dsimp only;simp only [hp0,qbK];exact h
lemma jS {mask:Nat} {stock:List qa} {rootFuel i j uY:Nat} {d:PackedRows} {st ch:qA} (hi:qO mask stock rootFuel d i=some st) (hp:sub (qw d false j) j=add i 1) (ht:qC d.tokens d.tokenBits j=uY) (hch:qN mask uY st=some ch):qO mask stock rootFuel d j=some ch:=by
 obtain ⟨hle,qbL⟩:=ux (rootFuel+1) i st hi;obtain ⟨yc,_⟩:=k9 hch;have f9:qr mask stock rootFuel d rootFuel i=some st:=jM (by omega) qbL
 have hp':qw d false j - j=i+1:=hp
 have hp0:(qw d false j - j == 0)=false:=by rw [hp'];rfl
 have hp1:qw d false j - j - 1=i:=by omega
 unfold qO qr;dsimp only;simp only [hp0,_bFt,ite_false,hp1,f9,ht];exact hch
abbrev qj:=Nat × Nat × Nat
abbrev zX:=Nat × List qj × List (Nat × Nat × Nat)
def zW {α:Type} (xs:List qj) (k:List qj → α):α :=
 (List.rec (motive:=fun _ => (List qj → α) → α) (fun f => f [])
  (fun tw _ uJ f => qc tw.1 fun a => qc tw.2.1 fun b => qc tw.2.2 fun c => uJ fun uL => f ((a,b,c) :: uL)) xs) k
lemma v3 {α:Type} (xs:List qj) (k:List qj → α):zW xs k=k xs:=by
 induction xs generalizing k with
 | nil => rfl
 | cons tw tws ih =>
  rcases tw with ⟨a,b,c⟩
  change qc a (fun a' => qc b (fun b' => qc c (fun c' => zW tws (fun uL => k ((a',b',c') :: uL)))))=_
  rw [qd,qd,qd,ih]
def q8 (base:List qj) (u5:Nat):List qj :=
 (List.rec (motive:=fun _ => Nat → List qj) (fun _ => [])
  (fun tw _ uJ bits =>
   qc (shiftRight bits 1) fun bits' =>
   cond (beq (land bits 1) 0) (uJ bits') (tw :: uJ bits')) base) u5
def zR (tw:qj) (ws:List qj):List qj :=
 List.rec [tw] (fun a uN uJ => cond (ble tw.1 a.1) (tw :: a :: uN) (a :: uJ)) ws
def q2 (w:Nat) (ws:List qj):List qj :=
 List.rec [] (fun a uN uJ => cond (beq a.1 w) uN (a :: uJ)) ws
def zZ (w:Nat) (ws:List qj):Bool :=
 List.rec false (fun a _ uJ => beq w a.1||uJ) ws
def qn (ws:List qj) (idx:Nat):qj :=
 (List.rec (motive:=fun _ => Nat → qj) (fun _ => (0,0,0))
  (fun a _ uJ k => Nat.casesOn k a (fun k' => uJ k')) ws) idx
def qF (ps ns:List Nat) (tws:List qj):Prop :=
 ∀ tw ∈ tws,tw.2=qb ps ns tw.1
lemma k3 (ps ns:List Nat) (stock:List Nat) (tok:Nat):(q8 (stock.map fun w => (w,qb ps ns w)) tok).map fst=qz stock tok∧qF ps ns (q8 (stock.map fun w => (w,qb ps ns w)) tok):=by
 induction stock generalizing tok with
 | nil => simp [q8,qz,qF]
 | cons w ws ih =>
  obtain ⟨h1,h2⟩:=ih (tok>>>1)
  have yK:q8 ((w :: ws).map fun w => (w,qb ps ns w)) tok =
   qc (shiftRight tok 1) fun bits' =>
    cond (beq (tok&&&1) 0) (q8 (ws.map fun w => (w,qb ps ns w)) bits')
     ((w,qb ps ns w) :: q8 (ws.map fun w => (w,qb ps ns w)) bits'):=rfl
  rw [yK,qd];change _∧_
  have hrw:qz (w :: ws) tok =
   if (tok&&&1) == 0 then qz ws (tok>>>1) else w :: qz ws (tok>>>1):=rfl
  rw [hrw,beq_eq_b]
  cases (tok&&&1) == 0
  · simp only [_bCf,_bFt,ite_false,_lMc]
    refine ⟨congrArg (w :: ·) h1,fun tw htw => ?_⟩
    rcases _mCn.mp htw with rfl | htw
    · rfl
    · exact h2 tw htw
  · simp only [_bCt,ite_true]
    exact ⟨h1,h2⟩
lemma jb (ps ns:List Nat) (tw:qj) (tws:List qj) (htw:tw.2=qb ps ns tw.1) (uR:qF ps ns tws):(zR tw tws).map fst=ql tw.1 (tws.map fst)∧qF ps ns (zR tw tws):=by
 induction tws with
 | nil =>
  refine ⟨rfl,fun x hx => ?_⟩
  rcases List.mem_singleton.mp hx with rfl;exact htw
 | cons a tws ih =>
  obtain ⟨h1,h2⟩:=ih (fun x hx => uR x (_mCo _ hx))
  have yK:zR tw (a :: tws)=cond (ble tw.1 a.1) (tw :: a :: tws) (a :: zR tw tws):=rfl
  have qbM:ql tw.1 ((a :: tws).map fst) =
   if tw.1 ≤ a.1 then tw.1 :: a.1 :: tws.map fst else a.1 :: ql tw.1 (tws.map fst):=rfl
  rw [yK,qbM,ble_eq_b];by_cases hle:tw.1 ≤ a.1
  · rw [_dTt hle,_bCt,ite_eq_left hle]
    refine ⟨rfl,fun x hx => ?_⟩
    rcases _mCn.mp hx with rfl | hx
    · exact htw
    · exact uR x hx
  · rw [_dFf hle,_bCf,ite_eq_right hle,_lMc]
    refine ⟨congrArg (a.1 :: ·) h1,fun x hx => ?_⟩
    rcases _mCn.mp hx with rfl | hx
    · exact uR x _mCs
    · exact h2 x hx
lemma vQ (ps ns:List Nat) (w:Nat) (tws:List qj) (uR:qF ps ns tws):(q2 w tws).map fst=(tws.map fst).erase w∧qF ps ns (q2 w tws):=by
 induction tws with
 | nil => exact ⟨rfl,fun _ h => by simp [q2] at h⟩
 | cons a tws ih =>
  obtain ⟨h1,h2⟩:=ih (fun x hx => uR x (_mCo _ hx))
  have yK:q2 w (a :: tws)=cond (beq a.1 w) tws (a :: q2 w tws):=rfl
  rw [yK,_lMc,_eCn,beq_eq_b]
  cases a.1 == w
  · simp only [_bCf,_bFt,ite_false,_lMc]
    refine ⟨congrArg (a.1 :: ·) h1,fun x hx => ?_⟩
    rcases _mCn.mp hx with rfl | hx
    · exact uR x _mCs
    · exact h2 x hx
  · simp only [_bCt,ite_true]
    exact ⟨trivial,fun x hx => uR x (_mCo _ hx)⟩
lemma jj (w:Nat) (tws:List qj):zZ w tws=(tws.map fst).contains w:=by
 induction tws with
 | nil => rfl
 | cons a tws ih =>
  have h1:zZ w (a :: tws)=(beq w a.1||zZ w tws):=rfl
  rw [h1,ih,_lMc,List.contains_cons,beq_eq_b]
lemma vR {ps ns:List Nat} {tws:List qj} {idx:Nat} (uR:qF ps ns tws) (yM:idx < tws.length):(qn tws idx).1=(tws.map fst).getD idx 0∧(qn tws idx).2=qb ps ns (qn tws idx).1:=by
 induction tws generalizing idx with
 | nil => simp at yM
 | cons a tws ih =>
  cases idx with
  | zero => exact ⟨rfl,uR a _mCs⟩
  | succ k => exact ih (fun x hx => uR x (_mCo _ hx)) (by simpa using yM)
def vm {α:Type} (tw:qj) (k:Nat → Nat → Nat → α):α :=
 let (a,b,c):=tw
 k a b c
lemma vG {α:Type} (tw:qj) (k:Nat → Nat → Nat → α):vm tw k=k tw.1 tw.2.1 tw.2.2:=by
 rcases tw with ⟨a,b,c⟩;rfl
def v9 (mask full uY:Nat) (yf:zX):Option zX :=
 let (fuel,ws,history):=yf
 qc (zk uY) fun b =>
 cond (beq fuel 0||ble ws.length b) none (
  qc (sub uY (sub (mul (mul 4 b) b) (mul 2 b))) fun off =>
  let b8:=mul 8 b
  cond (blt off b8)
   (qc (Nat.div off 8) fun a =>
    qc (Nat.mod off 8) fun ok =>
    let op:=shiftRight ok 2
    vm (qn ws a) fun txw txu txd =>
    vm (qn ws b) fun tyw tyu tyd =>
    qc (cond (beq op 0) (land txw tyw) (lor txw tyw)) fun w =>
    cond (beq w 0||beq w mask||zZ w ws) none (
     qc (cond (beq op 0) (land txu tyu) (lor txu tyu)) fun up =>
     qc (cond (beq op 0) (land txd tyd) (lor txd tyd)) fun dn =>
     qc (sub fuel 1) fun fuel' =>
     let uL:=cond (tbF ok 0) ws (q2 txw ws)
     let uL:=cond (tbF ok 1) uL (q2 tyw uL)
     zW (zR (w,up,dn) uL) fun ws' =>
      some (fuel',ws',(w,txw,tyw) :: history)))
   (qc (sub off b8) fun uI =>
    cond (ble 2 uI) none (
     vm (qn ws b) fun txw txu txd =>
     qc (xor mask txw) fun w =>
     cond (beq w 0||beq w mask||zZ w ws) none (
      qc (xor full txu) fun up =>
      qc (xor full txd) fun dn =>
      qc (sub fuel 1) fun fuel' =>
      let uL:=cond (tbF uI 0) ws (q2 txw ws)
      zW (zR (w,up,dn) uL) fun ws' =>
       some (fuel',ws',(w,txw,txw) :: history)))))
def zI (mask full:Nat) (base:List qj) (stockPow fuel:Nat) (d:PackedRows):Nat → Nat → Option zX
 | 0,_ => none
 | m+1,j =>
  qc (sub (qw d false j) j) fun fr =>
  qc (qC d.tokens d.tokenBits j) fun uY =>
  cond (beq fr 0)
   (cond (blt uY stockPow) (some (fuel,q8 base uY,[])) none)
   (match zI mask full base stockPow fuel d m (sub fr 1) with
    | none => none
    | some st => v9 mask full uY st)
def k5 (mask full:Nat) (base:List qj) (stockPow fuel:Nat) (d:PackedRows) (i:Nat):Option zX :=
 zI mask full base stockPow fuel d (add fuel 1) i
lemma un {mask uY:Nat} {ps ns:List Nat} (hp:∀ i < ps.length,mask.testBit (ps.getD i 0)=true) (hn:∀ j < ns.length,mask.testBit (ns.getD j 0)=true) {st st':zX} (uR:qF ps ns st.2.1) (h:v9 mask (2 ^ (ps.length*ns.length) - 1) uY st=some st'):qN mask uY (st.1,st.2.1.map fst,st.2.2)=some (st'.1,st'.2.1.map fst,st'.2.2)∧qF ps ns st'.2.1:=by
 rcases st with ⟨fuel,tws,qaK⟩
 dsimp only at uR;unfold v9 at h;unfold qN;generalize zk uY=b at h ⊢;dsimp only at h ⊢;rw [qd,beq_eq_b,ble_eq_b] at h;by_cases yS:fuel=0∨tws.length ≤ b
 · have hb:(fuel == 0||decide (tws.length ≤ b))=true:=by rcases yS with rfl | hle <;> simp_all
   rw [hb,_bCt] at h;contradiction
 · have gT:fuel≠0:=fun e => yS (inl e)
   have fo:b < tws.length:=Nat.lt_of_not_ge (fun e => yS (inr e))
   have hb:(fuel == 0||decide (tws.length ≤ b))=false:=by
    simp [beq_false_of_ne gT,Nat.not_le_of_gt fo]
   rw [hb,_bCf] at h;rw [List.length_map,hb];simp only [_bFt,ite_false];rw [qd,sub_eq,sub_eq,mul_eq,mul_eq,mul_eq,mul_eq,blt_eq_b] at h;set off:=uY - (4*b*b - 2*b);by_cases yR:off < 8*b
   · rw [_dTt yR,_bCt] at h
     simp only [yR,ite_true];rw [qd,qd,vG,vG,jc,kL,shr_eq] at h;have qbN:off / 8 < tws.length:=by omega
     have ⟨hxa,gD⟩:=vR uR qbN
     have ⟨hyb,qaL⟩:=vR uR fo
     have hsr:(off % 8)>>>2=(off % 8) / 4:=Nat.shiftRight_eq_div_pow _ 2
     rw [hsr] at h;set op:=(off % 8) / 4;rw [qd,beq_eq_b,land_eq,lor_eq,beq_eq_b,beq_eq_b,jj] at h
     set w:=cond (op == 0) ((qn tws (off / 8)).1&&&(qn tws b).1)
      ((qn tws (off / 8)).1|||(qn tws b).1)
     have gU:w=if op == 0 then (tws.map fst).getD (off / 8) 0&&&(tws.map fst).getD b 0
      else (tws.map fst).getD (off / 8) 0|||(tws.map fst).getD b 0:=by
      dsimp [w];rw [hxa,hyb];cases op == 0 <;> rfl
     have gV:(cond (op == 0) ((qn tws (off / 8)).2.1&&&(qn tws b).2.1) ((qn tws (off / 8)).2.1|||(qn tws b).2.1),cond (op == 0) ((qn tws (off / 8)).2.2&&&(qn tws b).2.2)
       ((qn tws (off / 8)).2.2|||(qn tws b).2.2))=qb ps ns w:=by
      dsimp [w];cases hop:(op == 0)
      · simp only [_bCf]
        change (lor (qn tws (off / 8)).2.1 (qn tws b).2.1,lor (qn tws (off / 8)).2.2 (qn tws b).2.2) =
         qb ps ns (lor (qn tws (off / 8)).1 (qn tws b).1)
        rw [kq,← gD,← qaL]
      · simp only [_bCt]
        change (land (qn tws (off / 8)).2.1 (qn tws b).2.1,land (qn tws (off / 8)).2.2 (qn tws b).2.2) =
         qb ps ns (land (qn tws (off / 8)).1 (qn tws b).1)
        rw [ji,← gD,← qaL]
     cases hst:(w == 0||w == mask||(tws.map fst).contains w)
     · rw [hst,_bCf] at h
       simp only [qd,v3,land_eq,lor_eq,sub_eq,zo] at h;injection h with gW;subst gW;rw [← gU,hst];simp only [_bFt,ite_false];rw [hxa,hyb];set r1:=cond ((off % 8).testBit 0) tws (q2 ((tws.map fst).getD (off / 8) 0) tws)
       have hr1:r1.map fst=qf ((off % 8).testBit 0) ((tws.map fst).getD (off / 8) 0) (tws.map fst) ∧
        qF ps ns r1:=by
        dsimp [r1];cases (off % 8).testBit 0
        · exact vQ ps ns _ tws uR
        · exact ⟨rfl,uR⟩
       set r2:=cond ((off % 8).testBit 1) r1 (q2 ((tws.map fst).getD b 0) r1)
       have hr2:r2.map fst=qf ((off % 8).testBit 1) ((tws.map fst).getD b 0)
        (qf ((off % 8).testBit 0) ((tws.map fst).getD (off / 8) 0) (tws.map fst)) ∧
        qF ps ns r2:=by
        dsimp [r2];cases (off % 8).testBit 1
        · obtain ⟨ha1,hb1⟩:=vQ ps ns _ r1 hr1.2
          exact ⟨by rw [_bCf,ha1,hr1.1];rfl,hb1⟩
        · exact hr1
       have fK:=jb ps ns (w,_,_) r2 gV hr2.2;refine ⟨?_,fK.2⟩;simp only [_oSi,_pMi,true_and,and_true];rw [fK.1,hr2.1]
     · rw [hst,_bCt] at h;contradiction
   · rw [_dFf yR,_bCf] at h
     simp only [yR,ite_false];rw [qd,sub_eq,ble_eq_b] at h;set uI:=off - 8*b;by_cases hk2:2 ≤ uI
     · rw [_dTt hk2,_bCt] at h;contradiction
     · rw [_dFf hk2,_bCf] at h
       simp only [hk2,ite_false];rw [vG,qd,xor_eq,beq_eq_b,beq_eq_b,jj] at h;have ⟨hxb,gD⟩:=vR uR fo;set w:=mask^^^(qn tws b).1
       have gV:((2 ^ (ps.length*ns.length) - 1)^^^(qn tws b).2.1,
        (2 ^ (ps.length*ns.length) - 1)^^^(qn tws b).2.2)=qb ps ns w:=by
        dsimp [w]
        change (xor (2 ^ (ps.length*ns.length) - 1) (qn tws b).2.1,xor (2 ^ (ps.length*ns.length) - 1) (qn tws b).2.2) =
         qb ps ns (xor mask (qn tws b).1)
        rw [ku hp hn,← gD]
       cases hst:(w == 0||w == mask||(tws.map fst).contains w)
       · rw [hst,_bCf] at h
         simp only [qd,v3,xor_eq,sub_eq,zo] at h;injection h with gW;subst gW;have hw2:mask^^^(tws.map fst).getD b 0=w:=by rw [← hxb]
         rw [hw2,hst];simp only [_bFt,ite_false];rw [hxb];set r1:=cond (uI.testBit 0) tws (q2 ((tws.map fst).getD b 0) tws)
         have hr1:r1.map fst=qf (uI.testBit 0) ((tws.map fst).getD b 0) (tws.map fst) ∧
          qF ps ns r1:=by
          dsimp [r1];cases uI.testBit 0
          · exact vQ ps ns _ tws uR
          · exact ⟨rfl,uR⟩
         have fK:=jb ps ns (w,_,_) r1 gV hr1.2;refine ⟨?_,fK.2⟩;simp only [_oSi,_pMi,true_and,and_true];rw [fK.1,hr1.1]
       · rw [hst,_bCt] at h;contradiction
lemma uG {mask rootFuel:Nat} {ps ns stock:List Nat} {d:PackedRows} (hp:∀ i < ps.length,mask.testBit (ps.getD i 0)=true) (hn:∀ j < ns.length,mask.testBit (ns.getD j 0)=true):∀ m i st,zI mask (2 ^ (ps.length*ns.length) - 1) (stock.map fun w => (w,qb ps ns w)) (2 ^ stock.length) rootFuel d m i=some st → qr mask stock rootFuel d m i=some (st.1,st.2.1.map fst,st.2.2)∧qF ps ns st.2.1:=by
 intro m
 induction m with
 | zero => intro i st h;simp [zI] at h
 | succ m ih =>
  intro i st h;simp only [zI,qd,sub_eq,beq_eq_b,blt_eq_b] at h;unfold qr;dsimp only
  cases hp0:(qw d false i - i == 0)
  · rw [hp0,_bCf] at h
    simp only [_bFt,ite_false]
    cases f9:zI mask (2 ^ (ps.length*ns.length) - 1)
     (stock.map fun w => (w,qb ps ns w)) (2 ^ stock.length) rootFuel d m
     (qw d false i - i - 1) with
    | none => rw [f9] at h;contradiction
    | some pst =>
     rw [f9] at h;obtain ⟨ga,uR⟩:=ih _ _ f9;rw [ga];exact un hp hn uR h
  · rw [hp0,_bCt] at h
    simp only [ite_true];by_cases hlt:qC d.tokens d.tokenBits i < 2 ^ stock.length
    · rw [_dTt hlt,_bCt] at h
      injection h with hst;subst hst
      obtain ⟨hr1,hr2⟩:=k3 ps ns stock (qC d.tokens d.tokenBits i);simp only [hlt,ite_true];exact ⟨by simp [zE,hr1],hr2⟩
    · rw [_dFf hlt,_bCf] at h;contradiction
def vI (mask uY:Nat) (yf:Nat × List Nat):Option (Nat × List Nat) :=
 let (fuel,ws):=yf
 qc (zk uY) fun b =>
 cond (beq fuel 0||ble ws.length b) none (
  qc (sub uY (sub (mul (mul 4 b) b) (mul 2 b))) fun off =>
  let b8:=mul 8 b
  cond (blt off b8)
   (qc (Nat.div off 8) fun a =>
    qc (Nat.mod off 8) fun ok =>
    qc (vd ws a) fun x =>
    qc (vd ws b) fun y =>
    qc (cond (beq (shiftRight ok 2) 0) (land x y) (lor x y)) fun w =>
    cond (beq w 0||beq w mask||qg w ws) none (
     qc (sub fuel 1) fun fuel' =>
     let uL:=qo ws (tbF ok 0) (tbF ok 1) x y
     ze (z3 w uL) fun ws' => some (fuel',ws')))
   (qc (sub off b8) fun uI =>
    cond (ble 2 uI) none (
     qc (vd ws b) fun x =>
     qc (xor mask x) fun w =>
     cond (beq w 0||beq w mask||qg w ws) none (
      qc (sub fuel 1) fun fuel' =>
      let uL:=cond (tbF uI 0) ws (z0 x ws)
      ze (z3 w uL) fun ws' => some (fuel',ws')))))
def vv (mask:Nat) (stock:List Nat) (stockPow fuel:Nat) (d:PackedRows):Nat → Nat → Option (Nat × List Nat)
 | 0,_ => none
 | m+1,j =>
  qc (sub (qw d false j) j) fun fr =>
  qc (qC d.tokens d.tokenBits j) fun uY =>
  cond (beq fr 0)
   (cond (blt uY stockPow) (some (fuel,vx stock uY)) none)
   (match vv mask stock stockPow fuel d m (sub fr 1) with
    | none => none
    | some st => vI mask uY st)
def zQ (mask:Nat) (stock:List Nat) (stockPow fuel:Nat) (d:PackedRows) (i:Nat):Option (Nat × List Nat) :=
 vv mask stock stockPow fuel d (add fuel 1) i
lemma uj (mask uY:Nat) (st:qA):vI mask uY (st.1,st.2.1)=(qN mask uY st).map (fun s => (s.1,s.2.1)):=by
 rcases st with ⟨fuel,ws,qaK⟩
 unfold vI qN;generalize zk uY=b;dsimp only;simp only [qd,z4,j2,kV,qL,kl,zo,land_eq,lor_eq,xor_eq,sub_eq,mul_eq,jc,kL,shr_eq,beq_eq_b,ble_eq_b,blt_eq_b]
 cases hb:(fuel == 0||decide (ws.length ≤ b))
 · simp only [_bCf,_bFt,ite_false]
   set off:=uY - (4*b*b - 2*b);by_cases yR:off < 8*b
   · simp only [yR,decide_true,_bCt,ite_true]
     have hsr:(off % 8)>>>2=(off % 8) / 4:=Nat.shiftRight_eq_div_pow _ 2
     rw [hsr];set x:=ws.getD (off / 8) 0;set y:=ws.getD b 0;set w:=cond ((off % 8) / 4 == 0) (x&&&y) (x|||y)
     have hw:w=if (off % 8) / 4 == 0 then x&&&y else x|||y:=by
      dsimp [w];cases (off % 8) / 4 == 0 <;> rfl
     have fu:qg w ws=ws.contains w :=
      Bool.eq_iff_iff.mpr (by rw [qV,List.contains_iff_mem])
     rw [fu,← hw]
     cases (w == 0||w == mask||ws.contains w) <;> rfl
   · simp only [yR,decide_false,_bCf,ite_false]
     set uI:=off - 8*b;by_cases hk2:2 ≤ uI
     · simp only [hk2,decide_true,_bCt,ite_true];rfl
     · simp only [hk2,decide_false,_bCf,ite_false]
       set x:=ws.getD b 0;set w:=mask^^^x
       have fu:qg w ws=ws.contains w :=
        Bool.eq_iff_iff.mpr (by rw [qV,List.contains_iff_mem])
       rw [fu]
       cases (w == 0||w == mask||ws.contains w)
       · cases uI.testBit 0 <;> rfl
       · rfl
 · simp only [_bCt,ite_true];rfl
lemma ut (mask rootFuel:Nat) (stock:List Nat) (d:PackedRows):∀ m i,vv mask stock (2 ^ stock.length) rootFuel d m i=(qr mask stock rootFuel d m i).map (fun s => (s.1,s.2.1)):=by
 intro m
 induction m with
 | zero => intro i;rfl
 | succ m ih =>
  intro i;simp only [vv,qr,qd,uy,sub_eq,beq_eq_b,blt_eq_b]
  cases hp0:(qw d false i - i == 0)
  · simp only [_bCf,_bFt,ite_false]
    rw [ih]
    cases qr mask stock rootFuel d m (qw d false i - i - 1) with
    | none => rfl
    | some st => exact uj mask _ st
  · simp only [_bCt,ite_true]
    by_cases hlt:qC d.tokens d.tokenBits i < 2 ^ stock.length
    · simp [hlt,zE]
    · simp [hlt]
lemma ka {mask rootFuel i:Nat} {stock:List Nat} {d:PackedRows} {yZ:Nat × List Nat} (h:zQ mask stock (2 ^ stock.length) rootFuel d i=some yZ):∃ s,qO mask stock rootFuel d i=some s∧s.1=yZ.1∧s.2.1=yZ.2:=by
 rw [zQ,ut] at h
 cases hd:qO mask stock rootFuel d i with
 | none =>
  have hd':qr mask stock rootFuel d (rootFuel+1) i=none:=hd
  rw [hd'] at h;contradiction
 | some s =>
  have hd':qr mask stock rootFuel d (rootFuel+1) i=some s:=hd
  rw [hd'] at h;injection h with y5;exact ⟨s,rfl,congrArg fst y5,congrArg snd y5⟩
def zf (x s:Nat):Nat:=qc x fun x => lor x (shiftRight x s)
def za (x s:Nat):Nat:=qc x fun x => lor x (shiftLeft x s)
def vo (p:Nat):Nat :=
 qc (land p PackedRect.full) fun q =>
 qc (land (zf (zf (zf (zf q 6) 3) 1) 1) PackedRect.rowM) fun r =>
 qc (land (zf (zf (zf (zf q 96) 48) 24) 12) 4095) fun c =>
 land (za (za (za (za r 6) 3) 1) 1)
  (za (za (za (za c 96) 48) 24) 12)
lemma um (p:Nat):vo p=PackedRect.hull p:=by
 simp only [vo,qd,PackedRect.hull,PackedRect.hullC,PackedRect.rowsOf,PackedRect.colsOf,zf,za,PackedRect.orS,PackedRect.orSL]
def vJ (t:Nat) (xs:List Nat) (acc:Nat):Bool :=
 (List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
  (fun a _ uJ acc =>
   qc (vo (land a (xor t PackedRect.full))) fun pv =>
    beq (land pv a) pv&&beq (land acc pv) 0 &&
     qc (lor acc pv) fun fd => uJ fd) xs) acc
lemma uu (t:Nat) (xs:List Nat) (acc:Nat):vJ t xs acc=PackedRect.hullsOK t xs acc:=by
 induction xs generalizing acc with
 | nil => rfl
 | cons a xs ih =>
  change (qc (vo (land a (xor t PackedRect.full))) fun pv =>
   beq (land pv a) pv&&beq (land acc pv) 0 &&
    qc (lor acc pv) fun fd => vJ t xs fd)=_
  simp only [qd,um,ih,PackedRect.hullsOK,PackedRect.priv,Bool.and_assoc]
def twF (xs:List Nat) (o t:Nat):Nat :=
 (List.rec (motive:=fun _ => Nat → Nat → Nat) (fun _ t => t)
  (fun a _ uJ o t => qc (lor o a) fun o' => qc (lor t (land o a)) fun t' => uJ o' t') xs) o t
lemma jZ (xs:List Nat) (o t:Nat):twF xs o t=PackedRect.tw xs o t:=by
 induction xs generalizing o t with
 | nil => rfl
 | cons a xs ih =>
  change qc (lor o a) (fun o' => qc (lor t (land o a)) fun t' => twF xs o' t')=_
  simp only [qd,ih,PackedRect.tw]
def ve (x:Nat):Nat :=
 qc x fun x => qc (xor (shiftRight x 12) 4095) fun J => PackedRect.rect x J 12
lemma jU (x:Nat):ve x=PackedRect.rectW x:=by
 simp only [ve,qd,PackedRect.rectW]
def zU (rects:List Nat):Bool :=
 zH rects fun rects =>
 qc (twF rects 0 0) fun t => vJ t rects 0
lemma ks (rects:List Nat):zU rects=PackedRect.avOK1 rects:=by
 simp only [zU,vl,qd,jZ,uu,PackedRect.avOK1]
lemma kf {goal:qa} {ps ns:List Nat} {ws:List qa} (gE:12 ≤ ps.length) (fL:ns.length=12) (hpG:∀ i < ps.length,goal.testBit (ps.getD i 0)=true) (hnG:∀ j < ns.length,goal.testBit (ns.getD j 0)=false) (nd:ws.Nodup) (kw:v1 goal ws.toFinset):zU (ws.map fun w => land (qb ps ns w).1 (xor (qb ps ns w).2 (2 ^ (ps.length*ns.length) - 1)))=true:=by
 rw [ks];obtain ⟨f,gC,qaI⟩:=kw;let full:=2 ^ (ps.length*ns.length) - 1;let y9:=fun w => land (qb ps ns w).1 (xor (qb ps ns w).2 full)
 let fG:=fun p n => f (ps.getD p 0) (ns.getD n 0)
 let gy:=fun w => ((fun q:Nat => q < 144∧fG (q / 12) (q % 12)=w),y9 w)
 have qaA:PackedRect.Part (ws.map gy):=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨w,_,rfl⟩:=_mMp.mp hz;intro p n p' n' hp hn hp' hn' h h';have dm (a b:Nat) (lt:b < 12):(12*a+b) / 12=a∧(12*a+b) % 12=b:=by omega
    have h1:=h.2;have h2:=h'.2;rw [(dm p n hn).1,(dm p n hn).2] at h1;rw [(dm p' n' hn').1,(dm p' n' hn').2] at h2;refine ⟨by omega,?_⟩
    rw [(dm p n' hn').1,(dm p n' hn').2]
    exact (qaI _ _ _ _ (hpG p (by omega)) (hpG p' (by omega))
     (hnG n (by omega)) (hnG n' (by omega)) (h1.trans h2.symm)).trans h1
  · intro z hz q hq
    obtain ⟨w,_,rfl⟩:=_mMp.mp hz;exact hq.1
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
  · intro q hq
    have hp:q / 12 < ps.length:=by omega
    have hn:q % 12 < ns.length:=by omega
    have qaB:=(gC _ _ (hpG _ hp) (hnG _ hn)).1;exact ⟨_,_mMp.mpr ⟨_,_mTf.mp qaB,rfl⟩,hq,rfl⟩
  · intro z hz q hq
    obtain ⟨w,_,rfl⟩:=_mMp.mp hz;obtain ⟨qbA,fJ⟩:=hq;have hp:q / 12 < ps.length:=by omega
    have hn:q % 12 < ns.length:=by omega
    have h:=(gC _ _ (hpG _ hp) (hnG _ hn)).2
    change (fG (q / 12) (q % 12)).testBit (ps.getD (q / 12) 0)=true ∧
     (fG (q / 12) (q % 12)).testBit (ns.getD (q % 12) 0)=false at h
    rw [fJ] at h;have qbO:(q / 12)*ns.length+q % 12=q:=by rw [fL];omega
    have qbP:q < ps.length*ns.length:=by rw [fL];omega
    show (land (qb ps ns w).1 (xor (qb ps ns w).2 full)).testBit q=true
    rw [tb_land,tb_xor,_t2p,_dTt qbP,← qbO,qJ ps ns w (q / 12) (q % 12) hp hn,qK ps ns w (q / 12) (q % 12) hp hn,h.1,h.2];rfl
 have hw:=PackedRect.avOK1_sound qaA;simpa only [List.map_map,Function.comp_def,gy,y9,full] using hw
structure qT where
 bmask:Nat
 bstock:List Nat
 blower:Nat
 pFlat:Nat
 pFlatMask:Nat
 pNonStock:List (Nat × Nat)
def q3 {α:Type} (bmask:Nat) (bstock:List Nat) (ws:List Nat) (k:Nat → Nat → List (Nat × Nat) → α):α :=
 (List.rec (motive:=fun _ => Nat → (Nat → Nat → List (Nat × Nat) → α) → α)
  (fun _ f => f 0 0 [])
  (fun w _ uJ idx f =>
   qc (land w bmask) fun v =>
   qc (add idx 1) fun idx1 =>
   uJ idx1 fun fc fm ns =>
    cond (beq v 0||beq v bmask)
     (qc (add fc 1) fun fc' => qc (lor fm (shiftLeft 1 idx)) fun fm' => f fc' fm' ns)
     (cond (qg v bstock) (f fc fm ns) (f fc fm ((idx,v) :: ns)))) ws) 0 k
lemma jl {α β:Type} (g:α → β) (bmask:Nat) (bstock:List Nat) (ws:List Nat) (k:Nat → Nat → List (Nat × Nat) → α):q3 bmask bstock ws (fun fc fm ns => g (k fc fm ns))=g (q3 bmask bstock ws k):=by
 have gen:∀ (ws:List Nat) (off:Nat) (k:Nat → Nat → List (Nat × Nat) → α),
  (List.rec (motive:=fun _ => Nat → (Nat → Nat → List (Nat × Nat) → β) → β)
   (fun _ f => f 0 0 [])
   (fun w _ uJ idx f =>
    qc (land w bmask) fun v =>
    qc (add idx 1) fun idx1 =>
    uJ idx1 fun fc fm ns =>
     cond (beq v 0||beq v bmask)
      (qc (add fc 1) fun fc' => qc (lor fm (shiftLeft 1 idx)) fun fm' => f fc' fm' ns)
      (cond (qg v bstock) (f fc fm ns) (f fc fm ((idx,v) :: ns)))) ws) off (fun fc fm ns => g (k fc fm ns)) =
  g ((List.rec (motive:=fun _ => Nat → (Nat → Nat → List (Nat × Nat) → α) → α)
   (fun _ f => f 0 0 [])
   (fun w _ uJ idx f =>
    qc (land w bmask) fun v =>
    qc (add idx 1) fun idx1 =>
    uJ idx1 fun fc fm ns =>
     cond (beq v 0||beq v bmask)
      (qc (add fc 1) fun fc' => qc (lor fm (shiftLeft 1 idx)) fun fm' => f fc' fm' ns)
      (cond (qg v bstock) (f fc fm ns) (f fc fm ((idx,v) :: ns)))) ws) off k):=by
  intro ws;induction ws with
  | nil => intro _ _;rfl
  | cons w ws ih =>
   intro off k
   change qc (land w bmask) (fun v => qc (add off 1) (fun idx1 => _)) =
    g (qc (land w bmask) (fun v => qc (add off 1) (fun idx1 => _)))
   rw [qd,qd,qd,qd];rw [← ih (add off 1)];refine congrArg _ (funext fun fc => funext fun fm => funext fun ns => ?_)
   cases beq (land w bmask) 0||beq (land w bmask) bmask
   · simp only [_bCf]
     cases qg (land w bmask) bstock <;> rfl
   · simp only [_bCt,qd]
 exact gen ws 0 k
def z7 (ws:List Nat) (bs:List Bound) (k:List qT → Bool):Bool :=
 (List.rec (motive:=fun _ => (List qT → Bool) → Bool) (fun f => f [])
  (fun b _ uJ f =>
   let (bm,bst,blo,_):=b
   q3 bm bst ws fun fc fm ns =>
    uJ fun uL => f (⟨bm,bst,blo,fc,fm,ns⟩ :: uL)) bs) k
lemma v0 (ws:List Nat) (bs:List Bound) (f:List qT → Bool):z7 ws bs f=f (bs.map fun c => q3 c.1 c.2.1 ws (fun fc fm ns => ⟨c.1,c.2.1,c.2.2.1,fc,fm,ns⟩)):=by
 induction bs generalizing f with
 | nil => rfl
 | cons c bs ih =>
  change q3 c.1 c.2.1 ws (fun fc fm ns => z7 ws bs (fun uL => f (⟨c.1,c.2.1,c.2.2.1,fc,fm,ns⟩ :: uL)))=_
  rw [jl (g:=fun cp => z7 ws bs (fun uL => f (cp :: uL))),ih]
  rfl
def qU (mask:Nat) (uH:List Nat) (w:Nat):Bool :=
 beq w 0||beq w mask||qg w uH
lemma kG (mask:Nat) (uH:List Nat) (w:Nat):qU mask uH w=true↔qi mask uH w:=by
 simp [qU,qi,qV,or_assoc]
def kZ (mask:Nat) (stock yg:List Nat) (word:Nat) (k:List Nat → List Nat):List Nat :=
 qc (land word mask) fun v =>
 cond (beq v 0||beq v mask||qg v stock||qg v yg) (k yg) (k (v :: yg))
def kn (mask:Nat) (stock:List Nat) (history:List (Nat × Nat × Nat)) (uZ:List Nat):List Nat :=
 (List.rec (motive:=fun _ => List Nat → List Nat) id
  (fun e _ uJ qaH =>
   cond (qg (land e.1 mask) qaH)
    (kZ mask stock qaH e.2.1 fun seen1 => kZ mask stock seen1 e.2.2 uJ)
    (uJ qaH)) history) uZ
def zx (mask:Nat) (uH:List Nat) (w a b:Nat):Bool :=
 qU mask uH a &&
  (beq w (xor mask a)||(qU mask uH b&&(beq w (land a b)||beq w (lor a b))))
lemma kM {mask:Nat} {uH:List Nat} {w a b:Nat} (h:zx mask uH w a b=true):q0 mask uH w:=by
 simp only [zx,_bAt,_bOt,_nEq,kG] at h
 rcases h with ⟨ha,rfl | ⟨hb,rfl | rfl⟩⟩
 · exact inl ⟨a,ha,rfl⟩
 · exact inr ⟨a,b,ha,hb,inl rfl⟩
 · exact inr ⟨a,b,ha,hb,inr rfl⟩
def v8 (mask:Nat) (yg:List Nat) (e:Nat × Nat × Nat) (uH:List Nat):List Nat :=
 qc (land e.1 mask) fun v =>
 cond (qg v yg&&!qU mask uH v)
  (qc (land e.2.1 mask) fun a =>
   qc (land e.2.2 mask) fun b =>
   cond (zx mask uH v a b) [v] [])
  []
lemma jJ (mask:Nat) (yg:List Nat) (e:Nat × Nat × Nat) (uH:List Nat):qB mask uH (v8 mask yg e uH):=by
 simp only [v8,qd]
 cases qg (land e.1 mask) yg&&!qU mask uH (land e.1 mask)
 · trivial
 · cases h:zx mask uH (land e.1 mask) (land e.2.1 mask) (land e.2.2 mask)
   · trivial
   · exact ⟨kM h,trivial⟩
def zL (mask:Nat) (yg:List Nat) (recipes:List (Nat × Nat × Nat)) (lastE:Nat × Nat × Nat) (uH:List Nat):List Nat :=
 (List.rec (motive:=fun _ => List Nat → List Nat) (fun uH => v8 mask yg lastE uH)
  (fun e _ uJ uH =>
   qc (land e.1 mask) fun v =>
   cond (qg v yg&&!qU mask uH v)
    (qc (land e.2.1 mask) fun a =>
     qc (land e.2.2 mask) fun b =>
     cond (zx mask uH v a b) (v :: uJ (v :: uH)) (uJ uH))
    (uJ uH)) recipes) uH
lemma jw (mask:Nat) (yg:List Nat) (recipes:List (Nat × Nat × Nat)) (lastE:Nat × Nat × Nat) (uH:List Nat):qB mask uH (zL mask yg recipes lastE uH):=by
 induction recipes generalizing uH with
 | nil => exact jJ mask yg lastE uH
 | cons e es ih =>
  change qB mask uH (qc (land e.1 mask) fun v =>
   cond (qg v yg&&!qU mask uH v)
    (qc (land e.2.1 mask) fun a =>
     qc (land e.2.2 mask) fun b =>
     cond (zx mask uH v a b) (v :: zL mask yg es lastE (v :: uH))
      (zL mask yg es lastE uH))
    (zL mask yg es lastE uH))
  simp only [qd]
  cases qg (land e.1 mask) yg&&!qU mask uH (land e.1 mask)
  · exact ih uH
  · cases h:zx mask uH (land e.1 mask) (land e.2.1 mask) (land e.2.2 mask)
    · exact ih uH
    · exact ⟨kM h,ih _⟩
def zY (a b:Nat) (keep0 keep1:Bool) (outV:Nat) (outNeed:Bool) (pns:List (Nat × Nat)):List Nat :=
 let go:=List.rec (motive:=fun _ => List Nat → List Nat) id
  (fun p _ uJ acc =>
   cond (((!keep0&&beq p.1 a)||(!keep1&&beq p.1 b))||qg p.2 acc)
    (uJ acc) (uJ (p.2 :: acc))) pns
 cond outNeed (go [outV]) (go [])
def vh (uH xs:List Nat):Bool :=
 List.rec true (fun v _ uJ => qg v uH&&uJ) xs
lemma ub (uH xs:List Nat):vh uH xs=true↔∀ v ∈ xs,v ∈ uH:=by
 induction xs with
 | nil => simp [vh]
 | cons v vs ih =>
  change (qg v uH&&vh uH vs)=true↔_;simp [qV,ih]
def vc (fuel a b:Nat) (keep0 keep1:Bool) (out wxw wyw:Nat) (history historyRev:List (Nat × Nat × Nat)) (cp:qT):Bool :=
 qc (land out cp.bmask) fun outV =>
 zq (beq outV 0||beq outV cp.bmask) fun f5 =>
 let fc:=add (sub (sub cp.pFlat (cond (!keep0&&tbF cp.pFlatMask a) 1 0))
  (cond (!keep1&&tbF cp.pFlatMask b) 1 0)) (cond f5 1 0)
 qc (sub fuel fc) fun gO =>
  blt gO cp.blower &&
   let outNeed:=!f5&&!qg outV cp.bstock
   ze (zY a b keep0 keep1 outV outNeed cp.pNonStock) fun uZ =>
    match uZ with
    | [] => true
    | _ =>
     blt (add uZ.length gO) cp.blower &&
      let gz:=(out,wxw,wyw)
      zH (kn cp.bmask cp.bstock (gz :: history) uZ) fun yg =>
       blt (add yg.length gO) cp.blower &&
        zH (zL cp.bmask yg historyRev gz cp.bstock) fun fs =>
         blt (add fs.length gO) cp.blower&&vh fs uZ
def kW (fuel a b:Nat) (keep0 keep1:Bool) (out wxw wyw:Nat) (history historyRev:List (Nat × Nat × Nat)) (cps:List qT):Bool :=
 List.rec false (fun cp _ uJ => vc fuel a b keep0 keep1 out wxw wyw history historyRev cp||uJ) cps
lemma kE {ws:List qa} {x w:qa} {uI:Bool} (nd:ws.Nodup) (h:w ∈ qf uI x ws):w ∈ ws∧(uI=true∨w≠x):=by
 cases uI
 · change w ∈ ws.erase x at h;rw [nd.mem_erase_iff] at h;exact ⟨h.2,inr h.1⟩
 · exact ⟨h,inl rfl⟩
lemma uf (bmask:Nat) (bstock:List Nat) (ws:List Nat) (k:Nat → Nat → List (Nat × Nat) → qT):∃ fc fm ns,q3 bmask bstock ws k=k fc fm ns∧fc=qq bmask ws∧(∀ idx,fm.testBit idx=(decide (idx < ws.length)&&qp bmask (ws.getD idx 0)))∧(∀ idx,idx < ws.length → ¬qm bmask (ws.getD idx 0) → (ws.getD idx 0&&&bmask) ∉ bstock → (idx,ws.getD idx 0&&&bmask) ∈ ns):=by
 have gen:∀ (ws:List Nat) (off:Nat) (k:Nat → Nat → List (Nat × Nat) → qT),
  ∃ fc fm ns,
   (List.rec (motive:=fun _ => Nat → (Nat → Nat → List (Nat × Nat) → qT) → qT)
    (fun _ f => f 0 0 [])
    (fun w _ uJ idx f =>
     qc (land w bmask) fun v =>
     qc (add idx 1) fun idx1 =>
     uJ idx1 fun fc fm ns =>
      cond (beq v 0||beq v bmask)
       (qc (add fc 1) fun fc' => qc (lor fm (shiftLeft 1 idx)) fun fm' => f fc' fm' ns)
       (cond (qg v bstock) (f fc fm ns) (f fc fm ((idx,v) :: ns)))) ws) off k=k fc fm ns ∧
   fc=qq bmask ws ∧
   (∀ idx,fm.testBit idx=(decide (off ≤ idx∧idx < off+ws.length)&&qp bmask (ws.getD (idx - off) 0))) ∧
   (∀ i,i < ws.length → ¬qm bmask (ws.getD i 0) →
    (ws.getD i 0&&&bmask) ∉ bstock → (off+i,ws.getD i 0&&&bmask) ∈ ns):=by
  intro ws
  induction ws with
  | nil =>
   intro off k;refine ⟨0,0,[],rfl,rfl,fun idx => ?_,fun i hi => by simp at hi⟩
   simp
  | cons w ws ih =>
   intro off k
   obtain ⟨fc,fm,ns,heq,hfc,hfm,hns⟩:=ih (off+1)
    (fun fc fm ns =>
     cond (beq (land w bmask) 0||beq (land w bmask) bmask)
      (qc (add fc 1) fun fc' => qc (lor fm (shiftLeft 1 off)) fun fm' => k fc' fm' ns)
      (cond (qg (land w bmask) bstock) (k fc fm ns) (k fc fm ((off,land w bmask) :: ns))))
   have hmf:(beq (land w bmask) 0||beq (land w bmask) bmask)=qp bmask w:=rfl
   by_cases hfl:qp bmask w=true
   · refine ⟨fc+1,fm|||(1<<<off),ns,?_,?_,?_,?_⟩
     · change qc (land w bmask) (fun v => _)=_
       rw [qd,qd,heq,hmf,hfl,_bCt,qd,qd];rfl
     · change fc+1=if qp bmask w then qq bmask ws+1 else qq bmask ws
       simp [hfl,hfc]
     · intro idx
       rw [_to,hfm idx,_sLe,Nat.one_mul,Nat.testBit_two_pow];by_cases yM:idx=off
       · subst yM
         have h2:idx ≤ idx∧idx < idx+(ws.length+1):=by omega
         simp [h2,hfl]
       · have hne:off≠idx:=Ne.symm yM
         rw [_dFf hne,_bOf];by_cases hge:off ≤ idx
         · have yc:off+1 ≤ idx:=by omega
           have hlt:(idx < off+1+ws.length)↔(idx < off+(ws.length+1)):=by omega
           have yo:idx - off=(idx - (off+1))+1:=by omega
           simp [hge,yc,hlt,yo]
         · have h1:¬ (off+1 ≤ idx∧idx < off+1+ws.length):=by omega
           have h2:¬ (off ≤ idx∧idx < off+(w :: ws).length):=by omega
           rw [_dFf h1,_dFf h2];rfl
     · intro i hi yH hst
       cases i with
       | zero =>
        have:qm bmask w:=by simp only [qp,_bOt,beq_iff_eq] at hfl;exact hfl
        exact absurd this yH
       | succ i =>
        have he:off+(i+1)=off+1+i:=by omega
        rw [he];exact hns i (by simpa using hi) yH hst
   · have fv:qp bmask w=false:=_bEf.mpr hfl
     have qaM:∀ idx,fm.testBit idx=(decide (off ≤ idx∧idx < off+(w :: ws).length) &&
      qp bmask ((w :: ws).getD (idx - off) 0)):=by
      intro idx;rw [hfm idx];by_cases yM:idx=off
      · subst yM
        simp [fv]
      · by_cases hge:off ≤ idx
        · have yc:off+1 ≤ idx:=by omega
          have hlt:(idx < off+1+ws.length)↔(idx < off+(ws.length+1)):=by omega
          have yo:idx - off=(idx - (off+1))+1:=by omega
          simp [hge,yc,hlt,yo]
        · have h1:¬ (off+1 ≤ idx∧idx < off+1+ws.length):=by omega
          have h2:¬ (off ≤ idx∧idx < off+(w :: ws).length):=by omega
          rw [_dFf h1,_dFf h2];rfl
     by_cases fu:qg (land w bmask) bstock=true
     · refine ⟨fc,fm,ns,?_,?_,qaM,?_⟩
       · change qc (land w bmask) (fun v => _)=_
         rw [qd,qd,heq,hmf,fv,_bCf,fu,_bCt]
       · change fc=if qp bmask w then qq bmask ws+1 else qq bmask ws
         simp [fv,hfc]
       · intro i hi yH hst
         cases i with
         | zero => exact absurd ((qV _ _).mp fu) hst
         | succ i =>
          have he:off+(i+1)=off+1+i:=by omega
          rw [he];exact hns i (by simpa using hi) yH hst
     · have qbQ:qg (land w bmask) bstock=false:=_bEf.mpr fu
       refine ⟨fc,fm,(off,land w bmask) :: ns,?_,?_,qaM,?_⟩
       · change qc (land w bmask) (fun v => _)=_
         rw [qd,qd,heq,hmf,fv,_bCf,qbQ,_bCf]
       · change fc=if qp bmask w then qq bmask ws+1 else qq bmask ws
         simp [fv,hfc]
       · intro i hi yH hst
         cases i with
         | zero => exact _mCs
         | succ i =>
          have he:off+(i+1)=off+1+i:=by omega
          rw [he];exact _mCo _ (hns i (by simpa using hi) yH hst)
 obtain ⟨fc,fm,ns,h1,h2,h3,h4⟩:=gen ws 0 k;refine ⟨fc,fm,ns,h1,h2,fun idx => ?_,fun idx yM => ?_⟩
 · simpa using h3 idx
 · simpa using h4 idx yM
lemma jg {bm:Nat} {ws:List qa} (nd:ws.Nodup) {x:qa} (hx:x ∈ ws):qq bm (ws.erase x)+(if qp bm x then 1 else 0)=qq bm ws:=by
 rw [zS bm (nd.erase x),zS bm nd,kk nd];have hxS:x ∈ ws.toFinset:=_mTf.mpr hx;have h1:=z1 (m:=bm) (a:=x) (s:=ws.toFinset.erase x) (Finset.notMem_erase x _);rw [Finset.insert_erase hxS] at h1;have qaN:qp bm x=true↔qm bm x:=by simp [qp,qm]
 by_cases hf:qm bm x
 · simp [qaN.mpr hf,hf] at h1 ⊢;omega
 · have hff:qp bm x=false:=_bEf.mpr fun ht => hf (qaN.mp ht)
   simp [hff,hf] at h1 ⊢;omega
lemma kD {a b:Nat} {keep0 keep1:Bool} {outV:Nat} {outNeed:Bool} {pns:List (Nat × Nat)}:(outNeed=true → outV ∈ zY a b keep0 keep1 outV outNeed pns)∧(∀ q ∈ pns,(keep0=true∨q.1≠a) → (keep1=true∨q.1≠b) → q.2 ∈ zY a b keep0 keep1 outV outNeed pns):=by
 have step:∀ (l:List (Nat × Nat)) (acc:List Nat),
  (∀ z ∈ acc,z ∈ (List.rec (motive:=fun _ => List Nat → List Nat) id
   (fun p _ uJ acc =>
    cond (((!keep0&&beq p.1 a)||(!keep1&&beq p.1 b))||qg p.2 acc)
     (uJ acc) (uJ (p.2 :: acc))) l) acc) ∧
  (∀ q ∈ l,(keep0=true∨q.1≠a) → (keep1=true∨q.1≠b) →
   q.2 ∈ (List.rec (motive:=fun _ => List Nat → List Nat) id
    (fun p _ uJ acc =>
     cond (((!keep0&&beq p.1 a)||(!keep1&&beq p.1 b))||qg p.2 acc)
      (uJ acc) (uJ (p.2 :: acc))) l) acc):=by
  intro l
  induction l with
  | nil => intro acc;exact ⟨fun _ h => h,fun _ h => by simp at h⟩
  | cons p l ih =>
   intro acc;let yE:=(!keep0&&beq p.1 a)||(!keep1&&beq p.1 b);let fd:=cond (yE||qg p.2 acc) acc (p.2 :: acc)
   have yK:(List.rec (motive:=fun _ => List Nat → List Nat) id
    (fun p _ uJ acc =>
     cond (((!keep0&&beq p.1 a)||(!keep1&&beq p.1 b))||qg p.2 acc)
      (uJ acc) (uJ (p.2 :: acc))) (p :: l)) acc =
    (List.rec (motive:=fun _ => List Nat → List Nat) id
    (fun p _ uJ acc =>
     cond (((!keep0&&beq p.1 a)||(!keep1&&beq p.1 b))||qg p.2 acc)
      (uJ acc) (uJ (p.2 :: acc))) l) fd:=by
    dsimp only [fd,yE]
    cases ((!keep0&&beq p.1 a)||(!keep1&&beq p.1 b))||qg p.2 acc <;> rfl
   have ⟨yo,hmem⟩:=ih fd
   have qbR:∀ z ∈ acc,z ∈ fd:=by
    intro z hz;dsimp [fd]
    cases yE||qg p.2 acc
    · exact _mCo _ hz
    · exact hz
   refine ⟨fun z hz => yK▸yo z (qbR z hz),fun q hq h0 h1 => ?_⟩
   rw [yK]
   rcases _mCn.mp hq with rfl | hq
   · have hnd:yE=false:=by
      dsimp [yE]
      have c0:(!keep0&&beq q.1 a)=false:=by
       rcases h0 with rfl | hne
       · rfl
       · rw [beq_eq_b,beq_false_of_ne hne];simp
      have c1:(!keep1&&beq q.1 b)=false:=by
       rcases h1 with rfl | hne
       · rfl
       · rw [beq_eq_b,beq_false_of_ne hne];simp
      rw [c0,c1];rfl
     apply yo q.2;dsimp [fd];rw [hnd,_bFo]
     cases hc:qg q.2 acc
     · exact _mCs
     · exact (qV _ _).mp hc
   · exact hmem q hq h0 h1
 unfold zY
 cases outNeed
 · exact ⟨fun h => _bNc h,(step pns []).2⟩
 · exact ⟨fun _ => (step pns [outV]).1 outV _mCs,(step pns [outV]).2⟩
lemma zN {ws:List qa} (nd:ws.Nodup) {a b:Nat} (ha:a < ws.length) (hb:b < ws.length) (hne:a≠b):ws.getD b 0≠ws.getD a 0:=by
 intro e
 have e':ws[b]=ws[a]:=by
  simpa [_gDe,_gEl ha,_gEl hb] using e
 have qbS:=List.nodup_iff_injective_getElem.mp nd;have:(⟨b,hb⟩:Fin ws.length)=⟨a,ha⟩:=qbS e';exact hne (congrArg Fin.val this).symm
lemma uC {mask uO:qa} {yh:Bound} {ws:List qa} {history historyRev:List (qa × qa × qa)} {fuel a b:Nat} {keep0 keep1:Bool} {out:qa} (gw:Lower yh.1 yh.2.1 yh.2.2.2 yh.2.2.1) (fj:mask&&&yh.1=yh.1) (goalEq:uO&&&yh.1=yh.2.2.2) (nz:yh.2.2.2≠0) (nf:yh.2.2.2≠yh.1) (nd:ws.Nodup) (ha:a < ws.length) (hb:b < ws.length) (yT:a=b → keep1=true) (yB:out ∉ ws) (qdh:qP mask uO (fuel,ql out (qo ws keep0 keep1 (ws.getD a 0) (ws.getD b 0)),(out,ws.getD a 0,ws.getD b 0) :: history)):vc fuel a b keep0 keep1 out (ws.getD a 0) (ws.getD b 0) history historyRev (q3 yh.1 yh.2.1 ws (fun fc fm ns => ⟨yh.1,yh.2.1,yh.2.2.1,fc,fm,ns⟩))=false:=by
 rcases yh with ⟨bm,bst,blo,bg⟩
 dsimp only at gw fj goalEq nz nf
 obtain ⟨fc0,fm0,ns0,qbT,qbU,qaO,qbV⟩ :=
  uf bm bst ws (fun fc fm ns => ⟨bm,bst,blo,fc,fm,ns⟩)
 rw [qbT];let x:=ws.getD a 0;let y:=ws.getD b 0;let uS:=qo ws keep0 keep1 x y;let ws':=ql out uS;obtain ⟨nd',k,t,steps,live⟩:=qdh;change k ≤ fuel at steps;change LiveWord mask uO k t ws'.toFinset at live
 have gX:x ∈ ws:=by
  simp [x,_gDe,_gEl ha]
 have gb:y ∈ ws:=by
  simp [y,_gDe,_gEl hb]
 have gY:uS.Nodup:=by
  show (qo ws keep0 keep1 x y).Nodup
  rw [qL];exact qQ (qQ nd _ _) _ _
 have qbW:out ∉ uS:=by
  intro hm;change out ∈ qo ws keep0 keep1 x y at hm;rw [qL] at hm;exact yB (zA _ _ _ _ (zA _ _ _ _ hm))
 have qbX:add (sub (sub fc0 (cond (!keep0&&tbF fm0 a) 1 0)) (cond (!keep1&&tbF fm0 b) 1 0)) (cond (beq (land out bm) 0||beq (land out bm) bm) 1 0) =
  (qS bm ws'.toFinset).card:=by
  rw [← zS bm nd']
  have qbY:qq bm ws'=qq bm (out :: uS):=by
   rw [zS bm nd',zS bm (_nCs.mpr ⟨qbW,gY⟩)];congr 2;ext z;simp only [_mTf,_mCn,q1];rfl
  rw [qbY]
  have qbZ:qq bm (out :: uS)=qq bm uS+(if qp bm out then 1 else 0):=by
   change (if qp bm out then qq bm uS+1 else qq bm uS)=_
   cases qp bm out <;> simp
  rw [qbZ,qbU,zo,zo,qaO a,qaO b];simp only [_dTt ha,_dTt hb,_bTa,add_eq,sub_eq]
  have h1:qq bm (qf keep0 x ws)+(if !keep0&&qp bm x then 1 else 0)=qq bm ws:=by
   cases keep0
   · simpa [qf] using jg nd gX
   · simp [qf]
  have h2:qq bm (qf keep1 y (qf keep0 x ws))+(if !keep1&&qp bm y then 1 else 0) =
   qq bm (qf keep0 x ws):=by
   cases keep1
   · have hab:a≠b:=fun e => by have:=yT e;exact _bNc this
     have hxy:y≠x:=zN nd ha hb hab
     have hy':y ∈ qf keep0 x ws:=by
      cases keep0
      · exact (_mEr hxy).mpr gb
      · exact gb
     simpa [qf] using jg (qQ nd keep0 x) hy'
   · simp [qf]
  have qb0:qq bm uS=qq bm (qf keep1 y (qf keep0 x ws)):=by
   show qq bm (qo ws keep0 keep1 x y)=_;rw [qL]
  rw [qb0];have hm1:(beq (land out bm) 0||beq (land out bm) bm)=qp bm out:=rfl;rw [hm1]
  change (qq bm ws - cond (!keep0&&qp bm x) 1 0 - cond (!keep1&&qp bm y) 1 0) +
   cond (qp bm out) 1 0=qq bm (qf keep1 y (qf keep0 x ws))+(if qp bm out then 1 else 0)
  cases hk0:(!keep0&&qp bm x) <;> cases hk1:(!keep1&&qp bm y) <;> cases hm:qp bm out <;>
   simp only [hk0,hk1,_bCt,_bCf,_bFt,ite_true,ite_false] at h1 h2 ⊢ <;> omega
 apply _bEf.mpr;intro hc;simp only [vc,qd,zB,z4,vl,_bAt,_nLt] at hc;rw [qbX] at hc;obtain ⟨gZ,fw⟩:=hc;set fc:=(qS bm ws'.toFinset).card;set outV:=land out bm;set f5:=beq outV 0||beq outV bm;set outNeed:=!f5&&!qg outV bst;set uZ:=zY a b keep0 keep1 outV outNeed ns0
 have qaP:∀ w ∈ ws',qi bm bst (w&&&bm)∨(w&&&bm) ∈ uZ:=by
  intro w hw
  rcases q1.mp hw with rfl | hmem
  · by_cases hfl:qm bm w
    · left;rcases hfl with h | h;exact inl h;exact inr (inl h)
    · by_cases hst:(w&&&bm) ∈ bst
      · left;exact inr (inr hst)
      · right
        have fv:f5=false:=_bEf.mpr fun ht => by
         simp only [f5,outV,_bOt,_nEq,land_eq] at ht;exact hfl ht
        have qb1:qg outV bst=false:=_bEf.mpr fun ht => hst ((qV _ _).mp ht)
        exact (kD (a:=a) (b:=b) (keep0:=keep0) (keep1:=keep1)
         (outV:=outV) (outNeed:=outNeed) (pns:=ns0)).1 (by simp [outNeed,fv,qb1])
  · change w ∈ qo ws keep0 keep1 x y at hmem
    rw [qL] at hmem;have h1:=kE (qQ nd keep0 x) hmem;have h2:=kE nd h1.1;obtain ⟨idx,yM,gU⟩:=List.mem_iff_getElem.mp h2.1
    have gc:ws.getD idx 0=w:=by
     simpa [_gDe,_gEl yM] using gU
    have gT:keep0=true∨idx≠a:=by
     rcases h2.2 with rfl | hne
     · exact inl rfl
     · exact inr fun e => hne (by rw [← gc,e])
    have qb2:keep1=true∨idx≠b:=by
     rcases h1.2 with rfl | hne
     · exact inl rfl
     · exact inr fun e => hne (by rw [← gc,e])
    by_cases hfl:qm bm w
    · left;rcases hfl with h | h;exact inl h;exact inr (inl h)
    · by_cases hst:(w&&&bm) ∈ bst
      · left;exact inr (inr hst)
      · right
        have hin:(idx,w&&&bm) ∈ ns0:=by rw [← gc];exact qbV idx yM (by rwa [gc]) (by rwa [gc])
        exact (kD (a:=a) (b:=b) (keep0:=keep0) (keep1:=keep1) (outV:=outV) (outNeed:=outNeed) (pns:=ns0)).2 (idx,w&&&bm) hin gT qb2
 have pn:¬qm bm uO:=by simpa [qm,goalEq] using And.intro nz nf
 obtain ⟨n,hn,build⟩:=kt live bm fj pn;have hrem':fuel - fc < blo:=gZ
 cases gd:uZ with
 | nil =>
  have ya:∀ w ∈ qx bm ws'.toFinset,qi bm bst w:=by
   intro w hw;simp only [qx,zv,_fMi,Finset.mem_image,_mTf] at hw
   rcases hw with rfl | rfl | ⟨v,hv,rfl⟩
   · exact inl rfl
   · exact inr (inl rfl)
   · rcases qaP v hv with hav | hmem
     · exact hav
     · rw [gd] at hmem;simp at hmem
  obtain ⟨ys,hy,y0,avail⟩:=vZ build ya;have hit:qi bm (ys ++ bst) bg:=by rwa [← goalEq]
  have qaD:=gw ys y0 hit;omega
 | cons s0 ss =>
  rw [gd] at fw;simp only [_bAt,_nLt,add_eq,sub_eq] at fw;obtain ⟨_,_,qdN,uR⟩:=fw;set yg:=kn bm bst ((out,x,y) :: history) (s0 :: ss);set fs:=zL bm yg historyRev (out,x,y) bst;have qb3:∀ v ∈ s0 :: ss,v ∈ fs:=(ub fs (s0 :: ss)).mp uR
  have ya:∀ w ∈ qx bm ws'.toFinset,qi bm (fs ++ bst) w:=by
   intro w hw;simp only [qx,zv,_fMi,Finset.mem_image,_mTf] at hw
   rcases hw with rfl | rfl | ⟨v,hv,rfl⟩
   · exact inl rfl
   · exact inr (inl rfl)
   · rcases qaP v hv with hav | hmem
     · exact zg (fun z hz => inr (inr (List.mem_append_right _ hz))) hav
     · rw [gd] at hmem
       exact inr (inr (List.mem_append_left _ (qb3 _ hmem)))
  obtain ⟨ys,hy,y0,avail⟩:=vZ build ya;have qdv:=jO (jw bm yg historyRev (out,x,y) bst) y0
  have hit:qi bm ((fs ++ ys) ++ bst) bg:=by
   rw [← goalEq]
   exact zg (fun v hv => inr (inr (by
    simpa [_mAp,or_assoc,or_left_comm,or_comm] using hv))) avail
  have qaD:=gw (fs ++ ys) qdv hit;simp only [List.length_append] at qaD;omega
def zn (tok:Nat) (xs:List (Nat × Nat)):Option Nat :=
 List.rec none (fun p _ uJ => cond (beq p.1 tok) (some p.2) uJ) xs
def vi (d:PackedRows) (p:Nat) (k:List (Nat × Nat) → Nat → Bool):Bool :=
 qc (cond (beq p 0) 0 (sub (qw d true (sub p 1)) (sub p 1))) fun first =>
 qc (shiftRight d.word (add first p)) fun uL =>
 qc (kp (xor uL (add uL 1))) fun qaG =>
 cond (beq qaG 0) (k [] 0) (
  let width:=d.tokenBits
  qc (sub (shiftLeft 1 width) 1) fun qdI =>
  qc (land (shiftRight d.tokens (mul width first))
   (sub (shiftLeft 1 (mul qaG width)) 1)) fun qaF =>
  (Nat.rec (motive:=fun _ => Nat → Nat → List (Nat × Nat) → Nat → Bool) (fun _ _ xs bm => k xs bm)
   (fun _ uJ idx sl xs bm =>
    qc (land sl qdI) fun tok =>
    qc (lor bm (shiftLeft 1 tok)) fun bm' =>
    qc (shiftRight sl width) fun sl' =>
    qc (add idx 1) fun idx' =>
    uJ idx' sl' ((tok,idx) :: xs) bm') qaG) first qaF [] 0)
lemma kb (d:PackedRows) (p:Nat) (k:List (Nat × Nat) → Nat → Bool):∃ xs bm,vi d p k=k xs bm:=by
 unfold vi;simp only [qd]
 cases beq _ 0
 · rw [_bCf]
   have qaE:∀ (n idx sl:Nat) (xs:List (Nat × Nat)) (bm:Nat),
    ∃ xs' bm',(Nat.rec (motive:=fun _ => Nat → Nat → List (Nat × Nat) → Nat → Bool) (fun _ _ xs bm => k xs bm)
     (fun _ uJ idx sl xs bm => uJ (idx.add 1) (sl.shiftRight d.tokenBits)
      ((sl.land ((shiftLeft 1 d.tokenBits).sub 1),idx) :: xs)
      (bm.lor (shiftLeft 1 (sl.land ((shiftLeft 1 d.tokenBits).sub 1))))) n) idx sl xs bm=k xs' bm':=by
    intro n;induction n with
    | zero => intro _ _ xs bm;exact ⟨xs,bm,rfl⟩
    | succ n ih => intro _ _ _ _;exact ih _ _ _ _
   exact qaE _ _ _ [] 0
 · exact ⟨[],0,rfl⟩
def vD (d:PackedRows) (p:Nat) (k:List (Nat × Nat) → Nat → Bool):Bool :=
 qc (qC d.lengths d.lengthBits p) fun cnt =>
 cond (beq cnt 0) (k [] 0) (
  qc (Nat.div p 8) fun gB =>
  qc (Nat.rec (qC d.offsets d.offsetBits gB)
   (fun i acc => add acc (qC d.lengths d.lengthBits (add (mul gB 8) i))) (Nat.mod p 8)) fun lo =>
  qc (add d.parentBits d.tokenBits) fun ew =>
  qc (sub (shiftLeft 1 d.parentBits) 1) fun qdJ =>
  qc (sub (shiftLeft 1 ew) 1) fun qdK =>
  qc (land (shiftRight d.references (mul ew lo))
   (sub (shiftLeft 1 (mul cnt ew)) 1)) fun qaF =>
  (Nat.rec (motive:=fun _ => Nat → List (Nat × Nat) → Nat → Bool) (fun _ xs bm => k xs bm)
   (fun _ uJ sl xs bm =>
    qc (land sl qdK) fun gz =>
    qc (shiftRight gz d.parentBits) fun tok =>
    qc (land gz qdJ) fun dst =>
    qc (lor bm (shiftLeft 1 tok)) fun bm' =>
    qc (shiftRight sl ew) fun sl' =>
    uJ sl' ((tok,dst) :: xs) bm') cnt) qaF [] 0)
lemma km (d:PackedRows) (p:Nat) (k:List (Nat × Nat) → Nat → Bool):∃ xs bm,vD d p k=k xs bm:=by
 unfold vD;simp only [qd]
 cases beq _ 0
 · rw [_bCf]
   have qaE:∀ (n sl:Nat) (xs:List (Nat × Nat)) (bm:Nat),
    ∃ xs' bm',(Nat.rec (motive:=fun _ => Nat → List (Nat × Nat) → Nat → Bool) (fun _ xs bm => k xs bm)
     (fun _ uJ sl xs bm => uJ (sl.shiftRight (d.parentBits.add d.tokenBits))
      (((sl.land ((shiftLeft 1 (d.parentBits.add d.tokenBits)).sub 1)).shiftRight d.parentBits,(sl.land ((shiftLeft 1 (d.parentBits.add d.tokenBits)).sub 1)).land ((shiftLeft 1 d.parentBits).sub 1)) :: xs)
      (bm.lor (shiftLeft 1 ((sl.land ((shiftLeft 1 (d.parentBits.add d.tokenBits)).sub 1)).shiftRight d.parentBits)))) n) sl xs bm=k xs' bm':=by
    intro n;induction n with
    | zero => intro _ xs bm;exact ⟨xs,bm,rfl⟩
    | succ n ih => intro _ _ _;exact ih _ _ _
   exact qaE _ _ [] 0
 · exact ⟨[],0,rfl⟩
structure qk where
 w:Nat
 up:Nat
 dn:Nat
 pos:Nat
 neg:Nat
 undir:Nat
 soleU:Nat
 rem1U:Nat
 dSole:Nat
def v2 (xs:List qk) (k:List qk → Bool):Bool :=
 (List.rec (motive:=fun _ => (List qk → Bool) → Bool) (fun f => f [])
  (fun wr _ uJ f =>
   qc wr.pos fun pos => qc wr.neg fun neg => qc wr.undir fun undir =>
    qc wr.soleU fun soleU => qc wr.rem1U fun rem1U => qc wr.dSole fun dSole =>
     uJ fun uL => f (⟨wr.w,wr.up,wr.dn,pos,neg,undir,soleU,rem1U,dSole⟩ :: uL)) xs) k
lemma j3 (xs:List qk) (k:List qk → Bool):v2 xs k=k xs:=by
 induction xs generalizing k with
 | nil => rfl
 | cons wr xs ih =>
  rcases wr with ⟨w,up,dn,pos,neg,undir,soleU,rem1U,dSole⟩
  change qc pos (fun pos' => qc neg (fun neg' => qc undir (fun undir' =>
   qc soleU (fun soleU' => qc rem1U (fun rem1U' => qc dSole (fun dSole' =>
    v2 xs (fun uL => k (⟨w,up,dn,pos',neg',undir',soleU',rem1U',dSole'⟩ :: uL))))))))=_
  simp only [qd,ih]
def vN (xs:List qk) (k:List qk → Bool):Bool :=
 (List.rec (motive:=fun _ => (List qk → Bool) → Bool) (fun f => f [])
  (fun wr _ uJ f =>
   qc wr.pos fun pos => qc wr.neg fun neg => qc wr.undir fun undir =>
    qc wr.soleU fun soleU => qc wr.rem1U fun rem1U =>
     uJ fun uL => f (⟨wr.w,wr.up,wr.dn,pos,neg,undir,soleU,rem1U,wr.dSole⟩ :: uL)) xs) k
lemma j5 (xs:List qk) (k:List qk → Bool):vN xs k=k xs:=by
 induction xs generalizing k with
 | nil => rfl
 | cons wr xs ih =>
  rcases wr with ⟨w,up,dn,pos,neg,undir,soleU,rem1U,dSole⟩
  change qc pos (fun pos' => qc neg (fun neg' => qc undir (fun undir' =>
   qc soleU (fun soleU' => qc rem1U (fun rem1U' =>
    vN xs (fun uL => k (⟨w,up,dn,pos',neg',undir',soleU',rem1U',dSole⟩ :: uL)))))))=_
  simp only [qd,ih]
def vz (full:Nat) (needDir needOpp:Bool) (ws:List qj) (k:Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool):Bool :=
 (List.rec (motive:=fun _ => (Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) → Bool)
  (fun f => f 0 0 0 0 0 0 0)
  (fun tw _ more f =>
   more fun u1 u2 u3 u4 d1 d2 d3 =>
    qc (xor tw.2.1 tw.2.2) fun cu =>
     qc (lor u1 cu) fun nu1 =>
      qc (lor u2 (land u1 cu)) fun nu2 =>
       qc (lor u3 (land u2 cu)) fun nu3 =>
        qc (cond needOpp (lor u4 (land u3 cu)) 0) fun nu4 =>
         cond needDir
          (qc (land tw.2.1 (xor tw.2.2 full)) fun cd =>
           qc (lor d1 cd) fun nd1 =>
            qc (lor d2 (land d1 cd)) fun nd2 =>
             qc (lor d3 (land d2 cd)) fun nd3 =>
              f nu1 nu2 nu3 nu4 nd1 nd2 nd3)
          (f nu1 nu2 nu3 nu4 0 0 0))
  ws) k
def qh (p:Nat → Bool) (ws:List qa):Nat:=(ws.filter p).length
lemma k8 {l:List qa} {p:qa → Bool} {z:qa} (nd:l.Nodup) (hz:z ∈ l):((l.erase z).filter p).length+(if p z then 1 else 0)=(l.filter p).length:=by
 induction l with
 | nil => simp at hz
 | cons a l ih =>
  have ⟨_,ndl⟩:=_nCs.mp nd
  rw [_eCn];by_cases heq:a=z
  · subst heq;simp only [beq_self_eq_true,ite_true,_fCt];cases p a <;> simp
  · have hf:(a == z)=false:=beq_false_of_ne heq
    have hzl:z ∈ l:=(_mCn.mp hz).resolve_left (Ne.symm heq)
    simp only [hf,_bFt,ite_false,_fCt];have yK:=ih ndl hzl
    cases p a <;> simp <;> omega
lemma kg {ws:List qa} {p:qa → Bool} {a b:Nat} {k0 k1:Bool} (nd:ws.Nodup) (ha:a < ws.length) (hb:b < ws.length) (yT:a=b → k1=true):qh p (qo ws k0 k1 (ws.getD a 0) (ws.getD b 0))+(if !k0&&p (ws.getD a 0) then 1 else 0)+(if !k1&&p (ws.getD b 0) then 1 else 0)=qh p ws:=by
 rw [qL];set x:=ws.getD a 0;set y:=ws.getD b 0
 have hx:x ∈ ws:=by
  simp [x,_gDe,_gEl ha]
 have hy:y ∈ ws:=by
  simp [y,_gDe,_gEl hb]
 have h1:qh p (qf k0 x ws)+(if !k0&&p x then 1 else 0)=qh p ws:=by
  cases k0
  · simpa [qf,qh] using k8 nd hx
  · simp [qf]
 have h2:qh p (qf k1 y (qf k0 x ws))+(if !k1&&p y then 1 else 0) =
  qh p (qf k0 x ws):=by
  cases k1
  · have hab:a≠b:=fun e => by have:=yT e;exact _bNc this
    have hxy:y≠x:=zN nd ha hb hab
    have hy':y ∈ qf k0 x ws:=by
     cases k0
     · exact (_mEr hxy).mpr hy
     · exact hy
    simpa [qf,qh] using k8 (qQ nd k0 x) hy'
  · simp [qf]
 omega
lemma kP {ps ns:List Nat} {needDir needOpp:Bool} {tws:List qj}
 (uR:qF ps ns tws) (k:Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
 let full:=2 ^ (ps.length*ns.length) - 1;let ws:=tws.map fst;let yF:=fun bit => qh (fun w => (xor (qb ps ns w).1 (qb ps ns w).2).testBit bit) ws
 let y1:=fun bit => qh (fun w => (land (qb ps ns w).1 (xor (qb ps ns w).2 full)).testBit bit) ws
 ∃ u1 u2 u3 u4 d1 d2 d3,
  vz full needDir needOpp tws k=k u1 u2 u3 u4 d1 d2 d3 ∧
  (∀ bit,u1.testBit bit=decide (1 ≤ yF bit) ∧ u2.testBit bit=decide (2 ≤ yF bit) ∧ u3.testBit bit=decide (3 ≤ yF bit) ∧ (needOpp=true → u4.testBit bit=decide (4 ≤ yF bit)) ∧ (needDir=true → d1.testBit bit=decide (1 ≤ y1 bit) ∧ d2.testBit bit=decide (2 ≤ y1 bit) ∧
    d3.testBit bit=decide (3 ≤ y1 bit))):=by
 let full:=2 ^ (ps.length*ns.length) - 1
 induction tws generalizing k with
 | nil =>
  refine ⟨0,0,0,0,0,0,0,rfl,fun bit => ?_⟩
  simp [qh]
 | cons tw tws ih =>
  have htw:tw.2=qb ps ns tw.1:=uR tw _mCs
  have htail:qF ps ns tws:=fun x hx => uR x (_mCo _ hx)
  obtain ⟨u1,u2,u3,u4,d1,d2,d3,qb4,qb5⟩:=ih htail (fun u1 u2 u3 u4 d1 d2 d3 =>
   qc (xor tw.2.1 tw.2.2) fun cu =>
    qc (lor u1 cu) fun nu1 =>
     qc (lor u2 (land u1 cu)) fun nu2 =>
      qc (lor u3 (land u2 cu)) fun nu3 =>
       qc (cond needOpp (lor u4 (land u3 cu)) 0) fun nu4 =>
        cond needDir
         (qc (land tw.2.1 (xor tw.2.2 full)) fun cd =>
          qc (lor d1 cd) fun nd1 =>
           qc (lor d2 (land d1 cd)) fun nd2 =>
            qc (lor d3 (land d2 cd)) fun nd3 =>
             k nu1 nu2 nu3 nu4 nd1 nd2 nd3)
         (k nu1 nu2 nu3 nu4 0 0 0))
  let cu:=xor tw.2.1 tw.2.2;let cd:=land tw.2.1 (xor tw.2.2 full);let nu1:=lor u1 cu;let nu2:=lor u2 (land u1 cu);let nu3:=lor u3 (land u2 cu);let nu4:=cond needOpp (lor u4 (land u3 cu)) 0;let nd1:=cond needDir (lor d1 cd) 0;let nd2:=cond needDir (lor d2 (land d1 cd)) 0;let nd3:=cond needDir (lor d3 (land d2 cd)) 0;refine ⟨nu1,nu2,nu3,nu4,nd1,nd2,nd3,?_,fun bit => ?_⟩
  · change vz full needDir needOpp tws _=_
    rw [qb4]
    cases needDir <;> simp [qd,nu1,nu2,nu3,nu4,nd1,nd2,nd3,cu,cd]
  · obtain ⟨s1,s2,s3,s4,sd⟩:=qb5 bit
    have qb6:cu=xor (qb ps ns tw.1).1 (qb ps ns tw.1).2:=by dsimp [cu];rw [htw]
    have qb7:cd=land (qb ps ns tw.1).1 (xor (qb ps ns tw.1).2 full):=by dsimp [cd];rw [htw]
    set uc:=qh (fun w => (xor (qb ps ns w).1 (qb ps ns w).2).testBit bit) (tws.map fst)
    set dc:=qh (fun w => (land (qb ps ns w).1 (xor (qb ps ns w).2 full)).testBit bit) (tws.map fst)
    have qb8:qh (fun w => (xor (qb ps ns w).1 (qb ps ns w).2).testBit bit) ((tw :: tws).map fst) =
     uc+(if cu.testBit bit then 1 else 0):=by
     dsimp only [uc,qh];rw [_lMc,_fCt,← qb6]
     cases cu.testBit bit <;> simp
    have qb9:qh (fun w => (land (qb ps ns w).1 (xor (qb ps ns w).2 (2 ^ (ps.length*ns.length) - 1))).testBit bit) ((tw :: tws).map fst) =
     dc+(if cd.testBit bit then 1 else 0):=by
     dsimp only [dc,qh,full];rw [_lMc,_fCt,← qb7]
     cases cd.testBit bit <;> simp
    dsimp only;simp only [qb8,qb9];change u1.testBit bit=decide (1 ≤ uc) at s1;change u2.testBit bit=decide (2 ≤ uc) at s2;change u3.testBit bit=decide (3 ≤ uc) at s3;change needOpp=true → u4.testBit bit=decide (4 ≤ uc) at s4;change needDir=true → d1.testBit bit=decide (1 ≤ dc)∧d2.testBit bit=decide (2 ≤ dc)∧d3.testBit bit=decide (3 ≤ dc) at sd;generalize uc=U at *
    generalize dc=D at *
    refine ⟨?_,?_,?_,?_,?_⟩
    · change (u1|||cu).testBit bit=_;rw [_to,s1];cases cu.testBit bit <;> by_cases h:1 ≤ U <;> simp [h] <;> omega
    · change (u2|||(u1&&&cu)).testBit bit=_;rw [_to,_ta,s1,s2];cases cu.testBit bit <;> by_cases h1:1 ≤ U <;> by_cases h2:2 ≤ U <;> simp [h1,h2] <;> omega
    · change (u3|||(u2&&&cu)).testBit bit=_;rw [_to,_ta,s2,s3];cases cu.testBit bit <;> by_cases h2:2 ≤ U <;> by_cases h3:3 ≤ U <;> simp [h2,h3] <;> omega
    · intro ho;dsimp [nu4];rw [ho,_bCt];change (u4|||(u3&&&cu)).testBit bit=_;rw [_to,_ta,s3,s4 ho]
      cases cu.testBit bit <;> by_cases h3:3 ≤ U <;> by_cases h4:4 ≤ U <;> simp [h3,h4] <;> omega
    · intro hd;obtain ⟨d1s,d2s,d3s⟩:=sd hd
      refine ⟨?_,?_,?_⟩
      · dsimp [nd1];rw [hd,_bCt];change (d1|||cd).testBit bit=_;rw [_to,d1s];cases cd.testBit bit <;> by_cases h:1 ≤ D <;> simp [h] <;> omega
      · dsimp [nd2];rw [hd,_bCt];change (d2|||(d1&&&cd)).testBit bit=_;rw [_to,_ta,d1s,d2s];cases cd.testBit bit <;> by_cases h1:1 ≤ D <;> by_cases h2:2 ≤ D <;> simp [h1,h2] <;> omega
      · dsimp [nd3];rw [hd,_bCt];change (d3|||(d2&&&cd)).testBit bit=_;rw [_to,_ta,d2s,d3s];cases cd.testBit bit <;> by_cases h2:2 ≤ D <;> by_cases h3:3 ≤ D <;> simp [h2,h3] <;> omega
lemma vq {α:Type} {f:Nat → α → Bool} {g:Nat → α → Nat → α → Bool} (rows:List α) (off:Nat) (h:(List.rec (motive:=fun _ => Nat → Bool) (fun _ => true) (fun wx fH fI a => f a wx&&((List.rec (motive:=fun _ => Nat → Bool) (fun _ => true) (fun wy _ yJ b => g a wx b wy&&yJ (add b 1)) fH) (add a 1))&&fI (add a 1)) rows) off=true):(∀ (i:Nat) (hi:i < rows.length),f (off+i) rows[i]=true)∧(∀ (i j:Nat) (hij:i < j) (hj:j < rows.length),g (off+i) rows[i] (off+j) rows[j]=true):=by
 have qdw:∀ (xs:List α) (o:Nat) (q:Nat → α → Bool),
  (List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
   (fun wy _ yJ b => q b wy&&yJ (add b 1)) xs) o=true →
  ∀ (k:Nat) (hk:k < xs.length),q (o+k) xs[k]=true:=by
  intro xs
  induction xs with
  | nil => intro _ _ _ k hk;simp at hk
  | cons y ys ih =>
   intro o q hq k hk
   change (q o y&&(List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
    (fun wy _ yJ b => q b wy&&yJ (add b 1)) ys) (o+1))=true at hq
   rcases _bAt.mp hq with ⟨h0,fw⟩
   cases k with
   | zero => simpa using h0
   | succ k =>
    have he:o+(k+1)=(o+1)+k:=by omega
    rw [he];exact ih (o+1) q fw k (by simpa using hk)
 induction rows generalizing off with
 | nil => exact ⟨fun _ hi => by simp at hi,fun _ _ _ hj => by simp at hj⟩
 | cons x xs ih =>
  change (f off x &&
   ((List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
    (fun wy _ yJ b => g off x b wy&&yJ (add b 1)) xs) (off+1)) &&
   (List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
    (fun wx fH fI a =>
     f a wx &&
     ((List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
      (fun wy _ yJ b => g a wx b wy&&yJ (add b 1)) fH) (add a 1)) &&
     fI (add a 1)) xs) (off+1))=true at h
  rcases _bAt.mp h with ⟨qca,fw⟩
  rcases _bAt.mp qca with ⟨hf0,qcb⟩
  have ⟨ihf,ihg⟩:=ih (off+1) fw
  refine ⟨fun i hi => ?_,fun i j hij hj => ?_⟩
  · cases i with
    | zero => simpa using hf0
    | succ i =>
     have he:off+(i+1)=(off+1)+i:=by omega
     rw [he];exact ihf i (by simpa using hi)
  · cases i with
    | zero =>
     cases j with
     | zero => omega
     | succ j =>
      have he:off+(j+1)=(off+1)+j:=by omega
      simpa [he] using qdw xs (off+1) (g off x) qcb j (by simpa using hj)
    | succ i =>
     cases j with
     | zero => omega
     | succ j =>
      have he1:off+(i+1)=(off+1)+i:=by omega
      have he2:off+(j+1)=(off+1)+j:=by omega
      rw [he1,he2];exact ihg i j (by omega) (by simpa using hj)
def vS (uQ dropIdx:Nat) (rows:List qk):Bool :=
 (List.rec (motive:=fun _ => Nat → Bool) (fun _ => false)
  (fun wr _ uJ idx =>
   (!(beq idx dropIdx)&&!(beq (land uQ wr.pos) 0)&&!(beq (land uQ wr.neg) 0)) ||
    uJ (add idx 1)) rows) 0
def vw (uQ a b:Nat) (keep0 keep1:Bool) (rows:List qk):Bool :=
 (List.rec (motive:=fun _ => Nat → Bool) (fun _ => false)
  (fun wr _ uJ idx =>
   let yE:=(!keep0&&beq idx a)||(!keep1&&beq idx b)
   (!yE&&!(beq (land uQ wr.pos) 0)&&!(beq (land uQ wr.neg) 0)) ||
    uJ (add idx 1)) rows) 0
def v7 (a b:Nat) (keep0 keep1:Bool) (yn:Nat) (rows:List qk):List Nat :=
 yn :: ((List.rec (motive:=fun _ => Nat → List Nat) (fun _ => [])
  (fun wr _ uJ idx =>
   let yE:=(!keep0&&beq idx a)||(!keep1&&beq idx b)
   cond yE (uJ (add idx 1)) (wr.pos :: uJ (add idx 1))) rows) 0)
def qX (full:Nat) (rows:List qk) (dropIdx:Nat) (up dn uP needU rem1U:Nat):Bool :=
 qc (lor (land needU uP) (land rem1U (xor uP full))) fun uQ =>
  !(beq uQ 0) &&
  ((!(beq (land uQ (land up (xor dn full))) 0) && !(beq (land uQ (land (xor up full) dn)) 0)) || vS uQ dropIdx rows)
def qY (full:Nat) (rows:List qk) (a b:Nat) (keep0 keep1:Bool) (up dn uP needU rem1U:Nat):Bool :=
 qc (lor (land needU uP) (land rem1U (xor uP full))) fun uQ =>
  !(beq uQ 0) &&
  ((!(beq (land uQ (land up (xor dn full))) 0) && !(beq (land uQ (land (xor up full) dn)) 0)) || vw uQ a b keep0 keep1 rows)
lemma vA {mask goal out:qa} {ps ns ws:List Nat} {a b k t:Nat} {keep0 keep1:Bool} {needU:Nat} (hpM:∀ i < ps.length,mask.testBit (ps.getD i 0)=true) (hnM:∀ j < ns.length,mask.testBit (ns.getD j 0)=true) (hpG:∀ i < ps.length,goal.testBit (ps.getD i 0)=true) (hnG:∀ j < ns.length,goal.testBit (ns.getD j 0)=false) (ge:∀ bit,needU.testBit bit=true → bit < ps.length*ns.length∧qh (fun w => (xor (qb ps ns w).1 (qb ps ns w).2).testBit bit) (qo ws keep0 keep1 (ws.getD a 0) (ws.getD b 0))=0) (live:LiveWord mask goal k t (ql out (qo ws keep0 keep1 (ws.getD a 0) (ws.getD b 0))).toFinset):beq (land needU (xor (qb ps ns out).1 (qb ps ns out).2)) needU=true:=by
 apply _nEq.mpr;apply _nTb;intro bit;rw [tb_land]
 cases hn:needU.testBit bit
 · rfl
 · rw [_bTa]
   obtain ⟨fo,fM⟩:=ge bit hn;obtain ⟨_,hi,hj,g0⟩:=qZ fo;set i:=bit / ns.length;set j:=bit % ns.length;set p:=ps.getD i 0;set n:=ns.getD j 0;by_contra qcc
   have g3:(xor (qb ps ns out).1 (qb ps ns out).2).testBit bit=false :=
    _bEf.mpr qcc
   have uR:∀ w ∈ (ql out (qo ws keep0 keep1 (ws.getD a 0) (ws.getD b 0))).toFinset,
    zy p n w:=by
    intro w hw;rw [_mTf,q1] at hw
    have yy:(xor (qb ps ns w).1 (qb ps ns w).2).testBit bit=false:=by
     rcases hw with rfl | hm
     · exact g3
     · by_contra ht
       have ht':(xor (qb ps ns w).1 (qb ps ns w).2).testBit bit=true:=by
        cases h:(xor (qb ps ns w).1 (qb ps ns w).2).testBit bit <;> simp_all
       have yc:0 < qh (fun w => (xor (qb ps ns w).1 (qb ps ns w).2).testBit bit)
        (qo ws keep0 keep1 (ws.getD a 0) (ws.getD b 0)) :=
        _lPm (_mFl.mpr ⟨hm,ht'⟩)
       omega
    rw [tb_xor,← g0,qJ ps ns w i j hi hj,qK ps ns w i j hi hj] at yy;change w.testBit p=w.testBit n;change (w.testBit p ^^ w.testBit n)=false at yy
    cases h1:w.testBit p <;> cases h2:w.testBit n <;> simp only [h1,h2] at yy ⊢
    · exact _bNc yy
    · exact _bNc yy
   have hag:=k7 live ((hpM i hi).trans (hnM j hj).symm) uR;change goal.testBit (ps.getD i 0)=goal.testBit (ns.getD j 0) at hag;rw [hpG i hi,hnG j hj] at hag;exact _bNc hag
lemma vj {mask goal out:qa} {ps ns ws:List Nat} {a b k:Nat} {keep0 keep1:Bool} {needD:Nat} (hpG:∀ i < ps.length,goal.testBit (ps.getD i 0)=true) (hnG:∀ j < ns.length,goal.testBit (ns.getD j 0)=false) (ge:∀ bit,needD.testBit bit=true → bit < ps.length*ns.length∧qh (fun w => (land (qb ps ns w).1 (xor (qb ps ns w).2 (2 ^ (ps.length*ns.length) - 1))).testBit bit) (qo ws keep0 keep1 (ws.getD a 0) (ws.getD b 0))=0) (live:LiveWord mask goal k 0 (ql out (qo ws keep0 keep1 (ws.getD a 0) (ws.getD b 0))).toFinset):beq (land needD (land (qb ps ns out).1 (xor (qb ps ns out).2 (2 ^ (ps.length*ns.length) - 1)))) needD=true:=by
 apply _nEq.mpr;apply _nTb;intro bit;rw [tb_land]
 cases hn:needD.testBit bit
 · rfl
 · rw [_bTa]
   obtain ⟨fo,fM⟩:=ge bit hn;obtain ⟨_,hi,hj,g0⟩:=qZ fo;set i:=bit / ns.length;set j:=bit % ns.length;obtain ⟨w,hw,wp,wn⟩:=z8 live (hpG i hi) (hnG j hj)
   have gF:(land (qb ps ns w).1 (xor (qb ps ns w).2 (2 ^ (ps.length*ns.length) - 1))).testBit bit=true:=by
    rw [tb_land,tb_xor,_t2p,_dTt fo,← g0,qJ ps ns w i j hi hj,qK ps ns w i j hi hj,wp,wn];rfl
   rw [_mTf,q1] at hw
   rcases hw with rfl | hm
   · exact gF
   · exfalso
     let y2:qa → Bool:=fun w =>
      (land (qb ps ns w).1 (xor (qb ps ns w).2 (2 ^ (ps.length*ns.length) - 1))).testBit bit
     have yc:0 < qh y2 (qo ws keep0 keep1 (ws.getD a 0) (ws.getD b 0)) :=
      _lPm ((_mFl (p:=y2)).mpr ⟨hm,gF⟩)
     exact Nat.ne_of_gt yc fM
lemma k4 {x:Nat} (h:beq x 0=false):∃ bit,x.testBit bit=true:=by
 by_contra! uR
 have hx0:x=0:=by apply _nTb;intro k;simp [uR k]
 rw [hx0] at h;exact _bNc h
lemma v5 {mask goal:qa} {ps ns:List Nat} {ws':List qa} {uQ:Nat} {v:qa} (hpM:∀ i < ps.length,mask.testBit (ps.getD i 0)=true) (hnM:∀ j < ns.length,mask.testBit (ns.getD j 0)=true) (hpG:∀ i < ps.length,goal.testBit (ps.getD i 0)=true) (hnG:∀ j < ns.length,goal.testBit (ns.getD j 0)=false) (signed:z5 mask goal ws'.toFinset) (hv:v ∈ ws') (gf:∀ bit,uQ.testBit bit=true → bit < ps.length*ns.length∧∀ w ∈ ws',(xor (qb ps ns w).1 (qb ps ns w).2).testBit bit=true → (xor (qb ps ns v).1 (qb ps ns v).2).testBit bit=true → w=v) (yc:beq (land uQ (land (qb ps ns v).1 (xor (qb ps ns v).2 (2 ^ (ps.length*ns.length) - 1)))) 0=false) (yC:beq (land uQ (land (xor (qb ps ns v).1 (2 ^ (ps.length*ns.length) - 1)) (qb ps ns v).2)) 0=false):False:=by
 obtain ⟨sg,sep⟩:=signed;obtain ⟨b1,hb1⟩:=k4 yc;obtain ⟨b2,hb2⟩:=k4 yC;rw [tb_land,_bAt,tb_land,_bAt,tb_xor] at hb1 hb2;obtain ⟨hu1,qcd,g4⟩:=hb1;obtain ⟨hu2,g5,qce⟩:=hb2;obtain ⟨qaQ,qcf⟩:=gf b1 hu1;obtain ⟨qaR,qcg⟩:=gf b2 hu2
 have qbp:∀ (bit:Nat) (hlt:bit < ps.length*ns.length) (s:Bool),
  (∀ w ∈ ws',(xor (qb ps ns w).1 (qb ps ns w).2).testBit bit=true → (xor (qb ps ns v).1 (qb ps ns v).2).testBit bit=true → w=v) →
  (qb ps ns v).1.testBit bit=s → (qb ps ns v).2.testBit bit=!s → sg v=s:=by
  intro bit hlt s qch hv1 hv2;obtain ⟨_,hi,hj,heq⟩:=qZ hlt;set i:=bit / ns.length;set j:=bit % ns.length;obtain ⟨w,hw,hwp,hwn⟩:=sep (ps.getD i 0) (ns.getD j 0) (hpM i hi) (hnM j hj) (hpG i hi) (hnG j hj)
  have qci:(xor (qb ps ns w).1 (qb ps ns w).2).testBit bit=true:=by
   rw [tb_xor,← heq,qJ ps ns w i j hi hj,qK ps ns w i j hi hj,hwp,hwn]
   cases sg w <;> rfl
  have qcj:(xor (qb ps ns v).1 (qb ps ns v).2).testBit bit=true:=by
   rw [tb_xor,hv1,hv2];cases s <;> rfl
  have hwv:w=v:=qch w (_mTf.mp hw) qci qcj
  subst hwv;rw [← heq,qJ ps ns w i j hi hj] at hv1;exact hwp.symm.trans hv1
 have qck:(qb ps ns v).2.testBit b1=false:=by
  rw [_t2p,_dTt qaQ] at g4
  cases h:(qb ps ns v).2.testBit b1
  · rfl
  · rw [h] at g4;exact _bNc g4
 have qcl:(qb ps ns v).1.testBit b2=false:=by
  rw [_t2p,_dTt qaR] at g5
  cases h:(qb ps ns v).1.testBit b2
  · rfl
  · rw [h] at g5;exact _bNc g5
 have hs1:sg v=true:=qbp b1 qaQ true qcf qcd qck
 have hs2:sg v=false:=qbp b2 qaR false qcg qcl qce
 rw [hs1] at hs2;exact _bNc hs2
def qv (goal:Nat):List Nat :=
 (List.range 25).filter (fun i => tbF goal i)
def qu (mask goal:Nat):List Nat :=
 (List.range 25).filter (fun i => tbF mask i&&!tbF goal i)
lemma kB {mask goal:Nat} (hg:qE mask goal) (i:Nat) (hi:i < (qv goal).length):mask.testBit ((qv goal).getD i 0)=true∧goal.testBit ((qv goal).getD i 0)=true:=by
 have hm:(qv goal).getD i 0 ∈ qv goal:=by
  simp [_gDe,_gEl hi]
 have hf:=(_mFl.mp hm).2;rw [zo] at hf;exact ⟨jB hg hf,hf⟩
lemma kc (mask goal:Nat) (j:Nat) (hj:j < (qu mask goal).length):mask.testBit ((qu mask goal).getD j 0)=true∧goal.testBit ((qu mask goal).getD j 0)=false:=by
 have hm:(qu mask goal).getD j 0 ∈ qu mask goal:=by
  simp [_gDe,_gEl hj]
 have hf:=(_mFl.mp hm).2;simp only [_bAt,_bNe,zo] at hf;exact hf
def q7 (full uV uT u9 uX yu:Nat) (needDir needOpp:Bool) (tws:List qj):List qk :=
 List.rec [] (fun tw _ uL =>
  let up:=tw.2.1;let dn:=tw.2.2
  let pos:=land up (xor dn full)
  let neg:=land (xor up full) dn
  let undir:=xor up dn
  let soleU:=lor uV (land uT undir)
  let rem1U:=cond needOpp (lor (land uT (xor undir full)) (land u9 undir)) 0
  let dSole:=cond needDir (lor uX (land yu pos)) 0
  ⟨tw.1,up,dn,pos,neg,undir,soleU,rem1U,dSole⟩ :: uL) tws
lemma zT (full uV uT u9 uX yu:Nat) (needDir needOpp:Bool) (tws:List qj):(q7 full uV uT u9 uX yu needDir needOpp tws).length=tws.length:=by
 induction tws with
 | nil => rfl
 | cons _ _ ih => exact congrArg Nat.succ ih
lemma vX (full uV uT u9 uX yu:Nat) (needDir needOpp:Bool)
 (tws:List qj) :
 ∀ idx (hi:idx < tws.length),
  let tw:=tws[idx];let wr:=(q7 full uV uT u9 uX yu needDir needOpp tws)[idx]'(by rw [zT];exact hi)
  wr.w=tw.1∧wr.up=tw.2.1∧wr.dn=tw.2.2 ∧
  wr.pos=land tw.2.1 (xor tw.2.2 full) ∧
  wr.neg=land (xor tw.2.1 full) tw.2.2 ∧
  wr.undir=xor tw.2.1 tw.2.2 ∧
  wr.soleU=lor uV (land uT (xor tw.2.1 tw.2.2)) ∧
  (needOpp=true → wr.rem1U=lor (land uT (xor (xor tw.2.1 tw.2.2) full)) (land u9 (xor tw.2.1 tw.2.2))) ∧
  (needDir=true → wr.dSole=lor uX (land yu (land tw.2.1 (xor tw.2.2 full)))):=by
 induction tws with
 | nil => intro _ hi;simp at hi
 | cons tw tws ih =>
  intro idx hi
  cases idx with
  | zero =>
   refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun h => by simp [q7,h],fun h => by simp [q7,h]⟩
  | succ k => exact ih k (by simpa using hi)
lemma kI (l:List qj):(List.rec [] (fun tw _ uL => tw.1 :: uL) l:List Nat)=l.map fst:=by
 induction l with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih
lemma kT {l:List qa} {p:qa → Bool} (h1:qh p l=1) {w v:qa} (hw:w ∈ l) (hv:v ∈ l) (hpw:p w=true) (hpv:p v=true):w=v:=by
 obtain ⟨u,hu⟩:=List.length_eq_one_iff.mp h1;have hm1:w ∈ [u]:=hu▸_mFl.mpr ⟨hw,hpw⟩;have hm2:v ∈ [u]:=hu▸_mFl.mpr ⟨hv,hpv⟩;exact (List.mem_singleton.mp hm1).trans (List.mem_singleton.mp hm2).symm
lemma zc {ps ns:List Nat} {x bit:Nat} (hx:∀ k,ps.length*ns.length ≤ k → x.testBit k=false) (h:(xor x (2 ^ (ps.length*ns.length) - 1)).testBit bit=true):bit < ps.length*ns.length∧x.testBit bit=false:=by
 rw [tb_xor,_t2p] at h;by_cases hlt:bit < ps.length*ns.length
 · rw [_dTt hlt] at h
   refine ⟨hlt,?_⟩
   cases hb:x.testBit bit
   · rfl
   · rw [hb] at h;exact _bNc h
 · rw [_dFf hlt,hx bit (by omega)] at h;exact _bNc h
lemma zM {ps ns:List Nat} {ws:List qa} {bit:Nat} (hge:ps.length*ns.length ≤ bit):qh (fun w => (xor (qb ps ns w).1 (qb ps ns w).2).testBit bit) ws=0:=by
 have hle:2 ^ (ps.length*ns.length) ≤ 2 ^ bit:=_pLp (by decide) hge
 have gg:∀ w,(xor (qb ps ns w).1 (qb ps ns w).2).testBit bit=false:=fun w => by
  rw [tb_xor,_tLt (_lLe (zl ps ns w) hle),_tLt (_lLe (zr ps ns w) hle)];rfl
 unfold qh;rw [List.filter_eq_nil_iff.mpr fun w _ => by rw [gg w];exact Bool.false_ne_true];rfl
lemma vy {ps ns:List Nat} {ws:List qa} {bit:Nat} (hge:ps.length*ns.length ≤ bit):qh (fun w => (land (qb ps ns w).1 (xor (qb ps ns w).2 (2 ^ (ps.length*ns.length) - 1))).testBit bit) ws=0:=by
 have hle:2 ^ (ps.length*ns.length) ≤ 2 ^ bit:=_pLp (by decide) hge
 have gg:∀ w,(land (qb ps ns w).1 (xor (qb ps ns w).2 (2 ^ (ps.length*ns.length) - 1))).testBit bit=false:=fun w => by
  rw [tb_land,_tLt (_lLe (zl ps ns w) hle)];rfl
 unfold qh;rw [List.filter_eq_nil_iff.mpr fun w _ => by rw [gg w];exact Bool.false_ne_true];rfl
lemma jy {ws:List qa} {x:qa} (h:x ∉ ws):ws.erase x=ws:=by
 induction ws with
 | nil => rfl
 | cons a ws ih =>
  have hne:x≠a:=fun e => h (e▸_mCs)
  have htail:x ∉ ws:=fun hm => h (_mCo _ hm)
  rw [_eCn,beq_false_of_ne (Ne.symm hne)];exact congrArg (a :: ·) (ih htail)
lemma jX (w:qa) (ws:List qa):(ql w ws).length=ws.length+1:=by
 induction ws with
 | nil => rfl
 | cons a tl ih =>
  change (if w ≤ a then w :: a :: tl else a :: ql w tl).length=tl.length+2;split <;> simp [ih]
lemma jt {ws:List qa} {p:Nat → Bool} {f:qa → Bool}:∀ off,(∀ i < ws.length,p (off+i)=f (ws.getD i 0)) → (List.rec (motive:=fun _ => Nat → List qa) (fun _ => []) (fun w _ uJ idx => cond (p idx) (uJ (add idx 1)) (w :: uJ (add idx 1))) ws) off=ws.filter (fun w => !f w):=by
 induction ws with
 | nil => intro _ _;rfl
 | cons w ws ih =>
  intro off hp;have h0:p off=f w:=by simpa using hp 0 (_zLs _)
  change cond (p off) _ _=_;rw [h0,ih (off+1) (fun i hi => by rw [show off+1+i=off+(i+1) by omega];exact hp (i+1) (_sLs hi))]
  simp only [_fCt]
  cases f w <;> rfl
lemma jh {ws:List qa} (nd:ws.Nodup) (x:qa):ws.filter (fun w => !(w == x))=ws.erase x:=by
 induction ws with
 | nil => rfl
 | cons a tl ih =>
  have ⟨yH,nd'⟩:=_nCs.mp nd
  simp only [_fCt,_eCn]
  cases h:(a == x)
  · simp only [_bNf,ite_true,_bFt,ite_false];exact congrArg (a :: ·) (ih nd')
  · have qdx:a=x:=beq_iff_eq.mp h;subst qdx
    simp only [_bNt,_bFt,ite_false,ite_true];rw [ih nd',jy yH]
lemma jG {ws:List qa} {a b:Nat} {k0 k1:Bool} (nd:ws.Nodup) (ha:a < ws.length) (hb:b < ws.length):∀ off,(List.rec (motive:=fun _ => Nat → List qa) (fun _ => []) (fun w _ uJ idx => cond ((!k0&&beq idx (off+a))||(!k1&&beq idx (off+b))) (uJ (add idx 1)) (w :: uJ (add idx 1))) ws) off=qo ws k0 k1 (ws.getD a 0) (ws.getD b 0):=by
 intro off;let x:=ws.getD a 0;let y:=ws.getD b 0
 have hbe:∀ {i j:Nat},i < ws.length → j < ws.length → beq (off+i) (off+j)=(ws.getD i 0 == ws.getD j 0):=by
  intro i j hi hj;rw [beq_eq_b];by_cases h:i=j
  · subst h;simp
  · rw [beq_false_of_ne (by omega),beq_false_of_ne (zN nd hi hj h).symm]
 rw [jt (f:=fun w => (!k0&&(w == x))||(!k1&&(w == y))) off
  (fun i hi => by rw [hbe hi ha,hbe hi hb])]
 have hsp:(fun w => !((!k0&&(w == x))||(!k1&&(w == y)))) =
  (fun w => (!(!k1&&(w == y)))&&(!(!k0&&(w == x)))):=by
  funext w;cases k0 <;> cases k1 <;> cases (w == x) <;> cases (w == y) <;> rfl
 rw [hsp,← List.filter_filter,qL]
 have h1:ws.filter (fun w => !(!k0&&(w == x)))=qf k0 x ws:=by
  cases k0
  · simpa [qf] using jh nd x
  · simp [qf]
 rw [h1];have nd1:(qf k0 x ws).Nodup:=qQ nd k0 x
 cases k1
 · exact jh nd1 y
 · exact List.filter_true _
lemma uo {ps ns:List Nat} {tws:List qj} {rows:List qk}
 {a b:Nat} {k0 k1:Bool} {out:qa}
 (yL:rows.length=tws.length)
 (yc:∀ idx (hi:idx < tws.length),(rows[idx]'(by omega)).pos =
  land (qb ps ns tws[idx].1).1 (xor (qb ps ns tws[idx].1).2 (2 ^ (ps.length*ns.length) - 1)))
 (nd:(tws.map fst).Nodup) (ha:a < tws.length) (hb:b < tws.length) :
 let full:=2 ^ (ps.length*ns.length) - 1;let y9:=fun w => land (qb ps ns w).1 (xor (qb ps ns w).2 full)
 v7 a b k0 k1 (y9 out) rows =
  (out :: qo (tws.map fst) k0 k1 ((tws.map fst).getD a 0) ((tws.map fst).getD b 0)).map y9:=by
 intro full y9;unfold v7;rw [_lMc];congr 1
 have qcm:∀ (ts:List qj) (rs:List qk) (off:Nat) (hl:rs.length=ts.length),
  (∀ idx (hi:idx < ts.length),(rs[idx]'(by omega)).pos=y9 ts[idx].1) →
  (List.rec (motive:=fun _ => Nat → List Nat) (fun _ => [])
   (fun wr _ uJ idx =>
    cond ((!k0&&beq idx a)||(!k1&&beq idx b))
     (uJ (add idx 1)) (wr.pos :: uJ (add idx 1))) rs) off =
  ((List.rec (motive:=fun _ => Nat → List qa) (fun _ => [])
   (fun w _ uJ idx =>
    cond ((!k0&&beq idx a)||(!k1&&beq idx b))
     (uJ (add idx 1)) (w :: uJ (add idx 1))) (ts.map fst)) off).map y9:=by
  intro ts
  induction ts with
  | nil => intro rs off hl _;cases rs <;> [rfl;simp at hl]
  | cons tw ts ih =>
   intro rs off hl hp
   cases rs with
   | nil => simp at hl
   | cons wr rs =>
    have h0:wr.pos=y9 tw.1:=hp 0 (_zLs _)
    have htail:=ih rs (off+1) (by simpa using hl) (fun idx hi => hp (idx+1) (_sLs hi))
    rw [_lMc]
    change cond ((!k0&&beq off a)||(!k1&&beq off b)) _ _ =
     List.map y9 (cond ((!k0&&beq off a)||(!k1&&beq off b)) _ _)
    cases ((!k0&&beq off a)||(!k1&&beq off b))
    · simp only [_bCf,_lMc,h0,htail]
    · simp only [_bCt,htail]
 rw [qcm tws rows 0 yL yc];congr 1
 have hf:=jG (ws:=tws.map fst) (a:=a) (b:=b) (k0:=k0) (k1:=k1)
  nd (by simpa using ha) (by simpa using hb) 0
 simpa using hf
lemma jp {ps ns:List Nat} {tws:List qj} {rows:List qk} {uQ a b:Nat} {k0 k1:Bool} (yL:rows.length=tws.length) (hwr:∀ idx (hi:idx < tws.length),(rows[idx]'(by omega)).pos=land (qb ps ns tws[idx].1).1 (xor (qb ps ns tws[idx].1).2 (2 ^ (ps.length*ns.length) - 1))∧(rows[idx]'(by omega)).neg=land (xor (qb ps ns tws[idx].1).1 (2 ^ (ps.length*ns.length) - 1)) (qb ps ns tws[idx].1).2) (nd:(tws.map fst).Nodup) (ha:a < tws.length) (hb:b < tws.length) (h:vw uQ a b k0 k1 rows=true):∃ v ∈ qo (tws.map fst) k0 k1 ((tws.map fst).getD a 0) ((tws.map fst).getD b 0),beq (land uQ (land (qb ps ns v).1 (xor (qb ps ns v).2 (2 ^ (ps.length*ns.length) - 1)))) 0=false∧beq (land uQ (land (xor (qb ps ns v).1 (2 ^ (ps.length*ns.length) - 1)) (qb ps ns v).2)) 0=false:=by
 have qdy:∀ (rs:List qk) (off:Nat),
  (List.rec (motive:=fun _ => Nat → Bool) (fun _ => false)
   (fun wr _ uJ idx =>
    let yE:=(!k0&&beq idx a)||(!k1&&beq idx b)
    (!yE&&!(beq (land uQ wr.pos) 0)&&!(beq (land uQ wr.neg) 0)) ||
     uJ (add idx 1)) rs) off=true →
  ∃ (idx:Nat) (hi:idx < rs.length),
   ((!k0&&beq (off+idx) a)||(!k1&&beq (off+idx) b))=false ∧
   beq (land uQ rs[idx].pos) 0=false ∧
   beq (land uQ rs[idx].neg) 0=false:=by
  intro rs
  induction rs with
  | nil => intro off hf;simp at hf
  | cons wr rs ih =>
   intro off hf;change ((!((!k0&&beq off a)||(!k1&&beq off b)) && !(beq (land uQ wr.pos) 0)&&!(beq (land uQ wr.neg) 0))||_)=true at hf
   rcases _bOt.mp hf with h0 | htail
   · simp only [_bAt,_bNe] at h0
     exact ⟨0,_zLs _,by simpa using h0.1.1,h0.1.2,h0.2⟩
   · obtain ⟨idx,hi,hd,hp,hn⟩:=ih (off+1) htail
     have he:off+(idx+1)=(off+1)+idx:=by omega
     exact ⟨idx+1,_sLs hi,by rwa [he],hp,hn⟩
 obtain ⟨idx,hi,g6,yc,yC⟩:=qdy rows 0 h;simp only [Nat.zero_add] at g6;have hit:idx < tws.length:=by omega
 set ws:=tws.map fst;set v:=ws.getD idx 0;have g7:v=tws[idx].1:=by simp [v,ws,_gDe,_gEl hit]
 have fN:v ∈ ws:=g7▸_mMp.mpr ⟨tws[idx],_gEm hit,rfl⟩
 have qcn:k0=true∨idx≠a:=by
  cases k0
  · right;intro e;subst e;simp at g6
  · left;rfl
 have qco:k1=true∨idx≠b:=by
  cases k1
  · right;intro e;subst e;simp at g6
  · left;rfl
 have g8:v ∈ qo ws k0 k1 (ws.getD a 0) (ws.getD b 0):=by
  rw [qL]
  have h1:v ∈ qf k0 (ws.getD a 0) ws:=by
   rcases qcn with rfl | hne
   · exact fN
   · cases k0
     · exact (_mEr (zN nd (by simpa [ws] using ha) (by simpa [ws] using hit) hne.symm)).mpr fN
     · exact fN
  rcases qco with rfl | hne
  · exact h1
  · cases k1
    · exact (_mEr (zN nd (by simpa [ws] using hb) (by simpa [ws] using hit) hne.symm)).mpr h1
    · exact h1
 obtain ⟨hwp,hwn⟩:=hwr idx hit;rw [hwp,← g7] at yc;rw [hwn,← g7] at yC;exact ⟨v,g8,yc,yC⟩
lemma jV (uQ a b:Nat) (rows:List qk):vS uQ b rows=vw uQ a b true false rows:=by
 have g:∀ (rs:List qk) (off:Nat),
  (List.rec (motive:=fun _ => Nat → Bool) (fun _ => false)
   (fun wr _ uJ idx =>
    (!(beq idx b)&&!(beq (land uQ wr.pos) 0)&&!(beq (land uQ wr.neg) 0)) ||
     uJ (add idx 1)) rs) off =
  (List.rec (motive:=fun _ => Nat → Bool) (fun _ => false)
   (fun wr _ uJ idx =>
    let yE:=(!true&&beq idx a)||(!false&&beq idx b)
    (!yE&&!(beq (land uQ wr.pos) 0)&&!(beq (land uQ wr.neg) 0)) ||
     uJ (add idx 1)) rs) off:=by
  intro rs;induction rs with
  | nil => intro _;rfl
  | cons wr rs ih =>
   intro off;change ((!(beq off b)&&_&&_)||_)=((!( (!true&&_)||(!false&&beq off b))&&_&&_)||_);simp only [_bNt,_bFa,_bNf,_bTa,_bFo,ih]
 exact g rows 0
lemma j9 (uQ a b:Nat) (rows:List qk):vS uQ a rows=vw uQ a b false true rows:=by
 have g:∀ (rs:List qk) (off:Nat),
  (List.rec (motive:=fun _ => Nat → Bool) (fun _ => false)
   (fun wr _ uJ idx =>
    (!(beq idx a)&&!(beq (land uQ wr.pos) 0)&&!(beq (land uQ wr.neg) 0)) ||
     uJ (add idx 1)) rs) off =
  (List.rec (motive:=fun _ => Nat → Bool) (fun _ => false)
   (fun wr _ uJ idx =>
    let yE:=(!false&&beq idx a)||(!true&&beq idx b)
    (!yE&&!(beq (land uQ wr.pos) 0)&&!(beq (land uQ wr.neg) 0)) ||
     uJ (add idx 1)) rs) off:=by
  intro rs;induction rs with
  | nil => intro _;rfl
  | cons wr rs ih =>
   intro off;change ((!(beq off a)&&_&&_)||_)=((!( (!false&&beq off a)||(!true&&_))&&_&&_)||_);simp only [_bNt,_bFa,_bNf,_bTa,_bOf,ih]
 exact g rows 0
lemma vE {mask goal out:qa} {ps ns:List Nat} {tws:List qj}
 {rows:List qk} {a b needU rem1U:Nat} {k0 k1:Bool}
 (hpM:∀ i < ps.length,mask.testBit (ps.getD i 0)=true)
 (hnM:∀ j < ns.length,mask.testBit (ns.getD j 0)=true)
 (hpG:∀ i < ps.length,goal.testBit (ps.getD i 0)=true)
 (hnG:∀ j < ns.length,goal.testBit (ns.getD j 0)=false)
 (yL:rows.length=tws.length)
 (hwr:∀ idx (hi:idx < tws.length),
  (rows[idx]'(by omega)).pos=land (qb ps ns tws[idx].1).1 (xor (qb ps ns tws[idx].1).2 (2 ^ (ps.length*ns.length) - 1)) ∧
  (rows[idx]'(by omega)).neg=land (xor (qb ps ns tws[idx].1).1 (2 ^ (ps.length*ns.length) - 1)) (qb ps ns tws[idx].1).2)
 (nd:(tws.map fst).Nodup) (ha:a < tws.length) (hb:b < tws.length)
 (ge:∀ bit,needU.testBit bit=true → bit < ps.length*ns.length ∧
  qh (fun w => (xor (qb ps ns w).1 (qb ps ns w).2).testBit bit)
   (qo (tws.map fst) k0 k1 ((tws.map fst).getD a 0) ((tws.map fst).getD b 0))=0)
 (qcp:∀ bit,rem1U.testBit bit=true → bit < ps.length*ns.length ∧
  qh (fun w => (xor (qb ps ns w).1 (qb ps ns w).2).testBit bit)
   (qo (tws.map fst) k0 k1 ((tws.map fst).getD a 0) ((tws.map fst).getD b 0))=1)
 (signed:z5 mask goal (ql out (qo (tws.map fst) k0 k1 ((tws.map fst).getD a 0) ((tws.map fst).getD b 0))).toFinset) :
 let full:=2 ^ (ps.length*ns.length) - 1;let up:=(qb ps ns out).1;let dn:=(qb ps ns out).2;qY full rows a b k0 k1 up dn (xor up dn) needU rem1U=false:=by
 intro full up dn;apply _bEf.mpr;intro hc;simp only [qY,qd,_bAt,_bOt,_bNe] at hc;obtain ⟨_,hc⟩:=hc;set ws:=tws.map fst;set uS:=qo ws k0 k1 (ws.getD a 0) (ws.getD b 0);set ws':=ql out uS;set uP:=xor up dn;set uQ:=lor (land needU uP) (land rem1U (xor uP full))
 have gf:∀ v ∈ ws',∀ bit,uQ.testBit bit=true →
  bit < ps.length*ns.length ∧
  ∀ w ∈ ws',(xor (qb ps ns w).1 (qb ps ns w).2).testBit bit=true →
   (xor (qb ps ns v).1 (qb ps ns v).2).testBit bit=true → w=v:=by
  intro v hv bit yb;dsimp [uQ] at yb;rw [_to,_bOt,_ta,_bAt,_ta,_bAt] at yb
  rcases yb with ⟨hn,hou⟩ | ⟨hr,g9⟩
  · obtain ⟨hlt,h0⟩:=ge bit hn
    refine ⟨hlt,fun w hw hws hvs => ?_⟩
    have qbq:∀ x ∈ ws',(xor (qb ps ns x).1 (qb ps ns x).2).testBit bit=true → x=out:=by
     intro x hx hxs
     rcases q1.mp hx with rfl | hmk
     · rfl
     · exfalso
       let y2:qa → Bool:=fun z => (xor (qb ps ns z).1 (qb ps ns z).2).testBit bit
       have yc:0 < qh y2 uS:=_lPm ((_mFl (p:=y2)).mpr ⟨hmk,hxs⟩)
       exact Nat.ne_of_gt yc h0
    exact (qbq w hw hws).trans (qbq v hv hvs).symm
  · obtain ⟨hlt,h1⟩:=qcp bit hr
    rw [_tx,_t2p,_dTt hlt] at g9
    have g3:uP.testBit bit=false:=by
     cases h:uP.testBit bit
     · rfl
     · rw [h] at g9;exact _bNc g9
    refine ⟨hlt,fun w hw hws hvs => ?_⟩
    have qbr:∀ x ∈ ws',(xor (qb ps ns x).1 (qb ps ns x).2).testBit bit=true → x ∈ uS:=by
     intro x hx hxs
     rcases q1.mp hx with rfl | hmk
     · change uP.testBit bit=true at hxs;rw [g3] at hxs;exact _bNc hxs
     · exact hmk
    exact kT h1 (qbr w hw hws) (qbr v hv hvs) hws hvs
 rcases hc with ⟨yc,yC⟩ | hrow
 · have qaS:out ∈ ws':=q1.mpr (inl rfl)
   exact v5 hpM hnM hpG hnG signed qaS (gf out qaS) yc yC
 · obtain ⟨v,g8,yc,yC⟩:=jp yL hwr nd ha hb hrow
   have fN:v ∈ ws':=q1.mpr (inr g8)
   exact v5 hpM hnM hpG hnG signed fN (gf v fN) yc yC
structure qR where
 d:PackedRows
 mask:Nat
 goal:Nat
 is12x12:Bool
 chartRows:List Nat
 count:Nat
 rootFuel:Nat
 rem1:Nat
 stock:List Nat
 stockPow:Nat
 ws:List Nat
 history:List (Nat × Nat × Nat)
 historyRev:List (Nat × Nat × Nat)
 tList:List (Nat × Nat)
 rList:List (Nat × Nat)
 tMask:Nat
 rMask:Nat
 nodeCuts:List qT
 ip1:Nat
def qt (uM:qR) (full:Nat) (rows:List qk) (a b op uI:Nat) (keep0 keep1 fp:Bool) (wxw wyw out up dn:Nat):Bool :=
 qc (qI a b op uI) fun ctok =>
  (tbF uM.tMask ctok && match zn ctok uM.tList with
   | none => false
   | some j => blt j uM.count &&
    beq (sub (qw uM.d false j) j) uM.ip1 &&
    beq (qC uM.d.tokens uM.d.tokenBits j) ctok) ||
  (tbF uM.rMask ctok && match zn ctok uM.rList with
   | none => false
   | some dest => blt dest uM.count &&
    match zQ uM.mask uM.stock uM.stockPow uM.rootFuel uM.d dest with
    | none => false
    | some yZ =>
     beq yZ.1 uM.rem1 &&
      zO yZ.2 (z3 out (qo uM.ws keep0 keep1 wxw wyw))) ||
  (fp && cond uM.is12x12
    (qc (land up (xor dn full)) fun yn =>
     !(zU (v7 a b keep0 keep1 yn rows)))
    (ze ((out :: qo uM.ws keep0 keep1 wxw wyw).map fun w => ve (z6 w uM.chartRows)) fun rs =>
     !(zU rs))) ||
  match uM.nodeCuts with
  | [] => false
  | cps =>
   kW uM.rem1 a b keep0 keep1 out wxw wyw uM.history uM.historyRev cps
def vC (uM:qR) (full:Nat) (rows:List qk) (yd uX:Nat) (a b op:Nat) (wxw ft yw yQ:Nat) (wy:qk) (out up dn uP:Nat):Bool :=
 (cond (beq (land wy.soleU uP) wy.soleU) ((qX full rows b up dn uP wy.soleU wy.rem1U || qt uM full rows a b op 1 true false false wxw wy.w out up dn) && cond (beq (land yw uP) yw) ((qX full rows a up dn uP yw yQ || qt uM full rows a b op 2 false true false wxw wy.w out up dn) &&
     (let f6:=land yd (land ft wy.undir)
      !(beq (land f6 uP) f6) ||
      qt uM full rows a b op 0 false false false wxw wy.w out up dn))
    true)
  (cond (beq (land yw uP) yw) (qX full rows a up dn uP yw yQ || qt uM full rows a b op 2 false true false wxw wy.w out up dn) true)) &&
 (qc (land up (xor dn full)) fun yn =>
  !(beq (land uX yn) uX) ||
  qt uM full rows a b op 3 true true true wxw wy.w out up dn)
def kC (uM:qR) (mask full:Nat) (ws:List Nat) (rows:List qk) (yd uX:Nat) (a b:Nat) (wxw fk fl ft yw yQ:Nat) (wy:qk):Bool :=
 qc (land wxw wy.w) fun out =>
  beq out 0||beq out mask||qg out ws ||
   qc (land fk wy.up) fun up =>
   qc (land fl wy.dn) fun dn =>
   qc (xor up dn) fun uP =>
    vC uM full rows yd uX a b 0 wxw ft yw yQ wy out up dn uP
def ja (uM:qR) (mask full:Nat) (ws:List Nat) (rows:List qk) (yd uX:Nat) (a b:Nat) (wxw fk fl ft yw yQ:Nat) (wy:qk):Bool :=
 qc (lor wxw wy.w) fun out =>
  beq out 0||beq out mask||qg out ws ||
   qc (lor fk wy.up) fun up =>
   qc (lor fl wy.dn) fun dn =>
   qc (xor up dn) fun uP =>
    vC uM full rows yd uX a b 1 wxw ft yw yQ wy out up dn uP
def kh (uM:qR) (mask full:Nat) (ws:List Nat) (rows:List qk) (uX:Nat) (a:Nat) (wxw fk fl yw yQ:Nat):Bool :=
 qc (xor mask wxw) fun out =>
  beq out 0||beq out mask||qg out ws ||
   qc (xor full fk) fun up =>
   qc (xor full fl) fun dn =>
   qc (xor up dn) fun uP =>
    (!(beq (land yw uP) yw) || qX full rows a up dn uP yw yQ || qt uM full rows a a 2 0 false true false wxw wxw out up dn) &&
    (qc (land up (xor dn full)) fun yn =>
     !(beq (land uX yn) uX) ||
     qt uM full rows a a 2 1 true true true wxw wxw out up dn)
def us (uM:qR) (mask full:Nat) (ws:List Nat) (rows:List qk) (yd uX:Nat):Bool :=
 (List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
  (fun wx fH fI a =>
   let ⟨wxw,fk,fl,_,_,ft,yw,yQ,_⟩:=wx
   kh uM mask full ws rows uX a wxw fk fl yw yQ &&
   ((List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
    (fun wy _ yJ b =>
     kC uM mask full ws rows yd uX a b wxw fk fl ft yw yQ wy &&
     ja uM mask full ws rows yd uX a b wxw fk fl ft yw yQ wy &&
     yJ (add b 1)) fH) (add a 1)) &&
   fI (add a 1)) rows) 0
def vr (uM:qR) (mask full:Nat) (ws:List Nat) (rows:List qk) (uV uT u9 yI yd yP:Nat) (uW u0 yx yz yq:Bool) (a b op:Nat) (wx wy:qk):Bool :=
 qc (zd mask op wx.w wy.w) fun out =>
  beq out 0||beq out mask||qg out ws ||
   qc (zd full op wx.up wy.up) fun up =>
   qc (zd full op wx.dn wy.dn) fun dn =>
   cond uW
    (qc (land up (xor dn full)) fun yn =>
     let qbs:=lor (lor wx.dSole wy.dSole) (land yP (land wx.pos wy.pos))
     !(beq (land qbs yn) qbs) ||
      qt uM full rows a b op 0 false false true wx.w wy.w out up dn)
    (qc (xor up dn) fun uP =>
     let qbt:=cond u0
      (qc (land up (xor dn full)) fun yn =>
       !(beq (land wx.dSole yn) wx.dSole) ||
        qt uM full rows a b op 2 false true true wx.w wy.w out up dn)
      (qt uM full rows a b op 2 false true false wx.w wy.w out up dn)
     (cond (beq (land wy.soleU uP) wy.soleU) ((cond u0
       (qc (land up (xor dn full)) fun yn =>
        !(beq (land wy.dSole yn) wy.dSole) ||
         qt uM full rows a b op 1 true false true wx.w wy.w out up dn)
       (qt uM full rows a b op 1 true false false wx.w wy.w out up dn)) &&
       cond (beq (land wx.soleU uP) wx.soleU)
        (qbt &&
         (let f6:=land yd (land wx.undir wy.undir)
          !(beq (land f6 uP) f6) ||
           cond yz
            (let qdz:=lor (lor wx.soleU wy.soleU) f6
             let qdA:=lor wx.undir wy.undir
             let qdB:=land wx.undir wy.undir
             let qdC:=xor wx.undir wy.undir
             let qdD:=lor (land uT (xor qdA full))
              (lor (land u9 qdC) (land yI qdB))
             qY full rows a b false false up dn uP qdz qdD ||
              qt uM full rows a b op 0 false false false wx.w wy.w out up dn)
            (qt uM full rows a b op 0 false false false wx.w wy.w out up dn)))
        true)
      (cond (beq (land wx.soleU uP) wx.soleU) qbt true)) &&
     (!yx||!(beq (land uV uP) uV) || cond yq (qY full rows a b true true up dn uP uV uT || qt uM full rows a b op 3 true true false wx.w wy.w out up dn) (qt uM full rows a b op 3 true true false wx.w wy.w out up dn)))
def kK (uM:qR) (mask full:Nat) (ws:List Nat) (rows:List qk) (uV uT:Nat) (u0 yx yq:Bool) (a:Nat) (wx:qk):Bool :=
 qc (xor mask wx.w) fun out =>
  beq out 0||beq out mask||qg out ws ||
   qc (xor full wx.up) fun up =>
   qc (xor full wx.dn) fun dn =>
   qc (xor up dn) fun uP =>
    (cond u0
     (qc (land up (xor dn full)) fun yn =>
      !(beq (land wx.dSole yn) wx.dSole) ||
       qt uM full rows a a 2 0 false true true wx.w wx.w out up dn)
     (!(beq (land wx.soleU uP) wx.soleU) || qt uM full rows a a 2 0 false true false wx.w wx.w out up dn)) &&
    (!yx||!(beq (land uV uP) uV) || cond yq (qY full rows a a true true up dn uP uV uT || qt uM full rows a a 2 1 true true false wx.w wx.w out up dn) (qt uM full rows a a 2 1 true true false wx.w wx.w out up dn))
def jR (uM:qR) (mask full:Nat) (ws:List Nat) (rows:List qk) (uV uT u9 yI yd yP:Nat) (uW u0 yx yz yq:Bool):Bool :=
 (List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
  (fun wx fH fI a =>
   (uW||kK uM mask full ws rows uV uT u0 yx yq a wx) &&
   ((List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
    (fun wy _ yJ b =>
     vr uM mask full ws rows uV uT u9 yI yd yP uW u0 yx yz yq a b 0 wx wy &&
     vr uM mask full ws rows uV uT u9 yI yd yP uW u0 yx yz yq a b 1 wx wy &&
     yJ (add b 1)) fH) (add a 1)) &&
   fI (add a 1)) rows) 0
def zJ:Nat → List Bound → List Bound
 | _,[] => []
 | k,b :: bs =>
  cond (beq k 0) [] (
   qc (shiftRight k 1) fun k' =>
   cond (tbF k 0) (b :: zJ k' bs) (zJ k' bs))
lemma kv (k:Nat) (xs:List Bound) (b:Bound) (h:b ∈ zJ k xs):b ∈ xs:=by
 induction xs generalizing k with
 | nil => simp [zJ] at h
 | cons x xs ih =>
  unfold zJ at h
  cases h0:beq k 0
  · rw [h0,_bCf,qd] at h
    cases hb:tbF k 0
    · rw [hb,_bCf] at h;exact _mCo _ (ih _ h)
    · rw [hb,_bCt] at h
      rcases _mCn.mp h with rfl | ht
      · exact _mCs
      · exact _mCo _ (ih _ ht)
  · rw [h0,_bCt] at h;simp at h
structure CutGuide where
 bits:Nat
 codes:Nat
 width:Nat
 choices:Nat
def CutGuide.atNode (d:CutGuide) (xs:List Bound) (i:Nat):List Bound :=
 zJ (qC d.choices d.width (qC d.codes d.bits i)) xs
def zp (d:PackedRows) (mask goal fuel:Nat) (is12x12:Bool) (chartRows:List Nat) (stock:List Nat) (qav:List qj) (stockPow full:Nat) (guide:CutGuide) (cuts:List Bound) (i:Nat):Bool :=
 match k5 mask full qav stockPow fuel d i with
 | none => false
 | some (rem,tws,history) =>
  zH (List.rec [] (fun tw _ uL => tw.1 :: uL) tws) fun ws =>
  qc rem fun rem =>
  qc ws.length fun n =>
   vT mask ws&&ble n 16&&!qg goal ws &&
   (beq rem 0||blt (add rem 1) n ||
    let uW:=blt rem n
    let u0:=beq n rem
    let yx:=blt n rem
    let fq:=beq (add n 1) rem
    let yz:=u0
    let qdE:=fq
    let yq:=beq (add n 2) rem
    let needDir:=uW||u0||fq
    let needOpp:=yz||qdE||yq
    vz full needDir needOpp tws fun u1 u2 u3 u4 d1 d2 d3 =>
     qc (xor u1 full) fun uV =>
     qc (xor u2 full) fun qaw =>
     qc (xor u3 full) fun yd =>
     qc (land u1 qaw) fun uT =>
     qc (cond needOpp (land u2 yd) 0) fun u9 =>
     qc (cond needDir (xor d1 full) 0) fun uX =>
     qc (sub rem 1) fun rem1 =>
     qc (add i 1) fun ip1 =>
     vi d ip1 fun tList tMask =>
     vD d ip1 fun rList rMask =>
     let fW:=guide.atNode cuts i
     z7 ws fW fun nodeCuts =>
     zH (match nodeCuts with | [] => [] | _ => history.reverse) fun historyRev =>
     let uM:qR :=
      ⟨d,mask,goal,is12x12,chartRows,d.count,fuel,rem1,stock,stockPow,ws,history,historyRev,tList,rList,tMask,rMask,nodeCuts,ip1⟩
     cond fq
      (vN (q7 full uV uT u9 uX 0 false true tws) fun rows =>
       us uM mask full ws rows yd uX)
      (zq uW fun uW => zq u0 fun u0 => zq yx fun yx =>
       zq yz fun yz => zq yq fun yq =>
       qc (cond yz (land u3 (xor u4 full)) 0) fun yI =>
       qc (cond (uW||u0) (land d1 (xor d2 full)) 0) fun yu =>
       qc (cond uW (xor d3 full) 0) fun yP =>
       v2 (q7 full uV uT u9 uX yu (uW||u0) needOpp tws) fun rows =>
        jR uM mask full ws rows uV uT u9 yI yd yP uW u0 yx yz yq))
lemma jm {d:PackedRows} {mask goal rootFuel i rem a b op uI:Nat} {is12x12 keep0 keep1 fp:Bool} {chart:qG} {ps ns stock:List Nat} {tws:List qj} {rows:List qk} {history:List (Nat × Nat × Nat)} {fW:List Bound} {out:qa} {tList rList:List (Nat × Nat)} {tMask rMask:Nat} (hpG:∀ k < ps.length,goal.testBit (ps.getD k 0)=true) (hnG:∀ k < ns.length,goal.testBit (ns.getD k 0)=false) (yU:is12x12=true → 12 ≤ ps.length∧ns.length=12) (fg:zb goal chart) (yL:rows.length=tws.length) (yc:∀ idx (hi:idx < tws.length),(rows[idx]'(by omega)).pos=land (qb ps ns tws[idx].1).1 (xor (qb ps ns tws[idx].1).2 (2 ^ (ps.length*ns.length) - 1))) (fh:zC fW) (yV:∀ c ∈ fW,mask&&&c.1=c.1∧goal&&&c.1=c.2.2.2∧c.2.2.2≠0∧c.2.2.2≠c.1) (qcq:qO mask stock rootFuel d i=some (rem,tws.map fst,history)) (nd:(tws.map fst).Nodup) (ha:a < tws.length) (hb:b < tws.length) (yT:a=b → keep1=true) (yB:out ∉ tws.map fst) (hch:qN mask (qI a b op uI) (rem,tws.map fst,history)=some (rem - 1,ql out (qo (tws.map fst) keep0 keep1 ((tws.map fst).getD a 0) ((tws.map fst).getD b 0)),(out,(tws.map fst).getD a 0,(tws.map fst).getD b 0) :: history)) (qaa:fp=true → (ql out (qo (tws.map fst) keep0 keep1 ((tws.map fst).getD a 0) ((tws.map fst).getD b 0))).length=rem - 1+1) (fO:qP mask goal (rem - 1,ql out (qo (tws.map fst) keep0 keep1 ((tws.map fst).getD a 0) ((tws.map fst).getD b 0)),(out,(tws.map fst).getD a 0,(tws.map fst).getD b 0) :: history)) (gG:z7 (tws.map fst) fW (fun nodeCuts => let historyRev:=match nodeCuts with | [] => [] | _ => history.reverse;let uM:qR:=⟨d,mask,goal,is12x12,chart.val,d.count,rootFuel,rem - 1,stock,2 ^ stock.length,tws.map fst,history,historyRev,tList,rList,tMask,rMask,nodeCuts,i+1⟩;qt uM (2 ^ (ps.length*ns.length) - 1) rows a b op uI keep0 keep1 fp ((tws.map fst).getD a 0) ((tws.map fst).getD b 0) out (qb ps ns out).1 (qb ps ns out).2)=true):∃ j dest,j < d.count∧qO mask stock rootFuel d j=some dest∧dest.1=rem - 1∧dest.2.1=ql out (qo (tws.map fst) keep0 keep1 ((tws.map fst).getD a 0) ((tws.map fst).getD b 0)):=by
 set ws:=tws.map fst;set x:=ws.getD a 0;set y:=ws.getD b 0;set uS:=qo ws keep0 keep1 x y;set ws':=ql out uS;set full:=2 ^ (ps.length*ns.length) - 1;rw [v0] at gG;unfold qt at gG;rw [qd] at gG
 rcases _bOt.mp gG with qab | hcuts
 · rcases _bOt.mp qab with h12 | hrect
   · rcases _bOt.mp h12 with qac | href
     · have h2:=(_bAt.mp qac).2
       cases hf:zn (qI a b op uI) tList with
       | none => rw [hf] at h2;exact _bNc h2
       | some j =>
        rw [hf] at h2;simp only [_bAt,_nLt,_nEq] at h2;obtain ⟨⟨hj,qad⟩,gH⟩:=h2;exact ⟨j,_,hj,jS qcq qad gH hch,rfl,rfl⟩
     · have h2:=(_bAt.mp href).2
       cases hf:zn (qI a b op uI) rList with
       | none => rw [hf] at h2;exact _bNc h2
       | some dest =>
        rw [hf] at h2;obtain ⟨gh,htr⟩:=_bAt.mp h2;rw [_nLt] at gh
        cases ht:zQ mask stock (2 ^ stock.length) rootFuel d dest with
        | none => rw [ht] at htr;exact _bNc htr
        | some yZ =>
         rw [ht] at htr;obtain ⟨hfl,gi⟩:=_bAt.mp htr;rw [_nEq] at hfl;rw [ky,kV] at gi;obtain ⟨s,qae,hs1,hs2⟩:=ka ht;exact ⟨dest,s,gh,qae,hs1.trans hfl,hs2.trans gi⟩
   · exfalso
     obtain ⟨qcr,yS⟩:=_bAt.mp hrect;have qdO:=qaa qcr;obtain ⟨nd',k,t,cap,live⟩:=fO;change k ≤ rem - 1 at cap;have gj:=(zi live).2;rw [_cNd nd'] at gj;change ws'.length+t ≤ k+1 at gj;have ht0:t=0:=by omega
     have qcs:ws'.toFinset.card=k+1:=by
      have hce:ws'.toFinset.card=ws'.length:=_cNd nd'
      omega
     subst ht0;have hkw:=je live qcs
     have qct:(out :: uS).toFinset=ws'.toFinset:=by
      ext z;simp only [ws',_mTf,_mCn,q1]
     have gY:uS.Nodup:=by dsimp [uS];rw [qL];exact qQ (qQ nd _ _) _ _
     have qcu:out ∉ uS:=fun hm => by
      dsimp [uS] at hm;rw [qL] at hm;exact yB (zA _ _ _ _ (zA _ _ _ _ hm))
     have qaT:(out :: uS).Nodup:=_nCs.mpr ⟨qcu,gY⟩
     rw [← qct] at hkw
     cases fx:is12x12
     · rw [fx,_bCf,z4,_bNe,ks] at yS
       have hok:=kx fg qaT hkw
       have qcv:PackedRect.avOK1 ((out :: uS).map fun w => ve (z6 w chart.val))=true:=by
        simpa only [PackedRect.rectOK1,List.map_map,Function.comp_def,jU,zG] using hok
       rw [qcv] at yS;exact _bNc yS
     · rw [fx,_bCt,qd,_bNe] at yS
       obtain ⟨gE,fL⟩:=yU fx;have hok:=kf gE fL hpG hnG qaT hkw;have hcr:=uo (k0:=keep0) (k1:=keep1) (out:=out) yL yc nd ha hb;rw [hcr] at yS;rw [hok] at yS;exact _bNc yS
 · exfalso
   cases hnr:fW with
   | nil => rw [hnr] at hcuts;exact _bNc hcuts
   | cons c0 cs =>
    rw [hnr] at hcuts
    have qcw:∀ (bs:List Bound),
     kW (rem - 1) a b keep0 keep1 out x y history history.reverse
      (bs.map fun c => q3 c.1 c.2.1 ws (fun fc fm ns => ⟨c.1,c.2.1,c.2.2.1,fc,fm,ns⟩))=true →
     ∃ c ∈ bs,vc (rem - 1) a b keep0 keep1 out x y history history.reverse
      (q3 c.1 c.2.1 ws (fun fc fm ns => ⟨c.1,c.2.1,c.2.2.1,fc,fm,ns⟩))=true:=by
     intro bs;induction bs with
     | nil => intro hf;exact _bNc hf
     | cons c bs ih =>
      intro hf
      rcases _bOt.mp hf with h0 | ht
      · exact ⟨c,_mCs,h0⟩
      · obtain ⟨c',hm,hc'⟩:=ih ht;exact ⟨c',_mCo _ hm,hc'⟩
    obtain ⟨c,hcm,hcc⟩:=qcw (c0 :: cs) hcuts;rw [← hnr] at hcm;obtain ⟨yo,fP,hnz,hnf⟩:=yV c hcm
    have gg:=uC (historyRev:=history.reverse) (fh c hcm) yo fP hnz hnf nd (by simpa [ws] using ha)
     (by simpa [ws] using hb) yT yB fO
    rw [gg] at hcc;exact _bNc hcc
set_option maxHeartbeats 800000 in
lemma kJ {d:PackedRows} {mask goal rootFuel i:Nat} {is12x12:Bool} {chart:qG} {ps ns stock:List Nat} {guide:CutGuide} {cuts:List Bound} {st:qA} (hpM:∀ k < ps.length,mask.testBit (ps.getD k 0)=true) (hnM:∀ k < ns.length,mask.testBit (ns.getD k 0)=true) (hpG:∀ k < ps.length,goal.testBit (ps.getD k 0)=true) (hnG:∀ k < ns.length,goal.testBit (ns.getD k 0)=false) (yU:is12x12=true → 12 ≤ ps.length∧ns.length=12) (fg:zb goal chart) (fh:zC cuts) (yV:∀ c ∈ cuts,mask&&&c.1=c.1∧goal&&&c.1=c.2.2.2∧c.2.2.2≠0∧c.2.2.2≠c.1) (htr:qO mask stock rootFuel d i=some st) (fO:qP mask goal st) (yN:zp d mask goal rootFuel is12x12 chart.val stock (stock.map fun w => (w,qb ps ns w)) (2 ^ stock.length) (2 ^ (ps.length*ns.length) - 1) guide cuts i=true):∃ j dest,j < d.count∧qO mask stock rootFuel d j=some dest∧dest.1 < st.1∧qP mask goal dest:=by
 unfold zp at yN
 cases htt:k5 mask (2 ^ (ps.length*ns.length) - 1)
  (stock.map fun w => (w,qb ps ns w)) (2 ^ stock.length) rootFuel d i with
 | none => rw [htt] at yN;exact _bNc yN
 | some stT =>
  rcases stT with ⟨rem,tws,history⟩
  rw [htt] at yN;dsimp only at yN;obtain ⟨ga,uR⟩:=uG hpM hnM (rootFuel+1) i (rem,tws,history) htt;dsimp only at ga uR;have gd:st=(rem,tws.map fst,history):=Option.some.inj (htr.symm.trans ga);subst gd;rw [vl,kI,qd,qd] at yN;set ws:=tws.map fst;set full:=2 ^ (ps.length*ns.length) - 1;simp only [_bAt,_bNe] at yN;obtain ⟨⟨⟨hok,qcx⟩,qaU⟩,yO⟩:=yN;rw [ble_eq_b,_dT] at qcx;obtain ⟨nd,_⟩:=j4 hok;have qaV:goal ∉ ws:=fun hm => by rw [(qV goal ws).mpr hm] at qaU;exact _bNc qaU
  have qaf:rem≠0:=by
   intro h0;obtain ⟨_,k,_,cap,live⟩:=fO;change k ≤ rem at cap;have hk0:k=0:=by omega
   subst hk0;obtain ⟨_,heq,_⟩:=live;exact qaV (_mTf.mp (heq▸Finset.mem_singleton_self _))
  have hn_le:ws.length ≤ rem+1:=by
   obtain ⟨_,k,t,cap,live⟩:=fO;change k ≤ rem at cap;have hc:=(zi live).2;rw [_cNd nd] at hc;change ws.length+t ≤ k+1 at hc;omega
  have qcy:beq rem 0=false:=by rw [beq_eq_b];exact beq_false_of_ne qaf
  have qcz:blt (add rem 1) ws.length=false:=by
   rw [blt_eq_b,add_eq];exact _dFf (by omega)
  rw [qcy,qcz,_bFo,_bFo] at yO;obtain ⟨yv,qcA,yW⟩:=(jz (by omega:ws.length ≤ 64) fO).resolve_left qaV
  obtain ⟨a,b,op,uI,fQ,qaW,yD⟩:=qcA;have fR:b < ws.length:=by rcases qaW with ⟨rfl,_,_⟩ | ⟨_,hb,_,_⟩ <;> omega
  have ha:a < tws.length:=by simpa [ws] using fQ
  have hb:b < tws.length:=by simpa [ws] using fR
  have gQ:b < 16:=by omega
  have gk:(a=b∧op=2∧uI < 2)∨(a < b∧op < 2∧uI < 4):=by
   rcases qaW with h | ⟨h1,_,h3,h4⟩
   · exact inl h
   · exact inr ⟨h1,h3,h4⟩
  have qcB:qN mask (qI a b op uI) (rem,ws,history)=some yv:=by
   rw [ul gQ gk];exact yD
  have qcC:∃ (k0 k1:Bool) (out:qa),
   (a=b → k1=true) ∧
   out=zd mask op (ws.getD a 0) (ws.getD b 0) ∧
   out≠0∧out≠mask∧out ∉ ws ∧
   (op=2 → k0=uI.testBit 0∧k1=true) ∧
   (op < 2 → k0=uI.testBit 0∧k1=uI.testBit 1) ∧
   yv=(rem - 1,ql out (qo ws k0 k1 (ws.getD a 0) (ws.getD b 0)),
    (out,ws.getD a 0,ws.getD b 0) :: history):=by
   rcases gk with ⟨rfl,rfl,hk⟩ | ⟨hab,hop,hk⟩
   · obtain ⟨f1,f2,f3,f4⟩:=zP (a:=a) (by omega:a < 64) (by decide:2 < 3) (by omega:uI < 4)
     simp only [q4,f1,f2,f3,f4,beq_self_eq_true,ite_true,bne_self_eq_false,_bFo,Bool.true_or] at yD
     have qag:(rem == 0||decide (ws.length ≤ a)||decide (2 ≤ uI))=false:=by
      simp [beq_false_of_ne qaf,Nat.not_le_of_gt fQ,Nat.not_le_of_gt hk]
     simp only [qag,_bFt,ite_false] at yD;set x:=ws.getD a 0;set out:=mask^^^x
     change (if (out == 0||out == mask||ws.contains out)=true then none
      else some (rem - 1,ql out (if uI.testBit 0=true then ws else ws.erase x),(out,x,x) :: history))=some yv at yD
     by_cases hst:(out == 0||out == mask||ws.contains out)=true
     · simp only [hst,ite_true] at yD;exact False.elim (Option.some_ne_none _ yD.symm)
     · have qah:(out == 0||out == mask||ws.contains out)=false:=_bEf.mpr hst
       simp only [qah,_bFt,ite_false,_oSi] at yD;simp only [_bOt,beq_iff_eq,List.contains_iff_mem,not_or] at hst
       refine ⟨uI.testBit 0,true,out,fun _ => rfl,rfl,hst.1.1,hst.1.2,hst.2,
        fun _ => ⟨rfl,rfl⟩,fun h => by omega,?_⟩
       rw [← yD,qL];cases uI.testBit 0 <;> rfl
   · obtain ⟨f1,f2,f3,f4⟩:=zP (a:=a) (by omega:b < 64) (by omega:op < 3) hk
     have gS:(op == 2)=false:=by cases op <;> simp_all
     simp only [q4,f1,f2,f3,f4,gS,_bFt,ite_false,_bFo] at yD
     have qag:(rem == 0||decide (ws.length ≤ b)||decide (b ≤ a))=false:=by
      simp [beq_false_of_ne qaf,Nat.not_le_of_gt fR,Nat.not_le_of_gt hab]
     simp only [qag,_bFt,ite_false] at yD;set x:=ws.getD a 0;set y:=ws.getD b 0;set out:=zd mask op x y
     have qcD:(if (op == 0)=true then x&&&y else if (op == 1)=true then x|||y else mask^^^x)=out:=by
      rcases (show op=0∨op=1 by omega) with rfl | rfl <;> rfl
     rw [qcD] at yD;by_cases hst:(out == 0||out == mask||ws.contains out)=true
     · simp only [hst,ite_true] at yD;exact False.elim (Option.some_ne_none _ yD.symm)
     · have qah:(out == 0||out == mask||ws.contains out)=false:=_bEf.mpr hst
       simp only [qah,_bFt,ite_false,_oSi] at yD;simp only [_bOt,beq_iff_eq,List.contains_iff_mem,not_or] at hst
       refine ⟨uI.testBit 0,uI.testBit 1,out,fun e => by omega,rfl,hst.1.1,hst.1.2,hst.2,
        fun h => by omega,fun _ => ⟨rfl,rfl⟩,?_⟩
       rw [← yD,qL];cases uI.testBit 0 <;> cases uI.testBit 1 <;> rfl
  obtain ⟨k0,k1,out,yT,fS,qcE,qcF,yB,qai,qaX,fy⟩:=qcC;set x:=ws.getD a 0;set y:=ws.getD b 0;set uS:=qo ws k0 k1 x y;set ws':=ql out uS
  have gl:(beq out 0||beq out mask||qg out ws)=false:=by
   have h1:beq out 0=false:=by rw [beq_eq_b];exact beq_false_of_ne qcE
   have h2:beq out mask=false:=by rw [beq_eq_b];exact beq_false_of_ne qcF
   have h3:qg out ws=false:=_bEf.mpr fun hm => yB ((qV _ _).mp hm)
   rw [h1,h2,h3];rfl
  have yr:ws'.length=ws.length+1 - (if k0 then 0 else 1) - (if k1 then 0 else 1):=by
   have fK:ws'.length=uS.length+1:=jX out uS
   have gX:x ∈ ws:=by simp [x,_gDe,_gEl fQ]
   have gb:y ∈ ws:=by simp [y,_gDe,_gEl fR]
   have h1:(qf k0 x ws).length=ws.length - (if k0 then 0 else 1):=by
    cases k0
    · exact List.length_erase_of_mem gX
    · rfl
   have h2:uS.length=(qf k0 x ws).length - (if k1 then 0 else 1):=by
    change (qo ws k0 k1 x y).length=_;rw [qL]
    cases k1
    · have hab:a≠b:=fun e => _bNc (yT e)
      have hxy:y≠x:=zN nd fQ fR hab
      have hy':y ∈ qf k0 x ws:=by
       cases k0
       · exact (_mEr hxy).mpr gb
       · exact gb
      exact List.length_erase_of_mem hy'
    · rfl
   have:ws.length ≥ (if k0 then 0 else 1)+(if k1 then 0 else 1):=by
    cases k0 <;> cases k1 <;> simp
    · have hab:a≠b:=fun e => _bNc (yT e);omega
    · omega
    · omega
   omega
  have qdP:ws'.length ≤ rem:=by
   rw [fy] at yW;obtain ⟨nd',k,t,cap,live⟩:=yW;change k ≤ rem - 1 at cap;have hc:=(zi live).2;rw [_cNd nd'] at hc;change ws'.length+t ≤ k+1 at hc;omega
  have qaY:∃ k t,LiveWord mask goal k t ws'.toFinset:=by
   rw [fy] at yW;obtain ⟨_,k,t,_,live⟩:=yW;exact ⟨k,t,live⟩
  have gI:ws'.length=rem → ∃ k,LiveWord mask goal k 0 ws'.toFinset:=by
   intro qaZ;rw [fy] at yW;obtain ⟨nd',k,t,cap,live⟩:=yW;change k ≤ rem - 1 at cap;have hc:=(zi live).2;rw [_cNd nd'] at hc;change ws'.length+t ≤ k+1 at hc;have ht0:t=0:=by omega
   subst ht0;exact ⟨k,live⟩
  have gJ:ws'.length=rem - 1 → z5 mask goal ws'.toFinset:=by
   intro qaZ;rw [fy] at yW;obtain ⟨nd',k,t,cap,live⟩:=yW;change k ≤ rem - 1 at cap;have hc:=(zi live).2;rw [_cNd nd'] at hc;change ws'.length+t ≤ k+1 at hc
   cases t with
   | zero => exact ⟨fun _ => true,fun _ _ _ _ gp gn => z8 live gp gn⟩
   | succ t =>
    apply kX live;rw [_cNd nd'];change ws'.length+(t+1)=k+1;omega
  set uW:=blt rem ws.length;set u0:=beq ws.length rem;set yx:=blt ws.length rem;set fq:=beq (add ws.length 1) rem;let yz:=u0;set yq:=beq (add ws.length 2) rem;set needDir:=uW||u0||fq;set needOpp:=yz||fq||yq
  obtain ⟨u1,u2,u3,u4,d1,d2,d3,qaj,ye⟩ :=
   kP (needDir:=needDir) (needOpp:=needOpp) uR _
  rw [qaj] at yO;simp only [qd] at yO;set uV:=xor u1 full;set qaw:=xor u2 full;set yd:=xor u3 full;set uT:=land u1 qaw;set u9:=cond needOpp (land u2 yd) 0;set uX:=cond needDir (xor d1 full) 0;set yF:=fun bit => qh (fun w => (xor (qb ps ns w).1 (qb ps ns w).2).testBit bit) ws
  set y1:=fun bit => qh (fun w => (land (qb ps ns w).1 (xor (qb ps ns w).2 full)).testBit bit) ws
  set u6:=fun bit (w:qa) => (xor (qb ps ns w).1 (qb ps ns w).2).testBit bit
  set y3:=fun bit (w:qa) => (land (qb ps ns w).1 (xor (qb ps ns w).2 full)).testBit bit
  have qcG:∀ bit,ps.length*ns.length ≤ bit → u1.testBit bit=false:=fun bit hge => by
   rw [(ye bit).1,_dF];dsimp only [yF];rw [zM hge];decide
  have qak:∀ bit,ps.length*ns.length ≤ bit → u2.testBit bit=false:=fun bit hge => by
   rw [(ye bit).2.1,_dF];dsimp only [yF];rw [zM hge];decide
  have qa0:∀ bit,ps.length*ns.length ≤ bit → u3.testBit bit=false:=fun bit hge => by
   rw [(ye bit).2.2.1,_dF];dsimp only [yF];rw [zM hge];decide
  have qcH:needOpp=true → ∀ bit,ps.length*ns.length ≤ bit → u4.testBit bit=false:=fun ho bit hge => by
   rw [(ye bit).2.2.2.1 ho,_dF];dsimp only [yF];rw [zM hge];decide
  have qcI:needDir=true → ∀ bit,ps.length*ns.length ≤ bit → d1.testBit bit=false:=fun hd bit hge => by
   rw [((ye bit).2.2.2.2 hd).1,_dF];dsimp only [y1];rw [vy hge];decide
  have qcJ:needDir=true → ∀ bit,ps.length*ns.length ≤ bit → d2.testBit bit=false:=fun hd bit hge => by
   rw [((ye bit).2.2.2.2 hd).2.1,_dF];dsimp only [y1];rw [vy hge];decide
  have qcK:needDir=true → ∀ bit,ps.length*ns.length ≤ bit → d3.testBit bit=false:=fun hd bit hge => by
   rw [((ye bit).2.2.2.2 hd).2.2,_dF];dsimp only [y1];rw [vy hge];decide
  have gK:∀ bit,uV.testBit bit=true → bit < ps.length*ns.length∧yF bit=0:=fun bit hb => by
   obtain ⟨hlt,hf⟩:=zc qcG hb;rw [(ye bit).1,_dF] at hf;exact ⟨hlt,by omega⟩
  have fT:∀ bit,uT.testBit bit=true → bit < ps.length*ns.length∧yF bit=1:=fun bit hb => by
   rw [tb_land,_bAt] at hb;obtain ⟨hlt,hf⟩:=zc qak hb.2;rw [(ye bit).1,_dT] at hb;rw [(ye bit).2.1,_dF] at hf;exact ⟨hlt,by omega⟩
  have qal:needOpp=true → ∀ bit,u9.testBit bit=true → bit < ps.length*ns.length∧yF bit=2:=fun ho bit hb => by
   rw [show u9=land u2 yd by dsimp only [u9];rw [ho];rfl,tb_land,_bAt] at hb
   obtain ⟨hlt,hf⟩:=zc qa0 hb.2;rw [(ye bit).2.1,_dT] at hb;rw [(ye bit).2.2.1,_dF] at hf;exact ⟨hlt,by omega⟩
  have qcL:∀ bit,yd.testBit bit=true → bit < ps.length*ns.length∧yF bit ≤ 2:=fun bit hb => by
   obtain ⟨hlt,hf⟩:=zc qa0 hb;rw [(ye bit).2.2.1,_dF] at hf;exact ⟨hlt,by omega⟩
  have qam:needDir=true → ∀ bit,uX.testBit bit=true → bit < ps.length*ns.length∧y1 bit=0:=fun hd bit hb => by
   dsimp [uX] at hb;rw [hd,_bCt] at hb;obtain ⟨hlt,hf⟩:=zc (qcI hd) hb;rw [((ye bit).2.2.2.2 hd).1,_dF] at hf;exact ⟨hlt,by omega⟩
  have fi:∀ bit,qh (u6 bit) uS+(if !k0&&u6 bit x then 1 else 0) +
   (if !k1&&u6 bit y then 1 else 0)=yF bit:=fun bit =>
   kg (p:=u6 bit) nd fQ fR yT
  have gL:∀ bit,qh (y3 bit) uS+(if !k0&&y3 bit x then 1 else 0) +
   (if !k1&&y3 bit y then 1 else 0)=y1 bit:=fun bit =>
   kg (p:=y3 bit) nd fQ fR yT
  have qan:k0=false → ∀ bit,
   (lor uV (land uT (xor (qb ps ns x).1 (qb ps ns x).2))).testBit bit=true →
    bit < ps.length*ns.length∧qh (u6 bit) uS=0:=by
   intro hk0 bit yb;have hc:=fi bit;rw [tb_lor,_bOt,tb_land,_bAt] at yb
   rcases yb with hm | ⟨h1,gm⟩
   · obtain ⟨hlt,h0⟩:=gK bit hm;exact ⟨hlt,by omega⟩
   · obtain ⟨hlt,h1c⟩:=fT bit h1
     have hs:(!k0&&u6 bit x)=true:=by rw [hk0];exact gm
     simp [hs] at hc;exact ⟨hlt,by omega⟩
  have qao:k1=false → ∀ bit,
   (lor uV (land uT (xor (qb ps ns y).1 (qb ps ns y).2))).testBit bit=true →
    bit < ps.length*ns.length∧qh (u6 bit) uS=0:=by
   intro hk1 bit yb;have hc:=fi bit;rw [tb_lor,_bOt,tb_land,_bAt] at yb
   rcases yb with hm | ⟨h1,gm⟩
   · obtain ⟨hlt,h0⟩:=gK bit hm;exact ⟨hlt,by omega⟩
   · obtain ⟨hlt,h1c⟩:=fT bit h1
     have hs:(!k1&&u6 bit y)=true:=by rw [hk1];exact gm
     simp [hs] at hc;exact ⟨hlt,by omega⟩
  have qcM:needOpp=true → k0=false → k1=true → ∀ bit,
   (lor (land uT (xor (xor (qb ps ns x).1 (qb ps ns x).2) full)) (land u9 (xor (qb ps ns x).1 (qb ps ns x).2))).testBit bit=true →
    bit < ps.length*ns.length∧qh (u6 bit) uS=1:=by
   intro ho hk0 hk1 bit yb;have hc:=fi bit;simp only [hk0,hk1,_bNf,_bNt,_bTa,_bFa] at hc;rw [tb_lor,_bOt] at yb
   rcases yb with hL | hR
   · rw [tb_land,_bAt] at hL
     obtain ⟨h1,hnx⟩:=hL;obtain ⟨hlt,h1c⟩:=fT bit h1;rw [tb_xor,_t2p,_dTt hlt] at hnx
     have hxf:u6 bit x=false:=by
      cases h:u6 bit x
      · rfl
      · change (u6 bit x ^^ true)=true at hnx;rw [h] at hnx;exact _bNc hnx
     simp [hxf] at hc;exact ⟨hlt,by omega⟩
   · rw [tb_land,_bAt] at hR
     obtain ⟨h2,hx⟩:=hR;obtain ⟨hlt,h2c⟩:=qal ho bit h2;change u6 bit x=true at hx;simp [hx] at hc;exact ⟨hlt,by omega⟩
  have qcN:needOpp=true → k0=true → k1=false → ∀ bit,
   (lor (land uT (xor (xor (qb ps ns y).1 (qb ps ns y).2) full)) (land u9 (xor (qb ps ns y).1 (qb ps ns y).2))).testBit bit=true →
    bit < ps.length*ns.length∧qh (u6 bit) uS=1:=by
   intro ho hk0 hk1 bit yb;have hc:=fi bit;simp only [hk0,hk1,_bNf,_bNt,_bTa,_bFa] at hc;rw [tb_lor,_bOt] at yb
   rcases yb with hL | hR
   · rw [tb_land,_bAt] at hL
     obtain ⟨h1,hny⟩:=hL;obtain ⟨hlt,h1c⟩:=fT bit h1;rw [tb_xor,_t2p,_dTt hlt] at hny
     have hyf:u6 bit y=false:=by
      cases h:u6 bit y
      · rfl
      · change (u6 bit y ^^ true)=true at hny;rw [h] at hny;exact _bNc hny
     simp [hyf] at hc;exact ⟨hlt,by omega⟩
   · rw [tb_land,_bAt] at hR
     obtain ⟨h2,hy⟩:=hR;obtain ⟨hlt,h2c⟩:=qal ho bit h2;change u6 bit y=true at hy;simp [hy] at hc;exact ⟨hlt,by omega⟩
  have qa1:k0=false → k1=false → ∀ bit,
   (land yd (land (xor (qb ps ns x).1 (qb ps ns x).2) (xor (qb ps ns y).1 (qb ps ns y).2))).testBit bit=true →
    bit < ps.length*ns.length∧qh (u6 bit) uS=0:=by
   intro hk0 hk1 bit yb;have hc:=fi bit;rw [tb_land,_bAt,tb_land,_bAt] at yb;obtain ⟨hlt,qcO⟩:=qcL bit yb.1;have hsx:(!k0&&u6 bit x)=true:=by rw [hk0];exact yb.2.1
   have hsy:(!k1&&u6 bit y)=true:=by rw [hk1];exact yb.2.2
   simp [hsx,hsy] at hc;exact ⟨hlt,by omega⟩
  have y6:(zd full op (qb ps ns x).1 (qb ps ns y).1,
   zd full op (qb ps ns x).2 (qb ps ns y).2)=qb ps ns out:=by
   rw [fS]
   rcases gk with ⟨_,rfl,_⟩ | ⟨_,hop,_⟩
   · exact (ku hpM hnM x).symm
   · rcases (show op=0∨op=1 by omega) with rfl | rfl
     · exact (ji ps ns x y).symm
     · exact (kq ps ns x y).symm
  have yX:tws[a].1=x∧tws[a].2=qb ps ns x:=by
   have qa2:tws[a].1=x:=by simp [x,ws,_gDe,_gEl ha]
   exact ⟨qa2,qa2▸uR tws[a] (_gEm ha)⟩
  have yY:tws[b].1=y∧tws[b].2=qb ps ns y:=by
   have qa3:tws[b].1=y:=by simp [y,ws,_gDe,_gEl hb]
   exact ⟨qa3,qa3▸uR tws[b] (_gEm hb)⟩
  have qcP:zC (guide.atNode cuts i):=fun c hc => fh c (kv _ _ _ hc)
  have qcQ:∀ c ∈ guide.atNode cuts i,mask&&&c.1=c.1∧goal&&&c.1=c.2.2.2∧c.2.2.2≠0∧c.2.2.2≠c.1 :=
   fun c hc => yV c (kv _ _ _ hc)
  obtain ⟨tList,tMask,qcR⟩:=kb d (add i 1) _;rw [qcR] at yO;obtain ⟨rList,rMask,qcS⟩:=km d (add i 1) _;rw [qcS] at yO;rw [v0,vl] at yO;let nodeCuts:List qT:=(guide.atNode cuts i).map fun c => q3 c.1 c.2.1 ws (fun fc fm ns => ⟨c.1,c.2.1,c.2.2.1,fc,fm,ns⟩)
  let historyRev:=match nodeCuts with | [] => [] | _ => history.reverse
  let uM:qR :=
   ⟨d,mask,goal,is12x12,chart.val,d.count,rootFuel,sub rem 1,stock,2 ^ stock.length,ws,history,historyRev,tList,rList,tMask,rMask,nodeCuts,add i 1⟩
  let yk:=(qb ps ns out).1;let yl:=(qb ps ns out).2;let uP:=xor yk yl;let yn:=land yk (xor yl full)
  have yA:∀ (fp:Bool) (rows:List qk) (yL:rows.length=tws.length),
   (∀ idx (hi:idx < tws.length),(rows[idx]'(by omega)).pos =
    land (qb ps ns tws[idx].1).1 (xor (qb ps ns tws[idx].1).2 full)) →
   (fp=true → ws'.length=rem - 1+1) →
   qt uM full rows a b op uI k0 k1 fp x y out yk yl=true →
   ∃ j dest,j < d.count∧qO mask stock rootFuel d j=some dest ∧
    dest.1 < rem∧qP mask goal dest:=by
   intro fp rows yL yc qaa hs
   obtain ⟨j,dest,hj,qap,hd1,hd2⟩ :=
    jm hpG hnG yU fg yL yc qcP qcQ
     ga nd ha hb yT yB (fy▸qcB) qaa (fy▸yW) (by rw [v0];exact hs)
   refine ⟨j,dest,hj,qap,by omega,?_⟩
   rw [fy] at yW;obtain ⟨nd',k,t,cap,live⟩:=yW;exact ⟨hd2.symm▸nd',k,t,by omega,hd2.symm▸live⟩
  have qbu:∀ (yu:Nat) (nD nO:Bool),
   let rows:=q7 full uV uT u9 uX yu nD nO tws;rows.length=tws.length ∧
   (∀ idx (hi:idx < tws.length),
    (rows[idx]'(by rw [zT];exact hi)).pos=land (qb ps ns tws[idx].1).1 (xor (qb ps ns tws[idx].1).2 full) ∧
    (rows[idx]'(by rw [zT];exact hi)).neg=land (xor (qb ps ns tws[idx].1).1 full) (qb ps ns tws[idx].1).2) ∧
   let ra:=rows[a]'(by rw [zT];exact ha)
   let rb:=rows[b]'(by rw [zT];exact hb)
   (ra.w=x∧ra.up=(qb ps ns x).1∧ra.dn=(qb ps ns x).2) ∧
   (rb.w=y∧rb.up=(qb ps ns y).1∧rb.dn=(qb ps ns y).2) ∧
   (k0=false → beq (land ra.soleU uP) ra.soleU=true) ∧
   (k1=false → beq (land rb.soleU uP) rb.soleU=true) ∧
   (k0=false → k1=false → beq (land (land yd (land ra.undir rb.undir)) uP)
    (land yd (land ra.undir rb.undir))=true):=by
   intro yu nD nO;have hsp:=vX full uV uT u9 uX yu nD nO tws;have hwa:=hsp a ha;have hwb:=hsp b hb;obtain ⟨k,t,live⟩:=qaY
   refine ⟨zT ..,fun idx hi => ⟨by rw [(hsp idx hi).2.2.2.1,uR tws[idx] (_gEm hi)],
    by rw [(hsp idx hi).2.2.2.2.1,uR tws[idx] (_gEm hi)]⟩,
    ⟨hwa.1.trans yX.1,hwa.2.1.trans (congrArg fst yX.2),hwa.2.2.1.trans (congrArg snd yX.2)⟩,
    ⟨hwb.1.trans yY.1,hwb.2.1.trans (congrArg fst yY.2),hwb.2.2.1.trans (congrArg snd yY.2)⟩,
    fun hk0 => by rw [hwa.2.2.2.2.2.2.1,yX.2];exact vA hpM hnM hpG hnG (qan hk0) live,
    fun hk1 => by rw [hwb.2.2.2.2.2.2.1,yY.2];exact vA hpM hnM hpG hnG (qao hk1) live,
    fun hk0 hk1 => by rw [hwa.2.2.2.2.2.1,hwb.2.2.2.2.2.1,yX.2,yY.2];exact vA hpM hnM hpG hnG (qa1 hk0 hk1) live⟩
  cases fz:fq
  · rw [fz,_bCf,zB,zB,zB,zB,zB,j3] at yO
    set yI:=cond yz (land u3 (xor u4 full)) 0;set yu:=cond (uW||u0) (land d1 (xor d2 full)) 0;set yP:=cond uW (xor d3 full) 0;set rows:=q7 full uV uT u9 uX yu (uW||u0) needOpp tws;obtain ⟨yi,fA,hxr,hyr,hpa,hpb,hpe⟩:=qbu yu (uW||u0) needOpp;change rows.length=tws.length at yi;have gq:=vX full uV uT u9 uX yu (uW||u0) needOpp tws;have fB:=gq a ha;have fC:=gq b hb
    have yt:∀ idx (hi:idx < tws.length),(rows[idx]'(by omega)).pos =
     land (qb ps ns tws[idx].1).1 (xor (qb ps ns tws[idx].1).2 full):=fun idx hi => (fA idx hi).1
    have qa4:uW=true↔ws.length=rem+1:=by dsimp [uW];rw [blt_eq_b,_dT];omega
    have fU:u0=true↔ws.length=rem:=by dsimp [u0];rw [beq_eq_b,beq_iff_eq]
    have qa5:yx=true↔ws.length < rem:=by dsimp [yx];rw [blt_eq_b,_dT]
    have qcT:yq=true↔ws.length+2=rem:=by dsimp [yq];rw [beq_eq_b,beq_iff_eq]
    have qcU:yz=true → ∀ bit,yI.testBit bit=true → bit < ps.length*ns.length∧yF bit=3:=by
     intro ho bit hbt;have hno:needOpp=true:=by simp [needOpp,ho]
     rw [show yI=land u3 (xor u4 full) by dsimp only [yI];rw [ho];rfl,tb_land,_bAt] at hbt
     obtain ⟨hlt,hf⟩:=zc (qcH hno) hbt.2;rw [(ye bit).2.2.1,_dT] at hbt;rw [(ye bit).2.2.2.1 hno,_dF] at hf;exact ⟨hlt,by omega⟩
    have qa6:(uW||u0)=true → ∀ bit,yu.testBit bit=true → bit < ps.length*ns.length∧y1 bit=1:=by
     intro htd bit hbt;have hnd:needDir=true:=by simp [needDir,htd]
     rw [show yu=land d1 (xor d2 full) by dsimp only [yu];rw [htd];rfl,tb_land,_bAt] at hbt
     obtain ⟨hlt,hf⟩:=zc (qcJ hnd) hbt.2;rw [((ye bit).2.2.2.2 hnd).1,_dT] at hbt;rw [((ye bit).2.2.2.2 hnd).2.1,_dF] at hf;exact ⟨hlt,by omega⟩
    have qcV:uW=true → ∀ bit,yP.testBit bit=true → bit < ps.length*ns.length∧y1 bit ≤ 2:=by
     intro ht bit hbt;have hnd:needDir=true:=by simp [needDir,ht]
     dsimp [yP] at hbt;rw [ht,_bCt] at hbt;obtain ⟨hlt,hf⟩:=zc (qcK hnd) hbt;rw [((ye bit).2.2.2.2 hnd).2.2,_dF] at hf;exact ⟨hlt,by omega⟩
    have qa7:(uW||u0)=true → k0=false → ∀ bit,
     (rows[a]'(by omega)).dSole.testBit bit=true → bit < ps.length*ns.length∧qh (y3 bit) uS=0:=by
     intro htd hk0 bit hbt;have hnd:needDir=true:=by simp [needDir,htd]
     rw [fB.2.2.2.2.2.2.2.2 htd,yX.2] at hbt;have hc:=gL bit;rw [tb_lor,_bOt,tb_land,_bAt] at hbt
     rcases hbt with hm | ⟨h1,hs⟩
     · obtain ⟨hlt,h0⟩:=qam hnd bit hm;exact ⟨hlt,by omega⟩
     · obtain ⟨hlt,h1c⟩:=qa6 htd bit h1
       have hpx:(!k0&&y3 bit x)=true:=by rw [hk0];exact hs
       simp [hpx] at hc;exact ⟨hlt,by omega⟩
    have qa8:(uW||u0)=true → k1=false → ∀ bit,
     (rows[b]'(by omega)).dSole.testBit bit=true → bit < ps.length*ns.length∧qh (y3 bit) uS=0:=by
     intro htd hk1 bit hbt;have hnd:needDir=true:=by simp [needDir,htd]
     rw [fC.2.2.2.2.2.2.2.2 htd,yY.2] at hbt;have hc:=gL bit;rw [tb_lor,_bOt,tb_land,_bAt] at hbt
     rcases hbt with hm | ⟨h1,hs⟩
     · obtain ⟨hlt,h0⟩:=qam hnd bit hm;exact ⟨hlt,by omega⟩
     · obtain ⟨hlt,h1c⟩:=qa6 htd bit h1
       have hpy:(!k1&&y3 bit y)=true:=by rw [hk1];exact hs
       simp [hpy] at hc;exact ⟨hlt,by omega⟩
    have qa9:k0=true → k1=true → beq (land uV uP) uV=true:=by
     intro hk0 hk1;obtain ⟨k,t,live⟩:=qaY;apply vA hpM hnM hpG hnG _ live;intro bit hbt;obtain ⟨hlt,h0⟩:=gK bit hbt;have hc:=fi bit;simp only [hk0,hk1,_bNt,_bFa,_bFt,ite_false,Nat.add_zero] at hc;exact ⟨hlt,hc.trans h0⟩
    have qba:yq=true → k0=true → k1=true →
     qY full rows a b true true yk yl uP uV uT=false:=by
     intro ho3 hk0 hk1;have fD:ws'.length=rem - 1:=by have:=qcT.mp ho3;simp [hk0,hk1] at yr;omega
     have fE:=vE (needU:=uV) (rem1U:=uT) hpM hnM hpG hnG yi fA nd ha hb
      (fun bit hbt => by obtain ⟨hlt,h0⟩:=gK bit hbt;have hc:=fi bit;simp only [hk0,hk1,_bNt,_bFa,_bFt,ite_false,Nat.add_zero] at hc;exact ⟨hlt,hc.trans h0⟩)
      (fun bit hbt => by obtain ⟨hlt,h1⟩:=fT bit hbt;have hc:=fi bit;simp only [hk0,hk1,_bNt,_bFa,_bFt,ite_false,Nat.add_zero] at hc;exact ⟨hlt,hc.trans h1⟩)
      (gJ fD)
     rwa [hk0,hk1] at fE
    have hda:u0=true → k0=false → k1=true → beq (land (rows[a]'(by omega)).dSole yn) (rows[a]'(by omega)).dSole=true:=by
     intro yp hk0 hk1;obtain ⟨kd,lived⟩:=gI (by have:=fU.mp yp;simp [hk0,hk1] at yr;omega)
     exact vj hpG hnG (qa7 (by simp [yp]) hk0) lived
    have hdb:u0=true → k0=true → k1=false → beq (land (rows[b]'(by omega)).dSole yn) (rows[b]'(by omega)).dSole=true:=by
     intro yp hk0 hk1;obtain ⟨kd,lived⟩:=gI (by have:=fU.mp yp;simp [hk0,hk1] at yr;omega)
     exact vj hpG hnG (qa8 (by simp [yp]) hk1) lived
    rcases gk with ⟨rfl,rfl,hk⟩ | ⟨hab,hop,hk⟩
    · have hv:=(vq rows 0 yO).1 a (by omega)
      simp only [Nat.zero_add] at hv
      have qcW:uW=false:=_bEf.mpr fun ht => by
       have:=qa4.mp ht;obtain ⟨_,hk1⟩:=qai rfl;cases k0 <;> simp [hk1] at yr <;> omega
      rw [qcW,_bFo] at hv;unfold kK at hv;have gr:xor full (rows[a]'(by omega)).up=yk:=by rw [hxr.2.1];exact congrArg fst y6
      have gt:xor full (rows[a]'(by omega)).dn=yl:=by rw [hxr.2.2];exact congrArg snd y6
      rw [hxr.1,show xor mask x=out from fS.symm,qd,gl,_bFo,gr,gt,qd,qd,qd] at hv;have hku:=qai rfl
      rcases (show uI=0∨uI=1 by omega) with rfl | rfl
      · have hk0:k0=false:=hku.1;have hk1:k1=true:=hku.2
        have hv0:=(_bAt.mp hv).1
        cases yp:u0
        · rw [yp,_bCf,hpa hk0,_bNt,_bFo] at hv0
          exact yA false rows yi yt (fun h => _bNc h) (by rw [hk0,hk1];exact hv0)
        · rw [yp,_bCt,qd] at hv0
          rw [hda yp hk0 hk1,_bNt,_bFo] at hv0;exact yA true rows yi yt (fun _ => by have:=fU.mp yp;simp [hk0,hk1] at yr;omega) (by rw [hk0,hk1];exact hv0)
      · have hk0:k0=true:=hku.1;have hk1:k1=true:=hku.2
        have qaq:yx=true:=qa5.mpr (by simp [hk0,hk1] at yr;omega)
        have hv1:=(_bAt.mp hv).2;rw [qaq,_bNt,_bFo,qa9 hk0 hk1,_bNt,_bFo] at hv1;apply yA false rows yi yt (fun h => _bNc h);rw [hk0,hk1]
        cases ho3:yq
        · rwa [ho3,_bCf] at hv1
        · rwa [ho3,_bCt,qba ho3 hk0 hk1,_bFo] at hv1
    · have y5:=(vq rows 0 yO).2 a b hab (by omega)
      simp only [Nat.zero_add] at y5
      have hv:vr uM mask full ws rows uV uT u9 yI yd yP uW u0 yx yz yq
       a b op (rows[a]'(by omega)) (rows[b]'(by omega))=true:=by
       rcases (show op=0∨op=1 by omega) with rfl | rfl
       · exact (_bAt.mp y5).1
       · exact (_bAt.mp y5).2
      have gr:zd full op (rows[a]'(by omega)).up (rows[b]'(by omega)).up=yk:=by rw [hxr.2.1,hyr.2.1];exact congrArg fst y6
      have gt:zd full op (rows[a]'(by omega)).dn (rows[b]'(by omega)).dn=yl:=by rw [hxr.2.2,hyr.2.2];exact congrArg snd y6
      unfold vr at hv;rw [hxr.1,hyr.1,← fS,qd,gl,_bFo,gr,gt,qd,qd] at hv;have hkb:=qaX hop
      cases hti:uW
      · rw [hti,_bCf,qd] at hv
        have yj:=(_bAt.mp hv).1;have hv3:=(_bAt.mp hv).2
        rcases (show uI=0∨uI=1∨uI=2∨uI=3 by omega) with rfl | rfl | rfl | rfl
        · have hk0:k0=false:=hkb.1;have hk1:k1=false:=hkb.2
          dsimp only at yj;rw [hpb hk1,_bCt,hpa hk0,_bCt] at yj;have hv0:=(_bAt.mp (_bAt.mp yj).2).2;rw [hpe hk0 hk1,_bNt,_bFo] at hv0;apply yA false rows yi yt (fun h => _bNc h);rw [hk0,hk1]
          cases ho0:yz
          · rwa [ho0,_bCf] at hv0
          · rw [ho0,_bCt] at hv0
            have fD:ws'.length=rem - 1:=by have:=fU.mp ho0;simp [hk0,hk1] at yr;omega
            have qcX:qY full rows a b false false yk yl uP
             (lor (lor (rows[a]'(by omega)).soleU (rows[b]'(by omega)).soleU)
              (land yd (land (rows[a]'(by omega)).undir (rows[b]'(by omega)).undir)))
             (lor (land uT (xor (lor (rows[a]'(by omega)).undir (rows[b]'(by omega)).undir) full))
              (lor (land u9 (xor (rows[a]'(by omega)).undir (rows[b]'(by omega)).undir))
               (land yI (land (rows[a]'(by omega)).undir (rows[b]'(by omega)).undir))))=false:=by
             have fE:=vE
              (needU:=lor (lor (rows[a]'(by omega)).soleU (rows[b]'(by omega)).soleU)
               (land yd (land (rows[a]'(by omega)).undir (rows[b]'(by omega)).undir)))
              (rem1U:=lor (land uT (xor (lor (rows[a]'(by omega)).undir (rows[b]'(by omega)).undir) full))
               (lor (land u9 (xor (rows[a]'(by omega)).undir (rows[b]'(by omega)).undir))
                (land yI (land (rows[a]'(by omega)).undir (rows[b]'(by omega)).undir))))
              hpM hnM hpG hnG yi fA nd ha hb
              (fun bit hbt => by
               rw [fB.2.2.2.2.2.2.1,fC.2.2.2.2.2.2.1,fB.2.2.2.2.2.1,fC.2.2.2.2.2.1,yX.2,yY.2,tb_lor,_bOt,tb_lor,_bOt] at hbt
               rcases hbt with (ha0 | hb0) | he0
               · exact qan hk0 bit ha0
               · exact qao hk1 bit hb0
               · exact qa1 hk0 hk1 bit he0)
              (fun bit hbt => by
               have hno:needOpp=true:=by simp [needOpp,ho0]
               have hc:=fi bit;simp only [hk0,hk1,_bNf,_bTa] at hc;rw [fB.2.2.2.2.2.1,fC.2.2.2.2.2.1,yX.2,yY.2,tb_lor,_bOt] at hbt
               rcases hbt with hL | hR
               · rw [tb_land,_bAt] at hL
                 obtain ⟨hlt,h1c⟩:=fT bit hL.1;have hna:=hL.2;rw [tb_xor,tb_lor,_t2p,_dTt hlt] at hna;change ((u6 bit x||u6 bit y) ^^ true)=true at hna
                 cases hx:u6 bit x <;> cases hy:u6 bit y <;> rw [hx,hy] at hna <;>
                  first | exact _bNc hna | (simp only [hx,hy,_bFt,ite_false,Nat.add_zero] at hc;exact ⟨hlt,by change qh (u6 bit) uS=1;omega⟩)
               · rw [tb_lor,_bOt] at hR
                 rcases hR with hM | hRR
                 · rw [tb_land,_bAt] at hM
                   obtain ⟨hlt,h2c⟩:=qal hno bit hM.1;have yy:=hM.2;rw [tb_xor] at yy;change (u6 bit x ^^ u6 bit y)=true at yy
                   cases hx:u6 bit x <;> cases hy:u6 bit y <;> rw [hx,hy] at yy <;>
                    first | exact _bNc yy | (simp only [hx,hy,_bFt,ite_true,ite_false,Nat.add_zero] at hc;exact ⟨hlt,by change qh (u6 bit) uS=1;omega⟩)
                 · rw [tb_land,_bAt] at hRR
                   obtain ⟨hlt,h3c⟩:=qcU ho0 bit hRR.1;have gM:=hRR.2;rw [tb_land,_bAt] at gM;change u6 bit x=true∧u6 bit y=true at gM;simp only [gM.1,gM.2,ite_true] at hc;exact ⟨hlt,by change qh (u6 bit) uS=1;omega⟩)
              (gJ fD)
             rwa [hk0,hk1] at fE
            rwa [qcX,_bFo] at hv0
        · have hk0:k0=true:=hkb.1;have hk1:k1=false:=hkb.2
          dsimp only at yj;rw [hpb hk1,_bCt] at yj;have hv1:=(_bAt.mp yj).1
          cases yp:u0
          · rw [yp,_bCf] at hv1
            exact yA false rows yi yt (fun h => _bNc h) (by rw [hk0,hk1];exact hv1)
          · rw [yp,_bCt,qd,hdb yp hk0 hk1,_bNt,_bFo] at hv1
            exact yA true rows yi yt (fun _ => by have:=fU.mp yp;simp [hk0,hk1] at yr;omega) (by rw [hk0,hk1];exact hv1)
        · have hk0:k0=false:=hkb.1;have hk1:k1=true:=hkb.2
          dsimp only at yj;rw [hpa hk0,_bCt] at yj
          have hv2:cond u0 (qc (land yk (xor yl full)) fun yn =>
           !(beq (land (rows[a]'(by omega)).dSole yn) (rows[a]'(by omega)).dSole) ||
            qt uM full rows a b op 2 false true true x y out yk yl)
           (qt uM full rows a b op 2 false true false x y out yk yl)=true:=by
           cases hp1:beq (land (rows[b]'(by omega)).soleU uP) (rows[b]'(by omega)).soleU
           · rw [hp1,_bCf] at yj;exact yj
           · rw [hp1,_bCt] at yj;exact (_bAt.mp (_bAt.mp yj).2).1
          cases yp:u0
          · rw [yp,_bCf] at hv2
            exact yA false rows yi yt (fun h => _bNc h) (by rw [hk0,hk1];exact hv2)
          · rw [yp,_bCt,qd,hda yp hk0 hk1,_bNt,_bFo] at hv2
            exact yA true rows yi yt (fun _ => by have:=fU.mp yp;simp [hk0,hk1] at yr;omega) (by rw [hk0,hk1];exact hv2)
        · have hk0:k0=true:=hkb.1;have hk1:k1=true:=hkb.2
          have qaq:yx=true:=qa5.mpr (by simp [hk0,hk1] at yr;omega)
          rw [qaq,_bNt,_bFo,qa9 hk0 hk1,_bNt,_bFo] at hv3;apply yA false rows yi yt (fun h => _bNc h);rw [hk0,hk1]
          cases ho3:yq
          · rwa [ho3,_bCf] at hv3
          · rwa [ho3,_bCt,qba ho3 hk0 hk1,_bFo] at hv3
      · rw [hti,_bCt,qd] at hv;dsimp only at hv
        have fV:=qa4.mp hti;have hk0:k0=false:=by cases h:k0 with | false => rfl | true => cases h1:k1 <;> simp [h,h1] at yr <;> omega
        have hk1:k1=false:=by cases h:k1 with | false => rfl | true => simp [hk0,h] at yr;omega
        have qcY:uI=0:=by
         have hb0:uI.testBit 0=false:=hkb.1.symm.trans hk0
         have hb1:uI.testBit 1=false:=hkb.2.symm.trans hk1
         rcases (show uI=0∨uI=1∨uI=2∨uI=3 by omega) with rfl | rfl | rfl | rfl
         · rfl
         · exact _bNc hb0
         · exact _bNc hb1
         · exact _bNc hb0
        subst qcY;obtain ⟨kd,lived⟩:=gI (by simp [hk0,hk1] at yr;omega)
        have gm:beq (land (lor (lor (rows[a]'(by omega)).dSole (rows[b]'(by omega)).dSole)
         (land yP (land (rows[a]'(by omega)).pos (rows[b]'(by omega)).pos))) yn)
         (lor (lor (rows[a]'(by omega)).dSole (rows[b]'(by omega)).dSole)
          (land yP (land (rows[a]'(by omega)).pos (rows[b]'(by omega)).pos)))=true:=by
         apply vj hpG hnG _ lived;intro bit hbt;rw [tb_lor,_bOt,tb_lor,_bOt] at hbt
         rcases hbt with (ha0 | hb0) | he0
         · exact qa7 (by simp [hti]) hk0 bit ha0
         · exact qa8 (by simp [hti]) hk1 bit hb0
         · rw [tb_land,_bAt,tb_land,_bAt,yt a ha,yt b hb,yX.1,yY.1] at he0
           obtain ⟨hlt,qcO⟩:=qcV hti bit he0.1;have hc:=gL bit;have hpx:(!k0&&y3 bit x)=true:=by rw [hk0];exact he0.2.1
           have hpy:(!k1&&y3 bit y)=true:=by rw [hk1];exact he0.2.2
           simp only [hpx,hpy,ite_true] at hc;exact ⟨hlt,by change qh (y3 bit) uS=0;omega⟩
        rw [gm,_bNt,_bFo] at hv;exact yA true rows yi yt (fun _ => by simp [hk0,hk1] at yr;omega) (by rw [hk0,hk1];exact hv)
  · rw [fz,_bCt,j5] at yO
    have qdQ:ws.length+1=rem:=by dsimp [fq] at fz;rw [beq_eq_b,beq_iff_eq] at fz;exact fz
    have hnd:needDir=true:=by simp [needDir,fz]
    have hno:needOpp=true:=by simp [needOpp,fz]
    set rows:=q7 full uV uT u9 uX 0 false true tws;obtain ⟨yi,fA,hxr,hyr,hpa,hpb,hpe⟩:=qbu 0 false true;change rows.length=tws.length at yi;have gq:=vX full uV uT u9 uX 0 false true tws;have fB:=gq a ha;have fC:=gq b hb
    have yt:∀ idx (hi:idx < tws.length),(rows[idx]'(by omega)).pos =
     land (qb ps ns tws[idx].1).1 (xor (qb ps ns tws[idx].1).2 full):=fun idx hi => (fA idx hi).1
    have qbb:k0=true → k1=true → beq (land uX yn) uX=true:=by
     intro hk0 hk1;obtain ⟨kd,lived⟩:=gI (by simp [hk0,hk1] at yr;omega)
     apply vj hpG hnG _ lived;intro bit hbt;obtain ⟨hlt,h0⟩:=qam hnd bit hbt;have hc:=gL bit;simp only [hk0,hk1,_bNt,_bFa,_bFt,ite_false,Nat.add_zero] at hc;exact ⟨hlt,hc.trans h0⟩
    have qbc:k0=false → k1=true → qX full rows a yk yl uP (rows[a]'(by omega)).soleU (rows[a]'(by omega)).rem1U=false:=by
     intro hk0 hk1
     have heq:qX full rows a yk yl uP (rows[a]'(by omega)).soleU (rows[a]'(by omega)).rem1U =
      qY full rows a b false true yk yl uP (rows[a]'(by omega)).soleU (rows[a]'(by omega)).rem1U:=by
      unfold qX qY;rw [qd,qd,j9]
     rw [heq];have fD:ws'.length=rem - 1:=by simp [hk0,hk1] at yr;omega
     have fE:=vE (needU:=(rows[a]'(by omega)).soleU) (rem1U:=(rows[a]'(by omega)).rem1U)
      hpM hnM hpG hnG yi fA nd ha hb
      (fun bit hbt => by rw [fB.2.2.2.2.2.2.1,yX.2] at hbt;exact qan hk0 bit hbt)
      (fun bit hbt => by rw [fB.2.2.2.2.2.2.2.1 rfl,yX.2] at hbt;exact qcM hno hk0 hk1 bit hbt)
      (gJ fD)
     rwa [hk0,hk1] at fE
    have qcZ:k0=true → k1=false → qX full rows b yk yl uP (rows[b]'(by omega)).soleU (rows[b]'(by omega)).rem1U=false:=by
     intro hk0 hk1
     have heq:qX full rows b yk yl uP (rows[b]'(by omega)).soleU (rows[b]'(by omega)).rem1U =
      qY full rows a b true false yk yl uP (rows[b]'(by omega)).soleU (rows[b]'(by omega)).rem1U:=by
      unfold qX qY;rw [qd,qd,jV]
     rw [heq];have fD:ws'.length=rem - 1:=by simp [hk0,hk1] at yr;omega
     have fE:=vE (needU:=(rows[b]'(by omega)).soleU) (rem1U:=(rows[b]'(by omega)).rem1U)
      hpM hnM hpG hnG yi fA nd ha hb
      (fun bit hbt => by rw [fC.2.2.2.2.2.2.1,yY.2] at hbt;exact qao hk1 bit hbt)
      (fun bit hbt => by rw [fC.2.2.2.2.2.2.2.1 rfl,yY.2] at hbt;exact qcN hno hk0 hk1 bit hbt)
      (gJ fD)
     rwa [hk0,hk1] at fE
    rcases gk with ⟨rfl,rfl,hk⟩ | ⟨hab,hop,hk⟩
    · have hv:=(vq rows 0 yO).1 a (by omega)
      simp only [Nat.zero_add] at hv;unfold kh at hv;have gr:xor full (rows[a]'(by omega)).up=yk:=by rw [hxr.2.1];exact congrArg fst y6
      have gt:xor full (rows[a]'(by omega)).dn=yl:=by rw [hxr.2.2];exact congrArg snd y6
      rw [hxr.1,show xor mask x=out from fS.symm,qd,gl,_bFo,gr,gt,qd,qd,qd] at hv;have hku:=qai rfl
      rcases (show uI=0∨uI=1 by omega) with rfl | rfl
      · have hk0:k0=false:=hku.1;have hk1:k1=true:=hku.2
        have hv0:=(_bAt.mp hv).1;rw [hpa hk0,_bNt,_bFo,qbc hk0 hk1,_bFo] at hv0;exact yA false rows yi yt (fun h => _bNc h) (by rw [hk0,hk1];exact hv0)
      · have hk0:k0=true:=hku.1;have hk1:k1=true:=hku.2
        have hv1:=(_bAt.mp hv).2;rw [qd] at hv1;rw [qbb hk0 hk1,_bNt,_bFo] at hv1;exact yA true rows yi yt (fun _ => by simp [hk0,hk1] at yr;omega) (by rw [hk0,hk1];exact hv1)
    · have y5:=(vq rows 0 yO).2 a b hab (by omega)
      simp only [Nat.zero_add] at y5
      have hv:vC uM full rows yd uX a b op
       (rows[a]'(by omega)).w (rows[a]'(by omega)).undir (rows[a]'(by omega)).soleU (rows[a]'(by omega)).rem1U
       (rows[b]'(by omega)) out yk yl uP=true:=by
       rcases (show op=0∨op=1 by omega) with rfl | rfl
       · have h0:=(_bAt.mp y5).1;unfold kC at h0
         rw [show land (rows[a]'(by omega)).w (rows[b]'(by omega)).w=out by rw [hxr.1,hyr.1];exact fS.symm,
          qd,gl,_bFo,
          show land (rows[a]'(by omega)).up (rows[b]'(by omega)).up=yk by rw [hxr.2.1,hyr.2.1];exact congrArg fst y6,
          show land (rows[a]'(by omega)).dn (rows[b]'(by omega)).dn=yl by rw [hxr.2.2,hyr.2.2];exact congrArg snd y6,
          qd,qd,qd] at h0
         exact h0
       · have h1:=(_bAt.mp y5).2;unfold ja at h1
         rw [show lor (rows[a]'(by omega)).w (rows[b]'(by omega)).w=out by rw [hxr.1,hyr.1];exact fS.symm,
          qd,gl,_bFo,
          show lor (rows[a]'(by omega)).up (rows[b]'(by omega)).up=yk by rw [hxr.2.1,hyr.2.1];exact congrArg fst y6,
          show lor (rows[a]'(by omega)).dn (rows[b]'(by omega)).dn=yl by rw [hxr.2.2,hyr.2.2];exact congrArg snd y6,
          qd,qd,qd] at h1
         exact h1
      unfold vC at hv;rw [hxr.1,hyr.1] at hv;have yj:=(_bAt.mp hv).1;have hv3:=(_bAt.mp hv).2;have hkb:=qaX hop
      rcases (show uI=0∨uI=1∨uI=2∨uI=3 by omega) with rfl | rfl | rfl | rfl
      · have hk0:k0=false:=hkb.1;have hk1:k1=false:=hkb.2
        dsimp only at yj;rw [hpb hk1,_bCt,hpa hk0,_bCt] at yj;have hv0:=(_bAt.mp (_bAt.mp yj).2).2;rw [hpe hk0 hk1,_bNt,_bFo] at hv0;exact yA false rows yi yt (fun h => _bNc h) (by rw [hk0,hk1];exact hv0)
      · have hk0:k0=true:=hkb.1;have hk1:k1=false:=hkb.2
        rw [hpb hk1,_bCt] at yj;have hv1:=(_bAt.mp yj).1;rw [qcZ hk0 hk1,_bFo] at hv1;exact yA false rows yi yt (fun h => _bNc h) (by rw [hk0,hk1];exact hv1)
      · have hk0:k0=false:=hkb.1;have hk1:k1=true:=hkb.2
        rw [hpa hk0,_bCt] at yj
        have hv2:(qX full rows a yk yl uP (rows[a]'(by omega)).soleU (rows[a]'(by omega)).rem1U ||
         qt uM full rows a b op 2 false true false x y out yk yl)=true:=by
         cases hp1:beq (land (rows[b]'(by omega)).soleU uP) (rows[b]'(by omega)).soleU
         · rw [hp1,_bCf] at yj;exact yj
         · rw [hp1,_bCt] at yj;exact (_bAt.mp (_bAt.mp yj).2).1
        rw [qbc hk0 hk1,_bFo] at hv2;exact yA false rows yi yt (fun h => _bNc h) (by rw [hk0,hk1];exact hv2)
      · have hk0:k0=true:=hkb.1;have hk1:k1=true:=hkb.2
        rw [qd] at hv3;rw [qbb hk0 hk1,_bNt,_bFo] at hv3;exact yA true rows yi yt (fun _ => by simp [hk0,hk1] at yr;omega) (by rw [hk0,hk1];exact hv3)
lemma jL {d:PackedRows} {mask goal rootFuel:Nat} {is12x12:Bool} {chart:qG} {ps ns stock:List Nat} {guide:CutGuide} {cuts:List Bound} (hpM:∀ k < ps.length,mask.testBit (ps.getD k 0)=true) (hnM:∀ k < ns.length,mask.testBit (ns.getD k 0)=true) (hpG:∀ k < ps.length,goal.testBit (ps.getD k 0)=true) (hnG:∀ k < ns.length,goal.testBit (ns.getD k 0)=false) (yU:is12x12=true → 12 ≤ ps.length∧ns.length=12) (fg:zb goal chart) (fh:zC cuts) (yV:∀ c ∈ cuts,mask&&&c.1=c.1∧goal&&&c.1=c.2.2.2∧c.2.2.2≠0∧c.2.2.2≠c.1) (gN:treeBlock 0 d.count (zp d mask goal rootFuel is12x12 chart.val stock (stock.map fun w => (w,qb ps ns w)) (2 ^ stock.length) (2 ^ (ps.length*ns.length) - 1) guide cuts)=true):∀ cap i st,i < d.count → qO mask stock rootFuel d i=some st → st.1 ≤ cap → ¬ qP mask goal st:=by
 intro cap
 induction cap with
 | zero =>
  intro i st hi htr hle hv;have yN:=zj gN (_zLe i) (by simpa using hi)
  obtain ⟨_,_,_,_,hlt,_⟩ :=
   kJ hpM hnM hpG hnG yU fg fh yV htr hv yN
  omega
 | succ cap ih =>
  intro i st hi htr hle hv;have yN:=zj gN (_zLe i) (by simpa using hi)
  obtain ⟨j,dest,hj,qap,hlt,hdv⟩ :=
   kJ hpM hnM hpG hnG yU fg fh yV htr hv yN
  exact ih j dest hj qap (by omega) hdv
def kj (full uQ:Nat) (tws:List qj):Bool :=
 List.rec false (fun tw _ uJ =>
  (!(beq (land uQ (land tw.2.1 (xor tw.2.2 full))) 0) && !(beq (land uQ (land (xor tw.2.1 full) tw.2.2)) 0))||uJ) tws
def vW (fuel:Nat) (ws:List Nat) (b:Bound):Bool :=
 let (bm,bst,blo,_):=b
 blt (sub fuel (qq bm ws)) blo &&
  List.rec true (fun w _ uJ => qU bm bst (land w bm)&&uJ) ws
def kO (fuel:Nat) (ws:List Nat) (cuts:List Bound):Bool :=
 List.rec false (fun b _ uJ => vW fuel ws b||uJ) cuts
def vg (d:PackedRows) (mask goal fuel:Nat) (is12x12:Bool) (chart:qG) (stock:List Nat) (qav:List qj) (full:Nat) (cuts:List Bound):Bool :=
 vi d 0 fun tList0 tMask0 =>
 vD d 0 fun rList0 rMask0 =>
 let stockPow:=shiftLeft 1 stock.length
 treeBlock 0 stockPow fun tok =>
  let tws:=q8 qav tok
  let ws:=List.rec [] (fun tw _ uL => tw.1 :: uL) tws
  let n:=ws.length
  blt (add fuel 1) n ||
  (beq fuel 0&&!qg goal ws) ||
  (tbF tMask0 tok && match zn tok tList0 with
   | none => false
   | some j => blt j d.count &&
    beq (sub (qw d false j) j) 0 &&
    beq (qC d.tokens d.tokenBits j) tok) ||
  (tbF rMask0 tok && match zn tok rList0 with
   | none => false
   | some dest => blt dest d.count &&
    match zQ mask stock stockPow fuel d dest with
    | none => false
    | some yZ => beq yZ.1 fuel&&zO yZ.2 ws) ||
  vz full (beq n (add fuel 1)) false tws (fun u1 u2 _ _ d1 _ _ =>
   cond (beq n (add fuel 1))
    (!beq d1 full || cond is12x12
      (!zU (List.rec [] (fun tw _ uL => land tw.2.1 (xor tw.2.2 full) :: uL) tws))
      (!PackedRect.rectOK1 (ws.map (zG chart))))
    (!beq u1 full || (beq n fuel&&kj full (land u1 (xor u2 full)) tws))) ||
  kO fuel ws cuts
lemma ur {d:PackedRows} {mask goal fuel:Nat} {is12x12:Bool} {chart:qG} {ps ns stock:List Nat} {guide:CutGuide} {cuts:List Bound} (hpM:∀ k < ps.length,mask.testBit (ps.getD k 0)=true) (hnM:∀ k < ns.length,mask.testBit (ns.getD k 0)=true) (hpG:∀ k < ps.length,goal.testBit (ps.getD k 0)=true) (hnG:∀ k < ns.length,goal.testBit (ns.getD k 0)=false) (yU:is12x12=true → 12 ≤ ps.length∧ns.length=12) (fg:zb goal chart) (qc0:qs mask goal) (qc1:∀ w ∈ stock,qE mask w) (qc2:stock.Nodup) (fh:zC cuts) (yV:∀ c ∈ cuts,mask&&&c.1=c.1∧goal&&&c.1=c.2.2.2∧c.2.2.2≠0∧c.2.2.2≠c.1) (gu:vg d mask goal fuel is12x12 chart stock (stock.map fun w => (w,qb ps ns w)) (2 ^ (ps.length*ns.length) - 1) cuts=true) (gN:treeBlock 0 d.count (zp d mask goal fuel is12x12 chart.val stock (stock.map fun w => (w,qb ps ns w)) (2 ^ stock.length) (2 ^ (ps.length*ns.length) - 1) guide cuts)=true):Lower mask stock goal (fuel+1):=by
 intro u7 build hit;by_contra! fe;obtain ⟨k,t,S,hk,live,sub⟩:=jH qc1 build hit qc0;have qdF:S ⊆ stock.toFinset:=fun w hw => _mTf.mpr (sub w hw)
 obtain ⟨tok,gH,qbd⟩:=uA stock S;rw [Finset.inter_eq_right.mpr qdF] at qbd;set ws:=qz stock tok;set tws:=q8 (stock.map fun w => (w,qb ps ns w)) tok
 obtain ⟨y7,qar⟩:=k3 ps ns stock tok;have nd:ws.Nodup:=(jx stock tok).nodup qc2;have y8:LiveWord mask goal k t ws.toFinset:=by rwa [qbd]
 have qc3:qP mask goal (zE stock fuel tok):=⟨nd,k,t,by change k ≤ fuel;omega,y8⟩
 have qbe:=jL hpM hnM hpG hnG yU fg fh yV gN fuel;unfold vg at gu;obtain ⟨tList0,tMask0,qc4⟩:=kb d 0 _;rw [qc4] at gu;obtain ⟨rList0,rMask0,qc5⟩:=km d 0 _;rw [qc5] at gu;simp only [shl_eq,_sLe,Nat.one_mul] at gu;have qas:=zj gu (_zLe tok) (by simpa using gH)
 have qc6:(List.rec [] (fun tw _ uL => tw.1 :: uL) tws:List Nat)=ws :=
  (kI tws).trans y7
 rw [qc6] at qas;set full:=2 ^ (ps.length*ns.length) - 1;have gj:=(zi y8).2;rw [_cNd nd] at gj;change ws.length+t ≤ k+1 at gj;have qc7:blt (add fuel 1) ws.length=false:=by rw [blt_eq_b,add_eq];exact _dFf (by omega)
 have hf0:(beq fuel 0&&!qg goal ws)=false:=by
  cases hfz:beq fuel 0
  · rfl
  · have hf0':fuel=0:=_nEq.mp hfz
    have hk0:k=0:=by omega
    subst hk0;obtain ⟨_,hsg,_⟩:=y8;have hgm:goal ∈ ws:=_mTf.mp (hsg▸Finset.mem_singleton_self _);rw [(qV goal ws).mpr hgm];rfl
 rw [qc7,hf0,_bFo,_bFo] at qas
 rcases _bOt.mp qas with qab | hrcut
 · rcases _bOt.mp qab with h12 | hloc
   · rcases _bOt.mp h12 with qac | href
     · have h2:=(_bAt.mp qac).2
       cases hf:zn tok tList0 with
       | none => rw [hf] at h2;exact _bNc h2
       | some j =>
        rw [hf] at h2;simp only [_bAt,_nLt,_nEq] at h2;obtain ⟨⟨hj,qad⟩,htk⟩:=h2
        have qc8:qO mask stock fuel d j=some (zE stock fuel tok):=by
         unfold qO qr;dsimp only;have hp0:(qw d false j - j == 0)=true:=beq_iff_eq.mpr qad;simp only [hp0,ite_true,htk,gH]
        exact qbe j _ hj qc8 (Nat.le_refl _) qc3
     · have h2:=(_bAt.mp href).2
       cases hf:zn tok rList0 with
       | none => rw [hf] at h2;exact _bNc h2
       | some dest =>
        rw [hf] at h2;obtain ⟨gh,htr⟩:=_bAt.mp h2;rw [_nLt] at gh
        cases ht:zQ mask stock (2 ^ stock.length) fuel d dest with
        | none => rw [ht] at htr;exact _bNc htr
        | some yZ =>
         rw [ht] at htr;obtain ⟨hfl,gi⟩:=_bAt.mp htr;rw [_nEq] at hfl;rw [ky] at gi;obtain ⟨s,qae,hs1,hs2⟩:=ka ht;have qbf:s.2.1=ws:=hs2.trans gi;have hsv:qP mask goal s:=⟨qbf.symm▸nd,k,t,by omega,qbf.symm▸y8⟩
         exact qbe dest s gh qae (by omega) hsv
   · obtain ⟨u1,u2,u3,u4,d1,d2,d3,qaj,ye⟩ :=
      kP (needDir:=beq ws.length (add fuel 1)) (needOpp:=false) qar _
     rw [qaj] at hloc
     cases fV:beq ws.length (add fuel 1)
     · rw [fV,_bCf] at hloc
       rcases _bOt.mp hloc with qat | hopp
       · rw [_bNe] at qat
         have hne:u1≠full:=fun e => by rw [e,Nat.beq_refl] at qat;exact _bNc qat
         have hex:∃ bit,u1.testBit bit≠full.testBit bit:=by
          by_contra! uR;exact hne (_nTb uR)
         obtain ⟨bit,yb⟩:=hex;by_cases hlt:bit < ps.length*ns.length
         · have hft:full.testBit bit=true:=by rw [_t2p,_dTt hlt]
           have huf:u1.testBit bit=false:=by cases h:u1.testBit bit <;> simp_all
           have hs1:=(ye bit).1;rw [y7,huf] at hs1
           have fM:qh (fun w => (xor (qb ps ns w).1 (qb ps ns w).2).testBit bit) ws=0:=by
            dsimp only at hs1;dsimp only [ws];have:=_dF.mp hs1.symm;omega
           obtain ⟨_,hi,hj,hbe⟩:=qZ hlt;set ip:=bit / ns.length;set jn:=bit % ns.length
           have uR:∀ w ∈ ws.toFinset,zy (ps.getD ip 0) (ns.getD jn 0) w:=by
            intro w hw;have hwm:w ∈ ws:=_mTf.mp hw
            have yy:(xor (qb ps ns w).1 (qb ps ns w).2).testBit bit=false:=by
             cases hx:(xor (qb ps ns w).1 (qb ps ns w).2).testBit bit
             · rfl
             · exfalso
               let y2:qa → Bool:=fun z => (xor (qb ps ns z).1 (qb ps ns z).2).testBit bit
               have hp:0 < qh y2 ws:=_lPm ((_mFl (p:=y2)).mpr ⟨hwm,hx⟩)
               exact Nat.ne_of_gt hp fM
            rw [tb_xor,← hbe,qJ ps ns w ip jn hi hj,qK ps ns w ip jn hi hj] at yy;change w.testBit (ps.getD ip 0)=w.testBit (ns.getD jn 0)
            cases h1:w.testBit (ps.getD ip 0) <;> cases h2:w.testBit (ns.getD jn 0)
            · rfl
            · rw [h1,h2] at yy;exact _bNc yy
            · rw [h1,h2] at yy;exact _bNc yy
            · rfl
           have hag:=k7 y8 ((hpM ip hi).trans (hnM jn hj).symm) uR;change goal.testBit (ps.getD ip 0)=goal.testBit (ns.getD jn 0) at hag;rw [hpG ip hi,hnG jn hj] at hag;exact _bNc hag
         · have hff:full.testBit bit=false:=by rw [_t2p,_dFf hlt]
           have huf:u1.testBit bit=false:=by
            rw [(ye bit).1,y7,_dF];dsimp only;rw [zM (by omega)];decide
           exact yb (huf.trans hff.symm)
       · obtain ⟨hnf,qc9⟩:=_bAt.mp hopp
         have hwf:ws.length=fuel:=_nEq.mp hnf
         have qda:z5 mask goal ws.toFinset:=by
          cases t with
          | zero => exact ⟨fun _ => true,fun _ _ _ _ gp gn => z8 y8 gp gn⟩
          | succ t =>
           apply kX y8;rw [_cNd nd];omega
         have qdG:∀ (l:List qj),kj full (land u1 (xor u2 full)) l=true →
          ∃ tw ∈ l,
           beq (land (land u1 (xor u2 full)) (land tw.2.1 (xor tw.2.2 full))) 0=false ∧
           beq (land (land u1 (xor u2 full)) (land (xor tw.2.1 full) tw.2.2)) 0=false:=by
          intro l;induction l with
          | nil => intro h;exact _bNc h
          | cons tw l ih =>
           intro h
           rcases _bOt.mp h with h0 | ht
           · simp only [_bAt,_bNe] at h0
             exact ⟨tw,_mCs,h0.1,h0.2⟩
           · obtain ⟨tw',hm,hp,hn⟩:=ih ht;exact ⟨tw',_mCo _ hm,hp,hn⟩
         obtain ⟨tw,qbg,yc,yC⟩:=qdG tws qc9;rw [qar tw qbg] at yc yC;have hvm:tw.1 ∈ ws:=by change tw.1 ∈ qz stock tok;rw [← y7];exact _mMm qbg
         apply v5 hpM hnM hpG hnG qda hvm _ yc yC;intro bit hbt;rw [tb_land,_bAt] at hbt
         have qak:∀ q,ps.length*ns.length ≤ q → u2.testBit q=false:=fun q hge => by
          rw [(ye q).2.1,y7,_dF];dsimp only;rw [zM hge];decide
         obtain ⟨hlt,qdb⟩:=zc qak hbt.2;have hs1:=(ye bit).1;rw [y7,hbt.1] at hs1;have hs2:=(ye bit).2.1;rw [y7,qdb] at hs2
         have h1:qh (fun w => (xor (qb ps ns w).1 (qb ps ns w).2).testBit bit) ws=1:=by
          dsimp only at hs1 hs2;dsimp only [ws];have a1:=_dT.mp hs1.symm;have a2:=_dF.mp hs2.symm;omega
         exact ⟨hlt,fun w hw hws hvs => kT h1 hw hvm hws hvs⟩
     · rw [fV,_bCt] at hloc
       have qaZ:ws.length=fuel+1:=_nEq.mp fV
       have ht0:t=0:=by omega
       subst ht0
       rcases _bOt.mp hloc with qau | hrect
       · rw [_bNe] at qau
         have hne:d1≠full:=fun e => by rw [e,Nat.beq_refl] at qau;exact _bNc qau
         have hex:∃ bit,d1.testBit bit≠full.testBit bit:=by
          by_contra! uR;exact hne (_nTb uR)
         obtain ⟨bit,yb⟩:=hex;by_cases hlt:bit < ps.length*ns.length
         · have hft:full.testBit bit=true:=by rw [_t2p,_dTt hlt]
           have hdf:d1.testBit bit=false:=by cases h:d1.testBit bit <;> simp_all
           have hs1:=((ye bit).2.2.2.2 fV).1;rw [y7,hdf] at hs1
           have fM:qh (fun w => (land (qb ps ns w).1 (xor (qb ps ns w).2 full)).testBit bit) ws=0:=by
            dsimp only at hs1;dsimp only [ws,full];have:=_dF.mp hs1.symm;omega
           obtain ⟨_,hi,hj,hbe⟩:=qZ hlt;set ip:=bit / ns.length;set jn:=bit % ns.length;obtain ⟨w,hw,wp,wn⟩:=z8 y8 (hpG ip hi) (hnG jn hj)
           have gF:(land (qb ps ns w).1 (xor (qb ps ns w).2 full)).testBit bit=true:=by
            rw [tb_land,tb_xor,_t2p,_dTt hlt,← hbe,qJ ps ns w ip jn hi hj,qK ps ns w ip jn hi hj,wp,wn];rfl
           let y2:qa → Bool:=fun z => (land (qb ps ns z).1 (xor (qb ps ns z).2 full)).testBit bit
           have hp:0 < qh y2 ws:=_lPm ((_mFl (p:=y2)).mpr ⟨_mTf.mp hw,gF⟩)
           exact Nat.ne_of_gt hp fM
         · have hff:full.testBit bit=false:=by rw [_t2p,_dFf hlt]
           have hdf:d1.testBit bit=false:=by
            rw [((ye bit).2.2.2.2 fV).1,y7,_dF];dsimp only;rw [vy (by omega)];decide
           exact yb (hdf.trans hff.symm)
       · have hkw:=je y8 (by rw [_cNd nd];omega)
         cases fx:is12x12
         · rw [fx,_bCf,_bNe] at hrect
           rw [kx fg nd hkw] at hrect;exact _bNc hrect
         · rw [fx,_bCt,_bNe] at hrect
           obtain ⟨gE,fL⟩:=yU fx
           have qdc:(List.rec [] (fun tw _ uL => land tw.2.1 (xor tw.2.2 full) :: uL) tws:List Nat) =
            ws.map (fun w => land (qb ps ns w).1 (xor (qb ps ns w).2 full)):=by
            dsimp only [ws];rw [← y7]
            have g:∀ l,qF ps ns l →
             (List.rec [] (fun tw _ uL => land tw.2.1 (xor tw.2.2 full) :: uL) l:List Nat) =
             (l.map fst).map (fun w => land (qb ps ns w).1 (xor (qb ps ns w).2 full)):=by
             intro l;induction l with
             | nil => intro _;rfl
             | cons tw l ih =>
              intro uR;have ht:=uR tw _mCs;simp only [_lMc,ht,ih (fun z hz => uR z (_mCo _ hz))]
            exact g tws qar
           rw [qdc,kf gE fL hpG hnG nd hkw] at hrect;exact _bNc hrect
 · have qdH:∀ bs,kO fuel ws bs=true → ∃ c ∈ bs,vW fuel ws c=true:=by
    intro bs;induction bs with
    | nil => intro h;exact _bNc h
    | cons c bs ih =>
     intro h;rcases _bOt.mp h with h0 | ht
     · exact ⟨c,_mCs,h0⟩
     · obtain ⟨c',hm,hc'⟩:=ih ht;exact ⟨c',_mCo _ hm,hc'⟩
   obtain ⟨c,hcm,hrc⟩:=qdH cuts hrcut
   rcases c with ⟨bm,bst,blo,bg⟩
   obtain ⟨yo,fP,hnz,hnf⟩:=yV _ hcm;have qbh:=fh _ hcm;dsimp only at yo fP hnz hnf qbh;simp only [vW,_bAt,_nLt,sub_eq] at hrc;obtain ⟨gZ,qdd⟩:=hrc
   have hav:∀ w ∈ ws,qi bm bst (w&&&bm):=by
    have g:∀ l,(List.rec true (fun w _ uJ => qU bm bst (land w bm)&&uJ) l:Bool)=true →
     ∀ w ∈ l,qi bm bst (w&&&bm):=by
     intro l;induction l with
     | nil => intro _ _ h;simp at h
     | cons a l ih =>
      intro h w hw;obtain ⟨h0,ht⟩:=_bAt.mp h
      rcases _mCn.mp hw with rfl | hw
      · exact (kG bm bst _).mp h0
      · exact ih ht w hw
    exact g ws qdd
   have hpg:¬ qm bm goal:=fun hm => by rcases hm with h0 | h1;exact hnz (fP▸h0);exact hnf (fP▸h1)
   obtain ⟨n,cap,y0⟩:=kt y8 bm yo hpg
   have ya:∀ w ∈ qx bm ws.toFinset,qi bm bst w:=by
    intro w hw;simp only [qx,zv,_fMi,Finset.mem_image,_mTf] at hw
    rcases hw with rfl | rfl | ⟨v,hv,rfl⟩
    · exact inl rfl
    · exact inr (inl rfl)
    · exact hav v hv
   obtain ⟨ys,hy,wbuilt,avail⟩:=vZ y0 ya;have qde:qi bm (ys ++ bst) bg:=by rwa [← fP]
   have qaD:=qbh ys wbuilt qde;rw [zS bm nd] at gZ;omega
def Fact (b:Bound):Prop:=Lower b.1 b.2.1 b.2.2.2 b.2.2.1
def vu (uU:Nat) (w:qa):qa :=
 qy (fun i:Fin 26 => Fin.ofNat 26 (vM uU 5 i.val)) w
def vH (uU:Nat) (s t:Bound):Bool :=
 let f:=vu uU
 (f s.1 == t.1)&&(f s.2.2.2 == t.2.2.2)&&(s.2.2.1 == t.2.2.1) &&
  s.2.1.all (fun w => vP t.1 t.2.1 (f w))
lemma jI {s t:Bound} (uU:Nat) (lower:Fact t) (ok:vH uU s t=true):Fact s:=by
 simp only [vH,_bAt,beq_iff_eq] at ok;obtain ⟨⟨⟨hm,hg⟩,hk⟩,ya⟩:=ok;let sel:=fun i:Fin 26 => Fin.ofNat 26 (vM uU 5 i.val)
 have inv (w:qa):vu uU (s.1^^^w)=t.1^^^vu uU w:=by
  change qy sel (s.1^^^w)=t.1^^^qy sel w;rw [js,show qy sel s.1=t.1 from hm]
 exact kY (vu uU) (uk sel) hm inv (j1 sel) (jN sel)
  (fun w hw => jq.mp (List.all_eq_true.mp ya w hw)) (by rw [hg,hk];exact lower)
def tableWord:Nat:=21646797
def primaryMasks:List Nat:=[31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def gridStock (mask uU:Nat):List Nat :=
 (List.range (uU.log2 / 4)).map (fun i => mask&&&primaryMasks.getD (vM uU 4 i) 0)
def gridBound (mask uU fuel:Nat):Bound:=(mask,gridStock mask uU,fuel+1,mask&&&tableWord)
def chartHalf (bits:Nat):List Nat :=
 let rows:=(List.range 25).filter (fun i => bits.testBit i)
 (List.range 12).map (fun i => rows.getD (i % rows.length) 0)
def gridChart (mask:Nat):qG :=
 ⟨chartHalf (mask&&&tableWord) ++ chartHalf (mask^^^(mask&&&tableWord)),by simp [chartHalf]⟩
def emptySearch:PackedRows:=⟨0,1,1,0,0,0,0,1,1,0,0,0⟩
structure Cert where
 guide:CutGuide
 mask:Nat
 chart:qG
 goal:Nat
 stock:List Nat
 fuel:Nat
 rows:PackedRows
def Cert.fact (c:Cert):Bound:=(c.mask,c.stock,c.fuel+1,c.goal)
def v4 (goal:qa) (chart:qG):Bool :=
 (List.range 12).all (fun i => goal.testBit (qW chart i)) &&
 (List.range 12).all (fun i => !goal.testBit (qW chart (12+i)))
lemma jv {goal:qa} {chart:qG} (h:v4 goal chart=true):zb goal chart:=by
 simp only [v4,_bAt,List.all_eq_true,List.mem_range,_bNe] at h;exact ⟨fun i => h.1 i.val i.isLt,fun i => h.2 i.val i.isLt⟩
def Cert.basic (c:Cert) (cuts:List Bound):Bool :=
 (c.goal&&&c.mask == c.goal) &&
 (c.goal != 0&&c.goal != c.mask) &&
 c.stock.all (fun w => w&&&c.mask == w) &&
 decide c.stock.Nodup &&
 cuts.all (fun b => (c.mask&&&b.1 == b.1)&&(c.goal&&&b.1 == b.2.2.2)&&(b.2.2.2 != 0)&&(b.2.2.2 != b.1)) &&
 v4 c.goal c.chart
def Cert.root (c:Cert) (cuts:List Bound):Bool :=
 let ps:=qv c.goal
 let ns:=qu c.mask c.goal
 let full:=sub (shiftLeft 1 (mul ps.length ns.length)) 1
 let is12x12:=ble 12 ps.length&&beq ns.length 12
 let gA:=c.stock.map fun w => (w,qb ps ns w)
 vg c.rows c.mask c.goal c.fuel is12x12 c.chart c.stock gA full cuts
def Cert.checkCore (c:Cert) (cuts:List Bound) (i:Nat):Bool :=
 let ps:=qv c.goal
 let ns:=qu c.mask c.goal
 let full:=sub (shiftLeft 1 (mul ps.length ns.length)) 1
 let is12x12:=ble 12 ps.length&&beq ns.length 12
 let gA:=c.stock.map fun w => (w,qb ps ns w)
 let stockPow:=shiftLeft 1 c.stock.length
 zp c.rows c.mask c.goal c.fuel is12x12 c.chart.val c.stock gA stockPow full c.guide cuts i
def Cert.runBlock (c:Cert) (cuts:List Bound) (lo cnt:Nat):Bool :=
 cond (beq cnt 0) true (
  qc c.goal fun goal =>
  ze c.stock fun stock =>
  let ps:=qv goal
  let ns:=qu c.mask goal
  let uK:=ns.length
  let qax:=sub (shiftLeft 1 uK) 1
  qc (sub (shiftLeft 1 (mul ps.length uK)) 1) fun full =>
  zq (ble 12 ps.length&&beq uK 12) fun is12x12 =>
  ze c.chart.val fun chartRows =>
  zW (stock.map fun w => (w,zD qax uK w ps,zu (zz w ns) uK ps)) fun gA =>
  qc (shiftLeft 1 stock.length) fun stockPow =>
  vL cuts fun cuts' =>
   treeBlock lo cnt (zp c.rows c.mask goal c.fuel is12x12 chartRows stock gA stockPow full c.guide cuts'))
lemma Cert.runBlock_eq (c:Cert) (cuts:List Bound) (lo cnt:Nat):c.runBlock cuts lo cnt=treeBlock lo cnt (c.checkCore cuts):=by
 cases cnt with
 | zero => rfl
 | succ cnt =>
  unfold Cert.runBlock Cert.checkCore;simp only [beq,_bCf,qd,zB,z4,v3,jk,shl_eq,_sLe,Nat.one_mul,mul_eq,sub_eq];rfl
lemma mb {c:Cert} {cuts:List Bound} {lo a b lo2:Nat} (h1:c.runBlock cuts lo a=true) (h2:c.runBlock cuts lo2 b=true) (hlo:lo+a=lo2:=by rfl) :
 c.runBlock cuts lo (a+b)=true:=by
 subst hlo;rw [Cert.runBlock_eq] at h1 h2 ⊢;exact treeBlock_merge h1 h2
def Cert.ready (c:Cert) (cuts:List Bound):Bool:=c.basic cuts&&c.root cuts
lemma vU (c:Cert) (cuts:List Bound) (gw:zC cuts) (h:c.basic cuts=true) (root:c.root cuts=true) (qdL:c.runBlock cuts 0 c.rows.count=true):Lower c.mask c.stock c.goal (c.fuel+1):=by
 simp only [Cert.basic,_bAt,bne_iff_ne,beq_iff_eq,_dT,List.all_eq_true] at h;obtain ⟨⟨⟨⟨⟨hg,hpr⟩,hst⟩,hnd⟩,hcs⟩,hch⟩:=h;have qdi:zb c.goal c.chart:=jv hch;rw [Cert.runBlock_eq] at qdL
 have hpM:∀ k < (qv c.goal).length,c.mask.testBit ((qv c.goal).getD k 0)=true :=
  fun k hk => (kB hg k hk).1
 have hpG:∀ k < (qv c.goal).length,c.goal.testBit ((qv c.goal).getD k 0)=true :=
  fun k hk => (kB hg k hk).2
 have hnM:∀ k < (qu c.mask c.goal).length,c.mask.testBit ((qu c.mask c.goal).getD k 0)=true :=
  fun k hk => (kc c.mask c.goal k hk).1
 have hnG:∀ k < (qu c.mask c.goal).length,c.goal.testBit ((qu c.mask c.goal).getD k 0)=false :=
  fun k hk => (kc c.mask c.goal k hk).2
 have yU:(ble 12 (qv c.goal).length&&beq (qu c.mask c.goal).length 12)=true →
  12 ≤ (qv c.goal).length∧(qu c.mask c.goal).length=12:=by
  intro h12;simp only [_bAt,ble_eq_b,beq_eq_b,_dT,beq_iff_eq] at h12;exact h12
 have yV:∀ b ∈ cuts,c.mask&&&b.1=b.1∧c.goal&&&b.1=b.2.2.2∧b.2.2.2≠0∧b.2.2.2≠b.1:=by
  intro b hb;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=hcs b hb;exact ⟨h1,h2,h3,h4⟩
 have qdf:vg c.rows c.mask c.goal c.fuel
  (ble 12 (qv c.goal).length&&beq (qu c.mask c.goal).length 12) c.chart c.stock
  (c.stock.map fun w => (w,qb (qv c.goal) (qu c.mask c.goal) w))
  (2 ^ ((qv c.goal).length*(qu c.mask c.goal).length) - 1) cuts=true:=by
  simpa only [Cert.root,shl_eq,_sLe,Nat.one_mul,mul_eq,sub_eq] using root
 have qdg:treeBlock 0 c.rows.count (zp c.rows c.mask c.goal c.fuel (ble 12 (qv c.goal).length&&beq (qu c.mask c.goal).length 12) c.chart.val c.stock
  (c.stock.map fun w => (w,qb (qv c.goal) (qu c.mask c.goal) w))
  (2 ^ c.stock.length)
  (2 ^ ((qv c.goal).length*(qu c.mask c.goal).length) - 1) c.guide cuts)=true:=by
  have hf:c.checkCore cuts=zp c.rows c.mask c.goal c.fuel
   (ble 12 (qv c.goal).length&&beq (qu c.mask c.goal).length 12) c.chart.val c.stock
   (c.stock.map fun w => (w,qb (qv c.goal) (qu c.mask c.goal) w))
   (2 ^ c.stock.length)
   (2 ^ ((qv c.goal).length*(qu c.mask c.goal).length) - 1) c.guide cuts:=by
   funext i;unfold Cert.checkCore
   simp only [shl_eq,_sLe,Nat.one_mul,mul_eq,sub_eq]
  rwa [← hf]
 exact ur hpM hnM hpG hnG yU qdi hpr hst hnd gw yV qdf qdg
abbrev ProvenBound:={b:Bound // Fact b}
def proved {b:Bound} (h:Fact b):ProvenBound:=⟨b,h⟩
def factsOf (fF:List ProvenBound):List Bound:=fF.map Subtype.val
lemma vO (fF:List ProvenBound):zC (factsOf fF):=by
 intro b hb;obtain ⟨v,_,rfl⟩:=_mMp.mp hb;exact v.property
lemma fromReady (c:Cert) (fF:List ProvenBound) {cuts:List Bound} {n:Nat} (qdj:c.runBlock cuts 0 n=true) (ready:c.ready cuts=true) (hcs:cuts=factsOf fF:=by rfl)
 (hn:n=c.rows.count:=by rfl):Fact c.fact:=by
 subst hcs;subst hn;obtain ⟨a,b⟩:=_bAt.mp ready;exact vU c (factsOf fF) (vO fF) a b qdj
abbrev Cert.B (c:Cert) (cs:List Bound) (lo n:Nat):Prop:=c.runBlock cs lo n=true
def makeGridCert (mask uU fuel:Nat) (p:PackedRows) (guide:CutGuide):Cert :=
 ⟨guide,mask,gridChart mask,mask&&&tableWord,gridStock mask uU,fuel,p⟩
def renameBound (mask stock fuel uU:Nat) (b:ProvenBound) (ok:vH uU (gridBound mask stock fuel) b.val=true):ProvenBound :=
 ⟨_,jI uU b.property ok⟩
abbrev M:=makeGridCert
abbrev R:=renameBound
def F0 (mask uU fuel:Nat) (xs:List ProvenBound) (ok:(makeGridCert mask uU fuel emptySearch ⟨1,0,1,0⟩).ready (factsOf xs)=true):ProvenBound :=
 let c:=makeGridCert mask uU fuel emptySearch ⟨1,0,1,0⟩
 let ⟨a,b⟩:=_bAt.mp ok
 ⟨c.fact,vU c (factsOf xs) (vO xs) a b rfl⟩
def F1 (mask uU fuel:Nat) (p:PackedRows) (g:CutGuide) (xs:List ProvenBound) (ok:let c:=makeGridCert mask uU fuel p g;let cs:=factsOf xs;(c.ready cs&&c.runBlock cs 0 p.count)=true):ProvenBound :=
 let c:=makeGridCert mask uU fuel p g
 let ⟨h1,h2⟩:=_bAt.mp ok
 let ⟨a,b⟩:=_bAt.mp h1
 ⟨c.fact,vU c (factsOf xs) (vO xs) a b h2⟩
end
end PEqualNP.Outside.V_meta_123943__k12.CertificateKernel
namespace PEqualNP.Outside.V_meta_123943__k12.Certificates
open PEqualNP.Outside.V_meta_123943__k12.CertificateKernel
noncomputable section
abbrev P:=@proved
def a:=F1 0x5014 0x1270 3 ⟨2,2,3,0x33,0x3,0x28,0x2a,1,1,0x0,0x0,0x0⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def bp:=R 0x88011 0x1350 3 0x339ce739ce739ccf2fce739ce724c8339 a (by decide +kernel)
def J:=R 0xc0018 0x1380 3 0x339ce739ce739ccf32ce739ce724c8f39 a (by decide +kernel)
def al:=R 0xc0300 0x1381 3 0x339ce739ce739ccf32ce739ce729ca339 a (by decide +kernel)
def l:=F1 0xc8339 0x138510 6 ⟨10,4,5,0xd8e6a58ffbaf,0x93af,0x5580,0x5644,1,1,0x2,0x80,0x69⟩ ⟨2,0x12a,3,0x1d8⟩ [bp,J,al] (by decide +kernel)
def bq:=F0 0xe83bd 0x1387510 7 [l] (by decide +kernel)
def m:=F1 0xa5014 0x13720 4 ⟨3,2,5,0x5a47,0xd,0x38,0x39,1,1,0x0,0x0,0x0⟩ ⟨1,0x0,1,0x0⟩ [a] (by decide +kernel)
def L:=R 0x6018 0x1280 3 0x339ce739ce739cbb2dce739ce724c8f39 a (by decide +kernel)
def i:=F1 0xe701c 0x138720 6 ⟨6,3,7,0x262a3e78e8f,0x28f,0xd0,0xd4,1,1,0x0,0x0,0x0⟩ ⟨2,0x12a,3,0x1d8⟩ [L,m,J] (by decide +kernel)
def br:=R 0xe7380 0x138721 6 0x339ce7399ca39cb9acce739ce72941f39 i (by decide +kernel)
def j:=F1 0x35a0 0x128751 3 ⟨2,2,5,0x243,0x3,0x28,0x2a,1,1,0x0,0x0,0x0⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def bs:=R 0x56a0 0x129751 3 0x339ce739ce739ce525c9f2e56599ce739 j (by decide +kernel)
def b:=F1 0x15056a0 0x1497521 5 ⟨13,4,6,0x32caa43ae76d6eb5b5cf,0x525ff,0x6d00,0x6ea9,1,1,0x0,0x0,0x0⟩ ⟨1,0x100,1,0x2⟩ [bs] (by decide +kernel)
def am:=R 0xe701c 0x1398720 5 0x331ccf32ce739c8b24c8d99765b9ce739 b (by decide +kernel)
def bt:=F1 0xe739c 0x1387210 7 ⟨36,6,7,0x2064e34589031c386c98a5470d4488f0c0a20d962b5495223386cd19262803c,0x4141d02f4c8eafffd,0x24b4484c480,0x24c472b4e81,5,3,0x136ac40,0x20100168004004004a00c080000,0x1a32119c851c04620efab8043c19d44e915cd2825300792495b8a9846b0a411aa1d1⟩ ⟨4,0x5142000010007768a079203b197a,6,0x5c73862c3282449040⟩ [a,L,J,i,am,br] (by decide +kernel)
def an:=R 0x6739 0x1298510 5 0x320c8f24ce739cab2dcb8b946539ce739 b (by decide +kernel)
def e:=F1 0xd035a0 0x1487521 5 ⟨13,4,6,0x32aaa8bae76d6eb5b5cf,0x1115ff,0x6d00,0x6ea9,1,1,0x0,0x0,0x0⟩ ⟨1,0x40,1,0x2⟩ [j] (by decide +kernel)
def N:=R 0x1900339 0x1498510 5 0x3392a329ce739ce697ce3201e499ce739 e (by decide +kernel)
def bu:=R 0x1906419 0x1498520 5 0x32acbb2dce739c8324c8e99c66f9ce739 b (by decide +kernel)
def O:=R 0x1906720 0x1498521 5 0x339a6337ce739ce4a9ca32a765b9ce739 e (by decide +kernel)
def bv:=R 0x6318 0x129810 3 0x339ce739ce739ce524cbb281e5b9ce739 j (by decide +kernel)
def bw:=R 0x1806018 0x149820 3 0x339ce739ce739ce6edc8f3876499ce739 j (by decide +kernel)
def u:=F0 0x1806318 0x1498210 4 [bv,bw] (by decide +kernel)
def bx:=R 0x6720 0x129851 3 0x339ce739ce739ce525ca32e565b9ce739 j (by decide +kernel)
def h:=F1 0x1906739 0x14985210 7 ⟨148,8,8,0x632762a766e2a7e44187e442a7e0644544c2a1c0a36183644330a061c0a4c184c2a2a3632362c1cb0a8a06e665e4c443c322a223c22186e3c227e7610764c4422242212241210554d4c762234241c1a4d4c34241c55341c1210322a363433241c1a184d363433241c553634331c126e4c2a4e4c34564e362c5856554e362c2a7f7e7d7b777675736f6e6d6b5f5e5d5b3f372f1f,0x110000373b29108a422109030230a1112200efff7777bbbb7befb7f7efdddefefffff,0x94be1d8d256a44f8743497ca84a200d85a230c8401000,0x94c92391485409f4e66e3418cbb58a9936904399c8414,6,3,0x3efbefbedb2beca668e179c618180,0x34500c0200048040240040040201008400200201000048200201001008201201000000920490000880,0x448c3c89228644913c8f3c8e2a8b228844903c8d18872a8a1085228410832a8210810a7d1c741c73107d2a771c75127b107a1c7218771278327510743273107218711c6f326f4c6e2a6e186d3636344533331c47362e343f332b1c413628343c33261c3d36353337362d332f362733295819561c5516361e5818551a⟩ ⟨4,0xe000000000e00000000000000000000000000cbb0cb0d0000006700b00b14000000b340000000000000000db00000000b2703610589058905892aaa,6,0x2071340e34b2881c5102040⟩ [an,N,bu,O,u,bx] (by decide +kernel)
def v:=R 0xce739 0x13985210 7 0x3339672fce739cb9b9ca928ce4a41e720 h (by decide +kernel)
def n:=R 0xef7a0 0x13987521 7 0x32a2e72fce739cb939ccda8ce64c3e731 h (by decide +kernel)
def bz:=R 0x1c0701c 0x1498720 5 0x336ce337ce739c8b24c8d99765b9ce739 b (by decide +kernel)
def ao:=R 0x1c07380 0x1498721 5 0x336ce337ce739c9f29ca199765b9ce739 b (by decide +kernel)
def w:=F1 0x35ad 0x1287510 4 ⟨3,2,6,0x19126,0xd,0x38,0x39,1,1,0x0,0x0,0x0⟩ ⟨1,0x0,1,0x0⟩ [j] (by decide +kernel)
def bA:=R 0x1c0039c 0x1498710 4 0x339ce739ce739ce524ce3281e6f938b36 w (by decide +kernel)
def bB:=R 0x380e 0x128760 3 0x339ce739ce739ce5accaf2316439ce739 j (by decide +kernel)
def f:=F0 0x3c0f 0x1287650 4 [bB] (by decide +kernel)
def ap:=R 0x1405294 0x1497210 4 0x339ce739ce739ce52476339ce73938996 f (by decide +kernel)
def Q:=F1 0x1c0739c 0x14987210 6 ⟨17,5,7,0x1830722366891b246cb1524f9d365c,0xa12edef,0x8db280,0x8e15c4,1,1,0x4,0x1000,0x210⟩ ⟨2,0x2043f,5,0x39060⟩ [ap,bA,u,bz,ao] (by decide +kernel)
def bC:=R 0xe739c 0x13987210 6 0x33394739ce739cb9acce5283e72418b39 Q (by decide +kernel)
def g:=F0 0x6419 0x12850 4 [L] (by decide +kernel)
def bD:=R 0xa8015 0x13750 4 0x339ce739ce739ccdf9cc739ce72406722 g (by decide +kernel)
def z:=F0 0xe801d 0x138750 5 [bD] (by decide +kernel)
def o:=F0 0xc8320 0x13851 4 [al] (by decide +kernel)
def bE:=F0 0xe83a0 0x138751 5 [o] (by decide +kernel)
def S:=R 0x56b5 0x1297510 5 0x320c8b24ce739cab2ccb8b93e539ce739 b (by decide +kernel)
def bF:=R 0xad6a0 0x1397521 5 0x333cc72fce739cbb2cca9393e4b9ce739 b (by decide +kernel)
def p:=F1 0x2d6b 0x1286510 5 ⟨18,5,6,0x41042a42a42a43ae76d6eb5b5cf,0x926c0dff,0x95c200,0x9625c9,2,1,0x30,0xa800,0x344680cf⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def T:=R 0xad415 0x1397520 5 0x339ce739ce739ce5f99c72acb99906482 p (by decide +kernel)
def A:=F0 0x701c 0x12870 4 [a] (by decide +kernel)
namespace n1
def c:=M 0xef7bd 0x13875210 9 ⟨223,8,8,0x2a445436443c0633110a36564e4636240a48361c7e7e6e326e6e066e32322a58367e766e326e3276321c582a23584e3e24582c4418110036352d241c4c246e326e441c1a1c582a584e3e24582c442c6e324e3658328258b0a8a054a8a054a05418a0544c3c1810827f787658564e1c827f786858564e4658573e364c3c064e3e6e4e326e3206584e4c4736342d0b0a58573e364c3c4e3e6e4e326e322a4c4c3c4e764e32787854827054585646b4b1aaa89a828078706860322a827876686058564e3e18827876686058564e3e827f78686058564e828078702a7f7e7d7b3f,0x10004008000962d1c7008404088c5b61974058a31cabc7d2d7142e558102c618bbbbf7fbfc79cdddff1e66ee165cb777ffdffbfeff7df,0x1bfc0dba8f399143e04f370b4d6ea95025d1c7f3a1b0ba4e200d45a240d8481200,0x1bfdbebb4d9dca6330171b3572a7499c4a63d12803adc0d063ae94c81321488405,8,3,0xc7c6c3c1bebcb5aba7a69f8d8479706662534c4a463a23170e070100,0x10002000002480410000490000480000422036ca00804900100100000904b4d34922d124042960020064449100a00120285320b2480892080000402020810aac5e69044a64260205105100a201058200000,0x18de2ade32dc32dc10dd06dd10dd32dc4cdc4cdc06d532d418db07da00d900d836d424db1cd045d32bd719d24dd322d61ad100cf24d50ace10da08d944ce06d822cc32cc18cb32cb54bf32be54ca4cc932bd76ca4cbc76ca4cbb22c632ba2ab876c94cbc18b776c94cbb32ba18b622c518c832b818c722c432c622c518c318c210c13cc044c022c476bd4cbc55bd34bb2cc824c31cb976be32ba2ac722c244b732b82ab622c122c058b456b13ead32a732b018a61aaf06a43eb518a306b310ac18ae06a106ab06aa2ba222b31ba012ab0b9e0a9d3cb24ca30a9c199f10aa0a9b22a912a8589956973e9332961a953e9a229810921894109110901891348f328d548c188b348e188a2a8a4c77446fa88776866e8332762a6e32752a6d7f8756854e8246803e7d3274186ca88832732a6b54844c81447f3c7c32722a6a6e7166693c7b6e7118686e693c7a467e3e793e782a583c631857345e245b18563c6276641854325c225a18533e6124593c4b344724443c4a764c3245224322424c3d44413c403c3f323b2a3454384c352a331832⟩ ⟨7,0x38000010400000000010004080000000000000000000000000000000000800000000900400000000007eec7000e8c2c30c040050004301020400000346800001a8000000000028000000000000000000000000000000000007c20000001040068d00b80000e8d3065a92300005001d7af20458ea809536140c4088128358840002400d3970e93a92200b003e0000c000058866bc1001e407805c000000109b1552a8ba42a70a3e2a4d3a82e8899924e8c1756911183c584b460c59372a4cbb2,14,0x128f485508f407d01b8a020f980048cc231088f221cc07301014f051c50707ec17b052c53314c813b04e413a04e01000abc25f08d421f085c22f089c283090c0af021005f01bc04410f04351078417105442e109c03f00f403c007c01e00bc02e003c0fb0300041010043a10c443000ec03a006c013004002b008c0080004000⟩
def cs:=factsOf [bt,bq,S,v,i,n,z,bE,bF,an,bC,T,A,g]
lemma k0:c.B cs 0 223:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [bt,bq,S,v,i,n,z,bE,bF,an,bC,T,A,g] (k0) (by decide +kernel)
end n1
def bG:=P n1.claim
def x:=F1 0x88011 0x150 3 ⟨1,1,2,0x3,0x1,0xc,0xd,1,1,0x0,0x0,0x0⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def aq:=R 0xc0018 0x180 3 0x339ce7399e73996739ce739ce724ce723 x (by decide +kernel)
def U:=R 0xc0300 0x1981 3 0x339ce739ce739ccf29ce739ce732ca339 a (by decide +kernel)
def ar:=F1 0xc8339 0x18510 7 ⟨40,6,6,0x42b6482ac600db262c71b289a8ad2429a1c6036d74ce571a65828920700f,0x101c2842132795defffd,0x28b13e48480,0x14684774c1201,5,2,0x2d462c60,0x104041d810005c429000,0x1a74271a12a38e64651e2020d2692442161b61c45e1d50121941d70114dd01000f⟩ ⟨3,0x884a000004101c75798766,3,0x1f3b08⟩ [x,U,aq] (by decide +kernel)
def bH:=F0 0xe83bd 0x187510 8 [ar] (by decide +kernel)
def bI:=R 0x294a 0x12610 4 0x339ce739464d9c8f21ce739ce72dcaf39 m (by decide +kernel)
def au:=R 0x2520 0x1251 3 0x339ce739ce739ca325ce739ce72dcab39 a (by decide +kernel)
def bJ:=R 0x2520 0x1285 3 0x339ce739ce739ca32dce739ce725cab39 a (by decide +kernel)
def bK:=R 0x280a 0x1260 3 0x339ce739ce739c8f21ce739ce72dcaf39 a (by decide +kernel)
def bL:=R 0x63 0x1650 3 0x339ce739ce739c9b21ce739ce725c8339 a (by decide +kernel)
def q:=F1 0x2d6b 0x12650 7 ⟨24,5,7,0x153153648883b76cd59ad4a9119c3668c8a121c00f,0x4526bfffd,0xc51240,0x31c287c1,3,2,0xf88,0x121141000,0x3943363150d30d2497011⟩ ⟨4,0x300405983b1b741ab65342,5,0xb66707b88b48c20⟩ [au,bI,bK,bJ,bL] (by decide +kernel)
def av:=R 0xad415 0x17520 7 0x339ce739ce739ce49910333cc5f97658a q (by decide +kernel)
def V:=F0 0xef41d 0x187520 8 [av] (by decide +kernel)
def bM:=F0 0xad6b5 0x175210 8 [av] (by decide +kernel)
def bN:=F0 0xce739 0x185210 8 [ar] (by decide +kernel)
def y:=F1 0xa5014 0x1720 4 ⟨3,2,5,0x5a47,0xd,0x38,0x39,1,1,0x0,0x0,0x0⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def aw:=F1 0xe701c 0x18720 6 ⟨3,2,4,0x70f,0xd,0x38,0x39,1,1,0x0,0x0,0x0⟩ ⟨2,0x12,2,0x34⟩ [aq,y] (by decide +kernel)
def bO:=R 0xe7380 0x18721 6 0x339ce7399ca39cb9acce739ce72941f39 aw (by decide +kernel)
def ax:=R 0xad400 0x1752 4 0x339ce7399e5d9cc72cce739ce72fcab39 y (by decide +kernel)
def bP:=R 0xa5280 0x1721 4 0x339ce7399e639cbb2cce739ce729c9f39 y (by decide +kernel)
def bQ:=R 0x5280 0x1271 3 0x339ce739ce739cbb2cce739ce729c9f39 a (by decide +kernel)
def ay:=R 0x29400 0x1752 3 0x339ce739ce739cc72cce739ce72fcab39 a (by decide +kernel)
def bR:=F1 0xad6a0 0x17521 6 ⟨19,5,7,0x4154c221d61c263c5006cb54a4324050f,0x2105af9fd,0x9d62c0,0x9e3641,4,3,0xa70,0x9041001841040,0x2110d221219120c4d044f30d20b44a48e0c8⟩ ⟨3,0x22c4,4,0xfc840⟩ [ax,bP,bQ,ay] (by decide +kernel)
def W:=F0 0xef400 0x18752 5 [ax] (by decide +kernel)
def bS:=R 0xe7380 0x1398721 5 0x331ccf32ce739c9f29ca199765b9ce739 b (by decide +kernel)
def bT:=R 0xc0300 0x181 3 0x339ce7399e73996739ce739ce729ce728 x (by decide +kernel)
def bU:=F0 0xc8320 0x1851 4 [bT] (by decide +kernel)
def bV:=F1 0xe0380 0x1871 4 ⟨1,1,3,0x7,0x1,0xc,0xd,1,1,0x0,0x0,0x0⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def bW:=R 0x6300 0x1281 3 0x339ce739ce739cbb2dce739ce729ca339 a (by decide +kernel)
def bX:=F1 0xef7a0 0x187521 8 ⟨51,6,7,0xb0e44993152b322804e99da6365955b24382999c366858a120192a446199c0e02ab668952192240509101c01f,0x1910539004ae7dfe74f7ffd,0xcf51b283e48480,0xcf8edcf84e5581,6,3,0x2281b596100,0x92882000c80080000001992622c0000,0x86442d2179ac0c5acb145799b8c5a2ab15500a594e8e6452918883a011230907002089a2102a688aa4120ea003ccaa2130e9077832c00e⟩ ⟨5,0x826000000abd0003c01000e51c80219400225e0001aca3caa818a372e26,8,0x591b490b2e2a08575517768343454127070501060400⟩ [bU,bR,bO,ay,bW,W,bS,bV] (by decide +kernel)
def t:=F1 0xd035ad 0x14875210 6 ⟨18,5,7,0x3069821e767888c223488d0efddb75e,0x2a85e6ef,0x95b280,0x962584,3,2,0x100,0x4210000,0x30f45121044e⟩ ⟨1,0x0,1,0x0⟩ [e] (by decide +kernel)
def bY:=R 0x6b5ad 0x13875210 6 0x3399472fce739ce5accab283e4b918b20 t (by decide +kernel)
def bZ:=F0 0xa5294 0x17210 5 [y] (by decide +kernel)
def az:=F1 0xef7bd 0x1875210 10 ⟨33,6,8,0x4444446e4e36361c6e66663736987077766e5836807f765958461c7755362c2a3f,0x150a16d1abe5f17d,0x21bc4e60680,0x21c16cacd01,5,2,0x127a820,0x1002524092641000,0x1878ca02a7ca9e2a6531d2a58c9c546d31a4c651914440b0f765510d545150a⟩ ⟨5,0x4658c2a2806e6bd893920822529,10,0x17753ea739c95200630fc2f0ac4710c1f0400500400⟩ [bH,bX,V,bM,bN,aw,v,bY,bZ,n] (by decide +kernel)
def b0:=R 0x1d077bd 0x1875210 10 0x339ce739c5ed9a39acca9283e4a418b20 az (by decide +kernel)
def b1:=F0 0x1ffffff 0x1487653210 11 [bG,b0] (by decide +kernel)
def b2:=R 0xd681a 0x139620 6 0x339ce739193390e739ce653ce60d7672b l (by decide +kernel)
def aA:=F0 0xdec1b 0x1396520 7 [b2] (by decide +kernel)
def b3:=R 0xdef60 0x1396521 7 0x339ce7399cb2f839b952f39ce729464a6 aA (by decide +kernel)
def b4:=R 0xd035a 0x1398610 5 0x33908f24ce739ce612ccf2646539ce739 e (by decide +kernel)
def b5:=R 0xc8320 0x13951 4 0x339ce739427392e739ce653ce5f9ce739 o (by decide +kernel)
def b6:=R 0xc0018 0x1390 3 0x339ce739ce739c8f24ce739ce732ccf39 a (by decide +kernel)
def b7:=F1 0xd837b 0x1396510 7 ⟨54,6,7,0x19a20c8aac4ab3082c38aa21888415365870d18786197ff7db7467ca884e9919b34589274688d9a2c4962b4e7ef9e9f,0x8080805b9a365e2c5fefefeef,0xdb1dc29384c500,0xdb9aed496e9404,5,2,0x5eb471c20,0x11001100104854461511701000,0x1b521a86d03681b3459aac485e42e31822c835aaaa354929e6566282132a9493f122890988083cc9d⟩ ⟨3,0x12000000200000000000840010200000724,3,0x7d08⟩ [b5,b4,b6] (by decide +kernel)
def X:=R 0xd6b5a 0x13986210 7 0x33396730ce739cb9b9cac83ce42946726 h (by decide +kernel)
def b8:=R 0x6739 0x129510 6 0x339ce73919019ca125ce739ce72d72b39 i (by decide +kernel)
def b9:=R 0x6b5a 0x129610 6 0x339ce739424d9c8c81ce739ce72d72f39 i (by decide +kernel)
def aB:=F1 0xb02d6b 0x14865210 6 ⟨11,4,7,0x8a21089b9e2a7edd79f,0x8d70f,0x5dc0,0x5e44,3,2,0x18,0x118400,0x6a2148a4c3a28⟩ ⟨1,0x0,1,0x0⟩ [p] (by decide +kernel)
def aC:=R 0x5ad6b 0x13865210 6 0x3399660fce739ce5b95ab28c98b91e420 aB (by decide +kernel)
def Y:=R 0xce419 0x1398520 5 0x32acbb2dce739c8324c8df99e659ce739 b (by decide +kernel)
def aD:=R 0xd6b40 0x1398621 5 0x32bcbb2dce739c9b29ca2199e659ce739 b (by decide +kernel)
def aE:=R 0x2c0b 0x12650 4 0x339ce739ce739c8c39c8339ce72d5e72a g (by decide +kernel)
def aF:=R 0x2d60 0x12651 4 0x339ce739ce739ca0b9c9b39ce72d5672b g (by decide +kernel)
namespace n2
def c:=M 0xdef7b 0x13965210 9 ⟨186,8,8,0x4c1018545444184c4c4c192b0a55342c242b0a00327e7e6e6e326e66663236341c7e3276662a367e6e32766e326e2a5536342c241c0a6e442c182c76190a4d1c7632331c1b130a09004d1c1a4e364e36585856b0b0a054a8a098544ca0984ca098543c227f6e58564e46367f7658564e463e221c364e6e4e326e2a36344e4e3266324e4e325536352c1c5536342d100a78785482544cb1a8a082807870686044227658564e3e6e58564e3e7f58564e2a10828078707f7e7d7b3f,0x24002008090a0000b6f700005624d9c6e25bb7f4060502d86fee0d965df77dfdff4bb65b16fbf2ddffdf7dfbdf,0x175b149634fa7536da0ba52a6d147e3a1acc455240ec5e250e04c1200,0x175b95aac158a7d1a79329545a1d057c391a6c35baa92c872e9286405,8,3,0xd5d2d0cbc5bdb8b8afa5a08c7b69585451453d21120b0100,0x4900820000904921020944024a2092080000002012454d100900004b49a8d22d249a2da88a75344820120804800801a413488248405d668994112412c0491202200000,0x11b919b906b832b910b810b518b622b422b718b42ab744b718b310b72ab610b344b606b24cb62ab510b422b34cb510b24cb518b418b322b218b306b106ae06ad10b019b111b00aae09ac00a80aad00a723ab11af07aa2bab08a900a606a806a722932a9b449a32a522a04ca422924ca32a983c9132a22aa14497229076a46ea32a96108f76a432a2108e76a318956ea5108d189432a1229f108c4c9a229e3c8b32974c91229f229e109d6ea03c9c32904c9c2a8b44876e984496108a55982c95249d6e9b10896e9a3297229c10883c872a9406866e9910857692448f228a559234912c8e248c1c83769322893c8832902a8d228b108710864c8810841082108118821080107f4480337e1c7b06771c7a06762a7d06751a7c06732b7910770a7010760a6f19780a6e10740671326d326b766c6e6aa866a0656e624455224e7f6656644e61465d3e5a224d7f654e60465c3e592a54a869a0684453224ca067665254634c5f3c58224b5e4a4c5e445b2a512a50104976523c5710486e4a3e5610473443244076453241223f24396e3e6e3d323a22382a34102f2a33102e3235102d1831062b54274c254c24⟩ ⟨6,0x28033000000000000a860001e32000000000000000000000000000000000000000000320000000409c0000000d832806003aea1184000fd7000036c24058dac768098c00014010200b440000000031a5c39c62f890759d2d35b5e49454d25107e0795,12,0x3092d82792a828c23d22917916917616415214013b11910bc778774774010dd0ec07d07b07706d06b06706305d05b05705507e07606e05e09e03f03d03b03703302f02b02702301300303e026020016010000⟩
def cs:=factsOf [b8,aA,b3,b7,v,X,aC,b9,aE,aF,Y,aD]
lemma k0:c.B cs 0 186:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [b8,aA,b3,b7,v,X,aC,b9,aE,aF,Y,aD] (k0) (by decide +kernel)
end n2
def da:=P n2.claim
def Z:=F1 0xc8320 0x1951 4 ⟨1,1,3,0x7,0x1,0xc,0xd,1,1,0x0,0x0,0x0⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def C:=F1 0x90240 0x136 3 ⟨1,1,2,0x3,0x1,0xc,0xd,1,1,0x0,0x0,0x0⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def db:=R 0xc0018 0x190 3 0x339ce7391e724ce739ce659ccf39ce739 C (by decide +kernel)
def aG:=F1 0xc8339 0x19510 6 ⟨3,2,6,0x36d0f,0xd,0x38,0x39,1,1,0x0,0x0,0x0⟩ ⟨1,0x1,2,0xc⟩ [db,Z] (by decide +kernel)
def dc:=R 0xd035a 0x19610 6 0x339ce7399cb3986739ce483ce42946726 aG (by decide +kernel)
def aa:=R 0xc8339 0x1398510 5 0x3392a329ce739ce5f2ccf201e499ce739 e (by decide +kernel)
def dd:=F1 0xb0016b 0x1486510 4 ⟨1,1,4,0xf,0x1,0xc,0xd,1,1,0x0,0x0,0x0⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def de:=R 0x5816b 0x1386510 4 0x3399660fce739ce739ce728c98b91e420 dd (by decide +kernel)
def df:=R 0xc0018 0x1980 3 0x339ce739ce739ccf24ce739ce732c8f39 a (by decide +kernel)
def aH:=R 0x90240 0x1961 3 0x339ce739ce739ccf29ce739ce730c9b39 a (by decide +kernel)
def aI:=R 0x88011 0x1950 3 0x339ce739ce739ccf24ce739ce72fc8339 a (by decide +kernel)
def dg:=R 0xc8019 0x139850 3 0x339ce739ce739ce64fccf2306499ce739 j (by decide +kernel)
def aJ:=F1 0xd837b 0x196510 8 ⟨48,6,7,0x484631a791a3228911a328aae3477cac54469c3460888ab3e9cfa62c2202cd8ad3a3bf5644509101c01f,0x100521581219af6fb6f7ffd,0x185fa73a48480,0xc382bcf86dd501,6,3,0x2ca206570c0,0x2402400014914014410000800045a4280000,0x797bcbc35e42f0d5e6a885cf6a0f6dea555af697d706a2258aaa214bcac8506a7013349594829b10a874c0217da7b1aa848c01d90ca676883e2180c93f888bc1d700788583ba00e⟩ ⟨5,0x5058110018041457600630898c420c80da074ba549d5a47ad47,9,0x85c006e350f878a8142d96436103389c4c041588c1083400080200⟩ [aG,dc,aH,df,aI,U,aa,de,dg] (by decide +kernel)
def dh:=R 0x1b0037b 0x196510 8 0x339ce739c5f35a6739ce528c98a41e420 aJ (by decide +kernel)
def di:=R 0xc0300 0x191 3 0x339ce73946729ce739ce659ccf39ce739 C (by decide +kernel)
def D:=F1 0xce720 0x19521 6 ⟨7,3,6,0x18db4b0700f,0x47d,0xf0,0xf1,1,1,0x0,0x20,0xc6⟩ ⟨1,0x5,1,0x2⟩ [di] (by decide +kernel)
def dj:=R 0x1906720 0x19521 6 0x339ce739c5f39a39b9ca928ce4b9ce739 D (by decide +kernel)
def dk:=R 0x1800300 0x1981 3 0x339ce739ce739ce329ce739ce737ca339 a (by decide +kernel)
def dl:=R 0x501400 0x1752 3 0x339ce739ce739cdb2cce739ce734cab39 a (by decide +kernel)
def dm:=R 0x6300 0x1291 3 0x339ce739ce739ca329ce739ce72dcbb39 a (by decide +kernel)
def dn:=R 0xc0300 0x1391 3 0x339ce739ce739ca329ce739ce732ccf39 a (by decide +kernel)
def aK:=F1 0x1def7a0 0x1975321 8 ⟨110,7,7,0x500386992a64a95223229536324480a007221288c9a193060c10a8cab4cb1395aa153224cad3a358ad3a6c67cd8e0a6cd56ac569521d386c98a00d373cad1a23e66c9a2c9911e2a4689b345892c569f3a6c78cfd9ab4688e1324284880e0403b,0xc000018144b0197e5112e08028aafb5dff7ffd6fdbaaf7ffffd,0xddaa928467584c443b31271a110900,0xddd6cec4bcb2a89c8b7f726a5c3001,7,4,0x3466cb92a4d90f9db76a48100,0x1000000001010001000000000000141321131211110012110000121320002001001010001111000000011038385352135230020000000,0x36d0db116d0db085657a51e71548051215596931a086189ac86031a885e0f9835d014035b659c865219085365a5568659d56645948574590e5a558d15f45788e121740583564c53358895c256d157555a254554cc520d60c5121411c044dc0198b0debf673d94e38a89271484018892513520995cc55211c633088be20d0520005d94446f513322a4825ed0d54144c91c522f08311090016ecfd13b448919f447039e567c928107439b0068ca2227164722e482c22e082b⟩ ⟨6,0x10000000004000034000001200000021900f00e00f00000020000000018021384024070509f78020100880800b0000000d600000000055821a9005d131d2878c87de0946d0887,9,0x1cba591992c32590c8242972d94c3c1b284662b582a06022102550a1d0687028040d84c0280050200400⟩ [dk,dj,dl,ao,e,au,dn,O,dm] (by decide +kernel)
def dp:=R 0x1ef781e 0x1976320 8 0x338bdb359ca39839accac8316439ce739 aK (by decide +kernel)
def dq:=F0 0x1bd837b 0x196510 8 [aJ] (by decide +kernel)
def aL:=F1 0x5ad6b 0x165210 7 ⟨20,5,7,0x55a99929d62bd6ab15f36588ce0a101c01f,0x110c80fffd,0xa5a240,0xa63601,3,2,0xc0,0x1120010000,0x21345379154f7d0⟩ ⟨2,0x201093,2,0xe4⟩ [aE,aF] (by decide +kernel)
def dr:=F0 0xb5ad6b 0x165210 7 [aL] (by decide +kernel)
def aM:=F0 0xdef60 0x196521 7 [D] (by decide +kernel)
def ds:=R 0xad415 0x19520 7 0x339ce739ce739ce59972b31ccdf916480 q (by decide +kernel)
def ab:=F0 0xad6b5 0x195210 8 [ds] (by decide +kernel)
namespace n3
def c:=M 0x1ffffff 0x19765210 11 ⟨518,10,8,0x361c545458361c583658361c4c443258361c0a58361c58361c0a58361c584e46361c120a583658361c44322a5846361c58361c0a54445846361c583e362c1c0a583e362c1c0a085444545458361c58361c0a58361c58361c0a58361c583658361c584e46361c443c583658361c4c442a5846361c58361c583e361c583e362c1c583e362c1c7e5858367e583658368270583682584e4c363482825836825836348282583682581c588258331c82705859584f3736351d1c545882787055544d4c36241c82705859584f463736351d1c59584f463736351d1c1a54588255544d4c36241c8282365882787058361c58568270368268361c82684d4c44361c1a8270554d4c443c361c1a585882807058361c8258331c8270585882581c59584f3736351c5882685859584f463736351c59584f463736351c588255544c44362482823682787055544c365882787068583682683682684c36826844368270554c443c3658a282b4827876545958b4825459588382785958b48283827870595856838270595856b4a283827970373683827970554c373634838279554c44373634828058828180797859583e3736828179787068605958373634b49a838279705536838279704c36838279554c44362c58828180787059583e8281787068605958b5b4aaa27eb5b4a27e76b5b4aa766e82817870685958563e8281787068584e3eb4b2aaa29a665e7f,0x600021001180ce680f230f237f06728000027bc60f7efe30040202601e4c3c986ef9806e0602f0e0f7df045898320efcb8f2e0721eeff57fe1dff7feaff0265f9877bfdff92fc0f743bfa1dfeff5fc2dfcbf1def7f237d8edf1bfbf37effbfed7fefff37efdfebfdfe3efbeffbfdfd,0x206b5067aca18b3095cab6565ac253aa153aa6b4a48f9182224187f0f71dd39c714dd1ae34a670c89812e859caf1552904e49591e22a430810f41d2374698c51722b05189811c2143e8720d21842b04c0860e81882503604c05000,0x206c067fcfd9f73e67bcf59e73c677ced9d73a673ce59c73866fcdd1b63636b4d45a2b37654c6d842fb5e6bad6c2bf56aab151a985129e93325c49e90919a2042481cf91e23ac6ccc59802de5309b92320039c660b813417c18001,10,4,0x2cab2acab2acab2acab2acab2acab2acab2acab2ac7b0ebaacaada8699a36819d66596a4f92a3a8b22287613829ff7c1e476dd0729ba6c9a265d885c55a4f92142cf6388d32d49d23c7f1b8520d41e02c00,0x21002000020013200302000222020001112111121303003020123111211211213130104121142204121112302112112220012000022222122312113213202010321000220001111213211104002002213142204111301041123001120222311101200121002223113210232000030125411010440103302322442234134233143342243364372432263621422230434331421331423100513243364343342223263322200232321311122100475431653125422248421733035431310224320000,0x2a80c89bc4c814aa02226ecaa01226e932046e81461f6106dc61f5106d93204187d041b52a7c889b3187bc41b0187b841af187b441ae2a7ac89ac447d911f5187cd3200447c511ef447b841da187b0c9fc2276441d86e7f4c9fb2275d62011c80049d54d7f471ff1275131f71074931f74c7fd11ea767f5b9fb667a0a9e72a79889f91c7dc49d11074049f8327e8a9e43c78ca9e23277c89cf10739b9e03277889cd667d561f21c7c449cb0872935e0467d071f01272441c84c76c41c62c7cd99ee587ac71ea1a7a049c56679c61e64579c21c4467b471e91a79449c31070861e210700b1ec086fd31db4c7c111e976781b9de6679471db126f841bd12770c9dd2a790f1e32a789b9fe66785b9fc6677cc9fa2a77511f9447e0f1dc327dca9db6676579cf2a76089ce2a75889cc6675579cb22728a9d32271ca9d222719b9d76675179c52271199d118740b1da45744c9d62a74c89c12a74889c03c6fdb9cd6672579c32a72089c2666f861bd456f8c9cc2a71c89c12a71889c03c6fd11d13c6f911d03c6f511b7446d84196186d0c99b2265441946e670c99a2264d31b9446c911b0446bc61ad586e9359c1c6e449911c6e049904c6e111ab2a69c898e1063599a82a698898c666d961b31c6c869a41262999a31868915a30862519b51c6c469a11262041872c6d199af586b071ab1261421844d6a119ae1c6a8498310608b1ad4c6c511aa766a1b9a666684499f12678c9a52a681b99d666a5b99b6669cc9992a695d99c6e66999a42a68ca9a222660499732664a9a04466111973c67cf19e6e655798e2a650898d32648898b6e64d99915e62889892c658c9922a63c898666641798522610a98f22605b98c6662179832a61c89823262ca98622604c976765e5b975a05fdd97e6e5cca961223d5d97d6e5c8a960223d0c971325c1d97d765edb9692a57488ed765e9b9682a57088ec765ea81792a55888ea825dca955223a4a9532239de1782a54888e6765b1b964765a9b962a05d661722a4fc88df825b5e16b2a4f888de4e5c53170184f040dc765a8a93b2236de174705bca93a22369396e985a0a9362235e09657858ca93522358613310351d9622a4c888d37059ca93122349396698566414254484f1164c56111412245661606e559993f6e555993e3657891134c551113d2a4f049127645d3150444e089104e57cc94f2a4de615c6e54d99367755db952664d4d94d34530910f9852d3151444d0c94a6f52ca93312439b9484e56cd94e3451cc94624434890c4d520490b4c541112f3250c89094e568c94f2a4b9112d12421b93b664c9dd406e4e99931364acd12a2441d3139444c089066e4a0d92c3449cc9262441089034d4a04902124053138444bcc923223fcc9372a4b9112d123f951183c3f1d9174c539112c5847cf91e3646090fb6e52599293c4753148444a0d917243e9b9476649c88f94c519112624470f11a5648139454649490f8685118124223d939434648c9119583f4d8fc343ed7905983e9990d5e410c8f944430f1036f3e9110b3c408f10156451391146428f900343dcc8f64e44119093e3fda108603fa80f19038930c63c2d930f04438488b5983d1b8ea6637ddcef6e3a598de363b8d0c4242ce60c34c3a110dd32309bcc32a37048b26e30138f3322fc88b14e3c8c8e42a36260ec6e39d98d76e39998d63638c90af4c39510d52a35048ae3330048ad4e3acc8e42a341b8db6634ddce06e36998d23633cb0ce242ad30d94434488aa66330a8cb222a068ca1229d34cc12298c8d82a34160bd3e2f1b8c166334f0bb4c30110cc4c2fd10cb242e910ca242e4f0b75631538be4632580c85829178a94c2c4f0a8442b4f0a73c29958b44e2c118ac3e29768a2d2282a09ca0256608e441fcf04ca826e809498235107e3c12de09f7627950934c231308b2a1f08849562774899a825e80929821d10793c11aa096a02466086441e0f0454c214a8762210d58982a1d08842da23e808a9821110703c10280899820d106f3c0fd50884c208a86c220f0a86b220ed64675819558643e16a80626e1d5986d58199586154180f8583c15ddc624c1d1106c24159106b241549054781edc073681a9585c5416cf8513c141587a4e1c91869701c5a0682413d60384e0dcf82f980d5d848660f530343c0b53042440f0d033240b1dc35440ec902b240a958474e105183a680e598185e03df8237607dd81e6e06910163c035b81944054f00c44050f00b⟩ ⟨5,0x1a0040000300c0800000000000000000000e0014033800000005094000000000c0100c431802018022084200000308c000000000000080200000000000000052000000000188200000000000000000000000000000e001c070000000c0300c2300c0200c230000f1b8000000000012300000000200000000c00020000003734000000006d806600c0301ad60e4000fad10e3c1f44d0c200b00a1b04c028e71b1446098948d29080e70306c09cc139d0062d4909c273840160173609805cd84606f4a2687982ecb0a719a196ad0530b37b6659b6688c49f47631893b18c9def7a32f73b19b632ec,6,0xbe78a07de75b5d65544d244f38d2c81c61440c2040⟩
def cs:=factsOf [aK,dp,dq,dr,aM,ab]
lemma k0:c.B cs 0 256:=by decide +kernel
lemma k1:c.B cs 256 256:=by decide +kernel
lemma k2:c.B cs 512 6:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [aK,dp,dq,dr,aM,ab] (mb k0 (mb k1 k2)) (by decide +kernel)
end n3
def aN:=P n3.claim
def dt:=F0 0x1ffffff 0x197653210 11 [dh,aN] (by decide +kernel)
def du:=F0 0x1ffffff 0x1497653210 11 [da,dt] (by decide +kernel)
def dv:=R 0x39c07 0x137650 6 0x339ce73953c19cae01ce739ce72c88b39 i (by decide +kernel)
def ac:=F0 0x39ce7 0x1376510 7 [dv] (by decide +kernel)
def aO:=R 0x5ef7 0x1296510 7 0x339ce739ce5c92672c38b3959839ca8a0 ac (by decide +kernel)
def dw:=R 0xbdc17 0x1396520 7 0x339ce739ce5700e72c88b3974c99ca9e0 ac (by decide +kernel)
def dx:=R 0xbdee0 0x1396521 7 0x339ce739ce54f2e72c89f3974d39cae06 ac (by decide +kernel)
def dy:=R 0x5ad6 0x197610 6 0x339ce739584d9cb889ce739ce72c11f39 i (by decide +kernel)
def dz:=R 0x56b5 0x197510 6 0x339ce73951419cb924ce739ce72c38b39 i (by decide +kernel)
def E:=F0 0x5ef7 0x1976510 7 [dy,dz] (by decide +kernel)
def dA:=R 0x39ce7 0x1365210 7 0x339ce739ce739cc72c38a195982fca8a0 E (by decide +kernel)
def dB:=R 0xad6b5 0x1395210 7 0x339ce739ce739c9f2c8893974c85ca9e0 E (by decide +kernel)
def dC:=R 0xb5ad6 0x1396210 7 0x339ce739ce739c8b2c89c9974d21cae06 E (by decide +kernel)
def dD:=F1 0x9ce73 0x1396510 6 ⟨11,4,7,0xcaa5421f95107eedbaf,0x4b70f,0x5da0,0x5e64,3,2,0x18,0x149000,0x6a214aa484067⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def dE:=R 0xb82f7 0x1396510 6 0x339ce7399e7292473938a19c982fce4a0 dD (by decide +kernel)
def dF:=R 0x5c17 0x129650 5 0x339ce739110190e739ce739ce72c72b2b z (by decide +kernel)
def dG:=R 0x5ee0 0x129651 5 0x339ce7393a4d92e739ce739ce72c72f2a z (by decide +kernel)
def dH:=R 0xbdc00 0x139652 5 0x339ce7398c2797e739ce739ce72c5bb2a z (by decide +kernel)
def ad:=R 0x1ce7 0x1276510 5 0x339ce739ce739ce5995ab27c98b916420 p (by decide +kernel)
def dI:=R 0xb5ac0 0x1397621 5 0x339ce739ce739ce6199c72bcb99936527 p (by decide +kernel)
def aP:=F1 0xbdef7 0x13965210 9 ⟨79,7,8,0x10191c2c241c22364c4c32361c1b132a542a003658765458541c0a00765436354c362d320a09004c827e360a7e221c0a7e5e5e58541c54100a06b044221c670a08670a087e2a101c1a127f7e7d7b3f,0x20056a05504756955ea0d6f4bbd115b8bdddddf,0x9f856c5c4b403321140a00,0x9f968d80746452442e1e05,7,2,0x203966ad1161a14080,0x110001a51155c0596741b5c582984d2410904000,0x1a7084e109839302a488cd0796112802400481092451c42303443c8e39182a28044108a2110da1884206820cfc8a10e3b108014fc25f003d00780cf599d1e37367220d829c0835066644d87190531106820cca9c0831446044b4717032b065420ac2938328444a448870f08212a46207c18e831c2a34206018b8315⟩ ⟨6,0x14120540400000000150000000053c50d18c24c20c06400175800002491df1a284421b69800e24d38a31e7602cd31c30d2ce,13,0xfc064d6c6703765ca0f48763bf1df0ebc75c39f1cf0e3c71c24010005002000c004001f80de05f01f80bc03e00f01e80ac05201700a800c002000⟩ [aO,dA,dB,dC,dw,dx,dE,dF,dG,dH,T,ad,dI] (by decide +kernel)
def dJ:=R 0xbdc17 0x196520 8 0x339ce7398c27978824c8339ce72c5bb2a V (by decide +kernel)
def dK:=R 0xbdee0 0x196521 8 0x339ce7398be7981ca9c9b39ce72c53b2b V (by decide +kernel)
def dL:=R 0xb5ad6 0x196210 8 0x339ce7399e63983b2ccac9916429c9f26 ab (by decide +kernel)
def aQ:=R 0x29405 0x17520 4 0x339ce739ce739cc599c8b39ce72f56720 g (by decide +kernel)
def aR:=R 0x29400 0x152 3 0x339ce7398e7397e739ce739ce72cce72a x (by decide +kernel)
def dM:=F0 0x39c00 0x1652 4 [aR] (by decide +kernel)
def aS:=F1 0x39c07 0x16520 6 ⟨4,3,6,0xcca20f,0x1d,0x90,0x91,1,1,0x0,0x0,0x0⟩ ⟨2,0x42,2,0x34⟩ [dM,aQ] (by decide +kernel)
def dN:=R 0x39ce0 0x16521 6 0x339ce739ce62f8672c52f39ce739c9ca6 aS (by decide +kernel)
def aT:=R 0x39c07 0x1376520 5 0x320c8b21ce739cab2ccadf98e619ce739 b (by decide +kernel)
def aU:=R 0x318c0 0x17621 4 0x339ce739ce739cc599c9f39ce7305e726 g (by decide +kernel)
def dO:=F1 0x380e7 0x16510 4 ⟨1,1,4,0xf,0x1,0xc,0xd,1,1,0x0,0x0,0x0⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def dP:=R 0x31800 0x162 3 0x339ce7398e73986739ce739ce72cce72b x (by decide +kernel)
def dQ:=R 0x1806 0x1260 3 0x339ce739ce739c8b21ce739ce72ccaf39 a (by decide +kernel)
def dR:=R 0x14a0 0x1251 3 0x339ce739ce739c9f25ce739ce72ccab39 a (by decide +kernel)
def dS:=F1 0x39ce7 0x165210 8 ⟨51,6,8,0x32542a23074c563c3c445554332b1c1b120a3c807876704e47190a3634331c553658560806585756554f3e36352c1d1c1a121f,0x2002e04405086fd7bcf6f7ffd,0xcf4d9283c48480,0xcf8ed4e88e9481,6,3,0x2ca616db1c0,0x4900804848100a2024400000000ab703442400,0x43223c913222c822a32b517110c137112bc42e08acf312ab132d45b08b06eb0f2f3eb87171245bdf4da0f263378a9b339c7161240cdd1c54693777cf253470b1a24907141a498232a64fa22484698083c18e⟩ ⟨5,0x600000001a460982018090110008100600084218c04a057ae954ced11b947,9,0x47c5e2d0f130183b358a836082b9542e04198810680018080200⟩ [aS,dN,dQ,dR,aU,aR,aT,dO,dP] (by decide +kernel)
def aV:=R 0xb8017 0x19650 5 0x339ce7398c27978824c8339ce739ce739 W (by decide +kernel)
def aW:=R 0xb82e0 0x19651 5 0x339ce7398be7981ca9c9b39ce739ce739 W (by decide +kernel)
def dT:=R 0xa8015 0x19750 4 0x339ce7398e459ccf24ce739ce72fc8339 m (by decide +kernel)
def ae:=F0 0xa82b5 0x197510 5 [dT] (by decide +kernel)
def dU:=R 0xb02d6 0x197610 5 0x339ce7399e63986739ce49916429c9f26 ae (by decide +kernel)
def dV:=R 0x90252 0x19610 4 0x339ce7399a73926739ce606ce439ce739 o (by decide +kernel)
def dW:=F1 0xb82f7 0x196510 7 ⟨3,2,7,0x16271f,0xd,0x38,0x39,1,1,0x0,0x0,0x0⟩ ⟨2,0x6,5,0x7e00⟩ [aV,dU,ae,aW,dV] (by decide +kernel)
def aX:=F1 0xbdef7 0x1965210 10 ⟨11,4,6,0xa01c49c48671a4bf,0xcddd,0x5d60,0x5e61,2,1,0x8,0x288,0x6a1a464⟩ ⟨3,0x9165e129,9,0x63e5eb73393c7e1f⟩ [ab,dL,dS,dJ,dK,dW,aO,aV,aW] (by decide +kernel)
def dX:=R 0x1705ef7 0x1965210 10 0x339ce739c66d5a3b2c5a939398a4c8820 aX (by decide +kernel)
def dY:=F0 0x1ffffff 0x1498653210 11 [aP,dX] (by decide +kernel)
def dZ:=R 0x90240 0x1391 3 0x339ce739ce739c9b29ce739ce730ccf39 a (by decide +kernel)
def d0:=R 0x63 0x1150 3 0x339ce739ce739c9b25ce739ce721c8339 a (by decide +kernel)
def F:=F1 0x98273 0x19510 7 ⟨31,5,7,0xa954c541962a38f0e2234ddb3568cd6a94a8ce1b342c509101c00f,0x50003832aaffffd,0x3f811240,0x3fd6d881,4,2,0x8500,0x800001550900000,0x31e0dd1573190133184dc1160d4115⟩ ⟨4,0x2000203618480522325418721,4,0xad9872510⟩ [aH,aI,dZ,d0] (by decide +kernel)
def d1:=R 0x1300273 0x19510 7 0x339ce739c6735a6739ce539c98a4ce420 F (by decide +kernel)
def d2:=R 0x98273 0x19510 7 0x339ce7399e7307e739ce539c98a4ce420 F (by decide +kernel)
def d3:=F0 0x1398273 0x19510 7 [d2] (by decide +kernel)
def d4:=R 0x1398273 0x19610 7 0x338ce6959e72f86739ce499c8029ce4a6 d3 (by decide +kernel)
def d5:=R 0x6b5a0 0x18721 6 0x339ce7398bf3991cb9ca18ace5b9ce739 D (by decide +kernel)
def d6:=R 0x529400 0x147532 3 0x339ce739ce739ce68fcab368e599ce739 j (by decide +kernel)
def d7:=R 0x14a0 0x1271 3 0x339ce739ce739cab2cce739ce725c9f39 a (by decide +kernel)
def d8:=R 0x2520 0x1281 3 0x339ce739ce739cab2dce739ce725ca339 a (by decide +kernel)
def d9:=F1 0x1def7a0 0x198721 8 ⟨121,7,7,0x1c00cce3658d961c31119ab542954c54aa62a6c90e12202958a784151c0ea9b586cd199c6ed9aad4a70d9a322998add5664ccccaad48ad8c98ed9a676cd7a64d7af1b2c5490e0701126ab3868c8add9af3d88ad1a23202acd8b11eb66ad19ad5870d93242c509101c01f,0x1800021368081794a97e314080345f7fecb5bf3bdffafdd5f7ffffd,0xf3d8b79e8f71645b4e443830261a110900,0xf3f1e9e1d9cfc7bbb0a29583796f543901,7,4,0xe3c386fdba6d519711ebb7254180,0x10000000000000010000101000000000130061201113020111401111100111100211011302000010010000001001027955535801310003000000,0x37821e037721dcc6f99a0c692190e7535d0cf215c04630160c7331c4362118436055ac3e70d7c057999486631b8c6d55ad5e84794559015a26f31b0c6b31b8c6a65a035b89a5965899de66557435b4585e60479115f016915e3170c590d68c56455e23c65062b77ad1a43650163b149001a9adde9f58fcd3624bc526107039e00659bc466c4b310b80189ad229f886c93210759d5574d54a24b4523cd2553920b22d28920cbe30e05228b462477b14cb522c482b148401710a95d0551852020a11c4109c016⟩ ⟨6,0x400007400000000000000001000000000000000000180000011400876094ca44000085205801c00060800030000000001a0187980000000000180000030005000060008226cb14f6108d81d53807cd64259718b,8,0xda5cb93d3aaa890d1c180a08676653c1d0c440a727302220171385830703018006040200⟩ [d6,d5,b,U,O,d7,d8,e] (by decide +kernel)
def ea:=R 0x7bc0f 0x187520 7 0x339ce7398c32f9083900d8bca9b9ce739 aM (by decide +kernel)
def eb:=R 0x7380e 0x18720 6 0x339ce7398c33990839c8d8bce5b9ce739 D (by decide +kernel)
def ec:=F0 0x739ce 0x187210 7 [eb] (by decide +kernel)
def aY:=R 0x1c07 0x12750 4 0x339ce739ce739cad99cab39ce72116720 g (by decide +kernel)
def ed:=F1 0x39ce7 0x175210 7 ⟨12,4,7,0x6c90c8a451a23e6670d1f,0x3d0fd,0x65c0,0x6681,2,1,0xc,0x98,0x89e24aa8⟩ ⟨3,0x5802261d,4,0xf32810⟩ [aU,aY,aT,aQ] (by decide +kernel)
def ee:=R 0x5ad6b 0x185210 7 0x339ce739cc3327e43918326ca0b95e5aa aL (by decide +kernel)
def af:=R 0x701c07 0x1476520 5 0x320c8b21ce739cab2ccae99b66b9ce739 b (by decide +kernel)
def ef:=R 0xe0380e 0x1487620 5 0x339bdb35ce739ce5accaf2316439ce739 e (by decide +kernel)
def r:=F0 0xf03c0f 0x14876520 6 [af,ef] (by decide +kernel)
def aZ:=R 0x7bde0 0x13876521 6 0x339945f0ce739ce5ac52f39ce73941ca6 r (by decide +kernel)
def eg:=R 0x7380e 0x1387620 5 0x33994730ce739ce5accaf2316439ce739 e (by decide +kernel)
def a0:=R 0xe7 0x11750 4 0x339ce739ce739c98b9c9f39ce72106722 g (by decide +kernel)
def eh:=F0 0x1ef 0x118750 5 [a0] (by decide +kernel)
def ei:=R 0x2c0b 0x12850 4 0x339ce739ce739cadb9cab39ce7211e720 g (by decide +kernel)
def ej:=R 0x380e 0x12870 4 0x339ce739ce739cadacce739ce72118b39 A (by decide +kernel)
def ek:=F1 0x7bdef 0x1875210 9 ⟨62,6,7,0x2654edda6cc3955b2c386199c544481244cce070155bb65a952191629b2c64ac5669861e2b54203442088c8a111199d3868992221c03f,0x40004aef5811943c3fed377d5effd,0x7db53dbab3c50480,0x7dedb72d38eed181,6,4,0xcb1c5f656140,0x1000010000000000000008131005011111001002100000110472240010000,0x18f557adbc57da4e51f48b833b0ac40548b733a8ac005263415908b83de1ad014009d5661ac55906ae25ef2e0d5a2b515042712c08543a000e8901c6cd3449422b904c01b11f30caa780182120eb064401618f⟩ ⟨5,0xe03800e05a07c80e0003600000004c72385288ab2000002382e0d00d4790000157163518ab485,9,0xb8d76007f398c1dee3310bc44202b9492e1f0e86c26110831d1e0f060040400⟩ [ed,ec,ee,ea,eh,ei,eg,aZ,ej] (by decide +kernel)
def el:=F0 0xf7bdef 0x1875210 9 [ek] (by decide +kernel)
def em:=R 0xf7bdef 0x1876210 9 0x339bda95cca2f865ac52f231003941ca6 el (by decide +kernel)
namespace n4
def c:=M 0x1ffffff 0x19876210 11 ⟨622,10,8,0x181806361c0a1010101810442a2a2a06361c0d0022361f1c190a000606061c3c241c0a2232543210501c322a5466664c10764c10584e362c44584d2b0a3c10584e12002a0622102b5836282a06584636332c2b2a1c722a184a361c5444184418724c484a180658362f1c180636442a180655367e2a543c4c44186a442a6a2a584e361c666e40423c065836270a3c0658413624232211100a00584642361c373635312d291d1c0b0a5e463e362a553666461c447e5e543c56543e3d441858524e363236764c4c4c6e7a2a190a522206361c110700362c1c7a18511c7a7e545454365e7e66667e54565466663e3c365e4c365e7a98442a067e7e664d494f4b8258827877454419180a080706595847433f3b37362d2b29190b0a826b584d4946331c595857534f4e4b3736257f7b584e4a333257533736824d331c82785854588278747068604d4c361c7658369859584f4b4746433e2b2a1d1c0b0a583637361d1c9070684c82553659584f4b331d1c55360a58549076908876a8667876331c58463e331c331c5e4c3d3c331c37362d2924190b0a36ac327bb0907e66807e6867a8ac7c583682635882584698828298066866583e820a00a89866825958a8667876986668663d3c0098686658463e5846838269655958b48270b459584f4b463f331d1c82796855373659583f55549089777658365e4d4c37361d1c67665f5537362d250b0a665e553624063c331d1cb483821ce298aaa891890a827068676608595846838270696160190a82680701009998881c0a67660b0a0100d298189a9866660783827069b49a665f55373625240701009998911d1c12989018669889881911100b0a0098913c190b0a087f,0x4000000018038000a44400000454200f5f820495c400000204204080000542503380f5e678664edfeeeb1994cf64473319006767a1299edffbeffd7582c4c6f37a88940501184df76c400502104a455811762283c46db7ff7ffeff7fefef1eea07fe9a7ffedeb4efeea6edefb1bdfeb5b7a0101638e4ade5ad6db7c87d87ee5ff7eecfdfdffbf7ad6ddceefdbe7dfbbb7b7fefdd7fdfd,0x137641c4886106df73ba744e59c33786ded91a9342660c6984afb5e4ba5702d457cac95027f4ea9711e22842680cfc9f03d077ceb1cd3886dcd419a324620bd9722ca568a81432724b4889011e839c6e0ce1822d4560a212e2384287c0de18c2c84f0880ec1802603a04805000,0x13766b4ce98d2fa5b4ad94b2764ac8b9011e236c638b714e24c3e86308a0bc0a804fe9f8be77bcf55e6bc376eea9ceb8b6f2d79a8340662c998bb085d0b3d60aac542a5d46a814d69892c24e4868d515a1c41e7ccde1af3125b0a913724a470871001d6354600a00e615419801,10,4,0xadeb7adeb7adeb6acab2abea9a8ea3a829da769da6e96a428ca1e829fa7c9f27c9ea759d6739b65f92a408ba2984e047f1f87c1e275dca701b86d1b06ada266d8d619835fd7c5d97058d34444fa3b4d6330c12b4a5268922288119c410c01d03400,0x10000110110000000000000101100022000201101120000000000000002010011010000000000000000000000110002100101221010002001000121000020111110001111000002000000000000000000000000100010100012100000000001000010100021112211212323212515000305110004270511011100203622251170212101311110100011101111000410211234122210211502111211222101003103011001101002000200000211101011112200201121121212411121110000002001012100000200010001101300011310000132113232297d653b6522061427124221421021241232181500012143000211224222240002211202112230010221111010112201003113520064542254b75201006433413211521400240560421000,0x8a6d10984ca6710980ca662a98caa6c2a9ac626a069746269069711269069601a56069541a5900918626806951326410945126a189a042521093c62622a989125e2a940f25d10968aa523c97042584496caa57109584259109681a5322964f2561c93c2a4c229544a540a92c4a53109388a4a06934624c22938424d1092c424a1c9240247069184246189148a45229201a411091c02433c910f2422a900623f108a042271089c8a120663c89f80663841f766899520b227a1223c5482889e766894ca0710790ca061078d1239188d01a2e2a8e01a2d188cc6235068c11a223d83c71ff1278001a0068bcf60e3380c71fe1277c019f46884ce021c7f51624198802a1408778019e1887d3223198782a1308770019d1887019db1986c621a0a85c21da077c819d9006702a16087601df10675c019b06754019a067c0f1b732831b9ed107bdba066687841cf3680471fb1275045ee1073801994487441cd7681489cc4486c41d33d7b4b21c2a8688e0c0066089d210724d2042c8648dad1274445ec107200197327f041c066860c9fb106fcaa1710704b216236b00195507e912154484c0193327d911f6446b511ac4c7b8c9ed067c111f2467c4f9ef3d6a001a4327ad99a80669d11ec447ad11ea327a599e35e770a9cf2b750a9ce1c70829bf2a72db9e24c728f1da2a74c91db2276531d23e76029c12475ca9c72c78491d61974061c60a65091d50a650f1d13c740f1c92272071bc3c71c89c63c714a9be446ec89c42270c61bd3c704a9a9336c071ab00684c9ae1c6b045a80068c01a22269d11ad446b199a9666a179a7236a871a63c68c41a422688f1a322688f1a436684f1a322688f19d1966429932267061982466c29951266889973c658c9922265489943c6e81988226e489b80661c41b7226d81986226d429900862c1985106d089b3226a889a5065ec41a106678199d44624198a4461089822463089816663511893c6280180005f91184226088d8322604017f3c6108982245f08d8922605997d1058841610a32820c8625e8415e22574415c1056c28c90831889540631598d22254818c41053c18c3224dc18c16f5b9ad6d68571995b5f548cd4c1c4e4492000384cd4b1d5007138134b8491f013b800e05f4b5296c495ad195a44564f55133520c9471c4fc491c114ac411b0037dc1585f5415546364f8911a00378954f094a82119013b400dd6f4b44929003b119573f538f5011d4f4713c134a049181149c4117013ac00dc46558f5001245045251044c00db2c554954d233fc04ea003695533364bd9936544c9a13566404d930234901cfe003a59900464d110ff073f400e866514891044510f531244488d232243c1cfb003664143664f48909444f0f530073e800d75f3dc00e7903dc18f6904a199275f4901cf50039999265448999255e46071093c45d79164c438f11533444c90d1c35979143c44c70d62c3e428f3003944cf70039090f66741d99015f3f8d8fa2b3e08cf50a3c000e3664011506443fcf4fd0a3bc00e23d3f0f0e41239cf0e4663ad78e92239818e3443a8f0e806388f0dc1c35cf0db22368f108062cc8905062c889040a32c20b9062c488fc062e0f0f4062c088f3062bc88f2062b914cd223c420b6062b488ee0627c40ed0627840ec2239560cb1039198c91038440e00637660c68831028a20027cf8c30a284009e0028198b4062dc1cc0002ec00ba002f998ab3c29c28b45e2e178b70a2bc00a8012ac00a700299b8a55e2fc40ac5e2ad78be44290f0bd062a910a33d308f0bc072d418a93d2d0f0a79a26660989125888930a134204a222482c530a130204947254408f0b148284b08120888e0a144204606114f08a06108888806104f471131fc4879011a00062661c4947e071c00067662357c8737204d880251f49078231f08877071bc046600185988c5f2189074231e88873071b800604422cf485071b404650017c1c6b0019000633c1c87059121582850080f41838221c4284f080f018373c1c04855060ecf06a1015018366716c8869080e8183500139984f221a0182c6613c88672218c40625f0f178370b0c4282d000b2603c100ed98378911220400a0c0002b880fc40345f10d783e070e418336706488240b05028110804260193c08c64180a04c200f06038f01d0a048200c0602cf01c06020881b⟩ ⟨4,0x10000000000000000000000000000004100000000000010000001000000000130134032300000000000000003000001100001000040000000000000000000000000100003010300000000000001010000000303008323021013030011011105011701030133101001310170200000006344013703000013340701239a13000727000011113302131100031300004700405540074570013001717000000000300000000000100000003000010001130047020713000300000231013015077a357737b2a313173177337033779b173aa7173357bb5477771711300047000405571133571357003ab231aa00335727020073717777ba7a77777bb73aa57bbb77baabb72777a7bb7b7,4,0xfba876543210⟩
def cs:=factsOf [d4,d9,em,r]
lemma k0:c.B cs 0 256:=by decide +kernel
lemma k1:c.B cs 256 256:=by decide +kernel
lemma k2:c.B cs 512 110:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [d4,d9,em,r] (mb k0 (mb k1 k2)) (by decide +kernel)
end n4
def a1:=P n4.claim
def a2:=R 0x1ffffff 0x19875210 11 0x338bda959ca2f839ac52c831002941ca6 a1 (by decide +kernel)
def en:=F0 0x1ffffff 0x198753210 11 [d1,a2] (by decide +kernel)
def eo:=R 0x1ce7 0x12750 7 0x339ce739ce739ce43910326c9cb95e58a q (by decide +kernel)
def ep:=R 0x1ce7 0x17510 7 0x339ce739ce739ce43900b2bca999364a7 q (by decide +kernel)
def a3:=R 0x98273 0x13951 7 0x339ce7390672126739ce4b9c992fce613 F (by decide +kernel)
def eq:=R 0x7380e 0x138720 6 0x339ce7395b3396e739ce611ce64116723 l (by decide +kernel)
def er:=R 0x1300260 0x14951 4 0x339ce739327392e739ce6b8ce699ce739 o (by decide +kernel)
def es:=R 0x1a06b5a 0x14986210 7 0x338be735ce739cb9b9cac83ce42946726 h (by decide +kernel)
def a4:=F0 0x1b06f7b 0x149865210 8 [h,es] (by decide +kernel)
def et:=R 0x5ad6 0x1297610 5 0x326c9f29ce739caf2ccb83916499ce739 b (by decide +kernel)
def ag:=R 0x701ce0 0x1476521 5 0x326c9f25ce739caf2ccaab9b6699ce739 b (by decide +kernel)
def a5:=R 0x1505415 0x1497520 5 0x339ce739ce739ce699c5b2acb99906482 p (by decide +kernel)
def eu:=R 0x1605816 0x1497620 5 0x338cdb35ce739cbb2ccac9916439ce739 b (by decide +kernel)
def ev:=R 0x1605ac0 0x1497621 5 0x339ce739ce739ce6b9c5b2bcb99936527 p (by decide +kernel)
def ew:=R 0x5c17 0x1297650 4 0x339ce739ce739ce48110339ce73972d8a f (by decide +kernel)
def ex:=R 0x5ee0 0x1297651 4 0x339ce739ce739ce52539b39ce7397298b f (by decide +kernel)
def a6:=R 0x5014a5 0x1475210 4 0x339ce739ce739ce68550339ce739b1d82 f (by decide +kernel)
def a7:=R 0x6018c6 0x1476210 4 0x339ce739ce739ce6a159b39ce739b0987 f (by decide +kernel)
def ey:=R 0x1705c00 0x1497652 4 0x339ce739ce739ce6b4b6339ce7395a98e f (by decide +kernel)
namespace n5
def c:=M 0x1705ef7 0x149765210 8 ⟨515,10,8,0x546e667e227e7e1e540a22443c222b110a004c443c222b110a004c0a2254324c18543624544c544c1036244c545454183c362c1c3c4410362c1c3c44183c103600a0449844a098b06618662aa8b0404410a844b04022766e6e067676666610767e7e106e6e184418331c766e664d443d1c1a07004c6e661844446e5e1076664c6e064d3d231c070600444d332b1c0a5e4c6e6e18441876664c6e064d3d231c070600444d332b1c0a5e331c766e664d443d1c1a07004c6e661844446e5e104c7e7e225e5e5454107e18107e2a583e327632067e7e2a55543634190a547e5e22583e32762a107e5554362c1c1a7e2a547e5e10326666103c10584e3634766632662245443624190a086e2a06584e3634766645443624190a6632226e3c2a060654544c3c10584e3e19100a084c58562b0a442a2206eae2dad29890886e6a665e4c443c322a22a8a05e3c18a8985e3c2ab02a10a06e663c32776e6755453c363424190a08776755453634242219180a08553634a06e5e4432776755453634242219180a08776e6755453c363424190a08553634b04422670a08670a087e2a10b04c3c322a7f7e6758564e3e2b19180a087f7e6758564e3e2b2a190a0858564e98665e3c2a7f6f6e5856463e3c331c1a127f6f6e585646443e331c1a121c1a1282807868604d3c332a1c1a12fffefdfbf7f6f5f3efeeedebdfdedddbbfbebdbb7f776f5f3f,0x400000000000000480121600080041000225e1000112f080082000820031314206314840022729001ca4900060000db5b5b571b46d2cb632dfcbab8a5bfaf912d852dfd7c996fe5d5c4b112cb530badfae6175fb5c4b61e5b7f4a3cafdd1c4573faf2effffbefbbefff7ffbbefff7ffbbbbbbefff7ffbbefff7ffbbffdffffff,0x203bbf710da1a3b0d5e8b455ba8a4fa9c1312524828dd14a1941e7fcf71e43ae72cdf1ac334624bf96e2c8558a313925a4788a1011ee3a8708d919e3145e0b41562844c09010e1f4398690c015c278450780cc1582103004004000,0x203c037f4fc9f53e27b4f49e53c1770eb9d1b9a724e25c03776d2d81abb49680cdd97325638c4982afc5deb916e2cf588ae556aa4534a49432714c094120226424808f99da38a6d0d39973105c8ac94b266490868ff1ac27034019,9,3,0x145a1d0e8743a1d0e87419ecda6b33994c25f2a92c8e3f198b452271187c2208ff7d3dde8ee75391c0df6eb6d98c65ead94c9c49a30fe7834988bc56250fc7433140702c09000000000,0x104800000000000000000000000000000000000000000004104a00008900a20000000024000004000820000004004820924005020800000904124800a04100800104000000800120024000024121105020020120904a04040100000024104904904024120824904120820000020004020100069240440120909005200a211013ad1090443691001441011013691001443ad109044101104020221104aa4b010202a494092002110114ca2022814ca24224021348309a400000000000000000000,0x108088a021e808aa012a80112013c80111ff227f501ff107f041fb067f841fe407f489fc227ec19fa107e841f9007e111f9107e061f0107d819f7067d089f6067d419f2107d4c9f0107dc41f3067c461e8107b819ef067b089ee067b419ea107b4c9e8107bc41eb067a441e70079911e71079841e52279419e410790c9e00677c19e30678861e106770a9e12278c65de0a77441e22277131d91076041db0676861d52276c71d71a75841da2a75419d41075089d11074061d31074911d31074861cd12738a9cf0673089cd22730a9cb1872841c61071461c712720a9c90671041c544718a9c72271041c30670889c310709a9bb446d489af4c6d8c9b16670531bd5e6fd31bc446e8f1b86670179be226cc61b0446d089ae3c6dc41ad446e489b23c6b061a83c6ac89aa226a4f1a72a68cf1a62269489a42a68841a106681319f44678899c44674899b54660f19522634ad9722650498c0a624218844658f1930661db99a32638618a6e66489923c644418b3c64019862263d518522608617844610897f065ccc983185dc897e185e46175225f04981105ec417a325c931713c5c0a96e3c5bca96d545b089691857d116b22598195a325a8615e225946160185708963125a041621058551573c550894c2b55889531252c29480851d11553c54819466e564c94d18525b95822544f15010528f14f06514894e32511114322508414106500193f2a4f8413d064f1313b324e06137224e889393c4cc612d2b4c0652f184b02927084981925184acc934224c8612a184b81924244c4f1202a470ad1d2a46c65160a450211306448a91a32484891f18464611524478191132441110f3c438890c3c434890b54418f101323e8b1052440c89004c421b9072a41089023c3f460f9223f0f0fb063e150f3443c4c8e82c3c8a8f0243ad30f56e3d088ea223a420e7443b440e62a3b018e506390f0de2a35950e344388a8d53c38488dd3c38088dc3235ca8d418348f0db10344f8df2236820d02236460d33c36018cf⟩ ⟨6,0x1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a02ab6dab1b40aad02aaaaaad02db6d000000000000000040000000000000000000000000000000000001000000000000a40a6cb29c2c029b00a69a69b00b2cb000000000126dc00000000000000000000000f0000000000000000000000005000000000000000000000000000000000000000110000000000000000000000170000000000000000009249249009247e501f7c091f01f7df7c00000000000000000000000000000000000000000000000000008afae67a80229ab01e00000000000200800000000000000000000000000300400082eae67670209ab01d0000000000000000003926c000000001000000000000f0000150000000005400000000000000000004c00000110000000006000006000000000000008a08227637a101e74000000014930018a3401cb3804155804d865a,15,0x1d033518500e9065100210040006000a001207223240007e00c0013c020003700400060008000804021800e038005a0094012001a80250048006800e4012002a0044007c00e8017003600640098011001e003400380050012000c0008000⟩
def cs:=factsOf [ad,S,af,et,ag,a5,b,eu,ew,ex,a6,a7,ap,ey,ev]
lemma k0:c.B cs 0 256:=by decide +kernel
lemma k1:c.B cs 256 256:=by decide +kernel
lemma k2:c.B cs 512 3:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [ad,S,af,et,ag,a5,b,eu,ew,ex,a6,a7,ap,ey,ev] (mb k0 (mb k1 k2)) (by decide +kernel)
end n5
def G:=P n5.claim
def ah:=R 0x73800 0x1872 4 0x339ce7398c33996739ce58bce5b9ce739 Z (by decide +kernel)
def a8:=R 0xe03800 0x1872 4 0x339ce739b5739be739ce58bce5b9ce739 Z (by decide +kernel)
def ez:=R 0xb02c0 0x13971 4 0x339ce739ce739c9939c9f39ce7309e731 g (by decide +kernel)
def eA:=R 0x1ce0 0x12765 4 0x339ce73936579c9f2cce739ce725cab39 m (by decide +kernel)
def eB:=F0 0x3de0 0x12875 5 [eA] (by decide +kernel)
def eC:=R 0xe0380e 0x148720 6 0x339ce7395b3396e739ce6b6ce6e116723 l (by decide +kernel)
def ai:=R 0xbdef7 0x139765210 8 0x333cc60fce739cbb2c5a939398a4c8820 G (by decide +kernel)
namespace n6
def c:=M 0x1ffffff 0x1498753210 11 ⟨450,9,9,0xec4c2c1186c6e2c0d8381a261d89858231d8dc6e1e13030443b208f0584c24150a84811150763b208e0682c160b0823c1615058411e0d058051d8b00a501d8cc763317930581b0d10468301608c361a198b0361a2086c3448208d060228d8680a331d8ec5e54208f068301608c330e208e068502a1204454208f06830114661c052a0ec450e02940a03b2a0ec82382a1405e0817820984824120a848198cc5e03198bc5e3b1d8bc223b2a1509019240642a481b8546e71349c4d2412d1549a45208e09841389a4d2650c854e2651b854e269389946e4120968aa4d24904a84c209509841389946e5424104440e2a130902206168a24d160acb44d24914582b34994324c24104702c15830982c1599490481bcb0560e26120185a2a93492451546ce2651b92082381546ca81b369c4ca481b950903795488360e2a120445a2a9c4ca3738968aa4d228de1c712a0de1c6d240bc3c1534994d26524054e26524054e2652a130a84c26120185426130902f06020a8481788810542615090223b9c8d4662f194a048198a84c9245218a02a34994b4510ca49148628120662a131c4d2652d0dc32158a814e2693499491482090032158a814e265245207f37160562a05389a5248632940e265284dc369245218f465240cc4c71349946e19389a4ca481b8bc3c190aa4914863d596ca5dae94090331509a4c1187001ff,0x10000472000078000010008406a800000808104010e05170414f4b857ce86c0105dfc1ee17f011505fe0e874ff4f510420d46c0d160083a8ae08aa7721b5f8c37bdbabe7777df737eefe3b7dcfeef9af7f731d3f5d0f6f7b0d876fbedc7dfbefbfdff6ffdffb7beff7dff7fffd,0xe1752ccefbaf6a0a46839ce5b93a408b21e832017d1d6709a764d855d966571505153b4c52647110418fb3c0e5370cc308b32a498234831dc6e1905b14849100360b4240681102400,0xe1782deb72dab61d6750d133ccc328c8317c3b05be2f0ba2dfb5accb0eb8aaaa1a3a7c9be6694e438ce28851ff7bde6765cd6fdb66a59c63d7e5ad524bd123c4d62fca726c7f11401,10,4,0x32acab2ac9f21c7719c5b13c3309c1704bf6f9bc6e7b9ee2b56c8af6afaa699a2a809c65f93e3d8d62284dff7c9de71dbd6cda5669915c1594e527440ec320ab21c751603005400,0x11010011101111111000000101011110100000011100010111111111000000000210101000000111111010100101115000110122212000000000011101001110143212122121200122222322220120022100123132131133131121102130222200333222222331203331332522103111111024222232212111171222017421322110322313333234261232002121211121112211223120230102301002231565544222244352145533435200125356310008579135560409913374040574523874552240311344522446220022bad2350094483703000,0xc6dc89bb156e831c133704edc11570489c03370065bf336f8cdbe0c6f4cdbd22700edbd376f015bc3b6f4cdbc336e8cdb9336e0cdba336e4cdb8006bccdba336e4cdb8376ec55b9226e089b5156dccdb50c6d889b7196d0cdb3336cc31b1336d8edb6226d889b53b6c8ddb1376c0cdb215ec847c10e6c415b0006b8cdb1336c055b61170031b52f6fc89b4116f831b3156c845bc0c6c021af1e6bc79af116bc0dae1e6b899ae086b8dd45266ac79a0155a931451e67c5569116182168226b5213b03500cdad484e80d3f484e40d3e0c6b12137034f455ac2259c65462261531a822610cd8122598ddab1559455800c590457f0858d31a8225f85562155f43161155e801364c6a089792269465a14c69d31a70c69931a51569151a50c68c31a22269d31a12269151a12269855a315689319b1966455944c658999a1564cdda03367c31924864521915466d31960c64033950c638158a05625519b4c668318d0562015875466531964c655519533638398b3b639519448640898d4863c558c3362831883361c55893b628cd8744678cd5e2a51131431e674555d4c50c799c1557131752260d3174336092181155c921712260121712f618797f035c13175225f0316e4c5d0cd7b0c5b531854c6143173335e80f3c004d4cd7a2fcec01344c611217e0c5e5217d4c60d217c0c5e13182485ec31772feb4013322e14897a1ee9c156b004c93175225e13174335dccd732fce87ba6004c5216f485b9216d485b0cd6b335ad216615558dd6a335a489650c55521542259121542f5a079630354ccd600c545415b2257c31504c59c555a5459c31590c560bf39004c121624858521604857c8b671ee946d5b0cd5c314d0551c012f0c52d315b15525315733569515733564cd58335349b4e1ee906d490e5200f38004b8ed4d2fcdc7ba3004b521522253121512feb07ba2004b121501552d214f15528cd473b51d41aa44660cd76266a479974c518895a54518897315564555837518bd952255d1193335c88956375147992155547991155c43154115c0215354508896f1554941411e63c556c0c53d3142225389b421ee84798e155343941004ac554c1e630314a4c504798b155207940114f8793f114f4893c224ec5539334f0cd3b0c4e91140444fc5538334e43137444f9113d224e0893a154dc798a1551c79891e6207987155accd36114d4cd36114d02130114cc452f0c4accd321e4d4cd321e4d00d311e4cccd2f084b8ed2f1e4c00d2d034b08936114c8cd2b114b8ed2b114c4212d084b1951a5d40520e43331c98a1504a9312937464bd002231864a06527cdd182f3fc88e315315949f444a0bcfe2238854c43345c78e11130c309e65244cd262248c20962248865206523c20956522c20944c49ccd256521ccd242248420936947cccc02a47498a569470ed1e33379c51f69470ccdd222fc64a4222f864a33337131142236c229200209311444a4488da152f400816946d95163336488bc1944d95152236054bb44c9c88d500201a51233430a90826419a5073b444cd1071449a5073343c890b19414890a19410cd0e3343489094c3f064f915bd854f3053b930f8263ec14ed543f130f80cbd430f2053b1c5036940994fd373e864f7153c432f40c3c014eb053a8df1f2fc48bcfc222e066a2192683886001fcdf1e2fc44bcfb0e214007e4c350cede3336cbf1008a4014ca001f530d444a3ccedd33368bf0f0cb4430cf05324007c15341132603a38007b6939994e03335c64d315335a4e56537d20d61934854cc44c94cedc33354bf0e05320007a44c90bf0d03a3400794c2e0cec02fc30b0b615ad454b108a3014aa001e150b844a2ccebf332f4bf0b0cad030b0052a40077152cd132303a2800766530920ba152b9132233af8bf0a0cac830ad052a0007565304ccb9262dc54ac44c84bf0903a24007437c74bf082f3e43884001ccdf1c37450bf072f3e088d40e20c00726928930a5443d8ccb57128930a4443d4ccd1222d0ccd0222cd30a3443d088b24c268ee9b2fc18bcf3222c46c9708a2000715426912872fc14bcf22233c54b0001c1949d37264ccce222bd13202fc10bcf0152b4006f65270bcef2626088cb152accc8c2622130923324130913323c888b1921d749633238888a5d25574945d24ccc8d2222530862f3b888aa1921130832f3b498852232950864c20cbcec2232454a92f3ac54a82f3a888c84c1fc7878191cc54714c1c8cc82261f8787d541fd307233204787c111dc30701e1ec4476111d4306f33200787a1e1e44474691213263449651051330f0a832268c0982c1189c381f00069a4314c989305e4496110503b11ccc4611898381e00065c448690c576254c985305d4495d104f33114883b198bc642b0e074001886094442448110cc3a260b976693310c88390888c00175d9a1326044959104d220dc662d190a4381c0005976674495422220005576664495022210005176654c97d305a4494d104c33100381b0004d744b480fccc355d991125244128cc3e220d02220000491049330f48833⟩ ⟨7,0xb00000000000000000000010004001400000000058000080000600000000050000004000040000000c0000000c00082c2080014c041868008160000b300040000005800000000001c000001400b00000000000000141400000006800a0078000ec005002840000280000004000000000000000050000285000028000204001600500002800b148cc99001c4081014c1f002c58a1428000140000b1c2c58b060000010201af680e3310064ca38058014000c0030600100001058410200041890c244c702a4122de9b102cca4240000b00000000e0000000340183088f05002c012000050a002a11300a550078000000a20c9946282881020505144453b0a04001002c58a140000a140000b16182850a0028000000050a002800a140050000005001c408102058e142870b3294ca34aa100548f858e1c2c50a1c2e237640dabf4a501b06898ea44c245bd4a4404342916a9580052b011989932951c12e28abc1c38701162850b0c143060a000050a0028500162b966392a81ce1b275cfd2951c182ba,17,0x3c8ecbd765a3b4a7da516c2836101b719fa8cfd42762001100013efc877e4b3f219f93c7c963e431f277f929fc84fe4e1b250da17fd03fe855f422fa117500a003bf06dd806ec0250012000840040009fe02ff013f803f419f600fb003d801e800500020022f8017c083e001f022e8116c0836001b022c8006000a00090000800020018000400040820040002008004000080200000000⟩
def cs:=factsOf [eq,a4,G,aY,a0,ah,er,F,a8,eo,a3,ep,ai,eC,eB,ez,en]
lemma k0:c.B cs 0 256:=by decide +kernel
lemma k1:c.B cs 256 194:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [eq,a4,G,aY,a0,ah,er,F,a8,eo,a3,ep,ai,eC,eB,ez,en] (mb k0 k1) (by decide +kernel)
end n6
def a9:=P n6.claim
def eD:=R 0x1ffffff 0x1498763210 11 0x338bda959ca2f839ac52c831002941ca6 a9 (by decide +kernel)
def eE:=R 0xbdef7 0x13976510 9 0x339ce7399e5c92472c38a195982fca8a0 aP (by decide +kernel)
def ba:=R 0xd035a 0x198610 6 0x339ce7399a73926739ce606ce43246723 l (by decide +kernel)
def H:=R 0xc8339 0x198510 6 0x339ce739993394e739ce5e0ce4b21e728 l (by decide +kernel)
def eF:=F0 0xd837b 0x1986510 7 [ba,H] (by decide +kernel)
def eG:=R 0xc0318 0x19810 4 0x339ce739ce739ccd24ce739ce73240f39 A (by decide +kernel)
def eH:=R 0xe001c 0x19870 4 0x339ce7398e459ccf24ce739ce732c8f39 m (by decide +kernel)
def eI:=R 0xe0380 0x19871 4 0x339ce7398e4f9ccf29ce739ce732ca339 m (by decide +kernel)
def bb:=F1 0xe83bd 0x1987510 7 ⟨3,2,7,0x162737,0xd,0x38,0x39,1,1,0x0,0x0,0x0⟩ ⟨2,0x6,5,0x3d00⟩ [eH,eI,ae,eG,H] (by decide +kernel)
def eJ:=R 0xf03de 0x1987610 7 0x339ce7399ca3986739ce4831642941f26 bb (by decide +kernel)
def eK:=F0 0xf83ff 0x19876510 8 [eF,eJ] (by decide +kernel)
def eL:=R 0xe039ce 0x14876210 6 0x339bdb35ce739ce5accaf231643941f26 t (by decide +kernel)
def eM:=R 0xf03de0 0x14876521 6 0x339bda95ce739ce5ac52f39ce73941ca6 r (by decide +kernel)
def eN:=R 0x3de0 0x1287651 4 0x339ce739ce739ce5ac52f39ce73941ca6 f (by decide +kernel)
namespace n7
def c:=M 0xf03def 0x148765210 8 ⟨376,9,8,0x343c225444002b190a0054002b190a00442219110a00444c22362c1c2a362c1c2219110a00563d3c23564c104c10183c2aa098b018b05e2aa8664410a8664422066e067610661076106e187e187e58566e446e5e103d0706004d3d331c0706000a5e6e187e187e3d0706004d3d331c0706000a5e58566e446e5e10444422663d005e663d005e331c2b100a766e766e6e44764422584e76554c3d3634004c765e584e6e55443d362c00446e5e331c2b100a8098106766453c104c676645553624190a082a06553624190a3c2a06580658563e0a584e3e0a085e06eae2dad29890886e665e4c443c322a22a8a05e3c18a8985e3c2ab02a10b0a05e3c326e67190a08673c2219180a087eb0a0664432673c2219180a086e67190a087e6e665e442267453c0a0867453c0a082a10a8a06e665e44227667453c0a086e67453c0a082a1099986f665e4d3c332a3c331c1a1244331c1a126f6e1c1a126f665e1c1a12fffefdfbf7f6f5f3efeeedebdfdedddbbfbebdbb7f776f5f3f,0x100000c000100880f01080f0022001e025070807080f023884411000005b6e9d68b45a236b2b9efe486d3dfc965705964b2dc6add97eb65fadb949f5df8af87227be37fffbefbbefbfafbfbebefbedfdfbf6ffbefbefdffffff,0xbc68a9c2468b210781d571db569196635795c1605393e4bd224610c400f1398d9318bd2c4a927c95230831e06f1945b144480f8350ac220601002000,0x2f1bc2e8b82d8b42c7afeb7ab6a5a7292a1a7d9d26897a5692a3f8ce2886e12815fb7c9ea785cb6f1af679865d561549434c91a408ef358ca2987a13419,8,3,0xc4c4c4c4c4c3c2c2bebebbb9b4b2afaba8a5a09b9895908b8683828279706a645c534b3f39342b231b12080500000000,0x2002000000000002402400000000082010480002090020010400082400800412090000000490490092412010402012010402012414012400492010082010080000000000912884422110480890102110134406024804404c049068801004300860104368022200888020869104041140a240008042400000000000000000000,0x6bb885dc1aec0d7510bb085d462e8457406b99e5cd12e60d7106b8035bc42e40d6e18b6955b41ad60d6a06b4885b01ad00d673cb3a259c1acc216606b28358c42c80d6210b00c584aac20d5f2ab00857cf2bc215d00ada657042b6795a10ac8055d12b0215706ab0355042aa0d5322a90c53842a20d5010a79154442a0454f22a6835308a98454b06a5115299a88bd424c9f994ed328c9945229f0c4e8f282453d189caf5217a8e7940109c335251286453c189a114d8f26e45352a98114c8f266453106979e4b0ca54792e3c96914ad164e15260892b749c1a480d233c91114741a2c7921228d114804232451f108c2244cca228915448a15448f220450b06821e43c8a10450e108391434420c8b010a80043fdba020cfe067e953f041f620fa447c9e3e019ec44f7447a9e3d019e444f30677263b111d444e64c759e3a4a9d054e7107288390adc244df0a6d04364f1bc0cd8226d95b5489a614ce08669e348199844cf066437314f18654bd22610c2f0f18254bb2260192f8f18844bf3c5b8c2d0896c78b50659842b5115e20ac2a57032ac1952109f44529e28579400c9e⟩ ⟨6,0x24000000000180000000000000022000000000180000000000000000000aaa02a9a6026000006000000000000000c40ab1c80031000a80bc09afc0002f00098000001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024000000094700e0004c000000002320024000e00000050000000002ab40a809a902640a00000000000202ab00a83026a009995c000000000000074000001e00000000400002eae702a9800000002cf4c031151c35254161a6c17e0845,13,0x48220009044000c0051a24c1160800a1a14c08e040080e403045820c1780ba05b02a012808003f01b80d405e02b010807a03b01b80b4056029013808c03a01b00b8054026009002800407c03c0130068004000⟩
def cs:=factsOf [ad,aB,t,eL,r,eM,p,af,f,eN,ag,a6,a7]
lemma k0:c.B cs 0 256:=by decide +kernel
lemma k1:c.B cs 256 120:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [ad,aB,t,eL,r,eM,p,af,f,eN,ag,a6,a7] (mb k0 k1) (by decide +kernel)
end n7
def aj:=P n7.claim
def bc:=R 0x7bdef 0x138765210 8 0x3399460fce739ce5ac5ab28398b918820 aj (by decide +kernel)
def bd:=R 0xf781e 0x13987620 7 0x32b0e730ce739cb899ccda3ce64c16731 h (by decide +kernel)
def eO:=R 0x7bc0f 0x13876520 6 0x3399460fce739ce5ac5ab39ce73918820 r (by decide +kernel)
def eP:=R 0x1a0035a 0x1498610 5 0x33908f24ce739ce6b7ce32646539ce739 e (by decide +kernel)
def eQ:=F0 0x1b0037b 0x14986510 6 [N,eP] (by decide +kernel)
def be:=R 0xd837b 0x13986510 6 0x3339660fce739ce739ce528c98a41e420 eQ (by decide +kernel)
def eR:=R 0xdec1b 0x13986520 6 0x33984e4fce739ce42418339ce7395b9aa r (by decide +kernel)
def eS:=R 0xdef60 0x13986521 6 0x3397ce50ce739ce4a941b39ce739539ab r (by decide +kernel)
namespace n8
def c:=M 0xfffff 0x198765210 10 ⟨252,8,8,0x2a2210361c2a2210361c444c4c444c4c4c4c3634362b190a584e36364c58463e2a36331c3624190a362b190a584e36364c58463e2a36331c3624190a6e82706855363476887682706855362c76887655362c58565536343c58565859584f463f331c55365890765e4c676655363c331c584682706007676658553659584f463f331c5890765e4c6766553682706007676658463c331c583e583eb4a29a8280907f58563e907f584e3e10663c106683827069665f5536252407009998126698881910838270614466553625249998441a988819106622595858563e584e3e10ca98665e3c2a98913c190a089889441107006e665e3c2afff7efdfbf7f,0x200d801006c0044844841603ce84f4c780003ce93d3001e008fc5bf16edd627f69b7b86e989bfa6c79d36e18c76fbf75e7fbaf7afbdedbba7efdfadbf,0x1f9ea6ab1b7bb553a7f2989421f4ea70b518cb5552711e7d399a4ba54248fc6a290f0501400,0x1f9fa7b3c9dbe7f1b79b2d46772788bc5a2b954a1cd25120873d5c0cc5e2952684339184c06,8,3,0xe7e7e7e1ddd9d4d1ccc5bfb7a6a29e9686838078695f494135221c1c15050100,0x44124024120000044124024120000204201040840208804900124c68564a04100904920000124c68568104024000024120009a48c48989104029b50e80009024909b4668024012410000000122028c2222640000200000,0x18fb06fa06f910f82afb10f72af822fa24f922f718f606f506f410f32af610f22af322f524f422f218f110ee44f132f022ef66f022ea5eef32ea44ee2aed22ec66ed22eb5eec2aeb2aeb06e906e832ea10e910e810e766e733e31ce012de00d744e632e210dd08dc00d646e53dd911df10db00d52ce423d800d466d944d844e122da66df3cdb66d944d83cd522d410d706d618d366c544c466d333cf1ccc12ca00c344d232ce10c908c800c246d13dc511cb10c700c12cd023c400c044cd22c666cb3cc766c544c410c306c23cc122c044be3cb56ebf2abd22b42abc22b322a918a322a818a224b790bb54b83cb622a766ba22a690b93ca54ca524ae90b24caf3cad10ac66b110ab90b03caa44aa06a410a498a122a0229f0a8b0889109d0a8a0888229c06873d9113961294008e6691669b5f99239522930790008d449a3d98078f008c3c92068522910684108e5e846684888698832a802a7f0770006a187d076f00692a7c066e66733d73137812760068667b5f822377227507720067447a3d81077100664474066c2a73066b5e6b666b886d1068445c3c572251184e22503c52224f674022490a3e083d98403c48063c3c43063a22425f2e2a34072b0027982e062a5f35072d00260628221d⟩ ⟨6,0x40000000000000000000900000000000000000000000000000880000000000001000030000000040000e0000000000004000000e0400011802c2e5300000503d94278000a0000000000000af000001100482c4c0030358c2680000000002b0000a000000000040001008030000200e0000a38a44e054602f1be9417e24a0a1016aad02904d5c27f4c8d0f609c2409ee02644a00a1f3dc7eff3cf38a29145977c556ad183442844acfb3cf45944a38f,12,0x29b29e28621f21b21a20220019b19d18511f11b1191011008c68ad4ce4a50df0c70d60bf0a70b509a08209908184782f80f80744f42740f40707f06606505f05705e04e04403f03702f03b03d02d02401f01700f01b01e00201d001004008000⟩
def cs:=factsOf [bd,n,ai,eK,bc,ba,H,be,eR,eS,eO,aZ]
lemma k0:c.B cs 0 252:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [bd,n,ai,eK,bc,ba,H,be,eR,eS,eO,aZ] (k0) (by decide +kernel)
end n8
def bf:=P n8.claim
def eT:=R 0x1f07fff 0x198765210 10 0x339ce739c5ed5a39ac5a928398a418820 bf (by decide +kernel)
def eU:=R 0x2d6b 0x12651 7 0x339ce739ce739ce5b952f23c8039464a6 q (by decide +kernel)
def eV:=R 0x1ce7 0x12651 7 0x339ce739ce739ce59952f22c80393e4a6 q (by decide +kernel)
def eW:=R 0xd0340 0x13861 4 0x339ce739ce739cce50ce739ce72941b39 A (by decide +kernel)
def eX:=R 0xc0300 0x138 3 0x339ce7399e732ce739ce539ca339ce739 C (by decide +kernel)
def eY:=R 0x6300 0x1298 3 0x339ce739ce739ca32dce739ce729cbb39 a (by decide +kernel)
def eZ:=F1 0xd6b40 0x13862 7 ⟨37,6,6,0x10419d2c91c036648dac71291c6d3289036d6592371b6992881c600f,0x10402761c38afcfffd,0x25b1404c480,0x25c576bd101,5,2,0x1282400,0x4401040790b4150000,0x1a44241a342329e8e14621e0ae121f01dd1941489b61819319519119691a⟩ ⟨4,0x624611620857039985a5a,4,0xf75b3e4a820⟩ [eY,eW,eX,C] (by decide +kernel)
def e0:=R 0xe701c 0x13872 7 0x339ce7397372ccce598e483c8b39ce739 eZ (by decide +kernel)
def e1:=R 0x1ce7 0x12761 7 0x339ce739ce739ce4b939b20c88395658b q (by decide +kernel)
def e2:=R 0xd681a 0x139862 6 0x339ce7391b73996739ce42bce60476733 l (by decide +kernel)
def e3:=R 0x300063 0x14651 4 0x339ce73901739a6739ce426ce6b9ce739 o (by decide +kernel)
def e4:=R 0xef41d 0x1398752 7 0x339ce739ce739c8f24102599c5edcb98a E (by decide +kernel)
def e5:=F0 0xf7bdef 0x148765320 9 [aj] (by decide +kernel)
def e6:=R 0xf7bdef 0x148765321 9 0x339bda95cca2f865ac52f231003941ca6 e5 (by decide +kernel)
def e7:=R 0x88231 0x13951 4 0x339ce73903f392e739ce493ce539ce739 o (by decide +kernel)
def e8:=R 0x1906419 0x149852 6 0x339ce73905159c8eedce739ce724c3b39 i (by decide +kernel)
namespace n9
def c:=M 0x1ffffff 0x1498765321 11 ⟨447,9,9,0x198dc6e08150981833040984c151b8fc763b198fc7611041409841200b0a04c2202098411e0b0a050261408811281308811280dc66151f8ec663f1d864884422104803c1c0d0601b0d05800192208898151d8ec663f1d820980826104784426110104c22104803c1c0d0600026110984419940a04c280547e3b1d8dc5e41200c0985008820a04c26140881128140984422098b0542a130b0542812088220a9b4d24120968b255289349245208882a6d34984ba220a940826d349845e1526104da61111b4d26111054226d34984ba2f111409844088204415369a4b4592a9449a49228b0562730974546130910c24408910582b13814c25d22110b459229b4d2610a9a4b4592a9449a4922854d2612e854d2612e8549861221a4c2440a844880534984ba441793088082d154da61111b4da69308882a6d349b4c2222d164aa51269248a0528014d26d34984da6930888da50261105e220a9b4d26111054c26d349842a69369848822369a4c244179dcec72371a8cc622f0dc4c8e45208fc37131b4d2612ed685f220f454230881c011c8a411f86e26309768941200f03d1184420070036a39148224098d2612ed125f1508c221003801a51c82308dd1c8a411846e26111b4c2220723914823f1849037369a4c2220aa3914823d1849037198983c0847229047eb0d7491441b8ce5e26114562a0c82811ff,0x1002100022440000110a000080040000015b01ab83d7085707a141136204affc424090b614564757f06c4105051567402180a08743a8adb81aabfd9fb7dbbf7ef86affcc56efbae1e9fd7bd6fb7dd8e87d5cff683bd0a1efabaf7c7fb7efffbf7ffafbffaf7f7bfbeffeffffd,0x37fcdadab1eb8a96929da6a94e3e8b221819f174dbc6b19b641855ed7059d5a53d424d92b47112420fd3cce235ccd2f4ab28495224801d86e1945c148490fc360b0230681102400,0x37fddf6fd9f5ed5b4cd1339cc328c7f14c3304beef2baae2b5acaae6aca7e90a1a799925993e428d21f84e097fdf0791d973dc36d5a4659725593f499093b4db310b42808210801,10,4,0xd8761d7b59d5350d334ad1741cfb3cceb32cc32dc5b05bfae9b5ec3aeab1a8696a3e879de659564e922368920e809f5795dc71da05bd534d91f420e5340b22547f1943604400,0x1011000112010002101101010100111001100001100001001011111001010000011010002000000000101121120100001001001101000033343342231233110230100232334222612231151332213100323001112002223133121112131202020001211200022222313124121123412221152023010012200011022241412401332412343232310112322412121111324211211022201112004675555455558444879552716201045753484323201001093462379431610000857344472333230455733322351244713230300bae96151a41953243000,0xddbc2f6f021be2f6f0bdbe376f0cdbe116f879b2036f421bd2f6f4ddbd2f6f0ddbc116f00dbb036e879b92f6e40db8266e879b90c6e0bdb80c6cc79be036d80db51e6d0bdb4036dcbdb7336dc79b7226d479b41e6c821b71e6f479bb116d845ba086d479b9086d099b91e6f021b22f6c8ddb21e6c8bd8f1e5dc3155446c4798e0c55079b0115d8315344634cd521e6bc45751e6b8458c085d0bdad1e62c457348548bd8a1e6b045723f6c40d5144540ed8d44540fdad3b628bd4a2f52445712f52055590c560bd47115c0315748695219d3b6c4bdad376c0cdaf2f6b0cdae50695319d50648bd4a1e6acbd491e6a921a9446900d96486a045a30365541a94c6a111941168941a44465111ab1164d11aa11684bf921ed2047a908e700f9b0064541a54864879a44868079a35064931a01e68845931e6847b4711ea023a003e6801904c675219c2f514219950670bd4403660bd430365d219b11665219a5066d319a08660219748648bd411e658bd401e65541922f4fc79941e64cbd912f640dd9133641414b2f6acbdaa115bd214b2f6a4bda8155e0456e08614ed8e2f62c0d8433634bd8a0360c0d82336300d81446011180035fc6589035f80d7d445e821880361d117a48624217b2f6200d862f61c2186445fd117e195ed117d445f0bd7a1e4f911a71953d11a60c53951a603535214b2f69121782f68d414b4c5e0bda22f684bda0225e0454608594bd7303590dd76335d4bd720358c0d62335d00d614458111602f5c4796f485c0216a03579317044574216b035a5115d445c40d68485b80d5c4c5b9115b4456d116f1edc0476e08d180f6700568bd6b0359921672f5a931672f5a421662f5a1115f2f578795c2f574795b2f568cd5a4467c796d1e678456c48564bd4550564bd441e620456b2f50ccd592f67031560350921584855c456a5056131571e61c4569115a0cd582f66c55563355cbd9a1159d21562f66541562f660798611598bd972f61479653b55079841159111833754ccd521158d11622f54445821160421612f54045800858141834c589314c115f0215f05531214c2f504bd4011578bd3f1e5e8455d4852cbd962f654455c5052cbd941e4f8455b2f64cbd922252c79911e640215a444fd113e2f528bd494852045450350521470350141484c51d113f08511114a0850d1149444f8cd481150921464c518cd471551921422f51541422f510bd432f504bd402f4fc793e5d4b510fc2f36054a65d4b1513c484e0bcfb1e35c30a55d3e9413b4c4e921372f4ac78d60c29174d5444d8bd2a1e3e430a34c4e4bd291e3e044d40c28984a1444d4bd281e3dc44d36128511342f49c78f611349c52c6d3e9a4d503281b494484cd1125334000c8f484c91124333fc78d10323995314423488b4152c0309b654c1108c1e34054af0c269b531694c184994422cbcf21e33c54b30c2b9849944244bcf11e33985334422854b20c2b585324422478cd0c2b1211d44c6cbe8d1ec8c471408c440f0b0041521162fa307b2211c68231003c28010450475311644c24be8b1ec84471908c4c0f0f0040db51b6142510912f4800d086d4bda52e61498891c1545479180341d13252fa287b1f11c18231203c3801022241913242fa247b1e11c5c0f0d00405108008431107b653f984dd4448c3098653f511222237078cc0c25db4fe693f5849644484bc882236c78cb6d375849644480bc901e32985004447c8895613fd111e2236878c944b90bef21ea2046ef08bb80eec033a400e16139110f12f2400ce3113b420eb0338984f5083a184f42a3c020e7613cc20e6083a8bc7a48a50cf312f4748afe15ac432ab0c27814930421d94944446cccdd65365111a3337078866d251a4d944464ccdb2f3bc78854446088954445cccda1e21120c82fb407acc11a1822c503af800b94c32112bd2fb3c7acb11a1422c703b100cc0002e184bd44338bcca032f044c60830c0cbb032e912d12fb347ac911a100ec2002dc20c133cc0bd1622bf456d91132032aa052481083652c520b44445054a903209b4b1482cd11132f3b878c70c2a00c8144200bced1e31920b24444830a7031fd94ab482c11111222a594aa482bd11101e315b4ab692a920ae4443cbcec1e31054a82f3ac78c3482b5110e1529d20ac4443478c244430bcea1e305209e0e271409e1e3a444c06127c78e51527444bf65251209b4442ccc98031f9209a44428cc971e2f80c7d6d251209944424cc962f39078bd031f111082f38c78bc441ecbce21e2ed11072f1e878ba44418cc954824cbd0548248bd04112e540934c248bd031e38444b82f408bd01112dd9487482347882081f99483482308886081f5b4876920d747c4822ccc88222144481611f17491112000c7b5d2400c7a5d23d208a111fd748e482248884651298649489bd1069339708a38158d0542d0c8a41422040759439489b910683396c8a481e11056330c8a0142104071b44a690e58627489b5106733968bc562291c7843158dc32320c0b014200406e38498209d846c5d199205944154bc420c0980c1a5d06510542f1048836150c4302544865746444060cc462f10030242f8618671489ad1063339608a23158d432300c0ac141f0405d746244140dc232f0587a16619c1226a44184ce5722914783f0c8bc141e0405574604413cbc3e150b80c145d17d104e2f0f4bc4d1e0f1745e44130bc3b0304d105d2f12c783a⟩ ⟨6,0x71400000000000000000070000000000000000000000000c00000000000000000006db0000076c000000000000000001b6c00000000000000000000000000006c06c001b00001b6c000004000000000001b01b00500000410000b01b0000000005c000000001e1406c000000000001b6c00000071c01c00000020000000002800000000000060006030000000000000000000000000000010006df01f6c000001c6e300900001a01b6c06c00000022006c00000000003000000000003c000001900001b6c00000000077c001b01f0006c00000006c06e30006db6c008005034000001b01f01f01b5e25df2c0940a6301b1c00000000110002800000066800120000000204df0009e325a6c07406e300c00e00c00069a98001b6c06c00001c700701f01f0000006e36d58567c05c0524013a2339a6c7016,14,0x64ce9b722dd86f64ac9ef104152b97bc4af100113386dc0b7004126f41bd26d44ae3ef0fbe26f0bbc1ef89b418c00302078610004002404808080a00080201000410001020000200000⟩
def cs:=factsOf [e2,G,e6,e4,ah,e3,e0,eU,e1,a3,a8,e8,e7,eV]
lemma k0:c.B cs 0 256:=by decide +kernel
lemma k1:c.B cs 256 191:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [e2,G,e6,e4,ah,e3,e0,eU,e1,a3,a8,e8,e7,eV] (mb k0 k1) (by decide +kernel)
end n9
def bg:=P n9.claim
def e9:=R 0x1ffffff 0x1498765320 11 0x338bda959ca2f839ac52c831002941ca6 bg (by decide +kernel)
def fa:=R 0x1d077a0 0x14987521 7 0x32a2e734ce739cb939ce1a8ce6ec3e736 h (by decide +kernel)
def fb:=R 0x77bd 0x12987510 6 0x32a28339ce739cb924ce5a81e72c38b39 Q (by decide +kernel)
def ak:=F0 0x15056b5 0x14975210 6 [S,a5] (by decide +kernel)
def bh:=R 0x1d003bd 0x14987510 6 0x33928334ce739ce524ce3281e6f938b36 t (by decide +kernel)
def fc:=R 0x1d0741d 0x14987520 6 0x336c8b2cce739ce324cbaf91e5b4c832a ak (by decide +kernel)
def fd:=F1 0x1d077bd 0x149875210 8 ⟨3,2,8,0x1c22ee,0x15,0x38,0x39,1,1,0x0,0x0,0x0⟩ ⟨2,0x6,8,0x3f0f00⟩ [fb,Q,t,bh,ak,fc,h,fa] (by decide +kernel)
def bi:=R 0xe83bd 0x13987510 6 0x3392832fce739ce524ccf281e65938b31 t (by decide +kernel)
def fe:=R 0x18c0318 0x1498310 4 0x338be739ce739cce59ce528ce7241e739 u (by decide +kernel)
def ff:=F1 0x19c8019 0x1498530 3 ⟨1,1,5,0x11,0x1,0xc,0xd,1,1,0x0,0x0,0x0⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def I:=F1 0x19c8339 0x14985310 6 ⟨28,5,6,0x89028662b44a20703444a2070346582881c0ef3adb,0xa0042bf7efef,0x39752240,0x39d2a844,3,2,0xad0,0x500000040080,0xdb1b406365390⟩ ⟨2,0x24010035,4,0x3210⟩ [fe,ff,aa,N] (by decide +kernel)
def fg:=R 0xe039c 0x1398710 4 0x339ce739ce739ce524ccf281e65938b31 w (by decide +kernel)
def fh:=R 0x1ce001c 0x1498730 4 0x339ce739ce739ce6f2c8f389e499b4722 w (by decide +kernel)
def fi:=F0 0x1ce039c 0x14987310 5 [fg,fh] (by decide +kernel)
def fj:=F1 0x1de83bd 0x149875310 7 ⟨31,5,7,0x7d94c568b54c88f1141568a0ab4562b559cd9a2b4644509101c06b,0x202467ddcfffd,0x3f753240,0x3fdee901,4,3,0xcb10,0x8000048024200000,0x89e65d65c47823b0f70d257821a1160cf115⟩ ⟨1,0x1,4,0x10⟩ [fi,bi,I,bh] (by decide +kernel)
def fk:=R 0x6b5a0 0x1387521 5 0x3399472fce739ce5accab283e4b9ce739 e (by decide +kernel)
def bj:=R 0xce720 0x1398521 5 0x3397cf32ce739ce4a9ca32a765b9ce739 e (by decide +kernel)
def fl:=R 0x77a0 0x1298751 4 0x32e4e739ce739ca8b9ce5a8ce72c3e739 u (by decide +kernel)
def fm:=R 0x294a5 0x1375210 4 0x339ce739ce739ce5e550339ce73989d82 f (by decide +kernel)
namespace n10
def c:=M 0x1def7bd 0x1498753210 9 ⟨849,10,8,0x1c2a2a2a2a3c2a231c362c1c0a322a221036241c12103654190a1c0700321c182a32322a322a362c1c0a2a2a221c0a2a2a221c2a26102a222a322a322a1c18324c76544c6e665444584636332c2b1c0a766e7e5e4c5444584636332c2b1c1a0a766e7e664c5e4c665e665e585655453e3633241c0a663c664454763258564e4536340a44662266664466444e4c4536584e4e4c4e4d4c1c464658332b1c190a3736352d251c1b190a445846331c36584e585655544e360a3634331c664c585655463e3c362c2a2458564644331c36342422190a54323654583e4458460758564e46444e36344c4c4c4e544c6e5433321c3645366e36341c544c4c445476662a58564644362c544c584e322a36342c1c544c4c442a58564e362458564e46074c58564e462a234e36344c544c4c44331c3658332b2a1c0a366e584e46453e0a361c1c3658332b2a1c1a0a4c4436584e584e46453e0a361c5846443e36342c584e463634362c241c1a545632544c322a544c4c4422584e4658564e460758564e4623324e364c325454445458322b0a36347e7e766e827058564e4d331c6ea8a854a0b054828078706f5856331c98a076986e6682807f706f686658554e4d4636241c82807f706f68665f58554e4d463d3634241c121110070098906698906e82807f786f68585646441c986e664498886e5e443c1070705554825536345958574736346e827058787682807f7e78705832585756554f46443f3d3635332c1c13120700828078706e1258564e4644828078706e605e191070707e55548278554d4c3634331c766e4c58a8a078767876828078706f58331c5857564f4e4d3736352d1c82807870685856553682807f706e68584e4644828078704c1258564e462a82807870604c453c1910787e78548082784d4c331c766e7876828078706858574f4e4d463635241c58574f4e4d463f36353425241c12070058568280706e6854828078701258564e46828078706045443c1910787e7854808270544d331c827f787658568280706858564f461c121910b4b2b1aaa2a19a989182807877706e675545443c362c2b2a190a088281807f78706e696758564e22190a088281807f7978777069585756554e4c45362c190a08828079787770695545443c362c190a0882807978777055362c2b2a190a08f7e7d7b777,0x1000000010000000100101000000008000004426c00041037c50c0e000200000000200204414158000602600c800c0809100031142800480090086101097f8a9825ff0aa59b7fea2410afe026b6109160409e29fbfebd37f7b7fefdf881226b9f041942081882e9a7158042df8ac2bc577cfafc01d00ac35fabf615fda67edfdf7c160a14573be7c05940162f602cbfd2d6ffaddfffdfffffceeffedbf8adefd6b7fbffff7efbfe2acffbadb7fbffbef7fefdf7fe56bf6df7feffff6fdf7bff2b5fbdbcfa6ffffffeffff7ffffdfffefffdf,0xd47a32fadd0b7f5baa351f9e9322514979071de33c5d89d0ee144117eefb1f1bd679af0ddd3b1732e35b7b5768ccbd9131060cbe9742d058aae1572a052ca353f2664b692918a1f428818fe9f23d2780ec1d038c6f0d99a9336648c297c2e85b0b11592965049b12b244464881071fc3d0750de1a6328608b915e2984e09410c1f0388650ba154268440780cc1582203404404800,0xd47a874ce91d11a033c670ccf97f2be4fc8d8f71a62cc4987309e0bc077e6f65e4bb774ae0db4b5968ecdd93b1760ebd571acf576a8d49a7f4d294d21a2d43681cfb9df3926e4d29933025acab9332323cc6a8a511e1b42a83b04203bfa7b6eb9d2b9870ededb8b666b8d299f334640c457a2e95c0b455caa35049d935a5148c8f118222418784d318f2a84f88a0e716623837005,11,4,0x103a06c0c8190320640c81903205c0a81301e0240480901201400800fe1f63e87caf81edbd87a8f4de93cf79af35e3bbc76eec1d6ba5742e79ca390720e39c6b806f6de5bbb706c0d45a433e668cb58b30e616bf97a2e95b8b355faa9522a053b26c4be9492324145c8810ba0d4067b8f21d137a6b0c997c2ec5a4ac94f28c5109e1282023a46c0b11321a02903302e01800000,0x1000000010000000000000000000000000000000000000000000000000001000001000000001000002000000001101000000000000000000000000000001010000001100000000000020100502021430001101100020000011011011011120000011000011101100000001000000001000000201000000110000000000101111110100333001120011200011200002001211110110110000210000011120410021001011000000000100010000100000012012331002101100011000010000001100011313222223022221231122021100311311012110212110101123121822411112101000002101112321221110221104131100321312111522112221212222202273433551142716000023122012011121211110112251112710015210111010011020106161420611022420110012113111002231101221034542321100114131360253112243133123140028326262723012000201111112232011213354211010110002042000010010210131010004663464a44434384220141112107664665334510210b59449684522215230100985848542113121046301211000100000000,0x6d40435010d2c434e3cd38634d10d30434b44d34f34c10d2c8b4b10d24434818d281b4106d00734819d1c2b4508cfc033618d181b3e0ad10233d06cf08f3807d081b3b00cd4674311cdc033444ce0ab3710ce8ab4a0ad0c23392ad0c634444d08ab3a3cce48b4133ce48b3d3ccf0934022ced13382acdc8b3510cd01b3306cd8433332ccc1b300acc4232f18cc81b2e06cb4ab3206cb01b2b06ca81b292acc4633118cc5332f3ccb8432c32cbc8b2b10cb4cb2e2acac633022ca8cb2f22cc043292aca8cb2e2acb463292aca8cb2c2acac632918ca0432306c5c431806c58431a10c64432618c9d132810c94232418c9cab2622c948b2418c88431e44c8c632110c80471d08c7c1f1800c6c63222ac74431a10c64ab2122c808b1f2ac78ab1d10c6c1b1510c741b1406c6cf31710c548b1418c60431632c5cab1410c6843192ac608b1a22c64cb172ac58cb152ac50631332c4c2b1218c48aad76ec38ab0a22beccb0d54c38630910be8ab0822be4630710be0ab0622bdddb0f32c44630410bd4cb102ac0c8af418c0442f118b601acd6ec3caad62ac008af06ec44aaff22bbd530f2abf88aee18b5462d44cc3862d34cc3462d232c3062d918b4062cf2ac2c8aed06b31330c6ec41130b22b281ac906b208acb4cc299afe4cc0113094cbfd56fe12bf5130666c148afc66c119b0344c09130110b9532fb10b919aee4cbc042e344be932ef10ba41ae155bb8f6db23bb44aeb11b2822e807b9c02da66b6c42e644bdc42e066bd8caec22ba842df66bd59af406b788acb44bcc42dd66bc912f144b648ae922ba08ae722b999ad844b508ae566b4d52d722b9152d622b8caad244b448ae276b4c42e122b80aad510b78aace10b708adb06b1c1ac610b697ac73cb30aaca22b259ac75eb34f2c622b2112c63cb2d325b32b1442b932afc42b832af8667d0a9f0227a10adccac410ad842b46eaf442b136b08d2c110ac02a7b089e4cac010abc42ad069e042ac4caec42a8069dc8aa7069d842a6069d48aa36eaf532c44caecc9cf10a80cabd10a7ccabc10a78cabb10a7532be10a70caba10a6d61cf55730daa333a88b2a01ca644a9307a24028366a7d12b62aa70729812a481e8800a09129d1ca5c4a9144ad4caa110a41369f3da1c8ea808a3c028133a748e8609a54228e00a019a8744a18b2b42aab0729612a359aab10a311ab344aa8f6a511a50428b07a14027f08a28b2b22aaa48ea41aa681e84009f88a89069cd527d22a201a72069c44287069c04286069bc4283329f0428206a041a80109cd527a109c842715e9c0f2773c9bd9a70449bd7a74329b8ca686e990aa556e99cca664c98916591992c2a4708905ba6d329b0ca6b54990ca6a3399cca622b928722b199602a4608900ca2b4c96d52594c928ca692a95c1a3f2a9581a3e068f4aa5432995326b4c9a932674c998ca651894c625236978ae491c9706a510a914223c4c98cce6432988725b1a9402a44088ec624f2b9a466480a90c223a34974624e34984ce601c9686a4d0a9082239189301a384c9241a37549641a364c9611257329201a35449581a3432971325b449459a504c95532542a93cd9e82c94caa4e7694131e82a9493249068c5524b068c1324a329201a2f068b81a2d2a91512443291caa461890d32444c8f0f237108c5ba3b5e8d95241108c132403c8fcca3a228d4422f768ed7a2e3c8f88a34768d99a2e3e8f4ae32228b53232108b0aa2d3c8cca9e9328ad16271979829e408788a9e86e8a8aa2022838ca29328a0aa1e22830ade519898621d1082c29e308784621b1082152274c794aa252281c19e02a8908a060677d32282a79cf1dd0676952270676532264489489dc0676112242276c19d722778da1a2486072124c88d121f2285d121e2a8744a1634864c9e7248544a1434888ce212c87072112c86c4a1336814d204248088ddd1c7f049fa077cc01ee44834ca0322805120c107e4aa0b2381c4a00117701df2007b491ff107e0f5f12381849fe1176c21f7007b199f122778d2103383cb20a1c7ec49f6077c001eb3c7d441f4468241def007a8adf52c82049fd2a84889fc3c7e931e9227e489f8227dd31e73c7cc19d55479819d44c79489f20674c89f10674889ee32790a9e3107b441ec44774f1da1075579d95478841d44c784f1e02a77089d81074d79d23c77ca9db2275dd9d96674841d13e778f1d63273ca9cb5473861c73474071cc1a72861c63273461c94c734c9cc4c72d11ca4472471c333720a9c61c70911c52c711b9ae4467cf1902a5ce61ad7e705d9c044678f18f2a5ca61b07e6d1d9b344674f18e2a5c5d9bf4c6b0a9706e6f931ab2a670898d766c5b9aa54691119b3c630a979a86b4a99a2262c616e7f6c19d6845694ada22a664898a1a5e065760a5982164985a0f1892a5d419636e6ed11983c620a96d986e951b24c6bca96c986e4a9962261a61b85468d11953c614a99422610616b676d515672b6846977195d0616a0a59421626e59d11a03c60c1961986ddb9a73c580195f23581b9b64c698a991225fcf17e3c5f4897c3c5ec195e225e9614c561fd394922504652f0a4a4212498521d95b6e561514b4c5148940783a9515a224fc652e0a4a02123783a5b94654528893e78264d8c834510652d0a49c2122775219d2c4553c413c0a498212155519152b104ec292508482612c224e8191f6e4ac89390647958c84e55d3151224e2087f7f1bdc1566e540c942104d4893106470413058429587d551ed39034c3ed14f0363acb0e71937428d70834a610276461b9145441d31016e3e59cef554655117363a8b0e61937028d608345550954418d8e92c395b9135441530f82a391311245434d8c634400c8f72b3b864db0a35420d05831159085441138ff4c3d8a8e377409d8f967369150c2b3b468e20a35020cfa83be60da443b018ce5631954c44e444d8e82c38530fd2a382087d70442087b7043c68df4742cacd91a37828d30833530d90632d390e343f0c8f1063255473452e510b43c2a8d89a2c26064920a2342089672e154c754314d8992c25c64910a23020886e30550bb442c8f0a82a25930c0452f4acb72a2c488a719240288b0821d50ba442c0f0a62a2559c8f452f0acb62a2bc88a51a250288a0821aa0b89823d10b53c2901885821cdfc74702fd10933c20c18823324c8c834e2f8a8ab22278f09d3c27018802226d5474361c0b06e2a1a9547e541f13078361bcb06d2a1a5b877541c8a86c541c4686b1819dc0764e1d41863⟩ ⟨7,0x4a00000000000000028d1a3468d1a20288000000000000000000000000000000000000000000000000000000002000800000988000000800000010004000000000800000005e017800000000000000000bc0000000400000000002000000200c80000040000000000200000002000000420001000480000000003200081400b4382000000000000000000a800000000000000000c803200bc0008e00000007c0000000016000000000000000400000000000049780000002880000800001b8000000000000028d10000000000000000e0000a344051bc0005100000000002880a200000014405100000510146b00000000000000000000000000030000000000000000000000000008002a0080000000000000000000008000000390000000000000000000000000000c200000000000000000000000000000000000000000000000000000000cc000000000000001000400000bc40000000000000080000000100000005e00400000000000bc0320200000004c408004c00000004c00200000000002fde20013660042f5e0000005040000000000000021900004081000000100000010019401200000092040e200400000008c000005d9320114610d46590b5c00914013c80900c299a000000042000000000c00000001d0078055bc14000c20000500180050000000a400000006c03a0000900000000008437801ae00040001a00a20288000000000000280740000500cc0510146c0001780007a0000000020008202c800001d000000006bc00000bdac0000000060017873ac49c12c6e0c80044e4500120b40062ddadc920005e0179d5ed2000000144000000000000000009d20057000004200000451428000bc0360000000000025f002e26880b609310000000036001000000008017d4675242f2a56008101ef319b8c3518036723175d50e1e085719b0a39d0b145029b744633e6edac3f82263101ce868adb3265076eaeca967230a36e8bed76ea142b50e22b471a6c2,13,0x7483240ee05f03d81e80a64660a3850c09e0470358184096243021010033219144e827512a09544ca24111a08d042828010053b219444827613348d0c6c63491381900dc06a81e10f807d02c81410b805c42a01410d806c034019109804c0242110088042807402a0010bc841102087843020e104181840204082c01780b805a025012203901820f007883801c20d0068830018207003801800a00411580ac052222010808041600b10480240102031010008002000⟩
def cs:=factsOf [n,fj,T,I,am,fk,fm,fl,Y,fd,bj,bi,aa]
lemma k0:c.B cs 0 256:=by decide +kernel
lemma k1:c.B cs 256 256:=by decide +kernel
lemma k2:c.B cs 512 256:=by decide +kernel
lemma k3:c.B cs 768 81:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [n,fj,T,I,am,fk,fm,fl,Y,fd,bj,bi,aa] (mb (mb k0 k1) (mb k2 k3)) (by decide +kernel)
end n10
def bk:=P n10.claim
def fn:=R 0x1a0035a 0x198610 6 0x339ce739c273926739ce6a6ce43746723 l (by decide +kernel)
def fo:=R 0x1ad035a 0x14986310 6 0x338be7359cb3986739ce483ce42946726 I (by decide +kernel)
def fp:=F0 0x1bd837b 0x149865310 7 [I,fo] (by decide +kernel)
def fq:=R 0x6f7b 0x12986510 6 0x326caf21ce739ca32dc8d3976485cab20 ak (by decide +kernel)
def fr:=R 0xd681a 0x1398620 5 0x33984f32ce739ce424c8f2b765b9ce739 e (by decide +kernel)
def fs:=F1 0x1398273 0x14965310 5 ⟨6,3,6,0x1a2633adb,0x437,0xd0,0xd3,1,1,0x0,0x10,0x85⟩ ⟨1,0x0,1,0x0⟩ [] (by decide +kernel)
def ft:=R 0x6c1b 0x1298650 4 0x339ce739ce739ce48118339ce73972daa f (by decide +kernel)
def fu:=R 0x6f60 0x1298651 4 0x339ce739ce739ce52541b39ce739729ab f (by decide +kernel)
def fv:=R 0xc6318 0x1398210 4 0x33396739ce739cb9b9ce528ce7241e739 u (by decide +kernel)
def bl:=R 0x118c411 0x1495320 4 0x339ce739ce739ce68f02b39ce739c4c8e f (by decide +kernel)
def bm:=R 0x1294a40 0x1496321 4 0x339ce739ce739ce6b032f39ce739c4d2e f (by decide +kernel)
namespace n11
def c:=M 0x1bdef7b 0x1498653210 9 ⟨740,10,8,0x2a223c223c361c0a090044222232361c4c361c4c32331911094e460a326e44666e44106e4412447658361c665e44245856553e3624221c1b0a4422447658360a66664444446e6e6e6e226e3c446622446644224466104466441022364c45363658583e3644445476322a362c6e105e544c584e3e444607564e4644583e363444767e662a58564644362c075856554636342c361c1a4c5422364c3d363658584636447654361c1a4c54106e3c583e363444767e662a58564644362c075856554636342c544c584e3e444607564e4644322a362c4422363644444458463c5846230800323c103c54445856464c44584e462a221c123333362436352d241c1b0a36241c542b1c122210220a8258564e6e6e2b2aa8a85482589898452a986e669891886e2b2a82807f685f584e46443d36251110070098906e82807f68585646441c13986e675e45986e44986e2a226644d2cac2baa0989088665e443c98886e5e441098886e5e2a10664410548270554c36345958574e473f36346e706e7876807e78984c8280706e6760584e190a8078706e1282807f706758564e1a0a564e4644a0905e2a228078706e605e191082807f706e6058564e3e3c191058565546443d36342c0700548270554c36345958574e473f36346e6e7045190a7876807e78984c8280706e68584e82807f7058564e128078706e451a0a585655464436342ca088662a2282807f706e6058564e3e3c19108078706e605e1910564e46442307005482544c6e6e82706882706045190a828070441282787045221a0a585646663c2a22828070601910827870601910584e46230700542b2a190a58574e4636251110070058564f461c13122b2a1a0a5e442a221910191011100700b4b2b19a989189828078706e675f453d3c2b2a2319110a090807008281807f78706e69676158564e3f3d19110a090807008281807f78706e69615f58564e474519110a09080700828078706961452319110a09080700828078703d3c2b2a19110a09080700f7e7d7b777,0x201101203e000010040400000004000600800000000060080080000000000173400045000965824e2effd4809c84228540d49ae4d71049228001c84801056325759e0f4adfcfe0e290492280003a010801ca520f4adfcfe5759e569141120d07c13229c53890c146fed1418c4080f5cb35ddfbfffddffbeef6fff7efdc17eff54ddbff7dffbdf7fbffeffe0bf7fabcddbfbfdfdfefbffeff7f17577efbfbbdfbf7e27bff3f5e7b6f7ffffff7ffffefffffdfffdfffdf,0x2e4d98ad53ce574828db18e2bc39845049ff3de77aeb1cdb8e706dd9aeb33632c1d7f2f25c8b5d5d2a55249f93625e47c8c51221b424829001f73da78ced1d13846e4d71a133263cc397d2e85acb115a29850c9b12b244464881071fc3d4760e01a832c608b715c2944b88d1061e0368650ba154260440760cc1582203404404800,0x2e4dc4b796d2d5da2b3363ec157aae35a2afd57a9f51e9f536a5948e8dd13a1740e7ccf09d137e6bccf98f2fe59ca894125646c7e8e9166284438710b210410802fd9f5be37aef35e23b674ae51bd36d6c4d59a7346674cc192b18614bbd6dacd586add5529e51ea093ba624ac92d2122f40a734d99972ae4f88a8e317c27c3d005,10,4,0x342d0b42d033bcdb33cbb27c9722c7f1dc6f1ac6317c5b15c5711c430fc3b0cc2f0bc2f0bc2f0bc1302c06f1b92d9b2ec5ae2a8a7296a46849f6709925b94a4990e3d8ce2086a16839fc7d5ea785d9751ce6edb26ada36598a6097a5cd715a96256155531273e8f3314a52606b134320701400000,0x10001000010010120101111020100000011110101111011100010100011010001101000000001010011000000010000000100010000100000001000010000000000000000101011000000001000010000000100001000010000000100000000000000000000000000000000000000000100032011000001000000001066011112222021220005112121110172210010015212110172112021131131101000050001010213120213120010310120017021222112130201111230021102111011211111001102110102221111022333222210100020201100031012001702212221101013020111123021112111102111100002021101011022333222210102221111011020000222221211213112123021220110102010122100122100010100010101301420000112142010000210000000003242d753322f75511473211000044854a926455422423000044854a9423554254230000854a33524230000221210545240000000000,0x18b8caae310b881ae206b64f2e208b841ae006b781add06b701adf3cb804adf22b7842dc3cb6c42da10b6042e010b7842dd06b688ae110b601ad706b5c42d922b648ad822b6042d822b5c8ad706b5c1ad506b501ad606b4c42d632b588ad510b4caad432b4c1ad206b441ad006b3c8ad210b40aad132b4042cf32b3c1acd2bb388acd19b288acc1ab242ac83eb2c42cc32b1d7e9e23b0c8abd18aa01e9d06a5d9e9e22b0866c618b14229c06a408ac12aa9c8abc6eb1c8abb18a988aba18a94aac406a5842a206a3d12a010a3912c444a848a9444a848a9567b0d7ac219b0062bf08a6c1a9a5eb0512bb10ad042b34caf042b206ac442b710ac01aaf3daf48eaa13ae0469407ad81aae00aa512aa22a54aab910ab442b522a448ab766aa17ec623b008ab607a6512a622ad08ab354a9c8ab210ac48ab010abcf6c523a8046bf10ab826a307a3402892aa9042ab3caf8f2a23ca7c628d44a7c428e06a601a932aa848aaa06a488a9106a3062a010a7c1a8b10a28428a10aa6629e90a76229c3ca6caa9922a60f29a5ea4cf29666a4d7a973ca48aa9444a48f29506a457a8c3ca3d9a8c5ea40f28b18a35128b3ca381a8a06a24667d0a9ec22746ea20ca870a9e822736ea14da8434a0c8e820a9e42272079a002510a9e02271069c08a810699c1e66009401e650093c1a6f069b88a7f069913287119f01e63009381e62009341a61069801a5f06978f27f069742a7e089dc1a5c4ca001a5b069681a76549f41a6c069ac1a6a069a41a580695d527c069581a55069d41a540694c1a52329ecaa7a119f8024c3c9dc42753c9d95274109b13273109ad7a6a3c9bcf269669a912695e9b4f25f109617a5e1095dba625498c42565e954f264229755662249848a5c769799a554c99842546e99442533c9488a6044948f25944934ca4e33934024c2a941124f119001e2000851ba4b329281e1f0084dba483691cd2462b9142a3f088dc1e1e008481e1d00844aa44068d81a1c0a8f822350a8f422342a9081a330686c1a1a068e9324a199042a3c088c82a3b088c41a30068bc1a2e068b51242068b01e39068ac02104c90c1a2a068a41a27068995241068941a240688c1a22068855240068601a17068581a15068e1123b328f0ce3b0083caa3e448f51239108e17a3a3c8b842275e8b442266e8c55232108957a243c8cc8a2c558c49230228adda2d6689132351088dba3410888f221228bd12213c8a1522010861321f1085d7a163c86cf2156685912155e864ca142a84c46100083dda0e6e8342a01087f41df8007ccaa0c067f0420b067dc620966821120c6682042065e814f20b66814620a108101a00067fc1a024482419fb067e8aa08067e4460a0881c01f22281819f6067d44205067d08a04067f88a0310808aa012280041fe227fc41fb4c7f441fa5e7e4f1fc667e441f64c7e041f55e7d0f1f7667d0a9f3067c819dd0677041eb4c7bd11ee107a819e8117b441e70779001e2107b019e3227accde14478089e9107a045f1107941ddf00768f1f00677819db3c77441db3c771b9ce3c6fca9ac3c6f8a9ab7e745d9d03c6f4a9aa226f061a9676757d9a45730f5cb2b7208dc5196bc45a20a6582594086201d82005f2619d8964cf5c43c6eca9ae0764819879866a45933c70c219106605b9d83c6e8a9a89875d51cf2a69e61d6226e489b8186999dd55f751159c3d664adc72370889b7196b461a511684299509640218607600017b6e6717d8f44718f1b6236801d8e06615b9996763c899f08634197f5f728f18423678619b07630218b2361225d33d704f1b3076297dd23d7248dc0226c8457e07660017a2a5f8419708624f1b10660c197d226c0f560115441d36004a661656e5d951674c58d7d5f545e46556115402947084f81d35004a1b96454598454f074d001274c5d465550a518213d775959d545f539156a3d5a08d5e0a514213c074cc0126555911553255888d5d0a5102543084ec1d32004966154064e9b9533d570454d07508193900492a15f98538f15b064c539744c5b0454c074c00123705cdb96b1152c1d2f00488f54a235841d2e00485b94a064b42141064b0f55807500193700480213f064a88d5707520011f4540864fb0a3b020df9841db91b54425310567405511e193e844f30a3ac20de0734800ca6e4195108193e428ea08375311a113c81cd100325dd07673e17cf14543cf50e2b40028e9083701cd00032155063d3c0b5042b3fc28e80939020db0733c00c7a840660f8443f818da983c418ce6e3c020e30633539194c44464f70a39c20d970461b910193d828e60836114f52b40c28e50835db8f5063597d0c113bc1ce20635400c65f42c1ce10634c00c50838018cb3d4281ced0031114bd232e864b4112bc28a8082841c9b0025550c34c30464b30a29c20a04c30044ae072680094672c97cad452fcf4be2b2f044b90a298209f072640093982c910bb0627a60ad222e01898232dc60b1112b01ca50024840ab082908cb60728c189c0024420a20625844b5072a400903c228a8805423ca87f222208887181f420753d238f084111e41c74001b48c8d2220c1c78001b0f48c3c2081c73061c0006b081c8186e2322c8881071d8006a⟩ ⟨8,0x3030000000000000000000000000000000c0c0c00000000000000000000000000000003030000000000031d001d00009200000000000000030300000000000000000000000000000000000000000000000000000000000000000000004d000000000000000000000000000000000003000000000041004d00000000000000004d4d55000000004d004d000000000000000000000000000000001f000000000000000000000000001f00000000000000001f1f27000000001f001f00000000000000000300000000006d0000000000000000000009001f00004d090000000900000000001f1f0000004d4d00000000000000007c0c0c885014220000000000000000000000030300000000000000000003030000000000000000000000001203480048000000009400000010830000000000037600760000009300000000000000000000000000001000000000000000000000000000000000000000000000000000160000780000064f4d0201054e69174d8d3b030000004a4d4c4d0000004d4d741b4d00001b000000004200004d004d0000000000000000002a1c1b001b000000002d00280043004d004d5d4d00000000560058004d004d751b0000001b0049000004211f010207203a1f178f6800030019001900771f7a1f0000001f1f3f1f0000001f001f0000000000000072190019001f001f400000001a19000019001f001f351f000000002900380000006500570071000000620000007f004e204d1f007b1f007b4d000900001f1f3100004d4d09670000001f1f09090000001f1f1f0030004d4d4d0059004d4d0000007f005c00007e008c8a5100371845227d8e008923001b006f1900000000000044006e0050000003911d919500000300001d9500000013851184000000100c000016264e1e4b530d3e002b528d3c89005a46602c0a2e5e5b54201e79250e6c2400638f6a8a00333973340b3666640853250f81818287326123092f5f51808e8c8b5c3d376b477023092f5f51863e6c1590,17,0x1003e801d400da0065003000ff011e800f40476003b001f000f000740038044d8037c01ba00db006c801740230021f000f8087404360219000c280d9006e80174009a0040852440929c0a0a050682920d610690915848281935087b800cc0068003284290305418280a15040a8285201ad00d2024b8124c0924009501498024c08ac0452020a8104c08240315008a80440042e0213000b000500020c02e4017a003d00168008a067503288198448e2245101288814320c1806007ac01de002d0016000aa30180c0c0825850342818120d0806c033a0198048e02278112c0894024b002580928081a040b020600c2c02160108010780834001c000a00042041d00004002200008010400010e7001002000038e0181004200200008400400083004100204010080024000a000002070102800140406000300008001000040000⟩
def cs:=factsOf [fp,v,X,bl,bm,fs,Y,bj,aC,a4,be,aD,fr,ft,fu,fv,fq]
lemma k0:c.B cs 0 256:=by decide +kernel
lemma k1:c.B cs 256 256:=by decide +kernel
lemma k2:c.B cs 512 228:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [fp,v,X,bl,bm,fs,Y,bj,aC,a4,be,aD,fr,ft,fu,fv,fq] (mb k0 (mb k1 k2)) (by decide +kernel)
end n11
def fw:=P n11.claim
def bn:=F0 0x1def7a0 0x149875321 7 [n] (by decide +kernel)
def fx:=R 0x1ef781e 0x149876320 7 0x338bdb359ca39839accac8316439ce739 bn (by decide +kernel)
def bo:=R 0x1ef7bde 0x1498763210 9 0x338bdb359ca39839accac831642941f26 bk (by decide +kernel)
def fy:=R 0x501405 0x17520 4 0x339ce739ce739cd999c8b39ce73456720 g (by decide +kernel)
def fz:=R 0x601800 0x1762 3 0x339ce739ce739cdb2cce739ce735caf39 a (by decide +kernel)
def fA:=F1 0x739ce7 0x17653210 7 ⟨54,6,7,0x119020422bc21322a26c90c8a10a8324322913c541836fd79af4d78cd5467cf199c344a3447ccce1a2470d12ef9ebb7,0x20101013a97c53a1c5fefefeef,0xdb21da8384c500,0xdb9aed394dd484,5,2,0x62d379c20,0x10101041010844242614941000,0x43545a86d11681b3459bcc555a8b06573cc915e8ac7949899150f270d2a28444112320faa8833c19d⟩ ⟨3,0x400040002000000000002040004200000724,3,0x7d08⟩ [fy,ag,fz] (by decide +kernel)
def fB:=R 0x15ad400 0x1497532 4 0x339ce739ce739ce68fcab368e599c4f2e w (by decide +kernel)
def fC:=R 0x15a8015 0x1497530 4 0x339ce739ce739ce68fc83389e499b4722 w (by decide +kernel)
def fD:=R 0xa8015 0x13975 4 0x339ce73916639c832fce739ce724ccf39 m (by decide +kernel)
def fE:=R 0x1100231 0x19510 4 0x339ce739c13394e739ce680ce4b9ce739 o (by decide +kernel)
def fF:=R 0xa5014 0x1920 4 0x339ce7398e679c8b24ce739ce72ccbb39 y (by decide +kernel)
def fG:=F0 0x14a5014 0x1920 4 [fF] (by decide +kernel)
namespace n12
def c:=M 0x1ffffff 0x198765210 11 ⟨7220,13,9,0x170c8642a110a86422190a86418190886422150c8983228040a85019088a854191b8667c3c198ec783b0c8a86622018a866031b8b00a1b150fc182c0d838443c0a8fc2a2c0d8581c15088cc4422018984c26198984c261780c5e19150cc5422018cc063316014362a1f830581b070886e2a150f8783c1d8ec2a3f0a8b0361207054222f110880626130984c3f130b0360e064240a2f1d8dc4c26178544c150a8ec4c1b0d0984415088984c3b15088222c158923617870ec4c2c0d8662c0e048007e26130644c1913054760309020103b1f8ec762f1d8784c26178b0562a8d8661f0e04800543b0f0987e3d0a898663b0f09832220886c240c828a810220a8fc18330600c4c2a1505432191606c34000f044763b178544c26150a83c3f15064232b1187c5e190c8dc76270c854322f178643400130882a26130ec4c3b088b056248d85e1c26198b03619890381a051f8984c3313054542a1106476190c8b0361a0287854190acec5627118bc4c1b0c8ec55268d838180c13838361a028aa541b1609c360e1986432158d8682c0e068ac4e230f86c341187034002c1588a3605000644c3301ccc4c0d0483410191e89812091d8cc662a1d8646e3b138384c19150a8323b150a83c2c0d8381a00178bc2a3f130ec7e0c130bc3c2a1d88806370400c55120180c763b1d8ec5e04020203c3b130a8761e130985e2c158aa451b0cc4e1c0d028a87622018dc222a1d8a876030600c543b0f0ec322f160ac552711482361a02800542a130ec76190f0fc7a15130cc7a151f8f42a031f8ec3c260f0a8542a150a86044178c0882a0f0ac3e2f0f0a85e2f0f0782a19110b0461b0b0385e2f040645e081f8546e3f0c8544c2a13078063b0c8b0561b0d0380a2f04064221e1f8f432190a8ec663b0f00c76190c8b0561b0d0143c110c878581f0d8481c2f17820322f018fc2a331f8642a2615098761e01864582b0d8681c001780c3237088787e3d0c8642a3b1e8544c3f198b454111d8ec321e01864582b1449c361a0007854220d8320a2a178203c15198fc542a1f8ec4c260c904582713064822c139044e1a150fc663f1507a4c3b0a8cc8034180a85441160ac3e0519920660c19940a05428150a019280b0a8502a1404c3c0d8ec78502812054220f0a83c222a1505f2a178bc9245198fe823c9a0c0582a9186c342226184a844a20460748240fe4615240a890610a8307e58240a84c3b1f9204c37208e058270d86890480a8ec884c150fc6622160ac330e1588c76481b8984c4c1d8fc6e401fcfc702f998541803818d658198708c442a961047c3c1609c82230cc3882230a8381a4c150e870331606c823a160aa4e269306c240e281407650070eca8542a0887e581f8dc4403110aca441200b036371d9bca855299448a3b3095044031f8986e33130ec82381a0b0552713498461f0d8581c0d20900732c1449c3654131504458260dca837220fc883b220ec220813104582a9388c361a2a160983b1f8dc8238160aa4e230d868a8581d8ec82401fcb055271186c3456150ec761519898b037060be54261d8bc3c3f221248a220f0cc82341608c36162212090480a9208841200ce602f9607c361604414001e088309011178ec90332a0a8824019cb0561b0b0147648179842a0c19930543f19888582b1588c330e1d9306e2613140763f199007f3f1a0be66150600e062c1ac8c4419870aa58411f0f058232088c1c41118662a0e240a874371a0b036411d0b0562a9389a4c230d8481c261d85498501d9401c3b2a150443f2c0fc6e15018984c1e2a0dc823c9c0c058270d8585e1128184902324054442b29104802c0d950a8371d9bcb0542a94ca2451f8ec894408c22c2542c15044031f8986e2f130ec8238180b0552713498461f0d8481c0920900732c1448c36542a0984458240dca837220fc883b08910760813104582a9388c36162a160763b1fd04582a9389a461b0cc581c2f2a160881e20900602f978b03e1b0cc581c03800ecc254240fc6e411c0b055271186c2c542c1407641200fe582a9388c36161f8dc8238160aa4e230d8585e41180b055271187c3d1b04400a8262c16088260f0ec883b240a8551b1b904783413488330e048008238160aa4e1b0b01482401e0b0760e13160883f9608c230e0480082401c0c0581b0b014543a190b0562a8d8ec82401fce6702c1449c4d261186c1c441f8ec82401fcc05e2c1549c3e1b0b0480a2c158aa461b0cc581c2f088b0562a9186c3316070240056150ec76151b8987f230a8305e1106110461504150a8152e960a8111fd207f23060fe662f24054902f088fca854130bca03b1d8cc82401fcbe582a9187236160900e0648209007f38160aa4e208d8580a3f208b055271186c2c462a1504c58260cca03b209007f30160aa4d230f87a391b0cc58230e240ac4619870a88822178b0461b0cc58240e048ec76151f8dc4c2f17820542a2a160322a150eca84c0c820542a208b05619870a890411b0b0562a9389a461b07150b02a20900582b1286c1c441d8bc9044220bc882a150988034180bc5e1e150a84c2a208b05633198bc8230160aa4e230f87a3603800cc8230160ac4e1f0f47823050008818330f1507e3b2c0fc541e95088a8542c110441e2c0a83c481f8cc8234160aa4e230d868a8262c0ec883b240cc8034180fca82a15104803c19cb056238f8146648198be5e1e81d206648198a84c3b1589c0a2a150a8822c1587c1c3316150a0501fcb0761915150a8191fcee58230d864781b160ac5426028fe7e2f96104782c0d930542a134b056270d868541e2a0bc54482a1048037960385e1e2a0a882401bcb0561b0d0383c41200de602f9607c361a0700e003b240aa362a02904783013478330e06814822c1548c361a07104803c160ec2b0e06814b0441fcb03e15870340a41200de602c0d8681c2a1d0d8582b1546c7641200fe7338160a24e269306c1c441f8ec582b1546c330e260bc82401fcde602f160aa461f0d868240e048b0562a9146c3312070340a2a1d93098401e0e0602f240cc7e41160ac460e2a0a8b02a260bc3c41180b056230f87a3c1187000a82a151048037960ac4f1f07160541e19920662f9787a112a07104783802800822c158380a3f9d8b0542a2c110543f9609c321588c140041200f06f30160ac1c0d828b0572b1388e451f8f46e361a0b44a0a0480104803f9bcc0582b0f8781c0d828b0562a9386c344c17878192c158aa451b0d0145e1e0d058242c158aa4e228d8680a0015158763b0c8305e1e060882c44110206616220cc104408920902f0f058243f2a1505433209007f37960aa461b071303c0324104803f9e0de582b07014a854150a882401bcb0560e198bc903b1d864322c1588a361a028785e2a151507e54150a8902a15098542a130a8822c158cca83f150fc662a13150a83b160ac4e22150b0a850280fe582a2a150323f9dcb04e1b0c8fc76371e06c552a1306c343f9f8be58411e0b0362a1508a582b1186c343f1b95082401c0b00a3f208b05627029505458150a8763b0c900703418120662a15098ac3b1d864b019150a86e2f2a0a854440f104582b0ac14544820900602f978b03e1b0d0220a00241203c44130882248088bc903fa08b055271188a361a02950b03b309509041190b0562a9388c451b028cca85815104802c1586c0a48220ec5e48240cc5e44179103c11240cc222f0f120903313184c233060542a150a88866481f80ca85413130763f2a15054330192082401fcf0582b104147e3f1d950a82a1980ca0442c158542a13150984c2a150542a20900582b0cc3866031d8cc5e2f0a8202a48198bc3c1511044180c30888883f91844180c308bc8822088987f230a830a85406174a808240307f481fc8c2a0c308881861220cc2226240cc902f041209033240bc3c0d04844440c0a8881a33069208808110cc883f998bc5e1e110542a0c0a854443f01950a826280ec2a080a8fca854130bc983b1d92082401fcde582a9248c361a07104803f9c0be582a93872361a09022103f2a0cc0654151404408040fc7e3b1100ca854150cc0648209007f3c1bcd6582b1243844151f8fc761e2a1505433209007f399c0b055270d8149041200fe78379acb0560e02878222222078220c060783c111f8fc760c0f064a854151505426178bc662f2203082401fcf06f3597cb0562491838070324104803f9e0e0582b138820a1584160ac2a15098a85613030765826130903f208b055271186c34462a1504c58260cc983b241209033199187e222a150542a209007b3c19cb05605199205e461f88806332a150542a209007b3c160ac2b051980c6e33198bc82401fcc0582a9388a3e1e8e46c3405198bc3c2f130883c2a110b0463f0c8642a3b151108034181006833240cc8034198cc9033088fc7e3f179248a4924120c2152492091480ac32084824184442f111bca649229248a48240ccc215249149048a40561904240cc903330888c244110546648240cc6633200d06048240cc904419ccc4504240cc9033199006830240cc6648240cc9148198bc3c04018cc5e262412066610a9842a33240ccc22217854c22230910441517864902f040cc903319960542a130bc5e1e150a84c2a208b0562f040cc2a3304078a83f150a84c542a1104c1e150786e411c0b05627150a89041200e0602f978b04e1f0d8220700241208240180be582b0f8461c03801202a220a8205e481f8dc8238180b055271186ca85413160a048240547e37208e0582b1549c461b0d1505454131605441200e0582b0d868902f040ec3c48240cc82401fcc05f2c158aa49230f87a3c1b0700e00480a854103317878a82f04150542a20900582b0f83866480a8886644198209033178883c481f904582b1388c8c542a0a8a82a131605441200e0582b260cc2b2f040cc662f0accc82401fcc0582b1248c3e1e8f0461c48240bc3c58150a84c2f17878542a130a8822c158bc103319854221e2a0fc7658150a844542a110441e150787633208d0582b118a8544820900683017cbc58230f86c110380120901524104803c180be582b0f846110500088220c179207e33208d0602c1549c461b2a1504c582612090151f8cc8234160ac55271186c2c542a0a84c58151048034160ac3616240bc103b0f1209015240cc82401fcc05f2c158aa4e208f87a3c1b044140011060cc5e1e1f950a82a198305441200f0582b0f8146648280304433220cc2248240cc5e220f1187e3f1d904582b1388c44462a150545415098b02a209007b3c1a0b0564c198325e08198cc5e0ca41206641200fe783016cb056271047c3d1e08c145e1e160fc90190c854762a130bc330e1507898331607c36198b0481c0d1d8ec2a3f198985e4c17820902f17878981e150ec76190c8b056270f46c34000f0bc061e2c15098372090078401e0e07e3f1d960a85026164b1582a9449a48a2504703724504b455208f0705a1e0e0545a1e0e054261f8fc763f2d1048034185304c48240cc7e3f1d8fcb441200d2604c26120b449208fe78381a0ce582b0ac320a4c240cc4c4ca60deb44920900783419ccc451587014ca4c110dc4419260886641389b4e26d1d9b4da3b15162823c369b4762a2c504783c158fce271151c46e2a2c552a8411e0e058582a140aa2c1fcfc762c158fc763734962b05124512825a2a904583f1f8ce7e3b1f8ec667138940b4512491682401e1207e3f329944c3f1b8fc6e330f020e2713a9846e333a8fc6654261689a49a2904803824078103f1f996ca268cd68b24d2492290411fcf67034160ac471f0ac320a6532d946619b2898ca612d164aa4ca492282401a08a2b0e0481504481d8dc66261b888326511120b050389c4765a2c944825828168a24922d04803f9e0e0582b240cce23f388ecea3f2d164a241200b056611d8ccb459289249148208f0682c1585619052a184a84822194ca261f8aa363f1b940b455269247737198aa361a2d144823f9e0e0582b20d04813c9d4e06830960ae55271186e361a2d164aa411e150702a8d95070260d868ea612c56082381a06c345a2c94492411ecb05671348fcaa532893082401fcb0b4592c544823f9e0ee762c0f86cc2582a186c25411432b4592c54aa24d2291288411fcf6783b9d8e0683017cb04e1b0d046110380168b258a4920823f9e0e0682c15968b258a892490411fcf07034160ac4615209007f38160aa4e230d868b04c2d14c9a49a2904803f9e0e05827261206608389c47e3b3a8fcb45926904802c13996ca268cd846e3304168b24d249229044a08e0682c1387c2b118642210050241007002a184a84832996ca4c24066ca2632984985a2c962994924504803f9e0d067331609c2b0e0481504611d8dc662611064ca4c11120663f1f8dc551b28168aa4d248ee6e331546c2c5a289047f3c1c0b04e41a0902793a9c0d0612c15caa4e230dc6c2c482d124823f9e0e068339609c2b0c82968b255208e0a8380d950702a9306cea612c56082381a06c2c5a2c94492411ecb04e753097476332d164a249245208a411ecf0682c1388e2b0c829c4ca3f2a94ca04d209007f2c2d164b151209007f3c1dcec702c0f86cc2582a186c2582a1104515ad164b152a89248a44a21047f3d9e0ee76381a0c05f2c1186c2c118440e005a2c9629248208fe78381a0b04e232d164b149245208a411fcf077381a0ce602f160aa4e238d8320a5a2c962a249241047f3c1c0d058270a968b258a8924914822910823f9e0e06833980b04e1f0ac1482401fcf2703499cc2602f960ae552711c7e3e1e8dc6c2d16094220a0480104803f9c0b055271186c2c6530974b14c24110703418098441e0c854225a2c962a248a08fe783819cc658271188a2b1106430b4592c5449248a41047f3c1c0d067319609c4515888329041200fe703017cbc582a9388c3e1e8d858110380160b441200f070711f9c47e751f9689e41200f077381546c9033388fce23f3a8fcb4592090074341546cc23f19968b2492452082401a0aa451b06414a84c2d164b1492452082401fcf077381a0ce662c0f86c190530920882f32960b054261689a41200f0704ca60de90330f020b4492090078381a0ce662f9147a3c0c844200a048200e00711f9c47e3b3a8fcb4592a93482401a4c0ca75308fc6e330f020986526120b4592c5349248a41047f3c1c0d0672c1587c190532994c24ca60deb4592c554994924504803c1a0ce66228703612053f19498221b864ca4c240cc7e3f1d838b45528924660e2d10480380d920665a2490480381a0ce66228d8320a58aa104703f2a0f05426871d4c23f2c50478341509a1c5a2c954a1492090036412050078389bcd0592c1589e3f0e3a9747e332d164a1492451482401a08a360c82968b258a852482401c0d0661b2d164b150a49228a41200fe703419ccc602f160ac360c82904803f9e4e26f34184c05f2c15caa4f230fc7c3d1b8d86a3412870260700209007f3c160acd24819922904419cbc2b5a2c962aa50a492082401c0d036162d164b150a49228a4420900703419ccc60228d85a2405209007f3c1c4de6933984c05f2c1589e471f8f87a3c118703613050240082401fcf06f2c1588c1c65309749848220dc662f1388c3e190a844b4592c554a148a0900703391488361589032185a2c962a1492450480381a0ce66228d856240ca09007f37980be582b1187c3d1e08c3807002c160a8502d14482401e0e0e2711f8fcea3f2d164b1552090078382c140b451209007838240ccb4492090078381a0ce66228ac14e2711f8fc76751f968b251209006830ba9847e3b19930ca3f1f8eca05a2a9449a3702968a241200f01c58aa10478541e0a87e3b3a9847e58a08f0702a11414b4592a9449241200388240a00f0703499cb2582b11c7e0a5a2c962a24920900783419838b4592c554924820900783407104803f9c0b05627240cc4448a40ce1941200fe7838160ac4e052c1689641200f0703793438984819878e2711f8fcea3f2d164aa41200c04d0e32d944d611f8cc3c5a2c9549248a411282401a09a451e8f056230e04814090401c00a04c32d94984813568b258a492290411fcf070379a0ce582b11c561c052d164b149245208941200fe78381bcd0673317cb03e1588c38120502410070032996ca4c240ccc2481da08c2481d8dc6637111949822240cce63f1f8ece6542a0a8a82a130983248198883237308dc4c152618498260a994324c240dc666513194903311160b054389c47e711f8ec900326168b258a89047f3d9e0e0581f2d164b15524504803818c3218652d164b15528904803c1ac38c24819878b05a209007838319c4e23f388fc76751f968b25120900d24c04130b4592c52482401dce06833998c655228d848ca1e0a898326526120662f13054231101c0c6e821b8a84c611b8be5e220f46422038193104611b8a84c653096298481c0d06026110642a6126112441e8c8440703328650461240a84c652ed20662f0a8462203819944c7e32930ca61261206e331308834160913090449b8cc5f2f0f40e067e309207633130886e220c960b0541980c6e260a9c4e23f388fc7648018dc4c1526168b258a9544823f9ecf0702c0f9104c152d164b151245047f3c1c0ce632c1588c2b1506420ca5a2c962aa50a750480399c06c883717854b4592c554a248a3504803c18c562a5d1b898b4592c554a248a3504803c19c8a44158a8381261240dc6619089748833178883c1908968b258aa9449144a1504803c1c0ce632f96c8a3d1588c44190c044882a0831960b0542d104803c1c0dc184c319c4e23f388fc76751f968b256aa93482403493018652619498482d164b14d2492290411fcf0703419cc6582b0ac32ca6526120666530930b4592c55499492451a82401e0d06733114561c092d164b1552491a8941200f06f3419ccc632f9348a3d1e08c381204000dc4419240cc80381f9846e48208e0582b1388ca8541515054262c0a882401c0b05633241202a6631178994c1bd3298378a834994c1bc883c0d04820b24d24914cb6513466cb651989a441986996ca331789a331508834120834996ca4c13466cb65261204d220cc34cb652612088268cc54220d048210c6526196ca4c240cc330d06194c24ca61106f2f088341208430ecca4c32984994c1bc34cb652e9309033134781a0c048210465260dc4c6526208fc6530930903b1b898ca4c11208fc7a32984ba4c241106e2f150983c08329749844178782a112c140b45122904803c1c13090330f044b4492090078381a0ce662d914561908828100700389c47e711f8ecea3f2d164a241200c0ca44089d4c23f1d8cc3c112d164a2492452082401e0d0451e8f056231106414080380130ca4c24168b258a89249148208fe7b3c1c0d0672c0ac320a5a2c962a2492452082401fcf0703419ccc5f2d960ac2b11888320a0401c00ca6526168b258a492282401cce068339988a360c829944c65260dc4c15329302a65309309037198bc441e0a968b258a8924914822504803c1c0d0673318cbe5b228f456231106422004819960b054261689a4520900783826120661e041689241200f0703419ccc5b228ac4619050200e0071388fce23f1d9d47e5a2c9549a41200c0ca480a9d4c23f1b8cc3c082d164aa4d249229041200e068228f4782b0c844200a0401c00986526120b4592c5349248a41047f3d9e0e068339605619052d164b14d249229041200fe78381a0ce662f96cb04e158642210050200e006532930ca2632930b4592c5549248a090078359a0ce66228ac380a3711064ca4c11194c24c240dc662f11054225a2c962aa4d249229046a2504803c1c0d0673318cbe5b228f456230c844200048198fc7e3b199a498411a0b05627118cca8541515054262c0a882401e0d0582b240cc90331793082401fcd0602f978b055271187c3d1b0d022070024120662f0f1a49015241106641200fe7833980be582b1387c3d1e08c220a00329a4441106120661117878b0582a160a850369dce46e35198a04c3b9b8b4592a944b55a2cd449a49a2d04803c1c194987733168b25528934994c1bc9a330e3293066153b998b4592a9449a4ca61226f339989a45198ac541c0d868320a75b8968aa5138954a23f38954a23f1da5904583add4b455289347e773b1c8dc662d164b459ac954a24d20d04803498659047e2c15098773b1b8cc65b2988b4592a9346f268cc392c823d160a04c19854ee76391a8cc65b2986bc5a2c9449a3799ccc4d228cc562a0e06c3419053b9d8eb6e33168b2552893498773b1d6dc6632d94c45a2c962aa51269329849241048030134661c5a2c962ab51269269248a4104813f9e0e0693419cb2582b11c7e3e1586414ee763ada8cc65b2986bc5a2c962aa51269329848a2910823c1a09a45198ac541c0d868320a5a2c962ab51269269248a41168941204fe78381a4d0673097cb2582711c7e3e1588c321108028120803801dcec75b9198ca5a2c954a24d3b9d8eb6632d94c45a2c954a951269329849240fe6f331607c330e3b9d8eb7235198cb6530d78ba5a2c954a24d2653091451bcce66198ac541c0d868320a5a2c962aa51a85349349245168941200f270349a0ce663097c8a3d1e0d85a250c844200a048200e00773b1d6e46e33194b4592a9449a263b9d8eb6e33196ca6230968b25528934994c248de4d0e2d164b155289369949a492282401e0e2693419ccc45158703613053b9d8eb7233196ca61af168b255289429a4ca61228a441dcde67331789a451b0b0381b0d06414b4592c554a241200f07086411f8d2653094098481d8dc662a13088ee763adc8dc65ad164aa512652a6f37134883319049dcec75b7198cb652d164aa5126932984a9bc9a441984a19047ebd1a4ca61ae9409848a4110763719cbc5426114883c0c861dcec75b91b8cb63aed68b2552893295449bcdc5f2f134983d198a846220901c0c00773b1d6e46a33196ca63b0d68b25528934994c255226f339989a45198ac54220d02994b4592c5449248a4104803c1c0d0673311456190543619047e3d1a6d26530974a14c241107737198bc55261107834190b05424113b9d8eb6e33196ca61af174b4592a9449a4ca61228d45220de67331789a45220cc561c0d0642410053b9d8eb7235198cb6530d78ba5a2c954a24d265309146a29106f33998bc4d228cc562a0e068321208029a4b4592c5549a49245208941200f0703419ccc5f228f4782b118642210050200e00773b1d6e46e3519acc65b298ac35eaed68b255289369a4ca61269145a24de673317cbc4d228f47833158a8461c0d86832130904414090401c00ff,0x400000400000000004000000000000000000080000001200008800000000400000000080000020000008012100000000000000000000000480000042000000000200000000000000000000000000000012414800000000281000008000000990881000000041100000348120180a507200000000804483d54880004880a00040010000000000021000400208200001610900c125038800000008000001548841120f3522000112010201001f808800a00088240400a20034d01010202810000fd101fc250440448010988a210040002957fc1148a240400888249e82a00000002800071000a000020029e80000a20824105802581c80201000210130040000002000101069808054100020001f880103f84a40480a804100a7a002c40e41004143c500053277b6fbdf803f0126809a21280000014000850440000000000000040021005200050101040a800000007c105004041140000204020000000025a00000000100838801044080008280000000020000a410a55ff80000021680014404201002001041597fe0b2d00001448080009100013200010908080148200001100200110000204cc040059000000000000000400809f05801102081400414802008006a7e208001000914b00404000b69f4000000002002027c16000908102800819004010002d3f220000a0009052c00a4a200224b69fd08008750a8020000001240001802371bb8058002c010908e053e819101108840944dc0294002800088006c2880894302bfe226f5e0800120c080042214800a1027e0588818467b56055be3ef6a7defb7dff8449540b514c048021e48df2c26ebfff03fb6955b7a0fe1542bfc495ff445a8b10643005062213f0156dffe5b480820029fe523042032337ab02adf1f5f53eefb7dffe021208a4a05a8a616827fa44b6050020f548efc7b709bafffc0feba556ee83f85282ffd0537ffc59057f8957fc29febff8a9e5a04d7fdfe3dadfdfebf5fff77ffdfedffa22d4f70f5bd7b9b842caa9fff5ffc23fa5a6a3fffd7859ff169560502a250041d101f10803ff02cfe7216042ce160b4e5bff97ff1a808696353dc214ff0d1684e082a7fd3798c00c4e08053e8262cca1be4005373dedbe680888027c030a7fafff2406cffbf8f3edfdfebf5ffeefdbfffbff0929e2c23e56406ffe54ff74de084fbe7577fbff7fffbffdf9efefbfe12b173737197c2165ff1d7fc02d3f4500b4fd20050212a21602d3a0088b35002741132c286f90d02be1ef5be144f827cac12c1e616ac5148204081181f08bffd66368102ff888b403ff4233f4eb99aec168500800011122120400022b508b6bfc165b4252c0101404d3f6a400e5b9c09beb3a00f0b735e9a9d0031d6fac04cc8c8aea9408020020a2b564216555ffcfffc10b6b20b32daffd8164b2ffd7fe642e14c2cb2dc9537ffebff4414b000a6514108fe969aa0b24425a7fa944d2c9fecadfffb9a809342c022009c6599592b30a4caf8ad8b8326665f1b6f405893a6fda81398967f2d0066604c6cde629154416160b4ed28a011106a7613e297ffd5ffd9c8429fe1695829ff0db3facd6ffffb358016d3f480404baf423e56ecfb5ae5fff56020b0b05a769450086906a7614f8a5fff5afff390853fc2d2b053fe1767f59adbfffe6b0010b69fd51009757a2c7d2b767f6b5d4bfffb00a8b0043016157fc5a55d0b22082d3fa81080126ee0b7bfcb2bef7c05a7d2160b4f96fff9d77ff9dda4dcbb9776506efe1a0afbafdeb37504fe8a58df53dc29fce29effffd7b6fffcfdda1459e14ffec36cfeefffcbd6076bff7fbfffc7defb7f7fbbfdffeefbffffffbffdfffdff853ffd70bb3fbdefffffe5d7dbbffff9fb760bd7feff7fffafff8fbbedfdfefbfffeeff7ffeefeffffffefffbfffffbfff7ffffdffffffdffbfffdffffdffffeffffe13e56c0ffb29b3fddfff57ffff9e82d3f77bffffe5767fafebbffff5f7fffe7b6c239fbedffe7afbbfbfdfff7bffeffefffffbffffffbf77efffbffffdffffffbfefffeffffbfffeffff0b5f96b7f853f6fff2db3fbea0b17efcf76efeff7ffdffdffdfddeff847fd72d33fddefffffeafbffffbffffffd7ce7edda2d5b9bcbcbcde6f0b16e6bff9ffd7fef08fab767dd3fffd66dff2f7fe5f7ffbfe6fbff377ff7fefee166e5b9bafff77fffebffbcfffbbfffefdfeffffff7458fb55bb3fbabbffff5e77fffeffffffbb6167f2dd9f563bbeff3defeffebeff7ffadfeffedbf7ffbedff77fff7f853faf7fffe5bb3f5bfbffffebbffff7ffffff5bfffdb3bbff7fffffec2d3faf7fffe5bb3fadfdfffffaeffffdffffffd6dbfffe777fefffffff60b57f4b767eaeffffebdddffff5eec2dd7f7effedfff7bfffff9f7beefefeffefdfffdfeffffffdffdfffffeffffffeffffffffbfffffffff7ff7fffffbfffffffbffffffffdfff7ffffbfffffdffffffffbfefffeffffefffff7fffffbfffffff7ffffffeffffefffffff7ffffffffbffffffffefffffffdffffffffffffd,0xe1a77bbdc0f649d64f54bd3ff4dcd27f48ed15b3d8cee3383cd4333ccc432efcaeb28fc993248c8d720cc7c31c9c6f319ec5ef14bc4170e5c30f0a7c1ab027bfaefd0bf06f98bde6f60bd0af25bc6af10bc1eeedbb56e98b8c6dffb732d89b4a6cf7b29ec99b1d2c4db06ec10affebc7ae4eb58ac6aabeaa7aa76a8f6a31a7fe9d6a72a98aa576921a4568e2a31e8a8a272880a126821a0527ec9f427bf9e5e7869d4e72f9c5670d9bf26dd9aca69099ee664994a64698ea62d988e61998425ff97aa5c996da5aa9666591960e57995a655a953253d94b2524943e4f893564c492e64b1926e48091c2451911643390a241c90464068ff63f58f4e3bd8e9a39d8e1a36c8d763518d063378cbe3218c4a3068be22e28b6a2c88b022ac8a8e2938a1227b89ca263893e24588f2230889621c884a20888021f687ba1e5876e1cb86fa1b08696199861617885c2166855e14b84ee13384a611a843a0fa836a0c282aa09b824607a819a055812603e80da01e803a0027fbdfde7f15fb97eb5f967de5f697d51f3e7cc1f267c69ef97b89ed97b41ebd7ac9ea97a71e927a25e7f79d5e6d798de597945e4878dde257859e0477e9dee7789dce7715db876bdda67675d957631d8375e5d6f7599d577521d3c74b9d1a743dd0573c5ce47341cb07255c7f71b1c4d70e5c2a7065c0c7005bef6f75bc76eddba36dedb6b6d8db546cf5b2f6c69b0d6c01af36b95ad06a75a786995a586929a28684da0667c19dd67459bb66b99a1662197d65a9955651991964118f463b18e263698c562c58a5627188861f587361a58536105832609981e60518025f997cd5f057ad5e5d78c5de976a5d7d7545d3173f5c997055bd16e45b3d6c25ac169e5a4568659bd663594163e58cd61d581d5f957815cc56f559d563157c55cd56855815535501530547951254194fa53bd4e753714c652e949d523147f51d1467517145450f142650593f94fa13d94f393c44ee93b04e6d38e4de53714d853574d253414ce531d4c452fb4bb52dd4b412c44ae52ab4a8929949e9260495d24648d521c48311f147851d847251c046bd1a1462d17f45dd16c4589158453513d44c5124445510343e10ee43850cf430d0b3429d097423507e41d906e4189059413d04640cd022406900b4004ff73fbcfe23f44fc93f00fb73ebcfa33e64f903e1cf7d3dd0f6b3d84f593d44f493d00f373cbcf263c68f0f3c14ef53bb0ee23b68ed23b1cebc3ac8eaa3a80e963a1ce7d39d0e6b398ce593944e4538ece3238a4e1f385ce0e3814dfc37ccdea3784dd93744dc83700db736bcda73678d953634d8535f0d7435b0d63356cd523528d4134e4d3034a0d1f345cd0f3404cee3394cd53330cc332e8cb032a0c9e3230c8231e4c7131a4c5a3144c4730f4c3530acc223068c103004bf42fa8be12f5cbcc2f0cbba2ec4ba82e7cb962e38b852df4b742db0b642d70b522d24b402cdcb2f2c9cb1e2c58b0e2c14afc2bd0aeb2b8cada2b48ac92b04ab42aa0a9c2a34a8329eca6f2990a59291ca3e28c8a28287ca162838a0527f09f327a89e027449c826e49af269499c265098b260097825c0967257c957253494124dc928246c90f24088f623948d823408c622f08b32290898223088121e486d218c858213c84420ec832209c81e205080a20047f91fbc7df1f4c7c61ef87b41eb07a31e6878f1e1c77d1dd476d1d8c75a1d4874a1d047311c907181c3c7031bec6f21b986de1b586cd1b146bd1ac86a31a5c68c19f467319a465f195864e190c63a18c86271878616182c60217e45ef17985dd17545cc16f45b216a85a2165458a160057715bc5651570554152c54314ec53214a0520145050a14044f913c44e913604ce13144bd12c44a6126c492122848211dc46f119c45e115844e110c43910c4426107441410304040ff03ea0f7c3d20f1c3be0ed83ac0e883990e443860ddc36d0d8c35b0d443490cfc3370cbc3250c6c3110c202ff0bd82ed0b942dc0b4c2cb0b0c2ba0ac82a90a842990a402880a0027709bc267097c256093824608f823608b42240870214082c20307ec1f307a81e207681d207281c106e01b006a019f065c18f061817e05d816e059415c055014b050c13a04c812a0484119044410804000f803c00e7037c0d703380c602f80b502b40a50270094023008401f007301ac063016c052012804200e803100a402100640110024000,0xe1a7864e173854e12f843e0ef832e0ab822e06b812e027801dfe77f1dfa77e1df677d1df277c1dee37b0dea37a0de5b78ede1777cddd376cdd9375bdd4f74bdd0f73bdccb72adc8b719dc47709dc036f7dbb76e5db776d5db376c5daf76b5dab76a5da77695da2f683d9ef672d9a7661d967651d923640d8e3630d8a3620d863610d823600d7e35f0d7a35e0d7635d0d7175bad6cb5aad68b59ad643587d5ff576d5bb566d57b552d52353fd4df52fd49f51dd45350cd4074f7d3bb4e4d3634ccd3134bcd2d34abd287493d21b47ed1d746bd187459d143447d0ff437d0bf427d07f416d037404cff33f2cfa73e1cf673cdcf0f3b9ceb73a1ce67391ce27380cde3370cd9f35acd47346ccdb32ccc9331acc47307cbfb2f6cba32decb532cccb0b2b8cabf2a6ca73291ca1b27dc9cf269c983258c927239c8bb224c86f211c8231fcc7c71e8c77f1d7c7071b7c6af1a1c66318ec613175c5ab162c56b152c523140c4d712cc48b11ac44b109c3eb0f2c3ab0dfc35b0cbc3030b7c2a70a0c25f08ec21b07cc1c7068c183058c143047c0ff036c0ab020c05f00bc00effabfcafe4bf6efd2bf02fb7beb6fa2be66f90be06f78bdb6f61bd62f4dbcfef37bcaef12bc02ef2bb96edabb3eec5baf6eb5baaeea3ba66e8fba1ae7eb9dae6eb99ae5eb95ae4db912e3bb8c2e28b87ae15b832e02b7e2df0b7a2de0b74adc8b6fedb6b6aeda3b66ed91b622d80b5e2d70b5a2d5bb54ed4bb50ed3bb4cad26b476d14b42ad01b3e6ceeb39acdeb35acceb316cbdb2ceca9b24ac8ab20ac7ab1b6c65b16ec51b122c3fb0dac2eb092c17b00abf6afbabe4af6abd1af26bbeaedababae8ab9aae3eb86adf6b72ada6b61ad66b4fad1ab3eacd2b2cac8eb18ac36b05abe6af1aba6ae1ab66ad1ab26ac1aae2aafaa86a96aa36a83a9eaa70a99ea5ca94ea4aa90aa30a89aa1ea856a0da8069f6a7b69e4a7729c8a7029b8a6c29a8a67e996a62297da5d696aa586957a53a943a4ee932a4a6920a43a905a3f68f3a3aa8dfa3528c9a2fa8b6a2aa895a232883a1d286ba18a85aa14a848a0fe837a0b681fa03e8049ff27f19fa27dd9f467c29eda7ad9e8a7999e367809dd276c9d8a75a9d427489cea7319c9671b9c1e6f39baa6e29b626cd9b166bb9ac26a79a766939a0a67899b665b993e634985660197d25e7976e5d197225ba96a258b95e2567954e54794d251f944650593ea4f093924da932e4b09286498923e48591ca467917a44f90fe42d90423f08f9a3dc8f3e3c28eda3aa8e5e3898dfe3768d9a34f8cfa3208c3e2fe8bb22d78b2e2b28a8228b89b625d894623188361d387161b1865a18c85f615b851e126844a10383de0ec83860d8832e0be82d20a2824208381e206a817a04280aa021804e0007fd5fe27f55fc97ed5fa47e69f8c7e0df747da1f5a7d25f417cc9f167c35f037bd5eeb7b61ec27a99e847939e3a78a5e1b7839df77771dd376edd787569d4a74d9d277449cfd73adce07351cc472e9cb17291c997229c8171d9c68717dc527111c38709dc187001bf56f9dbd66f29bbb6eadba06e5db8d6e09b756d71b4d6d11b316c91b116c19aee6b79ad16b21abf6addaad6a89a986a3da8769e5a6e6965a4868f1a3268a5a1f6829a0067c99e467399c566cd9a0664d98965cd968656994a650193764b9925645d90a63f58d863398be62c18976229868616d84f610182f602d8005fd57eb5f757d45f017b25e9579b5e157775d857425ce172b5c817165c356fd5bb96e05b496be5ac96a35a3d68059cd65c594964358b9624586160957e15eb57855d357115b656b55a2564d58355a55505515531549150e53dd4d553354b852bd4a5524d48351a944c510d43850a9419503d4044fe13e94f613b24e953934e0d3704d6d3384cad3224c353014bdd2e44b492b74a5d28e4a0527849b9261492d23c48bd226484520847fd1f047791c446cd1a04655183456514544bd12044290fa437d0d142fd0ab4269086414503d40b10154000fdf3f1cf973d18f173bf8ecb3a84e8c3938e283730d353400cf23374cb73258c683140c133000bdc2eacb482aecaa92a4ca742960a4d28b09e427249b7260893c24a491423f08eb23688ad226c875217082b1fe07e31f387911cfc72e1c686ec1abc69c1a1066518b05f4171c59f161852e13a04da12b847c10b03f60f843ca0e3c37c0d1c30c0a601bb0438001,14,5,0x3cf1f3c3cf0f3bfceff3bfceef3bbceef3abceaf3a7ce9f3a7ce9f39bce6f397ce5f393ce4f387ce0f383cddf373cdaf363cd6f35bcd6f353cd1f343ccff33fccef32fccaf323cc7f31fcc5f307cbff2ffcbff2ffcbef2f7cbbf2efcbaf2dfcb7f2d3cb2f2bbcabf2a7ca7f297ca3f27fc9ef273c9bf26fc9bf26fc9bf26fc9bf26fc9bf26fc9bf26fc9bf263c96f25bc93f23bc8bf227c78f1cbc6cf1abc64f17fc58f13fc47f103c36f0afc23f073c19f04fc08f01fc01efebbf1efbbbe7ef8fbe0ef4fbcaef0bbbdeedfbb1eea3b9fee6bb93ee0fb7ceddfb71edabb65ed8bb60ed77b56ed47b4bed1bb3becebb35ecb7b23ec87b18ec4fb10ec1bafeebcbaebeb87adaeb53acdeb23abfeadfaaeea97a96ea4ba8fea27a83ea03a75e9cfa6fe9b7a66e977a55e93ba42e8ffa3de8f3a36e8bfa25e86ba17e853a12e837a05e7ff9fce7d79eae7939dbe75b9d3e73b9cde72b9c5e7039bce6df9b1e6b39aae6979a0e677996e653990e62f98ae5fb97be5df971e59f95ee55794ee51793fe4e392ee49b917e437905e3ff8fce3eb8f6e3c78e8e3778dae3678d9e34b8cbe31b8bde2c38aee29789ee24f88de22787fe1df870e1af860e173854e127837e0cb82be08781ce05b812e03f80be01f800dffb7f4dfb77eadfab7e4df877dbdf3b7c6defb7b6debb7a0de4f78addfb774ddbf76bdda3762dd73755dd4774bdd1f746dcff737dcd772cdc8f720dc43701dbd36e8db7f6dcdb636d4db3f6c7db0b6bddaef6b6dacf6b0dabf6a9da8f69ada47686d9fb671d99b656d933640d8fb636d8cb630d89b621d85b611d8135fed7bf5ead79f5e2d7675d3d7335c3d6fb5bbd6ef5b7d6c75add6b35a5d68b5a1d67f59cd67359ad64f590d62b583d5ff57fd5ff57fd5eb572d5cb56bd59b560d56f556d54354bd51b542d4f7539d4cb52dd4a3525d483516d423503d3ff4f7d3c34ecd3974e3d36f4d6d35b4ced3274c2d2f74b6d2c34acd2a74a5d27f49bd25748ed22b486d20b47cd1bb462d183459d143447d10b440d0df434d0bf42bd09b421d083420d083409cfe73e6cf573b5ce2b369cd33333cc7f30bcbef2e9cb732c8caef2a8ca1f273c97b24fc89720ec7d71d5c6eb19ec633177c57b148c4cb11cc4270f9c3930cbc2c309cc21f06fc173043c0b3017bfeafddbe92f88bd86f50bd22f34bc86f00bb6eec9bac2ea0ba1ee6fb932e2eb87ee05b7caddab712db6b676d8db602d68b54ed41b4b6d1ab41acefb34acb8b212c67b14ac34b042bffafd2bdbaf1abb2ae6eb8badaab48acd2b1aac32af2ab2eab6aa8aa90a9d2a5fa936a3fa8529efa7629c6a6ea9a4a652981a5e296ba576956a522941a4a6912a3f68e6a35a8b8a28a888a1ca864a15e846a0d681da0468009f967d99f327b79eaa79b9e167759d8e74f9cd67259c226e59b326b29a4e669995663f98aa616981a5dd97125aa962a56b955a53694a6519941a4dd93064a1924a48191c645a913a44190d642f90aa41c900a3e58f4e3c28ea23938df23648d1a32e8c122e78b4a2b28a0e2728946237887a20987ea1e3873a1bc86ae18f85de16c856e14284c6119840e0f3838a0cd82ee0ab825e076816203e808e00c8019fec7f1dfb27e8df8a7dcdf5c7d19f377c89f117bf9eeb7b51eb87aa9e987a35e757991e5c7945e387879e097805df07781dd176c5d9c7611d687545d47750dd347491d1e7455cff7399cd072e9caa726dc8f7201c7171a1c5370e9c3070a9c1a7035c046fc1be66f5dbc46ed9bae6e75b8c6e05b736d95b5d6d35b3c6cbdb206c45b096c01afb6b79ad36b15abf6a79a8669c5a566915a386899a1c68299f567959da66f59a5664598665e9968657195664fd929646d91363f98e263258b5627188d6205871619184e60ed82d60758015fa57d95f397be5ea979e5e617895df17705d9975b5d457485d057375cd17315bf16ca5a4963f58155cc567156554e5503527d45a50a93e94e7135e4cad2f04ae128d494122948011c3464914a43c508c40f4ffd3f34f9c3d98f113b28e6d3888e053734d9c3598d2533f4cd932b4c863100bf82ea8b682d3cb0f2b74aaa29f4a22272497824ec91323708ac222885720487da1eb477b1d387231bc06ba1a2465818c460817d45c5166057d15a454514b04e712fc49911c844110443ee0f543980dbc3470c803080ba02cc0b00248073c12502d005b0034000,0x200000000000000000002000000000000000000000000000000008000000000000000000000000002100021000000000000000000010000000000000000000000000000000000100420000000000000001000000000000000004000000000000000000040000002080000000000000000000042100000004000000008400000000000200000004010000000000000000000000000000000840008401000000000000020000000000100000000000000000001000000082000020000000000000021000200000000000000000000100020000000082100000004010000000000000000000000000000000000000001080000000008000080000000000000000000000108420000000000000000000200800108400000000800000421080000042000021000000042000000000200040000000000210842008000004000000000001004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840100401000000000000000000210000100020008211002000000000000080020c0320041080400042108801080010040000020080210840108420000210040308401000210884208441084200844100002104020844100823084410842108421000221040108400000200802108401184000180100000000010000200802104200842028400000030802000001284000800008420080000000008401088212802200422088210042010c2000001088200800008422084200842008c0200003090010800200000080230802008c0108421218210846000420000200046000422080010842100421084000080110000000010000108000004000042008421004210000200402084210002100020084210046100006004000000000001008020084108021004a1000030040100000004a0080020842008020080000042000c200844208841084000884110821004220840128041100001082000002088010042010c2000001088200800008422084210042008c020002400061084230802108486084010000108420080000000200401084210080208400000400000100461084230002100000008400000000002000001002200401004020940010420104200002008c2108421084c00042100000000010800000000000010002108440080050040000c211002220402104200842000000000210002000000084000044108000084220082000420084400800000420004210080210021104230042108401088400880108420000210000100420084020002000400000000000000421084010042010401000010082000020088200000108420084010844000001000000040108421004001002100020004400000008021084210000000021000020042000c0008001000200000008c810042108020080000000000821000220040208462080210800000483084220880100001088221004108421100210840000020108401082008441088210042108421084a41044208420080220842108400084210042100000000010000100400100010802010020004211842108421098000002108000000000040000000000000800108422004002840000c01080001802110401110201082100001000200000108843088000804108821184401000100060004000802108000090610840008822004040802008400100013080008021080400000108040080230902208040004861884000420104000002108441080230844108420084001080008400000000842100000084200042100020000000080210820000210000000800084420842100421084210042008000000000000000000084420002000401084210840020c200842208802084200000210802104010880110821004011842110424208220042208422004220844108c220082100c2200401080210804100000004000042008421000020840108420108200802008001080200002108402008200000100000000200842108401008011082000001004000084208002104400842100001000021082210843184410886208c41188201082110441088210842100021004000804000001000210800108042000000804100441004200042110020080200002000020004210000200000004210800008400000000000108821004000002010421008021042110422080210844200423004210840318c420840108841080420884210c611044108801108221082000420000000002110821084210000000001080001042100841084200840000822184210844000400084631002200020008410882318423104000002100001080200840200001008220842108421004200800208820088210842108400084010800008001000000000010400000010842200020004400040000020000000102100001000200802000000004000000100400000200800100000000000800000001084211040000000084200840008820084010840210400004000000000000000000000000000000000000000841180010842100000000000002108441000200842108421084000040200420084000802108401004210084008000004210000200400080210842100001084000002108021100210800108800000210842008000004010840108400000221082210822088421042000001004000000308022004220842108021080010840000021104020000100020000020886000421084000000000000084200844100020084210842108420000201002100420008220042108401004210000100001084000042100020084210840000421000010042008440084200042200401000210842008000004010840008000084411084210422088420882100000004010082008003080411044008421084220042100021080000000110821080400004000400088200040000021000210800208020000201040100000000200000000000000000000019042190240886310c210884a00422108422884018c44109841098c1908418d0518c842108321063410831082110c641884118c241048210841094221844310463008231042318c63108610884110c21108210908411042211831044408c8311422094a0088801084218849494c61084418c8328c8318843214a63084208483198a4114a219064210631000218ca21084219c63280421086120c45090602146218c422104210c82088620882210c621888218c42184432106520c6428c621044220c631902318c4210842108881884210c6218862090a53882500c4310482290411846a18c630b00500c8440da73892818c4412c221382b188631a021084211042100421088020a8232084218c4110dc2088e24948719043208610902208863588411086210442088440206510c2318c851052458c62211080886008c21084642006520c6421062108212084318c6408c6310ca2108420084211102188421048210062104001886228483100851846318844204420886318882008830884318c431082a1004120863010c12082310d4410c61600a03048823527124e408443288621048208c62209c11ac22588631a022004211082100423304a4108434100300842110a3104220094108c8210863104221b842088e2490653844310c82184240882218d630844218841184231942922c63110881086320c42384421082318c61188221904040ca31046340023084630104420842008211852a490e000c04405a8088020a807108e1004430846200423185021886001061188221902211041088421000010422200221086210421108200004010c401042310400104200106320c451908410c222886210c421848318c6310c220884318c632206310c6320843108621a4431842208923088611884020441104212084210841000621146210ce210084090400840318843108221004729064088420004318401184231888318842084611042318c2210422104811146410c210106210c03004c310c441044418ca219082084a110c2210c2469021581610906420c214884318482184691206130049594c7104a518c442004210c4410c6320841084e318c42210211082218c031884412549200a1180880b4451004150102488201948310cc52906118043214430a0851046208441108040902228c0410c214250609c21184475842200c02518680804320442104421046408c6118803184642886218c41004400044210c2208461088410800008441084020002000420210421886410ca420c82214a2210421082109061104621146210ce22086210c621044011ca42044210849414832082318c23288646902b02c2120c84184291086410c4308d23418212892b298c320c621042138c64288282144118c84188612944418c42210411082210c222884310c82108641846318c42188220900218c23188644086310c62210630880108443090620084319082388221086308861108621a42218c410844918c231880108400204a521042188420806218c6310842184421846110c4528883308871984338c631084320ca5110822104518c84184430044008420190a220c6210d04218c411082190210004211062190422106318c6118c8310c6320c4310843404421046100863194a120801000631044610c270902000c83184431a0431802311066108e2184201904018403014a11082000c6020c421906318c6200c4110821100000044110461190a320443090a320864208631844308422008010046310c811088208442108410008429864190831102208c6528c4410c621110110c6528c4218c6208422108010040000003008020088518441088820842108001100440002020c421088311042190841086318c632046320c4218861088800884218c2108442000631882008c431882208823084620802019082188221884222023108220880000400004421846110823104410884210422004210884420c42104410802208420001041884408444084230888108c210840000882084641844018464184231000100002184841082108c2320440004000004318464104240904208821000842084010c020846110c2308c0010401180600880008060000202106308cc51804208820094610844000822000012108421484190432084420c6318c0218c63210641086110c2318800090410844310883084030842210822190421904418841110211884110820000821108428c451086418c83114a1084620042208c22080000886508844008a2104440042100820000031888320c6119884008411040128841088001082000024210842908320c432084420c6318c0218c6319083208430888208c40004820842218844184201082110c2110c8210c8220c610888108c430844100005084851088520ca311442190631904110c010882308820080022146110882008a308464004210000208003184411084208462084421042210422100211044101001184020846208002084001084100822000211082108402000200042008000080200018f3a4e3394e428d49310c8314721a4e943a3079cc5215272994a49cc4398c6290a9318ca5152339c862988518c47b9ca4a9076a9076a1cc73bca220e4530ca428a04824e61c24b51d234a106314ed588c6214cb614e90a50839cc6294ed59406310a6419a8510e531083298c51904418a2639ca76b865318c529983718a25b0b19ccc93952f544b87c0a9512725184a5a0c7394ed71045318c529988114c51b4ea19ca628c519ccce1152f518f13624f2a546392715104c2246240c00098e920e67414c4318e75b48540ca529984794ad30964194c3190aa280a4394844a8a040cc52186418c309452370cca618cf991a64b1263aca29a08a1890308426424a51cce831493190c321542710e52112a120a384a2d50d06531f378cc96256b89cc831ce43ada619505194a662466294e82ad26190c420c8638c6421066520ca499495a90659cc849486318a5294a81a8ab114c8194ab29c852154320d44119461994819947390cb3856a29c4629909294c5198c6214a43208132c4350840000053a0a329564214e6190ca19483110631086108c653106440ca31886710c626bca40a5e7285062018428164285423140031d263a18210cc9398c7590a21186509c8738ca3180043212531d0c1086649cc63ac85108c328503310e518c002186530c63220432904219c6208481100220001aef6335a6b9a26674ebdbd2a969aa484560d38aef20ace71a4d5ac811a80000000,0x5dc330870cc89c320c70a831c230870a821c232670c421c300870b821c300870b80dc300870c079c300870b821c2e0370bc21c2e0870b821c2e0870bc0dc2e28707021c2c1e70b479c2c11708045c201170ac23c2b1570ac0dc280370a831c2a1e70a821c230c708c0dc291170a433c291970a431c2800709489c2808f09c33c2703709865c2711709821c220870840dc250870ac21c2208708445c2f1170bc0dc2403708c21c2408708c31c230c708c0dc2203708445c241170900dc220370840dc2203708465c2219708421c220870840dc1f0370780dc1d03707c0dc1e03707421c2d03708045c200870800dc1f0370780dc1d1e707c79c1e08706c21c1a22706c79c1a15703445be20c6ab421b2f15702445be037705831c05086f68bfa3411e8c823b4b086cb911a332268c845b4a4868d079a310c7064bfa3311e8c40fc1803705ccda431e6d24cda42086a2889c191e706045b48086d1c21b46086d1445c17086d100db43086d0821a8937705831aac086cb431aab19705821b2c19705831aaa0c6aa431aa8086cac0da1f156d2465b48156cf4219e7036d0421b40116cfc0d9e64468c111a3008679489c11036a20459e4036a7d11c102a704c219e337f040459e2036a78c1c150867840da9d036a7089c121e6a1d21c110c703c79a8711677c0da9a1167780da8622703c459dd036a140da9903677045be603676c0da2f116f940d9da0c6a9479a12156d440da0f1168b80da0e0868440da0d0368300da0b086c9c21a2008687845a1d08687045a1b08686845a1811685c21b2611685821a7d086d3055c0c377038ddc0d086fe80db24086c8855c0c086c8421b200c6fa855be9116c7c31be83770246dc021a700449bf911e7640fa9700667c21b3e086fe141bfb1e705465bff116fdcbfbfb11f04c65bfe116fd821bf515701421bf30c701055c051ee90c47b3d046fc80f9d800667431c0416702023c12006670cdc03266ffc21bef1ee90825bfc08ecf00fa9600666c65bfd22701889c04086c7845b1d036c6c21b1a19703845b19116c6089bfe116c5889bfd2f6ff07bc11196fa447a84086c4c0fa95226a10a9bfb1e7040a9c132a705465b3c086cecedc11226a040da823b703cedbee1e6fe831b21226fe831b20196c7c21bed036fb099bf7156fcc31bef236fe035bf0116fc865bf4196c6465b182a6c5c79bf6196c5899b152f6fd479bf42f6fcc55b1d2f6fc879bf1356c5cbdbf0246c54bdbef196828bdbed1969e80dbeb156c30bdbec196c2445a75086fac55a6b0c6c1465be9116fb421a7b226fa8cdbe91169e831be70369e421b11086c4065be8116fb021b0f036c3821b0d116c300da78086c28cdbe8156f9c45b090369d87bc0f196f9c47a811169d421b0803ea0c21a730869c821a710869bc65be7116fac21a6e0869b045a6b036c1821b0522676421a9403675845a2e036754319d80367500d9d30367480dbe44468b511a2d08679c219e5116790219e3116788219e111677c0dbe6116778459dd036f9421be62667440dbe5086f940da92036a44219d00367340d9cc03672c0d9ca0367240d9c81e6f980d9c60368b079be50367140da90156f84ddbe3376f880dba3036e8821bc8036e8455be1086e8021b9f0c6eb455bac116e7431bb8376f806dbd7166f5849bc711e84823bb7006d540dbaa086f1941bcc1e6f3855bd4116f14bfbcc11ef3c55bd3116f1021bc3156f6831bd9156f6821bc11eed8823ba9046f000fa11006d5031bd9166f7423bd0006d4cddbd8266f5021bbd1eed8425bd108eea00fbb6006d4865bd2336d8845ba7336d840db7f226f6c21b9c226f640db9b086e680db99156ea421a20036e9855ba7086e9421a1e11687421bb5446f2ca9bcf086870dfbcb19ef3845a1b086ed021a1a086ecc0dbb1226f40edbca1e6df845a18086df4edbc911685c21baf11685821b7c036e6065be3116e5c45b96226f4c45b94226f4845b912f6f447bbca156eb047b8008eeb80db90226f280db7a226e00a9bcc1e6f2cf1bcf306f3855ba8036e9079b7e486f2855bc9226f2489b78036de4edbbc1e6f2021ba01e6f2021b9f156e7421bbb036ee899bc5116f0421bbd1f6f1825bbe116f0065bc2156e5c55b96266e5479bc4156e5089b932f6f0c79bc2156e44bdbc12f6f0079bbf356e54bdbbe246e4cbdbbd19674445b8a2f6eec55b87116dcc0dbb92f6ee855b65086ee445b6a086e040db8f036e3855bb8116eec0db8d036e300db8b116e280db76036e20cdbb8156eac45b87036dd07bbc9156eac47b78116dcc23b7b036e1889bae1e6ed455bb6116ecc79bb21e6ec445bb0036d7c21b7d036ebc79bb41e6eccbdbb22f6ec479bb0086df0cdbb6036d7521bae156dec79baf086da055bac116ee821b67226eb4cdbac116d9431bab036dc40db70036dbc0db6e156eac45bb9036db40db6b116da855ba8116e9055ba9116e98edba5156e9cbdb77036dfcbdba5336ea4bdba7266e94bdba6336ea0bdba4156744bdb771eee6823a63056e140fb68006e0ca9b9a116e64cdba3156e8865ba1086e8001b9e086e7c21b8f086e3855b9d116e4021b8d1e6e3021b8b036e280db89156e5c55b961e6e8455b940e6e7035b9108e98815b8403ed9c01b82086e2089b8c226e6c99b9a1e6e6465b9c266e5cddb96226e44edb953b6e5879ba0116e4c7db9f1eee7423b6503ee1c01b81196e48bdb90156d9421b86036dc40db702f6e200db6f2aee2079b8e036db8bdb8d156e1c45b86036db4bdb8c1e6e2c0db6b2f6e2845b6a116da879b89156e1455b84116e7855b83156e0821b81036e0c0db82086e04bdb7a226e00bdb7e1e6df421b7f2aede911b7e2f6df40db7c486e0055b78156ded11b7a116de489b7b036ddc89b781e6de4bdb7f1e6df021b770c6da031b67086dd845b750c6d9855b65086dd055b65086dcc0db71036dc089b76036dbc0db72036db855b74116dcc0db6d0c6db00db6b116da845b6a1c6db021b72086dc499b68086dc099b67086dbc21b6e156d9421b6d156db021b6b036da80db69156d8455b62336d8c21b5f336d8889b60116d78cdb61086d7489b5f156d7455b5c116d6879b57116d58cdb5c2f6d68bdb592f6d60bdb57086d4821b542f6d5879b54336d6c45b531e6d4831aa40c6a8c89b511e6edc55b50156d3c55b4e116d34219fd116ed445bb4116ec821bb008685445baf08685045b4c08681c21a0608681421a0408680c21a02086804bdb4c196828219ff196ec845b3e0c6cf489b4b1e6d2821b48086d240db47036d180db45036d100db42156d24edb402f6a0021a8a2f68a879b463b6cfc65b48116d1c45b42116d0c21a890c6cdd21b4b1e68ac31b3a2fed2847a2b03ece40db35036ce021b41086cfc45b40226d00bdb412a6cfc65b3c116cec55b3d116d04bdb40336cf4bdb49336cf0bdb3b196828bda802f68a889b3a1e6ce40da292f68a079b382f68a0bdb3f2f6d20bdb471e6d14bdb4415ecd845b35046cccbdb321e6cd00db311eecc879b432f6d0821a7f036cc021a7e0869fc0db300869f80da2703689889b2a086c9431b29156cbc0daf0196cbc21b24196ca80db23156c0445aff036bf80dafd036bf045b2e036bec0dafa036be421aef156cb021b1c156c040daee0c6c0021aed196cb421b1b226cb00daec156cb40daeb036ba80dae9036ba055b2b036b980dae5036b9065b28036b8c15b2a056ca40dae1036b8045b27036b7c0dade036b740dadc036b6c0dada376ca047b0408ec0c0faf8036b64bdb2e19ec10219fd036bdc21b02036bd80dad6156ca80dad5156ca40dad4036b4c0dad2156bfc21af508685445b2608685045ab2036b1c0dac6036b140dac4036b0c21a0708681821a0508681021a0308680821a01036c9899a0a0869f479b260867fc15b25116c8c45b24196c8831b210c6c8045b23036c440db10196c7c45b13036c3c79b0e036c340db0c036c2c65b19196c6079b22196c5839b1e0d6c7423ab2056c700fa7b006c180db0a1e6c3879b1b086c4855b1e266c64ddb18226c74edb173b6c6079b21116c547db201eec7c23a7a03ec2401b05196c50bdb131969e80db08156c9455b1c1e6c4845ab1036c1c21a730869c8bdb0a0869c421b072aec2879b100869bcbdb0f196c2445b080869b8bdb0e1e6c3421a6c2f6c3045a6b1569ac79b0b116c1831b05086b0421ac0116c480dabf116ac40dabd2a6c1099b03036bd00daf31e6c080daf2036bc455a69086abc45b11116c40edb00156c0421b0e086c2ccdb001569a021aae336c04a9b00116c2845b07036ac079afd3b6bd455aff116bf845af9116be8bdaf52f6bfcbdafe1e6bf0bdafb19ebe045af7096bd0bdaf31e6bd821af222ebcc79afa2a6bd4bdaf9116ad021af1116acc45ab4086bc445ab30e6b0423a6103eabc01ab7116b8899af0266b5499acc3b6bb445aee116bb07baed0e6b0023a60056af00faae006ad4a9aef116ba8a9aed2f6bb865aeb196ba415ae8006b9c45ac7116b1845ac5086afc45ac4086b0c45abb086af80daba086b086dadf1a6b7815ad6006b3465add056b5401acc056b5059ada006b2c65adb1a6b9457ae4056b4c01aca22eb8c33ad908eb6015ad204eb4401ac91eeb4047ad703eb3c8bad0046b3847ae2006b2079ac72f6b1879ac5086af4edac6116b0c45ab9116b0845ad61e6b5465ac1196b0021ad4086ba079abf116af40dab008eaec23ab92f6af80dab8116b3479acc196af045acb086b9c21ac82f6aec79ab92f6ae821ab8196adc65ab5036adc0dab6036ad421b0608697c219fc036ad021a130867ec0dab30867f8bdab41e6acc45a5c0c6abc45a5b0c6ab855ab208696421a58226ac821ab1116ac40dab008695c21a562a6abc21a552a6ab821a5408694c21ab008694021a4f036934459f30867c0219ef0867b8219ed0867b0219eb0867a8219e8086c0445b001169a431a8f1169a031a8e116ea821ba9086bfc21ba7086bf821afd086bf021afb086be4bfc1911e89423b3a086bdd11c1822689445b39086ce021ba6116bd445ba5196ab421af0086e8c65aad086e8865aa7036e7855aa4116bbc55aab196a9021aee156a8c45aed196ab021b9b266aac21aec196ab021aeb086ba821ae9036b9c55aa5116e6821b99196aa821ae6196aa421ae5196aa015aa7196aa421ae108ecdc21ae0056a9845be4086b7c21ade266aa021add086b7021adb11ea8823b36086b600faa12f705c57aa2086cd40d9c4086cd00daa0036b3455aa7036b300daca036b24cdaa511698ca9aa511698821ac7266a9421ac6086b100dac211698431a8f116e3c45b8e3b6a8c65aa4086e3021b89336a8c45a600c6a38cdaa42a6a8c45b88226a9c21b85086af021b84266a8889aa1116ccc21b321e6a8021b31116cc021ab7086e0c21ab6086ad421b82226a5c79a94116a4c0d9c4116a7c45a9e116a6021a9b03677021a99086a680da8608ea6079a9e1e6a74bda9c036a1479a9b116a680d9db1e689045a991e68d8bda9803676879a21226a5479a9f196a5845a9d1e6a7045a9b0368e4cda960368dd21a950c6a0c79a9a116a48219d00367340d9cc03672c0d9ca0367240d9c8086a44bda921567440d9c61e6a4445a231e6a4045a221e6a400d9c5086a4079a24116a4479a9911688c79a3611688879a981e688445a90116dfc21a5f116df445b7c08684c219fe0867f0219fb116ddc21ab211697031a8f11696c31a8e116dd821a5908696079b750c6a3479b750c6a3045b7208695c45b71086958a9a8f116dc021a552a6a3845b6f08695021a53116db821a5008693c79b6c086da40da4d156a3c45aaf03693045b6803692c0da4a156a3845aae03692445b670369200da471e6d9855a8d03691879b66156a3031a8b1e6d900d9fa1e6d8c0d9f90367e00d9f7086d880d9f60367d479b600367d089b601167cc45b5f0867c0219ef0867b8219ed0867b0219eb0867a879b5e1e6d78219e8036a2845a8a036a240da89086a2445a860368bd11a88446a1cbda86086a1445a850367680d9da2f6a2089a842f6a1c79a86486a1031a810c6a0cfda88086a0879a85226a0c21a80226a0479a822f6a280da2c0367140d9c5036a0045a8003689c0da262f69fc79a7e03670845a7f03670445a7e0367080d9c12f6a240da5f1169f421a1308699021a630869880da7d1e69f4219fe0869e421a780c69ec55a7c0869dc55a7a0869d865a7a0369d40da740369cc0da722269ec0da710369c00da6f1969e80da6e0c69b40da6c0369ac0da6a0869cc99a790869c899a780869c421a740869bc65a761169d421a6e1569b421a6c1169ac55a6b1c69b431a690869840da5c0c69a021a6003696c79a7c0c699c0da5a1e69f031a661169ec0da5903696031a6508684c219fe1569a421a4c1169e421a4b08692821a5e1569a021a491169e021a4808691c79a7715699c79a7715699845a7403697445a73036958a9a691169c80da552a69a045a710369500da531169c00da5208694445a6f0369400da4f1e69b421a6a0369380da5f15698421a4c15698c21a4b08692889a6408697855a6008692455a6208692021a4726698c99a620369740da562a69840da552a69800da5403694c0da520c69440da5003693c0da4e08697cbda5f11697031a4c0c692c31a4a08697455a5111697845a5b0c692431a480c691c21a5908696031a46116968bda5d2d69440da562a69700da552a696c89a590369500da5303694831a5103695c0da501569600da4f03693821a57086958a9a4c26692c21a552a692499a4808695099a4a08694c21a5019691c21a4f03693489a4503670089a440366fc0d9be0366f431a430366f00d9bb0c690021a3d0366e831a3f0868f00d9b90868ec0d9b80c68f821a3a0366dc89a410366d889a4119690855a4333691021a3933690c89a410868e0cda420868dc0da36336900219b50866d0cda3f0866cc219b20866c4219b00366b40d9ac0366ac219aa0366a40d9a803669c0d9a53368f4219b50866d0cda3c0866cccda3b0866c845a390866c4219b00366b40d9ac0366ac219aa0366a40d9a803669c79a381e68e00d9a50868d899a391968dc79a211168d879a21086d700db5a086d640db583368d445b55036d5045a2e2268d079a332268c889a314868c911a311168ac31a254868d121a331168b479a2c1168c00da2f1e68bcbda2e1e68c0bda2f1e68b40da2c2f68b00da2403688c0da220368840da2a2268ac21a290368a00da272f68a80da2608689c21a260868a889a251168a421a2811689c45a2608689021a2308688879a2411688c79a2111688879a2108688489a121e683cbd9f81e6838bd9f72f67d831a11086834ed9ec3367e0cd9f73367d8ed9f52f67d445a0b0867f4ed9f519683821a203367d4bda201167b865a0608687845a1d08687045a1b19687c21a1a33687c21a151e687821a1803685c79a1b2f686879a1903685845a181e67b4bd9ec3b67b00da14116854799fb1167a421a1311685c21a1411685821a1303684c45a1e1e687445a1c15684445a20116864cda1122684079a181e685c79a1633682ca9a0b19683865a0c156834cda0e08681ccda0d08681821a0526682c21a0408680c21a0208680445a09116820cda0c11682879a052f681089a073b68100d9ff116818459fc11680445a000867f8219ff0867f80d9fe0367cc79a090367c879a080367c445a070367c00d9ef1e6818459ee1e67b445a052f67b045a0411680c79a021167f499a021167a421a001e67ec459fc1e6850459ff1e684c459fe0867f0219fb1167ec799fc3b67d4659f81567dc559f63367e4cd9f51167cccd9f80867c0cd9f70867bccd9f62a67d4219ee0867b4219ec0867ac219ea2267d0459f21167c4219e81e67b4bd9ec2a67cc899f03b67b0559ef1167b8459e81167a4899d91e6758bd9be2f66f4799d52f66f0319d8086750ed9ab3366f8cd9bd3366f0ed9bb2f66ec459d21166e00d9c43b66ec659d508679ccd9bb2f679c459ad196734559b8086794459e408678c459e2156798219e13367980d9dc1e6794219df036778799e22f6784799e0036774459df03676c459de1167740d9da1e66b0bd9ab1166a4ed9ab08676c459dc1e67040d9da116698219da116794799e411678c559d811679c459e0336760899d71e677c799de1e6774cd9d22a6748559d515674c559d4086740cd9d53367500d9cd036730899d203672c0d9ca0367240d9c808673c219ce33674c459d10367180d9c51e6730bd9cb266740ed9cb086718459cd116708459c8036714459c70867140d9b40366c8459d00366c40d9b01e673c0d9af1e67380d9ae1e6734459ad1e66b0459cc2f66ac459cb1166a4459ca1e6724459c4266724459a608671c799c1116708799db116718559c31e6768459c50367080d9c1116704799c23366e8219b50866d0559b83b66ec659be1566f4559bc3366e4219b33366fccd9bb0866c8219b13366f8219b03366f4cd9bc2a66ec0d9ad0366b00d9ab0866a8899b80366a40d9a803669c899b60866bc219ae036694799ac2f66aca99b42a66c8999b11166a4ed9ab3366a8659b01166b4b59aa116694459a6086688dd9a411667c0d99e036674799a11166800d99a126678cd9a23366843199b086674cd9a01e6674cd9a31166707999b1e66682199a506664899151e604ca999826665c4556f0c4e9c319140860483191308604455912116040313a62a66605591111603c313a50c4e90a99971564384580e0855b82156d0c64342180d265840653c3154e88993c219583c4556b15642045806506658899051e600d419951564104580222640c798012264087980022e4ac899011ee160797ff15d8342335405452c110b903bf6c00eed156400457fe1e5ff4313bc2263fc455e01563e0457f70c63d4217f50c63d0217f4336564bd9502264a879855034514898f21e5fc0a9991266630fd9652a66409998b50658c999941966294196119663ca9991266624558ec115fa899993196620318eb085fa4cf2c42fc6bc8b9291a66485760b11d77c333bb08cd481514a0442e00efda003baca998c266624558e8115f9c9998e19661c318e7085f98cf2c32fc6b87b8541a6634573ba11cd443360a08d778151490442dc0efd9003ba8cf2c22fc6b47b5dd15cee4339280c639823853085f90151480442d80efd8003ba5312c4154ee00d0b24c4b0c893b71155a80d0b14c4b08893b6115f3c0d0b0544b04455690c4ed40d0af1155a0313b40342b8455670c4ecc0d0ad44c510899861ee614475dc115598313b203c5040d0ac44c50cbf1401ee610235db08559575142484500455da11558c313b10342a4797cd114958312ee0342a07994e113f5c215d9034d3c7994d116144215d8033f5951185116140215d7033f55311af1e575855979033f51311ae1157540cfd34c46b4bd5d41566000cfd25446b0455d30c65e00cfd111574831977033f40455d10c65d80cfcf48c5108b9831e6608455d00ce5f0319750444f00cfce61450d1113b2f66043197b44c508bf13b03e5e80d97411573c31972033f2c5597d115739211a4115734455cc08572ccd1a1115729211a02a65fc455c948467cbd5c8266601519524846787995708571d611971e6558215c61157140d2af334674455c44846712128a114ab83197e484a1c455c3034ab4215c23365b88997d1144e80d139484644cd96e4846408997e114ab03196f033f2431971084aad210ea11570431970084aa8cd977115700215bf1156f9519512a65e4899781e6554455bd2f56f0799540856ec899721156e80d2a90856e4455b8034aa121265114a9c3196f2265cc215b70856d9850d51565c421138614350559700844dc455b5034a98452a51565bc455b4034a905596e1156cc451360856c9319651e5588553a12a65a499964154e81319632a65b45539f2a65ac99962115585319612a65b4455604c6650659602a65b05539e2a65b0558d1115f2d319934c6648ed96b154e74dd990154e713198f2a65a84555f2a65a8558cf115f253198e4c6634ed969115578dd98b1155753198a4c6621319872a5840993c21155683139b26583879559194f045539a2a65a0558cb115f183139919659c313982a6598558ca115f14215580c6324217c419659c215573b6590dd962115558313972a65a0999661155543139633cb04bf1ac2b658c9d96115d820475b10ccec02334e05451c110a403bf1800ee83f6594455540c4e54999600c4e5021553115548313932664b0898c61e5f0455391154e40558c5115f003138f2a657c9995c1155403138e2a65784554f0c4e34a995d0c4e30579260ccebc3138b054518110a30c4e28a995e0c4e243138811e13c235b00855300efc5003b9c471a808d6bc2154b03bf1000ee62a6568455490c4e1c475ae1155203138603bf0c8992511551c7984e0c4e14455460c4e10455450c4e0ced95d1155103138211550c3138111550831380486619139831ec4d45560411d6b44553f0c4eb80f134034289239854466088b1351156b0333ad0c4df82134d0444cc0cfc2616611759811156ac313ac0344c9512c12a582c993ba15580c313ab034284a9929264ee455924115ef4313aa034280993b71154e0993b6115ef0457bb0854dd312c11e54d8553a903427c797ba154ea00d09e15648c457b9034260899221e5ee05560203425c55921115ed80d09644c4bcbf9591ec4c44784d115ed58512f2f44c07984c226480797b41558040d0952a6560556000342505591f115ecc0d093115ec0215354c65600d0921557f4455340342448991c1e5eb0552ed0342088991b1e5ea8555fc1154cc0d075226468797a9154bb0452550341d1511ac2a577c993511156a82134c033f04a98542657745595311612c215a9033f00a95d6086554995d411655c45956036550dd5c83756f1311ac1e56a055951033efc8995211569c0cfbe48465cdd95211569961197375660cd326113ef4215a5034d2d2195344655c99593113ef0215a444655844fbb08568c0d34a3f6544455a2446554a958722461c455a1083ee9119542a60944584a0856800cfb92646a00cfb815652845849033edc899481e612021349033ed85594611611c0cfb55d44a9119503344c48994c44c4a87b13011e52c4594522651079846084d200cfb426653c21347033ecc559421161140cfb21165380d94d4c653c0cfb10c64c421344033ec03192f084a880d12833445c791291564c82134303449c212a10344983192e03449478fae084d0878fad084d04cd94a113eb0bd94e113eac0d3402364f47d93b1e3ea8559370c64d82133f034a804993a113ea40d33e33651078fa8084cf52394948650c8b93c0ce4d41129f48650844fa7113e980d33c3365042133b4865002133a2f4a78799390c64d07b29e1e3e9031933084ce40d29d1f64e078fa3084a7044fa2034cdc899371e610431930084cd80cfa1084a68cd0ff2264c879840084cd4cd18f084cd0112992264d87983f084a8c0cfa02264cc7983e0c64b42129b033e7c7983d08448c0d1223346387983c3346187983b083e75211851e60e820f9c22460c20f9b33460879839544614bd94d1160e00cf9a1e60dc55930083e640d2981e60d820f982264c420f971160d40cf9633499c79297083e54798320c64b420f94034a588917f1160c4bd17c1160c00cf9248434ccd92f084484bd11f084490212950844800d11e2f60bd210d23364b878f91084cc47982e084cc00cf901e60b45592d083e3c7982c084cbccd0fc1e60ac2132e1160a80d32d4c64b0892e61e494c553773f64b031376224b9079251154dd4892e31e494045532154b884524f1154c4313743b64b0455300c4dcc313721154b8313714c64987906e034170fd92622648c4506d03416ccd9221e41b0555fb034168899211141ac0d05944c464bf92a1ee5304711b1141a9851192f652c7911a034460790691557e40d0582a64a4555f803415ca99271e6464555f7034158cd5f62664a08992411419c0d055114198315f40341508991e1557cc0d0533364740d0521142d42152c0854ac7906403414531929034140790631557c44552a03413d319281141880d04e1e4184555f0034134555ef1154a40d04c1557b84552803412ced9261557b4455270341280d0491557b045525034120555eb1154900d0471557a44552303411879522034114dd5f6114275219241142704509b0854807908f11547c7908e115478cd9231142344508c0854707908b1564704551b0c646cbf1a41ec45c4991811c4b84508a08d67c0f32c003b94cd9201e42244551a48647c4508811421c2151933647845518486474795171e42144524c0c6468790841154540d24b11420c215144c649c79513034104bd91808579d219192a544c455e6265488215e526545ccd91c1e417c552eb0340fccd91b1e4178555e41154480d02b3364687905d154ba84524a0340a8cf8c61b6458572e61262b83387605617811249336440458ad22643c46f8c08d6782150f03c68c00ee23f6318898c50c61d531912085434999112264382150c3364508990d03542ca990c196428458ac0854288d9130962ac4794a08be2c0f59d03542400ee1376440659091162a82150826643c2150711541855881115410318740c61cc5588011540c318722fe524a99062262e87b8b81e62a45587f1154083187108ccac0f2943361f8999080c61c0cd86f0c61f4215011561f0455000c61b88987b1e53fc3186d4c63e0b18f22ae3c49d8ec2363a07b9481b6378698dc1262a046f8a08d6700f32a003b79138b72a63bc7b94711e2d4458a72363d4898f40962984794608be240f59b003b75438b71e6514498b4113e207b1a11b6374698da12629446f8708d6680f329003b70998ea196360458a33863dcc38f32fc6807b9431b6388698d7196358498a211e2cc458a108d6640f328003b6cbf19f1ed660558e609628022f8503cc9c00eda2fc6787b32611e54c2589f08be100f597003b64658d3116270ab8c82763d87b19d1a63a4598e511e5042359603cc9000ed83fe31cbf19c2363907b94011d6542589b03cc8c00ed72a62fc7989a1153f4a98be1e6264454fc336430454fb3363b8a98bd1e625c454fa4863b4458952763446d8d015cb904989311be083386c08cc841585d0449200f19a003b59218eb4863a8458923363a4658ce2fe5489d8cf1b6334698cc15cb8c4989111be043387a08d650214f90561701124703c66400ed548639ccf908336398bf9801ed64c332e209624022f8005616c1124603c66000ed4336394658ce0853dd218e41153d8558791153d03186b3761f8cd86f0853ccdd8cb336328214f22fc65c6d8c81a631c4988f11bdfc2359203cc8000ed30853c4898c90353c0214ee1153b4454eb3b6318454ea336314214e811539c454e61e53947988c33638ccd8e211538ccd8e1115388898e027645c8d90b22e41c898df11e4f8338780561681124403c65000ed2115381318c12a6458454df336320a98d0266334454de226374454dd3b62fc794db5062f8794da48631cdd8cc1e5365518be336428454d7336368794d6486365218d8115351218d71e534c4588b346424cf906336358bf97f15e1dc498bb11d644454d20ce1a82331f0561641124303c64c00ed1336354a98bc446350cd8d3115340bf93d2661ec7b29311e2c84588a08533c0f31e1e6224454ce4862e8bf93c2a61dc7b2901e4908454cd0c61a42331d03ca3d619494464eccd2932262c80d28d3f650cbd93a2656542159048e2e1218b32a56448b29011563c338b1044a315193c4464e4318b05864d511938334a140d28b3b6268994db506264dd8ae2653691188f37624ccd891265365518983b5361518992f62b0654d72f62ac555062653fc4588a0862200d8863fe23cbd8a5265359118a43b53547989644628c99892195351118a226534c6588b3862b4c18aa2fe2a4bd8a11ee2246988d1953484724208e21c0f885006209118a02262411189f1553d8554ed3b6224994e52f6278a98944e53611189d395354bd89c1953411189b2a41000d8842648dc0d8832652e47922a1552b4452400c61a04523f0c619d218793761e84523e0c6198ff8792fca287b93712622046f7d08ca480f31c003b40cd8801148f0318654861fca98771e621c4523b0c61912187e0c618d2187d33618821239336188cd87c1148e0318614861ec792370c6180558681153100d2353b61d85586711530c0d2344861aced86c156198454c20348cccd8750348c8214c03fe1acbf2871ee4d84988611bdf02358e0852fc0f291003b38cd872156194454be0348c1218712fe4d4a986a2261a47b8b11e6214558641152f42328803ca180d22f4861c0cd8630348b92186f0c6188214bc37618c214bb3361b8558611152e80d22c4861b4898601e52e40d22b2fe4d0998601eca147922a11e2c0458840852e00f28e2fe5f87b93312620c46f7b08ca102122803ca2400ecd0852d49985e0852d09985d226170214b30852c465859116208214b015616c0d4af0852b8454ad4c613c88f8c033de8fd84f1e612454f8b033de4bd848223e282131b033de079847153e240cf775d4449118553361348911b034445131121ee1304711a113e2088f87084c640cf7626615021318033dd4998522260a421317033dd099853153e1421316033dccbd3151e612c54f84033dc879844084c4c0cf712f610c0cf700c609c21311113f5c0d8510361415183a223e0855826114c400cf6f223e040cf6e4c61500cf6d4c614c54f80033db088f7f084c3c0cf6b0c60942130e033da831824084c340cf6937613c31823084c300cf68033d9c31821084c2c0cf660c60802130a033d943181f084c240cf642260780cf630c60642128203443cbd1102244b855828084c1c0d10e084a040d10d0c60600d10c334c5444fbd48612c44fbc113eec0d84a1e3eb82183b1e3eb42183a33612444fac113eac0d8381e3ea8558410c60fc218372fe0b07b11012610847129113ea42384003e0f40182a4860b02183c33611878fa80860d921845113e9c44fa60360d4cd8440860d1218431e60cc898331e3e903183e0860c80d82e0460bc0d82b1e3e8c2182d1ec9f44729703e0b444fa20360c1111032f447c88f914c61488981c033d7cbd842034c1921829266070213052260780d3042f610488f7d0c606c21303033d742127f3360a0bd8402243f821302336058890fd084c04cd816084c00bd83f223df021283033d70bd83e223dec31817084a000cf5b2f60f42110a034420bd83c48609c2110903441ccd8242f60ec20f5848608d1183a083d5ced826083d58cd8222f60e5518232f614479838033d54bd83715606c20f540349f820f5322609420f5226607020f51083d407984a033d38bd27d2249a420f4d3061401181a033d308981f1e60d020f4b336078bd8332f60c831817083d280d27c226074798311e60c00cf48486064cd0d10844180d10444440c452fd08442c2127b0844140d1024460bc452fc486060cd0d0034404bd82e084bec0cf472f60b455817083d18bd82c084be855816084be40d1002f60ac212f81e60a80d2f7034bd8cf7c115c94c4706e0cdcc42371a085be4156920459b40f64b0058946d814125e28cd80c115e248980b3f5f04897c00c5cc0216f64c60400d6f526603c8980e035bd0cd8122260340d6f32a602855808115e200d6f2236044477b908c1b40f719035bc401623095e1ccd80c15601c45786035bc08980b035bbc456ee155d743172f085bb03172e085bac5575c0c5cb4216ea2fde7099804225e787b79b1e5e145575b11dd483172c085ba40f68c335d68998060c5cac216e8335ca831759155d6031729085b9c897281e5b98317574c5fdcb17f02adfbc9d7ea235f9c7b7b81b5f74597db125e104706c08dd440f7180058851379a2a5fb47b7b711de6045783235fd4897f411ded82306b03dc5c01620095e094379a1e5ed4497971141a87b6491b5f70597d9125e044706908dd400f71600587ccd7d8225f94557d6115dfcd17f330dfc4bf6481ede586d7e1165f54557d4125df847795115df42374f03dc540161e2fd91c7b74e155f90477bd0d5f4c2577c08c19c0f714005874bf64626df607b713095dec2306603dd300161c155f40457782adf0c8d7f21ed914697e8165f8c477b208dd2c0f71200586cff7c22fd9107b7b111dc442577703dd240161a1e5ec0450b5085d1c0d710085c3c0d70e3359242170d485920997ce085c31517ba48591c997cf1e5ef02170b485918bd70a5858fc797bb035c2421708035a20cd645085c1d216444859e4317cd085c180d6874859c821686035c14997a51e5dd8216e4265e9079775085b8ccd80a085b88cd7ec265e8c79773085b85217eb115dc4bf7ba275f2c6d7ca1a5e8457251125dbc470640cdc9c23704085b80156910459b00f642005865217e9335fa0657c8085b7c9d7c91b5f1c57250125db8470630cdd5823746055a401166b03d90401618485f99217e5115db4cf806335f90bf7cf11dc0c3324f095db023062055a3c1166a03d90001617335f8c657c8155d5431726085b74dd75a335ca80d6dc375f18cd7c5035b6cbf63f1b5f0c597c2125dac4706108dd140f7020058580d6da225f100d6d9035b5c456d6085b50ed7c1085b4ccd7c0085b480d6d1085b40216cf1e5b392163f3b5ee8217015858fcdd74e335c4c4509d085d100d700335c29217bd445ef099703114270216ff445eec4509b085d0c0d6fe1e423c457421e423845741335ee44508d2f5ec04508c085d00ff79c235eb47d7941e422c557ac115cfc317aa035a14ab796125e4c4508a085cf8cd7b41e42244573d485ecc4508811421c2173c335ec84573b485ec421739545e3cbd6841e5e48557ab3fde387d7911e4214456830c5ea479084115cdc0d68211420c217361e5da0cd7e2335f84216cc335f80216cb2760548d80922e014897df11deb833725055a381166803d8f001615225f78216c9505e9c99814085b20cd7c32a5f28997c7085b1c897dc085b18ed7a51e5b11417a41e5b0d217c2375e84796c2545e90cd808115b00cd7d91e5afd217d8485f5d217d6115af5217d51e5af04576734601ccf804335f50bf7ce15dc904979f11dbf4456bb0cdd5023735055a341166703d8ec01614485f4c456ba335f48a97a2445f44cd7d0115ae0bf7ad225ca07b68b11de404576608dcd00d6b71e5d94216b6485e78bf78f265c907b6811e59985575311dccc216b503da0111794335a2c897900359f8bd793225c440d6fc48de712179622de3c5778e0459f52379b485e54996fd22da045778d085bec1167c1eda1111792155e31117913359dc0d67b3b5dd8896c4505dd4cd78a225b0d1176b375dbccd76e225b0951774375b05517752f5e20556c02f5e1c456ee225b9845766085d900d7613fddacbd781225afd11780375af879772445dfc8976d155af51177e225af055767345e24c17862fde14bd77d1edd9459769155aec4766608dd8c0f760005d791177c225db0556ba445dec456d63b5d94896ce2f5de8a97704e5b0511779395af8bd778155ae1117772a3d7821762225aa87965a035d7c8964d115a5431723085ad00d6640c5c88216b303598d21755375d5831721085ac80d662035ac4ff7552fd9e47b7ac125d904705f08da280f6fa035ac001613335d7031720085abc0d660485d6cbf78e265d50897531ede347976311d9e83171f085ab80f67803597d2175a0c5c78216ad485d64cd71d035978cd71d035ab0cd7580c5c70216ab03597121757225c6c796aa03596cbf7ab225c6c7b6771e59684778c115d882367f035aa4bd7420358e9117410358e521745375d180d6384458dcbd7471e5d00bd73f235cd05568a0c5cc8ff7451f5d107973e545d0511637335d400d63648dd492174f265cd48b73315d9e8116750358d52174e485d340d634485d300d6332f58c8797432f59d00d6732f58c87b67411c88023683335d2c7973b0358bd2174a2f5ce80d62e485d24bd7390358b45567f335d20797380358acbd7371559c479736155c8c216563b5cc455722085955217263b5c9c55721085950cd73008594cff7262fd9c87b7aa125d844705e08dcc80f689005848cd72d155c8021652485cb0997241e5d805571f0859452172b335c7821650485ca83171d375c78cd729155c702164e485ca07964d0c5c6cbf7cd1edea44975f11c1742367103d9d80d658005844ed71a485c09117013b5c10cd7192f5c4111670155be8316893fdc087d700125bf0ff7012fd9c04720803da18cd7162f5c3521715445c30996fd1e5bed21714445c2c997031e5bfd21713445c29117091e5bf9117080359bccd7122f5c1d21711223d79117060c59d80d66e2f5c14ab6e41edb506d6c9165b10471fe08dad0156a703d9580169d3bdb8cbf6d3265be46d6c8165b0c471fd08dacc156a603d9540169c2fdb74996e01b5b1c596c211c7f0236b2055a940f654005a6d516e32f5bc8a96e2155b007b6f61e5bc4476d208c7e8156a403d94c0169a545b4c796d1085ac4ff6dd1f5b70496b7085ac07b6ea1b5b18596bf11c7e4236af055a8c0f652005a64556bd33dbe0c16f02fdba47b6b61b5b30596bc15db14556bb11dad4236ae055a880f651005a60bf6e81edab4576de0d5ae8231f7055a840f650005a5c796d8375ab4216ac2adad81169f155ae08b6f71f5bbc7b6e71a5b7c496d711db3c236ab055a800f64e005a58c16ee2fdb987d6d61edb384764d03daa801695225934216a9045a780d6581f5bb47b6e5125b54476cd08c7d40f6a8005a50791e9035a7499692035a7099691225a400d69b035a680d699155a344575e035a605568f035a5c0d696115a54556790c59c8216702f5a147d67e1e404c791e5615a311167d375a04cd6802f59f09967a2259e0796751e404845674445a20456730859bcff67d2241cd8568b445a1055677485a28bd6832359fc31671445a1c7d67b0859b8791e1485a25116861559d8bd6821e4044791e0115990316563b59b4456630c5954ed66c3759ac456620c595031653115984316571159803165226599c8966611597c316512659a831650085978896652259746564f1159703164e2259342165b2259342165a31593c456590859604563a3b592c456394858fced642375904456380858dcc563e0c58a8ff63f3e58f8cd6491158d9216482658ec4563548591c99640485918216330858c8456311e58c0cd6451158bd216440858b44562c1f5890796224858a4996252f585899619225861216281e588c21613035848ab6161e587d216272f5878556142f5874556172f5871216261e586cbd61a03584479227194f005536f0c4b7c898811e5d743136e2262007975c0c4db55160e2a58409960f0c4db05587e115d683136b1561f4457594c583879226194efc553690c4b7931610194ef8553682261e87975611488c312dd4c583c993bd114888312dc3f5838898791e5d5431367264ef431366335808895fb1e5d44895fa2257e479750545820cd5f82a582c9960a22580c555f6115d38a96092257d47974d1557d04574c3357fc7974a2257f8555f2115d20457470842d1512b90842cd316081e4090312be4c582c895f11e5d18450210c4af53160a114080312bc3f5820895f01e5d14cd5ef224aec4501f334ae8895ee114079212b92257b44501d2257b04501c3357ac8960411406c895ea3b57ac2101a334ad8892b51557a0ed5f8115d1121603224aec4509a2a57bc45743084264cd2ba1e5d0845080484ae4797411141fd512b9115d002107e1e5cfc552ed1141f4315fc2fc6447b0ff11e0a04573e09578c2312d03cbd400ecb3358047973d1141f1216002257f44507b115cf02107a4857fccd2b61e5ce8cd2e81e4880450793357f8892b5115ce079737154bb04507703487c457360841d9316090c4ac8cd2e8224ba4450183357b84503c4857b44503b4857c0dd5f11140e9515ed0840e4552eb1140e0315e43fd7c0bf1901ee4c8495e711c3f8255e208c4580f2f4003b28cd5f91140dd215f82257bc450364857dc795e61140d5215f64857d5215f40840cc21032224ba4450312fe5f47b18f125794470fd095784231150840c00f2f3003b24cd5f32257a44502f264100cd5f22257a0552ea1140b40d21e0840b0bd5e32a5d28795e22f4ac0795e12f4ac0a973a3357f0895e41e5cc845017155625315b0225678995af3f56c05559d2256705559b225669515b12a577c995de1e56a8995dd155660795a915565c315750849e9110fb0c5634315740849e4455d90357600d5d7335748795cc085700455cb0356fc795ca0856f9515a82a5758995d522574c215bd265750455c80856f1515a711571c455c60356ec895cf1e5714215ba2fc3ec7b5b311d7382313a03d7040d5b90056c8cd5b31e5734795b50856e0ff5a62fc9e0475b508cab9212751e570c552ac0856d1110f33fd688bf27208ca9c0f5b41157080d5b6114a94451364c56c5115a8155621315df4457585558744569c895944c5779115d54c5775115d415564cfd5b1225649115d30c5618315853756c0315843756bc315832f57443158148d771115d022d6b4795ac0cd630315800443e9855db4443e4bd5ab0c562c0d0f844d768bf0f903d6280d57e22567c5512d0343dcfd5a837569c795a6085688455a54856a8215a14856a4455a411568c0d5a044573c3157c33567c551160343d9115ce1544540d0f5445734dd59e485649115a6375650cd59d2f576511278154a483158e3fd6487d5a5125640cd59a2f572921599445724a95911e563d215984457209959348565d115c71e5691115c61e568d115c50349dccd5962f571121595264101115c3154a100d2762f5709112752256380d0f44443cc315730849d00d0f2485635115c10343c4315720849cc0d0f0335615215843f5625115a23f562089583335609515842f5761112721549a8bd5be4456f4a9587225618795a14456f1115bb1e5681115ba2255f03557b0955e40d27130575cbd5b90455e1115b80d55e8255770349c0bd5b72255f44526f0855d80d26e08c9bcbd5b66155d4555730843b80d0ec6155d0555720843b4210ef0349b5115b50349b1115b415495c0d26b4456cc550cf0343acbd5b21b52ac572270cd28021473055048113f73355304550f0e55c45554b0e55c08956c1555282150e1154340d4713b55bc8956e1154300d4702255b40d46f08542ca954c085424ed53c2255b0215050351b8795040c527c2146c1e540c3149e0851ad515592655ac8955a0c52742146a335270455011153f83149b0851a4795351154b0210b4035255513d71154ac210b3035250cd56808524c0d492085245515362655a8895691e54e0214902f523c79537035238895630852340d40c0352302148b03502c89564085229213fd1549582140a035224dd5612655788955608519ccf5592fd4d89d5601b52a85722611c0903349a08d22021466055040113f603cf70013cf3f55889955d2255502146515554c214642b557c5753211d4a8454f90e55703322308c0841540f044fd40f3db004f38cf56b2fd5a85749911d21c3955b0cc88823020055038113f403cf68013cd1153e0214f53f5564794f40c526021462335270454f30351852155a26526431497085180cd5582a5554454f203517ca95521153c40d45e035174214f02fd5a47b52916555c473d90e55442301f03d2180d45c004f30454ef03516c214ec035164895311e53ac214572254c0794ea085158214552254bc794e91552a4214541153a00d4532254b8794e7085148214511554b4454e4085140b15462b55147b3d811d4a03953d08c0780f485035134013cb2a55100d44c2fcf5c8954c11d49c3953c08c0740f48403512c013ca22552c3953b0351280d4492755047b3d611d4980f483035120013c92a55080d4452b553c9b54e1ed59c475250e54e82301c03d2080d444004f20df54d2fd5987b52419d5004753f0e54e4274a708c06c0f48103510c013c72fd2987b53e08d2940f480035109115653b5490df4a60952902101a0351fc8d54a1ed590473d308d4840f47e035100013c63f54d82147d33523d1153826521c893d91142682147c4454dca9529115480210990351eccd3d81e547c45080484f5c7951e1141fccd3d61e5475513d72f54d44551c0841f87951b1141f43153303501c7951a1141f0895341141ec455190841e8cd4041e501845079224f4c455161e5454552551141dc0d405115450210763354c4793f20850f5215301e4fc42143c3754c8793f00850eccd52f1e4fbc554a80850e9515300350e4793ee0850e021437114fb00d4362fd58c7b40411d0242301803d1e80d435004f148952d114fa8214343354a0bd51f1140f1215274454784503b3754a84503a335498bd51d54549cbd52c1e5470210392f546c450380c54480d402545478450372254a4450362a544c450350840cc795200840c8bd401225024450313054ac254a30840c07b40111d0182324c22548c795181140bccd5222f545c895211e5458bd5151549284502d035000795140840b0ab4fd1ed3ac6d4e01a536c473f20e53302324003d310014b53bd3f0bf4ea22543c6d4df1a5368473f10e532c2323f03d30c014b42fd3d0894f91b5378694d911cfc0394ca08c8f80f4c20052cd514fc2f5428a94fb19535c7b4e911cfbc234c603d304014b21e5425514ea1e53a00d4c03fd3d07d4f312533c0d4bf1ed40c6d4dd1a5358473ee0e53242323c03d2f8014b1195350df511305420bf5021ed3386d4e31a534c674dc195348474cd0e53202323b03d2f4014b02253e0794ef2fd4047b4bc08cfb00f2390052bccd4bc0352ecab4ce095314654d026d4407d5071ed400594f71253b8474e60e531c2323803d2e8014ae305418bf4ff2353d87d4ed1ed3944723703d2e4014ad2648dc0d4b82354387d5051ed3f8594f51253b0474e408cfa80f4b70052b0793e80352d8212282254f4454cc0850c4cd53c2a52ac9957111532c214302a52a89955c1153282142f2655c05553b0850b8454c90850b46555b1555442142c3352a4894a81e5318314960850ac0d3e91e53144740808d2880f4790350a8793e811d00c234a103d1e00d429225020554a20851dc0d3ff2f4f44794a30351d8bd3d122500c554a10851d421474034ff8794c4154848213e53f5280794c3154844213e4485260fd49a1e530855210084f8c5520f084f88794c1155258213e1115300ff4982fcff47b53311d448454bf08c05c0f40d004f10cd49e1e52f85520c084f812149d2652648949715482c213df485270454bc1152eccd49b1152dc213de1e52d80d3e7335215214844451f4fd48833520d514842f5255113fc0c5034ff47d2fcff02320703d028bd491445240994872252187947c44523d1148e1e51ed1148d2251e8594791251dc0d3fb305250bd48c0951d91148b1651e049475034fe8bd48a2251f8793f91151d00d3f811cfe4bd4891ed15c7944d11d0f43943108c7cc1542703cf940141b2fd158bd44b2a51cc4743c0e50c0231f20550980f3e4005068bf4622a51984743b0e50bc231f10550940f3e3005064474551151283942e08c7c00f3e2005060794491ed1507944811d0e82342b0550900f3e100505c794471e5119514561e514c454393b512cff4621f51847b46b11d0e03942d08c7b41542303cf80014162fd1a87b43719d1905746311d1804545c0e50b0231ec0550880f3df0050547945b1e5168ed4371150d8454350950a8114200950a41141f22d1c87d46e1ed1a44945911d1404544008d0d01542103cf78014142fd13cbd43f1ed0cc4741e08d0a00f41d15d0781141c034f9c7d46d1ed1a04945811d1384543e08d0c80f1ea00504c451e81152d40d41b2a5048454b4035068a941022503c454b30350640d4181152c80d4171152c40d4161550380d4150852bc214ac035050313fd084ff0bd4071e5008451e42250107940111403d1140c124ffc4500e084fec55072335024bd4061140351140b114030213fa1540a52140833500c213f9114ff8213f84850351140a154788bd4051e50005501611477c893f2114730313e53f4fdc893f111472c313e43f4fd8dd3f5224fc0451ca0c4f8c451c90c4f88893ef114fa4313e1114718313e6224fb8451c50c4f80993f4114710313df154fb0211c2224fcc253e8154fa8313de114700253e70846fccd3d8113fb1213d7113facfd3dc374f6c44fea334f59513d7083fa4313d0113fa0993da224f6444fe7083f9420fe4224f4844fe3094f4420fe2113f84893d31e4f2cbd3ca2a4f3c893ce1e4f24ed3ca034f10553cd114f30453c5114f18211b2264f00794a0154b402121d2261d879731154b3c2121c154b382121b1561d4457302261d07972f11527c55873115cb8898721e5cb44549e544f04a93c3264f084549d1561c04572b1561bc4572a085271313c1264efc7949a154b34212182261b079727154b30212174c4f0c993be154b2c212164c4f08653bd115264fd3c12261ac79726115260a93be11525c898681e5c8c452120c4b60fd3c022619c79722114844312d73f4efc898661e5c84452100c4b584520f0c4b54898651e5c804520c0c4b50a93be264ef44520b0c4b4c55863115c7855862115c75313af1e5c68fd3af115c6479718115c5c79716544ec0a93bb264ee8893ab264ee4893aa115c5045713115c4021495085250cd3b41e5c3c45493115c38214921e5c3445491544ea4a93b8264edc893b5115241513a8264ed84570b115c282148f115c242148e224ec479708115234bf0ea1ec6384782708d6342148c03c4fc00ec71e48204548b484b9c7970611481c312ee115c14214894c4ec1213a91e5221213a81e5c11313bb484ee1313ba484edc454874c4ee5213b6115c0cfd3b01e5c09213b5115218454853b4ebc45484334ecc45482484ec91397c224eb87b3ad11d6304548103c3a51397b2fc3a07b3ac08d62c2147f5d65e9210e81156280d0e73f4ea4ed3a81e5c044547d115c01213ab1151f1213aa115bfc456fe0851ed213b11151e9212e71e5be85736f11d624454730ccb4022f42054d6c1120603c63000ec633ce44cd38b15cddc456f90e4d94332cf054d681120515ce405538a0ccb3815359044810fd391224e3c55376115bd9313a6115bd4214713b4e9c993a5115bd021470264e902146f085bcca938b085bc4153a33b4dec216ed0351b4796ec154db84546c115bac796ea154db44546b544e68a93a2224e6c5536c1151a8cd36b115ba0456e50c4da8214683b4e80a939d224e5c4546733ce68bf9512b4e7c5736911d620454660e4d90332cd08bd04153570448080f18a003b14fd3a12a4e7089395115194553942b4e785737511e098456e00e4d8c332cc08bd00153560448040f189003b10cf3a22fe5e45736811d61c393620ccb2c22f3f054d541120003c62000ec311518c456de3f4e68796dd154d9c45462374dac456dc0851852139b2a4da055366115180dd3992a4e58456db08517ca9393115b682145e085174216d92fe5e07b8251a4e604718708d6182145c054e480ef3c003b08456d8085168216d5035160893741e5b50454573b4e44893731e5b4c454563b4e4045455334e3c55372115b48456d108514c893711e5b404545211514455370115b342144e2c4e10ad3831ec6184782408d6142144d054df00ef3b003b04dd38c2a4e082144c2fc6149938b11e08c2358408512c1537b03bce800ec0264e284718308d60c2144a03bce400ebf054de8214471ec6084782208d60821446003af8a9380085114ad38d274e247b97611e084235810851101537903bce000ebd384e20bf9751ee0805737f11cdf82358008510c1537804cd840ef37003af0bf3601ecdf42357f0851040f35f4465d0ed82033cd802157e044d780cf361ee5cc4717f08e0740f57d0350f800ebb334dd0791fe1150f5213733b4ddc791fd1150f0ed3751e47f04543b334dd8893721147e9513730850e4791f91150e0454371147dc214362fe5c87b26711c9a42357c0850d40ef34003ae8893701147d4214321e5ad0451f30c4b60fd36f1e5acc451f20c4b5d213673f4da4796b21147c4312d61147c0312d5115ac4ff3672fc9947b93011e06c456b008c9a80ef33003ae4cd36d1e5abc451ed0c4b512136c2a4da0893661147b0312d3484dac456ad115ab0cd36a115aa0211ea224df0456a708509ccd37b264d94456a6085098a9364264d8c456a5085094893a3154de8216a4115a8c21423194d8855392085088216a11e5a7c4757b1150802326803cd74791e911d5e84541f08c9980f35c1e5a78451e81e55e4552680c4d740d2642f45f07981a1155e0795771549983135c1e55d80d263115a742141b2a4d6c9935a115a702141a2a4d5c99356115a6c21419264d6421418085a68456990850586535508505421697085a500d413153d082117a2f4d248932a1e4c6c7931a224ca479319544d38bd3182a4d48993511e4d3055327114c5855326114c5499350224c94793142f4d18892f21e4d1455322114c48bd1771e4c443113f0343904534f033f5951171033f55513414445853134e153d0421176224c8479310153d00211754c4d4854f3f0845d1313513f4d38893201e4c3cbd30e1e45cc30f3c2f45c87930d0c3ced111711e4c3030f3a1e45bc30f391e4c2c30f382f4c287934d0c3cdced30a033cd8bd16c1e45ac453080c4bc4bd0e3224cb079307154bd4ed318114d2d2134c2245cc20fba2a4c384534a033ee4bd15c3345c879342083e75211711e4d0420f9c2245bc20f9b5445c445340033e687933f154cd8312a3083e64bf32f1ec38c47343114cf823335044ccc0f123004cb52132f3345dccd3481e4cf420f98484d1c89344083e5c4533c033e59213463345b07933233498479331083e54cd166114cd07b25e15ccc84733103ca70793390c4a6c20f94034cc0cd1562f43740d32e334d148916b114ce0bd153114cdc0cf920c3e3ccd0d91e4541313500845a0bd2611e498830f340c4bc0cd32c2f4d0c790e2154bd0bd1661e4384552f30449800d1652f4d080d164444d040d163484c80ed321034589111612f4d3c793402f4cfc8d31e154c70312913fcc807d34b1e4cf8572f2334ca40d16048ccad213282a4c7c8b31d0cca201125f03457d2132703457921326484c940d15d2f45707934a2f49780d25d334c907933b034565213232f4ce80d1580c4a38bd3390c4a24cd3221e4ce00d1571e4cdccd30d083d612130c083d5d2130f3b4c4020f56544c300cf55154c0c31283083d50ff30f2fcbe87b307124c18470e208cc08112ff03c428012f7484be8cd319083d4d21318224c3820f52484c5c79305083d4521316083d4121315484c500cf4e22498820f4d2fcc447b2f9124c10470e108cc04112fe03c4240cf4c004bd8cd2f9114c00112fd334c4c89309083d2c88f5e0c4a0020f4a034bec790dc044bf00d2f8334c4889308033d20bd0d80c3d18bd336224c70793030c3ccc0d0e0334bd4bd335224bd07930203437ccd2ef2f4558892f31e4c040d0de334bbcbd0dd1e4c000d1552f4cd0790dc0449700d1542f4ccc792ff2f454c792fe484bc8bd332034549212f1334bc0bd2fd154964bd0d81549600d0d72f4bf0210db03496cbd331034968bd3301e4bec30f312f4cbc792fa034358bd0d91e4be4552ef2f4cb8792f80343687932d114bdc79150114bd88985f1e5a4c454120c4d6c5585e115a483135a0c4d64454110c4d60454100c4d5c5585d115a44313560c4d545585c115a402140f0850383185b085a3ccd2ed224bac7968a1e5a244540d44c3547968811d5d44540c03c4f9130d41e47944757411502c0f13d1e5a1c451e41e5a18552ee1150280d1e3154ba445409034054bf0d31ee0647968511501c232f103c4b079073115019212ed1e5a0c450720c4bb0bf0d21ee060796821150142325903c4ac0d071154ba045404034050bf92f1ec34479013115008232f003c45079012115005212eb1140a4312ea2fe4b87b0d01e40444540008c9600f1130340a0796790c4b9c0d010484bb879676114788892e81e59d04500f1e59cc4500e334ba44500d1e47844500c1e59c8453fd03402ccd2ec224ba87967111405879670154b9c453fc44e5c47966f11d5cc453fb03c399139701e478047572114fe80f0e51e59b8451df224b7c793f7194b400d1de264b987966d194b3c0d1dd194b380d1dc224b78793f6194b340d1d8264b907966c194b300d1d7194b2c0d1d6264b8c7966b154b74453f5034754552dc114fd00d1d4194b884566a03474cbd669224b6c652ca034748dd2e52f59a4892da194b2479665114fcc0d1d0114fc8ed2e6114fc4ed2e4374b8c453f0114fb8792e0114fb4992e2084fb0453eb1e5990451cc0c4b60fd2df1e598c451cb0c4b5cfd2de374b7479662114728312d6114724312d51e5984451c60c4b640d2c71e5980451c50c4b50992dc114710312d3115978211c22f5974652d2314b4879659114700bf96f1ee4b447817115960232570846fc0ef31003ae079657154b64453e60346f879656154b60453e50346f4fd2d03b4b3c79655154b5c453e40346f0fd2cd3b4b3079654154b58453e30346eced2ce154b54453e20346e8456530346e479652154b50453e00346e0a92cb154b4c453df0346dc456500346d8bd64f264b48211b5115930312d1084f740d1b4114b1c896651e592c0d00a1e59280d0091e59240d008544b04a92c4264b0c0d007264b084564703401845646034015312c52f590c0d0044c4b04892be1e4f700d0031e59080d0024c4b100d0011e5904552bd114f6c0d0004c4b0c552bc114f680cfff4c4b0845640033ff8fd2c11e58fc0cffd154aec453d9033ff0552ba114f600cffb154ae4453d7033fe80cff9154ae0453d5033fe0552b7114f500cff7374b00bd63e084afc0cff62f58f4892b4033fd4cd63d1e4acc552b1114f480cff1334ae87963a113fb1212b91e58e444feb3f4af8dd2bd1e58e044fea544ae445637083fa479636113fa0992bc224aec44fe72a4ac8796341158cc20fe51158c820fe4224ac479631113f8cbf96e1ec3f047816094ac0230cf083f880f2ef003adcbd630334ad87962e1e58b044fe1224ad44562b2a58b87962a114f400cfdf2258b0892920c49a8bd2a3224a44792835d43387927a0c44f9750cd1e49e43113d44c338792af08caac212a903c4e1130cd1e4a98232aa084aa00f1371e4a98792ae0c4ab0212a7034a94792ad084a90212a40c49a421262033cc1110cc2f4a083112c44432cbd2810c49643112b034324bf0cc1eca88792a011ca682129803c48478f91084a5d110c51e4a6421124223e44bf0cb1eca847929d11ca542129603c4800cf90224a55212a31e4a705529b083e3c30f8f0c499c21261033cbd112a22f432031114034319110c52f432845260444a84bd0c7034310312580c444c0d0c3154a28452780c4a1cbd2a01f4a3478f2e614a511129f374a40cd28f2f4a3065288154a184525f1e3cb42125e444abc4527708497585293444a7831285584a7d21292444ab8312842f4a7478f2c484a44bd29c234a3855289444ab47d28b1149d8bf2821ec32078f2e11c9fc2127e03c41878f2d0849f4bd0ca08442cbf2811ec31c78f2c11c9ec2127c03c4140cf472f43088927b484a0c55280083d1830f462f42fc8928a0c49940cf2b2f4a6c892891e4a0030f31444a68bd27f444a64bd0c21149700d0c11e49e0312750849c91327a1e49dc232740849c40f0ee44c9e47926c08c9cc2127003c3b47926c1e49d82126b0843bc0d26d0849ac892871149d40cf2a444ab0892840c495d752ab1e49d0310e6034301752aa1e49cc310e5154994452722f4a607927e22499c7927d083ca5112a91149c425264083ca0cd2692f4a5c20f27444aa045270083c992126a444a9c312572f4a587927c0c3cc5212683349987926f1e49b8212632249847925e083ca47925d083ca0bd26033498820f271e496820f261e49707925a08436c0d25b2f42fd112952f49ec4525b484964cd2581e49b5112a61149b02125a444a95112a415495c4526b26489c5521d1148180d1de26494c79249154870452050347745521b1148100d1dc3749505521a11480c0d1da154864212080347943125608481c0d1e408478c9922615486045202034760992511e4920552171148040d1d715485845200034758992501e491c65223034754652220347506524f1149180d1d32f4914992251548540d1d1374948bd245264890552141e41cc452201e4930450720c49547924b11487c0d0711e479c211ff03473c211fe3b494c211fd3b4944dd2500847f0451fb0847e8211f91e4934211f826493c211f70847d8890732f4930450290c4928bd24b1148780d028154900212353b49245523f0848d0ed24837491c5523e0848cc21232154904212311548f0212302a490c892421548ec2122f2649182122e0c48e4891e72648e85522d1548e02122c2248dc2122b2648dc0d22a3148e8212290348a0792410c484c211f4034738792400c4848211f3034730fd2271e48fc312110847c80d1cb3f4898dd2231e48f8312100847c40d1ca0c483c211f00347247923d0c4838211ef0347206520d1147b8211c71e48f03120c0847b40d1c52648883120b0847b00d1c42f48e86520a08470c45239034708452360c4824211eb034704550722f48800d1e11540a4bd21f1e4878550161e48d4552120846f4fd21d3b487079234154844211bc3f4860ed2171e48cc552100846eced21b15483c211ba1148c8211b91e48c45521308476c0d1e6264834451d91e48c05520c0846e0a921615482c211b71148b8211b62f48b49920a464834c520a1e48a4211cd2fc9587b25511c9284522808c0580f1e20346fc011b208478d11208034781112070c47880d1df2247f8551f30846f4fd2063b4814891fd1547c8211bc3f4808ed2012247f0551f10846eced2041547c0211ba1547e8211b91547d0211db3747ec991ee154764891f91547b4211b82a4800551ec0846dc551f70846d8891ff4647ec111e94647b8211cd0447a00d1bf1547d4311ea084798cd1e7444794451e1084781111e408477d111e3154788451cc0c46f4fd1de3b4774451cb0c46f0fd1d83b475cdd1d5114728311bb3b4770451c90c46e8311b9114718311be114738891c7114714311b82a4758991d4114710311b726474c311b6084708891d01946d4791cf22470c231b342471cb51c33146d4451c02fc76cb71d908c734211bf0346c9311ab1546344517b033c945518c1145e80cf2422468c0cf232646a00cf222246880cf212246840cf205446b0a91af2646b80cf1f2646b45519f033c785519e033c75311aa15462c45179033c71311a91145e03118e0845dd311b033466c0cf1b4c46b05518a1145d80cf1a224668551891145d40cf194c46bc551881145d00cf182246640cf174c46b80cf164c46b455198033c54fd1ac22465c0cf140c461c21173033c4c311860845c80cf120c461421171033c44551841145c00cf103746a0311830845bc0cf0f033c38311810845b80cf0d0c46002116d033c30dd1a6334658311a5033c2ccd1951145a80cf0a33465445169224690551910c45f821167033c18cd1a41546405518f0845980d0bd0845942116437468c2116348465ced19a37466421162034584c5196154648ff1973e4658cd1a1084581211a02a464c2115f48467c991980845792119e0345702115b114568cd19d0845652119c084560891920c45f40cf02334644891900342f0cd0fc22463c211563343f021155084550210be484638210bb0342e8cd186083bfd211853f463020efe3f4628ed189083bf489183083bf0cd1825446140cefb1545f531184113be820ef92a462089187083be020ef7033bd5191842245f820ef40445f00cef3083bc88917f3345c879164083bfd211713f45e879163083bf8fd1763b45d479162083bf48916f083bf1511711145840cefb4c45c044efa0842f879160083be4a91742245cc20ef811457820ef72645a07915d1145700cef54645c0891671e456c20ef42fc5dc7b0d911c5982315604454c0f0bb033bcc011502f4568cd0d91e4594451553345b0791521e454420ef21145505715211c5440d0da2245ac451570845440d15026453c45629224538216284c453ccd14611589421624484538a914608588c21622484534456214845302162011587ced147194528551491545202161d085870cd147114f3c4561933452845618084f38cd149084f34cd14808585ca9147115858213cc084f2c99146084f28213c8084f1c213c511584c45612084f10456110846c8cd12f2f44a8891191e4449111453344c48911b1e4444cd130224468791180c4354210ce1143ec310ea0c4350210cd0c44f83113f0843903113d0342f8311381544e8451390c44dc0d1364842f1951446145057513c3744d4cd1342f44cc790fa1543a5851405d44ec450f90c43a1851432f44c8450f8614508210e70c434c210cc22445c791101543fc210e308432c310d22f443c3112c2244b87910e1544b4450f7044328bd10d33433cbd10c0c44ac210c92f442cbd1280c4484891291e449c311230844881111f3342f4bd1260c44802111e2f4494cd0bb3342e8bd1240c4344210c83344b8bd1291543f8210e21543f4210e108431c310d04444a031114084318cd1172f449c551161143d8bd0bd154454450f504431511126084311111250c444c210c34444911110f0c441821104334440bd10e0c4428211082f44003110908441c111033344011110d0c4414211024444302110144442ccd12d2244591113a33433c89115114381110bc3343fc890fe08437d111393343f0890fd084378cd0fc084374210dc044308450c111436c210da2f43dc790f60843d0210f31143c8310ee0843b1210fb2f43ac790f50843c4cd0eb1143c0310ed1143bcbd1231e44292113f2f42ec791092f4488791081143d0450f31e43c8310e6084301210ea2f42e8791071143c4790f00c4394790ef1e4381110d633438c890e211437d210d6444390cd0d9224384450de334364450dd114370110d81e435c570d70cc304790db1143692112c444484cd1142f44198513e5d44e0790ee1543998513d5d44dc790ed154395111202f44152112b33444c550fc084365210d3334344bd104614354790ec2f440d850d444447c450d80342fc450d7444478bd102484348cd0d02f4404210d61e4400550cf1143ad11136484330cd0c82f4319850ce114300bd0c5614335110ca1e43080d0bf48432ccd0c72f4310790c1444324bd0c31142f0790bd0c42ec210ba4442f9310a32241b87905c084028fd0a31e42605506d11416cbd0972241b07905a1e42585506b1141644506a2f4020890691e4161510a444401cbd0572a42e0990b71e4285110062642d8790a015419c4505544401455066114150450b50842d150ffa0842cd5108e5441fd10fe93342b8cd00854427d210072a42c8990b12242bd5109e484018990b048401560ffd2242a40f0a7004295210100c42a12100b483f780d0a62f3f75310a444427c8902408400d1109e22419079051084009310b84442c8bd050084004890631e413c55021084001310b74442c455020083ffd310b64442c05506211413820ffe443ff4fd0a42241847904d4442bcbd04c1e3ff05501f2f3fec7904b15407910ffa3b428c7904a15407478ff9114124bd0ad1e41205501c4442b0bd0471e42885501b3b411c2101a2241bc790444442acbd04322408c20ff34442a8bd04222408820ff2483ff4fd09f3b427960ffd3b415c4509d48428488ffc114269210a02a41404509c2a41304509b084264ed0362f3f90ccffb1e423c45080483fe87908e1141fccd098223fe44508d543fe84508c0841f87908b1542084507d0c41d447090114228230810041c0cd0951e42244507c484250a90922242444507b48424c4508811421c2107a334050790731141e4ccff01ec048470731e4214450720c41d0ccfed1ec03c78fe208c1c8790841141dc0d07111420c210761e3f71110a92f405079015154060cd06f2f4240bcff0033fbcbd08f444238ed06e484184ed06437418ccd06d1e4234bd0b51e4230bd08b15417c3105e03404cff0611f42747908a3341a52106848419c990621e4271210661e426cbd012334194790862f42143105d2f42100d0111e420ccd04b1140f12104a3b41704503b484134ed05137413c4503a33416c89049544128210391540fc450380c40acff04d1ec1102303e004098cd0581140dd210572a41408904c1140d9210562a4104450354841549904e484150210330840c8890151140c47b02708c0f421030004094cd0272240d0cd0532241184502f484148cd0451140a43102a2d40d04700d08c0a44502d0340a02102c444040bd08222417c7903f2f42047903e2f3fb47903d334078bd0801e40f00cfec4840751107f1e40ec0cfeb3f4090dd0211e40e80cfea54407510fe92f42d07907e1140e4bd07d1e40e0310171e40dc0cfe82f40d89902022407c7909a033f9ccd0340c3f9845033033f94bcfe41e4264450322f403c890181e40c40d00e3042cc78fe21140c0bd0791e40340d00c224064790781140b80cfe02f41dc7902d154058790761140b11100b2f41d48905e1e40ac550174442a0bd0742241747902a15405910fde44429cbd0732f41c8790290c4058bd0711e40a079027444298550100c402c790132240507901211403c4500e3340544500d11403079011333fec44fec483fe8ed00a113fad20ffd3f400ced00237400044fea223fe550ffa083fa4c4ff60c3f7cfeffd3e3fd80efde003f74cd008113fa1210072a400498fff223ff044fe748401898ffe48401420fe5083f9088ff1113f8c46ff008bfb420fe2003f7078fef223f9844fe12fbfd07afee2d3f98bcfdd1e41c0450262f429478fdc11409454f42083c9130fc5223e3078f7a083c8c98fc41e3ee020f223f3f1478fb7153e2c44f792f3ed888f8a1e3de078fb5153e2444f77113e20bcf20223e1c78f76543f1910f1f2f3dd4a8fda263f6478fc1443c7898fd8153e1444f73443c7478fc0153e1044f72113f5c0cfd6543c440cfd5543eb550f9c443becccfd0333c8150fbf483c7ca8fd4263f4c88fd1483c7898fd2543ef920f1d583c5088fcb08bf2800fc7483cac30fc9483c040cfc8483ca8bcef04c3f1910fbf153d0420f1a223e0878f6f153d0020f194c3f6910fd4153cfc20f18443ef888f811e3db820f174c3f6510fd32f3db420f164c3f6110fd2153e0044f6c083c5510f143f3f1888f7f1e3dad10fd12f3da878f130c3cf0bcf121e3da430f3b443c44dcfc51e3da030f3a373f1078f0f0c3ce478f0e113d9cbcfcf1e3d9830f38443f38bcf651e3f0830f373b3d940cf36223e3478f62443f34bcf61153cf820f08443f30bcf60153cf420f07483c50fcfbf373ef960f143b3dd444fbd483f0488f13083ee920fc02a3db444fbc2a3da844fbb033ee4ecf522f3bd4ccf121e3eb820f9d483c4478fad083e70dcfb8223c3c20f9b333edc88f0e113eb150f11113eac0cf9a1e3ea854fa10c3e8020f9911bebc44fa903be7800f8e333ed078fa8083e6120fb3263ec488fb0083e5d20fb2113e9c44fa6033e58ccf2f1e3e4420f95333c147af2d11be4478fa40c3e7c20f94033e4078fa3083e3cccf001ebca478ef303be3c44fa2033e4878eef443f2cbcf2f1e3cc030f34333e34bcfaf2f3c140cf042f3eb910fad373e3120f7f3b3e08dcf81333e2c78fac2f3f5c78fab2f3ea854f7d0c3df00cf2e3fbdfc7cfbd1e3ea4ccf87483e1920f85263e0120f841e3ef078fbb2f3cb4ccf831e3e94bcfa40c3dec0cf2c2f3e8c78fa2333da420f58483da0dcf7a083d5d20f6b3b3dbcdcf6e083d58ccf79223d9d50f68033d5454f5d0c3d7020f543fbdac7af6203bd6800f44333dd820f53483dd498f6d223da820f52483dd098f5f083d4520f73263db020f50483dc80cf4e223cc020f4d1ebd140ef59033d3000f43333d1454f4f333dc488f64083d2d20f70333d8c30f5b083d280cf47083d18b4f4f11bc9c0ef46033d2110f2b2f3e8488f7d1e3d7430f33443c0510fca443ca8bcfa0223df078f5c443f24bcf9f223dec78f5b0c3cc4bcf9e1e3d68bcf001e3d64ccf3b2f3e7478f58033bfd20f3a443e70fcf421e3d5c0cefe3f3d04ecf401e3d580cefd223ce478f9b033bf150f3a443becbcfd61e3e6844f552f3e6478f54153ccc78f53033be4bcf522a3cfc88f3c1e3ee80cef8113d400cef72f3d3c20ef62f3bd478fb9113d38bcf29223cd078f4d033ca0c0fd51e3bcc44f4c2f3e5478f27033c98bcf941e3d2830f31223cd478f93113d240cef11e3e4844f482f3e44bcf901e3d1cbcf8f1e3d1854f311e3d1510fc8153cac30f2a1e3cb888f2f1e3cb420f29083ca0ccf30083c9c20f261e3cb0ccf12083bfd20f113f3c90dcf23083bf920f143f3c68ecf19373c5c20efd373c8888f0f083bf088f0e543c440cefb313c2c54f023fbc50f8f0b08bc0400ef04c3c4044efa333c8020ef9483c7ca8f18263c5888f13083be120f1e263c5420ef7483c740cef5463c4088f06083bd046f0503bc000cef3003bbc78f04153bd820ef22fbc247af032d3bd8bcef01e3e3844f442f3f1c78eef113d0c20ec6333b9c44ee2153b98a8ee7083b8444ee00c3b208ceec083b7d30eee113b7820edd113b70ecee8193bac54eea153ba420eda083b640cec7333ba020ec5113b5820ec4333bac20ec3113b54cceea333ba420ed42a3ba044ed3033b080cec1223b9c0cec0223b980cebf033af40cebc113b9420ecb033ae878ee5083b2820ec91ebb8078edf03bb3c00ecc223b88bced3263b5888ed51e3b8420ed0033b38aaed31e3b7130ee42f3b6c64ed12f3b6854ed42f3b6530ee31e3b60bced7033b3444ed0033ae478ecb113b2878eb7113b2478eb7333b2044ecf113b3844ecd033ae0bcec71e3b04bcec02a3b18a8ec5263b1044ebf1e3af8ecec0083ae464ec3113b0844eba033ae044ebb083b3020eb8083adc9aaed1eaa7478a2819a408548bf11a168387d30d1eb4246e50899540e46d000e9532e234c38749ad9c22b64c88d5e1e312c6690115a3a8548be0e1f48347ac0c9df0246e40517981052e26b88898e1c19a400548bd0e1f44347ab091b8d30e1922356c7acb81e312846a9c11289c226540391b0003a42638607ade311aa6c44a2608994c0e46b000e8c98e1715356844c4958388cdce2126366c88d591e3118648ff1522f1a4eb222356078c45112890308bb543ad4eceb1373abc88d571e311044a230c22e8eceb0373ab844a220c22e530eb4373ab454d5611310c308b815355444c42082884fce1d383acc8ae0115b64854d53113100328e90c22dc145e40414b4fce191eb78854d5211b2dc44c3f08aa6820a200391a8003a2333538bcc3b262bb078a1e1923f8548b522353478c3a1923f4548b4333530bcc39262bac78a1d1923f0548b37138c0fceac3b3aacdce31262ba878a1c1923ec548b24c2ba4eceaa22352878c371923e8548b14c23e488d491e30d864ae811286da4e9d22351878c33413a6500e983c3a4ce0e8f33b800bede122b64488d451eb2d878c3215ab8446a990ca3a0228590517881052c0391a40039f3f3a5c88d441e30c4e0e9c373a6c8adff15b64054d411130b8328e70517841052b1eb78054d4011b2d044c2d08aa600e468000e79765cb44ba68ccdfe2fb77c88d8f1eb2cc78c2c0397280c52a61972ccedfd2f37788ad8e2234fc78cb20417240c467339de8be65122b63488d3e1eb2c478c2b15ab7c46a970ca39822857051780105290391980039d5438a122779449940ced8c2fb2c0a8e90263a308ae081eb7cc56ade11aa58328e508a158145df0414a00e465000e712277844993cceadd2faa5498e8b22b81c56d8a1534ec46cae1130a0328e408a154145de04149c0e464000e6d22777449938ce8e32fa1507adf215b62454d3a11b2b444c270cab6c22a940517741052603918c0039a3337e488d861e308c54ad8112864308e2031491c476c22361454ad7112860308e103148d30e862f308878a171523800c5201e308444a160c237c0c51f4c1de8bcc201e2854548de031479c4e03651de4fce8a3b3a24dce8733381878a141523740c51d713809947783b3a20cce051e3078548dc0314719477748236c78c1d11284c0c51b751dbccce041e307044a120c23680c51a5d9720dce812f306c7aa931e2844548d90c1f1c2274f0397140c51944971cbe64b1eb2a846a92112840308d808a1400e5c4031460003995d9718bc6e01eaa4478a0f15235c307c6089d380e5c3031459947b92f3060786df193a00548d60c1f140c515651eccbcc171e2834547c4081b780c5141e305844a0c0c23540c5122f376888e7f1e32a444a900c39f82084f031185c46401e32a044a8f0c39f42084e031181c4dd06118b8bcdd91e117c44a8e082135c4db561184cbcdd81e329c44a8d08117930e783339c078a8c1539700c45d2239bc44a8b0c396c0c45c4c1944cce6e1e2a2854e5a03116dc4dec651940fce7c3b39ecdce792f37c478a891539640c45a65193d10a883b39e888e6c1539600c4597137ad9464e2f37c088e6b112a1c0c45875190cbcdef2239a844a860c395c0c457619720dce733339a478a8515b97c54e560cb9402074d0417000c45648971ccee4a22b9c856e63112a1032e5e0c395414e480416fc0c4556518dd30e4a3339c488e621e2a0d865c633393478a8215b97454e540cb93c2074c0416f80c4536518d488e611e2a0562dea489cbd2062c3037b88ae4d112a001074b651c68cce661e1d2864e6015394c30e4c0311499461f1e16f430e490316f19470933399478a7f15392c207490311419461b6115a478a7e0d39382474858b799227043037b444a7d0cb92c1074722399044a7c0c39440c44f7e1540bca7b1116ec207460316e878a7a0811380c74565154c78a790316e5205ea1129e150e46503910fce3d3b38d8dce2a1e282c548af4cb8c130e2848b80d12dec403914f0e4326ab9c8aad61ea9dc78a0a19a3e0568d41522b84684c0e1f3c347aa0c9dd4246dd089924145dc0414380e44b000e6160e474c3a58fce3c3b38d4dce271e2824548ad653a54ece422a38d098e261522b194e942a38ec98e2511282122e02403904f0e4026b6688ad842234c47aca61e3040668f715a34c548ab11a12c387ce0d1ea432774091b702264805176c1050d03912800397653a48ece3f2a38cc548aa653a4454d3011303d32eac4c3a4122e8a44b9f0ced832b38f89aae622ab547aa7619a3d8568d21522a44684a0e1f34347a80c9dcc246db08991c145da0414300e449000e5912deb4038e8f0e3926b6648ad822234b47aca51e303466ae515ab5046a75112818387cc0d1e9c32772091b68226460517641050b03912000395653a38ece382a38c844a05653a3454d2c11303132eab4c3a3122e8944b9ecbeca42b38dc9a8f522a3447a84919ab9056ad311a9d044a040e1f2c347a60c9dc4246d9089914145d80414280e447000e5132eaa4c3a2d22e8844b9e8bea7322a34066d9815b60454d2b11b28c44c0a0e1f28347a50c9dc0246d8089910145d70414240e446000e4d60e303334a0bcc08262b8c78a011923d0548a6502ba5308f922349c78c07112800308a56538c4fcae63b23d498ae21e27fc648f315229140e2f4c38b4fce2922349878c061127f8308a3489dbd126433f38a08ad802234947aca21e301456ad211a9c8328cf08a120145d60414200e445000e48fce2422349078c041127f4308a21127f0308a13738b054d2311300c308a015348844c020827ed22e8744b9e4ced7f2fb284ace2e2738ac8a76e1e990856ad111a9c4449fa0ca3383089f08a11c145d504141c0e444000e44dcd9733347cbcbff1e27dc5489c54388cdcd96333478bcbfe1e27d85489b543888789f515226930e2126365488d1d1e2ff45489922347078bfc1127cc30898373650ccd1b2f2fec789f215225c789f115225904e1040383cce76d2f99048ad7e1eb28056ad011a9c0449ef0ca3343089408a118145d40414180e443000e4140e1e3f3838449ee0c224d2276c449900ece1d3738648ad7d1eb27c56acf11a9bc449ed0ca3303089208a114145d30414140e442000e3cece1c3738607a63e11a9b8449ec0c2244228440391040038e37385c8a76b15b5f0328cb0c2240145d20414107a63d11b27822a6d0827a40e440000e34fce0c1127a03088d40387cf0e1b33ba14bee7722b5ec7ac9d15ab3846a6c11279c328ca0c223022843051744105030390fc0038c51386922e8444b9d8ced7a2fb2708ae0b1eb82856acd11a9ac449e60ca3243088b08a108145d00496e0105020390f80038b613a0d76e755435e9125b72fb82454acb11a9a8449e40c23200e5b603140586e825d39d150c9c4896dc44a690ca31c30889082104105b50310f59476f58380d50e022f2fdc789e21523180c4fd751dbd50d8c502b75308e32235dc78bf6152b20308c50313f1308db1e2fd4449e165382184e063f2b54ec8d1371db888ac71e2780548c40313ed94e07613814fcd833b234088d761e2fd0548c30313e984e043f35fc88d751e2fcc54ac611277c308c20313e53076d3335d0bcbf2222b14789de0313d99476c3335ccbcbf1222b10789dd0313d530e01371dac88d721e2fc00c4f4711db120df92235c478bef152b0c449db0313cd125b43335c0bec992f2fb898df6222b08789da1937d44683e0c1f08227430396c00c4f24498dcbe5b32235bc7ac981e2fb454ac111a9a02283d0396bc0c4f1000e2878bec11276530dfc3335b8bcbeb222b00789d80313c194dfb3f37e0dcdf7222afc789d70313bd94dfa2235b478be90313b888d6c1e2fa054abe1127580c4ed4c1ef8cc7c12f1b5488abc1e27540c4ec4496c8ccd692fb25cbcbe4221f00786d41937d04683c089d080e5ad0313a5125b13335a0bec962f2f8c88aba1e274c467410c1efc22740081b4c0e5ab03139888d671e2f8854ab91127480c4e565190d60dec5037acccdea1e299c54de60310e5d46435432c140a954c215088de91e325444a660820ec0c438502a2194df35d37c4fca763b2124dc6421e299454de51120e80c4376537c974df03f3290eca732237a078c941129900c4365d37bcfcca122379c78c9311298c30de40820e40c4355d37b940a534c2041206271e10d044a620820e174ded54319140a3b48183478c92112984204334c1904ccdd12f324454db61120dc0c432651900ccdd02f324054db51120d80c43150378cdc63e1536d0448350310c130de23718f488dcf1e323c0c42f71190110dda22373878c8e0c36c8208340310b9225b433b754ccdcd2f323498dbf22b6f864dba1536c4448330cb6a02073f0416a40c42d48b67cce5b322b75088dcc1e323056dbd0cb6e020832053674105a80310b194d9f4c192cbcc8b1536dc448314c3774ccdcb2f322854db01120c00c42b653770ecdd737375854daf1120bc0c42a65376c88dc81e32240c42922371c78c880c36b82082e0310a130735333688bc73e1536b44482c03109d30634481654bc5a72236f04482b0d369c2473d03169914dd9339cb08ada21e10942082a041cf1225b233b74cccdc22f32108ada61936e454dac1120a432da50c36842073b0416940c4244c18792057e2f320c9ada61120a034da40c36782473a4896c4cedd2333704bcc8222b6ec54da0111ce432da30416900c4234c1864bcc8111168c0c5a2453760ce70233182c78c800cb68020421041ce088dc01e31fc30da90820940c42061153910c7e1e2090445a1081cdc0c5a02f31f44482308107c0c7364c1548bcc7c1120880c59f3317a478c7b08208530d97331e84bc6d11e27445488765365950d9c331e80bc6d01e27405488654366940d99331e7cbc6cf1e273c548854c366cdcd95221e78786cd152211c4d9611273430883331e74bc6cc1e2730548821e272c548813b36608879a1e1b2454880221e64786c8112728449c90c21fd22e8144b9ccce7be2f9cd48a7c31e9d1056ab711a980449c80ca3043087e08a07c145cf049678104e1039070003894c35f920d742f137488ab61e27180c4cb6535f584d7354364cbc4dc222ad4789c503132994d8054361140d822f136c88ab41e27100c4c94c3648dcd7c3335c8784da031321c4d7d483618ccd711e136454ab31127080c4c74835c112dd52f9674bc4d826358488ab21e270464d6011a078307bd089cd00e59803131962d804498d4d0d773335bcbedd41f35947a59c1e135c54ab111a97c2281d03965c0c4c5000e21c4d731e1488449c04c3634bc4d6222ac0789bf03131194d8c3f360cdcd7f222abc789be03130d94d8b3f3598bcd64222ab8789bd03130994d8a482ab4ecd813335d8784d303130594d891e134854aab1126f00c4c03335d4784d1152aa8449bb0312fd207bc371f0cbc4d0222aa4789ba0312f924d8544b9c8be6341f358c7a59b152aa046a5e1126e42281c0396580c4bd000e1d40aad1e13e0449b844b9c4ce7bc2f96548a7c11f35887a5ae1e13a846a5d1126dc2281b049ccc106c50398cc003864c3620dcd793335ac88aa71e26d80c4ba65361d30d784835a8bc9b50312e4ec9b5112a9920d6944b74cbe59a2f1338887bb1e1b1064d5f11a068227320396500c4b84835a112dd22f9664bc4cd222a90789b3119cc4307ba089cc0206c30396480c4b533359c784cc152a8c449b20312d0fed3633b47cbedd12c3440acd0c229e847ccf81e906056cdd11a970449b10cb34422819053308106c20398c80038454b4d522d1e44b740ecd5e37356cb0d0f2b342c8a7a01f33dc7a41715b37046a5b1126c032cd008a06014cc1041b040e631000e0d22d2848349512dea3b34c4dcd2d2c3438acd0a229e7c7ccf61e905856cdb11a968449af0cb33c22817053300106c00398c0003827134d520d543f34d0a8d091e33d0449ae373568ced5933354c8ad1d159e7848cf30cb33814cbf041afcccd521eb73c4641508a964209ab0398bc00381713478ccd1c153368449aa0c33351262e2fb9fc7adce1233c84641408a960209a903a0580038058b4a11272f34349cbedcd2334007ecfd1f33c47a41315336446a571126a030ccc08a0540e72e000dfcfed252f98b07ede91eb7304acfc1233c04641208a9580e814000df8ced4c3334f8bee6e2c3434acd08229e747ccef1e904456cd811a954449a70cb32c228130532f8106bd0398ac0037d6134f4ecd2f2a341878cec11269944d5d49354522d4b4834f112e6d33b3fcbedca2c3454acd052a34108acfe1f33ac7acfb1e33a856cd711a950449a50cb328228120532f41272d041af00e62a000df122d4a4834ed12e6c33b358bea532634ac5679a1233a44640e0cb324228110532f0106bb0398a40037b48b52520d3a44b9accecc82fa0407ade8159e6448ce811903432cd508a948209a30532ec106ba0398a00037a50335930cc8153350449a20c331d12e6a2f989c7ade712339c4640c08a944209a103a0380037944b9a4fecff2f9cb07cce61e902c46a501126802280d039cac003784834e4a8d011e338c4499f3c3570d0d5033b520ccd382fb9a0acd2e2734a88cd2122b4647adc615b34c46a4f11267832cc608a03014cba041adc0e624000ddd24d4f48b51d20d3744b99ce0d29343480ced182fb7148acd21ea9387899c12338832cc508a02c14cb9041ad80e623000dd912dc43b3348be72a2f1ad47acfa1e33844499b0c33102280a039ca560dca44370ceca4e339ca844a4d041ca09899c1e9ad512e662fb7087cce01e902446727111acc30cc308a0240e726000dd512e652fb7047ecf91f337c7a40811a93044998089c940e724031ac4003742fb9907adc01233784640708a92c2099703a01c003734c328110c9133106054c6b1120180c40665327d74c905032e0cc4171531a84480503101594ca254329940ca533105854c691120100c4044c32dcdcc9e2f323c8841503100dc4c9f4432a4bcc8e22105030c6708200c0c40248b26510c8d339674cc4132631d88ac751931c054c6611200832c58081c8c1059003100562ca248b140cec98303254bcc8c2331e48a59c22104856c740cb1b8208010531341058f03100194c5044322c54c6d112001c4c901e117d30cb133104454c65111ffc0c3ff6532c0ecca437328454c64111ff80c3fe6532bcecc7a3331e054c63111ff40c3fd6532b8ecca322103854c62111ff00c3fc6532b5107fb2f32508840d030fecbcc9322103030c61081fe40c3fa441c88dc74433102c54c60111fe00c3f948b2a914ca833b13c8cc7722966c56c730cb1b030c5f081fdc14c4c0416380c3f84c313d1058d3316b888c72111fd834c57091c840c58c4c1fec78434339c88be58d229cf87a5a71e109530cac37326cbcc87153178447f5030fd594cab4c326910c863331740c3f4443214dcc5d081fd122c97443210ce59a3310248ac561931bc54c5c111fcc32c550c31482072004162c0c3f344320ccc57d26b158447f20d315030c4e091c7d22c96443208ce5993310208ac711531444471e0cb14c1058a030fc910c811116240c58845329cc0c922f32008a7000cb144203f0041c74bcc7f22101c30c59081fbc0c3ef5d31f92054c1e1fb844587081c700c5864431f4dc3d3111fb4203ee031c6d10c7c111fb00c5852f31ec207eb3fb054cebff2fafc8b0bda272f588a6d11f2ef87a4dd15ae8c46b960cadfc22b71082d7014b41042c9c0eb14002bfd52c1448aff912bf13b312cdcc4a2c2f649cbd5229b407cbbd1e937056ba211ae5432b7e08adc020b5b052d0010b2603ac4c00afe48b02120c0544afdcecc10373034b0bd8272f508a6cf1f2ef07a4db15ae8446b940cadf422b6f082d6814b3f042c940eb12002bf5c4c14483104fcc13262f4c78bba082d64dcc4933b118ccc4022aff47abf0159b34464da0cadf022b6e082d6014b3e042c900eb11002bf0ccc3f122ee5c4bfe332ff054ba00c2dec20b5544ac40bec231eafbc48bb811936422b9303adb40cb54002bed62c0844acdcd0c072fafb88cbc81faf147cbb71e936054b9f11ae4830b7a08adb020b5303acd800afa3fb014beb0e1fafd87abed12af1048bb611935c22b9103adac00af9712fc584b102f2fb078522112e4020b6a58afdd22b37482c38c0bf5229b8020b69042cd4cec393330acbec202c2f5c9cbd2229b307cbb51e935856b9e11ae3c32b7908ada020b52052cf410b2203ac3400af86130a930bd137302c98bcf1e2ec820b514d312124c3e48b0e120c2944b07ccebc72faf0cb0bdf272f3898bcd22af187cbb11eaf0878bb015ae7446b8e0cade022b67082d4014b3c04acd010b2103ac3000af748b0dd20c2844b078ceb9c2fae3498c0a1eafd068bcc159b2448baf11934c32b7708ad9820b4f052cec10b2003ac2c00af648b0d920c2744b074eebd133add8beb65159b2048bae11934832b9b08ae2c14b3a042c7c0eb0a002bd540b9c4c2dd854b9a0c2dd420b4d44b070beb091eafcc48bad11934422b8a03ad900cb4c002bd112c1b3faf1cbeb331f2eb07a4d011ae2422b63082d2c0eb32002bcd40b8d4c2d9520b091e13e044b88082d88febc333accc8a6d51f2f04784ea112e1c10b3148309898bc91e2ea420b4a38311cd0c3d33b0d4ccc252fb068acc0e2730248cc0122afe47abe715ae6446b860cadd022b61082d2414b39042c700eb06002bc924c3c48b0d120c2444b064d0c0033afe0bebe622adcc7ab601e2d1c48ba80cae6022b84052ce010b1b03ac1400af144af94dcb732facc0bcb1a1eaf0078ba7152e5c46b83082d180eb2f372d80ceb30082d7c10b2e222d1c7ab1a44b060bebe41faefc7cba61e933846b2d0c2dc822b5e082d140eb2c032c5c00af0229a8c56b2d042cac0cb0244b05cbebe31f2e947a4cd11ae0422b2a082c540eb29002bbc8a6920caca810b28119a100eb152fb0587abe2122e90464cc08ae000eb5d032d0800aee371264cc6772f123446659333374bcba31e1abc648f21521f030796582bb4cccdc2f2e88786ae1923c45487b0c1e5594ae3582b9d40ae533336cbcba11e1ab4648f01521e8307941e1ab0648ef1521e43079322336878ba00c21e162ae3489ee51271a33b7d8bedbf22b58488cd91eb1d878b9f159f24467510ca30030877089fa8145ce049610104b0038fac003724c2baccccd82f2e78786a91923b8548760c1e4594aea3f2b98ecae4372b88786a81923b4548750c1e4194ae922335878b9c1923b054874652ba1308eb22335478b9b111a983078f4c23ac88cd41e2e68308734c2b4120ac5332ad8bcb961e12b430764652b3d84ac4332ad4bcb951e12b030763652b4960ad6502b50ccab42f2e50784ab0c1d89c4acf611d8520ad8332b0c88ab31e2e4c444aa482b0912dbe332ac8bec752f2e48987c91e12a464a9e119fa42271803960562ad244987cd0ac8332b04bedbd222ac47ac741e2e4448aa211960c227e803960000371712b11847611e2e40445214c2b7cccab02f2e3c784a80c1d8194ade482abcfcad53b2b4cdcad1332b1c784a70c1d7d94add222ab478b8d652b70fcab8332ab0bcb8c0c1d7994adb222aac78b8b1112943075d481d70ccac6222aa878b8a111291207b7372adcccaa92f2e24784a30c1ed924ad744b98ccc75a2f987888aa81eb1cc48aa1119608444a2089f9c0e57f000dc150aaf481d7078b881113dd12e62339edccc75a2f95f87ac721e2e1c567c0122a80465ac11139c227e6049c5c106a40398740036f652b6930aca482af4bcb850c1d6120abc331ed4bc6a31e1284307b444b984bedbc229ed47a57d159eec48a9f11964c444b6089f9412716041a880e61c000db930ad9372b24ccabb222a9478b820c1d58fcb85031d5520aba44b6ecccaa42fb1c4bcb81261ec87849f119c5422714081a840e57c332ae488aa31e2e004449e4c29c0cca5c15291194a6f582a7540a9c33296c54a436529c974a675829dd40a7533296854a42502a6cdca6e15290530a9a3729b488a597129bd10a9022296030a3f5d1c4ccca57261d4464a4a1528f962a7248a8b0cea683029988aa5f222958565830ca92414a2a0415e594a2c5d15e054a480d28c82471258a99d227134495e05674a1196f530a97442a28cca551528f594a965d2a24fca763b29d0dca712f299454a3c652a5574a883b29cc88a531528ed94a945d2a1cbca6422294974a862f298c88a510c28e986a935d2a14dca6033294056a471528e432a31081c441057748aa4914a8f442a10cea2b22a978565820ca91830a380528a4105765d2a0d30a2b332974885ac0315d586a915d2a08cca2e15a91454a370ca8c0207100415d174a8122164c0c573452a3910a803029888aa2e159c9c1070f5d29fccca4c261c2054a2d081c3974a7e0d28bc2470d0315c914a8d4429f4c0a61159bf832a2d041c3110a7c22292c30a337a29ec44571081c2c0c5705d29e8886e7031c2974a792215180c56f4429e0ce9f73327bcbe9de22a7447a9c61e26c46c996159abc464ad0ca61c2297a0825981494c0424d00e923002449229f64827b5129dd3f28a0dca2722a7407a9c51e26c06c995159ab8464ac0ca618229790825941494b0424cc0e92200244522a0144a788fca0a3728188a9cf1ea710789af1b2650566ad1192ac3298508a5e0209640525281093203a484009103728988a9f52227b06c993159ab03298408258c149490424c4cc9eb1e26b42096233a7d0cc9ea2fa7708a9ce1ea70c789ac15a6403298308a5dc209610525201093003a4800090f332880889e91126adc49f63327cc889cd1e26a830982082579509ed44a47cbea191ea76c469c21126a4224aa03a5d80c95d00243962a0144a50cd0a002fa7687a9c11e26a0464a90c2604229750825700e942002435c49dd61247cbc9d91e2700445210825d1629e248a50cc09e1159b7c20973042504cea1d2fa8548a9cc1ea6fc789a71b2648566a91192a03298008a5c82095b05251c1092e03a4740090c48a87112a1433a72cbe9be2aa81c98a0422a7fc889fa1ea7806c991159aa0464a70ca5fc22971082568149460424b40e91c00242cdca033327e4789a408256522a1b44a84cce97e2fa5c0569ca11a6f0449a30c9a98224a50525141092c03a46c0090a54272d3097e222724789a20c25f42095744a848be91a1ea77c469bb112684224a403a5bc0c95600242512a112fa500889c81ea6e8789a016263c4a98d11928c2296e0825540e93f002420c2a182fa8407a91811a6e42698c0892880e96d032550009075426f930970482468789b81113dc2096c33a500cc9181e26dc566d412262c444e70424f912a0f2fa7547a93d1e24a45898e12a628464a108a5ac2095303a4f00090622a4f4566c4122624444b60424ec46929089acce0a2534287ccea1a2fa8389ca022327e08a9f022278c7a9d415a71c469b41126683297c08a5a8209520525101092803a458009052f26647a93a11a6203097b08a5a42095003a4e40c92622a4e8209680424e00c91444a834be9d31ea6cc78998151a504649f08a4dc2092403a4d800904159a44329370424d42268203a490bea0c1ea748469b211265c2249e03a59c0c94d00240c984982219d47848b11197444473089960cccd12f2dfc988f21e261c5478a081a8160902542404cccd02f2df8988f11e261854789081a7d948f45823e1508f733333cbcb7d2623c078985151e202069e542400988ef1e261054787081a75308ff22333878b7c151e182069c22333478b7b112609628f4489ecd1270933b7d4bedba22b58088ccc1eb1c078b7a15aa7846a4a112604327c8089d40145cd0495b81049d038fa00036c4c23f0ccccb2f2de4988ee1e260054785081a65948fb3f23d8ec8f53723cc988ed1e25fc54784081a61948fa4c23b088cc91e2ddc54783081a5d948f922332078b761923ac4497e5023b088cc71e2dd44497d48ba0112e6033b7d0bedb922b57c88cc31eb1bc78b72159ec846708111a50327b80c1e30227190517301256d0412700e3e7000dad308cd2f2dc47897a652331508ea2f2dc07897965233d848c6582351508d32f2dbc789784c23a4dc8cb1e2db9c48cc48238878b6d1125d9847b12f2db0988c01e25d4647c858a33d1261b342314bedb81eb1b878b6b11a9242256c0395a80036a1e2da84497458a319227b14495a4bedb71eb1b478b6911a920449730c9f10225c2049c1c10693039868003694c2399208de2f2da078972652395848dd3f2348ec8d1372338cc8c41e25c5948e4612370ec8d033230c78b6665238d848db1e2d9444970612368cc8c21e2d904496f61236576e5f372304bcb631ea91c7896e0c1ec0227060395a1248e148236112e5e2f98647ac6c11a9184496d0895ac0e567000da078b621125b1848d75db974bc6921ea9147896b0c1ebc22705039599848d62f2d7878691191ee0307ae48235478b5d11259cce89c332250bedb622a21c7ac6b1e2d705687c11a910449660e21c43278a088f9014863041a400e618000d9d2289b48224912db53f22fcec8be22a2187ac6a1e2d6c5687b11a90c449650e21c032789088f8c14862041a3c0e617000d99228a644b798fc8ae3b22ac8a8851eb1a478b5a15a1e846a421125903886f0c9e20223e20521841068e039858003653b22f48a89a2222447adb415a1e446a4111258c32787088f8414860041a340e615000d90ce8bc3322dc8a89922224056884112d603886e0c9e181485f041a30cc88f1e2d5c44960332238bedb31eb1a078b5611a9004495f0398500036371226ccc89822220c78b551521e04495e542249126132fb9f87adb211b19c44b5408a8fc2095d038f800036258a29912704342294bedb11eb19878b531521dc46a3e112570223df039c0c0036133a2ccbee5a22a2087ac651e2d485687611a8f44495b0e21b432785088f781485e041a240e610000d81228b244b964ce8812fb190a88a926a2a08a8a422227c7ade515a1d446a3c1125683886c0c9e10223dd0521741068803983c0035f48a2c512e5833a1d0bea3b26a29c5688011b18844b4f0e21ac32783088f701485c041a1c0e60e000d78cc89e1e2d3844958542205408742221fc78b4d1521cc4495744b95cbe60d1eb79046c61112d3022a3a0825580e3da000d7512e562f9c088887e1eb18078b4b11a8e4449550d21a826867088f640e701000d70c2e7d2fb9547a60b11b17c22a3808255012866038f600035b44b950bedad1e9c007868411a8dc449530d21a426865088f5c0e6ff000d6912e532fb6b07ac5c1e2d14466fe111a08348680c1e30223d6039bf4003593422d8ce8b02fb9488c89d22a254888881eb6ac5687d11b16c44b440ca1c822a3608253c1485b041a040e608000d60bcb431ea8d47894e119bf022864039bec0c6804436a8bcc5a1e28d0566fc041be80c6072fb9447ada911b16444b4208a8cc2094d038f50003574c211910837332064bc806150f902060665211574836582168cc8182f2014543e3081815948485821315084b33205cbc804150f8820604372110bc835150f84206037121157460244213cbc834222058788030c0f812283e4420ccce81e332054bc802261fa88a7e9191d40543df0c9f841056458a121227d933a0f4c083b2f20c88a81d22205078801159fa0347e40c95b0147d604158d947d94420c4bc80015170820600031589c48366118082045e4c215ccc8132f1ffc543de0817fd94856441ff8fc84a3b2124dc8472f20e8543dd0817f994855222044787fc150f70205fd652150888101e1fed948533b2080cc80f2f1fe8205fc4417ecbc839222038787f90c0f69106f937207ccc80d2f1fe0543d9081be122850452138ce7d82f17e48a81c1e1fdc567e70d1f8c3256b0c0f60147d5041585307d8441580cc81b2f1fd8887e6199d04347e0091bdc205f7541ff9205fb0810ccce6f93317e4be5600c9ce4225a3081085948524c21011082d331f88205f64420b0cc7db2f1bd8543d7081bd51082b2f157c887e5199cc4347df091bd0205f4452134c08382f20a89a7e2229f6c32725041bcc0c5f3229bd87a55f0c9c7822589080fc12283c4420a4ce81a332024bc7f3229f7864719150f58327dd0c1f681055e4420a0bc7f2269f78667150d1f70307d7091bc8205f2031575308513720fcbc827222020787f10817c5108262f1fc00c5f02f2094888071e1fbc303d45d2091107ee261ba84455c081bc40c55a44208cbc7ed190f440c6f0442088bc7ec08156c0c5592f2084787eb0317b888cc21e2d044494c0c218cfc7d33b1f4888cc11e2d004494b0c2188fc7cf3b1f38dc7cc22330078b3f112528308613b1f44449490c218054cbf112cf83085f2232f878b3d11251c3085e2a1f34987cb1125183085d261f2854cbc112cec3085c1532ec44b3a082514bcb37261ee478943191ecc547b103124d207c244b6a0cc7bd2fb160bcb361e2508467e10895600e551031249765502f2cd47aa321e2504225c10814440e6ef0319e4dc7be331ef0bcb33221edc78940031245847c75db940bcb32221ed87aa311e24fc547b008955c0e54f0312411254e2fb15cbcb311e24f8467e00896a8204e4039bb80c6784c1f0d207c12f1264887b51e24f40c48f611f1976e4f2f19dc887b41ea8c07893c151ebc225560395340c48e44b69cbe54c2f12347893b119f7c225910812cc0e6ed0319d9947c9481f0112da6331eecbec562f2cb478498191ec8467de089bb00e54b611f1512da52fb154bcb2c1e19d4547ae119f74225550395280c48c44b690bec542f2cac7848b119f702257b039bac0c674651f21847c42f2ca8987b81e24dc20673481efd12da3331ee8bec532f2ca478936119ba82255408125c0e54903122976e4e2f2ca07aa2f1e24d422565039ba40c672371e84bcb27221e5878934191e280c671581eb5507ac371e80bcb26221e5478933191e240c670581ea9507a9501e9cdc79f2f2c94887941e24c8647880319bd507ab221e4c78931191e1c0c66e261e7878b24191e180c66d2f2c8c887921e24bc6478b081e000c66c371e74bcb22221e447892e191e140c6693f1ea0ec7a6221e407892d191e100c6683b1e949879a1e2c806478303199c987991e2c7c5478f1124b00c666371e88bcb1e1e24ac2077f0319954079b442c74dc78e2a1e08206644a1e6cbcb191e24a82077e03198512e4d2fb6887a3d311a8b844929089f6c0e6e8000d50bcb181e249c0c65f44b930beda11eb14878b17119b9c4465d089f681077d038f48003534a1e08bcb16221e347892503197112e4b2fb6807ac511e2c545478c11a8b444924088f440e6e603196c00352372c64989274c1db4bcb14221d90789230312259476c541df0bcb13221d8c789220312219476f581dd550774501dc8bcb12221d887892103121cdc76b1e2c440c486711db078b10151d844491f031215287682f2c3c7891e191d500c484589dbd5c76844954cbed9f1eb14078b0e11a8b0227d90395200c483000d453077a2f2c34887601e24740c481651de4fc7733b1dc4dc76e221d7c7891c031201947783b1dc078b0b0311fd947771e2c285475d11246c0c47e1e2c245475c1124680c47d371d94bcb08221d6c789190311f112e4a2f95487ac4f151d6846a2b112460227d803951c0c47b000d4110b07331d640c47a2f2c10887571e245c0c4772f2c0c789150311d512e492fb6787ac4e1e2c08465461111cc227d7041d4c0e57a000d3cbcb011e244c207520311c8dcb04262454cc72f261c6878713191c2454704030f3522743441cfcce734331cb8bc723229c60547030c956010545030f31e85442f1c4888707151704306ef03150d765440896ec2044e371cd4cc72c2f1c8854702111be40c3cb619d3d7474d331cac78711159c1854701111be0325570415080c3ca5d150520733441c84cc7171e1bdc545aa0c1bb80c540449504225a108107d30744441cf8cc3d3151c00446f6030f258674e5d1d30cc6e81e1c4056705151bfc446f50c95581053f030f217473d4414f8cc7161e1bd0545910c1bb40c53d5d1d2d1073c370f4ccc6e82f0f1c7870f111bccbe53e2f0f1c22587080fb9947515d1d28cc727191c20546fe0c1b9d22742441cecce732331c98bc720229bb0546fd0c9554303d20414f00c3c65d1ce91071f371bb0786f21515ec306eb0314ec22571651d4122741441ce4ce731331c94bc71e261c648a715150f44326ea0414e974749489d00ce730331c908a7141e1c38546e60c955010539030f15e87482f1c34545650c1ba40c5385d1d1d107382f1c747870c190f44546e6110f10443c4089571e87465d1cdd1071c2f1c2c786f10314dd74745441cd8bc71b1e1c28446f0371b44bc6c2261abc546a0111a400c671581b95506e4371b40bc6c1261ab85469f111a3c0c670581b75506dc501b68dc6cf2f1b00986ad151a784468e0319bd506e3261ab05469d111a340c66e261b34786bf151a704468c0319b4bc6be261ac05469b111a2c2067f0319ad406ce3b1aa89869a1e1a282066a111a4c205110319e4dc6cc2f1af4986a9151a64446890319a4fc6db3b1b64986a8151a60446880319a0ec6d8261b24786bb151a5c4468703199c986c81e1ae8646a6031998dc6d22f1ae4446860819f80c663501b29106b83b1a9c98696081988bc6c51e1a90204e40319e18c6ce4a1b28bc67d111a142067c031981126e02f9b547a499119a8c22692081a100e677001964dc4991e1a88204b30319d88a67d631aa9286a72f1ad054695111a0c0c65e449b7cbe6d41e9b10786b311926030694089a44206820399d40c65d001960984980319d0bc6b21119ec0c65a449b78be6d31e9b0c786b1119a842267308196c1067a03925c006571519cc0c6720c99ec2065b4c1904cc63215186044606030f0d94640581955406543318c4546171118140c3c265190d60649541921406463318c0546161118100c3c150194cdc63e15185444603030f00dc63d2218bc0c3bf7119008862e0c184c20602030ef92863a3318b4986201518480c3bd58990d5c63a48954cce6372298d48862c15987c3261b0517a810536030ef1a463f22184478601030eed94553151868446000314d5306513318ac546101117fc0c3b9651940fc6473b1914dc64215183c445fe030ee19464f3b191088629151838445fd030edd9464e2218a00c3b622189c3060d0817ec0c3b56318fcdc6363318985460c1117e80c3b448992cce5522298d05661e0c98643060b0817e4145e90414d00c3b3481894785f8030ec9305523318cc8861d1117dc0c5333317b45460a1117d40c3af221870445f40314c88a5ed0817cccc622151824305ec030eb4445f20c15e80c531331884545eb030eac445300314bc325eb080ea422530080ea40e55b1117bc205ee341794cc5e3112c00cc5d41e2bfc449126517a1205d33b179878afe112445205d63f1770ec5db37176478afd112441945e7331790885d2112bf1505d3112bec2090e1e2be8545ce112434305cd3f9758be5ea1eb67446c4d112be422a2a039f580034e33178078af8112431205df2a1768985d82217544490b481778985d7112bd9205dd112bd42090a112bd02090922173c78af3112420bee481e97a446c4c08a8a420907039f540034d1e1964449061e2bc0446580c173078aef1124100c657112bb8209036516d1845b05d16a53059d481661105903b1610cc5812a15b8785641915605455111151594553611521745364c16cd205af4416a0dc59c33165cbc58f26160c885801e15e46456c1515a84456365154c785781515a43455009151194548111588245430814d594536821721f85c57a17014059e2f15dc8856819155c5454f111509945c7611711745bf4c1549205474414d0dc59b331658bc58e2616088857f1e15d86456b15159c445614c1548cc5952f16348857e1115803454e091505305472f163078575091500205334c14d2085c67e170de85be2f15d0885661915585454d1114fd205ae44169c8857d11157c3454c0914f9105a61e15cc2453d0814c9945b26116b5745a54c16692059444162ccc54b2a15b47855e1915545454a1114f1745bd4816b0cc5930c1519745bc26952c4455d0914ec205316516c5845ab5d1691305994816491058a3315f07853a191550545491114e5845c244168cbc5890814c1105a22f1620785720914e02052f1994e9f85c17a16ed845aa5d16852059144161ccc57b2f15c4885651e15708857a11156de85ba5d1681105862f15c07855a0814dd745b944167cbc5851e15bc445594c1419104f6331374bc4cb2212b420489651415744f55414b8cc4dc2f1328884ac081221945085d13f56050e5414354050b33136cbc4c92212ac204874c14b4dc5042f13d0884da1e13202048671141574485441490bc4f3221364784c71512a9744934413c8cc4d82f1318984b02212a46449d0812496250848925910483339400c04fc2f13c48a4e022135c784c51592bc3249b0511bd94496081209c44f5611215624fd48924d204834c14a51051e331358bc4c42212a0204816514a17451d44130cfc50c3b1428dc5072f13ec884a7081201945275d1470ec5092f13e8884d31e13042047f6514997451b221348784c01512942047e5d14691047d2f13e4884d11e12fc544a45d146510491371384cc4d02f12f8884a30812412252545148d10518339254bc47b22937c784bd1592b8544a20c92681446e4c1254cc4de2f12f02047961145d304d44812ecdc4a61511e1504c34811f4ce4913311ed745164413b0cc4992f123c884a1081239184d44413ac20476451488c04f82f13a88a4990412348a48f5d1455104e9331338bc4b82212606449c081231184a64413a0bc4b70811d1145213013dcbc4e71e12d85649804122c0c4735d1451104e6331334bc4b522127c30497081229745130c125020471441448bc4e5221330784b415127974511441390bc4b35d1441104e32f12c91050f2f1388784b10311c1304434410c8cc4182f1018543e4080f0d944425d10c56046d5011b0cc4172f1014543e3080f09944455d10e56044b54112940448331058bc404150f88203c15011acdc4412f10c0543e1080f013046a371100bc42f22105478403080efdc44425d0ef9104612f10b8884141e1008303e05d0f351042d33104cbc401260fac643e8150f7c203cc589115223d0440ef0ce43c3010e0bc42c22906c884121e1000563ea0c8f98143a7650f40203ba7110c5843be5890e5223cd480ef13046644116ccc4112f0ffc543de080ee5944655d1169103fe3f1124ec447371110bc437150f74203b8651191744593b11188840e1e0ff0543dc080edd944635d1160bc436221034783fb080ed974457440ed4bc435221030783fa0c0f6974456440f2cdc41c33102cbc3f9150f64203ca48918914460441154ce3cf2f0ecc8a41a1e0fe0563e90c8f94303d8050e99303cf331064bc3f7080ec5744544c103d103f6260f6c443b0540ff9203b5338f2ccc3b35d114d10427330f4cbc3c9150f5c203c846103d10426080eb91445f3010d0bc425228f4c103c7228f2574452441090cc4092f0fcc643e7150f58303d2080f19744510c0f38203ac5d114110423331020bc3f2150f44203c5460f6d104222f0fc4203aa451178c04332f1084783f00c8f44103c4030ea51044f2f1080884071e0fbc303d45d11391041f2f0fb97444d441078bc3ed441130bc41d1e0fb00c3a8338e84cc3a0110e143236d050d5810355330e4078384080d9d2038f3f0e94dc3a41e0e0c20366480e48fc3983b0e5cdc3951e0e0820365370e8c8838e080d90cc3a2220e3444381540e3c44380030d887837f150dc83036c080d84fe3922f8d447a38a118e204437e088dc40e36a000d3920351080da4cc39d1e0df420360480e70a8396260e5088391080d7d2039b260e4c4437b080d792039a110de844379030d74883891e0de02035c2f8e647a350118e1c22370038da00c35b000d34cc3501e0e184436f1e0d502035a110db8463541e0dd43036b080d640c353030d3c78374080d480e352110dcc0c3574c8bad302e4488b4d122bc378a88ce2973309fcbe2642f090c9a21d2288487a1fa1e076c661b71586a8541961185f83815c0d051032131090414220e70503201009a0381d800050658ba9942e2618b49762bb580d315034b500d24de2a1338a58cc27e2f898cbc2422688708a2111e87e4781da1986d8561a91506544617d0e056c341430c84c024104088398140c70402640e07500013d962f5650bc5862d95d8b1160302540bf9402fa378a80ce2953309f4be2622f09049a21b2288407a1f81e0764661b51586a0541941185f03815a0d05083212f09040c220e5050318100980381d00004e540d2940348378ba4dc2e12f8ae89a21a1e87dc781d81986d0541931185ec381590d0504241020883900e073000135403474c8d1930340378ba0dc2e0338b449a29f228a508827b1e08fc661b315869c541920e0560341400c84b824101050314100974c0cfcdc2df2f8ae48827a1e89847823e1187d8441d508838c0e072000132482ea4c0b9cdc29e3309e4bc23d260864781d41906c85418f710b898612d5d83892232d448c78ce2d02f8ae08a2932209e07a2601e08f05620f1187d4441d30c86983018e0885e8140c40402580e07100012dd62f561854d7611d4d0bd1222cf448adcce2923309dcbe25f2f08ec982182288387a1f41e0748641b11586945418d1185e432152088470140c30482d8100950381c00004a588bc52212b448380d22d8338b38c22c32f8ad88a2912209d87a25e1e08e85620d1187cc321a40885e0140c20482d4100940381bc00049920b4a0812d480b34cc2902f08e48820c1e0744541a3030249d62d965854d9412b5d82d1242d7448ad4be25d2f08e07a1f21e0740541a21185dc3415109846c240fe0883780e0b303024400048920aee080e2440ad0bc25c1e07c4441760301b5d62c4658475940e06182d1142c21e07c02411a0402c80c06c4c8cf130331488ca512318378a74ce28f3309d4be25b2f08dc9a21722882c7a1ef1e073c661b01586845418c1185d4381570d04f83212a0903f4220dd050304100900381ac00047658ced94330618ca1763174c8a712228e448968fc2fb3b0bdcde2f3370bb0ce2d62f8b049a2162288287a1ee1e0738661af1586805418b1185d0381560d04f4321290903f0220dc0503001008f0381a800046658ce99432f618c9d763164c8855222094487b4ec2f6338b549a29b228a30882721e8960782341986b85619f150628461730e05543413c0c84a0240fb08836c140bf0402380e06900011596339650cb9863265d8c55321ad488679121722f8b009a29a228a2c882711e895c78233198850562071187b0441cc0e05503413b0c849c240fa088368140be0402340e068000111c429c6d0855a41ad370a64cc2702f08c8982131e072c641ac150621863255d8c5122126448364ce2d42f8afc8a28a2209bc7a2561e08c4562061187ac441ca0c8674301870885c0140bd0402300e06700010d863245d8c4d22150448464dc298338a24cc26e2f8954bc2302288147a1ea1e07245619c1506184616f0c853c221180502f0120b104022c0e0660001092632c488c8d1631d448c48ce1242f835c8a2881e8950562041187a4441c80c866c301850885b8140bb0482c01008a03819400041710a39b420969067994126330a1cbc22f22080c781c71506680c0875d8c45321504c0491120af330a18be2532f08b8882021e87a0781c61185b43414e09845c240f70883540e0ae03021800040710969b41ed6905c9940d92f0948781e71105b00c0624c8465300d74882bcbc2511105ac241160402b40c061618c8976310488b21122af338534cc1372f8454bc0f52288007a1e61e071456199150610461690c8530221140502e8120ac0402140e0600000fd7630f448ab8de14d2f82acbc0832207fc7a1e51e0710461680d052c261130903d0220d30382a80c0820000f91631c448c38c22be2f8ab48a1371e8178461e411070c22167048448100f30383480003d378454ce0ab33017844166090444100a90301748a0f51e820d863215d8c35222c7448ab0ce28233099cbe24d2f089c8a14a1e8440780f11906ac5619815060c461650c85243013508843c140b90482a0100810381700003c5d8c31122ab2f8930bc2262685287a0a71e01fc461640d052030120098438240f00883400e0a60000ec9a11022829c2410d040294560f11181fd863205d8c2d222c6448aa8ce281330998be24b2f08948a1fc1e878c781bf15851c541331184303214608842c200ee0502e0120a40401f80e05a0000e97630a448aa4be24a2f08907a1e21e06f86614711828c34145098428240ed0883380e0a20000e51631b448c24c22bd2f8aa07a2491e088c461e11106f432133088160121090403b00e0cd0000e06610c15828c54058090420200cc0402852231f448c20ce2c52f8a9c8a2802209947a2481e0888561fb118780441bc0c865c3017f088584140b70401f00e0570000ddea3075d8a9912247440884be1df2f06ec7a1601182804407b08841c200ea0382780c0795d8c19122a52f8918bc2201e8778781ba11857c220560384180c0e90000d976305448a90be2452f087c7a1dd1e06e44615e08827c0e09d0301e000035158280540560402700c0540881ec3209f04026c0c053448c10be2a31e89107821e118770441b8088574100e803832800034⟩ ⟨10,0x530b00000000000530000000000000000000600000000000000000000000000000000000000000000000000000000000000000000004642c0000000000000000000000000001190000000000000000000500000000000000000000000530000000053000000000000000000000000000000000000000046400000000000000000465190011900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7000000000000000000000005300000000000000014c53000530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c00000000000000000000a300006000e225c97000e200006000002880000000000000180000000000000180000006000000000001800000000000000000000060000000000000000000000000000000000004000000000000000000001190000046400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c00000000000000053000000000000000000000000000000000000000000000000000000000053000000000000000000000000000000000000000000000000000000025c5325c000000000000000004640000000000000000000000000000000000000000000000000000000004640000000000000000000000000000000000000000000000000000000000000000000000000000046400464000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000530000000053000000013c50519000000000000000000000001c00000464000000000000000000000000000018000000007000000050000014c1000053028000180007418000003880001400001190000007119000034f00001800388060240002406000000000000000000004f05301942000000000650453000000000514c0000216000000505314c1416800158000003000003071502e80014c0000053000000000000000000530000000000000000000014c5314c6a0400600000000000000001400000000000014c00000530140014c53018000001d1840000000018000005314c0014c000000000000000000000007800000000000000000000000000001806000000000000000000000000000006070060180000000000000000000000000000180000000000000180000000000060000500000000000000500119000000000001800000004647b001190280c4640000000000001ed190011900000000a7000000000000000000000007b074000000000000464000000001800040a7000060000029c00000003880001400000000705300053000044f0000180038805024000240500000000000000000000019434f11900000000065051900000000000000001a1746430465194a4350011c000000c000000040153f00030001190000000000000000000046400000004640000000000000000000000464000013c50453000000011900000000000000600000000004f1194646a0000029c060000000000000000000007000014000000000000000000000046400001190700046519018000001d490000000001400001194640046400000000000000000000000140000000000000000000000000000180646400000000000000000000000000600000000004640014d3c00000000000000014d3c0014714c000000000053000000000000000000000181c01800000000000000000000000000000006000000000000000040000000000000000000140400004040000000000000000000000000000000120000000006040004b4000000000000000004bd19465190000000000000000000004170465194646c00053000000000000053000000000000000000000280000119000000011900000040a7464000011900000000a75c400001190b00000000000000021e000000000000000000000000000000000000000039cf5000000000000000000000000001800000000000600000000000b00000000018000000000000000000000000000000000000000000000000000004006000000000000000000000000038800000000000000000000000b22900000000000000000000000000000000000000000000000000000000000000000000000000014c0014c0000000000000180000000000000002c00000000000000000060000531580014c000001014c00000530000025c10000000000000000000000000000000000000000014c0000053000000000005000014000000014c13000000000014c0000000000000000000000000000000000000000000000000c0000000000000000000000000000000000ca7000000000000000000000000600000000000000634c000000600000000000000a00000000060000000000000000b8000000000000000000b00000000000000000001800000000000529c000000000000000000002c0c00000053000000002c00000000000005600000000000000029c0000000000a7000000000000000018000000000000000000007b00000000000000000000000970000038800000593d4a7000a500000018e23889725c06000002a4a7000e100000000000000000000018e2000060000014c000000014c00000001ec001ec0004053000530000000010000000000004000000003f00038800000003ec5314c530000000000000000000516c5314c538651c000000000000000000004640000000000e2000e20000a0000014c000000014c00000a7040530000014c0000000040660005304000000000000000000000000b00000000464004700000000000000000000119000e200000000000000000000000000180000000000000180000000000000000000000000000000000000018000000000000019300000001800000100c00046497000000b0000000000000000000011c000006e00001800000000000000000000000006d0011c14c000080e000970015f4645300000018006b8066d80601806000060e1ae0ddb6001a4001122611075c2c3c0ad175b30180000000000000280a76000000000180000000000000182c00000019ae0000000000000f03880000000000000180000006018060180001800000060000600000000000000000000000100000000000000000b00000000000000000000000388000000000000000000000029c000000000000000000000000000000000009714c0025c001ec0002800000000000001853000970007b0000000000000000000000000000000000000000000000000000000028060000000000000000000000000040000000000000000000000000000000000000025c00001ae6d800001ae481e9001ae000a40000001800388973940000014041b0040000000000006001ae0180000000000000000000000000000400004000000000000000000000000000600000018000000000000000000000000000001190000046400000004653c0013e4640000000001190000000000000000000000000000000000001800000000005314d1c000000000000000000000c000028000000046430000000000000119000000000000000000000005300000000000000000000000000400000053000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009714c970000000000000000000000000000000000001800000000000000000000060000000000000000000000000000000002c0000000000000000000000000000000000000000000000002c0000000000000000b00500000000000b00000000000000140000000000000000000000000000000000000000000000029c00000000000000000000000000000010000000000000000000000000038800000000000000000000000000000000000000000000000000000b01400000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000388e7000000000000010000000180000000000020000000000000000000000000000000000038800388000000000000000000009743c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c000000000000000000000000000000464004640000000040000000a000000000000000000000000046400464000000000000000000000000000464004640000000000000140000000000000000000000000100000000000000530000014c100000000000000000000000000000000000000000000000000000000000050000000000070000280000000000000000000000000000000000000000060000000000000000000a000000000500006078000000000000000000000000000000000000000005024100000001800000000000001400000000000000000000000000014c0000053000000000000000000000000000000028000000000000000000000000000000000000000000000000281c0000000000000006f4000000000010000000000000000000001ec00000000000000000000000000004000000530000000000000130005314c530005c000000000000000000000181014c5300010000000000000000000000000000000000000000014c53018000000000000000000000000000000000000014c060000a00000000000000000000000000005314c0000000000000000000000000060281014c0014c00000000280000000001c004000000000000000000002070000000000000000000014c00000001ec00000000000000000000000001000000000000000000000000000000000000000000000025c536f4970000000000000000000000000028976f40014c00000000000025dcc000000b00581c000000000000000007a00000000000a7000000000000000000001ec0000000000000000000000000000000029c00000004640000000000000740046519464004900000000000000000000000000051ed19465190007b00000000000000000000000000000000000465190180000000000000000000000000000000000000464060000a000000000000000000000000000119464000000000000000000000000000000050287b4640046400000000280000000001ea29c0000000000000007b00000000000000000000001197a00000000000000000000000000000000000000000a70000000000000000000000000000000000000000000000000000000464004651900000000000000000000000000002c0180a00119001194640000000000000000047c000007b0000000000001190011929c0081c000020781c065e8004651c000004640029c004640046400000050000000006000050000000000000000000001919464002880004000000001ece2000000140008c0008c000701c0140a388e201805024000240001805000000000e518000000054800000000000000063000000022b860000000000010000000180000000635197a00000000000a70000000006000000017046ca700000000000000000000000000000000000000000000846400000000000665800000000180000000000000000000000000000000000000000000000600000000000000014c0000000018530c01d00000000000000008c650000000097089b46dc00389b54a5eb389d6195e16a000000a60000000000018e338897018060000004c000000000000464004f1410005b000004640000000018000007d00000000000b400000000bc0000000000a7000530013c0014158c00000534f5e8000000001c00000001194f11901981470000400000000000000991900006464000000000000000000007b465e8001190007b0000000000040180000000000000000000000000000001ec000000000000018e2758980712a0755456400118000742604c670711e5201c000050401d0000014d3c0000002400024050041014c5314c091d4150000116c0a000060182609c270001902409041344f0533f5aa15ce2000000011e6250514c5351c09394090240601409018e607544564005d8f756161820618462e1a0658545b14d3d1540011406014538685388800000050bc051e4060000014c00000e2388e401800028060241414c0914c141685314c531585b14c001503000003099558401014c3c018060001f2a0000001014c000005314c5302464050000000009c6700000000000001e14c000000000006018e2000f889c06000000000300000000000013c48c1f018060000000000000068b00639400394000000000006018052581d0196b0015911800074b11f1750140015d574641c014000b01d000004653c00000018000000500000024060042c1ed1946519079370007d000015c00a0351900000041fb01800000001eca8074b20000900005000000000929c060b0061ed190b07b4642c0b00029c2c0b0007f8a929ca72b83c29c000000000000000a929c10000a72000a4ccfe6ad3c46464388000000015d894351946556188eb0781e07006078063b01d54559001253e95c58409490d58c1354a5595285b16c1000000000000000000000000005c1194f51c000430180086c5301a204641c0c01c1e4060000046400000e2388e425c000280600014000000000014d3c14c061c53d15c2c000000000000000018060183046406465290d51946519470c9464004683000000010a8638001b0a746432014060001f000260bc00000a7464000011946519079272a400000002c975000000000000005464000000000006000e2000f68d4064640000000000000140014c004f0065285305000000000000000000525190005300147000060b0000013c49820018000000001000002330e4100001016c061781220410040000000004012040130c800040bb0f06e4652f041064643a510710b1741b0530006b3a97f4883a5c42c8dcaf3ed16018e5000e50000000000018060403b00000018100180000000000060182c01830000e2000e200000000000000600000000000000091c2c4540014c0014c530405c00000000000000600000000000023c0b0a014c5314c5314c9c1805600053000530000004097040980023a018000000000000000000000000000050000000000000178036f40000000000000000014c0000005030000400300010040534f00a5385b0000a0000016c00000000001014c0051c0953414000050000000000001f116c0004c000180000010040000700a0b08a0007b000000000000000000030182e0000600ca70000000000018c300000040ce00010350060000000000070000282c00000230370287b0280a1ec000c8000002e018060182e0b006014060b02c0b0000b12c0158229ca700000000b529ca90c80029c000402c00000000890002c000914642c0b02c0002c01980000a7000732a40000000000a729c0002800029bb401e229ce5000000010a29c06000000000514dbd0185300000000000195e000000000600044000004721c14e2f4707b000020380025c000016a4707b018e27580677806018a912dd6125c6019a33fc98445e40c02c37000044000401014c0014c006f410000000007b00000018e2000003880002800029d80001014c1004053040530e4000401004000720107407f040800401013043134530b1943ecf5101a761c103451c8b4004e91432ccf2dc660b0b44b05d458a929c7b0007b000060c006001200d4002dc000180000000464004740000000000005c83b6b810484530400059810040000400670810000100012f0508b0dc766d8006640041dae0d56d5815c4b45b0195f398bd75cdb1c97e73d0345800388063880001806018a900010018000e400000000c00000000040000c000388003880000000000000009745ca7000a925d1725dbd0000014c00000000000025dcc0007b000ab000066f40000053000000000000006708001ec0001800000000023a0700600000000000000000000000000000000006000000000a06000040000000000004018060101000000000000183d00000018050281000000000130dc0a6bc9a04032000000480601406018006e52e7b9ae01800000004c4100080000000000100006f000001c0061c856154000080e00097000001dc5604006001ae001b601806050386b8386e92e019132611076cf10b1b301800001ae0000002800029d900006000000000087c000000000000051b0041b004000040f2394f900059000000000001800000060180605000000000c00000000000004b400011e846400000000000000000465e8000000380029c00000000100029c00245194653c02945001630000a0000000140000004f07b000000000004000000000180000000001190013c019902a40000000000000005314c00001720187b464005580656c002dc000280000000000007f4005c000000532dc7b018000000004000000530000014c00000000000000000000000000000000000100400600000018060000001800018060002c01800000000000600000000000f00600006000100281300000000000003c01809000000000000000000000000600006000e2000e2000060000000000000003880038800000000000027e2a00000000000000000000000000000000000000000000000000000000000000000000000000025c536f4970000000000000976f40014c000000000000275cd00000000000402c000000b00000000018000000000000018000000000000000000180000006000000000000000000000000000000014b6000050b000000000b005000050c80500005000000c00000000000000000000000000000c8060bc090002f00005000a700000000000b0002d400000a70000000000028a900000000000180000000000000000000000000002a4a700000000020000000000000000000000000018000000000005000e200000388000140000000000000001004c003880038800000000000001400000000002c3a40092400000e2000e200000000000000000000000000000000000000000000000000000000c01400010040000000000000000000000000000000ea000e9040e800000000000000000000000000400004c06000e2000e238800000000000000000018000140000000000308f89f92c000000000000000000000000000000000000000000000000000000000000000011900119464000000000000000000140000000464004651901575000000000000005000000002c0002c000000000000000028004640046400464000000000000000005cc0000010060004640046519000000000000000000234a0000000000010938000007b000100000000000041ae6b810000102540014c5614c530005316c53040000405314c1416dbe26c0002897040000000000000000000000000000000000000000000000000000000000000000000000000014050000a000000001c07018000000282600000000000001d000000000003c06000002a4000000009406000350000004c4600000000000180a0000500000000000000001400000090bc000c83c000000140000005028060000007800000000180000000000001600000000000000000000000000000000000000000000000000010028ab00000000000000000000000000000000000000050000a0000000018070000000014c5b0180000000000106f4536f4101701000000000000405f00000000000140000000830000000000000000000000614dbd25c0003000028000000000000040000001014dbd14c0c17c10000000280035cdf000da74c0000000000000001300000000530005314c0617814000a700000000000000000006040530005314c09180140000a0000000005704000001000000215c9000060000081c000180a041bd0005300000000a700000001c00007b000000000001400000000000000000040100301000000000000000025dbd001bd14c1a17c0000000000000009d734000000000000000859082c0160781c7b00000000000011946c06000000000029de8465e829d2429c0000000000054a0000000001800000000007b00000000000000000000019197a119000000880002800000000000029c000007b4651946519089281ec000000a0008759c000008459400000000000007400000004640046519019772a400040000000000000000000187b4640046519079292a4000280000000071ec0000029c00000001f9fa018000007b0000600000000050287b464007a119000000000004000001730000000000000000000000000014a7088a700000000000000000119001194651908d28000000000000000000234a00000000000000b0060007e9307b1ec7b81e0e81e0e01a14001194711900119001191ec0058d191ed19464a95c1195c0e10020702a0a02a07851198491984a120257a470000011946400000a701400018050147b1ec0500000000000000a0191900119001190000000000000065e800000100180600000000000007b1ee0c1fdbc4e5ef409e36b1c339423000000018b43a3b3b82507c2403cef08d535f108575595896135a3252df31745c0400000000000141d40000000019907e1587a18f490a70000000000025840000004d93000000001366806000000000000047018000004a0180613a1d14c5388e2408c34094231e8980000000090094ed770ee77c9e07c4b7744b71d384049e445e50e04b000150441404c14040537c05303c757c85e000000280000006018000c82d1f47d2a42f0b07b465e84f11909184001f7590000000a0002660d19028000619c01800000001fc0638800758e301c0a0000002dda09c6709d5419c152854c1400009c2604c28055cb059c51a42609c150541513c4f13d4b6210469c4f3dcc53160934a0f88405130f11a0d08543c314688d85e4588d4c8415bd32119830e55a304002c8bf2204210e050bc337f1782a0b22a8a82a882808aa000aa35cd93144f119596210b6a44f6984f5289231432624c08941e104ea0505e60d2b660b8315778dd91328932f1160ee3f8f4e0018e2000e23e228018000000000c106f40051c0f53dbf050000000000000031f500df6000007fc5e040000188e120482308a4d832618390c4c83088c0008a120b8614350c4a92c1892a483680a9000a9360d824049145c60c18a429e0121ad6f56e62d694b6310193b454c7041d0799d2314dd5fd80331ca2f9160ee40915d50c000000004f1260840600000000048d03e6c81a6c45f0546005c3f06813060000681470817050130548b0f8776e931055097a03d1d0771cc76178061dcea2f9db8e1cf4107745891464007a15603997001ed2dc000000000000039a5028045b0000001464a04000586547b01800000000400639406394e501806018060403c0180f0f006040060c8000540f0e8060c80038800388e200000000000000600099460009209f4600025dbd001bd14c1a17c000000000000275cd00000002440b000014b80000608cb80000629c06000b80c8b7014000c8002a8002dc0e000aa000e2000e23880000000000000000001400000093a815928303a400002490564a000159489b00119001194651908d79000000000000000000235e4000000009e4f0b0000001a942510007f7385d6f85b6f85b274601745316c1016c1b7080a25c10270000a4000e4130000e028360a8002d0b91482c2b00c0c82c068460380000000364000ac146f4006f45306c60001bd25014000000000006dc2000a7001d40008024dca0008572400014060000006e438307d464007a119464255e8007a17b2a40000000000255e800040005a0002199d80400018001f99b01800000259347b8517284d6384a1384c2567800591191ed6358cb367a0c02a0b5f4051f0000699f2a4a78320d24052149c76290c818523d0c77d0787e58c31c8f31a26094523ccc7055c40c9a179dd13160331639801a131ccd728be689160fa41918c492a51754de7299e67cc7,24,0x30120320099e20098e20019a20018a20089620088620120320020b20000b103303102301101d4e101d4c10154e101c4e101c4c10130310130110030310120110094a10014882005780000100238b00238900238100228b00228301a1c90121c10028ef0028ed0028eb0020e90020ea0020e800a0c90120c200330300230002a20300a20300286f00286b01a06d05206b00a06900206a01206102204900204003202702202501202300202300202101a00501200100a0010041d900419700418000408000417900416800413900410000480800480000401e00401200400b0040030040000006d70015b3050def040dbb000dab000d970005cf0485cb0005a30414c20c0cbf000c8e000c860004e30004e10804e00884cc0004cc0004cb0004c90804c80404c80004c00484b90004a90104a000049604049100048600048100048004070b000701000e1b000e1105066b00066004064200064008062300062000061700061300060b0c0607000607000605000601000600000d4f000d4e000d4c000d4b04055b00054c00050f001c4f00144e00144c00144b000c4f000c4c000c48000c3b000c300c046f00046f00045700044f00044e00044c0084480004480004400c043300043100042a00042300042100042200042000041600041000040f00040e00040c000408000404000400000a8b0182ed0102e90082e90002d10002c50002c30002930011c60011c40011940009ef0009bf0009ad00099f00099700099300098e0009860201ef0001ed0001eb0001e70001e60001e10001d10001d20001cb0001c90001c30201c10901c20001c20201bf0001bf0001bd0001bb0001b90001ba0001b70001b50001b60001b30001b10001b20001a50001a10001a000019f00019d00019e00019700019604019300019300019100019200018a0001860001810001820001800008e20008cd0008c90908c60008c20008bd0008b900089e00089a02088d00088e0008810008800000f70000f30000ef0000ed0000ec0000eb0000e90100e70400e30000e30000e20400e00000e00880d80000d80000d70000d30000d10080d00000cf0080cc0080cb0400cb0000cb0000c90800c80400c80000c80180c50100c60000c30100c10080c10000c10800c20100c20000c20800c00000c00000bd0000b80880b50000b50000b60000b40000b30880b10800b10000b20000ad0000ac0000a90000a50000a10000a000009f00009800009700009600009301009100009100009200009000008e00008800008500008600008302008100008100008201008000008000130300130100030b00030300030100124e00124c001216001206001201000a7f000a7b000a6f000a6b000a64020a4f000a4f000a4d000a4a00027b00026b00026809026700026700026500026409026308026300026100026000024b00024a00824300024300024200024002023f00023f00022b00022300022000021700021500021600021300021100020b00020900020a00020800020300020108020004020000020040010000094f00094a00093f00091f00091700090f00090d00090e00090c00090a00017d00017102016f00016600015b00015800015700015600815200014b00014900014800014300014002813f00013f00013d00013b00013700013600013404013300013100013000012f00012d00012b00012a00012800012700012300012100012200012000011a00011700011200011000010b00010a00010800010700010500010400010300010100010200010040100340100140000340000140000000105b00104f00102300101700100f00100900100800100400100300100100100000086200084f00084e00084b00084a00084000083f00083b00083500083200083000082f00082400082100082200081a00081200080d00080e00080b00080901080a00080a00080800080600080100080200080000007700007302006f00006f00006d00006e02006b00006b00006900006a02006502006300006302006100006100006200006004005b00005b00005a00005800005700005300805100005100005200004f00004e00004b00004900004a00004800004700004500004400004300004100004200804000004000003f00003d04003b00003b04803900003900003a00003702803500003500003406003300003300803102003100003104003200003200003003002f00002f00002e00002b00002900002a00002800002700002500002600002402002304002300002300802100002100002200802002002000002000001e00001c00001b04001a00001a00001800001700001500001600001403001301001300001300001100001200001000000f00000e08000c00000c01000b04000b00000b00000900000a010008020008000008000007000005080006000006040004000004000003020001040001000001000002010000008000020000040000000000⟩
def cs:=factsOf [fn,bk,fw,fx,bo,fA,bl,bm,bn,fE,fG,fB,fC,H,ah,a2,a1,az,aX,aN,n,bd,fD,bb]
lemma k0:c.B cs 0 128:=by decide +kernel
lemma k1:c.B cs 128 128:=by decide +kernel
lemma k2:c.B cs 256 128:=by decide +kernel
lemma k3:c.B cs 384 128:=by decide +kernel
lemma k4:c.B cs 512 128:=by decide +kernel
lemma k5:c.B cs 640 128:=by decide +kernel
lemma k6:c.B cs 768 256:=by decide +kernel
lemma k7:c.B cs 1024 256:=by decide +kernel
lemma k8:c.B cs 1280 256:=by decide +kernel
lemma k9:c.B cs 1536 256:=by decide +kernel
lemma k10:c.B cs 1792 256:=by decide +kernel
lemma k11:c.B cs 2048 256:=by decide +kernel
lemma k12:c.B cs 2304 256:=by decide +kernel
lemma k13:c.B cs 2560 256:=by decide +kernel
lemma k14:c.B cs 2816 256:=by decide +kernel
lemma k15:c.B cs 3072 256:=by decide +kernel
lemma k16:c.B cs 3328 256:=by decide +kernel
lemma k17:c.B cs 3584 256:=by decide +kernel
lemma k18:c.B cs 3840 256:=by decide +kernel
lemma k19:c.B cs 4096 256:=by decide +kernel
lemma k20:c.B cs 4352 256:=by decide +kernel
lemma k21:c.B cs 4608 256:=by decide +kernel
lemma k22:c.B cs 4864 256:=by decide +kernel
lemma k23:c.B cs 5120 256:=by decide +kernel
lemma k24:c.B cs 5376 256:=by decide +kernel
lemma k25:c.B cs 5632 256:=by decide +kernel
lemma k26:c.B cs 5888 256:=by decide +kernel
lemma k27:c.B cs 6144 256:=by decide +kernel
lemma k28:c.B cs 6400 256:=by decide +kernel
lemma k29:c.B cs 6656 256:=by decide +kernel
lemma k30:c.B cs 6912 256:=by decide +kernel
lemma k31:c.B cs 7168 52:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [fn,bk,fw,fx,bo,fA,bl,bm,bn,fE,fG,fB,fC,H,ah,a2,a1,az,aX,aN,n,bd,fD,bb] (mb (mb (mb (mb (mb k0 k1) (mb k2 k3)) (mb (mb k4 k5) (mb k6 k7))) (mb (mb (mb k8 k9) (mb k10 k11)) (mb (mb k12 k13) (mb k14 k15)))) (mb (mb (mb (mb k16 k17) (mb k18 k19)) (mb (mb k20 k21) (mb k22 k23))) (mb (mb (mb k24 k25) (mb k26 k27)) (mb (mb k28 k29) (mb k30 k31))))) (by decide +kernel)
end n12
def fH:=P n12.claim
def fI:=R 0x1e0781e 0x14987620 7 0x32b0e735ce739cb899ce1a3ce6ec16736 h (by decide +kernel)
def fJ:=F0 0x1ffffdf 0x14987653210 9 [bo] (by decide +kernel)
namespace p1ffffffk11
def c:=M 0x1ffffff 0x14987653210 11 ⟨1069,11,10,0x981d8761988216033070901d87619882160330705e2c07e2c0821603607066220882207e208580d81c1788822088208360d088208330707e1987e1783c208a82a07e1f8a82a0982d082208d22d09a20858158a0388d2348c20a8e234882154362d0aa26892208550d898208550d8822d0822a0a02a0982a0982a0a8260b420882328b42488216056280e2328ca30818388ca208550d8b42a89a248821543624082154362209022006240822d0822a0a02a0902a0902c0622d0e23a8622d08216056240ea308ea308c22d0b2288581580a2c0b0188b4388ea188b420858158983a8b42c8580d8c226088208580d810260c2220c222022220ea308b42c8a216056070c2308b0220b0348ca348ca2a0a8260b41543615436154362d0550d8b4208550d898308c2308b415436028a82d08215436240b42c8580d8c224088208580d80630888240c222022220c22d0550d81c2a0c230888368b02d0d22c0b4388b0240ea2c0b424858158b0220c22d092154362c0882d0aa2c0c222058158c2178b02205e15436220da368b02d0d22d09a16056308b4268550d8b02c0b43888826088040982c0983a8b42c8a207014028b00700a308882c088178e22205e040e22c088178b03a8e2388d23b91c3b8dc2d0d2328d2328b42d0ee390d4330b4388d22d1144104c368c22d08220044369244510426090130d2308b41fc580a8e2348b4388da30866110e2348c21982a2d0b43b8e4350cc2d0e2328b4431040c8da308b420880110da4910c4109824032328c22d07f16018328c21783c060e2328b4388da30866110e2328c2198183b91443114430ee350cc20880368ee3b0dc208803a88220104328c22d082200184912c23104308ca4b104328c2110c220880070ea308903b8ec37082200ea20880410d2308b4208800a9244b08c348c222488208580a823044003492c410ca308c2208800d904308443a8c2240223a8c2240ee4911443114431041303249114431244510c1fc581fc583b8e4350cc1fc583a8d23287f160d23287f160ee3b07f16104348c22d07f1602a388d2388d2410c2410c2110e23087f19858070c23b8ec1fc58410ca308b41fc58060e2328ca3088922082160230601100104308e23087f198580d8e2329043084430822308ee4b11c471041b92c470ee3b0dc0d8e236836450ee3b0dc0d8ea0d904308ea328c224018490ca4b104328ea308903b8e4330ea410c2208803a8c224010410903a8c22407f160c2040c23a8c22405f1783d0f000308ee4b11c471041b92c4711c4106e3b8ec3701c388da071143b8e4350ea410c220880410903a8c22407f160c2308ee3b0dc070ea07104348c21783c0a8c23a8d2308900a8d24b104328ea308902245e0f0360b81c001243a8c2241143a8da388d2328ea368e2348ca388d2329304b926479164392c47166538a04510c410ee130324911c451043b898244901b8671984c1100a4911c431043b898244901b8671983c0c82a029244510c57956538761511c410b42c86e4b10c410ca30cc22d0b2114320ac2a0292c45104328c3308b42c85e130451102b0880a4b11c5b95e5594e348ca1d8544b11443104328b12084c0c9244510430cc22c4982084c1142b0a80a4910c410c3308b12608820845110320ac22029244510c5d9665390c410a04911c410981b8584b10c410ca30c90198580c82b0292c410ca24490220671985e0a822029244510c5d9665390c410a01b924471042606e0d92c410ca2449019c661100a4b114410ca30cba24066130450f0360295e4b1244711443104328981b84c0c9765b966579565390c415043f0f4348cb328c22e8a026498240881d86f1b866178541344c1103c073ff,0x402c3c0000000805878080004001002000f089408000000000001e1228000000000e13a00000080995040200002cd09f08376efe1eb050d82cd09f08376efe1e2eac14360004ab1e112157e044ab1e113d7e2dd0afc145100d8002c3b1b803c204a79003c21ebf1ae93c8148082284a050440f0527a11abb7d01044501e13d01285d0509fbabaeb840000ad08e6d2f9ddfafdfbbefa5f3bbf5fbf7ddf7d0367c47dd7eb6bef71f75fadffaf7bbdc83beee6dfa3de3d7e66ddfa3d7e6ffcdfb76906ec7ad1ed5f5773abbdbed7fa21bb71eb4eaedf51ed7d7d77feb80b76ee07eddfbfff7fff77df7ffdfffdbfdff7ffdfffddfbf7ff7ffbbfbf7fdfff7ffbfffffffd,0x85b8017ce78b77372f6f96c669b68867d67066064b63c62961f60f5fe5df5cc5bb5a559158757a56b54e53351d5064f24e04d34c64a347f46d45b45043441f4073f23e73db3ba3a739b38f38537c37236635b35134733d33332a31830a2ff2f32e92dd2d22c72bf2b42aa29928f28327726b26125324923c23122721d2101fe1f01e41d91cd1c21b71ad19c18f18217616815d15314813f12d1221131091000f80ef0e60dc0d30cb0c20ba0b00a709e09608d08407b07106906005704d04403b03302a021019011009000,0x85b85584d84583d83582d82581d81580c7fd7f57ed7e57dc7d17c57bc7b47ab7a279a79178577977076876075875074873c7327287207187107086f86f06e86e06d66c96c06b76af6a469368a6716616546466386286126025f45ec5e25d25c75b65ac59b58d57756755b55254653e52e52151450a4fc4f04e24cd4bf4b44ab4a049548b48147346545344543b43042341640b3fd3ea3d53cc3c43b73ab39536a34f32731b3052e72cc2a529427b2602482292112011f11d71be1a419217e16914b13511f1060b6067001,11,5,0x3d3fa7f4fe9fd3fa7f4fe8fd179df2be47c778df13e0bbdf78eebdbfb6769ec7d6baaf53ea1d1ba0f3ce71cc394f28e49c7b8cf13e1bc2b826fedf3bcf766d7d93ad353e9bd199fb38e5dca991f1b627c3f836fa5e8bb7746e05b0b3f65ec6d84aed5a2a7533a4545284cff9df3866bccf9892e25649c9212023b46b8bf15223c39855076074017e2fa1eebd9736de1a9344644c4177aca572a594626446c869059f13ba6f0cd18b2ea5709e91d20a3e8700b20bc0f00f800,0x84200002000000000010800108420104010842108401080000000108400004000000000021000210840208021084210802100401080000000108001004210042100420080000002100020084200842008441084210044010000004010000008400004000884208420000010842100421084000000108021080211042108402004400002000000084000800108421004200840008401084020042008420084010800008001004210802108421004200842000401004800000108021084210802618c64110041000210c431848310842084410840210c600044218c611146108800108400086218844188421042208420108630002210c630886000445184220004210002104222084420863090650006210841084421844120021084210880318483280031084208422108c20084108002090010842118421100011004208463304211042110c6319084198c410063008631844318842088210004308c21088200842308863108411042011840108210006108820084021842100442004a00084208c4200422088a1088422042210420108230886208841100020884110820108c10800000442004a000825008411884008c2218822108221044210422088a108860004421102110420294400004110042104040082100021004017a4e7315431a444218a21146751c61088012800519d471842200405001042108710867294461a863094821042130d43184a40084108023494a54088211484491291086450c230904208423228611840410441004892908911043198412186920442188012286208021008012152422444110633082422862084220986920402108001842628884790400858b5b19a52081020a61012430809310404948302800,0x550ac2a8540c4290aa161210b0988582242c242139210989084a3742b19a150cd0a49884e4c4262621280cffc9884e4c426262128990a02a84e154230aa110310842a84848424242120890909083e4841e2420e8dd08c66844334212420f9210789083a0341c2420f9210789083a2f41c17a0e0210704c8401541f0620d16106c628361e40f08a07045034108164c41b08a05045024228103b41a0aa08161064628321e41808a0b845058108284c4192220c0790583c82a0841301a090bd05066828444172220b1110543c8282f41301a088bd04810822114131da08045048228223342c17a120890ac3c8462242a0f2110890a43c8424842819a13089094888402f41e0f20e8bd0603c82e1141508a0a07904c3c8241e41117a07879038228181140b222078790343c8180840a01a048bd02c5e8164440e222069110305e814034080f2058bd024108101e40a0f2048790203c820083fe089fd820fe8067f01e41c019fb82101c0680c0340501a0202100c068040340101a000bd01c3c8061140008a021110188880a1e40417a000fd00088804444011120d04501c1080c084050420204500c108040840104200044ff83c7f6083f9179ff8ccffc107fe083f80f1ff8ecff8a87f4543f9089fc038fe80a7f2003f7179fc0fcfe0907f4333fd199fe0ccff4907f22f3f71f9fb820fdc667362f3841318d088c5c325e4112e5199fb0bcf2c4c6aa333f5179e5098d50667e82f3c90c9a9984e64ba704333160f172098c6c325e848395221bf0ccd205e67633394179be888d1c3c6741e37a0a9a2088e442266e653f2131ea194f486e7e2223e2241f78ccf7ca07ec4c3f5111ef130fd0447dc153dd0a9ee1c4fc8d27a4333ed111ed88afa42a7a2053cf0adf4014f38e27e4693f1329f8088f9cd27e0223e6111f2920fa8a07d4032e2309f6984fb0c27d6223ea0a9e8194fa44c7c8653e31b9f40ccf9ce27d2693e3199f30ccf94907b0082e1261ec00cb80d27c4613db0a9eb9a4f84c27b4153d6349f0184f642a7aa032df115f2014f34457e015be30a9ec020b780a798713d4349e9088f5c907a2483d02a1e8940f409079e153cd241e6088f38a879e4c3cc329e3864e90ca744373c6111db920f1066768503cb261e5088ecc98792153b2111e1854ec4e278e653a2199e1088ec04577c0c3a1029cf856ef40a73c713c7329e3194f1444778653c5111dd888ee89077e503bf041d4984f08c2782613c0111df830e80ca77c193b9329dc0dcef466778713be329dc0cceec66774483ad041d4120eb41074e653b7309d8030eb0ca76c613af061d5994ed4c275c0c3aa041d3120e9422750483a50f1d4844e9c2274c22bb9029ce88af142b770153ad041d2814e70e2748653a2111d6120e8490740543a1281d0120e7c1873a4839c111cf150e7c90738613f32e9e4120fc04c6b226358131ab910f144c6ac613ef2e9e2078c402a5de333ee061770bcf0c1061e333ec179e0844c38185da483eb221e0044c34185d8333ea179df984e545e66c1538b2a1cd878cd4187140c389389cc0cce4c3c6680c3883a9cb920e481870e41398201cb844c301971c053850f199054e3c1871a4839108998920e4422660613940f197984e4c3c65c6139208996194e60ca72e46390329cd130e589071e1e32b061c6078ca86672211329329c71d4e389071a1e3280a9c6078c9c3c64c0830b309c4184e1cc270c483852c1c2844c94c26fc2f378111b2150e103c6ee153630a9b11c4e04666f81e3760a9b09d4e00906f615360209c0900e002b6cc0835c029ad078dd02a6ca0c35e241bd044dcc986f411372309be878dc4c26f81e370309bd844db8ca70265380231bc994e0c986fe4836d179b9930db45f6e82f372045b600eda8006ce1136b041b4984dd85e6e061375179b78bcdb8106d03337a089b6994d98ea6cc483650f1b6030d743c6d60335b309b0984d80c26be4835e0f1b5054d743c6d21e368241ae160d70106b64835a2c1ad044d9c766322a2f1241f4910ef8907d0443bd329ac920f9c326ae65356221de064d60d26b265356241f3110eec226140c2eb241f2910ee8907c8483e31b9ac8dcd608877237357221dc0dcd58ca6a2483e10c9a6994d40667c01934c329a5110ed83269e65349179da864d38c27be5d3b40f184854ba8a06aa4c354199ef0bcecc986a6333dd179d9030ba4667b82f3b1041841a4d44ca694483da221d7844c1c185d069350329a48ccf645e75c1130606173854c502260a0c2e60416e8ccf60105b869351329a7920f58d26a06534e199ea8bceb4186266934d329a5110eacd269865349179d5184d20886f015340179bb920d181867e333450f1ba830cf85e6e815343061a1120d103c6e64c3440f1b9184d1c5e6e261346309a2878dbc3c6dc0c33c199a2078db4906862f36c061a08bcdac906842f36a0a9a08bcda45e6d04833c2a19e020c10c267e6133e3099e878d9cc267644336111918bccd490672153221999c078ccc2a6422f3320a992030c789066e1e3312419b878cc0c26742f32f3099c984ce03c65a1e32c0a98f920ca45e6624832917d990bccc01165603b2800192844ca81064e6133417997184ccc5e65a0832617996120c905e6560c31d17995120c7ca863e0331c30991184c84c2640333370f194920c785e6501531d179938bcc98106381e325309e98ecd48886cc112db3298d9b4c6c6671e2f365111a1878c9098636192f3221b20bcc8ca86342f3630f1b11a4c603c6be11320199e8878c7c667a01b3183298c044b68a862e082d90416c1c4c54105ae223140d98a832c48105a80531104169820b445e752032d02418a020b3c906262f3a82c18a120c4c5e74e032ce019668bce98ca62a112cc179d2854c4cca6247531224188820b1cb0622032c601962920c40666121130304181088c3c2a6102f30c11182820c0444614083000197f984c38105fc6130d0417e920c30b06180330b19985020bf0105f6483050417d160c14065f2032f830983820bdcc260c082f601982078c2c22608483010f17d160c043d6001e2ff08d7e044be4005ea112f80f17d80cbd4ba7463b34b241c7088c48ca5e86d2f4199c68bcd78446841e31e2617a098bccca5e66d2f3199c60bcd74446821e31d241c58ccd00a85e43338a111c49a4bc04470c1533d179d0888cf05e7400e2f032978120bbc665d41e30308981088bb82a5d22f35c11173044c04445d6113000417f984bb4225fc612ec0897e8ccbac225f8112fb24173044be8b05cc082f90417c184ba0225ee612e70897b078d6c22638082f50f16d150b94225b2112d838971820b54445ba15adb0896a038b8c0a588082d208968920b78225c24c2de0f171044b80225be2f2e204168120b742259e482dc17970960b74985b82f2e004167020b345e5be2f2de0a96e194b6cea5b6482d40f16786cb301c590002c72c16a0beb443c5a0112ce00163044b340058a612d719969930b58c25aa332d232971844b2090588112c72c162020b181058a33385179ad054c4410588333cf179cf8ccf385e73c333cd199e60bce745e738822bd3f15a1e8a1cca4a46124c2e9159307a4903b4441bf1b8c80cc6205e2e626149110a08784c0e25864824b221150cc7645e37c2618f110c38645202225e6d2c234960920acc8850c371e80f0b9054500985783324a179148986384430c19147088971a4b0090564442851b92889879c2a27e482b1221420dc9404c3cc11171241239108986e3c626997110c20785c0332a61513e0889603842c4d32c1995207085218af86e32a261514715f12091088446331d6178dd89865044304191500889509864c3229e652ba1791108875432570652b7199218786e832572692ba3295b8cc9085e442221d40f0dca08aec9048244220198e98bc6e05e43a221d01991f0786d4ca55e33aa21314b088a4c0a51c652a319954888a48ca52a372ae19d5608aa844453811129029469c4abcda5466929519d558ccaa0455402229b0a9488204a00a518922b64515aa08ac09855a482a71994d098a504553e15290029458cca781024e332a40a9478204986755422a9d1114b8204940a5146528219d3a8649902a4c20525c3293b0cc9f02a4c0652631b9408ce9fc454e82226f0893481496ce25046d276329318ce9f8664f622a73111370449a0184be0525a49144a18a21045064c2802413d0cc9b4324c422a720612f014964664e2112671993b830974224cc33a7d115380889a8224ca0525824157910a086f3f6331cf178da0986303228a0e1092415709a7e84439c0e1082214089a7e43c3660e1074312b184ab06e3f02a254431299749fc6e3ee2a2554512b21894cc25565d27e1b8fb0785bc2a27a612aa1b8fa9749f46e3e86524d241549109f0da49a482a82213d854604222dc0c13c0409220893c9054c442790f0b68544ed0449c612a52e93c0785b02a274482a42213b99491cb447a5923c0f0b58568dc0a45c65238241218786c8ea48e65238245221209083c36215a3a088b50328d8184640522d088b48328d40a4582f1b01111c8548d03c35e82249261231209005e35c1523141124194914c247e15230178d60548cc9047c1e1ab178d50445a03c352652262d10e16486c4541c11203028ff99483c904441e2193a9131a483c91446482210f10c0568342a4140ca06041010147f82b41808201028fe8bc85c44416152050f10b2088a09844a4821f1790a8888250444e652243090f0888209043a1e21317909054810104002f2110f10809a6483329c0e1062655f120a8c884ec3724d134c889862c3329a1914407082a187ecc25445d2751d8f98a87c10c3e4612a1280fd1307e0543de861ee2e93a1407e4983ee2a1f1490fda287c90c3dc612a02e9399307d83c2ce151393094f9749c8c253c5d2710f0b30544e0c253a4c1f52e9381307d0ca3c6221800f0b28544dc22246651e22414e06477822244651dd221378647842a2fe751e3348f1194774905364426e0a8bf0445901826c081210a8be84458c1826a08120450f6a187ad043ca612992e9360987803c2c4191dc0a89a2287b10c3d4821e42414c1109ac4c3be1e1610c8ed8544cc9052e0811f221350545f0ca39e261cd0a8e3194730903aa371ce1790c9c473cd2398489d6240ea0bc8602b39611160064e48307140a38044217110e50547205e42c821d8308e905471018386821d7240e88bc8502a384481d0179099108482a38e44211088af8bc840ca368221a60c8d019467c90374371b3178d91c46d0ca33e489bb240dc8bc6c42b350151a5064cf02066c0a332441b0110d38546745e35e821bd308db8886902a346821bc240db0bc6b444344441ac0a8ce0206689036a2f1ab220d50bc6a49052c379f3198e683841098574482951bd2b0bc83c4d3e4261e2110e60444781c2064c2b91bd2a89a7c44c3c20e102430cb974838a03241e11d430c89a4658ca32a2614c4b0cba38644ca3284823a221068cc72c5e3501914b0888e1108302223648239221058cc7285e34e651930c8a5194630905262f1a6328c5920a48583127118c368c5920a445e4141e1a506099120a403c3464828f410c68bc81c4c3141e1a1328c20cc600582f6159790888d0145d8ca2f444269110bf9d4610ca2f448982221340cc604442fc0c9780408c8145d4442fa0c9770408c0145d02222e442670408b1109981022a82185260c1844450884ca2217c040889945c0882d633165088ae9d45c0672de3316e178b508a59c442c81e160060af0205700a2aa2f169110b182056c662cc1115a040ac844560102ae2f1680f0af820558884c8379f0178d00384049857037a54134f78987781c2004c2b7221318de94c66470269ee130ee87867c2a2f40e0ff430a99848dca029c33179430a69a4548ca2a23714c4b0a9a38534ca2a048236221030cc7245e33c2614b110bc1208d4442ee48234221028cc7205e33a6514f130a51208cc88408331c7178ce194514884c2331c6328a21109803628471145368a211097c66464221c5088af110978443864425d410a30cc8bc4c286221c13289f11080c6626e1e15d3a89f0ce4f4662782f2021149c8884d83c33615132088ae0144c45e40222135088ad8cc4e03c2b4111590f0ac04455c5e4001e19a088ab1944b0662462291d0f08d06c4400a21e6511e22094888488ea2586911e244951104a066248221210ac8e0444640a21c221200ac8d8444600a21a1e117220938444588824c111152209288847d0425a4c12b08889044444ca2186510b241171107fc6e20c22176088879944249051c4425c13082064404ca20a4c10a32881920a346e210191003287f91096c6e20e191023a8859c4424da20a691033287f920a30884b43322d178ff0887003c33215175088aa8304c41021c3322c178fe8545d01021a4828b2212c920a28884b0860f8308619742d8a014e4c09d1bc3a8cc1a45e0bc2684f110210780e41c056860d03087697437c9914a48094220438ec1e06e0de2a052130240380a90c14c690f732c7b1843b0ba1bc4c0c81bc3a0dc1b84d09c2604707014a181dcca1e6610eb280679323348816a378a41b84e0cc24c540a21e03807014218140ca1e45d0dd2806713233090184378a31b84d8bc218540ec2206807013a583e1241a08e0a64503ba18140cb1ea650f130875174370991964c0c7240609102d06f1443709a198490bc2144d0e62606d110338781743309a190460a8208440dc1c04c480c0220598dc2644d0e4220660f02e0661302a08011036070129842fcba16448091220420dc1c4660ca2604b0f01a9202f88816233090178418440d0c21d05d0da1bc508cc2385e1022606c0c822838090fc1ce7a0d9260500bc16c4407e610e62e86c0881903c0b41503e088198bc2003c0b2658f43087297435c981882687013035866128320880e0233f0721e83585e0b02203d30871974354440c61e0570a81e0440c88815c1e0563287798438899194440ad1bc4f8dc2586611811031070111842ecba1584808b2203f0981243c060610e1220558bc1f42a0765d0d4088179943b8ba1a64c8c92405d0de2786e12a2f07c11030838084c21725d0aa240451101ec660c05d0d22405c0cc2243c0aa440a91783d078150c21c05d0d12405b9102a0661102f0791102f87814c2a0741102d⟩ ⟨6,0x1100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000054000000068000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000039200000000e0000000000000000124800004b148000000000000000000000000000b9c00000002c00000000000000009d000001200000003040000000000000000000000000000000000000000038000300e00000000000000000300001300000000000000000b0000c02c000000000001400e0000000000000c001f00000000000000000000000000000000000000000000000000000000001aa0001a6c00000000000520000020000060000000005c000000000000000140000008000050038000000000000084000000028000000000000000000000000000068000000001200000000000000000000000000000001500000000000001a00000000005b0805406c000000000000000000000000001b00000000001500000001b00000000000001000000000000000000000000002c5970000000000000000000000000000000000000000000000129400c0107480205c4049201200e000492000c009d001200e0004804800156e8000000001540002ac05550ce0000000d302a01f543380015003800000b9b00000000000001ba1b00001b6c725b0120050080005c010c8804802150008cd0000326e80000c00000258c06c0b8071b0000000000016c20150006c001b0326db0000c000000095b01b0016c201501b000b4065b00000000060000000000000000000002fce676991e0d249278055581e01b6e37838dc6de0db6dc024,21,0x21b80105c0080e004050005780023c0011a00089000438002140047e0021f001068040fc0203e0091f0008f80047400238001170008a80017c0007e0081f0000f8000780103a0081b0000d8020640002e000150000980003c0001c0000d0000480001c0008c00025000028000100004600042000110000080008200021000008001000004000000⟩
def cs:=factsOf [h,n,fI,G,aj,eT,bf,bc,fJ,X,ai,eE,v,b1,du,dY,a9,eD,bg,e9,fH]
lemma k0:c.B cs 0 128:=by decide +kernel
lemma k1:c.B cs 128 128:=by decide +kernel
lemma k2:c.B cs 256 128:=by decide +kernel
lemma k3:c.B cs 384 128:=by decide +kernel
lemma k4:c.B cs 512 128:=by decide +kernel
lemma k5:c.B cs 640 128:=by decide +kernel
lemma k6:c.B cs 768 128:=by decide +kernel
lemma k7:c.B cs 896 128:=by decide +kernel
lemma k8:c.B cs 1024 45:=by decide +kernel
lemma claim:Fact c.fact:=fromReady c [h,n,fI,G,aj,eT,bf,bc,fJ,X,ai,eE,v,b1,du,dY,a9,eD,bg,e9,fH] (mb (mb (mb k0 k1) (mb k2 k3)) (mb (mb k4 k5) (mb k6 (mb k7 k8)))) (by decide +kernel)
end p1ffffffk11
def inputWords:List (BitVec 25):=[0x1f,0x3e0,0x7c00,0xf8000,0x1f00000,0x108421,0x210842,0x421084,0x842108,0x1084210]
def targetWord:BitVec 25:=21646797
def rowIndex (k:Fin 25):Fin 5:=⟨k.val / 5,by omega⟩
def columnIndex (k:Fin 25):Fin 5:=⟨k.val % 5,Nat.mod_lt _ (by decide)⟩
theorem inputProfile:∀ k:Fin 25,inputWords.map (fun v => v.getLsbD k.val) =
  PEqualNP.Represents.oneEach (rowIndex k) (columnIndex k):=by decide +kernel
theorem targetProfile:∀ k:Fin 25,targetWord.getLsbD k.val =
  Nat.testBit 21646797 (5 * (rowIndex k).val + (columnIndex k).val):=by decide +kernel
theorem transfer (cert:Lower (fullMask 25) (inputWords.map BitVec.toNat) targetWord.toNat 12)
  (C:PEqualNP.CircuitLowerBounds.Circuit) (fan:PEqualNP.MetaComplexity.FanInTwo C)
  (rep:PEqualNP.Represents.Represents
   (fun (i:Fin 5) (j:Fin 5) => Nat.testBit 21646797 (5 * i.val + j.val)) C) :
  12 ≤ C.size:=by
 obtain ⟨vs,len,built,sub⟩:=hcsBuilds inputWords C.gates fan
 let eb:=C.gates.foldl hcsStep inputWords
 have same:eb.getD C.output 0=targetWord:=by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let k:Fin 25:=⟨j,hj⟩
  have hbank:=inputProfile k
  have hfg:=targetProfile k
  have hbits:=hcsFoldBits inputWords k C.gates fan
  have hevj:=rep (rowIndex k) (columnIndex k)
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun z => w.getD z false)])
   (PEqualNP.Represents.oneEach (rowIndex k) (columnIndex k))).getD C.output false =
   Nat.testBit 21646797 (5 * (rowIndex k).val + (columnIndex k).val) at hevj
  rw [← hbank,← hbits] at hevj
  change (eb.getD C.output 0).getLsbD k.val=targetWord.getLsbD k.val
  rw [hfg,← hevj,← hcsGetDBit]
 have av:qi (fullMask 25) (vs ++ inputWords.map BitVec.toNat) targetWord.toNat:=by
  rw [← same,List.getD_eq_getElem?_getD]
  cases h:eb[C.output]? with
  | none => exact Or.inl rfl
  | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
 have lb:=cert vs built av
 change 12 ≤ C.gates.length
 omega
theorem wordLower:Lower (fullMask 25) (inputWords.map BitVec.toNat) targetWord.toNat 12:=by
 have h:Lower (fullMask 25) p1ffffffk11.c.stock targetWord.toNat 12 :=
  hcsLowerEq (by decide +kernel) rfl (by decide +kernel) p1ffffffk11.claim
 apply lowerWeaken h
 have inc:(inputWords.map BitVec.toNat).all (fun w => decide (w ∈ p1ffffffk11.c.stock))=true :=
  by decide +kernel
 intro w hw
 exact Or.inr (Or.inr (of_decide_eq_true ((List.all_eq_true.mp inc) w hw)))
end
end PEqualNP.Outside.V_meta_123943__k12.Certificates
namespace PEqualNP.Outside.V_meta_123943__k12
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit where
  gates := [⟨.or, [6, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.not, [18]⟩, ⟨.and, [14, 19]⟩, ⟨.or, [11, 20]⟩]
  output := 21
theorem witnessLegal : FanInTwo witness := by
  intro z hz
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem readsBack : NestedCover.ReadsBack 10 witness := by
  intro k hk a ha
  change k < 12 at hk
  interval_cases k <;> simp [witness, NestedCover.gateAt] at ha ⊢ <;> omega
theorem witnessSize : witness.size = 12 := by rfl
set_option maxRecDepth 8000 in
theorem computes : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21646797 (5 * i.val + j.val)) witness := by
  decide +kernel
end PEqualNP.Outside.V_meta_123943__k12
open PEqualNP.Outside.V_meta_123943__k12
theorem PEqualNP.Outside.V_meta_123943__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21646797 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21646797 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨⟨witness, witnessLegal, readsBack, witnessSize.le, computes⟩, ?_⟩
  intro C fan _ rep
  exact PEqualNP.Outside.V_meta_123943__k12.Certificates.transfer PEqualNP.Outside.V_meta_123943__k12.Certificates.wordLower C fan rep
