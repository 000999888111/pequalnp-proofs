import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_60253
namespace Engine
open PEqualNP.CircuitLowerBounds
abbrev RowNv(nv:Nat):=Fin (2^nv)
def mask12:Nat:=Nat.sub (Nat.shiftLeft 1 4096) 1
def mask11:Nat:=Nat.sub (Nat.shiftLeft 1 2048) 1
def mask10:Nat:=Nat.sub (Nat.shiftLeft 1 1024) 1
def mask9:Nat:=Nat.sub (Nat.shiftLeft 1 512) 1
def mask8:Nat:=Nat.sub (Nat.shiftLeft 1 256) 1
def maskC(nv:Nat):Nat:=
 cond (Nat.beq nv 12) mask12
  (cond (Nat.beq nv 11) mask11
   (cond (Nat.beq nv 10) mask10
    (cond (Nat.beq nv 9) mask9
     (cond (Nat.beq nv 8) mask8
      (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 nv)) 1)))))
def mkLo12(u:Nat):Nat:=
 Nat.div mask12 (Nat.add (Nat.shiftLeft 1 (Nat.shiftLeft 1 u)) 1)
def lo12_0:Nat:=mkLo12 0
def lo12_1:Nat:=mkLo12 1
def lo12_2:Nat:=mkLo12 2
def lo12_3:Nat:=mkLo12 3
def lo12_4:Nat:=mkLo12 4
def lo12_5:Nat:=mkLo12 5
def lo12_6:Nat:=mkLo12 6
def lo12_7:Nat:=mkLo12 7
def lo12_8:Nat:=mkLo12 8
def lo12_9:Nat:=mkLo12 9
def lo12_10:Nat:=mkLo12 10
def lo12_11:Nat:=mkLo12 11
def hi12_0:Nat:=Nat.xor mask12 lo12_0
def hi12_1:Nat:=Nat.xor mask12 lo12_1
def hi12_2:Nat:=Nat.xor mask12 lo12_2
def hi12_3:Nat:=Nat.xor mask12 lo12_3
def hi12_4:Nat:=Nat.xor mask12 lo12_4
def hi12_5:Nat:=Nat.xor mask12 lo12_5
def hi12_6:Nat:=Nat.xor mask12 lo12_6
def hi12_7:Nat:=Nat.xor mask12 lo12_7
def hi12_8:Nat:=Nat.xor mask12 lo12_8
def hi12_9:Nat:=Nat.xor mask12 lo12_9
def hi12_10:Nat:=Nat.xor mask12 lo12_10
def hi12_11:Nat:=Nat.xor mask12 lo12_11
def loC12:Nat->Nat
 | 0=>lo12_0| 1=>lo12_1| 2=>lo12_2| 3=>lo12_3
 | 4=>lo12_4| 5=>lo12_5| 6=>lo12_6| 7=>lo12_7
 | 8=>lo12_8| 9=>lo12_9| 10=>lo12_10| 11=>lo12_11
 | _=>0
def hiC12:Nat->Nat
 | 0=>hi12_0| 1=>hi12_1| 2=>hi12_2| 3=>hi12_3
 | 4=>hi12_4| 5=>hi12_5| 6=>hi12_6| 7=>hi12_7
 | 8=>hi12_8| 9=>hi12_9| 10=>hi12_10| 11=>hi12_11
 | _=>0
def loC(nv u:Nat):Nat:=cond (Nat.beq nv 12) (loC12 u) (Nat.land (loC12 u) (maskC nv))
def hiC(nv u:Nat):Nat:=cond (Nat.beq nv 12) (hiC12 u) (Nat.land (hiC12 u) (maskC nv))
def ValidWord(nv w:Nat):Prop:=w<2^(2^nv)
def properNv(nv w:Nat):Prop:=ValidWord nv w/\w≠0/\w≠maskC nv
def flipOp(d:Nat):Nat:=cond (Nat.beq d 2) 3 (cond (Nat.beq d 3) 2 d)
theorem lt4_cases{d:Nat}(h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem flip_flip{d:Nat}(h:d<4):flipOp d<4/\flipOp (flipOp d)=d:=by
 rcases lt4_cases h with rfl|rfl|rfl|rfl<;>decide
@[local simp] private lemma testBit_land' (a b r:Nat):(Nat.land a b).testBit r=(a.testBit r&&b.testBit r):=
 Nat.testBit_and a b r
@[local simp] private lemma testBit_lor' (a b r:Nat):(Nat.lor a b).testBit r=(a.testBit r||b.testBit r):=
 Nat.testBit_or a b r
@[local simp] private lemma testBit_xor' (a b r:Nat):(Nat.xor a b).testBit r=(a.testBit r ^^ b.testBit r):=
 Nat.testBit_xor a b r
private lemma testBit_shiftLeft' (a n r:Nat) :
  (Nat.shiftLeft a n).testBit r=(decide (n<=r)&&a.testBit (r-n)):=by
 change (a<<<n).testBit r=_;rw[Nat.testBit_shiftLeft]
@[local simp] private lemma testBit_shiftRight' (a n r:Nat) :
  (Nat.shiftRight a n).testBit r=a.testBit (n+r):=by
 change (a>>>n).testBit r=_;exact Nat.testBit_shiftRight a
private lemma shiftLeft_one_eq (u:Nat):Nat.shiftLeft 1 u=2^u:=by
 change 1<<<u=2^u;rw[Nat.shiftLeft_eq,Nat.one_mul]
@[local simp] private lemma testBit_one (k:Nat):(1:Nat).testBit k=decide (k=0):=by
 simpa[eq_comm]using Nat.testBit_two_pow (n:=0) (m:=k)
private lemma beq_false_of_ne {a b:Nat} (h:a≠b):Nat.beq a b=false:=
 Bool.eq_false_iff.mpr λe=>h (Nat.eq_of_beq_eq_true e)
private lemma ble_false_of_gt {a b:Nat} (h:¬(a<=b)):Nat.ble a b=false:=
 Bool.eq_false_iff.mpr λe=>h (Nat.ble_eq.mp e)
noncomputable def forceN{β:Type}(n:Nat)(f:Nat->β):β:=
 @Nat.rec (λ_=>(Nat->β)->β) (λg=>g 0) (λk _ g=>g (Nat.succ k)) n f
@[local simp] theorem forceN_eq{β:Type}(n:Nat)(f:Nat->β):forceN n f=f n:=by
 cases n<;>rfl
def forceB{β:Type}(b:Bool)(f:Bool->β):β:=
 Bool.casesOn b (f false) (f true)
@[local simp] theorem forceB_eq{β:Type}(b:Bool)(f:Bool->β):forceB b f=f b:=by
 cases b<;>rfl
noncomputable def forceList{α β:Type}(f:α->Nat)(l:List α):(List Nat->β)->β:=
 List.rec (λk=>k []) (λa _ ih k=>forceN (f a) λx=>ih λxs=>k (x::xs)) l
theorem forceList_eq{α β:Type}(f:α->Nat)(l:List α)(k:List Nat->β):
  forceList f l k=k (l.map f):=by
 induction l generalizing k with
 | nil=>rfl
 | cons a l ih=>
  change forceN (f a) (λx=>forceList f l λxs=>k (x::xs))=_
  rw[forceN_eq,ih];rfl
def zN(op x y:Nat):Nat:=
 cond (Nat.beq op 0) (Nat.land x y)
  (cond (Nat.beq op 1) (Nat.lor x y)
   (cond (Nat.beq op 2) (Nat.xor x (Nat.land x y))
    (Nat.xor y (Nat.land x y))))
def binBool(op:Nat)(a b:Bool):Bool:=
 if op=0 then a&&b else if op=1 then a||b else if op=2 then a && !b else !a&&b
theorem zN_spec(op x y r:Nat):
  (zN op x y).testBit r=binBool op (x.testBit r) (y.testBit r):=by
 unfold zN binBool
 by_cases h0:op=0;· subst h0;simp
 by_cases h1:op=1;· subst h1;simp
 by_cases h2:op=2
 ·subst h2;cases hx:x.testBit r<;>cases hy:y.testBit r<;>simp[hx,hy]
 ·simp only[beq_false_of_ne h0,beq_false_of_ne h1,beq_false_of_ne h2,h0,h1,h2,Bool.cond_false,ite_false,testBit_xor',testBit_land']
  cases x.testBit r<;>cases y.testBit r<;>rfl
theorem lt_two_pow_of_testBit{m k:Nat}(h:∀r,k<=r->m.testBit r=false):m<2^k:=by
 have heq:m=m % 2^k:=Nat.eq_of_testBit_eq λr=>by
  rw[Nat.testBit_mod_two_pow];by_cases hr:r<k;· simp[hr]
  ·simp[hr,h r (Nat.le_of_not_lt hr)]
 rw[heq];exact Nat.mod_lt m (Nat.two_pow_pos k)
theorem testBit_eq_false_of_lt_pow{m k r:Nat}(hm:m<2^k)(hr:k<=r):m.testBit r=false:=
 Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hr))
private lemma valid_land_l {nv a b:Nat} (ha:ValidWord nv a):ValidWord nv (Nat.land a b):=
 lt_two_pow_of_testBit λr hr=>by rw[testBit_land',testBit_eq_false_of_lt_pow ha hr];rfl
private lemma valid_land_r {nv a b:Nat} (hb:ValidWord nv b):ValidWord nv (Nat.land a b):=
 lt_two_pow_of_testBit λr hr=>by rw[testBit_land',testBit_eq_false_of_lt_pow hb hr,Bool.and_false]
private lemma valid_lor {nv a b:Nat} (ha:ValidWord nv a) (hb:ValidWord nv b):ValidWord nv (Nat.lor a b):=
 lt_two_pow_of_testBit λr hr=>by rw[testBit_lor',testBit_eq_false_of_lt_pow ha hr,testBit_eq_false_of_lt_pow hb hr];rfl
private lemma valid_xor {nv a b:Nat} (ha:ValidWord nv a) (hb:ValidWord nv b):ValidWord nv (Nat.xor a b):=
 lt_two_pow_of_testBit λr hr=>by rw[testBit_xor',testBit_eq_false_of_lt_pow ha hr,testBit_eq_false_of_lt_pow hb hr];rfl
private lemma exists_testBit_of_ne_zero {m:Nat} (h:m≠0):∃k,m.testBit k=true:=by
 by_contra ha;exact h (Nat.eq_of_testBit_eq λk=>by rw[Nat.zero_testBit];exact Bool.eq_false_iff.mpr λht=>ha ⟨k,ht⟩)
private lemma lt_of_testBit {k m r:Nat} (hm:m<2^k) (h:m.testBit r=true):r<k:=
 by_contra λg=>Bool.noConfusion ((testBit_eq_false_of_lt_pow hm (Nat.le_of_not_lt g)).symm.trans h)
theorem zN_lt{nv op x y:Nat}(hx:ValidWord nv x)(hy:ValidWord nv y):
  ValidWord nv (zN op x y):=
 lt_two_pow_of_testBit λr hr=>by
  rw[zN_spec,testBit_eq_false_of_lt_pow hx hr,testBit_eq_false_of_lt_pow hy hr];unfold binBool;split_ifs<;>rfl
theorem zN_flip{d:Nat}(hd:d<4)(x y:Nat):zN d x y=zN (flipOp d) y x:=
 Nat.eq_of_testBit_eq λr=>by
  rw[zN_spec,zN_spec];rcases lt4_cases hd with rfl|rfl|rfl|rfl<;>cases x.testBit r<;>cases y.testBit r<;>decide
theorem zN_and_mask(op x y d:Nat):
  zN op (Nat.land x d) (Nat.land y d)=Nat.land (zN op x y) d:=
 Nat.eq_of_testBit_eq λr=>by
  rw[zN_spec,testBit_land',testBit_land',testBit_land',zN_spec]
  unfold binBool;cases d.testBit r<;>cases x.testBit r<;>cases y.testBit r<;>split_ifs<;>rfl
theorem zN_mod_op(op x y:Nat):
  ∃e,e<4/\zN op x y=zN e x y:=by
 by_cases h0:op=0;· exact⟨0,by omega,h0▸rfl⟩
 by_cases h1:op=1;· exact⟨1,by omega,h1▸rfl⟩
 by_cases h2:op=2;· exact⟨2,by omega,h2▸rfl⟩
 exact⟨3,by omega,Nat.eq_of_testBit_eq λr=>by simp[zN_spec,binBool,h0,h1,h2]⟩
theorem maskC_eq(nv:Nat):maskC nv=2^(2^nv)-1:=by
 have hm n k (hk:2^n=k) (e:maskC n=Nat.sub (Nat.shiftLeft 1 k) 1):maskC n=2^(2^n)-1:=by rw[hk,e];exact congrArg (· - 1) (shiftLeft_one_eq k)
 by_cases h12:nv=12;· exact h12▸hm 12 4096 rfl rfl
 by_cases h11:nv=11;· exact h11▸hm 11 2048 rfl rfl
 by_cases h10:nv=10;· exact h10▸hm 10 1024 rfl rfl
 by_cases h9:nv=9;· exact h9▸hm 9 512 rfl rfl
 by_cases h8:nv=8;· exact h8▸hm 8 256 rfl rfl
 simp[maskC,beq_false_of_ne h12,beq_false_of_ne h11,beq_false_of_ne h10,beq_false_of_ne h9,beq_false_of_ne h8,Bool.cond_false]
 change Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 nv)) 1=Nat.sub (2^(2^nv)) 1;rw[shiftLeft_one_eq,shiftLeft_one_eq]
theorem mask12_eq:mask12=2^4096-1:=
 congrArg (λx=>x-1) (shiftLeft_one_eq 4096)
theorem testBit_maskC(nv r:Nat):(maskC nv).testBit r=decide (r<2^nv):=by
 rw[maskC_eq,Nat.testBit_two_pow_sub_one]
theorem maskC_lt(nv:Nat):ValidWord nv (maskC nv):=by
 unfold ValidWord;rw[maskC_eq];exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
theorem land_maskC_lt(nv x:Nat):ValidWord nv (Nat.land x (maskC nv)):=
 valid_land_r (maskC_lt nv)
def allRange(n:Nat)(p:Nat->Bool):Bool:=
 match n with
 | 0=>true
 | k+1=>p k&&allRange k p
theorem allRange_sound{n:Nat}{p:Nat->Bool}(h:allRange n p=true):
  ∀i < n,p i=true:=by
 induction n with
 | zero=>intro i hi;omega
 | succ k ih=>
  simp[allRange,Bool.and_eq_true]at h
  intro i hi;by_cases he:i=k;· exact he▸h.1
  ·exact ih h.2 i (by omega)
set_option maxRecDepth 16000 in
theorem loC12_bits_all(u:Fin 12):
  allRange 4096 (λr=>(loC12 u.1).testBit r == !(r.testBit u.1))=true:=by
 fin_cases u<;>decide +kernel
theorem loC12_bits(u:Fin 12)(r:Fin 4096):
  (loC12 u.1).testBit r.1 = !(r.1.testBit u.1):=
 beq_iff_eq.mp (allRange_sound (loC12_bits_all u) r.1 r.2)
theorem hiC12_eq_xor(u:Fin 12):hiC12 u.1=Nat.xor mask12 (loC12 u.1):=by
 fin_cases u<;>rfl
theorem hiC12_bits(u:Fin 12)(r:Fin 4096):
  (hiC12 u.1).testBit r.1=r.1.testBit u.1:=by
 rw[hiC12_eq_xor u,testBit_xor',mask12_eq,Nat.testBit_two_pow_sub_one,decide_eq_true r.2,loC12_bits u r]
 cases r.1.testBit u.1<;>rfl
theorem loC_lt(nv u:Nat):ValidWord nv (loC nv u):=by
 unfold loC
 by_cases h12:nv=12
 ·subst h12;simp[Nat.beq_refl,Bool.cond_true]
  match u with
  | 0| 1| 2| 3| 4| 5| 6| 7| 8| 9| 10| 11=>
   exact Nat.lt_of_le_of_lt (Nat.div_le_self mask12 _) (maskC_lt 12)
  | _+12=>exact Nat.two_pow_pos _
 ·rw[beq_false_of_ne h12,Bool.cond_false];exact land_maskC_lt nv _
theorem hiC_lt(nv u:Nat):ValidWord nv (hiC nv u):=by
 unfold hiC
 by_cases h12:nv=12
 ·subst h12;simp[Nat.beq_refl,Bool.cond_true]
  by_cases hu:u<12
  ·rw[hiC12_eq_xor ⟨u,hu⟩];exact valid_xor (maskC_lt 12) (by simpa[loC]using loC_lt 12 u)
  ·match u,hu with| _+12,_=>exact Nat.two_pow_pos _
 ·rw[beq_false_of_ne h12,Bool.cond_false];exact land_maskC_lt nv _
private lemma lhC_bits {nv u r:Nat} {f:Nat->Nat} {b:Bool} (hnv:nv<=12) (hu:u<nv)
  (hlt:ValidWord nv (cond (Nat.beq nv 12) (f u) (Nat.land (f u) (maskC nv))))
  (hb:∀(_:r<4096)(_:u<12),(f u).testBit r=b) :
  (cond (Nat.beq nv 12) (f u) (Nat.land (f u) (maskC nv))).testBit r=(decide (r<2^nv)&&b):=by
 by_cases hr:r<2^nv
 ·have hr12:r<4096:=Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) hnv)
  by_cases e:nv=12
  ·subst e;simp[hr12,hb hr12 (by omega)]
  ·simp[beq_false_of_ne e,testBit_maskC,hr,hb hr12 (by omega)]
 ·rw[testBit_eq_false_of_lt_pow hlt (Nat.le_of_not_lt hr),decide_eq_false hr];rfl
theorem loC_bits{nv u:Nat}(hnv:nv<=12)(hu:u<nv)(r:Nat):
  (loC nv u).testBit r=(decide (r<2^nv) && !(r.testBit u)):=
 lhC_bits hnv hu (loC_lt nv u) λhr hu'=>loC12_bits ⟨u,hu'⟩ ⟨r,hr⟩
theorem hiC_bits{nv u:Nat}(hnv:nv<=12)(hu:u<nv)(r:Nat):
  (hiC nv u).testBit r=(decide (r<2^nv)&&r.testBit u):=
 lhC_bits hnv hu (hiC_lt nv u) λhr hu'=>hiC12_bits ⟨u,hu'⟩ ⟨r,hr⟩
theorem hiC_bits_row{nv u:Nat}(hnv:nv<=12)(hu:u<nv)(r:RowNv nv):
  (hiC nv u).testBit r.1=r.1.testBit u:=by
 rw[hiC_bits hnv hu r.1,decide_eq_true r.2,Bool.true_and]
theorem loC_bits_row{nv u:Nat}(hnv:nv<=12)(hu:u<nv)(r:RowNv nv):
  (loC nv u).testBit r.1 = !(r.1.testBit u):=by
 rw[loC_bits hnv hu r.1,decide_eq_true r.2,Bool.true_and]
noncomputable def anyEq(m:Nat)(l:List Nat):Bool:=
 List.rec false (λv _ ih=>or (Nat.beq m v) ih) l
theorem anyEq_iff(m:Nat)(l:List Nat):anyEq m l=true↔m∈l:=by
 induction l with
 | nil=>simp[anyEq]
 | cons v vs ih=>
  change (Nat.beq m v||anyEq m vs)=true↔m∈v::vs
  simp[Bool.or_eq_true,ih]
def nconst(d m:Nat):Bool:=or (Nat.beq m 0) (Nat.beq m d)
theorem nconst_iff(d m:Nat):nconst d m=true↔m=0\/m=d:=by
 simp[nconst,Bool.or_eq_true]
noncomputable def navail(d:Nat)(pm:List Nat)(m:Nat):Bool:=
 or (or (nconst d m) (anyEq m pm)) (anyEq (Nat.xor d m) pm)
theorem navail_iff(d:Nat)(pm:List Nat)(m:Nat):
  navail d pm m=true↔m=0\/m=d\/m∈pm\/Nat.xor d m∈pm:=by
 simp[navail,Bool.or_eq_true,nconst_iff,anyEq_iff,or_assoc]
def listGetN:List Nat->Nat->Nat
 | [],_=>0
 | x::_,0=>x
 | _::xs,i+1=>listGetN xs i
theorem listGetN_eq_getD(l:List Nat)(i:Nat):listGetN l i=l.getD i 0:=by
 induction l generalizing i with
 | nil=>rfl
 | cons x xs ih=>
  cases i with
  | zero=>rfl
  | succ j=>simp[listGetN,ih]
private lemma listGetN_getElem {l:List Nat} {i:Nat} (hi:i<l.length):listGetN l i=l[i]:=by
 rw[listGetN_eq_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];rfl
theorem listGetN_mem{l:List Nat}{i:Nat}(hi:i<l.length):listGetN l i∈l:=by
 rw[listGetN_getElem hi];exact List.getElem_mem hi
theorem listGetN_append_left{a b:List Nat}{i:Nat}(hi:i<a.length):
  listGetN (a++b) i=listGetN a i:=by
 rw[listGetN_eq_getD,listGetN_eq_getD,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
  List.getElem?_append_left hi]
private lemma listGetN_append_right {a b:List Nat} {i:Nat} (hi:a.length<=i) :
  listGetN (a++b) i=listGetN b (i-a.length):=by
 rw[listGetN_eq_getD,listGetN_eq_getD,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
  List.getElem?_append_right hi]
def flipURaw(nv u w:Nat):Nat:=
 let sh:=Nat.shiftLeft 1 u
 Nat.lor (Nat.shiftLeft (Nat.land w (loC nv u)) sh) (Nat.shiftRight (Nat.land w (hiC nv u)) sh)
theorem xor_two_pow_lt{nv u r:Nat}(hu:u<nv)(hr:r<2^nv):
  r^^^(1<<<u)<2^nv:=by
 rw[Nat.shiftLeft_eq,Nat.one_mul]
 exact lt_two_pow_of_testBit λk hk=>by
  rw[Nat.testBit_xor,testBit_eq_false_of_lt_pow hr hk,Nat.testBit_two_pow,decide_eq_false (by omega)];rfl
set_option maxRecDepth 16000 in
private lemma flip_arith_12 (u:Fin 12) :
  allRange 4096 (λr=>
   let p:=2^u.1
   if r.testBit u.1 then
    decide (p<=r)&&(r-p==r^^^p) && !((r-p).testBit u.1) && !((p+r).testBit u.1)
   else
    (r+p==r^^^p)&&(r+p).testBit u.1&&(decide (r<p)||(r-p).testBit u.1))=true:=by
 fin_cases u<;>decide +kernel
theorem drop_cons_iff{α:Type}{l rest:List α}{i:Nat}{x:α}(h:l.drop i=x::rest):
  ∃hi:i<l.length,x=l[i]'hi/\rest=l.drop (i+1):=by
 have hi:i<l.length:=by have:=congrArg List.length h;simp at this;omega
 rw[List.drop_eq_getElem_cons hi]at h;cases h;exact⟨hi,rfl,rfl⟩
theorem cond_t{a b:Bool}(h:cond a b false=true):a=true/\b=true:=by cases a<;>simp_all
theorem cond_o{a b:Bool}(h:cond a true b=true):a=true\/b=true:=by cases a<;>simp_all
theorem cond_to{a b c:Bool}(h:cond a b (cond c b false)=true):(a=true\/c=true)/\b=true:=by cases a<;>cases c<;>simp_all
theorem flipURaw_spec{nv u w:Nat}(hnv:nv<=12)(hu:u<nv):
  ValidWord nv (flipURaw nv u w) /\
  ∀r:RowNv nv,(flipURaw nv u w).testBit r.1=w.testBit (r.1^^^(1<<<u)):=by
 have ha x (hx:x<2^nv):=allRange_sound (flip_arith_12 ⟨u,by omega⟩) x (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hnv))
 have hbit r:(flipURaw nv u w).testBit r=(decide (r<2^nv)&&w.testBit (r^^^2^u)):=by
  simp only[flipURaw,shiftLeft_one_eq,testBit_lor',testBit_shiftLeft',testBit_shiftRight',testBit_land',loC_bits hnv hu,hiC_bits hnv hu]
  by_cases hr:r<2^nv
  ·have h:=ha r hr;dsimp only at h
   cases hru:r.testBit u<;>simp only[hru,ite_true,ite_false,Bool.false_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq]at h
   ·have hlt:2^u+r<2^nv:=by rw[Nat.add_comm,h.1.1];simpa[Nat.shiftLeft_eq]using xor_two_pow_lt hu hr
    rw[show(decide (2^u<=r)&&(w.testBit (r-2^u)&&(decide (r-2^u<2^nv) && !(r-2^u).testBit u)))=false from
     h.2.elim (λe=>by simp[Nat.not_le.mpr e]) (λe=>by simp[e]),
     Bool.false_or,decide_eq_true hlt,Nat.add_comm (2^u) r,h.1.2,h.1.1,decide_eq_true hr];simp
   ·rw[h.2,decide_eq_true h.1.1.1,decide_eq_true (Nat.lt_of_le_of_lt (Nat.sub_le r _) hr),h.1.2,h.1.1.2,decide_eq_true hr];simp
  ·have hnot:=Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_not_lt hr) (Nat.le_add_left r (2^u)))
   by_cases hge:2^u<=r<;>by_cases hs:r-2^u<2^nv<;>simp[hr,hnot,hge,hs]
   intro _;cases hsf:(r-2^u).testBit u;swap;rfl
   have h:=ha (r-2^u) hs;simp[hsf]at h
   have:(r-2^u)+2^u<2^nv:=by rw[h.1.1];simpa[Nat.shiftLeft_eq]using xor_two_pow_lt hu hs
   omega
 exact⟨lt_two_pow_of_testBit λr hr=>by simp[hbit r,show ¬(r<2^nv) by omega],λr=>by simp[hbit r.1,r.2,Nat.shiftLeft_eq]⟩
def subcubeGo(nv zMask oMask:Nat):Nat->Nat->Nat
 | 0,acc=>acc
 | u+1,acc=>
  if zMask.testBit u then subcubeGo nv zMask oMask u (Nat.land acc (loC nv u))
  else if oMask.testBit u then subcubeGo nv zMask oMask u (Nat.land acc (hiC nv u))
  else subcubeGo nv zMask oMask u acc
def subcubeNv(nv zMask oMask:Nat):Nat:=subcubeGo nv zMask oMask nv (maskC nv)
private lemma testBit_eq_land_shift (m u:Nat) :
  not (Nat.beq (Nat.land m (Nat.shiftLeft 1 u)) 0)=m.testBit u:=by
 rw[shiftLeft_one_eq];cases hm:m.testBit u
 ·have h0:Nat.land m (2^u)=0:=Nat.eq_of_testBit_eq λk=>by rw[testBit_land',Nat.testBit_two_pow,Nat.zero_testBit];by_cases hk:u=k<;>simp_all
  rw[h0];rfl
 ·rw[beq_false_of_ne λh0=>by have:=congrArg (·.testBit u) h0;simp[hm]at this];rfl
theorem subcubeNv_lt(nv zMask oMask:Nat):ValidWord nv (subcubeNv nv zMask oMask):=by
 have hgo:∀v acc,ValidWord nv acc->ValidWord nv (subcubeGo nv zMask oMask v acc):=by
  intro v;induction v with| zero=>exact λ_ ha=>ha| succ u ih=>intro acc ha;simp[subcubeGo];split_ifs<;>exact ih _ (by first| exact valid_land_l ha| exact ha)
 exact hgo nv (maskC nv) (maskC_lt nv)
theorem testBit_subcubeNv{nv zMask oMask:Nat}(hnv:nv<=12)(r:RowNv nv):
  (subcubeNv nv zMask oMask).testBit r.1=true ↔
   ∀u < nv,(zMask.testBit u=true->r.1.testBit u=false) /\
     (zMask.testBit u=false->oMask.testBit u=true->r.1.testBit u=true):=by
 have hgo:∀v acc,v<=nv->((subcubeGo nv zMask oMask v acc).testBit r.1=true ↔
   acc.testBit r.1=true/\∀u < v,(zMask.testBit u=true->r.1.testBit u=false)/\(zMask.testBit u=false->oMask.testBit u=true->r.1.testBit u=true)):=by
  intro v;induction v with
  | zero=>intro acc _;simp[subcubeGo]
  | succ u ih=>
   intro acc huv;simp only[subcubeGo];split_ifs with hz ho
   ·rw[ih _ (by omega),testBit_land',Bool.and_eq_true,loC_bits_row hnv (by omega) r];grind
   ·rw[ih _ (by omega),testBit_land',Bool.and_eq_true,hiC_bits_row hnv (by omega) r];grind
   ·rw[ih _ (by omega)];grind
 rw[subcubeNv,hgo nv (maskC nv) (Nat.le_refl nv),testBit_maskC,decide_eq_true r.2];simp
noncomputable def decodeBankFwd{β:Type}:List (Nat×Nat×Nat)->List Nat->(List Nat->β)->β
 | [],bank,k=>k bank
 | (op,a,b)::rest,bank,k=>
  forceN (zN op (listGetN bank a) (listGetN bank b)) λz=>
   decodeBankFwd rest (bank++[z]) k
def decodeBank:List (Nat×Nat×Nat)->List Nat->List Nat
 | [],bank=>bank
 | (op,a,b)::rest,bank=>
  decodeBank rest (bank++[zN op (listGetN bank a) (listGetN bank b)])
theorem decodeBankFwd_spec{β:Type}(gates:List (Nat×Nat×Nat))(bank:List Nat)(k:List Nat->β):
  decodeBankFwd gates bank k=k (decodeBank gates bank):=by
 induction gates generalizing bank with| nil=>rfl| cons g rest ih=>rcases g with ⟨op,a,b⟩;simpa[decodeBankFwd,decodeBank]using ih _
theorem decodeBank_prefix(gates:List (Nat×Nat×Nat))(init:List Nat):
  ∃ext,decodeBank gates init=init++ext/\ext.length=gates.length:=by
 induction gates generalizing init with
 | nil=>exact⟨[],by simp[decodeBank]⟩
 | cons g rest ih=>
  rcases g with ⟨op,a,b⟩;obtain⟨ext,heq,hlen⟩:=ih (init++[zN op (listGetN init a) (listGetN init b)])
  exact⟨_::ext,by rw[decodeBank,heq,List.append_assoc];rfl,by simp[hlen]⟩
theorem decodeBank_valid {nv:Nat} (gates:List (Nat×Nat×Nat)) (init:List Nat)
  (hi:∀w∈init,ValidWord nv w) :
  ∀w∈decodeBank gates init,ValidWord nv w:=by
 induction gates generalizing init with
 | nil=>exact hi
 | cons g rest ih=>
  rcases g with ⟨op,a,b⟩;refine ih _ λw hw=>(List.mem_append.mp hw).elim (hi w) λh2=> ?_
  rw[List.mem_singleton.mp h2]
  have hv i:ValidWord nv (listGetN init i):=by
   by_cases h:i < init.length;exact hi _ (listGetN_mem h)
   rw[listGetN_eq_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt h)];exact Nat.two_pow_pos _
  exact zN_lt (hv a) (hv b)
theorem decodeBank_gate_eq(gates:List (Nat×Nat×Nat))(init:List Nat):
  ∀(idx:Nat)(g:Nat×Nat×Nat),
   gates[idx]?=some g ->
   listGetN (decodeBank gates init) (init.length+idx) =
    zN g.1 (listGetN (decodeBank gates init) g.2.1) (listGetN (decodeBank gates init) g.2.2) \/
   init.length+idx<=g.2.1\/init.length+idx<=g.2.2:=by
 induction gates generalizing init with
 | nil=>intro _ _ h;simp at h
 | cons hd tl ih=>
  rcases hd with ⟨op,a,b⟩;intro idx g hg;let z:=zN op (listGetN init a) (listGetN init b)
  cases idx with
  | zero=>
   simp at hg;subst hg;obtain⟨ext,heq,_⟩:=decodeBank_prefix tl (init++[z]);simp[decodeBank,Nat.add_zero]
   by_cases ha:a < init.length;swap;exact Or.inr (Or.inl (by omega))
   by_cases hb:b < init.length;swap;exact Or.inr (Or.inr (by omega))
   left;rw[heq,List.append_assoc,listGetN_append_left ha,listGetN_append_left hb,listGetN_append_right (Nat.le_refl _),Nat.sub_self];rfl
  | succ j=>simpa[decodeBank,show init.length+(j+1)=(init++[z]).length+j by simp;omega]using ih (init++[z]) j g (by simpa using hg)
def selectLive{α:Type}(mask:Nat):List α->List α
 | []=>[]
 | w::ws=>cond (Nat.beq (Nat.land mask 1) 1) (w::selectLive (Nat.shiftRight mask 1) ws) (selectLive (Nat.shiftRight mask 1) ws)
noncomputable def splitLiveCPS {β:Type} (nv liveM:Nat) (bank:List Nat)
  (k:List (Nat×Nat)->List (Nat×Nat)->List Nat->β):β:=
 let rec go (bankIdx liveIdx:Nat) (l:List Nat)
   (c:List (Nat×Nat)->List (Nat×Nat)->List Nat->β):β:=
  match l with
  | []=>c [] [] []
  | w::rest=>
   forceN (Nat.add bankIdx 1) λb1=>
   cond (Nat.beq (Nat.land (Nat.shiftRight liveM bankIdx) 1) 1)
    (forceN (Nat.add liveIdx 1) λl1=>
     go b1 l1 rest λinps gts ws=>
      cond (Nat.ble b1 nv)
       (c ((liveIdx,bankIdx)::inps) gts (w::ws))
       (c inps ((liveIdx,w)::gts) (w::ws)))
    (go b1 liveIdx rest c)
 go 0 0 bank k
def splitLiveGo(nv liveM:Nat):Nat->Nat->List Nat ->
  (List (Nat×Nat)×List (Nat×Nat)×List Nat)
 | _,_,[]=>([],[],[])
 | bankIdx,liveIdx,w::rest=>
  if liveM.testBit bankIdx then
   let r:=splitLiveGo nv liveM (bankIdx+1) (liveIdx+1) rest
   if bankIdx+1<=nv then((liveIdx,bankIdx)::r.1,r.2.1,w::r.2.2)
   else(r.1,(liveIdx,w)::r.2.1,w::r.2.2)
  else splitLiveGo nv liveM (bankIdx+1) liveIdx rest
private lemma bit_land1_eq (m i:Nat) :
  Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1=m.testBit i:=by
 have h1:Nat.land (Nat.shiftRight m i) 1=(m / 2^i) % 2:=by change (m>>>i)&&&1=_;rw[Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod]
 rw[h1,Nat.testBit_eq_decide_div_mod_eq];rcases(show m / 2^i % 2=0\/m / 2^i % 2=1 by omega)with h|h<;>rw[h]<;>decide
theorem splitLiveCPS_spec {β:Type} (nv liveM:Nat) (bank:List Nat)
  (k:List (Nat×Nat)->List (Nat×Nat)->List Nat->β) :
  let r:=splitLiveGo nv liveM 0 0 bank
  splitLiveCPS nv liveM bank k=k r.1 r.2.1 r.2.2:=by
 have hgo:∀bi li l (c:List (Nat×Nat)->List (Nat×Nat)->List Nat->β),
   splitLiveCPS.go nv liveM bi li l c=let r:=splitLiveGo nv liveM bi li l;c r.1 r.2.1 r.2.2:=by
  intro bi li l;induction l generalizing bi li with
  | nil=>intro _;rfl
  | cons w rest ih=>
   intro c;simp only[splitLiveCPS.go,splitLiveGo,forceN_eq,bit_land1_eq]
   cases liveM.testBit bi;· simpa using ih (bi+1) li c
   ·simp only[Bool.cond_true,ite_true];rw[ih (bi+1) (li+1)]
    by_cases hle:bi+1<=nv<;>simp[hle,Nat.ble_eq,ble_false_of_gt]
 exact hgo 0 0 bank k
theorem splitLive_ws_eq_selectLive(nv liveM:Nat)(bank:List Nat):
  (splitLiveGo nv liveM 0 0 bank).2.2=selectLive liveM bank:=by
 have hgo:∀bi li l,(splitLiveGo nv liveM bi li l).2.2=selectLive (Nat.shiftRight liveM bi) l:=by
  intro bi li l;induction l generalizing bi li with
  | nil=>rfl
  | cons w rest ih=>
   have hsh:Nat.shiftRight (Nat.shiftRight liveM bi) 1=Nat.shiftRight liveM (bi+1):=
    Nat.eq_of_testBit_eq λr=>by simp[show bi+(1+r)=bi+1+r by omega]
   simp only[splitLiveGo,selectLive,bit_land1_eq,hsh]
   cases liveM.testBit bi;· simpa using ih (bi+1) li
   ·simp only[ite_true,Bool.cond_true];split_ifs<;>simp[ih (bi+1) (li+1)]
 simpa using hgo 0 0 bank
abbrev Wire(R:Type):=R->Bool
def inv{R:Type}(a:Wire R):Wire R:=λr=> !(a r)
def combine{R:Type}(isOr:Bool)(a b:Wire R):Wire R:=
 λr=>if isOr then a r||b r else a r&&b r
def comb{R:Type}(d:Nat)(a b:Wire R):Wire R:=
 λr=>binBool d (a r) (b r)
def Constant{R:Type}(a:Wire R):Prop:=∃b:Bool,a=λ_=>b
noncomputable def cost{R:Type}(a:Wire R):Nat:=by classical exact if Constant a then 1 else 0
noncomputable def mass{R:Type}(xs:List (Wire R)):Nat:=(xs.map cost).sum
def Available{R:Type}(pool:List (Wire R))(v:Wire R):Prop:=
 v∈pool\/Constant v\/inv v∈pool
def supply{R:Type}(pool xs:List (Wire R)):Prop:=∀a∈xs,Available pool a
def Reach{R:Type}(roots:List (Wire R)):Nat->List (Wire R)->Prop
 | 0,bank=>bank=roots
 | p+1,bank=>∃(prev:List (Wire R))(a b:Wire R)(op:Bool),Reach roots p prev /\
  Available prev a/\Available prev b/\bank=combine op a b::prev
theorem Reach.start{R:Type}{roots:List (Wire R)}:Reach roots 0 roots:=rfl
theorem Reach.two {R:Type} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach roots p bank)
  (ha:Available bank a) (hb:Available bank b):Reach roots (p+1) (combine op a b::bank):=
 ⟨bank,a,b,op,h,ha,hb,rfl⟩
def kept{α:Type}(save:Bool)(x:α)(xs:List α):List α:=if save then x::xs else xs
def Run{R:Type}(goal:Wire R):Nat->List (Wire R)->Prop
 | 0,ws=>ws.Perm [goal]
 | s+1,ws=>∃(a b:Wire R)(rest:List (Wire R))(d:Nat)(ka kb:Bool),
  d<4/\ws.Perm (a::b::rest)/\Run goal s (comb d a b::kept ka a (kept kb b rest))
theorem Run.stop{R:Type}{goal:Wire R}:Run goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R:Type} {goal:Wire R} {s:Nat} {xs zs:List (Wire R)} (p:xs.Perm zs)
  (h:Run goal s xs):Run goal s zs:=by
 cases s with
 | zero=>exact p.symm.trans h
 | succ s=>obtain⟨a,b,rest,d,ka,kb,hd,q,tail⟩:=h;exact⟨a,b,rest,d,ka,kb,hd,p.symm.trans q,tail⟩
theorem Run.two {R:Type} {goal:Wire R} {s:Nat} {a b:Wire R} {rest:List (Wire R)}
  (d:Nat) (hd:d<4) (ka kb:Bool) (tail:Run goal s (comb d a b::kept ka a (kept kb b rest))) :
  Run goal (s+1) (a::b::rest):=
 ⟨a,b,rest,d,ka,kb,hd,List.Perm.refl _,tail⟩
theorem Run.ind {R:Type} {goal:Wire R} {motive:∀s ws,Run goal s ws->Prop}
  (stop:motive 0 [goal] Run.stop)
  (perm:∀{s xs zs}(p:xs.Perm zs)(h:Run goal s xs),motive s xs h->motive s zs (Run.perm p h))
  (two:∀{s a b rest} (d) (hd:d<4) (ka kb) (tail:Run goal s (comb d a b::kept ka a (kept kb b rest))),
   motive s _ tail->motive (s+1) (a::b::rest) (Run.two d hd ka kb tail))
  {s ws} (h:Run goal s ws):motive s ws h:=by
 induction s generalizing ws with
 | zero=>exact perm h.symm Run.stop stop
 | succ s ih=>obtain⟨a,b,rest,d,ka,kb,hd,p,tail⟩:=h;exact perm p.symm _ (two d hd ka kb tail (ih tail))
theorem mass_cons{R:Type}(a:Wire R)(xs:List (Wire R)):mass (a::xs)=cost a+mass xs:=by simp[mass]
theorem mass_kept{R:Type}(a:Wire R)(xs:List (Wire R))(k:Bool):mass xs<=mass (kept k a xs):=by
 cases k<;>simp[kept,mass_cons]
theorem inv_constant{R:Type}{a:Wire R}(h:Constant a):Constant (inv a):=by
 obtain⟨v,rfl⟩:=h;exact⟨!v,rfl⟩
theorem inv_inv'{R:Type}(a:Wire R):inv (inv a)=a:=by funext r;simp[inv]
theorem avail_inv{R:Type}{bank:List (Wire R)}{a:Wire R}(h:Available bank a):Available bank (inv a):=by
 rcases h with hm|hc|hi
 ·exact Or.inr (Or.inr (by simpa[inv_inv']using hm))
 ·exact Or.inr (Or.inl (inv_constant hc))
 ·exact Or.inl hi
theorem both_constant{R:Type}{a b:Wire R}(op:Bool)(h:Constant a)(g:Constant b):
  Constant (combine op a b):=by
 obtain⟨v,rfl⟩:=h;obtain⟨w,rfl⟩:=g;exact⟨if op then v||w else v&&w,rfl⟩
theorem from_constant {R:Type} (op:Bool) {a b:Wire R} {bank:List (Wire R)}
  (ha:Available bank a) (hb:Available bank b) (hc:Constant a\/Constant b) :
  Available bank (combine op a b):=by
 have one u v (hv:Available bank v) (hu:Constant u):Available bank (combine op u v):=by
  obtain⟨c,rfl⟩:=hu;cases op<;>cases c
  ·exact Or.inr (Or.inl ⟨false,rfl⟩)
  ·rwa[show combine false (λ_=>true) v=v from funext λ_=>Bool.true_and _]
  ·rwa[show combine true (λ_=>false) v=v from funext λ_=>Bool.false_or _]
  ·exact Or.inr (Or.inl ⟨true,rfl⟩)
 exact hc.elim (one a b hb) λh=>by
  rw[show combine op a b=combine op b a from funext λ_=>by cases op<;>simp[combine,Bool.and_comm,Bool.or_comm]]
  exact one b a ha h
theorem available_cons{R:Type}{bank:List (Wire R)}{v:Wire R}(w:Wire R)(h:Available bank v):
  Available (w::bank) v:=
 h.imp (List.mem_cons_of_mem _) (Or.imp id (List.mem_cons_of_mem _))
theorem extend_two {R:Type} (roots:List (Wire R)) {p bank a b} (op:Bool) (hp:Reach roots p bank)
  (ha:Available bank a) (hb:Available bank b) :
  ∃q next,q+cost a+cost b<=p+1+cost (combine op a b)/\Reach roots q next /\
   Available next (combine op a b)/\∀v,Available bank v->Available next v:=by
 by_cases hc:Constant a\/Constant b
 ·exact⟨p,bank,by by_cases ha':Constant a<;>by_cases hb':Constant b<;>by_cases m:Constant (combine op a b)<;>simp[cost,ha',hb',m];exact absurd (both_constant op ha' hb') m;exact absurd hc (by tauto),hp,from_constant op ha hb hc,λ_ h=>h⟩
 ·exact⟨p+1,combine op a b::bank,by simp[cost,show ¬Constant a from λh=>hc (Or.inl h),show ¬Constant b from λh=>hc (Or.inr h)],Reach.two op hp ha hb,Or.inl (by simp),λ_ h=>available_cons _ h⟩
theorem comb_prime {R:Type} {bank:List (Wire R)} {d:Nat} {a b:Wire R}
  (hd:d<4) (ha:Available bank a) (hb:Available bank b) :
  ∃op x y,Available bank x/\Available bank y/\comb d a b=combine op x y /\
   cost x=cost a/\cost y=cost b:=by
 have ci (w:Wire R):cost (inv w)=cost w:=by
  by_cases h:Constant w;· simp[cost,h,inv_constant h]
  ·simp[cost,h,show ¬Constant (inv w) from λg=>h (by simpa[inv_inv']using inv_constant g)]
 rcases lt4_cases hd with rfl|rfl|rfl|rfl
 ·exact⟨false,a,b,ha,hb,rfl,rfl,rfl⟩
 ·exact⟨true,a,b,ha,hb,rfl,rfl,rfl⟩
 ·exact⟨false,a,inv b,ha,avail_inv hb,rfl,rfl,ci b⟩
 ·exact⟨false,inv a,b,avail_inv ha,hb,rfl,ci a,rfl⟩
theorem extend_comb {R:Type} (roots:List (Wire R)) {p bank a b} (d:Nat) (hd:d<4)
  (hp:Reach roots p bank) (ha:Available bank a) (hb:Available bank b) :
  ∃q next,q+cost a+cost b<=p+1+cost (comb d a b)/\Reach roots q next /\
   Available next (comb d a b)/\∀v,Available bank v->Available next v:=by
 obtain⟨op,x,y,hx,hy,eq,cx,cy⟩:=comb_prime hd ha hb;rw[eq,<-cx,<-cy];exact extend_two roots op hp hx hy
theorem from_constant_comb {R:Type} {d:Nat} (hd:d<4) {a b:Wire R} {bank:List (Wire R)}
  (ha:Available bank a) (hb:Available bank b) (hc:Constant a\/Constant b) :
  Available bank (comb d a b):=by
 obtain⟨op,x,y,hx,hy,eq,cx,cy⟩:=comb_prime hd ha hb;rw[eq]
 have f {w u:Wire R} (e:cost w=cost u) (hu:Constant u):Constant w:=by_contra λhn=>by simp[cost,hu,hn]at e
 exact from_constant op hx hy (hc.imp (f cx) (f cy))
theorem contraction {R:Type} {goal:Wire R} (nc:¬Constant goal) {s ws} (run:Run goal s ws)
  {roots p bank} (hp:Reach roots p bank) (hs:supply bank ws) :
  ∃q out,q+mass ws<=p+s/\Reach roots q out/\Available out goal:=by
 induction run using Run.ind generalizing p bank with
 | stop=>exact⟨p,bank,by simp[mass,cost,nc],hp,hs _ (by simp)⟩
 | @perm s xs zs eq _ ih=>
  obtain⟨q,out,hq,hr,hg⟩:=ih hp λa ha=>hs a (eq.subset ha)
  exact⟨q,out,by simpa[mass,(eq.map cost).sum_eq]using hq,hr,hg⟩
 | @two s a b rest d hd ka kb tail ih=>
  have ha:=hs a (by simp);have hb:=hs b (by simp)
  obtain⟨q,mid,hq,hreach,hz,lift⟩:=extend_comb roots d hd hp ha hb
  obtain⟨r,out,hr,hfin,hg⟩:=ih hreach λv hv=>(List.mem_cons.mp hv).elim (·▸hz) λhv=>by
   have:v=a\/v=b\/v∈rest:=by cases ka<;>cases kb<;>simp[kept]at hv<;>tauto
   rcases this with rfl|rfl|hm;exact lift _ ha;exact lift _ hb;exact lift _ (hs _ (by simp[hm]))
  have:=mass_kept b rest kb;have:=mass_kept a (kept kb b rest) ka;rw[mass_cons]at hr;rw[mass_cons,mass_cons]
  exact⟨r,out,by omega,hfin,hg⟩
def restrictRows{R S:Type}(rows:S->R)(a:Wire R):Wire S:=λr=>a (rows r)
theorem restrict_kept{R S:Type}(rows:S->R)(k:Bool)(a:Wire R)(ws:List (Wire R)):
 (kept k a ws).map (restrictRows rows)=kept k (restrictRows rows a) (ws.map (restrictRows rows)):=by cases k<;>rfl
theorem restrict_comb{R S:Type}(rows:S->R)(d:Nat)(a b:Wire R):
 restrictRows rows (comb d a b)=comb d (restrictRows rows a) (restrictRows rows b):=rfl
theorem restrict_run{R S:Type}(rows:S->R){goal s ws}(h:Run goal s ws):
  Run (restrictRows rows goal) s (ws.map (restrictRows rows)):=by
 induction h using Run.ind with
 | stop=>exact Run.stop
 | perm p _ ih=>exact Run.perm (p.map _) ih
 | two d hd ka kb _ ih=>rw[List.map_cons,restrict_comb,restrict_kept,restrict_kept]at ih;exact Run.two d hd ka kb ih
theorem projected_bound {R S:Type} (rows:S->R) {goal s ws} (h:Run goal s ws)
  (nc:¬Constant (restrictRows rows goal)) {roots p bank}
  (hp:Reach roots p bank) (hs:supply bank (ws.map (restrictRows rows)))
  {L:Nat} (lo:∀q out,Reach roots q out->Available out (restrictRows rows goal)->L<=q) :
  L+mass (ws.map (restrictRows rows))<=p+s:=by
 obtain⟨q,out,hq,hr,hg⟩:=contraction nc (restrict_run rows h) hp hs;have:=lo q out hr hg;omega
def observeNv(nv w:Nat):Wire (RowNv nv):=λr=>w.testBit r.1
def LiveNv(nv goal:Nat):Nat->Finset Nat->Prop
 | 0,S=>S={goal}/\properNv nv goal
 | k+1,S=>∃(U:Finset Nat)(a b:Nat)(d:Nat),d<4/\S=insert a (insert b U) /\
  properNv nv a/\properNv nv b/\a≠b /\
  zN d a b∉insert a (insert b U)/\LiveNv nv goal k (insert (zN d a b) U)
theorem LiveNv.stop{nv goal:Nat}(hp:properNv nv goal):LiveNv nv goal 0 {goal}:=⟨rfl,hp⟩
theorem LiveNv.binary {nv goal k:Nat} {U:Finset Nat} {a b d:Nat} (hd:d<4)
  (ha:properNv nv a) (hb:properNv nv b) (hab:a≠b)
  (hfresh:zN d a b∉insert a (insert b U)) (tail:LiveNv nv goal k (insert (zN d a b) U)) :
  LiveNv nv goal (k+1) (insert a (insert b U)):=
 ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveNv.ind {nv goal:Nat} {motive:∀(k:Nat)(S:Finset Nat),LiveNv nv goal k S->Prop}
  (stop:∀(hp:properNv nv goal),motive 0 {goal} (LiveNv.stop hp))
  (binary:∀{k:Nat}{U:Finset Nat}{a b d:Nat}(hd:d<4)
   (ha:properNv nv a) (hb:properNv nv b) (hab:a≠b)
   (hfresh:zN d a b∉insert a (insert b U)) (tail:LiveNv nv goal k (insert (zN d a b) U)),
   motive k (insert (zN d a b) U) tail ->
   motive (k+1) (insert a (insert b U)) (LiveNv.binary hd ha hb hab hfresh tail))
  {k:Nat} {S:Finset Nat} (h:LiveNv nv goal k S):motive k S h:=by
 induction k generalizing S with
 | zero=>obtain⟨rfl,hp⟩:=h;exact stop hp
 | succ k ih=>obtain⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h;exact binary hd ha hb hab hf tail (ih tail)
theorem liveNv_proper{nv goal k S}(h:LiveNv nv goal k S):∀a∈S,properNv nv a:=by
 induction h using LiveNv.ind with
 | stop hp=>simpa using hp
 | binary _ ha hb _ _ _ ih=>simp[Finset.forall_mem_insert];exact⟨ha,hb,λa hm=>ih a (Finset.mem_insert_of_mem hm)⟩
theorem liveNv_size{nv goal k S}(h:LiveNv nv goal k S):S.card<=k+1:=by
 induction h using LiveNv.ind with
 | stop _=>simp
 | @binary k U a b d _ _ _ _ hf _ ih=>
  rw[Finset.card_insert_of_notMem λhm=>hf (by simp[hm])]at ih
  have:=Finset.card_insert_le a (insert b U);have:=Finset.card_insert_le b U;omega
theorem liveNv_row_difference {nv goal k S} (h:LiveNv nv goal k S) {r s:RowNv nv}
  (diff:goal.testBit r.1≠goal.testBit s.1) :
  ∃a∈S,a.testBit r.1≠a.testBit s.1:=by
 induction h using LiveNv.ind with
 | stop _=>exact⟨goal,by simp,diff⟩
 | @binary k U a b d _ _ _ _ _ _ ih=>
  obtain⟨v,hv,hd⟩:=ih
  rcases Finset.mem_insert.mp hv with rfl|hu
  ·by_cases aeq:a.testBit r.1=a.testBit s.1
   ·exact⟨b,by simp,λbeq=>hd (by rw[zN_spec,zN_spec,aeq,beq])⟩
   ·exact⟨a,by simp,aeq⟩
  ·exact⟨v,by simp[hu],hd⟩
theorem list_runNv{nv goal k S}(h:LiveNv nv goal k S)(v:List Nat)(hv:v.Nodup)(he:v.toFinset=S):
  Run (observeNv nv goal) k (v.map (observeNv nv)):=by
 classical
 induction h using LiveNv.ind generalizing v with
 | stop _=>exact Run.perm ((List.perm_of_nodup_nodup_toFinset_eq hv (List.nodup_singleton _) (by simpa using he)).symm.map _) Run.stop
 | @binary k U a b d hd _ _ hab hfresh tail ih=>
  let rest:=(v.erase a).erase b;have hr:rest.Nodup:=(hv.erase a).erase b
  have hru x:x∈rest↔x∈U/\x≠a/\x≠b:=by
   have:=congrArg (x∈·) he;simp[rest,(hv.erase a).mem_erase_iff,hv.mem_erase_iff]at this ⊢;tauto
  let ka:=decide (a∈U);let kb:=decide (b∈U);let tailL:=kept ka a (kept kb b rest)
  have hmt x:x∈tailL↔x∈U:=by
   have:ka=true↔a∈U:=decide_eq_true_iff;have:kb=true↔b∈U:=decide_eq_true_iff
   by_cases hxa:x=a<;>by_cases hxb:x=b<;>cases hka:ka<;>cases hkb:kb<;>simp_all[tailL,kept]
  have prog:=ih (zN d a b::tailL)
   (List.nodup_cons.mpr ⟨λhm=>hfresh (by simp[(hmt _).mp hm]),by cases hka:ka<;>cases hkb:kb<;>simp[tailL,kept,hka,hkb,hr,hru,hab]⟩)
   (by ext x;simp[hmt])
  have hm sv x xs:(kept sv x xs).map (observeNv nv)=kept sv (observeNv nv x) (xs.map (observeNv nv)):=by cases sv<;>rfl
  rw[List.map_cons,show observeNv nv (zN d a b)=comb d (observeNv nv a) (observeNv nv b) from funext λr=>zN_spec d a b r.1,hm,hm]at prog
  have hperm:(a::b::rest).Perm v:=List.perm_of_nodup_nodup_toFinset_eq (by simp[hab,hru,hr]) hv
   (by ext x;simp[List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,he,hru];tauto)
  exact Run.perm (hperm.map _) (Run.two d hd ka kb prog)
def ImpossibleNv(nv goal cap:Nat)(S:Finset Nat):Prop:=
 ∀k,k<=cap->¬LiveNv nv goal k S
def evalGateNv(nv:Nat)(w:List Nat)(g:Gate):Nat:=
 let xs:=g.inputs.map (λi=>listGetN w i)
 match g.op with
 | .and=>xs.foldr (λa b=>Nat.land a b) (maskC nv)
 | .or=>xs.foldr (λa b=>Nat.lor a b) 0
 | .not=>Nat.xor (xs.headD 0) (maskC nv)
 | _=>0
def evalCircuitNv(nv:Nat)(gs:List Gate)(init:List Nat):List Nat:=
 gs.foldl (λl g=>l++[evalGateNv nv l g]) init
def freeVarsNv(nv fixedM:Nat):List Nat:=
 let rec go:Nat->List Nat->List Nat
  | 0,acc=>acc
  | u+1,acc=>
   if fixedM.testBit u then go u acc else go u (hiC nv u::acc)
 go nv []
def ColLowerBound(nv goal zM oM lb:Nat):Prop:=
 let d:=subcubeNv nv zM oM
 let raw:=freeVarsNv nv (Nat.lor zM oM)
 ∃(f:RowNv nv->RowNv nv)(roots:List (Wire (RowNv nv))),
  (∀r,d.testBit (f r).1=true) /\
  (∀a∈raw,Available roots (restrictRows f (observeNv nv a))) /\
  ¬Constant (restrictRows f (observeNv nv goal)) /\
  (∀q bank,Reach roots q bank->Available bank (restrictRows f (observeNv nv goal))->lb<=q)
def onlyDiffNv(nv:Nat)(S:Finset Nat)(goal v:Nat)(r s:RowNv nv):Prop:=
 v∈S/\goal.testBit r.1≠goal.testBit s.1 /\
 ∀w∈S,w.testBit r.1≠w.testBit s.1↔w=v
def signedOrderLawOnNv(nv:Nat)(A S:Finset Nat)(goal:Nat)(f:Nat->Nat):Prop:=
 (∀{v w:Nat}{r1 na nb r2 pa pb:RowNv nv},v∈A->w∈A->v≠w ->
  onlyDiffNv nv S goal v r1 na->onlyDiffNv nv S goal w r1 nb ->
  onlyDiffNv nv S goal v r2 pa->onlyDiffNv nv S goal w r2 pb ->
  (v.testBit r1.1≠v.testBit r2.1\/w.testBit r1.1≠w.testBit r2.1)->f v≠f w) /\
 (∀{v w t:Nat}{p1 n1 na1 pb1 p2 n2 na2 pb2:RowNv nv},v∈A->w∈A->t∈A->v≠w ->
  onlyDiffNv nv S goal v p1 na1->onlyDiffNv nv S goal w pb1 n1->onlyDiffNv nv S goal t p1 n1 ->
  onlyDiffNv nv S goal v p2 na2->onlyDiffNv nv S goal w pb2 n2->onlyDiffNv nv S goal t p2 n2 ->
  (v.testBit p1.1≠v.testBit p2.1\/w.testBit n1.1≠w.testBit n2.1) ->
  f v=f w->f t<=f v)
def sensA(d:Nat):Bool:=if d=0 then true else if d=1 then false else if d=2 then true else false
def sensB(d:Nat):Bool:=if d=0 then true else if d=1 then false else if d=2 then false else true
private lemma onlyDiffNv_drop_a {nv goal U a b d k} {r s:RowNv nv} (hd:d<4) (hab:a≠b)
  (haU:a∉U) (hfresh:zN d a b∉insert a (insert b U))
  (tail:LiveNv nv goal k (insert (zN d a b) U))
  (hod:onlyDiffNv nv (insert a (insert b U)) goal a r s) :
  onlyDiffNv nv (insert (zN d a b) U) goal (zN d a b) r s/\b.testBit r.1=sensB d:=by
 have hb:b.testBit r.1=b.testBit s.1:=by_contra λh=>hab ((hod.2.2 b (by simp)).mp h).symm
 have hU w (hw:w∈U):w.testBit r.1=w.testBit s.1:=by_contra λh=>haU ((hod.2.2 w (by simp[hw])).mp h▸hw)
 have hz:(zN d a b).testBit r.1≠(zN d a b).testBit s.1:=by
  obtain⟨w,hw,hne⟩:=liveNv_row_difference tail hod.2.1
  exact(Finset.mem_insert.mp hw).elim (·▸hne) λhu=>absurd (hU w hu) hne
 refine⟨⟨Finset.mem_insert_self _ _,hod.2.1,λw hw=>(Finset.mem_insert.mp hw).elim (λe=>by simp[e,hz])
  λhu=>by simp[hU w hu,show w≠zN d a b from λe=>hfresh (by simp[e▸hu])]⟩,?_⟩
 rw[zN_spec,zN_spec,<-hb]at hz;revert hz
 rcases lt4_cases hd with rfl|rfl|rfl|rfl<;>cases a.testBit r.1<;>cases a.testBit s.1<;>cases b.testBit r.1<;>simp[binBool,sensB]
private lemma onlyDiffNv_drop_b {nv goal U a b d k} {r s:RowNv nv} (hd:d<4) (hab:a≠b)
  (hbU:b∉U) (hfresh:zN d a b∉insert a (insert b U))
  (tail:LiveNv nv goal k (insert (zN d a b) U))
  (hod:onlyDiffNv nv (insert a (insert b U)) goal b r s) :
  onlyDiffNv nv (insert (zN d a b) U) goal (zN d a b) r s/\a.testBit r.1=sensA d:=by
 have hsf:sensA d=sensB (flipOp d):=by rcases lt4_cases hd with rfl|rfl|rfl|rfl<;>rfl
 rw[zN_flip hd a b]at hfresh tail ⊢;rw[Finset.insert_comm]at hfresh hod
 simpa[hsf]using onlyDiffNv_drop_a (flip_flip hd).1 hab.symm hbU hfresh tail hod
private lemma onlyDiffNv_symm {nv S goal v} {r s:RowNv nv} (h:onlyDiffNv nv S goal v r s) :
  onlyDiffNv nv S goal v s r:=
 ⟨h.1,h.2.1.symm,λw hw=>by rw[ne_comm];exact h.2.2 w hw⟩
private lemma pull_order_core_nv {nv goal U a b d k} (hd:d<4) (hab:a≠b)
  (hfresh:zN d a b∉insert a (insert b U))
  (tail:LiveNv nv goal k (insert (zN d a b) U))
  {f':Nat->Nat} (law':signedOrderLawOnNv nv (insert (zN d a b) U) (insert (zN d a b) U) goal f')
  {A:Finset Nat} (hA_sub:A⊆insert a (insert b U))
  (hA_a:a∈A->a∉U) (hA_b:b∈A->b∉U) :
  signedOrderLawOnNv nv A (insert a (insert b U)) goal
   (λv=>if v=a\/v=b then f' (zN d a b)else f' v):=by
 let S:=insert a (insert b U);let z:=zN d a b;let Q:=insert z U;let m v:=if v=a\/v=b then z else v
 let D X:=onlyDiffNv nv X goal;let j {X v r s}:=@onlyDiffNv_symm nv X goal v r s
 rw[show(λv=>if v=a\/v=b then f' z else f' v)=λv=>f' (m v) from funext λv=>by dsimp[m];split_ifs<;>rfl]
 have da {r s} h:=onlyDiffNv_drop_a hd hab (hA_a h) hfresh tail (r:=r) (s:=s)
 have db {r s} h:=onlyDiffNv_drop_b hd hab (hA_b h) hfresh tail (r:=r) (s:=s)
 have M v (h:v∈A):m v∈Q:=by have:=hA_sub h;dsimp[m];split_ifs<;>simp_all[Q]
 have F {v r s} (h:v∈A) (o:D S v r s):D Q (m v) r s:=by
  dsimp[m]
  by_cases e:v=a;· subst e;simp[true_or,ite_true];exact(da h o).1
  by_cases e':v=b;· subst e';simp[or_true,ite_true];exact(db h o).1
  simp[e,e',or_self,ite_false];have hv:v∈U:=by have:=o.1;simp_all[S]
  have q x (hx:x∈S) (hn:x≠v):=by_contra λg=>hn ((o.2.2 x hx).mp g)
  refine⟨Finset.mem_insert_of_mem hv,o.2.1,λw c=>(Finset.mem_insert.mp c).elim ?_ λu=>o.2.2 w (by simp[S,u])⟩
  rintro rfl;simp[z,zN_spec,q a (by simp[S]) (Ne.symm e),q b (by simp[S]) (Ne.symm e'),show zN d a b≠v from λez=>hfresh (ez▸o.1)]
 have V {v r s t u} (h:v∈A) (o1:D S v r s) (o2:D S v t u) (l:v.testBit r.1≠v.testBit t.1):(m v).testBit r.1≠(m v).testBit t.1:=by
  dsimp[m];by_cases e:v=a
  ·subst e;simp[true_or,ite_true,z];rw[zN_spec,zN_spec,(da h o1).2,(da h o2).2]
   revert l;rcases lt4_cases hd with rfl|rfl|rfl|rfl<;>cases v.testBit r.1<;>cases v.testBit t.1<;>simp[binBool,sensB]
  by_cases e':v=b
  ·subst e';simp[or_true,ite_true,z];rw[zN_spec,zN_spec,(db h o1).2,(db h o2).2]
   revert l;rcases lt4_cases hd with rfl|rfl|rfl|rfl<;>cases v.testBit r.1<;>cases v.testBit t.1<;>simp[binBool,sensA]
  simpa[e,e']using l
 have E {v w} (hv:v∈A) (hw:w∈A) (hn:v≠w) (e:m v=m w):(v=a/\w=b)\/(v=b/\w=a):=by
  have q x (h:x∈A):x≠z:=λez=>hfresh (by simpa[z,<-ez]using hA_sub h)
  have:=q v hv;have:=q w hw;dsimp[m]at e;split_ifs at e<;>grind
 have W {x y r s t u} (o:(x=a/\y=b)\/(x=b/\y=a)) (h:x∈A) (o1:D S x r s) (o2:D S x t u):y.testBit r.1=y.testBit t.1:=by
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact(da h o1).2.trans (da h o2).2.symm;exact(db h o1).2.trans (db h o2).2.symm
 refine⟨λ{v w _ _ _ _ _ _} hv hw hn v1 w1 v2 w2 g=> ?_,λ{v w t _ _ _ _ _ _ _ _} hv hw ht hn v1 w1 t1 v2 w2 t2 g fe=> ?_⟩
 ·by_cases e:m v=m w
  ·have o:=E hv hw hn e;exact g.elim (absurd (W (by grind) hw w1 w2)) (absurd (W o hv v1 v2))
  ·exact law'.1 (M v hv) (M w hw) e (F hv v1) (F hw w1) (F hv v2) (F hw w2) (g.imp (V hv v1 v2) (V hw w1 w2))
 ·by_cases et:m t=m v;· exact Nat.le_of_eq (congrArg f' et)
  by_cases e:m v=m w
  ·have o:=E hv hw hn e
   have Y {x p n} (hx:x=a\/x=b) (hA:x∈A) (td:D S t p n):=
    by_contra λhh=>et (by have q:=(td.2.2 x (hA_sub hA)).mp hh;subst q;rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>simp[m,hx])
   exact g.elim (absurd ((Y (by grind) hv t1).trans ((W (by grind) hw (j w1) (j w2)).trans (Y (by grind) hv t2).symm)))
    (absurd ((Y (by grind) hw t1).symm.trans ((W o hv v1 v2).trans (Y (by grind) hw t2))))
  ·exact law'.2 (M v hv) (M w hw) (M t ht) e (F hv v1) (j (F hw (j w1))) (F ht t1)
    (F hv v2) (j (F hw (j w2))) (F ht t2) (g.imp (V hv v1 v2) (V hw (j w1) (j w2))) fe
private lemma lift_one_min_nv {nv A S goal a} {f:Nat->Nat} {C:Nat}
  (hbnd:∀v∈A.erase a,f v<C) (hlaw:signedOrderLawOnNv nv (A.erase a) S goal f) :
  ∃g:Nat->Nat,(∀v∈A,g v<C+1)/\signedOrderLawOnNv nv A S goal g:=by
 classical
 have e {x} (h:x∈A) (n:x≠a):=Finset.mem_erase.mpr ⟨n,h⟩
 refine⟨λv=>if v=a then 0 else f v+1,λv h=>by
  dsimp;split_ifs with q;omega;have:=hbnd v (e h q);omega,
  λ{v w _ _ _ _ _ _} hv hw n v1 w1 v2 w2 g=>by dsimp only;(split_ifs<;>try omega);have:=hlaw.1 (e hv ‹_›) (e hw ‹_›) n v1 w1 v2 w2 g;omega,
  λ{v w t _ _ _ _ _ _ _ _} hv hw ht n v1 w1 t1 v2 w2 t2 g fe=>by dsimp at fe ⊢;(split_ifs at fe ⊢<;>try omega);have:=hlaw.2 (e hv ‹_›) (e hw ‹_›) (e ht ‹_›) n v1 w1 t1 v2 w2 t2 g (by omega);omega⟩
theorem signed_order_live_nv{nv goal k S}(h:LiveNv nv goal k S):
  ∃f:Nat->Nat,(∀v∈S,f v<k+2-S.card)/\signedOrderLawOnNv nv S S goal f:=by
 classical
 induction h using LiveNv.ind with
 | stop _=>refine⟨λ_=>0,λ_ _=>by simp,?_,?_⟩<;>(intros;simp_all)
 | @binary k U a b d hd _ _ hab hfresh tail ih=>
  obtain⟨f',fb,fl⟩:=ih;have:=liveNv_size tail
  have hct:(insert (zN d a b) U).card=U.card+1:=Finset.card_insert_of_notMem λm=>hfresh (by simp[m])
  set S:=insert a (insert b U);let g v:=if v=a\/v=b then f' (zN d a b)else f' v
  have hb v (m:v∈S):g v<k+2-(insert (zN d a b) U).card:=by
   dsimp[g];split_ifs;exact fb _ (Finset.mem_insert_self _ _);exact fb v (Finset.mem_insert_of_mem (by simp_all[S]))
  let hp {A}:=@pull_order_core_nv _ _ _ _ _ _ _ hd hab hfresh tail _ fl A
  by_cases ha:a∈U<;>by_cases hb':b∈U
  ·have hS:S=U:=by dsimp[S];rw[Finset.insert_eq_of_mem hb',Finset.insert_eq_of_mem ha]
   obtain⟨g1,b1,l1⟩:=lift_one_min_nv (λv m=>hb v (by simp_all)) (hp ((Finset.erase_subset b _).trans (Finset.erase_subset a _)) (by simp) (by simp))
   obtain⟨g2,b2,l2⟩:=lift_one_min_nv b1 l1
   exact⟨g2,λv m=>by have:=b2 v m;rw[hS]at m ⊢;omega,l2⟩
  ·have:S.card=U.card+1:=by dsimp[S];rw[Finset.insert_comm,Finset.insert_eq_of_mem ha,Finset.card_insert_of_notMem hb']
   obtain⟨g1,b1,l1⟩:=lift_one_min_nv (λv m=>hb v (Finset.mem_of_mem_erase m)) (hp (Finset.erase_subset a _) (by simp) λ_=>hb')
   exact⟨g1,λv m=>by have:=b1 v m;omega,l1⟩
  ·have:S.card=U.card+1:=by dsimp[S];rw[Finset.insert_eq_of_mem hb',Finset.card_insert_of_notMem ha]
   obtain⟨g1,b1,l1⟩:=lift_one_min_nv (λv m=>hb v (Finset.mem_of_mem_erase m)) (hp (Finset.erase_subset b _) (λ_=>ha) (by simp))
   exact⟨g1,λv m=>by have:=b1 v m;omega,l1⟩
  ·have:S.card=U.card+2:=by dsimp[S];rw[Finset.card_insert_of_notMem (by simp[hab,ha]),Finset.card_insert_of_notMem hb']
   exact⟨g,λv m=>by have:=hb v m;omega,hp (Finset.Subset.refl _) (λ_=>ha) λ_=>hb'⟩
private lemma pull_step_nv {nv goal k a b d:Nat} {U A S:Finset Nat}
  (hd:d<4) (hab:a≠b) (hS:S=insert a (insert b U)) (hfresh:zN d a b∉S)
  (hchild:LiveNv nv goal k (insert (zN d a b) U))
  (hsub:A⊆S) (hA_a:a∈A->a∉U) (hA_b:b∈A->b∉U) :
  ∃f:Nat->Nat,(∀v∈A,f v<k+2-(insert (zN d a b) U).card) /\
   f a=f b/\signedOrderLawOnNv nv A S goal f:=by
 classical
 obtain⟨f',b',l'⟩:=signed_order_live_nv hchild
 have l:=pull_order_core_nv hd hab (hS▸hfresh) hchild l' (hS▸hsub) hA_a hA_b;rw[<-hS]at l
 refine⟨λv=>if v=a\/v=b then f' (zN d a b)else f' v,λv hv=> ?_,by simp,l⟩
 have:=hS▸hsub hv;dsimp;split_ifs;exact b' _ (Finset.mem_insert_self _ _);exact b' v (Finset.mem_insert_of_mem (by simp_all))
theorem order_step_00_nv {nv goal k S a b d} (hd:d<4) (ha:a∈S) (hb:b∈S) (hab:a≠b)
  (hfresh:zN d a b∉S)
  (hchild:LiveNv nv goal k (insert (zN d a b) ((S.erase a).erase b))) :
  ∃f:Nat->Nat,(∀v∈S,f v<k+3-S.card)/\f a=f b/\signedOrderLawOnNv nv S S goal f:=by
 classical
 let U:=(S.erase a).erase b
 have hS:S=insert a (insert b U):=by ext x;simp[U,Finset.mem_insert,Finset.mem_erase];grind
 have:S.card=U.card+2:=by rw[hS,Finset.card_insert_of_notMem (by simp[U,hab]),Finset.card_insert_of_notMem (by simp[U])]
 have:(insert (zN d a b) U).card=U.card+1:=Finset.card_insert_of_notMem λm=>hfresh (by rw[hS];simp[m])
 obtain⟨f,b',e,l⟩:=pull_step_nv hd hab hS hfresh hchild (Finset.Subset.refl _) (by simp[U]) (by simp[U])
 exact⟨f,λv hv=>by have:=b' v hv;omega,e,l⟩
theorem order_step_10_nv {nv goal k S a b d} (hd:d<4) (ha:a∈S) (hb:b∈S) (hab:a≠b)
  (hfresh:zN d a b∉S)
  (hchild:LiveNv nv goal k (insert (zN d a b) (S.erase b))) :
  ∃f:Nat->Nat,(∀v∈S.erase a,f v<k+2-S.card)/\signedOrderLawOnNv nv (S.erase a) S goal f:=by
 classical
 let U:=S.erase b
 have hS:S=insert a (insert b U):=by ext x;simp[U,Finset.mem_insert,Finset.mem_erase];grind
 have:S.card=U.card+1:=by rw[hS,Finset.insert_comm,Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hab,ha⟩),Finset.card_insert_of_notMem (by simp)]
 have:(insert (zN d a b) U).card=U.card+1:=Finset.card_insert_of_notMem λm=>hfresh (by rw[hS];simp[m])
 obtain⟨f,b',_,l⟩:=pull_step_nv hd hab hS hfresh hchild (Finset.erase_subset a _) (by simp) (by simp[U])
 exact⟨f,λv hv=>by have:=b' v hv;omega,l⟩
theorem order_step_11_nv {nv goal k S a b d} (hd:d<4) (ha:a∈S) (hb:b∈S) (hab:a≠b)
  (hfresh:zN d a b∉S)
  (hchild:LiveNv nv goal k (insert (zN d a b) S)) :
  ∃f:Nat->Nat,(∀v∈(S.erase a).erase b,f v<k+1-S.card) /\
   signedOrderLawOnNv nv ((S.erase a).erase b) S goal f:=by
 classical
 have:(insert (zN d a b) S).card=S.card+1:=Finset.card_insert_of_notMem hfresh
 obtain⟨f,b',_,l⟩:=pull_step_nv hd hab (by rw[Finset.insert_eq_of_mem hb,Finset.insert_eq_of_mem ha]) hfresh hchild
  ((Finset.erase_subset b _).trans (Finset.erase_subset a _)) (by simp) (by simp)
 exact⟨f,λv hv=>by have:=b' v hv;omega,l⟩
noncomputable def twoPatRaw(m wx wy:Nat):Bool:=
 forceN (Nat.land m wx) λm1=>
 cond (and (not (Nat.beq m1 0)) (not (Nat.beq m1 m))) true
  (forceN (Nat.land m wy) λm2=>
   and (not (Nat.beq m2 0)) (not (Nat.beq m2 m)))
theorem twoPatRaw_sound{nv m wx wy:Nat}(hm:ValidWord nv m)(h:twoPatRaw m wx wy=true):
  ∃r1 r2:RowNv nv,m.testBit r1.1=true/\m.testBit r2.1=true /\
   (wx.testBit r1.1≠wx.testBit r2.1\/wy.testBit r1.1≠wy.testBit r2.1):=by
 have f (w:Nat) (hw:and (not (Nat.beq (Nat.land m w) 0)) (not (Nat.beq (Nat.land m w) m))=true) :
   ∃r s:RowNv nv,m.testBit r.1=true/\m.testBit s.1=true/\w.testBit r.1≠w.testBit s.1:=by
  simp only[Bool.and_eq_true,Bool.not_eq_true']at hw
  obtain⟨k,g⟩:=exists_testBit_of_ne_zero (m:=Nat.land m w) λe=>by rw[e]at hw;exact Bool.noConfusion hw.1
  obtain⟨l,q⟩:∃k,(Nat.land m w).testBit k≠m.testBit k:=by_contra λa=>by
   have:Nat.land m w=m:=Nat.eq_of_testBit_eq λk=>by_contra λn=>a ⟨k,n⟩
   rw[this,Nat.beq_refl]at hw;exact Bool.noConfusion hw.2
  simp at g q;exact⟨⟨k,lt_of_testBit hm g.1⟩,⟨l,lt_of_testBit hm q.1⟩,g.1,q.1,by simp[g.2,q.2]⟩
 unfold twoPatRaw at h;rw[forceN_eq]at h
 cases c:and (not (Nat.beq (Nat.land m wx) 0)) (not (Nat.beq (Nat.land m wx) m))
 ·rw[c,Bool.cond_false,forceN_eq]at h;obtain⟨r,s,a,b,d⟩:=f wy h;exact⟨r,s,a,b,Or.inr d⟩
 ·obtain⟨r,s,a,b,d⟩:=f wx c;exact⟨r,s,a,b,Or.inl d⟩
noncomputable def orGateDiffsRaw{β:Type}(nv u ef:Nat):List (Nat×Nat)->Nat->(Nat->β)->β
 | [],any2,c=>c any2
 | (_,w)::rest,any2,c=>
  forceN (flipURaw nv u w) λfl=>
  forceN (Nat.lor any2 (Nat.land (Nat.xor w fl) ef)) λna2=>
  orGateDiffsRaw nv u ef rest na2 c
noncomputable def gateDiffsRaw{β:Type}(nv u ef:Nat):List (Nat×Nat)->Nat->Nat->List (Nat×Nat) ->
  (Bool->Nat->List (Nat×Nat)->β)->β
 | [],any1,any2,ds,c=>c (Nat.beq any1 ef) any2 ds
 | (gIdx,w)::rest,any1,any2,ds,c=>
  forceN (flipURaw nv u w) λfl=>
  forceN (Nat.land (Nat.xor w fl) ef) λd=>
  forceN (Nat.lor any1 d) λna1=>
  forceN (Nat.lor any2 (Nat.land any1 d)) λna2=>
  gateDiffsRaw nv u ef rest na1 na2 ((gIdx,d)::ds) c
noncomputable def mkGateCRaw{β:Type}(uniq:Nat):List (Nat×Nat)->List (Nat×Nat)->List Nat ->
  (List (Nat×Nat)->List Nat->β)->β
 | [],accP,accV,c=>c accP accV
 | (gIdx,d)::rest,accP,accV,c=>
  forceN (Nat.land d uniq) λcu=>
  mkGateCRaw uniq rest ((gIdx,cu)::accP) (cu::accV) c
noncomputable def zipOrRaw{β:Type}:List Nat->List Nat->(List Nat->β)->β
 | [],_,c=>c []
 | _,[],c=>c []
 | a::as,b::bs,c=>
  forceN (Nat.lor a b) λv=>
  zipOrRaw as bs λr=>c (v::r)
noncomputable def appRaw{β:Type}:List Nat->List Nat->(List Nat->β)->β
 | [],ys,c=>c ys
 | x::xs,ys,c=>appRaw xs ys λr=>c (x::r)
noncomputable def buildCoordsRaw {β:Type} (nv liveM:Nat) (efFn:Nat->Nat) (gts:List (Nat×Nat))
  (k:Bool->List Nat->List (Nat×List (Nat×Nat))->β):β:=
 let rec loopU:Nat->List Nat->List Nat->List (Nat×List (Nat×Nat)) ->
   (Bool->List Nat->List Nat->List (Nat×List (Nat×Nat))->β)->β
  | 0,inpCrits,gateAcc,deadUs,cont=>cont true inpCrits gateAcc deadUs
  | u'+1,inpCrits,gateAcc,deadUs,cont=>
   let ef:=efFn u'
   cond (Nat.beq (Nat.land (Nat.shiftRight liveM u') 1) 1)
    (orGateDiffsRaw nv u' ef gts 0 λany2=>
     forceN (Nat.xor ef any2) λcu=>
     loopU u' (cu::inpCrits) gateAcc deadUs cont)
    (gateDiffsRaw nv u' ef gts 0 0 [] λok any2 ds=>
     cond ok
      (forceN (Nat.xor ef any2) λuniq=>
       mkGateCRaw uniq ds [] [] λcusP cusV=>
       zipOrRaw gateAcc cusV λgateAcc'=>
       loopU u' inpCrits gateAcc' ((u',cusP)::deadUs) cont)
      (cont false [] [] []))
 loopU nv [] (List.replicate gts.length 0) [] λok inpCrits gateCrits deadUs=>
  cond ok (appRaw inpCrits gateCrits λcaList=>k true caList deadUs) (k false [] [])
abbrev B2(α:Type):=α×α
abbrev B4(α:Type):=B2 α×B2 α
abbrev B8(α:Type):=B4 α×B4 α
abbrev B16(α:Type):=B8 α×B8 α
def b16Get{α:Type}(t:B16 α)(i:Nat):α:=
 let t8:=cond (Nat.beq (Nat.land i 8) 0) t.1 t.2
 let t4:=cond (Nat.beq (Nat.land i 4) 0) t8.1 t8.2
 let t2:=cond (Nat.beq (Nat.land i 2) 0) t4.1 t4.2
 cond (Nat.beq (Nat.land i 1) 0) t2.1 t2.2
noncomputable def mkB16C{α β:Type}(f:Nat->(α->β)->β)(k:B16 α->β):β:=
 f 0 λr0=>f 1 λr1=>f 2 λr2=>f 3 λr3=>
 f 4 λr4=>f 5 λr5=>f 6 λr6=>f 7 λr7=>
 f 8 λr8=>f 9 λr9=>f 10 λr10=>f 11 λr11=>
 f 12 λr12=>f 13 λr13=>f 14 λr14=>f 15 λr15=>
 k ((((r0,r1),(r2,r3)),((r4,r5),(r6,r7))),(((r8,r9),(r10,r11)),((r12,r13),(r14,r15))))
theorem mkB16C_spec {α β:Type} {f:Nat->(α->β)->β} {g:Nat->α}
  (hf:∀i < 16,∀k,f i k=k (g i)) (k:B16 α->β) :
  ∃t,mkB16C f k=k t/\∀i < 16,b16Get t i=g i:=by
 refine⟨((((g 0,g 1),(g 2,g 3)),((g 4,g 5),(g 6,g 7))),
    (((g 8,g 9),(g 10,g 11)),((g 12,g 13),(g 14,g 15)))),by
  simp[mkB16C,hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),
   hf 4 (by decide),hf 5 (by decide),hf 6 (by decide),hf 7 (by decide),
   hf 8 (by decide),hf 9 (by decide),hf 10 (by decide),hf 11 (by decide),
   hf 12 (by decide),hf 13 (by decide),hf 14 (by decide),hf 15 (by decide)],λi hi=> ?_⟩
 rcases(show i=0\/i=1\/i=2\/i=3\/i=4\/i=5\/i=6\/i=7\/i=8\/i=9\/i=10\/i=11\/i=12\/i=13\/i=14\/i=15 by omega)with
  rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>rfl
noncomputable def allListRec{α:Type}(p:α->Bool)(l:List α):Bool:=
 @List.rec α (λ_=>Bool) true (λx _ ih=>cond (p x) ih false) l
theorem allListRec_iff{α:Type}(p:α->Bool)(l:List α):
  allListRec p l=true↔∀x∈l,p x=true:=by
 induction l with
 | nil=>simp[allListRec]
 | cons x xs ih=>
  change cond (p x) (allListRec p xs) false=true↔∀y∈x::xs,p y=true
  cases hx:p x<;>simp[ih,hx]
def unS(x:Nat):Nat:=Nat.shiftRight x 32
def isZeroS(x:Nat):Bool:=Nat.ble x 0xffffffff
def eqS(x y:Nat):Bool:=Nat.ble (Nat.xor x y) 0xffffffff
theorem unS_land(x y:Nat):unS (Nat.land x y)=Nat.land (unS x) (unS y):=
 Nat.eq_of_testBit_eq λr=>by simp[unS]
theorem unS_xor(x y:Nat):unS (Nat.xor x y)=Nat.xor (unS x) (unS y):=
 Nat.eq_of_testBit_eq λr=>by simp[unS]
theorem unS_eq_zero_iff(x:Nat):unS x=0↔x<2^32:=by
 change x>>>32=0↔x<2^32;rw[Nat.shiftRight_eq_div_pow];omega
theorem isZeroS_eq(x:Nat):isZeroS x=Nat.beq (unS x) 0:=by
 cases h:isZeroS x
 ·have hlt:¬(x<=0xffffffff):=λle=>Bool.noConfusion ((Nat.ble_eq.mpr le).symm.trans h)
  exact(beq_false_of_ne λz=>hlt (by have:=(unS_eq_zero_iff x).mp z;omega)).symm
 ·have le:x<=0xffffffff:=Nat.ble_eq.mp h
  rw[(unS_eq_zero_iff x).mpr (by omega),Nat.beq_refl]
theorem eqS_eq(x y:Nat):eqS x y=Nat.beq (unS x) (unS y):=by
 change isZeroS (Nat.xor x y)=_;rw[isZeroS_eq,unS_xor]
 by_cases h:unS x=unS y
 ·rw[h,show Nat.xor (unS y) (unS y)=0 from Nat.xor_self _,Nat.beq_refl,Nat.beq_refl]
 ·rw[beq_false_of_ne h,beq_false_of_ne λz=>h (Nat.eq_of_testBit_eq λr=>by
   have:=congrArg (·.testBit r) z;simp only[testBit_xor',Nat.zero_testBit]at this
   revert this;cases(unS x).testBit r<;>cases(unS y).testBit r<;>simp)]
theorem unS_xor_tag{x t:Nat}(ht:t<2^32):unS (Nat.xor x t)=unS x:=by
 rw[unS_xor,(unS_eq_zero_iff t).mpr ht];exact Nat.xor_zero _
theorem unS_lor_shl{w t:Nat}(ht:t<2^32):unS (Nat.lor (Nat.shiftLeft w 32) t)=w:=
 Nat.eq_of_testBit_eq λr=>by
  simp[unS,testBit_eq_false_of_lt_pow ht (by omega:32<=32+r)]
theorem land_ff32_lt(x:Nat):Nat.land x 0xffffffff<2^32:=
 lt_two_pow_of_testBit λr hr=>by
  rw[testBit_land',show(0xffffffff:Nat)=2^32-1 from rfl,Nat.testBit_two_pow_sub_one,decide_eq_false (by omega),Bool.and_false]
theorem xor_lt32{a b:Nat}(ha:a<2^32)(hb:b<2^32):Nat.xor a b<2^32:=
 lt_two_pow_of_testBit λr hr=>by
  rw[testBit_xor',testBit_eq_false_of_lt_pow ha hr,testBit_eq_false_of_lt_pow hb hr];rfl
def detVal(w:Nat):Nat:=
 Nat.lor (Nat.shiftLeft w 32) (Nat.lor (Nat.mod (Nat.shiftLeft w 32) 4294967291) 1)
noncomputable def detS{β:Type}(x:Nat)(k:Nat->β):β:=
 forceN (Nat.land x 0xffffffff) λlo=>
 forceN (Nat.mod x 4294967291) λxp=>
 forceN (Nat.lor (Nat.mod (Nat.sub (Nat.add xp 4294967291) (Nat.mod lo 4294967291)) 4294967291) 1) λh=>
 forceN (Nat.xor x (Nat.xor lo h)) k
noncomputable def mkDet{β:Type}(w:Nat)(k:Nat->β):β:=
 forceN (Nat.lor (Nat.shiftLeft w 32) 1) λx=>detS x k
private lemma detHash_lt (w:Nat):Nat.lor (Nat.mod (Nat.shiftLeft w 32) 4294967291) 1<2^32:=
 lt_two_pow_of_testBit λr hr=>by
  have hm:Nat.mod (Nat.shiftLeft w 32) 4294967291<2^32:=
   Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw[testBit_lor',testBit_eq_false_of_lt_pow hm hr,testBit_one,decide_eq_false (by omega)];rfl
theorem unS_detVal(w:Nat):unS (detVal w)=w:=unS_lor_shl (detHash_lt w)
theorem detVal_inj{a b:Nat}(h:detVal a=detVal b):a=b:=by
 have:=congrArg unS h;rwa[unS_detVal,unS_detVal]at this
theorem detS_eq{β:Type}(x:Nat)(k:Nat->β):detS x k=k (detVal (unS x)):=by
 unfold detS;simp only[forceN_eq];apply congrArg k
 set lo:=Nat.land x 0xffffffff;set hi:=Nat.shiftLeft (unS x) 32
 have hlo:lo=x % 2^32:=Nat.eq_of_testBit_eq λr=>by
  rw[show lo=Nat.land x (2^32-1) from rfl,testBit_land',Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
  cases decide (r<32)<;>simp
 have hx:x=hi+lo:=by
  rw[hlo,show hi=(x / 2^32)*2^32 by change (x>>>32)<<<32=_;rw[Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq],Nat.mul_comm]
  exact(Nat.div_add_mod x (2^32)).symm
 have hmod:Nat.mod (Nat.sub (Nat.add (Nat.mod x 4294967291) 4294967291) (Nat.mod lo 4294967291)) 4294967291=Nat.mod hi 4294967291:=by
  change (x % 4294967291+4294967291-lo % 4294967291) % 4294967291=hi % 4294967291
  rw[hx];omega
 rw[hmod];apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r<32
 ·simp only[detVal,testBit_xor',testBit_lor',hi,lo,testBit_land',show(0xffffffff:Nat)=2^32-1 from rfl,
   Nat.testBit_two_pow_sub_one,testBit_shiftLeft',hr,decide_true,Bool.and_true,show ¬(32<=r) by omega,decide_false,Bool.false_and,Bool.false_or]
  cases x.testBit r<;>cases(Nat.mod (Nat.shiftLeft (unS x) 32) 4294967291).testBit r<;>cases(1:Nat).testBit r<;>rfl
 ·have hh0:(Nat.lor (Nat.mod hi 4294967291) 1).testBit r=false:=testBit_eq_false_of_lt_pow (detHash_lt (unS x)) (by omega)
  change (Nat.xor x (Nat.xor lo (Nat.lor (Nat.mod hi 4294967291) 1))).testBit r=(Nat.lor hi (Nat.lor (Nat.mod hi 4294967291) 1)).testBit r
  rw[testBit_xor',testBit_xor',hh0,Bool.xor_false,testBit_lor',hh0,Bool.or_false]
  simp only[lo,hi,unS,testBit_land',show(0xffffffff:Nat)=2^32-1 from rfl,Nat.testBit_two_pow_sub_one,
   decide_eq_false hr,Bool.and_false,Bool.xor_false,testBit_shiftLeft',decide_eq_true (by omega:32<=r),
   Bool.true_and,testBit_shiftRight',show 32+(r-32)=r by omega]
theorem mkDet_eq{β:Type}(w:Nat)(k:Nat->β):mkDet w k=k (detVal w):=by
 unfold mkDet;rw[forceN_eq,detS_eq,unS_lor_shl (by decide)]
theorem anyEq_map_detVal(m:Nat)(pm:List Nat):anyEq (detVal m) (pm.map detVal)=anyEq m pm:=by
 induction pm with
 | nil=>rfl
 | cons v vs ih=>
  change or (Nat.beq (detVal m) (detVal v)) (anyEq (detVal m) (vs.map detVal))=or (Nat.beq m v) (anyEq m vs)
  rw[ih];by_cases h:m=v
  ·subst h;simp
  ·rw[beq_false_of_ne h,beq_false_of_ne (λe=>h (detVal_inj e))]
noncomputable def navailNonConstD(dD:Nat)(pmD:List Nat)(mD:Nat):Bool:=
 cond (anyEq mD pmD) true
  (forceN (Nat.xor (Nat.xor dD mD) 0x5bd1e995) λraw2=>
   detS raw2 λdmD=>anyEq dmD pmD)
theorem navailNonConstD_eq(d m:Nat)(pm:List Nat):
  navailNonConstD (detVal d) (pm.map detVal) (detVal m)=or (anyEq m pm) (anyEq (Nat.xor d m) pm):=by
 unfold navailNonConstD;rw[anyEq_map_detVal,forceN_eq,detS_eq,unS_xor_tag (by decide),unS_xor,
  unS_detVal,unS_detVal,anyEq_map_detVal]
 cases anyEq m pm<;>rfl
theorem nconstRawD_eq(d x:Nat):or (isZeroS x) (eqS (detVal d) x)=nconst d (unS x):=by
 rw[isZeroS_eq,eqS_eq,unS_detVal];unfold nconst;by_cases h:d=unS x
 ·rw[h,Nat.beq_refl]
 ·rw[beq_false_of_ne h,beq_false_of_ne (Ne.symm h)]
noncomputable def twoPatS(m wx wy tag:Nat):Bool:=
 forceN (Nat.xor (Nat.land m wx) tag) λm1=>
 cond (and (not (isZeroS m1)) (not (eqS m1 m))) true
  (forceN (Nat.xor (Nat.land m wy) (Nat.xor tag 1)) λm2=>
   and (not (isZeroS m2)) (not (eqS m2 m)))
theorem twoPatS_eq{m wx wy tag:Nat}(ht:tag<2^32):
  twoPatS m wx wy tag=twoPatRaw (unS m) (unS wx) (unS wy):=by
 unfold twoPatS twoPatRaw
 have ht1:Nat.xor tag 1<2^32:=xor_lt32 ht (by decide)
 simp only[forceN_eq,isZeroS_eq,eqS_eq,unS_xor_tag ht,unS_xor_tag ht1,unS_land]
noncomputable def flipUS(loSB hiSB:B16 Nat)(u w tag:Nat):Nat:=
 let sh:=Nat.shiftLeft 1 u
 Nat.xor (Nat.lor (Nat.shiftLeft (Nat.land w (b16Get loSB u)) sh)
  (Nat.shiftRight (Nat.land w (b16Get hiSB u)) sh)) tag
theorem flipUS_unS {loSB hiSB:B16 Nat} {nv u w tag:Nat}
  (hlo:b16Get loSB u=Nat.shiftLeft (loC nv u) 32)
  (hhi:b16Get hiSB u=Nat.shiftLeft (hiC nv u) 32)
  (ht:tag<2^32) :
  unS (flipUS loSB hiSB u w tag)=flipURaw nv u (unS w):=by
 unfold flipUS flipURaw;rw[hlo,hhi,unS_xor_tag ht]
 apply Nat.eq_of_testBit_eq;intro r;set sh:=Nat.shiftLeft 1 u
 simp[unS,testBit_shiftRight',testBit_lor',testBit_shiftLeft',testBit_land',
  show sh+(32+r)=32+(sh+r) by omega,decide_eq_true (by omega:32<=32+(sh+r)),
  Bool.true_and,show 32+(sh+r)-32=sh+r by omega]
 by_cases h:sh<=r
 ·simp[decide_eq_true h,decide_eq_true (by omega:sh<=32+r),show 32+r-sh=32+(r-sh) by omega,
   decide_eq_true (by omega:32<=32+(r-sh)),Bool.true_and,show 32+(r-sh)-32=r-sh by omega]
 ·simp[decide_eq_false h,decide_eq_false (by omega:¬(32<=32+r-sh)),Bool.false_and,Bool.and_false]
def findPair(key:Nat):List (Nat×Nat)->Nat
 | []=>0
 | (k,v)::rest=>cond (Nat.beq k key) v (findPair key rest)
def findDead(u:Nat):List (Nat×List (Nat×Nat))->List (Nat×Nat)
 | []=>[]
 | (k,v)::rest=>cond (Nat.beq k u) v (findDead u rest)
def findInpLive(u:Nat):List (Nat×Nat)->Nat
 | []=>99
 | (lIdx,uBit)::rest=>cond (Nat.beq uBit u) lIdx (findInpLive u rest)
noncomputable def verifyReqWits (nv liveM n:Nat) (inps:List (Nat×Nat)) (caList ws:List Nat)
  (deadUs:List (Nat×List (Nat×Nat))):List (Nat×Nat×Nat×Nat)->List (Nat×Nat×Nat)
 | []=>[]
 | (u,v,w,t)::rest=>
  cond (and (Nat.ble (Nat.add u 1) nv)
     (and (Nat.ble (Nat.add v 1) n)
     (and (Nat.ble (Nat.add w 1) n)
     (and (Nat.ble (Nat.add t 1) n) (not (Nat.beq v w))))))
   (let cut:=
     cond (Nat.beq (Nat.land (Nat.shiftRight liveM u) 1) 1)
       (cond (Nat.beq t (findInpLive u inps)) (listGetN caList t) 0)
       (findPair t (findDead u deadUs))
    forceN (Nat.land cut (listGetN caList v)) λm1=>
    cond (Nat.beq m1 0) (verifyReqWits nv liveM n inps caList ws deadUs rest)
     (forceN (flipURaw nv u (listGetN caList w)) λfcw=>
      forceN (Nat.land m1 fcw) λm=>
      cond (Nat.beq m 0) (verifyReqWits nv liveM n inps caList ws deadUs rest)
        (forceN (flipURaw nv u (listGetN ws w)) λfw=>
         cond (twoPatRaw m (listGetN ws v) fw)
          ((v,w,t)::verifyReqWits nv liveM n inps caList ws deadUs rest)
          (verifyReqWits nv liveM n inps caList ws deadUs rest))))
   (verifyReqWits nv liveM n inps caList ws deadUs rest)
def getCadj(cadj v:Nat):Nat:=Nat.land (Nat.shiftRight cadj (Nat.mul v 16)) 0xffff
def bitTest(m i:Nat):Bool:=not (Nat.beq (Nat.land (Nat.shiftRight m i) 1) 0)
theorem bitTest_eq(m i:Nat):bitTest m i=m.testBit i:=by
 unfold bitTest;rw[<-bit_land1_eq m i]
 have hlt:Nat.land (Nat.shiftRight m i) 1<2:=by change (m>>>i)&&&1<2;rw[Nat.and_one_is_mod];omega
 rcases(show Nat.land (Nat.shiftRight m i) 1=0\/Nat.land (Nat.shiftRight m i) 1=1 by omega)with h|h<;>rw[h]<;>rfl
theorem getCadj_testBit{cadj a b:Nat}(hb:b<16):
  (getCadj cadj a).testBit b=cadj.testBit (a*16+b):=by
 unfold getCadj;rw[testBit_land',testBit_shiftRight',show(0xffff:Nat)=2^16-1 from rfl,
  Nat.testBit_two_pow_sub_one,decide_eq_true hb,Bool.and_true];rfl
theorem bitTest_getCadj{cadj a b:Nat}(hb:b<16):
  bitTest (getCadj cadj a) b=cadj.testBit (a*16+b):=by
 rw[bitTest_eq,getCadj_testBit hb]
def EfSpec(nv goal:Nat)(efFn:Nat->Nat):Prop:=
 ∀u < nv,ValidWord nv (efFn u) /\
  ∀r:RowNv nv,(efFn u).testBit r.1=(goal.testBit r.1 !=goal.testBit (r.1^^^(1<<<u)))
theorem efSpec_of_eq {nv goal:Nat} {efFn:Nat->Nat} (hnv:nv<=12) (hg:ValidWord nv goal)
  (heq:∀u < nv,efFn u=Nat.xor goal (flipURaw nv u goal)):EfSpec nv goal efFn:=λu hu=>by
 rw[heq u hu];obtain⟨hfv,hfb⟩:=flipURaw_spec (w:=goal) hnv hu
 exact⟨valid_xor hg hfv,λr=>by rw[testBit_xor',hfb r]⟩
def IsCritIdxU(nv goal:Nat)(ws:List Nat)(u idx m:Nat):Prop:=
 idx<ws.length/\ValidWord nv m /\
 ∀r:RowNv nv,m.testBit r.1=true ->
  goal.testBit r.1≠goal.testBit (r.1^^^(1<<<u)) /\
  (listGetN ws idx).testBit r.1≠(listGetN ws idx).testBit (r.1^^^(1<<<u)) /\
  ∀j < ws.length,j≠idx ->
   (listGetN ws j).testBit r.1=(listGetN ws j).testBit (r.1^^^(1<<<u))
def IsCritIdxAll(nv goal:Nat)(ws:List Nat)(idx m:Nat):Prop:=
 idx<ws.length/\ValidWord nv m /\
 ∀r:RowNv nv,m.testBit r.1=true ->
  ∃u < nv,
   goal.testBit r.1≠goal.testBit (r.1^^^(1<<<u)) /\
   (listGetN ws idx).testBit r.1≠(listGetN ws idx).testBit (r.1^^^(1<<<u)) /\
   ∀j < ws.length,j≠idx ->
    (listGetN ws j).testBit r.1=(listGetN ws j).testBit (r.1^^^(1<<<u))
private lemma isCritIdxU_zero {nv goal ws u idx} (hi:idx<ws.length):IsCritIdxU nv goal ws u idx 0:=
 ⟨hi,Nat.two_pow_pos _,λ_ h=>by simp at h⟩
private lemma isCritIdxU_to_all {nv goal ws u idx m} (hu:u<nv) (h:IsCritIdxU nv goal ws u idx m) :
 IsCritIdxAll nv goal ws idx m:=⟨h.1,h.2.1,λr hr=>⟨u,hu,h.2.2 r hr⟩⟩
private lemma crit_row_to_onlyDiff {nv goal ws u idx} (hu:u<nv) (hi:idx<ws.length) {r:RowNv nv}
  (hg:goal.testBit r.1≠goal.testBit (r.1^^^(1<<<u)))
  (hs:(listGetN ws idx).testBit r.1≠(listGetN ws idx).testBit (r.1^^^(1<<<u)))
  (ho:∀j < ws.length,j≠idx->(listGetN ws j).testBit r.1=(listGetN ws j).testBit (r.1^^^(1<<<u))) :
  onlyDiffNv nv ws.toFinset goal (listGetN ws idx) r ⟨r.1^^^(1<<<u),xor_two_pow_lt hu r.2⟩ /\
  ∀j < ws.length,j≠idx->listGetN ws j≠listGetN ws idx:=by
 have n j (hj:j<ws.length) (h:j≠idx) (e:listGetN ws j=listGetN ws idx):=hs (e▸ho j hj h)
 refine⟨⟨List.mem_toFinset.mpr (listGetN_mem hi),hg,λw hw=> ?_⟩,n⟩
 obtain⟨j,hj,rfl⟩:=List.getElem_of_mem (List.mem_toFinset.mp hw);rw[<-listGetN_getElem hj]
 by_cases e:j=idx;· subst e;simp[hs]
 ·simp[ho j hj e];exact n j hj e
private lemma isCritIdxAll_to_onlyDiff {nv goal ws idx m}
  (h:IsCritIdxAll nv goal ws idx m) {r:RowNv nv} (hr:m.testBit r.1=true) :
  (∃s:RowNv nv,onlyDiffNv nv ws.toFinset goal (listGetN ws idx) r s) /\
  ∀j < ws.length,j≠idx->listGetN ws j≠listGetN ws idx:=
 let⟨_,hu,g,s,o⟩:=h.2.2 r hr;let⟨d,n⟩:=crit_row_to_onlyDiff hu h.1 g s o;⟨⟨_,d⟩,n⟩
private lemma splitLiveGo_append (nv liveM bi li:Nat) (a b:List Nat) :
  let r1:=splitLiveGo nv liveM bi li a
  let r2:=splitLiveGo nv liveM (bi+a.length) (li+r1.2.2.length) b
  splitLiveGo nv liveM bi li (a++b)=(r1.1++r2.1,r1.2.1++r2.2.1,r1.2.2++r2.2.2):=by
 induction a generalizing bi li with
 | nil=>simp[splitLiveGo]
 | cons x xs ih=>
  simp[List.cons_append,splitLiveGo,List.length_cons]
  cases t:liveM.testBit bi
  ·simpa[show bi+1+xs.length=bi+(xs.length+1) by omega]using ih (bi+1) li
  ·simp[ite_true];have h:=ih (bi+1) (li+1);rw[show bi+1+xs.length=bi+(xs.length+1) by omega]at h
   have hl k:li+1+k=li+(k+1):=by omega
   split_ifs<;>simp[List.length_cons,h,List.cons_append,hl]
theorem splitLiveGo_bank_spec{nv liveM:Nat}{gates:List (Nat×Nat×Nat)}:
  let bank:=decodeBank gates ((List.range nv).map (hiC nv))
  let r:=splitLiveGo nv liveM 0 0 bank
  r.2.2.length=r.1.length+r.2.1.length /\
  r.1.map Prod.snd=(List.range nv).filter (λu=>liveM.testBit u) /\
  (∀k < r.1.length,∃u < nv,r.1[k]?=some (k,u)/\liveM.testBit u=true /\
   listGetN r.2.2 k=hiC nv u) /\
  (∀j < r.2.1.length,r.2.1[j]?=some (r.1.length+j,listGetN r.2.2 (r.1.length+j))):=by
 have hi:∀m≤nv,let r:=splitLiveGo nv liveM 0 0 ((List.range m).map (hiC nv))
   r.2.1=[]/\r.1.length=r.2.2.length/\r.1.map Prod.snd=(List.range m).filter (λu=>liveM.testBit u) /\
   ∀k < r.1.length,∃u < m,r.1[k]?=some (k,u)/\liveM.testBit u=true/\listGetN r.2.2 k=hiC nv u:=by
  intro m;induction m with
  | zero=>exact λ_=>by simp[splitLiveGo]
  | succ m ih=>
   intro hm;obtain⟨g,l,f,q⟩:=ih (by omega);dsimp only at g l f q ⊢
   rw[List.range_succ,List.map_append,List.map_singleton,splitLiveGo_append]
   set r:=splitLiveGo nv liveM 0 0 ((List.range m).map (hiC nv))
   simp only[List.length_map,List.length_range,Nat.zero_add,List.filter_append,List.filter_cons,List.filter_nil,splitLiveGo]
   cases t:liveM.testBit m
   ·exact⟨by simp[g],by simp[l],by simp[f],λk hk=>let⟨u,a,b,c,d⟩:=q k (by simpa[t]using hk);⟨u,by omega,by simpa[t]using b,c,by simpa[t]using d⟩⟩
   ·simp only[ite_true,hm,g,List.append_nil,List.length_append,List.length_singleton,List.map_append,List.map_singleton,f]
    refine⟨trivial,by omega,trivial,λk hk=> ?_⟩
    by_cases c:k<r.1.length
    ·obtain⟨u,a,b,c',d⟩:=q k c;exact⟨u,by omega,by rwa[List.getElem?_append_left c],c',by rwa[listGetN_append_left (by omega)]⟩
    ·have e:k=r.1.length:=by omega
     subst e;exact⟨m,by omega,by rw[List.getElem?_append_right (Nat.le_refl _),Nat.sub_self];simp[l],t,by rw[listGetN_append_right (by omega),show _-_=0 by omega];rfl⟩
 have hg:∀b i,nv<=b->∀l,let r:=splitLiveGo nv liveM b i l
   r.1=[]/\r.2.1.length=r.2.2.length/\∀j < r.2.1.length,r.2.1[j]?=some (i+j,listGetN r.2.2 j):=by
  intro b i hb l;induction l generalizing b i with
  | nil=>simp[splitLiveGo]
  | cons x xs ih=>
   simp only[splitLiveGo];cases t:liveM.testBit b
   ·simpa[t]using ih (b+1) i (by omega)
   ·simp only[ite_true,show ¬(b+1<=nv) by omega,ite_false]
    obtain⟨a,l',q⟩:=ih (b+1) (i+1) (by omega)
    refine⟨a,by simp[l'],λj hj=> ?_⟩
    cases j with| zero=>simp[listGetN]| succ k=>simpa[listGetN,Nat.add_assoc,Nat.add_comm 1]using q k (by simpa using hj)
 obtain⟨e,he,_⟩:=decodeBank_prefix gates ((List.range nv).map (hiC nv))
 dsimp;rw[he,splitLiveGo_append];simp[List.length_map,List.length_range,Nat.zero_add]
 obtain⟨g1,l1,f1,q1⟩:=hi nv (Nat.le_refl nv);set r:=splitLiveGo nv liveM 0 0 ((List.range nv).map (hiC nv))
 obtain⟨i2,l2,q2⟩:=hg nv r.2.2.length (Nat.le_refl nv) e;rw[g1,i2];simp[List.append_nil,List.nil_append,List.length_append]
 refine⟨by
  omega,f1,λk hk=>let⟨u,a,b,c,d⟩:=q1 k hk;⟨u,a,b,c,by rwa[listGetN_append_left (by omega)]⟩,
  λj hj=>by rw[listGetN_append_right (by omega),show r.1.length+j-r.2.2.length=j by omega,l1];exact q2 j hj⟩
private lemma orGateDiffsRaw_spec {β:Type} {nv u ef:Nat} (hnv:nv<=12) (hu:u<nv)
  (hef:ValidWord nv ef) (gts:List (Nat×Nat)) (any2:Nat) (ha2:ValidWord nv any2) (c:Nat->β) :
  ∃res,orGateDiffsRaw nv u ef gts any2 c=c res/\ValidWord nv res /\
   ∀r:RowNv nv,res.testBit r.1 =
    (any2.testBit r.1||(ef.testBit r.1&&gts.any (λp=>p.2.testBit r.1 !=p.2.testBit (r.1^^^(1<<<u))))):=by
 induction gts generalizing any2 c with
 | nil=>exact⟨any2,rfl,ha2,λ_=>by simp⟩
 | cons p rest ih=>
  simp[orGateDiffsRaw,forceN_eq];obtain⟨_,hflb⟩:=flipURaw_spec (w:=p.2) hnv hu
  obtain⟨res,h1,h2,h3⟩:=ih _ (valid_lor ha2 (valid_land_r hef)) c
  exact⟨res,h1,h2,λr=>by rw[h3 r];simp[testBit_lor',testBit_land',testBit_xor',hflb r,List.any_cons];grind⟩
private lemma two_le_countP {α:Type} {l:List α} {P:α->Bool} {i j:Nat}
  (hi:i<l.length) (hj:j<l.length) (hne:i≠j) (h1:P l[i]=true) (h2:P l[j]=true) :
  2<=l.countP P:=by
 induction l generalizing i j with
 | nil=>simp at hi
 | cons x xs ih=>
  have pos {k} (hk:k<xs.length) (hp:P xs[k]=true):=List.countP_pos_iff.mpr ⟨_,List.getElem_mem hk,hp⟩
  cases i<;>cases j
  ·omega
  ·simp only[List.getElem_cons_zero,List.getElem_cons_succ]at h1 h2;have:=pos (by simpa using hj) h2;simp only[List.countP_cons,h1,ite_true];omega
  ·simp only[List.getElem_cons_zero,List.getElem_cons_succ]at h1 h2;have:=pos (by simpa using hi) h1;simp only[List.countP_cons,h2,ite_true];omega
  ·have:=ih (by simpa using hi) (by simpa using hj) (by omega) h1 h2;simp[List.countP_cons];omega
private lemma gateDiffsRaw_spec {β:Type} {nv u ef:Nat} (hnv:nv<=12) (hu:u<nv)
  (hef:ValidWord nv ef) (gts:List (Nat×Nat)) (any1 any2:Nat) (ds:List (Nat×Nat))
  (ha1:ValidWord nv any1) (c:Bool->Nat->List (Nat×Nat)->β) :
  let D (r:Nat) (p:Nat×Nat):=p.2.testBit r !=p.2.testBit (r^^^(1<<<u))
  ∃res1 res2 resDs,
   gateDiffsRaw nv u ef gts any1 any2 ds c=c (Nat.beq res1 ef) res2 resDs/\ValidWord nv res1 /\
   resDs=(gts.map (λp=>(p.1,Nat.land (Nat.xor p.2 (flipURaw nv u p.2)) ef))).reverse++ds /\
   (∀r:RowNv nv,res1.testBit r.1=(any1.testBit r.1||(ef.testBit r.1&&gts.any (D r.1)))) /\
   (∀r:RowNv nv,any2.testBit r.1=true\/(ef.testBit r.1=true/\2<=(if any1.testBit r.1 then 1 else 0)+gts.countP (D r.1))->res2.testBit r.1=true):=by
 dsimp;induction gts generalizing any1 any2 ds c with
 | nil=>exact⟨any1,any2,ds,rfl,ha1,by simp,λ_=>by simp,λ_ h=>h.elim id λ⟨_,h⟩=>by split_ifs at h<;>simp at h⟩
 | cons p rest ih=>
  simp only[gateDiffsRaw,forceN_eq];obtain⟨_,hflb⟩:=flipURaw_spec (w:=p.2) hnv hu
  let d:=Nat.land (Nat.xor p.2 (flipURaw nv u p.2)) ef
  obtain⟨r1,r2,rD,hc,hv,hd,h1,h2⟩:=ih (Nat.lor any1 d) (Nat.lor any2 (Nat.land any1 d)) ((p.1,d)::ds) (valid_lor ha1 (valid_land_r hef)) c
  refine⟨r1,r2,rD,hc,hv,by simp[hd,d,List.reverse_cons,List.append_assoc],
   λr=>by rw[h1 r];simp[d,testBit_lor',testBit_land',testBit_xor',hflb r,List.any_cons];grind,λr hr=>h2 r ?_⟩
  simp only[d,testBit_lor',testBit_land',testBit_xor',hflb r,List.countP_cons]at hr ⊢
  rcases hr with h2'|⟨hef1,hcnt⟩;· exact Or.inl (by simp[h2'])
  ·generalize rest.countP (λp=>p.2.testBit r.1 !=p.2.testBit (r.1^^^(1<<<u)))=rc at hcnt ⊢
   cases hb1:any1.testBit r.1<;>cases hbp:p.2.testBit r.1<;>cases hbq:p.2.testBit (r.1^^^(1<<<u))<;>simp[hb1,hef1,hbp,hbq]at hcnt ⊢<;>(right;omega)
@[local simp] private lemma mkGateCRaw_spec {β:Type} (uniq:Nat) (ds accP:List (Nat×Nat)) (accV:List Nat)
  (c:List (Nat×Nat)->List Nat->β) :
  mkGateCRaw uniq ds accP accV c=c ((ds.map (λp=>(p.1,Nat.land p.2 uniq))).reverse++accP) ((ds.map (λp=>Nat.land p.2 uniq)).reverse++accV):=by
 induction ds generalizing accP accV c with| nil=>simp[mkGateCRaw]| cons p rest ih=>simp[mkGateCRaw,ih,List.append_assoc]
@[local simp] private lemma zipOrRaw_spec {β:Type} (a b:List Nat) (c:List Nat->β) :
  zipOrRaw a b c=c (List.zipWith Nat.lor a b):=by
 induction a generalizing b c with| nil=>simp[zipOrRaw]| cons x xs ih=>cases b<;>simp[zipOrRaw,ih]
@[local simp] private lemma appRaw_spec {β:Type} (a b:List Nat) (c:List Nat->β) :
  appRaw a b c=c (a++b):=by
 induction a generalizing c with| nil=>simp[appRaw]| cons x xs ih=>simp[appRaw,ih]
private lemma findPair_mem {key:Nat} {l:List (Nat×Nat)}:findPair key l=0\/(key,findPair key l)∈l:=by
 induction l with| nil=>exact Or.inl rfl| cons p rest ih=>simp only[findPair];by_cases hk:p.1=key;subst hk;simp;simp only[beq_false_of_ne hk,Bool.cond_false];exact ih.imp id (List.mem_cons_of_mem _)
private lemma findDead_mem {u:Nat} {deadUs:List (Nat×List (Nat×Nat))}:findDead u deadUs=[]\/(u,findDead u deadUs)∈deadUs:=by
 induction deadUs with| nil=>exact Or.inl rfl| cons p rest ih=>simp only[findDead];by_cases hk:p.1=u;subst hk;simp;simp only[beq_false_of_ne hk,Bool.cond_false];exact ih.imp id (List.mem_cons_of_mem _)
private lemma findInpLive_mem {u idx:Nat} {inps:List (Nat×Nat)}
  (hnd:(inps.map Prod.snd).Nodup) (hm:(idx,u)∈inps):findInpLive u inps=idx:=by
 induction inps with
 | nil=>simp at hm
 | cons p rest ih=>
  simp only[List.map_cons,List.nodup_cons,List.mem_cons]at hnd hm;simp only[findInpLive]
  rcases hm with rfl|htl;· simp
  ·rw[beq_false_of_ne λe=>hnd.1 (List.mem_map.mpr ⟨_,htl,e.symm⟩),Bool.cond_false];exact ih hnd.2 htl
theorem buildCoordsRaw_sound {β:Type} {nv liveM goal:Nat} {efFn:Nat->Nat}
  {gates:List (Nat×Nat×Nat)} (hnv:nv<=12) (hef:EfSpec nv goal efFn)
  (k:Bool->List Nat->List (Nat×List (Nat×Nat))->β) :
  let bank:=decodeBank gates ((List.range nv).map (hiC nv))
  let r:=splitLiveGo nv liveM 0 0 bank
  let inps:=r.1;let gts:=r.2.1;let ws:=r.2.2
  ∃ok caList deadUs,
   buildCoordsRaw nv liveM efFn gts k=k ok caList deadUs /\
   (ok=false->∀cap,ImpossibleNv nv goal cap ws.toFinset) /\
   (ok=true ->
    caList.length=ws.length /\
    (∀idx < ws.length,IsCritIdxAll nv goal ws idx (listGetN caList idx)) /\
    (∀u < nv,liveM.testBit u=true ->
     let t:=findInpLive u inps
     t<ws.length/\IsCritIdxU nv goal ws u t (listGetN caList t)) /\
    (∀u cus,(u,cus)∈deadUs ->
     u<nv/\∀gIdx cu,(gIdx,cu)∈cus->IsCritIdxU nv goal ws u gIdx cu)):=by
 obtain⟨hl,hf,hi,hg⟩:=@splitLiveGo_bank_spec nv liveM gates
 dsimp only at hl hf hi hg ⊢
 set r:=splitLiveGo nv liveM 0 0 (decodeBank gates ((List.range nv).map (hiC nv)))
 set s:=r.1;set g:=r.2.1;set w:=r.2.2;let F m:=(List.range m).filter (λu=>liveM.testBit u)
 let D u x (p:Nat×Nat):=p.2.testBit x !=p.2.testBit (x^^^(1<<<u))
 let U:=IsCritIdxU nv goal w;let A:=IsCritIdxAll nv goal w
 let G (l:List Nat):=l.length=g.length/\∀j < g.length,A (s.length+j) (listGetN l j)
 let O (d:List (Nat×List (Nat×Nat))):=∀u q,(u,q)∈d->u<nv/\∀i c,(i,c)∈q->U u i c
 let I m (l:List Nat):=l.length=(F nv).length-(F m).length /\
  ∀t,(F m).length<=t->t<s.length->∃u < nv,s[t]?=some (t,u)/\U u t (listGetN l (t-(F m).length))
 have sl:s.length=(F nv).length:=by simpa[F]using congrArg List.length hf
 have fi {i u} m:=@findInpLive_mem u i _ (by rw[hf];exact List.Nodup.filter _ List.nodup_range) m
 have ge j (h:j<g.length):=Option.some.inj (by simpa[List.getElem?_eq_getElem h]using hg j h)
 have hh {a b} (p:a<nv) (q:b<nv) (x:RowNv nv) :
   ((hiC nv a).testBit x.1≠(hiC nv a).testBit (x.1^^^(1<<<b)))↔a=b:=by
  rw[hiC_bits_row hnv p x,hiC_bits_row hnv p ⟨_,xor_two_pow_lt q x.2⟩]
  simp[Nat.shiftLeft_eq,Nat.testBit_xor,Nat.testBit_two_pow];by_cases h:a=b<;>simp[h,Ne.symm]
 have dn {u j} (p:u<nv) (l:liveM.testBit u=false) (q:j<s.length) (x:RowNv nv) :
   (listGetN w j).testBit x.1=(listGetN w j).testBit (x.1^^^(1<<<u)):=by
  obtain⟨_,b,_,t,e⟩:=hi j q;rw[e];exact by_contra λd=>by have:=(hh b p x).mp d;subst this;simp[l]at t
 have ng {u x j} (o:g.any (D u x)=false) (q:j<w.length) (e:¬(j<s.length)):=
  by_contra λd=>Bool.noConfusion (o.symm.trans (List.any_eq_true.mpr
   ⟨_,List.mem_of_getElem? (by simpa[show s.length+(j-s.length)=j by omega]using hg (j-s.length) (by omega)),bne_iff_ne.mpr d⟩))
 have lp:∀m≤nv,∀i a d (c:Bool->List Nat->List Nat->List (Nat×List (Nat×Nat))->β),
   G a->O d->I m i ->
   ∃b x y z,buildCoordsRaw.loopU nv liveM efFn g m i a d c=c b x y z /\
    (b=false->∀n,ImpossibleNv nv goal n w.toFinset)/\(b=true->I 0 x/\G y/\O z):=λm=>by
  induction m with
  | zero=>exact λ_ _ _ _ _ a d i=>⟨true,_,_,_,rfl,λh=>Bool.noConfusion h,λ_=>⟨i,a,d⟩⟩
  | succ u ih=>
   intro hm i a d c ga od ic;have hu:u<nv:=(by omega);obtain⟨ev,eb⟩:=hef u hu
   simp only[buildCoordsRaw.loopU,bit_land1_eq];cases lv:liveM.testBit u
   ·simp only[Bool.cond_false]
    obtain⟨x1,x2,xD,gd,v1,ds,b1,b2⟩:=gateDiffsRaw_spec hnv hu ev g 0 0 [] (Nat.two_pow_pos _) _
    rw[gd];cases ok:Nat.beq x1 (efFn u)
    ·refine⟨false,[],[],[],rfl,λ_ _ _ _ ls=> ?_,λh=>by cases h⟩
     obtain⟨x,hx⟩:∃x,x1.testBit x≠(efFn u).testBit x:=by_contra λa=>by have:=Nat.eq_of_testBit_eq λr=>by_contra λh=>a ⟨r,h⟩;simp[this]at ok
     have lt:x<2^nv:=by_contra λh=>hx ((testBit_eq_false_of_lt_pow v1 (Nat.le_of_not_lt h)).trans (testBit_eq_false_of_lt_pow ev (Nat.le_of_not_lt h)).symm)
     let y:RowNv nv:=⟨x,lt⟩
     have g0:(efFn u).testBit x=true/\g.any (D u x)=false:=by have hb:x1.testBit x=((efFn u).testBit x&&g.any (D u x)):=(by simpa using b1 y);revert hx hb;cases(efFn u).testBit x<;>cases g.any (D u x)<;>simp
     obtain⟨v,hv,vd⟩:=liveNv_row_difference ls (r:=y) (s:=⟨_,xor_two_pow_lt hu lt⟩) (bne_iff_ne.mp (by rw[<-eb y,g0.1]))
     obtain⟨j,hj,rfl⟩:=List.getElem_of_mem (List.mem_toFinset.mp hv);rw[<-listGetN_getElem hj]at vd
     exact if e:j<s.length then vd (dn hu lv e y)else vd (ng g0.2 hj e)
    ·simp only[Bool.cond_true,forceN_eq,mkGateCRaw_spec,zipOrRaw_spec,List.append_nil]
     let q:=Nat.xor (efFn u) x2;let f x:=Nat.land (Nat.land (Nat.xor x (flipURaw nv u x)) (efFn u)) q
     have lu:(F (u+1)).length=(F u).length:=by simp[F,List.range_succ,lv]
     have rv {α} (h:Nat×Nat->α):(xD.map h).reverse=g.map (λp=>h (p.1,Nat.land (Nat.xor p.2 (flipURaw nv u p.2)) (efFn u))):=by simp[ds,List.map_map,Function.comp_def]
     have hc j (hj:j<g.length):U u (s.length+j) (f (g[j]'hj).2):=by
      have g2:=congrArg Prod.snd (ge j hj);dsimp at g2;obtain⟨_,fl⟩:=flipURaw_spec (w:=(g[j]'hj).2) hnv hu
      refine⟨by omega,valid_land_l (valid_land_r ev),λx hx=> ?_⟩
      simp only[f,testBit_land',testBit_xor',fl x,Bool.and_eq_true,q]at hx;rcases hx with ⟨⟨df,e1⟩,uq⟩
      have f2:x2.testBit x.1=false:=by revert uq;cases x2.testBit x.1<;>simp[e1]
      refine⟨bne_iff_ne.mp (eb x▸e1),g2▸bne_iff_ne.mp df,λj' hj' ne=> ?_⟩
      by_cases e:j'<s.length;· exact dn hu lv e x
      have gl:j'-s.length<g.length:=by omega
      have g2':=congrArg Prod.snd (ge _ gl);simp only[show s.length+(j'-s.length)=j' by omega]at g2'
      exact by_contra λd'=>Bool.noConfusion ((b2 x (Or.inr ⟨e1,by have c2:=@two_le_countP _ _ (D u x.1) _ _ hj gl (by omega) df (bne_iff_ne.mpr (g2'.symm▸d'));dsimp[D]at c2;simp[c2]⟩)).symm.trans f2)
     refine ih (by omega) i _ ((u,_)::d) c
      ⟨by rw[List.length_zipWith,rv,List.length_map,ga.1,Nat.min_self],λj hj=> ?_⟩ (λv z m=> ?_)
      ⟨by omega,λt h1 h2=>by simpa[lu]using ic.2 t (by omega) h2⟩
     ·rw[rv,listGetN_getElem (by simp[ga.1,hj]),List.getElem_zipWith,List.getElem_map,<-listGetN_getElem (by omega:j<a.length)]
      have ha:=ga.2 j hj;have hb:=isCritIdxU_to_all hu (hc j hj)
      exact⟨ha.1,valid_lor ha.2.1 hb.2.1,λx hx=>by rw[testBit_lor',Bool.or_eq_true]at hx;exact hx.elim (ha.2.2 x) (hb.2.2 x)⟩
     ·exact(List.mem_cons.mp m).elim (λe=>by
       rcases Prod.mk.inj e with ⟨rfl,rfl⟩;refine⟨hu,λj' c' m'=> ?_⟩
       rw[rv]at m';obtain⟨p,mp,ep⟩:=List.mem_map.mp m';obtain⟨j,hj,rfl⟩:=List.getElem_of_mem mp;rcases Prod.mk.inj ep with ⟨rfl,rfl⟩
       rw[congrArg Prod.fst (ge j hj)];exact hc j hj) (od v z)
   ·have sf:F nv=F u++u::((List.range (nv-(u+1))).map (u+1+·)).filter (λx=>liveM.testBit x):=by
     dsimp[F];rw[show nv=u+1+(nv-(u+1)) by omega,List.range_add,List.filter_append,List.range_succ,List.filter_append,List.filter_cons,List.filter_nil,lv];simp
    have:(F u).length<(F nv).length:=by have:=congrArg List.length sf;simp at this;omega
    simp only[Bool.cond_true];obtain⟨a2,o,v2,b2⟩:=orGateDiffsRaw_spec hnv hu ev g 0 (Nat.two_pow_pos _) _
    rw[o,forceN_eq];set p:=(F u).length
    have lu:(F (u+1)).length=p+1:=by simp[F,List.range_succ,lv,p]
    have⟨hp,wp⟩:s[p]?=some (p,u)/\listGetN w p=hiC nv u:=by
     obtain⟨v,_,h0,_,hw⟩:=hi p (by omega);have h1:(F nv)[p]?=some u:=by rw[sf];simp[p]
     dsimp only[F]at h1;rw[<-hf,List.getElem?_map,h0]at h1;simp at h1;subst h1;exact⟨h0,hw⟩
    have cu:U u p (Nat.xor (efFn u) a2):=⟨by
     omega,valid_xor ev v2,λx hx=>by
     rw[testBit_xor',b2 x,Nat.zero_testBit,Bool.false_or]at hx
     have g0:(efFn u).testBit x.1=true/\g.any (D u x.1)=false:=by revert hx;cases(efFn u).testBit x.1<;>cases g.any (D u x.1)<;>simp
     refine⟨bne_iff_ne.mp (eb x▸g0.1),wp.symm▸(hh hu hu x).mpr rfl,λj hj ne=> ?_⟩
     by_cases e:j<s.length;· obtain⟨_,b,h0,_,hw⟩:=hi j e;rw[hw];exact by_contra λd=>by have:=(hh b hu x).mp d;subst this;exact ne ((fi (List.mem_of_getElem? h0)).symm.trans (fi (List.mem_of_getElem? hp)))
     ·exact ng g0.2 hj e⟩
    refine ih (by omega) (_::i) a d c ga od ⟨by simp[ic.1];omega,λt h1 h2=> ?_⟩
    by_cases e:t=p;· subst e;exact⟨u,hu,hp,by simpa[p,listGetN]using cu⟩
    ·obtain⟨v,b,h0,z⟩:=ic.2 t (by omega) h2;exact⟨v,b,h0,by simpa[p,show t-p=(t-(F (u+1)).length)+1 by omega,listGetN]using z⟩
 obtain⟨b,x,y,z,cl,fl,tr⟩:=lp nv (Nat.le_refl nv) [] (List.replicate g.length 0) [] _
  ⟨List.length_replicate,λj hj=>by rw[listGetN_getElem (by simpa using hj),List.getElem_replicate];exact⟨by omega,Nat.two_pow_pos _,λ_ h=>by simp at h⟩⟩
  (λ_ _ m=>by simp at m) ⟨by simp,λ_ _ _=>by omega⟩
 unfold buildCoordsRaw;rw[cl];cases b
 ·exact⟨false,[],[],rfl,λ_=>fl rfl,λh=>by cases h⟩
 ·simp only[Bool.cond_true,appRaw_spec];obtain⟨⟨lx,cx⟩,⟨ly,cy⟩,cd⟩:=tr rfl
  have lx':x.length=s.length:=by simpa[F,sl]using lx
  refine⟨true,x++y,z,rfl,λh=>Bool.noConfusion h,λ_=>⟨by simp[lx',ly,hl],λi h=> ?_,λu hu lv=> ?_,cd⟩⟩
  ·by_cases e:i<s.length;· rw[listGetN_append_left (by omega)];obtain⟨u,b,_,c⟩:=cx i (Nat.zero_le _) e;exact isCritIdxU_to_all b (by simpa[F]using c)
   ·rw[listGetN_append_right (by omega),lx'];simpa[show s.length+(i-s.length)=i by omega]using cy (i-s.length) (by omega)
  ·obtain⟨⟨i,v⟩,m,e⟩:=List.mem_map.mp (show u∈s.map Prod.snd from hf.symm▸List.mem_filter.mpr ⟨List.mem_range.mpr hu,lv⟩)
   dsimp at e;subst e;obtain⟨j,hj,he⟩:=List.getElem_of_mem m
   obtain⟨v2,_,h1,c⟩:=cx j (Nat.zero_le _) hj;rw[List.getElem?_eq_getElem hj,he]at h1;cases h1
   rw[fi m,listGetN_append_left (by omega)];exact⟨by omega,by simpa[F]using c⟩
def GoodCadj(nv goal:Nat)(ws:List Nat)(cadj:Nat):Prop:=
 ∀a b,a<16->b<16->bitTest (getCadj cadj a) b=true ->
  a<ws.length/\b<ws.length/\a≠b /\
  ∀A f,signedOrderLawOnNv nv A ws.toFinset goal f ->
   listGetN ws a∈A->listGetN ws b∈A->f (listGetN ws a)≠f (listGetN ws b)
private noncomputable def zipICWSGo {β:Type} (caL:List Nat) (i tag:Nat) (wsL:List Nat)
  (k:List (Nat×Nat×Nat)->β):β:=
 @List.rec Nat (λ_=>Nat->Nat->List Nat->(List (Nat×Nat×Nat)->β)->β)
  (λ_ _ _ c=>c [])
  (λca _ ih i' tag' ws c=>
   match ws with
   | []=>c []
   | w::wR=>
    forceN (Nat.add i' 1) λi1=>
    forceN (Nat.land (Nat.add tag' 2654435761) 0xffffffff) λt1=>
    cond (Nat.beq ca 0) (ih i1 t1 wR c)
     (forceN (Nat.lor (Nat.shiftLeft ca 32) t1) λcas=>
      forceN (Nat.lor (Nat.shiftLeft w 32) (Nat.xor t1 0x5bd1e995)) λws'=>
      ih i1 t1 wR λrest=>c ((i',cas,ws')::rest)))
  caL i tag wsL k
noncomputable def zipICWS{β:Type}(caL wsL:List Nat)(tag0:Nat)(k:List (Nat×Nat×Nat)->β):β:=
 zipICWSGo caL 0 tag0 wsL k
noncomputable def loopBS(caS waS:Nat)(l:List (Nat×Nat×Nat))(iA:Nat)(tag0 cadj:Nat):Nat:=
 @List.rec (Nat×Nat×Nat) (λ_=>Nat->Nat->Nat)
  (λ_ c=>c)
  (λp _ ih tag c=>
   let j:=p.1
   forceN (Nat.land (Nat.add tag 1013904223) 0xffffffff) λt1=>
   forceN (Nat.xor (Nat.land caS p.2.1) t1) λm=>
   cond (isZeroS m) (ih t1 c)
    (cond (twoPatS m waS p.2.2 (Nat.xor t1 0x9e3779b9))
     (forceN (Nat.lor c (Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul iA 16) j))
       (Nat.shiftLeft 1 (Nat.add (Nat.mul j 16) iA)))) λc'=>
      ih t1 c')
     (ih t1 c)))
  l tag0 cadj
private noncomputable def buildCadjSGo (icw:List (Nat×Nat×Nat)) (tag0 cadj:Nat):Nat:=
 @List.rec (Nat×Nat×Nat) (λ_=>Nat->Nat->Nat)
  (λ_ c=>c)
  (λp rest ih tag c=>
   forceN (Nat.land (Nat.add tag 2246822519) 0xffffffff) λt1=>
   forceN (loopBS p.2.1 p.2.2 rest p.1 t1 c) λc'=>
   ih t1 c')
  icw tag0 cadj
noncomputable def buildCadjS(icw:List (Nat×Nat×Nat))(tag0:Nat):Nat:=
 buildCadjSGo icw tag0 0
def IcwOK(caList ws:List Nat)(icw:List (Nat×Nat×Nat)):Prop:=
 (∀p∈icw,p.1<ws.length/\unS p.2.1=listGetN caList p.1/\unS p.2.2=listGetN ws p.1) /\
 icw.Pairwise (·.1<·.1)
theorem zipICWS_spec {β:Type} {caList ws:List Nat} (hlen:caList.length=ws.length)
  (tag0:Nat) (k:List (Nat×Nat×Nat)->β) :
  ∃icw,zipICWS caList ws tag0 k=k icw/\IcwOK caList ws icw:=by
 have go:∀x i tg y (c:List (Nat×Nat×Nat)->β),x=caList.drop i->y=ws.drop i ->
   ∃l,zipICWSGo x i tg y c=c l/\(∀p∈l,i<=p.1)/\IcwOK caList ws l:=λx=>by
  induction x with
  | nil=>exact λ_ _ _ _ _ _=>⟨[],rfl,by simp,by simp,.nil⟩
  | cons _ _ ih=>
   intro i tg y c hx hy;cases y with
   | nil=>have:=congrArg List.length hx;have:=congrArg List.length hy;simp at *;omega
   | cons _ _=>
    obtain⟨h1,rfl,rfl⟩:=drop_cons_iff hx.symm;obtain⟨h2,rfl,rfl⟩:=drop_cons_iff hy.symm
    unfold zipICWSGo;dsimp only;rw[forceN_eq,forceN_eq]
    set t1:=Nat.land (Nat.add tg 2654435761) 0xffffffff;have ht1:=land_ff32_lt (Nat.add tg 2654435761)
    cases Nat.beq caList[i] 0
    ·rw[forceN_eq,forceN_eq]
     obtain⟨l,e,hge,hm,hp⟩:=ih (i+1) t1 _ _ rfl rfl
     refine⟨_::l,e,λq hq=>(List.mem_cons.mp hq).elim (·▸Nat.le_refl _) λh=>Nat.le_of_succ_le (hge q h),
      λq hq=>(List.mem_cons.mp hq).elim (λh=>h▸⟨h2,by rw[unS_lor_shl ht1,listGetN_getElem h1],by rw[unS_lor_shl (xor_lt32 ht1 (by decide)),listGetN_getElem h2]⟩) (hm q),
      List.pairwise_cons.mpr ⟨λb hb=>hge b hb,hp⟩⟩
    ·obtain⟨l,e,hge,ok⟩:=ih (i+1) t1 _ c rfl rfl
     exact⟨l,e,λq hq=>Nat.le_of_succ_le (hge q hq),ok⟩
 obtain⟨l,e,_,ok⟩:=go caList 0 tag0 ws k rfl rfl;exact⟨l,e,ok⟩
theorem buildCadjS_sound {nv goal:Nat} {caList ws:List Nat} {icw:List (Nat×Nat×Nat)} {tag0:Nat}
  (hws16:ws.length<=16)
  (hcrit:∀idx < ws.length,IsCritIdxAll nv goal ws idx (listGetN caList idx))
  (hicw:IcwOK caList ws icw) :
  GoodCadj nv goal ws (buildCadjS icw tag0):=by
 let c:=listGetN caList;let w:=listGetN ws;let G:=GoodCadj nv goal ws
 have hp i j (p:i<ws.length) (q:j<ws.length) (n:i≠j)
   (t:twoPatRaw (Nat.land (c i) (c j)) (w i) (w j)=true)
   A f (l:signedOrderLawOnNv nv A ws.toFinset goal f) (a:w i∈A) (b:w j∈A):f (w i)≠f (w j):=by
  obtain⟨r,s,m1,m2,d⟩:=twoPatRaw_sound (valid_land_l (hcrit i p).2.1) t;simp at m1 m2
  exact l.1 a b ((isCritIdxAll_to_onlyDiff (hcrit i p) m1.1).2 j q n.symm).symm
   (isCritIdxAll_to_onlyDiff (hcrit i p) m1.1).1.choose_spec (isCritIdxAll_to_onlyDiff (hcrit j q) m1.2).1.choose_spec
   (isCritIdxAll_to_onlyDiff (hcrit i p) m2.1).1.choose_spec (isCritIdxAll_to_onlyDiff (hcrit j q) m2.2).1.choose_spec d
 have lb i caS waS (hi:i<ws.length) (hca:unS caS=c i) (hwa:unS waS=w i) :
   ∀l tg z,(∀q∈l,i<q.1/\q.1<ws.length/\unS q.2.1=c q.1/\unS q.2.2=w q.1)->G z ->
   G (loopBS caS waS l i tg z):=λl=>by
  induction l with| nil=>exact λ_ _ _ g=>g| cons q _ ih=>
   intro tg z hl g;obtain⟨ilt,hq,hcq,hwq⟩:=hl q (by simp)
   have hl' r hr:=hl r (List.mem_cons_of_mem _ hr);unfold loopBS;dsimp;rw[forceN_eq,forceN_eq]
   set t1:=Nat.land (Nat.add tg 1013904223) 0xffffffff;have ht1:=land_ff32_lt (Nat.add tg 1013904223)
   cases isZeroS (Nat.xor (Nat.land caS q.2.1) t1);swap;exact ih t1 z hl' g
   cases tp:twoPatS (Nat.xor (Nat.land caS q.2.1) t1) waS q.2.2 (Nat.xor t1 0x9e3779b9);· exact ih t1 z hl' g
   rw[Bool.cond_true,forceN_eq];rw[twoPatS_eq (xor_lt32 ht1 (by decide)),unS_xor_tag ht1,unS_land,hca,hwa,hcq,hwq]at tp
   refine ih t1 _ hl' λa d ha hd e=> ?_
   rw[bitTest_getCadj hd]at e;simp[shiftLeft_one_eq]at e
   rcases e with e|e|e
   ·exact g a d ha hd (by rwa[bitTest_getCadj hd])
   ·rcases(show a=i/\d=q.1 by omega)with ⟨rfl,rfl⟩;exact⟨hi,hq,by omega,hp a q.1 hi hq (by omega) tp⟩
   ·rcases(show a=q.1/\d=i by omega)with ⟨rfl,rfl⟩;exact⟨hq,hi,by omega,λA f l u v=>(hp d q.1 hi hq (by omega) tp A f l v u).symm⟩
 have la:∀l tg z,IcwOK caList ws l->G z->G (buildCadjSGo l tg z):=λl=>by
  induction l with| nil=>exact λ_ _ _ g=>g| cons p rest ih=>
   intro tg z ⟨hm,hpw⟩ g;obtain⟨hi,hca,hwa⟩:=hm p (by simp);obtain⟨hlt,hpw'⟩:=List.pairwise_cons.mp hpw
   have hm' q hq:=hm q (List.mem_cons_of_mem _ hq);unfold buildCadjSGo;dsimp;rw[forceN_eq,forceN_eq]
   exact ih _ _ ⟨hm',hpw'⟩ (lb p.1 p.2.1 p.2.2 hi hca hwa rest _ z (λq hq=>⟨hlt q hq,hm' q hq⟩) g)
 exact la icw tag0 0 hicw λ_ _ _ hb e=>by simp[bitTest_getCadj hb]at e
def GoodReqs(nv goal:Nat)(ws:List Nat)(reqs:List (Nat×Nat×Nat)):Prop:=
 ∀r∈reqs,
  r.1<ws.length/\r.2.1<ws.length/\r.2.2<ws.length/\r.1≠r.2.1 /\
  ∀A f,signedOrderLawOnNv nv A ws.toFinset goal f ->
   listGetN ws r.1∈A->listGetN ws r.2.1∈A->listGetN ws r.2.2∈A ->
   f (listGetN ws r.1)=f (listGetN ws r.2.1)->f (listGetN ws r.2.2)<=f (listGetN ws r.1)
private lemma req_law_of_rows {nv goal u v w t cut cv cw:Nat} {ws:List Nat}
  (hu:u<nv) (hw:w<ws.length) (hvw:v≠w)
  (hcut:IsCritIdxU nv goal ws u t cut) (hcv:IsCritIdxAll nv goal ws v cv) (hcw:IsCritIdxAll nv goal ws w cw)
  {p1 p2:RowNv nv} (hc1:cut.testBit p1.1=true) (hc2:cut.testBit p2.1=true)
  (hv1:cv.testBit p1.1=true) (hv2:cv.testBit p2.1=true)
  (hw1:cw.testBit (p1.1^^^(1<<<u))=true) (hw2:cw.testBit (p2.1^^^(1<<<u))=true)
  (hdiff:(listGetN ws v).testBit p1.1≠(listGetN ws v).testBit p2.1 \/
    (listGetN ws w).testBit (p1.1^^^(1<<<u))≠(listGetN ws w).testBit (p2.1^^^(1<<<u))) :
  ∀A f,signedOrderLawOnNv nv A ws.toFinset goal f ->
   listGetN ws v∈A->listGetN ws w∈A->listGetN ws t∈A ->
   f (listGetN ws v)=f (listGetN ws w)->f (listGetN ws t)<=f (listGetN ws v):=λ_ _ l a b c e=>
 l.2 a b c ((isCritIdxAll_to_onlyDiff hcv hv1).2 w hw hvw.symm).symm
  (isCritIdxAll_to_onlyDiff hcv hv1).1.choose_spec
  (onlyDiffNv_symm (isCritIdxAll_to_onlyDiff hcw (r:=⟨_,xor_two_pow_lt hu p1.2⟩) hw1).1.choose_spec) (let⟨g,s,o⟩:=hcut.2.2 p1 hc1;(crit_row_to_onlyDiff hu hcut.1 g s o).1)
  (isCritIdxAll_to_onlyDiff hcv hv2).1.choose_spec
  (onlyDiffNv_symm (isCritIdxAll_to_onlyDiff hcw (r:=⟨_,xor_two_pow_lt hu p2.2⟩) hw2).1.choose_spec) (let⟨g,s,o⟩:=hcut.2.2 p2 hc2;(crit_row_to_onlyDiff hu hcut.1 g s o).1) hdiff e
theorem verifyReqWits_sound {nv liveM goal:Nat} {inps:List (Nat×Nat)} {caList ws:List Nat}
  {deadUs:List (Nat×List (Nat×Nat))} {wits:List (Nat×Nat×Nat×Nat)}
  (hnv:nv<=12)
  (hcritAll:∀idx < ws.length,IsCritIdxAll nv goal ws idx (listGetN caList idx))
  (hcritInp:∀u < nv,liveM.testBit u=true ->
   let t:=findInpLive u inps
   t<ws.length/\IsCritIdxU nv goal ws u t (listGetN caList t))
  (hcritDead:∀u cus,(u,cus)∈deadUs ->
   u<nv/\∀gIdx cu,(gIdx,cu)∈cus->IsCritIdxU nv goal ws u gIdx cu) :
  GoodReqs nv goal ws (verifyReqWits nv liveM ws.length inps caList ws deadUs wits):=by
 let c:=listGetN caList;let g:=listGetN ws
 induction wits with
 | nil=>intro _ h;simp[verifyReqWits]at h
 | cons q _ ih=>
  rcases q with ⟨u,v,w,t⟩;intro r hr;simp only[verifyReqWits,forceN_eq]at hr
  cases hg:and (Nat.ble (Nat.add u 1) nv) (and (Nat.ble (Nat.add v 1) ws.length) (and (Nat.ble (Nat.add w 1) ws.length) (and (Nat.ble (Nat.add t 1) ws.length) (not (Nat.beq v w)))))
  ·rw[hg,Bool.cond_false]at hr;exact ih r hr
  ·rw[hg,Bool.cond_true]at hr;simp only[Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.add_eq]at hg
   obtain⟨hu,hv,hw,ht,n⟩:=hg;have hn:v≠w:=λe=>by simp[e]at n
   set d:=cond (Nat.beq (Nat.land (Nat.shiftRight liveM u) 1) 1) (cond (Nat.beq t (findInpLive u inps)) (c t) 0) (findPair t (findDead u deadUs))
   have hd:IsCritIdxU nv goal ws u t d:=by
    simp only[d,bit_land1_eq];cases lv:liveM.testBit u
    ·rcases @findDead_mem u deadUs with e|D;· rw[Bool.cond_false,e];exact isCritIdxU_zero (by omega)
     rcases @findPair_mem t (findDead u deadUs)with e|P;· rw[Bool.cond_false,e];exact isCritIdxU_zero (by omega)
     exact(hcritDead u _ D).2 t _ P
    ·cases e:Nat.beq t (findInpLive u inps);· exact isCritIdxU_zero (by omega)
     rw[Bool.cond_true,Bool.cond_true,Nat.eq_of_beq_eq_true e];exact(hcritInp u (by omega) lv).2
   cases m1:Nat.beq (Nat.land d (c v)) 0<;>rw[m1]at hr<;>try exact ih r hr
   cases m:Nat.beq (Nat.land (Nat.land d (c v)) (flipURaw nv u (c w))) 0<;>rw[m]at hr<;>try exact ih r hr
   cases tp:twoPatRaw (Nat.land (Nat.land d (c v)) (flipURaw nv u (c w))) (g v) (flipURaw nv u (g w))<;>rw[tp]at hr<;>try exact ih r hr
   refine(List.mem_cons.mp hr).elim (λe=> ?_) (ih r);subst e;dsimp only
   obtain⟨p,q,hp,hq,df⟩:=twoPatRaw_sound (valid_land_l (valid_land_l hd.2.1)) tp;simp at hp hq
   obtain⟨_,fc⟩:=flipURaw_spec (w:=c w) hnv (by omega:u<nv)
   obtain⟨_,fw⟩:=flipURaw_spec (w:=g w) hnv (by omega:u<nv)
   exact⟨by
    omega,by omega,by omega,hn,req_law_of_rows (by omega) (by omega) hn hd (hcritAll v (by omega)) (hcritAll w (by omega))
    hp.1.1 hq.1.1 hp.1.2 hq.1.2 (fc p▸hp.2) (fc q▸hq.2) (df.imp id λh2=>by rwa[fw p,fw q]at h2)⟩
noncomputable def scanLiveW (t v fm1 wv adjV:Nat) (l:List (Nat×Nat×Nat)) (tag0:Nat)
  (acc:List (Nat×Nat×Nat)):List (Nat×Nat×Nat):=
 @List.rec (Nat×Nat×Nat) (λ_=>Nat->List (Nat×Nat×Nat)->List (Nat×Nat×Nat)) (λ_ a=>a)
  (λp _ ih tag a=>
   let w:=p.1
   cond (or (Nat.beq w t) (bitTest adjV w)) (ih tag a)
    (forceN (Nat.land fm1 p.2.1) λr2=>
     cond (isZeroS r2) (ih tag a)
      (forceN (Nat.land (Nat.add tag 1013904223) 0xffffffff) λt1=>
       forceN (Nat.xor r2 t1) λm2=>
       cond (twoPatS m2 p.2.2 wv (Nat.xor t1 0x9e3779b9)) (ih t1 ((v,w,t)::a)) (ih t1 a))))
  l tag0 acc
noncomputable def scanLiveV (loSB hiSB:B16 Nat) (u t bitT cut cadj:Nat) (l:List (Nat×Nat×Nat))
  (restM0 tag0:Nat) (acc:List (Nat×Nat×Nat)):List (Nat×Nat×Nat):=
 @List.rec (Nat×Nat×Nat) (λ_=>Nat->Nat->List (Nat×Nat×Nat)->List (Nat×Nat×Nat)) (λ_ _ a=>a)
  (λp rest ih restM tag a=>
   let v:=p.1
   forceN (Nat.xor restM (Nat.shiftLeft 1 v)) λrestM'=>
   cond (or (Nat.beq v t) (Nat.beq restM' 0)) (ih restM' tag a)
    (forceN (getCadj cadj v) λadjV=>
     cond (Nat.beq (Nat.land restM' (Nat.xor 65535 (Nat.lor adjV bitT))) 0) (ih restM' tag a)
      (forceN (Nat.land cut p.2.1) λr1=>
       cond (isZeroS r1) (ih restM' tag a)
        (forceN (Nat.land (Nat.add tag 2246822519) 0xffffffff) λt1=>
         forceN (Nat.xor r1 t1) λm1=>
         forceN (flipUS loSB hiSB u m1 (Nat.xor t1 0x85ebca6b)) λfm1=>
         ih restM' t1 (scanLiveW t v fm1 p.2.2 adjV rest t1 a)))))
  l restM0 tag0 acc
noncomputable def findInIcw(key:Nat)(icw:List (Nat×Nat×Nat)):Nat:=
 @List.rec (Nat×Nat×Nat) (λ_=>Nat) 0 (λp _ ih=>cond (Nat.beq p.1 key) p.2.1 ih) icw
private noncomputable def buildLiveReqsLoop (loSB hiSB:B16 Nat) (nv cadj:Nat) (icw:List (Nat×Nat×Nat))
  (wsLen allM:Nat) (inps:List (Nat×Nat)) (tag0:Nat) (acc:List (Nat×Nat×Nat)):List (Nat×Nat×Nat):=
 @List.rec (Nat×Nat) (λ_=>Nat->List (Nat×Nat×Nat)->List (Nat×Nat×Nat)) (λ_ a=>a)
  (λp _ ih tag a=>
   let t:=p.1;let u:=p.2
   forceN (Nat.land (Nat.add tag 3266489917) 0xffffffff) λt1=>
   cond (and (Nat.ble (Nat.add u 1) nv) (Nat.ble (Nat.add t 1) wsLen))
    (forceN (findInIcw t icw) λcut=>
     cond (isZeroS cut) (ih t1 a)
      (forceN (Nat.shiftLeft 1 t) λbitT=>
       ih t1 (scanLiveV loSB hiSB u t bitT cut cadj icw allM t1 a)))
    (ih t1 a))
  inps tag0 acc
noncomputable def buildLiveReqsGo (loSB hiSB:B16 Nat) (nv cadj:Nat) (inps:List (Nat×Nat))
  (icw:List (Nat×Nat×Nat)) (wsLen tag0:Nat) (acc:List (Nat×Nat×Nat)):List (Nat×Nat×Nat):=
 forceN (Nat.sub (Nat.shiftLeft 1 wsLen) 1) λallM=>buildLiveReqsLoop loSB hiSB nv cadj icw wsLen allM inps tag0 acc
theorem splitLive_inps_crit {nv liveM goal:Nat} {gates:List (Nat×Nat×Nat)} {caList:List Nat}
  (hcritInp:∀u < nv,liveM.testBit u=true ->
   let inps:=(splitLiveGo nv liveM 0 0 (decodeBank gates ((List.range nv).map (hiC nv)))).1
   let ws:=(splitLiveGo nv liveM 0 0 (decodeBank gates ((List.range nv).map (hiC nv)))).2.2
   let t:=findInpLive u inps
   t<ws.length/\IsCritIdxU nv goal ws u t (listGetN caList t)) :
  let r:=splitLiveGo nv liveM 0 0 (decodeBank gates ((List.range nv).map (hiC nv)))
  ∀p∈r.1,p.2<nv->p.1<r.2.2.length->IsCritIdxU nv goal r.2.2 p.2 p.1 (listGetN caList p.1):=by
 dsimp;obtain⟨_,hf,hi,_⟩:=@splitLiveGo_bank_spec nv liveM gates
 intro p hp _ _;obtain⟨i,h,rfl⟩:=List.getElem_of_mem hp;obtain⟨u,hu,h0,lv,_⟩:=hi i h
 have he:(splitLiveGo nv liveM 0 0 (decodeBank gates ((List.range nv).map (hiC nv)))).1[i]=(i,u):=
  Option.some.inj (by simpa[List.getElem?_eq_getElem h]using h0)
 rw[he]
 simpa[findInpLive_mem (by rw[hf];exact List.Nodup.filter _ List.nodup_range) (List.mem_of_getElem? h0)]using (hcritInp u hu lv).2
theorem buildLiveReqsGo_sound {loSB hiSB:B16 Nat} {nv goal cadj tag0:Nat}
  {inps:List (Nat×Nat)} {caList ws:List Nat} {icw:List (Nat×Nat×Nat)}
  {acc:List (Nat×Nat×Nat)} (hnv:nv<=12)
  (hlo:∀u < nv,b16Get loSB u=Nat.shiftLeft (loC nv u) 32)
  (hhi:∀u < nv,b16Get hiSB u=Nat.shiftLeft (hiC nv u) 32)
  (hcritAll:∀idx < ws.length,IsCritIdxAll nv goal ws idx (listGetN caList idx))
  (hcritInps:∀p∈inps,p.2<nv->p.1<ws.length->IsCritIdxU nv goal ws p.2 p.1 (listGetN caList p.1))
  (hicw:IcwOK caList ws icw) (hacc:GoodReqs nv goal ws acc) :
  GoodReqs nv goal ws (buildLiveReqsGo loSB hiSB nv cadj inps icw ws.length tag0 acc):=by
 let c:=listGetN caList;let w:=listGetN ws;let G:=GoodReqs nv goal ws
 have hfi key:∀l,(∀p∈l,unS p.2.1=c p.1)->findInIcw key l=0\/unS (findInIcw key l)=c key:=λl=>by
  induction l with| nil=>exact λ_=>Or.inl rfl| cons p _ ih=>
   intro hl;unfold findInIcw;dsimp only;by_cases e:p.1=key
   ·subst e;rw[Nat.beq_refl];exact Or.inr (hl p (by simp))
   ·rw[beq_false_of_ne e];exact ih λq hq=>hl q (List.mem_cons_of_mem _ hq)
 have sW u t v fm1 wvS adjV (hu:u<nv) (hv:v<ws.length) (vt:v≠t) (ct:IsCritIdxU nv goal ws u t (c t))
   (hfm:unS fm1=flipURaw nv u (Nat.land (c t) (c v))) (hwv:unS wvS=w v) :
   ∀l tg a,(∀q∈l,v<q.1/\q.1<ws.length/\unS q.2.1=c q.1/\unS q.2.2=w q.1)->G a ->
   G (scanLiveW t v fm1 wvS adjV l tg a):=λl=>by
  induction l with| nil=>exact λ_ _ _ ha=>ha| cons q _ ih=>
   intro tg a hl ha;obtain⟨vlt,hqw,hcq,hwq⟩:=hl q (by simp)
   have hl' r hr:=hl r (List.mem_cons_of_mem _ hr);have sk z:=ih z a hl' ha
   unfold scanLiveW;dsimp only;cases or (Nat.beq q.1 t) (bitTest adjV q.1);swap;exact sk tg
   rw[forceN_eq];cases isZeroS (Nat.land fm1 q.2.1);swap;exact sk tg
   rw[forceN_eq,forceN_eq];set t1:=Nat.land (Nat.add tg 1013904223) 0xffffffff;have ht1:=land_ff32_lt (Nat.add tg 1013904223)
   cases tp:twoPatS (Nat.xor (Nat.land fm1 q.2.1) t1) q.2.2 wvS (Nat.xor t1 0x9e3779b9);· exact sk t1
   rw[twoPatS_eq (xor_lt32 ht1 (by decide)),unS_xor_tag ht1,unS_land,hfm,hcq,hwq,hwv]at tp
   refine ih t1 _ hl' λr hr=>(List.mem_cons.mp hr).elim (λe=> ?_) (ha r)
   subst e;obtain⟨n1,n2,h1,h2,df⟩:=twoPatRaw_sound (valid_land_r (hcritAll q.1 hqw).2.1) tp;simp at h1 h2
   obtain⟨_,fm⟩:=flipURaw_spec (w:=Nat.land (c t) (c v)) hnv hu
   let f (n:RowNv nv):RowNv nv:=⟨n.1^^^(1<<<u),xor_two_pow_lt hu n.2⟩
   have fp {n:RowNv nv} (h:(flipURaw nv u (Nat.land (c t) (c v))).testBit n.1=true) :
     (c t).testBit (f n).1=true/\(c v).testBit (f n).1=true/\(w v).testBit (f n).1=(w v).testBit n.1:=by
    have x:(Nat.land (c t) (c v)).testBit (f n).1=true:=fm n▸h;simp at x
    exact⟨x.1,x.2,by simpa[f,Nat.xor_assoc]using (ct.2.2 (f n) x.1).2.2 v hv vt⟩
   obtain⟨c1,v1,w1⟩:=fp h1.1;obtain⟨c2,v2,w2⟩:=fp h2.1
   exact⟨hv,hqw,ct.1,Nat.ne_of_lt vlt,req_law_of_rows hu hqw (Nat.ne_of_lt vlt) ct (hcritAll v hv) (hcritAll q.1 hqw) c1 c2 v1 v2
    (by simpa[f]using h1.2) (by simpa[f]using h2.2) (df.elim (λh=>Or.inr (by simpa[f]using h)) (λh=>Or.inl (by rwa[w1,w2])))⟩
 have sV u t bitT cutS (hu:u<nv) (ct:IsCritIdxU nv goal ws u t (c t)) (hcut:unS cutS=c t) :
   ∀l rM tg a,IcwOK caList ws l->G a->G (scanLiveV loSB hiSB u t bitT cutS cadj l rM tg a):=λl=>by
  induction l with| nil=>exact λ_ _ _ _ ha=>ha| cons p rest ih=>
   intro rM tg a ⟨hm,hpw⟩ ha;obtain⟨hv,hcp,hwp⟩:=hm p (by simp);obtain⟨hlt,hpw'⟩:=List.pairwise_cons.mp hpw
   have hm' q hq:=hm q (List.mem_cons_of_mem _ hq);have sk:=ih (Nat.xor rM (Nat.shiftLeft 1 p.1)) tg a ⟨hm',hpw'⟩ ha
   unfold scanLiveV;dsimp only;rw[forceN_eq]
   cases hsk:or (Nat.beq p.1 t) (Nat.beq (Nat.xor rM (Nat.shiftLeft 1 p.1)) 0);swap;exact sk
   have vt:p.1≠t:=λe=>by rw[e,Nat.beq_refl,Bool.true_or]at hsk;cases hsk
   rw[forceN_eq];cases Nat.beq (Nat.land (Nat.xor rM (Nat.shiftLeft 1 p.1)) (Nat.xor 65535 (Nat.lor (getCadj cadj p.1) bitT))) 0;swap;exact sk
   rw[forceN_eq];cases isZeroS (Nat.land cutS p.2.1);swap;exact sk
   rw[forceN_eq,forceN_eq,forceN_eq];set t1:=Nat.land (Nat.add tg 2246822519) 0xffffffff;have ht1:=land_ff32_lt (Nat.add tg 2246822519)
   exact ih _ t1 _ ⟨hm',hpw'⟩ (sW u t p.1 _ p.2.2 _ hu hv vt ct
    (by rw[flipUS_unS (hlo u hu) (hhi u hu) (xor_lt32 ht1 (by decide)),unS_xor_tag ht1,unS_land,hcut,hcp]) hwp
    rest t1 a (λq hq=>⟨hlt q hq,hm' q hq⟩) ha)
 unfold buildLiveReqsGo;rw[forceN_eq]
 have go:∀is tg a,(∀p∈is,p.2<nv->p.1<ws.length->IsCritIdxU nv goal ws p.2 p.1 (c p.1))->G a ->
   G (buildLiveReqsLoop loSB hiSB nv cadj icw ws.length (Nat.sub (Nat.shiftLeft 1 ws.length) 1) is tg a):=λis=>by
  induction is with| nil=>exact λ_ _ _ ha=>ha| cons p _ ih=>
   intro tg a hci ha;have hci' q hq:=hci q (List.mem_cons_of_mem _ hq)
   unfold buildLiveReqsLoop;dsimp only;rw[forceN_eq];set t1:=Nat.land (Nat.add tg 3266489917) 0xffffffff
   have sk:=ih t1 a hci' ha
   cases hg:and (Nat.ble (Nat.add p.2 1) nv) (Nat.ble (Nat.add p.1 1) ws.length);· exact sk
   rw[forceN_eq];simp only[Bool.and_eq_true,Nat.ble_eq,Nat.add_eq]at hg
   cases hz:isZeroS (findInIcw p.1 icw);swap;exact sk
   rw[forceN_eq]
   exact ih t1 _ hci' (sV p.2 p.1 _ _ (by omega) (hci p (by simp) (by omega) (by omega))
    ((hfi p.1 icw λq hq=>(hicw.1 q hq).2.1).elim (λh0=>by rw[h0]at hz;cases hz) id) icw _ t1 a hicw ha)
 exact go inps tag0 acc hcritInps hacc
def popcnt4(m:Nat):Nat:=
 Nat.add (Nat.add (Nat.land m 1) (Nat.land (Nat.shiftRight m 1) 1))
  (Nat.add (Nat.land (Nat.shiftRight m 2) 1) (Nat.land (Nat.shiftRight m 3) 1))
def popcnt8(m:Nat):Nat:=
 Nat.add (popcnt4 (Nat.land m 15)) (popcnt4 (Nat.shiftRight m 4))
def popcnt16(m:Nat):Nat:=
 Nat.add (popcnt8 (Nat.land m 255)) (popcnt8 (Nat.shiftRight m 8))
def lsb16(m:Nat):Nat:=
 let r0:=cond (Nat.beq (Nat.land m 255) 0) 8 0
 let m1:=Nat.shiftRight m r0
 let r1:=cond (Nat.beq (Nat.land m1 15) 0) 4 0
 let m2:=Nat.shiftRight m1 r1
 let r2:=cond (Nat.beq (Nat.land m2 3) 0) 2 0
 let m3:=Nat.shiftRight m2 r2
 let r3:=cond (Nat.beq (Nat.land m3 1) 0) 1 0
 Nat.add (Nat.add r0 r1) (Nat.add r2 r3)
def b2Mod{α:Type}(i:Nat)(f:α->α)(t:B2 α):B2 α:=
 cond (Nat.beq (Nat.land i 1) 0) (f t.1,t.2) (t.1,f t.2)
def b4Mod{α:Type}(i:Nat)(f:α->α)(t:B4 α):B4 α:=
 cond (Nat.beq (Nat.land i 2) 0) (b2Mod i f t.1,t.2) (t.1,b2Mod i f t.2)
def b8Mod{α:Type}(i:Nat)(f:α->α)(t:B8 α):B8 α:=
 cond (Nat.beq (Nat.land i 4) 0) (b4Mod i f t.1,t.2) (t.1,b4Mod i f t.2)
def b16Mod{α:Type}(i:Nat)(f:α->α)(t:B16 α):B16 α:=
 cond (Nat.beq (Nat.land i 8) 0) (b8Mod i f t.1,t.2) (t.1,b8Mod i f t.2)
abbrev ReqIdx:=B16 (List (Nat×Nat))×B16 (List (Nat×Nat))
def emptyB16L:B16 (List (Nat×Nat)):=
 (((([],[]),([],[])),(([],[]),([],[]))),((([],[]),([],[])),(([],[]),([],[]))))
def emptyReqIdx:ReqIdx:=(emptyB16L,emptyB16L)
noncomputable def addPairMask(otherBit tBit:Nat)(l:List (Nat×Nat)):List (Nat×Nat):=
 @List.rec (Nat×Nat) (λ_=>List (Nat×Nat)) [(otherBit,tBit)]
  (λp rest ih=>cond (Nat.beq p.1 otherBit) (forceN (Nat.lor p.2 tBit) λm=>(p.1,m)::rest) (p::ih)) l
noncomputable def forcePairList{β:Type}(l:List (Nat×Nat))(k:List (Nat×Nat)->β):β:=
 @List.rec (Nat×Nat) (λ_=>(List (Nat×Nat)->β)->β) (λc=>c [])
  (λp _ ih c=>forceN p.1 λa=>forceN p.2 λb=>ih λr=>c ((a,b)::r)) l k
noncomputable def forceB2P{β:Type}(t:B2 (List (Nat×Nat)))(k:B2 (List (Nat×Nat))->β):β:=
 Prod.casesOn t λa b=>forcePairList a λa'=>forcePairList b λb'=>k (a',b')
noncomputable def forceB4P{β:Type}(t:B4 (List (Nat×Nat)))(k:B4 (List (Nat×Nat))->β):β:=
 Prod.casesOn t λa b=>forceB2P a λa'=>forceB2P b λb'=>k (a',b')
noncomputable def forceB8P{β:Type}(t:B8 (List (Nat×Nat)))(k:B8 (List (Nat×Nat))->β):β:=
 Prod.casesOn t λa b=>forceB4P a λa'=>forceB4P b λb'=>k (a',b')
noncomputable def forceB16P{β:Type}(t:B16 (List (Nat×Nat)))(k:B16 (List (Nat×Nat))->β):β:=
 Prod.casesOn t λa b=>forceB8P a λa'=>forceB8P b λb'=>k (a',b')
private noncomputable def mkReqIdxGo (reqs:List (Nat×Nat×Nat)) (acc:ReqIdx):ReqIdx:=
 @List.rec (Nat×Nat×Nat) (λ_=>ReqIdx->ReqIdx) (λa=>a)
  (λr _ ih a=>
   let v:=r.1;let w:=r.2.1;let t:=r.2.2
   cond (and (Nat.ble (Nat.add v 1) 16) (and (Nat.ble (Nat.add w 1) 16) (Nat.ble (Nat.add t 1) 16)))
    (forceN (Nat.shiftLeft 1 v) λvB=>forceN (Nat.shiftLeft 1 w) λwB=>forceN (Nat.shiftLeft 1 t) λtB=>
     ih (b16Mod w (addPairMask vB tB) (b16Mod v (addPairMask wB tB) a.1),b16Mod t (λl=>(vB,wB)::l) a.2))
    (ih a))
  reqs acc
noncomputable def mkReqIdx(reqs:List (Nat×Nat×Nat)):ReqIdx:=mkReqIdxGo reqs emptyReqIdx
noncomputable def mkReqIdxC{β:Type}(reqs:List (Nat×Nat×Nat))(k:ReqIdx->β):β:=
 let ri:=mkReqIdx reqs
 forceB16P ri.1 λp=>forceB16P ri.2 λt=>k (p,t)
def colMask(m0 m1 m2 m3 c:Nat):Nat:=
 cond (Nat.beq c 0) m0 (cond (Nat.beq c 1) m1 (cond (Nat.beq c 2) m2 m3))
noncomputable def gatherT(aC:Nat)(pairs:List (Nat×Nat))(acc:Nat):Nat:=
 @List.rec (Nat×Nat) (λ_=>Nat->Nat) (λm=>m)
  (λp _ ih m=>cond (Nat.beq (Nat.land aC p.1) 0) (ih m) (forceN (Nat.lor m p.2) λm'=>ih m'))
  pairs acc
private noncomputable def gatherClrGo (aK:Nat) (ts:List (Nat×Nat)) (acc:Nat):Nat:=
 @List.rec (Nat×Nat) (λ_=>Nat->Nat) (λm=>m)
  (λp _ ih m=>
   let m1:=cond (Nat.beq (Nat.land aK p.1) 0) m (Nat.lor m p.2)
   let m2:=cond (Nat.beq (Nat.land aK p.2) 0) m1 (Nat.lor m1 p.1)
   forceN m2 λm'=>ih m')
  ts acc
noncomputable def gatherClr(aK:Nat)(ts:List (Nat×Nat))(acc:Nat):Nat:=
 cond (Nat.beq aK 0) acc (gatherClrGo aK ts acc)
noncomputable def pickVar4(cadj unass d0 d1 d2 d3 n:Nat):Nat:=
 forceN (Nat.land d0 unass) λu0=>
 forceN (Nat.land d1 unass) λu1=>
 forceN (Nat.land d2 unass) λu2=>
 forceN (Nat.land d3 unass) λu3=>
 let o01:=Nat.lor u0 u1;let o23:=Nat.lor u2 u3
 let a01:=Nat.land u0 u1;let a23:=Nat.land u2 u3
 forceN (Nat.lor (Nat.lor a01 a23) (Nat.land o01 o23)) λge2=>
 forceN (Nat.xor unass ge2) λunitM=>
 cond (not (Nat.beq unitM 0)) (lsb16 unitM)
  (forceN (Nat.lor (Nat.land a01 o23) (Nat.land o01 a23)) λge3=>
   forceN (Nat.xor ge2 ge3) λsz2M=>
   let cand:=cond (not (Nat.beq sz2M 0)) sz2M
    (let sz3M:=Nat.xor ge3 (Nat.land a01 a23)
     cond (not (Nat.beq sz3M 0)) sz3M unass)
   lsb16 cand)
noncomputable def tryColor4 (go:Nat->Nat->Nat->Nat->Nat->Nat->Nat->Nat->Nat->Bool)
  (rem nbRem bitBV:Nat) (pairs ts:List (Nat×Nat))
  (d0 d1 d2 d3 a0 a1 a2 a3 c:Nat):Bool:=
 let aC:=colMask a0 a1 a2 a3 c
 let tU:=cond (or (Nat.beq c 3) (Nat.beq aC 0)) 0 (gatherT aC pairs 0)
 forceN tU λtU'=>
 let aGt:=cond (Nat.beq c 0) (Nat.lor a1 (Nat.lor a2 a3))
  (cond (Nat.beq c 1) (Nat.lor a2 a3) (cond (Nat.beq c 2) a3 0))
 cond (not (Nat.beq (Nat.land tU' aGt) 0)) false
  (let cl0:=cond (Nat.beq c 0) nbRem (gatherClr a0 ts 0)
   let cl1:=cond (Nat.beq c 1) nbRem (cond (Nat.beq c 0) tU' (gatherClr a1 ts 0))
   let cl2:=cond (Nat.beq c 2) nbRem (cond (Nat.ble c 1) tU' (gatherClr a2 ts 0))
   let cl3:=cond (Nat.beq c 3) nbRem tU'
   forceN (Nat.land d0 (Nat.xor 65535 cl0)) λd0'=>
   forceN (Nat.land d1 (Nat.xor 65535 cl1)) λd1'=>
   forceN (Nat.land d2 (Nat.xor 65535 cl2)) λd2'=>
   forceN (Nat.land d3 (Nat.xor 65535 cl3)) λd3'=>
   cond (Nat.beq (Nat.land (Nat.lor (Nat.lor d0' d1') (Nat.lor d2' d3')) rem) rem)
    (forceN (cond (Nat.beq c 0) (Nat.lor a0 bitBV) a0) λa0'=>
     forceN (cond (Nat.beq c 1) (Nat.lor a1 bitBV) a1) λa1'=>
     forceN (cond (Nat.beq c 2) (Nat.lor a2 bitBV) a2) λa2'=>
     forceN (cond (Nat.beq c 3) (Nat.lor a3 bitBV) a3) λa3'=>
     go rem d0' d1' d2' d3' a0' a1' a2' a3')
    false)
noncomputable def tryC4 (go:Nat->Nat->Nat->Nat->Nat->Nat->Nat->Nat->Nat->Bool)
  (rem nbRem bitBV:Nat) (pairs ts:List (Nat×Nat))
  (d0 d1 d2 d3 a0 a1 a2 a3 l:Nat):Bool:=
 @Nat.rec (λ_=>Bool) false
  (λc ih=>
   cond (Nat.beq (Nat.land (colMask d0 d1 d2 d3 c) bitBV) 0) ih
    (cond (tryColor4 go rem nbRem bitBV pairs ts d0 d1 d2 d3 a0 a1 a2 a3 c) true ih))
  l
noncomputable def solveRec4(fuel n C cadj:Nat)(ri:ReqIdx):
  Nat->Nat->Nat->Nat->Nat->Nat->Nat->Nat->Nat->Bool:=
 @Nat.rec (λ_=>Nat->Nat->Nat->Nat->Nat->Nat->Nat->Nat->Nat->Bool)
  (λ_ _ _ _ _ _ _ _ _=>true)
  (λ_ ih unass d0 d1 d2 d3 a0 a1 a2 a3=>
   cond (Nat.beq unass 0) true
    (forceN (pickVar4 cadj unass d0 d1 d2 d3 n) λbv=>
     forceN (Nat.shiftLeft 1 bv) λbitBV=>
     forceN (Nat.xor unass bitBV) λrem=>
     forceN (Nat.land (getCadj cadj bv) rem) λnbRem=>
     tryC4 ih rem nbRem bitBV (b16Get ri.1 bv) (b16Get ri.2 bv) d0 d1 d2 d3 a0 a1 a2 a3 C))
  fuel
noncomputable def noEdgeP(cadj active m:Nat):Bool:=
 @Nat.rec (λ_=>Bool) true
  (λv ih=>cond (and (bitTest active v) (not (Nat.beq (Nat.land (getCadj cadj v) active) 0))) false ih) m
noncomputable def canSolvePI(n C cadj:Nat)(ri:ReqIdx)(active:Nat):Bool:=
 cond (or (Nat.ble 5 C) (Nat.ble 17 n)) true
  (cond (Nat.beq C 0) (Nat.beq active 0)
   (cond (Nat.beq C 1) (noEdgeP cadj active n)
    (forceN (cond (Nat.ble 3 C) active 0) λd2=>
     forceN (cond (Nat.ble 4 C) active 0) λd3=>
     solveRec4 (Nat.add n 1) n C cadj ri active active active d2 d3 0 0 0 0)))
noncomputable def canMergeLoop4 (n C cadj:Nat) (ri:ReqIdx)
  (rem nbRem bitIJ tU d0 d1 d2 d3 l:Nat):Bool:=
 @Nat.rec (λ_=>Bool) false
  (λc ih=>
   let cl0:=cond (Nat.beq c 0) nbRem 0
   let cl1:=cond (Nat.beq c 1) nbRem (cond (Nat.beq c 0) tU 0)
   let cl2:=cond (Nat.beq c 2) nbRem (cond (Nat.ble c 1) tU 0)
   let cl3:=cond (Nat.beq c 3) nbRem tU
   forceN (Nat.land d0 (Nat.xor 65535 cl0)) λd0'=>
   forceN (Nat.land d1 (Nat.xor 65535 cl1)) λd1'=>
   forceN (Nat.land d2 (Nat.xor 65535 cl2)) λd2'=>
   forceN (Nat.land d3 (Nat.xor 65535 cl3)) λd3'=>
   let hit:=cond (Nat.beq (Nat.land (Nat.lor (Nat.lor d0' d1') (Nat.lor d2' d3')) rem) rem)
    (solveRec4 (Nat.add n 1) n C cadj ri rem d0' d1' d2' d3'
     (cond (Nat.beq c 0) bitIJ 0) (cond (Nat.beq c 1) bitIJ 0)
     (cond (Nat.beq c 2) bitIJ 0) (cond (Nat.beq c 3) bitIJ 0))
    false
   cond hit true ih)
  l
noncomputable def canMergePI(n C cadj:Nat)(ri:ReqIdx)(active ii jj:Nat):Bool:=
 cond (or (Nat.ble 5 C) (Nat.ble 17 n)) true
  (cond (or (Nat.beq C 0) (bitTest (getCadj cadj ii) jj)) false
   (forceN (Nat.shiftLeft 1 ii) λbitI=>
    forceN (Nat.shiftLeft 1 jj) λbitJ=>
    forceN (Nat.lor bitI bitJ) λbitIJ=>
    forceN (Nat.xor active bitIJ) λrem=>
    forceN (Nat.land (Nat.lor (getCadj cadj ii) (getCadj cadj jj)) rem) λnbRem=>
    forceN (gatherT bitJ (b16Get ri.1 ii) 0) λtU=>
    forceN (cond (Nat.ble 2 C) rem 0) λd1=>
    forceN (cond (Nat.ble 3 C) rem 0) λd2=>
    forceN (cond (Nat.ble 4 C) rem 0) λd3=>
    canMergeLoop4 n C cadj ri rem nbRem bitIJ tU rem d1 d2 d3 C))
private lemma forcePairList_eq {β:Type} (l:List (Nat×Nat)) (k:List (Nat×Nat)->β) :
  forcePairList l k=k l:=by
 induction l generalizing k with
 | nil=>rfl
 | cons p _ ih=>rcases p with ⟨a,b⟩;unfold forcePairList;dsimp;rw[forceN_eq,forceN_eq];exact ih _
private lemma forceB16P_eq {β:Type} (t:B16 (List (Nat×Nat))) (k:B16 (List (Nat×Nat))->β) :
  forceB16P t k=k t:=by
 rcases t with ⟨⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩,⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩⟩
 simp[forceB16P,forceB8P,forceB4P,forceB2P,forcePairList_eq]
theorem mkReqIdxC_eq{β:Type}(reqs:List (Nat×Nat×Nat))(k:ReqIdx->β):
  mkReqIdxC reqs k=k (mkReqIdx reqs):=by
 unfold mkReqIdxC;rw[forceB16P_eq,forceB16P_eq]
private lemma beq_dec (p q:Nat):Nat.beq p q=decide (p=q):=by
 cases h:Nat.beq p q
 ·exact(decide_eq_false λe=>by rw[e,Nat.beq_refl]at h;cases h).symm
 ·exact(decide_eq_true (Nat.eq_of_beq_eq_true h)).symm
private lemma shl1_tb (y x:Nat):(Nat.shiftLeft 1 y).testBit x=decide (y=x):=by
 rw[shiftLeft_one_eq,Nat.testBit_two_pow]
private lemma colMask_upd (m0 m1 m2 m3 c v k:Nat) (hc:c<4) (hk:k<4) :
  colMask (cond (Nat.beq c 0) v m0) (cond (Nat.beq c 1) v m1) (cond (Nat.beq c 2) v m2) (cond (Nat.beq c 3) v m3) k =
  if k=c then v else colMask m0 m1 m2 m3 k:=by
 rcases lt4_cases hk with rfl|rfl|rfl|rfl<;>rcases lt4_cases hc with rfl|rfl|rfl|rfl<;>rfl
private lemma colMask_lor (a0 a1 a2 a3 c b k:Nat) (hc:c<4) (hk:k<4) :
  colMask (cond (Nat.beq c 0) (Nat.lor a0 b) a0) (cond (Nat.beq c 1) (Nat.lor a1 b) a1)
   (cond (Nat.beq c 2) (Nat.lor a2 b) a2) (cond (Nat.beq c 3) (Nat.lor a3 b) a3) k =
  if k=c then Nat.lor (colMask a0 a1 a2 a3 k) b else colMask a0 a1 a2 a3 k:=by
 rcases lt4_cases hk with rfl|rfl|rfl|rfl<;>rcases lt4_cases hc with rfl|rfl|rfl|rfl<;>rfl
private lemma b16Get_b16Mod {α:Type} (t:B16 α) {i j:Nat} (hi:i<16) (hj:j<16) (f:α->α) :
  b16Get (b16Mod i f t) j=if j=i then f (b16Get t j)else b16Get t j:=by
 have st {β:Type} k (g:β->α) (m:β->β) (p:β×β)
   (hm:Nat.beq (Nat.land i k) 0=Nat.beq (Nat.land j k) 0->∀x,g (m x)=if j=i then f (g x)else g x) :
   (let r:=cond (Nat.beq (Nat.land i k) 0) (m p.1,p.2) (p.1,m p.2);g (cond (Nat.beq (Nat.land j k) 0) r.1 r.2)) =
   if j=i then f (g (cond (Nat.beq (Nat.land j k) 0) p.1 p.2))else g (cond (Nat.beq (Nat.land j k) 0) p.1 p.2):=by
  cases ei:Nat.beq (Nat.land i k) 0<;>cases ej:Nat.beq (Nat.land j k) 0 <;>
   first| exact hm (ei.trans ej.symm) _| simp[show j≠i from λe=>by rw[<-e,ej]at ei;cases ei]
 let g2 (x:B2 α):=cond (Nat.beq (Nat.land j 1) 0) x.1 x.2
 let g4 (x:B4 α):=g2 (cond (Nat.beq (Nat.land j 2) 0) x.1 x.2)
 exact st 8 (λx:B8 α=>g4 (cond (Nat.beq (Nat.land j 4) 0) x.1 x.2)) (b8Mod i f) t λh8 x8=>
  st 4 g4 (b4Mod i f) x8 λh4 x4=>st 2 g2 (b2Mod i f) x4 λh2 x2=>st 1 id f x2 λh1 _=>by
   have bit x k:x.testBit k = !Nat.beq (Nat.land x (2^k)) 0:=by rw[<-testBit_eq_land_shift,shiftLeft_one_eq]
   have eq:j=i:=Nat.eq_of_testBit_eq λb=>by
    rcases(show b=0\/b=1\/b=2\/b=3\/4<=b by omega)with rfl|rfl|rfl|rfl|hge
    ·rw[bit,bit];exact congrArg (!·) h1.symm
    ·rw[bit,bit];exact congrArg (!·) h2.symm
    ·rw[bit,bit];exact congrArg (!·) h4.symm
    ·rw[bit,bit];exact congrArg (!·) h8.symm
    ·rw[testBit_eq_false_of_lt_pow hj hge,testBit_eq_false_of_lt_pow hi hge]
   simp[eq]
def ValidColP(n C cadj:Nat)(reqs:List (Nat×Nat×Nat))(active:Nat)(col:Nat->Nat):Prop:=
 active<2^n /\
 (∀v < n,active.testBit v=true->col v<C) /\
 (∀v w,v<n->w<n->active.testBit v=true->active.testBit w=true ->
  bitTest (getCadj cadj v) w=true->col v≠col w) /\
 (∀r∈reqs,r.1<n/\r.2.1<n/\r.2.2<n /\
  (active.testBit r.1=true->active.testBit r.2.1=true->active.testBit r.2.2=true ->
   col r.1=col r.2.1->col r.2.2<=col r.1))
def SubMask(a b:Nat):Prop:=∀i,a.testBit i=true->b.testBit i=true
private lemma sub_lt2 {a b n:Nat} (hb:b<2^n) (h:SubMask a b):a<2^n:=
 lt_two_pow_of_testBit λk hk=>Bool.eq_false_iff.mpr λht=>
  Bool.noConfusion ((testBit_eq_false_of_lt_pow hb hk).symm.trans (h k ht))
private lemma bit_of_land_ne0 {a b:Nat} (h:Nat.beq (Nat.land a (Nat.shiftLeft 1 b)) 0=false):a.testBit b=true:=by
 cases ha:a.testBit b;swap;rfl
 exfalso;have:Nat.land a (Nat.shiftLeft 1 b)=0:=Nat.eq_of_testBit_eq λr=>by
  rw[testBit_land',shl1_tb,Nat.zero_testBit];by_cases e:b=r;subst e;simp[ha];simp[e]
 rw[this,Nat.beq_refl]at h;cases h
def ReqIdxOK(n:Nat)(reqs:List (Nat×Nat×Nat))(ri:ReqIdx):Prop:=
 (∀v < n,∀p∈b16Get ri.1 v,∃w < n,p.1=Nat.shiftLeft 1 w /\
  ∀t,p.2.testBit t=true->(v,w,t)∈reqs\/(w,v,t)∈reqs) /\
 (∀t < n,∀p∈b16Get ri.2 t,∃v w,v<n/\w<n/\p.1=Nat.shiftLeft 1 v/\p.2=Nat.shiftLeft 1 w /\
  (v,w,t)∈reqs)
theorem mkReqIdx_ok {n:Nat} (hn:n<=16) (reqs:List (Nat×Nat×Nat))
  (hbnd:∀r∈reqs,r.1<n/\r.2.1<n/\r.2.2<n):ReqIdxOK n reqs (mkReqIdx reqs):=by
 let P v (l:List (Nat×Nat)):=∀p∈l,∃u < n,p.1=Nat.shiftLeft 1 u/\∀x,p.2.testBit x=true->(v,u,x)∈reqs\/(u,v,x)∈reqs
 have add_ok {v w t l} (hw:w<n) (hvw:(v,w,t)∈reqs\/(w,v,t)∈reqs) (hl:P v l) :
    P v (addPairMask (Nat.shiftLeft 1 w) (Nat.shiftLeft 1 t) l):=by
  induction l with
  | nil=>
       intro p hp;simp only[addPairMask,List.mem_singleton]at hp;subst hp
       exact⟨w,hw,rfl,λx hx=>by rw[shl1_tb,decide_eq_true_eq]at hx;exact hx▸hvw⟩
  | cons q _ ih=>
    intro p hp;unfold addPairMask at hp;dsimp only at hp
    cases heq:Nat.beq q.1 (Nat.shiftLeft 1 w)
    ·rw[heq,Bool.cond_false]at hp;exact(List.mem_cons.mp hp).elim (·▸hl q List.mem_cons_self) (ih (λy hy=>hl y (List.mem_cons_of_mem _ hy)) p)
    ·rw[heq,Bool.cond_true,forceN_eq]at hp
     refine(List.mem_cons.mp hp).elim (λe=>e ▸ ?_) (λh=>hl p (List.mem_cons_of_mem _ h))
     obtain⟨u,hu,hu1,hu2⟩:=hl q List.mem_cons_self
     have uw:u=w:=by have h:=hu1.symm.trans (Nat.eq_of_beq_eq_true heq);rw[shiftLeft_one_eq,shiftLeft_one_eq]at h;exact Nat.pow_right_injective (by decide:1<2) h
     subst uw;refine⟨u,hu,hu1,λx hx=> ?_⟩
     rw[testBit_lor',shl1_tb,Bool.or_eq_true,decide_eq_true_eq]at hx;exact hx.elim (hu2 x) (·▸hvw)
 have go:∀sub acc,(∀r∈sub,r∈reqs)->ReqIdxOK n reqs acc->ReqIdxOK n reqs (mkReqIdxGo sub acc):=λsub=>by
  induction sub with
  | nil=>exact λ_ _ h=>h
  | cons r _ ih=>
    intro acc hsub ⟨h1,h2⟩;rcases r with ⟨v,w,t⟩;unfold mkReqIdxGo;dsimp
    have hr:(v,w,t)∈reqs:=hsub _ List.mem_cons_self
    obtain⟨hv,hw,ht⟩:=hbnd _ hr;dsimp at hv hw ht
    rw[show and (Nat.ble (Nat.add v 1) 16) (and (Nat.ble (Nat.add w 1) 16) (Nat.ble (Nat.add t 1) 16))=true by simp[Nat.ble_eq];omega,
     Bool.cond_true,forceN_eq,forceN_eq,forceN_eq]
    refine ih _ (λq hq=>hsub q (List.mem_cons_of_mem _ hq)) ⟨λx hx p hp=> ?_,λx hx p hp=> ?_⟩
    ·have hmid y (hy:y<n):P y (b16Get (b16Mod v (addPairMask (Nat.shiftLeft 1 w) (Nat.shiftLeft 1 t)) acc.1) y):=by
      rw[b16Get_b16Mod _ (by omega) (by omega)];split_ifs with hyv;subst hyv;exact add_ok hw (Or.inl hr) (h1 y hy);exact h1 y hy
     rw[b16Get_b16Mod _ (by omega) (by omega)]at hp;split_ifs at hp with hxw
     subst hxw;exact add_ok hv (Or.inr hr) (hmid x hx) p hp;exact hmid x hx p hp
    ·rw[b16Get_b16Mod _ (by omega) (by omega)]at hp;split_ifs at hp with hxt
     ·subst hxt;exact(List.mem_cons.mp hp).elim (·▸⟨v,w,hv,hw,rfl,rfl,hr⟩) (h2 x hx p)
     ·exact h2 x hx p hp
 have hemp (x:Nat):b16Get emptyB16L x=[]:=by
  unfold b16Get emptyB16L
  cases Nat.beq (Nat.land x 8) 0<;>cases Nat.beq (Nat.land x 4) 0<;>cases Nat.beq (Nat.land x 2) 0<;>cases Nat.beq (Nat.land x 1) 0<;>rfl
 exact go reqs emptyReqIdx (λ_ h=>h)
  ⟨(λv _ _ h=>by change _∈b16Get emptyB16L v at h;rw[hemp]at h;cases h),
   (λt _ _ h=>by change _∈b16Get emptyB16L t at h;rw[hemp]at h;cases h)⟩
def DomOK4(n rem d0 d1 d2 d3:Nat)(col:Nat->Nat):Prop:=
 ∀x < n,rem.testBit x=true->(colMask d0 d1 d2 d3 (col x)).testBit x=true
def ValOK4(n active unass a0 a1 a2 a3:Nat)(col:Nat->Nat):Prop:=
 ∀c < 4,∀x,(colMask a0 a1 a2 a3 c).testBit x=true ↔
  x<n/\active.testBit x=true/\unass.testBit x=false/\col x=c
private lemma lsb_step {x k:Nat} (hx:x % 2^(2*k)≠0) :
  let r:=cond (Nat.beq (Nat.land x (2^k-1)) 0) k 0
  (Nat.shiftRight x r) % 2^k≠0/\∀b,(Nat.shiftRight x r).testBit b=x.testBit (r+b):=by
 have hm:Nat.land x (2^k-1)=x % 2^k:=Nat.and_two_pow_sub_one_eq_mod x k
 refine⟨?_,λb=>testBit_shiftRight' x _ b⟩
 cases h:Nat.beq (Nat.land x (2^k-1)) 0
 ·rw[Bool.cond_false];change x % 2^k≠0;intro h0;rw[hm,h0,Nat.beq_refl]at h;cases h
 ·have h0:x % 2^k=0:=hm▸Nat.eq_of_beq_eq_true h
  rw[Bool.cond_true,show Nat.shiftRight x k=x / 2^k from Nat.shiftRight_eq_div_pow x k]
  intro hd;apply hx;rw[show 2^(2*k)=2^k*2^k by rw[<-Nat.pow_add,Nat.two_mul]]
  have hq:=(Nat.div_add_mod x (2^k)).symm;have hr:=(Nat.div_add_mod (x / 2^k) (2^k)).symm
  rw[h0,Nat.add_zero]at hq;rw[hd,Nat.add_zero]at hr;rw[hq,hr,<-Nat.mul_assoc,Nat.mul_mod_right]
private lemma lsb16_spec {m:Nat} (hne:m≠0) (hlt:m<65536):m.testBit (lsb16 m)=true:=by
 obtain⟨h1,e1⟩:=lsb_step (x:=m) (k:=8) (by rw[show 2^(2*8)=65536 from rfl,Nat.mod_eq_of_lt hlt];exact hne)
 obtain⟨h2,e2⟩:=lsb_step (k:=4) h1;obtain⟨h3,e3⟩:=lsb_step (k:=2) h2;obtain⟨h4,e4⟩:=lsb_step (k:=1) h3
 simp only[Nat.reducePow,Nat.reduceSub]at e1 e2 e3 e4 h4
 unfold lsb16;simp only[Nat.add_eq]
 rw[show ∀a b c d:Nat,(a+b)+(c+d)=a+(b+(c+(d+0))) by intros;omega,<-e1,<-e2,<-e3,<-e4,Nat.testBit_zero]
 exact decide_eq_true (by omega)
private lemma pickVar4_spec {cadj unass d0 d1 d2 d3 n:Nat} (hn:n<=16) (hne:unass≠0) (hlt:unass<2^n) :
  let bv:=pickVar4 cadj unass d0 d1 d2 d3 n
  bv<n/\unass.testBit bv=true:=by
 have hun16:unass<65536:=Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hn)
 have hsub_bit {m} (hm:SubMask m unass) (hm0:m≠0):=hm _ (lsb16_spec hm0 (sub_lt2 (n:=16) hun16 hm))
 have hret:unass.testBit (pickVar4 cadj unass d0 d1 d2 d3 n)=true:=by
  unfold pickVar4;simp only[forceN_eq]
  set u0:=Nat.land d0 unass;set u1:=Nat.land d1 unass;set u2:=Nat.land d2 unass;set u3:=Nat.land d3 unass
  set o01:=Nat.lor u0 u1;set o23:=Nat.lor u2 u3;set a01:=Nat.land u0 u1;set a23:=Nat.land u2 u3
  set ge2:=Nat.lor (Nat.lor a01 a23) (Nat.land o01 o23)
  have hmk {m} (hf:∀i,unass.testBit i=false->m.testBit i=false):SubMask m unass:=λi h=>by
   cases a:unass.testBit i;rw[hf i a]at h;cases h;rfl
  have hge2:SubMask ge2 unass:=hmk λi a=>by simp[ge2,a01,a23,o01,o23,u0,u1,u2,u3,a]
  cases hu:not (Nat.beq (Nat.xor unass ge2) 0)
  ·rw[Bool.cond_false];set ge3:=Nat.lor (Nat.land a01 o23) (Nat.land o01 a23)
   cases h2:not (Nat.beq (Nat.xor ge2 ge3) 0)
   ·rw[Bool.cond_false];cases h3:not (Nat.beq (Nat.xor ge3 (Nat.land a01 a23)) 0)
    ·exact hsub_bit (λ_ h=>h) hne
    ·rw[Bool.cond_true];exact hsub_bit (hmk λi a=>by simp[ge3,a01,a23,o01,o23,u0,u1,u2,u3,a]) (λe=>by rw[e,Nat.beq_refl]at h3;cases h3)
   ·rw[Bool.cond_true];exact hsub_bit (hmk λi a=>by simp[ge2,ge3,a01,a23,o01,o23,u0,u1,u2,u3,a]) (λe=>by rw[e,Nat.beq_refl]at h2;cases h2)
  ·exact hsub_bit (hmk λi a=>by rw[testBit_xor',a];cases b:ge2.testBit i;rfl;rw[hge2 i b]at a;cases a)
    (λe=>by rw[e,Nat.beq_refl]at hu;cases hu)
 exact⟨lt_of_testBit hlt hret,hret⟩
private lemma testBit_xor_bit {m b x:Nat} (hb:m.testBit b=true) :
  (Nat.xor m (Nat.shiftLeft 1 b)).testBit x=(m.testBit x&&decide (x≠b)):=by
 simp only[testBit_xor',shl1_tb];by_cases h:x=b;subst h;simp[hb];simp[h,Ne.symm h]
private lemma guard_le {C n:Nat} (h:or (Nat.ble 5 C) (Nat.ble 17 n)=false):C<=4/\n<=16:=by
 simp[Bool.or_eq_false_iff]at h
 exact⟨by_contra λg=>Bool.noConfusion ((Nat.ble_eq.mpr (by omega:5<=C)).symm.trans h.1),
  by_contra λg=>Bool.noConfusion ((Nat.ble_eq.mpr (by omega:17<=n)).symm.trans h.2)⟩
private lemma gatherT_spec {n C cadj active bv c aC:Nat} {reqs:List (Nat×Nat×Nat)} {col:Nat->Nat}
  (hvc:ValidColP n C cadj reqs active col) (hba:active.testBit bv=true) (hbc:col bv=c)
  (haC:∀x,aC.testBit x=true->x<n/\active.testBit x=true/\col x=c)
  {pairs:List (Nat×Nat)}
  (hp:∀p∈pairs,∃w < n,p.1=Nat.shiftLeft 1 w/\∀t,p.2.testBit t=true->(bv,w,t)∈reqs\/(w,bv,t)∈reqs) :
  ∀acc,(∀t,acc.testBit t=true->active.testBit t=true->col t<=c) ->
   ∀t,(gatherT aC pairs acc).testBit t=true->active.testBit t=true->col t<=c:=by
 induction pairs with
 | nil=>exact λ_ h=>h
 | cons p _ ih=>
  intro acc hacc;unfold gatherT;dsimp only;have hr q hq:=hp q (List.mem_cons_of_mem _ hq)
  cases h0:Nat.beq (Nat.land aC p.1) 0;swap;exact ih hr acc hacc
  rw[Bool.cond_false,forceN_eq];refine ih hr _ λt ht hta=> ?_
  rw[testBit_lor',Bool.or_eq_true]at ht;rcases ht with ha|hp2;exact hacc t ha hta
  obtain⟨w,_,hp1,hpt⟩:=hp p List.mem_cons_self
  obtain⟨_,hwa,hwc⟩:=haC w (bit_of_land_ne0 (hp1▸h0))
  rcases hpt t hp2 with hm|hm<;>have h:=(hvc.2.2.2 _ hm).2.2.2<;>[have:=h hba hwa hta (hbc.trans hwc.symm);have:=h hwa hba hta (hwc.trans hbc.symm)]<;>(dsimp at this;omega)
private lemma gatherClr_spec {n C cadj active bv k aK:Nat} {reqs:List (Nat×Nat×Nat)} {col:Nat->Nat}
  (hvc:ValidColP n C cadj reqs active col) (hba:active.testBit bv=true) (hklt:k<col bv)
  (haK:∀x,aK.testBit x=true->x<n/\active.testBit x=true/\col x=k)
  {ts:List (Nat×Nat)}
  (hts:∀p∈ts,∃v w,v<n/\w<n/\p.1=Nat.shiftLeft 1 v/\p.2=Nat.shiftLeft 1 w/\(v,w,bv)∈reqs) :
  ∀acc u,active.testBit u=true->col u=k->acc.testBit u=false ->
   (gatherClr aK ts acc).testBit u=false:=by
 intro acc u hua huk hacc;unfold gatherClr;cases Nat.beq aK 0;swap;exact hacc
 have go:∀l,(∀p∈l,∃v w,v<n/\w<n/\p.1=Nat.shiftLeft 1 v/\p.2=Nat.shiftLeft 1 w/\(v,w,bv)∈reqs) ->
   ∀m,m.testBit u=false->(gatherClrGo aK l m).testBit u=false:=λl=>by
  induction l with
  | nil=>exact λ_ _ hm=>hm
  | cons p _ ih=>
   intro hl m hm;unfold gatherClrGo;dsimp;rw[forceN_eq]
   obtain⟨v,w,_,_,hp1,hp2,hmem⟩:=hl p List.mem_cons_self
   have st m0 (hm0:m0.testBit u=false) a b (hab:(a=v/\b=w)\/(a=w/\b=v)) :
     (cond (Nat.beq (Nat.land aK (Nat.shiftLeft 1 a)) 0) m0 (Nat.lor m0 (Nat.shiftLeft 1 b))).testBit u=false:=by
    cases h:Nat.beq (Nat.land aK (Nat.shiftLeft 1 a)) 0;swap;exact hm0
    rw[Bool.cond_false,testBit_lor',hm0,Bool.false_or]
    refine Bool.eq_false_iff.mpr λht=> ?_;rw[shl1_tb,decide_eq_true_eq]at ht;subst ht
    obtain⟨_,haa,hac⟩:=haK a (bit_of_land_ne0 h)
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>have:=(hvc.2.2.2 _ hmem).2.2.2<;>[have:=this haa hua hba (hac.trans huk.symm);have:=this hua haa hba (huk.trans hac.symm)]<;>(dsimp at this;omega)
   exact ih (λq hq=>hl q (List.mem_cons_of_mem _ hq)) _ (hp1▸hp2▸st _ (st m hm v w (Or.inl ⟨rfl,rfl⟩)) w v (Or.inr ⟨rfl,rfl⟩))
 exact go ts hts acc hacc
private lemma wipeout_ok {n C rem d0 d1 d2 d3:Nat} {col:Nat->Nat}
  (hC:C<=4) (hlt:rem<2^n) (hcol:∀x < n,rem.testBit x=true->col x<C)
  (hdok:DomOK4 n rem d0 d1 d2 d3 col) :
  Nat.beq (Nat.land (Nat.lor (Nat.lor d0 d1) (Nat.lor d2 d3)) rem) rem=true:=by
 rw[Nat.beq_eq];apply Nat.eq_of_testBit_eq;intro x;rw[testBit_land'];cases hr:rem.testBit x;· simp
 have hx:=lt_of_testBit hlt hr;have hd:=hdok x hx hr
 rcases lt4_cases (Nat.lt_of_lt_of_le (hcol x hx hr) hC)with h|h|h|h<;>simp[colMask,h]at hd ⊢<;>simp[hd]
private lemma wipeout_go {n C rem d0 d1 d2 d3:Nat} {col:Nat->Nat} {b:Bool}
  (hC:C<=4) (hlt:rem<2^n) (hcol:∀x < n,rem.testBit x=true->col x<C)
  (hd:DomOK4 n rem d0 d1 d2 d3 col) (hb:DomOK4 n rem d0 d1 d2 d3 col->b=true) :
  cond (Nat.beq (Nat.land (Nat.lor (Nat.lor d0 d1) (Nat.lor d2 d3)) rem) rem) b false=true:=by
 rw[wipeout_ok hC hlt hcol hd];exact hb hd
private lemma land_clr_tb {d cl x:Nat} (hx:x<16) (hd:d.testBit x=true) (hcl:cl.testBit x=false) :
  (Nat.land d (Nat.xor 65535 cl)).testBit x=true:=by
 rw[testBit_land',testBit_xor',hd,hcl,show(65535:Nat)=2^16-1 from rfl,Nat.testBit_two_pow_sub_one,decide_eq_true hx];rfl
private lemma solveRec4_complete {n C cadj active:Nat} {reqs:List (Nat×Nat×Nat)} {ri:ReqIdx} {col:Nat->Nat}
  (hC:C<=4) (hn:n<=16) (hvc:ValidColP n C cadj reqs active col) (hri:ReqIdxOK n reqs ri) :
  ∀fuel unass d0 d1 d2 d3 a0 a1 a2 a3,SubMask unass active ->
   DomOK4 n unass d0 d1 d2 d3 col->ValOK4 n active unass a0 a1 a2 a3 col ->
   solveRec4 fuel n C cadj ri unass d0 d1 d2 d3 a0 a1 a2 a3=true:=by
 intro f;induction f with
 | zero=>intros;rfl
 | succ f ih=>
  intro u d0 d1 d2 d3 a0 a1 a2 a3 hs hd hv;unfold solveRec4;dsimp only
  by_cases u0:u=0;· subst u0;simp
  rw[beq_false_of_ne u0,Bool.cond_false,forceN_eq]
  obtain⟨bl,bu⟩:=@pickVar4_spec cadj _ d0 d1 d2 d3 _ hn u0 (sub_lt2 hvc.1 hs)
  set b:=pickVar4 cadj u d0 d1 d2 d3 n;set bitB:=Nat.shiftLeft 1 b
  set rem:=Nat.xor u bitB;set nbRem:=Nat.land (getCadj cadj b) rem;rw[forceN_eq,forceN_eq,forceN_eq]
  have rb x:=testBit_xor_bit (x:=x) bu
  have rs:SubMask rem active:=λx hx=>hs x (by rw[rb,Bool.and_eq_true]at hx;exact hx.1)
  have tr:∀l,col b<l->l<=C ->
    tryC4 (solveRec4 f n C cadj ri) rem nbRem bitB (b16Get ri.1 b) (b16Get ri.2 b) d0 d1 d2 d3 a0 a1 a2 a3 l=true:=λl=>by
   induction l with| zero=>intro h;omega| succ c ihc=>
    intro hlt hle;unfold tryC4;dsimp only;by_cases e:c=col b
    ·subst e;have hdb:=hd b bl bu
     rw[beq_false_of_ne λh0=>by have:=congrArg (·.testBit b) h0;simp[bitB,hdb]at this,Bool.cond_false]
     suffices tryColor4 (solveRec4 f n C cadj ri) rem nbRem bitB (b16Get ri.1 b) (b16Get ri.2 b) d0 d1 d2 d3 a0 a1 a2 a3 (col b)=true by rw[this];rfl
     unfold tryColor4;dsimp only;rw[forceN_eq];have hc4:col b<4:=by omega
     have haK k (hk:k<4) x (hx:(colMask a0 a1 a2 a3 k).testBit x=true):x<n/\active.testBit x=true/\col x=k:=
      let⟨h1,h2,_,h4⟩:=(hv k hk x).mp hx;⟨h1,h2,h4⟩
     set tU:=cond (or (Nat.beq (col b) 3) (Nat.beq (colMask a0 a1 a2 a3 (col b)) 0)) 0 (gatherT (colMask a0 a1 a2 a3 (col b)) (b16Get ri.1 b) 0)
     have htU:∀t,tU.testBit t=true->active.testBit t=true->col t<=col b:=by
      dsimp only[tU];cases or (Nat.beq (col b) 3) (Nat.beq (colMask a0 a1 a2 a3 (col b)) 0)
      ·exact gatherT_spec hvc (hs b bu) rfl (haK _ hc4) (hri.1 b bl) 0 (by simp)
      ·intro _ ht;simp at ht
     have hgt0:Nat.land tU (cond (Nat.beq (col b) 0) (Nat.lor a1 (Nat.lor a2 a3))
       (cond (Nat.beq (col b) 1) (Nat.lor a2 a3) (cond (Nat.beq (col b) 2) a3 0)))=0:=
      Nat.eq_of_testBit_eq λx=>by
       rw[testBit_land',Nat.zero_testBit];cases ht:tU.testBit x;· rfl
       have hfa k (hk:k<4) (hgt:col b<k):(colMask a0 a1 a2 a3 k).testBit x=false:=
        Bool.eq_false_iff.mpr λh=>by have:=haK k hk x h;have:=htU x ht this.2.1;omega
       rcases lt4_cases hc4 with hc|hc|hc|hc
       ·simp[hc,beq_dec,testBit_lor',Bool.or_eq_false_iff];exact⟨hfa 1 (by decide) (by omega),hfa 2 (by decide) (by omega),hfa 3 (by decide) (by omega)⟩
       ·simp[hc,beq_dec,testBit_lor',Bool.or_eq_false_iff];exact⟨hfa 2 (by decide) (by omega),hfa 3 (by decide) (by omega)⟩
       ·simp[hc,beq_dec];exact hfa 3 (by decide) (by omega)
       ·simp[hc,beq_dec]
     rw[hgt0,Nat.beq_refl,Bool.not_true,Bool.cond_false];simp only[forceN_eq]
     refine wipeout_go hC (sub_lt2 hvc.1 rs) (λx hx h=>hvc.2.1 x hx (rs x h)) (λx hx hrx=> ?_) λhd'=>
      ih rem _ _ _ _ _ _ _ _ rs hd' λk hk x=>by
       rw[colMask_lor a0 a1 a2 a3 (col b) bitB k hc4 hk];split_ifs with hkc
       ·subst hkc;rw[testBit_lor',Bool.or_eq_true,shl1_tb,decide_eq_true_eq,hv _ hk x,rb]
        by_cases hbx:x=b;subst hbx;simp[bl,hs b bu,bu];simp[hbx,Ne.symm hbx]
       ·rw[hv k hk x,rb];by_cases hbx:x=b;subst hbx;simp[bu,Ne.symm hkc];simp[hbx]
     have hax:=rs x hrx;have hdx:=hd x hx (by rw[rb,Bool.and_eq_true]at hrx;exact hrx.1)
     have hnbF (he:col x=col b):nbRem.testBit x=false:=by
      rw[testBit_land',hrx,Bool.and_true];exact Bool.eq_false_iff.mpr λh=>hvc.2.2.1 b x bl hx (hs b bu) hax (by rwa[bitTest_eq]) he.symm
     have htUF (hgt:col b<col x):tU.testBit x=false:=Bool.eq_false_iff.mpr λht=>by have:=htU x ht hax;omega
     have hgc k (hk:k<4) (h1:k<col b) (h2:col x=k):=gatherClr_spec hvc (hs b bu) h1 (haK k hk) (hri.2 b bl) 0 x hax h2 (Nat.zero_testBit x)
     rcases lt4_cases (Nat.lt_of_lt_of_le (hvc.2.1 x hx hax) hC)with hx'|hx'|hx'|hx' <;>
     rcases lt4_cases hc4 with hb'|hb'|hb'|hb' <;>
     simp only[colMask,hx',hb',Nat.beq,Nat.ble,Bool.cond_true,Bool.cond_false]at hdx ⊢ <;>
     exact land_clr_tb (by omega) hdx (by first| exact hnbF (by omega)| exact htUF (by omega)| exact hgc 0 (by decide) (by omega) (by omega)| exact hgc 1 (by decide) (by omega) (by omega)| exact hgc 2 (by decide) (by omega) (by omega))
    ·have h:=ihc (by omega) (by omega);unfold tryC4 at h;rw[h]
     cases Nat.beq (Nat.land (colMask d0 d1 d2 d3 c) bitB) 0<;>cases tryColor4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _<;>rfl
  exact tr C (hvc.2.1 b bl (hs b bu)) (Nat.le_refl C)
theorem canSolvePI_complete {n C cadj active:Nat} {reqs:List (Nat×Nat×Nat)} {ri:ReqIdx} {col:Nat->Nat}
  (hvc:ValidColP n C cadj reqs active col) (hri:ReqIdxOK n reqs ri) :
  canSolvePI n C cadj ri active=true:=by
 unfold canSolvePI;cases g:or (Nat.ble 5 C) (Nat.ble 17 n);swap;rfl
 rw[Bool.cond_false];obtain⟨h4,h16⟩:=guard_le g
 by_cases c0:C=0
 ·subst c0;simp[show active=0 from Nat.eq_of_testBit_eq λk=>by
   rw[Nat.zero_testBit];by_cases hk:k<n
   cases a:active.testBit k;rfl;have:=hvc.2.1 k hk a;omega
   exact testBit_eq_false_of_lt_pow hvc.1 (Nat.le_of_not_lt hk)]
 rw[beq_false_of_ne c0,Bool.cond_false];by_cases c1:C=1
 ·subst c1;simp[Nat.beq_refl,Bool.cond_true]
  have no:∀m≤n,noEdgeP cadj active m=true:=λm=>by
   induction m with| zero=>exact λ_=>rfl| succ v ih=>
    intro hm;unfold noEdgeP;dsimp
    cases b:and (bitTest active v) (not (Nat.beq (Nat.land (getCadj cadj v) active) 0));· exact ih (by omega)
    simp only[Bool.and_eq_true,Bool.not_eq_true',bitTest_eq]at b
    obtain⟨w,hw⟩:=exists_testBit_of_ne_zero (m:=Nat.land (getCadj cadj v) active) λe=>by rw[e]at b;cases b.2
    simp at hw;have wl:=lt_of_testBit hvc.1 hw.2
    have:=hvc.2.2.1 v w (by omega) wl b.1 hw.2 (by rw[bitTest_eq];exact hw.1)
    have:=hvc.2.1 v (by omega) b.1;have:=hvc.2.1 w wl hw.2;omega
  exact no n (Nat.le_refl n)
 rw[beq_false_of_ne c1,Bool.cond_false,forceN_eq,forceN_eq]
 refine solveRec4_complete h4 h16 hvc hri (Nat.add n 1) active _ _ _ _ 0 0 0 0 (λ_ h=>h) (λx hx hax=> ?_) (λc hc x=> ?_)
 ·have:=hvc.2.1 x hx hax
  rcases lt4_cases (by omega:col x<4)with h|h|h|h<;>simp[colMask,h,Nat.beq,hax]<;>(split_ifs<;>first| exact hax| omega)
 ·rcases lt4_cases hc with rfl|rfl|rfl|rfl<;>(simp[colMask,Nat.beq];intro _ h1 h2;rw[h1]at h2;cases h2)
theorem canMergePI_complete {n C cadj active ii jj:Nat} {reqs:List (Nat×Nat×Nat)} {ri:ReqIdx} {col:Nat->Nat}
  (hvc:ValidColP n C cadj reqs active col) (hri:ReqIdxOK n reqs ri)
  (hi_lt:ii<n) (hj_lt:jj<n) (hne:ii≠jj)
  (hi_a:active.testBit ii=true) (hj_a:active.testBit jj=true) (heq:col ii=col jj) :
  canMergePI n C cadj ri active ii jj=true:=by
 unfold canMergePI;cases g:or (Nat.ble 5 C) (Nat.ble 17 n);swap;rfl
 rw[Bool.cond_false];obtain⟨h4,h16⟩:=guard_le g;have ci:=hvc.2.1 ii hi_lt hi_a
 have ne:bitTest (getCadj cadj ii) jj=false:=Bool.eq_false_iff.mpr λh=>hvc.2.2.1 ii jj hi_lt hj_lt hi_a hj_a h heq
 rw[beq_false_of_ne (by omega:C≠0),ne,Bool.or_false,Bool.cond_false];simp only[forceN_eq]
 set bitI:=Nat.shiftLeft 1 ii;set bitJ:=Nat.shiftLeft 1 jj;set bitIJ:=Nat.lor bitI bitJ
 set rm:=Nat.xor active bitIJ;set nb:=Nat.lor (getCadj cadj ii) (getCadj cadj jj)
 set nbRem:=Nat.land nb rm;set tU:=gatherT bitJ (b16Get ri.1 ii) 0
 set d1:=cond (Nat.ble 2 C) rm 0;set d2:=cond (Nat.ble 3 C) rm 0;set d3:=cond (Nat.ble 4 C) rm 0
 have rb (x:Nat):rm.testBit x=(active.testBit x&&decide (x≠ii)&&decide (x≠jj)):=by
  simp only[rm,bitIJ,bitI,bitJ,testBit_xor',testBit_lor',shl1_tb]
  by_cases hxi:x=ii;subst hxi;simp[hi_a];by_cases hxj:x=jj;subst hxj;simp[hj_a,hne.symm];simp[hxi,hxj,Ne.symm hxi,Ne.symm hxj]
 have rs:SubMask rm active:=λx hx=>by rw[rb,Bool.and_eq_true,Bool.and_eq_true]at hx;exact hx.1.1
 have htU:∀t,tU.testBit t=true->active.testBit t=true->col t<=col ii:=
  gatherT_spec hvc hi_a rfl (λx hx=>by dsimp only[bitJ]at hx;rw[shl1_tb,decide_eq_true_eq]at hx;subst hx;exact⟨hj_lt,hj_a,heq.symm⟩) (hri.1 ii hi_lt) 0 (by simp)
 have lp:∀l,col ii<l->l<=C->canMergeLoop4 n C cadj ri rm nbRem bitIJ tU rm d1 d2 d3 l=true:=λl=>by
  induction l with| zero=>intro h;omega| succ c ih=>
   intro hlt hle;unfold canMergeLoop4;dsimp only;by_cases e:c=col ii
   ·subst e;simp only[forceN_eq];have hc4:col ii<4:=by omega
    refine(λ{a b:Bool} (h:a=true)=>by rw[h];rfl:∀{a b:Bool},a=true->cond a true b=true) ?_
    refine wipeout_go h4 (sub_lt2 hvc.1 rs) (λx hx h=>hvc.2.1 x hx (rs x h)) (λx hx hrx=> ?_) λhd'=>
     solveRec4_complete h4 h16 hvc hri (Nat.add n 1) rm _ _ _ _ _ _ _ _ rs hd' λk hk x=>by
      rw[colMask_upd 0 0 0 0 (col ii) bitIJ k hc4 hk,show colMask 0 0 0 0 k=0 by rcases lt4_cases hk with rfl|rfl|rfl|rfl<;>rfl]
      split_ifs with hkc
      ·subst hkc;simp only[bitIJ,bitI,bitJ,testBit_lor',shl1_tb,Bool.or_eq_true,decide_eq_true_eq,rb]
       by_cases hxi:x=ii;subst hxi;simp[hi_lt,hi_a]
       by_cases hxj:x=jj;subst hxj;simp[hj_lt,hj_a,heq]
       simp[hxi,hxj,Ne.symm hxi,Ne.symm hxj];intro _ ha hna _;rw[ha]at hna;cases hna
      ·simp only[Nat.zero_testBit,Bool.false_eq_true,false_iff];rintro⟨_,ha,hr,hcx⟩;rw[rb]at hr
       by_cases hxi:x=ii;subst hxi;exact hkc hcx.symm
       by_cases hxj:x=jj;subst hxj;exact hkc (heq.trans hcx).symm;simp[ha,hxi,hxj]at hr
    have hax:=rs x hrx;have hcx:=hvc.2.1 x hx hax
    have hnbF (heq':col x=col ii):nbRem.testBit x=false:=by
     rw[testBit_land',hrx,Bool.and_true,testBit_lor',Bool.or_eq_false_iff]
     exact⟨Bool.eq_false_iff.mpr λh=>hvc.2.2.1 ii x hi_lt hx hi_a hax (by rwa[bitTest_eq]) heq'.symm,
        Bool.eq_false_iff.mpr λh=>hvc.2.2.1 jj x hj_lt hx hj_a hax (by rwa[bitTest_eq]) (heq.symm.trans heq'.symm)⟩
    have htUF (hgt:col ii<col x):tU.testBit x=false:=Bool.eq_false_iff.mpr λht=>by have:=htU x ht hax;omega
    rcases lt4_cases (by omega:col x<4)with hx'|hx'|hx'|hx' <;>
    rcases lt4_cases hc4 with hb'|hb'|hb'|hb' <;>
    simp only[colMask,hx',hb',Nat.beq,Nat.ble,Bool.cond_true,Bool.cond_false] <;>
    exact land_clr_tb (by omega)
     (by first| exact hrx| (dsimp only[d1,d2,d3];rw[Nat.ble_eq.mpr (by omega)];exact hrx))
     (by first| exact Nat.zero_testBit x| exact hnbF (by omega)| exact htUF (by omega))
   ·have hih:=ih (by omega) (by omega);unfold canMergeLoop4 at hih;rw[forceN_eq,forceN_eq,forceN_eq,forceN_eq,hih]
    cases cond _ _ false<;>rfl
 exact lp C ci (Nat.le_refl C)
private lemma law_to_validColP {nv goal C cadj active:Nat} {ws:List Nat}
   {reqs:List (Nat×Nat×Nat)} {A:Finset Nat} {f:Nat->Nat}
   (hws16:ws.length<=16) (hcadj:GoodCadj nv goal ws cadj) (hreqs:GoodReqs nv goal ws reqs)
   (hact:active<2^ws.length) (hA:∀i < ws.length,active.testBit i=true->listGetN ws i∈A)
   (hbnd:∀v∈A,f v<C) (hlaw:signedOrderLawOnNv nv A ws.toFinset goal f) :
   ValidColP ws.length C cadj reqs active (λi=>f (listGetN ws i)):=
 ⟨hact,λv hv hva=>hbnd _ (hA v hv hva),
  λv w hv hw hva hwa hce=>(hcadj v w (by omega) (by omega) hce).2.2.2 A f hlaw (hA v hv hva) (hA w hw hwa),
  λr hr=>let⟨h1,h2,h3,_,hlawR⟩:=hreqs r hr
    ⟨h1,h2,h3,λha1 ha2 ha3 hfeq=>hlawR A f hlaw (hA _ h1 ha1) (hA _ h2 ha2) (hA _ h3 ha3) hfeq⟩⟩
private lemma allV_lt (n:Nat):Nat.sub (Nat.shiftLeft 1 n) 1<2^n:=by
 rw[shiftLeft_one_eq];change 2^n-1<2^n;exact Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
private lemma allV_testBit (n i:Nat):(Nat.sub (Nat.shiftLeft 1 n) 1).testBit i=decide (i<n):=by
 rw[shiftLeft_one_eq];change (2^n-1).testBit i=decide (i<n);exact Nat.testBit_two_pow_sub_one n i
private lemma xor_allV_lt {n i:Nat} (hi:i<n) :
  Nat.xor (Nat.sub (Nat.shiftLeft 1 n) 1) (Nat.shiftLeft 1 i)<2^n:=
 lt_two_pow_of_testBit λr hr=>by
  rw[testBit_xor',allV_testBit,decide_eq_false (by omega),shiftLeft_one_eq,Nat.testBit_two_pow,decide_eq_false (by omega)];rfl
private lemma listGetN_inj_of_nodup {ws:List Nat} (hnd:ws.Nodup) {i j:Nat}
  (hi:i<ws.length) (hj:j<ws.length) (heq:listGetN ws i=listGetN ws j):i=j:=by
 rw[listGetN_getElem hi,listGetN_getElem hj]at heq;exact(List.Nodup.getElem_inj_iff hnd).mp heq
def childSet(ws:List Nat)(ii jj z:Nat)(ka kb:Bool):Finset Nat:=
 insert z
  (if ka then(if kb then ws.toFinset else ws.toFinset.erase (listGetN ws jj))
   else(if kb then ws.toFinset.erase (listGetN ws ii)
    else(ws.toFinset.erase (listGetN ws ii)).erase (listGetN ws jj)))
theorem canSolvePI_sound {nv goal cap cadj:Nat} {ws:List Nat} {reqs:List (Nat×Nat×Nat)} {ri:ReqIdx}
  (hnd:ws.Nodup) (hws16:ws.length<=16) (hcadj:GoodCadj nv goal ws cadj) (hreqs:GoodReqs nv goal ws reqs)
  (hri:ReqIdxOK ws.length reqs ri)
  (hfalse:canSolvePI ws.length (cap+2-ws.length) cadj ri (Nat.sub (Nat.shiftLeft 1 ws.length) 1)=false) :
  ImpossibleNv nv goal cap ws.toFinset:=λ_ _ h=>by
 obtain⟨f,b,l⟩:=signed_order_live_nv h;have:=List.toFinset_card_of_nodup hnd
 exact Bool.noConfusion ((canSolvePI_complete (law_to_validColP hws16 hcadj hreqs (allV_lt ws.length)
  (λi q _=>List.mem_toFinset.mpr (listGetN_mem q)) (λv m=>by have:=b v m;omega) l) hri).symm.trans hfalse)
theorem mkReqIdx_of_goodReqs {nv goal:Nat} {ws:List Nat} {reqs:List (Nat×Nat×Nat)}
  (hws16:ws.length<=16) (hreqs:GoodReqs nv goal ws reqs):ReqIdxOK ws.length reqs (mkReqIdx reqs):=
 mkReqIdx_ok hws16 reqs λr hr=>let⟨h1,h2,h3,_⟩:=hreqs r hr;⟨h1,h2,h3⟩
theorem pord_child_00_soundI {nv goal kChild cadj ii jj op:Nat} {ws:List Nat} {reqs:List (Nat×Nat×Nat)} {ri:ReqIdx}
  (hnd:ws.Nodup) (hws16:ws.length<=16) (hcadj:GoodCadj nv goal ws cadj) (hreqs:GoodReqs nv goal ws reqs)
  (hri:ReqIdxOK ws.length reqs ri)
  (hi:ii<ws.length) (hj:jj<ws.length) (hne:ii≠jj) (hop:op<4)
  (hfresh:zN op (listGetN ws ii) (listGetN ws jj)∉ws.toFinset)
  (hkill:bitTest (getCadj cadj ii) jj=true \/
   canMergePI ws.length (kChild+3-ws.length) cadj ri (Nat.sub (Nat.shiftLeft 1 ws.length) 1) ii jj=false) :
  ImpossibleNv nv goal kChild (childSet ws ii jj (zN op (listGetN ws ii) (listGetN ws jj)) false false):=λ_ _ h=>by
 have a:=List.mem_toFinset.mpr (listGetN_mem hi);have b:=List.mem_toFinset.mpr (listGetN_mem hj)
 obtain⟨f,fb,e,l⟩:=order_step_00_nv hop a b (λe=>hne (listGetN_inj_of_nodup hnd hi hj e)) hfresh (by simpa[childSet]using h)
 rcases hkill with hedge|hfalse
 ·exact(hcadj ii jj (by omega) (by omega) hedge).2.2.2 ws.toFinset f l a b e
 ·have:=List.toFinset_card_of_nodup hnd
  exact Bool.noConfusion ((canMergePI_complete (law_to_validColP hws16 hcadj hreqs (allV_lt ws.length)
   (λi q _=>List.mem_toFinset.mpr (listGetN_mem q)) (λv m=>by have:=fb v m;omega) l) hri hi hj hne
   (by rw[allV_testBit,decide_eq_true hi]) (by rw[allV_testBit,decide_eq_true hj]) e).symm.trans hfalse)
theorem pord_child_keep_soundI {nv goal kChild cadj ii jj op:Nat} {ws:List Nat} {reqs:List (Nat×Nat×Nat)} {ri:ReqIdx}
  {ka kb:Bool} (hnd:ws.Nodup) (hws16:ws.length<=16) (hcadj:GoodCadj nv goal ws cadj) (hreqs:GoodReqs nv goal ws reqs)
  (hri:ReqIdxOK ws.length reqs ri)
  (hi:ii<ws.length) (hj:jj<ws.length) (hne:ii≠jj) (hop:op<4) (hkeep:ka=true\/kb=true)
  (hfresh:zN op (listGetN ws ii) (listGetN ws jj)∉ws.toFinset)
  (hfalse:canSolvePI ws.length (kChild+(if ka&&kb then 1 else 2)-ws.length) cadj ri
   (cond ka (cond kb (Nat.xor (Nat.xor (Nat.sub (Nat.shiftLeft 1 ws.length) 1) (Nat.shiftLeft 1 ii)) (Nat.shiftLeft 1 jj))
    (Nat.xor (Nat.sub (Nat.shiftLeft 1 ws.length) 1) (Nat.shiftLeft 1 ii)))
    (Nat.xor (Nat.sub (Nat.shiftLeft 1 ws.length) 1) (Nat.shiftLeft 1 jj)))=false) :
  ImpossibleNv nv goal kChild (childSet ws ii jj (zN op (listGetN ws ii) (listGetN ws jj)) ka kb):=by
 have hk {A:Finset Nat} {C act:Nat} {f:Nat->Nat} (ha:act<2^ws.length)
   (hA:∀i < ws.length,act.testBit i=true->listGetN ws i∈A) (hb:∀v∈A,f v<C)
   (hl:signedOrderLawOnNv nv A ws.toFinset goal f) (hf:canSolvePI ws.length C cadj ri act=false):False:=
  Bool.noConfusion ((canSolvePI_complete (law_to_validColP hws16 hcadj hreqs ha hA hb hl) hri).symm.trans hf)
 have hin {a} (ha:a<ws.length):=List.mem_toFinset.mpr (listGetN_mem ha)
 have h10 {a b o} (ha:a<ws.length) (hb:b<ws.length) (hab:a≠b) (ho:o<4)
   (hf:zN o (listGetN ws a) (listGetN ws b)∉ws.toFinset)
   (hfl:canSolvePI ws.length (kChild+2-ws.length) cadj ri (Nat.xor (Nat.sub (Nat.shiftLeft 1 ws.length) 1) (Nat.shiftLeft 1 a))=false) :
   ImpossibleNv nv goal kChild (insert (zN o (listGetN ws a) (listGetN ws b)) (ws.toFinset.erase (listGetN ws b))):=λ_ _ h=>by
  obtain⟨f,fb,l⟩:=order_step_10_nv ho (hin ha) (hin hb) (λe=>hab (listGetN_inj_of_nodup hnd ha hb e)) hf h
  have:=List.toFinset_card_of_nodup hnd
  exact hk (xor_allV_lt ha) (λi q c=>by
   rw[testBit_xor',allV_testBit,decide_eq_true q,shl1_tb]at c
   exact Finset.mem_erase.mpr ⟨λe=>by have:=listGetN_inj_of_nodup hnd q ha e;subst this;simp at c,hin q⟩)
   (λv m=>by have:=fb v m;omega) l hfl
 cases ka<;>cases kb
 ·simp at hkeep
 ·simp[childSet,Bool.false_eq_true,ite_false,ite_true,Bool.false_and,Bool.cond_false]at hfalse ⊢
  rw[zN_flip hop]at hfresh ⊢;exact h10 hj hi hne.symm (flip_flip hop).1 hfresh hfalse
 ·simp only[childSet,Bool.false_eq_true,ite_false,ite_true,Bool.and_false,Bool.cond_true,Bool.cond_false]at hfalse ⊢
  exact h10 hi hj hne hop hfresh hfalse
 ·simp only[childSet,ite_true,Bool.and_self,Bool.cond_true]at hfalse ⊢;intro _ _ h
  obtain⟨f,fb,l⟩:=order_step_11_nv hop (hin hi) (hin hj) (λe=>hne (listGetN_inj_of_nodup hnd hi hj e)) hfresh h
  have:=List.toFinset_card_of_nodup hnd
  exact hk (lt_two_pow_of_testBit λr hr=>by rw[testBit_xor',testBit_eq_false_of_lt_pow (xor_allV_lt hi) hr,shl1_tb,decide_eq_false (by omega)];rfl)
   (λi q c=>by
    rw[testBit_xor',testBit_xor',allV_testBit,decide_eq_true q,shl1_tb,shl1_tb]at c
    exact Finset.mem_erase.mpr ⟨λe=>by
     have:=listGetN_inj_of_nodup hnd q hj e;subst this;simp at c;exact hne c,
     Finset.mem_erase.mpr ⟨λe=>by have:=listGetN_inj_of_nodup hnd q hi e;subst this;simp at c;exact hne c.symm,hin q⟩⟩)
   (λv m=>by have:=fb v m;omega) l hfalse
abbrev QS01:=Nat×Nat×Nat×Nat×Nat×Nat×List Nat
abbrev QS01D:=Nat×Nat×Nat×Nat×Nat×Nat×List Nat
abbrev QS11:=Nat×Bool×Nat×List Nat
abbrev QNoZFast:=Bool×Bool×Nat×Nat
abbrev ColPrepD:=Nat×Nat×List Nat
def emptyQNoZ:QNoZFast:=(false,false,65535,0)
def bloomIdx(x:Nat):Nat:=
 Nat.mod (Nat.sub (Nat.add (Nat.mod x 257) 257) (Nat.mod (Nat.land x 0xffffffff) 257)) 257
noncomputable def mkBloom(dD:Nat)(pmD:List Nat):Nat:=
 @List.rec Nat (λ_=>Nat) 0
  (λmD _ ih=>Nat.lor ih (Nat.lor (Nat.shiftLeft 1 (bloomIdx mD)) (Nat.shiftLeft 1 (bloomIdx (Nat.xor dD mD))))) pmD
noncomputable def addG1(cM notCM:Nat)(n acc:Nat):Nat:=
 @Nat.rec (λ_=>Nat->Nat) (λa=>a)
  (λi ih a=>cond (bitTest cM i) (forceN (Nat.lor a (Nat.shiftLeft notCM (Nat.mul i 16))) λa'=>ih a') (ih a))
  n acc
noncomputable def detList{β:Type}(l:List Nat)(k:List Nat->β):β:=
 @List.rec Nat (λ_=>(List Nat->β)->β) (λc=>c [])
  (λx _ ih c=>mkDet x λxd=>ih λr=>c (xd::r)) l k
theorem detList_eq{β:Type}(l:List Nat)(k:List Nat->β):detList l k=k (l.map detVal):=by
 induction l generalizing k with| nil=>rfl| cons x _ ih=>unfold detList;dsimp;rw[mkDet_eq];exact ih _
theorem selectLive_map(m:Nat)(f:Nat->Nat)(l:List Nat):
  selectLive m (l.map f)=(selectLive m l).map f:=by
 induction l generalizing m with
 | nil=>rfl
 | cons a _ ih=>simp only[selectLive,List.map_cons];cases Nat.beq (Nat.land m 1) 1<;>simp[ih]
noncomputable def subcubeD{β:Type}(loDB hiDB:B16 Nat)(nv zM oM:Nat)(k:Nat->β):β:=
 mkDet (maskC nv) λinit=>
 @Nat.rec (λ_=>Nat->β) (λa=>detS a k)
  (λu ih a=>
   cond (not (Nat.beq (Nat.land zM (Nat.shiftLeft 1 u)) 0))
    (forceN (Nat.land a (b16Get loDB u)) λa'=>ih a')
    (cond (not (Nat.beq (Nat.land oM (Nat.shiftLeft 1 u)) 0))
     (forceN (Nat.land a (b16Get hiDB u)) λa'=>ih a') (ih a)))
  nv init
noncomputable def mkPm0D{β:Type}(hiDB:B16 Nat)(nv dD fixM:Nat)(k:List Nat->β):β:=
 @Nat.rec (λ_=>List Nat->β) (λacc=>k acc)
  (λu ih acc=>
   cond (not (Nat.beq (Nat.land fixM (Nat.shiftLeft 1 u)) 0)) (ih acc)
    (forceN (Nat.land (b16Get hiDB u) dD) λraw=>detS raw λmD=>ih (mD::acc)))
  nv []
noncomputable def prepColsD {β:Type} (loDB hiDB:B16 Nat) (nv n:Nat) (cols:List (Nat×Nat×Nat))
  (k:List ColPrepD->β):β:=
 @Nat.rec (λ_=>List (Nat×Nat×Nat)->(List ColPrepD->β)->β) (λ_ c=>c [])
  (λ_ ih cs c=>
   match cs with
   | []=>c []
   | (zM,oM,lb)::rest=>
    forceN zM λzM'=>forceN oM λoM'=>forceN lb λlb'=>
    forceN (Nat.lor zM' oM') λfixM=>
    subcubeD loDB hiDB nv zM' oM' λdD=>
    mkPm0D hiDB nv dD fixM λpm0D=>
    ih rest λr=>c ((lb',dD,pm0D)::r))
  n cols k
noncomputable def scanMasksD0 {β:Type} (dD:Nat) (pmD wsD:List Nat) (idx c0 cM uM:Nat)
  (k:Nat->Nat->Nat->β):β:=
 @List.rec Nat (λ_=>Nat->Nat->Nat->Nat->β) (λ_ a b e=>k a b e)
  (λwD _ ih i c0' cM' uM'=>
   forceN (Nat.land wD dD) λraw=>
   cond (or (isZeroS raw) (eqS dD raw))
    (forceN (Nat.add c0' 1) λnc0=>forceN (Nat.lor cM' (Nat.shiftLeft 1 i)) λncM=>ih (Nat.add i 1) nc0 ncM uM')
    (detS raw λmD=>
     cond (navailNonConstD dD pmD mD) (ih (Nat.add i 1) c0' cM' uM')
      (forceN (Nat.lor uM' (Nat.shiftLeft 1 i)) λnuM=>ih (Nat.add i 1) c0' cM' nuM)))
  wsD idx c0 cM uM
noncomputable def buildPoolD {β:Type} (dD:Nat) (gates:List (Nat×Nat×Nat)) (paidMask:Nat)
  (bankD:List Nat) (gIdx:Nat) (pmD:List Nat) (paid:Nat) (k:List Nat->Nat->β):β:=
 @List.rec (Nat×Nat×Nat) (λ_=>Nat->Nat->List Nat->Nat->β) (λ_ _ pm pd=>k pm pd)
  (λg _ ih pM gi pm pd=>
   let a:=g.2.1;let b:=g.2.2
   cond (Nat.beq (Nat.land pM 1) 0) (ih (Nat.shiftRight pM 1) (Nat.add gi 1) pm pd)
    (cond (and (Nat.ble (Nat.add a 1) gi) (Nat.ble (Nat.add b 1) gi))
     (forceN (Nat.land (listGetN bankD gi) dD) λrawZ=>
      cond (or (isZeroS rawZ) (eqS dD rawZ)) (ih (Nat.shiftRight pM 1) (Nat.add gi 1) pm pd)
       (detS rawZ λmz=>
        cond (navailNonConstD dD pm mz) (ih (Nat.shiftRight pM 1) (Nat.add gi 1) pm pd)
         (forceN (Nat.land (listGetN bankD a) dD) λrawA=>
          cond (or (or (isZeroS rawA) (eqS dD rawA)) (detS rawA λma=>navailNonConstD dD pm ma))
           (forceN (Nat.land (listGetN bankD b) dD) λrawB=>
            cond (or (or (isZeroS rawB) (eqS dD rawB)) (detS rawB λmb=>navailNonConstD dD pm mb))
             (ih (Nat.shiftRight pM 1) (Nat.add gi 1) (mz::pm) (Nat.add pd 1))
             (ih (Nat.shiftRight pM 1) (Nat.add gi 1) pm pd))
           (ih (Nat.shiftRight pM 1) (Nat.add gi 1) pm pd))))
     (ih (Nat.shiftRight pM 1) (Nat.add gi 1) pm pd)))
  gates paidMask gIdx pmD paid
noncomputable def addQSS {β:Type} (allV dD lb lo c0 cM uM:Nat) (pmD:List Nat)
  (qps:List QS01D) (qnoZ:QNoZFast) (q11:List QS11) (k11:Nat)
  (k:List QS01D->QNoZFast->List QS11->Nat->β):β:=
 forceN (Nat.add lb c0) λhi=>
 cond (Nat.ble lo hi)
  (forceB (Nat.beq uM 0) λisAv=>
   forceB (Nat.ble (Nat.succ lo) hi) λhasSlack=>
   forceB (or isAv (Nat.ble (popcnt16 uM) 2)) λneedQps=>
   forceN (cond (and hasSlack needQps) (mkBloom dD pmD) 0) λbl=>
   let qps':=cond needQps ((dD,hi,lo,cM,uM,bl,pmD)::qps) qps
   cond isAv
    (let(kAll,k01,g2I,g1K):=qnoZ
     let q11':=(dD,not hasSlack,bl,pmD)::q11
     cond (Nat.ble (Nat.add lo 2) hi)
      (cond (Nat.ble (Nat.add lo 3) hi)
       (k qps' (true,true,g2I,g1K) q11' allV)
       (forceN (Nat.land g2I cM) λg2I'=>k qps' (kAll,true,g2I',g1K) q11' allV))
      (cond hasSlack
       (forceN (Nat.xor 65535 (Nat.land cM 65535)) λnotCM=>
        forceN (addG1 cM notCM 16 g1K) λg1K'=>
        forceN (Nat.lor k11 cM) λk11'=>
        k qps' (kAll,k01,g2I,g1K') q11' k11')
       (k qps' qnoZ q11' k11)))
    (k qps' qnoZ q11 k11))
  (k qps qnoZ q11 k11)
noncomputable def scanAutoTierD {β:Type} (nv kChild allV fullM autoCnt:Nat) (gates:List (Nat×Nat×Nat))
  (bankD wsD:List Nat) (prepped:List ColPrepD)
  (qps0:List QS01D) (qnoZ0:QNoZFast) (q110:List QS11) (k110:Nat)
  (k:List QS01D->QNoZFast->List QS11->Nat->β):β:=
 @Nat.rec (λ_=>List ColPrepD->List QS01D->QNoZFast->List QS11->Nat->β)
  (λ_ q qn q1 k1=>k q qn q1 k1)
  (λ_ ih cs q qn q1 k1=>
   match cs with
   | []=>k q qn q1 k1
   | (lb,dD,pm0D)::rest=>
    scanMasksD0 dD pm0D wsD 0 0 0 0 λc0 cM uM=>
    addQSS allV dD lb kChild c0 cM uM pm0D q qn q1 k1 λq' qn' q1' k1'=>
    cond (and (not (Nat.beq uM 0)) (Nat.ble (Nat.add kChild 1) (Nat.add lb c0)))
     (buildPoolD dD gates fullM bankD nv pm0D 0 λpmF pdF=>
      cond (Nat.beq pdF 0) (ih rest q' qn' q1' k1')
       (scanMasksD0 dD pmF wsD 0 0 0 0 λc0F cMF uMF=>
        forceN (Nat.add kChild pdF) λloF=>
        addQSS allV dD lb loF c0F cMF uMF pmF q' qn' q1' k1' λq'' qn'' q1'' k1''=>
        ih rest q'' qn'' q1'' k1''))
     (ih rest q' qn' q1' k1'))
  autoCnt prepped qps0 qnoZ0 q110 k110
noncomputable def buildExpHintsDGo {β:Type} (loDB hiDB:B16 Nat) (cols:Array (Nat×Nat×Nat))
  (nv kChild allV:Nat) (gates:List (Nat×Nat×Nat)) (bankD wsD:List Nat)
  (hsExp:List (Nat×Nat)) (q0:List QS01D) (qn0:QNoZFast) (q10:List QS11) (k10:Nat)
  (k:List QS01D->QNoZFast->List QS11->Nat->β):β:=
 @List.rec (Nat×Nat) (λ_=>List QS01D->QNoZFast->List QS11->Nat->β)
  (λq qn q1 k1=>k q qn q1 k1)
  (λh _ ih q qn q1 k1=>
   cond (Nat.ble (Nat.add h.1 1) cols.size)
    (match cols.getD h.1 (0,0,0)with
     | (zM,oM,lb)=>
      forceN zM λzM'=>forceN oM λoM'=>forceN lb λlb'=>
      forceN (Nat.lor zM' oM') λfixM=>
      subcubeD loDB hiDB nv zM' oM' λdD=>
      mkPm0D hiDB nv dD fixM λpm0D=>
      buildPoolD dD gates h.2 bankD nv pm0D 0 λpm paid=>
      scanMasksD0 dD pm wsD 0 0 0 0 λc0 cM uM=>
      forceN (Nat.add kChild paid) λlo=>
      addQSS allV dD lb' lo c0 cM uM pm q qn q1 k1 λq' qn' q1' k1'=>
      ih q' qn' q1' k1')
    (ih q qn q1 k1))
  hsExp q0 qn0 q10 k10
def checkNoZFast(ii jj bitIJ:Nat)(ka kb:Bool)(qn:QNoZFast):Bool:=
 let(kAll,k01,g2I,g1K):=qn
 cond kAll true
  (cond (or ka kb)
   (cond k01 true (cond ka (bitTest (getCadj g1K ii) jj) (bitTest (getCadj g1K jj) ii)))
   (and k01 (not (Nat.beq (Nat.land g2I bitIJ) bitIJ))))
noncomputable def checkWithZListD2(zD bitI bitJ keepM:Nat)(ka kb:Bool)(l:List QS01D):Bool:=
 @List.rec QS01D (λ_=>Bool) false
  (λq _ ih=>
   let dD:=q.1;let hiBase:=q.2.1;let lo:=q.2.2.1
   let cM:=q.2.2.2.1;let uM:=q.2.2.2.2.1;let bl:=q.2.2.2.2.2.1;let pmD:=q.2.2.2.2.2.2
   cond (Nat.beq (Nat.land uM keepM) 0)
    (let lossI:=cond ka 0 (cond (Nat.beq (Nat.land cM bitI) 0) 0 1)
     let lossJ:=cond kb 0 (cond (Nat.beq (Nat.land cM bitJ) 0) 0 1)
     let hi:=Nat.sub (Nat.sub hiBase lossI) lossJ
     cond (Nat.ble lo hi)
      (forceN (Nat.land zD dD) λraw=>
       cond (or (isZeroS raw) (eqS dD raw)) true
        (cond (Nat.ble (Nat.succ lo) hi)
         (cond (bitTest bl (bloomIdx raw))
          (detS raw λmzD=>cond (navailNonConstD dD pmD mzD) true ih) ih)
         ih))
      ih)
    ih)
  l
noncomputable def fastCost11ListD2(zD:Nat)(l:List QS11):Bool:=
 @List.rec QS11 (λ_=>Bool) false
  (λq _ ih=>
   let dD:=q.1;let isTight:=q.2.1;let bl:=q.2.2.1;let pmD:=q.2.2.2
   forceN (Nat.land zD dD) λraw=>
   cond (or (isZeroS raw) (eqS dD raw)) true
    (cond isTight ih
     (cond (bitTest bl (bloomIdx raw))
      (detS raw λmzD=>cond (navailNonConstD dD pmD mzD) true ih) ih)))
  l
def autoCount(autoTier:Nat):Nat:=
 cond (Nat.beq autoTier 0) 0 (cond (Nat.beq autoTier 1) 8 (cond (Nat.beq autoTier 2) 32 96))
def ColsSound(nv goal:Nat)(cols:Array (Nat×Nat×Nat)):Prop:=
 ∀(i:Nat)(hi:i<cols.size),ColLowerBound nv goal (cols[i]'hi).1 (cols[i]'hi).2.1 (cols[i]'hi).2.2
def ValidQS(nv goal kChild:Nat)(ws:List Nat)(q:QS01):Prop:=
 let(d,lb,lo,c0,cM,uM,pm):=q
 lb+c0<lo \/
 ∃(f:RowNv nv->RowNv nv)(roots:List (Wire (RowNv nv)))(p:Nat)
   (curBank:List (Wire (RowNv nv))),
  lo=kChild+p/\Reach roots p curBank/\¬Constant (restrictRows f (observeNv nv goal)) /\
  (∀q' out,Reach roots q' out->Available out (restrictRows f (observeNv nv goal))->lb<=q') /\
  (∀r,d.testBit (f r).1=true)/\(∀m∈pm,Available curBank (restrictRows f (observeNv nv m))) /\
  c0=(List.range ws.length).countP (λidx=>nconst d (Nat.land (listGetN ws idx) d)) /\
  (∀idx,cM.testBit idx=true↔idx<ws.length/\nconst d (Nat.land (listGetN ws idx) d)=true) /\
  (∀idx < ws.length,uM.testBit idx=false->navail d pm (Nat.land (listGetN ws idx) d)=true)
def ValidQSD(nv goal kChild:Nat)(ws:List Nat)(q:QS01D):Prop:=
 let(dD,hiBase,lo,cM,uM,_,pmD):=q
 ∃d lb c0 pm,dD=detVal d/\hiBase=lb+c0/\pmD=pm.map detVal /\
  ValidQS nv goal kChild ws (d,lb,lo,c0,cM,uM,pm)
def QNoZFastOK(nv goal kChild:Nat)(ws:List Nat)(qn:QNoZFast):Prop:=
 let(kAll,k01,g2I,g1K):=qn
 (kAll=true->∃d lb lo c0 cM pm,ValidQS nv goal kChild ws (d,lb,lo,c0,cM,0,pm)/\lo+3<=lb+c0) /\
 (k01=true->∃d lb lo c0 cM pm,ValidQS nv goal kChild ws (d,lb,lo,c0,cM,0,pm)/\lo+2<=lb+c0) /\
 (∀i < ws.length,g2I.testBit i=false ->
  ∃d lb lo c0 cM pm,ValidQS nv goal kChild ws (d,lb,lo,c0,cM,0,pm)/\lo+2<=lb+c0/\cM.testBit i=false) /\
 (∀i < ws.length,∀j < ws.length,bitTest (getCadj g1K i) j=true ->
  ∃d lb lo c0 cM pm,ValidQS nv goal kChild ws (d,lb,lo,c0,cM,0,pm)/\lo+1<=lb+c0/\cM.testBit i=true/\cM.testBit j=false)
def QSBufOK (nv goal kChild:Nat) (ws:List Nat)
  (qps:List QS01D) (qnoZ:QNoZFast) (q11:List QS11) (k11:Nat):Prop:=
 (∀q∈qps,ValidQSD nv goal kChild ws q)/\QNoZFastOK nv goal kChild ws qnoZ /\
 (∀q∈q11,∃d lb lo c0 cM pm,q.1=detVal d/\q.2.2.2=pm.map detVal /\
  ValidQS nv goal kChild ws (d,lb,lo,c0,cM,0,pm)/\lo<=lb+c0/\(q.2.1=false->lo+1<=lb+c0)) /\
 (∀idx < ws.length,k11.testBit idx=true ->
  ∃d lb lo c0 cM pm,ValidQS nv goal kChild ws (d,lb,lo,c0,cM,0,pm) /\
   (lo+2<=lb+c0\/(lo+1<=lb+c0/\cM.testBit idx=true)))
def ColPrepOK(nv goal:Nat)(cp:ColPrepD):Prop:=
 let(lb,dD,pm0D):=cp
 ∃(zM oM:Nat)(pm0:List Nat),ColLowerBound nv goal zM oM lb/\dD=detVal (subcubeNv nv zM oM)/\pm0D=pm0.map detVal /\
  ∀m∈pm0,∃u < nv,(Nat.lor zM oM).testBit u=false/\m=Nat.land (hiC nv u) (subcubeNv nv zM oM)
private lemma restrict_land_eq {nv d w:Nat} {f:RowNv nv->RowNv nv}
  (hd:∀r,d.testBit (f r).1=true) :
  restrictRows f (observeNv nv (Nat.land w d))=restrictRows f (observeNv nv w):=by
 funext r;simp[restrictRows,observeNv,hd r]
private lemma nconst_sound {nv d m:Nat} {f:RowNv nv->RowNv nv}
  (hd:∀r,d.testBit (f r).1=true) (h:nconst d m=true) :
  Constant (restrictRows f (observeNv nv m)):=by
 rcases(nconst_iff d m).mp h with rfl|rfl
 ·exact⟨false,by funext r;simp[restrictRows,observeNv]⟩
 ·exact⟨true,by funext r;simp[restrictRows,observeNv,hd r]⟩
private lemma navail_sound {nv d m:Nat} {pm:List Nat} {f:RowNv nv->RowNv nv}
  {curBank:List (Wire (RowNv nv))} (hd:∀r,d.testBit (f r).1=true)
  (hpm:∀x∈pm,Available curBank (restrictRows f (observeNv nv x))) (h:navail d pm m=true) :
  Available curBank (restrictRows f (observeNv nv m)):=by
 cases c:nconst d m;swap;exact Or.inr (Or.inl (nconst_sound hd c))
 rcases(navail_iff d pm m).mp h with rfl|rfl|hm|hi
 ·simp[nconst]at c
 ·simp[nconst]at c
 ·exact hpm m hm
 ·rw[show restrictRows f (observeNv nv m)=inv (restrictRows f (observeNv nv (Nat.xor d m))) from
   funext λr=>by simp only[restrictRows,observeNv,inv,testBit_xor',hd r];cases m.testBit (f r).1<;>rfl]
  exact avail_inv (hpm _ hi)
private lemma subcubeD_eq {β:Type} {loDB hiDB:B16 Nat} {nv zM oM:Nat}
  (hlo:∀u < nv,unS (b16Get loDB u)=loC nv u) (hhi:∀u < nv,unS (b16Get hiDB u)=hiC nv u)
  (k:Nat->β):subcubeD loDB hiDB nv zM oM k=k (detVal (subcubeNv nv zM oM)):=by
 have go:∀v acc accR,v<=nv->unS acc=accR ->
   @Nat.rec (λ_=>Nat->β) (λa=>detS a k)
    (λu ih a=>cond (not (Nat.beq (Nat.land zM (Nat.shiftLeft 1 u)) 0))
     (forceN (Nat.land a (b16Get loDB u)) λa'=>ih a')
     (cond (not (Nat.beq (Nat.land oM (Nat.shiftLeft 1 u)) 0))
      (forceN (Nat.land a (b16Get hiDB u)) λa'=>ih a') (ih a))) v acc =
   k (detVal (subcubeGo nv zM oM v accR)):=λv=>by
  induction v with
  | zero=>intro _ _ _ hu;change detS _ k=_;rw[detS_eq,hu];rfl
  | succ u ih=>
   intro acc accR hv hu;dsimp only;rw[subcubeGo,testBit_eq_land_shift,testBit_eq_land_shift]
   cases hz:zM.testBit u<;>simp only[Bool.cond_true,Bool.cond_false,Bool.false_eq_true,ite_true,ite_false]
   ·cases ho:oM.testBit u<;>simp only[Bool.cond_true,Bool.cond_false,Bool.false_eq_true,ite_true,ite_false]
    ·exact ih acc accR (by omega) hu
    ·rw[forceN_eq];exact ih _ _ (by omega) (by rw[unS_land,hu,hhi u (by omega)])
   ·rw[forceN_eq];exact ih _ _ (by omega) (by rw[unS_land,hu,hlo u (by omega)])
 unfold subcubeD subcubeNv;rw[mkDet_eq];exact go nv _ _ (Nat.le_refl nv) (unS_detVal _)
private lemma mkPm0D_spec {β:Type} {hiDB:B16 Nat} {nv d fx:Nat}
  (hhi:∀u < nv,unS (b16Get hiDB u)=hiC nv u) :
  ∃pm0:List Nat,(∀k:List Nat->β,mkPm0D hiDB nv (detVal d) fx k=k (pm0.map detVal)) /\
   (∀m∈pm0,∃u < nv,fx.testBit u=false/\m=Nat.land (hiC nv u) d):=by
 have go:∀v (acc:List Nat),v<=nv ->
   (∀m∈acc,∃u < nv,fx.testBit u=false/\m=Nat.land (hiC nv u) d) ->
   ∃pm0:List Nat,(∀k:List Nat->β,@Nat.rec (λ_=>List Nat->β) (λa=>k a)
    (λu ih a=>cond (not (Nat.beq (Nat.land fx (Nat.shiftLeft 1 u)) 0)) (ih a)
     (forceN (Nat.land (b16Get hiDB u) (detVal d)) λraw=>detS raw λmD=>ih (mD::a)))
    v (acc.map detVal)=k (pm0.map detVal)) /\
    (∀m∈pm0,∃u < nv,fx.testBit u=false/\m=Nat.land (hiC nv u) d):=λv=>by
  induction v with
  | zero=>exact λacc _ h1=>⟨acc,λ_=>rfl,h1⟩
  | succ u ih=>
   intro acc hv h1;cases hf:fx.testBit u
   ·obtain⟨pm0,ep,h1'⟩:=ih (Nat.land (hiC nv u) d::acc) (by omega)
     λm hm=>(List.mem_cons.mp hm).elim (λe=>⟨u,by omega,hf,e⟩) (h1 m)
    exact⟨pm0,λk=>by dsimp only;rw[testBit_eq_land_shift,hf,Bool.cond_false,forceN_eq,detS_eq,unS_land,hhi u (by omega),unS_detVal];exact ep k,h1'⟩
   ·obtain⟨pm0,ep,h1'⟩:=ih acc (by omega) h1
    exact⟨pm0,λk=>by dsimp only;rw[testBit_eq_land_shift,hf,Bool.cond_true];exact ep k,h1'⟩
 exact go nv [] (Nat.le_refl nv) (by simp)
theorem prepColsD_sound {β:Type} {loDB hiDB:B16 Nat} {nv goal n:Nat}
  {cols:List (Nat×Nat×Nat)} (hlo:∀u < nv,unS (b16Get loDB u)=loC nv u)
  (hhi:∀u < nv,unS (b16Get hiDB u)=hiC nv u)
  (hcols:∀c∈cols,ColLowerBound nv goal c.1 c.2.1 c.2.2) (k:List ColPrepD->β) :
  ∃ps,prepColsD loDB hiDB nv n cols k=k ps/\∀p∈ps,ColPrepOK nv goal p:=by
 induction n generalizing cols k with
 | zero=>exact⟨[],rfl,by simp⟩
 | succ m ih=>
  cases cols with| nil=>exact⟨[],rfl,by simp⟩| cons c rest=>
  rcases c with ⟨zM,oM,lb⟩;unfold prepColsD;dsimp only
  rw[forceN_eq,forceN_eq,forceN_eq,forceN_eq,subcubeD_eq hlo hhi]
  obtain⟨pm0,ep,hp1⟩:=@mkPm0D_spec β _ _ (subcubeNv nv zM oM) (Nat.lor zM oM) hhi
  rw[ep];obtain⟨ps,er,hps⟩:=ih (λq hq=>hcols q (List.mem_cons_of_mem _ hq)) _
  exact⟨_::ps,er,λq hq=>(List.mem_cons.mp hq).elim
   (λe=>e▸⟨zM,oM,pm0,hcols (zM,oM,lb) (by simp),rfl,rfl,hp1⟩) (hps q)⟩
private lemma addG1_spec {cM notCM:Nat} (hlt:notCM<65536) {i j:Nat} (hj:j<16) :
  ∀m acc,bitTest (getCadj (addG1 cM notCM m acc) i) j=true ->
   bitTest (getCadj acc i) j=true\/(cM.testBit i=true/\notCM.testBit j=true):=λm=>by
 induction m with
 | zero=>exact λ_ h=>Or.inl h
 | succ u ih=>
  intro acc h;unfold addG1 at h;dsimp only at h
  cases hu:bitTest cM u
  ·rw[hu,Bool.cond_false]at h;exact ih acc h
  ·rw[hu,Bool.cond_true,forceN_eq]at h
   rcases ih _ h with h1|h2;swap;exact Or.inr h2
   rw[bitTest_eq,getCadj_testBit hj,testBit_lor',Bool.or_eq_true]at h1
   rcases h1 with ha|hs
   ·exact Or.inl (by rw[bitTest_eq,getCadj_testBit hj];exact ha)
   ·rw[testBit_shiftLeft',Bool.and_eq_true,decide_eq_true_eq,Nat.mul_eq]at hs
    have hiu:i=u:=by
     by_contra hne;rcases Nat.lt_or_gt_of_ne hne with hlt'|hgt'
     ·omega
     ·have:16<=i*16+j-u*16:=by omega
      rw[testBit_eq_false_of_lt_pow (k:=16) hlt this]at hs;exact Bool.noConfusion hs.2
    subst hiu;rw[bitTest_eq]at hu
    exact Or.inr ⟨hu,by simpa[show i*16+j-i*16=j by omega]using hs.2⟩
private lemma addQSS_sound {β:Type} {nv goal kChild allV d lb lo c0 cM uM:Nat} {ws pm:List Nat}
  {qps:List QS01D} {qnoZ:QNoZFast} {q11:List QS11} {k11:Nat} (hws16:ws.length<=16)
  (hvq:ValidQS nv goal kChild ws (d,lb,lo,c0,cM,uM,pm))
  (hbuf:QSBufOK nv goal kChild ws qps qnoZ q11 k11)
  (k:List QS01D->QNoZFast->List QS11->Nat->β) :
  ∃q' qn' q1' k1',addQSS allV (detVal d) lb lo c0 cM uM (pm.map detVal) qps qnoZ q11 k11 k=k q' qn' q1' k1' /\
   QSBufOK nv goal kChild ws q' qn' q1' k1':=by
 unfold addQSS;rw[forceN_eq];cases hle:Nat.ble lo (Nat.add lb c0);· exact⟨_,_,_,_,rfl,hbuf⟩
 rw[forceB_eq,forceB_eq,forceB_eq,forceN_eq];have hle':=Nat.ble_eq.mp hle
 set bl:=cond (and (Nat.ble (Nat.succ lo) (Nat.add lb c0)) (or (Nat.beq uM 0) (Nat.ble (popcnt16 uM) 2))) (mkBloom (detVal d) (pm.map detVal)) 0
 have hqps':∀y∈cond (or (Nat.beq uM 0) (Nat.ble (popcnt16 uM) 2)) ((detVal d,Nat.add lb c0,lo,cM,uM,bl,pm.map detVal)::qps) qps,
   ValidQSD nv goal kChild ws y:=by
  cases or (Nat.beq uM 0) (Nat.ble (popcnt16 uM) 2)<;>intro y hy;exact hbuf.1 y hy
  exact(List.mem_cons.mp hy).elim (·▸⟨d,lb,c0,pm,rfl,rfl,rfl,hvq⟩) (hbuf.1 y)
 cases hu:Nat.beq uM 0;· rw[hu]at hqps';exact⟨_,_,_,_,rfl,hqps',hbuf.2⟩
 rw[Bool.cond_true,Bool.cond_true];cases Nat.eq_of_beq_eq_true hu
 rcases qnoZ with ⟨kAll,k01,g2I,g1K⟩;obtain⟨_,⟨hkA,hk01,hg2,hg1⟩,hq11,hk11⟩:=hbuf;dsimp only
 have hq11' b (hb:b=false->lo+1<=lb+c0):∀q∈(detVal d,b,bl,pm.map detVal)::q11,
   ∃d lb lo c0 cM pm,q.1=detVal d/\q.2.2.2=pm.map detVal /\
   ValidQS nv goal kChild ws (d,lb,lo,c0,cM,0,pm)/\lo<=lb+c0/\(q.2.1=false->lo+1<=lb+c0):=
  λq hq=>(List.mem_cons.mp hq).elim (·▸⟨d,lb,lo,c0,cM,pm,rfl,rfl,hvq,hle',hb⟩) (hq11 q)
 have hq11n:=hq11' (not (Nat.ble (Nat.succ lo) (Nat.add lb c0))) λh=>match hsl:Nat.ble (Nat.succ lo) (Nat.add lb c0)with| false=>(by rw[hsl]at h;cases h)| true=>Nat.ble_eq.mp hsl
 cases h2:Nat.ble (Nat.add lo 2) (Nat.add lb c0)
 ·rw[Bool.cond_false];cases h1:Nat.ble (Nat.succ lo) (Nat.add lb c0)
  ·rw[Bool.cond_false];exact⟨_,_,_,_,rfl,hqps',⟨hkA,hk01,hg2,hg1⟩,hq11' _ (by simp),hk11⟩
  ·rw[Bool.cond_true,forceN_eq,forceN_eq,forceN_eq];have h1':=Nat.ble_eq.mp h1
   have hncLt:Nat.xor 65535 (Nat.land cM 65535)<65536:=lt_two_pow_of_testBit (k:=16) λr hr=>by
    rw[testBit_xor',testBit_land',show(65535:Nat)=2^16-1 from rfl,Nat.testBit_two_pow_sub_one,decide_eq_false (by omega)];simp
   refine⟨_,_,_,_,rfl,hqps',⟨hkA,hk01,hg2,λi hi j hj hb=> ?_⟩,hq11' _ (λ_=>h1'),λidx hidx hb=> ?_⟩
   ·rcases addG1_spec hncLt (by omega) 16 g1K hb with h0|⟨hci,hnj⟩;exact hg1 i hi j hj h0
    rw[testBit_xor',testBit_land',show(65535:Nat)=2^16-1 from rfl,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega:j<16)]at hnj
    exact⟨d,lb,lo,c0,cM,pm,hvq,h1',hci,by cases hc':cM.testBit j<;>simp[hc']at hnj ⊢⟩
   ·rw[testBit_lor',Bool.or_eq_true]at hb;exact hb.elim (hk11 idx hidx) λh=>⟨d,lb,lo,c0,cM,pm,hvq,Or.inr ⟨h1',h⟩⟩
 ·rw[Bool.cond_true];have h2':=Nat.ble_eq.mp h2
  cases h3:Nat.ble (Nat.add lo 3) (Nat.add lb c0)
  ·rw[Bool.cond_false,forceN_eq]
   refine⟨_,_,_,_,rfl,hqps',⟨hkA,λ_=>⟨d,lb,lo,c0,cM,pm,hvq,h2'⟩,λi hi hf=> ?_,hg1⟩,hq11n,λ_ _ _=>⟨d,lb,lo,c0,cM,pm,hvq,Or.inl h2'⟩⟩
   rw[testBit_land',Bool.and_eq_false_iff]at hf;exact hf.elim (hg2 i hi) λhcF=>⟨d,lb,lo,c0,cM,pm,hvq,h2',hcF⟩
  ·rw[Bool.cond_true]
   exact⟨_,_,_,_,rfl,hqps',⟨λ_=>⟨d,lb,lo,c0,cM,pm,hvq,Nat.ble_eq.mp h3⟩,
    λ_=>⟨d,lb,lo,c0,cM,pm,hvq,h2'⟩,hg2,hg1⟩,hq11n,λ_ _ _=>⟨d,lb,lo,c0,cM,pm,hvq,Or.inl h2'⟩⟩
private lemma pm0_avail {nv zM oM:Nat} {f:RowNv nv->RowNv nv} {rs:List (Wire (RowNv nv))} {pm0:List Nat}
  (df:∀r,(subcubeNv nv zM oM).testBit (f r).1=true)
  (rw0:∀a∈freeVarsNv nv (Nat.lor zM oM),Available rs (restrictRows f (observeNv nv a)))
  (hp1:∀m∈pm0,∃u < nv,(Nat.lor zM oM).testBit u=false/\m=Nat.land (hiC nv u) (subcubeNv nv zM oM)) :
  ∀m∈pm0,Available rs (restrictRows f (observeNv nv m)):=λm hm=>by
 obtain⟨u,hu,hfu,rfl⟩:=hp1 m hm;rw[restrict_land_eq df]
 have go:∀k a,(∀x∈a,x∈freeVarsNv.go nv (Nat.lor zM oM) k a)/\(u<k->hiC nv u∈freeVarsNv.go nv (Nat.lor zM oM) k a):=λk=>by
  induction k with| zero=>exact λ_=>⟨λ_ h=>h,λh=>by omega⟩| succ j ih=>
   intro a;simp only[freeVarsNv.go];split_ifs with hj
   ·exact⟨(ih a).1,λh=>(ih a).2 (by have:u≠j:=λe=>(by rw[e,hj]at hfu;exact Bool.noConfusion hfu);omega)⟩
   ·exact⟨λx hx=>(ih _).1 x (List.mem_cons_of_mem _ hx),λh=>by by_cases e:u=j;subst e;exact(ih _).1 _ List.mem_cons_self;exact(ih _).2 (by omega)⟩
 exact rw0 (hiC nv u) ((go nv []).2 hu)
private lemma scanMasksD0_spec {β:Type} (d:Nat) (ws pm:List Nat) (k:Nat->Nat->Nat->β) :
  ∃c0 cM uM,scanMasksD0 (detVal d) (pm.map detVal) (ws.map detVal) 0 0 0 0 k=k c0 cM uM /\
   c0=(List.range ws.length).countP (λidx=>nconst d (Nat.land (listGetN ws idx) d)) /\
   (∀idx,cM.testBit idx=true↔idx<ws.length/\nconst d (Nat.land (listGetN ws idx) d)=true) /\
   (∀idx < ws.length,uM.testBit idx=false->navail d pm (Nat.land (listGetN ws idx) d)=true):=by
 let P i:=nconst d (Nat.land (listGetN ws i) d)
 let O m c0 (cM uM:Nat):=c0=(List.range m).countP P/\(∀i,cM.testBit i=true↔i < m/\P i=true) /\
  (∀i < m,uM.testBit i=false->navail d pm (Nat.land (listGetN ws i) d)=true)
 have go:∀o s c0 (cM uM:Nat),s=ws.drop o->o<=ws.length->O o c0 cM uM ->
   ∃a b e,scanMasksD0 (detVal d) (pm.map detVal) (s.map detVal) o c0 cM uM k=k a b e/\O ws.length a b e:=λo s=>by
  induction s generalizing o with
  | nil=>
      intro c0 cM uM h _ ok;have:o=ws.length:=by have:=congrArg List.length h;simp at this;omega
      exact this▸⟨c0,cM,uM,rfl,ok⟩
  | cons _ _ ih=>
   intro c0 cM uM h _ ⟨h0,hM,hU⟩;obtain⟨ho,rfl,rfl⟩:=drop_cons_iff h.symm
   unfold scanMasksD0;rw[List.map_cons];dsimp only
   rw[forceN_eq,nconstRawD_eq,unS_land,unS_detVal,unS_detVal,<-listGetN_getElem ho]
   have hcnt (b:Bool) (hb:P o=b):(List.range (o+1)).countP P=c0+if b then 1 else 0:=by simp[List.range_succ,hb,h0]
   cases hc:nconst d (Nat.land (listGetN ws o) d)
   ·rw[Bool.cond_false,detS_eq,unS_land,unS_detVal,unS_detVal,navailNonConstD_eq]
    have hbit i:cM.testBit i=true↔i<o+1/\P i=true:=by
     rw[hM];exact⟨λ⟨a,b⟩=>⟨by omega,b⟩,λ⟨a,b⟩=>⟨if e:i=o then Bool.noConfusion ((e▸b).symm.trans hc)else by omega,b⟩⟩
    cases hna:or (anyEq (Nat.land (listGetN ws o) d) pm) (anyEq (Nat.xor d (Nat.land (listGetN ws o) d)) pm)
    ·rw[Bool.cond_false,forceN_eq];exact ih (o+1) c0 cM (Nat.lor uM (Nat.shiftLeft 1 o)) rfl (by omega) ⟨by simpa using (hcnt false hc).symm,hbit,λi hi hu=>by rw[testBit_lor',shl1_tb,Bool.or_eq_false_iff]at hu;if e:i=o then simp[e]at hu else exact hU i (by omega) hu.1⟩
    ·exact ih (o+1) c0 cM uM rfl (by omega) ⟨by simpa using (hcnt false hc).symm,hbit,λi hi hu=>if e:i=o then by subst e;rw[navail,hc,Bool.false_or];exact hna else hU i (by omega) hu⟩
   ·rw[Bool.cond_true,forceN_eq,forceN_eq];exact ih (o+1) (Nat.add c0 1) (Nat.lor cM (Nat.shiftLeft 1 o)) uM rfl (by omega) ⟨by simpa[Nat.add_eq]using (hcnt true hc).symm,(λi=>by rw[testBit_lor',shl1_tb,Bool.or_eq_true,hM];if e:i=o then(subst e;exact⟨λ_=>⟨Nat.lt_succ_self _,hc⟩,λ_=>Or.inr (decide_eq_true rfl)⟩)else simp[Ne.symm e,show(i<o+1)↔(i<o) by omega]),λi hi hu=>if e:i=o then by subst e;rw[navail,hc];rfl else hU i (by omega) hu⟩
 exact go 0 ws 0 0 0 rfl (Nat.zero_le _) ⟨by simp,by simp,λ_ h=>by omega⟩
private lemma buildPoolD_sound {β:Type} {nv d:Nat} {f:RowNv nv->RowNv nv}
  {rs:List (Wire (RowNv nv))} (gates:List (Nat×Nat×Nat)) (df:∀r,d.testBit (f r).1=true) :
  ∀sg pM gi (pm:List Nat) pd cb (cont:List Nat->Nat->β),
   Reach rs pd cb->(∀m∈pm,Available cb (restrictRows f (observeNv nv m))) ->
   (∀j g,sg[j]?=some g->gates[gi-nv+j]?=some g)->nv<=gi ->
   ∃pm':List Nat,∃pd' cb',
    buildPoolD (detVal d) sg pM ((decodeBank gates ((List.range nv).map (hiC nv))).map detVal) gi (pm.map detVal) pd cont=cont (pm'.map detVal) pd' /\
    Reach rs pd' cb'/\(∀m∈pm',Available cb' (restrictRows f (observeNv nv m))):=by
 set bk:=decodeBank gates ((List.range nv).map (hiC nv))
 have hgetD idx:unS (listGetN (bk.map detVal) idx)=listGetN bk idx:=by
  simp[listGetN_eq_getD,List.getElem?_map];cases bk[idx]?<;>simp[unS_detVal];rfl
 intro sg;induction sg with
 | nil=>exact λ_ _ pm pd cb _ rc kp _ _=>⟨pm,pd,cb,rfl,rc,kp⟩
 | cons g restG ihG=>
  rcases g with ⟨o,a,b⟩;intro pM gi pm pd cb cont rc kp hsg hnvg
  have hrg j g' (hj:restG[j]?=some g'):=by simpa[show gi-nv+(j+1)=gi+1-nv+j by omega]using hsg (j+1) g' (by simpa using hj)
  have sk:=ihG (Nat.shiftRight pM 1) (gi+1) pm pd cb cont rc kp hrg (by omega)
  unfold buildPoolD;dsimp only
  cases Nat.beq (Nat.land pM 1) 0;swap;exact sk
  cases wf:and (Nat.ble (Nat.add a 1) gi) (Nat.ble (Nat.add b 1) gi);· exact sk
  rw[forceN_eq,nconstRawD_eq,unS_land,hgetD,unS_detVal]
  cases nconst d (Nat.land (listGetN bk gi) d);swap;exact sk
  rw[detS_eq,unS_land,hgetD,unS_detVal,navailNonConstD_eq]
  cases or (anyEq (Nat.land (listGetN bk gi) d) pm) (anyEq (Nat.xor d (Nat.land (listGetN bk gi) d)) pm);swap;exact sk
  have hokEq idx:or (or (isZeroS (Nat.land (listGetN (bk.map detVal) idx) (detVal d))) (eqS (detVal d) (Nat.land (listGetN (bk.map detVal) idx) (detVal d))))
    (detS (Nat.land (listGetN (bk.map detVal) idx) (detVal d)) λm=>navailNonConstD (detVal d) (pm.map detVal) m)=navail d pm (Nat.land (listGetN bk idx) d):=by
   rw[nconstRawD_eq,detS_eq,unS_land,hgetD,unS_detVal,navailNonConstD_eq,navail,Bool.or_assoc]
  rw[forceN_eq,hokEq a];cases ha':navail d pm (Nat.land (listGetN bk a) d);· exact sk
  rw[forceN_eq,hokEq b];cases hb':navail d pm (Nat.land (listGetN bk b) d);· exact sk
  simp[Bool.and_eq_true,Nat.ble_eq,Nat.add_eq]at wf
  have ge:=decodeBank_gate_eq gates ((List.range nv).map (hiC nv)) (gi-nv) (o,a,b) (by simpa using hsg 0 (o,a,b) rfl)
  simp[List.length_map,List.length_range,show nv+(gi-nv)=gi by omega]at ge
  have bq:=ge.elim id λh=>by rcases h with h|h<;>omega
  obtain⟨e,e4,ze⟩:=zN_mod_op o (Nat.land (listGetN bk a) d) (Nat.land (listGetN bk b) d)
  obtain⟨opB,x,y,hx,hy,cb',_,_⟩:=comb_prime e4 (navail_sound df kp ha') (navail_sound df kp hb')
  have ob:restrictRows f (observeNv nv (Nat.land (listGetN bk gi) d))=combine opB x y:=by
   rw[<-cb',bq,<-zN_and_mask,ze];funext r';exact zN_spec e _ _ (f r').1
  exact ihG (Nat.shiftRight pM 1) (gi+1) (Nat.land (listGetN bk gi) d::pm) (pd+1) (combine opB x y::cb) cont
   (Reach.two opB rc hx hy) (λm hm=>(List.mem_cons.mp hm).elim (λeq=>eq▸ob▸Or.inl (by simp)) λt=>available_cons _ (kp m t)) hrg (by omega)
theorem scanAutoTierD_sound {β:Type} (nv goal kChild allV fullM autoCnt:Nat)
  (gates:List (Nat×Nat×Nat)) (ws:List Nat) {prepped:List ColPrepD}
  {qps0:List QS01D} {qnoZ0:QNoZFast} {q110:List QS11} {k110:Nat} (hws16:ws.length<=16)
  (hprep:∀p∈prepped,ColPrepOK nv goal p) (hbuf0:QSBufOK nv goal kChild ws qps0 qnoZ0 q110 k110)
  (k:List QS01D->QNoZFast->List QS11->Nat->β) :
  ∃qps qnoZ q11 k11,
   scanAutoTierD nv kChild allV fullM autoCnt gates ((decodeBank gates ((List.range nv).map (hiC nv))).map detVal)
    (ws.map detVal) prepped qps0 qnoZ0 q110 k110 k=k qps qnoZ q11 k11 /\
   QSBufOK nv goal kChild ws qps qnoZ q11 k11:=by
 induction autoCnt generalizing prepped qps0 qnoZ0 q110 k110 with
 | zero=>exact⟨_,_,_,_,rfl,hbuf0⟩
 | succ cnt ih=>
  cases prepped with| nil=>exact⟨_,_,_,_,rfl,hbuf0⟩| cons cp rest=>
  rcases cp with ⟨lb,dD,pm0D⟩;obtain⟨zM,oM,pm0,⟨f,rs,df,rw0,nc,hlb⟩,rfl,rfl,hp1⟩:=hprep (lb,dD,pm0D) (by simp)
  have hpm0A:=pm0_avail df rw0 hp1;have hrest p hp:=hprep p (List.mem_cons_of_mem _ hp)
  unfold scanAutoTierD;dsimp only
  obtain⟨c0,cM,uM,hsm,hc0,hcM,huM⟩:=scanMasksD0_spec (subcubeNv nv zM oM) ws pm0 _
  obtain⟨q',qn',q1',k1',ha0,hbuf1⟩:=@addQSS_sound _ _ _ _ _ _ _ kChild _ _ _ _ _ _ _ _ _ hws16 (Or.inr ⟨f,rs,0,rs,rfl,Reach.start,nc,hlb,df,hpm0A,hc0,hcM,huM⟩) hbuf0 _
  rw[hsm,ha0];cases and (not (Nat.beq uM 0)) (Nat.ble (Nat.add kChild 1) (Nat.add lb c0));· exact ih hrest hbuf1
  obtain⟨pmF,pdF,cbF,ep,rF,kF⟩:=buildPoolD_sound gates df gates fullM nv pm0 0 rs _ Reach.start hpm0A (λ_ _ h=>by simpa using h) (Nat.le_refl nv)
  rw[ep];cases Nat.beq pdF 0;swap;exact ih hrest hbuf1
  obtain⟨c0F,cMF,uMF,hsmF,hc0F,hcMF,huMF⟩:=scanMasksD0_spec (subcubeNv nv zM oM) ws pmF _
  obtain⟨q'',qn'',q1'',k1'',haF,hbuf2⟩:=@addQSS_sound _ _ _ _ _ _ _ (Nat.add kChild pdF) _ _ _ _ _ _ _ _ _ hws16 (Or.inr ⟨f,rs,pdF,cbF,rfl,rF,nc,hlb,df,kF,hc0F,hcMF,huMF⟩) hbuf1 _
  rw[hsmF,forceN_eq,haF];exact ih hrest hbuf2
theorem buildExpHintsD_sound {β:Type} {loDB hiDB:B16 Nat} (nv goal kChild allV:Nat)
  {cols:Array (Nat×Nat×Nat)} (gates:List (Nat×Nat×Nat)) (ws:List Nat) (hsExp:List (Nat×Nat))
  (hws16:ws.length<=16)
  (hlo:∀u < nv,unS (b16Get loDB u)=loC nv u) (hhi:∀u < nv,unS (b16Get hiDB u)=hiC nv u)
  (hcols:ColsSound nv goal cols) (k:List QS01D->QNoZFast->List QS11->Nat->β) :
  ∃qps qnoZ q11 k11,
   buildExpHintsDGo loDB hiDB cols nv kChild allV gates ((decodeBank gates ((List.range nv).map (hiC nv))).map detVal)
    (ws.map detVal) hsExp [] emptyQNoZ [] 0 k=k qps qnoZ q11 k11 /\
   QSBufOK nv goal kChild ws qps qnoZ q11 k11:=by
 set bkD:=(decodeBank gates ((List.range nv).map (hiC nv))).map detVal
 have hgo:∀hs q qn q1 k1,QSBufOK nv goal kChild ws q qn q1 k1 ->
   ∃q' qn' q1' k1',buildExpHintsDGo loDB hiDB cols nv kChild allV gates bkD (ws.map detVal) hs q qn q1 k1 k=k q' qn' q1' k1' /\
    QSBufOK nv goal kChild ws q' qn' q1' k1':=λhs=>by
  induction hs with| nil=>exact λ_ _ _ _ hb=>⟨_,_,_,_,rfl,hb⟩| cons h _ ih=>
   intro q qn q1 k1 hb;rcases h with ⟨ci,paidM⟩;unfold buildExpHintsDGo;dsimp only
   by_cases hci:ci+1<=cols.size;swap;· rw[ble_false_of_gt hci];exact ih q qn q1 k1 hb
   have hlt:ci<cols.size:=by omega
   rw[Nat.ble_eq.mpr hci];simp only[Bool.cond_true,hlt,dite_true]
   set zM:=(cols.getInternal ci hlt).1;set oM:=(cols.getInternal ci hlt).2.1;set lb:=(cols.getInternal ci hlt).2.2
   obtain⟨f,rs,df,rw0,nc,hlb⟩:=show ColLowerBound nv goal zM oM lb from hcols ci hlt
   obtain⟨pm0,ep0,hp1⟩:=@mkPm0D_spec β _ _ (subcubeNv nv zM oM) (Nat.lor zM oM) hhi
   obtain⟨pm,pd,cb,ep,rc,kp⟩:=buildPoolD_sound gates df gates paidM nv pm0 0 rs _ Reach.start (pm0_avail df rw0 hp1) (λ_ _ h=>by simpa using h) (Nat.le_refl nv)
   obtain⟨c0,cM,uM,hsm,hc0,hcM,huM⟩:=scanMasksD0_spec (subcubeNv nv zM oM) ws pm _
   obtain⟨q',qn',q1',k1',ha,hb'⟩:=@addQSS_sound _ _ _ _ _ _ _ (Nat.add kChild pd) _ _ _ _ _ _ _ _ _ hws16 (Or.inr ⟨f,rs,pd,cb,rfl,rc,nc,hlb,df,kp,hc0,hcM,huM⟩) hb _
   rw[forceN_eq,forceN_eq,forceN_eq,forceN_eq,subcubeD_eq hlo hhi,ep0]
   dsimp only[bkD];rw[ep,hsm,forceN_eq,ha];exact ih q' qn' q1' k1' hb'
 exact hgo hsExp [] emptyQNoZ [] 0 (by
  refine⟨by simp,⟨by simp[emptyQNoZ],by simp[emptyQNoZ,bitTest_eq],λi hi hf=> ?_,λi _ j hj h=> ?_⟩,by simp,by simp⟩
  ·rw[show(65535:Nat)=2^16-1 from rfl,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega)]at hf;cases hf
  ·rw[bitTest_eq,getCadj_testBit (by omega),Nat.zero_testBit]at h;cases h)
def keepMaskOf(allV bitI bitJ:Nat)(ka kb:Bool):Nat:=
 cond ka (cond kb allV (Nat.xor allV bitJ))
  (cond kb (Nat.xor allV bitI) (Nat.xor allV (Nat.lor bitI bitJ)))
private def keptWsOf (ws:List Nat) (ii jj:Nat) (ka kb:Bool):List Nat:=
 ((List.range ws.length).filter (λidx=>decide ((idx≠ii\/ka=true)/\(idx≠jj\/kb=true)))).map (listGetN ws)
private def lossB (k b:Bool):Nat:=if k=false/\b=true then 1 else 0
private lemma countP_filter_drop2 {l:List Nat} (hnd:l.Nodup) (P:Nat->Bool)
  (ii jj:Nat) (hne:ii≠jj) (ka kb:Bool) :
  let K:Nat->Bool:=λi=>decide ((i≠ii\/ka=true)/\(i≠jj\/kb=true))
  (l.filter K).countP P+(if ka=false/\ii∈l/\P ii=true then 1 else 0) +
   (if kb=false/\jj∈l/\P jj=true then 1 else 0)=l.countP P:=by
 induction l with
 | nil=>simp
 | cons x _ ih=>
  simp only[List.nodup_cons]at hnd;have h:=ih hnd.2;simp only[List.filter_cons,List.countP_cons,List.mem_cons]
  by_cases a:x=ii;· subst a;cases ka<;>cases p:P x<;>simp[hnd.1,hne,Ne.symm hne,p]at h ⊢<;>omega
  by_cases b:x=jj;· subst b;cases kb<;>cases p:P x<;>simp[hnd.1,a,Ne.symm a,p]at h ⊢<;>omega
  ·simp only[show decide ((x≠ii\/ka=true)/\(x≠jj\/kb=true))=true by simp[a,b],ite_true,List.countP_cons,Ne.symm a,Ne.symm b,false_or];omega
private lemma countP_le_mass {nv d:Nat} (ws:List Nat) {f:RowNv nv->RowNv nv}
  (hd:∀r,d.testBit (f r).1=true) (l:List Nat) :
  l.countP (λi=>nconst d (Nat.land (listGetN ws i) d)) <=
   mass ((l.map (listGetN ws)).map (λw=>restrictRows f (observeNv nv w))):=by
 induction l with| nil=>simp[mass]| cons i _ ih=>
  simp only[List.countP_cons,List.map_cons,mass_cons]
  cases p:nconst d (Nat.land (listGetN ws i) d);· simp only[p,Bool.false_eq_true,↓reduceIte,Nat.add_zero];omega
  have:cost (restrictRows f (observeNv nv (listGetN ws i)))=1:=by simp[cost,restrict_land_eq hd▸nconst_sound hd p]
  simp only[p,↓reduceIte,this];omega
private lemma qs_contra {nv goal k z p lb m0:Nat} {base:List Nat}
  {f:RowNv nv->RowNv nv} {roots bank:List (Wire (RowNv nv))}
  (hrun:Run (observeNv nv goal) k ((z::base).map (observeNv nv)))
  (hnc:¬Constant (restrictRows f (observeNv nv goal))) (hreach:Reach roots p bank)
  (hlb:∀q' out,Reach roots q' out->Available out (restrictRows f (observeNv nv goal))->lb<=q')
  (hz:Available bank (restrictRows f (observeNv nv z)))
  (hb:∀w∈base,Available bank (restrictRows f (observeNv nv w)))
  (hm:m0<=mass (base.map (λw=>restrictRows f (observeNv nv w))))
  (hgt:p+k<lb+cost (restrictRows f (observeNv nv z))+m0):False:=by
 have h:=projected_bound f hrun hnc hreach (λv hv=>by
  rw[List.map_map,List.map_cons]at hv;exact(List.mem_cons.mp hv).elim (·▸hz) λh=>let⟨w,hw,e⟩:=List.mem_map.mp h;e▸hb w hw) hlb
 simp[List.map_map,List.map_cons,mass_cons,Function.comp_def]at h;omega
private lemma kept_nd_fin {ii jj z:Nat} {ws:List Nat} (ka kb:Bool)
  (hnd:ws.Nodup) (hi:ii<ws.length) (hj:jj<ws.length) (hfresh:z∉ws.toFinset) :
  let K:Nat->Bool:=λidx=>decide ((idx≠ii\/ka=true)/\(idx≠jj\/kb=true))
  (z::keptWsOf ws ii jj ka kb).Nodup/\(z::keptWsOf ws ii jj ka kb).toFinset=childSet ws ii jj z ka kb /\
  (∀w∈keptWsOf ws ii jj ka kb,∃idx < ws.length,K idx=true/\w=listGetN ws idx):=by
 dsimp;set K:Nat->Bool:=λi=>decide ((i≠ii\/ka=true)/\(i≠jj\/kb=true))
 have hm w (h:w∈keptWsOf ws ii jj ka kb):∃i < ws.length,K i=true/\w=listGetN ws i:=by
  obtain⟨i,hi',rfl⟩:=List.mem_map.mp h;obtain⟨r,k⟩:=List.mem_filter.mp hi';exact⟨i,List.mem_range.mp r,k,rfl⟩
 refine⟨List.nodup_cons.mpr ⟨λm=>let⟨_,h,_,e⟩:=hm z m;hfresh (e▸List.mem_toFinset.mpr (listGetN_mem h)),
  List.Nodup.map_on (λa ha b hb=>listGetN_inj_of_nodup hnd (List.mem_range.mp (List.mem_filter.mp ha).1) (List.mem_range.mp (List.mem_filter.mp hb).1)) (List.Nodup.filter K List.nodup_range)⟩,?_,hm⟩
 ext x;simp[List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,childSet];apply or_congr_right;constructor
 ·intro h;obtain⟨i,q,k,rfl⟩:=hm x h
  have:=List.mem_toFinset.mpr (listGetN_mem q);have:=of_decide_eq_true k
  have:=mt (listGetN_inj_of_nodup hnd q hi);have:=mt (listGetN_inj_of_nodup hnd q hj)
  cases ka<;>cases kb<;>simp_all
 ·intro h
  have m:x∈ws.toFinset:=by cases ka<;>cases kb<;>simp only[Bool.false_eq_true,ite_false,ite_true,Finset.mem_erase]at h<;>tauto
  obtain⟨i,q,rfl⟩:=List.getElem_of_mem (List.mem_toFinset.mp m);rw[<-listGetN_getElem q]at h ⊢
  refine List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr q,decide_eq_true ?_⟩,rfl⟩
  cases ka<;>cases kb<;>simp[Bool.false_eq_true,ite_false,ite_true,Finset.mem_erase]at h<;>grind
private lemma kept_mass {nv d ii jj:Nat} {ws:List Nat} (ka kb:Bool) {f:RowNv nv->RowNv nv}
  (hi:ii<ws.length) (hj:jj<ws.length) (hne:ii≠jj) (hd:∀r,d.testBit (f r).1=true) :
  let c0:=(List.range ws.length).countP (λi=>nconst d (Nat.land (listGetN ws i) d))
  let a:=lossB ka (nconst d (Nat.land (listGetN ws ii) d));let b:=lossB kb (nconst d (Nat.land (listGetN ws jj) d))
  a+b<=c0/\c0-a-b<=mass ((keptWsOf ws ii jj ka kb).map (λw=>restrictRows f (observeNv nv w))):=by
 have h:=countP_filter_drop2 (l:=List.range ws.length) List.nodup_range (λi=>nconst d (Nat.land (listGetN ws i) d)) ii jj hne ka kb
 simp only[List.mem_range,hi,hj,true_and]at h
 have:=countP_le_mass ws hd ((List.range ws.length).filter (λi=>decide ((i≠ii\/ka=true)/\(i≠jj\/kb=true))))
 dsimp only[keptWsOf,lossB];omega
private lemma qs_kill_z {nv goal kChild z d lb lo c0 cM uM m0:Nat} {ws base:List Nat} {pm:List Nat} {S:Finset Nat}
  (hvq:ValidQS nv goal kChild ws (d,lb,lo,c0,cM,uM,pm)) (hm0:m0<=c0)
  (hnd:(z::base).Nodup) (hfin:(z::base).toFinset=S)
  (hsub:∀w∈base,∃idx < ws.length,uM.testBit idx=false/\w=listGetN ws idx)
  (hm:∀f:RowNv nv->RowNv nv,(∀r,d.testBit (f r).1=true) ->
   m0<=mass (base.map (λw=>restrictRows f (observeNv nv w))))
  (hcond:(lo+1<=lb+m0/\navail d pm (Nat.land z d)=true)\/(lo<=lb+m0/\nconst d (Nat.land z d)=true)) :
  ImpossibleNv nv goal kChild S:=by
 rcases hvq with _|⟨f,_,_,_,_,rc,nc,lb',df,hp,_,_,hu⟩;· rcases hcond with ⟨_,_⟩|⟨_,_⟩<;>omega
 intro _ _ hc;have rn:=list_runNv hc (z::base) hnd hfin
 have hb w (h:w∈base):=let⟨i,q,u,e⟩:=hsub w h;e.symm▸restrict_land_eq df▸navail_sound df hp (hu i q u)
 have ms:=hm f df
 rcases hcond with ⟨_,a⟩|⟨_,c⟩
 ·exact qs_contra rn nc rc lb' (restrict_land_eq df▸navail_sound df hp a) hb ms (by omega)
 ·have q:=restrict_land_eq df▸nconst_sound df c;have:cost (restrictRows f (observeNv nv z))=1:=by simp[cost,q]
  exact qs_contra rn nc rc lb' (Or.inr (Or.inl q)) hb ms (by omega)
private lemma validQS_noZ_kill {nv goal kChild ii jj op:Nat} {ws:List Nat} (ka kb:Bool)
  {d lb lo c0 cM:Nat} {pm:List Nat}
  (hnd:ws.Nodup) (hi:ii<ws.length) (hj:jj<ws.length) (hne:ii≠jj) (hop:op<4)
  (hfresh:zN op (listGetN ws ii) (listGetN ws jj)∉ws.toFinset)
  (hvq:ValidQS nv goal kChild ws (d,lb,lo,c0,cM,0,pm))
  (hge1:lo+1<=lb+c0-lossB ka (cM.testBit ii)-lossB kb (cM.testBit jj))
  (hor:lo+2<=lb+c0-lossB ka (cM.testBit ii)-lossB kb (cM.testBit jj)\/cM.testBit ii=true\/cM.testBit jj=true) :
  ImpossibleNv nv goal kChild (childSet ws ii jj (zN op (listGetN ws ii) (listGetN ws jj)) ka kb):=by
 rcases hvq with _|⟨f,_,_,_,_,rc,nc,lb',df,hp,h0,hM,hu⟩;· omega
 intro _ _ hc;obtain⟨nk,fk,km⟩:=kept_nd_fin ka kb hnd hi hj hfresh
 have rn:=list_runNv hc _ nk fk;obtain⟨ls,ms⟩:=kept_mass ka kb hi hj hne df;rw[<-h0]at ls ms
 have hl {i} (b:Bool) (h:i<ws.length):lossB b (cM.testBit i)=lossB b (nconst d (Nat.land (listGetN ws i) d)):=by simp[lossB,hM i,h]
 rw[hl ka hi,hl kb hj]at hge1
 have al i (h:i<ws.length):=restrict_land_eq df▸navail_sound df hp (hu i h (Nat.zero_testBit i))
 have ob:restrictRows f (observeNv nv (zN op (listGetN ws ii) (listGetN ws jj))) =
   comb op (restrictRows f (observeNv nv (listGetN ws ii))) (restrictRows f (observeNv nv (listGetN ws jj))):=funext λr=>zN_spec op _ _ (f r).1
 rcases hor with g2|cj
 ·rw[hl ka hi,hl kb hj]at g2;obtain⟨o,x,y,hx,hy,cb,_,_⟩:=comb_prime hop (al ii hi) (al jj hj)
  exact qs_contra rn nc (Reach.two o rc hx hy) lb' (by rw[ob,cb];exact Or.inl (by simp))
   (λw hw=>let⟨i,q,_,e⟩:=km w hw;e▸available_cons _ (al i q)) ms (by omega)
 ·exact qs_contra rn nc rc lb' (ob.symm▸from_constant_comb hop (al ii hi) (al jj hj)
   (cj.imp (λh=>restrict_land_eq df▸nconst_sound df ((hM ii).mp h).2) (λh=>restrict_land_eq df▸nconst_sound df ((hM jj).mp h).2)))
   (λw hw=>let⟨i,q,_,e⟩:=km w hw;e▸al i q) ms (by omega)
@[local simp] private lemma loss_eq_bit (cM idx:Nat) (k:Bool) :
  (cond k 0 (cond (Nat.beq (Nat.land cM (Nat.shiftLeft 1 idx)) 0) 0 1))=lossB k (cM.testBit idx):=by
 rw[<-testBit_eq_land_shift cM idx];cases Nat.beq (Nat.land cM (Nat.shiftLeft 1 idx)) 0<;>cases k<;>rfl
theorem checkNoZFast_sound {nv goal kChild ii jj op:Nat} {ws:List Nat} {ka kb:Bool} {qnoZ:QNoZFast}
  (hnd:ws.Nodup) (hi:ii<ws.length) (hj:jj<ws.length) (hne:ii≠jj) (hop:op<4)
  (hfresh:zN op (listGetN ws ii) (listGetN ws jj)∉ws.toFinset)
  (hqnoZ:QNoZFastOK nv goal kChild ws qnoZ)
  (htrue:checkNoZFast ii jj (Nat.lor (Nat.shiftLeft 1 ii) (Nat.shiftLeft 1 jj)) ka kb qnoZ=true) :
  ImpossibleNv nv goal kChild (childSet ws ii jj (zN op (listGetN ws ii) (listGetN ws jj)) ka kb):=by
 rcases qnoZ with ⟨kAll,k01,g2I,g1K⟩;obtain⟨hkA,hk01,hg2,hg1⟩:=hqnoZ
 unfold checkNoZFast at htrue;dsimp only at htrue
 have hloss (k b:Bool):lossB k b<=1:=by cases k<;>cases b<;>decide
 have hk2 d lb lo c0 cM pm (hv:ValidQS nv goal kChild ws (d,lb,lo,c0,cM,0,pm))
   (h2:lo+2<=lb+c0) (h1:lossB ka (cM.testBit ii)+lossB kb (cM.testBit jj)<=1):=
  validQS_noZ_kill ka kb hnd hi hj hne hop hfresh hv (by omega)
   (by cases ci:cM.testBit ii<;>cases cj:cM.testBit jj<;>simp[lossB,ci,cj]at h1 ⊢<;>omega)
 cases hk:kAll
 ·rw[hk,Bool.cond_false]at htrue;cases hkb:or ka kb
  ·rw[hkb,Bool.cond_false,Bool.and_eq_true,Bool.not_eq_true']at htrue
   cases h1:g2I.testBit ii
   ·obtain⟨d,lb,lo,c0,cM,pm,hv,h2,hf⟩:=hg2 ii hi h1;exact hk2 d lb lo c0 cM pm hv h2 (by simp[lossB,hf];exact hloss kb _)
   cases h2:g2I.testBit jj
   ·obtain⟨d,lb,lo,c0,cM,pm,hv,h2,hf⟩:=hg2 jj hj h2;exact hk2 d lb lo c0 cM pm hv h2 (by simp[lossB,hf];exact hloss ka _)
   have e:Nat.land g2I (Nat.lor (Nat.shiftLeft 1 ii) (Nat.shiftLeft 1 jj))=Nat.lor (Nat.shiftLeft 1 ii) (Nat.shiftLeft 1 jj):=
    Nat.eq_of_testBit_eq λb=>by rw[testBit_land',testBit_lor',shl1_tb,shl1_tb];by_cases e1:ii=b;subst e1;simp[h1];by_cases e2:jj=b;subst e2;simp[h2];simp[e1,e2]
   rw[e,Nat.beq_refl]at htrue;cases htrue.2
  ·rw[hkb,Bool.cond_true]at htrue;cases h01:k01
   ·rw[h01,Bool.cond_false]at htrue;cases ka<;>cases kb
    ·simp at hkb
    ·obtain⟨_,_,_,_,_,_,hv,_,hcj,hci⟩:=hg1 jj hj ii hi htrue
     exact validQS_noZ_kill false true hnd hi hj hne hop hfresh hv (by simp[lossB,hci];omega) (Or.inr (Or.inr hcj))
    ·obtain⟨_,_,_,_,_,_,hv,_,hci,hcj⟩:=hg1 ii hi jj hj htrue
     exact validQS_noZ_kill true false hnd hi hj hne hop hfresh hv (by simp[lossB,hcj];omega) (Or.inr (Or.inl hci))
    ·obtain⟨_,_,_,_,_,_,hv,_,hci,_⟩:=hg1 ii hi jj hj htrue
     exact validQS_noZ_kill true true hnd hi hj hne hop hfresh hv (by simp[lossB];omega) (Or.inr (Or.inl hci))
   ·obtain⟨d,lb,lo,c0,cM,pm,hv,h2⟩:=hk01 h01
    exact hk2 d lb lo c0 cM pm hv h2 (by cases ka<;>cases kb<;>cases cM.testBit ii<;>cases cM.testBit jj<;>simp[lossB]at hkb ⊢)
 ·obtain⟨_,_,_,_,cM,_,hv,_⟩:=hkA hk
  apply validQS_noZ_kill ka kb hnd hi hj hne hop hfresh hv (by have:=hloss ka (cM.testBit ii);have:=hloss kb (cM.testBit jj);omega)
  cases ka<;>cases kb<;>cases cM.testBit ii<;>cases cM.testBit jj<;>simp[lossB]<;>omega
private lemma zMatchD_elim {d z bl:Nat} {pm:List Nat} {ok1 r:Bool}
  (h:forceN (Nat.land (detVal z) (detVal d)) (λraw=>cond (or (isZeroS raw) (eqS (detVal d) raw)) true
   (cond ok1 (cond (bitTest bl (bloomIdx raw))
    (detS raw λmzD=>cond (navailNonConstD (detVal d) (pm.map detVal) mzD) true r) r) r))=true) :
  nconst d (Nat.land z d)=true\/(ok1=true/\navail d pm (Nat.land z d)=true)\/r=true:=by
 rw[forceN_eq,nconstRawD_eq,unS_land,unS_detVal,unS_detVal]at h
 cases hc:nconst d (Nat.land z d);swap;exact Or.inl rfl
 rw[hc]at h;cases ok1;· exact Or.inr (Or.inr h)
 rw[Bool.cond_false,Bool.cond_true]at h
 cases hb:bitTest bl (bloomIdx (Nat.land (detVal z) (detVal d)))
 ·rw[hb]at h;exact Or.inr (Or.inr h)
 rw[hb,Bool.cond_true,detS_eq,unS_land,unS_detVal,unS_detVal,navailNonConstD_eq]at h
 cases hn:or (anyEq (Nat.land z d) pm) (anyEq (Nat.xor d (Nat.land z d)) pm);· rw[hn]at h;exact Or.inr (Or.inr h)
 exact Or.inr (Or.inl ⟨rfl,by rw[navail,hc,Bool.false_or];exact hn⟩)
theorem checkWithZListD2_sound {nv goal kChild ii jj z:Nat} {ws:List Nat} {ka kb:Bool} {qps:List QS01D}
  (hnd:ws.Nodup) (hi:ii<ws.length) (hj:jj<ws.length) (hne:ii≠jj) (hfresh:z∉ws.toFinset)
  (hqps:∀q∈qps,ValidQSD nv goal kChild ws q)
  (htrue:checkWithZListD2 (detVal z) (Nat.shiftLeft 1 ii) (Nat.shiftLeft 1 jj)
   (keepMaskOf (Nat.sub (Nat.shiftLeft 1 ws.length) 1) (Nat.shiftLeft 1 ii) (Nat.shiftLeft 1 jj) ka kb) ka kb qps=true) :
  ImpossibleNv nv goal kChild (childSet ws ii jj z ka kb):=by
 set km:=keepMaskOf (Nat.sub (Nat.shiftLeft 1 ws.length) 1) (Nat.shiftLeft 1 ii) (Nat.shiftLeft 1 jj) ka kb
 obtain⟨nk,fk,hkm⟩:=kept_nd_fin ka kb hnd hi hj hfresh
 induction qps with| nil=>exact Bool.noConfusion htrue| cons hd _ ih=>
  rcases hd with ⟨_,_,lo,cM,uM,bl,_⟩;have vt q h:=hqps q (List.mem_cons_of_mem _ h)
  obtain⟨d,lb,c0,pm,rfl,rfl,rfl,vh⟩:=hqps _ List.mem_cons_self
  unfold checkWithZListD2 at htrue;dsimp only at htrue
  cases u:Nat.beq (Nat.land uM km) 0;· rw[u]at htrue;exact ih vt htrue
  rw[u,Bool.cond_true,loss_eq_bit,loss_eq_bit]at htrue;have u0:=Nat.eq_of_beq_eq_true u
  set hv:=Nat.sub (Nat.sub (lb+c0) (lossB ka (cM.testBit ii))) (lossB kb (cM.testBit jj))
  cases h0:Nat.ble lo hv;· rw[h0]at htrue;exact ih vt htrue
  rw[h0,Bool.cond_true]at htrue
  rcases @zMatchD_elim _ _ bl _ _ _ htrue with hc|⟨h1,hn⟩|hr
  rotate_left 2;exact ih vt hr
  all_goals
   have hvEq:hv=lb+c0-lossB ka (cM.testBit ii)-lossB kb (cM.testBit jj):=rfl
   have hcond:(lo+1<=hv/\navail d pm (Nat.land z d)=true)\/(lo<=hv/\nconst d (Nat.land z d)=true):=
    by first| exact Or.inr ⟨Nat.ble_eq.mp h0,hc⟩| exact Or.inl ⟨Nat.ble_eq.mp h1,hn⟩
   rcases vh with _|v;· rcases hcond with ⟨_,_⟩|⟨_,_⟩<;>omega
   have⟨_,_,_,_,_,_,_,_,df,_,h0',hM,_⟩:=v
   obtain⟨hl,_⟩:=kept_mass ka kb hi hj hne df;rw[<-h0']at hl
   have:lossB ka (cM.testBit ii)=lossB ka (nconst d (Nat.land (listGetN ws ii) d)):=by simp[lossB,hM ii,hi]
   have:lossB kb (cM.testBit jj)=lossB kb (nconst d (Nat.land (listGetN ws jj) d)):=by simp[lossB,hM jj,hj]
   exact @qs_kill_z _ _ _ _ _ _ _ _ _ _ (c0-lossB ka (cM.testBit ii)-lossB kb (cM.testBit jj)) _ _ _ _ (Or.inr v) (by omega) nk fk (λw hw=>by
    obtain⟨i,q,k,rfl⟩:=hkm w hw;have e:=congrArg (·.testBit i) u0
    have kb':km.testBit i=true:=by have:=of_decide_eq_true k;dsimp[km,keepMaskOf];cases ka<;>cases kb<;>simp<;>grind
    rw[testBit_land',kb',Bool.and_true,Nat.zero_testBit]at e;exact⟨i,q,e,rfl⟩)
    (λf' d'=>by obtain⟨_,m'⟩:=kept_mass ka kb hi hj hne d';rw[<-h0']at m';omega)
    (hcond.imp (λ⟨x,y⟩=>⟨by omega,y⟩) λ⟨x,y⟩=>⟨by omega,y⟩)
theorem kill11_sound {nv goal kChild ii jj op k11:Nat} {ws:List Nat}
  (hnd:ws.Nodup) (hi:ii<ws.length) (hj:jj<ws.length) (hne:ii≠jj) (hop:op<4)
  (hfresh:zN op (listGetN ws ii) (listGetN ws jj)∉ws.toFinset)
  (hk11:∀idx < ws.length,k11.testBit idx=true ->
   ∃d lb lo c0 cM pm,
    ValidQS nv goal kChild ws (d,lb,lo,c0,cM,0,pm) /\
    (lo+2<=lb+c0\/(lo+1<=lb+c0/\cM.testBit idx=true)))
  (hhit:k11.testBit ii=true\/k11.testBit jj=true) :
  ImpossibleNv nv goal kChild (insert (zN op (listGetN ws ii) (listGetN ws jj)) ws.toFinset):=by
 have go i (q:i<ws.length) (b:k11.testBit i=true) (e:i=ii\/i=jj) :
   ImpossibleNv nv goal kChild (childSet ws ii jj (zN op (listGetN ws ii) (listGetN ws jj)) true true):=by
  obtain⟨_,_,_,_,_,_,v,h2| ⟨h1,c⟩⟩:=hk11 i q b
  ·exact validQS_noZ_kill true true hnd hi hj hne hop hfresh v (by simp[lossB];omega) (Or.inl (by simp[lossB];omega))
  ·exact validQS_noZ_kill true true hnd hi hj hne hop hfresh v (by simp[lossB];omega) (Or.inr (e.elim (λh=>Or.inl (h▸c)) (λh=>Or.inr (h▸c))))
 exact hhit.elim (λh=>go ii hi h (Or.inl rfl)) (λh=>go jj hj h (Or.inr rfl))
theorem fastCost11ListD2_sound {nv goal kChild z:Nat} {ws:List Nat} {qps11:List QS11}
  (hnd:ws.Nodup) (hfresh:z∉ws.toFinset)
  (hqps11:∀q∈qps11,∃d lb lo c0 cM pm,q.1=detVal d/\q.2.2.2=pm.map detVal /\
   ValidQS nv goal kChild ws (d,lb,lo,c0,cM,0,pm)/\lo<=lb+c0/\(q.2.1=false->lo+1<=lb+c0))
  (htrue:fastCost11ListD2 (detVal z) qps11=true) :
  ImpossibleNv nv goal kChild (insert z ws.toFinset):=by
 induction qps11 with| nil=>exact Bool.noConfusion htrue| cons hd tl ih=>
  rcases hd with ⟨_,t,bl,_⟩;obtain⟨d,lb,lo,c0,cM,pm,rfl,rfl,v,g0,g1⟩:=hqps11 _ List.mem_cons_self
  unfold fastCost11ListD2 at htrue;dsimp at htrue
  rcases @zMatchD_elim _ _ bl _ (!t) _ (by cases t<;>exact htrue)with hnc| ⟨ht,hna⟩| hr
  rotate_left 2;exact ih (λq m=>hqps11 q (List.mem_cons_of_mem _ m)) hr
  all_goals
   have hc:(lo+1<=lb+c0/\navail d pm (Nat.land z d)=true)\/(lo<=lb+c0/\nconst d (Nat.land z d)=true):=
    by first| exact Or.inr ⟨g0,hnc⟩| exact Or.inl ⟨g1 (by cases t;rfl;cases ht),hna⟩
   exact qs_kill_z v (Nat.le_refl c0) (List.nodup_cons.mpr ⟨λm=>hfresh (List.mem_toFinset.mpr m),hnd⟩) (by simp)
    (λw m=>let⟨i,q,e⟩:=List.getElem_of_mem m;⟨i,q,Nat.zero_testBit _,e▸(listGetN_getElem q).symm⟩)
    (λf df=>by
     rcases v with _|⟨_,_,_,_,_,_,_,_,_,_,h0,_,_⟩;· rcases hc with ⟨_,_⟩|⟨_,_⟩<;>omega
     have e:(List.range ws.length).map (listGetN ws)=ws:=List.ext_getElem (by simp) λi _ q=>by simp[listGetN_getElem q]
     rw[h0];(conv_rhs=>rw[<-e]);exact countP_le_mass ws df _) hc
open PEqualNP.CircuitLowerBounds
private lemma shl_one (u:Nat):Nat.shiftLeft 1 u=2^u:=by
 change 1<<<u=2^u;rw[Nat.shiftLeft_eq,Nat.one_mul]
private lemma shl_eq (a n:Nat):Nat.shiftLeft a n=a*2^n:=Nat.shiftLeft_eq a n
private lemma shr_eq (a n:Nat):Nat.shiftRight a n=a / 2^n:=Nat.shiftRight_eq_div_pow a n
private lemma tb_shl (a n k:Nat) :
  (Nat.shiftLeft a n).testBit k=(decide (n<=k)&&a.testBit (k-n)):=by
 change (a<<<n).testBit k=_;exact Nat.testBit_shiftLeft a
private lemma tb_shr (a n k:Nat):(Nat.shiftRight a n).testBit k=a.testBit (n+k):=
 Nat.testBit_shiftRight a
private lemma bit0_tb (m:Nat):Nat.beq (Nat.land m 1) 1=m.testBit 0:=by
 have h1:Nat.land m 1=m % 2:=Nat.and_one_is_mod m
 rw[h1,Nat.testBit_zero]
 rcases(show m % 2=0\/m % 2=1 by omega)with h|h<;>rw[h]<;>decide
private lemma beq_f {a b:Nat} (h:a≠b):Nat.beq a b=false:=
 Bool.eq_false_iff.mpr λe=>h (Nat.eq_of_beq_eq_true e)
private lemma add_pow_self (k:Nat):Nat.add (2^k) (2^k)=2^(k+1):=by
 change 2^k+2^k=_;rw[Nat.pow_succ];omega
private lemma add_eq_lor {a b:Nat} (h:a&&&b=0):a+b=a|||b:=by
 induction a using Nat.strong_induction_on generalizing b with
 | ind a ih=>
  rcases Nat.eq_zero_or_pos a with rfl|ha;· simp
  have h0:a % 2=0\/b % 2=0:=by
   have:=congrArg (·.testBit 0) h;simp[Nat.testBit_zero]at this;omega
  have hd:(a / 2)&&&(b / 2)=0:=Nat.eq_of_testBit_eq λr=>by
   have:=congrArg (·.testBit (r+1)) h;simpa[Nat.testBit_and,Nat.testBit_div_two]using this
  have hr:=ih (a / 2) (Nat.div_lt_self ha (by decide)) hd
  apply Nat.eq_of_testBit_eq;rintro (_| r)
  ·have hm:(a+b) % 2=a % 2+b % 2:=by omega
   simp[Nat.testBit_zero,hm]
   rcases h0 with h'|h'<;>rw[h']<;>[rcases(show b % 2=0\/b % 2=1 by omega)with hb|hb;rcases(show a % 2=0\/a % 2=1 by omega)with ha'|ha']<;>simp[*]
  ·rw[Nat.testBit_or,<-Nat.testBit_div_two,<-Nat.testBit_div_two,<-Nat.testBit_div_two,<-Nat.testBit_or,<-hr]
   congr 1;omega
private lemma add_pow2_xor {m j:Nat} (h:m.testBit j=false):m+2^j=m^^^2^j:=by
 rw[add_eq_lor (Nat.eq_of_testBit_eq λk=>by rw[Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit];by_cases e:j=k<;>simp_all)]
 exact Nat.eq_of_testBit_eq λk=>by rw[Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow];by_cases e:j=k<;>simp_all
private def bitsOf (f:Nat->Bool):Nat->Nat
 | 0=>0
 | n+1=>bitsOf f n|||if f n then 1<<<n else 0
private lemma bitsOf_tb (f:Nat->Bool) (n k:Nat):(bitsOf f n).testBit k=(decide (k<n)&&f k):=by
 induction n with
 | zero=>simp[bitsOf]
 | succ m ih=>
  rw[bitsOf,Nat.testBit_or,ih]
  by_cases hk:k=m
  ·subst hk;cases f k<;>simp[Nat.shiftLeft_eq]
  ·cases f m<;>simp[Nat.shiftLeft_eq,Ne.symm hk,show(k < m+1)↔(k < m) by omega]
private lemma bitsOf_lt (f:Nat->Bool) (n:Nat):bitsOf f n<2^n:=
 lt_two_pow_of_testBit λk hk=>by rw[bitsOf_tb,decide_eq_false (Nat.not_lt_of_ge hk),Bool.false_and]
noncomputable def nodupN(l:List Nat):Bool:=
 @List.rec Nat (λ_=>Bool) true (λx xs ih=>cond (anyEq x xs) false ih) l
theorem nodupN_sound{l:List Nat}(h:nodupN l=true):l.Nodup:=by
 induction l with
 | nil=>exact List.nodup_nil
 | cons x xs ih=>
  change cond (anyEq x xs) false (nodupN xs)=true at h
  cases ha:anyEq x xs
  ·rw[ha,Bool.cond_false]at h
   exact List.nodup_cons.mpr ⟨λhm=>by rw[(anyEq_iff x xs).mpr hm]at ha;exact Bool.noConfusion ha,ih h⟩
  ·rw[ha,Bool.cond_true]at h;cases h
abbrev Row:=Fin 4096
abbrev Sig:=BitVec 4096
def zero:Sig:=0
def one:Sig:= ~~~zero
def bit(r:Row)(a:Sig):Bool:=a.getLsbD r.1
def neg(a:Sig):Sig:= ~~~a
def nrm(a:Sig):Sig:=if bit 0 a then neg a else a
def applyOp:Nat->Sig->Sig->Sig
 | 0,a,b=>a&&&b
 | 1,a,b=>a|||b
 | 2,a,b=>a&&&neg b
 | _,a,b=>neg a&&&b
def observe(a:Sig):Wire Row:=λr=>bit r a
def proper(a:Sig):Prop:=a≠zero/\a≠one
def plainWord(a:Sig):Bool:= !bit 0 a
def forceSig{β:Type}(s:Sig)(f:Sig->β):β:=BitVec.casesOn s λv=>f ⟨v⟩
private lemma forceSig_eq {β:Type} (s:Sig) (f:Sig->β):forceSig s f=f s:=by cases s;rfl
private lemma bit_ext {a b:Sig} (h:∀r:Row,bit r a=bit r b):a=b:=
 BitVec.eq_of_getLsbD_eq λi hi=>h ⟨i,hi⟩
private lemma bit_zero (r:Row):bit r zero=false:=BitVec.getLsbD_zero
private lemma bit_one (r:Row):bit r one=true:=by
 change (~~~(0#4096)).getLsbD r.1=true;rw[BitVec.getLsbD_not,BitVec.getLsbD_zero];simp[r.2]
private lemma bit_neg (r:Row) (a:Sig):bit r (neg a) = !bit r a:=by
 change (~~~a).getLsbD r.1 = !a.getLsbD r.1;rw[BitVec.getLsbD_not];simp[r.2]
private lemma bit_and (r:Row) (a b:Sig):bit r (a&&&b)=(bit r a&&bit r b):=BitVec.getLsbD_and
private lemma bit_or (r:Row) (a b:Sig):bit r (a|||b)=(bit r a||bit r b):=BitVec.getLsbD_or
private lemma nrm_zero:nrm zero=zero:=by simp[nrm,bit_zero]
private lemma nrm_one:nrm one=zero:=by
 apply bit_ext;intro r;simp[nrm,bit_one,bit_neg,bit_zero]
private lemma nrm_neg (a:Sig):nrm (neg a)=nrm a:=by
 apply bit_ext;intro r;simp[nrm,bit_neg];cases bit 0 a<;>simp[bit_neg]
private lemma nrm_id {a:Sig} (h:bit 0 a=false):nrm a=a:=by simp[nrm,h]
private lemma nrm_eq {a:Sig}:nrm a=a\/nrm a=neg a:=by unfold nrm;split<;>simp
private lemma bit0_nrm (a:Sig):bit 0 (nrm a)=false:=by
 unfold nrm;split<;>[rw[bit_neg];skip]<;>simp_all
private lemma proper_neg {a:Sig} (h:proper a):proper (neg a):=by
 refine⟨λe=>h.2 ?_,λe=>h.1 ?_⟩<;>(apply bit_ext;intro r;have hr:=congrArg (bit r) e;simp[bit_neg,bit_zero,bit_one]at hr ⊢;exact hr)
private lemma proper_nrm {a:Sig} (h:proper a):proper (nrm a):=by
 rcases nrm_eq (a:=a)with e|e<;>[rw[e];rw[e]]
 ·exact h
 ·exact proper_neg h
private lemma bit_applyOp (r:Row) (d:Nat) (a b:Sig) :
  bit r (applyOp d a b)=comb d (observe a) (observe b) r:=by
 rcases d with _|_|_|d<;>simp[applyOp,comb,binBool,observe,bit_and,bit_or,bit_neg]
private lemma observe_proper {a:Sig} (h:proper a):¬Constant (observe a):=by
 rintro⟨b,hb⟩;cases b
 ·exact h.1 (bit_ext λr=>(congrFun hb r).trans (bit_zero r).symm)
 ·exact h.2 (bit_ext λr=>(congrFun hb r).trans (bit_one r).symm)
private lemma applyOp_nrm (op:Bool) (a b:Sig) :
  ∃d < 4,nrm (if op then a|||b else a&&&b)=applyOp d (nrm a) (nrm b):=by
 have case4:∀x y:Sig,bit 0 x=false->bit 0 y=false ->
   nrm (if op then x|||y else x&&&y)=applyOp (if op then 1 else 0) x y /\
   nrm (if op then x|||neg y else x&&&neg y)=applyOp (if op then 3 else 2) x y /\
   nrm (if op then neg x|||y else neg x&&&y)=applyOp (if op then 2 else 3) x y /\
   nrm (if op then neg x|||neg y else neg x&&&neg y)=applyOp (if op then 0 else 1) x y:=by
  intro x y hx hy
  refine⟨?_,?_,?_,?_⟩<;>(apply bit_ext;intro r;cases op<;>simp[ite_true,nrm,applyOp,bit_and,bit_or,bit_neg,hx,hy,Bool.not_false,Bool.and_false,Bool.or_false,Bool.and_true,Bool.or_true,ite_false,Bool.false_eq_true]<;>cases bit r x<;>cases bit r y<;>rfl)
 have c:=case4 (nrm a) (nrm b) (bit0_nrm a) (bit0_nrm b)
 have h1:∀w:Sig,w=nrm w\/w=neg (nrm w):=λw=>by
  unfold nrm;split
  ·right;apply bit_ext;intro r;simp[bit_neg]
  ·left;rfl
 rcases h1 a with ha|ha<;>rcases h1 b with hb|hb
 ·exact⟨if op then 1 else 0,by cases op<;>decide,by conv_lhs=>rw[ha,hb];exact c.1⟩
 ·exact⟨if op then 3 else 2,by cases op<;>decide,by conv_lhs=>rw[ha,hb];exact c.2.1⟩
 ·exact⟨if op then 2 else 3,by cases op<;>decide,by conv_lhs=>rw[ha,hb];exact c.2.2.1⟩
 ·exact⟨if op then 0 else 1,by cases op<;>decide,by conv_lhs=>rw[ha,hb];exact c.2.2.2⟩
def inputs:List Sig:=(List.range 12).map λu=>BitVec.ofNat 4096 (hiC12 u)
theorem input_coords(i:Fin 12)(r:Row):bit r (inputs.getD i.1 zero)=r.1.testBit i.1:=by
 have hi:i.1 < inputs.length:=by simp[inputs,i.2]
 rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
 simp only[inputs,List.getElem_map,List.getElem_range,bit,BitVec.getLsbD_ofNat,r.2,decide_true,Bool.true_and]
 exact hiC12_bits i r
theorem inputs_inj{i j:Fin 12}(h:inputs.getD i.1 zero=inputs.getD j.1 zero):i=j:=by
 apply Fin.ext;by_contra hne
 have hlt:2^i.1<4096:=lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) i.2) (by decide)
 have hbit:=congrArg (bit ⟨2^i.1,hlt⟩) h
 rw[input_coords,input_coords,Nat.testBit_two_pow_self,Nat.testBit_two_pow]at hbit
 simp[hne]at hbit
def Live(T:Sig):Nat->Finset Sig->Prop
 | 0,S=>S={T}/\proper T
 | k+1,S=>∃U a b d,d<4/\S=insert a (insert b U)/\proper a/\proper b/\a≠b /\
  applyOp d a b∉insert a (insert b U)/\Live T k (insert (applyOp d a b) U)
def Impossible(T:Sig)(cap:Nat)(S:Finset Sig):Prop:=∀k,k<=cap->¬Live T k S
def Lower(raw:List Sig)(T:Sig)(L:Nat):Prop:=
 ∀p bank,Reach (raw.map observe) p bank->Available bank (observe T)->L<=p
def Essential(T:Sig)(raw:List Sig)(a:Sig):Prop:=
 ∃r s:Row,bit r T≠bit s T/\∀v∈raw,v≠a->bit r v=bit s v
private lemma live_ind {T:Sig} {motive:∀k S,Live T k S->Prop}
  (stop:∀hp:proper T,motive 0 {T} ⟨rfl,hp⟩)
  (step:∀{k U a b d}(hd:d<4)(ha:proper a)(hb:proper b)(hab:a≠b)
   (hf:applyOp d a b∉insert a (insert b U)) (tl:Live T k (insert (applyOp d a b) U)),
   motive k _ tl->motive (k+1) (insert a (insert b U)) ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tl⟩)
  {k S} (h:Live T k S):motive k S h:=by
 induction k generalizing S with
 | zero=>obtain⟨rfl,hp⟩:=h;exact stop hp
 | succ k ih=>obtain⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tl⟩:=h;exact step hd ha hb hab hf tl (ih tl)
private lemma live_size {T k S} (h:Live T k S):S.card<=k+1:=by
 induction h using live_ind with
 | stop _=>simp
 | @step k U a b d _ _ _ _ hf _ ih=>
  have hu:applyOp d a b∉U:=λhm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  rw[Finset.card_insert_of_notMem hu]at ih
  have:=Finset.card_insert_le (a:=a) (s:=insert b U)
  have:=Finset.card_insert_le (a:=b) (s:=U);omega
private lemma live_row_diff {T k S} (h:Live T k S) {r s:Row} (hd:bit r T≠bit s T) :
  ∃a∈S,bit r a≠bit s a:=by
 induction h using live_ind with
 | stop _=>exact⟨T,by simp,hd⟩
 | @step k U a b d _ _ _ _ _ _ ih=>
  obtain⟨v,hv,hdv⟩:=ih
  rcases Finset.mem_insert.mp hv with rfl|hu
  ·by_cases ha:bit r a=bit s a
   ·refine⟨b,by simp,λhb=>hdv ?_⟩
    rw[bit_applyOp,bit_applyOp];change comb d (observe a) (observe b) r=comb d (observe a) (observe b) s
    simp[comb,observe,ha,hb]
   ·exact⟨a,by simp,ha⟩
  ·exact⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hdv⟩
private lemma raw_required {T k S} (h:Live T k S) (raw:List Sig) (a:Sig)
  (sub:∀v∈S,v∈raw) (r s:Row) (hd:bit r T≠bit s T)
  (iso:∀v∈raw,v≠a->bit r v=bit s v):a∈S:=by
 obtain⟨v,hv,hdv⟩:=live_row_diff h hd
 by_contra ha;exact hdv (iso v (sub v hv) λe=>ha (e▸hv))
private lemma live_proper {T k S} (h:Live T k S):∀x∈S,proper x:=by
 induction h using live_ind with
 | stop hp=>simpa using hp
 | step _ ha hb _ _ _ ih=>simp[Finset.forall_mem_insert];exact⟨ha,hb,λx hx=>ih x (Finset.mem_insert_of_mem hx)⟩
private lemma live_step_of_bin {T k S} (h:Live T k S) {a b z:Sig} {d:Nat}
  (hd:d<4) (ha:proper a) (hb:proper b) (hz:z=applyOp d a b) :
  ∃m≤k+1,∃S',Live T m S'/\∀x∈S',x=a\/x=b\/(x∈S/\x≠z):=by
 by_cases hmem:z∈S
 ·by_cases hza:z=a
  ·exact⟨k,Nat.le_succ _,S,h,λx hx=>if e:x=a then Or.inl e else Or.inr (Or.inr ⟨hx,hza.symm▸e⟩)⟩
  ·by_cases hzb:z=b
   ·exact⟨k,Nat.le_succ _,S,h,λx hx=>if e:x=b then Or.inr (Or.inl e)else Or.inr (Or.inr ⟨hx,hzb.symm▸e⟩)⟩
   ·by_cases hab:a=b
    ·subst hab;exfalso;have hpz:=live_proper h z hmem
     rcases lt4_cases hd with rfl|rfl|rfl|rfl
     ·exact hza (hz.trans (bit_ext λr=>by simp[applyOp]))
     ·exact hza (hz.trans (bit_ext λr=>by simp[applyOp]))
     ·exact hpz.1 (hz.trans (bit_ext λr=>by simp[applyOp,bit_and,bit_neg,bit_zero]))
     ·exact hpz.1 (hz.trans (bit_ext λr=>by simp[applyOp,bit_and,bit_neg,bit_zero]))
    ·exact⟨k+1,Nat.le_refl _,insert a (insert b (S.erase z)),
      ⟨S.erase z,a,b,d,hd,rfl,ha,hb,hab,by rw[<-hz];simp[hza,hzb],hz▸(Finset.insert_erase hmem).symm▸h⟩,
      λx hx=>by simp[Finset.mem_insert,Finset.mem_erase]at hx;tauto⟩
 ·exact⟨k,Nat.le_succ _,S,h,λx hx=>Or.inr (Or.inr ⟨hx,λe=>hmem (e▸hx)⟩)⟩
def isNot(g:Gate):Bool:=match g.op with| .not=>true| _=>false
def runGate(w:List Sig)(g:Gate):Sig:=
 let xs:=g.inputs.map (λj=>w.getD j zero)
 match g.op with
 | .and=>xs.foldr (·&&&·) one
 | .or=>xs.foldr (·|||·) zero
 | .not=>neg (xs.headD zero)
 | _=>zero
def execute(gs:List Gate)(w:List Sig):List Sig:=gs.foldl (λw g=>w++[runGate w g]) w
private lemma b_read (i:Row) (w:List Sig) (j:Nat) :
  (w.map (bit i)).getD j false=bit i (w.getD j zero):=by
 simp[List.getElem?_map];cases w[j]? with| none=>exact(bit_zero _).symm| some _=>rfl
private lemma run_bit (i:Row) (g:Gate) (w:List Sig)
  (hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
  bit i (runGate w g)=g.op.eval (g.inputs.map λj=>(w.map (bit i)).getD j false):=by
 obtain⟨o,l⟩:=g;simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hg;simp only[b_read]
 rcases hg with rfl|rfl|rfl
 ·induction l with
  | nil=>exact bit_one _
  | cons a l ih=>simp only[runGate,List.map_cons,List.foldr_cons,GateOp.eval,bit,BitVec.getLsbD_and]at ih ⊢;exact congrArg (_&&·) ih
 ·induction l with
  | nil=>exact bit_zero _
  | cons a l ih=>simp only[runGate,List.map_cons,List.foldr_cons,GateOp.eval,bit,BitVec.getLsbD_or]at ih ⊢;exact congrArg (_||·) ih
 ·cases l with
  | nil=>change bit i (neg zero) = !false;rw[bit_neg,bit_zero]
  | cons _ _=>exact bit_neg _ _
private lemma execute_bits (gs:List Gate) (i:Row) (w:List Sig)
  (hg:∀g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
  (execute gs w).map (bit i) =
   gs.foldl (λ(l:List Bool) g=>l++[g.op.eval (g.inputs.map λj=>l.getD j false)]) (w.map (bit i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  change (execute gs (w++[runGate w g])).map _=_
  rw[ih _ (λa ha=>hg a (by simp[ha]))]
  simp[List.foldl_cons,List.map_append,run_bit i g w (hg g (by simp))]
private lemma pull_gate {target k S} (h:Live target k S) {w:List Sig} {z:Sig} {costG:Nat}
  (rep:(z=zero\/z=one\/z∈w) \/
   (costG=1/\∃d a b,d<4/\a∈w/\b∈w/\proper a/\proper b/\z=applyOp d a b))
  (sub:∀a∈S,a∈w++[z]) :
  ∃l T,l<=k+costG/\Live target l T/\∀a∈T,a∈w:=by
 have sub_w:∀x∈S,x≠z->x∈w:=λx hx hne=>by have:=sub x hx;simp[hne]at this;exact this
 by_cases hm:z∈S
 ·rcases rep with (rfl|rfl|hw)|⟨rfl,d,a,b,hd,ha,hb,pa,pb,hz⟩
  ·exact absurd rfl (live_proper h zero hm).1
  ·exact absurd rfl (live_proper h one hm).2
  ·exact⟨k,S,by omega,h,λx hx=>if e:x=z then e▸hw else sub_w x hx e⟩
  ·obtain⟨m,hmle,S',hlive',hsub'⟩:=live_step_of_bin h hd pa pb hz
   refine⟨m,S',hmle,hlive',λx hx=> ?_⟩
   rcases hsub' x hx with rfl|rfl|⟨hs,hne⟩<;>first| exact ha| exact hb| exact sub_w x hs hne
 ·exact⟨k,S,by omega,h,λx hx=>sub_w x hx λe=>hm (e▸hx)⟩
private lemma bin_rep {ws:List Sig} (opB:Bool) {x y:Sig}
  (hx:x=zero\/x=one\/nrm x∈ws) (hy:y=zero\/y=one\/nrm y∈ws) :
  let z:=nrm (if opB then x|||y else x&&&y)
  (z=zero\/z=one\/z∈ws)\/∃d a b,d<4/\a∈ws/\b∈ws/\proper a/\proper b/\z=applyOp d a b:=by
 have hconst (u v:Sig) (hu:u=zero\/u=one) (hv:v=zero\/v=one\/nrm v∈ws) :
   let z:=nrm (if opB then u|||v else u&&&v);z=zero\/z=one\/z∈ws:=by
  have e1:zero&&&v=zero:=bit_ext λr=>by simp[bit_and,bit_zero]
  have e2:one&&&v=v:=bit_ext λr=>by simp[bit_and,bit_one]
  have e3:zero|||v=v:=bit_ext λr=>by simp[bit_or,bit_zero]
  have e4:one|||v=one:=bit_ext λr=>by simp[bit_or,bit_one]
  rcases hu with rfl|rfl<;>cases opB<;>simp only[Bool.false_eq_true,ite_true,ite_false,e1,e2,e3,e4,nrm_zero,nrm_one]
  ·exact Or.inl trivial
  ·rcases hv with rfl|rfl|hm<;>[exact Or.inl nrm_zero;exact Or.inl nrm_one;exact Or.inr (Or.inr hm)]
  ·rcases hv with rfl|rfl|hm<;>[exact Or.inl nrm_zero;exact Or.inl nrm_one;exact Or.inr (Or.inr hm)]
  ·exact Or.inl trivial
 by_cases px:proper x;swap;exact Or.inl (hconst x y (by by_contra hc;exact px ⟨λh=>hc (Or.inl h),λh=>hc (Or.inr h)⟩) hy)
 by_cases py:proper y;swap
 ·have hcomm:(if opB then x|||y else x&&&y)=(if opB then y|||x else y&&&x):=by cases opB<;>exact bit_ext λr=>by simp[bit_and,bit_or,Bool.and_comm,Bool.or_comm]
  exact Or.inl (by change nrm _=_\/_\/_;rw[hcomm];exact hconst y x (by by_contra hc;exact py ⟨λh=>hc (Or.inl h),λh=>hc (Or.inr h)⟩) hx)
 rcases hx with rfl|rfl|hxm;exact absurd rfl px.1;exact absurd rfl px.2
 rcases hy with rfl|rfl|hym;exact absurd rfl py.1;exact absurd rfl py.2
 obtain⟨d,hd,heq⟩:=applyOp_nrm opB x y;exact Or.inr ⟨d,nrm x,nrm y,hd,hxm,hym,proper_nrm px,proper_nrm py,heq⟩
private lemma gate_rep (w:List Sig) (g:Gate)
  (h:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2) :
  let wn:=w.map nrm;let z:=nrm (runGate w g)
  (z=zero\/z=one\/z∈wn)\/(isNot g=false/\∃d a b,d<4/\a∈wn/\b∈wn/\proper a/\proper b/\z=applyOp d a b):=by
 obtain⟨o,l⟩:=g;obtain⟨ho,hlen⟩:=h;simp[Set.mem_insert_iff,Set.mem_singleton_iff]at ho
 have memN idx:w.getD idx zero=zero\/w.getD idx zero=one\/nrm (w.getD idx zero)∈w.map nrm:=by
  simp only[List.getD_eq_getElem?_getD];cases hq:w[idx]? with| none=>exact Or.inl rfl| some _=>exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? hq)))
 have oneArg idx:let z:=nrm (w.getD idx zero);z=zero\/z=one\/z∈w.map nrm:=by
  rcases memN idx with h0|h1|hm;exact Or.inl (by rw[h0];exact nrm_zero);exact Or.inl (by rw[h1];exact nrm_one);exact Or.inr (Or.inr hm)
 rcases ho with rfl|rfl|rfl
 ·match l,hlen with
  | [],_=>exact Or.inl (Or.inl nrm_one)
  | [i],_=>exact Or.inl (by change nrm (runGate w ⟨.and,[i]⟩)=_\/_\/_;rw[show runGate w ⟨.and,[i]⟩=w.getD i zero from bit_ext λr=>by simp[runGate,bit_and,bit_one]];exact oneArg i)
  | [i,j],_=>change (nrm (runGate w ⟨.and,[i,j]⟩)=_\/_\/_)\/_;rw[show runGate w ⟨.and,[i,j]⟩=w.getD i zero&&&w.getD j zero from bit_ext λr=>by simp[runGate,bit_and,bit_one]];exact(bin_rep false (memN i) (memN j)).imp id (⟨rfl,·⟩)
 ·match l,hlen with
  | [],_=>exact Or.inl (Or.inl nrm_zero)
  | [i],_=>exact Or.inl (by change nrm (runGate w ⟨.or,[i]⟩)=_\/_\/_;rw[show runGate w ⟨.or,[i]⟩=w.getD i zero from bit_ext λr=>by simp[runGate,bit_or,bit_zero]];exact oneArg i)
  | [i,j],_=>change (nrm (runGate w ⟨.or,[i,j]⟩)=_\/_\/_)\/_;rw[show runGate w ⟨.or,[i,j]⟩=w.getD i zero|||w.getD j zero from bit_ext λr=>by simp[runGate,bit_or,bit_zero]];exact(bin_rep true (memN i) (memN j)).imp id (⟨rfl,·⟩)
 ·cases l with| nil=>exact Or.inl (Or.inl (by simp[runGate,nrm_neg,nrm_zero]))| cons i _=>exact Or.inl (by change nrm (runGate w ⟨.not,i::_⟩)=_\/_\/_;simp only[runGate,List.map_cons,List.headD_cons,nrm_neg];exact oneArg i)
private lemma extract {target} (gs:List Gate) (w:List Sig)
  (legal:∀g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2)
  (hp:proper target) (hout:target∈(execute gs w).map nrm) :
  ∃k S,k<=gs.countP (λg=> !isNot g)/\Live target k S/\∀a∈S,a∈w.map nrm:=by
 induction gs generalizing w with
 | nil=>exact⟨0,{target},by simp,⟨rfl,hp⟩,by simpa[execute]using hout⟩
 | cons g gs ih=>
  obtain⟨k,S,hk,ht,hs⟩:=ih (w++[runGate w g]) (λa ha=>legal a (by simp[ha])) hout
  rw[List.map_append]at hs
  obtain⟨l,T,hl,hu,hT⟩:=@pull_gate _ _ _ ht _ _ (if isNot g then 0 else 1) ((gate_rep w g (legal g (by simp))).imp id λh=>⟨by simp[h.1],h.2⟩) hs
  exact⟨l,T,by rw[List.countP_cons];cases hn:isNot g<;>simp[hn]at hl ⊢<;>omega,hu,hT⟩
private lemma reach_live {raw:List Sig} {T:Sig} (hpT:proper T) (hT:plainWord T=true)
  (hR:raw.all plainWord=true) {p bank} (hr:Reach (raw.map observe) p bank) (ha:Available bank (observe T)) :
  ∃k S,k<=p/\Live T k S/\∀a∈S,a∈raw:=by
 have toSig (w:Wire Row):∃s:Sig,observe s=w:=
  ⟨BitVec.ofNat 4096 (bitsOf (λi=>if h:i<4096 then w ⟨i,h⟩ else false) 4096),
   funext λr=>by simp only[observe,bit,BitVec.getLsbD_ofNat,r.2,decide_true,Bool.true_and,bitsOf_tb,dite_true]⟩
 have hrep {ws:List Sig} {u:Sig} (hu:Available (ws.map observe) (observe u)):u=zero\/u=one\/nrm u∈ws.map nrm:=by
  rcases hu with hm|⟨c,hc⟩|hi
  ·obtain⟨v,hv,he⟩:=List.mem_map.mp hm;exact Or.inr (Or.inr ((bit_ext λr=>congrFun he r)▸List.mem_map_of_mem hv))
  ·cases c<;>[exact Or.inl (bit_ext λr=>(congrFun hc r).trans (bit_zero r).symm);exact Or.inr (Or.inl (bit_ext λr=>(congrFun hc r).trans (bit_one r).symm))]
  ·obtain⟨v,hv,he⟩:=List.mem_map.mp hi
   exact Or.inr (Or.inr (by rw[<-(bit_ext λr=>by rw[bit_neg];have h1:=congrFun he r;simp[observe,inv]at h1;rw[h1,Bool.not_not]:neg v=u),nrm_neg];exact List.mem_map_of_mem hv))
 have hbuild:∀{q bk},Reach (raw.map observe) q bk->∃ws:List Sig,bk=ws.map observe /\
   ∀k S,Live T k S->(∀a∈S,a∈ws.map nrm)->∃l U,l<=q+k/\Live T l U/\∀a∈U,a∈raw:=λ{q}=>by
  induction q with
  | zero=>intro bk h;exact⟨raw,h,λk S hl hs=>⟨k,S,by omega,hl,λa ha=>by
    obtain⟨r,hr,rfl⟩:=List.mem_map.mp (hs a ha);have hpr:=List.all_eq_true.mp hR r hr;simp[plainWord]at hpr;rwa[nrm_id hpr]⟩⟩
  | succ q ih=>
   intro bk ⟨_,a,b,op,hrp,ha',hb',hbk⟩;subst hbk;obtain⟨ws,rfl,hws⟩:=ih hrp
   obtain⟨sa,hsa⟩:=toSig a;obtain⟨sb,hsb⟩:=toSig b;let c:=if op then sa|||sb else sa&&&sb
   have hsc:observe c=combine op a b:=by rw[<-hsa,<-hsb];funext r;cases op<;>simp[c,observe,combine,bit_and,bit_or]
   refine⟨c::ws,by simp[hsc],λk S hl hs=> ?_⟩
   obtain⟨l1,U1,hl1,hlive1,hsub1⟩:=@pull_gate _ _ _ hl _ _ 1 ((bin_rep op (hrep (hsa.symm▸ha')) (hrep (hsb.symm▸hb'))).imp id (⟨rfl,·⟩))
    (show ∀x∈S,x∈ws.map nrm++[nrm c] from λx hx=>(List.mem_cons.mp (List.map_cons ..▸hs x hx)).elim (λe=>List.mem_append_right _ (by simp[e])) (List.mem_append_left _))
   obtain⟨l2,U2,hl2,hlive2,hsub2⟩:=hws l1 U1 hlive1 hsub1;exact⟨l2,U2,by omega,hlive2,hsub2⟩
 obtain⟨ws,rfl,hws⟩:=hbuild hr
 have hTmem:T∈ws.map nrm:=by rcases hrep ha with rfl|rfl|hm;exact absurd rfl hpT.1;exact absurd rfl hpT.2;simp[plainWord]at hT;rwa[nrm_id hT]at hm
 obtain⟨k,S,hk,hl,hs⟩:=hws 0 {T} ⟨rfl,hpT⟩ (λa ha=>(Finset.mem_singleton.mp ha)▸hTmem);exact⟨k,S,by omega,hl,hs⟩
private lemma list_run {T k S} (h:Live T k S) (v:List Sig) (hv:v.Nodup) (he:v.toFinset=S):Run (observe T) k (v.map observe):=by
 classical
 induction h using live_ind generalizing v with
 | stop _=>exact Run.perm ((List.perm_of_nodup_nodup_toFinset_eq hv (List.nodup_singleton T) (by simpa using he)).symm.map _) Run.stop
 | @step k U a b d hd _ _ hab hf tl ih=>
  let rest:=(v.erase a).erase b;have hr:rest.Nodup:=(hv.erase a).erase b
  have er:rest.toFinset=((insert a (insert b U)).erase a).erase b:=by ext x;simp[rest,(hv.erase a).mem_erase_iff,hv.mem_erase_iff,<-he]
  have hrestU x:x∈rest↔x∈U/\x≠a/\x≠b:=by rw[<-List.mem_toFinset,er];simp[Finset.mem_erase,Finset.mem_insert];tauto
  have ar:a∉rest:=λhm=>(hrestU a).mp hm |>.2.1 rfl;have br:b∉rest:=λhm=>(hrestU b).mp hm |>.2.2 rfl
  let ka:=decide (a∈U);let kb:=decide (b∈U);let tailL:=kept ka a (kept kb b rest)
  have hnd_t:tailL.Nodup:=by cases hka:ka<;>cases hkb:kb<;>simp[tailL,kept,hka,hkb,hr,ar,br,hab]
  have hmem_t x:x∈tailL↔x∈U:=by
   have haU:(a∈U)↔ka=true:=(decide_eq_true_iff ..).symm;have hbU:(b∈U)↔kb=true:=(decide_eq_true_iff ..).symm
   cases hka:ka<;>cases hkb:kb<;>(rw[hka]at haU;rw[hkb]at hbU;simp[tailL,kept];grind)
  have prog:=ih (applyOp d a b::tailL) (List.nodup_cons.mpr ⟨λhm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((hmem_t _).mp hm))),hnd_t⟩) (by ext x;simp[hmem_t])
  have hm (sv:Bool) x xs:(kept sv x xs).map observe=kept sv (observe x) (xs.map observe):=by cases sv<;>rfl
  rw[List.map_cons,show observe (applyOp d a b)=comb d (observe a) (observe b) from funext λr=>bit_applyOp r d a b,hm,hm]at prog
  exact Run.perm ((List.perm_of_nodup_nodup_toFinset_eq (show(a::b::rest).Nodup by simp[hab,ar,br,hr]) hv
   (by ext x;simp[List.toFinset_cons,Finset.mem_insert,he,er,Finset.mem_erase];by_cases hxa:x=a<;>by_cases hxb:x=b<;>simp[hxa,hxb])).map _) (Run.two d hd ka kb prog)
private lemma lower_impossible {raw T cap} (hpT:proper T) (hT:plainWord T=true) (hR:raw.all plainWord=true)
  (ess:∀a∈raw,Essential T raw a) (himp:Impossible T cap raw.toFinset):Lower raw T (cap+1):=λp bank hr ha=>by
 obtain⟨k,S,hk,hl,sub⟩:=reach_live hpT hT hR hr ha
 have hS:S=raw.toFinset:=by ext a;rw[List.mem_toFinset];exact⟨sub a,λhm=>let⟨r,s,hd,iso⟩:=ess a hm;raw_required hl raw a sub r s hd iso⟩
 by_contra hlt;exact himp k (by omega) (hS▸hl)
private lemma lower_slice {raw T base G L} (hpT:proper T) (hT:plainWord T=true) (hR:raw.all plainWord=true)
  (hpG:proper G) (r:Row->Row) (eq:restrictRows r (observe T)=observe G)
  (cov:∀a∈raw,Available (base.map observe) (restrictRows r (observe a)))
  (singles:Finset Sig) (ess:∀a∈singles,Essential T raw a) (const:∀a∈singles,Constant (restrictRows r (observe a)))
  (prior:Lower base G L):Lower raw T (L+singles.card):=by
 classical
 intro p bank hr ha;obtain⟨k,S,hk,hl,sub⟩:=reach_live hpT hT hR hr ha
 have hsub:singles⊆S:=λa ha=>let⟨r1,r2,hd,iso⟩:=ess a ha;raw_required hl raw a sub r1 r2 hd iso
 let front:=singles.toList++(S \ singles).toList
 have hnd:front.Nodup:=List.nodup_append.mpr ⟨Finset.nodup_toList _,Finset.nodup_toList _,λ_ ha _ hb e=>(Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (e▸Finset.mem_toList.mp ha)⟩
 have hfin:front.toFinset=S:=by ext a;simp only[front,List.toFinset_append,Finset.mem_union,List.mem_toFinset,Finset.mem_toList,Finset.mem_sdiff];exact⟨λh=>h.elim (λha=>hsub ha) And.left,λha=>if hs:a∈singles then Or.inl hs else Or.inr ⟨ha,hs⟩⟩
 have hpb:=projected_bound r (list_run hl front hnd hfin) (eq▸observe_proper hpG) Reach.start (λ_ hv=>by obtain⟨_,hm,rfl⟩:=List.mem_map.mp hv;obtain⟨a,hmem,rfl⟩:=List.mem_map.mp hm;exact cov a (sub a (by rwa[<-hfin,List.mem_toFinset]))) (λq out hro hgo=>prior q out hro (eq▸hgo))
 have hmass_c:∀xs:List (Wire Row),(∀v∈xs,Constant v)->mass xs=xs.length:=λxs=>by
  induction xs with| nil=>exact λ_=>rfl| cons x _ ih=>intro hc;rw[mass_cons,show cost x=1 by simp[cost,hc x (by simp)],ih λv hv=>hc v (by simp[hv])];simp;omega
 have h1:=hmass_c ((singles.toList.map observe).map (restrictRows r)) λ_ hv=>by obtain⟨_,hm,rfl⟩:=List.mem_map.mp hv;obtain⟨a,ha,rfl⟩:=List.mem_map.mp hm;exact const a (Finset.mem_toList.mp ha)
 simp[front,List.map_append,mass,List.sum_append,List.length_map,Finset.length_toList]at h1 hpb;omega
abbrev Move:=Sig×Sig×Row
def shifted(d r:Row):Row:=if h:r.1+d.1<4096 then ⟨r.1+d.1,h⟩ else ⟨r.1+d.1-4096,by omega⟩
def backwards(d:Row):Row:=Fin.ofNat 4096 (4096-d.1)
def rowMove(m:Move)(r:Row):Row:=if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux(m a b:Sig):Sig:=if m==zero then b else(m&&&a)|||(~~~m&&&b)
def wordMove(m:Move)(a:Sig):Sig:=mux m.1 (a.rotateRight m.2.2.1) (mux m.2.1 (a.rotateRight (backwards m.2.2).1) a)
def movedRow(ms:List Move)(r:Row):Row:=ms.foldl (λj m=>rowMove m j) r
def movedWord(ms:List Move)(a:Sig):Sig:=ms.foldr wordMove a
private lemma bit_moved (ms:List Move) (a:Sig) (r:Row):bit r (movedWord ms a)=bit (movedRow ms r) a:=by
 have hbm:∀(m:Move)(w:Sig)(j:Row),bit j (wordMove m w)=bit (rowMove m j) w:=λm w j=>by
  have hsh:∀(d x:Row)(s:Sig),bit x (s.rotateRight d.1)=bit (shifted d x) s:=λd x s=>by
   simp[bit,x.2,shifted,Nat.mod_eq_of_lt d.2]
   split_ifs<;>(apply congrArg (BitVec.getLsbD s);dsimp;omega)
  have hmx:∀(x:Row)(p u v:Sig),bit x (mux p u v)=if bit x p then bit x u else bit x v:=λx p u v=>by
   unfold mux;by_cases hp:(p==zero)=true
   ·rw[beq_iff_eq.mp hp];simp[bit_zero]
   ·rw[if_neg hp];rw[bit_or,bit_and,bit_and];change (bit x p&&bit x u||bit x (neg p)&&bit x v)=_
    rw[bit_neg];cases bit x p<;>simp
  simp[wordMove,rowMove,hmx,hsh];split_ifs<;>rfl
 induction ms generalizing r with
 | nil=>rfl
 | cons m ms ih=>exact(hbm m _ r).trans (ih _)
def freeWord(roots:List Sig)(w:Sig):Bool:=w==zero||w==one||roots.contains w
def checkMap(ms:List Move)(raw:List Sig)(T:Sig)(base:List Sig)(G:Sig):Bool:=
 (movedWord ms T==G)&&raw.all (λa=>freeWord base (movedWord ms a))
private lemma map_correct {ms raw T base G} (ok:checkMap ms raw T base G=true) :
  restrictRows (movedRow ms) (observe T)=observe G /\
  ∀a∈raw,Available (base.map observe) (restrictRows (movedRow ms) (observe a)):=by
 simp[checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]at ok
 refine⟨funext λr=>(bit_moved ms T r).symm.trans (congrArg (bit r) ok.1),λa ha=> ?_⟩
 have hf:=ok.2 a ha
 simp[freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq]at hf
 have heq:restrictRows (movedRow ms) (observe a)=observe (movedWord ms a):=funext λr=>(bit_moved ms a r).symm
 rw[heq];rcases hf with (h|h)|hm
 ·exact Or.inr (Or.inl ⟨false,funext λr=>by rw[h];exact bit_zero r⟩)
 ·exact Or.inr (Or.inl ⟨true,funext λr=>by rw[h];exact bit_one r⟩)
 ·exact Or.inl (List.mem_map_of_mem hm)
private lemma lower_map {ms raw T base G L} (ok:checkMap ms raw T base G=true) (prior:Lower base G L):Lower raw T L:=by
 obtain⟨heq,cov⟩:=map_correct ok;intro p bank hr ha
 have lift:∀{q bk},Reach (raw.map observe) q bk->∃next,Reach (base.map observe) q next/\∀v,Available bk v->Available next (restrictRows (movedRow ms) v):=λ{q}=>by
  induction q with
  | zero=>intro bk h;exact⟨base.map observe,Reach.start,λv hv=>by
    rcases h▸hv with hm|⟨b,rfl⟩|hm
    ·obtain⟨a,ha,rfl⟩:=List.mem_map.mp hm;exact cov a ha
    ·exact Or.inr (Or.inl ⟨b,rfl⟩)
    ·obtain⟨a,ha,he⟩:=List.mem_map.mp hm;rw[show v=inv (observe a) by rw[<-inv_inv' v,<-he]];exact avail_inv (cov a ha)⟩
  | succ q ih=>
   intro bk ⟨_,a,b,op,hrp,ha',hb',hbk⟩;subst hbk;obtain⟨next,hn,htr⟩:=ih hrp
   refine⟨combine op (restrictRows (movedRow ms) a) (restrictRows (movedRow ms) b)::next,Reach.two op hn (htr _ ha') (htr _ hb'),λv hv=> ?_⟩
   rcases hv with hm|⟨c,rfl⟩|hm
   ·exact(List.mem_cons.mp hm).elim (λe=>e▸Or.inl (List.mem_cons.mpr (Or.inl (by funext r;cases op<;>rfl)))) λht=>available_cons _ (htr _ (Or.inl ht))
   ·exact Or.inr (Or.inl ⟨c,rfl⟩)
   ·exact(List.mem_cons.mp hm).elim (λhe=>by have hi:=congrArg inv he;rw[inv_inv']at hi;rw[hi];exact avail_inv (Or.inl (List.mem_cons.mpr (Or.inl (by funext r;cases op<;>rfl))))) λht=>available_cons _ (htr _ (Or.inr (Or.inr ht)))
 obtain⟨next,hn,htr⟩:=lift hr;exact prior p next hn (heq▸htr _ ha)
def witnessB(T:Sig)(roots:List Sig)(a:Sig)(rs:Row×Row):Bool:=
 (bit rs.1 T !=bit rs.2 T)&&roots.all (λv=>v==a||bit rs.1 v==bit rs.2 v)
def checkEssential(T:Sig)(raw:List Sig)(xs:List (Sig×Row×Row)):Bool:=
 plainWord T&&raw.all plainWord&&xs.all (λe=>witnessB T raw e.1 e.2)
def checkLift (ms:List Move) (T:Sig) (raw:List Sig) (base:List Sig) (G:Sig)
  (xs:List (Sig×Row×Row)):Bool:=
 checkMap ms raw T base G&&checkEssential T raw xs &&
  xs.all (λe=>movedWord ms e.1==zero||movedWord ms e.1==one)
private lemma essential_ok {T raw xs} (ok:checkEssential T raw xs=true) :
  (plainWord T=true/\raw.all plainWord=true)/\∀a∈(xs.map Prod.fst).toFinset,Essential T raw a:=by
 simp only[checkEssential,Bool.and_eq_true]at ok
 refine⟨ok.1,λa ha=> ?_⟩
 obtain⟨e,hm,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ha)
 have hw:=List.all_eq_true.mp ok.2 e hm
 simp[witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]at hw
 exact⟨e.2.1,e.2.2,hw.1,λv hv hne=>(hw.2 v hv).resolve_left hne⟩
private lemma lower_count {raw T} (hpT:proper T) (xs:List (Sig×Row×Row))
  (ok:checkEssential T raw xs=true):Lower raw T ((xs.map Prod.fst).toFinset.card-1):=by
 obtain⟨⟨hT,hR⟩,hess⟩:=essential_ok ok
 intro p bank hr ha;obtain⟨k,S,hk,hl,sub⟩:=reach_live hpT hT hR hr ha
 have le:(xs.map Prod.fst).toFinset⊆S:=λa ha=>let⟨r,s,hd,iso⟩:=hess a ha;raw_required hl raw a sub r s hd iso
 have:=Finset.card_le_card le;have:=live_size hl;omega
private lemma lift_ok {ms T raw base G xs L} (ok:checkLift ms T raw base G xs=true)
  (hpT:proper T) (hpG:proper G) (prior:Lower base G L) :
  Lower raw T (L+(xs.map Prod.fst).toFinset.card):=by
 simp only[checkLift,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]at ok
 obtain⟨eq,cov⟩:=map_correct ok.1.1;obtain⟨⟨hT,hR⟩,hess⟩:=essential_ok ok.1.2
 apply lower_slice hpT hT hR hpG (movedRow ms) eq cov _ hess _ prior
 intro a ha;obtain⟨e,hm,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ha)
 have h1:restrictRows (movedRow ms) (observe e.1)=observe (movedWord ms e.1):=funext λr=>(bit_moved ms e.1 r).symm
 rw[h1];rcases ok.2 e hm with h|h<;>rw[h]
 ·exact⟨false,funext bit_zero⟩
 ·exact⟨true,funext bit_one⟩
def g16Edges:List (Nat×Nat):=
 [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6),(0,7),(2,7),(3,7),(4,7),(5,7)]
def selected(m:Nat):List (Nat×Sig):=
 (List.range 12).filterMap λi=>if m.testBit i then some (i,inputs.getD i zero)else none
def vars(m:Nat):List Sig:=(selected m).map Prod.snd
def vertex(m j:Nat):Sig:=if m.testBit j then inputs.getD j zero else zero
def graphGoal(m:Nat):Sig:=
 let x:=vertex m
 (x 0&&&x 2)|||(x 1&&&x 3)|||(x 0&&&x 4)|||(x 1&&&x 4)|||(x 2&&&x 4)|||(x 0&&&x 5)|||(x 2&&&x 5)|||(x 3&&&x 5)|||(x 0&&&x 6)|||(x 1&&&x 6)|||(x 2&&&x 6)|||(x 4&&&x 6)|||(x 5&&&x 6)|||(x 0&&&x 7)|||(x 2&&&x 7)|||(x 3&&&x 7)|||(x 4&&&x 7)|||(x 5&&&x 7)
def subcube(z o:Nat):Sig:=if z&&&o !=0 then zero else BitVec.ofNat 4096 (subcubeNv 12 z o)
def fixRows(z o:Nat):List Move:=
 (List.range 12).filterMap λj=>
  let x:=inputs.getD j zero;let step:=Fin.ofNat 4096 (1<<<j)
  if z.testBit j then some (zero,x,step)else if o.testBit j then some (~~~x,zero,step)else none
def swapRows(v:Nat):Move:=
 let i:=v&&&15;let j:=v>>>4;let a:=inputs.getD i zero;let b:=inputs.getD j zero
 (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 4096 ((1<<<j)-(1<<<i)))
def supportPairs(mask:Nat):List (Sig×Row×Row):=(selected mask).map λ(i,a)=>(a,0,Fin.ofNat 4096 (1<<<i))
def graphPairs(m hints:Nat):List (Sig×Row×Row):=
 (selected m).map λ(i,a)=>let r:=1<<<((hints>>>(4*i))&&&15);(a,Fin.ofNat 4096 r,Fin.ofNat 4096 (r|||(1<<<i)))
def properB(T:Sig):Bool:=T !=zero&&T !=one
private lemma proper_of (T:Sig) (h:properB T=true):proper T:=by
 simpa only[properB,proper,Bool.and_eq_true,bne_iff_ne]using h
private lemma vars_nodup (m:Nat):(vars m).Nodup:=by
 have hsub:((selected m).map Prod.fst).Sublist (List.range 12):=by
  unfold selected
  have go (l:List Nat):((l.filterMap λi=>if m.testBit i then some (i,inputs.getD i zero)else none).map Prod.fst).Sublist l:=by
   induction l with
   | nil=>exact .slnil
   | cons a l ih=>
    simp[List.filterMap_cons]
    by_cases h:m.testBit a=true
    ·simp only[h,ite_true,List.map_cons];exact .cons_cons a ih
    ·simp[h];exact .cons a ih
  exact go (List.range 12)
 have hsel:∀{j a},(j,a)∈selected m->j<12/\a=inputs.getD j zero:=λh=>by
  obtain⟨v,hv,hh⟩:=List.mem_filterMap.mp h;split at hh<;>[cases hh;contradiction]
  exact⟨List.mem_range.mp hv,rfl⟩
 have heq:vars m=((selected m).map Prod.fst).map (λi=>inputs.getD i zero):=by
  simp only[vars,List.map_map];exact List.map_congr_left λ⟨j,a⟩ hm=>(hsel hm).2
 rw[heq,List.nodup_map_iff_inj_on (List.nodup_range.sublist hsub)]
 intro i hi j hj hij
 exact congrArg Fin.val (inputs_inj (i:=⟨i,List.mem_range.mp (hsub.subset hi)⟩) (j:=⟨j,List.mem_range.mp (hsub.subset hj)⟩) hij)
private lemma supportPairs_card (s:Nat):((supportPairs s).map Prod.fst).toFinset.card=(selected s).length:=by
 rw[show(supportPairs s).map Prod.fst=vars s by simp[supportPairs,vars,List.map_map,Function.comp_def],
  List.toFinset_card_of_nodup (vars_nodup s)];simp[vars]
private lemma graphPairs_card (m hints:Nat):((graphPairs m hints).map Prod.fst).toFinset.card=(selected m).length:=by
 rw[show(graphPairs m hints).map Prod.fst=vars m by simp[graphPairs,vars,List.map_map,Function.comp_def],
  List.toFinset_card_of_nodup (vars_nodup m)];simp[vars]
abbrev Face(m L:Nat):=Lower (vars m) (graphGoal m) L
def Known(entries:List (Nat×Nat)):Prop:=∀e∈entries,Lower (vars e.1) (graphGoal e.1) e.2
theorem baseKnown:Known []:=by simp[Known]
theorem known_cons {entries:List (Nat×Nat)} {m L:Nat}
  (h1:Lower (vars m) (graphGoal m) L) (h2:Known entries):Known ((m,L)::entries):=λe he=>
 (List.mem_cons.mp he).elim (λh=>h▸h1) (h2 e)
def boundsBefore(entries:List (Nat×Nat))(q:Nat):Nat:=
 entries.foldl (λbest e=>if e.1=q then max best e.2 else best) 0
theorem before_sound(entries:List (Nat×Nat))(sound:Known entries)(q:Nat):
  Lower (vars q) (graphGoal q) (boundsBefore entries q):=by
 have go (acc:Nat) (hacc:Lower (vars q) (graphGoal q) acc) (es:List (Nat×Nat)) (hs:Known es) :
   Lower (vars q) (graphGoal q) (es.foldl (λbest e=>if e.1=q then max best e.2 else best) acc):=by
  induction es generalizing acc with
  | nil=>exact hacc
  | cons e es ih=>
   apply ih _ _ λx hx=>hs x (by simp[hx]);dsimp;split
   next eq=>have he:=eq▸hs e (by simp);intro p bank hr ha;exact max_le (hacc p bank hr ha) (he p bank hr ha)
   next=>exact hacc
 exact go 0 (λ_ _ _ _=>Nat.zero_le _) entries sound
def colFree(m z o:Nat):Nat:=m^^^(m&&&(z|||o))
noncomputable def colCheckWith(m:Nat)(T:Sig)(z o q s L:Nat)(prior:Nat->Nat):Bool:=
 let ms:=fixRows z o;let free:=colFree m z o
 forceSig (movedWord ms T) λG=>
 let xs:=supportPairs s;let count:=(selected s).length
 properB G&&(vars m).all (λa=>freeWord (vars free) (movedWord ms a)) &&
  (movedWord ms (subcube z o)==one) &&
  (if q=0 then checkEssential G (vars free) xs&&decide (L<=count-1)
   else forceSig (graphGoal q) λGq=>
    properB Gq&&checkLift (fixRows (colFree free q 0) 0) G (vars free) (vars q) Gq xs &&
    decide (L<=prior q+count))
private lemma colCheckWith_explicit {m z o q s L:Nat} {prior:Nat->Nat}
  (valid:∀q',Lower (vars q') (graphGoal q') (prior q'))
  (ok:colCheckWith m (graphGoal m) z o q s L prior=true) :
  let ms:=fixRows z o;let free:=colFree m z o
  (∀r:Row,bit (movedRow ms r) (subcube z o)=true) /\
  (∀a∈vars m,Available ((vars free).map observe) (restrictRows (movedRow ms) (observe a))) /\
  ¬Constant (restrictRows (movedRow ms) (observe (graphGoal m))) /\
  (∀p bank,Reach ((vars free).map observe) p bank ->
   Available bank (restrictRows (movedRow ms) (observe (graphGoal m)))->L<=p):=by
 simp[colCheckWith,forceSig_eq,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]at ok
 set ms:=fixRows z o;set G:=movedWord ms (graphGoal m)
 have hobsG:restrictRows (movedRow ms) (observe (graphGoal m))=observe G:=funext λr=>(bit_moved ms _ r).symm
 refine⟨λr=>(bit_moved ms _ r).symm.trans (by rw[ok.1.2];exact bit_one r),λa ha=> ?_,
  hobsG▸observe_proper (proper_of _ ok.1.1.1),λp bank hr ha=> ?_⟩
 ·have hf:=ok.1.1.2 a ha
  simp[freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq]at hf
  rw[show restrictRows (movedRow ms) (observe a)=observe (movedWord ms a) from funext λr=>(bit_moved ms a r).symm]
  rcases hf with (h|h)|hm
  ·exact Or.inr (Or.inl ⟨false,funext λr=>by rw[h];exact bit_zero r⟩)
  ·exact Or.inr (Or.inl ⟨true,funext λr=>by rw[h];exact bit_one r⟩)
  ·exact Or.inl (List.mem_map_of_mem hm)
 ·rw[hobsG]at ha;have hh:=ok.2
  by_cases hq:q=0
  ·simp[hq]at hh
   rw[<-supportPairs_card s]at hh;exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) _ hh.1 p bank hr ha)
  ·simp[hq]at hh
   rw[<-supportPairs_card s]at hh
   exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)
noncomputable def carryOK(old rep:Nat)(swaps:List Nat):Bool:=
 forceSig (graphGoal old) λT=>forceSig (graphGoal rep) λG=>checkMap (swaps.map swapRows) (vars old) T (vars rep) G
noncomputable def dropLiftOK(old sub hints:Nat):Bool:=
 forceSig (graphGoal old) λT=>forceSig (graphGoal sub) λG=>
 properB T&&properB G&&checkLift (fixRows (old^^^sub) 0) T (vars old) (vars sub) G (graphPairs (old^^^sub) hints)
noncomputable def baseLowerOK(m hints L:Nat):Bool:=
 forceSig (graphGoal m) λT=>properB T&&checkEssential T (vars m) (graphPairs m hints)&&decide (L<=(selected m).length-1)
inductive StepEntry where
 | base (m hints L:Nat)
 | carry (old rep L:Nat) (swaps:List Nat)
 | drop (old sub hints Lsub L:Nat)
def stepOut:StepEntry->Nat×Nat
 | .base m _ L=>(m,L)
 | .carry old _ L _=>(old,L)
 | .drop old _ _ _ L=>(old,L)
noncomputable def stepCheck(entries:List (Nat×Nat)):StepEntry->Bool
 | .base m hints L=>baseLowerOK m hints L
 | .carry old rep L swaps=>decide (L<=boundsBefore entries rep)&&carryOK old rep swaps
 | .drop old sub hints Lsub L=>
  decide (Lsub<=boundsBefore entries sub)&&dropLiftOK old sub hints&&decide (L<=Lsub+(selected (old^^^sub)).length)
def applyStepsEntries(entries:List (Nat×Nat)):List StepEntry->List (Nat×Nat)
 | []=>entries
 | s::rest=>applyStepsEntries (stepOut s::entries) rest
noncomputable def checkSteps(entries:List (Nat×Nat)):List StepEntry->Bool
 | []=>true
 | s::rest=>stepCheck entries s&&checkSteps (stepOut s::entries) rest
theorem known_of_steps:∀(steps:List StepEntry)(entries:List (Nat×Nat)),
  Known entries->checkSteps entries steps=true->Known (applyStepsEntries entries steps)
 | [],entries,hk,_=>hk
 | s::rest,entries,hk,hchk=>by
  simp[checkSteps,Bool.and_eq_true]at hchk
  apply known_of_steps rest (stepOut s::entries) _ hchk.2
  refine known_cons ?_ hk
  cases s with
  | base m hints L=>
   have h:=hchk.1;simp[stepCheck,baseLowerOK,forceSig_eq,Bool.and_eq_true,decide_eq_true_eq]at h
   rw[<-graphPairs_card m hints]at h
   intro p bank hr ha;exact h.2.trans (lower_count (proper_of _ h.1.1) _ h.1.2 p bank hr ha)
  | carry old rep L swaps=>
   have h:=hchk.1;simp[stepCheck,carryOK,forceSig_eq,Bool.and_eq_true,decide_eq_true_eq]at h
   intro p bank hr ha;exact h.1.trans (lower_map h.2 (before_sound entries hk rep) p bank hr ha)
  | drop old sub hints Lsub L=>
   have h:=hchk.1;simp[stepCheck,dropLiftOK,forceSig_eq,Bool.and_eq_true,decide_eq_true_eq]at h
   rw[<-graphPairs_card (old^^^sub) hints]at h
   have hs:Lower (vars sub) (graphGoal sub) Lsub:=λp b hr ha=>h.1.1.trans (before_sound entries hk sub p b hr ha)
   intro p bank hr ha;exact h.2.trans (lift_ok h.1.2.2 (proper_of _ h.1.2.1.1) (proper_of _ h.1.2.1.2) hs p bank hr ha)
def unpackSwaps:Nat->Nat->List Nat->List Nat
 | 0,_,acc=>acc
 | k+1,p,acc=>unpackSwaps k (Nat.shiftRight p 8) (Nat.land p 255::acc)
def unpackStep(w:Nat):StepEntry:=
 let tag:=Nat.land w 3
 let oldM:=Nat.land (Nat.shiftRight w 2) 0xfff
 let refM:=Nat.land (Nat.shiftRight w 14) 0xfff
 let L:=Nat.land (Nat.shiftRight w 26) 31
 let Lsub:=Nat.land (Nat.shiftRight w 31) 31
 let len:=Nat.land (Nat.shiftRight w 36) 15
 let pay:=Nat.shiftRight w 40
 if Nat.beq tag 0 then .base oldM pay L
 else if Nat.beq tag 1 then .carry oldM refM L (unpackSwaps len pay [])
 else .drop oldM refM pay Lsub L
def packedStepsSlice(tab:Array Nat)(lo hi:Nat):List StepEntry:=
 (List.range (hi-lo)).map λi=>unpackStep (tab.getD (lo+i) 0)
def applyPackedSteps(entries:List (Nat×Nat))(tab:Array Nat)(lo hi:Nat):List (Nat×Nat):=
 applyStepsEntries entries (packedStepsSlice tab lo hi)
noncomputable def checkPackedSteps(entries:List (Nat×Nat))(tab:Array Nat)(lo hi:Nat):Bool:=
 checkSteps entries (packedStepsSlice tab lo hi)
theorem known_of_packedSteps (tab:Array Nat) (lo hi:Nat) (entries:List (Nat×Nat))
  (hk:Known entries) (hok:checkPackedSteps entries tab lo hi=true) :
  Known (applyPackedSteps entries tab lo hi):=
 known_of_steps (packedStepsSlice tab lo hi) entries hk hok
noncomputable def faceRootOK(m hints:Nat):Bool:=
 forceSig (graphGoal m) λT=>properB T&&plainWord T&&(vars m).all plainWord&&checkEssential T (vars m) (graphPairs m hints)
theorem lowerOfFaceRoot {m hints cap:Nat} (hroot:faceRootOK m hints=true)
  (himp:Impossible (graphGoal m) cap (vars m).toFinset):Lower (vars m) (graphGoal m) (cap+1):=by
 simp only[faceRootOK,forceSig_eq,Bool.and_eq_true]at hroot
 have hess:=(essential_ok hroot.2).2
 apply lower_impossible (proper_of _ hroot.1.1.1) hroot.1.1.2 hroot.1.2 (λa ha=> ?_) himp
 exact hess a (by rw[show(graphPairs m hints).map Prod.fst=vars m by simp[graphPairs,vars,List.map_map,Function.comp_def]];exact List.mem_toFinset.mpr ha)
def edgeFlat60253:List Nat:=
 [0,2,1,3,0,4,1,4,2,4,0,5,2,5,3,5,0,6,1,6,2,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7]
def target60253(x:Fin 8->Bool):Bool:=
 decide (∃i < edgeFlat60253.length / 2,
  (List.ofFn x).getD (edgeFlat60253.getD (2*i) 0) false=true /\
  (List.ofFn x).getD (edgeFlat60253.getD (2*i+1) 0) false=true)
def witness60253:List Gate:=
 [⟨.or,[4,6]⟩,⟨.or,[0,2]⟩,⟨.or,[4,5]⟩,⟨.or,[0,10]⟩,⟨.or,[5,7]⟩,⟨.or,[1,12]⟩,⟨.or,[8,12]⟩,⟨.or,[2,6]⟩,⟨.or,[15,7]⟩,⟨.and,[1,8]⟩,⟨.and,[9,14]⟩,⟨.and,[3,13]⟩,⟨.and,[11,16]⟩,⟨.or,[17,18]⟩,⟨.or,[19,20]⟩,⟨.or,[21,22]⟩]
private lemma avail_mono {R:Type} {p1 p2:List (Wire R)} (hsub:∀x∈p1,x∈p2) {v} (h:Available p1 v):Available p2 v:=by
 rcases h with hm|hc|hi
 ·exact Or.inl (hsub _ hm)
 ·exact Or.inr (Or.inl hc)
 ·exact Or.inr (Or.inr (hsub _ hi))
private lemma avail_inv' {R:Type} {p:List (Wire R)} {v} (h:Available p v):Available p (inv v):=by
 rcases h with hm|⟨b,hb⟩|hi
 ·exact Or.inr (Or.inr (by rw[show inv (inv v)=v from funext λr=>by simp[inv]];exact hm))
 ·exact Or.inr (Or.inl ⟨!b,funext λr=>by simp[inv,congrFun hb r]⟩)
 ·exact Or.inl hi
private lemma execute_reach (gs:List Gate) (raw:List Sig)
  (hleg:∀g∈gs,(g.op=GateOp.and\/g.op=GateOp.or\/g.op=GateOp.not)/\g.inputs.length<=2) :
  ∃q bank,q<=gs.countP (λg=> !isNot g)/\Reach (raw.map observe) q bank /\
   ∀a∈execute gs raw,Available bank (observe a):=by
 have go:∀(gs:List Gate)(w:List Sig)(p:Nat)(bank:List (Wire Row)),
   (∀g∈gs,(g.op=GateOp.and\/g.op=GateOp.or\/g.op=GateOp.not)/\g.inputs.length<=2) ->
   Reach (raw.map observe) p bank->(∀a∈w,Available bank (observe a)) ->
   ∃q bank',q<=p+gs.countP (λg=> !isNot g)/\Reach (raw.map observe) q bank' /\
    ∀a∈execute gs w,Available bank' (observe a):=λgs=>by
  induction gs with
  | nil=>exact λw p bank _ hr hw=>⟨p,bank,by simp,hr,hw⟩
  | cons g gs ih=>
   intro w p bank hlg hr hw
   have hgw:=hlg g (by simp)
   have getA:∀idx,Available bank (observe (w.getD idx zero)):=λidx=>by
    simp only[List.getD_eq_getElem?_getD]
    cases hq:w[idx]? with
    | none=>exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
    | some v=>exact hw v (List.mem_of_getElem? hq)
   have hstep:∃d bank1,d<=(if !isNot g then 1 else 0)/\Reach (raw.map observe) (p+d) bank1 /\
     (∀x∈bank,x∈bank1)/\Available bank1 (observe (runGate w g)):=by
    obtain⟨op,l⟩:=g;obtain⟨hop,hlen⟩:=hgw
    rcases hop with rfl|rfl|rfl
    ·match l,hlen with
     | [],_=>exact⟨0,bank,by simp[isNot],hr,λ_ h=>h,Or.inr (Or.inl ⟨true,funext λr=>by simp[observe,runGate,bit_one]⟩)⟩
     | [i],_=>exact⟨0,bank,by simp[isNot],hr,λ_ h=>h,by
       rw[show runGate w ⟨.and,[i]⟩=w.getD i zero from bit_ext λr=>by simp[runGate,bit_and,bit_one]]
       exact getA i⟩
     | [i,j],_=>
      refine⟨1,combine false (observe (w.getD i zero)) (observe (w.getD j zero))::bank,by simp[isNot],
       Reach.two false hr (getA i) (getA j),λ_ h=>List.mem_cons_of_mem _ h,Or.inl ?_⟩
      have he:observe (runGate w ⟨.and,[i,j]⟩)=combine false (observe (w.getD i zero)) (observe (w.getD j zero)):=
       funext λr=>by simp[observe,combine,runGate,bit_and,bit_one]
      rw[he];exact List.mem_cons_self
    ·match l,hlen with
     | [],_=>exact⟨0,bank,by simp[isNot],hr,λ_ h=>h,Or.inr (Or.inl ⟨false,funext λr=>by simp[observe,runGate,bit_zero]⟩)⟩
     | [i],_=>exact⟨0,bank,by simp[isNot],hr,λ_ h=>h,by
       rw[show runGate w ⟨.or,[i]⟩=w.getD i zero from bit_ext λr=>by simp[runGate,bit_or,bit_zero]]
       exact getA i⟩
     | [i,j],_=>
      refine⟨1,combine true (observe (w.getD i zero)) (observe (w.getD j zero))::bank,by simp[isNot],
       Reach.two true hr (getA i) (getA j),λ_ h=>List.mem_cons_of_mem _ h,Or.inl ?_⟩
      have he:observe (runGate w ⟨.or,[i,j]⟩)=combine true (observe (w.getD i zero)) (observe (w.getD j zero)):=
       funext λr=>by simp[observe,combine,runGate,bit_or,bit_zero]
      rw[he];exact List.mem_cons_self
    ·cases l with
     | nil=>exact⟨0,bank,by simp[isNot],hr,λ_ h=>h,Or.inr (Or.inl ⟨true,funext λr=>by simp[observe,runGate,bit_neg,bit_zero]⟩)⟩
     | cons i tail=>
      refine⟨0,bank,by simp[isNot],hr,λ_ h=>h,?_⟩
      have he:observe (runGate w ⟨.not,i::tail⟩)=inv (observe (w.getD i zero)):=
       funext λr=>by simp[observe,inv,runGate,bit_neg]
      rw[he];exact avail_inv' (getA i)
   obtain⟨d,bank1,hd,hr1,hsub,hnew⟩:=hstep
   obtain⟨q,bank',hq,hr',hw'⟩:=ih (w++[runGate w g]) (p+d) bank1
    (λx hx=>hlg x (by simp[hx])) hr1 (λa ha=>by
     simp only[List.mem_append,List.mem_singleton]at ha
     rcases ha with hw1|rfl
     ·exact avail_mono hsub (hw a hw1)
     ·exact hnew)
   refine⟨q,bank',?_,hr',hw'⟩
   simp only[List.countP_cons];split at hd<;>simp_all<;>omega
 obtain⟨q,bank,hq,hr,hw⟩:=go gs raw 0 (raw.map observe) hleg Reach.start (λa ha=>Or.inl (List.mem_map_of_mem ha))
 exact⟨q,bank,by omega,hr,hw⟩
private lemma vars255_eq :
  vars 255=[inputs.getD 0 zero,inputs.getD 1 zero,inputs.getD 2 zero,inputs.getD 3 zero,
    inputs.getD 4 zero,inputs.getD 5 zero,inputs.getD 6 zero,inputs.getD 7 zero]:=by
 change ((List.range 12).filterMap λi=>if(255:Nat).testBit i then some (i,inputs.getD i zero)else none).map Prod.snd=_
 rw[show List.range 12=[0,1,2,3,4,5,6,7,8,9,10,11] from rfl]
 simp[show(255:Nat).testBit 0=true by decide,show(255:Nat).testBit 1=true by decide,
   show(255:Nat).testBit 2=true by decide,show(255:Nat).testBit 3=true by decide,
   show(255:Nat).testBit 4=true by decide,show(255:Nat).testBit 5=true by decide,
   show(255:Nat).testBit 6=true by decide,show(255:Nat).testBit 7=true by decide,
   show(255:Nat).testBit 8=false by decide,show(255:Nat).testBit 9=false by decide,
   show(255:Nat).testBit 10=false by decide,show(255:Nat).testBit 11=false by decide]
private lemma vars255_map_bit (r:Row) :
  (vars 255).map (bit r)=List.ofFn (λi:Fin 8=>r.1.testBit i.1):=by
 rw[vars255_eq]
 exact List.ext_getElem (by simp) λi h1 h2=>by
  have hi:i<8:=by simp at h2;exact h2
  simp only[List.getElem_ofFn]
  have hk:∀k:Fin 8,([inputs.getD 0 zero,inputs.getD 1 zero,inputs.getD 2 zero,inputs.getD 3 zero,
    inputs.getD 4 zero,inputs.getD 5 zero,inputs.getD 6 zero,inputs.getD 7 zero].map (bit r))[k.1]'(by simp)=r.1.testBit k.1:=by
   intro k;fin_cases k<;>exact input_coords ⟨_,by omega⟩ r
  exact hk ⟨i,hi⟩
private lemma bit_graphGoal_255_eq (r:Row) :
  bit r (graphGoal 255)=target60253 (λi:Fin 8=>r.1.testBit i.1):=by
 have h1:∀u v,u<8->v<8->bit r (vertex 255 u&&&vertex 255 v)=(r.1.testBit u&&r.1.testBit v):=by
  intro u v hu hv
  have htu:(255:Nat).testBit u=true:=by
   have:∀k:Fin 8,(255:Nat).testBit k.1=true:=by decide
   exact this ⟨u,hu⟩
  have htv:(255:Nat).testBit v=true:=by
   have:∀k:Fin 8,(255:Nat).testBit k.1=true:=by decide
   exact this ⟨v,hv⟩
  rw[bit_and];simp only[vertex,htu,htv,ite_true,input_coords ⟨u,by omega⟩ r,input_coords ⟨v,by omega⟩ r]
 have h_all:∀b0 b1 b2 b3 b4 b5 b6 b7:Bool,
   ((b0&&b2)||(b1&&b3)||(b0&&b4)||(b1&&b4)||(b2&&b4)||(b0&&b5)||(b2&&b5)||(b3&&b5)||(b0&&b6)||(b1&&b6)||(b2&&b6)||(b4&&b6)||(b5&&b6)||(b0&&b7)||(b2&&b7)||(b3&&b7)||(b4&&b7)||(b5&&b7)) =
   target60253 ![b0,b1,b2,b3,b4,b5,b6,b7]:=by decide +kernel
 have hvec:(λi:Fin 8=>r.1.testBit i.1) =
   ![r.1.testBit 0,r.1.testBit 1,r.1.testBit 2,r.1.testBit 3,
    r.1.testBit 4,r.1.testBit 5,r.1.testBit 6,r.1.testBit 7]:=by
  funext i;fin_cases i<;>rfl
 rw[hvec,<-h_all]
 simp[graphGoal,bit_or,h1 0 2 (by omega) (by omega),h1 1 3 (by omega) (by omega),h1 0 4 (by omega) (by omega),h1 1 4 (by omega) (by omega),h1 2 4 (by omega) (by omega),h1 0 5 (by omega) (by omega),h1 2 5 (by omega) (by omega),h1 3 5 (by omega) (by omega),h1 0 6 (by omega) (by omega),h1 1 6 (by omega) (by omega),h1 2 6 (by omega) (by omega),h1 4 6 (by omega) (by omega),h1 5 6 (by omega) (by omega),h1 0 7 (by omega) (by omega),h1 2 7 (by omega) (by omega),h1 3 7 (by omega) (by omega),h1 4 7 (by omega) (by omega),h1 5 7 (by omega) (by omega)]
private lemma witness60253_mono :
  ∀g∈witness60253,(g.op=GateOp.and\/g.op=GateOp.or)/\g.inputs.length<=2:=by
 intro g hg
 simp only[witness60253,List.mem_cons,List.not_mem_nil,or_false]at hg
 rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp
private lemma witness60253_eval (x:Fin 8->Bool) :
  Circuit.eval ⟨witness60253,23⟩ (List.ofFn x)=target60253 x:=by
 have hall:∀b0 b1 b2 b3 b4 b5 b6 b7:Bool,
   Circuit.eval ⟨witness60253,23⟩ (List.ofFn ![b0,b1,b2,b3,b4,b5,b6,b7]) =
   target60253 ![b0,b1,b2,b3,b4,b5,b6,b7]:=by decide +kernel
 have hx:x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7]:=by funext i;fin_cases i<;>rfl
 rw[hx];exact hall (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
theorem oneNot_combine_60253(hlow:Face 255 15):
  ∀(gates:List Gate)(o:ℕ),
   (∀g∈gates,(g.op=GateOp.and\/g.op=GateOp.or\/g.op=GateOp.not)/\g.inputs.length<=2) ->
   (∀i j:Fin gates.length,(gates.get i).op=GateOp.not->(gates.get j).op=GateOp.not->i=j) ->
   (∀x:Fin 8->Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn x)=target60253 x) ->
   ∃(gates':List Gate)(o':ℕ),
    (∀g∈gates',(g.op=GateOp.and\/g.op=GateOp.or)/\g.inputs.length<=2) /\
    gates'.length<=gates.length /\
    ∀x:Fin 8->Bool,Circuit.eval ⟨gates',o'⟩ (List.ofFn x)=target60253 x:=by
 intro gates o hleg _hone hcomp
 by_cases hnot:∃g∈gates,g.op=GateOp.not
 ·have hfit:∀g∈gates,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp):=
   λg hg=>by rcases(hleg g hg).1 with h|h|h<;>simp[h]
  have hT_eq:(execute gates (vars 255)).getD o zero=graphGoal 255:=bit_ext λr=>by
   have h1:=execute_bits gates r (vars 255) hfit
   have hev:bit r ((execute gates (vars 255)).getD o zero)=Circuit.eval ⟨gates,o⟩ ((vars 255).map (bit r)):=by
    rw[<-b_read r (execute gates (vars 255)) o,h1];rfl
   rw[hev,vars255_map_bit r,hcomp,bit_graphGoal_255_eq r]
  obtain⟨q,bank,hq,hr,hmem⟩:=execute_reach gates (vars 255) hleg
  have hav:Available bank (observe (graphGoal 255)):=by
   rw[<-hT_eq];simp only[List.getD_eq_getElem?_getD]
   cases hm:(execute gates (vars 255))[o]? with
   | none=>exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
   | some v=>exact hmem v (List.mem_of_getElem? hm)
  have h14:15<=q:=hlow q bank hr hav
  have hcnt:gates.countP (λg=> !isNot g)+1<=gates.length:=by
   obtain⟨g,hg,ho⟩:=hnot
   have hpos:0<gates.countP isNot:=List.countP_pos_iff.mpr ⟨g,hg,by simp[isNot,ho]⟩
   have hsum:∀gs:List Gate,gs.countP isNot+gs.countP (λg=> !isNot g)=gs.length:=λgs=>by
    induction gs with| nil=>rfl| cons x _ ih=>simp only[List.countP_cons,List.length_cons];cases isNot x<;>simp<;>omega
   have:=hsum gates;omega
  exact⟨witness60253,23,witness60253_mono,by change 16<=gates.length;omega,witness60253_eval⟩
 ·exact⟨gates,o,λg hg=>⟨(hleg g hg).1.imp_right λh=>h.resolve_right λhn=>hnot ⟨g,hg,hn⟩,(hleg g hg).2⟩,le_rfl,hcomp⟩
def activeVars(mask:Nat):List Nat:=(List.range 12).filter (λi=>mask.testBit i)
private lemma activeVars_sub (mask:Nat):(activeVars mask).Sublist (List.range 12):=List.filter_sublist
private lemma activeVars_nd (mask:Nat):(activeVars mask).Nodup:=List.nodup_range.sublist (activeVars_sub mask)
private lemma activeVars_mem (mask i:Nat):i∈activeVars mask↔i<12/\mask.testBit i=true:=by
 simp[activeVars,List.mem_filter,List.mem_range]
private lemma activeVars_le (mask:Nat):(activeVars mask).length<=12:=by
 simpa using (activeVars_sub mask).length_le
def idxInList:List Nat->Nat->Nat->Option Nat
 | [],_,_=>none
 | a::l,x,idx=>if a==x then some idx else idxInList l x (idx+1)
private lemma idxInList_some {l:List Nat} {x idx k:Nat} (h:idxInList l x idx=some k) :
  ∃h1:idx<=k,∃h2:k < idx+l.length,l[k-idx]'(by omega)=x:=by
 induction l generalizing idx with
 | nil=>simp[idxInList]at h
 | cons a l ih=>
  simp[idxInList,beq_iff_eq]at h;split at h
  next ha=>cases h;exact⟨Nat.le_refl _,by simp,by simpa using ha⟩
  next=>
   obtain⟨h1,h2,h3⟩:=ih h
   refine⟨by omega,by simp;omega,?_⟩
   have hidx:k-idx=(k-(idx+1))+1:=by omega
   simpa[hidx]using h3
private lemma idxInList_get {l:List Nat} (nd:l.Nodup) {i:Nat} (hi:i<l.length) :
  idxInList l l[i] 0=some i:=by
 have go (l:List Nat) (nd:l.Nodup) (base i:Nat) (hi:i<l.length):idxInList l l[i] base=some (base+i):=by
  induction l generalizing base i with
  | nil=>simp at hi
  | cons a l ih=>
   obtain⟨hn,nd'⟩:=List.nodup_cons.mp nd
   cases i with
   | zero=>simp[idxInList]
   | succ i'=>
    have hne:a≠l[i']'(by simp at hi;exact hi):=λe=>hn (e▸List.getElem_mem _)
    simp[List.getElem_cons_succ,idxInList,beq_iff_eq,hne]
    simpa[show base+1+i'=base+(i'+1) by omega]using ih nd' (base+1) i' (by simp at hi;exact hi)
 simpa using go l nd 0 i hi
def faceEdgesNv(mask:Nat):List (Nat×Nat):=
 let av:=activeVars mask
 g16Edges.filterMap λ(u,v)=>
  match idxInList av u 0,idxInList av v 0 with
  | some iu,some iv=>some (iu,iv)
  | _,_=>none
def faceGoalNv(mask:Nat):Nat:=
 let nv:=(activeVars mask).length
 (faceEdgesNv mask).foldl (λacc e=>Nat.lor acc (Nat.land (hiC nv e.1) (hiC nv e.2))) 0
def efCNv(mask u:Nat):Nat:=
 let g:=faceGoalNv mask
 Nat.xor g (flipURaw (activeVars mask).length u g)
def varsNv(nv:Nat):List Nat:=(List.range nv).map (hiC nv)
private lemma faceEdgesNv_lt {mask:Nat} {e:Nat×Nat} (he:e∈faceEdgesNv mask) :
  e.1<(activeVars mask).length/\e.2<(activeVars mask).length:=by
 obtain⟨⟨u,v⟩,_,hf⟩:=List.mem_filterMap.mp he
 cases h1:idxInList (activeVars mask) u 0<;>cases h2:idxInList (activeVars mask) v 0<;>simp[h1,h2]at hf
 rcases hf with rfl;obtain⟨_,ha,_⟩:=idxInList_some h1;obtain⟨_,hb,_⟩:=idxInList_some h2;exact⟨by simpa using ha,by simpa using hb⟩
private lemma faceGoalNv_tb (mask r:Nat) :
  (faceGoalNv mask).testBit r=(faceEdgesNv mask).any (λe=>(hiC (activeVars mask).length e.1).testBit r&&(hiC (activeVars mask).length e.2).testBit r):=by
 unfold faceGoalNv
 have go (es:List (Nat×Nat)) (acc:Nat) :
   (es.foldl (λa e=>Nat.lor a (Nat.land (hiC (activeVars mask).length e.1) (hiC (activeVars mask).length e.2))) acc).testBit r =
   (acc.testBit r||es.any λe=>(hiC (activeVars mask).length e.1).testBit r&&(hiC (activeVars mask).length e.2).testBit r):=by
  induction es generalizing acc with
  | nil=>simp
  | cons e es ih=>rw[List.foldl_cons,ih,Nat.lor_eq,Nat.land_eq,Nat.testBit_or,Nat.testBit_and,List.any_cons,Bool.or_assoc]
 simpa using go (faceEdgesNv mask) 0
theorem faceGoalNv_lt(mask:Nat):ValidWord (activeVars mask).length (faceGoalNv mask):=by
 apply lt_two_pow_of_testBit;intro r hr
 rw[faceGoalNv_tb];apply Bool.eq_false_iff.mpr;intro ha
 obtain⟨e,hm,hb⟩:=List.any_eq_true.mp ha
 have hlt:=faceEdgesNv_lt hm
 rw[hiC_bits (activeVars_le mask) hlt.1]at hb
 simp[Nat.not_lt_of_ge hr]at hb
theorem efCNv_spec(mask:Nat):EfSpec (activeVars mask).length (faceGoalNv mask) (efCNv mask):=
 efSpec_of_eq (activeVars_le mask) (faceGoalNv_lt mask) (λ_ _=>rfl)
private def scatterBits (av:List Nat) (r:Nat):Nat:=
 let rec go:List Nat->Nat->Nat->Nat
  | [],_,acc=>acc
  | j::rest,k,acc=>go rest (k+1) (if r.testBit k then acc|||(1<<<j)else acc)
 go av 0 0
private lemma scatterBits_tb (av:List Nat) (r j:Nat) :
  (scatterBits av r).testBit j=true↔∃k,∃hk:k<av.length,av[k]=j/\r.testBit k=true:=by
 unfold scatterBits
 have go (l:List Nat) (k0 acc:Nat) :
   (scatterBits.go r l k0 acc).testBit j=true ↔
   acc.testBit j=true\/∃i,∃hi:i<l.length,l[i]=j/\r.testBit (k0+i)=true:=by
  induction l generalizing k0 acc with
  | nil=>simp[scatterBits.go]
  | cons a l ih=>
   simp only[scatterBits.go,ih]
   have hite:(if r.testBit k0=true then acc|||1<<<a else acc).testBit j=true ↔
     acc.testBit j=true\/(a=j/\r.testBit k0=true):=by
    cases h:r.testBit k0<;>simp[Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow]
   rw[hite];constructor
   ·rintro ((ha| ⟨rfl,hr⟩)| ⟨i,hi,he,hr⟩)
    ·exact Or.inl ha
    ·exact Or.inr ⟨0,by simp,rfl,by simpa using hr⟩
    ·exact Or.inr ⟨i+1,by simp[hi],by simpa using he,by simpa[show k0+(i+1)=k0+1+i by omega]using hr⟩
   ·rintro (ha| ⟨i,hi,he,hr⟩)
    ·exact Or.inl (Or.inl ha)
    ·cases i with
     | zero=>exact Or.inl (Or.inr ⟨by simpa using he,by simpa using hr⟩)
     | succ i'=>exact Or.inr ⟨i',by simp at hi;exact hi,by simpa using he,by simpa[show k0+1+i'=k0+(i'+1) by omega]using hr⟩
 simpa using go av 0 0
private lemma scatterBits_lt (mask r:Nat):scatterBits (activeVars mask) r<4096:=
 lt_two_pow_of_testBit (k:=12) λj hj=>Bool.eq_false_iff.mpr λht=>by
  obtain⟨k,hk,rfl,_⟩:=(scatterBits_tb _ r j).mp ht
  have:=((activeVars_mem mask _).mp (List.getElem_mem hk)).1;omega
private def liftRow (mask r:Nat):Row:=⟨scatterBits (activeVars mask) r,scatterBits_lt mask r⟩
private lemma liftRow_tb (mask r k:Nat) (hk:k<(activeVars mask).length) :
  (liftRow mask r).1.testBit (activeVars mask)[k]=r.testBit k:=by
 apply Bool.eq_iff_iff.mpr;rw[show(liftRow mask r).1=scatterBits (activeVars mask) r from rfl,scatterBits_tb]
 exact⟨λ⟨k',hk',he,hr⟩=>((List.Nodup.getElem_inj_iff (activeVars_nd mask)).mp he)▸hr,λhr=>⟨k,hk,rfl,hr⟩⟩
private def packBits (av:List Nat) (r:Nat):Nat:=bitsOf (λk=>r.testBit (av.getD k 0)) av.length
private lemma packBits_tb (av:List Nat) (r k:Nat) :
 (packBits av r).testBit k=(decide (k<av.length)&&r.testBit (av.getD k 0)):=bitsOf_tb _ _ k
private lemma packBits_lt (av:List Nat) (r:Nat):packBits av r<2^av.length:=bitsOf_lt _ _
private def projRow (mask:Nat) (r:Row):RowNv (activeVars mask).length:=
 ⟨packBits (activeVars mask) r.1,packBits_lt _ r.1⟩
private lemma projRow_tb (mask:Nat) (r:Row) {k:Nat} (hk:k<(activeVars mask).length) :
  (projRow mask r).1.testBit k=r.1.testBit (activeVars mask)[k]:=by
 change (packBits (activeVars mask) r.1).testBit k=_
 rw[packBits_tb];simp[hk]
private lemma proj_lift (mask:Nat) (r:RowNv (activeVars mask).length) :
  projRow mask (liftRow mask r.1)=r:=Fin.ext <| Nat.eq_of_testBit_eq λk=>by
 by_cases hk:k<(activeVars mask).length
 ·rw[projRow_tb mask _ hk,liftRow_tb mask r.1 k hk]
 ·change (packBits (activeVars mask) _).testBit k=_
  rw[packBits_tb,decide_eq_false hk,Bool.false_and,testBit_eq_false_of_lt_pow r.2 (Nat.le_of_not_lt hk)]
private lemma active_var_dep (mask:Nat) {i:Nat} (hi:i<12) (hmi:mask.testBit i=true) (r:Row) :
  bit (liftRow mask (projRow mask r).1) (inputs.getD i zero)=bit r (inputs.getD i zero):=by
 obtain⟨k,hk,hgk⟩:=List.getElem_of_mem ((activeVars_mem mask i).mpr ⟨hi,hmi⟩)
 rw[input_coords ⟨i,hi⟩,input_coords ⟨i,hi⟩];dsimp
 rw[<-hgk,liftRow_tb mask _ k hk,projRow_tb mask r hk]
private lemma bit_graphGoal_eq (mask:Nat) (r:Row) :
  bit r (graphGoal mask)=g16Edges.any (λe=>mask.testBit e.1&&mask.testBit e.2&&r.1.testBit e.1&&r.1.testBit e.2):=by
 have hv (j:Nat) (hj:j<12):bit r (vertex mask j)=(mask.testBit j&&r.1.testBit j):=by
  unfold vertex;cases hm:mask.testBit j<;>[simp[bit_zero];simpa using input_coords ⟨j,hj⟩ r]
 have h1:∀a b,a<12->b<12->bit r (vertex mask a&&&vertex mask b)=(mask.testBit a&&mask.testBit b&&r.1.testBit a&&r.1.testBit b):=by
  intro a b ha hb;rw[bit_and,hv a ha,hv b hb]
  cases mask.testBit a<;>cases mask.testBit b<;>cases r.1.testBit a<;>cases r.1.testBit b<;>rfl
 simp[graphGoal,g16Edges,List.any_cons,List.any_nil,Bool.or_false,bit_or,h1 0 2 (by omega) (by omega),h1 1 3 (by omega) (by omega),h1 0 4 (by omega) (by omega),h1 1 4 (by omega) (by omega),h1 2 4 (by omega) (by omega),h1 0 5 (by omega) (by omega),h1 2 5 (by omega) (by omega),h1 3 5 (by omega) (by omega),h1 0 6 (by omega) (by omega),h1 1 6 (by omega) (by omega),h1 2 6 (by omega) (by omega),h1 4 6 (by omega) (by omega),h1 5 6 (by omega) (by omega),h1 0 7 (by omega) (by omega),h1 2 7 (by omega) (by omega),h1 3 7 (by omega) (by omega),h1 4 7 (by omega) (by omega),h1 5 7 (by omega) (by omega),Bool.or_assoc]
private lemma g16Edges_lt {e:Nat×Nat} (he:e∈g16Edges):e.1<12/\e.2<12:=by
 simp[g16Edges,List.mem_cons,List.not_mem_nil,or_false]at he
 rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>decide
private lemma goal_proj_eq (mask:Nat) (r:Row) :
  (faceGoalNv mask).testBit (projRow mask r).1=bit r (graphGoal mask):=by
 rw[faceGoalNv_tb,bit_graphGoal_eq];apply Bool.eq_iff_iff.mpr
 simp only[List.any_eq_true,Bool.and_eq_true]
 constructor
 ·rintro⟨⟨iu,iv⟩,hm,h1,h2⟩
  obtain⟨⟨u,v⟩,hge,hf⟩:=List.mem_filterMap.mp hm
  cases hi1:idxInList (activeVars mask) u 0 with
  | none=>simp[hi1]at hf
  | some iu'=>
   cases hi2:idxInList (activeVars mask) v 0 with
   | none=>simp[hi1,hi2]at hf
   | some iv'=>
    simp only[hi1,hi2,Option.some.injEq,Prod.mk.injEq]at hf;rcases hf with ⟨rfl,rfl⟩
    obtain⟨_,hu0,hgu⟩:=idxInList_some hi1;obtain⟨_,hv0,hgv⟩:=idxInList_some hi2
    have hu:iu'<(activeVars mask).length:=by simpa using hu0
    have hv:iv'<(activeVars mask).length:=by simpa using hv0
    have hgu':(activeVars mask)[iu']=u:=by simpa using hgu
    have hgv':(activeVars mask)[iv']=v:=by simpa using hgv
    rw[hiC_bits_row (activeVars_le mask) hu,projRow_tb mask r hu,hgu']at h1
    rw[hiC_bits_row (activeVars_le mask) hv,projRow_tb mask r hv,hgv']at h2
    exact⟨(u,v),hge,⟨⟨((activeVars_mem mask u).mp (hgu'▸List.getElem_mem hu)).2,
     ((activeVars_mem mask v).mp (hgv'▸List.getElem_mem hv)).2⟩,h1⟩,h2⟩
 ·rintro⟨⟨u,v⟩,hge,⟨⟨hmu,hmv⟩,hru⟩,hrv⟩
  have hlt:=g16Edges_lt hge
  obtain⟨iu,hiu,hgu⟩:=List.getElem_of_mem ((activeVars_mem mask u).mpr ⟨hlt.1,hmu⟩)
  obtain⟨iv,hiv,hgv⟩:=List.getElem_of_mem ((activeVars_mem mask v).mpr ⟨hlt.2,hmv⟩)
  refine⟨(iu,iv),List.mem_filterMap.mpr ⟨(u,v),hge,by dsimp;rw[<-hgu,<-hgv,idxInList_get (activeVars_nd mask) hiu,idxInList_get (activeVars_nd mask) hiv]⟩,?_,?_⟩
  ·rwa[hiC_bits_row (activeVars_le mask) hiu,projRow_tb mask r hiu,hgu]
  ·rwa[hiC_bits_row (activeVars_le mask) hiv,projRow_tb mask r hiv,hgv]
private def compressWord (mask:Nat) (w:Sig):Nat:=bitsOf (λr=>bit (liftRow mask r) w) (2^(activeVars mask).length)
private lemma compressWord_tb (mask:Nat) (w:Sig) (r:Nat) :
 (compressWord mask w).testBit r=(decide (r<2^(activeVars mask).length)&&bit (liftRow mask r) w):=bitsOf_tb _ _ r
private lemma compressWord_lt (mask:Nat) (w:Sig):ValidWord (activeVars mask).length (compressWord mask w):=bitsOf_lt _ _
private lemma compressWord_goal (mask:Nat):compressWord mask (graphGoal mask)=faceGoalNv mask:=
 Nat.eq_of_testBit_eq λr=>by
  rw[compressWord_tb];by_cases hr:r<2^(activeVars mask).length
  ·rw[decide_eq_true hr,Bool.true_and,<-goal_proj_eq,proj_lift mask ⟨r,hr⟩]
  ·rw[decide_eq_false hr,Bool.false_and,testBit_eq_false_of_lt_pow (faceGoalNv_lt mask) (Nat.le_of_not_lt hr)]
private lemma compressWord_var (mask:Nat) {k:Nat} (hk:k<(activeVars mask).length) :
  compressWord mask (inputs.getD (activeVars mask)[k] zero)=hiC (activeVars mask).length k:=
 Nat.eq_of_testBit_eq λr=>by
  rw[compressWord_tb,hiC_bits (activeVars_le mask) hk]
  by_cases hr:r<2^(activeVars mask).length
  ·simp only[hr,decide_true,Bool.true_and,input_coords ⟨_,((activeVars_mem mask _).mp (List.getElem_mem hk)).1⟩,liftRow_tb mask r k hk]
  ·simp[hr]
theorem embed_nv_impossible12 {mask cap:Nat}
  (himp:ImpossibleNv (activeVars mask).length (faceGoalNv mask) cap (varsNv (activeVars mask).length).toFinset) :
  Impossible (graphGoal mask) cap (vars mask).toFinset:=by
 let nv:=(activeVars mask).length;let cw:=compressWord mask
 let dep (x:Sig):=∀r:Row,bit r x=bit (liftRow mask (projRow mask r).1) x
 have hc {x} (hx:dep x) (r:Row):(cw x).testBit (projRow mask r).1=bit r x:=by
  rw[hx r];simp[cw,compressWord_tb,(projRow mask r).2]
 have hcw_eq {x y} (hx:dep x) (hy:dep y) (hxy:cw x=cw y):x=y:=bit_ext λr=>by rw[<-hc hx r,<-hc hy r,hxy]
 have hcw_prop {x} (hx:dep x) (hpx:proper x):properNv nv (cw x):=
  ⟨compressWord_lt mask x,
   λh0=>hpx.1 (bit_ext λr=>by rw[<-hc hx r,h0,bit_zero,Nat.zero_testBit]),
   λh1=>hpx.2 (bit_ext λr=>by rw[<-hc hx r,h1,bit_one,testBit_maskC,decide_eq_true (projRow mask r).2])⟩
 have hdep:∀{k S},(∀a∈S,dep a)->Live (graphGoal mask) k S->LiveNv nv (faceGoalNv mask) k (S.image cw):=by
  intro k S hS hl;induction hl using live_ind with
  | stop hp=>
    rw[Finset.image_singleton,show cw (graphGoal mask)=faceGoalNv mask from compressWord_goal mask]
    exact LiveNv.stop (compressWord_goal mask▸hcw_prop (λr=>by rw[<-goal_proj_eq,<-goal_proj_eq,proj_lift]) hp)
  | @step k U a b d hd ha hb hab hf tl ih=>
    have hcw_z:cw (applyOp d a b)=zN d (cw a) (cw b):=Nat.eq_of_testBit_eq λr=>by
     rw[zN_spec,compressWord_tb,compressWord_tb,compressWord_tb]
     by_cases hr:r<2^nv<;>simp[hr,nv,bit_applyOp]<;>rcases lt4_cases hd with rfl|rfl|rfl|rfl<;>rfl
    have hdep_z:dep (applyOp d a b):=λr=>by rw[bit_applyOp,bit_applyOp];simp[comb,observe,hS a (by simp) r,hS b (by simp) r]
    have htail:=ih λx hx=>(Finset.mem_insert.mp hx).elim (·▸hdep_z) λhu=>hS x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))
    rw[Finset.image_insert,Finset.image_insert];rw[Finset.image_insert,hcw_z]at htail
    refine LiveNv.binary hd (hcw_prop (hS a (by simp)) ha) (hcw_prop (hS b (by simp)) hb) (λe=>hab (hcw_eq (hS a (by simp)) (hS b (by simp)) e)) (λhm=> ?_) htail
    rw[<-hcw_z,<-Finset.image_insert,<-Finset.image_insert,Finset.mem_image]at hm
    obtain⟨y,hy,hye⟩:=hm;exact hf (hcw_eq hdep_z (hS y hy) hye.symm▸hy)
 have hmemV {a} (ha:a∈vars mask):∃i < 12,mask.testBit i=true/\a=inputs.getD i zero:=by
  obtain⟨⟨_,_⟩,hs,rfl⟩:=List.mem_map.mp ha;obtain⟨i,hi12,hfi⟩:=List.mem_filterMap.mp hs
  by_cases hmi:mask.testBit i=true;· simp[hmi]at hfi;exact⟨i,List.mem_range.mp hi12,hmi,hfi.2.symm⟩
  . simp[hmi]at hfi
 have himg:(vars mask).toFinset.image cw=(varsNv nv).toFinset:=by
  ext w;simp only[Finset.mem_image,List.mem_toFinset,varsNv,List.mem_map,List.mem_range]
  refine⟨λ⟨a,ha,e⟩=>let⟨i,hi12,hmi,ea⟩:=hmemV ha;let⟨k,hk,hgk⟩:=List.getElem_of_mem ((activeVars_mem mask i).mpr ⟨hi12,hmi⟩);⟨k,hk,by rw[<-e,ea,<-hgk];exact(compressWord_var mask hk).symm⟩,
    λ⟨k,hk,e⟩=>let hm:=(activeVars_mem mask _).mp (List.getElem_mem hk);⟨inputs.getD (activeVars mask)[k] zero,List.mem_map.mpr ⟨((activeVars mask)[k],inputs.getD (activeVars mask)[k] zero),List.mem_filterMap.mpr ⟨_,List.mem_range.mpr hm.1,by simp[hm.2]⟩,rfl⟩,e▸compressWord_var mask hk⟩⟩
 exact λk hk hl=>himp k hk (himg▸hdep (λa ha r=>let⟨i,hi,hm,e⟩:=hmemV (List.mem_toFinset.mp ha);e▸(active_var_dep mask hi hm r).symm) hl)
theorem embed_nv_to_12 {mask hints cap:Nat} (hroot:faceRootOK mask hints=true)
  (himp:ImpossibleNv (activeVars mask).length (faceGoalNv mask) cap (varsNv (activeVars mask).length).toFinset) :
  Face mask (cap+1):=
 lowerOfFaceRoot hroot (embed_nv_impossible12 himp)
def expandMask(mask m:Nat):Nat:=scatterBits (activeVars mask) m
private lemma expandMask_tb (mask m j:Nat) :
  (expandMask mask m).testBit j=true↔∃u,∃hu:u<(activeVars mask).length,(activeVars mask)[u]=j/\m.testBit u=true:=
 scatterBits_tb (activeVars mask) m j
def unpackColNv(w:Nat):Nat×Nat×Nat:=
 (Nat.land w 0xfff,Nat.land (Nat.shiftRight w 12) 0xfff,Nat.shiftRight w 48)
def unpackColsNv(ws:Array Nat):Array (Nat×Nat×Nat):=⟨ws.toList.map unpackColNv⟩
def mkLoArr(nv:Nat):Array Nat:=⟨(List.range nv).map (loC nv)⟩
def mkHiArr(nv:Nat):Array Nat:=⟨(List.range nv).map (hiC nv)⟩
def mkEfArr(mask:Nat):Array Nat:=
 let nv:=(activeVars mask).length
 match faceGoalNv mask with
 | 0=>⟨(List.range nv).map λ_=>0⟩
 | g'+1=>let g:=g'+1;⟨(List.range nv).map λu=>Nat.xor g (flipURaw nv u g)⟩
noncomputable def colCheckNvWith(mask:Nat)(T:Sig)(w:Nat)(prior:Nat->Nat):Bool:=
 let nv:=(activeVars mask).length
 let zM:=Nat.land w 0xfff;let oM:=Nat.land (Nat.shiftRight w 12) 0xfff
 let q:=Nat.land (Nat.shiftRight w 24) 0xfff;let s:=Nat.land (Nat.shiftRight w 36) 0xfff
 let lb:=Nat.shiftRight w 48
 and (Nat.beq (Nat.shiftRight zM nv) 0)
  (and (Nat.beq (Nat.shiftRight oM nv) 0)
   (colCheckWith mask T (expandMask mask zM) (expandMask mask oM) q s lb prior))
private lemma movedRow_fixRows_tb (z o:Nat) (r:Row) (i:Fin 12) :
  (movedRow (fixRows z o) r).1.testBit i.1 =
   if z.testBit i.1 then false else if o.testBit i.1 then true else r.1.testBit i.1:=by
 have hsh (j:Fin 12):(Fin.ofNat 4096 (1<<<j.1)).1=2^j.1:=by
  have:2^j.1<4096:=lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) j.2) (by decide)
  simp[Fin.ofNat,Nat.shiftLeft_eq,Nat.mod_eq_of_lt this]
 have hfix (b:Bool) (j:Fin 12) (x:Row) :
   (rowMove (if b then ~~~inputs.getD j.1 zero else zero,if b then zero else inputs.getD j.1 zero,Fin.ofNat 4096 (1<<<j.1)) x).1.testBit i.1 =
   if i=j then b else x.1.testBit i.1:=by
  have hflip {v} (e:v=x.1^^^2^j.1):v.testBit i.1=if i=j then !x.1.testBit j.1 else x.1.testBit i.1:=by
   rw[e,Nat.testBit_xor,Nat.testBit_two_pow];by_cases h:i=j;subst h;simp;simp[h,show j.1≠i.1 from λh'=>h (Fin.ext h'.symm)]
  have hneg:bit x (~~~inputs.getD j.1 zero) = !(x.1.testBit j.1):=(bit_neg x _).trans (congrArg (!·) (input_coords j x))
  cases b<;>cases hbj:x.1.testBit j.1<;>simp only[ite_false,ite_true,rowMove,bit_zero,input_coords j x,hneg,hbj,Bool.not_true,Bool.not_false,Bool.false_eq_true]
  ·split_ifs with e;subst e;exact hbj;rfl
  ·have hge:=Nat.ge_two_pow_of_testBit hbj;have hp:=Nat.two_pow_pos j.1
   have hbw:(backwards (Fin.ofNat 4096 (1<<<j.1))).1=4096-2^j.1:=by unfold backwards;rw[hsh j];simp[Fin.ofNat,Nat.mod_eq_of_lt (show 4096-2^j.1<4096 by omega)]
   have hval:(shifted (backwards (Fin.ofNat 4096 (1<<<j.1))) x).1=x.1-2^j.1:=by unfold shifted;split_ifs<;>dsimp only<;>omega
   have hsub_j:(x.1-2^j.1).testBit j.1=false:=by
    have:x.1 / 2^j.1=(x.1-2^j.1) / 2^j.1+1:=by conv_lhs=>rw[<-Nat.sub_add_cancel hge];exact Nat.add_div_right _ hp
    have:x.1 / 2^j.1 % 2=1:=by simpa[Nat.testBit_eq_decide_div_mod_eq]using hbj
    simpa[Nat.testBit_eq_decide_div_mod_eq]using (show(x.1-2^j.1) / 2^j.1 % 2=0 by omega)
   have hxr:x.1-2^j.1=x.1^^^2^j.1:=by
    have h1:(x.1-2^j.1)^^^2^j.1=x.1:=by rw[<-add_pow2_xor hsub_j,Nat.sub_add_cancel hge]
    conv_rhs=>rw[<-h1];rw[Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
   simpa[hbj]using hflip (hval.trans hxr)
  ·have hxr:=add_pow2_xor hbj;have:=hsh j
   have:x.1+2^j.1<4096:=by rw[hxr];exact Nat.xor_lt_two_pow x.2 (Nat.pow_lt_pow_right (by decide) j.2)
   simpa[hbj]using hflip ((show(shifted (Fin.ofNat 4096 (1<<<j.1)) x).1=x.1+2^j.1 by unfold shifted;split_ifs<;>dsimp<;>omega).trans hxr)
  ·split_ifs with e;subst e;exact hbj;rfl
 unfold movedRow fixRows
 have go:∀l:List Nat,(∀j∈l,j<12)->l.Nodup->∀x:Row,
   ((l.filterMap λj=>let y:=inputs.getD j zero;let st:=Fin.ofNat 4096 (1<<<j)
    if z.testBit j then some (zero,y,st)else if o.testBit j then some (~~~y,zero,st)else none).foldl (λj m=>rowMove m j) x).1.testBit i.1 =
   if i.1∈l then(if z.testBit i.1 then false else if o.testBit i.1 then true else x.1.testBit i.1)else x.1.testBit i.1:=λl=>by
  induction l with| nil=>intros;simp| cons a l ih=>
   intro hl hnd x;obtain⟨hn,hnd'⟩:=List.nodup_cons.mp hnd;have ha12:=hl a (by simp);have hl' j (hj:j∈l):=hl j (by simp[hj])
   simp only[List.filterMap_cons]
   have hst (b:Bool) (hb:b=if z.testBit a then false else if o.testBit a then true else x.1.testBit a) :
     (if i.1∈l then if z.testBit i.1 then false else if o.testBit i.1 then true else if i=⟨a,ha12⟩ then b else x.1.testBit i.1
      else if i=⟨a,ha12⟩ then b else x.1.testBit i.1) =
     if i.1∈a::l then if z.testBit i.1 then false else if o.testBit i.1 then true else x.1.testBit i.1 else x.1.testBit i.1:=by
    by_cases e:i.1=a;· have hf:i=⟨a,ha12⟩:=Fin.ext e;simp[hf,hn,hb]
    ·simp[e,show i≠⟨a,ha12⟩ from λh=>e (congrArg Fin.val h)]
   cases hz:z.testBit a
   ·cases ho:o.testBit a
    ·simp only[Bool.false_eq_true,ite_false,ih hl' hnd'];by_cases e:i.1=a<;>simp[e,hn,hz,ho]
    ·simp only[Bool.false_eq_true,ite_false,ite_true,List.foldl_cons,ih hl' hnd',show(rowMove (~~~inputs.getD a zero,zero,Fin.ofNat 4096 (1<<<a)) x).1.testBit i.1=_ from hfix true ⟨a,ha12⟩ x]
     exact hst true (by simp[hz,ho])
   ·simp only[ite_true,List.foldl_cons,ih hl' hnd',show(rowMove (zero,inputs.getD a zero,Fin.ofNat 4096 (1<<<a)) x).1.testBit i.1=_ from hfix false ⟨a,ha12⟩ x]
    exact hst false (by simp[hz])
 simpa[List.mem_range,i.2]using go (List.range 12) (λ_=>List.mem_range.mp) List.nodup_range r
theorem colValidNv_of_colCheckWith {mask w:Nat} {prior:Nat->Nat}
  (valid:∀q',Lower (vars q') (graphGoal q') (prior q')) (ok:colCheckNvWith mask (graphGoal mask) w prior=true) :
  ColLowerBound (activeVars mask).length (faceGoalNv mask) (Nat.land w 0xfff) (Nat.land (Nat.shiftRight w 12) 0xfff) (Nat.shiftRight w 48):=by
 let nv:=(activeVars mask).length;let zM:=Nat.land w 0xfff;let oM:=Nat.land (Nat.shiftRight w 12) 0xfff
 simp[colCheckNvWith,Bool.and_eq_true,Nat.beq_eq]at ok
 let z12:=expandMask mask zM;let o12:=expandMask mask oM;let f12:=movedRow (fixRows z12 o12);let free:=colFree mask z12 o12
 obtain⟨_,hcov12,hnc12,hlb12⟩:=colCheckWith_explicit valid ok.2.2
 let f:RowNv nv->RowNv nv:=λr=>projRow mask (f12 (liftRow mask r.1))
 let roots:List (Wire (RowNv nv)):=(vars free).map (λa r=>bit (liftRow mask r.1) a)
 have hgoal_eq (r:Row):(faceGoalNv mask).testBit (f (projRow mask r)).1=bit (f12 r) (graphGoal mask):=by
  rw[show f (projRow mask r)=projRow mask (f12 r) from Fin.ext <| Nat.eq_of_testBit_eq λk=>by
    by_cases hk:k<nv
    ·have h12:=((activeVars_mem mask _).mp (List.getElem_mem hk)).1
     rw[projRow_tb mask _ hk,projRow_tb mask _ hk,movedRow_fixRows_tb z12 o12 _ ⟨_,h12⟩,movedRow_fixRows_tb z12 o12 _ ⟨_,h12⟩,liftRow_tb mask _ k hk,projRow_tb mask r hk]
    ·change (packBits (activeVars mask) _).testBit k=(packBits (activeVars mask) _).testBit k;simp[packBits_tb,hk,nv]]
  exact goal_proj_eq mask (f12 r)
 have hlift_avail {R S:Type} (g:S->R) {pool:List (Wire R)} {v:Wire R} (hu:Available pool v):Available (pool.map (restrictRows g)) (restrictRows g v):=
  hu.elim (Or.inl ∘ List.mem_map_of_mem) λh=>h.elim (λ⟨c,e⟩=>Or.inr (Or.inl ⟨c,e▸rfl⟩)) (Or.inr ∘ Or.inr ∘ List.mem_map_of_mem)
 have hlift_reach {R S:Type} (g:S->R) {rts:List (Wire R)}:∀{q bk},Reach rts q bk->Reach (rts.map (restrictRows g)) q (bk.map (restrictRows g)):=λ{q}=>by
  induction q with| zero=>exact λh=>h▸rfl| succ q ih=>rintro bk ⟨_,_,_,op,hrp,ha,hb,rfl⟩;exact⟨_,_,_,op,ih hrp,hlift_avail g ha,hlift_avail g hb,rfl⟩
 have hfree_mem:∀{a},a∈freeVarsNv nv (Nat.lor zM oM)->∃u < nv,a=hiC nv u:=by
  have go:∀n acc,n<=nv->(∀x∈acc,∃u < nv,x=hiC nv u)->∀x∈freeVarsNv.go nv (Nat.lor zM oM) n acc,∃u < nv,x=hiC nv u:=λn=>by
    induction n with| zero=>exact λ_ _ h=>h| succ u ih=>
     intro acc hu h;simp[freeVarsNv.go];split_ifs<;>[exact ih acc (by omega) h;exact ih _ (by omega) λx hx=>(List.mem_cons.mp hx).elim (λe=>⟨u,by omega,e⟩) (h x)]
  exact go nv [] (Nat.le_refl _) (λ_ h=>by simp at h)
 have hex m u (hu:u<nv):(expandMask mask m).testBit (activeVars mask)[u]=m.testBit u:=Bool.eq_iff_iff.mpr
  ⟨λht=>let⟨u',_,he,hmu⟩:=(expandMask_tb mask m _).mp ht;(List.Nodup.getElem_inj_iff (activeVars_nd mask)).mp he▸hmu,
   λhm=>(expandMask_tb mask m _).mpr ⟨u,hu,rfl,hm⟩⟩
 refine⟨f,roots,λr=> ?_,λa ha=> ?_,λ⟨b,hb⟩=>hnc12 ⟨b,funext λr=>(hgoal_eq r).symm.trans (congrFun hb (projRow mask r))⟩,λq bank hr ha=> ?_⟩
 ·rw[testBit_subcubeNv (activeVars_le mask)];intro u hu
  rw[projRow_tb mask _ hu,movedRow_fixRows_tb z12 o12 _ ⟨_,((activeVars_mem mask _).mp (List.getElem_mem hu)).1⟩];dsimp[z12,o12];rw[hex zM u hu,hex oM u hu]
  exact⟨λhz=>by rw[show zM.testBit u=true from hz];rfl,λhzf ho=>by rw[show zM.testBit u=false from hzf,show oM.testBit u=true from ho];rfl⟩
 ·obtain⟨u,hu,rfl⟩:=hfree_mem ha;have hm:=(activeVars_mem mask _).mp (List.getElem_mem hu)
  have hav:=hlift_avail (λq:RowNv nv=>liftRow mask q.1) (hcov12 _ (List.mem_map.mpr ⟨((activeVars mask)[u],inputs.getD (activeVars mask)[u] zero),List.mem_filterMap.mpr ⟨_,List.mem_range.mpr hm.1,by simp[hm.2]⟩,rfl⟩))
  rw[List.map_map]at hav
  exact(funext λq=>by change bit (f12 (liftRow mask q.1)) (inputs.getD (activeVars mask)[u] zero)=(hiC nv u).testBit (f q).1;rw[input_coords ⟨_,hm.1⟩,hiC_bits_row (activeVars_le mask) hu,projRow_tb mask _ hu]:_=restrictRows f (observeNv nv (hiC nv u)))▸hav
 ·have hroots_eq:roots.map (restrictRows (projRow mask))=(vars free).map observe:=by
    rw[List.map_map];exact List.map_congr_left λa ha=>funext λr=>by
     obtain⟨⟨_,_⟩,hs,rfl⟩:=List.mem_map.mp ha;obtain⟨i,hi12,hfi⟩:=List.mem_filterMap.mp hs
     by_cases hfi':free.testBit i=true;swap;simp[hfi']at hfi
     simp[hfi']at hfi;rcases hfi with ⟨rfl,rfl⟩
     exact active_var_dep mask (List.mem_range.mp hi12) (by simp[free,colFree,Nat.testBit_xor,Nat.testBit_and]at hfi';cases hm:mask.testBit i<;>simp_all) r
  exact hlb12 q _ (hroots_eq▸hlift_reach (projRow mask) hr) ((show restrictRows (projRow mask) (restrictRows f (observeNv nv (faceGoalNv mask)))=restrictRows f12 (observe (graphGoal mask)) from funext hgoal_eq)▸hlift_avail (projRow mask) ha)
def mkSamplesX(ham1W:Nat)(xs:List (Nat×Nat×Nat×Nat)):Array (Nat×Nat):=
 (xs.map λ(pos,off,cnt,extraDiff)=>
  let m1:=Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 cnt) 1) off
  let m2:=Nat.shiftLeft extraDiff ham1W
  (pos,Nat.xor pos (Nat.xor m1 m2))).toArray
def evalEdgesMask(edges:List (Nat×Nat))(f:Nat->Nat):Nat:=
 edges.foldl (λacc e=>Nat.lor acc (Nat.land (f e.1) (f e.2))) 0
def samplesOK(mask W:Nat)(samps:Array (Nat×Nat)):Bool:=
 let nv:=(activeVars mask).length;let edges:=faceEdgesNv mask
 let allW:=Nat.sub (Nat.shiftLeft 1 W) 1
 and (Nat.beq samps.size nv)
  (and (allRange nv λi=>
     let p:=samps.getD i (0,0)
     and (Nat.beq (Nat.shiftRight p.1 W) 0) (Nat.beq (Nat.shiftRight p.2 W) 0))
   (and (Nat.beq (evalEdgesMask edges λi=>(samps.getD i (0,0)).1) allW)
    (Nat.beq (evalEdgesMask edges λi=>(samps.getD i (0,0)).2) 0)))
def sampleRowFrom(nv:Nat)(f:Nat->Nat)(t:Nat):Nat:=bitsOf (λi=>(f i).testBit t) nv
def sampleRowP(nv:Nat)(samps:Array (Nat×Nat))(t:Nat):Nat:=sampleRowFrom nv (λi=>(samps.getD i (0,0)).1) t
def sampleRowN(nv:Nat)(samps:Array (Nat×Nat))(t:Nat):Nat:=sampleRowFrom nv (λi=>(samps.getD i (0,0)).2) t
private lemma sampleRowFrom_tb (nv:Nat) (f:Nat->Nat) (t i:Nat) :
 (sampleRowFrom nv f t).testBit i=(decide (i<nv)&&(f i).testBit t):=bitsOf_tb _ _ i
private lemma sampleRowFrom_lt (nv:Nat) (f:Nat->Nat) (t:Nat):sampleRowFrom nv f t<2^nv:=bitsOf_lt _ _
private lemma evalEdgesMask_tb (es:List (Nat×Nat)) (f:Nat->Nat) (t:Nat) :
  (evalEdgesMask es f).testBit t=es.any (λe=>(f e.1).testBit t&&(f e.2).testBit t):=by
 unfold evalEdgesMask
 have go (l:List (Nat×Nat)) (acc:Nat) :
   (l.foldl (λa e=>Nat.lor a (Nat.land (f e.1) (f e.2))) acc).testBit t =
   (acc.testBit t||l.any λe=>(f e.1).testBit t&&(f e.2).testBit t):=by
  induction l generalizing acc with
  | nil=>simp
  | cons e l ih=>rw[List.foldl_cons,ih,Nat.lor_eq,Nat.land_eq,Nat.testBit_or,Nat.testBit_and,List.any_cons,Bool.or_assoc]
 simpa using go es 0
theorem samplesOK_sound{mask W:Nat}{samps:Array (Nat×Nat)}(hok:samplesOK mask W samps=true):
  samps.size=(activeVars mask).length /\
  (∀i < (activeVars mask).length,(samps.getD i (0,0)).1<2^W/\(samps.getD i (0,0)).2<2^W) /\
  ∀t < W,(faceGoalNv mask).testBit (sampleRowP (activeVars mask).length samps t)=true /\
      (faceGoalNv mask).testBit (sampleRowN (activeVars mask).length samps t)=false:=by
 simp only[samplesOK,Bool.and_eq_true,Nat.beq_eq]at hok
 obtain⟨hsz,hbnd,hp,hn⟩:=hok
 have hlt_shr:∀x,Nat.shiftRight x W=0->x<2^W:=λx h=>by
  rw[shr_eq]at h;by_contra hge;have:=Nat.div_pos (Nat.le_of_not_lt hge) (Nat.two_pow_pos W);omega
 refine⟨hsz,λi hi=> ?_,λt ht=> ?_⟩
 ·have hbi:=allRange_sound hbnd i hi;simp only[Bool.and_eq_true,Nat.beq_eq]at hbi
  exact⟨hlt_shr _ hbi.1,hlt_shr _ hbi.2⟩
 ·have hrow:∀f:Nat->Nat,(faceGoalNv mask).testBit (sampleRowFrom (activeVars mask).length f t)=(evalEdgesMask (faceEdgesNv mask) f).testBit t:=λf=>by
   rw[faceGoalNv_tb,evalEdgesMask_tb];apply Bool.eq_iff_iff.mpr;simp only[List.any_eq_true,Bool.and_eq_true]
   exact⟨λ⟨e,hm,h1,h2⟩=>⟨e,hm,by
     have hlt:=faceEdgesNv_lt hm
     rw[hiC_bits (activeVars_le mask) hlt.1,sampleRowFrom_tb]at h1
     rw[hiC_bits (activeVars_le mask) hlt.2,sampleRowFrom_tb]at h2
     simpa[hlt.1,hlt.2,sampleRowFrom_lt]using And.intro h1 h2⟩,
    λ⟨e,hm,h1,h2⟩=>⟨e,hm,by
     have hlt:=faceEdgesNv_lt hm
     rw[hiC_bits (activeVars_le mask) hlt.1,sampleRowFrom_tb,hiC_bits (activeVars_le mask) hlt.2,sampleRowFrom_tb]
     simp[hlt.1,hlt.2,sampleRowFrom_lt,h1,h2]⟩⟩
  unfold sampleRowP sampleRowN
  rw[hrow,hrow,hp,hn,Nat.sub_eq,shl_one,Nat.testBit_two_pow_sub_one,decide_eq_true ht,Nat.zero_testBit];exact⟨rfl,rfl⟩
def faithfulSamp(nv W:Nat)(samps:Array (Nat×Nat))(w:Nat)(p:Nat×Nat):Prop:=
 p.1<2^W/\p.2<2^W /\
 ∀t < W,p.1.testBit t=w.testBit (sampleRowP nv samps t)/\p.2.testBit t=w.testBit (sampleRowN nv samps t)
def colsOr:List (Nat×Nat)->Nat
 | []=>0
 | p::ps=>Nat.lor (Nat.xor p.1 p.2) (colsOr ps)
private lemma colsOr_tb (ps:List (Nat×Nat)) (t:Nat) :
  (colsOr ps).testBit t=true↔∃p∈ps,p.1.testBit t≠p.2.testBit t:=by
 induction ps with
 | nil=>simp[colsOr]
 | cons p ps ih=>simp[colsOr,Nat.lor_eq,Nat.xor_eq,Nat.testBit_or,Nat.testBit_xor,ih]
theorem sample_cover_required {mask W k:Nat} {samps:Array (Nat×Nat)} {ws:List Nat} {sws:List (Nat×Nat)}
  (hok:samplesOK mask W samps=true) (hlen:ws.length=sws.length)
  (hf:∀i < ws.length,faithfulSamp (activeVars mask).length W samps (listGetN ws i) (sws.getD i (0,0)))
  (hlive:LiveNv (activeVars mask).length (faceGoalNv mask) k ws.toFinset) :
  colsOr sws=Nat.sub (Nat.shiftLeft 1 W) 1:=by
 obtain⟨_,_,hrows⟩:=samplesOK_sound hok
 apply Nat.eq_of_testBit_eq;intro t;rw[Nat.sub_eq,shl_one,Nat.testBit_two_pow_sub_one]
 by_cases ht:t<W
 ·simp[ht,decide_true];apply(colsOr_tb sws t).mpr
  obtain⟨hp,hn⟩:=hrows t ht
  obtain⟨w,hw,hdiff⟩:=liveNv_row_difference hlive (r:=⟨sampleRowP _ samps t,sampleRowFrom_lt ..⟩)
   (s:=⟨sampleRowN _ samps t,sampleRowFrom_lt ..⟩) (by simp[hp,hn])
  obtain⟨i,hi,rfl⟩:=List.getElem_of_mem (List.mem_toFinset.mp hw)
  have hfi:=hf i hi;rw[listGetN_eq_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
   List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hlen▸hi),Option.getD_some,Option.getD_some]at hfi
  exact⟨sws[i]'(hlen▸hi),List.getElem_mem _,by rw[(hfi.2.2 t ht).1,(hfi.2.2 t ht).2];exact hdiff⟩
 ·simp[ht,decide_false];apply Bool.eq_false_iff.mpr;intro hc
  obtain⟨p,hp,hne⟩:=(colsOr_tb sws t).mp hc;obtain⟨i,hi,rfl⟩:=List.getElem_of_mem hp
  have hfi:=hf i (hlen.symm▸hi);rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]at hfi
  exact hne ((testBit_eq_false_of_lt_pow hfi.1 (Nat.le_of_not_lt ht)).trans (testBit_eq_false_of_lt_pow hfi.2.1 (Nat.le_of_not_lt ht)).symm)
def swapIdx(v t:Nat):Nat:=
 cond (Nat.beq t (Nat.land v 15)) (Nat.shiftRight v 4)
  (cond (Nat.beq t (Nat.shiftRight v 4)) (Nat.land v 15) t)
def validSwapNv(nv v:Nat):Bool:=
 and (Nat.ble (Nat.add (Nat.land v 15) 1) (Nat.shiftRight v 4)) (Nat.ble (Nat.add (Nat.shiftRight v 4) 1) nv)
def idxOf(perm:List Nat)(t:Nat):Nat:=perm.foldl (λt v=>swapIdx v t) t
private lemma swapIdx_lt {nv v t:Nat} (hv:validSwapNv nv v=true) (ht:t<nv):swapIdx v t<nv:=by
 simp only[validSwapNv,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq]at hv;unfold swapIdx
 cases Nat.beq t (Nat.land v 15)
 ·simp only[Bool.cond_false]
  cases Nat.beq t (Nat.shiftRight v 4)<;>simp only[Bool.cond_false,Bool.cond_true]<;>omega
 ·simp only[Bool.cond_true];omega
private lemma swapIdx_invol {nv v t:Nat} (hv:validSwapNv nv v=true):swapIdx v (swapIdx v t)=t:=by
 simp only[validSwapNv,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq]at hv;unfold swapIdx
 by_cases h1:t=Nat.land v 15
 ·subst h1;rw[Nat.beq_refl,Bool.cond_true,beq_f (show Nat.shiftRight v 4≠Nat.land v 15 by omega),Bool.cond_false,Nat.beq_refl,Bool.cond_true]
 ·by_cases h2:t=Nat.shiftRight v 4
  ·subst h2;rw[beq_f h1,Bool.cond_false,Nat.beq_refl,Bool.cond_true,Nat.beq_refl,Bool.cond_true]
  ·rw[beq_f h1,Bool.cond_false,beq_f h2,Bool.cond_false,beq_f h1,Bool.cond_false,beq_f h2,Bool.cond_false]
private lemma idxOf_lt {nv:Nat} {perm:List Nat} (hp:perm.all (validSwapNv nv)=true) {t:Nat} (ht:t<nv) :
  idxOf perm t<nv:=by
 unfold idxOf;induction perm generalizing t with
 | nil=>exact ht
 | cons v rest ih=>simp only[List.all_cons,Bool.and_eq_true]at hp;exact ih hp.2 (swapIdx_lt hp.1 ht)
private lemma idxOf_rev_inv {nv:Nat} {perm:List Nat} (hp:perm.all (validSwapNv nv)=true) (t:Nat) :
  idxOf perm.reverse (idxOf perm t)=t:=by
 unfold idxOf;induction perm generalizing t with
 | nil=>rfl
 | cons v rest ih=>
  simp only[List.all_cons,Bool.and_eq_true]at hp
  simpa[List.reverse_cons,List.foldl_append,ih hp.2]using swapIdx_invol hp.1
private def hasUndirEdge (es:List (Nat×Nat)) (u v:Nat):Bool:=
 es.any λe=>(Nat.beq e.1 u&&Nat.beq e.2 v)||(Nat.beq e.1 v&&Nat.beq e.2 u)
def autoSwapNvOK(mask:Nat)(perm:List Nat):Bool:=
 let nv:=(activeVars mask).length;let es:=faceEdgesNv mask
 perm.all (validSwapNv nv)&&es.all λe=>hasUndirEdge es (idxOf perm e.1) (idxOf perm e.2)
private def permRow (nv:Nat) (perm:List Nat) (r:Nat):Nat:=
 sampleRowFrom nv (λk=>if r.testBit (idxOf perm k)then 1 else 0) 0
private lemma permRow_tb (nv:Nat) (perm:List Nat) (r i:Nat) :
  (permRow nv perm r).testBit i=(decide (i<nv)&&r.testBit (idxOf perm i)):=by
 unfold permRow;rw[sampleRowFrom_tb];cases r.testBit (idxOf perm i)<;>simp
private lemma permRow_lt (nv:Nat) (perm:List Nat) (r:Nat):permRow nv perm r<2^nv:=
 lt_two_pow_of_testBit λi hi=>by rw[permRow_tb,decide_eq_false (Nat.not_lt_of_ge hi),Bool.false_and]
private lemma permRow_inv {nv:Nat} {perm:List Nat} (hp:perm.all (validSwapNv nv)=true) {r:Nat} (hr:r<2^nv) :
  permRow nv perm.reverse (permRow nv perm r)=r:=by
 have hpR:perm.reverse.all (validSwapNv nv)=true:=by simpa[List.all_eq_true]using List.all_eq_true.mp hp
 apply Nat.eq_of_testBit_eq;intro i;rw[permRow_tb]
 by_cases hi:i<nv
 ·rw[decide_eq_true hi,Bool.true_and,permRow_tb,decide_eq_true (idxOf_lt hpR hi),Bool.true_and]
  have hinv:=idxOf_rev_inv hpR i;rw[List.reverse_reverse]at hinv;rw[hinv]
 ·rw[decide_eq_false hi,Bool.false_and,testBit_eq_false_of_lt_pow hr (Nat.le_of_not_lt hi)]
private lemma autoSwapNvOK_goal {mask:Nat} {perm:List Nat} (hok:autoSwapNvOK mask perm=true) {r:Nat} (hr:r<2^(activeVars mask).length) :
  (faceGoalNv mask).testBit (permRow (activeVars mask).length perm.reverse r)=(faceGoalNv mask).testBit r:=by
 let nv:=(activeVars mask).length;obtain⟨hp,hedges⟩:=Bool.and_eq_true _ _ |>.mp hok
 have hpR:perm.reverse.all (validSwapNv nv)=true:=by simpa[List.all_eq_true]using List.all_eq_true.mp hp
 have hbij a b (ha:a<nv) (hb:b<nv):hasUndirEdge (faceEdgesNv mask) (idxOf perm a) (idxOf perm b)=true↔hasUndirEdge (faceEdgesNv mask) a b=true:=by
  let S:Finset (Fin nv×Fin nv):=Finset.univ.filter λp=>hasUndirEdge (faceEdgesNv mask) p.1.1 p.2.1=true
  let f:Fin nv×Fin nv->Fin nv×Fin nv:=λp=>(⟨idxOf perm p.1.1,idxOf_lt hp p.1.2⟩,⟨idxOf perm p.2.1,idxOf_lt hp p.2.2⟩)
  have hf_inj:Function.Injective f:=λ_ _ he=>Prod.ext
   (Fin.ext <| by simpa[f,idxOf_rev_inv hp]using congrArg (λx=>idxOf perm.reverse x.1.1) he)
   (Fin.ext <| by simpa[f,idxOf_rev_inv hp]using congrArg (λx=>idxOf perm.reverse x.2.1) he)
  have hf_eq:S.image f=S:=Finset.eq_of_subset_of_card_le (λ_ hy=>by
   obtain⟨p,hpS,rfl⟩:=Finset.mem_image.mp hy;simp[S]at hpS ⊢
   obtain⟨e,he,hbe⟩:=List.any_eq_true.mp hpS;simp[Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq]at hbe
   have hsym u v:hasUndirEdge (faceEdgesNv mask) u v=hasUndirEdge (faceEdgesNv mask) v u:=by simp[hasUndirEdge,Bool.or_comm]
   rcases hbe with ⟨h1,h2⟩|⟨h1,h2⟩<;>[skip;rw[hsym]]<;>(dsimp[f];rw[<-h1,<-h2];exact List.all_eq_true.mp hedges e he))
   (by rw[Finset.card_image_of_injective S hf_inj])
  simpa[S,f]using (⟨λh=>let⟨_,hq,hfq⟩:=Finset.mem_image.mp (hf_eq.symm▸h);hf_inj hfq▸hq,
   λh=>hf_eq▸Finset.mem_image_of_mem f h⟩:f (⟨a,ha⟩,⟨b,hb⟩)∈S↔(⟨a,ha⟩,⟨b,hb⟩)∈S)
 have hgoal_iff x (hx:x<2^(activeVars mask).length):(faceGoalNv mask).testBit x=true↔∃a < nv,∃b < nv,hasUndirEdge (faceEdgesNv mask) a b=true/\x.testBit a=true/\x.testBit b=true:=by
  rw[faceGoalNv_tb];simp only[List.any_eq_true,Bool.and_eq_true]
  refine⟨λ⟨e,he,h1,h2⟩=>by
   have hlt:=faceEdgesNv_lt he;simp[hiC_bits (activeVars_le mask) hlt.1,hiC_bits (activeVars_le mask) hlt.2,hx]at h1 h2;exact⟨e.1,hlt.1,e.2,hlt.2,List.any_eq_true.mpr ⟨e,he,by simp⟩,h1,h2⟩,
   λ⟨_,_,_,_,hedge,h1,h2⟩=>by obtain⟨e,he,hbe⟩:=List.any_eq_true.mp hedge;simp only[Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq]at hbe;have hlt:=faceEdgesNv_lt he;refine⟨e,he,?_,?_⟩<;>rw[hiC_bits (activeVars_le mask) (by first| exact hlt.1| exact hlt.2),decide_eq_true hx,Bool.true_and]<;>rcases hbe with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>assumption⟩
 apply Bool.eq_iff_iff.mpr;rw[hgoal_iff _ (permRow_lt nv perm.reverse r),hgoal_iff _ hr]
 refine⟨λ⟨a,ha,b,hb,hedge,h1,h2⟩=> ?_,λ⟨a,ha,b,hb,hedge,h1,h2⟩=> ?_⟩
 ·simp[permRow_tb,ha,hb]at h1 h2
  refine⟨idxOf perm.reverse a,idxOf_lt hpR ha,idxOf perm.reverse b,idxOf_lt hpR hb,?_,h1,h2⟩
  rw[<-hbij _ _ (idxOf_lt hpR ha) (idxOf_lt hpR hb)]
  have ha':=idxOf_rev_inv hpR a;have hb':=idxOf_rev_inv hpR b;rw[List.reverse_reverse]at ha' hb';rwa[ha',hb']
 ·exact⟨idxOf perm a,idxOf_lt hp ha,idxOf perm b,idxOf_lt hp hb,(hbij a b ha hb).mpr hedge,
   by rw[permRow_tb,decide_eq_true (idxOf_lt hp ha),Bool.true_and,idxOf_rev_inv hp];exact h1,by rw[permRow_tb,decide_eq_true (idxOf_lt hp hb),Bool.true_and,idxOf_rev_inv hp];exact h2⟩
private def permWord (nv:Nat) (perm:List Nat) (w:Nat):Nat:=
 sampleRowFrom (2^nv) (λk=>if w.testBit (permRow nv perm k)then 1 else 0) 0
private lemma permWord_tb (nv:Nat) (perm:List Nat) (w r:Nat) :
  (permWord nv perm w).testBit r=(decide (r<2^nv)&&w.testBit (permRow nv perm r)):=by
 unfold permWord;rw[sampleRowFrom_tb];cases w.testBit (permRow nv perm r)<;>simp
private lemma permWord_lt (nv:Nat) (perm:List Nat) (w:Nat):ValidWord nv (permWord nv perm w):=
 lt_two_pow_of_testBit λr hr=>by rw[permWord_tb,decide_eq_false (Nat.not_lt_of_ge hr),Bool.false_and]
private lemma permWord_hiC {nv u:Nat} {perm:List Nat} (hnv:nv<=12) (hp:perm.all (validSwapNv nv)=true) (hu:u<nv) :
  permWord nv perm (hiC nv u)=hiC nv (idxOf perm u):=Nat.eq_of_testBit_eq λr=>by
 rw[permWord_tb,hiC_bits hnv (idxOf_lt hp hu)]
 by_cases hr:r<2^nv
 ·rw[decide_eq_true hr,Bool.true_and,hiC_bits hnv hu,decide_eq_true (permRow_lt nv perm r),Bool.true_and,permRow_tb,decide_eq_true hu,Bool.true_and]
 ·simp[hr]
private lemma permWord_zN (nv op x y:Nat) (perm:List Nat) :
  permWord nv perm (zN op x y)=zN op (permWord nv perm x) (permWord nv perm y):=Nat.eq_of_testBit_eq λr=>by
 rw[permWord_tb,zN_spec,zN_spec,permWord_tb,permWord_tb]
 by_cases hr:r<2^nv
 ·simp[hr]
 ·simp[hr,decide_false,Bool.false_and];rcases op with _|_|_|_<;>rfl
noncomputable def fastStateN {β:Type} (nv:Nat) (initW:List Nat) (hiB:B16 Nat)
  (gates:List (Nat×Nat×Nat)) (liveM:Nat) (perm:List Nat) (k:List Nat->β):β:=
 match perm with
 | []=>decodeBankFwd gates initW λbank=>k (selectLive liveM bank)
 | _::_=>
  forceList (λt=>b16Get hiB (idxOf perm t)) (List.range nv) λinitP=>
  decodeBankFwd gates initP λbank=>k (selectLive liveM bank)
noncomputable def subsetWordsN(xs ys:List Nat):Bool:=
 @List.rec Nat (λ_=>Bool) true (λx _ ih=>cond (anyEq x ys) ih false) xs
noncomputable def sameWordsN(xs ys:List Nat):Bool:=
 and (Nat.beq xs.length ys.length) (subsetWordsN xs ys)
private lemma sameWordsN_toFinset {xs ys:List Nat} (hnd:xs.Nodup) (hok:sameWordsN xs ys=true) :
  xs.toFinset=ys.toFinset:=by
 simp[sameWordsN,Bool.and_eq_true,Nat.beq_eq]at hok
 have hsub:∀l,subsetWordsN l ys=true->∀x∈l,x∈ys:=λl=>by
  induction l with
  | nil=>intro _ _ h;simp at h
  | cons a l ih=>
   intro hs x hx;change cond (anyEq a ys) (subsetWordsN l ys) false=true at hs
   cases ha:anyEq a ys
   ·rw[ha,Bool.cond_false]at hs;cases hs
   ·rw[ha,Bool.cond_true]at hs
    rcases List.mem_cons.mp hx with rfl|ht
    ·exact(anyEq_iff x ys).mp ha
    ·exact ih hs x ht
 have hsf:xs.toFinset⊆ys.toFinset:=λx hx=>List.mem_toFinset.mpr (hsub xs hok.2 x (List.mem_toFinset.mp hx))
 have hle:ys.toFinset.card<=xs.toFinset.card:=by
  rw[List.toFinset_card_of_nodup hnd,hok.1];exact List.toFinset_card_le ys
 exact Finset.eq_of_subset_of_card_le hsf hle
private lemma permWord_inv {nv:Nat} {perm:List Nat} (hp:perm.all (validSwapNv nv)=true) {w:Nat} (hw:ValidWord nv w) :
  permWord nv perm (permWord nv perm.reverse w)=w:=Nat.eq_of_testBit_eq λr=>by
 rw[permWord_tb];by_cases hr:r<2^nv
 ·rw[decide_eq_true hr,Bool.true_and,permWord_tb,decide_eq_true (permRow_lt nv perm r),Bool.true_and,permRow_inv hp hr]
 ·rw[decide_eq_false hr,Bool.false_and,testBit_eq_false_of_lt_pow hw (Nat.le_of_not_lt hr)]
theorem fastStateN_sound {mask kChild liveM:Nat} {hiB:B16 Nat} {gates:List (Nat×Nat×Nat)} {perm cws:List Nat}
  (hhi:∀u < (activeVars mask).length,b16Get hiB u=hiC (activeVars mask).length u)
  (haut:autoSwapNvOK mask perm=true) (hnd:cws.Nodup)
  (hsame:fastStateN (activeVars mask).length (varsNv (activeVars mask).length) hiB gates liveM perm (λrws=>sameWordsN cws rws)=true)
  (himp:ImpossibleNv (activeVars mask).length (faceGoalNv mask) kChild (selectLive liveM (decodeBank gates (varsNv (activeVars mask).length))).toFinset) :
  ImpossibleNv (activeVars mask).length (faceGoalNv mask) kChild cws.toFinset:=by
 let nv:=(activeVars mask).length;let goal:=faceGoalNv mask
 cases perm with
 | nil=>dsimp[fastStateN]at hsame;rw[decodeBankFwd_spec]at hsame;exact(sameWordsN_toFinset hnd hsame).symm▸himp
 | cons p0 ps=>
  let pm:=p0::ps;have hp:pm.all (validSwapNv nv)=true:=(Bool.and_eq_true _ _ |>.mp haut).1
  have hp0 p:permWord nv p 0=0:=Nat.eq_of_testBit_eq λr=>by simp[permWord_tb]
  have hinit:((List.range nv).map λt=>b16Get hiB (idxOf pm t))=(varsNv nv).map (permWord nv pm):=by
   simp only[varsNv,List.map_map];exact List.map_congr_left λt ht=>
     (hhi _ (idxOf_lt hp (List.mem_range.mp ht))).trans (permWord_hiC (activeVars_le mask) hp (List.mem_range.mp ht)).symm
  have hdec_map:∀gs init,decodeBank gs (init.map (permWord nv pm))=(decodeBank gs init).map (permWord nv pm):=λgs=>by
   induction gs with| nil=>exact λ_=>rfl| cons g _ ih=>
     intro init;rcases g with ⟨op,a,b⟩;simp[decodeBank]
     have hg i:listGetN (init.map (permWord nv pm)) i=permWord nv pm (listGetN init i):=by
      simp[listGetN_eq_getD,List.getElem?_map];cases init[i]?<;>[exact(hp0 pm).symm;rfl]
     rw[hg a,hg b,<-permWord_zN,<-List.map_singleton,<-List.map_append];exact ih _
  dsimp[fastStateN]at hsame
  rw[forceList_eq,decodeBankFwd_spec,show(activeVars mask).length=nv from rfl,hinit,hdec_map,selectLive_map]at hsame
  have hpR:pm.reverse.all (validSwapNv nv)=true:=by simpa[List.all_eq_true]using hp
  have hinvL w (hw:ValidWord nv w):permWord nv pm.reverse (permWord nv pm w)=w:=by simpa using permWord_inv hpR hw
  have hinj {x y} (hx:ValidWord nv x) (hy:ValidWord nv y) (he:permWord nv pm.reverse x=permWord nv pm.reverse y):x=y:=by
   have:=congrArg (permWord nv pm) he;rwa[permWord_inv hp hx,permWord_inv hp hy]at this
  have hprop w (h:properNv nv w):properNv nv (permWord nv pm.reverse w):=
   ⟨permWord_lt nv pm.reverse w,λe=>h.2.1 (hinj h.1 (Nat.two_pow_pos _) (e.trans (hp0 _).symm)),
    λe=>h.2.2 (hinj h.1 (maskC_lt nv) (e.trans (Nat.eq_of_testBit_eq λr=>by rw[permWord_tb,testBit_maskC];by_cases hr:r<2^nv<;>simp[hr,testBit_maskC,permRow_lt]).symm))⟩
  have hgl:permWord nv pm.reverse goal=goal:=Nat.eq_of_testBit_eq λr=>by
   rw[permWord_tb];by_cases hr:r<2^nv
   . rw[decide_eq_true hr,Bool.true_and];exact autoSwapNvOK_goal haut hr
   . rw[decide_eq_false hr,Bool.false_and,testBit_eq_false_of_lt_pow (faceGoalNv_lt mask) (Nat.le_of_not_lt hr)]
  have hlm:∀{k S},LiveNv nv goal k S->LiveNv nv goal k (S.image (permWord nv pm.reverse)):=by
   intro k S hl;induction hl using LiveNv.ind with
   | stop hpG=>rw[Finset.image_singleton,hgl];exact LiveNv.stop hpG
   | @binary k U a b d hd ha hb hab hf tl ih=>
     rw[Finset.image_insert,Finset.image_insert];rw[Finset.image_insert,permWord_zN]at ih
     refine LiveNv.binary hd (hprop a ha) (hprop b hb) (λe=>hab (hinj ha.1 hb.1 e)) (λhm=> ?_) ih
     rw[<-permWord_zN,<-Finset.image_insert,<-Finset.image_insert,Finset.mem_image]at hm
     obtain⟨y,hy,hye⟩:=hm;exact hf ((hinj (zN_lt ha.1 hb.1) (liveNv_proper (LiveNv.binary hd ha hb hab hf tl) y hy).1 hye.symm)▸hy)
  have hvs w (hw:w∈selectLive liveM (decodeBank gates (varsNv nv))):ValidWord nv w:=by
   have hs:∀m (l:List Nat),(selectLive m l).Sublist l:=λm l=>by
     induction l generalizing m with| nil=>exact .slnil| cons a _ ih=>simp only[selectLive];cases Nat.beq (Nat.land m 1) 1<;>[exact .cons a (ih _);exact .cons_cons a (ih _)]
   exact decodeBank_valid gates (varsNv nv) (λ_ hv=>let⟨u,_,e⟩:=List.mem_map.mp hv;e▸hiC_lt nv u) w ((hs liveM _).subset hw)
  have himg:cws.toFinset.image (permWord nv pm.reverse)=(selectLive liveM (decodeBank gates (varsNv nv))).toFinset:=by
   rw[sameWordsN_toFinset hnd hsame];ext x;simp only[Finset.mem_image,List.mem_toFinset,List.mem_map]
   exact⟨λ⟨_,⟨w,hw,rfl⟩,e⟩=>(hinvL w (hvs w hw)▸e)▸hw,λhx=>⟨_,⟨x,hx,rfl⟩,hinvL x (hvs x hx)⟩⟩
  exact λk hk hl=>himp k hk (himg▸hlm hl)
abbrev LevelTopo:=Nat×Nat×(Nat->Nat)
noncomputable def unpackTopoStep(pBits pMask:Nat):Nat->Nat->Nat->Nat×Nat
 | 0,p,s=>(p,Nat.land s 0xfff)
 | r+1,p,s=>
  forceN (Nat.shiftRight s 12) λs1=>
  let tag:=Nat.land s1 7
  forceN (Nat.shiftRight s1 3) λs2=>
  cond (Nat.beq tag 7)
   (forceN (Nat.land s2 pMask) λp'=>forceN (Nat.shiftRight s2 pBits) λs3=>unpackTopoStep pBits pMask r p' s3)
   (forceN (Nat.add p tag) λp'=>unpackTopoStep pBits pMask r p' s2)
noncomputable def unpackTopo(lv:LevelTopo)(idx:Nat):Nat×Nat:=
 let pBits:=lv.2.1
 forceN (Nat.sub (Nat.shiftLeft 1 pBits) 1) λpMask=>
 forceN (lv.2.2 (Nat.shiftRight idx 4)) λw=>
 unpackTopoStep pBits pMask (Nat.land idx 15) (Nat.land w pMask) (Nat.shiftRight w pBits)
def encMove(ii jj op md:Nat):Nat:=
 Nat.lor ii (Nat.lor (Nat.shiftLeft jj 4) (Nat.lor (Nat.shiftLeft op 8) (Nat.shiftLeft md 10)))
private lemma encMove_fields {ii jj op md:Nat} (hii:ii<16) (hjj:jj<16) (hop:op<4) (hmd:md<4) :
  let m:=encMove ii jj op md
  Nat.land m 15=ii/\Nat.land (Nat.shiftRight m 4) 15=jj /\
  Nat.land (Nat.shiftRight m 8) 3=op/\Nat.land (Nat.shiftRight m 10) 3=md:=by
 have hb:∀k x,x<2^k->∀t≥k,x.testBit t=false:=λk x hx t ht=>testBit_eq_false_of_lt_pow hx ht
 have h1:∀a b,Nat.land a (2^b-1)=a % 2^b:=λa b=>by
  apply Nat.eq_of_testBit_eq;intro t;rw[Nat.land_eq,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow];exact Bool.and_comm ..
 dsimp;refine⟨?_,?_,?_,?_⟩<;>apply Nat.eq_of_testBit_eq<;>intro t <;>
  simp only[encMove,Nat.lor_eq,Nat.testBit_and,Nat.testBit_or,tb_shl,
   show(15:Nat)=2^4-1 from rfl,show(3:Nat)=2^2-1 from rfl,Nat.testBit_two_pow_sub_one]
 ·by_cases ht:t<4
  ·simp[ht,show ¬4<=t by omega,show ¬8<=t by omega,show ¬10<=t by omega]
  ·simp[ht,hb 4 ii hii t (by omega)]
 ·by_cases ht:t<4
  ·simp[ht,hb 4 ii hii (4+t) (by omega),show 4<=4+t by omega,show 4+t-4=t by omega,
    show ¬8<=4+t by omega,show ¬10<=4+t by omega]
  ·simp[ht,hb 4 jj hjj t (by omega)]
 ·by_cases ht:t<2
  ·simp[ht,hb 4 ii hii (8+t) (by omega),hb 4 jj hjj (8+t-4) (by omega),
    show 8<=8+t by omega,show 8+t-8=t by omega,show ¬10<=8+t by omega]
  ·simp[ht,hb 2 op hop t (by omega)]
 ·by_cases ht:t<2
  ·simp[ht,hb 4 ii hii (10+t) (by omega),hb 4 jj hjj (10+t-4) (by omega),
    hb 2 op hop (10+t-8) (by omega),show 10<=10+t by omega,show 10+t-10=t by omega]
  ·simp[ht,hb 2 md hmd t (by omega)]
def liveToBank:Nat->Nat->Nat->Nat
 | 0,_,_=>0
 | fuel+1,liveM,k=>
  cond (Nat.beq (Nat.land liveM 1) 1)
   (cond (Nat.beq k 0) 0 (Nat.add 1 (liveToBank fuel (Nat.shiftRight liveM 1) (Nat.sub k 1))))
   (Nat.add 1 (liveToBank fuel (Nat.shiftRight liveM 1) k))
def clrBit(m i:Nat):Nat:=Nat.land m (Nat.xor m (Nat.shiftLeft 1 i))
noncomputable def decodeNode(levels:Array LevelTopo)(nv:Nat):Nat->Nat->List (Nat×Nat×Nat)×Nat
 | 0,_=>([],Nat.sub (Nat.shiftLeft 1 nv) 1)
 | d+1,idx=>
  match unpackTopo (levels.getD (d+1) (0,0,λ_=>0)) idx with
  | (pIdx,m12)=>
   forceN pIdx λpIdx'=>forceN m12 λm12'=>
   let ii:=Nat.land m12' 15;let jj:=Nat.land (Nat.shiftRight m12' 4) 15
   let op:=Nat.land (Nat.shiftRight m12' 8) 3;let km:=Nat.land (Nat.shiftRight m12' 10) 3
   match decodeNode levels nv d pIdx' with
   | (gates,liveM)=>
    forceN liveM λliveM'=>
    let bankSz:=Nat.add nv d
    forceN (liveToBank bankSz liveM' ii) λa=>
    forceN (liveToBank bankSz liveM' jj) λb=>
    forceN (cond (Nat.beq (Nat.land km 2) 2) liveM' (clrBit liveM' a)) λm1=>
    forceN (cond (Nat.beq (Nat.land km 1) 1) m1 (clrBit m1 b)) λm2=>
    (gates++[(op,a,b)],Nat.lor m2 (Nat.shiftLeft 1 bankSz))
noncomputable def stateOf(levels:Array LevelTopo)(nv d idx:Nat):List Nat:=
 let(gates,liveM):=decodeNode levels nv d idx
 selectLive liveM (decodeBank gates (varsNv nv))
def dropAt{α:Type}:Nat->List α->List α
 | _,[]=>[]
 | 0,_::xs=>xs
 | k+1,x::xs=>x::dropAt k xs
def buildChildWs(cur:Nat):List Nat->Nat->Nat->Nat->Bool->Bool->List Nat
 | [],_,_,z,_,_=>[z]
 | w::rest,ii,jj,z,ka,kb=>
  let keep:=and (or ka (not (Nat.beq cur ii))) (or kb (not (Nat.beq cur jj)))
  cond keep (w::buildChildWs (Nat.add cur 1) rest ii jj z ka kb)
   (buildChildWs (Nat.add cur 1) rest ii jj z ka kb)
private lemma clrBit_tb (m i k:Nat):(clrBit m i).testBit k=(if i=k then false else m.testBit k):=by
 simp only[clrBit,Nat.land_eq,Nat.xor_eq,Nat.testBit_and,Nat.testBit_xor,shl_one,Nat.testBit_two_pow]
 by_cases e:i=k
 ·subst e;cases m.testBit i<;>simp
 ·cases m.testBit k<;>simp[e]
private lemma clrBit_lt {m n i:Nat} (hm:m<2^n):clrBit m i<2^n:=
 lt_two_pow_of_testBit λk hk=>by rw[clrBit_tb];split_ifs<;>[rfl;exact testBit_eq_false_of_lt_pow hm hk]
private lemma decodeNode_wf (levels:Array LevelTopo) (nv d idx:Nat) :
  let r:=decodeNode levels nv d idx
  r.1.length=d/\r.2<2^(nv+d):=by
 induction d generalizing idx with
 | zero=>
  simp only[decodeNode,List.length_nil,Nat.add_zero,Nat.sub_eq,shl_one]
  exact⟨trivial,Nat.sub_lt (Nat.two_pow_pos nv) (by decide)⟩
 | succ d ih=>
  simp only[decodeNode,forceN_eq]
  obtain⟨hl,hm⟩:=ih (unpackTopo (levels.getD (d+1) (0,0,λ_=>0)) idx).1
  set liveM:=(decodeNode levels nv d _).2
  have hlt2:∀(ka kb:Bool)(a b:Nat),(cond kb (cond ka liveM (clrBit liveM a)) (clrBit (cond ka liveM (clrBit liveM a)) b))<2^(nv+d):=λka kb a b=>by
   have hm1:cond ka liveM (clrBit liveM a)<2^(nv+d):=by cases ka<;>[exact clrBit_lt hm;exact hm]
   cases kb<;>[exact clrBit_lt hm1;exact hm1]
  refine⟨by rw[List.length_append,List.length_singleton,hl],lt_two_pow_of_testBit λk hk=> ?_⟩
  rw[Nat.lor_eq,Nat.testBit_or,shl_one,Nat.testBit_two_pow,Nat.add_eq,
   testBit_eq_false_of_lt_pow (hlt2 _ _ _ _) (by omega),decide_eq_false (by omega)];rfl
private lemma selectLive_app_one {α:Type} (bank:List α) (m:Nat) (x:α) (hm:m<2^bank.length) :
  selectLive (Nat.lor m (Nat.shiftLeft 1 bank.length)) (bank++[x])=selectLive m bank++[x]:=by
 induction bank generalizing m with
 | nil=>
  have:m=0:=by simp at hm;exact hm
  subst this;simp[selectLive]
 | cons a rest ih=>
  have hdiv:Nat.shiftRight m 1<2^rest.length:=by
   rw[shr_eq];simp[List.length_cons,Nat.pow_succ]at hm;omega
  have hb0:Nat.beq (Nat.land (Nat.lor m (Nat.shiftLeft 1 (rest.length+1))) 1) 1=Nat.beq (Nat.land m 1) 1:=by
   rw[bit0_tb,bit0_tb,Nat.lor_eq,Nat.testBit_or,shl_one,Nat.testBit_two_pow];simp
  have hshr:Nat.shiftRight (Nat.lor m (Nat.shiftLeft 1 (rest.length+1))) 1=Nat.lor (Nat.shiftRight m 1) (Nat.shiftLeft 1 rest.length):=
   Nat.eq_of_testBit_eq λk=>by
    rw[tb_shr,Nat.lor_eq,Nat.lor_eq,Nat.testBit_or,Nat.testBit_or,tb_shr,shl_one,shl_one,Nat.testBit_two_pow,Nat.testBit_two_pow]
    simp[show(rest.length+1=1+k)↔(rest.length=k) by omega]
  rw[List.cons_append,List.length_cons,selectLive,selectLive,hb0,hshr]
  cases Nat.beq (Nat.land m 1) 1
  ·simp[Bool.cond_false];exact ih _ hdiv
  ·simp only[Bool.cond_true,List.cons_append];exact congrArg (a::·) (ih _ hdiv)
private lemma liveToBank_spec {α:Type} [Inhabited α] (bank:List α) (m k:Nat) (hk:k<(selectLive m bank).length) :
  let a:=liveToBank bank.length m k
  a<bank.length/\m.testBit a=true/\bank.getD a default=(selectLive m bank).getD k default:=by
 induction bank generalizing m k with
 | nil=>simp[selectLive]at hk
 | cons x xs ih=>
  simp only[List.length_cons,selectLive,liveToBank]at hk ⊢
  cases hb:Nat.beq (Nat.land m 1) 1
  ·rw[hb,Bool.cond_false]at hk;simp only[Bool.cond_false]
   obtain⟨ha,htb,hget⟩:=ih (Nat.shiftRight m 1) k hk
   refine⟨by rw[Nat.add_eq];omega,?_,by simpa[Nat.add_eq,Nat.add_comm 1]using hget⟩
   rw[tb_shr]at htb;simpa[Nat.add_eq,Nat.add_comm 1]using htb
  ·rw[hb,Bool.cond_true]at hk;simp only[Bool.cond_true]
   cases k with
   | zero=>exact⟨Nat.zero_lt_succ _,by simpa[bit0_tb]using hb,rfl⟩
   | succ k'=>
    simp[List.length_cons]at hk
    obtain⟨ha,htb,hget⟩:=ih (Nat.shiftRight m 1) k' (by omega)
    have hnz:Nat.beq (k'+1) 0=false:=rfl
    simp only[hnz,Bool.cond_false,show Nat.sub (k'+1) 1=k' by rfl]
    refine⟨by rw[Nat.add_eq];omega,?_,by simpa[Nat.add_eq,Nat.add_comm 1]using hget⟩
    rw[tb_shr]at htb;simpa[Nat.add_eq,Nat.add_comm 1]using htb
private lemma shr_clrBit_succ (m i:Nat):Nat.shiftRight (clrBit m (Nat.add 1 i)) 1=clrBit (Nat.shiftRight m 1) i:=
 Nat.eq_of_testBit_eq λt=>by rw[tb_shr,clrBit_tb,clrBit_tb,tb_shr,Nat.add_eq];simp
private lemma bit0_clrBit_succ (m i:Nat):Nat.beq (Nat.land (clrBit m (Nat.add 1 i)) 1) 1=Nat.beq (Nat.land m 1) 1:=by
 rw[bit0_tb,bit0_tb,clrBit_tb,Nat.add_eq];simp
private lemma bit0_clrBit_zero (m:Nat):Nat.beq (Nat.land (clrBit m 0) 1) 1=false:=by rw[bit0_tb,clrBit_tb];simp
private lemma shr_clrBit_zero (m:Nat):Nat.shiftRight (clrBit m 0) 1=Nat.shiftRight m 1:=
 Nat.eq_of_testBit_eq λt=>by rw[tb_shr,clrBit_tb,tb_shr];simp[show(0:Nat)≠1+t by omega]
private lemma selectLive_clrBit {α:Type} (bank:List α) (m k:Nat) (hk:k<(selectLive m bank).length) :
  selectLive (clrBit m (liveToBank bank.length m k)) bank=dropAt k (selectLive m bank):=by
 induction bank generalizing m k with
 | nil=>simp[selectLive]at hk
 | cons x xs ih=>
  simp only[List.length_cons,selectLive,liveToBank]at hk ⊢
  cases hb:Nat.beq (Nat.land m 1) 1
  ·rw[hb,Bool.cond_false]at hk;simp only[Bool.cond_false,bit0_clrBit_succ,hb,shr_clrBit_succ];exact ih _ k hk
  ·rw[hb,Bool.cond_true]at hk;simp only[Bool.cond_true]
   cases k with
   | zero=>simp only[show Nat.beq 0 0=true from rfl,Bool.cond_true,dropAt,bit0_clrBit_zero,Bool.cond_false,shr_clrBit_zero]
   | succ k'=>
    simp only[List.length_cons]at hk
    simp only[show Nat.beq (k'+1) 0=false from rfl,Bool.cond_false,show Nat.sub (k'+1) 1=k' by rfl,
     bit0_clrBit_succ,hb,Bool.cond_true,shr_clrBit_succ,dropAt]
    exact congrArg (x::·) (ih _ k' (by omega))
private lemma liveToBank_clrBit_gt {α:Type} (bank:List α) (m i j:Nat) (hij:i<j) (hj:j<(selectLive m bank).length) :
  liveToBank bank.length (clrBit m (liveToBank bank.length m i)) (j-1)=liveToBank bank.length m j:=by
 induction bank generalizing m i j with
 | nil=>simp[selectLive]at hj
 | cons x xs ih=>
  simp only[List.length_cons,selectLive,liveToBank]at hj ⊢
  cases hb:Nat.beq (Nat.land m 1) 1
  ·rw[hb,Bool.cond_false]at hj;simp only[Bool.cond_false,bit0_clrBit_succ,hb,shr_clrBit_succ]
   exact congrArg (Nat.add 1) (ih _ i j hij hj)
  ·rw[hb,Bool.cond_true]at hj;simp only[Bool.cond_true]
   cases j with
   | zero=>omega
   | succ j'=>
    simp[List.length_cons]at hj
    cases i with
    | zero=>simp only[show Nat.beq 0 0=true from rfl,Bool.cond_true,show Nat.beq (j'+1) 0=false from rfl,Bool.cond_false,show Nat.sub (j'+1) 1=j' by rfl,bit0_clrBit_zero,shr_clrBit_zero];rfl
    | succ i'=>
     have hnz:∀n,Nat.beq (n+1) 0=false:=λ_=>rfl
     simp only[hnz,Bool.cond_false,show Nat.sub (i'+1) 1=i' by rfl,show Nat.sub (j'+1) 1=j' by rfl,
      bit0_clrBit_succ,hb,Bool.cond_true,shr_clrBit_succ]
     cases j' with
     | zero=>omega
     | succ j''=>
      simp only[show j''+1+1-1=j''+1 by rfl,hnz j'',Bool.cond_false,show Nat.sub (j''+1) 1=j'' by rfl]
      exact congrArg (Nat.add 1) (ih _ i' (j''+1) (by omega) (by omega))
private lemma dropAt_len {α:Type}:∀(l:List α)(k:Nat),k<l.length->(dropAt k l).length=l.length-1
 | [],_,h=>by simp at h
 | _::_,0,_=>by simp[dropAt]
 | _::xs,k+1,hk=>by simp[dropAt,List.length_cons]at hk ⊢;have:=dropAt_len xs k (by omega);omega
private lemma dropAt_getD:∀(l:List Nat)(a b:Nat),a<b->(dropAt a l).getD (b-1) 0=l.getD b 0
 | [],_,_,_=>by simp[dropAt]
 | _::_,0,0,h=>by omega
 | _::_,0,_+1,_=>by simp[dropAt]
 | _::xs,a+1,b,hab=>by rcases b with _|_|b''<;>[omega;omega;exact dropAt_getD xs a (b''+1) (by omega)]
private lemma buildChildWs_eq_dropAt (ws:List Nat) (ii jj z:Nat) (ka kb:Bool) (hij:ii<jj) :
  buildChildWs 0 ws ii jj z ka kb =
   (cond kb id (dropAt (cond ka jj (jj-1)))) ((cond ka id (dropAt ii)) ws)++[z]:=by
 have hpl:∀(zs:List Nat)(c c0 c1:Nat),c<c1->c0<c1->buildChildWs c1 zs c c0 z ka kb=zs++[z]:=λzs=>by
  induction zs with| nil=>intros;rfl| cons q _ ih=>intro c c0 c1 h1 h2;simp only[buildChildWs,beq_f (show c1≠c by omega),beq_f (show c1≠c0 by omega),Bool.not_false,Bool.or_true,Bool.and_self,Bool.cond_true,List.cons_append,Nat.add_eq];exact congrArg (q::·) (ih c c0 (c1+1) (by omega) (by omega))
 have h1:∀(ys:List Nat)(c c0 k:Nat),c<c0->buildChildWs c0 ys c (c0+k) z ka kb=(cond kb id (dropAt k)) ys++[z]:=λys=>by
  induction ys with
  | nil=>intros;cases kb<;>simp[buildChildWs,dropAt]
  | cons _ ys' ih=>
   intro c c0 k hc0;simp[buildChildWs,beq_f (show c0≠c by omega),Bool.not_false,Bool.true_and]
   cases k with
   | zero=>simp[hpl ys' c c0 (c0+1) (by omega) (by omega)];cases kb<;>simp[dropAt]
   | succ k'=>simp[beq_f (show c0≠c0+(k'+1) by omega)];rw[show c0+(k'+1)=(c0+1)+k' by omega,ih c (c0+1) k' (by omega)];cases kb<;>simp[dropAt]
 have go (l:List Nat) (c i j:Nat) (h:i<j) :
   buildChildWs c l (c+i) (c+j) z ka kb=(cond kb id (dropAt (cond ka j (j-1)))) ((cond ka id (dropAt i)) l)++[z]:=by
  induction l generalizing c i j with
  | nil=>cases ka<;>cases kb<;>simp[buildChildWs,dropAt]
  | cons _ xs ih=>
   simp[buildChildWs];rcases i with _|i'<;>rcases j with _|j'
   ·omega
   ·simp[beq_f (show c≠c+(j'+1) by omega)]
    rw[show c+(j'+1)=(c+1)+j' by omega,h1 xs c (c+1) j' (by omega)];cases ka<;>cases kb<;>simp[dropAt]
   ·omega
   ·simp[beq_f (show c≠c+(i'+1) by omega),beq_f (show c≠c+(j'+1) by omega)]
    rw[show c+(i'+1)=(c+1)+i' by omega,show c+(j'+1)=(c+1)+j' by omega,ih (c+1) i' j' (by omega)]
    rcases j' with _|j''<;>[omega;cases ka<;>cases kb<;>simp[dropAt]]
 simpa using go ws 0 ii jj hij
private lemma decodeNode_tree_edge (levels:Array LevelTopo) (nv d pIdx cIdx ii jj op km:Nat)
  (hii:ii<16) (hjj16:jj<16) (hop:op<4) (hkm:km<4)
  (hmatch:unpackTopo (levels.getD (d+1) (0,0,λ_=>0)) cIdx=(pIdx,encMove ii jj op km))
  (hij:ii<jj) (hjj:jj<(stateOf levels nv d pIdx).length) :
  let ws:=stateOf levels nv d pIdx
  stateOf levels nv (d+1) cIdx=buildChildWs 0 ws ii jj (zN op (listGetN ws ii) (listGetN ws jj)) (Nat.beq (Nat.land km 2) 2) (Nat.beq (Nat.land km 1) 1):=by
 obtain⟨hf1,hf2,hf3,hf4⟩:=encMove_fields hii hjj16 hop hkm
 unfold stateOf;simp only[decodeNode,forceN_eq,hmatch,hf1,hf2,hf3,hf4]
 generalize hpar:decodeNode levels nv d pIdx=par;obtain⟨hlenG,hltM⟩:=hpar▸decodeNode_wf levels nv d pIdx
 let bank:=decodeBank par.1 (varsNv nv)
 have hdec_len:∀gs init,(decodeBank gs init).length=init.length+gs.length:=λgs=>by
  induction gs with| nil=>exact λ_=>by simp[decodeBank]| cons _ _ ih=>intro _;simp[decodeBank,ih];omega
 have hlenB:bank.length=nv+d:=by simp[bank,hdec_len,varsNv,hlenG]
 have hws:stateOf levels nv d pIdx=selectLive par.2 bank:=by simp[stateOf,hpar,bank]
 rw[hws]at hjj;simp only[Nat.add_eq]
 have hget i (hi:i<(selectLive par.2 bank).length):listGetN bank (liveToBank (nv+d) par.2 i)=listGetN (selectLive par.2 bank) i:=by
  rw[listGetN_eq_getD,listGetN_eq_getD,<-hlenB];exact(liveToBank_spec bank par.2 i hi).2.2
 have hdec_app:∀gs g init,decodeBank (gs++[g]) init=decodeBank gs init++[zN g.1 (listGetN (decodeBank gs init) g.2.1) (listGetN (decodeBank gs init) g.2.2)]:=λgs g=>by
  induction gs with| nil=>exact λ_=>rfl| cons _ _ ih=>intro _;simp[decodeBank,ih]
 rw[hdec_app];change selectLive _ (bank++[zN op (listGetN bank _) (listGetN bank _)])=_
 rw[hget ii (lt_trans hij hjj),hget jj hjj,<-hlenB]
 let ka:=Nat.beq (Nat.land km 2) 2;let kb:=Nat.beq (Nat.land km 1) 1
 let m1:=cond ka par.2 (clrBit par.2 (liveToBank bank.length par.2 ii));let m2:=cond kb m1 (clrBit m1 (liveToBank bank.length par.2 jj))
 have hm1:m1<2^bank.length:=by rw[hlenB];dsimp[m1];cases ka<;>[exact clrBit_lt hltM;exact hltM]
 have hm2:m2<2^bank.length:=by dsimp[m2];cases kb<;>[exact clrBit_lt hm1;exact hm1]
 rw[selectLive_app_one bank m2 _ hm2,buildChildWs_eq_dropAt _ ii jj _ ka kb hij];congr 1
 have hsel1:selectLive m1 bank=(cond ka id (dropAt ii)) (selectLive par.2 bank):=by
  cases hka:ka<;>simp only[m1,hka,Bool.cond_false,Bool.cond_true,id];exact selectLive_clrBit bank par.2 ii (lt_trans hij hjj)
 have hb_eq:liveToBank bank.length par.2 jj=liveToBank bank.length m1 (cond ka jj (jj-1)):=by
  cases hka:ka<;>simp only[m1,hka,Bool.cond_false,Bool.cond_true];exact(liveToBank_clrBit_gt bank par.2 ii jj hij hjj).symm
 have hjj1:cond ka jj (jj-1)<(selectLive m1 bank).length:=by
  rw[hsel1];cases ka<;>[rw[Bool.cond_false,Bool.cond_false,dropAt_len _ ii (lt_trans hij hjj)];exact hjj];omega
 cases hkb:kb;· simp only[m2,hkb,Bool.cond_false,hb_eq];rw[selectLive_clrBit bank m1 _ hjj1,hsel1]
 ·simp only[m2,hkb,Bool.cond_true,id,hsel1];rfl
private lemma buildChildWs_nodup_toFinset {ws:List Nat} {ii jj z:Nat} {ka kb:Bool}
  (hnd:ws.Nodup) (hij:ii<jj) (hjj:jj<ws.length) (hz:z∉ws) :
  let cws:=buildChildWs 0 ws ii jj z ka kb;cws.Nodup/\cws.toFinset=childSet ws ii jj z ka kb:=by
 have hdrop:∀(l:List Nat) k,l.Nodup->k<l.length->(dropAt k l).Nodup/\(dropAt k l).toFinset=l.toFinset.erase (listGetN l k):=λl=>by
  induction l with| nil=>intro _ _ h;simp at h| cons x xs ih=>
   intro k hnd' hk;obtain⟨hx,hxs⟩:=List.nodup_cons.mp hnd'
   cases k with
   | zero=>exact⟨hxs,by ext y;simp only[dropAt,List.mem_toFinset,Finset.mem_erase,List.toFinset_cons,Finset.mem_insert,listGetN];exact⟨λhy=>⟨λe=>hx (e▸hy),Or.inr hy⟩,λ⟨h1,h2⟩=>h2.resolve_left h1⟩⟩
   | succ k'=>
     obtain⟨hdn,hdt⟩:=ih k' hxs (by simp at hk;exact hk)
     refine⟨List.nodup_cons.mpr ⟨λhm=>hx (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hdt▸List.mem_toFinset.mpr hm))),hdn⟩,?_⟩
     ext y;simp[dropAt,List.toFinset_cons,Finset.mem_insert,hdt,Finset.mem_erase,listGetN]
     exact⟨λh=>h.elim (λe=>⟨λe'=>hx ((e▸e')▸listGetN_mem (by simp at hk;exact hk)),Or.inl e⟩) λ⟨h1,h2⟩=>⟨h1,Or.inr h2⟩,λ⟨h1,h2⟩=>h2.elim Or.inl λhy=>Or.inr ⟨h1,hy⟩⟩
 dsimp;rw[buildChildWs_eq_dropAt ws ii jj z ka kb hij];have hii:=lt_trans hij hjj
 have hstep:((cond kb id (dropAt (cond ka jj (jj-1)))) ((cond ka id (dropAt ii)) ws)).Nodup /\
   ((cond kb id (dropAt (cond ka jj (jj-1)))) ((cond ka id (dropAt ii)) ws)).toFinset =
   (if ka then if kb then ws.toFinset else ws.toFinset.erase (listGetN ws jj)
    else if kb then ws.toFinset.erase (listGetN ws ii)else(ws.toFinset.erase (listGetN ws ii)).erase (listGetN ws jj)):=by
  cases ka<;>cases kb
  ·obtain⟨hd1,ht1⟩:=hdrop ws ii hnd hii;obtain⟨hd2,ht2⟩:=hdrop (dropAt ii ws) (jj-1) hd1 (by rw[dropAt_len ws ii hii];omega)
   rw[ht1,show listGetN (dropAt ii ws) (jj-1)=listGetN ws jj by rw[listGetN_eq_getD,listGetN_eq_getD];exact dropAt_getD ws ii jj hij]at ht2;exact⟨hd2,ht2⟩
  ·exact hdrop ws ii hnd hii
  ·exact hdrop ws jj hnd hjj
  ·exact⟨hnd,rfl⟩
 refine⟨List.nodup_append.mpr ⟨hstep.1,List.nodup_singleton z,λa ha b hb=>by simp[List.mem_singleton]at hb;subst hb;have hm:=hstep.2▸List.mem_toFinset.mpr ha;exact λe=>hz (e▸by cases ka<;>cases kb<;>simp_all)⟩,?_⟩
 rw[List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.union_comm,Finset.insert_union,Finset.empty_union,hstep.2];cases ka<;>cases kb<;>simp[childSet]
noncomputable def scanTopoRange(nextTopo:LevelTopo)(start endIdx:Nat):Nat->Nat->List (Nat×Nat)->List (Nat×Nat)
 | _,0,acc=>acc
 | ci,len+1,acc=>
  cond (Nat.ble (Nat.add ci 1) nextTopo.1)
   (match unpackTopo nextTopo ci with
    | (p,m)=>
     forceN p λp'=>forceN m λm'=>
     let acc':=cond (and (Nat.ble start p') (Nat.ble (Nat.add p' 1) endIdx)) ((p',m')::acc) acc
     scanTopoRange nextTopo start endIdx (Nat.add ci 1) len acc')
   (scanTopoRange nextTopo start endIdx (Nat.add ci 1) len acc)
noncomputable def readTreeRangesGo(nextTopo:LevelTopo)(start endIdx cBits cMask:Nat):
  Nat->Nat->List (Nat×Nat)->List (Nat×Nat)×Nat
 | 0,s,acc=>(acc,s)
 | n+1,s,acc=>
  forceN (Nat.land s cMask) λlo=>
  forceN (Nat.shiftRight s cBits) λs1=>
  let l0:=Nat.land s1 63
  forceN (Nat.shiftRight s1 6) λs2=>
  cond (Nat.beq l0 63)
   (forceN (Nat.land s2 cMask) λlen=>forceN (Nat.shiftRight s2 cBits) λs3=>
    readTreeRangesGo nextTopo start endIdx cBits cMask n s3 (scanTopoRange nextTopo start endIdx lo len acc))
   (readTreeRangesGo nextTopo start endIdx cBits cMask n s2 (scanTopoRange nextTopo start endIdx lo l0 acc))
noncomputable def readBatchTreeRanges(nextTopo:LevelTopo)(start endIdx cBits s:Nat):List (Nat×Nat)×Nat:=
 let nrng:=Nat.land s 7
 forceN (Nat.sub (Nat.shiftLeft 1 cBits) 1) λcMask=>
 forceN (Nat.shiftRight s 3) λs0=>
 readTreeRangesGo nextTopo start endIdx cBits cMask nrng s0 []
private lemma readBatchTreeRanges_sound (nextTopo:LevelTopo) (start endIdx cBits s:Nat) :
  ∀pm∈(readBatchTreeRanges nextTopo start endIdx cBits s).1,
   ∃cIdx < nextTopo.1,unpackTopo nextTopo cIdx=pm:=by
 let P (pm:Nat×Nat):=∃c < nextTopo.1,unpackTopo nextTopo c=pm
 have hscan:∀ci len acc,(∀pm∈acc,P pm)->∀pm∈scanTopoRange nextTopo start endIdx ci len acc,P pm:=λci len=>by
  induction len generalizing ci with| zero=>exact λ_ h=>h| succ _ ih=>
   intro acc hacc pm hpm;simp only[scanTopoRange,forceN_eq]at hpm
   cases hlt:Nat.ble (Nat.add ci 1) nextTopo.1
   ·rw[hlt,Bool.cond_false]at hpm;exact ih _ acc hacc pm hpm
   ·rw[hlt,Bool.cond_true]at hpm
    refine ih _ _ (λpm' hpm'=> ?_) pm hpm
    cases hrng:and (Nat.ble start (unpackTopo nextTopo ci).1) (Nat.ble (Nat.add (unpackTopo nextTopo ci).1 1) endIdx)
    ·rw[hrng,Bool.cond_false]at hpm';exact hacc pm' hpm'
    ·rw[hrng,Bool.cond_true]at hpm'
     exact(List.mem_cons.mp hpm').elim (λe=>e▸⟨ci,Nat.ble_eq.mp hlt,Prod.mk.eta.symm⟩) (hacc pm')
 have hgo:∀n s0 acc,(∀pm∈acc,P pm)->∀pm∈(readTreeRangesGo nextTopo start endIdx cBits (Nat.sub (Nat.shiftLeft 1 cBits) 1) n s0 acc).1,P pm:=λn=>by
  induction n with| zero=>exact λ_ _ h=>h| succ _ ih=>
   intro s0 acc hacc pm hpm;simp only[readTreeRangesGo,forceN_eq]at hpm
   cases h63:Nat.beq (Nat.land (Nat.shiftRight s0 cBits) 63) 63 <;>
    [rw[h63,Bool.cond_false]at hpm;rw[h63,Bool.cond_true]at hpm]<;>exact ih _ _ (hscan _ _ acc hacc) pm hpm
 simpa only[readBatchTreeRanges,forceN_eq]using hgo _ _ [] (λ_ h=>by simp at h)
def filterLaneMoves(idx:Nat):List (Nat×Nat)->List Nat
 | []=>[]
 | (p,m)::rest=>cond (Nat.beq p idx) (m::filterLaneMoves idx rest) (filterLaneMoves idx rest)
private lemma filterLaneMoves_mem {idx m:Nat} {es:List (Nat×Nat)} (h:m∈filterLaneMoves idx es):(idx,m)∈es:=by
 induction es with
 | nil=>simp[filterLaneMoves]at h
 | cons p rest ih=>
  rcases p with ⟨p1,p2⟩;simp only[filterLaneMoves]at h
  cases he:Nat.beq p1 idx
  ·rw[he,Bool.cond_false]at h;exact List.mem_cons_of_mem _ (ih h)
  ·rw[he,Bool.cond_true]at h;rcases List.mem_cons.mp h with rfl|ht
   ·rw[Nat.eq_of_beq_eq_true he];exact List.mem_cons_self ..
   ·exact List.mem_cons_of_mem _ (ih ht)
noncomputable def readHintsGo(colBits d fullMask colMask:Nat):Nat->Nat->List (Nat×Nat)->List (Nat×Nat)×Nat
 | 0,s,acc=>(acc,s)
 | n+1,s,acc=>
  forceN (Nat.land s colMask) λci=>
  forceN (Nat.shiftRight s colBits) λs1=>
  let tag0:=Nat.land s1 1;let s2:=Nat.shiftRight s1 1
  cond (Nat.beq tag0 0)
   (forceN s2 λs2'=>readHintsGo colBits d fullMask colMask n s2' ((ci,fullMask)::acc))
   (let tag1:=Nat.land s2 1
    forceN (Nat.shiftRight s2 1) λs2'=>
    cond (Nat.beq tag1 0)
     (readHintsGo colBits d fullMask colMask n s2' ((ci,0)::acc))
     (forceN (Nat.land s2' fullMask) λpm=>forceN (Nat.shiftRight s2' d) λs3=>
      readHintsGo colBits d fullMask colMask n s3 ((ci,pm)::acc)))
noncomputable def readDeadReqsGo:Nat->Nat->List (Nat×Nat×Nat×Nat)->List (Nat×Nat×Nat×Nat)×Nat
 | 0,s,acc=>(acc,s)
 | n+1,s,acc=>
  forceN (Nat.land s 15) λu=>forceN (Nat.land (Nat.shiftRight s 4) 15) λv=>
  forceN (Nat.land (Nat.shiftRight s 8) 15) λw=>forceN (Nat.land (Nat.shiftRight s 12) 15) λt=>
  forceN (Nat.shiftRight s 16) λs'=>readDeadReqsGo n s' ((u,v,w,t)::acc)
noncomputable def readOptDeadReqs(s:Nat):List (Nat×Nat×Nat×Nat)×Nat:=
 let hasD:=Nat.beq (Nat.land s 1) 1
 forceN (Nat.shiftRight s 1) λs1=>
 cond hasD
  (let n0:=Nat.land s1 15;forceN (Nat.shiftRight s1 4) λs2=>
   cond (Nat.beq n0 15)
    (forceN (Nat.shiftRight s2 8) λs3=>readDeadReqsGo (Nat.land s2 255) s3 [])
    (readDeadReqsGo n0 s2 []))
  ([],s1)
noncomputable def readDedupGo(cBits aBits cMask aMask:Nat):Nat->Nat->List (Nat×Nat)->List (Nat×Nat)×Nat
 | 0,s,acc=>(acc,s)
 | n+1,s,acc=>
  forceN (Nat.land s cMask) λcIdx=>
  forceN (Nat.shiftRight s cBits) λs1=>
  let isId:=Nat.beq (Nat.land s1 1) 1
  forceN (Nat.shiftRight s1 1) λs2=>
  cond isId
   (readDedupGo cBits aBits cMask aMask n s2 ((cIdx,0)::acc))
   (forceN (Nat.land s2 aMask) λaIdx=>forceN (Nat.shiftRight s2 aBits) λs3=>
    readDedupGo cBits aBits cMask aMask n s3 ((cIdx,aIdx)::acc))
noncomputable def readOptDedupLinks(cBits aBits cMask aMask s:Nat):List (Nat×Nat)×Nat:=
 let hasL:=Nat.beq (Nat.land s 1) 1
 forceN (Nat.shiftRight s 1) λs1=>
 cond hasL
  (let n0:=Nat.land s1 15;forceN (Nat.shiftRight s1 4) λs2=>
   cond (Nat.beq n0 15)
    (forceN (Nat.shiftRight s2 8) λs3=>readDedupGo cBits aBits cMask aMask (Nat.land s2 255) s3 [])
    (readDedupGo cBits aBits cMask aMask n0 s2 []))
  ([],s1)
abbrev NodeRecV5:=
 Nat×List (Nat×Nat×Nat)×Nat×Bool×Bool×Nat×List (Nat×Nat)×List (Nat×Nat×Nat×Nat)×List (Nat×Nat)
noncomputable def readOneNonLeaf {β:Type} (levels:Array LevelTopo) (nv d idx colBits cBits aBits s:Nat)
  (k:NodeRecV5->Nat->β):β:=
 match decodeNode levels nv d idx with
 | (gates,liveM)=>
  forceN liveM λliveM'=>
  forceB (Nat.beq (Nat.land s 1) 1) λneedP=>
  forceN (Nat.land (Nat.shiftRight s 1) 3) λtier=>
  forceB (Nat.beq (Nat.land (Nat.shiftRight s 3) 1) 1) λhasH=>
  forceN (Nat.shiftRight s 4) λs1=>
  forceN (Nat.sub (Nat.shiftLeft 1 d) 1) λfullMask=>
  forceN (Nat.sub (Nat.shiftLeft 1 colBits) 1) λcolMask=>
  match cond hasH
   (let nh0:=Nat.land s1 31;forceN (Nat.shiftRight s1 5) λs1'=>
    cond (Nat.beq nh0 31)
      (forceN (Nat.shiftRight s1' 8) λs1''=>readHintsGo colBits d fullMask colMask (Nat.land s1' 255) s1'' [])
      (readHintsGo colBits d fullMask colMask nh0 s1' []))
   ([],s1)with
  | (hsExp,s2)=>
   forceN s2 λs2'=>
   match cond needP
     (forceB (Nat.beq (Nat.land s2' 1) 1) λnlv=>
      match readOptDeadReqs (Nat.shiftRight s2' 1)with| (dr,s2'')=>(nlv,dr,s2''))
     (false,[],s2')with
   | (needLive,dReqs,s3)=>
     forceN s3 λs3'=>
     forceN (Nat.sub (Nat.shiftLeft 1 cBits) 1) λcMask=>
     forceN (Nat.sub (Nat.shiftLeft 1 aBits) 1) λaMask=>
     match readOptDedupLinks cBits aBits cMask aMask s3' with
     | (dlinks,s4)=>forceN s4 λs4'=>k (idx,gates,liveM',needP,needLive,tier,hsExp,dReqs,dlinks) s4'
private lemma readOneNonLeaf_spec {β:Type} (levels:Array LevelTopo) (nv d idx colBits cBits aBits s:Nat)
  (k:NodeRecV5->Nat->β) :
  ∃nd s',readOneNonLeaf levels nv d idx colBits cBits aBits s k=k nd s' /\
   nd.1=idx/\(nd.2.1,nd.2.2.1)=decodeNode levels nv d idx:=by
 unfold readOneNonLeaf;simp only[forceN_eq,forceB_eq]
 exact⟨_,_,rfl,rfl,Prod.mk.eta.symm⟩
noncomputable def readNonLeafBatch(levels:Array LevelTopo)(nv d start colBits cBits aBits:Nat):
  Nat->Nat->List NodeRecV5
 | 0,_=>[]
 | cnt+1,s=>
  readOneNonLeaf levels nv d start colBits cBits aBits s λnd s'=>
  nd::readNonLeafBatch levels nv d (Nat.add start 1) colBits cBits aBits cnt s'
private lemma readNonLeafBatch_spec (levels:Array LevelTopo) (nv d start colBits cBits aBits cnt s:Nat) :
  let l:=readNonLeafBatch levels nv d start colBits cBits aBits cnt s
  ∃hlen:l.length=cnt,∀q (hq:q<cnt),
   let nd:=l[q]'(hlen▸hq)
   nd.1=start+q/\(nd.2.1,nd.2.2.1)=decodeNode levels nv d (start+q):=by
 induction cnt generalizing start s with
 | zero=>exact⟨rfl,λ_ h=>by omega⟩
 | succ cnt ih=>
  obtain⟨nd0,s',heq,h1,h2⟩:=readOneNonLeaf_spec levels nv d start colBits cBits aBits s
   (λnd s'=>nd::readNonLeafBatch levels nv d (Nat.add start 1) colBits cBits aBits cnt s')
  obtain⟨hl,hg⟩:=ih (start+1) s'
  refine⟨by simp[readNonLeafBatch,heq,hl],λq hq=> ?_⟩
  cases q with
  | zero=>simpa[readNonLeafBatch,heq]using ⟨h1,h2⟩
  | succ q'=>simpa[readNonLeafBatch,heq,Nat.add_eq,show start+1+q'=start+(q'+1) by omega]using hg q' (by omega)
abbrev LeafRecV5:=Nat×List (Nat×Nat×Nat)×Nat×Bool×List (Nat×Nat×Nat×Nat)
noncomputable def readLeafAllLive(levels:Array LevelTopo)(nv d start:Nat):Nat->List LeafRecV5
 | 0=>[]
 | cnt+1=>
  match decodeNode levels nv d start with
  | (gates,liveM)=>forceN liveM λliveM'=>(start,gates,liveM',true,[])::readLeafAllLive levels nv d (Nat.add start 1) cnt
noncomputable def readLeafGo(levels:Array LevelTopo)(nv d start:Nat):Nat->Nat->List LeafRecV5
 | 0,_=>[]
 | cnt+1,s=>
  match decodeNode levels nv d start with
  | (gates,liveM)=>
   forceN liveM λliveM'=>
   forceB (Nat.beq (Nat.land s 1) 1) λnlv=>
   match readOptDeadReqs (Nat.shiftRight s 1)with
   | (dr,s')=>forceN s' λs''=>(start,gates,liveM',nlv,dr)::readLeafGo levels nv d (Nat.add start 1) cnt s''
noncomputable def readLeafBatch(levels:Array LevelTopo)(nv d start cnt s:Nat):List LeafRecV5:=
 cond (Nat.beq (Nat.land s 1) 1) (readLeafAllLive levels nv d start cnt)
  (forceN (Nat.shiftRight s 1) λs0=>readLeafGo levels nv d start cnt s0)
private lemma readLeafBatch_spec (levels:Array LevelTopo) (nv d start cnt s:Nat) :
  let l:=readLeafBatch levels nv d start cnt s
  ∃hlen:l.length=cnt,∀q (hq:q<cnt),
   let nd:=l[q]'(hlen▸hq);(nd.2.1,nd.2.2.1)=decodeNode levels nv d (start+q):=by
 have go1 c st:let l:=readLeafAllLive levels nv d st c;∃h:l.length=c,∀q (hq:q<c),
   let nd:=l[q]'(h▸hq);(nd.2.1,nd.2.2.1)=decodeNode levels nv d (st+q):=by
  induction c generalizing st with
  | zero=>exact⟨rfl,λ_ h=>by omega⟩
  | succ c ih=>
   obtain⟨h,hi⟩:=ih (st+1)
   refine⟨by simp[readLeafAllLive,forceN_eq,Nat.add_eq,h],λq hq=> ?_⟩
   cases q with
   | zero=>simp[readLeafAllLive,forceN_eq]
   | succ q'=>simpa[readLeafAllLive,forceN_eq,Nat.add_eq,show st+1+q'=st+(q'+1) by omega]using hi q' (by omega)
 have go2 c st s0:let l:=readLeafGo levels nv d st c s0;∃h:l.length=c,∀q (hq:q<c),
   let nd:=l[q]'(h▸hq);(nd.2.1,nd.2.2.1)=decodeNode levels nv d (st+q):=by
  induction c generalizing st s0 with
  | zero=>exact⟨rfl,λ_ h=>by omega⟩
  | succ c ih=>
   obtain⟨h,hi⟩:=ih (st+1) (readOptDeadReqs (Nat.shiftRight s0 1)).2
   refine⟨by simpa[readLeafGo,forceN_eq,forceB_eq,Nat.add_eq]using h,λq hq=> ?_⟩
   cases q with
   | zero=>simp[readLeafGo,forceN_eq,forceB_eq]
   | succ q'=>simpa[readLeafGo,forceN_eq,forceB_eq,Nat.add_eq,show st+1+q'=st+(q'+1) by omega]using hi q' (by omega)
 unfold readLeafBatch;cases Nat.beq (Nat.land s 1) 1
 ·simp[forceN_eq];exact go2 cnt start _
 ·exact go1 cnt start
def lanePlace(W v upper:Nat):Nat:=Nat.lor (Nat.shiftLeft upper (Nat.add W 1)) v
noncomputable def combineLanes(W:Nat){α:Type}(f:α->Nat):List α->Nat
 | []=>0
 | x::xs=>lanePlace W (f x) (combineLanes W f xs)
def unitsW(W:Nat):Nat->Nat
 | 0=>0
 | n+1=>lanePlace W 1 (unitsW W n)
def fullMarksW(W r packed:Nat):Nat:=Nat.land (Nat.shiftRight (Nat.add packed r) W) r
def extractMaskFuel(stride:Nat):Nat->Nat->Nat->Nat->Nat
 | 0,_,_,acc=>acc
 | n+1,m,bit,acc=>
  let acc':=cond (Nat.beq (Nat.land m 1) 0) acc (Nat.lor acc bit)
  extractMaskFuel stride n (Nat.shiftRight m stride) (Nat.add bit bit) acc'
noncomputable def covOfColsF{β:Type}(allW:Nat):
  List Nat->Nat->Nat->Nat->(Nat×Nat×Nat->β)->β
 | [],c1,c2,c3,k=>k (c1,c2,c3)
 | z::zs,c1,c2,c3,k=>
  forceN (Nat.xor allW z) λnz=>
  forceN (Nat.lor z c1) λnc1=>
  forceN (Nat.lor (Nat.land z (Nat.xor allW c1)) (Nat.land c2 nz)) λnc2=>
  forceN (Nat.lor (Nat.land z c2) (Nat.land c3 nz)) λnc3=>
  covOfColsF allW zs nc1 nc2 nc3 k
def covOfColsVal(allW:Nat):List Nat->Nat->Nat->Nat->Nat×Nat×Nat
 | [],c1,c2,c3=>(c1,c2,c3)
 | z::zs,c1,c2,c3=>
  let nz:=Nat.xor allW z
  covOfColsVal allW zs (Nat.lor z c1)
   (Nat.lor (Nat.land z (Nat.xor allW c1)) (Nat.land c2 nz))
   (Nat.lor (Nat.land z c2) (Nat.land c3 nz))
def takeOnePacked(c1 c2 colA:Nat):Nat:=Nat.xor c1 (Nat.land (Nat.land c1 c2) colA)
def takeTwoPacked(c1 c2 c3 colA colB:Nat):Nat:=
 Nat.xor c1 (Nat.land c1 (Nat.lor (Nat.land c2 (Nat.lor colA colB)) (Nat.land (Nat.land c3 colA) colB)))
noncomputable def decodeSampleFwd{β:Type}:
  List (Nat×Nat×Nat)->List (Nat×Nat)->(List (Nat×Nat)->β)->β
 | [],bank,k=>k bank
 | (op,a,b)::rest,bank,k=>
  let pa:=bank.getD a (0,0);let pb:=bank.getD b (0,0)
  forceN (zN op pa.1 pb.1) λz1=>forceN (zN op pa.2 pb.2) λz2=>
  decodeSampleFwd rest (bank++[(z1,z2)]) k
def decodeSampleVal:List (Nat×Nat×Nat)->List (Nat×Nat)->List (Nat×Nat)
 | [],bank=>bank
 | (op,a,b)::rest,bank=>
  let pa:=bank.getD a (0,0);let pb:=bank.getD b (0,0)
  decodeSampleVal rest (bank++[(zN op pa.1 pb.1,zN op pa.2 pb.2)])
private lemma decodeSampleFwd_eq {β:Type} (gs:List (Nat×Nat×Nat)) (bank:List (Nat×Nat)) (k:List (Nat×Nat)->β) :
  decodeSampleFwd gs bank k=k (decodeSampleVal gs bank):=by
 induction gs generalizing bank with| nil=>rfl| cons g rest ih=>rcases g with ⟨op,a,b⟩;simp[decodeSampleFwd,decodeSampleVal,forceN_eq];exact ih _
private lemma covOfColsF_eq {β:Type} (allW:Nat) (zs:List Nat) (c1 c2 c3:Nat) (k:Nat×Nat×Nat->β) :
  covOfColsF allW zs c1 c2 c3 k=k (covOfColsVal allW zs c1 c2 c3):=by
 induction zs generalizing c1 c2 c3 with| nil=>rfl| cons z zs ih=>simp[covOfColsF,covOfColsVal,forceN_eq];exact ih _ _ _
private lemma combineLanes_tb {W:Nat} {α:Type} (f:α->Nat) (xs:List α)
  (hf:∀x∈xs,f x<2^W) (k:Nat) :
  (combineLanes W f xs).testBit k =
   if h:k / (W+1)<xs.length then
    if k % (W+1)<W then(f (xs[k / (W+1)])).testBit (k % (W+1))else false
   else false:=by
 induction xs generalizing k with
 | nil=>simp[combineLanes]
 | cons x xs ih=>
  have hfx:f x<2^W:=hf x (by simp)
  have hf':∀y∈xs,f y<2^W:=λy hy=>hf y (by simp[hy])
  simp only[combineLanes,lanePlace,Nat.lor_eq,Nat.testBit_or,tb_shl,Nat.add_eq]
  by_cases hlt:k<W+1
  ·have hdiv:k / (W+1)=0:=Nat.div_eq_of_lt hlt
   have hmod:k % (W+1)=k:=Nat.mod_eq_of_lt hlt
   simp only[show ¬W+1<=k by omega,decide_false,Bool.false_and,Bool.false_or,hdiv,hmod,List.length_cons,Nat.zero_lt_succ,dite_true,List.getElem_cons_zero]
   by_cases hk:k<W
   ·simp[hk]
   ·simp[hk,testBit_eq_false_of_lt_pow hfx (Nat.le_of_not_lt hk)]
  ·have hge:W+1<=k:=Nat.le_of_not_lt hlt
   have h0:(f x).testBit k=false:=testBit_eq_false_of_lt_pow hfx (by omega)
   have hdiv:k / (W+1)=(k-(W+1)) / (W+1)+1:=by
    conv_lhs=>rw[<-Nat.sub_add_cancel hge];exact Nat.add_div_right _ (by omega)
   have hmod:k % (W+1)=(k-(W+1)) % (W+1):=by
    conv_lhs=>rw[<-Nat.sub_add_cancel hge];exact Nat.add_mod_right _ _
   simp only[hge,decide_true,Bool.true_and,h0,Bool.or_false,ih hf' (k-(W+1)),hdiv,hmod,List.length_cons]
   split_ifs with h1 h2 h3<;>first| rfl| omega
private lemma combineLanes_bin {W:Nat} {α:Type} {f g:α->Nat} {xs:List α}
  (hf:∀x∈xs,f x<2^W) (hg:∀x∈xs,g x<2^W)
  (op:Nat->Nat->Nat) (bop:Bool->Bool->Bool) (hb0:bop false false=false)
  (hop:∀a b k,(op a b).testBit k=bop (a.testBit k) (b.testBit k)) :
  op (combineLanes W f xs) (combineLanes W g xs)=combineLanes W (λx=>op (f x) (g x)) xs:=by
 have hfg:∀x∈xs,op (f x) (g x)<2^W:=λx hx=>
  lt_two_pow_of_testBit λk hk=>by rw[hop,testBit_eq_false_of_lt_pow (hf x hx) hk,testBit_eq_false_of_lt_pow (hg x hx) hk,hb0]
 apply Nat.eq_of_testBit_eq;intro k
 rw[hop,combineLanes_tb f xs hf k,combineLanes_tb g xs hg k,combineLanes_tb _ xs hfg k]
 split_ifs<;>simp[hop,hb0]
private lemma fullMarksW_lane_tb {W:Nat} (hW:0<W) {α:Type} (f:α->Nat) (xs:List α)
  (hf:∀x∈xs,f x<2^W) (q:Nat) (hq:q<xs.length) :
  (fullMarksW W (unitsW W xs.length) (combineLanes W f xs)).testBit (q*(W+1))=decide (f (xs[q]'hq)=2^W-1):=by
 have h1lt:1<2^W:=by have:=Nat.pow_le_pow_right (by decide:1<=2) hW;omega
 have hsum:∀l:List α,(∀x∈l,f x<2^W) ->
   Nat.add (combineLanes W f l) (unitsW W l.length) =
    combineLanes W (λx=>Nat.land (f x+1) (2^W-1)) l|||(combineLanes W (λx=>if f x=2^W-1 then 1 else 0) l<<<W):=λl=>by
  induction l with| nil=>exact λ_=>by simp[combineLanes,unitsW]| cons x xs ih=>
   intro hl;have hfx:=hl x (by simp);have hfx1:f x+1<2^(W+1):=by rw[Nat.pow_succ];omega
   have hlp p a (hp:p<2^(W+1)):lanePlace W p a=a*2^(W+1)+p:=by
    rw[lanePlace,Nat.lor_eq,<-add_eq_lor (Nat.eq_of_testBit_eq λk=>by rw[Nat.testBit_and,tb_shl,Nat.zero_testBit];by_cases hk:W+1<=k<;>simp[hk,testBit_eq_false_of_lt_pow hp]),shl_eq]
   simp only[List.length_cons,combineLanes,unitsW]
   rw[show Nat.add (lanePlace W (f x) (combineLanes W f xs)) (lanePlace W 1 (unitsW W xs.length))=lanePlace W (f x+1) (Nat.add (combineLanes W f xs) (unitsW W xs.length)) by
    change lanePlace W (f x) _+lanePlace W 1 _=lanePlace W (f x+1) (_+_);rw[hlp _ _ (by rw[Nat.pow_succ];omega),hlp _ _ (by rw[Nat.pow_succ];omega),hlp _ _ hfx1];ring,
    ih λy hy=>hl y (by simp[hy])]
   apply Nat.eq_of_testBit_eq;intro k;simp only[lanePlace,Nat.lor_eq,Nat.testBit_or,tb_shl,Nat.testBit_shiftLeft,Nat.add_eq]
   by_cases hlt:k<W+1
   ·simp only[show ¬W+1<=k by omega,decide_false,Bool.false_and,Bool.false_or]
    by_cases hkw:k<W;· simp[show ¬W<=k by omega,Nat.land_eq,hkw]
    rw[show k=W by omega];simp only[Nat.le_refl,decide_true,Bool.true_and,Nat.sub_self,Nat.land_eq,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.lt_irrefl,decide_false,Bool.and_false,Bool.false_or]
    by_cases hfull:f x=2^W-1;· rw[hfull,Nat.sub_add_cancel (Nat.two_pow_pos W),Nat.testBit_two_pow_self];simp
    ·simp[hfull,testBit_eq_false_of_lt_pow (show f x+1<2^W by omega) (Nat.le_refl W)]
   ·have h0c:(if f x=2^W-1 then 1 else 0).testBit (k-W)=false:=by split_ifs<;>[exact Bool.eq_false_iff.mpr (by simp[Nat.testBit_one_eq_true_iff_self_eq_zero,show k-W≠0 by omega]);simp]
    simp[show W+1<=k by omega,show W<=k by omega,testBit_eq_false_of_lt_pow hfx1 (show W+1<=k by omega),h0c,
     show(W<=k-(W+1))↔(W+1<=k-W) by omega,show k-(W+1)-W=k-W-(W+1) by omega]
 have hu_eq:unitsW W xs.length=combineLanes W (λ_=>1) xs:=by clear hq hf;induction xs with| nil=>rfl| cons _ _ ih=>simp[unitsW,combineLanes,ih]
 unfold fullMarksW;rw[Nat.land_eq,Nat.testBit_and,tb_shr,hsum xs hf,Nat.testBit_or,Nat.testBit_shiftLeft,hu_eq,
  combineLanes_tb (λ_=>1) xs (λ_ _=>h1lt),combineLanes_tb _ xs (λ_ _=>lt_two_pow_of_testBit λt ht=>by rw[Nat.land_eq,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_false (by omega),Bool.and_false]),
  combineLanes_tb _ xs (λ_ _=>by split_ifs<;>[exact h1lt;exact Nat.two_pow_pos W]),
  show(W+q*(W+1)) / (W+1)=q by rw[Nat.add_comm,Nat.mul_comm q];exact(Nat.mul_add_div (by omega) q W).trans (by rw[Nat.div_eq_of_lt (by omega),Nat.add_zero]),
  show(W+q*(W+1)) % (W+1)=W by rw[Nat.add_comm,Nat.mul_comm q,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)],
  show W+q*(W+1)-W=q*(W+1) by omega,Nat.mul_div_cancel q (by omega),Nat.mul_mod_left q (W+1)]
 simp[hq,hW,show W<=W+q*(W+1) by omega];split_ifs with h<;>simp[h]
private lemma extractMaskFuel_tb (stride n m bit acc k:Nat) (hacc:∀j≥k,acc.testBit j=false)
  (q:Nat) (hq:q<n) :
  (extractMaskFuel stride n m (2^k) acc).testBit (k+q)=m.testBit (q*stride):=by
 have hpow t:Nat.add (2^t) (2^t)=2^(t+1):=by change 2^t+2^t=_;rw[Nat.pow_succ];omega
 induction n generalizing m acc k q with
 | zero=>omega
 | succ n ih=>
  simp only[extractMaskFuel,hpow]
  have hb0:Nat.beq (Nat.land m 1) 0 = !m.testBit 0:=by rw[show Nat.land m 1=m % 2 from Nat.and_one_is_mod m,Nat.testBit_zero];rcases(show m % 2=0\/m % 2=1 by omega)with h|h<;>[simp[h];(simp[h];rfl)]
  rw[hb0];cases q with
  | zero=>
   have hgo:∀r m' a' t,k<t->(extractMaskFuel stride r m' (2^t) a').testBit k=a'.testBit k:=λr=>by
    induction r with| zero=>intros;rfl| succ _ ihr=>intro m' a' t hkt;simp only[extractMaskFuel,hpow];rw[ihr _ _ (t+1) (by omega)];cases Nat.beq (Nat.land m' 1) 0<;>simp[Nat.lor_eq,Nat.testBit_or,show t≠k by omega]
   simp only[Nat.add_zero,Nat.zero_mul];rw[hgo n _ _ (k+1) (by omega)]
   cases m.testBit 0<;>simp[hacc k (Nat.le_refl _),Nat.lor_eq,Nat.testBit_or]
  | succ q'=>
   rw[show k+(q'+1)=(k+1)+q' by omega,ih _ _ (k+1) (λj hj=>by cases m.testBit 0<;>simp[hacc j (by omega),Nat.lor_eq,Nat.testBit_or,show k≠j by omega]) q' (by omega),tb_shr];congr 1;ring
private def countBitAt (t:Nat):List Nat->Nat
 | []=>0
 | z::zs=>(if z.testBit t then 1 else 0)+countBitAt t zs
private lemma covOfColsVal_spec {W:Nat} (zs:List Nat) (hz:∀z∈zs,z<2^W) :
  let r:=covOfColsVal (Nat.sub (Nat.shiftLeft 1 W) 1) zs 0 0 0
  r.1<2^W/\r.2.1<2^W/\r.2.2<2^W /\
  ∀t < W,r.1.testBit t=decide (1<=countBitAt t zs) /\
       r.2.1.testBit t=decide (countBitAt t zs=1) /\
       r.2.2.testBit t=decide (countBitAt t zs=2):=by
 set allW:=Nat.sub (Nat.shiftLeft 1 W) 1
 have hallW t:allW.testBit t=decide (t<W):=by dsimp only[allW];rw[Nat.sub_eq,shl_one,Nat.testBit_two_pow_sub_one]
 have hltA:allW<2^W:=by dsimp only[allW];rw[Nat.sub_eq,shl_one];exact Nat.sub_lt (Nat.two_pow_pos W) (by decide)
 have hgo:∀(l:List Nat) c1 c2 c3,(∀z∈l,z<2^W)->c1<2^W->c2<2^W->c3<2^W ->
   ∀(cnt:Nat->Nat),
    (∀t < W,c1.testBit t=decide (1<=cnt t)/\c2.testBit t=decide (cnt t=1)/\c3.testBit t=decide (cnt t=2)) ->
   let r:=covOfColsVal allW l c1 c2 c3
   r.1<2^W/\r.2.1<2^W/\r.2.2<2^W /\
   ∀t < W,r.1.testBit t=decide (1<=cnt t+countBitAt t l) /\
         r.2.1.testBit t=decide (cnt t+countBitAt t l=1) /\
         r.2.2.testBit t=decide (cnt t+countBitAt t l=2):=λl=>by
  induction l with
  | nil=>intro _ _ _ _ h1 h2 h3 _ hc;simp[covOfColsVal,countBitAt];exact⟨h1,h2,h3,hc⟩
  | cons z zs ih=>
   intro c1 c2 c3 hzl h1 h2 h3 cnt hc;have hzb:=hzl z (by simp);dsimp only[covOfColsVal]
   have hres:=ih (Nat.lor z c1) (Nat.lor (Nat.land z (Nat.xor allW c1)) (Nat.land c2 (Nat.xor allW z))) (Nat.lor (Nat.land z c2) (Nat.land c3 (Nat.xor allW z))) (λy hy=>hzl y (by simp[hy])) (Nat.or_lt_two_pow hzb h1)
    (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow hltA h1)) (Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow hltA hzb)))
    (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ h2) (Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow hltA hzb)))
    (λt=>cnt t+if z.testBit t then 1 else 0) λt ht=>by
     obtain⟨a,b,c⟩:=hc t ht
     simp only[Nat.lor_eq,Nat.land_eq,Nat.xor_eq,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,hallW t,decide_eq_true ht,a,b,c]
     cases z.testBit t;· simp
     ·rcases(show cnt t=0\/cnt t=1\/cnt t>=2 by omega)with h|h|h <;>
        simp[h,show ∀k,k>=2->1<=k/\k≠0/\k≠1/\k+1≠2/\1<=k+1 by intro k hk;omega]
   exact⟨hres.1,hres.2.1,hres.2.2.1,λt ht=>by rw[countBitAt,<-Nat.add_assoc];exact hres.2.2.2 t ht⟩
 simpa using hgo zs 0 0 0 hz (Nat.two_pow_pos W) (Nat.two_pow_pos W) (Nat.two_pow_pos W) (λ_=>0) (λ_ _=>⟨by simp,by simp,by simp⟩)
private lemma countBitAt_dropAt (t k:Nat) (l:List Nat) (hk:k<l.length) :
  countBitAt t (dropAt k l)+(if(l.getD k 0).testBit t then 1 else 0)=countBitAt t l:=by
 induction l generalizing k with
 | nil=>simp at hk
 | cons _ xs ih=>cases k with| zero=>simp[dropAt,countBitAt];omega| succ k'=>simp only[dropAt,countBitAt,List.getD_cons_succ];have:=ih k' (by simp at hk;exact hk);omega
private lemma takeOne_tb {W:Nat} {zs:List Nat} (hz:∀z∈zs,z<2^W) {i:Nat} (hi:i<zs.length) (t:Nat) (ht:t<W) :
  (takeOnePacked (covOfColsVal (Nat.sub (Nat.shiftLeft 1 W) 1) zs 0 0 0).1
   (covOfColsVal (Nat.sub (Nat.shiftLeft 1 W) 1) zs 0 0 0).2.1 (zs.getD i 0)).testBit t =
   decide (1<=countBitAt t (dropAt i zs)):=by
 have hc:=(covOfColsVal_spec zs hz).2.2.2 t ht;have hd:=countBitAt_dropAt t i zs hi
 simp only[takeOnePacked,Nat.xor_eq,Nat.land_eq,Nat.testBit_xor,Nat.testBit_and,hc.1,hc.2.1]
 cases ha:(zs.getD i 0).testBit t<;>rw[ha]at hd<;>simp at hd
 ·rw[hd];simp
 ·rcases(show countBitAt t (dropAt i zs)=0\/1<=countBitAt t (dropAt i zs) by omega)with h0|h1
  ·rw[<-hd,h0];simp
  ·simp[h1,show 1<=countBitAt t zs by omega,show countBitAt t zs≠1 by omega]
private lemma takeTwo_tb {W:Nat} {zs:List Nat} (hz:∀z∈zs,z<2^W) {i j:Nat} (hij:i<j) (hj:j<zs.length) (t:Nat) (ht:t<W) :
  (takeTwoPacked (covOfColsVal (Nat.sub (Nat.shiftLeft 1 W) 1) zs 0 0 0).1
   (covOfColsVal (Nat.sub (Nat.shiftLeft 1 W) 1) zs 0 0 0).2.1
   (covOfColsVal (Nat.sub (Nat.shiftLeft 1 W) 1) zs 0 0 0).2.2 (zs.getD i 0) (zs.getD j 0)).testBit t =
   decide (1<=countBitAt t (dropAt (j-1) (dropAt i zs))):=by
 have hc:=(covOfColsVal_spec zs hz).2.2.2 t ht
 have hi:i<zs.length:=lt_trans hij hj
 have hd1:=countBitAt_dropAt t i zs hi
 have hd2:=countBitAt_dropAt t (j-1) (dropAt i zs) (by rw[dropAt_len zs i hi];omega)
 rw[dropAt_getD zs i j hij]at hd2
 have htot:countBitAt t (dropAt (j-1) (dropAt i zs))+(if(zs.getD i 0).testBit t then 1 else 0)+(if(zs.getD j 0).testBit t then 1 else 0)=countBitAt t zs:=by omega
 simp only[takeTwoPacked,Nat.xor_eq,Nat.land_eq,Nat.lor_eq,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,hc.1,hc.2.1,hc.2.2]
 set r:=countBitAt t (dropAt (j-1) (dropAt i zs))
 cases ha:(zs.getD i 0).testBit t<;>cases hb:(zs.getD j 0).testBit t<;>(rw[ha,hb]at htot;simp at htot)
 ·rw[htot];simp
 ·rcases(show r=0\/1<=r by omega)with h0|h1
  ·rw[<-htot,h0];simp
  ·simp[h1,show 1<=countBitAt t zs by omega,show countBitAt t zs≠1 by omega]
 ·rcases(show r=0\/1<=r by omega)with h0|h1
  ·rw[<-htot,h0];simp
  ·simp[h1,show 1<=countBitAt t zs by omega,show countBitAt t zs≠1 by omega]
 ·rcases(show r=0\/1<=r by omega)with h0|h1
  ·rw[<-htot,h0];simp
  ·simp[h1,show 1<=countBitAt t zs by omega,show countBitAt t zs≠1 by omega,show countBitAt t zs≠2 by omega]
noncomputable def forceSurvList{β:Type}:List (Nat×Nat)->(List (Nat×Nat)->β)->β
 | [],k=>k []
 | (mc,lm)::rest,k=>forceN mc λmc'=>forceN lm λlm'=>forceSurvList rest λr=>k ((mc',lm')::r)
private lemma forceSurvList_eq {β:Type} (l:List (Nat×Nat)) (k:List (Nat×Nat)->β):forceSurvList l k=k l:=by
 induction l generalizing k with| nil=>rfl| cons p _ ih=>rcases p with ⟨a,b⟩;simp[forceSurvList,forceN_eq];exact ih _
noncomputable def forceNatL{β:Type}:List Nat->(List Nat->β)->β
 | [],k=>k []
 | x::rest,k=>forceN x λx'=>forceNatL rest λr=>k (x'::r)
private lemma forceNatL_eq {β:Type} (l:List Nat) (k:List Nat->β):forceNatL l k=k l:=by
 induction l generalizing k with| nil=>rfl| cons _ _ ih=>simp[forceNatL,forceN_eq];exact ih _
noncomputable def forceReqs{β:Type}:List (Nat×Nat×Nat)->(List (Nat×Nat×Nat)->β)->β
 | [],k=>k []
 | (a,b,c)::rest,k=>forceN a λa'=>forceN b λb'=>forceN c λc'=>forceReqs rest λr=>k ((a',b',c')::r)
private lemma forceReqs_eq {β:Type} (l:List (Nat×Nat×Nat)) (k:List (Nat×Nat×Nat)->β):forceReqs l k=k l:=by
 induction l generalizing k with| nil=>rfl| cons p _ ih=>rcases p with ⟨a,b,c⟩;simp[forceReqs,forceN_eq];exact ih _
noncomputable def forceNodes{β:Type}:List NodeRecV5->(List NodeRecV5->β)->β
 | [],k=>k []
 | (i,g,lm,np,nl,tr,hs,dw,dl)::rest,k=>
  forceN i λi'=>forceReqs g λg'=>forceN lm λlm'=>forceB np λnp'=>forceB nl λnl'=>
  forceN tr λtr'=>forceSurvList hs λhs'=>forceSurvList dl λdl'=>
  forceNodes rest λr=>k ((i',g',lm',np',nl',tr',hs',dw,dl')::r)
private lemma forceNodes_eq {β:Type} (l:List NodeRecV5) (k:List NodeRecV5->β):forceNodes l k=k l:=by
 induction l generalizing k with
 | nil=>rfl
 | cons p _ ih=>
  rcases p with ⟨i,g,lm,np,nl,tr,hs,dw,dl⟩
  simp[forceNodes,forceN_eq,forceB_eq,forceReqs_eq,forceSurvList_eq];exact ih _
noncomputable def buildSwarBatch {β:Type} (nv W arity:Nat) (samples:Array (Nat×Nat))
  (nodes:List NodeRecV5) (k:Nat->Array (Nat×Nat)->Nat×Nat×Nat->β):β:=
 forceN (Nat.sub (Nat.shiftLeft 1 W) 1) λallW=>
 forceSurvList ((List.range nv).map λv=>samples.getD v (0,0)) λinitS=>
 let rec decAll:List NodeRecV5->(List (List (Nat×Nat)×(Nat×Nat×Nat))->β)->β
  | [],cont=>cont []
  | (_,gates,liveM,_,_,_,_,_,_)::rest,cont=>
   decodeSampleFwd gates initS λsbank=>
   forceSurvList (selectLive liveM sbank) λsws=>
   forceList (λp=>Nat.xor p.1 p.2) sws λcs=>
   covOfColsF allW cs 0 0 0 λcov=>
   decAll rest λxs=>cont ((sws,cov)::xs)
 decAll nodes λdecoded=>
 forceN (unitsW W decoded.length) λu=>
 forceN (combineLanes W (λd=>d.2.1) decoded) λpc1=>
 forceN (combineLanes W (λd=>d.2.2.1) decoded) λpc2=>
 forceN (combineLanes W (λd=>d.2.2.2) decoded) λpc3=>
 let rec packWires:Nat->List (Nat×Nat)->(Array (Nat×Nat)->β)->β
  | 0,acc,cont=>cont acc.toArray
  | i+1,acc,cont=>
   forceN (combineLanes W (λd=>(d.1.getD i (0,0)).1) decoded) λwp=>
   forceN (combineLanes W (λd=>(d.1.getD i (0,0)).2) decoded) λwn=>
   packWires i ((wp,wn)::acc) cont
 packWires arity [] λpw=>k u pw (pc1,pc2,pc3)
private noncomputable def swarLoopOp (W nLanes stride u ii a1 a2 jj b1 b2 r00 r01 r10:Nat) :
  Nat->List (Nat×Nat)->List (Nat×Nat)
 | 0,acc=>acc
 | op'+1,acc=>
  forceN (zN op' a1 b1) λz1=>forceN (zN op' a2 b2) λz2=>
  forceN (Nat.xor z1 z2) λcolZ=>
  forceN (fullMarksW W u (Nat.lor r00 colZ)) λm00=>
  forceN (fullMarksW W u (Nat.lor r01 colZ)) λm01=>
  forceN (fullMarksW W u (Nat.lor r10 colZ)) λm10=>
  let acc1:=cond (Nat.beq m00 0) acc ((encMove ii jj op' 0,extractMaskFuel stride nLanes m00 1 0)::acc)
  let acc2:=cond (Nat.beq m01 0) acc1 ((encMove ii jj op' 1,extractMaskFuel stride nLanes m01 1 0)::acc1)
  let acc3:=cond (Nat.beq m10 0) acc2 ((encMove ii jj op' 2,extractMaskFuel stride nLanes m10 1 0)::acc2)
  swarLoopOp W nLanes stride u ii a1 a2 jj b1 b2 r00 r01 r10 op' acc3
private noncomputable def swarLoopJ (W arity nLanes stride u:Nat) (pw:Array (Nat×Nat))
  (pc1 pc2 pc3 ii a1 a2 colA:Nat):Nat->List (Nat×Nat)->List (Nat×Nat)
 | 0,acc=>acc
 | j'+1,acc=>
  let jj:=Nat.sub (Nat.sub arity 1) j'
  let b:=pw.getD jj (0,0)
  forceN b.1 λb1=>forceN b.2 λb2=>forceN (Nat.xor b1 b2) λcolB=>
  forceN (takeTwoPacked pc1 pc2 pc3 colA colB) λr00=>
  forceN (takeOnePacked pc1 pc2 colA) λr01=>
  forceN (takeOnePacked pc1 pc2 colB) λr10=>
  swarLoopJ W arity nLanes stride u pw pc1 pc2 pc3 ii a1 a2 colA j'
   (swarLoopOp W nLanes stride u ii a1 a2 jj b1 b2 r00 r01 r10 4 acc)
private noncomputable def swarLoopI (W arity nLanes stride u:Nat) (pw:Array (Nat×Nat))
  (pc1 pc2 pc3:Nat):Nat->List (Nat×Nat)->List (Nat×Nat)
 | 0,acc=>acc
 | i'+1,acc=>
  let ii:=Nat.sub (Nat.sub arity 1) i'
  let a:=pw.getD ii (0,0)
  forceN a.1 λa1=>forceN a.2 λa2=>forceN (Nat.xor a1 a2) λcolA=>
  swarLoopI W arity nLanes stride u pw pc1 pc2 pc3 i'
   (swarLoopJ W arity nLanes stride u pw pc1 pc2 pc3 ii a1 a2 colA i' acc)
noncomputable def collectSwarSurv(nv W arity:Nat)(samples:Array (Nat×Nat))(nodes:List NodeRecV5):List (Nat×Nat):=
 buildSwarBatch nv W arity samples nodes λu pw pcov=>
 swarLoopI W arity nodes.length (Nat.add W 1) u pw pcov.1 pcov.2.1 pcov.2.2 arity []
private def decNodeSamp (nv W:Nat) (samples:Array (Nat×Nat)) (nd:NodeRecV5):List (Nat×Nat)×(Nat×Nat×Nat):=
 let initS:=(List.range nv).map λv=>samples.getD v (0,0)
 let sws:=selectLive nd.2.2.1 (decodeSampleVal nd.2.1 initS)
 (sws,covOfColsVal (Nat.sub (Nat.shiftLeft 1 W) 1) (sws.map λp=>Nat.xor p.1 p.2) 0 0 0)
private lemma zN_lt_pow {W op x y:Nat} (hx:x<2^W) (hy:y<2^W):zN op x y<2^W:=
 lt_two_pow_of_testBit λr hr=>by
  rw[zN_spec,testBit_eq_false_of_lt_pow hx hr,testBit_eq_false_of_lt_pow hy hr];rcases op with _|_|_|_<;>rfl
private abbrev FaithL (nv W:Nat) (s:Array (Nat×Nat)) (a:List Nat) (b:List (Nat×Nat)):=
 a.length=b.length/\∀k < a.length,faithfulSamp nv W s (listGetN a k) (b.getD k (0,0))
private lemma faithL_get {nv W:Nat} {s:Array (Nat×Nat)} {a:List Nat} {b:List (Nat×Nat)}
  (h:FaithL nv W s a b) (i:Nat):faithfulSamp nv W s (listGetN a i) (b.getD i (0,0)):=by
 by_cases hi:i<a.length
 ·exact h.2 i hi
 ·rw[listGetN_eq_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt hi),
   List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
  exact⟨Nat.two_pow_pos W,Nat.two_pow_pos W,λ_ _=>⟨by simp,by simp⟩⟩
private lemma faithL_snoc {nv W:Nat} {s:Array (Nat×Nat)} {a:List Nat} {b:List (Nat×Nat)} {x:Nat} {y:Nat×Nat}
  (h:FaithL nv W s a b) (hxy:faithfulSamp nv W s x y):FaithL nv W s (a++[x]) (b++[y]):=by
 refine⟨by simp[h.1],λk hk=> ?_⟩
 simp[List.length_append]at hk
 by_cases hlt:k<a.length
 ·rw[listGetN_append_left hlt,List.getD_eq_getElem?_getD,List.getElem?_append_left (h.1▸hlt)];exact h.2 k hlt
 ·have:k=a.length:=by omega
  subst this;rw[listGetN_eq_getD,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
   List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),show a.length-b.length=0 by omega];exact hxy
private lemma faithL_dropAt {nv W:Nat} {s:Array (Nat×Nat)}:∀{a:List Nat}{b:List (Nat×Nat)}(i:Nat),
  FaithL nv W s a b->FaithL nv W s (dropAt i a) (dropAt i b)
 | [],[],i,h=>by cases i<;>exact h
 | [],_::_,_,h=>absurd h.1 (by simp)
 | _::_,[],_,h=>absurd h.1 (by simp)
 | _::_,_::_,0,h=>⟨by simpa[dropAt]using h.1,λk hk=>by simpa[dropAt,listGetN]using h.2 (k+1) (Nat.succ_lt_succ (by simpa[dropAt]using hk))⟩
 | _::xs,_::ys,i+1,h=>by
  have hs:=faithL_dropAt (a:=xs) (b:=ys) i ⟨by simpa using h.1,λk hk=>by simpa[listGetN]using h.2 (k+1) (Nat.succ_lt_succ hk)⟩
  exact⟨by
   simp[dropAt,hs.1],λk hk=>match k with
   | 0=>by simpa[dropAt,listGetN]using h.2 0 (by simp)
   | k'+1=>by simpa[dropAt,listGetN]using hs.2 k' (by simp[dropAt]at hk;exact hk)⟩
private lemma faithL_selectLive {nv W:Nat} {s:Array (Nat×Nat)}:∀(m:Nat){a:List Nat}{b:List (Nat×Nat)},
  FaithL nv W s a b->FaithL nv W s (selectLive m a) (selectLive m b)
 | _,[],[],_=>⟨rfl,λ_ hk=>by simp[selectLive]at hk⟩
 | _,[],_::_,h=>absurd h.1 (by simp)
 | _,_::_,[],h=>absurd h.1 (by simp)
 | m,_::xs,_::ys,h=>by
  have ht:=faithL_selectLive (Nat.shiftRight m 1) (a:=xs) (b:=ys) ⟨by simpa using h.1,λk hk=>by simpa[listGetN]using h.2 (k+1) (Nat.succ_lt_succ hk)⟩
  rw[selectLive,selectLive];cases Nat.beq (Nat.land m 1) 1
  ·simp only[Bool.cond_false];exact ht
  ·simp only[Bool.cond_true]
   exact⟨by
    rw[List.length_cons,List.length_cons,ht.1],λk hk=>match k with
    | 0=>by simpa[listGetN]using h.2 0 (by simp)
    | k'+1=>by simpa[listGetN]using ht.2 k' (by simp at hk;exact hk)⟩
private lemma faithfulSamp_zN {nv W:Nat} {s:Array (Nat×Nat)} {op w1 w2:Nat} {p1 p2:Nat×Nat}
  (h1:faithfulSamp nv W s w1 p1) (h2:faithfulSamp nv W s w2 p2) :
  faithfulSamp nv W s (zN op w1 w2) (zN op p1.1 p2.1,zN op p1.2 p2.2):=
 ⟨zN_lt_pow h1.1 h2.1,zN_lt_pow h1.2.1 h2.2.1,λt ht=>
  ⟨by rw[zN_spec,zN_spec,(h1.2.2 t ht).1,(h2.2.2 t ht).1],by rw[zN_spec,zN_spec,(h1.2.2 t ht).2,(h2.2.2 t ht).2]⟩⟩
private lemma faithL_decodeBank {nv W:Nat} {s:Array (Nat×Nat)}:∀gs {b:List Nat} {sb:List (Nat×Nat)},
  FaithL nv W s b sb->FaithL nv W s (decodeBank gs b) (decodeSampleVal gs sb)
 | [],_,_,h=>h
 | (op',a,b')::rest,b,sb,h=>
  faithL_decodeBank rest (faithL_snoc h (faithfulSamp_zN (faithL_get h a) (faithL_get h b')))
private lemma combineLanes_and {W:Nat} {α:Type} {f g:α->Nat} {xs:List α}
  (hf:∀x∈xs,f x<2^W) (hg:∀x∈xs,g x<2^W) :
  Nat.land (combineLanes W f xs) (combineLanes W g xs)=combineLanes W (λx=>Nat.land (f x) (g x)) xs:=
 combineLanes_bin hf hg _ _ rfl λ_ _ _=>Nat.testBit_and ..
private lemma combineLanes_or {W:Nat} {α:Type} {f g:α->Nat} {xs:List α}
  (hf:∀x∈xs,f x<2^W) (hg:∀x∈xs,g x<2^W) :
  Nat.lor (combineLanes W f xs) (combineLanes W g xs)=combineLanes W (λx=>Nat.lor (f x) (g x)) xs:=
 combineLanes_bin hf hg _ _ rfl λ_ _ _=>Nat.testBit_or ..
private lemma combineLanes_xor {W:Nat} {α:Type} {f g:α->Nat} {xs:List α}
  (hf:∀x∈xs,f x<2^W) (hg:∀x∈xs,g x<2^W) :
  Nat.xor (combineLanes W f xs) (combineLanes W g xs)=combineLanes W (λx=>Nat.xor (f x) (g x)) xs:=
 combineLanes_bin hf hg _ _ rfl λ_ _ _=>Nat.testBit_xor ..
private lemma andL_lt {W a b:Nat} (ha:a<2^W):Nat.land a b<2^W:=by
 rw[Nat.land_eq,Nat.and_comm];exact Nat.and_lt_two_pow b ha
private lemma orL_lt {W a b:Nat} (ha:a<2^W) (hb:b<2^W):Nat.lor a b<2^W:=Nat.or_lt_two_pow ha hb
private lemma xorL_lt {W a b:Nat} (ha:a<2^W) (hb:b<2^W):Nat.xor a b<2^W:=Nat.xor_lt_two_pow ha hb
theorem collectSwarSurv_sound {mask W:Nat} (arity:Nat) {samples:Array (Nat×Nat)} {nodes:List NodeRecV5}
  (hW:0<W) (hsok:samplesOK mask W samples=true)
  (har:∀nd∈nodes,(selectLive nd.2.2.1 (decodeBank nd.2.1 (varsNv (activeVars mask).length))).length=arity)
  {q ii jj op md k:Nat} (hq:q<nodes.length) (hij:ii<jj) (hjj:jj<arity) (hop:op<4) (hmd:md<3)
  (hlive:let nd:=nodes[q]'hq;let ws:=selectLive nd.2.2.1 (decodeBank nd.2.1 (varsNv (activeVars mask).length))
      LiveNv (activeVars mask).length (faceGoalNv mask) k
       (buildChildWs 0 ws ii jj (zN op (listGetN ws ii) (listGetN ws jj)) (Nat.beq md 2) (Nat.beq md 1)).toFinset) :
  ∃lm,(encMove ii jj op md,lm)∈collectSwarSurv (activeVars mask).length W arity samples nodes/\lm.testBit q=true:=by
 let nv:=(activeVars mask).length;obtain⟨_,hs_get,_⟩:=samplesOK_sound hsok
 let dec:=nodes.map (decNodeSamp nv W samples)
 let g1 i (d:List (Nat×Nat)×Nat×Nat×Nat):=(d.1.getD i (0,0)).1
 let g2 i (d:List (Nat×Nat)×Nat×Nat×Nat):=(d.1.getD i (0,0)).2
 have hbuild {α:Type} (k0:Nat->Array (Nat×Nat)->Nat×Nat×Nat->α):buildSwarBatch nv W arity samples nodes k0=k0 (unitsW W dec.length)
   ((List.range arity).map λi=>(combineLanes W (g1 i) dec,combineLanes W (g2 i) dec)).toArray
   (combineLanes W (·.2.1) dec,combineLanes W (·.2.2.1) dec,combineLanes W (·.2.2.2) dec):=by
  unfold buildSwarBatch;simp only[forceN_eq,forceSurvList_eq]
  have hd:∀ns (c:List (List (Nat×Nat)×Nat×Nat×Nat)->α),buildSwarBatch.decAll (Nat.sub (Nat.shiftLeft 1 W) 1) ((List.range nv).map λv=>samples.getD v (0,0)) ns c=c (ns.map (decNodeSamp nv W samples)):=λns=>by
   induction ns with| nil=>exact λ_=>rfl| cons _ _ ih=>intro _;simp only[buildSwarBatch.decAll,decodeSampleFwd_eq,forceSurvList_eq,forceList_eq,covOfColsF_eq];exact ih _
  have hp:∀n acc (c:Array (Nat×Nat)->α),buildSwarBatch.packWires W dec n acc c =
    c (((List.range n).map λi=>(combineLanes W (g1 i) dec,combineLanes W (g2 i) dec))++acc).toArray:=λn=>by
   induction n with| zero=>intros;simp[buildSwarBatch.packWires]| succ _ ih=>intros;simp only[buildSwarBatch.packWires,forceN_eq];rw[show(λx=>(List.getD x.1 _ (0,0)).1)=g1 _ from rfl,show(λx=>(List.getD x.1 _ (0,0)).2)=g2 _ from rfl,ih];simp[List.range_succ,List.append_assoc]
  rw[hd,hp];simp[dec]
 have hinitF:FaithL nv W samples (varsNv nv) ((List.range nv).map λv=>samples.getD v (0,0)):=
  ⟨by
   simp[varsNv],λk hk=>by
   have hkn:k<nv:=by simpa[varsNv]using hk
   simp only[listGetN_eq_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show k<((List.range nv).map _).length by simpa using hkn),varsNv,List.getElem_map,List.getElem_range,Option.getD_some]
   exact⟨(hs_get k hkn).1,(hs_get k hkn).2,λt _=>by unfold sampleRowP sampleRowN;rw[hiC_bits (activeVars_le mask) hkn,hiC_bits (activeVars_le mask) hkn,decide_eq_true (sampleRowFrom_lt ..),decide_eq_true (sampleRowFrom_lt ..),Bool.true_and,Bool.true_and,sampleRowFrom_tb,sampleRowFrom_tb,decide_eq_true hkn,Bool.true_and];exact⟨rfl,rfl⟩⟩⟩
 have hdecF (nd:NodeRecV5):=faithL_selectLive nd.2.2.1 (faithL_decodeBank nd.2.1 hinitF)
 have hwp_lt i d (hd:d∈dec):g1 i d<2^W/\g2 i d<2^W:=by obtain⟨nd,_,rfl⟩:=List.mem_map.mp hd;have h:=faithL_get (hdecF nd) i;exact⟨h.1,h.2.1⟩
 let xorP (p:Nat×Nat):=Nat.xor p.1 p.2
 have hcs_of nd c (hc:c∈(decNodeSamp nv W samples nd).1.map xorP):c<2^W:=by
  obtain⟨p,hp,rfl⟩:=List.mem_map.mp hc;obtain⟨i,hi,rfl⟩:=List.getElem_of_mem hp
  have h:=faithL_get (hdecF nd) i;simp[decNodeSamp]at hi ⊢;simp[List.getElem?_eq_getElem hi,Option.getD_some]at h;exact Nat.xor_lt_two_pow h.1 h.2.1
 have hcov_lt d (hd:d∈dec):d.2.1<2^W/\d.2.2.1<2^W/\d.2.2.2<2^W:=by
  obtain⟨nd,_,rfl⟩:=List.mem_map.mp hd;have hc:=covOfColsVal_spec _ (hcs_of nd);exact⟨hc.1,hc.2.1,hc.2.2.1⟩
 set nd:=nodes[q]'hq;have hselQ:=hdecF nd;set ws:=selectLive nd.2.2.1 (decodeBank nd.2.1 (varsNv nv))
 set sws:=(decNodeSamp nv W samples nd).1;have hsws_len:sws.length=arity:=hselQ.1.symm.trans (har nd (List.getElem_mem hq))
 set ka:=Nat.beq md 2;set kb:=Nat.beq md 1;set sa:=sws.getD ii (0,0);set sb:=sws.getD jj (0,0)
 set sz:=(zN op sa.1 sb.1,zN op sa.2 sb.2);let sws2:=(cond kb id (dropAt (cond ka jj (jj-1)))) ((cond ka id (dropAt ii)) sws)
 have hcF:FaithL nv W samples (buildChildWs 0 ws ii jj (zN op (listGetN ws ii) (listGetN ws jj)) ka kb) (sws2++[sz]):=by
  rw[buildChildWs_eq_dropAt ws ii jj _ ka kb hij]
  have h1:FaithL nv W samples ((cond ka id (dropAt ii)) ws) ((cond ka id (dropAt ii)) sws):=by cases ka<;>[exact faithL_dropAt ii hselQ;exact hselQ]
  exact faithL_snoc (by dsimp[sws2];cases kb<;>[exact faithL_dropAt _ h1;exact h1]) (faithfulSamp_zN (faithL_get hselQ ii) (faithL_get hselQ jj))
 have hcov_all:=sample_cover_required hsok hcF.1 hcF.2 hlive
 let cs:=sws.map xorP;have hcs_lt:=hcs_of nd
 have hcs_get idx (hi:idx<arity):cs.getD idx 0=xorP (sws.getD idx (0,0)):=by simp[cs,xorP,hsws_len▸hi]
 let cov_q:=(decNodeSamp nv W samples nd).2
 let r_q:=if md=0 then takeTwoPacked cov_q.1 cov_q.2.1 cov_q.2.2 (xorP sa) (xorP sb)
      else if md=1 then takeOnePacked cov_q.1 cov_q.2.1 (xorP sa)else takeOnePacked cov_q.1 cov_q.2.1 (xorP sb)
 have hrq_full:Nat.lor r_q (xorP sz)=2^W-1:=Nat.eq_of_testBit_eq λt=>by
  rw[Nat.lor_eq,Nat.testBit_or,Nat.testBit_two_pow_sub_one];by_cases ht:t<W
  ·simp[ht,decide_true]
   have hco:∀ps,(colsOr ps).testBit t=decide (1<=countBitAt t (ps.map xorP)):=λps=>by
    induction ps with| nil=>simp[colsOr,countBitAt]| cons p _ ih=>simp only[colsOr,List.map_cons,countBitAt,Nat.lor_eq,Nat.testBit_or,ih,xorP];cases(Nat.xor p.1 p.2).testBit t<;>simp
   have hmd':∀k (l:List (Nat×Nat)),(dropAt k l).map xorP=dropAt k (l.map xorP):=λk l=>by
    induction l generalizing k with| nil=>simp[dropAt]| cons _ _ ih=>cases k<;>simp[dropAt,ih]
   have hca:∀(l:List Nat) x,countBitAt t (l++[x])=countBitAt t l+if x.testBit t then 1 else 0:=λl x=>by
    induction l with| nil=>simp[countBitAt]| cons _ _ ih=>simp[countBitAt,ih];omega
   have hct:=congrArg (·.testBit t) hcov_all
   rw[Nat.sub_eq,shl_one,Nat.testBit_two_pow_sub_one,decide_eq_true ht,hco,List.map_append,List.map_singleton,hca]at hct
   have hcl:(sws.map xorP).length=arity:=by rw[List.length_map,hsws_len]
   have hrb:r_q.testBit t=decide (1<=countBitAt t (sws2.map xorP)):=by
    rcases(show md=0\/md=1\/md=2 by omega)with rfl|rfl|rfl
    ·change (takeTwoPacked ..).testBit t=decide (1<=countBitAt t ((dropAt (jj-1) (dropAt ii sws)).map xorP))
     rw[hmd',hmd',<-hcs_get ii (lt_trans hij hjj),<-hcs_get jj hjj];exact takeTwo_tb hcs_lt hij (hcl.symm▸hjj) t ht
    ·change (takeOnePacked ..).testBit t=decide (1<=countBitAt t ((dropAt ii sws).map xorP))
     rw[hmd',<-hcs_get ii (lt_trans hij hjj)];exact takeOne_tb hcs_lt (hcl.symm▸lt_trans hij hjj) t ht
    ·change (takeOnePacked ..).testBit t=decide (1<=countBitAt t ((dropAt jj sws).map xorP))
     rw[hmd',<-hcs_get jj hjj];exact takeOne_tb hcs_lt (hcl.symm▸hjj) t ht
   rw[hrb];cases hcz:(xorP sz).testBit t;rw[hcz]at hct;simpa using hct;simp
  ·simp only[ht,decide_false];have hmq:=List.mem_map_of_mem (f:=decNodeSamp nv W samples) (List.getElem_mem hq)
   have hcz0:=testBit_eq_false_of_lt_pow (xorL_lt (@zN_lt_pow _ op _ _ (hwp_lt ii _ hmq).1 (hwp_lt jj _ hmq).1) (@zN_lt_pow _ op _ _ (hwp_lt ii _ hmq).2 (hwp_lt jj _ hmq).2)) (Nat.le_of_not_lt ht)
   have hc10:=testBit_eq_false_of_lt_pow (by simpa[cov_q,decNodeSamp]using (hcov_lt _ hmq).1:cov_q.1<2^W) (Nat.le_of_not_lt ht)
   rw[show r_q.testBit t=false by dsimp[r_q];split_ifs<;>simp[takeTwoPacked,takeOnePacked,Nat.xor_eq,Nat.land_eq,Nat.testBit_xor,Nat.testBit_and,hc10],hcz0];rfl
 unfold collectSwarSurv;rw[hbuild];set u:=unitsW W dec.length
 set pc1:=combineLanes W (·.2.1) dec;set pc2:=combineLanes W (·.2.2.1) dec;set pc3:=combineLanes W (·.2.2.2) dec
 set pw:=((List.range arity).map λi=>(combineLanes W (g1 i) dec,combineLanes W (g2 i) dec)).toArray
 let a1:=combineLanes W (g1 ii) dec;let a2:=combineLanes W (g2 ii) dec
 let b1:=combineLanes W (g1 jj) dec;let b2:=combineLanes W (g2 jj) dec
 let r00:=takeTwoPacked pc1 pc2 pc3 (Nat.xor a1 a2) (Nat.xor b1 b2)
 let r01:=takeOnePacked pc1 pc2 (Nat.xor a1 a2);let r10:=takeOnePacked pc1 pc2 (Nat.xor b1 b2)
 let rSel:=if md=0 then r00 else if md=1 then r01 else r10
 let colZ:=Nat.xor (zN op a1 b1) (zN op a2 b2);let mT:=fullMarksW W u (Nat.lor rSel colZ)
 have hmT_bit:mT.testBit (q*(W+1))=true:=by
  have h1 d hd:=(hcov_lt d hd).1;have h2 d hd:=(hcov_lt d hd).2.1;have h3 d hd:=(hcov_lt d hd).2.2
  have ha1 d hd:=(hwp_lt ii d hd).1;have ha2 d hd:=(hwp_lt ii d hd).2;have hb1 d hd:=(hwp_lt jj d hd).1;have hb2 d hd:=(hwp_lt jj d hd).2
  have hca d hd:=xorL_lt (ha1 d hd) (ha2 d hd);have hcb d hd:=xorL_lt (hb1 d hd) (hb2 d hd)
  have hbz:binBool op false false=false:=by rcases op with _|_|_|_<;>rfl
  have hcolZ:colZ=combineLanes W (λd=>Nat.xor (zN op (g1 ii d) (g1 jj d)) (zN op (g2 ii d) (g2 jj d))) dec:=by
   dsimp[colZ];rw[combineLanes_bin ha1 hb1 _ _ hbz λ_ _ _=>zN_spec ..,combineLanes_bin ha2 hb2 _ _ hbz λ_ _ _=>zN_spec ..]
   exact combineLanes_xor (λd hd=>zN_lt_pow (ha1 d hd) (hb1 d hd)) (λd hd=>zN_lt_pow (ha2 d hd) (hb2 d hd))
  have hcz_lt d hd:=xorL_lt (@zN_lt_pow _ op _ _ (ha1 d hd) (hb1 d hd)) (@zN_lt_pow _ op _ _ (ha2 d hd) (hb2 d hd))
  have ht1 i:takeOnePacked pc1 pc2 (Nat.xor (combineLanes W (g1 i) dec) (combineLanes W (g2 i) dec)) =
    combineLanes W (λd=>takeOnePacked d.2.1 d.2.2.1 (Nat.xor (g1 i d) (g2 i d))) dec:=by
   rw[combineLanes_xor (λd hd=>(hwp_lt i d hd).1) (λd hd=>(hwp_lt i d hd).2)]
   unfold takeOnePacked;rw[combineLanes_and h1 h2,combineLanes_and (λd hd=>andL_lt (h1 d hd)) λd hd=>xorL_lt (hwp_lt i d hd).1 (hwp_lt i d hd).2,combineLanes_xor h1 λd hd=>andL_lt (andL_lt (h1 d hd))]
  have hr_comb:∃rf:_->Nat,(∀d∈dec,rf d<2^W)/\rSel=combineLanes W rf dec/\rf (dec[q]'(by simp[dec,hq]))=r_q:=by
   rcases(show md=0\/md=1\/md=2 by omega)with rfl|rfl|rfl
   ·refine⟨λd=>takeTwoPacked d.2.1 d.2.2.1 d.2.2.2 (Nat.xor (g1 ii d) (g2 ii d)) (Nat.xor (g1 jj d) (g2 jj d)),λd hd=>xorL_lt (h1 d hd) (andL_lt (h1 d hd)),?_,by simp[dec,r_q,cov_q,sa,sb,sws,nd,g1,g2,xorP]⟩
    simp only[rSel,r00,ite_true,pc1,pc2,pc3,a1,a2,b1,b2];rw[combineLanes_xor ha1 ha2,combineLanes_xor hb1 hb2];unfold takeTwoPacked
    rw[combineLanes_or hca hcb,combineLanes_and h2 (λd hd=>orL_lt (hca d hd) (hcb d hd)),combineLanes_and h3 hca,combineLanes_and (λd hd=>andL_lt (h3 d hd)) hcb,
     combineLanes_or (λd hd=>andL_lt (h2 d hd)) (λd hd=>andL_lt (andL_lt (h3 d hd))),
     combineLanes_and h1 (λd hd=>orL_lt (andL_lt (h2 d hd)) (andL_lt (andL_lt (h3 d hd)))),combineLanes_xor h1 λd hd=>andL_lt (h1 d hd)]
   ·exact⟨_,λd hd=>xorL_lt (h1 d hd) (andL_lt (andL_lt (h1 d hd))),by simp[rSel,r01,show(1:Nat)≠0 by decide,ite_false,ite_true,a1,a2];exact ht1 ii,by simp[dec,r_q,cov_q,sa,sws,nd,g1,g2,xorP,takeOnePacked]⟩
   ·exact⟨_,λd hd=>xorL_lt (h1 d hd) (andL_lt (andL_lt (h1 d hd))),by simp[rSel,r10,show(2:Nat)≠0 by decide,show(2:Nat)≠1 by decide,ite_false,b1,b2];exact ht1 jj,by simp[dec,r_q,cov_q,sb,sws,nd,g1,g2,xorP,takeOnePacked]⟩
  obtain⟨rf,hrf_lt,hr_eq,hrq_eq⟩:=hr_comb;simp only[mT,hr_eq,hcolZ,combineLanes_or hrf_lt hcz_lt]
  rw[show u=unitsW W dec.length from rfl,fullMarksW_lane_tb hW _ dec (λd hd=>orL_lt (hrf_lt d hd) (hcz_lt d hd)) q (by simp[dec,hq]),hrq_eq,show(dec[q]'(by simp[dec,hq]))=decNodeSamp nv W samples nd by simp[dec,nd]]
  exact decide_eq_true hrq_full
 have hmT_ne0:Nat.beq mT 0=false:=beq_f λh0=>by rw[h0,Nat.zero_testBit]at hmT_bit;cases hmT_bit
 let eOut:=(encMove ii jj op md,extractMaskFuel (Nat.add W 1) nodes.length mT 1 0)
 let LOp:=swarLoopOp W nodes.length (Nat.add W 1) u
 let LJ:=swarLoopJ W arity nodes.length (Nat.add W 1) u pw pc1 pc2 pc3
 let LI:=swarLoopI W arity nodes.length (Nat.add W 1) u pw pc1 pc2 pc3
 have hOpM {i0 a1' a2' j0 b1' b2' r00' r01' r10'}:∀n acc x,x∈acc->x∈LOp i0 a1' a2' j0 b1' b2' r00' r01' r10' n acc:=λn=>by
  induction n with| zero=>exact λ_ _ h=>h| succ _ ih=>intro _ _ hx;simp only[LOp,swarLoopOp,forceN_eq];exact ih _ _ (by cases Nat.beq (fullMarksW W u _) 0<;>cases Nat.beq (fullMarksW W u _) 0<;>cases Nat.beq (fullMarksW W u _) 0<;>simp[hx])
 have hJM {i0 a1' a2' cA}:∀n acc x,x∈acc->x∈LJ i0 a1' a2' cA n acc:=λn=>by
  induction n with| zero=>exact λ_ _ h=>h| succ _ ih=>intro _ _ hx;simp[LJ,swarLoopJ,forceN_eq];exact ih _ _ (hOpM 4 _ _ hx)
 have hIM:∀n acc x,x∈acc->x∈LI n acc:=λn=>by
  induction n with| zero=>exact λ_ _ h=>h| succ _ ih=>intro _ _ hx;simp[LI,swarLoopI,forceN_eq];exact ih _ _ (hJM _ _ _ hx)
 have hOpMem:∀n,op<n->∀acc,eOut∈LOp ii a1 a2 jj b1 b2 r00 r01 r10 n acc:=λn=>by
  induction n with| zero=>intro h;omega| succ op' ih=>
   intro h acc;simp only[LOp,swarLoopOp,forceN_eq];if e:op=op' then subst e;apply hOpM;rcases(show md=0\/md=1\/md=2 by omega)with rfl|rfl|rfl<;>(simp only[eOut,mT,rSel,show(1:Nat)≠0 by decide,show(2:Nat)≠0 by decide,show(2:Nat)≠1 by decide,ite_true,ite_false]at hmT_ne0 ⊢;dsimp[colZ]at hmT_ne0 ⊢;rw[hmT_ne0,Bool.cond_false])<;>(try cases Nat.beq (fullMarksW W u (Nat.lor r01 colZ)) 0)<;>(try cases Nat.beq (fullMarksW W u (Nat.lor r10 colZ)) 0)<;>simp else exact ih (by omega) _
 have hstepJ:∀n,arity-1-jj<n->∀acc,eOut∈LJ ii a1 a2 (Nat.xor a1 a2) n acc:=λn=>by
  induction n with| zero=>intro h;omega| succ j' ih=>
   intro h acc;simp only[LJ,swarLoopJ,forceN_eq];by_cases e:arity-1-jj=j';swap;exact ih (by omega) _
   rw[show Nat.sub (Nat.sub arity 1) j'=jj by simp[Nat.sub_eq];omega,show pw.getD jj (0,0)=(b1,b2) by simp[pw,Array.getD,hjj,b1,b2]]
   exact hJM j' _ _ (hOpMem 4 hop acc)
 have hstepI:∀n,arity-1-ii<n->∀acc,eOut∈LI n acc:=λn=>by
  induction n with| zero=>intro h;omega| succ i' ih=>
   intro h acc;simp only[LI,swarLoopI,forceN_eq];by_cases e:arity-1-ii=i';swap;exact ih (by omega) _
   rw[show Nat.sub (Nat.sub arity 1) i'=ii by simp[Nat.sub_eq];omega,show pw.getD ii (0,0)=(a1,a2) by simp[pw,Array.getD,lt_trans hij hjj,a1,a2]]
   exact hIM i' _ _ (hstepJ i' (by omega) acc)
 exact⟨_,hstepI arity (by omega) [],by simpa using (extractMaskFuel_tb (Nat.add W 1) nodes.length mT 0 0 0 (λ_ _=>Nat.zero_testBit _) q hq).trans hmT_bit⟩
structure FaceData where
 mask:Nat
 cap:Nat
 W:Nat
 samples:Array (Nat×Nat)
 cols:Array (Nat×Nat×Nat)
 autos:Array (List Nat)
 levels:Array LevelTopo
 loArr:Array Nat
 hiArr:Array Nat
 efArr:Array Nat
 aBits:Nat
noncomputable def graphValidV5(fd:FaceData)(colWords:Array Nat)(prior:List (Nat×Nat)):Bool:=
 let nv:=(activeVars fd.mask).length
 let priorFn:=boundsBefore prior
 and (Nat.ble 1 fd.W)
  (and (samplesOK fd.mask fd.W fd.samples)
   (and (Nat.ble 1 fd.autos.size)
    (and (fd.autos.getD 0 []==[])
     (and (allRange fd.autos.size λi=>autoSwapNvOK fd.mask (fd.autos.getD i []))
      (and (Nat.beq fd.loArr.size nv)
       (and (allRange nv λu=>Nat.beq (fd.loArr.getD u 0) (loC nv u))
        (and (Nat.beq fd.hiArr.size nv)
         (and (allRange nv λu=>Nat.beq (fd.hiArr.getD u 0) (hiC nv u))
          (and (Nat.beq fd.efArr.size nv)
           (and (allRange nv λu=>Nat.beq (fd.efArr.getD u 0) (efCNv fd.mask u))
            (and (Nat.beq fd.cols.size colWords.size)
             (and (Nat.beq (fd.levels.getD 0 (0,0,λ_=>0)).1 1)
              (forceSig (graphGoal fd.mask) λT=>
               allRange colWords.size λi=>
                let w:=colWords.getD i 0
                let c:=fd.cols.getD i (0,0,0)
                let u:=unpackColNv w
                and (colCheckNvWith fd.mask T w priorFn)
                 (and (Nat.beq c.1 u.1)
                  (and (Nat.beq c.2.1 u.2.1) (Nat.beq c.2.2 u.2.2))))))))))))))))
structure FaceValid (fd:FaceData):Prop where
 wPos:0<fd.W
 sampsOk:samplesOK fd.mask fd.W fd.samples=true
 autosOk:∀aIdx:Nat,autoSwapNvOK fd.mask (fd.autos.getD aIdx [])=true
 hiOk:∀u < (activeVars fd.mask).length,fd.hiArr.getD u 0=hiC (activeVars fd.mask).length u
 efOk:∀u < (activeVars fd.mask).length,fd.efArr.getD u 0=efCNv fd.mask u
 colsOk:ColsSound (activeVars fd.mask).length (faceGoalNv fd.mask) fd.cols
 rootCount:(fd.levels.getD 0 (0,0,λ_=>0)).1=1
theorem graphValidV5_sound {fd:FaceData} {colWords:Array Nat} {prior:List (Nat×Nat)}
  (hprior:Known prior) (hok:graphValidV5 fd colWords prior=true):FaceValid fd:=by
 unfold graphValidV5 at hok
 simp only[Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,beq_iff_eq,forceSig_eq]at hok
 obtain⟨hW,hsamp,haSz,ha0,haAll,_,_,_,hhiAll,_,hefAll,hcolSz,hrootC,hcolAll⟩:=hok
 refine⟨hW,hsamp,λaIdx=> ?_,λu hu=>Nat.beq_eq.mp (allRange_sound hhiAll u hu),
  λu hu=>Nat.beq_eq.mp (allRange_sound hefAll u hu),λci hci=> ?_,hrootC⟩
 ·by_cases hlt:aIdx<fd.autos.size
  ·exact allRange_sound haAll aIdx hlt
  ·rw[show fd.autos.getD aIdx []=[] by simp[Array.getD,hlt],<-ha0];exact allRange_sound haAll 0 (by omega)
 ·have hlt:ci<colWords.size:=by omega
  have hc:=allRange_sound hcolAll ci hlt
  simp only[Bool.and_eq_true,Nat.beq_eq]at hc
  obtain⟨hchk,h1,h2,h3⟩:=hc
  have hget:fd.cols.getD ci (0,0,0)=fd.cols[ci]'hci:=by simp[Array.getD,hci]
  rw[hget]at h1 h2 h3
  rw[h1,h2,h3];exact colValidNv_of_colCheckWith (before_sound prior hprior) hchk
noncomputable def xorAll(ws:List Nat):Nat:=
 @List.rec Nat (λ_=>Nat) 0 (λw _ ih=>Nat.xor w ih) ws
private noncomputable def precomputeDedupGo {β:Type} (levels:Array LevelTopo) (autos:Array (List Nat))
  (initW:List Nat) (hiB:B16 Nat) (nv d1 nextNum:Nat) (dlinks:List (Nat×Nat))
  (acc:List (Nat×List Nat)) (k:List (Nat×List Nat)->β):β:=
 @List.rec (Nat×Nat) (λ_=>List (Nat×List Nat)->β) (λa=>k a)
  (λp _ ih a=>
   cond (Nat.ble (Nat.add p.1 1) nextNum)
    (match decodeNode levels nv d1 p.1 with
     | (tg,tl)=>forceN tl λtl'=>
      fastStateN nv initW hiB tg tl' (autos.getD p.2 []) λrws=>
      forceN (Nat.mod (xorAll rws) 4294967291) λh=>ih ((h,rws)::a))
    (ih a))
  dlinks acc
noncomputable def precomputeDedup {β:Type} (levels:Array LevelTopo) (autos:Array (List Nat))
  (initW:List Nat) (hiB:B16 Nat) (nv d1 nextNum:Nat) (dlinks:List (Nat×Nat))
  (k:List (Nat×List Nat)->β):β:=
 precomputeDedupGo levels autos initW hiB nv d1 nextNum dlinks [] k
private noncomputable def checkDedupPreGo (cH ii jj z:Nat) (ka kb:Bool)
  (ws:List Nat) (preDedup:List (Nat×List Nat)):Bool:=
 @List.rec (Nat×List Nat) (λ_=>Bool) false
  (λp _ ih=>
   cond (Nat.beq cH p.1)
    (forceNatL (buildChildWs 0 ws ii jj z ka kb) λcws=>cond (sameWordsN cws p.2) true ih)
    ih)
  preDedup
noncomputable def checkDedupPre (wsXor ii jj wi wj z:Nat) (ka kb:Bool)
  (ws:List Nat) (preDedup:List (Nat×List Nat)):Bool:=
 match preDedup with
 | []=>false
 | _::_=>
  let cXor0:=Nat.xor wsXor z
  let cXor1:=cond ka cXor0 (Nat.xor cXor0 wi)
  let cXor:=cond kb cXor1 (Nat.xor cXor1 wj)
  forceN (Nat.mod cXor 4294967291) λcH=>checkDedupPreGo cH ii jj z ka kb ws preDedup
noncomputable def checkChild01Fast (ar Cpar maskN allV wsXor:Nat)
  (ws:List Nat) (qps:List QS01D) (qnoZ:QNoZFast)
  (needPord:Bool) (cadj:Nat) (ri:ReqIdx)
  (tMoves:List Nat) (preDedup:List (Nat×List Nat)) (mc:Nat):Bool:=
 cond (anyEq mc tMoves) true
  (let ii:=Nat.land mc 15
   let jj:=Nat.land (Nat.shiftRight mc 4) 15
   let op:=Nat.land (Nat.shiftRight mc 8) 3
   let md:=Nat.land (Nat.shiftRight mc 10) 3
   let ka:=Nat.beq md 2;let kb:=Nat.beq md 1
   cond (and (Nat.ble Cpar 1) (not (Nat.beq md 0))) true
    (cond (and needPord (and (Nat.beq md 0) (bitTest (getCadj cadj ii) jj))) true
     (forceN (Nat.shiftLeft 1 ii) λbitI=>
      forceN (Nat.shiftLeft 1 jj) λbitJ=>
      forceN (Nat.lor bitI bitJ) λbitIJ=>
      cond (checkNoZFast ii jj bitIJ ka kb qnoZ) true
       (let wi:=listGetN ws ii;let wj:=listGetN ws jj
        forceN (zN op wi wj) λz=>
        cond (or (Nat.beq z 0) (Nat.beq z maskN)) true
         (cond (anyEq z ws) true
          (forceN (keepMaskOf allV bitI bitJ ka kb) λkeepM=>
           mkDet z λzD=>
           cond (checkWithZListD2 zD bitI bitJ keepM ka kb qps) true
            (let pordLazy:=
              cond needPord
               (cond (Nat.beq md 0)
                (not (canMergePI ar Cpar cadj ri allV ii jj))
                (cond (Nat.ble 2 Cpar)
                 (not (canSolvePI ar (Nat.sub Cpar 1) cadj ri (Nat.xor allV (cond ka bitI bitJ))))
                 false))
               false
             cond pordLazy true
              (checkDedupPre wsXor ii jj wi wj z ka kb ws preDedup))))))))
private noncomputable def checkAll11LoopOpF (wsXor ii jj wi wj maskN:Nat)
  (ws:List Nat) (q11:List QS11) (tMoves:List Nat) (preDedup:List (Nat×List Nat)) (n:Nat):Bool:=
 @Nat.rec (λ_=>Bool) true
  (λop' ih=>
   let ok:=
    cond (anyEq (encMove ii jj op' 3) tMoves) true
     (forceN (zN op' wi wj) λz=>
      cond (or (Nat.beq z 0) (Nat.beq z maskN)) true
       (cond (anyEq z ws) true
        (mkDet z λzD=>
         cond (fastCost11ListD2 zD q11) true
          (checkDedupPre wsXor ii jj wi wj z true true ws preDedup))))
   cond ok ih false)
  n
private noncomputable def checkAll11LoopJF (fOp:Nat->Nat->Nat->Nat->Bool)
  (ar Cpar allV k11:Nat) (needPord:Bool) (cadj:Nat) (ri:ReqIdx)
  (i bitI wi j0 bitJ0:Nat) (lJ:List Nat):Bool:=
 @List.rec Nat (λ_=>Nat->Nat->Bool) (λ_ _=>true)
  (λwj _ ih j bitJ=>
   let skip:=or (not (Nat.beq (Nat.land k11 bitJ) 0))
    (and needPord (not (canSolvePI ar (Nat.sub Cpar 2) cadj ri (Nat.xor (Nat.xor allV bitI) bitJ))))
   cond skip (ih (Nat.add j 1) (Nat.add bitJ bitJ))
    (cond (fOp i j wi wj) (ih (Nat.add j 1) (Nat.add bitJ bitJ)) false))
  lJ j0 bitJ0
private noncomputable def checkAll11LoopIF (fOp:Nat->Nat->Nat->Nat->Bool)
  (ar Cpar allV k11:Nat) (needPord:Bool) (cadj:Nat) (ri:ReqIdx)
  (i0 bitI0:Nat) (lI:List Nat):Bool:=
 @List.rec Nat (λ_=>Nat->Nat->Bool) (λ_ _=>true)
  (λwi restI ih i bitI=>
   cond (not (Nat.beq (Nat.land k11 bitI) 0)) (ih (Nat.add i 1) (Nat.add bitI bitI))
    (cond (checkAll11LoopJF fOp ar Cpar allV k11 needPord cadj ri i bitI wi (Nat.add i 1) (Nat.add bitI bitI) restI)
     (ih (Nat.add i 1) (Nat.add bitI bitI)) false))
  lI i0 bitI0
noncomputable def checkAll11Fast (ar Cpar maskN allV wsXor:Nat)
  (ws:List Nat) (q11:List QS11) (k11:Nat) (needPord:Bool) (cadj:Nat) (ri:ReqIdx)
  (tMoves:List Nat) (preDedup:List (Nat×List Nat)):Bool:=
 cond (or (Nat.ble Cpar 2) (Nat.beq k11 allV)) true
  (checkAll11LoopIF (λi j wi wj=>checkAll11LoopOpF wsXor i j wi wj maskN ws q11 tMoves preDedup 4)
   ar Cpar allV k11 needPord cadj ri 0 1 ws)
noncomputable def checkSurvListFast(f:Nat->Bool)(laneBit:Nat)(surv:List (Nat×Nat)):Bool:=
 @List.rec (Nat×Nat) (λ_=>Bool) true
  (λp _ ih=>cond (Nat.beq (Nat.land p.2 laneBit) 0) ih (cond (f p.1) ih false))
  surv
noncomputable def verifyOneNodeBody (fd:FaceData) (nv d1 nextNum maskN kChild ar Cpar allV fullM:Nat)
  (initW:List Nat) (hiB loDB hiDB:B16 Nat) (prepped:List ColPrepD)
  (treeEdges:List (Nat×Nat)) (idx tier liveM:Nat) (gates:List (Nat×Nat×Nat))
  (hsExp dlinks:List (Nat×Nat)) (bank ws:List Nat)
  (needPord:Bool) (cadj:Nat) (ri:ReqIdx)
  (laneBit:Nat) (surv:List (Nat×Nat)):Bool:=
 forceNatL (filterLaneMoves idx treeEdges) λtMoves=>
 forceN (autoCount tier) λac=>
 detList bank λbankD=>
 forceNatL (selectLive liveM bankD) λwsD=>
 buildExpHintsDGo loDB hiDB fd.cols nv kChild allV gates bankD wsD hsExp [] emptyQNoZ [] 0 λq0 qn0 q10 k0=>
 scanAutoTierD nv kChild allV fullM ac gates bankD wsD prepped q0 qn0 q10 k0 λqps qnoZ q11 k11=>
 forceN (match dlinks with| []=>0| _::_=>xorAll ws) λwsXor=>
 precomputeDedup fd.levels fd.autos initW hiB nv d1 nextNum dlinks λpreDedup=>
 cond (checkAll11Fast ar Cpar maskN allV wsXor ws q11 k11 needPord cadj ri tMoves preDedup)
  (checkSurvListFast (checkChild01Fast ar Cpar maskN allV wsXor ws qps qnoZ needPord cadj ri tMoves preDedup) laneBit surv)
  false
noncomputable def verifyOneNodeFast (fd:FaceData) (nv d1 nextNum maskN kChild ar Cpar allV fullM:Nat)
  (initW:List Nat) (hiB efB loSB hiSB loDB hiDB:B16 Nat) (prepped:List ColPrepD)
  (treeEdges:List (Nat×Nat)) (nd:NodeRecV5) (laneBit:Nat) (surv:List (Nat×Nat)):Bool:=
 let(idx,gates,liveM,needP,needLive,tier,hsExp,deadWits,dlinks):=nd
 decodeBankFwd gates initW λbank=>
 splitLiveCPS nv liveM bank λinps gts ws=>
 cond (and (Nat.beq ws.length ar) (nodupN ws))
  (cond (or (Nat.beq ar 0) (Nat.beq Cpar 0)) true
   (let runBody np cadj ri:=
     verifyOneNodeBody fd nv d1 nextNum maskN kChild ar Cpar allV fullM initW hiB loDB hiDB prepped treeEdges
       idx tier liveM gates hsExp dlinks bank ws np cadj ri laneBit surv
    cond (and needP (and (Nat.ble Cpar 4) (Nat.ble ar 16)))
     (buildCoordsRaw nv liveM (λu=>b16Get efB u) gts λok caList deadUs=>
      cond (not ok) true
        (zipICWS caList ws 1 λicw=>
         forceN (buildCadjS icw 3) λcadj=>
         let dReqs:=verifyReqWits nv liveM ar inps caList ws deadUs deadWits
         forceReqs (cond needLive (buildLiveReqsGo loSB hiSB nv cadj inps icw ar 5 dReqs) dReqs) λreqs=>
         mkReqIdxC reqs λri=>runBody true cadj ri))
     (runBody false 0 emptyReqIdx)))
  false
noncomputable def verifyAllLanesPhase2F(f:NodeRecV5->Nat->Bool)(laneBit0:Nat)(nodes:List NodeRecV5):Bool:=
 @List.rec NodeRecV5 (λ_=>Nat->Bool) (λ_=>true)
  (λnd _ ih lb=>cond (f nd lb) (ih (Nat.add lb lb)) false)
  nodes laneBit0
noncomputable def verifyBatchV5Fast (fd:FaceData) (nv:Nat) (initW:List Nat)
  (hiB efB loSB hiSB loDB hiDB:B16 Nat) (prepped:List ColPrepD)
  (d ar start cnt colBits cBits auxStream:Nat):Bool:=
 cond (and (Nat.ble (Nat.add d 1) fd.cap) (and (Nat.ble 2 ar) (Nat.ble ar 16)))
  (let kRem:=Nat.sub fd.cap d;let kChild:=Nat.sub kRem 1
   let Cpar:=Nat.sub (Nat.add kRem 2) ar;let maskN:=maskC nv
   let allV:=Nat.sub (Nat.shiftLeft 1 ar) 1;let fullM:=Nat.sub (Nat.shiftLeft 1 d) 1;let d1:=Nat.add d 1
   let nextTopo:=fd.levels.getD d1 (0,0,λ_=>0)
   match readBatchTreeRanges nextTopo start (Nat.add start cnt) cBits auxStream with
   | (treeEdges,s1)=>
    forceSurvList treeEdges λtreeEdges'=>
    forceN s1 λs1'=>
    forceNodes (readNonLeafBatch fd.levels nv d start colBits cBits fd.aBits cnt s1') λnodes=>
    forceSurvList (collectSwarSurv nv fd.W ar fd.samples nodes) λsurv=>
    verifyAllLanesPhase2F
     (λnd lb=>verifyOneNodeFast fd nv d1 nextTopo.1 maskN kChild ar Cpar allV fullM initW hiB efB loSB hiSB loDB hiDB prepped treeEdges' nd lb surv)
     1 nodes)
  false
noncomputable def verifyOneLeafFast (nv ar Cleaf allV:Nat) (initW:List Nat)
  (efB loSB hiSB:B16 Nat) (nd:LeafRecV5):Bool:=
 let(_,gates,liveM,needLive,deadWits):=nd
 decodeBankFwd gates initW λbank=>
 splitLiveCPS nv liveM bank λinps gts ws=>
 cond (and (Nat.beq ws.length ar) (nodupN ws))
  (cond (or (Nat.beq ar 0) (Nat.beq Cleaf 0)) true
   (cond (and (Nat.ble Cleaf 4) (Nat.ble ar 16))
    (buildCoordsRaw nv liveM (λu=>b16Get efB u) gts λok caList deadUs=>
     cond (not ok) true
      (zipICWS caList ws 1 λicw=>
       forceN (buildCadjS icw 3) λcadj=>
       let dReqs:=verifyReqWits nv liveM ar inps caList ws deadUs deadWits
       forceReqs (cond needLive (buildLiveReqsGo loSB hiSB nv cadj inps icw ar 5 dReqs) dReqs) λreqs=>
       mkReqIdxC reqs λri=>not (canSolvePI ar Cleaf cadj ri allV)))
    false))
  false
noncomputable def verifyLeafBatchFast (fd:FaceData) (nv:Nat) (initW:List Nat)
  (efB loSB hiSB:B16 Nat) (d ar start cnt auxStream:Nat):Bool:=
 let kRem:=Nat.sub fd.cap d;let Cleaf:=Nat.sub (Nat.add kRem 2) ar
 let allV:=Nat.sub (Nat.shiftLeft 1 ar) 1
 allListRec (verifyOneLeafFast nv ar Cleaf allV initW efB loSB hiSB)
  (readLeafBatch fd.levels nv d start cnt auxStream)
def batchAr(hdr:Nat):Nat:=Nat.add (Nat.land hdr 15) 1
def batchStart(hdr:Nat):Nat:=Nat.land (Nat.shiftRight hdr 4) 8191
def batchCnt(hdr:Nat):Nat:=Nat.land (Nat.shiftRight hdr 17) 31
def batchIsLeaf(hdr:Nat):Bool:=Nat.beq (Nat.land (Nat.shiftRight hdr 22) 1) 1
def mbStart:List (Nat×Nat)->Nat
 | []=>0
 | (h,_)::_=>batchStart h
def mbSumCnt:List (Nat×Nat)->Nat
 | []=>0
 | (h,_)::rest=>Nat.add (batchCnt h) (mbSumCnt rest)
def mbEnd(xs:List (Nat×Nat)):Nat:=Nat.add (mbStart xs) (mbSumCnt xs)
noncomputable def verifyMultiBatchPGo(f:Nat->Nat->Bool):Nat->List (Nat×Nat)->Bool
 | _,[]=>true
 | expStart,(hdr,aux)::rest=>
  let st:=batchStart hdr;let cnt:=batchCnt hdr
  cond (Nat.beq st expStart) (cond (f hdr aux) (verifyMultiBatchPGo f (Nat.add st cnt) rest) false) false
noncomputable def forceFDLeaf{β:Type}(fd:FaceData)(k:FaceData->β):β:=
 forceN fd.mask λm=>forceN fd.cap λc=>
 forceNatL fd.efArr.toList λef=>
 k ⟨m,c,fd.W,fd.samples,fd.cols,fd.autos,fd.levels,fd.loArr,fd.hiArr,Array.mk ef,fd.aBits⟩
private lemma forceFDLeaf_eq {β:Type} (fd:FaceData) (k:FaceData->β):forceFDLeaf fd k=k fd:=by
 cases fd;simp[forceFDLeaf,forceN_eq,forceNatL_eq]
noncomputable def forceFDNonLeaf{β:Type}(fd:FaceData)(k:FaceData->β):β:=
 forceN fd.W λw=>forceSurvList fd.samples.toList λsm=>forceReqs fd.cols.toList λcl=>forceN fd.aBits λab=>
 k ⟨fd.mask,fd.cap,w,Array.mk sm,Array.mk cl,fd.autos,fd.levels,fd.loArr,fd.hiArr,fd.efArr,ab⟩
private lemma forceFDNonLeaf_eq {β:Type} (fd:FaceData) (k:FaceData->β):forceFDNonLeaf fd k=k fd:=by
 cases fd;simp[forceFDNonLeaf,forceN_eq,forceSurvList_eq,forceReqs_eq]
noncomputable def verifyMultiBatchP(fc:FaceData)(d colBits cBits:Nat)(xs:List (Nat×Nat)):Bool:=
 forceFDLeaf fc λfc0=>
 let nv:=(activeVars fc0.mask).length
 forceNatL (varsNv nv) λinitW=>
 mkB16C (λu k=>forceN (fc0.efArr.getD u 0) k) λefB=>
 mkB16C (λu k=>forceN (Nat.shiftLeft (loC nv u) 32) k) λloSB=>
 mkB16C (λu k=>forceN (Nat.shiftLeft (hiC nv u) 32) k) λhiSB=>
 cond (allListRec (λp=>batchIsLeaf p.1) xs)
  (verifyMultiBatchPGo (λhdr aux=>verifyLeafBatchFast fc0 nv initW efB loSB hiSB d (batchAr hdr) (batchStart hdr) (batchCnt hdr) aux) (mbStart xs) xs)
  (forceFDNonLeaf fc0 λfc'=>
   mkB16C (λu k=>forceN (hiC nv u) k) λhiB=>
   mkB16C (λu k=>mkDet (loC nv u) k) λloDB=>
   mkB16C (λu k=>mkDet (b16Get hiB u) k) λhiDB=>
   let maxC:=cond (Nat.ble 128 fc'.cols.size) 128 fc'.cols.size
   prepColsD loDB hiDB nv maxC fc'.cols.toList λprepped=>
   verifyMultiBatchPGo (λhdr aux=>cond (batchIsLeaf hdr)
    (verifyLeafBatchFast fc' nv initW efB loSB hiSB d (batchAr hdr) (batchStart hdr) (batchCnt hdr) aux)
    (verifyBatchV5Fast fc' nv initW hiB efB loSB hiSB loDB hiDB prepped d (batchAr hdr) (batchStart hdr) (batchCnt hdr) colBits cBits aux))
    (mbStart xs) xs)
def CutLevel(levels:Array LevelTopo)(nv goal kRem d lo hi:Nat):Prop:=
 ∀idx,lo<=idx->idx<hi->ImpossibleNv nv goal kRem (stateOf levels nv d idx).toFinset
def RangeImp(fc:FaceData)(d lo hi:Nat):Prop:=
 CutLevel fc.levels (activeVars fc.mask).length (faceGoalNv fc.mask) (fc.cap-d) d lo hi
def LevelImp(fc:FaceData)(d:Nat):Prop:=
 RangeImp fc d 0 (fc.levels.getD d (0,0,λ_=>0)).1
theorem joinCut{fc:FaceData}{d a b c:Nat}(h1:RangeImp fc d a b)(h2:RangeImp fc d b c):
 RangeImp fc d a c:=λidx hlo hhi=>if hlt:idx<b then h1 idx hlo hlt else h2 idx (Nat.le_of_not_lt hlt) hhi
theorem levelImp_empty(fc:FaceData)(d:Nat)(h0:(fc.levels.getD d (0,0,λ_=>0)).1=0):
 LevelImp fc d:=λ_ _ hhi=>by rw[h0]at hhi;omega
theorem levelImp_of_range {fc:FaceData} {d lo hi:Nat} (hr:RangeImp fc d lo hi)
  (heq:lo=0/\hi=(fc.levels.getD d (0,0,λ_=>0)).1):LevelImp fc d:=by
 rcases heq with ⟨rfl,rfl⟩;exact hr
private lemma fastStateN_cps {nv liveM:Nat} {initW:List Nat} {hiB:B16 Nat}
  {gates:List (Nat×Nat×Nat)} {perm:List Nat} :
  ∃rws,∀{β:Type}(k:List Nat->β),fastStateN nv initW hiB gates liveM perm k=k rws:=by
 cases perm with
 | nil=>exact⟨_,λk=>by dsimp[fastStateN];rw[decodeBankFwd_spec]⟩
 | cons _ _=>exact⟨_,λk=>by dsimp[fastStateN];rw[forceList_eq,decodeBankFwd_spec]⟩
private lemma precomputeDedup_sound {β:Type} {fd:FaceData} (hv:FaceValid fd) {hiB:B16 Nat} {d:Nat}
  (hhi:∀u < (activeVars fd.mask).length,b16Get hiB u=hiC (activeVars fd.mask).length u)
  (hcut:LevelImp fd (d+1)) (dlinks:List (Nat×Nat)) (k:List (Nat×List Nat)->β) :
  ∃pre,precomputeDedup fd.levels fd.autos (varsNv (activeVars fd.mask).length) hiB
   (activeVars fd.mask).length (d+1) (fd.levels.getD (d+1) (0,0,λ_=>0)).1 dlinks k=k pre /\
   ∀p∈pre,∀cws,cws.Nodup->sameWordsN cws p.2=true ->
    ImpossibleNv (activeVars fd.mask).length (faceGoalNv fd.mask) (fd.cap-d-1) cws.toFinset:=by
 let nv:=(activeVars fd.mask).length
 let OK (l:List (Nat×List Nat)):=∀p∈l,∀cws,cws.Nodup->sameWordsN cws p.2=true ->
  ImpossibleNv nv (faceGoalNv fd.mask) (fd.cap-d-1) cws.toFinset
 have go:∀ds acc,OK acc->∃pre,precomputeDedupGo fd.levels fd.autos (varsNv nv) hiB nv (d+1)
   (fd.levels.getD (d+1) (0,0,λ_=>0)).1 ds acc k=k pre/\OK pre:=λds=>by
  induction ds with
  | nil=>exact λacc h=>⟨acc,rfl,h⟩
  | cons p _ ih=>
   intro acc hacc;rcases p with ⟨cIdx,aIdx⟩;unfold precomputeDedupGo;dsimp
   cases hlt:Nat.ble (Nat.add cIdx 1) (fd.levels.getD (d+1) (0,0,λ_=>0)).1;· exact ih acc hacc
   rw[Bool.cond_true,forceN_eq]
   obtain⟨rws,hrws⟩:=@fastStateN_cps nv (decodeNode fd.levels nv (d+1) cIdx).2 (varsNv nv) hiB (decodeNode fd.levels nv (d+1) cIdx).1 (fd.autos.getD aIdx [])
   rw[hrws,forceN_eq]
   exact ih _ λq hq=>(List.mem_cons.mp hq).elim (·▸λcws hnd hs=>
    @fastStateN_sound _ _ (decodeNode fd.levels nv (d+1) cIdx).2 _ (decodeNode fd.levels nv (d+1) cIdx).1 _ _
     hhi (hv.autosOk aIdx) hnd (by rw[hrws];exact hs)
     (show ImpossibleNv nv (faceGoalNv fd.mask) (fd.cap-d-1) (stateOf fd.levels nv (d+1) cIdx).toFinset by
      simpa[Nat.sub_sub]using hcut cIdx (Nat.zero_le _) (Nat.ble_eq.mp hlt))) (hacc q)
 exact go dlinks [] (by simp[OK])
private lemma checkDedupPre_sound {nv goal kChild wsXor ii jj wi wj z:Nat} {ka kb:Bool}
  {ws:List Nat} {preDedup:List (Nat×List Nat)}
  (hpre:∀p∈preDedup,∀cws,cws.Nodup->sameWordsN cws p.2=true->ImpossibleNv nv goal kChild cws.toFinset)
  (hnd:(buildChildWs 0 ws ii jj z ka kb).Nodup)
  (hok:checkDedupPre wsXor ii jj wi wj z ka kb ws preDedup=true) :
  ImpossibleNv nv goal kChild (buildChildWs 0 ws ii jj z ka kb).toFinset:=by
 cases preDedup with| nil=>exact Bool.noConfusion hok| cons p0 rest0=>
  dsimp[checkDedupPre]at hok;rw[forceN_eq]at hok
  have go:∀cH l,(∀p∈l,∀cws,cws.Nodup->sameWordsN cws p.2=true->ImpossibleNv nv goal kChild cws.toFinset) ->
    checkDedupPreGo cH ii jj z ka kb ws l=true->ImpossibleNv nv goal kChild (buildChildWs 0 ws ii jj z ka kb).toFinset:=λcH l=>by
   induction l with| nil=>exact λ_ h=>Bool.noConfusion h| cons p _ ih=>
    intro hl h;unfold checkDedupPreGo at h;dsimp at h
    cases heq:Nat.beq cH p.1;· rw[heq]at h;exact ih (λq hq=>hl q (List.mem_cons_of_mem _ hq)) h
    rw[heq,Bool.cond_true,forceNatL_eq]at h
    exact(cond_o h).elim (hl p List.mem_cons_self _ hnd) (ih λq hq=>hl q (List.mem_cons_of_mem _ hq))
  exact go _ (p0::rest0) hpre hok
private lemma treeMove_sound {fd:FaceData} {d pIdx ii jj op km:Nat} {treeEdges:List (Nat×Nat)}
  (hcut:LevelImp fd (d+1))
  (htree:∀pm∈treeEdges,∃c < (fd.levels.getD (d+1) (0,0,λ_=>0)).1,unpackTopo (fd.levels.getD (d+1) (0,0,λ_=>0)) c=pm)
  (hii:ii<16) (hjj16:jj<16) (hop:op<4) (hkm:km<4) (hij:ii<jj)
  (hjj:jj<(stateOf fd.levels (activeVars fd.mask).length d pIdx).length)
  (hmem:anyEq (encMove ii jj op km) (filterLaneMoves pIdx treeEdges)=true) :
  let ws:=stateOf fd.levels (activeVars fd.mask).length d pIdx
  ImpossibleNv (activeVars fd.mask).length (faceGoalNv fd.mask) (fd.cap-d-1)
   (buildChildWs 0 ws ii jj (zN op (listGetN ws ii) (listGetN ws jj)) (Nat.beq (Nat.land km 2) 2) (Nat.beq (Nat.land km 1) 1)).toFinset:=by
 obtain⟨cIdx,hcLt,hcEq⟩:=htree _ (filterLaneMoves_mem ((anyEq_iff ..).mp hmem))
 dsimp only;rw[<-decodeNode_tree_edge fd.levels (activeVars fd.mask).length d pIdx cIdx ii jj op km hii hjj16 hop hkm hcEq hij hjj]
 simpa[Nat.sub_sub]using hcut cIdx (Nat.zero_le _) hcLt
private lemma liveNv_step_choice {nv goal k:Nat} {ws:List Nat} (hnd:ws.Nodup) (hlive:LiveNv nv goal (k+1) ws.toFinset) :
  ∃ii jj op ka kb,ii<jj/\jj<ws.length/\op<4 /\
   let z:=zN op (listGetN ws ii) (listGetN ws jj)
   z∉ws/\properNv nv z/\LiveNv nv goal k (buildChildWs 0 ws ii jj z ka kb).toFinset:=by
 obtain⟨U,a,b,d,hd,hS,_,_,hab,hf,tl⟩:=hlive
 obtain⟨ia,hia,rfl⟩:=List.getElem_of_mem (List.mem_toFinset.mp (hS▸Finset.mem_insert_self a _))
 obtain⟨ib,hib,rfl⟩:=List.getElem_of_mem (List.mem_toFinset.mp (hS▸Finset.mem_insert_of_mem (Finset.mem_insert_self b _)))
 have hgi i (hi:i<ws.length):listGetN ws i=ws[i]:=by simp[listGetN_eq_getD,hi]
 have hord:∃ii jj op,ii<jj/\jj<ws.length/\op<4/\zN op (listGetN ws ii) (listGetN ws jj)=zN d ws[ia] ws[ib] /\
   ws.toFinset=insert (listGetN ws ii) (insert (listGetN ws jj) U):=by
  rcases Nat.lt_or_gt_of_ne (λe:ia=ib=>hab (by subst e;rfl))with hlt| hgt
  ·exact⟨ia,ib,d,hlt,hib,hd,by rw[hgi ia hia,hgi ib hib],by rw[hgi ia hia,hgi ib hib];exact hS⟩
  ·exact⟨ib,ia,flipOp d,hgt,hia,(flip_flip hd).1,by rw[hgi ib hib,hgi ia hia,zN_flip (flip_flip hd).1,(flip_flip hd).2],by rw[hgi ib hib,hgi ia hia,Finset.insert_comm];exact hS⟩
 obtain⟨ii,jj,op,hij,hjj,hop,hzEq,hS'⟩:=hord
 let z:=zN op (listGetN ws ii) (listGetN ws jj);have hzNot:z∉ws:=λhm=>hf (hS▸hzEq▸List.mem_toFinset.mpr hm)
 let ka:=decide (listGetN ws ii∈U);let kb:=decide (listGetN ws jj∈U)
 have hcs:childSet ws ii jj z ka kb=insert (zN d ws[ia] ws[ib]) U:=by
  ext x;rw[<-hzEq];cases hka:ka<;>cases hkb:kb <;>
   simp[childSet,Bool.false_eq_true,Finset.mem_insert,Finset.mem_erase,hS'] <;>
   have h1:(listGetN ws ii∈U)↔ka=true:=(decide_eq_true_iff ..).symm <;>
   have h2:(listGetN ws jj∈U)↔kb=true:=(decide_eq_true_iff ..).symm<;>(rw[hka]at h1;rw[hkb]at h2;grind)
 exact⟨ii,jj,op,ka,kb,hij,hjj,hop,hzNot,liveNv_proper tl z (hzEq▸Finset.mem_insert_self _ _),(buildChildWs_nodup_toFinset hnd hij hjj hzNot).2.symm▸hcs.symm▸tl⟩
private lemma not_beq_land_pow (m t:Nat):not (Nat.beq (Nat.land m (2^t)) 0)=m.testBit t:=by
 cases hm:m.testBit t
 ·rw[show Nat.land m (2^t)=0 from Nat.eq_of_testBit_eq λr=>by rw[Nat.land_eq,Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit];by_cases e:t=r;subst e;simp[hm];simp[e]];rfl
 ·rw[beq_f λh0=>by have:=congrArg (·.testBit t) h0;rw[Nat.land_eq,Nat.testBit_and,Nat.testBit_two_pow_self,Nat.zero_testBit,hm]at this;cases this];rfl
private lemma pordSetup_elim {fd:FaceData} {efB loSB hiSB:B16 Nat} {liveM ar kRem:Nat}
  {gates:List (Nat×Nat×Nat)} {deadWits:List (Nat×Nat×Nat×Nat)} {needLive:Bool}
  (hefB:∀u < (activeVars fd.mask).length,b16Get efB u=efCNv fd.mask u)
  (hloS:∀u < (activeVars fd.mask).length,b16Get loSB u=Nat.shiftLeft (loC (activeVars fd.mask).length u) 32)
  (hhiS:∀u < (activeVars fd.mask).length,b16Get hiSB u=Nat.shiftLeft (hiC (activeVars fd.mask).length u) 32)
  (hws_len:(selectLive liveM (decodeBank gates (varsNv (activeVars fd.mask).length))).length=ar)
  (har16:ar<=16) (f:Nat->List (Nat×Nat×Nat)->Bool)
  (hgo:∀cadj reqs,GoodCadj (activeVars fd.mask).length (faceGoalNv fd.mask) (selectLive liveM (decodeBank gates (varsNv (activeVars fd.mask).length))) cadj ->
   GoodReqs (activeVars fd.mask).length (faceGoalNv fd.mask) (selectLive liveM (decodeBank gates (varsNv (activeVars fd.mask).length))) reqs->f cadj reqs=true ->
   ImpossibleNv (activeVars fd.mask).length (faceGoalNv fd.mask) kRem (selectLive liveM (decodeBank gates (varsNv (activeVars fd.mask).length))).toFinset)
  (hok:let nv:=(activeVars fd.mask).length;let sl:=splitLiveGo nv liveM 0 0 (decodeBank gates (varsNv nv));let ws:=selectLive liveM (decodeBank gates (varsNv nv))
   (buildCoordsRaw nv liveM (λu=>b16Get efB u) sl.2.1 λok caList deadUs=>
    cond (not ok) true (zipICWS caList ws 1 λicw=>forceN (buildCadjS icw 3) λcadj=>
     let dReqs:=verifyReqWits nv liveM ar sl.1 caList ws deadUs deadWits
     forceReqs (cond needLive (buildLiveReqsGo loSB hiSB nv cadj sl.1 icw ar 5 dReqs) dReqs) λreqs=>f cadj reqs))=true) :
  ImpossibleNv (activeVars fd.mask).length (faceGoalNv fd.mask) kRem (selectLive liveM (decodeBank gates (varsNv (activeVars fd.mask).length))).toFinset:=by
 dsimp at hok;set nv:=(activeVars fd.mask).length;set bk:=decodeBank gates (varsNv nv);set ws:=selectLive liveM bk
 have hsl:(splitLiveGo nv liveM 0 0 bk).2.2=ws:=splitLive_ws_eq_selectLive nv liveM bk
 obtain⟨okC,caList,deadUs,heq,hcr_f,hcr_t⟩:=@buildCoordsRaw_sound _ nv liveM (faceGoalNv fd.mask) _ gates (activeVars_le fd.mask) (λu hu=>hefB u hu▸efCNv_spec fd.mask u hu) _
 have heq':buildCoordsRaw nv liveM (λu=>b16Get efB u) (splitLiveGo nv liveM 0 0 bk).2.1 _=_:=heq
 rw[heq']at hok;cases okC;· exact hsl▸hcr_f rfl kRem
 obtain⟨hcalen,hcritAll,hcritInp,hcritDead⟩:=hcr_t rfl
 have hsl':(splitLiveGo nv liveM 0 0 (decodeBank gates (List.map (hiC nv) (List.range nv)))).2.2=ws:=hsl
 rw[hsl']at hcalen hcritAll hcritInp hcritDead
 obtain⟨icw,ez,hicw⟩:=zipICWS_spec hcalen 1 _;rw[Bool.not_true,Bool.cond_false,ez,forceN_eq,forceReqs_eq]at hok
 have hcadj:=@buildCadjS_sound _ _ _ _ _ 3 (show ws.length<=16 by omega) hcritAll hicw
 have hdReqs:GoodReqs nv (faceGoalNv fd.mask) ws (verifyReqWits nv liveM ar (splitLiveGo nv liveM 0 0 bk).1 caList ws deadUs deadWits):=
  hws_len▸@verifyReqWits_sound _ _ _ _ _ _ _ deadWits (activeVars_le fd.mask) hcritAll hcritInp hcritDead
 cases needLive;· exact hgo _ _ hcadj hdReqs hok
 have hci:=@splitLive_inps_crit nv liveM (faceGoalNv fd.mask) gates caList (by rw[hsl'];exact hcritInp)
 dsimp at hci;rw[hsl']at hci
 have hr:=@buildLiveReqsGo_sound _ _ _ _ (buildCadjS icw 3) 5 _ _ _ _ _ (activeVars_le fd.mask) hloS hhiS hcritAll hci hicw hdReqs
 rw[hws_len]at hr;exact hgo _ _ hcadj hr hok
theorem verifyBatchV5Fast_sound {fd:FaceData} (hv:FaceValid fd)
  {hiB efB loSB hiSB loDB hiDB:B16 Nat} {prepped:List ColPrepD} {d ar start cnt colBits cBits auxStream:Nat}
  (hhiB:∀u < (activeVars fd.mask).length,b16Get hiB u=hiC (activeVars fd.mask).length u)
  (hefB:∀u < (activeVars fd.mask).length,b16Get efB u=efCNv fd.mask u)
  (hloS:∀u < (activeVars fd.mask).length,b16Get loSB u=Nat.shiftLeft (loC (activeVars fd.mask).length u) 32)
  (hhiS:∀u < (activeVars fd.mask).length,b16Get hiSB u=Nat.shiftLeft (hiC (activeVars fd.mask).length u) 32)
  (hloD:∀u < (activeVars fd.mask).length,unS (b16Get loDB u)=loC (activeVars fd.mask).length u)
  (hhiD:∀u < (activeVars fd.mask).length,unS (b16Get hiDB u)=hiC (activeVars fd.mask).length u)
  (hprep:∀p∈prepped,ColPrepOK (activeVars fd.mask).length (faceGoalNv fd.mask) p)
  (hcut:LevelImp fd (d+1))
  (hok:verifyBatchV5Fast fd (activeVars fd.mask).length (varsNv (activeVars fd.mask).length)
   hiB efB loSB hiSB loDB hiDB prepped d ar start cnt colBits cBits auxStream=true) :
  RangeImp fd d start (start+cnt):=by
 let nv:=(activeVars fd.mask).length;let goal:=faceGoalNv fd.mask
 unfold verifyBatchV5Fast at hok;obtain⟨hguard,hok⟩:=cond_t hok
 simp[Bool.and_eq_true,Nat.ble_eq,Nat.add_eq]at hguard;obtain⟨hdcap,har2,har16⟩:=hguard
 set kRem:=Nat.sub fd.cap d;set kChild:=Nat.sub kRem 1;set Cpar:=Nat.sub (Nat.add kRem 2) ar
 have hCp:Cpar=fd.cap-d+2-ar:=by simp[Cpar,kRem,Nat.add_eq,Nat.sub_eq]
 set allV:=Nat.sub (Nat.shiftLeft 1 ar) 1;set fullM:=Nat.sub (Nat.shiftLeft 1 d) 1
 set nextTopo:=fd.levels.getD (d+1) (0,0,λ_=>0)
 set rngRes:=readBatchTreeRanges nextTopo start (start+cnt) cBits auxStream
 set nodes:=readNonLeafBatch fd.levels nv d start colBits cBits fd.aBits cnt rngRes.2
 set surv:=collectSwarSurv nv fd.W ar fd.samples nodes
 dsimp only at hok;simp only[forceSurvList_eq,forceN_eq,forceNodes_eq]at hok
 have htree:=readBatchTreeRanges_sound nextTopo start (start+cnt) cBits auxStream
 have hpow2 t:Nat.add (2^t) (2^t)=2^(t+1):=by change 2^t+2^t=_;rw[Nat.pow_succ];omega
 have hlanes:∀{f:NodeRecV5->Nat->Bool} k0 l,verifyAllLanesPhase2F f (2^k0) l=true->∀j (hj:j<l.length),f (l[j]'hj) (2^(k0+j))=true:=λ{f} k0 l=>by
  induction l generalizing k0 with| nil=>exact λ_ _ h=>by simp at h| cons _ _ ih=>
   intro hv2 j hj;unfold verifyAllLanesPhase2F at hv2;dsimp only at hv2;obtain⟨h1,hv2⟩:=cond_t hv2
   cases j with| zero=>simpa using h1| succ j'=>rw[hpow2]at hv2;simpa[show k0+(j'+1)=(k0+1)+j' by omega]using ih (k0+1) hv2 j' (by simp at hj;exact hj)
 have hlane_ok:=hlanes 0 nodes hok
 have har_all nd (hnd:nd∈nodes):(selectLive nd.2.2.1 (decodeBank nd.2.1 (varsNv nv))).length=ar:=by
  obtain⟨q,hq,rfl⟩:=List.getElem_of_mem hnd;have h1:=hlane_ok q hq
  rcases hndq:nodes[q]'hq with ⟨_,_,_,_,_,_,_,_,_⟩;rw[hndq]at h1;unfold verifyOneNodeFast at h1
  simp only[decodeBankFwd_spec,splitLiveCPS_spec,splitLive_ws_eq_selectLive]at h1
  exact Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp (cond_t h1).1).1
 obtain⟨hn_len,hn_get⟩:=readNonLeafBatch_spec fd.levels nv d start colBits cBits fd.aBits cnt rngRes.2
 intro idx hlo hhi;let q:=idx-start;have hq_cnt:q<cnt:=by omega
 have ql:q<nodes.length:=hn_len.symm▸hq_cnt
 have hget:=hn_get q hq_cnt;rw[show start+q=idx by omega]at hget
 have h1:=hlane_ok q ql;rw[Nat.zero_add]at h1
 rcases hndEq:nodes[q]'ql with ⟨idx',gates,liveM,needP,needLive,tier,hsExp,deadWits,dlinks⟩
 change (nodes[q]'ql).1=idx/\((nodes[q]'ql).2.1,(nodes[q]'ql).2.2.1)=_ at hget;rw[hndEq]at hget;dsimp at hget
 rw[hndEq,hget.1]at h1;set bk:=decodeBank gates (varsNv nv);set ws:=selectLive liveM bk
 have hws_state:ws=stateOf fd.levels nv d idx:=by simp[ws,bk,stateOf,<-hget.2]
 unfold verifyOneNodeFast at h1;simp only[decodeBankFwd_spec,splitLiveCPS_spec,splitLive_ws_eq_selectLive]at h1;rw[<-hws_state]
 obtain⟨hchk,h1⟩:=cond_t h1;simp only[Bool.and_eq_true,Nat.beq_eq]at hchk
 have hws_len:ws.length=ar:=hchk.1;have hws_nd:ws.Nodup:=nodupN_sound hchk.2
 by_cases hc0:Cpar=0
 ·intro k hk hlive;have hsz:=liveNv_size hlive;rw[List.toFinset_card_of_nodup hws_nd,hws_len]at hsz;omega
 rw[beq_f (show ar≠0 by omega),beq_f hc0,Bool.or_false,Bool.cond_false]at h1
 have runBody {np cadj ri} (hpord:np=true->∃reqs,GoodCadj nv goal ws cadj/\GoodReqs nv goal ws reqs/\ReqIdxOK ws.length reqs ri)
   (hb:verifyOneNodeBody fd nv (d+1) nextTopo.1 (maskC nv) kChild ar Cpar allV fullM (varsNv nv) hiB loDB hiDB prepped rngRes.1
    idx tier liveM gates hsExp dlinks bk ws np cadj ri (2^q) surv=true):ImpossibleNv nv goal (fd.cap-d) ws.toFinset:=by
  set tM:=filterLaneMoves idx rngRes.1;unfold verifyOneNodeBody at hb
  rw[forceNatL_eq,forceN_eq,detList_eq,selectLive_map,forceNatL_eq]at hb
  obtain⟨q0,qn0,q10,k0,eb,hbuf0⟩:=buildExpHintsD_sound nv goal kChild allV gates ws hsExp (by omega) hloD hhiD hv.colsOk _
  rw[show selectLive liveM bk=ws from rfl]at hb;dsimp[bk,varsNv]at hb;rw[eb]at hb
  obtain⟨qps,qnoZ,q11,k11,es,⟨hqps_ok,hqnoZ_ok,hq11_ok,hk11_ok⟩⟩:=scanAutoTierD_sound nv goal kChild allV fullM (autoCount tier) gates ws (by omega) hprep hbuf0 _
  rw[es,forceN_eq]at hb
  obtain⟨preDedup,epd,hpre_ok⟩:=precomputeDedup_sound hv hhiB hcut dlinks _
  dsimp[varsNv]at epd;rw[epd]at hb
  set wsXor:=match dlinks with| []=>0| _::_=>xorAll ws
  obtain⟨h11,hb⟩:=cond_t hb;intro k hk hlive;cases k with
  | zero=>have hsz:=liveNv_size hlive;rw[List.toFinset_card_of_nodup hws_nd,hws_len]at hsz;omega
  | succ k'=>
   have hk':k'<=fd.cap-d-1:=by omega
   obtain⟨ii,jj,op,ka,kb,hij,hjj,hop,hzNot,hzProp,hchildLive⟩:=liveNv_step_choice hws_nd hlive
   have hii:=lt_trans hij hjj;have hne:=Nat.ne_of_lt hij;have hjj16:jj<16:=by omega
   have hii16:=lt_trans hij hjj16;set z:=zN op (listGetN ws ii) (listGetN ws jj);set cws:=buildChildWs 0 ws ii jj z ka kb
   obtain⟨hcws_nd,hcws_fin⟩:=buildChildWs_nodup_toFinset hws_nd hij hjj hzNot
   have hzNotF:z∉ws.toFinset:=λhm=>hzNot (List.mem_toFinset.mp hm)
   have hkill (h:ImpossibleNv nv goal (fd.cap-d-1) (childSet ws ii jj z ka kb)):False:=h k' hk' (hcws_fin▸hchildLive)
   have htm {m:Nat} (hm:m<4) (hka:(m&&&2).beq 2=ka) (hkb:(m % 2).beq 1=kb) (h:anyEq (encMove ii jj op m) tM=true):False:=
    (treeMove_sound hcut htree hii16 hjj16 hop hm hij (hws_state▸hjj) h) k' hk' (by simpa[cws,z,hws_state,hka,hkb]using hchildLive)
   have hsz:=liveNv_size hchildLive
   have hz0:=beq_f hzProp.2.1;have hzm:=beq_f hzProp.2.2;have hza:=Bool.eq_false_iff.mpr λh=>hzNot ((anyEq_iff z ws).mp h)
   by_cases h11_case:ka=true/\kb=true
   ·rcases h11_case with ⟨rfl,rfl⟩
    have hcard:cws.toFinset.card=ar+1:=by rw[hcws_fin];simp[childSet,Finset.card_insert_of_notMem hzNotF,List.toFinset_card_of_nodup hws_nd,hws_len]
    have k11s h:=hkill (kill11_sound hws_nd hii hjj hne hop hzNotF hk11_ok h)
    unfold checkAll11Fast at h11
    rw[show Nat.ble Cpar 2=false from Bool.eq_false_iff.mpr λh=>by have:=Nat.ble_eq.mp h;omega,Bool.false_or]at h11
    rcases cond_o h11 with hka|h11
    ·exact k11s (Or.inl <| by rw[Nat.eq_of_beq_eq_true hka];dsimp only[allV];rw[Nat.sub_eq,shl_one,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega)])
    let FOp:=checkAll11LoopOpF wsXor
    let fOp a b wa wb:=FOp a b wa wb (maskC nv) ws q11 tM preDedup 4
    let P a b:=k11.testBit b=true\/(np=true/\canSolvePI ar (Nat.sub Cpar 2) cadj ri (Nat.xor (Nat.xor allV (2^a)) (2^b))=false)\/fOp a b (listGetN ws a) (listGetN ws b)=true
    have hLJ:∀a j0,checkAll11LoopJF fOp ar Cpar allV k11 np cadj ri a (2^a) (listGetN ws a) j0 (2^j0) (ws.drop j0)=true->∀b,j0<=b->b<ar->P a b:=λa j0=>by
     generalize hl:ws.drop j0=lJ;induction lJ generalizing j0 with
     | nil=>intro _ b _ hb;have:=congrArg List.length hl;simp[hws_len]at this;omega
     | cons _ _ ih=>
      obtain⟨hj0,rfl,hrest⟩:=drop_cons_iff hl;intro hJv b hb1 hb2;unfold checkAll11LoopJF at hJv;dsimp only at hJv;rw[not_beq_land_pow,hpow2]at hJv;obtain⟨hs,hJv⟩:=cond_to hJv
      if e:b=j0 then subst e;simp[Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true']at hs;exact hs.elim (λh=>h.imp id Or.inl) λh=>Or.inr (Or.inr (by simpa[listGetN_eq_getD,List.getD_eq_getElem?_getD,hj0]using h))
      else exact ih (j0+1) hrest.symm hJv b (by omega) hb2
    have hLI:∀i0,checkAll11LoopIF fOp ar Cpar allV k11 np cadj ri i0 (2^i0) (ws.drop i0)=true->∀a b,i0<=a->a<b->b<ar->k11.testBit a=true\/P a b:=λi0=>by
     generalize hl:ws.drop i0=lI;induction lI generalizing i0 with
     | nil=>intro _ a b _ _ hb;have:=congrArg List.length hl;simp[hws_len]at this;omega
     | cons _ _ ih=>
      obtain⟨hi0,rfl,hrest⟩:=drop_cons_iff hl;intro hI a b ha hab hb';unfold checkAll11LoopIF at hI;dsimp only at hI;rw[not_beq_land_pow,hpow2]at hI;obtain⟨hs,hI⟩:=cond_to hI
      if e:a=i0 then subst e;exact hs.imp id λhJ=>hLJ a (a+1) (by simpa[hrest,listGetN_eq_getD,List.getD_eq_getElem?_getD,hi0]using hJ) b (by omega) hb'
      else exact ih (i0+1) hrest.symm hI a b (by omega) hab hb'
    rcases hLI 0 h11 ii jj (Nat.zero_le _) hij (by omega)with hki|hkj|⟨hnp,hcs11⟩|hop4
    ·exact k11s (Or.inl hki)
    ·exact k11s (Or.inr hkj)
    ·obtain⟨reqs,hcadj,hreqs,hri⟩:=hpord hnp;rw[<-shl_one ii,<-shl_one jj]at hcs11
     exact hkill (@pord_child_keep_soundI _ _ _ _ _ _ _ _ _ _ true true hws_nd (by omega) hcadj hreqs hri hii hjj hne hop (Or.inl rfl) hzNotF (by simpa[allV,hws_len,show Cpar-2=fd.cap-d-1+1-ar by omega]using hcs11))
    ·have hOp:∀n,op<n->FOp ii jj (listGetN ws ii) (listGetN ws jj) (maskC nv) ws q11 tM preDedup n=true ->
       anyEq (encMove ii jj op 3) tM=true\/fastCost11ListD2 (detVal z) q11=true\/checkDedupPre wsXor ii jj (listGetN ws ii) (listGetN ws jj) z true true ws preDedup=true:=λn=>by
      induction n with| zero=>intro h;omega| succ op' ih=>
       intro h hO;dsimp[FOp]at hO;unfold checkAll11LoopOpF at hO;dsimp at hO;obtain⟨h1',h2'⟩:=cond_t hO
       if e:op=op' then subst e;rcases cond_o h1' with h0|h1';exact Or.inl h0;rw[forceN_eq,hz0,hzm,Bool.or_false,Bool.cond_false,hza,Bool.cond_false,mkDet_eq]at h1';exact Or.inr (cond_o h1')else exact ih (by omega) h2'
     rcases hOp 4 hop hop4 with h|h|h
     ·exact htm (by decide) rfl rfl h
     ·exact hkill (fastCost11ListD2_sound hws_nd hzNotF hq11_ok h)
     ·exact checkDedupPre_sound hpre_ok hcws_nd h k' hk' hchildLive
   ·let md:=if ka then 2 else if kb then 1 else 0
    have hmdP:md<3/\Nat.beq md 2=ka/\Nat.beq md 1=kb/\(md&&&2).beq 2=ka/\(md % 2).beq 1=kb:=by
     cases ka<;>cases kb<;>first| exact absurd ⟨rfl,rfl⟩ h11_case| (dsimp[md];decide)
    obtain⟨lm,hmem_surv,hlm_q⟩:=collectSwarSurv_sound ar hv.wPos hv.sampsOk har_all ql hij (by omega) hop hmdP.1 (by simpa[hndEq,ws,bk,z,hmdP.2.1,hmdP.2.2.1]using hchildLive)
    have hsurv:∀{f:Nat->Bool} l,checkSurvListFast f (2^q) l=true->(encMove ii jj op md,lm)∈l->f (encMove ii jj op md)=true:=λ{f} l=>by
     induction l with| nil=>intro _ h;simp at h| cons p _ ih=>
      rcases p with ⟨mc',lm'⟩;intro hc hm;unfold checkSurvListFast at hc;dsimp only at hc;obtain⟨hs,htl⟩:=cond_to hc
      exact(List.mem_cons.mp hm).elim (λe=>by rcases Prod.mk.inj e with ⟨rfl,rfl⟩;exact hs.resolve_left λh0=>by have:=not_beq_land_pow lm q;rw[hlm_q,h0]at this;cases this) (ih htl)
    have hc:=hsurv surv hb hmem_surv
    obtain⟨hf1,hf2,hf3,hf4⟩:=@encMove_fields _ _ _ md hii16 hjj16 hop (by omega)
    unfold checkChild01Fast at hc
    rcases cond_o hc with h|hc;· exact htm (by omega) hmdP.2.2.2.1 hmdP.2.2.2.2 h
    simp only[hf1,hf2,hf3,hf4,hmdP.2.1,hmdP.2.2.1,forceN_eq,mkDet_eq,show zN op (listGetN ws ii) (listGetN ws jj)=z from rfl]at hc
    rcases cond_o hc with hbr0|hc
    ·simp only[Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq]at hbr0
     have h1e {x} (hx:x∈ws.toFinset):(insert z (ws.toFinset.erase x)).card=ar:=by
      rw[Finset.card_insert_of_notMem λhm=>hzNotF (Finset.mem_of_mem_erase hm),Finset.card_erase_of_mem hx,List.toFinset_card_of_nodup hws_nd,hws_len];omega
     have hcard:cws.toFinset.card=ar:=by
      rw[hcws_fin];cases ka<;>cases kb<;>first| (simp[md]at hbr0;done)| exact absurd ⟨rfl,rfl⟩ h11_case| exact h1e (List.mem_toFinset.mpr (listGetN_mem hii))| exact h1e (List.mem_toFinset.mpr (listGetN_mem hjj))
     omega
    rcases cond_o hc with hbr1|hc
    ·simp only[Bool.and_eq_true,Nat.beq_eq]at hbr1
     obtain⟨rfl,rfl⟩:ka=false/\kb=false:=by cases ka<;>cases kb<;>simp[md]at hbr1;exact⟨rfl,rfl⟩
     obtain⟨reqs,hcadj,hreqs,hri⟩:=hpord hbr1.1
     exact hkill (pord_child_00_soundI hws_nd (by omega) hcadj hreqs hri hii hjj hne hop hzNotF (Or.inl hbr1.2.2))
    rcases cond_o hc with hbr2|hc;· exact hkill (checkNoZFast_sound hws_nd hii hjj hne hop hzNotF hqnoZ_ok hbr2)
    rw[hz0,hzm,Bool.or_false,Bool.cond_false,hza,Bool.cond_false]at hc
    rcases cond_o hc with hbr3|hc;· exact hkill (checkWithZListD2_sound hws_nd hii hjj hne hzNotF hqps_ok (by simpa[allV,hws_len]using hbr3))
    rcases cond_o hc with hbr4|hc
    ·obtain⟨hnp,h4⟩:=cond_t hbr4;obtain⟨reqs,hcadj,hreqs,hri⟩:=hpord hnp
     cases hmd0:Nat.beq md 0
     ·rw[hmd0,Bool.cond_false]at h4;obtain⟨_,h4⟩:=cond_t h4;rw[Bool.not_eq_true']at h4
      cases ka<;>cases kb<;>first| (simp[md]at hmd0;done)| exact absurd ⟨rfl,rfl⟩ h11_case|
       exact hkill (pord_child_keep_soundI hws_nd (by omega) hcadj hreqs hri hii hjj hne hop (by simp) hzNotF (by simpa[hws_len,allV,show Cpar-1=fd.cap-d-1+2-ar by omega]using h4))
     ·rw[hmd0,Bool.cond_true,Bool.not_eq_true']at h4
      obtain⟨rfl,rfl⟩:ka=false/\kb=false:=by cases ka<;>cases kb<;>simp[md]at hmd0;exact⟨rfl,rfl⟩
      exact hkill (pord_child_00_soundI hws_nd (by omega) hcadj hreqs hri hii hjj hne hop hzNotF (Or.inr <| by simpa[hws_len,allV,show Cpar=fd.cap-d-1+3-ar by omega]using h4))
    ·exact checkDedupPre_sound hpre_ok hcws_nd hc k' hk' hchildLive
 cases hnp:and needP (and (Nat.ble Cpar 4) (Nat.ble ar 16));· rw[hnp]at h1;exact runBody (λh=>Bool.noConfusion h) h1
 rw[hnp,Bool.cond_true]at h1
 exact @pordSetup_elim _ _ _ _ _ _ (fd.cap-d) _ _ _ hefB hloS hhiS hws_len har16 _
  (λcadj reqs hc hr hb=>by rw[mkReqIdxC_eq]at hb;exact runBody (λ_=>⟨reqs,hc,hr,mkReqIdx_of_goodReqs (by omega) hr⟩) hb) h1
theorem verifyLeafBatchFast_sound {fd:FaceData} (hv:FaceValid fd)
  {efB loSB hiSB:B16 Nat} {d ar start cnt auxStream:Nat}
  (hefB:∀u < (activeVars fd.mask).length,b16Get efB u=efCNv fd.mask u)
  (hloS:∀u < (activeVars fd.mask).length,b16Get loSB u=Nat.shiftLeft (loC (activeVars fd.mask).length u) 32)
  (hhiS:∀u < (activeVars fd.mask).length,b16Get hiSB u=Nat.shiftLeft (hiC (activeVars fd.mask).length u) 32)
  (hok:verifyLeafBatchFast fd (activeVars fd.mask).length (varsNv (activeVars fd.mask).length) efB loSB hiSB d ar start cnt auxStream=true) :
  RangeImp fd d start (start+cnt):=by
 let nv:=(activeVars fd.mask).length;unfold verifyLeafBatchFast at hok;rw[allListRec_iff]at hok
 set kRem:=Nat.sub fd.cap d;set Cleaf:=Nat.sub (Nat.add kRem 2) ar;set allV:=Nat.sub (Nat.shiftLeft 1 ar) 1
 set nodes:=readLeafBatch fd.levels nv d start cnt auxStream
 obtain⟨hn_len,hn_get⟩:=readLeafBatch_spec fd.levels nv d start cnt auxStream
 intro idx hlo hhi;let q:=idx-start;have hq_cnt:q<cnt:=by omega
 have ql:q<nodes.length:=hn_len.symm▸hq_cnt
 have hget:=hn_get q hq_cnt;rw[show start+q=idx by omega]at hget
 have h1:=hok (nodes[q]'ql) (List.getElem_mem ql)
 rcases hnd:nodes[q]'ql with ⟨idx',gates,liveM,needLive,deadWits⟩
 change ((nodes[q]'ql).2.1,(nodes[q]'ql).2.2.1)=_ at hget;rw[hnd]at hget
 rw[hnd]at h1;unfold verifyOneLeafFast at h1;simp only[decodeBankFwd_spec,splitLiveCPS_spec,splitLive_ws_eq_selectLive]at h1
 set ws:=selectLive liveM (decodeBank gates (varsNv nv))
 rw[show stateOf fd.levels nv d idx=ws by simp[ws,stateOf,<-hget]]
 obtain⟨hchk,h1⟩:=cond_t h1;simp only[Bool.and_eq_true,Nat.beq_eq]at hchk
 have hws_len:ws.length=ar:=hchk.1;have hws_nd:ws.Nodup:=nodupN_sound hchk.2
 rcases cond_o h1 with htriv|h1
 ·simp[Bool.or_eq_true,Nat.beq_eq]at htriv;intro k hk hlive
  have hsz:=liveNv_size hlive;rw[List.toFinset_card_of_nodup hws_nd,hws_len]at hsz
  rcases htriv with har0|hc0
  ·have:0<ws.toFinset.card:=by cases k with| zero=>simp[LiveNv]at hlive;simp[hlive]| succ _=>obtain⟨_,_,_,_,_,hS,_⟩:=hlive;rw[hS];exact Finset.card_pos.mpr (Finset.insert_nonempty _ _)
   rw[List.toFinset_card_of_nodup hws_nd,hws_len]at this;omega
  ·dsimp only[Cleaf,kRem]at hc0;simp only[Nat.sub_eq,Nat.add_eq]at hc0;omega
 ·obtain⟨hg,h1⟩:=cond_t h1;simp only[Bool.and_eq_true,Nat.ble_eq]at hg
  exact @pordSetup_elim _ _ _ _ _ _ (fd.cap-d) _ _ _ hefB hloS hhiS hws_len hg.2 _
   (λcadj reqs hc hr hb=>by
    rw[mkReqIdxC_eq,Bool.not_eq_true']at hb
    exact canSolvePI_sound hws_nd (show ws.length<=16 by omega) hc hr
     (mkReqIdx_ok (show ws.length<=16 by omega) reqs λr h=>let⟨a,b,c,_⟩:=hr r h;⟨a,b,c⟩)
     (by rw[hws_len];simpa[Cleaf,kRem,allV]using hb)) h1
private lemma verifyMultiBatchPGo_sound {fc:FaceData} {d:Nat} {f:Nat->Nat->Bool}
  (hf:∀hdr aux,f hdr aux=true->RangeImp fc d (batchStart hdr) (batchStart hdr+batchCnt hdr)) :
  ∀l exp,verifyMultiBatchPGo f exp l=true->RangeImp fc d exp (Nat.add exp (mbSumCnt l))
 | [],exp,_=>λidx h1 h2=>by simp[mbSumCnt]at h2;omega
 | (hdr,aux)::rest,exp,h=>by
  simp only[verifyMultiBatchPGo]at h
  obtain⟨hst,h⟩:=cond_t h;have heq:=Nat.eq_of_beq_eq_true hst
  obtain⟨h1,h⟩:=cond_t h
  have hhd:RangeImp fc d exp (exp+batchCnt hdr):=heq▸hf hdr aux h1
  have htl:=verifyMultiBatchPGo_sound hf rest (Nat.add (batchStart hdr) (batchCnt hdr)) h;rw[heq]at htl
  rw[show Nat.add exp (mbSumCnt ((hdr,aux)::rest))=Nat.add (exp+batchCnt hdr) (mbSumCnt rest) by simp[mbSumCnt,Nat.add_eq];omega]
  exact joinCut hhd htl
theorem verifyMultiBatchP_sound_range
  {fc:FaceData} {d:Nat} (hv:FaceValid fc) (hnext:LevelImp fc (d+1))
  {colBits cBits:Nat} {xs:List (Nat×Nat)}
  (hok:verifyMultiBatchP fc d colBits cBits xs=true) :
  RangeImp fc d (mbStart xs) (mbEnd xs):=by
 let nv:=(activeVars fc.mask).length;have hnv16:nv<=12:=activeVars_le fc.mask
 have mkF (g:Nat->Nat) (k:B16 Nat->Bool):∃t,mkB16C (λu c=>forceN (g u) c) k=k t/\∀u < nv,b16Get t u=g u:=
  let⟨t,e,h⟩:=mkB16C_spec (g:=g) (λ_ _ _=>forceN_eq ..) k;⟨t,e,λu hu=>h u (by omega)⟩
 have mkD (g:Nat->Nat) (k:B16 Nat->Bool):∃t,mkB16C (λu c=>mkDet (g u) c) k=k t/\∀u < nv,unS (b16Get t u)=g u:=
  let⟨t,e,h⟩:=mkB16C_spec (g:=λu=>detVal (g u)) (λ_ _ _=>mkDet_eq ..) k;⟨t,e,λu hu=>by rw[h u (by omega),unS_detVal]⟩
 unfold verifyMultiBatchP at hok;rw[forceFDLeaf_eq,forceNatL_eq]at hok
 obtain⟨efB,e2,h2⟩:=mkF (λu=>fc.efArr.getD u 0) _;rw[e2]at hok
 have hefB:∀u < nv,b16Get efB u=efCNv fc.mask u:=λu hu=>(h2 u hu).trans (hv.efOk u hu)
 obtain⟨loSB,e3,hloS⟩:=mkF (λu=>Nat.shiftLeft (loC nv u) 32) _;rw[e3]at hok
 obtain⟨hiSB,e4,hhiS⟩:=mkF (λu=>Nat.shiftLeft (hiC nv u) 32) _;rw[e4]at hok
 cases hall:allListRec (λp=>batchIsLeaf p.1) xs
 ·rw[hall,Bool.cond_false,forceFDNonLeaf_eq]at hok
  obtain⟨hiB,e1,hhiB⟩:=mkF (hiC nv) _;rw[e1]at hok
  obtain⟨loDB,e5,hloD⟩:=mkD (loC nv) _;rw[e5]at hok
  obtain⟨hiDB,e6,h6⟩:=mkD (b16Get hiB) _;rw[e6]at hok
  have hhiD:∀u < nv,unS (b16Get hiDB u)=hiC nv u:=λu hu=>(h6 u hu).trans (hhiB u hu)
  obtain⟨prepped,e7,hprep⟩:=prepColsD_sound hloD hhiD (λc hc=>let⟨i,hi,e⟩:=List.getElem_of_mem hc;e▸hv.colsOk i (by simpa using hi)) _
  rw[e7]at hok
  exact verifyMultiBatchPGo_sound (λhdr aux h=>by cases hl:batchIsLeaf hdr<;>rw[hl]at h;exact verifyBatchV5Fast_sound hv hhiB hefB hloS hhiS hloD hhiD hprep hnext h;exact verifyLeafBatchFast_sound hv hefB hloS hhiS h) xs (mbStart xs) hok
 ·rw[hall,Bool.cond_true]at hok
  exact verifyMultiBatchPGo_sound (λhdr aux h=>verifyLeafBatchFast_sound hv hefB hloS hhiS h) xs (mbStart xs) hok
theorem stateOf_zero(levels:Array LevelTopo)(nv idx:Nat):stateOf levels nv 0 idx=varsNv nv:=by
 unfold stateOf;simp[decodeNode,decodeBank]
 have hsel:∀(n:Nat)(l:List Nat),l.length=n->selectLive (Nat.sub (Nat.shiftLeft 1 n) 1) l=l:=by
  intro n;induction n with
  | zero=>intro l hl;cases l<;>[rfl;simp at hl]
  | succ k ih=>
   intro l hl;cases l with
   | nil=>simp at hl
   | cons x xs=>
    have hb0:Nat.beq (Nat.land (Nat.sub (Nat.shiftLeft 1 (k+1)) 1) 1) 1=true:=by
     rw[bit0_tb,Nat.sub_eq,shl_one,Nat.testBit_two_pow_sub_one];simp
    have hshr:Nat.shiftRight (Nat.sub (Nat.shiftLeft 1 (k+1)) 1) 1=Nat.sub (Nat.shiftLeft 1 k) 1:=
     Nat.eq_of_testBit_eq λr=>by
      rw[tb_shr,Nat.sub_eq,Nat.sub_eq,shl_one,shl_one,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
      simp[show(1+r<k+1)↔(r<k) by omega]
    simp only[selectLive,hb0,Bool.cond_true,hshr];exact congrArg (x::·) (ih xs (by simpa using hl))
 exact hsel nv (varsNv nv) (by simp[varsNv])
theorem allLevels_sound{fd:FaceData}(hv:FaceValid fd)(hcut0:LevelImp fd 0):
  ImpossibleNv (activeVars fd.mask).length (faceGoalNv fd.mask) fd.cap (varsNv (activeVars fd.mask).length).toFinset:=by
 have h0:=hcut0 0 (Nat.zero_le 0) (by rw[hv.rootCount];decide)
 rwa[stateOf_zero]at h0
theorem faceImpossible12{fd:FaceData}(hv:FaceValid fd)(hcut0:LevelImp fd 0):
  Impossible (graphGoal fd.mask) fd.cap (vars fd.mask).toFinset:=
 embed_nv_impossible12 (allLevels_sound hv hcut0)
theorem faceLower {fd:FaceData} {hints:Nat} (hv:FaceValid fd)
  (hroot:faceRootOK fd.mask hints=true) (hcut0:LevelImp fd 0) :
  Face fd.mask (fd.cap+1):=
 embed_nv_to_12 hroot (allLevels_sound hv hcut0)
end Engine
end PEqualNP.Outside.L_meta_60253
namespace PEqualNP.Outside.L_meta_60253
namespace Cert
open Engine
abbrev ps:=applyPackedSteps
abbrev ks:=known_of_packedSteps
abbrev gv:=@graphValidV5_sound
abbrev mb:=@verifyMultiBatchP_sound_range
abbrev jc:=@joinCut
abbrev lz:=@levelImp_empty
abbrev LI:=LevelImp
abbrev FV:=FaceValid
abbrev K:=Known
abbrev kc:=@known_cons
abbrev vg f c e:=graphValidV5 f c e=true
def r0:LevelTopo:=(1,1,fun _=>0)
def z0:LevelTopo:=(0,0,fun _=>0)
def w1(a:Array Nat)(i:Nat):Nat:=a.getD i 0
def w2(a:Array (Array Nat))(i:Nat):Nat:=(a.getD (Nat.shiftRight i 3) #[]).getD (Nat.land i 7) 0
def w3(a:Array (Array (Array Nat)))(i:Nat):Nat:=((a.getD (Nat.shiftRight i 6) #[]).getD (Nat.land (Nat.shiftRight i 3) 7) #[]).getD (Nat.land i 7) 0
def u16(h:Nat):List Nat→List (Nat×Nat)
 | []=>[] | a::r=>(h,a)::u16 (Nat.add h 256) r
def u31(h:Nat):List Nat→List (Nat×Nat)
 | []=>[] | a::r=>(h,a)::u31 (Nat.add h 496) r
def u3(h:Nat):Nat→List (Nat×Nat)
 | 0=>[] | n+1=>(h,1)::u3 (Nat.add h 496) n
def ug(w msk:Nat):Nat→Nat→List Nat→List Nat
 | 0,_,a=>a | n+1,m,a=>ug w msk n (Nat.shiftRight m w) (Nat.land m msk::a)
def u53(xs:List (Nat×Nat)):Array Nat:=(xs.foldr (fun p a=>ug 53 0x1fffffffffffff p.1 p.2 a) []).toArray
def ust(xs:List (Nat×Nat×Nat)):Array Nat:=(xs.foldr (fun p a=>ug p.2.1 (Nat.sub (Nat.shiftLeft 1 p.2.1) 1) p.1 p.2.2 a) []).toArray
abbrev ms:=mkSamplesX
def m0(o:Nat):List (Nat×Nat)→List (Nat×Nat)
 | []=>[] | (p,c)::r=>(p,Nat.xor p (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 c) 1) o))::m0 (Nat.add o c) r
def ms0(xs:List (Nat×Nat)):Array (Nat×Nat):=(m0 0 xs).toArray
lemma fl{fc:FaceData}(hv:FV fc)(h:Nat)(hd:faceRootOK fc.mask h=true)(h0:LI fc 0):Face fc.mask (fc.cap+1):=faceLower hv (hints:=h) hd h0
lemma lc{fc:FaceData}{d a b:Nat}(h:RangeImp fc d a b)(he:a=0∧b=(fc.levels.getD d z0).1:=by decide +kernel):LI fc d:=levelImp_of_range h he
lemma l1{fc:FaceData}{d:Nat}(hv:FV fc)(hn:LI fc (d+1))(cb xb:Nat)(xs:List (Nat×Nat))(hb:verifyMultiBatchP fc d cb xb xs=true)(he:mbStart xs=0∧mbEnd xs=(fc.levels.getD d z0).1:=by decide +kernel):LI fc d:=levelImp_of_range (mb hv hn hb) he
lemma l0{fc:FaceData}{d:Nat}(hv:FV fc)(cb xb:Nat)(xs:List (Nat×Nat))(hb:verifyMultiBatchP fc d cb xb xs=true)(h0:(fc.levels.getD (d+1) z0).1=0:=by decide +kernel)(he:mbStart xs=0∧mbEnd xs=(fc.levels.getD d z0).1:=by decide +kernel):LI fc d:=levelImp_of_range (mb hv (lz fc (d+1) h0) hb) he
def mkFD(m cap W:Nat)(sm:Array (Nat×Nat))(cw:Array Nat)(au:Array (List Nat))(lv:Array LevelTopo)(ab:Nat):FaceData:=
 let nv:=(activeVars m).length;⟨m,cap,W,sm,unpackColsNv cw,au,lv,mkLoArr nv,mkHiArr nv,mkEfArr m,ab⟩
def st:=ust [(12,47,0xa820200a812b9040401504579080804a142b010102842a1e820200a842b8040402506471080804a0c2e010100541514220202a02938840401505179080802a122c0021405405e),(6,55,0x2800010a04a05b000002140940d6200004282902d40180085061063a800010a0c20d3500002141901b2),(5,63,0x60000002141481ca04000004283203a401c000085091099800018010a15015507000002142a02e2),(3,71,0x1000000000850520d280000000010a1421c30500000002142a03a2),(6,47,0x10080803603ce4101006c12dc820200f0273504070550657b080e0ca14af6101c154255),(3,55,0x14c4080401b0334010080806606cd140201012c1e1),(16,55,0xc020203c01ca018840407803c79a090080f01c4c350201006c0e9c6e04020258653c58080401b0d8402001d00aa0af006003a019419e0060053034835d40000e806506d800001d00ca0eb100002981c81ea008007404a84bc00c00a609909bb80001d012a13b500003a02942b6),(3,34,0x3a0254356e80a50e5a983843c6),(1,59,0x6000002983a03e2),(5,47,0x20101c0ec0f9c820380f827a8040707307679080e06e166f0101c0dc2d9),(16,55,0xa86240380f817a01d440702f08f7ab2100e07c19c8020101c33832deac840381b863a01404070c70e64029080e18e1c6d431201c0dc0f500c420381e83ca018040703d07c61a9100e16c15c8020101c2b82adec62403863866a01004070cd0dc6128900e0f80bc8020101c17816d),(1,63,0x765431301c1d82f1),(10,55,0x3ab2100e1781d88020101c3b03a5000008487287ac008040a07b07e401008121e61ecf56420280fc33deac840503b86bbd59080a07b0db401008141b61bcf56420281f4375),(16,63,0xeca86260487b07e20000804090fc0f972ba1898140f61d680002010283ac3b900eac840507585da00008040a0bb0be72ba1898140ee1da80756420283b42f5cae86260503e873a01d59080a0e70b77b2a1898140be15e80002010303ec3f900eac840603f86fbd950c4c0c07f0bf403ab2101817e1def6543130303dc3f5)]
def e0:List (Nat×Nat):=[]
lemma k0:K e0:=baseKnown
namespace f0
def c:Array Nat:=#[]
def fc:=mkFD 21 3 6 (ms0 [(23,2),(45,2),(58,2)]) c #[[]] #[r0] 1
lemma g:vg fc c e0:=by decide +kernel
lemma fv:FV fc:=gv k0 g
lemma d0:LI fc 0:=l0 fv 1 1 [(4325378,0)] (by decide +kernel)
end f0
def e1:=(21,4)::e0
lemma k1:K e1:=kc (fl f0.fv 2 (by decide +kernel) f0.d0) k0
def e2:=ps e1 st 0 12
lemma k2:K e2:=ks st 0 12 e1 k1 (by decide +kernel)
namespace f1
def c:Array Nat:=#[]
def fc:=mkFD 27 3 12 (ms0 [(3467,2),(1788,4),(2286,2),(3891,4)]) c #[[]] #[r0] 1
lemma g:vg fc c e2:=by decide +kernel
lemma fv:FV fc:=gv k2 g
lemma d0:LI fc 0:=l0 fv 1 1 [(4325379,0)] (by decide +kernel)
end f1
def e3:=(27,4)::e2
lemma k3:K e3:=kc (fl f1.fv 4148 (by decide +kernel) f1.d0) k2
def e4:=ps e3 st 12 14
lemma k4:K e4:=ks st 12 14 e3 k3 (by decide +kernel)
namespace f2
def c:=u53 [(4,0x20000288000011000011400001080000a80000024000015000008)]
def fc:=mkFD 85 6 12 (ms0 [(591,3),(1209,3),(2514,3),(3876,3)]) c #[[],[50],[33],[33,50],[16],[16,50],[32,33],[32,33,50],[32,49]] #[r0,(1,1,w1 #[6688]),(3,1,w1 #[0x5a109420a40]),(1,2,w1 #[1088])] 4
abbrev p d b x:=verifyMultiBatchP fc d 2 b x=true
lemma g:vg fc c e4:=by decide +kernel
lemma fv:FV fc:=gv k4 g
lemma d3:LI fc 3:=l0 fv 2 1 [(131075,16)] (by decide +kernel)
lemma b0:p 2 1 [(131076,2065)]:=by decide +kernel
lemma b1:p 2 1 [(4456468,0)]:=by decide +kernel
lemma d2:LI fc 2:=lc (jc (mb fv d3 b0) (mb fv d3 b1))
lemma d1:LI fc 1:=l1 fv d2 2 2 [(131076,0xa12a100859061)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 2 1 [(131075,0x1038c1842c811)] (by decide +kernel)
end f2
def e5:=(85,7)::e4
lemma k5:K e5:=kc (fl f2.fv 2 (by decide +kernel) f2.d0) k4
def e6:=ps e5 st 14 41
lemma k6:K e6:=ks st 14 41 e5 k5 (by decide +kernel)
namespace f3
def c:=u53 [(4,0x200000f0000009400805402000080000360000085000017000008)]
def fc:=mkFD 31 6 25 (ms0 [(9772127,5),(5999586,5),(23231623,5),(25416436,3),(33317656,7)]) c #[[],[32]] #[r0,(2,1,w1 #[255859328]),(1,1,w1 #[1700])] 1
lemma g:vg fc c e6:=by decide +kernel
lemma fv:FV fc:=gv k6 g
lemma d2:LI fc 2:=l0 fv 2 1 [(4325380,0)] (by decide +kernel)
lemma d1:LI fc 1:=l1 fv d2 2 1 [(262149,67601)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 2 1 [(131076,92605473)] (by decide +kernel)
end f3
def e7:=(31,7)::e6
lemma k7:K e7:=kc (fl f3.fv 4146 (by decide +kernel) f3.d0) k6
namespace f4
def c:=u53 [(5,0x5000035000002200001b00000094040094008000a00002e0000204000033000004)]
def fc:=mkFD 55 6 24 (ms0 [(3228479,6),(11375314,2),(12992259,6),(1041636,6),(16267448,4)]) c #[[]] #[r0,(1,1,w1 #[6720]),(1,1,w1 #[1704])] 1
lemma g:vg fc c e7:=by decide +kernel
lemma fv:FV fc:=gv k7 g
lemma d2:LI fc 2:=l0 fv 3 1 [(4325380,0)] (by decide +kernel)
lemma d1:LI fc 1:=l1 fv d2 3 1 [(131077,2065)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 3 1 [(131076,3089)] (by decide +kernel)
end f4
def e8:=(55,7)::e7
lemma k8:K e8:=kc (fl f4.fv 66 (by decide +kernel) f4.d0) k7
namespace f5
def c:Array Nat:=#[]
def fc:=mkFD 59 6 25 (ms0 [(11962463,5),(2830312,5),(29654370,5),(17810323,5),(33059356,5)]) c #[[]] #[r0] 1
lemma g:vg fc c e8:=by decide +kernel
lemma fv:FV fc:=gv k8 g
lemma d0:LI fc 0:=l0 fv 1 1 [(4325380,1)] (by decide +kernel)
end f5
def e9:=(59,7)::e8
lemma k9:K e9:=kc (fl f5.fv 4148 (by decide +kernel) f5.d0) k8
def e10:=ps e9 st 41 45
lemma k10:K e10:=ks st 41 45 e9 k9 (by decide +kernel)
namespace f6
def c:Array Nat:=#[]
def fc:=mkFD 115 6 23 (ms0 [(353567,5),(2510564,3),(4726633,5),(7399502,3),(8360080,7)]) c #[[]] #[r0] 1
lemma g:vg fc c e10:=by decide +kernel
lemma fv:FV fc:=gv k10 g
lemma d0:LI fc 0:=l0 fv 1 1 [(131076,8)] (by decide +kernel)
end f6
def e11:=(115,7)::e10
lemma k11:K e11:=kc (fl f6.fv 68 (by decide +kernel) f6.d0) k10
def e12:=ps e11 st 45 79
lemma k12:K e12:=ks st 45 79 e11 k11 (by decide +kernel)
namespace f7
def c:=u53 [(13,0x700003d000002380001f00000094020094008040e0000760000086018025002000380001b80000414008054020080e00003e000040700002f000010200000a800015140000d40000288000078000006500002d000012)]
def fc:=mkFD 63 9 44 (ms0 [(2415122301695,8),(727557652290,6),(5246323508231,8),(0xf060fc51714,6),(8864680786072,8),(0xff80e3820e0,8)]) c #[[],[49,84],[32],[32,49,84]] #[r0,(7,1,w1 #[0x6aa0d511a8234c46a00d201a20]),(16,3,w1 #[0x12ca25897b6096cab9b18d205a40754d6a90eaa82d884a1052036c86d945b10]),(5,4,w1 #[0x37506c6cdc1fcb2871313])] 2
abbrev p d b x:=verifyMultiBatchP fc d 4 b x=true
lemma g:vg fc c e12:=by decide +kernel
lemma fv:FV fc:=gv k12 g
lemma b0:p 3 1 [(131077,24)]:=by decide +kernel
lemma b1:p 3 1 [(4718614,0)]:=by decide +kernel
lemma d3:LI fc 3:=let h:=lz fc 4 (by decide);lc (jc (mb fv h b0) (mb fv h b1))
lemma b2:p 2 3 [(917510,0x303030c181024081),(524407,0xb50e10840d1)]:=by decide +kernel
lemma b3:p 2 3 [(4325557,1),(4718790,10)]:=by decide +kernel
lemma d2:LI fc 2:=lc (jc (mb fv d3 b2) (mb fv d3 b3))
lemma d1:LI fc 1:=l1 fv d2 4 4 [(917510,0x3f69b3f3464cf149a1414526718bed6668972ac70d1d4506801)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 4 3 [(131077,0xa2b945840921141c1)] (by decide +kernel)
end f7
def e13:=(63,10)::e12
lemma k13:K e13:=kc (fl f7.fv 4146 (by decide +kernel) f7.d0) k12
namespace f8
def c:=u53 [(11,0x1c000154020008e0000bc000002700004f000010380000f8000101c00016c00001100000ae000010500005a0000052000027000008900000780000848000036000048400004b000014)]
def fc:=mkFD 95 9 42 (ms0 [(318452646271,7),(189362388866,7),(757401108999,7),(3029578623956,3),(3307108437016,9),(4395900612704,9)]) c #[[],[84],[32],[32,84]] #[r0,(3,1,w1 #[0x6aa0d401a40]),(14,2,w1 #[0x12ca2589fec03580eb28d523aa87b6036ca15505b109420aa01481]),(22,4,w1 #[0xec025884a90b6256a86d44cb20b5412a81cdc2ca139312a86150438a191310,0x1b9036026e485d81bb3b524]),(9,5,w1 #[0x5440b1bb5112822cc4d9909520713142642])] 2
abbrev p d b x:=verifyMultiBatchP fc d 4 b x=true
lemma g:vg fc c e13:=by decide +kernel
lemma fv:FV fc:=gv k13 g
lemma b0:p 4 1 [(262149,1040)]:=by decide +kernel
lemma b1:p 4 1 [(5111845,0)]:=by decide +kernel
lemma d4:LI fc 4:=let h:=lz fc 5 (by decide);lc (jc (mb fv h b0) (mb fv h b1))
lemma b2:p 3 4 [(262149,0x174894e588708e4291),(655398,0x156194e44aca0729622904e102)]:=by decide +kernel
lemma b3:p 3 4 [(6160502,0)]:=by decide +kernel
lemma d3:LI fc 3:=lc (jc (mb fv d4 b2) (mb fv d4 b3))
lemma b4:p 2 5 [(917510,0x1818632901ba4822e3a11a94a524a2250451c602),(655479,0x697a79c8e81c26574b4c59d93088934b678d361f0e0d0e242c4132)]:=by decide +kernel
lemma b5:p 2 5 [(4456646,0)]:=by decide +kernel
lemma d2:LI fc 2:=lc (jc (mb fv d3 b4) (mb fv d3 b5))
lemma d1:LI fc 1:=l1 fv d2 4 4 [(393222,0xed2f2e34a9b92224a903e416608081a4701)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 4 2 [(131077,0x662939061)] (by decide +kernel)
end f8
def e14:=(95,10)::e13
lemma k14:K e14:=kc (fl f8.fv 4146 (by decide +kernel) f8.d0) k13
namespace f9
def c:=u53 [(9,0x8000067000008380003b000000a00001d400000900000ae000020700007300000428080128010101c0000dc000080a0000e400000a5000074000003)]
def fc:=mkFD 119 9 38 (ms0 [(2735344767,7),(80705506194,3),(13089504259,7),(154635506084,7),(241042514232,5),(274617926208,9)]) c #[[],[32]] #[r0,(3,1,w1 #[0x6a80d201220]),(8,2,w1 #[0x4b10b6212a414816a08b5112a21500]),(3,3,w1 #[0x2824500aa02])] 1
abbrev p d b x:=verifyMultiBatchP fc d 4 b x=true
lemma g:vg fc c e14:=by decide +kernel
lemma fv:FV fc:=gv k14 g
lemma d3:LI fc 3:=l0 fv 4 1 [(393221,66336)] (by decide +kernel)
lemma b0:p 2 2 [(393221,0x8294a1821),(524342,0x1d64e1831049)]:=by decide +kernel
lemma b1:p 2 2 [(4325494,0)]:=by decide +kernel
lemma d2:LI fc 2:=lc (jc (mb fv d3 b0) (mb fv d3 b1))
lemma d1:LI fc 1:=l1 fv d2 4 3 [(131077,16641),(262166,0x22650fe72892121)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 4 2 [(131077,176328801)] (by decide +kernel)
end f9
def e15:=(119,10)::e14
lemma k15:K e15:=kc (fl f9.fv 66 (by decide +kernel) f9.d0) k14
namespace f10
def c:=u53 [(16,0x380001d800010140001a400002880000a20080247000079000002280003900000290000148000054a0000b400002240000510000162810028802001180001e8000004e0000b60000207000073000004200003c0000019400018c0000308000066000048400003a000021),(3,0x100000e40000888000096000030400001b000030)]
def fc:=mkFD 123 9 42 (ms0 [(112414196095,7),(1151197183880,7),(349809665474,5),(2612480708115,7),(3856822372380,7),(4395949371488,9)]) c #[[],[48,65]] #[r0,(17,1,w1 #[0x35446a08d211ca035407200d401c6034c06180e201a40384068806520aa4,6820]),(82,5,w1 #[0xb6412c819482a906500a8214c42a8063058a03d401c549fccc10b2816102606,0x19402a805522aa42594cb289634a60258c4b285520aa06d94298055112ca2,0x258c4b28961128215482a815540aa41540aa8096312ca15484b0965216ca7,0x6a0bd535aa8350c5ed80db18b6016c855454b1896136c22d8c5b2095412a6b,0x12cb65954b28b61b6c6258c5cd89dc5888b0a1621fd505a827544ea88d315aa47,4079347241]),(55,7,w1 #[0x150c499294311c50c8a1a7e2848550e73652bc504675522a825d504a1853101c55089802,0x2d4c8f9632a602d4c4a9b9620bcc818a9436539cd8c8715422830441ff95459d504a9912,0x5d89b2936106e409d89b8116402e20dc09b8196396c0dfca8093055e5915b191,0x6c80dc80b0917602c245840bb42]),(6,6,w1 #[0xa861303f9a185c4853e26494c40])] 1
abbrev p d b x:=verifyMultiBatchP fc d 5 b x=true
lemma g:vg fc c e15:=by decide +kernel
lemma fv:FV fc:=gv k15 g
lemma b0:p 4 1 [(262148,1032),(131109,32)]:=by decide +kernel
lemma b1:p 4 1 [(4325428,0),(4456517,0)]:=by decide +kernel
lemma d4:LI fc 4:=let h:=lz fc 5 (by decide);lc (jc (mb fv h b0) (mb fv h b1))
lemma b2:p 3 3 [(262148,536641),(1441829,0xe8c307232101819080c8c3020b04a)]:=by decide +kernel
lemma b3:p 3 3 [(1179862,0x306441085434250d370a814052)]:=by decide +kernel
lemma b4:p 3 3 [(4718949,0),(7995814,0)]:=by decide +kernel
lemma d3:LI fc 3:=lc (jc (mb fv d4 b2) (jc (mb fv d4 b3) (mb fv d4 b4)))
lemma b5:p 2 6 [(655365,0x478c28604428300a18e01),(2097238,0x42d3187a38c73860c183060c1e8a3d2f5da6d4060c181210d02b0a6823c)]:=by decide +kernel
lemma b6:p 2 6 (u16 2097494 [0x40810604183b108a2c5850a74930ca80c081020c186b8642,0x30206acb9a70e50c303ce914503531143060e6699670c1db1860c1851029045b]):=by decide +kernel
lemma b7:p 2 6 [(918358,0x402041f4e352a6563da80408521),(1311687,0x2e16f15d4a108226fad93391384f9a74df7a7509ea66a233069a)]:=by decide +kernel
lemma b8:p 2 6 [(4719717,1),(4981926,40),(4457735,0)]:=by decide +kernel
lemma d2:LI fc 2:=lc (jc (mb fv d3 b5) (jc (mb fv d3 b6) (jc (mb fv d3 b7) (mb fv d3 b8))))
set_option maxHeartbeats 0 in
lemma d1:LI fc 1:=l1 fv d2 5 7 [(262149,0x1431b0d38b095751473b392b190482c1a2b0c95ca24621f40829),(1966118,0x1813b2a67dbc861e148d3a633d94d438ec4acbf8a9bc3a890a965501cfc5943cecd90c5aaa7a69e94889f5c30b1d4a849c587187950131254ca547e3d1889543808d019028397f871402)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 5 5 [(131077,0x9f325c385362c4952645d1101)] (by decide +kernel)
end f10
def e16:=(123,10)::e15
lemma k16:K e16:=kc (fl f10.fv 4148 (by decide +kernel) f10.d0) k15
namespace f11
def c:=u53 [(9,0x7000055000014380003c800001200001b400002100400aa008000700007c000001380001e800010100001e000000c8000072000044400003c000021)]
def fc:=mkFD 125 9 40 (ms0 [(21627143167,8),(43254349571,8),(192144444042,2),(756467772460,6),(828912119856,8),(0xffc0c0c0c0,8)]) c #[[],[81],[16],[80,81]] #[r0,(1,1,w1 #[6688]),(4,1,w1 #[0x25946b28b650aa0]),(2,2,w1 #[115770624])] 2
abbrev p d b x:=verifyMultiBatchP fc d 4 b x=true
lemma g:vg fc c e16:=by decide +kernel
lemma fv:FV fc:=gv k16 g
lemma b0:p 3 1 [(131077,16)]:=by decide +kernel
lemma b1:p 3 1 [(4325398,0)]:=by decide +kernel
lemma d3:LI fc 3:=let h:=lz fc 4 (by decide);lc (jc (mb fv h b0) (mb fv h b1))
lemma b2:p 2 1 [(262150,69649),(131111,4121)]:=by decide +kernel
lemma b3:p 2 1 [(4325430,0)]:=by decide +kernel
lemma d2:LI fc 2:=lc (jc (mb fv d3 b2) (mb fv d3 b3))
lemma d1:LI fc 1:=l1 fv d2 4 2 [(131078,16879745)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 4 1 [(131077,102844433)] (by decide +kernel)
end f11
def e17:=(125,10)::e16
lemma k17:K e17:=kc (fl f11.fv 20482 (by decide +kernel) f11.d0) k16
namespace f12
def c:=u53 [(4,0x38000718000021c0002cc000040c0a014200400060000f1000002)]
def fc:=mkFD 243 8 40 (ms0 [(51878318335,8),(320396914500,4),(623308174089,8),(969654960654,6),(17151102096,8),(0xfe038e08e0,6)]) c #[[]] #[r0,(2,1,w1 #[185602592])] 1
lemma g:vg fc c e17:=by decide +kernel
lemma fv:FV fc:=gv k17 g
lemma d1:LI fc 1:=l0 fv 2 1 [(262149,1032)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 2 1 [(131077,3105)] (by decide +kernel)
end f12
def e18:=(243,9)::e17
lemma k18:K e18:=kc (fl f12.fv 68 (by decide +kernel) f12.d0) k17
def e19:=ps e18 st 79 80
lemma k19:K e19:=ks st 79 80 e18 k18 (by decide +kernel)
namespace f13
def c:=u53 [(10,0xc0001f000000250000e80000052800069000005140002e0000044a0000b400005040000ca00000c200006c000004900001e0000084a0000e400004440000e2000006)]
def fc:=mkFD 250 9 42 (ms0 [(571566772991,7),(2371918905253,7),(1315876881422,7),(1939444107016,7),(2233275195504,7),(4381103372352,7)]) c #[[],[66,83],[16,50,84],[16,82,67],[32,81],[64,49,66,83],[80,33,50,83,84],[48,65,82],[32,81,66,83],[64,49],[80,33,67],[48,65,66,67,84]] #[r0,(9,1,w1 #[0x1c6034c06180e201a4030807080d101820]),(46,4,w1 #[0xa603c9940b283304260c9900b2026302c609840b08120262089880b101100,0x16c219402a8296512c614c84b085502aa06584298196312c214c0db106301,0x7188c314f2ca6d89cb1996352c43cc817e90bf311a62f4c87cb189618]),(28,6,w1 #[0x12a465484212fcd82890d164439aa09e4842881fc5500a9815057baa01cd50be2850d500,0x1b81231024205d8810127606c405dac908b5172a894858]),(3,5,w1 #[0x88212122204])] 4
abbrev p d b x:=verifyMultiBatchP fc d 4 b x=true
lemma g:vg fc c e19:=by decide +kernel
lemma fv:FV fc:=gv k19 g
lemma d4:LI fc 4:=l0 fv 4 1 [(4456452,0),(4325413,0)] (by decide +kernel)
lemma b0:p 3 2 [(393220,65824),(524341,0x403040812041)]:=by decide +kernel
lemma b1:p 3 2 [(262262,204607537)]:=by decide +kernel
lemma b2:p 3 2 [(4325524,0),(4587685,0),(6160598,0)]:=by decide +kernel
lemma d3:LI fc 3:=lc (jc (mb fv d4 b0) (jc (mb fv d4 b1) (mb fv d4 b2)))
lemma b3:p 2 5 [(1966085,0x1018864040cb0a0a70c4045220c50c0c03210880a4402),(2097398,0x3b8521385372dc8b21e1810385b250c0834646181060480c08106528522)]:=by decide +kernel
lemma b4:p 2 5 [(393718,263176),(524839,0xd276390e44c9b641108a0b425ca5412a441c88a1)]:=by decide +kernel
lemma b5:p 2 5 [(4325989,0),(4850294,0),(4457159,0)]:=by decide +kernel
lemma d2:LI fc 2:=lc (jc (mb fv d3 b3) (jc (mb fv d3 b4) (mb fv d3 b5)))
lemma d1:LI fc 1:=l1 fv d2 4 6 [(1179654,0x2809e287a65d5a53dd53a973f09dd2d9a72ae49c7a2273cc7493b1862e2604ba1a17f862b4830f3c444e8b51222345885e21a0642c8150aa43128248a1c032269c488a71444449399031e4408789011fd14c1181104204811016a5c01)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 4 4 [(131077,0x1488441e0d6572b91c70261305814241205012552a9146c84421d0d4532990c7283419cccc52291086a82411c8d681409c4d051289046e842908cfe0481)] (by decide +kernel)
end f13
def e20:=(250,10)::e19
lemma k20:K e20:=kc (fl f13.fv 825298992 (by decide +kernel) f13.d0) k19
def e21:=ps e20 st 80 98
lemma k21:K e21:=ks st 80 98 e20 k20 (by decide +kernel)
namespace f14
def c:=u53 [(6,0x140000fa000004a00007e000001500003b800004280001ec000011400007e000080a00005f000020)]
def fc:=mkFD 127 11 66 (ms0 [(0x9423094201c0bff,10),(0x10580a259710bfc42,8),(0x1604c1604ffc1007,10),(0x582f0983f8525e14,6),(0x260080ffe0260e098,10),(0x3803ff203838080e0,10),(0x3fff00c000c030300,12)]) c #[[]] #[r0] 1
lemma g:vg fc c e21:=by decide +kernel
lemma fv:FV fc:=gv k21 g
lemma d0:LI fc 0:=l0 fv 3 1 [(131078,16)] (by decide +kernel)
end f14
def e22:=(127,12)::e21
lemma k22:K e22:=kc (fl f14.fv 4146 (by decide +kernel) f14.d0) k21
namespace f15
def c:=u53 [(8,0x5000073800004240003d8000005400016e00004090000f3000004500006b800008240003d400000940000ee00008090500a5002000)]
def fc:=mkFD 247 11 60 (ms0 [(0x30140c0500c3ff,10),(0x4aa59293644bd12,4),(0xc0603018ffc003,10),(0x9048003ff090c24,10),(0xe0703fc200e0838,8),(0xffe4240903240,10),(0xff8038380e02380,8)]) c #[[],[32]] #[r0,(3,1,w1 #[0x6900b101220]),(4,2,w1 #[0x338857132c26d84]),(2,2,w1 #[48254402])] 1
lemma g:vg fc c e22:=by decide +kernel
lemma fv:FV fc:=gv k22 g
lemma d3:LI fc 3:=l0 fv 3 1 [(262150,528)] (by decide +kernel)
lemma d2:LI fc 2:=l1 fv d3 3 1 [(262150,528),(262183,0x28ca0c821)] (by decide +kernel)
lemma d1:LI fc 1:=l1 fv d2 3 2 [(262150,135233),(131111,4177)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 3 2 [(131078,159551585)] (by decide +kernel)
end f15
def e23:=(247,12)::e22
lemma k23:K e23:=kc (fl f15.fv 66 (by decide +kernel) f15.d0) k22
namespace f16
def c:=u53 [(7,0x280003e800000520001e6000008a0000db0000105000075800004240003e400000940000f6000080a0000bb000020)]
def fc:=mkFD 251 11 66 (ms0 [(0xb0340b034080bff,10),(0x82a19024592ffd08,8),(0x22c0a05c123fd2c42,8),(0x1304c010ffc407013,10),(0x1c0703ff04070401c,10),(0x200ffe60982038260,10),(0x3ff80380e03820380,10)]) c #[[]] #[r0,(1,1,w1 #[6722])] 1
lemma g:vg fc c e23:=by decide +kernel
lemma fv:FV fc:=gv k23 g
lemma d1:LI fc 1:=l0 fv 3 1 [(131079,16)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 3 1 [(131078,2065)] (by decide +kernel)
end f16
def e24:=(251,12)::e23
lemma k24:K e24:=kc (fl f16.fv 4148 (by decide +kernel) f16.d0) k23
def e25:=ps e24 st 98 103
lemma k25:K e25:=ks st 98 103 e24 k24 (by decide +kernel)
namespace f17
def c:=u53 [(16,0x50000770000089c00029400816140001f400000a80080a5002050380003280004d300003ec000011400019e00006070000550080a2600006f800010300001fc00020100040aa010140a0000db000024600007e800001280003ac00005180001fc000002a00003f0000c0),(16,0x4000036800049300002fc00010140000f6000108a0000be000041500003f000040a800017c000280e00012a0000d4a0000bb00004450000578000282000027400018940001ae000050700004f0000b0600007b800004140001b000024ce00011e0000e070000dc000023),(16,0x480007e0000019c0000bc000341400017a000084a0000dd000022400004b800034140003a000005ce00015c0000a2a0000de0000213800067000018a80003b4000048c09010a00406080100a5002048380000f8000701c0003b000004ca0001540000aa8080055008022),(16,0x300003580004a1c0001f000020d20a014a00401080400a5002018300c012801060200002b4000148c090142004028600009b000064380006580001a18120094008240e00019a000064c0000ef000010300003d0000429c0002ac000150e00017800008680000d500002a),(12,0x380007300000ca40003cc00003100400aa01010480000570000a8380007180000e280001f4000208e0001d200002c70000b6000049380002f000050a40003e4000018e00006e00019070000c7000038)]
def fc:=mkFD 255 14 71 (ms 66 [(0x284891108a088511ff,0,9,10),(0x65343816f81c7e0e,9,6,0),(0x610508492411ff8492,15,10,24),(0x198c9c3487f217550,25,6,0),(0x54824203ff8220a241,31,10,21),(0x22223fe00a2488209,41,8,0),(0x411fe844105024920,49,8,1),(0x1bfe04241144120824,57,9,6)]) c #[[],[100,117],[49,84,118],[49,116,101],[32],[32,100,117],[32,49,84,118],[32,49,116,101]] #[r0,(9,1,w1 #[0x1ae835906aa0d511a8234c46a00d201a20]),(83,4,w1 #[0xac01480cc21b85130a2e104c20b8313062e084c105510a8214842a005300,0xac8250c2b88561370826102a88b80330e26184c285740ac815504a105702,0x1aa4350869907b8517022e014c305740ac8661c2b289540ae2661c4c309854,0x1ac435486b88d611aa234c4eba0d641aa835446a08d313aea35d06aa0d530,0x1aea75d8ebb0d743aec35d46b28d533aa875d86ba8d651ae6358c6a98d722,0x36146b28d808]),(327,7,w2 #[#[0x170a6dd85b89b7616e26dd0dbb05630a862dc449881e7069b8a99ce2c6454c8988e,0xb850ac82e182ba19861308261c4c11b871704ae145c10b87570466144c206,0x9860a8624c4cba85530aa225d02b1898612ec26142a085610a866e1c4c38d,0x9860aca25d0cba8976130a15902aa0986330a26184c215430aa624c4ab18f,0x4c325652ac92e005c395653fe608dc10b8537042e14aba0b82170c6e144b294,0x98613002500cc28980330425084c28554330e2e005c39b8512ca55902b2a7,0x3590eb20d611a82078aa51e33105d08b2115422e845908aa3198230806631c231,0xd871aca354c6b89d743ae475d4ebabd541ae835d4eba9d613ac835846a083],#[0xd541ac0760c6ba8d731f063e186c30f851aec3e1c7c08d611b02358c6c28d,0xd643a8035406a08d543a8435906a09d401ac435486a80d641a4035946a10e,0xf851f043e046c28d823b0a36086c1ad853ac87594eb18d541aca350c6a991,0xd503aca3548ec18d871b0076156903d109ac874816b21d203a4074416c097,0x5650ae42e184cb895413082e10cca8554170e2e142ba09970ae4b480e902b,0x98412a866542b20996132e15842b899846aea15d05c38997370455d45c3af,0x985330a15504a109870ae855d04c38942328415504c2b564132c15d0ab2b6,0x5630ae826184cb09970ac855502b215540ae855d02b20996132e55504a13d],#[0x976130c661c4cb8b970aec55504ba8564332e15502bb09650ae855d42b9c1,0x9980d302500dca8985132425082aa09950a402e484c1698612ec55d84cbc9,0x6b91d525aea75d8ebb0d743aea35946bb1d54baec35d0ebaaef30c25004a852,0x6cc0d203aa4359687d209b2e75956bb1d653aea354cebb1d523ae435d46a93c,0x4c099977ff6186c08d761b0457e9052]]),(723,9,w2 #[#[0xc21184028285d08a121758264454847edc45b9996432c825d04b1897312e400,0x1ae6750ce988d211a82350c6a10d3200715435f15428f153030a86140a8917502a830,0x260b5c38987330266194c3198616ece6142a98b652ac62618aa88b657a8602,0x2e1c2ba0b862eea9dd85c2c5620ac215082b00b87130e2e10cc11987330e15,0x15084c209850aa425d0aa10532330825942a189750aa626144ba09646ac81f,0x26142aa2554130a25d4aa9053252e82e0c5c20954370a1e0cdc21783170c25,0x25504c2195332a8254c4c21584170225444a18b834aa615504c299430aa22d,0x2e185c1195212a8254c4b21985170a250c4b2855437042e155c28780170835],#[0x4b2a9870aec55f30f6e09290094212c415da4c22b841704ee08dc10b850f083b,0x2e184bb094212e465944baab820a402e14dc2996512e825d52aa097512e457,0xc39db8b191437708a6104ba0975aac815505c30b8512ec1e104baa56457045e,0xe529ca219402e80a600b2316427288e509c8039462e8461c0cc4185028077,0x50c8a1915342a6050c8a1813162a604c48c31131230c06150c2916302628e,0xe509ca139462ca46600c3018502ec05d58c2818682c6050c8a9816322c69c,0xb233746280c6610a01163230006510c29198230a05519ca415102cab6e720ab,0xe110b8c5b8ca42f8b2a164807196432a05518a9239862e845930aa3a38aa6153a32ad4],#[0xd439aa8750ceaa6d859ae818fac97590ea98178ca819822cace508b10382024119,0x6c28e3ea00d421a6034c86a19d811b06f4c86a90d535aa674c46a9ad841b0628,0x16ecd50c4b215630ac215905bb3d841aa87550eaa2d5432fd732afd3121fd531aa438,0x2b105530ac826542a91565172c550c2a0a3baba0575132e6616cb215610ac870,0x25902a9854332a815942a18563132c550c2a085610ac695042a189744ac690,0x15442a989650aa86e442cb15650ac415902b1a5610ac8158c2b295610ac697,0x4bb05655ef96232c86e582b2a5530ac626542b2156512a82658cb2a54312c89d,0x26592baa564132c2dd8cca999736e8a5902a18b74530a65482901b921284be],#[0x2b2a564372e5595b9ee495ba8965332c6dd82b2899636e6250c4b1b56416eccb,0x9542aa825945ca85942aca1591e9e6582b23b7cca35650ac895505ca85970b20e1,0xb848b79530a415611cb209940a8707f2cb15904cb056552c855942b215951728f6,0x2608dc10b86372a65d05c28965170825d4cb9096512ea15505c28b8252e916,0xba016442a805908ba015422a92ee70d25d44b299756d0e161c4c38b8733251c,0x1a40b6faa8f596ea86d545ac9359521c6900d4318502a804808d44f38b2215402e933,0x2e1a4c2998509f5760aea15d02b9b9750aa895d02ba85729879762aed28fac8ecfac8d9,0x258ccc2a963330a5e04cba49860b0e26154c3098732e866144c39974330e1b],#[0x2614cc1098792e86590cba098232c8a608cc169749306e5d4cba898312c62d,0x1983af975347986b308ee004c0198233016601cc119806b042614cc10986170c47,0xcc53835c7385c2e8c6600c24198030906158ba2638cba3f9c32239c31385407198233076,0x4c25996932c6cfb07760dec08df8ca4778c843f8c33198230af2e72186628cc11982330bf,0x4cb2992132c65d84c31985330c65d84c3097492ea26584c3199632e88ef30e77,0x4c82dbcba09923324264ccc91984130a565c4cb2986132c66184c25991330c9a,0x2652cc32987530c6614cc3b984330c26594c109922b302608ccb09867306ba,0x9850b30660de9e5d9cba3abcbb297532eca5d94ba0976530a65d0cba49922d30d3],#[0x1a8432846a40cacb903320a658cc33985732b15f32525d0cc10b92d2eb00f306f8,0x61c0c301a82308061c0d41185030e06a08d40186030a46180c381a8230926,0x6500d491a4234846a08d211a4432006100cc1190035205d00cc018403492c,0xea20c31194034806400cb11900348065c0ca1194032046580d201a0032f34,0x987987986132c661c4d3998593f190034a05400d4a1a4035006008d401a423533c,0x4d38997b34f30]]),(644,10,w2 #[#[0x4b1997412c2edd04b22b7432e425884a9096336e4a5d15b99b7316e46dd002,0x2c6859044e2a21b716308f8b2017302c605d08b2116392e82dc44b09b7376c22d8c10,0xb00e7c5d06ce309450d0ba116442ea84c80c1a17522ea45930b1b1646308050849,0x28605d18c1997c4800b111202738b15154a26205448a9113c5408a8214042a9055076,0x2a099425286550c5c22d209a64b58c6b0bd321a42b4c9eb91d4301f8b11cbc610cf,0x5c1853252852e1046eac61bf9317284a61c2c38b810d0e2e1ccba29320a8655081c,0x1286650c2ba0b73330e1a1edc219321285ae0849915420a862cf5420a86e50c4c,0xa86160c5c2194336e215d049895431308550caa1997e50b4c215bee0892f2e225cc69],#[0x2a686795316c665904aa195316c425485b1894332a82590db1eb843e3ca19b9e50cd2,0x26405480a9a57c5448aa115122a645528aa1154228485d48ba9154426405490d,0xa191542262850809911520285854d898d15222e845008a03153632a054d2e,0xa901420265460d0a1015322a845508a10152026445508aa213202a5054d4d,0x2808d971b1819542a4c5888a911622329858d8a0a16542cb44808a9ad1c54d61,0x1a8674c81be240e8f1207278aa381cdd59ba36dc50dabe2a8d1715022a0458109053960728460590,0x2a1155332a89ef95372a915482a9994312a6d5442a9055344fea19e3f50cea118ff48460,0x2c945958b1814302a60591dcf2a8e77941667ca1ac5e54d4eeaa6554c2a919530a65655140],#[0x12c865ccca9996332a7a588ca9196232a400f16502a845948b20153a2c6054de4,0x2eb061c0a9916422ea86198ba51861578c38186230e05c88b9018792c965900f,0x4b8e96413020ff5859ae00a71744138aa01803738b1a1533338c00f9c5cc0c3b1752308459066,0x4c219723308660cfef2e46679652c3cc0895112a634f5830b0ee55057eb04161dca1893e60425,0x12e865cc4b9396413080c7d7203f89901637539c8385cdc9bbe2a8ccf1925ef8bb26dc48125f284a61102,0x4b19953530325d061f308660cca98abe6064b9297172c825c84ba1963130825901c,0x4a99982d2a66608c0f30a567962d2c8e58892f2a465884aa398232c4254877f2e8e60c68,0x4b9998112c266044ba096112c866104ba1964130825d0cb2095433086590c8],#[0xcc018341fca919543efca9b96592c7a5904ba1c9e548dcf2c2e6044b0998412e8660ccf,0xcb91840324465c0c20198028606140c88193030205940ba016402ea06590c,0xc08191230446480c2917442e806440c0816302ea45d00cc0184030a06490e,0xb2419442e285c40c2a19582e245c40ba8183030806600ca116302e805d514,0xca116302e2460e0ba317542eb064a8bab175632e05d48c88185032e064d39,0xcb8184232005d68bab17402eac6548cc0171230646548c9c17522ea460955,0xba018702e246608c3819422ea06100c38154232e45500c00194030806596d,0x30c05900aa117402ec06000cb8190472686590b281966338ba3198030a465d73],#[0xc381902328061c0cc2176032406400ba8187030846600bb41702300460193,0xca019022e005d40cb8176030486000ca8186033045d48bb117502c805d99d,0x33046160c2937486ea4dc91ba915466e8c6600cab5bc5d40cc119802ec05d1a3,0x12e865d44c2997412c89ef99312c6260dccaa27ce418c33a1c6540cb8194632c0641c1,0xc30185035005440a9bb3e6174c2b99e609abf2c8c6799155bcbaa9fe594cb2a96392e865913f,0xa801a0030c06140d41193032c468c0c28143234e06180d181a12342068dd9,0xc8017602ea069c8ba8176032e069c8d491a702e846980d201a9034a4611de,0xc20186230c460c8aa0175232006980ca11a42328450c0c981a0232e0681e3],#[0xb901a402ec069dec]]),(229,10,w2 #[#[0x28404c4e6e2846ff9212eba9912bd4c829888bc4c88993132826444c8b6e3064ff13123f89889fc4c40d,0x30a25718710bcb98943047cb98963017898b13122624971311f38988ebc5448a883dc50d8a1a01c508ef,0x30e06088a9918722e206040b1813162c4c61c8c38183230a2a7142230a46104a,0xb19182030c45880c3817622a4061c8c2815302e4454c0bb018502c645905f,0xc20176430e060c8b08173030e054c8ba818302a605088ba81622306061c66,0xc08187228606128a99181030e058c0a8817362a8c61c0a98164228605d46e,0xba8171028606040a9935386a68d491a9b13222a445c20c3818322e6058c7c,0xa8814302ec058c0c09143030205c40c28161828605848b9813202c485848f],#[0xba618202e65f718202e645d50a1816462e245c48b895dc5450a8917602c6054498,0x2c886180b201420306050c8b2019702a605d00b1916337bca1951e60ccc0889c594c5,0xb0919702e645cc0b0917122e8064c8b90174232a054c898814102a60644e2,0xca119622c645900b19143028205908b0819702a605cd0b9816122c805cce9,0xb0c164028446040b2119102c806040a09164032a45900c901520330454cf2,0xb0116302c0864d0ba918402e0061c0cc2174032805848ba8153028605d0fb,0x5488b211520320048104]]),(17,8,w1 #[0x2c045080b8b142026405d08c1014122a445098bb215302ec454c13890a12109,86801])] 3
abbrev p d b x:=verifyMultiBatchP fc d 7 b x=true
lemma g:vg fc c e25:=by decide +kernel
lemma fv:FV fc:=gv k25 g
lemma b0:p 7 1 [(262151,544)]:=by decide +kernel
lemma b1:p 7 1 [(4718630,0),(5636199,0)]:=by decide +kernel
lemma d7:LI fc 7:=let h:=lz fc 8 (by decide);lc (jc (mb fv h b0) (mb fv h b1))
lemma b2:p 6 5 [(131078,24),(1048599,0x962611c3918854a6e271d088348c8450484b68869d0411)]:=by decide +kernel
lemma b3:p 6 5 [(1310872,0x5d0d38e8284696c34d394232858d201a0a0831508598202)]:=by decide +kernel
lemma b4:p 6 5 ((4456758,0x8a2a6a085a28a9a8216)::u31 8257879 [0x2b21328a940000002aa,0,0x6a80860c5000000000,0x8c646808523191a02140000000000]++u31 8259864 [0,0]++[(7081208,0)]):=by decide +kernel
lemma d6:LI fc 6:=lc (jc (mb fv d7 b2) (jc (mb fv d7 b3) (mb fv d7 b4)))
lemma b5:p 5 8 (u16 2097159 [0x5060c083070018a16003142901850a14084340802,0x306620506141c4e04ca2c52050a2830780030c290a8438109a]):=by decide +kernel
lemma b6:p 5 8 (u16 2097671 [0x142830614183060c1830700c1328b18c00c143860c08,0x60e018065142850a0c1810204283060c28]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b7:p 5 8 [(263175,251659816),(2098216,0x185c24429d307a7d7c360314ed4d56ca2a8e9ccd5e1e0319910ed499d0eed7fb84360ce1da1c2693aa3dd3010750e9044f16972b82182b4a5b6f444083f4f58db0db0f44f48db54a2c22f22b22a50287bde4a150f64f74f6414f4cdc4d952777985d3cd05ad02d49948a1852228f0412080c)]:=by decide +kernel
set_option maxHeartbeats 0 in
lemma b8:p 5 8 (u16 2098472 [0x4eaf119c704a45f0d5088e1e158d27117c2d38379d173cf5125086210387253453286c4830e4ac4650c3e1a218a8a919,0x3870304259e2d387c3031c92b8c0a814090a2c61d1af79ce8d4a46a8a0a93ba3f2876e8153b1c19f40a8ea8fa8f16919c39282e9c1]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b9:p 5 8 (u16 2098984 [0x2b320c5af4b610ca04a2b163030e60c9c89074682c572a10e0d01944340b30c2251a2c1b241b61bb2cbe116a05acce60a4ef822b427d1a1a0634220aa10aa,0x4f79d0a0cb27fc7e705840d902da862850a1ed03142da6ce5141850a0e53288483a1eca0812]):=by decide +kernel
lemma b10:p 5 8 (u16 2099496 [0x818d24e34240c690393953a75a74ac42054898452860c1ea3230eec04a0307509fcc4e1a2e818b8216081c,0x203210990e3042effaa4ac07bb1087c05286c86191084203261c2a]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b11:p 5 8 (u16 2100008 [0x77a19018de80c5a05993195471226472223459bd1bd47546a53155fc745b23b17da81767bd2bd3a41bba5ba418940a166e46fd19c85919884d499719746745a43c656a2b8b5918b4ab5f09bc90b0d9697dab62e6891fa14643c402182823,0x76686628642120630c8420321a2406d0a434c7f2995081479]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b12:p 5 8 [(1576232,0x2101d9c62d9862f7a2506882522d23f6b8143f53593f35305619b6359bd1f9a95eadc1fa2cef872d40a430),(2100713,0x34d0d6d34d94a1b32d6cdad13b134b486424a90cce42a33529942e129430ac13488292955432cc780a9b985c3eb3124549927c21820926c20820f417076fc88c18c85b133d13112d12e94cc54c5cc24c24a4f28186a)]:=by decide +kernel
set_option maxHeartbeats 0 in
lemma b13:p 5 8 [(2100969,0x36dd5e235f370ad3a6869d3832eaed3a3c68db5a4473fa2ee3ebc5a447a3a32d7496c61b19d16319ab488250d05e51a485c3e468ce42dfe8b8fd3096e0f2b8fd2c92efea72de04a6aa1c54dd4434f0bea25a39760882),(1183721,0xe773771b94d86d26a44b770bacb6d15a121e94b5bd5bb018418d4896f61d57a94e275f6569d39f1a7959d3892ee4478d95d16ab4aa18d9cba2a14ba5a1dae108a)]:=by decide +kernel
set_option maxHeartbeats 0 in
lemma b14:p 5 8 ([(8261751,0x2318321396c42a82085a8820eac80ca4e5b10ba883168ca0a84ec80c7ab20329396a2083a3283212aa021e8c60c82e5ab20329396ac803ab19328b96ac803b2190ec8643b2912b0216ac84ca2a8a087ab21328aa2821eca44ac085ab20329396ac803ab20328316ca64ac0c5b2982b0216ac64ca0c5b2982b0216ca44ac085ab10328216ca44ac085ab10328216),(4854375,0x2982a08216a60a82085a3283213aa031e8a603a3282a12b2021e)]++u31 8262328 [1,0x290a0e0a4283800000ec443832912b0214000ca44ac08502b020e,0x2ba03a831400002b980eca443ab980eca44380,0x390a8e00ce6438,0x39828e000000000000,0x2ba00eae803800000]):=by decide +kernel
lemma b15:p 5 8 (u31 8265304 [0x33993b1294032928e00000,0]++(6824504,0)::u31 8266617 [0,0]++[(6170457,0)]):=by decide +kernel
lemma d5:LI fc 5:=lc (jc (mb fv d6 b5) (jc (mb fv d6 b6) (jc (mb fv d6 b7) (jc (mb fv d6 b8) (jc (mb fv d6 b9) (jc (mb fv d6 b10) (jc (mb fv d6 b11) (jc (mb fv d6 b12) (jc (mb fv d6 b13) (jc (mb fv d6 b14) (mb fv d6 b15)))))))))))
set_option maxHeartbeats 0 in
lemma b16:p 4 10 [(2097159,0x43486747a1e90ee405e198f168f506a48f406a487ac5843890ea4388454a51a81b08ce2c2792b413d21944aad28c4259290a61349382708a22cdd957373009c01f008c01b0abc3766ad19843242554b1e017843e087919e2c78aaba522e0e603964892947e134076c12b0fab42b20328316b45a0dc17842922d17831454e2d1683305a10848b45e0d512a0da03758b34c6ca44ac085a82a514838a211e004),(1048839,0x52a8710c292a84aa838a0c203880c092a20e0830c8b0c694d253818c0630949252818c521f525a4907a60305cc1531ad064cd217d238813518298321a2d1ba46c093246c8dac5a392724d4239c8e3238c4d3139142b20329396b2e290c2b8492cc927207f8cb8a0295828888238e07c)]:=by decide +kernel
set_option maxHeartbeats 0 in
lemma b17:p 4 10 (u16 2097544 [0x99f63e51ca18e6b16c74a494072241c94654264a5e40e95a0ad20b0310ad2c7f64819a561fe62c589271fa08e625162c0ea515ee3c577b6b6c63b125043c136243b65256ca79850a9c2a8b494f6b661429f0d6ad256db9aa313e14e8535a952ecac4d8992b628cdf845e018806a195ba54bb5f6e2a8c4e8a138611586be114a96063022cb4f29e6f45284b2112869e1134316629ca58a960c89046f20258e0b6,0x6260409884318c6210842022d820ea]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b18:p 4 10 (u16 2098056 [0x8427818c020e2d96afb802cccaf81144e48c289ab04e0f50ac01d22d96c3b80647cb080d452104649eb52c0c6045904e8ac21c025246043b0360fd0880e916107a06b00638b4061018504dc05301450c0850bc13304c50e0e8d33022e040f2,0x61880b19a03c495fa8bfc1d700a94a69662494ae9e14660c460821a828a8b02a019450bc0140025142c0c80050e895a0b5d75a04cacc4530f48a5128108849c5a2b01910738b456d05a8b9b29a79e013889c45a1108e03e2158112c5a2f432cedae953c10f041cd5f1e534a2b676cbc069233c6597031cd0cd206d1284f0252286ac8898828c0c2e8e105]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b19:p 4 10 (u16 2098568 [0xa312d883d273f901e08b89e78b03a37d5cb531b886a21ac92021bc95c26a486ec8b0430c46c27088695a5258655d2db61d203c8b928948b4225ea903a07c32b9964e3a901e4e6132643ad5288c0e81e716d9ddd9d105a341272490bc5a2d43ae873b09485648f145b677324bd0e8330b091e287a22d9bc0525a8641a8c3c103c585302e8bf043413ac5a350a8a2d17b596a272d04f414533cf16895acb2f0229a2a069a2d18817090e286ae049a928c827018318e13e,0x4af1a0586149e1f9c582933ca285804c091450b04a0094582b0fa1fdd5b231f183e675599161f2a905688307c7160ad28ac36c26ac8064a188065859b06356e96eaeac989373ae0db246cf1c239016552dd5b793305e76224d033c0b314a1f0b992338b1aed546d38f0478412a0aaf869b8691063786175]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b20:p 4 10 (u16 2099080 [0x3601061b05e41a145605083328a1428506142e1cbc307a104a0e81f126e0a88b498b0c70e5e2bb535e47b525833eb4831172920b0f880f28b77a4145c47f08105a08b202928818b,0x40de898909140229406c1cb0825161c587bd4c623186b142830604281020e1b8c186b0d8a184b402390a1ab]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b21:p 4 10 (u16 2099592 [0x14121048514183e0a58292860e80b202ca1d8a2338a8040850b0ec62e16a3f0429a33f74413520242d28a04182b5061d2,0x983060cc694a36947290a907069ca193c54ab116a4f9d30b4268d90178255a43d81382060e691604105651603305c51782a60a8a182b5829d0439b]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b22:p 4 10 (u16 2100104 [0x1722dec3910b725a09c1e82e886e046b1669c1a6548530aa0d9c58170920c9c581b07e0b221649c6044d0e530ca16c1a0307c09d01ac09901a90f90ba07d90b207d2281a43781e243581e48a14186b60270a,0x2188c5a1f0ba0d1c5a370ae0c1c5b76ce4952b9b394c4d9d2b84fb67499c662656d3527eb3a2ce3a5a96d23c1d102114bf9fac8c223b30b0298116d7697b3f182ec01f82c696053022cafece231307165dd3b272f8ffc2896947b0443d8472dc91ac3ff09d8a40796a415905984fac596436b790b895a54cac2b2eb7829d84930271183a881ee]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b23:p 4 10 (u16 2100616 [0x2f85f1bde76020ef3702383d9d02ce3c6338d8c36118c63610d87a4fea6ff965c2049bf65950817a03061c1e24c0f766a2c965a41581c50e88c0f28b44183e28b0c06086c3049402408220c,0x6098472fa91ac753040c4930d5c3ea6804995060c98be2a30a862a10a85b4c71b4ccbe732a5149d23309f3232b93bc4ec8a22277293346854c16644c62a43a87850f8256094a186c48271a]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b24:p 4 10 [(1970056,0x303853095dca412489fec30e0c488ac690c3623792d623994084b5629584d613228b36e6cdf7636922cd0e20d93c620f93c634208384f222905a316edcae2a4d8a073065d4a8462da904e10ca1e0a703d58b03613d017820245c3f6fa0fc79851509520908ed0493070e5871684c60c9e02951a414),(2101369,0x27512f84229d31d4e79d319e234432d4b358f67b4ee8bb112314e28a651c98d21d29c94b476be22464c6f3929a3a6b29afa1929aba393294d69b4115c21a47a6510e99c110916cd4908cb179216103765630461a858d1e3498d163438d0632b830e0c194b4769f9a3e6779a7e24799e78b4c631d423a538e24e138624d22c5b1b1251ca42a4591a091bd8c70a721247c)]:=by decide +kernel
set_option maxHeartbeats 0 in
lemma b25:p 4 10 (u16 2101625 [0x622c4992a82db1889512520b4d8e1aac6add30261bbc5817105768f91d721bc817220c78b176c1d707c0ffa6499f33e2404e22985a80cd9832b5502d35520845c3530ddffbc3792bec91e7731cee71189822cee2c7a2120a3d84cb51399daaab376c4d1d0997aa83308d2cb139070352ebd56bbb5faa6449473a06888b4e638c47850123d2e8d71c224245c7591b2f57ccbf54a704458a0cdd02a108748a4c4,0x2183ca51b4a21a12510d0963eac55793e949432824ec594a58f8e7278e955c691cec749d3a52f8b45492710f894e1b522e23c2969637490e8539a5e1ba2182a1924ea]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b26:p 4 10 (u16 2102137 [0xca59cab7629a94ca5ca7f4a276b0794ee44aa9e6b69a73730d33a4d39b854c34e0d32b650a9f3978aa4a4e689e54ca15eb25cefb5b2578f27a4ee951392287152b434c21a59b925666cf5a28984c834008acf1238305c58b912d1faa19b05f5a56c9ba54ad93771543a131d92e010768e534,0x8ef904a57e4048e85a59f267f9d027408b5c7430b722da295d6db476289b209c4031d6c2dc8679a5b4c1d5e2bacb6271495c21b886898f73e5a5789671d6d213684ce12e84f193a045ae52b8f2a654b0b5c6589ca7b4b0951138a3b45be8e4c2b2259631ecefa9cd38512b87a3caa6e15651657c5245b70a64a4ae8a2cb9716494aa986e952a9f162521653cf35ba78cab5a072212e4847a9856c]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b27:p 4 10 (u16 2102649 [0xcff3de60c999d314227f82660e99a49b8a30edc13694ac714a1633a4ad1a60fb6f25e26c41f0ecc3b50dbc12f349a996b3ccfc693d8eb6a4d49013032ce549f53b197968fa6d67d99fc7618bda7618bea2fd9d88a582c1135ac04d597d3eda266587219e19ee9752c14d68f97619d7667197f6879879c6918bdca580afd1fd9c52579879c737868a2fe62c568f6ce992bec3da2bed48af1e913738b2e63bcb838b8fe75147e4752523c4bac793a4a45e4008e77a14e9027b905cb,0x4c89925435eebdf0f743de9498b0f8158d1c98722a4085037943986cc3f2bf43da52f570df42b1c5c1f88ec8d31e83f9e1e78b9e3e64707521d6e9922b34c19cf13a248859a0e78a4698970efc3bd034ad30349889910343b9908a4230eec13130c99f27544f89f20ea5a4a71a2eee0c60a]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b28:p 4 10 (u16 2103161 [0x26248cb2a1198464114270e654cd2a4cb93e5499962665c9e4a122d0da66473286420324c71b4741b4748b7318e932264c593a02f982a20e63b,0x1b10e0a895648a0a659d167a80a192880b88fc23ca02623d08f0ffa61ac0712ad92434cc3130cc7f6403100c365c4b512c47f2402c4b112c23f4c276991ff47fb20088021a6e24a8924801892224b20e103b8321f887eb934c1719344171e81e9f5496218e2946acb152dbc5792dac57b52b9331b0b9715cc572c8d3fa96fe2c30ed25bd8b043b5e8499c4651509f323248a03a188c61b03239efa0c673]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b29:p 4 10 (u16 2103673 [0x11dd8d428b206bcb1807167cdb08bbd1271f3cd860ec43b453034d7b2718ea06a87ea20a87a993c1f187cba61f8c94ecd20d512b1ac44bbd2d553684e187e48f19a882a70987d21a56988ad4c65a8529a9c1fd87f787812a0c7f8bdc3760fe4373c3a832ce30640bcaf50f2d0e3ec5fc77b86c4a47ea67c369c5a8b1871dac2d1291da3161f183b61aab40b9df3ae7b9813d4a6e6a450182a2827c086a4,0x9a106cc45470e42e286214e2c8418e1714b10a5171531165169e548910c45245c4f7de41c89621d62c81cfd41a7bdd29733b4965491e696624b48f9db6aed0c4d6640a01480a864c1872849bb0f45167b237ed32520b87c10f0d221dc61cd8cf940a5dcef4995a99f72ed04ba32e27824d6f49033633fd058f13b9263e3e58809a03240d12846c3]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b30:p 4 10 (u16 2104185 [0x14ba2414561c08bc28f156351438ae4359478b11aca3e338a84351c30f36641945a8cc46145621062cd118f23a44145c5736a43b11a916a048b90d023a45c59236449c591922988e81c523951584a3046d3,0xa91c38945a93c23945a794f912c38a1741505a055ea4af4f54e5b1f51424a6c58ca99e280d83955d3ef38ed6c93402b84a9e9fb9c66265ed9db3be749f92ada816a4f8a013ee5613e98b3352c2cb1e724e97dab9cb2e76f9ca626da8499c4c5119a748a71c0a38524851a84a4027c846e5]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b31:p 4 10 [(269689,0xe2518942878b4618),(2104730,0x6789f33ff2a4f2e96fa3e83b22d99f3de73ce93c4a69e977a4f63ae6999e80cfd9e653464c0d4ced3e27fcfa9e8d4014d8f4e937a46c8e38e04a4fe89c226fa3d724b23d524b7a548552274ad878148452234ac8784533acec9c3133c4eb07635a7194cb92071df877a480c77a1df149c791df1ed47161dc91db1ec47121dd329d137aa802a0226083a1a93de75cdf896e25d897225e83ae25f9a6726935239e38129379255490b243a3970f3694e29eb3ca7a4e129c1ad3b6784df6955a4449bf8f17a6325907d2)]:=by decide +kernel
lemma b32:p 4 10 [(532122,0x141b2e504c9d931271897ca3963f26940f1e4e4498aa48a9160e963ec8e79a65bd0590672d4aec7e91d0f4c7f399266a9f2a3f83a88ea7a113e0a812)]:=by decide +kernel
set_option maxHeartbeats 0 in
lemma b33:p 4 10 (u31 8265432 [0x30820ee2083ac2083838820ec2083b2a00eca803b0820ece60ec085b3983b0216ea843b3983b0216ae8603820a2aa,0x3992b10a16e4283b992b10a16cea0ec0c5b3983b1296e860382ab90b0eb90a0e8aa88a8b8820e]++(6169272,0x3982b08216cea0ec4e5b9938e39828e20b0c2708265c1828ee60ac2085b90a0e)::u31 8266665 [0x80390a0e3b280e20003a180e00e8603a82ea283a,0x220242190e00800a0390a0e,0x241928e8aa40820e222880,0x208000000000]++[(6826857,0x8802800000)]):=by decide +kernel
lemma b34:p 4 10 [(5385386,0)]:=by decide +kernel
set_option maxHeartbeats 0 in
lemma d4:LI fc 4:=lc (jc (mb fv d5 b16) (jc (mb fv d5 b17) (jc (mb fv d5 b18) (jc (mb fv d5 b19) (jc (mb fv d5 b20) (jc (mb fv d5 b21) (jc (mb fv d5 b22) (jc (mb fv d5 b23) (jc (mb fv d5 b24) (jc (mb fv d5 b25) (jc (mb fv d5 b26) (jc (mb fv d5 b27) (jc (mb fv d5 b28) (jc (mb fv d5 b29) (jc (mb fv d5 b30) (jc (mb fv d5 b31) (jc (mb fv d5 b32) (jc (mb fv d5 b33) (mb fv d5 b34)))))))))))))))))))
set_option maxHeartbeats 0 in
lemma b35:p 3 10 [(655367,0x18b86938a78f1f787db1f687db5a08c1482702a684d19a8c03303ec0a3022c6a31a30813014c6871d5075097d207ccd81d03266101e402919a4061199877dd2604c799331600380060007a120c10002),(2097240,0x2e5c987f10d33962510115e4159054411cd5c4235cc4252f20e0ac63425a530848364b4279d70925752c594ed9614ba56a52580da75ced2a04f686839c10b)]:=by decide +kernel
set_option maxHeartbeats 0 in
lemma b36:p 3 10 (u16 2097496 [0x8014dea3543c12f04ec137000c13f04cc51b137ca5fe89b00ea2d51e00f84de1279fee12b951e51729536a540089316604d38a8f32aa15525dc3f94c7142e22e15285061508505872f65d4a28812e78c6a0318c6203262cbbc490f652e2358b2f65e4e8bb12921f4b4e02a8c260288c2b8a5e594ec2620ed7c2594b38695e61491e04bd45a7614664161d5210b96f78a85421784044,0xb2d002769dc85075c0733b0244599f58669b188c3632bb0bb5d202c6e8d516eaf4d2605181568e1960631986ba3df977ea60280891340c10112d2315568bf162a9901e5139184430f30554823014aeca03ae0188532c81025648c3254885ec60e690086922b12c412228a25210784da00704d8006a3c48a9d4fa00c4a81713e6445227401a13a801a1669fea16a9138a541c0020003ba180eb17221d49a8100e0445a899306a25508403293126340a8b71160223f5825c4588ec29144ac23a44bc01d09d8274007316fe4c39851620644289700a2296fd2087c02818054]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b37:p 3 10 (u16 2098008 [0x27ab022581041d4a938756722b7139c56300cd493771a6d5049f96a31bcd597967608c108ab04ac37347c630c23f49b769a5ec5ce3ea8f9c615814203e63cd99b96970f4d697566a02c5de1f71896057293d08052b8820eb85e6bc7a882443e46b46b615311f0bcd88ed3ce23c40bc6ae1551166dcd9b558ae514f99571ba07c48c5fee2c799538a2545a2b2f0563244484d0bedd25562a94f3e267446c3931d5c604810aa4db9b58a6524fab310523144384f855c2f991704cd6c571aa07401a22208948d663e099ab8a609c5f8073ade2871d1102888fae384,0x8ff10c510b839c0fe442a0e6f1706592e27a20ce26f078627989b41e26905e47db59b182fa0b823e1b5836220ba1d7075682c87541d43fe2c7ac596518e1c1ea07a88b38dca3708e141e98dc23736905a6be08b2b50441af10470f983e1410c3e20f994c15446c42f10571b546ce0f2446b1b446ca0f371ec7d1ebc3b91eac3bad279d8e83cf8fc63f1645ec6c42a569c36328f4e1ef1ae23d187b46ba28491720988b684d88258b8b6293103c3940e0b1641941e441e46891c399068c43820b3]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b38:p 3 10 [(2098520,0x13ce795ca9a73296c17036079e5c625186c621186f149cee2720a98764d443bc4351fb04d310c47ec47c653a4a1ce8959682034658af04ebd3184e7ae911841ceb4c618c4a1e2f920c4b345ec482c3ae1003c0d0749cd8be72c94624589368b87272312acb7a526dc43710d71b746de1b706db1b646da1b751e884c1d207ec62d228b0c8291b846b),(919128,0x18e6495b38ed64e239c24b1b3c1da09286ce076e41290442491b341d990424104fe84f1bcfab9f72e054678112bb8ace4a38fae8df9cbe73f80ae19f8ae11fa4f9ba53de0640ba3e6a1ea74a80ca3dea9746e6dc999f32e04cadc2af0aac2a71cdc7470cbc33f0ad0ffa4f596974260a4a7a4b9b9d732694c86b030f0a920854820bc)]:=by decide +kernel
set_option maxHeartbeats 0 in
lemma b39:p 3 10 (u16 2098889 [0x66aa155e09874a1250e6dafc4c5250b929a53684874a694d684d0824d0a3f24d49092422690b8684c7d426995304963ea625631a13c26c7b42296d2aa0ef2c7b3ae95c224b4ed1a091e870f9c948e56c,0x285c490f285121452287c4528ca1946cd03140f4fd708b42113f4c229085316fc43be14d85348a142870a1efc416c5161ee3694529d1f1a16085878a1428711165a2]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b40:p 3 10 (u16 2099401 [0x237420d775728d30dcc67344ecad3576c8d32b9917276b4a2e52573c848b6262f4c7118a0f464c9f55f26eb9aa94548622190a38255cab9255091511fa6b1c0312c9fc217c867c790860c4ae686a919129fc1b2915246a44f1468a53ca77075a4c4907951c4dde86c85ae7545ad88745222644a9f4f626d1283376922547ff84ac13c4beb033022c25fcc85a96d6d3a8b91562ed0ca9152eecdfea1d068a25611c841e12685914fa6b4a27071a48e51569aef61c48a1f11a9e5dba9913a86c184b251fd4b1d172c75285ac1304be2903c3f9492a123647d385b616de1a320871286ecca9ba05fd,0x614637ca28723746387b8571e85da18d34461b7e4a181f98f36ed5da7d6da9ed2526b3349236c1ea2994c2f1e63e475d5fa86d1d25c071be31d0cca563ca95a28b41b8962259845a29af6b3ddeac946a30c18895e22b8af622a45ce11a8187a2e09cadabeb156aac7596eee028d917a0d441306ac1ad157c40503640bc27f4d6b46e8bc1c89562b5846e1178a567ad34760ec4a7129423af4cadadb2a56cacd78635d1583341e2298ada22881ae115841c43e992e8e3492c8ea5323ddca3cd283486c8db5b28eb1c08cfe30d490061ef825f0c13581981161b290b1406ee24ae2467d]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b41:p 3 10 (u16 2099913 [0x70b0e1fd0f6d32f450f0da44bdce3535988fb38c4d6223f91cc4897f9aba4931a766ac924469de449c5783281e6a71a94a059a946a62841103e2d9005170a5fbe1c607148a0c3852f851682ef8670c,0x58395a542f3bac2150ad761a57b84241c9dabc437aea76af9a3a751d02c221a45760e999283a7856a4e605761589399a6659315ca09885c964692598ab73124cb832dcd170e70d14ad9d0b9d308b17a8b716724]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b42:p 3 10 (u16 2100425 [0x7c4f113c2a14e7c9fe27ec9fa27eb6c4ed13b2a059439bb46535afb0989897966cd1d4dac0930cb4cd7602bdc2527c169a369a57faf909c98568a4b0b5ff4657e9df4c295650193e92ee499125b94b0f9aec052fa5241a14d44bac5098223a88ae3a669a634aca692613a4e260c982c93893124aee9722c514da4c225028d37831a02f014c10677d,0x16cc6acb9f79a68d442a55edaa74e5cb9a9541640f54d1c993154c238b698b0cb152cb690b935092948b47d41c65a19658b81efa6a08837fc8ba42a19e381061ffe6b685dc11098c66b485d411047e70f30e2cc6d28b12c4822f50a4889685cc10e0482171043c930e70e2dc0d7c7506a3b1d11efeb178853c321023c3fbc2ad275823131e4f130aa49d208c29f148b4e5328c165308c15a039e532b94b832994b5b3507ca4329076bbf3c48b9e53e8c8c4f594f232113d9b0f3a96c604793]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b43:p 3 10 (u16 2100937 [0xf96ed4eb5cfb74a66d3e4a679e8c4c1960ba629c0daf32d56d9531f6905e7b9511624d2ee357ab0c89b8c4c32d86c254853e98270f6bccb973a2dc4ae3eb87deadf9e8e31b154e4b586b233043e98af03eb8cb52aa21459aace8d6a7b2200a30f0cf657485e0ff9c3ac38b32ee09d719fef54588b547cd1f155d51858ae31a0430f438758716e29be3acae85e69a154e2652cc2af22ae19f15cd8b8aefa6b2cb92aee655e99913f228c797154c4ab698ae5544ec22d205217da2e2995313523661a962eadba34e0a9e4a6ad9811569d0a95d5579ee6d61a8e549b53566aaa3d31e2ac8aaa11e7b0b3e071a82f0a2cb8e7a5,0x23c56ba7250ea418533d3418ce10cb349b34123aebad675ab13d3a2a1ca1761d920bc5bca79e48319d633847e2daa8f74872cd4d2af9a92a7b31cd2566a96ae3dcfbad953da5f43d1a75a7af1cc255ee596f2c680a9cd4c53a58f2f264466ccab1d482b477ca5529a9fc745693f2b2d4b63cda77e7298d37a477ac95310f569e31d06a653a92d4df396c6a2cad75a79f77aeb3557a7a92fa4edce731a574b537a6b4558a7e939b52b4d3b49c8e969b2adeaaad501294e73d8d18a05acf4f12743a0b408ad4067db]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b44:p 3 10 [(2101449,0xba7b0aebdd6b776c19b4438d9b798bb1aebd91640d9bc6b199d766462aec1897627e846522ec1b23756c83372b14bec9b2175280335ed64b360cc83200cea545b7d6c680b50ccdf33630703203117615bfb6d3827f737ed61337fd61336d0dfc5850706c70f386f1f50995f532f8d2b50895f132e8d2d52f154f753e72438d414f653e32428d44d3923aaaf9aaa6631a6648caab66a8998469aa2cda9b91f35beb0ac4d0b90f490434f54d163344326d30d47a21e8e3e10c351d987648b86a6dc79482986e2189a38743031c24d68c7f4),(922057,0xd11716e3c511d44738fce2c38b0e3b510ce3b38b91ee15d8cfd4a2cdc1fa314421bb98bb2363a3868d664af0eb73430cdb0d24ad547d8174ee1451716043a7ce153878e1c384ce113868e1ec7b88c83451555ff3894e0e3830e2157ece213828e0e459b7b173febda4f67ecf4208cd43f16e85c322cffb716bd9bd66c90e366e9e28744831c92df86824)]:=by decide +kernel
set_option maxHeartbeats 0 in
lemma b45:p 3 10 [(2101818,0x1b42f2647a8a54b74abd68f48708f323756b31492cbed0bd1796f0d60bb4942159d76bb9518a91c96529a6b25d51e94fa49847191d7a68fb2d50f1964a6a4b29b36efd144a99aa72a9c9944a9d2cd677d1dfcaa22a8e452914c452114277d2a86450914445063e9656861544d503542550154295025428ca9547552c54bc8652198864218552b21848622182bf4b1f520f29549c1482ca51270f4b1d932a84499ca4c2a0ca4bcb65ddfbc1922f29d4ed627c922b29c4ed227d7381981165491cedd2898a01490ced92888a045b65de3bc5632a46e536947c764a466534947476729506a125210a0e2850a12284f4b0b626c3151a53714d853493064bb125d56d1b5fec0d82a58b4af95f6bbd074b0f6543460ef110e44),(1839930,0xb6144190b8b261b0e4462c7844191198a1f52593a1e562358a5629326962d587161f21f487e21f0879586c87921e887897c99698416ec6495f91938b6cd9b328a4b8747ead158054424bc8e2923111ed5521bbd76d2ab49ef2cf6b329eac798956ba5aeb4d6a2d2ed1bd977728559bb2d55b4f896573cecb087fd3576c4a4f48286f55dd5e757bc907575d5de2a708d32344a987fc7d5da9a935a2da57ae89555d55c556d4d1556f4f5d5738af422acaf122a25f4a2694bb59f52c549508bb3b848b4561ce1c59a8aced9aa4b576a950ecabb2b3cac32b2cabf19ac6772b1c54b15d11fa5372a772523a0568bb5688f492e84)]:=by decide +kernel
lemma b46:p 3 10 [(4985881,1)]:=by decide +kernel
set_option maxHeartbeats 0 in
lemma d3:LI fc 3:=lc (jc (mb fv d4 b35) (jc (mb fv d4 b36) (jc (mb fv d4 b37) (jc (mb fv d4 b38) (jc (mb fv d4 b39) (jc (mb fv d4 b40) (jc (mb fv d4 b41) (jc (mb fv d4 b42) (jc (mb fv d4 b43) (jc (mb fv d4 b44) (jc (mb fv d4 b45) (mb fv d4 b46))))))))))))
set_option maxHeartbeats 0 in
lemma b47:p 2 9 (u16 2097160 [0x44a42e21790c093442524c10b719d3424c730cc56fdafc27a12b09c84b34b160a26a134098c40e20610262c4982c92669db46b28a8425a506c1703104482047723b134881a40b20365881e3431a81440a8051d084bcd960142003,0x80edce845197202d08232a4062c4b631fe8ff3a5b3d00c803401200b620884c363b882ebba226657b11d95846a61da1a995acb067433af86b4f3c79c0d79870c316fa4d5874797ecc716111495446a21e13f79e5436c7940db19821f69aa3d986efbbae48a508494443520f508894347723bfa8b545c1a40d31910c861790bc5fed1fcbb90c6f2263b815fd1ac3934ded7accd755d3014611441105988ce33e18831f48eb07bea3687af89a2f4996328062bc68ed309c163498af9bde67bc6ed992e58ce2e88a07c65c31c47e9785d973dcd18c5b0040b03581b40d206302d802f522f89d866c2f619327993ac27618b2739850c2ca09417136d0c42014]):=by decide +kernel
set_option maxHeartbeats 0 in
lemma b48:p 2 9 [(1704456,0xc5382f7106a1705d620942de905b85f9498b0c5762cb2f5293547571113da2105585d41aba1943fc1bc0eb1a6d0c21fa0dd1a623f493e6b93657c623b912e1b560af11881dc11388150ac1c1138a230d562014290702df48f23db8da2503c81ef43e87d839c6b1129a1e43e41ca3583fe84b83a07466681919969325bdd0483234116c4b6b1f88fc3a6276df3ef1f6cfb47db5add8267419a0c942d6ea92c1023),(2097881,0x5074ed2876b7e9ea5ced6bd2454c6a20b0740cfa1cb86c0b6b2ac5a268a1838cc16a013888fcce147121f9980cda69524a11c111681370a291f88f8141380a50c28247a23c97e97143d71db76e45915938991841e271a231170874694a4a6059c93a15e24e0564dc64990ad12633f4b76dec9a298891c4c8624321891c68e146eb49da568de814f24692382281114aca4ec91248a08867e95c5bb5bd634bb2049b447c45922d792b48e84b936192a48e10fb5659dd6ac8b241a1f792d494c483258928890cb567595634932cd964cd725992c89ae526459a2c91aecb1458f24a92589284912c59244924490c7d2d39e678b5acc9d674b47239ca6f9b89a647923c13589a252323911b853ed69cf76ad873b649624104cf9b5913bd9763c0e5256b12c89c26c23d130ca8c4c223991c48db568146c642476b086303)]:=by decide +kernel
set_option maxHeartbeats 0 in
lemma b49:p 2 9 [(2098137,0x24dba2e9caa1d1d02874b40a258862588c9593d3bba134edc9c13b9a124ed49c6d310adab49e3299cb1fb078e83d4c71f507247eb41ca628fa10fa6514ebe9cd3ab1fc4eb69c93a91fd3625c972e4d0e4c72c3951caf4c3342c3f0a8fe408faa5c1b04ce345a1b34a8a2fa448d4c3b21e73e69ef92561990b867e98646f534737de1180de54666d4fcf198d3349cdc86a41ef3e31e91236190b7d23ac7638bf339c0ef39fb37a8e9ba3d22e84449022ff17b93da7b63d724843016fa60d7de0145d494b13f51ddd46a9ae4c38e249ada5f97fd035052ace8477f1eba5f933e39b27b293ee6b50d354833af195d32c383276a91068b7946b9965f13c4736f0d79e5cf9ea2f3e3a8dd2fe99709f131031e36b0c49302ff498ef38da258aa9e7436a7bd5169edc7a43d54d684b89c816b27085a25f498634b2b33cc32ea72988926cc79e3cb0698f4c7ae32b261933c4c62730d82bf49f28e2a054526672bbc5334),(787673,0xc7f17c6d97311788df29ea75120890b29ca759495abecf30d28f147c8d74bea9e543617d13c886f476a3b91d88e92f8a7850d68e947523a2ff468e345da36d1868cb4f5aacad28e275b61d5365a451489b2d916d90e887729a94d8a685312d921cca625322985be92b49f294a1a154b96313c89e84f428114aa85142e52d29714b0a52a1329494a8a516fa49d95d3bfa0b4f1277b4149e31416787c50135b)]:=by decide +kernel
lemma d2:LI fc 2:=lc (jc (mb fv d3 b47) (jc (mb fv d3 b48) (mb fv d3 b49)))
set_option maxHeartbeats 0 in
lemma d1:LI fc 1:=l1 fv d2 7 7 [(1179656,0xa8a2cc9794b9b2658d4894b28452cad9134c4928961545082fc52a2644829cc892949864c50a224466441f6a9a7a19f9693b825249d1334a49505ba2d13c8b04f1991f68a44d22a3317fa505263cac95bd8a2944e8a11034b69a8920af46a8d84a0963129a52e18b4628c849188dfd282662eeeda109121a43d02fa153d8764760234227a23f69a89b583813d0e9e641c6100da193c4828c3ad0f7568c6d8d11b23451d0da1a6328660c407e754eb1d43a232ce89d23a16fa46c4c0a0bc5f0b9a90b1cc348693741a8e09ca0566acd91aa36e1d43b0740e26c4d58710e41c2df421842c851092624c89812f25c41081901cb53fc01)] (by decide +kernel)
lemma d0:LI fc 0:=l1 fv d1 7 4 [(131079,0x991ca1919511178a8b0a0b00949201888909004fec481)] (by decide +kernel)
end f17
def e26:=(255,15)::e25
lemma k26:K e26:=kc (fl f17.fv 4146 (by decide +kernel) f17.d0) k25
theorem top_lb:Face 255 15:=k26 (255,15) (by decide +kernel)
end Cert
end PEqualNP.Outside.L_meta_60253
theorem PEqualNP.Outside.L_meta_60253 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  PEqualNP.Outside.L_meta_60253.Engine.oneNot_combine_60253 PEqualNP.Outside.L_meta_60253.Cert.top_lb
