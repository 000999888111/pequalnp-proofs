import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127678__k13
open PEqualNP.CircuitLowerBounds
section
open List
abbrev B:=Bool
abbrev L:=List
abbrev LN:=L Nat
abbrev N3:=Nat×Nat×Nat
abbrev N4:=Nat×Nat×Nat×Nat
abbrev a3:=BitVec 64
abbrev a4:=Fin 64
abbrev G3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)
abbrev F2 (g:Gate):Prop:=G3 g/\g.inputs.length<=2
def a5:a3:=0
def a6:a3:=BitVec.allOnes 64
def a7 (a:a3):a3:= ~~~a
def a8 (d:Nat) (a b:a3):a3:=if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&& ~~~b else ~~~a&&&b
def a9 (a:a3):Prop:=a≠a5/\a≠a6
def b1 (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
def b2 {t} (s:B) (x:t) (l:L t):L t:=if s then x::l else l
theorem be {a b}:Nat.beq a b=true->a=b:=Nat.eq_of_beq_eq_true
theorem bf:(false=true)=False:=by decide
theorem ba {a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
theorem bo {a b}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
theorem bn {a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
theorem bl {a b}:(Nat.blt a b=true)=(a<b):=Nat.blt_eq
theorem bz (i):(0:Nat).testBit i=false:=Nat.zero_testBit i
theorem gd {t} (l:L t) (i:Nat) (d:t):l.getD i d=l[i]?.getD d:=getD_eq_getElem?_getD
theorem eqb {a b:Nat} (h:∀ i,a.testBit i=b.testBit i):a=b:=Nat.eq_of_testBit_eq h
theorem mc {t} {a b:t} {l:L t}:a ∈ b::l↔a=b\/a ∈ l:=mem_cons
theorem mm {t u} {f:t->u} {l:L t} {b:u}:b ∈ l.map f↔∃ a ∈ l,f a=b:=mem_map
theorem ms {t} {a b:t}:a ∈ [b]↔a=b:=mem_singleton
theorem ma {t} {a:t} {s r:L t}:a ∈ s++r↔a ∈ s\/a ∈ r:=mem_append
theorem nc {t} {a:t} {l:L t}:(a::l).Nodup↔a ∉ l/\l.Nodup:=nodup_cons
theorem ae {t} {p:t->B} {l:L t}:l.all p=true↔∀ x ∈ l,p x=true:=all_eq_true
theorem an {t} {p:t->B} {l:L t}:l.any p=true↔∃ x ∈ l,p x=true:=any_eq_true
theorem m3m {t u} {f:t->u} {a:t} {l:L t} (h:a ∈ l):f a ∈ l.map f:=mem_map_of_mem h
theorem lc {t} (a:t) (l:L t):(a::l).length=l.length+1:=rfl
theorem mp {t u} (f:t->u) (a:t) (l:L t):(a::l).map f=f a::l.map f:=rfl
theorem bct {t} (a b:t):(bif true then a else b)=a:=rfl
theorem bcf {t} (a b:t):(bif false then a else b)=b:=rfl
theorem bta (a:B):(true&&a)=a:=Bool.true_and a
theorem bfa (a:B):(false&&a)=false:=Bool.false_and a
theorem bat (a:B):(a&&true)=a:=Bool.and_true a
theorem baf (a:B):(a&&false)=false:=Bool.and_false a
theorem bfo (a:B):(false||a)=a:=Bool.false_or a
theorem bof (a:B):(a||false)=a:=Bool.or_false a
theorem bnt:(!true)=false:=rfl
theorem bnf:(!false)=true:=rfl
theorem m2o (n:Nat):n%2=0\/n%2=1:=Nat.mod_two_eq_zero_or_one n
theorem pl {a b:Nat} (h:a<=b):2^a<=2^b:=Nat.pow_le_pow_right (by decide) h
theorem dt:decide True=true:=rfl
theorem df:decide False=false:=rfl
theorem it_ {t} (a b:t):(if True then a else b)=a:=ite_true a b
theorem if_ {t} (a b:t):(if False then a else b)=b:=ite_false a b
theorem cm {t} [BEq t] [LawfulBEq t] {l:L t} {a:t}:l.contains a=decide (a ∈ l):=by simp only [contains_eq_mem]
theorem bq {t} [BEq t] [LawfulBEq t] {a b:t}:(a==b)=true↔a=b:=beq_iff_eq
theorem a0s {s t:LN} (p:s.Perm t):s.sum=t.sum:=by
 induction p with | nil=>rfl | cons _ _ h=>simp only [sum_cons,h] | swap=>simp only [sum_cons];omega | trans _ _ a b=>exact a.trans b
theorem a0l {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->(∀ x ∈ s,x ∈ r)->s.length<=r.length
 | [],_,_,_=>Nat.zero_le _
 | x::_,r,d,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have h1:=(perm_cons_erase (u x (.head _))).length_eq
  have h2:=a0l nx fun y h=>(mem_erase_of_ne fun e:y=x=>hx (e▸h)).mpr (u y (.tail _ h));simp only [lc] at h1 ⊢;omega
theorem a0 {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->s.length=r.length->(∀ x ∈ s,x ∈ r)->s.Perm r
 | [],[],_,_,_=>.nil
 | [],_::_,_,h,_=>by cases h
 | x::_,r,d,l,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have p:=(perm_cons_erase (u x (.head _))).symm;have h:=p.length_eq
  exact (Perm.cons x (a0 nx (by simp only [lc] at l h;omega) fun y hy=>(mem_erase_of_ne fun e:y=x=>hx (e▸hy)).mpr (u y (.tail _ hy)))).trans p
theorem a2 {t u} {f:t->u}:∀ {l:L t},l.Nodup->(∀ x ∈ l,∀ y ∈ l,f x=f y->x=y)->(l.map f).Nodup
 | [],_,_=>.nil
 | x::_,d,j=>by
  obtain ⟨hx,nx⟩:=nc.mp d
  exact nc.mpr ⟨fun m=>by obtain ⟨y,h,e⟩:=mm.mp m;exact hx (j y (.tail _ h) x (.head _) e▸h),a2 nx fun a ha b hb=>j a (.tail _ ha) b (.tail _ hb)⟩
theorem a1 {t} [BEq t] [LawfulBEq t] {U:L t} {a b:t} (d:U.Nodup) (e:a≠b):
  let r:=(U.erase a).erase b
  (b2 (U.contains a) a (b2 (U.contains b) b r)).Perm U/\a ∉ r/\b ∉ r/\r.Nodup:=by
 intro r
 have pe:∀ (V:L t) (x:t),(b2 (V.contains x) x (V.erase x)).Perm V:=fun V x=>by
  cases h:V.contains x
  · rw [show b2 false x (V.erase x)=V.erase x from rfl,erase_of_not_mem (by simp only [cm,decide_eq_false_iff_not] at h;exact h)]
  · exact (perm_cons_erase (by simp only [cm,decide_eq_true_eq] at h;exact h)).symm
 have p:(b2 (U.contains b) b r).Perm (U.erase a):=(show U.contains b=(U.erase a).contains b by simp only [cm,mem_erase_of_ne e.symm])▸pe (U.erase a) b
 exact ⟨(by cases U.contains a;exact p;exact .cons a p:(b2 _ a _).Perm _).trans (pe U a),fun h=>d.not_mem_erase (mem_of_mem_erase h),(d.erase a).not_mem_erase,(d.erase a).erase b⟩
theorem b4 {d:Nat} (h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem b5 {d:Nat} (h:d<4) (a b:a3):a8 d a b=a8 (b1 d) b a:=by rcases b4 h with rfl | rfl | rfl | rfl<;>simp only [a8,b1,Nat.reduceEqDiff,if_,it_,BitVec.and_comm,BitVec.or_comm]
def b3 (T:a3):Nat->L a3->Prop
 | 0,S=>S.Perm [T]/\a9 T
 | k+1,S=>∃ (a b:a3) (r:L a3) (d:Nat) (ja jb:B),d<4/\(a::b::r).Perm S/\a9 a/\a9 b/\a≠b/\a8 d a b ∉ S/\a ∉ r/\b ∉ r/\r.Nodup/\b3 T k (a8 d a b::b2 ja a (b2 jb b r))
theorem b7 {T k S S'} (p:S.Perm S') (h:b3 T k S):b3 T k S':=by
 cases k with | zero=>exact ⟨p.symm.trans h.1,h.2⟩ | succ=>obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,f,x,y,n,tl⟩:=h;exact ⟨a,b,r,d,u,v,hd,hp.trans p,ha,hb,e,fun m=>f (p.mem_iff.mpr m),x,y,n,tl⟩
theorem b8 {T k S} (h:b3 T k S):S.Nodup:=by
 cases k with | zero=>exact h.1.nodup_iff.mpr (nc.mpr ⟨not_mem_nil,.nil⟩) | succ=>obtain ⟨_,_,_,_,_,_,_,p,_,_,e,_,x,y,n,_⟩:=h;exact p.nodup_iff.mp (nc.mpr ⟨fun m=>(mc.mp m).elim e x,nc.mpr ⟨y,n⟩⟩)
theorem h6 {t} {k:B} {x a:t} {xs} (h:x ∈ b2 k a xs):x=a\/x ∈ xs:=by cases k;exact .inr h;exact mc.mp h
theorem b9 {T k S} (h:b3 T k S):∀ x ∈ S,a9 x:=by
 induction k generalizing S with
 | zero=>intro x hx;rw [ms.mp (h.1.mem_iff.mp hx)];exact h.2
 | succ _ ih=>
  obtain ⟨_,_,_,_,u,v,_,p,ha,hb,_,_,_,_,_,tl⟩:=h;intro x hx
  rcases mc.mp (p.mem_iff.mpr hx) with rfl | hx;exact ha;rcases mc.mp hx with rfl | hx;exact hb
  exact ih tl x (.tail _ (by cases u<;>cases v<;>first | exact hx | exact .tail _ hx | exact .tail _ (.tail _ hx)))
theorem c0 {T k S} (h:b3 T k S):S.length<=k+1:=by
 induction k generalizing S with
 | zero=>rw [h.1.length_eq];exact Nat.le_refl 1
 | succ _ ih=>obtain ⟨_,_,_,_,u,v,_,p,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;have h2:=p.length_eq;cases u<;>cases v<;>simp only [b2,bf,if_,it_,lc] at h1 h2 ⊢<;>omega
def c1 (i:a4) (a:a3):B:=a.getLsbD i.val
theorem c2 (i):c1 i a5=false:=bz _
theorem c3 (i):c1 i a6=true:=by simp only [c1,a6,BitVec.getLsbD_allOnes,i.isLt,dt]
theorem c4 (i) (a:a3):c1 i (a7 a)= !(c1 i a):=by simp only [c1,a7,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c5 (i d) (a b:a3):c1 i (a8 d a b)=(if d=0 then c1 i a&&c1 i b else if d=1 then c1 i a||c1 i b else if d=2 then c1 i a&& !(c1 i b) else !(c1 i a)&&c1 i b):=by
 unfold a8;split;exact BitVec.getLsbD_and ..;split;exact BitVec.getLsbD_or ..;split<;>simp only [c1,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c6 {a b:a3} (h:∀ i,c1 i a=c1 i b):a=b:=BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def c7 (a:a3):a3:=if c1 0 a then a7 a else a
theorem d1 (a:a3):c7 (a7 a)=c7 a:=by cases h:c1 0 a<;>simp only [c7,c4,h,bnf,bnt,bf,it_,if_];exact BitVec.not_not
def d4 (d:B) (a b:a3):=if d then a|||b else a&&&b
theorem d5 (i) (d:B) (a b:a3):c1 i (d4 d a b)=(if d then c1 i a||c1 i b else c1 i a&&c1 i b):=by cases d;exact BitVec.getLsbD_and ..;exact BitVec.getLsbD_or ..
def d7 (w:L a3) (g:Gate):a3:=let xs:=g.inputs.map (w.getD · a5);match g.op with | .and=>xs.foldr (d4 false) a6 | .or=>xs.foldr (d4 true) a5 | .not=>a7 (xs.headD a5) | _=>a5
def d8:L Gate->L a3->L a3 | [],w=>w | g::gs,w=>d8 gs (w++[d7 w g])
def d9 (w:L a3) (v:a3):Prop:=v ∈ w\/¬a9 v
def e0 (w:L a3) (v:a3):Prop:=d9 w (c7 v)
def e1 (w:L a3) (z:a3):Prop:=∃ d a b,d<4/\a ∈ w/\b ∈ w/\a9 a/\a9 b/\a≠b/\z=a8 d a b
theorem e5 {w a b} (d:B) (ha:e0 w a) (hb:e0 w b):e0 w (d4 d a b)\/e1 w (c7 (d4 d a b)):=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\c7 (d4 d a b)=a8 e (c7 a) (c7 b):=⟨if d then (if c1 0 a then (if c1 0 b then 0 else 2) else (if c1 0 b then 3 else 1)) else (if c1 0 a then (if c1 0 b then 1 else 3) else (if c1 0 b then 2 else 0)),by cases d<;>cases c1 0 a<;>cases c1 0 b<;>decide,c6 fun i=>by cases d<;>cases h1:c1 0 a<;>cases h2:c1 0 b<;>simp only [c7,d5,h1,h2,c5,c4,bat,baf,bof,Bool.or_true,bf,it_,if_]<;>cases c1 i a<;>cases c1 i b<;>rfl⟩
 unfold e0 at ha hb ⊢;rw [eq]
 have n1:∀ x,c7 x≠a6:=fun x h=>by have h0:c1 0 (c7 x)=false:=(by cases h1:c1 0 x<;>simp only [c7,h1,bf,if_,it_,c4,bnt]);rw [h,c3] at h0;cases h0
 have x1:=n1 a;have y1:=n1 b;generalize c7 a=x at ha x1 ⊢;generalize c7 b=y at hb y1 ⊢
 have rz:d9 w a5:=.inr (·.1 rfl)
 have mk:∀ z,(∀ i,c1 i (a8 e x y)=c1 i z)->d9 w z->d9 w (a8 e x y):=fun z h u=>(c6 h).symm▸u
 by_cases h:x=y
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk x (fun i=>?_) ha;rw [c5];cases c1 i x<;>decide) | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide)
 by_cases x0:x=a5
 · subst x;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i y<;>decide) | (refine mk y (fun i=>?_) hb;rw [c5,c2];cases c1 i y<;>decide)
 by_cases y0:y=a5
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide) | (refine mk x (fun i=>?_) ha;rw [c5,c2];cases c1 i x<;>decide)
 exact .inr ⟨e,x,y,he,ha.resolve_right (· ⟨x0,x1⟩),hb.resolve_right (· ⟨y0,y1⟩),⟨x0,x1⟩,⟨y0,y1⟩,h,rfl⟩
theorem e6 {w} {v:a3} (h:v=a5\/v=a6):e0 w v:=.inr fun p=>by rcases h with rfl | rfl<;>exact p.1 (by decide)
def e8 (g:Gate):B:=match g.op with | .not=>true | _=>false
theorem f0 {T} {w:L a3} {z:a3} {k S c} (h:b3 T k S) (hz:d9 w z\/(c=1/\e1 w z)) (u:∀ a ∈ S,a ∈ w++[z]):∃ k' S',k'<=k+c/\b3 T k' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases m:z ∈ S
 · by_cases hw:z ∈ w
   · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).elim id (ms.mp ·▸hw)⟩
   · rcases hz with r | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,e,rfl⟩
     · exact False.elim ((r.resolve_left hw) (b9 h z m))
     · let U:=S.erase (a8 d a b);have n:=b8 h
       have hU:∀ v ∈ U,v ∈ w:=fun v hv=>(ma.mp (u v (mem_of_mem_erase hv))).resolve_right fun q=>n.not_mem_erase (ms.mp q▸hv)
       obtain ⟨p1,r1,r2,nr⟩:=a1 (n.erase _) e
       have rw':∀ v ∈ (U.erase a).erase b,v ∈ w:=fun v hv=>hU v (mem_of_mem_erase (mem_of_mem_erase hv))
       exact ⟨k+1,a::b::_,Nat.le_refl _,⟨a,b,_,d,_,_,hd,.refl _,pa,pb,e,fun q=>by rcases mc.mp q with j | q;exact hw (j.symm▸ha);rcases mc.mp q with j | q;exact hw (j.symm▸hb);exact hw (rw' _ q),r1,r2,nr,b7 ((perm_cons_erase m).trans (.cons _ p1.symm)) h⟩,fun v hv=>by rcases mc.mp hv with rfl | hv;exact ha;rcases mc.mp hv with rfl | hv;exact hb;exact rw' v hv⟩
 · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).resolve_right fun q=>m (ms.mp q▸ha)⟩
theorem f2 (i) (w:L a3) (j:Nat):(w.map (c1 i)).getD j false=c1 i (w.getD j a5):=by rw [gd,gd,getElem?_map];cases w[j]? with | none=>exact (c2 _).symm | some _=>rfl
theorem f4 (gs:L Gate) (i) (w:L a3) (hg:∀ g ∈ gs,G3 g):
  (d8 gs w).map (c1 i)=gs.foldl (fun (l:L B) g=>l++[g.op.eval (g.inputs.map (l.getD · false))]) (w.map (c1 i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  have rb:c1 i (d7 w g)=g.op.eval (g.inputs.map ((w.map (c1 i)).getD · false)):=by
   obtain ⟨o,l⟩:=g;have h:=hg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at h;simp only [d7,f2]
   rcases h with rfl | rfl | rfl
   · clear ih hg;induction l with | nil=>exact c3 _ | cons a l h=>change c1 i (d4 false _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)&&·) h
   · clear ih hg;induction l with | nil=>exact c2 _ | cons a l h=>change c1 i (d4 true _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)||·) h
   · cases l with | nil=>change c1 i (a7 a5)= !false;rw [c4,c2] | cons=>exact c4 _ _
  change (d8 gs (w++[d7 w g])).map _ =_;rw [ih _ fun a ha=>hg a (.tail _ ha)];simp only [foldl_cons,map_append,map_singleton,rb]
abbrev f5 (R:Type):=R->B
def f6 {R} (a:f5 R):f5 R:=(!a ·)
def f7 {R} (o:B) (a b:f5 R):f5 R:=if o then fun r=>a r||b r else fun r=>a r&&b r
def f8 {R} (d:Nat) (a b:f5 R):f5 R:=if d=0 then f7 false a b else if d=1 then f7 true a b else if d=2 then f7 false a (f6 b) else f7 false (f6 a) b
def f9 {R} (a:f5 R):Prop:=∃ b:B,a=fun _=>b
noncomputable def g0 {R} (a:f5 R):Nat:=@ite _ (f9 a) (Classical.propDecidable _) 1 0
noncomputable def g1 {R} (xs:L (f5 R)):Nat:=(xs.map g0).sum
def g2 {R} (p:L (f5 R)) (v:f5 R):Prop:=v ∈ p\/f9 v\/f6 v ∈ p
def g4 {R} (r:L (f5 R)):Nat->L (f5 R)->Prop
 | 0,b=>b=r
 | p+1,c=>∃ (o:B) (bk:L (f5 R)) (a b:f5 R),g4 r p bk/\g2 bk a/\g2 bk b/\c=f7 o a b::bk
def g5 {R} (g:f5 R):Nat->L (f5 R)->Prop
 | 0,z=>Perm [g] z
 | s+1,z=>∃ (o:Nat) (u v:B) (a b:f5 R) (r:L (f5 R)),o<4/\(a::b::r).Perm z/\g5 g s (f8 o a b::b2 u a (b2 v b r))
theorem g9 {R} (a:f5 R):f6 (f6 a)=a:=funext fun r=>Bool.not_not (a r)
theorem h1 {R} {bk:L (f5 R)} {a} (h:g2 bk a):g2 bk (f6 a):=by rcases h with h | ⟨v,rfl⟩ | h;exact .inr (.inr ((g9 a).symm▸h));exact .inr (.inl ⟨!v,rfl⟩);exact .inl h
theorem h3 {R} {bk v} (w:f5 R) (h:g2 bk v):g2 (w::bk) v:=h.imp (.tail _) (Or.imp id (.tail _))
theorem h5 {R} {bk:L (f5 R)} {d a b} (hd:d<4) (ha:g2 bk a) (hb:g2 bk b):∃ o x y,f8 d a b=f7 o x y/\g2 bk x/\g2 bk y/\g0 x=g0 a/\g0 y=g0 b:=by
 have ci:∀ z:f5 R,g0 (f6 z)=g0 z:=fun z=>by
  have e:f9 (f6 z)↔f9 z:=⟨fun ⟨v,hv⟩=>⟨!v,g9 z▸congrArg f6 hv⟩,fun ⟨v,hv⟩=>⟨!v,hv▸rfl⟩⟩
  unfold g0;by_cases h:f9 z;simp only [h,e.mpr h,it_];simp only [h,show ¬f9 (f6 z) from (h <| e.mp ·),if_]
 rcases b4 hd with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,f6 b,rfl,ha,h1 hb,rfl,ci b⟩
 · exact ⟨false,f6 a,b,rfl,h1 ha,hb,ci a,rfl⟩
theorem h7 {R} {g:f5 R} (c:¬f9 g) {s ws} (h:g5 g s ws) (rt:L (f5 R)) {p bk} (hp:g4 rt p bk) (hs:∀ a ∈ ws,g2 bk a):
  ∃ q n,g4 rt q n/\g2 n g/\q+g1 ws<=p+s:=by
 induction s generalizing ws p bk with
 | zero=>refine ⟨p,bk,hp,hs g (h.mem_iff.mp (.head _)),?_⟩;unfold g1;rw [a0s (h.symm.map g0)];simp only [mp,map_nil,sum_cons,sum_nil,g0,c,if_];omega
 | succ s ih=>
  obtain ⟨op,u,v,a,b,r,hd,pm,tl⟩:=h
  have s':∀ w ∈ a::b::r,g2 bk w:=fun w hw=>hs w (pm.mem_iff.mp hw)
  obtain ⟨o,x,y,eq,hx,hy,cx,cy⟩:=h5 hd (s' a (.head _)) (s' b (.tail _ (.head _)))
  have ext:∃ q0 b0,g4 rt q0 b0/\g2 b0 (f7 o x y)/\(∀ w,g2 bk w->g2 b0 w)/\q0+g0 x+g0 y<=p+1+g0 (f7 o x y):=by
   by_cases cc:f9 x\/f9 y
   · refine ⟨p,bk,hp,?_,fun _ h=>h,?_⟩
     · have fc:∀ (o w:B) (z:f5 R),g2 bk z->g2 bk (f7 o (fun _=>w) z):=fun o w z hz=>by cases o<;>cases w;exact .inr (.inl ⟨false,rfl⟩);exact (show f7 false (fun _=>true) z=z from funext fun _=>bta _).symm▸hz;exact (show f7 true (fun _=>false) z=z from funext fun _=>bfo _).symm▸hz;exact .inr (.inl ⟨true,rfl⟩)
       rcases cc with ⟨w,rfl⟩ | ⟨w,rfl⟩;exact fc o w y hy;rw [show f7 o x _ =f7 o (fun _=>w) x from funext fun t=>by cases o;exact Bool.and_comm ..;exact Bool.or_comm ..];exact fc o w x hx
     · have bc:f9 x->f9 y->f9 (f7 o x y):=fun ⟨_,e1⟩ ⟨_,e2⟩=>by subst e1 e2;cases o<;>exact ⟨_,rfl⟩
       by_cases ca:f9 x<;>by_cases cb:f9 y<;>simp only [g0,ca,cb,it_,if_]<;>first | (simp only [bc ca cb,it_];omega) | omega | exact False.elim (cc.elim ca cb)
   · exact ⟨p+1,_,⟨o,bk,x,y,hp,hx,hy,rfl⟩,.inl (.head _),fun _=>h3 _,by simp only [g0,show ¬f9 x from (cc <| .inl ·),show ¬f9 y from (cc <| .inr ·),if_];omega⟩
  obtain ⟨q0,b0,hq0,hz,inc,le0⟩:=ext;rw [<-eq] at hz le0;rw [cx,cy] at le0
  obtain ⟨q,W,hW,hv,hl⟩:=ih tl hq0 fun w hw=>by rcases mc.mp hw with rfl | hh;exact hz;apply inc;apply s';rcases h6 hh with rfl | hh;exact .head _;exact .tail _ (mc.mpr (h6 hh))
  have he:g1 ws=g0 a+(g0 b+g1 r):=a0s (pm.symm.map g0)
  have mk:∀ (z:f5 R) xs k,g1 xs<=g1 (b2 k z xs):=fun _ _ k=>by cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
  have:=mk a (b2 v b r) u;have:=mk b r v
  change q+(g0 (f8 op a b)+g1 (b2 u a (b2 v b r)))<=q0+s at hl;exact ⟨q,W,hW,hv,by omega⟩
def h8 (a:a3):f5 a4:=(c1 · a)
def h9 (f:f5 a4):a3:=(BitVec.ofBoolListLE (ofFn f)).cast length_ofFn
theorem j0 (f:f5 a4) (r:a4):c1 r (h9 f)=f r:=by simp only [c1,h9,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,gd,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem j1 (v:a3):h9 (h8 v)=v:=c6 (j0 (h8 v))
theorem j4 (d:Nat) (a b:a3):h8 (a8 d a b)=f8 d (h8 a) (h8 b):=funext fun r=>by simp only [h8,c5,f8];split;rfl;split;rfl;split<;>rfl
theorem j5 {t u} (f:t->u) (d:B) (a:t) (l:L t):(b2 d a l).map f=b2 d (f a) (l.map f):=by cases d<;>rfl
theorem j6 {t} (k:B) (a:t) (l:L t) (n:l.Nodup) (h:a ∉ l):(b2 k a l).Nodup:=by cases k;exact n;exact nc.mpr ⟨h,n⟩
theorem j7 {T:a3} {k S} (h:b3 T k S):g5 (h8 T) k (S.map h8):=by
 induction k generalizing S with
 | zero=>exact h.1.symm.map h8
 | succ _ ih=>obtain ⟨a,b,r,d,u,v,hd,hp,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,j4] at h1;exact ⟨d,u,v,h8 a,h8 b,r.map h8,hd,hp.map h8,h1⟩
theorem k0 {bk:L (f5 a4)} {a} (h:g2 bk a):e0 ((bk.map h9).map c7) (h9 a):=by
 rcases h with m | ⟨b,rfl⟩ | m
 · exact .inl (m3m (m3m m))
 · exact e6 (by cases b;exact .inl (c6 fun i=>(j0 _ i).trans (c2 i).symm);exact .inr (c6 fun i=>(j0 _ i).trans (c3 i).symm))
 · exact .inl (by rw [<-d1,<-show h9 (f6 a)=a7 (h9 a) from c6 fun r=>by rw [j0,c4,j0];rfl];exact m3m (m3m m))
def k2 (a:a3):B:= !(c1 0 a)
theorem k3 {w:L a3} (h:w.all k2=true):w.map c7=w:=
 (map_congr_left fun a ha=>by have hw:=ae.mp h a ha;simp only [k2,bn] at hw;simp only [c7,hw,bf,if_];rfl).trans (map_id w)
theorem k5 {T k S} (h:b3 T k S) {r s:a4} (df:c1 r T≠c1 s T):∃ a ∈ S,c1 r a≠c1 s a:=by
 induction k generalizing S with
 | zero=>exact ⟨T,h.1.mem_iff.mpr (.head _),df⟩
 | succ _ ih=>
  obtain ⟨a,b,_,_,_,_,_,hp,_,_,_,_,_,_,_,tl⟩:=h;obtain ⟨v,hv,hd⟩:=ih tl
  rcases mc.mp hv with rfl | hu
  · by_cases e:c1 r a=c1 s a;exact ⟨b,hp.mem_iff.mp (.tail _ (.head _)),fun q=>hd (by rw [c5,c5,e,q])⟩;exact ⟨a,hp.mem_iff.mp (.head _),e⟩
  · refine ⟨v,hp.mem_iff.mp ?_,hd⟩;rcases h6 hu with rfl | hu;exact .head _;rcases h6 hu with rfl | hu;exact .tail _ (.head _);exact .tail _ (.tail _ hu)
def k8 (rt:L a3) (T:a3) (L:Nat):Prop:=∀ p bk,g4 (rt.map h8) p bk->g2 bk (h8 T)->L<=p
def k9 (T:a3) (c:Nat) (S:L a3):Prop:=∀ k,k<=c->¬b3 T k S
theorem m0 {T c S S'} (p:S.Perm S') (h:k9 T c S):k9 T c S':=fun k hk r=>h k hk (b7 p.symm r)
def m1 (T:a3) (rt:L a3) (a:a3):Prop:=∃ r s:a4,c1 r T≠c1 s T/\∀ v ∈ rt,v≠a->c1 r v=c1 s v
theorem m2 {rt T L} (hp:a9 T) (nT:k2 T=true) (nd:rt.Nodup) (nR:rt.all k2=true) (es:∀ a ∈ rt,m1 T rt a) (no:k9 T L rt):k8 rt T (L+1):=by
 intro p bk h ha
 have k1:∀ {p bk},g4 (rt.map h8) p bk->∀ {k S},b3 T k S->(∀ a ∈ S,a ∈ (bk.map h9).map c7)->∃ l V,l<=p+k/\b3 T l V/\∀ a ∈ V,a ∈ rt:=by
  intro p bk hp';induction p generalizing bk with
  | zero=>subst hp';intro k S r u;simp only [map_map,Function.comp_def,j1,map_id',k3 nR] at u;exact ⟨k,S,by omega,r,u⟩
  | succ p ih=>
   obtain ⟨d,b0,a,b,h0,ha',hb',rfl⟩:=hp';intro k S r u
   rw [mp,mp,show h9 (f7 d a b)=d4 d (h9 a) (h9 b) from c6 fun q=>by rw [j0,d5,j0,j0];cases d<;>rfl] at u
   obtain ⟨k',S',hk,r',s'⟩:=f0 (c:=1) r ((e5 d (k0 ha') (k0 hb')).imp id (⟨rfl,·⟩)) fun x m=>(mc.mp (u x m)).elim (fun e=>ma.mpr (.inr (ms.mpr e))) (ma.mpr <| .inl ·)
   obtain ⟨l,V,hl,hr,hs⟩:=ih h0 r' s';exact ⟨l,V,by omega,hr,hs⟩
 have hm:=k0 ha;rw [j1] at hm;unfold e0 at hm;rw [show c7 T=T by simp only [k2,bn] at nT;simp only [c7,nT,bf,if_]] at hm
 obtain ⟨k,S,hk,r,hs⟩:=k1 h (k:=0) (S:=[T]) ⟨.refl _,hp⟩ fun a ha=>ms.mp ha▸hm.resolve_right (· hp)
 have sub:∀ a ∈ rt,a ∈ S:=fun a ha=>by obtain ⟨x,y,hd,iso⟩:=es a ha;obtain ⟨v,hv,hdv⟩:=k5 r hd;by_cases e:v=a;exact e▸hv;exact False.elim (hdv (iso v (hs v hv) e))
 exact Nat.le_of_not_lt fun sm=>no k (by omega) (b7 (a0 nd (Nat.le_antisymm (a0l nd sub) (a0l (b8 r) hs)) sub).symm r)
theorem m3 {v:a3} (hv:a9 v):¬f9 (h8 v):=fun ⟨b,h⟩=>by cases b;exact hv.1 (c6 fun i=>(congrFun h i).trans (c2 i).symm);exact hv.2 (c6 fun i=>(congrFun h i).trans (c3 i).symm)
def m4 (a:Nat):a3:=BitVec.ofNat 64 a
def m5:Nat:=18446744073709551615
def m6 (w p:Nat):B:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem m7 (w p:Nat):m6 w p=w.testBit p:=by
 unfold m6;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w/2^p%2==1)=(w/2^p%2!=0);rcases m2o (w/2^p) with h | h<;>rw [h]<;>rfl
def m8 (w m:Nat):B:= !(Nat.beq (Nat.land w m) 0)
def m9:Nat->Nat | 0=>12297829382473034410 | 1=>14757395258967641292 | 2=>17361641481138401520 | 3=>18374966859414961920 | 4=>18446462603027742720 | _=>18446744069414584320
def n0 (o a b:Nat):Nat:=bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem n1 (r:a4) (a:Nat):c1 r (m4 a)=a.testBit r.val:=by simp only [c1,m4,BitVec.getLsbD_ofNat,r.isLt,dt,bta]
theorem n2 (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem n3 (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem n4 (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor ..
theorem n5 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by cases e:Nat.beq a b;rfl;exact absurd (be e) h
theorem n6 (w p:Nat):m8 w (Nat.pow 2 p)=w.testBit p:=by
 unfold m8;cases hw:w.testBit p
 · rw [show Nat.land w (Nat.pow 2 p)=0 from eqb fun i=>by rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,bz];by_cases hi:p=i;subst hi;rw [hw];rfl;simp only [hi,df,baf]];rfl
 · rw [n5 fun hz=>by have h:=congrArg (·.testBit p) hz;rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,bat,hw,bz] at h;cases h];rfl
theorem n7 (o a b:Nat):m4 (n0 o a b)=a8 o (m4 a) (m4 b):=c6 fun r=>by
 rw [c5,n1,n1,n1]
 by_cases h0:o=0;subst h0;exact Nat.testBit_and ..
 by_cases h1:o=1;subst h1;exact Nat.testBit_or ..
 by_cases h2:o=2
 · subst h2;change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
 · unfold n0;rw [n5 h0,n5 h1,n5 h2];simp only [bcf,h0,h1,h2,if_,n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
theorem o0 {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:m4 a=m4 b):a=b:=by have:=congrArg BitVec.toNat h;simpa only [m4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def o1 (R:LN):L a3:=R.map (m4 <| m9 ·)
def LowN (u:B) (R:LN) (T L:Nat):Prop:=u=true->k8 (o1 R) (m4 T) L
def baseOK (T:Nat) (R:LN) (E:L N3):B:=decide (T<2^64)&& !(T.testBit 0)&&(E.map Prod.fst==R)&& !R.isEmpty&&decide (o1 R).Nodup&&R.all (fun i=> !((m9 i).testBit 0))&&E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1!=T.testBit e.2.2)&&R.all (fun i=>i==e.1||(m9 i).testBit e.2.1==(m9 i).testBit e.2.2))
theorem o3 {T R E} (h:baseOK T R E=true):T<2^64/\k2 (m4 T)=true/\(o1 R).Nodup/\(o1 R).all k2=true/\(∀ a ∈ o1 R,m1 (m4 T) (o1 R) a)/\a9 (m4 T):=by
 simp only [baseOK,ba,decide_eq_true_eq,bq,bn,ae] at h
 obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,ne⟩,nd⟩,pr⟩,he⟩:=h
 have es:∀ a ∈ o1 R,m1 (m4 T) (o1 R) a:=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;rw [<-hE] at hi;obtain ⟨e,m,rfl⟩:=mm.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e m
  refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,fun eq=>by rw [n1,n1] at eq;simp only [eq,bne_self_eq_false,bf] at h3,fun v hv q=>?_⟩
  obtain ⟨j,hj,rfl⟩:=mm.mp hv;rw [n1,n1];have:=h4 j hj;simp only [bo,bq] at this;exact this.elim (fun h=>absurd (congrArg (m4 <| m9 ·) h) q) id
 refine ⟨hT,by have:c1 0 (m4 T)=false:=(n1 0 T).trans h0;simp only [k2,this,bnf],nd,ae.mpr fun a ha=>by obtain ⟨i,hi,rfl⟩:=mm.mp ha;have:c1 0 (m4 (m9 i))=false:=(n1 0 _).trans (pr i hi);simp only [k2,this,bnf],es,?_⟩
 cases R with | nil=>cases ne | cons i _=>obtain ⟨r,s,hd,_⟩:=es (m4 (m9 i)) (m3m (.head _));exact ⟨fun q=>hd (by rw [q,c2,c2]),fun q=>hd (by rw [q,c3,c3])⟩
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2<=R.length):LowN u R T (K+1):=fun _=>
 have b:=o3 hB;m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 fun k hk r=>by have:=c0 r;rw [o1,length_map] at this;omega
theorem o5:∀ (i:Fin 6) (q:a4),(m9 i.val).testBit q.val=q.val.testBit i.val:=by decide+kernel
def o8 (b:B):Nat:=bif b then 1 else 0
def o9 (r:LN) (a b z:Nat) (u v:B):L a3:=m4 z::b2 u (m4 a) (b2 v (m4 b) (r.map m4))
def p0 (z:Nat) (l:LN):B:=l.any (Nat.beq · z)
def p1 (r:LN) (a b z:Nat) (u v:B):LN:=z::(bif u then a::(bif v then b::r else r) else bif v then b::r else r)
theorem p2 (r:LN) (a b z:Nat) (u v:B):(p1 r a b z u v).map m4=o9 r a b z u v:=by cases u<;>cases v<;>rfl
def p5:L t->Nat->Option t | [],_=>none | x::_,0=>some x | _::xs,n+1=>p5 xs n
theorem p6:∀ {l:L t} {n:Nat} {x:t},p5 l n=some x->x ∈ l | [],_,_,h=>by cases h | _::_,0,_,h=>by cases h;exact .head _ | _::_,_+1,_,h=>.tail _ (p6 h)
def p7:LN->B | []=>true | [x]=>Nat.blt x (2^64) | x::y::l=>Nat.blt x y&&p7 (y::l)
theorem p8 {l:LN} (h:p7 l=true):l.Pairwise (·<·)/\∀ x ∈ l,x<2^64:=by
 induction l with
 | nil=>exact ⟨.nil,fun _ h=>by cases h⟩
 | cons x l ih=>cases l with
  | nil=>simp only [p7,bl] at h;exact ⟨pairwise_cons.mpr ⟨fun _ m=>(by cases m),.nil⟩,fun v hv=>ms.mp hv▸h⟩
  | cons y l=>
   simp only [p7,ba,bl] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=pairwise_cons.mp i1
   exact ⟨pairwise_cons.mpr ⟨fun v hv=>(mc.mp hv).elim (·▸h.1) (Nat.lt_trans h.1 <| hy.1 v ·),i1⟩,fun v hv=>(mc.mp hv).elim (·▸Nat.lt_trans h.1 (i2 y (.head _))) (i2 v)⟩
def LevelN (u:B) (T k:Nat) (Ws:L LN):Prop:=u=true->∀ s ∈ Ws,k9 (m4 T) k (s.map m4)
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1++D2):=fun hu s hs=>(ma.mp hs).elim (h1 hu s) (h2 hu s)
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W') (h:W'.contains (R.map m9)=true):LowN u R T (K+1):=fun hu=>by
 have b:=o3 hB;apply m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
 simp only [cm,decide_eq_true_eq] at h;simpa only [o1,map_map,Function.comp_def] using hI hu (R.map m9) h
def q3 {R S:Type} (f:S->R) (a:f5 R):f5 S:=(a <| f ·)
theorem q5 {R S:Type} (f:S->R) {g s ws} (h:g5 g s ws) (nc:¬f9 (q3 f g)) {rt:L (f5 S)} {p bk L} (hp:g4 rt p bk) (hs:∀ a ∈ ws.map (q3 f),g2 bk a) (hl:∀ q bs,g4 rt q bs->g2 bs (q3 f g)->L<=q):
  L+g1 (ws.map (q3 f))<=p+s:=by
 have qr:∀ {s ws},g5 g s ws->g5 (q3 f g) s (ws.map (q3 f)):=by
  intro s;induction s with
  | zero=>intro _ h;exact h.map (q3 f)
  | succ _ ih=>
   intro _ ⟨o,u,v,a,b,r,hd,pm,tl⟩
   have h1:=ih tl;rw [mp,j5,j5,show q3 f (f8 o a b)=f8 o (q3 f a) (q3 f b) by unfold q3 f8;split;rfl;split;rfl;split<;>rfl] at h1
   exact ⟨o,u,v,q3 f a,q3 f b,r.map (q3 f),hd,pm.map (q3 f),h1⟩
 obtain ⟨q,bs,hq,ht,hle⟩:=h7 nc (qr h) rt hp hs;have:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×LN×B
def SliceProp (u:B) (R:LN) (T:Nat) (s:SliceD):Prop:=
 u=true->(∃ (f:a4->a4) (rt:L a3),(∀ r,c1 (f r) (m4 s.1)=true)/\(∀ a ∈ o1 R,g2 (rt.map h8) (q3 f (h8 a)))/\¬f9 (q3 f (h8 (m4 T)))/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->s.2.1<=p)/\∀ v ∈ s.2.2.1,v ∈ R
def q6:LN->B | []=>true | x::xs=> !(xs.contains x)&&q6 xs
def q8:LN->Nat->Nat->Nat | [],w,_=>w | v::vs,w,r=>q8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r/2)
theorem q9 (v i:Nat) (b:B):(if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b;exact bz _;simp only [↓reduceIte,bta,show Nat.pow 2 v=2^v from rfl,Nat.testBit_two_pow];by_cases h:i=v;subst h;simp only [dt];simp only [h,Ne.symm h,df]
theorem r1 (vs:LN) (w r i:Nat) (hi:i ∉ vs):(q8 vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with | nil=>rfl | cons v vs ih=>rw [q8,ih _ _ (hi <| .tail _ ·),n3,q9,decide_eq_false (fun h:i=v=>hi (h▸.head _)),baf,bof]
def r3 (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w:Nat) (fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8 vs w r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSlice {u R T E R' E' G d L vs w fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3 u R T R' G d vs w fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨_,w6⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8 vs w r.val,r0 vs w r.val w6 fun v hv=>R6 v (hvs v hv).1⟩
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases iv:i ∈ vs
  · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
    rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
    exact .inl (m3m (m3m jR))
  · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r)];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def u3 (d v:Nat):B:=let m:=Nat.land v d;Nat.beq m 0||Nat.beq m d
def r5 (d v:Nat):Nat:=bif u3 d v then 1 else 0
def r6 (d:Nat):LN->Nat | []=>0 | v::l=>Nat.add (r5 d v) (r6 d l)
def r7 (u:B) (P:LN):L N3->LN | []=>P | c::cs=>r7 u (bif (u||Nat.blt c.1 2) then P++[n0 c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def r8 (d:Nat) (vs:LN):LN:=vs.map fun v=>Nat.land (m9 v) d
abbrev r9 (f:a4->a4) (v:Nat):f5 a4:=q3 f (h8 (m4 v))
def t0 (f:a4->a4) (bk:L (f5 a4)) (P:LN):Prop:=∀ v ∈ P,g2 bk (r9 f v)
theorem t1 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r9 f (Nat.land v d)=r9 f v:=funext fun r=>by have h:=dm r;rw [n1] at h;unfold r9 q3 h8;rw [n1,n1,n2,h,bat]
theorem t5 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r5 d v<=g0 (r9 f v):=by
 unfold r5;cases h:u3 d v;exact Nat.zero_le _
 have c:f9 (r9 f v):=by rw [<-t1 dm v];unfold u3 at h;rw [bo] at h;rcases h with h | h;exact ⟨false,funext fun r=>by rw [be h];exact (n1 (f r) 0).trans (bz _)⟩;exact ⟨true,funext fun r=>by rw [be h];exact dm r⟩
 simp only [g0,c,↓reduceIte];exact Nat.le_refl 1
theorem t7 {f:a4->a4} {rt bk p P} (o a b:Nat) (hr:g4 rt p bk) (hP:t0 f bk P) (ha:g2 bk (r9 f a)) (hb:g2 bk (r9 f b)):
  ∃ nxt,g4 rt (p+1) nxt/\t0 f nxt P/\g2 nxt (r9 f (n0 o a b))/\∀ v,g2 bk v->g2 nxt v:=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\∀ x y,a8 o x y=a8 e x y:=if h:o<4 then ⟨o,h,fun _ _=>rfl⟩ else ⟨3,by decide,fun x y=>by simp only [a8,show o≠0 by omega,show o≠1 by omega,show o≠2 by omega,Nat.reduceEqDiff,if_]⟩
 have hn:r9 f (n0 o a b)=f8 e (r9 f a) (r9 f b):=by unfold r9;rw [n7,eq,j4];unfold q3 f8;split;rfl;split;rfl;split<;>rfl
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=h5 he ha hb
 exact ⟨_,⟨op,bk,x,y,hr,hx,hy,rfl⟩,fun v hv=>h3 _ (hP v hv),by rw [hn,e1];exact .inl (.head _),fun _=>h3 _⟩
abbrev u0:=Nat×Nat×Nat×LN
def u1 (d:Nat) (P:LN) (m:Nat):B:=let dm:=Nat.xor d m;P.any fun x=>Nat.beq x m||Nat.beq x dm
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B) (c:u0):B:=
 match u2 c.1 c.2.2.2 r 0 with
 | none=>false
 | some s0=>
  let ma:=Nat.land a c.1;let ca:=Nat.beq ma 0||Nat.beq ma c.1
  if u&& !(ca||u1 c.1 c.2.2.2 ma) then false else
  let mb:=Nat.land b c.1;let cb:=Nat.beq mb 0||Nat.beq mb c.1
  if v&& !(cb||u1 c.1 c.2.2.2 mb) then false else
  let mz:=Nat.land z c.1;let cz:=Nat.beq mz 0||Nat.beq mz c.1
  let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
  if cz||u1 c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s)
  else (ca||u1 c.1 c.2.2.2 ma)&&(cb||u1 c.1 c.2.2.2 mb)&&Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,u1,bo,an] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | ⟨x,hx,h | h⟩
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · exact be h▸hP' x hx
  · have e:=hP' x hx;rw [be h,show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
 have u5:∀ (l:LN) acc s0,u2 d P l acc=some s0->(∀ w ∈ l,g2 bk (r9 f w))/\acc+r6 d l=s0:=fun l=>by
  induction l with
  | nil=>intro _ _ h;simp only [u2,Option.some.injEq] at h;exact ⟨fun _ hv=>(by cases hv),by dsimp only [r6];omega⟩
  | cons w ws ih=>
   intro acc s0 h;unfold u2 at h;dsimp only at h
   cases hc:u3 d w
   · have c':=hc;unfold u3 at c';simp only [c',bf,↓reduceIte] at h
     cases ha:u1 d P (Nat.land w d);simp only [ha,bf,↓reduceIte] at h;cases h
     simp only [ha,↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih acc s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [ha,Bool.or_true])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simpa only [bcf,Nat.add_eq,Nat.zero_add] using i2⟩
   · have c':=hc;unfold u3 at c';simp only [c',↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih (Nat.add acc 1) s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [hc,Bool.true_or])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simp only [bct,Nat.add_eq] at i2 ⊢;omega⟩
 have hk:∀ (p c' u':B) {m:B},(if p&& !(c'||u') then false else m)=true->(p=true->(c'||u')=true)/\m=true:=fun p c' u' {m} h=>by
  cases p;exact ⟨fun h=>(by cases h),h⟩;cases hu:c'||u';simp only [hu,bnf,bta,↓reduceIte] at h;cases h;simp only [hu,bnt,baf,bf,↓reduceIte] at h;exact ⟨fun _=>rfl,h⟩
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h;obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP a') (av hP b')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at lt;unfold u3 at hs;rwa [hs] at lt⟩
   · have z':=hz;unfold u3 at z';simp only [z',↓reduceIte,bl] at h
     exact ⟨_,bk,hr,hP,av hP hz,fun _ h=>h,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
  obtain ⟨q,b',r1,r2,r3,adv,r4⟩:=key;intro k' hkl run
  have km:((o9 r a b (n0 o a b) u v).map h8).map (q3 f)=r9 f (n0 o a b)::b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f))):=by simp only [o9,mp,j5,map_map,Function.comp_def,r9]
  have sp:∀ w ∈ ((o9 r a b (n0 o a b) u v).map h8).map (q3 f),g2 b' w:=by
   rw [km];intro w hw;rcases mc.mp hw with rfl | hw;exact r3
   have m2:∀ {c:B} {x:f5 a4} {l},w ∈ b2 c x l->(c=true/\w=x)\/w ∈ l:=fun {c}=>by cases c;exact .inr;exact fun h=>(mc.mp h).imp (⟨rfl,·⟩) id
   rcases m2 hw with ⟨hu,rfl⟩ | hw;exact av r2 (hka hu)
   rcases m2 hw with ⟨hv,rfl⟩ | hw;exact av r2 (hkb hv)
   obtain ⟨x,hx,rfl⟩:=mm.mp hw;exact adv _ (h1 x hx)
  have bd:=q5 f (j7 run) nc r1 sp lo;rw [km] at bd
  change cL+(g0 (r9 f (n0 o a b))+g1 (b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f)))))<=q+k' at bd
  have mk:∀ kp a (l:L (f5 a4)),(bif kp then r5 d a else 0)+g1 l<=g1 (b2 kp (r9 f a) l):=fun kp a l=>by cases kp;simp only [b2,bcf,bf,if_,Nat.zero_add,Nat.le_refl];exact Nat.add_le_add_right (t5 dm a) _
  have m3:∀ l:LN,r6 d l<=g1 (l.map (r9 f)):=fun l=>by induction l with | nil=>exact Nat.le_refl 0 | cons w _ ih=>rw [mp];exact Nat.add_le_add (t5 dm w) ih
  have:=mk u a (b2 v (r9 f b) (r.map (r9 f)));have:=mk v b (r.map (r9 f));have:=m3 r;have:=t5 dm (n0 o a b);omega
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,r7 u (r8 s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z:L SliceD} {C:L (Nat×L N3)} (hZ:∀ s ∈ Z,SliceProp u R T s) (hC:C.all (Nat.blt ·.1 Z.length)=true):u=true->∀ c ∈ C.map (mkCut u Z),u9 R T c:=fun hu c hc=>by
 subst hu;obtain ⟨q,hq,rfl⟩:=mm.mp hc
 have hi:q.1<Z.length:=by simpa only [bl] using ae.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by rw [gd,getElem?_eq_getElem hi];exact getElem_mem hi
 obtain ⟨⟨f,rt,dm,bs,nc,lo⟩,hv⟩:=hZ _ hm rfl
 have t9:∀ (cs:L N3) {bk p P},g4 (rt.map h8) p bk->t0 f bk P->∃ n,g4 (rt.map h8) (p+cs.length) n/\t0 f n (r7 true P cs):=fun cs=>by
  induction cs with
  | nil=>exact fun hr hP=>⟨_,hr,hP⟩
  | cons c cs ih=>
   intro bk p P hr hP
   have gd0:∀ i,g2 bk (r9 f (P.getD i 0)):=fun i=>by rw [gd];cases h:P[i]? with | none=>exact .inr (.inl ⟨false,funext fun r=>(n1 (f r) 0).trans (bz _)⟩) | some a=>exact hP a (mem_of_getElem? h)
   obtain ⟨n,h1,h2,h3,_⟩:=t7 c.1 _ _ hr hP (gd0 c.2.1) (gd0 c.2.2)
   obtain ⟨o,o1,o2⟩:=ih h1 fun v hv=>(ma.mp hv).elim (h2 v) (ms.mp ·▸h3)
   exact ⟨o,by rw [lc,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
 have g0':g4 (rt.map h8) 0 (rt.map h8):=rfl
 obtain ⟨bk,b1,b2⟩:=t9 q.2 g0' fun v hv'=>by obtain ⟨j,hj,rfl⟩:=mm.mp hv';rw [t1 dm];exact bs _ (m3m (hv j hj))
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def v1 (f:a4->a4) (a:a3):=h9 fun r=>c1 (f r) a
theorem v3 (f:a4->a4) (o:∀ y,∃ x,f x=y) {a b:a3} (h:v1 f a=v1 f b):a=b:=c6 fun r=>by obtain ⟨x,hx⟩:=o r;have e:=congrArg (c1 x) h;simp only [v1,j0,hx] at e;exact e
theorem v4 {T k S} (h:b3 T k S) (f:a4->a4) (o:∀ y,∃ x,f x=y):b3 (v1 f T) k (S.map (v1 f)):=by
 have vb:∀ d a b,v1 f (a8 d a b)=a8 d (v1 f a) (v1 f b):=fun d a b=>c6 fun r=>by simp only [v1,j0,c5]
 have pp:∀ v,a9 v->a9 (v1 f v):=fun v p=>⟨fun e=>p.1 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c2]).symm)),fun e=>p.2 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c3]).symm))⟩
 induction k generalizing S with
 | zero=>exact ⟨h.1.map (v1 f),pp _ h.2⟩
 | succ _ ih=>
  obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,hf,r1,r2,nr,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,vb] at h1
  have ni:∀ x (l:L a3),x ∉ l->v1 f x ∉ l.map (v1 f):=fun x l hx m=>by obtain ⟨y,hy,q⟩:=mm.mp m;exact hx (v3 f o q▸hy)
  exact ⟨v1 f a,v1 f b,r.map (v1 f),d,u,v,hd,hp.map (v1 f),pp _ ha,pp _ hb,fun q=>e (v3 f o q),vb d a b▸ni _ _ hf,ni _ _ r1,ni _ _ r2,a2 nr fun _ _ _ _=>v3 f o,h1⟩
def v5:Nat->Nat | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360 | 3=>280375465148160 | _=>4294901760
def v6:Nat->Nat | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760 | 3=>71776119077928960 | _=>281470681743360
def v7:Nat->Nat | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495 | 3=>18374687579166474495 | _=>18446462598732906495
def v8:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def v9 (i v:Nat):Nat:=Nat.lor (Nat.lor (Nat.land v (v7 i)) (Nat.land v (v5 i)<<<v8 i)) (Nat.land v (v6 i)>>>v8 i)
def x0 (i:Nat) (r:a4):a4:=if (v5 i).testBit r.val then Fin.ofNat 64 (r.val+v8 i) else if (v6 i).testBit r.val then Fin.ofNat 64 (r.val - v8 i) else r
def x1 (i:Nat) (r:a4):Prop:=
 ((v7 i).testBit r.val=true/\(x0 i r).val=r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\v8 i<=r.val/\(x0 i r).val=r.val - v8 i/\(v5 i).testBit (r.val - v8 i)=true/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\(x0 i r).val=v8 i+r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=true)
theorem x2:∀ (i:Fin 5) (r:a4),x1 i.val r/\x0 i.val (x0 i.val r)=r:=by unfold x1;decide+kernel
theorem x3 (i:Nat) (hi:i<5) (v:Nat):m4 (v9 i v)=v1 (x0 i) (m4 v):=c6 fun r=>by
 simp only [v1,j0,n1,v9,n3,Nat.testBit_shiftRight,n2,show (Nat.land v (v5 i)<<<v8 i).testBit r.val=(decide (v8 i<=r.val)&&(v.testBit (r.val - v8 i)&&(v5 i).testBit (r.val - v8 i))) by rw [<-n2];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (v5 i))]
 rcases (x2 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (x0 i r).val=r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [bat,baf,bof];rw [h3];simp only [baf,bof,bat]
 · change (x0 i r).val=r.val - v8 i at h3;rw [h3,h1,h4,h5,decide_eq_true h2];simp only [baf,bat,bta,bfo,bof]
 · change (x0 i r).val=v8 i+r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [baf,bfo,bat];rw [h3];simp only [baf,bfo,bat]
def x4 (l:LN) (v:Nat):Nat:=l.foldl (fun v i=>v9 i v) v
theorem x5:∀ (l:LN) (_ :∀ i ∈ l,i<5) {a b:Nat},m4 (x4 l a)=m4 (x4 l b)->m4 a=m4 b
 | [],_,_,_,h=>h
 | i::l,hl,a,b,h=>by have hi:=hl i (.head _);have e:=x5 l (fun j hj=>hl j (.tail _ hj)) h;rw [x3 i hi a,x3 i hi b] at e;exact v3 (x0 i) (fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩) e
def x6 (T:Nat) (l:LN):B:=l.all (Nat.blt · 5)&&Nat.beq (x4 l T) T
theorem x7 {T k} (l:LN) (hT:x6 T l=true) (s:LN) (h:k9 (m4 T) k ((s.map (x4 l)).map m4)):k9 (m4 T) k (s.map m4):=by
 simp only [x6,ba,ae,bl] at hT
 have hp:∀ (l:LN),(∀ i ∈ l,i<5)->∀ T (s:LN),k9 (m4 (x4 l T)) k ((s.map (x4 l)).map m4)->k9 (m4 T) k (s.map m4):=fun l=>by
  induction l with
  | nil=>exact fun _ _ s hs=>by rwa [show s.map (x4 [])=s from map_id s] at hs
  | cons i l ih=>
   intro hl T s hs;have hi:=hl i (.head _)
   have s':=ih (fun j hj=>hl j (.tail _ hj)) (v9 i T) (s.map (v9 i)) (by rwa [show (s.map (v9 i)).map (x4 l)=s.map (x4 (i::l)) by rw [map_map];rfl])
   intro k' hk run;have r2:=v4 run (x0 i) fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩
   rw [<-x3 i hi T,<-show (s.map (v9 i)).map m4=(s.map m4).map (v1 (x0 i)) by simp only [map_map,Function.comp_def,x3 i hi]] at r2;exact s' k' hk r2
 exact hp l hT.1 T s (by rw [be hT.2];exact h)
abbrev y3:=Nat×Nat×Nat×Nat×Nat×Nat
abbrev y4:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat×B
def mkKwM (_ :y3):y4:=(0,0,0,0,0,0,0,0,false)
def ofL:LN->Nat | []=>0 | x::xs=>Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem z1 {v i:Nat} (h:v<2^i):v.testBit i=false:=by rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
theorem z3:∀ i a b,(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&& !(b.testBit i)):=fun i=>by
 have hm:∀ a b,(a&&&b)%2=a%2*(b%2):=fun a b=>by have t:=Nat.testBit_and a b 0;simp only [Nat.testBit_zero] at t;rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rcases m2o (a&&&b) with h3 | h3<;>rw [h1,h2,h3] at t ⊢<;>first | rfl | cases t
 induction i with
 | zero=>intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b;change (a - (a&&&b)).testBit 0=_;simp only [Nat.testBit_zero];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m ⊢<;>have:(a - (a&&&b))%2=a%2 - (a&&&b)%2:=(by omega)<;>rw [this,h1,m]<;>decide
 | succ i ih=>
  intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b
  have hd:(a&&&b)/2=a/2&&&b/2:=by simpa only [Nat.pow_one] using @Nat.and_div_two_pow a b 1
  have hs:(a - (a&&&b))/2=a/2 - (a/2&&&b/2):=by rw [<-hd];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m<;>omega
  change (a - (a&&&b)).testBit (i+1)=_;rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,hs];exact ih (a/2) (b/2)
def z7 (N:Nat):Nat->Nat | 0=>0 | m+1=>Nat.add 1 (Nat.mul (z7 N m) (Nat.pow 2 N))
theorem z8 (N:Nat):∀ m x,x<2^N->Nat.mul x (z7 N m)<2^(m*N)
 | 0,_,_=>by simp only [z7,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=z8 N m x hx;change x*z7 N m<_ at ih;change x*(1+z7 N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,<-Nat.mul_assoc,Nat.succ_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul,Nat.add_comm];exact Nat.add_lt_add_left hx _) (Nat.mul_le_mul_right _ ih)
theorem z9 (N:Nat):∀ m x,x<2^N->∀ i j,i<m->j<N->(Nat.mul x (z7 N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,_,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  rw [show Nat.mul x (z7 N (m+1))=2^N*Nat.mul x (z7 N m)+x by change x*(1+z7 N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<-Nat.mul_assoc,Nat.mul_comm _ (2^N)];rfl,Nat.testBit_two_pow_mul_add _ hx]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,it_]
  | succ i'=>have h0:¬(Nat.succ i'*N+j<N):=(by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega);simp only [h0,↓reduceIte];rw [Nat.succ_mul,show i'*N+N+j - N=i'*N+j by omega];exact z9 N m x hx i' j (by omega) hj
def aa0 (bm pn w:Nat):LN->Nat | []=>0 | m::ms=>Nat.lor (bif m8 w m then bm else 0) (Nat.mul (aa0 bm pn w ms) pn)
theorem aa1 (N w:Nat):∀ P:LN,aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [map_nil,aa0,length_nil,Nat.zero_mul,Nat.pow_zero];decide
 | p::ps=>by
  simp only [mp,aa0,lc,Nat.succ_mul,n6]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) (pl (Nat.le_add_left N _))) ?_
  change aa0 _ _ _ _*2^N<2^(ps.length*N+N);rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right (aa1 N w ps) (Nat.two_pow_pos N)
theorem aa2 (N w:Nat):∀ (P:LN) i j (_ :i<P.length) (_ :j<N),(aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by cases hi
 | p::ps,i,j,hi,hj=>by
  simp only [mp,aa0,n3,n6];let A:=aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))
  have hb:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  have hs:∀ k,(Nat.mul A (Nat.pow 2 N)).testBit k=(decide (k>=N)&&A.testBit (k - N)):=fun k=>by change (A*2^N).testBit k=_;rw [<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,getElem_cons_zero];rw [hs,decide_eq_false (by omega),bfa,bof];cases w.testBit p;exact bz _;change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  | succ i'=>
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=z1 (Nat.lt_of_lt_of_le hb (pl (by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega)))
   simp only [getElem_cons_succ];rw [h1,bfo,hs,Nat.succ_mul,decide_eq_true (by omega),bta,show i'*N+N+j - N=i'*N+j by omega]
   exact aa2 N w ps i' j (Nat.lt_of_succ_lt_succ hi) hj
theorem aa6 {T k:Nat} {P Q l:LN} {m:Nat} (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true) (hQ:Q.all (fun q=>Nat.blt q 64&& !(T.testBit q))=true) (hlt:m<2^(P.length*Q.length)) (hne:Nat.beq m (2^(P.length*Q.length) - 1)=false) (hcov:∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]):k9 (m4 T) k (l.map m4):=by
 have hex:∃ idx<P.length*Q.length,m.testBit idx=false:=Classical.byContradiction fun h=>by
  have heq:m=2^(P.length*Q.length) - 1:=eqb fun idx=>by
   rw [Nat.testBit_two_pow_sub_one];by_cases hi:idx<P.length*Q.length
   · simp only [hi,dt];cases hb:m.testBit idx;exact False.elim (h ⟨idx,hi,hb⟩);rfl
   · simp only [hi,df];exact z1 (Nat.lt_of_lt_of_le hlt (pl (by omega)))
  rw [heq,Nat.beq_refl] at hne;cases hne
 obtain ⟨d,hd,tb⟩:=hex
 have qp:0<Q.length:=Classical.byContradiction fun h=>by have:Q.length=0:=(by omega);rw [this,Nat.mul_zero] at hd;omega
 have hi:d/Q.length<P.length:=Nat.div_lt_of_lt_mul (Nat.mul_comm P.length Q.length▸hd)
 have hj:d%Q.length<Q.length:=Nat.mod_lt d qp
 have pi:=ae.mp hP P[d/Q.length] (getElem_mem hi);have qj:=ae.mp hQ Q[d%Q.length] (getElem_mem hj);simp only [ba,bl,bn] at pi qj
 intro _ _ run;obtain ⟨v,hv,ne⟩:=k5 run (r:=⟨P[d/Q.length],pi.1⟩) (s:=⟨Q[d%Q.length],qj.1⟩) (by rw [n1,n1,pi.2,qj.2];decide)
 obtain ⟨x,hx,rfl⟩:=mm.mp hv;apply ne;rw [n1,n1];exact hcov _ _ hi hj x hx ((Nat.mul_comm _ _▸Nat.div_add_mod d Q.length).symm▸tb)
def aa7:Nat->L t->L t->L (L t) | _,a,[]=>bif a.isEmpty then [] else [a.reverse] | 0,a,x::xs=>a.reverse::aa7 15 [x] xs | n+1,a,x::xs=>aa7 n (x::a) xs
def toC16 (l:L t):L (L t):=aa7 16 [] l
def aa8 (cs:L (L t)) (i:Nat):Option t:=match p5 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa9 {l:L t} {i:Nat} {x:t} (h:aa8 (toC16 l) i=some x):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 unfold aa8 at h;cases hb:p5 (toC16 l) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;rcases gm (p6 hb) (p6 h) with hm | hm;cases hm;exact hm
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L LN)×Nat
def oldHint (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,n1,nl,cs,ps,nx,_):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa8 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def bnPat (u v w z : Bool) : Prop := u ≠ v → w ≠ z → u ≠ w

def bnOp (d : Nat) (u v : Bool) : Bool :=
  if d=0 then u && v else if d=1 then u || v else if d=2 then u && !v else !u && v

theorem bnFinite : ∀ d : Fin 4, ∀ u v w z x y : Bool, bnPat u v w z →
    bnPat (bnOp d u x) (bnOp d v x) (bnOp d w y) (bnOp d z y) ∧
    bnPat (bnOp d x u) (bnOp d x v) (bnOp d y w) (bnOp d y z) := by
  unfold bnPat
  decide +kernel

def bnFlat (p n q m : a4) (a : a3) : Prop := c1 p a = c1 n a ∧ c1 q a = c1 m a

def bnSafe (p n q m : a4) (a : a3) : Prop := bnPat (c1 p a) (c1 n a) (c1 q a) (c1 m a)

theorem bnFlatGate {p n q m x y} (d : Nat) (hx : bnFlat p n q m x) (hy : bnFlat p n q m y) :
    bnFlat p n q m (a8 d x y) := by
  obtain ⟨px,qx⟩ := hx
  obtain ⟨py,qy⟩ := hy
  constructor <;> simp only [c5,px,py,qx,qy]

theorem bnSafeGate {p n q m x y d} (hd : d < 4) (hx : bnSafe p n q m x)
    (hy : bnFlat p n q m y) :
    bnSafe p n q m (a8 d x y) ∧ bnSafe p n q m (a8 d y x) := by
  obtain ⟨py,qy⟩ := hy
  have h := bnFinite ⟨d,hd⟩ (c1 p x) (c1 n x) (c1 q x) (c1 m x) (c1 n y) (c1 m y) hx
  simpa only [bnSafe,c5,py,qy,bnOp] using h

theorem bnRun {T : a3} (p n q m : a4) {k S} (run : b3 T k S)
    (tight : S.length = k+1) (v : a3) (hv : bnSafe p n q m v)
    (others : ∀ w ∈ S, w ≠ v → bnFlat p n q m w) : bnSafe p n q m T := by
  induction k generalizing S v with
  | zero =>
    by_cases e : T=v
    · exact e ▸ hv
    · have f := others T (run.1.mem_iff.mpr (.head _)) e
      exact fun h => False.elim (h f.1)
  | succ k ih =>
    obtain ⟨x,y,r,d,jx,jy,hd,perm,_,_,ne,_,xr,yr,_,tail⟩ := run
    have childBound := c0 tail
    have sz := perm.length_eq
    have drop : jx = false ∧ jy = false := by
      cases jx <;> cases jy <;>
        simp only [b2,Bool.false_eq_true,ite_false,ite_true,List.length_cons] at childBound sz <;> first | exact ⟨rfl,rfl⟩ | exfalso; omega
    obtain ⟨rfl,rfl⟩ := drop
    change b3 T k (a8 d x y :: r) at tail
    have ct : (a8 d x y :: r).length = k+1 := by simp only [List.length_cons] at sz ⊢; omega
    have X := others x (perm.mem_iff.mp (.head _))
    have Y := others y (perm.mem_iff.mp (.tail _ (.head _)))
    have R : ∀ w ∈ r, w ≠ v → bnFlat p n q m w :=
      fun w hw h => others w (perm.mem_iff.mp (.tail _ (.tail _ hw))) h
    by_cases ex : x=v
    · subst v
      apply ih tail ct (a8 d x y) (bnSafeGate hd hv (Y (Ne.symm ne))).1
      intro w hw h
      rcases List.mem_cons.mp hw with e | rmem
      · exact (h e).elim
      · exact R w rmem (fun e => xr (e ▸ rmem))
    · by_cases ey : y=v
      · subst v
        apply ih tail ct (a8 d x y) (bnSafeGate hd hv (X ne)).2
        intro w hw h
        rcases List.mem_cons.mp hw with e | rmem
        · exact (h e).elim
        · exact R w rmem (fun e => yr (e ▸ rmem))
      · apply ih tail ct v hv
        intro w hw h
        rcases List.mem_cons.mp hw with e | rmem
        · exact e ▸ bnFlatGate d (X ex) (Y ey)
        · exact R w rmem h

theorem tightBinate {T : a3} {k : Nat} {S : List a3} (p n q m : a4) (a : a3)
    (hs : S.length = k+1)
    (ht : c1 p T = true ∧ c1 n T = false ∧ c1 q T = true ∧ c1 m T = false)
    (ha : c1 p a ≠ c1 q a)
    (others : ∀ w ∈ S, w ≠ a → c1 p w = c1 n w ∧ c1 q w = c1 m w) : k9 T k S := by
  intro j hj run
  have sz := c0 run
  have eq : j=k := by omega
  subst j
  have good := bnRun p n q m run hs a (fun _ _ => ha) others
  have bad := good (by rw [ht.1,ht.2.1];decide) (by rw [ht.2.2.1,ht.2.2.2];decide)
  exact bad (ht.1.trans ht.2.2.1.symm)

def orientRow (i : Nat) : a4 := ⟨i % 64, Nat.mod_lt _ (by decide)⟩

def orientOK (T k : Nat) (s : List a3) (packed : Nat) : Bool :=
  let p := orientRow packed
  let n := orientRow (packed / 64)
  let q := orientRow (packed / 4096)
  let m := orientRow (packed / 262144)
  decide (s.length = k + 1) &&
  ((c1 p (m4 T) && !c1 n (m4 T)) && (c1 q (m4 T) && !c1 m (m4 T))) &&
  s.any (fun a => (c1 p a != c1 q a) &&
    s.all (fun w => (w == a) || ((c1 p w == c1 n w) && (c1 q w == c1 m w))))

theorem orientOKProof {T k s packed}
    (htight : ∀ (p n q m : a4) (a : a3), s.length = k + 1 →
      (c1 p (m4 T) = true ∧ c1 n (m4 T) = false ∧ c1 q (m4 T) = true ∧ c1 m (m4 T) = false) →
      c1 p a ≠ c1 q a →
      (∀ w ∈ s, w ≠ a → c1 p w = c1 n w ∧ c1 q w = c1 m w) → k9 (m4 T) k s)
    (h : orientOK T k s packed = true) : k9 (m4 T) k s := by
  simp only [orientOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.any_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨len, ⟨⟨t₁,t₂⟩, t₃, t₄⟩⟩, a, _, diff, other⟩ := h
  exact htight _ _ _ _ a len ⟨t₁,t₂,t₃,t₄⟩ diff
    (fun w hw hwa => (other w hw).resolve_left hwa)

def orientTable : Array Nat := #[3162250,8249475,11698180,6107140,5849155,8237060,538590,5849610,3163550,6111235,3428490,5851918,14639235,3989635,8204292,11698310,8237190,8249347,3424394,6115395,2114974,6107142,566020,3162243,5845060,6111299,6115331,11550858,6139908,5849603,6250627,8204422,6107204,6112015,6107205,8232965,3162266,6111755,11698245,3163546,6152323,6107268,6107141,11700175,8204293,11931782,11666836,6107270,5873668,3170442,8183939,8212490,6042437,6042372,537550,6049859,537374,8233091,3424387,6116175,11964485,5849611,11669638,11699590,11698308,14504003,11931652,11931780,5851975,14639242,6093622,3977220,1851395,5849091,6115850,5849667,3166346,3313095,11757007,3719170,1847300,537348,6245135,8204294,3186692,8204420,6045699,6111759,540739,3163290,3229086,5844996,3420164,3163294,11665550,2373022,8237188,8249859,11670918,11669636,11666820,1581125,3989505,1851915,537358,1589315,6115919,5890052,5849614,8208394,536580,537098,5784094,6116110,11698243,5849162,5849871,8171540,6050590,8249348,6111758,538398,11964420,3452932,8183955,3163274,5890820,6242826,11670991,11698244,7622790,3162270,14442627,14446723,6054026,14434307,1855490,2920450,3989507,1855555,6045763,3429790,8204430,565252,3429774,8204426,8138910,3166362,8138890,5849675,8237062,6041620,3429514,7622794,3167386,8212618,11579396,5851919,8138886,3428486,14438467,16572547,11666895,11755524]
def exactNumericHint (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,_,n1,nl,_,_,_,target):=c
 if i < n1+nl then oldHint c r a b z u v i
 else orientOK target k (o9 r a b z u v) (orientTable[i-(n1+nl)]?.getD 0)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let groupCount := (c.2.2.1 + 3) / 4
 if i < groupCount then (List.range 4).any (fun j => exactNumericHint c r a b z u v (i*4+j))
 else exactNumericHint c r a b z u v (i-groupCount+c.2.2.1)
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else match hs with | h::hs'=>if ab0 c (p++q) a b z u v h then some hs' else none | []=>none
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (p q hs:LN):Option LN:=
 let m:=Nat.lor kR kz
 ab2 c rl p q a b z false false m (ab2 c rl p q a b z false true (Nat.lor m kb) (ab2 c rl p q a b z true false (Nat.lor m ka) (ab2 c rl p q a b z true true (Nat.lor m (Nat.lor ka kb)) (some hs))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (p q:LN):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some hs else ab3 c rl a b z ka kb kR kz p q hs
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q hs:LN):Option LN:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) p q (some hs)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) p q h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) p q h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) p q h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | y::bs,_::q,_::sfs,pk,hs=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q hs with | none=>none | some hs'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | x::as,_::q,_::sfs,pk,hs=>
  match ab5 c rl s x p as q sfs pk hs with | none=>none | some hs'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 hs
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0 c T bm pn rm P Q ss hs'
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L LN)) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx,T) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (T:Nat) (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC16 nx,T)
def ac2 (P Q:LN) (x:N4):Prop:=x.2.1<2^(P.length*Q.length)/\x.2.2.1<2^(P.length*Q.length)/\x.2.2.2<2^(P.length*Q.length)/\x.1<2^64/\∀ i j (_ :i<P.length) (_ :j<Q.length),x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i]/\x.2.2.1.testBit (i*Q.length+j)=x.1.testBit Q[j]/\x.2.2.2.testBit (i*Q.length+j)=(x.1.testBit P[i]!=x.1.testBit Q[j])
def ac3 (P Q:LN) (m:Nat) (l:LN):Prop:=m<2^(P.length*Q.length)/\∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]
theorem ac4 {P Q m1 m2 l1 l2} (h1:ac3 P Q m1 l1) (h2:ac3 P Q m2 l2):ac3 P Q (Nat.lor m1 m2) (l1++l2):=
 ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>by rw [n3,Bool.or_eq_false_iff] at hm;exact (ma.mp hw).elim (h1.2 i j hi hj w · hm.1) (h2.2 i j hi hj w · hm.2)⟩
theorem ac5 {P Q x} (hx:ac2 P Q x):ac3 P Q x.2.2.2 [x.1]:=
 ⟨hx.2.2.1,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;have hb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at hb;revert hb;cases x.1.testBit P[i]<;>cases x.1.testBit Q[j]<;>decide⟩
theorem ac6 {P Q pk p} {x:N4} (hx:ac2 P Q x) (hk:ac3 P Q pk p):ac3 P Q (Nat.lor pk x.2.2.2) (x.1::p):=by
 have c:=ac4 (ac5 hx) hk;rwa [show Nat.lor x.2.2.2 pk=Nat.lor pk x.2.2.2 from Nat.or_comm ..] at c
theorem ac7 (P Q:LN):∀ (ws:L N4),(∀ x ∈ ws,ac2 P Q x)->ac3 P Q ((ab1 ws).headD 0) (ws.map Prod.fst)
 | [],_=>⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
 | x::xs,hxs=>by
  have ih:=ac7 P Q xs fun y hy=>hxs y (.tail _ hy);have hx:=ac5 (hxs x (.head _))
  unfold ab1;cases hs:ab1 xs with
  | nil=>rw [hs,headD_nil] at ih;have lz:Nat.lor x.2.2.2 0=x.2.2.2:=eqb fun i=>(by rw [n3,bz,bof]);rw [headD_cons,mp,<-lz,<-singleton_append];exact ac4 hx ih
  | cons=>rw [hs,headD_cons] at ih;simpa only [headD_cons,mp,singleton_append] using ac4 hx ih
theorem ab2x {c rl p q a b z u v m o r} (h:ab2 c rl p q a b z u v m o=some r):∃ hs,o=some hs/\ab2 c rl p q a b z u v m (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz p q o r} (h:k7b_1 c rl s a b z ka kb kR kz p q o=some r):∃ hs,o=some hs/\k7b_1 c rl s a b z ka kb kR kz p q (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem exactNumericHint_sound {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:exactNumericHint (q1 T t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 unfold exactNumericHint at h
 dsimp only [q1] at h
 split at h
 next =>
  clear ‹hi < _›
  have ht':=ht rfl;unfold oldHint at h;dsimp only at h
  cases e1:Nat.blt hi t.cuts.length
  · rw [e1,bcf] at h;cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
    · rw [e2,bcf] at h
      cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
      | none=>rw [hp1] at h;cases h
      | some l=>cases hn1:aa8 (toC16 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
        | none=>rw [hp1,hn1] at h;cases h
        | some sn=>
         rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
         have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
         have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
         rw [<-p2];apply x7 l sy
         have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
          have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
          exact hg _ (p2 ..▸nk)
         exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp (ha x hx);exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa9 hn1))
    · rw [e2,bct] at h;cases h
  · rw [e1,bct] at h;cases hg:aa8 (toC16 t.cuts) hi with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;exact v0 (ht'.1 ct (aa9 hg)) h
 next =>
  exact orientOKProof (fun p n q m a => tightBinate p n q m a) h
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 T t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 unfold ab0 at h
 dsimp only at h
 split at h
 · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
   exact exactNumericHint_sound ht hn nk hj
 · exact exactNumericHint_sound ht hn nk h
theorem ad2 {R T t k nx s x y kR o u v p q hs ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hpk:ab4 (q1 T t k nx) (s.length - 2) s x y kR p q hs=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 T t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m hs' hs'' ex},ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl p q a b z u v m (some hs')=some hs''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m hs' hs'' ex hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    cases hs' with | nil=>cases br | cons hi _=>dsimp only at br;cases ok:ab0 C pq a b z u v hi;rw [ok] at br;cases br;exact ad0 ht hn nk ok
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {hs1 hs2},uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) p q (some hs1)=some hs2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz hs1 hs2 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp hs';exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨_,g3,c4⟩:=ab2x h4;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,_,c1⟩:=ab2x g1
  cases u<;>cases v
  · exact cbr (ac4 hkR kz) (ep false false) c4
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨_,g3,r4⟩:=ab4x hpk;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,_,r1⟩:=ab4x g1
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {c:q0} {rl:Nat} {s P Q:LN} {x:N4}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 c rl s x p ws ww (ab1 ws) pk hs=some ho->∀ w ∈ ws,ac9 c rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hw;cases hw
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo w hw;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases pe:ab4 c rl s x hd (Nat.lor pk sf) p q hs with | none=>rw [pe] at hgo;cases hgo | some hs1=>
     rw [pe] at hgo;dsimp only at hgo
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,hs,hs1,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) w hw
       exact ⟨a,b,k,h1,h2,p'.trans (by rw [mp];exact perm_middle.symm),k',e'⟩
theorem ad4 {c:q0} {rl:Nat} {s P Q:LN}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 c rl s p ws ww (ab1 ws) pk hs=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 c rl s P Q (p++ws.map Prod.fst) x y\/ac8 c rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases bk0:ab5 c rl s hd p tl q (sf::sfs) pk hs with | none=>rw [bk0] at hgo;cases hgo | some hs1=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 c rl s hd p tl q (ab1 tl) pk hs=some hs1:=st▸bk0
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk y hy';exact .inl ⟨a,b,k,h1,h2,(Perm.cons x.1 p').trans hm,k',e'⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk x hx';exact .inr ⟨a,b,k,h1,h2,(Perm.cons y.1 p').trans hm,k',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩) (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (h:ab8 (q1 T t k nx) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=an.mpr ⟨x,hx,Nat.beq_refl x⟩;rw [pr.2] at this;cases this
   let N:=t.xts.length;let wi:=s.map (ab7 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) (z7 N t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have fst:wi.map Prod.fst=s:=by rw [map_map];exact (map_congr_left fun _ _=>rfl).trans (map_id s)
   have hwi:∀ x ∈ wi,ac2 t.mts t.xts x:=fun x hx=>by
    obtain ⟨w,hw,rfl⟩:=mm.mp hx;unfold ab7
    have hu:=aa1 N w t.mts;have q1:aa0 1 2 w (t.xts.map (Nat.pow 2))<2^N:=by simpa only [Nat.mul_one] using aa1 1 w t.xts
    have hv:=z8 N t.mts.length _ q1
    refine ⟨hu,hv,Nat.xor_lt_two_pow hu hv,lt w hw,fun i j hi hj=>?_⟩
    have eu:=aa2 N w t.mts i j hi hj
    have ev:(Nat.mul (aa0 1 2 w (t.xts.map (Nat.pow 2))) (z7 N t.mts.length)).testBit (i*N+j)=w.testBit t.xts[j]:=by rw [z9 N t.mts.length _ q1 i j hi hj];simpa only [Nat.mul_one,Nat.add_zero] using aa2 1 w t.xts j 0 hj Nat.zero_lt_one
    exact ⟨eu,ev,by rw [n4,eu,ev]⟩
   intro k' hk run;cases k' with
   | zero=>exact Tm (run.1.mem_iff.mpr (.head _))
   | succ k'=>
    obtain ⟨a',b',r',d,u,v,hd,hp,_,_,_,fr,_,_,_,tl⟩:=run
    have hpr:=b9 tl _ (.head _);have hl:(a8 d a' b'::b2 u a' (b2 v b' r')).length<=k+1:=Nat.le_trans (c0 tl) (by omega)
    obtain ⟨a,ha,rfl⟩:=mm.mp (hp.mem_iff.mp (.head _));obtain ⟨c,hc,rfl⟩:=mm.mp (hp.mem_iff.mp (.tail _ (.head _)))
    have ac:a≠c:=fun e=>(nc.mp (hp.nodup_iff.mpr ndW)).1 (e▸.head _)
    rw [<-fst] at ha hc;obtain ⟨xa,hxa,ea⟩:=mm.mp ha;obtain ⟨xc,hxc,ec⟩:=mm.mp hc
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->ab4 (q1 T t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hpk) k' (by omega) tl
    rcases ad4 (c:=q1 T t k nx) (rl:=s.length - 2) wi s [] 0 hs ho fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC16 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 at h;rw [bta] at h
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 T t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 T t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ad9s:Nat->Nat->LN->LN | 0,w,r=>w::r | k+1,w,r=>Nat.mod w 16::ad9s k (Nat.div w 16) r
def ad9:LN->LN | []=>[] | w::ws=>ad9s 15 w (ad9 ws)
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def ae1n:Nat->Nat->LN->Option (Nat×LN) | 0,a,r=>some (a,r) | k+1,a,x::r=>ae1n k (Nat.add x (Nat.mul 16 a)) r | _,_,[]=>none
def ae1 (pl:L LN) (pv:Nat):Nat->LN->LN->LN
 | 0,_,a=>a.reverse | _+1,[],a=>a.reverse
 | n+1,b::bs,a=>
  if Nat.blt b 11 then let h:=ad8 pl b;ae1 pl h n bs (h::a)
  else if Nat.blt b 14 then match bs with | x::r=>let h:=ad8 pl (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x));ae1 pl h n r (h::a) | []=>a.reverse
  else if Nat.beq b 14 then match bs with | r::rs=>if Nat.beq r 15 then match rs with | r0::r1::r2=>ae1 pl pv n r2 (ae0 pv (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) a) | _=>a.reverse else ae1 pl pv n rs (ae0 pv (Nat.add r 2) a) | []=>a.reverse
  else match bs with
  | c::rs=>
   if Nat.blt c 13 then match rs with | b2::r2=>let h:=ad8 pl (Nat.add 59 (Nat.add (Nat.mul 16 c) b2));ae1 pl h n r2 (h::a) | []=>a.reverse
   else match ae1n (if Nat.beq c 13 then 3 else if Nat.beq c 14 then 4 else 6) 0 rs with | some (h,r2)=>ae1 pl h n r2 (h::a) | none=>a.reverse
  | []=>a.reverse
def decHints (pl:L LN) (tk:Nat) (ws:LN):LN:=ae1 pl 0 tk (ad9 ws) []
def fOf (T:Nat) (x:Fin 6->B):B:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ae2 (T:Nat):Nat:=if T.testBit 0 then T^^^m5 else T
def ae3:L a3:=o1 [0,1,2,3,4,5]
def ae4 (r:a4) (i:Fin 6):B:=c1 r (ae3.getD i.val a5)
theorem ae5:∀ p:a4,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=fun p=>by
 unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 have hb:∀ k:Nat,(if p.val.testBit k=true then 2^k else 0)=(p.val/2^k%2)*2^k:=fun k=>by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases m2o (p.val/2^k) with h | h<;>rw [h];simp only [bne_self_eq_false,bf,↓reduceIte,Nat.zero_mul];exact (Nat.one_mul _).symm
 simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,hb];have:=p.isLt;omega
theorem ae7 (T:Nat) (r:a4):c1 r (m4 T)=fOf T (ae4 r):=by
 have eq:ae4 r=fun i:Fin 6=>r.val.testBit i.val:=funext ((by decide+kernel:∀ (r:a4) (i:Fin 6),ae4 r i=r.val.testBit i.val) r)
 rw [n1];unfold fOf;rw [eq,ae5 r]
theorem ae8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:a4):c1 r ((d8 C.gates ae3).getD i a5)=(C.wires (ofFn (ae4 r))).getD i false:=by
 have hs:ofFn (ae4 r)=ae3.map (c1 r):=by change ofFn (c1 r ∘ fun i:Fin 6=>ae3.getD i.val a5)=_;rw [<-map_ofFn];rfl
 rw [<-f2,f4 _ _ _ (fun g hg=>(h g hg).1),hs];rfl
def ae9 (b0 b1 b2 b3 b4 b5:B):a4:=⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0)+(bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem af0:∀ (b0 b1 b2 b3 b4 b5:B) (i:Fin 6),ae4 (ae9 b0 b1 b2 b3 b4 b5) i=(match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by decide+kernel
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C) (heq:((d8 C.gates ae3).getD C.output a5==m4 T)=true):∀ x:Fin 6->B,C.eval (ofFn x)=fOf T x:=fun x=>by
 have hs:ae4 (ae9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=funext fun i=>by rw [af0];match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
 rw [<-hs];change (C.wires (ofFn (ae4 _))).getD C.output false=_;rw [<-ae8 C h C.output _,eq_of_beq heq,ae7]
def af1 (a b:L B):Prop:=a.length=b.length/\∀ i,a.getD i false=true->b.getD i false=true
def af2 (w:L B) (g:Gate):L B:=w++[g.op.eval (g.inputs.map (w.getD · false))]
theorem af3 {a b:L B} {u v:B} (h:af1 a b) (hv:u=true->v=true):af1 (a++[u]) (b++[v]):=
 ⟨by simp only [length_append,lc,length_nil,h.1],fun i hi=>by
  simp only [gd] at hi ⊢;by_cases hl:i<a.length
  · rw [getElem?_append_left hl] at hi;rw [getElem?_append_left (h.1▸hl)];exact h.2 i (by simpa only [gd] using hi)
  · rw [getElem?_append_right (Nat.le_of_not_lt hl)] at hi;rw [getElem?_append_right (h.1▸Nat.le_of_not_lt hl),<-h.1];cases e:i - a.length with | zero=>rw [e] at hi;exact hv hi | succ=>rw [e] at hi;cases hi⟩
theorem af4 {a b:L B} {g:Gate} (hg:G3 g) (hn:e8 g=false) (h:af1 a b):af1 (af2 a g) (af2 b g):=af3 h fun hv=>by
 simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
 rcases hg with e | e | e<;>rw [e] at hv ⊢
 · simp only [GateOp.eval,ae,mm,id_eq] at hv ⊢;rintro _ ⟨i,hi,rfl⟩;exact h.2 i (hv _ ⟨i,hi,rfl⟩)
 · simp only [GateOp.eval,an,mm,id_eq] at hv ⊢;obtain ⟨_,⟨i,hi,rfl⟩,h1⟩:=hv;exact ⟨_,⟨i,hi,rfl⟩,h.2 i h1⟩
 · simp only [e8,e,Bool.true_eq_false] at hn
theorem af6 (qs:L Gate) (lq:∀ q ∈ qs,G3 q) (h0:qs.countP e8=0):∀ x y,af1 x y->af1 (qs.foldl af2 x) (qs.foldl af2 y):=by
 induction qs with
 | nil=>exact fun _ _ h=>h
 | cons q _ ih=>intro x y h;have hn:e8 q=false:=Bool.eq_false_iff.mpr (countP_eq_zero.mp h0 q (.head _));exact ih (fun r hr=>lq r (.tail _ hr)) (by rw [countP_cons,hn] at h0;exact h0) _ _ (af4 (lq q (.head _)) hn h)
theorem af5 (gs:L Gate) (lg:∀ g ∈ gs,G3 g) (hc:gs.countP e8<=1):
  ∀ a0 a1 a2 a3,af1 a0 a1->af1 a1 a2->af1 a2 a3->af1 (gs.foldl af2 a0) (gs.foldl af2 a1)\/af1 (gs.foldl af2 a2) (gs.foldl af2 a3):=by
 induction gs with
 | nil=>exact fun _ _ _ _ h _ _=>.inl h
 | cons g gs ih=>
  intro a0 a1 a2 a3 h01 h12 h23;have g0:=lg g (.head _);have lt:=fun q hq=>lg q (.tail _ hq)
  cases hn:e8 g
  · exact ih lt (by rw [countP_cons,hn] at hc;exact hc) _ _ _ _ (af4 g0 hn h01) (af4 g0 hn h12) (af4 g0 hn h23)
  · have hz:gs.countP e8=0:=by rw [countP_cons,hn] at hc;simp only [↓reduceIte] at hc;omega
    have e:g.op=GateOp.not:=by cases ho:g.op<;>simp only [e8,ho] at hn<;>first | rfl | cases hn
    cases v1:g.op.eval (g.inputs.map (a1.getD · false))
    · right;refine af6 gs lt hz _ _ (af3 h23 fun v2=>False.elim ?_)
      rw [e] at v1 v2;cases hin:g.inputs with | nil=>rw [hin] at v1;cases v1 | cons i _=>simp only [hin,mp,headD_cons,GateOp.eval,bn,Bool.not_eq_false'] at v1 v2;rw [h12.2 i v1] at v2;cases v2
    · exact .inl (af6 gs lt hz _ _ (af3 h01 fun _=>v1))
theorem g6 (gs:L Gate) (w:L a3) (lg:∀ g ∈ gs,F2 g) {rt p bk} (hp:g4 rt p bk) (hw:∀ v ∈ w,g2 bk (h8 v)):
  ∃ q bk',q<=p+gs.countP (!e8 ·)/\g4 rt q bk'/\∀ v ∈ d8 gs w,g2 bk' (h8 v):=by
 induction gs generalizing w p bk with
 | nil=>exact ⟨p,bk,Nat.le_add_right ..,hp,hw⟩
 | cons g gs ih=>
  have gg:∀ i,g2 bk (h8 (w.getD i a5)):=fun i=>by rw [gd];cases h:w[i]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact hw a (mem_of_getElem? h)
  have st:∃ q0 b0,q0<=p+(if e8 g then 0 else 1)/\g4 rt q0 b0/\g2 b0 (h8 (d7 w g))/\∀ v,g2 bk v->g2 b0 v:=by
   obtain ⟨o,l⟩:=g;obtain ⟨ho,hl⟩:=lg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at ho
   have pr (d:B):∃ q0 b0,q0<=p+1/\g4 rt q0 b0/\g2 b0 (h8 ((l.map (w.getD · a5)).foldr (d4 d) (if d then a5 else a6)))/\∀ v,g2 bk v->g2 b0 v:=by
    have un (v:a3):d4 d v (if d then a5 else a6)=v:=c6 fun i=>by cases d<;>simp only [bf,if_,it_,d5,c3,c2,bat,bof]
    match l with
    | []=>exact ⟨p,bk,by omega,hp,.inr (.inl ⟨!d,funext fun i=>by cases d;exact c3 i;exact c2 i⟩),fun _ h=>h⟩
    | [i]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p,bk,by omega,hp,gg i,fun _ h=>h⟩
    | [i,j]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p+1,_,Nat.le_refl _,⟨d,bk,_,_,hp,gg i,gg j,rfl⟩,by rw [show h8 (d4 d (w.getD i a5) (w.getD j a5))=f7 d (h8 (w.getD i a5)) (h8 (w.getD j a5)) from funext fun r=>by simp only [h8,d5,f7];cases d<;>rfl];exact .inl (.head _),fun _=>h3 _⟩
    | _::_::_::_=>simp only [lc] at hl;omega
   rcases ho with rfl | rfl | rfl;exact pr false;exact pr true
   refine ⟨p,bk,Nat.le_refl _,hp,?_,fun _ h=>h⟩
   cases l with | nil=>exact .inr (.inl ⟨true,funext fun i=>by change c1 i (a7 a5)=true;rw [c4,c2];rfl⟩) | cons i _=>rw [show h8 (d7 w ⟨.not,i::_⟩)=f6 (h8 (w.getD i a5)) from funext fun r=>c4 r _];exact h1 (gg i)
  obtain ⟨q0,b0,hq0,hp0,hz,inc⟩:=st
  obtain ⟨q,bk',hq,hp',fin⟩:=ih (w++[d7 w g]) (fun a ha=>lg a (.tail _ ha)) hp0 fun v hv=>(ma.mp hv).elim (fun h=>inc _ (hw v h)) (ms.mp ·▸hz)
  exact ⟨q,bk',by rw [countP_cons];cases hn:e8 g<;>simp only [hn,bnt,bnf,bf,it_,if_] at hq0 ⊢<;>omega,hp',fin⟩
def af9 (T p0 p1 p2 p3:Nat):B:=Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64&&Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2&&T.testBit p0&& !(T.testBit p1)&&T.testBit p2&& !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ae2 T) Tp=true) (hnm:af9 T p0 p1 p2 p3=true) (_ :baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 2)) {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V):False:=by
 have teq:(if T.testBit 0 then T^^^m5 else T)=Tp:=be hTp
 simp only [af9,ba,bl,bn] at hnm
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
 obtain ⟨C,lg,hs,cor⟩:=h;change C.gates.length<=t at hs
 have lei:∀ (p q:Nat),Nat.beq (Nat.land p q) p=true->af1 (ofFn fun j:Fin 6=>p.testBit j) (ofFn fun j:Fin 6=>q.testBit j):=fun p q hle=>
  ⟨by simp only [length_ofFn],fun i hi=>by simp only [gd,List.getElem?_ofFn] at hi ⊢;split at hi;rename_i hl;simp only [hl,↓reduceDIte,Option.getD_some] at hi ⊢;have he:=congrArg (·.testBit i) (be hle);rw [n2,hi,bta] at he;exact he;cases hi⟩
 have n2c:2<=C.gates.countP e8:=Classical.byContradiction fun h2=>by
  have eb:∀ p (hp:p<64),(C.gates.foldl af2 (ofFn fun i:Fin 6=>p.testBit i)).getD C.output false=T.testBit p:=fun p hp=>by change C.eval _ =_;rw [cor];unfold fOf;have:=ae5 ⟨p,hp⟩;simp only at this;rw [this]
  rcases af5 C.gates (fun g hg=>(lg g hg).1) (by omega) _ _ _ _ (lei p0 p1 h01) (lei p1 p2 h12) (lei p2 p3 h23) with hm | hm
  · have h1:=hm.2 C.output ((eb p0 hp0).trans ht0);rw [eb p1 hp1,ht1] at h1;cases h1
  · have h1:=hm.2 C.output ((eb p2 hp2).trans ht2);rw [eb p3 hp3,ht3] at h1;cases h1
 have sm:∀ gs:L Gate,gs.countP e8+gs.countP (!e8 ·)=gs.length:=fun gs=>by induction gs with | nil=>rfl | cons g _ ih=>rw [countP_cons,countP_cons];cases e8 g<;>simp only [bf,bnf,bnt,it_,if_,lc]<;>omega
 have hsp:=sm C.gates;have g0':g4 (ae3.map h8) 0 (ae3.map h8):=rfl
 obtain ⟨q,bk,hq,bt,all⟩:=g6 C.gates ae3 lg g0' fun v hv=>.inl (m3m hv)
 have hT:g2 bk (h8 (m4 T)):=by
  rw [<-show (d8 C.gates ae3).getD C.output a5=m4 T from BitVec.eq_of_getLsbD_eq fun j hj=>(ae8 C lg C.output ⟨j,hj⟩).trans ((cor (ae4 ⟨j,hj⟩)).trans (ae7 T ⟨j,hj⟩).symm),gd]
  cases h:(d8 C.gates ae3)[C.output]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact all a (mem_of_getElem? h)
 have hit:g2 bk (h8 (m4 Tp)):=by
  rw [<-teq];cases hb0:T.testBit 0
  · exact hT
  · rw [show h8 (m4 (if true=true then T^^^m5 else T))=f6 (h8 (m4 T)) from funext fun r=>by change c1 r (m4 (T^^^m5))= !(c1 r (m4 T));rw [n1,n1,Nat.testBit_xor,show m5.testBit r.val=true by revert r;decide+kernel];cases T.testBit r.val<;>rfl];exact h1 hT
 have:=hf rfl q bk bt hit;omega
end

def equalRows (cols : List Nat) : List Nat :=
  (List.range 64).map fun r => (List.range 6).foldl (fun q i =>
    let c := cols.getD i 0
    let b := if c < 2 then decide (c = 1) else if c < 8 then r.testBit (c - 2) else !(r.testBit (c - 8))
    q + (if b then 2 ^ i else 0)) 0

def equalRow (rows : List Nat) (r : a4) : a4 :=
  ⟨rows.getD r.val 0 % 64, Nat.mod_lt _ (by decide)⟩

def equalRootOK (rows R' : List Nat) (i code : Nat) : Bool :=
  if code < 2 then
    decide (∀ r : a4, c1 (equalRow rows r) (m4 (m9 i)) = decide (code = 1))
  else if code < 8 then
    R'.contains (code - 2) &&
    decide (∀ r : a4, c1 (equalRow rows r) (m4 (m9 i)) = c1 r (m4 (m9 (code - 2))))
  else
    R'.contains (code - 8) &&
    decide (∀ r : a4, c1 (equalRow rows r) (m4 (m9 i)) = !(c1 r (m4 (m9 (code - 8)))))

theorem equalRootOK_sound {rows R' i code} (ok : equalRootOK rows R' i code = true) :
    g2 ((o1 R').map h8) (q3 (equalRow rows) (h8 (m4 (m9 i)))) := by
  unfold equalRootOK at ok
  split at ok
  · exact Or.inr (Or.inl ⟨decide (code = 1), funext (of_decide_eq_true ok)⟩)
  · split at ok
    · simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at ok
      have h : q3 (equalRow rows) (h8 (m4 (m9 i))) = h8 (m4 (m9 (code - 2))) :=
        funext ok.2
      rw [h]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem ok.1))
    · simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at ok
      have h : f6 (q3 (equalRow rows) (h8 (m4 (m9 i)))) = h8 (m4 (m9 (code - 8))) := by
        funext r
        change (!(c1 (equalRow rows r) (m4 (m9 i)))) = c1 r (m4 (m9 (code - 8)))
        rw [ok.2 r, Bool.not_not]
      refine Or.inr (Or.inr ?_)
      rw [h]
      exact List.mem_map_of_mem (List.mem_map_of_mem ok.1)

def equalSliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat)
    (vs rows cols : List Nat) (flip : Bool) : Bool :=
  vs.all (fun v => R.contains v) &&
  R.all (fun i => equalRootOK rows R' i (cols.getD i 0)) &&
  decide (∀ r : a4, c1 (equalRow rows r) (m4 d) = true ∧
    (c1 (equalRow rows r) (m4 T) ^^ flip) = c1 r (m4 G))

theorem mkEqualSlice {R T E R' E' G d L vs rows cols flip}
    (_ : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN true R' G L) (ok : equalSliceChk R T R' G d vs rows cols flip = true) :
    SliceProp true R T (d, L, vs, flip) := fun hu => by
  simp only [equalSliceChk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at ok
  obtain ⟨⟨hvs, hw⟩, hr⟩ := ok
  let f := equalRow rows
  have hav : ∀ a ∈ o1 R, g2 ((o1 R').map h8) (q3 f (h8 a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact equalRootOK_sound (hw i hi)
  have obs : q3 f (h8 (m4 T)) = if flip then f6 (h8 (m4 G)) else h8 (m4 G) := by
    funext r
    have hh := (hr r).2
    change c1 (f r) (m4 T) = _
    cases flip
    · exact (Bool.xor_false _).symm.trans hh
    · change _ = !(c1 r (m4 G))
      simp only [Bool.xor_true] at hh
      rw [← hh, Bool.not_not]
  refine ⟨⟨f, o1 R', fun r => (hr r).1, hav, ?_, ?_⟩, hvs⟩
  · rw [obs]
    cases flip
    · exact m3 (o3 hB').2.2.2.2.2
    · exact fun ⟨v,hv⟩ => m3 (o3 hB').2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
  · rw [obs]
    cases flip
    · exact hL hu
    · exact fun p bk hrp ha => hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)

theorem sliceEnd {u R T} : ∀ a ∈ ([] : List SliceD), SliceProp u R T a := fun _ h => by cases h
theorem sliceCons {u R T a as} (ha : SliceProp u R T a) (hs : ∀ z ∈ as, SliceProp u R T z) : ∀ z ∈ a :: as, SliceProp u R T z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | h
  · exact ha
  · exact hs z h

def deltaRead (hi prev : Nat) : List Nat → List Nat
  | [] => []
  | z :: zs => if z = 0 then hi :: deltaRead (hi+1) hi zs else if z = 1 then prev :: deltaRead hi prev zs else let n := z-2; n :: deltaRead hi n zs

inductive SpExpr (α : Type) where
  | var (i : α)
  | gate (d : Nat) (a b : SpExpr α)

namespace SpExpr

def value (e : SpExpr α) (env : α → a3) : a3 :=
  match e with
  | .var x => env x
  | .gate d a b => a8 d (a.value env) (b.value env)

def vars : SpExpr α → List α
  | .var x => [x]
  | .gate _ a b => a.vars ++ b.vars

def subst (e : SpExpr α) (f : α → SpExpr β) : SpExpr β :=
  match e with
  | .var x => f x
  | .gate d a b => .gate d (a.subst f) (b.subst f)

theorem vars_subst (e : SpExpr α) (f : α → SpExpr β) :
    (e.subst f).vars = e.vars.flatMap (fun x => (f x).vars) := by
  induction e with
  | var => simp [subst, vars]
  | gate d a b ih jh => simp [subst, vars, ih, jh]

theorem value_subst (e : SpExpr α) (f : α → SpExpr β) (env : β → a3) :
    (e.subst f).value env = e.value (fun x => (f x).value env) := by
  induction e with
  | var => rfl
  | gate d a b ih jh => simp [subst, value, ih, jh]

end SpExpr

def SpRep (T : a3) (S : List a3) : Prop :=
  (∃ e : SpExpr a3, e.value id = T ∧ e.vars.Perm S) ∨
  (∃ g : SpExpr a3, ∃ e : SpExpr (Option a3),
    e.value (fun o => o.getD (g.value id)) = T ∧ (g.vars ++ e.vars.filterMap id).Perm S)

namespace SpExpr

def liftOpt (f : α → SpExpr β) : Option α → SpExpr (Option β)
  | none => .var none
  | some x => (f x).subst (fun b => .var (some b))

theorem optVars (f : α → SpExpr β) (l : List (Option α)) :
    (l.flatMap (fun o => (liftOpt f o).vars)).filterMap id =
    (l.filterMap id).flatMap (fun x => (f x).vars) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | none => simpa [List.flatMap_cons, liftOpt, vars] using ih
    | some x =>
      rw [List.flatMap_cons, List.filterMap_append, ih]
      simp [liftOpt, vars_subst, vars, List.filterMap_flatMap]

theorem optValue (f : α → SpExpr β) (env : β → a3) (z : a3) (o : Option α) :
    (liftOpt f o).value (fun v => (v.map env).getD z) = (o.map (fun a => (f a).value env)).getD z := by
  cases o <;> simp [liftOpt, value, value_subst]

end SpExpr

theorem spRepSubst {T S} (rep : SpRep T S) (f : a3 → SpExpr a3)
    (ev : ∀ a, (f a).value id = a) : SpRep T (S.flatMap (fun a => (f a).vars)) := by
  rcases rep with ⟨e, he, hl⟩ | ⟨g, e, he, hl⟩
  · left
    refine ⟨e.subst f, ?_, ?_⟩
    · rw [SpExpr.value_subst, show (fun x => (f x).value id) = id from funext ev]; exact he
    · rw [SpExpr.vars_subst]; exact hl.flatMap_right _
  · right
    let g' := g.subst f
    have hval : g'.value id = g.value id := by
      rw [show g' = g.subst f from rfl, SpExpr.value_subst, show (fun x => (f x).value id) = id from funext ev]
    refine ⟨g', e.subst (SpExpr.liftOpt f), ?_, ?_⟩
    · rw [SpExpr.value_subst, hval]
      refine Eq.trans (congrArg (fun h => e.value h) (funext fun o => ?_)) he
      cases o with
      | none => rfl
      | some a =>
        change ((f a).subst (fun v => SpExpr.var (some v))).value _ = a
        rw [SpExpr.value_subst]
        exact ev a
    · change ((g.subst f).vars ++ (e.subst (SpExpr.liftOpt f)).vars.filterMap id).Perm _
      rw [SpExpr.vars_subst, SpExpr.vars_subst, SpExpr.optVars, ← List.flatMap_append]
      exact hl.flatMap_right _

theorem spPerm {T S U} (rp : SpRep T S) (pm : S.Perm U) : SpRep T U := by
  rcases rp with ⟨e,he,hp⟩ | ⟨g,e,he,hp⟩
  · exact .inl ⟨e,he,hp.trans pm⟩
  · exact .inr ⟨g,e,he,hp.trans pm⟩

def spReplace (d : Nat) (a b v : a3) : SpExpr a3 :=
  if v = a8 d a b then .gate d (.var a) (.var b) else .var v

theorem spReplaceValue (d : Nat) (a b v : a3) : (spReplace d a b v).value id = v := by
  by_cases h : v = a8 d a b <;> simp [spReplace, h, SpExpr.value]

theorem spReplaceVars (d : Nat) (a b : a3) (r : List a3) (hz : a8 d a b ∉ r) :
    (a8 d a b :: r).flatMap (fun v => (spReplace d a b v).vars) = a :: b :: r := by
  have rest : r.flatMap (fun v => (spReplace d a b v).vars) = r := by
    induction r with
    | nil => rfl
    | cons h t ih =>
      simp only [List.mem_cons, not_or] at hz
      rw [List.flatMap_cons, ih hz.2]
      simp [spReplace, Ne.symm hz.1, SpExpr.vars]
  rw [List.flatMap_cons, rest]
  simp [spReplace, SpExpr.vars]

theorem spTree {T k S} (run : b3 T k S) (tight : S.length = k+1) :
    ∃ e : SpExpr a3, e.value id = T ∧ e.vars.Perm S := by
  induction k generalizing S with
  | zero => exact ⟨.var T, rfl, run.1.symm⟩
  | succ k ih =>
    obtain ⟨a,b,r,d,ka,kb,_,pm,_,_,_,fresh,_,_,_,tail⟩ := run
    have sz := pm.length_eq
    have bound := c0 tail
    have keep : ka = false ∧ kb = false := by
      cases ka <;> cases kb <;>
        simp only [b2,Bool.false_eq_true,ite_false,ite_true,List.length_cons] at bound sz <;>
        first | exact ⟨rfl,rfl⟩ | exfalso; omega
    obtain ⟨rfl,rfl⟩ := keep
    change b3 T k (a8 d a b :: r) at tail
    have child : (a8 d a b :: r).length = k+1 := by simp only [List.length_cons] at sz ⊢; omega
    obtain ⟨e,he,hv⟩ := ih tail child
    refine ⟨e.subst (spReplace d a b), ?_, ?_⟩
    · rw [SpExpr.value_subst, show (fun v => (spReplace d a b v).value id) = id from funext (spReplaceValue d a b)]
      exact he
    · rw [SpExpr.vars_subst]
      have rh := hv.flatMap_right (fun v => (spReplace d a b v).vars)
      have hz : a8 d a b ∉ r := fun h => fresh (pm.mem_iff.mp (.tail _ (.tail _ h)))
      rw [spReplaceVars d a b r hz] at rh
      exact rh.trans pm

def spParent (_holder other : a3) (reverse : Bool) (d : Nat) : SpExpr (Option a3) :=
  if reverse then .gate d (.var (some other)) (.var none)
  else .gate d (.var none) (.var (some other))

theorem spShared {T z holder other : a3} {r : List a3} {d : Nat} {rev : Bool}
    (ev : (spParent holder other rev d).value (fun o => o.getD holder) = z)
    (hz : z ≠ holder) (zr : z ∉ r) (hr : holder ∉ r)
    (tree : ∃ e : SpExpr a3, e.value id = T ∧ e.vars.Perm (z :: holder :: r)) :
    SpRep T (holder :: other :: r) := by
  obtain ⟨e,he,hp⟩ := tree
  let f := fun v => if v = z then spParent holder other rev d else
                      if v = holder then SpExpr.var none else SpExpr.var (some v)
  have fev (v : a3) : (f v).value (fun o => o.getD holder) = v := by
    by_cases h : v = z
    · simpa [f,h] using ev
    · by_cases h' : v = holder <;> simp [f,h,h',Ne.symm hz,SpExpr.value]
  have plain : (r.flatMap (fun x => (f x).vars)).filterMap id = r := by
    clear hp
    induction r with
    | nil => rfl
    | cons x t ih =>
      have zr' : z ∉ t := fun h => zr (.tail _ h)
      have hr' : holder ∉ t := fun h => hr (.tail _ h)
      have xz : x ≠ z := fun eq => zr (eq ▸ List.Mem.head _)
      have xh : x ≠ holder := fun eq => hr (eq ▸ List.Mem.head _)
      rw [List.flatMap_cons, List.filterMap_append]
      simp only [f,xz,xh,ite_false,SpExpr.vars,List.filterMap_cons,id, List.filterMap_nil,
        List.singleton_append]
      exact congrArg (List.cons x) (ih zr' hr')
  right
  refine ⟨.var holder, e.subst f, ?_, ?_⟩
  · rw [SpExpr.value_subst, show (fun v => (f v).value (fun o => o.getD ((SpExpr.var holder).value id))) = id from funext fev]
    exact he
  · rw [SpExpr.vars_subst]
    have h := (hp.flatMap_right (fun x => (f x).vars)).filterMap id
    rw [List.flatMap_cons,List.flatMap_cons,List.filterMap_append,List.filterMap_append,plain] at h
    have hz' : holder ≠ z := Ne.symm hz
    cases rev <;> simp [spParent,f,hz',SpExpr.vars] at h <;> exact h.cons holder

theorem spareStructure {T k S} (run : b3 T k S) (lim : k ≤ S.length) : SpRep T S := by
  induction k generalizing S with
  | zero => exact .inl ⟨.var T,rfl,run.1.symm⟩
  | succ k ih =>
    obtain ⟨a,b,r,d,ka,kb,_,pm,_,_,_,fresh,ar,br,_,tail⟩ := run
    have sz := pm.length_eq
    have bound := c0 tail
    have az : a8 d a b ≠ a := fun e => fresh (pm.mem_iff.mp (List.mem_cons.mpr (.inl e)))
    have bz : a8 d a b ≠ b := fun e => fresh (pm.mem_iff.mp (.tail _ (List.mem_cons.mpr (.inl e))))
    have zr : a8 d a b ∉ r := fun h => fresh (pm.mem_iff.mp (.tail _ (.tail _ h)))
    cases ka <;> cases kb <;>
      simp only [b2,Bool.false_eq_true,ite_false,ite_true,List.length_cons] at sz bound tail
    · have child := ih tail (by simp only [List.length_cons]; omega)
      have mapped := spRepSubst child (spReplace d a b) (spReplaceValue d a b)
      rw [spReplaceVars d a b r zr] at mapped
      exact spPerm mapped pm
    · have tree := spTree tail (by simp only [List.length_cons]; omega)
      have h := spShared (holder := b) (other := a) (rev := true) (d := d) rfl bz zr br tree
      exact spPerm h ((List.Perm.swap _ _ _).trans pm)
    · have tree := spTree tail (by simp only [List.length_cons]; omega)
      exact spPerm (spShared (holder := a) (other := b) (rev := false) (d := d) rfl az zr ar tree) pm
    · omega

def spOp (d : Nat) (a b : Bool) : Bool :=
  if d = 0 then a && b else if d = 1 then a || b else if d = 2 then a && !b else !a && b

def spSign (neg x : Bool) : Bool := if neg then !x else x

def spLeft (d : Nat) : Bool := decide (2 < d)
def spRight (d : Nat) : Bool := decide (d = 2)

theorem spLeftDir (d : Nat) {u v z : Bool} (h : spOp d u z ≠ spOp d v z) :
    u ≠ v ∧ spOp d u z = spSign (spLeft d) u := by
  by_cases h0 : d = 0 <;> by_cases h1 : d = 1 <;> by_cases h2 : d = 2 <;>
    cases u <;> cases v <;> cases z <;> simp_all [spOp, spSign, spLeft] <;> omega

theorem spRightDir (d : Nat) {u v z : Bool} (h : spOp d z u ≠ spOp d z v) :
    u ≠ v ∧ spOp d z u = spSign (spRight d) u := by
  by_cases h0 : d = 0 <;> by_cases h1 : d = 1 <;> by_cases h2 : d = 2 <;>
    cases u <;> cases v <;> cases z <;> simp_all [spOp, spSign, spRight]

theorem spSignComp (d e v : Bool) : spSign d (spSign e v) = spSign (xor d e) v := by
  cases d <;> cases e <;> cases v <;> rfl

namespace SpExpr

def bit : SpExpr α → (α → Bool) → Bool
  | .var i, x => x i
  | .gate d a b, x => spOp d (a.bit x) (b.bit x)

theorem bit_value (e : SpExpr α) (p : a4) (env : α → a3) :
    c1 p (e.value env) = e.bit (fun i => c1 p (env i)) := by
  induction e with
  | var i => rfl
  | gate d a b ha hb => rw [value,c5,ha,hb]; rfl

theorem bit_congr (e : SpExpr α) {x y : α → Bool}
    (h : ∀ j ∈ e.vars, x j = y j) : e.bit x = e.bit y := by
  induction e with
  | var i => exact h i (by simp [vars])
  | gate d a b ha hb =>
    change spOp d (a.bit x) (b.bit x) = spOp d (a.bit y) (b.bit y)
    rw [ha (fun j hj => h j (List.mem_append_left _ hj)),
      hb (fun j hj => h j (List.mem_append_right _ hj))]

theorem uniqueSign [BEq α] [LawfulBEq α] (e : SpExpr α) (i : α) (hcnt : e.vars.count i ≤ 1) :
    ∃ neg : Bool, ∀ x y : α → Bool, (∀ j ∈ e.vars, j ≠ i → x j = y j) →
      e.bit x ≠ e.bit y → e.bit x = spSign neg (x i) := by
  induction e with
  | var j =>
    refine ⟨false, fun x y eq diff => ?_⟩
    by_cases same : j = i
    · subst i; rfl
    · exact (diff (eq j (by simp [vars]) same)).elim
  | gate d a b ha hb =>
    change (a.vars ++ b.vars).count i ≤ 1 at hcnt
    rw [List.count_append] at hcnt
    by_cases left : i ∈ a.vars
    · have pos : 0 < a.vars.count i := List.count_pos_iff.mpr left
      have no : i ∉ b.vars := fun h => by have := List.count_pos_iff.mpr h; omega
      obtain ⟨s, hs⟩ := ha (by omega)
      refine ⟨xor (spLeft d) s, fun x y eq ne => ?_⟩
      have re : b.bit x = b.bit y := b.bit_congr fun j hj =>
        eq j (List.mem_append_right _ hj) (fun e => no (e ▸ hj))
      change spOp d (a.bit x) (b.bit x) ≠ spOp d (a.bit y) (b.bit y) at ne
      rw [←re] at ne
      obtain ⟨changeA,sl⟩ := spLeftDir d ne
      change spOp d (a.bit x) (b.bit x) = _
      rw [sl, hs x y (fun j hj => eq j (List.mem_append_left _ hj)) changeA, spSignComp]
    · obtain ⟨s, hs⟩ := hb (by omega)
      refine ⟨xor (spRight d) s, fun x y eq ne => ?_⟩
      have le : a.bit x = a.bit y := a.bit_congr fun j hj =>
        eq j (List.mem_append_left _ hj) (fun e => left (e ▸ hj))
      change spOp d (a.bit x) (b.bit x) ≠ spOp d (a.bit y) (b.bit y) at ne
      rw [←le] at ne
      obtain ⟨changeB,sr⟩ := spRightDir d ne
      change spOp d (a.bit x) (b.bit x) = _
      rw [sr, hs x y (fun j hj => eq j (List.mem_append_right _ hj)) changeB, spSignComp]

theorem uniqueDirection [BEq α] [LawfulBEq α] (e : SpExpr α) (i : α) (hcnt : e.vars.count i ≤ 1) :
    ∃ dir : Bool, ∀ x y : α → Bool, (∀ j ∈ e.vars, j ≠ i → x j = y j) →
      e.bit x = true → e.bit y = false → x i = dir := by
  obtain ⟨neg, h⟩ := e.uniqueSign i hcnt
  refine ⟨!neg, fun x y eq hx hy => ?_⟩
  have a := h x y eq (by simp [hx,hy])
  rw [hx] at a
  cases neg <;> cases hh : x i <;> simp [spSign,hh] at a ⊢

end SpExpr

def SpUnateAt (S : List a3) (F : a4 → Bool) (i : a3) : Prop :=
  ∃ dir : Bool, ∀ p q : a4, (∀ j ∈ S, j ≠ i → c1 p j = c1 q j) →
    F p = true → F q = false → c1 p i = dir

def SpFiberFacts (T : a3) (S xs : List a3) (G : a4 → Bool) : Prop :=
  (∀ i ∈ xs, i ∈ S) ∧
  (∀ p q, (∀ j ∈ xs, c1 p j = c1 q j) → G p = G q) ∧
  (∀ p q, (∀ j ∈ S, j ∉ xs → c1 p j = c1 q j) → c1 p T ≠ c1 q T → G p ≠ G q) ∧
  (∀ i ∈ xs, SpUnateAt S G i) ∧
  (∀ i ∈ S, i ∉ xs → SpUnateAt S (fun p => c1 p T) i)

theorem spBitsCongr (g : SpExpr a3) {p q : a4} (h : ∀ j ∈ g.vars, c1 p j = c1 q j) :
    c1 p (g.value id) = c1 q (g.value id) := by
  rw [SpExpr.bit_value,SpExpr.bit_value]
  exact g.bit_congr h

theorem spBitsDir {S : List a3} (g : SpExpr a3) {i : a3}
    (sg : ∀ j ∈ g.vars, j ∈ S) (cnt : g.vars.count i ≤ 1) :
    SpUnateAt S (fun p => c1 p (g.value id)) i := by
  obtain ⟨dir,hd⟩ := g.uniqueDirection i cnt
  refine ⟨dir, fun p q eq hp hq => ?_⟩
  change c1 p (g.value id) = true at hp
  change c1 q (g.value id) = false at hq
  rw [SpExpr.bit_value] at hp hq
  exact hd (c1 p) (c1 q) (fun j hj => eq j (sg j hj)) hp hq

theorem spCountSome [BEq α] [LawfulBEq α] (l : List (Option α)) (i : α) :
    l.count (some i) = (l.filterMap id).count i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => simpa [List.count_cons] using ih
    | some j => by_cases h : j = i <;> simp [List.count_cons, h, ih]

theorem spFiltered {l : List (Option α)} {i : α} (h : some i ∈ l) :
    i ∈ l.filterMap id := List.mem_filterMap.mpr ⟨some i,h,rfl⟩

def spOuterEnv (G : a4 → Bool) (p : a4) : Option a3 → Bool
  | none => G p
  | some w => c1 p w

theorem spOuterBits {g : SpExpr a3} {e : SpExpr (Option a3)} {T : a3}
    (val : e.value (fun o => o.getD (g.value id)) = T) (p : a4) :
    e.bit (spOuterEnv (fun r => c1 r (g.value id)) p) = c1 p T := by
  rw [←val, SpExpr.bit_value]
  apply e.bit_congr
  intro j _
  cases j <;> rfl

theorem spRepFactors {T : a3} {S : List a3} (nd : S.Nodup) (rep : SpRep T S) :
    ∃ xs : List a3, ∃ G : a4 → Bool, SpFiberFacts T S xs G := by
  rcases rep with ⟨e,val,pr⟩ | ⟨g,e,val,pr⟩
  · subst T
    refine ⟨S, (fun r => c1 r (e.value id)), (fun _ h => h), ?_, ?_, ?_, ?_⟩
    · intro p q eq
      exact spBitsCongr e (fun j hj => eq j (pr.mem_iff.mp hj))
    · intro p q _ h; exact h
    · intro i hi
      apply spBitsDir e (fun j hj => pr.mem_iff.mp hj)
      rw [pr.count_eq, nd.count_of_mem hi] <;> exact Nat.le_refl _
    · intro i hi no; exact (no hi).elim
  · let G : a4 → Bool := fun r => c1 r (g.value id)
    have pieces := List.nodup_append.mp (pr.nodup_iff.mpr nd)
    have inner : ∀ i ∈ g.vars, i ∈ S := fun i hi => pr.mem_iff.mp (List.mem_append_left _ hi)
    have exterior {i : a3} (hi : some i ∈ e.vars) : i ∈ S ∧ i ∉ g.vars := by
      have hi' := spFiltered hi
      exact ⟨pr.mem_iff.mp (List.mem_append_right _ hi'), fun hin => pieces.2.2 i hin i hi' rfl⟩
    have insideEq : ∀ p q, (∀ j ∈ g.vars, c1 p j = c1 q j) → G p = G q :=
      fun _ _ h => spBitsCongr g h
    have unfoldT (p : a4) : e.bit (spOuterEnv G p) = c1 p T := spOuterBits val p
    refine ⟨g.vars,G,inner,insideEq,?_,?_,?_⟩
    · intro p q eq diff same
      apply diff
      rw [←unfoldT p, ←unfoldT q]
      apply e.bit_congr
      intro j hj
      cases j with
      | none => exact same
      | some w => exact eq w (exterior hj).1 (exterior hj).2
    · intro i hi
      exact spBitsDir g inner (by rw [pieces.1.count_of_mem hi] <;> exact Nat.le_refl _)
    · intro i _ no
      have cnt : e.vars.count (some i) ≤ 1 := by
        rw [spCountSome, pieces.2.1.count]
        split <;> decide
      obtain ⟨dir,hd⟩ := e.uniqueDirection (some i) cnt
      refine ⟨dir, fun p q eq hp hq => ?_⟩
      apply hd (spOuterEnv G p) (spOuterEnv G q) _ ((unfoldT p).trans hp) ((unfoldT q).trans hq)
      intro j hj ne
      cases j with
      | none => exact insideEq p q (fun w hw => eq w (inner w hw) (fun h => no (h ▸ hw)))
      | some w => exact eq w (exterior hj).1 (fun h => ne (congrArg some h))

namespace SpareParity

def SameOther {R I : Type} (w : R → I → Bool) (i : I) (p q : R) : Prop :=
  ∀ j, j ≠ i → w p j = w q j

def Direction {R I : Type} (w : R → I → Bool) (G : R → Bool) (i : I) : Prop :=
  ∃ d : Bool, ∀ p q, SameOther w i p q → G p = true → G q = false → w p i = d

structure PartialFactor {R I : Type} (w : R → I → Bool) (F : R → Bool) (X : I → Prop) where
  inner : R → Bool
  inner_equal : ∀ p q, (∀ i, X i → w p i = w q i) → inner p = inner q
  exterior_separates : ∀ p q, (∀ i, ¬X i → w p i = w q i) → F p ≠ F q → inner p ≠ inner q
  inner_unate : ∀ i, X i → Direction w inner i
  outer_unate : ∀ i, ¬X i → Direction w F i

def factorOfComposition {R I : Type} {w : R → I → Bool} {F : R → Bool} {X : I → Prop}
    (G : R → Bool) (H : R → Bool → Bool) (h : ∀ p, F p = H p (G p))
    (gi : ∀ p q, (∀ i, X i → w p i = w q i) → G p = G q)
    (ho : ∀ p q, (∀ i, ¬X i → w p i = w q i) → ∀ b, H p b = H q b)
    (i : ∀ j, X j → Direction w G j) (o : ∀ j, ¬X j → Direction w F j) : PartialFactor w F X :=
  ⟨G,gi,fun p q e ne he => ne ((h p).trans ((ho p q e _).trans (he ▸ (h q).symm))),i,o⟩

abbrev Row := Fin 64
def row (x : Nat) : Row := ⟨x%64,Nat.mod_lt _ (by decide)⟩
def wire {n : Nat} (v : Row → Nat) (p : Row) (i : Fin n) : Bool := (v p).testBit i.val
def chosen {n : Nat} (m : Nat) (i : Fin n) : Prop := m.testBit i.val = true
abbrev Model (n : Nat) (v : Row → Nat) (F : Row → Bool) (m : Nat) := PartialFactor (wire (n:=n) v) F (chosen m)
def within (a b : Nat) : Bool := (a &&& b) == a
def separate (a b : Nat) : Bool := (a &&& b) == 0

theorem within_bit {a b i} (h : within a b = true) (hi : a.testBit i = true) : b.testBit i = true := by
  have e : a &&& b = a := beq_iff_eq.mp h
  have v := congrArg (fun z : Nat => z.testBit i) e
  simpa [Nat.testBit_and, hi] using v

theorem separate_bit {a b i} (h : separate a b = true) (hi : a.testBit i = true) : b.testBit i = false := by
  have e : a &&& b = 0 := beq_iff_eq.mp h
  have v := congrArg (fun z : Nat => z.testBit i) e
  simpa [Nat.testBit_and, hi] using v

theorem bits_equal {a b i : Nat} (h : (a ^^^ b).testBit i ≠ true) : a.testBit i = b.testBit i := by
  rw [Nat.testBit_xor] at h
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem xordiff {a b : Bool} (h : a ≠ b) : (a ^^ b) = true := by
  cases a <;> cases b <;> simp_all

theorem coordinateOnly {n : Nat} {v : Row → Nat} {p q : Row} {j : Fin n}
    (h : v p ^^^ v q = 2^j.val) : SameOther (wire v) j p q := by
  intro i hi
  apply bits_equal
  rw [h,Nat.testBit_two_pow_of_ne (by intro e; exact hi (Fin.ext e.symm))]
  decide

theorem coordinateChanges {n : Nat} {v : Row → Nat} {p q : Row} {j : Fin n}
    (h : v p ^^^ v q = 2^j.val) : wire v p j ≠ wire v q j := by
  have v' := congrArg (fun a : Nat => a.testBit j.val) h
  simp only [Nat.testBit_xor,Nat.testBit_two_pow_self] at v'
  intro e; change (v p).testBit j.val = (v q).testBit j.val at e
  rw [e,Bool.xor_self] at v'; contradiction

noncomputable def sigma {n v F m} (p : Model n v F m) (i : Fin n) : Bool := by
  classical
  exact if h : chosen m i then !Classical.choose (p.inner_unate i h) else false

theorem edgeDirection {n v F m} (p : Model n v F m) {i : Fin n} (hi : chosen m i) {a b : Row}
    (h : v a ^^^ v b = 2^i.val) (ht : F a ≠ F b) : (p.inner a ^^ sigma p i) = wire v a i := by
  have other := coordinateOnly h
  have changed := coordinateChanges h
  have ext : ∀ j, ¬chosen m j → wire v a j = wire v b j := fun j hj => other j (fun e => hj (e ▸ hi))
  have diff := p.exterior_separates a b ext ht
  have hdir := Classical.choose_spec (p.inner_unate i hi)
  unfold sigma; rw [dite_eq_left hi]
  cases ha : p.inner a <;> cases hb : p.inner b
  · exact False.elim (diff (ha.trans hb.symm))
  · have e := hdir b a (fun j hj => (other j hj).symm) hb ha
    rw [← e]
    cases ea : wire v a i <;> cases eb : wire v b i <;> simp_all
  · have e := hdir a b other ha hb
    rw [← e]; cases ea : wire v a i <;> rfl
  · exact False.elim (diff (ha.trans hb.symm))

noncomputable def color {n v F m} (p : Model n v F m) (node : Nat) : Bool := by
  classical
  exact if node < 64 then p.inner (row node) else if h : node-64 < n then sigma p ⟨node-64,h⟩ else false

theorem row_color {n v F m} (p : Model n v F m) (r : Row) : color p r.val = p.inner r := by
  simp [color,r.isLt,row,Nat.mod_eq_of_lt r.isLt]

theorem dir_color {n v F m} (p : Model n v F m) (i : Fin n) : color p (64+i.val) = sigma p i := by
  simp [color, i.isLt, show ¬64+i.val < 64 by omega]

structure Interval where
  required : Nat
  forbidden : Nat
  links : List Nat
  deriving Inhabited

def covers (c : Interval) (m : Nat) : Bool := within c.required m && separate c.forbidden m

structure Link where
  left : Nat
  right : Nat
  parity : Bool
  deriving Inhabited

def decode (n : Nat) (v : Row → Nat) (F : Row → Bool) (c : Interval) (word : Nat) : Option Link :=
  let r := row word
  let s := row (word/64)
  let tag := word/4096
  let diff := v r ^^^ v s
  if tag = 0 then
    if within diff c.forbidden then some ⟨r.val,s.val,false⟩ else none
  else if tag = 1 then
    if (F r != F s) && within diff c.required then some ⟨r.val,s.val,true⟩ else none
  else
    let i := (tag-2)/2
    if i<n ∧ (F r != F s) = true ∧ diff = 2^i ∧ c.required.testBit i = true then
      let b := (v r).testBit i
      if (tag-2)%2 = 0 then some ⟨r.val,64+i,b⟩ else some ⟨64+i,r.val,b⟩
    else none

theorem decode_sound {n v F m} (p : Model n v F m) (c : Interval) (hc : covers c m = true)
    (word : Nat) (e : Link) (he : decode n v F c word = some e) :
    (color p e.left ^^ color p e.right) = e.parity := by
  obtain ⟨req,ban⟩ := Bool.and_eq_true_iff.mp hc
  let r := row word
  let s := row (word/64)
  let tag := word/4096
  change (if tag=0 then _ else if tag=1 then _ else _) = some e at he
  split at he
  · split at he <;> try simp only [Option.some.injEq] at he
    · subst e; rw [row_color,row_color]
      have eq := p.inner_equal r s (by
        intro i sel
        apply bits_equal
        intro ht
        have b := separate_bit ban (within_bit (by assumption) ht)
        exact Bool.noConfusion (sel.symm.trans b))
      rw [eq, Bool.xor_self]
    · contradiction
  · split at he
    · split at he <;> try simp only [Option.some.injEq] at he
      · subst e; rw [row_color,row_color]
        rename_i h
        obtain ⟨ft,allowed⟩ := Bool.and_eq_true_iff.mp h
        apply xordiff
        apply p.exterior_separates r s
        · intro i outside
          apply bits_equal
          intro ht; exact outside (within_bit req (within_bit allowed ht))
        · exact bne_iff_ne.mp ft
      · contradiction
    · dsimp only at he
      split at he
      · rename_i h
        obtain ⟨il,ht,diff,required⟩ := h
        let i : Fin n := ⟨(tag-2)/2,il⟩
        have d := edgeDirection p (i:=i) (within_bit req required) diff (bne_iff_ne.mp ht)
        split at he <;> simp only [Option.some.injEq] at he <;> subst e
        · change (color p r.val ^^ color p (64+i.val)) = _
          rw [row_color,dir_color]; exact d
        · change (color p (64+i.val) ^^ color p r.val) = _
          rw [row_color,dir_color,Bool.xor_comm]; exact d
      · contradiction

def walk (n : Nat) (v : Row → Nat) (F : Row → Bool) (c : Interval) (first : Nat) :
    Nat → Bool → List Nat → Bool
  | last, sign, [] => (last == first) && sign
  | last, sign, word :: tail =>
    match decode n v F c word with
    | none => false
    | some edge => (last == edge.left) && walk n v F c first edge.right (sign ^^ edge.parity) tail

def cycleOK (n : Nat) (v : Row → Nat) (F : Row → Bool) (c : Interval) : Bool :=
  match c.links with
  | [] => false
  | word :: tail =>
    match decode n v F c word with
    | none => false
    | some edge => walk n v F c edge.left edge.right edge.parity tail

theorem walk_sound {n v F m} (p : Model n v F m) (c : Interval) (hc : covers c m = true)
    (first : Nat) (last : Nat) (sign : Bool) (links : List Nat)
    (hs : (color p first ^^ color p last) = sign) : walk n v F c first last sign links = false := by
  induction links generalizing last sign with
  | nil =>
    simp only [walk]
    by_cases h : last=first
    · subst last; simp_all
    · simp [h]
  | cons w tail ih =>
    simp only [walk]
    cases he : decode n v F c w with
    | none => rfl
    | some e =>
      by_cases eq : last=e.left
      · subst last
        have ed := decode_sound p c hc w e he
        have rel : (color p first ^^ color p e.right) = (sign ^^ e.parity) := by
          rw [← hs, ← ed]
          cases color p first <;> cases color p e.left <;> cases color p e.right <;> rfl
        simp [ih _ _ rel]
      · simp [eq]

theorem cycle_sound {n v F m} (p : Model n v F m) (c : Interval) (hc : covers c m=true) :
    cycleOK n v F c = false := by
  unfold cycleOK
  cases h : c.links with
  | nil => rfl
  | cons w tail =>
    dsimp only
    cases he : decode n v F c w with
    | none => rfl
    | some e => exact walk_sound p c hc _ _ _ tail (decode_sound p c hc w e he)

def binateOK (n : Nat) (v : Row → Nat) (F : Row → Bool) (word : Nat) : Bool :=
  let r := row word
  let s := row (word/64)
  let t := row (word/4096)
  let u := row (word/262144)
  let j := word/16777216
  decide (j<n ∧ F r=true ∧ F s=false ∧ F t=true ∧ F u=false ∧
    v r ^^^ v s = 2^j ∧ v t ^^^ v u = 2^j ∧ (v r).testBit j ≠ (v t).testBit j)

theorem binate_sound {n v F m} (p : Model n v F m) {w : Nat} (h : binateOK n v F w = true) :
    m.testBit (w/16777216) = true := by
  obtain ⟨ilt,pr,ns,pt,nu,dr,dt,rnt⟩ := of_decide_eq_true h
  let i : Fin n := ⟨w/16777216,ilt⟩
  change chosen m i
  by_cases hc : chosen m i
  · exact hc
  obtain ⟨d,hd⟩ := p.outer_unate i hc
  exact False.elim (rnt ((hd _ _ (coordinateOnly dr) pr ns).trans (hd _ _ (coordinateOnly dt) pt nu).symm))

def requiredBits : List Nat → Nat
  | [] => 0
  | w::ws => 2^(w/16777216) ||| requiredBits ws

theorem requiredBits_mem {i : Nat} (l : List Nat) (h : (requiredBits l).testBit i = true) :
    ∃ w ∈ l, w/16777216=i := by
  induction l with
  | nil => simp [requiredBits] at h
  | cons a tail ih =>
    simp only [requiredBits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨a,.head _,h⟩
    · obtain ⟨w,hw,e⟩ := ih h; exact ⟨w,.tail _ hw,e⟩

theorem within_of_bits {a b : Nat} (h : ∀ i, a.testBit i = true → b.testBit i = true) : within a b = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases ha : a.testBit i <;> simp [ha,h]

def reject (n : Nat) (v : Row → Nat) (F : Row → Bool) (mandatory : List Nat) (cs : List Interval) : Bool :=
  mandatory.all (binateOK n v F) && cs.all (cycleOK n v F) &&
    (List.range (2^n)).all (fun m => !within (requiredBits mandatory) m || cs.any (fun c => covers c m))

theorem reject_sound {n v F mandatory cs m} (hr : reject n v F mandatory cs = true)
    (hm : m < 2^n) (p : Model n v F m) : False := by
  obtain ⟨⟨b,cyc⟩,cov⟩ := Bool.and_eq_true_iff.mp hr |>.imp_left Bool.and_eq_true_iff.mp
  have req : within (requiredBits mandatory) m = true := by
    apply within_of_bits
    intro j hj
    obtain ⟨w,hw,rfl⟩ := requiredBits_mem mandatory hj
    exact binate_sound p (List.all_eq_true.mp b _ hw)
  have hc := List.all_eq_true.mp cov _ (List.mem_range.mpr hm)
  simp only [req,Bool.not_true,Bool.false_or,List.any_eq_true] at hc
  obtain ⟨c,member,covered⟩ := hc
  have impossible := cycle_sound p c covered
  have ok := List.all_eq_true.mp cyc _ member
  rw [ok] at impossible
  contradiction

end SpareParity

def spPackWith (f : α → Bool) : List α → Nat
  | [] => 0
  | x :: l => 2 ^ 1 * spPackWith f l + (f x).toNat

theorem spPackLt (f : α → Bool) (l : List α) : spPackWith f l < 2 ^ l.length := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons x t ih =>
    simp only [spPackWith, List.length_cons, Nat.pow_succ]
    cases h : f x <;> simp [h] <;> omega

theorem spPackBit (f : α → Bool) (l : List α) (i : Fin l.length) :
    (spPackWith f l).testBit i.val = f l[i] := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x t ih =>
    obtain ⟨i,hi⟩ := i
    have ht : (f x).toNat < 2 ^ 1 := by cases f x <;> decide
    cases i with
    | zero =>
      change (spPackWith f (x :: t)).testBit 0 = f x
      rw [spPackWith, Nat.testBit_two_pow_mul_add _ ht, if_pos (by decide : 0 < 1)]
      cases f x <;> decide
    | succ k =>
      rw [spPackWith, Nat.testBit_two_pow_mul_add _ ht]
      simpa using ih ⟨k,Nat.lt_of_succ_lt_succ hi⟩

theorem spModelExists {T : a3} {S xs : List a3} {G : a4 → Bool} (fct : SpFiberFacts T S xs G) :
    ∃ m < 2 ^ S.length, Nonempty (SpareParity.Model S.length
      (fun p => spPackWith (c1 p) S) (fun p => c1 p T) m) := by
  let m := spPackWith (fun v => xs.contains v) S
  have chosen (i : Fin S.length) : SpareParity.chosen m i ↔ S[i] ∈ xs := by
    change (spPackWith _ S).testBit i.val = true ↔ _
    rw [spPackBit, List.contains_iff_mem]
  let arr := fun p => spPackWith (c1 p) S
  have wire (p : a4) (i : Fin S.length) :
      SpareParity.wire arr p i = c1 p S[i] := spPackBit (c1 p) S i
  obtain ⟨incl,eqv,sep,inside,outside⟩ := fct
  have dir {i : Fin S.length} {fn : a4 → Bool} (hu : SpUnateAt S fn S[i]) :
      SpareParity.Direction (SpareParity.wire arr) fn i := by
    obtain ⟨pol,hpol⟩ := hu
    refine ⟨pol, fun p q other hp hq => ?_⟩
    rw [wire]
    apply hpol p q _ hp hq
    intro v hv ne
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    let j' : Fin S.length := ⟨j,hj⟩
    have different : j' ≠ i := fun e => ne (congrArg (fun z : Fin S.length => S[z]) e)
    exact (wire p j').symm.trans ((other j' different).trans (wire q j'))
  refine ⟨m, spPackLt _ S, ⟨G, ?_, ?_, ?_, ?_⟩⟩
  · intro p q h
    apply eqv
    intro v hv
    obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (incl v hv)
    let z : Fin S.length := ⟨j,hj⟩
    have sel : SpareParity.chosen m z := (chosen z).mpr (ej ▸ hv)
    rw [←ej]
    exact (wire p z).symm.trans ((h z sel).trans (wire q z))
  · intro p q h
    apply sep p q
    intro v hv nh
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    let z : Fin S.length := ⟨j,hj⟩
    exact (wire p z).symm.trans ((h z (fun a => nh ((chosen z).mp a))).trans (wire q z))
  · intro i hi
    exact dir (inside _ ((chosen i).mp hi))
  · intro i hi
    exact dir (outside _ (List.getElem_mem _) (fun h => hi ((chosen i).mpr h)))

abbrev SpWitness := List Nat × List SpareParity.Interval

def spareCertOK (T k : Nat) (S : List a3) (w : SpWitness) : Bool :=
  decide (k ≤ S.length) &&
    SpareParity.reject S.length (fun p => spPackWith (c1 p) S) (fun p => c1 p (m4 T)) w.1 w.2

theorem spareCertSound {T k S w} (ok : spareCertOK T k S w = true) : k9 (m4 T) k S := by
  obtain ⟨len,rej⟩ := Bool.and_eq_true_iff.mp ok
  have bound : k ≤ S.length := of_decide_eq_true len
  intro j hj run
  obtain ⟨xs,g,facts⟩ := spRepFactors (b8 run) (spareStructure run (Nat.le_trans hj bound))
  obtain ⟨mask,lt,⟨model⟩⟩ := spModelExists facts
  exact SpareParity.reject_sound rej lt model

def spareStocksOK (T k : Nat) : List (List Nat) → List SpWitness → Bool
  | [], [] => true
  | s::ss, w::ws => spareCertOK T k (s.map m4) w && spareStocksOK T k ss ws
  | _, _ => false

theorem spareStocksLevel {T k rows ws} (ok : spareStocksOK T k rows ws = true) :
    LevelN true T k rows := by
  induction rows generalizing ws with
  | nil => exact LevelN_nil true T k
  | cons s ss ih =>
    cases ws with
    | nil => cases ok
    | cons w ws =>
      obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp ok
      intro hu v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact spareCertSound hs
      · exact ih ht hu v h

theorem spLevelPair {u T k rows} (n : Nat)
    (l : LevelN u T k (rows.take n)) (r : LevelN u T k (rows.drop n)) :
    LevelN u T k rows := by
  intro hu s hs
  rw [←List.take_append_drop n rows, List.mem_append] at hs
  exact hs.elim (l hu s) (r hu s)

theorem spFour {T k : Nat} {rows : List (List Nat)} {ws : List SpWitness} (n : Nat)
    (a : spareStocksOK T k (rows.take n) (ws.take n) = true)
    (b : spareStocksOK T k ((rows.drop n).take n) ((ws.drop n).take n) = true)
    (c : spareStocksOK T k (((rows.drop n).drop n).take n) (((ws.drop n).drop n).take n) = true)
    (d : spareStocksOK T k (((rows.drop n).drop n).drop n) (((ws.drop n).drop n).drop n) = true) :
    LevelN true T k rows :=
  spLevelPair n (spareStocksLevel a) (spLevelPair n (spareStocksLevel b)
    (spLevelPair n (spareStocksLevel c) (spareStocksLevel d)))

private def spedge : Array (Array Nat) := #[
  #[8386,16578,16515,22494,14302,28739,37250,8323,45442,22431,32902,8,14239,41094,45828,406,1462,24770,41602,45698,24054,30686,53890,20674,32772,33024,41216,49794,24769,28675,35372,138],
  #[12419,23991,991,33089,37185,42398,45194,1438,9363,17812,18398,25098,37636,54085,2,10206,12482,15862,16576,26398,29974,32183,37120,552,17555,24707,26004,28866,30100,32837,38166,38355],
  #[39468,40964,45324,45893,46494,67,926,5398,5918,10143,16906,20611,24832,25878,29058,29194,33290,33812,34527,36931,37908,38623,39720,41098,41228,45060,50590,54662,4288,4748,21782,24580],
  #[24710,29320,33410,37002,37386,43564,47660,73,150,782,4099,7678,8196,18335,21894,24768,24897,29716,30164,30431,32835,34070,34196,37132,45377,63488,1267,1694,8834,17032,18206,19372],
  #[20673,21128,21454,22302,24643,25484,25548,26068,30494,34206,37506,41732,42902,43308,43373,46998,49290,49558,53516,53581,54020,54239,670,1243,5400,5404,9183,12694,13262,13459,13702,15799],
  #[16790,17356,17375,17877,19895,20483,21388,21972,23468,25358,25549,25815,26527,26590,28087,28803,29384,30165,33310,33540,33615,34180,38103,38875,41029,41281,41293,45312,45389,50143,54686,55190],
  #[57750,57896,59392,62431,1,193,262,276,2423,3902,4228,4749,4879,5203,5205,5335,5343,5399,5598,5982,7415,8384,8964,9426,10004,13726,14892,16382,16388,16577,17618,17686],
  #[17876,20547,21651,23927,24962,25288,25567,26138,27180,28865,29911,31528,32773,32961,33154,33676,34007,34259,35116,36868,37122,37772,38292,38302,38339,39852,40311,42837,43276,47912,49989,51500],
  #[51565,63618,66998,327,398,414,462,642,772,1527,1951,3388,4093,4234,4358,4367,5204,5278,5630,5662,6071,6106,8256,8261,11703,12556,12674,13060,14636,16451,16772,17783],
  #[19958,20254,20608,20995,21262,21452,21908,21973,22042,22428,23436,23532,24579,25028,25620,25747,25943,27564,28993,29123,29251,29580,30084,30086,31276,31660,32836,32906,33036,33174,34260,34580],
  #[34590,34779,37057,37270,37314,37512,38278,38806,39533,41366,41984,42451,42772,45325,45829,46100,46470,49420,49623,50614,50964,51094,51703,54930,55426,64918,72,97,131,199,203,215],
  #[268,272,388,438,471,524,579,796,812,1174,1431,1982,2878,4229,4238,4254,4374,4428,4623,4638,4744,4894,5023,5047,5334,6110,6949,7668,8448,8460,8598,9606],
  #[10743,12426,13790,14100,14334,14957,16386,16518,16522,16652,16836,16837,17026,17292,17324,17491,17617,17751,17798,18003,19831,20415,20743,20748,20866,20886,20919,21002,21122,21263,21278,21391],
  #[21484,21892,22006,22168,22334,22526,23895,24350,24574,24982,25163,25224,25423,25683,25809,25975,25988,26052,26264,26328,26329,26587,26999,28023,28446,28676,28864,28873,28928,29124,29470,29502],
  #[29644,29645,29843,30163,30235,30299,30526,30620,30623,30675,30683,31095,31148,31592,32087,32246,32766,32899,32900,33166,33359,33416,33487,33741,33759,33876,33940,34001,34076,34710,34767,35191],
  #[35756,36221,36412,36874,36998,37133,37142,37700,37837,37855,38357,38686,38792,38863,38867,39212,39469,39777,40151,40695,40965,41346,41358,41431,41797,42138,42268,42719,42963,42970,43052,43372],
  #[43629,45072,45696,45718,46531,46547,46815,46852,47067,47661,47725,48765,49485,49704,49924,50460,51200,54426,55247,55296,58806,60822,62902,66088,71680,71745,71810,3,12,77,132,134],
  #[135,207,211,227,270,278,292,310,333,391,422,522,536,540,587,648,666,707,735,781,798,847,863,902,1171,1202,1238,1310,1332,1334,1373,1414],
  #[1548,1564,1629,1691,1722,1759,1822,1854,1887,1934,2039,2251,2348,2446,2828,3071,3382,3478,3492,3583,4100,4102,4103,4106,4116,4136,4163,4164,4179,4180,4181,4230],
  #[4235,4243,4250,4290,4300,4301,4319,4352,4360,4364,4416,4492,4556,4574,4618,4619,4622,4687,4738,4812,4844,4868,4878,4896,4935,4939,4993,5139,5140,5275,5302,5341],
  #[5394,5407,5464,5468,5508,5523,5588,5658,5659,5726,5772,5791,5855,5979,6024,6047,6107,6253,6445,6700,6783,6927,6959,7023,7351,7820,7962,7966,8193,8194,8260,8453],
  #[8461,8513,8525,8578,8662,8744,9029,9103,9162,9165,9166,9196,9235,9347,9500,9620,9694,10134,10172,10764,11607,12292,12352,12480,12549,12612,12621,12742,12758,12809,12930,12943],
  #[13070,13190,13199,13215,13278,13279,13719,13781,13782,13814,13963,13983,14164,14165,14230,14231,14286,14336,14701,14828,14839,14956,15340,15359,15639,15703,15735,15767,15815,16158,16512,16594],
  #[16711,16727,16759,16845,16855,16971,17025,17096,17097,17166,17176,17182,17231,17311,17354,17357,17358,17427,17602,17607,17822,17859,17939,18136,18238,18956,19404,19767,19799,19911,20482,20618],
  #[20681,20947,21059,21067,21135,21193,21215,21310,21420,21524,21703,21719,21783,21831,21847,21911,21918,21982,22043,22107,22232,22292,22475,22478,22490,22775,23052,23084,23310,23375,23831,23959],
  #[24007,24020,24382,24644,24645,24775,24834,24839,24896,24919,24951,25029,25099,25118,25155,25216,25217,25230,25260,25281,25295,25311,25352,25359,25374,25516,25547,25559,25580,25685,25691,25754],
  #[25793,25794,25808,25810,25823,25847,25937,26067,26069,26139,26142,26195,26203,26335,26430,26586,27117,27127,27148,27597,27628,27831,28148,28150,28220,28470,28478,28607,28741,28747,28800,28806],
  #[28950,28999,29078,29125,29195,29259,29314,29356,29391,29420,29450,29454,29455,29515,29519,29612,29717,29781,29888,30039,30147,30171,30195,30234,30360,30396,30424,30604,30652,30671,31063,31223],
  #[31340,31628,31693,31724,31869,31991,32119,32172,32213,32381,32511,32542,32574,32603,32962,32983,33026,33032,33097,33100,33284,33408,33503,33550,33605,33731,33883,33984,34064,34065,34072,34129],
  #[34143,34182,34190,34202,34261,34267,34450,34513,34645,34763,34935,35063,35084,35180,35319,35340,35551,35689,36215,36867,36884,36933,36995,37056,37071,37197,37207,37315,37380,37451,37637,37646],
  #[37662,37672,37701,37766,37835,37836,37973,38102,38111,38231,38276,38291,38298,38340,38343,38387,38426,38428,38430,38491,38808,38812,39021,39436,39501,39532,40438,40573,40671,40766,40943,41091],
  #[41154,41224,41292,41600,41862,42199,42207,42252,42269,42321,42332,42333,42382,42439,42626,42959,42971,43255,43877,44604,45125,45190,45198,45462,45506,45572,45592,45860,45892,45958,46080,46295],
  #[46303,46535,46555,46722,46738,46751,47055,47059,47372,48383,48428,49346,49538,50330,50525,50631,50834,51029,52004,52069,53280,53379,53386,53504,53654,55661,56726,57441,57815,59457,59522,62854],
  #[64008]]

private def spcycle : Array (Array Nat) := #[
  #[18863609626689,17755549997057,17781542098945,17755549999104,18864566120513,17713036656664,17712520638488,17781542100992,8876183624,17635349633026,8602972433,38544634267324431,18375288139786,19525449818119,17781542135825,37682815168610319,8866936925,8607152401,18632378148890,17757500608513,18762258516010,20480514281568,22198635456538,19802030704640,17644736800768,36591746997622853,37348219596163141,36891218147565584,74003327671246807040,19802030645249,18632377806873,20232736739335],
  #[17644736942081,17970554368095,17901550159900,22155643498521,81366819344541141343,39389136515262479,36381001802604560,8648691914,8808917368,9387931720,18694777713308,17712521203820,17662294157312,17713033169116,17662294298625,74075438171706902529,26414204065793,18443915579466,22028824455225,17918974494763,18160514470022,26658981541901,41694495942693060,75516483389418948654,37419713722056735,36944089261821967,36099165788328197,36081582246901910,19413390704762,36081582247757947,8856074445,9333207246],
  #[8985016696,10347432088,9626902600,17757500661760,17789931145340,18719162300463,25797545752578,17901549863133,82616073761376231817,18446532554826,20538911103198,17919661156395,17919384619051,18167787171901,18168307925053,18623402330349,17978846363832,17979807912120,74615675503366950958,0x2514281070760e42e00b,41782283996430351,36380649363368291,37541983421720631,39231270915565930,36381002314721296,44175457444560912,8602519919,9202597981,9835727001,9835977347,17713032648812,17713036972140],
  #[20084925251862,20086389074198,18778171645952,17661178730620,21228934322223,21407951523890,74003573954133952513,20548545454081,22214653026305,21870015640292,18160514578593,17755549997810,18563566743593,18306492835897,18375288246368,17755550033937,18632378112076,19208146880682,18864567929146,22198635114521,17918973159504,40128274935892164,75516483390551515182,77282666832944357387,38298541680123915,38298541558384651,36592374520184901,36592374394198085,37789012190035999,87192787587931572255,37120509300705384,38758884529145960],
  #[37120202966327400,45355593602550305,38035260495235271,97028312345304125455,44580154588030991,48661051784325135,36081582192218373,36081582200613125,36890814168721763,37544484284082231,23176143297072,77465170911485421928,19975319150626,19975691935778,47712156532343353,39248871477592215,19413919154298,19413475096698,36099793453615143,36082510505216039,36082510698250279,36381002428680208,36380657940850704,36891218899036176,36891218659682320,36381577861005328,17875889191177,36081582261430395,43435116013365611,54205890777412179,43488820562170057,44193050987043017],
  #[36117420821581930,37631309929144917,9068313176,9210747082,37419017815722253,8678050159,12872603918,9190005104,9378642123,8856068731,9069793916,9622706448,9828073678,10646116558,8640348368,48683489209436369,9836101785,10498461849,12704788633,36239963402484363,8877199432,8877201619,9388978387,12373301524,10352130155,10495031403,17979807639831,73967617475019376647,18057053661397,24173276940288,18779556077568,18265720285184],
  #[74075438171706908672,22214653085696,21441043765629,18099718244476,18357114429654,74111253111776800922,18133695881256,20538911105239,18262520304006,17712521461980,17713038153948,73969460607688161282,76781572234120574978,25189131765762,17841508063234,17636981217282,73967617475019317250,22007567620146,20224172103901,20222540552413,20548546269185,74075438041842862081,74075438173678274561,25882808330633,18615726586017,18847742900385,18322372653218,25335282880799,18314748047401,25385098086442,21779301167199,78165002951110565999],
  #[17644472281105,17918973290539,17918973575211,18859273062570,26388334229734,21813811849389,26353994838040,18863609622552,17714569447448,17713041735704,18168308269292,17712520638778,18171885105213,20461299707965,17979807514685,18374664798218,26665392665045,38282521452110020,38281688022829252,17783372068910,17782231224366,36364243573983278,0x10762b524a372c41640d02e,0x102e48128a3f2c41640d02e,0x205c369e916a1640d02e,0x20ec561e916a1640d02e,75913679766282096686,36592374520111643,0x21841590706001c2e00b,78436907760115441675,0x21841590702e0082e00b,77284743801819291659],
  #[85501965006163599371,44685710238408715,96243949407064606731,87161506249903753227,37742458662078475,38301651026626571,37737859263809547,96198526382052003851,0x25142805d2101640d00b,87154029570843267083,37735738686623755,37737859423195147,39132340814925835,96285820664684793867,40974041410140700,36597583195635781,36594154247100485,37349621814597701,36591747006318661,39107575639558213,87124898168545968474,38299280208894298,49543059561742439,86685848577605965927,0x2c143f00400001811867,96320420869606283367,43829377015814247,0x26ed9704b0707b811867,86685848577614661735,48309999336122909,44772809519456603,97476352325281978715],
  #[36541556169314652,36123728421261660,52848103715242526,74328324177802560031,43174609171976736,88597012405975980063,76640750349678805023,87192787587751215135,0x145e0dc2b1e219236c0001f,37419713902413855,37789012370393119,44533794375469087,37789012789856287,0x2190f00663f87080881f,0x21903ac182ac0d40881f,44533704241995807,38756908743526504,38544797463480424,39389677735676008,38758884613064808,53166309453865309,54063614063255901,51176107302457694,51316844790813022,37139149345536546,52813271601891679,0x292d3a0400463a442223,37965313246798022,38811645929347270,37965312473454790,37965312675573958,0x10d21180199521882c20960],
  #[0x10d21180ab5b21882c20960,76309062455934226980,45056424992663905,92275559732747802977,19706313681095,75951027075592358087,37084569203247303,75192152584859206181,53957403384791590,36892644017750567,48912213126136067,50109083072577795,0x2590690040000587f103,96610042566205096488,43174609047986729,76309062454935048452,76309062454943443204,76309044871347333380,37120529425774607,37688975569387535,51232157632319503,75192169747347165199,37685890155302927,36947277847220239,36950841365647375,75192152163759450127,74363788899486033935,37120527571118095,36946211051169807,95021944538161762858,84309619781865222406,41167635158624518],
  #[0x14f43a41d05401416e07906,47399502416691556,96341848058404571691,38130173535410533,96487405418273253733,94541658387365964332,76381102474063718957,82257754813415845943,40170083032754231,44146071701809207,37541983972440119,40480488985286711,40480488716937271,97538663204293380151,94035371730493280814,36099225913743510,36398379034654870,36081582259601558,36398379047354518,41887742627686963,0x108c00cca90c7b607927069,0x25d80600002c3f8b8869,87304987984763021417,38773178121764969,87261957486256228457,76381120109769722215,76381102474063524199,36099165856107060,76093437032198760808,75012166903728034357,37524657008566838,36099225914001478],
  #[48484065318180934,40904375698952226,74220149818756849698,74111975508612112418,74220152327022880802,38054493808975906,87372138421841147938,36187488041918498,44052324016889890,45150212150632482,20832651157538,45125537942766136,0x20f8281810f80eda1969,37683098579448169,36944028792635962,51599840374767767,23192873812119,39248871490142359,0x30082082c11201014097,51617432560812154,19413392132218,53183222913286266,36099166787523131,95116376403509152316,36892644017867325,97321839441589115454,39234638169925994,36101571897391143,36081590778095655,36081591105333287,36399728623331367,36099793646649383],
  #[36399711212929063,74507595555591567376,53378687999342608,36382053243897872,36380658041514000,0x2050008130ae13c26810,36380658268088336,36382050537941008,44175474854963216,36891441825613840,36381577667971088,18960854972681,18048723876105,76381102474064140865,81389105259599471170,90291179858295050819,17617961291899,36081585817778299,36099225914128507,36081590778411131,23304770406980,74111975509875507781,36099165856496198,42854565783986759,17695434340936,97437865466214811914,37526892101867786,54135530954346762,42854565283965291,40022575914033738,77470727474758455884,74975944378698944712],
  #[75696801794054934728,36609347830124744,36609347842775240,39881485787918700,44191717406222700,25375641219663,0x5bc84c56e460bd90b,0x5be1b8006290bd90b,97818236700348559627,39882113312014537,37489963696906346,73968480410549669994,41150043118403690,37350687113613418,39114776210968682,37489954930430058,12672883284,12620712537,37348572321651290,9891873371,49563677115867740,8841650781,9332384350,9776922826,9777176778,8870990189,8778733933,37631309484395103,43260267831755021,37790764490590477,12269990496,9244246382],
  #[9135196526,8854663777,40974057755353700,9988668005,8627688038,11547357454,12629416206,10653903464,12327946857,49616408711442703,52784469585258767,48401945379313935,10750286192,9286998385,37191085605032555,11921779308,10327884397,10297819229,9089701981,10624817355,9986816203,9206792395,44704468143204556,44704467966503116,8875327861,8877193589,0x3051083723620382c277,43241610498361719,10508447949,8856070349,10760440013,9291202832],
  #[8842473744,10647058638,45181088897102461,10209376529,10343608958,11861606607,11555389648,11588944080,8627798224,41715180832751687,0x223c0901700407443847,41719125520955463,41715182774532167,12646795335,42099771641032775,9190400071,9391743047,40147362122909905,9572020433,9353464017,11895505048,12314595480,12323141784,12700594328,10498619545,8946616961,10347682434,9140898002,9160982738,10352363794,10466445586,10494771474],
  #[12668695175,36099226586298643,36081590778827027,36081590879492371,36081590778831497,9501503560,8877195475,38651278674621071,10516807956,10515224852,45198700445733522,48821608250182292,53453045502050967,11842031723,11954354283,10466447467,12399245419,12740022379,18265629131421,17970554785900,17972144167020,17970718576748,17971158634604,24997034082582,17713038011038,18167787737367,18168308050199,20230252363783,79734560711931691015,73969461294920728583,73970112214394306567,17841856759815],
  #[79732616192563994631,19528046403591,84884866845368147975,19010053742599,19526133489671,24207647842311,0x100a6a98b0a028e22402007,20241480517639,19528109447175,75732957129009553621,20548546873344,82586204308844339200,74003325944384741376,74075436314980802560,18781499195392,21134409998336,74003685724680888320,82586343990786062336,24979933878943,18692230795937,21787984685730,17790213171875,80668952022020956542,18402749338276,18331026754213,26287348814502,19208147974825,20102130315946,26079083688090,74111253128969253018,90216406871422857370,91622955524191339179],
  #[19726340219565,21469790756904,26422794002647,25006274163071,76814837881685594799,18111043002584,18574912053464,18322457794633,77935602229924132937,18718000599087,24455721446068,18262670967174,21775896068316,20229765988637,25753949907229,0x60ac0b00c0785411d,84898768436492023810,74834169328329340930,73969468905564977154,73970112214394255362,76785653629872814082,74846104546125346818,17635844820994,19722833774594,74846608009153497090,19726449264642,22026718824450,17636106223618,17638545692674,17638667327490,17638735292418,19726428342274],
  #[17638684966914,20480515398023,18452182776200,18059998341170,18056169193522,19199892590642,75732956210171758642,21407090425906,18056168953906,17905329193181,18778172485633,74473054637698322433,17755551598593,17759607502849,74473054637203134465,74585616207140947969,20538911103711,21383795181854,21383725213982,91300103236282232992,21760255269603,18446427697226,17922773037130,17919660863562,18443915569226,18443605442634,17918973268042,17901764031206,0x5fd14a374c9d852ea,18323341775597,19208147122927,25109655485168],
  #[25933356484664,18133695875128,21749840828818,77859922098284718121,18566359750697,19096156031733,25154906691747,21425134045226,20272964497535,18615727885050,18863609770079,17971159971935,17971159976031,17713037164639,17972162469983,17972162480223,17713038361379,25825290863396,76781572234120648761,76785653629872887865,18374663051360,18633803800687,22007567657071,19198929279087,75085086498020816924,75088200092065835036,17901551319068,17901763551260,17905337903132,17901550460956,18623402461212,74076358497328539665],
  #[22155643803724,18632378575656,20358482317424,18125518793129,26579456362539,17919190868011,17919385538603,19198928380719,17901763552048,18615726477446,18847742791814,25782319941802,19155681819451,19165152516926,0x603be612a5581a92f,17781542136641,19680548614576,25739265994810,18314748129338,25840532433069,19208148370259,22050437607448,17713042731032,22052505518104,17713227284504,17713041391640,18167787172076,18171873075436,18167787823340,17712521290042,75408749361744650301,20465443680317],
  #[20463367618621,18374662989834,18375288786954,78113669286497296621,18635977361433,19800608912272,17919384698960,17920743163984,18176671197362,19225687599282,22145459679700,26304519326615,26441198727348,22063135738778,17978848428532,17979807910388]]

private def spmand : Array (Array Nat) := #[
  #[70271114,25026691,8249475,87048330,78807044,62029828,538590,56438788,39403587,41803907,17315806,22888451,73216004,22626826,39665667,53493898,58568708,70272414,39404042,22626371,11698180,31416451,39661572,70537354,41791492,28475396,53641350,56180803,3989635,20766851,39669827,48193667],
  #[53641220,56438918,70402186,70533258,87049630,6250627,22629134,23027843,48058435,566020,22892611,45252612,58568838,31281219,35401732,36864134,39666447,70275210,56181258,64885278,73216134,75345924,87314570,537550,538102,3162250,8249347,19939466,22888515,36864004,39404302,39665731],
  #[39670607,52178948,53495198,53907460,62296133,64950278,73216069,794625,11699590,17314766,17567746,18632706,22626883,25026563,39338782,39406350,53624970,56438852,57769988,62033988,79073349,540150,8183939,18628611,19697666,22889231,22892547,34093022,35135557,39661702,41758724,52446622],
  #[56176708,58535940,64884870,70271130,78659722,78807174,87049370,794885,3989505,5890820,8250515,11702340,11964485,17343236,22626819,22888970,22893391,25027731,35405827,37130244,37531652,39404099,39669763,41791622,53495194,53756035,54308868,56181518,56373252,56438853,56471556,70537226],
  #[75313286,78774406,537348,1859585,2924545,3313095,8250499,14442627,14639235,17315318,18366466,18366531,18366986,18632771,19985876,20090311,22884356,22929539,23020042,23022351,25026707,31219843,31277059,35135492,35144202,39339806,39340830,39399428,39403523,39403595,39666186,39666187],
  #[39670282,45129732,53493891,53756042,53903364,56115742,56115998,56180746,56181262,56438789,56442883,58536070,58544138,58568710,58568773,62029956,62029958,62291972,62291973,62296068,64885258,70271107,70275226,87315610,91308170,537046,538078,540102,1925251,2924805,2991495,3470805],
  #[3719170,4732894,5851102,6107140,6152323,7438340,8233091,8249859,11593108,11597300,17314590,17317366,18368270,20114901,20180421,20496386,20496451,21575646,22626378,22626827,22627086,22629135,22629191,22630922,22630986,22822915,22827075,22888579,22888971,22889227,22893066,22893327],
  #[24215556,24944771,24961155,24962195,25010180,25010307,25027715,28479556,31211523,31219859,31277123,34091806,34095882,35143747,35405835,35409987,36717982,36741124,36864006,37265412,37544067,39338067,39399492,39403522,39403594,39404107,39404298,39404303,39404367,39598894,39600147,39600651],
  #[39600926,39604307,39648054,39661573,39661574,39665675,39666446,39670542,39694340,41725956,41745206,41766922,41787397,41803779,41803923,45133828,47993662,48050180,48054275,48054339,48059182,48190222,48192270,50237507,52179013,52704670,53494158,53497994,53502090,53645446,53757342,53761438],
  #[53784580,53907590,56176644,56176645,56181534,56205316,56205828,56373268,56376110,56377363,56431118,56442891,56443663,56446982,56446986,56447051,56447823,56504340,56569860,56569990,57688202,57835524,58535941,58564613,58568836,61882506,62001156,62029893,62263300,64880707,64880774,64881423],
  #[64885583,64946183,64950343,64970883,64970890,69223834,70271374,70272138,70272154,70272394,70272398,70279306,70336650,70337950,70533251,70538378,70538654,72982532,72983044,73216005,74465418,74466718,74532254,75321482,75341829,78774410,78774414,78807109,81727494,81748099,91243934,91309470],
  #[95584260]]

private def spbinaries : Array (Array Nat) := #[
  #[263681,262145,263684,135006209,266241,263682,264706,262151,264193,135006210,263692,262149,262146,134220290,263689,262177,271361,134223366,265730,134225922,273421,270849,270850,262173,270338,135006214,264201,262154,269322,273446,134231080,263732],
  #[278075,300103,268289,270337,134225921,143656962,134221314,68720793094,265746,264723,262164,134218260,135004692,264213,264219,285724,264705,275969,312833,264194,138676738,266242,268290,135535106,271874,274434,134231042,69123200002,134260226,310786,262150,143395334],
  #[264712,263690,264717,265741,155220493,262169,68732850713,295453,262174,287775,269871,263750,134221825,135008257,279553,280577,282625,134238209,287233,293889,135560193,294401,135568385,314369,147065346,138677762,268802,139991554,140515842,138682370,135538178,140256770],
  #[140518914,275970,143147010,280578,134239234,143682050,135040002,135047170,351746,138764802,264710,135534086,138679814,151524870,134225926,138162182,134308870,262152,273928,143147016,284680,275977,289289,134267913,134309897,135006218,134220298,280074,342026,262155,263691,262158],
  #[284686,143147026,274451,134222868,269844,135006229,134220309,135275541,135008793,68737569305,262170,262172,339997,263710,135006238,262183,151785511,327721,134220336,285751,268345,135277113,264762,262207,135006271,262212,263748,262728,264781,167512653,265807,263761],
  #[263764,262241,300647,307304,262761,134218347,263788,135006326,263805,300675,339594,134259348,148375553,182454273,225970177,134220289,147065345,265729,134221313,143134721,73442267137,71852101633,135010305,143661057,134226945,135275521,142877697,160703489,179840001,273921,277505,135281665],
  #[68723686401,145767425,68731026433,280065,160452609,134240257,68741259265,135031297,143682049,73291299841,69123211265,302081,73291308033,302593,135568897,134260225,135047169,313345,313857,135055873,69123256833,68800557569,135607297,342529,134298625,138493953,350209,134306305,221075969,355329,390145,75297584641],
  #[68720922113,135403009,68726431745,134358529,134359041,73291409921,136195073,224292865,148375554,182454274,181930498,221514242,223611394,134221826,68720791554,138416130,71889063938,135010306,160962562,182196226,136059394,73291274754,145496578,147069442,269826,271362,135013890,143402498,147072514,148383234,167257602,138161154],
  #[207892482,208678914,68720802818,134234626,135547906,135025666,138695682,107246277634,165434370,284162,68726315522,146561538,151542274,82187409922,135031298,289794,134248450,151549954,222594050,222856194,135038978,309762,143441922,313346,313858,314370,134274562,69123235842,68795031554,138471938,138738178,138229250],
  #[352258,140338690,135636482,68720897538,69123289090,140622850,68794307586,385538,412162,430082,270853,263686,135006726,265734,267782,69123184134,71002494470,114623256070,70739039750,73291273734,143398406,113291040262,159127046,165418502,108242408966,209196550,269318,135273478,138682374,270854,274438,134263302],
  #[135049734,140555270,68726369286,140621830,273927,264200,222300680,270344,311304,311816,439816,262153,280585,287753,224683017,134243849,135030281,134253065,325129,346633,347145,347657,348169,226580489,69123328009,416777,135182345,264202,265738,135010314,134224906,135273482],
  #[69123185674,115830955018,143662090,145759242,134225930,134242314,69123203082,68720812042,69123465226,312842,143473674,134299146,71005453834,349194,114354945546,73418539018,73418542090,134358026,264715,135006731,269835,138210827,323595,225708557,269325,394765,428045,263694,135006222,134240270,323598,134221330],
  #[268306,303634,265747,155220499,165985299,399379,68721574420,68724195860,70799065620,68723151892,268820,271892,134231572,345108,134381588,262165,263701,148377621,268309,134225941,271381,275989,289813,159705621,69123241493,326677,68720916501,263702,269846,134222361,69140222489,68745171481],
  #[68762735129,68763521561,68797075993,134231577,68803147289,134380057,273947,439323,269852,134259740,321564,134280220,219739164,140318236,164698140,68741044764,215069724,68741093404,140280349,134280221,383517,134361117,270878,323614,263711,275999,148387359,135329311,135351327,262181,151785509,106719091237],
  #[71814882853,164374053,214443557,134231077,140263461,68726314021,138173989,134252069,70762946597,321061,264742,265766,284198,310310,344614,401958,266279,71886442535,134233127,68737073191,296487,71814998567,68726424103,134374951,262184,134365736,262697,168034857,266793,86101988393,269353,168041513],
  #[196645417,320553,148004393,264746,134371371,134371883,262189,286253,138173997,386093,134234672,262199,134259767,208186935,138261047,134221368,68726298168,134231096,68720833592,68762514488,134301752,137389113,338489,265786,138682426,176442426,136188986,274492,138198076,345148,134378556,264766],
  #[262208,135006272,134220352,135021120,262209,68792615496,140262984,220578376,262217,295497,134259785,320585,221776460,265804,165948492,155220556,310348,268365,264782,413263,134224981,135273557,69123185749,69260047957,220727894,222039638,140338774,397910,262231,269911,262233,134343769],
  #[284250,134380635,263776,309351,300648,137892969,265834,135010410,135039082,262251,262252,212645485,349293,167924333,273518,324206,427630,138197615,138229359,135010417,182196337,135040113,269938,265845,262262,269442,179051650,307332,388740,262277,134218373,134281350],
  #[220002438,269959,422535,135006344,143402120,134225033,68726422665,285835,386700,68737569422,68803671694,262287,68732850831,176956560,287888,262289,167252113,269970,273554,134220435,138288787,262293,138174102,265882,279197,140249760,288935,262313,354985,262315,138194617,134221498],
  #[138268859,138222268,309437,307390,134382783,309440,134281409,145602242,274115,397508,134232773,219418310,265927,395464,138197705,284362,269515,285900,68737569485,68745171662,309455,321744,135010513,265938,309972,273621,273622,134220509,284383,68797720800,274146,265955],
  #[176951524,266469,263910,68732850919,262377,264939,270063,265976,265977,265986,327437,263950,262434,262435,135006512,355126,262455,262460,264019,264024]]

private def spinterval : Array (Array Nat) := #[
  #[48,65554,131106,196625,262192,327704,393240,458785,589830,786472,851971,524307,729112,917540,655386,1179728,1310726,1245202,1376276,1441936,1507393,987142,1572873,1114137,1835021,1900610,1966152,2031621,1639433,2097162,2162700,2228236],
  #[1706002,524310,1048603,2293800,2752515,2363398,3211274,2818065,2883601,2949138,3014674,3145746,3276820,3342356,3407892,3080218,2441264,3473488,4456451,4521987,991238,4587530,4653066,4784138,4325387,3743756,4718606,4390929,1785873,3999762,4915220,4980756],
  #[5046296,5111832,5177368,4849698,5242928,5308464,6291459,6356995,6553603,3674117,6619142,7077894,6422537,3605513,3806217,6881290,5652490,7143436,5702156,5509132,4128781,2621454,6684686,6160401,6225937,6488081,1802257,6946834,7012370,2506770,7274516,7405588],
  #[7602200,5898266,2555932,6750242,7208996,2687014,7471144,655410,7340100,5865540,6815874,7536776,12386307,9781251,12517381,12713989,12779525,7995909,13107206,13434886,13500422,13565958,13762566,13828102,14352390,14483462,7802886,7868422,8196102,9846790,4194311,12320777],
  #[12451849,12976137,8585737,8061961,9912329,14090250,14155786,14286858,14417930,10355722,7933962,8786186,8401162,4194315,11665419,12910603,14549004,14680076,15007756,5440012,8994828,1114125,2621453,11075598,11272206,9183246,12845073,8717329,13172754,13238290,13697042,3868690],
  #[5376018,10231826,3876882,5589010,2523154,6029331,6094867,11862035,14745620,14811156,14942228,10289428,8521748,10422292,1048597,4259862,10747926,11993110,12124182,13303830,13959190,10125334,15073304,15204376,15269912,15335448,15400984,15466520,15532056,8651032,721432,11337753],
  #[12582937,524314,2555930,4259866,14024730,10616860,9256988,12189729,13041697,9977889,13893666,14221346,10162210,5799970,14876708,8458276,10551334,15138856,15597608,15663144,13369386,10682418,10813492,10059842,10485830,15728712,14614604,12648577,12255365,13631622,37814275,37945347],
  #[38010883,38076419,38273027,38731779,38993923,39124995,39256067,39518211,40435715,40501251,8324099,19923971,24511491,25428995,8325123,24709123,25298947,16584707,26943491,36831237,37158917,37421061,37683205,38207493,38928389,39911429,40042501,40173573,40239109,7733765,16450053,17760773],
  #[20120069,24052229,25100805,28246533,28443141,29950469,7735301,17696773,26150917,16519173,19271685,19337221,19077125,3678213,26427397,40566790,40697862,41287686,41615366,41680902,41746438,41811974,41943046,42401798,43057158,43122694,43974662,44302342,44367878,44433414,44498950,44564486],
  #[28901638,29819142,29884678,18089990,18221062,23332870,23463942,24774662,25364486,26085382,28116998,28510214,28641286,29165574,15798278,16650246,16715782,19206150,19468294,20320262,20385798,22220806,26808326,28184582,28381190,23535622,25501702,25567238,27009030,23609350,23674886,25640966],
  #[27475974,27541510,11730951,31784967,32047111,33226759,33882119,34734087,35717127,35979271,40370183,29755399,25239559,29696007,9453575,36896777,36962313,37027849,37093385,38666249,39059465,39321609,39583753,39845897,40304649,1638921,3605001,17826313,20447753,28770825,23987721,29558281],
  #[8130569,16846857,18681865,25169929,26284041,3805705,18289161,21041673,26612233,19010569,21959689,22352905,8134665,21570057,26755593,19437065,40632330,40763402,41353226,41484298,41877514,42074122,42139658,42205194,42467338,42532874,42598410,43253770,43319306,43515914,43581450,43712522],
  #[43843594,44040202,44105738,44171274,44630026,9371914,19136778,19595530,17892362,20644874,26019082,27067658,17109002,18157578,22155274,8261898,9376010,21435402,8262922,15867914,19537930,22421514,23732234,27402250,22884362,26558474,27344906,27672586,26690570,27754506,24429578,655371],
  #[6029323,11468811,11534347,12058635,30015499,31522827,31850507,32178187,32505867,32899083,34144267,34799627,35323915,35651595,38338571,38469643,38535179,38862859,40108043,18354187,26218507,9453579,28000267,3964939,34406412,44761100,44826636,44957708,45023244,45154316,45744140,45809676],
  #[45875212,45940748,46268428,46333964,46661644,46727180,46858252,46923788,46989324,47185932,47251468,47317004,47382540,5439756,18874636,18940172,22282508,7668236,19661324,26870284,28967436,7668492,20513548,16977932,17043468,17174540,18419724,18485260,20189196,23269900,23400972,16785420],
  #[22487052,22552588,25698316,27140108,18759692,24936460,27820044,4063245,11141133,30867469,32112653,33751053,36372493,37879821,39780365,28836365,16912397,25956877,23142413,20598797,4063246,4128782,11141134,30605326,30736398,32636942,32702478,32964622,33292302,33357838,33554446,34275342],
  #[34340878,34668558,34865166,35782670,35848206,41222158,41418766,42336270,43188238,9048078,18550798,25825294,26492942,11403279,11730959,35258383,38141967,9048079,37224465,37290001,37355537,39387153,39452689,39976977,24576529,20710417,24970769,17958929,21628945,29106193,18621457,22030353],
  #[8929809,8931345,41549842,42008594,42270738,42729490,42795026,43384850,43450386,43646994,43909138,5374226,21889298,23003410,20775954,29426962,19990546,21694482,22612242,1713170,8856594,8857618,22095890,29239314,5587986,22693906,20933650,16238866,10878995,11468819,11534355,11796499],
  #[31195155,32309267,33095699,34537491,35454995,36569107,37486611,37748755,38600723,39649299,3948563,3964947,44892180,45088788,45482004,45547540,46006292,46465044,46530580,46596116,47448084,16384276,21103124,24117780,24314388,21366804,22808596,29624340,18024724,17440788,17506324,17571860],
  #[23805972,20998164,16148756,524309,11599893,31326229,32243733,33423381,39714837,21301269,9519125,9535509,11599894,11796502,12058646,30539798,30670870,31981590,32374806,33488918,33685526,34209814,35127318,35389462,35520534,35586070,35913750,36044822,36175894,36241430,36503574,36634646],
  #[36700182,40894486,40960022,41025558,42663958,42860566,43778070,44236822,27607062,3964950,28082198,1048599,30933015,32571415,47513624,47579160,47644696,47710232,47775768,47841304,47906840,47972376,48037912,48168984,48234520,48627736,48693272,48758808,48955416,49020952,49086488,20250904],
  #[3539480,3539736,3539992,16057368,25756696,3540248,17309720,17637400,21831704,9125912,21512216,22757400,23871512,23937048,9142296,1048601,11403289,30998553,31391769,33619993,33947673,34013209,38797337,26346009,23200793,1048602,4063258,10879002,10944538,11206682,30408730,31457306],
  #[31653914,31916058,35061786,16253210,22937882,9338906,1114139,31588379,524316,1048604,4063260,11206684,30801948,34996252,35192860,36765724,45678620,46071836,16318748,19726876,21168668,17244188,17375260,9338908,11010077,30081053,10944542,11010078,32440350,32768030,33030174,36438046],
  #[28581918,38404129,28705313,21759521,24839713,9570337,9572385,27869217,42991650,9634082,20841506,29297698,29494306,9637922,24187938,5783586,27934754,2687011,6094883,11927587,24445987,24642595,44695588,45350948,46137380,46399524,46792740,47120420,29362468,20058148,24252452,37552165],
  #[37617701,39190565,11927590,34603046,36110374,41091110,42926118,28315686,48300072,48365608,48824360,48889896,19857704,25036328,18825256,21234729,2687018,30146602,40828970,41156650,31260716,45219884,45285420,45613100,19792172,23069228,31129646,49152048,49217584,25887280,29033008,1114161],
  #[15927345,32833586,34078770,36306994,15992882,5963827,31064115,34930740,47054900,5963829,5963830,31719478,48431160,33161276,27201601,9703490,9707586,45416516,46202948,27271236,30212166,48496712,48562248,30343242,33816650,34472010,30277708,30474328,48103528]]

private def spclause : Array (Array Nat) := #[
  #[1024,1025,1026,1027,1030,1028,1029,1031,1032,1035,1057804,1037,1041,1040,1034,1038,1046,1047,1067029,1051,1054,1057,1058,1053,1060,1063,1064,1065,1066,1067,1069,1070],
  #[1098800,1077,1079,1080,1112584250,1083,1069116,1086,1087,1088,1091,1092,1111054,1155533848,1077279,1116192,1160792102,1075,1151028,1078,1094,1095,1099,1100,1105,1109,1110,1111,1112,1113,1115,1116],
  #[1074269,1118,1119,1125,1126,1074,1093,1098,1243215,1075280,1303605338,1122,1132,1074285,1134,1135,1138,1140,1141,1164407,1144,1269885,1150,1151,1152,1153,1157,1158,1160,1248394,1165,1219495055],
  #[1168,1169,1170,1173,1174,1132695,1178,1180,1181,1255585,1185117348,1190,1191,1192,1193,1207466,1198,1201,1202,1206,1207,1208,1209,1210,1211,1212,1217,1218,1224901,1120023000262,1223,1224],
  #[1069257,1227,1154252,1230,1233,1234,1237,1619394925994368001,1529536022063107,1531909,1707251645448,1441816586,1094848522,1307658,1402890,1804298,1264652,1844236,1453329432,1454378008,1291288,1785884,1127455,1182751,1101848432672,1090167840,1062,1405990,1663089714,1449010,1101086771,1825844],
  #[1401910,1057849,1062973,1089,1494081,1534017,1583169,1537634997320,1343560,1096424520,1051721,1308746,1181775,1564491860,1565647956,1887929428,1699101481276815450,1120,1127,1136,1847408,1288307,1289331,1142,1309814,1145,1228922,1709178,1227899,1609865340,1692796,1412984888176772],
  #[1103133831,1181831,1672200806609891470,0x48c24cd933cabb4c8e,1176,1202896024,1155295444346009,1906451609,1148063,1189,1273561991347,1740782561513651,1090052276,1794920867619147957,1301842881483957,1911431716817342655,1147518313999551,1157325,1597662,1247,1248,1483947906273,1250,1721851319672035,1252,1240564965,1254,1255,1256,1314025,1638641,1682560975090],
  #[1267,1268,1269,1270,1272,1273,1344763,1345788,1656073,1051915,1056013,1155342,1295,1296,1297,1298,1299,1300,1301,1302,1303,1304,1305,1306,1307,1311004,1309,1310,1311,1690926,1980660027695,1708336],
  #[1928770786609,1614064946,1686835,1229108,1067317,1261882,1050940,1155389,1886526,1127140314432,1885505,1487405769026,1347,1350019396,1290565,1350,1351,1352,1353,1354,1261901,1359,1360,1361,1362,1363,1600424408404,1159755093,1846326614,1367,1368,1052000],
  #[1604798914913,1560542666497378,1645923,1072484,1056108,1392,1393,1112584565,1398,1399,1400,1404281,1436389992826,1403,1404,1405,1406,1407,1408,1353089,1356162,1605280732547,1412,1475875177865,1763724,1728909,1609102,1853843,1058197,1084822,1892761,1893786],
  #[1891739,1447327,1537348253088,1487406497,1442,1443,1777745316,1405349,1446,1448359,1448,1294761,1293738,1451,1452,1453,1527729567569326,1485061492143,1448086960,1522606785170865,1493177778,1240164482432374197,1528349599995318,1464,1387961,1466,1357243,1095780796,1347005,1077694,1471,1450432],
  #[1183169,1448274539336175042,1568630252130755,1476,1477,1478,1479,1480,1481,1482,1483,1484,1780187,1388039480796,1812773098438109,1836827071166942,1855967,1265120,1846754,1889764,1068518,1160725023207,1302483432,1513,1319403,1524204,1517,1518,0x4932333aca0cf2adf2,1083237876,1905321461,1302483446],
  #[1527,1528,1529,1530,1352187,1348092,1527293,1525246,1351168,1538,1540,1349125,1354246,1530118961671,1578927400319500,1555981,1551,1554,1555,1556,1704669717,1558,1559,1116188779035,1147420,1803805,1089667617,1572,1573,1574,1575,1576],
  #[1577,1366570,1148464,1147441,1075887669,1089519161,1618492,1774141,1598,1599,1601,1602,1603,1604,1605,1606,1708327630409,1736144971304522,1796264470342799947,1612,1613,1614,1615,1616,1618,1619,1620,1078680155,1305136412693086,1305136412540511,1064544,1635],
  #[1637,1599078,1708957287,1707275880,1782324469123690,1840251533156955755,1663596,1645,1646,1649,1677455833714,1654,1655,1656,1657,1367674,1659,1660,1661,1662,1663,1664,1744941131960961,1666,1273561992835,1333819775935264393,1838710017708003978,1675,1676,1677,1678,1679],
  #[1680,1681,1683,1684,1685,1686,1687,1689,1690,1691,1692,1694,1149603,1896106,1069741,1711,1712,1713,1714,1715,1716,1717,1718,1721,1723,1724,1737405,1726,1727,1728,1729,1730],
  #[1760966,1736,1737,1739467,1741,1742,1743,1745,1752,1754,1755,1756,1757,1758,1665759,1768,1893490410,1074927,1777,1778,1779,1782,1785,1786,1787,1268477,1268478,1850463999,1849414400,1875662593,1794,1795],
  #[1797,1857245958,1905390736135,1802,1897230,1808,1814,1819,1820,1823,1956136129312,1825,1826,1866531,1829,1830,1833,1834,1107364651]]

private def sprecord : Array (Array Nat) := #[
  #[24609,24609,77986,77986,242292,231971,229989,234082,24609,53417,53417,24609,54843,24609,223843,230972,53796,54435,54435,82090,82090,243271,19503,188021,38027,12311,19503,33863,244148,38313,12311,19503],
  #[33863,261260,126383,432668,38380,38379,12810,12808,19603,34313,336365,405003,119300,12725,12722,436653,12906,188842,520627,459185,253068,224686,516733,12311,12311,12311,19503,19603,33863,215179,119212,12311],
  #[510379,90536,338529,375430,337437,275937,297566,376374,274912,90606,252529,342448,251464,51220,4103,51220,103464,10,51220,103464,3084,16402,23729,341236,190480,110692,545029,278619,41032,68152,31895,10],
  #[134285,63613,31871,3134,32101,23900,35949,405532,68096,88160,503815,540840,162946,567371,4103,10,109663,10,41074,85049,15396,7173,7173,273469,7173,23738,267356,2048,379222,80149,2048,165964],
  #[26678,295985,373813,16643,28706,28706,174133,268292,10,551,563,10,7173,7173,2048,2048,241,16402,182,28706,26678,469014,569527,4274,14392,8196,8196,17427,8196,507993,7173,2048],
  #[14586,8269,98830,20892,4103,62612,4103,396877,4479,18452,4103,322126,62965,62612,3084,89591,1025,191504,3172,20988,9233,3134,9233,1051,36150,73010,193564,1051,4134,3084,98692,4257],
  #[4134,245377,300672,111729,4671,4103,513643,111729,41074,499110,412264,512537,1025,1025,318525,246788,66891,9488,333873,434484,3084,1025,435452,3309,293985,1025,1025,4115,17686,4115,17427,16473],
  #[4134,4134,8196,101663,206075,8196,20591,295251,5122,32799,461184,7177,555210,110854,474302,2051,377165,5122,134659,5774,32799,68022,5122,518190,527406,136346,5122,212014,213038,71840,5253,427640],
  #[169471,5122,32799,210989,381371,5122,5122,5122,5122,2051,2048,5129,180230,5123,484360,7173,139270,209928,75798,214095,13395,13396,13396,11278,444424,138288,485402,463898,13395,100690,32799,32799],
  #[108565,128118,128118,75798,108565,8196,57461,57461,64030,6155,8196,61482,270713,373303,320013,14392,74818,6155,10255,104597,6155,10255,94275,55316,370728,126243,568612,6155,10255,10,2,262520],
  #[6151,69791,399745,565906,364167,312951,424183,320578,465476,389193,538759,10378,382110,390792,40065,6155,315408,61482,95299,227418,74818,6155,10255,260500,199753,456839,198729,104597,6155,10255,4103,95299],
  #[18452,164904,195641,15396,7177,350358,407708,7177,7177,282716,2051,10255,2048,45240,419891,150534,431112,237817,430088,7173,2048,16402,38934,192532,339034,6237,17427,397328,9,2048,7177,2051],
  #[409863,76992,137275,137275,14432,57689,8383,3,7444,13500,7271,534709,264407,167991,11278,177268,112791,112712,14600,8385,41032,106565,525797,366007,546957,250400,52707,4242,73025,2,167,4107],
  #[259579,2,152,9233,458260,573974,10,142,2,511458,452638,10,630,179316,167,152,2,63613,6155,6290,93558,132222,93556,402805,81374,383104,132222,279863,403811,31871,106565,445924],
  #[364926,548219,305522,9233,195184,449045,21863,175422,15716,7193,9535,7193,7193,32234,543040,281923,529772,68968,22090,2169,68966,10255,2113,9324,45406,327021,127291,21867,149610,456027,9233,238906],
  #[127327,25,7467,2113,16685,349,39229,343352,340270,528765,6460,281125,9324,35949,392320,17518,401436,68962,135539,380,25,135468,121,571695,438577,574816,556385,509212,572699,269605,140505,447007],
  #[356988,6658,415332,2,513,385641,58960,102639,197656,96510,8196,14430,492999,148951,102846,241097,326100,58512,20936,4563,96706,248272,88513,58512,6796,70178,351560,391232,322601,30750,507276,400448],
  #[42585,40051,42137,136346,6151,426470,129190,6151,5130,5130,5122,44240,69791,43573,201858,449866,9,496272,2,2,2,256389,380231,378185,161833,491153,148061,3085,564883,30750,515491,178240],
  #[40051,234587,5130,91422,570443,71840,31192,129190,7270,3085,9,6547,133,3091,7173,558480,554424,526574,358726,123037,368216,398864,323970,86503,414021,45132,532720,44204,43572,553231,8196,502183],
  #[471264,109663,543997,6442,52265,386578,77058,7227,1218,10,142,6151,561320,7270,30750,3361,44264,6278,454701,6196,131171,6554,563642,271766,557457,5699,5528,359833,48173,170391,481325,26867],
  #[29074,289209,531900,5122,5122,2051,125065,2051,2051,3132,3085,3084,2048,2092,2092,6319,61483,9,15396,153606,360472,202787,154648,306472,145414,85049,6157,5123,15396,182471,5123,156680],
  #[2051,2051,2092,2048,3,2048,47110,48136,7173,416819,346118,208904,155656,38934,541775,3085,3184,3084,71130,6196,349190,3085,3135,3160,3085,144649,2092,361767,504930,347240,119913,3085],
  #[13328,83068,2048,13534,100693,13499,503386,50422,387357,328739,298008,50231,5320,562590,21702,116964,11278,11400,125065,66897,22089,11610,467570,523681,189646,443400,475504,466143,462874,2051,11400,11278],
  #[115913,10255,44107,451033,2048,36113,263253,10378,10255,2048,8196,142624,141522,2048,158184,30750,333068,248912,116817,219403,65557,15579,11278,131171,133120,87117,23782,217144,83972,220211,26678,87044],
  #[327729,442376,46086,265232,42308,470378,46186,332089,82972,159752,2048,408832,143421,101633,500046,46086,1025,97328,97328,348195,203811,146437,160986,184663,28706,453658,7173,299105,239669,461850,196626,540290],
  #[130600,7271,91686,549515,313983,334866,47128,47110,48136,416041,2048,2048,2048,559104,550926,11278,11278,65557,550220,133120,43095,551941,130329,16402,506131,38934,43095,65557,5221,79012,566542,26866],
  #[3,23781,115891,524562,257227,79012,6237,5221,5157,1221,2259,536756,362901,15591,13328,272508,228632,8277,8196,8272,15580,5129,372052,7173,5157,2,14430,9,2,52265,163846,514283],
  #[575662,13497,50231,212,344,59478,59478,3,5157,2221,9,7401,5157,4731,105541,221579,308783,521740,266798,4103,4107,121436,355962,35343,488983,36896,311889,353876,388718,4103,4691,121435],
  #[159174,318038,64683,18461,309695,225674,286093,286852,330288,433527,18461,293484,34884,331130,49226,18461,34884,302112,49226,258642,19065,34884,60459,344214,406684,352761,28061,310833,9498,21720,3130,1025],
  #[115079,289950,235725,151812,421393,89594,216171,324898,3084,1025,1025,2048,11278,29746,17427,40065,425205,6648,314384,113809,301565,74179,472534,439749,473554,4596,23027,25642,4257,4606,22567,4710],
  #[105893,4703,4591,23026,233017,113809,9233,81375,384570,519725,92716,74225,291398,441840,482885,20591,1146,60547,4218,25731,9233,487901,92715,538020,3394,1393,67105,9520,486793,236572,304235,307823],
  #[489838,317061,437557,3134,1051,1051,2113,30057,17518,303411,9233,22567,395826,278119,25998,107663,497293,173516,411177,418365,283780,167065,64683,25642,254415,201091,495247,354765,1025,413226,429643,123037],
  #[172494,86505,226925,115078,55325,55325,369239,94667,171466,370195,367241,448138,222397,176580,292416,393685,14784,394705,208271,460295,4230,423550,255494,42522,6680,27718,121916,3130,517535,25643,6157,1189],
  #[60459,1598,2048,285064,28066,3132,3084,1189,1025,2048,493680,3084,71131,6196,357382,117823,123992,152674,345192,119913,1025,1051,1025,183772,27718,501071,534147,27718,536140,560464,3366,1251],
  #[99447,122063,49226,3130,1025,440589,480452,478835,479458,99447,522656,218118,16402,83972,59606,451809,1025,1025,117823,1147,1147,468335,181368,530552,14602,8273,1106,124080,1025,246277,186523,422479],
  #[36896,107663,65156,419261,546203,497898,80411,20735,3351,206849,29917,1025,185499,1621,1025,2048,36896,1025,56568,1025,2048,36896,1106,1025,1102,1219,1025,1233,483406,204801,428053,1025],
  #[29746,29746,476364,22567,491756,477397,22567,56897,288322,56928,276982]]

private def spLookup (tbl : Array (Array Nat)) (i : Nat) : Nat :=
  (tbl[i >>> 5]!)[i &&& 31]!
private def spUnpack (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, x => if x ≤ 1 then [] else (x &&& (2^w-1)) :: spUnpack w fuel (x >>> w)
private def spLin (i : Nat) : SpareParity.Interval :=
  let x := spLookup spinterval i
  let cycle := spLookup spcycle (x >>> 16)
  ⟨x &&& 255, (x >>> 8) &&& 255, (spUnpack 11 8 cycle).map (spLookup spedge)⟩
private def spGetWitness (i : Nat) : SpWitness :=
  let k := spLookup sprecord i
  let b := spLookup spbinaries (k &&& 1023)
  let c := spLookup spclause (k >>> 10)
  ⟨(spUnpack 9 4 b).map (spLookup spmand), (spUnpack 10 7 c).map spLin⟩
private def spareWitnesses (ids : List Nat) : List SpWitness := ids.map spGetWitness

def unpackCutGates : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | fuel+1, n => if n = 0 then [] else
    let w := n-1
    (w % 4, w / 4 % 8, w / 32 % 8) :: unpackCutGates fuel (w / 256)

def unpackCutData (base : Nat) (words : List Nat) : List (Nat × List (Nat × Nat × Nat)) :=
  words.map fun w => (w % base, unpackCutGates 4 (w / base))

def w0 : Nat := 17361641481138401520
def w1 : Nat := 14757395258967641292
def w2 : Nat := 18374966859414961920
def w3 : Nat := 18446744069414584320
def w4 : Nat := 12297829382473034410
def w5 : Nat := 18446462603027742720
def w6 : Nat := 14757170082422194176
def w7 : Nat := 9838263505978427528
def w8 : Nat := 4919131752989213764
def w9 : Nat := 17361376567555522560
def w10 : Nat := 3472540227093983472
def w11 : Nat := 67555025218437360
def w12 : Nat := 18422818335611355050
def w13 : Nat := 14738254668489084040
def w14 : Nat := 13889313184910721216
def w15 : Nat := 18413248040372076424
def w16 : Nat := 57421771435671756
def w17 : Nat := 18432388630850633676
def w18 : Nat := 3472328296227680304
def w19 : Nat := 11574427654092267680
def w20 : Nat := 13889101254044418048
def w21 : Nat := 17348130476094714048
def w22 : Nat := 14699973487531969536
def w23 : Nat := 868082074056920076
def w24 : Nat := 18446744071705233544
def w25 : Nat := 17294086455919964160
def w26 : Nat := 3674993371882992384
def w27 : Nat := 8102099357864587376
def w28 : Nat := 723401728380766730
def w29 : Nat := 12731870419501494448
def w30 : Nat := 18442521884633399280
def w31 : Nat := 9982802564410378762
def w32 : Nat := 6124988953138320640
def w33 : Nat := 868294004923223244
def w34 : Nat := 18446744070223048752
def w35 : Nat := 18377781652132396810
def w36 : Nat := 18446744070223098096
def w37 : Nat := 5787213827046133840
def w38 : Nat := 18446744072846101640
def w39 : Nat := 17651002172490708212
def w40 : Nat := 18446744072837188608
def w41 : Nat := 18085043209519168250
def w42 : Nat := 18229723555195321596
def w43 : Nat := 8574984534393648896
def w44 : Nat := 14770906264011328764
def w45 : Nat := 70932776479359228
def w46 : Nat := 13455272147882261178
def w47 : Nat := 6144129543616877892
def w48 : Nat := 14703351238792891404
def w49 : Nat := 17940362863843014904
def w50 : Nat := 9838113388281462784
def w51 : Nat := 17330115802703130752
def w52 : Nat := 12288259087233755784
def w53 : Nat := 47851476196393130
def w54 : Nat := 18432387754677305088
def w55 : Nat := 18446744073441177600
def w56 : Nat := 18446744072109465760
def w57 : Nat := 9982943851654580874
def w58 : Nat := 18413810449159749386
def w59 : Nat := 18429010879589711808
def w60 : Nat := 13902824189954408688
def w61 : Nat := 18394107449893519172
def w62 : Nat := 264913582878960
def w63 : Nat := 14754017507706719424
def w64 : Nat := 13455342791504362234
def w65 : Nat := 17216961135462248174
def w66 : Nat := 3526372316402430192
def w67 : Nat := 54044020174749888
def w68 : Nat := 11596945995831746800
def w69 : Nat := 18158790778715962368
def w70 : Nat := 12249977906276641280
def w71 : Nat := 68680942305411316
def w72 : Nat := 6076574518398440532
def w73 : Nat := 18378344610675883788
def w74 : Nat := 14974203843129114624
def w75 : Nat := 9869789184413698296
def w76 : Nat := 18446744072378953904
def w77 : Nat := 14178673876263027908
def w78 : Nat := 1080880403494997760
def w79 : Nat := 14468034567615334600
def w80 : Nat := 12153149036796881064
def w81 : Nat := 5497853135693827148
def w82 : Nat := 69806859392385272
def w83 : Nat := 31525678435270768
def w84 : Nat := 13522827173100698538
def w85 : Nat := 12320347724212513530
def w86 : Nat := 13513256877861419912
def w87 : Nat := 14702225321705917448
def w88 : Nat := 13511829677408496
def w89 : Nat := 12731941063123595504
def w90 : Nat := 1084258154755919628
def w91 : Nat := 17339123139398922400
def w92 : Nat := 17654379923751630080
def w93 : Nat := 12658122850304700330
def w94 : Nat := 18432107379212156928
def w95 : Nat := 18420003542893920160
def w96 : Nat := 14738254118733270024
def w97 : Nat := 3688729501932519408
def w98 : Nat := 9857404096456984780
def w99 : Nat := 12321567108377804800
def w100 : Nat := 14974187289516638208
def w101 : Nat := 3675217672255110912
def w102 : Nat := 14769780346924354808
def w103 : Nat := 17348129651460993024
def w104 : Nat := 18216212550151634124
def w105 : Nat := 70369817935872250
def w106 : Nat := 16204198715729174752
def w107 : Nat := 3684563667122271010
def w108 : Nat := 17578393774649966592
def w109 : Nat := 11577242446809702570
def w110 : Nat := 18229710309516177648
def w111 : Nat := 2459565876494606882
def w112 : Nat := 3459028397416574976
def w113 : Nat := 8102240645108789488
def w114 : Nat := 3675556330426479362
def w115 : Nat := 225176545447116
def w116 : Nat := 18446744073451663520
def w117 : Nat := 18226345803934399728
def w118 : Nat := 13511005043687472
def w119 : Nat := 3688504376926679856
def w120 : Nat := 18442240478376099840
def w121 : Nat := 13775712468136176
def w122 : Nat := 12252792698994076170
def w123 : Nat := 18229445395933298688
def w124 : Nat := 9847833801217706154
def w125 : Nat := 2459715994191571626
def w126 : Nat := 17330115252947316736
def w127 : Nat := 19140590478557252
def w128 : Nat := 3490342969619263600
def w129 : Nat := 18388478689092370416
def w130 : Nat := 8594125124872206148
def w131 : Nat := 1083695196212432650
def w132 : Nat := 13310591802206107832
def w133 : Nat := 18388477864458649392
def w134 : Nat := 17721934948970067440
def w135 : Nat := 17347865768670265344
def w136 : Nat := 17577817561837401072
def w137 : Nat := 18446687779573189836
def w138 : Nat := 4957412933946328268
def w139 : Nat := 18446515585744318512
def w140 : Nat := 18446656872988520624
def w141 : Nat := 17307597460963651632
def w142 : Nat := 6848390681519087370
def w143 : Nat := 9291067801709084912
def w144 : Nat := 9871608910517829632
def w145 : Nat := 11596769043179110400
def w146 : Nat := 14753792382700879872
def w147 : Nat := 18384537154654240546
def w148 : Nat := 4919056694140731392
def w149 : Nat := 57420895262343168
def w150 : Nat := 922126094231669964
def w151 : Nat := 17293822573129236480
def w152 : Nat := 67553994426286080
def w153 : Nat := 3708489404357017600
def w154 : Nat := 13902613083721826544
def w155 : Nat := 12297641735351828480
def w156 : Nat := 52355419422195962
def w157 : Nat := 3617229403222899450
def w158 : Nat := 18413247456256524032
def w159 : Nat := 18446744069417730096
def w160 : Nat := 4340410370284600380
def w161 : Nat := 3377751260921868
def w162 : Nat := 3617008641903833650
def w163 : Nat := 8444519714426779120
def w164 : Nat := 17709549861013353924
def w165 : Nat := 17723071912712929280
def w166 : Nat := 14901859258551110154
def w167 : Nat := 15982242639840564480
def w168 : Nat := 13902612052929675264
def w169 : Nat := 17216886076613765802
def w170 : Nat := 14699749187159851008
def w171 : Nat := 13892690936171643084
def w172 : Nat := 14954782051743174410
def w173 : Nat := 18446744073456906480
def w174 : Nat := 70932724939751664
def w175 : Nat := 14770681912099602672
def w176 : Nat := 18446744069417730288
def w177 : Nat := 8431007884749370624
def w178 : Nat := 14915938461998386944
def w179 : Nat := 55169937261723844
def w180 : Nat := 4289396650
def w181 : Nat := 8608480565726806016
def w182 : Nat := 18446744071705198592
def w183 : Nat := 17582321230185296896
def w184 : Nat := 18428729679490842624
def w185 : Nat := 1084522862180368332
def w186 : Nat := 18446744073441116160
def w187 : Nat := 4340622301150903548
def w188 : Nat := 18446744073444323376
def w189 : Nat := 13522901939891404714
def w190 : Nat := 66992066674950382
def w191 : Nat := 18082228416801733360
def w192 : Nat := 5832250510525092080
def w193 : Nat := 11574251045037015040
def w194 : Nat := 18442520853841248000
def w195 : Nat := 1081144286285725440
def w196 : Nat := 17072280789786094828
def w197 : Nat := 14719114078010526788
def w198 : Nat := 18429010054955990784

def maskExtras (words : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, digits =>
    if digits == 0 then [] else
    let base := words.size + 1
    words[(digits % base) - 1]?.getD 0 :: maskExtras words fuel (digits / base)

def maskCommon (words : Array Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | i :: rest, mask =>
    let tail := maskCommon words rest (mask >>> 1)
    if mask % 2 == 1 then words[i]?.getD 0 :: tail else tail

def maskInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | h :: t => if x ≤ h then x :: h :: t else h :: maskInsert x t

def maskSorted : List Nat → List Nat
  | [] => []
  | x :: xs => maskInsert x (maskSorted xs)

def maskRows (words : Array Nat) (frequent codes : List Nat) : List (List Nat) :=
  codes.map (fun code =>
    let extra := maskExtras words 16 (code >>> frequent.length)
    maskSorted (maskCommon words frequent code ++ extra))

def bankRows (words : Array Nat) (rows : List (List Nat)) : List (List Nat) :=
  rows.map (fun row => row.map (fun i => words[i]?.getD 0))

theorem wireMaskSize (words : Array Nat) (common codes : List Nat) : (maskRows words common codes).length = codes.length := by simp only [maskRows,List.length_map]
theorem wireBankSize (words : Array Nat) (rows : List (List Nat)) : (bankRows words rows).length = rows.length := by simp only [bankRows,List.length_map]
def hLocate (a : Array Nat) (key mask : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => a[lo]?.getD 0
  | f+1, lo, hi =>
    if lo >= hi then a[lo]?.getD 0 else
    let mid := (lo+hi)/2
    if key <= (a[mid]?.getD 0) % mask then hLocate a key mask f lo mid else hLocate a key mask f (mid+1) hi

def hBlock (a : Array Nat) (depth wide mask esc word : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, pos =>
    if pos <= depth then [] else
    let window := (word >>> (pos-depth)) % mask
    let entry := hLocate a window mask 12 0 (a.size-1) / mask
    let next := pos - (entry % 32)
    let value := entry / 32
    if value == esc then
      let e := next-wide
      ((word >>> e) % esc) :: hBlock a depth wide mask esc word fuel e
    else value :: hBlock a depth wide mask esc word fuel next

def hExpand (a : Array Nat) (depth wide mask esc : Nat) (words : List Nat) : List Nat :=
  words.flatMap (fun x => hBlock a depth wide mask esc (x <<< depth) 96 (Nat.log2 x+depth))

def q0T : Nat := 8246779703540740722
def q0R : List Nat := [0,1,2]
def q0E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,4,0)]
theorem q0B : baseOK q0T q0R q0E = true := by decide +kernel
def q0Z : List SliceD := []
theorem q0Zok : ∀ a ∈ q0Z, SliceProp true q0R q0T a := sliceEnd
def q0C : List (Nat × List (Nat × Nat × Nat)) := []
def q0t : Tabs := (q0C.map (mkCut true q0Z),[],[[]],[1,4,5,6],[0,2,3,7])
theorem q0tp : TabsP true q0R q0T q0t := mkTabsP (cutsGood q0Zok (by decide +kernel)) (by decide +kernel)
def q0PM := q0t.mts.map (2 ^ ·)
def q0QM := q0t.xts.map (2 ^ ·)
def q0C16 := toC16 q0t.cuts
def q0K16 := toC16 (q0t.kws.map mkKwM)
theorem q0cfg : DagCfg true q0R q0T q0E q0t 0 0 15 4 4 16 4369 65535 q0PM q0QM q0C16 q0K16 := mkDagCfg q0B q0tp (by decide +kernel)
def q0d2 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q0l2 : LevelN true q0T 2 q0d2 := levelStep_fast (nl := 0) (nx := []) [] q0cfg (LevelN_nil true q0T 1) rfl rfl (by decide +kernel)
theorem q0L : LowN true q0R q0T 3 := lowSearch q0B q0l2 (by decide +kernel)

def q1T : Nat := 7378697629483820646
def q1R : List Nat := [0,1]
def q1E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3)]
theorem q1B : baseOK q1T q1R q1E = true := by decide +kernel
def q1d2 : List (List Nat) := [[w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q1l2 : LevelN true q1T 2 q1d2 := spareStocksLevel (ws := spareWitnesses [0]) (by decide +kernel)
theorem q1L : LowN true q1R q1T 3 := lowSearch q1B q1l2 (by decide +kernel)

def q2T : Nat := 5063812098665367110
def q2R : List Nat := [0,1,2]
def q2E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,1,5)]
theorem q2B : baseOK q2T q2R q2E = true := by decide +kernel
def q2d3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q2l3 : LevelN true q2T 3 q2d3 := spareStocksLevel (ws := spareWitnesses [1]) (by decide +kernel)
theorem q2L : LowN true q2R q2T 4 := lowSearch q2B q2l3 (by decide +kernel)

def q3T : Nat := 7234017283807667300
def q3R : List Nat := [0,1,2]
def q3E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,5,1)]
theorem q3B : baseOK q3T q3R q3E = true := by decide +kernel
def q3d3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q3l3 : LevelN true q3T 3 q3d3 := spareStocksLevel (ws := spareWitnesses [2]) (by decide +kernel)
theorem q3L : LowN true q3R q3T 4 := lowSearch q3B q3l3 (by decide +kernel)

def q4T : Nat := 4928139089685005412
def q4R : List Nat := [0,1,2,3]
def q4E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,5,1),(3,5,13)]
theorem q4B : baseOK q4T q4R q4E = true := by decide +kernel
def q4d4 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q4l4 : LevelN true q4T 4 q4d4 := spareStocksLevel (ws := spareWitnesses [3]) (by decide +kernel)
theorem q4L : LowN true q4R q4T 5 := lowSearch q4B q4l4 (by decide +kernel)

def q5T : Nat := 12442509728149187756
def q5R : List Nat := [0,1,2]
def q5E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6)]
theorem q5B : baseOK q5T q5R q5E = true := by decide +kernel
def q5Z : List SliceD := []
theorem q5Zok : ∀ a ∈ q5Z, SliceProp true q5R q5T a := sliceEnd
def q5C : List (Nat × List (Nat × Nat × Nat)) := []
def q5t : Tabs := (q5C.map (mkCut true q5Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem q5tp : TabsP true q5R q5T q5t := mkTabsP (cutsGood q5Zok (by decide +kernel)) (by decide +kernel)
def q5PM := q5t.mts.map (2 ^ ·)
def q5QM := q5t.xts.map (2 ^ ·)
def q5C16 := toC16 q5t.cuts
def q5K16 := toC16 (q5t.kws.map mkKwM)
theorem q5cfg : DagCfg true q5R q5T q5E q5t 0 0 15 4 4 16 4369 65535 q5PM q5QM q5C16 q5K16 := mkDagCfg q5B q5tp (by decide +kernel)
def q5d2 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q5l2 : LevelN true q5T 2 q5d2 := levelStep_fast (nl := 0) (nx := []) [] q5cfg (LevelN_nil true q5T 1) rfl rfl (by decide +kernel)
theorem q5L : LowN true q5R q5T 3 := lowSearch q5B q5l2 (by decide +kernel)

def q6T : Nat := 13811624905909518252
def q6R : List Nat := [0,1,2,3]
def q6E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6),(3,8,0)]
theorem q6B : baseOK q6T q6R q6E = true := by decide +kernel
def q6d4 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q6l4 : LevelN true q6T 4 q6d4 := spareStocksLevel (ws := spareWitnesses [4]) (by decide +kernel)
theorem q6L : LowN true q6R q6T 5 := lowSearch q6B q6l4 (by decide +kernel)

def q7T : Nat := 11863788345444574372
def q7R : List Nat := [0,1,2]
def q7E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,2,6)]
theorem q7B : baseOK q7T q7R q7E = true := by decide +kernel
def q7d3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q7l3 : LevelN true q7T 3 q7d3 := spareStocksLevel (ws := spareWitnesses [5]) (by decide +kernel)
theorem q7L : LowN true q7R q7T 4 := lowSearch q7B q7l3 (by decide +kernel)

def q8T : Nat := 13809373071735570340
def q8R : List Nat := [0,1,2,3]
def q8E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,2,6),(3,8,0)]
theorem q8B : baseOK q8T q8R q8E = true := by decide +kernel
theorem q8s0 : SliceProp true q8R q8T (21845,3,[1,2,3],false) := mkSlice (w := 0) q8B q0B q0L (by decide +kernel)
theorem q8s1 : SliceProp true q8R q8T (204,3,[0,2],true) := mkSlice (w := 2) q8B q1B q1L (by decide +kernel)
theorem q8s2 : SliceProp true q8R q8T (52428,4,[0,2,3],true) := mkSlice (w := 2) q8B q2B q2L (by decide +kernel)
theorem q8s3 : SliceProp true q8R q8T (255,4,[0,1,2],false) := mkSlice (w := 0) q8B q7B q7L (by decide +kernel)
def q8Z : List SliceD := [(21845,3,[1,2,3],false),(204,3,[0,2],true),(52428,4,[0,2,3],true),(255,4,[0,1,2],false)]
theorem q8Zok : ∀ a ∈ q8Z, SliceProp true q8R q8T a := (sliceCons q8s0 (sliceCons q8s1 (sliceCons q8s2 (sliceCons q8s3 sliceEnd))))
def q8C := unpackCutData 4 [2,3,0,1]
def q8t : Tabs := (q8C.map (mkCut true q8Z),[],[[]],[2,5,7,8,9,10,11,12,13,15],[0,1,3,4,6,14])
theorem q8tp : TabsP true q8R q8T q8t := mkTabsP (cutsGood q8Zok (by decide +kernel)) (by decide +kernel)
def q8PM := q8t.mts.map (2 ^ ·)
def q8QM := q8t.xts.map (2 ^ ·)
def q8C16 := toC16 q8t.cuts
def q8K16 := toC16 (q8t.kws.map mkKwM)
theorem q8cfg : DagCfg true q8R q8T q8E q8t 4 4 63 10 6 64 (z7 6 10) (2 ^ 60 - 1) q8PM q8QM q8C16 q8K16 := mkDagCfg q8B q8tp (by decide +kernel)
def q8P : List (List Nat) := [[0,81,1]]
def q8d4 : List (List Nat) := [[w8,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q8l4 : LevelN true q8T 4 q8d4 := spareStocksLevel (ws := spareWitnesses [6]) (by decide +kernel)
def q8x4 := toC16 q8d4
theorem q8n4 : 1 = q8d4.length := rfl
def q8d5 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q8l5 : LevelN true q8T 5 q8d5 := levelStep_fast (nl := 1) (nx := q8x4) (decHints q8P 8 [953499583038]) q8cfg q8l4 q8n4 rfl (by decide +kernel)
theorem q8L : LowN true q8R q8T 6 := lowSearch q8B q8l5 (by decide +kernel)

def q9T : Nat := 11866040179618522284
def q9R : List Nat := [0,1,2,3]
def q9E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6),(3,3,11)]
theorem q9B : baseOK q9T q9R q9E = true := by decide +kernel
def q9d4 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q9l4 : LevelN true q9T 4 q9d4 := spareStocksLevel (ws := spareWitnesses [7]) (by decide +kernel)
theorem q9L : LowN true q9R q9T 5 := lowSearch q9B q9l4 (by decide +kernel)

def q10T : Nat := 13816943243654309036
def q10R : List Nat := [0,1,2,3,4]
def q10E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6),(3,3,11),(4,16,0)]
theorem q10B : baseOK q10T q10R q10E = true := by decide +kernel
theorem q10s0 : SliceProp true q10R q10T (5570645,3,[1,2,4],false) := mkSlice (w := 0) q10B q0B q0L (by decide +kernel)
theorem q10s1 : SliceProp true q10R q10T (3435973836,5,[0,2,3,4],true) := mkSlice (w := 2) q10B q4B q4L (by decide +kernel)
theorem q10s2 : SliceProp true q10R q10T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) q10B q8B q8L (by decide +kernel)
theorem q10s3 : SliceProp true q10R q10T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q10B q9B q9L (by decide +kernel)
def q10Z : List SliceD := [(5570645,3,[1,2,4],false),(3435973836,5,[0,2,3,4],true),(4278255360,6,[0,1,2,4],false),(65535,5,[0,1,2,3],false)]
theorem q10Zok : ∀ a ∈ q10Z, SliceProp true q10R q10T a := (sliceCons q10s0 (sliceCons q10s1 (sliceCons q10s2 (sliceCons q10s3 sliceEnd))))
def q10C := unpackCutData 4 [2,1,3,0,266,274]
def q10t : Tabs := (q10C.map (mkCut true q10Z),[],[[]],[2,3,5,7,10,13,15,16,17,18,19,20,21,23,24,25,26,27,28,29,31],[0,1,4,6,8,9,11,12,14,22,30])
theorem q10tp : TabsP true q10R q10T q10t := mkTabsP (cutsGood q10Zok (by decide +kernel)) (by decide +kernel)
def q10PM := q10t.mts.map (2 ^ ·)
def q10QM := q10t.xts.map (2 ^ ·)
def q10C16 := toC16 q10t.cuts
def q10K16 := toC16 (q10t.kws.map mkKwM)
theorem q10cfg : DagCfg true q10R q10T q10E q10t 6 6 2047 21 11 2048 (z7 11 21) (2 ^ 231 - 1) q10PM q10QM q10C16 q10K16 := mkDagCfg q10B q10tp (by decide +kernel)
def q10P : List (List Nat) := [[0,1]]
def q10d6 : List (List Nat) := [[w4,w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q10l6 : LevelN true q10T 6 q10d6 := levelStep_fast (nl := 0) (nx := []) (decHints q10P 6 [98750759230]) q10cfg (LevelN_nil true q10T 5) rfl rfl (by decide +kernel)
theorem q10L : LowN true q10R q10T 7 := lowSearch q10B q10l6 (by decide +kernel)

def q11T : Nat := 16493559407081481444
def q11R : List Nat := [0,1,2]
def q11E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,5,1)]
theorem q11B : baseOK q11T q11R q11E = true := by decide +kernel
def q11Z : List SliceD := []
theorem q11Zok : ∀ a ∈ q11Z, SliceProp true q11R q11T a := sliceEnd
def q11C : List (Nat × List (Nat × Nat × Nat)) := []
def q11t : Tabs := (q11C.map (mkCut true q11Z),[],[[]],[2,5,6,7],[0,1,3,4])
theorem q11tp : TabsP true q11R q11T q11t := mkTabsP (cutsGood q11Zok (by decide +kernel)) (by decide +kernel)
def q11PM := q11t.mts.map (2 ^ ·)
def q11QM := q11t.xts.map (2 ^ ·)
def q11C16 := toC16 q11t.cuts
def q11K16 := toC16 (q11t.kws.map mkKwM)
theorem q11cfg : DagCfg true q11R q11T q11E q11t 0 0 15 4 4 16 4369 65535 q11PM q11QM q11C16 q11K16 := mkDagCfg q11B q11tp (by decide +kernel)
def q11d2 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q11l2 : LevelN true q11T 2 q11d2 := levelStep_fast (nl := 0) (nx := []) [] q11cfg (LevelN_nil true q11T 1) rfl rfl (by decide +kernel)
theorem q11L : LowN true q11R q11T 3 := lowSearch q11B q11l2 (by decide +kernel)

def q12T : Nat := 8536140394893047414
def q12R : List Nat := [0,1,2]
def q12E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,4,0)]
theorem q12B : baseOK q12T q12R q12E = true := by decide +kernel
def q12d3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q12l3 : LevelN true q12T 3 q12d3 := spareStocksLevel (ws := spareWitnesses [8]) (by decide +kernel)
theorem q12L : LowN true q12R q12T 4 := lowSearch q12B q12l3 (by decide +kernel)

def q13T : Nat := 7957419012188434030
def q13R : List Nat := [0,1,2]
def q13E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,3,7)]
theorem q13B : baseOK q13T q13R q13E = true := by decide +kernel
def q13d3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q13l3 : LevelN true q13T 3 q13d3 := spareStocksLevel (ws := spareWitnesses [9]) (by decide +kernel)
theorem q13L : LowN true q13R q13T 4 := lowSearch q13B q13l3 (by decide +kernel)

def q14T : Nat := 9182416802816098158
def q14R : List Nat := [0,1,2,3]
def q14E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,3,7),(3,8,0)]
theorem q14B : baseOK q14T q14R q14E = true := by decide +kernel
def q14d4 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q14l4 : LevelN true q14T 4 q14d4 := spareStocksLevel (ws := spareWitnesses [10]) (by decide +kernel)
theorem q14L : LowN true q14R q14T 5 := lowSearch q14B q14l4 (by decide +kernel)

def q15T : Nat := 4263285049826884394
def q15R : List Nat := [0,1,2,3]
def q15E : List (Nat × Nat × Nat) := [(0,1,0),(1,5,7),(2,3,7),(3,8,0)]
theorem q15B : baseOK q15T q15R q15E = true := by decide +kernel
def q15Z : List SliceD := []
theorem q15Zok : ∀ a ∈ q15Z, SliceProp true q15R q15T a := sliceEnd
def q15C : List (Nat × List (Nat × Nat × Nat)) := []
def q15t : Tabs := (q15C.map (mkCut true q15Z),[],[[]],[1,3,5,8,9,11,12,13],[0,2,4,6,7,10,14,15])
theorem q15tp : TabsP true q15R q15T q15t := mkTabsP (cutsGood q15Zok (by decide +kernel)) (by decide +kernel)
def q15PM := q15t.mts.map (2 ^ ·)
def q15QM := q15t.xts.map (2 ^ ·)
def q15C16 := toC16 q15t.cuts
def q15K16 := toC16 (q15t.kws.map mkKwM)
theorem q15cfg : DagCfg true q15R q15T q15E q15t 0 0 255 8 8 256 (z7 8 8) (2 ^ 64 - 1) q15PM q15QM q15C16 q15K16 := mkDagCfg q15B q15tp (by decide +kernel)
def q15d3 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q15l3 : LevelN true q15T 3 q15d3 := levelStep_fast (nl := 0) (nx := []) [] q15cfg (LevelN_nil true q15T 2) rfl rfl (by decide +kernel)
theorem q15L : LowN true q15R q15T 4 := lowSearch q15B q15l3 (by decide +kernel)

def q16T : Nat := 2748926567846913574
def q16R : List Nat := [0,1,2]
def q16E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,2,6)]
theorem q16B : baseOK q16T q16R q16E = true := by decide +kernel
def q16d3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q16l3 : LevelN true q16T 3 q16d3 := spareStocksLevel (ws := spareWitnesses [11]) (by decide +kernel)
theorem q16L : LowN true q16R q16T 4 := lowSearch q16B q16l3 (by decide +kernel)

def q17T : Nat := 2787207748804028078
def q17R : List Nat := [0,1,2,3]
def q17E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6),(3,3,11)]
theorem q17B : baseOK q17T q17R q17E = true := by decide +kernel
def q17d4 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q17l4 : LevelN true q17T 4 q17d4 := spareStocksLevel (ws := spareWitnesses [12]) (by decide +kernel)
theorem q17L : LowN true q17R q17T 5 := lowSearch q17B q17l4 (by decide +kernel)

def q18T : Nat := 3973924358474577702
def q18R : List Nat := [0,1,2,3]
def q18E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,2,6),(3,8,0)]
theorem q18B : baseOK q18T q18R q18E = true := by decide +kernel
def q18d4 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q18l4 : LevelN true q18T 4 q18d4 := spareStocksLevel (ws := spareWitnesses [13]) (by decide +kernel)
theorem q18L : LowN true q18R q18T 5 := lowSearch q18B q18l4 (by decide +kernel)

def q19T : Nat := 14429753386658220096
def q19R : List Nat := [0,1,2,3]
def q19E : List (Nat × Nat × Nat) := [(0,6,7),(1,6,4),(2,6,2),(3,11,3)]
theorem q19B : baseOK q19T q19R q19E = true := by decide +kernel
def q19Z : List SliceD := []
theorem q19Zok : ∀ a ∈ q19Z, SliceProp true q19R q19T a := sliceEnd
def q19C : List (Nat × List (Nat × Nat × Nat)) := []
def q19t : Tabs := (q19C.map (mkCut true q19Z),[],[[]],[6,11,14,15],[0,1,2,3,4,5,7,8,9,10,12,13])
theorem q19tp : TabsP true q19R q19T q19t := mkTabsP (cutsGood q19Zok (by decide +kernel)) (by decide +kernel)
def q19PM := q19t.mts.map (2 ^ ·)
def q19QM := q19t.xts.map (2 ^ ·)
def q19C16 := toC16 q19t.cuts
def q19K16 := toC16 (q19t.kws.map mkKwM)
theorem q19cfg : DagCfg true q19R q19T q19E q19t 0 0 4095 4 12 4096 (z7 12 4) (2 ^ 48 - 1) q19PM q19QM q19C16 q19K16 := mkDagCfg q19B q19tp (by decide +kernel)
def q19d3 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q19l3 : LevelN true q19T 3 q19d3 := levelStep_fast (nl := 0) (nx := []) [] q19cfg (LevelN_nil true q19T 2) rfl rfl (by decide +kernel)
theorem q19L : LowN true q19R q19T 4 := lowSearch q19B q19l3 (by decide +kernel)

def q20T : Nat := 4016971922339210926
def q20R : List Nat := [0,1,2,3,4]
def q20E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6),(3,3,11),(4,16,0)]
theorem q20B : baseOK q20T q20R q20E = true := by decide +kernel
theorem q20s0 : SliceProp true q20R q20T (5570645,3,[1,2,4],false) := mkSlice (w := 0) q20B q0B q0L (by decide +kernel)
theorem q20s1 : SliceProp true q20R q20T (52428,3,[0,2,3],true) := mkSlice (w := 2) q20B q11B q11L (by decide +kernel)
theorem q20s2 : SliceProp true q20R q20T (3435921408,3,[0,2,3],true) := mkSlice (w := 18) q20B q11B q11L (by decide +kernel)
theorem q20s3 : SliceProp true q20R q20T (251662080,4,[0,1,4],false) := mkSlice (w := 8) q20B q12B q12L (by decide +kernel)
theorem q20s4 : SliceProp true q20R q20T (3855,4,[0,1,3],false) := mkSlice (w := 0) q20B q13B q13L (by decide +kernel)
theorem q20s5 : SliceProp true q20R q20T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) q20B q14B q14L (by decide +kernel)
theorem q20s6 : SliceProp true q20R q20T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) q20B q15B q15L (by decide +kernel)
theorem q20s7 : SliceProp true q20R q20T (65280,4,[0,1,2],false) := mkSlice (w := 8) q20B q16B q16L (by decide +kernel)
theorem q20s8 : SliceProp true q20R q20T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) q20B q18B q18L (by decide +kernel)
theorem q20s9 : SliceProp true q20R q20T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q20B q17B q17L (by decide +kernel)
theorem q20s10 : SliceProp true q20R q20T (4294901760,4,[0,1,2,3],true) := mkSlice (w := 16) q20B q19B q19L (by decide +kernel)
def q20Z : List SliceD := [(5570645,3,[1,2,4],false),(52428,3,[0,2,3],true),(3435921408,3,[0,2,3],true),(251662080,4,[0,1,4],false),(3855,4,[0,1,3],false),(252645135,5,[0,1,3,4],false),(4042322160,4,[0,1,3,4],false),(65280,4,[0,1,2],false),(4278255360,5,[0,1,2,4],false),(65535,5,[0,1,2,3],false),(4294901760,4,[0,1,2,3],true)]
theorem q20Zok : ∀ a ∈ q20Z, SliceProp true q20R q20T a := (sliceCons q20s0 (sliceCons q20s1 (sliceCons q20s2 (sliceCons q20s3 (sliceCons q20s4 (sliceCons q20s5 (sliceCons q20s6 (sliceCons q20s7 (sliceCons q20s8 (sliceCons q20s9 (sliceCons q20s10 sliceEnd)))))))))))
def q20C := unpackCutData 11 [5,0,8,9,3,4,1,6,10,7,2]
def q20t : Tabs := (q20C.map (mkCut true q20Z),[],[[]],[1,2,3,5,7,9,10,13,16,17,18,19,20,21,23,24,25,26,28,29],[0,4,6,8,11,12,14,15,22,27,30,31])
theorem q20tp : TabsP true q20R q20T q20t := mkTabsP (cutsGood q20Zok (by decide +kernel)) (by decide +kernel)
def q20PM := q20t.mts.map (2 ^ ·)
def q20QM := q20t.xts.map (2 ^ ·)
def q20C16 := toC16 q20t.cuts
def q20K16 := toC16 (q20t.kws.map mkKwM)
theorem q20cfg : DagCfg true q20R q20T q20E q20t 11 11 4095 20 12 4096 (z7 12 20) (2 ^ 240 - 1) q20PM q20QM q20C16 q20K16 := mkDagCfg q20B q20tp (by decide +kernel)
def q20P : List (List Nat) := [[0,1,2,4,3,5,6,7,8,9]]
def q20W : Array Nat := #[w4,w1,w2,w5,w0,w137,w70,w79,12587190073825341102,w41,w23,6196747256691901644,w138,6148895926524396612,w8,18446650250148948650,w22]
def q20d3 : List (List Nat) := maskRows q20W [0,1,7] [485,19474,1771]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q20l3 : LevelN true q20T 3 q20d3 := levelStep_fast (nl := 0) (nx := []) [] q20cfg (LevelN_nil true q20T 2) rfl rfl (by decide +kernel)
def q20x3 := toC16 q20d3
theorem q20n3 : 3 = q20d3.length := rfl
def q20d4 : List (List Nat) := maskRows q20W [0,1,2,3,4] [271,5959,443,6571,4243,303,471]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q20l4 : LevelN true q20T 4 q20d4 := levelStep_fast (nl := 3) (nx := q20x3) [3,3,4,5,4] q20cfg q20l3 q20n3 rfl (by decide +kernel)
def q20x4 := toC16 q20d4
theorem q20n4 : 7 = q20d4.length := rfl
def q20h5 : Array Nat := #[267,1052,541,4126,799]
def q20d5_0 : List (List Nat) := maskRows q20W [0,1,2,3,4] [511,335,251,367,215]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q20l5_0 : LevelN true q20T 5 q20d5_0 := levelStep_fast (nl := 7) (nx := q20x4) (deltaRead 3 0 (hExpand q20h5 3 4 8 16 [0x5ea5940c1efc1ca60be9ebe0c1307aed1e70cdf4c60e4af0])) q20cfg q20l4 q20n4 rfl (by decide +kernel)
def q20d5_1 : List (List Nat) := maskRows q20W [0,1,4] [567,2487]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q20l5_1 : LevelN true q20T 5 q20d5_1 := spareStocksLevel (ws := spareWitnesses [14,15]) (by decide +kernel)
def q20d5 := (q20d5_0 ++ q20d5_1)
theorem q20l5 : LevelN true q20T 5 q20d5 := (LevelN_append q20l5_0 q20l5_1)
def q20x5 := toC16 q20d5
theorem q20n5 : 7 = q20d5.length := rfl
def q20d6 : List (List Nat) := [[w4,w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q20l6 : LevelN true q20T 6 q20d6 := levelStep_fast (nl := 7) (nx := q20x5) (decHints q20P 24 [593917827316989968,3624488013923918]) q20cfg q20l5 q20n5 rfl (by decide +kernel)
theorem q20L : LowN true q20R q20T 7 := lowSearch q20B q20l6 (by decide +kernel)

def q21T : Nat := 3327647950551526958
def q21R : List Nat := [0,1,2]
def q21E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6)]
theorem q21B : baseOK q21T q21R q21E = true := by decide +kernel
def q21Z : List SliceD := []
theorem q21Zok : ∀ a ∈ q21Z, SliceProp true q21R q21T a := sliceEnd
def q21C : List (Nat × List (Nat × Nat × Nat)) := []
def q21t : Tabs := (q21C.map (mkCut true q21Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem q21tp : TabsP true q21R q21T q21t := mkTabsP (cutsGood q21Zok (by decide +kernel)) (by decide +kernel)
def q21PM := q21t.mts.map (2 ^ ·)
def q21QM := q21t.xts.map (2 ^ ·)
def q21C16 := toC16 q21t.cuts
def q21K16 := toC16 (q21t.kws.map mkKwM)
theorem q21cfg : DagCfg true q21R q21T q21E q21t 0 0 15 4 4 16 4369 65535 q21PM q21QM q21C16 q21K16 := mkDagCfg q21B q21tp (by decide +kernel)
def q21d2 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q21l2 : LevelN true q21T 2 q21d2 := levelStep_fast (nl := 0) (nx := []) [] q21cfg (LevelN_nil true q21T 1) rfl rfl (by decide +kernel)
theorem q21L : LowN true q21R q21T 3 := lowSearch q21B q21l2 (by decide +kernel)

def q22T : Nat := 9164402129424514862
def q22R : List Nat := [0,1,2,3]
def q22E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6),(3,8,0)]
theorem q22B : baseOK q22T q22R q22E = true := by decide +kernel
def q22d4 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q22l4 : LevelN true q22T 4 q22d4 := spareStocksLevel (ws := spareWitnesses [16]) (by decide +kernel)
theorem q22L : LowN true q22R q22T 5 := lowSearch q22B q22l4 (by decide +kernel)

def q23T : Nat := 8607073171372406642
def q23R : List Nat := [0,1,2,3]
def q23E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,4,0),(3,8,0)]
theorem q23B : baseOK q23T q23R q23E = true := by decide +kernel
theorem q23s0 : SliceProp true q23R q23T (3855,3,[0,1,3],false) := mkSlice (w := 0) q23B q0B q0L (by decide +kernel)
def q23Z : List SliceD := [(3855,3,[0,1,3],false)]
theorem q23Zok : ∀ a ∈ q23Z, SliceProp true q23R q23T a := (sliceCons q23s0 sliceEnd)
def q23C := unpackCutData 1 [0]
def q23t : Tabs := (q23C.map (mkCut true q23Z),[],[[]],[1,4,5,6,8,9,10,12,13,14],[0,2,3,7,11,15])
theorem q23tp : TabsP true q23R q23T q23t := mkTabsP (cutsGood q23Zok (by decide +kernel)) (by decide +kernel)
def q23PM := q23t.mts.map (2 ^ ·)
def q23QM := q23t.xts.map (2 ^ ·)
def q23C16 := toC16 q23t.cuts
def q23K16 := toC16 (q23t.kws.map mkKwM)
theorem q23cfg : DagCfg true q23R q23T q23E q23t 1 1 63 10 6 64 (z7 6 10) (2 ^ 60 - 1) q23PM q23QM q23C16 q23K16 := mkDagCfg q23B q23tp (by decide +kernel)
def q23d3 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q23l3 : LevelN true q23T 3 q23d3 := levelStep_fast (nl := 0) (nx := []) [0] q23cfg (LevelN_nil true q23T 2) rfl rfl (by decide +kernel)
theorem q23L : LowN true q23R q23T 4 := lowSearch q23B q23l3 (by decide +kernel)

def q24T : Nat := 8286186801584829182
def q24R : List Nat := [0,1,2,3]
def q24E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,2,10)]
theorem q24B : baseOK q24T q24R q24E = true := by decide +kernel
def q24d4 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q24l4 : LevelN true q24T 4 q24d4 := spareStocksLevel (ws := spareWitnesses [17]) (by decide +kernel)
theorem q24L : LowN true q24R q24T 5 := lowSearch q24B q24l4 (by decide +kernel)

def q25T : Nat := 8646756246835131134
def q25R : List Nat := [0,1,2,3,4]
def q25E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,2,10),(4,16,0)]
theorem q25B : baseOK q25T q25R q25E = true := by decide +kernel
def q25d5 : List (List Nat) := [[w4,w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q25l5 : LevelN true q25T 5 q25d5 := spareStocksLevel (ws := spareWitnesses [18]) (by decide +kernel)
theorem q25L : LowN true q25R q25T 6 := lowSearch q25B q25l5 (by decide +kernel)

def q26T : Nat := 13599952493558414524
def q26R : List Nat := [0,1,2]
def q26E : List (Nat × Nat × Nat) := [(0,7,6),(1,2,0),(2,2,6)]
theorem q26B : baseOK q26T q26R q26E = true := by decide +kernel
def q26d3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l3 : LevelN true q26T 3 q26d3 := spareStocksLevel (ws := spareWitnesses [19]) (by decide +kernel)
theorem q26L : LowN true q26R q26T 4 := lowSearch q26B q26l3 (by decide +kernel)

def q27T : Nat := 13311717719293081788
def q27R : List Nat := [0,1,2,3]
def q27E : List (Nat × Nat × Nat) := [(0,7,6),(1,2,0),(2,2,6),(3,2,10)]
theorem q27B : baseOK q27T q27R q27E = true := by decide +kernel
def q27d4 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q27l4 : LevelN true q27T 4 q27d4 := spareStocksLevel (ws := spareWitnesses [20]) (by decide +kernel)
theorem q27L : LowN true q27R q27T 5 := lowSearch q27B q27l4 (by decide +kernel)

def q28T : Nat := 4051049678932293688
def q28R : List Nat := [0,1,2]
def q28E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,3,7)]
theorem q28B : baseOK q28T q28R q28E = true := by decide +kernel
def q28d3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q28l3 : LevelN true q28T 3 q28d3 := spareStocksLevel (ws := spareWitnesses [21]) (by decide +kernel)
theorem q28L : LowN true q28R q28T 4 := lowSearch q28B q28l3 (by decide +kernel)

def q29T : Nat := 9167216922141949752
def q29R : List Nat := [0,1,2,3]
def q29E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,3,7),(3,8,0)]
theorem q29B : baseOK q29T q29R q29E = true := by decide +kernel
theorem q29s0 : SliceProp true q29R q29T (170,3,[1,2],false) := mkSlice (w := 1) q29B q1B q1L (by decide +kernel)
theorem q29s1 : SliceProp true q29R q29T (43690,4,[1,2,3],false) := mkSlice (w := 1) q29B q12B q12L (by decide +kernel)
theorem q29s2 : SliceProp true q29R q29T (52428,3,[0,2,3],false) := mkSlice (w := 2) q29B q0B q0L (by decide +kernel)
theorem q29s3 : SliceProp true q29R q29T (255,4,[0,1,2],false) := mkSlice (w := 0) q29B q28B q28L (by decide +kernel)
def q29Z : List SliceD := [(170,3,[1,2],false),(43690,4,[1,2,3],false),(52428,3,[0,2,3],false),(255,4,[0,1,2],false)]
theorem q29Zok : ∀ a ∈ q29Z, SliceProp true q29R q29T a := (sliceCons q29s0 (sliceCons q29s1 (sliceCons q29s2 (sliceCons q29s3 sliceEnd))))
def q29C := unpackCutData 4 [1,3,2,0]
def q29t : Tabs := (q29C.map (mkCut true q29Z),[],[[]],[3,4,5,8,9,10,11,12,13,14],[0,1,2,6,7,15])
theorem q29tp : TabsP true q29R q29T q29t := mkTabsP (cutsGood q29Zok (by decide +kernel)) (by decide +kernel)
def q29PM := q29t.mts.map (2 ^ ·)
def q29QM := q29t.xts.map (2 ^ ·)
def q29C16 := toC16 q29t.cuts
def q29K16 := toC16 (q29t.kws.map mkKwM)
theorem q29cfg : DagCfg true q29R q29T q29E q29t 4 4 63 10 6 64 (z7 6 10) (2 ^ 60 - 1) q29PM q29QM q29C16 q29K16 := mkDagCfg q29B q29tp (by decide +kernel)
def q29P : List (List Nat) := [[0,15,1]]
def q29d4 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q29l4 : LevelN true q29T 4 q29d4 := spareStocksLevel (ws := spareWitnesses [22]) (by decide +kernel)
def q29x4 := toC16 q29d4
theorem q29n4 : 1 = q29d4.length := rfl
def q29d5 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q29l5 : LevelN true q29T 5 q29d5 := levelStep_fast (nl := 1) (nx := q29x4) (decHints q29P 9 [7559412572192]) q29cfg q29l4 q29n4 rfl (by decide +kernel)
theorem q29L : LowN true q29R q29T 6 := lowSearch q29B q29l5 (by decide +kernel)

def q30T : Nat := 4105093699107043576
def q30R : List Nat := [0,1,2,3]
def q30E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0),(3,6,14)]
theorem q30B : baseOK q30T q30R q30E = true := by decide +kernel
def q30d4 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q30l4 : LevelN true q30T 4 q30d4 := spareStocksLevel (ws := spareWitnesses [23]) (by decide +kernel)
theorem q30L : LowN true q30R q30T 5 := lowSearch q30B q30l4 (by decide +kernel)

def q31T : Nat := 9223153201828542712
def q31R : List Nat := [0,1,2,3,4]
def q31E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0),(3,6,14),(4,16,0)]
theorem q31B : baseOK q31T q31R q31E = true := by decide +kernel
theorem q31s0 : SliceProp true q31R q31T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) q31B q14B q14L (by decide +kernel)
theorem q31s1 : SliceProp true q31R q31T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) q31B q22B q22L (by decide +kernel)
theorem q31s2 : SliceProp true q31R q31T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) q31B q29B q29L (by decide +kernel)
theorem q31s3 : SliceProp true q31R q31T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q31B q30B q30L (by decide +kernel)
def q31Z : List SliceD := [(2863311530,5,[1,2,3,4],false),(3435973836,5,[0,2,3,4],false),(4278255360,6,[0,1,2,4],false),(65535,5,[0,1,2,3],false)]
theorem q31Zok : ∀ a ∈ q31Z, SliceProp true q31R q31T a := (sliceCons q31s0 (sliceCons q31s1 (sliceCons q31s2 (sliceCons q31s3 sliceEnd))))
def q31C := unpackCutData 4 [0,1,2,3]
def q31t : Tabs := (q31C.map (mkCut true q31Z),[],[[]],[3,4,5,6,7,11,12,13,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30],[0,1,2,8,9,10,14,15,31])
theorem q31tp : TabsP true q31R q31T q31t := mkTabsP (cutsGood q31Zok (by decide +kernel)) (by decide +kernel)
def q31PM := q31t.mts.map (2 ^ ·)
def q31QM := q31t.xts.map (2 ^ ·)
def q31C16 := toC16 q31t.cuts
def q31K16 := toC16 (q31t.kws.map mkKwM)
theorem q31cfg : DagCfg true q31R q31T q31E q31t 4 4 511 23 9 512 (z7 9 23) (2 ^ 207 - 1) q31PM q31QM q31C16 q31K16 := mkDagCfg q31B q31tp (by decide +kernel)
def q31P : List (List Nat) := [[0]]
def q31d6 : List (List Nat) := [[w4,w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6 : LevelN true q31T 6 q31d6 := levelStep_fast (nl := 0) (nx := []) (decHints q31P 1 [7678]) q31cfg (LevelN_nil true q31T 5) rfl rfl (by decide +kernel)
theorem q31L : LowN true q31R q31T 7 := lowSearch q31B q31l6 (by decide +kernel)

def q32T : Nat := 5714029216392826700
def q32R : List Nat := [0,1,2,3]
def q32E : List (Nat × Nat × Nat) := [(0,6,7),(1,2,0),(2,3,7),(3,8,0)]
theorem q32B : baseOK q32T q32R q32E = true := by decide +kernel
def q32Z : List SliceD := []
theorem q32Zok : ∀ a ∈ q32Z, SliceProp true q32R q32T a := sliceEnd
def q32C : List (Nat × List (Nat × Nat × Nat)) := []
def q32t : Tabs := (q32C.map (mkCut true q32Z),[],[[]],[2,3,6,8,9,10,11,14],[0,1,4,5,7,12,13,15])
theorem q32tp : TabsP true q32R q32T q32t := mkTabsP (cutsGood q32Zok (by decide +kernel)) (by decide +kernel)
def q32PM := q32t.mts.map (2 ^ ·)
def q32QM := q32t.xts.map (2 ^ ·)
def q32C16 := toC16 q32t.cuts
def q32K16 := toC16 (q32t.kws.map mkKwM)
theorem q32cfg : DagCfg true q32R q32T q32E q32t 0 0 255 8 8 256 (z7 8 8) (2 ^ 64 - 1) q32PM q32QM q32C16 q32K16 := mkDagCfg q32B q32tp (by decide +kernel)
def q32d3 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q32l3 : LevelN true q32T 3 q32d3 := levelStep_fast (nl := 0) (nx := []) [] q32cfg (LevelN_nil true q32T 2) rfl rfl (by decide +kernel)
theorem q32L : LowN true q32R q32T 4 := lowSearch q32B q32l3 (by decide +kernel)

def q33T : Nat := 5750899689571437772
def q33R : List Nat := [0,1,2,3,4]
def q33E : List (Nat × Nat × Nat) := [(0,14,15),(1,2,0),(2,11,15),(3,7,15),(4,16,0)]
theorem q33B : baseOK q33T q33R q33E = true := by decide +kernel
theorem q33s0 : SliceProp true q33R q33T (2863311530,4,[1,2,3,4],false) := mkSlice (w := 1) q33B q15B q15L (by decide +kernel)
def q33Z : List SliceD := [(2863311530,4,[1,2,3,4],false)]
theorem q33Zok : ∀ a ∈ q33Z, SliceProp true q33R q33T a := (sliceCons q33s0 sliceEnd)
def q33C := unpackCutData 1 [0]
def q33t : Tabs := (q33C.map (mkCut true q33Z),[],[[]],[2,3,6,7,10,11,14,16,17,18,19,22,23,24,25,26,27,30],[0,1,4,5,8,9,12,13,15,20,21,28,29,31])
theorem q33tp : TabsP true q33R q33T q33t := mkTabsP (cutsGood q33Zok (by decide +kernel)) (by decide +kernel)
def q33PM := q33t.mts.map (2 ^ ·)
def q33QM := q33t.xts.map (2 ^ ·)
def q33C16 := toC16 q33t.cuts
def q33K16 := toC16 (q33t.kws.map mkKwM)
theorem q33cfg : DagCfg true q33R q33T q33E q33t 1 1 16383 18 14 16384 (z7 14 18) (2 ^ 252 - 1) q33PM q33QM q33C16 q33K16 := mkDagCfg q33B q33tp (by decide +kernel)
def q33d4 : List (List Nat) := [[w4,w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q33l4 : LevelN true q33T 4 q33d4 := levelStep_fast (nl := 0) (nx := []) [0] q33cfg (LevelN_nil true q33T 3) rfl rfl (by decide +kernel)
theorem q33L : LowN true q33R q33T 5 := lowSearch q33B q33l4 (by decide +kernel)

def q34T : Nat := 5492223550258957368
def q34R : List Nat := [0,1,2,3]
def q34E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,3,7),(3,4,12)]
theorem q34B : baseOK q34T q34R q34E = true := by decide +kernel
theorem q34s0 : SliceProp true q34R q34T (20560,3,[1,3],true) := mkSlice (w := 4) q34B q1B q1L (by decide +kernel)
theorem q34s1 : SliceProp true q34R q34T (21845,4,[1,2,3],false) := mkSlice (w := 0) q34B q7B q7L (by decide +kernel)
theorem q34s2 : SliceProp true q34R q34T (170,3,[1,2],false) := mkSlice (w := 1) q34B q1B q1L (by decide +kernel)
theorem q34s3 : SliceProp true q34R q34T (43690,4,[1,2,3],false) := mkSlice (w := 1) q34B q16B q16L (by decide +kernel)
theorem q34s4 : SliceProp true q34R q34T (52428,3,[0,2,3],false) := mkSlice (w := 2) q34B q0B q0L (by decide +kernel)
theorem q34s5 : SliceProp true q34R q34T (61680,4,[0,1,3],true) := mkSlice (w := 4) q34B q26B q26L (by decide +kernel)
theorem q34s6 : SliceProp true q34R q34T (255,4,[0,1,2],false) := mkSlice (w := 0) q34B q28B q28L (by decide +kernel)
def q34Z : List SliceD := [(20560,3,[1,3],true),(21845,4,[1,2,3],false),(170,3,[1,2],false),(43690,4,[1,2,3],false),(52428,3,[0,2,3],false),(61680,4,[0,1,3],true),(255,4,[0,1,2],false)]
theorem q34Zok : ∀ a ∈ q34Z, SliceProp true q34R q34T a := (sliceCons q34s0 (sliceCons q34s1 (sliceCons q34s2 (sliceCons q34s3 (sliceCons q34s4 (sliceCons q34s5 (sliceCons q34s6 sliceEnd)))))))
def q34C := unpackCutData 7 [1,3,0,2,5,6,4]
def q34t : Tabs := (q34C.map (mkCut true q34Z),[],[[]],[3,4,5,10,11,14],[0,1,2,6,7,8,9,12,13,15])
theorem q34tp : TabsP true q34R q34T q34t := mkTabsP (cutsGood q34Zok (by decide +kernel)) (by decide +kernel)
def q34PM := q34t.mts.map (2 ^ ·)
def q34QM := q34t.xts.map (2 ^ ·)
def q34C16 := toC16 q34t.cuts
def q34K16 := toC16 (q34t.kws.map mkKwM)
theorem q34cfg : DagCfg true q34R q34T q34E q34t 7 7 1023 6 10 1024 (z7 10 6) (2 ^ 60 - 1) q34PM q34QM q34C16 q34K16 := mkDagCfg q34B q34tp (by decide +kernel)
def q34P : List (List Nat) := [[0,1,2,82,3,4,5,6,7,8]]
def q34W : Array Nat := #[w1,w0,w2,w4,w7,w8,w14,w18,w17,w16,w11]
def q34d5_0 : List (List Nat) := maskRows q34W [0,1,2] [47,55]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q34l5_0 : LevelN true q34T 5 q34d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints q34P 11 [72092846595834366,94]) q34cfg (LevelN_nil true q34T 4) rfl rfl (by decide +kernel)
def q34d5_1 : List (List Nat) := maskRows q34W [3,0,1] [703,799,367,991,1087]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q34l5_1 : LevelN true q34T 5 q34d5_1 := spareStocksLevel (ws := spareWitnesses [24,25,26,27,28]) (by decide +kernel)
def q34d5 := (q34d5_0 ++ q34d5_1)
theorem q34l5 : LevelN true q34T 5 q34d5 := (LevelN_append q34l5_0 q34l5_1)
def q34x5 := toC16 q34d5
theorem q34n5 : 7 = q34d5.length := rfl
def q34d6 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q34l6 : LevelN true q34T 6 q34d6 := levelStep_fast (nl := 7) (nx := q34x5) (decHints q34P 18 [9733986705140146208,102625]) q34cfg q34l5 q34n5 rfl (by decide +kernel)
theorem q34L : LowN true q34R q34T 7 := lowSearch q34B q34l6 (by decide +kernel)

def q35T : Nat := 13310591802206107832
def q35R : List Nat := [0,1,2]
def q35E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0)]
theorem q35B : baseOK q35T q35R q35E = true := by decide +kernel
def q35Z : List SliceD := []
theorem q35Zok : ∀ a ∈ q35Z, SliceProp true q35R q35T a := sliceEnd
def q35C : List (Nat × List (Nat × Nat × Nat)) := []
def q35t : Tabs := (q35C.map (mkCut true q35Z),[],[[]],[3,4,5,7],[0,1,2,6])
theorem q35tp : TabsP true q35R q35T q35t := mkTabsP (cutsGood q35Zok (by decide +kernel)) (by decide +kernel)
def q35PM := q35t.mts.map (2 ^ ·)
def q35QM := q35t.xts.map (2 ^ ·)
def q35C16 := toC16 q35t.cuts
def q35K16 := toC16 (q35t.kws.map mkKwM)
theorem q35cfg : DagCfg true q35R q35T q35E q35t 0 0 15 4 4 16 4369 65535 q35PM q35QM q35C16 q35K16 := mkDagCfg q35B q35tp (by decide +kernel)
def q35d2 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q35l2 : LevelN true q35T 2 q35d2 := levelStep_fast (nl := 0) (nx := []) [] q35cfg (LevelN_nil true q35T 1) rfl rfl (by decide +kernel)
theorem q35L : LowN true q35R q35T 3 := lowSearch q35B q35l2 (by decide +kernel)

def q36T : Nat := 12718359414457806976
def q36R : List Nat := [0,1,2,3]
def q36E : List (Nat × Nat × Nat) := [(0,7,6),(1,7,5),(2,7,3),(3,12,4)]
theorem q36B : baseOK q36T q36R q36E = true := by decide +kernel
def q36Z : List SliceD := []
theorem q36Zok : ∀ a ∈ q36Z, SliceProp true q36R q36T a := sliceEnd
def q36C : List (Nat × List (Nat × Nat × Nat)) := []
def q36t : Tabs := (q36C.map (mkCut true q36Z),[],[[]],[7,12,13,15],[0,1,2,3,4,5,6,8,9,10,11,14])
theorem q36tp : TabsP true q36R q36T q36t := mkTabsP (cutsGood q36Zok (by decide +kernel)) (by decide +kernel)
def q36PM := q36t.mts.map (2 ^ ·)
def q36QM := q36t.xts.map (2 ^ ·)
def q36C16 := toC16 q36t.cuts
def q36K16 := toC16 (q36t.kws.map mkKwM)
theorem q36cfg : DagCfg true q36R q36T q36E q36t 0 0 4095 4 12 4096 (z7 12 4) (2 ^ 48 - 1) q36PM q36QM q36C16 q36K16 := mkDagCfg q36B q36tp (by decide +kernel)
def q36d3 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l3 : LevelN true q36T 3 q36d3 := levelStep_fast (nl := 0) (nx := []) [] q36cfg (LevelN_nil true q36T 2) rfl rfl (by decide +kernel)
theorem q36L : LowN true q36R q36T 4 := lowSearch q36B q36l3 (by decide +kernel)

def q37T : Nat := 5728381055774182456
def q37R : List Nat := [0,1,2,3,4]
def q37E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,3,7),(3,4,12),(4,16,0)]
theorem q37B : baseOK q37T q37R q37E = true := by decide +kernel
theorem q37s0 : SliceProp true q37R q37T (286331153,3,[2,3,4],false) := mkSlice (w := 0) q37B q0B q0L (by decide +kernel)
theorem q37s1 : SliceProp true q37R q37T (20560,3,[1,3],true) := mkSlice (w := 4) q37B q1B q1L (by decide +kernel)
theorem q37s2 : SliceProp true q37R q37T (1347440720,4,[1,3,4],true) := mkSlice (w := 4) q37B q2B q2L (by decide +kernel)
theorem q37s3 : SliceProp true q37R q37T (21845,4,[1,2,3],false) := mkSlice (w := 0) q37B q7B q7L (by decide +kernel)
theorem q37s4 : SliceProp true q37R q37T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) q37B q8B q8L (by decide +kernel)
theorem q37s5 : SliceProp true q37R q37T (572662306,3,[2,3,4],false) := mkSlice (w := 1) q37B q0B q0L (by decide +kernel)
theorem q37s6 : SliceProp true q37R q37T (170,3,[1,2],false) := mkSlice (w := 1) q37B q1B q1L (by decide +kernel)
theorem q37s7 : SliceProp true q37R q37T (11141290,4,[1,2,4],false) := mkSlice (w := 1) q37B q12B q12L (by decide +kernel)
theorem q37s8 : SliceProp true q37R q37T (43690,4,[1,2,3],false) := mkSlice (w := 1) q37B q16B q16L (by decide +kernel)
theorem q37s9 : SliceProp true q37R q37T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) q37B q18B q18L (by decide +kernel)
theorem q37s10 : SliceProp true q37R q37T (13369548,3,[0,2,4],false) := mkSlice (w := 2) q37B q0B q0L (by decide +kernel)
theorem q37s11 : SliceProp true q37R q37T (52428,3,[0,2,3],false) := mkSlice (w := 2) q37B q0B q0L (by decide +kernel)
theorem q37s12 : SliceProp true q37R q37T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) q37B q23B q23L (by decide +kernel)
theorem q37s13 : SliceProp true q37R q37T (61680,4,[0,1,3],true) := mkSlice (w := 4) q37B q26B q26L (by decide +kernel)
theorem q37s14 : SliceProp true q37R q37T (4042260480,3,[0,1,3],true) := mkSlice (w := 20) q37B q35B q35L (by decide +kernel)
theorem q37s15 : SliceProp true q37R q37T (255,4,[0,1,2],false) := mkSlice (w := 0) q37B q28B q28L (by decide +kernel)
theorem q37s16 : SliceProp true q37R q37T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) q37B q29B q29L (by decide +kernel)
theorem q37s17 : SliceProp true q37R q37T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) q37B q32B q32L (by decide +kernel)
theorem q37s18 : SliceProp true q37R q37T (65535,7,[0,1,2,3],false) := mkSlice (w := 0) q37B q34B q34L (by decide +kernel)
theorem q37s19 : SliceProp true q37R q37T (4294901760,4,[0,1,2,3],true) := mkSlice (w := 16) q37B q36B q36L (by decide +kernel)
def q37Z : List SliceD := [(286331153,3,[2,3,4],false),(20560,3,[1,3],true),(1347440720,4,[1,3,4],true),(21845,4,[1,2,3],false),(1431655765,6,[1,2,3,4],false),(572662306,3,[2,3,4],false),(170,3,[1,2],false),(11141290,4,[1,2,4],false),(43690,4,[1,2,3],false),(2863311530,5,[1,2,3,4],false),(13369548,3,[0,2,4],false),(52428,3,[0,2,3],false),(3435973836,4,[0,2,3,4],false),(61680,4,[0,1,3],true),(4042260480,3,[0,1,3],true),(255,4,[0,1,2],false),(16711935,6,[0,1,2,4],false),(4278255360,4,[0,1,2,4],false),(65535,7,[0,1,2,3],false),(4294901760,4,[0,1,2,3],true)]
theorem q37Zok : ∀ a ∈ q37Z, SliceProp true q37R q37T a := (sliceCons q37s0 (sliceCons q37s1 (sliceCons q37s2 (sliceCons q37s3 (sliceCons q37s4 (sliceCons q37s5 (sliceCons q37s6 (sliceCons q37s7 (sliceCons q37s8 (sliceCons q37s9 (sliceCons q37s10 (sliceCons q37s11 (sliceCons q37s12 (sliceCons q37s13 (sliceCons q37s14 (sliceCons q37s15 (sliceCons q37s16 (sliceCons q37s17 (sliceCons q37s18 (sliceCons q37s19 sliceEnd))))))))))))))))))))
def q37C := unpackCutData 20 [2,9,4,16,7,8,12,18,0,13,3,10,17,1398,1458,15,19,5,724,738,1396,1324,1,11,2158,678,2058,2078,676,416778,14,1436,6,353956,354018,584404]
def q37t : Tabs := (q37C.map (mkCut true q37Z),[],[[]],[3,4,5,10,11,14,16,17,18,19,20,21,22,24,25,26,27,30],[0,1,2,6,7,8,9,12,13,15,23,28,29,31])
theorem q37tp : TabsP true q37R q37T q37t := mkTabsP (cutsGood q37Zok (by decide +kernel)) (by decide +kernel)
def q37PM := q37t.mts.map (2 ^ ·)
def q37QM := q37t.xts.map (2 ^ ·)
def q37C16 := toC16 q37t.cuts
def q37K16 := toC16 (q37t.kws.map mkKwM)
theorem q37cfg : DagCfg true q37R q37T q37E q37t 36 36 16383 18 14 16384 (z7 14 18) (2 ^ 252 - 1) q37PM q37QM q37C16 q37K16 := mkDagCfg q37B q37tp (by decide +kernel)
def q37W : Array Nat := #[w1,w2,w5,w0,w4,w8,w18,w7,w29,w17,w12,w11,w39,w16,w14,w139,w140,w13,w45,w42,w23,w21,w44,w46,w47,w30,w71,18446687487515413640,18446462809186172976,w72,w133,w118,w106,w79,w162,w107,w91,w59,w67,w73,w57,w52,w141,w63,w119,w48,w65,w41,w37]
def q37d5_0 : List (List Nat) := maskRows q37W [4,3,2] [147223,28895,247215,29295]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l5_0 : LevelN true q37T 5 q37d5_0 := levelStep_fast (nl := 0) (nx := []) [0,64,2,7,1,7,0] q37cfg (LevelN_nil true q37T 4) rfl rfl (by decide +kernel)
def q37d5_1 : List (List Nat) := maskRows q37W [0,1,3,5] [6663,4279,207475,370451,1090457,287,7483,15261,271,4455,4471]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l5_1 : LevelN true q37T 5 q37d5_1 := spareStocksLevel (ws := spareWitnesses (List.range' 65 11)) (by decide +kernel)
def q37d5 := (q37d5_0 ++ q37d5_1)
theorem q37l5 : LevelN true q37T 5 q37d5 := (LevelN_append q37l5_0 q37l5_1)
def q37x5 := toC16 q37d5
theorem q37n5 : 15 = q37d5.length := rfl
def q37h6 : Array Nat := #[26784,7329,262275,6308,5285,4231,2155,3183,1087]
def q37d6_0 : List (List Nat) := maskRows q37W [0,2,1,3,4] [439,319,311,10023,9903,9895,11583,17947,607,19579,975,635,783,1023,1055,541,815,735,22811,767]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l6_0 : LevelN true q37T 6 q37d6_0 := levelStep_fast (nl := 15) (nx := q37x5) (deltaRead 9 0 (hExpand q37h6 5 8 32 256 [0xffffffbfebfefafff917ff74c6958883e6a469a69a,0x3e4522fed7b590dfc445fffebc4497f3503ffa62269a69f5f,0x6224ad35b5be62c4c451cd980c0ffa8892915af6b304dfc455fffeb2b516a151320803124,0xa230b595337a88015155c4291af35cd359a8c1a35b4cd88c3e62166fe2009a880157f6b886ba,0x3b0afffffeffafefae5735cfaf1165ffcd9b5ff,0x3fff915ffd34d34f9d775cca68a9e5234d6d5e1657208cbf94dca611007,0x454445c270c544261242066cd9b3646715130990e4857fffc8c8fffffc49c541710c0aee1127,0x1745a64b2c4270956f52a94424b72a8938a83a6bb421c6e24ef9576ad6e4613])) q37cfg q37l5 q37n5 rfl (by decide +kernel)
def q37d6_1 : List (List Nat) := maskRows q37W [0,1,2,3,4,5] [26575,22927,26255,45327,38927,2143,879,1007,1327,1391,495,687,943,1711,815,2207,2271,2335,2399,23383,2463,2527,49303,1247,2591,67671,23951,25039,23451,135055,80655,45469,2783,2847,2911,2975]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l6_1 : LevelN true q37T 6 q37d6_1 := by apply spFour (ws := spareWitnesses (List.range' 29 36)) 9 <;> decide +kernel
def q37d6 := (q37d6_0 ++ q37d6_1)
theorem q37l6 : LevelN true q37T 6 q37d6 := (LevelN_append q37l6_0 q37l6_1)
def q37x6 := toC16 q37d6
theorem q37n6 : 56 = q37d6.length := rfl
def q37h7 : Array Nat := #[1048,793,538,32795,271]
def q37d7 : List (List Nat) := maskRows q37W [0,3,1,2,4] [271,1535,223,207,1567,1599,383,511,671,703,255,351,479,863,415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7 : LevelN true q37T 7 q37d7 := levelStep_fast (nl := 56) (nx := q37x6) (deltaRead 9 0 (hExpand q37h7 3 7 8 128 [0x1d865fffd9f568189685a26243110c4a68d04c420c442ffb0cbfff0a4104114d22ffca,0x72b28d141140c2ffd805d80601657945657fffffff8570cf,0x8305141140c2ed2b00980601145145a669da86a4b54d59b0d36b1ad361a6c31afffffff6b97b5e7,0x1830bfff9595944185fffff95e57ffffff9,0xf0617f0617fffffd8656015805d805ed8030bb00ad8af8457f95,0x194542c2b3e106997b0c9864c326196e1b64c284e83661b461d02c2c30b29b55b86d9074030e1858616c3a74130a9854c2f5ed3aff,0x3fec02ff6d57d854082082bffff6d98059584475ff6157db75e50,0xacaf6a17fffb7083a01891d7f1d5c36e530055ba5ee1b64c2941802c0046c2b76c2b005850c29a680a70da94c32,0x1b0cac8a098541c36c96dc20410585c84e820820c28b0ed09daa61cb0e55925b0e9bc4514537ac030e5872e81740aedf2f614b0e5774180,0x9459974130ac458556f95885b0a6c430ec4184514170da04106fd37c98521880c430a4344416ac1057614823adbe5b0a2c2aec02,0x2c2b116157fb58bffffffdc05ee08ebffffe5611528ad856d1d060185,0x1665d07097c1622c2b100a68ca2d6afb28b945d057417675062217e105b10b])) q37cfg q37l6 q37n6 rfl (by decide +kernel)
def q37x7 := toC16 q37d7
theorem q37n7 : 15 = q37d7.length := rfl
def q37h8 : Array Nat := #[11,796,541,279]
def q37d8 : List (List Nat) := [[w4,w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8 : LevelN true q37T 8 q37d8 := levelStep_fast (nl := 15) (nx := q37x7) (deltaRead 9 0 (hExpand q37h8 3 2 8 4 [0x394aaabf3c2967f4b3fff])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
theorem q37L : LowN true q37R q37T 9 := lowSearch q37B q37l8 (by decide +kernel)

def q38T : Nat := 13560545395514326064
def q38R : List Nat := [0,1,2,3]
def q38E : List (Nat × Nat × Nat) := [(0,15,14),(1,4,6),(2,4,0),(3,10,2)]
theorem q38B : baseOK q38T q38R q38E = true := by decide +kernel
def q38d4 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q38l4 : LevelN true q38T 4 q38d4 := spareStocksLevel (ws := spareWitnesses [76]) (by decide +kernel)
theorem q38L : LowN true q38R q38T 5 := lowSearch q38B q38l4 (by decide +kernel)

def q39T : Nat := 5492365112381066488
def q39R : List Nat := [0,1,2,3,4]
def q39E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0),(3,4,12),(4,6,22)]
theorem q39B : baseOK q39T q39R q39E = true := by decide +kernel
theorem q39s0 : SliceProp true q39R q39T (1347420160,3,[1,3],true) := mkSlice (w := 20) q39B q1B q1L (by decide +kernel)
theorem q39s1 : SliceProp true q39R q39T (1347440720,4,[1,3,4],true) := mkSlice (w := 4) q39B q3B q3L (by decide +kernel)
theorem q39s2 : SliceProp true q39R q39T (21845,3,[1,2,3],false) := mkSlice (w := 0) q39B q5B q5L (by decide +kernel)
theorem q39s3 : SliceProp true q39R q39T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) q39B q7B q7L (by decide +kernel)
theorem q39s4 : SliceProp true q39R q39T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) q39B q9B q9L (by decide +kernel)
theorem q39s5 : SliceProp true q39R q39T (2694881440,3,[1,3,4],true) := mkSlice (w := 5) q39B q11B q11L (by decide +kernel)
theorem q39s6 : SliceProp true q39R q39T (11141120,3,[1,2],false) := mkSlice (w := 17) q39B q1B q1L (by decide +kernel)
theorem q39s7 : SliceProp true q39R q39T (11141290,4,[1,2,4],false) := mkSlice (w := 1) q39B q13B q13L (by decide +kernel)
theorem q39s8 : SliceProp true q39R q39T (2863267840,4,[1,2,3],false) := mkSlice (w := 17) q39B q16B q16L (by decide +kernel)
theorem q39s9 : SliceProp true q39R q39T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) q39B q17B q17L (by decide +kernel)
theorem q39s10 : SliceProp true q39R q39T (13369548,3,[0,2,4],false) := mkSlice (w := 2) q39B q21B q21L (by decide +kernel)
theorem q39s11 : SliceProp true q39R q39T (3435921408,3,[0,2,3],false) := mkSlice (w := 18) q39B q0B q0L (by decide +kernel)
theorem q39s12 : SliceProp true q39R q39T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) q39B q24B q24L (by decide +kernel)
theorem q39s13 : SliceProp true q39R q39T (4042260480,4,[0,1,3],true) := mkSlice (w := 20) q39B q26B q26L (by decide +kernel)
theorem q39s14 : SliceProp true q39R q39T (4042322160,5,[0,1,3,4],true) := mkSlice (w := 4) q39B q38B q38L (by decide +kernel)
theorem q39s15 : SliceProp true q39R q39T (16711680,4,[0,1,2],false) := mkSlice (w := 16) q39B q28B q28L (by decide +kernel)
theorem q39s16 : SliceProp true q39R q39T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) q39B q30B q30L (by decide +kernel)
theorem q39s17 : SliceProp true q39R q39T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) q39B q34B q34L (by decide +kernel)
def q39Z : List SliceD := [(1347420160,3,[1,3],true),(1347440720,4,[1,3,4],true),(21845,3,[1,2,3],false),(1431633920,4,[1,2,3],false),(1431655765,5,[1,2,3,4],false),(2694881440,3,[1,3,4],true),(11141120,3,[1,2],false),(11141290,4,[1,2,4],false),(2863267840,4,[1,2,3],false),(2863311530,5,[1,2,3,4],false),(13369548,3,[0,2,4],false),(3435921408,3,[0,2,3],false),(3435973836,5,[0,2,3,4],false),(4042260480,4,[0,1,3],true),(4042322160,5,[0,1,3,4],true),(16711680,4,[0,1,2],false),(16711935,5,[0,1,2,4],false),(4294901760,7,[0,1,2,3],false)]
theorem q39Zok : ∀ a ∈ q39Z, SliceProp true q39R q39T a := (sliceCons q39s0 (sliceCons q39s1 (sliceCons q39s2 (sliceCons q39s3 (sliceCons q39s4 (sliceCons q39s5 (sliceCons q39s6 (sliceCons q39s7 (sliceCons q39s8 (sliceCons q39s9 (sliceCons q39s10 (sliceCons q39s11 (sliceCons q39s12 (sliceCons q39s13 (sliceCons q39s14 (sliceCons q39s15 (sliceCons q39s16 (sliceCons q39s17 sliceEnd))))))))))))))))))
def q39C := unpackCutData 18 [4,12,14,1,9,16,3,7,13,8,17,15,0,2,10,6,1830,11,5,1259,1943,1200,1871,665,611,1313,1853,319895,494927,526571,227735,375101,153935,318617,167147,241559,526625,388943]
def q39t : Tabs := (q39C.map (mkCut true q39Z),[],[[]],[3,4,5,6,7,10,11,14,15,19,20,21,26,27,30],[0,1,2,8,9,12,13,16,17,18,22,23,24,25,28,29,31])
theorem q39tp : TabsP true q39R q39T q39t := mkTabsP (cutsGood q39Zok (by decide +kernel)) (by decide +kernel)
def q39PM := q39t.mts.map (2 ^ ·)
def q39QM := q39t.xts.map (2 ^ ·)
def q39C16 := toC16 q39t.cuts
def q39K16 := toC16 (q39t.kws.map mkKwM)
theorem q39cfg : DagCfg true q39R q39T q39E q39t 38 38 131071 15 17 131072 (z7 17 15) (2 ^ 255 - 1) q39PM q39QM q39C16 q39K16 := mkDagCfg q39B q39tp (by decide +kernel)
def q39W : Array Nat := #[w1,w2,w0,w4,w5,w6,w11,w9,w7,w8,w32,w12,w19,w10,w28,w13,w20,w14,w16,w17,w15,w43,w68,w22,w30,w98,w35,w23,w85,w25,w142,w122,w77,w21,w99,w165,w108,w33,w60,w163,w164,w120,w92,w134,w145,w46,w47,w84,w168,w48,w93,w109,w45,w65,w29,w41,w37,w70,w53,w18,w26,w78,9278682713752371396,w143,w144,16203951463051821056,14467813806296268800,14178457530170343424,w166,9857253686702243840,w167,w135,w121,w64,w31,w146,13892478953765732352,9856278179370010824,4955161099772380356,17216698429492559872,15986934255957377024,18084767257870336000,w80,w72,w69,w123,w57,w100,w52,w94,w124,w136,14771525306237779968,w63,17365598692207165440,w106,w147,w39,w81,w95,w79,w138,w91,w59,w67,w73,w133,w66,w141,w50,w169,w125,w148,w110,868068828377776128,w170,w54,w149,w101,w150,w171,3472275313511104512,w151,w152,w111,w42]
def q39d3 : List (List Nat) := maskRows q39W [1,15,13] [31509,111,916482,1976129,907426]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l3 : LevelN true q39T 3 q39d3 := levelStep_fast (nl := 0) (nx := []) [] q39cfg (LevelN_nil true q39T 2) rfl rfl (by decide +kernel)
def q39x3 := toC16 q39d3
theorem q39n3 : 5 = q39d3.length := rfl
def q39d4 : List (List Nat) := maskRows q39W [0,2,3,1,6,15,4,5] [16203,1013059,8075,3498,3441,58232073,425873,368195,62393353,4398,555797,4724,3630,182,2101,847381,362005,10255]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l4 : LevelN true q39T 4 q39d4 := levelStep_fast (nl := 5) (nx := q39x3) [10,11,12,4,12,10,11,12,10,13,14,14,14,11,12,14,4,14,2,4,163,13] q39cfg q39l3 q39n3 rfl (by decide +kernel)
def q39x4 := toC16 q39d4
theorem q39n4 : 18 = q39d4.length := rfl
def q39h5 : Array Nat := #[15424,3137,2611,2101,1079,131115,76,1613,575]
def q39d5_0 : List (List Nat) := maskRows q39W [0,3,2,1,4,6,11,10] [7965,427861,426781,424269,3441,621107,458507,424235,8605,8507,494365,492949,489357,10527,621619,491275,489259,4431,589342,4723,8791,265287,521742,4151,522255,3663,1639,2147,6711,847375,4495,4787,8855,265351,3727,1703,2211,4395,619811]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l5_0 : LevelN true q39T 5 q39d5_0 := levelStep_fast (nl := 18) (nx := q39x4) (deltaRead 10 0 (hExpand q39h5 4 8 16 256 [0x239bdfd1cdcd7febf06b1ef320ec83f37bfc5eb3086c24740815c810844a84a0ca363007b2bc1946c6acc1b9074b0630cd84d94657408a05c0f0,0x130a295d60e6f85735c2d0bb885442a0f457f1098572213f361085e19c69838561a8461818a140fb0942d0c8bff8b2d42c61a15d97b8ca6a1bab8a8a336af871e0a,0x314429a5438f8b4d436bffd8970e187ff187faf0fc490b438bd135843fdf1ebff0ffffc490ff])) q39cfg q39l4 q39n4 rfl (by decide +kernel)
def q39d5_1 : List (List Nat) := maskRows q39W [0,1,2,3,5] [5762917,5246789,701,733,40950,4738787,37703,11440325,37269,1475130561,11393477,89717,37127,37366,57191,3649731,2127,5271173,41799,41191,41831,57223,5194595,41991,3653795,154759,2159,2191,5787301,893,1405,29611,7835555,62087,2223,2255,1435,1455,93739,183627,763,2287,57483,57451,69899,29643,114251,187207,3710697,191271,2319,2351,195335,1583,200395,59271,59303,2447,951,1047,1630,1655,1687,2479,3731011,317159,118119,3743203,321223,29675]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l5_1 : LevelN true q39T 5 q39d5_1 := by apply spFour (ws := spareWitnesses (List.range' 162 70)) 18 <;> decide +kernel
def q39d5 := (q39d5_0 ++ q39d5_1)
theorem q39l5 : LevelN true q39T 5 q39d5 := (LevelN_append q39l5_0 q39l5_1)
def q39x5 := toC16 q39d5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39n5 : 109 = q39d5.length := by
  simp only [q39d5,List.length_append,q39d5_0,q39d5_1,wireMaskSize,wireBankSize] <;> rfl
def q39h6 : Array Nat := #[10499,12613,390,250247,1048783,4311,8475,6431,2175]
def q39d6_0 : List (List Nat) := maskRows q39W [0,2,1,3,4] [699,731,40950,37267,89715,36775,36839,2575,2607,40839,40903,53239,53503,77663,53039,28893,2639,1087,891,1403,1167,61335,61631,77727,61167,28957,73567,49435,543,24783,28859,32911,863,1437,765,1135,45311,45371,44911,28827,44975,559,29053,2679,2711,2747,1723,2767,1199,1495,2807,2831,2871,1527,1119,33167,2895,77467,77487,1559,2935,2973,1277,2991,463,28655,3039,33325,1359,951,1047,28717,1655,1687,3055,1231]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l6_0 : LevelN true q39T 6 q39d6_0 := levelStep_fast (nl := 109) (nx := q39x5) (deltaRead 10 0 (hExpand q39h6 6 9 64 512 [0x7e468bff2335eeb93e103be46afd7fdfabadffffaf75fff7236,0x2fd7ee9fffafffffefd48d17f23a5eeb93e10393e103b91dbf5ff7,0x7a23a4e0e0bc8f1fc8f55d7ffdc8f9fafb83822374e0e0e4f8476e047c9d011f844482020af2405c2382,0x32075fffc08fc3ae388712741d72424e9ffffa6565fec486ddffaf,0x1fffd9597ffefd761313ca2374c4f2c4f2c0c09913c923089e444900227905fc0a049fc16c0c4f2ca26060,0x12792460926089e5440227f06c24f214492504496a24eb74e32719c6719d6e33ebca55d6220d4e0e855719f0707527976727e7672797,0xb3c83df0e300cffd7cb8dd5d0274e420ae4224260e9ffffaec49addfa6565efd7,0xc9e5d727958c9d6f4e4fd7279724e676ba93cba197e488bff24f5eeb943f72507ebfefd7,0x375fffdfc945faeebf7ebc9157fff724e7e03c132b2f2524fd39062,0x48513a724f5dc67d129abf25419c675ba943bac661c85d383a027e4e89f9d8719f812abc0939d49e5d9e4fc4a0f62517072797d9c861ed,0x4186619d3f5f2155bd6c4a49d6e9e434438c9ca55c9e5e4fa338c86207720d7d103a7072077f20701881c60440eae40e089f13a793e3f,0x4839f67c9e549e513e2dd3721e28e2077c9f1866b8c3313e313e3107b3b3b6f21d189f02d1103813e3111264c8062836de9d481ef5f75210,0x157a721f4446e44c0eb80cb64cbd9310e81108112344e81b58113af82be9e4f2a0815d418959bc1fc859f,0x20f067186674ffffd77ec4aedd7ff7ff2532831009fb12d3772387ffff,0x3625b6effe472ffc951ff62566f2586efc9e437ff30672794506c4f2e8a55c6719f07c1e0f21740af,0x1830c03303788971a04acca0d92bb4a0c96de0d218767679150c4f8c0d193a7585f4e450eb7d3ae45688bd930cac984c452d,0x1f02585ec89656d5d948a808b59d762300f23f1013c923034243a0454d93c92f10400e0389a21c43887625f1c661eeb71d475c727f,0x90f915ab972183b8e4104624111f2085eebffffffffbffa7ffebfff,0x1ffbf5ff7ebffffffbf5ffdbafffff,0x1ffffffffd9597d9597b75e48ebfffb09b93e887126565,0xf2604ddd3ffff5fff74e98989353f5eebffffffff,0x3dfaf87b424f814cacbfc04d1104008361d97bafffffffff,0x37ff4fffd7ffdfb132377eb74e440458bffc8268702656209681468f209148848b50932,0x5844c82d84de02265606130fa1220712f8760b075fecac98a0476026514998184c0bdf8280fa8ef,0x2393f90890d0f9048e4123104d35341a04f2a4f222081c9fc7b0ad8fc8c9d3ffff5fff7ec4ceddfaf7,0x57ffffff7ebefd7fdfaffffffeffd7,0x3bffd77ec4d2dd7ff7ebefffd32b2ff62686effc09e49a8404d6d,0x62b13c92f0a388702411013c92401093486c244a045c4f24bad26110e21c43b0ece3b136b0ee4dc02813c8eb1c9e49bdb8e4fe42643844c45ed1e4623fdba74eb93f2,0x1fc82689f989b1bd49fb65fe492bffb12fb78f65dba652075f24a5fffd89fad,0x24d8dd7b2b26ee4e8fffffca2d4a2dfb136b774e989d5353f5e4eebfffee4fd,0xbc9b9faffbf404e6089d87e40edeb92102024b4c810113a62301c8c5a4f03b1318f2326e40ed74ffffd7,0xbf62706ebffbf5eebfffbf938bf5dd7efd7bafefd7,0x2c4e4ddfa6565ee9fb7c4dff0f24c6e1dbe38871372786])) q39cfg q39l5 q39n5 rfl (by decide +kernel)
def q39d6_1 : List (List Nat) := maskRows q39W [0,2,1,3,4,5] [1375,81879,73943,90007,623,74519,179415,74327,74711,155031,75095,57495,6175,439439,6239,3551,82135,122583,687,81807,87575,84823,82455,228247,155095,82903,57559,6367,6431,6495,3631,1759,3695,6559,3759,6623,3823,1503,6687,6751,139343,1199,147933,146831,3423,6815,1839,58717,6879,488207,6943,1583,58459,195599,7007,1263,156379,2527,496335,7087,7151,7215,7279,1135,7343,7407,943,7471,7535,7599,7663,1967,1647,4015,7711,244367,58775,58967,3231,57423,7775,138703,992143,1000271,1008399]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l6_1 : LevelN true q39T 6 q39d6_1 := by apply spFour (ws := spareWitnesses (List.range' 77 85)) 22 <;> decide +kernel
def q39d6 := (q39d6_0 ++ q39d6_1)
theorem q39l6 : LevelN true q39T 6 q39d6 := (LevelN_append q39l6_0 q39l6_1)
def q39x6 := toC16 q39d6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39n6 : 161 = q39d6.length := by
  simp only [q39d6,List.length_append,q39d6_0,q39d6_1,wireMaskSize,wireBankSize] <;> rfl
def q39h7 : Array Nat := #[1048975,16919,713497,33690,29595,671,12719,8639,4351]
def q39d7 : List (List Nat) := maskRows q39W [0,2,1,3,4] [319,311,1759,4031,351,343,447,1823,511,1855,1887,415,1919,383,607,4063,927,1951,799,671,639,1983,207,991,831,255,2015,271]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l7 : LevelN true q39T 7 q39d7 := levelStep_fast (nl := 161) (nx := q39x6) (deltaRead 10 0 (hExpand q39h7 7 8 128 256 [0x1fa7ffc2c1df47793269fe164efff0b4f0b6f4f4fa62c1a0b8d5ffeb859,0x101c6df85d3b0bc769a0bef0c0c30b34768d30c4c31b34768d334a69faf36d34d34d34ffffd0645b5f,0x3f91d12956d320cad135de69d3ffc333d3e564e8effffffff,0x3ffebf7adac33affc912270b20395f0d0ac34ab5b5b2564a2b5e9a641a9a269a,0x2c835b44d70b2038d20d8836af2441b986f6987066cec8db41c439236729ba246dffc39ba78747a793269f8687f,0x79dffe8e753aef9dfebba6afd7ba6ae9abe83aaf6b907652bf,0x3febfe4744a55f7ff3ba7c3b9df477cac9d1df8697ffcefd3,0x1e8e753aef9dfebfed6fadafc9127a6aeafaba69a7d720f0a5,0x17ff5dffc3cbffa793269fa7fd3ffebc3d2fefebb,0x42d26ac0ba6ae9d7b24d4ee3714eb9d7b23a955a3a87b5ec8ed13ebc912257ff,0x14ffe9e4c9a7e9fff4fd3ebc3e2f74febfed675d9d70fa7,0x5eb951291d85b4d5ab0429d5d34d1dc02a9d64752ae7447689aee2b538ad4c2fb8ad0dcfc133060c9805,0x17f15a8c0fc2b43f9880308000c72c0314035fe6331806102c80333188230ec841b200cc0314033fff3b4f4ceffff,0xfffffffa3be210ef91d9395cbbd34f8067f10af4f959391df86f7,0xffffcc663210ccafc43bfcbbe8ed3cefc033c443d3e564e68efff1b8c02b,0x24c02bffff00acc6422591a6014a6935b586075fffcdada68453d6489118cc7adc845b,0x12b5c462211a5d77f0308112c13a83179da7a6700a893fa7ffe8ca677f34729ab36d122,0x2e68ec9cae2c1ae015ac5907f00ac59300a239e6e5c029b160185d070032811af00a8918cc6afa3623d91b6848193a36729ba244f,0xd1da79dff3be244ee9f2b2723bfafffbffa7f5c849175c4989412a2582e011,0x170d40540d0760481e03d0290f80c8b12e0d44c09913471362704e89e102c433116c47b13e280e2858624d6d6d5f5f69aed0a24cc700ab8904427cba9b7a,0xe48913adc851b2b5df8717f4e9e9e9f8827d194cefe4280bba7fe477f,0x4db4489c8ec9cafa1488eac52b3981fcc66330532de6e5cdd8634d072606dc12b5054d03369a301b38873108c321151b09a53757,0x3a214e6cec8db368913e8ed3ceff150fd3e564e477e9f5dff5c850977f4f,0xf5d8120cac3581664c02bf056c1a0a906a538aa106e2244684308c248b15642b0851b09e29c29b])) q39cfg q39l6 q39n6 rfl (by decide +kernel)
def q39x7 := toC16 q39d7
theorem q39n7 : 28 = q39d7.length := rfl
def q39h8 : Array Nat := #[520,137,7]
def q39d8 : List (List Nat) := [[w4,w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l8 : LevelN true q39T 8 q39d8 := levelStep_fast (nl := 28) (nx := q39x7) (deltaRead 10 0 (hExpand q39h8 2 3 4 8 [0x1fffc57fc8af91555])) q39cfg q39l7 q39n7 rfl (by decide +kernel)
theorem q39L : LowN true q39R q39T 9 := lowSearch q39B q39l8 (by decide +kernel)

def q40T : Nat := 5728525946440961272
def q40R : List Nat := [0,1,2,3,4,5]
def q40E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0),(3,4,12),(4,6,22),(5,32,0)]
theorem q40B : baseOK q40T q40R q40E = true := by decide +kernel
theorem q40s0 : SliceProp true q40R q40T (18764712120593,3,[2,3,5],false) := mkSlice (w := 0) q40B q0B q0L (by decide +kernel)
theorem q40s1 : SliceProp true q40R q40T (1229764173535182848,3,[2,3,5],false) := mkSlice (w := 16) q40B q0B q0L (by decide +kernel)
theorem q40s2 : SliceProp true q40R q40T (1347420160,3,[1,3],true) := mkSlice (w := 20) q40B q1B q1L (by decide +kernel)
theorem q40s3 : SliceProp true q40R q40T (5787125522518507520,4,[1,3,5],true) := mkSlice (w := 20) q40B q2B q2L (by decide +kernel)
theorem q40s4 : SliceProp true q40R q40T (1347440720,4,[1,3,4],true) := mkSlice (w := 4) q40B q3B q3L (by decide +kernel)
theorem q40s5 : SliceProp true q40R q40T (5787213827046133840,5,[1,3,4,5],true) := mkSlice (w := 4) q40B q4B q4L (by decide +kernel)
theorem q40s6 : SliceProp true q40R q40T (93823560602965,5,[1,2,3,5],false) := mkSlice (w := 0) q40B q6B q6L (by decide +kernel)
theorem q40s7 : SliceProp true q40R q40T (6148820867675914240,6,[1,2,3,5],false) := mkSlice (w := 16) q40B q8B q8L (by decide +kernel)
theorem q40s8 : SliceProp true q40R q40T (6148914691236517205,7,[1,2,3,4,5],false) := mkSlice (w := 0) q40B q10B q10L (by decide +kernel)
theorem q40s9 : SliceProp true q40R q40T (37529424241186,3,[2,3,5],false) := mkSlice (w := 1) q40B q0B q0L (by decide +kernel)
theorem q40s10 : SliceProp true q40R q40T (2459528347070365696,3,[2,3,5],false) := mkSlice (w := 17) q40B q0B q0L (by decide +kernel)
theorem q40s11 : SliceProp true q40R q40T (2694881440,3,[1,3,4],true) := mkSlice (w := 5) q40B q11B q11L (by decide +kernel)
theorem q40s12 : SliceProp true q40R q40T (11574427651397386240,3,[1,3,4],true) := mkSlice (w := 37) q40B q11B q11L (by decide +kernel)
theorem q40s13 : SliceProp true q40R q40T (11141120,3,[1,2],false) := mkSlice (w := 17) q40B q1B q1L (by decide +kernel)
theorem q40s14 : SliceProp true q40R q40T (47850746051952640,4,[1,2,5],false) := mkSlice (w := 17) q40B q12B q12L (by decide +kernel)
theorem q40s15 : SliceProp true q40R q40T (11141290,4,[1,2,4],false) := mkSlice (w := 1) q40B q13B q13L (by decide +kernel)
theorem q40s16 : SliceProp true q40R q40T (47851476196393130,5,[1,2,4,5],false) := mkSlice (w := 1) q40B q14B q14L (by decide +kernel)
theorem q40s17 : SliceProp true q40R q40T (12249977906276641280,4,[1,2,4,5],false) := mkSlice (w := 9) q40B q15B q15L (by decide +kernel)
theorem q40s18 : SliceProp true q40R q40T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) q40B q17B q17L (by decide +kernel)
theorem q40s19 : SliceProp true q40R q40T (12297829382473034410,7,[1,2,3,4,5],false) := mkSlice (w := 1) q40B q20B q20L (by decide +kernel)
theorem q40s20 : SliceProp true q40R q40T (57420895262343168,3,[0,2,5],false) := mkSlice (w := 18) q40B q0B q0L (by decide +kernel)
theorem q40s21 : SliceProp true q40R q40T (57421771435671756,5,[0,2,4,5],false) := mkSlice (w := 2) q40B q22B q22L (by decide +kernel)
theorem q40s22 : SliceProp true q40R q40T (14757170082422194176,4,[0,2,3,5],false) := mkSlice (w := 18) q40B q23B q23L (by decide +kernel)
theorem q40s23 : SliceProp true q40R q40T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) q40B q24B q24L (by decide +kernel)
theorem q40s24 : SliceProp true q40R q40T (14757395258967641292,6,[0,2,3,4,5],false) := mkSlice (w := 2) q40B q25B q25L (by decide +kernel)
theorem q40s25 : SliceProp true q40R q40T (17361376567555522560,5,[0,1,3,5],true) := mkSlice (w := 20) q40B q27B q27L (by decide +kernel)
theorem q40s26 : SliceProp true q40R q40T (71776119077928960,6,[0,1,2,5],false) := mkSlice (w := 16) q40B q29B q29L (by decide +kernel)
theorem q40s27 : SliceProp true q40R q40T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) q40B q30B q30L (by decide +kernel)
theorem q40s28 : SliceProp true q40R q40T (71777214294589695,7,[0,1,2,4,5],false) := mkSlice (w := 0) q40B q31B q31L (by decide +kernel)
theorem q40s29 : SliceProp true q40R q40T (18374686483949813760,4,[0,1,2,5],false) := mkSlice (w := 24) q40B q32B q32L (by decide +kernel)
theorem q40s30 : SliceProp true q40R q40T (18374966859414961920,5,[0,1,2,4,5],false) := mkSlice (w := 8) q40B q33B q33L (by decide +kernel)
theorem q40s31 : SliceProp true q40R q40T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) q40B q34B q34L (by decide +kernel)
theorem q40s32 : SliceProp true q40R q40T (18446462603027742720,9,[0,1,2,3,5],false) := mkSlice (w := 16) q40B q37B q37L (by decide +kernel)
theorem q40s33 : SliceProp true q40R q40T (4294967295,9,[0,1,2,3,4],false) := mkSlice (w := 0) q40B q39B q39L (by decide +kernel)
theorem q40s34 : SliceProp true q40R q40T (14757226376558555955,9,[0,1,2,3,5],false) := mkEqualSlice (rows := equalRows [2,3,4,5,3,6]) (cols := [2,3,4,5,3,6]) q40B q37B q37L (by decide +kernel)
theorem q40s35 : SliceProp true q40R q40T (17361393124654452495,9,[0,1,2,3,5],false) := mkEqualSlice (rows := equalRows [2,3,4,5,4,6]) (cols := [2,3,4,5,4,6]) q40B q37B q37L (by decide +kernel)
theorem q40s36 : SliceProp true q40R q40T (3222011904,3,[0,2],false) := mkEqualSlice (rows := equalRows [2,1,3,3,1,0]) (cols := [2,1,3,3,1,0]) q40B q1B q1L (by decide +kernel)
theorem q40s37 : SliceProp true q40R q40T (5140,3,[1,3],true) := mkEqualSlice (rows := equalRows [0,2,8,3,0,0]) (cols := [0,2,8,3,0,0]) q40B q1B q1L (by decide +kernel)
theorem q40s38 : SliceProp true q40R q40T (11068046444225730969,7,[0,2,3,4,5],false) := mkEqualSlice (rows := equalRows [2,2,3,4,5,6]) (cols := [2,2,3,4,5,6]) q40B q20B q20L (by decide +kernel)
theorem q40s39 : SliceProp true q40R q40T (89128960,3,[1,2],false) := mkEqualSlice (rows := equalRows [0,2,3,9,1,0]) (cols := [0,2,3,9,1,0]) q40B q1B q1L (by decide +kernel)
theorem q40s40 : SliceProp true q40R q40T (67554058850795535,6,[0,1,2,5],false) := mkEqualSlice (rows := equalRows [2,3,4,0,4,5]) (cols := [2,3,4,0,4,5]) q40B q29B q29L (by decide +kernel)
theorem q40s41 : SliceProp true q40R q40T (8912964,3,[0,2],false) := mkEqualSlice (rows := equalRows [2,1,3,0,2,0]) (cols := [2,1,3,0,2,0]) q40B q1B q1L (by decide +kernel)
theorem q40s42 : SliceProp true q40R q40T (54043195529232384,3,[0,2],false) := mkEqualSlice (rows := equalRows [2,1,3,0,1,3]) (cols := [2,1,3,0,1,3]) q40B q1B q1L (by decide +kernel)
theorem q40s43 : SliceProp true q40R q40T (5809643519307939840,3,[0,1],false) := mkEqualSlice (rows := equalRows [2,3,1,8,1,1]) (cols := [2,3,1,8,1,1]) q40B q1B q1L (by decide +kernel)
theorem q40s44 : SliceProp true q40R q40T (18691697672209,3,[2,3],false) := mkEqualSlice (rows := equalRows [0,0,2,3,0,3]) (cols := [0,0,2,3,0,3]) q40B q1B q1L (by decide +kernel)
theorem q40s45 : SliceProp true q40R q40T (336855040,3,[1,3],true) := mkEqualSlice (rows := equalRows [0,2,8,3,1,0]) (cols := [0,2,8,3,1,0]) q40B q1B q1L (by decide +kernel)
def q40Z : List SliceD := [(18764712120593,3,[2,3,5],false),(1229764173535182848,3,[2,3,5],false),(1347420160,3,[1,3],true),(5787125522518507520,4,[1,3,5],true),(1347440720,4,[1,3,4],true),(5787213827046133840,5,[1,3,4,5],true),(93823560602965,5,[1,2,3,5],false),(6148820867675914240,6,[1,2,3,5],false),(6148914691236517205,7,[1,2,3,4,5],false),(37529424241186,3,[2,3,5],false),(2459528347070365696,3,[2,3,5],false),(2694881440,3,[1,3,4],true),(11574427651397386240,3,[1,3,4],true),(11141120,3,[1,2],false),(47850746051952640,4,[1,2,5],false),(11141290,4,[1,2,4],false),(47851476196393130,5,[1,2,4,5],false),(12249977906276641280,4,[1,2,4,5],false),(2863311530,5,[1,2,3,4],false),(12297829382473034410,7,[1,2,3,4,5],false),(57420895262343168,3,[0,2,5],false),(57421771435671756,5,[0,2,4,5],false),(14757170082422194176,4,[0,2,3,5],false),(3435973836,5,[0,2,3,4],false),(14757395258967641292,6,[0,2,3,4,5],false),(17361376567555522560,5,[0,1,3,5],true),(71776119077928960,6,[0,1,2,5],false),(16711935,5,[0,1,2,4],false),(71777214294589695,7,[0,1,2,4,5],false),(18374686483949813760,4,[0,1,2,5],false),(18374966859414961920,5,[0,1,2,4,5],false),(4294901760,7,[0,1,2,3],false),(18446462603027742720,9,[0,1,2,3,5],false),(4294967295,9,[0,1,2,3,4],false),(14757226376558555955,9,[0,1,2,3,5],false),(17361393124654452495,9,[0,1,2,3,5],false),(3222011904,3,[0,2],false),(5140,3,[1,3],true),(11068046444225730969,7,[0,2,3,4,5],false),(89128960,3,[1,2],false),(67554058850795535,6,[0,1,2,5],false),(8912964,3,[0,2],false),(54043195529232384,3,[0,2],false),(5809643519307939840,3,[0,1],false),(18691697672209,3,[2,3],false),(336855040,3,[1,3],true)]
theorem q40Zok : ∀ a ∈ q40Z, SliceProp true q40R q40T a := (sliceCons q40s0 (sliceCons q40s1 (sliceCons q40s2 (sliceCons q40s3 (sliceCons q40s4 (sliceCons q40s5 (sliceCons q40s6 (sliceCons q40s7 (sliceCons q40s8 (sliceCons q40s9 (sliceCons q40s10 (sliceCons q40s11 (sliceCons q40s12 (sliceCons q40s13 (sliceCons q40s14 (sliceCons q40s15 (sliceCons q40s16 (sliceCons q40s17 (sliceCons q40s18 (sliceCons q40s19 (sliceCons q40s20 (sliceCons q40s21 (sliceCons q40s22 (sliceCons q40s23 (sliceCons q40s24 (sliceCons q40s25 (sliceCons q40s26 (sliceCons q40s27 (sliceCons q40s28 (sliceCons q40s29 (sliceCons q40s30 (sliceCons q40s31 (sliceCons q40s32 (sliceCons q40s33 (sliceCons q40s34 (sliceCons q40s35 (sliceCons q40s36 (sliceCons q40s37 (sliceCons q40s38 (sliceCons q40s39 (sliceCons q40s40 (sliceCons q40s41 (sliceCons q40s42 (sliceCons q40s43 (sliceCons q40s44 (sliceCons q40s45 sliceEnd))))))))))))))))))))))))))))))))))))))))))))))
def q40C := unpackCutData 46 [5,7,24,21,26,8,16,19,0,28,6,3,25,23,4,14,22,36,18,9,30,32,20,15,2,12,31,33,37,17,11,4481,4670,3044,27,663937,44,41,1688,3206,42,13,3195,4665,3200,34,3344,1,35,3285,3055,29,43,3136,3343,1551,627183,3135,1145557,1544,1689,39,1005684,3207,4955,1675,3134,38,4954,3043,1391119,3059,1042439,4529,4669,3209,1769744,4771,629082,4698,3298,4724,1663,4770,3208,427280,1392774,262416,1550,1037976,4540,1037977,1392775,1691,3205,1005685,3023,3068,5999,630463,1404596,1596,3115,3160,3345,4908,1392683,1618267,3252,6151,6335,814232,1567897,1687,1264802,275572,1207487,4587,4725,1567759,1615001,1569369,1159002,664410,817498,427234,428890,1014424,814233,3347,783367,662571,40,628669,1160199,1757831,652634,1618083,1571163,391952,1249944,1157392,629036,1616657,1041105,1395719,817501,3161,4541,3299,4863,393379,814095,814094,1190927,1690,1569415,817499,1392866,253447,1007111,629037,262357,3069,4495,4909,1414671,1552,1553,393562,393563,1614863,428891,1569231,627197,4727,1205692,628668,1005501,1616519,285968,1392912,1041058,1264803,1242631,1254407,640858,664411,1597,4633,4679,4817,1202702,4956,1014425,627196,1569323,1005500,815888,629083,1239687,274100,1392867,1040967,1041059,3214,1618129,1618175,652588,665791,6183,1582465,1643,3253,390297,1238031,1002556,4684,1202840,428707,814234,662479,1204175,4773,4957,10,1205693,664089,1794585,1404597,851170,1569507,262417,1392913,1194331,1617991,252020,1029236,1005687,276999,1018887,1407495,1419271,1407679,5001,1002557,1614909,767129,430087,430271,826008,428706,814235,1392591,770211,3070,1204267,3162,4542,652220,1040921,1205785,1570841,1263239,285969,1570887,275573,1570979,1241251,263889,1231039,288775,1383943,664319,664457,1037978,628670,1159004,425487,393149,1179151,394759,391815,393378,1261583,3300,4910,1391211,426959,790681,427143,427142,837785,427235,1249945,428845,1261720,1261721,769981,770165,771591,650748,1569277,1416235,793717,793763,795143,806919,663951,1148423,4543,852413,1570749,1264573,1617853,1171975,1182325,1183751,1182555,1183935,817223,1192583,818695,817407,818879,250549,842247,1793297,815891,854207,1195527,1195711,252021,1205922,1204361,1618037,252067,1217883,1219263,265223,1571117,1266183,1277959,1242815,1266367,817500,264073,287625,1384127,1202843,1014426,1404414,852829,1264805,1029054,1392776,1599,1180807,1416327,45,1204358,817315,1204450,3292,1005731,814088,427283,1769747,815890,1392777,262419,275575,664412,1344127,277031]
def q40t : Tabs := (q40C.map (mkCut true q40Z),[],[[]],[3,4,5,6,7,10,11,14,15,19,20,21,26,27,30,32,33,34,35,36,37,38,39,40,41,42,43,46,47,48,49,50,51,52,53,54,56,57,58,59,62],[0,1,2,8,9,12,13,16,17,18,22,23,24,25,28,29,31,44,45,55,60,61,63])
theorem q40tp : TabsP true q40R q40T q40t := mkTabsP (cutsGood q40Zok (by decide +kernel)) (by decide +kernel)
def q40PM := q40t.mts.map (2 ^ ·)
def q40QM := q40t.xts.map (2 ^ ·)
def q40C16 := toC16 q40t.cuts
def q40K16 := toC16 (q40t.kws.map mkKwM)
theorem q40cfg : DagCfg true q40R q40T q40E q40t 375 375 8388607 41 23 8388608 (z7 23 41) (2 ^ 943 - 1) q40PM q40QM q40C16 q40K16 := mkDagCfg q40B q40tp (by decide +kernel)
def q40W : Array Nat := #[w0,w1,w3,w2,w4,w5,w6,w7,w10,w9,w8,w11,w12,w13,w14,w15,w16,w18,w17,w20,w19,w21,w22,w24,w23,w25,w26,w27,w31,w34,w33,w29,w30,w36,w35,w28,w38,w37,w40,w44,w49,w39,w42,w50,w41,w32,w51,w48,w46,w47,w45,w54,w43,w55,w56,w58,w52,w53,w61,w62,w57,w64,w59,w60,w66,w63,w74,w75,w76,w69,w71,w65,w67,w82,w83,w72,w73,w86,w87,w88,w89,w81,w80,w90,w78,w96,w97,w77,w102,w103,w104,w105,w94,w84,w95,w112,w113,w114,w100,w101,w115,w68,w116,w92,w117,w91,w93,w79,w70,w126,w127,w128,w129,w130,w110,w131,w132,w107,w111,w99,w121,w85,w124,w125,w109,w119,w118,w123,w106,w153,w154,w155,w156,w135,w157,w158,w159,w136,w160,w161,w108,w120,w172,w173,w174,w175,w176,w177,w144,w178,w179,w180,w143,w181,w146,w182,w183,w184,w185,w186,w134,w187,w188,w189,w98,w133,w148,w190,w147,w191,w192,w193,w149,w151,w194,w152,w195,w196,w197,w150,w198,14974415502548978824,18427322278837157882,14757183328101338124,14747262005184875688,17637491167447020740,11565420317396476032,4042322160,18228597638108347640,18446744072378970352,18446744073449566336,18446744072513697976,w166,18446744072109424640,17577605424812667648,5711777382218878788,6510615555426900570,4195941955474750202,18446744072837712904,18413810998915563402,3732415143318664140,8575134067975061248,18446744072837136384,9847684267636293802,2315026818062655648,5495601301519879236,12658210811234942890,8391460049216894068,w145,w167,w122,14973359357260730112,18446744073701752712,1996519168,1012762419733073422,17506321826814554866,15046755950319947984,18424507211241815984,49540351826854064,4968672104816067828,723578337436019370,13474975696904305408,18229670572478745804,w162,14902075604643794638,10127624197330734220,18397485201154441040,17207390840222969548,w138,14766965554206919918,17364456273855836410,17316604797659443280,15982393049595305420,16927600444109941482,4629771061636907072,13835269164735971328,4539697694678990592,w141,w169,w170,45036683478958240,14973571339666640844,w171,18378345435309604812,3708701061153878256,17347918545228410880,18446744073703980970,3472553455593258232,3689573991236825328,71777214293606640,17361429550272098352,9996314394087787258,9838122218734225416,4919273040233415876,12718359414457806976,17349256393181688004,281251638476748,264707424448704,3689292520605548544,w163,18386788988828188458,18424507486119722992,49540626704761072,18446744073584310408,8608480566867674112,13310662445828208888,8608480567605882880,13527405908887011328,8391601336461096180,5208492444341520456,18446744072277895850,12297829381900372104,14973922350163955466,8084226246595113200,5479980024424352972,2319530761288458480,15042110719849943040,14177406397053944832,18446744072850558156,3435973836,5714803009255374848,18446744072850505728,808513776,13450838848278559402,9991810450861984426,18446744070219952128,12302333325698837242,12288821496021428746,13527405883117207546,9838676381184688138,5495742039008267332,10342674360942759816,1013009672410427118,17506092235042726434,18431262713763659720,18070969245931993800,18430136796676685764,18432951589394120654,w164,9857253686702243840,17721757996317431040,18080539541171272426,732409065076558378,5782710158698238016,17363893315312349432,18446744069423497352,17362767398225375476,1148435428713435120,9856278179370010824,10126498280243760264,12153113714985830536,6076556857492915268,11577066524949217450,1145324612,17908837185407744136,18438018216285503456,63051356870541536,16203951463051821056,18378907569219370766,68117983761924338,58547688522645712,18443647801720373236,17650732843681447936,18154287110368066544,4679311413463761136,13524516048731159472,17650807902529930308,12731676149540716544,18396359284067467084,21392424652505164,14736002834315136128,18446744073389534444,1280068684,18446744073703325600,1593859840,6866968313454157644,4195730024608447034,14612714913291487946,56295854348697800,14467813806296268800,18017488184300730890,14178457530170343424,18414373957459050380,15914683491453522000,16195191379033383104,4665800408420073664,14465782733441386688,13871298511519137920,4551519824092217130,14954993707731570570,13893816853258617040,3684788551609941930,886096747448503372,13890439101997695172,13898320521606512864,3508357643010846896,13891565019084669128,15042252281972052160,9277556796665397440,14177547959176053952,5479838462302243852,4539908800911572736,17564306556793713600,23644258826453076,18446744072547383994,2324335242,3233857728,18446744073695985456,13369548,18446744073658236144,821047536,14767528512750406896,w168,17506330657267317498,15046614663075745872,18384537738769792938,18394107157835742976,18445899584354713584,1157513409031327824,3526583422635012336,1084258103216312064,17307598285597372656,17577830755976937456,18216198479838769152,214699212,15728880,12320159733493923840,9847270842674219176,4923635421337109588,12302333050820930234,12288822045777242762,5497994422938029260,18420002855699152640,14902110926454845166,14178532589018825796,18377782339327164330,70932570320928972,17510051430386381568,922337200464252108,14754016683072998400,3688504170768249600,14703352063426612428,14973624116224786380,13892479829939060940,15914838024376868060,18445899635894321148,38281180957114504,17365019232399323388,18084954904991541930,5787125522518507520,9259542123273814144,3038287259199220266,17510262536618963712,22518341739479120]
def q40d3 : List (List Nat) := maskRows q40W [8,20,181] [39,16700679272]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l3 : LevelN true q40T 3 q40d3 := levelStep_fast (nl := 0) (nx := []) [] q40cfg (LevelN_nil true q40T 2) rfl rfl (by decide +kernel)
def q40x3 := toC16 q40d3
theorem q40n3 : 2 = q40d3.length := rfl
def q40d4 : List (List Nat) := maskRows q40W [0,8,13,2,4,28,3,33,85] [24094,2470529036,1723918,4475406,20408846,4496454,5644975121,5755923,636184081,22725,125525,229,93267,3549849184264,56602,481,29089,20851873,199760032,20916777,56618]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l4 : LevelN true q40T 4 q40d4 := levelStep_fast (nl := 2) (nx := q40x3) [94,149,149,2,94,5,5,95,95,95] q40cfg q40l3 q40n3 rfl (by decide +kernel)
def q40x4 := toC16 q40d4
theorem q40n4 : 21 = q40d4.length := rfl
def q40h5 : Array Nat := #[262167,2091,573,3662,79]
def q40d5_0 : List (List Nat) := maskRows q40W [0,2,4,13,8,6,1,3,11,12] [31470631,4947391042,28843,11490327,16415,48175,76847,19989590,9798805,9798949,11498645,4744355,8347,8491,28920871,13053944867,2053171298370,4773592099,11915307,4958014538,8128907710530,4958024802,4947834017,2053167067328,4773600417,4765092883,3416091,3447851,31880235,1430856786,1420666001,1420666145,4765101201,1439788067,3479699,13659346,21659,21658,8950827,21803,8951378,40818258,9070802,8993488,81047,33598503,81191,11084886,33607703,41681943,16189987,8525839,20751,101647,3882472517,23126,252487,1611271789636,11289525317,65583,11511845,27679,254095,75823,47633573,38045,38189,15698485317,38101,38245,99499,45211,45355,133277,133421,148527,34989,102431,29851,98335,34973,68765,26655,287,134191,89231,91303,91431,91183,149551,255119,256047,135467,257358,188687,41274947,34042435,18733761,18790979,92758,34027075,12359361,41495,60804293,189735,78234119,41313478,56549571,56602834,88215,36603927,41703447,46803030,5162471491,12582083,14121053251,5138226369,5138226241,12412051,5138378819,5150997523,17295504403,5161196626]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l5_0 : LevelN true q40T 5 q40d5_0 := levelStep_fast (nl := 21) (nx := q40x4) (deltaRead 94 0 (hExpand q40h5 4 9 16 512 [0x74095fa18204ae03e04802bc801875812d77804308c407c3140901e03779b2055e8b985f6db6d8633646386402cfa865b02409efc5500d019018335b00d00d79550cf0196d867,0x1fd619c1300afb80ff8692aafb8aa1906b30865f18cd92a8680140ff1a4081b5181ac06c041b0031f436dbc1286ee018fbc01121de0360230ea046ddffe040df76f870bbc731c412872874])) q40cfg q40l4 q40n4 rfl (by decide +kernel)
def q40d5_1 : List (List Nat) := maskRows q40W [1,0,3,33,28] [8111,4727,8143,4763]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l5_1 : LevelN true q40T 5 q40d5_1 := spareStocksLevel (ws := spareWitnesses (List.range' 1159 4)) (by decide +kernel)
def q40d5 := (q40d5_0 ++ q40d5_1)
theorem q40l5 : LevelN true q40T 5 q40d5 := (LevelN_append q40l5_0 q40l5_1)
def q40x5 := toC16 q40d5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40n5 : 127 = q40d5.length := by
  simp only [q40d5,List.length_append,q40d5_0,q40d5_1,wireMaskSize,wireBankSize] <;> rfl
def q40h6 : Array Nat := #[37507,66183,41611,914063,21015,12955,45853,922526,50079,551,25135,33459,29367,8767,4447,16879,2097663]
def q40d6_0 : List (List Nat) := maskRows q40W [2,0,1,3,5,7,6,4,15,27,8,11,23,22] [680139,1220759,150257821,184254667,1212623,967199,88703511,229919,213583,361117,524575,1966343,360855,442819,1423,2503,524567,75563287,229827,95961239,510181527,1415,770503,1229255,12490,14486,364702,284822,446666,5262,6350,526397,75153467,181291,182379,75907103,149798967,229483,231479,214063,215143,9387,10467,1122455,443563,1114319,680043,1220663,150257725,116801591,184254571,1212527,312087,443159,847,230167,1819415,839,770837,164613,12830,315934,283166,447006,4686,168460,8811,1868319,361021,442987,2441479,1868055,360759,442723,1327,2407,229731,95961143,510181431,755499063,755957815,1319,770407,1229159,12394,14390,364606,284726,446570,5166,6254,9259,10339,1122359,116703287,1278059,443435,1114223,3047583,689293,690381,217940125,525453,526541,967823,31189352477,77840415,75482125,75483213,48188030999,218546255,218857503,78970911,31257018397,75318285,75319373,75760655,50934235163,50934220821,59406221335,143016011,59352039447,143018007,143000591,143000589]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l6_0 : LevelN true q40T 6 q40d6_0 := levelStep_fast (nl := 127) (nx := q40x5) (deltaRead 94 0 (hExpand q40h6 7 9 128 512 [0xd919cc19f849f980f1914d55dd59319f731379871a9c04f556aa0bd4dd35eaa34f577e6066e66680e69acf57073e09049e,0x3c2487cecddcc625257826a7e11efcd77b167e0e377b6703d6e1672370884e2cfa973d56a4c48817f23e650791f330f3da1b30f554dd732731a67,0x1b99f994e02bdb99b52e278ad49a3e8ce6932e78ab84cb04e09f58ae124ee23879ed0d987aaa5d7347350316e69303d78d9f4362eb859b6,0x1aabcfc91eb83cd67e6b3730bd8b7313e7ad3d67b52679383cddd5cdb9bcd8b6e0f7b9b45cd0dd2079a5f8ab83f9b85cc7cd5c2535f2bdcd7c1fcdd89ae9dd5cdf9e,0x1e122572e6f33a39ecf01fbf1f18f21e7b738f3119cd67eea2c899ebbd8c9aa9eaad555ce5ce298d3dae73e74e75cf6b844a9eaaaa,0x3555aaa8f63c556aaa8aaeea2c99ae8e7b3e7ee67ee67c790f6a9e29ed555cedcf00cf55555556aa,0x1a3d8f155aaaa2a9d798b9db39e373873bee71e78e127aab5505ea6e9af551a7abbf377e66e666f711cd3557771aab1aa7,0x63c4d8d7386782fc26f8241e71783c27c249c26766fa073cf362dbc91f3f36bdab9c9eb4f56a4d2204dce6fdd5cf7c1e0eeae7c373a3f07b8f3da1b30f554d,0x1d573d73ca67b9d79f79ece07923ee7cd55ceda29e2b526b8513bab9fccde77cf1412e132c1383cf018ae124ee23879ed0d987aaaa5d73f7400316e7f,0x16da59b736375e80de7eef059b4a8b3acf736bf3fabdde0bc1ebdd5d03c1eeaf4a4e17a0929385ee124275aa12d57412d3784ae796f402d735f922e5,0x1727e81369a2c5621830b1562ac60b4fe170b6a21d845c2d0ae16170b68718279701f3e162d0ed087a1f7ae72747531f2720998a1,0x263e43158a1c21f0b5d06218b439f07a0cd99786f0698bc375453daaaaa91348807674301d9e1bd0fd089e8242c9ebe24f2c4cba85a3d61742e,0x22d08e])) q40cfg q40l5 q40n5 rfl (by decide +kernel)
def q40d6_1 : List (List Nat) := maskRows q40W [0,4,2,1,12,3,6,13,5,8,11,21] [35803229,87133,36069661,35803694,332334,163271214,36311598,35971626,377391,68178023,256782607,145679,323687,134394127,324879,143919,44339279,144463,134430791,166727751,143887,61301294,61448748,61588014,61809198,61469226,64757863,82087,34103327,82975,25604487,62855,75143,30638247,102064295,30639134,2471,1048879,235805,32448779,2447,78367,2143,383007,1054751,768285,543005,415775,550943,1058847,43039,247839,592158,772382,624911,262543,262239,46047499,110791,111135,774375,303503,190533931,458983,151779,152971,151659,152843,687,1231,180453,532707,471271,743,679,409799,106695,135399,1255,1223,590055,770279,44236943,364847,365839,364943,542093,533899,1479,414863,1062279,42127,246927,397437,180797,75005981,181341,594015,327775,139387,213535,410143,119357,393759,328223,586287,139835,275003,107039,1567,475694,623151,368735,536671,356415,598111,164951,163927,197719,623695,17371167,759055,102154271,1065007,162059]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l6_1 : LevelN true q40T 6 q40d6_1 := levelStep_fast (nl := 127) (nx := q40x5) (deltaRead 138 9 (hExpand q40h6 7 9 128 512 [0x7a23a1bd09fd07a1dd45ba20e0616aa887611685616a1c2c2c703a245860183854150c14305d160aa394d67d4adb5526911d9d1ace8e,0xee8c542e8fe8d381e69ba3b5785bd83a935d1bd1ddda1e0eb41e120f85bdc249dda70f3d886cc3c58ac5d21d23d1e5d1e7032e165d5443b5eb22c702182860,0x1860e150430549aa9729585aaaa44e93f222e9433f49bcc33f4a30c8cf0d67869662bb3c3444ce0d618bc34d9a6cd06a5cba97709b6d2709ee0d,0x3b8343d2ce63c98dd2fc1dec204f7ee0ef614323a3f073f89f4db6b37a69b66e6e6e6ee13d26ae0d7acf9fa6dec58b1fe9cd49c1c6de267ba773962474033a7f31be46c,0x74989ee66dd41aaa5cb9757506a3fd398fe4d77122791f7533a8b552e5d49ab85351fe9cc7f851384e6ddd4cae0f655752f07b2a2dcd82d16,0x7a9175d3afcda1ea52ab23e9ed4f16aa4c1d77160a2e3f8feaa972b2d49a3e9a213a167f2543fd4e2c5bcb5049a4f2d44e6c6ee84e85,0x709b6b993a77a87aa511ecf6747b162d5d5af049ee862ee27ee23fdc4fd27d64e17b1640964cf41e0f44e66e8e4f257b9b5faa03d0e1ea2eaae94eb3c591d09e67499aeb6,0xe6bf5bf15751f5c1707a31bd546ebc0c85c1e6081d9d29e1a84c3693a9909337a9f45baff2e2d4b953b014ee0fec0f0872ea87baadeec0f25ec1e155eac5bcf35e5a9af13dd5a824cdeae5,0x6d789f44f57a761eec4f5ff2d126e8ac5bb157b1fcb3ac16f62e8beb1599d11d645d8c5e83d664a558b142dec4cc23bb0bb0fc95ef13eb4eb5589eeb9f24f344f0839ef42e927b839fc8bb19f3dc273ee8ee137,0x59d908ed8d69b5555dd6f69eaaee0e0dee0e0dee05])) q40cfg q40l5 q40n5 rfl (by decide +kernel)
def q40d6_2 : List (List Nat) := maskRows q40W [1,3,2,0,4,8,28,6,80] [20027,2569881,2087822321165,11319,25721367,1995402781,20637215,9407007,17020959,9366555,9395231,6551,134551,135063,97683,46135,31823,68159,32039,28291631,57951,41055,17499,28735,28733,57935,41039,17483,28783,28781,20542,25943198]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l6_2 : LevelN true q40T 6 q40d6_2 := levelStep_fast (nl := 127) (nx := q40x5) (deltaRead 200 4 (hExpand q40h6 7 9 128 512 [0x16c6b4b36ad52cd5a7a94d3c6bb8168d033ac596aad74bb5496aad2d55c1cd5ab75fa34a7efa6f602cc1b2a,0x5592f07b06cbb05836765706f61631d825af032c76efa0078db8563b8578dae15e36e158608fdc2a358b2d55aec36a92d59716aa9ed542465a5ecbf60,0x755143b4b0ee1614821f65f663453f7d37b11667bfb2a598b0d955d8ac6a8d8b9b91621e7b43661eaa9ba444cd91a26ada,0x16ae96f116aa3acf2f88ab56edc5a91ab533b6d61f6eb2a9118dede51b17d8d58ad56ad5358b4c3eb7b1b57b47b4c4bda99a8b61e7b49da63,0x1676ab2c3d5537488996a84b5578fdd8cd5aabc90e57])) q40cfg q40l5 q40n5 rfl (by decide +kernel)
def q40d6_3 : List (List Nat) := maskRows q40W [1,0,3,2,7,5,10,9,15,6] [42189,28877,11912333,104747,47499,80171,843,459,39691,2162979,2320675,54475,1609753611,13623335,6399078,7673958,25159,24775,16173575,70711,30838,138271,37943,105527,29069,11914537,4944434213,156971,54667,40243,24346,55603,69931,31027,38195,195891,3878939,196663,48470055,33171495,270391,3840029,8522782,11494430,6414390,10633245,49916967,119951,25617423,30871,25528343,66717,271415,5139507,40087,65467926,9827866,116879,80015,35351,4097039,3859479,3893271,3982359,89119,49694,273463,55447,65936414,65513511,30177803,13634603,2195975,17814393863,2195591,10583699463,56903,56519,3846221,36427,36043,106699,197711,15307853,139851,160327,198855,30204971,73291,160971,72907,30446635,42993739,25570379,71239,42991687]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l6_3 : LevelN true q40T 6 q40d6_3 := by apply spFour (ws := spareWitnesses (List.range' 877 96)) 24 <;> decide +kernel
def q40d6_4 : List (List Nat) := maskRows q40W [3,1,0,2,4,10,8,19,9,5] [70951,25568295,161839,13189165,15467,31917,235,71982,52526,25549870,25707,31015,25528359,13192237,107819,66859,5140006,40231,13193261,162863,7256109,199727,3009575,275535,34919,68711,89135,20405293,55591,200975,164135,277007,34861581,84059,56407,83724303,8962567,8987723,8959059,9201739,202783,57414671,90203,204311,14929430,6704629774,15077910,106590,202843,15333459,120989,6412821,5980693,7687701,114971,56133127,115627527,42958871,11087382,38167,25535511,2472045596,120925,108635,3080215,279583,43026455,105751,25603095,280607,164955,281631,282655,104539,283679,284703,10639449,50319,30871,5474775065,66715,49309,26362955,12339275,6409299,6443091,6660185,119004249,63631,34967,63691,35027,68819,77967,71838,52382]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l6_4 : LevelN true q40T 6 q40d6_4 := by apply spFour (ws := spareWitnesses (List.range' 973 96)) 24 <;> decide +kernel
def q40d6_5 : List (List Nat) := maskRows q40W [1,3,0,2,4,8] [537947,533719,1329295,2497935,534679,533790,2843215,5359,4911,4541,3325,674395,10427,668011,665899,666227,668339,540365127,662647367,342175630,826511,281236697285,672633927,662966087,274391,1602391,342174422,825303,488478,827547,110731157,78540437,132536917,825879,5339229,3217423,3695,1336591,3216975,3247,826575,5435,3219163,276055,1604055,6063,829391,7919,8891,4155,8765,12989,10039,3295639,198103,3099446227,4357135,773583,788303,195351,13047,10543,13103,8443,5446999,1648935,1651047,9533,772455,772431,7518351,774567,3932781,18223,18287,18359,18415,18479,9463,3511,3134,6895,8047,2329231,2329295,826839,5472015,5499215,833623,7729615]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l6_5 : LevelN true q40T 6 q40d6_5 := by apply spFour (ws := spareWitnesses (List.range' 1069 90)) 23 <;> decide +kernel
def q40d6 := ((q40d6_0 ++ (q40d6_1 ++ q40d6_2)) ++ (q40d6_3 ++ (q40d6_4 ++ q40d6_5)))
theorem q40l6 : LevelN true q40T 6 q40d6 := (LevelN_append (LevelN_append q40l6_0 (LevelN_append q40l6_1 q40l6_2)) (LevelN_append q40l6_3 (LevelN_append q40l6_4 q40l6_5)))
def q40x6 := toC16 q40d6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40n6 : 564 = q40d6.length := by
  simp only [q40d6,List.length_append,q40d6_0,q40d6_1,q40d6_2,q40d6_3,q40d6_4,q40d6_5,wireMaskSize,wireBankSize] <;> rfl
def q40h7 : Array Nat := #[34303,201279,21733955,533063,368207,6751,235135,103103,33559295,168767,301903,435027,665429,21867350,568151,335711,21634919,21701483,501613,468847,402291,21668727,270207,136127,70655]
def q40d7_0 : List (List Nat) := maskRows q40W [0,1,2,5,3,7,4,15,6,23,27,40] [96351,79967,71775,112735,2391,43094,303199,46111,54303,78943,70751,1367,42070,45215,188559,78031,69839,110799,471,49359,45199,155791,57551,455,192719,307407,41159,18915343,217415,90132551,45595,156187,94811,78427,70235,111195,851,49755,41555,131135,241727,18776125,28942397,45365,20443199,18739253,22175791,57407,53559,20451375,491575,94581,20492399,90239,28946543,110965,36983,49527,278623,96319,79935,71743,112703,2359,43062,303167,1183,1167,1563,95295,78911,70719,111679,1335,42038,217231,94383,77999,69807,110767,439,49327,57519,454831,423,192687,307375,41127,610359,90701863,217383,90132519,94779,78395,70203,111163,819,49723,41523,81975,851999]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_0 : LevelN true q40T 7 q40d7_0 := levelStep_fast (nl := 564) (nx := q40x6) (deltaRead 94 0 (hExpand q40h7 10 10 1024 1024 [0xbbeb66fcea9792f57d692fed57926bbebebdc9f5695fab77f6adfdf78354bb526bfbf6799e0cf76763b3b1d9a9d9df9f63058c7e,0x3592d6fcdef0b5ebc33c0019d83c76d76d60f300780c141eaea77b26cdf8,0x77fe9e19630cec64cf18af2bd4f2c1296c12c578a0f8f08fcfef367e3d6bdfa87f3fbc08f96e9896c1297c,0x1b04bc2d7cf531f5e58cd56094bfb5df5e55825fd3efef0ece67bbd5d15bfb7bf67f7ac68fdfe701e0027f3f,0x8002d7bf7785af9e19e701b5d74c60e01828969f40faf0a7a81f5f5eaf,0xe9f74d7c7ed7d3c54eb3c44d15eaf578b5f68f012d7d7814f005dbff3f5afde33f3c327219e,0x435e9fcfafa1fb749f9d0f4be6d6de9393fcf0cf93f5f5f5f44fcaefaea9f799f3f3a3dc9f2bdbb3ed4,0x346de83ebd76fd753cae54eb3e86dabf9595b5f43f25f27b5937f7975f78000e97f9fd5d5e0,0x1b1b7e434f0e97f77233c90fd37c849df53fdbfaa7eeafaf14ef760fd3ce7bb6f5637f4fc31436fedbcb5ead2d7ff0,0x154eb3bcedbfd1f6c078cfef97f4f5b03e33f3c334939e1b7f147800008d29f6c178c1e,0x2000183c5750f753b6fd1dfca77b653bdd9d216c1f31d754fce9c97921d2cbda9e1de16c078,0xad82f000e097803fbfac72fefb1b7bfbe5e97b4edfda4849d3ec71afafafd5fc176fff3faac7391b1dba7e77bb357cb6130,0x17a7e30a9fedfd47ba7e77bb07e9e13feb1d2763bf4fc31e16c0f8778016bf78e078e,0x76bb6b079c03c060a007abc5001eaf0a0f0002d85f19f9e,0x415e500003c0000382d86e1e034edfdeaf280001e,0x116c2f800e078c1e70f1445835edf6c3c4e27e08c463ad88f65b133cecfb62bc6104feee6f5b17e,0x4cfcf0cdf3cf0b06bc51e0067809dd7d13fb633c621e0000c1e2a2a3a7d3e,0x19f64fa7ed989fbb27bec1a89e3b55936725e4e5ed4c6bbafa1595151960d6b9384f012fe7ed5827d9212739f9ec27150a9bbdaa,0x38ef766f8ce238c9e27cd54bda959160d46530f6ad93c799c8df836d337278dac13cdc971b5b9213f0ef0b62bc,0x25b19e019e704bc019d9d63c67658f9d9d9aae97b4edfda4849d2bd5d8e9f9deec1f7737877e58f363dd8fdd3f0,0x1cfc785b17e1de0006703c76d76d60f380780c15fa7d7a9e163558e1e65b0fe,0x35e282ea48aef746ccb637119de536763e5f3ac16fca6bb196b5d0fafafc6b9d3e87d7d7abe3f6b293a7baa751e,0x1a0fad287ebc97cdacafcafe7847e7d7d000ef0ef23e71ea0ea74eb4ecf00ce69e,0x71ecdcc7bbc0000e097f9f9ccfe97f3b7e7ee7e55d4914962bbddf63ffedf4abb9a75a5905df27f878c0,0x11e000001c03c060a458cdea207c7a9e97e2c3aafa7c49f50758cf5df5fc,0x129de8fea3ddee8e90b643919de0e97cef97b53fbcb1a3ca783a5efe1e11642f825bb83a3bd912736dfb6,0x3e2bebd4faf0ef590db7b223b57f0c78a3c058d7e00038247c4723c57aa3d15ea8,0x7b7c57d47bbf4f52c60e79db963c73f3c3b3b3b3b3c63b3c1d2f7a59636fd63cebdbfd5d3f64550b18ac69b1b3ec7acb20285909fdeeaf,0x1dbdd8f3fb1ee34f91f669e2c13f14b18e45f636fa472c7cc48e4648e48e7e7860b04a5cfcd91cd91dee6cdfc582fc67670b1bac75e4ed86e6f,0xd8fbc8db747365903c01643f4fb7f472c89b233e58f43dd637d58fd16415911f6457d1147aba9d5e29ab727d376fc6ffb20fcdb3cefc,0xd917763d91bde315f5b2e9fceaf97aa5ecdb4bfb521e498efefafef97b52f08fd5bcd5bfb6abe5da939fdfb3cefef07000b0938fe,0x1fb23ac92f3a5fcedf9eb5ebc3bc000e078edaedac1e700f0182bd5deafa79dee,0xc623f4f0ef591f648d927de315f4faf0af06d7dd572dd572d8cf6094be1ab785b25ea78c07edfc51e00,0x405b27e25b2525b257e5f183e5f025f000c1e160d78a3c00cf0b653c4b2cb2fcbe,0x260f025f06780c1e2be3ebea2c67abaaec9cba7f3a5eaf2c9496c9d97f6bbebcab04be2eabb27bbcd5aed1fd5bfabec95b27f6a5daefe,0x87bbce8fcedf9fb3fbcb25ac99f37d941e380b28aca5f000002d7bf7782d92b26fc0cb287c70,0x46d76d60e0182bd5eaf16cad1e025afaf014780356fd5bd6cb78cfcf0c90678,0x34eafafa75d574e1e1b3f6de77a42d97f63bcaf75b31e76ec76a69faec94f6bf975c9d6f90f04be6d5827df609c9fe7867c9,0x7ebcefaf7795eefa7799fdfdfd755fb83c3763b53f6d6bff86adfde0e7d827f946dac95a6da4ed9b5e53e465f2c13,0xed48d82727fbcb25bc0074bfcfe1eb663c5953f21642f83a5fdde8ef243f4c909395ab7db35eaef77abc53bdd83f4,0x1f0ef590db7b2afb57f0c79cdbf592fe701ed9eef767485b39cc75d53f21dfc97921d2cbda9e71ed9eef76487653ac98a,0x2707d392cbda9e1deb603c2c99f001c12f007f7f5959fdf654f7f7cbd2f69dbfb49093a7d8e35f5f5fabf8,0xac9afd5bfbddfdf656d95f65976afe77bb357cb67707b57f186adf6cd77bb57f3bdd83f4f356fef595d6585967dabf863d6c0f8778,0x85937eb65bc1c0f1db5db583ce01e030782bc0594de00038247c,0x113e4fc57abc57aa7dbfabebc594de57d7d7d7d7d7815e000382467c9f809f6fef,0x80000000001c16cf70f01a76fefb65bfb724780f183d6c2f80,0x80703c60f3878aeae9bac9ce18e3db31deece90b64398ed566abb392f3553d54bda9af35d93baccb6835c9c,0x4d56025fcfdab04fb2424e73f3d849cae571ed563bdd9aaece2c9ee18ec6ab9aa97b5336d6d0e1ed5b3b1e67324313c,0x76d64fed8938dac1aac919709ed48c849f0ef5b15e1650780cf3825e00ceceb2d33b2cb8ececd574bda76fed2424e95ea,0xf63b57f3bdd83eee6f0efcb2d6cb7b2ebb57f0cfc7ad8bf0ef01650f80ce078edaedac1e700,0xf80c1c0b077800000b093800d7d6d26bed76d2f6bed373b77b4edfda6ec9d3ebcaf000,0x40000000000060])) q40cfg q40l6 q40n6 rfl (by decide +kernel)
def q40d7_1 : List (List Nat) := maskRows q40W [1,0,2,3,5,4,10,7,6,11] [71831,52375,119839,30875,40091,23950,24215,116895,116767,22687,18071,80031,79903,28046,9359,911,55451,67742,129182,69791,299039,31887,300079,301103,17867839,7267391,43311,43581,72759,70715,13618239,7257151,33071,33341,7284791,60719,56411,35927,106583,22655,9327,879,17867871,7267423,43343,43613,160855,72791,13659167,70747,13618271,7257183,33103,33373,7284823,60751,20559,71767,52311,30811,40027,79967,22623,18007,9295,847,55387,200735,31823,56619,4305963,201759,3183388703,3709070359,8938527,8937743,3714588695,8938007,7671357,8946751,3007043639,7246391,3846191,3846189,8951087,22319,9017407,39114815,302143,111167,9395263,303167,7318583,3870767,138287,46895,94511,17044543,304191,154687,37423167,90687,14893111,7260215,80959,36143,11084855,36407,16184343]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_1 : LevelN true q40T 7 q40d7_1 := levelStep_fast (nl := 564) (nx := q40x6) (deltaRead 185 3 (hExpand q40h7 10 10 1024 1024 [0x3e000000000000015f5f5eaf60f000000,0x200000000060faf2b4f69e36734c5b5187800000eb6a7fadaaf,0x39f9e0183ed8efc1eb66fcc8c938b67f0f000001bedabc8b6b303c060a3ae9feba7ebed97f,0x1afec74e42d90e9db5df6d378af2bc00af2dafaeb6c3123d3ba7f7275f5f5f5f3ce9fac85f398eb23baca2f5b31e6485969d96d8f80,0x1001d6d24fa72fadb2f327d9e25fcba97733c4b0f8f296437d2cb58f08b6bfd752fa2cbcf23763d4795eba8e80,0x5eeaca8afd7b659475aeaca7a181af2da0c1f5e36b15f5e500001e00002865b678,0x102819460b203ea42964859496547d96d9e0000dde7eefba311edd61e06dfc08963c47b4f,0x365bc7b763d5fb6bc236d768d6dbed7ff57edb12736d96d0e0f28d5fdab56da8faef746236bc1232f99b5239eaf2aed1d2ed1d2bed7ffaf91c49,0x383c000057aa46db4c48b057d7d7e57b07acbff5865e0048c6246c9291b297d654f98b2e30b04ada58b04a25f,0x460f183d9e76cb6da3ac24efe87f11389c2db785b71b2c81b05f80b2aacb1e9db3ddbecb9e8b6e765b47cb69e2765dc4e2cc0813e8e8edfd1bb38f,0xcb1fd0ef08fb6efddf90cb20becabfb2ea3bf763d65e79de8fa3057db33f5f849cd5eda2c9db79e2bd5e00af56fb6f712393,0x1cdccafafafaf9e499fabd5e00000174cf7f5b7dc307800077f7e7e70f00,0x10000000000000307c7d907e6ad6cd79de65b7f5eafa7d78a6adcfe,0x1f74622cbdb2facc1ef18faf2bc000015eaf00000057d7d7d7f000f,0x78fe005843c000001afb5f6fedfc0378c00ec9e13c01c1b9838,0x20c0d7d9dbfb4c00df9a785871e000033b076bed783e7e9f806000f,0x6c12abbb3f3a72f9611d699df3faf699d3eaed3b4c767e799f834c97f3f3e3353b3c612e6994c5d496e056fcd37d395e60fa,0x7c29a59899fcfef65789dd673bacfc600f0dbf8019e032dc0c01e00c0b636322c36c,0x6323232323232323663727b89ee5b85bd6e1ee634dc9e5d4f9bedc4cdf6e2e69909ef9ee4f49dd4fb6d1bff6f60954fb57f37325fcb11bbe9f3fef74f7334cf69e,0x767ecd334d99a6cd367e47862aea48adfb16e16e6cdee6c12f2ebb97628d3a8e3dc9aaeadb1fe8dbd13ed2baea79d69663e4e87d1c,0x353f9fd75194e57aa7d9219edacfcf00cfda97ebebc188cfcdcfdfb99be88f691389f88d233bdb93dce9fdb8de,0x4cd3b27f7577adc7f19f1e19a4f3c50dbfb4b706b4ad3c153acef6ced3aea2fb727c66fecafd3d6e578cfcf0cdecf,0x450f5078a1e287802bebd6e5f8cfcf0a1e2acc2ad5eeecb317e46c80a123fdf9d160bc6b8d9ee6c,0x1439ad9661e6bd96634ecc8d738d9ae3b659031d1db2dc8d7db2dcdd73d7b271af64732ea48cfc7bacc4b31ea46c8291fbb465fcad25f2c59cb1679fdf5fa6569d9a719a66c,0x1d36736097b658831f1b2c17e3cc5d772ec3db2eaaba92dd2fcd8ca729ee4deaba768cad2cccca34aba77275e57a8003c,0x543c015f47f5ba7fd9f9f9f400ce9f568ad2eb3d2eb3d3d5a72eaacdecf2b6fed2dd1adbf565bab53acbaabd7552dd2e5bad75566f,0x2ceb753fadd7fcfcfcedfdaeeb5a34a3e8c5d3b3bc2ef0ca96be5ca3d574ee09a93a9d586cb636348d227138dc8dc8d234d9a3727b89ee5bb1b8b76773668,0x1dc9e974ecf65bb5a6e5bb7a109ee4f727a4ee9dd9a3736f2c54bed37325d32c46cafafefe599b51b99a669b34d99b334b33b4d9a7c3bcec7dd491f9b16ec6e6cc1b0,0x297975dcbb15a501cd2b1355d3b563fd0dbce9a52e9d9d69669e4e9f41ea7cebeaccda32bd5ea8ec4867e599decf33f6a5e,0xc7e78336467e6e7e6e63806ced9db5db9db3b55d6efd843b2de0b05fae9aedced9daaed7dafb5f6bed7daf72e9cba6b7355b1aadcba6a4bcaf5000,0xbc00015f5fd6f0ff67e7e7d00307800001a7b472eaac1e000,0x3d6f17f5bc7f9f9f83ed8efde3c6f86cc1e00000d96f2c2de6df83c060a7d0000,0x13c53e8f0050b7aab2debc13140263d5f5768d599f4fa36f4cacacaca3cb343da56941dee8,0xe23ebc6d62ac80fab32aacd0b326cd1f91f0015e5d35d61cfdd35ee8c47ae9a61e0a1e1bf48f229a7e8f5d350d96f8c582e,0xc7c12765bc160ec4e270b7ca16f9ecb206c24d7b2ccbd7b2cd29d9a9ae71b35c6cb77a365bc91389c04ee9c8366e42e9a9c65d4919d0ef08fb7d7d1f90cb20becccb34fe473ee9a8,0x1f23d1f4fa0001e287802865bed8262804c51ea7a8003c,0x2a1e00afa3fadf7fecfcfcfa019d3e05bbf60ef7f127ae9aedcedfdbf81b3b6bb73b676feb7779aede7ed76f675bddafb5f6fdc,0x1eba6bb7f6fedf74d49dfe016e378001c16fe7001b9db9db9db9da6e75d65da76fed36a4e9e16e3f8000,0x781e3b6bae98c1e700f0183edf9f143c00055d58afb7f7c4623c000,0x115951e28bb4aae98fedf1a4b2d82d0a6bdbd6bada86b76dfb6f4dab04e5bb4b6ac13ad74edbc9dab04f805bf543853bdca39bedfee2cd5e,0xed70979bfa597b53fbe3f3cafd3c712cbcda76966c7692cb8f6927f4aeaef2bfbd2d59b3566ef5794f578cacae55da4af,0x35ea7e9e69fde59ad66d6966f769e19f8afacb35a85d79f759652cd7ef695b9afd3d2eb28ed91db3bdcd9bf1d1db38dde9f37dbf9c8db76cec,0x3d9cb36fb7f0b05a5ebb4fb4edfc4bc16fff0582dd2dd7e974d97006cd25e016fdf00016e472cdce0b80786d76d76ced1b5274f,0x1d3eaeb0adc93a7d9bb67049d3eb3f4fbb53a2aeb28b37aed3afa876e652cdffef54fabe75962cddab175d4855ddf42741944e8757548654fc6d654ea6a,0x33e4c76f9b7feadfd75ef7d4fac26a175d77d87ba9215777d34a0329d5d48a90cfafabc3b2869c9e4ddbe6df3afa3e87a6af,0xab91575656546466bef767676cdfdafb0ec8cd988c74f25c8cdf9d9a675c0793c84e3531cc8640eb63f3b34e638cececec,0x18c4643206232337e3732258ba66c268cafc7f6473d95eac6fcdcdf75a65d699756605d75672e463732975efd9cdab53ddf2635e9af49c54e8,0x19d6df4e9d7575d33b7f1b5b799267c98edf3dea13efa7cdd376f4f7f11c9f12cfb52bfacc2e2ce7b0d6af0fe939f5f5751f57ba761356b,0x3a6bd3953a13dbb4e994ba8b6f2fcff6b6f53a9d4c933e7cfdd93df9409fb657cdf4ef766f9e71a727e9f06a50e,0x24726ef71471376fedf702f37baf2ae9b89792cbda9fdf74cfdd6fe00e97802ea2eba8bae99b3a7fbee99f9725cacacf6974cc9,0x3a6fba664effa7d7873e97517559d5673d9db95e57b299703531eaf1857aa7759cfabccf607e9ee7e59d73b3bb2bc31fb7f,0x114780002ec0d17607dc0fe30780003078])) q40cfg q40l6 q40n6 rfl (by decide +kernel)
def q40d7_2 : List (List Nat) := maskRows q40W [2,0,1,4,3,5,12,6] [8401967,3794735,16051247,10420527,9103,1071375,26767,1089039,532904509,76607,3830335,753354543,750807343,49439,3826975,3826973,3831455,1284255,3847999,4042815,965919,1284767,4047423,16239,5215,1597243,1600367,1278831,32623,1915963,1279599,1914975,1492283,12328767,5759,6060647,1492271,5071,2342255,5743,8929135,1067343,9885263,1809723,1835839,16495,2872111,7119,1535807,11902527,1496894,9534,3743,3739,1494063,1495871,1278527,1278511,1489951,30363,11479,29663,2527,2399,13519,25807,6863,8671,3295,3279,29855,23407,2764879,1285231,10351,1287279,1277519,26430,6167615,6164255,6165151,76831,1317167,53535,4892719,53791,967967,1286799,77087,1291055,40479,3297307,960029,3298587,961309,2131487,1280031,35645,35643,8835879,5439527,8850711,21399,8820503,8092199,5437735,8107031,19607,8076823,18063,13199,1080335,5420815,7469583,5451023,2658333,5231127]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_2 : LevelN true q40T 7 q40d7_2 := levelStep_fast (nl := 564) (nx := q40x6) (deltaRead 237 0 (hExpand q40h7 10 10 1024 1024 [0x1a1c5d81c9abdb3b6ddeecedf704731d773f4dc4bcb3aacebed4d7a6bd3d53a13dbb4e99b69dd45b7b3a3e7f76b6de6499f3e7eec9efca13,0x7a7ed9377bb37cf38d39374f9673cfb52aea2adbd6da9357ae98e247cba8b99bd9b6ba8b6d7607b6d2376b5dcfd3e9dd45232c8aed691ba8a4f87785b93e,0x8b81fc00e63a5e00c6ceb3beea2eba8acf0ed9da59db96776699bf34ba8a4e9e16e5786780033b078ebb5baed6c,0x11e600f0183c00000398eb826870f143c508cdf943c2dcbf,0x8000cec1e2860f2860a1e283ec5aacd7b5aeeb7ad746d56b2c13aeae36ac13fafadab04f5d27d3,0x1adae4ec139bb78da93a59d1fa961ed3bd673e95611fa74b16bc2dccf0ef0009fa7fd88e8e8e8e8e63b538049c8c8,0x39bf224a3365c059d919b3059d9678e27704e6fc8d9deecd9bfb6767676762c16972ed3cd337e72e0ae3399d702673399d9c4bc62c16e96ebf4ba6c,0x3705ecd25e0b7378036bb6bb6768da93a49b0d6e99b3b6acf293a65da9d161359dd5769fde1f5f56615d45d5611d3fbe8123df1c6bef7366fc6be8e13e8e8,0x3dbf9afb3b35f6fe8ecf567cb1d5235f560952c2ab3dffbe1b51ea9d4e1d3390ba7a723f161d54e93e9a4cdc474711d1c584bc0,0xc3a258e85c192cb74f6467348931d4eaefe8f73e8f3a6e2cf8e6fe7b86fb83792cbda9f523d5abd9f3577859f7df76bfa974c59f5567e57abc,0xc8d7a9e0bb4b4f6de4fcfc5d83b79d827f47b4fef03ac47fdf70778b356c12f5d5327d754fdd53bee0fdf754fcb2cbfdeafaba62ac47df966b59fb2e7baaec1d78,0x1ba637e4759fdaed00f8fadaa0fa195d3aea484ea72fed657b2c47f27d3f54b5611fd58b594fb407fa7f4fef9fd6bd3d487cfd4f4bfb5b7,0x6be9f393e73d4fdbf47b941d609cbc7d3d2ff6a7a1eda8a78a44b47c7a92f8224ebab40e462bec6c91965b21246a5a,0x646cd791f4b23cf5a0b225a0f2f89659659659196b5c8d47c0da8a7ed7c1d1d14236ad0fbb07f6bdd127db51487789f9446ded08fefef,0x539341fd53ae9faa7e9fd75195d3ae4ea7d95f3fe9f5755d3145e0f574c5729ee52e98af4b52d174c56b54e8ea7d5a294f,0x3cafa1d59474e59bbd92f93ecfa7aa2c2eafab456b231e6d650897e3f2d17f2324fe9d609577c7efceaf97aa5ecab04bebeac74,0xc5825c6c963a5e2d908e8e43ac1ae8e8e20edfd68dcfa42d83e4ed16e10dfd754f4870979be2425ed4eb6423a2c1aeb7fa3a2c1a9c4e3ae118e8b06bae128e8,0x360d75c1bbfb55707cf5568274ed16e979709f37c2770a6fba7e59f5c2ba8b85bb789ea4fa7be727b53b53cafafe3ec85f67e9d1ee9bb3fb11fde1bfa42d1fe6f,0x167f4bdfdfde05a2fdfde97ac85cf3a5cecd3acd8cecd3d8f767672793ceb467ad1cf90b1cbbed17e90b477b725eb3e25e965f90b85fbe5e90edcf965965f,0x77259773f73e4ff2be8166cd65121e57a42770a4df459f7ecb4a7c9d6de92e7d757f7d46fd7df6956dfb2baa5fe9fabddf74feb9ad2badbeda5,0x196c74b3ae7f3fa590dcfb21a9b759b5b7976f4f5a3dbed20df2d9f967eda452da592cbbd2cbfdf5f5cc76e711d18ec71e76cb842bbceadfdbee15e6f72cf8e2cfe,0x1edae6fec5a5f69c780cf0011919a6699e3045c1905c31e3078c1e1df8f97ca7c78e97a425,0x3c67243a1d1691f4484bcf449efcb096d258654b74f60fa9631212ee5a77af92cbd1d169342ef1d72fb92cb1ae25965b21f5f59b766e76be9f4c85a0d68c5a43aed278,0x1d71aee18965ba7b5dc33919ae5e46b963969e711d14fef8a75a83c453a2e17e8fa96d3ffef7449fa7abbe92d71eeca1d6a173f2d28f64990,0xe795f566ee5090ab3e6d49fafcb4a7d561057530dcfce96d2afd5f2c20fcfc7a3f1f4b4afea2ef2f91db7cb69fcbf2fcb4fcb3bbd69ec8d9112366f48d0b3ead4ab48a46d2c91,0x4c48a5fca33f1170de399eec567995bd9bfb4ed31d81778e5a9785de59bfeacdfa7d394bbc3f9f47d48fcb5e57a93f,0x1cfafafef52d55ab3e7ad2fcafafa18f30b0abeeb3fab5465fb11ebd5f4fbb4ac2af5d8727d76bf8baf6d52f73fbc5d832d826fefab3afed53fd3d760a9e,0x434fef52cfaefb402d38d298d3ccfc2d918c8b0db23232323232323224e3727b926726e1adeb8724b46af3cba6337dc3b9bee1ecd3213df3933d312746fa,0x891a77f6ce8e23b67639612f6fe8d9dee6cdfdb3804f9f9f858419ee0a382e1fa751c3c1c28,0x11c3c50f1434d9b9a50f00ba839f5f5cf2bf7fd3f6ff575057005c43407006e70a,0x8380dca1dbfb4a1a769d43e47c05d41e539e0ba8352ea0d4ba8373c1d9d9d9d943b3b2a749d78a,0x23c45c4905c45420508bcb3722844d2c4ee2299ee4c2c259c2665c4193ba7ae23e45d41389b89f4e132ea0eaf4de2ea0,0x1a2c20a3f2aea0af52ea0706e600a1c302e25c14237c6953a4e832b050c142263bd3e,0x17cdd13853d09f3f76266fe0b773800034edce9b53867373b4d49b5385849da6c69c349c99f0c0,0x100001c30700cb8a73b77b77b4ed30069bda42e2c8eb8b62c33d48e434858671389c2e2e85c5fc05b470,0x7addee8e8e8e8eb89ac3bedde8ed3a3a3a3a2e30eb8c61bb26301d8003860e019d9c030069bda72e34,0x1e1a9d01389c2e3585c6dc005bc1c00b0ef8023a3a3a1bb26371d1d167cea63b77b526ddd4ed7daf537352c21c69a9bb71f49,0xea6960ce6a3377737753a1cdd73775dc7faf77ae2bd4634dd69bb74d59f5750621bb06eb53106ebe1e01d9a676983c00cfefcf,0x73c0000183c0347e06983c0000000cfcfcfc0f0,0x400000000000000060f0000000,0x40000000060f00000000000000,0x1183c0000000e63ae41f183c000183c024f800,0x100cec1e3b5f6bc1e600f0183c00000000000,0x80a0060f00000000000000060f00,0x400000000000183c6767783b1de307e7c5c6f88b90bc60,0x1f000183c24f80000cb8df078cd7181f9f803c060ececf0,0xbb1d4307d7e971c622e43a183c0050c140f0000074769e0ec760,0x1fcfd2e39c45c8983c060f0b787c050f1971c60f14305018281e33e81e,0x13735b73078c1e16f17800cb8e7078c1f9f83c000000000,0x20057abc000c1e000000000000000c,0x2365c8b72367338b89ac33c8c9e6fc8e8b91e3ae48c41389c2e4985c95d6d3c72de4e8e8e8e8e8e8e8e86ec98f040d91b23c60f0,0x40011713c160bf8c1e3078])) q40cfg q40l6 q40n6 rfl (by decide +kernel)
def q40d7_3 : List (List Nat) := maskRows q40W [1,0,3,2,4,6,5,8,21,9] [20853831,50223,50703,26023951,25953351,62511,62991,5269595,140375,42101783,30775,31255,5118493,13192222,108061,67101,8114259,39991,5139539,40471,205915,23899,23711,5123131,21306447,58719,10059247691,58703,24317967,58415,58895,51551,51535,21343247,51247,51727,17755,19615,319,12637,95519,191839,309599,310623,311647,137503,799,162847,51439647,7536735,7537751,7538783,166999,17567,7236667,7251483,3003233370,3003241562,7237147,96303,96783,125999,126479,65599,27807,199711,99391,139323,206907,159799,45215,18751519,5144639,83007,83005,171167,5270591,148543,63535,29743,115775,81983,34871,53407,102559,63647,63631,29855,29839,98463,115871,82079,153759,34967,26783,12447,207927,92223]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_3 : LevelN true q40T 7 q40d7_3 := levelStep_fast (nl := 564) (nx := q40x6) (deltaRead 343 0 (hExpand q40h7 10 10 1024 1024 [0x206f1e36437e0f000006cb92e17266fc1e03046467834cd33c60fcf8b89e0,0x1b05fc60f000183c08c931ccd3d806991713f2e4e87b5e6b8c6f8cec3a3b3a3b3eeadfcfcfcdf8,0xf83807bbcc1e0000e0b0bfc60f183c0183d727f991927078,0x80001bee50c8b94703c060f000000382c2ff183c000,0x583c024f80000e078ed7daf079c03c060f27e73e7ea73c,0x3cfdd89f81bc78babe1bf078000036d72942e53df83c060f06c849d83c60f,0x8000365c51160ac582be3078c1e36424f8360f183f6dfb2e288d9160af8c1e000,0x983c65b57bf37dbcb9bf37e06fcdf9bf37ecb8a37ae55d7b31af735ee6bc6fd7bf6cdcdfb37edb79b9976ae6fcdf9b9bdaaa8aea8743b1e81e8a,0x24542b21960e42d00dc8c8c818862e56c0001cb9378cb8a735ee6bdcdeb953798380600de3c2de8,0x3e02878cb8eb078a18280c143ebc50ec721d49d4e82075b5b9d96f4f67650e,0xe7675c55cb95fa8747450ed3a287abebfababd5f5f435d4ebc715f43c25f1572c50d7bb1aebe878,0xd0ececf0767650ececa3ae3b9f4e5a5cb3474fa4f8a7d1e284b52777724d08a6da3c471435ef6bba7edaf,0x1afab7ab7d6fa0d753addfdff56add0d7fbfeae5aa1adbdad43adb0cecb7afb3b3b3b28767675c77cb96f9bfb72972c51dbfb7280e,0xefedca172d56f143e9fc3c50f0075750656578002ae5ca182848f8032d59,0x3ee783775377531364e275353909bb5f4ec899d97737266204f76d5a9a36dd3edd89a27bb38543c45246ac8afb2f3d5f948,0x36add0dd8fddf8f57a9eba8e8b04aac12a7bab2b2bd5af42b4adbd182311f5e36b141a2c6cfa1681ff79af4f69fb749,0x7e7e097cdadbcfe727f9e19f27cad29a2d5cf00003779fbbeec1edd61e070f779c,0x4c1e00000385cbbd83c060f000000382e5ef183c,0x400060f0093e0000e078ed7daf079c03c060ad74bbb2ea3f91,0xebad7523f19eadaad7751be47c0057aae9a8b97f2e9ac4311eba698781975365d4de323230780000,0x122e5f85cc1183c06046478334cd3c60fcf8b8f20b987c60f000183c6498c8fc8c,0xc6699a60699a45c790b98a1a46bcd7191be34c1b68c8df1a66974ee68337e69f23ee799ee7837462148d7053214,0xc0da5a0d3e8b97a3b5c5cc304e06ec4b9191731ce00f33f2d07fd4feddeacad4add86edabbe00af56fc6ff61e27df3fe,0x19fc4fd3f0e9ff6ec4fcececb423c002bd5abf2b52a7d83dabc6ec4b87d6975e7dd65977055a15df77052337752a5fd4ddaba9bbeaea3,0x6aea6918cddba6ba3a2d0dba8375dafb59bad44f756af6b6a58b5da9a6ec9d2ea8dd05d35f9f9687dd41f5f5bad6dd6afc9ea4ddad560bf56f1a8baa374300,0x9d93c2780382dedc1c0306e6bdcd7bc600de2148d7054e0a40dbcfa2e5d8eba7a2e608dbc0dd,0xc5abd0d917326de009fd7d7a7c9f526a99ed54ddeecdf3ce239374f9aa9f6a4fe7f5f53ce9f578378f1b37c9de,0x23c00001b6b9977cee66de1e024ef49c9a3a7afa68c4e09eec4d4e426384e134799e91,0x69ecf41e229ea6ec629b958f6f6e35d6e2ac1ea1bbb9e09e93f271e3763dcf06ec6e79af45311edc,0x1deddd6dda6edd35ba8520c8cfd3c1a66994307d7c5c7b05ccf4307800a182847e46498c8cd334,0x728699a645c7b0b9a21a46ba11be34a0237c69434143c000000e0b9a6860f0,0x80a18287849f0000703c50c1e50e143c50fcfcf5a2b5bbc8,0x1dd8b0933c377ca1bf1bebf761bb735fb77c6530a82c368584990a85235c0e8d7733c3ae69819735646edcd71381646459810da5a313,0x306ec1381c16f7e00a1c303b050de2a749d060a18287f787339a9d9ee,0xfaba2b7f6f79b3fbd69d7eff3825edfc7805b9de000705cd9c006ce90e90ed9da5d79d75e769dbfb490,0xc9d3d5e500003c0000382e6de1e034edfde016e7f8001c,0x22e6ee003674874875853da4875d65da76fed2424e9b3b6769cf7259766f977b8b05f8cece376e6ce4ee6de6fb9bb91b6ed9c169df6fe0,0x59d6b05729d9c485d69c90b4f388e4871e96d62e48499093f75047c7f5ac575ef66ed5d65169eff68fe0d39a70d3b4e7e6ced4f0e56ec56f,0xec5ce1b9b37b806cb387b4e93975dcb9a6c69cd38001a734e0d380b3879a49ec965cd364bb34b9c799c0324f6749,0x7b4c939a73f5f78e6c7032c22ced9670f6ef4fb6747582fdaf9afb5f0ba823b3e4f2c26b59647f1f50a4fc9d18ac6f9eeef9ad3e9e2c26,0x3384d8dd9f6991a747e4649d19c608cdcc1d719474582fd1d9d1d0190c81974e4646cdc8cdcc8f0024f80,0x401c1617f2e73e0b9d3811d1d1d1d127a3a3b7f44945ac333f3f36edd9a13a9e544ec36857d7ce3abaa1bf767bfe334,0x723d09c791346af13df0b9d61bd6b14169fce1bb1380b056d6385cdf60aadb586cb7c2c15d960aec9da8160ace36582b0db2c15b8ce2c158b05671386da0d56c8d91389c0,0x29dd3906ab721bb38e875ce74e542a2b21481cb5067d1dae0191bb12e46472002c3686429c89c0e8d773bc3ae78c,0x30188ddb9e7900e5a853803a3674bc673621b21afb65bffafb659e7ae7af64e35ec8ec8b05f5ecb3873b393d72ce35ec836585f6b5464160bec,0x371a5c651389c2e7b85cf9b2c2486bb05f64baf659e7ae7ae59c6bd91b2e2c8d9723c4e27013ba720d9b90dd9c582fcd9d6b5477b92cbb37cbbdc46582fc67670965e,0x53b9f7b7f47476ce00b50fa7dbfa39b2c17b5abbfa1fc44e589670b9fae7f962e808ba07ac248ed960bf012cbd3ba0bb7f46cb8b7972444e27013e8e,0xc76fe8dd9c1d1aee83875d0990376e7989c1742c1b68523522700b38acf4b512700996b75ae7b79b76271302ebf76be9909e4e2713c,0x7b20dd9c1d1aee86875d0f90960d48ddb5a62705d1106da0b5bed74837609c0bafd6a2ce0135266a44e261dafa7671d9eb389e4d0,0xf6206ece270b9eb65cf71b2e7eb5c2d758db4160aecb8d6e3389c4e36cd96dbc365be5b2e00d8b82f64ed47d938d88d971746cb9262713809dd3906ab721bb389a9138e9ea4c,0x476be9d9c16795a93344e2621889eedd13346db2719bb387476b8e82d7882e8a89e20148b08601769ad4aba82031070f0,0xb850e14705ced4ea3878a1e2869b3734a16b25e21bb74d7e7e5a9b7506a3b77ab2b53761bb6b4ea3bf3f750ae56fdd,0x3277dd511bbb9ba])) q40cfg q40l6 q40n6 rfl (by decide +kernel)
def q40d7_4 : List (List Nat) := maskRows q40W [0,3,1,2,4,6,9,11,5] [84015,104495,67135,27703,44575,62655,108223,74815,20667,20539,24763,24635,54831,64047,108575,46687,27735,157981,25943327,158623,55181,158991,54863,105743,64079,99415,159311,159823,82007,106063,160335]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_4 : LevelN true q40T 7 q40d7_4 := levelStep_fast (nl := 564) (nx := q40x6) (deltaRead 375 659 (hExpand q40h7 10 10 1024 1024 [0x3d91dfa781a669942337328eb9ca3a2e77a1d1d1e2878a117976e450f00000038,0x25cf140e1e2878a11dbfa87e7e7ad4eadde46ec6786efe5037eeee6fa6ec376e79a7abe90dda939273c,0x449c939424e49ca24dc7d3933ba268499c978a1e2849b0c3724d0ebae2e8d8eba3b27909c6a62eb8e89c4e075b751d75c5be9d8e5a9fd3,0x1edfd175c622713809e46466fc8dd9c33e5891ba8232b3e2ef4eb3bab6d0fcfcb54270376137c7ce27f0ac53275be1be0b5e62ef480f,0x1b083d1f90cf5aa3f1fbb1e47a3eebd849f05da96735da967bfad52f307d849fbb71fc6ec5af1e3078000307b3ce8,0x5de743bd1bb02d53ba8290dd8f87c38023a3e3bfa3a393e9f7ba3e3bfa3a3ae2b8e8ba2be3bfa3a3f763e3623ee99f8e,0x1cecf0763a87676511720622e8ba103c50f1422a337e50f000000e63ae8ca,0x470f143c508cdf943c1d9d9d8ea1d9d953a4ebc50f1788f62352840a119bf28,0xb5bf5fe7e6bdcb556b5aee8d7435d1dafb3b35e6affafe9aadca1ae9bc6aab2dbdc2df6c0143049b8fb7ae8f92c6e5093bdb94,0x2093bca1bf37e50f11e8e1435e35f8478a1e02a286bfcfafa1e287d585575efa8,0x3f262d79f8ef2baaebdef9f5d414dbd788f471435e35f8478a1e02a286bfcfafa1e280f0,0x4000015eaf047a3c00057d7d7d4391e1b9e02878cb903078a,0x8c14060a1f5e2807a83c50f143c015f5eba43c67e7850f0,0x85d21e00033b078a183ca182878a1e16e878000e078eda,0x1eba63079c03c060f093e000033b078ed7daf079803c060,0x7a4f1f8038065873801afb3b7f698000037e69c16fc700a1c02e92e6fedca,0x23b7f694070a1bc50e0dcc0143865d23802846f8d280c1432b050f,0x10ba4fc0006760f14307940c143c50])) q40cfg q40l6 q40n6 rfl (by decide +kernel)
def q40d7_5 : List (List Nat) := maskRows q40W [0,1,2,3,7,5,4,9,14] [2358319,21358,38511,14702,8082479,4895335,5532775,24175,8399,8551,3832935,27495,12651,3837035,5536875,5208683,45483115,66111,37023,5949,3830333,2340895,5791,2555453,55359,1510431,47167,8077855,5743671,5531191,54335,6815,52287,2573367,23711,15483,20091,40047,27771,21310,38463,14654,5532727,24127,8351,8503,3832887,78399,2576951,27295,11339831,27447,12603,3836987,66731067,5536827,5208635,45483067,32319,37439,10527,12093,14141,3871,415,39487,5315615,59967,9375,33343,11935,9887,8863,32831,13983,1546271,1915935,1514015,1504287,161343,13471,33855,24639,6303,4286543,1949263,1553487,45686863,161903,162415,67634767,66255,163439,35702887,86223,6623823]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_5 : LevelN true q40T 7 q40d7_5 := by apply spFour (ws := spareWitnesses (List.range' 296 96)) 24 <;> decide +kernel
def q40d7_6 : List (List Nat) := maskRows q40W [1,2,3,0,10,5,4,9] [799055,82031,799311,82287,1318251,43471,12644943,18287,3832879,6170159,55919,56175,3417453,3403623,2664295,3408231,8399,2246191,15311,21055,24383,2232863,5535,22591,9023,3826463,9375,43583,43839,28063,6163743,15007,5215,13179,7805,4676383,13175583,56431,44191,56735,8031,3410479,1604407,2666807,4470583,10911,16690491,82495,7553851,18239,34326303,55871,56127,3417405,3403575,2664247,3408183,8351,15263,83007,83263,56991,2659902,16191,18751,2128671,1604670,1595423,3999,30015,11167,19775,35903,2692127,2660670,2657823,6559,53311,4767,26943,16703,1280827,6047,21567,5023,4511,35391,16447,7071,2126623,773151,957983,757023,18381343,752159,2770747]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_6 : LevelN true q40T 7 q40d7_6 := by apply spFour (ws := spareWitnesses (List.range' 392 96)) 24 <;> decide +kernel
def q40d7_7 : List (List Nat) := maskRows q40W [1,0,3,2,4,5,9,10] [6863,83631,17071,1283499,8655,15094671,56495,12463,3279,21967,83919,84175,5327,57295,8143,44751,45007,45263,45519,1639230,45663,84287,84543,8723247,8715055,8715582,1933374,8713503,21087,10097723,2892859,84799,768031,2786619,1299259,24415,1607735,1926455,2457655,2032695,1820215,2882615,5928247,35392055,2776375,1289015,5928759,35604535,2258735,926636815,9779503,1192653611,2234447,2238775,6911037,2241079,86079,2244919,86335,2136351,86591,4788535,1923933,86847,36149279,11475743,27743,57439,1940697615,14344223,87359,23647,57695,4059695,36356639,9350943,22623,4046127,2452539,2877499,9055,1602619,1921339,1620283,1591264527,3832375,3841341,3834679,3838519,87871,24012063,801823,2561235727,4042271,4044855,1922141]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_7 : LevelN true q40T 7 q40d7_7 := by apply spFour (ws := spareWitnesses (List.range' 488 96)) 24 <;> decide +kernel
def q40d7_8 : List (List Nat) := maskRows q40W [4,2,0,1,3,5,14,19] [831775,88383,24225311,88639,24331551,88895,787231,18168863,984095,89151,89407,30327,5421615,8183855,89663,1388861,1191484943,28735,89919,12538911,37398303,770847,1302075,1304635,90431,11287869,11264031,90687,7584476958,3296799,90943,24437791,91199,19018783,19019551,91455,802847,803103,6169661,91711,24756511,91967,17532191,92223,784927,92479,22230303,10838303,10839071,30815,2686751,4903215,11935,4906799,2029188879,797471,2028878607,533964815,3305247,60063,60319,6559,2660723,2657879,6615,12670,15742,7805,4767,1914971,4827,46199,16763,60575,7771695,16287,2459695,1822255,759839,2778415,1078559,16802079,12407,18847,7767863,7757343,7758111,60831,8151,8031,2523,2399,8095,2463,46495,92831]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_8 : LevelN true q40T 7 q40d7_8 := by apply spFour (ws := spareWitnesses (List.range' 584 96)) 24 <;> decide +kernel
def q40d7_9 : List (List Nat) := maskRows q40W [1,0,3,2,4,5,24,14,9,17] [8543263,8522783,8518687,7244831,11494431,8533023,36142111,85167,77999,71867,52411,107709,40119,58543,51375,96431,126127,371775,3831965,93374,55479,41150,109743,128175,5184559,5177391,3868703,5143837,5151803,52511,154737723,59998239,9852987,7303227,3053599,79135,59501599,144989,50287,30839,7774,861,142461,142910,50798,101982,31350,66685,40055,9781342,51311,96367,11481182,3092573,3831901,9311,55415,25972783,20924447,20853815,50959,20856879,5149743,25953335,26127915,63247,5162031,170271,130335,31511,13122615,155566135,14054455,5130295,155991095,13125687,34589,49726,32287,3082271,27629599,66847,156850231,16952375,157700151,9793819,4059271195,5480507,5123355,13197343,24242447,5157935,21343263,35747887,21267727,21281839]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_9 : LevelN true q40T 7 q40d7_9 := by apply spFour (ws := spareWitnesses (List.range' 680 96)) 24 <;> decide +kernel
def q40d7_10 : List (List Nat) := maskRows q40W [0,2,1,3,4,6,5,9] [1287759,1811095,21567,7016795,2345822,5104475,1296478,14241055,8947999,3298335,16897055,1818459,1823067,61087,1822551,1813143,1819447,1814047,35391,39643935,16543,3300383,34879,1017375,95807,96063,96319,13176095,13187103,96575,46399,2138143,10629151,96831,972079,963631,964925,1017631,18381855,21781535,40267295,964639,9032735,97343,97599,97855,98111,98367,2770743,16475679,22335,9251359,16959,1283383,12351,54335,46239,40916317,41022557,7018583,3300127,1291863,7048223,16484127,17055,13422623,32415,25635151,1373983,7765851,1374287,1374543,10399,1374799,1375055,1310045,13504859,12447,1282847,62111,62367,100511,100767,101023,101279,101535,46495,2169631,18809631,101791,62623,3338015,18706207,3355935,3395359,102303]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_10 : LevelN true q40T 7 q40d7_10 := by apply spFour (ws := spareWitnesses (List.range' 776 96)) 24 <;> decide +kernel
def q40d7_11 : List (List Nat) := maskRows q40W [4,1,9,0,3,2] [25663,25727,25791,25855,25919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_11 : LevelN true q40T 7 q40d7_11 := spareStocksLevel (ws := spareWitnesses (List.range' 872 5)) (by decide +kernel)
def q40d7 := (((q40d7_0 ++ (q40d7_1 ++ q40d7_2)) ++ (q40d7_3 ++ (q40d7_4 ++ q40d7_5))) ++ ((q40d7_6 ++ (q40d7_7 ++ q40d7_8)) ++ (q40d7_9 ++ (q40d7_10 ++ q40d7_11))))
theorem q40l7 : LevelN true q40T 7 q40d7 := (LevelN_append (LevelN_append (LevelN_append q40l7_0 (LevelN_append q40l7_1 q40l7_2)) (LevelN_append q40l7_3 (LevelN_append q40l7_4 q40l7_5))) (LevelN_append (LevelN_append q40l7_6 (LevelN_append q40l7_7 q40l7_8)) (LevelN_append q40l7_9 (LevelN_append q40l7_10 q40l7_11))))
def q40x7 := toC16 q40d7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40n7 : 1037 = q40d7.length := by
  simp only [q40d7,List.length_append,q40d7_0,q40d7_1,q40d7_2,q40d7_3,q40d7_4,q40d7_5,q40d7_6,q40d7_7,q40d7_8,q40d7_9,q40d7_10,q40d7_11,wireMaskSize,wireBankSize] <;> rfl
def q40h8 : Array Nat := #[34303,202271,268847,37134899,369207,1124920,1092153,1059386,633403,401983,168575,135871,6863,302807,994008,568025,797402,830171,699100,600797,37268190,502495,236271,37167859,37201653,468727,764664,666361,435963,336639,69503,67113919,103423]
def q40d8_0 : List (List Nat) := maskRows q40W [0,1,2,3,5,7,4] [5343,3679,2143,2135,6871,3163,9279,1471,1469,5823,4927,1727,5951,3071,2559,2303,3583,1007,1663,1391,5311,3647,2111,2103,6847,6839,3131,1983,5567,3263,2367,3007,2495,2239,3519,943,3391,4287,1599,10943,1327,381135,16607,27615,21599,3825999]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l8_0 : LevelN true q40T 8 q40d8_0 := levelStep_fast (nl := 1037) (nx := q40x7) (deltaRead 94 0 (hExpand q40h8 10 11 1024 2048 [0x1f0e451e06f006f00de37229c1f8fcb2cb2cd66123cc05980158b356,0xaf6d765cd7bd162745848c3cde06fc1e35639156ac5daec4589d17859e6f059e,0x2027cdc8af0b7acb2ded6612301660009187859e1c8b3c0359e00de,0x2378bd63f916eb359f67470fd5e56b309d1defe45d97599d1d3917e5dc8ab1c8c309d3bcc03e6e8efe3b962ed764c57476,0x53161e167859e1c1bbc378e4639c8cace0df7be0e3acc263b4d9accb309d38263b4e1eaf2800,0x80f0b3c007233c2cc2ff702bcb30bfd383c2cf0b3c03785bfc8d3391ad965966b309,0x1b7f80d4f236d665984e9c13c8df91c4e1e0b77c00000c0000fe473e6f379bc6,0x3c0afc6793e4f98723ac21a707ef861e6f2cf2cf379bcde7047f27ce451e7067f1c1b783a78707bf,0x1379bc7037e0fde216cd723bc1c8f3dacd66fdc8f7598041b81bcf037d0fd66723ec21a707ddf0c3c000,0x4000001b91fe598434e0fbbe18780de000de0c3f920786fe91b0f,0x1dc907084a1e60007ef392178dc0b3c6793e4fb0f9f861e0de6f06f379bc,0xef379bc37839167075f002783ff8c3fa4bc3f7243c2128600007cfc30f01c1a3c,0x10a780de0863f59bf9227d9e196610d07f245dd1d2cdfc91bc33923e10d3bcc3eef87ef3793e,0x2e08fec3c1bcde6f39247819e359e7048f27c01b837780030fc7e02190,0x1fc7249ce4958434e0fdf0c0faf015e57060ab7a9fc8b7d47aa6aee101726ffc0033cafaf0af,0x35f3f77b7e4667e57aee499e84d67b2acc5df654e7ebfe0c37fc1a6aff706fca7efbff46cdfcf081918fdc226ffa46dff497d0dc23b0fde,0x77b7b7dfc11b237e0598bd4779394c10d39eaf0af6f6f6f6f1582b10d50cf57062ae0d54,0xee0e1947aa6b813f082a4db9f9fb845542a18509854fe7e2cabeeb7f926ef6f6f6f60e8e9bf029a7433f5bfc18edfb7aadff,0x3c1c7d49f4adf9e107231fbedffb7fc7244f34fcfcfcfdeb0fd36626f52fc0bb5dab2371c1931c1af0e0e5c1df0fe0f9a2,0x39c1238426113158ac0723de1178e4838e4878e12180e03f89c5059a9a6935ab3849e384bce9cab34d701f9dc07f4ef,0xba3a6b2edc8ab7b7ba3a7a1edeacafc5654250c7e15aee0e794deac9e10b97f6ee1c23391fe07474e1238e493ab569d3c25384b7099a,0x1fc12c11b89c560e0cb8383661c8c383d61fc1f74593c21b0899c8eb0e47dc237158ac007247c724ac4e,0x49a06157aabd48c500c0247b9147837b7801bc1b927e0e4818fcb2cb2cd66,0x2247980b30002cc1c0b3004e2702461fbf7e07983928600,0x9389cf7067f3782cb3c009b3c6e4a385965966b309180b300048c3dc1b7c,0x13851781acf6f0de0bd6166b359ace8e1c23f3a387e2cc274779c94b3a3a599d1d3929e7474e4a18e4a984e9de6009,0x63b68ee5804a3b12c3dc1d3c3851fb855f86f07255ce4ad670adb3857eb3098ed366b32cc274e098ed387e,0x3e67e3f0392bf9800b3f3815fe4f801b855f80061f83f001f87258c,0x17259c274e00fce057f9387f0abfc0725ac166e057a7dc1efc001c96f0b309dc0af2cc274e0,0x3ee0fde1c293c00deb7f92e6725db2cb2cd66136ff25e9e4bfaccb309d382793072619c1f5c9037d7d723be03b9c93f3928ebd7255ce4b7ab56,0x33c9734f028c02f393157263cae4c95656ae0519497028570489601c9971c99ab933eae051a770289e0518bcd5c9a357028d3a72b56e051a549c0,0x42cc000000000000002cc16615c0af004e270,0x2048df8fdf9c0a303934e0005702cc4e27239c000000015c9ab534e,0x33800056ad3a549ce4d7660e051800015c0af09b309b7f723cc07256c2b569e4bba58,0x200001382b9366ae049a74e0091edc23f782b84dd70a5fdc2b37ea954f028e17953c0a31f8fce4db8fc,0x5f95f8e05167e26dfdc9970007010b3007028df8b3eb9374b80854f0284fefdfbf4aa77089d7fc272ff853670adc2cd65fc11b2,0xf0bd9300000005981c0cb937c1c0c923004e0ae0578027139237e3f7e,0x23931e00560271c09f1c22b5709dae14f9c2bb1427813f0bea9e04f8000002cd5c9c2fae09153c09d380,0x29bed4e5966007271c0015c0af1389dfadfe13d6ff0a8fdc2bf7eb7e51b2e17f26e4cd80038085980277e,0xbf80872729701048fdfbf4fe48d5ab91ef08b8ddc27f70a9dc2c385a670badc07f86069e03f8ae187c9ceb93a59b93ad69e03f53c99f726ace1958e1a53a7393b59a780fa7701fd3e6,0x1fdc9df7b01c94b7e56ad3c97f4f037fc1f83f0fc00381663f1f95f8e06f67e26dfc057278d5c0434e,0x19dfbf7ee06ff935c042b3812e003f1f80000393ceb301657276d4d3a700000,0x9c0b32b569d395c0b3004e27286fe8e96439286f87263c21c9eb0214d5a152870498702c9708ce47f1ce0e8e9c2c7392c6ad5a7860e9,0x1e05979870cbce19fa1c3535702cd3a1805727bd5c0b34e9cadc043702c6e0592a856fc5987b000000ae05989c,0x14e7e000001f9f8000000fdfbf7ea1c8fb846c6ead59c28338556e4a9c2df7259e177a786169,0x1e0595c30e9657268ce4d9c9bb937f270e4e53c0b138a1347278dc9ef4e9d3c0b13ab56011ba374e9c13a7015c9f2150e4fb848c0,0x400e4fd8e4ff8fc04589d161230fe473e0000000a8ddf8fac1f8a,0x1e4fdab81c6869de2ad7280ae503f4e50557c55d5c0e2e52115ae07f5c0fe117ee901ab941eae071a1a77d7cfddf0521e031fbf46f9ab7284c56bde,0x5735d97b68b4e22fde00000c0fc4f27fd2d0d38000f9f9f9f8250f00,0xd6fdeafe503fbf782beefbbc8bcbbe2fde00000c3f3f00863c7285f9e50d221721e,0x810b90ce475931f31b1f1bab5609d3a74e2b93e53943d32fe6fea57f5351f57c54d47cd947283c263e7e63e79434fcc531f5c0fe62c,0x2a1344ee901a74e9e07f2])) q40cfg q40l7 q40n7 rfl (by decide +kernel)
def q40d8_1 : List (List Nat) := maskRows q40W [1,0,3,2,5,10,4,20] [55391,55647,43359,12644431,12645199,10847,8287,15199,191,9279,27967,14911,4991,4479,1903,3199,2671,10815,8255,15167,56895,3903,11071,6463,4671,5951,4927,4415,6975,1839,6719,8511,3135,21823,2607,45663,21087,24415,14167,11679,3487,4831,5087,4575,1999,6879]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l8_1 : LevelN true q40T 8 q40d8_1 := levelStep_fast (nl := 1037) (nx := q40x7) (deltaRead 218 3 (hExpand q40h8 10 11 1024 2048 [0x3e16ef8000003011bbf1f83944613a7798000ac7289d597b6bb2e6,0x37bd1627458274e1e16ef800000346efc7e003945613a779ab1ca2f562f8,0x75d9731162745800009d38785bbe000000c3f07d6fd5bf0,0x40fc728cc0e5178e51b84e9de61fbf0bb5d88b7049c4580b6b2b80de07288c728ac07e8b4e22,0x70000002839476123000024602dace03784d9855f1800,0x1e51b8fd169c4581c0e30000a06157f57f2314030091fbc3780de,0x2003780d6b07e3f3ecb3e6c910943cc2cc04c7382714c3947d9ab2f6d765cd7b,0x1d162745f3f3f3f04a1e0394879c21fc03948783948f805b5fbf2335af0ab5ca4ba407293fab6a9755d6aa115ae5296d596ada,0x185b5123394ae72968cfb2cfb6aca5b485b487ee52fd202cd5ca634d5b536d686b6a6dadf5f3f77c156d43f844787299f0000013e0,0x97add37b78b3c57953669686ba1e06fe527fa794d4885c87805de0bbeefaf8beef2285c8780de,0x11ca67c03825782ddf394df8394e781bcde381fd9e216cd6467deabf729dc21c0fea1fba43e729ec21a707ddf0,0x1c3c16ef9ca7fc0e54167859e346f8d6df9c12bc8780e521e01bc56467deabf72a1c211543f7486c,0x3ca8b0869c1f77c30f0000002ddf379ca8fce549e0de6f2ef21878c086,0xa1fbf3952e10d383c61e0b77c0001bcde0003948f85786f158f,0x46e54d8435d0fdf9ca9f0869c1e303f7f0ddfe1c7f4f2f75fb926f93f3f3fb844e2f5f7af17bf37ef6f6f6f,0x33f3f3f3fbf02cc5ea7f4feae051821a7795edeaf6f01bc560ac435d0cfdfc37bf87257b873fa9e,0x29fbbe7f708adfabebc27e7e7eef67e7daa9c5176bb04da70df9b4e1cbbe78744dadf315ae08136a62dcaaead6e55951b9c8f7845e0729d9,0x1b5b950cdac9b5b9536256b5b12c572a88ca8cb37470ad36c54d6ac13a73a3ad9a6d84eb634f96bf956ddfca4fc8780b5eacaf656,0x1542e43d9edc3837f480e1cdf4f2f75e4fddf7fb846723ffce90ffd21bc5efcbdcfcfddf77ad70ee9fcfe901377cc7f01bc51353498fc2d72989f,0x6794d4c7cfcc56b8204c7cc59c8fb846cc7e7038dcabaa3f72afa8fdca7b47ee545a3f72a598fdca9e63f5b131fa3a98fae5514e5614c8c9bd54a2a9c509a277480d3a74c52,0x3ede0e563ee563e011cf88ce5659cace31ca7f1f19becb3e39b291ca1121e372b4e8ed66ae56ba6a3998e74370329e065bf95b7d9b95bf476e571cae6cdf5caeadb6,0x2a8e746eb6e0dc0ca7819687d7cfddf05450f72b1f7087f3958f859e016d7919f6b466b5ca6fc2d72bbe8edcaf3d6d274eb56d416b95edb565ab6a16d42d98c,0x1e57d69cafe33ecb3edab256d21121f6b9607476b3edae58325b536d5a85ab6ad5b50f9f9fbbe098a1ee111e1c3d7c0009f17add23b78b3c6f,0x4d3669686ba1e072b7fe579e9e585221721e0177837ef9f2ef20b90f0de00000,0xefdfbce587e72c4f06fdf3e5de430f1bf02190f13cb16442e43c17790b90afae53f5f5f5c8ef81454672b2a8c,0x1e57daf55a84c71535cb1a39c3fa39f2c7ae591beb964f01db2b5701dd1b5c12a611c2b8254c33965572c6c0ae597ab80ee9d1c4c719d1d7a39eae5997d701da98e13afbab471a57da9,0x38b596b72cddc31f0b54e08123396560000047382b9676ae081a74e3ecc16616db046e2189c,0x8048df5ca6f7d7d72c6e03b87f48ee59fb9686fd6dd473a372b968db6d09e097b825cc315b959eb5caff748ead426d54d72c6c3969615cb4f5473a74e,0x9d23b572d4d51ce9d395ab45a549ce5abc3130701dc07e08dc3814309b3085b3b91e6b7632dd8cc2360be246072d2c,0x8004e0be396b417c2460123c01bc00006f396bf9cb631e6fdf3e2e,0xd9e216ce07980078e5b3f3cb6a42e4f809b93b844efe1dffc3dff7af7facdc347e7e7e7e703f00,0x200fcfd660e5b7c0e396e4b81c2463f7efd3f87028608dc4313923d8f06e5918e5a181c1030,0x4431c0e343708adfc3c3f87c7b87dfb7cfcfddf387b0fc00fc59f5cb765c102a781c27f7efdfa5539fc3370396f6396fe,0xbf046e13c0a313886fde0000c00fc00f13cb82407827c911a72ab,0xf23de1176d5ae1e36b87cee1f96b4db16a634e5c3c3f79717041e5c766e5c9cb974db1c1027965ee5a78274e72e6b34db09d6c69f6f0000000dfbf0,0x5e37e007a39f06fdf3e2eb3c42d9fe5cfe13cba245c3c177970c7ee569ad72c0f06e56fbed72e9f,0x1af9fbbe7a3ae3f3fa3af2eac72d0ce04bcb9b57025d3a2dfcb9fed72ebdfbd5cbb357025d3a75a8e7975fd7cfddf35cbb6db657025d1badb986e0973c12f426a2af5ae5dd0e579e,0xc3964610e5dfe5ae5d7c09611cce9d0e099741c1321c0b6e8708ce47fc0b3fa3b70f2fe8edc3ebef7ebdfa7e7eefbba39ee91dbf96ce7104f87106d31cebb437ad72ebf87c73cbc251caee05abbe7e7ee,0x7816ff02db930bb78b3786f63f3f812f9bcd1b9e9b6f7aede863f3c0030f1801ede,0x61f5cbc754e9d3bc04d5d5c8fb846db51fcbca3f979c7f2b58fe5831fcb0a3f962c7c751f6c72f4e1fbcbd797b59c0e796672cee5a9cb5b96d72dce5bbcb82d88e96c469cbdf97c72f9e5f56c475c102d8e5d1cbb397872f1b623a5b08e96c7816ef8,0x816ef80000dcbef00001f83f560acbeb5d9735f74589d160e5f984e9,0x1c001e0e537e057e16be9d2a397ed72fee95158bb5d9315ae0735c0e662f01ca6fdcbffc39807807039f2b980e467302,0x1abd55eb7303c262a9e951ba5467304c274e09893878729cf0000005e6747dfbb982ddfcc1adee60f76bb97f5bd9cc230,0xcc49fe613aee615ad7eaf6adcc2f09d3bcc3eef9c5daec98aee0836b820cc587870e9f0001cc333986f30ee61fcc43988eb309,0x798973139e629b98ae5984e9c13cc5b98bce1e1cbffc167806f061fcc63c3a42bf7319c212879800,0x8f1cc6bc009fc3e7e18787300f005780de0bd659f7ab2f5fcc6fecf1acc21121f66b7ac,0x3bc3398e610d3bcc3eef8780e099f83d19edede4679bd95bfa3e3e988ca4232798eca1380467302,0x38e8fb89d593cc3725a330e21ba756232a5acc57016d37e65ebd57f77305bafe9f7ff6b3f7dabd7320bff47737fc133987dfa57f7afe90b7ff7f7ae21d7e,0x3f7fe2f5fc0e6febebcbd47766e8f9af51dd381caf54d1de542242ef6ad7572fedeaf2bc2b232afeb2a115428caf55ca7aa6b820f310,0xd26dca7f485afbd57041afa7d2cb2afb8158ac07303ce0378e6118fd16704de215844c01ca77398ce07110c1c0b70,0x1280b2ca00232af557aae05b56acab2ad5702dab5c0b56b074a8faf0deafcadfcc2729bd593cc532fdbc1bd8,0x9fc4473f7d95ee22bc466bf1f95e9e643e84e7e12f])) q40cfg q40l7 q40n7 rfl (by decide +kernel)
def q40d8_2 : List (List Nat) := maskRows q40W [1,0,2,4,3,5,35,37,44] [2560575,4467231,9535,55359,114751,10047,9023,3871,6463,5407,47167,115263,45119,17983,17967,53295,247,9343,9855,8831,3679,13439,6271,5215,207423,115775,116287,29879,9407,9919,8895,3743,6335,5279,116799,117311,87103,87615,23163935,23165471,3193919,3831359,2772031,2772015,3618879,5743663,7231,60479]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l8_2 : LevelN true q40T 8 q40d8_2 := levelStep_fast (nl := 1037) (nx := q40x7) (deltaRead 282 1 (hExpand q40h8 10 11 1024 2048 [0xef5785796f79bd5d1f15f8aca84a183a54656bb9856537ab2798ae5fdbbba43e0b7b88964e7113b7b88b711aafc13a58,0x2397e6398262ed76ac0e6178fd164f10bc2260e53d93800731cc138a4a9855eaade918a9a9a,0x66a70091f6ef9bd90d19b9927da7cb1193c1061193cc96506b770130c4662324c4f326c2cc98e326fba74ef,0xb9207807240f01cc63c03819780151bbf7c66fae8e1657327fa7328abe66e9e06572908ad702dae05b08ab08cf7470af5732997032a,0xc3816ab816c3f59a799569e065a1a77cfcfddf04d43c037863f7e8dd582b5f72e6bb2fad169c45fbc00,0x800c07e0004efc4f32bd3c137434efdfbf7c128748df7485f02d7827fa386fde879d23e6ffec,0x75add2a66bd5f6acfdecf13c0b7c27eef42efb55c1074e542e43c10c8cbbf993f837e87d6542e41ee90be27eb7ef,0x187a135eb509fa79657cf039f09fbbf732cad56b72419d36b398ce55aae0376b4e9d3a715cc8e519652d5f336a6a1ccb6d595d23ea6a38a8e2128c87329,0x19d36a1a7a47c2611c4238c4ac98e263897cda9b27ed45369c1366298e2638f10b2d43f5adccbb27261286fc01fc47b1f6b8924e7e0,0x358fd4d3c0ebf7b5fe9d3f823f04e00004f32391839936e65583995cf4a9848602406,0x2003f1ccbf7e8b13a291e01cc9ff7ef2b7ef578afbbeef22f2ef8bf92178731af0027c,0x107493ce239e3890fcf125910b90fcfc9e65fa5a1a7782ef213743c0b77c016ef80000c,0x200004e46efdf8ac1597d6bb2e6bee8b13a2c1ccc309d38003c0394ff8,0x10729ff0e663e01bc0a8ddfbe3352f565597aadcccb5f3aecb9931470a8e262ac232af557adcccf098e151c4d9acce6698,0x29d3826384e1e1ca83c399af800006f17ace8fbfccdaeb2eb3f99bf472b2ed77128e8e596613c0713f665d667d6,0x1fbab7ee67184e9de601f37701cfe0392c5daec98aee0384c587870eaf0b3c0378e6739cceacb2cb35984f01c,0x29e25fb89865984e9c13c071387870ebf0001ccef1435985fee09ba86b30bfd3a8061e,0x2e219e1ccc7c1ccd7898f8009f01bc006f187f4907ee67984250c0000f9f86,0x8467322c1198747de6758137dc98e34e9f8cf37b2b7f47c7cb1193508c9e67b284e8cc13588c935989e02da6fcc,0x1bd7aafeee25775fd3effeff3f7dfdeace0477fe5fc77c0b678275fcdfdeaffdd242fdf7fe2f5f7f1dd7d797a8eecdd1f35ea3ba70425ea9a3bca84485ded5aeae251bc,0x41591957f59508aa14657a97712cba83ca70399e09d5347ba4853e9f4b2cabee02acc2af9c07333ce0358712e,0x3c4db0fe271a2dc13b1160ac1ca870399e600293534b2ca0094655eaaf55c0cead59364da9e06736b819ad60e253bf9976,0x156fe25f94cf34f023d3aff78603d657b89ef1429fc7e4fa79a07a139f84bdbc2ba3e2bf139309430,0x5c4ab2b5dc4c3299e69e075a75fee90d809dc4eadee27dc50e7f04e9607330c7334c9e03580e671c4df0fe273a2d388b072a2c,0x227000135230abd55bd2312030091fbc06f000000,0x11800003f07eac1597d6bb2e6bee8b13a2c000fdfbf7c1287ef00,0x8df83f56e6838ac5daed5a2d388bf7801bc37806fc0fe8e15f5cd0a84250c00,0x21f5f5f3f0521fbc0000001878df815cd0e84250c07eadfab00,0x27801bf5daec458fd14290f0037800006f015e1bc61e37344,0x7084a180001e307b7b7addf2ddf37b21bed3e988cae08508c9e68d2832ddc004356,0x33a74e5bb85bba74311952d5cd1f3cce8e1f7f5eaf31fbf5ade4fddf3d25fc7490f5efcb5e05de879d23e6cd6b74a99,0x1f85df6ab82169ca85c8798bb3c8780432321f5950b90f32be9eaf27eef9878e921e5df0f427ed426ad701aa,0x273489b549b55a757342c4fd73439b55f315704e9b5516ad5b921ce9b5956b399e69b5b9a24e9b5a3a9c57345a46595d23ea6a3aa8ea148c9e91f09847508ea6aca,0x63aa8eaa63a98ebcaf6f5781bd0b2d43f159509433f7e2b1fa9e6fdf9f83ef79fbed7147afc13f8,0x28fc47e2b5daec0fc47efd162745823f270008fc138ae68b2a60e68f3d2a61218a9a9a9a,0xce0123c0b77c016ef8000030a060039a4e057d07e5f5ae,0x72e6bee8b13a2a1b9a5613a7500c3c1bc0dcd2f02be83f176bb1163827e8bc06f,0x82bc00c28180143734cc2ff4ea0187872a3f0000006,0x439a6e050dcd3b0bfd3bca060057d07e5edaecb9af7a2c4e8a8061e03734bc,0x8795f41f8bb5d88b13a2f0e549e015e0030a1b9a7e17fa75030028,0x10600562b001cd3b1cd3f3f45b827e22c0003f00141cd43c50c3c,0x2c3c5aa8abc60734ac734cc4e2b003f45a71160e54b801f805030f12,0x98f143c61e10f10f82f50c0830a85d65d0a21cd461eaf41cd4a156686542283082a166ad0e6a70,0x1450b2ce8efa1a1c0eb2a55308d9fde6f621a98b2b0f6f6b779ab6057042868b9abe419c436ddc0e04b1b80b76cc0,0x122d67477d0d67025ce04b28d9b77827cefbd7d3e83f780a6a37d9bf7ea6fab9579eb2cc5ebebeb57d7d5d577ef6f6f,0x2027eefdfc10b7e7c35d0708efdf7bbfe21df7ff7ba2d7d9fbd7b9e05de5eeefbbe1a1a165efd7bd7ba2167b8176bb435efd7bb2cce29d642cf702e,0x617703a5cfe0dfedebdcf977deeee075f0b3dc0bb5da3bd77c3c1bd4bb0abdef6f0de67c35d0df7afa7d1ead4df66f,0x3bf3eaebcf590faf09fbbebe83d4bdd0594fa007f244f0e637e28f0043437d9e1678bf,0x1d76f0e6b1e2fee5ff80bbc0e11fe01c23fc0710ff0de1c0bbc00ae6a366ad67359fae8e1c1dbd5ee2c14,0x14dd3752117023b3811d95c08e1c08e25714bd5b8a7fee2adc54b715dfe2c156702eb34f02edc0ba1b811d702387d965967d592e05d50e04687cfcfddf04d43c037860,0x2735ad5bf7ead7dcb9aecbeb45a7117ef000006e6a78007042b3004efcf8735b970428250,0x3fbf7ef8250])) q40cfg q40l7 q40n7 rfl (by decide +kernel)
def q40d8_3 : List (List Nat) := maskRows q40W [2,1,0,4,3,5,14,42] [747039,2765615,1389631,1278271,1278255,27199,29759,1065759,58943,45887,59199,59455,6166847,6166335,6163743,6165055,6164511,59711,42303,41279,26175,30751,4891951,4888863,1286703,4889631,6525,4731,16191,18751,5215,5151,251,253,6015,7039,1887,6783,3199,2655,21431,21303,19639,19511,6587,4797,1951,2719]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l8_3 : LevelN true q40T 8 q40d8_3 := levelStep_fast (nl := 1037) (nx := q40x7) (deltaRead 364 4 (hExpand q40h8 10 11 1024 2048 [0x7595aad6e121936b71109d36b3f3c34e9c5714ab2acb3fa38595f6526d521cd72b811d70238686fdc55f7f16187166b5c59f26d65ae2db0d0df659659f6b9aecda9,0x6d2ce04631fc08ff811da8a6d38284c5b922fef57d1f4dc4471f47837efa594714cc7f168f0e2e9e2ff5da97ba6a00,0x2fcfcfb3c5fe9de02ef0df94d47ef1bcbab8b4fb431c5d7e9ab7db3829beb56bdfef6f6f6f,0x10bff9fdfc13f7e7c34ef0bbd76429ab7b785de67c2e43a3a7dbdf46a0f55cae2d5edc5dbe8d4b7bf9af6fdfcd7ede,0x7eb57d7d5d53e2ffeefdebdfeb7feeb2cbb8a75946fcfbb8987aef5ee62ba77091fdf7bdc44b17ba3475e5ef7efe29b9c542f7c5afd7b475c5dfd1d262,0xa6d5ef3f2f7567a3ad3a74f93f7bbb8287cfc5ee48de0000000b679a8dad6b9b05b3ba3be7477fbc7f033e6bb4e066844878,0x6ad7efd56cd2eabad5422b5cd87817596b8174381744fd6cdbdcd7b57362d5c0cf43702e9e05dbebe7eef82a287806fc07363f3567b7e56bde5c,0x3aecbdb45a7117ef0de006f0187f153e2bdf3c5e244250c0e6bf8009df3f3f3f04a1b923ce,0xcc7ee6c95aa3f731cc47e7e7869d35c52a9cd96a19c547ef5c56e1fcd621c5b263e63e1cd6e6284e3e9f44d12a3f8bd6b7b8bf7dae6c5931f93a70,0x1f8be514c7dae0a1317816ef802ddf00000601f8007366c056fdfab2fad76,0xae6bee8b13a2fdf9cd9f09d383c61e000000001bc030fe6d1f5e,0x8ac5daecf8beef22ac7837369c275dbf7e736ac274e0f1878006f006f0,0x4378c1cdaf03c6e6d9848f30fc002b7efd597b6bb2e6bde8b13a2c3c61e,0x4000000037e0078dcdb7091e6adfbf562ed7622c7e8b0fc0,0x10078c29bf1e5df77aaf7fbdbdbc04fddfbeffebe9fbc05351becc5ebeb5d5beb7e,0xbe1ae87ef0de29bf7ef2efbbd5e27eef06f52ec2bf3e1ae86fafafa7ab537d5d5f8158,0x6b01cda71cdb31cdb72dad16e0a188b0560e54d839a2607e0282cfa7d06adf9f5ab7d59f6aa2af8f,0x1fb5fbc378a6fdf8fc7eabdf8dfbc1bd7651abf3e1286fcad4f55dc60beb537cd607367c736a,0x7138ac00b6b45a71160e54f82b000fc28187deabe463e9f43f3f0f9f,0x19fde0378000000c281800e6df815f41f97d6bb2e6bee8b13a2,0xd0fe6e1e2128500f0de0037371c0afad41e6fb3eef5cf422c703a845fbc000,0x1af00c28d43f7886428595fcdcbc4381d21403c37800000030,0x47373c0a1fcdd3c434c3ca0d4fde3430a7a8d4f6bdbeef5cfbde8b13a2a01e00,0x9d1df9b8e16b9baf95f41ee6edf67ddeb9e8456b821dae08708bf92478002bc03a3be0a1fcddfc43450a07f378f,0x441a742807807092f0015e0e307e1c617c50f1cde7737ad421b81dc284381da140bdd0,0x16a06a01c1468cfdfaffefff7ef6f6f17ff77e147ef182cc3f9bf78bfe086bffde30f0,0x56d78e6ff678ae307e6fdfbce6e9e7377c7c5fc147c8b56ac04e9cf67e9d38ae6f9755d67b9c07957546e1ede6,0x8f167c6f04346f8ad5bcdf6b0e8f3478bf897f4bdd07184a6a003828d1b924fefbde1e37efe8f38fe313e,0x12ff45bf9c0f8bfd3bc16d79cdc3ce6e5e26cf15c617cde7378c7c5fc147c8b724a9d31fab5607b3f4e9ae6f94e70550c,0xc7fb9bf79314271e268f1ce07e74ef1811b7600027000000e70daaf2af279c448,0x4300024006011b760000286005415237386c15ce3a0e06752,0x4c0009c0123a397262cb5cb1ef56af56b5dc526edcdeed7ddf77dafbe2d5eed5b76adbb57c6bcce7299ce577472e04baaecabe39cb6bddf1adbd6de7397b966,0x6f2d9bab157c7398bdaf85b62eb739c96be2ed75f1aeb6f5b775ef9ccd5972f77c5c55b715d6d97457c5eef8bdddf5f77d7d739c8eb177392be2ea5c52e8a1c0ceee06708ab931e572c8,0x1a85435cd410a856ac15ce7755b9ab565cd5ce7afab72a1c0cd0d76bb5daeabed5f680e70747384ae4c9472c9a8542a150a8542a357573a0,0x3ce86c8ce745ce8ecabcabcab556ab9c473858ce71dce32b9c8de7393ae73779ce7eadbb5c08eb811dab6ed15ce22339c755e55e5702357023b579d1d6f3a3adae046b4e0471b6a83861f27cae551c3f6b991d7345ae2955cdf2b80d55b7ce92ce02dce96cbed73a6a,0x79d3d701aab6e379d47385e719cea79d573abe7596df01a5b7673adb39d75b7c0696db80d2dbd5ab00004ead3a70b5acc2ad4ad548c0000,0x40000048c0000000b5acd69a6d480c00000,0x20027274e9d215f5fab2b7265c51b812d6b73518a6e7299439d4fd7aa782954e0e767919ce4313ab382973b4c,0xcdb3958056bcabee439dbe39dc6bce77382f3098dcabe34e9b7fedffbd6e4cd90d798acabcbef3acfbefafb232f3009bcbece,0x35aad56ab541c99f2b965d42a1a15a615351b51b57546dca39c3f016c3ef39cb5739ddf315ae0a55c0a662a8d546df2a8ce775ce8f8c76bcad36aa72d57387c09,0x3b814cf029ce8eb79a7814a77029d3bf7e219c5330a5e6b66b5b9a99579b9cbe52f2fbc647efbebedff0528fbfc73bbce71f801c0d347389d59c0d39de6,0x29b670bcbef0348fe069906baadcabcac56a5e6e77baf2b9cd6152a9e087c0a677efbce8e7c537a3ce15797718bba14bc8e78c97c73e8e6ff814f043bfc2f08e7814b0bc,0x18e60e052ca8fca8fdc9a2b572ccd3ab043434e9c546d46cdd31b72919ce36fb5f79ce62b9cf5e7cc56b829d702e98aa364e7433c636b5ac46738dabcabc9e05cae05d2,0x635535254de6bcd3a74f02e8d9c001f80000000000000166,0x85984d980271380123c0000073afc02cc274e39e065984e9c,0x21c14f4e0000fc00000000000007d982cc26cc,0x49e06988627002478000039d863f1c0d2cd3c0d3434efdcf074d9a781a6869df3f3f77c131430,0x102ec000000000000000000048c0,0x817600000000000000000270048a855a,0x702a558e33182d6e33b848d3ad73a89439e16beebee1232d600007016c1233ecc16622,0x1c4e8b0072cec001c66701c67b009e751235ac0bee8fbf8fbf91a727701690180e7878,0x24e3ecc39e2d9bf4589d148])) q40cfg q40l7 q40n7 rfl (by decide +kernel)
def q40d8_4 : List (List Nat) := maskRows q40W [1,0,2,3,4,5,18] [3723959,9015,52031,2714679,6591,6583,6804895,9919,17983,1346079,1330365,1330366,1328927,1329311,962479,6319,964015,7855,21311,16319,968863,960059,3899,957087,639807,957471,13503,8383,5051,3063,1222687,640439,1223071,7423,7407,7343,6527,6511,6447,2295,991,4351,1663,2943,2879,10879,10815,1375,11999]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l8_4 : LevelN true q40T 8 q40d8_4 := levelStep_fast (nl := 1037) (nx := q40x7) (deltaRead 417 3 (hExpand q40h8 10 11 1024 2048 [0x1c0001c65701c66b0000000000000e0378004d98,0x2f6271392370c5cfe1fd850f1bf7f3b1c50fe33fbda74ea1fc687c4e9d400f1800,0x10fdfbf7efdf800000000000380de005f5aecb9afba2c4e8a4,0x2c0005600000e32d80e337800000000009b30,0xcf01bc4e27246fdfbf7eac15ab05615aed7622c703bd16000e6a9827569d3800,0x800073c4c9e78ba780de9d384e380de381de248a739e360e7898e037a74ee0779c31b3954f0ffc13ab4e9e7658e037c6834f01b,0x1d3a74f1a2d3c06f4e9d28a700007197c0719cc0000000000009,0x1d761231c68f071a4c4e2701c9a72d72cfc177355ce6fbbeefdf6bf4ead3a6f30e7919cf27423ad575b9aa1cf2b4f029d3a18,0x15d8acbab279e5e9e053a74e09d76bb81a6e06930a9ba6e54c5770348703498a509dfbf7efce04b83814ebde5cd765eda2d388b0,0x172d0c00000279e66969d3800013a74e90c00be304dd8e78f8e04789c,0x29c1cb470000073cdd3ce16455e55e48c0009001b9e96e327839c3604f03bd3cf374e9,0x70000000009d5a74e0000048ce7a7c6530000138,0x9cf530e70d812d3cf574f3d6d2c00000004e9d3a41aad4daad34e02d726eae70b51b5ce1e370fbc,0x1e7953cf337cc4e0a73c0ee62a0e4d595cb4ea55a15a61522b9c2cf3dd98ce7bdcf7ecd795a781dd4d7387c39e86e7b38e7b93a726f34a29dc0ef4e0046e,0xa6fb87ee7978fd169c458396a600013ce16460e7a3aaf2af2469d20300919cf87f0,0x5ce2701f84df185f166136610e07981196ec65bb85f1046c8c0e7a98001382f8e7c905f0918,0x1048f000007389dcf3b7e2f8b34df1a1a77f3e5e7cdf7c592be10e07887cfcfddf04c7c339f0fe0e715800,0x4055984d984f044c0039f4615ab4e9c00001382b9f4eae05fa74e0091e,0x10000039c56016613a71cfab2cc274e07044d3801d1f2d747cb583f7efdfc0bed46a6d703c9,0x700158ac0002cc2b5b9ab817f3ebbdb817a781e47ce0005daed5a2dc0f3114def817cefcf6fcf6,0x10b670bee5cd765f5a2c9b308981d1f2d747cb59c53b1c09208d918000007024e7d90702448c0,0x671230e7c5c69b0ae35582fb765f18004d984f053c08c8236306123000e7ab804e8c,0x3ce3217d85f7091848c039f1f1a7c39f3f1abc1ce2f000b7edcc2dce36193160460c2dc823646073d6,0x1c0009c16e73ed82dc48c024724be1919caab880731de64bccf79a36e6afcdbb5b96fadc9e7ddcfbe79c5ee79f82dcb35bf6e69d39cfc39f8eb72cb7d6e2780e73f29,0xeb7f5b9b9f9e95bf6e4e16b8d460e3599c076f7823701fa2c9e3638448c8237023061235f746738c8705485f70918,0x473d0c027048c056abb5b95ab5bb0c086e7eb8425098273f9f37e73eac47359c6bb299e687032c873f1c,0x1bfb773889f13ae2a18010c2f21640c4673e48fe3537f1fb9f4ee35b8bed4df6e4dd19ce32a36339c6c6dffc7f3ebbfe7d91ff315f3cfb782a71b2bfe04b3c09626e4d97fa3396b69d59cc9b39a3e,0xf151d1fa74c6738c939fb4d97d8ce71b8e7a3a3efe3efe6ff812df3c09657d47cc64914c7ee7e979c6cf4ee04b3c0974f0258f9c1cb5f01fbf7efa1e3073b3c,0x8e04b8143f9fbf8bfd3a806a7efb3c30a0351faf6fbbd73ef7a2c4e8a8078878,0x519f0b73084754007977ddebf8a1c0d21c0d2fe28ce4dbfbf96c46731ef8ce67df43c5ffddf19ce434673d7d43f9fc78bfd0d40fe7f3f678,0xaff81a2fe8078e499c327f7f101e63ffccffe878bffbbf9da6e7b1a9651f678bfdcfeb50b2becf17fcfef9fe5fd00f14bdd18,0x115f5f81e27e7e9a81aca0278dbd0c28c005987f3fdf123003c37da,0xfef54d4ee127b86560a9a9f12a9f2efbbebdbce7efe73f8c7c5ee0a9c6e3c44f2b9d4dd5759ee7fde4dd53873d9c798,0x47044de2cf9e0891f3e21eb7ab9ffd430851e2fe0bfa5ee8e129c32ff7f2d9b7bedef0bffbbe96c53500381e71b9a179af37f1bef,0x117fa1bfa0078bfe078bff0df1ffbd5c9ba6a796d54d4d4d4f8a9a9f7016f27caf1b8daf8e7f3c6dbc45ee0a9c6ebc44ae7534e8034,0x31f51ffcff7c2a3ea3fc0ae07951fe3a007c7f03c47f8c535fdabfb556b706fca7efbff46c8c2fed5fdad6b7155c07ef6b2fe0,0xc6c8df81662f51de4e5304e9c05fdabfb59661c6ff7dfc11b230000000598,0x8e07bd00a0e07a9180270559802713923c0000073b5c02cc274e3a01e,0x56613a70382ae9c0537f47cfe8f9f4f2f75fbc4fcfce17afbd78bdf9bf71bffdf89f9f9f9fdf81665a,0xdea7f4fe9e80992d0d380fe8f9fd1f3f7af7fb8dfef4fcfcfce07e0000fcfd660e80b6c740695b0918f,0x77efd3f85b166136c62189c91e00000e76db9ed6fc5b1669b63434efe80fd023ed8b256c21c1110f9f9fbbe0,0xcc7c30bdea30a2edec1380a854302bd5230a30016615d027dc156a4600,0xa7e7fa38411b817ae91f7ae91ffb8abefc38e260b5b8e4c8dfaf39d54382ac2cfcfdfbe4607e003f3f5983a0548,0xe3f4fe22c4e8b2eac7efdd01ed7ddf4d46bba05e07d2eabcdd033052f3eb55d5f756baf8c00fe093e17fa2,0x1d77f02df09ba3e6ef5ac176e81b4baaed6e605db814f8985d397567403fdfba045351beaea5e6b30e81d79f5ad8bab7f032f0,0x37fa18bffbffe2b1b8e06e3859c71b71c7d5ab000acabccbcb67a07fdb3eb66460178b6659c72e72d9b32fb6ce9d3b84af0cece1d9c40ecfb3ec,0x7ecfe229c47f89e7145dc5538acf180dc61ad9bead99b6d3791baaf32af32f31c6f338e5eb678e6ebedb3a74e0abcbe2f2dcd56cd957c5f6ebedb372d9a98adb1316bce81979c73b5b365f56ca6db,0x89d7dd7dd6db5b72bedb337febfd4c5655e6b67811f03df2f3816a46715ac0b5ba02e001798179c0f65939c0f7a0864b4e,0xce7efdfbf15ab46e15b814e2b5ef2e6bb2f6d169c458396de0000004f40ad2d3a70740e,0x1c004e4e9d3a42f5c9befd7ae5b97a0e9537ae953f7ae2b77afe6fd7add00b8e2dfc7dfebd47f406e3957cf01f5f379ceaafef3a08dfde5fde5fff3fdf8fe813e17cdfdf37fe2f1f795d03ef8,0x37f37f5793d04acbe780faf9fbc7de71d5bfd7fcfb2f35f3c07d7cc7f016e813fc07dfc07ef9457fc07ef9e0ab7f1605ead5ead7ee2b9bf7470823756e38783a026e3912303f00,0x803f3ef3a07c16703ddc73f0741091fbf0fd3f8fd748d389c])) q40cfg q40l7 q40n7 rfl (by decide +kernel)
def q40d8_5 : List (List Nat) := maskRows q40W [1,0,2,4,3,5,6,16,11] [208575,57023,208959,121919,13999,223,13487,17087,447,431,5279,48183,63031,70719,32831,13919,5742111,22623,122463,63583,85599,10335,58975,4703,4639,122975,26719,88671,51295,13407,16991,351,43615,46655,92223,27707,5541423,5529631,33855,64575,17199,2141727,30189087,62783,108351,37695,20799,20543,65343]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l8_5 : LevelN true q40T 8 q40d8_5 := levelStep_fast (nl := 1037) (nx := q40x7) (deltaRead 470 0 (hExpand q40h8 10 11 1024 2048 [0xf99e5d65d7976e0e177aa6ee0ad65c9b737efde2ec1589d762a194fcfc5d57dfde3715dfb3ef3dc39fc9fbbe7c6,0x7f7aed767deeed7686ba1bebc9f6f67dd53800fdfbf7efdf80000ac56000,0x800000158380deacbdb5d9735ef4589d16012301fbf7ef8c18702fba34e06a,0x637562b000000b73560ac5daed5a2ce06b6611303817f415b9c0bd1bc0d63e37008dbb817c6d6ae377bc,0x16a30f184ea01a83a0b500302bebc27e7f0003fa0bf891e305a,0x38ad77dde1b9cee39e660458e089a2a18150a87e7cc2a7cae757755d67ee831bf4dd5387b0fc3f167cf044,0x63e7f7e78d4356078c3822e3f7ea1c457f89ef85ffddf4d461fbc614b62801f678bf,0xf0458fbff1bda976015aeb730078bfd762beefad4d77414c0fa5d45e7d5d6c5dfc0e7c26e8f9d75b980,0x11ed4bb00af17faed77ab05dba09d2eaf13c0bee9cab943537d1752f3ebebeaeab99cf1380ddd8bb5eeebdea,0x12ec5d8bbdaedc15aee05faeb575abb59885945de85d0ba1c25b867e5ae209c45ad713eb56c7ad42d702f85e6bcd0e3bbeb6343435b167ad843817a0f87d6a8fa8fa,0xef289a9a39cf47ead1fd0563fa04f016a8a3f82b570248f8ab93851cb7682150f857d42a15ceae9d06691f51fe8fe813fd05fea3ea3fc5e57d7024ae049fc77af1c787f8120f,0x78127c6f8000039dbee7b7a87d9bda1a750fb3c43822a1403c00000073b8c,0x5435984e9d435984e9d4030072dec1fbf7efa1e30011b8143fa0d6f69,0x3a75007ef1a70a01faf6fbbd73ef7a2c4e8a8078b7bcb7bce8e9c9c73f96fdbdf6f7d38afd1e27eef,0x3791b85e6a003fa0dfdf1f77ae7a62e04c262bccbcca1d05abecded3a7503fa0e78970264a81c09a8f18,0xad71e2c1c793380b303a0d638f367e8b4e22e8e1309dc25f70d2c17a9bd4fb8b0f9237ebce7590e06b0b3c48c39ee603f0,0x19de247a7c6f47f1e3f1b8f2fb80b789b3c55f1e6f3a0e788bf822f915eb9394dfcf2e0b7a6de9b7a6de9f7358f23e63e6f39d65fde741dbfbcbfbcbf,0xf87417f8fbfbe63fc08fe06bc1163fc47f03547fb81af982b2358be71661d07acc3ecd167029b308995803955e732cc,0x4716ec1c0a70282ca5941c0a681195d1c2ba3857029ab5d1c2acab55155ae0531b6b2b29a9aad51ab56ad5ab56050,0x2e83f4017565d950a84c2a6a150a2d516abead51f5155aa229e8eb09870568f84c7cc3056bb05d8e8418e8438e8458f,0x745b822e22c0ac1cab3000141d08e9d09283822d02150a8542a11b50a8545508d428c050be54,0x259657d7425a3ea2ae07b44594cad4d51baad6a6ab5a9aad6a6282ca00b551b31b5351b56a7a3ad936b81ead4c6cdaad4,0x5a8000e5c340001c0594bed7d7426a3ea2ae05544548da5f3439d2f190a3a13d1d0a28e05545b756aa32af2af2b81555a,0x6f3a3ade7475b5c0a969c0aa36d507273854672e2a4a8d36a755aae2df57545509297ccd423885f638bed42a150a85f2973dd82e9d37435d0ba0134ba6130,0x3314ddf3d0a6eb27e114f03e8703e98a1c0fae8568ce8556ac85aae857ac8471c07617434342ea21f7590b2ef8450e8597cd90be617cc4ae3db5d07eba11d71f2ae4e90a8ce5c748ca4657170abaaf9a,0x182faa73a5e32108e291c5742d8595d0ba1655bf0be6af985bf19ceea119cf7a1742e805dd1d605f31f05f3743a17d967430b2cbeddcf0afabb9d2f1908db2cb2cb7ef9b2f9b7ef9e131c34f93ef28ee1dbc41788bf118e245c5038a0f146e6a1c5c78c0f188,0x6dfbe56ff3a3e31dcf0b9eff1a5bef1bde399c7738f3dbf7cadfb3a18d9d0cadfbe56faf95bffbebf7a86050f143d5edc05bcbe7ce867e22f7046b3c44f28,0x9d0b7ebc2861e30f16b82347daf15c7ba9d0929c9d73a3872e4ae91f5d23ffa387172afe7015a16ab7470b55c09aa1e5742785438fd7d7d3c2a150bc,0x1d79bf9ff67418f85d9f77e8686fbc87de590e8530e3f179d0d21c09a3e147f0267f02682287026870268455a8378145f347435a7016a8ab81f511500,0x72b972d0fa7d0f283a177a9f5f41ab7e7d6adf78fb5c0fa3ed7f03efb5fbd6acf1acf7016fbbf7efbbce86de59e22,0x3fc0fbc8a86054d4fb8b9f95353e5742885438fdf857d42a1878df8788703e8f87b81f79d1c2636703f7dafde,0x3c46678a14fb8ba791b31f3e0e86ff5ebce32377035bb902f88dbb81846f9bf7e0f1bf0f477e22f7030b3c44fe871e11bc0c23e37dc0c3c,0x35d1d6ba3ad7276ce8ebcb9aa55fc5d6beb4da9d56aa2a8bce8ebceb65d1d7a18fde3fa3ad7439be67a14cd7475e875d0eec8b81822e8eba77e7f475e87993cf3322dc0c37f438fbce87be114c53791df43d,0x1fe061f113c0c22e0af3143596a16acd0a8590e3f10a8739dd66b3216743eb3cbce87bc072114382bc3812422e3df071f3e133c35338777106e235c4938a1f147fe2edc5df8c17f1898702443cbce3250e04d0e40df0bcf80bc,0x1d79bf8df671ddf8686f5e743df87c381221fc091fc0921fbd6acf1acf1d0fecf157cf9bf7ef701cf117f057f22a9a9c0a9578a9,0x6a7ce8ebceba50e865e2030f187843e1314f8c0e237fc513f7efdfbf7efa7179a3c4fcfee7778500,0x7530016ce050fb3c48a035197d6bb2e6bee8b13a2a04d1e3786fa35b98,0x8a01e5df77b458e08da2cfdfabebe878bffbbf738fc281fbc6143fa2078bfe08d1f7f403c,0xb92770d5fdfc41f990ff340fa1e2ffeefe779b9f06a1fc833c5fee883a87d9e2ff813f442bfa01e3072e7a1801e30a,0x8c1d10f0fe871e2ff4ea6a6b28003f78c3f78c2778dc9e274f2e8fdf1ffbda7561ee2f5e,0xb4e9f390c7f440f5e7191974448fbcc8ff1c77be63f81acf977ddf5e8efc45ee0afc867c44f09f2514fef09dc0d6781aef7035f37d7e,0xfd7e7279e1ad8ae5d582189d5a74e2a3756ac57472be2adcd4e88f57ccdd3c096e5262e054ae055315603a05ee829aba1e69e04ba7702aae0559d10f5e7445,0xe9e891a7812e9d393ab702ad254efcf6fcf6056ad1bab056bee5cd765f5a2d388b1c35f0002756,0x674e000004e09e895a781b69d3802461742e8502e9f4860e5d7800f6,0x401d11709e87be90519ec03d813a7e7f072ecc03f3f0009e75b23073f4f,0x6f1fba2460e89523c4bc247efcf0d3823bdf3f3a2c4e8b072edc3f3f00000f,0x6e7cf43991ba2360e89323f7e7b1e0c3e7e7703adf3f3e5d234e272edd12fcc7c2cb50f64d261721e,0xf474fb7bcbdfa7eefb3f7d6531ea7cf44cf0bffbbd6b9074fe7dbd377b7ef6bb5bf5d1f6d57e2b2a460b5594d77130ca,0x16f569d7fad62eb7f15a6deb5c83ebf04b0f6ba18b9c62eef42fe175fdd0baaedd1375d5ce732e2fb755d0ba05d6a1741ae86bc85d0,0x5c86e1d1f6edd1370868eb21a02609c3a277efdd13f8bde2f3071dfd0e4239595a98e7895a1c0cbf7b5fe86432f20c03f7ef,0x77efdfd1f3893747ce2919c5f31c0c208d91873bdc000e061c84b002b056560e037ab2fad765cd7dd1627458,0x2e061d1420e06091813891aeb733fa28fe7452c5e71cece35d9e687032c87453cbfb76eb575ac2edd1532ed742e84c2e9cbb02ecbc,0x6176])) q40cfg q40l7 q40n7 rfl (by decide +kernel)
def q40d8_6 : List (List Nat) := maskRows q40W [1,0,2,3,4,9,5] [643679,6239,648407,1599,13775,16079,31071,31199,10943,22079,52415,28351,52543,2623,28607,4031,3999,22335,22463,22591,22719]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l8_6 : LevelN true q40T 8 q40d8_6 := levelStep_fast (nl := 1037) (nx := q40x7) (deltaRead 539 0 (hExpand q40h8 10 11 1024 2048 [0x350562eae739aedd153217957d5406fdf0717de8f372b2a14ba1950f42fe0bfbc82e85dc7820e42706835e40afafafafae4f595cbbea150d0,0x6b5042a15ce72dcd595a15aa1c0a6b285d5751143818570308455ce6b56e7eb9d0377413d5d0fa3ae429aa3ad1d56acbc86ae8ab7d47550e06086beeadc0c342afb57d,0x1a85721ac2190a3c5fcafe8d6500429a804d1821878c03e1e2ff4efde30f,0x465bd1f6f47e5e739ebce8a179cfb2f3a2ac775377dde1898b80e7058e03898b727be901ba4072f0d3ab0fb7b8bf6fe703a74de719297456e0b179b9e1ebce367fd002f1c787e780e27c4a3bf9,0x48a7d9fbe780e69dc073f80e3f80e4fd9e000039df6287f215f10dc16214390ed7d9e21a7500f00,0x6cf0001ceff1437216c2ff7058d435985fe9d403001fbf7efdfbf0a1e37efa,0x98140c009c8dc0a0197d6bb2e6bee8b13a2a1fd15fc4e9d403c6fde6f,0x137e7efc143c6fdf468dc0a01fbef9fbbd73da2c7046d160503f78c38236a10af,0x3d163c5fe9d403c37b721ff1b910f9d15fce8b1e9e039ede22f9f22c1cbc700f184f3ae918789,0x11e048f0df84ef1817c63a2ce56380de3a2d63f459366113072aec9c0039b260,0x19c5254c2af556f48c54d1353496012353547e4e4b4e2553ab56ad5352192a90,0xd4deaa5154e04805d8bb274e9d3a7e4a9f98a4a98a62960745bc745cc9d760bb1d1771fa2d38,0xc583957e04e0004d48c2af556f48c48a9030090280602be8,0x27d454116a6a8fc964e4e9ca8fd4d516a12a32a6f5528aa71535353535ab56ad314ab51a80,0xf2f4a4d4d0950049417d57d745ea3ea2ae03544537c4b9d24f18fa25195795795c06aad4d46d27a2fd27a3052780d526dbbc9bc9b5314da,0x1e0351b6a8397ac8069b24d35365009be240054d5fd5fd455148380b4805d3a6e9d201f2,0x2e8c33f314914c413a6a4d2a9174e9d374fcf46293e6298a48a8397b4d48548a013ce9278c7c9c12640a,0x1bcabca8aa291d18e4e8c9245245200884d4d73a4e31f1b374974f4659e8cd314c55c36b943d72b0e21352a7365ae70551545ce878c6cb9fb71b4e803d047a0cf41d8b81b22e8893d15a62,0xcc53170364541cbdff7d7ef54a92af143cbe3fa33fa92e8c74947f8a8fab5eaf476f117b82cd9e22789f0a,0x66a7c5a98a7c5072f89a901f4f9d269a09e8bf203ef1f3d1a243a34c43c4fcbc247c8f,0x19ba77dde90a9f8be298a48a62ad41a8be28e8d5e049515703ea22a0e5f349512afa7d025d192928cf,0x1bcafae07d56bc25f3f5353f31dfda98a7f81f7dafdeab3c6b3ce8d7e746cf4fddfbcbbc45f17915072fa901e28,0x53d1824078887809f91e27e478])) q40cfg q40l7 q40n7 rfl (by decide +kernel)
def q40d8_7 : List (List Nat) := maskRows q40W [4,1,0,3,5,2,14,24] [2175,1914431,856639,18559,18623,7657791,1293375,30591,1305407,2943,1179711,3007,1915199,1177151,5503,2236991,2873919,11647,9343,3830591,3831615,9855,28031,4571711,3519,14975,6166591,11903,11967,105343,60031,105599,60287,255,4735,60543,16255,18815,60799,11135,4991,4479,8575,21887,1285951,19903,105919,4799,6079,5055,4543,7103,6847,3263,1924927,1927999,1920831,7759935,14878015,7020351,13394751,1283391,25606975,43986495]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l8_7 : LevelN true q40T 8 q40d8_7 := by apply spFour (ws := spareWitnesses (List.range' 232 64)) 16 <;> decide +kernel
def q40d8 := (((q40d8_0 ++ q40d8_1) ++ (q40d8_2 ++ q40d8_3)) ++ ((q40d8_4 ++ q40d8_5) ++ (q40d8_6 ++ q40d8_7)))
theorem q40l8 : LevelN true q40T 8 q40d8 := (LevelN_append (LevelN_append (LevelN_append q40l8_0 q40l8_1) (LevelN_append q40l8_2 q40l8_3)) (LevelN_append (LevelN_append q40l8_4 q40l8_5) (LevelN_append q40l8_6 q40l8_7)))
def q40x8 := toC16 q40d8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40n8 : 371 = q40d8.length := by
  simp only [q40d8,List.length_append,q40d8_0,q40d8_1,q40d8_2,q40d8_3,q40d8_4,q40d8_5,q40d8_6,q40d8_7,wireMaskSize,wireBankSize] <;> rfl
def q40h9 : Array Nat := #[54017,25347,29319,90889,45835,33423,8607,431,70576,99249,119730,111539,21175,16959,12751,2097631,4479]
def q40d9 : List (List Nat) := maskRows q40W [1,0,3,2,4,5] [575,559,4671,7679,767,751,1407,2943,2367,2495,7039,895,3775,3007,1023,2815,1663,1215,1535,1279,1151,1791,479,1727,2175,831,5503,671]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l9 : LevelN true q40T 9 q40d9 := levelStep_fast (nl := 371) (nx := q40x8) (deltaRead 94 0 (hExpand q40h9 7 9 128 512 [0x67fffa9ea7e94fdd4f0c0c3073a0f53f1f353f4a7a9ea7a9ea799e67d07cfa0fb933dca2491,0x51fe83ffb9528e8ff41e683cffd07fe7fa67a681628a2512861941ea507e924924c51d8f41ffa49314763d07fec4ec683f,0x7d8962674cd3ffc59fffffffff72c6e5cc3ecd1d9904b4c53d4f79ea7ecc0819878041cfa3183973173319a,0x4ecf068c7061d9ca3180e5999ec67fea7a9ea7bc0261e066070728de78e7ff4253fffffffb9a3fffa,0x27f6969fb9b3a3fb4d1b9ffe8dcb4ff3fffd4f53d4f79e18182c1c613c73a67a689fd09453d4f53d4,0x3e2cf167b09ec2773973b73d73f1282a38b82c3065d0282a38b82c3061c58c203914d33d34318a28a282c16308c1249248542fec3,0x1f492150bfb0fc5fd87e2ff3ff53d4ffd4f79e181860e7434a7e3e7fd4b4d4ffd4ffffa1a,0x33ee84eae892ba328ff435fa28e8ff4346868ffd0d7e7f94d33ffab59fffffd0d4fffee90ea29fea2528691,0x3d0d60d1560cfca34348f43441345463cf53fa1aa0e81987941d073e8aa0e1e86a515407343467fea7a9ffe94fdd4a0e987,0xc0ce83b838ce78e7fd4bcffd4ffff33fba53aba64ae9ca3fb3fd14747f66599ff67f9fe7fea7a,0x19ffa9ef3c30319c1ca269e394d53ffffacc9fa9ffff44d2ea0ea2519a3b3c1a26c1851668ecc826898c3b3944d01,0x1cb333ff53d4f53d4ffc3030c1ca2b9e39ff5313ff79fffffdd49f7fca3fd159a2b2ff947fa2b,0x9a2b2ffff9fe535cffab69ffbcfffd8cfffd5d55d5a7493a8a7fa628ec70689f05d249e29fe98a3b1c1,0x689f067b9762f44ee0c6303033c73e89e0c12c4cffd4f53d4f53ff0c0c307287e78e7fd4ccffad79ffbcff,0x267f7587bad749ca3fd0ffee53947fa1f343e5cb97a1f7a1f3fcffd4f53d4f53ffc3c0cf50728c678e5364f,0xfffffef3fffbae375e5f4ff11e609a3105ff4f11e60d18e0bffff0c37612ec65d94bb397274f772d73573954774374974b7517535c975975c2fec3,0x7eed10976a80bb67bb75770aee5c542a1422e1c5d80d87f8eee92bb4b06bb5b0757777788542fec3ff577aaef8542fec3f17f61f8bf9a7c3dced521ff,0x6246186246ea8fb4b9696ddd586586945102c64fec916b22d2d3896307bbf2d45ac8b4b4e9d145245da80c85ac83901a3346eda3723,0x25a591a372df64d30c30cbb4b0614d8c322f7808abc17341cd10390b5507646da27344ed19a7db97373d54a7feeacdd796972d2dbb4b06363178495e1de25e2de3089b89b689f,0x2dbc737905a8b442d2d223711b44fb7c4699792a232f29446c6595dad838a5ca28b903c3908080c8daa8711a1c6d0e0fb94a7e3dcfd5355bd5f566d6c1ae5bad207ed,0x68736ddad839b19bc2b26b273f80881969a1c6d0e1ef2d10101fb68736900806870b7036bc78f1e536d3fc32a9ee8a5d347fe7f415031f11fd3fa7f,0xfe170bc71bf4629ff1f61c6f0cba7ff8a7f41468c4bfe9e29fd05518f414ffffcfe9baa00f53555157158359d5b2f5cd5cf5f0f604a24618a2,0x284988da1fdb7766f10bd9cb94ffe223042d2d2e93a46c78d97a422989b687f6912d0de3c7a1fde87da220321820720346687db43e46d82450c,0x150c7fbccb092af36c90a368627c0c091285466857c8e9bea04f53755357358559f5b4f5d15f2e24c4a15feef0de297cda1ba7114c4342a6854ba49388a62742bfbc7,0xc7a157a1512091e3f13c7e27c47f4fe9ff01f0ee17c0dc6f462fe3a70a823caaaba3974f1fae97f9fb6065879bc62fff6a2f1199,0x2d2d2ffc53f6d18ed7ffe8c5fe7e9254e35075135235395575755875a15b75c55d95f56063658c3eac2d50a249243658ec42c6aca2ccecead12d4ad706cb1a490d963d963b95,0x35090caac78f1e3cabb95a31faed7f9fd0540c7f4e9fb11378e5ffb53796d53fa0a344e5fa137ffc2e178e37e89d3fe3dd3ffc53,0x7e82a89fa0a7ffe89dfe7e6a16e60dd05569fdebb8b98618619b9696dde9ef2ded16d51ef391b1e364979ea872dae7439b68af6bdb8bde827ff6a9d0e16969,0xde8509dbabc78f456edd507703287039a0e68cd15b68ac8db28725e8c52f4a28ac252565e93fde85bad0e509f0303427d090e84bfc74e550d73373753b55d5795895a55b8f5df5e15f6f6094273a13a12f,0x3d895dfde459a3d9dda35aadab3d09db64e84fa12fdfbd0b7574f426a7427d097ef1e3d096f425d09ca138f1f89e3f13fa7f4fd0e3ff41cf8770bf41db8de8fdf,0x1c66a1e1955e7f7fe7e61977c7dff96db3fa0a347e5ffee01e29fd051697fffe7f4e751151b52553d56092557b58b5a75bb5c75e75f960a3658d585a,0x14a85ec4ec6eca6cd6cf2d2ed5ed746cb187d2486cb1db95bb5c0dc30d963d963])) q40cfg q40l8 q40n8 rfl (by decide +kernel)
def q40x9 := toC16 q40d9
theorem q40n9 : 28 = q40d9.length := rfl
def q40h10 : Array Nat := #[11,2076,1821,279]
def q40d10 : List (List Nat) := [[w4,w1,w0,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l10 : LevelN true q40T 10 q40d10 := levelStep_fast (nl := 28) (nx := q40x9) (deltaRead 94 0 (hExpand q40h10 3 4 8 16 [0x80017f9f8055fe7e157f9fdfe7f7f])) q40cfg q40l9 q40n9 rfl (by decide +kernel)
theorem q40L : LowN true q40R q40T 11 := lowSearch q40B q40l10 (by decide +kernel)

def T_raw : Nat := 12718218127268590343
def wit : Circuit := ⟨[⟨.not, [2]⟩,⟨.and, [2,0]⟩,⟨.or, [3,0]⟩,⟨.and, [8,1]⟩,⟨.and, [4,7]⟩,⟨.and, [4,1]⟩,⟨.or, [11,6]⟩,⟨.or, [3,12]⟩,⟨.and, [5,12]⟩,⟨.or, [14,9]⟩,⟨.not, [15]⟩,⟨.or, [10,16]⟩,⟨.and, [13,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := T_raw) (Tp := q40T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 12) (p3 := 14) (by decide +kernel) (by decide +kernel) q40B (by change LowN true q40R q40T 11; exact q40L) h hlt
end PEqualNP.Outside.V_meta_127678__k13

theorem PEqualNP.Outside.V_meta_127678__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12718218127268590343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12718218127268590343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127678__k13.upper, PEqualNP.Outside.V_meta_127678__k13.lower⟩
