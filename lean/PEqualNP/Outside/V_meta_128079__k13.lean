import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128079__k13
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

def orientTable : Array Nat := #[4521985,5840900,11415560,5849090,5126160,5851235,4460560,5054465,11415556,2392065,4462608,5586945,10100740,4993040,3710980,5851170,3719170,5832706,5054468,10104840,6619137,6107140,10366984,2962440,4995088,4530177,5840897,2924545,5834851,4468752,10366980,5586946,5126420,5832710,4530180,5849089,4521987,4538369,5124104,8795540,5525520,5578756,5527568,5873665,5791760,5124112,5046275,3457025,4602132,4460562,4988929,5851171,2363400,5783570,5849091,2895880,5775364,3720274,3710977,5844996,5046273,5570561,14239778,11444225,5851682,6033424,5906436,4460564,3719169,2364424,5062658,4601872,5832708,5046274,5884450,7946242,4988944,4984848,4985923,1847300,1855490,1859585,3720275,4521986,5126416,5124100,2896904,5785634,4460546,9969668,5883938,10519892,4599816,9979906,2364700,2381080,3429660,2916353,6586369,2364696,2408449,5843043,5785699,9454802,4984834,5791745,5851138,5775380,11416966,5055892,5509140,5832705,5589411,3178695,2392455,3428360,3425363,3694600,3429384,2400260,2924548,3936264,3719187,2888712,3702786,5047378,4476944,5056513,7086081,4523407,4524423,11313153,7970817,5834786,14237698,5588993,9986049,12910593,11317252,5784643,5851234,4984850,5021697,5046278,4988931,5808129,10002433,5865475,5509136,5874915,5849123,8407426,7929858,4538376]
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,_,n1,nl,_,_,_,target):=c
 if i < n1+nl then oldHint c r a b z u v i
 else orientOK target k (o9 r a b z u v) (orientTable[i-(n1+nl)]?.getD 0)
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
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 T t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 unfold ab0 at h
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

theorem sliceEnd {u R T} : ∀ a ∈ ([] : List SliceD), SliceProp u R T a := fun _ h => by cases h
theorem sliceCons {u R T a as} (ha : SliceProp u R T a) (hs : ∀ z ∈ as, SliceProp u R T z) : ∀ z ∈ a :: as, SliceProp u R T z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | h
  · exact ha
  · exact hs z h

def w0 : Nat := 12297829382473034410
def w1 : Nat := 18446462603027742720
def w2 : Nat := 14757395258967641292
def w3 : Nat := 17361641481138401520
def w4 : Nat := 18446744069414584320
def w5 : Nat := 18374966859414961920
def w6 : Nat := 18446744073709486080
def w7 : Nat := 18442521884633399280
def w8 : Nat := 18446742978492890880
def w9 : Nat := 18085043209519168250
def w10 : Nat := 868082074056920076
def w11 : Nat := 17216961135462248174
def w12 : Nat := 18446687779573189836
def w13 : Nat := 4919131752989213764
def w14 : Nat := 281470681743360
def w15 : Nat := 18229723555195321596
def w16 : Nat := 18446744009285042160
def w17 : Nat := 18446727516610621680
def w18 : Nat := 1085102528146640640
def w19 : Nat := 18446650250148948650
def w20 : Nat := 225176545447116
def w21 : Nat := 3689292520605548544
def w22 : Nat := 281406257299440
def w23 : Nat := 17506321826814554866
def w24 : Nat := 2459565876494606882
def w25 : Nat := 17361641481306831610
def w26 : Nat := 3689348814741897216
def w27 : Nat := 275951648832250
def w28 : Nat := 18394107449893519172
def w29 : Nat := 3435973836
def w30 : Nat := 14757395259540303598
def w31 : Nat := 18446537661876225092
def w32 : Nat := 6148895926524396612
def w33 : Nat := 17578658688232845552
def w34 : Nat := 17578661999652630768
def w35 : Nat := 18432388630850633676
def w36 : Nat := 18446744072277895850
def w37 : Nat := 14974412466062085324
def w38 : Nat := 18446744072850558156
def w39 : Nat := 18446744070273564672
def w40 : Nat := 6148914691236495360
def w41 : Nat := 723401728380766730
def w42 : Nat := 6148820867675914240
def w43 : Nat := 1085099281151364108
def w44 : Nat := 14754017507706719424
def w45 : Nat := 3617008641903833650
def w46 : Nat := 3689348595698578176
def w47 : Nat := 2863311530
def w48 : Nat := 18446744070846218240
def w49 : Nat := 1085102592571146240
def w50 : Nat := 187647121205930
def w51 : Nat := 14757394382794312704
def w52 : Nat := 3689330050029789730
def w53 : Nat := 14757395258967588864
def w54 : Nat := 1012762419733073422
def w55 : Nat := 14757170082422194176
def w56 : Nat := 18446744073456906480
def w57 : Nat := 13889313184910721216
def w58 : Nat := 9838263505978427528
def w59 : Nat := 1085086035472220160
def w60 : Nat := 18384537154654240546
def w61 : Nat := 14757395256676992068
def w62 : Nat := 6124988953138320640
def w63 : Nat := 14468034567615334600
def w64 : Nat := 17578660895846036210
def w65 : Nat := 3674993371882992384
def w66 : Nat := 18446475848706886668
def w67 : Nat := 17578661986767729648
def w68 : Nat := 17216923606038006988
def w69 : Nat := 18374966859428331468
def w70 : Nat := 18446744069667225600
def w71 : Nat := 12297828652328593920
def w72 : Nat := 18374403900871474942
def w73 : Nat := 18446725308997431022
def w74 : Nat := 13527611517561453312
def w75 : Nat := 4294639610
def w76 : Nat := 12587190073825341102
def w77 : Nat := 3688504376926679856
def w78 : Nat := 262705969688302
def w79 : Nat := 18398892232440938240
def w80 : Nat := 18374966859426103210
def w81 : Nat := 13889326430589865164
def w82 : Nat := 18445336677350834170
def w83 : Nat := 18446500132451983906
def w84 : Nat := 18446738554676574970
def w85 : Nat := 18446740762289765628
def w86 : Nat := 18446462603027795148
def w87 : Nat := 281449206972410
def w88 : Nat := 18389322083230547712
def w89 : Nat := 18389322302273879808
def w90 : Nat := 18157383335112604656
def w91 : Nat := 70369817935872250
def w92 : Nat := 1080880403494997760
def w93 : Nat := 6148914326164296960
def w94 : Nat := 4294901760
def w95 : Nat := 12297904441321516782
def w96 : Nat := 14757432788391882478
def w97 : Nat := 289360691352306692
def w98 : Nat := 18446462603027786410
def w99 : Nat := 18446744072850505728
def w100 : Nat := 18379188984066604800
def w101 : Nat := 17361652519204354810
def w102 : Nat := 12297641735351828480
def w103 : Nat := 18085032171453214960
def w104 : Nat := 17216886076613765802
def w105 : Nat := 18446744073709538508
def w106 : Nat := 12297829383618359022
def w107 : Nat := 2814792717434890
def w108 : Nat := 18446467018254124036
def w109 : Nat := 4919132337104766156
def w110 : Nat := 18422818335611355050
def w111 : Nat := 16927600444109941482
def w112 : Nat := 1085097073538173450
def w113 : Nat := 18446744073709529770
def w114 : Nat := 13245679143948
def w115 : Nat := 13527593556008217258
def w116 : Nat := 1085102592520621068
def w117 : Nat := 18446744073709547760
def w118 : Nat := 12297829382472990720
def w119 : Nat := 18442521884634054650
def w120 : Nat := 18085043166569495280
def w121 : Nat := 14757320200119158920
def w122 : Nat := 15987159432502824140
def w123 : Nat := 18446743708637331370
def w124 : Nat := 876173328588
def w125 : Nat := 18389040823002136370
def w126 : Nat := 18389322229259435810
def w127 : Nat := 12297829382473051886
def w128 : Nat := 17361641481138404604
def w129 : Nat := 17577817561837401072
def w130 : Nat := 14973571339666640844
def w131 : Nat := 17940362863843014904
def w132 : Nat := 13527405908887011328
def w133 : Nat := 52428
def w134 : Nat := 17361641481340517628
def w135 : Nat := 4294967040
def w136 : Nat := 18374966859431673600
def w137 : Nat := 18443084843176886258
def w138 : Nat := 18446743270550667076
def w139 : Nat := 18398892597513158400
def w140 : Nat := 13889313184910733552
def w141 : Nat := 18446462603027808250
def w142 : Nat := 57421771435671756
def w143 : Nat := 67555025218437360
def w144 : Nat := 3472328296227680304
def w145 : Nat := 13474975696904305408
def w146 : Nat := 13902824189954408688
def w147 : Nat := 6147507294877799760
def w148 : Nat := 13892690936171643084
def w149 : Nat := 18446612720724707464
def w150 : Nat := 75058848482372
def w151 : Nat := 18446744073625336570
def w152 : Nat := 4210752250
def w153 : Nat := 14902075604643794638
def w154 : Nat := 18446744072277852160
def w155 : Nat := 17361654726817545468
def w156 : Nat := 281470681795788
def w157 : Nat := 4293984240
def w158 : Nat := 14757395258765525184
def w159 : Nat := 3689348814691381296
def w160 : Nat := 281470681805040
def w161 : Nat := 730144440490
def w162 : Nat := 18446743854666219468
def w163 : Nat := 7378697629483820646
def w164 : Nat := 1012760212119882764
def w165 : Nat := 18398892524498714436
def w166 : Nat := 18446742978492891084
def w167 : Nat := 3689348801857008432
def w168 : Nat := 17216960989433360076
def w169 : Nat := 12297828798357482018
def w170 : Nat := 12659530225188581290
def w171 : Nat := 17361641481138404090
def w172 : Nat := 18374967933156786170
def w173 : Nat := 18446518678120772352
def w174 : Nat := 12320347724212513530
def w175 : Nat := 18446479095702163200
def w176 : Nat := 4543075445939912460
def w177 : Nat := 18446744073423220462
def w178 : Nat := 4008636142
def w179 : Nat := 17651002172490708212
def w180 : Nat := 18084767257870336000
def w181 : Nat := 14178673876263027908
def w182 : Nat := 18446473641093696010
def w183 : Nat := 4294945450
def w184 : Nat := 14757245141270676548
def w185 : Nat := 278159262022908
def w186 : Nat := 18432387754677305088
def w187 : Nat := 4294954188
def w188 : Nat := 12295014589755599520
def w189 : Nat := 14757395259826621644
def w190 : Nat := 18446743124521778978
def w191 : Nat := 15983518966682279376
def w192 : Nat := 18446744069481956356
def w193 : Nat := 13524516048731159472
def w194 : Nat := 18157382278550649594
def w195 : Nat := 14829734327999122636
def w196 : Nat := 18085043209519104000
def w197 : Nat := 361700864190382080
def w198 : Nat := 18445336634401161200
def w199 : Nat := 1085102592571148810
def w200 : Nat := 1085102592402718720
def w201 : Nat := 868082074090606094
def w202 : Nat := 18446742978492891050
def w203 : Nat := 868082022517312512
def w204 : Nat := 17578661999652569088
def w205 : Nat := 1085102592571149324
def w206 : Nat := 18443366309563727856
def w207 : Nat := 18446742975056917248
def w208 : Nat := 17216398176918761196
def w209 : Nat := 12297923184558800890
def w210 : Nat := 14758239683897969868
def w211 : Nat := 12297829674530810606
def w212 : Nat := 12659530246663416490
def w213 : Nat := 14757395258967650030
def w214 : Nat := 14757395258967606340
def w215 : Nat := 280375465148160
def w216 : Nat := 4557374594662468620
def w217 : Nat := 5787213827046133840
def w218 : Nat := 14699973487531969536
def w219 : Nat := 17294086455919964160
def w220 : Nat := 18445899635894321148
def w221 : Nat := 13455272147882261178
def w222 : Nat := 12316969972951591662
def w223 : Nat := 13522827173100698538
def w224 : Nat := 14703351238792891404
def w225 : Nat := 18154287110368066544
def w226 : Nat := 17216698429492559872
def w227 : Nat := 361695345157406720
def w228 : Nat := 4919281870686178508
def w229 : Nat := 18422817605466914560
def w230 : Nat := 17723336826295808240
def w231 : Nat := 6076574518398440532
def w232 : Nat := 11719107999768421026
def w233 : Nat := 17578393774649966592
def w234 : Nat := 12297791853048793224
def w235 : Nat := 6148914690950186052
def w236 : Nat := 6148914691152302160
def w237 : Nat := 18446744073709551360
def w238 : Nat := 43690
def w239 : Nat := 17361641481391042800
def w240 : Nat := 13527556026583976072
def w241 : Nat := 16348879061405328098
def w242 : Nat := 17216735958916801058
def w243 : Nat := 15987177248027172096
def w244 : Nat := 18376092776501935876
def w245 : Nat := 1082006320581971716
def w246 : Nat := 18374967151472738116
def w247 : Nat := 18157371240484696304
def w248 : Nat := 18157106326901817344
def w249 : Nat := 14468089757945101050
def w250 : Nat := 14757450449297407742
def w251 : Nat := 18374966859431346170
def w252 : Nat := 361700842715546880
def w253 : Nat := 18374401693258284284
def w254 : Nat := 12587011257156897804
def w255 : Nat := 18229723555229007614
def w256 : Nat := 17361643688751592178
def w257 : Nat := 14754073788958179312
def w258 : Nat := 18442521881198211888
def w259 : Nat := 3689067335470166834
def w260 : Nat := 18446462645977415690
def w261 : Nat := 17215835218375274218
def w262 : Nat := 13527330841448594362
def w263 : Nat := 4294967280
def w264 : Nat := 14757395207428033728
def w265 : Nat := 18446744069415567360
def w266 : Nat := 13889313236450328780
def w267 : Nat := 12297829382472999458
def w268 : Nat := 18443366322448629744
def w269 : Nat := 16927600461289810670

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
  words.flatMap (fun x => hBlock a depth wide mask esc (x <<< depth) 32 (Nat.log2 x+depth))

def q0T : Nat := 13310591802206107832
def q0R : List Nat := [0,1,2]
def q0E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0)]
theorem q0B : baseOK q0T q0R q0E = true := by decide +kernel
def q0Z : List SliceD := []
theorem q0Zok : ∀ a ∈ q0Z, SliceProp true q0R q0T a := sliceEnd
def q0C : List (Nat × List (Nat × Nat × Nat)) := []
def q0t : Tabs := (q0C.map (mkCut true q0Z),[],[[]],[3,4,5,7],[0,1,2,6])
theorem q0tp : TabsP true q0R q0T q0t := mkTabsP (cutsGood q0Zok (by decide +kernel)) (by decide +kernel)
def q0PM : List Nat := [8,16,32,128]
def q0QM : List Nat := [1,2,4,64]
def q0C16 := toC16 q0t.cuts
def q0K16 := toC16 (q0t.kws.map mkKwM)
theorem q0cfg : DagCfg true q0R q0T q0E q0t 0 0 15 4 4 16 4369 65535 q0PM q0QM q0C16 q0K16 := mkDagCfg q0B q0tp (by decide +kernel)
def q0P : List (List Nat) := []
def q0W : Array Nat := #[w0,w2,w3]
def q0d2 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q0l2 : LevelN true q0T 2 q0d2 := levelStep_fast (nl := 0) (nx := []) [] q0cfg (LevelN_nil true q0T 1) rfl rfl (by decide +kernel)
theorem q0L : LowN true q0R q0T 3 := lowSearch q0B q0l2 (by decide +kernel)

def q1T : Nat := 3327647950551526958
def q1R : List Nat := [0,1,2]
def q1E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6)]
theorem q1B : baseOK q1T q1R q1E = true := by decide +kernel
def q1Z : List SliceD := []
theorem q1Zok : ∀ a ∈ q1Z, SliceProp true q1R q1T a := sliceEnd
def q1C : List (Nat × List (Nat × Nat × Nat)) := []
def q1t : Tabs := (q1C.map (mkCut true q1Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem q1tp : TabsP true q1R q1T q1t := mkTabsP (cutsGood q1Zok (by decide +kernel)) (by decide +kernel)
def q1PM : List Nat := [2,4,8,32]
def q1QM : List Nat := [1,16,64,128]
def q1C16 := toC16 q1t.cuts
def q1K16 := toC16 (q1t.kws.map mkKwM)
theorem q1cfg : DagCfg true q1R q1T q1E q1t 0 0 15 4 4 16 4369 65535 q1PM q1QM q1C16 q1K16 := mkDagCfg q1B q1tp (by decide +kernel)
def q1P : List (List Nat) := []
def q1W : Array Nat := #[w0,w2,w3]
def q1d2 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q1l2 : LevelN true q1T 2 q1d2 := levelStep_fast (nl := 0) (nx := []) [] q1cfg (LevelN_nil true q1T 1) rfl rfl (by decide +kernel)
theorem q1L : LowN true q1R q1T 3 := lowSearch q1B q1l2 (by decide +kernel)

def q2T : Nat := 9114861777597660798
def q2R : List Nat := [0,1,2]
def q2E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,3,7)]
theorem q2B : baseOK q2T q2R q2E = true := by decide +kernel
def q2Z : List SliceD := []
theorem q2Zok : ∀ a ∈ q2Z, SliceProp true q2R q2T a := sliceEnd
def q2C : List (Nat × List (Nat × Nat × Nat)) := []
def q2t : Tabs := (q2C.map (mkCut true q2Z),[],[[]],[1,2,3,4,5,6],[0,7])
theorem q2tp : TabsP true q2R q2T q2t := mkTabsP (cutsGood q2Zok (by decide +kernel)) (by decide +kernel)
def q2PM : List Nat := [2,4,8,16,32,64]
def q2QM : List Nat := [1,128]
def q2C16 := toC16 q2t.cuts
def q2K16 := toC16 (q2t.kws.map mkKwM)
theorem q2cfg : DagCfg true q2R q2T q2E q2t 0 0 3 6 2 4 1365 4095 q2PM q2QM q2C16 q2K16 := mkDagCfg q2B q2tp (by decide +kernel)
def q2P : List (List Nat) := [[79,80,81]]
def q2W : Array Nat := #[w0,w2,w3]
def q2d4 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q2l4 : LevelN true q2T 4 q2d4 := levelStep_fast (nl := 0) (nx := []) (decHints q2P 6 [8088588768]) q2cfg (LevelN_nil true q2T 3) rfl rfl (by decide +kernel)
theorem q2L : LowN true q2R q2T 5 := lowSearch q2B q2l4 (by decide +kernel)

def q3T : Nat := 8246779703540740722
def q3R : List Nat := [0,1,2]
def q3E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,4,0)]
theorem q3B : baseOK q3T q3R q3E = true := by decide +kernel
def q3Z : List SliceD := []
theorem q3Zok : ∀ a ∈ q3Z, SliceProp true q3R q3T a := sliceEnd
def q3C : List (Nat × List (Nat × Nat × Nat)) := []
def q3t : Tabs := (q3C.map (mkCut true q3Z),[],[[]],[1,4,5,6],[0,2,3,7])
theorem q3tp : TabsP true q3R q3T q3t := mkTabsP (cutsGood q3Zok (by decide +kernel)) (by decide +kernel)
def q3PM : List Nat := [2,16,32,64]
def q3QM : List Nat := [1,4,8,128]
def q3C16 := toC16 q3t.cuts
def q3K16 := toC16 (q3t.kws.map mkKwM)
theorem q3cfg : DagCfg true q3R q3T q3E q3t 0 0 15 4 4 16 4369 65535 q3PM q3QM q3C16 q3K16 := mkDagCfg q3B q3tp (by decide +kernel)
def q3P : List (List Nat) := []
def q3W : Array Nat := #[w0,w2,w3]
def q3d2 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q3l2 : LevelN true q3T 2 q3d2 := levelStep_fast (nl := 0) (nx := []) [] q3cfg (LevelN_nil true q3T 1) rfl rfl (by decide +kernel)
theorem q3L : LowN true q3R q3T 3 := lowSearch q3B q3l2 (by decide +kernel)

def q4T : Nat := 8250157454801662590
def q4R : List Nat := [0,1,2,3]
def q4E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,3,7),(3,2,10)]
theorem q4B : baseOK q4T q4R q4E = true := by decide +kernel
theorem q4s0 : SliceProp true q4R q4T (52428,3,[0,2,3],true) := mkSlice (w := 2) q4B q0B q0L (by decide +kernel)
theorem q4s1 : SliceProp true q4R q4T (3855,3,[0,1,3],false) := mkSlice (w := 0) q4B q1B q1L (by decide +kernel)
theorem q4s2 : SliceProp true q4R q4T (255,5,[0,1,2],false) := mkSlice (w := 0) q4B q2B q2L (by decide +kernel)
def q4Z : List SliceD := [(52428,3,[0,2,3],true),(3855,3,[0,1,3],false),(255,5,[0,1,2],false)]
theorem q4Zok : ∀ a ∈ q4Z, SliceProp true q4R q4T a := (sliceCons q4s0 (sliceCons q4s1 (sliceCons q4s2 sliceEnd)))
def q4C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(0,0,1)]),(0,[]),(2,[(3,0,1)]),(1,[]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[]),(2,[(2,1,2)])]
def q4t : Tabs := (q4C.map (mkCut true q4Z),[],[[]],[1,2,3,4,5,6,9,12,13,14],[0,7,8,10,11,15])
theorem q4tp : TabsP true q4R q4T q4t := mkTabsP (cutsGood q4Zok (by decide +kernel)) (by decide +kernel)
def q4PM : List Nat := [2,4,8,16,32,64,512,4096,8192,16384]
def q4QM : List Nat := [1,128,256,1024,2048,32768]
def q4C16 := toC16 q4t.cuts
def q4K16 := toC16 (q4t.kws.map mkKwM)
theorem q4cfg : DagCfg true q4R q4T q4E q4t 8 8 63 10 6 64 18300341342965825 1152921504606846975 q4PM q4QM q4C16 q4K16 := mkDagCfg q4B q4tp (by decide +kernel)
def q4P : List (List Nat) := [[6,1,3,0,2,4,5,7]]
def q4W : Array Nat := #[w0,w2,w3,w5]
def q4d5 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q4l5 : LevelN true q4T 5 q4d5 := levelStep_fast (nl := 0) (nx := []) (decHints q4P 16 [103901513005547795,158]) q4cfg (LevelN_nil true q4T 4) rfl rfl (by decide +kernel)
theorem q4L : LowN true q4R q4T 6 := lowSearch q4B q4l5 (by decide +kernel)

def q5T : Nat := 10196305139636145536
def q5R : List Nat := [0,1,2,3]
def q5E : List (Nat × Nat × Nat) := [(0,7,6),(1,7,5),(2,7,3),(3,8,0)]
theorem q5B : baseOK q5T q5R q5E = true := by decide +kernel
theorem q5s0 : SliceProp true q5R q5T (52428,3,[0,2,3],false) := mkSlice (w := 2) q5B q0B q0L (by decide +kernel)
theorem q5s1 : SliceProp true q5R q5T (65280,3,[0,1,2],true) := mkSlice (w := 8) q5B q3B q3L (by decide +kernel)
def q5Z : List SliceD := [(52428,3,[0,2,3],false),(65280,3,[0,1,2],true)]
theorem q5Zok : ∀ a ∈ q5Z, SliceProp true q5R q5T a := (sliceCons q5s0 (sliceCons q5s1 sliceEnd))
def q5C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q5t : Tabs := (q5C.map (mkCut true q5Z),[],[[]],[7,8,10,11,15],[0,1,2,3,4,5,6,9,12,13,14])
theorem q5tp : TabsP true q5R q5T q5t := mkTabsP (cutsGood q5Zok (by decide +kernel)) (by decide +kernel)
def q5PM : List Nat := [128,256,1024,2048,32768]
def q5QM : List Nat := [1,2,4,8,16,32,64,512,4096,8192,16384]
def q5C16 := toC16 q5t.cuts
def q5K16 := toC16 (q5t.kws.map mkKwM)
theorem q5cfg : DagCfg true q5R q5T q5E q5t 2 2 2047 5 11 2048 17600780175361 36028797018963967 q5PM q5QM q5C16 q5K16 := mkDagCfg q5B q5tp (by decide +kernel)
def q5P : List (List Nat) := [[115,0,1,116]]
def q5W : Array Nat := #[w0,w2,w3,w5]
def q5d4 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q5l4 : LevelN true q5T 4 q5d4 := levelStep_fast (nl := 0) (nx := []) [115,0,1,116] q5cfg (LevelN_nil true q5T 3) rfl rfl (by decide +kernel)
theorem q5L : LowN true q5R q5T 5 := lowSearch q5B q5l4 (by decide +kernel)

def q6T : Nat := 2521491316278174462
def q6R : List Nat := [0,1,2,3]
def q6E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,2,10)]
theorem q6B : baseOK q6T q6R q6E = true := by decide +kernel
def q6Z : List SliceD := []
theorem q6Zok : ∀ a ∈ q6Z, SliceProp true q6R q6T a := sliceEnd
def q6C : List (Nat × List (Nat × Nat × Nat)) := []
def q6t : Tabs := (q6C.map (mkCut true q6Z),[],[[]],[1,2,3,4,5,6,7,9,13],[0,8,10,11,12,14,15])
theorem q6tp : TabsP true q6R q6T q6t := mkTabsP (cutsGood q6Zok (by decide +kernel)) (by decide +kernel)
def q6PM : List Nat := [2,4,8,16,32,64,128,512,8192]
def q6QM : List Nat := [1,256,1024,2048,4096,16384,32768]
def q6C16 := toC16 q6t.cuts
def q6K16 := toC16 (q6t.kws.map mkKwM)
theorem q6cfg : DagCfg true q6R q6T q6E q6t 0 0 127 9 7 128 72624976668147841 9223372036854775807 q6PM q6QM q6C16 q6K16 := mkDagCfg q6B q6tp (by decide +kernel)
def q6P : List (List Nat) := []
def q6W : Array Nat := #[w0,w2,w3,w5]
def q6d3 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q6l3 : LevelN true q6T 3 q6d3 := levelStep_fast (nl := 0) (nx := []) [] q6cfg (LevelN_nil true q6T 2) rfl rfl (by decide +kernel)
theorem q6L : LowN true q6R q6T 4 := lowSearch q6B q6l3 (by decide +kernel)

def q7T : Nat := 8646480269416495102
def q7R : List Nat := [0,1,2,3]
def q7E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,3,11)]
theorem q7B : baseOK q7T q7R q7E = true := by decide +kernel
theorem q7s0 : SliceProp true q7R q7T (3855,5,[0,1,3],false) := mkSlice (w := 0) q7B q2B q2L (by decide +kernel)
def q7Z : List SliceD := [(3855,5,[0,1,3],false)]
theorem q7Zok : ∀ a ∈ q7Z, SliceProp true q7R q7T a := (sliceCons q7s0 sliceEnd)
def q7C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def q7t : Tabs := (q7C.map (mkCut true q7Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,12,13,14],[0,11,15])
theorem q7tp : TabsP true q7R q7T q7t := mkTabsP (cutsGood q7Zok (by decide +kernel)) (by decide +kernel)
def q7PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,4096,8192,16384]
def q7QM : List Nat := [1,2048,32768]
def q7C16 := toC16 q7t.cuts
def q7K16 := toC16 (q7t.kws.map mkKwM)
theorem q7cfg : DagCfg true q7R q7T q7E q7t 13 13 7 13 3 8 78536544841 549755813887 q7PM q7QM q7C16 q7K16 := mkDagCfg q7B q7tp (by decide +kernel)
def q7P : List (List Nat) := [[4,0,1,2,3,5,6,7,8,9,10,11,12]]
def q7W : Array Nat := #[w0,w2,w3,w5]
def q7d5 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q7l5 : LevelN true q7T 5 q7d5 := levelStep_fast (nl := 0) (nx := []) (decHints q7P 18 [12195194145272251169,65018635]) q7cfg (LevelN_nil true q7T 4) rfl rfl (by decide +kernel)
theorem q7L : LowN true q7R q7T 6 := lowSearch q7B q7l5 (by decide +kernel)

def q8T : Nat := 8584555774525732862
def q8R : List Nat := [0,1,2,3,4]
def q8E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,3,11),(4,2,18)]
theorem q8B : baseOK q8T q8R q8E = true := by decide +kernel
theorem q8s0 : SliceProp true q8R q8T (202116108,3,[0,3,4],true) := mkSlice (w := 2) q8B q0B q0L (by decide +kernel)
theorem q8s1 : SliceProp true q8R q8T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) q8B q4B q4L (by decide +kernel)
theorem q8s2 : SliceProp true q8R q8T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) q8B q6B q6L (by decide +kernel)
theorem q8s3 : SliceProp true q8R q8T (65535,6,[0,1,2,3],false) := mkSlice (w := 0) q8B q7B q7L (by decide +kernel)
def q8Z : List SliceD := [(202116108,3,[0,3,4],true),(252645135,6,[0,1,3,4],false),(16711935,4,[0,1,2,4],false),(65535,6,[0,1,2,3],false)]
theorem q8Zok : ∀ a ∈ q8Z, SliceProp true q8R q8T a := (sliceCons q8s0 (sliceCons q8s1 (sliceCons q8s2 (sliceCons q8s3 sliceEnd))))
def q8C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(0,0,1)]),(0,[]),(1,[(3,0,1)]),(1,[]),(2,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(3,[]),(1,[(2,1,2)])]
def q8t : Tabs := (q8C.map (mkCut true q8Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,12,13,14,17,21,24,25,26,28,29,30],[0,11,15,16,18,19,20,22,23,27,31])
theorem q8tp : TabsP true q8R q8T q8t := mkTabsP (cutsGood q8Zok (by decide +kernel)) (by decide +kernel)
def q8PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,4096,8192,16384,131072,2097152,16777216,33554432,67108864,268435456,536870912,1073741824]
def q8QM : List Nat := [1,2048,32768,65536,262144,524288,1048576,4194304,8388608,134217728,2147483648]
def q8C16 := toC16 q8t.cuts
def q8K16 := toC16 (q8t.kws.map mkKwM)
theorem q8cfg : DagCfg true q8R q8T q8E q8t 9 9 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) q8PM q8QM q8C16 q8K16 := mkDagCfg q8B q8tp (by decide +kernel)
def q8P : List (List Nat) := [[3,7,1,4,0,2,5,6,8]]
def q8W : Array Nat := #[w0,w2,w3,w5,w1]
def q8h6 : Array Nat := #[1559,8249,586,2123,3631]
def q8d6 : List (List Nat) := [[w0,w2,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q8l6 : LevelN true q8T 6 q8d6 := levelStep_fast (nl := 0) (nx := []) (decHints q8P 25 [135450362911019556,279678382784389950]) q8cfg (LevelN_nil true q8T 5) rfl rfl (by decide +kernel)
theorem q8L : LowN true q8R q8T 7 := lowSearch q8B q8l6 (by decide +kernel)

def q9T : Nat := 7378697629483820646
def q9R : List Nat := [0,1]
def q9E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3)]
theorem q9B : baseOK q9T q9R q9E = true := by decide +kernel
def q9Z : List SliceD := []
theorem q9Zok : ∀ a ∈ q9Z, SliceProp true q9R q9T a := sliceEnd
def q9C : List (Nat × List (Nat × Nat × Nat)) := []
def q9t : Tabs := (q9C.map (mkCut true q9Z),[],[[]],[1,2],[0,3])
theorem q9tp : TabsP true q9R q9T q9t := mkTabsP (cutsGood q9Zok (by decide +kernel)) (by decide +kernel)
def q9PM : List Nat := [2,4]
def q9QM : List Nat := [1,8]
def q9C16 := toC16 q9t.cuts
def q9K16 := toC16 (q9t.kws.map mkKwM)
theorem q9cfg : DagCfg true q9R q9T q9E q9t 0 0 3 2 2 4 5 15 q9PM q9QM q9C16 q9K16 := mkDagCfg q9B q9tp (by decide +kernel)
def q9P : List (List Nat) := []
def q9W : Array Nat := #[w0,w2]
def q9d2 : List (List Nat) := [[w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q9l2 : LevelN true q9T 2 q9d2 := levelStep_fast (nl := 0) (nx := []) [] q9cfg (LevelN_nil true q9T 1) rfl rfl (by decide +kernel)
theorem q9L : LowN true q9R q9T 3 := lowSearch q9B q9l2 (by decide +kernel)

def q10T : Nat := 5063812098665367110
def q10R : List Nat := [0,1,2]
def q10E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,1,5)]
theorem q10B : baseOK q10T q10R q10E = true := by decide +kernel
theorem q10s0 : SliceProp true q10R q10T (15,3,[0,1],false) := mkSlice (w := 0) q10B q9B q9L (by decide +kernel)
def q10Z : List SliceD := [(15,3,[0,1],false)]
theorem q10Zok : ∀ a ∈ q10Z, SliceProp true q10R q10T a := (sliceCons q10s0 sliceEnd)
def q10C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q10t : Tabs := (q10C.map (mkCut true q10Z),[],[[]],[1,2,6],[0,3,4,5,7])
theorem q10tp : TabsP true q10R q10T q10t := mkTabsP (cutsGood q10Zok (by decide +kernel)) (by decide +kernel)
def q10PM : List Nat := [2,4,64]
def q10QM : List Nat := [1,8,16,32,128]
def q10C16 := toC16 q10t.cuts
def q10K16 := toC16 (q10t.kws.map mkKwM)
theorem q10cfg : DagCfg true q10R q10T q10E q10t 1 1 31 3 5 32 1057 32767 q10PM q10QM q10C16 q10K16 := mkDagCfg q10B q10tp (by decide +kernel)
def q10P : List (List Nat) := [[0]]
def q10W : Array Nat := #[w0,w2,w3]
def q10d3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q10l3 : LevelN true q10T 3 q10d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q10cfg (LevelN_nil true q10T 2) rfl rfl (by decide +kernel)
theorem q10L : LowN true q10R q10T 4 := lowSearch q10B q10l3 (by decide +kernel)

def q11T : Nat := 6799976246779207262
def q11R : List Nat := [0,1,2]
def q11E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5)]
theorem q11B : baseOK q11T q11R q11E = true := by decide +kernel
theorem q11s0 : SliceProp true q11R q11T (51,3,[0,2],false) := mkSlice (w := 0) q11B q9B q9L (by decide +kernel)
def q11Z : List SliceD := [(51,3,[0,2],false)]
theorem q11Zok : ∀ a ∈ q11Z, SliceProp true q11R q11T a := (sliceCons q11s0 sliceEnd)
def q11C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q11t : Tabs := (q11C.map (mkCut true q11Z),[],[[]],[1,2,3,4,6],[0,5,7])
theorem q11tp : TabsP true q11R q11T q11t := mkTabsP (cutsGood q11Zok (by decide +kernel)) (by decide +kernel)
def q11PM : List Nat := [2,4,8,16,64]
def q11QM : List Nat := [1,32,128]
def q11C16 := toC16 q11t.cuts
def q11K16 := toC16 (q11t.kws.map mkKwM)
theorem q11cfg : DagCfg true q11R q11T q11E q11t 1 1 7 5 3 8 4681 32767 q11PM q11QM q11C16 q11K16 := mkDagCfg q11B q11tp (by decide +kernel)
def q11P : List (List Nat) := [[0]]
def q11W : Array Nat := #[w0,w2,w3]
def q11d3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q11l3 : LevelN true q11T 3 q11d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q11cfg (LevelN_nil true q11T 2) rfl rfl (by decide +kernel)
theorem q11L : LowN true q11R q11T 4 := lowSearch q11B q11l3 (by decide +kernel)

def q12T : Nat := 5791154536850542686
def q12R : List Nat := [0,1,2,3]
def q12E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5),(3,1,9)]
theorem q12B : baseOK q12T q12R q12E = true := by decide +kernel
theorem q12s0 : SliceProp true q12R q12T (13107,4,[0,2,3],false) := mkSlice (w := 0) q12B q10B q10L (by decide +kernel)
theorem q12s1 : SliceProp true q12R q12T (255,4,[0,1,2],false) := mkSlice (w := 0) q12B q11B q11L (by decide +kernel)
def q12Z : List SliceD := [(13107,4,[0,2,3],false),(255,4,[0,1,2],false)]
theorem q12Zok : ∀ a ∈ q12Z, SliceProp true q12R q12T a := (sliceCons q12s0 (sliceCons q12s1 sliceEnd))
def q12C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q12t : Tabs := (q12C.map (mkCut true q12Z),[],[[]],[1,2,3,4,6,12,14],[0,5,7,8,9,10,11,13,15])
theorem q12tp : TabsP true q12R q12T q12t := mkTabsP (cutsGood q12Zok (by decide +kernel)) (by decide +kernel)
def q12PM : List Nat := [2,4,8,16,64,4096,16384]
def q12QM : List Nat := [1,32,128,256,512,1024,2048,8192,32768]
def q12C16 := toC16 q12t.cuts
def q12K16 := toC16 (q12t.kws.map mkKwM)
theorem q12cfg : DagCfg true q12R q12T q12E q12t 2 2 511 7 9 512 18049651735527937 9223372036854775807 q12PM q12QM q12C16 q12K16 := mkDagCfg q12B q12tp (by decide +kernel)
def q12P : List (List Nat) := [[0,1]]
def q12W : Array Nat := #[w0,w2,w3,w5]
def q12d4 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q12l4 : LevelN true q12T 4 q12d4 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0,0,0,1,1] q12cfg (LevelN_nil true q12T 3) rfl rfl (by decide +kernel)
theorem q12L : LowN true q12R q12T 5 := lowSearch q12B q12l4 (by decide +kernel)

def q13T : Nat := 6196484688161166846
def q13R : List Nat := [0,1,2,3]
def q13E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,1,9)]
theorem q13B : baseOK q13T q13R q13E = true := by decide +kernel
theorem q13s0 : SliceProp true q13R q13T (13107,4,[0,2,3],false) := mkSlice (w := 0) q13B q11B q11L (by decide +kernel)
theorem q13s1 : SliceProp true q13R q13T (3855,4,[0,1,3],false) := mkSlice (w := 0) q13B q11B q11L (by decide +kernel)
def q13Z : List SliceD := [(13107,4,[0,2,3],false),(3855,4,[0,1,3],false)]
theorem q13Zok : ∀ a ∈ q13Z, SliceProp true q13R q13T a := (sliceCons q13s0 (sliceCons q13s1 sliceEnd))
def q13C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q13t : Tabs := (q13C.map (mkCut true q13Z),[],[[]],[1,2,3,4,5,6,7,8,10,12,14],[0,9,11,13,15])
theorem q13tp : TabsP true q13R q13T q13t := mkTabsP (cutsGood q13Zok (by decide +kernel)) (by decide +kernel)
def q13PM : List Nat := [2,4,8,16,32,64,128,256,1024,4096,16384]
def q13QM : List Nat := [1,512,2048,8192,32768]
def q13C16 := toC16 q13t.cuts
def q13K16 := toC16 (q13t.kws.map mkKwM)
theorem q13cfg : DagCfg true q13R q13T q13E q13t 2 2 31 11 5 32 1162219258676257 36028797018963967 q13PM q13QM q13C16 q13K16 := mkDagCfg q13B q13tp (by decide +kernel)
def q13P : List (List Nat) := [[0,1]]
def q13W : Array Nat := #[w0,w2,w3,w5]
def q13d4 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q13l4 : LevelN true q13T 4 q13d4 := levelStep_fast (nl := 0) (nx := []) [0,0,1,1,0,0,0,0,0,0,0,1,1] q13cfg (LevelN_nil true q13T 3) rfl rfl (by decide +kernel)
theorem q13L : LowN true q13R q13T 5 := lowSearch q13B q13l4 (by decide +kernel)

def q14T : Nat := 6124990044060014078
def q14R : List Nat := [0,1,2,3,4]
def q14E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,1,9),(4,1,17)]
theorem q14B : baseOK q14T q14R q14E = true := by decide +kernel
theorem q14s0 : SliceProp true q14R q14T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) q14B q12B q12L (by decide +kernel)
theorem q14s1 : SliceProp true q14R q14T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) q14B q12B q12L (by decide +kernel)
theorem q14s2 : SliceProp true q14R q14T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q14B q13B q13L (by decide +kernel)
def q14Z : List SliceD := [(858993459,5,[0,2,3,4],false),(252645135,5,[0,1,3,4],false),(65535,5,[0,1,2,3],false)]
theorem q14Zok : ∀ a ∈ q14Z, SliceProp true q14R q14T a := (sliceCons q14s0 (sliceCons q14s1 (sliceCons q14s2 sliceEnd)))
def q14C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def q14t : Tabs := (q14C.map (mkCut true q14Z),[],[[]],[1,2,3,4,5,6,7,8,10,12,14,24,26,28,30],[0,9,11,13,15,16,17,18,19,20,21,22,23,25,27,29,31])
theorem q14tp : TabsP true q14R q14T q14t := mkTabsP (cutsGood q14Zok (by decide +kernel)) (by decide +kernel)
def q14PM : List Nat := [2,4,8,16,32,64,128,256,1024,4096,16384,16777216,67108864,268435456,1073741824]
def q14QM : List Nat := [1,512,2048,8192,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def q14C16 := toC16 q14t.cuts
def q14K16 := toC16 (q14t.kws.map mkKwM)
theorem q14cfg : DagCfg true q14R q14T q14E q14t 3 3 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) q14PM q14QM q14C16 q14K16 := mkDagCfg q14B q14tp (by decide +kernel)
def q14P : List (List Nat) := [[0,1,2]]
def q14W : Array Nat := #[w0,w2,w3,w5,w1]
def q14d5 : List (List Nat) := [[w0,w2,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q14l5 : LevelN true q14T 5 q14d5 := levelStep_fast (nl := 0) (nx := []) (decHints q14P 9 [37512628146446]) q14cfg (LevelN_nil true q14T 4) rfl rfl (by decide +kernel)
theorem q14L : LowN true q14R q14T 6 := lowSearch q14B q14l5 (by decide +kernel)

def q15T : Nat := 17068903038525172960
def q15R : List Nat := [0,1,2,3]
def q15E : List (Nat × Nat × Nat) := [(0,5,4),(1,6,4),(2,5,1),(3,10,2)]
theorem q15B : baseOK q15T q15R q15E = true := by decide +kernel
def q15Z : List SliceD := []
theorem q15Zok : ∀ a ∈ q15Z, SliceProp true q15R q15T a := sliceEnd
def q15C : List (Nat × List (Nat × Nat × Nat)) := []
def q15t : Tabs := (q15C.map (mkCut true q15Z),[],[[]],[5,6,7,10,11,13,14,15],[0,1,2,3,4,8,9,12])
theorem q15tp : TabsP true q15R q15T q15t := mkTabsP (cutsGood q15Zok (by decide +kernel)) (by decide +kernel)
def q15PM : List Nat := [32,64,128,1024,2048,8192,16384,32768]
def q15QM : List Nat := [1,2,4,8,16,256,512,4096]
def q15C16 := toC16 q15t.cuts
def q15K16 := toC16 (q15t.kws.map mkKwM)
theorem q15cfg : DagCfg true q15R q15T q15E q15t 0 0 255 8 8 256 72340172838076673 18446744073709551615 q15PM q15QM q15C16 q15K16 := mkDagCfg q15B q15tp (by decide +kernel)
def q15P : List (List Nat) := []
def q15W : Array Nat := #[w0,w2,w3,w5]
def q15d3 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q15l3 : LevelN true q15T 3 q15d3 := levelStep_fast (nl := 0) (nx := []) [] q15cfg (LevelN_nil true q15T 2) rfl rfl (by decide +kernel)
theorem q15L : LowN true q15R q15T 4 := lowSearch q15B q15l3 (by decide +kernel)

def q16T : Nat := 17216397163306479104
def q16R : List Nat := [0,1,2,3,4]
def q16E : List (Nat × Nat × Nat) := [(0,9,8),(1,10,8),(2,21,17),(3,9,1),(4,18,2)]
theorem q16B : baseOK q16T q16R q16E = true := by decide +kernel
def q16Z : List SliceD := []
theorem q16Zok : ∀ a ∈ q16Z, SliceProp true q16R q16T a := sliceEnd
def q16C : List (Nat × List (Nat × Nat × Nat)) := []
def q16t : Tabs := (q16C.map (mkCut true q16Z),[],[[]],[9,10,11,13,14,15,18,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,5,6,7,8,12,16,17,20,24,28])
theorem q16tp : TabsP true q16R q16T q16t := mkTabsP (cutsGood q16Zok (by decide +kernel)) (by decide +kernel)
def q16PM : List Nat := [512,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def q16QM : List Nat := [1,2,4,8,16,32,64,128,256,4096,65536,131072,1048576,16777216,268435456]
def q16C16 := toC16 q16t.cuts
def q16K16 := toC16 (q16t.kws.map mkKwM)
theorem q16cfg : DagCfg true q16R q16T q16E q16t 0 0 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) q16PM q16QM q16C16 q16K16 := mkDagCfg q16B q16tp (by decide +kernel)
def q16P : List (List Nat) := []
def q16W : Array Nat := #[w0,w2,w3,w5,w1]
def q16d4 : List (List Nat) := [[w0,w2,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q16l4 : LevelN true q16T 4 q16d4 := levelStep_fast (nl := 0) (nx := []) [] q16cfg (LevelN_nil true q16T 3) rfl rfl (by decide +kernel)
theorem q16L : LowN true q16R q16T 5 := lowSearch q16B q16l4 (by decide +kernel)

def q17T : Nat := 6655295901103053916
def q17R : List Nat := [0,1,2]
def q17E : List (Nat × Nat × Nat) := [(0,4,5),(1,2,0),(2,3,7)]
theorem q17B : baseOK q17T q17R q17E = true := by decide +kernel
def q17Z : List SliceD := []
theorem q17Zok : ∀ a ∈ q17Z, SliceProp true q17R q17T a := sliceEnd
def q17C : List (Nat × List (Nat × Nat × Nat)) := []
def q17t : Tabs := (q17C.map (mkCut true q17Z),[],[[]],[2,3,4,6],[0,1,5,7])
theorem q17tp : TabsP true q17R q17T q17t := mkTabsP (cutsGood q17Zok (by decide +kernel)) (by decide +kernel)
def q17PM : List Nat := [4,8,16,64]
def q17QM : List Nat := [1,2,32,128]
def q17C16 := toC16 q17t.cuts
def q17K16 := toC16 (q17t.kws.map mkKwM)
theorem q17cfg : DagCfg true q17R q17T q17E q17t 0 0 15 4 4 16 4369 65535 q17PM q17QM q17C16 q17K16 := mkDagCfg q17B q17tp (by decide +kernel)
def q17P : List (List Nat) := []
def q17W : Array Nat := #[w0,w2,w3]
def q17d2 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q17l2 : LevelN true q17T 2 q17d2 := levelStep_fast (nl := 0) (nx := []) [] q17cfg (LevelN_nil true q17T 1) rfl rfl (by decide +kernel)
theorem q17L : LowN true q17R q17T 3 := lowSearch q17B q17l2 (by decide +kernel)

def q18T : Nat := 12367073283321932704
def q18R : List Nat := [0,1,2,3]
def q18E : List (Nat × Nat × Nat) := [(0,5,4),(1,8,10),(2,5,1),(3,8,0)]
theorem q18B : baseOK q18T q18R q18E = true := by decide +kernel
def q18Z : List SliceD := []
theorem q18Zok : ∀ a ∈ q18Z, SliceProp true q18R q18T a := sliceEnd
def q18C : List (Nat × List (Nat × Nat × Nat)) := []
def q18t : Tabs := (q18C.map (mkCut true q18Z),[],[[]],[5,7,8,9,11,13,15],[0,1,2,3,4,6,10,12,14])
theorem q18tp : TabsP true q18R q18T q18t := mkTabsP (cutsGood q18Zok (by decide +kernel)) (by decide +kernel)
def q18PM : List Nat := [32,128,256,512,2048,8192,32768]
def q18QM : List Nat := [1,2,4,8,16,64,1024,4096,16384]
def q18C16 := toC16 q18t.cuts
def q18K16 := toC16 (q18t.kws.map mkKwM)
theorem q18cfg : DagCfg true q18R q18T q18E q18t 0 0 511 7 9 512 18049651735527937 9223372036854775807 q18PM q18QM q18C16 q18K16 := mkDagCfg q18B q18tp (by decide +kernel)
def q18P : List (List Nat) := []
def q18W : Array Nat := #[w0,w2,w3,w5]
def q18d3 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q18l3 : LevelN true q18T 3 q18d3 := levelStep_fast (nl := 0) (nx := []) [] q18cfg (LevelN_nil true q18T 2) rfl rfl (by decide +kernel)
theorem q18L : LowN true q18R q18T 4 := lowSearch q18B q18l3 (by decide +kernel)

def q19T : Nat := 5547956446064168190
def q19R : List Nat := [0,1,2,3]
def q19E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,1,9)]
theorem q19B : baseOK q19T q19R q19E = true := by decide +kernel
def q19Z : List SliceD := []
theorem q19Zok : ∀ a ∈ q19Z, SliceProp true q19R q19T a := sliceEnd
def q19C : List (Nat × List (Nat × Nat × Nat)) := []
def q19t : Tabs := (q19C.map (mkCut true q19Z),[],[[]],[1,2,3,4,5,6,7,10,11,14],[0,8,9,12,13,15])
theorem q19tp : TabsP true q19R q19T q19t := mkTabsP (cutsGood q19Zok (by decide +kernel)) (by decide +kernel)
def q19PM : List Nat := [2,4,8,16,32,64,128,1024,2048,16384]
def q19QM : List Nat := [1,256,512,4096,8192,32768]
def q19C16 := toC16 q19t.cuts
def q19K16 := toC16 (q19t.kws.map mkKwM)
theorem q19cfg : DagCfg true q19R q19T q19E q19t 0 0 63 10 6 64 18300341342965825 1152921504606846975 q19PM q19QM q19C16 q19K16 := mkDagCfg q19B q19tp (by decide +kernel)
def q19P : List (List Nat) := []
def q19W : Array Nat := #[w0,w2,w3,w5]
def q19d4 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q19l4 : LevelN true q19T 4 q19d4 := levelStep_fast (nl := 0) (nx := []) [] q19cfg (LevelN_nil true q19T 3) rfl rfl (by decide +kernel)
theorem q19L : LowN true q19R q19T 5 := lowSearch q19B q19l4 (by decide +kernel)

def q20T : Nat := 6146381377790825804
def q20R : List Nat := [0,1,2,3]
def q20E : List (Nat × Nat × Nat) := [(0,6,7),(1,2,0),(2,3,7),(3,3,11)]
theorem q20B : baseOK q20T q20R q20E = true := by decide +kernel
def q20Z : List SliceD := []
theorem q20Zok : ∀ a ∈ q20Z, SliceProp true q20R q20T a := sliceEnd
def q20C : List (Nat × List (Nat × Nat × Nat)) := []
def q20t : Tabs := (q20C.map (mkCut true q20Z),[],[[]],[2,3,6,8,10,12,14],[0,1,4,5,7,9,11,13,15])
theorem q20tp : TabsP true q20R q20T q20t := mkTabsP (cutsGood q20Zok (by decide +kernel)) (by decide +kernel)
def q20PM : List Nat := [4,8,64,256,1024,4096,16384]
def q20QM : List Nat := [1,2,16,32,128,512,2048,8192,32768]
def q20C16 := toC16 q20t.cuts
def q20K16 := toC16 (q20t.kws.map mkKwM)
theorem q20cfg : DagCfg true q20R q20T q20E q20t 0 0 511 7 9 512 18049651735527937 9223372036854775807 q20PM q20QM q20C16 q20K16 := mkDagCfg q20B q20tp (by decide +kernel)
def q20P : List (List Nat) := []
def q20W : Array Nat := #[w0,w2,w3,w5]
def q20d3 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q20l3 : LevelN true q20T 3 q20d3 := levelStep_fast (nl := 0) (nx := []) [] q20cfg (LevelN_nil true q20T 2) rfl rfl (by decide +kernel)
theorem q20L : LowN true q20R q20T 4 := lowSearch q20B q20l3 (by decide +kernel)

def q21T : Nat := 6655858859646540894
def q21R : List Nat := [0,1,2,3]
def q21E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5),(3,1,9)]
theorem q21B : baseOK q21T q21R q21E = true := by decide +kernel
theorem q21s0 : SliceProp true q21R q21T (13107,4,[0,2,3],false) := mkSlice (w := 0) q21B q10B q10L (by decide +kernel)
theorem q21s1 : SliceProp true q21R q21T (255,4,[0,1,2],false) := mkSlice (w := 0) q21B q11B q11L (by decide +kernel)
def q21Z : List SliceD := [(13107,4,[0,2,3],false),(255,4,[0,1,2],false)]
theorem q21Zok : ∀ a ∈ q21Z, SliceProp true q21R q21T a := (sliceCons q21s0 (sliceCons q21s1 sliceEnd))
def q21C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def q21t : Tabs := (q21C.map (mkCut true q21Z),[],[[]],[1,2,3,4,6,10,11,12,14],[0,5,7,8,9,13,15])
theorem q21tp : TabsP true q21R q21T q21t := mkTabsP (cutsGood q21Zok (by decide +kernel)) (by decide +kernel)
def q21PM : List Nat := [2,4,8,16,64,1024,2048,4096,16384]
def q21QM : List Nat := [1,32,128,256,512,8192,32768]
def q21C16 := toC16 q21t.cuts
def q21K16 := toC16 (q21t.kws.map mkKwM)
theorem q21cfg : DagCfg true q21R q21T q21E q21t 2 2 127 9 7 128 72624976668147841 9223372036854775807 q21PM q21QM q21C16 q21K16 := mkDagCfg q21B q21tp (by decide +kernel)
def q21P : List (List Nat) := [[0,1]]
def q21W : Array Nat := #[w0,w2,w3,w5]
def q21d4 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q21l4 : LevelN true q21T 4 q21d4 := levelStep_fast (nl := 0) (nx := []) [0,0,1,1,1,1,0,0] q21cfg (LevelN_nil true q21T 3) rfl rfl (by decide +kernel)
theorem q21L : LowN true q21R q21T 5 := lowSearch q21B q21l4 (by decide +kernel)

def q22T : Nat := 6146382142295004670
def q22R : List Nat := [0,1,2,3,4]
def q22E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,1,9),(4,1,17)]
theorem q22B : baseOK q22T q22R q22E = true := by decide +kernel
theorem q22s0 : SliceProp true q22R q22T (771,3,[0,3],false) := mkSlice (w := 0) q22B q9B q9L (by decide +kernel)
theorem q22s1 : SliceProp true q22R q22T (50529027,4,[0,3,4],false) := mkSlice (w := 0) q22B q10B q10L (by decide +kernel)
theorem q22s2 : SliceProp true q22R q22T (808464432,3,[0,3,4],true) := mkSlice (w := 4) q22B q0B q0L (by decide +kernel)
theorem q22s3 : SliceProp true q22R q22T (13107,4,[0,2,3],false) := mkSlice (w := 0) q22B q11B q11L (by decide +kernel)
theorem q22s4 : SliceProp true q22R q22T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) q22B q12B q12L (by decide +kernel)
theorem q22s5 : SliceProp true q22R q22T (3855,4,[0,1,3],false) := mkSlice (w := 0) q22B q11B q11L (by decide +kernel)
theorem q22s6 : SliceProp true q22R q22T (252641280,3,[0,1,3],false) := mkSlice (w := 16) q22B q17B q17L (by decide +kernel)
theorem q22s7 : SliceProp true q22R q22T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) q22B q21B q21L (by decide +kernel)
theorem q22s8 : SliceProp true q22R q22T (4042322160,4,[0,1,3,4],true) := mkSlice (w := 4) q22B q18B q18L (by decide +kernel)
theorem q22s9 : SliceProp true q22R q22T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) q22B q19B q19L (by decide +kernel)
theorem q22s10 : SliceProp true q22R q22T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q22B q13B q13L (by decide +kernel)
theorem q22s11 : SliceProp true q22R q22T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) q22B q20B q20L (by decide +kernel)
def q22Z : List SliceD := [(771,3,[0,3],false),(50529027,4,[0,3,4],false),(808464432,3,[0,3,4],true),(13107,4,[0,2,3],false),(858993459,5,[0,2,3,4],false),(3855,4,[0,1,3],false),(252641280,3,[0,1,3],false),(252645135,5,[0,1,3,4],false),(4042322160,4,[0,1,3,4],true),(16711935,5,[0,1,2,4],false),(65535,5,[0,1,2,3],false),(4294901760,4,[0,1,2,3],false)]
theorem q22Zok : ∀ a ∈ q22Z, SliceProp true q22R q22T a := (sliceCons q22s0 (sliceCons q22s1 (sliceCons q22s2 (sliceCons q22s3 (sliceCons q22s4 (sliceCons q22s5 (sliceCons q22s6 (sliceCons q22s7 (sliceCons q22s8 (sliceCons q22s9 (sliceCons q22s10 (sliceCons q22s11 sliceEnd))))))))))))
def q22C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(7,[]),(9,[]),(10,[]),(1,[]),(3,[]),(5,[]),(8,[]),(11,[]),(0,[]),(2,[]),(6,[])]
def q22t : Tabs := (q22C.map (mkCut true q22Z),[],[[]],[1,2,3,4,5,6,7,8,10,12,14,18,19,22,24,26,28,30],[0,9,11,13,15,16,17,20,21,23,25,27,29,31])
theorem q22tp : TabsP true q22R q22T q22t := mkTabsP (cutsGood q22Zok (by decide +kernel)) (by decide +kernel)
def q22PM : List Nat := [2,4,8,16,32,64,128,256,1024,4096,16384,262144,524288,4194304,16777216,67108864,268435456,1073741824]
def q22QM : List Nat := [1,512,2048,8192,32768,65536,131072,1048576,2097152,8388608,33554432,134217728,536870912,2147483648]
def q22C16 := toC16 q22t.cuts
def q22K16 := toC16 (q22t.kws.map mkKwM)
theorem q22cfg : DagCfg true q22R q22T q22E q22t 12 12 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) q22PM q22QM q22C16 q22K16 := mkDagCfg q22B q22tp (by decide +kernel)
def q22P : List (List Nat) := [[2,1,0,3,4,5,6,42,7,8,44,9,30,36,13,73],[76,12,14,17,18,15,16,19,20,116,11,21,22,23,24,25],[26,27,28,136,115,10,67,70,38,131]]
def q22W : Array Nat := #[w0,w5,w3,w1,w2,w35,w9,w41,47851476196393130,w7,w8,w91,w27,w11,w24,w110,w19,w50,w142,w143,71776119077928960,w23,18377781652132396810,w96,w101,w172]
def q22d4 : List (List Nat) := maskRows q22W [0,2,5] [2631,2831,29803]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q22l4 : LevelN true q22T 4 q22d4 := levelStep_fast (nl := 0) (nx := []) [] q22cfg (LevelN_nil true q22T 3) rfl rfl (by decide +kernel)
def q22x4 := toC16 q22d4
theorem q22n4 : 3 = q22d4.length := rfl
def q22h5 : Array Nat := #[65547,9244,1565,2078,1823]
def q22d5 : List (List Nat) := maskRows q22W [0,1,3,2,4] [727,6255,415,443,767,7119,7981,783,823]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q22l5 : LevelN true q22T 5 q22d5 := levelStep_fast (nl := 3) (nx := q22x4) (decHints q22P 56 [53419277579105468,13153211774508709227,6869796893656727,6455077796399819554,7251779128107]) q22cfg q22l4 q22n4 rfl (by decide +kernel)
def q22x5 := toC16 q22d5
theorem q22n5 : 9 = q22d5.length := rfl
def q22h6 : Array Nat := #[1585,51,565,21574,3143,1067,131133,2638,2127]
def q22d6 : List (List Nat) := maskRows q22W [0,1,4,2,3] [479,511,255,287,543,319,575,607,223,219,635,351,343,663,383,367,687]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q22l6 : LevelN true q22T 6 q22d6 := levelStep_fast (nl := 9) (nx := q22x5) (decHints q22P 483 [1522905263372389134,2712419685306401092,8075310834356659378,5127104406895276123,4878564033891406170,9670178908445677697,12688931816294988470,5238039413269082251,8246704475275400728,16205703769325824,4148667483565700530,16398507707952726128,258418314330842480,2474107154013435657,3715635723507709585,8584870475305677625,3324822176363034370,154270346275790880,11177376321221383472,12978041382017244784,12805209289015954241,5899748780169224785,13945418099454107678,1451320169729738888,7363386585121820718,8569093259404801859,1603480119383679079,16215176793192390670,2180833065673170497,6138414647756796896,438559343328437539,7684929478873592606,6043941799370269152,16357350276675410777,2184773715347440394,2528]) q22cfg q22l5 q22n5 rfl (by decide +kernel)
def q22x6 := toC16 q22d6
theorem q22n6 : 17 = q22d6.length := rfl
def q22h7 : Array Nat := #[8203,796,541,286,31]
def q22d7 : List (List Nat) := [[w0,w2,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q22l7 : LevelN true q22T 7 q22d7 := levelStep_fast (nl := 17) (nx := q22x6) (hExpand q22h7 3 5 8 32 [0x3cc37e38fd5046c4939c4fba8af5af17c,0x397633370da569bb1c]) q22cfg q22l6 q22n6 rfl (by decide +kernel)
theorem q22L : LowN true q22R q22T 8 := lowSearch q22B q22l7 (by decide +kernel)

def q23T : Nat := 17285079119224172512
def q23R : List Nat := [0,1,2,3]
def q23E : List (Nat × Nat × Nat) := [(0,5,4),(1,6,4),(2,5,1),(3,8,0)]
theorem q23B : baseOK q23T q23R q23E = true := by decide +kernel
theorem q23s0 : SliceProp true q23R q23T (21845,3,[1,2,3],false) := mkSlice (w := 0) q23B q0B q0L (by decide +kernel)
def q23Z : List SliceD := [(21845,3,[1,2,3],false)]
theorem q23Zok : ∀ a ∈ q23Z, SliceProp true q23R q23T a := (sliceCons q23s0 sliceEnd)
def q23C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q23t : Tabs := (q23C.map (mkCut true q23Z),[],[[]],[5,6,7,8,9,10,11,13,14,15],[0,1,2,3,4,12])
theorem q23tp : TabsP true q23R q23T q23t := mkTabsP (cutsGood q23Zok (by decide +kernel)) (by decide +kernel)
def q23PM : List Nat := [32,64,128,256,512,1024,2048,8192,16384,32768]
def q23QM : List Nat := [1,2,4,8,16,4096]
def q23C16 := toC16 q23t.cuts
def q23K16 := toC16 (q23t.kws.map mkKwM)
theorem q23cfg : DagCfg true q23R q23T q23E q23t 1 1 63 10 6 64 18300341342965825 1152921504606846975 q23PM q23QM q23C16 q23K16 := mkDagCfg q23B q23tp (by decide +kernel)
def q23P : List (List Nat) := [[0]]
def q23W : Array Nat := #[w0,w2,w3,w5]
def q23d3 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q23l3 : LevelN true q23T 3 q23d3 := levelStep_fast (nl := 0) (nx := []) [0] q23cfg (LevelN_nil true q23T 2) rfl rfl (by decide +kernel)
theorem q23L : LowN true q23R q23T 4 := lowSearch q23B q23l3 (by decide +kernel)

def q24T : Nat := 1584728299915843070
def q24R : List Nat := [0,1,2,3]
def q24E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,1,9)]
theorem q24B : baseOK q24T q24R q24E = true := by decide +kernel
theorem q24s0 : SliceProp true q24R q24T (21845,5,[1,2,3],false) := mkSlice (w := 0) q24B q2B q2L (by decide +kernel)
theorem q24s1 : SliceProp true q24R q24T (771,3,[0,3],false) := mkSlice (w := 0) q24B q9B q9L (by decide +kernel)
theorem q24s2 : SliceProp true q24R q24T (13107,4,[0,2,3],false) := mkSlice (w := 0) q24B q11B q11L (by decide +kernel)
def q24Z : List SliceD := [(21845,5,[1,2,3],false),(771,3,[0,3],false),(13107,4,[0,2,3],false)]
theorem q24Zok : ∀ a ∈ q24Z, SliceProp true q24R q24T a := (sliceCons q24s0 (sliceCons q24s1 (sliceCons q24s2 sliceEnd)))
def q24C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(3,0,2),(1,3,1)]),(0,[(3,1,2),(1,3,0)])]
def q24t : Tabs := (q24C.map (mkCut true q24Z),[],[[]],[1,2,3,4,5,6,7,8,10,12],[0,9,11,13,14,15])
theorem q24tp : TabsP true q24R q24T q24t := mkTabsP (cutsGood q24Zok (by decide +kernel)) (by decide +kernel)
def q24PM : List Nat := [2,4,8,16,32,64,128,256,1024,4096]
def q24QM : List Nat := [1,512,2048,8192,16384,32768]
def q24C16 := toC16 q24t.cuts
def q24K16 := toC16 (q24t.kws.map mkKwM)
theorem q24cfg : DagCfg true q24R q24T q24E q24t 9 9 63 10 6 64 18300341342965825 1152921504606846975 q24PM q24QM q24C16 q24K16 := mkDagCfg q24B q24tp (by decide +kernel)
def q24P : List (List Nat) := [[2,1,0,20,3,4,5,6,7,8,9,10,11,12]]
def q24W : Array Nat := #[w0,w5,w2,w3,w35,w65,w7,w92,w129,w130]
def q24d4 : List (List Nat) := maskRows q24W [0,1,2] [79,915]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q24l4 : LevelN true q24T 4 q24d4 := levelStep_fast (nl := 0) (nx := []) [7,2,7,7,8,8,8,2] q24cfg (LevelN_nil true q24T 3) rfl rfl (by decide +kernel)
def q24x4 := toC16 q24d4
theorem q24n4 : 2 = q24d4.length := rfl
def q24h5 : Array Nat := #[1047,555,16445,78,10319]
def q24d5 : List (List Nat) := maskRows q24W [0,2,3] [223,551,239,727]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q24l5 : LevelN true q24T 5 q24d5 := levelStep_fast (nl := 2) (nx := q24x4) (hExpand q24h5 4 5 16 32 [0x38761bb0fb0e55f7857626277cf,0x164856258857d62b15d8bd8a4,0xc1ef3b1b1baf6515e3198c,0x23c]) q24cfg q24l4 q24n4 rfl (by decide +kernel)
def q24x5 := toC16 q24d5
theorem q24n5 : 4 = q24d5.length := rfl
def q24d6 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q24l6 : LevelN true q24T 6 q24d6 := levelStep_fast (nl := 4) (nx := q24x5) (decHints q24P 13 [12689737137956913646,2]) q24cfg q24l5 q24n5 rfl (by decide +kernel)
theorem q24L : LowN true q24R q24T 7 := lowSearch q24B q24l6 (by decide +kernel)

def q25T : Nat := 1516610316153918732
def q25R : List Nat := [0,1,2,3]
def q25E : List (Nat × Nat × Nat) := [(0,8,9),(1,2,0),(2,2,6),(3,3,11)]
theorem q25B : baseOK q25T q25R q25E = true := by decide +kernel
theorem q25s0 : SliceProp true q25R q25T (21845,3,[1,2,3],false) := mkSlice (w := 0) q25B q3B q3L (by decide +kernel)
theorem q25s1 : SliceProp true q25R q25T (3855,3,[0,1,3],false) := mkSlice (w := 0) q25B q17B q17L (by decide +kernel)
def q25Z : List SliceD := [(21845,3,[1,2,3],false),(3855,3,[0,1,3],false)]
theorem q25Zok : ∀ a ∈ q25Z, SliceProp true q25R q25T a := (sliceCons q25s0 (sliceCons q25s1 sliceEnd))
def q25C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q25t : Tabs := (q25C.map (mkCut true q25Z),[],[[]],[2,3,8,10,12],[0,1,4,5,6,7,9,11,13,14,15])
theorem q25tp : TabsP true q25R q25T q25t := mkTabsP (cutsGood q25Zok (by decide +kernel)) (by decide +kernel)
def q25PM : List Nat := [4,8,256,1024,4096]
def q25QM : List Nat := [1,2,16,32,64,128,512,2048,8192,16384,32768]
def q25C16 := toC16 q25t.cuts
def q25K16 := toC16 (q25t.kws.map mkKwM)
theorem q25cfg : DagCfg true q25R q25T q25E q25t 2 2 2047 5 11 2048 17600780175361 36028797018963967 q25PM q25QM q25C16 q25K16 := mkDagCfg q25B q25tp (by decide +kernel)
def q25P : List (List Nat) := [[0,18,1,57]]
def q25W : Array Nat := #[w0,w2,w3,w5]
def q25d4 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q25l4 : LevelN true q25T 4 q25d4 := levelStep_fast (nl := 0) (nx := []) [0,18,1,57] q25cfg (LevelN_nil true q25T 3) rfl rfl (by decide +kernel)
theorem q25L : LowN true q25R q25T 5 := lowSearch q25B q25l4 (by decide +kernel)

def q26T : Nat := 1516611355536004606
def q26R : List Nat := [0,1,2,3,4]
def q26E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,1,9),(4,1,17)]
theorem q26B : baseOK q26T q26R q26E = true := by decide +kernel
theorem q26s0 : SliceProp true q26R q26T (1347440720,3,[1,3,4],true) := mkSlice (w := 4) q26B q0B q0L (by decide +kernel)
theorem q26s1 : SliceProp true q26R q26T (5570645,3,[1,2,4],false) := mkSlice (w := 0) q26B q1B q1L (by decide +kernel)
theorem q26s2 : SliceProp true q26R q26T (21845,5,[1,2,3],false) := mkSlice (w := 0) q26B q2B q2L (by decide +kernel)
theorem q26s3 : SliceProp true q26R q26T (1431633920,3,[1,2,3],false) := mkSlice (w := 16) q26B q3B q3L (by decide +kernel)
theorem q26s4 : SliceProp true q26R q26T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) q26B q4B q4L (by decide +kernel)
theorem q26s5 : SliceProp true q26R q26T (771,3,[0,3],false) := mkSlice (w := 0) q26B q9B q9L (by decide +kernel)
theorem q26s6 : SliceProp true q26R q26T (50529027,4,[0,3,4],false) := mkSlice (w := 0) q26B q10B q10L (by decide +kernel)
theorem q26s7 : SliceProp true q26R q26T (808464432,3,[0,3,4],true) := mkSlice (w := 4) q26B q0B q0L (by decide +kernel)
theorem q26s8 : SliceProp true q26R q26T (13107,4,[0,2,3],false) := mkSlice (w := 0) q26B q11B q11L (by decide +kernel)
theorem q26s9 : SliceProp true q26R q26T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) q26B q12B q12L (by decide +kernel)
theorem q26s10 : SliceProp true q26R q26T (3435973836,4,[0,2,3,4],true) := mkSlice (w := 2) q26B q15B q15L (by decide +kernel)
theorem q26s11 : SliceProp true q26R q26T (252641280,3,[0,1,3],false) := mkSlice (w := 16) q26B q17B q17L (by decide +kernel)
theorem q26s12 : SliceProp true q26R q26T (4042322160,4,[0,1,3,4],true) := mkSlice (w := 4) q26B q23B q23L (by decide +kernel)
theorem q26s13 : SliceProp true q26R q26T (65535,7,[0,1,2,3],false) := mkSlice (w := 0) q26B q24B q24L (by decide +kernel)
theorem q26s14 : SliceProp true q26R q26T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) q26B q25B q25L (by decide +kernel)
def q26Z : List SliceD := [(1347440720,3,[1,3,4],true),(5570645,3,[1,2,4],false),(21845,5,[1,2,3],false),(1431633920,3,[1,2,3],false),(1431655765,6,[1,2,3,4],false),(771,3,[0,3],false),(50529027,4,[0,3,4],false),(808464432,3,[0,3,4],true),(13107,4,[0,2,3],false),(858993459,5,[0,2,3,4],false),(3435973836,4,[0,2,3,4],true),(252641280,3,[0,1,3],false),(4042322160,4,[0,1,3,4],true),(65535,7,[0,1,2,3],false),(4294901760,5,[0,1,2,3],false)]
theorem q26Zok : ∀ a ∈ q26Z, SliceProp true q26R q26T a := (sliceCons q26s0 (sliceCons q26s1 (sliceCons q26s2 (sliceCons q26s3 (sliceCons q26s4 (sliceCons q26s5 (sliceCons q26s6 (sliceCons q26s7 (sliceCons q26s8 (sliceCons q26s9 (sliceCons q26s10 (sliceCons q26s11 (sliceCons q26s12 (sliceCons q26s13 (sliceCons q26s14 sliceEnd)))))))))))))))
def q26C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(13,[]),(9,[]),(6,[]),(10,[]),(2,[]),(12,[]),(7,[]),(1,[]),(4,[(0,0,1)]),(8,[]),(0,[]),(5,[]),(4,[(3,0,1)]),(13,[(3,1,3)]),(4,[(1,0,2)]),(13,[(1,1,3)]),(4,[(2,0,2)]),(13,[(3,2,3)]),(13,[(1,2,3)]),(4,[(2,1,2)]),(14,[]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(11,[]),(14,[(3,0,3)]),(13,[(3,2,3),(1,4,1)]),(13,[(3,1,3),(1,4,2)]),(14,[(2,1,2)]),(4,[(2,1,2),(1,4,0)]),(4,[(2,1,2),(3,4,0)]),(3,[]),(2,[(0,1,2)]),(2,[(0,0,1)])]
def q26t : Tabs := (q26C.map (mkCut true q26Z),[],[[]],[1,2,3,4,5,6,7,8,10,12,18,19,24,26,28],[0,9,11,13,14,15,16,17,20,21,22,23,25,27,29,30,31])
theorem q26tp : TabsP true q26R q26T q26t := mkTabsP (cutsGood q26Zok (by decide +kernel)) (by decide +kernel)
def q26PM : List Nat := [2,4,8,16,32,64,128,256,1024,4096,262144,524288,16777216,67108864,268435456]
def q26QM : List Nat := [1,512,2048,8192,16384,32768,65536,131072,1048576,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def q26C16 := toC16 q26t.cuts
def q26K16 := toC16 (q26t.kws.map mkKwM)
theorem q26cfg : DagCfg true q26R q26T q26E q26t 36 36 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) q26PM q26QM q26C16 q26K16 := mkDagCfg q26B q26tp (by decide +kernel)
def q26P : List (List Nat) := [[3,2,8,0,5,10,12,21,4,6,1,11,102,107,109,7],[116,26,120,54,175,15,177,36,37,16,17,140,20,14,19,29],[42,72,18,28,61,150,39,43,162,9,114,170,38,40,41,145],[151,152,22,24,44,45,47,59,161,46,48,49,51,52,53,64],[75,149,27,50,55,62,67,70,71,73,74,76,79,82,84,85],[86,87,88,92,104,13,117,139,30,33,56,57,58,60,63,65],[66,68,69,77,78,80,81,89,90,97,98,103,148,25,32,257],[83,91,93,94,95,96,99,105,106,110,111,115,119,122,123,127],[131,132,135,136,146,155,179,190,191,192,31,34,213,100,101,108],[112,113,118,121,124,125,126,128,129,130,133,134,137,138,141,142],[143,144,147,153,154,156,157,158,159,160,23,210,187,211,164,165],[35,166,167,168,169]]
def q26W : Array Nat := #[w5,w0,w2,w3,w1,w8,w9,w10,w35,w62,w57,w65,w27,w11,w7,w91,w110,w15,w92,w144,w111,w129,w146,w130,w148,w142,w143,w173,w174,w175,w176,w13,w217,w218,w219,w221,w222,w223,w224,w172,w28,w145,w45,3684563667122271010,18446556061516125440,18429010879589711808,4539697694678990592,14770906264011328764,w72,w54,17149969068787297792,18441958926089912302,66992066674950382,1224997790627664128,18014673391583296000,w82,360293467831665920,18397485201154441040,12610271374108307200,1083695196212432650,15982393049595305420,17721934948970067440,w220,216176080698999552,w76,18378344610675883788,17510262536618963712,w66,18388477864458649392,14916149568230969088,17197820544983690922,18446686903399861248,6144129543616877892,1084258154755919628,18062524867779689130,18446726485818470400,w147,w77,12658122850304700330,w93,w51,w46,17361640450346250240,w18,17433700174704734704,w225,14829453952533974476,18085042135777344000,17279449533789302732,17578380520380888050,17578660955975578368,3732415143318664140,1148435428713435120,187990718589690,w67,13889313391069151472]
def q26d3 : List (List Nat) := maskRows q26W [30,1,15] [47,10099]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l3 : LevelN true q26T 3 q26d3 := levelStep_fast (nl := 0) (nx := []) [] q26cfg (LevelN_nil true q26T 2) rfl rfl (by decide +kernel)
def q26x3 := toC16 q26d3
theorem q26n3 : 2 = q26d3.length := rfl
def q26d4 : List (List Nat) := maskRows q26W [0,1,12,10,2,7] [669,693,18711235,9691018,591,2587,9709666,807,2611]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l4 : LevelN true q26T 4 q26d4 := levelStep_fast (nl := 2) (nx := q26x3) [36,37,36,37,36,37] q26cfg q26l3 q26n3 rfl (by decide +kernel)
def q26x4 := toC16 q26d4
theorem q26n4 : 9 = q26d4.length := rfl
def q26h5 : Array Nat := #[65547,2588,2077,798,3103]
def q26d5_0 : List (List Nat) := maskRows q26W [0,1,4,2,3,7] [87397,8474517,5455,254938,5519,261146,6090509,62573,267613,81369,6667975,100047,81419,74983,1071,875,99934,81307,100126,81499,242567,5591,2587,5659,5719,2871,5775,64413,130965,131341,130777,285978,292186,2007,237079,2487]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l5_0 : LevelN true q26T 5 q26d5_0 := levelStep_fast (nl := 9) (nx := q26x4) (hExpand q26h5 3 8 8 256 [0x1c09000014980bb0140bb120900b05a97808000b2e5b06c0100e,0x1db5b2596c9e19f090900002923094003d0d8140a3d,0x10d8140a24128984e28c1a138140a1ae290d7e23120180c28e2624298542b,0x70103c2a0f0180c06160780dc160b058978ac047f138154e28e06030a87a15,0x103715edb080cfb7038efda181e8607a29160542a5c112452201,0x403b5b8080b05d0301adc68340db6c02010da0db02f6,0x70dbf836836f20ef8040365b27804c36826c36,0x1d30da6]) q26cfg q26l4 q26n4 rfl (by decide +kernel)
def q26d5_1 : List (List Nat) := maskRows q26W [0,1,3,2,5] [2927,10867271,285735,6953123,1213,69195,731,72299,763,288843,7573923,292717,957,1559,1271,75463,791,78567,823,3067,3099]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l5_1 : LevelN true q26T 5 q26d5_1 := levelStep_fast (nl := 9) (nx := q26x4) (hExpand q26h5 3 8 8 256 [0x154441f906dc6dc0201b36db6b60da4b6f,0x1f409c096df7ff6dbc6daddb6b7f,0x10d70d71e868421bfc321afffe1afffff86bf1df,0x1924b6fe0b035924b64b64548d86dff,0x1ffffc6dff]) q26cfg q26l4 q26n4 rfl (by decide +kernel)
def q26d5 := (q26d5_0 ++ q26d5_1)
theorem q26l5 : LevelN true q26T 5 q26d5 := (LevelN_append q26l5_0 q26l5_1)
def q26x5 := toC16 q26d5
theorem q26n5 : 57 = q26d5.length := rfl
def q26h6 : Array Nat := #[6287,4311,14744,223641,209243,24863,8483,10535,20779,43311,2417,219570,22963,16695,524603,12669,383]
def q26d6_0 : List (List Nat) := maskRows q26W [0,1,2,3,4,6] [957,63005,88091,50587,87515,162331,3167,3231,3295,3359,3423,3487,87311,2655,2719,199259,199055,701,759,567,2783,639,831,1015,1783,3551,3615,1055,3679,879,847,431,3743,3807,205847,205263]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l6_0 : LevelN true q26T 6 q26d6_0 := levelStep_fast (nl := 57) (nx := q26x5) (hExpand q26h6 6 8 64 256 [0x3ff807122131c4a4c83021239e39e3ff60,0x333d18c4b1ce92b2c92cb249863ffca7ffea1ea1cb29,0x33d2dd2d9659653394a41f3e67d42107cffc,0x3cf1094133ce8ebebeb82519294a652cce24,0x10cfa8480e78e78cca39d292e25e0fe0fcbf1f808d,0xc47e3ff88cd2cb85a67e97feb44a2652,0x10e11c83772a0cfa58082363abe2318b8b,0x378e747fa5f5ffa83d97b71778f19f4b078,0x7c73a3fd7d73c6eeafefd6ff9e39e23760f788,0xc636eef718dde0fcb83e22083dc231970b62ef1f,0x1c925c23f5ffa3de2231778e11e11e11ca232e178d,0x6208f71344046e22eee318e78d8e788ddd99,0x19a9ae7499ca7299e74e74cb2cb27e74e747dcb2de78bbe78,0x199e0fe0ffc7f83d2fafa00049b5c4f558bb,0x1c7f7f096eff525ff9a71400258dbb,0xdd63025a906d714d52842d5bff82,0x536a66a6669e9ea9bc4f55bc53576d9a997,0x69b54d99e78e783a5fa5c19643ff6678ab8afa5b8b3ffe97e97,0xccb2cb2cccb33c5accfcf9f00e09e2a018c8,0x3321c5c31c5eeec3f1873a3fc3e1f0fff224,0x499cce2400cf8ac0f1c63ee32f7bcfc67ce8ff0,0x7f028fffe2862371778838378b0020e747,0x3c4bfeafe2e507ba338d3a5223d5c6bfe78f11e8e94eb39e31de36a,0x78dd8cc33e97ffbfe00f6fbdff7ffef7819e18,0x199f87fe01c7069e9900e14e970dd7e91,0x597e8cdf9f375428e8cd3fbf37feddf7bd8,0xedddee31bb9b39f98f2851ef70a799e18f6317e,0x6ef1f640e14fa8847fe7bdc338c5b3778e14e14,0x78519e2fe32e34e36f799e19f66bd1c731e4bdef6e3d777e,0xe30c67eddd9999c32cb13333e9f4b2c79fde,0x2c4cfba459f33e9999bbbb999999bbe3abbb9,0x1999999999999e2d7e30f7b8cddf8d5f8ddfcfee7499,0x19979796659e74e74ae74ae7499659659d659d67a338eed9,0xddf464ce79ffdfcc1080f9f01af8bb,0x38fe7ff0679acce3c04bf981ff8633bb,0x6f3c60cc374f01999ffe00d79979,0x69dea675afaf77c352f32eed77e1a99]) q26cfg q26l5 q26n5 rfl (by decide +kernel)
def q26d6_1 : List (List Nat) := maskRows q26W [0,3,1,2,4,9] [1147,69407,112863,50783,125279,2847,3871,105935,3935,3999,2927,2895,767,1215,575,1343,431,1375,1371,2975,3039,68887,69277,68687,75671,4063,4127,112143,4191,4255,4319,4367,50455,50653,50063,2335]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l6_1 : LevelN true q26T 6 q26d6_1 := levelStep_fast (nl := 57) (nx := q26x5) (hExpand q26h6 6 8 64 256 [0xfffffe3672d677ffd999e72fac96b02820,0x18592de9595c7be060dfec7e208f71f4402,0x1ffd62ef11bbb1c7b1bbbfcfdf510bde3ff,0x4c5de3d9e7beddd999d9d9cb72acab59dd,0x165f6666713388e0ffc7f83f9e383e23afa3608f1f,0x52fe2ef1cf1c2cc67ecffefe6c79428f7b7df0,0x1fe2ef1d19c31b3b96f516b3bc3533338ca5999d99,0x1e1b9999999999999999999e1aea2ea2e1adebfea2dbb,0x377bd7fc35b777733899c2cb575f260e1aae98ff152,0x18220ea2aea1e96fae785bd2dfe9595cf1e3a8aba878ac60d,0x1e3ffc2e1aad9ae78dade8cd799999ca5999d99e1b,0x19dc99d9949248038279cb827a62aaa97d7c,0x15ce48ffcdcb2dc5de39c8e74a49248492,0x15c809249200e98e98e98e98aaaa0e41000,0x255721555647f2fe4924900024dae43,0x3558bbc7f77eb52491a00258dbb,0x3758c096a4686d722557392e404b8b842d,0xa6f22b4202849b5ce4720831d80068c34,0x27801aeef3ce95c853535ce8f554f54de43aa,0x77912aef86a9ea9b4d7e1a7aae468200200,0xa5109100d783f1fcc0082080,0x5af8bbc7f38fc1c39070e8622eee318dde747,0xcf3a4bd3d3bbbb5db54edd6bebddb6a92,0xa419f4b2ffd7c3f9e59ee2ef199ce9592c8,0x1cf3fe5fc90926a4924d00049b58,0xb6eeeb18feff73cd24920de1d00d0,0xa58dbbbac6369248033e95cfa56eeed2,0x14924924802eeeeeeeee9379150d,0xa4b91f9e0680936b8c469436b3000d,0x40f70e8667b31a0781afe79e74a9aaa,0x2f4dadaabbba6f2473a573a3d553d369ad7e1e7a,0x680038378ffe1f5ffad63b4b7177800e49,0x4e747]) q26cfg q26l5 q26n5 rfl (by decide +kernel)
def q26d6_2 : List (List Nat) := maskRows q26W [0,1,2,3,4,5,11] [8863,8991,249499,2607,9119,9231,423323,4399,9375,1243,9503,1199,4767,4765,3419,3375,4895,2903,2847,2839,3031,2967,3663,3599,111,9631,9743,436503,4527,9887,10015,237847,1967,3743,3741,6171]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l6_2 : LevelN true q26T 6 q26d6_2 := levelStep_fast (nl := 57) (nx := q26x5) (hExpand q26h6 6 8 64 256 [0xfd8fb2008402100d7c5de3fbfd,0xa37871001a0810636eef7180d,0x3bc922406811c380424d79e747977aa,0x75afaf77c354f4ed77e1aaa4920dd5f5f,0x116a00dffe31778da49200dddd,0x6eeed24924924802eeeeef1778,0xea4284de4a4812da9d9addaaa7a7a,0x76b83b839eab6aaaa23f11f3de3e97f1778,0x188eafe0fcb83f85b83f2e16d8220e4b492c444352dd,0x1fe7efaf1c380a01231ebbbf63199e0,0x1006f8f0d7c9bc2dc2d394e4d6d6d6eeb5ad,0xb5daedaaaac5de1249200e11cb8472aaa,0x697fe803f1c23fc5de32a49200e11cb2,0x72aaaa4924924920000aae4caa,0x34b79292128dd3404b6b6a6b2e4caa9,0x33554f4f5c218bbc6559654f555b4daa888,0x18ddfc47cf785ffac5de391b91f777636338,0x600088e1de4d887e1d86906ee9ef1ff7f3,0x8021041e3c78f2058bbc35c8,0x3067ef679ee7b9f0ee6e410410411be0,0x5fdc3bede1de4ed7e1d8d8d838760e4b0887e4f8877,0x40080dd00000ddddd7d70,0x4000000392c000d7e50d778d,0xc6c4443793621f93eaaab10da8addaa88ad,0x3d67afbbbb7777515151517777ad7dbbb,0x37778bbc4eecef086eb793b75f942aaaab75ad,0x6b6b5bb54001ba841f3fa6fffe,0x71778dd0000ddddbbbb0000,0x1bbbb00bbbbbbc5de3403c379440,0x4dd9d9da7add7ddde1ae127dddd7f79442,0x1ffbdff87f1778ebbcfde673e18cfb03367863ec47e0,0x15070e8240b17780081af9f8f78e52,0x100c7bc1bacb596659965ad6b69b4d7d7,0x1ddd6b5dddf177800000e14678519777,0x5d023ff3fee14fbe317d23778065c00,0x40e1465965dddf94dc00000000,0x1001df951ddc000387d9e1f65dddc0,0x400000000077e55777]) q26cfg q26l5 q26n5 rfl (by decide +kernel)
def q26d6_3 : List (List Nat) := maskRows q26W [1,0,3,2,4,5] [2519,168859,1775,5087,119511,1567,1559,119575,1623,119887,1935,1263,5167,5231,5295,5359,5423]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l6_3 : LevelN true q26T 6 q26d6_3 := levelStep_fast (nl := 57) (nx := q26x5) (hExpand q26h6 6 8 64 256 [0x524838e00e20cb8832aaaa492492492,0xa4000155cad5546f28801edd34,0x806eeecbb3ca8ef334efcaaef5cadbafc278b,0x6f0cbbbebbebf0d3bfbdef67aa217fdef9f,0x1f98bbc67bbbecfd982f783dee1ce57f79f870,0x1f1bba441f8fb040010410420,0x2848c5de1af9c4307bc67b9ee7c399b91e,0x26c03c31078f1e3dbc39cb1afc39ecfd9f8e1c,0x3e39482bcfcb3ef5501e0dd492480,0x4cf73daaaa4924924920e52000,0x4aae5aaaaf67ecfde6395fde7e59f7bdbe7c7bded,0x3bb9f69e6f9fbd9e7b9eddddbfbcfad7dbbbb,0x3be7f5ddddde2ef13bb35ade58ddae5ade13dd,0x3aefbadddd7dd7b9ae21e78a7e21e8ce219c626672,0x6599ca66e6666729acaaee9e9eb18dab7,0xd36aeeeaae72e789bb76b796dad7e5cdc62aaf2,0x2d6b5adabbb7bab9665d97e22ba7a777b7b,0x6f718d7b6bdddbbdcf0d7464d70d36aef718d7,0x1b67869bc34de1a7bbb7b]) q26cfg q26l5 q26n5 rfl (by decide +kernel)
def q26d6 := ((q26d6_0 ++ q26d6_1) ++ (q26d6_2 ++ q26d6_3))
theorem q26l6 : LevelN true q26T 6 q26d6 := (LevelN_append (LevelN_append q26l6_0 q26l6_1) (LevelN_append q26l6_2 q26l6_3))
def q26x6 := toC16 q26d6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26n6 : 125 = q26d6.length := by
  simp only [q26d6,List.length_append,q26d6_0,q26d6_1,q26d6_2,q26d6_3,wireMaskSize,wireBankSize] <;> rfl
def q26h7 : Array Nat := #[5219,103,524367,3159,12472,8377,1210,10427,2175]
def q26d7_0 : List (List Nat) := maskRows q26W [1,2,3,0,4] [479,1055,255,1087,575,351,383,607,287,671,1119,319,863,415,1151,511,895]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l7_0 : LevelN true q26T 7 q26d7_0 := levelStep_fast (nl := 125) (nx := q26x6) (hExpand q26h7 5 9 32 512 [0x49249e4f2512124924a2524924f,0x1913744f74088a3a29409c0005204454b5515d2af45881116aaf,0x145c811178d0000d4c065440000230001e49,0x13ffbff7fd18ffd190d0000d1279,0x24924924924ff7fff467ff000,0x2055000008d0004a2424924931,0x2624928d492646d48deba06455740e8e247323a,0x40009320647723c40c00002b147a8191f2b147e8192001a,0x74004821210d0090c00637aab926,0x1a48952451a0001a24924c49249,0x924d55550005246a80000,0x4048e0024924924925241292092524a4a,0x14969332abd57e73d57a2d55ff29340032ac558e732b147cac6ca4e,0x400092024f000d0000d149073d57a50ca2f,0x557fccac528e5202b18923412904a6001ad128949,0x4928d4924949049241252a2554ac95f2abd57e40,0x40cab15639000012c0039e967a5ae79fff,0x7fa46d52094928252a209def7fffeffa5bffa5c,0xfd7dfff5fdffffa5dfffffd25ea,0x356eaded2fef7bf226bd55191546,0x1905a4a41695778417bfefeaaf5e4c1ef7,0xff55555261a9315ab156b784c78,0x3bc73d327fcffffbfe997fe99bebfda67,0x3fffad7e89fff48dea41692d05a56def7bfff,0x3fdfffd347ffd269aab756f69ab7b,0x3b8c9aea357fea4d9526db562a,0x1d7af548352620d4afbc637fd7f79377a,0x7deaaaade137e378e7a70e7ffff,0x6ab39ce77bdefffffbff7e83bebf,0x769c7fff5afefffe9cbfffffeaa,0xd5bda73def7d02228409d19c8e507c83d57a0f55e83ca0445a810aaf,0x29d36841086fa5dbc9bbf4e5fa044ea81107275fbfb9554aaa,0x32044c34aa93b58b7ffda104ee84368437a40884108210deb9,0x1fd3c279fff27ffffbff7e843ebeff,0xfd7e8a7ff5484557a1155fbdef7fffefff,0x1fd3d7ffd5556f69ef7bda04394f881117e4a04,0x14ea84295527d4fc9fd022629404a07ffbd20e50483941a0441db41dad7,0x1408813c8eb36739ced07677e4c1d345fa044ebfa7afb,0x3f72aab362ded07284ced07554650b1aa,0x6b39ce738ce2f57aaaaaaa,0x6aa4256ab0a1aab5aa50f55559,0x70a2338c4c0505d20647681a48c82d58a0b56282ca0647c818a0b51282d09a0b,0x7125ea4d34aaa555740c986e81d4558b14a1e90328b,0x140c84945c81a40d56109a8c42784278d20642684d09a06d46946a8e,0x3544dea51f55d4855484ed58a,0x1b55548f2a428ac50a2b1c6318aaaaa,0xd5555291aac61496318]) q26cfg q26l6 q26n6 rfl (by decide +kernel)
def q26d7_1 : List (List Nat) := maskRows q26W [1,2,3] [1430991,831]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l7_1 : LevelN true q26T 7 q26d7_1 := levelStep_fast (nl := 125) (nx := q26x6) (decHints q26P 117 [1166630282547104569,15056371023009103691,14596412943864786197,12089487248164947703,801834904849210378,144347049213018290,649872996735911430,17653345030801161257,17587107198154109984,4590286496999961713,7274244774483194877,10732298156989971311,4132443449129551]) q26cfg q26l6 q26n6 rfl (by decide +kernel)
def q26d7 := (q26d7_0 ++ q26d7_1)
theorem q26l7 : LevelN true q26T 7 q26d7 := (LevelN_append q26l7_0 q26l7_1)
def q26x7 := toC16 q26d7
theorem q26n7 : 19 = q26d7.length := rfl
def q26h8 : Array Nat := #[32791,18504,19017,59,559]
def q26d8 : List (List Nat) := [[w0,w2,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l8 : LevelN true q26T 8 q26d8 := levelStep_fast (nl := 19) (nx := q26x7) (hExpand q26h8 4 6 16 64 [0x362cd4d53d5154dfd52b58b572f60c7fd933,0xb46bffedbf]) q26cfg q26l7 q26n7 rfl (by decide +kernel)
theorem q26L : LowN true q26R q26T 9 := lowSearch q26B q26l8 (by decide +kernel)

def q27T : Nat := 1514358481979970820
def q27R : List Nat := [0,1,2,3]
def q27E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,2,6),(3,8,0)]
theorem q27B : baseOK q27T q27R q27E = true := by decide +kernel
def q27Z : List SliceD := []
theorem q27Zok : ∀ a ∈ q27Z, SliceProp true q27R q27T a := sliceEnd
def q27C : List (Nat × List (Nat × Nat × Nat)) := []
def q27t : Tabs := (q27C.map (mkCut true q27Z),[],[[]],[2,8,10,12],[0,1,3,4,5,6,7,9,11,13,14,15])
theorem q27tp : TabsP true q27R q27T q27t := mkTabsP (cutsGood q27Zok (by decide +kernel)) (by decide +kernel)
def q27PM : List Nat := [4,256,1024,4096]
def q27QM : List Nat := [1,2,8,16,32,64,128,512,2048,8192,16384,32768]
def q27C16 := toC16 q27t.cuts
def q27K16 := toC16 (q27t.kws.map mkKwM)
theorem q27cfg : DagCfg true q27R q27T q27E q27t 0 0 4095 4 12 4096 68736258049 281474976710655 q27PM q27QM q27C16 q27K16 := mkDagCfg q27B q27tp (by decide +kernel)
def q27P : List (List Nat) := []
def q27W : Array Nat := #[w0,w2,w3,w5]
def q27d3 : List (List Nat) := [[w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q27l3 : LevelN true q27T 3 q27d3 := levelStep_fast (nl := 0) (nx := []) [] q27cfg (LevelN_nil true q27T 2) rfl rfl (by decide +kernel)
theorem q27L : LowN true q27R q27T 4 := lowSearch q27B q27l3 (by decide +kernel)

def q28T : Nat := 291889542326976510
def q28R : List Nat := [0,1,2,3,4]
def q28E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,8,0),(4,1,17)]
theorem q28B : baseOK q28T q28R q28E = true := by decide +kernel
theorem q28s0 : SliceProp true q28R q28T (5570645,3,[1,2,4],false) := mkSlice (w := 0) q28B q1B q1L (by decide +kernel)
theorem q28s1 : SliceProp true q28R q28T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) q28B q6B q6L (by decide +kernel)
theorem q28s2 : SliceProp true q28R q28T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) q28B q19B q19L (by decide +kernel)
def q28Z : List SliceD := [(5570645,3,[1,2,4],false),(1431655765,4,[1,2,3,4],false),(252645135,5,[0,1,3,4],false)]
theorem q28Zok : ∀ a ∈ q28Z, SliceProp true q28R q28T a := (sliceCons q28s0 (sliceCons q28s1 (sliceCons q28s2 sliceEnd)))
def q28C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def q28t : Tabs := (q28C.map (mkCut true q28Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,18,19,26],[0,16,17,20,21,22,23,24,25,27,28,29,30,31])
theorem q28tp : TabsP true q28R q28T q28t := mkTabsP (cutsGood q28Zok (by decide +kernel)) (by decide +kernel)
def q28PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,67108864]
def q28QM : List Nat := [1,65536,131072,1048576,2097152,4194304,8388608,16777216,33554432,134217728,268435456,536870912,1073741824,2147483648]
def q28C16 := toC16 q28t.cuts
def q28K16 := toC16 (q28t.kws.map mkKwM)
theorem q28cfg : DagCfg true q28R q28T q28E q28t 3 3 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) q28PM q28QM q28C16 q28K16 := mkDagCfg q28B q28tp (by decide +kernel)
def q28P : List (List Nat) := [[1,4,0,2]]
def q28W : Array Nat := #[w0,w2,w3,w5,w1]
def q28h6 : Array Nat := #[267,1045,542,31]
def q28d6 : List (List Nat) := [[w0,w2,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q28l6 : LevelN true q28T 6 q28d6 := levelStep_fast (nl := 0) (nx := []) (hExpand q28h6 3 3 8 8 [0x1f7b83efbde0356a,0x1a0035a]) q28cfg (LevelN_nil true q28T 5) rfl rfl (by decide +kernel)
theorem q28L : LowN true q28R q28T 7 := lowSearch q28B q28l6 (by decide +kernel)

def q29T : Nat := 1519401916047949822
def q29R : List Nat := [0,1,2,3,4]
def q29E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,8,0),(4,1,17)]
theorem q29B : baseOK q29T q29R q29E = true := by decide +kernel
theorem q29s0 : SliceProp true q29R q29T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) q29B q7B q7L (by decide +kernel)
theorem q29s1 : SliceProp true q29R q29T (50529027,4,[0,3,4],false) := mkSlice (w := 0) q29B q11B q11L (by decide +kernel)
theorem q29s2 : SliceProp true q29R q29T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) q29B q13B q13L (by decide +kernel)
theorem q29s3 : SliceProp true q29R q29T (16711935,7,[0,1,2,4],false) := mkSlice (w := 0) q29B q24B q24L (by decide +kernel)
def q29Z : List SliceD := [(1431655765,6,[1,2,3,4],false),(50529027,4,[0,3,4],false),(858993459,5,[0,2,3,4],false),(16711935,7,[0,1,2,4],false)]
theorem q29Zok : ∀ a ∈ q29Z, SliceProp true q29R q29T a := (sliceCons q29s0 (sliceCons q29s1 (sliceCons q29s2 (sliceCons q29s3 sliceEnd))))
def q29C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(3,[(1,1,3)]),(3,[(3,1,3)]),(3,[(1,2,3)]),(3,[(3,2,3)])]
def q29t : Tabs := (q29C.map (mkCut true q29Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,24,26,28],[0,17,19,21,22,23,25,27,29,30,31])
theorem q29tp : TabsP true q29R q29T q29t := mkTabsP (cutsGood q29Zok (by decide +kernel)) (by decide +kernel)
def q29PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,262144,1048576,16777216,67108864,268435456]
def q29QM : List Nat := [1,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def q29C16 := toC16 q29t.cuts
def q29K16 := toC16 (q29t.kws.map mkKwM)
theorem q29cfg : DagCfg true q29R q29T q29E q29t 8 8 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) q29PM q29QM q29C16 q29K16 := mkDagCfg q29B q29tp (by decide +kernel)
def q29P : List (List Nat) := [[0,3,1,2,4,5,6,7]]
def q29W : Array Nat := #[w0,w2,w3,w5,w1]
def q29h7 : Array Nat := #[23,569,1098,4171,1583]
def q29d7 : List (List Nat) := [[w0,w2,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q29l7 : LevelN true q29T 7 q29d7 := levelStep_fast (nl := 0) (nx := []) (decHints q29P 20 [5927350715259422206,266677400545]) q29cfg (LevelN_nil true q29T 6) rfl rfl (by decide +kernel)
theorem q29L : LowN true q29R q29T 8 := lowSearch q29B q29l7 (by decide +kernel)

def q30T : Nat := 1519124899247227916
def q30R : List Nat := [0,1,2,3,4]
def q30E : List (Nat × Nat × Nat) := [(0,10,11),(1,2,0),(2,2,6),(3,3,11),(4,3,19)]
theorem q30B : baseOK q30T q30R q30E = true := by decide +kernel
theorem q30s0 : SliceProp true q30R q30T (252645135,4,[0,1,3,4],false) := mkSlice (w := 0) q30B q20B q20L (by decide +kernel)
theorem q30s1 : SliceProp true q30R q30T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) q30B q25B q25L (by decide +kernel)
def q30Z : List SliceD := [(252645135,4,[0,1,3,4],false),(16711935,5,[0,1,2,4],false)]
theorem q30Zok : ∀ a ∈ q30Z, SliceProp true q30R q30T a := (sliceCons q30s0 (sliceCons q30s1 sliceEnd))
def q30C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(2,1,2)])]
def q30t : Tabs := (q30C.map (mkCut true q30Z),[],[[]],[2,3,10,16,18,20,24,26,28],[0,1,4,5,6,7,8,9,11,12,13,14,15,17,19,21,22,23,25,27,29,30,31])
theorem q30tp : TabsP true q30R q30T q30t := mkTabsP (cutsGood q30Zok (by decide +kernel)) (by decide +kernel)
def q30PM : List Nat := [4,8,1024,65536,262144,1048576,16777216,67108864,268435456]
def q30QM : List Nat := [1,2,16,32,64,128,256,512,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def q30C16 := toC16 q30t.cuts
def q30K16 := toC16 (q30t.kws.map mkKwM)
theorem q30cfg : DagCfg true q30R q30T q30E q30t 3 3 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) q30PM q30QM q30C16 q30K16 := mkDagCfg q30B q30tp (by decide +kernel)
def q30P : List (List Nat) := [[0,1,2]]
def q30W : Array Nat := #[w0,w2,w3,w5,w1]
def q30d5 : List (List Nat) := [[w0,w2,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q30l5 : LevelN true q30T 5 q30d5 := levelStep_fast (nl := 0) (nx := []) [0,0,1,2,0,0,0,0,0,0] q30cfg (LevelN_nil true q30T 4) rfl rfl (by decide +kernel)
theorem q30L : LowN true q30R q30T 6 := lowSearch q30B q30l5 (by decide +kernel)

def q31T : Nat := 1519124899247292414
def q31R : List Nat := [0,1,2,3,4,5]
def q31E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,8,0),(4,1,17),(5,1,33)]
theorem q31B : baseOK q31T q31R q31E = true := by decide +kernel
theorem q31s0 : SliceProp true q31R q31T (22518341739479120,3,[1,4,5],true) := mkSlice (w := 4) q31B q0B q0L (by decide +kernel)
theorem q31s1 : SliceProp true q31R q31T (5764695485306654720,3,[1,4,5],true) := mkSlice (w := 12) q31B q0B q0L (by decide +kernel)
theorem q31s2 : SliceProp true q31R q31T (365072220245,3,[1,2,5],false) := mkSlice (w := 0) q31B q1B q1L (by decide +kernel)
theorem q31s3 : SliceProp true q31R q31T (5570645,5,[1,2,4],false) := mkSlice (w := 0) q31B q2B q2L (by decide +kernel)
theorem q31s4 : SliceProp true q31R q31T (23925738092625920,3,[1,2,4],false) := mkSlice (w := 32) q31B q3B q3L (by decide +kernel)
theorem q31s5 : SliceProp true q31R q31T (23925738098196565,6,[1,2,4,5],false) := mkSlice (w := 0) q31B q4B q4L (by decide +kernel)
theorem q31s6 : SliceProp true q31R q31T (6124988951712235520,3,[1,2,4],false) := mkSlice (w := 40) q31B q3B q3L (by decide +kernel)
theorem q31s7 : SliceProp true q31R q31T (6124988953138320640,5,[1,2,4,5],true) := mkSlice (w := 8) q31B q5B q5L (by decide +kernel)
theorem q31s8 : SliceProp true q31R q31T (93823560602965,4,[1,2,3,5],false) := mkSlice (w := 0) q31B q6B q6L (by decide +kernel)
theorem q31s9 : SliceProp true q31R q31T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) q31B q7B q7L (by decide +kernel)
theorem q31s10 : SliceProp true q31R q31T (6148914691236517205,7,[1,2,3,4,5],false) := mkSlice (w := 0) q31B q8B q8L (by decide +kernel)
theorem q31s11 : SliceProp true q31R q31T (196611,3,[0,4],false) := mkSlice (w := 0) q31B q9B q9L (by decide +kernel)
theorem q31s12 : SliceProp true q31R q31T (844437815230467,4,[0,4,5],false) := mkSlice (w := 0) q31B q10B q10L (by decide +kernel)
theorem q31s13 : SliceProp true q31R q31T (216176080698999552,3,[0,4,5],true) := mkSlice (w := 8) q31B q0B q0L (by decide +kernel)
theorem q31s14 : SliceProp true q31R q31T (50529027,4,[0,3,4],false) := mkSlice (w := 0) q31B q11B q11L (by decide +kernel)
theorem q31s15 : SliceProp true q31R q31T (217020518514230019,5,[0,3,4,5],false) := mkSlice (w := 0) q31B q12B q12L (by decide +kernel)
theorem q31s16 : SliceProp true q31R q31T (13511005043687472,3,[0,4,5],true) := mkSlice (w := 4) q31B q0B q0L (by decide +kernel)
theorem q31s17 : SliceProp true q31R q31T (3458817291183992832,3,[0,4,5],true) := mkSlice (w := 12) q31B q0B q0L (by decide +kernel)
theorem q31s18 : SliceProp true q31R q31T (3342387,4,[0,2,4],false) := mkSlice (w := 0) q31B q11B q11L (by decide +kernel)
theorem q31s19 : SliceProp true q31R q31T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) q31B q13B q13L (by decide +kernel)
theorem q31s20 : SliceProp true q31R q31T (3689348814741910323,6,[0,2,3,4,5],false) := mkSlice (w := 0) q31B q14B q14L (by decide +kernel)
theorem q31s21 : SliceProp true q31R q31T (57421771435671756,4,[0,2,4,5],true) := mkSlice (w := 2) q31B q15B q15L (by decide +kernel)
theorem q31s22 : SliceProp true q31R q31T (14757395258967641292,5,[0,2,3,4,5],true) := mkSlice (w := 2) q31B q16B q16L (by decide +kernel)
theorem q31s23 : SliceProp true q31R q31T (4222189075169280,3,[0,1,4],false) := mkSlice (w := 32) q31B q17B q17L (by decide +kernel)
theorem q31s24 : SliceProp true q31R q31T (1080880403494997760,4,[0,1,4,5],true) := mkSlice (w := 8) q31B q18B q18L (by decide +kernel)
theorem q31s25 : SliceProp true q31R q31T (16557098929935,5,[0,1,3,5],false) := mkSlice (w := 0) q31B q19B q19L (by decide +kernel)
theorem q31s26 : SliceProp true q31R q31T (1085102592318504960,4,[0,1,3,4],false) := mkSlice (w := 32) q31B q20B q20L (by decide +kernel)
theorem q31s27 : SliceProp true q31R q31T (1085102592571150095,8,[0,1,3,4,5],false) := mkSlice (w := 0) q31B q22B q22L (by decide +kernel)
theorem q31s28 : SliceProp true q31R q31T (67555025218437360,4,[0,1,4,5],true) := mkSlice (w := 4) q31B q23B q23L (by decide +kernel)
theorem q31s29 : SliceProp true q31R q31T (16711935,7,[0,1,2,4],false) := mkSlice (w := 0) q31B q24B q24L (by decide +kernel)
theorem q31s30 : SliceProp true q31R q31T (71777214277877760,5,[0,1,2,4],false) := mkSlice (w := 32) q31B q25B q25L (by decide +kernel)
theorem q31s31 : SliceProp true q31R q31T (71777214294589695,9,[0,1,2,4,5],false) := mkSlice (w := 0) q31B q26B q26L (by decide +kernel)
theorem q31s32 : SliceProp true q31R q31T (18374966855136706560,4,[0,1,2,4],false) := mkSlice (w := 40) q31B q27B q27L (by decide +kernel)
theorem q31s33 : SliceProp true q31R q31T (281470681808895,7,[0,1,2,3,5],false) := mkSlice (w := 0) q31B q28B q28L (by decide +kernel)
theorem q31s34 : SliceProp true q31R q31T (4294967295,8,[0,1,2,3,4],false) := mkSlice (w := 0) q31B q29B q29L (by decide +kernel)
theorem q31s35 : SliceProp true q31R q31T (18446744069414584320,6,[0,1,2,3,4],false) := mkSlice (w := 32) q31B q30B q30L (by decide +kernel)
def q31Z : List SliceD := [(22518341739479120,3,[1,4,5],true),(5764695485306654720,3,[1,4,5],true),(365072220245,3,[1,2,5],false),(5570645,5,[1,2,4],false),(23925738092625920,3,[1,2,4],false),(23925738098196565,6,[1,2,4,5],false),(6124988951712235520,3,[1,2,4],false),(6124988953138320640,5,[1,2,4,5],true),(93823560602965,4,[1,2,3,5],false),(1431655765,6,[1,2,3,4],false),(6148914691236517205,7,[1,2,3,4,5],false),(196611,3,[0,4],false),(844437815230467,4,[0,4,5],false),(216176080698999552,3,[0,4,5],true),(50529027,4,[0,3,4],false),(217020518514230019,5,[0,3,4,5],false),(13511005043687472,3,[0,4,5],true),(3458817291183992832,3,[0,4,5],true),(3342387,4,[0,2,4],false),(858993459,5,[0,2,3,4],false),(3689348814741910323,6,[0,2,3,4,5],false),(57421771435671756,4,[0,2,4,5],true),(14757395258967641292,5,[0,2,3,4,5],true),(4222189075169280,3,[0,1,4],false),(1080880403494997760,4,[0,1,4,5],true),(16557098929935,5,[0,1,3,5],false),(1085102592318504960,4,[0,1,3,4],false),(1085102592571150095,8,[0,1,3,4,5],false),(67555025218437360,4,[0,1,4,5],true),(16711935,7,[0,1,2,4],false),(71777214277877760,5,[0,1,2,4],false),(71777214294589695,9,[0,1,2,4,5],false),(18374966855136706560,4,[0,1,2,4],false),(281470681808895,7,[0,1,2,3,5],false),(4294967295,8,[0,1,2,3,4],false),(18446744069414584320,6,[0,1,2,3,4],false)]
theorem q31Zok : ∀ a ∈ q31Z, SliceProp true q31R q31T a := (sliceCons q31s0 (sliceCons q31s1 (sliceCons q31s2 (sliceCons q31s3 (sliceCons q31s4 (sliceCons q31s5 (sliceCons q31s6 (sliceCons q31s7 (sliceCons q31s8 (sliceCons q31s9 (sliceCons q31s10 (sliceCons q31s11 (sliceCons q31s12 (sliceCons q31s13 (sliceCons q31s14 (sliceCons q31s15 (sliceCons q31s16 (sliceCons q31s17 (sliceCons q31s18 (sliceCons q31s19 (sliceCons q31s20 (sliceCons q31s21 (sliceCons q31s22 (sliceCons q31s23 (sliceCons q31s24 (sliceCons q31s25 (sliceCons q31s26 (sliceCons q31s27 (sliceCons q31s28 (sliceCons q31s29 (sliceCons q31s30 (sliceCons q31s31 (sliceCons q31s32 (sliceCons q31s33 (sliceCons q31s34 (sliceCons q31s35 sliceEnd))))))))))))))))))))))))))))))))))))
def q31C : List (Nat × List (Nat × Nat × Nat)) := [(27,[]),(31,[]),(34,[]),(10,[]),(31,[(3,0,1)]),(5,[]),(33,[]),(9,[]),(20,[]),(15,[]),(27,[(1,0,1)]),(31,[(1,0,1)]),(27,[(2,0,1)]),(19,[]),(14,[]),(31,[(1,0,2)]),(25,[]),(27,[(1,0,3)]),(31,[(1,0,3)]),(27,[(2,0,3)]),(31,[(3,0,3)]),(27,[(1,0,4)]),(29,[]),(27,[(2,0,4)]),(12,[]),(31,[(1,1,2)]),(31,[(2,1,2)]),(31,[(0,1,3)]),(31,[(2,1,3)]),(27,[(1,1,3)]),(31,[(1,1,3)]),(34,[(1,1,4)]),(27,[(2,1,3)]),(31,[(3,1,3)]),(34,[(3,1,4)]),(35,[]),(31,[(1,2,3)]),(34,[(1,2,4)]),(31,[(3,2,3)]),(34,[(3,2,4)]),(27,[(1,2,3)]),(27,[(1,3,4)]),(31,[(1,3,4)]),(27,[(3,3,4)]),(8,[]),(22,[]),(31,[(3,0,1),(1,1,3)]),(10,[(1,0,3)]),(7,[]),(28,[]),(0,[]),(1,[]),(3,[]),(31,[(3,0,1),(1,3,4)]),(4,[]),(33,[(1,0,1)]),(33,[(3,0,1)]),(16,[]),(31,[(1,0,1),(1,0,2)]),(31,[(1,0,3),(1,5,1)]),(31,[(1,1,3),(1,5,0)]),(31,[(1,0,3),(3,5,1)]),(31,[(2,1,3),(1,5,0)]),(9,[(1,0,1)]),(31,[(1,0,1),(1,1,2)]),(9,[(2,0,1)]),(31,[(2,1,2),(1,0,1)]),(31,[(2,1,3),(1,0,1)]),(27,[(1,0,1),(1,1,3)]),(21,[]),(9,[(1,0,3)]),(5,[(1,0,2)]),(31,[(1,0,1),(1,1,3)]),(10,[(2,0,3)]),(9,[(2,0,3)]),(9,[(3,0,3)]),(33,[(1,1,4)]),(33,[(2,1,4)]),(31,[(1,0,2),(1,5,1)]),(31,[(1,0,1),(2,5,2)]),(31,[(1,0,1),(0,5,3)]),(9,[(0,0,3)]),(31,[(1,0,1),(2,5,3)]),(27,[(1,1,3),(1,5,0)]),(31,[(1,1,3),(2,5,0)]),(31,[(1,0,3),(2,5,1)]),(27,[(1,0,1),(2,5,3)]),(9,[(1,1,3)]),(31,[(1,0,1),(1,2,3)]),(9,[(3,1,3)]),(27,[(1,0,1),(1,2,3)]),(27,[(1,0,1),(1,3,4)]),(31,[(1,0,1),(1,3,4)]),(31,[(1,3,4),(1,0,1)]),(27,[(2,0,1),(1,5,2)]),(27,[(2,0,1),(1,5,3)]),(27,[(2,0,1),(1,1,3)]),(27,[(2,0,1),(1,2,3)]),(27,[(2,0,1),(1,3,4)]),(31,[(3,0,1),(1,5,3)]),(31,[(3,0,1),(3,5,3)]),(17,[]),(31,[(1,1,3),(3,0,1)]),(18,[]),(31,[(1,3,4),(3,0,1)]),(31,[(3,0,3),(1,0,2)]),(31,[(1,0,2),(3,0,3)]),(31,[(2,1,2),(1,0,2)]),(31,[(1,0,2),(2,1,2)]),(10,[(0,0,1)]),(31,[(1,0,2),(2,5,1)]),(10,[(3,0,1)]),(9,[(3,0,1)]),(31,[(1,0,2),(1,1,3)]),(31,[(3,1,3),(1,0,2)]),(31,[(1,0,2),(3,1,3)]),(31,[(1,0,2),(1,2,3)]),(31,[(1,0,2),(0,5,3)]),(9,[(0,1,3)]),(31,[(1,2,3),(1,5,0)]),(10,[(2,1,3)]),(31,[(1,0,2),(2,5,3)]),(9,[(2,1,3)]),(31,[(1,0,2),(1,3,4)]),(31,[(1,3,4),(1,0,2)]),(2,[]),(31,[(1,1,2),(1,0,3)]),(31,[(2,1,2),(1,0,3)]),(31,[(1,0,3),(1,1,3)]),(31,[(1,1,3),(1,0,3)]),(31,[(2,1,3),(1,0,3)]),(27,[(1,0,3),(2,5,1)]),(31,[(1,0,3),(1,5,2)]),(31,[(1,0,3),(2,5,2)]),(31,[(1,0,3),(1,3,4)]),(31,[(1,3,4),(1,0,3)]),(33,[(1,0,4)]),(26,[]),(27,[(2,0,3),(1,5,1)]),(27,[(2,0,3),(1,1,3)]),(5,[(2,0,2)]),(31,[(3,0,3),(1,5,1)]),(31,[(3,0,3),(1,5,4)]),(31,[(2,1,2),(3,0,3)]),(11,[]),(27,[(1,1,3),(1,0,4)]),(29,[(1,1,3)]),(29,[(3,1,3)]),(29,[(1,2,3)]),(27,[(1,2,3),(1,0,4)]),(27,[(2,0,4),(1,5,1)]),(27,[(2,0,4),(1,5,2)]),(27,[(2,0,4),(1,5,3)]),(27,[(2,0,4),(1,1,3)]),(27,[(2,0,4),(1,2,3)]),(31,[(3,1,3),(1,1,2)]),(31,[(1,2,3),(1,5,1)]),(31,[(1,1,2),(1,3,4)]),(31,[(1,3,4),(1,1,2)]),(31,[(2,1,2),(1,5,0)]),(31,[(2,1,2),(1,5,3)]),(31,[(2,1,2),(3,1,3)]),(31,[(2,1,2),(1,2,3)]),(31,[(1,2,3),(2,1,2)]),(35,[(2,1,2)]),(31,[(2,1,2),(1,3,4)]),(31,[(1,3,4),(2,1,2)]),(31,[(0,1,3),(1,5,0)]),(31,[(0,1,3),(1,5,4)]),(27,[(1,1,3),(0,5,0)]),(27,[(1,1,3),(3,5,0)]),(27,[(2,0,1),(2,5,3)]),(27,[(1,1,3),(2,5,0)]),(31,[(1,1,3),(1,2,3)]),(31,[(1,1,3),(2,5,2)]),(31,[(1,1,3),(1,3,4)]),(31,[(1,3,4),(1,1,3)]),(27,[(1,1,3),(1,5,4)]),(27,[(1,1,3),(2,5,4)]),(31,[(2,1,3),(1,3,4)]),(31,[(3,1,3),(1,5,0)]),(31,[(3,1,3),(1,5,2)]),(34,[(3,1,4),(1,5,2)]),(31,[(3,1,3),(1,5,4)]),(32,[]),(6,[]),(27,[(1,0,2)]),(27,[(2,0,2)]),(31,[(2,2,3)]),(27,[(2,2,3)]),(31,[(1,2,3),(1,3,4)]),(31,[(1,3,4),(1,2,3)]),(31,[(3,2,3),(1,5,1)]),(34,[(3,2,4),(1,5,1)]),(31,[(3,2,3),(3,5,1)]),(29,[(3,2,3)]),(31,[(3,2,3),(1,5,4)]),(9,[(0,0,1)]),(27,[(1,2,3),(0,5,0)]),(24,[]),(27,[(1,2,3),(2,5,0)]),(33,[(1,1,3)]),(33,[(2,1,3)]),(13,[]),(33,[(1,3,4)]),(27,[(1,2,3),(2,5,4)]),(27,[(1,3,4),(2,5,0)]),(33,[(3,0,4)]),(31,[(1,3,4),(2,5,0)]),(33,[(0,1,4)]),(31,[(1,3,4),(0,5,1)]),(33,[(3,1,4)]),(31,[(1,3,4),(2,5,1)]),(27,[(1,3,4),(0,5,0)]),(30,[]),(27,[(1,3,4),(2,5,1)]),(31,[(1,3,4),(2,5,2)]),(33,[(3,0,1),(1,5,3)]),(27,[(2,0,1),(1,0,1)]),(5,[(0,0,1)]),(3,[(2,0,1)]),(9,[(0,0,3),(1,0,3)]),(27,[(1,1,3),(1,0,1)]),(3,[(1,0,2)]),(9,[(3,0,3),(1,4,1)]),(3,[(3,0,2)]),(33,[(2,1,4),(1,5,3)]),(3,[(0,0,2)]),(3,[(2,0,2)]),(3,[(1,1,2)]),(31,[(3,2,3),(1,0,1)]),(9,[(3,1,3),(1,4,0)]),(9,[(3,1,3),(3,4,0)]),(3,[(3,1,2)]),(27,[(1,2,3),(1,0,1)]),(7,[(3,2,3)]),(5,[(2,1,2)]),(31,[(3,0,3),(2,5,1)]),(27,[(2,0,3),(1,0,3)]),(31,[(0,1,2),(1,0,2)]),(9,[(3,0,3),(3,4,1)]),(33,[(2,1,4),(1,5,0)]),(33,[(2,1,4),(1,5,2)]),(31,[(2,2,3),(1,0,2)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(9,[(0,1,3),(1,1,3)]),(10,[(2,1,3),(1,5,0)]),(9,[(2,1,3),(1,4,0)]),(27,[(1,0,4),(2,5,3)]),(23,[]),(29,[(3,1,3),(1,4,2)]),(9,[(2,0,1),(1,4,3)]),(30,[(2,1,2)]),(27,[(1,0,2),(1,1,3)]),(27,[(2,0,2),(1,1,3)]),(31,[(0,1,3),(1,1,3)]),(29,[(3,1,3),(1,1,3)]),(27,[(1,0,2),(2,5,3)]),(27,[(1,0,2),(2,5,4)]),(27,[(1,0,2),(1,3,4)]),(27,[(2,0,2),(1,5,3)]),(27,[(2,0,2),(1,3,4)]),(31,[(2,2,3),(3,2,3)]),(31,[(3,2,3),(1,3,4)]),(29,[(3,2,3),(1,2,3)]),(31,[(0,1,3),(1,3,4)]),(33,[(2,1,3),(1,5,0)]),(31,[(3,2,3),(1,1,3)]),(31,[(0,1,2),(1,5,3)]),(31,[(2,2,3),(1,3,4)]),(29,[(3,2,3),(1,4,1)]),(33,[(3,0,4),(1,5,3)]),(33,[(3,1,4),(1,5,0)]),(33,[(3,1,4),(1,5,2)]),(33,[(3,1,4),(1,5,3)]),(7,[(0,0,1)]),(3,[(3,0,1)]),(3,[(0,0,1)]),(3,[(3,0,2),(1,3,1)]),(27,[(1,1,3),(1,0,2)])]
def q31t : Tabs := (q31C.map (mkCut true q31Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,24,26,28,34,35,42,48,50,52,56,58,60],[0,17,19,21,22,23,25,27,29,30,31,32,33,36,37,38,39,40,41,43,44,45,46,47,49,51,53,54,55,57,59,61,62,63])
theorem q31tp : TabsP true q31R q31T q31t := mkTabsP (cutsGood q31Zok (by decide +kernel)) (by decide +kernel)
def q31PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,262144,1048576,16777216,67108864,268435456,17179869184,34359738368,4398046511104,281474976710656,1125899906842624,4503599627370496,72057594037927936,288230376151711744,1152921504606846976]
def q31QM : List Nat := [1,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648,4294967296,8589934592,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,2251799813685248,9007199254740992,18014398509481984,36028797018963968,144115188075855872,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def q31C16 := toC16 q31t.cuts
def q31K16 := toC16 (q31t.kws.map mkKwM)
theorem q31cfg : DagCfg true q31R q31T q31E q31t 281 281 17179869183 30 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,18014398510530560,268435456,68719476740,17592186045440,4503599627632640,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) q31PM q31QM q31C16 q31K16 := mkDagCfg q31B q31tp (by decide +kernel)
def q31P : List (List Nat) := [[16,48,9,24,52,5,7,6,14,8,35,13,3,45,22,44],[49,0,50,51,2,125,184,923,144,1,103,924,57,1717,54,185],[137,1718,101,55,925,926,1716,323,69,927,56,47,1719,928,70,10],[930,41,29,73,931,1721,214,146,933,1722,91,929,250,77,215,17],[324,164,136,199,934,31,147,71,936,935,75,327,87,235,76,1720],[40,148,195,217,19,30,326,253,211,34,945,938,226,223,1731,206],[331,83,941,12,82,36,943,60,1728,84,89,172,340,65,74,342],[68,131,947,181,209,120,233,33,39,98,182,229,122,942,336,37],[38,940,251,329,330,334,212,213,349,948,21,23,86,207,224,343],[357,192,285,289,341,121,11,90,92,241,333,347,81,175,274,328],[361,42,955,245,18,99,1727,958,306,4,351,389,965,352,354,53],[63,1723,140,959,964,219,220,15,61,67,1729,118,949,951,956,962],[203,225,291,303,360,377,46,85,171,292,307,308,356,384,388,425],[433,59,94,123,952,954,966,150,210,244,283,284,300,302,305,309],[321,348,369,390,391,408,28,665,72,112,953,968,971,972,976,216],[281,294,295,298,311,314,325,335,346,359,362,368,373,392,26,642],[960,974,208,282,288,290,297,301,312,315,317]]
def q31W : Array Nat := #[w1,w0,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w16,w15,w17,w18,w19,w20,w21,w22,w23,w24,w25,w26,w29,w30,w28,w31,w32,w33,w34,w36,w37,w38,w39,w40,w42,w43,w44,w41,w47,w48,w49,w52,w46,w53,w50,w55,w56,w45,w27,w51,w58,w59,w54,w60,w61,w63,w64,w68,w69,w70,w71,w73,w66,w74,w75,w67,w72,w78,w79,w80,w81,w83,w84,w85,w76,w86,w77,w87,w88,w82,w89,w90,w94,w95,w97,w98,w99,w100,w93,w102,w103,w96,w104,w105,w106,w107,w108,w109,w112,w113,w101,w114,w115,w116,w117,w118,w119,w120,w121,w122,w123,w124,w125,w126,w127,w128,w131,w132,w133,w134,w135,w136,w137,w138,w139,w140,w141,w149,w150,w151,w152,w153,w154,w155,w156,w157,w158,w159,w160,w161,w162,w163,w164,w165,w166,w167,w168,w169,w170,w171,w177,w178,w179,w180,w181,w182,w183,w184,w185,w186,w187,w188,w147,w189,w190,w191,w192,w193,w194,w195,w196,w197,w198,w199,w200,w201,w202,w203,w204,w205,w206,w207,w208,w209,w210,w211,w212,w213,w214,w215,w216,w226,w227,w228,w229,w230,w231,w232,w233,w234,w235,w236,w237,w238,w239,w240,w241,w242,w243,w244,w245,w246,w247,w248,w249,w250,w251,w252,w253,w254,w255,w256,w257,w258,w259,w260,w261,w262,w263,w264,w265,w266,w267,w145,w92,w268,w269,w57,w111,1229764173535182848,18446744070559908932,1145324612,9838338564826909900,18446744073659022588,4244438268,18446744069616700428,202116108,18229710309516177648,37529424241186,18446744069414636748,18446462599591821312,w220,3377751260921868,18442240478376099840,4222124651642880,18446744073708568560,6148909172203540560,14757382013288497344,3689345503322124336,4294963440,12297829383904668330,14757395255531719884,1085101488764554766,1085102592554307086,281470681804526,18374966859430559726,17289300204493729518,17216961135462187008,1229782938247299072,18446729724223812338,267121196069618,18443647801720373236,280667522924356,1085090450698601476,18446744072564178944,13527612320720289792,18084988019189401800,361699760383788036,18446744073625272320,14468038982841715916,18446744069498798080,281470681807610,18430136796676685764,18446678949120427204,289369521805069324,6147694899049332720,13889330845816246480,3689348814741905954,18374966859431673770,868084281670110734,18432388046735081284,868260890725363374,940421143088401420,18443929259517280240,1082287778378878720,3689348814169243648,6727546665606908940,12295108391841366000,18446687779573198574,225176545455854,18446687779573154884,3472328296261366322,18446727516610624250,264913582881530,13889313185045465288,868082073922176004,868082076785487534,18442521881770743120,18446742975629579520,18398611118241414996,217020505629328128,217020518514229248,18446744073507373056,868082074056916992,3689517697150995660,3688729501932519408,18374967005443850018,12659529142856822446,6148914691236512836,18374966859431673804,18085034379066405618,18374966859414962124,1081724828425326336,6148914690091188224,1085102592369033216,18398892597512044356,12659530246646574766,18442521884634185724,4921383587163161676,18446650207199275680,14757958217511128270,18446687728033582272,18446744073708503040,12297641778301501450,18446462603027808240,18442521884633333760,65520,18442521884634382320,18442521880339480560,18398892576038322000,18389322289388977968,6148914691236515920,3689348814741909552,18374966859431673840,4991470822020695108,16927604859336322798,6148914689889075200,3689348813933445120,18398892597512830800,18389322302273683248,252645120,3689348741727466274,1085102571096313610,18229723503655714032,13527612247705893802,14974415764596969420,18446744069667229440,723401685431093760,14757395259826634700,17361641481391046640,15987178197214940364,17723342345328783600,17216961135462230698,13527612320720333482,14974415777481870540,18085043209519165680,13889313184910724300,868082074107448332,17433981653976477936,281414847234034,940422191060421888,2459809761917599730,18157383382357180416,3692707784110842410,17578661999652631282,17578661999618945264,281406257299450,14757448241684217598,1085102527978210560,3691544363369431050,3691319169644114746,2863333370,18442521884633399290,18442521884633399292,14754017507706732528,14757395259018170316,14757395258765525196,17578661995357664242,1082287799853715200,1081724841310228224,14699973487531982592,16927600444109942510,w225,18446686903399874304,144680345676153346,217017207094444032,12297679264776069666,11038065953290,12659524727630441130,18446736347063384312,1085094865924982792,8608424273594762308,10344636989198796936,8608480567731093504,2459791053040053998,18446742969902956286,280366875213566,18446478056320077326,15453292334606,18441957903887695616,18446744073423159296,17361656934430736126,17433980550169882864,18379751934020157184,18446744069700911104,17361641481374203646,18446462603027803886,16204214169021509358,17216960113260031488,1229782865232859392,17216961135748574958,17216961131453673198,17506054705618485248,940407897409257472,1085088243085410818,3399973773903864354,15987178197214887936,18446731931837002996,18427602680072109824,18374966859419418436,18446462603027760196,5714861512335508548,4919131460931437568,4919131752989196288,4919131756138808388,18446683364346808520,18446517793357509170,55190329766450,18374399485645093626,3617229403222899450,18085047624745549566,18084822448200102450,18085043209586540286,18085043206150566450,18445335603609009920,3689347710935314994,18376374234298842880,3689348814725067314,14757395259809791742,18446462603027806970,18085042135777344000,18085043209603382010,18085043205308480250,18446689987186380494,227384158637774,3689294728218739202,14901859258551110154,17723288258805613764,723618074473451214,4268016110923352586,17723342345328721920,217019414707634690,18446654665375329966,17578572591318409890,18446650250148966126,18446650246712992290,14974414673675275982,14757395259826630382,17361641481391045370,18229725762808512254,3472330503840870962,18302062624226802940,14719113785952750592,3679778446488187648,4283825920,14757395256676974592,6148820869966580940,1431655680,14757170082994847744,3689292520032894976,3689292522896162816,17361376567723950080,1085086035303792640,3689292520605557282,1085086035472222730,14757170082994891434,18446687776709887044,225179408723694,3689292522896206506,1085086038167104170,18375529817958448898,18446555322781750356,6148913587429921876,12297922102227042046,18375811284345290496,18446744069465112576,12297829383887847166,18374966859431477244,18446462603027807484,18229722472863562752,18229723555195256832,18229723555245849852,192062347587246,18420566501437407138,6148825282902295556,12297833797699415726,18443365278771576576,12297829382540406446,18374966859415748364,18446462603027745804,17578660955975578368,868082078149708812,1012758004506692106,18445899584354713584,1084258103216312064,17723341241522189556,12297829383904685806,17361641481391045884,723406143607148046,18422817751495802658,795740797412248074,578723590317804042,18446744073507434736,4281597696,12297829380182376448,18446556426588341316,18446479160126671884,18446742977633897472,858993408,12297923206033633006,723401728448138766,187647121223406,18446727516610624764,1080880403495784204,280375465148364,6148820867675931716,1085086035472223244,18446742978479521536,1085086038706080972,3435973632,18446462654567350284,18446744069415370764,18446518884279202608,18445242875265067690,14754017559246326988,12297829383904362490,18446744073709551600,4222189076152320,15987177093408349404,17216956720235866858,18432388579311026112,13527611216913742522,12297829383904688890,14757395259826633980,2531904945526088226,9982941644041390216,2314887738431644194,18446744072901086412,3486502092,3038278428746457634,14703351187253283840,3675837796813320960,4279238400,12297829379778150400,14757395255733780480,18446556426588344400,17216961135394876138,18446687779573186752,13527612320703494842,18446518897164103728,18446742978240245760,12297923206033636090,14757394966909865096,4294967210,14757395404996529390,14757394674852088900,17361641524088074490,17216960843404471978,18446744072850557952,1085102579686248204,4294967244,17361641532678009084,18446744069414584524,13889313391069151472,18446744070273577728,11574427697041940650,14757395258967641088,3689348814741910272,1085102592571150080,12297829383904690090,14757395255531667660,17216961135462239436,4919131752989248716,14757395258967623816,18374966859414962090,9838263505978445004,18229723555195318512,14757395258967638208,2459565876780933666,723401728464980490,4919131753275540548,17216961134316941038,1080880403495980800,18403677745132797798,18408462892752436992,1230026879504871150,18446742974484254976,17433981649681510896,18379752007034601216,13889368375240487666,18446744073490530304,18446744069633540096,1085102536736575234,3399988067555028770,795741853974203136,18446742995672760068,18446744073709487108,18157382304320453376,18446479112882032388,1085102545326509828,205608674441984,18446742977347566336,18446668967616428976,13527612273475697584,13478071921648843520,4629771817551151344,5714873606963416900,18394107449893519104,w91,3906369333256140342,280590213513010,14829734551337422080,14468597526158821578,361971296806238970,18446742974282138880,18376374255773679360,4268069944043453184,18443929280992116480,3689405108878272102,14699992179229646080,18443366318153662450,864705422307626240,1081724837015260930,17578099036814177264,18398892229013877504,18389322302271651584,17578658688199160048,14974412466601062126,13889326431128841966,17578658688367587568,14974412463906178116,17578658688367590138,13889366167762041594,14757183328101336068,14974412466028399820,13889326430724607180,1085102528146640650,17578658688232846066,14974412466062085838,281409120567290,14974412463737750596,13889326431297269486,1085102530841522090,12370168820871703296,18446742974248452864,18375811297230192384,18446742978290774784,18443366322448629504,6148933455948637798,1082287795558747908,18398892597508701952,12297828652614925056,17361641481188930544,1085102527944524544,18446479095702163212,1085102528146640652,18446744009284989744,18446744005849068336,18379188980643214080,18446744009082926064,1085102531380498380,65530,18445336677350768640,18445055228143927290,18446744073709486092,18443366322448564224,868926498987248652,18442521884633355600,18443929280992116720,12295014589755621360,18442521884633346864,12297829382473056250,12297829382472990730,14757395258967654396,14757395258967588876,18383974204700688162,18394388924870295364,18374966859428528076,18386788954468450082,18398892597507915520,18389322302270734080,12297828652412808960,14757394382844841728,3689349325843018666,3689349471871906764,14902075596053860044,14178673910622766284,3038287224839481890,17578661999652631536,18394107449893519308,18389322302273879842,3689348814741949644,18398892597513158468,864704322795998976,18398892597513158480,18389322302273879856,18429010879589711820,17506321826831397618,17361653575766309872,18085043166586338288,18446475797167279872]
def q31d4 : List (List Nat) := maskRows q31W [1,0,7,195,82,4,69,243] [1593,1611,61,79,1496188163,3508,3526,592262]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l4 : LevelN true q31T 4 q31d4 := levelStep_fast (nl := 0) (nx := []) [] q31cfg (LevelN_nil true q31T 3) rfl rfl (by decide +kernel)
def q31x4 := toC16 q31d4
theorem q31n4 : 8 = q31d4.length := rfl
def q31h5 : Array Nat := #[24647,128079,53424,22705,51347,524407,147579,296093,14495]
def q31d5_0 : List (List Nat) := maskRows q31W [1,0,2,4,7,10,6,86,12,3,82,69] [49294,102542,509243462,1122668558,143,1548311,1185288261,2156048453,367898693,283457,422027,897165,199,61575,65537065,65538083,559865938,1552443,91193,92211,1577019,173099,174115,540727,1597539,1581835,173833,174851,996633,997651,2969615,125608455,724144151,720691214,1626198,307003403]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l5_0 : LevelN true q31T 5 q31d5_0 := levelStep_fast (nl := 8) (nx := q31x4) (hExpand q31h5 5 9 32 512 [0x1264e0c1da4990584359385dd60,0x105ffffedfd18d33f463fefaffef5,0x401401795e5cece72e,0xd8cd8d42058dd8e6a10afab1dafab1ddb6a31b1eb1bb1fb1ca399a366c76c838,0x983b77fd44f6ff05]) q31cfg q31l4 q31n4 rfl (by decide +kernel)
def q31d5_1 : List (List Nat) := maskRows q31W [2,0,4,1,6] [3586279,1548007,3561671,803769,814233,3060377]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l5_1 : LevelN true q31T 5 q31d5_1 := levelStep_fast (nl := 8) (nx := q31x4) (hExpand q31h5 5 9 32 512 [0xd1ccaccccac932b665d665db6db76]) q31cfg q31l4 q31n4 rfl (by decide +kernel)
def q31d5 := (q31d5_0 ++ q31d5_1)
theorem q31l5 : LevelN true q31T 5 q31d5 := (LevelN_append q31l5_0 q31l5_1)
def q31x5 := toC16 q31d5
theorem q31n5 : 42 = q31d5.length := rfl
def q31h6 : Array Nat := #[370433,2672387,468487,59145,2049803,419343,402463,131903,4195167,394351,1508727,1516927,115855,75159,2680729,1947,444063,845475,108453,2713766,567463,411055,361911,10169,2656187,181951,427215,2647511,1124059,42719,1025511,1181167,197887]
def q31d6_0 : List (List Nat) := maskRows q31W [0,11,4,9,1,2,7,5,6,3,10,8] [500081,547632,440230437,604709,603041,2499377,283175,249943,868495,278671,438415,3087,799759,1419,62603,249935,483855,217167,53455,53327,168079,86095,65583,94255,363,61547,254103,868439,66583,95255,1363,62547,168023,56082,172777525,68726837]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_0 : LevelN true q31T 6 q31d6_0 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x3919999117df0f7f73331019019019019fcbefbefdf7,0xb7b2a82b8e32b8b7efbeb15c715c55c63358102664fabef,0xe637a32fa8cffb37febfe8d51294a52aaa42a428a7cc,0x31294a4a92ccc9b6acaac01022aaa6daaaa62992b295652ac04ab01545,0xaa2d91e15955959a5256556508124a92806806cd2444081252243f565,0x180d5577dd594366cc2490c3ff555555fffff0fd36f7,0xeeacbf98492aabd4625550811ef56556555555524954a54a5555558,0x18081222116e1314204ec2b2c124aaaf655903beeac52c,0x725207d58a15243549f66ddb76dc35495150d95815895277de52,0x83befb820ab06626d4815495625493bb3322213297faab1556,0x13b9df72aacaacac0a9cac0a9caacaaccd292ab2ab6656b546d40340366,0x144490408644d6a1d55955964a932059a488999294a52f,0xf920faab433783e0aab02cc0a72a2d13e496666,0x1f6556556ffff6666fff549556ffef93e4999dc,0x72158a1589ef55655656256245b260f7a4aa52a52a72a72ab4ccccc,0x733116f32221527b0aad104c1ef49556ed8056d5,0xd6d6b5936a5294a49b74f4d4ca28a933145bfeaa29ff5a935,0x6bff4d4dfff5fff549ff266762118a6010310accacdd,0x1e92a94a954d322222116e22145a23bd269bb5ad6b5,0x14db94bfc9aad8ab9d321c6967d5b2eddbb76edd2501901b9c55c55c59f,0x2b0b995f244447fd57d57fffc7fc999d]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_1 : List (List Nat) := maskRows q31W [1,0,2,4,5,23,3,6,8,7] [60039,11226631,625757,274959,69061,54360389,275983,276813,626767,76690762,9049358,627983,8968219,383007,8968339,9021635,383127,628935,8320015,23599,679,36923,77883,66615,384079,131271,19503,385103,94263,32830,63519,629791,38967,384047,131239,630839]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_1 : LevelN true q31T 6 q31d6_1 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x28b704df7aa52a54c993262afcc88845b8826fbd57faaf14f51,0xcd9b72e0ac32b1aa421c5dbb76eddb5aedd569585befbef4e475f7a725d,0x2b52a9f11366dcb83dda2e5c4e4739ce59a11b9739cdf7ff,0x16f6badfbefacccdf70c35654656666465cc65556077,0x3baaae6656a0862223ce7038015ad6a1d5551380443,0x115804e0d696596596c96c9551551551551381381fa5627bdefbb989c2f580580580,0x15804e04e072abdf7a70babfffbef5ff1fa615501199ddf76,0xb33331207b99998f26fccbdef781cc0161,0x46d6b5ad21fb5ad6b5ad611b58204df7664f55506,0x5999541540440a7ae66663a64ccc739c05cecc666,0x16df7661e738cd72e0f39cb481fb5820455da7579a755d,0x1a755d44601611b5ad64abb00b004ab550a7016b5ad60167cf6,0x6c1026fbb327aaa833332a82a808814f5ccccc7cc9998f,0x17bc0bdf996b3e7b58204]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_2 : List (List Nat) := maskRows q31W [2,0,1,3,4,6,58,5,23,76] [226710,179606,632199,385303,9511,40355,94287,32859,33879,38991,36958,77918,66639,632863,174127,40043,39565,8749,9773,174637,40617,18681883,127310867,12466536467,13537795107,159322139,175151,386079,219183,633887,283695,634911,220207,75942941,104621,76569629]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_2 : LevelN true q31T 6 q31d6_2 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x4048000584a7034e053e005846d6b5ad611b5820466df7,0x2cc3ce733333398fbb67f333327c0811f8fc,0x10812d6ffb58204bb4eaf34f769eea2300b08dad6b00b3a7,0x6d6081005846d6b5ad6ffb5ad6b5ad611b58204,0xb36fbb30f39cccccce63aed9dccccc9f0204,0x5d8ec0811f3dad99998f993331ef781befcc406406,0x39cc7a1bd9fcbf32fbefccccce63eed9fccccc,0x67c0811f8fc666f66e7a8d7ff286666fffff,0x1fffccccdf7df76666cccc035035cccccc51b,0x3999eca38ccccdedec7fd627b88b791998f51bc,0xe6138f887bdeb13988ca1b36fb86a9598a9599d51bc,0xe77b97e5efebdf99beecdd549666f6f51c66ff,0x81eaa56662a559fccbf2fcc6ab3336fbb355abc,0x3ce3e2221d14439dd881f1f51db973ff9ca4e8,0x187514a97fdcffb8ba3452d446a8402a54900bfffd5d68]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_3 : List (List Nat) := maskRows q31W [1,2,3,0,6,29,30,4] [830963207,1719055,16754315,16752155,159631,70351887,119,55979,71727,31543,11567,8619,9775,159887,40204939,55327,9389,16687,160143,33055,2824719,71199,7085,12605,6973,61271,1128263,51927435,2135,2391,33111,50007,9121109,5026645,61527,160343]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_3 : LevelN true q31T 6 q31d6_3 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0xd257588575a2952ffff751f5fffffff151dfffff,0x1fd76116e22f88bef88888d28f4446b5d88fff,0x86a3bfe1ffdcfb9ca29528a147a23514900a92016a8a5a8,0x31aa3307e520fd366293a21d46626cd24d984d9a29528,0x1a54b510e739535c9b3983e1fa6cc527443a8ccff6,0x2dffaa3fd9a52d4511aa235a8889483f4d988,0x180c1cc66ff1fd75efd26cb9ced51451450eef68,0x34768a1d46a8a3513d0ea510ea1d4a93a21d452a5a,0x753ea952769daa54a8a54428fc46a8a5abef59b59b5754df5754df,0x6a32194ae0fdcb9290c78ffea2644446a288,0x1d46b5dbef437438406406d6b5abf545f7df76ee93675ad6a8,0x68d51451451da28d51451abefa5a88d514a96b5ad52,0x1a5ad6b544511aa2357df4514514754828a28d51abef]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_4 : List (List Nat) := maskRows q31W [1,0,4,2,3,6,13,68,5] [16185,111163,89073167,89024569,321055,64399887,32071,8855,4102727,4098659,5783,64401431,15265351,6807,4843633,10903,321567,88635,322079,322591,44623,32388111,52887,44687,44575,44559,323215,187,7835,323615,17735,324155,17763,44147,3000130822,17051957774]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_4 : LevelN true q31T 6 q31d6_4 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0xd2d446a8402402a4e887514a94a5f2f151dffe7ca5c,0x18a54b94514a8852188e52e452a514bfee5ce50d266,0x3fe0fca4b672990000075ad6d6b583f66ff0ff5d,0x93fff527ffebffae93111a845b888e98,0x6098d6bb11fe8cbfffaf0fc3f0fc3fd50b672f,0xc99a5296a52d4194ab294be46bfa8e71983,0x10fff9a522e73486e4dadcd6b8a45ad6b599ffcff,0x7ff9cfe500fffffffebb321f1dbefbe35d88,0x311a880b11eccccc0fa8effffffffebf5df,0x2ccc3ea3bff72e739f75467ffc7c1fd7f3fbfdf,0x3f5fafebffbffaea328750ea1f87fc0fc31fff,0xff39c0f81fb337ff3d9b9ea47ffbef3cfca2bc,0x6bc465e7861f39ea47ffce7ff119788ca187ce73f9cf,0x7fc47fffffc7c7c7c7c7ffff5dfbaa33551a,0x1fa88d6bcaf2aa2f5ef8f83fafe7f7fbc5241ff,0x3fd1d0f34a4bcea937fff1477ffff9fffcfe735c,0xf39ce734a4bce72fa2fd6b5c522e728a28a28e514728,0x1e7549b9cbefed1ca19bffff5ffdd7400088ad43,0x6ba888befa54b4aa9ad6b5ad6b511a7cfad69fac,0x1ca282500d00d9890812b5249277dd542b5550666,0x16249cccc4a94ab662589c]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_5 : List (List Nat) := maskRows q31W [0,4,1,2,9,7,5,10] [27560787,16179,57691,74523,11581,77599,29499,77403,10060346,30351,25299,56519,4116423,118000839,56775,56975,118182215,11356199,11356943,11354669,7171852102,26174,56126,44093,118368271,563176717,2030326029,118554383,25147,23613,82207,8251,7820087,15264567,72239,72495]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_5 : LevelN true q31T 6 q31d6_5 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x12500d00d9890812b524925582b55606666249,0x733337df7dc92733319998b6666661c,0x7309403403ad492496666df7df76666cccc,0x7fffc9273330927333330e662a6e61,0x38fc38f54d54dcc7bc9ccf666f662c7fc9,0x4955655657f57f2652ffdf72aac4924ca4a8aba449545,0x1249a925558924f8001e1d3ab27652329b349,0x924ac22c2004ab26699a6692492a30b08a4ea509fe9560252,0x562e9d62d61034650c3465a60d3f4434a4e87f2907eae3064652548,0x2a912f94a5ad7ca5a83e7ca8a7fffff83afff,0x75d3060cc888888ec6b51aec40c83f9483,0x7d74e25294bfeaba9294a43fea9c23f322529489,0xffca44ffc4124ca5297fd575652ff881f,0x5f1beecccd4f4e05541ef73a62b26639ce03d739c9d7d,0x3dee6275aa8061f0166b9739cdf7948ca6cdff249,0x4994a52ff2652ff882733fd9a529489,0x32919124cd9beabaabbfbeea90baca90a90abaabaadcadcaadf2f5616,0x1f5605505505609b3652ff56855054e5501ac84657046e5c1111,0x835158654e54e]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_6 : List (List Nat) := maskRows q31W [2,0,9,1,7,4,6,22] [22839,7312528169,44603,56379,9759,58415,25655,58671,48182,42839,43095,59447,163387,72735,44862,73022,73247,86559,4175,2795791,48439,48551,86951,207,3983,10039,45115,45371,28503,10071,45147,45403,88111,86459633961,5335420664616,5313772117513]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_6 : LevelN true q31T 6 q31d6_6 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x3bef366ffefbca5207fc1f9904920d492652,0x6e5c2249334cd335541540994bfc924955b79,0x25ef25ef887ce4e67fff924ffb37f9,0x493bef366ff93296603efc94a52ff7aaeca52,0x640fbe3fffd999bffff33337df7dd58aaac55c,0x3998cccd999998a539999d529ccc506c7e661,0x4e3f31fd39984bdfd7f71fd7bf337de526,0xb2ab4a5366ca6b312ccdf3226fcdf9bfffe9b6add2,0xca52561f07e6755c1e4bde4bdea9ca9cf9def27301,0x3524449044448924ca5297f93297f9,0x26209241a9222482222f12733fc9f,0x7c97bffffdef2731559e497925ef7bf5a,0x15692fe3de5e5e9ca9caf2aac9ca4929ca9d7de9029cbc3d,0xffcd9beccdbefd549fff6f6f666ff603d66f,0x3fea92cdfdff258f5527fc0f7dbff7dd9a7ff,0x2cdec7fc0f40817998b12492abaabbdeab42b41ef7bd,0x13def4f7a493debd52a6cdf9e7fdf77e63deabaf,0x38a9cf9b35ef949e9e9fef4f47ab43def4f41aca57046e5c,0x11106a2b0cf4e954accdb1f871ef55d7bf31ea944be7,0x33bce662cf3deabb98a9cf25ef887aa73e754e7bd5a1ef,0x14f47edb445f3aa75f7aa73d539ef5684e97ff924ffb31,0x124924a7ab89bef4f54f54f50255149]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_7 : List (List Nat) := maskRows q31W [1,0,2,4,3,61,7,6,5] [106832925,327711,41135967770,328343,147607,148373,328735,59932821,329367,4126795,75855,55121483,35768589,4185615,108036111,4165191,115279,4118859,4118603,2992319051,330011,60975,330287,111,122927,330799,331311,4655,99887,423,7975,108750351,331807,61079,5644311,17499285]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_7 : LevelN true q31T 6 q31d6_7 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x1b9713d5c1868ca188b35cb9ce2ae07bee1aae333357337,0xeeab993aabdf7a74bb3293a21d466223452d446a84024026,0x5b9ea3bff72e7b7ff3f946662032031ce63eed89,0x1befbefcc9d55efbf32b5277de52ff2492652,0x669336e5cad4449249ad49df7ad6b5249,0x126b524926a24efbd6a224924d449,0x3bee26b51124926b5277deb5ad49249,0x652ad6693377deb524927d14e995a959c9fa6a6ff,0x32953535353494a87d59f8acfcb5ad601611b5ad601611,0x36b5ad5a93366dc11b82aa8040b08b706b5e72b5,0x11a822222aa822aa8aa823c1ad79cb5ac188d86d6,0x888dad6b5ad6b2aa2aa72d6b2702705ad6554e5ac98f6016,0x804c74c7a7016b5ad666df766e72d6b39dcccb39d6,0xdac9d7ccc406406b21bdad6b5a8b516b5b96baad2ad2ad3c]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_8 : List (List Nat) := maskRows q31W [1,0,2,4,3,7,6,5,28,19] [388159,16981,183343,49143380,69987924,20053,82643540,29043284,389263,8288299,302127,303191,17230863,108647,304175,37255380,305199,8495119,483222543,665631,390287,184367,96824343,8235047,283680903,484681751,134046759,11563,33178,34187,185391,185643,668043,23835,371,668827]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_8 : LevelN true q31T 6 q31d6_8 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x2337d4a9e497bdef2b30ad2ad2785ef7bdf5194ae5c,0x885d93a733332d9cc7ddb3f880c80d99ccbbce3dfc,0xdb399c24f00ac2f39dcb6731f76cfe203203727cc,0x1ccbb75e06d802a2218a522705536e52ff94aab093137252,0xcd9b72e0aa84c4dccca54a93a21d4662ebb333331ff,0x24e66661c7c42ec1bef879399294d9bbef5550,0x1989b886f7552111937d11aea6f840976eaa426fd4669336e5cad4449,0x2493512446b511249246a0862218f03,0xf382372e73802a2218a5227054652b970924449,0x19d53733315355349cc54d54d54d54d0a14954d54d2495545545544fd,0x2a249fa9489c0f7b953731c9c3b3d5376cc24976c4d6236,0xefbca5fe4d7b15991769c000566a7bb4f7511ab5b5ad6,0xca534626dcb958818a61ec0cc8ac446fbd62b5,0x69a9aaa935aac526e56b6b5adbeecddeb375526b50bdcc,0x39b6cb1599b6ce0aedb32b5b5ad6]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_9 : List (List Nat) := maskRows q31W [0,1,4,2,3,5,25,6,59,111] [669751,14174231,21598355,34087,671015,8595,671799,19735,9619,11791,23631,8395,36967,77927,391199,667,392247,19535,393247,317967,318991,32877,672815,673839,391247,715,392295,674919,675943,676967,393295,9419,23899165,24643599,26876951,56654871]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_9 : LevelN true q31T 6 q31d6_9 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x1ad6d6b5ad666df7af39cccce63aed9dccccc,0x1afdad6b57ed6b5b322332367773252b5ad6,0x59b7debfce666acee666654441df7ad4441a6,0x8d308d3777dd9bbd66ff0bdcccda22fccbc9,0x5c15db6608dad6b08dad6b5adbeecc142b305a6,0x88854f5cccdb6a6ccdb670576d980006d4e069f64f866,0xb36fb8f39c66b97079ce26d8292e082220834c082141,0x20edda8883bee235a88834c34c234dd55d44757644755d44755d,0x288c236b5adb5b6db6e5ad6b5adbeecc142b305a61,0x442a7ae666db53666db382bb6ccd96436d8085d93e2528,0x300828ca0ed0236b5ac236b5ad6b336fb8f39cc,0x73398ebb67733332ea23abb223dd447ba88c236b5ac236,0x36b5846d6b5ad6]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_10 : List (List Nat) := maskRows q31W [1,0,2,4,3,7,6,10,5] [338975,93271,339727,46709,340251,33877077,33965653,159791,160343,340511,341275,341787,160855,342047,161367,342559,343071,17735,343639,29786127,8602127,41063,5624359,25315925,95375,162983,344095,50347,19623,55723,55467,116875,8232619,37606059,15677067,117931]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_10 : LevelN true q31T 6 q31d6_10 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0xb36fb8f39cccce63aed9dccccc11b5ad6cc,0x39b6d33336d9c16fbc46d6b5901901b398ebb6772fc,0x397df7e66731d76cee66664a536b1377deb115,0xc5357b1599199b772fbf36d9ddccdf766e8566,0x2ddef42f6b5b5ad6a54a22d6b5ad49dcbefcc66,0x59b7debce72221d110e77623fffebf5f51df,0x1fb9739cffb9739c554d693f54493f621ef76afbfaefff,0x7eb526b5ff55f55ffffaffff9333b11113261,0x4e62a52a54c98abf3222116e22209cc55feddd5d376e9,0x494064063ad6b44df7df7d7c9f1aff89249,0x955b8263b1a55b88e931a249ffb973944a52,0xca5227fc924955b8263aab711d263449,0x27d6c163114d20c927fe52249ffffffff249,0x7fffffffc927bdef4927fffc9249,0x2a31e5540a95c29629694ffffffff1152e111ea97ccef835,0x3fff21f912ac9d]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_11 : List (List Nat) := maskRows q31W [0,1,10,4,2,7,15,6] [21311,17975,86063,59199,59439,10831,10919,59695,21159,38703,46939,18267,60239,38735,215,3927,6039,48687,60471,47163,6959,81843,47283,12711,7079,87839,88351,88607,89375,14159,12367,916883,91195253785,4371958553,4330536473,125626651]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_11 : LevelN true q31T 6 q31d6_11 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0xaa848c2b829729588f54c15c2a2208e0e56b510454bc441,0x2a583df065294891f99dde54c265294a52ffff,0x126bf3209ffaf8d49f1ffd747a4c44c8,0x333b1d3104c05d742f623fffffffeaac9291,0x12ac9def5593b104f42c47835ac87e5290febb5,0x1ffff1ffe706b5127ffffff5ae893ff5,0x7c6a4f8ffeba3d106b527ffff5a55fd13a,0x279ad6a9b4b304e893ad6b47a7bdef4aaff49,0x79aa6e93dd1ef7bd333a4f7533a4f747b5f,0x127feb5948926a2488d6a224924818,0x8154a855b9b3623f5dfd46bb1d4d788d95aa29952bf5df,0x1f94b51aec7535e00c445f7c26b818d76200e80aa501,0x1024c47749fb3c46b5dec44c826226447498,0x535f5d88db699a98a95dd6baa624c46b5dec45449,0x88d6a224924935ad6a492490003c9,0x924861924924ff87e1864f87ffae87d,0x21a3286193ffffad3def7bb57deea28a2ed3abcd3dda7,0x1ba88cabb4eaf34eabb4eaba88d769d5e69eed3dd44666ff14c7557557]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_12 : List (List Nat) := maskRows q31W [1,0,2,3,4,7,12,6,8,40] [152719,11319311,33165,31353947,235643,85117,71791,75273307,43571,238715,84531,330807,16919,24087,679,15911,16589,189495,56777,49609,19661,50633,28105,123166,124183,129724439,24632343,503285775,18405771271,64061455,61811773,52133935,394303,339087,693279,340023]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_12 : LevelN true q31T 6 q31d6_12 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x5ce72abba84df739c9d6aaf451750dd01901b2ea6fe665dbaad376edd,0x1bb76edd5695855321533534930b2a429aa998e2eca9b29a6c3d6532321,0x1fac87e5f223f1fa894aa3fff5f94891f,0xeba23366efbd561958d522a24923f5a92227c9,0x7ffcac32c3124ad8f924ab1aa7124df7a61c2b9eb5a,0x49d689311105521538926fbe9a23a492b3fa,0xab4956956924e893ad6b4747475aea4a76a3366dc,0x1b83d81da39c278995ce735ce1e709406406e739a,0x3ce6b9cd714075ad1585d2c2ac2924eb4987dbbabb749,0xe91379cd269eb575570eb44a03203735ae69346eddd6b5af,0x1fff751fffeea01a92224ff8f912491,0x7c3f4e289d55e7a274e101ad53a8953a524007ba9dd43a81652b,0x20761d9baa58334a96d29e227a33279e7153719ee5ca27,0x679e7a2226cddf7af768]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_13 : List (List Nat) := maskRows q31W [1,2,3,0,4,6,7] [10145179,14059,13029031,63093147,42671,1784091,86943,87071,3358237,87199,19247,10471,7538727,7556775,87327,29359,87455,87583,87711,23983,87839,24173,42861,42983,49439,7729055,6519311,6516879,88015,16975,88143,88271,7660191,43239,88399,88527]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_13 : LevelN true q31T 6 q31d6_13 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x6a2488ffbba23b4137de4c6ceeffc43e8,0x37df7df7df439ddad410c44479ce06f8888da27,0x18d9dd88661fd747ee5ce73fd9bfd35a89483f,0x29c50cdfe3faebde9249c4e73b53cf450f8888da27,0xc6ceedf7bde80c80ce73b57ba7befbdef4924e2739da9e7,0x5d403fffffffffe0ffbbaf88888bef8d9dd,0x18807ffffffffdddffb9739c1ffff1f1ff,0x5dd772fbe8a19bfffbaee754a733bdcc7bdfdc,0x1c8888cccccc87bfb3cf999999debfb98f,0x2f7f679efbc1df7f055bd9bfffd4cbe6755bc28152e533cc,0x85054e02e633330380e0104110454bd4d01cc0217301,0x20e6333377a23b6db6db6db6db275bf69e7d95c02ba7,0x33b82a75a75a72a72a9ca9829c275a6b26b275814eb4e5db67bd5395393d1ce73953af,0xdf99999def7bdcccc4ebea75edb82081803d8888,0xc511a80bae85edf7be2223689e3677621f0f8,0x2e7c4444510e739ddbef]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_14 : List (List Nat) := maskRows q31W [1,0,2,6,7,3,15,4] [5997,60871,4943,2796615,11975,11855,99127,72031271,4292487,4292367,128838291,87101,26253591,8855,49303,95007,45855,49467,49723,39711,99375,177455,177711,177967,47391,30782,60990,31007,99631,178223,8735,61743,99887,49183,95263,8648471]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_14 : LevelN true q31T 6 q31d6_14 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x2f7f7a4b9cf27a5c5ce728a7a9d7fa8a7ff93a,0x1ff07fbffaef39cd13c770e8971738f39c,0x1e927b51ff1f2489222f7eb5c712f3a,0x125c5ce76db6db6db6db275ecfda79f6ef5d3ceee85,0x3def42f42f40859e7ef7b3b9ca93def7bd13de85586f,0x3e492e3de85568ef4f493da893ff5aff9,0x12492fda79f6ef5d3cfb6ceeedb5f788c46b61,0x1ed606b366dc11b83d814d781194b7dea1764e954ecc,0x1c88bef7bdead0f7e66cf88bef276d9c153a76ccc,0x1db69999b6ce0aedb33322332367773333368,0xc5f99792e0aedb333336da6666db382bb6ccc,0x736ee5f7e6db3bb993ceb00b00aaf3cf3cfd4e59e79e79e7,0xdf7df3ce9289293cf3f679e79fbd9e7ecfb3c9bef276,0x3b382bb6887c4446d13c6ceec466446646ce,0x1ee63e22236be22f25dd887c4446d13c6ce,0x7b10f888888bef9e36776200e80aa5137e93f6f4d7,0x635aef621ef7bf5ad39ce775ceeba677aeedfd,0x6fea4a24a77bdef7aa63aef42f7afdb6da233097854e9,0x3b4c853b8888888ec413a88db5d88276d9cf,0x2eeedb3a1dd]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_15 : List (List Nat) := maskRows q31W [0,1,3,2,4,6,7,8] [63662155,178541,178797,179047,179303,95579,3115519514,4913172243,6879511,6879767,6880023,10343734291,14324759,13237787,131225615,4601449739,131411727,90671,181023,90927,181279,37038,100247,100503,3575063,39079,8959767,3562519,26535,3565083,8962331,41531931,29099,66458909,66645021,12313133]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_15 : LevelN true q31T 6 q31d6_15 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x3b6db6db6db3b6d3bafda79dfb6ddeba79f6d9dddb6,0x7bb666ddccdb677731fb4f3eddeba79f6d9dddb6,0x1eecf8888889e3677622a33499b72e562049,0x2492492598d47fcb3101611b5ad6016,0x446d6b58443f4d94d9110fd38938ad21fb5ad6b5ad6,0x36fffb5ad6b586bfe3e1f887ce0887d9d3a6b5,0x1110c5292030c443ebbb117df13cfdccad6a235,0xdcb95acf59f8f888bef873bb100862372e061f01,0xf38f7f7b7df7de7a49756a0862223ce703ff,0xfff2866df7ab579ce2ae6662ae59fccccc6666,0x1e7a9e7fefbcf3fb7fd3ff28ff6666df79ebed5,0xff39acd59fccccc7f3333330594f5981166,0x166df79c4161fe71999b82a3a3fbef3ce8cac187c,0x79ce0b29e822cdbef3882c3ce7155733332ed9fc,0x2fe666666333372aa7d5e6fbcf3b333061f39c,0x78cc8cb566df79eacccd5e7399999999cc75d,0x36771dccccccc]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_16 : List (List Nat) := maskRows q31W [0,2,4,3,1,8,18,70,6] [24751119,33943,24645647,363039,201271,74391,183895,28311,363551,20658717,97871,98091,5681195,17945103,78415,78635,60055,215,93847,435,7859,123951,186967,364125,364637,135196175,123983,365135,200285,200797,17463,99129,99641,79667,61739,122155]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_16 : LevelN true q31T 6 q31d6_16 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x16e33333356bbef3ce187ce7395afd6bea795151d,0xfd79f5eddad6bcaa8bd79c6ab330a9eb3263d59b7,0xef3d6bce70477dc30f9ce7030ea1a9f5430431111,0x3ce703ad7fc46bcaf79ca88fb30ff39f5ff,0x23fcffe87fcfe73ffffff5faa287061fff28,0x166ff0ff5d7bf4a16e73b545145143bbda286666,0x1e7a9fffefbcf3b3337ff3f94337fb36fbcf56,0x2ccd5fe733333333356771dcccccccfff,0x3553fff1ffa7fe87fae8d7c47d87db9e3d1f,0x3ce7d7ffc79ffdffe739ce735ce6b9ad739c,0x1e27df13ed3ef9cef39ceeb9ce7febfe8465ff46553afff,0x1fd5020b3088ff38cdbee3ce719bfd9b7de7,0x47d87f9c6ab330a9e835e701f53affffd7ff41,0x1fd759bfd9b7de7ab33357f9c1a88223c11,0x3d1e7383ffe3fce0618888a8927de66731d76ce,0x79999999ab3b99999999cc75db3b99998f,0x5fa4f1739da9e7a28ccd59dccccc]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6_17 : List (List Nat) := maskRows q31W [2,0,1,6,3,33,4] [11260943,1199,66443207,50519,11111,30951,12201415,50647,91551,35362063,91679,14473359,50463,66721943,91935,11309583,11055,50735,30767,30895,92079,25007,12201359,12241039,50591,92191,92319,36944027,92447,67280327]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l6_17 : LevelN true q31T 6 q31d6_17 := levelStep_fast (nl := 42) (nx := q31x5) (hExpand q31h6 8 9 256 512 [0x5efd27939ced4f3d142aa6955144b4a24a25ad693f53f53ed3ec30eb5,0x8218888e93efa1b35f78a63aaba74800c443a7d27dd6a35,0x411111e88e93efbd01d01ded380ef69f5d66bef66,0x75da4e8875198aa8ace948948aa89faaa89fa9c0948f7b9cebb989c2e,0x73336da6666db382bb6cc9e7bef5575574e94e95da85a0a2952,0xad052885a0a279e75579e84df9df1111b44f1b3bb10bb7a,0xe93f749f69f69f6aa9a4fd4fdd27ea7ee95013f53f7bd4fd4fd7693f53f749faaa9a8,0x615534aa8aa9ad27ea7eeb5ad6b49f69f69fa9fa9fba4fdd2a0a7ea7eaaa6bbd,0x53f53f749fa9faa24aa9aef75abbad6b5ad6b5ad77bdef7bd,0x7bdef7bdee950bbdd77bd73afbeeebbd5575579d55e79e7,0x3d4e59defd69da739ddeba296a952da2853b88d46a8,0x34a93e296d10ea295201611b5ad6]) q31cfg q31l5 q31n5 rfl (by decide +kernel)
def q31d6 := ((((q31d6_0 ++ q31d6_1) ++ (q31d6_2 ++ q31d6_3)) ++ ((q31d6_4 ++ q31d6_5) ++ (q31d6_6 ++ (q31d6_7 ++ q31d6_8)))) ++ (((q31d6_9 ++ q31d6_10) ++ (q31d6_11 ++ q31d6_12)) ++ ((q31d6_13 ++ q31d6_14) ++ (q31d6_15 ++ (q31d6_16 ++ q31d6_17)))))
theorem q31l6 : LevelN true q31T 6 q31d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append q31l6_0 q31l6_1) (LevelN_append q31l6_2 q31l6_3)) (LevelN_append (LevelN_append q31l6_4 q31l6_5) (LevelN_append q31l6_6 (LevelN_append q31l6_7 q31l6_8)))) (LevelN_append (LevelN_append (LevelN_append q31l6_9 q31l6_10) (LevelN_append q31l6_11 q31l6_12)) (LevelN_append (LevelN_append q31l6_13 q31l6_14) (LevelN_append q31l6_15 (LevelN_append q31l6_16 q31l6_17)))))
def q31x6 := toC16 q31d6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31n6 : 642 = q31d6.length := by
  simp only [q31d6,List.length_append,q31d6_0,q31d6_1,q31d6_2,q31d6_3,q31d6_4,q31d6_5,q31d6_6,q31d6_7,q31d6_8,q31d6_9,q31d6_10,q31d6_11,q31d6_12,q31d6_13,q31d6_14,q31d6_15,q31d6_16,q31d6_17,wireMaskSize,wireBankSize] <;> rfl
def q31h7 : Array Nat := #[3221567,862335,2894015,403711,1055231,134226559,61952641,61493891,16405125,14242439,60902027,9589389,15422095,60701343,8204991,469759,1581951,3417087,599167,3099779,61164679,60834959,12139679,60568767,13535,12072191,2305343,3554639,60636511,210303,2960831,3290591,8994287,61033971,4607479,13063673,61363707,61298173,10769919,538143,3751471,60769847,61232697,14046779,14112317,9657918,61693503,929407,60503711,3356351,81615,6766303,1455871,147215,3622679,60968731,13852444,14835485,5986079,9453359,4542259,3690295,6637375,339839,3155967]
def q31d7_0 : List (List Nat) := maskRows q31W [0,2,3,4,1,5,11,55,6,9] [90830875,90841147,414783,90831903,125239,6091807,415807,99020831,136503,150639,150575,9423,487,416831,216127,33979,39095,8599,417855,37053,66743,19615,9623,419127,30815,10435693,10431567,14695,11897,62589,54397,59963,8795,11883,11881,63085]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_0 : LevelN true q31T 7 q31d7_0 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0xf7bd8ef7bdef66ef66ef7bdef7bdef7bd8888,0x623fffe2221dddfbb3bdeec88887777ff,0xffb7bbbbbba119777ba22269abae230c20703,0x1ac75d63d5bc1edf11a656bba2b35988c2308,0x31102d5b67ecf88d33c294e1d6ef7bdef7bd66,0x58b1ef756ffff6771eac3ffffdddf7ef74,0x5d795ad6b5ad6b08424256bcba11977d339d377,0x5f71e991e694d3475afbdef7bdef7bd888888,0x311decd1347b7ffff7ba3eeefbd631d780863,0x47180a367fec9abae6e14a70140a2205021085d,0x7bdef47d189843619d48bd5ef7bd13a11a77d9d,0x3dd9bbbeeb5ad6b1ac61084611e8fa08e844e2,0xa11a77ddf775ad6be0b5f0aebaebaeb885176bae308,0xc4477bdecb6483165ad6b8ecbd9575d75d71111d,0x7a846fbdedfa8f26fd4792b5ad7861861def7b861860b5ad7d,0x3d8ef7b1110b5ad7dea11cef7bdef7ab5a11d5ad7d,0x5bb2a11c6ef7fbd66f6ef74758572a11dcad7a2d79,0x421d32fa3ad75da415d631d73444db34fff6d9b2b,0x38615f0a53861861844735b9a1ac758c5861856218f0,0xd73444db3ff60ebac7c294e118602c3088108418,0x6d1100830d0c3140e331914445cc210841,0x3608439090d40d4188230d295041087391096b7,0x2ef977ca1197725e7792fa397bcf25f2eeef9,0xe5df3264f277ac63af010c638c26889b67fec9ab,0x1ae6e14a7014440a04210a2d18a22221a1862,0x607198c8851021084210b272222b84018843,0x11529505910b391096bfb81fffdefffb7b79,0x1f57cff2fe5edff732aabbbf35f472371211a77,0x8c6eabaaf3bc97d1dddf414955dddd6b5ac34,0xd026a6877a8e8479df7dc7c380d6b5e8b5ad610c97,0x325d6bef7b87708ef7fbd8c3bd970c1e2223bd,0x7bd50e595437777f8f695f0b46186185ad6aeb88,0x311a37fe186815afbdef763333373a11fef59b46,0x3feeecddee9b56b5af8642108421d16bc876874,0x843a673a6d5ae2baee8babb9036d76babaffe5b96b8,0x6221aeb9aec7f755ca041bb335a2626ebaeab72041d6ec6,0x28106bc2bc30c2230babaff09705ae224646190904424008,0x14772d8c1aed15d768af65abaebb5bffeca6cb5c462,0x1c56b58164784836b9957998c81c26044d34d35a26d9ff2816b,0xe2ba22e9105ac000008edc0810750632041ef7bdef63b1d,0x31dfeff540ea3aeebf5fbd85121208517fa80a277401534c0,0xc444dfffe64644bbbbf7bea2c6788851200caebf,0x3f8fe16b8ba2e8c50d0d18fe31fc663334c4f3b63f,0x3951200c424315dd17570df1ed18fd09142123c7f0bcc656802a6,0x37444cdaead8fce3fc7f8fce544a2cb5d7355baadd9b9459,0x5b54248c849756d5b39c7e849b1fe5093c5d15c575c62ff47750b,0x5718b0c23143212888c5119e7647759]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_1 : List (List Nat) := maskRows q31W [0,11,4,5,3,1,2,9,16] [27295,6815,10911,29903,4295,9423,4823,3803,7899,16012319,7838751,16010327,16009307,58431,24127,27182716,58943,127039,38007,23163,27192956,5935,30061,29999,40511,84031,4919,3899,7995,4131437,4098663,108607,34879,54847,4131375,4098599]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_1 : LevelN true q31T 7 q31d7_1 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x6baf1575d78a2317a129fc5891dc2d6836b120da8c58b16242558b162,0x141b481c3173e24774a2408908ef61022138455354d66bacc82408111095a12c,0x50222044aa81110225d723bd425b7dbed5aa8ee31c47718e55abff1156aad70a28,0x1888424718bfe10222d7118a308c308263143212e88,0x1c5119e76ab9ba10055d1115d7ff8ff12d775d8b16baa3bd,0xe2c481071463fc7fcf8b1fa8bbdec42128c5118909547fffb423ae,0x14259084b91d73be61dd005200a9a6c51113337fb323ae28eb91d723ae,0x9751289dbfbd475d891d7627c4a276f425ec84c3dfd9dd1d72131,0xa3ae7426575d18a316bad5c51745c848f12057401534d131290649,0x388e2c55d7cf8bf1212fc5f1156aad7def3ebcfaa1246e76e7,0x1abcffeee8168f3940b44b1279f9fbde740b58bd097fe277,0x3cfcfded5aab5f1fc7e3fe3d093051dd051dd636355aa8ee91dd71e71f9e3c9,0x2124f1b8cb5f1f8c84c78fe3eaf1fc7e3fc731cab8cb5ad6b5ad6b,0x3c7ad79ce72849c390a89deae725444242124ad79,0x5d0993bd5cd5788902044ae415a3c488478851e21acd7594088811ee,0x1b91e22047ff8847897d5aebae0511ff1205ae2314441,0x988e7647899ef7add6ef3f7fbdd754789cffeee49,0x27fff177b2bad6b0af2be3d72ad7c7f1eee8f111e24b29,0x249e371b8f795d6baebc3088c1024c61f8575ad7102,0x114408420d76b575dad5ecb5c84ced6b7ffdabad6b,0x8ac8ee85647856b5855798210855cbc55d76e2af671710ad6,0x229141195dabb482d56403af60ebb5dff6c16b36b0ec3,0xd5e6717338b8abaf01461f85b05af0c222206388e26,0xf107bdef3f79f9fbdfef75d7ff8b89dceba9ffff,0x11f1710ddddfefeef789d6b5c8572190ad7215ae432177,0x78b8a432132190977771f1710e434a48642fc4eb5cb20aeb,0x1e240936b7171717148a08cc30c2d8461845a2226b44c6d6,0x62d018d5b18335a269ad136cb445a22222d68,0xda2d1ab6366e888c22222222adad75945add8ca2,0x622ebabb576b45a0dabb575daebaeb6b77fc423cb,0x6aad75d711028c3fe2cb5c4444428a09888,0xc556ab966d75eb75b5d502d1d4f4f7a49d75d75,0x375dad5ff7766ab5739e3f8f5e579477c8efb8f38c5656b,0x493c6e371f8dc7f1fc7e349928f2eacb2d5c6ce7395af3c78439,0xe5795e725445656b248439cf2cd5cd5e51116,0xd768888b45acd6ab6cead8d984015111110a24019d,0x3d888ba222222e86868be45f23319666637c,0x37c39ce737c6c6cd6836abc30c1036a0da424281b5036e18206daebaeca2f,0xffa0db951dc2d76baeb55aa836906da13441b6836eaa0da418a8316aa0dbc6418b8612a044,0x50912044408975d5cb5cb112932947704a3b8281110225d75ae965f,0xfe184b2ad75d7828b08fc304088b5e185d0848e22209,0x623569431175aeb57111111156d6bad56ca2d6e,0x1c651445d117289006213486868be45f233198886bae6,0x375f2ebe6506e5d966bae66be1be5f2f872a25165ae426ac84dae,0x2d736737c426f7cca138]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_2 : List (List Nat) := maskRows q31W [1,3,0,11,5,4,2,12,20,10] [19005,53821,9775,7711,15903,419959,169071,94303,32894,443,74995,210110,32958,201915,74939,8367,42047,9391,7327,15519,218231,218423,218175,142399,8495,9519,7455,15647,110718,33917,86127,39007,54367347,65647,43251829,39529527]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_2 : LevelN true q31T 7 q31d7_2 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x311755baeb5d1175c49b58eb75d72135bae88ab56e,0x1ab101418ab0856b0856b88bb24e6d6ceb75d9aa1,0x376621baddd6aebacbaffbbb36baa124d75d753aa05a,0x9275d7540b576a84d75bb540b4cd56a85615a062c6c6e3e4c9965,0x54a90871b8f424dc7f1e8ef91df1c6e3c93c6e371f8c84df8fe3eaf1f8dc7d5c6,0x4215ac210843c78561585062873b432842140839424f9c9,0x545924e76a138ce6ae6aedaf0c2b1d758e6889b67fec,0x1aedc55f0a538618446184471371070c3f0c308fff,0xe1f187e1c586018888ffff1f1710c21087e3bd,0x78838602c30c22021c0518361c5860188886666,0x8f8b8861a50311c4cb5d7690575da415ecc58a5e65ad6,0x51df5b99696fb6b48db996b5a5b4b57992f325970b616c308,0xc5ad1031c40edc431db887b2d2dad2daadad6abcc,0x1905b1c90482d6b575a3bee65ae97988126d2df56bc2d8e6392f32416,0xdad6b23bee6591df4bccb7325b4b2df6dcdb5547896b715b8b99c56,0x1e2e23618d06edaaf338ad85a5b5547896b55b5ad579910a02044,0x509620444089d477dd477c81120df219aa9aa7a7bd3cce62044baebe2139,0x6ad5ff88ab55deeaeeaeebae40db6b7fa044c16b88bae,0x284b6eba2d6826eb909cdd75c837ae41bdadc8f2eaf374aa8f13b2f65,0x32ca4f10e51f463e8d5575d6adfdc52f3399c52a13ae2e2ff,0x2efcdd2aa3c4e2beae55cb2ca4f10e51ac6358d1da23b4ab2d5,0x7891e5a3cb978909d71714993c52f15f56bbedf6fbc4b584356fabbeae5,0x24f10c728d631ac75506fd5abc5c4837d06f84380b0c2b1d63,0xc40eb10f0ae30c058613444db05ffe2d9b075d63,0x3c294e110210822c3014618086388881086388,0x2210835d7860a216185c217ff8abad6b5128842512a2,0x8842c3088aeb88ba2220504e18445d101ff,0xda16bd5aae7bd851447fc20487788514212e88888,0x151433130d55aae7bd10b5d65e2ff7766e7e7965,0x4918d556adfccdc5c4b588556593265e25ac21aa8f125e2,0x659491cbc4347688ed2acbc5c410ad6b584590ed0878821,0x43c410e7248c79cf16d1576ac75ec1d78b15ad6ab6,0x1e65b89025dac3b0eaf338b99c5c428b44462c56b5aeb6b6,0x1e241c1636059adad876e21e6d2daaf338b99c5c5fff6f,0x6dcffff6d7fedc48386c6dadbfffc76e21edb4f6f,0x3ccef78b8841b042147668eced6b23b3b732dc4812ec6c8eced52dcc,0x6c3b710d025d2964767cce2e62d68f42c31a3d0b5ad6b5ad6b23d0,0x799860f861843e0f183e12e183c4446eefbf1d965,0x1e3bbd29bfc7b4af1111b222d6b02c8edeca2d418ca2,0xdad11b2d68805800b23c2d418ca2]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_3 : List (List Nat) := maskRows q31W [1,2,0,3,4,5,66,57,11,72] [420927,421951,53609503,53607471,11240495,8599,422975,423999,8343,18615,53431,9375,7343,15535,425247,426287,201851,635,32894,48253,8287,274495,9311,7279,15471,251451,427071,8735,9759,7727,15919,428343,429343,430383,6115359,275519]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_3 : LevelN true q31T 7 q31d7_3 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x375ad6b580005b506cfd9e815ac8eee478529c2b88ac76,0x1b0e60026d9ffb2d6e14a70919140ad56d640ac81580091919191,0x166d75e7d79f5d750007ac88f5ffd77d67dd9a464739,0x1c6c6e3f1903163636371f8dc7f1fc7e36f3cfb8d1ddc88f8d4a71a471b39,0x78678673c7e739ce545951673bf2e5b8e4644723cb1200a88,0x62e8401574444ddedd174445d75d75f144837106e3000d7c,0x64646f995128b37c516328a540a775d3205399029cc82b2599029cd69ad2a053,0x140a6004d69812cbb3f678012cbc294e15e18578575e00,0x106cffd8040a7c294e00b800d412a3c305c802a22226c408,0x3336c001b602441239510330802ae86001ae91ba4728372e,0x3986868be45f2331960213b6427806036732284f647284fae,0x189a6180031d803182eb5b5000084ec0088476e8edc08ede6,0xcdc019e1c2d9e1c019cdad9d400cc8e41988eeadd,0x27bd3aea39751ebffaef3ebbebaebaebcfaa05a06a84ef5,0x83540b4cd2322be3c2b0ad61c6e3f79e7dc72ca3e3529c6c6,0x3c7e3636371f8d8dc7e3213de3f8f476fc7e371f238d9cf0cf0ce739e3d61,0x85615ac2a2cefcb96e3951e18d020e739cf2427d9ca3b7cc8f2f,0x3ffcffcfcffffffaebffc5c4838d0719d753fffe3e2e2,0x46838e79d071fa3c3ef78b88528a5e6ca8f2259651091e423c893278b8a5,0x140a251e423c835279ea0f8b887c6a51028a3c8978b896be6dadc56b20dd,0x1b717338ac84ff8b8aaf338adb25b5ad23cc979920b6cb5a4799691,0x197996e64b6965b4b6b5ad6b6c1591e1732c8f08421584291,0xa05340a922814ef881551e17339932053981302450a048c8b7b7a052919191def5e,0x3bcd70269ad69ad6d9ffb2640a609b8529c0175ac002140,0x4000205302053d408eee479b2cb2884753ac8dfdc52f3399c52a141e2,0x78b67fecde79f7e2bef365965e2944296591964788a3bb28eee5,0x7890a0f1716f3ef3f14bc57de14a70bef170a70bef36510a4506f991,0x26478b8b741bfba0dfe2951e85909fd91e85ad6b5ad6b23d0e65715c62,0x20180761d8000000040ac81581b3ff64d640ad370a5386a0,0x3228f0fb11d8ef62600266ff6914079bdebdbc8a056919140ad7c,0x1aa8f41046208c919191911f130c7de8ceba9978b67fecde79f7,0x1978a5965e291bfb8904671717120e442843e208c6b58cc8ca779e7,0x1de5e2e14a70978a5965e296591978b8b890257040954e0308463,0x2b58ca3c347867741c883937978902571204ae2978a450722401e241c9c4850b8b8856,0xdad8ad8b15ad6badadb8907058d81605b5b0edc4341c16,0x32daaf338b99c5c5fff6fb73fffdb5ffb7120e1b1b6b6,0x3fffe3b710d070da7b7f33bde2e215ad6e6da4321b5ad21,0x36e65b89025d8da436a96e65876e21a04ba52d21e6717316b77,0x2f9ce5ddddde6ccd99b3790a1cfc9bdbef39bc541,0x2f7a60866996b9a94d9ffb0778039a949819b5b20,0x50a1e720cd29a8299]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_4 : List (List Nat) := maskRows q31W [3,0,1,4,2,11,5,8] [40095,69215,69439,107871,69407,108127,29221663,40351,4159,5951,1490743,2793783,9327,19567,69727,108383,23871,16759,36463,36719,17083,24251,108703,108959,4927,1975,4023,10107,12655,7023,69983,70239]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_4 : LevelN true q31T 7 q31d7_4 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0xbcefb5ddde7bf8ea75779dc738e71cb3a14457d5f,0x179eb086b1ad6398009b67feca5102570e14a538204a40956,0x365071d47e48fca7950a263b3d294a204a777dafb79dddf5d5de5,0x544ef7b5d6f3bbbcb2cb2bd28fea2f96570678470,0xc673c2dc2d4a67390529b01ffe0d9b060bc39a94,0x66d414cbbbbbbbbbbbbbbbbd294a6dd75e77,0x1777db2ed9694a53fffff1dbdaded694a53ffff1d,0x3f4a5294a52947e17de17da5f785b85a97d5071d9813025,0x71dd9f2fecc7767d294a5297de14a52fbc386eefbeefd,0x3debef3673335efffbccc541bc6f3bbbbe72f9,0x177779f93debcfbbbefbbf7bd7dceba91cb38d5,0x33fffceaa1459dde77779dde7bf9de77fff6f6f,0x71212fffffff40b575f2e426b56affa0e541ca8168905f0084ec99191,0x13ffffca79f920e6f6fab5599999bbdfff6f66,0xb2899098337fb3332136aacdc9896513213c264644f2,0xf2e5c99b1b93e5f39ce371e84c78fe3f1b19df8fe3f1b8f426f264d5,0x6ae36371e4f1f8dc7a13d3ca79f9191913c6bd7b8cefc7e355c67,0xbbbeefbbba05c777cbe5f284c9dddf39ce509c72cd5,0x739272a2ca13e3cb972e464644bbd5e55dabb4462c43,0xd75d876aed77fdb05ae2c086b6b61db8879b4b6,0x2837b99c5cce2e2aebc3088c05187e16c16b88886666,0x11f1710c21086238a389b8822b62b62c56b5aeb6b6e2,0x141cf69ac09b67fec9adc5370a5382053e6717338b8842af0af0,0x1c5887c43ac758aebb5d78b8907420e898009b67fec9adc5370,0x34a7040ac815b8b8b8b8b8b8bffdbdb17ffffdd77ff17120e9,0x283a48007fffc7c5c43e53cfcbd07377bc5c42c8b39ce2,0xe2478a8f1442baed75e2e2478a8f1480041aea01f1710d1e2d288f178f,0x1e3f8b896baebc3088c2e5aff09705ae219afebfa948,0x18bf9afe0d76b575d295d765ad61b7ffd94d96b88,0x739b5ad9b6b647854a67357988f2f3def590a3779fbce851fbd,0xf7fbdd75965ffff95df5d6597fffe577fbfbbd,0x195dddbffdbfffff9fbdef75d65965ffff77,0x75d65965fff9e7fbfbbd96577eff7f9fffffbfd,0x3ffdd75555fff54eba91ecd8357f79d5dfd557d5,0x55f555fff2aea852355491ecd8357f79d5df9ffff5,0xeaaaaaffffabccf55557f162bfafe05f80bf3ffbdf6f,0x2ccd8b17fdd75fd7f20e941d240026febf8f2bfafee57f20eabfafe7,0x3a3e9cdd2acb2f14b2cb2bbd5ab2f1213ae2e29326594c8c89,0x8e5e24283c5c431ab3ceaf1a79f8d56fe777777ddf777e2,0xbbbed7db55de577ab578b894751cc8c89e218f8a5e242843,0xaaa3a8ead5bf9df0a9530c294c30c58a5790ad6b477c8ef9de5,0x32ad72322ef2cab5c85755e579575e15e1861118548,0x387e0b5af0c1710cd2cb4a444ad286bb5abae94,0x1aebb5c8526d6b7ffd96b5dacb0851dd204bb23c2b732c8f42d4,0x36a55e64bcc95025d78578719028a05140a3857857c6e349928ed11da719028cc0,0x104db3ff60f8701f0e30c6340a3c38c838f8c838f8c8146c812ed69ac0,0xa14ab5a69b65bffedb360f8701f0b0c63b70e3204bb71adcc,0x1b23cce37338dcce3204b]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_5 : List (List Nat) := maskRows q31W [0,1,2,5,4,23,3,11,6] [57293,20429,25547,14283,140111,140623,86747,136923,218207,218719,65239,8767,5695,4151,9279,29247,65655,65623,140895,141407,4727,367,36927,27199,26175,6719,10815,11327,65591,219199,140863,141375,219711]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_5 : LevelN true q31T 7 q31d7_5 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0xad6b0ae5c716b956b477c8ef9de5965971b19de59694c67,0x6575ac352a0434a4b4c731c9655ad6b477c8efa4c9965965c6,0x71a79e59520151201531a59655ad615842147752cb2d4a8a54c9,0x3256b965c6c69e7965a531a596508568fb91f72d74a2d72a9,0xa14b965964a14c932ad72cba688eea5965c6c69e79659692d31a5,0x6595025a04b5cab0f1b8c906a5a2e8be371a4c947688ed38dc63c6e31de7,0x33ee3e1c07c6e371b8dc6e3205140a3c696a543c6e3214de37189df8d3a14e,0xcfc6df71f0e03e371b8dc6e371a4c947688ed38dc6e3719025a04baed5d821,0xd5be8ebac75daeffb60b59b0c74a55e6717338b8abaf0,0x38446028c3f0b60b5c40c74a4471371079b6b5a6,0xd8136cffd9c2dc5c38529c24799c5cce2e2af0af01d63ae6,0x4009b67fece16e2e1c294e12283938b8b8b89ddf6bede777,0x5f5d7ff8b89dceba9ffff1f1710f7a537fbfbbde2,0x5ed15c5ab8889a26b4445ab9b65ab8980ddff,0x7b168b2ed0bd5b1b35dd15c445bbffd89604b,0x1cc2ee89a6888045503214f6605fb9cead8d9ef7bd,0x7bdef66ef66ef7bdef7bdef7bd89811362ffff,0xc558aaeeefdd9def7bdd97e82fd03bbbffffa150f,0x5dddddd0a8bbbdd74d3560aee9a68b4580000c03,0x1ac7582b10f5077c1fd077e214a057582a2eb10ab8,0x8ac854ac2842a7588021575f45ffe2ef62162a8855042,0x2b588400084010842177bdef7bdef7b8800c4c0,0x2d8bbdef7a8178081780eeefdeecbf417e81dddfefd7f,0x54bf7bdef7bdef7bdef7bdef7bdef7bdeb205e66,0x2853dbfffdaab557777ef7ac0603bbbffffa155,0x3eeeefeeee8559ddeeb817566b388185b0b0002,0x8842d41b3c1fb01b3d03c014a057e14a70ad055cd34c81e2b9afd,0xdac82ae69a640f15d758a6d97efffa0ecd9b000e14a7040f081e103c2078,0xa0abbf5055a0ec100025283b14a07aef7bdef7bdef7bfcfaebce75,0x13cfde8b540c22fffff07a15777771eaa47ffffe0,0xfa158dddf7ef54bad6b5ad6b5ad6b52818b1b19031078f0a062,0x15add0313a151777712940c4240c552a29dd4ba15677df71a9523,0x3c6a538ca5d6bb5d111008b5ad8ad100077ffa2,0x1b55b2ed517a831901fd78a2bb5a23b6fffb77b6c56,0x112ea5976c516805b162c5cf8b19038562ae05111008,0x1c5d8fff8ef62cb8ca159885af1440a23130842,0x45690576aed5c82c85690305a0516b5aaf32fdb5812f33bfd,0x3f112df576a8bad024c5711008c5dffec597985a049,0x3118a220589b9da5cd62b576b5ac042b76b5fa8573b6f,0x1ffb77b10bb5442bb6b2d7615aac5a05579821085d,0x3def7bdef7bdef7bdef7bdef7bdef71205e0010a7e2f,0x1fffc5571557777ef7b7e82fd03bbbffffa15ef77,0x2efeeee857dddc42ac55c45a2c240f1d17ff8bbd,0x110962a88580425aefd54021084210aeb817560aeec40,0x62d160000200842d41df07f41df40f0052815d60a8b,0x35dfa803100642078aeb8bf6c8586d7ec200c10bb7efffa0ecef4005d4,0x6a2d03c207840f081e1055dfb7ea0ec100025283b14a07aac42ae05642c56142153,0x881d17ff8bbd10962a8858c425ac420004200842,0x442]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_6 : List (List Nat) := maskRows q31W [2,0,3,4,1,5,24,58,76] [8938011,8937011,8863,5791,26271,6815,10911,11423,9375,29343,87071,3735,6973,11581,4383,220223,4895,87327,3895,3893,5215823,5214823,4099691,3726411,3731563,3726927,3725927,4098651,47223,16495,55407,17019,19575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_6 : LevelN true q31T 7 q31d7_6 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x7bdef7bdef7bdef7bdef7bdeff7bdef3ebaf38a5,0x3ce2ffff777716aa45ffffe8591dddfbdebba165,0xbbbbbbbad6b5ad6b5ad6b5ad6b5ad6b5ad6b,0x50b32062c6c6c6777714b28a5a95257742beeee252a44a6a54,0x54bba16577777775ad766aed5b59ad6b59acd6,0x2cddffe8acd65d997add8dcabb9ab66b5bbffd,0x8a5612ea32ee6b99ad666aad7214f66b9ae6d6ec6,0x1db58ab1084261309ba2fff177b6b2c5510b3884b,0x2b66b08566610842b482bb576ae41642d156d615ad6,0x36abcc6b5ae9799dfefb5a5beaed5175a0496ac42666,0xb77ffb6b2ea32d024b330ad613373a08c976d62b576,0xdad6b90b4dacc817bb6fffb77b612ed510b55acb5d856,0x6adad6155e6084215d75d757757773dcd66b000c26,0x44216b777c1fd077d994a0575dd51758855885642d76,0x113216c15dd17ff8bbd10962a885b4425ac42000426,0x110842177bdef7bdef7bdef7bdef7bdfef7bde7,0x75d79c52f38bfffddddc5adf82fffff42dceeefd,0xf7aee85bdddddddd6b5ad6b5ad6b5ad6b5ad6b,0xad6b5ad0b8636363633bbb8a59452d4a92bba156777129,0x2a44a6a5452ee85bdddddddd6b5da415dabb23f3b0c43,0x36b5aaf325e6563d958ed52baed6b5ad6b0ad510b8dac3,0x234807cc10bbdef7bdef7bd40bf7caa900e101e42055ef6604c0f,0x54fffffa96fef54ba17277dddf7ac63ac62b5843,0x2310360bffc5b364d5d7370a5380840008421085d,0x3def7a3e8fbf2887c4311d48bd5ef7bd13a17377,0x3b3bdef7bb366eefbf7bdef7bdef7e510a5e710b5,0x1bf05eaf7bdef44e85d1dfbdd8eeeeb5ad6b5ac6b,0x11ae514b2887c4312971295222a489dc485cddddf7,0xb890b7eefbbad6b5f05af82d6b5ad6b5ad6b5ad6b,0x56b5ad6b5ad0bae36363633bbb8a59452d4a92bba17277,0x5c4a54894d4a8a5dd0ba3bbbbbbaf82d6be1d64239d6,0x7bdef7bd66ff6f42ededdee8eb0a11d5856b5ad6b,0xad79085c210e997d1d6b8b900544575ffe3f85aee,0x18401511731317463fd5b1fe7bd4015dec77bdef7bdf,0xa177ef7bde9ef7bd88ba2317fffc23ae8475ceeefd,0x1ef7aa6e5373bbbffffa178f77777742f2eef7628,0x62eb89375c4c4445d7575eb77ddf77c423e140aeb,0x2bef3f7bd27add3def7d0bd73eacddeea8187fffee,0x177ffef54baf8f5ad64af2b5ad6b257c640c58fc21,0x56b40c4e85e5dd1f0a06240c58ff1cc714bad717200a8ba22223bd8,0x18ba100535cc853d9998df2e39ce7317444345f2e6,0xe3670c05840a10acc444084c859c4266188430d281,0x380b0c22021881096bb4b6b591e8a15ab5adcc42d16b4b6,0x1bedabaeeba5e623d1e64bcc96fb615ad6b5ac31d75dc247c9cc,0x11084288b5ad60215bb589b5ae42d36b320b518ac3b20e0,0xdb316145c2bae10842086d6b591d9a15db589b5aa216a,0x36b54c747612171b5863b52950361051d98a4d41096b]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_7 : List (List Nat) := maskRows q31W [1,0,2,3,4,5,24,6,89] [87583,11871,4303,220735,18555,39035,33391,109599,9823,4815,221359,20206,58816567,141855,221759,58816031,81071,110111,52287,52285,88111,4375,9527,4895,431,11182623,45798943,3799669275,5277215]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_7 : LevelN true q31T 7 q31d7_7 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x7bdef7bdef7bdeb2177ef7bdef7bdef7bdffff6,0x16666666667777ef7bb3bdd9dffff6f777,0x17666677777742f6eefede85f1bdbfbdfffff,0x16ff642a1fe4fa9f3fcbf97ffb7b2178ff6666,0x153c9ddd02e3ba06242a2ee4bbce8559de4a17b775285c9dc9,0x5ef3c9777cba06242f2eef25031633bc993254bbd631d63,0x115ac218e6100429a6d82fff16cd93575cdc294e02,0x22b8575c2108421440ed6b58638b010a95ad06d6,0x6e42d76b320c018ac3b20e7b66d615ae15d7084216180b0,0x6050854e222042642d821330c421842108b08888,0x114084208842e22202154108910ae42da21031d18843,0x8a94a8210b3708552eb8425afbdef7bdef7bd42f5d,0x1ef7bdef7bdef7ffff8daebc6171b8c27777ffff,0x50ac7f7bb3bb3aeeee2d78c277777742faeeff77a17e,0x107a158ffbbffbdfff41cdfe042affe4fabe7d074ff2,0x3ffed77dcaaaabbbf13ba942caee48dc485cddc63,0x2eeaa16f77550bebcef25ddf452eeeeabc994525577,0x1775ad6b5af8cb5ae9529c6a9c63538c7777dd631f0,0xaf8701ad725e4bad6ba8b956a50b32d6b742e0b5ae542eab,0x5745843531ca8eb5c9792eb5c44d134445c8ed6baf0,0x18c0184db309a3ffe010b5ead8d9fffffffff,0x1fffffffffffff888888ffff8888888,0x31f1f11111111fffedfffff9ca17fce7208,0xd76aee88ae2b88888806adb3c1fb1b67c4699,0x78529c19b56eebd666e9e966661eac366ff,0xfb6a86037d5b766d396738d95f1ebc842b2b39d021,0x1ce73a6f99d0bfe73bee3d323cd29a69c821c30c30ff,0x1ffffffffffffffc30c30c30c30c30c30c30c30,0x1fffff888888888ffff6fffff0850c08421,0x6e96e479b5a053ad056618618603c07111111344d0cda2182,0x2cccdb3f4fd8db3f0c03a050c184210f0d294a07870,0x70c30c22221999ae47a7723d308421c30c30c30c30c30,0xe186186184444444444444433218466608421,0x421430a10870c30c22221999ae47e9723f4a5294c30c30,0xe1861861861861861844444444445294a3321866,0x59a94a5294a52818840151111b22222366c888,0x18888888888888886666ba46e91ce739888,0x3111111110cc861d999999b3943119ce62e888,0x181c40c71031c4446acc0430ecd11a65b5666,0xb0db44304cc31b37ffb6a862776da86199b7dd9b566,0xea861d999b4da1e3c210e770ed430210efb8c3a218308463,0x108694a074431410874ced43119ce99d368432a41becbd970,0x70ee1dc2222222219031b3377d031ff5b67e18681,0x2862c217085fb2f5434838a1f543c30c3bd850e10c644447543,0x3ffeddee183a861431a10bbc6182878618062221943,0x166650c2863821c25c2306c143c34ef6222346ffc30,0xe81776fff6666640c6ca1b7a0646dadb7dbfd9b4,0x16ff6dbecdfa6d]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_8 : List (List Nat) := maskRows q31W [1,2,3,0,4,29,5,30,6] [7471,5183,10303,20543,6719,11327,110623,9279,29247,66079,142367,319,303,45119,7727,7623,10455,20695,4255,142943,4767,66207,463,471,455,45271,7887,111135,49882655,68943,5322843,5433375]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_8 : LevelN true q31T 7 q31d7_8 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x10caee1c872efb843a218b08543431c19c3a385c390ed,0x17d021d339d36bbc77bdec763a8f962308c23bdf,0x7ffe35877ffff50f547cbabbbbfb23e57ef7aa1f543,0x384b84be8f6e358d7d01efffff7b2bbbbba87dc2550f0,0x31aeb1ffffea1fb77aea1ba18f777747cbdea87defa3db,0x3ea1a86f2e1d97b2e118361860a1e0a1c4444468ddf,0x1efe186817085fb2a87d50f0850e10c844447543fff6,0x1ef70c1d430a191085de30c143c30c0310a1b2861f66f,0x31111ffecc8649999999be3e3e3e3d1edfa3dbf,0x1cfe6222222222222210c9c444444672865339,0xe758eebdd62308c2222190c9c446b1aeacde0f,0x599be234cbe72fdd75ee1ac219588c30d61b5ff,0xfb33443eb9432d9cbbc446b11ab2879ffffff,0x7fffffffffffffd9999b4650ffffdb6b6d,0xb6adafffffa1976d5b5f6fdb3a1989f6a199fffff66,0x3ecccccccccdffecccdedededede80f7d43,0x1fdbfb59999999999999999999b6ed4335b76ed,0x17777ebf5dc217c0380700ce866f397ce5e3319,0x19f6beddaededeef3bbbbbbcef2b85d1f2be5e7,0x2fb5e5750de77921c8721daee1d02a1850ce4e1d10cee67,0x142ff9da86533a6543ccf9d36ce86636a19a9f6cfb67777ebbf70,0x210e119cc34ffffb599de77406b9ccfb5e77777,0xbbbbbbbbbbbbbbbba0357777777777777,0x2eee10842eeee108439ce739ce739cedda86676ed,0xed0ca108721c843b50c5843b50cf079a30e81d021be8721,0xed0e810e99ce9b56bae415a404907370160291408f112a047c2b,0xecc2bbedf79b20c3088e6f379a8f379b7d433fcde6d75a3cd408e8f35023c8c48a3cd,0xf501e7502a4444763b10d11344d134688681b46666,0x1fd3d99be234ca1a1ce77ce77aee057800631c600,0x31b01ffedb364d1861844dc014a533c384321a0888,0x4111ab699979a3e21f359ba3e8d98ea75d34666,0x2dcdd10d17379bb1031fffb6cd9bcf3ef2a3cdf97e566fd3d43,0x599b56d74d19999b4d10d1e9a336cdb3cfb79b2df79a3,0x7887cd0e81e6ac6b1e9a69a674cf34e874dba7350d16de6a1a4,0x3cdde7d10cc6fa6f384210f0a53806fb7d0df6fa108438070,0x38699c87390c469b43b76843c34d03c3861c3861c03cd,0x2196fa1ce35f73b506fdf76f365becb7d96fb28721c876876874,0x21e6850d2e81d10d367921a1ced434f9d33a674ce9b744347b50d469b74,0x76e9a70d021e17de6e18447376843cd0a1a9ce74dbc380421,0x1e6a1a9e14e01bef347c43e6842b1ac79ce727273cddbbed,0x3a2199df6efb421c30c30ffffffffffffffffc30,0x1c30c30c30c30c30c30c30fffff888888888ff,0x1ff6fffff0850d504216e2108b316e6ec6fff6,0xecd9bed6dd999b9bb43c41087213b876a1aa0877dc3cd,0x286a78529c03a673cdda10c71444020c43218c88643563,0x79b038cc662051743473623389a239db9b96ff,0xf9663ffffede81907cd61b6d6dbedfecdffcd,0x2cdb7dbbde6ed]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_9 : List (List Nat) := maskRows q31W [1,0,3,13,4,5,2,8,6] [143471,63341,126167,222807,223351,126679,4099643,27199,3726427,24127,58943,37983,23151,40511,8863,9007,34879,4098587,4103739,5791,5935,108095,78545975,2984479,21055,6815,6959,5590063,10911,11055,17019,43103,19567,88663,8287]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_9 : LevelN true q31T 7 q31d7_9 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x8788210e42421da863421a98e8f9a118694d02110721,0x1da1e6843a673cddab587883cd4352108721210ed431c10ed,0x50d60740e810883cd0f373cdda10e43b421d33977ddf7,0x5ddd9fafddfbbbcfc9d8ea75779dc738f6edf,0x55f76c30c30777777777777a5294c30c30c30,0x1c30c30c30c30c30fffff88888a5294ffff6f,0x34a5294a52947bedf6bbed77dc3058d6388889a268,0x746d9fa7ec6d9f8614a5281e14a503c3833bb96,0x588f461b37ffb2a86b59ddd99de779ab9ab9ab,0x3115d7115d7ff2c2d717200a9a2268883117556,0x2d755ce756c6cdd15d78abaeb8c5ffed891dc2d7168,0x18884793111cec8f2731d4015dec4d3022226fffff8,0x1f435d12305dddfb1def63bfd478d11118bfd4087,0xbf7bed8ce2905758ae435e210bffc55d6b5dac8efd1dfa3bf,0x15442477ea884215ac21128f5d0238c75d775dff860b5a3d7,0xa047e6f379bcde7ef7a75d4ffffff3fa0ed1f379c6eeefd,0x3cfdeebafff379ddff177bcd790ad6b321909790ba18f7,0x5ddc721e6a19fe6f346390d29215c856b90c85df9bcd90c8642fcd,0x2eb5c5a22220c5d5d711176adff11a656b6,0xea4b312ccdaa1b0ef5999b56ff7766d39678f,0x24e739c9ce49ce8b58439ce74939d339d34e41,0x10e0811308c30c30c09c30c34962ebabae22222346,0x3ff861a056b889a2268888888888888888,0xc444200a888888868888831110cccd75f2e,0x1be6739cb321b16666666ce50d967399a68888888,0x6e88831106ebb566b90d8b344699ce4f7bd3d,0x166eb368dfeeeda96624b336a86cf56d59b5,0x14362cdab3369b42b5ac2b08561ced0e810e81e3c21,0x84842108490e98d9ced43659ce99d33a6d08701602,0x3186180b0aeb88ffaeb5ae20421046310a2063,0x1c30d15d3410b0c042840911062222190da418d1408,0x1ef61a2234436ba37fc46997730622baee8ff,0x70c16b8ba2222220dd10c86d622e8cc6ada674,0xf11231884ae9a2a86dbbdd75d346666e6e886df9bcdff7,0x5f4e2274d07a7346310b4d39b7d5af4d34e6e9a69cd436fcd,0xf364c9084215ac210843cd5ac3c412108c6112d79,0x39ce79bb76ed0847d1f47d66eb33737fdddb889,0x11b30d99954370cccdcdda358d635842bc876843cd,0x15ac3c412108c211874979b9cf37684316888041,0xc432190886416a3e6c0e331988145d0d1cd88ce26,0x79db9b9b7ff9663ffffede80847cd61b6d6dbf6,0x7fd9bff9acdb7dbbde6ed0d8210e42421da864421,0x6a63a3e68461a5101104220e43b43cd0874ce79bb56bf6,0x7dbe3e3e10d77c47d5fabf9fcfffc444436c,0x1d91b221990dcb333333444444444421b48888,0xc444444444467286eb39cb7ffb12ccc861c9,0x7463ffffede86eda76e5edfffecccc86c746ff,0x16e4dedfa72]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_10 : List (List Nat) := maskRows q31W [0,1,2,3,4,5,13,9,6,7] [847,447551,36987,95327,66671,326077471,70751,51376159,70687,19551,9551,11176015,287807,27771,449839,288047,50539,28011,450623,173179,130143,64701,64697,8286389,97941,21143,106679,40220734,206007,75935,46255,41623]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_10 : LevelN true q31T 7 q31d7_10 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x1ca05c77c939ce50c41ce6742ff9cf2437473a21a1ce49cde,0x39d1f2f9c6ce739ca1b2939d339d1df3a69c9debb62,0x35d788631c573444db317ffb6cd936184dc294e102,0x310d1cd88cc44473b737316814444443219588,0x1641803e6c0e3319aeb88ffc305ae239db9b96fff,0x4b31fffff6f43783e6b0da76e5edfecdffcd6,0x5b97b77bcde59e2108e72739d50cb6720c747cdc8f34,0x69a0b22ce73ae79b9ce99cf3e25adbffcb311ec,0x760dbd0326fb5b76f6655bffd9bd5dad2a11fffff,0x3eccccda32adb5b6fb7b7b73b21bd66ef59b46,0x5b6e9b7bfdfe7fffffefffff7a55d50df6aa923,0x1d9b06dfbf3abbebaaaab7ffffaadfeab7aaaedf,0x2affabeafca847fd0bb37f3fb7abeafa0e1fdbffeab21bf,0x2dce87010e0a1c2550c0321c3555d8db1b6f3abb5990d8321b366d10db321b8,0x556dadb5b9d956e76dbb744388aed438ad8990e30190c03626f,0x3fdeb20e6ff2cc4e8c5b9372f6f666d19b962,0x16d3969c4ee74d08f4e6a1a2e6f34635749d0cc4fa2a871349e7,0xe8fa3e92f374d34e6a1b7e6f364c9d34d347777ddf7777,0x2eefcddaeee796d23e6ed1eddaa3a199dbb55438afb5df96d,0xf376a8fb797277ad025d7608502586ba52b9b399b67fec1f0,0x3c07c3418c61e190ed0e81087390e74dba06a06baf4,0x72871f39d3fff6ad6bd02b0db210ed433610e81a5339,0xe9b7408650843909dc3b50e4043bee30f0e1c0231874,0x108721da1d039ce9b4215cabe369a241d9574a2ce9a1,0x3bcf3efa0c7c03c380c21d3493274d021d34ce74d021,0x10caba2e8bc843b50ce0421d10d28421a502b0ac390ed,0x215ac3a673a6d086a545af4d10e4e9a69250e549d16b0874,0x65d34d27433b3e9a68869b4d294d34d34086bb736bac63ae6,0x39ccdb34fffdbb3670c30e1c294e19cf376f3421b0441,0x908463a52baf39ffc305af39e6ede6876bbb9d75,0x9fffffdbf8e8f9bb47bd29bbed77d75ffe6ed77f,0x1c5def35ebac926fd2872cdfb75d7ef7bde924ad6b,0x2b335fb320a941564d759ea1ccef495acf4ac9250e69,0xa3b8bae4771def7a492b5ad75d75f7a7a873bbdef49,0x12495ad6b5afbdef49256b5afbd3def7bd,0x3dead656b5dc50e7924d75ffdc495acdfa872c9,0x26e24926eb8924927bdea1cc439ddef7bdea013,0xf7bdef7bdf43a1de9ef7bdef51e3dd723c7ffff249,0x5dddfbdef4925dddffffcfbbbbbb97,0x5dd40ef4f7fbde9e928ee646246140ef54a998131f,0x2a7ffffbd52eeeef308cd11308cdb3febad6b,0xe2112488401084215683b8d7580d7b0941dd5646aa0ee,0xa0ec10002c574c6624931188039b60e63ffe66,0x1996b2300c9279fbdef4f4f7fa4ebcfaebcfd,0xf7fffc92effffe3246eeefde9790ad6b,0x2b2b2b2b90990c86432190ad65d0e8bb92642eeee3,0x124721a52425d6b3d8500c4c0337ffff9f43a5d,0x7ae5d0e8bbbbf51d7751e374f7fbfdef4f7bd7eba3b9,0x647bd2a7c97]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_11 : List (List Nat) := maskRows q31W [4,0,1,2,5,9,10,3,60] [20120733,59067,20603,14893099,20120761,41083,104059,34879,54847,375,27231,27255,26231,11383,40031,27743,69215,69727,4719,3710,7806,37271,4399,225951,7063,4367,9503,5007,3998,26804271,110255,52413,112317,88254,33527447,33504303]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_11 : LevelN true q31T 7 q31d7_11 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x371ac9aca078aa4924924d5249278c6ad5,0x2499a6e34d115d664078c874c924df4d5249e31,0x28750926baffc95acf189331334c4924d5,0x51de124d524924a1d32499893313e7c9,0x5bbdeb925ca3ae9191475c8f1bfd1e3124ba3c6478ce81a7fbd,0x49250ea9752a5cf927dfd4bb925cdc4a078,0x126a9249249354a0782a50ea92503d45d11006,0xc63f88cdd0802a22698980463fd5b1fe62e88aebff,0x38fe16bba100544445cc4c0231fead8ff32e3f42458fe588,0x1b8dc6b476b5d68ed6aa3bc83066403b34c6ad512078965ff88,0x19655aeb88ae22b88aebff8403ab5dd0848e22209,0xc020ead2e62269a22ac4d1344d1175580416,0xb02ae73ab63662c802a2269ad16643ad6b62b66d68e7,0x2c8ef320c4005808ef0174d134d11a80988b91de6a04778a2,0x311344d1344418851421d788882622314441,0x188662739249403a500ee3fc7f6aa49aa4924a3dc,0x50ec13104c41287650ed1354d5aa49248ac00215b,0xdd7124920b581a80004026047df5417fdfb7ea0139a698d5,0x6c876ed575d400bfeff26ad5ab54d5aa4d5aa6ad5ab5739,0xad6bb656bbb39ce6ae6d606a0002ffc82ae4080ff39,0x7334d6b5ffaa1dcd7955bfc19ce579cad681072810739ab9cd5,0x3cb20bff3dd75e93dd75ef65d7fddf5e74249aea49,0x4ebaebaf3ea4ebaeb575d75aacd56aaf1fe3f592bc6c6,0x56b93265954a9c6c7e849b1fe3124e363636323bc47784e363636323ef,0xd5bfeffab8d9cad79ce739ce5014af39592bce56be59,0x197281072849f39249ce72a227972ab56af288888021dd,0x1804402232091d5b1b3d9a26ec766514212888886,0x2c8f1d1d7444628ef5a14c17cc3c022221408666,0x5b1cc4a062ce739c4d8d9970acd670c301e03889a26,0xc68db3f67e18681e14a70381c309191c2301e03c34,0xc321de88d222346c30d0311344d1113442120888,0x188666641b68ee506da3b9ce7398888888868888888,0x31111110877a2222221990efb333333672878339,0x73344d1324008888818e0e9008e766c4877d9a234,0x1cf4b1eb14772ccccc7bd23d186dfeaefb5b7,0x166d1b9d9b9d0efb33369b56425610e304210842b,0x2b3bed0ee3d0230d29a643a073b50f0673a674da10e2,0xdd11110cd748c0201881110cddffe904897,0x4125c0a2c65147fffc7c7a3db88c2308ffffff8,0x104467ffff1c023db007390fb23dbcc44402222e91,0x3118461184010f0c02190f14402232cccd8e024401,0x1ce43ab6366222051104c461184408c4321e3,0xc4464648d999839c84926222011117241e,0x188c2308804321e4880446599991fa012028034a075,0xb2405cc6243bb174444423c943c3111008d5a2356479398,0x6e40151100ec7ffc77b1122878a20a1e378ca1e48877,0x31110cd748c444401999b1c0488339ce40d8d9]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_12 : List (List Nat) := maskRows q31W [0,2,1,4,3,5,9,52] [30303,2255,30367,30239,113215,113471,3517,5565,2463,1975,4023,25211,64879,113727,113983,42335,23671,9493839,8315,1492303,10607,10053438,72255,72511,22907,114239,114495,3910479,8559,44607,56383,21599,9847]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_12 : LevelN true q31T 7 q31d7_12 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x1fc484a7ffffdbdbffd1f362d5acd6ffeff7fbaa05e,0x140bdaffffa3e6d51f36bcb59f5fbf51f328b177b344d3740088,0x30d8bbdee2641de715fa5f1497516242558b1443323c7475d00,0x180281899b128b1945f8adf6b5adfff6640bd66d96c56,0xe2b62b62b62b5adadb162c58b998ca2fffffffffff,0x1fffffffffff640bd6643ad6ffff6b359acd6f,0x1fefff5b56d5b56d7fffd0f2ffffff29d0f34fc90f3a9,0x1c559ace2c56b0ec3b62c53026173e2d9f8bf662d9f6,0x3652a78529c2bb4d34d6aed69ad5d75da6d96fffb6c,0x1d96c5c294e1647716b20abe629e629bf4c45ad85ac3b5863,0x36b0c76b23c2b2060e65ac0b55e64455ab189451111688,0x38628c3130c711ced573d27baea79fbdef391f3a9,0x8d5c5fff89543d1bf3cfbd5e7e7e7e7d79f5abcf8b13355aab,0x92bc6e3ce32d6b40c41df1a743cd3e36fb8d4a91f1a94e36323c9,0x71b1903120624778818aad540c481890316355c6ce78678672818964ad4590a070,0x2b5af21dd45c90f3f2e5bee3537e8d0386739ce6ae739abcab,0x6b888843af860622614c39a61cc4c0a190f4c418,0xc64632498888ae2b8270c222b1d758c638,0xfffc4d32d6493104c46118440a2367fec,0x4648f8529c0926b9a6af088c26aeb9b67fec19,0x247c294e04c4444188882498ffff8f8,0x7cc4611847fffffc188cffff8c918739,0x87bd26222051104c46118440a190f54418,0x18cb3330c918694092b5f545087a7b1d88888,0x16626220118a23ffe190f5c178ca1ea887788,0x30621989249991daa0ac9a6b20ac9a69191aeb41595646d6,0xa3c290481056241f43d882b105623b541597dbec8c8c8c8c8c8a3ce479d23232322a023ae42588eb9408,0xc3313d478dd91ec8a3c643d90a021de85010f6a1ee830496650140,0x1bf71c43de0bf418e21f0501406f6f885014079325eb002b98066,0x35d815d7fe807616bbb1212dbae882416b00900000,0x82a82aea04777550459c2ad5c30048e1855ab564646aa08b2822ea9,0x24a08b4116822c00aa8ee2fdbf51dc573573603c0735735682a6fd43de82a5054a3c0,0x282a767fec1e180f8529c31cbf71cbf41760018c60c000d80,0xfff8366c1830c3000f80294a03870c5700087c000020ac,0x3a831cc72bae26c536134d84d5d71184618a314321f188,0xe288cb36247ce10f3b6366222070381c0201100,0xc46767fec1d902b0f8529c356c6ca8a2b9ab9a20703,0xc444d5e2ae68ae2314467662fff6d9b078ac3e14,0xd3873b29cf614487c623bd88804628ff68403af987,0xa8a10974444331311118a1a220b362650338ae,0x1acd662099a68b45875d6466b3ffe66996b,0x580062320287c879029c924e2b888924830,0x36c2c444087cc9248367fec2319011f0a5381,0x4935cc66accd7edfa444e16b60669ab15736cff,0x3b0648f8529c09bf4a1d824dfa87d0924a0f0249e7,0x7fffcf9fff2756b35bfffffc9275ff,0xff8c91edd67d7bd251d9a3b324449251d9a3b328ecc36,0x86c4464a1f524928ecea4f3d4192347674a23b3256b]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_13 : List (List Nat) := maskRows q31W [2,0,4,1,9,7,5] [2879,3655240269,4799,14047,9306199,16095,429647,429775,380447,3647,21431,21559,5439,10559,20415,10047,6975,25407,17343,17471,33215,2079,3007,2975,18111,959,955,11327]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_13 : LevelN true q31T 7 q31d7_13 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x9ef54024f4a01d24087cc9bf50fa13ffe590fb4439,0x3250fa92ee8eb91d744331311060b3150092711,0x1270c2a92822c943e449249354939778767,0x1478dd7ebc43bc3bbefbbc9ce720939ce64f2766,0x1f6f92e649cbc579cd734d5d295d7ff2e669b39,0x622e506d60000908334053502839aeb89aa4d84d36131,0x26230c16b5ae1d0fbbbe285ad078e25af9dd1ecae22b8,0x1ae222e476ab5e18615d78571fff0089a641e40a5356,0xa83988b94188e11c220111b3ff60c0a08f8529c356,0x150735cd5cc81c2ac4708e111135735711b3ff60f15fa3,0xf0a53873b2421cc3bbbc3c3a3f588c230877ffff,0xc6b0efffffc77547ebaef4a6fec8f65fb0e87dddfbd7,0xbc0231447ffc321f885060c3c3bc3b3a3c6887,0xc3befbe2692fdef590fcf7bdef7a82efbdfef7bde9,0x1ef7bd6666ffff66667777ef7bd52052077,0xbbffffbbbbbba1fa777ffff6ff9bfbd9bbd,0x1ef9ffff7ff76666f6ffff66667667f,0x16fef7aa40a40e092ffffedeeffeeef250fdc97,0x1e5df843f9dfefc7fc7fffb7a3c6ff888ec77662,0x18f85305f30f11fff087b63fdbfdbdb1b3fd,0xf7dbdbbfecddef5b121fd8f3898be2676ff8,0x1fffff478d111ffe87b99bdbffd9bf1b923ae53d3d,0x337663312a54952498bf60e398e2804a01327bde9,0x5907992e64a1fe25dd03aaa024a0f441e84938ae2400,0x9249c408046200004049029eff7d009814a97,0x10497ea0139a698f7b17edfb04b77ac003c992e8eb949,0x12a54952a4a1d5502454050103ca0ec200152a54a937201183890ff9,0x130880083a7ffcf7a4b9928804977c5712001,0x1388000120283a4049389df2e0752f9ce7300,0x3189dddc0eee05175faf25c80a9707669bb0a2,0x3261dddfbdebbb9532481d44ef9792ea5df39,0x325dddc0ef2544f264bb7f9eff7fbe4fff9,0x16686827aa2eff9f417bfee64a20225dffcf9,0x13fe84bfffffcfffff9ffffffffffc4877c00,0x50c3e22a0623ffff8a4e241ca40a4ffffffa0e504907a0bd,0x7cc944065072a204ffffeb7a205ffef619a1bbd511ff,0x3ef259dbfcffffffb79666ff66f6ff6,0x1f3ffffededea797a8910337a2076666641e6ca2fff,0x2dc9b97a890987a178624f953e4fa0f5fe4cca266511,0xa80c5b93722a549e4a251722a51041e48827aefd86687,0x7bd7772a58fbb3bb3bbfba977666f677,0x77ddf7793ecfeef25d1d73b9792e5dddfafd7,0x1ebc944159cbc992f126140df779325d4c9441609209288324a9,0x2f264bb7b7bb97777772f8c84c5d0bce3125d0fd49,0x179287edca9725d106c9792883b190f063632188c6c6932718a80a01c6,0x193271903def25df72a54952883e4c9528840c94406a5104193264c97,0x5dfaefd8500c101524fff964422ee5d014a3ae77,0x12f25ce73bee4b977]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_14 : List (List Nat) := maskRows q31W [1,2,0,4,3,5,9,8,17,53] [11174983,269423,163179,875,463,16719,7527,15719,460895,290935,118447163,80443,461887,77502511,80031,58074167,11246647,203323,226367,671,7735,15927,179325,291965,462943,292983,463935,138399,293951,227423,464959,227359,465983,139423,67806,96478]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_14 : LevelN true q31T 7 q31d7_14 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x2eeeeeeeeeeeeeeeeeeee80a5dd0993bbbb9,0xbbbbbf27777739ca8b3951679679150325f777,0x5f72a5492a3a204e48824d715c5711104c44628ff,0x1f89a65acc124e2b89249202492463,0x283d804a01324cd362b892710090039f5249e9,0x3d3aebcfa9d48f51f463e8f5d492024fff9,0x2ef8ae249f3e0f248018804002480f9,0x1f079200124082f49202020aa8f8492a492b,0x959476a8ed74d2a93291a91ac6358d1e023c02649440649,0x12502bad6815d02ba05740ae815cad75502b924acace7272463,0x548d631ac64a0e5288109279ffffcf9fff275,0x1e7d75e7ffeff7fa49d7fffc648d07a6b3ebde9,0x128f2149222492a54947918e23c8c711e41119287f8924a076,0x35279ea0c91e394a2076256b2418892488809,0x902212250771276138800c40000159b576b4d60215b,0xdad36cb7ffdb66c1e2b0f8529c2d8ad6b02d8b162e7,0xe24777545889d84922108021124eba9d5b56e7,0x911275202767fecdf59f724952a4a3ef0a3bb0a3bb,0x49222a49de7de72a4a057e14a7040ae815d02b9e14e0815c9,0x493543221aa49113ba0e5dd0729529018a21224dc712213,0x12492492507bdab8ae2d6b5ac82290eddb99647d083e2d6,0xcd35ac09b67fec1d902b0f8529c1045732af331afd19249,0x8daaa961f7a3d4ecffd9bcf3ee5492a549ab549,0x924a0ec24a0f544283249230e32908d6b1ef3cfba9,0x4f0a5381524a9526ad524925492503d7040f54e03,0x1249230dfb7e846b58f741ea83d7752503d207a40f44a07a24d5,0x354924a0f5288509c571222492418ac0b111,0x1021ff24920000002319014426341ce052024988,0x188144413118461102864401106232cccc3,0x9230e721249c5fffe7cf920c40062fff,0xfff92483fffc648d074827077a4e2b8911,0x492483100188888110092490000000c91a059,0xd280256baf36ae949acb5aed36cb7ffdb66c1e2,0xd87c294e16cdad6cdb36cd299cf3e2a65f57d79f5,0x5b56e7001ddddde771ea3d46a75442bafebefad79,0xe6bc2d6c265ae6d9ffb29440f5c385294e081e903d20f9ab56aa0f9,0x1c7400d54a215c775a529440f5ceeeefabeaea79f5e7d75e77,0x17ebf5fbaa09777777753aa9d5e947f52fea5ed9,0x3c23845296ca096b5b36a52d34d6b666d9ffb076aa3,0x1e14a70ce6af32997777777777777777a5294,0x79d04bebaa1dce7ffffe7abcf5694a51dfaefdbdaded694,0xd29ffff8efd1e94a5294a528fc0f03440ae8262ae16,0x70b5102ba098c76604c2a2057538eecf53fb31dd9f8ed294a5294,0x2815f8529440afc386eefbb559db77ef7afb8d4ce3567f,0x7fe75510b6aef3bba09aab3bce8269f577779dde7ef3a217,0x1ef7bde93dd7a7bfcfaebcffcfdeea831bfffee77,0x1d54ffffdcefdea9777fe73ffe7fffcf7bd,0x1e7d75e7e7fef754191ffffabbeaa75fffd67ef54a97,0x17]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_15 : List (List Nat) := maskRows q31W [0,2,3,1,5,4,9,6,8] [233775,114479,463,8015,20087,23675,90175,90687,57047,20183,23771,90271,90783,107643,234047,234559,65135,51001405,7886909,235071,235583,70447,70303,147503,148031,59562557,82223,82079,236095,82735,82591,16064567,236607,16055863,16052767,237119]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_15 : LevelN true q31T 7 q31d7_15 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x1e7feff7ffdb5657d5feff7ffbaabfffa8f66c,0x8f5fdf557757d557d5d7db9f56ff1ecd83d7f79f5,0x3bf3fffe2fd55ffff003d5555faaa5cb924a9,0x9254a952a4d5d2474aa8f04bb9264a20324a91923,0x15679d5c7279f1c77777777ddf777355dddcb9,0x2e5d49abb6476d57724a8e88109231952510a0d551d47,0x155df8dc69aa549a6a526994bd75c856833aac8d55ad0673a20a7,0xba3b5419cb5bba952b5c856a5d0672eb002b88ae94aebff,0xad7300cd8ae249062000090181405350202940b38e2076ae6,0x35cc81d903b616c2d8e20769ab9ab41ab25105c941e88f0106aa0d540edb3ff60f870,0x47c31c18c681db863883d103b20f441aa81d817616b60006c07ff8366c,0x11f0e03e0018c60e18ae0011060000419da810672059e32d6b59,0xaef2cad06720d5c6c6c65ad06aba20d77476a835506aa97752a69452eb,0xaf8dc6352a134a1a295256b5a0cec6c6c65ad06749441d2506723b5,0xa0ce419ca679d4a947ed447ed452a56b5debcb538cba516b93256b,0x1271fe3f24952a71b1a79d4a953453452a502ca059c731c5959,0xa422521e3078d8e63945d1683564a20f9283551e020d541aa835779e7dc7c380f1c,0xa0cec731c41e883d103b2076bd783c6e306a54df1c9d10c4f8e6fb8f8701e3883571c,0x1c710674944212506723c0419d8e638816502ce2bab35924988ce475d63,0x6b3ffe669a69863a50924924830b61622,0x49d9ffb3813c38529c0926b9ab9893570b616,0x66ae6ac9d9ffb3813c38529c09279ddddcb9,0x17275dbaebceeffffe4977ffff1923de94,0xefde97b615dabb61161d8758ebac6811399604bccff,0x6225bead75d70288ff8b2d786186031c473b4b9,0x19ad35a6905ad640a7cc9ad3025e66cfd9f8ad2df78529c2b,0xe18563aeb1cc004db3ff65adc294e16b62c5cf8a54095d,0x7bdef7bdfef75d65e7ff773aea472f38fffff7,0x2efbfe2ef6575ad6b5ad72ad7c7f1eef2cb2ca1e3f8f,0x4eeefb8e5947c6a538dc7bcaeb5f7bdef7bdef7bd,0xf7bdef7bdef7bdc30c30ef7bdc30c30c30c30fff,0x7fe22221dddffffdbddddddd10cbbbc822b,0x36ae4186158eb1c4444d13468db3f4fd8db3f0c34,0x8510d043c294e16c30c24115d7846180c780a222346,0xffe186815afbd6ef7bdeb77bdef7a5988f46,0x23fffff6f4437bbbeecda37fbbfb77ba3ad61,0x2b5ad6b0ad6b5ad61c84ee174432efbee30e8886821,0x8c61a534c85df40874cbe8eb5d631d76b4d60215b,0x36b4d36cb7ffdb66c1d758f8529c2c2b2083b09041f3042,0x442ef7bde9ef7a3e8cf7c52b0891919f3d,0xf7bd2e8871df677bb3777dd6b5ad656b58d632b,0xca650ca1117246465ca21c77ddf775ad6be0b,0xaf84824120904809249334d5d64924cc398628,0x9385785710626889b67fec1d758f8529c2209,0x1270c2205031d75c4189a626209262308,0x18c05026130c9186940c440a20988256b,0xcb20904826b4d20ac758e604c04158811f64bffe811f66caf0c2b,0x1e14a7095023cb7d]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_16 : List (List Nat) := maskRows q31W [0,1,2,3,4,5,42,62,95] [16509,237631,45693,238143,17015,19567,3353679,173460015,14520429,8891,5819,114751,75839,4255,114875,75963,4251,74076699,9015,5943,4375,91167,114999,148791,91415,6430239,4196895,6398511,4165167,3048463,115263]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_16 : LevelN true q31T 7 q31d7_16 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0xc825b5a4082b1023c825905f6404cd34a811ebad056204795023cb7d9b0c26,0x8ebac73444db3ff6576c55f0a5384473b4b988c30,0xe28669710435d734d5d711ced2e4cd30c8e6aed6,0xd73089334db3ff60ebac7c294e1288449249,0x24924c445ad031124631004c3246241c02,0x1ce211112492492486d60888aa0aa0c9,0x231529511d988889245509256b77795f4723,0x2e510e3b8c6eabaaf3bc995dddcbbb92eabc9,0x32925ddde55ad6b5ad6b586a078d4a94419d25ea20ce,0x1dea3a21d77df71f0e035ae4bad6ba92ad68339d72ae8b,0x6a7189a8eb5ad725e4bad718135dabbad35a6ae6,0x66b57698d8d89efff476235daa2c926bbae,0x35936b77ffa3246ba972f0c2e2872c99ad6989,0x9b910f124dc4926d75715c58dad6b1b1b1,0x2767fec1c40f8529c0926bc30ae635d7599ad6,0x767fec1e180f8529c2eb804dac4920443e4920,0x24927bdef7bdef7a50e677bde924dfa510f1ff,0x7fc925dddccd31bf4a21f9bfffcc41dddf7,0x1ef7c97b5c4d76aeeb1b5ad6363627bffd,0x476235daa2c926bbaeac9b5bbffd19235d4,0x6e5dd75c50e6926d6249b9110124dc4927bd,0x3def7bd2873bbdef7bdef7bdef7bdef49251101f,0x7ffc925dddfbde924bbbbffff9f77,0xbbbb9777ef7bd888888ffff88887777,0x3def7bdef7bdef7bdef7bdef7bd88887777f,0x3ffe7ddddddcbbbdd7560aeec0e04926b,0x38566b3813dffe8c91ac15164935dc0ac9,0xd7624d75f7ffa301444248d7500bbae9a636b1,0x124811111334c02493def7bdecddecddef7bd,0x7bdef7bde98260ffff924bbbbf7677bd,0x7bdd8492eeeffffe7ddddddcbbbf7bd,0x1ef7bdef7bdef7bdef7bdef7a4928888ffff9,0x925dddfbde924bbbbffff9f777777,0x12eef75d582bb89012492027bffd1923,0x2b0545924d7702b2407bffd180a22124635d4,0x102eeba208092481111931002493def7bd,0x1ef7bdef7bdef7bdef7bde924a2233fffe49,0x12eeefdef4925dddffffcfbbbbbb97,0xbbdd757757713712493713dffe8c91aee,0x35164935dd7564dc7bffd19235d4b9775d71,0x1371249b9111124dc4926ebabbabb89b89,0x1249b89efff4648d74a2c921aeebab26e,0x9efff4648d74a2eebae26e249372224249,0x3712421ef7bdef7bdef7bdef7bdef7bdef49,0x928890ffff924bbbbf7bd2497777fff,0xf9f777777dddf7af0af0baeb8a1cf26635d759,0x334d75899a6d9ffb078603e14a70371249b91129,0x49371249]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_17 : List (List Nat) := maskRows q31W [1,0,4,3,2,5,46,19,7] [35396157,4143383,149023,8815,239167,239679,240191,5743,6039,16574,42440239,6767,45758,10863,7820473,42467887,42438175,42437179,111263,68719,31927,61087,31863,31807,31799,149623,61023,60959,351,4703,3707,7803,32927,240703,241215,21919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_17 : LevelN true q31T 7 q31d7_17 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x26ec09c3025110924947a64dd75c49bae249,0x498b8a2258306eb89ef6e26e837ea21e26209,0x2044444b3124a0dc44484e7375d7126eb89249,0xf7bdefffff7bdd9deeceffff9f7777ef7bd,0x1ef7a50e877bdef7bdef7bde924b1249777,0x2e492eeeeee5ddcda6b5a69ad69a6b5a30,0xd91dfa083b2083e6591e655e655ab58c75dad60215bd96fffb6cd83,0x1aeb1f0a53858400084215d720ac96640a735a6b4a814d029cd6,0xcc0965d9fb3eeba5978529c04210ab1d6310a6b4d6,0x660090adcc2b20835442d82fff16cd83aeb1f0a5380842,0x44814eaa3c2477f6b4a8f3099aaa0839a6ab570c2aa08341068899113a083410755041d5,0x1410756ad5ab23224f7b17c8be5f2f971b89288a11de1317c8,0x37c8be5f1113df2f8c0605d75f2f99be5f332cb5a40490575da415ec,0x22b585232c8dfdcde6cb2c8241cde6cb28c62161031e1cd88,0x18810b0c04118e2d6836b0ed618ed61ecb5856,0x357996aa210ac2171572d7857b30af016029197162e2e26,0xb712049e2e20878842123cc47996b0c70214408431a3cc5442,0x884b96558c7565932572cab5ad72ca31cb2922965,0x8a596aca108a514a88a6455c5884214a21747d188426,0x258447de8c5deabbed16ecc21330984258d63,0x4410843909df68771ad630ad6808b211073910821,0xfffa87ea1e12e12fcb1ac6be80f7fffffe59433ce1,0x1477e244528efc48efd1dfa3bf551df88421091dfaa2108421084210842,0x1b62b23ac5440410621085a8042108424758241c1ffffe2f,0x110adcf6f545adf82ef7fffffc4214e241c3615856,0x36b20839ad6d51155ac0445761585696c8382c2b55b0aaf3042,0x88575c200aeacd67158169ad35ad6000088b0000222d,0x440410624106041060d80fff06cd83020781f0a5386a052a456,0x284ced890d78802b85708021084241c0241c18ac0b02dad856,0x38ad8ad8ac00222e0011178808eb04838008eb002d511801118881a835,0x448eb11190907022338368b208342b76b5adcc44696b3340ad16bd6,0x1ca083158564106820f99610842178adf6b5adaa22ab5afc44696,0x3ccd96ff15a7b20e1b0ad56c2abcc10842ffffffff,0x3ffffffffffffffcf6d6dfffe2b73db9edcf6,0x1fffff446a2d6fc15f9acfafff7fbffffe29d11b09070a237,0x3d27a8f0901e4d54088b00820e699aafffd5668ef637bd7b7,0xd5477ea020834106820ef8820d113d54799cce655ab56af463e8b888b54460211,0x247de8c42ef7a266de716e21095ab5442aaa8b982,0x19511c084b18d62e2225288c84227712a88d842df71896b,0x5621896b0884210a5ab5442945555aa254488e0421204b,0x3c1025f01204b12c6358b88894a2331089dc4aa23710b7dc6b,0x2b188556a885555109ddf8ebf1dc25c25f506358d7e5,0x7fffdde57de94defa83c6fb2f0b70b282837e604c09506fecf,0x1d9f52a4b7de14a7010ab1d63e16e16aaacc0984216cf,0x1d9e3ac75885c294e07b0a6111ca228f6]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_18 : List (List Nat) := maskRows q31W [3,0,2,1,4,5,19,6,8,7,96,103] [336479,65631,94303,719,62031,430623,664095,75838,73965,1933375,2335,2223,63535,270679,385367,77919,477,461,430367,663839,159863,454887,159975,1200191,733247,1204319,1937471,1941567,1204255,70715,46139,54331,87099,1945663,1208383,1567]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_18 : LevelN true q31T 7 q31d7_18 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x3d2d89b123bc6ffffff3e7fcdf1a45aa9249,0x3ffe7cc944744fffff29e7e4a54f7bfffeca549,0x7cf924df1a45aa92493fe4f250942e4a4b9,0x1724a9526f86ae647355dc92492a64944744f2,0x19f94eeeefbde7ddddceefbbbbbbb9726f99,0x3239aaee4924f251f928eeeeeeef7af5f22f4557,0xbcd7a604c0bc88ee7509bdbef3bbbdedddf78ab7a26,0x2004cd7bffef336fdeef79ddddef5f1de7509ef5e,0xb8c711308cd308cdb09222492492549,0x463595952a4a3f091aa652492218ca992511d12b,0x12b59404b95ac569ad362b5ac0b6b6c58ad358136cf,0x7f64d6c5370a53862c5cf8a597a31f45ce26111f7a3,0x45deb6f38b711245a9249012b18d619441,0x88eea8b71ad6312d7911244a492492816782059,0x780902c8902c958c6b0ca2088eea8b71ad6311249,0x4927bdef7a3e8fa2efca2f57517abdef7a27,0x288f1dfbdef7aeeee3fe8c7fd1ecef65555fd75f,0x55ef7bd564a23d55517f7b3aaefffde815657cf9,0x496bf99524927fca9447c4aaa55e431bc9777,0xbf5fb26595e4c9792a5e497df77de489f7dfbbefd,0x1dde4aafde8c6f2bcaea5c8c6374478abaa88f5d11fc97,0x325120147828f048a5428328911c2b264ab2c99329524464a23a2aa23e,0x1324a916eabbee2de4bbeeac97779ddde769da5,0xcea4ea75779dddf63ec7716e31ee2944c7511,0xefdeefbbf7bd7df713baaef3aaee2795eb5aeb,0x1ad6baf620cf5cb2a9752a5067bbbad6833d6b5896b1ac6b,0x44b419e2965129752252271223f77775ad6b5ad6b965,0x4751631d163e0b5a0cf965954caa5067a95325067a240419f2679d6b,0x56b1516bad025daba526b01120dad34db2dfff6d9b06b,0x563e14a70b204bb55b732c8f3294abcc97994409735c09b0b5b0,0x1a5367fec996b9a6a52605c0c400223b00017a94d414,0xa059777138852f38bd516b785debbbbbb89de94,0xbdafbc2dc39b4a5eb0ad4a4d604db3ff670b2049e1c294,0x3c2af325e652fa0bb81e071030b616a500010a94d80f,0x7fc1b367005ee1352936a0a20577777777777777,0xbbbd294a73ebaf3ffff8a5e715294a7ffffe3a2,0xeb7854a528efd7ebd294a5294a51e30aebb4d6,0x335734d5cd845d6baeffb23e85af5bb1901fd75dc81b6d6ff,0x32dcb5e185d74d6b4d86175c890aebae411572041d6ec640836c2b,0x1b57688b0ec3ac7b2b1d5e65aee2e67ff15b8b896baeb,0x442baeffb596bc308818d1f4208ce2e2e2e2ae2b8b5ad6,0x105800d9ffb07640ac3e14a70d418c80febc30ae6aeb9ad6,0xecffd8340a601f0a53802eb58004486000104501020ea0c64083d,0xf7bdef7bdef50455d7edc890bfeaa3e877411534c0bf40890e6ff,0x7fe101e20528dddf7ef7efdc67]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_19 : List (List Nat) := maskRows q31W [2,0,1,3,4,5,49,73,6,105] [72220703,99631,303135,121358398,121354271,167215,11831,487487,8727,18999,9759,815,304191,69757,8197207,32891,13677,91259,23647,8527,19551,40299,488511,305215,85619743,8394807,306207,17567,11423,489631,490655,38047,28831,307359]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_19 : LevelN true q31T 7 q31d7_19 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x3de8fa3ef7fbdd75e2e2ff773aea47c5c43ffff,0x7777dfefeef789d6b1ac6b5cab5e3633bf1714b29c6,0xe31dddf71f1710c34a2022c67e275afbdef7bdef7bd,0x7bdef7bdef7bdc30c30ef7bdc30c30c30c30ffff,0x7e22221dddffffdbddddddd1223bbdb0aeb,0x1c230c063c051111cd6ffc30e6856b1f47def7bd,0x25988f9ac3fffff6f4043bbbeecdcd6ff77f6,0xf7bcd71ac6b5ad6b5ac3909dc2e8911df7dc61e6a1a9,0x108461a51011642ee1e68421d32fcd75aebac9aec0,0x1aebff04a002d775d34c482d6012000100981020ea0,0x1aa8106b9a6aed69ad5d75da6d96fffb6cd9362b4dc294,0x1e16c56b5816c58b173e2c640e1def7bdecddecddef7bd,0xf7bde9ef7bdc5000462ffff2a0622eeefdd9d,0x1ef761020132eeeffffe8917ddddddd1233bbcd31,0x26b359882033026ae6d95cc4f9f3e492b,0x57de8fa3ef4f7ceadab73f7a4ffff97719,0x123ffffdddf7ef4bad6358d6b5acad49aa1c6,0x21c6aa56b2e8919dc92a7777dc648f34a20272eb,0xaebc30ae6aeb9a6b026d9ffb06814ee1f0a5385d72247bae,0x6e4115add8c81049c2ebb0b800bb0baec30baebaebaeb91e99,0x250459bae8bae448f75d104c5d7ea242bae886001ae40239,0x506e5d9bae27bdbaebae375c6eb89baf97c41b92096d691,0x1902047904839b7d904a811ebae45023f379bcdbea248e6f34630df6fa1ab7d41bf7d,0x21bedf7443521403f7dbedf6fb7d951245f652463965aa837d6be6a3e7c30,0x1c58999024f10435d68f9d046717171717a9f6fffbf7dbfca245,0x1ff27cfa85fc94ff7bffffffe4df12039249,0xbbbe33e5dca2467725e7792e77bcfbbbbbb9,0xbc937caa5dcc925dfeef07ffdfdede7cf9,0xfa0e9fe5ffdefff92495d4956a56eb5a0cf5d16b,0x1a8eb1ac6b5ca833e4bc975aed7576aeeb1b5ad636,0x4d89d9ffb2b88af8529c0926bb815cc46319,0xcd6b6cffd83c301f0a5385d7009b58924089249,0x2480924d547afd4079d40a8a0143a649249e3147ae8f5c9,0x1334c78c5124ccdfedd88eef7af6e7984937009,0x11d88c631dd7009b589240892899a601249,0x7fffffffffffffffffffffc9251251ff,0x3fe4938a7c48397cf924924ffff9ffff,0x1f249275d7baf7527524eba9275275ff,0xea3246facee493dd75e93a9d7ff519237,0x19f57d75d49d49d7524ea892892752493df,0x7bffffe75d4abe3ef46f3aafaebffeaaaafe2,0x1f6f55557bffdff2aea892f554957c7de8df9d57,0x7ff5d55fff555f57f98afaaaf5faeefceeef3a3af,0x2753aefbabeafcee39c68131f9faefd773aea55e7,0x1fffe7551260d026f38f9ddf9ddf162df79dfbffdd79f5e7,0x1ff3e3ef46f3eafffff8bfd53ffffe49f,0x27d5f57c9]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_20 : List (List Nat) := maskRows q31W [0,1,2,3,4,5,34,44] [76831,13785631,89352735,77119,2207,46143,10159,4527,2991,123311,77231,2191,46255,77375,1495784215,123455,7470141,7460895,77599,2049367,42335,8317,8567,21599,4191,5983,1490767,9339,19579,23903,17496925,4959,1676879,89894431,5401659]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_20 : LevelN true q31T 7 q31d7_20 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x7ee078310317ff93b0ec20bf017e7dfdf8bcf9f,0x27cfa0e9f41d2492493891d7e241d249249249,0x4924f5fae75e7d75e725dcbbbefbebfaf9,0x17191973d77eaa8ebd5e73aea5dc7de8fdddd5,0x3feabbbfbbaafc1025db852935808936d69a6d96fff,0x1b6cd83e1c07c28318edc2c812edc6b732dc72d4a538dcce39cc,0x344096eeeeefbbeee6f8f7af3c5e8e33bb92f31,0x198cc6f224e25ef5e76f6f725fbbf7773c2e070,0x70b5b0a5367fec1f0e039a8318ccc02024089389,0x4934a509a1a2e43524350d49097a8e893ddddc6b,0x2b1ad7215c856eb419eb5d16b92f25d6b90c857215c849,0x6424926432132124c85e79dc648e434a484921,0x15c8642b26425e79dc648e434a4864321909321249,0x6432132144a04937f924215c8572190c869432190979e7,0x2e35ac721a486433ce8345068d29490c871d41a38ed02b90c8574a1,0x190c85128c86424bc86744a53e3aee35ac721a486432190cf3f1ce3921,0xd29490e3bc731da204b790bc85ca1d1725e7792e5cbde7,0x324925128150a79d4224990debd21777249249,0x944a64924cf7af4e4eeefbaef485721bd21bd4a3de,0x6771ad633490990933a25324934a509a1ad029a0ac,0x6b334c3239a6b19b67fecaf0c2be14a70951ebca50ea1,0x937124924931c68323224f7a5008988e31,0x126090224a2598926f889409ce6f97c26e28f691de1,0x9249aefb7daf80c7c260026d9c6fff41bfb36578615f0,0x78d4a204de1c38d7de35f78c837d026a04d409a8137041e283c70c30c316241e2eb5a0f1,0x56b5a82a0d441e351078ad755d078ba0f15f1d7c38dc7708d758fff,0x3ffc77d9df7e3b4a51f7dd1fabbf1d77f507f8ef1d7f66,0x1f66662761d87ffc92cccdedede50e91f,0x927cf9fe5fc89258924b3331249,0x924924941b99ce77de331941b99ce6ece739e59,0x1be466337ce4c0605f326f8506e66efff0f8700e01f,0xe63319df7ffff9c239c68223fe541bfc1211df7870b5f7870,0xdac8f3906fa3cebeca837d06fdf65becb7d9048059167398b4591d620fb20,0x240822104436adaa08841103411034110217ffedfdad66b7ca75,0x9d77dffffe7c7c39c68223ffffffffe7f9d04adf1a7,0xb20e54187e4041cbe741286728397ffffff7dffdb9372,0x141ebcbf97f2e5cb9726e4dcb9723c8f250b91508a0f5ff77,0x3befd7edebd7c7bd97df77bc5ef5e9d427bd79ddef1,0x2eefbefd7edeeb916459ce715b159048a091804010442088,0x16d5b5411082206822068220420844108700e01ce5044663319,0x14111b5b56d504404682206822022fff9fe769d9074fa0c32020,0x1df7ffff9d0440e71a088ffef77f7df7f7df797e77f,0x153abf7b3bceeeefeefdeffefb82fc05f9fcbf972,0x1e4d7f320e952825480814a0c32a4a0e9ff7779f7dfafd9e5,0x50443cf3bcea5e72fbee379c6eefbeef3aafd18e7,0xf5c6abb719563aea47b360ddfdddd5ff55dd5,0x17778c2bb579b4d69ab9a6b57698d821ce7bffd,0x22b66cba517add8d9]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_21 : List (List Nat) := maskRows q31W [1,3,0,4,5,28,2,59] [2879,13119,3391,5439,5695,57951,46431,77919,78175,2159,2415,1911,57919,46399,123967,77887,78143,124223,2095,4671,14655,2351,1847,78431,3487,5791,2511,2007,78495,124575,2191,4767]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_21 : LevelN true q31T 7 q31d7_21 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0xd7706b0de0dbbffd0ca112e945e185d99ad6989,0x1cdc895339bb210eb76306b15610a0490e439e87ffc3d,0x7a1b2c34a502b5e7221672210836c2bb576ae416,0x144ab1161d8758ebb5761d5e666d6ba5e677fbe10cb7d,0x15d28bad02486b088390e7bffd0d974a2f0c22063,0x39ccbb650d62b575dad6b575dad72256b5b2825bb6fff,0x36ef4215da94a596bb55b5ac2abcc10842b678470,0x62d9b5ad6cdb36ce767fec1daa8f8529c3506366b,0x70c2b9815d75e66b5b67fec1ca01f0a5385d906736,0x6d9cd5c8112be720ce73a831b369070b70b70905aad856,0x1b5aaf326b4c09799b3f67a049b4b7de14a70af0c2b1a049aeb,0x1ac4398009b67fecb5b8529c1024a04940928126ad515ac2aa82325,0xa08c9502577bdeefddfbdef7b9ca096ce7289533ffff9ab9,0x355dddf334d9516512bcdfffe6ad53bbbefdeff27,0x3f8cfdef7bbf77ef7fbdabaeb5452ca2ffff777,0x2e75d48e5947ffffbbbeff7f77b2bad6b5f05f0,0x15ae8b5dec6c6bceeee296515294a1c6c63bbbee3,0x19651d294a633caeb5db35dabcdb36b5ad56d75ae,0x6eefff456ab65d28bd6e47c480febb835e736b77ffa2,0x32dc25d28bbb375d9b5b356add72258baeb904b5c81075b91f12041,0x1ac5584421204915c2cf45ffe2ef6d658a94a096b,0x1ab56c215aaaa21085690576aed5c82c8956adac2b5ad6,0x357999b5ae9799dfefa049b4b7d5d28bad02486b10b375d9,0x1efff6d65d28b40928125024a049ab5456b0aaa08c950464a812ab15ab,0x6d6b5ae44b36b6504b76dfff6ef6c25da94a596bb55,0x1b5ac2abcc10842ef7bdef7bdef7bdef7bdef7bd,0xf7b9412d75c89633ffff56ad5aaeeefdef73766e777,0x2ffffe896bddddfdddd12dbbbdd75775772096b91e1dae,0x6d75d91644216b777eefedddfce54a0575d28bac42,0x1ac42b225cb091e1a25d15dd17ff8bbd10962a52825aee,0x6e10b2210842ef7bdef7bdef7bdef7bdeff7bd,0xf6aebad514b28bfffddddc5aa917ffffa25e777,0x5fbdebba25f77777775ad6b5ad6b5ad6b5ad6b,0xad6b5ae9791f123e2bceeee296515294a3ba25b777129,0xde15294a3ba25f777a52945ad720c2bb5720c230c30,0x455e158eb18a22689a346d9fb3f0c340f0a5385b0,0x1ae415c830818f0144444468ddfefe186815d28b,0x1ac42ac5840a11304444745ffe2ef70c162a5281,0x2b5c602c220421077eefdef7bdef4b311e8c3,0x1ffffdddf76666168c2ffff7777f6ef747,0x3c17c16b5ad6b587213bbbee3d023a52940e439,0x177770e8115294a65f475ae4185720ae4184618602,0x1c05111111a377fbf861a0574a2eb10ab16102,0x3089862223a2fff177b860b152940ad718602c30,0x62042107bdef7bdef7bdef7bdef7bdef7bd88,0xc4447fffc4443bbbf7bd88887777fff,0x3edeeeeeee8989ddee8aeeaee88c230888888,0x1140b56efddfd6efc46995d28b]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_22 : List (List Nat) := maskRows q31W [1,0,4,2,5,25,3,59] [14807,2503,2003,4415,2879,78687,2095,4671,14655,28783,28751,78943,79199,2415,1915,79423,57919,79679,78655,13119,3391,5439,5695,28719,124735,78911,79167,124991,2351]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_22 : LevelN true q31T 7 q31d7_22 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x1ac42af014226388c3014745ffe2ef62162a5282,0x2b5c440a204210bbdef7bdef7bdef7bdef7bd,0x3deb3330b4617fffbbbb8b5617ffffa26477,0x2efdef5dd132bbbbbbbad6b5ad6b5ad6b5ad6b,0x2b5ad6b0e43977770e8115294a3ba2627771699,0x115294a3ba265777a52945ad7766b0579c3380339,0x1cd5af0ac15e70003bffd103225d28bd415735dd9,0x1af39aec0ce6bafbffd14b912f34a656bbb334d9,0xdac0cd50011330000ab9cea0ab9ae69abb5a6b575d76,0x336cb7ffdb66c1e2b0e6a526b5ad9b6739e7c57b3d,0x3def7bd9bbd9bbdef7bdef7bdef7300cc62fff,0xfe6ae6abbbbf7677bdef765e05e03bbbffffa267,0x3eeeefeeee89a1dde69ab0577446419c4000060,0x23ac7582b10f5077c1fd077f3952815d74a2eb10ab,0x110b1226910b289aab10042aebe8bffc5de884b15294,0x44b58002100421085def7bdef7b8800c58800c5d,0xf7bdede05e03bbbf7bb2f02f01dddfd427fbcfd,0xf7bdef7bdef7bdef7bdef7bdef71209700113362fff,0x7f155c555dddfbdede05e03bbbffffa26bf7777,0x1f77744d8eee0bb81e071030b6160004210b506cf,0x20fd80d9f780a502bf0a538577a69a6bd5e17ac89b6d7b0c26,0x37abaeb14db2f7ffded9b0009a949903c5ebd56f5e10002,0x2a542bc81ebbdef77eefdeff3ebaf3b6adcfde8b541342ff,0x1fff07a26e77771eaa47ffffe0f44dfbbbefdea97,0xad6b5f05f05ae97aad5bc1c60de5adef3a2687777129,0x6f0a94a537bce89b1df7dc6a6f0e94a514bad75a017ca017,0x6bcd7988ce738bb9fffcf7a297225d28bc8339,0xd5ce2c489c3162c57b39e7c57b375d582bce419062062ab9,0x1c801dffe881544ba517a82aa03faeecd79ce41dff,0x1e8a5c8979a52995aeecc46739066a80089c400055,0x739d415735e2cd600673dc5fff8bbd162bc25d28b,0x1c8320ab8b162e7c579038562ac42c8802c5d17ff8bbd,0x884b1529412d78b3910858b108421482415c82b905720,0x1476a89caad5c8b2210aaa047bc0bc095023f7fbf9ccb7d5d28b,0x6b40939ac42c8338bbffdcc8174a2d024e738859c8b162,0x3cf8a5cd62156290084044e6215e44e9d17ff8bbd10962,0x34a504b5d5aa2164555510842ef7bdef7bdef7bd,0x7bdef7bdef7bdc489c00044e38bffff155c555dddfbd,0x1ede05e03bbbffffa275f7777f77744eceef58ab,0x2215fb910af745ffe2ef44258a94a096bbca8042,0x44210840bab05776206419c40000401085a83be0,0x1fe83bf780a502bae945d77900ba017cdeaebcdebf513bdebd944f02,0x8bb7bffef77a002e945a078bd7aadebc20004a542bc81eab,0x442ac42c489e442ca27a103a2fff177a212c54a504b,0x2b000420084210bbdef7bdef7bdef7bdef7bfd,0x3def79f5d79c52f38bfffddddc5aa917ffffa27b7,0x5ddfbdebba27c7777777]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_23 : List (List Nat) := maskRows q31W [2,1,0,3,4,5,74,90,6,43] [26919,17503,11359,52319,13407,21599,22623,18527,58463,186399,335,500799,8351,501823,9375,186527,431,427,107695,319551,8197655,502847,503871,33341,504895,505919,34359,320543,24095,8975]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_23 : LevelN true q31T 7 q31d7_23 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x56b5ad6b5ad6b5ad6b5ad6b5ad74bd56ade7777,0x452ca2a52947744eceee2537854a528ee89f1dde94,0x34a2d6bbaeaeeaeedb75d773ddcf56eb800efff45772,0x45bd29beb755e55dd75776dbaeefff452dc2de94dee,0xdd75d75db6edb54172266b81772bb6eb755db58ab10b68ae,0x1173f45ffe2ef442dc54a505befcfb768842c58842,0x110a4120ae415c82b904a89f6ad5da2da210aaa047bd75eba5408fdf,0xf7f6ed96fbbd29bd681276d6216dbaee7efff76c837a537,0x14093b76f38b6ed162c5ce82325db588558a40215c89f842bc825fa2,0x3ffe2ef442dc54a505bef56a885b4555510842bae,0x35dd5ddcf76dbaee7002e15c210b5bbbe0fe83bf7ae,0x2a502bef4a6f58855885ce89fc42da8a0057745ffe2ef442,0x771529416fb800215c210842ef7bdef7bdef7bd,0xf7bdef7fbdef79f5d79c52f38bfffddddc5adf82,0x1fffff4502eeefdef5dd1413bbbbbbad6b5ad6b,0x15efbefbad6b5ad6b5ae97aad5bceeee296515294,0x1a3ba26c777129bc2a5294774504eef4a529befbd63,0x23aed69ac045076b4d36cb7ffdb66c1d758f85a94b70,0xf0b55b0aaf304210bbdef77eefdef504c5f22ac55ef66,0x20981ea7ffffd4b7bff7aa5d1423beea5ddf7deb,0x231d780ac8a16c2c3010360bffc5b364d5d737015282,0x1e1c0001084210bbddc7b8fbfde8a5611d48bd5,0xf7bde89d1433becef7bdeecd9b89ddf7dfbdef7bd,0x7bfde8a5e710b5bf05eaf7bdef44e8a1ddfbdd8e27,0x5dddd6b5af80f80d6b5d052ca20ca11297129bc2,0x4a92277122867777ddc48a0b77ddd6b5ad6b5af870,0x15ad6b5ad6b5ad6b5ad6b5ad6b5d2f63635e7777,0x452ca2a5294774508eee2537854a528ee8a1ddde94,0x6945f05ad7c16b5ad7452e2713ad6b5ad6be1c30,0x1c384d7575d619a6bad9ccd36cffd8396e1f0a5385c1,0x6ec8421c86ae6e45119cdd90875bb1831765144673119,0x1cc5d944a99cc435c044cc0b998df2e3766ece73bef9,0x73767376739bb37cbb966ebe6780f80c41c055d75870,0xcd914db05ffe2d9b075d63e02a503c3864220e722,0x88419048385b8482ad510ab90563ac62aa811e604c095023ecf,0x3b3ebc2bc12125f78529c2412c82c8956d209023ce44e52090481023a27d904825,0xc82417d95023f0e08f39023ca811e5bef0c30e0340935d75847367336cf,0x7f657640935f0a538204908421c8459ccbb650f018f8562,0x1b5855d7308089cc429a6d82fff16cd83aeb1f015282,0xf0e02155aa2155544210842815912b5850898088089cc42,0x4910ae44fc21320b5188431208810859bae10842ef7bd,0x7bdef7bdef7bdef7bdef7bd666666ffff66,0x1667777ef7bb3bdd9d66667777ffff6f77,0x2eeee8a25ddfff9228aff66ffffe4896bfd9bff92267,0xff93ea7cff2df7ffe5cbfffff972e575ca172df7,0xbbe3225b77ca26277bc89a1dc9779d1363bce8a25dd4a28477,0x4bbde7725ddddef5ebe6fbdebd3a853dedf7]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_24 : List (List Nat) := maskRows q31W [1,0,2,3,4,5,16,8,6,78] [506943,32792635,32833595,321567,32775199,45455,507999,322591,508991,207007,207151,8211571,11831,11479,11623,100475,42103,33911,86111,39023,110715,510015,42551,671,815,15919,511039,168095,168239,512095,513135,255135,514111,515103,516159,256159]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_24 : LevelN true q31T 7 q31d7_24 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x1e031f0c05644b9616184c2008534db05ffe2d9b26aeb,0x19b80a94170e0215d70842108421085644b96162451702,0x2044d2214110ae44fe21320c0188431208810859bae10842,0x84380828a3021c30816513508510215c8a00426618843,0x44108821ce44210841ef7bdef7bdef7bdef7bd,0x7bdef6aebad514b28bfffddddc5aa917ffffa26f,0x5dddfbdd9deec77451aeeeeeefff7228eff0226fff,0x3ff7f225eff644c9fe044ddfe4fabe7d061ffefbffff2,0x372aaabbeeef2a25f77d1132bba944f8ee48dc48a19dc63,0x177551413baa8a346f3bb8c6eeeabbbcf28a7577df7,0x77b3576adacd6b5acd66b3377ffa2b359766,0xaf506372ffffffffffffffffffff88888,0x18ffff88888888fffff888888888fff,0x3edfffff9ca28fce7375d5dabba22b8ae222226,0x31346adb3eefd8db3e234cf0a53836bd27bd66,0x7a3d586cdffedaa290df56dd999999999b4e59,0xf1eb256bc857be67451f9cefb8f4c8f34a699ce739,0x1ce74ce73a69cb39c2c807708ab69ad134d6b6185836,0x18b445a2030490c4458768b5d168b6ad66,0x6234cdb2493b356d58925b5d5b56d599b4,0x3b42109e01d31838d909090e9b73a66ffce9b421c30,0xc4441334d106d86110609266b44d35a26,0x3b2d168888b5a22d1168d5b4cda22d689a26,0x1b44458736cb0e26262d1681da2207168b1,0x124d9beded636b5acd6363625bfec3b1,0x11b59ac4936c8ad6c8486d6b1b66c10939,0x1b66c3b11e694b12436b1334d11181aa49,0x9249b5abb5ab98009b65dfff76cd95c457c294,0xf0b5800bae91b91e75c82b2ebaed6e477723163111b2d75ae,0x9b5ada82c088d34b69aebdd7ba93a9249d75,0x9d492c589d9ffb37d67dd1e5e8b4776b47764e849,0x49d3424e8742779f79ce4e78529c339c9e14,0xf0cd5cae457224e49249274277e5bf23988,0x31110cd228f9f391c40e6889b67fecaec815abe14a70,0xc44448b6367b22dd1924918c91b1d9ffb37,0xcedbd5625896259065924962578d958c9,0x24918c847bcf9df278529c2ae6a92724e49,0x73a1249d0939b37dbdac6d6b58d8d89,0xb7fd876236b358926d915ad9b1b5ad636,0x26c4e6d9b0ec479a52c490f75eebb75e7d400,0xebab34fc87a8f96bfafb35295141a53844709a226,0x767fec1a83507c294e1111125a99ffffffffff,0x1ffffffa5294888888ffff8888a5294ff,0x7ffe2222294a53fffdbe94a5294a5299ad41,0xd6a0c4708e1148889a268a468db3f4fd8db3e94,0x34a5299e14a533c38764b777277dd9b71e8c366,0x1fff655148b6acccccccccd3f2]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_25 : List (List Nat) := maskRows q31W [1,0,2,3,4,5,16,8,6,10] [56539,49371,517279,323743,463,15567,27771,47223,324671,50539,28011,47463,518447,324911,519231,130143,59564567,520255,59564055,59574327,82079,82223,11248687,521759,151131671,6025751,50641461,522303,69791,69935,11236399,523327,109727,109871,34359,151876119]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_25 : LevelN true q31T 7 q31d7_25 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x1d5b5d496625b56666d59bfd99b4e5af2d75,0x13af393fe7c966d75d75d75d5065b7b7b369a72,0x1d7baf5b5d7cf966f6f6661ecd836d77d5b76,0x2caabaabdd75eebcfaea82d47b360d9b79f5deeb99800,0xb32aaabad5d1e45f4478249d0927424e9a69a1,0x7424e83246acf3aba4f3e8791e5cb96fcb7e5c8d5,0x3c9e45f913b4924f2d0ed24648d551f92a76d5,0xda6b5a69a949a6b5a30b5ad908739b66d9b52d4,0x1d3998f6700670c294c3001bb20c9248320ce699,0xd3502029cd775abb5ad9416db2dfff6d9b07c380f85863,0x23b70b6739d418f671b38d90909ce49ce3c10e739,0xe93e74cd29a720871b8c74c789a50d34d09ce71b4,0x38f698f63d8f693cfa699a669a699c86f5e08694cd09c6,0xe98da124e9a4f3e9a6699a69a6732e572af3434,0x4e734cd039ce73bcf9dc7c380f38f69cb395cbc65de,0x1bda63c8a4b7d2745273e9bee3e1c079ccba63d8f69a6736cd76,0x6bbac6d6b58d8d89d9ffb384470e14a70249,0x1d757d5f5275249275275ffd4648f7a537,0x249311111745d110d0d17c8918cc66222e,0xc444d74200a889a6666637cb8e739cc345f2e6c6,0x1cd78615e15d784c004db3ff65c814f8529c2ebaebb5ba5,0x28f1e222210055d10d75cd748dd23941b9766264015744cdd,0x1bae6edd23748e5457661a1a11dcc23b98cc65ae4528c8a56e,0x2d73673228a5a4728a5e222269863275baeb914a5d74423b7,0x28edd999b5d75d4f7a7baebd1cba8f5ffd779f5df5,0x140b576a8a535b99a4644210878fe3f1b182b5857c7f1ebde79f7,0x11cb28f8d4a71b1b1b8fc6452dc7f1e8edf8f91c60878078043c78421,0x10e7215ac2bce57beddbb8e5478e3ced452f9ca3b7cc8edaee,0x5ab6666efff452b0975197735ccccccd55ae,0x50a7b35cd736b7636d8b900545d11111dec44d74200a8,0xc4d335cc853d9998df2e39ce73174444345f2e6,0x38d9be444186888306f9175d75f2ebe4344441,0x3344d13413a3333344699ce739ba220c18,0x13744182069a695029e031e1300136c97ffe5d9b2b,0x28f4f0c30babe12d29497870965415882b2596e96e9659505620ac965,0xcb2cba4a4ebd97b2924b1248c8ce9a123,0x12324962c7445304ecffd9bcf3ef2e92932ae5,0x15ca48484849184674d09246467428a609,0x3bcfbce10843c294e01084213c29c0328652507e2e5,0xae509084242108c23249232324efb77da1,0x21c30c30886696e0870aebc26889b67fecad029dd5f0,0xd29c22356943dd5ba4b163b3ff66fb5b7d5b5,0x12492da925895ca1584213bed0ee13c294,0xf0943299484842121d0924218ba0511168,0xb430cc0e3319ba006220c12c8a6499a6c9,0x4926462220c341888cdf20df2e26e9a268,0xcd04c34444125914c92cd104e514d139c9,0x249]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_26 : List (List Nat) := maskRows q31W [1,0,4,10,2,7,3,5] [37971613,131167,81627,1739351,131543,131671,132055,46902615,25295,13103,3391,21599,9947,5695,27855,5679,4107919,21823,25919,10799,21039,4159,4127,5919,66623,1855,1851,22591]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_26 : LevelN true q31T 7 q31d7_26 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x62208c77441824c4124feade4b16f,0x7f519236dadb756d49625b524ea8a649275,0x2492428ecc22084243b435064230d29a23b30a3b321,0x4212121d0ed45344937f92421d75ecfddacc77,0x13bcfcb5d77d77d59a7da39c7b76cfb7d5f66c30c30,0x188b941a530aebc26889b67fec1cb70f8529c22356,0x681c30c30ffffffffffffa5294c30c30c30c30,0x70c30c30c30c3ffffe2222294a53fffdbe94,0x1a5294a5281baeae5ae5c30c0780e2222689a346,0x3b3f4fd8db3f0c294a503c294a07870eeadd6666,0x11e8c366fff6d514db6d66669f6e1861861070c30,0x5450875e209994513130c8a7220c0609218888,0xc44d1134444444444444444229c8886666,0x492739ce62222221a20c444441249,0x12cccc4924a3b988830d04df22ebe5d7c868,0x188304e8ccccd11a6739ce7f56f26d66f,0x3fa8c91b6d6dbab6a4dac5b524ea8a649275,0x1249214766110421b07686a0c8461a5101123b30a3b321,0x4212121d0ed453a4937f924218280751dcc44431,0x1be1b8c12c8a64966882728a749ce62f97c8868,0x2d110622331924948108f91029a083aa4926a9266,0xd5334d860514f229f249aa4924a01d280762f917c868,0xb4183198c928a7c92492496454111049,0x124b22a14544c4939be5f324924b726c9249,0x484a01d08421aa49882124e735724edc909,0x2622e6666eb763bd686ef6e66603333322a3,0x166868686022a464542c00330081152906720072454d9,0x1c6e5006409ecd10cd006454ecd100628aa0073c819,0x1b999bacddedccc06666666454406036372888,0x62226889a2222222222222221154c443322a3,0x1666b91145c8f6b39ce621a22220c4443322aa666,0x2cd9666ce5155e739666868686868686868,0xb3322ac66688862ccc59999999ae4779723bccf2,0x1bb2cccccccd9e48ab796795cc4b333332024868,0xb430105adccc0035c005ccc8aa999989868686,0x20455cc599892c0603369cb20e596b914a32187b89,0x93a316455e06022b06e4dc9af884d6e643626f971b800bae,0x37cbb913a312c8ac40d891593726e4ccc7445667922b4e40,0x1d00cccccccccccccccc80a199999914ab331,0x92598b33333213666637cbe1e5cb97225989,0x166663c915a9e5ca0b20ae2620dc6e82c8ad8988,0x12c80a0927922b72739b98966b999892589,0x991c93bef9ce73198cc67445717cce6f97ccdd7cbaf99,0x3c89ce7398cc6633a22b9d3967972cb018072739,0xe7392738c8a5b2862318939df96796e74c9ca2bad33a22bb,0xe71909be3650d972c6c6e46f97c38d8d8d8d94557cb3c915693a649,0xe515e699d115e9d1159f2456a7969cb4ce7319306f86e8c9,0x182408af896624e5014c8e49df7be673c89249,0x139]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_27 : List (List Nat) := maskRows q31W [1,0,2,10,4,3,5,8,6] [5587471,134239,135263,9375,6708255,9551,5592655,56415,135775,26783,26959,93879,264375,28347,24763,8351,431,7855,94327,13947,163687,94567,25451,14187,56655,264823,107615,65087,265335,36482103,265783,266295]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_27 : LevelN true q31T 7 q31d7_27 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x1ce739ce739ce739ce739ce73940539ca297ce7249,0x73be739dce7273942719ce7972e5c8df106e1ce739cf2,0x939c927922b4e5c8dc492036363722bf2669ae,0x26eb89249262c80762315ad16645816b4d366d6,0x3168b45a09275d491ea463d48c7aebaeba9,0x249d49d7524b127540504ea6e0124049,0x90312400bae200124920624800496,0x1624b101023b7d091e8463d08c7a6957447e051f79,0x274249d09d3427428acc924e50149ce739c9,0x1c9476f92479231e48c7573549272493c8a2b4,0x24924e739b64082daec82e2736b035000080a739,0xe49c9aa6d63aa2c126698e49ab9249249,0x77d75df7d75df7d75d75275d75d76eacda6dd796ba9,0x1210f008787008437fd50dff909084390dffa6ddb9ca029,0x1ce7210cc80a663dd5bacccc3d9b06daefb5b7d756,0x16d59b5455eccccaedd76f75eebaea7cfb37ebaa0b5,0xfebaeaaebaeba8f66c1b36faabbb32aaedd4fff9,0x2cda337fb6adab6ba96624b6bab36a8b099b5,0x2ccda6dd76ebcfaeba6adedfaea75e724966d75,0xebaea832f5d5161ebaea832d9b4d36ebaea4b6a8abf56d75d75,0xebaa0b5d75bb5bb5d7525b54585ab73ea8b0f5d79f566666,0x3a684f2d74d75d1e474727423d0a29824635679d5,0x749e7d2ae954a3c127424e849d34d3424e88acc9,0x3a13b4eddf6efb76edda769791dae4ed23247b547,0x3b55abb6a93b49276e849d115a1276a90a9cd6a6b,0x78c1476610cd49a810cd9d105b4d9b676a2b8ce74ce4210ec,0x3a7ffedd9b07c380f868318c3c34da1db8f043791e10436,0x1da1d034a55e34da6669b4db861a06ae73b515ce73a6421,0xe9b71e0ad485610873bed0ee3e1c061c794854e421ced,0xa2bace74cdff9d36842a74538f2d4af8ca54e98f0681a0434,0x38f688a4a97fe3d8f688aef1ec7b4c7b1ebfeffc7b7d2745893e9bee3e1c061,0x10e9a6dda10e30434a5021ced0e810d281c60e36421,0x4242438f676a2bcce74cdff9d368437af6369a63d3cfa694,0xd31b8c74c789d34210871b1ec7b4457b8f63da63d7fdffa68109,0x9bfeff484b7fdff7fe97fa292c6d2ffc626ffbfeffbff4bff441fb7fa0fdce739,0x724d72cb5cc31cd358cdb3ff670c30e1c294e12865,0x1212124842490dd924762318c74a5d901,0x136b1248115f1334d92492faeae4ea75ff,0x3a8c91ef4a6faeba93a9249d515f124ea49,0x126618e6c2baf0146cffd83aeb1f0a5380a0988,0x98249888851421e988263b1d888845386268,0x1899bfd8f7a77ce7786249ffffffffff,0x1ffffffffffff888888ffff88888888,0x3f1f11111111fffe7ffffc9249f66,0x1f8888fff2761d85999be3e3e3e3cf9,0x3f9fcc444444444444418888888249,0x49]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_28 : List (List Nat) := maskRows q31W [1,2,3,0,4,12,7,5,31] [47183,164023,163991,164383,76340382,116411,164927,130462,76351,266911,76575,76319,351,4895,3983,8079,7821367,7820455,32831,43647,51839,21629,42109,21115,21083,8255,11839,3695,7791,50783,85087,15270555,6703783,165535]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_28 : LevelN true q31T 7 q31d7_28 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0xc4444421ea8886666249ce73988888888,0xc4444444444434444444446492496,0x59989dc9dc6318c63484d6b23e918e222221ad6,0x160842147d28fa51f4a3e918c638888666608421c30c308,0x1888666608421c30c30c30c30c30c308888888,0x311010842cccd111111b236413e49666,0x5a2222210f5c44124e739cc4444444441,0xc4444444444444412493690482c8b16d6484fcc,0x6d74bccff4093696fb6a9690576aed5c82c8b190555ac2b5ad6,0xd5e620abb5812f33bfdfc5696fabb545da415dabb5720b22c7,0x6adac2b5ad6abccbf2d6ba5e677fbfcf696fabb545da5,0x5162dad647a28b1ad6b731163dad696fb697988f47992f325beca8ebfe5f,0x502a23af475e8ebd1d7f3a87cea1a86a1a3af475f7e6b7e6ba32054f408ffcfce8ebd1d7a0df9e7,0x2837f15c0ba6b4d7620576aec00001b01ffe0d9b2b88,0xd7c294e1a831cc72597e550fefcd75bf1023a047d9e8ebf9fd06fcf3a0df,0xcb2c8cb2a0549659659191965965ffffffffffffff,0x3ffffffcfaebcfffffce81539d43e79f9d06ffffffa2c8bf35,0x1bf35bf359f5ffff6fffff41bf3a2c99d06fa2ca914079d27a82b26,0xcc091021f099a47ffe459bb11ddef5edeaa3d191415887b105620ac91,0x64646451e723ce41597c408e811e464646465e2e8c7d3aea47cd61f65f,0x3fe811fbdde79f796591979bcd96596591bfb9a811f9b2a2cbe6f365e2,0x2b18d671cc70ef2ce8b267977dc72f350d4879a35d28b96591,0x65965e6f36fbcd44912cbcd9659646591e6cbcd4597cde6f36fbc2fbc2fb7d,0x6fb7de6cbc4b18d671cc70ef2a0df4594837d06fefb8c211cb7d91bea0df,0x6fbcde6c8a0dfe6f346318f6373ed6958918db9d999837d,0x8c790ed08c7c02807e50cb2848c61d3390865c1e57,0x65c230c30e3b871d888888519b7fdff0c340ef4a6fd,0x19141fc8b321166a04760379459d7efdfbf9459f561038f647b8e764507fa2d06,0x20f6ab087b6116634418886831a43444688b4746f,0xe8df9688d328b49a19a0c416627fcfa1ee66,0x145a0ccccda22d3d19bff46cc469c91dce3908074c1668,0x3135f34baf975f34d20c124e9a3018111a699d34,0x1c82e45a8043e1744d8900e983336c001b61403b119d0198,0xdf109cdd086d5800637cb8e6f97661168b4322d3828076098,0xe632408b55916b160364e88b5ce516c55d1403f23f2249,0x7424b1274d09249d116a9d0b163a22d9274,0x7fdb94f3f266258b7b35565009480ff23f2249,0x5892c49249249d116b1627972e5caae8a01,0x4d579179124e874d09c9274d0a8c49249,0x27445ae74d0a2d92794fca73939def677ce7277cef9,0x1ab9500bc8bc8927273c89c924ed249274,0x28b609e5cb97239939edeec9ce739cdecd49b33666cde,0x28b6a7e59bcdedf7b39ce6f764deeee4ef3673335ef,0xffde66de237bd9939ce739cd49f95ecdc09899a6,0x82269ad136cbae0124dac490145aa4c4120,0x26ae954c8c89be92742318484e9a1249d063,0x9d3428b6492484a025c90800004d6b4d358136cf,0xfec99029dd370a5385d722d4baeb9029eb723bb91]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_29 : List (List Nat) := maskRows q31W [1,0,3,2,4,5,12,8,6] [15287867,21151,21295,5604399,72823,73335,28375,24791,9823,477,461,50847,85151,25207,13943,25447,14183,165951,94783,166495,267327,267839,166431,268351,33132063,45727,45871,5628975,7983675,8085535,51748411,71327,71471,130719,61503]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_29 : LevelN true q31T 7 q31d7_29 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0xcc03370067870b67870bb20c939b5b3a8019d320,0x3988eebaf4918c64ea4648f5ff6de7d77d75,0x1d49d49275d493aa2d527525895a3bbc716123,0x8c643a1de79f71908d013d2994797a23bb274249d34,0x4e88b5c9274249cf0cf0ce739392b91c716123,0x23190e877e5cb718423ab9aa4e4924f245b049,0x124dfd85fd7f61031e1a444468ccd861a0694ab68,0x6c1c2d61dac31d2831d91e16736b66da732dac4699,0x34a2aaaaa92c361aa83295575d745599995d116daaaa100,0x7fdb455554aaa92355518ffc7b15555575d74555,0x1e7e67315d116e2aaabfa7aa84074d342482fc66bfb4fbfbefe,0x12496249249258e88b749e5a69ca5d259546,0x6595462463d3451b4d1466d1b4d343a151b7dd46df4d146,0x77dd46df76dd46415fa28c8079863d2542752e886dca3c194cb2a141965,0xa2cb965965965965274d0918c7a22db415fa688b73445bda69a22df,0x13a1d0e88b64e88b74e874415fba0afd146df4df4d146dd057a0af51946,0x1ecfd92a34f8fa79f43a9d6a549d0266ddbb3f67cf3f64cfd,0x3b8c7b9d753ba04d6df79ffff6efbcf3cea34fa54a93a04d,0xcb820d141bb2cb840c78204dc30888841a2ccd86083443a5281,0x65b45ad06d61d8231d283d96b5a5d3996d38e732dcc,0x421e39c72d4b525d1068cb2ca484611e881374e39a69a20d1d34,0x7441a28b79068a0d19e708421d2940ca8ed0e9a13a683d38e0c74,0xd07c3441a3c725965d34d38e69a69c7116ff1ce393cfc734e3884074a694,0x694aed6ae60026d953ffea6cd958435f0a5385aca0d4,0x6a5496a52926a49a94bed7702b9ad69a94d9ffb260866,0x3352930336b6408b6b3906694d414ccba7cbf2e9a6d,0x1e3bb78ef1de3ba697b5bdaa8cd53ea7eddba28db694db4a5441e34,0x34e16b7098009b67fece17da9c38529c24d4935297d066b,0x415dd9cf0b70b5299ce414a6c07ff8366ce111c26,0x1a526d414cffffffffffffffffd294a6dd75,0xf3ffffed51b6f1da5294fffffc76f6b7b5a5294fff,0x1f6fa5294a5294a28d36184d8575e008d9ffb2b40a60,0x6be14a7004446ad2e6222145087c6219a451f3e731d,0x1ec4d11337fb7501e2052eef9cef110d22d8d96666,0x79f9f8b8a5976ed1f7a33aea47c5c43efff779e7de46fe,0x2cdc5c4108438d2eddbc5c52ca35ac671a53bcf3ee3e2,0x1e21ae945cb2e34bc5c410843c03c021e208421ce76ed,0x3c5c435ac67393beddbb8f8b8879cf16dad024c571100,0x318bbffd8902f30b4093118a220589b9da5cd68125ab,0x4426666efff5a40ba8cb4092ccccc26613373a08c,0x1976dd0081c0c710708c0c4d136136cc26249,0x1882421d5bbaf58962323232496d4b1,0x2493a8c91b7febbeadb9626ae578cbcd521,0x24246464649c939d0212493a6f3e7719,0x123cd28809c9087b3f76eddacc3dc7bcfc8ea7566,0x33edde7df6effbfb3618618618444433335496a20f1,0xd294a615d784d1136cffd95df6a57c294e11125a81]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_30 : List (List Nat) := maskRows q31W [0,1,4,2,3,5,32,20] [30781,31023,83743,23080223,4255,1490843,10238615,8935831,5023,7095,9121459,5026995,134719,20102175,2127,13423,47647,44655,135023,20335,9583,7279,47695,135279,15642911,5232671,61066271,83999,15646751,98474783,84287,1498655,84543]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_30 : LevelN true q31T 7 q31d7_30 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0xe18618444433335496a20f1a5294c30c30c30c30c30,0xe1861861844444444445294a3322e0666a5294,0xd294a5038618611110cccd74b720f2a5294c30c30,0xe1861861861861861844444444445294a3322e16,0x166a5294a5294a070c30c3fffffffffffe94,0x1a530c30c30c30c30c30c30c30c3ffffe2222294,0x1a53fffdbe94a5294a5281eb4945c0cddeb316,0x2c8b859896409bb1bffdb66c6dacccccccd3edf91,0x16f249258b7fe269db9556c4492c4b1,0x4b62388b12f8d972492733e7964ef7b3bd5,0xe540354927273c8e49ce8769d09391fecf,0x46cccab7fb2acaaa48d986cab3332bb76ede7,0xabaebceab7b7aaa95552551b0d995579d566555,0x1dbb5b1303efe6f249258b726e589b1126fe6,0x925892490e890a0390ed086c1a0688f311e646998,0xc69b463e381ce78e6de3819423a70a0f21da10a0d10d281,0x650ca8344246108c3c733941a3b4214099a4ba69a4f3e9c7034,0x21a4a8ed0e9a13a69c706118432f1cd34e39c702198639ab,0xdad588ecffd83aeb1f0a538621089249249,0x4d547c8a0127a80f102af66500a1f326699bfda3bd8def5e,0x3b937c28a7c92a924c55ba0943e649600189,0x24e54dd9898c4c61a1a0c18cc64ec249,0x4ec2620924924960364924910059,0x19a68b45893c0f01f0e0467812c06c92323,0x4c47fffffffffffffffffffff924a299,0x4ffff924b4edcbcf924924ffff9f,0xffff924938ae2444924822d162220,0x28b8892481800623190143e43c811d66492498,0x6d68111004c3246241c02ce21111249249,0x4dae15ad7418b1b5ac4c412d6b022209,0xe6da5856b663316b5b4e61b5b2813398d6b650266476,0x23cc444b0288804188645c710c82d468136071688,0x18ce26e76409b9baadd88945c449b800b8926e4759720fb,0x24928a64e20031124e2d3120fb2505a9249249,0x4924a0fb0680249244015c73168b1249,0xe4e49603009191927edfb6db6d6b5a7e61,0x36b6bbefb7edf3ed1d87b5adf25bd98b3166f,0xffb7310108d026b0ed66b5b6b36fbcfb7fffdad66f,0xf9f1923d67d76ffffb7ff30fffff9f3fcc,0x1fe6793f703db101bffc9d876105f80e5fccf6,0x3e7cf9f3f2ff22492496e637309249,0x924924febfa9d5acd62493a9d77df5f,0x3af9232324ffffb5acc75d4edf1aac3ff,0xffd4ffe67d4dbffeaab4a70b5b84c004db2a7ffd4,0x766c1f0e03e1418c62e1c6a82a52926a49a94409724e6f5e,0x1cf6f7649ce739cef9df26a124cc6624e6f5e,0xe5bdbc926378dc9aee057c2d6e14a6cffd83,0x1e1c0735063199804934a509a1]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_31 : List (List Nat) := maskRows q31W [1,2,0,3,4,5,36,8,6,37] [543279,337455,28207,8719,338479,16443423,233503,11912743967,54678969375,338975,543807,211103,211247,83055,28879,81153047,16479,8527,81163319,36989,95327,340031,544831,111775,111919,19551,463,143519,545951,546975,143663,143659,547903,74510367,548927,549951]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_31 : LevelN true q31T 7 q31d7_31 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x6940dac128ecc445505506208c5447662a5282935042,0xad74a06d609a88eccd4a95117254a9531d1d408c5447675054,0x69493524d4a204bb23b3b0a94b5b445cb6b136b7311735ad531d,0x8d0110461a5b4b696e65b8e0694a69cce39cca0728ece4e49,0xa1f524c99e79249326f5e924928a74e67cf2249,0x39bd9d09c7492492492499ef5e9c9dc9,0x7715e476620dac1a52a5e9ea0c846688ecc92694a1,0x4d0bcbc75f8ee11c761171c4446fc77ffdb7df0c37e3b4,0x34a077de30c38ee1860188e3adc742cccccccc4a1f6,0x249249e5cb972666624ec2db093e496,0x5998924b14540492496666249249,0x2492481bd8ffdfb3ba2a154a2e7ca2e8ea2e9e940e406f,0x2d3ba2a2777777777777777777770842177,0x177084217777fffffce739cbbbbffffedf,0x5dddddd1753bbd4a95d2ba561ac39ccd99b326a6cf,0xd4fd95367843503c294e1b5fbbefd3aea472768f6d4,0x1fffa8aa2ebdddf7daeeeef2793bc97a2d7c382c39,0x42770ba2ea77df71d408e94a502ba532f25d6bc30,0xf0e18522346d1b0c2940d03c281e1c37df4666df7,0x3b37dd9b7de7db9ca2ecce73136731336cce5b66739,0x39ce62233986001ae506e50739ce61a1a33198,0x398cb01176b72033659b39ca2eece73264fcff279726,0x19da7e53f29cce40413a2ed669f919cf29e79fe7f6,0x169397bcf9ce77de3317b7dce4e4e728bbb37a7e59,0x6f5ecb31cde39ce77de0c5e8c9bb334c3ce463,0x34a0c60bad6d400022ed002234cd282b5b36e16e03,0x1e1c2c3b70ce62d194099cc6b5b2813323b0f311f3fc9,0x169da7e53cfc880837dc1e0f9f90e71f26608739,0x332d734d4a4db3ff60ef5c39a949b3722ecce6eceb75e,0x10cb9aef572cc1983306f6739ccd49a9a6dd9fb3c21,0xde0cd4a4ddd75e9df73aea3d351ebffaefb5b7d75,0x75dbaf206a8bb7506bb59b4dabbc15878700d29bed0ee3,0x37823a5294507210d299da8bbb39d334a69b4349e7df7,0x82fc072fbfbf93726e5cb969c880834e4743c99a4c9,0x5e7793a204cdf769da79f4339d37dc7b671a04cda8bbf7dd5,0xceacfb4639da71f65dbd1efb8ceba9db3ecffd9b77,0x77dbb5b793276eddbb7972dbb50266d45dfb76f55eed555fdff7,0xedda753acea8f60f66ddaaeddaaefb5b7dbb7aaabd5546,0x957545e1aaa48f66c1eddaaf3d4a9b76cead4a8aabb76ae5,0x8563e1c061c84efb43bd281e1c294a5496a204c08421,0x434a5339ce739a9b502622efa9b76ed0d0210842108421,0x42108421a70a529c02108739ce6a54a95294a5021,0x42108421a5294a5339ce739a5294a529408421,0xe73b76ca8128211ad639b399b67fecae94ac3c3851454,0xf0ce65db2870c30c21dd9e5a537c30de2223777,0x77a92d4e3bbd29be148892d479b0c26c2baf0046cff,0xec1ca01f0a538022e5062356a99aea6186152bc2baf0,0xcc004db3ff654bef0a53854a951078ca8f424d49352a204a]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_32 : List (List Nat) := maskRows q31W [1,2,3,0,4,5,80,6,27,63] [74453023,74454047,102575,42561595,341023,550975,93065247,128175,607,262687,153887,551967,18975,58911,153631,552991,655,554047,8287,555071,9311,153695,239,231,101487,556319,234527,16671,8591,557119,37181,95519]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_32 : LevelN true q31T 7 q31d7_32 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x2f0f0f087ddddeabbefdeef3444cdfec5419277,0xbbef10eeef25a4bbb3b73bba0f1792efbf7bb9,0xeba91cb246affabbbbeeef26fe7792eba2c28f656b,0x141e2ba705af81506a1dddf71cb5074a5294a49792eb,0x2bb8180230c300461801a2014a66220111ab20f2,0x39ffffffffffffffffffffff888888f,0x1fff88888888f8f88888888ffff6fff,0x3ff9ca2f1ce7208ac15dd11c23844440201ab6cf,0x107ec6d9f11a678529c356eebd666dcee599b5,0xb336a8bcb561eac366fff6d5179efab6ecda725072b,0x15057908781e0694a5339ca0f2a537cce8bc739df71e99,0x474a529a720d1e57970c37c37c30c22222219466,0x2cdbfa8dfbb6cfc30a52940ef4a503beef2bf1ddf0,0xef8618614888888dff8efeedbfb71d666c30de94,0x6940efbd294a07e4b7b33333328cdc75b9f1f36d6,0xb36d66669f6fb37c4447ffb322f46666666,0x7e3e3e3e3d41f507f3f988888888888888,0xc444446738ee739d61f57d62308c22222235,0x31aeacde0f666f88d33bd29bbebabe1ac22f588,0x1c30d61b5fff66688df5a5299df7888d62356,0x3c773fffffffffffffffffffeccccca3371d,0x7fffdb6b6d6d5b5fffff45ecdab6bedfb6745ef3ed,0x546fffff66f6666666666fff6666f6f6,0xfb7b7cbfc77ea7d4666666666666666666,0x2cdb6a63b536ed795c2e8f65f2f51ea3cafc7694a5039,0x439df7df70e81e3b4a5294a66745e39a98ee74cf1da5294,0x352745ef531d9e94a537df796fab18d7300136c97ffd06fec,0x1d95e1857c25a52fbc382837d96faa0a0df9506fcb7d5063aa0f54188,0xc46f1bc44434d13468cdfa7b337c469945f19,0x1cefa6739df7aee057800631c6008d80fff6d9b26,0x386137005299e1c22011ab699ecbd959b71ee3d146,0x2753ae9a3333204d9d17cce8137628dffedb366fa4f3a04ddf7,0x1f97e5666519b8ee8a336adae9a33333693a2fa9d4666,0x3b36e93cea36d51aa4b51026ae55ca1403e1409bc07c074a694d31d,0x1ce99409a743a549d026a2f9a98ee3b3ef3e88bdf7c7779e940d294,0x1a078700cb5039506a66a54a952a4b525a52940e4390ed,0x86a0500f85026d294a52999d17c66a63b9d33a5294a549d17d54,0xe3b3d294a5385294e010843a534c774c774c76940d021,0x34e1f25bd98b311a04d61b37ffb2b8f9b6b336d,0x166df79f6c4444421f8888666693564d5ce73988,0x6222222222222222222236446c888888,0x310cc8bed999999b3945f99ce7e4b7b3166274,0x162cdffed8917eb4f8999999a76c4cd3f279397,0xefb9ce4e733a2f1ce6745f873a22f8ce49cdece49939,0x39ce739bdbef9bd3f2df7ae5c55f0c4318e384d1136c,0xe2fff6d9b26c309b862a533c3844466239d9026e625,0x181462888888645eb10c8300681360716e16b7088e76,0x5026e7e4b7b31662cdffec045fc3409ac369d99a7,0x2cdbef3f2]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_33 : List (List Nat) := maskRows q31W [1,3,0,2,4,7,6,27] [101433375,48031,34805279,47903,5023,2511,5026703,48183,85559,85823,42863,7838495,58943,4302367,21311,17983,17967,21871,2813487,86079,59199,18818335,4306463,25967,43119,59455,86335,7820831,10863,65903]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_33 : LevelN true q31T 7 q31d7_33 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x1eaadd662cc47b360d95c7cdb599995dad25956,0x2cccccda32adcfedb599b6b36fbcfb7aaf55555,0x1555dff7f6e7654ea756e76547b07b1995559b7e7,0x1577dbceaed695566e75595555555555576ceaed6666,0x16d1956e7655b6b6d6e7655b9d17fb2a8bcdb9db6aaaec6,0x2db36ce8c015db8fb6f3abb59b1230166022f3fbf9bd98b322f2,0x2cc49d18b72c4dbeeccdcb1369c9e4cefbee74,0x67239d026a2f99e718d59e745ef3ceaa3001cf3cf38c7264e881367,0x67d279f4df7df7a5900fd034a694a52d6b5b870b0739,0xe9b7bdef7bdeb21f9ef7bdef7bdef7bdef7bd666,0xb337fffb3333bbbf7bd66667777ffff,0xb7bbbbbba302777ef7bd888888fffff888,0xc43bbbf7bdef7bdef7bdef7bdef7bdef7bd8,0x18887777ffff6f777777774606eefdef7bd,0xf7bdef59bda1a1bbd99a66fff66fffff6,0xfbbf7ba3a30477dddf77777e48c09df28c0ddf7df77,0x49792efa23047725ef3c97e487e9dde777e5ca4f27,0x1793264f2a951dfbdffffff6eb75bd182a967766,0x1664547ec8b319bfd1837fff2460f8dcbbffdff9b177bd6,0xcd37ff7bd6f38afd3be2bdbffffffb33322a46f,0x7fd166b37fb37e372ef59bbd6fff77ffff66,0x5bfd9bd98fa9ffe5cbff92308f53cbbffd8bf6fd8,0x19bbd994f9eff7ffd4efbde5379184effffffe8409152a306,0x3e8b39173a0ecf003ffd4fa0f5f52a7777de395e89bbd9b77,0x1ef7afb95378fbbbbbbbbbdee5cbdef627777,0x82f3ff2777ff7777bd79dffdf128af62bc077f,0x7fdddef29461579184a97f7f7ff7ff77f77f7f7,0x1fc4840c00454d8bd183ffffe2459f891743bbde05e07fffa308f,0xc992f3bcf2679e742098d8d3e67ce33bbbbcf3bbcea67,0x6733a933ce8c2ef4f79184ceeeefbbeefbba8e8c31e7777,0x5df93f2e5cb972cf2cf2777777751f9151d49ef7bd,0xf7bdef7acccc8a9ffeab3bb4d33626409f37fff9,0xc8e23bbbefdefb633f7bdef7bdef7a84151547a30d8918,0x357bd002604c0fff53ffffea4fbbf7aa5f777,0x77f6460bfff1ec8c37ff3fffeddef5b13546ff6,0x2ccc8b41b1b937ffb377bff51bffdbdbd9079fa9,0x7cff2fe5fecccca793bbe33e5d03da07b79dd4b97,0x1bcf3bbbbbcef3a106c69f19de79e75352a3bcf3e64f2,0x39924eefbeeeee64f2326f5e9327921fb9325e779f972,0x3ca4bbc9932794992eff1f1f087f3fffffbfd888,0x61154ffd5889a6ea0dbef66fef7ca95277ce778ff6,0x71b2a614b754f54c444447c7c434d1344d1a2026,0xb68cccdfa7b37e5a234ca30ece77ce77fffff,0xfffffb12ccc4e8c5bda76e4cccc8aab46f,0x3fecdedfa72fe4f8cf9c6ce372ce724ef9df739,0x791ce88c3b392737b2a16739ca2abccf9ce99cedca85a72,0x2a172ce64c993264cef3bc9e5cb33e67e53cf3f29f94e82967,0x19f399f94f399f919ef5e9f39]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_34 : List (List Nat) := maskRows q31W [1,2,3,0,4,7,15,6] [139839,140079,66223,59711,140351,21087,21167,140607,86575,38719,5983,5975,36191,239,3951,59967,60255,38751,4955,223,207,3919,59999,48447,6063,4328991,4367391]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_34 : LevelN true q31T 7 q31d7_34 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x1ffffffffeff7e23fe3e2222223e2268,0x668fff6fffff63fedffa677d328c3f39df7ff,0x1ffffffffffffffffffff888888ffff,0x311111111f1f11111111fffedfffff9,0x39461f9ce5e4e5f39ce504ee673a64e7379187e733a310939,0x32733c9ce739ccf99f3b733cfca79f39f66fffff,0xfffa3daefff66c5def5a699be3bfdf3891e39df15e,0x3bb33322ac6fff45a4cdfecdf8dcb13362ee2ea966,0x2cccd1f1ecd334ccd8999a3f17c37b6266,0x74e5be2bdbffffff9664048cc49c4c5bdb1362,0x3fffecccda347ffb7b7e9cb3ef8dc9e79cf2,0x1df7df9139c9d391e57af2858dcb96372e5cb922adccf99f4,0xf2e5cb9285a72e4a1673ffffe7c9686863f3766,0x7bfdfef9fef7f7bd7b72599989440449666,0x2c49326f5e92492c59998925999896,0x4924924f22492599989dc9dfbffd,0x7fe6c4c82d59a69bffffdbe19a37c57b7ffff6,0x599915737ffe8cdfecdfa72ffff6666249,0x2d3b72ffffffffff2c598b7fb1249f,0x2841c99d18893cb972fe5ffffecccc598f9f66,0x59bfffffffffffffffffcb3331ffff,0x5999bdbcb16ffffffff66662cc4a0946,0x96fffff77ff666f666f666f9f96fffbc9,0x4c99e79324bcef24e9a4f3e9a1ccf9d0ce67421067,0x499ca31124cf3cf399ccfbdebdbf2e5cb94e77e5bf2,0xa8e7928e839793a8eea39e5cb972e59e59e479151d06193c8f2,0x1249e5dffec72bd1300136fffff7b7dd9b7ff,0x1ffffffbdcb97dee553c00fe57bffef72ffffff,0x7fffd89666455e4e8c5bda76e4cccc8ac746f,0x3fecdedfa72fe5fffffe71011580311271316,0x3fcb14f8bffff1031011596989bfff17b7e9a72fff,0x1ffff022afc40c48c48aa03e7c1382fcfffffffff,0x7ffffffce988ffffe29f12109f420fe6746265084a314ff,0x7fe499264cf3c9f9fe49d342825279d04a34eda19c9,0x12492499d18a99c92674128679e79e79fdbc9,0x326ac9d094406492511d1264cf3c9933cf249251599,0x4945b249d279f4d279f4249251899249462c4a311,0x4941293cf3cfc904a724129cb972e4492504a1e4825392094e555072f2,0x4944084924941caa3a0e551c92515a1249e4a3f2d09,0x924a3142797fffb693b100094128c67fffff,0xffffa0cdd397ce8251066f801cbe741293ffffb7b7b2205f,0x7ffdbfd4fff286689bbd99bcf7fbfdffef2,0xefbde515e462fbb337b7fb37a9e4ea793e7972c9df7,0x2499cef7af6ea4f252a791e5cb972e47912542339,0x28c449e4a172508f26f66fff6666ff6e4cccca26,0x28819994a9e5c99998b31ff527972e5c945c918c72666,0x2ca7937ffb7b377bff51bffdbdbfd9079ff9,0x4fa9f3fcbf97b7b2207ff53ffc999994f2]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_35 : List (List Nat) := maskRows q31W [1,0,2,3,7,6,4] [3055,2991,2142223,24415,24411,70491,30303,30239,33471,70623,43615,18111,5087,3551,6007,5975,14271,13503,26815,5055,6335,12735,15935,3519,5943]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_35 : LevelN true q31T 7 q31d7_35 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x77de73cb972e4dedc949e4a1285cbd42f527972e5cb9372,0x5b9124924924a848c649279723c89e4a7929,0xf2e5cb913b9dc9462279285c942e58ca791288209249,0x4a950942524928ad4924f250b96849249249,0x146344f2e5cb972e5cb972e5cb9722773b93c8f2e5cb972,0x7972e4492791e5cb9722510492492492791,0x24924924fffff7fbffffe492c515b1,0x3fffe492d3b72334c711415d37fff9883bde,0x38b73fe49ffffffffffffffffffffff,0x124946367fffc92714f8b979f249249f,0x3ffe7ffffc9249fffffffffffffff,0x1fffffff888888ffff88888888f8f88,0x6222223fffcfffff92493ffffffdf,0xf7cf2c57b1728bd1c8f924cc663e7ffff7f,0x1dfc924ee77ffffffffffffffffffff,0xffff924a2b73fffe4938af62d3cf9249,0x927fffcfffff93b93bc9bceef79e4dee59,0x39cdecf2df7df7def5e9f96fbb5e6bc6f5e3caf72df76,0x49bcd78bb3bbbbfba9777786689bbd99f7,0x1dfafddca9925f77f7fdd99bddfd9de4ba96,0xb20e5ea9ea9e4a3b333434333334cd33333209466,0x2dbfa094fddbd99b933697918e5ee5ba8fffcb7dde4de7,0x73caf677df7df7dcded118e5ebc4fdebde7e4de7777,0x6f72ce6f72df7bc005e463b3f2bdff7b7def3c49e34499a6,0x2092044193354fffa8cdddf7eef25cbbef55dd067220a7,0x179dd4bbbbba0cebe3bc95325fb578ddbd99b4ca31ece66,0xccda7fff2668df78df424e77ab950339ce728ae67,0xe74ce739ce76e9cb3c906a66f49ce77def5e2499a4de,0x6f49baf5d25061debc830f37b3a4ea14f7af4f382f00e4a0c3ca0c3,0x1ce4905c8c7c08832ecc6206601b00006c37b273790149,0x49cdf2ecdc005c54dc737aece419c474c9ce739,0x120462bc918c9ca0c305e463b93790149ca0c3777e33e5dd06aa32077,0x4979de4befb97938cee8355106bbceea5def3ba0d5c67,0xbc993254c992ef26f3de7bd26f5ec6cdece33bdebc6f1,0x1bc6f5e46433a853debd3bbbbbbbbbbbe3232277ca32377,0x1bc8c91dc9779d192bbce8c99d4a2847bceeeef7af633bde,0x37a750a7bcef7af664f1b324993250672210326a4e8c9e7a9251941,0x3beeeef8d264a0ce441d264cf3a992f79ef20cec67793264a977,0x17c67ce3671b39ce49ce728ae8e67cf23bee72835339,0x39ca2bc9f3a6737b39cedce9a72ce64de7bcf26f699bd9,0xde41a97aa54bd78de378debc8ca6750a7bd3debd3e739ce739,0xbe64a32ace5d195e7273946599c939cce8cb7399d19767445f19,0x6f49ce739ce6f66a66f4fcb397c6e33debc74c79197e3d8f1,0x4f2d2746613e9c91989df739ce3698d8f63d8f698f22bd9e7d34cde,0xe6f63b8ee3da69a72e59cc9bc8ccb1c44217b445757b4bc8ccf1ddef4f7b7,0x4de4186493271a4e92679e495324c9bd7a4a853cea11d34,0x4e97af6867462ca1231a33a334bd7919ace830d061a0c3]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_36 : List (List Nat) := maskRows q31W [1,2,0,3,4,5,7,15,17,6] [349775,565839,350799,566863,272479,173151,351263,352287,80031,567359,353311,568383,569375,81055,109727,570431,354335,14154007,19735,6812703,19863,23963,112799,47415,47911,355391,356415,571455,572479,357407,573503]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_36 : LevelN true q31T 7 q31d7_36 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x19325e77933c9933f2e599f3ca7e53f2339dcef3efca7,0x33cfca746697af1df733cf3f29ef5e9f94f26f54a8f79e4de,0xe8a14f9bd9d2a54bd7af5e41b13a853debd7a7bdcaf72bdcaf5e7,0x6f49466d7af3a337cdee48ce2f5eca33937b7df7bc4de9ef688c72f5e,0xc9bd52a49bd7b9729ef72a952f5ebd7919acfcaf5e9ef72bcf267,0xbe5429f33e3b8edebc77dccf3c9933c950b49d42c7679e79d42,0x19ef4f7b94ee5ddcbbc48c9898999bfdb7ef77,0x7777dcdf1dc92f573d91ec8a804924e4e791,0x2739334c7428cea66ff6de237df39dced249f,0x7ffffffffffffffffffffc92515f1fff,0x7c92715ec5cbcf924924ffff9fffff,0x4924966662510892599989264debd249,0x92c5999892599989d84ec249249,0x93e4966662492404924002060362,0x4920202020241fedc81382d7576aee26d6,0xd8dac6d69a6b58cdb3ff657115f0a5381249,0x27fffffffffffffffffffc92515f9fff,0xf924f3cfce8397ffffc924924ffff9ff,0x7ffc9249c30c3088270af0ae30384d1136c,0x3ffb0648f8529c220921c30c30fffffffff,0x1fffffffffc30c30c30c30c30c30c30c30fffff,0xc444444447fff9fffff0848421bae01f,0x83ee2404924002045aa4058b120ff6e40,0x19c1f73792c58b7f81a76e5730092589,0x12c02480b136b5ac4d76b5731336cffd83,0x923e14a702711249249fffffffffff,0x1fffffffff26c51605bfffcd8d9acd6fff,0x7fc924924ffff9fffff249275d75,0x3ce3d48c7fe3d84ddaddae2d7554920249ff,0x27cabaaba82e05c0c40c44a0282493e490680,0x1421375fd762249249b94dc8424924927169890849,0x4924924927baf753ab6adce4927520,0x124ebb3f6793700188809241e7c9f079,0xdc005c40038800c4490233b2480808108483401,0x162496f3e480f83cdc005c58b31666,0xb12408cecb101072072000f83ee206036220,0x92408c54809200001ede4dc088980669a94,0xcdb090101240518a924926868a51e069a0ef1,0x8c74a0f812a4a93a1d09339462c49250849a1,0x1a52985ad84c004db2efffbb66caf39af8529c2adc0,0x4175ca6ea510675d75dadd440af5e2b574a4d6ca0b6b5a6d96,0x1fffb6cd83cd87c294e16cdad6cdb36cd299cf3e2,0x1a66942694c2d6c26266d9ffb3813c38529c0d5,0x1249a1b66bb57234a589b58da94b4d35ac66,0x1d9ffb384470e14a70249a1ffffffffffff,0x7fffe94a509251609ffff249a5294ffff,0x1f24934a529fffe7e94a5294a5286b18eb,0x36b4d60215bb5a69b65bffedb360ebac7c294e1615c2,0x1bae10842]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_37 : List (List Nat) := maskRows q31W [1,3,0,2,4,5,35] [44863,71927,34935,72055,44919,72183,72311,44991,7117239,52586423,52681631,52774687,52867743,45119,45247,52957231,32764079,53050287,32857135,45343,73151,19263775,19263535,73279,73407,13215135,13214895,73535,45471,73663,13308191,13307951,613705231,13401247,53601439]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_37 : LevelN true q31T 7 q31d7_37 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x36b57886318ab98009b662fffc5b360f0c07c294e02,0x3615aebb5d79b8b120e7c58b9f17379b6b0b1400502b84c3,0x1140c4839c5915ac2bae1084215ad6c56c58ad6b5d6,0x75b7120e7b45810d6d6c3b710f3647c7640a7cce2e671715856,0xda2c046796b41b5ae467b6b320c018ac3b20e7b66d615ae,0x22bae10842b584280021b16a8cfb5c4c83007cd81e51f1e2,0x3915856baed75e6e2c4839f162e7c5cde68ad647c76cdad6b20b1,0x3cc8b401026731ad6d5026204c1d879c56123e3c42ce600086,0x38b5467fae2641803409b03b5b36b67162e7c48135026e180b0c308,0xc3371710423c0758eb1460d871618066889b67fec,0x23b710f8529c2238a389b8838602c30c2219b8b8821,0x701460d87161806222199987c5c430842188e28,0x3c4dc41c30161028468111102132341109986210c21,0x84380b0c2204c21043102810841ffffffff,0x12cc5bc6ab0da76e5ffededede0555ffff,0xff90011a10004b78d561839c1cffedfffe0f6,0x107aaaffffb6203100083c6ab0ffffc1fe0,0xf801ffeaab4a616b61300136ca9fff5366c1f0e03,0x3c28318c5c31ca82a52926a49a9440b35cb6ae949ad9416d6,0xda69b65bffedb360f8701f0a0c63b70b66d4a5339,0x3c73994cd282478a2c90088ae1006210c54478a2a5282,0xdd7084b5d299a88f17240020a9aa343d6a031d1d4c8c54,0xa3c5a82a52926a49a9440b22478a2ca3c5cd2873939d7201a027,0x723cd294a6739e7c540891e2a3c515287402344063c4834,0x1d51a2eb8e831d1a027c8f34478ba6694a63d8ef1cc7699777777,0x5dddddddddddddf39ce739ffffce73977,0x5dddf777df39ce5dddfffff97bbbbbba3467,0xbbdd7574ae99ce16c2d9ccd99b3addb3eefd976cf,0x39cd4cf0a5386aedaf26eefbf47af21eb77ffddaa347,0xeeefbeaeefcb5bae777792f4587390af8705ef9,0x2e8d19df7dc75323a5294caf39cbd2925d6bc30c30,0x1880870af0ae306c2fec265ae6d9ffb072ca3e14a70,0xc45fcd7f065c2b96b970c301e03889a268d1b67ecf,0x70c340f0a53876feeb5fcccc77dc8f461b7fabb9,0x4eecda36adb59999b4dabbf961bf834a078703bed,0x43b8f408e94a5321da1d034a673a6d0d2d6b5903855,0xd74a5732d736cffd83c48f1c7c294e19ce73ae6ae739,0x3cf891dde7fffffffffffffffffffffdb366,0x736ffff6b359acd6ffdfff76cb65b2d9ff,0xfff2fffffce51a46739539af156a739b58741d339,0x33666cf3e2d9f8bf662d9f6b699e14a70ef3f2eeba9e7,0x3befbed23e7e435717ffe2551a4ee4ef579f6ebb75d39f5,0x1d67e7c5899b4e4b477795d2873c38700877cce8d2339df7,0x47a6474a5288f2f21c8733e74cd299cd29a720d249,0x5e779274d0e93cfa13bee499f7dc648cce8d2b7,0x1dd59d59c8c6491f54f2eb72e4c3df71ea767fec,0x277dc93b9d4f224924f233a34a27baf75d75,0x5b5657557f7fdf5d47b07b15d55575d77277d55]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_38 : List (List Nat) := maskRows q31W [1,3,0,2,4,8] [22847,4871202895,4871202891,26847071,9791,9783,6655,6647,7295,7293,3078302,2237599,888287,3071343,2566495,37055,22911,891487,22975,5397743,705391,37119,37183,37247,37311,6749663,6747807,6747055,4377183]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_38 : LevelN true q31T 7 q31d7_38 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0xf75d7adaf3a34bd7564699aea3d9b07aebacf75d8b500000,0x2aaaaeab5395873908f8701ef3e77a50f0e14a50a9,0xd4272739249249a5286728d2aa1e44d339,0x739ce73939c9ce739a70a529c339ce4e726a54,0x6a54a529439ce72739ce694a50e72739a5294,0x1a5294a5339ce739e5c94a07ace70b5b0996b9b67fec,0xd74a579e1c28a2a70ce73953c94e7bdef7bdef79fbd,0x1ea3b4d754768247688ed05fffeeeee75d48d00f30fffff7,0x2efbff1bbde33f7bdef7a885fbdef7bdef7bdef7bd,0x3d4769aea8ed048ed11da0bfffddddc5aa3b417ffffa34d777,0x17ef7aee8d39ddddddfaddef7bdef4b311a01e6,0x47fffede8193777dfbd6428ddef7bd6666168c2f,0x1ffff6f469eeeefeddee8eefdea146ef7acccc2,0xe8c2fffff437eeeefdef7bdef7bdef7bdef7bd,0x7a2d585ffffe8d41dddfbdebba351777777777,0x79fbdef7bdef7bdef3ebaf3b6adcffcfde8b5418c2ff,0x3ffe0f46a4eeee3d587ffffe0fdddf7ef71c77,0xbf7a851fbdef7bdef7bdef7bdef7bdef7bcfaebce2,0xcbce2fffff46a6eeee2d51e00bffffd1aa3bbbf7bd,0x2ee8d55ddddddddfbdef7bdef7bdef7bdef7bd,0x3fdef7bcfaebce2979c5ffffe8d59dddc5adf82fff,0xffa3577777ef7aee8d61ddddddddd5f40c9feafa359,0x1ffff56e46b572bded4a9ffffec8d3ff9d1a9ffabffb65,0x7f9fd5f41c3faeaaaaaabe7c83feef46b7ff2ddffd,0x3da977ffff191a6ffb2350ff02352ff3eaf9f41d3fcafef,0x1bbd5f41d3f72aaaaeeefc6469cefa235177c711aabb9237,0x1df7ddc63755f7de4caea5dc488f1ddd546b0ef3bca2,0xc9564aaeeeeefdeffffebaf7aafa35c77d75555f,0x2afe257d557d5eff7ffffcb311f7a3fef7f7,0xed6dd9956fff66f576f7ffbfe55d51aeeaa923,0xf7a3ffef7aafefceaeffffe8d5bff5d55555ffff,0x55e67aaaabfdeebcfffdeebeeffedfeaeaa9ff,0x20bbd5555f57fbffd6e7d5bfc7de8c1e7bfdf,0x1de7d77ffff46afff8bf557fffc00f55557d555d5,0xa35875555559e55559d59e756754ce55777777777,0xaafbcefbbaaefbbeeeeeeeabaaaa8fb547daaa8ea9,0xa8e557777777dddf7695563aea77ef77ddfbd,0xf5f7f77777f7757fd579ddd577f77ef7bd,0x7bdeff7baeb2f3ffbb9d75234079ce3ffffdddf7,0x3fcfdecafdef7bdef7bde9662340c6c3fffff6,0x3fbbbeecda37ffb3bfb77ba3bbf7bdef7bd,0xf7bfcfab6adcffcfdeeb7e7fff81dc7adf83ffff,0x83ceeefbf7aa5ddfd546b9ffedcffeafedffff,0xab7235eb95ef6a54d75555555fbbfff9fdbc1e7d5f,0x283a7f97ff3ddffded4bae55555dde57d1d4b9712086,0x175779df77777755e79453ab3aaeeeeefffdf,0x7aaf7fd5ffc5edeaf55efcbfcfeafcbfffaebd,0x3d77d75555555]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_39 : List (List Nat) := maskRows q31W [2,0,1,3,4,8,54,116] [3560223,17496367,2815791,149311,91967,12383,149567,37471,4191,4959,1903,3951,53343,32351,3573535,149823,27174191,2829103,150079,48955,39227,150335,150591,12447,5023,1967,4015,32415,92223,8951607,18239,18231,9084215]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_39 : LevelN true q31T 7 q31d7_39 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x83fbdfe9eebfdd6feffef5dffdbd5f3ffe0,0x1ff3edeafabf7f7ebeafa9fd55555555564ab24c9,0x154aa31eefbee377577dde5554aaaaa88f5555d57567,0xab2aaac992abbbbaafbbeeeeeeabbaafb5475769,0x547548f7dc6ef2ba9755dd577554751d577f6f6e7,0x7ffffbfdd75555ff3aea47de8ffbdfde7577f,0x556f555d5bbaf5b5d59bcf96666666d51af8f5,0xb0d9bffdb5df56dd9b4e5af2555ffd9feab23606,0xb336ddbfffeccab36d665595dbd9fbb59bf7f,0x779f91d4eacd3ed1ee3df6abb7757766ffffff6,0xb201e66f46c2db599080337b6df66fd36fedffffff,0x1ffff62ccc8abc94048c5bda76e4cccc8b0b46ff,0x1f66f6fd397f257131620638999bfd9b962f,0x157dbfcb3235f6625562dc9b9332ad899555d5,0x2eaaaaaaaab39d1523577df75463555577df4d34d15,0x516daaae8aaaae8aeddbb76a10adbbeddf6ed576ed755f6aaaed,0x3b4f2da47bee3daaf2daaeddaaeddbc95dbb5dfffff5,0x3aefbefbedfc7daeba6dfdbf890856ddbfb7d5577dbbeddd5,0x76a362dbb716266ff77ffe5b77df7dbb77e5b55daaedff,0x166ffbf19bf5dbfffffeafeb7e1ff037e9a72f,0x1d3fbffd3cfa9ff1df8c3079ffffde7d77fff,0xfffebcedfffadf9fffe0d676fd34e5f264c993267,0xbcef25057a0c9d159d55559e79f4339d1469d064ce82cd469e79e7,0xcfbcf3ef3cfb76eea36ea328ea3a0df41beea3ba8fb55daaaaaa8fa1,0x151ce9b76eddbb76edefff775195dceba9dd466df7fff,0x1fdbbffffedf9d46fd2a7cea36dffffffffffff,0x3ffffffffffeccccda3210bffff6dadb5b56,0xebffffe8d8db56d7dbf6ce8d927da8d97ffffbdef7bd,0x1ef7bdef7bdef7bdef7bdef7bd6666168c2ff,0x1fff46cceeee2d585ffffe8d9ddddfbdebba36877,0x5ddddddfffbfdfff6662c7fdbfff56f,0x3ffecda8f561ffffb79df56ddbf4e5fcbbfd,0xfb336edbff2663a9d5be7dbbcfbedffdff7ff,0xfff3a361ffff46cdecdffccfdbffffcec8da5999b6ed,0xffb368da6dfd7ffd1b1fffa367f6f6f3e8433f97f2,0x1ff66ff669f5ffd5b4e4f3c946c93cee8da1554e939,0x19d06520af9e7de79f793264c99e4e8832959f45679e7d36eddbb67,0x3b77dbb777daa3a365dbb5df6ed3cb69daa328db546db3eddaa3ed,0x151d47dbb76abcb96ddb3fa8dffb76ebab37fbffbbfed,0x797fa8dbefff3edf579ffd5ff46b3ffdffe9d7523,0x1ef46afa064eff7f7e7577d7555557fffd557d5555f,0x75555d75d55e72aaaaaaaaa8d815e7579d5575d55555d79f5,0x79d5e67315555e7d75d75eebdd6ebb9f5d79cf9f66d75,0x15754197aea0d51586a0d51b520cbd5065ea3d587a83ffd9b7d67,0x3bb369a72d75975e7d75d75d55d55d51ad6baa35ed754759aa0fbe7,0x75d79d5d39d5551b06baa369579f4e741f6aeba6baea8ac35d51b5a0fbd74,0x755505aa0b557446d8aa0fb46daaa0fbd55d507daaaaaaabce82d55e72ab16,0x595e7579f9d5555e7e7e75555595655995555e7]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_40 : List (List Nat) := maskRows q31W [1,2,3,0,4,18,8,6] [151135,8937503,12351,12495,2804047,60255,38751,4303,2795855,23454239,59999,39519,92511,60767,92767,239,3951,53311,32319,92991,39487,57151,151359,46911,92479,80959,60735,92735,91199,191,175,3887]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_40 : LevelN true q31T 7 q31d7_40 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x352a779fb276ede7e7dff7fe7e73a9d6a549f1f0f71eeaed,0x2aed579f1f6edbed555ffffff3ce045600e724f3b16,0xff2e79f9fffff9f5e7d5161e9cedffeafb7e9a6df01,0xaa598ffb2aab7faadb76faaafff95408da80a9,0x12ab1579d5e7d75555555555755575672ae88db15549,0x5518f7577dc6aaaaefbe8aaaaaba69a2a8b715555574574,0x2aaaaab8f95c7dbe3edd5c7caeddaeaaaeaa8c55d11b6aaa923,0x1df71eddaaaba68aabb55daae8aeddbdfefffffff9,0x2cc46843587ffffedfbed6dd9b46fff6f66f,0xe9b7f6f7ffbfe79f5416baf391f3b0fffffdbf7e7,0x67dfff9f5e7d74e76ffffc4dfa69cbe499264cf3c9,0x179de49d343a4f3e9a4f3e8492aa3132a99cce67,0x1421c672679e79f79e7de73c904a724129ba094dd04a28e5072a8e8395477,0x151dd473a7251f969b547dba124aa8c50aa791e5c89ff,0x1ff6d2762001280918cfffffeee83374dbeaff2f,0x19d04a6fbf7ffada4edbebaefba0946df7ffff9f7fff,0x3ffe83374e5f3a094f419baeb53e741293ffffebafffa35bff,0xb5f9ab77ffa3ef47779eff7f79f5dd5fd55fff,0x7eebbd5555f979fb7e779e5e7d75d75d39d956579d0879f,0x3e477e30f113ede779f9f7c5899b4d3973f6fe646ddd,0x16eb5fcdcf7f331ff23403cc32dfec4efb5b766,0xe8ccccab6de766e74624cccda6ddbb6a54ecfd93ca76,0xcec832e7bf35d77fdfea549d0618f71eeaceace673b9de7,0xebabaaababa2ba2a47bee3255df7d152aaaaaba1,0x2ae9a2a492aa31324aa5061aa842154187ba0c3dd54186554187c95,0x2eaaafb74576aa47bee3255555555d392a492aa314,0x492abbebb7ff7df7df5fffff6ffe7d6fc3fe0,0x28421061f2f57c1b9dcee0f555f6d1562a811b7815255,0x163feefb76ffefbeeaabbaaaaaaf83ffff12370ff,0x591b8f811a97abe7d074ff207a372ffc40ffef6a0317815,0x2aaa0f46e40fffbafcfff56ebafc000006bf2e6ff01,0x4ab71bafcbb95caaaaff82e6c406fff2ab106380,0xf2f003c18bffd5001074e2b80aaaaddffe0fbf2eff,0xf7b52efff4197ede0f3eaf9f41d3fc81f72aaaac0,0xfdcdecccc8d7caac5b9372b8006660322af66e40,0x206555c57e0180ccd8b15f8d8b95fd8befcfc400001a62,0x1c4843cf809bf18e2bf3172c57e69a337dc0f0620011b51,0x5562041960e40b980060015607202aaab7e62c4ccc0,0x16c4c8c499b962fbf991b9fb23746bf9998b79284318b72,0xb7266d19b9626d3954a9cb94f3e3b501c81cb972fbf3f1c,0x16bf19065e97e0007c83441866fc3c800003ee07b0312375,0x100191bb0008dbcaac417e02e062001500000e40555567,0x277dd5d1541860bf1b9292aa955061fa9f53a14187a68830db46,0x3a12492492493c90619e44aaaaaaaba2ba1,0xa31324ee772aa10857456fe5742492511f125552aa9,0x24924a2dd24e9a69a124924924a0c355061f2,0xaaaa0c3e4af2e5cb91249418655555555d15e4518a1277,0x9dcab7f2bc89249249249249249]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_41 : List (List Nat) := maskRows q31W [1,2,0,3,8,4,6,5] [10047,12607,6975,11839,32351,28511,26975,53599,10079,12639,25439,31839,7007,28255,11871,151615,151871,152127,152383,93247,152639,93503,33391,93871,94127,7291695,33327,94383,8935,22127,94639,5033895]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_41 : LevelN true q31T 7 q31d7_41 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0xceed278cc75d48f7dc7d7df7ddfbdde48c637de5,0x5d4ba0cf79ddddde4a97792fd97ad2b3316623,0x5b7df761b6fbabbb0c636dd999068b373b36d666,0xb3320d1dbd978dd9e73a6a8ddf5d091efb8d5c7dbefbed6,0x5b7e38318f1f6f2e9a69c738e4f3e3e9f49f4d36ede398fbbaebd,0x16e7d5b523df71ebbeedb918c677d4ea493aa315,0x249d492025d555d5d15d0e8a9df7df7df7df7,0x77df7df7df7d8aaaefa2aacf3abbefbefbefbeeeefc6,0x17d1f1c7237df7ddc637df755e4caea5dc488fddd5,0x1779dde514955ddde4c99e779de7933ca822349e7967,0x5499ca97777777de7dddddddde546f0efa237977,0x54a37a7725c48a1b77551413befbbceeeeabbbcf28a7,0x2abbbbcf3e9278d24c9c70c918f77df71ab537df777,0x2eef2c953264a0cf4481264cf3bcef3ca833e4a97777795f4,0x32e92a0d19e73a6847a6fbee834463577dd5d38e69a68834516f20d1,0xa0d19e7d279f4d34dbb76ed9325e7793a204cd279e7e393cfa1,0x19ce952a204c9d0264e8bbf79f79e79de7928dee79dd1be4e8344cfa237d,0xcf3933a04d45f3bcf3a2f79e7df79e793274409b3cfa4f3e952a6d,0xed7978cf3ce74d11bf69a13c7063df1f6fb8d5d37df7d15,0x2842b441a32e92f1cd34d38e22dfe39c7279f49f49f4d31dc771f63e925e7,0x2f24e9a1d279f42493399cd43399d1a56f3ef39,0x4ba9c71f4d34d2723df71abbeea92a4a93a1d09,0x24ce8c589339271d2830fbfdfffff2cc47bee3,0xfefbfefb5b766d1bff6b7b37a0d2dbdffeff9e7,0xea8dff5e7247bee3ffdf7df6fefceaefffffaeba73ed,0x1fff9f9ff9f6fa0d4c7db7fbffd6e7d5bfc7bee3079,0x1dff7fde7d77ffffd79f17eb7e7fff8359c1e8361061f2,0x7dd5755dddfddda5558eba9dfbdddf7dfafd,0xefbbbeeaffaaeeabbbcba765eca837d06faaae9a2aaed,0x5546c5b559e73aea77403cdba8dbeffb7f7dfff7d34dbb74,0x546dbb7b2f5a56662cc776403c80799b7df7ffdf7ff,0xeecccab2bb59999b4dbaebdd7badd773eadab73e2,0xebaeaaeba801aa36fd67df56df707ff837dfff70034,0x504a72d5ddddddddea547e7a9511d7d4475ef52a3df9ad4d77,0x1ddea547777777a8eeeeef52d52ba574e354b5a6,0x3604db3ff65610d7c294e126a49a952fb8ae05d3526a62,0x10616c2c00001b01ffe0d9b2bce6be14a70d415102bd4,0x17e7a92d4bf35d6a3bec77777a8e893ddde5752f51e5,0x2eeeef514bbd477777777777777777777,0x2fcfaebcfffffce8ebf9d0883bbbfffffa380bf35bf35777,0x2eefbbeeeeeeeee8341ddf0c30c2230af0ae306,0x384b84d1136cffd835ac7c294e1112b4a14759a20b6bfeff,0x505b5d7fdc8eb105b5ff7fa0b6cdb36d107ea0b6bfeff416da0339d107ea0fdbfeff41fa0,0x7506a82db37fa0b6ca0b6ce6ffbfe4c9933cf27e7f938fa79f1f6db6d,0x369f4c7d3cf8fb96b3ebbef3cf3cfccfdbf8fb6cf8fb6e3edbb67,0xcf6b5ac812d088d74a57300136cffd835ac7c294e156ac9,0xc9951e65541c32a0e195025da5b5d6b5b335adaa381b58083eec82dad9,0x36b5fe8b96d6cdb4b696e65b4b5ad7fe9ccd399a20b6]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_42 : List (List Nat) := maskRows q31W [1,0,2,3,5,6,4] [4447,4439,2529367,2523599,11087,24671,47455,76479,76607,47551,76735,37567,22975,24767,24763,24895,24891,19903,19895,76847,46911,76991,47039,3645871,16687,47167,77119,2518815,4572447,41535,23743]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_42 : LevelN true q31T 7 q31d7_42 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x1bb390033582bbb36cda6a4d4b5b390231ece4083ef20,0x3906739cec07ff8366c1e723e14a70d418f673642936,0x1ca1c7b800b8175c0b91d65c844b37fdd9cdb36cdb36cdb36,0x39b66c00238200107da1120673905ff906a8ddc083ef5cea0ce6ff,0x28a4affca0b6b4b641e16ca0b6b5ad6e62383b599a33688b136,0x6d19cdb36ce736cdb36b5b3a7331ecfcb6fb5ad6,0x3aa381b5b92383b6dd96c7d6db6b4e8b9ad6db6d2da5b996d2d6,0x6d3e9ccc7db506a63effffffffffffffffffffff,0x3b6dadbffff6db6db6db6dbffffd1c272d796bb759f5,0xffeffbfffffed9d06a4fb71f00000616b61352936cf,0x7f64cb5cd352935d7231fbaebaf6b75e40b35dabc56b5b36,0x39cda6a526d9ffb2608669a949b39e7c57b2b5ad6b,0x57c65ad7c6e33ba3b44769c6e31e3718eeefb8d00f847c6a538dc6,0x17e33ad6b0ad6b5ad6b0e42770ba38577df718500fa01f,0x842318694d1615af2177d021d32fa3ad78e2d6b,0x56b5ad06aa3c00f183c65ad06aba320774780835506ae39bbbee3404b91a0d5,0x1a51067638eb5ae558650d281c84efb43b8d6b1d16b,0xd321da1d034a673a6d0d172f1974a1954a386965277,0x1967470f3e3bbee35ac745ae92a3bfa531b1a79e59694c6c765,0x1c75025d17790672c37a50d29bde9f71ad63a2d74537a94c6,0x1bd7a746437af29bd4a29c7502cd16b5ad6b5ad745aef63635e,0x5dddc52ca2a529438d8c7777dc72ca3a5294c67,0x195d6b5ad6b5ad6b5ad6b5ad6b5ad6b5d2f63635e,0x1777714b28a94a51dd1913bb894de15294a3ba3787,0xbbd294a2d6b5ad6b5ad6b5ac3909dddf71e81,0x474a5281c872eeee1d022a5294cbe8eb5ad6b,0xad6b5ad6b5ad6b5ad6b5ac390e5dddc3a0454,0x34a51dd191bbb8b4c8a94a51dd1bcbbbd294a2d6b,0x2b5ad6b5ad6ba5ec6c6bc1c60de5adef3a3247777129,0x37854a529bde7464aefbee3537874a528a5d6b5ad6b,0x56b5ad6b5ad6b5ad6b5ad74bd8d8d79dddc52ca2,0x1a5294774710eee2537854a528ee8de9dde94a516b,0x2b5ad6b5ad6b5ad6b5ad6b5ad6b5d2f63635e777,0x2e296515294a3ba325777129bc2a5294774504eef4,0x694a2d6ba951745d38d538d52a543538c77a9537a831d4,0xd40846ba51726a49a97da8b0d2940ac210e4277a81,0x771a01f08d74a2ea04210d4ce64d40871ca952a2e8ba20ce,0xa3d80d40f19067549352a54dea54464f52a6fb8ea646ba51726a2057,0x352a54475f525a88ebea29a8efba110a8eeef2d45352a5496a3d4,0x5ea545351ddde57475eea5d1d7bd47a8f2ba1107a8f511d7a3af,0x51d7a3af475f52a23af42208ebd1d7a110475f52a23af475f51193d4475e8e2508823af475e84411d7d4a88ebd08854,0x3bbeef52a3bbbb84210e34b2cb45d178d8d264cb29,0x54a93bcf3ee35ac7c65af8d8d2cb2842a72b52bc8434,0x4d08439ce74de7cee3404b91e694c7b4e410d29c294,0x1d33a6d08650d288088390ed0e81ce74db4a201f08688e2b4,0x210d339d368694a2ea71966a63877a9511c5d4a9bee3a81,0x235d28b96a28352a5496a5294a49a926a5f68bbd8e2c37b1e,0x8694def4fb8ef0474a528a0ded2f5297a746537af697a94,0x74c7734]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7_43 : List (List Nat) := maskRows q31W [2,0,1,3,5,6,4,26] [30783,30779,60987,31039,31031,83759,31903,94527,8887,8767,8759,33719,22191,22063,88895,154431,89151,49215,94783,95295,154719,154975,155231,95583,155487,155727]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l7_43 : LevelN true q31T 7 q31d7_43 := levelStep_fast (nl := 642) (nx := q31x6) (hExpand q31h7 11 11 2048 2048 [0x6940cb5039506a66a54a952a4b51078d294a056b09506a1,0x3bd4a9b8e5a835d28ba524d49350340cb5039506a66a54,0x352a5496a20f1a52940e4390ed0d40e8141e34a5294a667,0xa32acd4c773a65078d294a549d1bdd4c767a5294a068b5ad6b,0xad6b5ad6b5ad6b5ad6b0e43977770e8115294,0x68ee8cadddc5a6454a528ee8df1dde94a516b5e541,0x6a656a0af21c87212134a5299cce8cb339a98ee74ca0f2,0x1a5294df33a32dce77dc7a6474a529a720d032d40e541,0x6a66a54a952a4b510795294a0721c87686a0740a0f2a5294,0x1a5333a38ccd4c773a650795294a549d1bed4c767a5294a0681,0x196a072a0d4cd4a952a5496a71da52940e4390ed0d40e81,0x78ed294a52999d196e6a63b9d33c7694a52a4e8bdea63b3d294,0x1a5034a688e2a94a0694a529a529a674da10e81ce74,0x1dbc6e34a8f91088a1119655d28b2a653bcf3ef28c6b4096b58f4,0xad61c6c693265971a59654096812d1d64bc647597fdff8f63c507ee9a238dd34,0x283f51c72112d105b2112d34974bff4d34d34d2ffd2ffd34d34416c82d94e98f29,0x147598f2d4af8d8f69a63c1a0698f6883f71ed1197e3d8f20fd471f8f698f2112c7aff,0xdffa6fa4e8cc27d37dc6809723c7a940e9a673a4a852d1d66887251d623ac,0x147588eb107ea3ac475883f508923ac475884491d65ff7fa3acc7affd3441fba6883f508969a2112d2ffbff4,0x507ee88e43441fa8e4508969a2112d2ffbff441fba237e41fa8e4908920fdbfeff41fa82d905b20b6e34bc6,0x65d31e45257af72d344727a69c91ca1d32739c7b1e974c7b1ec7b1ec7b1e,0x74d34d337b37b4d339932f1a4cf3e9a688e374d3447278ee3bba113,0x74c7c844f4d25d34d279f4d349f49f4d34c7d8fb1f49950a649d10e549,0x147cd274933cf264cb25089c99e793a69a698ecf3a0d44227a68844f49e7,0x141a9a4e8cc27d11caa113d344227a4f3e8844e7df1f6f3cf3cf3e3ec7d8fa94,0x10d4e3057510672f7a9511cb54a9bee3a991ae945e354419d52a54,0x2a6a528833b1a4d4a524d440af45cab0ca1a503909df6877,0x8f408e94a5321da1d034a673a6d0d178dc65d2874,0x1c7914963d8f077d27472f3e3bbee3d323a5294c6d31ec7b4c7a79f4,0xe94a63d8ed29a63b9a20cebd7af5ebc1bd28574a2f7bd3ee3,0xad632b59bd251995ebca6f2950902cde5de5cb8f5ebd7b4d2f5e,0x434a1def4fb8ef04669437af68a1672bc60a39858561,0x71b2108434a502770ed473210efb8c2807d00f842318694,0x121c843a0437b3b5199e73a66f674da10d631d76b4d6,0x811cd5ad34db2dfff6d9b075d63e14a70b0a4d410842,0x6618e6c2d6c04767fec1d758f8529c0449249,0x49b5ab18eb98009b64bffe837f66c1e180f8529c2d6,0x64506ff379bcde6d7702b988c63335adb3ff60f0c07c294,0xf0bb2026d62490233a249c9249c30c3088,0x1084758eb9a226d9ffb076e21f0a538447137107ee,0x20f062062fff2761d84150153efefc5e7cf9f,0x13f53ea124924e2a95391249249249,0x9]) q31cfg q31l6 q31n6 rfl (by decide +kernel)
def q31d7 := (((((q31d7_0 ++ q31d7_1) ++ (q31d7_2 ++ (q31d7_3 ++ q31d7_4))) ++ ((q31d7_5 ++ (q31d7_6 ++ q31d7_7)) ++ (q31d7_8 ++ (q31d7_9 ++ q31d7_10)))) ++ (((q31d7_11 ++ q31d7_12) ++ (q31d7_13 ++ (q31d7_14 ++ q31d7_15))) ++ ((q31d7_16 ++ (q31d7_17 ++ q31d7_18)) ++ (q31d7_19 ++ (q31d7_20 ++ q31d7_21))))) ++ ((((q31d7_22 ++ q31d7_23) ++ (q31d7_24 ++ (q31d7_25 ++ q31d7_26))) ++ ((q31d7_27 ++ (q31d7_28 ++ q31d7_29)) ++ (q31d7_30 ++ (q31d7_31 ++ q31d7_32)))) ++ (((q31d7_33 ++ q31d7_34) ++ (q31d7_35 ++ (q31d7_36 ++ q31d7_37))) ++ ((q31d7_38 ++ (q31d7_39 ++ q31d7_40)) ++ (q31d7_41 ++ (q31d7_42 ++ q31d7_43))))))
theorem q31l7 : LevelN true q31T 7 q31d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append q31l7_0 q31l7_1) (LevelN_append q31l7_2 (LevelN_append q31l7_3 q31l7_4))) (LevelN_append (LevelN_append q31l7_5 (LevelN_append q31l7_6 q31l7_7)) (LevelN_append q31l7_8 (LevelN_append q31l7_9 q31l7_10)))) (LevelN_append (LevelN_append (LevelN_append q31l7_11 q31l7_12) (LevelN_append q31l7_13 (LevelN_append q31l7_14 q31l7_15))) (LevelN_append (LevelN_append q31l7_16 (LevelN_append q31l7_17 q31l7_18)) (LevelN_append q31l7_19 (LevelN_append q31l7_20 q31l7_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append q31l7_22 q31l7_23) (LevelN_append q31l7_24 (LevelN_append q31l7_25 q31l7_26))) (LevelN_append (LevelN_append q31l7_27 (LevelN_append q31l7_28 q31l7_29)) (LevelN_append q31l7_30 (LevelN_append q31l7_31 q31l7_32)))) (LevelN_append (LevelN_append (LevelN_append q31l7_33 q31l7_34) (LevelN_append q31l7_35 (LevelN_append q31l7_36 q31l7_37))) (LevelN_append (LevelN_append q31l7_38 (LevelN_append q31l7_39 q31l7_40)) (LevelN_append q31l7_41 (LevelN_append q31l7_42 q31l7_43))))))
def q31x7 := toC16 q31d7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31n7 : 1435 = q31d7.length := by
  simp only [q31d7,List.length_append,q31d7_0,q31d7_1,q31d7_2,q31d7_3,q31d7_4,q31d7_5,q31d7_6,q31d7_7,q31d7_8,q31d7_9,q31d7_10,q31d7_11,q31d7_12,q31d7_13,q31d7_14,q31d7_15,q31d7_16,q31d7_17,q31d7_18,q31d7_19,q31d7_20,q31d7_21,q31d7_22,q31d7_23,q31d7_24,q31d7_25,q31d7_26,q31d7_27,q31d7_28,q31d7_29,q31d7_30,q31d7_31,q31d7_32,q31d7_33,q31d7_34,q31d7_35,q31d7_36,q31d7_37,q31d7_38,q31d7_39,q31d7_40,q31d7_41,q31d7_42,q31d7_43,wireMaskSize,wireBankSize] <;> rfl
def q31h8 : Array Nat := #[1843203,56434695,56335375,958483,1025045,4498455,1351707,56401951,1479743,403520,2762817,56370243,4726855,4793417,2532427,3317839,1644639,71791,335987,2861172,4827253,2467958,2697335,1678463,67112191,168255,464223,1448303,40311,6038905,56633722,7022971,1548671,726431,56301999,1778099,2303413,566711,1124792,56732089,2401723,3383743,201215,266815,1709663,792191,6799,1811091,2270869,633494,2501271,56237727,56269487,4105905,1321650,4467379,1876663,1613503,234239,529215,1578847,431999,1152927,104383,300031]
def q31d8_0 : List (List Nat) := maskRows q31W [2,3,0,4,5,1,55,11] [31295,34111,223,3455,5759,2159,4735,14719,2415,1911,3775,3743,2751,2719,11167]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_0 : LevelN true q31T 8 q31d8_0 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0xf7bdfef7bdef7bdef7bded1def68ef7bdef7bd,0x1ef7bd88f88f88fa223e844448f8fbbbb,0x7bdea27a12328889fe48d7ffdddddda2e4444,0xa2ef7f246fffdec6bbbbb191091c4444444bb,0x12476eefbdef7bdef7bdef7bdef7bdef7bdef7bd,0x1ef7bdef63e3d1112229c42d114de2167bb,0x6ed1091e444fa7eb7d14c91bfa16247eeeed10920444,0x145c888b9111113bdedd9243777635dddd8dd,0xf63bd2488923ef7fbdef7bdef7bdef7bdef7bd88f,0x622111122222eeeffffd1112a0d41bbb,0x1b44f444ffffbbbb4424911111112ec925bb,0x1b80c4105d1f1f1389bd3878a649346e36bf111d,0x2bfd5f8f8885a16ffffffa7349a4e229eef7b,0x36b4124fd596ead1eb79251fffe8b4f5a591222d6,0x76494ef77701888f8f89c4dd6878dc6d6888,0x3f10b447facb2db44444f4a113c9194444a28,0xa2269113488848f222623114888c44f444,0x14444444444444444444ffffffd6b5af,0x1fffffff444ffffffffd6b5a9eb5ad694a,0x9254a52bc40ffa3fc91affa28f9fcde9fbf7fbf5c91b,0x7bfdfccf57a85fff17fa2f45ff8f8fffff,0x7d6f587cd342e9269affa6ab52adfbd5bc92b7f,0xbff7bd596ec2de4967fc42de8b6b5a5913fed6,0x2a24b565aefd6ffa3fe8f9fcdd6f7f57a96fff,0x1fff5bfd65965911110804444247111311d092044,0xa3a226911348c492223110924444444444,0x511111111112739cd6a735b5ad6a5294961f3,0x56d6b5ad125d294a488929125f294a5294aeeeec835,0x1bbb2476eef2d972bbb65bd9243776f777cbb,0x364985d924b77777777777777777777b56d52,0x3294b74f6b6db374e5224aa5292d4d4b29b154e5224be52,0x194a5295ddf7bd8f8f48424c511122a8a4bbb,0x37def7bdef7fbfd4ea76aed5dbedf7bdf844,0x6a8bbffff444400aaa00bbbbf4a92abef7bd,0x1ef57447c4424442444445c45f7bd88f8,0x188489c42441265111771177fffe819a541,0xd41bdeed3ffd3ffffeffed26499a4e6924b,0x1bd9269bbdf7bdef7bfdfef7bdeff7fa9d4eb5d,0xb5dbedf7a382808a49ac00926c18080926e88d00dd8e51457,0x2035c938a0728a035c723e3e8a1111301c1f2eeefbd,0x4710939446872ed111291a6a92eeeda410df7bdf1c,0x7c73c93a1c24effe093c1cf8ad24f52641d790749ed127de49fb576a,0x1fbbf1ca2b6b4940fa070728a2b7e3e8420e883a46b1a69ac,0xd8080df7bd498e10744a0f8e20e7d69285e395b76afbb4ad,0x35a8d56b55b75a036841d1286841d1074924bb689446ac945ef7bd,0x7bdec77bfde8e77bdef7bdef7bdef7bdff1cf1c,0x7d111113ea251bc947aaeeeeefe8adadfa11112a,0x1caaaab2eeed1071113eb7eb6eeed109484444,0x5112ec949bbb]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_1 : List (List Nat) := maskRows q31W [1,11,3,5,0,4,2] [2687,5247,2303,2239,1535,1471,6655,1791,1727,2815,2751,2943,4863,3711,9343]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_1 : LevelN true q31T 8 q31d8_1 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0xf7bdabb535def7b49da4ef5a6912aaa1625283015894b,0x6ef01c1f11112a7720eeaa894c701770907641e4107b0177,0x1bbbb693daf5eaa44444ef6abbbbba4ec520494d,0x8692094e787a409078e17a40120fbdaa4f4a44253d1113bd,0x1ba4b2542eeefbded5da9aef53b49def6fbd69a44,0x69292ef01c1f1111291de92aa42545eeeeda4a44a4b,0x1f8f0fc7c47ff7fa1effff863e3c952ffff,0x21f0f87c3e1f0fd14787c953a3b4501f1ceff7e8,0x344c330e05a0ec2adc47fa6b49e1f0d87eda,0x198855fffe28e0a39ffdf087bff314598ad0ad2883f,0x8aaf1ca02292a9f47f68a021efd1308f0b5816838a,0x84043e384a97cc73e639e2f8beaf57875fa0f84955f,0x92ac1fb0f86e63c957990803e63e6a5344ac34a25663bd1c88,0x31d888011023d3509154525ee2e220588888,0x80f9275ff02c4792a51e391389c350d46e37407c95a,0xffd144e739e34d66f7bdfcc95bff6bf7ed4c43b8,0x63a2c40bd0110095cf25487227a8d4e1a2576095e6a2f71b,0x1b888f149351c24ec51cf1c98a2cc56856b64208bbfa05257c5,0x7c72898f1f36b1a69acd8080efe63842112c1e3931cf14961f,0x11c17d44b178e6e63c963990843f63e7bdb44b235b2597a03d888,0x2b4447fc410870024b347c7a468967884480dc6c968,0x622ee16f89c4524446ffffe739cde9291f7b,0x1deffe92749b5f80d5049944355743d0f6a092d21090881,0x16834a0d2831491512d41085b41a83e16be61a5042ee1,0x43512d6fd7e84241e743d0bbec356daa5787daaa949a,0xa6a22aaac355d44171264bed127cbe4a310894a211d7e94bf52fd22ff496c,0x210f6a25b57db4beda211302d072941a5069096e70d44b785c3d7,0x1e843d0bb6835069442412e0424528848a468844a4211024aa85a25c5b4d1088da,0x34a2120972a51091494a0e834ad528848a536aa210c96aa4a8973a46d12e8dab0d41,0x1be80c76220049758f8f4d42406f71710dd888,0xc47fc3763e3e271388a896a8a48dc6ffffe73,0xce6f554fbdef7ff54eadc74061bbd0125d89778f25e2095e,0x7e27a8d4ea25a88488bdc6ee223c0493f6e928ff3210dbb3a4,0xd4dda4d9094dddff8080ffcc843210e748f55548fb0101dfcc979,0x1f99087ed7d27abf73210c97a9908749b210e7bdd44bdd26c97ce86a,0x125f421ef4212121fbd08483c70b87bdf0b44bf043e3881,0x744bfe82891161a8980086ed680c4435504216834a,0x3018a41d83e16be61a5042ee10d21302fb0d5b6a95494a,0x1a4a4bbb8b855f6fb7dbdeeec3b9483bbb8b,0x6eefc2af64a4ca5c3506c61ac37c1ba30d777d,0x6fb630ca9787f75492492aaf610eee3b77db,0x3777771f1e912260a21122a8a48bbbb8b8f,0x3777f128aa2e2effffd929304b554251aec6f,0xcaa95562f87ffeb6b7ffc210842292be10926e11e101,0x120fc21f1c0d7260fffe8984785a08385410108e0472949a,0x7494816836101b6a942101]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_2 : List (List Nat) := maskRows q31W [1,2,3,0,4,5,11] [9279,7551,7487,25343,8703,8639,9471,9407,31487,20095,20031,20223,20159,1119,2431]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_2 : LevelN true q31T 8 q31d8_2 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0xf843ff5ebffffcc51662838a0ea20fc5578e7f92b5e1,0x1100984f0f87c3e1f0f86b8e1307f31cf98e7d7fafeaf,0xaa6b83aafa0ae0770930a0e4c305d4307803c08d31e4c3cc84e,0x8f98f9a940e4c403a8989adef473e23a2c0e745ef63fe8,0x8429ad2525476e5258080d8be2fff80d692815a3828a114954,0x11423c7b4024209083e1ae4c187c7263c7cda07076940202a1c213c98a,0x8e0e34380238d109e2101af40a39f1f47d15bdafdfa2b9306393,0xaeafaafa9aeaee0e4c5d726301dd4300f2bf14378e0bff5c938,0xd7f1c98a2cc507141d44208aaff254ffc73e7f3f6bdaf,0x157abe638427931be3931cfae4c778e57f5131fe38a98f264264278f,0x198f9a940e4c883a89925aa5aae80f6002a6aaaa923b49d8a4,0x2421f5659a6885021403484b75204851214690771dfcedca4f4a4d1327aa444,0x1086e92a26529292ef1a6b0850214085021403484cad205dc851aaa2145a,0x90a149494948be1086a0b5554125a4210b41a506a08494b6d04853,0x841c34a0d2821a4265435132c1085db41a82d52bc3ed554a4,0x749a1dc355561aad7c21a97c1d7c853a5108ebf4a5f20ed7e92a104997,0x15f6d2fb688530b41a506941a40d41090aa4cc36835069441e133241e52883ca4,0x8390a748429d01261434039334da07214db54a20f099ba51079494a5c1d05752b54a,0x241e529b550ee4cb52544ce5236899d6d0c1e55c08dd018ed50421f5bbd,0x1ec52523f9db876e7a6b4810dd555b76a6ed5554d55554dd,0xb75a68771dc3512df50484a212885607072158771dc771de9035132c1a4267884aaaa,0x484a6877a877aaa6ef6a20faa8a4ed4f575bbda47215a807267ea2630856,0xd03bae1df43be8775d5132c41e1094355cab84250cdd1ddbb53741dba42b37477,0x16e8ef4951298dda42545ba42537484a2159a688561dc771dc77a4a896baa90981212aaa884a,0x11dc772680771dc77a407215a9084a07215884aa41dc9a11dc77a42128771dc84aa4a89a2a421289a3,0x43512fa10929a109079e1689a4087c7103a269741440d2586a,0x1269821bb582108005aa8210b41a50690760e05a0d2834a,0x1085dc21a42678760d416a95494aa4a4bbbddec06ef7bb,0xd840652080ddddda8202194a52a83506eec37c,0x1bbb18065e1f01aa492495574810d561bbbbbb,0x37777777777777777cd876194a52d8761b,0x1bbbbbbbb9489a794a4a694bd5dddf28e7394709a8,0x19489a994a57777c5dce71772577cbbbe3f39c7,0x1e135577ceddf6efbdeddddd8de0203e803226ae52,0x144a4aaaa40ddddeef60377776020329540361bb,0x1b50080aa5294aaaaaaac37cbbb019552aaec6bb,0x6eec6b1aefbdbedd8dca384d6739ca38bb9c9135bc,0x3ce7172ee3f09aee738f7cbbbbbbbbbbbbbbb,0x377777777b56d5294a5bab755ddf2eeee52,0x935f29494d297abbbb9489b094a5777777cbbb44,0x1f44fffff41c24e47094141cf1c4d2691a46924924,0x513c73c73c95b1c2583ff5ad6a7ed12e1e4bcb5292be52f,0x11ca281c1c1c26287098dfa273d6b5a9cdac68999689a06b24c01,0x1269c049af931113c73c724af94f44d8cc9b2d4b53949a26cda,0x1913682f8bffed5692855a39d6bad0a28e0ad0a4b08f1ed3501,0x2292ab0292bc11d0741ca28aed57263a898f1f37070773b733035c985,0x4edcae4c607314d34a1c1cf1cfa41ca4688584d344d8a10b09aff,0x169ab69ab]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_3 : List (List Nat) := maskRows q31W [2,0,3,1,5,4,11,24] [14719,13439,2415,1919,1887,22655,3935,6207,6203,15151,19775,3767,2743,4543]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_3 : LevelN true q31T 8 q31d8_3 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x3d5ea93b148126d434904db3d23d2049b770bd21db84dc520e252689b9,0xea9113fee917a26ea9292ed6f5bffeb6b565851478fa4a4,0x12164859a2bd7a263c7cde9291d4bd2f4a1c1cfa4f1ca4a4a4a4bb,0x1bfbf55f6fb777b56d44b14a4d2aee144dd8602a,0x24de2a8a1402a263e864a4cc0707c1aec652941e70079c,0x42a52a577f776d4924926ad4d522afd1092444,0x1a8933a880424cd1a250d094821692a4a4426f749a26f924924442169a,0x1255da258c85aa4a8972a897aa4ab5ad6aa94aaaa52216b1a261da264085ac,0xd23d44cdd44d0d23d44dfeb5ad544e0499513535136126523442d5210b5a,0x49b1d2f44e0c9a216a48892a89c2a4913872d552bbbddedabb,0x3777dbedf6ea2712eda6a52aaabbbaaabbb8a89c5,0x4301a89c6c0707c64a4c7aaa7b186aaf955f2c61aa,0x275d938e1e72ae70275d9390d4ada216efdaf6aa95ca56924,0x32bba4bbbbbba4bb2496eea24d2a20d4934b10928964a490b772b,0x32baae92c9c9aaea272aeec85b1092b021259085b910b842e10b842e4a92a25cea,0x125ee92a272eaaaa273085bc10931021264485bc93085c217085c21724ca47a899ca89a2,0x691ea2736ae55ca89ce910b84d990b92217291a216e9085b1090b621910b84e14885ca4,0x1910b922176eefb77d8a40939e1a482741e91e9024e8b85e92a,0x93a5ed527a52489d394912ee92c85cbbbddedabbb69a,0x652a4a4bbc0707c64a4c7a4a471aec66a5492ba4bb,0x6eeeeeeeeeec6bbb1aeeeeeeeeeeec85cb,0x377777bbbddd928b77777777777777b512b3b,0x92caa94a5294b7512e9b25f29158024c4809324ac9325294a4c,0x1a47a899da89a3a479489b494a4a69549291387294bbdef7bd,0x1ef7bdef7bdef7b477bda3bdef7bdef7bdef7c40,0x7c9d4f2757c40fa2b8e7d15a2022227b5ed5dddf7bd4,0x28820213ac888889e2057275fc40ae4ec5ddddddda2e4,0x49d942769111172e3b05eb93b676093b95dec6bbbbb19109dd44,0x288889764ef5ddf7bdef7bdef7bdef7bdef7bd,0x3def440277c9d5278111109e127889e32792eeed109e544427989e727a09e9b,0xddda213d48888889764f5dddf7bdef7bdef7bd,0x3def7bdef7bdef485e27b09ed217911109ee27bc9f027c6eeed109da,0xa2210bc4f910bc4f9dddda213e88888889764fadddf7bd,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef485f,0x169a217d11116a89f6a9627dd67a883ca9d62156eeed109f844,0xa2c0485f596a0093b642fd0b13f37776884fd22222e4427ec9f44,0x5722e444444ef7b764fe593fb7777635dddd8dd,0x1ec1247dec77bdef7bdef7bdef7bdef7bdef7bd8,0x18f8884484448888bbbb88884444888,0x62eeed13d113fffeeeed109fe4444444b,0x1b27feeefbd1ced1def7bda28ef7fbdef7bdef7bd,0xf73bdef7c40ff2803fe05f8ad4444f6bdabbbb,0x1ef7a8820214028889e29405e200b7777768888045,0x2045bbbb44280d1111112eca04bbb880f8e501f,0x12753fe8a3b4501f1ceff7e8a021993d810ce616839b,0x2a0ee03f1ffdfe87bfff1f1fffe188ff4,0xeb49e1f0d87ec7cc42a]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_4 : List (List Nat) := maskRows q31W [1,2,3,0,4,5,24,13] [2943,13183,3455,5503,5759,2143,4735,14719,2399,1903,40511,23103,7839,7711,8127]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_4 : LevelN true q31T 8 q31d8_4 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0xc0a391de8b111d888f4d424550b5ee2e205,0x6072817c9d5ffa2898b327b6739cf1a1737bdee0588,0x117ca00ff888f86be6502ff8bfbf1f310ee216825d56,0x31eb793c3fffeb2d327b965a7375967def7beadd88,0x15a23fe223e3d235a884480dc6ca0688bbf,0xc42d11feb2cb6e20212123c2d13c410f820434a27bc21,0x332079c3513ec10bbf5fa109079d0f42efb6d077015f8,0x2d2ff43d0f57c250390c0185a0210b54af0f8b5529349a,0x311536ac2d970dd259badd8ec447c7a6a12037b8,0x6e21bb0421fb77c9e3ffff9b7664f84e739bd4dd7def7b,0xc37623fe3e2216ffaa756fafd084855e87a177,0x31010f85a279021fc086944f884332085c2b13ee10bbec76,0x10efa158a08087bd087c22941210f88081d6b414488,0x3616c282821bb80ad0d2c16a030b354a5965964444,0x14202d28441009d64444a284444d13b48889a282d1109f8,0xa22623124888c444444f444100a01444444,0x14444444444f103fca05fd6b5af6bda94a5244,0x53c5f165294b5ad68a0cd4a5294a4506ca52ff14728,0x8b5c9d7ae2d144c5149f214599048e0457ee745ae4edf6bf45c,0x1c50e82abc517c514a02145e8bd1440160301145f5bd6,0xacb0f15342e9054d7f811d2c56cb7ef5658a0e759d6,0x3def565bb0b04a0f0ad05082c2a2dad69644ffb59b0a11,0x565aeffd61ca16ae4ec2cb5142cb0a4f9acb4c8267596758859,0x2b2bd65bc558517d6f596596591111080b444427749ea,0x14444cac91d09fa44474444d13e88889a28491892,0x511188888884ff221406888888888889a444,0x284308f1e430ad554b6b5ad4a5292c3c8615b5ad6b4509ca52,0x64889291429294a5294aeeeec85cbbbb27789ebbbbb,0xe035b2ee44faddddb196f764fe13fb7776ef777c,0x6eeca15bbbbbb27feeca04bbbbbbbbbbbbbbbb,0x4a1621884221218a529496aaa5aa6c6caa5228365292c04862588626c6c,0x40ca450a4a5294a52bbb8ffff8ff285ffffe8f1c,0x1fa3fe739cc507141f6a56e23e23e3bf4477e8,0x18f8f8f8f8f8f888fffffffffffffff,0x2bbff450c7ebfd72ef7f2867ffdfc6fe7f3c69cca1a,0x19ce7b9cf7b51436adaa207222223e174468a1c88,0xc42e5d0f1050e943d1110ef034470a1f888818688,0x18888ffff9ce73141c507def7b8888888888,0xc444447ffcca20ffffff2887ffffffe73288a73,0x33def7bdeca23def710498a224447c447a222e8,0x1882892220a25888dc444912211213d3d349a,0x2952549249447c44446911220a268888888,0x312fd7ebfffffe5ff29e8a279cf52d6e52d9451b,0xcb68498a4214529e9a4d214548515a49251f1f1a44,0x60a2c828b63712fd1431a9945de517f9461257ca7a28c665196a5a,0x19ca4519946851ac8a368aa223e3e226512444c863888888,0x10080078dc6e217e2aabb576af89c453888ec53,0x905dd8ec46ffffffffe9cd354ca2749a6a229eca37,0x1deef7bb]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_5 : List (List Nat) := maskRows q31W [1,3,5,0,4,2,13] [4031,17215,15871,31551,31679,1407,2687,5247,2271,1503,1791,1759,2783,2943]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_5 : LevelN true q31T 8 q31d8_5 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x3152fc783affcc8475f9afd451c2f801472bfda883c5fed420edb4bfb,0xc7c7c4e27114e20023b4de3a00f1b8dfcca3af,0x33218ffe9ff807d14ca19fa299477eafdcc86328f26431804d710c7a,0x947a518cd710c6b8863d6c8639ee22374ca3e28fca4000290765216c6a7ca7c,0x3b1a2083e8888a23e222885d11a290e222172e88,0x486381a39110344447fffce73980107add00def7b8,0x3111111111111111ffffffffffffff3,0x665224e73def7bdeca45def7149000431c447c7c44ca25,0x188990c90ee011111b8df6ae80442d15007402082e8,0x63bdf00f291bfffd0034523ea68911601b29237bbbf,0x189c40044446ffffc02601b29277bbbbbbbbbb,0x6eeeeeeeeeeeeec6bbb1aee3e3e25128,0x1dc6eeeeee2eefb7db1afb635ca4a94a5ea,0x3eabbbbe5f28e7394737291495294aeeef8bb9c,0xf1772577cbbbe3f39c7e6eee2e2eeee288,0x1f888a2174448a4b88885cba1e0a4c8887b8bbb,0x1bbbbbbbbbbbbbbbbbb888888888888,0x1bbbbbb94be5297fffddddca4526ca52bbbb,0x377cbbbfe8e77b47f942fff4511451f5c723e3e8,0x684f428a51113c1ff2eeefbfdef7bdfeff5af,0x7ffca4e8f8f8fad293d11afbbef7d0a5044adfbb4,0x144400ad6ab6eeec4d0437577bdc0707c4a90a2a444,0x51eaa8a3820f6a77877a883b20f2083d8a9deeeefb577bd,0x3de807401a6912aaa168aa2a58a51bb693eb7eb6a44,0x2889ded5777770ef500083001000ef577bdc0707,0x3895214568888f50014720000ef777601d800a8a5200008,0x63eb6b7d0010a534444ef6c02ca54bbbbed5deb5d4,0xf7a01dedf5a69100002eda400400bff1c8a3e3e8,0xfffc7fc7fc7fc7e47c7ffffff7ffbf3,0xce7315a15ada95b888ffffffffffffffff,0x1d7ebffca55ffffbfffb9cca569ce7b9cf7b514aea,0x3b54451da23b1447622223b11f11a88888,0x4a588888b888b881c8a2222228888888888,0x31191111fe5277ffce7398ad0ad6f7bdfffcca59,0xffffff94b5fffffbfff9cca5b9ce7bdef7bd94b9b,0xef701888f8f88994591132079e9c3c53249e371b8,0x6a824c97e3b576a8f8f89c4e2222002002371bf,0xfffffd39a6935114f77bddd4499109119f1f913,0x251344c82e87a7000f4ca5d297a371bf697fe6423afcd7ea5f005f,0xf6a5fed5b6d2fefe652ffcc82efa7e01f4ca55fa65307abf73,0x241714c3320b80264176a64336b64174f7111ba6531006ca63ddd3a7bb,0x621fbd8ec3c7622223b11f11111a8888,0x1820ba2e222e2084388888f8888888788888,0xbc4447fffce7398054dd00def7bfffffffff,0x1fffff9cca649ce7bdef7bd94cbbdec020926ed401d008,0x905de01e5337fffa0068a67d4d1222c0365346f777018,0xc47c7c44ca2d8899042e010f1b8dc42d1f1388,0x804446ffc02601b]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_6 : List (List Nat) := maskRows q31W [2,0,3,1,4,5,13,9] [2143,4735,14719,2399,1919,1903,22655,3951,24503,5311,10431,10423,3003]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_6 : LevelN true q31T 8 q31d8_6 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0xff9016889ff451ffffe5107d1ffafd1431ad7fcca69,0x3ffe51d7ffe499eaff93113fd13d3ca504ff4,0x1d2691a4692492fffffff2967ff5ad6bffca5ff,0x7fe52ff949113fffe5ff29e8a6a9cf52d4e52,0xa8a6b5495e39fff451ffe510d1ff328bffe64123d3f78,0xfc7d728663e3f33d5eaff17eb7fb5bd6bfffca5a,0x67f4fe3c529563e3fd5fffff5bf5a2734d5694d493,0xa6bfe9aad4ab787adf29b1fdfe23abd56f62b7ca6d,0x1ff88adf4add14dda9a27fdd6a8a6f52aefc73fe8f,0x7e8ff99461ff32099c03dfd5eaff5bffe7e01fea,0x3fff5bfe2730055449990168893c994353288a7937a651e4ca44,0x1007994e1a289f4518eb42653894e4539c98de5254ca4d93112a24cd109fe4,0x89a4d2a4004d26924929cca56994b739d329866532004f5a,0x3ad09ca4df394a6273139e8a6ad0994e92139c911254ca7500,0x6453b4b54e5bbbbdab78cdc8a339498c7dd328ff7b77,0x1b186ddf377cb1868dc6f9c8e46e994ef7bbbbb,0x6efb7db56e52a7bbbbdeeeee371b8dd329e152,0x1b52afd5eaa72b94ad2492bb00bbbbbb00a8934,0x12172eef78a286f6511ab24c6f28a083528d3641ac88356336f4ca3728f8a40,0x3b291400a4977d94f34f9be5329eaeea24d2ec9ffb10daae572b,0x1aac02eabab6a295f652e2a4de41aec83596e994c5b299403653dd3dd3,0x4a7c9106a535aa441aaa9a80154d54e441a94eb220d402441ac8868bbb78,0x2e01b29f5f6fb88eddf6003653f6f711ea57a0048a7f,0x329225d805906bbbbbdab78cdc8a359498c7d801483b,0x1dbb8d7635eeed5b94803776a9004ac02eec6b,0x37635ddddddddddddddddddddddd906b7b,0x6eeef7bdab7bde4992dc8a3694a526336fb290b7b,0xedeeef7777777777777777bdab7bdca52,0x65296f6531ef7b949529494a52a5229da52977bd2a00a81,0x3def7bda3bdef7b451ded2ddef7bdef7b9def7bd,0x7b999854161dc028a770222266665dddf7bd44c4,0x4a834444ccccccbbbbbb4444ccccccbbb,0xda2622222225de5ddb5def7b9dcef7b9d,0x1cc6db47690383b5e0fed77adb42a11100b6e85a8af45758a85b,0x1b444402eedb0204a867a1e8aedb6dd19463bdddd81,0x144444ef40ddddde77dacfa330a87cca287a28,0x72bb6df1f28a1310a884444ef6f2ca89bbbbeb5d,0x16bbdef7b9dcea753bdee77bdbede347690383b5d,0x1ee2151489997688898ef8070a8b7bbbbc4cb,0x39854666665199999465199999450999899d,0x1ef6f332f33330a8dc681c1da421a48694ccccb69ab,0xf7bd4cc21a4a8ecc4cccccccbbccbb421a486a4cc,0x7330a8fccb0206d3313312497799979fd14a90,0x1f14a91ed1451fdae4ad7d72757bdf9ebf53f68a92f2a4dafb,0x157aafc0493524e893b14a00f293a8a2898a2cc52a09a15a2a3544208aa,0x1f2a52b92b5f5a54a952df3f9f952ed7b454c7abd53ae435d721b26d57,0x4a9968a9aaeaae54d809538a98f2a7664358f98f9a94d153cd28a9f]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_7 : List (List Nat) := maskRows q31W [1,2,0,4,5,3,9] [7935,7871,9343,11647,6911,6847,6655,1791,2815,2943,4863,3711,1103,2399,20479]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_7 : LevelN true q31T 8 q31d8_7 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x7b47d1dfed003e49e7fffd6fff9dc0d7ffd1477fbd,0xd1f5a2026b49e07f2d5f7fffe54a7d72a823e3daf,0x1fadf99543ff5bfea9ce733afeb5aadda95b13988551d8,0xd1144762288824da22223fffe739cc86d3b4886d3b4b7b,0x3bdc444511d8ec510ba35110ba1e0aa288878,0x8d1c8881a23e222222220aa38888888fff,0x332a93fffffcaa5fffffff9ccaa69ce7bdef7bd954fb,0x1deeb4517ebffffff8a0f5b5feb9541e1ae4c256d7af5ebd7,0x92715eb95515ebd71c1cafff13af5e60f5c1ebaab80a935a4c,0x1ae0f975c06c7d71080f8a39fffe50bfd71c4fd1553af44,0x1ff072aabff0aabbf51559ff77ffff5fffc507ff8f,0xc7fd72ab7ebfccaaeffaffea9ce733afeb83d7da95b1f3,0x442aadef68fa28ed7af456f7bdada28ff84add155faad4,0x532b4ec1cbad01b01ad24f6b6b440fadfff3b81aadaf5b5ca96f0d7,0x9309f5caad6ab6b6b6b6b4ab0adadad10040ad9d6d6cdaad6ab555a02a13,0x6b442021ed6d1f47f424c20e7d15a4f077a1ef8814057569563a,0x4ab20ea64372e5c17ad2acc255a56b846ade078a1bc249b87ca4ff,0x35b5bf31313990ded10ded2887021bd5e207881e54a881fe1f0f84ab5,0x3e55b07c3e1f9881f3103eb7eb7d5ea989956f321b84e6273,0x1529a2ae1a51573d01f2aebbfdfffff5bfff33fe8ff,0x4abbffa287f7fae55e3fbfd6957a9fa2afb5e89f97ea,0x957fff77fffe54bc7c7fe7ffadf32b03ff3fd53,0x19ce6f98fb52b79998d3449f34d027affffe675a,0x7a0fd0768ac104c046b21a2a8c30168ab5fcfccc045f0421c4ac2,0x104046812804a2bd15da2b0c11b5321c48719b4eed34d1588e7609d7e562d7,0x424c29d8212ad2b9d7e5636da6b6d10e29a4d7fb4d5b72dcdf7c04ac7,0xfff7bfff451ffe549d11f1f5cac88f8fad2b2535a4,0x3e096afb01f24fffffeb7fff33fc820ff8f8f8f,0x1ad2adbfff3eb7e65657fd6ffaa739cdeb5a7da95b13,0x66d2b3bd6b333b809466159799450f8f95cacc7c7,0x70ec12b353345676b113fef1a2b3f32eda6b3d6fffc,0x1ccc6b0a9880c07f3f316c21c8ad0ccccc1da643910e73c,0x177c6b0ad17db4d6f333157777f7f6d76fb6a,0x154060377f77776a915a52934abba1542a8528ad3,0xb252652ed354bd8c3580df0656f75f9c01e715bdb52,0x149249abc6e7157fdfb2b52efbdbba3fcad5ffa28,0x63e3eb95ad1f1f5a56ba7c8ad894913db9fcfbfbbb,0x6fefedaff8f8fbfbbbbf915b32956fddb252,0x2c12d6b55a35d8c2723bcad093925050a0129428a2842b6b49a2b6d0a83,0x4a8442a28a8e49248aa12a90aa82ab8a202ac0adcd68add2b00ac22b28ad0915a456cc880f5da4,0x51715bc56f95c0570c8ae22b8e457268ae52b98ae7d4b45744a457495d4575c8aec15a25085,0x1280ab68a28ae28b5f3008b999dcaf5fb9828e828e95a552d7,0x35ca21adae3c7d7c6ab730aedaf5ca93cad6ab474af5ebd7c2bb9eb81,0x2577e3e75fb5ebf71c74ae06be0f2bc2b90e9995f457895cb5c874c,0x3aae3eb8fa28a30095e583a15e7975f2bdb407316cee768,0x1ed19466601cccc6bcec1fc3afc1cebf69aca3b9da328,0xf716c21d4adecccc2bbb330876ca5a964cd15e9ac44ccbc,0x10257ae65d90ea43a90ea43ad7c2bdb31dc8760204876cccc]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_8 : List (List Nat) := maskRows q31W [1,2,3,0,5,4,9] [10111,10047,7039,6975,25471,17407,17343,17535,17471,1263,1023,991,11391,2015]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_8 : LevelN true q31T 8 q31d8_8 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0xd68a2e57ccccccccadaf5b5ebd6fd7fadaf5ebd72b7ebd7,0xd76dd7ae542b6ebd7af5ebd7c2bdab812bdf331c74ae06b8fae9a4,0xea96ae040dd70362b42d6e57af95c516be636c5ccccc,0x228e828e98dbaf5ca99cae3c7d7c6ab72b62b930b5e2b4af8ad6ab474,0x395db795db799995db657ce57caf83cafaae43be575d5f55d757,0x3aae3eb8f034b15ef804afbc1d0afc1d06afc03cae37696a28a33bd,0x1f3b04ec1fa5a8a3a43c77b4663a6b495ebd81036d01a5b0878,0xe66601038547d2cd340e0ed34d52c43c52c43c95c14b52d5c095df4b57a5887a,0x121e487921e4879cae04af7af857e90f404090f404879020696ed2d4b51465199d,0x2061a2bf809568d46514b7696ee5043cae21e7443ce88795c04af76d90f4301,0x7807843d0c43c3443c3594b52d843c10f243c10f39804a86a5b0a8bc21e087a21e087ac,0x696a5a962a6b087921e487921e71a2b11ac2b4487a69a21eb296a5b296a5b3296cc,0x1a5b296ca5b08792bfc87921e7087a21e487921eb009601843d160382b6ff2b4b02cc,0xf960798543e576da668b04d622665e012c1732eeb45cc,0x2b66666657adaf5eb716cae570e666657af5ebd7c77,0xe57c2bf4859ae06be66656ddddaad5606d4aadaeaaea,0x1adfaff5b775e45714a55c815bbbbb94a52035c0d7bbb,0x1af7cbbb187c9249203795f00dd7bbbbbbbbb,0xdddddddddddddf1440aa9454daa529494d29abb,0xddf239ce470b0694881594a4aaeaaf7777777772,0x19160f294aeeef8bb9ce2ee4aef9777c7e738fc,0x25845df3b451df0101fa2fbdedd145d8c80322c26524,0x14c02072bd80ddddaad5606ec81701500a80406eec817,0x64571ca404817baf777294a4040810375ef977606572,0x40dd8d745d1637238585739c8ba2efbdbeddd1c,0x5773922c2f9ce7172ee3f0b0ce738f7cbbbbbbbbb,0x6eeeeeeeeeeeeed440ba9454e2a529494d29abb,0x7977729102f2949440ba8817bbbe5dddca4586ca52bb,0xddf2eef97768d1286850189a26226666626014,0x7310b0ed268b0f4924b2b21e3ca9dc132a987930e3ca22132adf1a13c,0x113d684e4d09c911330af0cacb3355968ae5d687d65290fc,0x329638f2be8095ff8e3cb10d6b5a1e588c983cb0702586c988892,0x409625922c4e5a0326aeeef2f2f2eeefb7dbed81,0x12c5019ad83edab68ef2bf6e7dabb06915d3290106bbb06cb,0xddd00d457a2b812c5592931c0817b186037c037cb186,0x10275f962d5f9c03ce573afcb17032b94ad2492bbcbbbbb,0x3796212512ca0410dde5de66665cae57806f32cb18,0x40d812c670181818a9ec10954e21262042511884ab8910f643dcb1a6b042dcb7221,0x1bbb9030310f6575603481b30af2c06cc0606c062c6a4c21ec87b21ec87b,0x19331c095f604b00c70258d81e01e012c72443d9625221ef2443dc887cbb,0x6fb77df6b3e8cc2c77328a1f1f2b963cf8f804b1f4,0x3922c825244bbcb066aeeef2f2f31ad83edabb,0x724575ca59976c9498f98e35d8d92bcbbbbb,0x1bbbbbbbbbbbbbb1aeec6bbbbbbbb06bb,0x12516eeeeeeeef2ef2eeeeeeeef3082b528a9fc,0x55b0126255b012ae65294b1a565ddca4415c8aec94a52cc,0x2579e10579264a5294998e04afc02580e3ca4589ca52]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_9 : List (List Nat) := maskRows q31W [3,0,1,5,4,2,42] [17599,20543,20671,5243,6655,1791,2815,2943,1271,1007,8127,8095,25535,25503]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_9 : LevelN true q31T 8 q31d8_9 := levelStep_fast (nl := 1435) (nx := q31x7) (decHints q31P 901 [18310346418338614811,3108580114125627907,4495351245206266847,13072582826741905074,3620316543753858654,3344404802064080668,7044223694772458907,16097640045663442206,13338284868217234979,18310390208135280305,6824478520682920199,8785374013659799385,3344404794369523193,4465763117515839899,16289047428317899154,7371928750169333345,12683260367764923359,12805617073953814193,16502331706173168385,2584833728256420865,6133458643851121347,4679244475309904911,1102092199002175152,16942081256866520676,16097569428255715557,12806463718919400995,5628096427188951809,12745304722305703680,16575042001035396438,383340459858402816,7270223022770749669,17459078555565614598,10532080190188356413,9274882452775809611,1950971174433000267,7719732858555605426,2738845123099323170,16285265180858990072,1314473507633110529,17545194645061438763,12741166088016039360,1957688365624242385,12741757238849252365,15047103657469460688,944362956699402279,15051065276553748268,13903392388169512919,7188807396249179413,10562405534410060217,12837004823104643506,2671011377160790449,2584821858882979453,2030122752375624226,1017847775946637495,14086171130285007388,13201140144007486338,13342806227742104321,17345332985031510788,1010127593158691824,36941323063250971,442009175699319659,2644394046993456956,4491461157007138891,17679482728121443295,16532966923222480327,4255431416408499472,3337218246864826197,559220447438184017,4980750367204458977,7270115184969049374,7720259439179325246,7449992711668197078,1038658499848840159,16575188937327981535,492810746220176902,14106332588485116388,7855336442632262722,16262751478361612100,279392054800399,13705544347216502571,3128600853124343042,12875865963869713375,7617379718004075350,16649334224386890542,16263596796807683681,2611508126953254387,5901437836237947871,8207280841160932853,10860868224043574590,16711501826593853074,10407785451563162469,6802097204502630926,6045834430605316693,2184969924482688798,4890722132773724647,2185344361882390101,999]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_10 : List (List Nat) := maskRows q31W [1,2,0,3,4,5,19,94] [24639,24631,51231,35375,4543,3007,2207,4479,2943,3455,5503,29311,29247,17279,34431,12159]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_10 : LevelN true q31T 8 q31d8_10 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x1ef7bdef7bdef7bdef7b477bda3bdef7bdef7bd,0x1ef7330b46c2d1f33230b3fc8cc44447777bbbb,0x3def511310b4844444477777777bbbbbbb,0xda2e4c42d25111172e777a1e877b1aeeeec67,0xbbbbba2223bbbbbf7bdef7bdef7bdef7bd,0xf7bdef70b4a2d2f11111dddeeeed10b4c444777,0x2f7776eeeeee8888eeeeefdef7bdef7bd,0x3def7bdef7bdef70b4d2d3b11111dddeeeed10b49,0x2888eeef7776eeb9d73a2223bbbbbf7bd,0x3def7bdef7bdef7bdef7bdc2d3cb50c44447777b,0x1bbb442d45111dddeeeeddddddd1111dc6,0x1771b058c0967a1c8fa330b46cca28eff70259ff43d,0x39ff982969b9939e66f083f2d3f336a145cce8bd145,0x1ccccc173333305cc4d691f31ec56cbccc,0x723bd170b528c8cef7a28bdcc17135a47170b53c,0x1c77b6c16f058c3b04b3ecc88a330b47cca28cc14b4ec,0x3939e66f08412d43337b145170a82cc1733305cccc,0x7052d5333305ccccc44444442d04b444444f2d1528,0x5130b484444a284444d16928889a2d5513118892,0x4b51444463111111130a834444444444c444,0x5111133330b54cd6b5acccc94a52444cccc,0x194a52d6b5acd4a5294a592949a6ba0fd071705c,0x1cc6de35999990d78602d16acdb69b6dba2bd15d35a4,0x5da69fd6f083930be0fe158b57b6e5b9b6887e98f98f14569a,0x3b69adf41c1fb98d36d35a47aaa785a1aa8b588aa1a,0x158b59b6e5b9b69a69b62e0b9998d36f3321a86a1a68b5a,0xb6c87f2d6db6db69b745768a99a1b745769b6d10ff31f31e28ad35b69a,0x1dd553bafbbbf6ae9077daaa2d7331dea7858b5d0c056,0x25af3bb44407b5ebd6358d3bcc881991009a4d3afbd4efd,0x34fa41d8483ce87a41ec46eaab775557daaa2d7c83dabbd77c,0xb55626b4953c77b5107641e4107b1577b75557554eedd,0x5ddf31ea7785a2a8a962d81a220beb7eb5de6273137,0xb75ea2d85df7555bebf5d659659659659620f700ad89a,0x1d23f7aeb2c42add4b5b4d2cb54b16c50b42cd563eb7d6,0x15965ab135965965b752db8ec3c761e2094a888ff,0x7fd69ad3596596def7b8888a23e222885d1a8,0x621743c763b0f03472220688f88888888,0x182d762222223fffffffffffffd6996c739adb,0x3bdef7b2d937bdafd22fd2525255516b952c5b1541589985960720ec853,0x8390a6bd603e03d441dd2883ba510769a4d2fafd55129955441ed50daaaa,0xb6aeaaaeaa8b5f596c07ab12ad16cba20f512aa8a38a883b20f2ea,0x6ab6e80374000002168aaa58b660720f7eb7eb6a20f66273136eb76a,0x1ab7555bebbf5620ef16025b3acb636d16d16d1a5911fbd,0x5d65a2ea5ad659659659659a6965960ac4cc54b16ccd5616,0x168883596596ac52965965965aa5876]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_11 : List (List Nat) := maskRows q31W [1,2,3,0,5,4,19] [6079,4863,3711,1135,2431,10111,13439,13375,6783,1263,1023,991,2015,13567,13503,20863]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_11 : LevelN true q31T 8 q31d8_11 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x43d59c2eb7424cc10781a1a2da4b6a2dac25ab91065b6514057528b6dd16dc1,0x754a215572e0badd0f56708d5703c1d865824a586a29456696,0x48835ab0b52965965961d961d8883096acd16b41a5069415825af545b00476,0x10d41a510aa5b790ab4a21556688835876688831d96ac16e14a21556a510ab4a1d96a8b71,0xac3b16e57774bdd2fdbedc06037755ddb52f6bd7ac,0x5b9c6e6a9324c9249257755bd4f50d7632dbdd5c,0x1e2dce55bddd5dbbedde372dce25522dce52447aaa,0x1785a2aa8b748aa2a58b75aaeeec4b6258aa2abaaeda,0x65f5bf5b5499264aeeab1aec64691a46d950898db4,0xe93489889999989249636db6db2d6f0b76d68b77c69a,0x1c6bc1c99907f68b6f934d491133333286db6f286db6e4db,0x7259a2de0096f3a033d680cf5a9680c9112404b7ac916f72,0x5804b7c025bec98071dc5777ee75b7dcccc6bc1fdac,0x2d55998ef8f46519462c5bf3bbbcc7cc7a6b0b784,0x1c4d38af8e04b7f77ed1436f1b7dcee514280815581,0x3962e0b9999998db6ab41eb5aa81ea69b6dbc59b795d6,0x257cacb012212b8fae3d349a1450204a8602073281d00811d2c081,0x6faefd5aa597a59b69ad23f7af9945815ad6596c,0x56cccc597aad59b758596caeb15f38b36d65961f5d6596596,0x5602b10b2b50b3e3e50b4569700b16af5b15caf96dacbabe96d57,0x15d942dd5bb942c301e2dc21646597a5ab72b950ab636d6156,0xd7cc596cc5885958859caf5f2b8f1f5f17aadcad5eab4859caedb,0x1caedbcc2dfb1b7995f2be0f2e06b910b95c7d71f804b82c2164b83b,0xdde5e76fb6db6bc1fda5e9b96e5a6dca8af457bbcbb,0x6c0c9926492492bb036e05c08d7632ca501e716,0x79c02a55e254952014c777747777742e1349a,0x4b854924b1a6b1dddd62d8ea266ea291162dc2b1ad562555527,0x2eef9804afacc58b81cd16f1aac170d20392774774777,0x4b872e21dddd65dad2222e932a2e2562e2a4c96ab1277b7,0xbbddddf6fb7dba8b8b7ab756eabaaabaaaaaa032,0x102f80700d81cbc038064e5c3bbb24c95ca56924,0x327b7777bb7bb186aaf8b5f2c61ba30d777d,0x6fb630cef755d5606f2e5727777b77777b,0x4b8caaea2e371a6b24443110d277772d85d62d92a2672a291562dc6aaaa,0xd522218b7ac9110cee5bfbbbe6012bef3162e0b00e01772219cb88,0x5ddde4cac110d262c443488869110eef6ef6b0d572eec6,0x1bbbbbbbbbbbbbbbbbb7b7b1aeec6bbb,0x1bbbbbbbbbbb7777b77777c69ac94a527,0x5ddd6dd44ced5b58b72948b7b94a4eeef9804afccc58b837,0x5dddde4c94a4c949deeeeeb3baceeeea2e2eaaaa,0xd55555540640b020b0380700d5294a524924aeeabb,0xdddddad7cbbb1ad6bbbbbbbbbbbbbbbb,0xddddddddf016d340b94a52aceaaab3bbbbe4739c,0x6385c74a45be4a52058105d677777ca39ce51c2e3e522e2652,0xcaeeef8bb9ce2ee4aef977777777cebbf56,0x1a96ab00ad88b48b9094911fbd7bb196bbbb5ad6,0x1bb5aaa9603258082d65a5294a576b5dad7cbbb]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_12 : List (List Nat) := maskRows q31W [1,2,3,0,4,5,49] [20799,12479,20927,13631,2303,1535,1791,2815,1119,2431,1247,1007,14783,31807]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_12 : LevelN true q31T 8 q31d8_12 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0xd8d6f6f6372385c8f39c8e51c2e4b9ce51c5dce48b93,0x3ce738b9758d7dbed8d7cbbbbbbbbbbbbbb,0x1bbbbbbbbb05b4d02e529496aaa5aeeee522df652,0x64b0105ad7777291715294aeeeeef9777def7bd,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bde91141,0x25ca1d825ca851111129025cb545cb86eeeeec88aa025cc1d825cc868,0x145c88888ba91c241e543b85ec6bbbbb1910b9a444,0x691a222a92eeed10b9b4444444bb2e72eefbdef7bd,0x3def7bdef7bdef7bdef7bdef7bdef7bdef6288,0x3f111422e4842e75111172e878218e221ec6bbb,0x1bb1a23e22111111220b9e888bbbbbb44f,0xa227fffdddda2173e8888889765d05ddf7bd,0x7bdef7bdef7bda3bded1def7bdef7bdcef7bdc,0x34b57ae5d0e56c572e62bc56974488898d56e5dddf7bd44,0xd2c85d1a22266174994b65ddddda2e444445d9457,0xb6e96a5b28b1aeeeec6442e951111112ecba6bbbc,0x7205097281163e8af5e8eff4509731d0f45ff98a2cc5,0xb6f641f8bb145e8bd170517296c173333051451535a,0x28e2b4f62b658f15a20ffb1d1452e9fa2f4588cc814ec1,0x972a28b1140b5cba1ae2d144c51662b6f64208bbe8a2f7305,0x11535a4716a2ea0515dedb05b145145c145cc1696cc,0x70514ba9145169616961e2b4420bbc2f84b960afc173ded2ffcc847,0xafcd7dfb1d5f09079d0f57e990c7b6d2fed7d7dd7ddfabfd5f,0x7abf5175598ef53bbb4423b911782e0aee9a4d3d4eda,0x12eaddedb1b2fb1d6ed43bf5bbd6ec43bc376a2e5dbadd88f,0x1adadf98989cdbafb2129bbbed4dd2eb1baddef5df0517135a,0xa54f6d8d96dd6ebb75df31ea776888c777744444,0x142e69113d2844a58ba34444a28444d22269108124,0xb124888c44444444444444444444c44,0xa2652c28a5d4e6b5ad634d64a52922266664a52,0xcb5ad68badd4a5294a45d74a5277f685fa05c2e93328,0xd1314598afda28171b7dcee51428741542e38aefd,0x1ce8bdcccc170517331df1ddddd359a4c4,0x3a7c77b172dddd110b9b4442e7d110ba5444c74,0x5d17269111723124888c4444444477747,0xbba2222691113078fc7777d6b5a94a5277,0xbbeb5ad68baf94a5277477777794a52777bb,0x1b2e72eecba0bbb2e9aeef2d972bbb63dbd8d7cb,0x6ec6bbbbbbbbbbbb777b777bbbbb2ec31a,0x5ac94a52772eadddea6c6caa522eba5293bbbe36601,0x5ddddde52949ded7c24a686a29497fa120f03da841c68a8c,0x15f2cbf294423afd29dddd7db4beda777cc09d761ca50694177,0x5ddddb413aec39404bb13aecbb20d14a5c1d52b415cfd7777,0x5fada183c3aef811b088d2ecf294446bbbbe1d778da777777,0x34a223694da7777778ec107d111d7778a23e22288,0x15d1a8885cfd77777ec0d1c8881a2094e888f,0x1fff9ce737777def7b88888f888877777,0x178888ffffff7777ffff777777def7b7,0x177777]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_13 : List (List Nat) := maskRows q31W [1,2,3,0,4,5,39,34] [51519,18975,11583,11567,4479,2943,9599,7295,2143,13439,4543,3007,13247,3519,5567,5823]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_13 : LevelN true q31T 8 q31d8_13 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x8ad0b5b98543e666518dbca332b8a2d7777714741474,0x1cccc2ed33230bb1c8ccae3c7d77777ad3afeb474777c,0x733331dddddf3333176668bb5cd662e5cfd7,0xd0f43f706ce67306777777ae3eb8f7777774,0x1253d0a5342a2131349a77774924b0bb62edf0bb8d68bb9777,0x2f22ee8bbb9668bb5d17785debbbbc8bbec93bae75cf2d177f27,0x177777bbbbbbbbbbbb7777bbbbbbbbb,0x11aeec6bbc69ac94a527777bbbe5f2ef91c,0xf391c2f02522f065293bbbdddf2f977ca39ce51c,0x12f09dddddeeef97cbbe2ee738bb927777777,0xbbf5c67eb8ceef64a8594a96544de5cae4eeef7c,0xd978785e2178b92223888e93bbb978dce178f22238bc8c9111ceeef9c,0x3c2f25ddddde5ce111cee33b8d8dbc8f0e07228c,0x7287f7c09762e17cffcc1e5db664e799bc68bc4cc,0x1da9a6b33a0fd07cc17331acccccc6b3135a4,0x5f31edb96e6f33321dcebbc2f2a3231dfa0e0fdcc,0xb589ad23e63db72dcde36f220ebbccc8a330bb4cc,0x1a28cc1e5dbe64e799bc68bc5ccdeda69ac2a3733305,0x1cc6b3333088f2f2f3331accccca5ee0218f3afe97f,0x2ca5e45dd4a4c65d8d4bdf2ec619f6f4bf38fc7a5f7b,0x5abba5eefb7dbbbaaeeda963738dcd2f24924a97b,0x5e977a5eea8773aec4a5e6409604aefdaacbcdbbef6ef1b9,0x5b9c4aa45e74a488e2512bd5625b83aec4b1f5b5bec12c8bbb,0xca4c65d8c25be5d8c3357625bbbaaeda9096425b,0xe610259f85d9e667e51999994666b345daeb5993,0x979e889266617825e4664b18c4691a4c2a2b0a8e4ccc4,0xe93489988989249666617978779eb4779e66649a,0xb52444cccc9664b35999a9680ca59992cc,0x37e75de7d199433245df4a4c65d8d97cbb1867c7,0x739c7e3e295977977dbede34bd372dcb592bbc,0xddde492492cb7c7cbc20fd5d20ffaa56c5def7b,0x55b5294a6a0301ded4aa154299ad314d2ab31b9c,0x11beec3ce7f381bb684663e63da5635841fa85e9083b,0x1eef7b5335a66eadd663738345def9c8e46eec841,0x3b21055bd8bbdef7bdab6d46e36a6f2f414a695bdd0a,0x48412a6e8550a69be63e63dade358420ec5e90a3ddef6b6f7b,0x1def6ada99bd17a3adb19b6e06df39cd8c33dbef9c,0x5f8fbbb56f759ef71b8da95eaf5566df36f9b7d67b,0x5eb3721476b369b5d6d75b5d6d545e902b6bfbdec8912247759eeb36e2b3,0x180c05a1229a535ed7b6aa12334cd4c4936d6f75029ea,0x176d0dce0cdabb0f3957381bb052ff484adf77bdab6a,0x59ad3360a1b9c1a2ef7ce47237764256f7b6eef7b,0x76adef759c6e36a57abd5537cdbe6df56dea7212b6dd,0x7a3b0eddacc14aacc097a759d66a2055959e8bd4d566c66f63567ce71b8,0x8c33dbd67ce3f1c76bb5b6b6f7b69add67bace0301,0x5a1d7daf1dab31d663acc76acdb87acdc76596]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_14 : List (List Nat) := maskRows q31W [1,0,3,4,2,5,34] [1119,2431,7423,1247,1015,3775,3759,7743,7727,3391,3387,9631,11711,4096703,4095935]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_14 : LevelN true q31T 8 q31d8_14 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x5249249492524924924926318c46318c628815,0x2a517a0a56b422a694d318c64a52269e5f29318c5102aa,0x48156318c95122056544a423a2f5444bd6d318c64a52d4a72,0x193185ebb18c94a45be4b2526310742057a3a74741542a94a,0x240ab5b6b6d7b5e3a102a40aa8815556640ad67457a2b8122519a025eab0894,0x59a98f98f5280904ae05c741b9c1b2eebf399ce57bb,0x8a2f48592167bbacea2f62b3acf65ecd6640ab2b3d17b5aacd8c5286acf9c,0x3c209c619edeb3e71f8e42cddaca594a57af5e42c902a40aaab3,0x5440ad15e8af59d6731f31f59904ef59b90b2b2c92492492492,0x2924949245edb18c62318c63089569a2256b3aaaacead6aa,0xb18c64a5226a64526ca559812256b3225745eae8097b8c63192948b07,0x32c9498c63185eeb18c93c8b8993ca4c6319294b52,0x25ef4a4c625dddddddb18c65ddd8c30d7dbbb,0x7b7c05b4d02d8c632b3aaaaceeef97cbbe739c630bd7,0x163180b020baceeef97cbbe739c630bdd6318c6318c,0x58c6318c65bddf2deeeec6186bebf6f97db,0x6dfbdef7bdef7a377bd1bbdef7bdef7bdef7bd,0x3def7bdef7644b04bdfd97c0122591111111365f084be2d97c61,0x4be4bbbbbbbb55012f9404be60d08b911111754e12f9ea,0x25f405ec6bbbbb1910be9444534a5eaeeed10bea44,0x288889765f5dddf7bdef7bdef7bdef7bdef7bd,0xf48962fb0bed22591110bee2fbcbf02fc6eeed10bf24442258bf32258bf4bbb,0xda217ea8888889765fb5ddf46ef7a377bdef7bd,0x7bdef7bdef7bdef7bdef7bdef7bd8a23e2228,0x145c88888ba1e0bf78887b1aeeeec6888f88,0x18f444444448882fe2220bf9bbbbbbbb44f4,0x144ffffbbbb442fe91111112ecbfbbbbef7bd,0x1ef7bdef7bdef7bdef7bd8f8f444482ff20bfdbb,0x6ed10bfe444f2fffcc00bbbb4430051111112ecc02b,0x1bbef7bdef7bdef7bde8dda3a3768ef7bdef7bd,0xf7bdea881751806a3011440baa2b97caa8ad301511114d29abb,0xddf7bd444205d0c064444445102f5cc075102f5cc08bbbbb,0xddda2e430250c0a44445cb816f5cc0b0598195dee8bbbbb,0xd088606a2222225d981d777def7bdef7bdef7bd,0xf7bdef7bd303cc103044c124444304cc143054c16bbbb44305d110c18,0x260c983460ddddda2183888888897660edddf7bdef7bd,0x3def7bdef7bdef7bd225cc1e307c89744443080c213088c236318c4,0x143029110897309089730958c63110c264446318c630c276319d,0x1ef7bdef7bdef7bdef7bdef46ef7a377bdef7bd,0xf489869a226111116aaa5968a8be7aa1630a2eeed10c2944,0xa2c04898596a00981644c50b1855777688615a2222e4430b0c264,0x2b91722222277bdbb30b6cc2ebbbbb1acc2fbbbbb,0x230dbdc0a12f7c2a8fa0551806a551477fa284be5e87aa,0x3ff3145307851673c685c1542aba2f55b155bdab6a,0x2a529aded4a66b4c58552c373830f15a5763a2ecc30,0x3ddf7711bdc0bb2f837b88a0551808a55144c514c1f145,0xce78d0b82efa2efbbded4cd699bab6b0dbe739b,0x46185d8aad8bbdef7b56da50a618a942ab7b1e2b5b]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_15 : List (List Nat) := maskRows q31W [1,0,2,3,4,5,43,16] [13183,3455,5503,5759,2143,4735,14719,2399,1903,18623,102591,51775,2999,13243,3519]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_15 : LevelN true q31T 8 q31d8_15 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x3bdf5fab6cc32eefbb7785b65f0ef711eb28c13596ff,0x2b2cde6102cb4e6eb2ceb6fab777b5b7bdef6ada99b,0x75ad6d8cdac36f9ce6c6195bdadbda94b2cb6f7b,0x30be12f882bf05fc7afb460a2faff824d7c84730857d7e640f3d4befd5f,0x3d5f097cfd0f57ea30cd7c14bebfd5feaff57ea30d36be0ad913244ced6,0x76b2cb34423a8550b5108ecd335bdd40a1b9c1bb1d6eecc35,0x7bbeee237b86eecbe3dee23dbaa30554aff9b75bcc226f6f,0xce6f5375dbbbeb777ddef6ada99ad3360a1b9c19bbb,0x76dddef6adef6b295537d5bebf5658c36eadd59df7b,0x616097c815a0bf9f59a305965bf165ab0611acb4c8217596759b8,0x3d596eac0a59614c375965102ec5b5ad2cc66f632dce716,0x461b6b2db69adadb59aac2cb2cb318c44442fa4bf2444,0x53cbfe4a110817301911128a111134605222268c38444,0x98528898c46222222222222222222318c4,0x16318a205d4a30c55ad6b4a694d318c6318c50aa158c,0x16335ad68c39d318c6698c61874c6314af15a2fcc517cbff,0x340b5cc07ae2d144c514c2414599048e0457ee745ae605f6bf45,0x3982902a28bd17a2a8515440b8bb176d0a2a9652cb2c3c5,0x2cd0ba60acd294048251b9c1bafd59630efab75677596,0x1f597a2fd165bcc00a16ae6042cb5142cb0a612acb4c8267596758815,0xf565bbb5aa30f165b661eac2b16d6b4b318b2c32dce716,0x8c32cb2ca14559652cb2cb2cc6311110bea2fd51110bfa,0x2600a222181a60e222265648e8615a223a22268c26444,0xa68c3e6231111111111111111134c63118c,0x5844d0f1e44d2d554b6b5ad318c62c3c89a5b5ad6b461fb18c,0x2c6318c61880c6318c6306186bbbb2facbf6bbbb2fecc02b,0x1bbb3038c1dbbbbc0663196c309d8c6318cb7bb30b4c2eb,0x3776f6f77cbbbb77bbbbbbbb6318cbbb,0x377777777c05b4d02d8c6316aaa5b9ce718c30e98c,0x162c0416b739ce318620318c6318c186183fffe1ff,0x3fffffffffe1103c3fe4ad784953fff0f7c3e1f,0x10f87c3e198661c0b41d855b1f310abfc3e381f,0x127503e3810ccc41086730b41cda83b0ff7fa1ffff,0x1ffffff0ffffa6b49e1f0d87ec7cc42aff1c,0xff7e8fa3fbf47ffc7d1ebbff46217ebfd72ef7,0x1f310fffdfc6fe7f3c6ffffffffffff9ce73,0x1141c5075294affffffffffffffffffffff,0x7fffffffffe733112739ce739a94622a94a8888,0xd145145142e88888888888888254a223fc95aff,0x1f9ce7315a15adef7ba28a2222222220c468888,0x3ff3fffff311ffffff7fff39989139cf7bdef7b,0x9893bdee3cc4af8fffffffff9ce73ccccda95b,0x628f8fa3ffc8208ff8ffffc8ff8ff888ff,0x1ffffffffffffffffffcfffffffcccc,0xe66e73def333781ff087c5085a8f048fffc,0x63e03e1c88ffa3e8fa3c2625f87c3eee1fff,0x5e87a3c20947d1eefe1fdd39cc219c45356c2a,0x3b]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_16 : List (List Nat) := maskRows q31W [1,3,0,2,5,4,16] [2943,2935,10239,10175,21055,51455,31935,32063,1263,1023,991,11391,2015,1033919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_16 : LevelN true q31T 8 q31d8_16 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x42d0450fd01f3133fe8a1e8a03e08feff45010ccc4d,0x84339c46c2a313821dabc21ff087e3e3cc46fff,0x1f0f863fc31fe1f0c47ff87c3eee1fff7,0x3e1fde666070c4f0e67d1981fca28fa0381fc,0x1a280e60733ffc3981ccfccff087e644d91373c,0x73314d34afc311bf33f33f3f3f3f3c3e1ff,0x21cffc0f87c39999993119ab3333303fe1,0x10f8a108bffffff9e1f0e7f988fffe1312fc3e1,0x3fffffe1f0bf87c23e730867ff4d5b0ab7e1,0x92aa1f2957ebd7f98a2cf1a1705e849850f4531414d0aaf04,0xe7f988ff9e1f0fe07c381ccf0f87e609f304f,0xe7e57043147d5eac1e6294c89cc9ae0e82babea63e6aff,0x1fca6629e28c5450c1e53e046fef98abfffdf7ffa28f,0x68ff7fa3ffe3e8f5dfafd7aeff04f1bf9fcf,0x11bfc956fffffff9ce73c69ac5294afffffff,0x1ffffffffffffcfffffffffffffffff,0x3fff93315a73c9ce73c518af8a504508a1f040f98981,0x3e0810ccc5808673ffd85462c843b507fc21fffff,0x1fff0fffff87c3eee1ffff0f873333c21,0x7fd4af98a2cc56e456e79ce739de739de2bf7ffb,0x3fe1f0f87c3ce739c573e6af9abd5eae739c,0x3cdf263cc5a9888fe739ce2ee738bb9ae739ce2b8fc,0x3ce3f15ce739de18b7ce73bc1b94728e0dca39fc8,0x1e51c5dce68c5ce739c5cbb8fc31779ce3f39cfffff,0x3fff39ce6d8dcb6373ce739ffffffffffffffc,0xf39ce7fffffffffff39ce73e73317a739f39c,0x1e739ce7153689571f3295b078fc9a0f261c7a4cc44c687e0f,0x11e3c78f68788e56593312333333329cf32662f8f98998c13,0x22331199034624666660facb07d6583f07e38f314a662b63ccc61,0x8fd4f43cc629b0798b5331787b2739e53318f044c64111f4c7b4ab,0x83da94d34a15a15ade6f333314a52a15e180d3,0x131977b52b158aa1542a85533199822a63d353a86195c,0x78ae71430deaf0f39fce06998cf4c4542222a98f98fc,0x778adab7bcc508495810a8a57c0606c5588498810da8c4511227489d,0x4471a6b042211088701b14624e66662845423994d598a,0x98d14d54cc6950318938220d8220d999980c0d80c6352982244ea889d,0x88b31e998a6a315f1d4635d3e2b94cc6cc2274c6311227704489d1122794a,0x1563582c043146650fef8131b5c2f9ff983cc6ec,0x1c9cf7bc50334ab07b56f3799999bde630454c,0x17cc71b9c1b33799bdab6aded5bdab6ade6c6,0x152b63295b56d4a5036d44acab6ac52b156a262556a,0x2a6f11116fc6883fcdef37bcccccdab6ade2b799b,0x77bc52b14acccc531422a52998ea31514ac7c11,0x26323788e4444440b02f6223e271386a01e371b,0x6220588817ca90ffa0581c88a28a05f256bfe8a273,0x19cf1a1737bdee223e1af998dffe2fefc7cc43b]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_17 : List (List Nat) := maskRows q31W [1,0,4,5,2,3,10] [10303,26111,8831,8767,13759,26239,32191,32319,6639,1791,2943,2927,1111,2399]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_17 : LevelN true q31T 8 q31d8_17 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x1888881c1623c51c1473e628b3141c507d90822ee281c,0x3d17b147d028e0a39f44d70ba17535c2b8396b0298e00efb,0x4601e0bcd8d1f1f1389c1da5076946e37f31c227cc71f1c,0xcc73c531cbc705f57ee63cc739913e3f63e7bd8398e80fb31d605,0x4723bd16222223d35091542d7b8b88a0581c,0x6228a2817c9d5ffa2898b331da739cf1a1737bdee05,0x188817ca91ff888f86be663bff8bfbf1f310ee1a8,0x6a88c8f89c4e222223231e371b6a1af145,0x456856a223e2223288a2288ccf998f1fff4cc79f,0x7e8fa6623d1f47efe9ce739ce229ef7bdee2a2576a8,0x4a58f042a4813c12645011413c2d4eaa8ba8cabb516b1576a31eb7555b8,0x39f1f91389c46024466450094023c518f91b,0x637f304f9827e027e027d00809f402027abf7845018f73,0x1228326b88a0d4d71141adb7cf7111ba663e66cc7dd8d4f94f9b,0x11a3b063f4447622223e1746a2217440240d1c,0x6220688257a223fca93fff9ce73ca85cdef7b88,0x1888f888888888c8888ffffffffffff,0x7ff2663fce79bdef7bd9901bdee01e16888f8c048,0x19c4e1df2222371b6a1afc685cc16223e88,0x688a2332222328fc32068fa3fe66417ffe1907ffb,0x7f326642664e711bcd990bbdef7999b8dee3d4a,0x3f36c6c9b6372d8dcf37ce739cef39cef371f1f1b8,0x771b8dc472239147068a3837cd5f357abd5c,0x1e739cdf28e739473736f321a6dedfcdf39ce717739c,0x2bb9ae739ce6f8fce71f9b8888ec190f111d88,0xc447c2e88d19111110b9743c1913110f11c888,0x18ffff9ce7315b915b9e739c8888888888888,0x6223ffffffffff9ce7273322a739f39ce739c,0x3ce6e22222288a2222888f8888888c888,0x18888888322e223fca97fff9ce73ccccdef7b8,0xd11111144444444464444447ffccc8cfff,0x7fff3fffff7fff999999bdef7bde6f7b8,0x13b4a17e2323e2713704878cc8dc6da86bc5685,0x2d4447c4464667ccc8dffa7f4784c47a3e8fdfd3,0xce739ce229ef7bdee30120ed285a223e27137c,0xc3c6e378d60b914679903ff451993323b327388,0x779b323f7bdee1a6a1af88f311a3e2713888c88,0x6371bf99921ff9fbfcccde026024350d7988d913,0xc4e332332371bcc3247333e8cccfca28ccc,0x1ccc888de666f3f0a98cfc99142450cf33336d35b,0x3f984509925f999f99f99f8649fe6f3333336df3,0xef7999bcf31bcc71f2880c77a28a3d74fe6bbcc78f320bd5ea,0x7c95b2580a05f2966664a192b32d50b5b2ea4bcb517a0618abcc969fccc97f3230c8df3240c92,0xfabd533260c999993464dcc466a5193864e993ca327fc531cbca21168a28f,0x67f3f7a663cfe1906fef5cc47fc3205dfd5eaf6896117ca5a,0xcc51678d0b995ca99af865029a155f3f9fe53fccfc,0xd7311ff0ca1cf57ab0799453228b32b914465199333228b08a398f9aa8,0x1a28ca6652628ca5cae6536194ea]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_18 : List (List Nat) := maskRows q31W [1,2,0,3,5,4,10] [6775,1263,1023,991,11391,2015,12607,32447,21167,11839,11807,4747579,4746927,19078207]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_18 : LevelN true q31T 8 q31d8_18 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x7f7fba28a3f7fbfdfefc6deff7b1bc6deff7b,0x1186fd92c5bfdcc51662b42b5bdef6a51536a52bf7fb,0x3fbdfecc93fdfeff7bdfef6a98f32a26de3f7bdee6a,0xb7cd4adecca9def6a5194ca52a8a289a0f31ce65110f4ccc,0x19989040ce3d331ee663fe3cccaa1fa9e8799573637990d33229bd9368963,0x47cca5bc1e54e8fcacb1a1f83c78f1e3da1edf99331232b2ccc,0xd39e64ccac1f31332b66df36fcc328b2b2cc1f59195c64ce5643eb2c,0x23cca8cac87ce73ca6657e379960de3e98fb07ddef7b531bf6c,0x5e9edf630dbe737ce6c61a371be72391ba6658b5b,0x5a56da6b62b42b5bdef379bdef71b8dc6e99964a6f,0x4c9c52a9ab6ad99539b06dd0a2290ca6a1542a9b7edbdbf731f3,0x11fbde6f7bdef79bb1098e9b288c437bcc518920db637914bb,0x12295bd9b7a663e6cc80c7d99674f9be5332d3621259043b2973018a9e06c,0x8337914a452b7e34d6084422110ef14624e0366dbf6dfbca7bcc,0x1d996b4f74ccb6c11062294c9dc066f06cc329301b3018cb7c0606c2294caf,0x16f22971bc8a56f229b7bdbc3e6ccb87dbee231ac1637b8,0xd19865ce6514660f32eb3273def360d60fbbdef78c,0x5bf6c7cdb8dce0cd6dacdef79bcc6f327b33337b,0x399bcdef636f7b1b7bdef7bdef7bdef7bdef7b,0xef7bdef60dbbd98ebbdeef7bdef6adb36dfbded9b,0x2fb31f77bdbef64b2ef7bc5153eac537b7b7b7e34420e6f7b,0x77bde6f7bdef7bdef314a6f327f14a566194b8acc,0x16f32c1bdbf22005688777f012ae962cc7d6ac2d3777777,0x3b21456dc400f6216ec798950645fc4e26eeeeef1b,0xc6fe8012af1632efe85975634b6a6b9ddfafd77d8c03c,0x2b73637cccbcf9914eeeefeafdbbbbbbedbe7b77,0x5ddde3fe3fcabbffffef9579fdff9ce737777,0x1da95b88f88f88fa223e88f8f77778f8f,0x5ddffffffddddddfffffd77fe8cbdfd7fae,0x2b9dde87a1dfc6fe7f3c6777777dce7b777,0x2eef04b3ea3455f6bf5ad69dddf45e8eb71f1f1a8,0xcdddde371bfd197ba9997ceeefeafdbbae75cfb,0x753d3bbbbbc6f71ea57cdb1b26eeefcdf39c,0x1e737cef39cef371f1f1b8dbbbbc473911c,0x7711c1a23837cd5f353bbbf3f9ce739be51c,0x79ca39b777777e6f9ce739be2ee738bb9a777,0x5dddddddc677719dde0968281a3cabf2ccbe64541151377,0x5df7ce6e3e3e271377778e46fe665ffcc8a877,0xbbff39b777777df39b7719dc677778888,0x7fffe739cea086adef7b77877777777777,0x173300cc1777777888888887778888ffffff,0x7fffffffe610cf7bdef7bdefd3ccbcf4ffff,0x1ffff2b03ffe739cf33314a52bfffe8fffff,0xd1ffffa32f7f5ff3330bff3d9fea32fffffd8cff,0xfffff9919fffffff9ffffffffff3fffff,0x1fffcccccc9ce73cccccc08617dddd7e082ef,0x4ebf5ff9908ebf37a70ebe20883b6d2fed7c24b6057da5f211d7ea5f5f,0x109987d0f57db4be454915352d52cb2cd108e4548a4548b5108e9a4d376a,0xd4dab6c6cb]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_19 : List (List Nat) := maskRows q31W [1,2,3,4,0,5,12] [8703,32639,4223,4159,2815,2799,4863,3711,1119,2431,10239,5375,5311,6783,1247,1023]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_19 : LevelN true q31T 8 q31d8_19 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x21a97c266186a0932e20848530869021084212d79aa510a610b5e1,0x7daaa954a08695308695506a092d755410f5b41a83b0d5b,0x42be10972de168cc4087c1021a5198a10cc81e0d44fb04241e6db41,0x3b0aff43d0af84cc622a8215821085aa51156108b5529349a,0x5ba1a9b5616cb086a820b9c01de3cebf3affe7508266388220cc81e,0x17a70ebebfddd556ea092da1a9aa841106aa97ea0932ebe1331aa,0x6a22b08aca802a000000684122b1a22b1aa841211c41211c41aaaaaa6d55536aa,0x932e41e55da9c01d7fa456500e66403958c45650423ae104cc9d199420e884710572e,0x100ed4431d50bfd6d0d572ae36865fa89695f281ea5f072b057cb3422b17c847,0x220af882423afd45ae2f975400beda2f497cc346d1158d34456108e208824238008350036aa,0x1a9b4423882665882423882000e456003681c8ac6d00082666108e2080108e20908eda00a8ccd00,0xb68cce8aa17ddde3e3e27138dc6ea87aaa76ed4dd,0xd51eeeeeeeeeffeffeffffef37333e6f37,0x339ce6efb3341df7bdef7b88887778888888,0x61ddd744444412d5111ffff39ce7504356f7b,0x3b88888f88887778888ffffffffffff,0x3ff30867bdef7bdef61dd86ead843bd863701,0x7618dc6f7b52bc3eaf0fee9b7b02c6fd843b88,0x34f6fb70bef7bd8c3703ce0ce30c1e71f8fb186,0x3111542fc447c7c44ccd1889903ce0a878a6dc46ea,0xc5d57547c4409604b111bffffffa7364d938,0xc53d8c1e739b186f689706bca5ff042b0813c12666919a73c69a,0x71a468999691a332d4d34af04c04ff3237f3ccd49fcccd5ff,0xe7fe66667abd53207881efcfcfa01280404fa01010cd6,0x1335fd5eaca666c4ccd9c9ce9ea73a7a988cd5fff94ccdac,0x2a336d4ca666e5333754c6a9b582838a0f8d2fe66653c77f,0x5dde330301cccc77f7a328ca32999bceeef3,0x11f31f8456e19b13c207b1fdfde999beef94501c048f8f,0x1a28553a6add3cd8698a10b4be10b41c04087f3c21,0x43810e0252bc209f5c262882069d2a6108f98434affff,0x3f4e9ffd0a0d30ec34f6be7691d7ebf008eef91810cc8ae,0x48ae9b8243ffd1ba74f6d53681056856b021c04fcfc,0x39980845719ac08094c13eb84c51f0825304a64574c7cc7ffd3a6a,0xd3a6aafd14ce0ae5630bdfa2b411df1ff28ae628824d757d57,0xea6bb280404f8fa14353e57e286f6897117ca60fae561d7f,0x10498a2cf1a1714d0aafcf312ffc133e7f3fc04fc,0x1cf57abe60845719afe09304fc337bc133d4670f822b0799c53,0x245764c7cd594cce3c519c8d2ac1ec1d4d2fab7809bcfcf,0x1ccc8519ca180a8ce652a8550aa154cce1fdfef7ba622c,0x23d83e623357fd353d3750dce0ca5283ce53e702a,0x157fd3a8972aa994c38d558eeef52544cdd495199955555424,0x1aaa126653a798eeee667bbbbbd3339c81ea74cce81253a6247,0x1777cca66296653338b2999b194cce9ca782477333ddc81e777,0x267519d6eeee40f2e207b54f440f2e1232999d94cced1230494e9892aa6eda,0x6eaba8155540a5fa97eacc77dbbb82a9d30545333b8301,0x6999df4c494df29e53ca780afa7f4c48e6753bb048c120284824,0x4153124c48fb7777d829f60a186a7ce53e701430c0a186,0x21e72391b18677]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_20 : List (List Nat) := maskRows q31W [1,2,3,5,0,4,12,20] [1887,3935,25471,25407,42623,42559,22975,22847,103103,35647,65343,31807,5807,2231]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_20 : LevelN true q31T 8 q31d8_20 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x69d44b9d54ca62c6aac12115e457891dddcbab7aaea2672aba8ccdaaa,0x1aaacca74f3048457915e2477773341dddde999e14e9d333c708af,0x99b582422bddccdf777cca6629e653338f29e537722bdcceb777,0x1712308af22bc48c22bc8af12115e2422c1dccd07705531a9f29f01436c15b,0x20adec15bd82b6ade6dbf6dee0a7d8c0a056c60502b7512e8da,0x76531e34dac6f12369bdddddb575133adaba8ccede2b799b6f,0xedbddddf6eeeef82266de37891dddf32998a9994cce4,0xbbbbbbb7b048246f609048efb0d36c086a5f086a22c43b,0x34bec2108421099df4e94a0869f87e9d3a5360434a98434a,0x77ba60adef61d8283ce6f7b18141d843b5372d8a6c6c6c,0x5b1b2a6ca5f9ce739de739de19e5b0ec3b0ec3b0ec3c,0x105739ce71b8e2844cdc53609154d54bf39ce728e739470cf3,0x5b0486763609297e739ce2ee738bb9ae739ce02b9be739c,0xafd552fc3bc7d3a7f3a62433d048249903ce0a87dec6086a,0x69b654d9511644596c4bb128944a10d3122a9aa9d31236091b049bdd3,0x20ad879c0ec15cef0cf5e739de0dc7e3f06e51c33db9c,0xf28e2ee73467bf39ce2e5dc1b80ae4706e739ba9b36a,0xb72d8a6c6c6c6c6ca9b04bce739b56d5b6fdb66c15b12f39c,0x79c052844cdd53609154d425e739c6c1219dad82412f39ce739c,0x1e7015111110dd86ef6223e3e27138aa371b8,0x62006223fe73aaadedc0608438877ffff9ce73,0xbd553ef7bdc7c44527fd53ab71111002dd88f,0x202563b74b36f9cc88c6ece749516bedd2eb2937b2129bbbdc380f5bbd8,0x17fa004ac80133e3e89ae20fb441f6a6ba93b5107950ef49dd8c03c01,0x1e6c68f8f89c4e2a8a48dc6fe667cfcc83ef07fa4f,0xabf7320f8cfa9907d49b6f9ef7519f749b33f21ba41f477add8888,0x188f8f4d4242fdee2e21dbb0421c43bfb77ccfdf,0x7ffe6dd999fd39ce6f5375f7bdee1bb111ff39d4dd,0x1dee3e2216ffaa756e3c978f8ffffffef9591fd,0x7fe739cf1a1736a56e23fe23fe1fdfe887,0x1fa3e3e3e3fe3f23e3e223fffffffccfff,0x3fffffffbf5dfafd7aefa3c13ffe8f1bf9fc,0xf8d93340273cdce7bda8d01cdaa37b8f52be6d8d93,0x16ca9b297e739ce779ce779b8f8f8dc6e371b88,0xf22390fc1a1f837cd5f357abd5ce739ca39c,0x79473736f340a6dedfce739c5dce717735ce739cdf06,0x79ce0dcdc4447620d0334122223bd8888a223cd05,0x622228a2174468d0688885cba201511c8888ff,0xffce739b654d825e739c8888888888888888,0xc47ffffffffff39ce4e6683ce73e739ce739c,0x1e6de1ccc1888877788888888888877777,0x5e1ddddddddddddddddde2223fffe73,0x19cf7bdee222222222223ffffffffff7b,0xef7e9e67cfffa7fffd1fffff47ffebf5f3f,0x3e40f7b3d5ffecff25e7ffffcacafff9ce73c69ac,0xa94a57ff9041ffffffffff3ffffffcffff,0xffcfffffffff266844e7939ce78a342714a]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_21 : List (List Nat) := maskRows q31W [1,2,0,3,5,4,20,21] [4735,2415,1919,1887,3935,27711,8511,8503,21551,9791,9759,9663,7359,2223]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_21 : LevelN true q31T 8 q31d8_21 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x1f07f15de8ff33fffe8a3e7f3f78a28fc048f8f,0x1a28f57a9afadfcadadcffcff7f778f8f8fc,0xe7fbbfbbbbbe4f0d089e4f1fddf6acdcd2a,0x99f532912a4777cc99a01331ff31cccf79ae13d4f426ba6c6f,0x26814cd076f64ea25eaa994c9826278eeef50989d4df554df993,0xcf31ddcccf77799a1427313342e6df36f7777c13342304cd0c,0x1c13c6f779bbbbbbb789d36fbab76efb56f18dfb,0x166df630dbe737ce6c61a061b7ce4723630d56ea,0x2fbaaadb76a6ed5bc7dbbef7bdc6e371ba6686a95b,0x559bf57a9df6dedfb9b7cdbddddf7b7dbbeeea,0x4cfbd948b55bbbef14680ecc80ccdb1bc8b3d9166dec73341f6353,0x3cdf298dba897bab6532e3556379166459b7bb96c2eef555555b,0x715bccdb7edbdddccd0777d9a1d4f74cd0fc1134271bc8b377,0xbbe53ca6eeeeeede459b79166efbd8dbdef7b1b77b,0x99f9bdeedddf7bdab7bde6d9b6fdef6c7dbef7b,0x3bdef7bdef7bdef7bdedf6fbd92f9bdef14ac6f6f,0x5bdbddddf7bdef79bdef6eefb777c52b14a7,0x5dddddddddddd6a897d58a08ab1a5b16ac2d587777,0x177587658765bb51078b10ab5772868acc58d10ca165d58d2daac2e,0x5ddfafd77586ab8b70761b1a313da32472b045a1169587777,0x2ee3b5550ed845a1a2395822d1dddf1ac1d9dddddeb045a56076,0x5dddddfda17ff30acbc2ce3f33b856667732628b3,0x2eeeea022abf3cc4cf3207f3e8c04fa333e7f377,0x5dfd5ea777fccc22d4d12fccc22d48b577777777f,0xe61a27f9845b62eccd1a299acc5cb9dde87a1df06c,0x1e6730677777798f9a9dddddc92825f8a09299b0d15345b08b5,0x48b522d48b5777722d8bd330dc8b6c345cc81c22d48b522d48b5777722d8d1834648b6c22d4d1a,0x1c22d48b57777c346f08b677777722d48b522d48b5777777d12ffa,0x1299f45676b35ad69dddf45ea6875c3134c8ec20875a2085dddc75,0x4d1c347475cd1a29a3478d1f7777c3483075775ceb9c75d1a43a777,0xbbbeea6cde34d98d8d8d8d8eeefc6e39ce738dc73bc,0xf39de1a45b56f36dfb6c7777e371ce739c6e383739c,0x11b8dc6089a478d83abbbbf339ce738dc728e739470d247,0x5ddddf8dc739ce71b8e2ee738bb9a777777777,0x5dc677719ddc9292600a0a29a30acf2ce707522dc8b71d5dddcd25e70d26,0x70c4e323f07522dc8b71d5ddddb8e70d27c22dcd28c1d48b77777ce70d29,0x5dddddc75e708b77719dc6ba8361df85468c043ea,0x1605bcd1c0858c88183ce73630ce30c1e71f8fb186,0x3b08761dc06371b8def6a5787f74bb7ec21dd2fb,0xbedc2fbdee2204a0a8aa16888f8f8899a55113,0x12085c4b0f1bba84b6258f12f9a33fffec12ccd1d9cd8c8,0xc0c25e739b186f8812c44446ffc4b312ef130d11c,0x39899840f7d1998689667e514666668d14cd664cd2b,0xfffe3330d2334a333318cf69affc2b433f266961a5b3c,0x3998a69a57e7e7992186497fcfe7ff99ff9eaf,0x5598410fe7e7e7e6666664c466acccccc]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_22 : List (List Nat) := maskRows q31W [1,2,3,0,4,5,36,27] [4107839,52799,239,2143,4735,14719,27967,2399,1903,35903,25791,25663,32063,16543]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_22 : LevelN true q31T 8 q31d8_22 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x1b6b2f154661a2799450cc1e69066319fe36739cc,0x230cf8f9ce3f1f14a59a595bcde1927f9f9018,0x10e67eff7bde64c466acc7c7cffbe5df6c6,0x6c6beee8dab7bdd125d2dc8d2e94a525cbb6fb34bf7b,0x76f635dddd8d77bbbbbbbbbbbbbbbbbb,0x1bbbbdef7b94a52def7bbbbbbb949529494a,0x2a55dddca46984a52bbbbbb34c6eeee22c61868,0xc443190c63220d328881861975c5c5fdfb18c,0x59755d57cbe4444318c644440c30cc67b18c,0x7ffff9ce718c34cd8c6318c6739ce737254be4a,0x4ad297aa42329c9a934c6319245134f2452bd5feaf,0x7e7f3f57a98c633d8c6318c633d5ea6318cf,0xd0aa14afa14a51a6931134d662222c6319364e6ad4e6a,0x1d31869b318c5628cdc56294c67b4ab6ada5342a94a,0x60301f57a94a52bd5f4baa97a1542a8528d37a622c11,0xd334d5822c1198f9abfe9a9e9ba86e706cdeebf399c,0x78adeffed7aa5ee29709a701546e97532971134e444458cff,0x11a97e738a1867dbd2fce3f1d5bdacbd2caf57a94a,0x152be97f550aa154b88cc7cd54ba9e97757fefbb34eb7b,0xefbf46c6d8df4739cdaedeb7adaedbecd3bdef6fb,0x1a39ce47d1fbdffa8ad357aa628b315b915b9df39bf,0xfefff7fbfdfeff7fce6fe6a6f34d3d5357a8d37f,0xa95fce739b98f34f26de3f7ce6f7c34f79bdcaa937c9a,0x1908caa952f25e488b96318c922f09a992379a60de22de22df4dbe97,0x2debc6fa6c6318699b18c63046988d2e22bc34d5794cd3e6318c6fc,0x2bc3169798de69e318c630d3f6318deebc33b178ede6a0318c6379a82bc,0x3a5e1a84dfa630d33baaf76d5a98c632eaba5eef9cbb,0x3c34c6f97cdab6a6318cdd3dd2e30c37239ce4738c,0xb0d366318aa6aa5f99ce739c34f79ce718c34fd8c6318c,0xb18c6318c6338fce738fc350f86a20c30dce3bf39c,0x31ce3efbb35177bdf76fb1b636df746d5bdee8dae,0x1deb7adaee739bd8c3739cdc6c6def7b5294a6f6f,0x16f6fa5ea212a97df39bdef7bdef7bdef7bdef7be737b,0x15294a5294a52b7ce6dbdbcd406f6f6fdf39bdf0d43e1a89c,0xf37bbbb8b8bbbedddc7c7c448d468894a2a,0xc55177171f7755d8d7637fffb25263654d825,0x8d7635c5dfc88b9972eee2eeeee2ecad4bbbb,0x6eeeeeeecbcdbbbbbbb1afb7db1be8012b59b0d47f,0x6892e94a5292e6c7a8b746c3522a7b1aeeeec68f8f8,0x3289455155dddddca46a4ca52f6bd7abbbb948d4a,0xca52bbbbbb352eeee3fe3fcad5ffffef95adfdf,0x1f9ce7315b915b9df39b88f88f81be881be88f8,0xfc7c7c723e223ffffffffffcd4cfe739cf,0x3ebbff46a6febfd72ef7f353bffdfe8e739cfa273,0x4d4f9ce7be737be1aa1cdaa220d468889318c888f8,0x623d8c62e8883546220d52643222225f2f94e53,0x19552a98c63222218c63222218c64318cfff,0x3ffffffec6319399aa739cd8c6318ce318c]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_23 : List (List Nat) := maskRows q31W [1,2,3,0,4,27,5,7] [16415,20863,20831,65663,191,4735,14719,2367,1903,42911,21919,26015,43167,10911]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_23 : LevelN true q31T 8 q31d8_23 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0xc130528915b12f96a5a916e722f398c6323e3d8c6320cd1,0x30695318c67e8d4dd4cd54f3557cd566318c9e8d5799ab1a6318c,0xb186acb18c8aa1b5111f1f113354622624888888,0x89604af1c34caeabaa20681a22239ffffff4e6c,0x19d3354d9364e239ce7363739ce6c61a2a6d47b72daf,0xcc48da9896a6d095b5da8b746d76a356b7ce6e3e3e271388,0x1054409606053c0c2578e1a651b057ccd5bf9893e9f897e8,0x1a66a77d14cd5cfe7373121abb3120966b849a3578d579ae122e126b7c,0x1e6e2237c357f86b0739b056c6e1ac3ce7360a1868aa168,0xc47c7c44cd528898eb0250543b896222397558946,0x606888888e7fffffb262535899364c4b3881b9c,0xf39b186e739cdc93cd49ff92318cfa3ffffe8f,0x3fffa3537f5ff3358fffcd5bfffc67b25f2f9795b32,0x1ff94e539352698c633fffffffffffffd8c,0xb3d8c6318cffff6318c9ccd649ce6c6318c61acac,0x1633daf17fe8ffa3fe66aaffcc8247a7ef1f1f5cd4e,0x18f8fccf556fdd6db5ff1f1fffeafffffad,0x3f5a27364eb4d6464d93ffa6a1b9c1a1dfeb4d668f8f,0x177f5ebd6ffa3fcd4cffa28ff99aadff32099c4befea,0x6d7aadb8adf359ffe22b7d95b335a273633fc6ade738a,0x461bffd5fff5bfe27312aa4845c9a953293648c632793,0x9a9f3322a7937a66aeccd0712bccd6913354f46abcf4266b51ad66b630d3364aa,0x653909ca72aa425909c88b96318c9ce739d39896627313,0x58c61a66c6326273139899ac931335b58c6318c63186b7318c,0xb18c65df0d4be72ec6186e7386a8739cc6319c61ab2c,0x58c6319c7e70d5f35839ce71f8fce739ce71deeab,0x1dd9de56a6318cbaac4b7cbe6d5b5318c66e9ec4bc,0xf39ce70d6fe3186b2b18c55350979ce718c35b98c6318c,0x2c18619111111266b8222279ae294222e5c8b9128,0xd089a44435c911311892444622222224cada4,0x288889a4444444444449ce739cf5ad6b53,0xce739ca5292224e739ca5296b5ad4f5294a52,0x32948d7394a49a4d26b49ad2269135ad6b49a4,0x3a4924a645d4e664a4f46ba6b5ad6bf5ad6b46bacccd299a592,0xaf27244444449d79d79579c91135ad68d76d4a5a,0x3a94b59ad68d77d6a5a6335ad68d7835e64c92f0d7a5e48d7b4,0xa22221af8889e88407901e89a44435f5113118924,0x288c4444444444444444d222222224c8bb,0xce664acf5ad6b46bf4ccd399a5b294a48893af3af294a5a,0xeb5a35ff5294a5294a46c04a52d6b5afd6b53d6b5a,0xd14697222e5c942226b35ad4f5a9335ad4e4c4,0x1d26935a995b69ad69135a44d2693492494e73,0xce73d4f5ad6a739ce539c9112739ce539cb5a,0x3ad4f5296b529488b936048b9908e93cd82d27febf5faf,0x256e6bff5a35d35a9e8b76d1de7a5695ad6bfe8a3d77fae,0x2bbe8ff9fff9b07fff9ecf57ffb3ffffffcc96,0x1fd7eb5affff3353ffffffffe7ffffffff3,0xe8d849cf53d2a73d2946c2a94a]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_24 : List (List Nat) := maskRows q31W [1,2,3,0,4,7] [16511,16575,5311,16639,1087,1055,1535,1503,16703,16767,9087,511,495]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_24 : LevelN true q31T 8 q31d8_24 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x1d6b5ad6b5ad6b5ad6b5ad6b49ad6935ad6b5a,0x3ad6b5f3ff9febf5ad6b5a9ebe7f3f9fcf53,0x75a9e881af9fcfe7f3d6b5ad6b53d6a7ad6b5ac,0x1d6b53d6b4cd6b53d314bc361978a11d26b5ad6935a,0x7f5af20675ad6b5a361f5ad6699ad28d88d6b5a6335a,0x1d6b5ad6b5ad6b5ad6b5ad6b5ad6b5affffff,0x1d6b5ad7ebffffffff5faffffffffd6b5a,0x19eb5ad6a7a528d895295a499b1539e935ad7d139ae,0x2ba6bbe7451fff3c99b1739cf26c988ce7366a7af,0x1d4caddd7cf53d68d7ed68b77d1de7a11d2be7f3f9ccc97ff,0x7f5ad7ebe666afce7f3f9ce73f9fcfe7f39e8d8c,0x339ea73d4f4a5089b1a22a11d4f53d615c9accd261b1da,0xa666b5ad6b359a11d08e6664f33f279f993,0x75a9e6664e739e518bb28c5d993cccccccc,0x39999322f35ad6333044d8fcccc6335acccd6a7a,0x19eb3333335ad6b5ad6b5ad6b5ad6b5ad6b5a,0x749ad6935ad6b5acaca733263346c26b5ad68d8cca73c,0x3afd6b5ad1b2135e4c4744126b3333441368826caf95f5ac,0x3ad1b226c96b5ad6b444a6b5a364f5ad4f58bc3653044d95d335a,0xe8d96d3344d8e8a6ad564572eb2b2d16f1acd6b5ad17aba22532b2acab2,0x4c99cc3360d08c365f5a366089434d4d6422533332b22098d99cacb2b236448bc364b0d9a,0x9b37844a1b3844a68d9dd69266cf4e7a49fce739cff289ae9ae,0xe51999ad6a6c988ce7366a7a9ea65736b27a9e8d76,0x746bfea7a03acd08e8472739cf273d4f539cf273c,0x6739ce739e64f32793c9e66b46c89b25ad64e7a11,0xce7a11c11367f0444666d04cda19ce73c9ae9aec3644d9220926233,0x111993645064f08bd2b9c8bdc22f70b792eb7044bd630e44708bd9ccc9acc3366793,0x111988e6117b9845ee08e08e1b446d1e089b49a4d6b5ad26b5a,0x746d29b4dad6b5e6d3eb584126b5a20935acd335a36a0da9d6b5a,0x58cd6b5ad6b5ad6b5ad6b5ad6b5ad6b3330c9bc,0xeb5ad66664d79311d66b333333335ad6b5ac,0x1d6b5acccccc96a5a96b52d6a52d4a5a96a5a,0x16318c926b524d6a6233988cf4ad6b5a988cc458c,0xb19afd6b5ad08b18c9d79d76318c6318cd6b5a11,0x1d318c6698c6318c61b54c63359ad6b5a11633524,0x666d5ce7249fce739cfd9431731732863193c99b593,0x673c669929ca72995d129ce52d4a5a9019016318c,0x74c9ce739ce73d6a739ce736326c6318c64e73,0x336326c6327a364e73d318cd318c630dad631926a4a,0x32062ba6580d25e488b990196318c2f5d861d319240596f92422e4dae,0xe0329464e62978a11ca6ac631869b30d656315e0b33715f4cdaf,0x163199998c6301998c66500d402c1b2805831b606d8e2f0d9a,0x444da2c63186d530dad63179305e81735e698c63318c6318c,0x2c633092a26cca0d29af018aea06c0635ccd7a3600d81c2de8baec36c8db336d0db5c060606,0x993b86c29b0c6c49b1b866d1a1386db1b6e6dc1b72c63333330181b018dbac3650d9b,0x9b3e6d1e1b766de1b7a6df318c]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_25 : List (List Nat) := maskRows q31W [1,2,3,0,4,5,17,7] [22687,3983,20095,103295,67135,67391,20351,27519,67647,2399,4191,1919,1903,3951,28287]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_25 : LevelN true q31T 8 q31d8_25 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x324c36ff32499f86e06667e51999994666668dc1,0xe6b3266e1318c663082a935254b0aeb9664979222e6592,0x1c6318ccccc327b14bc508e666318c6318ccccc,0xb18c6666666318c6318cc6318c6318c6318c,0x58c6318c6318415489b492a441595d92c20ae46bdc84645bdcb3082b,0x2a5193f8a11508e19b6ac6319999986ca9b38226d2657cccc,0x1ccaf9999995f2bd7cfaff5b9999999995cb7ec,0x1ccaf86e1d7c21df275e75f332bd2d9995fb95f2baab81,0x15667d6d7faf85d24ebd79d7c6dd7c6da874aeaaf999dc,0x1ed7ccccaf95ebe666666666626b34989ac,0x399975f2f31b79186e266646518f8f9462ecc,0x746e2e6b3172ecee519467706ce6730615a15acc,0x1cccc145145cccccc14741474cccc3283051e3c5cc,0x7307469a1d33333333333333333333051e28f,0x73333323b06e3476222223fcaedfff9ce73cc,0x1ccdef7b8888a21e1e2885d11a371e222172e8,0x2f144510f03472220688f888888888c88,0x311111ffffffffffffff999999bdef7b,0xef37bd8a2d7ccaf5f05af5c5cccaf999f99e1c,0x399999f9f99995ccdecccaf86e44f089cc9d79d7ff,0x1fffccff8caf8a557a6af17c5ffff33ffe7f3f,0x3809f809eaf50bf5ff2bd7cffcfffc8f8ffc,0x73fffff3f3332786e4cf279ff99b566c3dc,0x4dca0e6743809f4663b85ff280aeccd1b961d662e,0x15c17ca3e8f708d9c0f306f087ff33e626273c,0x73314d34afcfcf32873fc3e1f0e7e07c3e1f,0x733f33f3f3f3f3333332627356666660f,0x168789e615e1998eeef89857d62660f1e3c78f023c894c,0x399865163bbbe6618a5863fe6098f1e26274c4c8947777c,0x5ddddf3333330dcc37373331df1dc824777777,0x7176668824cd662e5d8cc373b331844a0fa63c5685adcc,0x95e399999999ac370f35982d7ae28a04522533330ca3c,0xe6666661b9186e4e656d7af5b5b4eb4894cccccccccc,0xe61b9e6e6e666666661ba045ee66666661048bb330dd1c,0x39844a11295e9d703805ec0de104a040904a281140e53a6fba7b,0xe104b4e9904bf4fe9e63be3bbe666519465194cdd27,0x5d8bcc366998cc2094894225082598f98f7c77775104aeac186,0x739cce73061a81a8ce728e51830cef4da034f30af2,0x733089422f88be2251dcb7f777cbc2bef2f3008102073330ca4,0x7089422f88be2251dccdf777ccc314f0c80cca74e9d3cccccc7,0x1777c77777ccccc374ddddddf19845f61b378cc,0xb33089422f889422fddf1dc825c1b399cc194412a88255294ac,0x1c2097331422a1172095f06c209706cc5343a2b30af3ccc,0x4448941d045dddf2f0afccbcccccc32971422a117777,0x1cde18a99bcccccccc7777c77777777777,0x38cc22530d9cc663331df2be657af82d7ae2e57caea,0x73ebfd6e666666666657374b332be1ba35f0894c9d7,0x19d7ccccc52b33339c56286cc]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_26 : List (List Nat) := maskRows q31W [1,3,0,5,4,2] [7103,17023,25919,2367,2335,4927,4895,6007,4223,4207,13311,9151,9215]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_26 : LevelN true q31T 8 q31d8_26 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x15342ab2bd7cae28b5f008b9ce739cef39cef0dd4c06,0x2a5194d8a1eaaf94d59ce739c8e7391c37572b8365706,0x1cccce6739ce701b983cdceae44a6739ce717739c5dc,0xeb9ce738412f15ce739cef0dd6e739de470dd7e7391c,0x3471f8fca38bb9cd1bb1ce738b97706e51ca383739c,0x2a69b159998d8d8d8d99999ce7399998653e2978a6c,0x39999ce7399999999999ce739cccccccc,0xf39ce739ce731ddd65e965eb056dacdbc585585777,0xbbbac42cac42cad0bd136eb1bb2bd46502b6d66de50b2e174b685,0x15cf43f5faf42c301e2dc21646c145c1478f15dddc859,0x57a5e8859c15b782b6ddddddf05c15dddddc51e28f7,0x177777f24b024da84a0ff29b6b7a126dc3dad376beb6b7e6262737,0x1777555529ddff3c13c13f3c8c009181e460048c07777,0x17777f2304269c79ace12307e808256827d135c1d56e82b9e8,0xbbbbbd0a183cade046f9827cc11dddfd5ea77,0xbbbbcc4e6a777777376cddc3774ddec0404c23008c023008c07777,0x12304bd830f08c1c0404c23008c023008c077772304ddf37808c1c0404c04047777,0x1c04c0477777723008c023008c07777778ec1bc31d8888,0x609b68284223fffe739cddddf7bdeddde288f8,0x622885d1a8885cf43bbbbd1034722206888,0x1f888f8889c444dddddddde2237111bf,0x1fffff777777ffff777777def7b77777,0x5e0de2378e3c8202083e6461118537777d97b261eee3e3e27137,0xbbbc6e37f32083e64103bbbbbfabf6eeeeefb,0x5be7b777777d1373a29bb5596b35ad69dddf45ed688c3c,0x6b2acb0de4d68de57777230cd3935a08c3cd1049a20988267777cacb2b27,0x175ceb9c8c3d1bcda77777752f4d8ac066cc6c6c6c6c777,0x2fc209f9ce738413f3bce73bc379f14ac52f14d8eeefc,0x2413f39ce70827e4739c8e1bd18bc06c6c067777e6739c,0x1e701b94739ca380ceeeeefc209f9ce738413f17739c,0x2bb9a777777777a1c67a1c677724b49ba2844a6fc0606c,0x1230c8c423108c3777737a79c37ab0181b08c323108c4230ddddcdebe70decc06,0x20d80c0ceeef9ce033bbbbb9187ce1188ee33b8d7c,0x6d50a5294a8ba2c6b1ae892e92a46f6ca5292e5ca,0xba8dee5294f635d17458d777776abbbbbbbb,0x3777777776a5294a54a529294a55dddca4a,0x194a4a5295777777291bdf294aeeeeecdf0bbb8,0x7b06f8c7622209bb888ffff9ce7323157a23157adf39b8,0x3111440d034510ba35110ba1e0df2888781a28,0x18a20688f888889c444419cb11111c888ff,0x7fffffffff9cf9ccdf39ce7be737be1be9cdec3d,0x2a37d42a5779ce7d0a50c36c6fdd015ca568df60ea6a,0x15cb82ea37dc2a53ec6e51ca3c6f093781f57a95f313,0x227321c1a21c1adf39bfdfabf6aff088fa83e1339bd41,0x7f9ce737f357cd5eaf57f39b9899bf131113df39b,0xef86fcf36a]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_27 : List (List Nat) := maskRows q31W [1,2,3,0,4,8] [3391,205375055,6700447,4287,7487,9343,6079,3583,9407,7551,3135,1087]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_27 : LevelN true q31T 8 q31d8_27 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x193521390f96480cb243e43d8c632483cb07920f37bf2b2,0x478f32a332989e098f1e26c6318266f98f316879914266fc666660f,0xd6583eb26318cc6318c6318c630dfa63198e3cdcec711,0x137ed8c63079bf83f43cdfd1fa6332dab55835e318c6581,0x6f2ef9cbbe1be17cbe603294654e318c66535670df4,0xf39ce70df9e739c630198c666660c30dca39ce51c,0xf18c37e98c6318c6318c6318c671f9ce71f86ff70dff,0x230c37287a39ce51ce3abaa38014a57550a5294a8,0xe50a1943650a5cad2b4a5dce714a186e51cca306,0xa94a5629582222222380487ac5738ac5294ac5294a,0x38a562b9c562958a5662b31599ce62b044dfb11,0x44715ce2b386ff70dffe714a44444443804e024444380ce04,0xa2221c0a703222265648e8b91723a2691892444,0xb1109bd444442c3911110b8444444d1c0e8888892,0xa22118c3c7918cb5552dad6b5a38225294961e4632dad6b5a,0x138265294911252382a5294a5294a49a4d269349a,0xa69134703a26b5ad692492131e3c4eb1509d634705eb5a,0x1d68e0cd6b5ad1c1b25e09cab03c8c71fad6b5a383b59ad6b5a,0x2707c87af24888888925e1c215891c22889296b529499a,0x1d68e12931111110e134443851110e15444c44204881244,0x3a462491118888888888888888889a44,0xa2098f1e26b5426b6b5ad68e1694a52587918eb6b5ad68e17,0x6529491125238625294a5294a5ad6b45386b5a27035a,0x1d66b5a2c475ad3e9722e474449335ad17bd262689be,0x29ad268b0f4d69345c2a6b489ad2269245eda6a44640f,0x8f2322b155558d1c33ad6b5222e48b99560791903f5ad6b470d48791732,0x5112445c9c375891c39296b529692b070ee9265386aad4f427a,0x33d563558d68e0bd68e19d55a6fd6b53c99c3d332aa7937ac2e,0x19aeac3d60e1f20866c6f388266b4b7b273317e66564e74cce799a1558d1c43a,0x3ad560e1f9b7cdbe6273ac4f47116ab0711cc4e6df39cdbe99c49586f,0x9c4adfa389ab0713eb5ad6b5ad6b5ad6b5ad6b5ad6b49a,0xeb49ad6b5ad098f1e262640f099193a38875ad6b5a2087426bc13,0x224231c7918e3f5ad6b47146b35ad6b4714918e3d783f440f6b440e6881c,0x2245e1c54bc121c57ad6b424d6b5ad335ad1c59a66935ad1c5ba,0x75ad21c5dad1037ad68e2fd6b59ad103c40f6b5ad3347186b5a,0x59ad6b5ad6b5ad6b5ad6b5ad6b5ad6b539ce73,0x34e64656b5ad68e31d4dbe6df31f31fad6b5a38ca63e63f53,0x1d37af0e335e379c69ad6b471aeb495838dab04e06935ad56304ce3738e0e39,0xd60c621338eb2b2ac3d6175617561eb070f9037586099c775835084d9aab427a,0x89e88cbd563558d1c11ad1c2dad55a1d44c4cc601332b44eb14cce813342eb158,0x1387f5ad1c63a13a6263ad604c8cbac563471e6ab071e91962646589d608212086b14ce3e,0x6b03a9c7f581d7558d0ebad6b5ad6b5ad6b5ad6b5ad6b5a,0x1d6935ad26b5ad6b59590f1e657665313cd1c45ad6b5a,0x271e68e40d6b5ad1c8226bc132253333359ad6b55968d99d104dac,0x8fc1fa20935a22f3445e62f0e42c2250e43d6b5a22535ad1c89ad699a,0x75a39174c]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_28 : List (List Nat) := maskRows q31W [1,2,3,0,4,5,8,6] [4959,4895,223,207,3919,53343,32351,10175,10047,12735,12607,7103,6975,11967]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_28 : LevelN true q31T 8 q31d8_28 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0xe9079c8c3cb11d20f32a84ce471e631099c91ad6b1eb0b87aec7ccc,0x11ec231ce491e6fe918ecd2f5a13d0fd66ab1acd1c13a383b470be8e1ad01,0x3a230f078fcca627958388f471468e32ac1c7a274c4c8c3cc37332b2ccc,0x1d565a366759ac1f83eb0413104d94ce4ac230ce4bac1187a3932b0726e88c33938e4f,0x13940e513948e533950e55ac8d99209308265c4132ec230ce56395c8c324b89c1284ca74cacab2cc2e18baf,0x1c230cbdc30fc8c3cacab2cc33a4d0cc230cd3e35b48c3cc37372b2ccacb2b2c3960e59,0x708c3396a554a9c80cb1dcb8777792f2445cb18c2f7586203192,0x28bc2e264845c9cb794e9e3b99d4eef4d78bca6c630d3f61adcc653,0x13971786762f0d07a672ebbbbe2f0d9aca672c318c37e998c6662f0dcec,0xe5339798c6318c63b18c6318c631841530e5f6318b98c,0x58b98c631c92f2708a1429d70b122ceb1dcb887773828e103860e1b3980e613988e63c,0x1318ccafc7733adddce2438a8e3338f8e643994e66399ddddf0e42366f0e4a39670e68c,0x139a58c6318c20a882a6318c6318c6318c6318c76318c,0x191387229da4589cb1ddde4708c8e1cc3190cb0c77773894e2b38d0e3f77,0x5df0e4336730e4b39698c64b52d4b52d4b52d4a5a94b4c,0x1631924d6a49ad098f1e26274c4c8ccd1c4dad6b4c6319a,0x9cd5ad6b5a39ac8c71e4638fd6b5ad1c98c6319acd6b5ad1cd8c,0xb18c61054c6318c6318c6334c6318c633524ac1cdb58,0x25ef492b06b4d339bab06a15339beb194ce70ac1bfa466e318c5cc5cc6318c,0x59a64aa9539019119b2ac4ab1296a52d318c6119b4e9919b58,0x34e9d62b0713eb471ad618c632b14c8cdac56347226ab0726b18c6318c,0x1630e5f6318c6334c63397b6c3aef78d875fe31b24738ca4c,0x1638c33d8c371df8ef630d77daac0dcaeabbb,0x37cbbe5ddf397777ce5d5ce5445ccaf9cb233b9c,0x8122e657ce5cb9c95df2eeeeef97cbaa1b0e72a89c8,0xb64119d4361ce604b176ca24ba473a48e7594a525cbafb6358d7d,0xd8d65e1bbdbdd8d764e25dddd9629777772bbbb,0xd97177777777777646734d119d294a4467d55119f77772,0x191b5d29488cf02467119f7777291cb7294aeeeeec8d0bbbb,0x355eeadef9cd90a3ce55ce6d5bc637ed8e30cfb186,0x3c77e3bec61b7c6e15b6fdd3def9ce739cdf39c8,0x1e46d4adf39bfe7154dbf7ce6e7ce37ef9cdf37b,0x79ce4760e768ec444138b111ffff39ce6428d442891a3b,0x79cdc444511f111442e8d4442e8781a0687,0xc0d10ef0f103447c44444e22220cee8888,0x311c8888fffffffffffe73e733972739ef9c,0x1def8469737bba8ebbbe7329d339de9d3c066535e1cf0bc1d58c7,0x8c33b7030dc77e3bb7030dbe4554db8e71b81db9caa9d3,0x2bc5e53a6dc739ce738dc6f9ce739ca63ab71ce370ae729d3,0x11d5b8e71b86fe70756e39c6e38dc6f9ce07b51cf21272076ef39c,0x4345339e8e7b39f02633a8e7da280aea51cfda39fc3a6f1d572e0bb7036c6,0x3b7d8dc349ddf8fb6e06d849c60eca785343b29bc751d9bc76a876,0x91a7be737b098cbb32c83b08ebb1d43b099dfb34343b6e39ce1adfc,0x1da844daf5378eaaa6a234f7ce6dbc753975bc751d77ce6f7c23539b,0x5b8b059d7f7b05d3df38c05af18e30ce0b186e3bf1df06,0x8d9ca0082c827e70827179c034c16413f38413ab9ca60b5e1b600b05d3,0x20bce739ce70179ce739ce53230c827e70827afce0fce70827,0xf08275739c]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_29 : List (List Nat) := maskRows q31W [1,2,3,5,0,6] [2140639,7167,6783,13439,2559,3199,6399,7999,1791,7103,3007,12376799]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_29 : LevelN true q31T 8 q31d8_29 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0xd7e8a740572c5c5eaa2b4e81ae633aa39ce575d5f55f55d76500b,0x4650d942a8e033bf1f3285342ab2b962b5f01ab8a2d7,0x7008b8ae7158a3199580ca1eaaf94d58ae71595c188c3,0x4db1c06ae0d986e9603666739cce2b079cbd5c8c3c5738ac,0x3c06e28827bbbbbb3a0aeece83bbb3a12eef2d972bb,0x1b65bd8d635bdd91a1764e4ddddd9631777772bb,0xddd971977777cbbbb235442212356529496aaa5aae72a,0x1948db294a4b012355623579c03291cc1294a5ce4aeeeeab,0x6ab0360bb95caeabaceef977ce708d0e02c422105c978bc,0x32aceaaab3e739ce1d0bce739c3a1a4bc36cc1725ec16041759f39c,0x79cce739ce1d0f25e1cc325ed79ce739c6739c6717bbbb,0x1bbbbbbbbbbbbbb3a20e89bbbb3a28e8bbbbb3a30e8dbb,0xdde035b2ee47475dddb1976616985d77cbbbbbbb,0xdddddddddddddddf016211082e529496aaa5b9c,0x3ce4a46da4a5258082d6e739c948e6294a5ce739777c,0x79ca8a796c3a3ea2739b0e90233b1b0e910258e366498d874911a0749b611a1223418c,0x2467bb60d635bddddd44e55942d55812c66cb3c233ae4468591a12b,0x1a8b8db2ec08cfbbe72ef846708442467488b922e64467d55119f57395488b9,0x9b6a45cc88d0233c0919c467919dce0191172731c88d022e65ce365ddeeea3a52a,0x1bd94f3ba89cbab653da843529bc8d22349bc8d1aaa2346ae72ae739bc,0x151d2bb32cd59b63791a5b2349bd9b7a636c62345e99d2c46a6d46346ccb5,0x55b6f234b646937ee999e1b34388d1e1d2fce7299d2ca1136d94de4692a9a88d1,0x2ae729b791a47323791a4468b7f38bdef7b6ca9b29b6372d80b6c6c6c6c6c,0xd4d94bf39ce72f9ce5f0e9805d3a60b6c5e2f1b297a74e97e1d2fc,0x3ce739c23538d8bc36dc16d8bd82e982e97e739ce6739ce70e996c,0x2bc3995b17b5e739ce719ce719c5ef80ae70d43e1a89ce7397c,0xf0e9a3a6f9ce72ce9ce708d2e739c3a74e9ee739cc06e339c5ece9f,0xf39ce319ce1abe6b0739cdd4d9b5372d8a6c6c6c6c6ca9b04bc,0x79ce6d5b56dbf6d9ba7b12f39ce70ea0e29786dc29b17b553,0x5425e739c6c5e1cccd8bdaf39ce739be1d77751d4275d939d55f39c,0x1235f299d447519d494cc6c235cea5c065ed846a1d4c46a1d4e46a11a8bd91a8c611a6f4c66e06,0x91a6f4ce96234a9d44e6554ca7c235c43511aebd91a846a2f6469d5511a75739511af4cc69,0x34ccb6235d7b23508d423508d45ec8d3a6678d3343c8d3a674b739c3a838bd91a86dc91a8bd91a8469d3,0x91ae46991afce535ec8d4399d7b23508d35ef9c5edb86e1b86c10b653c066cc6c6c6c,0x16cc02d99ce739cbe7397c3aa30181818cb7c6c5e2f1b329d3,0xe739ce70ea9e739ce1d558bc06c6c5ef333399ce739c,0x1e0373178734362f79ce739c6739c6717be104bce1bfdc37ff9c,0x7875fd82ceab3afcb1c05dd332cc167565331b016756f39c5ed80b23608d8236016cc7,0x4163104e363e66531081a780c58d036032f646c11b0bde01038079c,0x207018c6a06c065ec8d823617bca74f29f394f018188d836eb0197b06cc,0x4dd3c06ccce7399cc2360e695ec8d8c5ef9c5ec827209c827777bbb,0x1bbbbbbbbb777777bbbbbb5a2a274563abaa8c,0x34012c7963abf2892e94a5292e719fafd71ac6bbbbb,0x23634d64a5293bbbddddca46dfca527777bbb,0x1b777777bbbb777777]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8_30 : List (List Nat) := maskRows q31W [1,2,3,0,4,5] [10879,17151,13503,8159]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l8_30 : LevelN true q31T 8 q31d8_30 := levelStep_fast (nl := 1435) (nx := q31x7) (hExpand q31h8 10 11 1024 2048 [0x1d849cf0eca7e6d7424e887b51d618d36b1bc48da6f7777df39b,0x5ddf781d87361d85dddddf7ce739bca02636d3,0x13ac43437ae0ea95a0ae719ddddc6d8dce739b1b044dc0,0x71bc48eeefbe736eeeeefbe736eeeeef1d8,0x275947622209d0888ffff9ce737777df39b777,0x6288f888a21746a221738ceeeee340d1c88,0xc0d11111f1110eeeeef11c888ffffff,0x17777fe73ddddddf7ce6ddddddd4d0aacc,0x4b1dccccee163d9dccae28b5ddddd5ce2b3330cb9c,0x7230c6dc8cc50f55777775738a777cccccc7,0xbbbbbe739ce662eccd1b839acc5cb9c67a1e87,0x23651ce739943bbbbbab9c53bbbbbc89d3914ff2,0x12c82592d4b4eeeec6319863719758bdeb4bdbbbbb18c,0xb3346e0e97b3acddddd8c6318c5cc5cc6318c631d8c,0x2c]) q31cfg q31l7 q31n7 rfl (by decide +kernel)
def q31d8 := ((((q31d8_0 ++ (q31d8_1 ++ q31d8_2)) ++ ((q31d8_3 ++ q31d8_4) ++ (q31d8_5 ++ q31d8_6))) ++ (((q31d8_7 ++ q31d8_8) ++ (q31d8_9 ++ q31d8_10)) ++ ((q31d8_11 ++ q31d8_12) ++ (q31d8_13 ++ q31d8_14)))) ++ ((((q31d8_15 ++ q31d8_16) ++ (q31d8_17 ++ q31d8_18)) ++ ((q31d8_19 ++ q31d8_20) ++ (q31d8_21 ++ q31d8_22))) ++ (((q31d8_23 ++ q31d8_24) ++ (q31d8_25 ++ q31d8_26)) ++ ((q31d8_27 ++ q31d8_28) ++ (q31d8_29 ++ q31d8_30)))))
theorem q31l8 : LevelN true q31T 8 q31d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append q31l8_0 (LevelN_append q31l8_1 q31l8_2)) (LevelN_append (LevelN_append q31l8_3 q31l8_4) (LevelN_append q31l8_5 q31l8_6))) (LevelN_append (LevelN_append (LevelN_append q31l8_7 q31l8_8) (LevelN_append q31l8_9 q31l8_10)) (LevelN_append (LevelN_append q31l8_11 q31l8_12) (LevelN_append q31l8_13 q31l8_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append q31l8_15 q31l8_16) (LevelN_append q31l8_17 q31l8_18)) (LevelN_append (LevelN_append q31l8_19 q31l8_20) (LevelN_append q31l8_21 q31l8_22))) (LevelN_append (LevelN_append (LevelN_append q31l8_23 q31l8_24) (LevelN_append q31l8_25 q31l8_26)) (LevelN_append (LevelN_append q31l8_27 q31l8_28) (LevelN_append q31l8_29 q31l8_30)))))
def q31x8 := toC16 q31d8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31n8 : 433 = q31d8.length := by
  simp only [q31d8,List.length_append,q31d8_0,q31d8_1,q31d8_2,q31d8_3,q31d8_4,q31d8_5,q31d8_6,q31d8_7,q31d8_8,q31d8_9,q31d8_10,q31d8_11,q31d8_12,q31d8_13,q31d8_14,q31d8_15,q31d8_16,q31d8_17,q31d8_18,q31d8_19,q31d8_20,q31d8_21,q31d8_22,q31d8_23,q31d8_24,q31d8_25,q31d8_26,q31d8_27,q31d8_28,q31d8_29,q31d8_30,wireMaskSize,wireBankSize] <;> rfl
def q31h9 : Array Nat := #[399,21015,4763,99101,54047,29223,90671,25023,12751,148432,58321,66514,123859,37717,33623,8799,4194687]
def q31d9_0 : List (List Nat) := maskRows q31W [1,2,3,5,0,4] [3647,831,1663,959,703,2815,6143,1343,3263,2623,2303,2879]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l9_0 : LevelN true q31T 9 q31d9_0 := levelStep_fast (nl := 433) (nx := q31x8) (hExpand q31h9 7 10 128 1024 [0x64926024134664821a1490d24d1a923,0x65c4925c9a3724924924924924,0xcaeaaea2222af472bd1d444422d1e222ab47ead20444,0xa1169091111112269122249a372691e92691e026924d25d26,0x6693e05428534a2694c48924c0ad2ad2bd2cd2dc0a2c0bc0bc0bc0b2,0xe97697e98698e99699a269a69aa26050d36d37d38d39c0a046c0bc0bc0bc0b2369d3,0xe9de9e69ee9f69fb4bd40d41d42d434b2c0bd44c0b2c0bc0ad45c0ad464d47c0a42c0b,0xea41605e0596059226a4ea56a5a6a64924c0b824d4dd4e924,0x408690b53e490c6926a8491cb8924b,0x324926a8c9aa524924924924c0cd53d54c0c2,0x1222d55d56d57d58444422d59222c0cd5ac0cd5b444422d5c22,0x12222244d5d444d23d24c0b92562ad5eaf57ea046c04d60c04,0x7586bc042c0431ab7ac5ac75eb26b2b4b3f59abd674b9348f4924d51,0x66b44aa1429ad335aa244aead6baf5b2a2c04c04af010abd6d,0x3add5eb7eb8221f5a216026b8d4580956b955ae6946a42c04d742c04c04,0x4b0109135d75db5dd35e2692e934d52d6800080002142,0xcd79d7a9af7af91220006be8d7ed7fd80d37d81d5fd82d832c0fc0f2d84d85,0x1d86d874d88d8940200303f6280000d8b0000004,0x123607e07e07e0791b631ec6ec76c7ec86c8b4bd92d93d94d954b2c0fd962c0fc0f,0x2581e489b2fb31b329b3400926cdc93670410d0a4,0x30d24d9d92397124972693c900100,0x44924924d9e9240002222d9fda0da1da2444,0x50000000000022da3222222244da444,0xa49249369769a49369f6a20936a76aa490086,0x3216d5c9218d2397226d64925dc924,0x335e64924923924924a5b5bb5d488889b,0x16d11108b6bc889b6d1111b6db2222,0x2db6dcd289ad335ea608c2852391b6dc4,0x3130476c36c7044b04b0489ed96d9bdb4db5db6d3cdb7d64db8db94dbadbb42c12dbcc12,0x12c127b7b822f0446df6c76088dbfdc04dc1c1147825b845824c8d82582446,0x3825824582449247b87b88d37152f71b71f7237252e4924dca,0x1926e5c137324821a1490d26094b8924,0x3724924924924923924c13dcddcec1322,0x489ee7ee83444422dd12227ba5826d111196e9913,0x48889a6ea3446f049b7baadbdd661eebb6c3,0x266f053761b6cc6923b6f767769b6eee694cd6a,0xcd7bd7c9b3d4a14291b91c4894b76f7729160a60a13,0x2db4ddddde42c14ddfa45828db69bc1491b6db2c142,0x28db6dc48912242851225dddcbb,0x1bbbc15de1de2c152555de3de4de5de6bbbb444d414d674455de7,0x55570577a30577a6eeed026c9a04455dea555bbbb5,0x132aa9956ef7aeeed1a6e3a344bb977724,0x19bd9bdb249bddbdf049be1be324804348bbe524,0x30c6926f9c91dcb924924924924,0xdddcbbbc17df4df5c175555df6df7df8df9bbbb55dfa555c17,0x1dfbc17dfcbbbb55dfd555bbbbbbdfebbb]) q31cfg q31l8 q31n8 rfl (by decide +kernel)
def q31d9_1 : List (List Nat) := maskRows q31W [1,2,3,0,4,5] [1151,767,3327,895,1407,1471,2431,1855,543,1215,3711,3391,607]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l9_1 : LevelN true q31T 9 q31d9_1 := levelStep_fast (nl := 433) (nx := q31x8) (hExpand q31h9 7 10 128 1024 [0x1ab4ab4af54ead6b000aa6ffe9bf004ab804ec19c193b6b76c373776e8ef0efa51,0x1000e02000151d51d5701f0255c0bc0d551aa881c0400,0x400000001518ec19ab064e354f81f822ae09e0a755d1,0xf05d5c1946cec19e0d3b067064ec193a8d1e0ee0fe10a3c235ce12e13af57f8520,0x401c042b31d8355e0d1c6adf0af0b57c2fc30ebb3f866be1a3eeb,0xe96696eaa57ad806be800ec1ac1a3b6bb6c773b770fde2df53c01c0400,0xd6756757c37c395f0ef0f567d6780306b87c0000e20000,0x2388400760d7111d8358347e0d1c79fc47c49c4a7f1338f89dc6eb,0x3a5daab5d5b09b3f51d837836736d9fbc7bec7b7838c3e286d8,0x599bc1be296db319b6edbe2ae2b6dbbbaeae03,0xd7c3755675673e2c6db759f59f51dc5b51d836db7551,0x1a8f6db6cfc1b38f6db6f4734bf4c355b5b75bb0776176830769d3,0x34e9bdb2dcf7c5d38bf4f38c2718f1960fef26fbe0fe0ee0ef0270e60ee0ed3a74e9be2c,0x2f8cf8d1b6de0ff1af1b60fd3a7c6f4e9d37c7183af07471cf0460e8e3ae3b,0x383bc7983b83ee9f1ed3a6e99a9d3a66a74e9d3a74f8cf0738d1f1f71fbc1f,0x1e40c1fbe41e42e43e44c1fbae722f2357ac9c8f1b758ab922be17a8566,0x13b072bc1c38dc67c694ebb3f926be4a3eebd31d32d57af5bead86da1a8ec1cc1c,0x139ed9ee833f7977e0faf082aaeac20aceace6f8cf8d1f25bacfacf,0xd4772654760e3e4da9d546a3de0e7271d838cfc1c38f7c9fca0cfe51,0x2e3e526dc6e9b0df29f2a36d80ccde10f2ab,0xb6cc66dbb6f95b95db6eef4774cf5635c296c3ed152c21c21,0x1c21c216dbc22de6df9c22a5c0bc0dc3bc3d4b087087087085b6df25bc22e58e59,0x38454b08796a9610e10b6dd2e5ba5844db6de10e10e10e10b6db,0x5a69a21e9b10945555536e93776eeed2611ea0a43f970f,0x689f455554fe353f962eeef976eeeed579795568f2fd1,0x1e60bbbb3c611f05e1183f98557989556eeed4caaa65,0x15bbe63bbb3de11f21611b3f992ef9752732f3357ace92eeeb,0x22ae67af86aa0a65e685e69555531ab7cd5cd75f257363be5db,0x534d52b4d894a9555536ed377aeeeebaaba95556be36,0x6be59bbbe5dbbb55e6d555ab9baae6fbbbb55e70555b,0xdddddf38ddde8f6a26aceb881b1400e72e73e74e75dafdbcdd1ddf5de7dfa,0x5400387c73b73bf3c73cf16f1bf2672d2f2f736a98c6000000,0xf3d73df3e73ef3f73faf40740aaf41741f422f42e8fea2ead6b901b1600a142850,0xbdbddd274a7436c7743ca5d1184bbd1bf784a001c402850a141f1c726b,0x1a5d13d15c11d17c2f4ba3309797f9bb09400000000180c0,0x203a1d1b4283a46a143a3b9f281a81a950a142850003e8fe90,0x5e12f48d2be92e93a5d2984b6e3e956dc6dbe96e976dbe98,0xf4c86199bc26e9a6db31800edbe9be9c6dbb,0xde906a36adeb980061361361361336de13ef4efe6138006136136136133,0x5b784fcc1cdf84e0000001800001b6db,0x384d84d84d84cdb6da6a3a5100055554dc14de0bbbb,0x29308f64d251e9d000e210aaab478f28f2dddddd1e9ec23e0b,0x3847c3547a7c000000000002c0b55ea0555,0xdddda99554cab77d4377745e11f49e11ba3d4400d21,0x1d48d5cd74c28d96da3c287b85ba6fa8fa93a97a9977ab7f570a383788b0a1f1ef273ea7ea8ea9,0x1eaa5e62e7057d1b850f0a3aaf9f30a3ab3ab57a830a14c632f57757b5eb05eb1,0x1eb25]) q31cfg q31l8 q31n8 rfl (by decide +kernel)
def q31d9_2 : List (List Nat) := maskRows q31W [1,2,3,5,0,4] [511,479,5695,991]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l9_2 : LevelN true q31T 9 q31d9_2 := levelStep_fast (nl := 433) (nx := q31x8) (hExpand q31h9 7 10 128 1024 [0x14d494d754d974c2955557b868eeef7aef7faed2611ee3a4,0x7acfad30a783b88f0a55555f1f727bbbbe63be71bbeb5eb6c23e42c23e4aeb7eb8,0x155e825557d1f852eeefa86f0a6ef0a4611f49e118eb9eba55eae5,0x2ab776b6b76a655532addddbbbbbbbb,0x376f48b52b5775db0a76636930a570ab0a95ee26ea3ebbebcebdebec29e0fe24c295c2ac2a,0xabe3fe507d7fd81d83d84b855d07854b854fa430a5e14f61e14f622e15757ae1535,0x1c2a5c2abbb71f62b6e36fb19b7d8ec3ec86d8,0x1532b5ec9555531aeeedde1526a5a6bba6cca52555,0x55b6eeeee9708712d255556dbbbbb55e8455,0x55b6eeeed55aaadddddddbbbbbbbb,0xdddddddddddddde1526a626bc26cd2615aaaabdc54,0xbc2be11e26c2b55557c81ca2d57a15555f48e15b55eb0555]) q31cfg q31l8 q31n8 rfl (by decide +kernel)
def q31d9 := (q31d9_0 ++ (q31d9_1 ++ q31d9_2))
theorem q31l9 : LevelN true q31T 9 q31d9 := (LevelN_append q31l9_0 (LevelN_append q31l9_1 q31l9_2))
def q31x9 := toC16 q31d9
theorem q31n9 : 29 = q31d9.length := rfl
def q31h10 : Array Nat := #[262167,57,143946,1099,559]
def q31d10 : List (List Nat) := [[w0,w2,w3,w5,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l10 : LevelN true q31T 10 q31d10 := levelStep_fast (nl := 29) (nx := q31x9) (hExpand q31h10 4 9 16 512 [0x691a46d1c88ea3d3fd1f4812148ad23492e24a934ff49d28,0x5294aad2b4b2fd2dfe25d12f8984bf4c7fff,0x1b4c9334d2d35]) q31cfg q31l9 q31n9 rfl (by decide +kernel)
theorem q31L : LowN true q31R q31T 11 := lowSearch q31B q31l10 (by decide +kernel)

def T_raw : Nat := 16927619174462259201
def wit : Circuit := ⟨[⟨.not, [5]⟩,⟨.and, [2,1]⟩,⟨.or, [7,0]⟩,⟨.or, [3,2]⟩,⟨.or, [9,8]⟩,⟨.and, [10,6]⟩,⟨.or, [1,11]⟩,⟨.or, [4,12]⟩,⟨.not, [13]⟩,⟨.and, [5,9]⟩,⟨.or, [4,15]⟩,⟨.and, [16,8]⟩,⟨.or, [17,14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := T_raw) (Tp := q31T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 33) (p3 := 35) (by decide +kernel) (by decide +kernel) q31B (by change LowN true q31R q31T 11; exact q31L) h hlt
end PEqualNP.Outside.V_meta_128079__k13

theorem PEqualNP.Outside.V_meta_128079__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927619174462259201 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927619174462259201 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128079__k13.upper, PEqualNP.Outside.V_meta_128079__k13.lower⟩
