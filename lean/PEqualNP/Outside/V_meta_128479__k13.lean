import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128479__k13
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

def orientTable : Array Nat := #[4993365,3989505,3985410,12116325,1397955,1317774,3981315,5050370,5054465,2896205,4989269,4988945,3989521,1888258,1465230,4989205,12116289,7922005,8183825,1892353,1364675,4988929,5792085,8184085,3981314,4988949,3985411,13381973,13513045,4993357,3990805,3989797,3944460,3989541,1839362,3991553,4993361,12115969,3989861,12107778,7123285,8183809,7118849,4993301,3990545,1316035,4993032,5021973,1892385,1381571,10227714,4993356,1316230,12238850,3985666,3969026,1581377,1315202,1359881,3989841,1839106,3990549,1318814,1843457,1315214,5021697,1317250,1630209,7151625,5054797,4985173,3936258,3981313,7180290,3990801,1843201,1396738,1059726,1363970,3989525,12116301,5185537,4985090,12115970,1398670,7156045,7118865,5054473,3991809,7147522,3987458,4993045,1904642,4993422,1581125,1855490,794885,2891785,8250645,8250385,5055765,5021713,5083138,4993026,7122946,5836802,5055889,5186965,5188629,1325966,3989507,3983363,4988931,5840897,3986834,12378113,7135249,3973121,10231809,1581389,5124437,5054785,12378369,5054796,1396739,9969997,12116309,2892109,1859585,1397954,5055509,13377877,5185893,3989537,3991589,4985155,5055438,8183829,1845249,7118869,6037525,1582275,5051341,12333068,1361091,1850254,3989845,7913474,1316750,1335299,1859593,1363971,7181330,7184385,7114754,3989827,5050626,1986562,3989781,4991009,8175619,7110659,12107810,1363985,3983361,4985169,7086357,13377813,8185873,5050754,1843477,1364366,4984834,1396744,3936270,1397987,5187585,1847637,5017602,3991829,12091713,8306690,4001794,1581397,9969996,10227970,1365187,5021717,5218305,1315779,1317762,5054821,12116305,2920450,1892369,2940929,1335297,1335817,2924547,2920451,2920774,1847308,13575573,5054477,12357634,3986434,7086081,3985418,1314818,1576962,7119125,5088533,1843587,1582027,1360141,5050371,8175618,5056513,3987459,1839427,7090517,12374018,3987491,5057422,12107777,12369923,5186581,1325964,9965570,9969665,1362830,3944834,12067084,1317262,1314837,1366402,1632642,1366926,5050690,4984835,1584012,3987842]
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
  #[0x4d8831482085,0x4384d57264a91007,0x61a3365c98f1a287,0x42c241c0b4b3b2b188,0x51d14f4b4947454308,0x69e7e564e3e160d308,0x41a0ae772b8dc4e16a89,0x5328f46a25065d248609,0x616cf65b0d56a34fa689,0x74f9fc5d36531f8ec689,0x51125c8707415003cef28a,0x59d66d995f55d4dd1d458a,0x6598ee1f8760977ddd678a,0x72bc9f25c7f15a7e9da48a,0x797e3f8bd774dcff37cb0a,0x43083d05a0ac147def7de70b,0x48a8eb1662ac538a10fa1a8b,0x4b696527a4d49892d252498b,0x4d79ad356694d19832fa5c0b,0x551aa145a8acf79e337a6d0b,0x592aeb596af55dab955eab0b,0x69ed379c70d5dfbbd756cf0b,0x71fe3dc536feded95afb570b,0x7d7f3fe6bcb792f15d7baa8b,0x414413412c10c003ffbef3ed8c,0x451c41433c32c31c30420c170c,0x475473c72c714574554534528c,0x4a0c97496493492c82477c770c,0x4bacb8cb6cb64b5cb44b0ca28c,0x4e0cd74d3cd2cd24d14c24c10c,0x555d175164f74f6cf2cf1ce18c,0x5d7dd55d35c5592577d775570c],
  #[0x65b63ae3861c5f3de5ddd5da0c,0x6b8eb869f67d67be7965f65d0c,0x4005d7cebb71f38e9bfedbe6be8d,0x403601900b80540260110038010d,0x40b204301a80cc06202b0128088d,0x411a08904081cc0e206b0328188d,0x419a0c906082bc14e0a10488238d,0x429a12f093843c21a10b0848400d,0x44321c90d7869c31a18b0c08538d,0x453229714a8a3450626b12588a8d,0x45962c71618af45562a314e8a68d,0x470a34b1958c9464631d1828ba8d,0x47763ab1d28e8c73a3991ca8e18d,0x491e48b24090dc84e3eb1e58f18d,0x4c1e5dd2ae94dca4e4dd2539278d,0x4e3e6dd35f9adcd3e68f32e9878d,0x4faa7bd3da9e94f3a75f3a69ca0d,0x5066825411a0150067f93ed9f60d,0x525290d480a30514e881432a0d0d,0x53569a34c2a60d29e9494a0a4b0d,0x5512a81535a88d3aa9c54e1a6c0d,0x573ab8d5b2ac9560aacf547aa30d,0x5cbadd56e2b655b22beb5e5aea8d,0x6006ff97ecbe75f2eedd75eba98d,0x62cf127880c39e14f065831c010d,0x664b31d982cb3e59b289935c7b8d,0x694f48fa3bcf2e73b36b9b2cd28d,0x6f7b79db9cdc76dfb6ddb45d598d,0x7633a8fd45ea07387985c86e200d,0x4002ff63f1cfbf3e9ef743baaec70e,0x418f06141270434101022c0810010e,0x42ab0a6c2990a0c203069c19f0658e],
  #[0x438d0e1c32d0c7430f0c1c3050b28e,0x4587149c517125c42110043cb0e70e,0x470f1c3469f1a2c65d18245b71678e,0x4881208c8051e747971e1c75d1c78e,0x4a2b26949872614927229c8a12228e,0x4d272eacb2b2c34aa92a84a8b2a20e,0x514143050033e74f3f37d4db53658e,0x571d5c6565d4f2d2c94a2d24b4798e,0x5a6b67d59e5671d96764dd92761a8e,0x6005800df3d77d5dd77755d276ba0e,0x6197863e14d849e10d840608b8200e,0x629b8a26283892e22b882e1a78678e,0x63878e1632d8c7630f8c162cb8aa8e,0x65b7967e537945e413900639d8e30e,0x671f9c5e70f9c3668b997661b9828e,0x6825a08e79d9e6e7979e1e77d9d70e,0x69b5a696987a616927a28688ba0a8e,0x6aafaaa6aa1aa2ea2ba88e9f5a790e,0x6db5b69ed97b49ebabae76b25ac30e,0x6f7dbd76f3fbcb6f1dbc36e7db7d0e,0x724bc8af1e7c307043c00efbdbe70e,0x769fd97761fd577305cb2728bc960e,0x7937e49f8a7e1af759dc77719db70e,0x7bebeba7a6be9679e5e71f967e580e,0x40017f3cfe71f973efa7dd6fba9f498f,0x408481010182022c0408023000e0010f,0x40d3819f032e063c0c58181024e0438f,0x418282cb05560a0c125822b04320738f,0x41c6838b070e0e1418e830f06120c18f,0x428f8497090210041e583ab073a0e68f,0x434f868f0cba187c2db85930b0e14d8f,0x43ce879b0f321e5c3c3875d0e7e1c78f],
  #[0x44938921114e2284440882b104a2088f,0x45158a25136a26944d18987130a2598f,0x45d58b2b164a2aa45508a8b15122a00f,0x46d38da51b46365c69b8d27196e3298f,0x482190031f7a3e7475f8e9f1bea36d0f,0x4960928b25124964925910121824200f,0x4b2e957727964f1c9c3931d260a4b20f,0x4cd29967324e639cc3298232e3a5b70f,0x4d749ae1359269accfa99e5338e6710f,0x4efa9df13bca775ceea9db537d66c90f,0x5086a10141168205011a005400679f0f,0x5115a223434e867d0c5a183429a8498f,0x51c3a30f45968aad14da28f45068928f,0x528fa517492290051d5a39d47368e30f,0x5347a68b4c3e986d2dba59f4b2a9570f,0x53cca78d4f0e9d7539fa71f4e1e9a78f,0x545ba8a75142a205415a8234f3a9e68f,0x54d1a995530ea6154b3a92d524ea480f,0x5550aa8b5512a8ad4f2a9b55366a690f,0x5653ac37577aaead595aaaf555aaaa0f,0x579baebf5c7ab6d56d9ad955a4eb2d8f,0x5825b0436006bef57ceaf7d5edabcf8f,0x5940b2596496c8ad901b14d6182c200f,0x59cdb3876696cb3d964b2c16516ca20f,0x5b4fb65d6c9ad87daaeb3eb67b6cf28f,0x5c53b86b70c6dd6dbacb74b6e3adb70f,0x5cfab9eb73cae71dce2b967724ee398f,0x5f2ebdf57baef4dddfdbbeb75d2e9a8f,0x6003c0058006fde5fbabf6b7dfef9f0f,0x6045c08180970116021c02b80470048f,0x60c0c141824f043e086c10982030300f,0x6106c2058403069e0cfc197831f0628f],
  #[0x6165c2ab85370a0e125c22b84470868f,0x61c3c38587070c9618ec309860f0c10f,0x624fc4978903117621bc3cb87570e68f,0x630fc60b8b6f167e2c3c5378a3f1370f,0x63cec79b8f331d7639fc71f8d3f1970f,0x645bc8a791432206415c82590472010f,0x64c3c9859253249e490c90d92032398f,0x6550ca8b95132a06515ca25934b2688f,0x665bcca799032eae595cb25955f2aa0f,0x66dacdb39b4f36966cbcd959a4f3398f,0x6801cfbd9f573e7679fcebf9d533a78f,0x68f3d141a2034306840d045a0874010f,0x6982d2cfa5934b06945d289a5034928f,0x6aaed3cba7874e0e9acd34ba68b4c90f,0x6c12d759aeab5c76b6ed69facbb5878f,0x6cc2d967b24f639ec60d8a7b1036190f,0x6d74dac9b4d767d6cf1d9c7b38b6690f,0x6eebddd5bb6b729edf5dbabb6cb6c90f,0x7001df75be7b7cd6f6ede7dbcbb77d0f,0x7080e0a7c13f8207025e02bc0478010f,0x70cbe18fc3038537093e117c21f8430f,0x714de299c507892f115e21bc41b8698f,0x71c3e383c6578c9718ee305c5978aa8f,0x724fe497c90390071d5e3a3c73b8e68f,0x730de5b7cb3f964f2c3e55dca4f9378f,0x739be71fce1f9a7f347e68bccbb9878f,0x7402e79dcf379e673c8e787cebb9cf8f,0x7473e8b7d14fa207435e82bd04ba088f,0x74cae987d30ba59f4a6e92dd24fa480f,0x7556ea8bd513aa07515e9b3d34ba688f,0x764bec37d757acaf592eb0dd5dfaab8f,0x76d9eda5db3bb617693ece7d96fb298f],
  #[0x779fef39de6fbc7775fee7ddc7bb6d0f,0x7822f043e00fc017801efbddf3bbdf0f,0x7944f281e497c5378a0f0c1e103c128f,0x79cdf383e697cc0f967f2c9e51fca28f,0x7b26f61feaefd577a2ef3ebe7c7cf28f,0x7b8ef719edbfdb77b67f69fed1fd970f,0x7c32f863efb7dde7badf759eeabdd28f,0x7cc2f967f2c3e49fc73f8c1f14fe1a8f,0x7dddfbabf4d7e7afcf2f9e3f38fe690f,0x7ffdff79fed7fcf7f3efe5dfbafefa8f,0x40204011400ac0094008c001c001400090,0x4062c0604049c043404240404023c02290,0x40aac0a6c0a0c086c073c069c067c06390,0x40e6c0e1c0e0c0c940c740c240c140b290,0x4127c125c120c117410dc10040f2c0ea90,0x4197418241804177c16dc167c157412d90,0x41e6c1e641e5c1e1c1d741c7c1c341a790,0x4239c229c2284220421942094208c1e710,0x428ac2694268c261c260c249c248424010,0x42c942c342c142abc2aa42a2c2a242a010,0x432dc329c320431f431742eac2e8c2cf10,0x440143e743e643cd43afc36d4365c36510,0x44a2c4964492c473c45044404430441110,0x45574537451744f2c4f0c4e1c4e0c4c110,0x4629c61945d645c745c445c145a7c59710,0x46c9469e469ac678c671c6484639c63010,0x47cd47cc479f475f46fac6f8c6e8c6d910,0x4822c820480ac801c8014800c7dd47cf10,0x4843484248404833c829c827c824c82390,0x488ac88348814869c867c863c853484990,0x48c748c1c8c148c0c8b2c8aac8a6c8a090,0x4925c920490dc90048f2c8e1c8e148e090],
  #[0x49a3c9a2c9974987c982c967c964c92790,0x49e6c9e649e1c9d749cfc9c7c9c349a790,0x4a4b4a49ca484a3bca29ca0c4a0949e710,0x4a7cca78ca6cca694a68ca61ca614a6090,0x4aeecaeacacf4ac94ac34aabcaa2ca8a90,0x4b6ccb614b4f4b2dcb29cb1f4b0dcb0810,0x4c00cbef4beecbe74bdf4bcfcbc74baf90,0x4ca3cca2cc92cc574c534c504c114c1090,0x4cf2ccf1cce1cce0ccd14cc14cb3ccb210,0x4da7cd9f4d974d934d77cd574d37cd1710,0x4de1cdd64dd54dd44dc74dc64dc44db790,0x4e714e68ce584e39ce29ce194e18cde690,0x4fcf4fcd4f9f4f574efacee8ce7ace7890,0x50115006500450014ffecfde4fdd4fd610,0x50865073d069d065d063d0435040502290,0x50e1d0c750c150b2d0aad0a6d0a0d08710,0x51575127d11f5117511051085102510010,0x51a7d1a2d182d1825177d16dd167d16190,0x5268d261d229d220d1e5d1e1d1d751c310,0x52cf52c952c752c152abd2a2d28e526d90,0x541453c753afd38a5369d365d32fd2ea90,0x54e0d4d154c154a2d4965492d479d44010,0x559755805557551754f2d4f1d4f0d4e190,0x56965678d671d60c55d655d155c755c410,0x580457dd57cf575f56fad6d956c9569e10,0x5863d853584b584358405833d822d82010,0x58aad8a6d8a658a0d873d869d867d86590,0x5902590058e1d8e158e0d8c758c158b290,0x596dd967d961d9575937d927d917591010,0x59d759c359c259a7d9a2d982d982598010,0x5a485a3bda29da0c59e6d9e5d9e1d9e090,0x5ac75ac35aabdaa2da6dda68da61da4b10],
  #[0x5c73dbdf5bcb5b69db085aeadacf5ac910,0x5ce1dce0dcd15cc15cb3dca2dc965c7990,0x5dc75dc45d975d805d575d105cf2dcf190,0x5efadee8dee0de78de68de39ddd65dd510,0x6086606de069e065e063e022e0045fcf10,0x60cb60c760b2e0aae0a8e0a6e0a0e09610,0x616de167e161e157614de12de10060cf10,0x6222e20c61d761cf61c7e1c361a2e18210,0x641463c76365e2cf62c362a2e261e26110,0x65c76510650064c764a2e49e6496647990,0x6849e829e822e8046775e69e6671e67090,0x68c168b2e8aae8a8e8a6e8a0e869e86590,0x69a2e982696de961e90068e1e8cb68c710,0x6a616a60ea1c6a0c69d769cf69c7e9c310,0x6b65eb61eb086b006acf6ac36aa2ea6190,0x6d006cc16ca2ec79ebdf6bdb6bcb6bc710,0x70aaf079f069efcf6e71edc76d576d1010,0x7365f2a2f261f1df71d7716df0c770b290,0x75c775c674a2f4967479f469f422f3df10,0x78b2f8aaf869f7cf77c77775f671f66190,0x7aa2fa71fa61f9df79d779a2f96df90010,0x7dc67d7dfca2fc79fc22fbdf7b9f7b6590,0x40eba02caff9e7fc73fbadf9c6fcc37dc711,0x465162f7d13ae88b2c3e7a171d094583df11,0x11f9e8dc711]]

private def spcycle : Array (Array Nat) := #[
  #[0x55923a2a3554898cd55222633352e884c854622528550c884c75431f12435087c48c22,0x5c7ace241718c0c8c5c62cb231706b40b35b22d733f6beb44cfdac2c92896aeb7097a2,0x5d12ed239730c30cbdcc2ff30172cc28a15caae4273726b2c94dc8ace249720b2c90a2,0x5eab293857a2ce8c9de72d02d5798bd0c4de5af7311784b3ca55dc2e4273748b2c92a2,0x672c2c2319c2fa0b8e6d3f42cd988fc48de5d3f12417b0b40b55eb2d32b17acb3ca522,0x67abf12459e0f989f6753f12499d30b4c7674bee2439d10ccc6e743f12419cf1148e22,0x6a145e383a731609ee99c1f313a5f18ca8e913f1255a20fd0b4e7fc3331f9fefc49222,0x7035ba285c036408def956233fbcd64c976f356d25da88fe0ac6a23f2295a870b4c8a2,0x717d9131fc3d5689470ddb2241c37644c6f0dd5a241c315688bf07d5a23fc1b5c88ca2,0x730d5b295cc16cce0f2f5ca31bcbd6c89072ddaf27bcaf5f48cf2b55a24fc83544a022,0x785e6c281dfb9b09f77d671241df3a008cf78eb6233daf9d4cff31d5a255cc357cac22,0x7bbf4229dee5d08a67b8f41285ebbc94cff8fe71255e39aa09478dea8241e2fab0a8a2,0x49ece17dc460007e07b92a2003ed7ca954001f61e54a8800fa7f1a508007c1f422ac003e0ba5951001ef1d08a8ad,0x4ae4e97dc01257274be525f2b5359f700495a702b2c024ace19b320de56672c3d06f2913d5f8802943dfda5007ad,0x4b1fb0f2a0fa58f29db707d2c5ebfca83e960f4be381f4b0770e840fa5837ce9a07d2c0e358903e96050a8a41f2d,0x4b8b8958e04e5c5419f12372e2a0cf781397099cf9409cb837a58e04e5bdbcac70272dde9fc682c968f07d081f2d,0x4b9cf87cc0865ce6ebe60432e6e7d640219724f07f009cb8ce17dc46e5c670be50272e328e1611b971712b2c8dad,0x4d5e19b3627660fb072a0d52f3e8fca94f9776f2cb4a3cbae4daa20865d6943e60432eaab8f8021973c2754410ad,0x4d879ef0a25e6c3aef2512f361b5f3a8979b06c8b5c4bcd82603f425e6b5c9b1413b359872cd89d9ac9d31004ead,0x4e6e19b1802e73672c861b939ae31a28dc9c3eb3d08aacdcf6ae5828e6e3acf2c147371b4b3d8a39b0f3de34a2ad,0x4e9cb390435a74d322441ad3a2f55980dc9cf9d31946e4e7ce98b831a73dc83301b939ea191d8dc9ce756cc06e2d,0x4edfaaf1039676bdefb61cb3b5e8fc40e59da4f080072cec4fa7d834a7626fbec1a53af385f281b9d66f2b1c0dad,0x4f4cb07f826e7a5b22d71373d0e058608f9e84d291483cf3b7f68441e79365ebe20d3b9426328de9dc756cc06f2d,0x53223a29e1927b5c0b4f22d3d6de9a21109e9f3de4c85cf4f9ef0c42e7a7cf7851373d3d77a410b9e9ebbc944dad,0x542a2929603ea151014b01f4fa914f0849a7d44c65824d3e9f123c1929e1001cb1dd4ee91cf304ea77480798272d,0x5ab3175167c6d597926b3e36acb992d1f1b555caa15105a92e14bc7dad457fa643f96a2be1371fcaa04484ec24ad,0x5b3acc518896d916b99e1096c4bc935a03b615bea10f7daeadd52688ad69772763f76b4b39281efb5662ea98f8ad,0x5bc317516862de1872864316f0c2d45218b786169f90c5bc30150c862dd5a22bf42b6d8cb1599f3b6b6449dcffad,0x5c0b423c2126e05969470c9702c30cb049b815969a9025c0acb23c192de1a4abd4316f0d255a218b7866aa9d0c2d,0x5ce32353a89ee7182a9444f738bdd3b9ffb9661499cf95cb3094cc7cae358914b01f710c5d45a21b8662e980fd2d,0x64bc395227f325e13a643f992f089371fcbde5964ac89de2b1936a346eb99e99c02f758c30cc0a8ba459648c562d,0x64fc384fc7c727e153905a593f0a9c82cbc9f80ea9cf8e4fbff6d0b2f27a222603f593b111c1af8c98842dbd722d],
  #[0x653c05700bbb2961c38259794b07de3b2ac9f8e2f2165e4fc44768b2f27e2239459793f111459f1c9f870d7965ad,0x656c755827bf2b6212863df95b0713b9efcad818a18f7e56c085087bf2b5fca753df951019ce305ca880ca4d112d,0x6583fc33c2132ba0ab6c5b395b259619efcad92ca60f7e56c9452e7bf2b644abb3df95b225441efcad910a18f7ad,0x65f4264be7e32ee2837a5bb96efbdcb30acb682ede963e5941c6f0b232c9fdb78591963091e3335cb1844ab504ad,0x66641276abe332242bda5ef9910a9c82f8cbf916f617c65fc8b79cbe32fe373b55f197f1b5d72f8cbf854e417c2d,0x666444728be3332223835f199911145a18ccc870e097c666438704bd33321c3825df9990e13f218ccc854e417c2d,0x66745658c84333a1db9c5ef99d0ecd484ecce7ca4c02766648b7b0be333245bce5f19991b9daaf8ccc8d8ecd7c2d,0x66ec114c07eb35a311470c99ad0e4cb049cd67dcdb171e6b3ee23c19335638a783fd9a301ce58eecce8c0ef57bad,0x670471790c13382373b56279c1111ca304cde7cce317866ec446c8b5f376223645a39bb111301facdd84c97cfd2d,0x67ac204f07ff3d609a6f3ff9eafc5c22dacf48bcec587e774376ceb333a21aa8e43d9d1085bd2cace687c52c07ad,0x681be6718be7401f71231599eb149d430fcf58a4ded6d67ac31708b6b3d6173a161f9eb0b9c4b02cf5842de96d2d,0x693c4633a0a348238a78401a41085bd2dbd208409e10068fc204f07fb4720c2783f9a130d89d849d09858478322d,0x6f2d519f911778ed13645afbc7689301faddeb9af89676ef5b5794b3b4ba153905fba5504953a18d287cc4fc772d,0x6f65679eb0bb7b2b3b9c60bbcf56154a16de5b8aed9766f2dc555082b796de5157ddbcb68a75beede5b153fa0aad,0x6f857a6f4b1f7c2bd2773dfbe15b1431efdf0ac0de563ef85604ea7bf7c2b02633dfbdb6fe943e6decad6a49072d,0x6f85d752e7bf7c2e82bb3dfbe1741441efdf0b9ea18f7ef85ac748b1f7c2d62973dfbe167dc82c7df0b3ea18f7ad,0x6f9d83a511bb7cec1d28825be760de3335df3b04f1175ef9d8255e8277c6b13865fdbe1765ef2c7df0bb2f5d63ad,0x6fc5744f07f37d6dfd287cdbeb6d28dbe6df5af5331f36fad60996f9b7d6b0377591beb56146224df4b7d4a1f2ad,0x6fddc04f08037eabd4c87cfbf556277437dfaab0e59856fd5585188977e6ac28c449bf1602673e5df8aef339f2ad,0x7005bba1d08b7fec3caf7f5bff61db1ad5dffb0e97cfc6fe5b6796b3b7f2b5b81597bf95ad3e9f1dfcacce01672d,0x7045bba1d08b822d14da845c11689ca2f8e08b43362117045959b108b822c54e9845c0174ea2c22e00ba54da112d,0x707d8e9c300383ead4bd801c156d68ec21e08ba7516117045d3a8b067822e8cd8845c116f28ac22e08b79442112d,0x709da2960ff384ed13645afc27689b22d1e13b44980fd709d706c8b5f842cb196093c2155e5e40be10aae478322d,0x710d944ce7cb872c13c4603c3769e67c01e1bb4f33df4f0dd8099cfa786acd14b01fc355ee7b3e7e15b8aaf105ad,0x7135aba0f0ef89ad5cd0805c4d60267402e26b01339f57135784de7ff89ab9a6f3ffc4d56a6e402e21b292ddf7ad,0x721579992f9b90ab1d2b7cdc8558294be6e30aa339611f165519cb06b8a6a94e683bc51739f2306e28b40eb189ad,0x72258099cf97912bbcce7cbc895d1be2dce44ae89e0fe7225744e47f390edfd288b5c855f296be6e42af34a1f32d,0x726da736816f91ee0278401c8f60267403e47afedf16f723d7f4f080391eba278401c896913c9fce44b469e0fe2d,0x76667055285bb2f5dbb65d9d97aed5420aecbcd98bad2f64eb25748a7b23555307e3cc56ae83c29e4fae2ed57c2d,0x76a68999cf97b5344b7a58fda9a253b9efed2cf73d61776967b738c17b433d4d582dda19e9c02eeed0cf49f1062d,0x76ce7072cc27b6348d28825daf9d4cf084ed5ceae197ef6a6c27aab1fb534f4e97cbda9a79c82c7ed4d3ca18f7ad,0x76ee704e683fb7338396613db7a1b05550edad0145a13f6d6809d909fb6b404dc84fdb5a01dbaffed9d6b936a8ad],
  #[0x76f677a5cfc7b7b3bcd47efdbb9c310d94eddce13ba1bf6ee7099506fb7738396615dbb9c1bb2f1eddce0a3112ad,0x76f67e756b2fb7b3f381597dbd9f93e9f1edecf5355f8f6f67a970fc7b7b3d38059ddbd9e9b4aceedecef4ba2ead,0x76f69d4fa7c7b7b4cd067e3dbd9fa84c3cedecfd4261676f67ea12fbbb7b3f4fd859dbd9fa6b3eeedecfcead882d,0x76f6c0a68fc7b7b5fd327e3dbdaaf2b55aeded574c9f8f6f6aba64fbbb7b55ab33e7dbda7dd62cbeded3ae0565ad,0x775e7e5647cbbab4b4b77dfdd39f9d5b11ee8d758e6ad77467e9acfbbb7f3f50987bdbdb0dec2cbeded81539f8ad,0x777e79a3d053bbb40118041dd9ac71c582eecd41882c1775e88bf5563baf444b77dfdd7a21339f2eebcfd4be31ad,0x77fe8270abffbf34b5faab1df9a5a5bbefefcd2c99cf977aea0be558bbd7504b07f9deba81b22d7ef3ce37fab22d,0x786687c9b547c3343bc6591e199db20d51f05d0048445781ec0a9d0cfc0f4fd0a85be07a7dd6304f03d3ea8510ad,0x78768553e7f3c3b42a793f9e1da1268c04f0ed08a78fe7876844f07f3c375ae4db61e19ad726d51f0cd17942a8ad,0x78a67e9acfbbc4f38518849e279c154a19f12d574ca2f788e844f0803c3b5ba783f9e1dad13c1fcf0ed1f82aa82d,0x7acf2c35213fd639560faedeb1caa6ac16f58e54e01777abf2c738c17d5b96293445e3da9719589f1dd1f82aa82d,0x7ad73da471b3d6b9ed2381beb5cd93b9eff59e5989ac77acf2c9eb0bbd679639c60beb3cb1cdb05f59e58a4d112d,0x7aef2579ec5fd7792b865d5ebbc94cf084f5be7b4a2137adf3d78cbfbd6f9ebc65d1eb7c966ec26f5ae7b922dcad,0x7aef3c74ac5fd779be2cb45ebbcde7cc44f5de6ee818b7aef269f3113d7792d39889ebbc967c444f5de4b37608ad,0x7af73dc9b5c7d7b9ed288ddebdcf694412f5ee7749a097af73b78ebafd7b9dbc45d7ebbd229dc44f5de79406222d,0x7b074e762bffd839c51784fec1ce276c27f60e6344613fb07319b909fd8398bb05ffec1cc5c22fff5ee7b936de2d,0x7b1f2e4fa7c7d8f9560fab5ec7c9f295b2f63e4f83aaf7b1722c43653d8b914ee86fec5c89cb30af62e44a3112ad,0x7b1f2ec69663d8f97634b19ec7cbb08557f63e5d426167b1f2e9acfbbd8f973ab607ec7cb9c0acbf63e5ca80f8ad,0x7b1f49cd1643d8fa4e56b65ec7d272b590f63e9395aad7b1f49a64fc7d8fa4bcb59dec7d25599f3f63e88eb165ad,0x7b3f35dbb9c3d9f97653b6fecfcba97c63f67e5cac91d7b3f2e5647cbd9b9750987becdcb9d5b11f64e7252c07ad,0x7b872c9e8f9fdc3964eb7cfee1cb1ca2e0f70e58a2d017b872c34c467dbb964eb7cbed7ca9dfaf5f69e5aef57bad,0x7b8f2533a4ebdc3a12a9435ee1d08a580ff70e6f41604fb87379f2f9fdc39bcf67cfee1cddd3ae0f70e6ee7964ad,0x7b8f4196efbfdc7a0b67599ee3d05339f2f71e817e6ac7b8f40beb563dc79e62dab1ee3cbf7c670f71e5f85eac2d,0x7ba74acd556bdd39850a859ee3d4723558f71e83b77387b8f41c8b563dc7a0e0dab1ee3d06fd558f71e837daac2d,0x7bef3dc95563df79ebc6625efbcf5e1accf7de7aab914fbef3d5587cbdd7a966ab23eebd128542df75e88eb1822d,0x7c174bc435afe0ba5a73409f03c8b1f583f81e44aa50cfc0749cad6cfdffa4e56ab5effca32b55af7ee69c57362d,0x7cf786a77113e7bc299e109f3be1f81695f9df0f89ac77cef879eb0bbe77c3b9c60bf3be1d49a22f83e8455465ad,0x7d0789702b2fe7fc5e4db79f3fe2e9646af9ff174a2377cff8ba5104be7fc5bc666bf3fe2de32ebf9ef0d972d12d,0x7d1f883963bbe8bc4f17d59f41e538ce71fa0f2995aad7d0789c69633e83c4d09859f41e266b3eefa0f12ead81ad,0x7d3f8ddbb9c3e9fc6dfaab1f4fe365bbeffa7f1ad9d667d3f8d4ce7cbe97c714b01ff4be2b14d52fa5f153d9f3ad,0x7d6f8ba48fbfeb7c5bc3599f5be2d561f2facf0f89ac7fd6787a8d0c3eb3c3cf5861f4fe6788670fa7f1bd8b912d,0x7d879529a167ec3c463dad7f61e21e02fffadf2fbff477d6f8be279c3eb7c5e64ab1f5be2f25558fadf178f2ac2d],
  #[0x7d8795ecfcbbec3caeebcfdf61e5775e78fb0f2b81ab5fd8795c075afec3cacca817f61e5539a04fb0f2a53c322d,0x7dffb7a48fbfef7db1cb1ddf79edf26dbcfbcf6f4a2377de7b778ccd7ecbc7155197f65e38a5818fb1f1c52c07ad,0x42afa5f1c52c09c2af70e8452c09c27183f81ee41f000fc0f73d9f97000fc0f73baf3f000fc0f7253c32000fbff6fc4f38000fbff6f92aac38,0x4ac10f79ab1c084ac10f3c045c084a479ef1a504014a475de8250401499f59e586988bc799d9ee3d446b478f83e8455466c771dc702ca46338,0x4ea7bcf6e3f476ce7ce97ca4d86e4be8bf364794204b8f9df1c52c09cb8ca385845c09cb5f59e586988d4ae61caa04b81bcac10fcb35400838,0x52c9ffbdf54cc9d2c9ff6bec0c03d2c21aee1d0820d2b206ee1d081f52a9fc6a2b2c05cf67bef72560884ee5098346d87c4ee3ab5e06d87c38,0x530229f5be5c37d30229ecfcd4185301fac276544252fa14ee3d0c2452ea19c9b5680052e223eb3d0822d2da34f61e5421d2ca29f5be5c3738,0x530a3aee3d446ad30a3ac436501a530a3a9dd0dc1a530a3a72cd046ad30a3a72cc281a530a19e2b9c405530a19c9b56805530a1978cb380538,0x531a0dda1a381f531a07ee5d081f531a07dfda5009531a07c476681f531a079e50f81f530a3af4fe646ad30a3af4fe601a530a3af4fe341a38,0x53b9f5da5a883053aa2feb3d0415d3aa08f61e541f53a204a130d81053a2006c0cb41bd37a29f5be5c38d37a29e15ae438d32a2cbdd5441238,0x53ba23da5a6820d3ba23da5a581753ba236bac703053ba1cf81ee420d3ba1cf61e5420d3ba1ce2fab020d3ba1cca76dc20d3ba1ca5f18c20b8,0x53c1fc92efb80653c1f2f4fe3c30d3ba2feb3d0820d3ba27f3de3c3053ba23f3be3820d3ba23eb3d143053ba23eb3d0820d3ba23eb3d041738,0x53c2009591881d53c2009371840653c2006c0cb41d53c1ff6bed2c7c53c1fcbb555c0653c1fc92f1706453c1fc92f13c5853c1fc92f1282db8,0x53e23cf3fe542053e22eebbd082053c9fcc6f6a02e53c9fc92f13c58d3c23fc2155c0653c23fa132387c53c23fa131282dd3c23af4fe3c30b8,0x5432186f0b3890d42a29eabca407d429ff6bec0c8cd429fac275440ed41a18c055b817d41a186e4b9417d412269e70109954022a9c10e04238,0x54c9fc92f13c58d47a2eebbc944bd472269690c825d47224964fcc25d4622cbdd5a81b544a4970ccec84543a2f9bb0a846543a2a9c10a84638,0x54f9fcbb56a858d4f9fc92f2408b54f9fc92f13c58d4f9fc92f0b440d4e2006c0cfc4554e2006c0c304554da29ecfca834d4d23f9731fc1038,0x54fa3f702d3c8b54fa3f702d2858d4fa3f702c8058d4fa3f702c3048d4fa3f6d4d0c8b54fa3f6d4c3458d4fa0093713c58d4fa006c0d3c8b38,0x550a477b4bdcc354fa4dc6d63440d4fa4d758c8058d4fa3fc216a858d4fa3f9ad2408b54fa3f9ad23458d4fa3f9ad13c58d4fa3f9ad0e448b8,0x553a27ebbd0822d53a23f3be3822d53a23eb3d0822d53a23da5a6822d53a18999104d8d522186f0c2cca55221794d0109ad51a1cdb5a009338,0x559219c9b54411554a3f972f9408554a3f702b1c08553a43ef9d446ad53a43ef9d0822d53a42dcfa6822d53a41eb3d0822d53a27ebbd446ab8,0x561a1cf61e2c80d5f21cf61e2c8055d238a7716867d5d1ff95716465d5a22ac2b7308355a22a9c120c83559a3df47e2072559219e2b9b01138,0x5abadf9cb0f41bd6323af4fe2859d6323af4fe1c5256323af4fe144cd6323ac435ec59d6323a72cbcc59d63219c9b62846d631f2f4fe1c5238,0x5b2afac9b568055b22d7c27654425b033ef59e3822db0308f59e3822db0307f3be3822dafb24e2fab021dae2fbee1d0820dabadfc336300238,0x5bbb18eb3d0415dbbb18da5a5815dbab07eb3d14305baafdf5fe5420db8ac7be1580b0db6ae2bd559498db32e7ee5d081f5b32e75208a41f38,0x5bcae9f05d2c1f5bc34957a8d0bfdbc335f3fe5cbfdbc319f43e3c305bc319ecbd14305bc319dcfa88305bc3174b68d0bfdbc30b4fc8d0bfb8,0x5bd2fff61e5420dbd2ffe2fab020dbd2ffca76dc20dbd2ff5648e820dbd2da4c08c0305bd2da4c08a420dbd2d14b28c0305bcb1aeb3d0415b8,0x5bd307eb3d04175bd307da5a88305bd3079510f820dbd3074b28c0305bd3074b28a420dbd302dafa88305bd302dafa6820dbd2fff81ee420b8,0x5be2dc92efb8065bd31bf43e3c305bd30ff3de3c305bd30ff3de3820dbd307f3be3c305bd307f3be3820dbd307eb3d14305bd307eb3d0820b8,0x5c132bf3fe54215c0b2fc75544115c0b13c2b544115c0acbec7c9c325c0335f3fe54205c0317f3de38205c0317ebbd08205bfb0c9b2fc40338,0x5c6ad7c275440edc53159d30b43edc4af8c055b817dc4ac7be15a49edc2ae2bd5594995c1b13c2b654425c1affca7654425c1affbef5c89138,0x5c82c74ba7e4c25c7aff5647c8a95c7af74ee7c4905c7ac8964fe4b25c7310bcb54410dc6b124a27f007dc6addc4154007dc6ad7deb9b00eb8],
  #[0x5c9acbbcb628475c9313c2b628465c8af64ea87842dc82f8998fc490dc82cbec7ce8ae5c82c7eb5c8cb2dc82c7da99ccb2dc82c7be1580b2b8,0x5cd3179610dca2dccb29a270a8455cc30c9b30cc3ddcc2cb93f0a844dca32558c8e821dca2fff81ee421dca2ffec1ce0a45ca2ff5648e821b8,0x5d4b329ad0e447dd3350f7deec5f5d2329dc1af0565d22c7be15e8c2dd1ace4a087842dcd317f3de34a2dcd317ebbd04a2dcd317ebbc944bb8,0x5d7b3ee11a6822dd7b02dafaf46add7b02dafa6822dd7307da5a68225d6344a91084c35d5b09db39c824dd5339c216a858dd53394fa8c458b8,0x5dab07f3be341a5dab07eb3d0822ddaaf8c11670d8ddaada4c08a422dd8af8c055949add8af89990e0ca5d8af498b0109add7b3ee11af46ab8,0x5de33cef9d446b5ddb07eb3d04a35dab3ef59e646addab3ef59e3822ddab3eef9d0822ddab3df3be3822ddab0febbd0822ddab07f3be3822b8,0x5e5b37ddf9f0725e5b379a301c725e5b0150c8ec6ede5b0150c860c45e4afae2b9b0115e4afac9b544115e33019d3094bcde0ace4a08e472b8,0x5ea3124a27f00c5e7313c2b730835e7313c2b654435e73139c120c835e72f899920c835e6af899913856de6338f47e2072de5b37f47e207238,0x64d43cd97a5c425f1afbee1d20865f0b3554e8cc615f02ce4a09308b5edace4a091c885ed2f74ee8acd2decafff61e2c805ec2cb93f104d938,0x658c63f4fe646ae58c63f4fe341a65340ff4be381f65340fee1d081f6534085567c81f652467c3363005e50c2bebbd0415e504085088a01bb8,0x665c2e4b289415e64434f3be3c30664425f5fe5420e61c056e8b1c07e6046cbe1710c165dc71ed7d2ca9e5d471ed7d2ca965d3f16a8b1c0b38,0x6664446bec90bfe66438704c90bfe664386a6c90bfe6642fecbd143066642eeb3d1430665c46eb3d0415e65c464b289415e65c2eeb3d0415b8,0x6673ea4c08c0306673ea4c08a420e673e54ba7c820e6648b7b0c90bfe6646ef3fe5cbfe66447f43e3c30666447ecbd14306664474de8c03038,0x667427f81ee420e67427f61e5420e67427f05d2c20e674275648e820e674024c08a420e673f54b28c0306673f54b28a420e673eeec7c9cbc38,0x667434f3be3820e67434eb3d1430667434eb3d0820e674346bac4820e674344b28c0306674344b28a420e6742bebbd143066742bebbd0820b8,0x66ac44ebbd082066ac44dafa682066ac444c08a42066abffee5d08206674604c28e820e67449eb3d0820e6743bf3de3820e67434f3be3c3038,0x66cc71f47e5c36e6b3eeec7c9c3266b3eeec7c842a66b3eedd19b83266b3eedbd9b42a66ac6ef3fe542066ac6edb1ab02066ac44f3de382038,0x6734065167bc07e733fc4a87bc07e733f16a8b1c07e71c68c3955c05e6ec44f3de60a266dc61d97a5c4366d427db5a009166cc91f47e5c36b8,0x674be5bf1564b2e74be56c2b50b2e744216f4b2c906743f1dbda40ade743e6db39ccb26743e6beb580b267343e6aab7007e73406728b1c07b8,0x6773fc712b1c08675c27f81ee421e75c27ec1ce0a46754216f4b2c926753f16a8c0042e74beeec7ce8ae674beebcb54411e74be5da99ccb2b8,0x678447df7a8c4be78444f3de34a2e78444f3de144be78444ebbd04a2e78444ebbc944be784444c0894a2e784216f4b1c9a677c43ebbc944b38,0x6844744fa8c458e81c92f7deec5f681c71f47e705f68145d6a8d0c8b6803eeec7cf85667ac92f7dee4a9e7ac71c196dca9e78c8af3de64e438,0x689422dcd9e49ae89422c11654ca68847eef9d446ae87434eb3d0418e86476e13a008c684474702d3c8b684474702c8058e844744fa9308b38,0x68cc7aeb3d0415e8cc7a4b289415e8c4074b87bc0868ac34f3be3822e8ac22dd9a6cd8e8a469cbf7206368a408c3363005e89436db39e49ab8,0x6944724ee8703a690c71ed7cb47368fc48ef9d08a868dc7cf59e646b68dc7cef9d446b68dc2ef3be341ae8dc2eeb3d446b68dc2e4b27fcd538,0x6994714f08007269946e76acc06ee9942a720be0c46993e6718be0c4698c04544924d1e96c47f43e3c31694c8c4b289415e94c46eb3d0415b8,0x6a3c48ef9cb051ea2beebcb670d96a0c5fe359bc67e9d436db39e49ae9c43fdefaf88369ac71f47e2072e99471f7bed872699471f47e207238,0x6a5bf16a8d0c8b6a5bf16a8c3458ea4492f7ded873ea4471c195a073ea4447ecbd08ac6a442eeb3d08ac6a44216f4cc0e4ea44216f4c50d2b8,0x6f25b992f0e4cdef15a2935150bfef0d81940ff48def056deddd081f6a7c216f4d10886a742a720be0c56a6463f4fe2859ea6463f4fe144cb8,0x6f8560996fc48bef85606f2ca08bef5d84ee1d0820ef556ef4be381f6f556eee1d081f6f3d85eefd081eef3d6eee1d081eef3d69718c441bb8,0x6f85c2718c0c8bef85b8718c0c8bef859d718c0c8bef857a6f4ca08bef857a6f4c0c8bef8569718c0c8bef856950887c8bef8560a52fc48bb8,0x7045a1933150bff04595933150bff03da6eb3d0415f01585f51e3820f005a2957150bfefd57a6f4b1c07ef9db7ee3d446aef9db75189106ab8],
  #[0x7055924b28a420f055504ba7c820f045a7f43e3c307045a76e6c70307045a74de8c0307045a2957150bff045a2935150bff045a26bec90bfb8,0x707da24c08a4207065c4756d2c7c7065b7d93a4cbb7055b7ee3d1430705597f3de3820f05592f3be3820f05592eb3d0820f055926bac4820b8,0x709d5adbd9b4b5f0957293f0b8d07085824dc7d024f08557ec7c842a707db94ba7c820707da2f3de3820707da2ebbd0820707da26c8c482038,0x70dd51db39ccb270d5679d6f9407f0d5626b0b1c07f0bd9f720c504ef0bd7a6f4c504ef0a5b9a171f44df0a5b992f0d04df09da2f3de60a238,0x710d9e9530281b710588ec1ce0a47105504ba7c821f0fd8099cfb89670ed8099d0a442f0ed8099cfb89270dd5a938f940b70dd5a6a8b1c0b38,0x7135d5f7dee4a9f135c04f08e8a9f12d726a8c8057f115a2ebbc944bf115806f4b1c9a7115746f8b709a7115744f07f09a710dc44fa7bc0838,0x719dc4702c8058f19dc44fa9308b719dc44d29188b718d9aecfca834f18d9aecfc902ff17d806f4c0042f155c39a72408b713da66bab7451b8,0x71f5d85427bc0871f5c4ec1ce01b71f5c4702b1c0871f5c44fa7bc0871ada7f43e1c51f1ada76e6b7451f1a58cec7c842a719dc4702d3c8b38,0x723dc9f59e38abf23d5a938f940cf20dc9f59e646b720dc9ef9d446b720dc954a9106b720dc7f3be341af20d8ef3be341af1fdc7f3be3415b8,0x729d83a50f9811728db992efb802f285a7f43e3c31726dc16f4bfc3a726d8a9d3094bcf2658099d09c39f25d58f5be5cc1724dbba1d09cc138,0x72b58a9d309433f2b58a9d3088c472b55aec7d1c7af2b5519cb08cdef2b5519cb088c472ad656a2be0c3f2ad6549c860c3f2a5bdf47e207138,0x731d8ef3be38ac731d8ef3be1c53731d8099d194e4f31d8099d100d2f2c5b2938f940af2b5c0f7bed87272b5c0f47e207272b5bca2b1946eb8,0x733db79dd07459f33db751884459f335baf4be144c731dd5f7ded873f31dc9f59e1c53731dc04f080073f31d8ff59e38ac731d8ff59e1c5338,0x76667d718c441bf656afbb5658cdf35d8099d2148873558a9d314cdf734d84ee1d2086734d6eee1d2086733db7f4fe2859f33db7f4fe144cb8,0x76a673c0f5688bf6a67399b16c8bf68e92ee1d0820f67e7ff4be381f767e7f50a8a41f7676874f0800e5f666b5f7bee41ef6667d9cb0f41bb8,0x76ae8df4fe3c2ef6a6c27aac0c8bf6a6ae7a6c0c8bf6a6896f4ca08bf6a6896f4c0c8bf6a67da7f1e48bf6a67d9cb0b08bf6a67d718c0c8bb8,0x76dea1c176308bf6ceb5c9b6c88c76ceb5c9b6408c76c6acf4fe646af6be96bf55c89176be964ce7d0aef6be964ce7cc9176b68eee3d142f38,0x775e744d87bc08773693f51e3820f72e7a98ef9407f72e7a6e8b1c07f72e7a4e27c48cf72e7a4e27bc07f71eafbb56083d7716a0bdf6b8bfb8,0x776e8093ef980f7766a0bdf6b8bff766a0bbb6b8bff766a0957150bff75e806a8b1c08775e7a6e8b1c08775e7a4e27bc08775e746dcb1c0838,0x77ce755067bc07f7ce754a87bc07f7b6afbb56484df7a6806a8c3045f79eaf4ba7c820777eb99ad17064777eb9756d146f77767ef61e541eb8,0x77e6b9702b1c0877e675712b1c0877e6755808d40877e6755067bc0877ce91a50fc48cf7ce91a50f980ef7ce75712b1c07f7ce756b0b1c07b8,0x7856b99acf94087856b94fa7bc087836b9702d3c8b7836b9702c8058f836b94fa9308b780e8093913c57f80e806a8c8057f7ee846f8b709a38,0x7acf2c9eb19c9ef906acf4fe2859f906ac9dd07459f906ac51884459f8c6796a2be0c3f8be91a50f981178b6afbb555c02f876a5c176308bb8,0x7aef3770ec74427aef25c27654427aef259bb0e0427aef259bb0cc3e7aef2570cc2c427adf39f4fe3c2f7ad74fbef5c88bfacf4196f0e84438,0x7af73da5104452faef42dd7a904e7aef42dd7a8c4afaef429951344afaef426ecc7c4afaef41bf5580b37aef4196efc8a47aef414ce7dcb338,0x7b0f439530a8457b0f436fcc78457b0f426ecc7c4b7af74bdf9af46afaf74bdd5af46afaf74b72cd00687af74b5189106afaf74b5029106ab8,0x7b57436d0c8057fb4f4b5188c0307b4731bcb544107b3f2a98ef94087b3f2a6e8b1c087b2f42f5be5c38fb272a98ef9407fb0f43bdd6284538,0x7b6f4da23200487b6f4d9390e4487b67319390e445fb5f4f9fb1ec647b5f4b5189287c7b5f2da411987a7b5f2975ab34647b5746702c103f38,0x7b872c728c9807fb872c728b1c07fb872c6beb1c07fb872c5167bc07fb8725a7915c07fb87259c2f9407fb8725712b1c07fb87255067bc07b8,0x7b8742a30f980efb87426aab7007fb87424a27f007fb87379f2fc48cfb87379f2f980efb87379bcfc48cfb87379bcf980efb872c9d6f9407b8,0x7b8f25c2d540087b8f25a7915c087b8f259c2f94087b8f25712b1c087b8f2556c7bc087b8f255067bc087b8f254a87bc087b8742bbf59407b8,0x7b8f434d07bc087b8f374da7bc087b8f2c9eafdc01fb8f2c9d6f94087b8f2c728b1c087b8f2c6beb1c087b8f2c5167bc087b8f2c4b67bc0838],
  #[0x7bbf259c2fb88efbbf259c2fa02b7bbf259c2f940a7b9f316a8c8057fb8f485727bc087b8f46702b1c087b8f464fa7bc087b8f439530281b38,0x7bdf4f4fa91484fbdf2975ac848b7bd74c4d291483fbcf2e4fa898457bc742dd79e834fbc742dd79d02ffbc73ca02f98117bbf422a21ac2c38,0x7c1f25712c9c65fbef4f5407bc087bef4f4fa7bc087bef2da2af94087bef2d4b87bc087bdf4f702d3c8b7bdf4f6d4d0c8b7bdf4f4fa9188b38,0x7cef8de1fb04447cef8ddbba78447cef8dc8b73c447cef8d77cd20447cef879d6f9499fc274bf4fe2859fc1f48a7d16465fc1f2b9b116465b8,0x7cff9572cd00687cff955189106afcff8bc916ec667cff8ba5117862fcff8ba50fd862fcf785deba5c427cf785c27654427cf7859bb0e04238,0x7cff97db5a30a4fcff95ee3d446afcff95ee3d40667cff95ee3d041a7cff95df9af46afcff95c4372c6afcff959dd2086afcff9572cd046ab8,0x7d1f95dd79dcbcfd1f959dd23c7cfd1f9572cd307cfd1f9572cd2c7c7d1f9572cd046c7d1f9551892c7cfd1f88a411987a7d1f88a41094bcb8,0x7d1f979ad170647d1f97756d2c7c7d1f97702cc06f7d1f97702ca4647d1f975409287c7d1f974fa9287c7d1f95ee3d4c7cfd1f95ee3d1430b8,0x7d2f859c2f9407fd2f857a2b1c07fd2f85712b1c07fd2f855067bc07fd1f97db5a9c7b7d1f97c216c4647d1f97a132387c7d1f97a132186f38,0x7d2f8e6aab7007fd2f8e4a27f007fd2f879d6fb88cfd2f879d6f9407fd2f87728b2c8cfd2f87728b1c07fd2f875167bc07fd2f85c2d54007b8,0x7d478e2a01a02b7d47859c2f940a7d4785712b1c0a7d3f879d6f94087d3f85c2d540087d3f859c2f94087d3f85712b1c087d3f855067bc0838,0x7d57974fa9308b7d57974fa9188b7d57974fa8c88b7d57974fa8c458fd57974d29308b7d57974d29188b7d5788a2b2408b7d4f966fed3c8b38,0x7d57979ad2108b7d57979ad13c58fd5797702d3c8b7d5797702d388a7d5797702d3484fd5797702d0c8b7d5797702d0884fd57976d4d0c8b38,0x7d6f88c7b540087d6f88a60fc401fd6f88a40fc401fd6f88a2af94087d6f8876ab1c087d6f8854e7bc087d579ca152408b7d57979ad2408b38,0x7d6f9c73ab1c087d6f979acf94087d6f97702b1c087d6f976d4b1c087d6f975407bc087d6f974fa7bc087d6f8ba50f980ffd6f8ba50f940838,0x7d878bc9b544117d878bc9557024fd878ba950a0117d878ba50f98117d878ba48fcc24fd878b55c7c0117d878b5587d024fd778fde5b188ab8,0x7d9f8ef7fed871fd97939c8fac65fd97937a4c9c65fd97879d6fac65fd97879d6f940c7d9785c2d5400c7d97859c316465fd8f879d6f9407b8,0x7daf955187fc527daf955187e84cfdaf90c9d55046fdaf8bc9b55046fdaf8bc9b54412fdaf8ba510a846fdaf8b78cc0446fda78cccb5441138,0x7daf95ee3ccc59fdaf95ee3cc859fdaf95ee3cb0527daf95ee3c944cfdaf95c435ec59fdaf95c435884cfdaf959dd07459fdaf9551884459b8,0x7defba9ad170647defb9ecfc9cbcfdefb9dd79dcbcfde7b9f4fe646afde7b9ee3d446afde7b7c9b6cc62fde7b7a5117862fdaf95ee3cdc59b8,0x7df7bba1521c86fdf7bb758d3c8b7df7ba9ad2408b7df7ba9ad21c86fdf7ba702d3c8b7df7ba702d1c86fdf7ba4fa9308b7df7ba4fa92086b8,0x7e0fb7a510a846fe07b9dd79e834fe07b7e279c824fe07b7c9b544117e07b7a50f98117dffba9acf94087dffba702b1c087dffba4fa7bc0838,0x42038059c940f781082b4c681f04d7501f0205608753d7e2000007e0fb9f4fe2859800fc1f73e9fc38a4001f83ee332d8a11a003f07dc54b854234007e0fb7c9b62846c3,0x424f17d23936a8820849e2fa46943e604109394ec1d287cc08212729d8355c7c010424bc95f5c5736020849792be9571f0041092ac90ce4daa208211fd6f8ba50f9408c3,0x424fb0f17936a8820849f61e2e943e6041093ec3c5bc6590082127d878b58887410424fb0f16ab8f8020849f05cf726d51041093e0b9ed287cc082127bc73ca02f981043,0x43c50487dd9f9506a8785368a7b3f2a0d50ee95d0a771e8612a1aa67427f05d2c20432a774394be3183f85b4f08ebd3f8d05b0a1e7fcaf71e820ae127d878be2b9b01043,0x4557b5f2bdc7928978a9ebbd0b75ea312f151ed7caf71e5828229e6cc71f47e5c3843c778e85baf3d06a878ef1d0a654050d50f1de3a12733fc1aa1e318d9aecfca83543,0x45ce67b6fe9fc38a38b9a9918fd3f87147172b191d7a7f0e28e2e130211bfb6b43345b7b5f2bdc7960a28aff6be57b8f2513115dd97a163ebac2b22abdaf95ee3cb050c3,0x4667bcf6f936d98c48ccf3fe2d57237189199d7ba5cee8bc31233323db2938f940bc60fc1f73e9fc50b48c1f6be57b8f37169173ed7caf71e5828e2e7daf959dd01851c3,0x47979ff2ae59a08d68f24c28ebd3f8d06b1e1e97c72513f806a3c3d2f85c2d5400d47838d624944fe01a8f071ab5f0b5500351d9e7fcab966803463b3af74b72cd0068c3,0x4a479ef1a0a496802948ebbd041492d005229eabcbb8168c412447d57974fa91483c88a9f47ee058608f8f8f47e55462441af1e5e7fcaf71ea235a3cbcff959dd2086b43,0x4b1b8160fd67a103e9634fa8bfacf4207d2c69f511f59e840fa57e5946ff47e541f4af7bcf6f936a882095ef79ede943e60412bbb5f3ab9f59008257655c2cbcb5441043],
  #[0x4b9bd1597d8f9085396d9390d3cef8d0592d931a1bddcabc01658fd879551889415cb1cd6893d67a103e9639ad0d3cef8e07d2c735a1a759e840fa58dc0b07f3be381f43,0x4c1bab5b5d77a1041983756b47acf42083306ead68a5946018260dd5ad14b28a420cc1aa03eb7b2d486097cc59657ae73f0812f61d8b379ef1c1025e8b38b8f3de382043,0x4c1d097ead758e060983a12fd5aeb12083307425faa5946018260e84bf54b28a420cc1d097ea9651282e983a12fd52ca20083307425f526044a0ba60dd5af0ecbd0820c3,0x4c33ac60fd67a1041986758c0b6bea20c1307ec3caf71e8a18260f1a55d6bac70304c1e34abad7589041983c695752ca300c13078d2aaa6045210660e84c024c08a420c3,0x4ddf77e85eb7ce0be9ba6f8cbbd3f871473749e11d7a7f0e28e6e93c23a9dd01851cdd278474e596e8a39b7f47e57b8f2c14535fb6b4025044625e6bbb97426ecc7c4bc3,0x4ead259038e6d98c79d2a8afbaf2d510513a1455f75e5b603467428abeebcb544144e83b565344e2d0d19d04c286726d510513983c7c1f483c6332719c4acbbcb5441343,0x4f2aa9433c573880d9df758c1fcef8f0c53bdf03dcfa7f343ea77bd8795ee3d4c7d4ef717d59e9fcd0fa9de5648ebd3f8f0c53bcac8f97a7f1e18a76b26db3a2518072c3,0x529a1beefcb0d3004a5340dbe73d9a60094a68049ece17dc01294d0093d712b2c02529a0127ae256392fa534024f44999200949e8f7d1f9507603a797d3f85c276444043,0x53b9efda99f49e04ea74475dc79299d0414de8a7d6f9c17a2ba9bd14fadf382e82d530a3af4fe14ce019a61433c575d8fb1b74ba86770eb80a4002974f9042c375680043,0x5429fa9470b08b80fa853f4d618191701f50a7e84999222e03ea10ffb5f60645c0753ea2333b7d6ae049a7d446676593f30934f08ebd3f8a36816e9e11d4ee83a6d87c43,0x5461fa9470b08b810a8c3f4d618191702150a8a7bef2d1be03ea1514e3ead037c07d42a20efbcb46f80fa853ff2ae1611701f50a7fdafb0322e03ea14fd5e8b1845c07c3,0x5592196e0cc49d849aa947ee05941170215528025645b22e042aa50036065045c0854b214ee3cb04f883a8c3ff2ae161170215187fdafb0322e042a30fd4a38f66fc0843,0x5ab335f3fe5d3e9f1b5662fd77a327d3e36acc5f6bea64fa7c6b0914fadf163f87bd5d229f5be20708cbab2475e9fc694309356486726db223008aac90ce05b644601143,0x5bc317ebbc9541a18b7566be7fcba7d4316eacd658c744fa862d89795e1b029a101dacb3127b385f700bb595b03beed5570176aeb7c9ece17dc012d5d6f93d9c2f9497c3,0x5c0b0733bb6739049b8160e676fad5c0936f0cd7de7ba4fa862de19af9ff2e9f50c5bc335db1ae53ea18b7866b7cee227d4316f0cd658c744fa862de18bf9ef0aa0d0c43,0x5ea312e159f0708cbb965af3063c91702172cb5e51c2c22e042e457ba7745669042dc6b125528006f80fb8d5bb2ae1611701f71ab5ef458c22e03ee257c608b44980fd43,0x64fc44ebbd19c0acbc9f889d77a327d3e393f113aef2556c7c727df35f5af4de965e4c471f47e541d80ec988e1da7a5b966137bac4bd6f8b1fc3def51897adf1038465c3,0x656bf96eeb39281efca68104f7cef8e07d94d0209ef59e840fb299ff13deb3d081f65246727b85aab80bc9f8dde7fcbb8159793f1bbaf74f702b2f27e375f3b88e0565c3,0x66343ef5be705e8aecc28ce4f5c4aff0e997f1bbcff97702be32f9ffefed349ccfc65ac93f47e55461ffcb087deb7c5bc862d95d07bb8f2570cbf72b60e37859c940f7c3,0x66646af3fe5d3ea18ccc889e7bc2b895f1999113aef414f47e73322275de4af457c666444ebbc95c4af8ccc889d7792ab6431999113aef255288633223779ff2e9f50c43,0x66bc91f47e5dd5b09cd485dd67a12703fb9991bbde7ba702be33323779ff2ee057c66646ef3fe5d3ea18ccc8ddb635cb815f19991baf9dc4702be333235f09d06ec57c43,0x67a473f47e55461ffce885dd67963946019d1084c1bab59648338a0413d56c8ac4ee70c22c11689b22d7cd98e3ef7ddbac6199b31c7d1f9c758c3336638fa3f2eead8643,0x6a4c3ef5be2c7f0f7d4187deb7c40e1197a65169e9b363d43d74b221f9ef1caa50ce904216f4bfd59200d1a845bb3501a7073a1b1c3b4f4b72cc2b3ddffefed349ccfc43,0x6f15a2ebbd05bead6ddbbabe93cdd0986dbb7703d1f97a130db76ee07a3f2b3ba1b6eddc0ed7d2e77436ddbb81bbf5cd0986dbb763bacf2c9d703b76aabcbc816ac8fe43,0x6f5d84ee1cb27ac21debb09dc3964f583fbd56e09ef59e840fb7aab493df3be381f6f556927bd67a103edeaad24f76969a07dbd36e09eb89660373796de79ff2ee0565c3,0x6fad6eee1c966ebe6df0b7fe8fcbb8158fbe16ffd1f976d4b1f7c2dfd287e2d5163ef85b4a36fc5281efdf0af5331f8b5458fbe15ea663f14a07bf7c2b0983756c0c8bc3,0x7045a2ebbc967dc22e08b452c1fe3895f1c0b62ea1c27564867812de79ff2ee057c701585f51e1dce2f7e00b79e7fcbcd6845bef5ca4fc3351a8737deb949f866a350443,0x7135c0f47e55cb2dde26b81e8fcaa8c3ffc49753df7b7a510ab86ec7759e586989070bd6927ae258a09de08b79e7fcbcd6845c1168bcf7859c308b822d179ef0ae257c43,0x726d8ba8709d59219e4db1550213ab2433c9b62a74c27792beb936c54e984eac90cf26d8a9d309558a13e47b0133a13ab2401c8f56a4e42756480391ead35464ab190043,0x769ead27be77c7046ed2d52f419aaa745fd9f9f49ef9df1c0fbb3f3e93d9510f81f767e7d27ad758903eecfcfa4f52ca2907dca760e9442a720bff936d179ef1caa50cc3,0x76d680bcb6cddd2ffedad01796c8b975ffdb5a024fc3351a873b63563965ae6846676be9af5be2e94444ed4d1260dd5b0322fda99cf03d5a938f97b533995f9cb0b08bc3,0x7806c4f7dedf26d8aefcd14add1b1bf021ddfab3d3f8a36c3e3bb35079ef0b38611773e9af5be705e8aeee4d5a4f5c4aff0e9dc5acfcff97c2160bb8757ddab10f257d43],
  #[0x787e874f08e8a580ff0cd61e97c2e13aa3e15ae5d5b0322e043c2b5cbab5a224808783e7d27be77c7046f04d1ddc79609f107e05ad3d1f959dd01bc0b5a7a3f2aa30ffc3,0x7acf48a771b9dab1af59e85eb7c5bc860feb3d0bd6f8b56088fd679bcf9854e4183facf2c3512820413df17d58a31088b20b3e2b9b30cdae564867c4f5693d712bfc3a43,0x7aef42f5be2de4316f5de85eb7c5bc662febbd0bd6f8b78cc5bd77a17adf16ac116faef42f57e2f245a2f5de6e6cf63e8c291eb7ce7d3f85c575bfd6f9cfa7f0b3e20843,0x7aef42f5be2f26da2f5de85eb7c5e48b45ebbd0bd6f8ba95047d77a17adf174b221faef42f5be2e94455f5de85eb7c5d28889ebbd0bd6f8ba5110fd77a17adf16f7d7543,0x7b87251266488b80ff6fe85eb7c5d287cded1ce0a479ef1a50fd97a17bff762f4577b2f42f5be705e8aef5fe45c2b5cbab613ebbd229dc6e76ac3fd77a43d066aa9d13c3,0x7b8742f5be42a5be7f70e85eb7c5d287cfee1d0a8c4071be03fdc392ab646c6fc07fb8725129365f301df70e4a2513f9f003bee1c944a195230077dc392893704b1c07c3,0x7c1f42f5be20708cbf83e858fab40e1197ee5d0b75e989f2fffdcba16ebce92f9fffb8f487a4ca4df810f71e90ae51b1bf021ee3d06fd5692720dbdc792a8344262c0843,0x7cf78ee15a4726da2f9ef1dc2b48e48b45f3de3b85691a51113e7bc763eb074a2227cf78ec7d60de4316f9ef1d462123c862df3be3a8c495176223e0fa410aa6f16867c3,0x7cff95ee3c955aa09f9ff2bdc7929a1199f3fe57b8f25338067e7fcab965ae684667cf793cb96f28ac3bf9ef274ee373b561ff3de3bdffb7c9b68be7bc77bff6f4a22243,0x7d1f9572cb5cd10d3fa3f2aa31089b61f1f43e3bdffbb17a2bbe87c770ad8a2f4577d0f8ea312545e8aefa1f1caa5268bd15df3fe57b8f25a7304be7fcaf71e4af3d75c3,0x7d2f8e5528006f80ffa5f0a25308d5103bf4be144999222e03fe8fcaf71e6e6d87c7d1f95ee3c94d18f8fa3f2bdc7929a21a7f47e577e68a36c3e3e8fcab965e66d87c43,0x7d6f97702c0c8b810fadf17922b6b61599f5be2070e38aa0043ea3c72a94323f02c7d3f937a4ca08b810fa7f26e2d94117021f4fe1c4f99222e043e9bc9613ab446419c3,0x7d878bc9b54672c27fb0f1752a153905fff61e2e94478726bffec3c5d288eee417ffd878ba510a9c82fffb0f174a215286439f61e2de333b576873eb7cbcd68b86fc0843,0x7d978e552800708cbfb0f2bdc7a0943093f61e57b8f37164167ec3cab5b62ea2d0e7d879551884459059fb0f2193aaa4e984ff61e2f26d8a10e167ec3c5e4daa93a613c3,0x4086fcd2c0a9a92ce000003f03dcfa7f1a50c24800fc0f71996c54e984e003f03dbe4db153a613800fc0f6f4a2153905fe003ef7dcfa7f146d87c000fbcf6f4a23b0fb1b6003ecbc990acb56c067ce,0x424982205ea3c39a706f06ddc7928949b2f980f4087adf2e1b2643f7001021eb7c40e6cc1568004087a7f1a0aaedd5a001021dc7a082a930fc400408771e5829aa6bf1001021dc79609e9c0fc4004e,0x47838d5af7a2c61170351ddef7dcfa7f0a68868c559bc792cbbb8f2512f0a2750709c4ef9d0415c27186a150d3acf4207d09c60fe07b9f4fe3415c27183e2fab146225057093ec3c5d288bc700104e,0x4ddf77e85eb7c59dd16f2912c21f03bbb555c014a43646240ee4bbee0052909811483b6a2b2c014a42604480724bbee0052247bb2b5c6a871f885c891eea651e1eab3e2172063cbcff95ee3d446cce,0x53ba1cca76dfd3f8f0c14ee87297c63f4fe3c3053aa08f61e57b8f410574ea82297c63f4fe3415d3aa08a5f18fb8f410574ca8a7b3f2a98f1004ed30229f5be5fb07382914c081766e9cbb75a8a44e,0x55d229f5be3332db019f53e7cbd3f85c2d6a858d46205d9ba72edd6a06d50a8a5dcb399acfb88cd3ea23eb3d06fd55c0934f08ebd3f859c31946f53ba1cf61e55cb31c0c14ee8738beacf4fe3c304e,0x5bd2fff81ee7d3f8f0c16f4bff8beacf4fe3c305bd2ffca76dfd3f8f0c16f4bff29db7f4fe34175bcae9f61e55462250576f2ba7c174b51889415db32e7c4766bb3f350576aebed429ff9350f0024e,0x5c6b12f5be2f26d5a23371ac4bd6f8bc9b5440edc6b12e15a4726d5a23371ac4b85691c9b5440edc6b125528fe6b3ee233718c4954a00c7b540075c62dd34e0e72055001d712b2fb1f3ad999f49ece,0x5e1afceefc9670c270e9782bd93aa08f61e2072dd9333ee1c969e45726f764ccfb8725a78fc0635d8b07eb3d041492d011720bffd878bc9b56890dc82fff61e2e943f124371ac4bd6f979acf9407ce,0x667427e2fab3d3f8f0c199d00db2b2e5188c0306674034c28e9cb31c0c199cfb5b2b2eee3d143064c42a111d67a082901d7a8c4bd6f973023a867dea312f5be2c7e8ea19f78cb3aef5899d1098bf4e,0x687c71f47e57b8f41065a0109fe07b7c9b6284667343ef5be2f26d5a2339cd0fbd6f8bc9b5440ee7343e5528678ae712339cd0f954a19e2b9b00ee70beeec7ceb6667d27b99d09fd879572cc70304e,0x71dd6eee1c95c4b301b9c6b601bd307f3be1c51f185a74de8a7d6f970e5bcf5a49eb8958e4b81bea441f4ee873d87881cfa63022edd9172ebe0c3e96c44f3de3bdffb71ffa35180703965ba69c1cce,0x7aef25712bfd32212291ebbc9541a1cdb5a30a47aef25506872fbd7e291eb3d0bd6f9c17829c447acf42f5be5d3ea35267dedabeed592f3be4c85f6be9aefbd3efbd72245c77613b8725712bfc39ce,0x7b873ff5be5dc0ac701fec3d09399fe9551444efb0f424e67e25144c115ebbd0bd6f97db5a30a47aef42f5be5f6d681291ebbd0bd6f97db5a00917aef42f5be2cee8b5139ebbd0706d5cddda30a44e,0x7b8742f5be5d501ef01fee1d0bd6f974fa8d407fb8742f5be5d3e9ef01fee1d0bd6f8ba94f980efb8742f5be2e9445803bee1d0bd6f8ba50fc48cfb8742f5be2e943e603bee1d0bd6f8b78cb200ece,0x7cf78ec7d713b0738291f3de15c4affec1ce0a47cf785506873b0738291f07d0bd6f8ba5116867fbb742f5be5dc0ac701fee1d20855378b43380efb8742f5be5dd5ac701fee1d0bd6f97702b1c07ce,0x7d1f95ee3c9670c5c191f47e57b8f257a2cc06f7d1f95ee3c95c4b301bdf47e5677437bb9618bcfd1f955187eaf45c8191f47e55461fa9472387c7cf78ef7feebb0738291f3de3b856b9ec1ce0a44e,0x7d2f8e5528fdc0acb233f4be3954a3f702b1c07fd2f8e55286726d5a233f4be3954a19c9b5440efd2f8e4a286726d5103bf47e57b8f2c9b5190647d1f95ee3c970b5b1191f47e57b8f259c31946f4e],
  #[0x7d2f8ef7fedf26d5103bf4be3bdffb7a50f980efd2f8ec7d711c0ac701ff4be3b1f583a50fc48cfd2f8ec7d60e943e603bf4be39dcafac9b5440efd2f8e5528fe6b3ee233f4be3954a3f9acf9407ce,0x7d8795ee3d06693f3093f61e57b8f414ce7d024fd879572cc276ce72093f55e57b8f259c32408b7d3f87144b151f06306df4be3bdffba9acf9407fd2f8ef7fee9c0ac701ff4be3bdffb7c9b5688cce,0x7defb9f4fe1dca3301bdf7bee764e7992f1946f7d978e55286726d5619ff65e3954a19c9b54413fd978e55286702d5619ff63e3954a19c9b5440efd8795ee3d153d9f4093f61e57b8f41c1b57024ce,0x424b815f01dd4a9fa33a082043d3f8713e208c6138001021dc7a88d4a1f17861800810ee3cb04f8823184e000000fc0f73e9fc6eddce4124007e07b9f4fe36fd55c092003f03dcfa7f0b84ea8822001f7dee7d3f85712d3c8b59,0x49ef9df146d02bf54e620064155c23df47e57b8f251351d20dbd3f85129846a88288e827b2a225860c1555c05c6d036f4fe34155dbab4026127e07b9f4fe1709d51041093f03db8fd1d471cf10208499ad0883ab965ba69c1bd9,0x6f856eee1d0bd6f8ba50f96ac91d7a7f1b916dc13b0935647cbd3f8d77ccc49d849a8c3fe69f74e80938f9408542a29f5be4327590230076a1514fadf17936c811803b2e9d9796394597b7b3685396cf43e1670c39c2356802d9,0x76f67ef61e57b8f259c2fbbb7b3f7b0f2bdc792bd1597dbb9e64bc27f61e55cb30aeddcf2d457ffb0f2aa3112f6ceb5f7bee7d3f85c27547b3b5693d712b2fb1f3a099ca76dfd3f8533bb6739049df8b81e8fcaf71e4b385f2d9,0x7d3f859c2fbbb1f2e5648ebdc7a88d4a1f178620c9021ec7cbbe07b9f4fe1670beef63e5df03dcfa7f0b375f8facf42f5be2e9442a720c1fc5f567a7f0a676fad5c093e2fab3d3f8533a988fa049ef0d69e8fcaf71e4b85aa859,0x7d8795ee3cde7cc2a720bffec3caf71e4b385f736c5c7f61e57b8f25712b2d35204fb0f2bdc79299ddb39c824fd8795ee3c94cedf5ab8127ec3caf71e4a675311f4093f61e55461fa33bb6739049fb0f23dc79299d4c47d024d9,0x424fb0f163f475bbb6567281bc2497f0ec137d3f85712cb41bc204d58421e4603dc64e3240840ca614740f01c179c9b568004087bff6c3846563ab60714004087a7f0e2783fe5db6630c00000fc0f73e9fc299ddb39c824800fc0f73e9fc299dbeb57024e4,0x7d8795ee3c9670beedbd9b42a7cff974fa88facf416cecd06afcf78ee15ae5c0b13c2b654426873ee4a48f7d1f95ee3d0418e7343ef5be2d571f3bbd54007d5923af4fe1670beeec7c9c324777bdf73e9fc2ce17ca4d86e46679ff2bdc7a410aa6f1786264,0x7e07b9f4fe15c4b0ce019c824e4]]

private def spmand : Array (Array Nat) := #[
  #[0x506e3a8371941982a0a61d0460a0571cc21056100095,0x55400aa29874db8ea6961d3402283f3d41f8ea0dcf15,0x596e32ca33d6518eaadc7555e3aaab0d554c3aaa6115,0x7190478c413c6001c17cf608506cbf3d65f8eb2dc715,0x594003618a6bca004e7410b9ca2ae720ab9c822e700096,0x79d043e7400f9ca2be720af9c823e7080f9c0036708096,0x4c314d98628330855661008cc200179d24af3a405e741297,0x4d29a59a504334945669208cd21659a4003328006618aa97,0x6ca001b0c2ab3eb4567d400cf28219e40033694566d00097,0x7ce515f9c22bf380077d000ef2821dbc307b784076d00097,0x67d000e79410e79000dde2015d60015c70b2bef28abef08098,0x455400a29a0111465958a0dc7450660a2823050c100267d49299,0x470849638422b1c20018c10a0c596e3a2ca0111554c38aa80419,0x473608a39a0051c64118e3104c71800638a0051c25158e120a99,0x475400a39d24b1ce8218e728ac73905639c24b1ce0218e700099,0x4f294565940032c90029618a6cb080263da0051e50028ea88119,0x4f3440a79a0053cc8229e6410cf3104a7980073cc0029e600099,0x4f3805679c0233ce0039e7000cf3608a79b0053cd4129e6a0119,0x4f3a00679ca2b3ce4159e7208cf3849679c22b3ce0259e701099,0x530800e9840033ed0029f60014f3a49679d2033ce8259e741099,0x53280569940234ca001a618aad30a0c69842ab4c2115a6100899,0x53490569a48234d2101a69004d3480069a28254d1002a6508a99,0x53680069b20054d5143a6a881534aeb69a50434d2595a6928a99,0x565451ab2a0054f2c11a79400d3c80069d40234dad15a6d28a99,0x5b68406db40036ce001b6508adb28026d940035d5412aea88119,0x5f39456f9c22b7ce011be7000db79456dbc3076de101b6f00099,0x6e9400b71c2cbb8c022dc600167b400b3cb0459e5002bef28a99,0x73480879a4003bce125dde2016eb400b759045bac412dd600119,0x73e80079e504bcf2821e7920af3c80879e4023cf2001e7100899,0x431c2cb0c1261c3042ab0b280142aa9870a6004c28371ce7d4929a,0x439a0050e3008c38c0030e1412c384a2b0e120ac3842030e08011a,0x43cb0450f2c0143ca0050ea80143a20050e7010c39c0030e6c111a],
  #[0x47980031e528ac792005164a094592415164801458629b0f68011a,0x479a0251e6801c79a0051e641147990431e620947980071e60011a,0x479c0231e7000c79b0451e6c01479a8251e6a01479a2051e68111a,0x479c82b1e7208c79c2cb1e7092c79c22b1e7012c79c0431e700a9a,0x498400326080947d80051e7492c79d04b1e7410c79d0031e728a9a,0x4985063261410c984a2b2610aac98426b26108ac98402b2610089a,0x49a2205268801499422b26500ac99402326480149862ab2618011a,0x49aa28726a88149aa00526920ac9a4823269004c9a4003268a091a,0x4d840332eaa094baa0052e100acb2b0452c30aac9e500326c8011a,0x4da2005367088cd9c02336528acd9426b36508acd940033640ca9a,0x4f9c0033ce0014f1802536f080cdbc00336c8014db00073690049a,0x53cb0454f280153820054d2a094fbca2b3e708acf9c02b3e70089a,0x57580035d2801571c2cb5c708157190455c601157180054f68011a,0x59840635de20157780055d641157590055d620957580075d60011a,0x63822058c10b2e3042ab7de2095f78005679412d9e50436690109a,0x65920058f2c0163ca0058ea80163a20058e7010e39a0058e14129a,0x679a8259e6811679a0259e680167980079e1804670c0939648091a,0x69820059e728ae79c2cb9e7012e79c0239e7000e79b0459e6c011a,0x69a2825a6880169862aba618a6e98406ba61008e982205a608091a,0x69eb205a78c0169e2005a6a88169aa045a6a80169a4823a690009a,0x6f9c22bbe700aeda4013b6100cebaa825aea8016b8402bac30aa9a,0x77102cbdc10b2f3cb045cf2801738404bce08817382005cc10a69a,0x7758025dd6001771c2cbdc70a0f71c005dc64117718045dc60011a,0x42c314d7f78824feb0049e69010bcd10027786018eeb2089dd60111b,0x458605189a2005130c5562618a644c3008879a0050f0c0321e18041b,0x4b8e00897180452e285965c1016478e1558da629b17540222c30aa9b,0x52c314da31c2cb334408a5d60014ba200c971c2cb2e385865c70a09b,0x56c3155ab0c2ab530c556a618a8d4c314da9842ab53045569e70b29b,0x5b8e161b71c29b6e38506dc60b2d98e165af1c2ab5b2c556b658a89b,0x6b8e165d71c2c3ae305972718aae4c3155b9c62ab738c546dc70b29b,0x7b8e165df3c2cbbe385976618aa9b]]

private def spbinaries : Array (Array Nat) := #[
  #[0x4fa279c42b3509e6a0ecd401984312c8a2590013,0x51c11a3071460628c08d0c44a1871430b6861493,0x54829a903151846a00a54011a60714c046940c13,0x6046bc084d7f8e2e208dc011b045355862a41793,0x61abdc354986a5b0d4661a38c345b868630d0893,0x62c35c58398b047160562c07c55498a8e30d6813,0x66218ca0c394063280ae3811c5c318b293163093,0x6fe7cda149b2a1b6515ec48cd7871a3233314613,0x708a4e112dc2187842970838e1031c2047810f13,0x71411e280fc4cc7895271238e2423c24c7848b13,0x72a29e5431c91878f5271531e2949c528b8a3093,0x76a11ec62dd60e3ac08f3207e58a5cb063954313,0x76b31ed61bdaa83b54376a3aed471da8afb51493,0x78531f0949dfd17bf8277e48efc3fdb4c7b59b13,0x78aabf152be2a33c54378a6ff1497e28ebc51493,0x7a411f3a63e387bc5b478b0df15cde2b93c56b93,0x7b035f5f41ebd0bd7237ae12f4a63e9293d25013,0x7ba42f7475ee8bfdd16fba29f7449ee81fd81c13,0x7ba96f7519eea1bdd3afba56f74abee933dd2193,0x7baf8f75cbeeb87dd697bad1f7565eeaafdd4c13,0x7bb1ff7635eec5bdd8afbb0df75ffeebfbdd7e93,0x7bb5ff76bdeed0fdda0fbb39f766deec8fdd9013,0x7bb8af76e5eedc7ddb67bb68f76cdeed8fddb093,0x7bc7bf784fef09bde0f7bc0cf775feeeb3ddc693,0x7c50df8919f121be214fbdbff7a05ef407de3e13,0x7d0a2fa0bff40d7e819fd00ff99a9f321be2ab13,0x7d17bfa29bf44dbe8987d117fa21bf43f3e87d93,0x7d652fac5bf58a7eb0c7d607fa62df4713e8c213,0x7d6e5fadc7f5b7feb5dfd6abfad2df5a43eb4613,0x7d784faefbf5dc3ebb2fd75ffae41f5c5beb8693,0x7d7b1faf5bf5e77ebcc7d796faf1df5e2bebc313,0x7de29fbc43f7847ebf47d7d2faf73f5edbebda93],
  #[0x7de8cfbd0df7987ef1c7de34fbc67f78cbef1593,0x7ded8fbd57f7aa7ef527dea2fbd41f7a57ef4a13,0x7df3cfbe73f7cdbef98fdf28fbe3ff7c37ef8493,0x7dfd9fbf8bf7edbefcb7df95fbf09f7da3efaf13,0x7e68cfcd0df98a7f1eefe211fc031f7f77efed13,0x7e774fced1f9ceff39c7e716fce1bf9abbf35513,0x5ee701c5ee700c003f3f5803f3ee803f3df003f3db003f3cb803f3c21c,0x62e610c62a8c1c61aa808e1a981c61a8c1c6046b135f4a40adeea6089c,0x68c6b1366c8c1c6566308e506308e50610c638a40c638631c62e61291c,0x6faa40c6f8a4296f8a40c6de610b6de610aeca6e106bc981c6aa8e099c,0x708ce08f08a40c708a403f08961c7089608f088c1c708610c6fd16521c,0x71316527095a08f093530f0922527092008f091c08f09165270916089c,0x724610c7246104f2461047246103f209608f19310c7166103f1322521c,0x72d165272b154c72afc4672a9e0c72a8c0172a8614f26610c724e9089c,0x76a8c1c765165275b16527592252759160c7588c0d746f53e73d16521c,0x76b3119f6b0d1c76b0d08f6afd1c76afc1c76aa108f6aa008f6a8e089c,0x785a730f858a98f855a30f85310c78520527852030f84610c76b5e461c,0x78ad216f8a9e0c78a862c78a8622f8a8616f8a710af8a6e2278a6e101c,0x78b6519f8b364678b361678b3614f8b154678b0d4b78b0d4678ad32b9c,0x7a4a008f968614f90fc13790f71378d8a98f8d310c78d165278ca4039c,0x7a584527a58408fa52908fa52808fa528077a51808fa4fd1c7a4fd089c,0x7adc5107ab8a98fa931297a9310c7a8d608fa8610c7a5b6527a5b6089c,0x7ba710afba700afb70d0cfb70d0c7b125527b125517b0fd527b0791c1c,0x7bad216fbab414fba8c02fba8624fba861f7ba8616fba8614fba720a9c,0x7bb09297bb090c7bb07037bafe16fbafc03fbaf7387baef107baec211c,0x7bb0d3ffbb0d347bb0d217bb0d177bb0d16fbb0d14fbb0d0c7bb0d069c,0x7bb1516fbb14467bb0d747bb0d5cfbb0d4c7bb0d4bfbb0d4b7bb0d461c,0x7bb1a31fbb1a0c7bb162e7bb16057bb1604fbb1603fbb16017bb15461c,0x7bb3e14fbb3b03fbb3903fbb364dfbb364afbb2703fbb201dfbb1d129c,0x7bb62387bb6206fbb614b7bb5f4b7bb5d4d7bb5704fbb5703fbb49039c,0x7bb8a03fbb84907bb68467bb65437bb65417bb6516fbb6414fbb624b1c,0x7bbb4167bbb34afbbae55fbb9803fbb964b7bb964afbb8d4e7bb8d3c9c],
  #[0x7bdbf367bdbf2efbdbf247bdbf13fbdbf0efbbd04afbbb54afbbb44a9c,0x7bdbfa2fbdbf827bdbf81fbdbf817bdbf5ffbdbf3f7bdbf3efbdbf369c,0x7cbc55e7cb5908fc7c5127c5ca0efc545467c54514fc50d467c486149c,0x7d0771c7cf2908fcf2808fcdc5437cdc5377cd95437cd0d1c7cd0d089c,0x7d0fe1c7d0fd1c7d0fc527d0fb467d0eb1a7d0cd087d0a108fd0a0089c,0x7d12808fd128077d11808fd10d467d10d1c7d10d1bfd10d08fd1001c1c,0x7d194437d17d527d17c527d168517d136187d13408fd1304ffd129089c,0x7d1c54afd1c5437d1c539fd1c5167d1c46c7d1b6967d1951cfd195149c,0x7d6d629fd6ab0c7d6960c7d6930c7d6900c7d68c0d7d68c0c7d1c54c9c,0x7d7160c7d71603fd7100c7d70d4b7d70d16fd70d0c7d6de0c7d6d80c1c,0x7d7620c7d75f4b7d739297d7390c7d7210c7d7200c7d71c0c7d7190c1c,0x7d7830c7d77d4b7d768297d7680c7d7656c7d765437d76516fd765149c,0x7d7860c7d784907d7848b7d7846efd7844b7d784297d7840d7d7840c1c,0x7d7960c7d79603fd78a0c7d78a03fd7880c7d7870c7d786907d7864b1c,0x7d7b1907d7b10c7d7b0907d7ad907d7ac8b7d7980c7d79803fd796291c,0x7d7b584fd7b555fd7b54b7d7b5467d7b5437d7b529fd7b516fd7b5149c,0x7d7b631fd7b6297d7b60c7d7b603fd7b5b47d7b59b7d7b589fd7b5869c,0x7d7c64b7d7c603fd7c2c77d7bc2e7d7bb0c7d7b80c7d7b68b7d7b66b1c,0x7d7d28b7d7d286fd7d26c7d7d24b7d7d2467d7d2437d7d216fd7d2149c,0x7dbdd85fdbdd427d7e814fd7d46b7d7d40c7d7d2db7d7d2b47d7d29c9c,0x7de8e08fde8c1c7de8c08fde86197de8616fde8614fdddd9cfdddd8b1c,0x7deb6207deaa16fdea414fdea108fdea008fde9e08fde9b1c7de92089c,0x7df0d467df0d34fdf0d1c7df0d08fdee008fded808fdecd08fdec0149c,0x7df1708fdf16527df1608fdf0f08fdf0d677df0d5c7df0d527df0d4b1c,0x7df2f08fdf2d08fdf2a08fdf2808fdf2608fdf24527df22527df1b089c,0x7df5808fdf405bfdf384b7df364b7df3155fdf31437df3129fdf31149c,0x7df84527df841c7df8408fdf8398fdf68527df68417df6808fdf5e461c,0x7df9008fdf8a98fdf89527df8908fdf8508fdf84ad7df8498fdf847a1c,0x7df96527df964cfdf961c7df9608fdf95437df9529fdf9519fdf92089c,0x7dfb6527dfb608fdfac9cfdfac527dfac467dfac1c7dfac08fdfa6089c,0x7dfc5467dfc5437dfc514fdfc298fdfbd08fdfb708fdfb698fdfb6961c,0x7dfd498fdfd408fdfc6527dfc586fdfc56c7dfc557fdfc54b7dfc54a9c],
  #[0x7dfdd177dfdd16fdfdd167dfdd14fdfdd107dfdc8b7dfdc467dfdab41c,0x7dfdd2a7dfdd29fdfdd26fdfdd23fdfdd217dfdd1efdfdd1d7dfdd199c,0x7dfdd417dfdd40fdfdd407dfdd3cfdfdd3bfdfdd387dfdd377dfdd329c,0x7dfdd4b7dfdd4afdfdd467dfdd457dfdd447dfdd437dfdd42fdfdd419c,0x7dfdd59fdfdd58fdfdd587dfdd567dfdd55fdfdd54fdfdd4f7dfdd4c1c,0x7dfdd6dfdfdd6c7dfdd667dfdd647dfdd637dfdd617dfdd5f7dfdd5d9c,0x7dfdd867dfdd857dfdd84fdfdd847dfdd7efdfdd7e7dfdd7bfdfdd791c,0x7dfdd907dfdd8ffdfdd8b7dfdd8afdfdd8a7dfdd897dfdd877dfdd869c,0x7dfdda9fdfdda97dfdda8fdfdda2fdfdd9e7dfdd9d7dfdd9cfdfdd9b1c,0x7dfddb77dfddb6fdfddb5fdfddb57dfddb4fdfddb47dfddb3fdfddae1c,0x7dfdf467dfdddb7dfddd17dfddcd7dfddcc7dfddcb7dfddc27dfddbc9c,0x7e2a008fe1b60c7e1840c7e10d0c7dfea86fdfea467dfe08b7dfdf869c,0x7e68616fe5dd467e5dd437e3b608fe38408fe32e08fe32808fe30d089c,0x7e7dd437e7dd1e7e797907e784adfe7384b7e70d687e70d4b7e6aa169c,0x7e7eb4b7e7eb467e7eb437e7eb16fe7eb14fe7ddb47e7dd86fe7dd571c,0x7e7ebcb7e7ebc27e7ebb47e7eb9cfe7eb9b7e7eb8b7e7eb86fe7eb559c,0x70916318e38483a902fc03d8f812df632a40c6fb16520637999b5823bcbe54852007e7ebdb25,0x709583184784a598c23c24d4c218e1238a40c7091c318e3848ca9031c24594818e122ca403a5,0x72d165201f95b0a3031cac351818e55f88c0c70d2a30863868ca9031c2568c611e12b4610c25,0x76b0d67047b586aa023dac351838ec632a40c7631652063b08ca9031d84594818ea6546103a5,0x78b0d66063c586a3031e1cc94a18f0b4e610c7858a98863b5b0a3071dacc5a829ed6627714a5,0x78d7a98857c68b29031e34594807f1a2ca40178b9b4601fc5cb2300fe2d950c4df16ca8614a5,0x7a58282a33d286b3823e94355011f4a1aa108fa50d460e3d1989dc53e4408d626f1b15310c25,0x7bafc4d01fdd7b9d031eebdce018f562ca403fa5968b293d2cb23071e9612b411f4b09165225,0x7bb654114fddb29e881eed94dc23f761ac20c7bb0d46063dd84b6031eec25aa18f7600b70c25,0x7bba87b81fddce2300feee691807f772cfa0afbb9648863ddc23a831eedda1a67f76ca8614a5,0x7cb964b8e3e486a0071f16fe046bf77a136167bbcf430b7dddacd859eeed26c31f7755162da5,0x7d10d460e3e884a90a7f44017411fa1fc8c1c7d0f754047e87b9d871f43b4f029f9f2c8c1c25,0x7d131458bfe8989dc53f44553038fa21ace08fd10d62047e886aa023f44354211fa21a981c25,0x7d1778b047e8bac358bf45d61a66fa2eafc62fd1757e267e8babed19f45851838fa290d808a5,0x7d1964a8e3e8cb23071f4655f88cfa3228c027d18f4c8dbe8c256823f46128e60fa308ee47a5,0x7d1c59b0b3e8e2cd845f47150c2ffa38a86167d1c386b0fe8e1c354bf46594e11fa32c991c25],
  #[0x7d7848b063ebc1da031f5d950c2dfaec4930c7d70d4b063eb86a4c31f5c351852fa38b4f1625,0x7d79f46063ebce23031f5e593407faf09540c7d78490063ebc247031f5e122cd6faf09160d25,0x7d7b5b4253ebdada075f5ed67c29faf6b0d64fd7b586a5bebdac25b1f5ed50c2dfaf631c0c25,0x7d7d2430b7ebe6e120df5f1a3418faf85ab0c7d7c2d2863ebdb48031f5eda3c18faf6cab0c25,0x7df0d4d8e3ef86a4823f7c351838fb3088c0d7d7e886a5bebe96592bf5f4b08f2fafa50d4b25,0x7df848b293efc1cc5b1f7cd91838fbe1e9208fdf0d67047ef86b3423f7c358811fbe1aa108a5,0x7df84aa047efc253823f7e129811fbf094a08fdf8495047efc249149f7e1244a4fbf091b08a5,0x7df9586b27efcac3519f7e5612d8fbf2a86277df95430a7efc2c6c23f7e12b411fbf095808a5,0x7dfc2bc4c7efce28023f7e711838fbf388c08fdf968b293efcb23071f7e567c29fbf2b3614a5,0x7dfc68fa93efe345949f7f161a96fbf8a8620fdfc5430a7efe169023f7f0b4211fbf85957925,0x7dfdd430b7efeea1857f7f750c2afbfba8614fdfdd3b8b7efee9b841f7f1ab211fbf8d235225,0x7dfdd4413fefeea1c53f7f750c51fbfba86287dfdd4313fefeea189df7f750c32fbfba8617a5,0x7dfdd7b9c3efeebc12df7f75b429fbfbad914fdfdd5a8a7efeea7499f7f751629fbfba8914a5,0x7dfdd86a53efeec3519f7f761a68fbfbb0d257dfdd84b73efeec25b1f7f760a96fbfbafc4b25,0x7dfdd86b1fefeec3571f7f761ab0fbfbb0d56fdfdd86a6fefeec3531f7f761a96fbfbb0d4aa5,0x7dfdd88997efeec35a1f7f761acffbfbb0d677dfdd86b2fefeec3595f7f761ac9fbfbb0d6425,0x7dfdd9b343efeecd92df7f766c95fbfbb3616fdfdd9b0b3efeec5519f7f76268cfbfbb1267a5,0x7dfdda2a5befeed145bf7f7680b7fbfbb3f14fdfdd9f233efeecf853f7f767a29fbfbb3714a5,0x7dfddb425befeeda11bf7f76d08cfbfbb68417dfddb40ffefeed81cff7f76a4c6fbfbb524b25,0x7dfddc2543efeee120df7f7708f2fbfbb799d7dfddb9a6fefeedcd19f7f76d8abfbfbb686325,0x7dfdde4a33efeef0709f7f77388cfbfbb9a4afdfddcb3cfefeee592bf7f772c2cfbfbb84aa25,0x7e7dd43147f2eeda919f97750c51fc7095a08fe30d67047eff0c3519f7f850c29fbfbbd3c225,0x7e7ebcb483f3f5e592df9faf0920fcfd7364b7e7eb9b0b7f3f5c352df9fad0c2dfcfbb0d6825,0x7d18478a9037f4611d4a405fd1779416823f45de2ca401fd1778b16871eef3f750d4b7bbccc2470c5eee11d45e0c2e,0x7dfdde9e1241f7f77810d4b7d184a397823f4612886408ae]]

private def spinterval : Array (Array Nat) := #[
  #[0x4001a802aa008e8013a0046800980026000392,0x7002de002b801368013c000b60032c0055000993,0x78003f000b6800b6001358005d0005480034000794,0x4000aa0004f000268000dbc00cde0046f00137800595,0x4c003a4009d100338002740011a0006d000328001595,0x6001ab0006d70016b00075401aa8003540016a000995,0x7c005be001de0007e803370001f6004fa0027c800715,0x4a00392000b48000f180074400cd080314000c6f801396,0x52001d48006d2000f400074e001d300164a00992801616,0x5200ad4801b52006b48016d2004f4801352002d4800a96,0x5600ad5802756009b5802656005d58007d4008f5000396,0x64009988003e0006d780175e005b700175a006d6000716,0x72009bc00076e000fb0013ea004ba8003e8002d9801716,0x7e001bf0007fa0013e0005f6001bd00327200cdc803296,0x43002b8600350c003e1800743000b8400170400720000717,0x44000e8800170c01ae1802743004d8600990c012e1801697,0x4c000e96001d28007a4805c48002e8e001d18003a2800797,0x51005ca000d13c01aa78025cf002d9c001d34003a6002717,0x550056aa003b540072a800bd50016a8002d4c007a9000a17,0x5c0021b600b9680072c800e590016b000355c0166b002c97,0x5d002cba00557400a6e80135d0025b80051700092e001117,0x630046c400d58400cb08012e00032be005578009af001197,0x630058c600ab8c015318028e3004cc600978c012b1802497,0x640053c800a590012f20025640049c8008d9001171802c97,0x690825d0042b9c013b3004b650064c800ad9001572002a17,0x700823de10cbb8015f6840aec041ad6201ba820574841317,0x730831e61047cc10c798214f30229e408a3c810c78880397,0x740853e810a5d02147a0421f4046ae808a3d011279881197,0x76042aec0835d40953a0823741045e82087d02947a042a97,0x7a100ff208e3e411a7c0431780861f008d1dc2153b822917,0x7e001bfa2047f4204fe100efc201cf6403fec805bd880717,0x428811c2100cc18036411026408016c0001b3f88133f001998],
  #[0x448824c48128c40815440805c38813438803c3081343081298,0x468029c6000bc5904c45902c45900d45812c45084645082618,0x499005c98825c98805c9040bc88806c80403c78806c7041198,0x4b8422cb0432cb04134b0412cb0411ca8209ca0805c9900a98,0x4c0026cb88264b8825cb88254b8824cb88234b8822cb842a98,0x4f88074f040b4e820d4e00354d8813cd88134d0814cc841a18,0x538412d30411d28215d2043351842ad1022d50812cd0023918,0x568421d680a6561006d61005d5881355081354902654080798,0x581221d78833571046d7104657084356882756882356882298,0x5c0432db900bdb100bda8825da0432d982395900ab58942298,0x5f8209df04315e9063de08655d8825dd0826dd0825dc843298,0x630411e2a01ae21025e1810ce18106e11006e08833e0041b98,0x668001e60001e58001e50001e48001e4100ce38411e3820c98,0x6a8001ea0001e98001e90001e88001e80001e78001e7000198,0x6e0001ed8001ed0001ec8001ec0001eb8001eb1005eb082598,0x71821971820d710001f08001f00001ef8001ef0001ee800198,0x729029f29023f28815f28805f28429f28095720001f1821d18,0x750811f50803f50411f48001f40001f380b5730211f2902b18,0x780239780219f80219778001f70001f68001f60001f5800198,0x7c00037b8002fb0002fa8002fa0239798209f9009378900998,0x4000019fe000afe00067e80033f00015f6000cfa00057c800319,0x42000160e000d060006828003410001a06000d02000680800299,0x44000161e000b0e0005868002c30001616000b0a000584800319,0x45c805a2e201d1600068a8002c50001626000b12000588800299,0x47c00163c000d1d00068e000346c001a34000d1900068c000299,0x49c001a4c000d25000692000348c001a44000d21000690000319,0x4bc001a5c000d2d00059600034ac001a54000d29000594000319,0x4d8001a6a40a934201d9a100e4cc001a64000d31000698000319,0x4f4401e78000d3b08359d841a4e8001672200f3800069b800299,0x504001680000b3f00059f0412cf4815a7a40ab3d204f9e902699,0x524001a90204b470006a30003514001a88000d430006a1000319,0x544001aa0000d4f0005a70002d34001a98000d4b0006a5000299],
  #[0x564401eb01069570006ab041ad54001aa8000d530006a9000319,0x5808072be104d5e0005ae80035700016b6000b5a0005aca01299,0x5a00032ce001966000ab28004d90002ac60015620006b0800299,0x5c00026de00196e000ab68004db0002ad600136a000cb4800619,0x5e00026ee0015760009ba8004dd0002ae60013720009b8800619,0x600002afe00137e0009be8004df00026f600157a0009bc800519,0x62000330e001986000cc28005610002b06001382000ac0800519,0x64000331e00138e000cc6800663000331600198a000ac4800499,0x660002b2e001396000cca8006650002b260013920009c8800619,0x68000333e00199e000cce800567000273600159a000acc800499,0x6a000334e0019a6000cd280056900033460019a2000cd0800619,0x6c040a75e0019ae000cd680066b00033560019aa000cd4800619,0x6dc00336c0015b5000ada0004ecc002b64409db2204bd8800619,0x6f8002b7a0019bc000cdd80066e840a7740853b9000cdc000499,0x71800338a0019c4000ce18004f080027820019c0000cdf800499,0x73800339a0019cc000ce580067280033920015c8000ae3800619,0x7580033aa0015d40009e98004f480033a20019d0000ce7800619,0x7780027ba0019dc000aed8004f680027b20013d80009eb800619,0x798004bca0023e40018f18008f880053c20019e0000aef882619,0x7b8004bda0023ec0014f580097a80053d20025e80011f3800899,0x7d80053ea102bf40012f980097c80053e20025f00011f7800a19,0x7f8004bfa0031fc0014fd800a7e80053f20025f80018fb800919,0x40c002902800c408002901800a40400250080094000022ff80089a,0x41c0025068008c18002905800a4140025048009410002903800a1a,0x42c00290a800a428002909800a424002908800a42000250780091a,0x43c00290e800c43800290d800a43400230c800943000250b80089a,0x44c0029128009448003111800a444002910800944000290f800a1a,0x45c106316800c458003115800c4540029148008c5000291380089a,0x46a00291a0008c66003119000a462002518000c45e002917041a1a,0x47a00311e041a47600291d000a47200251c0008c6e00251b000c1a,0x48a0029220008c86002321000c482003120000c47e00311f00091a,0x49a002326000a4960023250008c92002324000c48e00232300089a],
  #[0x4aa00492a00114a60045290010ca2003128000c49e002927000a1a,0x4ba00432e00144b600492d00114b200452c0010cae104b2b00141a,0x4ca02553200124c600453100114c200493000144be00492f00121a,0x4d600493500124d200493400124ce00453300114ca10c53284129a,0x4e600453900114e200493800124de00453700144da00493600111a,0x4f600493d00114f200453c00144ee00513b00124ea00493a00121a,0x50600514100125020045400010cfe00453f00124fa00493e00121a,0x51600494500115120045440010d0e004343001450a00514200141a,0x5260049490011522004348001151e005147001451a00514600121a,0x53600434d001253200454c0418d2e00514b001452a00514a00141a,0x5460057510012542004550001153e00614f001453a00494e00109a,0x5540049548011550004553801254c004952801154800435180169a,0x55a104756823455a08c3568214d5a04d156811655800495580121a,0x56a00435a00145660051590014562006158001455e005b5700109a,0x57a00515e001857600515d001457200515c001456e00495b00111a,0x58a0045620010d860043610014582004960001157e00515f00121a,0x59a0051660010d960051650014592005164001858e00516300111a,0x5a600896900215a20083680430da008d168013459e00516700109a,0x5b200856c00245ae00896b08255ac208b6b0422daa00a16a00241a,0x5c200897000215be00856f00245ba00896e00225b600896d00211a,0x5ce20997388235ce04997300285ca00a17200245c600917100221a,0x5d60083750428dd41087750228dd4089375012a5d200917400221a,0x5e600897900225e200a17800305de00a17700245da00897600211a,0x5f600a17d00245f200917c00245ee00897b00215ea00837a00241a,0x6040089808020e0004b3800128dfe08b57f00245fa00857e00281a,0x61208a3840428e1008a383803060c00a182802860800918180241a,0x61c410d87084361a0111860042616010585046861409a18484289a,0x62801418980486240925888048620011187804261c411b8710461a,0x638045b8d8017e3418e18c84b163018c58b9224e2c24598a94431a,0x646401b91001fe42209790023463e10c58f086563c10c78e88259a,0x64e250b93042ae4a4195929064e4a409b929025e4a20cb9210269a,0x65e001b970401e5a2843960410e561807951066652208b9404219a],
  #[0x66a24139a8804e681843998304e640443989020e6210839805209a,0x67660079d9401e7630079d1408e7228139c0c01e6e48839b0c109a,0x6802883a00620e8014839f8510e7c60139f1204e7a600b9e14019a,0x6880413a18102e843083a10a20e841883a08c20e822883a00c209a,0x698200ba58a01e942883a49108e902013a38108e8c0443a283089a,0x6a48423a89104ea0240ba78408e9c0843a68920e9a0883a681209a,0x6b01043ab8508eac0823aa8801ea84d03aa1140ea62483a985209a,0x6b82083ad9220eb64483ad0410eb40843ad0110eb22443ac85109a,0x6c4300bb08102ec0040baf9c02ebe300baf0620ebc1483ae8a109a,0x6d2400bb40a20ece500bb30c02eca4807b20801ec66013b18a049a,0x6e2004bb80402ede2083b70810eda0813b60102ed66013b510029a,0x6f0200bbc0402eee0047bb0510eea0017ba0104ee64013b910019a,0x700200bbf8102efc0843be8102ef8040bbd8204ef41007bc84029a,0x70e0813c30102f0a140bc28102f08300bc18401f041007c086109a,0x71a1007c68201f186007c58401f141007c48102f102007c404019a,0x720200bc79001f1e2007c78401f1c2007c70401f1a4007c688019a,0x7280413c99002f26200bc98102f24200bc89002f22200bc884029a,0x736009bcd0019f32004bcc0028f2e0047cb1804f2a2007ca02049a,0x7420843d00310f3e8043cf1020f3c1083cea010f384023cd80329a,0x7521083d43008f4e6013d30802f4a1007d20310f468043d120089a,0x7607083d78420f5e0883d70920f5a040bd60402f560813d508029a,0x76c2483db0520f6c0c83da9220f681483d99104f644807d898049a,0x7780285dd84217760285dd00897721245dc080576e100ddb0a209a,0x7840035e082117820245e00201f7e2815df088577c2015de80a11a,0x7920047e48005f900047e3841178c0825e284117882285e1800d1a,0x7a01045e7861179c0047e68021f981085e602217960845e502091a,0x7aa4815ea8a057a84807e98801fa61007e91201fa22007e884019a,0x7b04b05ec12417b02905eb92217ae2885eb86217ac8825ea92851a,0x7be1045ef80917bc0225eea4037b82007ed9401fb40225ec86091a,0x7c44885f10a217c21045f080917c02845f006117c00a45ef88911a,0x7ca2085f214217c62285f188217c61085f182a17c45885f114211a,0x7d81045f590217d61085f510217d22045f40c037ce300df308211a],
  #[0x7e80055f980157e40215f880857e00035f788217dc2815f68a051a,0x7f8004dfd88057f42807fc82057f00825fb82057ec100dfa90051a,0x402003280200a5004005a000025400002a7fe0046ff8008dfe80119b,0x40a408281200c5021000e038205406100a80a2007010009a0180399b,0x411002a8201045040108a07800b40e080681a100d030201a05a0019b,0x418080382e200d058060a0a8209414002a826300704c200e0900291b,0x41f201283c0a25074804a0e100941b00268344025064102a0c08019b,0x426402284c0245094012e122001c23004a844004f084011a1002891b,0x42a014285280450a2010a1404a14280842850028509c310a1320911b,0x432300a862008d0c0200e17821142e006e85a18850b2050a15a0111b,0x438104287010850e0110a1b8409436100686a20070d0010e19b0091b,0x440000787e28070f8042a1e808543c0106876020d0e8401a1c88211b,0x446042288a8007110100e218801c4200438840027104510a2000231b,0x44d024489804491300492258402c4a100c8920249120081623810a1b,0x45408068a6001d1480096288012c50080689e248913c45122709221b,0x45c08248b6104916820922c8402c5808248ae100b15845122a89221b,0x46210448c410891842092300402c5f00268be000f178009a2e80039b,0x46a10058d2500b1a000b2338102c6618058ca300b190009a3180231b,0x47228058e204491c060923794c246e12448da30491b0a0163594029b,0x47728448ee30891dc49123b011247601248ea30491d1201a3988029b,0x47e08148fa400b1f040923da802c7a18248f260891e041123b98221b,0x485182490a1049210205241840a4821044902802920081123f88121b,0x48d0106918201922c011645010a4890034910308921c61124304121b,0x494003d92600a924801324900164911106920100d23c20164701029b,0x49b100693400eb26500324c002a498003492e005b258009a4a80131b,0x4a30824944002b28400ba50049249f100693c810927401924e00331b,0x4aa00c495200992a0015253840a4a6005494c009929421125200129b,0x4b01005960100b2bc4016578402cae028495a04892b0201a5584121b,0x4b8005496e00a92d8013a5a85124b4092496600a92c8401a5888031b,0x4be080597a100b2f201125e01224bc0144976002f2e840325c88061b,0x4c6012498a00c931021126184124c21044982104930001165f84121b,0x4ce100699a008d330009a65800acca0844992100b32020926381029b],
  #[0x4d400559a6022934841126891424d012449a0208934005126788029b,0x4d900079b0008d360009a6c0003cd740249ac001d35800366a840a1b,0x4e009449be100d378201a6ea0424dc400c9b600c936801926c80131b,0x4e7002e9cc001b39400367200944e310069c400cd38445127084a21b,0x4ec04489d804913ac10a27581144ea06289d404513a418a27402051b,0x4f2000b9e2001b3c0003e778007cee000b9da28513b448a27682941b,0x4fa040a9f20a513e090267b8005cf6000b9ea00173d0002e7980059b,0x501000da0000173fc00367f0006cfd10289f828913f049227d80069b,0x508300aa0e6013418c026828824504100aa062013408003a8100069b,0x510400aa1e4013438802a86800cd0c0428a166091428c122848a141b,0x517003aa2e003745800368a9004d141028a26401344881228888141b,0x51f0019a3c2019474102a8e020551b040aa34041946408328c00249b,0x524006ca46401948801b2910017521420ca40421547c01628f800d1b,0x52c0128a5600574a800aa948014d280409a4e041949801a292a0049b,0x5340628a6624514c8802a988086530200aa5e01914b801269680851b,0x5391028a7040154e0402a9c0085537010aa6c40134d810269a82049b,0x5401048a7e20134f804a29e880553c1009a7808134ec81229d10051b,0x548000da8e01915184832a288245441028a8620135084122a088241b,0x5501448a9e60195384032a6882454c040aa96001b5280832a480249b,0x557010caac001b55440a2aa0026553004caa400955440126a8800c9b,0x55f0049abc0491574003aae0006d5b300cab449115641522ac10061b,0x567210cacc44135940922b220445638048ac480135840126b001241b,0x56c008cad604515a804a2b489245691148ad20a915a40d22b402a41b,0x5730811ae608235c8005eb883485700814ade08255b80172b690061b,0x57a0017af2002d5e40056bc0009d77001daec002b5d424c2ba02281b,0x5810013b00186160028c2bf852857e0013afa00275f0004ebd80099b,0x5890218b10003361c0066c3000cd850019b0818a160c0066c1000b9b,0x5910811b20102563c2046c712a858d0214b18082562c0056c502089b,0x5994c12b300ca165c2052cb000d5950019b28002d64c204ac904091b,0x5a10512b40082567c2846cf0108d9d0418b38082566c8046cd140a1b,0x5a90112b5000a569c204ad320095a50411b48082368c005ad1010a1b,0x5b12018b6000356bc0452d70408dad0812b5802256ac1046d5010a1b],
  #[0x5b80224b6e004d6d81542db01a85b52114b6844236cc014ad9140a1b,0x5bd1824b7a14496f42492de84125bc0a24b7610456e86182dc80151b,0x5c41824b86304570800b2e100155c10025b8000536fc208adf00941b,0x5cb0630b9412457242886e40510dc70124b8c046171430c2e284981b,0x5d10824ba0205173c2092e708115cd1422b98186173028c2e602981b,0x5d90c22bb0384575c208aeb0410dd51028ba8204974c408ae904b01b,0x5e10522bc0244377c2092ef04125dd0824bb8304976c2086ed00921b,0x5e60422bca08457901086f185125e20a24bc41249784508af084911b,0x5ec0026bd604497a8009af481125e80824bd0044979c108af302911b,0x5f20821be408437c41086f802145ef0224bdc12457b42886f681109b,0x5f50224bea02497d0408afa04115f40422be802457cc2086f982109b,0x5fb0822bf410457e42086fc8210df80421bee02517d80492fa88121b,0x6010421c0004498000492ff8410dfe0421bfa14497f04092fd88111b,0x607002cc0c10498142093020a116030821c041245808208b0084109b,0x60f0221c1c02458341087060810e0b0630c14146182460930405129b,0x6160221c2a10438502093098210e120822c240245844048b0802109b,0x61d0448c38108586c013b0d05306190a24c30144985c148b0b82111b,0x6211148c42209188045131008226200944c40108987c11430f02281b,0x6261441c4c188389829071281246240a44c46148988805431089241b,0x6291244c5030858a0510b1406216280942c4e28858986907130c209b,0x62e0360c5a12c18b0318316053062c0560c5618a18a85123148c221b,0x62e1460c5c1ac18b831831705b062e0a60c5c12c18b819831702b01b,0x6351142c6820858ccd10b190920e310244c60008d8bc0147170e301b,0x63b1041c7610838e861071c84b06380960c6e00a98d825131a8a211b,0x6411044c820489900a1131f8c2263e0842c7c08858f4510b1e0a211b,0x6460c42c8a4885914610b228a216450c42c880c8390c21432118241b,0x64a0842c9408859241107240a246481248c8e508991c29132384a21b,0x64e1241c9c20839382907270420e4d004ec98108993009132580251b,0x6530248ca4248994841132888216510842ca0208393c510b270a209b,0x65b0441cb4088396409132c02216570c70cac5089954a10b2a08221b,0x65f1041cbe108397c11072f8120e5e0841cbc088397421072e04209b,0x6640442cc61085988210b308c216610842cc20285980210b3002211b],
  #[0x6680244cd0028999c09133300a26651042cca1085994110b3280a11b,0x66d0944cd820899ac810b35882166b0842cd420839a409133408221b,0x6722041ce420839c82107390220e710a44ce010899bc4123370c221b,0x6760244cec02899d4410b3a84216750142ce810859cc41073984209b,0x67c1844cf620899e861073c9020e791041cf004a19dc210b3b08221b,0x6830844d042891a04291340042267f3048cfe22919f841233e8c221b,0x68b3048d143089a24310b4418246871cc0d0c5089a14910b4204221b,0x6901441d202483a402907480320e8f2441d1c1483a34c1234618241b,0x6940660d280ac1a500d834989246930548d260691a4815234888a21b,0x6960a60d2a38c1a5459834a8a306951260d2a22c1a5029834a04b01b,0x6990a84d3016c1a6029834c04b06980660d300ac1a600d834b84b01b,0x69c12c0d381981a702b034d865069b0aa0d360d41a6852234c89421b,0x6a01281d3e7109a7802a34e804a69c19c0d383181a7057034e0a601b,0x6a42884d462105a8c220b5112416a21482d422103a8422075082409b,0x6a91082d521105aa06207540240ea72884d4c1105a9446135288421b,0x6b03088d5e3109ab81a435690486ac3188d586111aac62135508421b,0x6b409c0d680b81accb3035993606b323c0d662d81ac8c223588c421b,0x6b70c03d6c0c13ad429935a0a606b413c0d682581ad047035a05601b,0x6bf2118d7c5029af4c0335e1804ebb2112d746007ae4c0275c05221b,0x6c41841d866083b0c6107618920ec21128d823049b0060935fb00c1b,0x6c82250d9042a1b1cc1236389246c71148d8c6089b1861136298211b,0x6d00328d9e0649b381887668a10ecc1824d96240bb2829076484b01b,0x6d80560dae34c1b5828c36a89306d41844da60661b480c936883109b,0x6df2248dbc4489b7491076e1104edb0a60db414c1b6815836c82941b,0x6e50a24dc82419b8c2b037105306e11660dc224c1b8415837011221b,0x6ed1241dd82891bac500f750a056e91442dd02845b9c5223730c209b,0x6f20a41de228c1bc431837885306f01844dde3085bbc510b770c209b,0x6fa0886df20827be040337b8c21ef60926dea1885bd06107798c019b,0x7010834e0008c5bfc10ab7f0218efd0231df8209bbec42337d08431b,0x708204ae0e10cdc1821938290067040843e061069c08219381042a1b,0x70f1422e1c2845c34400f868401f0c1403e160813c2840a38490251b,0x7150205e28900bc50a0178a0c02f131005e24300bc440817880a111b],
  #[0x71b300ae340413c64c0278c1402f171006e2ca00dc59201b8a88029b,0x7220264e421067c80409b8f8a1171e0112e3a08c3c70102b8da8051b,0x728044ae4e04d1c98813b929026f250259e48803bc8d006f9104311b,0x730200ce5e4019cb8413396880672c100ce56100dca840379484129b,0x73511c2e6a1185cd423079a8260f340162e6610a5cc8410f9881269b,0x73c0413e76002fce820979c8620f381449e6e5827cdca04f9b08219b,0x7420a11e825023d0088279f8211f3e0413e7a104bcf0208f9e02119b,0x748020de8e4023d18208fa28a20f451241e8a1483d105107a188249b,0x74e040be9a100fd34102fa60201f4b1029e94204bd244117a488219b,0x7541409ea61443d482017a88401f510403ea02413d3ca017a784039b,0x75a1005eb22007d64200fac0822f571005eac2007d58200faa85109b,0x7613009ec06013d7c800faf0801f5d1005eb81007d6c6087ad8a109b,0x7670043ecc0047d94004fb20520f631841ec62483d888157b110299b,0x76f0023edc0087db4001fb60005f6b0826ed42015da4209bb400171b,0x7770132eec4095dd4020fba0021f730013ee40017dc4001fb800219b,0x77f0912efc200fdf4401bbe0807f7b1403ef4100dde4502bbc00059b,0x7870026f0c004be140097c200077830a44f04004de04250bc008a11b,0x78e0245f1a044be30049bc5882678b100ef14008de24009bc400071b,0x7960146f2a008de500057c98022f920046f22004de40001fc780039b,0x79e0046f3a004be70009bcd801379a0025f32004be600117cb84a21b,0x7a60025f4a010de90011bd18022fa20016f42001de80005bcf80229b,0x7ae0026f5a001deb00997d580077aa0086f52008dea0011bd380231b,0x7b61144f6a100ded00117d98003fb20116f62004dec00057d780229b,0x7be004cf7a0099ef00133dd80167ba001cf720059ee00037db89221b,0x7c40249f860a55f0c10abe18114fc2041af820895f00012bdf80151b,0x7ca000ef92001bf20002fe380167c6002cf8a0853f10112be202249b,0x7d2004cfa2001bf400037e780167ce004af9a0095f30003be580069b,0x7da004cfb20099f60012beb80167d6000efaa001bf50012be980251b,0x7e2000dfc2001bf80002fef80257de0049fba0119f7000bfed82951b,0x7ea0413fd2001dfa00127f38006fe6000dfca001df900037f180069b,0x7ee0013fda10a9fb4114bf68128fec0215fd6102dfac104ff5040a9b,0x7f6001afea002bfd0046bf9802a7f20013fe20039fc00057f782291b],
  #[0x7fe0451ffa10a3ff00153fd82a87fa0152ff200b1fe0006bfb800d1b,0x40212894018229401051840103184010298400802a4000028bff804c1c,0x40600134058033c051208c04800cc0400a94038208c03002c40290099c,0x40a0030c098034409001b408803440800324078013407003140680309c,0x40e003240d803240d003240c803240c003140b803140b003140a80311c,0x41182b041181b0411001941080134100011c0f803440f003440e80321c,0x4130032412803ac128039c12055041204d0411853041184b041183301c,0x41684924160112c1581124150210c14815241402114138211c1381129c,0x41a001a41984314190430c190230c1881164180210c17803241700321c,0x41c8ca241c011241b8e3041b8a3041b863041b84b041b019441a801a1c,0x4208064420006241f802c41f002c41e802a41e002641d802541d00231c,0x42400314238030c23023142300b242284b242200a5421802642100231c,0x42685e042684e042682e042602a8425892242584a24250520c2480321c,0x42a0231429813642908b1429043142884294280823427882342708219c,0x42d0821c2c8421c2c012642b8920c2b032442b022442a8421c2a82251c,0x4310022c308021c30082242f8821c2f002542e812442e0a20c2d88219c,0x435002643488a44340026433802643300234328023432002343180231c,0x4388942438032443802244378920c370834c3685304360021c358a209c,0x43b106543a804643a0046439804343908624390861439046143889c21c,0x43f059243e85a243e11a443d8b2443d059243cac1243c051243b86891c,0x4431861c428c11c422412c418c124411861c40b009c400c2243f9c239c,0x44688034460801c460401c458502c4518264448c134440cb04438a051c,0x44a8230c4a0422c498412c490412c488031c48000ec47823544700861c,0x44e820cc4e0007c4d8814c4d1422c4c8821c4c0228c4b8824c4b04229c,0x452882545208254518421c510411c5088154500403c4f8224c4f01249c,0x456800f456020d4558007c550205c5482854540039453846145300a91c,0x45a801745a0413459a211c59002745880334581423457802745702251c,0x45e8803c5e009345d819245d0a21c5c8aa145c0007c5ba01345b08219c,0x4620126461800ec61040ac60803a460082345f812a45f80aa45f08039c,0x466022d4659022c650027464816246400834638132463104646280271c,0x46a05b04698032c69022c468801cc6820154678215467102546682249c,0x46e0038c6d803a46d003946c82b446c001cc6b8011c6b0018c6a80149c],
  #[0x47100334710032c70813247080b2470023146f843146f0412c6e88129c,0x474083147402b147402314738130c730230c728130c72013247181321c,0x4778034c7700314768030c7601324758a31475211247482314740a311c,0x47b8c3247b0a3147a8a3147a00274799824c790822c78807147800389c,0x47f1221c7f0421c7e8026c7e0224c7d8224c7d0c3247c8a3447c0c321c,0x48282254820027481812648102254808026c801422c800422c7f80259c,0x485056248504e24848a6148482e148400664838264483016248292251c,0x4890224c888830c88083448784324870830c86902948600b248592209c,0x48d106448c986448c086148b926148b144a48a8224c8a0224c8982249c,0x49098614908c61490240348f9801c8f0a24c8ee59248e055248d90681c,0x494809b494102649386314930330c928ba449209864918ba449118641c,0x498902cc98003649780364970824c969021c96040ac958224c9502249c,0x49c902ac9c003c49b803a49b003949a802b49a0029c99806c49902391c,0x4a09029ca00832c9f8032c9f259249e807249e007249d803349d102c9c,0x4a490694a410654a380334a300334a28031ca200b94a18834ca108319c,0x4a805b24a78a214a71421ca69c834a61a04ca58a444a54a244a4906a1c,0x4ac10694ab843a4ab0231caa80ad4aa0132ca98126ca90432ca8946a1c]]

private def spclause : Array (Array Nat) := #[
  #[0x404e02501180840360190038010d,0x407603901b80d406603101780a0d,0x40ce06503181840b60510278100d,0x40f607903b81d40e606f03681a0d,0x4116089043821410608103f81f0d,0x414a09b04c82541260910478230d,0x418e0c506082fc17a0bb0548298d,0x41b60d906b83541a60d10678328d,0x41d60e907383941c60e106f8370d,0x420e10508184041ea0f107783b0d,0x423a11b08c845c22a10f0868428d,0x426212d095849c24a1230908478d,0x428a1430a084fc27a13909b84c8d,0x459e2cb0c385a42c215b0ab8518d,0x45de2ed1738b645ae2d51698b40d,0x465232718c8c5c5f62f51798bc0d,0x46a234f1a58d2468e3451a18cf8d,0x471a3831c08dec6c23591aa8d48d,0x47623af1d58ea474239f1c88e38d,0x47c63df1ee8f6c78e3c11db8ec8d,0x48064011fe8fdc7e23e91f38f90d,0x485241b20c905c82a40b2039010d,0x487e43d21d90cc86242f21690a8d,0x494649924691b48d64692339188d,0x499a4c926392ec96e4b525892a0d,0x49e24ef27693949be4dd2699338d,0x4a6e535295947ca3a51927d93d8d,0x4b925c72e296acb4a54f29d94e0d,0x4c6a62d31598a4c4e61d30d9860d,0x4c96649323990cc7e63d31c98d8d,0x4d666ab32c995ccaa6533289930d,0x4d866c135f9af4d766b935b9ad0d],
  #[0x4e4672138f9c74e2670137e9b78d,0x4e7273739a9ccce6272f3969ca8d,0x51767ab3d49e9cee276d3a99d40d,0x558aac155faa8d4eaa33510a470d,0x582ac135feafed7c6bcb5c0ab18d,0x586ac25611b08583ec1d60db060d,0x659f2cd965b54da9ed4b6a4b4f0d,0x662b313988cc3e61b30b982cba0d,0x66f73799bacd966c733b99bcca8d,0x67b73cd9e5cf2678f3bd9ddce08d,0x688b443a1ad0ce86342f9fccfb8d,0x6907481a37d1668af455a26d128d,0x6a274fda59d2c694f4a5a48d238d,0x40290180036ea001b69000d970006c94003638001acd000d5f19,0x413840609a94104d10081e2b9c0a92e604a1ff021b0f80fd8119,0x42758220f094305d14182e064416c31e0b4a450595c782c88199,0x42dde3a16af190b47de859bc542c1f72154e230a770c85338519,0x48724f6362ef914909489f85ec30180a17eac90be55885c49c19,0x4895dfa44ae9f2256fc91240c488e06a444bdd221764910b6f99,0x48a1d5244ee9f22681c9133b4c899d7e44cea92266f5912c0a99,0x48b5d3e458ea322b74f91536f48a5da2452dbf2296dd91440e19,0x48c1d7e460ea922f75f917abec8b9d3e45b02b22d76b916bae99,0x4a6109e4bcedd2527da923a7ec9097ea478be523b57e91d2bd99,0x4aa84a6548ec12a27e4950b434a85a0e53f03b29e81694f34199,0x4acd90e5668692b1900958c7acac5a2a562c852b158f958a7199,0x4af040e5782052bb4fb95d0f14ae44ee5722752b8101959d3519,0x4b717525a228d2cd141960a874afc51a57ac0b2bd5ab95ead419,0x4ce23b261f02f3005df97fa3ecbc9a525ded132ef68897453599,0x4dcd5f66e69db3734cf9b9a1e4dadc926d2e9934891e99d32899,0x4e1d93670c8a13738029b9bff4dcdfda6e6be93735f09b9ac299,0x4ecd61e7669f13b34f79d9a7a4ecd20e76524d3b29259d949119,0x4fe18be77ef8f3bd8029debe1ceceb1e766d193b36879d9b2219],
  #[0x51a58ae8c248f45a073a1d9b8d0e8dc28566e342229aa1085419,0x52fdcb69460cb49c9faa4dce7d1e98c68e64ff470631a381d919,0x53418ca9a0c5f4cb3b2a651d8d324dc69905cf4c32e7a6036f19,0x5419cb6a0a0ef504077a761b7d398da29c25cd4d3630a6992119,0x54a402ea2cfc95155cba8a3f1d44dd7aa26ea950b093a8503a19,0x556812eaaa17554d24aaa61b8d4ee00aa762ad52b75fa95baa19,0x561090aaf447556a36fab4049d5946f2aba0ef55c07daad82599,0x570dd62b700015b4097ace1b8566cdbeb2c6e158c172ac31d919,0x57d0dcebde4855e73f9af353ed778ecabb244d5d6613ae23f299,0x5818252c021735fb282afc93f57e0192beeae95f660bafa9d919,0x5955182c5e26d62e137b15cad58ad1aac2c45f615281b03caa19,0x5a10a7ed043696726acb38b5559ac6d2cbb35d657105b2b08219,0x5b0a56ed501116a607cb4d40e5a66056d30df969307cb4735599,0x5b229f2d909a96c797eb63a33db1a5f6d8b2a76c4952b6222519,0x5bc86e6de0de36ee015b76000db65b62d952ad6c995cb64a3899,0x5d18742e8c17573f1d4b9e8e8dc6d5d6e2014b70181db79afe19,0x5d58672ea4a257501b8ba70dcdd386d2e9a36574b211ba33a399,0x5d7c8c2ebe44d75c1bcbae0dddd706e6eb63677575c1bab0cf19,0x5dfc5baef45cd7781c2bbaa46ddbddb6ece3697660a9bb18db19,0x5fb14e6fc644d7d77d8be31dd5f08eeef6617578a0b3bc019299,0x6000ee70006df8002e6bff9b8dfd4eeefea3877f43babf79dd99,0x60506eb02836f8141b5c0a0da60506cf0127758073bac039b819,0x61d06d30e47b782122fc0f0cee06c5930362c7815225c0a0de19,0x643c2eb2165cd9091c5c7f8b963fc59b1e84858de990c3b11319,0x652c7f72963ef945582ca22c064fc7e724876392336fc8b81219,0x655db0f2aac5b95562cca936265458bf29ac7994c45bca5ac019,0x675915b3ac2519d545ece9c0e674a06b39f0399b6243cbd13619,0x6a56ccb4848afa381dfcffa8de7f917f3f72ad9f9953ceb22f19,0x6b9eb535cb5cdade36fd68568eb3ab3f588475ac19bfd5a91c99,0x6c166a760960db04a7fd81aa76bc09f35d560faeaa82d73d7419,0x6c313176175edb0a177d84d41ec22a0760b60fb05ad3d82d4019,0x6ca6caf6520a9b26b28d924f4ec8e7a7629355b11581d868ea19],
  #[0x6d067af6813b5b3f9e9d99d996cc6a5365e047b2d9eed964f519,0x41517141600037080f2001b63820000db140e8006d760480036b350e001b58a85000da14f625,0x439a68935a1caaf039d0cc23f4438610a080f42f955cdc616b3ea9e90a79c54ed82c3f6a84a5,0x463503899a3128964191400c1242898a9455cc4c23e16262151484370e8b1d588873a6bcd125,0x4ac092e56655a5168992ac27558b9523aa8c0c97cbf51463ec5c88231ec44d28e8c7971a07a5,0x4ac9c8e43656307eb1f2b17971ef958a12d8d4ac49ce58e5624c8f312b09581c795845658025,0x4af90c65d257c8622fb2bd5ab1a695daa92494ad5e7c6c256a4cef412b37b8ae39599333cf25,0x4b08a1510e5844acb352c223f7c496047bac1cb023d962657ef803892bf4eb70695f21ccb7a5,0x4b158f63ea58888a40f2c29d77c49614035b74b099b53e65848a43cf2c24461e79611442cd25,0x4b344222865966e713b2cb10789d9653e00e64b2558476e5909482fb2c736c77196331fc7e25,0x4b71c60a665ad1e6b052d42407c49679b9c59cb3a26cdf659a7031352cd3738a196691ec50a5,0x4be89819225eafbe1c52e95611db9744fe3d14ba1c845f25be6e713f2dc8b529a96e3b9396a5,0x4cc1134a3265eb204ed32e4ef99f997225905ccb53487fa61cf546df30128859a97d4c63ea25,0x4cee4f9a0e67685d2e53368a629699aa081334cd229ca5e668c6a3df33244d28c998ac813b25,0x4cf658248667a9e13bb33d4ef99f99ea778ecccf538a5e267a9b934b33d19892899e8c3a3c25,0x4cfe77967e67eb3e4b133f59725899f92c2cfccf94ca3d667c28eb0533db7686d99eceea7825,0x4d04be99266825f4c8d3412ae7c89a04823204d023f59026804eef8b34014864099fd02ad025,0x4d14ece25268a7671253452b689e9a20cc23c4d104f00926845eb20f3414872619a0981323a5,0x4d20f61a8a6907671233483b387a9a4159c52cd20ac62966905530f53473b38959a3158c5025,0x4d462fa9426a117b36b3504ac9b59a80f5240cd3cbd522a69d1fac8134d5328f59a41ee43d25,0x4dcdeacc326e6f546153737a4a5f9b9ba32c2cdccc35eb66d4e4ab4b353676ac39a945fd28a5,0x4dd5e90c666ea63cf4b373a328029b9ce82fa4dce7396166e7174ffb3738558029b9c2a3fb25,0x4dea1b076e6f0b1c4ed376a862689bb526186cdda29086e6ed14643537668b21a9bb31d90d25,0x4e824059067411fcc813a06e29029d0104227ce7ed3593e73eb3335939d4e49db9c50963fb25,0x4ecce4218a76672083b3b278477b9d91c7b694eb8e4106275882e71f3a60c20509d0c8437225,0x4ecd5c4e367669ee3af3b34f44b69d9a7a1dbcecd2e29e276696f4ef3b34b04859d9a0e1c7a5,0x4ef5ef900a76a96f4ef3b489721a9da44994b4ece22a1ba7670c071f3b36b4ac79d9ab91c725,0x4f2e2d288a7970974453cb84b30b9e5c2550fcf0ebb540277ef7e8033bf7b880e9df3d598d25,0x4f7cf722067bd218a673d03b841d9e659d3db4f3230264e7990773613cc4099949e5c6151125,0x50803185be8367644174153903ada0a1459b850343259067f6cdcad93e667b3649efc3993c25,0x511cb09a3e88c5121ad4462880d6a2294286b50f0dccc3287731c2f743624817ba181e4cba25,0x51b033438a8d65d850b46b2c2292a3314206b5170c4833e8a65f019545228a0d6a2914406b25],
  #[0x52167d896e9021ba4b747228b367a3797a871d1b8a1c35a8d850a1ad46c23e112a3606b33625,0x53a6672bea9c0a063ad4e05031a0a683100ff52acec91d294a8c944749f0bb371a465b8bfb25,0x54789513daa312c128151750280da8697d8655434be4342a1a5ec22350d2f50caa7595f8eca5,0x5578bd57a2aac1787775560bc371aab05e173d550268ec6aa60c276552d8683daa9500412425,0x56cc955656b5c4a0dd15ad25b7c4ad61283e256708fe5a6b3056251d58a2c2259ac29b998525,0x5790c38dc2bc745219d5db86d3dbaebb0a1edd74a7221a6b9e14e3515c91de5a2ae34b0ca0a5,0x594e809f22c966e24656369a236fb0b9d955b580830090ec0418048560000e3b2b00007140a5,0x5ac0ec59e2d4227c43569f692a72b4697883fd9fdb5ac6ecf6aec1a96692dd64ab2e43901625,0x5c20c41cbedf73923b76fa2e10d5b68b908be5b2e5594f2d8087e3ab6bf214798b5f3cb8d0a5,0x5cad986d1ae403b45cd71f2d72a5b8f1328c85c758fc5cae3a4ea2e571c63d166b86053825a5,0x5ce8c8a4cae71453263737930533b9891c0c95cc48e05cee606fe15972c242327b9611c1aa25,0x5d508a0c86e9e45642174a2860d6ba494286b5d21444826e8ae88aff73aa29932b9d50f075a5,0x5e549905caf2216812f78b5bd11fbc19871b85e0894d426eec6221a375451339abaa283a99a5,0x5ea0dc4c2af5061a6df7a81da36fbd39861b7de8cc34d96f374b43237962421fcbcb1210f7a5,0x5ea8c38dbef5331c99b7a998e4ccbd4ab7263dea518d336f526e26197a930d370bd452e1b7a5,0x5f74370a22fba1b850b7d32fd3edbe852a9fb5f429504cef86c404057c33bd202bd6875186a5,0x60024d072f0007723ff7f637330cbfb1b98bedf88a84016fc2dec1c97df2fc0e2bee94286e25,0x603cef469b0113e04e980724f134c0392787660108fc33b0053863b78023731dbc0111d825a5,0x614a018dbf0a30006df8473717f8c231b8d5be1049c5fbb074484ff383527a3bbc1a9099dda5,0x617989e95b0bc76471f85d9c717dc2e1b9986e16cdccc330b4adc9178573b28dfc29c039b825,0x61e4b344270db3923b786b2eb1d7c3595f901e1a263c5f70ce5d42f58672be194c325479eb25,0x62398765b31107650db8873b2869c434341d8e200f78f6f0fc5da7b787e2cd9e2c3c9669eda5,0x62c9084a6b16284235d8b04be1c7c57a0f98362b9078c1b15a97860f8a8373a5ec47923cc8a5,0x6330bea62f18c5401138c1a273c6c5d11ebfee2e4dc5fbb170ce86df8b730d429c5925e94ca5,0x638d0e65bf1b44f23ad8d7242ac5c6ad58bd96354dcc74f1a53e53bf8cf2f50e2c6697e06525,0x63aa77168f1d2510b3f8e828859ec7392bacd639c95966b1ce49cb358e64ef99fc722204cd25,0x63f0b4d8e31f858ac818f961eac2c7ab5d2c163d44b560b1e8c40b058f32d6582c792b4a6325,0x64402f143f20cdaa9659062f712fc81b5db20e401aed90320056251b90012e043c7fa58b2025,0x652a8252cb278562d3793a242802c9d12126864e4ac6a1326f22652f92c373a27c8d978beda5,0x654e7e49df2a4d94c7d9519cd582ca8b1a2c165458cc05b2a0c7e2c3950275161ca731e8afa5,0x660cdce88b3005662db97f9fd191cbd97e8c765e5b917a72ee9d03039713625dccb11588c5a5,0x67125d1fdb388a4efed9c40a643ccdb95a8d7e6b642a85b34b38b0059982447f6cc19de8faa5],
  #[0x67d14a177f3e72e8fef9f35247f7cf8814a1a67be69600f3deb9d4d19ef5ce803cf7804a71a5,0x6849af51e34185b6535a0b29b2dad02ace8f36810b9dfd73eb3688fb9f55d347dcfa4b8aefa5,0x68c8dcc7374626e6feda3137311cd181b8c00e8bcdc5fd745d0006dfa2d4b4a10d0a99a4dda5,0x68fca00c2b46c3d4903a35187478d1a1b9cd5e8ccdce1a746522c783a325bc11dd191b99e0a5,0x6984ec91f34966e661ba4a37330ad251871b7e924c30dbf48ca906e7a45499373d2224c9b8a5,0x6a20ac66fb4f25e22a5a7566307fd3a1789c76998eca1a74cb0d0763a643b16f9d311d92ef25,0x6b1c4c876f5676df4d1aaf2b3643d56ac21216aa1bf95af5485b050ba8c3b338ed451b9cd425,0x6bf04f886b5f767afe7af994343cd725bc549eb848fc4cf5c056251badf2b328cd655bbd4925,0x6d52e0e97f6316d140db17b5fab9d8aa1ecb86bfedc63675ff6e2fedaffb717f1d7ec005b825,0x4151714a8c16205e9feceafd302b4ffaf14f08124faa7a2a18006e1a8a6c7c0036e54db6e6001b65a29b1f000db258f1ccb1,0x465d3b9f3a67e31a4cc81d3cf14a98d4c1175874d153abd90432d36a07471216a7a30c0f190a738b70c7ad84234e886c3d31,0x4bc55e67a29ca57eb9a9d6ea92bf5cd4db81c9598f8bcecd24ac47bde5e69655e3e0f353492a81f08cb9a08f7bcb1214d2b1,0x4cf53c2775f3667a3308f0a3b33c16240181999a9332084f3ccd07bd8d668a618f526e32dd30311346f66897d0723f3bea31,0x4dccc31eae5d269efbaca41b934f6e97df0e29a41d9c3d1ca4d20ece1e848e6905530f47e934419848952099ecbb279aa2b1,0x4f2cdd0c75ec278821e8555b13b338f8609a69d99c742fcbace3a174eca5d66f64b70df0f13767af30d3c69bb1e4c5b3fe31,0x50023ac9095f27ca6e6afb49b3dfb4888a86e9efc445a3c36cf7e17989d6a67b70fc5db3a33cb84d30d4db9e5b15186bd831,0x505ceb0e3d1e282c71e7568ef41326b2e565ea0913510f23cd03863499920a810698610e4f40734865f115a02958393580b1,0x50b8d499325ca83a7a077105f41d3b3390830a0d1e732c4165064f356d51f683075c720fb54183ae390481a0b9d61c7a3eb1,0x5274d20ecce3a93a6905fe0ff496525495713a3a99e8c381251a0d4d189caa8905eb3721b14482f52600d8a1dca115f2b331,0x52bcecce3d1f695e76671e8f74ae38f3b247ca569c82421d852a8cdc8791fa95266a4cc90d4a83482f1153a4f1d199b0dfb1,0x552989d7442cea7053aa6e5cd53629d5356cfa808a150003f5400f0ebb44a6974690cc02334b03b328c485a579e79db23eb1,0x56c4f00dcc472b6259a6e62395922ab26c37dac899797f93655c0ea8e39776aa074666823154f34810b126aa5d7928440131,0x59bdc49ea8ff2ccee68272fa56473412fa5b6b0c9d99c72efd7568393d150eb982386e63f55bf70ea8b04bad91681df184b1,0x5abccd86c19ead5c6683decfd6a33392a0066b4b1a39d99c6da58d1c83cfced2c68e41e24569634720f050b3b9a9b35394b1,0x5c34b356f0472e1659b3a828370438fac83afb801a39d90905ad0ecce3eb1ed6876671ecfb6b238e3b1679b589c7b3e1d7b1,0x5cd4ecd9120cae645864da6ff72837330c4a6b8c96e14db6d5c5cad09355dee2c564498ec3715625a32802b8a31242a3fb31,0x5e419841ec492f20690cc224978f66107c123bc69a3adf090ddccb71d99b82ee45b8e5adbf73aa29757932b9bbaa06a0ecb1,0x5e94dd4c79d7ef4a6e74c0ebf7a536630d741bd21b19863f8de84ad887a032f4056a4ceb7579e2b326680ebcc15893225131,0x5eb4dccc35cfef5a6e661ae7d7ad37330d73dbd59b9ba11865eaa8a69bcff2f55452ea67f97aa71035738cbd330e1ab18231,0x5ef0e282b9fdaf766e6618fe17b42b126480cbd8d5ea2cbfb5eba7828e4c36f5a77c638e7f7ad3bd70c73dbd69b9986c05b1,0x6094b2cdcc46f04a5961a69f78136e5220521c0996691e8d5e008ef5768142fc05ea9101c77d42fa98c531bdea163484ba31,0x609cb34dcc47304e59a47b5018272cd23d14fc1396691e88e609cb34422a0304e59a2110058272cd1087f9c1396688408eb1],
  #[0x60a8dd8868c330505c06e62398277ba37311cc139669ded40609cb34ef450704e59a77a0a38272cd373150c139669b988f31,0x60dcde4ac445706e69056222b8362ee37311cc1a1a415888ae0acd20acc5c305669056222d82b3482b1115c159a40860df31,0x6100ad46c1fdf07e5624c901183e2b11ef803c1f1588f7a68e0f47bc90a00b0784c900e2e583934b2b1115c1c1a4b6988ab1,0x6148c30dc5fd70a261b0006df85036e3057f6c27b0e1824016124ef28969b308856c43d00784321d2717f5c2110f40013831,0x6154dce69e00b0aa6e7004ebb85537330d802c2a9b99854016150dccc31fdb0a86e4616fed85436d3057f6c299851b8c00b1,0x61e4b34dcc4730dacb6a3e4078623b33907dac311d99c83ebe180ecdf58e3f0c076671f0dd8593b38e1124c2c1d9c70090b1,0x621ce38eca1a710cadf0d015f8813df3dca96c3f9a450454ae1fcd22820f630f46907b952b87a3483dc6b7c3d1a41ee0a231,0x6258d1cba0a9b12059846f44588a3b339086ec451d99c7c376224ecce3a1ab1110da7647258880b362786dc43b13058c34b1,0x6294d20ac462f14468e5623178a12cd1087f9c4e9659b9a6262704185d0c3713258e6d82558983a2335171c4c1d119a08bb1,0x6340eb8e41f5f1945503e07118c93dc8e13f5c6415adc10d8631c9116dc6bf18b5927647258bb3c8371a20c559559361beb1,0x6414d0db8e38b1fa69d28cc818fd340948640c72a753aa8e4e36e01c96cd9f1aa6e661ae7b8d437374230cc6995a933adcb1,0x6605e7090e6672c8f2c48534b95f34a6d4124caf19c9d99ca6560ac12f871f29e3de2c134593b2b13ff803c99b683bca6731,0x6834b71b6ca6b40e9303345cf9e18063e792dce4c2f3e652b6716355ce6897384a82f983b39a152c739559ccb40006ac0eb1,0x68c8dccc2a00b462c44616feda313733207f6d189b99863fb68be974dc5fd745e61900c6dfa1c8ed7d20fcd09ccf86d27a31,0x6a34e14ecd6874e4690766b43a723482f4b56d319d99c6af0e96cb356f047b4aefa01bafcba3d4ed2cd373d1e96691026131,0x6bbea45f3295b5c267e47f6cfacb341acc25cd581a096f322ea65d7cb34dcf53259a6eeebfa9811a2122e7d481fb966d4a31,0x6d30cccac47bf6690ec1b23b7b340da8771dbd8cc3e493d53ec397343520735f0870e6d2dfaf73738023c6d7a0ac3bbb9131,0x43513b1d514fc72a1a49caa68de839300fb8113dabc056000db6b40bf50628006db456aaf01580036cb6bceaf640001b5072bb6107b000da619ecf7ad33d,0x44386584e10991a621c2ae1de84c8d30fb2063ef9498fb87d37507cb9cd364381509f2e7757821bcfa2fcabda4b10db7ca49052f49486c5b33ad537590bd,0x4ced0f923d4c124e618f566e678f2e930c3739927ab96e95fae840026dc0e4938359d59672b66408b8500d03ef8913d92b348a1107c89aa763aa29f8e23d,0x4d3d1087a1e1d20269e88290e4c2f0d3476043d712711f9a0d7a9313f3c174d05bfe631f9df5267f0df0f0b944f133f1ea5eb2907ea99e8c43e5948af03d,0x4f7e20ce390ca5d679708aff533c7fb3c410f42a51a14b9dec13966ce8a2acef609cb36744fc673f5d7366bd4b493587ad7f438b70c9a80f53c4a27240bd,0x502c4f4e10bcc54681627a70676672940b13d3483b3394a022409a41788594f8d4d1bd09247127bf690f111190e13df884aec4de9a69efc421c7a6f4d33d,0x525e8f9b34dccc3288269e5eb5812bb41740a3462f0adaa064891d19c10a7502e450d20bc63be8172286905e27e540b9143482f1151a05c8a1a4178892bd,0x57205fc3c6cc2b1ab1ab60d70b220ad5612bfa2818481ca9e8702a13e5a7a53d67e00911e150e9eb3ea0488f0a874bb9153482f1123a4d2b729285224cbd,0x5ae5badbfe631f52d66ee876685c71d6657336665ec7d2b328f287a59523fd9907903ceb4a9a6c3071d5707652e36043473d73b2392aec3f53e8cef240bd,0x5e2ea5eda813c556ee4e5a5b8ecadbf73cad775965aad6b9d1d2dba06bbac5cdcafd734351d52e1ef615ff0522b370538eaba3b1973b7ed712d712806e3d,0x5f9adaee0295cf82f6a798566d0101d7ad37330d9a473fbd69b9986cccb9fdeb1f268a5d2acfaf566e6618e852e97931412cd283150bc90a0af11ba8a7bd,0x612cf2cfb0dc688b093398c50ff678d8485276b5428526c241e5b149863f9e119fb8f08dc555f066c747bcfac71f82b3483bf8dd4fec159a41dfb4e27f3d,0x61e8d20ecc5104930f46905531c27eb8620b73d278e7d7c291e598759cc11e135b9988cc35cff09a7966e711a7d784d3caa3c593a21c261e59b9d13baebd,0x6312008dce891d771867966e6c06ebf8aaa626cc3b296dc439ef31ccec434e1fcdf0eccfe84930f50ca76628824987a3483b3ae9394c3d1a41d98a20aa3d,0x66e234cad676602b25429a7467054299299113a338214dc8ca059a417883fe386164ecc5144931ac6ec79261ae7f8d12b31f150c9a4c67500b6bcc6298bd],
  #[0x693aaa8c60b34dcf47a9f459a6ee631a3d4ed3182fe373d1ea769669b998568f5308b34dccc634750467966e63a5a1d9c661b364802ce4a79be62a28ecbd,0x6a71fa0e14ecc493536ebe59a6e6239a9b75f11c2fe373d4dbae9669b9a76ea6cbf9d7cdcc4734e4b4270a766729a671430c43b2392d27a1696c9d94b8bd,0x6acaafd1a108ead355d0189fe562c85aae80c33d29464ed563be8f0dad11c6ab1df4784b08907552d8261ce8678daa690e4039ca004d4fa9096691022a3d,0x40b86543c060ac4e00a0443361e0315621004001b857f4007458815000dbe0cc91d95e81a8006d4a5a8d04be99500035fcb8500d03ef88001add5232cd37330a000d6dd6e159b39c0749,0x5092a88e90cd25147be7dc78b2f87c2fe567933f6a01eb82d5ed7e58c006ca6fc36d9a8edc3f5ccc3f1f49a454ba1f42fc1f2e735e69cf0fa0f96ea53e73920e87c0ae07b39b24921bc9,0x5c08e90cd07bd36668ed72dd6dfe1c8fcefa96b44d86853b338f7d5b599a91d99c72174b9587d965d59ceda565aea9369f4e2e12766721540ad5b7e6ce37330da579a81d99c7a6acda49,0x61ee164d20eccf644930c76330f8f1e7d11b97b9a7a3cca0a5bb824bdbd5d9e6159c089cddeb0f2de529ecf92ceef327985631788b67fd76a72e2bf98463712bb819d219b0d8217cb9c9,0x6a36aae1e8d20ecce534e72391e06905e8f0ba304650a356d707801d07b739cf516ca3ad5672cd918a1ada2e9ff738108e1ac96700aacf96873b7566f8650969c421efb5e1c7a6f4d349,0x6de6dead2ce14ecdfa36d96ff23463059a6e7b53b383482f191b4fcda8dbd9a4178c8ea7e6c5861e80d3c69c17cf53d5dcec456e48a35ba9a81077029337311dd4748fc3d1a41d99ca49,0x4cfc772cd87aa1c415619a67a9e430c8ed32e160f9b33d4ef0b65447cb02447899da1980342f0598aec3ac7916bc37d652cdc96e19a1ee2b61eadda2bc86a923038b575a80d474054675f80f37bad406a39ba9fbaa55,0x5acd0b8d48ecce39f665cad2f09c79674e62f6446df6048843df3d7b44b4711fae407707946c5938c18a65526d3a9da0c5fad618eca8dafbe88867e3ba0ae3d344934f0fe936920b5b4a79ef9ec5a1870c42b513f455,0x5c36134f2e90d8866bc471cfc0036c0048ed822096aca36fa001b12aa1918a3b4ed2fe373000d4eb3149ac789e5c1303f00064b99c169e4bdbbd4d1bd00031dc228f9e04ca8ea3954000188287d4dd3dda560d99a6000bc0baa0c2affbe095f81c61,0x186188b8843d7aa33df3b33ea393000da5552da4d50b8d3afb709b980069c208ad56229b70eb0e3e1b80034361da7e07c4d5b1536b88e600187cb8788ab453df3aca7038f000c2b3d74269e59b99d318c1f4ed]]

private def sprecord : Array (Array Nat) := #[
  #[0x9003c1cc003ef0fb2bc2007000e1cc0006f0081cc0016,0xee18e3b4628ee18e3b8638ee18ed24646421912c00416,0xa10721f40d13c426670632921884ed0973118c3b86396,0x1cc0029ca44d4cf220121c404220124f108cd90814,0x21a0ecae4c46d312cce0458e13a2380dd0730001d00096,0x5cc186d6461b58187b586186f00a2089d0730001b80196,0x4b8187c5c41db810d6005d8694161a50359310974c6196,0x4b310b2d45dcb618343461d0e186ca45de5b17b99c6196,0x32f18174861b571872dc61dd31872c841cb410d2c84196,0x20040760841b27177728605cb18373061ba110cca05d96,0x3428104e2e2199472f81f92007a10414c8a036910515,0x4021aa1f410d106b78c5fbc62fda317d000bc83d0395,0x1ae834d741b488c2581061ae831604186b2099cd0295,0x320850207aa4101f585079ae1b0d741ceb86de886115,0x6a56fae61c0395700500ce09003c101c281f76250cce96,0x67b1678c0994a725d8a5c04996fbbbdc0397701935c016,0x7096fb5adc0737701bb9c06c96fb5a9c076526bbc1c016,0x75026bd549af401f3d1859b982658bdb96fb7015b1c016,0x6f2701541c04a06fb8a1bef471f5d905a3e72672ac9796,0x70f1f3c3459ef37015e89773e1f3b65a56332652a49716,0x4ad26af489abd226bce09ad7326bd849abd226af4c9a96,0x3d226b5f49aeb126b8e09ad5226b26c9a3d226b8f09a96,0x63c26b4ac9ae3b26b8f09aeb026b8dc9aeaf26b2b49a96,0x62a26b7bc90d7526bd8c9aef426b5d09ad1624346c9a16,0x4a825cc0dbeadf700c0dbeb036fab7dc03036fab7dc016,0x304700c11c0392701929beb047019d87ce711678c89916,0x57c26bcfc7cf071678c49951c6e4c11c06f17018e9be96,0x3036fb9dc7d75d1698d499cab25f2b89abd326bac89a96,0x4aa25d9d47caf06958d09967825cb7dc02df700c0dbe96,0x62c26b2789ae2d26b8b49ae2d26bc287cf05166b7dc016,0x49c2698b49abc726b2789ae2d26af1c9ac9e26b8b49a96,0x62d26b1e090e2d26bb889ae2b26b8b09ad7b26bbb49a96],
  #[0x6df6f99fdbc1066fc415bc9056f34f1be5386f0419bf16,0x3804aaa5b538257c15bcc15bcc11bac15bcc15bc94,0x7f6d0b09ba1059667c9bb9f16e9b5e5a2999664147416,0x266591ee58c1526266591ee58d912b56cdfaa5b594,0x7366efa11bb87a012415260e03742665907a6ce4152616,0x419bf419bf415bcc19bf419bf384e8a66592665914,0xcf6da2a5b590696da265b9061de384518cf6d83865816,0x384e8b0e5aa59b4c193330e5aa66595953a570f614,0x6726f927dbc1066fc415bca406f8899bc09604a4193316,0x1051d03804a915254381b79056f39c9be6646f0891bc16,0x4ae26b4a89acad26b2b09ac656f7d649ae3626a611bd96,0x1046ea411ba9056f2411baa481d68b04e42c2590649416,0x381b7c5093414743818d4549545093415bcc15bc94,0x1056f2419bf63d26a7e1bf3d226a414740e06344549516,0x45898385b8c1877b8451c5898385b8c15bcc19bf14,0x25d2630b4964ae26b75dbfe3926a61dbf9061de3845196,0x20c3bce16708b1304549520cdf9056f3300f691c5795,0x3e825b0e094ade6dcf99b849a6dd9c9be6646f04549516,0x7531cf69c73f2a1cf4884f52112748049ec0126ad89496,0x4a124b0adb9b796ed27c9ac9f26bd31b99876fe619bd96,0x4a66ed28db9b741c1c91bb49d6e75a0705901178b89396,0x74f6f50404b6866edc00703f2116eddbb4a224add07016,0x4a524edf874f4b6f5a15bb7251d3d604b6a22572909396,0x2b724b2b89acac26b13dbfdd56ffa4874dd012d5c9bd16,0x53c382831175c127adc92d6e4969e1c14188bae09395,0x20c999064c68337e419bf4c03da601ed238af91c5795,0xfd8d4bc1a52ea694ecdab0fd8d5495a53761c0dd47016,0x31a6ad915a50fd66abc1a541d65cf8090d2f5dcba17896,0x2fc50b4bd772f0694bc1a52fc50ac0541b00510ba9a516,0x54761d90d8764461ce357135a61f94490dde243819a796,0x623243af52438f4f4e415964c5933119740961ce392396,0x5f661cd3da558a1b8ca87ee5224344c90de7242d398716],
  #[0x23b0050a628ac34462a29440b9d9f646c0b405e24695,0x2d38cfaada52ee6946618203c912292151586703f23c16,0x17891bae1428cc87098d8215867049e0490c666569aa96,0x3b26ad7dd875f8695a29a0a205ce51651a2264771da016,0x351694ad56718c55f075975fa6950759720c802a323116,0x3935dce5177df9694f8090cf7694e59431ad9248b4c816,0x3b26acdb57fbb56acec9ab31a6ac939a56bb50ae454196,0x5712433894dbd5534dad7f36d5ff2f490e076acf514e16,0x3e02432c5a56ac23380c8ced468398d918e26a4385a016,0x3a5243801a520e0756ed41e0a5dd82d77b4f6950759716,0x285617521944fb6167a45010c6664298a10c6664298a16,0x4314bae786fd9750dae94290f5d9805a52ed6946984796,0x756243ba890be11fbcd0867602436a8d5d9835b6a54416,0x4f05dd3d977b0b6938f9a4ba62433858765c4ed8457996,0x52c50b6f141d314ecf3c764f05e73f178c6c2431bc9096,0x6f724392490c96243b9c90bdc242f7c90bde243ba09096,0x60e5dd7d1a539d1b8e807c39d1b8e7c763e21faf8c8a16,0x5ff6957e1a55ae6957f5a55ff694d41a55fc695ad54296,0x6e32430759718b695ad942e0f5dcc7568c335a6939a516,0x6790f01b5a549021f0c12e41a4b6939a522e65d8989096,0x3935dd82178d256950c52e41b52b0c968c1c5f7d045916,0x641353825775af6954b942dba507469a53a8243461a516,0x719167831b26fd355900d46e123bb848ecf8233af0d616,0x6d869b7fda56f6243975456105e5d7c90db069c55d9496,0x5f8694c4d972d48dd6c85690e69062597c2a671d446d96,0x6056957fda5515695815a517d9237d5a56b750ad51a516,0xb34cb9e859f1016647a376b950b7114cd996bd80c8c96,0x2d28dd7fda518b694b4a377441f3d147c92680fb054396,0x3064ecc2979c97242ea4908fd66bc3859d15695c2c5996,0x3064ed9d07630a5e6b9d78e6a24388090e475dcb917796,0x32a1fad8890ba3242cb47ed5c218e9c90afc50ac054196,0x61722979490d1324387890e1f243be486651242f186e16],
  #[0x6ec242f9085deb64b61c6e7571f167c6e5b41d99647e96,0x59e1b98507e8ad808296160e06341e22ae242435bc9096,0x66c24234e080cd8743859c5dc2435bc90ee4242bd58216,0x52468756485ba72431dda1d5a216e9c90ba32425519316,0x59f1b98507e8ac4ae2795e3ad243448908e06358909096,0x47768756485ba7242551938d24ec3196dc982423859c16,0x65e20811a17c6a21809e12d5820956c7eb2d1fa6d9a116,0x2f169454e49d5602c31cb056402c46df2d630c4cc08616,0x4681fb95962c671faae9564681faccc8a2aa22eaf97d16,0x32d2476983d66f242c7c017270fedb00136a0beca87e96,0x798bd88c90dc824260c6dde163cf6090d512430bc5b16,0x3af2435bc909cd6356806e4401fad9121b6354f3fd8216,0x66567f509833dd24388c90d6e1b6d9d2836657fa0d8e96,0x62324282521a1954ea998f2ac60988c90e6d242a998f16,0xa8775e490d871b88e853a1a0ed88c90aa92252188496,0x61923789490d132436186e6ca1d987890d861b9b447d96,0x2434b2861543376083818d61f2436746e5c11f184c7e96,0x5c51f6da528b184fada16048963e7b58fba32428212216,0x49824344890aa663d7147dc6b2431c090eae242fb46e16,0x23c1536706e2964817007c2a92258487eaa55f18608d96,0x4c62130383b46d63d5018f3622433305465367f1b58f16,0x68124202a1d9986083859c02987c8e853a1a0ecaa19f16,0x6e6243a7890d1424344c90bee1b94a0764e51fb3e48a16,0x5271b94a47dce51fb42c8f5861b9c207651224344c9096,0x5bf0cf8547ed891b970c7c5a11b97087c6161fb8688d96,0x72f0ff668015be0bf6102b730104064b759b0ac009f396,0x5881b9734909f41c24187bf2c1f161c6e59f1b960c0116,0x2c8dc4dd5161c23f874905ee2432118366e2438889096,0x5ab1d93247151d48b31c461eb60d61c6e7281b962c9116,0x2fb508cf59e846886bc1a52f06940b2371375458849016,0x5e0d2af069449c7124ce89231a4918cc554285b63a15,0x1e86700723182785a8c242eb450819e520d18661da2b96],
  #[0x2154b51699c1826348dd5a23756a7a19c27e6703ed8b96,0x2f06948e1252145249fc51a120e85659c49120c9352516,0x2eb5aa71d6b82493879d988fd66b0819c3a4671495a516,0x532e9c1059f0c1660e0a4e042337ec8c9db4c07dd4016,0x16a85c3261e8fd8d63f59a8fd8d5cc87e9df5a94c1a796,0x1104fe3416a0fd66a3f59a8fd66a446031108259196896,0x2f06952f1a50fb92cc1d42ce35dc51d782ec65c4452f96,0x30750b399771475e0bc9a52ec65c51d782ef694ba5a516,0x6e023a215692e6358b8cd49e10d2b441f1475e0bc9a516,0xfd68ba9c6daf469c3ee4a2e16c9bf8d5510351b808e96,0x15f66a579a5d17669a986daf369abc1a5308514c257916,0x5e0d2af06957834abc1a524b23efc50b7834a3f59a95,0x7061679c0598933a2c15af15d6017f88c88492abc1a516,0x703166575805fb2322116843d1f357c7c8bf4cc2fd3316,0x58a1b8bdd868c75ae08a4e8c85b20763fe51243b689096,0xff68ebe5968f865979c90de724228e442c8563c098816,0xc85b394490e23243159918c65ac3de360c85b2b296796,0x58a1b979490c722432e4908c85b39ac90ab155aa418616,0x6dd242a098433b6431cd840e16743818d8e19003822f96,0x5e724827814d850ad9408a65f2183202689f054d358716,0x4c362b77490de72435e090d8d1b8ca87e8f968a31c2616,0x3c61b8ca87eba62431a47ee5f21989c90de72437989096,0x5861b9bd47673b243a7490d1424389890d132432ec9096,0x625242cac7eeff22949c6e5291f73947ed0b23cea89096,0xf98d4c881bddb23779c90e4f1b9cb47c5e424379c9096,0x4411fa6146ddea2437a490dd82463f59ab20004cc08296,0xfd66bd08885e52435b46dddf24379c908fd6736386e16,0x5e72428a595eeb2436286e5e724379490d62242be18e96,0x27d12c9f44b58c2457808fb352223859c5e724379c9096,0x27d12cbe18eedc243b7090af863b23c889b51d26d47496,0x4596828ca510c68721ee2b82293a3859c0e18f3b709096,0x50354b419644fa63afc18255d63a0f24637b556dc95316],
  #[0x4284a86f53f26a588f6486370482db93c50a4834212c16,0x4fe6083859c5766079818e82784a3859c0df5e8a25a096,0xc708e67984cfd117d6c3b89e046d159e84685e3859c16,0xfc65832a1b0c75ae3863c8e294041930105829ce45596,0x442bf4c85b270c7727d5ca0d03105828634372da1f95,0x5e26471f53947c5303863d4e75c037cc20c734fcd48a16,0x45768317d91c7b5310b9a0c59683525a0b6224378d9196,0x20a9289e56870b381e22a9c0c68e08b560b1e31a1c95,0x2ca4fb822db859c3863dc19303196aab6012961314,0x2d61e2a15dbde2e31cae4ca19721616e95327a1594,0x18ee409e76c6343427a1498ee409e73ee2ac5b695895,0x1955209bd539985eb6c64206b81a39e2989e956380de16,0x382b19d85f3bba416e13c56441dde1ff563049c52195,0x1ec63f479291fb4faa918f8938e21da2b9f34a47c14a16,0x1331c4c381682a4c26609a1a4447b8af05a4385d5595,0xd9325215830c3816266100c386a266269ed63e02e2596,0x53e60c7d470bce1c241931a7c1167904622b63e6618216,0x70163f5018f6a960ae655653655351948d4160d50d8316,0x2c95629e553262520bd983a63609b498351d48b5153c96,0x1b062c7b8223dc571ee2bdfa9076f4f13caa698d8215,0x12b84e3859c0e16703818d0e18ed68e510c687208a4e96,0x998e21ee2b97a91fc99830e190921d8f17690627a1496,0x70b38e1671c274760c5ccc717a5473300dee0293,0x5ee475de435d642384eab60c6a995d362263859c14,0x2595c1e951b84e8d54f6540c7a99669f9575f24794,0xc687208a4ea3294431a1a54260c1e8048e13a2360c596,0x873950383b09e2788c6510c687208a4e8998e28ca5116,0x1aa609021831423a4504e60e13a23859c0e063424ce896,0x452742293a2fc1c162109c31f30e844633f208e1095,0x19b0c0e16707149e182248c711c218901149d8d59815,0x469144ce5b4672da2015b31b140e18fa0c46d34e0515,0x23d83ac3a110e98d0020e70c6958379d20c677395d7416],
  #[0x45f1c2f5609b112193e27c65288e1670bf4a1f6e5115,0x6e556e5186b84e7c193330a0f26638a88f1aa56614,0x44ab2e23647b82416e13c33ac76ac60934aab6e95315,0x2264fcc408b41521cb65622404aa88991a3f6828899196,0xe16703818d19362411a1799860809e128e0635a2d2a16,0x9f57231c239a711c6618209e046a2986b3c65b1d18696,0x345b043c8d4814e237cc20c734e3657e0c85b208a4e96,0xe16708a191e8c4a89a9626de218419300c65aa3859c16,0x1064c03196a8c75ae3859c3196471d584d5468231d6b96,0xe0634419300c65ab305388df308419300c65aa3657e16,0x3196ab657e41930415403196ab1d6bb8451b603a14,0x3312193148209f04c1f00509e5682795a1064c04154b16,0x4f22bc708f3c08f1cab4f17e2784b8eb5e795a93,0x32c1fb5fc7e8d85ec434888e167031cae0c72ac46df016,0x4f229c708b3c0831ca8cf17dc68698cb56795a13,0x46528a7a6a473b134187793cd80e16706c07431ca895,0x11249a20561af863b72490f3d24344c909566341ad3716,0x3b65892006de8363bce890ee92423a18e31e4870315596,0x21655744c90a136341ee2b9b066337d910e062cc852816,0x4341d860188ead60725490cbb2432ec90abf6628252196,0x2110e67944a40b1b8a510ac3f1f12487ec93237d886e16,0x5291f73907ed0b23c9c12199753a9b95399860879c4f96,0x6a81b8f447c570242f246e3c51f8cb87eba924349c6e16,0x249162252411e91423818ca2c136486408e06310788696,0x41525415252795a3617b415253859c3859c3859c14,0xd80e9b94908e16703859c0e167010e618e06343818d16,0x4154b3196ab657e419304154038a543859c3845194,0x591b8ad8048fc1f2961366ec100c8a882a4a4193015,0x2c8dc3adac0e063442c8354260c34e051298463361816,0x4822bb859c278beb80fa2381ec152541525421ae14,0x2b810c1149415264a201c1877c1877c1877b845194,0x21641a9a230869113818d216418c72a2709c94193015],
  #[0x278102d42c419303818d3818d3859c2b810ae83214,0x2795a41877b1c22b643db804ab804ab859c3845194,0x415254152531ca8a7914b84e9b84e4c61feb611f14,0x768c91f61c2fb0e141877bc8235061de8225a8ad9015,0x3c81b8f407632d1faccc8a46e2431c490b2d1facb48216,0x2784a0ca6116e92027a148e1670ead9c3c21b9b387c16,0x18e573f311a708a324e3913c4f10d22286911ab18215,0x6f984c734f901267c136ec1bd5895bebd3124f93,0x4fe371b1473a599319b1b78c0b18d33196ac3c8d14,0x4888e37c86d8ea676e8c909134ce2bd6fe252425619c16,0x3ac15ca3ce80e166d7cc8abc156f79490d196803859a16,0x384e8c25aeb859c43488cfe553859c419303859b94,0xc75ae6b991e8d4a89a96219f6463859c1064cc4193316,0x26a58837cc20df5e9c608631b6551d98669464752da096,0x10f235529918e26a39a52a3b06a130538e906a6a4da096,0x9e04631c23a445829180e8c708ee0d624d25562d17696,0xdf0de5fc3f09e27827811ded209a1c091228622781196,0x15622918b789ca3172275cd73a795a8a22037c3794,0x6604314c5ae2e199171d708af60457742e44e1162115,0x67c0a70dd6f3855bc2609f14c5aeca8820c12bf3095f16,0x5d760119dd8462de09ca304685e09e12da25ce3196b16,0x6cb57cc31535d921871d6b85c75c11a218c75ce2795a96,0xc75ba70c2e8c12be2609f5350634d00725f2ee09e1296,0x9ca343d7531825b04af944a809ca3144b814cba94,0x18eb5cc75ae23389c355f18eb5c9e56a29976188d715,0x46770118ac827277409530c75ae3196b0462b211a2196,0x8d10c4588463ad73196b618a98c75ae632d6175d195,0x5d30c118ac827277c540768801c318218c608611a1796,0x6aa062174cdbbb062174cd8de0dc37c378de0dc37c3796,0x27277c58070c65ac318218462b2174c30462b2174c316,0x16b8325b20b9178ace2e0c48382c46a37d323cd1559196,0x1dc0207741e1fd210a8c802a7210a8480460646cd98216],
  #[0x39b0b6a807f222646ab07fd690326f031d0f02163c3096,0x1fe2267f085655588a7089aba556a6c855f0206f688196,0x3822271e8853d7207594813bc06bcf0401ee06a7bc3296,0x272036b2d55a6a5887f0854ef5891e4853bc06b4444016,0x4792153495500688c5bd7209e568b25599c402a9416396,0x4db58934555beb28734cbccd8588ca87e94b5ab3417096,0x383588e0d6238358852d6ab2a1fae0889cdc287348cf96,0x4f30aaf00b3cd643aef8d243b5c135d624de5c0ef91796,0x269556ca87e9c25aa7f0850c65c82795a5815c83196a96,0xc60943196e1c30b89ac1b2cb026b30bcb9a589a556216,0x18cb577b556632d53196acd4b10c65aa4f2b443d7495,0xde30e378c2cee027350098c62bc318aba695563196a96,0x595124f2c736bf1209a4098c65aa31820bbd06cefc1b16,0x3816c3d204ced5158c594ff4913acd0ddb7a6bf5554f16,0x1a9124698479e91407fdaf8938e59983929f53ca2c4916,0x768b0915b122a6406a048f5a1c86f84e9a812510c0e16,0x20311af3070c6416bc701399f132cd9820e1146e712996,0x53a927cd1c3b28e170008b8c061e61310208d8704c15,0x1064c84187bdcf1db2094672913480845461646a0c4596,0x13cad08b59435a6e48d5a9cec4fca1ca830eff587295,0x5cd73e05a0415254113df4488ed083415254112d14,0x6c563acf59e83a914621379865045bd7216f5ca1b14716,0x5588aaad8240a6080ea452055ca9e9a942467bd492716,0xea450ee4595a5295daa1ae0780e0acb5a03845194,0x7522a7a6a559b1d15607073054558881cc4115a5295,0x74e1c1199478663ce878fd71d1ff69173170603d708e16,0x14b5aa52d6b1378a853d3396352c52d6d9515f96dc9096,0x3a3242ab1823e51b8f107dc411fad708f14f4c05894016,0x34a608194df16756006e2f33e14b0919ebc31b8cc88a16,0x48e57b2297bba32423b19c00089701927e621c14dd3e16,0xe16783bd9c01a327349561528eb4998540749f1194996,0x3ae242e8c90d77242c487014a4d2525340933a2384eb96],
  #[0x1586765619c61b242f0c6e32a1facc08635e1b6e116796,0x3f10e10919ea5e4f0abd8214f4c0589406be1b658d4b16,0x33e14ad758eb3e14acf59ec7e49d0919eb3e14acf59e96,0x1a5116ab9820ea3ac3a8eb0943b0220e842467b22d9e96,0x33d67acf59eb894db9f94bc2652f4ed4b8ef6703859e16,0x2b467affd2742467b08c52eb30eacf59ed5363bccc9096,0x47f49cd2d8eea41e3a604b3f73b55842733a63aff41596,0x6db2430919ec2467ac8d36ed052f32852f1a67b745a096,0x34454116150c631b5235acb3d605a6c52e8e0eba718e96,0x3601e3000ed65412d5784b42714ecf852b7c1d32315016,0x37f1d3a8c78c391e5cb87a4291d5b3c7a3871e30841616,0x4044d8ff815cce1d37c478ccd1d358078b801d3be07896,0x5c6680419301055003196a8c75ae26638e8f12cd318e96,0x1b16703859c6994df751415d64e19cda053f6a4a8a2b96,0x1064de415251054942795a08b595a699e9b21543859c16,0x1db4c07dd401f84c47a19c513242a15858e16803859c16,0x19a12d6286e712243be890dda22979c90a826103f99c96,0x72212dd28380db94f5f890c2567bd5120c942426684b16,0x1816703818d01b8bcaad826cc49fb1d3e2b467aacd8e96,0x71f6ae5c58eaad1ff32c528ec670e8c90aae608d559e96,0x6cd1d36d874e6112ca1045e82117c798e80f8dd0615116,0xe16787a05199a12dc804599a12d55c705571c1c8c7496,0x5b90d16582d60222b0f88e2b054580c8a92e6703845216,0x1064d4415408a95981ee2b9064d4415409198c1bf02c96,0x7622e68d372f50ae7e87b9c321ce08bb2e0599043415,0x496711e91448326b31d6e9c2cf0778c2fc8ee7687a95,0x1061e0318250c6096658459e9143120f207b8b31784596,0x5bd0bd2f82f5b31c09993b92d6803804a9345163845896,0x18cb54c65ad31b044152513cad0b55c682a4a6618215,0xe1670661824ff609b19279a063a7499c3a32424193016,0x6c41c19a0701064cc41931cfd116384e88e139771da016,0x1064c43859c54260c419301055003196a8c75ae4964b96],
  #[0x50948341d2c50154b415643a3242561a21064c04154016,0xc75ae7564c0dc94d3f4458e11463859c370482c713c16,0x4ff60965120a8068d5bc909064c06bd959064c03196a96,0x1064c04154000c8a9835a611c8c8350210bc0cc4de5496,0x3024f80062a5fc6943859c56601a6ec306042323818d16,0x10d2224e15226463b7b08092c8e64be4d9d3934bf92796,0x3781c0dd4701064cc4193190d670e9c90da820f79c9096,0x1c0c6b14932b3465a6191f70c113d30082a802f03315,0xc62a6318aa12a8e24964ba8e3eb71da00e1670605a016,0x1064cc388fb0e0374384e8a6463b4f446095044384e596,0x1a71165619c54c1c14000650402ec444b5e82427405196,0x2c084812e0443c091538701064c0418779ab116c904b16,0x2614bd1086f1064c7d78719064c9059233751c0c3c2416,0xde3064c605930835381448c008c254111064c64152596,0x7431c4415261064cd05c712654ea41877b70482378c116,0x69f1bbb0c701334de4187790751a415261064ccbfd2796,0x3ba060ee41c6c81d359c703c31b878077d441bbb087016,0x50c1d2de07014f4c1a4c706911bba80701d91e64193016,0x1064c04147474d1c0418779064c1534701064c04187796,0x1064c035021371484419308314e6534b91064c3a847496,0x239190d4088869116607ff18905064c083260538b995,0x2595c1ee2bcf4c04fd6852175cfd684348c3859c14,0x33ac74e18fc7045d7499c74e4859d63aeb49aab07f95,0x334258e1670700957a19c33ac74c608263043a38fa95,0xe06ca0322a19b95c47232233010675ad54f0914b42416,0x2886cd46474cd3662a4141c12b62701070b38be9ad95,0x1b3451004f28bd29e931e00f244c40465e4b1a832cfc96,0xdf335938678f446cb3dc120d7025e5de97278cb39ee96,0x377bc229e08fa38e2ecbe0f13623c0d8451111648fe16,0xfb3e63f4e30fd38f47c585231740d9e101778e059f416,0x63f0f8368d08b93f0234f006a4770d85c45b1123f4e316,0x204338b32b0b4387d0cee8cef34cc71e6d1a05a5c495],
  #[0x2d02816b469e481a6af11845010ea04584ba1740151896,0x4671209dd9846732131c9027766b409fac62f16b01916,0x277be131c90277be09df4ac32c53d44084671209dce96,0x356442af4b4abc34a968b623e2ff9683153928409dd116,0x4da28aaf1182bc34b3a91844b460d21184f42d2af0d296,0x43a40104cb0c023b4788ffe8047914c66da50f2b14bd16,0x32545afa500ae53be0add300b7500a5cb4053bd3c4f916,0x4444788e4d14e945afb0ef43540312916b263bcc5d0096,0x53a2828ec5345419a025d082972b1391fb5b4788ec5316,0x124468166000a07c225cf58d173103c4bcc71190881996,0x5ce1ad1346cb463c44911a2760f84e4d904d708119cb96,0x69736d00ced046712219f733f3b4149cdad87fe279f116,0xb752045f6a863fa3643dc4c19e0a5f600498011e5f96,0x5acffc9e7c86315b0b5e89d2efc2b76c233910add395,0xc771a279cf4d5464751fca587f0a55fe2db7a4279da96,0x6afac14793fda16125ebdb8fded87fedfbcbb6de915,0x13c08c277adfb1e9638d784ef7c277be7922713df815,0xe54343990c0e6433008f28c72ac26ce40d90f69dc3896,0x45d3ba119c488c97009a6084797c311e509b3903990c16,0x8ee30b50b0233892e11bcce4e65644009bfb2c5f895,0x8ce3a6d296163c416dfd16e8e45e75e13b9d2791595,0x69636c3910dc112c9115014023b40b9ea07543e0b1f196,0x1708dce33684ea2a648e0cd853254314c79b8105e795,0x23b8b2c786a12e96a5cd59eee54381af4f8cda13,0x4521aa394648e0374384e88e13a238cda8e1146318ad16,0x1b21eebc4602639c115fb094f300c790163c33d86515,0x1e7d401caa8452a431c23c112c8fd0f40f244e23d1296,0xa5ca025d9025d00a5fa825f35d112055ec921d514,0x5c758a8ca5c75b85de3d978f9fa47734a4b692,0x477340accb0467063c9132e27b5c6c29ac4444170cc96,0x27c8b0462de233977389bcb615c4671081a383c91315,0x224126643a8acc8949cda7915a49ee11dc50add314],
  #[0x5d74631c238c708e119c30462b3c4c1789e0461c80416,0x44945cd1d17268028a5c6620700dc501785d30d9f42896,0x27531c9d0cb82597aaf10f1b70689a00a2bb3473a11716,0x4142c9044b238a2c93b4cfcec4413accfcd928907cb216,0xc72ba2789eacd271300b22554468d9edcdd2d14cc2a96,0x20079606017440ab4e8e69b0630833813c189fe8b315,0x6a4347531af250d0048cc5aaff81079da09da1a0e195,0x1ceac547de17cbb314a69385ecc529d3d8d13151a95,0x7e5ac643b2331f1964fdc3a7fad732b2ba33111f995,0x65847b170ed34014ad00528ce7262a9da37d05ace44b16,0x3ea37a0c1e840d0eccfced46242efd4ed3153b511d0b96,0x4cf150fe4f572b156ff0e2c122cae1827db50a12fc2916,0x20a77cb81e289a05cfe0edb5f16ee20283423b7644fb96,0x358709cf384e59ef8289b39852a1b12db08a594cdb95,0x1c2744c72ac798d23cc691ea360f31a52103b728f815,0xe11602bcb18e1397c44471003b89441228714a384e796,0xc529a384e88e23ecb74f0cc8118724f68e13a9c844c96,0xa2d4b1c0785b74a948120c72ac2c02a3730193c84b16,0x109db92]]

private def spLookup (tbl : Array (Array Nat)) (i : Nat) : Nat :=
  let block := (tbl[i >>> 8]!)[(i >>> 3) &&& 31]!
  let w := block &&& 127
  (block >>> (7 + (i &&& 7) * w)) &&& (2^w-1)
private def spUnpack (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, x => if x ≤ 1 then [] else (x &&& (2^w-1)) :: spUnpack w fuel (x >>> w)
private def spLin (i : Nat) : SpareParity.Interval :=
  let x := spLookup spinterval i
  let cycle := spLookup spcycle (x >>> 16)
  ⟨x &&& 255, (x >>> 8) &&& 255, (spUnpack 11 9 cycle).map (spLookup spedge)⟩
private def spGetWitness (i : Nat) : SpWitness :=
  let k := spLookup sprecord i
  let b := spLookup spbinaries (k &&& 2047)
  let c := spLookup spclause (k >>> 11)
  ⟨(spUnpack 9 8 b).map (spLookup spmand), (spUnpack 12 9 c).map spLin⟩
private def spareWitnesses (ids : List Nat) : List SpWitness := ids.map spGetWitness

def unpackCutGates : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | fuel+1, n => if n = 0 then [] else
    let w := n-1
    (w % 4, w / 4 % 8, w / 32 % 8) :: unpackCutGates fuel (w / 256)

def unpackCutData (base : Nat) (words : List Nat) : List (Nat × List (Nat × Nat × Nat)) :=
  words.map fun w => (w % base, unpackCutGates 4 (w / base))

def w0 : Nat := 14757395258967641292
def w1 : Nat := 12297829382473034410
def w2 : Nat := 18374966859414961920
def w3 : Nat := 17361641481138401520
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18446744069414584320
def w6 : Nat := 4042322160
def w7 : Nat := 12297641735351828480
def w8 : Nat := 187647121205930
def w9 : Nat := 18422818335611355050
def w10 : Nat := 17216961135462248174
def w11 : Nat := 9838263505978427528
def w12 : Nat := 868082074056920076
def w13 : Nat := 4919131752989213764
def w14 : Nat := 2459565876494606882
def w15 : Nat := 18432388630850633676
def w16 : Nat := 13889313184910721216
def w17 : Nat := 47851476196393130
def w18 : Nat := 17361641477096079360
def w19 : Nat := 723401728380766730
def w20 : Nat := 1012762419733073422
def w21 : Nat := 18229723555195321596
def w22 : Nat := 18085043209519168250
def w23 : Nat := 67555025218437360
def w24 : Nat := 18377781652132396810
def w25 : Nat := 11574427654092267680
def w26 : Nat := 18446744073709486080
def w27 : Nat := 16204198715729174752
def w28 : Nat := 5787213827046133840
def w29 : Nat := 4278255360
def w30 : Nat := 4289396650
def w31 : Nat := 4008636142
def w32 : Nat := 18446744072277895850
def w33 : Nat := 18446744073692839680
def w34 : Nat := 3472328296227680304
def w35 : Nat := 262705969688302
def w36 : Nat := 18446744071705233544
def w37 : Nat := 12249977906276641280
def w38 : Nat := 14757395255733783564
def w39 : Nat := 6124988953138320640
def w40 : Nat := 3435973836
def w41 : Nat := 2863311530
def w42 : Nat := 14757395259776105724
def w43 : Nat := 281105609588650
def w44 : Nat := 17294086455919964160
def w45 : Nat := 18441958926089912302
def w46 : Nat := 8574984534393648896
def w47 : Nat := 18413248040372076424
def w48 : Nat := 18446744072850558156
def w49 : Nat := 18446744069583014410
def w50 : Nat := 4244438268
def w51 : Nat := 18446742978492890880
def w52 : Nat := 14757395257822316680
def w53 : Nat := 12297829379778152970
def w54 : Nat := 18446744069616700428
def w55 : Nat := 264913582878960
def w56 : Nat := 18446537661876225092
def w57 : Nat := 18422537230001766400
def w58 : Nat := 12297829383820475130
def w59 : Nat := 17216698429492559872
def w60 : Nat := 12587190073825341102
def w61 : Nat := 3684563667122271010
def w62 : Nat := 18085032170105733120
def w63 : Nat := 17216961131453612032
def w64 : Nat := 4210752250
def w65 : Nat := 18446674533894045888
def w66 : Nat := 18422818335600869130
def w67 : Nat := 17510262536618963712
def w68 : Nat := 16927600444109941482
def w69 : Nat := 4293984240
def w70 : Nat := 14766965554206919918
def w71 : Nat := 6144129543616877892
def w72 : Nat := 18442521884633399280
def w73 : Nat := 18446650250148948650
def w74 : Nat := 14757432788391882478
def w75 : Nat := 7378697629483820646
def w76 : Nat := 18378344610675883788
def w77 : Nat := 18446687779573189836
def w78 : Nat := 225176545447116
def w79 : Nat := 280375465148160
def w80 : Nat := 66992066674950382
def w81 : Nat := 10127624197330734220
def w82 : Nat := 18446550907555369040
def w83 : Nat := 868082078099242236
def w84 : Nat := 278159262022908
def w85 : Nat := 18384537154654240546
def w86 : Nat := 12153149036796881064
def w87 : Nat := 12252792698994076170
def w88 : Nat := 14757245141270676548
def w89 : Nat := 9982943851654580874
def w90 : Nat := 12288259087233755784
def w91 : Nat := 18446744072266754560
def w92 : Nat := 17654379923751630080
def w93 : Nat := 18422818331321958400
def w94 : Nat := 6076574518398440532
def w95 : Nat := 18446727516610621680
def w96 : Nat := 14468034567615334600
def w97 : Nat := 14699973487531969536
def w98 : Nat := 17072280789786094828
def w99 : Nat := 8608480565726806016
def w100 : Nat := 281470681787050
def w101 : Nat := 275951648832250
def w102 : Nat := 9570295239278626
def w103 : Nat := 14770906264011328764
def w104 : Nat := 18446726485818470400
def w105 : Nat := 18446744073456906480
def w106 : Nat := 13527405908887011328
def w107 : Nat := 14902075604643794638
def w108 : Nat := 3038287259199220266
def w109 : Nat := 4919319400110419694
def w110 : Nat := 12297829383618359022
def w111 : Nat := 12297829383899119530
def w112 : Nat := 16927554084232937664
def w113 : Nat := 12297783022596030592
def w114 : Nat := 12297829381900372104
def w115 : Nat := 11719107999768421026
def w116 : Nat := 14178673876263027908
def w117 : Nat := 14757395259540303598
def w118 : Nat := 12320347724212513530
def w119 : Nat := 13455272147882261178
def w120 : Nat := 17216961131689414158
def w121 : Nat := 3617008641903833650
def w122 : Nat := 70369817935872250
def w123 : Nat := 70932776479359228
def w124 : Nat := 18378907569219370766
def w125 : Nat := 17348130476094714048
def w126 : Nat := 15914838024376868060
def w127 : Nat := 12297791853048793224
def w128 : Nat := 12297828652328593920
def w129 : Nat := 12297818344407081120
def w130 : Nat := 1084258154755919628
def w131 : Nat := 4294963440
def w132 : Nat := 3689348814455579170
def w133 : Nat := 15728880
def w134 : Nat := 3689348595698578176
def w135 : Nat := 14757395257889688716
def w136 : Nat := 3772834016
def w137 : Nat := 17578661995559780352
def w138 : Nat := 18422818331574275850
def w139 : Nat := 17361641477111808240
def w140 : Nat := 18446556061516125440
def w141 : Nat := 6148914690950186052
def w142 : Nat := 5497853135693827148
def w143 : Nat := 17506321826814554866
def w144 : Nat := 17723342341202247680
def w145 : Nat := 4340410370284600380
def w146 : Nat := 18229445395933298688
def w147 : Nat := 12658122850304700330
def w148 : Nat := 18062524867779689130
def w149 : Nat := 1083695196212432650
def w150 : Nat := 12297829382472990720
def w151 : Nat := 9838263507864844536
def w152 : Nat := 17366145149486297344
def w153 : Nat := 12297817657212313600
def w154 : Nat := 4026593280
def w155 : Nat := 18413810998915563402
def w156 : Nat := 18422818335609126792
def w157 : Nat := 868084281670110734
def w158 : Nat := 18229723550950883328
def w159 : Nat := 3233857728
def w160 : Nat := 18084767257870336000
def w161 : Nat := 14757395255545037004
def w162 : Nat := 17940362863843014904
def w163 : Nat := 17197820544983690922
def w164 : Nat := 768438411859724970
def w165 : Nat := 1080880403494997760
def w166 : Nat := 14757320200119158920
def w167 : Nat := 17361376567555522560
def w168 : Nat := 6148895926524396612
def w169 : Nat := 6148914326164296960
def w170 : Nat := 18446744069414628010
def w171 : Nat := 17216961134384295598
def w172 : Nat := 17940362861956597896
def w173 : Nat := 17216773488341042244
def w174 : Nat := 1012762423505907438
def w175 : Nat := 15046755950319947984
def w176 : Nat := 18084855562397962320
def w177 : Nat := 6510615555426900570
def w178 : Nat := 1083695200249511850
def w179 : Nat := 1347440720
def w180 : Nat := 18085043205308416000
def w181 : Nat := 3689345503322124336
def w182 : Nat := 2694881440
def w183 : Nat := 17339123139398922400
def w184 : Nat := 808464432
def w185 : Nat := 18374966859430690800
def w186 : Nat := 14738254668489084040
def w187 : Nat := 18422818335611354880
def w188 : Nat := 18446462603027804400
def w189 : Nat := 61680
def w190 : Nat := 4557361348983324672
def w191 : Nat := 14757395259237129436
def w192 : Nat := 6172840429334713770
def w193 : Nat := 18422630688490149120
def w194 : Nat := 3674993375104267008
def w195 : Nat := 3689348814741897216
def w196 : Nat := 9857404096456984780
def w197 : Nat := 11577242446809702570
def w198 : Nat := 18446744069666246400
def w199 : Nat := 578721382704613384
def w200 : Nat := 12297829380182385186
def w201 : Nat := 14757395256676992068
def w202 : Nat := 12297829379620864170
def w203 : Nat := 6148909172203540560
def w204 : Nat := 17651002172490708212
def w205 : Nat := 12731870419501494448
def w206 : Nat := 18374967589559402410
def w207 : Nat := 18394107449893519172
def w208 : Nat := 3689330050029789730
def w209 : Nat := 12297904441321516782
def w210 : Nat := 12297679264776069666
def w211 : Nat := 18446744069650386446
def w212 : Nat := 17361641477101322320
def w213 : Nat := 4037079200
def w214 : Nat := 17361641479790960800
def w215 : Nat := 17361641480329937088
def w216 : Nat := 225176545459452
def w217 : Nat := 14757382013288497344
def w218 : Nat := 8102099357864587376
def w219 : Nat := 2497847057451721386
def w220 : Nat := 4957412933946328268
def w221 : Nat := 13892690936171643084
def w222 : Nat := 18374403900871474942
def w223 : Nat := 4629771061636907072
def w224 : Nat := 289360691352306692
def w225 : Nat := 45036683478958240
def w226 : Nat := 18445336677350834170
def w227 : Nat := 13511005043687472
def w228 : Nat := 18446612720724707464
def w229 : Nat := 17361553176610775200
def w230 : Nat := 18085032171453214960
def w231 : Nat := 1347481840
def w232 : Nat := 4294967040
def w233 : Nat := 1886417008
def w234 : Nat := 18062513142518968320
def w235 : Nat := 18446744072275667592
def w236 : Nat := 18446744072267409930
def w237 : Nat := 3439119612
def w238 : Nat := 17361641478443520080
def w239 : Nat := 17361641477904543792
def w240 : Nat := 6124988955822716160
def w241 : Nat := 4278255530
def w242 : Nat := 13889348506721771744
def w243 : Nat := 3435982574
def w244 : Nat := 18229538115687306324
def w245 : Nat := 18422818189582466952
def w246 : Nat := 1145324612
def w247 : Nat := 12297642465496268970
def w248 : Nat := 18446744073423220462
def w249 : Nat := 18420003542893920160
def w250 : Nat := 17364456273855836410
def w251 : Nat := 11596945995831746800
def w252 : Nat := 5832250510525092080
def w253 : Nat := 17316604797659443280
def w254 : Nat := 17361464872083148880
def w255 : Nat := 22518341739479120
def w256 : Nat := 11141290
def w257 : Nat := 18446744073703980970
def w258 : Nat := 18446744073706209228
def w259 : Nat := 4291624908
def w260 : Nat := 18446744069430313200
def w261 : Nat := 71777214293606640
def w262 : Nat := 922126094231669964
def w263 : Nat := 18374966855388368640
def w264 : Nat := 18445899635894321148
def w265 : Nat := 18397485201154441040
def w266 : Nat := 17149969068787297792
def w267 : Nat := 13474975696904305408
def w268 : Nat := 14719114078010526788
def w269 : Nat := 18422817605466914560
def w270 : Nat := 18422818335611354890
def w271 : Nat := 12297641735351869600
def w272 : Nat := 12297829382472993290
def w273 : Nat := 17361641479251984512
def w274 : Nat := 16204198711956340736
def w275 : Nat := 17361641477365567504
def w276 : Nat := 17433981649917313024
def w277 : Nat := 18375529817958448898
def w278 : Nat := 3974950124
def w279 : Nat := 4288741280
def w280 : Nat := 723401732423088890
def w281 : Nat := 18085043205476846090
def w282 : Nat := 1357926640
def w283 : Nat := 6125176600259526570
def w284 : Nat := 18446744071738919562
def w285 : Nat := 4205509290
def w286 : Nat := 868082074090606094
def w287 : Nat := 187647121226490
def w288 : Nat := 17361641481138339840
def w289 : Nat := 17361588498421825728
def w290 : Nat := 9259542123273814144
def w291 : Nat := 2290649224
def w292 : Nat := 12297922840961417130
def w293 : Nat := 1157442765409226768
def w294 : Nat := 2314885530818453536
def w295 : Nat := 144680345676153346
def w296 : Nat := 18446744070559908932
def w297 : Nat := 2814792717434890
def w298 : Nat := 12659337080509235200
def w299 : Nat := 17361652519204354810
def w300 : Nat := 18446744069425725610
def w301 : Nat := 71777149870080240
def w302 : Nat := 18374966859426103210
def w303 : Nat := 57421771435671756
def w304 : Nat := 3674993371882992384
def w305 : Nat := 71776849222369450
def w306 : Nat := 11038065994410
def w307 : Nat := 18157371239406698496
def w308 : Nat := 289369522883054796
def w309 : Nat := 13889313184910733552
def w310 : Nat := 17216961135462187008
def w311 : Nat := 17216961134321380078
def w312 : Nat := 17357137812790505696
def w313 : Nat := 4293853166
def w314 : Nat := 1084821113299406606
def w315 : Nat := 4280483618
def w316 : Nat := 18446744071772605580
def w317 : Nat := 14761898927315537116
def w318 : Nat := 18446744069419827280
def w319 : Nat := 12249977907634567920
def w320 : Nat := 18446462603027804160
def w321 : Nat := 18446744072277895680
def w322 : Nat := 13889313391069151472
def w323 : Nat := 18446744070273577728
def w324 : Nat := 13898320521606512864
def w325 : Nat := 3438202094
def w326 : Nat := 868645032600407054
def w327 : Nat := 18446744071709690060
def w328 : Nat := 13889313185449697504
def w329 : Nat := 3941264106
def w330 : Nat := 4281401136
def w331 : Nat := 4004179626
def w332 : Nat := 18446744069629283532
def w333 : Nat := 18229723551152999436
def w334 : Nat := 18422817648416587530
def w335 : Nat := 14757170083230646272
def w336 : Nat := 18432388630838050572
def w337 : Nat := 13245679205628
def w338 : Nat := 144865785184168618
def w339 : Nat := 18446744069987246626
def w340 : Nat := 572662306
def w341 : Nat := 18446744072109465760
def w342 : Nat := 14612714913291487946
def w343 : Nat := 12297652773417781770
def w344 : Nat := 71777214289019050
def w345 : Nat := 17361377598347673840
def w346 : Nat := 18374779942438196480
def w347 : Nat := 18388477864458649392
def w348 : Nat := 18446744070223048752
def w349 : Nat := 3526372316402430192
def w350 : Nat := 12295014589755599520
def w351 : Nat := 3688504376926679856
def w352 : Nat := 12297829382304604320
def w353 : Nat := 3689348814691381296
def w354 : Nat := 18446462601596108800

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
def q0d2 : List (List Nat) := [[w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q0l2 : LevelN true q0T 2 q0d2 := levelStep_fast (nl := 0) (nx := []) [] q0cfg (LevelN_nil true q0T 1) rfl rfl (by decide +kernel)
theorem q0L : LowN true q0R q0T 3 := lowSearch q0B q0l2 (by decide +kernel)

def q1T : Nat := 8282809050323907314
def q1R : List Nat := [0,1,2,3]
def q1E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,4,0),(3,7,15)]
theorem q1B : baseOK q1T q1R q1E = true := by decide +kernel
def q1Z : List SliceD := []
theorem q1Zok : ∀ a ∈ q1Z, SliceProp true q1R q1T a := sliceEnd
def q1C : List (Nat × List (Nat × Nat × Nat)) := []
def q1t : Tabs := (q1C.map (mkCut true q1Z),[],[[]],[1,4,5,6,7,9,12,13,14],[0,2,3,8,10,11,15])
theorem q1tp : TabsP true q1R q1T q1t := mkTabsP (cutsGood q1Zok (by decide +kernel)) (by decide +kernel)
def q1PM := q1t.mts.map (2 ^ ·)
def q1QM := q1t.xts.map (2 ^ ·)
def q1C16 := toC16 q1t.cuts
def q1K16 := toC16 (q1t.kws.map mkKwM)
theorem q1cfg : DagCfg true q1R q1T q1E q1t 0 0 127 9 7 128 (z7 7 9) (2 ^ 63 - 1) q1PM q1QM q1C16 q1K16 := mkDagCfg q1B q1tp (by decide +kernel)
def q1d3 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q1l3 : LevelN true q1T 3 q1d3 := levelStep_fast (nl := 0) (nx := []) [] q1cfg (LevelN_nil true q1T 2) rfl rfl (by decide +kernel)
theorem q1L : LowN true q1R q1T 4 := lowSearch q1B q1l3 (by decide +kernel)

def q2T : Nat := 12442509728149187756
def q2R : List Nat := [0,1,2]
def q2E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6)]
theorem q2B : baseOK q2T q2R q2E = true := by decide +kernel
def q2Z : List SliceD := []
theorem q2Zok : ∀ a ∈ q2Z, SliceProp true q2R q2T a := sliceEnd
def q2C : List (Nat × List (Nat × Nat × Nat)) := []
def q2t : Tabs := (q2C.map (mkCut true q2Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem q2tp : TabsP true q2R q2T q2t := mkTabsP (cutsGood q2Zok (by decide +kernel)) (by decide +kernel)
def q2PM := q2t.mts.map (2 ^ ·)
def q2QM := q2t.xts.map (2 ^ ·)
def q2C16 := toC16 q2t.cuts
def q2K16 := toC16 (q2t.kws.map mkKwM)
theorem q2cfg : DagCfg true q2R q2T q2E q2t 0 0 15 4 4 16 4369 65535 q2PM q2QM q2C16 q2K16 := mkDagCfg q2B q2tp (by decide +kernel)
def q2d2 : List (List Nat) := [[w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q2l2 : LevelN true q2T 2 q2d2 := levelStep_fast (nl := 0) (nx := []) [] q2cfg (LevelN_nil true q2T 1) rfl rfl (by decide +kernel)
theorem q2L : LowN true q2R q2T 3 := lowSearch q2B q2l2 (by decide +kernel)

def q3T : Nat := 12154274953883855020
def q3R : List Nat := [0,1,2,3]
def q3E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6),(3,2,10)]
theorem q3B : baseOK q3T q3R q3E = true := by decide +kernel
def q3Z : List SliceD := []
theorem q3Zok : ∀ a ∈ q3Z, SliceProp true q3R q3T a := sliceEnd
def q3C : List (Nat × List (Nat × Nat × Nat)) := []
def q3t : Tabs := (q3C.map (mkCut true q3Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem q3tp : TabsP true q3R q3T q3t := mkTabsP (cutsGood q3Zok (by decide +kernel)) (by decide +kernel)
def q3PM := q3t.mts.map (2 ^ ·)
def q3QM := q3t.xts.map (2 ^ ·)
def q3C16 := toC16 q3t.cuts
def q3K16 := toC16 (q3t.kws.map mkKwM)
theorem q3cfg : DagCfg true q3R q3T q3E q3t 0 0 511 7 9 512 (z7 9 7) (2 ^ 63 - 1) q3PM q3QM q3C16 q3K16 := mkDagCfg q3B q3tp (by decide +kernel)
def q3d3 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q3l3 : LevelN true q3T 3 q3d3 := levelStep_fast (nl := 0) (nx := []) [] q3cfg (LevelN_nil true q3T 2) rfl rfl (by decide +kernel)
theorem q3L : LowN true q3R q3T 4 := lowSearch q3B q3l3 (by decide +kernel)

def q4T : Nat := 12289385004320729740
def q4R : List Nat := [0,1,2,3]
def q4E : List (Nat × Nat × Nat) := [(0,7,6),(1,2,0),(2,2,6),(3,2,10)]
theorem q4B : baseOK q4T q4R q4E = true := by decide +kernel
def q4Z : List SliceD := []
theorem q4Zok : ∀ a ∈ q4Z, SliceProp true q4R q4T a := sliceEnd
def q4C : List (Nat × List (Nat × Nat × Nat)) := []
def q4t : Tabs := (q4C.map (mkCut true q4Z),[],[[]],[2,3,7,9,11,13,15],[0,1,4,5,6,8,10,12,14])
theorem q4tp : TabsP true q4R q4T q4t := mkTabsP (cutsGood q4Zok (by decide +kernel)) (by decide +kernel)
def q4PM := q4t.mts.map (2 ^ ·)
def q4QM := q4t.xts.map (2 ^ ·)
def q4C16 := toC16 q4t.cuts
def q4K16 := toC16 (q4t.kws.map mkKwM)
theorem q4cfg : DagCfg true q4R q4T q4E q4t 0 0 511 7 9 512 (z7 9 7) (2 ^ 63 - 1) q4PM q4QM q4C16 q4K16 := mkDagCfg q4B q4tp (by decide +kernel)
def q4d3 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q4l3 : LevelN true q4T 3 q4d3 := levelStep_fast (nl := 0) (nx := []) [] q4cfg (LevelN_nil true q4T 2) rfl rfl (by decide +kernel)
theorem q4L : LowN true q4R q4T 4 := lowSearch q4B q4l3 (by decide +kernel)

def q5T : Nat := 17053140199307537576
def q5R : List Nat := [0,1,2,3]
def q5E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,5,1),(3,10,2)]
theorem q5B : baseOK q5T q5R q5E = true := by decide +kernel
def q5Z : List SliceD := []
theorem q5Zok : ∀ a ∈ q5Z, SliceProp true q5R q5T a := sliceEnd
def q5C : List (Nat × List (Nat × Nat × Nat)) := []
def q5t : Tabs := (q5C.map (mkCut true q5Z),[],[[]],[3,5,7,10,11,13,14,15],[0,1,2,4,6,8,9,12])
theorem q5tp : TabsP true q5R q5T q5t := mkTabsP (cutsGood q5Zok (by decide +kernel)) (by decide +kernel)
def q5PM := q5t.mts.map (2 ^ ·)
def q5QM := q5t.xts.map (2 ^ ·)
def q5C16 := toC16 q5t.cuts
def q5K16 := toC16 (q5t.kws.map mkKwM)
theorem q5cfg : DagCfg true q5R q5T q5E q5t 0 0 255 8 8 256 (z7 8 8) (2 ^ 64 - 1) q5PM q5QM q5C16 q5K16 := mkDagCfg q5B q5tp (by decide +kernel)
def q5d3 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q5l3 : LevelN true q5T 3 q5d3 := levelStep_fast (nl := 0) (nx := []) [] q5cfg (LevelN_nil true q5T 2) rfl rfl (by decide +kernel)
theorem q5L : LowN true q5R q5T 4 := lowSearch q5B q5l3 (by decide +kernel)

def q6T : Nat := 12577619778586062476
def q6R : List Nat := [0,1,2,3]
def q6E : List (Nat × Nat × Nat) := [(0,7,6),(1,2,0),(2,2,6),(3,9,1)]
theorem q6B : baseOK q6T q6R q6E = true := by decide +kernel
def q6Z : List SliceD := []
theorem q6Zok : ∀ a ∈ q6Z, SliceProp true q6R q6T a := sliceEnd
def q6C : List (Nat × List (Nat × Nat × Nat)) := []
def q6t : Tabs := (q6C.map (mkCut true q6Z),[],[[]],[2,3,7,9,10,11,13,15],[0,1,4,5,6,8,12,14])
theorem q6tp : TabsP true q6R q6T q6t := mkTabsP (cutsGood q6Zok (by decide +kernel)) (by decide +kernel)
def q6PM := q6t.mts.map (2 ^ ·)
def q6QM := q6t.xts.map (2 ^ ·)
def q6C16 := toC16 q6t.cuts
def q6K16 := toC16 (q6t.kws.map mkKwM)
theorem q6cfg : DagCfg true q6R q6T q6E q6t 0 0 255 8 8 256 (z7 8 8) (2 ^ 64 - 1) q6PM q6QM q6C16 q6K16 := mkDagCfg q6B q6tp (by decide +kernel)
def q6d3 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q6l3 : LevelN true q6T 3 q6d3 := levelStep_fast (nl := 0) (nx := []) [] q6cfg (LevelN_nil true q6T 2) rfl rfl (by decide +kernel)
theorem q6L : LowN true q6R q6T 4 := lowSearch q6B q6l3 (by decide +kernel)

def q7T : Nat := 17207320196600868492
def q7R : List Nat := [0,1,2,3,4]
def q7E : List (Nat × Nat × Nat) := [(0,7,6),(1,2,0),(2,2,6),(3,9,1),(4,22,6)]
theorem q7B : baseOK q7T q7R q7E = true := by decide +kernel
theorem q7s0 : SliceProp true q7R q7T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) q7B q5B q5L (by decide +kernel)
def q7Z : List SliceD := [(4042322160,4,[0,1,3,4],false)]
theorem q7Zok : ∀ a ∈ q7Z, SliceProp true q7R q7T a := (sliceCons q7s0 sliceEnd)
def q7C := unpackCutData 1 [0]
def q7t : Tabs := (q7C.map (mkCut true q7Z),[],[[]],[2,3,7,9,10,11,13,15,18,19,22,23,25,26,27,29,30,31],[0,1,4,5,6,8,12,14,16,17,20,21,24,28])
theorem q7tp : TabsP true q7R q7T q7t := mkTabsP (cutsGood q7Zok (by decide +kernel)) (by decide +kernel)
def q7PM := q7t.mts.map (2 ^ ·)
def q7QM := q7t.xts.map (2 ^ ·)
def q7C16 := toC16 q7t.cuts
def q7K16 := toC16 (q7t.kws.map mkKwM)
theorem q7cfg : DagCfg true q7R q7T q7E q7t 1 1 16383 18 14 16384 (z7 14 18) (2 ^ 252 - 1) q7PM q7QM q7C16 q7K16 := mkDagCfg q7B q7tp (by decide +kernel)
def q7d4 : List (List Nat) := [[w1,w0,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q7l4 : LevelN true q7T 4 q7d4 := levelStep_fast (nl := 0) (nx := []) [0] q7cfg (LevelN_nil true q7T 3) rfl rfl (by decide +kernel)
theorem q7L : LowN true q7R q7T 5 := lowSearch q7B q7l4 (by decide +kernel)

def q8T : Nat := 7378697629483820646
def q8R : List Nat := [0,1]
def q8E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3)]
theorem q8B : baseOK q8T q8R q8E = true := by decide +kernel
def q8d2 : List (List Nat) := [[w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q8l2 : LevelN true q8T 2 q8d2 := spareStocksLevel (ws := spareWitnesses [0]) (by decide +kernel)
theorem q8L : LowN true q8R q8T 3 := lowSearch q8B q8l2 (by decide +kernel)

def q9T : Nat := 7957419012188434030
def q9R : List Nat := [0,1,2]
def q9E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,3,7)]
theorem q9B : baseOK q9T q9R q9E = true := by decide +kernel
def q9d3 : List (List Nat) := [[w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q9l3 : LevelN true q9T 3 q9d3 := spareStocksLevel (ws := spareWitnesses [1]) (by decide +kernel)
theorem q9L : LowN true q9R q9T 4 := lowSearch q9B q9l3 (by decide +kernel)

def q10T : Nat := 8536140394893047414
def q10R : List Nat := [0,1,2]
def q10E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,4,0)]
theorem q10B : baseOK q10T q10R q10E = true := by decide +kernel
def q10d3 : List (List Nat) := [[w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q10l3 : LevelN true q10T 3 q10d3 := spareStocksLevel (ws := spareWitnesses [2]) (by decide +kernel)
theorem q10L : LowN true q10R q10T 4 := lowSearch q10B q10l3 (by decide +kernel)

def q11T : Nat := 8574421575850161918
def q11R : List Nat := [0,1,2,3]
def q11E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,3,11)]
theorem q11B : baseOK q11T q11R q11E = true := by decide +kernel
def q11d4 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q11l4 : LevelN true q11T 4 q11d4 := spareStocksLevel (ws := spareWitnesses [3]) (by decide +kernel)
theorem q11L : LowN true q11R q11T 5 := lowSearch q11B q11l4 (by decide +kernel)

def q12T : Nat := 3634460356751929968
def q12R : List Nat := [0,1,2,3]
def q12E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,4,0),(3,6,14)]
theorem q12B : baseOK q12T q12R q12E = true := by decide +kernel
def q12d4 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q12l4 : LevelN true q12T 4 q12d4 := spareStocksLevel (ws := spareWitnesses [4]) (by decide +kernel)
theorem q12L : LowN true q12R q12T 5 := lowSearch q12B q12l4 (by decide +kernel)

def q13T : Nat := 3635023315295416946
def q13R : List Nat := [0,1,2,3]
def q13E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,4,0),(3,6,14)]
theorem q13B : baseOK q13T q13R q13E = true := by decide +kernel
def q13Z : List SliceD := []
theorem q13Zok : ∀ a ∈ q13Z, SliceProp true q13R q13T a := sliceEnd
def q13C : List (Nat × List (Nat × Nat × Nat)) := []
def q13t : Tabs := (q13C.map (mkCut true q13Z),[],[[]],[1,4,5,6,9,12,13],[0,2,3,7,8,10,11,14,15])
theorem q13tp : TabsP true q13R q13T q13t := mkTabsP (cutsGood q13Zok (by decide +kernel)) (by decide +kernel)
def q13PM := q13t.mts.map (2 ^ ·)
def q13QM := q13t.xts.map (2 ^ ·)
def q13C16 := toC16 q13t.cuts
def q13K16 := toC16 (q13t.kws.map mkKwM)
theorem q13cfg : DagCfg true q13R q13T q13E q13t 0 0 511 7 9 512 (z7 9 7) (2 ^ 63 - 1) q13PM q13QM q13C16 q13K16 := mkDagCfg q13B q13tp (by decide +kernel)
def q13d3 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q13l3 : LevelN true q13T 3 q13d3 := levelStep_fast (nl := 0) (nx := []) [] q13cfg (LevelN_nil true q13T 2) rfl rfl (by decide +kernel)
theorem q13L : LowN true q13R q13T 4 := lowSearch q13B q13l3 (by decide +kernel)

def q14T : Nat := 8246216744997253744
def q14R : List Nat := [0,1,2,3]
def q14E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,4,0),(3,9,1)]
theorem q14B : baseOK q14T q14R q14E = true := by decide +kernel
def q14Z : List SliceD := []
theorem q14Zok : ∀ a ∈ q14Z, SliceProp true q14R q14T a := sliceEnd
def q14C : List (Nat × List (Nat × Nat × Nat)) := []
def q14t : Tabs := (q14C.map (mkCut true q14Z),[],[[]],[4,5,6,9,12,13,14],[0,1,2,3,7,8,10,11,15])
theorem q14tp : TabsP true q14R q14T q14t := mkTabsP (cutsGood q14Zok (by decide +kernel)) (by decide +kernel)
def q14PM := q14t.mts.map (2 ^ ·)
def q14QM := q14t.xts.map (2 ^ ·)
def q14C16 := toC16 q14t.cuts
def q14K16 := toC16 (q14t.kws.map mkKwM)
theorem q14cfg : DagCfg true q14R q14T q14E q14t 0 0 511 7 9 512 (z7 9 7) (2 ^ 63 - 1) q14PM q14QM q14C16 q14K16 := mkDagCfg q14B q14tp (by decide +kernel)
def q14d3 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q14l3 : LevelN true q14T 3 q14d3 := levelStep_fast (nl := 0) (nx := []) [] q14cfg (LevelN_nil true q14T 2) rfl rfl (by decide +kernel)
theorem q14L : LowN true q14R q14T 4 := lowSearch q14B q14l3 (by decide +kernel)

def q15T : Nat := 3617079276936000112
def q15R : List Nat := [0,1,2,3,4]
def q15E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,4,0),(3,9,1),(4,6,22)]
theorem q15B : baseOK q15T q15R q15E = true := by decide +kernel
def q15d5 : List (List Nat) := [[w1,w0,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q15l5 : LevelN true q15T 5 q15d5 := spareStocksLevel (ws := spareWitnesses [5]) (by decide +kernel)
theorem q15L : LowN true q15R q15T 6 := lowSearch q15B q15l5 (by decide +kernel)

def q16T : Nat := 3327647950551526958
def q16R : List Nat := [0,1,2]
def q16E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6)]
theorem q16B : baseOK q16T q16R q16E = true := by decide +kernel
def q16Z : List SliceD := []
theorem q16Zok : ∀ a ∈ q16Z, SliceProp true q16R q16T a := sliceEnd
def q16C : List (Nat × List (Nat × Nat × Nat)) := []
def q16t : Tabs := (q16C.map (mkCut true q16Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem q16tp : TabsP true q16R q16T q16t := mkTabsP (cutsGood q16Zok (by decide +kernel)) (by decide +kernel)
def q16PM := q16t.mts.map (2 ^ ·)
def q16QM := q16t.xts.map (2 ^ ·)
def q16C16 := toC16 q16t.cuts
def q16K16 := toC16 (q16t.kws.map mkKwM)
theorem q16cfg : DagCfg true q16R q16T q16E q16t 0 0 15 4 4 16 4369 65535 q16PM q16QM q16C16 q16K16 := mkDagCfg q16B q16tp (by decide +kernel)
def q16d2 : List (List Nat) := [[w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q16l2 : LevelN true q16T 2 q16d2 := levelStep_fast (nl := 0) (nx := []) [] q16cfg (LevelN_nil true q16T 1) rfl rfl (by decide +kernel)
theorem q16L : LowN true q16R q16T 3 := lowSearch q16B q16l2 (by decide +kernel)

def q17T : Nat := 3318640613855735310
def q17R : List Nat := [0,1,2,3]
def q17E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5),(3,13,5)]
theorem q17B : baseOK q17T q17R q17E = true := by decide +kernel
def q17Z : List SliceD := []
theorem q17Zok : ∀ a ∈ q17Z, SliceProp true q17R q17T a := sliceEnd
def q17C : List (Nat × List (Nat × Nat × Nat)) := []
def q17t : Tabs := (q17C.map (mkCut true q17Z),[],[[]],[1,2,3,9,10,11,13],[0,4,5,6,7,8,12,14,15])
theorem q17tp : TabsP true q17R q17T q17t := mkTabsP (cutsGood q17Zok (by decide +kernel)) (by decide +kernel)
def q17PM := q17t.mts.map (2 ^ ·)
def q17QM := q17t.xts.map (2 ^ ·)
def q17C16 := toC16 q17t.cuts
def q17K16 := toC16 (q17t.kws.map mkKwM)
theorem q17cfg : DagCfg true q17R q17T q17E q17t 0 0 511 7 9 512 (z7 9 7) (2 ^ 63 - 1) q17PM q17QM q17C16 q17K16 := mkDagCfg q17B q17tp (by decide +kernel)
def q17d3 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q17l3 : LevelN true q17T 3 q17d3 := levelStep_fast (nl := 0) (nx := []) [] q17cfg (LevelN_nil true q17T 2) rfl rfl (by decide +kernel)
theorem q17L : LowN true q17R q17T 4 := lowSearch q17B q17l3 (by decide +kernel)

def q18T : Nat := 2748926567846913574
def q18R : List Nat := [0,1,2]
def q18E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,2,6)]
theorem q18B : baseOK q18T q18R q18E = true := by decide +kernel
def q18d3 : List (List Nat) := [[w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q18l3 : LevelN true q18T 3 q18d3 := spareStocksLevel (ws := spareWitnesses [6]) (by decide +kernel)
theorem q18L : LowN true q18R q18T 4 := lowSearch q18B q18l3 (by decide +kernel)

def q19T : Nat := 2742171065325069838
def q19R : List Nat := [0,1,2,3]
def q19E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5),(3,3,11)]
theorem q19B : baseOK q19T q19R q19E = true := by decide +kernel
theorem q19s0 : SliceProp true q19R q19T (43690,3,[1,2,3],true) := mkSlice (w := 1) q19B q2B q2L (by decide +kernel)
theorem q19s1 : SliceProp true q19R q19T (3840,3,[0,1],false) := mkSlice (w := 8) q19B q8B q8L (by decide +kernel)
theorem q19s2 : SliceProp true q19R q19T (3855,4,[0,1,3],false) := mkSlice (w := 0) q19B q9B q9L (by decide +kernel)
theorem q19s3 : SliceProp true q19R q19T (65280,4,[0,1,2],false) := mkSlice (w := 8) q19B q18B q18L (by decide +kernel)
def q19Z : List SliceD := [(43690,3,[1,2,3],true),(3840,3,[0,1],false),(3855,4,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem q19Zok : ∀ a ∈ q19Z, SliceProp true q19R q19T a := (sliceCons q19s0 (sliceCons q19s1 (sliceCons q19s2 (sliceCons q19s3 sliceEnd))))
def q19C := unpackCutData 4 [2,3,0,1]
def q19t : Tabs := (q19C.map (mkCut true q19Z),[],[[]],[1,2,3,9,10,13],[0,4,5,6,7,8,11,12,14,15])
theorem q19tp : TabsP true q19R q19T q19t := mkTabsP (cutsGood q19Zok (by decide +kernel)) (by decide +kernel)
def q19PM := q19t.mts.map (2 ^ ·)
def q19QM := q19t.xts.map (2 ^ ·)
def q19C16 := toC16 q19t.cuts
def q19K16 := toC16 (q19t.kws.map mkKwM)
theorem q19cfg : DagCfg true q19R q19T q19E q19t 4 4 1023 6 10 1024 (z7 10 6) (2 ^ 60 - 1) q19PM q19QM q19C16 q19K16 := mkDagCfg q19B q19tp (by decide +kernel)
def q19P : List (List Nat) := [[0,1,14,2,4]]
def q19d4 : List (List Nat) := [[w37,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q19l4 : LevelN true q19T 4 q19d4 := spareStocksLevel (ws := spareWitnesses [7]) (by decide +kernel)
def q19x4 := toC16 q19d4
theorem q19n4 : 1 = q19d4.length := rfl
def q19d5 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q19l5 : LevelN true q19T 5 q19d5 := levelStep_fast (nl := 1) (nx := q19x4) (decHints q19P 16 [1288062564976046642,122910]) q19cfg q19l4 q19n4 rfl (by decide +kernel)
theorem q19L : LowN true q19R q19T 6 := lowSearch q19B q19l5 (by decide +kernel)

def q20T : Nat := 2751178264581907982
def q20R : List Nat := [0,1,2,3,4]
def q20E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5),(3,3,11),(4,21,5)]
theorem q20B : baseOK q20T q20R q20E = true := by decide +kernel
theorem q20s0 : SliceProp true q20R q20T (2863311530,4,[1,2,3,4],true) := mkSlice (w := 1) q20B q3B q3L (by decide +kernel)
theorem q20s1 : SliceProp true q20R q20T (3855,4,[0,1,3],false) := mkSlice (w := 0) q20B q9B q9L (by decide +kernel)
theorem q20s2 : SliceProp true q20R q20T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) q20B q17B q17L (by decide +kernel)
theorem q20s3 : SliceProp true q20R q20T (65280,4,[0,1,2],false) := mkSlice (w := 8) q20B q18B q18L (by decide +kernel)
theorem q20s4 : SliceProp true q20R q20T (65535,6,[0,1,2,3],false) := mkSlice (w := 0) q20B q19B q19L (by decide +kernel)
def q20Z : List SliceD := [(2863311530,4,[1,2,3,4],true),(3855,4,[0,1,3],false),(16711935,4,[0,1,2,4],false),(65280,4,[0,1,2],false),(65535,6,[0,1,2,3],false)]
theorem q20Zok : ∀ a ∈ q20Z, SliceProp true q20R q20T a := (sliceCons q20s0 (sliceCons q20s1 (sliceCons q20s2 (sliceCons q20s3 (sliceCons q20s4 sliceEnd)))))
def q20C := unpackCutData 5 [4,1,0,3,2,169,179,489]
def q20t : Tabs := (q20C.map (mkCut true q20Z),[],[[]],[1,2,3,9,10,13,17,18,19,21,25,26,29],[0,4,5,6,7,8,11,12,14,15,16,20,22,23,24,27,28,30,31])
theorem q20tp : TabsP true q20R q20T q20t := mkTabsP (cutsGood q20Zok (by decide +kernel)) (by decide +kernel)
def q20PM := q20t.mts.map (2 ^ ·)
def q20QM := q20t.xts.map (2 ^ ·)
def q20C16 := toC16 q20t.cuts
def q20K16 := toC16 (q20t.kws.map mkKwM)
theorem q20cfg : DagCfg true q20R q20T q20E q20t 8 8 524287 13 19 524288 (z7 19 13) (2 ^ 247 - 1) q20PM q20QM q20C16 q20K16 := mkDagCfg q20B q20tp (by decide +kernel)
def q20P : List (List Nat) := [[0,1,2,3,4,5,6,7]]
def q20d6 : List (List Nat) := [[w1,w0,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q20l6 : LevelN true q20T 6 q20d6 := levelStep_fast (nl := 0) (nx := []) (decHints q20P 32 [1234886197183063589,16230414725284954130,40449]) q20cfg (LevelN_nil true q20T 5) rfl rfl (by decide +kernel)
theorem q20L : LowN true q20R q20T 7 := lowSearch q20B q20l6 (by decide +kernel)

def q21T : Nat := 9155394792728723214
def q21R : List Nat := [0,1,2,3]
def q21E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5),(3,8,0)]
theorem q21B : baseOK q21T q21R q21E = true := by decide +kernel
def q21d4 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q21l4 : LevelN true q21T 4 q21d4 := spareStocksLevel (ws := spareWitnesses [8]) (by decide +kernel)
theorem q21L : LowN true q21R q21T 5 := lowSearch q21B q21l4 (by decide +kernel)

def q22T : Nat := 4552645741179191086
def q22R : List Nat := [0,1,2,3]
def q22E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6),(3,8,0)]
theorem q22B : baseOK q22T q22R q22E = true := by decide +kernel
theorem q22s0 : SliceProp true q22R q22T (21845,3,[1,2,3],false) := mkSlice (w := 0) q22B q0B q0L (by decide +kernel)
def q22Z : List SliceD := [(21845,3,[1,2,3],false)]
theorem q22Zok : ∀ a ∈ q22Z, SliceProp true q22R q22T a := (sliceCons q22s0 sliceEnd)
def q22C := unpackCutData 1 [0]
def q22t : Tabs := (q22C.map (mkCut true q22Z),[],[[]],[1,2,3,5,8,9,10,11,12,13],[0,4,6,7,14,15])
theorem q22tp : TabsP true q22R q22T q22t := mkTabsP (cutsGood q22Zok (by decide +kernel)) (by decide +kernel)
def q22PM := q22t.mts.map (2 ^ ·)
def q22QM := q22t.xts.map (2 ^ ·)
def q22C16 := toC16 q22t.cuts
def q22K16 := toC16 (q22t.kws.map mkKwM)
theorem q22cfg : DagCfg true q22R q22T q22E q22t 1 1 63 10 6 64 (z7 6 10) (2 ^ 60 - 1) q22PM q22QM q22C16 q22K16 := mkDagCfg q22B q22tp (by decide +kernel)
def q22d3 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q22l3 : LevelN true q22T 3 q22d3 := levelStep_fast (nl := 0) (nx := []) [0] q22cfg (LevelN_nil true q22T 2) rfl rfl (by decide +kernel)
theorem q22L : LowN true q22R q22T 4 := lowSearch q22B q22l3 (by decide +kernel)

def q23T : Nat := 4552715972484431630
def q23R : List Nat := [0,1,2,3,4]
def q23E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5),(3,8,0),(4,14,30)]
theorem q23B : baseOK q23T q23R q23E = true := by decide +kernel
theorem q23s0 : SliceProp true q23R q23T (1431633920,3,[1,2,3],false) := mkSlice (w := 16) q23B q0B q0L (by decide +kernel)
theorem q23s1 : SliceProp true q23R q23T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) q23B q1B q1L (by decide +kernel)
theorem q23s2 : SliceProp true q23R q23T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) q23B q12B q12L (by decide +kernel)
theorem q23s3 : SliceProp true q23R q23T (16711680,3,[0,1,2],false) := mkSlice (w := 16) q23B q16B q16L (by decide +kernel)
theorem q23s4 : SliceProp true q23R q23T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) q23B q17B q17L (by decide +kernel)
theorem q23s5 : SliceProp true q23R q23T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q23B q21B q21L (by decide +kernel)
theorem q23s6 : SliceProp true q23R q23T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) q23B q22B q22L (by decide +kernel)
def q23Z : List SliceD := [(1431633920,3,[1,2,3],false),(1431655765,4,[1,2,3,4],false),(4042322160,5,[0,1,3,4],false),(16711680,3,[0,1,2],false),(16711935,4,[0,1,2,4],false),(65535,5,[0,1,2,3],false),(4294901760,4,[0,1,2,3],false)]
theorem q23Zok : ∀ a ∈ q23Z, SliceProp true q23R q23T a := (sliceCons q23s0 (sliceCons q23s1 (sliceCons q23s2 (sliceCons q23s3 (sliceCons q23s4 (sliceCons q23s5 (sliceCons q23s6 sliceEnd)))))))
def q23C := unpackCutData 7 [2,5,1,6,4,3,0]
def q23t : Tabs := (q23C.map (mkCut true q23Z),[],[[]],[1,2,3,8,9,10,11,12,13,14,17,18,19,21,24,25,26,27,28,29],[0,4,5,6,7,15,16,20,22,23,30,31])
theorem q23tp : TabsP true q23R q23T q23t := mkTabsP (cutsGood q23Zok (by decide +kernel)) (by decide +kernel)
def q23PM := q23t.mts.map (2 ^ ·)
def q23QM := q23t.xts.map (2 ^ ·)
def q23C16 := toC16 q23t.cuts
def q23K16 := toC16 (q23t.kws.map mkKwM)
theorem q23cfg : DagCfg true q23R q23T q23E q23t 7 7 4095 20 12 4096 (z7 12 20) (2 ^ 240 - 1) q23PM q23QM q23C16 q23K16 := mkDagCfg q23B q23tp (by decide +kernel)
def q23P : List (List Nat) := [[0,1,30,2,3,14,15,4,5,6,9,7,97,8,10,21],[156,11,12,19,57,16,17,18,20,22,23,24,25,26,27,28],[29,31,13,32,33]]
def q23W : Array Nat := #[w2,w0,w3,w1,w4,w10,w55,w166,w73,w8,w16,w27,w35,w13,w167,w11,w14,w25,w28,w37,w9,w17,w39,w34,w97,w15,w303,w304,w77,w78,w44,w23,w51,w79]
def q23d4 : List (List Nat) := [[w166,w10,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q23l4 : LevelN true q23T 4 q23d4 := levelStep_fast (nl := 0) (nx := []) [] q23cfg (LevelN_nil true q23T 3) rfl rfl (by decide +kernel)
def q23x4 := toC16 q23d4
theorem q23n4 : 1 = q23d4.length := rfl
def q23d5_0 : List (List Nat) := maskRows q23W [1,0,2] [60279,99727,41487,69811]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q23l5_0 : LevelN true q23T 5 q23d5_0 := levelStep_fast (nl := 1) (nx := q23x4) [7,1,1,1,7,21,4,2,1,1,9,9,156,156,0,0,9,9] q23cfg q23l4 q23n4 rfl (by decide +kernel)
def q23d5_1 : List (List Nat) := maskRows q23W [3,1,0] [3407,3671]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q23l5_1 : LevelN true q23T 5 q23d5_1 := spareStocksLevel (ws := spareWitnesses [29,30]) (by decide +kernel)
def q23d5 := (q23d5_0 ++ q23d5_1)
theorem q23l5 : LevelN true q23T 5 q23d5 := (LevelN_append q23l5_0 q23l5_1)
def q23x5 := toC16 q23d5
theorem q23n5 : 6 = q23d5.length := rfl
def q23d6_0 : List (List Nat) := maskRows q23W [3,1,2,0,4] [223,479,319,351,383,495,239]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q23l6_0 : LevelN true q23T 6 q23d6_0 := levelStep_fast (nl := 6) (nx := q23x5) (decHints q23P 197 [6981198632343970595,12975195030393200747,6919274099078429505,3326105288058172759,11619534639613938459,9747781925984115524,4050425130582741297,4702005612487291191,7423354957751083841,16163434803152306550,2189277313632451408,135390571448369633,5206179123622614046,12720814200083520408,2063821446659]) q23cfg q23l5 q23n5 rfl (by decide +kernel)
def q23d6_1 : List (List Nat) := maskRows q23W [3,1,2,0,4] [543,575,607,639,671,703,735,767,799,831,863,895,927,959,991,1023,1055,255,1087,1119]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q23l6_1 : LevelN true q23T 6 q23d6_1 := spareStocksLevel (ws := spareWitnesses (List.range' 9 20)) (by decide +kernel)
def q23d6 := (q23d6_0 ++ q23d6_1)
theorem q23l6 : LevelN true q23T 6 q23d6 := (LevelN_append q23l6_0 q23l6_1)
def q23x6 := toC16 q23d6
theorem q23n6 : 27 = q23d6.length := rfl
def q23h7 : Array Nat := #[16395,284,541,30,799]
def q23d7 : List (List Nat) := [[w1,w0,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q23l7 : LevelN true q23T 7 q23d7 := levelStep_fast (nl := 27) (nx := q23x6) (deltaRead 7 0 (hExpand q23h7 3 6 8 64 [0x4862389584ca152c5fedf5860c9a36739d3dcfd417ea875e891f])) q23cfg q23l6 q23n6 rfl (by decide +kernel)
theorem q23L : LowN true q23R q23T 8 := lowSearch q23B q23l7 (by decide +kernel)

def q24T : Nat := 3973924358474577702
def q24R : List Nat := [0,1,2,3]
def q24E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,2,6),(3,8,0)]
theorem q24B : baseOK q24T q24R q24E = true := by decide +kernel
def q24d4 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q24l4 : LevelN true q24T 4 q24d4 := spareStocksLevel (ws := spareWitnesses [31]) (by decide +kernel)
theorem q24L : LowN true q24R q24T 5 := lowSearch q24B q24l4 (by decide +kernel)

def q25T : Nat := 3973994727218771750
def q25R : List Nat := [0,1,2,3,4]
def q25E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,2,6),(3,8,0),(4,14,30)]
theorem q25B : baseOK q25T q25R q25E = true := by decide +kernel
theorem q25s0 : SliceProp true q25R q25T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) q25B q1B q1L (by decide +kernel)
theorem q25s1 : SliceProp true q25R q25T (15,3,[0,1],false) := mkSlice (w := 0) q25B q8B q8L (by decide +kernel)
theorem q25s2 : SliceProp true q25R q25T (3855,4,[0,1,3],false) := mkSlice (w := 0) q25B q10B q10L (by decide +kernel)
theorem q25s3 : SliceProp true q25R q25T (252641280,4,[0,1,3],false) := mkSlice (w := 16) q25B q10B q10L (by decide +kernel)
theorem q25s4 : SliceProp true q25R q25T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) q25B q13B q13L (by decide +kernel)
theorem q25s5 : SliceProp true q25R q25T (255,4,[0,1,2],false) := mkSlice (w := 0) q25B q18B q18L (by decide +kernel)
theorem q25s6 : SliceProp true q25R q25T (16711680,4,[0,1,2],false) := mkSlice (w := 16) q25B q18B q18L (by decide +kernel)
theorem q25s7 : SliceProp true q25R q25T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) q25B q24B q24L (by decide +kernel)
def q25Z : List SliceD := [(1431655765,4,[1,2,3,4],false),(15,3,[0,1],false),(3855,4,[0,1,3],false),(252641280,4,[0,1,3],false),(4042322160,4,[0,1,3,4],false),(255,4,[0,1,2],false),(16711680,4,[0,1,2],false),(4294901760,5,[0,1,2,3],false)]
theorem q25Zok : ∀ a ∈ q25Z, SliceProp true q25R q25T a := (sliceCons q25s0 (sliceCons q25s1 (sliceCons q25s2 (sliceCons q25s3 (sliceCons q25s4 (sliceCons q25s5 (sliceCons q25s6 (sliceCons q25s7 sliceEnd))))))))
def q25C := unpackCutData 8 [2,7,0,5,4,3,6,1]
def q25t : Tabs := (q25C.map (mkCut true q25Z),[],[[]],[1,2,5,8,9,10,12,13,14,17,18,21,24,25,26,28,29],[0,3,4,6,7,11,15,16,19,20,22,23,27,30,31])
theorem q25tp : TabsP true q25R q25T q25t := mkTabsP (cutsGood q25Zok (by decide +kernel)) (by decide +kernel)
def q25PM := q25t.mts.map (2 ^ ·)
def q25QM := q25t.xts.map (2 ^ ·)
def q25C16 := toC16 q25t.cuts
def q25K16 := toC16 (q25t.kws.map mkKwM)
theorem q25cfg : DagCfg true q25R q25T q25E q25t 8 8 32767 17 15 32768 (z7 15 17) (2 ^ 255 - 1) q25PM q25QM q25C16 q25K16 := mkDagCfg q25B q25tp (by decide +kernel)
def q25P : List (List Nat) := [[0,1,2,3,4,5,8,9,6,7,10,12,11]]
def q25W : Array Nat := #[w0,w4,w1,w2,w3,w9,w13,w12,w60,w10,w22]
def q25d4 : List (List Nat) := maskRows q25W [0,1,5] [719,799,4355]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q25l4 : LevelN true q25T 4 q25d4 := levelStep_fast (nl := 0) (nx := []) [] q25cfg (LevelN_nil true q25T 3) rfl rfl (by decide +kernel)
def q25x4 := toC16 q25d4
theorem q25n4 : 3 = q25d4.length := rfl
def q25d5_0 : List (List Nat) := maskRows q25W [2,0,1] [12039,8583,535,807]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q25l5_0 : LevelN true q25T 5 q25d5_0 := levelStep_fast (nl := 3) (nx := q25x4) (decHints q25P 40 [2525998385924673600,6070857418239653778,21558745456]) q25cfg q25l4 q25n4 rfl (by decide +kernel)
def q25d5_1 : List (List Nat) := [[w1,w0,w22,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q25l5_1 : LevelN true q25T 5 q25d5_1 := spareStocksLevel (ws := spareWitnesses [32]) (by decide +kernel)
def q25d5 := (q25d5_0 ++ q25d5_1)
theorem q25l5 : LevelN true q25T 5 q25d5 := (LevelN_append q25l5_0 q25l5_1)
def q25x5 := toC16 q25d5
theorem q25n5 : 5 = q25d5.length := rfl
def q25d6 : List (List Nat) := [[w1,w0,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q25l6 : LevelN true q25T 6 q25d6 := levelStep_fast (nl := 5) (nx := q25x5) (decHints q25P 39 [3648795316246966882,1288875786132918307,2166282067319463440]) q25cfg q25l5 q25n5 rfl (by decide +kernel)
theorem q25L : LowN true q25R q25T 7 := lowSearch q25B q25l6 (by decide +kernel)

def q26T : Nat := 8585680746719901478
def q26R : List Nat := [0,1,2,3]
def q26E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,2,6),(3,8,0)]
theorem q26B : baseOK q26T q26R q26E = true := by decide +kernel
def q26d4 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l4 : LevelN true q26T 4 q26d4 := spareStocksLevel (ws := spareWitnesses [33]) (by decide +kernel)
theorem q26L : LowN true q26R q26T 5 := lowSearch q26B q26l4 (by decide +kernel)

def q27T : Nat := 8585689439733710606
def q27R : List Nat := [0,1,2,3,4]
def q27E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5),(3,8,0),(4,3,19)]
theorem q27B : baseOK q27T q27R q27E = true := by decide +kernel
theorem q27s0 : SliceProp true q27R q27T (11141290,3,[1,2,4],true) := mkSlice (w := 1) q27B q2B q2L (by decide +kernel)
theorem q27s1 : SliceProp true q27R q27T (2863311530,4,[1,2,3,4],true) := mkSlice (w := 1) q27B q4B q4L (by decide +kernel)
theorem q27s2 : SliceProp true q27R q27T (3435973836,4,[0,2,3,4],true) := mkSlice (w := 2) q27B q6B q6L (by decide +kernel)
theorem q27s3 : SliceProp true q27R q27T (983040,3,[0,1],false) := mkSlice (w := 16) q27B q8B q8L (by decide +kernel)
theorem q27s4 : SliceProp true q27R q27T (983055,4,[0,1,4],false) := mkSlice (w := 0) q27B q9B q9L (by decide +kernel)
theorem q27s5 : SliceProp true q27R q27T (252641280,4,[0,1,3],false) := mkSlice (w := 16) q27B q10B q10L (by decide +kernel)
theorem q27s6 : SliceProp true q27R q27T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) q27B q11B q11L (by decide +kernel)
theorem q27s7 : SliceProp true q27R q27T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) q27B q14B q14L (by decide +kernel)
theorem q27s8 : SliceProp true q27R q27T (16711680,4,[0,1,2],false) := mkSlice (w := 16) q27B q18B q18L (by decide +kernel)
theorem q27s9 : SliceProp true q27R q27T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) q27B q19B q19L (by decide +kernel)
theorem q27s10 : SliceProp true q27R q27T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q27B q21B q21L (by decide +kernel)
theorem q27s11 : SliceProp true q27R q27T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) q27B q26B q26L (by decide +kernel)
def q27Z : List SliceD := [(11141290,3,[1,2,4],true),(2863311530,4,[1,2,3,4],true),(3435973836,4,[0,2,3,4],true),(983040,3,[0,1],false),(983055,4,[0,1,4],false),(252641280,4,[0,1,3],false),(252645135,5,[0,1,3,4],false),(4042322160,4,[0,1,3,4],false),(16711680,4,[0,1,2],false),(16711935,6,[0,1,2,4],false),(65535,5,[0,1,2,3],false),(4294901760,5,[0,1,2,3],false)]
theorem q27Zok : ∀ a ∈ q27Z, SliceProp true q27R q27T a := (sliceCons q27s0 (sliceCons q27s1 (sliceCons q27s2 (sliceCons q27s3 (sliceCons q27s4 (sliceCons q27s5 (sliceCons q27s6 (sliceCons q27s7 (sliceCons q27s8 (sliceCons q27s9 (sliceCons q27s10 (sliceCons q27s11 sliceEnd))))))))))))
def q27C := unpackCutData 12 [1,10,11,9,6,5,2,0,405,7,1173,8,429,4,3]
def q27t : Tabs := (q27C.map (mkCut true q27Z),[],[[]],[1,2,3,8,9,10,11,12,13,14,17,18,21,24,25,26,28,29,30],[0,4,5,6,7,15,16,19,20,22,23,27,31])
theorem q27tp : TabsP true q27R q27T q27t := mkTabsP (cutsGood q27Zok (by decide +kernel)) (by decide +kernel)
def q27PM := q27t.mts.map (2 ^ ·)
def q27QM := q27t.xts.map (2 ^ ·)
def q27C16 := toC16 q27t.cuts
def q27K16 := toC16 (q27t.kws.map mkKwM)
theorem q27cfg : DagCfg true q27R q27T q27E q27t 15 15 8191 19 13 8192 (z7 13 19) (2 ^ 247 - 1) q27PM q27QM q27C16 q27K16 := mkDagCfg q27B q27tp (by decide +kernel)
def q27P : List (List Nat) := [[0,1,2,3,4,5,6,7,17,8,9,21,18,10,11,15],[16,12,19,22,20,23,24]]
def q27W : Array Nat := #[w1,w0,w3,w2,w4,w47,w20,w11,w10,w14,w13,w7,w8,w22,w19,w21,w12]
def q27d5 : List (List Nat) := maskRows q27W [0,1,4] [487,1047]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q27l5 : LevelN true q27T 5 q27d5 := spareStocksLevel (ws := spareWitnesses [38,39]) (by decide +kernel)
def q27x5 := toC16 q27d5
theorem q27n5 : 2 = q27d5.length := rfl
def q27h6 : Array Nat := #[16407,1608,4169,1083,559]
def q27d6_0 : List (List Nat) := maskRows q27W [0,1,2,3,4] [287,319,351,383,399,431]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q27l6_0 : LevelN true q27T 6 q27d6_0 := levelStep_fast (nl := 2) (nx := q27x5) (deltaRead 15 0 (hExpand q27h6 4 5 16 32 [0x19ee3178c2a6500562f027167a569ae9e5766fff371bb9600c2d245b18944e24ab8c5c8c29d22c09c4de405e5393af9431746,0x45268b144fb1df9a4de3123fffffff4ea747aad269347031c933247307263c4fffffd7abd1e8f49a4d1ff24d,0x1f1ff])) q27cfg q27l5 q27n5 rfl (by decide +kernel)
def q27d6_1 : List (List Nat) := maskRows q27W [0,1,2,3,4] [479,511,543,575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q27l6_1 : LevelN true q27T 6 q27d6_1 := spareStocksLevel (ws := spareWitnesses [34,35,36,37]) (by decide +kernel)
def q27d6 := (q27d6_0 ++ q27d6_1)
theorem q27l6 : LevelN true q27T 6 q27d6 := (LevelN_append q27l6_0 q27l6_1)
def q27x6 := toC16 q27d6
theorem q27n6 : 10 = q27d6.length := rfl
def q27d7 : List (List Nat) := [[w1,w0,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q27l7 : LevelN true q27T 7 q27d7 := levelStep_fast (nl := 10) (nx := q27x6) (decHints q27P 34 [2176517400390294347,16378389752550926257,135974559109161489]) q27cfg q27l6 q27n6 rfl (by decide +kernel)
theorem q27L : LowN true q27R q27T 8 := lowSearch q27B q27l7 (by decide +kernel)

def q28T : Nat := 2604246222170760228
def q28R : List Nat := [0,1,2]
def q28E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,2,6)]
theorem q28B : baseOK q28T q28R q28E = true := by decide +kernel
def q28Z : List SliceD := []
theorem q28Zok : ∀ a ∈ q28Z, SliceProp true q28R q28T a := sliceEnd
def q28C : List (Nat × List (Nat × Nat × Nat)) := []
def q28t : Tabs := (q28C.map (mkCut true q28Z),[],[[]],[2,5],[0,1,3,4,6,7])
theorem q28tp : TabsP true q28R q28T q28t := mkTabsP (cutsGood q28Zok (by decide +kernel)) (by decide +kernel)
def q28PM : List Nat := [4,32]
def q28QM := q28t.xts.map (2 ^ ·)
def q28C16 := toC16 q28t.cuts
def q28K16 := toC16 (q28t.kws.map mkKwM)
theorem q28cfg : DagCfg true q28R q28T q28E q28t 0 0 63 2 6 64 65 4095 q28PM q28QM q28C16 q28K16 := mkDagCfg q28B q28tp (by decide +kernel)
def q28P : List (List Nat) := [[94,95,96]]
def q28d4 : List (List Nat) := [[w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q28l4 : LevelN true q28T 4 q28d4 := levelStep_fast (nl := 0) (nx := []) (decHints q28P 6 [8088588768]) q28cfg (LevelN_nil true q28T 3) rfl rfl (by decide +kernel)
theorem q28L : LowN true q28R q28T 5 := lowSearch q28B q28l4 (by decide +kernel)

def q29T : Nat := 7234017283807667300
def q29R : List Nat := [0,1,2]
def q29E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,5,1)]
theorem q29B : baseOK q29T q29R q29E = true := by decide +kernel
def q29d3 : List (List Nat) := [[w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q29l3 : LevelN true q29T 3 q29d3 := spareStocksLevel (ws := spareWitnesses [40]) (by decide +kernel)
theorem q29L : LowN true q29R q29T 4 := lowSearch q29B q29l3 (by decide +kernel)

def q30T : Nat := 2478143508429677156
def q30R : List Nat := [0,1,2,3]
def q30E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,5,1),(3,2,10)]
theorem q30B : baseOK q30T q30R q30E = true := by decide +kernel
theorem q30s0 : SliceProp true q30R q30T (3855,5,[0,1,3],false) := mkSlice (w := 0) q30B q28B q28L (by decide +kernel)
theorem q30s1 : SliceProp true q30R q30T (255,4,[0,1,2],false) := mkSlice (w := 0) q30B q29B q29L (by decide +kernel)
def q30Z : List SliceD := [(3855,5,[0,1,3],false),(255,4,[0,1,2],false)]
theorem q30Zok : ∀ a ∈ q30Z, SliceProp true q30R q30T a := (sliceCons q30s0 (sliceCons q30s1 sliceEnd))
def q30C := unpackCutData 2 [0,1,66,68,70,72]
def q30t : Tabs := (q30C.map (mkCut true q30Z),[],[[]],[2,5,6,9,13],[0,1,3,4,7,8,10,11,12,14,15])
theorem q30tp : TabsP true q30R q30T q30t := mkTabsP (cutsGood q30Zok (by decide +kernel)) (by decide +kernel)
def q30PM := q30t.mts.map (2 ^ ·)
def q30QM := q30t.xts.map (2 ^ ·)
def q30C16 := toC16 q30t.cuts
def q30K16 := toC16 (q30t.kws.map mkKwM)
theorem q30cfg : DagCfg true q30R q30T q30E q30t 6 6 2047 5 11 2048 (z7 11 5) (2 ^ 55 - 1) q30PM q30QM q30C16 q30K16 := mkDagCfg q30B q30tp (by decide +kernel)
def q30P : List (List Nat) := [[0,1,2,3,4,5]]
def q30d5 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q30l5 : LevelN true q30T 5 q30d5 := levelStep_fast (nl := 0) (nx := []) (decHints q30P 14 [2167322265482449970,992]) q30cfg (LevelN_nil true q30T 4) rfl rfl (by decide +kernel)
theorem q30L : LowN true q30R q30T 6 := lowSearch q30B q30l5 (by decide +kernel)

def q31T : Nat := 5642533481369980494
def q31R : List Nat := [0,1,2]
def q31E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5)]
theorem q31B : baseOK q31T q31R q31E = true := by decide +kernel
def q31Z : List SliceD := []
theorem q31Zok : ∀ a ∈ q31Z, SliceProp true q31R q31T a := sliceEnd
def q31C : List (Nat × List (Nat × Nat × Nat)) := []
def q31t : Tabs := (q31C.map (mkCut true q31Z),[],[[]],[1,2,3,6],[0,4,5,7])
theorem q31tp : TabsP true q31R q31T q31t := mkTabsP (cutsGood q31Zok (by decide +kernel)) (by decide +kernel)
def q31PM := q31t.mts.map (2 ^ ·)
def q31QM := q31t.xts.map (2 ^ ·)
def q31C16 := toC16 q31t.cuts
def q31K16 := toC16 (q31t.kws.map mkKwM)
theorem q31cfg : DagCfg true q31R q31T q31E q31t 0 0 15 4 4 16 4369 65535 q31PM q31QM q31C16 q31K16 := mkDagCfg q31B q31tp (by decide +kernel)
def q31d2 : List (List Nat) := [[w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l2 : LevelN true q31T 2 q31d2 := levelStep_fast (nl := 0) (nx := []) [] q31cfg (LevelN_nil true q31T 1) rfl rfl (by decide +kernel)
theorem q31L : LowN true q31R q31T 3 := lowSearch q31B q31l2 (by decide +kernel)

def q32T : Nat := 3336655287247318606
def q32R : List Nat := [0,1,2,3]
def q32E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5),(3,6,14)]
theorem q32B : baseOK q32T q32R q32E = true := by decide +kernel
theorem q32s0 : SliceProp true q32R q32T (61680,5,[0,1,3],false) := mkSlice (w := 4) q32B q28B q28L (by decide +kernel)
theorem q32s1 : SliceProp true q32R q32T (255,3,[0,1,2],false) := mkSlice (w := 0) q32B q31B q31L (by decide +kernel)
theorem q32s2 : SliceProp true q32R q32T (65280,3,[0,1,2],false) := mkSlice (w := 8) q32B q16B q16L (by decide +kernel)
def q32Z : List SliceD := [(61680,5,[0,1,3],false),(255,3,[0,1,2],false),(65280,3,[0,1,2],false)]
theorem q32Zok : ∀ a ∈ q32Z, SliceProp true q32R q32T a := (sliceCons q32s0 (sliceCons q32s1 (sliceCons q32s2 sliceEnd)))
def q32C := unpackCutData 3 [0,1,2,99,102,105,108]
def q32t : Tabs := (q32C.map (mkCut true q32Z),[],[[]],[1,2,3,6,9,10,11,13],[0,4,5,7,8,12,14,15])
theorem q32tp : TabsP true q32R q32T q32t := mkTabsP (cutsGood q32Zok (by decide +kernel)) (by decide +kernel)
def q32PM := q32t.mts.map (2 ^ ·)
def q32QM := q32t.xts.map (2 ^ ·)
def q32C16 := toC16 q32t.cuts
def q32K16 := toC16 (q32t.kws.map mkKwM)
theorem q32cfg : DagCfg true q32R q32T q32E q32t 7 7 255 8 8 256 (z7 8 8) (2 ^ 64 - 1) q32PM q32QM q32C16 q32K16 := mkDagCfg q32B q32tp (by decide +kernel)
def q32P : List (List Nat) := [[0,1,2,3,4,5,6]]
def q32d5 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q32l5 : LevelN true q32T 5 q32d5 := levelStep_fast (nl := 0) (nx := []) (decHints q32P 18 [2386346098393376067,253970]) q32cfg (LevelN_nil true q32T 4) rfl rfl (by decide +kernel)
theorem q32L : LowN true q32R q32T 6 := lowSearch q32B q32l5 (by decide +kernel)

def q33T : Nat := 2766941241238496870
def q33R : List Nat := [0,1,2,3]
def q33E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,10,14),(3,6,14)]
theorem q33B : baseOK q33T q33R q33E = true := by decide +kernel
def q33d4 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q33l4 : LevelN true q33T 4 q33d4 := spareStocksLevel (ws := spareWitnesses [41]) (by decide +kernel)
theorem q33L : LowN true q33R q33T 5 := lowSearch q33B q33l4 (by decide +kernel)

def q34T : Nat := 7371942126961976910
def q34R : List Nat := [0,1,2,3]
def q34E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5),(3,3,11)]
theorem q34B : baseOK q34T q34R q34E = true := by decide +kernel
theorem q34s0 : SliceProp true q34R q34T (43690,3,[1,2,3],true) := mkSlice (w := 1) q34B q2B q2L (by decide +kernel)
theorem q34s1 : SliceProp true q34R q34T (3840,3,[0,1],false) := mkSlice (w := 8) q34B q8B q8L (by decide +kernel)
theorem q34s2 : SliceProp true q34R q34T (3855,4,[0,1,3],false) := mkSlice (w := 0) q34B q9B q9L (by decide +kernel)
theorem q34s3 : SliceProp true q34R q34T (61440,3,[0,1],false) := mkSlice (w := 12) q34B q8B q8L (by decide +kernel)
theorem q34s4 : SliceProp true q34R q34T (61680,4,[0,1,3],false) := mkSlice (w := 4) q34B q29B q29L (by decide +kernel)
def q34Z : List SliceD := [(43690,3,[1,2,3],true),(3840,3,[0,1],false),(3855,4,[0,1,3],false),(61440,3,[0,1],false),(61680,4,[0,1,3],false)]
theorem q34Zok : ∀ a ∈ q34Z, SliceProp true q34R q34T a := (sliceCons q34s0 (sliceCons q34s1 (sliceCons q34s2 (sliceCons q34s3 (sliceCons q34s4 sliceEnd)))))
def q34C := unpackCutData 5 [2,1,0,4,3]
def q34t : Tabs := (q34C.map (mkCut true q34Z),[],[[]],[1,2,3,6,9,10,13,14],[0,4,5,7,8,11,12,15])
theorem q34tp : TabsP true q34R q34T q34t := mkTabsP (cutsGood q34Zok (by decide +kernel)) (by decide +kernel)
def q34PM := q34t.mts.map (2 ^ ·)
def q34QM := q34t.xts.map (2 ^ ·)
def q34C16 := toC16 q34t.cuts
def q34K16 := toC16 (q34t.kws.map mkKwM)
theorem q34cfg : DagCfg true q34R q34T q34E q34t 5 5 255 8 8 256 (z7 8 8) (2 ^ 64 - 1) q34PM q34QM q34C16 q34K16 := mkDagCfg q34B q34tp (by decide +kernel)
def q34P : List (List Nat) := [[0,1,2,15,3,5]]
def q34d4 : List (List Nat) := [[w37,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q34l4 : LevelN true q34T 4 q34d4 := spareStocksLevel (ws := spareWitnesses [42]) (by decide +kernel)
def q34x4 := toC16 q34d4
theorem q34n4 : 1 = q34d4.length := rfl
def q34d5 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q34l5 : LevelN true q34T 5 q34d5 := levelStep_fast (nl := 1) (nx := q34x4) (decHints q34P 23 [148941014434849571,963146539294]) q34cfg q34l4 q34n4 rfl (by decide +kernel)
theorem q34L : LowN true q34R q34T 6 := lowSearch q34B q34l5 (by decide +kernel)

def q35T : Nat := 2751178402020861486
def q35R : List Nat := [0,1,2,3]
def q35E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6),(3,3,11)]
theorem q35B : baseOK q35T q35R q35E = true := by decide +kernel
def q35d4 : List (List Nat) := [[w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q35l4 : LevelN true q35T 4 q35d4 := spareStocksLevel (ws := spareWitnesses [43]) (by decide +kernel)
theorem q35L : LowN true q35R q35T 5 := lowSearch q35B q35l4 (by decide +kernel)

def q36T : Nat := 2751248908204009038
def q36R : List Nat := [0,1,2,3,4]
def q36E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5),(3,3,11),(4,6,22)]
theorem q36B : baseOK q36T q36R q36E = true := by decide +kernel
theorem q36s0 : SliceProp true q36R q36T (43690,3,[1,2,3],true) := mkSlice (w := 1) q36B q2B q2L (by decide +kernel)
theorem q36s1 : SliceProp true q36R q36T (2863311530,4,[1,2,3,4],true) := mkSlice (w := 1) q36B q3B q3L (by decide +kernel)
theorem q36s2 : SliceProp true q36R q36T (3435973836,4,[0,2,3,4],true) := mkSlice (w := 2) q36B q5B q5L (by decide +kernel)
theorem q36s3 : SliceProp true q36R q36T (3840,3,[0,1],false) := mkSlice (w := 8) q36B q8B q8L (by decide +kernel)
theorem q36s4 : SliceProp true q36R q36T (3855,4,[0,1,3],false) := mkSlice (w := 0) q36B q9B q9L (by decide +kernel)
theorem q36s5 : SliceProp true q36R q36T (252641280,4,[0,1,3],false) := mkSlice (w := 16) q36B q9B q9L (by decide +kernel)
theorem q36s6 : SliceProp true q36R q36T (15728880,5,[0,1,4],false) := mkSlice (w := 4) q36B q28B q28L (by decide +kernel)
theorem q36s7 : SliceProp true q36R q36T (4026593280,4,[0,1,4],false) := mkSlice (w := 12) q36B q18B q18L (by decide +kernel)
theorem q36s8 : SliceProp true q36R q36T (61680,4,[0,1,3],false) := mkSlice (w := 4) q36B q29B q29L (by decide +kernel)
theorem q36s9 : SliceProp true q36R q36T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) q36B q30B q30L (by decide +kernel)
theorem q36s10 : SliceProp true q36R q36T (255,3,[0,1,2],false) := mkSlice (w := 0) q36B q31B q31L (by decide +kernel)
theorem q36s11 : SliceProp true q36R q36T (16711680,3,[0,1,2],false) := mkSlice (w := 16) q36B q16B q16L (by decide +kernel)
theorem q36s12 : SliceProp true q36R q36T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) q36B q32B q32L (by decide +kernel)
theorem q36s13 : SliceProp true q36R q36T (4278190080,4,[0,1,2],false) := mkSlice (w := 24) q36B q18B q18L (by decide +kernel)
theorem q36s14 : SliceProp true q36R q36T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) q36B q33B q33L (by decide +kernel)
theorem q36s15 : SliceProp true q36R q36T (65535,6,[0,1,2,3],false) := mkSlice (w := 0) q36B q34B q34L (by decide +kernel)
theorem q36s16 : SliceProp true q36R q36T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) q36B q35B q35L (by decide +kernel)
def q36Z : List SliceD := [(43690,3,[1,2,3],true),(2863311530,4,[1,2,3,4],true),(3435973836,4,[0,2,3,4],true),(3840,3,[0,1],false),(3855,4,[0,1,3],false),(252641280,4,[0,1,3],false),(15728880,5,[0,1,4],false),(4026593280,4,[0,1,4],false),(61680,4,[0,1,3],false),(4042322160,6,[0,1,3,4],false),(255,3,[0,1,2],false),(16711680,3,[0,1,2],false),(16711935,6,[0,1,2,4],false),(4278190080,4,[0,1,2],false),(4278255360,5,[0,1,2,4],false),(65535,6,[0,1,2,3],false),(4294901760,5,[0,1,2,3],false)]
theorem q36Zok : ∀ a ∈ q36Z, SliceProp true q36R q36T a := (sliceCons q36s0 (sliceCons q36s1 (sliceCons q36s2 (sliceCons q36s3 (sliceCons q36s4 (sliceCons q36s5 (sliceCons q36s6 (sliceCons q36s7 (sliceCons q36s8 (sliceCons q36s9 (sliceCons q36s10 (sliceCons q36s11 (sliceCons q36s12 (sliceCons q36s13 (sliceCons q36s14 (sliceCons q36s15 (sliceCons q36s16 sliceEnd)))))))))))))))))
def q36C := unpackCutData 17 [6,9,12,4,16,15,14,13,1,2,0,5,7,3,573,570,604,8,621,576,607,587,610,624,10,590,1664,567,601,618,584,496698,11,501067,157276,340023,335688,344392]
def q36t : Tabs := (q36C.map (mkCut true q36Z),[],[[]],[1,2,3,6,9,10,13,14,17,18,19,21,25,26,29],[0,4,5,7,8,11,12,15,16,20,22,23,24,27,28,30,31])
theorem q36tp : TabsP true q36R q36T q36t := mkTabsP (cutsGood q36Zok (by decide +kernel)) (by decide +kernel)
def q36PM := q36t.mts.map (2 ^ ·)
def q36QM := q36t.xts.map (2 ^ ·)
def q36C16 := toC16 q36t.cuts
def q36K16 := toC16 (q36t.kws.map mkKwM)
theorem q36cfg : DagCfg true q36R q36T q36E q36t 38 38 131071 15 17 131072 (z7 17 15) (2 ^ 255 - 1) q36PM q36QM q36C16 q36K16 := mkDagCfg q36B q36tp (by decide +kernel)
def q36W : Array Nat := #[w1,w0,w3,w4,w2,w10,w13,w37,w11,w14,w17,w55,w167,w51,w228,w27,w35,w134,w229,w80,w207,w25,w16,w73,w8,w77,w78,w70,w268,9838263652007315626,12286007253059807872,w265,w305,18429010879589711808,8608349214746279936,w20,w266,w59,w267,w98,w142,w126,w81,w186,w61,w166,w208,w74,w88,w68,w108,w119,w89,w90,w71,12316969972951591662,12259548201515919906,w127,w168,w209,w210,w128,w169,14757394382794312704,w28,w9,w34,w15,w303]
def q36d5_0 : List (List Nat) := maskRows q36W [0,2,4,3] [20287,33647]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l5_0 : LevelN true q36T 5 q36d5_0 := levelStep_fast (nl := 0) (nx := []) [6,6,6,5] q36cfg (LevelN_nil true q36T 4) rfl rfl (by decide +kernel)
def q36d5_1 : List (List Nat) := maskRows q36W [0,1,7,2,3] [495,535,559,631,1019]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l5_1 : LevelN true q36T 5 q36d5_1 := spareStocksLevel (ws := spareWitnesses (List.range' 112 5)) (by decide +kernel)
def q36d5 := (q36d5_0 ++ q36d5_1)
theorem q36l5 : LevelN true q36T 5 q36d5 := (LevelN_append q36l5_0 q36l5_1)
def q36x5 := toC16 q36d5
theorem q36n5 : 7 = q36d5.length := rfl
def q36h6 : Array Nat := #[10499,4359,524555,137612,14733,18767,20755,12629,27030,31127,22873,16731,29084,24989,8606,115103,2175]
def q36d6_0 : List (List Nat) := maskRows q36W [0,1,2,3,4] [503,20431,20639,539,655,567,13919,27223,22879,687,16119,16159,49715,1039,367,25063,27239,635,1071,1103,27635,607]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l6_0 : LevelN true q36T 6 q36d6_0 := levelStep_fast (nl := 7) (nx := q36x5) (deltaRead 38 0 (hExpand q36h6 6 8 64 256 [0x2ff5b9c8a8fd5d6e7eaeb7502bfbc420d79f2164ae35dd7ce45477dd21c21030843e8fd0876f354690d36434fa3101011722b,0x28bd01010180c5d8bb0180c0fffb5e6ef37ff988c4711c43a1d1c638c3b0ec73eafff057,0xbe8c459164391621e8b31661d8762dca11802f34d510d368a213510990c1093e422f90b8109101e4c611722ff21e3098c849af28d636434fa3e8e2388d79b79a743a39,0x76f3f6f73edeee4226bb341d203dd08bae6e8dddf77c851d90a10fb5e3548d90d142100101e1fd403f7dd7dd0,0x1f8f5c438fc077d1f41f786f082020f6f0e3ff6f7b6f1ede621883ce874,0x8f3f1ff73ebb98b83cc74c77c571eeaf747ce2e73ff138f738f338fae3,0x1df47d01010e45a87a2815c39fabc3d40aff06bcdde6fff310c459164575babd657,0x17f8f691737871fe1c7fede1f342687c787263e3d71203c603fb12400d,0x36480f605e69bb1e354f6c358450434d52ec6ec56d5aa])) q36cfg q36l5 q36n5 rfl (by decide +kernel)
def q36d6_1 : List (List Nat) := maskRows q36W [2,1,0,3,4,5] [45403,671,31965,479,41303,157399,637,635,49871,41175,54359,701,507,559,751,1086,2366,2415,1327,2487,1143,887,823,607,63,45277,45275,45327,49935,45655,32719,33871,31887,49743,54231,2591,2655,2719,2783,37391,112527,37519,121487,2847,2911,1823,1887,51087,51151,2975,3039,3103,3167,3231,3295,3359,3423,3487,3551,3615,3679,3743,3807,3871]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l6_1 : LevelN true q36T 6 q36d6_1 := by apply spFour (ws := spareWitnesses (List.range' 44 64)) 16 <;> decide +kernel
def q36d6_2 : List (List Nat) := maskRows q36W [0,1,2,4,3] [1983,2015,2047,2079]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l6_2 : LevelN true q36T 6 q36d6_2 := spareStocksLevel (ws := spareWitnesses [108,109,110,111]) (by decide +kernel)
def q36d6 := (q36d6_0 ++ (q36d6_1 ++ q36d6_2))
theorem q36l6 : LevelN true q36T 6 q36d6 := (LevelN_append q36l6_0 (LevelN_append q36l6_1 q36l6_2))
def q36x6 := toC16 q36d6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36n6 : 90 = q36d6.length := by
  simp only [q36d6,List.length_append,q36d6_0,q36d6_1,q36d6_2,wireMaskSize,wireBankSize] <;> rfl
def q36h7 : Array Nat := #[4287,25159,41675,49997,54222,623567,1049055,570083,33511,17131,13039,21235,45941,1014,37879,29435,8959]
def q36d7 : List (List Nat) := maskRows q36W [0,1,2,4,3] [319,223,351,255,735,2111,279,2143,383,375,799,831,767,2175,2207,2239,863,895,431,415,399,479]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l7 : LevelN true q36T 7 q36d7 := levelStep_fast (nl := 90) (nx := q36x6) (deltaRead 38 0 (hExpand q36h7 7 8 128 256 [0xe29f53fc540a838e511dd11de3944353f33f34435457d8a851db11456a1f98a8951714fb150314458a21db13ea3510a2b8515c51162884f510a2b8515a214468ed11a2b51e88e2a4511a21da88515c544a8bd549954a9541a9589517951b,0x6a5ca7d4c94d29a5d53fa938ea8bf546fa9fd4dd63ac54de7696e8bd4eda5ca3753f49667d50cf696a6aa3e4a26aa51da5ea3745e905179aa9d17c55499da8dcd8a7d557aa9355bae512df5bc73ad4fcf59a2da,0xf5ec4751463d8a7dd549c557ab18a24c516ab389f56a8b518c28c63aa25d516ea7f5463ac7545a8951ea25462add12c76a2545bb516a312a9555b1502aacb945372de392d4fab99ed2cd19abba4bd344a26f62a04aa562abd58,0xe254525466af4a7d5f94d29a58a28c5199ea333613519a2947e8a4dda8a62b04ced4666d9c2b0f0ac5be6ffaf86b9ee47239ec0d839f143ffc1be6c,0x17c706c1cedb0f8d92e2b1cb8ac9be6ffaff3fdbe3497b9128e7b12c4b7cd87c50fff25c96c7c706c,0x17f607c69db4000294d4bab357be28e565acd473e28e567ad1473e0c4b12f8d0ce82694d2f8d0cd69c856a,0x19a87a6d0f9bf9bf834cd36d0cfb2467da3256bc95b3e6ffbfb59d67d98c9e9e3e3419d143c7c68,0xe759d2878d1fd7f4f83467467466b6e6b767ea1f9a1f9a1f51aa655aabf43fea1eeea1efa87bba87bb7fbf6fe25897253a5deb2cbba5e11e0,0x3c9ce771e4788adf015c393b93bc23d1c8ed1b8371bf23c46a35198d4663b791e20ae305728371b8e46a33198d7a3d8,0xcd89b939cef59bb8f11e3939cee3c23dc9dc9de11e0e15cf95d38c0df363e287ff83639bfebfcff6f8d39e,0x3c8e473db073e38363fb039db7f1d715d7ae2bb6c737fd7c35d7b91d473d8e98d8f8a1ffe0df361f,0x8e75ceb600f89fd27fc686759aef90af1dc7c686741dfaefd69fd1f37f37f0699d0cfb2,0x28cfb2579c95eb47cdff7f6b3acfb3193d3c7c68675dc7c68ce8ee343faf834ce8c74c72739deb3f7,0x23c8f115ee02be73a9dd77ebbf5e11e0e4ee4ef08f4723706fc235198d467c815f60afde20dc6e391a8cc6635e,0xc7b03939cef5a3b8f08f72739dc788f1c9dc9de11e23c547aa756e99786e9a6c7c537ff86c7c6fdbf036,0x27f705138289c144e0a27bf6ffaf86b6606c7c77ff88f479be6c7c788f479b079b0f1ff7fc8,0xd138a27144e289efdbf8a9155297d60d8f8a71fdd3cd8f8d8a554ba98533f8d0cebc8f19aff90b01f1a19d7847b360721db4,0xff4787fdf37f37a07b4f68])) q36cfg q36l6 q36n6 rfl (by decide +kernel)
def q36x7 := toC16 q36d7
theorem q36n7 : 22 = q36d7.length := rfl
def q36h8 : Array Nat := #[11,2076,797,1822,1055]
def q36d8 : List (List Nat) := [[w1,w0,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l8 : LevelN true q36T 8 q36d8 := levelStep_fast (nl := 22) (nx := q36x7) (deltaRead 38 0 (hExpand q36h8 3 3 8 8 [0x20b0b87c6585cf8dec57297be])) q36cfg q36l7 q36n7 rfl (by decide +kernel)
theorem q36L : LowN true q36R q36T 9 := lowSearch q36B q36l8 (by decide +kernel)

def q37T : Nat := 3973933190001098510
def q37R : List Nat := [0,1,2,3,4,5]
def q37E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5),(3,8,0),(4,3,19),(5,14,46)]
theorem q37B : baseOK q37T q37R q37E = true := by decide +kernel
theorem q37s0 : SliceProp true q37R q37T (93823560581120,3,[1,2,3],false) := mkSlice (w := 32) q37B q0B q0L (by decide +kernel)
theorem q37s1 : SliceProp true q37R q37T (93823560602965,4,[1,2,3,5],false) := mkSlice (w := 0) q37B q1B q1L (by decide +kernel)
theorem q37s2 : SliceProp true q37R q37T (6148820866244280320,3,[1,2,3],false) := mkSlice (w := 48) q37B q0B q0L (by decide +kernel)
theorem q37s3 : SliceProp true q37R q37T (6148820867675914240,4,[1,2,3,5],false) := mkSlice (w := 16) q37B q1B q1L (by decide +kernel)
theorem q37s4 : SliceProp true q37R q37T (11141290,3,[1,2,4],true) := mkSlice (w := 1) q37B q2B q2L (by decide +kernel)
theorem q37s5 : SliceProp true q37R q37T (47851476196393130,4,[1,2,4,5],true) := mkSlice (w := 1) q37B q3B q3L (by decide +kernel)
theorem q37s6 : SliceProp true q37R q37T (2863311530,4,[1,2,3,4],true) := mkSlice (w := 1) q37B q4B q4L (by decide +kernel)
theorem q37s7 : SliceProp true q37R q37T (14699973487531969536,4,[0,2,4,5],true) := mkSlice (w := 10) q37B q5B q5L (by decide +kernel)
theorem q37s8 : SliceProp true q37R q37T (3435973836,4,[0,2,3,4],true) := mkSlice (w := 2) q37B q6B q6L (by decide +kernel)
theorem q37s9 : SliceProp true q37R q37T (14757395258967641292,5,[0,2,3,4,5],true) := mkSlice (w := 2) q37B q7B q7L (by decide +kernel)
theorem q37s10 : SliceProp true q37R q37T (983040,3,[0,1],false) := mkSlice (w := 16) q37B q8B q8L (by decide +kernel)
theorem q37s11 : SliceProp true q37R q37T (4222124650659840,3,[0,1],false) := mkSlice (w := 48) q37B q8B q8L (by decide +kernel)
theorem q37s12 : SliceProp true q37R q37T (983055,4,[0,1,4],false) := mkSlice (w := 0) q37B q9B q9L (by decide +kernel)
theorem q37s13 : SliceProp true q37R q37T (4222189075169280,4,[0,1,4],false) := mkSlice (w := 32) q37B q9B q9L (by decide +kernel)
theorem q37s14 : SliceProp true q37R q37T (252641280,4,[0,1,3],false) := mkSlice (w := 16) q37B q10B q10L (by decide +kernel)
theorem q37s15 : SliceProp true q37R q37T (1085086035219578880,4,[0,1,3],false) := mkSlice (w := 48) q37B q10B q10L (by decide +kernel)
theorem q37s16 : SliceProp true q37R q37T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) q37B q11B q11L (by decide +kernel)
theorem q37s17 : SliceProp true q37R q37T (1085102592318504960,5,[0,1,3,4],false) := mkSlice (w := 32) q37B q11B q11L (by decide +kernel)
theorem q37s18 : SliceProp true q37R q37T (264913582878960,5,[0,1,3,5],false) := mkSlice (w := 4) q37B q12B q12L (by decide +kernel)
theorem q37s19 : SliceProp true q37R q37T (4042260480,3,[0,1,3],false) := mkSlice (w := 20) q37B q0B q0L (by decide +kernel)
theorem q37s20 : SliceProp true q37R q37T (17361376567555522560,4,[0,1,3,5],false) := mkSlice (w := 20) q37B q13B q13L (by decide +kernel)
theorem q37s21 : SliceProp true q37R q37T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) q37B q14B q14L (by decide +kernel)
theorem q37s22 : SliceProp true q37R q37T (17361641481138401520,6,[0,1,3,4,5],false) := mkSlice (w := 4) q37B q15B q15L (by decide +kernel)
theorem q37s23 : SliceProp true q37R q37T (1095216660480,3,[0,1,2],false) := mkSlice (w := 32) q37B q16B q16L (by decide +kernel)
theorem q37s24 : SliceProp true q37R q37T (1095216660735,4,[0,1,2,5],false) := mkSlice (w := 0) q37B q17B q17L (by decide +kernel)
theorem q37s25 : SliceProp true q37R q37T (16711680,4,[0,1,2],false) := mkSlice (w := 16) q37B q18B q18L (by decide +kernel)
theorem q37s26 : SliceProp true q37R q37T (71776119061217280,4,[0,1,2],false) := mkSlice (w := 48) q37B q18B q18L (by decide +kernel)
theorem q37s27 : SliceProp true q37R q37T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) q37B q19B q19L (by decide +kernel)
theorem q37s28 : SliceProp true q37R q37T (71777214294589695,7,[0,1,2,4,5],false) := mkSlice (w := 0) q37B q20B q20L (by decide +kernel)
theorem q37s29 : SliceProp true q37R q37T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q37B q21B q21L (by decide +kernel)
theorem q37s30 : SliceProp true q37R q37T (281470681808895,8,[0,1,2,3,5],false) := mkSlice (w := 0) q37B q23B q23L (by decide +kernel)
theorem q37s31 : SliceProp true q37R q37T (18446462598732840960,5,[0,1,2,3],false) := mkSlice (w := 48) q37B q24B q24L (by decide +kernel)
theorem q37s32 : SliceProp true q37R q37T (18446462603027742720,7,[0,1,2,3,5],false) := mkSlice (w := 16) q37B q25B q25L (by decide +kernel)
theorem q37s33 : SliceProp true q37R q37T (4294967295,8,[0,1,2,3,4],false) := mkSlice (w := 0) q37B q27B q27L (by decide +kernel)
theorem q37s34 : SliceProp true q37R q37T (14714328930390887475,9,[0,1,2,4,5],false) := mkEqualSlice (rows := equalRows [2,3,4,3,5,6]) (cols := [2,3,4,3,5,6]) q37B q36B q36L (by decide +kernel)
def q37Z : List SliceD := [(93823560581120,3,[1,2,3],false),(93823560602965,4,[1,2,3,5],false),(6148820866244280320,3,[1,2,3],false),(6148820867675914240,4,[1,2,3,5],false),(11141290,3,[1,2,4],true),(47851476196393130,4,[1,2,4,5],true),(2863311530,4,[1,2,3,4],true),(14699973487531969536,4,[0,2,4,5],true),(3435973836,4,[0,2,3,4],true),(14757395258967641292,5,[0,2,3,4,5],true),(983040,3,[0,1],false),(4222124650659840,3,[0,1],false),(983055,4,[0,1,4],false),(4222189075169280,4,[0,1,4],false),(252641280,4,[0,1,3],false),(1085086035219578880,4,[0,1,3],false),(252645135,5,[0,1,3,4],false),(1085102592318504960,5,[0,1,3,4],false),(264913582878960,5,[0,1,3,5],false),(4042260480,3,[0,1,3],false),(17361376567555522560,4,[0,1,3,5],false),(4042322160,4,[0,1,3,4],false),(17361641481138401520,6,[0,1,3,4,5],false),(1095216660480,3,[0,1,2],false),(1095216660735,4,[0,1,2,5],false),(16711680,4,[0,1,2],false),(71776119061217280,4,[0,1,2],false),(16711935,6,[0,1,2,4],false),(71777214294589695,7,[0,1,2,4,5],false),(65535,5,[0,1,2,3],false),(281470681808895,8,[0,1,2,3,5],false),(18446462598732840960,5,[0,1,2,3],false),(18446462603027742720,7,[0,1,2,3,5],false),(4294967295,8,[0,1,2,3,4],false),(14714328930390887475,9,[0,1,2,4,5],false)]
theorem q37Zok : ∀ a ∈ q37Z, SliceProp true q37R q37T a := (sliceCons q37s0 (sliceCons q37s1 (sliceCons q37s2 (sliceCons q37s3 (sliceCons q37s4 (sliceCons q37s5 (sliceCons q37s6 (sliceCons q37s7 (sliceCons q37s8 (sliceCons q37s9 (sliceCons q37s10 (sliceCons q37s11 (sliceCons q37s12 (sliceCons q37s13 (sliceCons q37s14 (sliceCons q37s15 (sliceCons q37s16 (sliceCons q37s17 (sliceCons q37s18 (sliceCons q37s19 (sliceCons q37s20 (sliceCons q37s21 (sliceCons q37s22 (sliceCons q37s23 (sliceCons q37s24 (sliceCons q37s25 (sliceCons q37s26 (sliceCons q37s27 (sliceCons q37s28 (sliceCons q37s29 (sliceCons q37s30 (sliceCons q37s31 (sliceCons q37s32 (sliceCons q37s33 (sliceCons q37s34 sliceEnd)))))))))))))))))))))))))))))))))))
def q37C := unpackCutData 35 [16,22,18,17,27,31,14,12,32,5,28,25,33,13,1,30,10,7,6,9,0,29,34,3,8,21,1290,4,1220,15,1292,3423,26,1188,1222,1189,1293,1294,1223,3460,4895,4548,1224,3429,3600,1259,2,1182,2518,3422,2519,24,1258,4618,19,1255,4899,3462,20,1185,762820,4825,3499,2483,2445,2517,1183,2378,2343,1354180,641059,2410,1253,3495,1356420,2305,4580,1059658,4755,3530,2550,623135,3425,2554,3775,4615,4720,3705,1345185,5035,780743,2484,1228810,479460,5000,1058468,1252,4829,504170,506655,199637,2449,3565,327455,11,918815,309535,505290,1076385,1228705,1228740,1347425,623139,504065,2342,488735,2379,5004,305825,1354184,323815,477223,504138,209680,1345189,1166020,1228775,1059798,506795,780740,879370,917380,4689,874019,879265,300298,306945,309539,1058535,496260,918955,300228,1058465,1157028,305930,309255,307085,780744,200720,1157098,318218,619530,505185,882975,487335,917450,631748,1158358,217558,917625,505465,2309,2344,3744,3779,1363109,870309,1067460,1336260,326055,327459,190643,1346519,478624,4759,1067464,318499,1058574,486145,477224,486219,1346379,1158218,486250,881785,881855,882905,1231015,505259,497380,506375,199565,199670,917695,918745,1275920,200825,200895,487615,3670,879372,1277009,3639,4864,308069,308139,1049544,771819,870379,317099,771854,504139,1338500,630629,871674,891939,479464,488455,1355444,1364439,199674,200685,3674,3635,1356704,23,4584,4619,3604,4724,771749,477259,299179,1228709,300579,308065,762824,316118,1228779,789770,1076494,325110,504069,495144,1068584,1355304,871499,638539,504174,871639,487339,190644,217559,217594,191764,209684,202019,219939,506659,506414,327385,1336334,1347635,792150,1347670,2414,3464,296974,305829,619429,298234,1228744,323819,619499,316119,780814,789774,305934,870414,326059,325114,1228814,593669,871429,584919,593739,594789,594859,952104,595139,596189,596259,1050664,1337384,1364299,611659,603819,620619,1229899,605219,1059694,871534,1336264,1168229,873739,621669,1204069,873879,1230949,1239909,478344,630699,639659,1231019,497384,1070824,506379,199569,217489,1059729,208564,632029,632099,1068724,199639,638714,952279,639939,1230039,1238999,4794,200759,218679,192884,210804,201879,219799,191904,209824,496544,200899,218819,505539,488739,193164,211084,479884,309220,496299,1277079,1158323,640708,1347674,201809,789669,789665,628389,628388,298199,298198,307050,308170,307190,495210,789735,610535,897255,477290,1058570,307019,307159,478340,789739,620759,3569,870373,628494,648619,762894,296900,299140,1174948,637348,1192869,323780,583620,610500,870340,897220,317023,318148,314890,870372,1175018,637418,326020,1246730,497699,1059585,477222,477189,880385,620549,620545,1229829,604868,1077614,1059690,209855,880490,612775,791905,881680,765060,478379,621739,880597,309469,962180,505504,1355409,479779,881750,791975,1195109,792010,299109,962250,899775,766180,793095,620790,622015,1059830,496575,792045,944400,765200,1231120,766320,873914,793235,793515,1195179,766184,1052904,1196299,650019,488389,506589,916365,916470,1196579,506309,1050804,1230945,1231190,927775,487269,487265,218710,487545,218675,505535,1231155,738142]
def q37t : Tabs := (q37C.map (mkCut true q37Z),[],[[]],[1,2,3,8,9,10,11,12,13,14,17,18,21,24,25,26,28,29,30,33,34,35,37,40,41,42,43,44,45,49,50,53,56,57,58,60,61],[0,4,5,6,7,15,16,19,20,22,23,27,31,32,36,38,39,46,47,48,51,52,54,55,59,62,63])
theorem q37tp : TabsP true q37R q37T q37t := mkTabsP (cutsGood q37Zok (by decide +kernel)) (by decide +kernel)
def q37PM := q37t.mts.map (2 ^ ·)
def q37QM := q37t.xts.map (2 ^ ·)
def q37C16 := toC16 q37t.cuts
def q37K16 := toC16 (q37t.kws.map mkKwM)
theorem q37cfg : DagCfg true q37R q37T q37E q37t 466 466 134217727 37 27 134217728 (z7 27 37) (2 ^ 999 - 1) q37PM q37QM q37C16 q37K16 := mkDagCfg q37B q37tp (by decide +kernel)
def q37W : Array Nat := #[w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w12,w10,w11,w13,w14,w15,w16,w18,w17,w19,w20,w21,w22,w23,w24,w25,w26,w27,w29,w28,w30,w31,w32,w33,w36,w34,w38,w40,w35,w41,w39,w42,w43,w45,w46,w44,w48,w47,w49,w50,w52,w53,w54,w56,w57,w58,w59,w62,w60,w63,w51,w64,w37,w61,w65,w66,w67,w69,w72,w68,w71,w75,w76,w70,w74,w82,w83,w81,w84,w85,w86,w79,w87,w91,w80,w92,w93,w94,w95,w55,w96,w99,w88,w100,w101,w102,w89,w103,w73,w90,w77,w78,w104,w105,w106,w98,w107,w97,w109,w110,w111,w112,w113,w114,w115,w116,w117,w118,w120,w108,w121,w122,w123,w124,w125,w119,w129,w130,w131,w132,w133,w135,w136,w137,w138,w139,w140,w127,w128,w126,w141,w143,w144,w145,w146,w147,w148,w149,w150,w151,w152,w153,w154,w155,w156,w157,w158,w159,w160,w161,w142,w162,w163,w164,w134,w165,w170,w171,w172,w173,w174,w175,w176,w177,w178,w179,w180,w181,w182,w183,w184,w185,w187,w188,w189,w190,w191,w192,w193,w194,w195,w196,w197,w198,w199,w200,w201,w202,w168,w203,w169,w204,w205,w206,w211,w212,w213,w214,w215,w216,w217,w218,w219,w220,w221,w222,w223,w224,w186,w225,w226,w227,w230,w231,w232,w233,w234,w235,w236,w237,w238,w239,w240,w241,w242,w243,w244,w245,w246,w210,w209,w247,w248,w166,w208,w249,w250,w251,w252,w253,w254,w255,w256,w257,w258,w259,w260,w261,w262,w263,w264,w269,w270,w271,w272,w273,w274,w275,w276,w277,w278,w279,w280,w281,w282,w283,w284,w285,w286,w287,w288,w289,w290,w291,w292,w293,w294,w295,w207,w296,w297,w298,w299,w300,w301,w302,w306,w307,w308,w309,w310,w311,w312,w313,w314,w315,w316,w317,w318,w319,w320,w321,w322,w323,w324,w325,w326,w327,w328,w329,w330,w331,w332,w333,w334,w335,w336,w337,w338,w266,w339,w340,w267,w341,w229,w342,w265,w343,w344,w345,w346,w347,w348,w349,w350,w351,w352,w353,w354,18446744072277852160,18422668071885502208,22519028934246640,18134574035108557568,17216961131469209838,18446744071570489472,9259542125160231152,7378697627765833728,1717986918,289371729418259982,18446744069684072464,17361641480868913376,1157442769182060784,13889359544787725034,18432388630846439308,1437226410,w304,22518345776558320,6076759957906455804,17294098181180684970,868082075134872652,868082076212825228,12297643942965019138,18446729784353354496,18446462603027763280,18446462603027792064,4278910730,868082077278194700,868082074056969420,4109694196,4294919236,4294954188,71777214294589440,18432951589394120654,4042324730,4294770684,18446744069667032844,18446744072277887112,1085099281151364108,1085102592520621068,17578661986767729648,w228,150117696964744,8584554829632927522,w268,9838263503822522376,18446725308997431022,17216961135731736318,2459565875955630594,4899991162510656512,4966983229185606894,4919131755953583348,4919131751911261188,14757395259506617580,14757395256811736140,12442509728149187756,18014673391583296000,14757395259809791742,14757395255599039492,3675556330426479362,14757395255666411528,3689348813916602882,18446744070762025040,w305,18422818335616598010,17361640450346250240,14757395259825520622,47851476185907210,18446744072648442048,71777214291247308,6147507294877799760,6148914691152302160,14757395258765525184,18432388776879521774,57421917464559854,14757432784955899904,18229688233384271068,868223361301122188,185439508015272,12297829383550986986,12297829380317129258,14757448241684217084,18158790778715962368,12297829383887847166,12297829379643408898,192062347587246,12297829379744466952,6148914689872233476,17361429550272098352,935637099275357436,12297829382742522554,12297829381934058122,18446556353573901636,18432388630853779452,18432388626811457292,12297829383904362490,12297829379610378250,14757395259826438140,12297829382478277370,12297829382462548490,14757395258970787068,9838263507056380104,2459565876764095026,47851476201636090,12297641736699248640,17216961134923271886,4919131755145118916,9838263506517403816,4919131753258701908,57421771438817532,2459565878650512034,6148914691236495360,14757395258967588864,14757170958595522764,17216961134384254478,5787390436101386480,18446731931836957764,1077997808,18374392862535992388,289371730496253678,17216961135462190606,18422806610350634240,18374401692988787916,17216961135462239950,9838113390167851008,150117696993528,4629947670692159712,4919319398965051392,1145368302,1012762423775395582,18446727585330098432,1012746970213515264,15453292392174,18441958926075232014,1224997794385817856,17506321822772232706,11038066014970,18422801112792494080,1083678664625356800,16535624155050,1157478087220277296,289548338473512622,w303,18445336634395918080,18378344619265818382,17510260337595707648,18446744069616700942,17578659787946590208,14757395258361292968,5787249148857184368,18422818155222728576,6125035132626697984,18446744072277885056,6148961049681854464,4340344141888880640,66228395719740,868082074865384508,868068832420036608,868082074056981756,1084258158798241788,4287168392,5787214514240901360,18446744072277893120,14757395258428665004,12297641735351861376,12297679264776061442,12297641735351869440,4289396480,4177066232,18446744069549328392,4278124286,1085102592554307086,61166,4076008178,18446744069448270338,18446744069481956356,13527612320720289792,5787401474167339770,4294639610,18446744069415239690,18374966859415617290,4210096880,18446744069666901770,4042977530,4126209520,18446744069667228170,4243651824,281457796907004,18446744069667228684,18446744069431296204,4042325244,1148435428713435120,1080880407537319920,4919140583441976396,18446744072277854730,3435986172,4278255600,14757395258967653628,18446744069667229440,4042326000,17216961135462239436,9838263505978436266,17578661999652630768,18229723555195309260,9847833801217706154,18446593444911478528,9871608910517829632,8391460049216894068,13310591802206107832,614750729487779976,9261793957447762056,9838254675525664896,9838113972397015176,9838263503696691336,5642533481369980494,16493559407081481444,3327647950551526958,16348879061405328098,71495735022846206,18441677528422547456,281397667364846,18441958921796059136,17221464803810143998,17216945682169913568,1229781834440708112,17216960113260031488,1229782865232859392,68117983761924338,18384537150373756928,2450558539798815234,2459563668881416224,2459565879997952754,2459565730465718784,18446462603027760196,307375364743889988,4968672104816067828,4630896978723881028,4919127337762832448,13527600178847789232,13527611517561453312,4919056986198507588,4919131756126601028,4919131751848345668,18441395967546425324,66429108131463404,17072020291429597184,260498356497644,17072280785811144704,14766402595663432940,6866968313454157644,18389040823002136370,14073963587174450,3689067335470166834,14771469222554815742,14757395258900269256,3689348814725067314,57984729979158734,18446678949120427204,4268005072857399296,14702225321705917448,18446743021442563850,280418414821130,18446744073693495050,14757958217511128270,18446731983376610560,14757395259001327310,14757395258832897220,17709549861013353924,18436892299198529500,61925439783567580,18414373957459050380,8286749760128316160,8319119874441871360,10091594850547567628,23644258826453076,18427322003959250874,23925665083752516,23925738097082436,1128731879691390890,18225219886847425772,14974134298210127822,23925716623360080,18422537960146206890,18422818331333099690,3689348814740796194,14757395255536123972,14766740231632584704,225322574335214,14766965550768717824,3472891254771167282,18220716218499529948,3689348813885145122,14757395258969869550,47288517652906152,913681716079365294,38844139500601482,47851330167505032,47851476194164872,47851433246720160,47851480228229370,5479838462302243852,14355369844473890,18389322229259435810,18229705894289796332,868152717679021132,18229725762808512254,18229714724742558964,868073243604157444,57571305017084108,868260890725363374,18432201129758315844,17578661998288347810,14355442857803810,18432388630846177160,3674993373023860480,18389322302272765730,18229723554925833452,18432388630852861934,57421771437900014,14757170082994847744,225176545455854,18229723554656345308,868082076785487534,16927342153366634496,258290743306986,16927600440168677376,3038240899322216448,46359877003818,18422255377067868072,12152963597288865792,18398611118241414996,18446555322781750356,12369980804383309824,12297266423929547432,6148633211964773716,12321473641299487486,12250540864820128258,12297829382439348392,6148914691219674196,12586998011477753856,12297829382540406446,12297829382338290338,52355144544288954,13455066839855529984,205308026731194,8430867147260982528,8463800220084338688,12302333050820930234,12288822045777242762,17197558131071778816,262413911912106,13473286821273844474,9946914504871414282,6158484985041911808,12302426809957023744,18446727310452191424,18080539541171272426,732409065076558378,12659248767391674286,11574990612635754658,18432372086636605632,14355429974016048,12297829382470806152,6148914691235403076,12297829383903576046,12297829379611951138,6125026336533673728,6148952219229093888,18398892524498714436,18085025548613642986,723437050191817258,18084972565897067194,723543015624968842,6124988953708754688,18398892597512044356,18446556426588341316,12297641735638155264,18085043209249680106,723401728919743018,12297641736497135616,187647121223406,18085043208441215674,723401730536671882,14450019894223751304,18062249259728240640,275608051448490,14142644529479861316,768426686599004160,11725260720810,12605204747216924398,11683078652985254434,17216398176918761196,15986896717943201244,13527330841448594362,9838826464521914506,14757395255532453900,2464069544842502706,12320159733493923840,187990718589690,17207953798766456526,6193951373273333760,9847270842674219176,4923635421337109588,14770680881307451392,225382703877372,14770906260572209152,10126498280243760264,12657929705625354240,193144679346090,5495601301519879236,16928726361196915438,3036035425025272354,17216958927849057516,18422818292661682080,15987177093408349404,9838267921204808844,18398892576038322000,17216956720235866858,2459574706947369514,13527611216913742522,9838265713591618186,18389322289388977968,9838334149600528584,2459583537400132146,47851819793776890,17216925813651197646,4919273040233415876,9838298827789478056,4919149413894739028,57421977594102012,17216890491840147118,2459707163738808994,17216961135428562156,4919131753123957836,15987178197198101724,9838263506045799564,17216961135394876138,2459565876629350954,13527612320703494842,9838263506012113546,13889313185719185648,12297829383815232170,12297829379788638890,14757395255746366668,18422818334269157290,47851478880788650,57421774656946380,6148820867675934800,14757170082422243520,3689292520605560880,12297829382473054970,14757395258967591948,17216960989433360076,6148915419949301760,15987178124200500684,13527612247705893802,9838263652007315626,14757395474574999552,18085042865921784490,723402415575534250,18229723349036891340,9838338272769133704,4919281286570626116,17216886368671541998,2459715410076019234,18084955248588925690,723577650241251850,868293180289502220,9838263507119295624,12297641736777891840,187647121227690,4919131755270949956,2459565878776343074,18085043208176970490,723401731065162250,4919131752989248716,15987178197214940364,9838263505978445004,18398892597513158400,17216961135462230698,2459565876494641834,13527612320720333482,18389322302273879808,18085043209519147690,723401728380807850,18446744073625336570,168430090,18082228416801733360,17721934948970067440,1085097073538173450,4294945450,1085102592486935050,17361641481306831610,18446744073659022588,202116108,18226345803934399728,71776995251257548,17361654726817545468,18446744069414636748,17361641481340517628,18442521880339415040,18446744073708568560,14703351238792891404,12297917687000660730,14757183328101338124,18374967890207113200,18446744069414646000,1085102528146640640,17361657973812822000,17361641481390063600,1085102592571146240,9799982325021313024,15924971278159633664,18446500132451983906,37529424241186,75058848482372,18446743708637331370,18446463333172183210,730144440490,18446743854666219468,281251638476748]
def q37d4 : List (List Nat) := maskRows q37W [50,261,5,11,222,2] [6076359,31,22457,84653789792]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l4 : LevelN true q37T 4 q37d4 := levelStep_fast (nl := 0) (nx := []) [] q37cfg (LevelN_nil true q37T 3) rfl rfl (by decide +kernel)
def q37x4 := toC16 q37d4
theorem q37n4 : 4 = q37d4.length := rfl
def q37d5_0 : List (List Nat) := maskRows q37W [2,0,3,1,11,7,50,5,57,223,13,262,4,296] [1786085,3653873,7618801,4292852,5734517,8471,795,4260233231,6669190155,7667983,1803,121862,4907023,4899339,100079626,612366]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l5_0 : LevelN true q37T 5 q37d5_0 := levelStep_fast (nl := 4) (nx := q37x4) [466,467,468,466,467,468,6,6,469,6,482,18,2,2,710,711,21,21,20,472,7] q37cfg q37l4 q37n4 rfl (by decide +kernel)
def q37d5_1 : List (List Nat) := maskRows q37W [1,0,3,2] [103175,7519,391147,4277585619]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l5_1 : LevelN true q37T 5 q37d5_1 := spareStocksLevel (ws := spareWitnesses (List.range' 3213 4)) (by decide +kernel)
def q37d5 := (q37d5_0 ++ q37d5_1)
theorem q37l5 : LevelN true q37T 5 q37d5 := (LevelN_append q37l5_0 q37l5_1)
def q37x5 := toC16 q37d5
theorem q37n5 : 20 = q37d5.length := rfl
def q37h6 : Array Nat := #[108865,18755,37127,41227,8463,47379,4437,343,26907,45405,33182,14751,2223,22897,1001843,16695,2097407]
def q37d6_0 : List (List Nat) := maskRows q37W [0,1,3,2,4,5,26,13] [89895,2975547,1565071660,2690575,4759611,4720699,6477655,7212319,1418353437,1681183,90719,76431,28381,13278,50172341,6469077,14991,24347183,1628829,28637,47031,76987,120615,6482775,1589515,90407,66238735,13053455,66684687,49961483,33236511,28333113,1362005019,1362005275,6484567,24754519,43103,29443614,37507103,58875167,59098143,41293599,1681951,1628183,77407]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l6_0 : LevelN true q37T 6 q37d6_0 := levelStep_fast (nl := 20) (nx := q37x5) (deltaRead 466 0 (hExpand q37h6 6 10 64 1024 [0x5ec3d81c3c2f61ab0f30f85a1078a6033a61f4d081b86637791a701b82614de02ab82abc2d6bc2c9d8ef463bd058aa8bbd188bbd05577c8a5f074b90056f798c8ed2,0xa457a6fbcbac5c1d6e382cf82bc13c1dc3cf2a2703b82bc1b7f836ae019f0390ab8de4777a916485c1d2e0e9577b8b83bc5e5f018ab8dfa76cb246e0e931577b8b83bc5e5f0e354fad91b81fccad457015e,0x70f60ea7b0d58798ea078a6033a63aaaa99c06e0326f7bf7bdfb9dcee773a3a3dedaab61ef6c3c538e1cc3661f0b63c2d83a8186a,0x71c1d63a81e45c81b84531d5de73aaa6e1101b537d37be66d3b64d6d6eecfa776aa6916fa3fad77bcb492ca5569e9a65b33695def4b4e,0x1dca36664ef02652aca2f29aed76e77275a3a2eeed3bbbc96c3dea70a55de141cc3243be39f526f94dfe07f00e3e331f19a3e331f198ef3cf00cf552c27b9948e,0x1bbd0faaaef82bbe015577c141bbe0fd59f06a8fbe1e0d73edbdeb5fa9dcf855ea7ef5e55c1b55c033706ef186bbd419dddf0ce10f789c219c39b80ca4])) q37cfg q37l5 q37n5 rfl (by decide +kernel)
def q37d6_1 : List (List Nat) := maskRows q37W [3,2,0,1,4,7,5,71,108] [6712421,6707239,6775831,5884491,6987,181807,100809757,115759,100790814,21423661,3517241357,118647837,158783517,41052205,3536869901,20085805,20074085,3144749,2723897884,5369383,4477479,8491047,136239,182939,183451,235,4811,9371,3739,8162736154,5858331,182935,183447,9367,3735,2373279400466,5437975,5054026821,75371031,8559639,86575,5827087,76847,4100111,4090383,66901534,4982302,211458063,211904015,8011,6776395,8163628058,6750235,5394471,4024398,244046,184142,244495,245007,9487,3855,12517422,14284846,68143]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l6_1 : LevelN true q37T 6 q37d6_1 := by apply spFour (ws := spareWitnesses (List.range' 2766 64)) 16 <;> decide +kernel
def q37d6_2 : List (List Nat) := maskRows q37W [0,1,2,20,3,4,5,8,7] [12496135,3136263,119083783,59326215,30991,16655,184599,155463,155927,185159,137495,87831,61207,75821079,3208727,30863,16527,63699,9359,3727,63691,77515,105103,137871,156359,87703,61079,26222,50398805,7644771,7642151,59317287,2736367111,4966439,60983,68143,59340823,103721775111,51672933383,87599,60975,17455691,26820651,14333995,17469515,26834475,14347819,17497103,17529871,20577379,3366951,67402339,67584587,161463831,25556503,67790933,59399207,214590487,215036439,53315635,215901747,3194503,3370023,138451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l6_2 : LevelN true q37T 6 q37d6_2 := by apply spFour (ws := spareWitnesses (List.range' 2830 64)) 16 <;> decide +kernel
def q37d6_3 : List (List Nat) := maskRows q37W [0,1,2,3,5,4,7,24,16] [138547,6747165,3209799,156751,6732365,6718991,6767133,2723902471,5442450969,4197399,4763,435,138831,120858663,11683351,139343,121304615,121307179,89175,4102679,11652119,11625045,11624463,10158823971,9007639,8115727,3210255,4153359,4153871,2729259527,140583,216872463,4038795,25507,4086923,73635,64179,467,5011,4019347,4022923,3126411,9635,4003,33683,95635,25415,3500748295,9024551,8976407,9104919,157263,157790,158287,7293483,2723913735,95838,67678,59052090,13408271,122641963,140879,122642471,4502603]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l6_3 : LevelN true q37T 6 q37d6_3 := by apply spFour (ws := spareWitnesses (List.range' 2894 64)) 16 <;> decide +kernel
def q37d6_4 : List (List Nat) := maskRows q37W [0,1,3,4,2,9,5,7] [2028327,12285223,9609511,93487,81434383,48327,2054983,1608975,79511,2532123,4307271,4284999,61545543,6916487,58215,53143,14903,44951,34711,52887,7006087,42146631,5399879,1609239,6022585863,2051607,2041367,29045,3825179,46158875,2487323,1369075475,58415,46160143,1592875,39024911,6032842759,6030167047,45937167,39015,1587239,124775,6938663,10291471,58671,58927,5396239,5385999,46170135,108857111,109080087,1595691,1640487,34149903,1577743,30118671,79919,80235,80431,81846295,45947159,6102198279,80851,81047]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l6_4 : LevelN true q37T 6 q37d6_4 := by apply spFour (ws := spareWitnesses (List.range' 2958 64)) 16 <;> decide +kernel
def q37d6_5 : List (List Nat) := maskRows q37W [0,1,2,3,7,5,6,111] [2087975,4251407,4265517,81439,2487879,2009671,53335,81719,59223,9383,4551,5799,125607,17831,6311,4751,26791,207,231,81951,82059559,36919,11153175,15166743,3805455,3801430,3800150,109496365,19799,39483,70943,82207,8041999,82463,58399,50619691,32087,12936719,39739,53591,59479,78545703,58191,71199,82719,58655,58911,5366287,109719055,49961487,13058831,16955,43069,34903,47966,33886,16987,59739,43101,48731,77373,45449199371,52423207,52646159]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l6_5 : LevelN true q37T 6 q37d6_5 := by apply spFour (ws := spareWitnesses (List.range' 3022 64)) 16 <;> decide +kernel
def q37d6_6 : List (List Nat) := maskRows q37W [1,0,2,3,8,6,5,4,16,112] [139642963,139643987,139644951,139645975,208800783,208721947,285783,147543,16296975,242735,44606487,78879,331807,65163291,119589915,9885747,9879603,60660759,78903,9889815,157787,329129035,131127,158811,67675,67643,83850279,138279051,45530253,58899595,510095,379047,163252363,380071,62499879,9877543,79239,158147,807,228935,511559,512587,513611,514575,515599,18959,559,449667143,450559047,44743943,381255,333251,68035,46417285,68003,33043845,451346597,290804005,33335713,292623375,293597199,44932111,68751523,68745379]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l6_6 : LevelN true q37T 6 q37d6_6 := by apply spFour (ws := spareWitnesses (List.range' 3086 64)) 16 <;> decide +kernel
def q37d6_7 : List (List Nat) := maskRows q37W [1,0,4,2,3,6,10,65] [15034979,34339911,70991,82255,26475,58703,58959,1735,35249935,17178639,113068587,73155883,73155915,71787,47981,33901,95851,231,59751,96107,53867,48743,79723,130095,4053015,39479,61991447,130351,30328871,4074519,60983,8512791,39735,113757463,9879,8519959,29569963787,99276274955,29578659859,34023451,38971,96407,11629583,96559,46903,96815,131359,14487,46839323,11628573,29526069,45207,40599,9623,11637790,42378775,39319,131643,42376215,46834459,131899,132155,115325463]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l6_7 : LevelN true q37T 6 q37d6_7 := by apply spFour (ws := spareWitnesses (List.range' 3150 63)) 16 <;> decide +kernel
def q37d6 := (((q37d6_0 ++ q37d6_1) ++ (q37d6_2 ++ q37d6_3)) ++ ((q37d6_4 ++ q37d6_5) ++ (q37d6_6 ++ q37d6_7)))
theorem q37l6 : LevelN true q37T 6 q37d6 := (LevelN_append (LevelN_append (LevelN_append q37l6_0 q37l6_1) (LevelN_append q37l6_2 q37l6_3)) (LevelN_append (LevelN_append q37l6_4 q37l6_5) (LevelN_append q37l6_6 q37l6_7)))
def q37x6 := toC16 q37d6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37n6 : 492 = q37d6.length := by
  simp only [q37d6,List.length_append,q37d6_0,q37d6_1,q37d6_2,q37d6_3,q37d6_4,q37d6_5,q37d6_6,q37d6_7,wireMaskSize,wireBankSize] <;> rfl
def q37h7 : Array Nat := #[168991,1975329,1582115,565287,31629355,31531055,628799,67113087,234655,828577,402595,1681572,2500773,1616038,31664295,31596715,336047,530623,300255,497903,596223,267551,466215,31564075,2042156,31926573,1844527,432447,71007,661871,892279,9593,1090939,860543,727439,1123729,1059218,1190291,31498647,1025433,959899,762271,136639,204231,695759,31463903,104943,367103,34815]
def q37d7_0 : List (List Nat) := maskRows q37W [0,1,2,4,3,5,11,27,20] [181791,265247,265759,115743,21423643,41052187,20085787,20071987,4036659,3144731,3585559,4031511,136223,17951,36926,36925,5811325,2724775439,86559,76831,85183551,6257277,55863,3584629,17842293,4263,4391,14274583,3576919,85631,4100663,87095,4099191,4775,4903,14275095,26238,14730335,70781,58493,16960095,303,29351,20135,30863,16527,14063,68127,9359,3727,136847,68239,266271,175,29479,20263,30991,16655,14191,63551,63547,104991,9487,3855,63791,63787]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_0 : LevelN true q37T 7 q37d7_0 := levelStep_fast (nl := 492) (nx := q37x6) (deltaRead 466 0 (hExpand q37h7 10 11 1024 2048 [0x4b74b755cdc828189d5fcdc9d5ffff2757f07f7923da407f61d61d7b9d,0xede46bc07b9ddbdefede5ba5baf73bb791a0ef73bb783bdfe91ea479bc1f,0x3abffffd8758755cdc828209d5c504a8dc9d5fc9cb74b74b74b74b74b74b14145c5059760b61de21fb,0x32ca12dd622185de59425ba283188a0774b284b75888612ca05940b62594cc14cc14c218582998141a533053305940430940b10c25ba5ba58bcd2c5e6962f34b298b141c5c507962f4f88a7ca62ca12c5e6f2ca1,0x12e509677fffff2dd2dd3b962840bb20b3bf96509677f98e98ef4c41aaf44372f135e96bd4df5ea65af535ea6bd4cf4cf,0x53fcb10dc5886e3c4374b3c43726c086e2d3290b7c508962805f3df2cf4df2d33dd9e9b14e521f14249ffaf53fffffff96f96f9f,0xe9f3fa7fcf4dc737f719bb8ffffec3ac08ac373c509273e6e284cc7a73cdc9962168b10b45885a,0x65b3042d16238c42d16c810b459042d11810b45ba2850b1404e96e96cc2dd142a58a1664164b0cc76cc643b643a4888f66086a6632198285c91410cc6412c82442d13fff965459516cc2d985b20b6413,0xd99d91c9d99c8827f77abf9ba050b928abf9ba0942bfff32bf31262dd2dd,0x839dc821689c1fcee4e0fff502a01383f96fcb29fbe53df2ca12d61430c450cac5be5be5be5be58a1a2e286cb,0x1be5bf29ef965096b0a1c62287562ca12df61f58b28165029dcdd29fc394febe2880a78a215f75cbae43721b929dca5395f72bee4a70e53faf8a2229e288d7ca70ca70d7c329c35f29ebe538bdc,0x5ca9942851728294ca208e3035d0aa995e5054c1421cb0a35a8b42b8a240affe208dd144ae8a0377c411dd1046533a289dd145053250a2975285163be208ee8823299d94c95dd53b,0x2a74a67653257299d94c94317694532514c94c2e61730b985d48bb48c2e6173028c173028c5730eb0eb0ba16c05b016c0a2b6228b5865145cba28bd97d808d80b5c16b985c115cc046c3242f9178502c3,0x273395810e42440f04bf103c12207ac9081e179828e05e6451c8bcc7c5e65f5851d0bcc8a3b58a8502be5428c9f2a7c62f3feb3eb3e2f33be2f32fac2f32b3e2f32fac28f05e6451eacfb35f5843fbe21ff7c43fac2575f61f75675f5e3f,0x3f43e87d9efa16745e53feb3eb326ead8bca59fe224d61127b34449ac5d6756d9ab219d642c310dfa34b3a12cd0961e9667a58866258cc4258ebeebe87c2d07bf,0x13d0fac8b2d07b2cf433289e83d0290d1148889f437ffffffe28ddbfffdd7dd7fd67d67eedf59d,0x359f66beb116108e4108eb11f22c4588b105202c45852591623e4d8108ec084760423d86608477c471884761f108ec3ec3ec3ec3fecc76cc7ddbf10d4cc7c4382c21c16147821c165e2d10e1b356756f8bca,0x2b33561100b50ceb629310b20520b566d09accd4d610d821fc097672b40100a47c40e5934a64c40e3f64d299317aafa5326fac317d9358b4a2c40e04881c097e2070ac24ac250da134aa682509496ba2811f74519be207025f,0x2207025f17aafbaffacfacf881cb2620705eaf7c5eadf585ead617abdf17ab7d617ab59f17ab7d6149c2f56293d67d9afac21fc62fa12e82209469623fff953e54fa39f,0x3a3f9fd1ffff6842de1017b21017b2f8bd9083eb25c20b35f695345ecb45ecb45ec8a556be2959a9714aed5852c153e54ffacfacfc5ecdf585ecd67d9afac4,0xffffa09f108e4ffec3ec3ec3ec3feccefb22fd997cb72fe32284eb3fd87dd7dd59fdd14b8ff81f05675f8c2b,0x5610fe31106158061633912019c02079cd92721a5087864d297dcfe1b92b72577364c43c2fa5ae6eb90ddafb9fc37381c82bee87106ce402ff59c8ce07bffff,0xfdd737fdbc51bb567d67ee4372deb395f72def86facdeeb9be16f85be965f4b10ffacfacfb2b9657296394b1cbee4372b395f729677c3beb0a660b,0x6299d67c3beb25959f0df591e9623fff9539be8e7f47f3fa3fffeeb9beafe6e8,0x1147c8eafe6e8eafffffe6e0ff503503fbae6f839dd9828fdf665f073b,0x36639663907f3bb52c4280160b957fffec3ac3aae6e414804eae298146e4eafe4eeacbeb2b,0xff3740a414757f374757fffffcdd5ffa45522bfddeae6,0xf40a4247577946e8eafe6eeacbeb2bfe6e814868eafe6e8eafffff,0x1cdd5ffffbbd5cdd029111d5c53028dd1d5fcdc1fde48f6901fd8737de,0x3ceede46bdceedef7f6f75cdf573742588eafe6e8eaffff9bab,0x1fb7fffffbae6fb78a376bfd67d67dbdf721b959cafb96ff7c37d60878a377e220da10731106f877d64b8416083f,0x4a820e6303df0c53506f8a6d592e29c020b0a712a737fd67d67ee4372b395f72f86facb9fbab9cdd5970a695cb085c7c314d61be29b9725d725dd143ce628d1f59f59ff4a148afa5c5283eb395f72fb90dc8bfd7297,0x5cbe1885c59f10b8b25d64bbe1be1bab0a68745322d7eb2fb9acfac1be2f85617c2b3afddb9baf8629b037c5378be1eeb9bfe2f845233e968a517ee43722f85c8be172f86f86a68412e311978e420e5d0eea9f,0x153ed179e1bc1f1030e440c3979f14e4f728bef145efdbd706e86125709480a4743baf7743bade2949ab9dae7852f3dc3edeb83743785393df,0x7fdbd706e86dec3ac3af73bb791a0ef01ee776f077bfd201ea47ade0fef7f,0x3885c7bfeeacbeb7b35666acde294dab2fd666afbabedeb335666b62171bfbc29cde7573ab9d5ceae7573ab9bdeff53dff,0x177fb78a546bbdbfde0deef8a7479f7ae8776f86fb45ec87ee4372f5bd706e86deb06eacf7f8a5e7a29d1eff,0x6e87761dd6f14aad5ced707dbd706e86deb837436f])) q37cfg q37l6 q37n6 rfl (by decide +kernel)
def q37d7_1 : List (List Nat) := maskRows q37W [0,2,1,3,4,5,13,26] [4721205,4734999,4751383,5559,92191,77623,78135,9819709,6477629,77855,11455,21951,12725007,7149839,8711439,7145231,8700687,1570831,8223,92471,133431,7138463,101385852447,68639,28321083,47051070,43807,1564063,30495,1362207519,35930801695,30996795,50172735,90687,6469535,33226559,67118911,2747711,1597207,133919,69181,134175,1604887,78367,97055,134431,97407,4027471,84744815,4027407,1574671,23417167,28283,13182,61407,2245497,2238585,6468985,2811,5115,1788495,42879,2034735,2049647,2011471,8671,97663,9951,54142,2015,1608031,41252447,57727,28539,7647,134783,38271,49023,72063,97919,6461,12575,69407,69663,44599,44603,134959,13826575,44335,13826831]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_1 : LevelN true q37T 7 q37d7_1 := levelStep_fast (nl := 492) (nx := q37x6) (deltaRead 471 2 (hExpand q37h7 10 11 1024 2048 [0x17bfe29d1effbafbaffb78a566ae7d9afddbedeb9dae6c53ab77d9afae6f7bfc0f7ff10b8eff,0x16f14aed5ced73bdbd73b5cdeb9dae6f7bfe2171effbab2fadecd599ab378a586acbf599abeeafb7accd599ad885c6f,0x7fef35e6c2030b12ebc7c20fb4209717fb7210729717faf86f86dd66acdb0e6fab9b9052393abf9b93abfffe4,0xf57f75cdf573740a484757f374757fffcdd5fdefffff,0xf75cdff6f14b2d59f59fb90dcb7ace57dcb7be1beb3786b7bf0d686b6eb3435b48b245925648feebfacbeffebef86b3f,0x5675fd25f48bc581fea06a07f61cdf073b9052493839dc9c1fc9d4d13b41256900ce5772048ce576775cdf,0x59fa19fc2df0b7fd9dcb3b96772cee595cb2b97dc86e59ffffc53b33fdf0efacfd65f7359859859814cab30b0a777d60df61cdf60423bec11f61f,0xb0ffb0e4423b975cbae5f721b960423b0211df0efc3be8f6747fff2a737d1fd3e8fe9f47fff,0x127fffa09fe211c9ffc22e6f845f08bfecc72cc72fb90dcbe1df2224434882208891122088220882a597d647,0x1f4fa3fa7c9a3f93ffe827fb49ffc2254112a474cfa68e2985099f4d1c1,0x7fa81a81fd8737c1cee4108e4e0e772707f2761cdf573720a4a2757f3727,0xabfffe4eafef7ffffd8737ceede46839ddbc1dbc1fd239,0x20188cc11780b913b6800be16082f9d65f595fcdd0292c9455fcdd04a15ffffe624c5a51694c925088a4a1114c9974ab26222929e4a,0x5ea5444515b26574a4b44453269496b2622299311145a51694c925089464ca164c44a253c94f52a2250ad932ba525a2251934a4b5931128c988945bafacbeb3a29e54b3a29a165335666ac2f7c53d2c2f7c53daceacbeb3ab3ab335666ac2f7c5262c968a5a,0x159d5f757d9abeeaf8bdf5f17bebecd76cd17bfd9a2f7d9a2f7d497103ca6c8ce0b38bfe7450fbb146aeae76b9d5d77d28526a5e296dd5ced73a297d745313be2f792f17bcb842e245d14d2b922e7453e2e7453eae4bae,0xa5dd5ceae4bae4bae752f17bca5cbc1794a6c8c12c29d52f05ff292ea6c81d920e3014476be952e1fe56195c3b2623b5292d7e0401004bb395b803eebf28be517ff28b928b95f,0xbe1d4f5491f72fd2424ae12fa481f02466bafd78cd702778300bfd13b4e19c8ce064837e2078b64c622004ecb395a0056e61627619d936713b6a721055b2b50168bfe61730b985cc2e7853fbcc2e61737,0x1b014c053dd817e4c0bf26f14fcd794f717e430622fc9bdefede0fef247b480fec3ac3af73bb791af73bb7,0x37bfb796e6ebdcb0cb0b6f1500d2d82d7de1502f70dc86e5bd7dcafb97bffedebe1b01b796e6ebdceede4,0x2d07780f73bb783bdfe91ea479bc1fd5ffd22a915fd80a60295cdd02a0d1d5de,0x546e8eaff9b83fd40d40fec07741cee415084e0e7443c9d9383f9383f,0x1bc91ed203fb0eb0ebdceede46bc07b9ddbdefedec3ec3ef73bb791a0ef73bb783,0xdeff48f523cde0ff404a47cad80216dd42d4420b21366ac9ac2419ab653accd5b7569104430443ab3ab23fa7d0d251,0xffa7d04a09a3c88223f2512504ffa09fc22e845d474cfa64693a38a884267d32747,0x49fd6c48321610deceb59d66c2d666accd5bca7599a217965e2d10bd5843481cbe01030fafbf82fdcbee5ffafad75faf167f00818016ebff05f2df2ca7,0x17feebeead75faf164827804f0881c230018c4509462328442074a0ff119422112834a4b43fbf0d78b06515a51ad7ee16b85a1ad0f59d6686b7c366bfc3,0xbf75f88ca7eb3ec145f946ffd7df0d6baff5e2ce04f186fac21785272d886f42d45b426cd59310bcb085e5978b442f6cd5b29d666ac21a4ad9c08480a1fc40f592103cc9253242f3192,0x294f8bcc649f5978c92c2079f881e09cae12948b529a2a290988fc12bc9a52244b494162078b4ae9689e52224a1296147821796f888942d45b426cd5935b2a599ab15119d202ce278440e0100,0x290ad9c0802413c020708ce0674a64d922bcb7a22bec915c44c96945a562265928899b249496b242265921132a4b881c2359c16717fca5c46b04b0a655328beb5e0bfe525c8d020082b6703813c45172f94440c3ec145f945f,0x1c17ee5f72ffdd7dd5aebf5e2ce1944f3881c12bee08ce06713c656c933c6313e2071932b6740178fc40e3245017c8bc5840e15b3a00a083ea2b6a80b45ff0818399ce103856cee005865baf72c335b,0x38a8b698e99e1518f70fb798e99efffb798e99bcb74b75ee63a66f234155e03dcc74cde0ef7,0x1fa47a91e6f07ffd5c1541fd8737540a8c74c4151a4ea062a39463a62750140501402707f,0x1541541541d80eea8151b9054813a818a9151a2a48d93a80a0280a013bd545fff30bff99a8b540a8b7cb7ccf96668a934454a3540,0x1a8c2fe266a2d502a6a0cd502a82a0b189016ebdcddbd5dee6edeaef7ffdbd5fda12dc25b,0x1ffffca9f2a7da86f3fa3b79fd1dbff476fc8f91622c459bf22c47db237f,0x7fec3ec3edeff6f7ddbedeebeebe8151ed8a9943425a80941efcf43eb22da02c210b3c5f4cf43328b4424a043a350d43502a69a81536d3c20167a020cc,0x144fa09fff6c88276e4f6c9ec3ec3e86d07bf3d0da0f644f4350d])) q37cfg q37l6 q37n6 rfl (by decide +kernel)
def q37d7_2 : List (List Nat) := maskRows q37W [1,0,3,2,4,5,24] [34975,10593679,35103,792591,67615,17749263,6932623,10614031,6924431,7967,49087,6359,18391,1127,1255,2291,1523,49143,2391,983,67743,9594263,902951,1014439,791447,898191,1009679,1901595,1232667,1790111,67895,39327,8697135,39485,39583,2016527,790159,23997,16957,67999,35231,1125655,902671,1014159,24119,39711,35375,3457167,24239,3457295,3458199,972847799,2683959,7139639,3241399,7138751,1128103,26527]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_2 : LevelN true q37T 7 q37d7_2 := levelStep_fast (nl := 492) (nx := q37x6) (deltaRead 488 2 (hExpand q37h7 10 11 1024 2048 [0x15aab0b30b3c91ed219660cde2a81ac2cc2cf7ccb3066f1538d7b99d99bdefedf437ffa1af76f2a58a96,0x1477ba7d1dee9f788f23bdddef7d7084554c173378a9d6bc2a7deeb9dae33b337bc91ea47bfcc16b8cd,0x3ffc9fde23c4ed237fbddbc2254112a7ba67d3790f74cfa6f707f7923da407f61f0df,0xbdcc74cde46bdcc74cdef7f6f75f75f7bb7a1a867a0f7e7bddbd0cf41ecb3deed7bff6f,0xfa0f41eb3f59859859efb7beb30fb0fb0fbddbc8d7fbddbdf76fbddaf7b7d0dfef76ff,0x4a9f2a7dee8e9f7ba3a7deffa3b793fbdf27691bfdeede117c22fbdcf7e7bd,0x1cf644f7b82a83bc91ed203fb0fb0fbdcc74cde46bdcc74cdef7f6f0dd53953ee8bcf73f743539794f39,0x1797dd0dc86be125709480a42dd2dd7b961675bc550b4b3ab9e1544f777b7ae3ab9efffb7ae3ab9bcb74b75ee660b316166,0xdbc551b5e1548f733133bdbdefff998330d884f6ff8a8b6fffffcb74b75bf2c2cb0b2d82d8,0x5a2a99bdde16c42dbff0b6216dcf17de78bef3db3e167859fcb2a2ca8f6cf2c2cfd82cf8aa76c5541e2fbf9ec4fb4f69e2aa5a78aaa69ec4f30bc799d,0x87745e3866b45531f154ed31d33d98330bc769e2ab4cd155c6e1f69f698e99a7da63a669cd33df1518f7fff743bb0eeb78aa86ae,0xbb5c1f6f5c1ba1b7ae0dd0dbc374b0ccec5f787fdd0cc18aa578cf06f3b0f75a7da63a67798427ccf70b9ade2aa5a6109f33c2aade,0x3ddedef084f78c213cc213db109eddefede65c65c65c65cf084f78cb8cb9bd875875eec059ade2aa9af0aac7bbbdbdefed,0x796196ebdcc74cde4683bc07b98e99bc1deff48f523cde0fe5ba5baf731d337b21a74d78e7b,0x331d3379ddefffb673731c639bf4dbffebd5e37fe5be5bede9be5a77cb4dbd35ed3b1,0x29b7fe9f6e9fb69ffe5be5be7b67a7fcf6cf4ffda9b53b533da9f37f79c3ce3b7,0x6c3ac3af771dbcf6bc67bb8edef7f71f6c8dfffff96e96eb796165b20b25868aaf6f640be3,0x1b202c90b6ffd904b21b93db27f965459521b41ec82cf274331b156083d913c9d0d43488692d27502a17a1cc74cd,0x8aaf4598d0557b50140502a0540500c74cd45a0ed38cd07f7be07bfff8bd0e70bd09cde2ac1ab815c70be39cd,0x1eb815cde70273416ba716e96e8be3641c2f8ce308b736754701e53c2f8de713845b9d692d38138b0cb75ee74d6f2341de03dceede0,0x1ef7ffdbc1fd87587540a8c74c415684e0ea05463a62706ae050140501502a02707f09,0x4432424b1794dc5e5168db426e882ddd4d7a87482ad08ea19d110c9fdf17957dde89f45ddcdf573740ab54757f374757,0x1fffcdd5fd87c37d5cdc82ad89d5fcd156e6c9d5ffff2757f756756,0x55fcddb91157f37412857ffff98932bffff08ba11755cddb93,0x1571570a372757f2761cdf573720ab92757f372757fffc9d5fd87d87d5,0x39b9055d13ab815e68abb364ea815fffe4ea815e0560fef247b48e383b0eb0ebd,0x3b8ede46bc07bb8edef7f71d5fdc7eaec3ac3aaee22af5c64157c4eae2afd4e393b8ea,0x3dc72df2df33e598a3962b0138ac12dc730c10986083f18205a72dc733e60b32663dc7157ae0b15849c56196e38ac471e4cb10e2588713c438cb3c438a620d4438969af5320871,0x4899485be28d8b150af9ef967a6f8ac05e96bd4d7a99299eecf4d7b4e4a73e9ca42455f27253257a4ffff96f96f9fd38ac14f273fa7,0x393a7c8827f28f17f4f8bfa7ccf8bfa3169cb71c562b82df2df33e598b158c9c56396e3985fd4c5a72dc732663dc71590e3cdfdc24,0x5c691c73761d61d3771cf15929cf9b8aca338e7a73dc73771d3094f094fffff953e54f9fd3e2b2d3,0x7cfe9c566a7ff9e9f9e9fe458a5214ab11f22c4588b105682c45856a11623e4d829582958296c330a57c47194ac3e52b0fb0fb0fb0ffb31db31f,0x5d159cebe2b55f10d4cc7dd7dd7cf7c2cf4d7afc5662620d425f4c253beb2678bea9e9af456b2f535e883517d5106a9b229d7a7c56ba678bea3c41aa6521f15b09c41a88514d7a20d539489af53b2041aa64fff,0xfa09f2949ffd87d87cf7d83d37e99ecc9e9b2056cb21364267d339d7138339d385711d8ae738339d39907321d0ee9cece743ba2fc05673222b65d38374e71,0xc5f806c80ce0ce74e641c21a85f806c80ca0726761fe2129d0e51c3ef61ee86e9507bb8651c35a903a4b886b4374a9d5f0dd0ebee88620d7c31094bf1095743,0xd7ca3afbf0d24348befd7dd2a5f757dd0ebeeaf17dc1584812392bb389eb280a267ca0f8a8933e503147280ae810769c41d94041db8e617bb30bdd7e2f7441da71076e399f30bdd32663dc715d2e041d8aea,0xa71076fb8e2badc7abffff61d61d573720ad0275715bca345711b2757f27])) q37cfg q37l6 q37n6 rfl (by decide +kernel)
def q37d7_3 : List (List Nat) := maskRows q37W [0,2,1,3,5,4,7] [68143,22447,4796303,17327,785935,25086141,2817193773,6142991,3463183,4805135,3461647,4015,26415,40375,40631,40495,8253631,68271,40751,24671,68399,797967,781583,6623,14367,782663,47135,6479,7643,14811,8669,6863,781895,782543,29087,8783,18779,24795,24911,7439,68527,30135,20023,30255,49199,29999,1033495,1023383,26312335,10389791,42812559,26089359,46495,680747911,30367,5575567]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_3 : LevelN true q37T 7 q37d7_3 := levelStep_fast (nl := 492) (nx := q37x6) (deltaRead 490 5 (hExpand q37h7 10 11 1024 2048 [0x5875875ee63a66f2341de03dcc74cde0ef7fa47a91e6f07f71dd59d58ca582cca71c2c5792715e6b3ab3ab196,0x10b338e162b4938ada58cecce22b91c6169c2dc715dee0c998f71c88910d220882224448822088220a962a591fd3e8fe9f268,0x3fdde65d342e65c166858ad33e2b6c2cc2b757456f9aeccb9dae0b3e16615d868af03522e3245c63cc7982c57c1857b2e31e63d71f4b93ffe827,0x3f693ff844a822548e99f4d1c5702133e9a39c9ce34e4ca339c302789c584dc1cc267383ae0e6137075c4e7016e3b0278dc584d8384ed09eb,0x2c2670674d6130b399ceb8baf86f9ef859e9bf4d9f4d09d9e99e1b29e9874d9fa6cf4e7d33d9cf674d9cf8afc4ecf4d9e9d9d3674ecf4d67eb30b06b302bc56,0x585857ebeb06fb0b30b30f86fb0fb0ffb052bec11f10d41ba1be18ae50df15fcc065286f877d829443530f8652be52868f6747fff2a7c37d1d3e8f,0x3d3e8ffffe4ffff413fca527ff08be1be7be113d37e99e1b30f4c315cc1a6c84cfa6e3,0xc1ea06a71c1d87c37c1dc7214a4e0ee221e5c64ee383b8eeaceacafe2ac546e815a84a2afe6,0x62b9cda0942bffff22b31265775cdf344771b40aff4757ffffcdd1d5cdd5,0x7f7bfffffbae6ffb78b016afbecd7ee4372debee57dcb7be1be1b783fd40d40fec39,0x1be0e7443c9d9058013839dc9c1fc9dc05b953424ad2019caee41fde48f6901fd87d87dee63a66f235e,0x3cc74cdef7f6f61d61d0771c82c109c1fdc443f38c9dc7fc1ea054071fc1c24436c24b,0x44543e20b5f17945a743684c454082daf535ea1d20b0421488674e21b7d7a21b4a47c5e55f5ecfa622a17a9e523a0fef247bb848e383b0eb0ebddc76f235e,0x103ddc76f7bfb8e4fee3f2708ba1174ddc72349cdc58299c72771c9dc727f,0x3fa09db93db27b054c1521b4267d345b160c84cfa686a1a484885f094085ffe5b3888f672dd43ee89d675f76223dd250da1374416eea6bd,0x2874821688223d0ef92223eec447bbc5e3958bc7415a22a55b156483c5e3cf4332810856d0d1618d40b0a3d967a19945a2109a8161a7b2cf43328b458720587b502c41a2c4502c48589af1a83e868853,0x1a0429b502f1d02f1d110568b3a19458d219458da0f41e8da214e2c2c4f634429a0429b4429b4429b4429da788534055015cf0a9edd07a0fb2cf695b72b6fffff2a,0x3dbcabb295595a2c55bd97fb7fecbdbf2304608ca412c0df91904643646ffff61d61d6f61d,0x58643458bb7b2196c86fc58e37ffffe2f29f1794fb454b37bfd67d67dbdf65beb32d66ffdf66beb3656d2b6962f28b1794d,0xf2c2cb0b2d82d86ffffffd9785b10b6ffc2d885b69b7ffd7abc6ffdd7dd7dbd3,0x5fa77d9a9b7a6bda764536f5eb7f4fb646fffffd875875bd81834c32182586f6432d90ca489616ff,0x3b209643458eb7f77b2ff6fffc429b7f8b066ffc2bfb2f10d7292cb2329194f886bed10d6d10d6ed8,0x5d61d6588873c4439fb2d0ca2c95a86b2b4443dd7dd7d0da041a95be82b426f8acf7d35ea1f66a2da041ab2c41aa6bd1648bd4d7a866516885940b2a6a1b5ea17ada0a46a0595b53106a2165ba19820d51,0x29d0df918230465232b7e43c87b646ffff61d61d6f3c2d83da2c61bcf659edfa6dfffff,0x1bafbafb7a6fd3beb26de9af69d914dbffd3ed95b4ada5be5bede9be5a77cb4dbffffff4d7b,0x53b14dbff4fb646fffffd87d87dbd37e9c94dbd35ed3929b7fe99298a2a13ae2a184f20a976c55e33882b,0x15e339482b445811482c65b1642cebc5e339482c98598948ced107e2cc978d291a2cc1ace2ccd9ca42dd2dd7b9ddbc8d07780f73bb783bdfe91ea479bc1f,0xeae94e6946e84b11d5fffffcdd09623ab9babfbdffffff,0x117c8e62f90f0e7b788436a19941ee433dbd0e57d0de83e86f07fa81a81fd8734b41cee4108e4e0e772084727,0x20ff9383fbc91ed203fb030e181870f73bb791af73bb7bdfdbc1fea06a07,0x3ec074b41cee42949c1ce8b3e3b214a4e0ff93a29623ff167e8ffe95cfe8ff,0xffcfe8fed0821bd0210d0210d07a0f4768bf168bf168843b5168bcb1682d3c5a135982d0da816882fc79e2fc67a19941e2f2e7a19944fa09ff,0x7fa09f108e4f16804b309fb096b096a198c21364309a199426c8a683d09b3b1a088215d12504d044644128220882504415c9,0x1fff6c88276e4f6c9ec0c6f60637a1b4267d343684cfa686a1a4ffff413e5293c5a292793,0x7d84b584b507d09f41f427168c9e84d09a025109415747156683fa3ffffff9fd1fff,0x1fffffffc429a3ffff8573fa22c191cfeef4368684b42012e9eecf43328db,0x288bd5082278bd59e866516a1a86a1a81692d40b4a69e1017aa7a020cc44fa09fff6c88276e4f6c9ec15305486d07b2183d0cc6c5a5a0f,0x1644f4350d])) q37cfg q37l6 q37n6 rfl (by decide +kernel)
def q37d7_4 : List (List Nat) := maskRows q37W [1,2,0,4,3,6,5,16,78] [4047957,4040727,4019239,4021815,189015,30329367,4112919,22757407,18746911,106543,48183,66463775,163407,142927,118319,163871,5803,27167,5679,33447,57943,8060439,33335,95399,73807,455,25743,73819,8367,34959,66191,175,26799,21675,19119,19115,39253023,39257695,5959,22303247,8535,22305823,39455,9495,165919,311,197151,64743447,22371863,80663,25879,190551,25631,26379807,26356815,40165967,26320415,26325087,4942895,32581661,59794973]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_4 : LevelN true q37T 7 q37d7_4 := levelStep_fast (nl := 492) (nx := q37x6) (deltaRead 496 2 (hExpand q37h7 10 11 1024 2048 [0x1e9fb69ffe54f953e7b67a7fcf6cf4ffda9ed4ed4cf6a7db93db27fb054c1521b41ec860f,0x24e86d07b22793a1a86910d25a4e8e9716a62d51097425d097425d07a0f68410de80a40520f41ed0a685236850b5069e2d442b9e153e153d39f21e4,0x13e221cf90f21e547b054c151e147a623653cfa0f4350d0a16ae788d92a7ca9f404a2128f4fa3ffa716ac9e8ffffff,0x3fc9fff6c88276e4f6c9ec15305486d099f4d07b62d49099f4d0d43793db27fb0fb0fa1b,0x1427c9d0da13e4e86a1a44349693a48c2b13c2217c8bc06ab81822738885f0920482304419d10be400c11079c40312ee915c0a754e805ae83,0x525d4875d277402d7c154c0d5ffd22a91532bf61d61d573720b07275716c0a372757f2707,0xffff27b49c1c9d82a60a81cee0e2d6c07707c63833aace70b613ace908910040c442c13ace4e8033904f903,0x1ce06aeeb9ac6e816108ea815ffffe6e8eae051bab815ef7ffff,0x7dd7358e58339bc5a3b5605639c86737ac0b96f38139a0b55ffd22a915fd8598595cdc82c249d5c5b128d,0x72757fc9c1541d505507f61f61f502a31d31058a13a81518e989d40501405009de53caff,0xff7bea7bfeae6ede86abfedec3ac3af731d33791a0ef731d33782abdf,0x7a47a91e6f07f78420bca5ca5ca5ca5ca328ca6a9af7d4f7fc2b982a66f160cd3084899bfd5fff,0x1fff16c6ac2b9ba05b3a3aa2d915f41ba39b95e5a516948178e2da0b40b694c5e38b6a2d316d6820b6c2205b696e8a5d2c5413a8178e5a13178e2b70b16069a09,0x28bb426ed341289e84d02db8916de892877abf9ba05b7128abf9ba08dabfff32bf312657,0x7fff845d08baa8a9e566e416de4eae2d9146e4b6aff27aa857ffffed10a686a2a,0x285350d434cd32b8573755aae6e2f8bbd54c1ccd16e088b716a8150bf97317f260e668b16445a43540a8ce4333516a81535066a81541,0x1522d4345b9a1a8da86a1a86a1a86a1a8e2fb5cc6239fd1ded1fcfe8fe0ea0540aa0fea05414e61463a6,0x2d162e8b31af6a0280a054098e99a8b6719aca313995d7b9bb7a1aaef7376f4355defffb7abf,0x1b89ba8ca305660aeca7984241b10913710e46cf98439351683a81503ea83a81505070a3768b1844f6bda80a02815026,0x3da8b66b41d40a81ff560a82b98e99a214d1b5ed4050140a8131d33516ce3355f48aa457ff,0x1fc2b9bb4429a36bdabfe6ed45b35aa178ea178eaff745bb28cafb2bb6530bc730b77376a2d178e852e57f,0x3e2de15ffc606ae8c0d3740b1a47545bcabfe6e816f48e6ea7551064ad9556516f0acca42995d0a6577b2a1548a7973ca,0x2b95ccca610e46ed45a6e8eaf16ecafe2de1532bd0afd73b5c6e816368eaf795ff345bd9b47,0x1377ab2a208d22d48f770cd59c3566a1bd65f5af5666b56bcb34ac252019caecef7688436ffff7be87bff8bed73,0x45f69e1cf433283dc867a1cafa27d0f7c0be05f03902f80e01c0681af7c0f7fc29cc28e0e7378b4b69ce4339bfd374ada56d0d32839,0x1951ee53b94f9e83d0f21e72f267a6e53a094389d01ca306730e6eb2b20e72719c9b3aa380f29e72f1ce5a4b5d5f757f55e108291ee90cbeca66f16f8d,0x5d5fbaf733b3378b4c6bc2d95ef997d94cdef7f6fa1bffd0d7bb7952fca91dee9f47790f7,0x14fbc4791deeef7bae76b8ceccde2d35af7d7083254ccb337bc91ea47bfcccab8cdffe4fef11e,0x127691bfdeede112a08953dd33e9bc87ba67d37b83fbc91ed203fb0e6ebdcc74cde46bc07b98e,0x666f7bfb7bae6ebddbc5beb50cf41e1cf7bb7a1cb3a0f7219ef7ffdbfd07a0f617d85fb9afbdf,0x16f603afb0e6ebddbc5bf3580e21a9e16e4f76f0dc86e5efedf437fbddbfca9cca9ee8e9f790f7,0x1474fbdff476f27f7be4ed237fbddbc22e654f73c39ef331ee7b90cf7b95edf,0x7fffe5ba5badfa631b0b4d04a1a2dcdbd3769a09437fe82500faaf247b480fec39baf731d,0x4cde46bc07b98e99bdefedef5d5af6b5bacd52cbea59efa402c91c2ccd70deb350d7b59e6acd7a956c4333529e5e3d,0x50a684c43304a53d88666bd10ccdbc2199af44333710ccdef74ab710ccd55a12219825a2199ebab77b6eb354b2fa922d48b3df70b335c37acd4356796,0x5af36cafb424ac0919caece219995e655ccab94b94b9e33dcc21c9e3057f6850848fa8cf5bfddef777b78b4e6ae3ab9ee22ba75b,0xeb8eae7bffedeb8eae6f77bc2a61ee6110333bdbc5a7b5ee61103308dd9adef7c440bdfed78c2204c2205b,0x4440b7f])) q37cfg q37l6 q37n6 rfl (by decide +kernel)
def q37d7_5 : List (List Nat) := maskRows q37W [1,0,4,2,3,6,5] [1235751,7476503,1234983,8631,1228463,7582607,1242703,14383375,9903,1236239,1249967,20626735,19799,35487,41119,41247,68639,29215,7917983,7920087,3242327,7919199,7583263,13938095,16047,59871195,42924959,14272559,49439,16431,14384031,12377303,2817862679,30551,49567,36143,68895,49711,69023,69151,19927,26799,49839,12267167,29743,35615,41375,19547,13243,69335,69407,8735,29343,29471,69599,41687,69663,69791,69919,8535,21599,4128543]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_5 : LevelN true q37T 7 q37d7_5 := levelStep_fast (nl := 492) (nx := q37x6) (deltaRead 498 2 (hExpand q37h7 10 11 1024 2048 [0x2f0b7f785e42e1790b995732ae655ccab9bdef88727a21c9ee15fdbc5a83442476ff77bdcc74cdec869ddee63a66f3a6,0x1bdce7bff6ce6e638c737bc2e01e32e32e32e32e376f7be67a21c9ee15cc153378b516999666fc5c0b737,0xfbce1e71dbddef771dbcf6bc67bb8edef770f7b8fafd96a5ca5c68848653615f650a1090610906c4245a8,0x6d7be05c05c00c0b8060180d035ef81eff85070a3073378b52698399bfde4a7b4a13e6f687bfb9876c421a81,0x295db1086d108768843688436bdf020080200801c0380d035ef81eff857382a737884369ccb39bfded4b94b942e257d4b85c528ca,0x9948535d5f757e917d54865f653345c5a22e31aeafdd33b33458ea22d4da65f6533516d066bd1082f7c5b2bdff757dd5ff655f655f6f171ad0a5f857,0x6de2d51acabecabedfe86ae45720f5354dd56f79af3685e22ea1aca8b2a1a6418f57b45cc29d52f14caa65519465354d4baa975195b55,0x2df43505865ba6179a598b0cd2c58f1f16aa598e9a2d983745c1183e59f2cc74d0cc2f34c798f30b99345cd18b3e598e9a74c5ba5baa05463a620b1f27055,0x1831706a31d31383a80a0280a02a05404e0fffea82a82a83b01dd502a3720b20275031708a3446e1b,0x12750140501402771c1ea06a71c1d87c37c1dc720b2227077110f2e32771c1dc707f7923da4,0x5c707603baf771dbc8d780f771dbdefee396e96e839d15c276416464e0fe772707f,0xfd40a804e0feb6e2208d22d48a7aa70cd59c3562208b36b2faccd5b1158b766bab4a35afa47d238ac1ad7eb3ab3acd75ffdd7d6,0x2fca37e91fa47d7dfeead7578b1584a403395d9c4fb38cc0328c1b8603baca7983710dc7328c0794f06f380da4b5c4d519460a305850585329e610906887237,0x3884878d88723d13d5ff48aa457f0aeae68ae3368164a8eaef28dd1d5ff374dd2b695b434ca0e6547b9,0x53b94f9e83d0f21e72f267a6e53a094389d01c0306730e6eb2b20e72719c9b3a0380f01e72f1ce5a4b57ecb32e32e109061090ca6a82beca142120c2120d8848,0x369f6b0eb0ebdcc74cde4683bdcc74cde0ef7fa47a91e6f07f785ce3c65c65c65c65c6edef7f,0x1a9eff8573054cde2d5da61091337fb89d01c0385ed9c5017b65017b621ad33994e308e236754701e53ccaf1c2389a576946ef9538bae04828907344828907,0x5d2a7175c087928dd7176e178e04fbb888cb707381196e389da13ec223936539c44472670674d111c99d0ce712c32d28f179a59e5869cb11209c41d969b05a67862f4cf0f9622413883b2d30d84cf0cf,0x45e69e9883b4cf112098b9e3e2e7d32c4482710765a61b09f96945a5039dc821689c1fcee410b44e0fffd40a804e0ff,0x6affa45522bfe110a08852b9bb4429936abbca376885326d57fda4b5875875ee776f2341de,0x1e776f077bfd23d48f3783fbc4789ffdbdeff53dfc2214110a4cfa6de46a67d3,0x16ff603a5039dc824209c1fce89623b209082707ffea05402707fff7923da407,0xfb030e181870f73bb791af01ee776f7bfb796196e9c2f34b38b0ce962c9cb8b582e70b5c39810c27062f4ce0f9650965308613a2e803383385e69c50,0x2716708613a2e84e2ca12ca610c2745d10659d282bffa45522bfb014c052b9b9059413abbca372757fc9de03ca,0x40a0280a0280a0280a03dfea7bfb014c0518e99bc8d31d337f82c09e0608c01255716026409601b0402f83ce2015,0xffe91548afec2fdd573720b292752455228dc9d5fc9dc70754155c70761f61f502a,0x171c82cb09d40a9c45cdb8c9dc75014071d87587540a9c720b2d2707502a71115ce32771fd40501502a071f,0xe0e5796945a5202c5d2968174c98835174e5a6bd4105d41105216f8a782c543be87cb426f8ae85e96bd4d7a82517684d7b4d04a27a13414848ba944942bfb8fd5,0x1c22e845d577115d2e320ba92757170aa71c9dc75771cdfca3dbdc717c1deede86b8ef76f71,0xef7fdc737f7923da471dbddef771dbcf6bc67bb8edef7fdc707f7923d,0xd238e0ec0775eee3b791af01eee3b7bdfdc72dd2dd502a31c2bb4e31c4165c4e0ab062e19463a62707,0x15014050140538029c009c1fff56e0153807f61cdd502a31c2bb8e31c4165e4ea062e1d463a6275014050140272b4a,0x172fb24572ea7aa28881894425922b887309a405216945a5621cd928873b249496b2421cd9210e65865a5379619ade20eda63a668b746f0fb7883b698e99bff,0x3ff883b698e99bcb4a2d2940a8c74cde4682ac1b5463a66f2341d4050140a81540a81bc1fff,0x3ab82a83fb0e696a81518e99bc8d5036a8c74cde46a80a0281502de0fea82a82a83b01d2d502a,0x26ede46a81b546ede46a80a0281502de5865ba65c598b0cd2c59a1f16b2598e16bc718427985ba86b85c4183e59f2cc213ce8ba334332e31e63cc213cd,0x8af73167cb3084f3a2ea8d3a67dd7fd73eca2cd5fea7d4e54e5f7567d4f3ef54517e517c2656f95c25f4903e048b3afd78b09f84bb110ca46502a92e12e738ae092048297,0x2054432900ca0aa0395])) q37cfg q37l6 q37n6 rfl (by decide +kernel)
def q37d7_6 : List (List Nat) := maskRows q37W [1,0,2,4,3,6,5] [17455,36015,35895,23997,16959,16957,47927,19627295,8507,29883,48055,26935,4148639,20630047,21567,24379,39863,33855,33983,70079,39967,49999,40143,40223,70175,70303,12378655,38751,17841567,70495,23515,70623,70735,38479,70879]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_6 : LevelN true q37T 7 q37d7_6 := levelStep_fast (nl := 492) (nx := q37x6) (deltaRead 503 0 (hExpand q37h7 10 11 1024 2048 [0x7e2ead5dc5238a471538d522b61d61d577115e8e320b3627571758a71173ae32771d5dc757fd22a915f,0x7d817fcc0bfe57376b3936ab8bae51bb59c9b55ff692d27ffd04ff693ffb054c1523,0x34cfa68e2e39099f4d1d5ffffb0eb0eab9b9059b93ab8b8f51b93abf93a9d545e42be2f2178a,0x3f3288a61d61730eb0ec8af785e43d5381790610746b8b496ab8bc850b9051b93abc5d92a27e55fccaf22b61d61d5737,0x120b3827571720a345d99b2757f2757fffec3ac3aae6e4693ab8b9151b93abf93,0x1a972b179027e542f205d7ab32ac7748ae2f215c5e428d17904e65c2ec0c2ed17185daae32e176c6109f30bb95c65c2be0c798f61d61d32e9980b35816727c5ad30616eeba2e48cef60f,0x6c19719718f31ec1f61c737f719bb8ffffb0eb0e9b9e2ce939f37172663d39e6eaffff,0x3b0eb0eab9b905dd13ab8b9451b93abf93fe2ec49fc5de12827a64f177a4ffe112a089523,0x699f4d1c5caa133e9a3af173110ca45e115429728cb8f326d22e6c8b9b4290b94410ca4b2915c8790f56bc525d95599522f12ec4432915d2ea325cd,0xd7348d56975086522aeaeba2eddda9d5ca5ce8a635aec4fd09fd61d61d5ddd65167654caa75420a14c5dd579d7aa70222c4593875b21512d71f378bb8345dd9b71,0x19a99b71ffffdde6e78b3c4e7cdc5cb18f4e79babfb8fd5d8758755dc457ab8c82ef89d5,0x7172ea71c9dc75771d4d61aa2348c1313f64411327619584b54c3da15707dc30da88a689dc60fb04e813e8461049eab0af615,0x1c4fe2b32bb0bc61954f54e1832f0d7161b26d604f32a6b04ea13eac11517bcaecaafb2ab32ac6eb0e887522bd9546887526ade65,0xbd53835c0875693b552d28b4a073a2be4ec821c49c1fcee410e24e0fffd40a804e0ff8be47317c8f7,0x4f0e7b788436a19943dcf7219ede872be87bfffb7a0fa1bd5d29cd28d15f46d024251d5ffff,0x3f9ba0484a3ab9babfb0e6940e7457d9d904851383f9dc824289c1fffa815009c1,0x3fb02fa1817d0f731d33791a0ef731d33783bdfe91ea479bc1fffde48f691c70761d61d,0x2f771dbc8d780f771dbdefee3ec09e771608c018655525809902580627ddc30400583b8efbaffbafb28b3d7f945f,0x945c945cbe258df7567d579f7aa28b97ca2f84cadf2b84be9207c091675faf161400cac444111940e2aa41196e1244410490241650381196e22208800c1dc72dc95b92b7d9d9318e0cee7,0x1ea7aa1030e431030e42656e4ac25ca481c812326cf65670cb0cb13d07059671619d67a71076ce99c2d84e4d9ce0d94e0fb3d3883b674d9ce8ba44ce0ce0b393107671ece7339d175a733d3883b,0x2ce9b39d177e9cea6e6595df53d514432ca2ce1256595c252160b3a4b9865b397679419d82833d867605f2398be47b9c1ce6f1086d40287b9ce4339bd00a1e,0x7ffede70273416ab89d57313d26e86747540afffffcdd0ce8eae051bab815,0x796e6fb3a00af728500ade2b795c40c1a2061c84cad05612a4950149140])) q37cfg q37l6 q37n6 rfl (by decide +kernel)
def q37d7_7 : List (List Nat) := maskRows q37W [3,2,4,5,0,1,12,13,14] [6255,431,23357,18231,6479,463,4443,4955,6239,41055,49247,415,24925,23389,18263,47447,9559,3927,351,6447,4923,3895,27771,18103,6351,27883,53995,24813,23277,18151,47335,5327,9935,4331,4843,9447,3815,6303,239,27835,5279,9887,4795,3767,61535,82543,126229053,61503,82495,126208571,72268861,20150845,72262199,41110583,11677758,41535,4096571,7664190,46655,58975,59503,86985277,86983741,86978615]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_7 : LevelN true q37T 7 q37d7_7 := by apply spFour (ws := spareWitnesses (List.range' 466 64)) 16 <;> decide +kernel
def q37d7_8 : List (List Nat) := maskRows q37W [3,0,4,1,5,12,2,44,47,34] [174015567,117855,118879,8226907,231535,217375,99423,79967,18055262,189091931,10028126,218231,219261,191,847,94543,10551,19767,10359,400671,401695,815,799,291103,94511,12605,12599,98615,8507,9531,18735,7471,10423,19639,567479,568507,569531,687,94383,12477,12471,8379,9403,18607,7343,12447,23711,20639,22687,11423,245879,95357,12909,12903,10855,20071,8811,9835,272495,8795,623,12879,24143,21071]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_8 : LevelN true q37T 7 q37d7_8 := by apply spFour (ws := spareWitnesses (List.range' 530 64)) 16 <;> decide +kernel
def q37d7_9 : List (List Nat) := maskRows q37W [2,3,12,4,0,1,5,11,34,91] [10555,19771,117051,22843,11579,16699,52539,200799,201839,253309043,364607,687,671,10783,19999,8759,9783,73851,8407,9431,28797,21629,40055,32831,73839,73963,26831,30927,8423,9447,28909,21741,58599,40167,61615,32943,18607,7343,73823,73947,17615,37071,28893,21725,45151,87135,58583,40151,61599,32927,18591,7327,108655,97399,63551,109679,25726,88190,50239,77943,19551,86079,16956510,7145559]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_9 : LevelN true q37T 7 q37d7_9 := by apply spFour (ws := spareWitnesses (List.range' 594 64)) 16 <;> decide +kernel
def q37d7_10 : List (List Nat) := maskRows q37W [3,12,2,0,5,4,1,9,8] [415,22111,15983,201279,201405,8379,32831,23739,12475,9391,3759,31419,42171,17595,15035,28319,22175,44719,16047,38007,8477215,10015,8511031,37951,8674871,8482351,3131439,70239,351,3576911,3125839,38519,38743,47959,9551,3919,48223,60023,35903,33375,285309,40543,25711,30271,34427,27247,3127406,285821,83519,123455,56383,286333,75327,84031,52831,34927,50295,286845,74815,98879,110199,99439,287357,66159]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_10 : LevelN true q37T 7 q37d7_10 := by apply spFour (ws := spareWitnesses (List.range' 658 64)) 16 <;> decide +kernel
def q37d7_11 : List (List Nat) := maskRows q37W [2,3,4,0,5,1,11,13,14,12] [173615,7727,404543,43575,38455,6396975,154159,6647855,6286887,6281767,575551,292383,248351,576575,114207,203295,164407,471,28989,21821,40251,33071,8563,9587,29045,21877,58739,40307,61799,33127,18791,7527,55419,8411,9435,28861,21693,40123,32943,55515,107739,28893,21725,45215,87199,58587,40155,61647,32975,18639,7375,577599,23197787,18756669,93303,124023,24996925,71743,34807867,28564527,97403,63599,578623,25726]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_11 : LevelN true q37T 7 q37d7_11 := by apply spFour (ws := spareWitnesses (List.range' 722 64)) 16 <;> decide +kernel
def q37d7_12 : List (List Nat) := maskRows q37W [1,2,0,5,3,11,4,7,20,8] [88189,50295,17866831,34804767,28561495,143483,79995,60511,77887,30910,31055,86135,64702,64847,65659,24983631,10575,75822173,34794527,28551255,44095,31863,16974927,19791,34803743,28560471,196731,140351,42174,42319,75853917,575,111679,28847,28831,431,293023,45215,87199,61623,248991,32951,32927,7351,249979,251003,101711,847,174143,29231,221727,815,799,45599,87583,62007,33335,18999,7735,133243,34127,96319,41295,579679]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_12 : LevelN true q37T 7 q37d7_12 := by apply spFour (ws := spareWitnesses (List.range' 786 64)) 16 <;> decide +kernel
def q37d7_13 : List (List Nat) := maskRows q37W [0,2,1,4,5,3,11,27,20] [33399,8991,3130447,41595,45179,11423,54335,17403447,14281775,40567,25711,290367,34429,27247,5791,17397815,14276143,3127375,64635,49787,54847,18719,55583,51323,36475,8351,8479,17400375,14278703,102011,51999,52511,72315,24351,19743,68207,415,29367,9423,3791,351,136911,68303,22687,43679,29399,20183,30927,16591,223,35999,54431,17502775,26867759,14381103,45119,62015,290879,20279,31023,16687,9551,3919,63837]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_13 : LevelN true q37T 7 q37d7_13 := by apply spFour (ws := spareWitnesses (List.range' 850 64)) 16 <;> decide +kernel
def q37d7_14 : List (List Nat) := maskRows q37W [1,0,2,4,5,3,20,43,11,56] [154971,210255,275791,338015,223,87135,855,405599,40279,40031,61775,248927,33103,32863,47199,24671,7263,60511,109663,154719,210015,62559,84063,34911,29791,293431,129087,143423,338487,87227,695,40119,61615,32943,72894,65725,47291,24763,310431,312479,18607,7343,582839,583863,584879,311471,87607,34871351,75873327,28628015,75830319,6330415,40247,62247,249399,33575,33335,19239,7975,34845991,28581159,34802983,6283559,33071]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_14 : LevelN true q37T 7 q37d7_14 := by apply spFour (ws := spareWitnesses (List.range' 914 64)) 16 <;> decide +kernel
def q37d7_15 : List (List Nat) := maskRows q37W [0,4,1,2,3,5,79,11] [92831,68767,7163423,7165215,26557,17567,30395,21435,146495,49823,51387,45758,146751,147007,33183,43935,1951,101695,30527,1662495,1591327,30623,51643,147263,147519,3369531,3371838,63996221,2526255,1362865679,5833775,2043197,8063535,5387823,1597231,147775,3365435,3372094,69183,2080573,64221487,1362873359,4503599,1827901,38357551,24695,3707,16247,4983,2173,2429,11895,6263,4703,1887,15735,21111,8823,7543,148063,78431,3370299,3363646,21431355]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_15 : LevelN true q37T 7 q37d7_15 := by apply spFour (ws := spareWitnesses (List.range' 978 64)) 16 <;> decide +kernel
def q37d7_16 : List (List Nat) := maskRows q37W [3,2,14,5,1,0,4,13,7,95] [76379,747,10873,42617,827,9787,19059,7795,141423,76895,339259,116847,119903,340283,55359,431,9391,73823,73947,55455,107679,415,9375,18647,7383,73839,73963,55471,107695,18663,7399,164959,26927,97343,63607,118879,25725,88189,50295,77887,31023,219231,86135,64815,44095,31863,140351,42287,34095,41263,18743,7479,95327,8103967,8122399,8045623,6252599,96319,201823,66623,6260854,90223,80959,51319]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_16 : LevelN true q37T 7 q37d7_16 := by apply spFour (ws := spareWitnesses (List.range' 1042 64)) 16 <;> decide +kernel
def q37d7_17 : List (List Nat) := maskRows q37W [2,3,0,5,1,4,14,13,53] [34430,27255,3127413,64623,36463,101999,72303,52831,34935,296511,60527,42607,50299,110203,99447,297023,65135,102511,66167,203839,21627,19067,3419191,3325495,3143283,3140723,298047,71279,103023,82043,36015,40123,96875069,96825375,9030205,96775711,103711,194231,13482045,4117023,7684669,30383,46779,97321533,111903,97230909,4125215,90582047,90540093,3671583,5009469,83631,98491,177988639,148255,46972959,128885422,148555807,148507310,5519,10127,3991,12063,10527]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_17 : LevelN true q37T 7 q37d7_17 := by apply spFour (ws := spareWitnesses (List.range' 1106 64)) 16 <;> decide +kernel
def q37d7_18 : List (List Nat) := maskRows q37W [3,2,0,13,5,1,4,9,18] [27831,27959,9838647,4933175,7162935,123487,125051,46973495,106636343,53919,54047,3175471,3716151,298559,106586679,62075,48703,31855,12925,44157,25199,71803,38975,43119,477,4255,4767,32891,22079,15983,8413,112347,32863,32987,23773,12509,9423,3791,42205,28319,22175,44751,16079,4383,4895,205143,204895,37983,9551,3919,70207,87103,3125807,125563,55871,3126319,66683,48191,61535,33343,3130478,40511,25711,58975]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_18 : LevelN true q37T 7 q37d7_18 := by apply spFour (ws := spareWitnesses (List.range' 1170 64)) 16 <;> decide +kernel
def q37d7_19 : List (List Nat) := maskRows q37W [0,2,1,3,4,5,13] [8701,6879,781911,27387,30843,25211,74815,18939,21115,13295,8799,74943,75071,18811,24827,24927,75199,75327,22910,16607,51391,51519,831775,831903,75455,75583,36603,31099,75711,75839,25467,2901687,2901949,2233655,3263,1005999,2231991,1229751,905519,1017007,1908919,1239991,75967,76095,66348975,66460463,66571935,30226847,11820063,794015,17950639,1024047,17951903,801055,8699447,2916081191,2149821,923439,1257911,27428157,10687,76607,24528701,24528431]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_19 : LevelN true q37T 7 q37d7_19 := by apply spFour (ws := spareWitnesses (List.range' 1234 64)) 16 <;> decide +kernel
def q37d7_20 : List (List Nat) := maskRows q37W [0,1,2,5,4,3,25,22,7] [98115103,171311,5076511,206399,206911,91951,79831071,9431,3799,89183,89247,463,4815,46687,81615,48847,90839,31959,5485,126559,10093,9039,5967,9575,3943,4019279,35935,4914775,3127383,5112863,207455,30303,4942939,4939867,4932695,4974167,306751,65631,4023951,8965663,39087,43191,92319,54411323,42370607,27654199,22191,16055,42375215,27658807,127135,60479,70319,54427195,4783,46895,62255,62767,32047,171679,4102191,88751,4060207,4075567]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_20 : LevelN true q37T 7 q37d7_20 := by apply spFour (ws := spareWitnesses (List.range' 1298 64)) 16 <;> decide +kernel
def q37d7_21 : List (List Nat) := maskRows q37W [1,0,2,3,4,5,22,106,121,61] [8045647,6252623,8253487,9519,8208463,9807,213111,96367,66671,6260823,344127,81326127,84824111,81344543,93727,81179709,81254455,80364599,81181727,6336543,108083247,84854831,108101663,124447,614463,615487,107936829,107938847,6367263,16699,84747311,16927,105583,130167,18719,6523935,7455,319,362275887,616511,163119,97583,181535,799,617535,163375,618559,619583,416831,417855,57887,417311,418335,25787,88251,50335,146591,8367,9391,17591,11447,620607,18591,7327]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_21 : LevelN true q37T 7 q37d7_21 := by apply spFour (ws := spareWitnesses (List.range' 1362 64)) 16 <;> decide +kernel
def q37d7_22 : List (List Nat) := maskRows q37W [1,0,3,5,4,24,2,115,19] [191,44191,25303,73431,4303,4815,310991,311503,9431,3799,44095,25207,73335,25151,15675,4911,9019,32319,5183,9791,21055,4207,4719,8827,5755,55359,8255,209503,23615,12351,9335,3703,31295,42047,17471,14911,15423,42559,112703,50751,4671,16959,20543,8767,18495,311871,209471,51775,52287,24127,19519,3647,312383,312895,313407,192575,13887,313951,4162639,129780827,13422875,4057871,7625499,38666511]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_22 : LevelN true q37T 7 q37d7_22 := by apply spFour (ws := spareWitnesses (List.range' 1426 64)) 16 <;> decide +kernel
def q37d7_23 : List (List Nat) := maskRows q37W [1,0,2,19,5,4,3,48,8] [15535,463,8879,4311,5815,210039,210551,5351,9959,26855,210151,210663,314999,315511,13451823,73551,7654447,39007,13387823,3137071,89151,13467703,39999,13417503,13528095,13382687,15647,127551,43119,22111,15983,128063,70239,3576351,128575,150303,128799,8991,5919,9551,3919,48223,118335,33375,7590447,3130415,172095,7753271,35903,7614495,82955807,30271,316023,64063,144447,107071,52831,10712111,3261543,69695,62472279,130289751,3639383,72023]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_23 : LevelN true q37T 7 q37d7_23 := by apply spFour (ws := spareWitnesses (List.range' 1490 64)) 16 <;> decide +kernel
def q37d7_24 : List (List Nat) := maskRows q37W [0,1,3,2,5,4,9,7,77,6] [632895,633919,124885039,143919,78111,299295,635191,636215,314671,637231,9503,91451,92475,18735,815,345207,345247,315455,258207,224776247,77919,17024031,19699743,9888799,14348319,422047,191551,135231,180383,30941,132032571,16977053,26934303,26775695,31375,9842219,26887227,27103291,19575,8046623,20015,219295,8246303,219695,638015,255095,255135,10065979,19707951,9897007,192631,64727,8091735,65127,56246359,38416471,27713639,65167,9876011,38371359,27668527,256119,301175,259191]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_24 : LevelN true q37T 7 q37d7_24 := by apply spFour (ws := spareWitnesses (List.range' 1554 64)) 16 <;> decide +kernel
def q37d7_25 : List (List Nat) := maskRows q37W [0,1,3,9,5,2,4,7,8,18] [671,799,19023,7759,56863,44575,89679,32335,319,282687,33981,41149,16543,65719,47263,24735,184503,18607,7343,34975,29855,89263,260279,31919,31927,423007,193847,193599,16671,65847,47391,24863,151863,18735,7471,35103,29983,89391,32047,29467727,347231,96319,35705935,66623,21423195,132019315,6260843,83069,90237,57104502,126047,639095,80959,51311,38374455,27671655,54383,9876598,21417051,9995379,6254699,38363191,27660391,129149]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_25 : LevelN true q37T 7 q37d7_25 := by apply spFour (ws := spareWitnesses (List.range' 1618 64)) 16 <;> decide +kernel
def q37d7_26 : List (List Nat) := maskRows q37W [0,3,4,1,5,9,2,15] [24951,56895,160095,25719,18295,11227,8143,25663,25783,18359,16574,46239,32063,4783,1967,14267,11195,22447,65183,8111,8095,65343,65599,48845915,9644123,48854095,6968399,12275035,9599323,19410255,6923599,14284635,9604443,14292815,6928719,14282271,14275151,1577295,35447,51063,160351,29303,36215,6478383,160607,8481839,42047,6207,160831,1572655,10271035,9599803,6924079,17519,30327,21367,5389405,5381687,5372727,21311,25151,65855,33599,5397565]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_26 : LevelN true q37T 7 q37d7_26 := by apply spFour (ws := spareWitnesses (List.range' 1682 64)) 16 <;> decide +kernel
def q37d7_27 : List (List Nat) := maskRows q37W [0,3,1,9,4,5,2,6] [5389373,5356063,6303,5365551,9594159,5373727,6918431,53087,40149863,161143,9644647,19455575,6968919,56204135,9625959,33022807,6950231,161399,32635,51323,75583,161655,33119,223,44895,4029215,4027727,9592655,66111,106103,8863,7583,39327,33695,106199,34775,34655,15775,21151,14287,11215,35707,51579,35647,42303,106303,19414559,6927903,62015,87103,161855,6933279,12272431,9596719,6920991,50751,34879,162111,6480431,6477359,6474271,11119,12286031,12328807]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_27 : LevelN true q37T 7 q37d7_27 := by apply spFour (ws := spareWitnesses (List.range' 1746 64)) 16 <;> decide +kernel
def q37d7_28 : List (List Nat) := maskRows q37W [0,3,1,2,5,4,18,73,7,30] [49065487,56863,33482086415,38362639,327339055,10799,649279,183742511,225662503,426047,114223,426543,650799,42167,415,9375,322749,324797,651423,652447,653487,323759,18607,7343,102523,85115,8280095,654399,21658685,256287,655423,142459,209015,301343,656447,303223,657471,259359,192631,42327,8069207,6285415,34139,41307,18767,7503,8236119,8376407,8045647,6252623,96351,66655,6260845,658495,83067,90235,80991,51311,659519,54383,6254701,660543,129147,99451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_28 : LevelN true q37T 7 q37d7_28 := by apply spFour (ws := spareWitnesses (List.range' 1810 64)) 16 <;> decide +kernel
def q37d7_29 : List (List Nat) := maskRows q37W [0,3,1,2,5,4,7,40,18] [36667,330815,70971,102203,331327,58683,72507,35119,60731,331839,65339,102715,66351,213567,3453999,3335215,103227,85785647,4111903,3220015,332863,127071,5032509,110604343,9881119,4975647,8407,12503,3791,4021911,63159,10708661,3127469,51383,3130023,42679,50359,71351,84663,4024863,4019231,17855055,14740559,66655,3138639,106591,14733903,173663,59999,100959,118367,151647,17857615,17841743,17853007,7638559,35935,61535,16063069,214111,80991,7592541,7616605,10711645]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_29 : LevelN true q37T 7 q37d7_29 := by apply spFour (ws := spareWitnesses (List.range' 1874 64)) 16 <;> decide +kernel
def q37d7_30 : List (List Nat) := maskRows q37W [7,1,0,2,3,5] [948831,954351,391327,391343,5247,5695,7935,3263,3839,7423,3455,615535,1338607,390959,8127,6271,21951,14271,22015,11647,2007967,392543,10495,13695,22079,397151,6463,4607,2565303,1338935,8063,1004447,894135,1617655,16383,16447,7359,9087,2121311,393247,13439,1619615,26879,7103,12607,14911,2118751,2120479,9471,10559,16639,393183,22143,26943,22207,4415,7615,5375,6335,16511,8447,1339039,391775,9407]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_30 : LevelN true q37T 7 q37d7_30 := by apply spFour (ws := spareWitnesses (List.range' 1938 64)) 16 <;> decide +kernel
def q37d7_31 : List (List Nat) := maskRows q37W [1,0,2,3,5,7,4,6,74] [98879,110143,177727,215615,216127,178239,132159,28735,26687,21567,19007,93247,17583,15023,91823,28847,90287,26799,81071,21679,92847,19119,78511,93359,67247,133295,56895,101439,81983,69695,5077079,4956359,333407,108821583,125135,333919,109267535,125647,334431,334943,120663,80215,216671,217183,217935,121167,9551,463,41482831,47823,218207,218719,90982491,4019399,47903,150303,4134167,4348959,4093719,4093471,4230175,4230687,4231439,105249551]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_31 : LevelN true q37T 7 q37d7_31 := by apply spFour (ws := spareWitnesses (List.range' 2002 64)) 16 <;> decide +kernel
def q37d7_32 : List (List Nat) := maskRows q37W [1,0,8,3,2,5,10,21,15] [33455647,3160095,41602107,41578043,335935,336447,41482783,3169311,218175,218687,104751,336959,174895,26175,66623,59967,100927,35903,61503,8887,219323,121407,121531,41535,45119,247,9375,3743,133695,63039,80543,25759,337471,30271,58943,37487,34415,27231,68703,18551,35447,12407,9311,53367,3679,3703,64575,49727,83519,109119,337983,51263,36415,23855,12591,65599,9503,17711,15151,58431,72255,56383,100415,75327]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_32 : LevelN true q37T 7 q37d7_32 := by apply spFour (ws := spareWitnesses (List.range' 2066 64)) 16 <;> decide +kernel
def q37d7_33 : List (List Nat) := maskRows q37W [1,2,3,0,5,4,8,50,6,116] [168031,265311,120927,85087,100447,149599,197727,220255,57439,53343,43103,37983,57679,53583,43343,38223,113759,202847,163935,34351,41135,22711,115970103,83861535,676927,11447,9944119,9845035,10023995,83850271,16567,115963959,12459041837,677951,83855391,101710895,48303,357535,96415,679101,680125,431,34991,116304927,83972127,681023,133423,46412847,682047,378943,170387503,35961915,39471,327227,286267,683071,684095,685599,686623,815,30255,202031,687167,379967]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_33 : LevelN true q37T 7 q37d7_33 := by apply spFour (ws := spareWitnesses (List.range' 2130 64)) 16 <;> decide +kernel
def q37d7_34 : List (List Nat) := maskRows q37W [1,0,2,4,5,3,16,69,21] [132010043,344127,15540094991,15549908523,17894447,17866799,17857071,17894959,17920047,33463,95415,3791,344759,345271,345775,164015,45727,46239,9391,3759,53547575,53609527,3183183,301525047,301970999,53523503,3183151,351,4923935,4938807,3127375,10708511,49759,57975,33623,33591,7168567,95575,219711,220223,9551,3919,41567,73823,74015,133727,63071,74583,40791,80719,25935,10711131,42591,50271,65119,91231,173151,220767,26719,21599,3150415,3143247,4946975,36196407]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_34 : LevelN true q37T 7 q37d7_34 := by apply spFour (ws := spareWitnesses (List.range' 2194 64)) 16 <;> decide +kernel
def q37d7_35 : List (List Nat) := maskRows q37W [1,0,2,3,4,5] [4409007,4525343,2792415,43455,37855407,23863663,4516447,395423,4914799,4409455,4915551,2792863,43583,4949103,4949167,395871,6857271,2787959,6969463,15721271,11651959,1233007,6857695,410975,398111,24090735,43775,43839,6865839,4411695,6866591,2795103,43903,43967,18341231,2796527,44031,44095,27775,27839,2814943,2815007,2789919,3293627,3293243,3292319,24249391,340488151,38411439,24252463,394015,6415291,6414907,6413983,6419167,340491735,6411743,397599,4072735,7474399,1165890483,4072763,536094771,340489075]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_35 : LevelN true q37T 7 q37d7_35 := by apply spFour (ws := spareWitnesses (List.range' 2258 64)) 16 <;> decide +kernel
def q37d7_36 : List (List Nat) := maskRows q37W [1,0,4,2,10,5,6,3] [5368631,17247,8044343,17271,15035059,13663,8040735,5365023,111791,112047,97231247,97454223,3581327,8263823,176815,177071,8061471,5385759,8031775,9311,36927,8064047,24895,87615,56895,87871,46399,88127,27743,5355575,25951,112191,26207,12127,59455,9823,26555,11871,88383,88639,17471,5356063,6239,5463855,112447,21311,25151,65855,33599,45631,75583,33087,88895,89151,66111,19919,19775,13375,10815,46655,8799,7519,7007,19807]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_36 : LevelN true q37T 7 q37d7_36 := by apply spFour (ws := spareWitnesses (List.range' 2322 64)) 16 <;> decide +kernel
def q37d7_37 : List (List Nat) := maskRows q37W [0,1,4,2,3,5,6,10,15] [91855,28879,90319,26831,81103,21711,92879,19151,78543,93391,67279,133327,31439,42191,174255,69807,354367,309109307,309555259,56199199,64607,43336247,78911,309986359,43399199,310432287,43266591,49759,356927,357439,225343,225855,57100335,311803963,312249915,143680031,83551,109151,358975,359487,117023,44617789,44711967,313555487,44604447,51295,42847805,226619,31888955,32023099,31686199,10739255,36447,12956951,16963863,75575,23895,10768431,60727,10753334,131895,67383,10767143,10768679]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_37 : LevelN true q37T 7 q37d7_37 := by apply spFour (ws := spareWitnesses (List.range' 2386 64)) 16 <;> decide +kernel
def q37d7_38 : List (List Nat) := maskRows q37W [1,0,3,4,2,5,15] [2678095,783567,90359,13969467,90431,90559,24766779,49503,90687,90815,796859,27133,22909,37871,90943,91071,33135,56767,56895,784847,784207,17058639,14605903,837151,837279,28545359,17519,3265871,91199,91327,91455,91583,15415855,30527,79843119,15434911,79954591,15387679,798111,91967,22188447,805919,92095,92223,26870943,811295,26759455,811167,92351,92479,4251167,12729519,19903,80620463,795039,3247775,92735,15812663,15812791,798495,12269727,6249375,4131103,93119]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_38 : LevelN true q37T 7 q37d7_38 := by apply spFour (ws := spareWitnesses (List.range' 2450 64)) 16 <;> decide +kernel
def q37d7_39 : List (List Nat) := maskRows q37W [1,0,3,2,4,5,6] [93247,12381215,17844127,81288879,81400367,14175,12268063,25183,93631,93759,4243231,4241951,4255647,4261023,93887,18911,81851055,81962543,31012511,94271,82187695,82299183,21087,94655,94783,28916767,33247,94911,95039,95167,95295,57023,57151,57279,7638175,7638303,7638431,7676575,95551,83296687,83408175,13157919,15199,95935,9282847,83626655,9255839,10719,96191,96319,83963055,84074543,84186015,25654815,10928159,12639,57407,57535,57663,2694455,96831,84415151,84526639,18783]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_39 : LevelN true q37T 7 q37d7_39 := by apply spFour (ws := spareWitnesses (List.range' 2514 64)) 16 <;> decide +kernel
def q37d7_40 : List (List Nat) := maskRows q37W [1,0,3,2,4,5] [48639,402591,48703,48767,403999,48831,48895,7080671,398367,48959,49023,49087,11149983,403039,49151,49215,11763167,403743,49279,49343,49407,9923615,401631,49471,49535,49599,49663,49727,20863,49791,49855,49919,49983,50047,393823,393567,392927,392607,7749599,11205727,9198943,50111,50175,50239,50303,50367,50431,50495,50559,28927,28991,29055,25311407,15611951,3123871,3123423,29183,29247,2902967,4287,12991735,1619935,29311,29375]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_40 : LevelN true q37T 7 q37d7_40 := by apply spFour (ws := spareWitnesses (List.range' 2578 64)) 16 <;> decide +kernel
def q37d7_41 : List (List Nat) := maskRows q37W [1,0,3,2,4,6,41,36,55] [204695071,145383503,93653071,14943,205141023,145829527,84734103,17567,56895,101439,81983,76351,236095,236607,97855,206399,206911,91935,91807,26911,351,92959,93471,67359,94495,95007,230975,231487,231999,232751,143663,95807,78514207,70487071,26783,68257311,23322655,233023,233535,23223351,33855,103933495,219711,220223,80991,223,78431,133215,234047,234559,404603,235071,167023,107631,225343,225855,92831,93343,67231,235583,167607,97463,405055,405567]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_41 : LevelN true q37T 7 q37d7_41 := by apply spFour (ws := spareWitnesses (List.range' 2642 64)) 16 <;> decide +kernel
def q37d7_42 : List (List Nat) := maskRows q37W [1,0,2,3,4,5] [440991,418911,418975,419039,441055,441119,441183,441247,441311,441375,441439,441503,399135,403103,400799,408479,405727,419871,51391,7768415,44771359,51519,51583,51647,9222775,9217847,9217887,9249439,51775,51839,51903,51967,52031,52095,52159,52223,52287,52351,52415,45661487,45717231,52607,52671,52735,52799,24191,1626143,1628831,52863,11775,52927,52991,53055,53119,53183,53247,53311,53375,53439,24255]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l7_42 : LevelN true q37T 7 q37d7_42 := by apply spFour (ws := spareWitnesses (List.range' 2706 60)) 15 <;> decide +kernel
def q37d7 := (((((q37d7_0 ++ q37d7_1) ++ (q37d7_2 ++ (q37d7_3 ++ q37d7_4))) ++ ((q37d7_5 ++ q37d7_6) ++ (q37d7_7 ++ (q37d7_8 ++ q37d7_9)))) ++ (((q37d7_10 ++ q37d7_11) ++ (q37d7_12 ++ (q37d7_13 ++ q37d7_14))) ++ ((q37d7_15 ++ (q37d7_16 ++ q37d7_17)) ++ (q37d7_18 ++ (q37d7_19 ++ q37d7_20))))) ++ ((((q37d7_21 ++ q37d7_22) ++ (q37d7_23 ++ (q37d7_24 ++ q37d7_25))) ++ ((q37d7_26 ++ (q37d7_27 ++ q37d7_28)) ++ (q37d7_29 ++ (q37d7_30 ++ q37d7_31)))) ++ (((q37d7_32 ++ q37d7_33) ++ (q37d7_34 ++ (q37d7_35 ++ q37d7_36))) ++ ((q37d7_37 ++ (q37d7_38 ++ q37d7_39)) ++ (q37d7_40 ++ (q37d7_41 ++ q37d7_42))))))
theorem q37l7 : LevelN true q37T 7 q37d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append q37l7_0 q37l7_1) (LevelN_append q37l7_2 (LevelN_append q37l7_3 q37l7_4))) (LevelN_append (LevelN_append q37l7_5 q37l7_6) (LevelN_append q37l7_7 (LevelN_append q37l7_8 q37l7_9)))) (LevelN_append (LevelN_append (LevelN_append q37l7_10 q37l7_11) (LevelN_append q37l7_12 (LevelN_append q37l7_13 q37l7_14))) (LevelN_append (LevelN_append q37l7_15 (LevelN_append q37l7_16 q37l7_17)) (LevelN_append q37l7_18 (LevelN_append q37l7_19 q37l7_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append q37l7_21 q37l7_22) (LevelN_append q37l7_23 (LevelN_append q37l7_24 q37l7_25))) (LevelN_append (LevelN_append q37l7_26 (LevelN_append q37l7_27 q37l7_28)) (LevelN_append q37l7_29 (LevelN_append q37l7_30 q37l7_31)))) (LevelN_append (LevelN_append (LevelN_append q37l7_32 q37l7_33) (LevelN_append q37l7_34 (LevelN_append q37l7_35 q37l7_36))) (LevelN_append (LevelN_append q37l7_37 (LevelN_append q37l7_38 q37l7_39)) (LevelN_append q37l7_40 (LevelN_append q37l7_41 q37l7_42))))))
def q37x7 := toC16 q37d7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37n7 : 2728 = q37d7.length := by
  simp only [q37d7,List.length_append,q37d7_0,q37d7_1,q37d7_2,q37d7_3,q37d7_4,q37d7_5,q37d7_6,q37d7_7,q37d7_8,q37d7_9,q37d7_10,q37d7_11,q37d7_12,q37d7_13,q37d7_14,q37d7_15,q37d7_16,q37d7_17,q37d7_18,q37d7_19,q37d7_20,q37d7_21,q37d7_22,q37d7_23,q37d7_24,q37d7_25,q37d7_26,q37d7_27,q37d7_28,q37d7_29,q37d7_30,q37d7_31,q37d7_32,q37d7_33,q37d7_34,q37d7_35,q37d7_36,q37d7_37,q37d7_38,q37d7_39,q37d7_40,q37d7_41,q37d7_42,wireMaskSize,wireBankSize] <;> rfl
def q37h8 : Array Nat := #[1785863,209731599,1851415,2050075,2377759,1323071,469119,205055,1388831,1257791,1587535,209600855,3232089,2707803,2969949,3297631,930175,731583,1126879,209664495,210391537,209998323,2181623,1985019,2249213,2773503,268442367,404287,799583,15215,209535863,1721215,140287,535615,209464447,865439,1062079,601343,339263,273791,2116995,1920391,3102089,2446731,2839949,3038606,3366287,1525143,1656223,669119,1457615,2643409,2512339,3825108,3628501,209870294,3431895,2905561,209935834,4480475,2577885,2315743,1195503,998911,71679]
def q37d8_0 : List (List Nat) := maskRows q37W [3,0,2,4,5,1,12,11] [3935,3903,3711,3709,3647,72511,41535,49983,54335,12411,11643,11579,9071,9023,9007,72767,23663,253,223,2655,4959,2167,2423,4479,9343,27775,4223,4719,1903,7039,4029,3743,2231,2495,2487,8639]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_0 : LevelN true q37T 8 q37d8_0 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 466 0 (hExpand q37h8 11 12 2048 4096 [0xcb6258a50847088e208891120947124238a248948948b845c8a38547172c658ca4a38c9628e365ffb88e3a5b88e3e24448248248948b321bc86f2224f196cf95bd1c85cd1c8b7cb67cade4dc265b396ce5472562908e4eec,0x243c44818b90509bb08b1092841d2da45b29c416df4228de5ca8e4884727147028e2e58cb1949950254a80e65d1ca4bdc95be24448248248948b321bc86f2102513a04a96cf95bd01b5cd1cab7cb67cade4dc265,0x6ce5b38e8e223fddbb17e58d9a396b38ca80f6efb9ddf1d1c5c7f346eef89aee02b060574c7472f1ee9cd147312c51c2c7c063f9a28434d2d9f28373063f7758a50c8e611c01a2689bf,0xcb668e66ce54734604c0ca8e151c0cb19632c51cdca647392ffdc473b2828e7a534a694c8e7e547406951d0cba3a29734a6e39a5b3e5051d1dcd1d2032d9f29ae18196ce5b3323a5bb228e9ac533c44c3173346,0x128628668c70123a7b735a059d98b0686a025c51d3191d2c51c0a38b89a26f475064752602cc048ea8c0981347f35dd980bf06e9c13473017e0dd3e8eac13011808d74981c0b05f,0x1475efa3b07fda7ca6e51f6b739fb77b5f3b72dfdb3fe5f2c658bff3fe08ec61fbffff3fe1fbfffffffff3,0x1fdffff8fe28ed87fd1db8ffb957f5fd1dc5400ab00147723fe8ee87fddbb41d1d7f006ec007ffffea3fffb43e81545a,0x8e76368f6e270e5e3fd1b0975fc00ab00afe3a3c11d1e10fed0e531283b589c368da270963d1b0fe5f2c6588ff2954a555fd1e1d65,0x6e4a003fb7683a7afe0173001ffffffebf805cc02bfbf8bfa3c67f17f478effb4f37f69ce7b5ed739f2f7ff6ce5c7f,0x17fd1e43cff823c987effffa3ca79ff0fdfffff83ffffcff7fffe5471962451cdddd2a3ae8a3b2951dec51e2c51e6ddcd4a8242547a72a3d4950484a8186e23d5,0x147acda547af711ec20616d147b28f6a54719147372c658cb147a12a3db8ca8f725d1eecbdc96e47fb17f96cf95030dcd030c7f96cf95030a3deb9a3df40c32d9f2a061b9a06196ce5b38ddd62949628f82edca8f8aedc6edc6edc6edc65,0x6cd1f1d9ca8f92eddccac951c6a3828a39cbba59c51d9ca8efa33950374b24b24a81ba565c47cb7db4b7ee23e667147ce8fa25471b147392c658ca8fa65d1f54bdc96e47f96cf94acb99592d9f29588faee68fb0ac96ce5b36bff,0x1fffffffff479a8fb51c15dd347dc8fbe681b9b49b640dccfe68fc11f8cd03749a06e67f3927799fb667fca8e391c1c51cea397969147692a3bf8d25bf147aa8f390ec4a81fa28f96fa1da9502d4a19432a05a,0xdcbbf2e28fd11faca8e3a28e7658cb19628fda547ef1951fc4ba3f997b92dc8ffe81fb96cf96373bbe3fcb67cb147f5734789196cf963738cb672d9dc8dc8d3fbff851fd87fa5df4f,0x3f77d2efa174f2e9fdffc3fd2efa7fddf4bbe85d3cba7fffffffbd068f410ff4bf4ffbf46a9ed52fd034ff0d0ea5b4,0x9d4b69e8ff11fea383472f447fc8ffe97d2002401be8169b076c816920153bbe8900d20252fa40540fd7d02d0740b4901a9ddf4bf4bf40d102d51b5343af4be1d02d5fa77c34c34d01b53ba68f41a0d1e8d5329d0a536b,0xd0ea5b4b68753db4b19634feffe148121fe9fffdffc3fd3ffffffff0ff4fffee5de8ff10f0cb7396efb977dcbbfb977dc481577dc,0x6efb92d9ddf672ddf2a38f406d1473d74caf1476b2a3c08bcac8a3d8479e87665414e5623e6672d94b09612d945205a40c951c7c51cf4b19632c5206ca9038ac95207cba410963f9591414e564b67ca56472b25b3e5ecf9747088e4e2906120cb6,0xcb19632c51ecca647cf2ffdc47e9282902cc8e991cc4a9068d29920dca694d2a41c97483b2e694d1483c68a41f37fca9082cf48432829088c0a423371cd2d9f2829092e69094196cf94d70c0cb672d9c51cc23a58a426,0xa4276d1ff251ed13147d081e0f681e1be28fd62de9030847248e12290a0889090a492092103c107886f21bc88a42a22290ac824848584a42d2103c242e20f242f21bd21810de90c48893c503c1ed03c37a4328e90cdbd03c13125bc9892ded903c37c51cfa3a8,0xc7fbb6d128f409bb68f81ae2910d22220883da0882b228fda256240d893127d22293a10e2748584e9119044127892b0989376d22393a448bb71278a0883da0882b1224c74894561290f121f5db25225ddb48984ddb25226ddb489c4a088489e49e48a04958914498a452,0x492b1658a0882b25dab14a4a8e2a56a52522b2457951c512916258cb12521f23d297fee4b7228e811d4cb19632b44a3d196eda3e16a5ffb88fde5b8903a24c49ff96cf94ac26e1376c9eedcb67ca562459b9a45a2b25b3e5,0xddb26e132d9cb6729d2a03d96d94e951c320398a3a102951d8c6b2d628f2653ec51ee15dca57451f49f50edcb65711fc23fb43bd2a409b8903ecac69501ea45c9501ef2a03de5407bca80f79501ef2a03de5b880f65b880f6290712094a8e1a28e8658cb196290fe5,0xa4548cb725b91ffd05468246e682463fa09148bb7348bc8247b9a09196d94e96d94e9501ef29e48c129e48c329e94f4a7a50196e4b725470e8e50051d123aa960028ee2547860309640147ba81039502000a3ea910ee4b0b88fe42877e50dc,0x520842ea80a41d48272a387014745280ca03280a4409522a80cb725b803ffa0ead044dcd04480fe82252315cd231a089ee682263cafc5b91dd4a3c5f8ef114772317e7140cff19f587578d3e2fcb1,0x3a4669628eb23e90a23ffe031feedd8bddb96366919ece32a03dbbee777c7fd087c73dc7f6d1d237cb1e58ff62c7b165b3e5bbee77791c771de712502a9319f58757,0x634f8bf12121491127880c7fd088472795aec529ca53bb6d66e6ddcdab14a7ddb6b406b2680d591bfe56339624a470949479776cc4e627880d8bddb8ddb8d8bcb67cb77dceef,0x63d8bf9591238ddd36ee6d58a53e2d71bbbb1d2763991be9016fc59c48e392911498cb1212164a4238a8e031ec5ffcace3fffd8bc796cf96efb9ddf1472080da28e8ee9bbcb,0x6ef490177b6bbff2f8bc4623172b19147bc818f41d6818cac47d6cd037d4f40f41037d629091219451c8451d1ddffc7f2b22912629164ac40de9176279231206fbbff8fe564507595881bcf681beefd240ddfffff9591,0xe56206f3da06f2b0f15881bee3dc490a9219b5c74788875ee2487b9ff149117229226effb91b91b9fe8e451cac51d223abb8f11b8317b8c8a3dfba9dcba9147d8c43bb72b70370372b1484a90cee23918a3a4b91b91b9148957122d46e245e,0xdcd231dc8a1e58e91ba3e83b3b880c3b91fee2030ee680c3b967e04f5dd96681dfb3d9d99ddb676e717674fb32f96cbb3b796dececbb343c967acb1b3ff96ce5b3b96777dc593167b6,0xd9dcbbee2cb1b3d64c5df72edd9eb2c65b92d9fcbe8e111c011625d8508891120920c44a44a437900991c0a49194d29a534a69524b4ba4979734a68a4982229264831062254934459a49b2014938402927483139a5b3e5,0x82927ae6927c196cf94c498196ce5b38a39847106bbaec28689a26ff3c929cc82492541813024238b492312224188248412441e20121bc88a4a922292a8831092acc92b08412492b483c92b8805257900a4b020c4e641247b41240a4b1,0x63a4b204c49893126076c824813f6937cfdffa4e06c7effcc7ef31f813f7827e8a41c48251492c649426024943149686899264992661bd26e0266c0b634501ca4968fe68a0ce3031c18a4e149c4d8d58a4e3,0xd5b1927218ae324e5324e6315c0a4e7b2b18c93a0149d293a9b1ac8d1cc0b68e93ac13584c09fb03919e023c04073c073c6273782d80e0ca7a53c0478fde6cfd2e7e03e7e3d0ea7aa93be121ee43f1d9ad,0x381edcc767a184f80f03f01f3f1e3e0c0731f81039f813f781cf01cf6d927836039e039e31e039816c07040520ea41301492e6494464754928804c026ff04c098051ca249701fcc02833cc080e080a4f1836324f201,0x293cd27a36340d21927a9927b1a40527bc2ea9820a4f80b6340c0398149f203a4fa04d61302689bfe2640fe87acde09bfb86883133620c41927d99e86e293f1d86d86b2409c1307b2317d0d4,0xe598bc8a66a6417831cdc4dffb604fc63f1b039927e826])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_1 : List (List Nat) := maskRows q37W [1,0,2,4,3,5,11] [5247,13055,13183,6143,4991,3695,3647,3631,27711,2799,2751,2735,36671,5695,10943,7415,5119,5111,5047,7775,31167,4223,4191,4159,4127,11519,11647,2399,1023,991,7935,4479,3839,3583,1727,127]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_1 : LevelN true q37T 8 q37d8_1 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 504 9 (hExpand q37h8 11 12 2048 4096 [0x10789183f74c41882604931f8103826e58ca0ff105049a1ec07cd832e0c417a03c527f3b01b0b01b240ae1043d9025f4069960c4dd991e0441f80e7886c4662128e91e7e,0x48ff87522a947a12104c841dda45b9c41d916e45b90764430901e0073f1e238b79f062324fc40243790073678fda0393c80e40e780f1313988c159300706ccf599e023c7e03d9e7e,0x48cfc7a1d4f5528fc243dc87e3bb40f6e71e8613e03c0fc073c7c1381cfd708fba48880c5be24362331094808f048ff7a11c5290bb0825845920580901c8cbe84532c82f,0x914c8a6417b7c723893988c93f1181dbc889b6f076fd01b45be2de62731f9bc0ede4771bfee96f880b7c5bf048c16f7a37f14a44ec6f8b1bec902805bc3d93797d1be996df1,0x1276cdf1483c90a884930649531344da4a349526fd01f24e131e49e2604c09a24448d249249831049080f883c4024379114a4894a1b189cc80f8f680f814a531d29502699094acc94b089a03e4a5a80f9b1103c94ba0d88407c0a52f76c4501,0x294c28d887312624c4981db203e063fbfa4b9717ff4970e9309f9ff049c50fdfffd28338bffa50574a1cfcff87effffb4f37f69ce7b5ed,0x5ce7cbdffdb396ff37f9bfc1fe0fed9ffdb3f3fdffff482894c524924a374a649309e6933d26b4d01f21ed8687d501f3d37d299a50e79a51941dd3407d0d01f3d37e6f3,0x5e0f076cfb679c2779e9bf4de24661ff4a6e26febfa4f2a82604c3fe94e04c412457f0486f207d0fe8fffffff941f4a7225073b,0x8da3db89c3978ff46c25d7f312606bfc4dc7238e9491298b631294fc93254041067b41060c52a0c414a851483e90ac84932649546494892a8dfa08349c663c93ccc0981310924d24c988248410641e201,0x121bc832543212a2192a2908255041a546ab6212a39e4a909525b115052a5205c6c4254b052a6254d6c4205c312624c4981db2083047d2638fb8fa5141f71fda1db361fdac4e1b46d1384b1e8d87f,0x25f1fc525a8ffa4ca8ff5fd27a54023800a5011ff4a2b1d04af5fc023800a54e1f4a9e3f51fa8fe8171b0fe9541b0f5fc0238057f14aa2292d452a90a501,0x45b3614aa6d86a3514aa8d8502e36482a94a1249a4a4499a934126ba4ddaa1ee49dc93bd0fb5502e24fc49fc817128b251a412bd528f251faa05c4a42948902e552aaa556aa05c4aae956102e55b5502e3e9569f4ab6fe8825ca3cdfca39cfdbbdaf9db96fed9f,0x3e5f12333ff3fe093921fbffff3fe1fbfffffffff3fdffff8a42c23324ab89a26ffeee4ac4825927298f24f5302604d1,0x12224188248ec44ac6825883c4024379064ac84e9594d174accd88121e22959db20963da096052b4474ad209ac44aba624c49896c66c0a0964ad47645a792b5db9070295b0bc8a0295b68d882c16c825813346286286689,0x1286bb09b10c509730922673255dbb0938d693698e24b3509a18b8a42d312649591344de9344da4de41529398c7927b1ac26b09a24c4931362126b1105492789b093124c4e641527b4153614ae51d2b9d84c4989,0x2624c4d85b20a9b0c5210242e2124d192569fb31f926f9b02495b1344dfe098131f883f11a0394935122241882480486f20fda574b4fdf989cc09fb06294b5292a1fe22b14a8d54414425593255c212af192b710834014aeb64d88,0x14aec0a5774af0d88b23139814af31d2bd02624c09f8d9fb233f79c073c073c62731182780e0d99eb33d603c7e301cd679f8803907a1a03c3c80f12a4c243dc87ef22dc83f67a184f80f03f01f3f1e,0x13e0c4989040e7e040e937cd9fb03919fbf380e780e78c4e604f01c101484290bc849366495c6494a92b804c026ff04c09884928926c0480120c412402437900294ba087fc84a6802952129d220b22069084abe64ade4480a57b836,0x12020a57c0b622062730295f4074afc098930369d6f9d6fffffffe90592ba2494494b04974930e1224d249b12403c34a0e943e12251b41632403c3bd0920d83b6861e11484490c0849386495e0981,0x13774a4af89a26ff4154939cc7927b98121bc8d01b249c891120c412420aa20f100dd095fdb037460dd09600c4dd009ae806e806e88a52f74400425358a54a4a7688308733084ac064ae04310552575b24444440f257b8222422c8c4e641547b,0x5055189313708cd4feffe149d01fe9ff74d3feffe1fe9fe80da9fffffffbd1b5068f41a360ff4ff294f294bf4ff,0x2750ea5b43a96d2da7a22804d82de460f971062098124c7e040e09182de0fff9813378390de4034c1e2953697c1b0df06e25780821c1fba08a640374031c1312607,0xb6408e0e6c16f2307ba32e2948c18829604c0926408e0b6062908d218909274c92c0c929925844d137fa04749d263e127c188492a927624448310490811c83e088a530a22012129b452a6253c441a450d7c84ac264ae245f408e95dd023a2232027c257c,0x21444a42047313990239f1a04731262685d2e8a79742e97453cba3d068347a354bf4f6a8752da5b43a9f7016f069fdffc293a83fd2e8a7fdd14feffe1f,0x3d2e8a7fdd14fffffffc3fd2fd3fefd034ff0d12c152e8a2583a5d1444074f6d4bf4bf40d02905d2bfa495494d44976931297d269a4d9be811d0f78743ee811e8942128852fa51c40f37d02387,0x1408f4bf4bf40d1023df0e811eccf599e023de7e039e03b6301cc074b15679ec0e7e3c076c401c803a58b3cf013c3bccf733f1dda07b738f01d2c6116e07b7200e9634f3c287c502e7ec0e7ef3c7c01cfc6,0x92624fc07cfc0706e803eb2612c7020736780e471b40f6d48ada45b53d53f6627301cfc09e0383667accf011ef3f01ecf3d9f80e79f13c35799ee67e3bb40f6e71e7e87c5373f01cfd9e,0x13e22909121937a49e052588374a4b107ba01ba01883106c20d84140e087c013c93e416f406c927816fc18b7c5bec2de8445bd038379e6f06e82f06e8052c7dd0d812e29499d10202314a7a2884817b0b014ad1614ae40b10382579aa03f060792bec1113035ba3,0x296401b0836106e8c1ba3b0c7b0a0703da070b09eb0a07089b8e47178b80109645c87008a5920731398fc07cfd1ba2e46e46e98e037447ba2e71ee88f7445f188a5507647646a7f84043d6e8,0x97c69c69dd05f74037446e806e88f746d90365d11ffff74a46880e2964e2f14b289655b5d1f1fd036366c81b229095219c524fc5259451d5a4b28fffe81b1275c4f849f481b228e5524fc5281474a231f4117a06c3e3,0x281b22949dd102c46294f85109c5e2c8a5698a5734116c40d895eaa7fc427c257e0a22740d958fe81b0f8d03667c45036599366481139e3f01cf12d8c49894b2d6793e41241338549aa5559b44ed12776936e713a59722d,0x726dc8252cc12cc2487601cfc789d6521e3e0c7e313e6c125b03709fb0920f61cdd84c4989fff2092097a13c52abbb40928874905ac9b240c01243d9125f4269964b3,0x245326990cec31b093d84c0981fb093d84dffe47168cd188bb1a20a1b6c689a26f0398fc624d137ffff70cde62733d0dc52ac3b46d10f1b6b359205b,0x10983d918be86a65d8626f05b586cd0f259a1e90243d27e03a1f9ba1b180e6b3cfc07ba10fe2c98200e422027a551075510cbb1110222161f8eed03db9d7417d1115d32db59645b81edc8b2c0e7eba1118b603eb262e844706,0x124c49f813f03e7ee5472562451d35dd2bc46518bcad58b94e52976d1e6b5ca74b6cb6ca74a5dc47f9443c32d2e5de5f147008e22547251474d2c658cb147a52a43cbb72a03d9748b92f725b91fec5fe5b3e5,0x377dceefbb71eedcb67cb77f73490377cb67cb77dceef96ce5b38a380471042393323a535dc8e962689bfcfd98fc937cc0981311622393891120c41241f883f10090de445298ba209206294a050fe90e62845d86b108,0x943f67645a7e4ae96e41c0dd05e45014aff4445041662731fbf06e8f4b200989312624c0e7ec1])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_2 : List (List Nat) := maskRows q37W [3,2,0,5,1,4,13,14] [73535,36415,73791,44095,20543,24639,84799,85055,255,251,239,2207,2463,4543,3007,4791,1975,7103,55615,51839,51775,55871,52095,52031,13951,13919,13855,26975,74367,74303,61311,61247,6783,5247,2671,4975,2143]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_2 : LevelN true q37T 8 q37d8_2 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 570 18 (hExpand q37h8 11 12 2048 4096 [0x5f478cfa5067fca3cdfca39cf6bdae7396ffe5ca4717fe7fc12cdc3f7fffd2ce3cff87efffffffffcff7ff,0xff1fc52cf0ffa3c11ff72afebfa59fa80156003fe96805c7fd29c4741a3d7f008e003ffe96847fea3ffe9689b0ed0fa5a31684e1,0x368da270e5e3fd1b0975fc00ab00afe3a3b71d28a0fe5074b4cd87f2989c3db8da39d8963d1b0fe5f291c47f94994aabfa5a7acb7256f,0x452d40fe4904915fdbc86f207ffffffafede4dc26bfc7f7f17475efffa5aa79ff04b570fdfffd2adb8bfe96b1fe7fc3,0x1f7fffda79bfb4e73f6ef6be76e5bff96fcdffe0fffffb679feffffc51c493c52d7157e81292d793a5b04095761425a24a204a6904625b1,0x12ad2d9208c40c455a062893127eec27bb09284dd849426c441184ad14250311312502525b3274b688128a9c9125ca85046156823103125b52ad2db206226c44b5a812894b6e81292dc12812894b7281292dd128230e26d2ab493903125bb2f2685496f28d892d03115208c,0x50314a96fec5212e05d84395090254e4a5adbb083a5b48b653882dbe8451bcb951c511c52e0ca552954a4a5c29502525c3952e24ba5c597b92b7c488904904912916643790de4204a2740952d9f2b7a5c6b9a5c76f96cf95bc9,0x1b84cb672d9dc6fe34feffe14b941fe880da9fe80da85d3cba7f7ff0ff4ff406d42e9e5d101b53ffffffde8347a087fa7fdf,0x68d53daa5fa7f868752da1d4b69ff77d3ba28f41a0d1e85297e9e528752da5b43a9f291c69fdffc297343fd3fd01b53fbff87fa2036,0xd3ffffffff0ff4bf4fffe3a4118e6e3f9a3980ac181031c123978fe81289d0254b1b34b9d6719501cb7dcdbe58a38531092463fe4f1d03d25cf,0x31013c974103d37c76f8fe68a11234b67ca0dcc18f7592e8a5d243c52a385474d2dd696eb4b75a534bff72504c92451c99aeb1aeb1bf96cd2e9d9ca9750c098194d29a534a6952eacba5d69734a6eeb6696cf,0xca0a5d7b9a5d8065b3e535c3032d9cb677592eca5da43c642491474a45d622eb104a5ae212e09245d62103d10de437c51c2a392badfe4f75903d5d64bb775903d25dc6fbadb7c4889049049081e883c43790de45d627bac81eaeb681e9bd2eedd6d2ef37a07a,0x126eb12de4dd625beeb207a6f94e9501ccb6ca74a8e1901ec524b1fa54b371acb58a5ab94ae8a5b1952e244ae96cae25ca952e6dcb29501ca3949501cf2a039e54073ca80e79501cf2a039e5b880e65b880e65470d1492d14baa973e54bc1196297a254bd7196297be5,0x6e25f0952f8dc8ffe834b412f73412f1fd04ba5f2b9a5f3412fdcd04bcb6ca74b6ca74a80e794f25f594f25f694f4a7a53d280cb725b92a38748b802925d26fcb0014b3f2a5a70184b200a5b2952e280c92c2e0650dc84a8e1c0524b80a5d6,0xa5d09406501940650196e4b7007ff41a7a098b9a09801fd04c25f7b9a5f84131dcd04c47f4a171c87c4814b50f38f3ac3abd379632c7fff018e4681289d0254b1b34bf76719501cb7dc,0xede447222844c9cf71fd2fe4749ff2c796391a04a89362131409498025b3e56f8dc4c03722de80da3f90e9670481de71e758757a6f1fff01891c7422883bf273dc7f,0x5301451c85dede927ae86f2dbd01b37a0366f2dbde22de3176f6452dab7a5c640c4c6fa9e837c10405628e41bd24f452eba5dd6f406dfb7c7f40c51d03120804be513c97dd04037ff16f8b7a0626f41e0de8201bcf37a036d1cab7a0366f406cde80db6f406da062,0xc740c48200f682010311e40c48202e3dc4c2d71ee2617b9ff14c31722986501b7dc8dc8dcff472292062927d2c85c78a59d14479706296a5d1205c6452db5c4b8f165cadc0dc0dcadc47231493f14bb0977ae46e46e46e46e25f3b9a5f8b91,0x52fe474c051f4165dc4061dc8ff710187734061dcb3f3f3d7761559b0eb3b7eccecbb3a7d9979165d9db916f6765d9fdd6b3fe5b396cee59a036b8b2608b322cee2036b8b2c6cf593080dae204a,0x1b3c995be5b3f977d25cbe8f1dff69ca394769ce7edded7cedcb7ff2e26899ff4c44f3fe0988e1fbffff3fe1fbfffff07,0x3ffff3fdffff8fe68a62030f1f78b720d48d6280f1312203c8d7008e011eeb66e2689a3e031ffcdc73473015830288374c7d312831fc7,0x1fd3130b8ffa5378ff5fd313d4023800a6281ff47843feedda0d4ebf80376003ffffffffb43e81545a1386d1b44e1cbc7fa361,0x975fc01bb00afe3a4c71d1dd0fed0e531283b589c3db8da39d8963d1b0fe5f1344c298b47f37f5fd31754130261fccdc8454d5fc16e,0xe08ffff51fffafe6b0981aff1fc6399f89a298ae71422d341e3187c5078a62f7a6f1344d1eeb66e3e031fcdf1cc0560c0818e0c7f,0x17f4ab4e2fc7f7d3183fcff8263187efffe2fe8ec1ff69e6fed39cf6bdae7396ffe5bfe98c9e7fc3f7fffffff,0xff3fdffff3c07b3e080f3848b455059c8602cd6e05fe7403c2ccf59dd63d811ac0602301180ac1817d800bb06047ac19ecf83580c046b018f1b06c0040f606c099253a4a0,0x628e651cb1a114c4864c59181a432636320b334805e71a0084c1061147326494f14ba6976e2689bd31d9931e180b35811d518130268fe68a0b331eb06040c704d1cc7ac19e05b474c7a09ac063c6b0981,0x3d81b028e5925025ce474f04c7c98fe1226404c8325a75b9d6c03c34c84990e122644416725bfc03c3bd092dfe0d83b685bfc03c2dfcc92a0fc048e9c0ad8a39a407a64c431a9ab14c5e64c6a64c6e641e464c726b2,0x1053239932403640598091d51a28e68c92a2297512ee44d137a6493264a302604c05ffff980b30205e08147f3450791818e09a39816d1d325826b0981fee5220d2fd841be0e1f,0x106e2647303749a983e583f7581b0839b04c098188374c41e20c704df61303d8008137701b80d3fbff8532607fa7fdd342e9e5d2e9a7f7ff0ff4,0x374d3fee9a174f2e9ffffffef41a3d043fd2fd3fdaa7b54bf4ff3a96d0ea5b4f3659b6c68b6344d137ff604c9a6c0b3026,0x3f7291352f9bbe6c3e6b89920dd3303749beeb1bff883c4db6069dd14eefa3d068347a3542942946a8753b7a5b4cee9f70d70d4feffe14c9c1,0xff4ba69fffdffc3fd3fee9a7fffffe1fe9ff7e9fe18e92fa3cb99f130a62d79a0a3e758c3e35409af4de3ff9b,0x78e602b06040c70658cb1347347c063ffa4b38ffe6f8e994a3993298158302063a6548e0dd31e5cce98884c3bcd03b73ac6098fe11aef4de58cb1cdc7,0x1f018ffa39f47a4689a2668c98e0da63a68cd192559bbb9a2863c98ecc8211324981303126249894cbc49908b92997cc92acc4a6604cc2821093c4824c4132662274cc6689b8a0843da08405332474cca0991d4a658312d8c99989,0x4c4b633605042266731e4cd06053349814cd4605b208404c99b53371264cde4a5c1312624da65847504989312624d1474090f0d1344cd1bda31e4c78641569928d61358624c493139905592789b093124c4e641567b4157614ce11,0x3a671b0989312624c4d85b20abb08126730243e6649427e8a3a1407a64c471a9ab14c6263e98ae315c63e9ac814c9864c9c0d90168ea80bffff30179808102f040a28e84c9286297552e7c4d137a6593266b302604d1,0x7f34508c1818e09a39816d1d33a026b0981])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_3 : List (List Nat) := maskRows q37W [0,2,1,5,4,3,13,25] [2431,2415,8575,10367,2943,9343,4223,25983,26239,12159,9855,6271,22911,23167,4727,1919,1911,15743,8831,7551,7039,5307,5183,27199,41279,7839,7743,63039,56383,85567,45887,6047,6075,2223,2479,4511,2975,4287]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_3 : LevelN true q37T 8 q37d8_3 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 593 18 (hExpand q37h8 11 12 2048 4096 [0x13f1e3f017603d6002b01eb01e31eb01bc16d6004f1fa5e15e122040e431dd82dcd6e047700f094f4a7bc0bcd81760c0bb060478f83580c040d800813cd933b21ea02fb01eb01eb01eb01e,0x4c7ac0605b5801324a249be028e8922e1a002989cc98b8060690c8100c8100d21a0084c1060028e88c9288052eb25d0013009bd32d19336181302601fcc028464c080e09807302d8074cee09ac2604df71e26761b,0x1659183e6b2409c59a9e62f3179a99a998bcdf137f826fe20c4c892cdc4c99e018e6e26ffdb020460237603267904c0f7403c4188310620981b098081,0x1b0026c1e5de20bb2c20b2c810f8364815cc5f43532e50658836107cd83c4189b1309f314760311733c7326293474cff1fcd1bbbe264d000560c0818e9a0638374c7,0x3ef11f8ba6329dd7e758c1321c235de9bc7fffc063ff9ee3fa6828e91a226e3fe68e602b06040c7048e3b8ef3279d630f8d50293d37,0xc488904f1018fe83cf8e471b166ddceee6b297714da8d8bd8e8c8991248d8ed97f644889112532f137744c424ab8909704d101bb8d771be3fffdddc702b06040c7048ecf,0x30af0909e43ac16f811d9e407bc03c2cc8b3209c0ac078d6030176002fb0011eb0713c7c1ac063c056006c0d81b4d69c0475b60b4e31d60cc9914d603c9a100bb01eb044d7766b00102b262c009e,0x13f59f0af091066721d60b7c08ee01e1667accf7815800ac005f603c7c5800ac004477376edd84ecb2887e3648162e92fa469971bbfb845c209e2031ba62689ae90620fdd31,0x7fee989a268815800ac174c686a17749748d0b31716f3224a337c534283c7f35dd980ac18146e96fee6eddbb10586cb2887e3648140b8d3ee92fb8df71be3e0374c418dd20dd31,0x1ee96d74b98a474d16f1789aee89b8ddd1eee371c0ac181031c1278ee3bb512502a9316bac61f1aa0566536449bac4c494cc64c7018fa11a34564e1a39e3f59e79e02787,0x179a0a5e67582df023b3581348582dcd6e7ac09a45e9bd99eb3bac7bf02b01e3580c7bb0011eb036b071b0269202ec005e78f8b0011ac0659480560c0ac00dd360d64c269306d35b53d5b6c16d4d5b01b,0x27ac07ac1102cc7ac06b001027ac009e3f59e79f13c3579a0a6e67582df023b7a6f667aceeb1efc0ac07b02b0015800b3c7c0292c6e88a3a3bbc12c1ba41ba412c1788823170596140c60a063b0b01,0x1a9e448b0448e0c102f2249aa03f8a3a305258c52eba5dd07f883106c20a664b0a6700502f225204f225607ba7063fd862846ec28178f6817ae9d1d5836106c20dd38374f618f6140bc7b40bd613d6140bce67008a69478b801934ac4dc7,0x1fc1cd1cc0560c0a374c6e8b9b8eecba9b2b10fc6a7fdd25f1a71a77497dc8dcbad1f01ba63dd31ee98f74e0dd31ba41ba63dd3b640d374c5e29a5a2f14d2f1fffee9,0xfc7f40d2d9b20698a4b24b211474892062f1188c5e2c8dd441597522c40d353e131e8512444281a5325d4ff8a3a48a4b28a5d84bbd1ffd332c5338c5034a67489f099dd034c533e474d051f4159a0693e340d31fd0349f1a069cf88a06927b3,0x1e75e6d13b47582df023b32035bbac16e6b4a1e406a9a6181d9664d992789449a49e02b01e3580c0560bbac1771eb0011eb06b290f1f060230179b06c0d8127b9bb7585dab092839c9b0b5d95843f61,0x3648180c5f43532cccec34cd4296167709b84824a24e241b0e6ec26b09a361e3618ddd61e3618f61302607ec36002b09b68cd1b4d38d19a369a74ded8de9a78d771a2689a26f,0x6c06023584df71db8ced1b41606daec8c1f359205b2cd4f3179beeb1b449e6ffe268d8789bc16d6143d27eb3debbb103bec3ac16f811ddd25f444994cb359760b7,0x4d6edacbb343d367759128225102b02257ba5b1ac0602b05d2896564c5836d6002ba512db6b06b262e944c06b019b0102040f8163b941fffffffffff7fc5c5ffffff,0x22e3fcffafeff8fffffff5fdffff1dc7d28a0fa3c21fda1d351361fdac4e1b46d1384b1e8d87f2f9632c47,0x3fa6a119954b3afe9a8eaf4dc53520ff340edcebfbd371ffffffebfbd37e9bc521a11a59a8e8edc8bb0818ddcf1de64f341689a9a1a6a74168f4df,0xfe9aa1c86e4d52fcc826682d2190f4df4a66e8824816e4d522fcca109aa894d5732882d13561dc2d826adb720e74d5c5f4f4d5f46ce5bcde6f0783a6b07d358bce13bcf4dfa6f118dd91,0x6ee8a3c17ff3e44f917e6d1f25107a149b481cce85b0b50399ce5d3f72e28eb63a5df8bc779c79a0734d650d359a0737a6fe7cefccf941e9340e70d039bd37e6f3783c1d35a3e9ad5e70,0x19de7a6fd37fca3e9a7dffd35b3fffffffe9a85fffff83fffca694d3fe09ade1fbff3fe1fbff3fdff,0x1ff1f7f4ab6fe8f1dff69e6fed39cfdbbdaf9db96ffe5c4d133e3e9a8467fd5024c3eaffe3bcffac3abff8b8b8c1f,0x117c5f1acfabffff1278bcf79fe9ae27fb5319b57935cc3bdbd37e7e9ae9e7a6bb9fe5269aaa6527de8779e9bfcdf9bf369f9b4f37,0x3379bf37fe7c27ef4fde674ed9db339e65f4f9d1b396f4dfd35e39474d7afe51ffe6e73daf6b9ce5bff972932c5ff9e9afa7f04d7f0,0x7f7fffd3603cff87efffffffffcff7fffee46e45ff9fe14d821fdffa3fe5b8b96ffa6c279fe1f,0x3bf47ffe8f47fffffffff2dfcb0fefd1ff69e8ed3ff47fce7b5ce7b5ffd022bfa6c37f4d88ffb4f37f69ce,0x5ed7b5ce7f9632c5ff9fe14d8a1fdfa3fffa6c679fe1fdffa3fffffff87f7fe8ffe3ef1789526c94d94d9e6f3,0xbc103a3a074abff29a533fccd2cea9b2e1a6ccabd378a6cd1d316c67142393ac3abd3798986a9b386a9b3c5d3680d13688d613abd37e9bff8b8ee2d9ffff,0x7fc7fff9ff5fdff1ffffffffffffffffafeffffd4e95026c2da9d5f823b18a6a68259b8a6b2826b7409303ede4d730,0x535fde3ec2ca09b0609b161650faa04daa04dae8136ba04daa04deb79026d6e204dac1026cb149692a5e08d5365d7e09adef1526d29536a5e85c961a6d5ae9b5a17a28476f42e70eb0ac136bd609b62b0bdc3b60742d81d0,0x7409b0fffffffffd351c3d353c3d359c3ffbd0f921e18061ca03280c136643fef7f0fffd36cc2f7f0ffffffff,0x3be9a91ff4412fffe9aa1fff9bffc1fffffd36d3ffc7f9ff04dab0fdfff4d4afffffffcff87effcf,0x1f7fffcf94dba9b78629b7c5316c5fc4f94dc0334dc2351a8d13710ba6e31f73e5354ba59c3e5e69ae9d3604de0810dd021d5f4d84e9b19e3fce3cea9b5a1a6d9abd3799f2847a758757a6f5,0xc2757a6fd379a07699133e67b53d35dcf6b79bcc84d54f3799f29b92724ef327b233f8ce58cb1ef4cf99e828e7fef371713e5372cfd051cfac3abd37])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_4 : List (List Nat) := maskRows q37W [0,1,3,2,4,5,22] [2901023,783775,2683,3965,1135,1263,11711,15551,11515,11643,2399,991,28351,15679,20463,12271,12207,22751,106943,8031,7999,7967,3391,13759,14911,127,2233015,3263,3255,37311,2240823,11063,2236063,6335]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_4 : LevelN true q37T 8 q37d8_4 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 618 0 (hExpand q37h8 11 12 2048 4096 [0x8fbfa6b07f4d68e5bff96ffb1e6fec7f83fd63fbffe29b1c7df9ff54daf0fabffe3a6db79ff58757ffffff,0xe337c5c5c6b3eafe5bf96ffffffffffe3efe9ac5fd35abfec79bfb1fc2ff5b91b9114d903efcffaa6d887d5f,0x474db8f3feb0eae2e2e2e359f51d34f8fff941fffea3ffff29a530a6a1194d29abfa6e6aca694c29b9c7f34508f9abf8373047f,0x1ffffffafe6b8606bfbfe2e3b8947ffffffc7fff9ff5fdff1fffff71fffffff,0x1ffffafeffffd74ded5ffffff6d5fffffe2689aa9b2ebffa049a9bf04c09abfe9bdebfe9be0d142406063835ff,0x3ffff9f6be9be6bfd958d5fd37d36ae6b0981afc1649c1649c103a5740e9040789bf137eb685e85e87e0260134136642a9b9a1ff78dde8181875e0b24d37f55279553172c934dff79649a121bd0,0x40dc2a9a8d37342b0ac13805609c06b7a4aa70232703ac904e090bab50829c142dab0ef708d8b149731b122f1d25b474c5514d9a3a6e78ffd537bc566fa6feaa07b8e81ec7db9c7f6e76e69b8a20b528dcd54e6e,0x6d6eb6a7207b2dba8dd440f65b70fedde9c3d05afd5bbaa07b6ed03db70b70d45388553888a07b4e242dc9c4c6addd503db7681eeadd540f6458914ab443c6c51f21c7f8b905094e304271924a54e59356916d4e,0x2416df4228de5c48496e445327c478e4f1aa6f88ace04dff56f8edf11fc82484e344a0f522a42c9aab790de444491a8d45bd38d8c538e0d498d5bc98935593556fb33d667860378aacef57f40e951,0x53908fff0406167014e203fde598c848af5740e95f1fe080c380ffe70fe70e763f9c3ffd740e95f1fe17b80d46ba074af8ffee81d2af5,0x3bd5ebfbd5ea3effd99eb33cff32ab39d7f40e957a6f54e223d79acc642473afe81d2af4dea351ae7635c4e7a8d2a35fde9bf4de20c417,0x107714d8e3ffb8cc1b0cebfa700aba046dc7fd3890ffa71b9c50924ebf8a0461d0230b679bcdea8119eb8fffffd4760fa7221fea80fc7fab61,0x1ebfb803803803800a0461d3918b679bcdeaf58fe29b207ff7199573afe9c06a29c247fd3898ffa71c9c5092cebf8fffffd4760fa7241f,0xf53fc7fab61ebfc4c4987f99b98cc6bfa702aceff31fe64f31283e505393d7f9dfe63fffffffffa7251aff3fc7,0x4ec6d1edc4e1cbc7fa3612ebf99a326f39bcda24a19396129c64c526d0ff3687ea75eb6f5b53a65dfa5fa4cb898934c79e64dd669a6f5aa6f9bda703aceff3c7,0x67929c7499a0f5adeeb3bfcf1e63d46a334e44334e4835bd3acffadface2689853670ffd7f4ded51409226fc130261febf8a70b1ff4e2868a1263031c11,0x3fd47ffffffea36d7fff14e4c3e9ca07fb26c3fa72d6c39ac2606a9bdabfff8d47fea2757fff013009853678fff01,0x1bc6ef40c0c07fd3860ffa715bc0283daf400dc07ffffff907d3948ff06c3f85b0f0bdc2d3adf3adfffffffd21aa4bc4bc2994203c24,0x29bb13784900f0c78489c7907b4900f0c603044e22144e6300f089a2614da03fee605c5c666e75fd382547f7408db8a70d1ff4e2d38a1279d7f1fffff,0x7ffea3a04616cf379bd5ea2c1f4e543fd513a8ff544ee3d7fb86b861fe77f9d7f0d5e9b8b8ffceff3afef4dc53970ffa72f1f,0x7ffffffebfbd371687da1bef4dc4e1386d1386d1b468289e686a03406808fffa04612e97e97e95a562689853688fff41be6efd7,0x7d382d47fd3870ffa717bf141ef7ebf8fffffd47be3e9cac7faa2761fea89e07aff42e88119fcba7a730a7a73172c7f72e8d52fd3daa1d4,0x6da5b4387ee0370171de77f9d537d07eae811a9fba04671de77f9d43d5d02353f7408ce2e2e2e2f41de83d43d5efd3f7bef5a7ee1a2732a2046a2733,0x689cd2858f42e97e97e81a5521b24bd4bc4994683d2fa6ed4de37ea89b43a26fad07a5f4e3e83defd43d68341a0d06a1ea3efe9419fd1d83fed3cdfda739ed7b5ce72dffcb,0x658cb114d3e3efcffaa04d87d5fff1d352bcffac3abff8b8b8b8be2f8d67d5ffff8a437234b4b1d1e3117610f1bba23c7278d539cc5670273a,0x356f8ede3f14e763e9cf048248248ae42c9aaede4379114e76e3e954850fe90e49421b129cf48295388b564d5b539bcb228df420b8892351a8b7a73e18a73f1a931ab793126ab26aadf178dd91,0x28ebe377451de474bc71c78ffd53a24566fa745aa07c8e81f07db9c7f6e76e69b8a20d528dcd54e6e4e8d6edd6d53a39da07c2dba8dd440f85b70fedde8357aeddd740f8dda07c6e16e1a8d4503e2748,0x22dc9d246addd503e37681f2add540f91344c29a7c7ff7199b9d7f4ded57a6e3fe8ee87fd29c4d05273afef4dc7ffffea3fffb43e9c945a1,0x1cec6d1edc4e1cbc7fa227912ebfbd37e9b8e9a807d39a8fa7401ff4e94d0fd47ea3fa74d6c3fa04f6d2c6588ffa74e194aa52aafe9d3eb2dc,0x650014ea03fc7416d1afe0173001ffffffebf805cc02bfc49e331e7a751253a9129d4e69d50a935e12d4de6d553aaded3ab5677f9e9d5c74eb13d3ac929d689416d3416c494,0x24a27a24a129d6eb7baceff3d3ae0f34eba3cda1e6d0f51a8cd3af0cd3af8ff5ef27609a761af3409f34ec534ec73409f53af5b7ada9d32efd2fd265d6fd6690e125fa5e44ca49a8074ec89d953a927664ea956c9d9d3b436,0x35409e9da53b5204f4ed6d876c9db13b6b6416c9dbaa9dbd3b855027a7714ee4813d3ae0a75d1a8d45027b614ee6d86a9dd13bad5027a7764eee813ea9de2a813c7989414ef23e507fd35122661386d1b44e12c7a361fcbe526588ff3,0x932cebfa77aaceff314ef63fcc9e75fe77f98fffffff5fe7fd7f1e63e9cd87d3a08ffa74a44cc3f51fa8ff7db0fece5,0xc6588ffa77c19954b3afe9df6b3bfcc53bf0ff38f3aff3bfcc7ffffffae9dfebf3febfa43949809795329cc79b5fd5b49b6ab3f98f3,0xb5fd64eacfdafea351662c6c2d7fffecfc7a0fa7371f4e843ffe9d2d13d8ff7d1428fd47ea3a0452e58cb11ff4f0037caa5bf5f,0x74f035969800a7821fefc505bdfafe014c007ffffffaff7e9dfad3adc8dc8b8ef3bfcea9e0c3f57408b4fdd022d1022d0b7f2de83a78479dfe75,0x10f57408b4fdd022d13c2d3fd3c338b8b8b8bd077a0ee58ee58f50f57bf4fdefd1aa7b54bef5a7ee1a1d4b68752d1f])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_5 : List (List Nat) := maskRows q37W [0,1,2,3,4,5,19,29] [12575,214079,36703,247,253,2159,2415,4479,4471,2935,4223,4703,1887,35903,20031,86335,64575,19631,19503,74927,105535,45119,2223,2479,22967,23223,4767,1951,4927,54847,214335,63807,21535,14050107]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_5 : LevelN true q37T 8 q37d8_5 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 647 1 (hExpand q37h8 11 12 2048 4096 [0xa43a4982979932a507a5f4f0e9e22fd5b076d54f134d022d1b0eda97db20b7bf50f54f154d3c5d068341a0d0b1a16350f5bf4efd6984771f4f183e9e347f687bed87f6b1386d,0x46d1387a22679632c47f9dfe75fc357a6e341fe77f9d7f7a6e3ffffffd7f7a6fd371dc7d39c0fa7431ff408a899c7f,0x53a6227c1fd98fd47eb2c6588ffa78e17b92bccaa59d7f4f1f514f203fbdcde7142513afe3ffffffbcde6f5408af5ffca93ca279544d4fe31,0x8c44a93a70cd3be0d6030a8d13c00ba78e1f74c45178a79679bcde09e5dea9e61ff94d29a6696754f330d3cd55e9bce284a6758757a6f584eaf4dfa6e3ba26b1fff,0xffffffffbfe2e2fffffff8ff3febfbfe3ffffffd7f7fffea757eda9d5d026d7d39cd7,0xe9d12bffe9d5513ed7f3ea286afe9e0d144d7fb2b1aba6a3afffffffffff2c658d7fd3ccd652a94aa5b92dcaa7a1aff76a283e341717341715ffff,0x1d05c5cd05c56d94e85b53abf05927059270aa7a3ac13d242f42f43ffea8f0d649a73aaa5a759269d16a9b9937b5642a4e9e9d5913f553bd5e4efb22287ac2e27810a28aa8609e3e175650194061d5373413cd42f154b7a1725869e96ba7a6,0x30bcb24d0955e85ce1d615827a7ac13d45617b80b8ba70a188b70ff34ed63cf1a8d477a0efe552be2e2e3580ee2f379bf54f56fd77fc7fdf171,0x17171dd3d60ee9eb45feed27ae4f5e314e76296a2237693a8275744fe29dee69df86b01854689e0a88a2c68e9e41eed27b0bb4e988a3fceed73aa7a1869e96af4dc7de6f37827b17aa7b27fe7142573ac3,0xd5e9bd613abd37e9b8fe87f47ff4d4a3e9cf07ffd3ac22801ffea3ffa78445183ffe9ecc7ff4d483fffffffc7fff,0x35fd3d354023804741f3d7f008e015fc0238057f9edc46dd14148d4494eb44c5ac5b8624227a12062dc9ed2c749d8e646fa28dbf16738f38f2c658eb24e3a0769a0769fc7,0x5e29ed45c6231d03b71eb0eaf4dc771f4e7c3e9d207408a89c87ffd3af22821fd98fd47eb1fdd022ee3fe9e486655cebfa7a7aba045dc53d60ff3,0xc50964ebf8a045179bcdea8115eb8fe9ee47febf8a7ba144e0e00e00e00e00281145e6f37abd4771f4e7e3e9d247ffd3afa2831fd88a207ea3f5b91b911,0x3fe9e4c66557275fd3d45453d68ff38a12d9d7f1fffebfc48498a44532ac6c52048b12294dde3bcc9e682e53df434f7e82e5e9bffe4373f3c8267a0b98643f4,0x77fc816e17e65084f804a7c19944172742d85a41ce5d3f72de6f3783c1d3e13e9f0de709de7a6fd378d8b1498f118d88ffe7c89f22fcda3e53e314d07d149a7c76b40c8742d,0x185a8190e72e89f228da9ba7c92f8e931a3a61f74d6d1d3cb3ce3cd03236869f290323d37f3e77e79f283ea7a064868191fa6ff379bc13e5ba7cc83a7cd7d3e73ce13bcf4dfa6f13126,0x5e7bcf4f9f3fda98cda9f793e843bdbd37e7bcffca4d3e04ca4fbd0ef3d37f9bf37e6d3f369e6f379bf37fe7fbd3799d3b676cce7,0x4ba7ee5bd37f4de6e51f4fa2d9ff29bffcdce7edded7cedcb7f6cff97c4c499ff9ff04fa50fdffff9e9f4e7f0fdff,0x1fffffff9fefffffa6e87f4f78fe9f11fff9bfcdf81cffffc4d133ffa79779ff040930fdffff9ff0f,0xefffffc1ffffe7fbfffe90ed26425e74cace9ba13c8bcd3ea27d59da75b9d6bd37d3eb27d779a7d8425d3b7f7a6fcde76feed9f6cf6fef4dedf,0xefd5f85afe9ef5fd3e2bfff37f9bffff540930fac4d133ffa79879feffd61583f07faceb37e8ffff3fdffff,0xfffffdc06e02ffcff0a7d90fefd1ff2dc5cb7ffe7f87f7fe8ffd1e8fffffffffe5bf961fdf,0x3f47da7a3b4fffe73dae73daffe8119ff4fb4d9ff4fb6d9ff69e6fed39cfdbbdaf9dbfdc35c33ff3fc29f703fbff47ff,0x33fc3fbf47ffffffff0fefd1ffe8fe81253f0204944dd5f826238a7be824e48a290826b7409b03ede4fa104fa578fb0b2827d9827dc85943ea8126a8126ba049ae8126a8127ade,0x5024d40c8126b040931324c98a5e834135bd7d3ccd6f193ee993efde8181875e17a284bef400dc3ac2b04fc35827e2ac2f70fd1364340930fffffffffd37b43d3dfc3d3e543f,0xfde87c90f0c030c04c02687fa79a85efe1fffdefe1ffffffff8fbc37827cb79bcdce86f581dc3dffb33d667a77b,0xcea81261f5827e41e1bd379dee7587d5024c0783d37ac39d6f4c783d37ffa7efc069017ce739fce7fff4fcafffffc1ff,0xfd5ffd3e63ff9cffe73ff667accf4ffaa04987d5ff9ff540930fabff59f57fffc7dfd3e13fa7cd72dffcb7fd8f37,0x3ec7fe08a4dffaa03f883105ffff1f4f2433fea9f861f57ff1de7fd61d5fffffff1717183e359f57f2dfcb7f,0x3ffffffffe3efe9f0dfd3e73fec79bfb1ff0a2947fea7fc7f7c7d3c98cffaa7e287d5f1d3f1bcffac3ab8b8b8c1f,0x11acfab5f29435d92d886293730ca337693f33529d25b25b29cc2d9fe5ca90f0d2991d4ccd2cdaf4fccd7ca812e4d3f3cacfe64c66d7f2c9cacfdafe724ef33,0xfa7e8635fffb3fbb8a46ecbbbca35f373e44f919bb5e51a28d68268e92d92d4134730b67f97147991d2f4ddd38f36bff41349fa64d3f5209a67f33e79b5ffa09a,0x32682699fb5fce49de67e9fad8d7ffecfe3f8cc7fe63feed7f5fef559f8cc7fe63ff36bfafecfdaff,0xff8ff51fff6bfff1386d1b44e1cbc7f63612dafffd9fbf8bfa6bc7f40bafe9fb1afffff739ed7b5ce665ec,0xfbb1b30b8feffa79b76b4fdad7c13f743f67effa7ef76bf87ecfdaffdf83fb3f7635fffb3f487a932d2f52657a26e94f3946b6cd7a071,0x2d83b640e2cfe89fc13f8d1afd0388740e2cfdafe81a5e67e8a618d7ffecfdad3f335dd8d7ffe9fb5ad3f9366b4076d7fec4532d7f29a534cd2cdaf,0x1953f9c9a7f4959fce3ce26e32c9cacfe669954e49de67e9fd592a7f6934fef2b3f4ff0cff])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_6 : List (List Nat) := maskRows q37W [1,0,3,5,4,2,9] [7024815,1011503,788535,2527,1135,1263,2143,8255,5983,3167,23103,19007,2423,1015,7903,10591,4447,3807,7151,5615,5551,11255,32575,4087,4031,4023,3583,9535,31679,32063,127,37695]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_6 : LevelN true q37T 8 q37d8_6 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 667 4 (hExpand q37h8 11 12 2048 4096 [0x190e9502a496ca74a7d409721f72ba42b8fa9fa643edeac95bc9fba43ea05192ca43ed8f453521f643ed958d27ca8152540a97902a72de40a92203540a92c881524b8815259102a4a649992a5eb35e34b78c9fccfb29f643ec86964bd1ef487de4,0x7b9c9dee4ec7ded3fcc9ffdb21d25b21d2681524fffffffffd3f3c9e81024f4fd52424bd27c24fe126145372064e1756534a6bdfc89fd24ff,0xffdefe4fffffffef49fecf9b1b31d88a619cffff67ffcff669fa19f7519e9fad9e2c163b3ff0b3eb7237233,0x3fb13fab3fef27f993bdcff4ff5367f7a4ef33f9fecfdaf94d764a9708d2a6be34a64ffad7949740772a03b95864ffd2a7ff64a90f8d29932c4a694cd7caa0025d400cac34ac,0x6ed13127364cb67cac26e30a8d954b67cac5005735006c9540259ea016562806302a01d9d9cac2b7501056ffffe62b7cc56fa8096c095be095b1487e689932c9526d2315193ee993f99f4ca000c7d32051,0x27d04ca028150166bb51eed1a2a0310671906744ae324e5315d1501a0c704ca038ab501e62a50206a993e915541502255a81204c812d4001ac2a04cca0501d40ad958c6502c0a8175030d8d6456fc87a43d25e92f4880ee4d01dc854a06940db693f01,0x52201804c996af18aaf489fd243280193ff30325e01ef4802a071067c8833c050201927a9902000a81d90fee4d40f5ed40fc97a064e057a054a082450437b50452193f3a8019350472282493504b0baa6082a0982da484522293c532f47f,0xb5f1508ea1209d2e145424a085501913ca071042b23b224c49ca5d84e5095094d7a08524f12c262c8a84b274fa71d42613a8418a0853da0856284d8ea13984dd853274b84494410aa13c93ca1409628512542945429a8546cc410a4a03b3c80ec9,0x584a8558a85666d9042b08b13ca64148a446b1484ac77610f112062e41426ec22c424a1071eb48b50469c416df4228de5c522310933888a65b4cc11fd02513a04a411aa03627940ea08d6f8edf121418c541c904916213621082348,0x9e21bc86f210252863276c81290469ed046b7a8648ea195bd02512812896f25b204a6c4b7b6411adf1488e689933135fa86e6a662a9b5e82e940749a81e333f6bbb1af9c79c4c9590d150c682ea4d05d33f6b50ded6a1c1a,0x3e80edb35ffb1af998665433927799fa871620ba50e526a1ccccfd43a33fe69af8a943ccca943d287b992a1f26a10496be69af8919929d753a922669de407734077799350fb350fcc8a448278a663995736b,0x1d05da80fbda81f4176cbfb26a0b098a83a993a56527454882eef64b2fec9a87f2466542a20277a7798a2067a882620bb51077b51084b1442dfd44333bfb23fbfb4e2ed3e9ba9fe7fc140843f7f,0xffa8897baefffa83b79ea12e7f0fdffff69e6fed39cf6bdae73e5effed9cb7e6fffffff3fdffff1f685a17,0x47d4488fa0671fda1d35122661fda1386d1b44e12c7a361fcbe3f8ffa7de99573afea082b3bfcc54168ff38a0959d7f9dfe63ffa8781ff,0x7ffebfcffaff148920c414cc8cffe60954d9fa80267fa0bc502326a084167f38f366a1359f140c60a56805031c543220bc934178cd44bb3ffcb616cf2d9a898,0x2d99ffffa88164dc119b950ce49de66a0099a89967a0bc51355407f2424513706c0d665532a9c67167ea2827a8a164dd443a2a92a5145372a5146a291b4ef4ef4522547d332ccab9b13fab0a9401b3,0xfe826d4095ed411209b9a82e8ea0f26c8a84e4116c41171ba914ad2822eea45432a09bbda09b628719ea2099372a19b950cef4ef1527e85006cbca2958a29af209b514f53fef06f28a80b641375b348964d99e449b78aacef35f6656c9a03bb3d455a03b93,0x280eecd01db101859b2f127af13f95bc9a03b279101dc84a8ac61280c19789bc557a4407725e2b6f28ad934077798a266f6a295856e749a03b24e24ad3b93407649cc515c4a030515ec6bd926ce44077236635fea2c1a,0x7bb1afffd458b5a8b26b2b5ad8d7d9a44c359993334cd6736beccad93407766cfe71e713712b64cad67f334caa724ef33f514cc2b73b9340766399fa8b367fdc,0x1489a0920a24e983726d7dc502726a08c166a09d9fffa7ff6732633241443a0928a96e4992cfd436b3d42ab3e60ccaa724ef33f513ccff50fccb8a2d24d45a82ccb66a2d985b32f,0xb34ffec2d9ffa03b67b5fffa8b76bbb1afffd45c35a8b96b4076d7fb2e244e35c3224f99ae4dafb8a0524d412199fa82a64e3ce26443c68a2a6b927719a86b67ccd3,0x12a9c93bccfd44fb2e28ba9351766665ecd45e30b66d99f1489e624c999ca8c546d3fb1f4ca010c7d2b7315aa020da0513e82604d768989262542792641a056925693a8573285b320d02542f824c413287227510662b7,0x3e54a220d53288d2aa82a268ab514e09892b4c569264096a010c4a8b4328ba04add45eda095b83a8beb26c6517e0a8c05182d8d652280834856f21321e92f497a440772680ee42b7ce93f0148a0624c99a2f18aaf489fde43280593,0x7fcc0c978901bd212a14099105892a160ca170c82c4950c12127f49a873bda88492f40ca22af40a944748a26ef6a2a24327fb500b26a2d64517726a30a0d8c10546185b490b4eb7ceb7fffffff488293512f6265c,0x304ddc9e761228bd4ff72403c3506ca0f612284541632403c3bd09208ab03a2ae861e1148a2624c99a6662a9b3f500ccffff41aca0564d4129a64c66cd428b3ffc950b2650ba642604a86141ad264b3,0x7d442b3fd462326e65117372a511f3927799fffa80666a2b99fea315b33f41aca2fac9158c9091461411599acae189353f67e1502c1fd9fff4fd9a8526787f,0xb3fa14a794a28c667f4fd9fd1947a0d1e82cffffe8cfe8750ea5b43a96d2d674456b7cccef837c1bea21effa8c7628bcbfa8c867e5df06f83148a46,0x24993355f3155f627f8619403b3fd026281731fca098d7c98df612a14c9620792542d1942f1903c92a189026127f12c50e97f510ccbf43288cbf42a51217cfebe8130c9ff1403b09515ec51664a04c518081311591827f28c30a2b43204c616c698d30ba7a8c9,0xd3d04351e8341a3b0b67f9743a96d2da1cca32e03701a7ecfc2a0603fb3e8ca33a7ecd42a33c3fb3e8ca33ffa7ecfa328cf,0x3fffffff46519d146533a28cba28cca22a9a7b665fa3281a0522124d54bda997689bbd3cf518a3153fe31026229f0e8a850265141ba83ea3142322a240f2c40f281303a04c65fa3281a0198161fcb2c512833b36795b25f,0xb0aafe64546c40ee888103ba2a72b6465f2abf92cbef57adfd97e77e77d967233fd15834cbe80eda634c2b4eed92dce617b2fb285955fb2bf6f7edcd7ec99df67f7e2914d22b91a5be3266f314,0x3761422ec20a1aee4cdf1344df761b519a827146718f28cf3379ac2622c44b8112224188bb09bb08413841e21bc86f222a341db103151a22d88731422ec35884144138a348ec8b4f28d3b720e6f51a85e451bd46ad1b105989,0xe641387b4138dea35a3a8d76f312624c49896f6c8271be2689853698ffb43ed0bccdcebfa8daaceff31ff40ce3fea36e7141a33aff3bfcc7ffd46e0ffd47,0x3ffed0fa7251684e1b46d13872f1fe8d84baff3febfc4d133b4e2ed3ffe9e7de7a7fd9fc146ec3f7fff51bcf75dfff9ff0,0x1fdffff69e6fed39cfdbbdaf9db96ffe5bf37ff83ffffcff7fffe28f48c4991d44cc5536bf4fccd7f95bc9a808333,0x1f99319b5dd8d79250d7618a136215b264b3f6bf50ded4dcc3372a19c93bccfd44bb1ad3f33595ad7fb1af2b73b92d9145edb98e665ecf518ac456ac2d9fdc,0x26b86a7ecd3ff33c2a3843fb3fa336985b1a6174fd9f87f67467d104353fd47133fa7ecfe8ca3d068f4167ffff96cf,0x96cfe8cfa1d4b68752d674])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_7 : List (List Nat) := maskRows q37W [1,0,3,5,2,7,4,18,40] [129631,463,191,4767,5855,9431,3799,14047,98399,429151,127071,70175,319,4895,8527,12623,3927,31567,4639,16959,20543,8767,11327,5695,18495,55359,8255,24127,19519,23615,35391,12351,85055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_7 : LevelN true q37T 8 q37d8_7 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 698 3 (hExpand q37h8 11 12 2048 4096 [0x167d0a5147253ca51e8341a3b28ca1d4b696d0e65192932d869fb34ffecf0a8e50fece8cfa7ecfc3fb3fa33fe9fb3fa33ff,0xffffed28e66914e35f299466ca970cd3cd2cf964fe567fed69f99affffffffe534a699a59caa39e4d4744acfe6b3039cb272b3f9c93bcc,0x3fa8e967fca74a812e5b653a53ea05494ae328ce952e218ae9535f9ab2d4ca374ca000ad96c8ca386551ca6b295025a7e795025ca812e54097ca812f95025f299025cb71025cb71025ca9150d299335ca9b50d2993efca7d32800328e73eca651d52a8eb,0x9aed47bb468a0d23586e76131566b0a8ecb9a8edb09ae1ac325b29d25b29d2a04be43d21e92f497a4d47749a8ef93ffe540806519f2a5c532040bd0328da953bd5e819400a80892060ca19212a45534a64cd978d2de,0x32665003228e89334b25e01ef4802834e4ee7277b9351e17b51e327fca250d151f52c6c430f3eebc7bae4ba6c0124778f58757a6f29b96793b5126c4262d72c9cac8df,0x2a3eefc59c7f9c56604e2033279939ee3fa8fc67a0f040c76151ac54971ac2818d85b3fcb9bd844a866ec5004c417b5921242c358a459b0c6c299c19ffcec255367a80267a0bd51d926a3c2c2c,0xff38f367e82f64d05eb34fd0cffffffe724ef33f9bdc521d37b8a43e772772719c59fcf64ef4ef33ee5d48a8d7b8971e37526e5437066e54a00d44bdcade0de0dc,0xd6e245a8dc8a6719955c9b32a5006c51d2cb8a3b6f6a3c6e4d47a4751f9364505932e5eee327b277a7799799799d9a2bab340eef5decd875b9c5df651997cb7ecafdbdfb7b3bf65668945966cece4bec,0x196ff6772465f2abf937f65f9df9df66d31a67df67f7ec5f2962948d88d7cdcf913e466ed7d8a51a28d7e81b4e92d92d40da730b6291163667e5f62c526d474c6938f36b,0x7fd036b693522481b59fcf3e79ed7d8ad7e81b64d036b3ff6bf9c93bccfd489b1afffd9fc7f1ff98b8ffcdafebfdeab3f,0x8cc7fe63ff36bfafecfdafffc5ac7ff663fed7ff8b5e270da3689c3978fec6c25b5fffb3f7f,0x14de6fe2fe8175fd48a35ffffee73daf6b9cc2d9fe5c7f7d3793fb5fc148ac3f67effa91676b522ed7c3f67ed7feffb3,0x1ff766d7ffecfd22da4db4bdc99ca69bd13d04dafed3adceb59fcd48c29199b5fdbfb3f6bfb7f67ed98d7fff6fe80d4fa814515018fa56c87dcae90ae,0x13ea2bd90fb7ab256f291590fa81524b292c7c87d92ca4f406a814501aa051bc8147406b79028c880d5028a03591028c87f2051406b2205189926e452f79af18aaf487d31f4ca39cfb218192f47bd21f548d1f643ec87f7267dbda91b93b1f7b523927d8f,0x643ec9fa29e9340a327ffffffffea0224f408127a91292125e93e127f090320648009804d7bf93fd47449ff7bf93523b27ffffde,0xc9ff7a4fff6bbb1affb15aff522ed762b5fffb1af8fddd38f38a9218e970eee413aa46a4d48ea09d67f33e79b5e82764d04eb3f9e7ccf3e6724ef33f,0x15244c413b27e82759ffffb536a7fea48e7a9249fb5f3e49fb3ff6b50ded68155aff16bfffffe3fcffbca46e4ef6cfe7fa91f,0xcef49de67f3fd9fcd9fffcd8ece7fffb3ffe6c9fecd44bb3eea33d489b3c582c767ff8515fb3fa9ff1fe7fb3,0x1fd474b2f291c93bdcff5241366a4899f7a4ef33f9b27fb3bccf6b2b5affff39aff3b6b91afeccf599e9dee72205193fd492c9fb3f9de,0x3ce440a327fffa92667f3939c97a7c93e467f798d7b3ffff3bedfffffffd22e24df47288eaa09bd9351c2450109f9e480786a49d4944244081c900f0,0x3de8490baa1db430f00fd9204eb2409d64813bb203204eb2409dd919027590502706c90275c409d757b8643d7712f81ae1ae1bd405194751acac6b20a929b2ff0347031a284c4d64152541b2b1a2d8293a02993a2a4acc81a80c6b2,0x1b183a92cb203292d0d429f700d5b20a92e0d958c63e8540b04fa6525e140aea4a4274a815c36d91d65e148120a9300a5cd05498853628350d41526413e82a4cc2a39413e85494a04e0fd92057b240af64815fb2032057b240afd958502bd90502b86c902bca0a1ec,0xca97c4194194194150172a8eb06cb0a929b2b1ac80d1c0d618a132b0d958c1d49a5958503501ac3656307526b65d8c1d49b5943ea72042d49bb6a9c8108e82042aa042aa042ae810aba042aa042eb79021540c810ab040850476376949c5da527304c471,0xff04dab5d3d0c2f5daef400dc2bf05274814a07dbc5740aebc7d8594149dc149e42caaa4f6bf0527579b9099de801b875527d0527f582940aa941829425286dab0bdc2ba927afffff9d53abe757,0xedabfffffc7faffa944affa9458fe827a3a09eaa93daffe814aadda0d7d04f376827abffffff95d5f528d5fecac6afea51db57413cdda09ea9d5,0xff9d5fd4a436afea525b5740855fff2bbafe7d6d5fd4a536aff65635752515ffffffffffe3fd536b57f8fe827e3a09faffa94b,0x356ed07de827dbb413f5fd4a657ffd4a6b6aa09f6ed04fd4e40a5c102954e8259bbb4a53a09392ed294fafc149d2042815d794a8414a8de2ba165052a5052a70b287d5029550295740a55d0295502975bc814aa0640a55820528ff0,0xd785ebb5de801b86a4eabea52eb79b906c5e801b8758560a552b052ab585ee127e7203540d080d4e91034203540d080d50345e40d1a035bc81a24406a81a101ac881a243f9034203591034487d329563295790fb1344d78d76af486e4cd61,0xc8577c87dbd592b794ac485772594963e43ec96579bbbc577fc857487f7277b93b1f7b52b327fd8ed02058effffffff3ac779d63bfff8fffe7d8a80c,0x313ea91a8a95a8a4e58a5c48a95bb1f1ec7b77e577ffff63dbbb1e7d52b8dda95d3eb7295e6eab729516ead8f52beddb6b1e5779f6c7a9603ea961b1fd93729626e52c763ec83f648162c902c592058ec80c8162c902c7647f2058b20a0580d92058b2,0x270502c04eb88162e46e46e46e01ae46e1fd64152541b2b1ae29640a4e80a5cdb8a5940cdd818fe6e42687f5958d64152cd65fe0640d4063facac60ea59ec80ca5a0350a9530356cac60ea5a6c8fe2b82a5882571fca5a8281414b304eb8814028142c8e0a409,0x1b8a5ac2993ae296cb2f0a93c03543503296d09f4fe2b82571fc7d0a96640b01fb240a1648142c90287640640a1648143b23f9028590502806c90285c8dc8dc8dc035c8dc3facac60ea4d2c80cdd818fe6e426a7f596152cd656359019035018feb2b183a96eb2,0x1c2a5bc3656343ea8166a8166a7203540b27d6d53902c9d040b35d02cd740b35406a8166b22059a81902cd6081662689a07d329703297181f615e12194071a43ec0d61867dcae3ea972815d0af090faa570fb21f6006e19f502b57,0xf0b2858f81f61655cfb03ed7858fac14b9d61270af7abfffffffe757ceaffff1febfde2aef554ba57fd4bade40d5deaa93eaff79b906bdea95d5,0xffa976bc81abbd5cfb5ffffffd02b56f7f5ecac6afea5ddb57ce40adc102b54e826bf2a52f104fa454a5e605737297a829516e2ba07d40b35f859414bdc14be42ca1f540ad540ad5d02b5740ad5,0x502b75bc815aa0640ad5820568ff0af0bc54a03caaf291b801b86a4feba94c85e6e52ba8362f20d8801b867dafe7d8297dac14bf5617b854eaff9d5fd4bfb6afea601b57caeafa981affa059,0xd7fb1edabfd958d5e4afffffffffff1344d5fe437266b0c95fe43ef267f7257ff3ed7ff93f])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_8 : List (List Nat) := maskRows q37W [1,0,3,2,5,4,8,7] [4751,26783,1951,1935,8863,7583,62527,62783,85823,214847,4038959,1586223,105791,215103,19263,23871,75071,64319,52287,42815,4719,1903,19295,23903,75103,64351,52319,87391,42847,8543,10335,4447]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_8 : LevelN true q37T 8 q37d8_8 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 719 11 (hExpand q37h8 11 12 2048 4096 [0x280ffbab5407f5407f5b2407f6336ad8d656357407f5d01fd501ff5407fa45d43e097c91295958dd926d7ae9f86c7a81151d963ecac6ec94a05752a963d4afa136b1f6367fd958d656358faa97daf86bffffffffffe757,0x1ceaf7237235fef155cbd00f0aa982affa983aa941aff79b909bde8078554c257fd4c2d7ffb2afffc03c2a7daffa986ad8d53fea75c3fc27fd4e0a6c5b8a61c29f72e2988,0x42a4f1b94c4854a9b7298a859613ede5316152f978fb5f0fd4ffa9ff5cffae7fd4ffeb78ffae13febc2c6b91b9185785e2ab97a163054960549ac2c682943aea536179b9043de858c152ce152dd0b1a158561635958d5,0x7fb2858c153181531b0b1aa7fff5531ca63d4c829915324a64d4ca2995b1bd4cb29975330a664ffd16054ffa9ff5cffae7fd4ffea7fe9179275a5f34ce89b62ba7e24ff2a049476a91c52848b0eba2ca52aaa565165a087d4b9d54bf543f648182c90305e40c1d95e40c122060eca4,0xa06090281803258d21c140c013a440c172c372c37ac372f49615027724b1f205497064b1a4b1e1502c151cb258fbcddde92c7a960b1f258f92c60ea5be4cae0a962095d258f92f727630753192763c350a97c92b258d6413ec96525961,0x6c63e84e406a816c2816ec8e09f4ca66827d3299b09f72b82571f54ce04fb7aa1ade533b259613ed8c1fb240b764816ef205becaf205b9101aa05bb29102dc8140b6192c6b86b86bc6b97a4328143487d92c60ea4da4bcddde90faa584fb21f64,0x2152d2192c692f7276307531b276413ec963594b62ca74b624a74b149d92c53234232c248cb25a80f6dfe01e16fc1cf919460f2347c9494a48d5a75bfe740b0d03481703e78487ca138,0x325bffc03c3bd092dfe0a6843a9a285bfc03c2dfc8b1253883a5b16df83aca812060f214254d190a68242969d6ff9d02c340d205ca424ed22299d6119612132c96a039,0x36ff00f0c859510908264b7ff807877a125bfc14d207534b0b7f80785bfcb1962fe738b9cfa6fb7f9ff6a04db7f7fff534cea69dfff,0x54cf3cffb7f7fedf769e6fed5a75bfe7396ffe5bff6ffefffdbfbff6fe3e709c2e3f01f85be2d0c07da,0x369d6ff9c258f46c3f97cb19623ff092f725b5b7f80780c07f92f725bfc03c07fb7ff1ffedfe01e16ff10620c3,0x7faf093faa03fa8615ff87fd7849fd43d60a684300c353481f87f50c03586586012e1f5857fe0f510bd46a1eb06060164240c3,0x1baa1ffffe01fea1ea170fb87b91b918578497b92a7fd43d7fe1d7533f092f72543d42a6883fea69615857fc2f510bd46a1ea1607,0x7606f07d16048d48748748d48524f534121483c8320c1edfceb7fce8161a06902e534a685ee126a0664fb5025dbfc03c3bdc24fedfe01e1c9092d,0x1fe1207bd0b7ff80785bfd0ba1d43a85d3e14f851e8341a3d1aa5fa7b569d6ff9d6fca0ca0d3fbffda815edfe9ff0a7f7f,0xfdbfd214fffedfe9ffdbfd2fd3fb7ff3c917c8d2e49e3f1c45d841c7aee82c9ae1213c969fadfe01e16fc32165443908264b4fd6fff0,0x21e1a9a876c40aca853522da0f214214d512a6ae42969f8eb7ffce829ac2f0d02a6b68da05c2f424b7fcfd0535c1d4d7c2dfe01e16fe0471ebb008e02bb8f23f33da5f40282cdee121ee4,0x6d02b7f80785bf073e44f9183c8d1f25105f1491ab4eb7ffc08e8161a06902e19f3c390f9417d25bffe0500f0ef424b40adfe0a6c03a9b185bfe0500f0,0xdbf815a7bf180ff9c3e70bc97b92dadbfc03c07fe03ff092f725bff580785be3fda36ffe3ffed0fc05ab44e,0x36fff9c3978ff46c25dbff580785bfd6d3dfb9ce2e73ffe9e89e7fda8126dfdfffd4d93a9b37ffe7fda8126dfdffb7,0x1dda79bfb569d6fffb9ce5bff96ffdbffeffff6feffdbf9e273d0bdc24fd470499d23521d235695b6ff00f0ef7093,0x2a6d24fca48a6aa42927695b6ff00f0f921c9079060f20dbff7a1207bd0b7f92dffe01fe16c875bffe74242f0d03251b40bb7fb887c6e2253,0xd3fbffda813adfe90a7f9d42e8750ba7f7ffb50275bfd3fe14853fe14fedffa7ffef41a3d06dfe9ff7e8d53da,0xd2fdb4b7ffcea5be75bfff5f0c3535c186a6c025c30c32c2f51a8c1c2c848186c0c33dfc3febc24fea80fea80fc30aa03fac3febc24,0x1fea80fc300c2a80fc3f0feb00c030ac3ac2bc2b0ac2b0ac8180615902e1f70ffffff00ff50ffd435f0fa9af0fa9b10bd46a217,0x10b03783ec0fdc3e2e1f10af092f7254ffa9fe1ea7fd61d7536b092f7254ff0ff53fe15857854350d615bc1feb7adcfd6ffea6dadd4db5ba9b7b7ffff,0x1cf24603da5f53d9c7926f9f8e3c8eaa0b24f8487b9201e16fc3590fc391643a0fc9201e1a9b8836590ea6e5643a9ba5376da1c9ac875378b21d4dec9c14df42ea87d4df85b43ef424829c00ea70618785b815ba9b6,0xdbea6dadfffd4e15ba9c3b7fdb5be0471e49be78e3c8ea8f24613da5f63d05927c243dc900f0b7e1ac875388b21d4e2c393590e810105f204093861fe1fac87e1c8b21d05f4900f0ef424,0x1829c60ea71e18785bd6dd4dbdbffff0b785bdeb7fe16f9efe1d74f470ceaa6f6a9d0e4bdc900f0ebc3eaa6e6aa7161c97b9201e16fc2b0ac3,0xd430ac3ade875921f756a1e016d5861e16e8126dff53856f0b7e16fffff9efe074137b40e87fe9e92125ee480787ea7220a7261ffc97b,0xc900f0b7e1f7a1f2430ff0fffc3c3c3c2dcadb7fd4e1dbdeb7fffe4b792dfcf7f0bdc24fd477499d2280890e93807877b,0x1849a9ca93ff5379220409380787c90e48725e87270903de85bf00ff0e485d50fc816d0edd028dbffffc96fc96fff809804d0bdc243a4,0xa80890e93ff51df2403c3bdc24f4081229cb93f539927c03c3e4bd0e4e1c90e48481ef42df861fe1e1fe16e813adff45b76f0b7ffff,0x1fc36e1b887d2e225587f27e1807fce0f9c187fc9f87fe01807fe1fe1807fe01ff807fe01807fe16f87409c1f,0x1fffffffffb1ae1ae1a06b9090dc81baa1ffe01801b8487f7207feea854e687fd4e742f42408183ff00ff8183fe7f0640ff9fc1,0x3fda1382706d0f00fa9cf0fa9d00f8183f00f9fc1f903fe815c3ffffffffca0ca0c019612032c81ffbaa1801b8487f7206ea87f85e,0xc2408183fe7f07f86810a16c3db42d85b0ffffffffffff53a3053a50c07f87e9e9617bf87fea4a21ffde87c90f0c030,0x7d4e9c3fef7f0ffef43ffff6d0ff])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_9 : List (List Nat) := maskRows q37W [1,0,3,2,5,8,4,32] [5695,2879,9279,27711,4159,12095,9791,11839,17727,6207,42559,4655,26687,1855,1839,8767,7487,10447,3039,12239,13151,33375,1999,53343,215391,8911,86879,7119,89503,24223,24095,8949087,30047]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_9 : LevelN true q37T 8 q37d8_9 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 734 6 (hExpand q37h8 11 12 2048 4096 [0x6bf0590f0590f0af0ed53a96d54dcd6d4078a7554eb3685e85e87e03fc2bc0054ebd5279552d380a9d8bc03de801b86a74e1553b30ffbcb21d09cde801b85549429d985615829daac14edd6f49553b8b21d4eed64829de,0x30bab508194ef85b561dee15b501e29e085b5538b5f82c8782c8782043ae810e1de85e87f5478602a786a98b8054f143eaa765493d64590ea78d020754081794f248dab00329e50b6a860a79a175407f826d9ae9e9a17807bd0,0x40dc3eaa7660a79e179643a13abd00370eaa7a20a7a6b053d5553d7053d8a7b5b5617b876c3ed87e814a1fffffffffea7ba1ea7be1a92787ff7a1f243c300c3,0x407f87f7bf87fffa9e785efe1ffffffffc995d25b27db27fffffffffa9f0914f8c9809804d7bf93fff,0x1f40812424bd27c24fe120640c90bdfc881024ffffffffbd27fd8ecae91643c8b21e4bd25e93539526a7324b5643a9bc92d590ea7ca4fc07fbcb24fbd200a81c019148e80a9f3,0x80a4f5014b8a02a7d243fb92f2c87ef48810244081c9ff9fdc9a9f5bda9f692f41643a9dcbd0590ea7de453f17b6d22040f9353f3229fa9381fc13f832403a0580fffffffffda1fb43dc01,0x6e00c00d72121fd7240ffdd50a9fb0ffa9fc801b8487f7206ea87ff80617a12040c1ff807fc0c13f83ff207fcfe0ff687fed0fa9fd0fa9fe0f0,0x10f8183f00f9fc1f903fe81403ffffffffdc01b8030035c8487f5c9037543fc00dc243fb903ff75430bd0902060ffff9fd0d02cc3f,0x1ed87b685b0b61fffffff809804d0f53ff054010ffe4d40f49f0fff4081054030ffe4d4fac9f0ffff921e18061fc90ff,0xfffff5f85e85e85787242485b5bd5b6f70fc07f8578497b92f754e0554ef57b85ee1deaea7a2125ee4bdd54ee550205ee17b87c90eb2564e17ab0,0x6f561fc9c3bd0bab50dec2dab0ed87db0fd02b43fffffffffd50143d501c3d50243d02043fef43c300c301fe1fc97940fde92f43,0x3ffea7a6125e53ed7a4bd0ffffe487ffff5b64e16d64afc248490af0e48490feb26a816b26a81ab268102b26a81eb25e87d612616d50c2485d5,0x202601342bc24fe1270ebc24fe1270fac90e4849585eac24e080ffb1a0a7020a71a1dd585d587ff242448c493e52fba25685d5e1a7004f4f091410a8f092175786a7694f542453f084ee485d5,0x28b021242485e8495f0ffd70fffff6d435b43dc01b8030af092f7207fe150d43c3eba9eb8497b903ff0a86a1e1d6150c03f50d601,0x7ff854350f00fa2c00da1ffb43ea8203ea8243ea8283ea82c3c03f783f207fec60ffffffffff7006e00c3f92f720601ff,0x61fea7b6125ee40c03ff0ff0c037543f00f00ffc03fea8302a8342a8382a83e17570de0de3ffc2a7042a71c300c0378379231a4fa4bf099de09c053d442f282251e37a08b7d4eda9ec45c90bc8b9506cde,0x617a1783d8c1ffffffffffb43f687b961b96185ee126a08e4f0ffc81903ff242f709353f3278640ffc81ff92124240c81f,0xfc03ff20640fff00ffda1ffb43ea8403ea8443e81003ea8483f783f00f00ffd8c1fffffffffee1ae1a17b849a82493,0x1c3207f85ee126a7ea4f0ffc9092120640ffffc812fe9aa13a7fffb297e9b29869e5f9494d29a9fb2fec0a9290fe5fd3f,0xb2fec0ff454294fd94d94ffffd816059d19d3ffee1bb8fc68c8df41c97f67641ec8ba7e57978d069e3418d150c523818af7a3ff1,0x347a15f1a2a19a71a2a1abf40353fd50dbd150e0b8d0697e74efd00d5a569c28a8769dc8dc8d3f65fd8152541fcbfa2a23a7fffecbfb03fd151253ff,0x25fb29b29fffffffb02c0b3a33a329b297e9ffffe1a7a1e1a7fddf62dde5c6c4bbcbbbe287e23a24ba47a5f8f7d02fa2c10ea73502fddfd3542977d3,0xfbc462347bed4551394d06d14bea8a1ad02f9c1b436a05f3aef2e8901a887869ddf9748aa158aa19a5f8aa1e41b5df40be1d02fddf454494fbbfa5fa5fa06806a5df4d514d2f873fafd151552fdde1a36a06ef22c4,0xa0362c82e362d3f78890347be509545a42a21be508383686d417e7105d3f6f2e2424fb22299e291e97c9efa0bf52561d4e720bf6fa6df42150b4550d52f90a87c942797d05f8721be9f914bf4bf40d00d4,0xa036a6a8ba97c3937e9df0d30bd3de9aa2f7a367a65fb297de8c7a05e9bf4c5fa7a267b91b917a6ecbfb02a4b03f97ef4f5436ecbfb03fd1514d3,0xfea8b994763d1e8fd1b505fa0d1816059d3674bf4ad0ffa7f868da3fbf96e2e5be9c19fe7fc14968786ffd1ff5460ea8c5fff5438f3,0x7f80783f47fff69e6fed39cf6bdae73e5efff96fcdfffffff45d6f30f37e8fff47f1f2c4b171fa0fd07,0x1f68683ed09c368da270963d11338fe5f1fc7fe93bfcebf81aaf4dc683fceff3afef4dc7fa0fffffd06bfbd3,0xbf4dee1ae1a9fb3504ecf0a92e0fe5fb3fe8ce9fb35440cf0ff454554fd9d19fff4ffffd9fd19ffb4cf69942f,0x3d3ff67467fb5b3a31a634c2d85b1abe52ffaa21be528f7c6f8d1d9465f383686dbe730b67f9713126a5fe8cd41433cfe525e1cfe333fa5fe8cf,0x1cfe0e4b3fffa0697d9fdf67ffffffd9a1f9b344af4fd97f60502707f2fe8da9ffffb2fec0a04e0ff445d34ffff5464ca6c,0x1a7fffffffec0b02ce8ce8ca6ca5fa1d4f3a997f4cee9f9d70d70d4feffe1409c1fe96353ffb2a7fdffc3fd3,0x3fd8d4544b4ff54574ffffffffffc3fd3fefd2fd3fefd3fc340d2da787fd02707fa7e1fe81a7f86875c35c,0x1353fbffd2ead3ff853fefff4ffbab4544d4ff54594fffffffffffbf4bf4ffbf4fb4eb7ceb7ffffff,0xfa46449fa97e533cd1383a7a9a5f5052a3cafc29c28a85d50ed2faa22427b7e14e14bf4bf4bab4d17652fd3bf4069ff83406e9a7fdfa5fa0681a6a84e5cb04b070d3069e0d3fde9834,0x15466ecbfb010a0570ff825f4fcba77e9148ca4697301cb22ec20b06eea031a5f049be836d49807539e0f45427406e8a7e44697c826fa0db0e4037453d51a508a2a3576c40c551b0b6a3df,0x942151b92a8e2f9441b6a8e4ec368551d5b9070374174f4b07444504174bf4bf40d00d4ba29aa3ba5f0e4dfba29aa3cbe1a61])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_10 : List (List Nat) := maskRows q37W [1,2,0,4,5,3,16,39] [50495,215615,59199,75839,3007,9903,1967,7599,17983,30783,2943,2939,2879,9311,9279,16759,16695,47735,107071,40511,5727,5755,4223,17759,6239,22879,23135,4719,26719,1903,1887,1871,20799]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_10 : LevelN true q37T 8 q37d8_10 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 750 5 (hExpand q37h8 11 12 2048 4096 [0x412c1bb012c1bba2902018a5fa0680c697c1b0df4180a4c43a9d007a60d3f78882347bed584a0252fb409c1b436a0c03812e9f825d23d2fc509f5f41801d060034fc1a5fa5fa06806a5d34,0x3aa3da5f0e7f5fa77c34c3106208d07fcb1f2c5e77f9d7f0355e9b8ffd07fe93bfcebfbd371fffffa0fffd07687,0x7a0b4270da3689c3978ff444f225d7f7a6fd37883105cb7172dfff4f54f3fe0a4c83c37e8fffaa3e7547efffcff80783ff47,0x7fda79bfb4e73f6ef6be76f97bffe5bffe17ffffdb3cc3cdffa3ffc41241a5fe8cfd471b32d8d30b6347f29330e7f02c,0xf7d9f4bfd19aa4067df297d51bdf297f3f8392cfefb3fe8ca3df1a3df1a0697d9fdf67d19859fffff7ce0da1b6f9cccb67df622b5616cf,0xf41e9154834fc77e91a468e9b18683bd2fd274852b4e50795f8d191be8396fecec83d9174fcaf2fa47033d0af7e3472be97e806a7faa42bf4ff44514,0x7f2fe9ea8d29ffffb297e9b29869ffaa44a7e5fd3ff674d9d3fb91b91a7ecbfb02a4d03fd3f65fd81fd94d94f,0xec0b02fd3d13cd05e8e5fd3d51dd3d51ebf4c682f4745e0ce97e9b3a7869f57a6a915e9ef4de8a918bf674766f47a5c8dc8bd3765fd81526a1,0x7f7a7aa42765fd81fd94763d1e8c0b02ce8c456acfcbfa6a8f29fffece8cffa61a7b3d523b3fffd52433fe85fb3fb86,0x1b86a7ecd41533c2a4d83fd3f66a90d9e1fd9fd3f67f148cc689930f3fe9b69cc549ec1f9e6e7a0c152710d4e899e9fbc51dd1aec30c6c478ef38a13f9a0c1,0x61a0c17a6fa53274412612a4f602fcda35d86b126d20c15498770b60a936dcc73aa4e2fa7aa4fa3672de6f3782a50754a30754a4faa5379c2779e9bf4dff9463764b62451e13f7686517,0x1e6d5dabb25b126d4aa95cee16c152c5bca73974fdcb951d64658a67a7eed4afcfbb52cf9549cc353a52bd3f7e3bce2850272c395e9bf379bc1e0ea965f54b4f384ef3d3,0x2fd37188c4754b63cd0338f3c6a351de83bfc778fee35838aa5c79bcdfaaa5d7ebbfe3ee2f3febfbfe2e2e3eea9787ff,0x2e507ffffffffdff171fe7fd7f855ff1717ffffffc7f71ff71fff76c35fdffff1,0x7d2638fa3c11dc7f687298941dac4e1b46d1384b1e8d87f2f8fe29a947f9c79d7f525157a6e3fea9706775f9d7f7a6e3faa5f1f,0x7ea3ffe57b61afef4dfa6fffaa607f28faa5b7e6fff07ffffff891c67fc149d43f7ffd52e3fffffff3,0x1fe1fbff3fdfffffd2ad3fa3c61f7fca3cdfca39cf6bdae7396ffe5c48e2e3bcffaa05287d5fff1f54b833feb0,0x3d5ffc5c5c5c5f17c6b3eafffffea925d52a3f1fdff4f62f3fe0a9861fbffea975fff9bfcdf81cffffea989ff,0x1e7fc3f7ffe6fff07ffffdb3cff7fffd233a5004bf699edd38427ab79a82b51e73b5b5bfbd37d531aa5d79aa6442833b7f7a6fcde76feed9f,0x2d9edfde9bdbfd502142b0de0f6d61583f07faceb37e8fffaa4a754aafc7f7fd3d93cff7ffeafffcdfe6ffffea995f,0xff3fdfff9bffffed9ffee46e45ff9fe152761fdfa3fff47a3fff3fc3fbff47fcb7172dffff,0x1ffffcb7f2c3fbff47da7a3b4fffe73dae73dafffaa667f54cef95effb4e51ca3b4e73f6ef6be76ff723722ffcff,0x2152781fdffa3ffcff0fefd1ffffffffc3fbf47ffa3ff1de2471d5350e96a233279d549ec353a757a6e3edca9ad536367,0x3379bc15313d5532bfffcc826758757a6f3154da4aa6e1aaa6f185553841b0baa711a6a9ca8d86b09d5e9bf4dffc7fff9ff5fe157fc5c771,0x16cfffffff8ffffffffffffffffd7f7fffe71e71e71e71fdbaf4eebcfdaca4ca6d4eebf3e454c93,0x1ef58e64f6113ff40cf3fbdcff54e6e242a6d79b8de9ffb69a0679f58757a6fcf7893c67ff8e9dee75527d0ef55e9b8fbb5379b53f79ef5,0x19bff3ff154da33eb0eaf4dffacfabd37a8c2b31798d39d1b0bd37ffd53a3ed3947f69fd53abfff37e0fffffff1,0x24f19ea0b27f0527f0fdfff54beed3ffb4fffffcf54e73f87effcff7ffff82a5083c0f7f3bdcea810a1f582a761e1bd37,0x11f79bcdce86f581dc3dff9dee7587d502140603054eef4deb0e75bd3180c2f3d37ffa7efc069c28d85ffd53c3e739cfe73faa79,0x17ffe6fff07fffd528bf9efe7fd502143eafffd5ffce7ff39ff9ff540850fabff59f57fffff54a4ea965f,0xc7f7ffc74f58f3feaa5021f51f72dffcb7fd8f37f63ff045eeffd501fbffe2a9a07df9ff58757f6cfffffe33,0x5f17183e359f57fe3fcffaa94187d5fff1e8e3efffffe5bf96ff3feb0eaffe3417eb3eaffe3417f,0x3fe3417ff4602fffe5bf96ffffffffffaa53754b4fc7f7c53848a7ad7e7fd54a143ea3effb1e6fec7fc28be1ff,0x6a7f8aa691d52f0a2f27e7fd61d5f19be337c60f8c2b3eaffea9e9f2dcb7f2dfd53dbfff37ff83fffff1fe7fc14a1c3f7,0x1fa3d1ff2bdffffff2f7ffcb9ff0fdfe8f47e7fbfd1e8fff47a3faa7c76cf96f96ea9f5b3b66cf379bc1e0ea92d52b3a1e5,0x294092fe267c9a82e51e9340a68b0e1a2df40a6a97917922f479bcde08bd5e08be668bf90394d029c340a7384ef0fcb62c52834af1bba571fca9e568a9541caa3d4a9aaaa843b96d95542dbd4e94bb9496970b962940e54b491947f,0x255295282f9547b15554a24ba9d7acb725b9154d43aa7e8fa0fdeb67d5056dcd056950950d46a282b55430dc550e35b3ea82b6e682b6b675b3])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_11 : List (List Nat) := maskRows q37W [1,0,3,2,4,5,10,21] [22591,251,9405,4287,4767,1951,66879,31551,37295,20399,20271,40351,215871,12959,12863,12831,7103,15231,15167,29567,29503,4415,191,18815,18807,17271,17207,13663,13631,13599,216127,34399,9339,9341,27775]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_11 : LevelN true q37T 8 q37d8_11 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 772 23 (hExpand q37h8 11 12 2048 4096 [0x11f35dd14ab6678d8a671fe2e668caa30ca0cccd54e3caa36dcd6d55471d98b0686a025c4c9412297f4d11fcdea0c0ca3dcd5528a63ca762a0981344789a28508d53dd418e0986235,0x11a882d862aa3c6a78d53584c0d5b5411ffd52d8f941fffffffe2471154fc3f9f24e7cd7f53b356f8ede2a9704920922bfb790de40feaa407f,0x3fd5b0fffaa916c35fdbc96e26bfbfe2e3b8947fffffc7fff9ff5fe157fc7fffffffffff,0xfffff5fdffff891c493e624716e590e44c89f913227f75c86e25c855242e240b7b71053232502a9420a6240bcdc4a6458ee42246c46cef917db309,0x2412df58757a6f16fe2e810771ff550c3fe8c1a71e75fd4ed55dbf7154d03ffb8cdbd0a1cebf8a0411d0208b679bcdea8105eb8fffffec1f,0x554b0ff5407e3fd5b0f5fdc01c01c01c0050208eaa5c5b3cde6f57ac7f1ff550e3feaa3e71e75fd4edd455348ffee336e42893afe3e8bd07ff,0x7f60faa981fea7f8ff56c3d7f891c47f993cc554d0ffaa9bafea772b3bfcc55368ff320998cc6bfceff31fffffffff,0x740aa35fe7f8e76368f6e270e5e3fd1b0975fc951eb155404a8338aaa124a1281766f3293684a0949b43f53af5b7ada9d32efd2fd265c49e331e792a0c899a91e,0x6aa51af6a776b3bfcf54dc3aa909e4a0552668156b7baceff3c798f51a8cd54b0cd54c0d6f4eb3feb7eb3891c47fafeaa8aa2a9fc7fd5441f24e7cb7c76f154de3ff5,0xfe281484920921bc86f207ffffffffa8db5fffc554c8faa9c1fec9b0feaa8db0ede4b713553a95fffc7fea2757fff0123,0x2023feaa007fd544de27bd00370154e03ffc06f104de810df01f46103fffff20faa9d1fe0d87f0b61e17b85bfedadffffff,0xfe91a5284a5fe4cfb01e12283451f12403c345f63a3088488c290a2c900f0c6030461a21461e300f0891c47f74083b8aa811ff55153279d7f53bd5154e23fee437b8b8cc82675,0x1fc7ffffffff40822d9e6f37abd4583eaa787faa3111fea8c4c7aff708e23fceff3afe1abd37155483feaa94683fceff3,0x35fde9b8b8fffffffff5fde9b8941f2837de9b89c270da270da368d0518b51be8df4228de3ffe81044ba5fa5fa5695891c47,0xfeaa087fd545df27bf5fd4efd455390fff41be4137ebf8fa3091ffffbe3eaa7c7faa3121fea8c507aff4f554d4f554f42e88105fcb72c7f,0x5cba354bf4f6a8752da5b4387ee37f171de77f9d54a387eae81069fba0417a0eaa45e77f9d43d5d020d3f74082e2e2e2e2f41de83d43d5efd3f7,0x6fbd69fb868aaa28aaa68aaaa88106858f42e97e97e81a55235250a4bfe99fa83d2fa83551f37ea8b143a2e1ad117e0e8c2697d185a0dcbf50f5a0d068341a87ad9d7460f58520dd4dba8f57fac3,0x1a37532295a7ee2e2cadf654eedadb9d52fa7e5d696436f4b71a0dfa4e9dfabd1fe98fff118a3c1188ff155563995560d46a3c55568e0b61,0x1e3e3fd7c06a7cc7788a6a51ff9c79d7f01aaaaeabd371e23c46a3f1555e3f148d66899314c536f8fa7b3137fd54a45516318f29e1ae09813451e39aec8d8867,0x18a6df71f4aa2287f4ce668d761ac433555560766b4f2ab1b7a9c0966a03431711e268a146354f75063826188d45b55b082d862aac86a78d53584c0d5b54118a4c71f88ff11,0x1fe2aacc72a5568351a8f7155a8e828155b0ef1cf988a6a51ff9c79d7f7a6f1f1febe0351e23c46a3f1556e3f2bc6ec96c48a3b095c7f2a795a2abb25,0xd8854d54e96d96da9d2977292d2e172a3bb8cb14cff28fe552954a55552935458f2ea78abcb725b911e3e83fbad9f5414173414054254351a8a0a0557037155c8d6cfaa0a0b9a0a0ad9d6cdfd25cba3af,0x5f8fef8e9a91e7fd502143eaff8fbfed394728ed39cfdbbdaf9db96ffe58aa5b1f7e7fd61d5ffc66f8b8c1f17c5f,0x7d1808d67d5ffff891c47fd1db8ffa537993cebfa927abd37154b63ffb8cc82675fde9b8ffffffffe507d02a8941ce,0x38da3db89c3978ff4462c25d7f7a6fd37188c4663ff94c66819c66d0d46a3df55743cd55d9f227cc73e63fd56438e48dd7ffde63fe4aabc,0x23ff92a97c7a8fb7361ebf80376015fde9b8faaab1f55663a0671ff40ced0fd47ea3faabd6c3fa0816d1fc53700ff1febfa9e3a804700,0x23feaaf86ebff5fc01bb001fd55e0ffd47ffd55fb61afe00dd8057f1f55583eaad0798ffa067283f51fa8ff7db0fece3f8a6e1,0x8ff38f3afea792b3bfcc7fd5610cdbb9d7f9dfe63faac01ffa8fffaac36c35d56257e7fd7f48d89431300268098f36bfaa2c89345c5567f31,0x1e6d7f593ab3f6bffa8d4598b1b0b5ffffb3f1f555a3eaad47a0fffaaba463a3fdf46403f51fa8e57971fc53710ff7e3df,0xd7f53cb500a6003feab186fb720aebf5fc029800feab1c7fea3ffeab1517a0d7fbf4efd69d6e46e45c779dfe7552941fab95f4fdcafa2ac8a7faac9,0x2e3bceff3a87ab95f4fdcafa15f42dfcb717171717a0ef41dcb1dcb1ea1eaf7e9fbdfa354f6a97deb4fdc343a96d0ea5a3e91b5286a6014d034,0x11e97d41c28fbbf545921d171d556553559741e97d56620aebf50f5559b4cafa0d068341a16342c6a1eb7e9dfad308faace1f559e3b8fed0e531283b589c368da270f4,0x5179dc8dc88ff3bfcebf86af4dc7f9dfe75fde9b8fffffff5fde9bf4dc7d18b8faab61dc7fcaf45e63faabb463c3fb31,0xfd47eb1fc53718fee57ef38f3afea79aa3feab405cafde6dc837675fc7ff2bd17a0ffaad11ffa8bcde6f52bdebffb72ad455aa8be862317f,0x892aaf866ab086a351a2ac61755a0e96722f155ac3ef355aeeab626f04086e810eafaad9755b4f1238cc9e7552970d4f3d5e9bcc826758757a6f584eaf4dfa6e3ba2fd1fff,0x3fffffffeff8b8bfffffe3fcffaff0abfe3ffffffd7f7fffdb8dc45aeeb94c4a6ed73,0xe4cdabae53e6d77a4ef32fcefcf6738f38f38b75e9dd7798fcdd56dcfac2757a6f3267dd79ffde9ffaadc])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_12 : List (List Nat) := maskRows q37W [1,0,4,2,5,3,10,15] [255,17759,6239,22879,23135,4719,26719,1903,1887,1871,7039,32319,24895,87615,56895,87871,46399,9407,8031791,1570095,41791,54591,216383,88127,1588527,25791,25663,18367,18239,11959,17855,6335,6327,32191]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_12 : LevelN true q37T 8 q37d8_12 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 801 2778 (hExpand q37h8 11 12 2048 4096 [0x2dd16e8cf236aeb94f6e6b9fd8e93b1cc6ebeab32fb7333e639f31fdb9643cc8e775e775e7edc4b712ab75c48172156c0b77fedaebeddd61d5e9b8fff31687f,0xed0b43fed141ffffe24f1993cc55730ff5fd4f45677f9e4f31ffd5738d7f9dfe62a97c6bfcff1fea3ffeaba1b0d7f6e,0x2abad5763a6c08bc5576b92abb9d56c123ef04086e810eafaaef755e0e3118bf8b44aabc19aac06b1a8d468ab1c5d568c49e332541d133523f552990d4f4d5e9bcc955ba4cd0a3d61d5e9bd613abd3,0x2fd371d18c0ffc07ffce1ff384e1ff3b1ffcf7f78f77abfa043a8b61fe006e179b90a45eae810ebe3ffaaf11801b85740875f1,0xffaaf285ee0351ae810ebe3ffaaf36c35f7408757aef5dd021d5ebba043a8fbf574086e35463235dfc6b8d71cea8f53869517a9efe67b9d7,0x1f408757a6f36e42933afe810eaf4debfbd37e9b8fa31a1f55703b8e57a30e1fff40c78fecc7ea3f58fee57ee29b6c7f9c79d7f53d55,0xb95fb8ffaad219b7214a9d7f12bc517a3cde6f52bdeb8feaba47fea35fc7ff71fffff2c7fcb12c7fcbe3fce3cebfa9eb,0xd5e9b8aaf41fe6dc852e75fde9b8ffeabd46bfbd371ff55ecf4dc7fea2578a2f4155ee28c31c01c01c01c004af179bcdeaf51f55643eaae4771f,0xffdd4c7f623221fa8fd63f8a6dc1ff4fc738f3afea7b2a2a97851790faad319b720489d7f155ca3eaba87ea3f51ebf80204155f0e9b1801c0157cb802afa755b400f3,0xaafb755e137820437408751fe2317f16e557e335586351a8e5d15628ee5797c7f9c79d54a6c353db572be8a86e8a909caf9b720489d61d5cafa2ae1a2ae372beb09d5cafa2afca2afd72bdeb455fd4,0x3572bd57fb66cac01580ab025606ac11582ab06560eac21584ab0a561756cdaa2aabc555baa5e45e48c04518e231f155828c846a3548dc944530126824ff4a0f147e2920aa2ca533ea6d51725556e23234091d556f2ae0aeac31586d746375b37eb4656fa077aecea776d6dce2e9fd4b,0xe341a5b8dbd69654af0a41ba9b73d68f58746ea6dd5a7540874ffd57f38d05e8810c6fd274efd5e8ff4dfe264a2514c0667cc54fccca0fcca3fa683094a74353dc6,0x17a6f1b14c314a706bb9f30950bf368ca108cac426d20c25622770b60ac4adcc73974fdcb78ef38a0de9a0c2868309e9bf379bc1e0eac4df5628f384ef3d37e9bff2d8b1,0x14a2928c6ee7eed0ca2fcdabb4ac5558b369547ecd58bb5ca742d85b29ce5d158c51b53756325f2c5289ca96662fdda95f9dda50812a8ff9caa53e1a9ef95e9bea9823aad679c507fce5872bd37e6f37,0x183c1d58d3eac6de709de7a6fd37893c5e7bcfffd4214d47ecfbca5421dede9bf3f55aef3d02ecff29319949f7a1de7a6ff37e6e526d3949b4f37,0x3379bf37fe7fbd3799d3b676cce7997d3e746ce5bd37fd58e3fab1d7d02ebffcdce7b5ed739cb7ff2e24717fe7a8419fc14a8c3f7,0x3fffaad879ff0fdfffffffff9feffffdc6fe2ffcff0a9520feffd1ffa3d1fff55b2f3fc3fbf4,0x17fcb7172dfffffffffcb7f2c3fbf47fda7a3b4ffd1ff39ed739ed7ffd58f3fab1f7d020bfe51e6fe51ce7b5ed,0xb9cff708e2ffcff0a9530fefd1fffd56d3cff0feffd1fffffffc3fbff47ff9c6719913ca4f40bb3ca6e53,0x448179bcca739277993d912099c48e2dd7a7913f227f7b9ef37171215904fc89f58757a6ffab137f56343ee5bff96ffb1e6fec7f,0x307fac5bf8bff8ef3feaa5521f57fffc7d5690cffac3abffffffe2e2e2e359f57f2dfcb7fffffff,0x7ffff5628feac6c7dfd180bb1e6fec7f0bfd63fb8ef3feaa5561f57c7d5698cffac3ab8b8b8b8d67d6291c0c499319b5f33154da,0x3ffa0df52ad26a7c0ccfc9286bb0c509b1264c66d77635e837e4c967f3730950cdda28d7f9441beac84ee4b6456456e639997b3d591b1b30b6bf9c93bccfd59231a,0x7fff67ed7ca50d764b6218a4dcc328cdda28d7f9494e92d92d94e616cff2e54796694c9a0e66966d7ff2a9579353e32b3f99319b5fcb272b3f,0x5afe724ef33f564ac6bfff67f12788ffcc7fe6d7f5fef559f8cc7fca0f94176bfafecfdaffff1ff,0xffed146bfca09c368da270e5e3fb1b096d7ffecfdfd5933fab27728e2fe51afca35fe51ce7b5ed73985b3fcb893c5ff,0x16bf8295887ecfdff55b6ed68155af87ecfdaffdff67eec6bfff67f3fd9f363b39fecfff9fecf5648c564ac,0x3c7f9fecfef295993bdb3ba8cf160b1d9ff859f59feab726cba8cffbd27799fcff67e476294eee9b7736ac529f16b8dddd8e93b1cc,0x31beaca2fc5991c4950904c721594ca425bf8e0362fff1caa2551fb178f2d9f2959732b254b7f624b62e525291bba572a1944a9e56ac5ca7294bb6a485a94e96d96d94e94bb8acaa8da5a5c,0x2acacbe58a517952dec652a94aa52a508ea10e551b176d490caa56a5d4f9cbdc96e47fb17f96cf94acb995976cabbb72d9f2958acb2e6acb4ac96cf96eddccac96ce5b323bb8a762cdbb9ddcd652ee29b51b17b1d1,0x64565f246c76cbfb08e24a84926ee89884ac51215974406ee35dc6f8ffff7771d03e9ed03e831c132562bb0d77650c5236299e22618b99a314314334638f2b30b735a81f55989d98b0686,0x680971325188a604344d137a844329003207d52b663ca7d0c0981347f35dd9903e9ed03e831c132b328eacccc81f4f681f416d1d59a0263c640fa6b0b6336076c81f418fed6acddaf9c79c74ac91d59920a1,0xa95c9353ea82859fb5fdd76a6ddcdaf41432682859fb5a0556bbaed7ffec6be6dc336e19c93bccfd59c31050c9a0a167ffe4b4544f1993cdbaf4c96b25af,0x4a4ca10527ed7369e78b8922d6c9b44b5340aac68a4ca1039412937eb0eacfe724ef33f9b1b32719c4a4c840bb3ca6d7369ca6240bcde6539c93bcc,0x7f689da2a278b75e992d64b5fffcdade6e2e24ab3964da25abcd5e698d32b0eacfe71567534fa719942559dcc940aa51af99424664a05529cef4ef326acf26acf59127,0x6338f3892959498ab334186a576f6a7d9061b2fec9aa7325b956ecdaf41877b2597f64d59f12336e1567f3bd3bcc56813d5a0b1061dec965fd9dfd938f3e3ccaa25516ebd32975ca113f40cf3ff,0xed6526536a775c67c8ad0a7deb1cc9ec9feacfa642b4379bcef4ffdb4d033cfbd0ef3d37])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_13 : List (List Nat) := maskRows q37W [1,0,3,4,2,5,15] [16063,33535,28543,16511,16447,11519,11647,2399,13439,1023,991,4463,3823,32703,32831,3583,17727,25535,36159,49727,2019743,793375,108351,48831,30911,30783,108479,56127,108607,11374111,793503,14655,18111]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_13 : LevelN true q37T 8 q37d8_13 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 821 0 (hExpand q37h8 11 12 2048 4096 [0x63fbfab447568afffa7b579ea1327f052bd0fdfffca38b947d5493fcff87effffb4e51ca3b4e73f6ef6be76e5bff96fcdf,0x7f83ffffed9e7fbfffe49f31238e4716e590e47cc89ffedc4cc8568731206eb90dedc490490815496f9ef5bdd677f99163b90891b11b3be45f,0x2d9938ce332102ecff40bb3206724ef327b0999511c5baf4c89e44ffde6f3c8568d3f227de8779e9bb745ba375ca73236aeb94f6e6b9ef63a4ec731bafab47bedcc,0x39f31cf98fedcb21c8eebceebcfdb896e2559fcc481990ad19bbff6d75f6eeb7baceff31f56903ead247ca094171fda1ca62507684e1b46d1384b1e8d87,0x3e5f1fc53728ff38f3afea7deb3bfcc7fd5904eebf3aff3bfcc7ff56723ff51fff5694d86bfcffafeb31af1e92ccf599eb1d21e938de,0xb7493414b3f92c73748ad2e4c8915a64979ef405c5b86724e4bd277a4414b26d48d48d49ab4d933a4b7ec71db748ad3a4b792dc8915a7bd379f7f919df92fb664e333d3226dd3da,0x67b56ceda915b676d5bab39193d8b31a67a7667accf58e926dd3d0534fec7493de6e2e2dd59fc93f414d3ec71ddb25b9cf4de2dfc59fce3cd9a84d67c559637a5686f,0x14b8d1466283114afc9a9f84188cfe6dedd367e818d9fe83124dbd9dd467ff96cf2d9fffffab4064ddbc66edc33927799a06367e8312b2424837d62cb91b916ebd3,0x1bfcf6e6683359f3bfcd9379b8b8b70b39b3f419acda634c699356a150f52d99737ef8f7c79bf3bfcd93ba938ce33226dccf6b64d8acf5a79bcc856a2f3,0xbcdb95a94e49de9b22cb91b916ebccbfb26dcceea33fbfb39bcdc5c5b95a533e6cfba8cf56a6cd5aa32a1eac2fbeca5f65185ecbfb2719c66dd36e67ead567ab56,0x164ddb95abcddb95ac4ef4ef47f9c79b22a13a2c52451565b14ad314b8f1566881ad165ded172a06b9a2fe6ed191cd9751975367fa06bbda06b62b389ead05937466c8cddb866edc28ce919e4ef4ef5d4f65e65e40d75bc1bc1,0xa06bac49e338f3892887498a332418aa5824d4fca0c566a8819fea1499f325ba6d7a0c593259fab3666519e519cc99b74e49de67ead4d9feacf5883164c9665b356b2c2d850b28c,0x728c2d9fffb5fed9afffd04335fead69ad04335ffb22dfc671e716f443cdf1466682394b0c9a9fa411ccfd521b26dedd36bd04749b7b3566acf9b7cdba724ef33,0x3ead518823a4dbd85b15adb3cb66d99f708e34fd9a85567854b107f67467d15ae53fd5aed3f67e1fd9fd19fffd3f67f4651e834,0x5e82cfffffe8cfe8752da1d4b59d3f56bd4f56bec2d85185185d1e8341a3b0b61461461743a96d2da1cca32e37f1a7ecd42b33c2a58c3fb3,0x1fa329fb3f0fece8cfffa7ecfe8cffffffa33d151b2cd11059a334b1d25f6375fdb99a07767d8e9197dbafe432fbd5eb7f65f9df9df62077,0x59fa33f698d32c71ddb25b9cc2f65f650b6ebf657edefdb917ec99df67f7edf96c5407a74a71ebba0f76865183c8d5da56c0ad85b4aa406456c4d76a03d3bb7ff3a05855b1d1b0690,0x2ad90be53c87ea54b907a176a58497694334aa40a4b501edbfff00f0cf7090f210092d407b6ff00f0ef424b7fd01ec15b28756cd0b7f80785bffe6bbacce31d6762c1ecc4c30,0x2f23566ad9cca1a246ad3adfff023b8161a06902eccc9476cd3029a06b3848650cf66a40e4b40adffe01e1c78491420325bfc03c3bd092dfe0ada03ab6985bfc03c2d,0xfe7bf7f56d4eadadfff4f6cf3fed40856fefffe738b9cfaa937f9ff6a042b7f7fedf769e6fed5a75bffee7396ffe5bf3,0x17fb7ffdffff6cf6feffdbf8fc07e03e709c2f6f8b4301f6ad3adff384b1e8d87f2f8fe301fe4bdc96d6d,0x1fe01e03ff092f725bfc03c07f80dbff8ffe16c36ff00f0b7f3cdf9e87fd7849fd501f878560ad94300c356d10ffaf0,0x64fea80fea1857fc3f0fea1806b0cb0c025c3eb0afc2bc37a885ea350f5830300b21206187ffff807fa87ea1dc3ee1,0x1d0181f080c0f88578497b92a7f87ea156cc1ff56d30ebaade8497b92a7fd43d7fe15857c35e0170a342a885ea21468950f50b03ec0de0fc8a4064f50d1279490e,0x190e90a41e419060f6fe75a52d2969d02c3251b069090bcf139e85ee127f6a0e1b7f807877b849a0e093ed41c36ff00f0e48496ffde8481ef42df,0x7f80785bfd3e14f850ba1d43a85d1e8341a3d1aa5fa7b569d6ff9d6fdc6fd12c53fbffda8142dfe90a7fff7ffb50285bfd3f,0x7853fb7fe9fff6ff4ffbf6ffffd9a47135999322c3359c393359c9da7eb7ff807f8599c6bb2cec431d0730d98c1e468d7659d8923569f8e,0xf6fff9d02c340d205c23c248a14d92dfe01e1de8496ff056d81d5b6c2dfe01e16fffca71ebb25b1101c9d07bb4328c1e46aed5d92d892356a0393bb7ff,0x13a058681a40b951f91e94f26848776a5872776a593b501cdbfff00ff0cf7090f214e92dff407300f0ef424b501cdbfc15b70756df0b7fd01cc03c2dfd01cda7bf,0x47fe03ff092f725b5b7f80780c07fce1f385e4bdc96ffd601e16f8ff68dbff8fffb43f016ad13adfff387,0x25e3fd1b0976ffd601e16ff5b63fbfab70756e2fffcffb50295bfbff9ce2e73ffeab7de7fdbfbff6fbb4f37f6ad3ad,0x1ff39cb7ff2dffb7ff7ffedfdffb7fb8b262e2c98a7f7ffb502c5bfd3fe14853fe14fefff6ff4853fcea174,0x4ea174fedfe9ffef41a3d06dfe97e9fed53daa5fb7ffceb7ceb7fc30d5b6061ab6eaf84b86186585ea3518385909030d81,0x619efe1ff5e127f5407e1e1587fd7849fd70c2a80fea1f87f50c0358758578578570c035902e1f70ffffff00ff5,0x21fea1f56da1f56df5f0bd46a2170b03783ec0fa0303e10181f10af092f7254ff0fd61d755c1092f72570f53feb0ac2bc2b86b87eb7a9f2d8b77972971,0x37751e2328d1efb5156e6add1b4aa412fab756b94e0da1b653a52e8900a887869dcbbcb96287ee54b971a465a5f8a86995482df954b20753f72f454474fb977d23d2fc50a7df943cb77f4d5b95df4bf4bf40d25,0x6977d356ed4be1e5bf77d356ef7c34c34f35dd70b31772c5a3dc130d1efb4656f0650d97da31c156f36e1b6e2b7a3b3174fc12ee192905c4c0c6a1ae52f99435194835fb8a5943a9fc3034fcd4,0x31e97e28542fdc0f701a60d2fd2fd034b94ba69ab7ba5f0f72fd3be1a61])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_14 : List (List Nat) := maskRows q37W [1,0,3,4,2,5,68] [4242591,786463,26815,49855,3239199,53695,14143,25151,108735,29759,4237471,4240927,4240031,18879,21055,33215,3135,13239,5999,786335,44223,53823,44351,3183,2399,991,108895,108991,8799,8767,8735,15167]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_14 : LevelN true q37T 8 q37d8_14 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 838 5 (hExpand q37h8 11 12 2048 4096 [0x34d5be53cbfa7fece9b3a7e5f94b8471a7ecbfb02a5983fd15b953fff65fd81fcbf653653ffff60581653652fd3f,0x1c2f456faf4de9ef4d5bf17ece8ecde8f47e98bf4f45e7723722f4dd97f6054b387fa2b76a7fab7b7a7aae1765fd81fcbf651d8f47a3f46d4,0x8bf41a3660581674d9d2fd2b4ff0c7f7f56feeae01fff4f6ef3fe0a5a03c37e8fff96e2e5beaa51fe7fc03c1ffa3ffb4f3,0x17f69ce7edded7cedf2f7ffcb7e6ffe17ffffd1a43cc3cdffa3ff8fd07e83e58962e3fb4341f684e1b46d1,0x270963d11798fe5f1fc683fceff3afe06abd371ffa4eff3afef4dc7fa0ffd07ffe88d246bfbd37e9bb35702cff,0x3ffab8267fd0bf67ffffd0a5c278d3f66a1ad9e152d21fe8adde9fffb3566acf0fe5fb3fa7fffecfffff,0x34ffc37d4825ff50d97f614616c2d8528f7c6f8d1d9465f383686dbe730b65f29b0a332e24f1a5fe8cfcfe52d41cfed9df67d2ff46685319e7f07259fdf,0x2cffa0697d9fdf67fffffffd3ee24723379912550d7297cddfb8a5ac3a9fd3037453d52250cde59aec6fb10c5d1cc37068f7da35d86b12fb5715c19d86d0ab84b7,0x26381ba0ba7a582a222831746f8d2fb7a151bf703b783456f9406e8a5fa5fa0697297453570b4be1ee5fa2b86a5fba0346d40dd14f94b6fbb25b11bcba3c4651a3df6a3764b625f6a5383686d94e,0x32974fdbcb95203b7cb14d0b48cb4bf196fcaa5b03a9fe97a7edf46f8d2fb7a152bf28795be9b7d2fd2fd03496880da9ab87a5f0f2dfa77c34c316fe23ff41ffa4eff3,0x1afe06abd371a0ff963e58bceff3afef4dc7fffffffe83b43f41684e1b46d13872f1fe88c584bafef4dfa6f1,0x16fe2feae21d5c4bfff3fe0a5b43c37fe8f96e2e5bffeab89e7fc03c1fa3fffb4f37f69ce7b5ed739f2f7ffcb7fff,0x1ffff6cf30f37e8fff47ffa7a316a0bd1e9eae169eae1cbf7e98d05e8e8d2d9d2fd3674f0d3eaf4de8ae29e9ab8b7a797eca5f7,0x1a31e817a7723722f4dd97f6054b707f7a7aae3765fd81fd94763d1e8c0b034d5c353cbfa7fec699467b54fd8d328cf68a5c278d3f,0xb350dacf0a96f0fecfe8ca7ecd59b33c3fb3e8cfffe9fb3fa33fcbf67467d346954f2fe9ffb3a6ce8753fce,0xd0ea7f9ddc43f97112cd3f65fd8140a01fe8ae329fffb2fec0a0500ff4ffd5c6d194d94fffffd8160594d94be5fc523a1a264d0ef98a9f,0x5affff418ca5c21a9ff333ff78ef1571c6bb0c9a1a36235ab376bd06343418ccfdf30be542d7ef07833f571ec6bfff418cae40ee16c15c8db98e665ecf,0x2ae498d985b5fffb3f6be548e66bb25b10cae4df30ca2fb5ea1b9afff955ca1dc2d82b95b794e616cff2e548ea694c9a21f34afb5ea1b9afe552e30d5004acf,0x1fde3bb5fcb0e567ed7ef07833f572cc6bfff67edc91ce2ae5db9343455cc35ee51b86eb8b946beeb9468a35fa0a23a16c2d4144730b62b9963667e5f1,0x7f78eed7e82894b943540282899fbedd75df6beebb5fa0a28682899fb5ffbc1e0cfd5cd31afffd9fbfa6f37f4d78e51d02ebf946bf169ce7,0xdaf6b9cc2d9fe5c49e2e3bb5a86f6bea815a1f567ef8ea97ddad02ab5f587567ed78b5ee2e2cc58e2d7ffecfd23b25844c0e9a25d39027b876b,0xa2a86bed6d6fecfdd54aaae476bfb7f67ed7f6fecfdb31afffedfe3fb5f8ffffcebfc2acfdafc7fff,0x79d7f67ed62d62d9affffff1fffffffffd9fbfffecf2d8ec2d9feecf7fe3fb3d5c7b15cb337,0x47766a1c59f552e70fab3eea315cd337c755caecd59c33eb0eacdc7d9f851a7b3fa9fe3b3c7717167e3f3f57373fbba6e2d0b5379b53f,0x2f36aa74ed9db53a65ce93a4cb9632c663fcfffeaa5d2f7d67ff8eab9a7ff5bdd67fe331a8d4678cf1acfacffaceb31f9fab9c,0x19fd8b371685a9bcda9fbcdaa9d3ede76d667732e749d265c4d134c7f9fffd54badefacffc79ffd6f759ffe33c6a3519e33,0x1c6b3eb3feb3acff573b3f573c3f371994c4a4f79949fbcca54e9db3b6a74cb9d2749971238cc79ffd54bb5efacfff1f55ce33fff,0x6b7bacfff19e351a8cf19e359f59ff59d66ffffb5ff947fd8fb224f11ffff9d7f8558fb05c7fffe75,0xfec7d8d78fffffffffec7d91fd9f8cc7f67e331ff9d7fbd567e331fd9f8cc7fe75fc582c,0xfe2c16ccffc760fffffd4760b3f1a8fd4779bcde6f3160b26ec160b1eaf58fe3fb27b0663ff3aff7aa331,0x7f64f60cc7fe75fc760fffffee2cab2a351fa8f12788fecfffc663ff3aff7aa331fd9fff8cc7,0x3fcebf8ec1ffffffff67e2c167e2c16ccfc6a3f51ee13c47f67f5fc3567e331ff98d07f67f5,0x1fd9f8941f28331ffffffff67ffe2c167e270da270da2c146a549d2749d263ffb27460b04ba5695893c47f64f,0x2c198ffcebfdea8cc7f64f60cc7fe75fc760ffffff41655951a8fd47a7ab9fa7aba0a7aba1a7a0866162d0b4c2d85b3f,0x1cba1d4b696d0e1fb91b9171dd9fd54bb87eacfa328cde83aae8767f50f567d194678b05c5c598eca0ecfffffffa328c,0xf4574545747457494574b42c7616c9d1940d2a91dd2c2a6084d1541e8c50eaa41d95459a1d173d688bfc7464946233541b8ca87ab068341a0b02cabfc4c961a29828cf98a9f99943b194844d063a97886a808cf4,0x778d8a64b111574c6bb9da30950bb5368c264e4b369063aba73b85b057516e639cba7ee5bc779c559d20de9a0de418f0d063bd37e6f3783c1d5d4beaea9e709de7a6fd37])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_15 : List (List Nat) := maskRows q37W [1,0,3,4,2,5] [5375,1344191,6335,1392447,4479,16511,8447,1348527,1339039,391775,9407,12415,13823,12447,400863,8191,12863,13567,11455,1009119,395935,18943,8319,8287,54655,21695,27647,54719,54783,54847,5018143,395999]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_15 : LevelN true q37T 8 q37d8_15 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 849 0 (hExpand q37h8 11 12 2048 4096 [0x3fcb62c55d5ca98263773b454328bb5368a93b2a6a244cd28cd491b529d0b616ca73974575946d4dd5d697cb14b0f2a60b8be552bf32a50f6a1de551b3352472a97986a80e57a6faa748eabb5e7141ff3961caf4,0xefcde6f0783abae7d5d7bce13bcf4dfa6fc5e2fff92e4947f9bc1e0ffc49893c499b741ffc97266acee7bb58922a97dac91e7b593540ad0,0x7fabb37a3d18ff37e291e08d3064757604258821304c55d8bc77992a1f099a9244190a5ea1aa044190f4dffd53ab90dcabb9f9908174940bb341910c87a6fa05d29902dcabb85ca4ca1024a055994,0x14190aec8ee16c15d9db9073abb42fa7abb5a3672de6f3783c1d5db3eaedde709de7a6fd37e2f172502eb94c97ffe6f0783ff1278e4f36e83fb58922a97da,0x7266815466d7587563ec7f25c99a0559eff37e24f11fdafc663ff3aff7aacfc663fb5f8941f2833afecfdafc5af,0xf8ffffed62d7ffe270da3689c3978fec46a425b3fb91b917fd9a87d67854bd87f67f463fd1e8fffaaef766acf19e1f,0xece8cf7fa3d1f67effb3f766d30b634c2d9ffffe5b0585b3fa33dce7b5ce7b59bfeaee1fd5dcb9475774fe519fbb1ce,0x5ed7b5ce63b2e13c5ff66a1f99e152f81fd9d19effaaf0766acf59e1fd9fd19feffb3f767ffffffb4ed23507fff,0x1daf7fd9fb5abbb6bfd02ab5fe2d7fffeb273f1febfc2acfc7fafecfc7ffff67efeaea5fd5d73fabb67f,0x140c6c2d9fe5b3c7dfe0ff58fecfdf1d3dcbb35102cfaa97d87d59fbe3aae9766ad019f587566ecffffffc7f638c1f,0x22cfdfcb6796ffffb3f7f63fffeaea9fd5d7bfabb77fba8cf1f7f0bfd63fb8eec9a8829b27552fd0fabe3aaea764d5a0cd93,0x6b0eacc7f638b8b26cab5f148f46899346cc7f9b5ffd54bfd516749aa05aecfe2aef0d7646c43268c9b8ff376bfffaabbd3b92d915df5bd4e616cff,0x9731e6d7f593ab3f6bf5776d546a2cc58aefc5afffd9fb5f2a47935d92d8865781371fe6ed7fff53a4b64b6a730b67f972a47b34a64d1d31,0x3fcdaffeaa602a8b3e4d5035767f31e6d7f593ab3f6bfa8d4598b15e08b5fffb3f8a4798abc28abc38a68c8a47c8e9836331e6d7f5530326a81eacf,0xed7cdc4a0949bb5e51a28d753a4b64b6a730b67f9731fe6d7ff5e4ebb3f6bffa8d4598b15e20b5fffb3f48fa9625307268fa0f46b,0xfd51680745d1567f41e8d7f50f567ed7f41a0b0b16162d7ffecfc6628d45e6f379bcc582cfdeaf51f577e3eaf047eea0fabc41f,0x7d83f51fac7f1fd9fd7fbd5198fecfebf8ffec1fd9fdbf2a47e3caf1654c1e79b41c50269d89d04fc8f23454af1a552132356a04d3bb7f,0x7ce8161a06902e53c88ba54c207a029c847e09f9242a51252a90a92d409b6fffc03c354ec3a325848790a9c96ffa04d80786301b5026dbfc15e38855e40dbfe813601e16fe8136d,0x7f32690b3579264b1b66af2a0e2709d0791ab357966512b23569d6fffa0493b8161a06902eccc962acd3089a03fc2432893b3521725a8126dffe01e18f092285524b7f8078630,0x236ff0579821579a36ff00f0b7f3c91f8f2bce3caf3cf26903da22f3da25a80f090f725a810adfe01e16fc1c4e13a0f234dc510579491ab4eb7ffd0211d02c340d205c07,0x7e12372b4b415fc96fffa04280786301b50215bfc15e80855e88dbfe810a01e16fe810ad21307c55e91096362af4edf838a0523b13a0a9dde4284abd4215a7c852d3adff3a058681,0x6902e24258b2229a4a03c242792d40a56ff00f0d53b8faaf1184842b4c250aac96fff00f0c6036ff057aa2157ac36ff00f0b7f3dfbc371ff84e4e75,0x7f85455e38ffabcc786e301fe7273af0af8abd01ff57aa21179bcdeb07ae3013fc7f80fd47ffebc2be2c1ff905c5c2e17,0x10b84422e170bf57ea211407e80c0f840607c0ffc277b9d7f0d455e40ffabcd180ff3bdceb86be2af447fd5eb0fff51fffae1af8b07,0x7fbc2e32290993d44ac9e524f569f2149b42709d36adfceb7fce9961a06932d65213aca498f3e4512924e4b502b5bfcc3cfbc3aaf29f22b4d92725bfcc3cf1,0x798f6ff39043786dffe61e76ff4f853e14f853e0e589c2739746a97e9ed5a75bfe75bf7164c5c5930e3bceff3b4ffb7f7853f7,0x183d0755e6f3bfcedfde14fde0e2e36fef41de83dbfbdfa7ef7edfffe90a4290a42858f42e97e97edfd23fa58e4c249a4e83d2fa89652197ed3fed,0x7fa23001d19352fa33d41c57edfe8341b7ffffeccd6667ebbf3359cedadbffbd37aabd7afabd8aee7546a2e755aafabd9ab56d4eedfff39cb,0x1a7ee5bd779c50ab4edfde9bf57adbfbd5fabdbfbd37b7ffebeaf6abeaf6dceae3517a9dd5aaeaf71b57f6bb6a776ffe73974,0x1ad1b537a97ca7a53cfd7dd3f2bccaa59db5b7ffde9bea9e2bef33c855e76d6dfde9bf57adbff57abf57b7f7a6f6fe788cf555eed7f,0xeaf79ebbcc9e76d6dfde9bdbeea9e5ebefcc82676d6dffde9bf53ba8d7173aa52beaf7ea52da9d6fff9cf52fa7d68d9cb7abd6df,0x3f57abf57b7f7a6f6ff5f57c1557c35e3fbd779c79db5b7f7a6f6fb9d51a8b9d56aa52a52ad5a75bfe73974fdcb7ebbf36e42b13,0xdbffbd37eaf5b7f7abf57b7f7a6f6fe789cf3d779ff59d7fe76d6dfde9bf3afbcffa94af94acedadbfbd37f,0x1abf573aad39d56adffabd5fabdbfffef4ded3adff39ea5f4fad1b3976ff70f5c3cffcffb6b6feffff47a3fff5,0xbcffb6b6feffff47a3fff6ffbfffe7396e73976feffed3d1da7edfff3adf3adff7fabfd5feaff5,0x172dffcb7fd8f57f60f9efdffc6a2fcffaff0abffe3d5e7fd7f855fffffff1abe2f8ff5ff,0x2fe5bf96ffffffffffffd5feaff57fabfec7abfb07d0181f080c0f871a8bf3febf86af8f579ff5fc357,0x22e2f8ff5ff])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_16 : List (List Nat) := maskRows q37W [1,0,3,2,4,6,5] [63,2014623,44511,53983,54111,44639,13375,33119,7263,6751,5471,4831,23391,4415,3775,3519,22975,7231,22591,6719,20287,5439,23231,4799,19647,23359,16831,33343,23615,23743,7871]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_16 : LevelN true q37T 8 q37d8_16 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 856 2 (hExpand q37h8 11 12 2048 4096 [0xbabe2757c6eaf91d5f297ec9bb1c2f5490296411caa3ab71dd8a25d3f432a7f8745815746023a2f4765d4d950f560b8b8b8b02ca9efd9fcebcd9a89967d501f878560af98300c357cec,0x1fe75e6cfea80fc3c2b040c618061abe866167ffff96cf2d9ffd785784dea217a8b3ffab3ab3c7dfd5f4bfabea7c4b12df,0xed3cdfda739ed7b5ce72dffcb9632c5c7f79ff553041e157fffc755e8f3fea1eaffe2e2e2e2f8be350f57fffc7,0xefeafadfd5f63e25896fed3cdfda739fb77b5f3b72dffcbb86b8671fde7fd54c187855fffc779ff50f57ff17171717,0x717c6a1eafffffeafb5d5f73f1fdc779ff553081e157fc7df12c4b7f69ca394769ce7b5ed739cb7ff2dc7f79ff50f5,0x17fff17171717c5f1a87abfffffabef7f57e03ef8b97896ff9479bf94739ed7b5ce72dffcb891c5c779ff5530a1e15,0x2fff8faaf5179ff50f57fff17171717c5f1a87abfffffffe5fb1f63fe5f94b91b911fd93d95fc35171,0x7fdc5c7f64f657f171ff71fffcbf65595160ffb8b8ffbff7dfefb947befe518d09625b1a1f739ed7b5ce616c,0xff971278b8eecd44e33eaa6183c2acfdf1d57b3b356a0cfa87ab3fc760ee2e2cc58e2cffffffdfee1ae19f3003f3373,0x3714c387541067408d4f548b47b8afc4c9646e2bf23269572cc2002e5cda3289d32bf39b5715fa1d86d0abf5b731ce8118ba0d13995113cb96e01bce2840a7703dc7a2b7da3a04679bcdc2f07408cfabe27987,0xde7a2bf6a3a0467a2bf7a3a0467f95241455fc4a984e2afe5cb001945cb9b454afe95fdb695486cd5fe35ca706d0db29ce5d13c4d1133d05d022972c658be012bf32a9672a9880ea82657a2a2fa7ba045754f401aaf9,0x2f38a1039ca1e57408b4d5c53f379b85e0e8115f57c6f30f79d022d357fafd378a483234c291d5ff10964484c27157fee01bcc9e681d54c487541481d5e88baa8e8105ff54f6e4002afa7e6413340ea1c8,0xba041a7ab8ba3e8104bc810055f42e5cca10ad449580132881d56009d86d0ac02b720e740825d068aaaa88c59cb79bcdc2f074082fabe47987bce81069ac037e9b8024828b68ac04004d2b149091d30ac5c037,0x671e681954c50754168195cafa6a919ffcb00100172e6d372c052980149ac066b00383686d40ca73974559b445e74172bcb7c037e6dc8412681943a0657a2b7ea7b95ef379b85e0e57beaf95e61,0x1ef3d1603d1caf7a36a395f1278bcf767f3f513b3521b3ef298b0f7b677d9ef3f55f6ecfe6526ad466527de0f799fdf67fbb32d8d30b634e179b3f,0x19b3dd9fffffcce0da1b667332d82c9b11a930b67ef457ecf4de9bd160397ec699467b4f47a336982c766d7723722f4dd9a89e67854c607,0x3ecfa328cde9eabf1d9ab536787f67d19467fef47a33fc58ec167f97ecfa328cffa311a931d98bd37a2bfd7a2c037a65fb3,0x68cff7a05e9b3d60433d604b3eea33d60533f160b376c5fb3c2cfadc8dc8bd3766a27d9e1531a1fde9eabf5d9ab546787f67ef47a33,0x3ef457eef4de9bd11ae17ece8ecdcea6f4ce7cea0bf4ceee2231b8896de9bb2feca9fe1fad1605d3fd6063d3d57f3b2feca9fe1fad1606d3fd607328ec,0x5e9bd37e8da82fd068c0b2ace9b3a5f2fdffd5f1bfac0f7f5820fe8bc1d8f37f63f85feafac117ffff5824ffffcdffb91b91,0x5ff9fe1531c1fdff5600f3fc3fbfffe1fdf5822f802c130057c6b04dc0160a3ac15007408dbcd60b3ac179b8560c3ac190bfdc8dc8be01bf32ab93b8a63c3aa0cb9ac1a,0x1004b277160d80269772c004005cb9b0014515c5839365c583b53fc3eb0782d802aea9f0035602f38a1029dc0f71e6f370bc261ef3ffabe27fd60fb67fdb367f45d6ec79bfb1ff0b6,0x17fea7fbffeb081f6cffffcdffc2ff723722ffcff0a9900feffab0279fe1fdffff0fe00af89609be00b04df5840eb08401c016113a045,0x1dd611cde6b091c2e17f00490f1584a00985e2b099cb00100172e6c2a584eb0a1b00290f9ac2963600a87fb95b91b917c037e655727714c887541b71d181006ac0de7142073b81ee3cde6e1784c3de,0xbffeb0a9fd615beaf95fd1a5bb1e6fec7fc2d9ffa9feffeb085f5858fffff37ff0bfdc8dc8bff3fc2a6483fbfeac11e7f87,0x7dffff0fee00b051d1b2003eb0b1f00585a00af95616ba041dd6174de6b0bdc2e18a4888e98623ac30004b2600985e2b0c5c0379c79a07553261d50720757fd53eba30300d582bf36e42b3340ea1d03abac322f00,0x8802b05145e8e5cd800ad5db9619cd881d561a54ff0fac350b600abcde6e1784c3de7ffd61b3fac377d5f23fa348763cdfd8fe17fabeb055ffffd61c3ffff37,0xff723722ffcff0a9940feffab0679fe1fdffff0feeb04801c01611002be4585af802c2d7d61c395fbcd61cbac3a9b85b3b608024878b68ac3b004d2f149131d30cc5c037,0x338f340caa6543aa0f40caff95e5e00200ac1c517a39736372c3cba9805d49ac3d63600a87f40cb574608e8c1403560efcdb90824d0328740caf379b85e130f799bb3d61f33d61fb3eea33d620337,0x146bacfff0b667f53fdffd611beb0b9fd9fbb3fdf0bfdc8dc8bfecd45033c2a6583fbfeac21d9ab556787f67effb3f79ac167,0x19ef3de6b0e59fbb1f67fb85c31fde7bb27b27ea28a6a43e7de532e1ef6f3f5612ec9ec9fab579dd49f783de63cdf639731616c170bcdfd81,0x593ea1fe7567bfac417f5884feb10dfeea33f7e6fe17fabeb05dffff5874cff7d8ec7fee46e45ff64d450cd930a9980feffab0a7,0x164d5ab4d930fec7d8ffb02c0bcf79ac2479ac2f79ecfe6cffdd8e191e618fef3dd9eb1118b1159ffde53321ef6f3f5616ecfba8c588ccff,0x3de0f7985b0585b059fbb1c2f367fe167d59fb8560c38770ee146d2e1838770c8fd5faffdc44677112e3d779dee753fc3f50b60ffac477,0x30ae8ca5e77b9d43f53fc2b1203feb125eaf57eafd5cba8b9751a87eb782c0fb0379ffffd6253fb67f6cfeb12dfd1af3b1e6fec7c2fac197,0x7fff46d4ffffcdfffadc44697112ebff3fea7f87eaffa32a79ff53fc3f57ffffea1ea1fffd9f876543f50ee1,0xfb8740607c20303e275e6cbca296f32f54ff0fd42b1303feb13670aeac326cbdb2a7f87ea1ba81ff589ccacd95c35e017a885ea2ceacebfecf])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_17 : List (List Nat) := maskRows q37W [1,0,3,2,4,5] [395487,8959,12927,10623,26623,54911,14463,18303,15551,29695,54975,21823,7167,12735,10303,55039,8767,1618335,9599,29567,29631,12287,18047,55103,24511]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_17 : LevelN true q37T 8 q37d8_17 := levelStep_fast (nl := 2728) (nx := q37x7) (deltaRead 879 4 (hExpand q37h8 11 12 2048 4096 [0x1fc2c7661fffd9fff50f567ac4f67ac5067dd467ac51678b058ecff0a0308a0308cebcd9a8a667d4ff0fd67d7561b367f50f567f5,0x1fd9ffd6df96c53cb14a54c347aee83950ca30791a406a8150ee53a4524ad5a8150eed6addab4e816158a746c1a4162a17ca7911aca986cf40aa584854a2ad454caa37e4524b6a054b7ffe01e19e,0x784879080496a054b7f807877a125bfe81520af983ac4c85a8152dfe01e16fff9aeeb358aa64b316762c1ecc4c30791ab338c748d5a75bb5dad5a8144ee058681a40bb332596,0x1b34c38681ace121945559a91092d40a36fff00f0e3c248a10192dfe01e1de8496ff057ce1d626c2dfe01e16fe4261a3cb15884b307962bdbf076e58b02d88182c5976d21424e20e,0x190a5a75b94ed296a0c93a058562d51b069058b65e788cf4164d7090951584c8a49ad41936ff00f0c86e848420e025070496a0c9b7ff807877a125bfe83260afa03ac4e85bfc03c2d,0x1fcf7efeb171d62ebfff3d456cfed40b36fefffeb179eebbfff3fed40b36feffdbeed39ce73b569d6ed76b56b9ce5bff96fcdf,0x1edfff7fffb7f7fedfc7e03f01f80fc2df1684e1385ab4eb5ab5ab4e12c7a361fcbd6527e3fcef73b6b6ff30f3,0x8ff3bdcedfe61e63fc06dffc7ffb7f9879dbfd3e14f853e14f851e8341a3b0b61cc3985da75ad5ad5a75bf7111b5c44bd4f,0xecd157b3ed40b76fecfe8ca7ecfed40b76fece8cfffb7fe8cfe8cb7f67ff6ffed7d9a48b3599934d4f359cf6bffb4adb7,0xffb3ffb358be6bb2cec4326999b986cc66ed1cd7f9d695a776fff9cc2d9fe5ce3cdafedfd9fb5fdbfb3f589ec6bfffb7f,0x16be549146bb25b10cb1826e619466ed1cd28b06bfceed4096776ffe730b67f972a48c34a64d373cd2cf6bd45835fda812edfff67ff38f36bfb7f,0x167ed7f6fecfd62831affffedfdb924545630c56313726998ff38f36bfb5070dbfb3f6be6edc2dc33768e68a3451a3ad3ad29694b4e616cff,0x12e7b773daffedffd9fb5fdbfb3f58a2c6bffffb7f8fe3ff31ff9b5fdb5b7f67e331ff98ffcda,0xff6fecfdaffffb7ff1ffda39aff3ad3adff3872f1fd8d84b6bffffb7f8fefeb18dd6323ffed6a2c5af,0x1b502b5bfb3f7f40baeb195fff561ced7f6fecfdafce6bfceb4eb7fce616cff2daffedffd9fbb1afffedfdaf,0x1b89238d70c897e86b946bffb8a6683aa10333fd523b3b8b198d765cb10c9a768e61b834768b6bfcbb8b19cec36856345b98e665b3d4653115ab0ba47a35a33e6bee07b8cd5c0b3,0x1dafe81a5e67eb0218d7fffecdb33daf952469aec96c432c69a398651a3b45b4a2ddaff2f94e0da1b653985b3fcb952479a53269ea1a5a35ea2ddafe5,0x153361d508cacffe91e8d7f287959fb5fd034bccfd604b1afffd9fb7248d8b68ac6a6e4d3b149211d30ec691e8d7e82094ce07542482099faa48635f476e16e1,0x68ed16d208628d146b2f4104706d0da8208e616c410c53614665d1bba35e8219afd041074104cd5c133fdafe81a5e67eb0298d7fffecdb33e3f8d07f,0x7a0ffd1afebfdeab3f1a0ffd07fe8d7f5fd9fb5fffe3fd07ffd82d16d7f96270da3689c3978fec,0x51a9096d7ffecfe3fbfac6b758d8fffa7bb76b5170d7c14ce8786cfe8c7f40baeb1b5fff561eed6ad69af807833a33dafcb6bfcb739ed,0x2f6b9cccbd9eeccb6bff7c2fecff76235d635ffffb3a33fd1bbb3fff46f2cffa17ec399fe730e67f9ddc44717113053,0x7d9a2b0678502d87fa2c6ea7ffecd19fb3c2816c3fd3fd637b3fa7ffffecfffffa17f6fd97b6b2f58e147b21b21a3df6acb,0x2b1c5b5977ec9aedb23bb4bb72ed3a05d2c8ee8742c8b9511cca898a8552d2f954b7edb2b7ffe1445db4f85951bba5f6e42b57edb2b7f8595357190a5fa5fb7feca9654d605d2d,0xff7eca9ac6ebf6d95bfff65eb1cacbd639d1ec86c868f7dab258e965df6ad3adcbed2edb23b81743a8740bb33599a86b3a5f359dfb6cadffe14fe146ee97db90addf,0x36ff0a70a5fa5fb7fa595358194b7fbf4efdbfd97ac75b258ed65ac98fe855d2f9577edb2b7f85385bf47b21b21a3df6ac8a5914bed5a75a5da5da740ba1d4,0x9d02e8ddd2fb7215cbf6fff0a7f0a5fa5fb7fa5953581b4b7fbf4efdbf9165ac7722cb6d6fd1ecb16c40d2c9db5f2964b1e08b2be52d3adcbed2edb23a05d2c8e,0x7a1d0b22d0f411a263a1574be4f7edb2b7f85151952165421ba97c826fdb656fff0b2a7ab8da4297e97edffb2a5953581d4b7fbf654d637dfb7f596288ed658a2647f58f2eb1e9f,0x3ff3fedb2b7f7e8fffb6758f6fffcffb6cadfdffa3dbeed3cdfdab4eb72fb4bb5ce7cbdce7ce72dffb7ffdff,0x1ff46bcf6feffd1edffc7e83f41fa0fd2df168683ed5a75a5da5da709639d89c397ac98fc7f9dfe76d6dfde9b8ff3,0x37f9dbfbd371fedffc7ffa0dbfbd37b7fbf657fecaff94bff657ca51ef8df1a3dbf9d69769769cc2d97ced87332d65893a265a5fe8c,0x3fdb656fecefb3e97fa33fb6cadfd9fdf67fdbff7d9fdf65bffb3fffb7f])) q37cfg q37l7 q37n7 rfl (by decide +kernel)
def q37d8_18 : List (List Nat) := maskRows q37W [1,0,3,2,4,5,12,11] [3967,72575,41599,50047,54399,220543,12415,11647,100223,100479,9087,72831,255,6783,6015,5247,7807,16255,2687,4991,10623,25471,2431,8575,10367,5759,2943,25983,26239,12159,9855,11903,17791,6271,42623,22911,23167,26751,1919,15743,21119,8831,7551,4031,3775,6847,6079,5311,7871,16319,2751,5055,10687,25535,4543,5823,3007,9407,27839,4287,7359,55487,5567,73407]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_18 : LevelN true q37T 8 q37d8_18 := by apply spFour (ws := spareWitnesses (List.range' 117 64)) 16 <;> decide +kernel
def q37d8_19 : List (List Nat) := maskRows q37W [1,0,3,2,4,5,14,11] [84671,11455,21951,101567,62399,11967,17855,6335,42687,26815,21183,73599,36479,73855,44159,20607,24703,220799,221055,221311,84863,85119,6783,6015,5247,7807,16255,2687,4991,10623,25471,2431,8575,10367,5759,9343,27775,4223,25983,26239,12159,9855,11903,17791,6271,42623,22911,23167,26751,1919,15743,21119,8831,7551,48389439,48612415,88971071,3195711,3206975,192877887,3127615,3129407,3137855,3124287]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_19 : LevelN true q37T 8 q37d8_19 := by apply spFour (ws := spareWitnesses (List.range' 181 64)) 16 <;> decide +kernel
def q37d8_20 : List (List Nat) := maskRows q37W [1,0,3,2,4,5,22,19,13] [10047,21311,51007,9023,11583,55615,23871,35647,85311,53567,42303,13503,11649087,71811647,13439,11599935,8486463,11606079,4918847,15487,32383,5247,9855,21119,50815,4735,17023,20607,8831,18559,46719,62079,55423,8319,51839,52351,24191,19583,23679,12415,3711,207999,62591,31871,31359,42111,17535,14975,13951,54975,59583,12991,44223,25279,15551,32447,5311,9919,21183,50879,4799,17087,20671,18623]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_20 : LevelN true q37T 8 q37d8_20 := by apply spFour (ws := spareWitnesses (List.range' 245 64)) 16 <;> decide +kernel
def q37d8_21 : List (List Nat) := maskRows q37W [1,0,3,2,4,5,9,19] [27839,26047,26303,12223,9919,11967,6335,1983,15807,21183,8895,7615,7103,6725183,6709311,7807,4244287,6694975,2460479,6693439,14053183,2468927,4991,25471,2431,8575,10367,4479,5759,2943,9343,4223,56191,11391,16511,25983,26239,12159,9855,17791,6271,46207,56703,64639,38015,22911,23167,26751,1919,15743,221823,11135,65151,8063,4255551,21410623,4337471,49059647,4299839,64890943,4300607,4458559,193548095,4311871]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_21 : LevelN true q37T 8 q37d8_21 := by apply spFour (ws := spareWitnesses (List.range' 309 64)) 16 <;> decide +kernel
def q37d8_22 : List (List Nat) := maskRows q37W [1,0,3,2,4,5,21,18,10] [129727,50879,4799,17087,20671,8895,255,18623,8383,51903,52415,24255,19647,35519,12479,45759,46271,53439,3775,31423,21119,21311,50815,51007,7185983,4735,4927,4021823,17023,7152191,22760511,57990719,17939007,20607,17846335,7617087,53523007,8831,41599,45183,18559,55423,51839,52351,24191,19583,23679,12415,3711,221311,63103,25727,31359,42111,17535,14975,34623,27455,18751,52031,52543,24383,19775,23871]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_22 : LevelN true q37T 8 q37d8_22 := by apply spFour (ws := spareWitnesses (List.range' 373 64)) 16 <;> decide +kernel
def q37d8_23 : List (List Nat) := maskRows q37W [1,0,3,2,4,5,15,10] [6335,1983,15807,21183,8895,7615,8059455,8052031,11391,24703,25983,26239,12159,9855,15743,222591,222847,65407,65663,25431359,31451711,8501311,8523327,5381695,5372735,1575231,1574207,1571647,1570367]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l8_23 : LevelN true q37T 8 q37d8_23 := by apply spFour (ws := spareWitnesses (List.range' 437 29)) 8 <;> decide +kernel
def q37d8 := ((((q37d8_0 ++ (q37d8_1 ++ q37d8_2)) ++ (q37d8_3 ++ (q37d8_4 ++ q37d8_5))) ++ ((q37d8_6 ++ (q37d8_7 ++ q37d8_8)) ++ (q37d8_9 ++ (q37d8_10 ++ q37d8_11)))) ++ (((q37d8_12 ++ (q37d8_13 ++ q37d8_14)) ++ (q37d8_15 ++ (q37d8_16 ++ q37d8_17))) ++ ((q37d8_18 ++ (q37d8_19 ++ q37d8_20)) ++ (q37d8_21 ++ (q37d8_22 ++ q37d8_23)))))
theorem q37l8 : LevelN true q37T 8 q37d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append q37l8_0 (LevelN_append q37l8_1 q37l8_2)) (LevelN_append q37l8_3 (LevelN_append q37l8_4 q37l8_5))) (LevelN_append (LevelN_append q37l8_6 (LevelN_append q37l8_7 q37l8_8)) (LevelN_append q37l8_9 (LevelN_append q37l8_10 q37l8_11)))) (LevelN_append (LevelN_append (LevelN_append q37l8_12 (LevelN_append q37l8_13 q37l8_14)) (LevelN_append q37l8_15 (LevelN_append q37l8_16 q37l8_17))) (LevelN_append (LevelN_append q37l8_18 (LevelN_append q37l8_19 q37l8_20)) (LevelN_append q37l8_21 (LevelN_append q37l8_22 q37l8_23)))))
def q37x8 := toC16 q37d8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37n8 : 949 = q37d8.length := by
  simp only [q37d8,List.length_append,q37d8_0,q37d8_1,q37d8_2,q37d8_3,q37d8_4,q37d8_5,q37d8_6,q37d8_7,q37d8_8,q37d8_9,q37d8_10,q37d8_11,q37d8_12,q37d8_13,q37d8_14,q37d8_15,q37d8_16,q37d8_17,q37d8_18,q37d8_19,q37d8_20,q37d8_21,q37d8_22,q37d8_23,wireMaskSize,wireBankSize] <;> rfl
def q37h9 : Array Nat := #[4383,21155,33447,49711,12979,29493,17207,70331,58047,463,8915,37717,54230,99287,41691,25311,8388991]
def q37d9_0 : List (List Nat) := maskRows q37W [1,0,3,2,5,4] [895,831,1023,959,1727,1535,1343,1983,4095,703,1279,2687,543,6399,639,607,2175,2623,1151,1471,767,2367,6975,1087,6527,6591,3071,2495,3007,4479,1599,10687]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l9_0 : LevelN true q37T 9 q37d9_0 := levelStep_fast (nl := 949) (nx := q37x8) (deltaRead 466 0 (hExpand q37h9 7 11 128 2048 [0xf0b249270b670ba70be70c270c578652b9825afc338b307aee1a5b86b6c1ebb046fe1b49386f30471e70e24e1667533ad9d7e1cf0eb877c3ce1ef0fa70fe710307b3883c42983dc11f10f8898239c45e2349304a60f788fc48c1ee08f893c4ac11f12f899c4de2760f789fc50,0x707b8239c51e294c11e0f78a7c54c1ee08f8abc56c11e0f660f7047c38cf2e79b8af38b138b19d8cf9f1678b5c5be2e71778bdc5fe30607a71864c0f60a24c14715f3ab9f2e31718f8c9c65e33719f058607a4c0f60a24c1471a249c699c6a9271ae71b2bf1b671ba60b2be07a38e37da4b4,0xe079d8288f38e12493050fe38f1cb8e7c74c0f4981ec144e3ac9828c0f4e3b607b051260a303d303d828e166752715f3e538ef38f138f338f5305f5f8f738f938fb5f072ee3f5b8ff6c1cbb06cfe404e40cc1b3f8599d4e2be7ca49c82e41f21390bc86e43f2239138399c8a,0x1e45cc1ce0db919c8dc1b4e474e47f24392382f3073c92e49e0e706dc94e4ae0db92dc97e4c7267073c9ae4de0e706d3939c9d9836c1cf27b93f839c1b7283943836c1ccc1ce0db8b19f3d0de75b3afa1ae5149394724e522f296be09ebf2997038e92d394f6c0e4718267c926099f9d6cebf1633e7a24,0x3a25d134e544e54f2ab9573959395b81c9cae930398269304dcafe5849cb1982730392607304d2609b965cb39cb4c0e4981cc134e5ac9826c0e4e5b607304d2609b0393039826e5bc94cecf2e253439cb994928b54a4a968e4da964ba8f,0xd25251fc39e2cf20b479cba9396fa56a696aae5df2f2ac26c49309b4414272f797d2954c51d584d4984da20a1552aa2689a4a129526ac26d1050414e1d716b907ca8e5d69834c2c9cbf9cbfd2de9ab981cc1e61730db9cc4,0xf31637846e63731f08dcc861cc9e654668019a31e65ce66733714837ccee67b7846e68734708ccd2be9a79a4ce69b1b646e3308d19cd48ce6aab2735a315b8e1966e5a31d8468f1939af2463dbe6c7365bc23736b9b78466f9b8de11b96fa56,0xc6676f9bb19a1ee6f4669a63179bf2464e70458c7376659b731fce1923261163ce1df16f909a3de5be9599a69e7149ce3e7273979ccdce73f3a237845e74f3ab08b2309cebe764c3b0df3b79dcde1179dfcf0c22f3c59cf2636c6d9845,0xc673ce31be7a73d5bc22f3db9ef8456f9f0de11797fa6ad405345dcf994d0273ea534b5a7da2d5292a5a3932d2964c7147d25251fc3ce2e72179534d2d72ff4d5ce2d466a36ae7df3f2ac24c493093441439fbcfea55cffc85d584949849,0x68828554aa899489a4a129526ac24d10504145228575aeb142284501cb65072bd4bc501e70f78bbc86e5555cc0e71d4b14030a92b130a97,0x40aba01d01a940c2a5630a970140aab55854b812ea0005c0e1f679f8bdc87e55e8fb977cc1e7273ed7554bd028a018299d03e824c14dfa0bd06bf41fa11d09e852f42e60b17059d0cafd0dd02e0b2bf43a60a7a1fd10,0xe0a6fd11e895d6744fa2917a2b3a2da73e8bea67a313053d19e8d60a6f3a37d1c97e816a9755cbd1d8b3052b78b2f8298e3a3d6e8fcb4c14baf1e748274864977de60a6ea182fafd229d23d10f492bf4974bbd269d27d4274a2740b55d3096e,0x7a536e955b096ebbfa573a592efe1fe7a38bfc88e5668ff979cc2e72f3f14e816ab962e12e74b7a5d30977e97f4c2fd31e994e99af4d305eb84be9af4db0977e9bf4e2ebd39e9d2e12fa77d3cc25de74f7a7d2ebd3f5c25add6e4c25dd4d64a8575aeb14,0x48a114072968a03857add41fc40e30722795b5730f9cd52806b3170a32b130a3702aea07506a52286146b1851b80a045aab55851b812ea4500,0x1ba85c0711c000000000067a73e9a27d20698b4d7a8ed4feaaf55facdd6be0ae4c15c924982d3057260ae49305724982b24c15f1078c3c8ae5727989ce74d6e81f4b6b380b380,0x896849d42ea1a6b751321959c05a580225a126049359c05a5802263444b80b2d816d12d09716d6eb80b3ec12cf7058258258,0x4960965b4b02baceb3ed2c0fe2167d7917a414f3179d09add04e975670059c096849d45ea326b751f08159c16759c25a126049359c16759c263444b82ceb38,0xa5a12e0b382ce0b4b4b4b4b4b4b4b60df3d59f6d14690b4c7a6cd47ea83559ab0d676b6306f260de4924c2018379306f249837924c1b9260df8879f7e46690d1cc6e74a2fd05e97df09dade68d84e139e04,0x2f004752222fd49c725f09cd184e791e1d4a88d0623477d4b97c07a2e869184e7811e888d3ca353c8976af84e791e17546b06eb80f8f23c1a74722c8735691e6c75e08,0x73c7223447d4c88d2fa2235148975c07c46b2eea87356459a73f63afe2267e391ba444731f9d48bf41ba617c2beb7da3615857786c75e08ea6c45fa9d8e5be15da30aef023ef80f45d0d230aef023eed5f0aef,0x408f00a6767a9f3aa129a2ecf5f18b453cafa6993991a90d48d2ae83f4c6ac216b8126c2f085441492524a2d55e95ea5a3932d2964c7147d25251fd519366fb38a6ceaa9867ab0849308544142a,0x194955132913494949252a4d5812a20a0829c45e31f23b961cbd61cfdea94668019a1eea9ce807423a65d406f5c3d42ea2ec31bc20f523a9b841ea8ed07684c9d549d54d9ded43aab30ba37d56eabb7841eac7567082cd9ced3fab4ceadb1b636cc20c,0x16757233abb5d93abd195db8e1966e5a31d8418f193abf2463dbeb07585bc20f58bac78416e378416676e4668c64d9bece23369f18b257195fac91631cdd9966dcc7f59648c98328f388dc64,0x7455a45e5f699586a4b9fdd01e84eb3fa82deb8ba87d46d86b7832d8f6cc7065b37d9c3369fd66924c1a0df59fad0de0cbad3d6ac1975ad93ad918db237198328c9d6d9231beb775bdbc1975c3ae38326e37832a6873ae529a04eb9ceaa6d436c94d9d6d8e95ea949557,0x34726d4b25d47d25251f9ece32f23f48d4e64f3ae95742ba675614b5c69361d852a20a1b3aeaa6d43acdb6edb7d530ab561492614a8828554aa89a269284a549ab02544141051422c533dbc66e4872c6a,0x3ccce7654a061a35c958d87e1a2e0570508a12b82b96ca0e57add41f575576e1557000c345630d170140aab55812b812ea0005c0cf7719f923a47,0xe99b99ba93e7faf42f563d345d6cc9d74d02f5d7443260bb5cbd44ea3ec4305d7ea4f53afb43da8edc77055c0000c1775dbaef82ebf5e3af3759245926d526dfe4c174982ebc925eb82f5e9705cb78b2f82e775eedd7cb60b9d7,0x17f5f675fa5df7982ebf11f3f3c92d242799dced4d6e87f4d6b380b3ad2c0112d093aadd674d6ebb639ab380b38012d0930249ace2ce0b4b0044c68897016af60,0xd7b44b425c59c059f60967d82582382c12c12cb6af6af65759d67da581fc48cfd724f4929e67f3b935ba21d36ace02ce4b424eabf5a135baef8ccace0b38,0x8968498124d670167263444b8b3812d097167071273f7c94d25239a1cef45fa23d37be1635ccd1b11c2c3cd8fbc3aff11a0c4688fb0111d58eb4a2fd78c73df0b0d18587811e017c07a2e8,0x5a46161e047a2236b48dc0a25dabe161e047deba37417af80f8f01a722c8735679bb44678fb0311a3bec147823680888db6225d701f5d15eea87356459a73f768fe2567f392ba4b473479e08,0x37e8974e2f850d73b46c4b0a0f03664f47567ad48bf5e71617c28346141e1bb4785f01e8ba1a46141e047ddabe141e4780478712f8e3c96e5928458a539a5cf1a29ab350c2ceba126c4f0b370,0x2285758b5e9d5aeb5d14dc728616526166e02914072968a03857add41eb140289a26e04ba8001703899c72e4bf2cea6152f44fa72b54,0x1669cd9a84aa37ae9c091b146ef80f2f56d1186dcaa5dc7e1756aaecdaa32bd51bc090ddf01e5d778cb545006d8db2f1954655bc4de5ae0495b5baddb732cdd98ebc78c954918fbe03db,0x37a6977b0729a99ec24a57929b7f95d42ade5ca3936a592ebbe9292efe26f1cf931a4ca734f9e545e8a6ad3a74badac2b6ba926c570ad7417a6d17ab7d6cdb9d17721b91c2aae1570ac930ad741752ade5ac5a2689bc,0x1a12ea95c092dd6e20ba84508a15d6bac537b0a0396ca0e57a978a03ce2771d3933cb4a9854a037aebac6c59bb81530a9406eb0ddc0,0x2a01bdb56d8db2e32f18a0005c0])) q37cfg q37l8 q37n8 rfl (by decide +kernel)
def q37d9_1 : List (List Nat) := maskRows q37W [1,0,3,2,4,5] [5759,5823,1183,6719,511,479,3967,5311,2239,1919,1791]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l9_1 : LevelN true q37T 9 q37d9_1 := levelStep_fast (nl := 949) (nx := q37x8) (deltaRead 993 4 (hExpand q37h9 7 11 128 2048 [0xf13f423c9ad26a59a6f6275435ba33d3bace02ceb4b0044b424da330dba26b6e6314b59c59c169600896848c4b1c059c0098c6a31c59c165b02da25a,0x897167167058796024b3ec12c12c12c11c165b4b02baceb3ed2c0fe28684b937a4ea37a706e9aa2aba35d3ca9c059d4414368ed9b75a55b99c5354e,0x2059d44141ba36e0b3829284a380a20a380cf7e84f457a4f781a67d38ea535477d5beb42f83fd766bdb601b17c1fbc0da46d4b6edb83bee6b0c77c1fee9f76183f791e00005f799bdcbe0ff7cfbf2,0x1c1fde5f07fc51e3af27396b4614bf46fa7b76f5dad1b186de052334f2cd455253692c36ef4bee6f19b76da1b78148cdad336d9497651946518f023c02ed5db7817566f3d8b48f,0x40a399663a9679bfadfa534bfd8594d4f761a53681d8794dc0f6223c2eb54a6f6aeb47356a59a73f7f4fe29685393ba50a73539e74bf473a7d7c156bb9a363382a786c89fb33794da5f573adbb79a5f73983abe0a9a3054f0,0x776afddf3cbd54bd1aa25e01bfa785dabe049e11f1e011f82a79249248f0924c154982acf86857459a51d3469cb52baa4d56eae35a3adbc156bbf5efb01d8d60ab695b4cda9ede36f5b84dc4ee7707460ab751bb1c156f1f79bbdd,0x1df160ab7d1bf3c151260ab8a7a16e4f69493cd8e7a257a3bab9e9faeb71c059d696009768ba7ac1d6e4af5eb1ccae02ceb57b057b4bb45d702495716705a58025f7ead1c12bb805,0x2e005baddc2b80b3ec12cf508a1142bad758a1142380572bd6ea0fe2a71db93fcb6ab9b3cf5a94d5d28380b3ae055d61eb7d4a038,0x42e0280e02e0704eee0570280e038aba17e50694d1cdae7b216fabbbadf0c1af068d8de181e6c95e170d60df597711d62eb8216fb9ebadf0c0d1860781bbf7debdf7417af7,0x45b8a8691812781c017dc379f7ded5c5badde02bc0002eebdaeebd9e28114228575aeb142284782b96ca0e7abf8ada18e50e9511cdb,0xf3dd0a6af1430b7af168d8e616de06cd1e8eb1f5c50a6e7d430b6d185b79bb8782808691812781c027a80f0578047867c7433a2dd2aa39b9cf845f58bad2bb80b39e6c9de16,0x65802236bdb7b45f745877bb80b39e06f01f6960097c07a2ee2ce0781c037da5802380781c247d96c0b68e001ee1ee0])) q37cfg q37l8 q37n8 rfl (by decide +kernel)
def q37d9 := (q37d9_0 ++ q37d9_1)
theorem q37l9 : LevelN true q37T 9 q37d9 := (LevelN_append q37l9_0 q37l9_1)
def q37x9 := toC16 q37d9
theorem q37n9 : 43 = q37d9.length := rfl
def q37h10 : Array Nat := #[8739,12356,581,7223,31]
def q37d10 : List (List Nat) := [[w1,w0,w3,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l10 : LevelN true q37T 10 q37d10 := levelStep_fast (nl := 43) (nx := q37x9) (deltaRead 466 0 (hExpand q37h10 4 5 16 32 [0x7ffcf1eff4531efcc7ecc7b23])) q37cfg q37l9 q37n9 rfl (by decide +kernel)
theorem q37L : LowN true q37R q37T 11 := lowSearch q37B q37l10 (by decide +kernel)

def T_raw : Nat := 3973933190001098510
def wit : Circuit := ⟨[⟨.not, [2]⟩,⟨.or, [1,0]⟩,⟨.and, [1,0]⟩,⟨.and, [4,0]⟩,⟨.or, [5,8]⟩,⟨.and, [10,2]⟩,⟨.or, [11,9]⟩,⟨.or, [12,6]⟩,⟨.and, [12,1]⟩,⟨.not, [14]⟩,⟨.and, [13,7]⟩,⟨.or, [3,16]⟩,⟨.and, [17,15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := T_raw) (Tp := q37T) (V := 13) (p0 := 1) (p1 := 5) (p2 := 13) (p3 := 15) (by decide +kernel) (by decide +kernel) q37B (by change LowN true q37R q37T 11; exact q37L) h hlt
end PEqualNP.Outside.V_meta_128479__k13

theorem PEqualNP.Outside.V_meta_128479__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3973933190001098510 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3973933190001098510 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128479__k13.upper, PEqualNP.Outside.V_meta_128479__k13.lower⟩
