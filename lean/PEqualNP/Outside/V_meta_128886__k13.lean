import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128886__k13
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

def orientTable : Array Nat := #[5792345,5840900,5840965,5849090,5849155,3162185,1581060,7423065,5775961,5841485,5840964,5853250,3710980,1589315,5841420,5840901,1589321,5850201,9977858,7356489,1581129,7389785,5849675,5849091,278533,2463110,1591135,5845060,1590879,271765,270339,5843724,9971716,7356505,5850195,9977923,7938060,5775429,9977922,5850898,5783641,8921689,7688265,1589250,1581125,1589327,279959,10011203,12108363,7938117,5849667,5842948,9979906,3694665,5783619,1589251,5840963,271767,5792281,5840908,11949145,11847811,5843789,5851981,5849602,10011138,5842708,11682841,5844996,7873113,5775449,1590355,1589770,1582100,3162179,5849610,11587586,11847063,284050,279955,7970820,5852003,11682905,11584914,5851723,5850179,12108298,9980491,5842005,5791833,282636,7413764]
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

def w0 : Nat := 14757395258967641292
def w1 : Nat := 12297829382473034410
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18446744069414584320
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18374966859414961920
def w6 : Nat := 3674993371882992384
def w7 : Nat := 4294901760
def w8 : Nat := 18432388630850633676
def w9 : Nat := 18229723555195321596
def w10 : Nat := 4919131752989213764
def w11 : Nat := 3472328296227680304
def w12 : Nat := 17216961135462248174
def w13 : Nat := 18085043209519168250
def w14 : Nat := 18446744072850558156
def w15 : Nat := 5787213827046133840
def w16 : Nat := 868082074056920076
def w17 : Nat := 18084767257870336000
def w18 : Nat := 18446744072277895850
def w19 : Nat := 3435973836
def w20 : Nat := 4042322160
def w21 : Nat := 18446744073456906480
def w22 : Nat := 13889313184910721216
def w23 : Nat := 9838263505978427528
def w24 : Nat := 12249977906276641280
def w25 : Nat := 2863311530
def w26 : Nat := 2459565876494606882
def w27 : Nat := 17578393774649966592
def w28 : Nat := 6124988953138320640
def w29 : Nat := 4278255360
def w30 : Nat := 17940362863843014904
def w31 : Nat := 18446744071705233544
def w32 : Nat := 18014673391583296000
def w33 : Nat := 17577817561837401072
def w34 : Nat := 13902824189954408688
def w35 : Nat := 11574427654092267680
def w36 : Nat := 13474975696904305408
def w37 : Nat := 8102099357864587376
def w38 : Nat := 6148914689804861440
def w39 : Nat := 723401728380766730
def w40 : Nat := 9838263506551089834
def w41 : Nat := 8574984534393648896
def w42 : Nat := 3689348813882916864
def w43 : Nat := 4008636142
def w44 : Nat := 18374966855992357632
def w45 : Nat := 17294086455919964160
def w46 : Nat := 18374966855136706560
def w47 : Nat := 18446744073709486080
def w48 : Nat := 18446744073507373056
def w49 : Nat := 18446744073625272320
def w50 : Nat := 17510262536618963712
def w51 : Nat := 8608349214746279936
def w52 : Nat := 13527612320434006698
def w53 : Nat := 18446727516610621680
def w54 : Nat := 67555025218437360
def w55 : Nat := 15982393049595305420
def w56 : Nat := 12297829379609722880
def w57 : Nat := 4244438268
def w58 : Nat := 18360329937284300492
def w59 : Nat := 8608480565726806016
def w60 : Nat := 14699973487531969536
def w61 : Nat := 3617008641903833650
def w62 : Nat := 67555029245030640
def w63 : Nat := 8594125124872206148
def w64 : Nat := 4210752250
def w65 : Nat := 12297829383618359022
def w66 : Nat := 70369817935872250
def w67 : Nat := 14770906264011328764
def w68 : Nat := 18070969245931993800
def w69 : Nat := 6872211557990727680
def w70 : Nat := 280375465148160
def w71 : Nat := 18082228416801733360
def w72 : Nat := 17207390840222969548
def w73 : Nat := 4539697694678990592
def w74 : Nat := 13455272147882261178
def w75 : Nat := 18446744073423220462
def w76 : Nat := 14757395259540303598
def w77 : Nat := 18446744069616700428
def w78 : Nat := 6148914690950186052
def w79 : Nat := 6148914691152302160
def w80 : Nat := 14468034567615334600
def w81 : Nat := 12587190073825341102
def w82 : Nat := 14757395255531667456
def w83 : Nat := 17361641477096079360
def w84 : Nat := 18446744072648442048
def w85 : Nat := 17577549349719638016
def w86 : Nat := 6076574518398440532
def w87 : Nat := 7378697629483820646
def w88 : Nat := 14482108531202509050
def w89 : Nat := 17564306556793713600
def w90 : Nat := 6148820870539182080
def w91 : Nat := 14757170083281174528
def w92 : Nat := 18442521884381737200
def w93 : Nat := 6510615555426900570
def w94 : Nat := 18378344610675883788
def w95 : Nat := 18216212550151634124
def w96 : Nat := 18446744070762025040
def w97 : Nat := 12297641736783462400
def w98 : Nat := 3472328299461538032
def w99 : Nat := 14757395259776105724
def w100 : Nat := 71776123356119040
def w101 : Nat := 225176545447116
def w102 : Nat := 18442521884633399280
def w103 : Nat := 1080880403494997760
def w104 : Nat := 17651002172490708212
def w105 : Nat := 18394107449893519172
def w106 : Nat := 17072280789786094828
def w107 : Nat := 15914838024376868060
def w108 : Nat := 16927600444109941482
def w109 : Nat := 4340410370284600380
def w110 : Nat := 1085102592318504960
def w111 : Nat := 18446744070559908932
def w112 : Nat := 18229723554993205488
def w113 : Nat := 12297829383820475130
def w114 : Nat := 14757395259823292364
def w115 : Nat := 1012762419733073422
def w116 : Nat := 18446744070223048752
def w117 : Nat := 855651072
def w118 : Nat := 17361641481340517628
def w119 : Nat := 4278124286
def w120 : Nat := 4210688000
def w121 : Nat := 4092788736
def w122 : Nat := 18413248040372076424
def w123 : Nat := 262705969688302
def w124 : Nat := 14902075604643794638
def w125 : Nat := 9857404096456984780
def w126 : Nat := 1224997790627664128
def w127 : Nat := 12731870419501494448
def w128 : Nat := 15987178196928613580
def w129 : Nat := 3674993375305596672
def w130 : Nat := 3689292524041469952
def w131 : Nat := 1085102592520621068
def w132 : Nat := 17361641477904543792
def w133 : Nat := 1085086039514480640
def w134 : Nat := 17361376567808163840
def w135 : Nat := 187647121205930
def w136 : Nat := 18446687779573189836
def w137 : Nat := 18374403900871474942
def w138 : Nat := 17506321826814554866
def w139 : Nat := 10127624197330734220
def w140 : Nat := 5832250510525092080
def w141 : Nat := 17721934948970067440
def w142 : Nat := 18226345803934399728
def w143 : Nat := 12288259087233755784
def w144 : Nat := 6144129543616877892
def w145 : Nat := 3688504376926679856
def w146 : Nat := 14757382013288497344
def w147 : Nat := 16204198715729174752
def w148 : Nat := 2449995581255328256
def w149 : Nat := 11596945995831746800
def w150 : Nat := 17361641481306831610
def w151 : Nat := 3526372316402430192
def w152 : Nat := 17361641480329937088
def w153 : Nat := 3689348814691381296
def w154 : Nat := 14757395255733783564
def w155 : Nat := 17294086456171626240
def w156 : Nat := 18432388629994982604
def w157 : Nat := 12297641736699248640
def w158 : Nat := 5497853135693827148
def w159 : Nat := 18429010879589711808
def w160 : Nat := 14771469222554815742
def w161 : Nat := 18446744073625336570
def w162 : Nat := 17361641478443520080
def w163 : Nat := 18446744073659022588
def w164 : Nat := 12297829381900372104
def w165 : Nat := 18446650250148948650
def w166 : Nat := 275951648832250
def w167 : Nat := 281251638476748
def w168 : Nat := 14757451334060670924
def w169 : Nat := 1157442765409226768
def w170 : Nat := 15046755950319947984
def w171 : Nat := 572662306
def w172 : Nat := 1145324612
def w173 : Nat := 18446744069583014410
def w174 : Nat := 1347440720
def w175 : Nat := 14757395256676992068
def w176 : Nat := 9838263507123752140
def w177 : Nat := 17723342345244569840
def w178 : Nat := 11719107999768421026
def w179 : Nat := 808464432
def w180 : Nat := 9847833801217706154
def w181 : Nat := 18446744070270235392
def w182 : Nat := 12297829380182385186
def w183 : Nat := 18374966859428331468
def w184 : Nat := 14974415777431342284
def w185 : Nat := 4042260480
def w186 : Nat := 252641280
def w187 : Nat := 17506054705618485248
def w188 : Nat := 18446462602943528960
def w189 : Nat := 17361376567723950080
def w190 : Nat := 17361376567606050816
def w191 : Nat := 264913582878960
def w192 : Nat := 14178673876263027908
def w193 : Nat := 18446550907555369040
def w194 : Nat := 4957412933946328268
def w195 : Nat := 18446674533894045888
def w196 : Nat := 922126094231669964
def w197 : Nat := 18084480250975681272
def w198 : Nat := 18446744069987246626
def w199 : Nat := 17216961134889585868
def w200 : Nat := 18085043209350738160
def w201 : Nat := 11574427655439708400
def w202 : Nat := 3038287259199220266
def w203 : Nat := 12153149036796881064
def w204 : Nat := 216176080698999552
def w205 : Nat := 9982943851654580874
def w206 : Nat := 3458817291183992832
def w207 : Nat := 13522827173100698538
def w208 : Nat := 17578661999602102512
def w209 : Nat := 14973571339666640844
def w210 : Nat := 12297829382304604320
def w211 : Nat := 14757395258765525184
def w212 : Nat := 2004287488
def w213 : Nat := 18374123533996261376
def w214 : Nat := 3602934678316659200
def w215 : Nat := 18081952508102574080
def w216 : Nat := 12297829382540406446
def w217 : Nat := 6072070850050544708
def w218 : Nat := 4919131753274430788
def w219 : Nat := 17564038550834380800
def w220 : Nat := 18446612720724707464
def w221 : Nat := 289360691352306692
def w222 : Nat := 18446463633819894000
def w223 : Nat := 3616445683360346672
def w224 : Nat := 18446674740052476144
def w225 : Nat := 17149969068787297792
def w226 : Nat := 18446744072109465760
def w227 : Nat := 18085043205308416000
def w228 : Nat := 18446744072266754560
def w229 : Nat := 5787213829741015280
def w230 : Nat := 3689348814455579170
def w231 : Nat := 17578661995559780352
def w232 : Nat := 17216961134316923562
def w233 : Nat := 18374966858559310848
def w234 : Nat := 13889313185719185648
def w235 : Nat := 18085043208171727530
def w236 : Nat := 723401731075648170
def w237 : Nat := 18229723554386857164
def w238 : Nat := 12297829379778152970
def w239 : Nat := 12659530246579202730
def w240 : Nat := 11574427654260697770
def w241 : Nat := 2863267840
def w242 : Nat := 1431633920
def w243 : Nat := 3435921408
def w244 : Nat := 858980352
def w245 : Nat := 4278190080
def w246 : Nat := 4919131755852525294
def w247 : Nat := 12442509728149187756
def w248 : Nat := 14612714913291487946
def w249 : Nat := 3963228146148325120
def w250 : Nat := 4543075445939912460
def w251 : Nat := 14974415777229226176
def w252 : Nat := 6293499005738876928
def w253 : Nat := 18229723551152999436
def w254 : Nat := 13402917003337972224
def w255 : Nat := 3674993375318966220
def w256 : Nat := 8598779065535889408
def w257 : Nat := 18446744071707461802
def w258 : Nat := 18446744072651587824
def w259 : Nat := 6148820868248567808
def w260 : Nat := 6148820867844341760
def w261 : Nat := 14757170083277832192
def w262 : Nat := 8593993990930694144
def w263 : Nat := 18070693509031526400
def w264 : Nat := 4274847436
def w265 : Nat := 18360049785157451776
def w266 : Nat := 6148914691152281600
def w267 : Nat := 18374966859331010560
def w268 : Nat := 6148914691169124352
def w269 : Nat := 18374966859213570048
def w270 : Nat := 18432388630850568192
def w271 : Nat := 18432388630766419968
def w272 : Nat := 18432388630648455168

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

def q0T : Nat := 5642533481369980494
def q0R : List Nat := [0,1,2]
def q0E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5)]
theorem q0B : baseOK q0T q0R q0E = true := by decide +kernel
def q0Z : List SliceD := []
theorem q0Zok : ∀ a ∈ q0Z, SliceProp true q0R q0T a := sliceEnd
def q0C : List (Nat × List (Nat × Nat × Nat)) := []
def q0t : Tabs := (q0C.map (mkCut true q0Z),[],[[]],[1,2,3,6],[0,4,5,7])
theorem q0tp : TabsP true q0R q0T q0t := mkTabsP (cutsGood q0Zok (by decide +kernel)) (by decide +kernel)
def q0PM : List Nat := [2,4,8,64]
def q0QM : List Nat := [1,16,32,128]
def q0C16 := toC16 q0t.cuts
def q0K16 := toC16 (q0t.kws.map mkKwM)
theorem q0cfg : DagCfg true q0R q0T q0E q0t 0 0 15 4 4 16 4369 65535 q0PM q0QM q0C16 q0K16 := mkDagCfg q0B q0tp (by decide +kernel)
def q0P : List (List Nat) := []
def q0W : Array Nat := #[w1,w0,w2]
def q0d2 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q0l2 : LevelN true q0T 2 q0d2 := levelStep_fast (nl := 0) (nx := []) [] q0cfg (LevelN_nil true q0T 1) rfl rfl (by decide +kernel)
theorem q0L : LowN true q0R q0T 3 := lowSearch q0B q0l2 (by decide +kernel)

def q1T : Nat := 7378697629483820646
def q1R : List Nat := [0,1]
def q1E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3)]
theorem q1B : baseOK q1T q1R q1E = true := by decide +kernel
def q1Z : List SliceD := []
theorem q1Zok : ∀ a ∈ q1Z, SliceProp true q1R q1T a := sliceEnd
def q1C : List (Nat × List (Nat × Nat × Nat)) := []
def q1t : Tabs := (q1C.map (mkCut true q1Z),[],[[]],[1,2],[0,3])
theorem q1tp : TabsP true q1R q1T q1t := mkTabsP (cutsGood q1Zok (by decide +kernel)) (by decide +kernel)
def q1PM : List Nat := [2,4]
def q1QM : List Nat := [1,8]
def q1C16 := toC16 q1t.cuts
def q1K16 := toC16 (q1t.kws.map mkKwM)
theorem q1cfg : DagCfg true q1R q1T q1E q1t 0 0 3 2 2 4 5 15 q1PM q1QM q1C16 q1K16 := mkDagCfg q1B q1tp (by decide +kernel)
def q1P : List (List Nat) := []
def q1W : Array Nat := #[w1,w0]
def q1d2 : List (List Nat) := [[w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q1l2 : LevelN true q1T 2 q1d2 := levelStep_fast (nl := 0) (nx := []) [] q1cfg (LevelN_nil true q1T 1) rfl rfl (by decide +kernel)
theorem q1L : LowN true q1R q1T 3 := lowSearch q1B q1l2 (by decide +kernel)

def q2T : Nat := 5063812098665367110
def q2R : List Nat := [0,1,2]
def q2E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,1,5)]
theorem q2B : baseOK q2T q2R q2E = true := by decide +kernel
theorem q2s0 : SliceProp true q2R q2T (15,3,[0,1],false) := mkSlice (w := 0) q2B q1B q1L (by decide +kernel)
def q2Z : List SliceD := [(15,3,[0,1],false)]
theorem q2Zok : ∀ a ∈ q2Z, SliceProp true q2R q2T a := (sliceCons q2s0 sliceEnd)
def q2C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q2t : Tabs := (q2C.map (mkCut true q2Z),[],[[]],[1,2,6],[0,3,4,5,7])
theorem q2tp : TabsP true q2R q2T q2t := mkTabsP (cutsGood q2Zok (by decide +kernel)) (by decide +kernel)
def q2PM : List Nat := [2,4,64]
def q2QM : List Nat := [1,8,16,32,128]
def q2C16 := toC16 q2t.cuts
def q2K16 := toC16 (q2t.kws.map mkKwM)
theorem q2cfg : DagCfg true q2R q2T q2E q2t 1 1 31 3 5 32 1057 32767 q2PM q2QM q2C16 q2K16 := mkDagCfg q2B q2tp (by decide +kernel)
def q2P : List (List Nat) := [[0]]
def q2W : Array Nat := #[w1,w0,w2]
def q2d3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q2l3 : LevelN true q2T 3 q2d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q2cfg (LevelN_nil true q2T 2) rfl rfl (by decide +kernel)
theorem q2L : LowN true q2R q2T 4 := lowSearch q2B q2l3 (by decide +kernel)

def q3T : Nat := 7957419012188434030
def q3R : List Nat := [0,1,2]
def q3E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,3,7)]
theorem q3B : baseOK q3T q3R q3E = true := by decide +kernel
theorem q3s0 : SliceProp true q3R q3T (240,3,[0,1],false) := mkSlice (w := 4) q3B q1B q1L (by decide +kernel)
def q3Z : List SliceD := [(240,3,[0,1],false)]
theorem q3Zok : ∀ a ∈ q3Z, SliceProp true q3R q3T a := (sliceCons q3s0 sliceEnd)
def q3C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q3t : Tabs := (q3C.map (mkCut true q3Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem q3tp : TabsP true q3R q3T q3t := mkTabsP (cutsGood q3Zok (by decide +kernel)) (by decide +kernel)
def q3PM : List Nat := [2,4,8,32,64]
def q3QM : List Nat := [1,16,128]
def q3C16 := toC16 q3t.cuts
def q3K16 := toC16 (q3t.kws.map mkKwM)
theorem q3cfg : DagCfg true q3R q3T q3E q3t 1 1 7 5 3 8 4681 32767 q3PM q3QM q3C16 q3K16 := mkDagCfg q3B q3tp (by decide +kernel)
def q3P : List (List Nat) := [[0]]
def q3W : Array Nat := #[w1,w0,w2]
def q3d3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q3l3 : LevelN true q3T 3 q3d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q3cfg (LevelN_nil true q3T 2) rfl rfl (by decide +kernel)
theorem q3L : LowN true q3R q3T 4 := lowSearch q3B q3l3 (by decide +kernel)

def q4T : Nat := 4930953882402440302
def q4R : List Nat := [0,1,2,3]
def q4E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,3,7),(3,1,9)]
theorem q4B : baseOK q4T q4R q4E = true := by decide +kernel
theorem q4s0 : SliceProp true q4R q4T (61680,4,[0,1,3],false) := mkSlice (w := 4) q4B q2B q2L (by decide +kernel)
theorem q4s1 : SliceProp true q4R q4T (255,4,[0,1,2],false) := mkSlice (w := 0) q4B q3B q3L (by decide +kernel)
def q4Z : List SliceD := [(61680,4,[0,1,3],false),(255,4,[0,1,2],false)]
theorem q4Zok : ∀ a ∈ q4Z, SliceProp true q4R q4T a := (sliceCons q4s0 (sliceCons q4s1 sliceEnd))
def q4C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q4t : Tabs := (q4C.map (mkCut true q4Z),[],[[]],[1,2,3,5,6,10,14],[0,4,7,8,9,11,12,13,15])
theorem q4tp : TabsP true q4R q4T q4t := mkTabsP (cutsGood q4Zok (by decide +kernel)) (by decide +kernel)
def q4PM : List Nat := [2,4,8,32,64,1024,16384]
def q4QM : List Nat := [1,16,128,256,512,2048,4096,8192,32768]
def q4C16 := toC16 q4t.cuts
def q4K16 := toC16 (q4t.kws.map mkKwM)
theorem q4cfg : DagCfg true q4R q4T q4E q4t 2 2 511 7 9 512 18049651735527937 9223372036854775807 q4PM q4QM q4C16 q4K16 := mkDagCfg q4B q4tp (by decide +kernel)
def q4P : List (List Nat) := [[0,1]]
def q4W : Array Nat := #[w1,w0,w2,w5]
def q4d4 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q4l4 : LevelN true q4T 4 q4d4 := levelStep_fast (nl := 0) (nx := []) [0,0,1,1,0,0,0,0] q4cfg (LevelN_nil true q4T 3) rfl rfl (by decide +kernel)
theorem q4L : LowN true q4R q4T 5 := lowSearch q4B q4l4 (by decide +kernel)

def q5T : Nat := 3327647950551526958
def q5R : List Nat := [0,1,2]
def q5E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6)]
theorem q5B : baseOK q5T q5R q5E = true := by decide +kernel
def q5Z : List SliceD := []
theorem q5Zok : ∀ a ∈ q5Z, SliceProp true q5R q5T a := sliceEnd
def q5C : List (Nat × List (Nat × Nat × Nat)) := []
def q5t : Tabs := (q5C.map (mkCut true q5Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem q5tp : TabsP true q5R q5T q5t := mkTabsP (cutsGood q5Zok (by decide +kernel)) (by decide +kernel)
def q5PM : List Nat := [2,4,8,32]
def q5QM : List Nat := [1,16,64,128]
def q5C16 := toC16 q5t.cuts
def q5K16 := toC16 (q5t.kws.map mkKwM)
theorem q5cfg : DagCfg true q5R q5T q5E q5t 0 0 15 4 4 16 4369 65535 q5PM q5QM q5C16 q5K16 := mkDagCfg q5B q5tp (by decide +kernel)
def q5P : List (List Nat) := []
def q5W : Array Nat := #[w1,w0,w2]
def q5d2 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q5l2 : LevelN true q5T 2 q5d2 := levelStep_fast (nl := 0) (nx := []) [] q5cfg (LevelN_nil true q5T 1) rfl rfl (by decide +kernel)
theorem q5L : LowN true q5R q5T 3 := lowSearch q5B q5l2 (by decide +kernel)

def q6T : Nat := 12948046500200494
def q6R : List Nat := [0,1,2,3]
def q6E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6),(3,1,9)]
theorem q6B : baseOK q6T q6R q6E = true := by decide +kernel
def q6Z : List SliceD := []
theorem q6Zok : ∀ a ∈ q6Z, SliceProp true q6R q6T a := sliceEnd
def q6C : List (Nat × List (Nat × Nat × Nat)) := []
def q6t : Tabs := (q6C.map (mkCut true q6Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
theorem q6tp : TabsP true q6R q6T q6t := mkTabsP (cutsGood q6Zok (by decide +kernel)) (by decide +kernel)
def q6PM : List Nat := [2,4,8,32]
def q6QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def q6C16 := toC16 q6t.cuts
def q6K16 := toC16 (q6t.kws.map mkKwM)
theorem q6cfg : DagCfg true q6R q6T q6E q6t 0 0 4095 4 12 4096 68736258049 281474976710655 q6PM q6QM q6C16 q6K16 := mkDagCfg q6B q6tp (by decide +kernel)
def q6P : List (List Nat) := []
def q6W : Array Nat := #[w1,w0,w2,w5]
def q6d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q6l3 : LevelN true q6T 3 q6d3 := levelStep_fast (nl := 0) (nx := []) [] q6cfg (LevelN_nil true q6T 2) rfl rfl (by decide +kernel)
theorem q6L : LowN true q6R q6T 4 := lowSearch q6B q6l3 (by decide +kernel)

def q7T : Nat := 355226840940283118
def q7R : List Nat := [0,1,2,3]
def q7E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,10,14),(3,1,9)]
theorem q7B : baseOK q7T q7R q7E = true := by decide +kernel
def q7Z : List SliceD := []
theorem q7Zok : ∀ a ∈ q7Z, SliceProp true q7R q7T a := sliceEnd
def q7C : List (Nat × List (Nat × Nat × Nat)) := []
def q7t : Tabs := (q7C.map (mkCut true q7Z),[],[[]],[1,2,3,5,6,7,10],[0,4,8,9,11,12,13,14,15])
theorem q7tp : TabsP true q7R q7T q7t := mkTabsP (cutsGood q7Zok (by decide +kernel)) (by decide +kernel)
def q7PM : List Nat := [2,4,8,32,64,128,1024]
def q7QM : List Nat := [1,16,256,512,2048,4096,8192,16384,32768]
def q7C16 := toC16 q7t.cuts
def q7K16 := toC16 (q7t.kws.map mkKwM)
theorem q7cfg : DagCfg true q7R q7T q7E q7t 0 0 511 7 9 512 18049651735527937 9223372036854775807 q7PM q7QM q7C16 q7K16 := mkDagCfg q7B q7tp (by decide +kernel)
def q7P : List (List Nat) := []
def q7W : Array Nat := #[w1,w0,w2,w5]
def q7d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q7l3 : LevelN true q7T 3 q7d3 := levelStep_fast (nl := 0) (nx := []) [] q7cfg (LevelN_nil true q7T 2) rfl rfl (by decide +kernel)
theorem q7L : LowN true q7R q7T 4 := lowSearch q7B q7l3 (by decide +kernel)

def q8T : Nat := 2748926567846913574
def q8R : List Nat := [0,1,2]
def q8E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,2,6)]
theorem q8B : baseOK q8T q8R q8E = true := by decide +kernel
theorem q8s0 : SliceProp true q8R q8T (15,3,[0,1],false) := mkSlice (w := 0) q8B q1B q1L (by decide +kernel)
def q8Z : List SliceD := [(15,3,[0,1],false)]
theorem q8Zok : ∀ a ∈ q8Z, SliceProp true q8R q8T a := (sliceCons q8s0 sliceEnd)
def q8C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q8t : Tabs := (q8C.map (mkCut true q8Z),[],[[]],[1,2,5],[0,3,4,6,7])
theorem q8tp : TabsP true q8R q8T q8t := mkTabsP (cutsGood q8Zok (by decide +kernel)) (by decide +kernel)
def q8PM : List Nat := [2,4,32]
def q8QM : List Nat := [1,8,16,64,128]
def q8C16 := toC16 q8t.cuts
def q8K16 := toC16 (q8t.kws.map mkKwM)
theorem q8cfg : DagCfg true q8R q8T q8E q8t 1 1 31 3 5 32 1057 32767 q8PM q8QM q8C16 q8K16 := mkDagCfg q8B q8tp (by decide +kernel)
def q8P : List (List Nat) := [[0]]
def q8W : Array Nat := #[w1,w0,w2]
def q8d3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q8l3 : LevelN true q8T 3 q8d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q8cfg (LevelN_nil true q8T 2) rfl rfl (by decide +kernel)
theorem q8L : LowN true q8R q8T 4 := lowSearch q8B q8l3 (by decide +kernel)

def q9T : Nat := 2805222422195611374
def q9R : List Nat := [0,1,2,3]
def q9E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,10,14),(3,3,11)]
theorem q9B : baseOK q9T q9R q9E = true := by decide +kernel
theorem q9s0 : SliceProp true q9R q9T (3855,4,[0,1,3],false) := mkSlice (w := 0) q9B q3B q3L (by decide +kernel)
theorem q9s1 : SliceProp true q9R q9T (65280,4,[0,1,2],false) := mkSlice (w := 8) q9B q8B q8L (by decide +kernel)
def q9Z : List SliceD := [(3855,4,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem q9Zok : ∀ a ∈ q9Z, SliceProp true q9R q9T a := (sliceCons q9s0 (sliceCons q9s1 sliceEnd))
def q9C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q9t : Tabs := (q9C.map (mkCut true q9Z),[],[[]],[1,2,3,5,6,7,9,10,13],[0,4,8,11,12,14,15])
theorem q9tp : TabsP true q9R q9T q9t := mkTabsP (cutsGood q9Zok (by decide +kernel)) (by decide +kernel)
def q9PM : List Nat := [2,4,8,32,64,128,512,1024,8192]
def q9QM : List Nat := [1,16,256,2048,4096,16384,32768]
def q9C16 := toC16 q9t.cuts
def q9K16 := toC16 (q9t.kws.map mkKwM)
theorem q9cfg : DagCfg true q9R q9T q9E q9t 2 2 127 9 7 128 72624976668147841 9223372036854775807 q9PM q9QM q9C16 q9K16 := mkDagCfg q9B q9tp (by decide +kernel)
def q9P : List (List Nat) := [[0,1]]
def q9W : Array Nat := #[w1,w0,w2,w5]
def q9d4 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q9l4 : LevelN true q9T 4 q9d4 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0,1,1,0,0] q9cfg (LevelN_nil true q9T 3) rfl rfl (by decide +kernel)
theorem q9L : LowN true q9R q9T 5 := lowSearch q9B q9l4 (by decide +kernel)

def q10T : Nat := 298930986591585318
def q10R : List Nat := [0,1,2,3]
def q10E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,2,6),(3,1,9)]
theorem q10B : baseOK q10T q10R q10E = true := by decide +kernel
theorem q10s0 : SliceProp true q10R q10T (3855,4,[0,1,3],false) := mkSlice (w := 0) q10B q2B q2L (by decide +kernel)
theorem q10s1 : SliceProp true q10R q10T (255,4,[0,1,2],false) := mkSlice (w := 0) q10B q8B q8L (by decide +kernel)
def q10Z : List SliceD := [(3855,4,[0,1,3],false),(255,4,[0,1,2],false)]
theorem q10Zok : ∀ a ∈ q10Z, SliceProp true q10R q10T a := (sliceCons q10s0 (sliceCons q10s1 sliceEnd))
def q10C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q10t : Tabs := (q10C.map (mkCut true q10Z),[],[[]],[1,2,5,10],[0,3,4,6,7,8,9,11,12,13,14,15])
theorem q10tp : TabsP true q10R q10T q10t := mkTabsP (cutsGood q10Zok (by decide +kernel)) (by decide +kernel)
def q10PM : List Nat := [2,4,32,1024]
def q10QM : List Nat := [1,8,16,64,128,256,512,2048,4096,8192,16384,32768]
def q10C16 := toC16 q10t.cuts
def q10K16 := toC16 (q10t.kws.map mkKwM)
theorem q10cfg : DagCfg true q10R q10T q10E q10t 2 2 4095 4 12 4096 68736258049 281474976710655 q10PM q10QM q10C16 q10K16 := mkDagCfg q10B q10tp (by decide +kernel)
def q10P : List (List Nat) := [[0,1]]
def q10W : Array Nat := #[w1,w0,w2,w5]
def q10d4 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q10l4 : LevelN true q10T 4 q10d4 := levelStep_fast (nl := 0) (nx := []) [0,0,1,1,0,0,1,1] q10cfg (LevelN_nil true q10T 3) rfl rfl (by decide +kernel)
theorem q10L : LowN true q10R q10T 5 := lowSearch q10B q10l4 (by decide +kernel)

def q11T : Nat := 289399079770007278
def q11R : List Nat := [0,1,2,3,4]
def q11E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,10,14),(3,3,11),(4,1,17)]
theorem q11B : baseOK q11T q11R q11E = true := by decide +kernel
theorem q11s0 : SliceProp true q11R q11T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) q11B q4B q4L (by decide +kernel)
theorem q11s1 : SliceProp true q11R q11T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) q11B q10B q10L (by decide +kernel)
def q11Z : List SliceD := [(252645135,5,[0,1,3,4],false),(4278255360,5,[0,1,2,4],false)]
theorem q11Zok : ∀ a ∈ q11Z, SliceProp true q11R q11T a := (sliceCons q11s0 (sliceCons q11s1 sliceEnd))
def q11C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q11t : Tabs := (q11C.map (mkCut true q11Z),[],[[]],[1,2,3,5,6,7,9,10,13,18,26],[0,4,8,11,12,14,15,16,17,19,20,21,22,23,24,25,27,28,29,30,31])
theorem q11tp : TabsP true q11R q11T q11t := mkTabsP (cutsGood q11Zok (by decide +kernel)) (by decide +kernel)
def q11PM : List Nat := [2,4,8,32,64,128,512,1024,8192,262144,67108864]
def q11QM : List Nat := [1,16,256,2048,4096,16384,32768,65536,131072,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728,268435456,536870912,1073741824,2147483648]
def q11C16 := toC16 q11t.cuts
def q11K16 := toC16 (q11t.kws.map mkKwM)
theorem q11cfg : DagCfg true q11R q11T q11E q11t 2 2 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) q11PM q11QM q11C16 q11K16 := mkDagCfg q11B q11tp (by decide +kernel)
def q11P : List (List Nat) := [[0,1]]
def q11W : Array Nat := #[w1,w0,w2,w5,w4]
def q11d5 : List (List Nat) := [[w1,w0,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q11l5 : LevelN true q11T 5 q11d5 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0,1,1,1,1] q11cfg (LevelN_nil true q11T 4) rfl rfl (by decide +kernel)
theorem q11L : LowN true q11R q11T 6 := lowSearch q11B q11l5 (by decide +kernel)

def q12T : Nat := 2515861730843304682
def q12R : List Nat := [0,1,2,3]
def q12E : List (Nat × Nat × Nat) := [(0,1,0),(1,6,4),(2,6,2),(3,3,11)]
theorem q12B : baseOK q12T q12R q12E = true := by decide +kernel
def q12Z : List SliceD := []
theorem q12Zok : ∀ a ∈ q12Z, SliceProp true q12R q12T a := sliceEnd
def q12C : List (Nat × List (Nat × Nat × Nat)) := []
def q12t : Tabs := (q12C.map (mkCut true q12Z),[],[[]],[1,3,5,6,7,9,13],[0,2,4,8,10,11,12,14,15])
theorem q12tp : TabsP true q12R q12T q12t := mkTabsP (cutsGood q12Zok (by decide +kernel)) (by decide +kernel)
def q12PM : List Nat := [2,8,32,64,128,512,8192]
def q12QM : List Nat := [1,4,16,256,1024,2048,4096,16384,32768]
def q12C16 := toC16 q12t.cuts
def q12K16 := toC16 (q12t.kws.map mkKwM)
theorem q12cfg : DagCfg true q12R q12T q12E q12t 0 0 511 7 9 512 18049651735527937 9223372036854775807 q12PM q12QM q12C16 q12K16 := mkDagCfg q12B q12tp (by decide +kernel)
def q12P : List (List Nat) := []
def q12W : Array Nat := #[w1,w0,w2,w5]
def q12d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q12l3 : LevelN true q12T 3 q12d3 := levelStep_fast (nl := 0) (nx := []) [] q12cfg (LevelN_nil true q12T 2) rfl rfl (by decide +kernel)
theorem q12L : LowN true q12R q12T 4 := lowSearch q12B q12l3 (by decide +kernel)

def q13T : Nat := 12442509728149187756
def q13R : List Nat := [0,1,2]
def q13E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6)]
theorem q13B : baseOK q13T q13R q13E = true := by decide +kernel
def q13Z : List SliceD := []
theorem q13Zok : ∀ a ∈ q13Z, SliceProp true q13R q13T a := sliceEnd
def q13C : List (Nat × List (Nat × Nat × Nat)) := []
def q13t : Tabs := (q13C.map (mkCut true q13Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem q13tp : TabsP true q13R q13T q13t := mkTabsP (cutsGood q13Zok (by decide +kernel)) (by decide +kernel)
def q13PM : List Nat := [4,8,32,128]
def q13QM : List Nat := [1,2,16,64]
def q13C16 := toC16 q13t.cuts
def q13K16 := toC16 (q13t.kws.map mkKwM)
theorem q13cfg : DagCfg true q13R q13T q13E q13t 0 0 15 4 4 16 4369 65535 q13PM q13QM q13C16 q13K16 := mkDagCfg q13B q13tp (by decide +kernel)
def q13P : List (List Nat) := []
def q13W : Array Nat := #[w1,w0,w2]
def q13d2 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q13l2 : LevelN true q13T 2 q13d2 := levelStep_fast (nl := 0) (nx := []) [] q13cfg (LevelN_nil true q13T 1) rfl rfl (by decide +kernel)
theorem q13L : LowN true q13R q13T 3 := lowSearch q13B q13l2 (by decide +kernel)

def q14T : Nat := 48414434739880108
def q14R : List Nat := [0,1,2,3]
def q14E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6),(3,2,10)]
theorem q14B : baseOK q14T q14R q14E = true := by decide +kernel
def q14Z : List SliceD := []
theorem q14Zok : ∀ a ∈ q14Z, SliceProp true q14R q14T a := sliceEnd
def q14C : List (Nat × List (Nat × Nat × Nat)) := []
def q14t : Tabs := (q14C.map (mkCut true q14Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
theorem q14tp : TabsP true q14R q14T q14t := mkTabsP (cutsGood q14Zok (by decide +kernel)) (by decide +kernel)
def q14PM : List Nat := [4,8,32,128]
def q14QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def q14C16 := toC16 q14t.cuts
def q14K16 := toC16 (q14t.kws.map mkKwM)
theorem q14cfg : DagCfg true q14R q14T q14E q14t 0 0 4095 4 12 4096 68736258049 281474976710655 q14PM q14QM q14C16 q14K16 := mkDagCfg q14B q14tp (by decide +kernel)
def q14P : List (List Nat) := []
def q14W : Array Nat := #[w1,w0,w2,w5]
def q14d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q14l3 : LevelN true q14T 3 q14d3 := levelStep_fast (nl := 0) (nx := []) [] q14cfg (LevelN_nil true q14T 2) rfl rfl (by decide +kernel)
theorem q14L : LowN true q14R q14T 4 := lowSearch q14B q14l3 (by decide +kernel)

def q15T : Nat := 12451517064844979404
def q15R : List Nat := [0,1,2,3]
def q15E : List (Nat × Nat × Nat) := [(0,13,12),(1,2,0),(2,10,14),(3,6,14)]
theorem q15B : baseOK q15T q15R q15E = true := by decide +kernel
theorem q15s0 : SliceProp true q15R q15T (61680,3,[0,1,3],false) := mkSlice (w := 4) q15B q13B q13L (by decide +kernel)
def q15Z : List SliceD := [(61680,3,[0,1,3],false)]
theorem q15Zok : ∀ a ∈ q15Z, SliceProp true q15R q15T a := (sliceCons q15s0 sliceEnd)
def q15C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q15t : Tabs := (q15C.map (mkCut true q15Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
theorem q15tp : TabsP true q15R q15T q15t := mkTabsP (cutsGood q15Zok (by decide +kernel)) (by decide +kernel)
def q15PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def q15QM : List Nat := [1,2,16,32,256,512,4096,16384]
def q15C16 := toC16 q15t.cuts
def q15K16 := toC16 (q15t.kws.map mkKwM)
theorem q15cfg : DagCfg true q15R q15T q15E q15t 1 1 255 8 8 256 72340172838076673 18446744073709551615 q15PM q15QM q15C16 q15K16 := mkDagCfg q15B q15tp (by decide +kernel)
def q15P : List (List Nat) := [[0]]
def q15W : Array Nat := #[w1,w0,w2,w5]
def q15d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q15l3 : LevelN true q15T 3 q15d3 := levelStep_fast (nl := 0) (nx := []) [0] q15cfg (LevelN_nil true q15T 2) rfl rfl (by decide +kernel)
theorem q15L : LowN true q15R q15T 4 := lowSearch q15B q15l3 (by decide +kernel)

def q16T : Nat := 913118757535878316
def q16R : List Nat := [0,1,2,3]
def q16E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6),(3,5,13)]
theorem q16B : baseOK q16T q16R q16E = true := by decide +kernel
theorem q16s0 : SliceProp true q16R q16T (43690,3,[1,2,3],false) := mkSlice (w := 1) q16B q5B q5L (by decide +kernel)
def q16Z : List SliceD := [(43690,3,[1,2,3],false)]
theorem q16Zok : ∀ a ∈ q16Z, SliceProp true q16R q16T a := (sliceCons q16s0 sliceEnd)
def q16C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q16t : Tabs := (q16C.map (mkCut true q16Z),[],[[]],[2,3,5,7,10,11],[0,1,4,6,8,9,12,13,14,15])
theorem q16tp : TabsP true q16R q16T q16t := mkTabsP (cutsGood q16Zok (by decide +kernel)) (by decide +kernel)
def q16PM : List Nat := [4,8,32,128,1024,2048]
def q16QM : List Nat := [1,2,16,64,256,512,4096,8192,16384,32768]
def q16C16 := toC16 q16t.cuts
def q16K16 := toC16 (q16t.kws.map mkKwM)
theorem q16cfg : DagCfg true q16R q16T q16E q16t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 q16PM q16QM q16C16 q16K16 := mkDagCfg q16B q16tp (by decide +kernel)
def q16P : List (List Nat) := [[0]]
def q16W : Array Nat := #[w1,w0,w2,w5]
def q16d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q16l3 : LevelN true q16T 3 q16d3 := levelStep_fast (nl := 0) (nx := []) [0] q16cfg (LevelN_nil true q16T 2) rfl rfl (by decide +kernel)
theorem q16L : LowN true q16R q16T 4 := lowSearch q16B q16l3 (by decide +kernel)

def q17T : Nat := 868258820551126220
def q17R : List Nat := [0,1,2,3,4]
def q17E : List (Nat × Nat × Nat) := [(0,13,12),(1,2,0),(2,10,14),(3,6,14),(4,6,22)]
theorem q17B : baseOK q17T q17R q17E = true := by decide +kernel
theorem q17s0 : SliceProp true q17R q17T (2863311530,4,[1,2,3,4],false) := mkSlice (w := 1) q17B q12B q12L (by decide +kernel)
theorem q17s1 : SliceProp true q17R q17T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) q17B q14B q14L (by decide +kernel)
theorem q17s2 : SliceProp true q17R q17T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) q17B q16B q16L (by decide +kernel)
theorem q17s3 : SliceProp true q17R q17T (65535,4,[0,1,2,3],false) := mkSlice (w := 0) q17B q15B q15L (by decide +kernel)
def q17Z : List SliceD := [(2863311530,4,[1,2,3,4],false),(4042322160,4,[0,1,3,4],false),(4278255360,4,[0,1,2,4],false),(65535,4,[0,1,2,3],false)]
theorem q17Zok : ∀ a ∈ q17Z, SliceProp true q17R q17T a := (sliceCons q17s0 (sliceCons q17s1 (sliceCons q17s2 (sliceCons q17s3 sliceEnd))))
def q17C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def q17t : Tabs := (q17C.map (mkCut true q17Z),[],[[]],[2,3,6,7,10,11,13,15,18,19,26,27],[0,1,4,5,8,9,12,14,16,17,20,21,22,23,24,25,28,29,30,31])
theorem q17tp : TabsP true q17R q17T q17t := mkTabsP (cutsGood q17Zok (by decide +kernel)) (by decide +kernel)
def q17PM : List Nat := [4,8,64,128,1024,2048,8192,32768,262144,524288,67108864,134217728]
def q17QM : List Nat := [1,2,16,32,256,512,4096,16384,65536,131072,1048576,2097152,4194304,8388608,16777216,33554432,268435456,536870912,1073741824,2147483648]
def q17C16 := toC16 q17t.cuts
def q17K16 := toC16 (q17t.kws.map mkKwM)
theorem q17cfg : DagCfg true q17R q17T q17E q17t 4 4 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) q17PM q17QM q17C16 q17K16 := mkDagCfg q17B q17tp (by decide +kernel)
def q17P : List (List Nat) := [[0,1,3,2]]
def q17W : Array Nat := #[w1,w0,w2,w5,w4]
def q17d5 : List (List Nat) := [[w1,w0,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q17l5 : LevelN true q17T 5 q17d5 := levelStep_fast (nl := 0) (nx := []) [0,0,1,1,2,3,0,0,0,0,1,3] q17cfg (LevelN_nil true q17T 4) rfl rfl (by decide +kernel)
theorem q17L : LowN true q17R q17T 6 := lowSearch q17B q17l5 (by decide +kernel)

def q18T : Nat := 10272304543006887566
def q18R : List Nat := [0,1,2]
def q18E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,1,5)]
theorem q18B : baseOK q18T q18R q18E = true := by decide +kernel
def q18Z : List SliceD := []
theorem q18Zok : ∀ a ∈ q18Z, SliceProp true q18R q18T a := sliceEnd
def q18C : List (Nat × List (Nat × Nat × Nat)) := []
def q18t : Tabs := (q18C.map (mkCut true q18Z),[],[[]],[1,2,3,7],[0,4,5,6])
theorem q18tp : TabsP true q18R q18T q18t := mkTabsP (cutsGood q18Zok (by decide +kernel)) (by decide +kernel)
def q18PM : List Nat := [2,4,8,128]
def q18QM : List Nat := [1,16,32,64]
def q18C16 := toC16 q18t.cuts
def q18K16 := toC16 (q18t.kws.map mkKwM)
theorem q18cfg : DagCfg true q18R q18T q18E q18t 0 0 15 4 4 16 4369 65535 q18PM q18QM q18C16 q18K16 := mkDagCfg q18B q18tp (by decide +kernel)
def q18P : List (List Nat) := []
def q18W : Array Nat := #[w1,w0,w2]
def q18d3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q18l3 : LevelN true q18T 3 q18d3 := levelStep_fast (nl := 0) (nx := []) [] q18cfg (LevelN_nil true q18T 2) rfl rfl (by decide +kernel)
theorem q18L : LowN true q18R q18T 4 := lowSearch q18B q18l3 (by decide +kernel)

def q19T : Nat := 9866411433152776428
def q19R : List Nat := [0,1,2,3]
def q19E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,5,1),(3,2,10)]
theorem q19B : baseOK q19T q19R q19E = true := by decide +kernel
theorem q19s0 : SliceProp true q19R q19T (61680,4,[0,1,3],false) := mkSlice (w := 4) q19B q18B q18L (by decide +kernel)
def q19Z : List SliceD := [(61680,4,[0,1,3],false)]
theorem q19Zok : ∀ a ∈ q19Z, SliceProp true q19R q19T a := (sliceCons q19s0 sliceEnd)
def q19C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q19t : Tabs := (q19C.map (mkCut true q19Z),[],[[]],[2,3,5,6,7,11,15],[0,1,4,8,9,10,12,13,14])
theorem q19tp : TabsP true q19R q19T q19t := mkTabsP (cutsGood q19Zok (by decide +kernel)) (by decide +kernel)
def q19PM : List Nat := [4,8,32,64,128,2048,32768]
def q19QM : List Nat := [1,2,16,256,512,1024,4096,8192,16384]
def q19C16 := toC16 q19t.cuts
def q19K16 := toC16 (q19t.kws.map mkKwM)
theorem q19cfg : DagCfg true q19R q19T q19E q19t 1 1 511 7 9 512 18049651735527937 9223372036854775807 q19PM q19QM q19C16 q19K16 := mkDagCfg q19B q19tp (by decide +kernel)
def q19P : List (List Nat) := [[0]]
def q19W : Array Nat := #[w1,w0,w2,w5]
def q19d4 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q19l4 : LevelN true q19T 4 q19d4 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0,0,0] q19cfg (LevelN_nil true q19T 3) rfl rfl (by decide +kernel)
theorem q19L : LowN true q19R q19T 5 := lowSearch q19B q19l4 (by decide +kernel)

def q20T : Nat := 9838373749199006924
def q20R : List Nat := [0,1,2,3,4]
def q20E : List (Nat × Nat × Nat) := [(0,13,12),(1,2,0),(2,13,9),(3,13,5),(4,2,18)]
theorem q20B : baseOK q20T q20R q20E = true := by decide +kernel
theorem q20s0 : SliceProp true q20R q20T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) q20B q19B q19L (by decide +kernel)
theorem q20s1 : SliceProp true q20R q20T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) q20B q19B q19L (by decide +kernel)
def q20Z : List SliceD := [(4042322160,5,[0,1,3,4],false),(4278255360,5,[0,1,2,4],false)]
theorem q20Zok : ∀ a ∈ q20Z, SliceProp true q20R q20T a := (sliceCons q20s0 (sliceCons q20s1 sliceEnd))
def q20C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q20t : Tabs := (q20C.map (mkCut true q20Z),[],[[]],[2,3,6,7,10,11,13,14,15,19,23,27,31],[0,1,4,5,8,9,12,16,17,18,20,21,22,24,25,26,28,29,30])
theorem q20tp : TabsP true q20R q20T q20t := mkTabsP (cutsGood q20Zok (by decide +kernel)) (by decide +kernel)
def q20PM : List Nat := [4,8,64,128,1024,2048,8192,16384,32768,524288,8388608,134217728,2147483648]
def q20QM : List Nat := [1,2,16,32,256,512,4096,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def q20C16 := toC16 q20t.cuts
def q20K16 := toC16 (q20t.kws.map mkKwM)
theorem q20cfg : DagCfg true q20R q20T q20E q20t 2 2 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) q20PM q20QM q20C16 q20K16 := mkDagCfg q20B q20tp (by decide +kernel)
def q20P : List (List Nat) := [[0,1]]
def q20W : Array Nat := #[w1,w0,w2,w5,w4]
def q20d5 : List (List Nat) := [[w1,w0,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q20l5 : LevelN true q20T 5 q20d5 := levelStep_fast (nl := 0) (nx := []) [0,0,1,1,0,0,1,1,0,0,0,0,0,0,0,1,1] q20cfg (LevelN_nil true q20T 4) rfl rfl (by decide +kernel)
theorem q20L : LowN true q20R q20T 6 := lowSearch q20B q20l5 (by decide +kernel)

def q21T : Nat := 8597502876133128016
def q21R : List Nat := [0,1,2,3]
def q21E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,4,0),(3,8,0)]
theorem q21B : baseOK q21T q21R q21E = true := by decide +kernel
def q21Z : List SliceD := []
theorem q21Zok : ∀ a ∈ q21Z, SliceProp true q21R q21T a := sliceEnd
def q21C : List (Nat × List (Nat × Nat × Nat)) := []
def q21t : Tabs := (q21C.map (mkCut true q21Z),[],[[]],[4,6,8,9,10,12,13,14],[0,1,2,3,5,7,11,15])
theorem q21tp : TabsP true q21R q21T q21t := mkTabsP (cutsGood q21Zok (by decide +kernel)) (by decide +kernel)
def q21PM : List Nat := [16,64,256,512,1024,4096,8192,16384]
def q21QM : List Nat := [1,2,4,8,32,128,2048,32768]
def q21C16 := toC16 q21t.cuts
def q21K16 := toC16 (q21t.kws.map mkKwM)
theorem q21cfg : DagCfg true q21R q21T q21E q21t 0 0 255 8 8 256 72340172838076673 18446744073709551615 q21PM q21QM q21C16 q21K16 := mkDagCfg q21B q21tp (by decide +kernel)
def q21P : List (List Nat) := []
def q21W : Array Nat := #[w1,w0,w2,w5]
def q21d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q21l3 : LevelN true q21T 3 q21d3 := levelStep_fast (nl := 0) (nx := []) [] q21cfg (LevelN_nil true q21T 2) rfl rfl (by decide +kernel)
theorem q21L : LowN true q21R q21T 4 := lowSearch q21B q21l3 (by decide +kernel)

def q22T : Nat := 8391460049216894068
def q22R : List Nat := [0,1,2]
def q22E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,4,0)]
theorem q22B : baseOK q22T q22R q22E = true := by decide +kernel
def q22Z : List SliceD := []
theorem q22Zok : ∀ a ∈ q22Z, SliceProp true q22R q22T a := sliceEnd
def q22C : List (Nat × List (Nat × Nat × Nat)) := []
def q22t : Tabs := (q22C.map (mkCut true q22Z),[],[[]],[2,4,5,6],[0,1,3,7])
theorem q22tp : TabsP true q22R q22T q22t := mkTabsP (cutsGood q22Zok (by decide +kernel)) (by decide +kernel)
def q22PM : List Nat := [4,16,32,64]
def q22QM : List Nat := [1,2,8,128]
def q22C16 := toC16 q22t.cuts
def q22K16 := toC16 (q22t.kws.map mkKwM)
theorem q22cfg : DagCfg true q22R q22T q22E q22t 0 0 15 4 4 16 4369 65535 q22PM q22QM q22C16 q22K16 := mkDagCfg q22B q22tp (by decide +kernel)
def q22P : List (List Nat) := []
def q22W : Array Nat := #[w1,w0,w2]
def q22d2 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q22l2 : LevelN true q22T 2 q22d2 := levelStep_fast (nl := 0) (nx := []) [] q22cfg (LevelN_nil true q22T 1) rfl rfl (by decide +kernel)
theorem q22L : LowN true q22R q22T 3 := lowSearch q22B q22l2 (by decide +kernel)

def q23T : Nat := 8382452712521102420
def q23R : List Nat := [0,1,2,3]
def q23E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,4,0),(3,13,5)]
theorem q23B : baseOK q23T q23R q23E = true := by decide +kernel
def q23Z : List SliceD := []
theorem q23Zok : ∀ a ∈ q23Z, SliceProp true q23R q23T a := sliceEnd
def q23C : List (Nat × List (Nat × Nat × Nat)) := []
def q23t : Tabs := (q23C.map (mkCut true q23Z),[],[[]],[2,4,6,10,12,13,14],[0,1,3,5,7,8,9,11,15])
theorem q23tp : TabsP true q23R q23T q23t := mkTabsP (cutsGood q23Zok (by decide +kernel)) (by decide +kernel)
def q23PM : List Nat := [4,16,64,1024,4096,8192,16384]
def q23QM : List Nat := [1,2,8,32,128,256,512,2048,32768]
def q23C16 := toC16 q23t.cuts
def q23K16 := toC16 (q23t.kws.map mkKwM)
theorem q23cfg : DagCfg true q23R q23T q23E q23t 0 0 511 7 9 512 18049651735527937 9223372036854775807 q23PM q23QM q23C16 q23K16 := mkDagCfg q23B q23tp (by decide +kernel)
def q23P : List (List Nat) := []
def q23W : Array Nat := #[w1,w0,w2,w5]
def q23d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q23l3 : LevelN true q23T 3 q23d3 := levelStep_fast (nl := 0) (nx := []) [] q23cfg (LevelN_nil true q23T 2) rfl rfl (by decide +kernel)
theorem q23L : LowN true q23R q23T 4 := lowSearch q23B q23l3 (by decide +kernel)

def q24T : Nat := 8358808453694649344
def q24R : List Nat := [0,1,2,3]
def q24E : List (Nat × Nat × Nat) := [(0,10,11),(1,10,8),(2,12,8),(3,10,2)]
theorem q24B : baseOK q24T q24R q24E = true := by decide +kernel
def q24Z : List SliceD := []
theorem q24Zok : ∀ a ∈ q24Z, SliceProp true q24R q24T a := sliceEnd
def q24C : List (Nat × List (Nat × Nat × Nat)) := []
def q24t : Tabs := (q24C.map (mkCut true q24Z),[],[[]],[10,12,13,14],[0,1,2,3,4,5,6,7,8,9,11,15])
theorem q24tp : TabsP true q24R q24T q24t := mkTabsP (cutsGood q24Zok (by decide +kernel)) (by decide +kernel)
def q24PM : List Nat := [1024,4096,8192,16384]
def q24QM : List Nat := [1,2,4,8,16,32,64,128,256,512,2048,32768]
def q24C16 := toC16 q24t.cuts
def q24K16 := toC16 (q24t.kws.map mkKwM)
theorem q24cfg : DagCfg true q24R q24T q24E q24t 0 0 4095 4 12 4096 68736258049 281474976710655 q24PM q24QM q24C16 q24K16 := mkDagCfg q24B q24tp (by decide +kernel)
def q24P : List (List Nat) := []
def q24W : Array Nat := #[w1,w0,w2,w5]
def q24d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q24l3 : LevelN true q24T 3 q24d3 := levelStep_fast (nl := 0) (nx := []) [] q24cfg (LevelN_nil true q24T 2) rfl rfl (by decide +kernel)
theorem q24L : LowN true q24R q24T 4 := lowSearch q24B q24l3 (by decide +kernel)

def q25T : Nat := 8391424366628590592
def q25R : List Nat := [0,1,2,3,4]
def q25E : List (Nat × Nat × Nat) := [(0,10,11),(1,10,8),(2,12,8),(3,10,2),(4,18,2)]
theorem q25B : baseOK q25T q25R q25E = true := by decide +kernel
theorem q25s0 : SliceProp true q25R q25T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) q25B q21B q21L (by decide +kernel)
theorem q25s1 : SliceProp true q25R q25T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) q25B q24B q24L (by decide +kernel)
theorem q25s2 : SliceProp true q25R q25T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) q25B q23B q23L (by decide +kernel)
def q25Z : List SliceD := [(4042322160,4,[0,1,3,4],false),(16711935,4,[0,1,2,4],false),(4278255360,4,[0,1,2,4],false)]
theorem q25Zok : ∀ a ∈ q25Z, SliceProp true q25R q25T a := (sliceCons q25s0 (sliceCons q25s1 (sliceCons q25s2 sliceEnd)))
def q25C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def q25t : Tabs := (q25C.map (mkCut true q25Z),[],[[]],[10,12,14,18,20,21,22,26,28,29,30],[0,1,2,3,4,5,6,7,8,9,11,13,15,16,17,19,23,24,25,27,31])
theorem q25tp : TabsP true q25R q25T q25t := mkTabsP (cutsGood q25Zok (by decide +kernel)) (by decide +kernel)
def q25PM : List Nat := [1024,4096,16384,262144,1048576,2097152,4194304,67108864,268435456,536870912,1073741824]
def q25QM : List Nat := [1,2,4,8,16,32,64,128,256,512,2048,8192,32768,65536,131072,524288,8388608,16777216,33554432,134217728,2147483648]
def q25C16 := toC16 q25t.cuts
def q25K16 := toC16 (q25t.kws.map mkKwM)
theorem q25cfg : DagCfg true q25R q25T q25E q25t 3 3 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) q25PM q25QM q25C16 q25K16 := mkDagCfg q25B q25tp (by decide +kernel)
def q25P : List (List Nat) := [[0,1,2,3]]
def q25W : Array Nat := #[w1,w0,w5,w4,w2,w11]
def q25d4 : List (List Nat) := [[w11,w1,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q25l4 : LevelN true q25T 4 q25d4 := levelStep_fast (nl := 0) (nx := []) [] q25cfg (LevelN_nil true q25T 3) rfl rfl (by decide +kernel)
def q25x4 := toC16 q25d4
theorem q25n4 : 1 = q25d4.length := rfl
def q25d5 : List (List Nat) := [[w1,w0,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q25l5 : LevelN true q25T 5 q25d5 := levelStep_fast (nl := 1) (nx := q25x4) [0,1,2,3,0,1] q25cfg q25l4 q25n4 rfl (by decide +kernel)
theorem q25L : LowN true q25R q25T 6 := lowSearch q25B q25l5 (by decide +kernel)

def q26T : Nat := 13310591802206107832
def q26R : List Nat := [0,1,2]
def q26E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0)]
theorem q26B : baseOK q26T q26R q26E = true := by decide +kernel
def q26Z : List SliceD := []
theorem q26Zok : ∀ a ∈ q26Z, SliceProp true q26R q26T a := sliceEnd
def q26C : List (Nat × List (Nat × Nat × Nat)) := []
def q26t : Tabs := (q26C.map (mkCut true q26Z),[],[[]],[3,4,5,7],[0,1,2,6])
theorem q26tp : TabsP true q26R q26T q26t := mkTabsP (cutsGood q26Zok (by decide +kernel)) (by decide +kernel)
def q26PM : List Nat := [8,16,32,128]
def q26QM : List Nat := [1,2,4,64]
def q26C16 := toC16 q26t.cuts
def q26K16 := toC16 (q26t.kws.map mkKwM)
theorem q26cfg : DagCfg true q26R q26T q26E q26t 0 0 15 4 4 16 4369 65535 q26PM q26QM q26C16 q26K16 := mkDagCfg q26B q26tp (by decide +kernel)
def q26P : List (List Nat) := []
def q26W : Array Nat := #[w1,w0,w2]
def q26d2 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l2 : LevelN true q26T 2 q26d2 := levelStep_fast (nl := 0) (nx := []) [] q26cfg (LevelN_nil true q26T 1) rfl rfl (by decide +kernel)
theorem q26L : LowN true q26R q26T 3 := lowSearch q26B q26l2 (by decide +kernel)

def q27T : Nat := 13599952493558414524
def q27R : List Nat := [0,1,2]
def q27E : List (Nat × Nat × Nat) := [(0,7,6),(1,2,0),(2,2,6)]
theorem q27B : baseOK q27T q27R q27E = true := by decide +kernel
theorem q27s0 : SliceProp true q27R q27T (85,3,[1,2],false) := mkSlice (w := 0) q27B q1B q1L (by decide +kernel)
def q27Z : List SliceD := [(85,3,[1,2],false)]
theorem q27Zok : ∀ a ∈ q27Z, SliceProp true q27R q27T a := (sliceCons q27s0 sliceEnd)
def q27C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q27t : Tabs := (q27C.map (mkCut true q27Z),[],[[]],[2,3,4,5,7],[0,1,6])
theorem q27tp : TabsP true q27R q27T q27t := mkTabsP (cutsGood q27Zok (by decide +kernel)) (by decide +kernel)
def q27PM : List Nat := [4,8,16,32,128]
def q27QM : List Nat := [1,2,64]
def q27C16 := toC16 q27t.cuts
def q27K16 := toC16 (q27t.kws.map mkKwM)
theorem q27cfg : DagCfg true q27R q27T q27E q27t 1 1 7 5 3 8 4681 32767 q27PM q27QM q27C16 q27K16 := mkDagCfg q27B q27tp (by decide +kernel)
def q27P : List (List Nat) := [[0]]
def q27W : Array Nat := #[w1,w0,w2]
def q27d3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q27l3 : LevelN true q27T 3 q27d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q27cfg (LevelN_nil true q27T 2) rfl rfl (by decide +kernel)
theorem q27L : LowN true q27R q27T 4 := lowSearch q27B q27l3 (by decide +kernel)

def q28T : Nat := 13311717719293081788
def q28R : List Nat := [0,1,2,3]
def q28E : List (Nat × Nat × Nat) := [(0,7,6),(1,2,0),(2,2,6),(3,2,10)]
theorem q28B : baseOK q28T q28R q28E = true := by decide +kernel
theorem q28s0 : SliceProp true q28R q28T (21845,4,[1,2,3],false) := mkSlice (w := 0) q28B q2B q2L (by decide +kernel)
theorem q28s1 : SliceProp true q28R q28T (255,4,[0,1,2],false) := mkSlice (w := 0) q28B q27B q27L (by decide +kernel)
def q28Z : List SliceD := [(21845,4,[1,2,3],false),(255,4,[0,1,2],false)]
theorem q28Zok : ∀ a ∈ q28Z, SliceProp true q28R q28T a := (sliceCons q28s0 (sliceCons q28s1 sliceEnd))
def q28C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q28t : Tabs := (q28C.map (mkCut true q28Z),[],[[]],[2,3,4,5,7,11,12,13,15],[0,1,6,8,9,10,14])
theorem q28tp : TabsP true q28R q28T q28t := mkTabsP (cutsGood q28Zok (by decide +kernel)) (by decide +kernel)
def q28PM : List Nat := [4,8,16,32,128,2048,4096,8192,32768]
def q28QM : List Nat := [1,2,64,256,512,1024,16384]
def q28C16 := toC16 q28t.cuts
def q28K16 := toC16 (q28t.kws.map mkKwM)
theorem q28cfg : DagCfg true q28R q28T q28E q28t 2 2 127 9 7 128 72624976668147841 9223372036854775807 q28PM q28QM q28C16 q28K16 := mkDagCfg q28B q28tp (by decide +kernel)
def q28P : List (List Nat) := [[0,1]]
def q28W : Array Nat := #[w1,w0,w2,w5]
def q28d4 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q28l4 : LevelN true q28T 4 q28d4 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0,1,1,1,1] q28cfg (LevelN_nil true q28T 3) rfl rfl (by decide +kernel)
theorem q28L : LowN true q28R q28T 5 := lowSearch q28B q28l4 (by decide +kernel)

def q29T : Nat := 13617967166949997820
def q29R : List Nat := [0,1,2,3]
def q29E : List (Nat × Nat × Nat) := [(0,15,14),(1,2,0),(2,4,0),(3,6,14)]
theorem q29B : baseOK q29T q29R q29E = true := by decide +kernel
theorem q29s0 : SliceProp true q29R q29T (21845,4,[1,2,3],false) := mkSlice (w := 0) q29B q3B q3L (by decide +kernel)
theorem q29s1 : SliceProp true q29R q29T (65280,4,[0,1,2],false) := mkSlice (w := 8) q29B q27B q27L (by decide +kernel)
def q29Z : List SliceD := [(21845,4,[1,2,3],false),(65280,4,[0,1,2],false)]
theorem q29Zok : ∀ a ∈ q29Z, SliceProp true q29R q29T a := (sliceCons q29s0 (sliceCons q29s1 sliceEnd))
def q29C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q29t : Tabs := (q29C.map (mkCut true q29Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,15],[0,1,8,9,14])
theorem q29tp : TabsP true q29R q29T q29t := mkTabsP (cutsGood q29Zok (by decide +kernel)) (by decide +kernel)
def q29PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,32768]
def q29QM : List Nat := [1,2,256,512,16384]
def q29C16 := toC16 q29t.cuts
def q29K16 := toC16 (q29t.kws.map mkKwM)
theorem q29cfg : DagCfg true q29R q29T q29E q29t 2 2 31 11 5 32 1162219258676257 36028797018963967 q29PM q29QM q29C16 q29K16 := mkDagCfg q29B q29tp (by decide +kernel)
def q29P : List (List Nat) := [[0,1]]
def q29W : Array Nat := #[w1,w0,w2,w5]
def q29d4 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q29l4 : LevelN true q29T 4 q29d4 := levelStep_fast (nl := 0) (nx := []) (decHints q29P 3 [123262]) q29cfg (LevelN_nil true q29T 3) rfl rfl (by decide +kernel)
theorem q29L : LowN true q29R q29T 5 := lowSearch q29B q29l4 (by decide +kernel)

def q30T : Nat := 9870915101500672252
def q30R : List Nat := [0,1,2,3]
def q30E : List (Nat × Nat × Nat) := [(0,11,10),(1,2,0),(2,4,0),(3,2,10)]
theorem q30B : baseOK q30T q30R q30E = true := by decide +kernel
def q30Z : List SliceD := []
theorem q30Zok : ∀ a ∈ q30Z, SliceProp true q30R q30T a := sliceEnd
def q30C : List (Nat × List (Nat × Nat × Nat)) := []
def q30t : Tabs := (q30C.map (mkCut true q30Z),[],[[]],[2,3,4,5,6,7,11,15],[0,1,8,9,10,12,13,14])
theorem q30tp : TabsP true q30R q30T q30t := mkTabsP (cutsGood q30Zok (by decide +kernel)) (by decide +kernel)
def q30PM : List Nat := [4,8,16,32,64,128,2048,32768]
def q30QM : List Nat := [1,2,256,512,1024,4096,8192,16384]
def q30C16 := toC16 q30t.cuts
def q30K16 := toC16 (q30t.kws.map mkKwM)
theorem q30cfg : DagCfg true q30R q30T q30E q30t 0 0 255 8 8 256 72340172838076673 18446744073709551615 q30PM q30QM q30C16 q30K16 := mkDagCfg q30B q30tp (by decide +kernel)
def q30P : List (List Nat) := []
def q30W : Array Nat := #[w1,w0,w2,w5]
def q30d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q30l3 : LevelN true q30T 3 q30d3 := levelStep_fast (nl := 0) (nx := []) [] q30cfg (LevelN_nil true q30T 2) rfl rfl (by decide +kernel)
theorem q30L : LowN true q30R q30T 4 := lowSearch q30B q30l3 (by decide +kernel)

def q31T : Nat := 9848959718304680110
def q31R : List Nat := [0,1,2,3]
def q31E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6),(3,1,9)]
theorem q31B : baseOK q31T q31R q31E = true := by decide +kernel
theorem q31s0 : SliceProp true q31R q31T (3855,4,[0,1,3],false) := mkSlice (w := 0) q31B q18B q18L (by decide +kernel)
def q31Z : List SliceD := [(3855,4,[0,1,3],false)]
theorem q31Zok : ∀ a ∈ q31Z, SliceProp true q31R q31T a := (sliceCons q31s0 sliceEnd)
def q31C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q31t : Tabs := (q31C.map (mkCut true q31Z),[],[[]],[1,2,3,5,7,11,15],[0,4,6,8,9,10,12,13,14])
theorem q31tp : TabsP true q31R q31T q31t := mkTabsP (cutsGood q31Zok (by decide +kernel)) (by decide +kernel)
def q31PM : List Nat := [2,4,8,32,128,2048,32768]
def q31QM : List Nat := [1,16,64,256,512,1024,4096,8192,16384]
def q31C16 := toC16 q31t.cuts
def q31K16 := toC16 (q31t.kws.map mkKwM)
theorem q31cfg : DagCfg true q31R q31T q31E q31t 1 1 511 7 9 512 18049651735527937 9223372036854775807 q31PM q31QM q31C16 q31K16 := mkDagCfg q31B q31tp (by decide +kernel)
def q31P : List (List Nat) := [[0]]
def q31W : Array Nat := #[w1,w0,w2,w5]
def q31d4 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l4 : LevelN true q31T 4 q31d4 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0,0,0] q31cfg (LevelN_nil true q31T 3) rfl rfl (by decide +kernel)
theorem q31L : LowN true q31R q31T 5 := lowSearch q31B q31l4 (by decide +kernel)

def q32T : Nat := 12609145457021333244
def q32R : List Nat := [0,1,2,3]
def q32E : List (Nat × Nat × Nat) := [(0,9,8),(1,2,0),(2,4,0),(3,4,12)]
theorem q32B : baseOK q32T q32R q32E = true := by decide +kernel
theorem q32s0 : SliceProp true q32R q32T (21845,3,[1,2,3],false) := mkSlice (w := 0) q32B q5B q5L (by decide +kernel)
theorem q32s1 : SliceProp true q32R q32T (13107,3,[0,2,3],false) := mkSlice (w := 0) q32B q13B q13L (by decide +kernel)
def q32Z : List SliceD := [(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
theorem q32Zok : ∀ a ∈ q32Z, SliceProp true q32R q32T a := (sliceCons q32s0 (sliceCons q32s1 sliceEnd))
def q32C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q32t : Tabs := (q32C.map (mkCut true q32Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
theorem q32tp : TabsP true q32R q32T q32t := mkTabsP (cutsGood q32Zok (by decide +kernel)) (by decide +kernel)
def q32PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def q32QM : List Nat := [1,2,256,4096,16384]
def q32C16 := toC16 q32t.cuts
def q32K16 := toC16 (q32t.kws.map mkKwM)
theorem q32cfg : DagCfg true q32R q32T q32E q32t 2 2 31 11 5 32 1162219258676257 36028797018963967 q32PM q32QM q32C16 q32K16 := mkDagCfg q32B q32tp (by decide +kernel)
def q32P : List (List Nat) := [[0,14,7,1]]
def q32W : Array Nat := #[w1,w0,w2,w5]
def q32d4 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q32l4 : LevelN true q32T 4 q32d4 := levelStep_fast (nl := 0) (nx := []) [0,14,7,1] q32cfg (LevelN_nil true q32T 3) rfl rfl (by decide +kernel)
theorem q32L : LowN true q32R q32T 5 := lowSearch q32B q32l4 (by decide +kernel)

def q33T : Nat := 9838305785636499196
def q33R : List Nat := [0,1,2,3,4]
def q33E : List (Nat × Nat × Nat) := [(0,9,8),(1,2,0),(2,4,0),(3,4,12),(4,2,18)]
theorem q33B : baseOK q33T q33R q33E = true := by decide +kernel
theorem q33s0 : SliceProp true q33R q33T (21845,3,[1,2,3],false) := mkSlice (w := 0) q33B q5B q5L (by decide +kernel)
theorem q33s1 : SliceProp true q33R q33T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) q33B q6B q6L (by decide +kernel)
theorem q33s2 : SliceProp true q33R q33T (13107,3,[0,2,3],false) := mkSlice (w := 0) q33B q13B q13L (by decide +kernel)
theorem q33s3 : SliceProp true q33R q33T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) q33B q14B q14L (by decide +kernel)
theorem q33s4 : SliceProp true q33R q33T (251662080,4,[0,1,4],false) := mkSlice (w := 8) q33B q18B q18L (by decide +kernel)
theorem q33s5 : SliceProp true q33R q33T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) q33B q19B q19L (by decide +kernel)
theorem q33s6 : SliceProp true q33R q33T (4042322160,4,[0,1,3,4],true) := mkSlice (w := 4) q33B q21B q21L (by decide +kernel)
theorem q33s7 : SliceProp true q33R q33T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) q33B q30B q30L (by decide +kernel)
theorem q33s8 : SliceProp true q33R q33T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) q33B q31B q31L (by decide +kernel)
theorem q33s9 : SliceProp true q33R q33T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q33B q32B q32L (by decide +kernel)
def q33Z : List SliceD := [(21845,3,[1,2,3],false),(1431655765,4,[1,2,3,4],false),(13107,3,[0,2,3],false),(858993459,4,[0,2,3,4],false),(251662080,4,[0,1,4],false),(252645135,5,[0,1,3,4],false),(4042322160,4,[0,1,3,4],true),(16711935,4,[0,1,2,4],false),(4278255360,5,[0,1,2,4],false),(65535,5,[0,1,2,3],false)]
theorem q33Zok : ∀ a ∈ q33Z, SliceProp true q33R q33T a := (sliceCons q33s0 (sliceCons q33s1 (sliceCons q33s2 (sliceCons q33s3 (sliceCons q33s4 (sliceCons q33s5 (sliceCons q33s6 (sliceCons q33s7 (sliceCons q33s8 (sliceCons q33s9 sliceEnd))))))))))
def q33C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(8,[]),(9,[]),(4,[]),(1,[]),(3,[]),(6,[]),(7,[]),(0,[]),(2,[]),(9,[(3,0,3)]),(9,[(1,1,2)])]
def q33t : Tabs := (q33C.map (mkCut true q33Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15,19,23,27,31],[0,1,8,12,14,16,17,18,20,21,22,24,25,26,28,29,30])
theorem q33tp : TabsP true q33R q33T q33t := mkTabsP (cutsGood q33Zok (by decide +kernel)) (by decide +kernel)
def q33PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768,524288,8388608,134217728,2147483648]
def q33QM : List Nat := [1,2,256,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def q33C16 := toC16 q33t.cuts
def q33K16 := toC16 (q33t.kws.map mkKwM)
theorem q33cfg : DagCfg true q33R q33T q33E q33t 12 12 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) q33PM q33QM q33C16 q33K16 := mkDagCfg q33B q33tp (by decide +kernel)
def q33P : List (List Nat) := [[2,0,1,4,3,5,8,6,26,7,9,33,17,12,13,14],[15,16,18,19,20,24,74,10,11,21,22,23,25,27,28,29],[30,31,32]]
def q33W : Array Nat := #[w1,w0,w4,w2,w5,w53,w70,w23,w12,w26,w10,w13,w39,w24,w28,w165,w135,w9,w16,w60,w6,w136,w101,w191,18446742978492890880,w30,w41,w220,w32,w71,w50,w33,18374950366740541440,17361657973812822000]
def q33h5 : Array Nat := #[1553,787,2069,1822,8223]
def q33d5 : List (List Nat) := maskRows q33W [0,1,2,4,3] [847,887,923,951,975,1015,1039,37167,8951]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q33l5 : LevelN true q33T 5 q33d5 := levelStep_fast (nl := 0) (nx := []) (hExpand q33h5 3 5 8 32 [0x2556aaa111f1dc9c824ee5e5,0x88f4e709f0e]) q33cfg (LevelN_nil true q33T 4) rfl rfl (by decide +kernel)
def q33x5 := toC16 q33d5
theorem q33n5 : 9 = q33d5.length := rfl
def q33h6 : Array Nat := #[33919,133279,428223,67327,1855,18303,84383,150447,201648,1217457,168882,185267,2101175,544191,51679,101359,117759]
def q33d6 : List (List Nat) := maskRows q33W [0,1,2,3,4] [287,319,351,383,415,447,479,511,543,575,607,639,671,703,735,767,223,215,791,815,255,239]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q33l6 : LevelN true q33T 6 q33d6 := levelStep_fast (nl := 9) (nx := q33x5) (hExpand q33h6 9 7 512 128 [0x5b791fb60dc8ddb5ff68d1a6d1cd83c,0x5b7ba35c4c444478f331b9ef4fdbf,0x22a8aaaadb59e71dbf118dbc55,0x28888898adcf64cb7e6b078f37df5a,0x1d6b5a91c93d33d8b1f4f4f76d1f7ade,0x9e539646af1c76f08c8e4f4e4,0x6d7bbc8fb6906e474463dedada75,0x29d7f6e6c7f93ba3a6ff37dddb765b2bf,0x37b7ebf4d03014c5c409e9e0fd,0x3fa306af279c76fd8f43000,0x2abe8fcd64c926cf673277a75bc794,0x3cad71c99332db9db489ac3166499a,0x1e9e9da6af2d9d9329ac2db9aebf,0x5ec7eed9feda4bba4ca6ff2ff2dbd77e,0x37e88a357a0c0027a783f7f4c,0x16b8c27b265bfc310c0009ef4,0x5f9acf7a67b1674e9248403af5,0x3222a693bb7004f7975ddb806bde5,0x4003693ef7492492492492490,0x51535dddc01dddc000008a9a,0x7bbb802db6deeee00b6d00,0x42db695eff79bff27742dbfb7ff,0xdbfeb780b6dbfdfe9fdffaeda53fd6d,0x51535ca9c01cbae00000]) q33cfg q33l5 q33n5 rfl (by decide +kernel)
def q33x6 := toC16 q33d6
theorem q33n6 : 22 = q33d6.length := rfl
def q33h7 : Array Nat := #[32791,43,573,6222,1103]
def q33d7 : List (List Nat) := [[w1,w0,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q33l7 : LevelN true q33T 7 q33d7 := levelStep_fast (nl := 22) (nx := q33x6) (hExpand q33h7 4 6 16 64 [0x7868e1f102312d89f942bf162f18d8cf9a37f6,0x3038e1d8f7fe3e810e]) q33cfg q33l6 q33n6 rfl (by decide +kernel)
theorem q33L : LowN true q33R q33T 8 := lowSearch q33B q33l7 (by decide +kernel)

def q34T : Nat := 13329732392684665084
def q34R : List Nat := [0,1,2,3]
def q34E : List (Nat × Nat × Nat) := [(0,11,10),(1,2,0),(2,4,0),(3,2,10)]
theorem q34B : baseOK q34T q34R q34E = true := by decide +kernel
theorem q34s0 : SliceProp true q34R q34T (21845,3,[1,2,3],false) := mkSlice (w := 0) q34B q0B q0L (by decide +kernel)
def q34Z : List SliceD := [(21845,3,[1,2,3],false)]
theorem q34Zok : ∀ a ∈ q34Z, SliceProp true q34R q34T a := (sliceCons q34s0 sliceEnd)
def q34C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q34t : Tabs := (q34C.map (mkCut true q34Z),[],[[]],[2,3,4,5,6,7,11,12,13,15],[0,1,8,9,10,14])
theorem q34tp : TabsP true q34R q34T q34t := mkTabsP (cutsGood q34Zok (by decide +kernel)) (by decide +kernel)
def q34PM : List Nat := [4,8,16,32,64,128,2048,4096,8192,32768]
def q34QM : List Nat := [1,2,256,512,1024,16384]
def q34C16 := toC16 q34t.cuts
def q34K16 := toC16 (q34t.kws.map mkKwM)
theorem q34cfg : DagCfg true q34R q34T q34E q34t 1 1 63 10 6 64 18300341342965825 1152921504606846975 q34PM q34QM q34C16 q34K16 := mkDagCfg q34B q34tp (by decide +kernel)
def q34P : List (List Nat) := [[0]]
def q34W : Array Nat := #[w1,w0,w2,w5]
def q34d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q34l3 : LevelN true q34T 3 q34d3 := levelStep_fast (nl := 0) (nx := []) [0] q34cfg (LevelN_nil true q34T 2) rfl rfl (by decide +kernel)
theorem q34L : LowN true q34R q34T 4 := lowSearch q34B q34l3 (by decide +kernel)

def q35T : Nat := 9851774511022115000
def q35R : List Nat := [0,1,2,3]
def q35E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0),(3,4,12)]
theorem q35B : baseOK q35T q35R q35E = true := by decide +kernel
theorem q35s0 : SliceProp true q35R q35T (61680,3,[0,1,3],true) := mkSlice (w := 4) q35B q22B q22L (by decide +kernel)
def q35Z : List SliceD := [(61680,3,[0,1,3],true)]
theorem q35Zok : ∀ a ∈ q35Z, SliceProp true q35R q35T a := (sliceCons q35s0 sliceEnd)
def q35C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q35t : Tabs := (q35C.map (mkCut true q35Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
theorem q35tp : TabsP true q35R q35T q35t := mkTabsP (cutsGood q35Zok (by decide +kernel)) (by decide +kernel)
def q35PM : List Nat := [8,16,32,128,2048,32768]
def q35QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def q35C16 := toC16 q35t.cuts
def q35K16 := toC16 (q35t.kws.map mkKwM)
theorem q35cfg : DagCfg true q35R q35T q35E q35t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 q35PM q35QM q35C16 q35K16 := mkDagCfg q35B q35tp (by decide +kernel)
def q35P : List (List Nat) := [[0]]
def q35W : Array Nat := #[w1,w0,w2,w5]
def q35d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q35l3 : LevelN true q35T 3 q35d3 := levelStep_fast (nl := 0) (nx := []) [0] q35cfg (LevelN_nil true q35T 2) rfl rfl (by decide +kernel)
theorem q35L : LowN true q35R q35T 4 := lowSearch q35B q35l3 (by decide +kernel)

def q36T : Nat := 9851902346428742908
def q36R : List Nat := [0,1,2,3,4]
def q36E : List (Nat × Nat × Nat) := [(0,19,18),(1,2,0),(2,4,0),(3,20,28),(4,2,18)]
theorem q36B : baseOK q36T q36R q36E = true := by decide +kernel
theorem q36s0 : SliceProp true q36R q36T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) q36B q7B q7L (by decide +kernel)
theorem q36s1 : SliceProp true q36R q36T (4042322160,4,[0,1,3,4],true) := mkSlice (w := 4) q36B q24B q24L (by decide +kernel)
theorem q36s2 : SliceProp true q36R q36T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) q36B q34B q34L (by decide +kernel)
theorem q36s3 : SliceProp true q36R q36T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) q36B q30B q30L (by decide +kernel)
theorem q36s4 : SliceProp true q36R q36T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) q36B q35B q35L (by decide +kernel)
def q36Z : List SliceD := [(1431655765,4,[1,2,3,4],false),(4042322160,4,[0,1,3,4],true),(16711935,4,[0,1,2,4],false),(4278255360,4,[0,1,2,4],false),(4294901760,4,[0,1,2,3],false)]
theorem q36Zok : ∀ a ∈ q36Z, SliceProp true q36R q36T a := (sliceCons q36s0 (sliceCons q36s1 (sliceCons q36s2 (sliceCons q36s3 (sliceCons q36s4 sliceEnd)))))
def q36C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(1,[]),(3,[]),(2,[])]
def q36t : Tabs := (q36C.map (mkCut true q36Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,19,20,21,23,27,31],[0,1,8,9,16,17,18,22,24,25,26,28,29,30])
theorem q36tp : TabsP true q36R q36T q36t := mkTabsP (cutsGood q36Zok (by decide +kernel)) (by decide +kernel)
def q36PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648]
def q36QM : List Nat := [1,2,256,512,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def q36C16 := toC16 q36t.cuts
def q36K16 := toC16 (q36t.kws.map mkKwM)
theorem q36cfg : DagCfg true q36R q36T q36E q36t 5 5 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) q36PM q36QM q36C16 q36K16 := mkDagCfg q36B q36tp (by decide +kernel)
def q36P : List (List Nat) := [[2,0,3,4,5,1,6]]
def q36W : Array Nat := #[w0,w5,w4,w1,w2,w10,w11]
def q36d4 : List (List Nat) := maskRows q36W [0,1,2] [431,487]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l4 : LevelN true q36T 4 q36d4 := levelStep_fast (nl := 0) (nx := []) [] q36cfg (LevelN_nil true q36T 3) rfl rfl (by decide +kernel)
def q36x4 := toC16 q36d4
theorem q36n4 : 2 = q36d4.length := rfl
def q36d5 : List (List Nat) := [[w1,w0,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l5 : LevelN true q36T 5 q36d5 := levelStep_fast (nl := 2) (nx := q36x4) [0,5,0,1,2,6,3,4,2,2,4,3] q36cfg q36l4 q36n4 rfl (by decide +kernel)
theorem q36L : LowN true q36R q36T 6 := lowSearch q36B q36l5 (by decide +kernel)

def q37T : Nat := 12591130783629749948
def q37R : List Nat := [0,1,2,3]
def q37E : List (Nat × Nat × Nat) := [(0,7,6),(1,2,0),(2,2,6),(3,4,12)]
theorem q37B : baseOK q37T q37R q37E = true := by decide +kernel
theorem q37s0 : SliceProp true q37R q37T (85,3,[1,2],false) := mkSlice (w := 0) q37B q1B q1L (by decide +kernel)
theorem q37s1 : SliceProp true q37R q37T (21845,4,[1,2,3],false) := mkSlice (w := 0) q37B q8B q8L (by decide +kernel)
theorem q37s2 : SliceProp true q37R q37T (13107,3,[0,2,3],false) := mkSlice (w := 0) q37B q13B q13L (by decide +kernel)
theorem q37s3 : SliceProp true q37R q37T (255,4,[0,1,2],false) := mkSlice (w := 0) q37B q27B q27L (by decide +kernel)
def q37Z : List SliceD := [(85,3,[1,2],false),(21845,4,[1,2,3],false),(13107,3,[0,2,3],false),(255,4,[0,1,2],false)]
theorem q37Zok : ∀ a ∈ q37Z, SliceProp true q37R q37T a := (sliceCons q37s0 (sliceCons q37s1 (sliceCons q37s2 (sliceCons q37s3 sliceEnd))))
def q37C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[])]
def q37t : Tabs := (q37C.map (mkCut true q37Z),[],[[]],[2,3,4,5,7,9,10,11,13,15],[0,1,6,8,12,14])
theorem q37tp : TabsP true q37R q37T q37t := mkTabsP (cutsGood q37Zok (by decide +kernel)) (by decide +kernel)
def q37PM : List Nat := [4,8,16,32,128,512,1024,2048,8192,32768]
def q37QM : List Nat := [1,2,64,256,4096,16384]
def q37C16 := toC16 q37t.cuts
def q37K16 := toC16 (q37t.kws.map mkKwM)
theorem q37cfg : DagCfg true q37R q37T q37E q37t 4 4 63 10 6 64 18300341342965825 1152921504606846975 q37PM q37QM q37C16 q37K16 := mkDagCfg q37B q37tp (by decide +kernel)
def q37P : List (List Nat) := [[0,2,1,10,3,4,20]]
def q37W : Array Nat := #[w1,w0,w2,w5,w8]
def q37d4 : List (List Nat) := [[w1,w0,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l4 : LevelN true q37T 4 q37d4 := levelStep_fast (nl := 0) (nx := []) [3,3,3,10,20,1,2,2] q37cfg (LevelN_nil true q37T 3) rfl rfl (by decide +kernel)
def q37x4 := toC16 q37d4
theorem q37n4 : 1 = q37d4.length := rfl
def q37d5 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l5 : LevelN true q37T 5 q37d5 := levelStep_fast (nl := 1) (nx := q37x4) (decHints q37P 10 [85852406559406]) q37cfg q37l4 q37n4 rfl (by decide +kernel)
theorem q37L : LowN true q37R q37T 6 := lowSearch q37B q37l5 (by decide +kernel)

def q38T : Nat := 12609708415564820222
def q38R : List Nat := [0,1,2,3]
def q38E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,4,12)]
theorem q38B : baseOK q38T q38R q38E = true := by decide +kernel
def q38Z : List SliceD := []
theorem q38Zok : ∀ a ∈ q38Z, SliceProp true q38R q38T a := sliceEnd
def q38C : List (Nat × List (Nat × Nat × Nat)) := []
def q38t : Tabs := (q38C.map (mkCut true q38Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
theorem q38tp : TabsP true q38R q38T q38t := mkTabsP (cutsGood q38Zok (by decide +kernel)) (by decide +kernel)
def q38PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def q38QM : List Nat := [1,256,4096,16384]
def q38C16 := toC16 q38t.cuts
def q38K16 := toC16 (q38t.kws.map mkKwM)
theorem q38cfg : DagCfg true q38R q38T q38E q38t 0 0 15 12 4 16 18764998447377 281474976710655 q38PM q38QM q38C16 q38K16 := mkDagCfg q38B q38tp (by decide +kernel)
def q38P : List (List Nat) := []
def q38W : Array Nat := #[w1,w0,w2,w5]
def q38d3 : List (List Nat) := [[w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q38l3 : LevelN true q38T 3 q38d3 := levelStep_fast (nl := 0) (nx := []) [] q38cfg (LevelN_nil true q38T 2) rfl rfl (by decide +kernel)
theorem q38L : LowN true q38R q38T 4 := lowSearch q38B q38l3 (by decide +kernel)

def q39T : Nat := 9851816309643849404
def q39R : List Nat := [0,1,2,3,4]
def q39E : List (Nat × Nat × Nat) := [(0,7,6),(1,2,0),(2,2,6),(3,4,12),(4,2,18)]
theorem q39B : baseOK q39T q39R q39E = true := by decide +kernel
theorem q39s0 : SliceProp true q39R q39T (85,3,[1,2],false) := mkSlice (w := 0) q39B q1B q1L (by decide +kernel)
theorem q39s1 : SliceProp true q39R q39T (5570645,4,[1,2,4],false) := mkSlice (w := 0) q39B q2B q2L (by decide +kernel)
theorem q39s2 : SliceProp true q39R q39T (21845,4,[1,2,3],false) := mkSlice (w := 0) q39B q8B q8L (by decide +kernel)
theorem q39s3 : SliceProp true q39R q39T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) q39B q10B q10L (by decide +kernel)
theorem q39s4 : SliceProp true q39R q39T (572662306,3,[2,3,4],false) := mkSlice (w := 1) q39B q5B q5L (by decide +kernel)
theorem q39s5 : SliceProp true q39R q39T (2863311530,4,[1,2,3,4],false) := mkSlice (w := 1) q39B q38B q38L (by decide +kernel)
theorem q39s6 : SliceProp true q39R q39T (13107,3,[0,2,3],false) := mkSlice (w := 0) q39B q13B q13L (by decide +kernel)
theorem q39s7 : SliceProp true q39R q39T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) q39B q16B q16L (by decide +kernel)
theorem q39s8 : SliceProp true q39R q39T (251662080,4,[0,1,4],false) := mkSlice (w := 8) q39B q18B q18L (by decide +kernel)
theorem q39s9 : SliceProp true q39R q39T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) q39B q19B q19L (by decide +kernel)
theorem q39s10 : SliceProp true q39R q39T (4042260480,3,[0,1,3],true) := mkSlice (w := 20) q39B q22B q22L (by decide +kernel)
theorem q39s11 : SliceProp true q39R q39T (4042322160,4,[0,1,3,4],true) := mkSlice (w := 4) q39B q23B q23L (by decide +kernel)
theorem q39s12 : SliceProp true q39R q39T (16711680,3,[0,1,2],false) := mkSlice (w := 16) q39B q26B q26L (by decide +kernel)
theorem q39s13 : SliceProp true q39R q39T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) q39B q28B q28L (by decide +kernel)
theorem q39s14 : SliceProp true q39R q39T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) q39B q31B q31L (by decide +kernel)
theorem q39s15 : SliceProp true q39R q39T (65535,6,[0,1,2,3],false) := mkSlice (w := 0) q39B q37B q37L (by decide +kernel)
def q39Z : List SliceD := [(85,3,[1,2],false),(5570645,4,[1,2,4],false),(21845,4,[1,2,3],false),(1431655765,5,[1,2,3,4],false),(572662306,3,[2,3,4],false),(2863311530,4,[1,2,3,4],false),(13107,3,[0,2,3],false),(858993459,4,[0,2,3,4],false),(251662080,4,[0,1,4],false),(252645135,5,[0,1,3,4],false),(4042260480,3,[0,1,3],true),(4042322160,4,[0,1,3,4],true),(16711680,3,[0,1,2],false),(16711935,5,[0,1,2,4],false),(4278255360,5,[0,1,2,4],false),(65535,6,[0,1,2,3],false)]
theorem q39Zok : ∀ a ∈ q39Z, SliceProp true q39R q39T a := (sliceCons q39s0 (sliceCons q39s1 (sliceCons q39s2 (sliceCons q39s3 (sliceCons q39s4 (sliceCons q39s5 (sliceCons q39s6 (sliceCons q39s7 (sliceCons q39s8 (sliceCons q39s9 (sliceCons q39s10 (sliceCons q39s11 (sliceCons q39s12 (sliceCons q39s13 (sliceCons q39s14 (sliceCons q39s15 sliceEnd))))))))))))))))
def q39C : List (Nat × List (Nat × Nat × Nat)) := [(15,[]),(3,[]),(9,[]),(14,[]),(13,[]),(2,[]),(1,[]),(7,[]),(5,[]),(4,[]),(0,[]),(6,[]),(8,[]),(11,[]),(10,[]),(15,[(1,1,2)]),(15,[(3,1,2)]),(15,[(1,1,3)]),(12,[]),(15,[(1,1,2),(1,1,3)]),(15,[(1,1,3),(2,4,0)])]
def q39t : Tabs := (q39C.map (mkCut true q39Z),[],[[]],[2,3,4,5,7,9,10,11,13,15,19,20,21,23,27,31],[0,1,6,8,12,14,16,17,18,22,24,25,26,28,29,30])
theorem q39tp : TabsP true q39R q39T q39t := mkTabsP (cutsGood q39Zok (by decide +kernel)) (by decide +kernel)
def q39PM : List Nat := [4,8,16,32,128,512,1024,2048,8192,32768,524288,1048576,2097152,8388608,134217728,2147483648]
def q39QM : List Nat := [1,2,64,256,4096,16384,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def q39C16 := toC16 q39t.cuts
def q39K16 := toC16 (q39t.kws.map mkKwM)
theorem q39cfg : DagCfg true q39R q39T q39E q39t 21 21 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) q39PM q39QM q39C16 q39K16 := mkDagCfg q39B q39tp (by decide +kernel)
def q39P : List (List Nat) := [[4,1,3,2,6,12,10,0,7,5,8,9,13,14,11,109],[110,223,18,17,117,37,30,224,15,21,47,51,16,24,28,123],[26,29,53,74,86,22,27,32,36,44,66,81,244,120,132,23],[25,31,33,38,40,41,45,49,50,54,69,70,71,76,34,42],[52,55,56,57,58,59,60,63,64,65,73,77,78,79,83,93],[94,98,101,119,148,149,151,152,184,252,35,39,43,46,48,61],[62,68,72,75,80,84,85,87,92,95,96,97,99,100,102,103],[116,125,134,146,147,158,20,67,82,88,89,90,91,260,105,107],[108,111,121,122,124,128,135,136,137,138,139,140,143,144,153,159],[160,161,162,167,169,173,174,175,176,177,179,180,181,182,185,193],[199,206,207,211,19,104,106,112,113,114,115,118,126,127,129,130],[131,133,141,142,145,150,154,155,156,157,163,164,165,166,168,170],[171,172,178,183,186,187,188,189,190,191,192,194,195,196,197,198],[200,201,202,203,204,205,261,208,209,210,212,213,214,215,216,217]]
def q39W : Array Nat := #[w0,w1,w4,w2,w5,w6,w8,w54,w10,w16,w53,w9,w33,w67,w13,w12,w70,w102,w101,w24,w123,w34,w71,w144,w145,w146,w135,w11,w136,w143,w167,w168,w23,w165,w22,w193,w195,w197,w26,w15,w28,w191,w30,w80,w222,w68,w89,w224,w39,w60,57421771435671756,w220,w105,w36,w32,w66,w72,14757432788391882478,14757245141270676548,w94,w50,18374967735588290508,18374742559042843392,6148909172203540560,w223,w35,18422818335611355050,47851476196393130,w45,w103,18446742978492890880,w37,w122,w41,w137,w115,17216698429492559872,18446725308997431022,w138,w104,w221,18446537661876225092,75058848482372,w106,w158,w61,18446738554676574970,w166,w124,w192,w107,w139,w194,w140,14766965554206919918,14719114078010526788,18446463333172183210,w55,w125,w141,17361652519204354810,w108,w159,w73,w86,18446740762289765628,278159262022908,w81,18446475848706886668,13245679143948,w74,18446515585744318512,w142,18432107379212156928,12316969972951591662,18446463479201071308,6148895926524396612,1085099281151364108,12297904441321516782,17361654726817545468,w95,w196,6147507294877799760,14754017507706719424,281406257299440,12320347724212513530,14703351238792891404,3689345503322124336,12297917687000660730,14757448241684217084,14757183328101338124,14757170958595522764,17361657973812822000,w87,w63,280366875213566,13524516048731159472,18446683364346808520,w88,w58,w160,262559940800204,14465782733441386688,w109,192062347587246,12297833797699415726,3732415143318664140,18445899635894321148,4919150444686890308,3472331594762564400,18068717411758045888]
def q39d3 : List (List Nat) := [[w70,w1,w146,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l3 : LevelN true q39T 3 q39d3 := levelStep_fast (nl := 0) (nx := []) [] q39cfg (LevelN_nil true q39T 2) rfl rfl (by decide +kernel)
def q39x3 := toC16 q39d3
theorem q39n3 : 1 = q39d3.length := rfl
def q39d4 : List (List Nat) := maskRows q39W [1,0,2,13] [3375692,112487,367607,114519,11202406,15371,63325,41531,6304163,3035315]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l4 : LevelN true q39T 4 q39d4 := levelStep_fast (nl := 1) (nx := q39x3) [12,12,21,38,21,10,10,21,38,10,14] q39cfg q39l3 q39n3 rfl (by decide +kernel)
def q39x4 := toC16 q39d4
theorem q39n4 : 10 = q39d4.length := rfl
def q39h5 : Array Nat := #[12359,131151,6259,7317,9367,10363,5308,3261,4255]
def q39d5_0 : List (List Nat) := maskRows q39W [0,1,3,2,4,6] [2795,3367,8605,206421,8655,204885,1383,204679,8727,1367,137246,11918093,8799,88478,8855,429211,80667,2959,8911,244187,137179,8975,9039,119059,60679,9111,81487,4191,79307,1392603,633819,1515,234765,195471,3758,3822]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l5_0 : LevelN true q39T 5 q39d5_0 := levelStep_fast (nl := 10) (nx := q39x4) (hExpand q39h5 5 7 32 128 [0x1972652cb9329797539ce2239ce72f4bff,0x1ca5a9a2beb9c44222ed4b94bb5eb52dedb6b,0x3b6bbbe222f2052bffd4ad55523925e8e89200,0x6cff4b1277b232b5d84925ffed94bd,0xf456209045da3803167388edc52a976472bfa8e,0x281f599fe08dc7a3b9e43fd2e077b724,0x55eb34afc45c52c9ff94ae9d94b2e4ca5]) q39cfg q39l4 q39n4 rfl (by decide +kernel)
def q39d5_1 : List (List Nat) := maskRows q39W [0,1,2,5,3,12,4] [533585,238275,4763,18503,6047,6039,4527,1583,429583,1823,18643,18773,196879,1327,197391,197831,196423,3231,3631,18839,3101,935,3995,740231,470805,89459589,1063,3303,5787,2855,18991,3247,6171,429839,434187,373842]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l5_1 : LevelN true q39T 5 q39d5_1 := levelStep_fast (nl := 10) (nx := q39x4) (hExpand q39h5 5 7 32 128 [0xf1117ce6445ddded90482aa029245555260,0x7feabfd3026049659f8b2eacfd108bb445ddda392488,0x5115555548d4922d1c7800823a79ff73bd,0x324812403ff64c0092db77a60,0x908489603bd902e490848990,0x4599fe08dde1dee24599fe01b0b3,0x31ad924006164196609adb0092c9a0,0x3b6d91c8e476ca548ec8e]) q39cfg q39l4 q39n4 rfl (by decide +kernel)
def q39d5_2 : List (List Nat) := maskRows q39W [0,1,4,2,3,10] [1647,254095,943,166299,79503,165923,79899,167063,2103,9565,9631]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l5_2 : LevelN true q39T 5 q39d5_2 := levelStep_fast (nl := 10) (nx := q39x4) (decHints q39P 49 [7188021242140316421,6141902422955967420,2500259134976737510,5384945482469222331,1035]) q39cfg q39l4 q39n4 rfl (by decide +kernel)
def q39d5 := (q39d5_0 ++ (q39d5_1 ++ q39d5_2))
theorem q39l5 : LevelN true q39T 5 q39d5 := (LevelN_append q39l5_0 (LevelN_append q39l5_1 q39l5_2))
def q39x5 := toC16 q39d5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39n5 : 83 = q39d5.length := by
  simp only [q39d5,List.length_append,q39d5_0,q39d5_1,q39d5_2,wireMaskSize,wireBankSize] <;> rfl
def q39h6 : Array Nat := #[16643,10503,12495,8407,6367,524579,22948,223653,18791,20779,14639,2355,4407,29112,27065,379,24895]
def q39d6_0 : List (List Nat) := maskRows q39W [0,3,2,1,4,15] [607,2783,2781,4637,4687,4751,3355,2167,321487,631,495,431,4831,4895,4987,5023,1403,1375,1371,1215,575,63,5087,379991,379855,5151,5215,90959,3407,91023,3471,5279,5343,88855,90199,89751]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l6_0 : LevelN true q39T 6 q39d6_0 := levelStep_fast (nl := 83) (nx := q39x5) (hExpand q39h6 6 8 64 256 [0x86666f21a81b652e88f7033308e59,0xe66666665f372de86ca73092444453,0x2d7447b99999999999999997cdca4c0a9,0x4911112491111249ccccdddddddd,0xeeeee6666666666613e491111249,0x39999999999998f3332fefdb6da11,0x1116db11116dbcccc49a492492,0x52ccccccccccccb96e511111111cccc,0xe666666666665f1729302c491111249,0x8888924e064e05f33333332c922331818,0x926c9960549ff30dd0324d40b1350226c933a,0x130f164d5d4376666740332ec900092068d9,0xdddc374c926abe72fc3736a7502339c3740dd4374371,0x12669a24926cd932cfe70ebf55553a81c,0x1a00984e7c8024c1b41de807103bdc00cd,0xe668026d778e7a01ccb2c3af30ea222020233,0x342103d2843a8505008084e84743794d310,0xc0f08f46620010342339ca1c05043707447bdcc,0x7bbcf3a9b402320888c3750f1311e3811aa,0x88800ce1b8478e38e2a04b8a181801081a1010101,0x109f1396a1ba06e750395c44f56f30e8d857103f3d0d87587b,0x4761d53a89eccc0c0cc99d0e753687bd10,0x8c0f7733333399e86ce67309293e5b5d,0x223dcb817c0c2399966c9266667d373,0x4d1a24d99c3c4c9aaa86e00c0c0bbcdcd,0xcb0ea01cf09b5de78e800587281b609764,0x10eddddf30ea00484a1e4a0902881b86e00,0x192cc90dc4081020db6d90217f7edb,0x16d5c974db7fffedb6d8102c90875,0x21285051240903649492249249,0x124949a492492492b96e5babaaa,0x1aa11e8f464a1bcee7781de7794d31001,0x88ef21a81b6090088ddd88d4376664373,0x2d986ecccc2390dc4c10036ce60364cc9,0xe65199cc00e80f7a03decea62202249,0x9cc]) q39cfg q39l5 q39n5 rfl (by decide +kernel)
def q39d6_1 : List (List Nat) := maskRows q39W [0,2,1,3,4,14] [263259,88015,58959,88735,78431,5407,5471,823,1847,2847,5535,495,431,1207,567,3567,3535,3631,3599,5599,5663,5727,5791,63,477135,5855,5919,2335,2333,389911,60943,3679,5983,1503,1495,6039]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l6_1 : LevelN true q39T 6 q39d6_1 := levelStep_fast (nl := 83) (nx := q39x5) (hExpand q39h6 6 8 64 256 [0xe492661c1cc908f43b2119ca37326e5bf,0x926e4ba366e1ba73909ba921b8dc0c926c9,0x3649b875bfbaba364d196f79681b821c0,0x1d875d00c822b87b1d8756a083333333333374f9,0x2488eeeea6d7447b999999bbbaadb,0x594ba23dccdd364911ddce739be6f9d,0x3b39e73997cf3cf1ff99bcecff776efe73f,0x19cb9b9a0001b79997aadb76976e4823b,0xdf7b7cddddc9704904b9bb801b99b349cdb,0xaecf8e8073cce7c4cf9fffff9fdcee649,0x9ff9fc133f6fea72d7f9f2514519c139,0x49f3f39dcee64d5556ee1cf824e7cfc141,0x2bd62cc5cd6ee6414ee9d3bbba4c12c3af9,0x4a5eaabc92408733999804c92483,0xd050124924a49124ff3cfa505492,0x3555492497f3fca494ffc92bfcf9,0x40039f9804c9a0e01b6db82b6db6db,0x16db640810204087fffd713affff1,0x8887339d4c6c027cd088d204d30621d,0x777b70ebc5f733a9b40223c4b2d0ceab91c,0xe6666666673cc371d0e7536ba23dccccc,0x1cccde4355b6ca5d11ef37673337379,0x3b6013f39874a4c1b5d11e9261b8d9,0x3e5bf346893e7c9ff00c0c0ddddf,0x3fff3cddc4daef13ee0066ee5eeee62,0x1b6dda5d92fa01b7bbb7ff77fa2223d,0x23d1e37e87898df17129fbbbbb9dce8ff8a,0x2d3dd1010dddd10101010dd82cdddfff,0x1ff82d9f139777f7777777ffff79dbd977882c,0x1ddccddf9ffa289f27cdcfec9ffa82d,0x7fea8f933fccc86ecccccc86ecccc50dc92,0x111de79d50dc9a487bd186e182eea82fccccccd,0x79bd569a497447b98ad211ccccccc,0x39fcf3f7cdc187acc497a8314222292dfd,0x2ba23dcccccccccccccccc832e798334a0d12,0x50888a49418a1111492ccccddddddd,0x777777773333333333312f490888a,0x292]) q39cfg q39l5 q39n5 rfl (by decide +kernel)
def q39d6_2 : List (List Nat) := maskRows q39W [1,0,3,2,4,11] [195023,79119,6111,6175,6231,6303,6367,6431,399311,70287,332631,3743,3807,6495,263119,263895,263383,6559,671,6607,6671,2399,2391,2299,60623,6751,699,495,447,431,763,2747,6815,6879,6943,63]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l6_2 : LevelN true q39T 6 q39d6_2 := levelStep_fast (nl := 83) (nx := q39x5) (hExpand q39h6 6 8 64 256 [0x29a86e5697c1a25fe9aa5461b9b2e0d52f,0x5b6d1706cd26d382f4be0c52a460809f884,0x1afccccccccccff6db3bffa9b652,0x1e88f4bccccccc799bf7a9b6ca5d1,0x8f7edb673333333333333333fffdb,0x5b64444596db11116db24cf0bc,0xb9b4528929a9a4aab79e77269a59daa,0xf71bc4b79bdcb4d2cced5f4996d5a,0x2aac9c78ff9be6e5f4925cfe6ee779a,0xf535356bd7a6a9519e3cc693753,0x6a668d55133ab9dd7cfeaa1ba9cd9233,0x3dee0e4e742363decc49c1ccbccc93b9d,0x73b92666671c4371837244663bcf3a9b43d1,0x61b8607bb28f73b99999bcdeab6d94ba23d,0x3c5d9838244733b9dce65be6e25253984889,0x149f2dae88f49261ba0dc9b838329f2dc371,0x68c861b89344d4e5aa86e19c0f08f7a33111a,0x33111ef789ce8673aef651d11d1ad11dd1,0x1944478839e2596a73aaef6c37776f0327bf3,0x7733536ba1c77f7003376f55b6ed2,0x1ec97ddbddbbfdb9cef7775b6e49cb3dd,0x1dd6db6ae4b9377777775b6d2492,0xb496eaddd492249dddd249dddd,0x1babadddd927c4f03024df92e4b92fb7dfd,0x1dddddeef7fffd34f76e73bddddffff,0x649f13dd83adddbffbf83bb92e4ddfddddddd,0x3ffff3ddbd960f3776483addddbbff83db83efb83f,0xf999bbbbfbb920eeeeaafeec033773390,0xe26d7780e84c3989f00e2739deeeef6ee4b,0xeeddffc3c43c4fccccffefefffe5f813813bbff,0x197fdb552cb5ffceeb5be9b5ff0810829a,0x30852cb399999dfdfffddcb2d4094095407f1ccf765,0x65e203ef9be7ff9ef3de7bdbec07f1bb3ddbd9379,0x3bbf2fff7b81812c0940873cf29a7c738019dd,0x3bdef37d4dae7980fe25812e203f9e604b800b00e640,0x3b99b81ce26d077a01c421f6739ce1d61d79dc0,0x70376f777e5dbe7536bbcf1d]) q39cfg q39l5 q39n5 rfl (by decide +kernel)
def q39d6_3 : List (List Nat) := maskRows q39W [0,2,1,3,4,6,9] [7759,7695,7887,7823,13983,14111,3671,111,863,847,2391,1111,14239,14367,545551,546199,14495,783,6447,3867,3103,3099,815,814,2223,3999,3997,3887,3883,3119,3115,3759,2479,1455,14637,4015]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l6_3 : LevelN true q39T 6 q39d6_3 := levelStep_fast (nl := 83) (nx := q39x5) (hExpand q39h6 6 8 64 256 [0xdcee7777f7eae4b92eefeeffffee73bf,0x1fff6db927c4efefdb6dab92e46dbf,0x1fff6db6ccecdddf37eee4babbbfbb,0x79884249249492249be6fd2692ba,0x37492497f3fca494e7818124924977bd,0x77bc40973cf79ef29a7779610881799777cab,0x16dda5724e7777777cc0949c5ec1e4ef76ee4,0xdedfedceeccecdddfdfc1f5c97573ffbb,0xdfdfdc9ffffe9b5cefc22c4adff99d9bbb,0x65b92ebee11a11e77777f0ebceeafe52fe52e39,0x3f08bff091fbbb109093bbfbb0eb0ebbabe2112812812884ff,0xc4aff1ba13ddf00894c09e6e66824c1b5d,0x871df9c08718181f025c408779ec086eef77bfe9a,0x17baa129a33f3f2ddfc097d7fc25fcfefefe5,0xfef3fbbddeec90212ce7f2cb02177ffba4e1c,0x26edebdf4925cfadd5de6ba92493,0x149249248924924926e5bfbaba,0x7ebe9129b4d7af4e13152a49bccc,0x733333333333333333fffdb6d9111,0x4596db11116db6f12cdf0dc6db,0x9ced0748102040b8356db20419099,0x243c3db6dc1a8437057fffb6db84da86e9d3,0x16dffffb6da28a5f09c97faa5449,0x24b2d9709bffff5555edfbaa6ea13da,0x524924924d248925b6db249,0x5b6ffffdb6db4515022ad7af4d3,0xb64a550ddeffdf7afb8019d4bbbffbd,0x2db75d6eaaa9d571c57bffff75022db,0xba86ee2b886eaaffff6db702350dd50ddfffedb,0x2ffffdb6dc27bf6db6cc372b27e1409f,0x3e59a3461b8c371f3edb2e144d1a2fdb,0xb30dc61b8fc291ff70a2cd1affff65d43743753,0x7db6ffffdb6db6ee68ffff9750dd3,0x3539ce7fffe5c28b6e05270dd32db9ce73fff,0x3ee145ce1ba7029fffee135ce1ba7028db7fffedb,0xb6eaa1ba1ba733333aababaaa964f97e4921ba4,0xb4eeccecdddcb7f755725d4374e73babb,0x1ba811921bbfe0465333397ebe5811b96e5fffffaf,0x6bffdfbffa86ea93fffeaaa9b6dbfff,0xfd49253a7ff023ffedb6e04599ccdc08abf,0x7ffe9b6dc08c37437408d381186e86e811f7fffeea045b,0xb]) q39cfg q39l5 q39n5 rfl (by decide +kernel)
def q39d6_4 : List (List Nat) := maskRows q39W [1,0,2,3,4,5] [302027,7391,463,7455,3311,863,855,1431,1199,559,879,871,1455,1447,1903,1263,751,2735,7519,186715,282843,7583,7647,7711,188815,3983,188879,4047,185947,7775,7839,7903,7967,1631,175831,8031]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l6_4 : LevelN true q39T 6 q39d6_4 := levelStep_fast (nl := 83) (nx := q39x5) (hExpand q39h6 6 8 64 256 [0x186e86e86e86e86e86e86e811ffff7022e1ba1ba1ba1bbfffdb6dbf,0x1fff709edfb6db641b598b43f71bc,0xf42bac999b3e7db6db346afefd2,0x2ae4ba6dbffff6db6eab0301d5da,0xf577ff7f7dbebeb6da84c65949fbf,0x2e9d269124e1c3fcf3faf5fa492,0xaf50a6bf9fe525bfabbcd749249252,0x52249ffe6151284e495555249429aae6b9,0x524b7774925248a249dddddddd,0x7777777752f49555525e924f52d,0xea6496cfc22db7094957d3a6d32cb,0xc213b49ba8556ea914d7c29a5489f895af,0xaf492f8565e49249307f08108d0976ee1292aa,0x6aaaaa9249284e4a1592489249249,0x9307f0af08d0b1555555548af5e97c2b25489,0x24924dc213b4bfea167feabe10611ffebe92,0xa48a50ac97a5492249249249f85a,0x3f08ff50b7f55555552555526aaa8d1aba,0x6eaaa04abe04be4bbba8113566eee5bfbaaba,0x1aaaaabbbaffaaaa54aaa8d1a965812ab,0x1812b97ebeaabfd57a35e6e5fbfffaffa,0x1f97fffe8073bdcde43536ba23d01101,0x8cea77def1777def446efbdaa119cf8965812,0x1ef6f8be38812d9364ef6aa4ddbdc00cdef779,0x795cb6f94bb25f799249398afe64101010111,0x8f733ba1cea6d0f440607bb3a988d733c0,0xe0407f177ddeecb2f101f77cf09b5de78ec07f173,0x6eaeef8bfba5724e777777527173abfff,0x1f6dbaaaabfbf6db6ae4ba6dbfff,0xfb6db66acdddf17c5d3baaabbbbba,0x6aaa8924925248926f8b952692,0x375749249555524970dbaaaef78e38,0xb742350dd0b955dec3755704e1c28eeeeaf,0x52555bbbbbabd34976abbeb09cdd,0xeeeeab4d24bb57d27755a574b5b,0x4261789666ee7683a400b6419c0c0,0xb7a96a7bbb69764befdb6ef0031b,0xec2a24bf61292d7abbc71d828fff848f6db84af,0x170bbf55cd7d7c2ef150bdceeffae57ff7fabbd,0x577770032e2c38bea5deeef5baa755c7b,0x7fdb]) q39cfg q39l5 q39n5 rfl (by decide +kernel)
def q39d6_5 : List (List Nat) := maskRows q39W [1,0,3,4,2] [4063,479,4095,1471,1455,39291,82967,2079,863,4127,83055,4159,4191,4223,1055,4255,4287]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l6_5 : LevelN true q39T 6 q39d6_5 := levelStep_fast (nl := 83) (nx := q39x5) (hExpand q39h6 6 8 64 256 [0x1dd21ba5b76130dccd38db79d0aeb,0x2607e08b03020a760d9eeeec24eb6dc216eeec24eea,0xb6e1092ef1c777617f5c3060604ef7777753,0xb6ed2ec97ddd6ddd55560603aae38a,0x1be2e2c777777bbd6dbebebdda87ba87bdddd,0x2db75c5449eeeeb6db85587be3887bdddddddd,0xb6dc2feeff777bddaafaaaafa812a861812fff,0xd4312f5ceea68c31a5e9270c0d2eb7de9,0x249fe2b8fa862ff010985e77b89b5d0dd,0xe8f404044044460e6739d4c6a86b030273,0x377b7def6f55b6ed2edeeedf6f9bbbb,0x1b92ee17a1864864c00ce79def7536bbbbde79965,0x1e3811865adafdef75bddaae3fea1938ffff862,0x7bda6ff777446c261dccea6d7447b3d,0x3f5fb2cb8181bbbbffff2f1c7777a9b5d,0x79e3bbb81813bddedeeef7aadb769764,0x1beedeedffddc97fa4e1c3861ba19894b8,0x78502292aa86ea85cde79dec08a6976bae1b9bea,0x1863865a558709296f37bdb4d2ef7adf78,0x1b5695593870ff37cdc33fa492f5cfa,0xf7bbfbdeb7d]) q39cfg q39l5 q39n5 rfl (by decide +kernel)
def q39d6 := ((q39d6_0 ++ (q39d6_1 ++ q39d6_2)) ++ (q39d6_3 ++ (q39d6_4 ++ q39d6_5)))
theorem q39l6 : LevelN true q39T 6 q39d6 := (LevelN_append (LevelN_append q39l6_0 (LevelN_append q39l6_1 q39l6_2)) (LevelN_append q39l6_3 (LevelN_append q39l6_4 q39l6_5)))
def q39x6 := toC16 q39d6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39n6 : 197 = q39d6.length := by
  simp only [q39d6,List.length_append,q39d6_0,q39d6_1,q39d6_2,q39d6_3,q39d6_4,q39d6_5,wireMaskSize,wireBankSize] <;> rfl
def q39h7 : Array Nat := #[399,37649,54035,58133,29463,21023,16815,49719,41659,46012,33725,914239,2097615,8671,12903,25199,4607]
def q39d7_0 : List (List Nat) := maskRows q39W [1,0,3,4,2] [1087,543,1279,319,2143,511,1599,1311,671,2175,2207,1343,1119,895,1151,415,351,927]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l7_0 : LevelN true q39T 7 q39d7_0 := levelStep_fast (nl := 197) (nx := q39x6) (hExpand q39h7 7 9 128 512 [0x3fffe057ffe05a05fffec0c7ffe40cfffa81a,0x78fce06fffc0fe073fffffffffef,0x1e7ff2df2dfdd81dddd3333dddd3333ddd,0xeff039fbd81e7b02b03ddef7bf7ef3e7ff21f21f,0xec7040f91b04071c041bf5ec10bf044f6ea7b91c19a8e08c0,0xbd8248e082582682731b051053a6fbe7aed3ffff055ff82b,0x3ffbffcffae39ffc7ffff059ff,0xfffffff21f21fdd82dddd3333dddd333,0x27bbbaf607a0abfef6bf05cf60bdfbaa3820c320c5ee6c192,0xc199879068f60d4c7ef607bf82cef7bdf06dbf60df9c1c7,0x60e4cb7cb7f63820e8bd83b37859ec1e41ee9bef9ebb4ff,0x7ffe0fbff07ffdffe7fd71cffe3f,0xfffdfffffffffb6ddd6ddd333,0x13b6db6dddddef7bdfeff6db7ef,0x3bcf9d261009b08244213d8217b05e4421eb42236c2299441f,0x3fd6846b08fb49a7b090a125ee34256425ea30f6130a84d,0x98d6d3ffffe13bff09ffc287ff3feb8,0x79ffc7fffffff7fffffe924dd,0x3b0a3bba666776ed3a7bbbb6c285b614ad,0x6c29ffedb96d545b0a90ab6da077bdef,0x3edfefdfbcf9db0ad6dd666d85737c83,0x6d6b6db6eb69fffff0b1ff859fff85a,0x616fffec2e7eb8e7ff1fffe0dbffff,0x2bfffffda3d23d19285d491999a4942f23,0x1333492fbf7efdfd7e924befd6,0x2cccb3316e6e666669b9c6b3165ccc,0x3734d98ffeb1660cccdc1ffffc2ff,0xff0c1ff6ffdff38fce187ffc0fff,0x7fffffff5ffeccccb33169999a,0x1dccc46666b162589286249431aaa1912,0x55ffa09c921f77ec1bfdfbfa5fa,0x7efd69042192865491b9c69246e63492,0x3ccf9c1c73e7f7e8007000041443fae,0x6199dae0219c00667048706a67ae768001d384c,0x274cc00346a3cd47807007fe1a3f,0x7c34ffe1abff7ff9ff438ffff073ff,0xffff007003e514feec35eee8004360dd,0x1dd021b4000017d86ebed2c820bb6d66,0xb33c21f22d86fb6db6e4385b6a871a2d872873,0x1b6d02c3a5b6d2d98b68752de16f2d6b6d,0x36d66667df7dfa4c20136159fe4c1093df8768f46690480f,0x251501f61d2930ef6db5f6878687987a80f28a80f261be1deb56,0x34987bb0f84c7a26c6c25140987d2a1f89101ec5317c887f,0x12e0bc8f6d261de200b4d10391045e47a441a8842c3c8852e219e0,0x25904174926c7a3310f08288b49877b10f4b68882e226228b,0x5e16f2b445d88c6a4d25e314d7d88db6fb6202d,0x1b6dcb6aa2c475b43efbefdb0836d666,0xb4083efc085b6d887accccd11f020fbf0216db6c485,0x6d6666]) q39cfg q39l6 q39n6 rfl (by decide +kernel)
def q39d7_1 : List (List Nat) := maskRows q39W [1,0,3,2,4] [1631,255,239,1663,223,207,959,639,2239,607,287,2271,383,1375,2303,575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l7_1 : LevelN true q39T 7 q39d7_1 := levelStep_fast (nl := 197) (nx := q39x6) (hExpand q39h7 7 9 128 512 [0x15d6ae96eeeeeeea496eeea58aa,0x62452552512482724816f96ca24d24916e,0x96e4926733924b638363835b5942ee6662865,0xe7c894cccf912b912daed733332893598a25d44c2,0xa4e8e08e0726cccc4d97332e333336662,0x1811cc513399980666644d44de081d81f82d83a6844851689c89dc,0x1c89e89f81186686b811687888868978928988118a08a18116cc668a268118118a3c8a4,0x18a5ccf914d999d25971b332e66453e0c8a8c,0xe60d234bd6d6598b5dae2d8b64b31454a,0x12de16e5989999962c5d6a4ba58aa,0xa8aa8ab492b158924139243777777752,0xad5a96eeeb43cc44b24a25d44c28a94e739c92,0xc56a8ae499cce493924e5ab625e26229d457c5828b18b2,0x5393b608360ef6117615f5dae87587a88a88f7459c5a39d16b16ce38e0,0x4de1946f9b8dc0433800f950487de45bbc29e3ee8e0,0xc503c745980045c00007151f8e022e400f2950fa55,0x5e45d00039158e4f3008b83e445d9706a7c005d,0x4a8bc2e218aa5a8128bdc8be2f1d17ea30045c0320cb320c83,0x171b80021b016516f971c11425ba2d001170007151f8e,0x10000008c11bbbb7ddbedb6d492,0x756eeedb630ac61db6da93249ce73ad,0x6daa8aeb68b55b6db6a4c92d,0xc146c1e56846dacb3167cccf9189aed7566688b,0x1ab331456e462e666646338a29d6ab52495,0xb463d66b6ac598333232305f6326dbed,0xd8cab6c65db6dca2d8cc8cdb6d0360a760f6d,0x1847b6a85eccc5aed75b6c4655998a2b9d1f91f8e,0x1b6db55b19d6d598a33f175a92e92,0x164932596d4132486eeeddda92,0xaddddacd5264939ce75a95aab56,0x149237cdfa49d363700043683e4c261f9058d0,0x34987b26c4839a2899d16a045c801f8d1261f498867e34ab463d,0x6339800280000008d30e4d84a6c02d,0xfb1a96df6d8d5b6c6b002db96d4283,0x17cdfb6d3636000b61f2daccccd16c00,0x8b5ada00a00000d76bb5b59662,0x80067cccf8e666659989c0018ecc,0x3998e4d99880032e665c6000400,0x40012eb525d251ae928d85546ca4a8,0x10021bbbbbbba924068018a2992899,0xa48002304249467a0234c0000400]) q39cfg q39l6 q39n6 rfl (by decide +kernel)
def q39d7 := (q39d7_0 ++ q39d7_1)
theorem q39l7 : LevelN true q39T 7 q39d7 := (LevelN_append q39l7_0 q39l7_1)
def q39x7 := toC16 q39d7
theorem q39n7 : 34 = q39d7.length := rfl
def q39h8 : Array Nat := #[11825,10818,11331,39,32799]
def q39d8 : List (List Nat) := [[w1,w0,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l8 : LevelN true q39T 8 q39d8 := levelStep_fast (nl := 34) (nx := q39x7) (hExpand q39h8 4 6 16 64 [0x123162cdab772edebf81c389c7932e6cfa34ead7b1dbb9,0x1dfc38f279f45ebd9]) q39cfg q39l7 q39n7 rfl (by decide +kernel)
theorem q39L : LowN true q39R q39T 9 := lowSearch q39B q39l8 (by decide +kernel)

def q40T : Nat := 12591216820414643452
def q40R : List Nat := [0,1,2,3,4]
def q40E : List (Nat × Nat × Nat) := [(0,23,22),(1,2,0),(2,4,0),(3,20,28),(4,6,22)]
theorem q40B : baseOK q40T q40R q40E = true := by decide +kernel
theorem q40s0 : SliceProp true q40R q40T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) q40B q9B q9L (by decide +kernel)
theorem q40s1 : SliceProp true q40R q40T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) q40B q15B q15L (by decide +kernel)
theorem q40s2 : SliceProp true q40R q40T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) q40B q29B q29L (by decide +kernel)
theorem q40s3 : SliceProp true q40R q40T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) q40B q32B q32L (by decide +kernel)
theorem q40s4 : SliceProp true q40R q40T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) q40B q37B q37L (by decide +kernel)
def q40Z : List SliceD := [(1431655765,5,[1,2,3,4],false),(858993459,4,[0,2,3,4],false),(16711935,5,[0,1,2,4],false),(4278255360,5,[0,1,2,4],false),(4294901760,6,[0,1,2,3],false)]
theorem q40Zok : ∀ a ∈ q40Z, SliceProp true q40R q40T a := (sliceCons q40s0 (sliceCons q40s1 (sliceCons q40s2 (sliceCons q40s3 (sliceCons q40s4 sliceEnd)))))
def q40C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(1,[]),(4,[(1,1,2)]),(4,[(3,1,2)]),(2,[]),(3,[])]
def q40t : Tabs := (q40C.map (mkCut true q40Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,18,19,20,21,23,25,26,27,29,31],[0,1,8,9,16,17,22,24,28,30])
theorem q40tp : TabsP true q40R q40T q40t := mkTabsP (cutsGood q40Zok (by decide +kernel)) (by decide +kernel)
def q40PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,8388608,33554432,67108864,134217728,536870912,2147483648]
def q40QM : List Nat := [1,2,256,512,65536,131072,4194304,16777216,268435456,1073741824]
def q40C16 := toC16 q40t.cuts
def q40K16 := toC16 (q40t.kws.map mkKwM)
theorem q40cfg : DagCfg true q40R q40T q40E q40t 7 7 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) q40PM q40QM q40C16 q40K16 := mkDagCfg q40B q40tp (by decide +kernel)
def q40P : List (List Nat) := [[0,1,5,2,3,4,6]]
def q40W : Array Nat := #[w1,w0,w2,w5,w4]
def q40h6 : Array Nat := #[23,1096,4169,2619,559]
def q40d6 : List (List Nat) := [[w1,w0,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l6 : LevelN true q40T 6 q40d6 := levelStep_fast (nl := 0) (nx := []) (decHints q40P 17 [1216642829991870718,2115101214]) q40cfg (LevelN_nil true q40T 5) rfl rfl (by decide +kernel)
theorem q40L : LowN true q40R q40T 7 := lowSearch q40B q40l6 (by decide +kernel)

def q41T : Nat := 9851774511659941116
def q41R : List Nat := [0,1,2,3,4,5]
def q41E : List (Nat × Nat × Nat) := [(0,23,22),(1,2,0),(2,4,0),(3,20,28),(4,6,22),(5,2,34)]
theorem q41B : baseOK q41T q41R q41E = true := by decide +kernel
theorem q41s0 : SliceProp true q41R q41T (365072220245,3,[1,2,5],false) := mkSlice (w := 0) q41B q0B q0L (by decide +kernel)
theorem q41s1 : SliceProp true q41R q41T (5570560,3,[1,2],false) := mkSlice (w := 16) q41B q1B q1L (by decide +kernel)
theorem q41s2 : SliceProp true q41R q41T (23925373025976320,4,[1,2,5],false) := mkSlice (w := 16) q41B q2B q2L (by decide +kernel)
theorem q41s3 : SliceProp true q41R q41T (5570645,4,[1,2,4],false) := mkSlice (w := 0) q41B q3B q3L (by decide +kernel)
theorem q41s4 : SliceProp true q41R q41T (23925738098196565,5,[1,2,4,5],false) := mkSlice (w := 0) q41B q4B q4L (by decide +kernel)
theorem q41s5 : SliceProp true q41R q41T (1426085120,3,[1,2,4],false) := mkSlice (w := 8) q41B q5B q5L (by decide +kernel)
theorem q41s6 : SliceProp true q41R q41T (6124988953138320640,4,[1,2,4,5],false) := mkSlice (w := 8) q41B q6B q6L (by decide +kernel)
theorem q41s7 : SliceProp true q41R q41T (93823560602965,4,[1,2,3,5],false) := mkSlice (w := 0) q41B q7B q7L (by decide +kernel)
theorem q41s8 : SliceProp true q41R q41T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) q41B q8B q8L (by decide +kernel)
theorem q41s9 : SliceProp true q41R q41T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) q41B q9B q9L (by decide +kernel)
theorem q41s10 : SliceProp true q41R q41T (6148914691236517205,6,[1,2,3,4,5],false) := mkSlice (w := 0) q41B q11B q11L (by decide +kernel)
theorem q41s11 : SliceProp true q41R q41T (2459528347070365696,3,[2,3,5],false) := mkSlice (w := 17) q41B q5B q5L (by decide +kernel)
theorem q41s12 : SliceProp true q41R q41T (2459565876494606882,4,[2,3,4,5],false) := mkSlice (w := 1) q41B q12B q12L (by decide +kernel)
theorem q41s13 : SliceProp true q41R q41T (855651072,3,[0,2,4],false) := mkSlice (w := 8) q41B q13B q13L (by decide +kernel)
theorem q41s14 : SliceProp true q41R q41T (3674993371882992384,4,[0,2,4,5],false) := mkSlice (w := 8) q41B q14B q14L (by decide +kernel)
theorem q41s15 : SliceProp true q41R q41T (858980352,3,[0,2,3],false) := mkSlice (w := 16) q41B q13B q13L (by decide +kernel)
theorem q41s16 : SliceProp true q41R q41T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) q41B q15B q15L (by decide +kernel)
theorem q41s17 : SliceProp true q41R q41T (3689348814741910323,6,[0,2,3,4,5],false) := mkSlice (w := 0) q41B q17B q17L (by decide +kernel)
theorem q41s18 : SliceProp true q41R q41T (1080863910820577280,4,[0,1,5],false) := mkSlice (w := 24) q41B q18B q18L (by decide +kernel)
theorem q41s19 : SliceProp true q41R q41T (1080880403494997760,5,[0,1,4,5],false) := mkSlice (w := 8) q41B q19B q19L (by decide +kernel)
theorem q41s20 : SliceProp true q41R q41T (1085086035472220160,5,[0,1,3,5],false) := mkSlice (w := 16) q41B q19B q19L (by decide +kernel)
theorem q41s21 : SliceProp true q41R q41T (1085102592571150095,6,[0,1,3,4,5],false) := mkSlice (w := 0) q41B q20B q20L (by decide +kernel)
theorem q41s22 : SliceProp true q41R q41T (17294086455919964160,4,[0,1,4,5],true) := mkSlice (w := 12) q41B q21B q21L (by decide +kernel)
theorem q41s23 : SliceProp true q41R q41T (264913582817280,3,[0,1,3],true) := mkSlice (w := 36) q41B q22B q22L (by decide +kernel)
theorem q41s24 : SliceProp true q41R q41T (17361376567555522560,4,[0,1,3,5],true) := mkSlice (w := 20) q41B q23B q23L (by decide +kernel)
theorem q41s25 : SliceProp true q41R q41T (17361641481138401520,6,[0,1,3,4,5],true) := mkSlice (w := 4) q41B q25B q25L (by decide +kernel)
theorem q41s26 : SliceProp true q41R q41T (1095216660480,3,[0,1,2],false) := mkSlice (w := 32) q41B q26B q26L (by decide +kernel)
theorem q41s27 : SliceProp true q41R q41T (71776119077928960,5,[0,1,2,5],false) := mkSlice (w := 16) q41B q28B q28L (by decide +kernel)
theorem q41s28 : SliceProp true q41R q41T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) q41B q29B q29L (by decide +kernel)
theorem q41s29 : SliceProp true q41R q41T (280375465148160,4,[0,1,2,5],false) := mkSlice (w := 8) q41B q30B q30L (by decide +kernel)
theorem q41s30 : SliceProp true q41R q41T (18374686483949813760,5,[0,1,2,5],false) := mkSlice (w := 24) q41B q31B q31L (by decide +kernel)
theorem q41s31 : SliceProp true q41R q41T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) q41B q32B q32L (by decide +kernel)
theorem q41s32 : SliceProp true q41R q41T (18374966859414961920,8,[0,1,2,4,5],false) := mkSlice (w := 8) q41B q33B q33L (by decide +kernel)
theorem q41s33 : SliceProp true q41R q41T (281470681808895,6,[0,1,2,3,5],false) := mkSlice (w := 0) q41B q36B q36L (by decide +kernel)
theorem q41s34 : SliceProp true q41R q41T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) q41B q37B q37L (by decide +kernel)
theorem q41s35 : SliceProp true q41R q41T (18446462603027742720,9,[0,1,2,3,5],false) := mkSlice (w := 16) q41B q39B q39L (by decide +kernel)
theorem q41s36 : SliceProp true q41R q41T (4294967295,7,[0,1,2,3,4],false) := mkSlice (w := 0) q41B q40B q40L (by decide +kernel)
def q41Z : List SliceD := [(365072220245,3,[1,2,5],false),(5570560,3,[1,2],false),(23925373025976320,4,[1,2,5],false),(5570645,4,[1,2,4],false),(23925738098196565,5,[1,2,4,5],false),(1426085120,3,[1,2,4],false),(6124988953138320640,4,[1,2,4,5],false),(93823560602965,4,[1,2,3,5],false),(1431633920,4,[1,2,3],false),(1431655765,5,[1,2,3,4],false),(6148914691236517205,6,[1,2,3,4,5],false),(2459528347070365696,3,[2,3,5],false),(2459565876494606882,4,[2,3,4,5],false),(855651072,3,[0,2,4],false),(3674993371882992384,4,[0,2,4,5],false),(858980352,3,[0,2,3],false),(858993459,4,[0,2,3,4],false),(3689348814741910323,6,[0,2,3,4,5],false),(1080863910820577280,4,[0,1,5],false),(1080880403494997760,5,[0,1,4,5],false),(1085086035472220160,5,[0,1,3,5],false),(1085102592571150095,6,[0,1,3,4,5],false),(17294086455919964160,4,[0,1,4,5],true),(264913582817280,3,[0,1,3],true),(17361376567555522560,4,[0,1,3,5],true),(17361641481138401520,6,[0,1,3,4,5],true),(1095216660480,3,[0,1,2],false),(71776119077928960,5,[0,1,2,5],false),(16711935,5,[0,1,2,4],false),(280375465148160,4,[0,1,2,5],false),(18374686483949813760,5,[0,1,2,5],false),(4278255360,5,[0,1,2,4],false),(18374966859414961920,8,[0,1,2,4,5],false),(281470681808895,6,[0,1,2,3,5],false),(4294901760,6,[0,1,2,3],false),(18446462603027742720,9,[0,1,2,3,5],false),(4294967295,7,[0,1,2,3,4],false)]
theorem q41Zok : ∀ a ∈ q41Z, SliceProp true q41R q41T a := (sliceCons q41s0 (sliceCons q41s1 (sliceCons q41s2 (sliceCons q41s3 (sliceCons q41s4 (sliceCons q41s5 (sliceCons q41s6 (sliceCons q41s7 (sliceCons q41s8 (sliceCons q41s9 (sliceCons q41s10 (sliceCons q41s11 (sliceCons q41s12 (sliceCons q41s13 (sliceCons q41s14 (sliceCons q41s15 (sliceCons q41s16 (sliceCons q41s17 (sliceCons q41s18 (sliceCons q41s19 (sliceCons q41s20 (sliceCons q41s21 (sliceCons q41s22 (sliceCons q41s23 (sliceCons q41s24 (sliceCons q41s25 (sliceCons q41s26 (sliceCons q41s27 (sliceCons q41s28 (sliceCons q41s29 (sliceCons q41s30 (sliceCons q41s31 (sliceCons q41s32 (sliceCons q41s33 (sliceCons q41s34 (sliceCons q41s35 (sliceCons q41s36 sliceEnd)))))))))))))))))))))))))))))))))))))
def q41C : List (Nat × List (Nat × Nat × Nat)) := [(32,[]),(35,[]),(10,[]),(35,[(2,0,1)]),(17,[]),(35,[(3,0,1)]),(4,[]),(35,[(0,0,1)]),(36,[]),(9,[]),(32,[(0,0,1)]),(32,[(1,0,1)]),(35,[(1,0,1)]),(32,[(2,0,1)]),(32,[(3,0,1)]),(35,[(2,0,2)]),(21,[]),(35,[(3,0,2)]),(35,[(0,0,2)]),(19,[]),(25,[]),(32,[(1,0,2)]),(35,[(1,0,2)]),(32,[(2,0,2)]),(35,[(0,0,3)]),(35,[(3,0,3)]),(28,[]),(3,[]),(35,[(2,0,4)]),(34,[]),(31,[]),(8,[]),(32,[(1,0,4)]),(35,[(1,0,4)]),(32,[(2,0,4)]),(35,[(0,1,2)]),(35,[(2,1,2)]),(35,[(3,1,2)]),(32,[(1,1,2)]),(35,[(1,1,2)]),(32,[(2,1,2)]),(27,[]),(2,[]),(35,[(3,1,3)]),(35,[(0,1,3)]),(35,[(1,1,3)]),(35,[(2,1,4)]),(32,[(1,1,4)]),(35,[(1,1,4)]),(32,[(2,1,4)]),(35,[(0,2,3)]),(35,[(3,2,3)]),(35,[(2,2,4)]),(32,[(1,2,4)]),(35,[(1,2,4)]),(32,[(2,2,4)]),(35,[(2,3,4)]),(32,[(2,3,4)]),(35,[(0,0,1),(3,5,2)]),(35,[(0,0,1),(1,5,2)]),(22,[]),(23,[]),(32,[(0,0,1),(1,5,2)]),(35,[(0,0,1),(3,5,3)]),(35,[(0,0,1),(1,5,3)]),(33,[]),(32,[(0,0,1),(3,5,3)]),(35,[(0,0,1),(1,5,4)]),(32,[(0,0,1),(1,5,4)]),(12,[]),(14,[]),(11,[]),(35,[(0,0,1),(1,0,1)]),(35,[(1,0,1),(0,0,1)]),(35,[(3,0,1),(1,0,4)]),(35,[(2,0,4),(3,0,1)]),(16,[]),(35,[(2,0,1),(1,1,2)]),(36,[(1,1,2)]),(35,[(0,0,1),(1,1,2)]),(32,[(0,0,1),(1,1,2)]),(7,[]),(35,[(2,0,1),(3,1,2)]),(35,[(3,1,2),(0,0,1)]),(36,[(3,1,2)]),(35,[(0,0,1),(1,1,3)]),(35,[(3,0,1),(1,2,4)]),(35,[(2,2,4),(3,0,1)]),(35,[(3,0,1),(1,0,1)]),(35,[(1,0,1),(3,0,1)]),(13,[]),(35,[(0,1,2),(1,5,0)]),(35,[(2,1,2),(1,5,0)]),(35,[(1,0,1),(1,5,4)]),(35,[(2,1,4),(1,5,0)]),(35,[(3,1,2),(1,0,1)]),(35,[(0,0,2),(1,5,1)]),(35,[(1,0,1),(1,1,2)]),(35,[(1,1,2),(1,0,1)]),(35,[(2,0,2),(1,5,1)]),(35,[(1,0,1),(3,1,2)]),(35,[(3,1,3),(1,0,1)]),(35,[(1,0,1),(1,1,3)]),(35,[(1,0,1),(3,1,3)]),(35,[(1,0,1),(1,1,4)]),(35,[(1,1,4),(1,0,1)]),(35,[(2,0,4),(1,5,1)]),(35,[(1,0,1),(2,5,2)]),(35,[(1,0,1),(0,5,2)]),(35,[(1,1,2),(2,5,0)]),(35,[(1,0,2),(2,5,1)]),(35,[(1,0,2),(1,5,1)]),(35,[(3,1,2),(1,5,0)]),(35,[(3,0,2),(1,5,1)]),(20,[]),(35,[(1,0,1),(2,5,4)]),(35,[(1,0,1),(0,5,4)]),(32,[(1,0,1),(1,5,4)]),(35,[(1,1,4),(2,5,0)]),(32,[(1,0,1),(2,5,4)]),(35,[(2,2,4),(1,0,1)]),(32,[(1,0,1),(1,2,4)]),(35,[(1,0,1),(1,2,4)]),(35,[(1,2,4),(1,0,1)]),(35,[(1,0,1),(2,2,4)]),(32,[(2,2,4),(1,0,1)]),(1,[]),(32,[(2,3,4),(1,0,1)]),(35,[(2,0,1),(1,5,2)]),(35,[(2,0,1),(3,0,1)]),(35,[(3,0,1),(2,0,1)]),(32,[(2,0,1),(1,1,2)]),(32,[(2,1,2),(2,0,1)]),(35,[(3,1,2),(2,0,1)]),(35,[(2,0,1),(1,1,3)]),(24,[]),(35,[(3,0,1),(1,5,2)]),(35,[(2,1,2),(2,5,0)]),(35,[(3,0,1),(3,5,2)]),(35,[(3,0,1),(3,5,3)]),(30,[]),(35,[(3,0,1),(1,5,3)]),(15,[]),(35,[(3,0,1),(1,5,4)]),(35,[(3,0,1),(2,5,4)]),(35,[(3,0,1),(0,0,3)]),(35,[(3,0,1),(3,0,3)]),(35,[(1,0,4),(3,0,1)]),(35,[(3,0,1),(2,0,4)]),(35,[(3,0,1),(1,1,2)]),(35,[(1,1,2),(3,0,1)]),(35,[(3,1,2),(3,0,1)]),(35,[(3,0,1),(3,1,2)]),(35,[(3,0,1),(1,1,3)]),(35,[(3,1,3),(3,0,1)]),(35,[(1,2,4),(3,0,1)]),(35,[(3,0,1),(2,2,4)]),(35,[(0,0,2),(3,5,1)]),(35,[(3,0,2),(1,1,2)]),(18,[]),(35,[(3,1,3),(3,0,2)]),(35,[(3,0,2),(1,1,4)]),(35,[(2,2,4),(1,5,0)]),(35,[(3,1,2),(1,0,2)]),(35,[(1,0,2),(1,1,2)]),(35,[(1,0,2),(3,1,2)]),(35,[(1,0,2),(0,5,1)]),(32,[(1,0,2),(2,5,1)]),(35,[(3,1,3),(1,0,2)]),(35,[(1,0,2),(1,1,3)]),(25,[(3,1,2)]),(35,[(1,0,2),(3,1,3)]),(35,[(1,0,2),(0,5,3)]),(35,[(1,0,2),(2,5,3)]),(32,[(1,0,2),(0,5,3)]),(35,[(1,0,2),(2,5,4)]),(35,[(1,2,4),(2,5,0)]),(35,[(1,0,2),(1,5,4)]),(32,[(1,0,2),(2,5,4)]),(32,[(2,3,4),(1,0,2)]),(32,[(2,0,2),(1,5,1)]),(35,[(2,0,2),(3,5,1)]),(35,[(2,0,2),(1,1,3)]),(35,[(3,0,2),(3,5,1)]),(35,[(3,0,2),(1,5,4)]),(35,[(1,1,4),(3,0,2)]),(35,[(0,0,3),(1,5,1)]),(35,[(0,0,3),(3,5,1)]),(35,[(0,0,3),(1,5,2)]),(26,[]),(35,[(0,0,3),(1,1,2)]),(35,[(2,1,2),(0,0,3)]),(6,[]),(35,[(3,0,3),(1,5,1)]),(35,[(3,0,3),(3,5,1)]),(35,[(3,0,3),(1,5,2)]),(35,[(3,0,3),(1,1,2)]),(35,[(2,0,4),(0,1,2)]),(34,[(1,1,2)]),(35,[(2,0,4),(3,1,2)]),(34,[(3,1,2)]),(34,[(1,1,3)]),(35,[(3,1,2),(1,0,4)]),(35,[(1,0,4),(3,1,2)]),(35,[(1,1,3),(1,0,4)]),(35,[(1,0,4),(1,1,3)]),(35,[(1,0,4),(1,1,4)]),(32,[(1,0,4),(1,1,4)]),(32,[(2,0,4),(1,5,1)]),(35,[(2,0,4),(3,5,1)]),(35,[(2,0,4),(1,5,2)]),(35,[(0,1,2),(2,0,4)]),(35,[(3,1,2),(2,0,4)]),(35,[(2,0,4),(1,1,3)]),(35,[(1,1,3),(2,0,4)]),(35,[(2,0,4),(2,1,4)]),(35,[(2,0,4),(1,2,4)]),(35,[(0,1,2),(3,5,3)]),(35,[(0,1,2),(1,5,4)]),(35,[(0,1,2),(1,1,2)]),(35,[(3,1,3),(0,1,2)]),(35,[(3,1,2),(3,1,3)]),(35,[(3,1,2),(1,1,4)]),(35,[(3,1,2),(1,2,4)]),(35,[(1,1,2),(0,5,0)]),(32,[(1,1,2),(2,5,0)]),(35,[(2,1,2),(1,1,2)]),(35,[(3,1,3),(1,1,2)]),(35,[(0,1,3),(1,1,2)]),(35,[(1,1,2),(1,1,3)]),(35,[(1,1,2),(3,1,3)]),(31,[(1,1,2)]),(35,[(2,2,4),(1,5,1)]),(35,[(2,2,4),(1,1,2)]),(35,[(1,1,2),(1,2,4)]),(35,[(1,1,2),(2,2,4)]),(35,[(1,1,2),(0,5,3)]),(35,[(1,1,2),(2,5,4)]),(35,[(1,2,4),(2,5,1)]),(35,[(1,1,2),(1,5,4)]),(32,[(1,1,2),(2,5,4)]),(32,[(2,3,4),(1,1,2)]),(32,[(2,1,2),(1,5,0)]),(35,[(2,1,2),(3,5,3)]),(35,[(2,1,2),(1,5,3)]),(32,[(2,1,2),(3,5,3)]),(35,[(2,1,2),(1,5,4)]),(35,[(2,1,2),(2,5,4)]),(35,[(3,1,2),(2,1,2)]),(35,[(2,1,2),(3,1,2)]),(35,[(2,1,2),(1,1,3)]),(35,[(2,1,2),(3,1,3)]),(35,[(3,1,3),(2,1,2)]),(35,[(3,1,2),(1,5,4)]),(35,[(3,1,3),(3,1,2)]),(35,[(1,1,4),(3,1,2)]),(35,[(3,1,2),(2,1,4)]),(35,[(2,1,4),(3,1,2)]),(35,[(1,2,4),(3,1,2)]),(35,[(0,1,3),(1,5,2)]),(35,[(2,1,4),(3,5,3)]),(35,[(3,1,3),(1,1,4)]),(35,[(3,1,3),(1,2,4)]),(35,[(2,2,4),(3,1,3)]),(35,[(1,1,3),(1,1,4)]),(35,[(1,1,4),(1,1,3)]),(35,[(1,1,3),(2,1,4)]),(35,[(2,1,4),(1,1,3)]),(35,[(1,1,3),(1,2,4)]),(35,[(1,2,4),(1,1,3)]),(35,[(3,1,3),(1,5,2)]),(35,[(3,1,3),(3,5,2)]),(35,[(1,1,4),(3,1,3)]),(35,[(3,1,3),(2,1,4)]),(35,[(2,1,4),(3,1,3)]),(35,[(1,2,4),(3,1,3)]),(35,[(3,1,3),(2,2,4)]),(35,[(2,1,4),(1,1,4)]),(35,[(1,1,4),(1,2,4)]),(35,[(1,1,4),(2,5,2)]),(32,[(2,1,4),(1,5,0)]),(35,[(2,1,4),(1,5,2)]),(35,[(2,1,4),(1,5,3)]),(35,[(2,1,4),(2,3,4)]),(35,[(0,2,3),(1,5,1)]),(35,[(0,2,3),(3,5,1)]),(32,[(1,2,4),(2,5,0)]),(35,[(1,2,4),(0,5,1)]),(32,[(1,2,4),(2,5,1)]),(35,[(2,3,4),(1,2,4)]),(35,[(2,2,4),(3,5,1)]),(35,[(2,3,4),(1,5,1)]),(35,[(2,3,4),(3,5,1)]),(29,[]),(35,[(1,3,4)]),(33,[(3,1,2)]),(32,[(1,0,1),(2,3,4)]),(5,[]),(32,[(2,0,1),(2,1,2)]),(33,[(3,0,1)]),(0,[]),(32,[(1,0,2),(2,3,4)]),(32,[(1,1,4),(1,0,4)]),(34,[(1,1,2),(1,1,3)]),(32,[(1,1,2),(2,3,4)]),(32,[(2,3,4),(1,5,1)]),(32,[(2,3,4),(1,5,2)]),(34,[(1,1,3),(2,4,0)])]
def q41t : Tabs := (q41C.map (mkCut true q41Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,18,19,20,21,23,25,26,27,29,31,35,36,37,39,43,47,51,52,53,55,59,63],[0,1,8,9,16,17,22,24,28,30,32,33,34,38,40,41,42,44,45,46,48,49,50,54,56,57,58,60,61,62])
theorem q41tp : TabsP true q41R q41T q41t := mkTabsP (cutsGood q41Zok (by decide +kernel)) (by decide +kernel)
def q41PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,8388608,33554432,67108864,134217728,536870912,2147483648,34359738368,68719476736,137438953472,549755813888,8796093022208,140737488355328,2251799813685248,4503599627370496,9007199254740992,36028797018963968,576460752303423488,9223372036854775808]
def q41QM : List Nat := [1,2,256,512,65536,131072,4194304,16777216,268435456,1073741824,4294967296,8589934592,17179869184,274877906944,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,281474976710656,562949953421312,1125899906842624,18014398509481984,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904]
def q41C16 := toC16 q41t.cuts
def q41K16 := toC16 (q41t.kws.map mkKwM)
theorem q41cfg : DagCfg true q41R q41T q41E q41t 308 308 1073741823 34 30 1073741824 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) q41PM q41QM q41C16 q41K16 := mkDagCfg q41B q41tp (by decide +kernel)
def q41P : List (List Nat) := [[6,4,9,2,61,20,16,8,26,19,69,42,27,41,29,30],[0,1865,76,31,632,60,114,1,71,126,70,90,189,159,65,1866],[84,634,78,81,633,170,142,1867,11,231,293,1868,1869,636,200,38],[192,639,635,329,14,12,21,22,13,43,201,640,49,198,47,53],[140,297,57,174,337,36,39,5,641,40,45,227,330,32,10,34],[37,642,288,23,295,17,1872,245,7,35,108,135,167,178,93,115],[240,3,646,647,119,208,241,180,15,109,163,242,18,131,221,280],[315,24,25,127,179,225,238,48,68,158,223,331,92,110,139,353],[643,650,46,54,58,59,66,107,229,232,286,303,345,453,52,112],[117,237,270,346,409,75,80,106,172,309,311,452,500,28,33,67],[91,96,99,113,176,243,260,320,322,395,426,435,448,503,530,535],[649,655,62,63,1876,94,95,102,118,168,169,233,308,310,313,323],[328,332,333,354,366,376,397,449,486,550,657,659,664,682,74,101],[136,162,1874,271,317,319,325,326,334,350,351,352,362,370,383,387],[390,398,399,403,414,455,469,480,493,498,499,502,515,531,538,540],[548,552,554,579,584,589,590,592,601,611,653,662,663,669,671,684],[50,82,85,86,87,97,138,175,177,199,202]]
def q41W : Array Nat := #[w0,w1,w3,w2,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w17,w18,w19,w20,w16,w21,w22,w25,w23,w27,w24,w26,w29,w28,w31,w30,w35,w38,w32,w37,w36,w40,w42,w43,w44,w46,w47,w39,w45,w41,w34,w48,w49,w51,w52,w56,w57,w59,w55,w50,w62,w58,w61,w64,w65,w69,w63,w60,w75,w76,w77,w33,w78,w79,w82,w83,w66,w73,w84,w74,w85,w72,w90,w81,w91,w92,w93,w68,w96,w97,w86,w98,w99,w100,w87,w88,w110,w111,w80,w112,w95,w113,w114,w103,w104,w106,w107,w108,w94,w116,w117,w118,w119,w120,w109,w89,w121,w115,w126,w127,w105,w128,w129,w130,w131,w132,w133,w134,w122,w147,w148,w124,w125,w149,w150,w151,w152,w153,w154,w155,w156,w157,w137,w138,w161,w139,w71,w140,w141,w162,w163,w142,w164,w169,w170,w171,w172,w158,w173,w174,w175,w176,w177,w159,w178,w179,w180,w181,w182,w183,w184,w185,w186,w187,w160,w188,w189,w190,w198,w199,w200,w201,w202,w203,w204,w205,w206,w207,w208,w209,w210,w211,w212,w213,w214,w215,w216,w217,w218,w166,w219,w225,w226,w227,w192,w194,w228,w229,w230,w231,w232,w233,w234,w196,w235,w236,w237,w238,w239,w240,w241,w242,w243,w244,w245,w246,w247,w248,w249,w250,w251,w252,w253,w254,w255,w256,w257,w258,w259,w260,w261,w262,w263,w264,w265,w266,w267,w268,w269,w270,w271,w272,17216961131453612032,1229782937960972288,144680345676153346,15924971278159633664,4629771061636907072,w221,13527612317570695168,168430090,2852170240,18446744070840669440,1426085120,1085102592486935050,18374966857988876800,18374966856562791680,3233857728,18158790778715962368,18229723550950883328,202116108,3674993371027341312,14771750698387243008,2459565878785256106,14699973488387620608,13892690936171643084,18374966859163299840,18422818334185269930,47851479048563370,14757395255545037004,17361641481390063600,17361641477111808240,4177066232,18446744071301001328,18446744071418871808,8608480566872130628,18302908165848628736,4109694196,17169109659265855044,17601461820663854148,1600061440,14757395259506617580,18446744072783186120,18085043205308480250,8286749760128316160,8318992938620354560,15910334356028972236,8309268101867795280,4006407884,6148914692668172970,2930683566,868082078149708812,5859272520612467024,4092654576,16932104112457837306,14771750701624246512,3674993375119995888,17577817561787068656,13902824190759727344,3458817291234325248,6076574518331068496,13455272148960213754,3689348817318890700,17294086455970296576,18374966858572680396,4241292492,14757395259772959948,1085102596360827120,15987178197198101724,3674993372084322048,3674993375104267008,3689292523839356928,6147507294793912400,3688504376876347440,12320347725554711290,14770906264816647420,17361376567807180800,14757395259540294860,14757395256677027020,14757395259776093388,14757395255733832908,17361641481390059760,7369127334244542020,8594125122871230464,2000975684,6510516212833320960,18360329933009453056,12297829382338248704,18446744073507176448,13775712468136176,18070969245931929600,17564306556793651200,9259542123273814144,578721382704613384,9799982325021313024,2290649224,2314885530818453536,4899991162510656512,11529390970613309440,6845575888801652480,2694881440,360293467831665920,720586935663331840,17654379923751630080,5764695485306654720,12610271374108307200,12659530243715891200,4919131755279862988,6124988955990490880,14757395257822316680,17361641479790960800,12249977907702726400,13835269164735971328,4557430887737720832,864704322795998208,14916149568230969088,14974415773995368448,17197820544983690922,2497847057451721386,18446744072837188608,3422604288,18062524867779689130,768438411859724970,18446744073441177600,4026593280,12658122850304700330,11577242446809702570,18446744069666246400,251662080,868082077290777804,1080880407521591040,18374966855388368640,13889313185112837324,57421774858276044,12297829383899119530,12297829379620864170,9151454082924314368,9187061766998130688,18446744071570489472,17798497310884296448,17867750050775891968,18446744069549328392,17938111029669066992,8138128704647753968,8646629811587842048,18446744071696320512,17866052336102733808,9291067801709084912,18446744073591650552,1886417008,17361641481273145592,17361641478982496368,18374966857133225728,18446462600737128448,8246779703540740722,15625477333024561368,8391460049216894068,13310591802206107832,13513256877861419912,8608480567613223024,9838263507864844536,5642533481369980494,16493559407081481444,17216961132598936644,3327647950551526958,16348879061405328098,2459565879930580718,18446744073187418336,18374403896593350656,18446744069650386446,18446744069684072464,1229764177543757824,17216698429778886656,18369900232523579118,1075813776603614958,18374403900601986798,1012762423505907438,17216961135226446048,1229782938230460432,17216961135731736318,17216961131689414158,17289301308283481838,16204198715964976878,18441958925804695278,66992070667988718,16131612394020339712,17438203843052630528,4076008178,18446744072917930192,15987178196995985616,2459565879997952754,13763210471169638144,18446744070492536896,18086732085149629184,18157106326901817344,18446744069481956356,18446744072378953904,18154287110368066544,4679311413463761136,18374966858274093824,4919056697290326016,17651002169526338628,13527612320535064752,4919131755953583348,5714873654022784068,18394107446756131908,18446744073389534444,3974950124,12898506148373639936,18446744070694653004,17063273453090303180,6917247554274918400,18446744071014645760,14757395256811736140,18374966856730566400,18446462600332902400,6655295901103053916,6872316419297266764,11574427655372336364,6872316419364638800,5787213829909445370,18085043206655856720,4195730024608447034,14073963587174450,18446744070256734770,842150450,3673304496252531450,18157101903085501434,3617008645272435450,18085043208677017800,18085043206150566450,14468034568457485050,723401732423088890,345656545701004492,14829453952533974476,18086174632754216960,18374348710541708492,289581452671372492,360568345738673920,361976815754936320,361695349368094720,3689348814725067314,18374966859331074560,14757395259809791742,70369822130240250,18446744072884244174,3469659854,4251462920413657856,18446744072715814084,14901512646100307660,18288271243717967308,14757395259001327310,17723342344503477444,723401731681996494,18446744073120046300,3705461980,18446744071772605580,10145638870722317516,3689348814152405008,14757395259237129436,5787125525465989120,15875430926332779600,4634274729984802896,15914838022018846800,12659530246073912460,5787213829404155100,8319119875789312080,18397485198218383440,18446744073420992204,18446744070568821964,w223,4210096880,15923845361072659708,18446744070772510960,14757395259538075340,16915778314696714944,6123863036051346684,12541590431802895884,13416428008381659696,6196766167144350924,12249977907430878924,6196766167348039920,12249977907634567920,18446744073135775180,3721190860,18446744071709690060,3544386989794013488,4126209520,17076784458133990652,18446744072114708720,14757395259252858316,15402545749803718080,12176793295623334140,6704836252929907980,8444378152304670000,12321755119997454540,6124988955433426380,12321755120402473200,6124988955838445040,13474975694622569216,3617008641870147632,15914838024915844348,16927600443402535104,6076574521228066044,12587190071096773644,13455272145557925936,18446744073355848426,1414812756,18446744072345267886,18446744072547383994,18229723555127949560,3472328297305632880,3674993373023860480,3689292521750855680,18229723554925833452,1085086036819640320,14974415777465028302,18432388630565416652,3674993374164728576,3472328296261366322,17294086456087738880,18229723554656345308,18432388630280199628,13889313185618127594,18229723552365696084,868082076785487534,3472328298552015546,8574984533252780800,3544668469048913968,17072280790055582972,15408456814156628160,12153149038211693820,6727636072576846860,8463800220892803120,12297829383045696716,3941264106,6148914690882814016,12297829383550986986,18374966856193687296,13889101255105511424,4557430887939836940,17578661998793638080,4557430888546185264,18429010878532731072,18446744070829397076,3472328299663654140,18229723551759347760,868082078099242236,217017211338817536,6148914691219674196,12297829383887847166,70932780707282172,17581771474371280896,18157293974023023274,578900199373056682,864971504121609984,868350298857406464,6148914689872233476,12297829382338290338,18374966859213632256,18446462602825629696,868068832470564864,18378344606598958092,52355144544288954,3132799674,6148914690074349584,12297829382742522554,3458817294656929536,3472275316997554176,18388477860985712688,6075448601311466576,4243651824,13473286821273844474,18446744070235631856,3746770586126266608,14699973488353017072,18432388627414659840,17348130476347162572,17505758868271067888,15055763287015739632,17433700174704734704,16208702384077070576,17940925822386501882,8093092021168795728,8598910270489755648,18446744073507238896,3237003504,13522827172815481514,9847833801788140202,14771525307093417984,17361641481188733936,17361641480333082864,18230567992808239344,3458817294420996336,3674937300229226496,4543919883552830208,18446744073655876812,1152657617735912652,18085043209249680106,12659530246646574766,5787213827113505876,18085043208441215674,18442521884432069616,67555028439711984,17294086456134663372,18157383382340401914,4629771061906395216,17940362863876700922,8102099357325611088,5859553999867367504,16927600444379429626,14911082941339586286,12605204747216924398,18446744069629283532,14757395255746366668,17072843748329581806,6869396808222965760,4991190446555546948,3486306252,16928726361196915438,18446744072649228492,14757395259017973708,14902075605182770926,6076574518128952388,12587190074903293678,17510262533397689088,17216961135428562156,17216961135394876138,13527612320703494842,18432388630800301260,2459565876764095026,17216961134923271886,4919131753258701908,17216961134384295598,17072280789819780846,4991471925810447428,18433233068665667532,16927600444177313518,4539697694477660928,18216212550201966540,14766965554777353966,6144129543331660868,12316969974092459758,14754017507505389760,14703351235571616780,17216961134891814126,6148820870528040960,9838263506548861576,17216961134321380078,5787213827130021200,3472328296278012720,18085043208176970490,18229723554390002940,17361641481306829040,17361641478443561200,12297829383618341546,17361641481340514544,17361641477904593136,18374966855992409856,12297829382759361194,17361641481188929776,17361641480329949424,12297829383820454570,12297829382557248170,14757395259018169548,14757395258765528268,14757395259823279308,14757395255545089228,17361641477111869680,17865779725938458624,18446744073709521032,8608480567444792934,4919131753561876070,131133941512004,12297641735351828480,6148820867675914240,2170205185142300190,18446744073692643328,4278059008,65278,1229782941969608430,4277075694,17492247863227380416,18446744073490530304,18446744073642115072,18154010102157279232,18322048756327185988,275736900467400,18432388630766484168,18156824851925041152,14771750701759121658,18374348710474285056,70369821291366650,18014673391663775436,18157162621021323264,w143,280152126848716,6076556857492915268,18086512182824022784,71777214294261760,18445335603525058560,18432388630833856204,18446744071351500800,6004142729612951552,8309141314433187840,18446744073624616960,18157293973888237568,17348130476263013064,13902824190089283834,18216212550185189068,17867843874269102080,3674937296789962752,268005959332800,217017211136704512,71777214293803008,18443365278570184704,3472328299700564016,17348130476145046464,17505491755664932864,14119000270653408240,18445843354642861260,4092592128,6148914691169079632,18446462602825433088,3674993374463315148,17361376567605854208,3674937300225884160,3674937300026916864,13455066840933466112,6148914691522848358,1085102593329085500,18442240478174773248,18157106326884974592,17940089119841058816,12320159734836101120,3743335719367802880,13474975696619088384,4919131753274426436,3472328296278011952,18432388628559953920,18432388630850603144,8608480567731093504,8594125124872175616,18360329937284235264,868346987639799036,18084480250975678704,12288259087233712128,18445899635810169072,17577817561837400304,12288259087098970112,18445899635692204272]
def q41d4 : List (List Nat) := maskRows q41W [0,2,1,3,246] [8594663,25371,25399,8620263,20283627,6350471]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l4 : LevelN true q41T 4 q41d4 := levelStep_fast (nl := 0) (nx := []) [] q41cfg (LevelN_nil true q41T 3) rfl rfl (by decide +kernel)
def q41x4 := toC16 q41d4
theorem q41n4 : 6 = q41d4.length := rfl
def q41h5 : Array Nat := #[10776,15641,32275,18197,131095]
def q41d5 : List (List Nat) := maskRows q41W [0,3,1,2] [412013,12575,3137495,10023575,416569683,3040247,12623,514023,3407769325,5391,3967,386284371,3078551,12639,3089883,3407234189,5407,8029132269,3983,386284355,3115419]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5 : LevelN true q41T 5 q41d5 := levelStep_fast (nl := 6) (nx := q41x4) (hExpand q41h5 3 9 8 512 [0x113cec4f2513c944f3bc3f87f0de1fc9986d5e76ae46,0x2b91b23762c8c279dc11d8ae4ab373bb4fda7ea,0xf34d3fcd6aaae6de03adf25c3f54b63c544f3b,0x253494a9ae6fa7f9c5555ce7c065ae4b946,0xe4cc9993326518d463af7471]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41x5 := toC16 q41d5
theorem q41n5 : 21 = q41d5.length := rfl
def q41h6 : Array Nat := #[582431,935713,1394467,75303,2484264,1165353,2402091,1893935,1033279,222287,2762323,157525,2705239,247387,165725,2142,1575007,566383,4195703,574847,1304195,1550213,665479,255375,492703,345263,623807,500703,337383,50671,214771,2696951,738815]
def q41d6_0 : List (List Nat) := maskRows q41W [0,3,2,1,4,8,62,5] [6540077,1640493,7349645,1641517,9568527,9389839,71727,48431,6336043,1640235,3476619,6508331,38570027,11022219,11020346,23358,18578055,1655687,183703,6509652099,84119,4695,4069014066,57337747,183959,6231,2654,32599,61007,184143,84315,84571,184407,184663,11087,2127]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_0 : LevelN true q41T 6 q41d6_0 := levelStep_fast (nl := 21) (nx := q41x5) (hExpand q41h6 8 9 256 512 [0x342aaa93ffa74d2a92be7549faa4fae5cd51,0x31f9d54169faa4fcf38f38734cd18d0aaa,0x1a4ffe9d35aa4af9d527ea93f42aaa93ffa,0x5d36aaaa4af9f29113f549fccd518d0aaa,0x349ffd3a6f5495f3aa4fd527e3518d354366,0x16a2cb2cb2cb2cb2cb662cb28287011c042cb2828ef4b2fbd,0x1eb2fd22fd2122aaeaa89aa26d09664249249,0x63126c92492492498ba7168917f5fdebc927e69f4,0x5bd664644446ef5113e888897f346ef5c08,0x5c0864249be924f7f7ded753f49ff6e93d7143df7d,0xbae3efaccead3ab5efae023808ead3ab5efbefbd6ebfb49d7d23fd,0x2fa4aa5f57ffbdefa7689ef374e5ef7bffff5f4faa,0x13aa7f38f7be8e9d717a3d111111111fe78f3,0x2e9cbdef443f5e89ffffef7bd3d7bdef7afabf5fd,0x42fd22f8ef693aead07542a91aa9bbda65746add5a,0x5a9a9d50a3a1ce27ff4e9d555d25557b695f3,0xa1d527fce27ed113db]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_1 : List (List Nat) := maskRows q41W [0,3,1,2,4,5,6,108,39,42] [12067,59423,155073551,9367,9991,335963,194639,215,839,52531,739389,740399,679,8359,741543,742567,743479,58677,744503,9967661,745503,138750991,174159,746543,74387486,230972455,747567,94688301,30487579,30214159,30945295,749599,9057370,22327323,9033818,93919259]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_1 : LevelN true q41T 6 q41d6_1 := levelStep_fast (nl := 21) (nx := q41x5) (hExpand q41h6 8 9 256 512 [0x804937762ec0ef7b3decf3c9e7932d33c,0x1056667c752c334cb4ccabf004b4b560044,0x2ac3a7603fbd7f5fdefafa49910a109933444,0x8434b4364660eb0ec06db6db6c06,0x1d9c01ce00ba970b6752e16db6c032136ebc224769,0x145cb9983a4f2ddecc8f6665aaa641599a96,0x2c6718c7600f463b68e5fa45fa47005c01f6143,0x3b6d777aef6db2e5ccc14a49a66339,0xf38f7bf9c33ef7b3decd24d275fded277bd,0xf693added275fd6ed275f48fa4]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_2 : List (List Nat) := maskRows q41W [0,1,2,3,5,4,16,11,82,9] [5956623,269329451,233421839,50662429,75047,343,339223,9511,339229,7469,8477,42488859,19637275,75855,86567,9799,94759,7751,50711,113175,86183,9415,94375,7367,36039,74951,50327,112791,176279,94255,230479,77591598,77707310,235088923,195663,48210990]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_2 : LevelN true q41T 6 q41d6_2 := levelStep_fast (nl := 21) (nx := q41x5) (hExpand q41h6 8 9 256 512 [0x17d53e9f4faa337a227cd1e8f80ea920aa,0x290124ab4c4928ca9da3aa466aa6a8c6aa317585d61,0x175869d61aef552a54aa92ab67635d8d8c607593aa9d64aa4d1,0x689812311189c444000cc46223138e88,0x63b007b4d3103395532a9537b323d6699,0x332d2d2ca4c8526599888fccb311662214,0x761b6180c36536db6db3a4f94536,0x554aa55e81eccc0cd0400290404587c8b40c14,0x2b97330519972e0ec76c000000a2803a4e00,0xeca28b97330749d79799a926998cfbd999669,0x199990ed24cb30fedaeef6daa598cfbd,0xf7b3333321d4b]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_3 : List (List Nat) := maskRows q41W [0,1,2,3,16,5,83,4,48] [24163470,67639,95,100431,122575,122447,375375,22095,4175,4879,44891663,375951,3760655,3232783,47135,80027663,37563919,3311631,3855,44890639,376975,2944527,45111,60959,377391,7979,62519,377999,21023,378511,26173,19517,378927,20267,29727,80010255]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_3 : LevelN true q41T 6 q41d6_3 := levelStep_fast (nl := 21) (nx := q41x5) (hExpand q41h6 8 9 256 512 [0x2bcbc1d4b5cb9a8ce66665a6a647b32eb109999,0x196e7255099999f6614ba793227df5d6a912eb509,0x3333239c804000039cf43a7a039663d75a80820,0x172ce0f7df39e800000cc0f7df43a7c015054a95,0x12a0152aa286654acccb77b33323d9996699,0x1999056a598cc8b34b307530eaa9a59aa96,0x2b7d2a804aaa596ffcc199833300033,0x40332aa28bcbccc8932cc66b973346334cd1,0x6316666668c63138c76c008c763db6,0xe5cb99b65e5ecd499a6b6ef667c9f3c666,0x2d18d528a7b50e2e9fc620033118c6318ba7f1d1,0x9c444000cc554ccb554c8f667927ca,0x6aa79c99]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_4 : List (List Nat) := maskRows q41W [0,3,1,2,5,48,4,57,16,34] [559,113167,245847,199243,247311,246343,758987,198859,246927,759951,340167,245959,44175,8335,175375,160136207,74799,89848847,59873295,204855,61495,761115,762127,248091,249103,247867,43063,29751,248879,762927,58653,763935,765007,5211136007,5287702542,765983]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_4 : LevelN true q41T 6 q41d6_4 := levelStep_fast (nl := 21) (nx := q41x5) (hExpand q41h6 8 9 256 512 [0x27b6c01e33db6db653d39f369f3c9,0x3decf67b493ce4cf393b4f9b4f9e4f7bd9,0xf7abcbd349348ddef7bd99990aeaa679c99,0x1e715ab93750267927caaa9e72651127cf3cf3c,0xcf9e49ba8133e78ad5a24cf9e4cccd550e739c,0x7c56af8ea0f39e70cd59f39548af9cf15ccb307535d6e,0x44c819d4cd86db0c36d9d4d2b9d8e75b9d6ed51,0x18c761a20e3a3b68c46c7a3b6006,0xe6666660e95b34d19b4743ccd99b368e,0x4f685aab0c057395555b6118e006,0x230d1858f3a85b6d18c6128a3ae5175c8e318e8c2,0x4e1462eb968c76db28eb91edb1ed8f3a8580,0x13c6363e70f1ed80d08f0db6186,0xe5084155a318d002ab463def67bd9e793c,0x1f1d293e223a53548e94c1001041e720821edb5dde,0xddedb6]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_5 : List (List Nat) := maskRows q41W [1,0,3,2,5,4,42] [664941453,1031123,725063,76411291,810127,5620909,37719,1248795,738703,96159,19794606,5416983,30095911,96287,5310999,3090577062,1246363,96431,17649935,96559,736271,96687,2454551,2457430,96799,1029843,723783,728365,14299,830363,830365,845071,77240495,739343,20111535,20111503]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_5 : LevelN true q41T 6 q41d6_5 := levelStep_fast (nl := 21) (nx := q41x5) (hExpand q41h6 8 9 256 512 [0x6efff17777fffeffb10c06db6db20,0xa1a18067b10ca294fa7d519bdfd6eb73c,0xef23127e4c55f9e6f22b97739041028a3a4fc9e40454,0xf386718c7653d3d1da3b68e9ef7adda4,0xfb0965bab77ab2d0f5dddedb5c387f86218bb,0xdd81d5bbe7addeacb2cb2e5ca281d27ef67d99f7d,0x66654aa99056657979ef44a4a922a19f7bd9,0x3decf3c9e79a18da16d0ef6c00d89009,0x9284c6ee31c0224734386cccccdb5ff6,0x121aef6db6fd8005dd854a9eaa0f4810bb,0x12042c8102177b0bf39772ab93303de3ef7be0,0x2f850bff95425f2f9750e644ffff9]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_6 : List (List Nat) := maskRows q41W [0,1,3,2,5,47,9,112,8,52] [618739727,91450383,6643727,5222737947,233743,123,219,31018316,8967,4616025163,5791819,6536711,31018517,83479,141403,777307,92695,241617943,107567,107663,242497551,57391,57487,68663,210999,12347,12443,303,399,7215,7311,15415,41649181,31039517,39991,271797277]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_6 : LevelN true q41T 6 q41d6_6 := levelStep_fast (nl := 21) (nx := q41x5) (hExpand q41h6 8 9 256 512 [0x44fc4bf9c02ef9cf875100b1ff8bbbf39c,0x2bf549d5fef517ef6d7aef5ed7b6db6,0xdebbdbdf4b2fd2eecb2ca0a0b2fbd2cbf4b2cb2cb,0x4b2cf9e96afc2828f5d6af7df7d850b93245ea3de448ba8bf,0x3fe7217bffba96defbefbec2db62199b621aefd,0x616db5ded801b5edb5ddebbdb6,0x3b6d777b5ddedb5ddebbdb6db6,0x37770f6daeef5ed7b6da1edb5ebb,0x6ef6db6d600bbbbbf81605ed77f,0x11600bbbfdddffe1d4602c14dffe2fffbb,0x6ff7ffddfc0b005dddd817fbbb87b6,0x3aeeef6d7b6d9999aee1c3bbbb876ea3c3,0x30e1ddc3751f6bfd802eeec087b002ab6]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_7 : List (List Nat) := maskRows q41W [2,3,1,0,5,8,7,4,47,6] [199161883,21470223,341275,250139,43294,29982,251151,778511,46545949,779295,157556763,197723,17177763,9872413,9873037,9872909,9971741,9934877,780383,240687,781455,178223,241711,321703,141359,91239,138343,330855,331879,332903,333927,342047,15647366,15608454,200331,243215]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_7 : LevelN true q41T 6 q41d6_7 := levelStep_fast (nl := 21) (nx := q41x5) (hExpand q41h6 8 9 256 512 [0x2db43ccd99b36d86c5386c30039c,0x3a10db43c3600615453b6db01b0,0x1030c3629d0b3a91b6d0e19494dddddddde,0xeb2929fe87fdaf6db7fffdb61b619d48,0x380180da173853bfb6037ff86db0,0xe1b590bbdaef6bbbb1b6bdb6bbb,0x1d77b6db6d777b5977fbbbbffdafff,0x1bfddae5dce40f7bfffe7207917f38f7c0fffd72e,0x37777b0749d99c1dfd5277fdea7fbd9b99bb9,0xccddcccddccafd52757fbd45f7561bbd752c3af8ebe0,0xba9700056066663820820820820f4bf385fb04177f,0x1f8bffeeeff7f442a654ea90a50af9c42bf3a,0x349faa4fc1041041079c820bbffc5fff777fb,0x1fc3db6ffcf1ec7b6d96f113cf16f113c,0x7c5965966ef56ef7d6596ff38b73fc5b9c596]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_8 : List (List Nat) := maskRows q41W [0,3,1,2,6,4,5] [41247,97823,23673743,4824615,97967,18678799,4804623,7953311,42783,98207,98363,98463,23877271,98615,98719,10945319,22303,98847,40119,98975,17695,9076557,99307,99437,4222375,4282127,5302475,3976395,31728071,10112046,24183567,5914829,5914957,19993259,916427,916559]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_8 : LevelN true q41T 6 q41d6_8 := levelStep_fast (nl := 21) (nx := q41x5) (hExpand q41h6 8 9 256 512 [0x3c5b9f596e4f0891539c33aaa47bfbd7bd11ef,0x1ef5efaa44a454a88aae79c9e3c8c066f9e71ef,0x123cfffffa7582023c3f9fcccfe6670bfff99c23,0x138467f3fffe92cc89326f7bccfcff8687f,0xfccd6f3c5bc7f9e7279ffff9c33f16f1659699b,0x6eede66f59659637acb2a546666f79bdef363,0x9b362118b35a124dded9f3ce6e736666,0xb46354a29ed438ba7f18b802e00f9e6f3657e77bde97d,0xf4be785f8af9e6e2cb2be716e2ca10ad18c151ab,0x486d7777b2dd6eacb552b474cd39c]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6 := (((q41d6_0 ++ q41d6_1) ++ (q41d6_2 ++ q41d6_3)) ++ ((q41d6_4 ++ q41d6_5) ++ (q41d6_6 ++ (q41d6_7 ++ q41d6_8))))
theorem q41l6 : LevelN true q41T 6 q41d6 := (LevelN_append (LevelN_append (LevelN_append q41l6_0 q41l6_1) (LevelN_append q41l6_2 q41l6_3)) (LevelN_append (LevelN_append q41l6_4 q41l6_5) (LevelN_append q41l6_6 (LevelN_append q41l6_7 q41l6_8))))
def q41x6 := toC16 q41d6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41n6 : 324 = q41d6.length := by
  simp only [q41d6,List.length_append,q41d6_0,q41d6_1,q41d6_2,q41d6_3,q41d6_4,q41d6_5,q41d6_6,q41d6_7,q41d6_8,wireMaskSize,wireBankSize] <;> rfl
def q41h7 : Array Nat := #[67119167,41633859,41896007,19220555,5130319,12400735,7483519,139519,41429311,4991359,4530687,1712767,1059519,1977087,41700099,19485445,41964295,41501455,5913375,9325347,12604197,13128487,4277039,4668223,535423,2698175,3945439,2044927,400639,599423,2764223,1781247,4603407,8273439,5525027,11161127,5328427,42032684,11427373,15160879,81471,1322623,4007679,1257279,14175,41568103,10438511,1916799,272383]
def q41d7_0 : List (List Nat) := maskRows q41W [1,0,31,4,2,5,3] [48987,49139,49259,4671,16095,5983,6519,4079,7023,16031,5919,6455,4015,6959,2111,1599,1247,991,2623,35707,1143,1727,1183,927,1983,35647,1079]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_0 : LevelN true q41T 7 q41d7_0 := levelStep_fast (nl := 324) (nx := q41x6) (decHints q41P 688 [16149452357631021539,2176331940081294901,2153633362028159457,18307185137768851134,16221459955168437760,3544863000380703537,801082049460645966,16155394897341571614,794240677325168817,6780137756914082334,12876548562654989107,9085417560036032032,16365555342372888627,2171263549944593941,2818729235263304160,16155394898594565671,809305476977254577,12817245630785325795,1288942250752877024,16193221329568784446,16149357537574223393,2171263602519129633,2161745280230109664,2536619908526120459,3738583634108354787,2164857082250723838,801081295560200672,806159954961621534,1014781763367102002,2612721861507332784,17384423776347796191,651344847384040849,15126096982602070713,12806472287908835510,9994247059897955770,74795042626640811,16263026809776243054,13266227366917746865,12705240155039084976,7373952844443615665,3919013988118371227,6582863118166595169,11212571471555377328,12891749787700933915,11188203087220422835,1948688765740074107,8265429895713262363,16074255477966255906,744671879436832946,770148607027186462,49671511706402570,13105760655980474379,13452738829974163946,8642601987088052665,1979315314705243051,16144250171303070491,11385347252837945361,12817440122406484449,1310006609995505841,13308736889084527938,1484801539721705648,10019114487672582226,1031917302443520229,2355859452615767010,17415623942990651915,12803929325288758245,6168753]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_1 : List (List Nat) := maskRows q41W [1,0,2,4,5,35,3] [49359,49495,49627,5999,6519,4091,7035,16047,5935,6455,4027,6971,35807,1855,1343,1007,2879,1143,35775,1727,1199,943,1983,1079,49695,49823,50007]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_1 : LevelN true q41T 7 q41d7_1 := levelStep_fast (nl := 324) (nx := q41x6) (decHints q41P 691 [16238591964995399651,1166400684575202901,2162820864710869246,6776198906780856291,807021820403123170,16365519272229415723,3594070286389681681,16190970753904140574,3594468454605664801,16293472725403558174,16293472725415042609,2162627089012302451,16362670575731817227,3594068079313728259,16365555381025497374,16158394160243925766,16365555344851672625,4478233474114797073,2171262915123027467,1865402985876427235,801079850104381566,16311487965105873438,3683393768744099383,1383698129041296946,3594011112827454947,2191372102489490741,2475578674300532274,7293073163167714187,1878881422771698227,12866515444669014170,5047996496297730784,1268069071982795620,13380963098987006352,4473728176544791337,16221412329802928825,12732161149596404625,10534537898070808145,10025734671231987995,4290588539899054859,8915803118978670219,16317147466817022754,12732154209583610801,7070204343741362609,10419950411314246194,4208063593646334608,2527382383790547355,10393782238958326067,10384766279517540617,1946030075303467273,12880490346321940497,1864507931870623230,16220718706853984542,6967545677201104385,1310004548410521243,1204907207631112450,1948684846622697649,13518604513274104603,12735583858600905595,18317795665177736689,4478232375042498818,856209744432337379,135866519207010910,16293473566596522526,7681]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_2 : List (List Nat) := maskRows q41W [1,0,3,2,4,45,49,5] [100247,32079,25511959,11049751,111,7991,13879,100415,100671,3391,3647,4159,2623,3135,3903,5695,5183,2095,8135,14023,71823,48527,3535,3791,4303,2767,3279,2383,1871]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_2 : LevelN true q41T 7 q41d7_2 := levelStep_fast (nl := 324) (nx := q41x6) (decHints q41P 791 [16335083618316595171,2166762751804841505,16360138452372561419,12552060056480300561,2164857031496916528,1216855030068281826,3507798206027260446,16149357537473399598,2166762888673435189,2172390464867671563,13394231106933232099,279537851442274784,16392576944164713310,12817432685024514234,70685064274639631,2513774066363267976,18086614500580176520,18157127214209085664,9419422141841059841,3544629989092495408,3110592761709664691,1023196333346120203,10307511642108258874,16158388464926110387,12876548568284533665,6855228721566653984,4224829428052528667,15479181644850403898,2029085704990603702,12263578840948388380,14018627206130833843,15479181645102260673,3614147500841232822,12808738382839419442,16758196272904057383,2024853682477598720,10028262025521670577,11174312692271923755,2434392079266357532,3106957912650254489,16297161357917301640,9419326484487307954,16383578363492023778,16374562541626138129,4477105924605001245,2162256350706446819,3593905633500213811,4603274788315194131,2157418533150503088,2172389449882536867,2355985003032223243,12829377766463802142,4547241010257456672,1953167087437394357,2441145659654791691,5310046541941116466,16191500637356286116,12255449366215406114,12817819923449250608,16293464013714702816,12973478819857118259,1446796886000930368,811285791325045790,18157107290177156107,12230009808344990752,49733778269934618,13042354975693324769,2157419624521267979,11574284099451349923,1946030805336372464,5763476902721422305,18137387344955290043,11385382836236930828,16149363669243834849,505110037]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_3 : List (List Nat) := maskRows q41W [1,0,3,4,5,30,2,53,8] [20410967,20414551,8186967,367,7743,11327,10303,4151,6719,7231,8255,5183,6207,303,3631,201791,202303,96823,202843,203355,203855,204375,6815,7327,8351,5279,6303,399,3727,46687,10208589]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_3 : LevelN true q41T 7 q41d7_3 := levelStep_fast (nl := 324) (nx := q41x6) (decHints q41P 964 [2531904848485124898,1274548389482144481,4769928525135786529,2427925845082086299,13309299839037661762,2455758203304587440,13382925740534772144,12689737206963904737,13380675945891908353,12807868736378474937,12805335478634131663,13375440117718446512,4547486981645578672,1310004548499215029,831796055567769154,13382925830713314187,1019544263515116561,831771248380543408,1484801539806798691,10019114487672582178,1016577232051970643,1953167364087227730,8925620654020698635,12732161714557786948,3882678039792524833,5310322386232488206,4675649153365303460,4746850127996625987,16194436144107148272,12817300728963153442,2450215703179829728,4747147229144499108,4910061636703436830,18157107290177156162,1448648643699215168,721104936928898334,12685247342348943114,4566104930971032320,7857386541214056381,852303201991105307,935574382866939659,8064726408975465791,135563190948724924,16190970289469383070,1989354369026404785,63686057219699009,2357828712237477915,12803771212510732852,13381360572428946177,819245418677330361,4934799640907946779,2427635622028708763,18317795596726635294,4478232375042498818,6776200006292484067,12760302898223395810,16149382571327774229,16141180409972211237,2544012484019347633,4193186665078092401,733428891495641867,2821278715390659358,1880992487785423630,837752037516193962,8121032124589490655,801081295560222498,16403018186356374331,8967203145136517888,1126924282743547847,18357124090782884082,5425432440098382294,3989165043692583104,10089387733460562858,11665942677199534907,275794769099346906,9286786444260035403,9562470542343452747,11574284116622330699,53990742351459504,2166282124717587723,4488959677492436555,2166478294949565920,819110559858169832,12710660692033745694,8225556214328264117,217197127802228963,14923153604738756787,12757307966282989840,16233499803766624784,43804661903136208,1948753634504022811]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_4 : List (List Nat) := maskRows q41W [3,2,4,0,5,1,24,12,8,10] [93367,93239,93343,93215,66655,41055,8411,409663,17531,410687,79967,56415,18767,14705757,67679,24911,411711,10599,412735,64559,15719,8555,413743,287807,414783,415807,29335,29095,38063,203295,118303,67103,41503,8859,416831,63675]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_4 : LevelN true q41T 7 q41d7_4 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x447c4447c14b182953924b5ad6aaaaaa1111,0x414b182963924b5ad6aaaa11111111111111,0x111924b5ad6aaaa924924aaaaaaff,0x888888ff82833050670f04676b1d1b0d3361ff11,0x1050660a0ce1e08ced63a361affffffffffffff,0x7fffe60c10141dac0a0e81418283a96969795560288f8145a,0x34755555555460518ef552553efd1d508c,0x18fbe7545aaaaaaaa2dcb540a0eaefd0147aaaa,0xbefdaa8b4c20516aaaaaaa8b7b5aa84447f39,0x1f111111192747d750eccb8ed8f1d9b54d11,0x88999caab5ac76b6739b0604dad6c50016b5b596d6,0x1b62db5ac04e6d67c09f5acf8141b1dad63b62ad67ec6676,0x17df11111111f57a8cce0888888ceba96,0x71e3b36a9b543805840a40888888888cc124a,0xd4c125ad5530554387d4924924843,0x30e497b89c1b5af7b5ee77bdd88149bdd2f74,0xaef721c87702957b9def76386ec6e77bdce4a3,0x1aaaaaaaaa2814b305887702957bd555482225161,0x102982222222222595525ad555522e485,0x324632d2f0b24620536492210b25eec6d7,0x2c6d71ce447fc7c47ffc675d4dc78f5bbad,0x7fccc147828f051e0a3d80c0ffff6030180c060303c041ffff39e4f,0x4028014efffffc5c0a11999805000a00a24144909fe01400280289051242484,0x90028005000a0014084150abfccc8408844841ff1ff111,0x1ff9d75371e3d6eeb7fffc2211210848053ccc0054,0x1ffebfaf2602606102a16b0151c1702a58188153bffffffc3,0x18700aa5a580aacb814980536ffe053bffffffffffc236,0x3608dc84bdec055b08157b7dfffd8fffffa2fcb7637,0x70dee052af7b96f72158e1bb192f7ffbe1b80c9c3702777,0xdf0b1c36b5ef72dee4026b7bf68137bb102ae97b813dbdd177,0x4b7bdd8dee42dad7bdd8c9249ffffff24,0x192492d25e49ffd7f5f24924924,0xcffffffffffffb5ad6bdef7b5ad6bd9a5a,0xd535a2d68ab3954eba8fe3c6ffb5bffedffa,0xde9faa029755ffff5439c8fe73f422da68c,0xf5d47f1e37e9ad50414d0507557a7ea88425ef7aa,0x4215542a50fa95eda111a6ceba8fe3c6fb4219,0x1cd35b554fd51084bdef410aaaa1f1f11ff,0x6abffffa87ff0cc925eec95aec95af27fc,0x3fffff249f086c03b39d64bdd2d79300e0,0x3300e0924b5e4c16bc3ea1c92d7921c,0x9cb5ea8cea9a6755214accca65128c8c8,0x59067545294a5294a52158b32815829590c8665aaaa,0x7194b5452dee5288888888fe73f3aea5b1e3,0x6cdaa68888b0caab5ad6aa111611611a1161,0x315baa924aaaa]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_5 : List (List Nat) := maskRows q41W [2,1,3,4,5,0,12] [12255,7647,12855867,4591,2295,52287,13279,18271,11631931,7135,16607,28479,10231,4083006,52415,15199,20319,11127,4085054,52543,9583,23165,11261,715471,12855355,52671,7279,3447,2143311,9853,23421,11631419,14181423,11631023,926511,4081839]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_5 : LevelN true q41T 7 q41d7_5 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x223ffe7ffff9ceeb30562266239c8e333333,0x393ceeb3ec1152844cf86a33e186182a6921c,0x1390e7339e49259ceb25ee96bd8ec6676,0x1b1999879c87a6cf6cf3d67f75f6641111111,0x222222c315fea9d752d8f1d9b54daa13133,0x1350e3509a8d5ce33ec11f3ffffffff52b9c,0x1664c98888e726666cd80304e1c9071c13,0x186c090e5ef6b88fcffff360497bdae2d1,0x4a2d688b559caa75d4b63c766d534444a241,0x361a11619556ef6ef5422251288b0c26ef64,0x3246d535bb4d1191bb4dc7475477adaa,0x35b577e845a2d111168b4b159caa75d4b63,0x1c766ffb6a8684e8da38da2435ae9a6daa1,0x11faffffffa321ad6d6d5ea9feeff7aaaaa,0x4e8ea8ee4dd345ad1b54d61a6b4464aa3,0x6a8162d5e9f00e75546771ff1f11f1ce4675d4,0x771e3d6eeb7fffffd9b03fe493fe7fffc,0x24f51e255673ac97ba5ae3e2c2222222c3339,0x64b5aaaabccc7f391c66666793c82873ddd,0x1d67d84270013108002c005ff99c2421384e4249cff,0x10884484213fccffd4ae1146add5064ff1f1f,0xf8f8ffffa84553aea6e3c7addd6b327fcf,0x1fff9ffcce79249673ac97ba5afff8afff,0x1fc57fff879c87a1b3d0af3c65dd3664f27cf3,0xf93fcf07307ff38cc8627ea1c6af3333333,0x151a81411b333ec67d83e2c22222c314a92d6aaa,0x3593ffffc8127264cf392108433379e78de379e,0x5e79e02b3d3dd751e660569cf380463cf22de7bb00ada3cf3cf33,0x7b27fcf01693de79eeba79e73824847908478de79e,0x12625e79e79e212e77300ea6677bdefc7b8f00756601d403a8075,0x7a9d336166e37007739ff3c0684fe3cf7003bf5d2049ce,0x4246772dca01dc03b99deec20a9d84801dc03b807700eecd840ae30b3]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_6 : List (List Nat) := maskRows q41W [0,3,2,4,1,5,12,6] [1634647,47215,41839,47311,41935,32415,35743,29343,38559,16799,10399,2263,105535,24701,22653,30559,30839,38255,17775,8165179,10591,13167,9839,20855,8171323,25743677,105791,1664567,72287,48759,106107,28027,72223,48695,27967,27963]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_6 : LevelN true q41T 7 q41d7_6 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x1c3842584258403f812866cee5b94a500fe01fef7bdfb7b09da01fd6b4,0x518585003f807f833e0e39f248724396b5ef6,0x371f161029022222223824392d6aa982aa4,0x61c90e7cf9fd4f90876b5ef6bc9304,0x1392609f3e30815d92490982d6bded7e7260,0x19c9f3cf9f393f909ce739ce3b9dbc0bc4ed,0x48f3d0e753a3e8cccf1266cc0af38dce334433,0x2140afa33ec9cc127fcf93ccc2b9c150285479e3,0x27892301813aea70f87ce71dc67c0bc4e739c67d97,0x6f739d4eae773bdf87cc4def85c6eb9c5de4,0x3ff3e4fe6242f30b9d84ef7bdc03bdef72dee16f7,0x42e1b8160bdf0e1c386d6bdee0199cb75ed7b16e5b5884,0x24ec607625ee8dff6b445aace553aea3f8f1beda,0x69bffffff57aaffafffa3faff267268b,0x568ff7eefb6a9b544f51a981ff5ffff5fe9c,0x3c47fbf77db54daaff924ff9ffff09e43,0x58076efdecdaa6d53fddfef55ff5ffff5fe4d,0xe9a2d68daa68f8b0814c1111112c92d6aaa,0x35e743fb438ea8cef7dd3d3d297fdbb4d,0x5bb4dc652ee9eb085aaddbddf7ffe7fffcf,0x7c9ba7249673ac97ba5af435ed1c74daf,0x3547721b00d16b47fbf77e9b4740585b543e251,0x888b0c276303b2492ddfbd9b54daaaaa2d15f,0xf77fbd55530dc9bbd88b5a36a9a75fed6d50161,0x1aaada053757a7c039d5514153dccccccc153181623333,0x99b3ec1d13d5702fd7d294a6a9b3a9d6eee3,0xee352b7bef70c3a00b74182a60c3ada207da40c372d6e,0x16eeb64870e4384ce4e492ce7592f74,0x6d7c51e28ccf158a3326727a6cf42bcf1b0ee9b361,0x6aa8e8ea8ee4ce4db54d45ad1fefddfaad3,0x1decec6666666666664ce4c2bcf1e9b3d924,0x739ce649249249339ce6402b324739ce,0x288899ce739ce739ce73249248e739c8e,0x71478a3ce739d6565dc53cf1e2b74f39ce7595974de,0x40ad3c140af1eeb0e739ce739ce739cebcf32ee8163d65d,0x10af6bcd3d6b7b35adce5b3aea6eb2e3dc78f739,0x1ecdd3ec0a7bbd99ce7215ed7b7740b26e8165dd3dec,0x1decd3ce739d79e0ba059b740b3e9999e739c8579e3,0x74d9ee739c9bc056de0a057f599ee739ce739cebccde]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_7 : List (List Nat) := maskRows q41W [3,5,0,1,2,4,12] [833951,11649086,53183,830751,53311,835359,53471,25410351,4089007,7047479,824479,4112687,4089903,4083247,4086063,4084399,4081695,53599,53695,53823,53951,54079,15839,24055,9079,54207,54335,11515,17403,54463,54591,54719,54847,17533,15967,54975]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_7 : LevelN true q41T 7 q41d7_7 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x77597bef7defba01b740376f6766eeb917ab5bb5add,0xee8165690c0b1199999b3058c3a2792102fd7d672d,0x1cb733a9d6eee3dc79cef7defbb401736b6a83d,0x75cb5b9bbadd606908c0d36eb4f8174145375bd8a,0x54a6a9bce4ea75ba1eeee3dc6a56f7dee18618070,0x2180710c372d6e6eeb7b7b1feeff77eaaaaa8b45aa,0x586e4ddec45ad1b54da33bd55551816821a277,0x3deab1999e99d56edeefbe75558cceaaf7d,0x3bbbbafd3f8dfc745ad61bd56eeeb96e5d6829b,0x1a02d15405868e814dd5e9f00e75477dace68b55b4c37,0x6b6af4f8073aadce73bb9ce9ee9376aaf77df,0x414193414b902e85aa6b42d75d516a986803bdea814dd0169a,0x6f4f8073aabbfbd75d5ef76b77aeaf7b82a8bdf6a9f,0x6f76201def7d7f1e37db54d6d5377775cb5bb69f,0x3401ce8b54c37daadabd551d1d51ddfeeff7aa,0x49ba68b5a36a9b247a491e9d67accce7a,0x5eeb2f59971db1e3b5dadbbd702d4db5c7fc7c47fa,0x39cf59ebacdb1e3b36f76c8f4b5e8eb6a8eea,0x1cab33aea3f8f1bf4d6d6d36a9bfed688b559,0x3954eba8fe3c6fb6a9b4561bd53fddfef555545,0x345aa61bab7549ce236a9a3e2c22222c3339,0x64b5aaaabccfff39ffaa3333ce6f7ddd,0xeb320f8ff8f89084229ad54eba9b8f1eb54a,0x16908421999a9ad54eba9b8f1eb54a699b3ec1,0x4824211422a152b9cdd269348411fff3ff,0x7fffd4ae737775990cccccdb9cb675d43d,0x165c678f1e9b7279cb59f60f8ff8f89084603739,0xb675d4dc78f5b9cb580c0aaa3a3aa3bab3954,0x1eba8fe3c6fb6a9b5555456fb7da2d161bab39,0x154eba8fe3c6fb6a9b44aa921616461924,0x19cce796efdecdaa6d5555168b54c377fbf77c3,0x39c868b5a36a9b5524386724565599d4,0x1ead8f1dabaea8ebaaa]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_8 : List (List Nat) := maskRows q41W [2,3,0,1,4,5,27,10,8] [220223,5346877,23266365,36732463,220719,87151,4968509,71967,2928159,221215,87087,221759,3336239,128799,61622845,2933791,222271,3341871,65207,129207,89783,89887,71418942,78007,78111,475,46779,60123,46711,4327,8815,44663,5467,13423,11099,39031]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_8 : LevelN true q41T 7 q41d7_8 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x5bfed688b559caa75d4b63c76eaaba92164,0x201de55490b0b2007992484ce7b2ddfbd9b54d,0x354422bb14c0921616400fb2492ddfbda9ada,0x2c3405a5b2d52aaddeddeaa485859003fceddded,0x19246d53444444444444444444446d6,0x6d65294a93924aaaa5294a924aaaaaa,0x15294a5294a924b5ac76ce4ed8ab6dad6b59f,0xd9fb5ac666767df11ce49952bfccf39cb302d79,0x739233249fcfe3cf3c7ef79c923cf016ce9eeba,0x2f3ccc0b6b9e7008c791e223cf3cf33247a49243e4,0x324f9f0cfcfce43b016e759ceb25ee96bc,0x1926739cc924924926739cc8056648e,0x5ce722226739ce739ce739cc9249239ce,0x1723ac763ce739b32db6d6b5acfd9fce739c816bd,0x16565db3c05b5eb016e7f75fce739ce739ce739b3cf59f,0x1d02dfacafd9eb3e2a50ff66fb445b3aea6becb8df,0x1c78dfce6ab2425eb739aa7f597bbfddfef6aaaa,0xd556903dd00dc4bd55dc8bd5adcdaa6c9005a4,0x2f4eba7a3a5a5e2491e91eb5deb5f2a11f,0xfa95c35115baa0c939249f3e49e7fc3,0xf24e3b96e5f896bd50e473aae5ff7fb14a1,0xb45b3a9d3f41d53f8dfc6a53fddfef6aaaaaaa,0x4300e3a1903edbd5396b736a9a3800a40e01836a11,0x11c1304982a844e1c3870465af2d7113,0x373a3a3b9d1d4925553e2373b9c9ebf,0x1490efe7f7e3dcbb0586ec12747d5ef771ba4a,0x136b46874eeda6d55482dc62d12814c128c1,0x6c34225859552401a11e9c9d74c9474b4bc,0x4b19292464ad764ad79e050ffe1fc27fcbfc3,0x592b5d92b5c47c7c9e0a5bfe0170ff93edf6fafa,0x47c46aa78170fff84ff97f64ad764ad71f1f1,0x9898c18361b0d0d0888ffd553f6aa28145,0x1a2d5eaaa8b72ded6b1db390ed8ab6dad6b59f,0xd9fb5ac666767df3333ce41439eeee8899b3ec,0x1ffe19f3867ce008301078be2e66433200830107fe020c041828905124,0x92421004180830106020c84ffc57879c87b8a0f714f3c78add,0x4ff15fffffecf15e67fe020fc0957f93fff9c010865,0x4c042180846602100423321999a940a08d999f6089999b3ec]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_9 : List (List Nat) := maskRows q41W [2,0,3,1,4,5,100] [2277509149,1547685917,653311631,2865335,55743,2865463,55871,55967,56127,848559,15071,4831,2171,1247,991,2683,36287,1135,56223,56367,56511,848687,11838623,11835707,56639,728991,11836731,831023,11947935,906312471,1952499223,651591183,897133463,897439511,3786655,9351403415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_9 : LevelN true q41T 7 q41d7_9 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x7fd1824bdd12f75aeec15ef7bdca4230586ec1497,0x1bfffdefe4ffbfdffd0d12e6c161bb057bdf0e1,0x3760b0dad7bdc0335c97ed45ad824bdd2f7b96ec11096,0xdaf7bb0546051a8eaf4fd5089dea87239f3f3,0x4ccee2d68ceba8fe3c6fb54a6d551d1e7357,0xd3f55fe6677aa15287ccfda22d9d750df,0x5971bf8f1bedce5b546677aa924ffff5294a,0x1924924ffebfaf5294a924924ffff,0xffffffffa94a5294a539ce723b4dbad3ff,0x7ffffdbed5294d536753add0f7771ee3ffd,0x3df7b86186016c32861b835ad61b91bbad28652f91e,0x4e3d0de7bfffffffffde7822f3c47baea04ad6,0x2f2de22de79e788433870fff06098260fffff,0x1fff6030180c00ae70540a15180c0ce7fcf3bbba22a,0xa8cd9b03c8f1c7a1bcf7ffffffbdfef3c1179e,0x91eeba812739e47888f3cf3c423df8304c13019c,0x9c3ffffffff6062712c00ae70540a15180c03dffd,0x73bb9ca94460678d6ee89e8fa95edff6ceba,0xcdc78f739606902eb03390bbbbba05c7777bef7dd,0xeb02b68036976b68323037775cb5bb5adddd02e2d,0x1ffffce739924924924ffffffebffa,0x7ffffffff39ce739ce739ce6492491ce,0x2e723bffff39ce759597714f3c78add3ffffff,0x1ffffffffffffffce739ce739ce739d79e65,0x1dd02e5acba57b5ed36eb4fffffffdbedce5b9,0x2dccea75bbb8f71eeb2e3ffdefbdf7597beee805c,0x3a5dd76ad6bd723775ba52961c33398304,0x1ffffff0ae70540a153ff060ff0884484210454a,0x72a51fff0cf86181730c3320641d13e05d0515f9f,0xe54af6fb79c9d4eb7771ee352a609ce7e0e4,0x4e70f9fcfffffffe3b9dbc0bc4fe7ff3b49c,0x3da433cab8a6b545e13fc32061a95bdf7b86110c3,0x6803850640eb43a0c372d6e6eeb432f69081fdd8b1,0x4ce1c3ffffffffe3dc798b12b12f53a294b6,0xb22dff7bdeeb335accd6b3b99dcceec59958b1,0x4ca56665361294ac58b219067248b59631625625,0x4a5c2c82b2190c58b329403fdee5217b6f74594abb96e5,0xb1625296e563820174c13a924c125af304982d7,0x2700074872490643925af0e5af7bcbc,0x37ffbde5e5ffffffca14296f72bb0bbfe1800e,0xc90e5af0e4872d7]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_10 : List (List Nat) := maskRows q41W [3,0,2,4,1,5,10,36,93] [9423,12495,4311,7327,8351,226975,227487,5279,6303,7839,11423,10399,4247,9579,9531,17723,4895,3871,4407,227871,62455355,62448699,62437943,26223,104065643,228471,31863,30333,18015,8823,52861,12255823,145519,40047,104047,131695]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_10 : LevelN true q41T 7 q41d7_10 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x13bc8877443ba21de490ef73bdef7b9c,0x190b2164b4b964888596b970e12df0dac5,0x6e5baed62b00a44bdd2f7b16d7bdcb7921c3,0x3c9249273867e7e721d80babace7592f74,0x6d739249e67f259ceb25ee90e4e433,0x36bc923d2498260c183f07e091ce44c0e02ece,0xb9ce7222239249304fc183e4739ce4444,0x64e498248e4983039c88e433870fff060,0x198260fff2793fc22112102b9c150285421219c,0x660c109ffe15ce0a8142a19ffe0c1e4ff0884484,0x909749797ff448913ffd3d0a1429510ae,0x1c2eff9797e222448842785f2220544444,0x70bb0b902cbde4449e40be8985cec21539c44,0x9088151112d7bd9c88e2e1c25c3870e1739ce44,0xbad7b5ed7b5d1111c8b722391c8e4721485,0x12222222225519d555199d55494346d,0x69bb54776b7ebea4f6e3f6d57fd55169f,0xb5a776b64fbb162670e1fdfffffff8f71e,0x2c5895897a9d14a57321dff7fbde5e5ef79797,0x1ffffffe05e16f72bb0bbfdfa7f1bf8ea9b4da,0x12deb69b4ddddd72dcbadffff924924,0x1924924ffffffebffaffffffff924,0x1739ce4444924924739ce4760aaac1583a,0x3d757c1582f5557aabbfbd75d5f6f55bd757c17,0xd560bdf5fc78dfdaaadddd76ad6bbb9369fa,0x12df6ab6ae75546c03221ad6bba23fdfbbeda,0xd368eaa4a7e84ef547554776b4ea4aa,0x35477aa7fbbfde9faa2d5517748855ad7744,0xb6a9b45aaabd516f6b5acc2222add54619c,0x1924aaaa1b550b088904650b0c331133,0x99e7267bacfb0e49cce790e0177924b39d6,0x14bdd21c90e496bc396b99dac19e7393,0x4302e7accf6c6f62d78ec05d5fdd7ec76305646ccc8664,0x133336643333528f9ce1888287367d87d75d431,0x111830e480a70c6a8444660c100ba601c182603,0x30095812b62c587031622223d60c0233060805e2603804ac095b1,0x58b0e062c4458dd8d31a637634c6aec6492aa9f1,0x11162c4460d868458c63231aa]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_11 : List (List Nat) := maskRows q41W [3,10,0,2,4,5,6,17,1,7] [27743,22081567,28207,56635,24540219,56383,24615995,264255,265279,30815,31279,81199,24759,9375,223,15543,40119,209983,43191,29879,267327,687,19814461,227391,67647,268351,19596319,24671,25135,121147,88367,10587,9999,64861,130143,117855]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_11 : LevelN true q41T 7 q41d7_11 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x330000a92498260c1249800bc492d784c16bb0c,0x6461805e646192492d78c3260b5e9fb531aa,0xd315ad7763557aa637bb1392300e1c92f71,0x304e490e5ae724390e4396bc924,0x99c90ce017a86626cd89b3627209c8724,0x36bc396bc8c6ec6ec6ec6f241bdef86486b,0x3243924969790e1cb5e1800a920c33,0xf5d75248605ea496bc21daf7c36b315ad77aa,0x2c56bbdd8def557bb1bdbbf7b14444bba4858b,0x6491b54d1b55094446509609988c1a,0x444e35a72aaf7bdee8668866b5dee6773,0x13bb166562c4ca566653b98149b9c924887744,0x27744219dee77bdef7392a8cdadaaa33a,0x1aaa92868c0a5d1c9555554776b48677aa,0x68c0a351c94fd0d51dcef55552161635a5,0x30b2aa4924952d18c8c648352318d,0x5ac6554632a46318c6318c8c6496a196a,0x65577eefd53f545bb4b4d6969ad2dcb545aa,0x68957abd50944a241b0d35ad6b0caa1111,0x4a4294ac8294a323219065294a51111694a224,0x94a5296464320ca5288b18c6318c6318232d7,0xc96bcb5d84a52b162c86419c92444918b12b1,0x252c90a592d2f0a053616444216d7a7e8a5,0x3557aaefded5545bb5a5b9d55190d6b5ddad,0x88d53fdfbbe75547ba4435ad77446d5369f,0xd551d555ea8ee4f029c4260c1830793fff9e43,0x9c81108909fe110890842170b20ac864612b162cca500cd7,0xdca42f6def742952e5b958b1296f72b1ff900a7c,0x1900bdc9f304c12d2d2f2f27583aea7cebaf,0xff30627982c05f1d673ad744be0b817d4ff9f2d784,0x3f6bc930015d9800bc4b5e4c0053e609824260b5e4,0x30fa8605ea5af21817b87210ed7]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_12 : List (List Nat) := maskRows q41W [2,0,3,5,1,4,10,101] [1634135,9839,20831,73023,114495,54127,54383,31583,114751,115007,22909,115263,55151,55407,34935,31839,115519,69999,70255,21115,14715,23135,44277071,44481103,4283,16031,3771,2487,1975,1973,115775,116031,2207,31436831,116279,116543]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_12 : LevelN true q41T 7 q41d7_12 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x12e1c25be1b5ae502af7bdca5bdac56014897ba58b6,0x1bdee4294444ac0292162e492ddfbd9b54d1,0x944460d86844852caaaa2d3fdfbbf545dd,0x122156b5dd11b54da7e8b5557aaaa2de41,0x3064805e64150a9e9d7f5ef4cbdd75d4cdb1e3,0x6cdbddb2d796bb69b42d1696eaf57d54eba,0x18fe3c6fb7fdb5554a534e9ad3bb5b475477,0x64a7e86a84a511836a111528b1ad2caa,0xbfddfef4fd516aa95baa42f39cba236a9b45,0x1aaabd516e262642108110890839c8fb5bf3a,0x3d4dc78f5aa534842104cc454a16ffb675d4,0x3b8f1eb7396828f051ec0601180c060108422944e7384ddd,0x1d112102211210846d5345ad1fce7e17aebabc,0x31fc78df6ffb6a8b7aaaa69d35b559c9ddad,0xd1d5494fd09dea8a2239c9635a511836,0x1a12caa2c92162e49399cf2ddfbd9b54d,0xc2c924b542caa2d553fdfbbe1e721a156b,0x577446d5368b554fd5ea8b7aa9246c6c,0x642c168b6b02b2acce8bd49d4b54b63c76a,0x3d75f83faaa921c8d38d6b5a721c924,0x6d435425288c1b0d0888c2c91ad2caa,0x12c92162e490b9c92ddfbd9b54d85924,0xcb542caa530145214b24859c924b77ef6,0x16d536164925aa164b54aab77b7796aa,0x12c90bbbdb0b17248daa6c2c92542c,0x69fa64322aaf54012bbf70256fdaaa9917efdd917aaeeff7,0x164777df643f7bbef8094eeff764777d90f812bbddf7ea99187bf7,0x1646150a94a5088888ce492aaaad6b5ad6a,0xd0888888888a953924aa5294a924aa,0x6a844445422670e4954670ced5524,0x3f3cf9ce49ce492f7e7ff39d753b5ceed461,0x1614e739ced619c9d4ea4927cf924e109c,0x36b5ad7bdefcffe59ceb25ee96bc9249d4,0x33a924924924924924924924,0x19384272d6b5af7bdf96e5b97e5ed6b5af61a,0x46986f5554acab33a9d553f8dfc75a3fe2da,0x44469aaff54debaeaf23f8f1bfb4c37adaaa,0x1bd53efbfddfef6aaaaaaaaaaa0c3b30ded7aa,0x43dd0dcb5b9b54db5ad61111115294a9c9c,0x6492aaaad6aa1150a953924aa924f,0xfffc924924927ff5fd7c924924,0x1927ffffffffffff1dc771388e739c8ea,0x343435fffff43e2d16d2b2accea7554fe3,0x2fe3ff]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_13 : List (List Nat) := maskRows q41W [2,1,0,3,5,4,61,13,32] [2935339,3343391,233535,234015,234527,146463,223,5215,10847,4687,3663,7775,9823,11359,3774511,81212478,147007,147003,235067,235567,236063,42559,8991,42679,42551,5031,37799,9111,42557,4013,4509]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_13 : LevelN true q41T 7 q41d7_13 := levelStep_fast (nl := 324) (nx := q41x6) (decHints q41P 914 [10428540194614280449,800266391844403467,16288265907431226251,12746514823646563252,845475111680574129,461024272497449851,1034579286069218825,2482089413690731264,4477105925678871011,7053215398235106787,4952564327000432734,12817822930596203451,16293472657363576288,6812571987104489649,13541797078612253451,12807799593333668676,16288142280280121776,3317811799118262453,13133119069160583970,651084620180669513,3895121869749379554,4929674738598833204,4674934609914403078,2202370607908991940,11211258704156696580,16792564062075531440,857687233795240375,11027504113169205696,11248599895656563120,837117017707846556,800266393809369374,1986617097942964704,3612089970303574457,7233029775218557490,4084959169368099076,451593765948469028,1989480683174301332,10025781503934390850,12806377117479308043,10416867865152566345,13384706908785514854,13094598059444247569,16076702027714048225,1277266612206091889,1382941673706807826,16190969046871468003,16144942389832064545,3613895093586276528,16190687569508696830,18317233002966818337,4478232375310934274,3102427089419120611,16374566941825819166,2164839477701140527,3905533634263540194,6558898131848728118,13596574755249967195,1025047869429805244,3509160836246933046,7306357435991941682,11581482209573692773,4661433253460227339,16072092576897698620,10019114693988078258,3714215198411901877,11975273456774392374,584887774496205397,5814346480611167061,17335163802095866450,12862807249588455725,16161994155208090080,17493093064499376,12222779344496336906,11593683405794044171,1954088211464451328,9358288576339843851,10055219313010626737,4654755221969346389,2612733956079256031,812198102603203046,10416984948035822603,649181320642081312,16165703825256145068,831831268645714625,1955155065550677026,4]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_14 : List (List Nat) := maskRows q41W [0,2,1,3,5,4,13,16] [118335,57151,6739743,1307643407,118591,118847,6748731,119103,32887,8979815,3273519,4255,1432427,1636443,7071,33399,7839,119359,20319,13471,4767,12246589,119615,6303,45687,22111,8863,12250685,119871,19055,4701743,6047,2042727,1430887,2711,12244535]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_14 : LevelN true q41T 7 q41d7_14 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x8e7222a508ff8ceba9b8f1eb775aa5295c3,0x43ec1f1fca94af11f1cffa8675d4d0f1e3c64,0x3acaddd6ab2a570819339f207e1e743c500240c3d65,0x86f3dda1ee9739c8790fb4096043157c37019386e05fafdb86d6,0x6f7bb0dcb7edbad7da97ba5fb6f7bf6dad7ed1aa1,0x45ad15672a9d751fc78df6ffb4b7aaaa1ff1,0x1688b55fea9d751fc78df6d536a986f4c35557,0x3555bff47554f817faace586ec3557aa6e72df,0x7b3b3c5ad19d751fc78df6a94d52b2ae5d4aaa1,0x11111c88e72732ace739aa90e4e75391e,0xc8f3cf59eb5deb5f39e1f0e664938ee5b97,0x1e24399ce6497cf0e5af9c86619db3aced6,0x6cf3d67f75f33b67390c3081e43336610e70ce4,0xc9d1f24336610ddddaaaac7a1f6842ab76d6,0x36258ed9c876c55b6d6b3f67ec4b5ad660d83c5b6b62d,0xbef889a9514a939249c876bded7b5ac76,0x276ce43b33b6dad6db3f63b5ad6333b61c2d11,0xb7fb3b3da22d9d75021665c76c78ecdce5a22224,0x9092aadacbdeddeddea8447477485ddec241,0x8c926c5c6d536d6b12c76ce43b5b14005ad6d,0xb2dad6b59fb042db67ed660d8325b14f81877df7cecfd9f,0x17dfd333d7dfdd7dfcee5f7dfdd7ed6b3d67ed6,0x16ed34f64d7db9cb71d1d5699deb6b39a1,0x45a2d111d27eff6120b45b3aea5b1e3b354a,0x2daab5ac4b1db39db6db6d6b5acfd896b59fd,0x160c96d7c0c43ef889a954a519f2f7e739c37dada,0x34feb2f77fbbfdeaaaab6b74cf74cef55744,0x57ab5a36a9afbef9be6fe721befb30162fbfacb679f,0xdad67cdfdb3f67cccccdf7dfb582154dd699c,0xc083f55479cd551d3e6677152847391f11,0x1f393ae75d4dc78f5bbad5294ae187d9c924,0xc939c52a294a3579f9aa1d80c4bace7592f7,0x52d787399cf3338f0015e724e3b9bcde26739,0x3c33664b1d83ce43c80a3d676db06f62d783b01897f75f,0x1ce72199b3219f391e8f3cf7bdef7386f191ef,0xfcf79e0314f3cf330316f3cf11e79e79991e78cf01818c33,0x2673130fcfccf133fe79b3031a66646643333,0x74d9ee739ce72c1bcf1b07ba7accf72028f26f018b7983,0x40c69eeb079ce73af3ccf740c76818fdce739ce73960ded,0x5e357fe73ba063f7739ce74c99210f739dd]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_15 : List (List Nat) := maskRows q41W [1,2,0,4,3,5,11,13,58] [3269799,114751,18015,8823,114799,114863,4815,3791,18127,37583,8935,8807,72303,30831,4327,115359,38784031,29837343,38774839,115231,147519,38773819,3313207,97951,18207,37663,9015,98079,97823,240415,240703,241215,4895,3871,7995,10043]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_15 : LevelN true q41T 7 q41d7_15 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x1dd031fbbba027b6b6b4bbba028f484adaaddddd,0xee8f8fab2a5788ffe4455f3aea6e3c7add,0xeb72a52b840c90f9339e663dc9c77379bc4,0xe79cce7242679cce79da4b1876ce43ceb3b6d9e,0xbd67f75f0f390c3ce739cf6903c8790f21e43c879,0x9086a56559ffff0c3213840c822a508a9593,0x99e739cb3249c7b87ce739fe7c3e0190e70d98191,0x26664e739c6649312643e70cf018192e73fcd98193,0x999919924ce499e64ccf3cce598194ce7246643,0x1e7332673ccf3279cb3032b9ce48cc96b6724c879,0x279c999879664cb06065339ed032b960f24c8661b079ce43,0x166181270fb43ed0d830d833333666186c19f69b066c199b33,0x599f68191360c0c99b066c1812767dacc093b3032c049c0cbb360fb583edce4993,0x7267ff9cb3233c8198ce4992114aff20127032e0a44093e739,0x720a5c14b999086642012720197024e0a4430eab74840c329484,0x121084e492490c0ccc90e199f9f9c876,0x10334eb39d64bdd2d78738679ce739ce7393cc,0x26f0015e1c9ae76a6ea673933780cdbc7bacc9d60,0x4c0ccf47d4c060670ce7270cf39ce739c9e76d6d,0x15eeaf39c9eeb36363b06679ce739ce7393c80a3,0x1d676db1bd8b5e3b019a7f75fce726ccccf759924,0x193ffafebe492492493fffe4924,0x64924ffffffffffff739ce4444739ce,0x28ed31d13fffffff6fb77559566753add,0x1033bbbb8f71ffe9e9ffffb5bfb9ceeffef7d,0xf7665a00b74182b12ee865aaa286e2ad6b2b91bbad,0x25dd294bbb1e8606664870cccccce43b019e,0x1759ceb25ee96bc3e4ce739ce4e478f9d4d,0x2e76a6ea19e726f019f78f759f6747d1f50e00a73,0x40d019ce726739ce73b6b6af756679ceeb305536,0x4c3b6727901479ce73a76d3b019e78dec5b67f75f33,0x279ce739366667bacc8029cfaec3033f0ce19924,0x9b3738d0c2a19e24fb0d9f64924805664924,0x192492492492492490f1264739ce,0x14444739ce4444739ce4700a7386029c053981a066029c05380a7,0x9f386f3dc79ee333666b3ec599bcf761b3ec1d13,0x4cf4db96e7f3f90bb36753adeb7771ee3dd,0x1152877b1422a9d75371e3dddd3ec0a7bbbfc,0x79ef3def4f393a3eba366e71a1f621980a7379e,0x13014fd86029d980a7014ecfb0e4e8faea79f3ccfe4f66e,0x5c686150053999e24fb0d9f67676374dadce5add3d,0x4f39ddddd33dce77774ccdbadecddd]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_16 : List (List Nat) := maskRows q41W [1,0,2,3,4,5,13,16,6] [3294767,67703,241727,32943,43103,43039,4815,4751,3744799,24488479,3269199,47167,431,242463,47391,47199,47135,463,399,72479,31007,4431,45175,242751,61023,61551,36527,24520251,14289951,7855,243263,62583,243775,21087,7771167,9903]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_16 : LevelN true q41T 7 q41d7_16 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x1defbdd9b3a00e01d6e87541f63917d8b5b9bbadecec,0x3bbd9d9ba23952a295ffc924e43b01a1b5af7,0x1b5c54a1eb39ebc47e49d1f5d4b63c766deed,0x272d7b5ad6b3d6b6739b060686ccedb6b00a8b6d9f3,0x133b5ad8709f1ee3dce738f1bd0de78de7b9ce9e,0x5e79981a279e66068de23c479990cccf9c79ee7000a80157b9c,0x3c666ccc8643e3c0629ee01903780acbc486ccd9990c9c,0x2f71ee3dc7b8f71e03480695e660699e23c4788cc0d38440d433379e,0x5e379e79e3379e3379e799bc0231e79991e780d13cf3d8b5e,0x24788f3cf1999f6bcf1b336678b716bcf1e2d2190cde,0x40c5bdda0644d99b3c5a02a316990c9daf3379e79e7bb5eed78258b5e,0x5e678b424cc0d48480d533c5b8b5ec5b8b5e79e379e3bdfdef3bdde,0x2f3cf3cf01abe9ee9ee99919bc06b1cf39e011802c9e9ce4fecec,0xff1e9c0165d7402c88120354e0522e01181279e016402c8cc84bdccde,0x2f00b2016402c805910812201aac212c20a4406480b3025acd9dfb6fdbdbda02cc0599085,0xf617b2f7bdc802cc0d42c059ad602cd0844016602cc542a924f,0x3d75ea1154f3eb075d4ffb63c766deedc182603,0xc9830496969797b5ed6b5acf5b390eccedb6,0xdadb67ed6b598360ed8b6d8b4ed6c4e2db59985b61c36c36,0x1c31e860666199ff5fd4876035aeb39d64bdd2d7,0xc9243982609825a5a5e5e493faebe4,0x3259ceb25ee98305af3130cccf92433333,0x2721b3035d63b01af3b9842ecc210e1c3870e1c,0x1b4b4bcb9e0eb07478313260b582176382e789031864,0x40c91dacceec4ee10b5b137c4842f7b01b0c206c6cf3d63033c76,0x420606bad89b199999999dad6b39984309853b5ad6,0x38b71680a9b626c10b33b05b61b61b1d8ec763b1d8ec76,0x99e240c69900c99b3366614f085676b610a170e16606c8281b3c37,0x17a5e5e5cc0da5cccfcfcef7bdf0981b571b8dd7,0x9cbde4bf27f605fe49c0b840d9bb0b9d84ef701657,0x6f7b909730b7bdf08400d9e1c3870e1b5ae02a5d74bbae10,0x40d8daf6085c204217b0bd96b25ee823952a94af3f,0x27cbdf89ce739c37c0db777fbf77db54daa6a94df,0x1ce7e9ad1a16de4e8faea1becb8dfc78df6e72d,0x1aa333bd55572492486b921c333f3,0x7ce43b01b7ef6efdecdaa6d53facbddfeeff7aaaa,0x35b5ba7fbe677aaba22f56b46d536cfd9f,0x5fd7dfce72f8606d9f7d981b87dfd65b3ef62d7dfb01b77df33,0x4ccdf7df7df7f08428cd1020fd556d6739aaaa,0x1a333bdd25e5d85113511399e6624444d,0xbb5c9ba76db1eb0640a6febefbfb9dcee81b9dd,0xeeeed9eb3dba2a1569e97dbed294f542a1,0x33aea6e3c7adff6ee88a95957ff0d5bbcdd,0x206eb77777774542a6e5b933f1f1d93adeba,0x66e3c7addd6eec9366e9fef9f24924,0x19b00ddcdb01bc759ceb25ee96bcbde227339e4,0x3a806f5124d73b750d135111112c7b67dfd,0x7739cee81baddddb6bd8b5edb01bcddd3337f4dfd,0xe85d]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_17 : List (List Nat) := maskRows q41W [0,3,2,1,5,4,13,16,34,59] [20027,52343,39031,488511,83039,40095,46239,489535,126047,73887,20783,20639,415,59503,399,815,8527,59455,59695,59439,490799,8463,175215,74895,75311,6603855,491583,492575,50271,112735,204959,671]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_17 : LevelN true q41T 7 q41d7_17 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x7739ce9ed56e73bbba7ba89bba6674aa,0xa9aa6d369466666677aaba22cd6b437c0df77,0x5fefddf6d536a85421011210bd85ec2411924,0x2108b810b01bfef6efdecdaa6d5369aa6a821410aaf,0x1ecdf688b675d4083ecb8dfc78df6e72d21097aa3,0x1aaaaaadad7f597bbfddfef55a42eef612f557,0x288bd5ad1b54db3ef81be7dfb01bf7f5fce437df660701f,0x17f596cf3f67df7df60d832617df37d9be0705f7ed6b5ad6,0x1b3cf5b21bd6b66cf59ece6cf59fce6d9b3d870bd6,0x2d529bfd9bed116ceba9afb2e37f1e37db9cb54a,0x1cab9752aa9fd65eeff77fbd52954a52b545ddec,0xf2eaabf139ce738daa6d9fb3efeebf90fb70bf9,0x17dfd002d67f596cf3f6ce7397f2fbf2fc9c270f99,0x189c9c773739cf0899e7339ca258f6da4d3,0x5fceed9fb3cf5b39c87da1721bf9ce776d6b5ad6,0xdad960ecf3d6b3cf5b39ce739ce6cf59ece6cf59f,0x1b3cf5b0e1b3d67a48f478de79e78cde0336f3c6f019f,0x192479e002af71ee9e79981c273ce0386f23c4479e79e664,0x6c763ce739b5ad6b1db6db63ce739c8194b3c0709e,0x6c067b599e9eee1ce739ce739ce739b3d67acf59e,0x1dd0389a071765f937b34f39ce65f93740e2bb5ced,0x739bdf2425efb9cdef7bee81c5ddddc36b5af6d,0x1bee909726ef65ad7d5a5ee92753a9d47a4,0x192491e7a49d67acc79e93397bae9eea65e,0x5ccb8dd8f1b91ad47900e3363a3a244724924,0xc92491e038f23d24923cf4e67998f474,0xba24479c0721ce739c8888f201c947248721c,0x2f4380729e86072e3a5a5e21bcf12486e733461,0x268f3cf3c11739e47888c20731ce039af201ce79840e7a2380e861,0x103a2e9249399cf1e80565ce739111248f48e,0x14b5ef6dc3b877775c88e739d6bdaf6bdaee4,0xa3911109ba47201d147222223911c8888e4,0x1721f0f9ce73866660670cccc0d0603033267d9200173,0x13660748cd981d3359b016cd80f1bd8b5ec5a0749ec5a79ce72f33,0x17b5ed7b169999e739ce9b3d086e9e739ce40caeb3,0x13d3dd086739ce739cee81d4d03abbd00b29d4e72682a9,0xe9e739cee81d5b6d80466e72c00165a02caf9d3c90f739,0x777740eaeeee81d6dd6000b3bdd2fb7deddd231dd05537,0x1baf75720c199ce730e4889f9cfc3eba,0x7a923b1e373511ae4924ce739924924,0x649339ce5ce73a4c5b244444ce739ce739,0x739ce6491ce7391d248febfacf59eeeeb3,0x59eeb366cf59befee10389ba1003a9baf81d7ddd03b0fee8016d,0x1b3f8df086eeeebeff7dd7f5fd086e909ba42041f,0x2fee1038bba1203abafeebf9cd9fb3efbf960dfdd7c985f,0xee739ce72febe005b5f65b6be075df7ecf3f6ce6c7b6,0xeb034f39ce775975fb637ecf3d6ce74f242053d,0x39cee81d8dd]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_18 : List (List Nat) := maskRows q41W [1,0,2,3,5,4,16] [61791,61919,62047,6367,6303,14111,62175,5471,3807,49581599,62399,62511,834207,22047,62655,11229471,6122015,5816759,62783,9183263,29484447,1648695,13059247,730543,62911,63039,832543,63151,63295,841887,63423,63551,938031,15814459]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_18 : LevelN true q41T 7 q41d7_18 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x26cb6660058ec6cc0ecb366cba7bbacd9b2b30f36cb29b365,0x3679eb3fbafd8cedbb63ce72618016365b1bd8b5e3,0x1b01da7f75f33d365d336566cd96d6b5accec76ce43,0x1b3d6b5b6cfdaccd9b2b367673ad6db61657d9bfb8ad,0x1b68016db1e81dbd67acd9eb367accf759eebefee6d9,0x3acf70ebfbacafbef85db681dc7acf6e2ddd7d9becdfd,0x17d9bf85fc2f81877df0310fbe02c75f6607759e818ed20196c240352cf081b2,0x17f40dcebe07059eeb3c3a10d7f75fdd7df7c0ef6e81df7f081e0,0xee8503c3acacafb2ebfacbacbbafbfacbacbaca02c5f23e4,0x17f5f083f85fc2fbefbe4d031fa4032f842406a825840d9bfbafe1d,0x84b5fdd7dfdd7ecfbf67f5fdb673afe80b1b3cfd9f,0x17df7f59b3c3afbefebefedad6b5acc1b07621db16d9f,0x216d9b643b01e2cd99d80f1ed996d6d0af81de7dfb5acfd9f,0x6d6b5ad6b12c76ce76db6db5acf5adac1e2db61d,0x6dbba077f76d6b3efeb2f77fbbfdeaaaab6b7485,0x1ddec25eaae88bd5ad1b54d1331ce7f39f3,0x32747d75371e3d6eeb4cf3933dd67d92499,0x39ce649249249339ce6403c924739ce4,0xa226739ce739ce739cc9249239ce7239f,0x1a7f5971bf8dfc75ba425cbbbd95b54eba2dcbd,0xaeb5f37cf39ce5f79f37d95fd7df7dfce739c81983,0xbc06b1ec206d7595975fdd7f39ce739ce739ce75e6579f,0x5ed7dfd0163acafb7b1a6d3ec33ddecec3d3d6e72d,0x33aea766b2e3ecc78f4db9ecce5bd9d8fbf8f740ec3e10d,0x17f581ac0dd7dfd0bb8777421a4205086eeebecb8df,0x71e37db54ddecd2b6a9ae5addb4fd5569097a,0xeed08914a8a517b0bd9c9249c9c810b01e2ef6,0xf7ef66d53672a55354a6ff6767c6b460b64,0x1e805975d40859971db1e3b759cf52484200b294496a,0x19556d65ef6ef6ef5524d9ba42eef600b3924,0x324d8b8daa6befbfafee8291646e829d052385f7dfd65,0x2fdb70e1ddc2075b7bbeff7c899998888889caa,0x1927cf33016802d2479e93de7bc05a75d40939c12461,0xb0a00b4016802d005a30b0c01693a9d493e7c9262713e789f,0x1b39d64bdd2d71a1a61bd52b2accea7554fe3,0x5fc75a3fe2d116fe73f3aea3f8f1bfb4c37da,0x35b57aa7fbbfded55555555555bac370f743,0x5cb5b9b54d924ffebfaf924924924,0x7fffe492492493fffffffffffdce,0x2e7222239ce723aa8686bfffc5a2d56559,0xcea7554fe37f1ffbfddfef6aaaaaaaaa0f743,0x2e2ad6bbb91b54ddd2dc4444444739802d24,0x19f9cfc0169d75d48ec78dcdaa6e735433a1e9e,0xf52491e92759eb2f417baeba82ec78dcd44,0xb6392392ec1491712461bfb0fddebf1ee5d82,0x386ec15fa60babdf0dc0f2ddd85d235a22c37fafaaa,0x1ce647df1f11f]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_19 : List (List Nat) := maskRows q41W [1,2,0,3,4,5,8,84,7] [79661,254527,131167,6571575,17963095,14312853022,17963310,22863,255039,255551,52831,52827,2909215,256063,256575,53039,6677535,6678063,148511,149039,257087,72795,73007,149567,149563,257595,9405,17597,5303,6327,223,3743,258111,431,258623,63663159]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_19 : LevelN true q41T 7 q41d7_19 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x6aaa9f7df7df7df7ed7bdaab1d563aaaaaaaa,0x6aaaaaaa89ba4b5c0f2ded7aaaab5ef6aaaa,0x35554222222239cb0caafce7e75d4b63c76,0xb6a9b5527b0cf8f4eba7a3a5a5e3d23d6,0xddeb5c4542a351aa2a2acab2a9542a1133,0x842dc95538060e439c9ce49ce7396bce01859c,0x33925af6aa0c0c356d55576def870dd82c36b5ef7,0x586e5b80a9bad6c125ee0796f745def7edbb056b5d821a1,0xd0b45a5bab2acceba8fe3c6fb7fdb543fe2d,0x88b7f39f9d751fc78df6d536aab586fb557a,0x68cccfdef3e739ce739c3e1b33667d87d9cff,0x673aea1b9ccd3b0d39ce719f61999f39ce739c,0x1e738ccd99f61f61f39ce739ce721b33667d87d9c,0x3ce739ce739ce739ce739ce739ce73b59f6f681e667c,0x3ce4ea7467e7e7ce7393fe1b9ccd029a33ec,0xe98e473d817b3472399d4eb7771ee3dd13d1,0x16a94d57faa75d4dc78f774f4cf4c2eeeef7,0x77b861f67656d006d0c30c3eced03cddbd95bb4e5adcddd,0xb649393cf9f271dcb72fc49c927243,0xf2d7d661eeef987e1861e00fb43dd2b30807b8ad3,0x2199c927fcebfaff924924924fff,0x3f249249249ffffffffffffc771dc,0x29c4739ce476b2eb2ffffeeeeeb2eb2ee81e7d65,0xeffff87ba1e28f1478add3fffffffffffff,0x3ffe1e87bbbba5ddc1a63a27ffffffedf,0x16eeab2accea75bbb8f71eeb2e3fffffffff,0x3fffffcffffffffffe739ce739ce7199b33,0x4a643e739ce739ce739ce739ce739ce739c2b3,0xf6f681e82ef72f7d2b2f70c3a00b9b418745dd2d538ab,0xad65723775a4286528656207a0a592418324,0x15294a52a7272491ce73911115fea9ceba,0x7a91d8f1b9a88d72492294a54924924,0x6492294a549c9239ce72222294a5294a,0x54a5295249248e739c8efffffffffff,0xfffffffffffa94a5492492492294a,0x15294a5294a549249239ce723a8db4dda,0x1ad33be9aa95523f4a6e3536a94aa7c3aaa,0x841ad333b99c9a79ca94427efeeeeeee81e9,0x777754a5295aa519e4f84ff0c30c81861a95c,0x78671e864e5f9fd9fd9ce73939ce739ceb9d33,0xf6f6919f6bbb5dce7392f2f7bcbcb909e17fb39c,0x312261b81eabdf0bb0bb9c6f619f635bbaa6b553a,0x7a9b8f1eb54a699eef6766ef6763f41bf8dfc754d,0x1a6d690972eef656d369ae5b975a662626a,0x2a52b9ce70f77755fea9d75371e3d6eeb43ec,0xa8ffd5aad56a95c3dd]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_20 : List (List Nat) := maskRows q41W [0,2,1,4,5,15,3,6,7] [80079,80215,259191,74303,40567,9811065,81471,44151,114239,91003423,4085295,5295,5431,28783,13431,6319,6455,259679,75839,4967,150111,150223,260303,487,260703,49215,61039,61559,261215,261727,31355,84603,55359,21103,262239,26235]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_20 : LevelN true q41T 7 q41d7_20 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x197e4e5fcf9fce71dcc3cbf387cbddfc78dfda,0x1decd2d5396b76d3f5a1f6ddfeeff77eaab683ec,0x2196a916b46d536b6a881f6df399992fc11,0xe4f92d7b77ef6d12f6761446491b54daa1d,0x4448424131a31195423555466733933,0xd656b6b4472677aa7fbf77f68cccea916b4,0xb6a9b555b54667756559350888864e1864,0x3ff93ff52b484d03d7baa51084271efe73ff84,0x3ce719938672739ce1f0c9ce738cc980f9c33,0xf3f9e643664333939c664dd0c3dd29484dd,0x6a830c8421339f3e7ccc9271dcb72fc499,0x739cf392d7ce7cc3f0f3acc3d0de7bb43dd2879,0x739c8666cc21f3e7ce7270f0739ce1ff39fc,0xb32719903024e1861d5507418741809e0c051861865207da4,0x47239e95d2b9241ff19d752d8f1d9b7bb6d7,0x1ce7fe664e5afc1152b92d7edc212c3dbdacd9f680a9,0x4bdbd8079bb7b4a07a2f7ed5afb509da97edbf6f6f693b6f7eded,0x47391febaf1ce467ff5cebf059971db1e3b36f7,0xb64c1ce4e49396bce4939c9c924feba,0x1f924c1603d8eb39d64bdd3060b5e7249ce4f,0x1ebaf938ee5b97e21f2d7c3870e1b59d775efda10,0xdcbd9d85b592f74b042d7211b96e6abd5ea333,0xdc69ad6d0ceba8fe3c6fb54a6d5673e67f59,0x145ad1fefddf6d534454a3bd5492721cf3,0x9fc96efdecdaa6c390cea9feeff7aadaf3,0x27f548b5a36a9b5b5466771c8e4cfdadf,0x239c8ceba9a5c78f197595bfed294a52947391,0xb54a68ff8ceba9b8f1eb775a66cfb3f39fff,0x7eab7774f279333333053c0a7999347fc46d6a,0x6872226672ab39ff3ceeee8e472a519b3,0x49b3ccfe4924b39d64bdd26c867c96,0x6ed086734d6fef678b5a33aea3f8f1bed529a10a,0x6a88425ea9b9aacb5a6667548b5a3fdfbbed,0x1aa6d66b26677aa]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_21 : List (List Nat) := maskRows q41W [0,2,1,3,4,5] [818619,821359,824863,824111,32895,821431,4591791,1535263,362079,362078,5870943,32959,18879,3981535,413103,33023,421039,1389551,621303,33087,366239,1029367,12335,33151,417263,33215,33279,7345847,366303,7346615,417327,1380767,6632799,10355645,33343,33407]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_21 : LevelN true q41T 7 q41d7_21 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x108097b3b0a232496efdecdaa6e44448424aa,0x1da7fbf77cbd9d85aa45ad1b54dadaaaa21097,0xe73cece16492679dfbd9b54d99ce4933caa,0x39c87d8195fefddfaca2d68daa6d6739c87db7aa,0x191b96e6427393fb3fb05b1a31b3a9d5b1e3,0xdba52baaace79d9c2c924cf3bf7b36a9a23c,0x1992555bbdbbd56c2f6769649246d5366c,0x613b7b6418607b64e8005f53a80a70444fa1eba311,0xd5492400173a0017d490924926002f1d4ebfaf,0x382421084739ce4444e62713c739ce4444724,0x1924927527524924924924900bc4,0x324924924262c262c739ce4444739ce444,0x28e739c8e92181ed8002fa84921c921c8e4,0x1a63d5755d5680754aa4d565599d4eaa9fc6fe3a,0xe8ff8b445aace5537aeba48fe3c6fed531aa,0x201dd36936b691fa03dd552461ea75d30c9230c,0x2c300acc99cb9c890005b91f7dfeeff77555531aaa,0xd5531aaaa7007f47207ba1b803fa2d11cdaa6a007f,0x6a8686bfffc5a2d565599d4eaa9fc6fe3ff,0x2ff77fbbefbaaaaaaa83dd0dc545a2391b54d,0xd538a8e759c4711d9cf6bb14ed739cfb9fb12ce,0x2e7306c1e2d739cec5afbe239cf33c9c8ee6f14aff,0x1e1339cf681efce724ed20a9439cf88fe2c93a014fd4,0x1dc78f5bbadce4053e2cce738b31662c9c92724924,0x38993a9d4c493f13f8b247391312e03e0e739ce444,0x1472089395991dcce738b389956559cb5b556,0x125899ce73665b6bad6759fb3f9ce73903dfacacbae,0xbd8b5e701f07f75fce73976739ce739ce73973cf39f,0xe81f1d657dcf39f15287f166fb445b3aea6becb8df,0xe3c6fe73559200b24adce739aa7df7f597bbfddfeee,0x1aaaaaaad217771600b34aa476baa91c89a8e,0x2daa6e2cc58391ca94a5739ce62c1ff19d75371e3,0x3addd6e2c5078b2a87239d5713f7f162942d16c,0x3d4e9fa0ea9fc6fe352b2aff5115baa1152b84,0xc8e7050a192492724ea4ebf1673e4e3b8e,0x789c4909c77138e4c58aca9ad5508f102924,0x6a9ce529feeff77df755555078b032d53911cda,0xd36a881f6a39d5524303db2747d4ea4873a,0xf47d484344e71c9d75d740acf92480a7249014e4,0xc4e39298b5a343a033d3ebeaa93641f11f,0x888b1111111622223bb0068491ceaa5672a,0x3006875d7523b1e3736a9b00685560c1d7f5fc3f1f,0x449ce11422a9cebae8e6e3c7addd6f39da4]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_22 : List (List Nat) := maskRows q41W [2,3,1,4,0,5,54] [66879,8878907,67007,2757815,67135,2764219,2760479,67263,7042619,67391,2766879,67519,7144635,67647,1391,2799,991,975,2031,2543,16351,67775,67903,1143,68031,13161391,13162031,832695,68159,732703,2058941,68287,834743,68415,68543,730783]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_22 : LevelN true q41T 7 q41d7_22 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x1eb39e854a11ff19d75371e3d6eeb4070e2cc598b31662c,0x179e113e8fa050e0a1f3933dddd01c20a1c14380e1050e0a1fafebf060,0x4cfc47c7391803cbaeba39b8f1eb775a4200f2202aa,0x4079028e051cf3de4c57879c87b8ac56e28f15ba5c560c53cf62983,0x2c180f50a1407a85c574ae9439c8f88fe2c93ae75371e3d,0x16eeb798b39cc59cedc59ce02820504a51f3b7b41410282110505d73a,0xf5c0505ce7682829272424e48e4924c1d752029f,0x1e3b89c727555d0b5a2ace553aea3f8f1bedff,0x16952a98d08f5d31aabd3f54c6f76355d7ff4d,0x222d5672a817aeba48fe3c6fb6a9b582a808c205a,0x28046292aa48c3248f491e02b324724924,0x161923081f2e72444eba72759cf5e171678b5a33a,0x3d47f1e37daa53484023c954f560c17e8fa2567357,0x34fd5108047af7023d55d295d7e2c0bed116ceba815f,0x165c6fe3c6fb7396d5139c4e72a88020ccc866420083,0x9a8d514a8a010643305680ad08490285210ccccc041c,0x99c86614ccccd4a33664924873a3ea4,0xc9248605ebe75fd1f52190c8e739c8889c,0x1c49f1ce7391111c9249249d49d4924,0x1924924924001b2492492486c91b24e,0x1739c8888e739c8888e739c8ebb0497ba5ef7,0xb160911a6d8d6c68524888877ba210e1a4,0x61a5cd2e68d6a222490c0f6c3ea48724,0x4c006c843443649c9763741bf43d6f4c92222b2a,0x723d0f489b8f71a68ad62d91aace5537aeba,0x29371e3dd4b9a5cd35111137bef773af7bb1,0x6aeba5b04b4bb9c4239824722207ba1d3048b44,0x34d446dd0562bfffff6fb55956512753a4,0x5371ee3fff5793fccccffc221121240a1484f,0x3ed6fa5d2f70a59113ff7bef773a96ba7383,0x7743a2a2d12a9a88dbdc857151c8826639,0xe7f39f9d75371e3d6eeb7279c80b4050d9050c0a181434e4,0xc9249d4ebf13e0a1a444739ce4444725f9c,0x399339c8286e2294d6a20ad63ec16fb7396ceba,0x3371e3dce5824ce5137bef773af7a5d2cbba0a1982,0x14739ce44a44a6a2344c4cd40acf8a5295c050ca,0x7fd53aea6e3c7addd682865060a18562be27efb04a,0xa94d536753a44dc7b8d4a924927275d4f,0x1050dcf938ee3b89c49138e4]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_23 : List (List Nat) := maskRows q41W [0,2,3,1,4,5,78] [13264955,832815,68671,68799,68927,8879287,69055,3063855,69183,3070263,69311,3069367,69439,69567,3069495,69695,17957181,17955999,736671,69791,1246907,69951,18058015,736799,70079,20812603,740255,3055,1391,2799,1647,1231,975,37821,4228871581,70207]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_23 : LevelN true q41T 7 q41d7_23 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x82865654d6a91397bf1244452b7bef773a96ba,0x2182860cae752253511b7ba5fb51ce449218c,0xc186b93761c911159caa1f5d7523b1e3,0x2e6a235c8663d0f47cf9f39ce1ab3950f3a,0x3d7463b8f1eb775acd821eba1f52bd5fea1eba1,0x1dc78f5bbad3364992648143304c1304c167aebacc13eba33,0x999e72603877774cd982871eba1f93d59ca84fa,0xf5d18ee3c7addd6999999b3609e7bccfc3ce43,0x1d667b8ac51ee94cf14f629e333366147ae87f39f,0x1fce7c7ae8771e3d6eeb4f9ce70143305ced6095d74a,0x3d19a947c3660a08c61f5ceb86cc1410f43d5d3dad,0xfab3950f5d0ee3c7adff695113a3eafd5cef7,0x6aafb7bc13ebab9def71eba16c8d5672a13,0x3d75d20ee3c7ad446dcd2e6888883d0f497f,0x42b25ea6b543d743b8f1eb54a6b24889d67acf477,0x1be737aabedee667d757333bdee3d743ec905f,0x5b9cb47ae8771e3d6e72de2220888b5ad69c,0xd5495524f9eb59ae491138f3dc5f5d4,0x12b9cc84ff45ad6b5ae2e753a927cf924,0x48544e624bcb39d64ff444924ffff924,0x1924924ffebfaf924924924ffff,0xffffffffb9ce7222239ce723847392e56b,0x16b54aff21193ca9588c40a9439cfb5bf3aea6e3,0x38f5aa537392137711889272716b789ef7924,0xc8b5a22fae9612739e4e7116b5ad6b8b924,0x32492498927e27c922259ceb227111084,0x8e472a5295ce73846ffb675d4dc78f5b9cb43,0x427957fa8aadca8454ae139c6b4309c924e4,0x32493c9cf938ee5b89c4909ce2226f7d,0xf70c31209774b88855ad6591bbad2ee94a5d,0xeef7defbba41d1ec2eeee23484dddd8b5cd,0x5adddd03e6dddefdfbeeb28b03474bbb356b5ec,0x31bbaddddd2e94bbdfbe8f6760ee94b16b8d,0x775ac9b2618642174ba42623112d685b322c12b04acb,0x56b5ad68b5ad691861612122d716b8b885,0x485249116b45ad6b45ad116b5ad24924,0x649172492492496b5ad6b5ac88e44,0x14924924924290a4444444446b5ada,0x1aaaaaaa924efdfbf7111111111111111,0x44c15a982b5900fa493bf7efde493bf7efdfbf7efde43,0x322e49703e9171245ad6b1f1f33f6fb4a5,0x4a5535aa9d75371e3d6ffb4a5]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_24 : List (List Nat) := maskRows q41W [0,3,4,5,1,2,17] [70335,5413535,70463,5315119,5308219,70591,8543,2449623,9695,70719,11247,70847,3451,8671,70975,9839,71103,920151,3979863,20914487,26525367,817395,716119,8943,818139,15202383,7041103,7919,4943,71229,71357,71479,71611,9071,12655,2041435]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_24 : LevelN true q41T 7 q41d7_24 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x473916a94d6ffb675d4dc78f5b9cb7777484,0x21309902667ba409e72142e84c27a07cf74841f1f33f,0xb5bedce5b3aea6971e3c65d656ffb4a5294a5d,0x77ff39294cf7774a5294a5ddf2e2bc3ce43d,0x7158a03eb8ac56b2e29e798e28f7715bb8a294a5c5140fb62b142a,0x22a64d93c4621b9cb7dadf9d75371e3d6a94d2131188,0x8889b45ad31a11dd3955235b21c8c94,0x2bea1c38b9192b5ccccf474774ccffdad,0x152a4dd1f11f333dd333fafa565599d4,0x3d6eee3dc7bb42dd36b7396b4cf4f4f39ecd,0x8287dddddddd3f52bd5fea9d75371e3ddd3d,0x4cf4c2eee99e2b774f74ccf4ff7cf73b9,0x1dddddd0ba15ed7b74cc7474f74ccdadff,0xe7326ef88f899ee9ee999fd7d2b2acc,0x1ea75bbb8f71ee8d199b4daa6b54d333333,0x2a576760282367d8ccfb0cf4cf4ff3f9fcfe42ecd,0x33a9d6f5bbb8f71eedcc0a55cc0679ad70b0ef7f,0x1bfdd6b019ecc0679812e97ff9f16b807dd6716b5aef7,0x4d6b4421a27fad6b5fdd6b4bfdcf8f5f93a,0x1e8eee71fde7def73b990ef7bdd82c3760af78b,0xa4f61bfddebf5d3d773b0f2f397bddebdef779e,0xddebdf0dd6bc2bbe1c37b956b5a5d11111857761,0x96eb25c9db75ad6b5ad77bdee77bc9734497,0xc3fbfdd127fcfa16ed35bb4dc677daad,0x1aaabd5eaa9faaefdfbf7efdfbf7a2b5b555ac37,0xd56d35bba895555b4755555a5bd5554,0x182274d6d519d5555ef54d6d375bedc7ed,0x13bed7d7d56d5eaa9faa111111111111,0x44445ad6990c9201f79277efdfbd55549277,0x3dfbf7aaaaefdfbf7924efdfbf7ffffce739aaa,0xd555555557fffffffffffffffffe739,0x39ce739ce739bdef7aaaaaaaaaa5294afff,0x1f5294a5294a5294affffaaaaaaaaaaaaf,0x3fffffffffffffce739555555555524,0x19ffd7f5f249249249ffff24924,0xc924ffffffffffff739ceaaaaaaaaa,0x1aaaaaffff7df7dfbdef7aaaaaaffffaaa,0x1aaaaaaaaaffffffffffffffbdef7aaa,0x35555466dda6b7396e3d33bed6d5673557,0x357aaa7ea8cf5fa6eb54dc6a6e99df6954a,0x1aabd553f55dfbd6d5135ad44adaaaefdfbf7,0x1efde88d6e82b625eb56badaa]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_25 : List (List Nat) := maskRows q41W [1,3,2,0,5,4,65] [71743,71839,17549087,71999,13978555,10101947,72127,4990,4475,1399,2807,1263,1007,2039,2551,1119,72239,16017847,16018487,836255,2470559,1241021,72383,13365295,730927,2057149,72495,22175,832927,72639,14895677,732847,14897213,834847,72767,1954831787]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_25 : LevelN true q41T 7 q41d7_25 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0xd2868694a52b97aa57abe953aea3f8f1beda,0x34daaaaaa7df7df5294ae739caaaaaaaaaa,0x54a52aaaaaaaa94a52b9ce7397aaaa5294a,0x15294aaaaa7cdf7df7df7f4ccf5f7f75f7f3b9,0xbfafbdafbefbfbafbefd50d0d66b39ce586ff9,0x73f3aea3f8f1bedaa6e6aaa490a304ad6c,0x812e9235b5582a012e93bf7aaac15188c115c4,0x193762e497c0d5c6ad6ba5d45c5c918c,0x6753a9d463003ac924801d5595667401d7a93a8e,0x1a8ec78dd5d754c35d55088944a22224230ca,0x344ec60764925bbf7b36a9b554355555422d,0x16898882b73392109a41d1dd056e456a85422a,0x3bbbbbbbbbbba23a4dddddddd2174d4a,0xeec2c2c615fcf280d001a067210925acc2c3c79e,0x3c01a1d75024e704bcc03bf80d001a0034006830b0c900684ea7524,0x4b24f9e5924212f7e62713cb39d6fbdfed7,0x1a2d50d0ed375a2dc62dddaaad11aaddd,0x1bed515adaa7fbbfded555456d369b45aaaa,0x3bac37aa0f74372d6e6d536493ffafebe4,0x64924924ffff924924924ffff,0x7fffffffdce7391111ce7391da623ffea,0xfeffffeeeeeeee88ffb5bf5bb55feff7,0x2ff7b5369b555541ee86e2ad6bbb91b54ddd,0x96f556b589625b6db6ce76d6b5acfd896b59f,0x1d60c96d7c0c43ef88e724ceea95fe426739024e07e339,0xe48420a9439cf88ff649d7675d4dc78f5bbad,0x39cf67667b3b3b249c9c79e789ef7f64923c479e,0x40fcf4f75d3cf0480fd39e7008c7b8f00b2e3cf3cf1091e924,0xc98903f724926249f89fec92f7c4d80fe3ace75b97,0x1ba5ae224dace739ec25f39cf399cb5b5524,0x192499ce73249249201fd926739cb9ce,0x2e4444ce739924924ce739ce739739ce4,0x5d62589665b6e739cdad6b59fb3facacbb9ce739,0x207e2cf01fa7ac07f1fdd7f39ce6cf3d67f4058eb2bf9ce739,0x739cd9eb3efeb2f77fbbfded554da6d690bbbd84,0x1bd5555dc8bd5adcdaa68e472a5295cec1f1,0x1fd54eba9b8f1eb775bbb9508fabd4a5708a,0x755baadddd9c92492493fb3f84e49c,0xbb96e5f897e5ae23aae5f49c535aaaaa529f,0xf77fbda9b4daaaaa0f743d0fb6f54e5adcdaa,0xb6aa31906743d325d491929248c94565591,0xf4c97433a8e48ec78dc9d748c9274e48b03e921c,0x316b8b5ad6b5c38b916b]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_26 : List (List Nat) := maskRows q41W [3,2,0,1,4,5,23,8,85,117] [582719,583743,89207,54397,584767,26735,585791,77943,8399,70775,62583,71799,100471,24123,12859,671,667,7711,586783,9955387,161947,23829565,9956414,587839,162975,5875743,588863,145281086,5895199,23855,10543,21807,12591,399,7439,589887]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_26 : LevelN true q41T 7 q41d7_26 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x2df6f94a67e23ea1154eba9b8f1eb775a4d,0xe9084211b96e4542aecec1f1fdd9d75371e3d,0x5bbaddddececdce74143eeee889b75bd9d9bbb9,0x39cee84f49bbb9cee85ddd3dd210815bfedf,0x223e39c8ceba9b8f1eb775a52ee9ee908c0d,0x3bb8af26fee73bbbbbaf3c1777145ddc56eb064,0x217740ff6eb54a68e723e23fd9275d9d75371e3d,0x5bbadddecececececececececec528141028205040a08cc47b3b1ad,0x1ececececbe1be144bb0dcb725fb56b5aeebc375aecb,0x372ad6975a222d7452d55e9faa116b4b7aa,0xd17feb69faa6b5ad61bd6d55040959cd5e9f,0xd514b4dd6e9097ad7e80ffd550414aa7ea8a5d,0xbed6e9097aa33333c41ad6b36b739294cdb9,0x1cb5a66b5b5a66793cb26c9e231188c45cee7e7e6b,0x56886432221e13668b5a71e7b8beba86e7334,0xffc5ad6b5aee773b9dcd6b5ad6bb9dcd16b,0x50c8645ad6890f09b345ad16b5ac064e1c2032516b,0x28b5ad6b5a2d6b5a22d6b5a22d73a9d5eff7,0x3f744322273127c373b0cff889249ff3a,0x1febfe492492493fffe4924924,0x193fffffffffffdce7391111ce7391c4f,0x267feb5b5bf9ffffff3364d93c46219364f1188c4131188,0xffffffffffa7fffffffffdcee6b5ad6b,0x15dc0649dcc064a2d6b5a2d6b580c9c384064a2d68b5ad6b,0x2b45ad6b445ad6b445ad111688d6deed6afa,0x7a4bdfbf7c045a2d1116679c9e56b6b727f9f,0x3921193ca9588c40998e73ed6fceba9b8f1eb54a,0x16e4f39213118878e3d0d6b789ef79111116b4,0x517d74b0939cf273916b5ad6b45a244897bc,0x6f2f8927e27c8888985cec31391104c4cd4a,0x2a52b846ffb675d4dc78f5b9cb43099abfd46a,0x3b9519a95c2738d686138939ce2725f93c9c,0x7f9ce3b9862725f84e711137bef70c3a3a3d,0x1d3c421ad6b3446eeb4f74ccf777bef7ddd,0x13ada33dddc46909bbba8b5a3775bbbdfbf7,0x3bacb47b5a7ba9ab5af511bbaddddd3d3,0x4f7bf7da33add3345ad1bbad64d930c3333d3,0xe90988c45ccee7859984b084b0ad6b5ad68b5ad697,0x2773b9dcd6b5ad6b45ad0c86444445ad16b,0x2b5a2d688b5ad688888888888b4444444,0xa5af7b1e1c27870e1c288e444b5ed7b5ed7444,0xa190c8888888883a27edf69999a9ad54,0x3d75371e3d6ffb4a5]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_27 : List (List Nat) := maskRows q41W [1,0,3,2,4,5,74,103,73,7,33,8] [1143,2363455,2367551,328766,107567,275511,2371647,64535,22914071,1893478455,49339,655519,415,41147,2207,28831,2379839,687,585003039,735263,68649517,49275,39268907,655455,75739663,351,94991,41247,61727,90399,783,2383935,41083,2143,28767,623]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_27 : LevelN true q41T 7 q41d7_27 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x777fd4a30c30cccbba226666d6c827a2d,0x54a6b7fdb3aea6e3c7adce5a67ba13d269084,0x12102613204c263a63ed6fb7396ceba9a78f1e33d,0x1656ffb4ccc86652fe9ffffe726665dd3d,0x4f4ccccccac4a5ddf33f0f390f4d9820033d65,0x9bcf31c562b7715b8ad333333294ac777ff3933,0x265dd1d1d33336b6429474c5b9cb7dadf,0x675d4dc78f5aa534cd9364f1188210988c4028ac462167eb,0x57feb5ad6b2deeb5b339111116b5c4445c,0xc4bffa2216e72227ff7ee66d6b5a52b5a5,0x2444efdd4a57a95fffffffe186640c9fffea,0x15739fffffffea5295cebae061861acc8be703,0x49ce7fce4e7fffa95ffffeaff5294a0dce,0x8686150327fff90fffd5fe43dddd664fff,0x1fe739cfffffffe73939cebae33738d0c89c,0x79ce3321e0e7c3983ffff9cfffff27ff24,0x3c66e71a18546646ffb7c47d422a9d75371e3,0x3bba52e9e90817777bef70c329430c30cb5b44,0x242103aa0dcb5b9bbadffffff5294ae75d703,0x10c30d66c92ffd4ae715fffce06c17fffffce4,0x793aeb91d2d2f13fe72739ff39ce72d7d,0x1dddd0f1eeee87a186af5294a3333ffffff,0x218619430c3ff0d901861878c329030ca18650ca533,0x94d923ffffffffff5294a52b9ce739d73a0c3,0x43286186187fe1b21901b162186191820c3286186c5165,0x10d650c30ca5ffe727270ce1c3ffffffff,0xa94a529418619430dc1bbfc3c2c80c30d886b296c4,0x1b0619430d0a1a1430c3e7fff1539384f3543,0x30fffd5eaff50789506e7068142a064ff9c9c,0x1ba4bcbfffa7a282a8a88576177ff138a9c,0x19c9797c4abc2f914a52291103706e529c88e,0x36bdec5c384a1e1c21b9ce72391c8b722391c8e,0xa392d7b5ed7b5d11103214344444444ddf,0xb5bea6b553aea6e3c7adff699b13dddd333,0x132974f4fd5ffffffbbbbba08077777ff9c,0x99c387fffcffffffe739ce739ce739d73a,0x5997b4a52bbb5dffcfc18260980ce1c3fffff,0x7fff9ce271199410114a57321dffba1ee3dc7a5a,0x768ba5294ba56eb7775bad72dcbdd]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_28 : List (List Nat) := maskRows q41W [2,1,0,3,5,4,22,7,9] [298559,299055,134815,299615,56895,3947,57143,56887,471,56891,475,115759,4815,2913839,57391,3791,300095,26237,19581,300607,41567,301119,116287,69743,63583,301631,42103,46175,113375,117023,116767,73456175,302143,35506223,2901039,44703]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_28 : LevelN true q41T 7 q41d7_28 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x7fffd4addddf11f508aa75d4dc78f5bbad,0xffff864ffff5294a924924924ffff,0x1ffebffaffffffff5294a5294a5294a924,0x6491ce7391db8f1ed136b4bbaed5ad7ae4,0x1ddddd0ca5a2507bdf7b861861ee861a06b5ac3,0x288ddd6977432944cc7fd5eafffffffff,0x7fe75d4dc78f5bbadf213d59cabffd5ffea,0x1ffe73ff8080fc3fdfdf22b2acab2acab2ac864,0xbdf839ce13cf9fcfc48203ffe17b4867feafffd,0x3bba4ce4fd5fe4cf3211c8792e4992108664f,0x7ffc9ce1081861129085ffff27386cc30cca64,0x4fffffffffffffffb781f0bc63c28608119008143d,0x3a18642ee9480814a5dd0c3294a42108452bff9c,0x79cd0c3d26e914a52b9ce73430f49ba45294a,0x54a5294a52b9ce739ce73743d040dbba1e87a08183,0x43dddde739cffebfafe739ce739ce739cfff,0x3fce738ccd9994c15c1fffffffffffffff39c,0xf39ce70acfb7b410394b8590562c5996e4b958b1294bda5,0x58820742950bda5295895890cf073f8f3dcff0411819e0,0x97031c10e1fbdfffd73affea7530050412ec0e760,0xa60628c58fffff1e7b8479e3666ccca643ffff,0x1ffffebffaffffffffe3dc7b8f71ee3dc78105020b,0x1799820c78af3178acc106b2010714b85905665625041cc4b6258a5,0x94a03750a54290a51331f6b7db9cb675d4d2e3,0x38f197595bfed33ffffff2968e8cccf1086b,0xad66887dfbb3694da64333329448253294a5,0x388855ad659315dfbe29a52b4a4294a5294a51d1,0x13d3fff6fb7fffd4d53675d4dc78f5bfedd,0x768945defdf774b8842ad6b2a23775a1865dd,0x1294a2662dce5bed6fceba9b8f1eb54a6a95c,0x122941e204c4fdbedca94ae17f2d6abe73aeba,0x964dc78f5bfed5654a0cb09399cce2d7ce4,0x19ccf3bf7d6ef1a52e739e14b44a0f39defdf43,0x7281ad6b0d11bbadce72194a186262642979c,0x25f6fb7060534ad571b3ae750bd76f385dc78f7a,0x3ffd14b09399cce717ce49ccf3bf7d6ef1bc,0x97252977bef70c38485dd2f6c2ad6b2c8ddd,0x2d2ee94a5702c8706083c3eddeeb76eedb6dbba41d,0x11ec26ee93484dddd9ac94adda1111b5ad6,0x1b5ad6924aaaaaa1111111111111111,0x9374920210925555492555549249fc,0x19f27ffce4eba64a47008c92c08425e230c8f4,0x6464a5af2464ad764ad7d36e5b9ec0a3a3d8391,0xe6753adddc7b8f75e7bcf9ce1ff3fe1f5d4,0x9b9ccd3b0d0cccde780709b333ec301c20385980e101c2cfb260,0x1860a1cc070999f9f3e7fc37399a0534333c4b33,0x4fb19f66f7defbacd9eed00710eab769cb5b9bbad,0x7b3b3741438287ddecec]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_29 : List (List Nat) := maskRows q41W [1,2,0,4,9,3,5,6,8] [41055,13399,34399,3275351,6331,3270771,36667,20283,11551,10527,75567,27439,4407,24159,34975,24223,11423,10399,75439,27311,4279,45151,302703,60991,61559,68191,21635181,303215,21055,26238,19582,107103,41591,21647469,303727,63095]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_29 : LevelN true q41T 7 q41d7_29 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x3ffff9c94fff2addddfcffb327fffe9b3d,0x39ce72c1bcf19774fffffff3ffffffffff9,0x39ce75e799ee8211d0425b9ce739ce7257b5ed3d3f,0x1cffffffe73956eeeee8212ffdddd0425ba4dd,0x25ddc7bbba5d29774013709cffffeb13ce7313cf,0x7f9db89e769377743d0f71e87bbbbbbe433c5f17,0xffff39e4fc5ffff17ffc5f17025e04bf17c5d1317c5f17c5f17c5f17,0x1c5f17c5f1720213e62f8bf398be2fce62f8be2f8bff9098be2e4c5fff17,0x1c5c097812fc5f1744c5f17262f8be2f8be2f8be2e423cf3c7ce625ec5f17f,0x17bdee71e4793d7fe8f3cf3cf3c42045ee70f9fc,0xf3ff85e739dbc7884e739c27317c5f9c44e739ced,0x12108f3d1e8615ec5f170240f3cf3cf3cf3dd4e8840939e,0x2e01e0f4339e4e7398bff3ff803c3ae9024e7049e7884,0x407800f0210285c5c84c5de7807800f001e003c084089010a012f025e110884b084b080f1,0x10261dbda421097ecbf600f101e25ed2f6f6f680e301e38be2e5280f101e24200f1,0x56b4222c8420214401e203c4d40a7f9fea2294add5295c,0x704e62639cc5887ce310d8bcf60c13133013019fe0f,0xe0c1899fd4fc0085410b60c1818b9cc58b1620a7f060c1ce4e4,0x1c482c9c18189993073f9f8098016531c1ce39cc58b162f3cb,0x58e0c042199313f89ffc4e253129e9fe842047124c4e0,0xe033ff2942211c4e279ce312139c44211e798b19d4,0x3d438640a52850a15c15c142c5e090ce7939fc,0x1ffe057382850a14078316214290285205c4850a1428217088442e1,0x10b8407180e301e203958b172dcc484212dd96ec290a401ba429484,0x9110290282174357fabffd5b9513e8e8fd5fc,0x1e7ffeeff39ce07dfb86d0984da184c4cc5bfedf,0xb5bffed9d75371e3d6e72d33ffffff018c03182613,0x213204c278bfffc5c593cce1c3fff2793fc06300c6,0x426130bdfb856850ad0984f777bef7ddd3ada3fffd,0xfeffffeea2d68ddd6eabfd4ae155aadff,0x1dddd3d6eeb5b9cb7193481427bb9ce85dddd,0x98e89ffb7dbfffffedf6ffb7777675d4,0x1dc78f5aa53711bbba7361fffefeffffee0,0x1dddd8bc135ced4dd4dd33a3a332193104,0x48433018c0318261345ad006377ee0319a1309b42613210841ec1ec,0x4813290a4c41098b8213c5c85280c6018c1309c5ae62bbf7c504dad,0x84c8130430d0984cd5fea2ab72a52b84e71ad0c27a4a,0x76bb3777bef7dd2eeee23484dddd45ad35ad,0x777410cb4813336b42613099010c6ee72142e84c27a0864841,0x13d16a94d6ffb675d4dc78f5b9cb54ae114ad,0x1d56ef7defbbaaadaec52b54a5708add5739c,0xf1bbad]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_30 : List (List Nat) := maskRows q41W [1,0,2,5,3,4,9,7,79] [35951,11471,117311,50287,8278575,117359,10447,304223,135899,304703,75423,27355,305215,21648955,21642299,27295,27291,29295,305727,46175,50813,140925,86223,86735,54071,28983,13599,151615,6447,4919,3895,415,65752119,65711647,65702967,306207]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_30 : LevelN true q41T 7 q41d7_30 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0xe73ff9ceeea8cf3921eeee9e4cd993bf7dd,0x3bba4c469085ddd5af5badd6b75bba3a26a,0x72a57b7dbc2b7f2d57ab2a54eba9bb8f1e3dd,0x2cadff6eea9443ddddff219e821a3dce54a33,0x16642a959565ade179cdd6b7774ffd4a2954a,0x1dddd0437ff9ddddd26e977777bf7ddd0987a4,0x1204f56bd6b75bbbbdf7beee92b6bb0bbbb88d,0x484dddd45ad1bbaddddddefbdf495b5d85d,0xeee23484dddddd01da8b5a672266239c8ceba,0x3371e3d6eeb4cf390a7bbba66cfb37771ee3a,0x3b5d840b88ddd72dcbdd01dbbbbbbadddddddd,0x909ba426ee93484dd0ba4ddd05047ba7a7ad,0x266d6e72d9d750f59719e3c7a6dc9e72d3333,0x1ecec67d9d815ad79eeba0a420501e0172172173bba142e821c,0xeee7aebacf66b5bbd75ba4d26ee73a177407805d,0x7771e3daecda684f5addd6b96b76eee84f74264,0x21427ba13dddd0bba17771ee3dd269349a13ddd,0x3ba1742e80c6d018da031b40636eeee85d0a421084dd205,0x2420526e9029010a10282170ba4d357fa8aadcaa764,0x7b14ae1273903efdc36850adde7343098998b54a,0x1684dadf2fb675d4dc78f7ace7a210a501e04018c03182613,0x1dddd0984f777bef7ddd24d9d85dddedd01e24dd,0x1dd8b5cd6b777410e3717c5f49b8be2ead5452a2b17,0x38bee2f8beeeeeeeeeecd9bbbbbbbba7eaf,0x3bffffbbbb26eeeee84774bbbba03ab406300c6d,0x1efbbdf40636e87a1108eeeeb07bbba5defdf7bee80eb,0x2031b77bf7ddd64f42211ddffffce4079194fffff39,0xe7203cbae8f4d9eaf757fffecc1557fffe72f3c53,0xffffe739cce3d35ced4dd4ffff66c0ffff,0xe726cca7ffff9ce73a1b3d0af3c65dd3ffff,0x59b01bbfffadf11f1ce4675d4dc78f774a5d,0xe9ee90817777410eee990c99fffff29ffb33,0x1327fb327fff9fbcf00f2329ffff9ffc79ee00f2,0x3d746cdce343227ff80f201e4cc07900f26643c1393000f2ff,0xfff9e24a7ffff0f1319b9c686153fd9b0190c8d,0x7bef766cf74a5dd294b541d6ed396b73775a4,0x484607fffffe739cb25d747a6cf57babffce592,0x994ffd9b05ffffff9ce73b8a0f714f3c78add3f,0x1fce7158ac51ffffb3c57fffffc7a7275d1c74,0x6d2f13fde90e5fe3256bb256bffffe739cc,0x649249249ffffffffffffffffff9,0x1ce739ce739ce73248e739c8e924]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_31 : List (List Nat) := maskRows q41W [1,0,2,3,25,5,55,4,20] [53791,42881167,3318543,127,95,34511,4431,6351,7887,10447,4175,34367,105535,24879,58159,306751,307263,6207,6199,4639,3647,3615,7743,20031,23103,36927,10303,307775,24639,24623,57903]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_31 : LevelN true q41T 7 q41d7_31 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0xffffe739ce9b3d01eaf3c65dd3ffffffffff,0x7ffffffffff39ce739ce739ce75e799ee821ed,0x1043fa57b5ed32ee9ffffffffffe739ce725d,0x4bd6f5bbbba02337410feffeee8220dd043fbbba0aab582,0x3a5ddd628bdd5ee974a5c53cf18579e3fffff,0x3fffff9ce739ce73af06f7f95ed7b5e799b1625,0xbdaf7fffe739c8579e3d367a5dd3fffffff,0x1fffffffffffffce739ce739ce739d799bc5,0x2f6bdba088741116e9cd87ffffffffff9ce739,0xe5e7a723dbbaed76e822277feeee1dd0445bbb6,0xb036da5ddd62b4dd4dd2e94b0f933fff1e,0x3c9c77379bc4cf3f3fffcffcf399cf3b4974,0x32f2fffffe9e9ccf333911135daeff97,0x793c9cfe6627271dcdce73ce733ce673944,0x6d7bdb70e977775c88e739d6bdaf6bdaee44,0x5c88885dd239168e44444722391111c8e,0x534f15ba7ffffffffff9ce739cee8223dddd,0xee3dd65d2bdaf7fe2b74f4fffffffffff39,0x739ce77740126eb2eee8224dd2bcf6ffeb3d67a5d,0x1d0423bac410f6eb10443bba088f7741126eee3ddd00485ddd,0x774ba52e9774bbbbbbbbdf77581b8ad2ee8212,0x7758821fdd62088b777774ba52b2ee2b774ccd97c3,0x1fc519b3650f21e59714cacd9b2e29e78f15ba7bbecc3f,0x10f390f14cb8a79e0b8add2ee299759b366ced666ca19878a,0x39fffd661e86f3dda1ee943ce43ffce7fc3fff,0x43c8790f21e43c879210330d83fcf86cc3024e1e00fb43,0xb06197fffd99b3360cf0194d833fffffffffff,0xfff8127c18199598225640226297031c1ffffdaf3c6ccd9980f5,0x407abcf180f52990ffffffffffffc07afffff6bccde,0xbcf3cf15eed782403d5e79980fa2b3044ec804505280f579880f57b14678a,0x5ef0f390f7007bfe5ddc014f01ffffbc03d7fc2e0,0x70050b8303362c4b818e00a6783c07af85c017005c0cf017031,0xe0ffff0258604b0d99b3329853fffffffffffff,0x3e159b30a50a14a56608a59008a8ba78add3fffffffdf,0x1ddcee774115eeeeee95ed7bff1453045865c5022ddf,0x10f390f4acc012065d652bcf31ff33fffffdff665,0x1045c5286f3c1857bdef0f21bc15ecebc1bd9c86f6bd9,0x397b3af050af687ba1fef8790ca5dceee8024ddd,0x594379edce739dceee9ee2bc9bfb9ddddd79e,0xf6e7390fb42e43dce73bb8a33c57b30fc3ce4379ed,0x1d2ee959b2b366cb819b373b5ed799b2eb367b8adc56822f,0xee9e8230d67accbacd9eb3fdf67bbbbb9dceb3d,0x167bbbacbbbac8d0ba08c5ed7b407aee959b3284375985,0xb362cca07db740ff1598232dd6608ccba0847480894ac411395882292e822b,0xe941171775985d63bbbbbbbba50469ba08d4a1411b6eb1,0x8237d6565d65d65d65d65ddddd65d65d6501ef8a2628b8add,0x210c531c505c56e94ba084b480898ac4114158822a2ee942eb1dd,0x7774bba5]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_32 : List (List Nat) := maskRows q41W [2,1,0,3,5,4,20,11,7,66] [491335711,21262367,23694367,617535,695,9775,7727,799,116255,197695,197693,618557,619567,620575,272671,621663,7403,113847,471,475,31838315,9551,5944367,7503,52349,39037,83039,126047,622655,58487,92255,101499,304223,235695,187787311,235567]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_32 : LevelN true q41T 7 q41d7_32 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x715a7bfa1fee73bba03dcaf3dbbb8add294ba5d,0xeee9771478a30a5297cbe52970600f25c86504719d,0x16650473a5652eeb20a08d0a5dd79e7b75ed3dc57b1df,0x3b9ceeeeee95e7b58eb162c706eeee8235ddd79e,0xeeefb5bedce5b3aea69e3c78cf595bfedddd,0x74cccca5cf82cb290a6667fffffe5294ac828226,0xfff918b133870fffd8fff97fffffcaf3dc,0x2f71e62c4ac4bd31e8a52b8a02319050450eff63f8304e4,0x7019c387fffffffe14bc0bc294a5715cc82822a,0xbbff7771ee3dd65c7a5ada2e94a52e95badd,0x1d6eb75cb72f7774111eee3d2e2b74ba5294ba5,0x774bbbbbba5dd2eeffffffe739c8579e3d,0x1367a5dd3f11f1ce4675d4dc78f5bbadfff,0xfb3607fffe739c8579e3d367a5dd3fffffff,0x1fffffffffffffce739ce739ce739d799bc5,0x5ed7b7411d6823bd11111111111111111111f,0xfffffffffffffffffe739ce739ce739cc,0x1924925555557fffe739cc924924,0x649ffffffd7ff5ffffffff9ce739ce739,0x39ce6492491ce7391dffff9ce738a79e3d,0x16565dc56e9ffffffffffffffffffffe739,0x739ce739ce73af32bc57b5edd01efacbbbb8f1e3dd,0x2cb5ac00477bb55a5dd76ad6bd726eeee94a5d,0xeef7defbacbdf76981b5a5dd4d5ad7a88ddd,0x2ddd2e94bfc0407fcfe7fe0e1f3ff073b49fea3,0xa88af5715c506a0d44514cfd5fe186427f864,0x252b20a089830ca4040a4286194a52ee94bbbbba18206d,0x77743df2fe2fec7fcbe5294808f39c2b1297fd8b1,0x13362c4ac4a52e1280c964141141590562c5996e42dca5280e5,0x4ac4107214a85231625297b4ac4a52b1ff057067839fc,0xf39cedc0cf017031c13873f9d75ff3aea76f1dc4,0x1e31e13ffff8c58970970b20a08a8acca562081ecc02d8a5,0x1280e34295189485294a4a33a33309a1ad6b344,0x99f7efdcd9822c694da66643329458051294a1385,0x2b5acb2628bdfbf72e28116b4a5690a65294a42b104785,0x4a52d3036b77bf7efbacba5dd4d5ad7a88ddd,0x5bbbba5d29777bf7efbacb4c0da52b55ce739c,0x3bc46eeb7755aa570a26260b30a5294bedf6e0,0x1c0dc95a56e6745ea6f5bbbba5c78f197597aff,0x1e8a5514aa8c02c52a739ce1640c3efdfb9430470d,0x4a56f0bbce6865defbdf7597beec606cd2eec,0x756b5ec8ddd6ee974a5d63bb3764dddd,0x2c58eb152989758e0ddddddddd657c166ebfa5ddd,0x3ac41106ee1c3df77beeee974a587c931672709c,0xf38ee76f02f10f842139ce1f39da4e7690141739c3,0x4f9c6667d9ce74670ce724e33738d0c2a33ec,0x6492492492492492402b324924,0xc924927087c739ce4444e3b8ee2711ce,0xb9c8e]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_33 : List (List Nat) := maskRows q41W [0,1,2,4,3,5,11,6,105,8] [497099807,624703,78367,77983,6606903,186911,625727,799,415,15675,40251,43323,30011,8503,626751,166047,132220983,627807,628855,23119,8791,69743,69839,48335,22735,20687,8407,98415,121951,122999,124015,42079,52349,39037,189551,83063]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_33 : LevelN true q41T 7 q41d7_33 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0xf39c387ce739ce70cf9c6667d86f19f39ce33,0x4d99acfb16cfb1aa5347b345422a9d75371e3dd,0x774fb029eeef3867ce738cccfb3de3ffe4f3,0xc9d73aeb8cdce343ec43e739ce33ec050470e1c,0x380c005739ce19f38cccfb3ccffe4f66e71a185,0xa10d9f602820505bdf7b861861f67606182820505d9d95a01ba83aa,0x10fb1c8bec5adcddd6f67649e02d27fce49ff3a,0xf5c8e969788c3249c9c96bce724e739c,0x1b5f75a66d535aa9d75371e3d6a94ddddd33,0x4cc145028a67d9ce438617840573ef78120e73f9fce739c,0x79d73aed276bbb5dce738c58850b3045c38614145785,0x1f2739e9e8142857057739a640add6ee2355aad,0x85d5371a9b88c46ea94142e2311880514660ae414535a1414502ab0bc,0x215ad5055715bced0bce6f3ae81676a95bc575d2bad,0x4145702b5bce6f5d737771ee3adaec205dc4375b88d,0x1dd6eb42eb96e5eea9466a5739bbba2662a,0x44553aea6e3c7addd6f0c3ec9d7521f2709c,0x1e71dcede05e718f3b42ee3c7b5d9b5a13dd72d6ed,0x7777711da1711b1738424ece4e04f9ce77efdad0bc,0xb49ce70bce76e239db88defbdc364c30ebb03add0c34,0x2b5a3775a40c3d2ef693101f1ee7389c2f38664,0x1e7ff39ce739da4edede73b7084b0f6847b7b7b7b6fd9db7ed,0x407294a8b5f6a13b509dbdbda5ed2f680ddededed276f6f6e73c,0xe79391dcde64fff98339cf6823dce72c58b1e4e4,0x1c4e02607398b1e739c33fe7e0c008f811fe0c1818b16339c,0x67cea7f303b8c780aeb060e739db830313e7f39fced,0x2c78c58b15e27128852f3983019ff9081108f39cfff,0x1e60e1f3f9cfe76f08c79c2739c4e73b4817085c211,0x423dbdae62b75bb3b2c401c652a050a9dbdac58908521484,0x4946759fff45ad37bf7d6eeb727f9ffffd,0x7d93ca9588c445ae43384fff0bdfb856850adff3,0x4fc9fec9b2788c462311bdfbed19d6fffa2d68ddd,0xb59364c30ccff7ffff1188c90f3ff9ce739640240ff,0x1ce774a529619cdfff981735ced4dd433,0x7f7ffff06008844842128ce88133345ad193efdd93,0x16e2310d33321908464d93c462311881ecec1204ca58b5c,0x1c577ef8a6e2310d210988290a4213118864d93c46231188ce4b9,0xad6d6e4ffc8464f2a5623115d9d95bdfbeee94a8b,0xad1bbad2119364c30cba5d2131188]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_34 : List (List Nat) := maskRows q41W [1,0,2,4,5,3,11,8,7] [116319,92641823,35935,11607,50271,10583,69743,63607,314943,42079,46199,86359,86871,113527,2932271,315455,8237087,315967,76087,53868079,316479,316991,53875743,67895,317503,318015,106159,137903,49327,49295,45199,118319,61607,76463,35503,62127]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_34 : LevelN true q41T 7 q41d7_34 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0xab2ac95467ffc2f0a187fe195ad297252f17c,0x12b5aa514aa510cc99ce73e67e6cd4a3321b3,0x133219b3277ee1861b27bab5b5a529084214a186a,0x1528d4a0c3327f986090430f24e18640d93686d0da4,0x861861943c477ee187bab5b430da0adb11da4c402979d9c99,0x7317c9ccf3bf7d6ef1b9e109cce73cce79db88a,0xf60759cef7efa1e516b46eeb721879ce7b481e43,0x10f219382627c2f08dcb73edc437f8de76e2393a,0x33adc78f7a52baedc44ece4ce6739399e77efadd,0x3c6e4f84ffedca95db88defbdfb5930c39d9db374a5,0x316b8ddd693b4ba5ded2623b4364fb87dc3ee110c30c3,0x4a1b26037fb861f7024ec9b26049fb7b430f77b422186c864306049ca50c3,0x21f7eec981270c3dd08845c0909c1f6f7ded72e7c93a9d4,0x19249ffd7f5ffee72239ce7222239339f,0x54af1ff19d752d8f1d9b7bb739396bdf9ffc,0x7327373952b88a535a8837b8fa95edff6c,0x3d75371e3dce4078267289bbbdf7bb9d7bd5eae5,0xeaf56180f14739ce4472239a88d9d752493a,0x7ffaffe3b8ee27127c927ff1c9c72294a,0x157e73fe23f24eb9d752d8f1d9b7bb792d71,0x6e37e27e7f2a57b7db3a9d226e3dc6a56559,0x54d6a92f7e27fc888186a56f7dee1e173aaf7,0x34bd0d6e73911cd446dee197b51ce441bdc7a,0xe73d7b5bf3aea6e3c7ad529a04811106e37e94a,0x3d37fdb3aea6e3c7adce5bce71113fffd6b4,0xa7ffffa7ff1ebf17d74bbb9c68b88b5ad6b,0x2bffffff8f4e4eba5c74b45c4ff8b884,0x1ff8bf5ad6b5aeef5ce3d0d6bfffffffff,0x14ff5ad6b0192f617916b45f5d2c24e73c9ce22d6b,0x2b5affffeef5cd6b5ad6bb9dcd16b4fffff,0xfa7fffffffad6b580c97b0bc8b5a2d6b5ad68b,0x56b5a22d6b5a739ce7ff3fff9ce739ce739c,0x3ce7ffff39ce73973b9a2d69ffcfffffff,0x3fce739ce739ce7388b5ad68b5ad7ffd7f5eb,0xad6b5ad6b5ad16b5ad3fffee773b9dcd16b,0xa7fffffffffffff85c3842a2d688b5ad697,0x2677ffff096109615ad6b5ad16b5ad3fffee77,0x4d6b5ad6b45ad3fffffd3fffd6b5ad16b4,0xa2d6b5a49eb9f1e9c9d74c647008c92c090e4,0x3fff10b2319697924636bb1b5ccfcd6b4,0x37fe3cf70faea1b9ccd3fe5cee6c4d99996f7,0x2c5995894b0de9eb4f79e79eebae9e781223cf3804639e,0x2c8048bcffe148f3cf14af14af15e79e78a5]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_35 : List (List Nat) := maskRows q41W [3,2,8,1,0,4] [409055,3967,10623,6975,39867,969695,3327,3319,2495,2487,11903,5215,13567,13631,13695,7903,12031,4543,8639,409503,6335,13759,5759,5743,8687,1020703,13823,13887,10751]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_35 : LevelN true q41T 7 q41d7_35 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x70956b642cb85905bdd6b615dd86e5445a15110a4,0xf6956b5ad1165ffffbfb09811836666c3ffff7f,0x1fe3cf7008c75d233738e180774fbff811866046008c3361fff,0x3fff1e9c9d7471d2d2f13fe1c396bcf,0x18c95aec95afe478e3d0de7bffffffdefc5ffde,0xbc1179e23dd74812739ee3c03c38f3cf3c427fffdef7,0x374444bdef74444ffffffebffafffffff,0x1fff4444c3870e14444444444444444444,0x142e12b22ec25ba21485ed4442af0956b66bbdd6b,0x288855a2c8b5a25cee773b9ad6b5dcee68b,0x15a79dff8f5f93ae977738fd73d116b5ad6b,0x1b9dcee7735ad6b5aee77345ad0c8644443,0x1c26cd16b45ad6b019387080c945ad16b5ad6b45ad6b,0xa22d6b5a49e03427c7a7275d2e3a5be2e4,0x1ff8c30b090917172d2d22c0fbc884248b,0x56b5ad6b5c618584848b5c5ae5a5a2c0fbc4,0x2b2901099411e12485b59908b5ad68b5ad60326d601928b,0x568b5ad6b5a2d6b5a22d6b5a47a1ad6f13de,0x1f02408888b5a22fae9612739efe73d6b5ad6bbe1,0xdf0dd86e5b92e45ad6b5ad16b42e16414258425856b,0x15ad6b45ad6b4290a444445ad16b5ad16b44,0x56b5ad2e7ce739ce2279fdd39ce7273aeb97,0x1738d17139ce716b93d867ce4e4ebae474,0x6d1712167272249ce738b5def0e1f39c,0x1e7389c44e7f3d7ce75d42b9dda9fe9ce738b,0x15df0e1b970f6979ce739ce739c45ad6b4bb0dcbc,0x3ce739ce739c45ad39ce7389c45ad39ce739c,0x79ce739ce724f619f17393ae99291c02324b0246,0x33911863d23252d7923256bb256bbcf799824733,0x3ffc5a43eba023c6e7334e7219bcf011e36666433,0x37b811e66047808f3324338f3deb4f9d74048024e704bf9cf,0x102400481e7880480840240048009001202130e15afb57db8425856bb92e4,0x48444290a45ad69da888b5ad6b5afb79ce739c,0x166664f33fe72739d75c3660921c6e011871e016487c,0x6fce739c66493d867ce4e4ebae474b4bc4,0x19c9c96bc939ce72d721084870f9ce739c,0x3ce139dbdbdbdb8b9098bf3ff9ceba9dae776fbc03c3f9c,0xf39da421084e739ce739ce73b7b7b7b71721317e739c,0x79ce7393b7b7b7b71721317e739ce739ce739ce739c,0x1e739ce739cedededed0493dbffffce739ce739ce333,0xb332990fffffffff9ffffffffffce739c,0xf39ce739ce739ce739ce739c2b3eded04945edc384257,0x49db72f690124f6f694125222d6b5f6af0e15afb56b59164,0x1ed445916b4ed5a2d689737aeb5a279dfe3d7,0xf17d74bbb9c7c5ce222d6b5ad727b0cf8f4,0x793ae971d2d17390af48b8922d6b5ad77,0x6f0e1ad688f3c8889ef3deb5f5d749215ce,0xb239ffc5ad6b5ad6b]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_36 : List (List Nat) := maskRows q41W [1,0,3,2,4,5,7,6,8] [319007,63759,111439,111951,112463,112975,86351,86863,118831,119351,39599,152639,8196155,39471,153151,34927,153663,119871,19190331,11857951,24175,66930231,43672631,7774871,7768215,49823,49821,95391,95389,154175,154687,70303]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_36 : LevelN true q41T 7 q41d7_36 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x6ec372ad6b5f1ebf2f86f8516b45ad68938f3dc,0x97095908b5a716be2d6b5ad7ce716b4e3dc7b9c,0x2be71116b5ad2ec372df0df0ddebf6ad6b5ad68b,0x2b42e12b20af3dda8888b5a76bcf615ad6b5ad16b,0x56b45ad6b45ad116b5ad2f86f7bdd84125dee504997,0x211bf6dd6b095ee03330def709610961b5aec8b84af7b5ae12,0xdef870970848bdb84258424b5e1c38406b5f0e1be109610904b0e1,0x1c385918425870def84245645d84b7294a42f6970e129408461,0x252958b166562c4b84ac4a5bb20257c387b59012ed45ad90c8,0x590042990122e1c250932024c8643202412c3859012ed095c23db72f6b0824d,0x1eded2824ec387b56beded0192043024032406484b0f6f6e1edededededed08f6e1,0x1c3dbdbdbdb7204ae56109170e1092d612ededed019212edc387b42412,0x1eded090482211c38424121111b5ad6b5ad6924aaaa,0x6a8444444444444444706e924008524aa,0x6aa4900214aaaa92411111111111111,0x1111111c1ba490022492d6b5aaaaa4900224,0x36b5ad5555249249555554eb3ace79d9,0x1ce076076b9ced76075acec181d81c03d7039ce760c0e,0x5d8303b0e1760760ce7ccfc73919d752d8f1d9b7,0x6ed879ccbe4ce5aec79ccc8ee6739e7132a,0x395672d6a25896c19ce73665b6bad675b6d8739,0x1ce7208f7595975cf00f579c043b06ee1ce73976739ce739,0xe739cb9e79dba093f5975cf39e1bdc7d6bf6e72d,0x33aea6eb2e3dc78f739ba658b144dce73944dd,0xeeb2f7defbddceabd5f5886bd5b147391dae44,0xa391351cd446c35294a93cfccd5c8a11,0x1549d73aea5b1e3b36f76daf741b8df55c44d,0x1f5fad4a5354d9d4eb50344dc7b8d4a4e2d4a,0xe54a6b549c462c539c49c8888e729524e4,0x18c64e491d39275d48d6b1e26077138e4d,0x7bef7c21a6173aaf574b86b5eb9ce0d111c8d4,0x51ac43628e0d1c888974c08d46a2226a244,0xcd8dc71a8be916897ba26a6044d5a2ef74,0xa60445a22226e0404a088888983aeba45a2ef7,0x5111ad44c00945111698249c8f493ae7524,0x2e49249249c79ee48e739c8889d7f5ee,0x2e7391111c924924924927527524,0x649249249249249271ee3dc771dc,0x29c4739ce4444739ce474e4eb9d4924e4,0xc924924e739c739ce4444febaf771dc4,0x1e271c924927527524924924924,0x192492492492739ce739ce739ce739c,0x79ce738e739c8e1b8dd2ffd7f5830604535aaf,0x383ae93ff71e3d6a94dc0898111106f71febaf,0x16e72d4ffeb9d7e0d65c7831e3d6e72de260e739c,0x789ce2738889173a5f524744924924,0x1924290a491ce73911130202504e62785739ce,0x53aebf07f4e4]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_37 : List (List Nat) := maskRows q41W [1,2,0,3,6,4,67] [17595,10559,10551,7359,7351,11551,12735,12731,35391,35519,79935,80063,12962095,80191,80319,16634671,80447,80575,29727,29885,80701,23535,6127,38207,2935,2679,9951,9887,80831,38335,1119,18470959]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_37 : LevelN true q41T 7 q41d7_37 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x192492493a93a924924924924,0x192492492429085739ce4444739ce44,0x510128239ce723a72492492492490b89,0x1293f13e491ce7391111ce73ba4e74e4924,0x191724924924924924924924,0x30b89291ce7391111ce7391111ce7391d24,0x64927939f271dc7749cea724923924,0x324e10bce3b8ee2711c9249249c270bc,0xbb8ee27124924e4924748924924,0x3249248e739c8888e739c8e924924,0xb9ce739ce739ce723a49245c924924,0x192492492148522222222245ce97d4,0xc8c648924924922c12949231231239ce,0x2e4444c08094538bc4f16e04a6e739ce4fe97d75ee4,0x64924ea4ea49249249249248b,0x324924924922d6b5b96e739c8888b4,0x1739ce4444739ce474e4e49248b924f,0xafd8c888b70254739ce773ae91c93924924,0x67b1fe49c771dceba44e3923d24c4c924,0x66264924c493f13f8b247391312e04aae739ce44,0x288e49c924924924fc59fc2724e3b8e,0x789c477138e492042131323924930000d64a4,0x414f82ba73911c91e924924924c493f13e0a1a4,0x2e72239ce7222239249c924924924,0x1f050dfc2724e3b8ee2711dc4e39249800ccc9c,0x193132492c095a5c12bc93049824b5e60c1260,0x7039d7bdaf1e926264926240ccc924989278026,0x3fc92ce7592f74b5e492724924f004dcf,0x3271dcb72fc4909cb5e4924924008524,0x6404ad2492496b5ad6b5ad6b5ad7b4924,0x6492498098097bdef7bdef24920044924,0x60257924924924924924924c04c04,0x6d6b5af7bded6b5af7bded6b5af6924924,0x645c92492489244444444444444,0x1492492492496c04c04b5ad6b5ad68f4,0x1e4c482589313ce724c4b812cb9c88e493072493a,0x70739c91dc63cc1da096b060c0c58b19249219cf,0x4cfe492ce7592f7486725cced747918c,0xa462b62c58b1c288c52248888e7205918b144,0xb9c1539ce738c58e1444479e7625d8306004b56c160860,0x7060c1830625ce73162e7398b1c3818e0759d6c003d407ab812ce0,0x176004b4ec0ec0ec0ec1625b05b1360858096582db0db0e0c48216,0x380808ff0025bc017031c1842e2408739cec2142e1c21412e0504bb851e4,0x1c09825e5e5f0025ec183fafe911130e004beec0ec0e4,0x7044e497bcf5b1fe49c638412ebb0b9d87022314,0x2c512e8c58a600a889870e16209770e1c3870b9c8c5c8e,0x2c518daf6bb16255958b9c88888924e02589c9c,0x31c90013724c4f138e4]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_38 : List (List Nat) := maskRows q41W [0,1,6,2,4,3] [2407931,5460923,19263,15039,40511,2398815,1023199,411119,40573,40637,19455,19423,19519,19487,40687,986295,8366327,40767,40831,5459127,13671159,40895,40959,41007,6207,6175,5695,5663,7727,4479,8575,7807,409071,14847]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_38 : LevelN true q41T 7 q41d7_38 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x64c0b913022260444c18302738e722260444,0x144c124918c6318c91d12462b91118b14,0xe073911c9249392490c0ccc39c9cf3f3,0x267249673ac97ba5afce224489749797,0xb162983d8faf9c89130a026044c2ec2ee73892fc,0x67f5d7f39c7730f139cc1c444ba31e7130a24,0x2c62315a222316288e773939c9c92718f1dc,0x788974e738985118f39ce222261c3870e1c385ce,0x52e8c518b98b9112d7b5cac56573911118b144,0x192491724924924924924924,0x32490c864739ce4444739ce4444739ce4,0x5d24922e4924924924924924,0x6492490a4291ce7391111ce7391111ce,0x2e723a2e492492492490b89293f13e4,0x191ce7391111ce7391388e492491724,0x192492492492492492485c4948e,0x2e7391111ce7391111ce7391d2493924,0xc8e49249249e4e7c9c771dc4e27085,0x3ce3b8ee2711c92492492724923a4,0x5249249249249249c270bc771dc4,0x788e739c8888e739c8e92491724924,0xc924924924924924739ce290a44,0xa2239ce739ce723911130202615a2ef744444,0x51300250444445a604c09811224c174f4f444,0x67f53e3d246324923192462c7d7ec64,0x5ce4462e04c4e739cee222392724924924,0xfb1fe31e49c771dc4e23b89c72260e911300251,0x7020263bdd113026045a22608b8974f4f4444,0x288504c28b4489125e5f124f0bfc4444c2e761,0xc4e44489c92fc9e009b9fce71dcc313939c,0xa7130a2139c4447223ad7bdb061c3830e1c385ce,0x17222391c888b72391c8e4b5ed7b5ed7444,0x29809808888888889e88891225ef7bcbc,0x6fffffffffff870e1c2888985cec289c4444,0x1444f4f444444444444ffffbdef7bdef7,0x14444ffffffffffffc3870e14444444444,0x189c92fc9ffffffc7730f1389cfe227397,0x6fcffffe61e61e27111389c4e5f97ffffe61,0xf30f13888889fcf44444444ffffbdef74,0x1444ffffffff44444444444444f4f44,0xa222225ef7bffffe1c3870a239113fffef7,0x6f74444ffffffff44449797bdee677f4,0xa7f3127c373b0cff877b9def7bf39304e43,0x339e9fc2f39ce3b9dbcff42f0a585e730164,0xc339e89e50a52b9ce2b2013227ff1e78a5294a5,0x70970a15d84a8b4472392e96bdae885444285,0x852a17fd2e974f4c098130260445a22026348b,0xde7a75d7ff16178bc20995cb739693a5f5d4fff,0x1444]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_39 : List (List Nat) := maskRows q41W [0,1,3,2,6,4,7,5] [15679,27711,31295,4959,13117,9789,47423,53567,20767,54591,31519,14695991,77119,17983,34367,4086327,5727,77375,25151,22847,4104503,5215,164143,78127,42815,31775,56159,56415,43103,43359,42238631,78511,62458539,78767,18033579,62845863]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_39 : LevelN true q41T 7 q41d7_39 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x1bde2e5eff7bffffdcee77bfffff0f13cc2e,0xb8e5ef3fef77bf0608b980ce1c3ffffff,0x1ff0a142850ae705e050a84273e609cc1c87387c,0x3ffffffffc773b781789ced0bced2170bb0ad176,0x1bdec885214854c25c288b4442a220544444,0x28b444444444444bdef7bdef7bdef74444,0x132190f09e14444c3870e14444444444924,0x191724924924924924924924,0x324290a4b5ad64444b5ad644444444444,0xad1224e4bcbe249e17c8888985cec3e9cf4,0x148939ce2725e73c9cfe738ee61f4e7939c,0x28888888888888b44444444bdef7bdef7,0x37bdee88885c384b870e1c288e444290a44444,0x511139c9d4eaf79797e739c44e7f3d10ae,0x2ec29fe88888897bdee5c384bcc387888e444,0x14444e739c44e22225ef7bf2f7e22227085,0x1e222271389ce739ce7312099b88974c098302260,0xa24bcbff5fd60c11126073b0c4e4449797,0x1bdee677f33f8890dcec32fc8773bdcef7,0x133bde753a024004818b18670285f44f0ae705f0bcf,0x1c4e242852139ce275ce05e6279c4c3870a61761c28b4,0x51c8e4b5ed7210a14a4440a8888179cba739c,0x3ce2604497bcfebafe49cc184133bb039d82224,0x7060449797e739ce72e77bf99ff24e1e104d0e,0x4dce397bc33bdf9ce4ea74c589090e1f39c,0x78142850bcffe057382f850be42710133738889c44,0x3ce61c2ec2e4475af7b14814a881530e1c288b44,0x2897421102a0544444444e93a444444444,0x14444bdef7bdef7bdef74444c189c04c18706144,0x5130e1c38511111111111249245c924,0x19249249249249249217125239ce,0x17222239ce7222239ce7239173a5f512757,0x6f2f2e89892a27852f95cec29ffc4444444,0x2888b444444444444bdef7bdef7bdef744,0x2885c25c25c49488889870e1c288e44444442e1,0x12e101936c25b14a5081414694a04170e1c25297097094a5761,0x56eb61c36c3842b202b219184088e1c3870970e1285c3870e16405,0xe1761c2eb61c362b0852e1c21708106c3870e1c2170e10b870e1,0x1c3da110885c2ec385d6c386c5610a5c3842e1022987085c3870e1,0xe1c21208847fdada3ffff6b68d1339f52bc72d,0x2d6d0ceba8fe3c6fb54a69d56739abd3f5593,0x277aace7ccfeb28b5a3fdfbbedaa69d56739,0x357a7eab2677aa5294aa553f55f9cfa9ad1,0x342dbc9d73aea1becb8dfc78df6e72d3572f54a,0x2a552a8d4a553f55e67f7e2739ce70df04d3ddf,0x3dfbbedaa6f2f5466d6b5ad6d1d1ffb5a505584,0x95168befdfbf7]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_40 : List (List Nat) := maskRows q41W [1,0,3,5,2,4,14,60,7] [157743,120415,60834878,120351,62061118,35615,21111,10063,239,7859759,328767,329279,96381,68733,54283835,45693,69245,8223291,54347835,329791,68383,66168379,158327,89183,330303,158263,89119,62239,85175,21175,20143,21679,15023,415,67415607,44155959]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_40 : LevelN true q41T 7 q41d7_40 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0xd19d35ad6941561415622d69dfbf7efffff47474b,0x1a4efdfbf7ffffffffffffff45ad3bf7efdfbf7,0x7bf7aa7ecfdaa86868b7aadaaadddd9797,0x6b68eaaaab413516f552553efd68888dad6,0x36b5ad6924aaaaaa111111111111111,0x112ee924048724aaaa924aaaa924a2826a,0x1a2d5e9faa112dea9feeff7a7dfadaa6b683d,0x3a1b96b736a9a5aabd516f749797fffff4,0x7d377751224444d76bbffbf761d6b775ad,0x1c7dfbf7ee52b5bba89fffec27ba536b5adfff,0x1abdef7446b70235b81111346e377911113a,0xe7ace7acf489b8dec68f0dee3ed6ff59cf597ba,0x1e93397b1e3d6ffb5e4444791113fffdadfd,0xe73bbfeddc435b9cb71ee23739ddddd6b785d,0x12f14d6ab7754ad09e9026dd6a9b8d4d56ab79c,0xeeeeeee9ffffffb5bfaa5739bbbbffb9,0x4bb9cb5b9e7339ce5ad29774a52eee826bdddd,0x4cd4a52b55f5f5c350a8675d4dc78f5bbad,0x7777bef7ddada0f4a1b75ba194a5ddd72d6e,0x5bbaddddd04d7a5dddddd29776e92f2eb44,0xa6a224489b9dca26bb5c9ba5c56e974a5,0x94bbba5ddd0457bbbbbbb9dc95ed7b773933,0x1ce4a7f55e39c8ceba9b8f1eb775b933366c0,0x1924924ce73992492491724ce739,0x5ce739111339ce649249339ce739ce5ce,0xb9c8ec513145d6565dce739c53cf05c56e9759597739,0xe7390480578122bcc41321774b9ce73af3ccbba03df597739,0x39ce739c95ed7b7bef7dd65efbb4c0dad6b43dd,0x2ed5ad7ae46eeb74a52eeffffb09853dddd,0xfffff1e7b817ae934f0ea6ea7fff811866046008c3361,0x3ffff73bdefb7bffff9374e2ef35ced97,0x379ffff7bdef55555f57aaffffa3a7dad,0x3ff582b05029eaaa7dadaaeba61a02317aaabd55df,0x15ac1545eaafb7c17053d7d6b7ae808c5ee04629f7fbbfddfa,0x1ada2d12a9b54d0f74372d6e6d53586ec3544,0x1abfffffff1ebf13ae8ee77d4bdd3fee773,0xdf6f7ff64b0dd92bdde3bbd73fffffffffdff,0x5e7b5e7b5eeba4d7b5ee3dbc79e79edd]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_41 : List (List Nat) := maskRows q41W [0,3,1,4,2,5,18,40,7] [55455,330815,8216637,55607,62623,331327,49795133,62775,85335,21711,15055,54991,471,331935,332447,11423,10399,407,138351,332863,11856975,68734,45694,10599,158831,70255,15207,50799,20844603,21144635,266083899,15840827,266893371,335423,335935,336447]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_41 : LevelN true q41T 7 q41d7_41 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x3a7361ffffffffffee0dddd8bc135ced,0x14dd4ddce7d4af1ff19d75371e3d6eeb739,0x4cd9f61effee777395288173c6b777777bef7,0x3bba4adaec2eb75a1909bbbbbae5addaddd,0xe80ed6cd87a7ffffffffff35735ced4dd,0xa6e0dddddd5294afcfe787e3e3b275ceba,0xcdc78f5bbadddd3cab817ff8a6b55bbbbaa,0xab7bef7ddddada0f436eb430f7b49bae5adcd,0xeeb7777776ec3b744dddd444d5eead7ab,0x15a26ad17ab5dee898101362d3ac08b4444444,0x53750018a25ee88b44c0888d6a2d13534018a60,0x144bdd13530226eebb6d7bd913777568bd,0xa6eea2d135113512493703d3d7f824d,0x19239c89375c09b5ce739c8888e4924fc0b,0x1f93639ce7222249830724d91ce448e4,0x31c92f2fa4e27ef911113511224444d,0x5dae4d97bcf26fa24449ae76ea6939c4,0x289a88896bdedb874bbbbae44739ceb5ed7,0x36bdaee447222217748e45a3911111c88e,0x1444472392f75a35ab45a35ab4458dc6e97,0x16a9aa79113affeb2f75d7499dc78de6a235e44,0x1791111137aeba4bdd13511118511ad44614,0x517a4ce77775addd26e914ade739bbbbad,0x5bbbba03b777bf726b5bbbbbbbdfbe9375ad44,0x7bf7efdf414b902ad60b3f035ad6a60c0809b1adc181306a77,0x3dd87035b83035bd55260c080941ad4c085efdd68b44,0x3dfbdeed6ad113bf745a222dadefdfbf75a22c15460,0x5111117816b4445e0404a3870356b6ad6c2baaa3,0x68cef544336022d1754ff77fbd18161aaa3a33,0x26666677aaba22cd6b437c137777fbf77db54da,0xd1d1999d522d68ff7eefb6a9b47546677a,0xd088840420224217b0bd8482355248108b810,0x3604dfdeddfbd9b54daa08097b3b0a232496efdecd,0xd534420222242125555673e67e2d68ceba,0x31fc78df6a94dce72677aa5294af3f33572ed,0x1116ceba86fb2e37f1e37db9cb6a844444445e,0x17805a45672a9d752d8f1d9b54daa]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_42 : List (List Nat) := maskRows q41W [1,3,2,0,5,4,7] [10214063,24895,18477359,39871,2970927,12511,84287,84415,26975,39999,39991,84535,10105391,84671,84767,84927,85055,23903,85183,85311,34783,85439,85567,85695,85823,85935,40123,24078623,86079,30239,40255,9055,32137903,86207]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_42 : LevelN true q41T 7 q41d7_42 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x649ce4915d73a9d4e7248a529489d74e4,0x5e8314a54157faa1f5d7525b1e3b36f76c3,0x323d2403e524b5e1cb5e49ce47a73a8e4,0x192739222738e41bdc5a8a5291aaff54d,0x1ebae926e3c7af225c078226a23c88889a809c24,0x3184138c8f48f2e48e9c924e72444614eba,0x28d6b0b5c9870ef7dee985ceb5aaf574b861b9ce,0x203c51c888bd5e80f14700f145a2391ad461404e0d44f,0x1fff9fffe307d59caa75d4b63c766deedff,0x36bdd06e37fffff4fff6fb5159566753a4,0xa6e3dc7ffbdf7be12b9d57bd39cbdd5b8a8b4,0xa391a88db5830dc547224920c18a5294a,0xaa7272491ce73911115fea9cebaea4763,0x38dcd446b924914a52a4924924914a,0x152a4e491ce73911114a5294a5294a52a4,0x3249239ce723bfffd4a52a4924924,0x193fffffffffffffffffd4a5294a5294a,0x152a492491ce7391d248b92461809c64,0xeea230a2e2e4ce56e04e4e7274beba8b88e41,0x11111111e45672a9d752d8f1d9b54d9caa1,0x1111b5ad6e739c924aaaaaa111111111,0x11111111e739c93924aaaa924e4aaa,0x6a493907391fce7e73aeba925b1e3b36f7,0x5a7272496bce4b5c6f716e72dfce7e73a,0xf5d24dc78f79ce26a739ce73889bdf7bb9d57,0x1abb9dbaeed47206b586eed45a239a88d4edff,0x7ffc7c7fd59caa75d4b63c766deedb5ee837,0x237fffff6fb559566753a44dc7b8fff7bef7,0x2e755eaee706b586e2a2d11c8d446eeb8a8e,0x23066739cc02412444fce7e0120ebaea4763c6e,0x5bce37397208895a2d168944775862b3954,0xf5d4b63c766d536ab685ad157faa75d47f1e3,0x2fb7fda7557a7ea8ef55fffed116ab3954,0x1eba8fe3c6fb6a9bff55ffff24924924,0x64927ffffff5ffd7fffffffc9271dc,0x1771389249248e739c8ea0531b5a0a63414c35ad,0x5bce739dfbf7ef40a62814c294a5572b9dfbf7eea5295c,0x3ce738099bbf7efdd4a5294a52bbf7efddfa0ea9fb3f6,0x8d0d6909726e92f7aadaaa9797ad1111,0x8888b0caa5672a9d752d8f1d9b54daa1111,0x1b5ad6b5ad6924aaaaaa111111111111,0x1111126e924048d24aaaa924aaaa924,0x266391c99990fb0123998e7233aea6e3c7addd,0x2d67d8ff77fbd3efd6d17b3b0b4d6d396b736a9a4,0x6b6aaf544212f410e22244892f2f892785f,0x488815111130bb0b902fffff8f8ffffab39,0xaa75d4dc78f5bbad664]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_43 : List (List Nat) := maskRows q41W [1,0,2,3,5,4,7] [40367,24159,86335,17247,2043227,86463,2058015,86591,14090783,17695,12639,86719,86847,11487,2080815,2080927,86975,40495,40607,17375,87103,87231,17124015,31136303,87487,87599,87727,87871,87999,10933295,88127,40767,40895,32451639,70299575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_43 : LevelN true q41T 7 q41d7_43 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x1924ffebfaf924924924ffff924,0x6492493fffffffffffdce7391111ce,0xb9c8edefbdd9968945dd0cad6b4a1b8ab5acae,0xa3775a5dd294bba5219998282305046cccfb0739,0x11fce7ce4e8faea6e3c7addd699b3ecdefbdd93,0x1c45767656e86d686e5adcddd6ee909bbdfbb5ad,0x16e3efdfbf7d08687da149ab5b5b24830647a4,0x192223d3acf59cf4f7599d4724763c6e4eba4,0xbc9d39375f7df3d7f49a6fbfbdbb87777743ed,0x85d0dfdd7c54a133508aa75d4dc78f5bbad3,0x999b3ecdd7dfc6cc21ba187ba66661ebefe13ed3,0xbfbaf9999becbafeb2eb2eebefeb2eb2bfa02c7595f,0xbe6f9bfaf86f9be6fbefbe1e821ad0c1209f682483c209a1fd,0x1d7c3d0f5fdd7dfdd7e9f7c20cbddfeeff77eab683,0x6a8bd9d856d535cb5b9b54d2109711111111,0xb0c5672a9d752d8f1d9b54daa33152855fea,0x33aea6e3c7addd69998287050e6cccfb0cd9f66eef7,0x3bdc30c84aecaec204f7430c9da0927b4813d26b775ae,0x15adc136e934076b62724bf27939fce71dcc3c4,0xf39ce2709ce738889bbbba7b8af26feeee0,0x1dedddddd0fb42e87bbbbfffe53f1f1ffff,0x2ace553aea6e3c7addd6b3604927fcebfaff,0x1924924924ffff924924924ff,0xfffffffffff1dc771388e739c8ed65d65ff,0x7ff77775975977407beb2effff87ba1e28f1478ad,0x1d3ffffffffffffffff0f43ddddd2eee0,0xef72f7d2b2f7dd0c3a6051485dd69774ad6b8ab,0x2b595c8ddd68652865620928a5dd1112b45a2d1,0x9445862b3954eba96c78ecdaa6d51d0d35ad,0x343f9cfc3ebaeaf23f8f1bedff6d1d555e9f,0x35477aabdeec372ad688f3c88889c79ee224,0x25c2564716be2d6b5ad6b5a2d68beaf7979744,0xe24a8850a5215cec288888889ff5fff46df,0x168b46bfd59caa75d47f1e37db54daa924f,0xff5fd7c924924927fffc924924,0x324ffffffffffff739ce4444739ce474,0xb0c2c7a122d716b8e968b88579e2490ae,0xb9908b5a2d6b580c9739e45ad16b7396b45ad6b4,0x28e5ad6e1112b45a2d12888890803422b3954,0x1eba96c78ecdaa6d51c18d6b60ab39543eba,0x1ea4b63c766ffb61c924b54395516b8b,0xf51d124924442a14888854727fffcf,0x1f6b460b559caa75d4b63c766d537feab39f,0x99f8e5ad6c19d752d8f1d9aa5366739c99c,0x6a84cc739fcb5ad2fceba9b8f1eb54a6e485,0xe7390240464f39c4623119c97b3b0b249336efdecdaa,0xb66739023d324aa8485ce6178be1642e77bf7,0xeb778d29739c94a5]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_44 : List (List Nat) := maskRows q41W [0,2,5,1,3,4,7] [32553647,41023,41151,5855919,5856047,5903279,88511,88607,88759,25023,25015,30367,88895,89023,89151,41247,89279,89407,41439,41567,89567,89695,89823,89951,90079,90203,90335,90463,90591,90719,41695,41823]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_44 : LevelN true q41T 7 q41d7_44 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0x19d9d93399ce42e77bf7d6ef1b92012021739cb279,0x1ce2311885294a8af33f535a305b275ceba876,0x5971db1e3b373969ab92a88413132294a528aa,0x79ce708a6b7cbed9d75371e3d6e72d50613507c,0x3c09861352951508a528bd9d85924e4e40858139f7,0x1b77ef66d5379272a55114a528aa2a8309a884,0x19d93b14ae739c24e7207dfb86d0a15a1f38130c26a,0x954552a302148552a739ce1640c3efdfb94304e8d,0x1295bce73850f9c286511111111115c5672a,0x675d4b63c766d5362ea84446d6b5ad6b5a4,0x192aaaaa844444444444444458ee924,0x5724aaaa9245caaaa92411111111,0x1111111111111111162462491724b5ad6,0x1aaaa9245cb5ad6aaaa924924aaaa,0x1aa5c190559caa2faeba92d8f1d9ab5b61c,0x270e1c924b4b45c5ae2d66721b046c14,0x15ad7013a9daccd6b5acc8648b5ae02523b599ad6b,0x2b8b5c05776b02bb5ad6b8b8b8b8b5ad6b5aeccb6,0xed986cc6db62396b72d6b5eb2b9dbbbae5ad6e,0x2cab5ad6b5b1dd2396b5b8129ad6b5b81392d6b72d6b,0x56e5adcb5fffff8f8ffab3954eba96c78ecd,0xad6d5af39f33f1ce4675d4b63c766ad6d879,0x1cc5ae2d626639cfe73ec64e97d4dc78f5ab,0x15b7395b1ce72b5aec4b31b32db739ce5cb5b96b,0x15af59597739ce5cb5adc09516b5af39ce5cb5b96b,0x2b5ad79ce739ce739cb96e5c35294afdf3e4,0x2a150c9d73aea5b1e3b356b6ad63a26a5295c,0xb157abd6a9d75371e3d6ad6d5aea9f7dfeeff765,0x2fdaaaa991debbd77a64556eb0dc125def541ee86e,0x2b5b9b54d7fbbfddf7ed5debbd555507ba1b8ab,0x2b5ddc8daa6ee96e0932f7aaaa7f5f7dfd65eeff7,0xbf6aaaef5deb4225dd05a011bd55ef557722f56b,0x1736a9aff77fbbefdabbd77aaa0f743d0fb6f54e,0x2b5b9b54dbdea9f7dfeeff77d9595f7df7f5f2be0a35f,0x17fbd5770f74372d6e6befb5870eeef7defbba10a,0x3b5d85defbdc320437775cb5b9bbad64f77bef7d,0xeef6eed6d07a1f7dee187bda0a3775cb5b9bbadd,0x76d7bdb5975977775c88e739d6bdaf6bdaee4,0x28e44442ee91c8b47222223911c8888e4,0xb91f7dfeeff77df7f590fbf85f7ebbf7a0f74372d6e,0x16befb5918591bbbbbbacbdf7beeed6d0435901f7d,0xf76432377425bbae45ead6e6eeb77bef7dddda,0xed061f7defa1f6b2375cb5b9bbadd0f75f7df7df,0x2cacbddfeefbecafb2b2befbefebe1befe2987145ef55ddcb,0x56e6befb4221108e1dddefbdd9436161a61a61dd0c361ed,0x4126f6b0eef7ddeee5adcddd6ef72eb2b2f7d2eb2b2b1,0x5943a605141469777b9774bdfbb8ab5acae46eeb43,0x252865620938a5dd]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_45 : List (List Nat) := maskRows q41W [7,1,0,3,5,2] [45439,45503,45567,45631,45695,20991,45759]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_45 : LevelN true q41T 7 q41d7_45 := levelStep_fast (nl := 324) (nx := q41x6) (hExpand q41h7 11 10 2048 1024 [0xbefbfddfeefbefe91fd7dfc2fbf8a61c516bbf7a72d6e,0x5afbed60d8326164d97777bef76564d9593a61a61dddd6161,0x1dd0fbf70dcb5b9bbaddefbdf7594b44a2ee865,0xf7efdca1b8ab5acae46eeb4bba529776f7d65d,0x70ad957dd7df0b2e165473af7abd5eaec209d9cedd700c9,0x14722207ba1f701928b44eed446a0131445f75f7dd,0xb9d57abdeee707ba1f72a2d13bf76a23775c5,0x51c897beeeeaf57dd7df5cebdeaf57041fa5dd,0x827702648e723b5c889dfba6a776a2357dd7df75ce,0x6af57bdc3dd0c3ded473bba2776a235ce44]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7 := (((((q41d7_0 ++ q41d7_1) ++ (q41d7_2 ++ (q41d7_3 ++ q41d7_4))) ++ ((q41d7_5 ++ (q41d7_6 ++ q41d7_7)) ++ (q41d7_8 ++ (q41d7_9 ++ q41d7_10)))) ++ (((q41d7_11 ++ (q41d7_12 ++ q41d7_13)) ++ (q41d7_14 ++ (q41d7_15 ++ q41d7_16))) ++ ((q41d7_17 ++ (q41d7_18 ++ q41d7_19)) ++ (q41d7_20 ++ (q41d7_21 ++ q41d7_22))))) ++ ((((q41d7_23 ++ q41d7_24) ++ (q41d7_25 ++ (q41d7_26 ++ q41d7_27))) ++ ((q41d7_28 ++ (q41d7_29 ++ q41d7_30)) ++ (q41d7_31 ++ (q41d7_32 ++ q41d7_33)))) ++ (((q41d7_34 ++ (q41d7_35 ++ q41d7_36)) ++ (q41d7_37 ++ (q41d7_38 ++ q41d7_39))) ++ ((q41d7_40 ++ (q41d7_41 ++ q41d7_42)) ++ (q41d7_43 ++ (q41d7_44 ++ q41d7_45))))))
theorem q41l7 : LevelN true q41T 7 q41d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append q41l7_0 q41l7_1) (LevelN_append q41l7_2 (LevelN_append q41l7_3 q41l7_4))) (LevelN_append (LevelN_append q41l7_5 (LevelN_append q41l7_6 q41l7_7)) (LevelN_append q41l7_8 (LevelN_append q41l7_9 q41l7_10)))) (LevelN_append (LevelN_append (LevelN_append q41l7_11 (LevelN_append q41l7_12 q41l7_13)) (LevelN_append q41l7_14 (LevelN_append q41l7_15 q41l7_16))) (LevelN_append (LevelN_append q41l7_17 (LevelN_append q41l7_18 q41l7_19)) (LevelN_append q41l7_20 (LevelN_append q41l7_21 q41l7_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append q41l7_23 q41l7_24) (LevelN_append q41l7_25 (LevelN_append q41l7_26 q41l7_27))) (LevelN_append (LevelN_append q41l7_28 (LevelN_append q41l7_29 q41l7_30)) (LevelN_append q41l7_31 (LevelN_append q41l7_32 q41l7_33)))) (LevelN_append (LevelN_append (LevelN_append q41l7_34 (LevelN_append q41l7_35 q41l7_36)) (LevelN_append q41l7_37 (LevelN_append q41l7_38 q41l7_39))) (LevelN_append (LevelN_append q41l7_40 (LevelN_append q41l7_41 q41l7_42)) (LevelN_append q41l7_43 (LevelN_append q41l7_44 q41l7_45))))))
def q41x7 := toC16 q41d7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41n7 : 1557 = q41d7.length := by
  simp only [q41d7,List.length_append,q41d7_0,q41d7_1,q41d7_2,q41d7_3,q41d7_4,q41d7_5,q41d7_6,q41d7_7,q41d7_8,q41d7_9,q41d7_10,q41d7_11,q41d7_12,q41d7_13,q41d7_14,q41d7_15,q41d7_16,q41d7_17,q41d7_18,q41d7_19,q41d7_20,q41d7_21,q41d7_22,q41d7_23,q41d7_24,q41d7_25,q41d7_26,q41d7_27,q41d7_28,q41d7_29,q41d7_30,q41d7_31,q41d7_32,q41d7_33,q41d7_34,q41d7_35,q41d7_36,q41d7_37,q41d7_38,q41d7_39,q41d7_40,q41d7_41,q41d7_42,q41d7_43,q41d7_44,q41d7_45,wireMaskSize,wireBankSize] <;> rfl
def q41h8 : Array Nat := #[2762815,3100737,11161667,3231813,13127751,5914703,872529,6117458,1529939,677972,7100501,8869974,13195351,5521503,122505315,5331044,122706021,12605542,2250855,4276335,8274039,122439803,1396861,12998782,2119807,532735,268799,4532799,80463,4604503,739931,2644572,14899805,938591,1979007,1319679,400383,1057919,4670599,3949711,2047135,13503,1912063,134227327,1783199,9328033,9199010,3497379,12406183,10440107,2512301,3759534,810415,7486911,4009471,599679,122236607,1715967,141183,4997007,122308503,5132187,122376095,2701247,1257471]
def q41d8_0 : List (List Nat) := maskRows q41W [5,4,2,0,1,3,24,31] [7279,2935,86591,255,223,191,159,86847,9343,9311,9279,9247,87103]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_0 : LevelN true q41T 8 q41d8_0 := levelStep_fast (nl := 1557) (nx := q41x7) (decHints q41P 807 [12890154130814578915,18307255506326201136,2729214505039028224,3463234240059216702,1022936188479083262,4478231824511840736,13092495820667949795,13596898446256855861,2537565492977322812,18307185139263615631,3534819804865750528,16069747325913730382,11885196450654795825,3836824140394728243,806300675413761827,16293472725403951410,3543827003046829569,16400403530647598579,4201589201880342273,16413072103644793630,16360138267947032353,16141180412979523762,12915802425853599921,5998072681894981942,3509160836246950709,5842452195019133490,17299524497540796693,1022902168594723257,16547615799216497925,1034876898243399856,14653111260589415248,6287551807469018293,17343960415304944391,3832907237388422052,3616587361412988271,77114793819837714,2407439691550494799,17664537595936735056,12835288627773375864,3680253630604879088,3700610573304833269,14644787560521670128,1090776215425321779,71512441950248505,2176699681497549285,3594468485692076513,10389311067864838414,4129531697615990835,4980403064690045107,12899684904867852851,4477106559158981408,16149364983219877363,135973180423659697,16390039336021021151,9592087428187091121,3712639679328100835,1022936188479106609,3919648125188180961,12746891399310696723,17783427060631755621,12930088195746854548,3919042423080300854,6994708356003475504,11457607248404894175,1036415816212482846,10732330847184096873,10416984409096450278,17519195564505346592,10815065879754491165,3631114513289360902,3509160836246616207,7052356873428210226,2402140374671887124,10057928515666350224,16091892613831352799,17308325256156297057,3113055229167395719,2175712660781883871,12817245630689698679,68332394783202]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_1 : List (List Nat) := maskRows q41W [1,3,0,4,5,2,24] [16111,5999,5951,5935,6519,6455,4063,4031,3999,43711,7007,6943,1791,1787]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_1 : LevelN true q41T 8 q41d8_1 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xf77771eeeea27144f7bbbbf455bb9d03feeee05040ee,0x3dc0a2d7dddd945b3bbbb28b6f71eeeeeeeeeee,0x3dcfbbbb81dd9ddc49249249249,0x2496db00000cccc6db6dbcccccce,0x5f4bdddcf892496db6db6dbeee,0x1ee3dddd44e689f77775152a2afdddded03feeee0516eeee,0x7b28b7f77765170ee3ddddddddddddc0eece,0x1ee24924924900000ccccccccccee,0xb95cbdc4b95ca4b86ad5c77736d23,0xa47eb17b6d8f3e3cf9f737dcdf3e,0x2f9f33a3a2585425b3e9f4ece36c2a3,0x10a8dfbefbee6f78dbf5b7eb6f6dbccf7d,0x1f779cdf10a92b94ba2e2e8b93f5faf6f3a8b9f1e,0x345d3a8baf7bc0ecec345d8d1773e9a07e68bc1ca07fefb40ff28bcd17a,0x1ccf681fc9a2f79c0e49dddc0e249000006dbc,0x399999ddddc7bbba89d513feeeea2a74563bbb9d16be,0xf773a2dddddd945f3bbbb28bef71eeeeeeeeee,0x3ddcfbb3bb892492492496dbcc,0xe636df001c41401c8680340c00780a2fd268bfe75180,0x1e3d4607a8c173e7d9d868c19a308682151852e8c31a30e71d042,0xd0427946228c4e3b1e777771eeeea2774503bbba8aa5159ee,0xf73a2d9dddce8b7f77702821f777028be7760f71e,0xf777777777773eeeee07767771249,0x4924924924b6d80000666636db,0x5b7999999d9c7b3b39f3ececeecce,0x7b33bb07bb04dce8d94628bb080c92728c59,0x9cc27049c17658e4801273328c66518dccc8c,0xae462b03037963798de4ade4b9980c,0x1a08792728c76666624c4992728bfe24eeeea31fc7a8c875191,0x3cf9f0381d9d868c91a326682251942e8ca901a08668c59c,0x1741128223a086005043ca32d465f18181d8f301410e4d198ceeee,0x3c7bbb968ccf7774519aeeee965e97b9d19beeee,0x148939277028ce7765043eeeeeeeeeeeeeeeeee,0x7b892492492492496db00000cc,0xe636db6de666667675043eeceee249,0x39998db7999999ddddc7bbba89e5141eeee,0xd155a2b5dddce8b6f7773a2e1dddd39f777028bef71e,0x3dddddddddddcfbbbb8049249249,0x2496db000006db111111111111111,0x888888888f519de3d467ba8cff3e7d39f4e668d01,0x34684a74688ba3466666d34dce739ce739f771e451a4,0x3ddaa293ddaa2c5dcd2ddce8b9f702d7f7028c0776518fee,0x728cef77713c791c8e7cf81c0ececee3a,0x4e897469496c8080e1cd23486db00000,0x7333333bbbba8d351a7eeeeeeeeeeeeeeeee,0xf777777771eeeeeeeeeeeeeeeeaecc8aecc8,0x5b6c000033331b6c000033331b6db,0x5bcccccc]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_2 : List (List Nat) := maskRows q41W [24,0,3,4,2,5,1] [1727,1919,2175,3519,3903,2367,3135,1407,1663,1247,991,2047,2943,2687]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_2 : LevelN true q41T 8 q41d8_2 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x4924d1a8a353c4f13c4f13c4f13c4f1,0x13ddc4924924924924d7544575443684a,0x5b90a0900022824e228d57951abc69494e82400141232baa5754c6060,0xbb1e60282449a3599ddc8ee55ee8a2b9c8a35bdcc3ee,0xf3a2e9dc0a02ddc0a303dd94643bb28cf723bbbb91c8e,0x2f819c84141421f736da185468051ae00000,0x419999988ea35e8e2841ee6db00000cccc,0x7bb91dcb450bba23b9ffb9d175ee05011ee05182ee,0x1ca323dd9467f91ddc8eee7c0ce4210f33bba5,0x65e97bbb92feeeeeeeee97a5eeeeeeeeee,0xf77777751b0eeeeeeeeee7ddddc0eecee,0x792b495a6c2a36c000033331b6c2a300000c,0xe6636db6de6666636dba362db6db,0xf7736db037636db4bf9be6f9b965e,0x656f9be6f9be6d1a469b0a8db00000c,0x36598db60000196598db6db780002ccc,0x39412bb33b339e73ceccecce1ccecc11c,0x7311a469d946cac76490024e651b3ccccca355998ec,0x363920049cccccccc60606f1bc6f1bc,0x733333333324e777770f0f770f7751b4ee,0xf77777777773eeeee077677504beeeeee,0x7bbbbbbbbbbbb87bbbb87c6bc69ba36adb,0x100000cccc6db00000cccc6db6dbcc,0x73330d04d249552628ae9d51b627f6b13aa2ec4d027,0x1a04e4de8c1937a3244f9a8d068928472391ad504fa09fad1,0x127474682851b7249a09f413f5a69494e82780019335aca09fa,0x3a346e3908ed125a52530c800064cd6b0d0522495,0xd14326209ffc9d517726812d02526829d184275464c90ba343a,0x92508d6a829d053d68e892746829d053d6a829e890a09,0x1249345128a5124fe8b1921528dc924d02da05a49341568c29,0x249a31546509253a34468d29249686861510d0151d055,0x103050557651b2746d6c268db924964924d1ba24854,0x2949415282a8014156cd6ac0a8150000a89560544a0a8152cb01415682ad1bb01,0x59a378db6d965b6db6db6c9649,0x49268a2d14b249a2bd4590927da0564920a30c49365195,0x2493ba346592496db6db606ec6d9,0x12492492480000596596000005803849,0x26f45309d51652530809dd1782673264d187139462c91,0x113e28dee1272cc939946cf33b3c51aaecec3a3651ba,0x249270e78d6bc3b1d9992412404e6650568c,0xaaae4515fccfda3ccdd179cc9ce79268c40e6518ccc11,0x3d9d8abcbd81ea37d95d53332cc9399d9d9ad6ac,0x13a3ab2ccc0f6663b1d99924124181e8ee0f651bf,0x63233bbb338eb4731d9639200490f66665057,0x318b4519722333ffccdd17acc9ce79268c48e6518dcc,0x4472baa66659927335ad5965981ecccc]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_3 : List (List Nat) := maskRows q41W [3,5,2,1,0,12,4] [819359,3711,3695,1535,1527,4351,1919,5759,2175,3583,3967,6783,2431,3199,4479,3071,1407,2815,1663]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_3 : LevelN true q41T 8 q41d8_3 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x7332793c93945ff2799992724c993264c9932416580,0x380cccccca00b999945228a766665160a2cd99989daeccc,0x73745ef073328c7666608e651accccccccccccc,0xe59999999e35e340b28ddd80b3333016580cccc,0xe666771e47239f3e0703b3b3bbb8d1c0e,0x1251a469a1d1c16db00000ccccd23486db,0x400003333333bbbbad7a4eeeeeeeeeeeee,0xf777751c0eeeeeeeeeeeeeeeed23486db,0x100000cccc6db00000cccc6db6dbcc,0xe6667771d1d12964b12e8e1101903e47389,0xf1a381e48f2479212912089047847923bb89d234868,0x294e40004623cb243c8924daf4849249249,0x4924924d1c02492492492492748,0xe91e5470d0948a3892141611208a0b3e114717ca8e323c9292bca82c48485058f1a,0xebc50584a904af0941295e24282c5058a38fe3bbbcb8f7951c8e473e,0xbee05afee051c9ececeeef2ef2ed7776777938,0x15586db00000cccccce472108ed72108e,0x3c841451ca414228e5a1088a398a855842282da154a9,0xa221ffeee005f2f7cee43a39a842592cd121473808,0x82d7a311ac90d7777971ef2a39fc8e7cf81c0ec,0x1eceeef2ef2eeed7779385586db00000cc,0xe666210508a3a0841a3a304aa1611084505cee696,0x50d0004866919c8e4211c8ed691dc8421088,0x18542d1d287ffb90001188d6486bbb92dc7bc92fe,0x75dae7c0e076767777977925fcfbbb92cffe7,0x218fb44b2cadb07be833331a5b31b2d1474db,0x268ea326544adb9512bd3d7730303b1e73,0x790d097f3e7dc87f4063edb9512cac1efa0c,0x365980b3bbbcb8f7951d5ed76b9f3ee05afee051d6,0x3d9ddde3bc76b81d9dddde4f5e70c79db6c13,0x6601cc1ccece46228257676667722c461cc,0xa0e666af7434d3726739382388ca3ae38228c,0x2148e1c11c4231b763cccc049ceeeeef2e,0x9ef2a3b1daed73e7c0e07677779779504beeece,0x3de4f57bf9db6c1398073073330e228ece61,0x68ed091c40521c1c4505ecd669d98f3016bf324d1dbe,0xf767231188c93d9d9dc8b119a40610d34dc9,0x19ce4e08e2328ee0b799c8e24a09249451dd,0x13417c94b25897477880c81d1c283a2498558,0xebff44822411e11a4486b47449423b5477d1c8d51e0,0xd04dd1d1d505fd6b5ad51e1d6b51478974ab1e5aa0c0855e,0x15e4446bffd5e813d027bf9af7f3134186830eb4d2c967418400,0x683166b5941875c83c49451e33418494b258974790905af,0x93214794e8e1282494127449d51e63a855,0x31affd174485fc5ee890d7691479d1aea3d1aa0c31dca8,0x158446bca83192d2c967417c00a0bf9ad668e892845052,0x3a3a3ad6b510ba5a3d31afff5417e812d025a0c817ad05d05fa0bfa,0x3aa0bfa]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_4 : List (List Nat) := maskRows q41W [1,0,3,4,2,5,12] [8319,1247,1023,991,9215,2047,2559,5119,16255,16191,17919,17855,14719,14655,19327,19263,25471]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_4 : LevelN true q41T 8 q41d8_4 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x3cf892c9249405074745d0652020361c,0x25e8964fd018fb96560f7d06ecb360b0d1a528,0xd1c12493e48f242592c84b212d2089047923c9080a28e09d1,0xe92d41952c640c81f23e5afa28f56a8f5a3e964b2254b4a84b485066,0x28a05b2140b51419bc93451ecf2a3da84d2c964b25a83348485066f2d6bc92c969090,0x52c964b2592c964b25a833485066a0cd47ba439ba3dedf51f06967dd2a25,0x5b72a5a57a7a258181d8f196496db,0x16f5a2966962ffe70c7db689654b4b2b6c1efa0,0xeecb36d2c966c0c0ec7602c6e8f8b747c92c964b368,0x32b7e52bd3d30303b1d8596c924b43,0x286060763b1b6754784d1e6d101903e46cd51f3451f4,0xea8faa28fb48506507a0f51419ecda28fbf951f8b37419400a0cb66b56580,0x34196832d1f9076712709249451fa27547ec9d51fc26c,0x29625d1fd2416bc99347f8e1cd124e13a40611b,0x14d3dc99ce48e60e59998709284778a3fe8e478,0x1a40199e5e470e666af7f3ed34f779cefe4237f2bd201,0x47c845170a5d9d823ad6b4d2cd2d41a3ca83402834809e,0xa0f12730e8e894b25897480880c81a0d04e1,0x124e1249cd5ee8da69eef39dc6f71f2f290f2,0x7b32901e675204ca0d03c3880a43839e541ab359a7663,0x1cc05afcc9348149c3849ccccd6bcac38735e7,0x218f3ed34f72673938239e594818732bb35754d6b91c75a,0xa107c8f6b5ad6b5aa0d6a8434b2598550002ae6b588,0xea903e9111afff41542a8550abad6b41575a0abad474505b8e,0xc188a399111ffffe1542a8550abad6b5062830418e88,0x68f14447fffffe8f98550aa1542aeb5ad4444444b12c38,0x188490920360629044440c444444444447fff,0x1ffffff8550aa1542ad2090aa84210842114781084228e5a108d5207,0x142aa1088f3c8c8a2e890bf9ef74506b421d20a4212c9668,0x321482c0805af4232906211e7a41b921e74210855555a0dabe791,0x3228ba242fe7bdd0aaaab41b9512347aa47cf47d2f208ba2f7,0x3e7555555555555555557483965559655555,0x21b483d522aa448aaaa22aaab4842908a8de464247cf23791,0x1bde837de9095f9078f971d0558421a592ce83580141af35a,0xe5766aea9ad6b4846b5ad6b5a42aa35484c31232218bd06ba0d77,0x218bdc3141af4bcb41714af295a0c6bca555555655,0x1955aaaa4548a1aa2b48515547541af5a55555a3a418,0xc8c8862f41ae835dc317b861555568f4862468f5c88628fade835d06bb862f7,0x430aaaaaaaaaaab791a0d7221891bc8def41aef4856e8451e7,0x508a3a0842a02ab4b21a00090cf3a31084210842108,0x1444211aa427e7ffd120890479d1e744879e22838445071888,0x18889625871109212406c0c521688814210888,0x623ffffe411208f3a3ce88888ffffffd1f644822411e7,0x51e7888888888888ffffffffffb76eddba42f6db,0x5f973e2fca8e1b652c79b4b369695e9e9b60,0x160763cd79c31e7434b36d83df41bb2cdb4b02c]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_5 : List (List Nat) := maskRows q41W [1,0,3,5,2,4,12] [25407,14847,14783,31999,8447,8383,5247,5183,32127,5887,12927,9343,2943,2687,12031,5503,3839,1119]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_5 : LevelN true q41T 8 q41d8_5 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x16db7470dcadb9596db6db6db6db,0x5b72b4b395f6b5ad36966dfbefbeef7bdb8,0x5ab570db6da4691fac5edb62db696,0x2fdf7df77bdedb6db6fdf7df77eb747bda28e9b,0xa257a7a6d8181d8f1b6868a388db687a,0x5018436da1a581efa0dd966c1636db0a1c35,0xb570db6da4691fac5edb62db6e8e23,0x2db6db6db6db6d1a469b4b36fdf7d,0xfbbdef6db7efbefbbdef6db6db7efbefbb,0xfb999e3b38e78cc3e47b33cacf2cca0e741cf359a,0x17663cc05afcc934863335e70c79f69a7b9339c9465219c,0x1c11cd65927283a66623108451c542290066211999a,0x1bdd162283ad979326e8ca4328bd21accc1d211a6869690,0x1f290020141cd1946a9188a38b97c465996649c9399988,0x341da90da2f7d5941d68f622ca3ef79326f97be666597a0eb65e4c9,0x37cbdf2f175bc5d6c9365f2cb32c7796c741d65c,0x648529348732e1b2525c364a4bd073a435c83c7cb8e60ebcfa,0x1f3b4b259d073002839a119e59e5e5e5471908ccf2f2f2f2d5efe7,0x365077a0ef65e4c9be22f4869194877cb5e5e52141ce839f94860f9505eb9,0x38371f2a0d59d8378badd6f163a0ef2de5b1dc364a4,0x64a4b86de90d052ca35741cf3ca8e365f359665992724e651d7cc,0xd1dcd5efab283bd1eda0ef651f8bc9937cbd201be5206b2f41decbc9937c,0x690f5ef487f2c9365f29105965221cc9341ce839d07393488b2839e65203c451d9,0xe202966b34ecc7980b5f9926911e66662311988,0xd9a40611b4d3dc99ce4e08e23290ee636fc9f973,0x3cdb6cf916966e210e912793a44ae221561b,0x2e54b4b2b07be837659b6966d8181d8f12cdb,0x160b182ce6f8f932ad5a3ead5f97da59b,0x58181d8f1b7e4fc9b4b3855872cac1efa0,0x3bb2cdb69660b3333c678ececcc3e473cacc1,0x4519489bcb2913e08c2ac6fffdc99ce4e08e796521e1,0xe50787663cc05afcc9348a33359999995d5335415b5da,0x6914a391aa45599ad6b474750ab1bfff779cee37,0x371d6a915a1574aa8d522ca0f341e759accc696696a0f5aa0f40,0x683d8283c6b908e3ad522dd68d22e8d4061148be11018d5230cc,0x16964b3a0f000507cd507acaea99aa0afaccd6b5a8558dfffb,0x379cefa11beaf487c683ed07dcd6b283c6bb338f9611c,0x11c452311c1cf2a465941e9e5896cc748cf3016bf324d234cc,0x3999e33c6679590ab1bfff7267392398399ac,0x1cc6df87e39f36db3e45a59e797fce18fb1,0x8a1d235f2748d988b965609cc18239e5948805e9d237,0x3a748e1b6d82d7b60a472f181e3799cdf1f2,0xb2db684db6fc937a7a6d8181d8db09,0x1612db69676797ef7fb965609cc1608d9e5652211,0x2d2cdbc0599264e7949f293e41b267e41b266196486593649,0x21d649b5f6bf328d6667951c7f2a00b471f359acb32cccccccc,0x1d6b5ab283fd1eea0ff651f9cf2f2cd5209f3d212d5215f3d217b3741fd3a0fe9d9b,0x707ca90e795222c1b283fd07fb335accb2cc]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_6 : List (List Nat) := maskRows q41W [3,5,4,2,1,0,27] [43839,18047,17983,32191,19455,19391,16319,32319,22463,19519,1535,1503,1519,1919,2175]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_6 : LevelN true q41T 8 q41d8_6 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xf77775060ee8eee97a5e7dddc912724ee0523ae,0x11eceee1eeeeeeeeeeeeeeeeeeeeee8,0xc4437f6d8000066664444444444443,0xb6db6f333333bb91dddddc8e4473e,0xbe0703b3b3bb91dddddc84141421f73,0x5b68614340291d800000333333391c8ee5ee,0x57b957b9639f3e0703b3b15555691e295,0x1552b41b9c8d23d91748fae005f2f7ceee55555555,0x1555555748fd655596555550da480a91552245551,0x1555a482a2c0c0ec7980a101269216777775063ee5e,0x7ba5e979f7724e49c0e1eceee1eeeeeee,0x7bbbbbbbbbbbbbb95555ba486db00000c,0x1ccc5555555555556db6dbcccccce,0x1ee47217bb91dddcf9f0381d9d9ddc8e,0x7bbbb8a0a10843ee6db00000cccccce,0x51c8ee85ee88ee8ee8e7cf81c0ecec8,0x4c50718311114912221ffff74916d8016f348ceee,0x18889625871109212406c0c52468881888888,0x6222221fdfdfde602dc9a48f9ddddc96eee5,0x7bba3b9f7724e49def0f67770f77775248e,0xf77777777777777776b5ad361436fdf7d,0xfb9998db6143f7df7dcccc6db6dbccc,0x3999cdf3a493dce5ee72f3e7dcfb9f3e,0x2f9f372b0a1cada348d361436fdf7df737b,0x38e1ab571ddcdb48d23f58bdb6c5b,0x5bf7df7dcdef1b6db6f3df7dde76676524a,0x7b3b39f3ececeeceeceec1eec145efa,0xbb2925d8ec920049cca49999983814b0731d963920,0x41273333231723158181bc6f1bc95b,0x725ccccccccc499271277777777506aeee5e,0x3dd1ddd2f4bcfbb92724e077677777524dee,0x7bbbbbbbbbbbbbbbb57be9ba49cdb00000,0x1cccc6db00000cccc6db6dbcccccc,0x3c68d27771e47239f3e0703b3b0f771d1,0x3a258504b6404070e77771a381c8e473e,0xbe0703b3b0e8e897493c96c8080e1cc,0x1ceea4a1469fbbbbbbbbbbbbbbbbbbba8e071d1,0x3a2e92896c8080e1ceeeeeeeeeeeeeee,0x3cdb6000019998db6db799999869291,0xd1a934700f2391d4921f3a493d42041c0a105d9492ba926e7771,0x49249249249249249249249,0x24925a5253a102005081cd6b18181d8f30142064d253,0x39ddc8eee5eee8e451afe7cf81c0ececee,0x1e4777239084141421f736da1850d00a4a80,0x800006666667228d6f7723bb97bba39f3e,0x8381d9d88e2841ee6db00000cccceee,0x14723bbb10843cc]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_7 : List (List Nat) := maskRows q41W [1,0,3,2,4,5,27] [3071,1407,2815,1663,1247,991,2047,2559,2943,2687,1135,32447,1135167,12991,32575,1137087]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_7 : LevelN true q41T 8 q41d8_7 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x24a0d1e3418558d7fe890b76d1e11a47238941,0x492682912140504b6404321d1c3a249d190,0xe89d5061842aaa2292274721579791aa0e3afff57,0xdbb77f35efe63ad1423b5c8e46a92a9d1d5052d6a841d256,0x1a107a26826d04dd698501430c800064cd6b2826e8a28eef20f1,0x12682692140504b648004864a4ae7470941855,0x635ffa2f6eddfc5ee8282493a3421292c1321ae8,0x3c8d506ee5e44413aa0bf085a478a888d7ffaa0a56edd085,0x85eb417da4525946bbb541349614050c3200019335ac3a,0x745083a3ad6b5aa0a5414b5aa0a5a24a28e0a59fd148f5d243,0x147d850895ca80a1d0860502d740b414219a76524b7493ac4c9451c1,0x4d24f2d0d0c28434050c0c0ec761d5256349634db,0x240640f9525a3496ec0a0280a028a10c005086b35ab0280a0000a028b028,0x10a0280a2cb0142183a92e01b72b95b24b74195b748f9b,0xba48adbf5b606dd8dbdb6db6d850db,0x16db6db64b6596db6db6db3a,0x9d10101b0d800001659658000016009ca0d197,0x1cd6279bc9ce48e6524ccc11e11cb852ecec11,0x1398733b3b3b3c525dd6bcaca4b565870e666b5a,0x74ec766649049012728fd761e24e8e89b028,0x125b20324e13872f88c4f37939c91cc1,0x4e12746ca4b6492732cccccca0f50ab19fc,0xef273923983d9d8abcbd81ea4bd999aecece,0x1c0f525fd6b561d1d5966607b331d8eccc920920c,0x10f47707b293046467776671d68e63b2c72400,0x6487b333283c42ac67f37939c91cc1cccd6b5a,0x36596607b33333327927279999264c993264c9920,0x6cb0180ccccccb5f999490b332923e6627999bc1,0x1ccccc1cccccca4a7999999999999ad6b40,0x1b292e580b3333016580cccccccc2682d92498,0x4926594ca4ba4c249485210d22693112449,0x1262223ffffeddbb76fc2348249249249,0x4924926222222222223fffffffffeddb,0x6ddba4c76ce892492747504c8d2642431499485637,0x9b90c13a28472391ad5088a111ad124f1249,0xd088a111ad34a4a7422000a1119ad65088d1d68aaaaad2665e,0x55579683686246443170ac15ae18bdc304a92a4aa9e,0xac191a4ce43149a0856373721824aaaaad08855555,0x1555a4d2aad6559555435522a45551555a4d4a37,0x1910ad221891bc8def4222f49aee4d05c2492a4932ca65,0x92e936124a44852121b49b489a4dc49124955,0xaa8624645174485fc5ee8249249249249,0x924aaaaaaaaaaaade464247c48de46f7a1137a4df7,0x9d1d29249d1249ffc9d527036cd08a3a3a,0x3c8e413a2846b5422a8456b5c4925a5253a11400508a,0x735ac249a115422b5aa115a]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_8 : List (List Nat) := maskRows q41W [1,0,3,4,2,5,10] [14911,43967,15071,4863,4831,4799,4767,12159,12095,19647,32767,4351,1919,5759,2175]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_8 : LevelN true q41T 8 q41d8_8 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x63a283847441d68c45271888fffffb76eddbd6b5a,0x9e858824931112c4b0e221242480d818,0xd2728881260983ff9fd27336cdb3a3a88888,0xc4445b88a4e9111ffffffffff6eddbb749d6d92c9,0x924a926097422c9290a43e913b2489,0x492db6db6db6db649249249,0x924925b6fdf7df77bdedb6db6fdf7d,0x3eefd252c4924d26424fc94be845926d11268469,0x9349d89299249a4a27c91e484bd2f425212f90a11a8904508d,0x1f08a4efe549e104924924924924a5e949497d08d90,0x190a11be35af097a5e952097a5784bd28252f4af1214236846d279f059729,0x1243074492d2f249f480d877cd2f7cdd1c4,0x4965ba4f4db749ed82c7c49694d2896060,0x2ec78492d2929b0303b1d80b09a3844a5f29,0x9249a4ca49a4e049f493422c9349f093b749e9b,0x1749f4924b2d0d0e8458182845bb293f3a4ff61249,0x25a534a6060763b0924924926845801422ec,0xeb56580a1161d4a000e56dcad96cb6db6db,0x2db6db6db3ce57292e1ab57049,0xb6d2348fd62f6db13a3a25a5e4b67d,0x27d3b3b6da5ed2f6fdf7df77bdedb7eb6fd,0x16dedb7bf7df7ddfadb668e132e940ba504fd60,0x2ec7b297cae52e941ba508fd7ebdbd9a50a69431f4d08b,0x269439dd08bf7da117ba5114a277bf684587528af4f9126e74484d276,0x24d949f0c937249270e093842426d0b411e2945f8,0x51c8f14717bc504b412493c7c6b5e1a534af1e3c02d0,0x8093e5872f9acb32cc939273294666528dc1b852c,0x23e283b1b9d109a51c6ca51e649b9372709b89ec,0x2365c26cbc9937cbdf2f175bc5d6c9365f2cb32c,0x2ef2d8fc4b926847c9a521970d9292e1b2521249a0bc49,0x492a4982499653292e94892521484349,0x6847924e5f119665992724e6661249249,0x249249249b2e9565e4c9be5ef9649b2f94a4ac,0x6ca527992684849a529870e508f24860e894d3277b33,0x264911c24f665295eca09784e1cb324e65296cc,0xf127359a7663cc05005cc934a5c9249ccf2e,0x68e7f977742ac3f27f6db00000cccceeef2e,0x4f239f3ee05005ee05298ececef2eeed7773e,0x419de4f3108ee842aaa229389828552a508,0x1a0e0d1f0fbe874a06e005f2f7ce4723b5c84234890,0xa11a420a0a0a114a6508ee43a534842525ed1214a6c08,0x82802a311ac90d77951c8eeef2e3c8e7cf81c0ec,0x3d9e5ddd0ab0fc98536db00000ccccef2ee,0x1eeed73e067793cc30508a0da54a22108ee,0x610b49995110d1fffd0e941200090cd23108284529c,0xa104f734a434001219a4672391c8ed691208,0xa348421121a]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_9 : List (List Nat) := maskRows q41W [10,0,3,4,2,5,1] [3583,3519,3967,3903,6783,2431,2367,3199,3135,4479,1407,1663,1247,1023,991,2047]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_9 : LevelN true q41T 8 q41d8_9 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xf9725bcbbbbe180c7da5f2cb2b6c1efa0cccceee,0xf971ed76b9f0381d9d9ddde5dddaed73e,0x3ce94ef0381d9d897b697e679529e4b77725692b4d292f,0x32ca952ba4f494005091c094acef2a53fd49212bb5da74a752fea1220,0x7814247b2950752a1c4ad2569a525e94e9512500142470252b1d2a34a,0x29497ba122005091cd6b18181d8f30142464d2a4c2ca25,0xca6595b687ddf0c23ed12cb2b6c1efa0cb2c,0xe365a2952b64bd3d7730303b1e7368e,0x2da1a39d29d7cd8181d8ec43058d097cb2a25,0x174711b68d234d292f9512ba4f6800242c09458d14a9a953b,0xd1c4452a87a7a74a752f742480c14249d94aa5d2aab11a469a525e8,0x174aad0004858128b1a5253a124005092b35ab18181d8ec,0x6c050920ea5580f1d4763c777780c78d3f0d36db04e601,0x1cc1eea097de38f6bb5cf9f702802f702956f6778,0x3ddcf81d9dde1e6233b917be9a130fe9d8ec,0x64ce7245194a33304488a30291c3823d988ec,0x388c465996649c93d9d94abb33116230e141c,0x399884636ec799980939dd9988d235604d277,0x28b293f224c990c1f14a2d194a5870514715194a54451a46ac09,0x6957a2ca56089326433c52b14652b2cc451c54652b3cb02426ca095264d04a,0xe6b5988465926c0eca5696594ad73295b59652aacc93412a4d2b7c,0x728254993424f32825d2aeef2a3abddde5c7b5dae7cf81c0,0x3d9e5dddabdf4fc98676db04e601cc1eeef2,0x3dddaed73e7c0e077652aeecf2799e54ae295cf7952ba,0x3d4937c76bb5d4a85f3a577d412c1c0a12994aba82577778d78d3,0x84d278f0e93ff8002d0c1f1e307c6bc6984d2bcf0e95ef8002d0c,0xf8f18c2425d04b002825e6b58c0c0ec7980a0972695f61,0x11146507638704519dc80c234d09a69d8f72673,0x3245194a373047328251c452bfcc27359a7663cc,0x105005cc934b03bb91d996649ecec4588c6f30d061,0x9249524c1d51b827f6b13aa50a6d9b9b9f31,0x4e8a11c8e46b5425684aeb449d1d12754b04e89,0x684ad095d69a5253a12a005096cd6b284aeb468db7211da24b,0x52929d09700284c66b58682f9249524c13ff93a,0xd28636cd0973a2164e8a11ad5097a12fad1d124d097a12fa,0x3aa12fa252c4924d26724fc94be8de126d112684c9,0x934a389299249a49e7c91e484bd2f425212f90a13289045099,0x1f08a55fe54af104924a5e49249297a52525f4266424284cf8,0x1d6bc25e97a54825e95e12f4a094bd2bc485099b4296178642a3ea490db,0x3471399694d2896060763c2c92183f249,0x6594cb296cfa406c3b2596e95136dd2ab60,0xd8f44969792d2929b0303b1d80b0d2c3346e5d2c4,0x2dd2c5652f2d29a530303b1d84d065249269341,0x9349cc93e92684d1269479276492596868,0x1742680c14269d94ac1d2bdb09a58249249249a13400509a,0x1b35ab2c0509a0ea58c0341a09373a2530809dd2873337,0x488dc9227309c21213685a08f14ac7c2391e28e2f78,0xd24d41249c39e35af0d29a578f1e0168009]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_10 : List (List Nat) := maskRows q41W [0,5,2,1,3,4,10,32] [10111,11647,25727,18559,5759,5247,23935,10879,7551,2143,11447,26303,26175,39615,39487,4271]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_10 : LevelN true q41T 8 q41d8_10 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x70d1bdecca52b99d4b1f0e6b34ecc7980a00b99269641,0x938490c1d129a64ef66664911c2489,0x13872cc93994acb33449384e67936cc1f2,0x2e964965c442ac34be59656d83df41bb2cdbf2,0x5be7cdba546db058cf91697b694db0303,0xd8f12f6db058c16292fcbead593cdf1,0x3e4cb4a6d8181d8f3c9b70ab0d2f96595b,0x2c1efa0dd966df936db058d2f6da5ec1678cc,0x7088f8ca59470e08c2ac6fc7fffb37b9339c91,0x73073c6676652cbeca599996649cc3e0e78b3282bb,0x6cc7980a00b9926966e66b33333541eb3234aaba8,0x1a4e9bd7ed1ff5ba51179cee37b89d1d2a953ad52cec,0xeb35ad5056a0adad72391ad6b474741213acd6663,0x294d2a82b6a82b0284d8282bea090c6a967c6a0304f211c75a,0xd2d0d689cc69494e82b80142735415b541e33234b49a57511b,0xebfffeb74a26f39dc6f71cd66b5aa0af415f5ad6b5a09,0x2139ad65057d091cf14b4470709ecca5a599d4b4cf8c,0x27282b3cb12fcc74b533014017324d2d5ccf19990ab1b,0x3e3e9fecdee4ce72473073c6665992733c5999a,0x1cccf0dbf863c7c88f874b58b2c45f896595b,0x2c1398304712b29490bf0df374b5f9d2d86db03,0x394ad1b3e0bf0f129e9d2d9d3a5b4db6c14015b052db,0x5e303c6f3192c2536db25f52a16dd2aae,0x9096584b096d8181d812dbfdeff6132cb2b,0x2d827305823625594a4c584b6db03b295ab612ec,0x14a612dbc059e0364ced00d933ca5b9264d2ddcf126d0921964865,0x326c921d649a00b4017ca8e3dafcccf1498f549afc526fd5275b361349e53b5de13,0xd94a0374a2b07c5290f14a530733ca8e3e65253cd66b2952599652acc,0xe52b7ca57d9e35e35604d2c2f1652c6cf1e32c0909b335accb2c,0xe77724eeeeee8eeeeeeeeeeeeeeeeee,0x18eeeeeeeeeeeeee88886fedb00000c,0x1ccc8888888888886db6dbcccccce,0x1eeeeeeef2ef23d14b7b9f3ee05060ee052dfecec,0x7bbbbbba3bbba21fdb7991110db60,0x10001999999dde5dde5dde56bfbbc8f6a9707452dee,0x17cf81c0ececeee88d6a21bfd2e1fba5c4e971d060,0x100283066797966446974621bfcbf95ba0c01a0480,0x14941803707ca9727952e5c18fc38045b8d463fbfbfb,0xe60283049a5cd9e5d4183bbbbba2221fdfdb6c00,0x10033333bbbbbcbbbba39f3ee0509dee052e7e,0x39d9ddd1dd10fedbccccee36bc9eeee,0xf12549304932ca6525d2e824a4290869,0x2269749247b8f71e47473e7c0e076761,0x924c124925d2ea249249391f8700,0x18b71a8c7f7f7f7980a13b26975e74724e8e888,0xc4444444444447777752deeeeeeeeeeee,0x7bbbbbbbbbbbbbbbbbbbbb9bfb6c00,0x400cccc6db6dbcccccc]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_11 : List (List Nat) := maskRows q41W [0,2,1,3,5,4,32] [44095,44223,8031,7967,25535,44351,1919,1911,1915,1407,2815,1263,1007,2047,2559]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_11 : LevelN true q41T 8 q41d8_11 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xf7777752eceee3dd1dcfbbb9224e49dded2ede,0x11eceee1eeeeeeeeeeeeeeeeeeee888,0x30dfdb7efbefb9999111111111110db,0x5b6de6666677395cbdccbfb6cc43,0x6572c477736d2348fec5fdb63cf9f3,0x1e8ee7dcf9f3e7ce3ff86fedbf7df7d,0x1cdef221c438fc7e3f18db6db6f33d,0x3efbbce0724eeee0000088886dbcccccc,0x1eeeeeea5bfddd4b9fba3bb9f773eeeceeec,0x1eeeeee8eeeeeeeeeeee88886fedbc,0x733222222221b6f800e0d00682001b0fff,0x2f014bba4d2efcea393d4a63a9787473e7d9d914bc697943fd2f3,0x7ee97a652f5a5ed91f8714bde31fde7676767473e,0x2fb3b3bb3bb3bb07bb062f787fa5f1f7649,0x20049cca5f399987297261cc8fc38044988c88,0x1c88c188c17f7f6f1bc6f256f25ccc,0x39999989312649ca5df893bbbbbbbbba97d52fbeee,0xf1a5f9dd1dddd2cbd2f73a5fbdddc912724ee052fe,0xf7677777777777777777777444437f,0x5b6000019999111111111110db6db,0x5e666667776b91d1cb4bff9f3ee05016ee052f0,0x7b3b3b5daeeee88e8e7cf81c0ecec85,0x158d2aebefba1616161616155b557f5,0xa829802a800b8b8b99ddddd4b83bbbba980d302eee,0x1eeeeeeeeeeeeeeeee8eeeeeeeeeeee,0x50aa86e981b6c000033331b574c11414c154005,0xe2e2b6db6de666667474444442d306e,0xc74744744747444442aaabfffee983dc00,0xdf2f7ceee8888888888885555555555,0xaaaaaabfbfbfbcc05b934c23214ea0c4509e8,0x56984c7e3f116e813c45e978c5e3ccb111cbc188858,0xc47f50b0ab0d7eb6d40b8ba5b7a58a615c185,0x3d10b0abffaab6aa002adba616ba5c853a8,0x13111f8fc45ba049117a5e5178f0b1110b11fd5b,0x74fe14d9fd2e17ff9fffefff95cbffbffff68a816b,0x3fffed54bcdfff4be1ffe9bf27e5fa607f7fffdffefff,0x58181d8ecfffff6dda800b559e5e567ffffffff,0x7fffffffffffffffffffff602d41d4c300db6db,0x16db6dfdb6db6db6db6cb74b8a971b,0x16d9a5d4dd0a06dbf6815b6d8297a36ec6dedb,0x16dba60edb6db6db7fd6be00001659659f,0x83e0fd9fb000002c0661f2c39428713cde64e73,0x1c934bd473297ce608f6765e972767678a61b97cccce,0x39d9e56667966642c2bfbfe64904906791ee,0xf96530e3873bbbcb2987e6776642ac3f2ffff63,0x5c90024f96661f2c388c4f379939cf24d2f61cc,0x2397ccf2b33cb332ccc]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_12 : List (List Nat) := maskRows q41W [0,5,2,1,4,3,13] [3369407,820399,5727,2175,2167,3583,3967,6783,2431,3199,4479,3071,1375,1663,1631,12287,12223]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_12 : LevelN true q41T 8 q41d8_12 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xc2c6a35111f8fc44e7112697b8e40c2d310588,0x18e5ec58fd9a55d2c4442c2b55fe64955,0x8223332793c9394bbf279999264c993264c9920b2c,0x4180ccccccca5cd9994baf32808e6627999bc1cc,0x399839999994c23333333333332deb56c16530c,0x6c05999980b2c066666666777775311eeeee,0xaa4eeeeeeeeeeeeeeeeee5eeeeeeeee,0x7bb95555ba624db00000cccc555555555,0xaaaaaaab6db6de6666642211ddd1f,0x187008bc5e3108423a23a17ffffef6eddc3d7,0x1ba1610aa8fa3bb95d31355ffd56dd3145505b5c,0x150f2db0f4444444442a488888888888888,0x158885555ffffffd315bdbb7745ee1e88588888,0xc4444442aaaaaaaaaaaaaaafffffffff,0x1fdef6ef4c5afdddae472f477ffcf81c0ecec,0x3daeeeff7f9f76b5af3863ce1f3ee61f36e50fa5,0x32b0f0298bfa0f7d066666636d0d10d555c5318,0xb8895656ab2a25ee6060763c68e7df7f,0x1e7cd084210843ee6dca89656805319f41efa0,0x1cb2cc059dddae472f4707a98d73e7dc0a02ddc0,0x34c6fb3bb83dc1ee076776b5e3cfe3cfa7dcdb61e,0x2d361e0531c9827300e60e6623b3af97ececc,0x72e845ee84597ccbdf3ba33161716c76277,0x14c3fbbc9a63b39339c9c11cbe531e1c115c58c851,0x45b7f799980939dddddae472f475e98ff3,0x79f0381d9daeeebf5fbbb2fad5efe7d3ee,0x5b6eec33bb829904c139807307333311888c,0x1555c8a6423038aa2a388a144ff8f301405b324d322,0xf77672311927b3b108421084588ceeb1ed3,0xa134da24d3239c99ce4e08e2329920b799c8e888,0x562221622851c2d32588f87d10e9934022f178c58,0xc41528fa2157f4c9d57ff55b74ca156ddb5f0ba5,0x1b7a421085a13cabcaabcaba919145d1217d5ee85,0x95552aab428d51234ca64754caaf208ba2f7d2aad03b55,0x1e52aaaaaaab4292995aaaaaaaaad32c5555555,0x5555556f232123a91bc8def4292f4cb6fc88e858885,0x1a65d1f87008bc5e3221622222161560a9,0xebfa858585858585855fd32f55ffd56dd33055,0x1b76d42d74b6f51c88d72aaea998d3328fc7e2dc5b8,0xea3484211111affd1216eda348d210554a11f,0x34ccffaa6688b76e411a46b54cd57f4cd964299bd0a3a670b6e851ad0a5d2d339,0x3aa674b6afdbfebfafd0a3b7428e851d33bb7c8e84210aaa855,0x2b0aabc88a14685a0dcd1f0fbe874cf2e005f2f7c55,0x5550aaa54a108bdd55754cf5552a99f2ac8533f5590,0x342997c2e9643478d05b3c493472893a554690948,0x6411208f08d2092492b40ecf1304932ca65,0x4974d009290a421a44d34124892549249,0x24924924d34224e952968532c82f85d2d0a64a904a,0x3e128252bc4850a6b429a1f8]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_13 : List (List Nat) := maskRows q41W [1,0,3,4,2,13,5] [7679,7647,8319,1215,1023,959,9215,2047,2559,5119,5887,9343,2687,4607,4543]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_13 : LevelN true q41T 8 q41d8_13 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x1e4472aa22851aaf74214a1d344fa3e1f3b8017c,0x1bdf10842aaa15555508555555422f7555,0x7cf4d1556853d3465590a68eab2141b97ceba590d239141c1108e5,0x155d42aaf20f9e9a43a692896853d34a96543900d424904880d,0x7ce28a697e7a698814228e5a114a674aa8f3a2853a2411208f3a3ce8,0x285555d22853d34d479e9a722411208f3d34f45350f3f9d6853ad06e5905,0x1f3ae968374848506ef3d0a7f3d0a7a0dd2141ba837535190e7cdb7f7f7f,0xc3555714d48b2d54a968a6a6dd0a86060763,0xe210505086db6db9512cad00a6a9e83df41b,0x3659b05884211fa607f91a625ffffff0f83effd01f4822411a,0x28d23f234ca647f4ccd06468f54894534d0fa85407c8904482348d48853,0x1a625ffffff91fc8fe47f23234d543ea6adf97e1f4b2c887d214d5e854d35891,0x6d14850a9b4540b646854e9391a6b3aa6b5229da83efc807df0f83ef87c1f7e854c850a9,0xd0a9a6b721cdf3fc2ac36daab5561ea6b8db03,0x103b1e36fefedb7ad1f39f3b0f987c86db,0x43e0f9b6d12ca1f4b2b6c3c0a6bbe83df41bb2cdb03,0x20763b01636d87c1f07cc2161e6e9a253494535e6c3d4d7e9b05361,0x58181d8ec68686e983b68a62a8a1414c558181d8ec,0x5010d32a46a99a20a28fa20a29a7200090b348b1b742a000086c,0x4210f59214d8a854536307a0a151ed02b450abb368a6c81ea6cb66ec050a80ea6cc0e,0xe766662311978c555c8a6ce3838aa2a388,0xd36879f0fb31d369cc05016cc934dab310828284588cc,0x7332cded34269ed1269b5ce4ce7270471194db072cc,0x1ccbe5e850dee8ebf22fa37a68573e7bd34fd69197cc,0x73321616fba6da9dd308377bd36e9de73b8dee37bd36f,0x56eb7bd34c5babfbfdef705c17bf22fd99175,0xaade29b81b9baa9537bd37177f87dfbba6e57002f7,0xdf2f9745ee8373728bd3504232e8cccbee9b9a77,0x29845bbde9ba4ef39dee237bde9ba8eaf7bf665376cce,0x69bbe5e156070715454703d4de1ff1e60280b6649,0x69bce666607b03d99ad1f39f3eaccc466659bda61e,0x534f61e934dea7267392398399cfa2216221b8,0x323230b1a55f3fdc44285385804022c8c8585,0x6215b9565955414ded57df576b62bffd82cec,0x1e88858888bde163c2af9ff64442d37c8fc38,0x601405a224d37d858585885fed57ff55934df95673,0x2a2b8399c88e8d422221723f0e011785,0x6216221634abaf87a156222157f4dfd57ff5,0xade9c02ace6a2b71bddaaaf3e86adb6ba,0x5c8c8bd2af9dc8c8b858e5555556b2aab03,0x20763c555561f2aaa829c0aafbeaed6c56060,0x1763b01634342b555556db5a626ac0c0ec,0x1762aaaad3357234e0a45d3445a67aaaaab4d16e005ecbdec,0x2aaaaaaaaaaaaaaaa1f2cac0c0ec762ad0ac,0xd3835555f68562aaed5569c22ad80a1597a70a0]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_14 : List (List Nat) := maskRows q41W [1,0,3,2,5,4,13] [4543,4527,9455,44479,2271,2207,25727,18111,7807,7743,5503,3839,1119,4505151,16447]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_14 : LevelN true q41T 8 q41d8_14 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xb6db556e56dcae1b6db6db6db,0x5bfaafd974e1996db61f30f9bf7df7ddef7b,0x5caaae55e6d5587cabf5fafd7eaaaadb,0x52348fd62f6db16dfadbf5b7b6defd,0x7df7ddfae8e6ba534d56989b6dbf581d8f74c9d56997b,0x1a70f4e229c4ba69342b3df68566e9b6d373db50f968562fabb5a6feafd7eb,0x76f7bf685607538af7e8f87df0fa9c5fc3e42aaaa87cb42b3f21f,0x37fdfe1f210842d304555555fadd12170f5ee8555,0x155a66cb4cf9555569a35e411745ee1e55555555555,0x556856d38c5555b4542b55553555a71aab7bd0adbd38ebaab5,0x4ad38f5552aaaaae8562aaaa448a9157da720a2bb,0x55545b6d5555b6db6db6d5555b,0x21f36fdf7df77bded555555555555b6db,0x16fdf7df77ea10842d30555555ba242eb4c5143d23228,0x43d7ba15555699bde41175a67eaaaab4d1d1234d5e443d4d8917,0x6e1e5555555555555555a02ca92f2323217bd391bd392,0x1baad381a706aaab42ba9c62aad393555a728aa1e91bc8d1aea39d495294dd300,0x55698a06d016a02c1b4c5e85750aea6334c7298ed320a6474ca16995ad330a6701b4e569cb06d354a15d4d62857535d,0x34d8e9b5d36ea6e94de835680b2d37b5a15cb4df969c0286d0ae0da72e1b4e629cc86d39aa7374e72857539d,0x685762aaf67462e62eb2f7cf0abe7d5997858,0x79555716857bfe3cc05016cc934e795577b554d35,0x564d393559cd555714473311885555cb32cc,0x193927333168582aaaaad339b2469acc8d94d92f264df2f7c,0x152aaa569cfaaaaaaaaaaaaaaad926c91cb2c,0x38ad69d02caaab2acb926858c9a7438a1ab4e89522aaa45,0x522d0af5e4475c317442f4628bffddef4e481705016,0x1baae2aa8796e85d69575a0f22eaaaab6538455,0xd0b2a71aab7a728ab26857ae2aaaaadef821ea14578c1b9,0x4314e8ef4d30306e2aabd8363a1652de5b1de9d206d39a92924d0af,0xa44970d555cd66b1543d9665992724e6531ecca649a,0x15a658baa675650b2a6b542caca6cb79326f94db2f7a6eb962d0b25bac95c,0x155baad926cbe5966649a15f269d2e36feffcf9b,0x17ad78f3f8f3bd2187cf34dc2b5874e99588ab,0x543ce9d3a88b6e50fa59587814e72609cc03982db,0x58280b360a750f181e3799cdf3d3442ac3,0x5b6aad55dd36d8181fdb7f7f6efa09,0x6f7f387cecbb6eedb96f2caee0a73b304e601b2c,0x22dbc0599264e5e4de4de4de4dc369c9539a933b86c99d3a9,0x67649bd92680b5016cd66b329846607a98b07a808d316cb32ccccc,0x757a65b7d533bd5343bd212bd26fd5351b2859d35ba16765366cbdf3332cbd0b3,0x6ccbdf2ca70bba71574e859d38e4ed759bc1bd3a1bd3a5c1cb2cce,0x7bbbbbbbcbbc8f2d311e7cf81c0ececeeee,0xf77772f72af9385586db00000cccccc,0x3dde5dde5dde56bfbbc8f2d311ed53aae7cf81c0ec,0x1eceeed2aaae9d0b4a75742d1d3aca0c6005063cf2f2cd1555,0x2ba86e85a4b42d256e8318681201250630dc1f2a75be54ebb05ad0b4,0xad063502e2e958181d8f301418e4d3afc]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_15 : List (List Nat) := maskRows q41W [0,4,2,1,3,5,43] [25855,25791,44607,44735,19903,32831,2175,2159,2167,3071,1663,1247,991,2047,2559,2687]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_15 : LevelN true q41T 8 q41d8_15 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xf77795063eeef2eeee5e7cf81c0ececeeee,0x3ddddcbdd0ab0fc98536db00000cccc55,0x7c9e6771b5fdc4f71ee3cbc8e7cf81c0,0x1ececeee24a9260926594ca4ba76049,0x5214843489a7624912549249249249,0x925aa52d0b5502e2e958181d8f30142d64d3b2ce,0x3ddddd4ecfbb8f72f73eee49c93bde1ecee,0x1e1eeeeeeeeeeeeeeeeeeee55556c29b,0x16fdf7df7333155555555555555b6db,0xb7999999cf9f2f3ee72f7397b9f73,0x1e7cf9f3faafd974ed196db0a6dbf7df7d,0x1cdef1caaae5556aad57ebf5c5faf773,0x2da4691fac5edb62db6fd6f6dbcf7d,0x3eef3b3b397b39f3ececeeceeceec1e,0x3d83a55d3b29dad8ec920049cca76d9998729d6e1c,0xe35b164a817157157055705558181bc,0x2de3792b792e666649ca76f99989324e24ee,0xf77777753b8eee3dcbddd2f4bcfbb92724e,0x83bb3bbbbbbbbbbbbbbbbbbb95555b,0x69dcb6c000033331555555555555b6db,0xb7999999d14bffbbb5c8e8e7cf81c0ece,0x1c8e8d46bba1c3804023233b5daeeee8,0x15e7cf81c0ecec8558fb85858585858,0x2b99dd4eea9817777753aaeeeeeeeeeeeeeeee5,0x7a1108870e01008c8ceeeeeeeeeeeee,0x7bb9ba776db00000cccc6db6dbccccc,0xe42c5306e5e5858e5e5e5e5e5e58888ee,0x7a2222222222222221ffff74ef2e005f2f7,0x39111111111110fefefef3016e4d3bdc885,0xc532e3a52b0bf5fadb5b6ba5f1dae8858885,0x62223e14e21b8045e2f18b111fd5bd2c53258,0x3074a562851afd7eb6d6dae942fb51d0b111f,0x187008bc5e3216222163fa8558b7a7ffb,0x9f2a756e921f9191a6241f30a7f95cb2214dd0b605a27688142d9a7653b5,0xba773626fc9f93fc8d312fd3bbfb0a7f614c29b0303b1d9f,0xc8c8fdb742d800a16d6797959ffffff07e47f23fb2d414fe0,0x853fd814fe14c29fec050b60ea77c06db6db6db2e9d63,0x16cb742a1b7eb6c0dbb1b7b6db6c29b,0x5b6db6db6db6db6dd3bc6db6db,0x1d04210e800002cb2cb000002cb2cb000002c0661f2,0xe1cbe279bc9ce48e653b6cc11ececbd3adecec,0x1bd3bfcccbe676767959997ccc85857f7fcc,0x64824832e7baf94f00e1ceeeccecc855877,0x3f0a7fb1b920049be661f2c397c4f37939c91c,0xe0e665fcaccbe6659990b4df3b23a351a888,0x1fc38044985885d2e9617ebf59ac91c518,0xac42c7ec588885cc]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_16 : List (List Nat) := maskRows q41W [1,0,3,5,2,4,15] [821791,13311,13247,18303,18239,44863,44991,11007,10943,20031,45183,3583,3967,6783,2431,3199]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_16 : LevelN true q41T 8 q41d8_16 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x1ccc9e49c9e6664993264c99326482cb0180cccc,0xe6653afccca76599405b3313cccde0e6653b7cccc1,0x4733333333329dee66666666af7d02ca77d602c,0x1cccc0596033333333211111110884188,0x18fc7e2dc5b8d479d08e5e4442222211111f,0x1fffe8844509e88ee7ffbb6005bcd232de908a3a08,0x14529c472151c8a0db08d479fff4485bb68f3a3ce88888,0x31a44423f4f07f4f0bfff3d3c345bb7208f3a3cf11a5418e,0x50ff2fe5f3b406db496d24806a07cf4f1114f17ce31f8fc5b,0x316e351e7b57edffcfff3fe838dba0e341c69e35b8450718441288,0x311111f8fc5b8b71a8f1c85e88e44509e8888,0x5fffffa1d3c7b76c16c08b74f23348c42221110888,0x18fffff45bd1e3417093c493c4a924c503a,0x24932ca6525d3c92494890a424369e51134f2c9,0x489347449308d46bff4485bb68f08d209249,0x26093fa7984924924931f8fc5b8b71a8,0x3e2d5fb7ff1f09ff8b742ded0a79b6e21c188a79d4f3e2220d3d0,0x1888887110921247b031b88816db8888,0x16db6db6db6e2221bfb6fdf7df77b,0x77b8888888888886db6dbf7df7ddfae5,0x16dcad5b6e1b86db6db6db6d9,0x5fdb6639cae5888886da4691fd8bfb,0xb631ffc37f6dfbefbeef7bdc438871f8,0x7f1f8fb6db6dfbefbeefd8bc6a35111f8,0x1fc498bc444446460c464211cbc8d47c3c8,0xe91a8888e87f7fb76ed87addb05b04466b3517,0x1c8cfe5992724e653d1cca7a58375c10f50b08bd3d3bc53d4,0x1b3f4f57f653d6bc9937cbdf346f4f12e754f5e3f1f89317,0xc45e23222e31d8367ecfe7eccb1fe5b1fe5,0x1c936e85c50b8934f632ddc364a4b86c94911111428a0c53d9888,0x2622222258961c442484901b1142e31188888,0xc67f3f92724e6664453da888ffffffd3dbbc9937c,0x1bdf2222222222223fffff3ffcc936e4d3dcc8,0x391942e23cf1e2223f1f89c49811c888ece58,0x3191999ac474443fe3cc05bcc934f762351f,0xd911272de67f83eff7fcffd7736e5fcb2bffbf,0x419999dddae472f473e0703b3b3b5dfe,0x3dcfbbb35ffb7fcc871f965896556bf7f,0xa3e8ee7f96595b7ff7e0cb3f8db434435,0x1a7bcae23b98181d8f1a3bfcf9f37623ff,0x160b03dd4c7c3dde3cfe7f1dcdb609cc03983ddda,0x3c8e5e8e7cfb816fb814f7fb35dc1eeee7c0,0x3d9ddad69e65f108423b9a69b9339c914653d1,0x1cc118115c58c8c11c475fb3b3b33108,0xa2c4662119190b0b98dbfbcccc049cee,0xf07a98d7776b91cbd1cf9f0381d97ed79fcfae,0xf36d827300e60f6bafddddd94f835ad3cc]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_17 : List (List Nat) := maskRows q41W [15,1,0,4,2,3,5] [4479,1407,1375,2815,1631,8319,1215,1023,959,9215,2047,2559,5119,2943,12031,5503,3839]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_17 : LevelN true q41T 8 q41d8_17 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x18114650b08c851146210847734d3726739228,0xe53d2cc11ccc46223169f0ae443fe3cc05bcc,0x1934f8bb919c8eccb324f67653e042116231bcc8,0x54ea0c442d30a8fc7e2dc5e2f1e6858558e5,0xf2221622223fa858585858585856bf5,0x1b6a05c5d2dbd2aac14420ea9f1d3e48fc7e284f5b8,0xdba13d1aa7a714f6b484211ae55e46bff4485bb68d2348,0x188847e9f2ff54f9916edc82348d697eb42796dae974b6a,0x1fdbfebfafd09eb7427a84f53e7b6b14c2790bd10b1427957ff5,0x2ae9f42a82daadba7d2ba5c852883111f8fc5b8,0x378bc7888588588fa2dea222281d47418e88,0x1888e88a13d11111111111111428e0c44441,0x1888888888b7114f5222108423ffffeddbb76f48,0x1d23ffffff4faaddbb76d1a46bfffffffffeddbb76e9f5db,0x3f704fdd3ec870c928f96dcb2bffbf07ec,0x1fef9f37f6dfe1ad3ed5710dd0a06060763,0xe23ff6d82cffc3ef9ffe9e0d3c2fffff34f33fffffff,0x32fe5ffffffda2ffff6affff4f57fffa684211ffffff,0x1a777ffffffffe411208d2348ffe9f2fffffd0a0fa2411208,0x3a46bfffffffffffffffffffffffffffffed5216a,0x36aa7dd20e21fe9f7b6dc4737cff0ab0db03,0x20763cfb3e7f96db7f965fcb2b6ffefc1f,0xd9fdbfb6db7afbfbffdbffdbfbfbfb,0x3f058d87a9f837fa7e2db7fffd879fd8181d8ec,0x514c568547ca29e1fe8fb20b6ff42801effd90a141fd87a9eb7e9edd9b,0x168686d14c55ba778c0c0ec767f54f991fa7d4800242c,0x1d22cf83f6af87bf6580a1401d4fc808c8114653f38c8c1,0x112841ccda69ee4ce7247307b3b31199888,0x7169fa2e443cfff31d3f5cc05bcc934fdb31084588,0xe66659997b9f3f9ce66d34f779cee37b8c788,0x3abd3c48bc6bc53f7cbe5d08e47235ad69188ccc8,0xac2bfbfd0a1d50a1050b9021060a114fe0a0a223908,0xd3f9423a9fd6642169fdaa221a3fffa1d3fc4001208a1437,0x372841ccda69eef39dc6f71cbe5d08423108,0x1cd6a43430381ea7fa383911d994ffb33a9ffe50a1855,0x30ff8f3016f324d400cc0f61f3f9ce66d34f72673,0x192398381eccccd6b56662333216351a888,0x7f1f89c5c6f030b910b1cbc858f8790aba,0x1588885856abfb61eb6aa08858a621d8bcba5,0xa16157ff55750055416d564d40288858f3c78888,0x1fc7e271247206216163f642c4667dffcff,0xf86e047eea01c38622e595fe7300e60bfb,0x17cf9b7afbd21fde6a15d404870adb60,0x1b6d82a02bc7f78de63887f4db6e239b,0x79e9a21561b60607ffbff9fe12db9657f,0xce601b3e2fedb7affdd9a7f6de02c]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_18 : List (List Nat) := maskRows q41W [1,0,3,2,5,4,26] [818207,10111,10047,25983,25919,18431,18367,18559,18495,3951,26047,32959,3071,1407,2815]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_18 : LevelN true q41T 8 q41d8_18 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xdb0d9330f06c99e499395d7a4865936e487a4d9243ac936ed87a98b5016,0x36e931ea9e35ba42faa79b99966ed49db4ecde087a9ec5ba7b9839ac,0xeb303d4c5b329dee599666665bd53e7d5ba7d765aa9f75aaca7e59a,0x75965aadd981eb7996599dddddddde5de47b5da,0x3cea0377bdef6767777794bd2f4bde497f3eeee,0x16966dfeba9575ffb4b4b2cadbf7df7dcccc696cce,0x7a8d825bbbca94ff4a96952d6bfa5f234a7fb5dae696e7501bbd,0x1e076767776b5ad36964b259d4077502285d7bed0bacf2f2c,0x1d457525d2d75286d2c969654b4aea04ba1741bea4f5250ba0dc1f2,0x1a815e5502f05d40c4b2592ce85d7bed0bacd6b1fafd7b799ed0ba,0xc9a81b9e5c96e965e4ae4be5eefd75faebff697cb2cadbf7d,0x3efb9999ddddde5ddddaed73ef7bdecece,0x1eee4ae7dcd2f6db4bf33a536bc9e97bb89,0x9524c124cb299497422c9290a421a44d40e,0x4923dc7b8f2391cf9f7bc0ecec249,0x924925924924b4a4a742efdf685de6b58fd,0x5faf6f33da17726a07e7776bb5ddddddfefc73,0x3def7bd9d9daee97a5ee7ddad6aba9575faea41f3ee,0x5b61f3f7dcc6dca1f4b2b0f7b5043df7df7dccccc,0xe76bb5dcbdcbd2aaf4ab1cf9f7bc0ece,0x38aaaab50454aaa95a824fe1f7dd413bfbedf2f7ce,0x1ee556aaaaaaaabeaaaaad414555742b16555,0x195555436a0aaa45548915545556a0b28bfbfbfb,0x1ccf685e49a82f9fe597ba5fd752febb9b72fe595ffd,0x3ff73333bbb5daeeeff7773ef7bdecece,0x75ddcfbb5ffb6dfdfbfcccce961623a5,0x60c54188883ddd1112c4b0e221242480d818,0x350662207b5daee8ee8e7cfbde0767644541a,0x3110ffffba8376fdf6de6b5911110e23d8888,0x18a839110fefefef33db726a0ee4b2ca9259656ea0f3,0x2db6dba83edb6db72cb2f75406eeeeeeee,0x3dddddddddddd4a77bbbbbbbbbbb91a46bd,0x3efbee6667befbee6666666667667652a0ece,0x39cf9f67677677674b83d2e0eaf7d3d87f,0x76f727df64e65420cccc39502b0e63def61fdc9f7d,0xc9ccccc8c5c8c57ebf5bc6f1bc95bc,0x32e6666666624c93893bbbbbbbbaa10f771e,0x7b97bba3b9f7724e49def767777752a1eee,0x7bbbbbbbbbbbbbbb57be9b0cedbf7df7dc,0x7331b6c33bf7df7dcccc6db6dbccccc,0xe7ffc7b5fa845dfef9275a30ab08fdaaddbb578,0x3ad78ed77d292bfffa3e973ff7f96597edffdf864c,0x1b4ff35fffffaffed5affceb4634aaba8a835dae,0x35d495797aba96aa11ead6bdbb77f35efe6d6b5aed779fbcfa,0x35092d6fff5afebfffdada4b9ad5ad42fa85f6b5a6e5b5a595864,0xfbe864cb4da7285f68f76abafd42535d7cebbb83018efff56b3,0x14b92cb2e9b0c942ffdf7dd064a84d969b4e7fe75a30ab08,0x28bdbb77f17bf84a4a47fe8feb5f4b9ad25ca17fa]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_19 : List (List Nat) := maskRows q41W [1,0,3,2,4,5,26,29] [3199,1887,3967,4991,11615,5759,5247,2159,14271,14143,33215,33087,37311,37183,33471]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_19 : LevelN true q41T 8 q41d8_19 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x31ddfaea5509e3f1feeeff9ea147ffddfb5bfffb72fe5,0xcaffefc3265a7f9ff9d68c696a08afe235fb55bb76a,0x10bd682f5ad7ffffebffd7ffaffff6ad7ed5a6db,0xba116db65b6db6e59656db750a5b6db,0x5b9659596ea03d4086db2dba826dba836dbf5b,0x2fd6dedb7b6db74a89b6db6db6f5a,0xeb5efbefbbdef7efbefbbdef7efbefbbf730f961,0x397cd66f2739239950833047b3b2f502bb3b3c542a,0xe04e6f3333b3b3b026a15841bccb4e666c20fda7fa,0x5cae5cc93ec9f72d27bad3950b0e1ceeeccecc,0x3fd5a7eed32cb2edb93efb26d39987cb0e5f359b,0xe4e724730712b3798116f2d399b08b37992cb2b,0x175031b6db742b1ab6db56adb6dbf5b,0x1db6db6dd2a36db6db6db6db6db,0x2dd42d6dff5affbefbeef7bdcb2cadb6db7f,0x7dffbfdff7efbefbbf733359a8c555c8a8399bc,0xce7247307b3b15797b2d350bb359fccecece,0x3969a85fad5a3dead369d6f768f768f33f998f6e572da65,0xe649f64fb9f8eefe54308c8ceeeccefebfacc,0x2e595ffdfc9fe6666b3518b505172233f939c9,0x8e60e6b3f99afff7fffff40df3f99999993c,0xc9c9e6664993264c993264fbbdfb9ee666666540dc,0x399503f332a0be66541dccde0e66660e666652a4cc,0xe6666f333333335ad6bdddaedfbbccccf77b,0xeed77b99999998db6db68682c3330ccdd41e,0xbf5faf6f6db452a6e6e5e9512b6db7a43,0x50dbdefe1991f6896595f77befbee6f79eedd1b1,0x51474da2952d2a77d46c512be44a144ad0d0ea0f361437eb,0x40ec7b6da3550c5150cb4d8660a10ea19ba8688f7d90df95435,0x145436da20332a14334361982896544aea1bf2037d49ea4900d,0xec433543845439d8b0cc199d0c1f7da183bd6b6fd7ebdbdefd,0xd0c10ea875eb4050db250db61998666dfafd7b7b,0xbe72a25979bfd79447f912cb2b6fdf7df737bc,0xb6d14aa1b6f48686def7eecf194ca789,0x924a9260f132ca6525d03f24a4290869,0x44d43b24893475092d0d0db6fd60763d9,0x4d43c249249259249350f492d2929d0c2f7d,0x68616f5adbf5faf6f7bf686107543ef5b61998666db5,0x15fbfc36fd7ebdbdbd37d2f4adb680cc8,0xd7570ccdb6f7b72cbdefbefb9bde7bb7a7a555,0x155a7bcbcb2af2cadb6fd60763daaaaa95,0x2aa56a1fbf853fba8817f7dbeef7daaaab555555,0xaaaaaad441556b2acabca1aa91522aa8aaad442,0x2a2fefefeffbf6861dea21fafeadb0ccc33388fb,0x16dba83efd7ebdbdf4b2f7ebabfd0df4b2bffbf,0x3ee6ff8f4db6dfdb7bffbb]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_20 : List (List Nat) := maskRows q41W [1,0,3,2,5,4,29] [16703,33087,33215,3071,1407,2815,1663,1007,2047,2559,2943,2687,1119,22591,45247]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_20 : LevelN true q41T 8 q41d8_20 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x18e896258e8315112220c444744b12c3888,0xa484901b03151162205e9ea2298c4443a83edfdb,0x3eb03b1ee2221ffff7511adfbedbdeb5b88888,0x17111111511e221fdfdfdff7edbb75123d7658ec,0x6954bb1d8db6fd607963cdb1dcac772eaf7,0x1d3d867dbddfdf6f9bde6ceea1c6cef6f7b77f7d,0x6f9bde6e36bb8dabf5fadedbc6f72bec,0x32e7bbdef37bf526c37d48db6db2ea24b6cb,0xc356ae1b6db48d23f5bdb6dba554db,0xb6db6db6db45efa6c3fb6fdf7df737b,0x71b6fdf7df737bc6db6dbcf7df779ffb,0x1251fa894fefe49420c2ac23e8b76e411a478e,0x1477d0847ffffa3ff7f96597edffdfc865a7f88,0x3ffffe890d7fe75aa863ad1a8790ab0f4c332ab55,0x4336aa25ead6bdbb77f35efe6d6908ed34723551335fb5be8,0x3f47fffb5b48450c4a189ad3965769f7db4e5a6d394313459,0xa115134a0a1be423bff45acd12cb2a1b423df7d,0xa242a2765a519ff9422a192104c2ac212e5eddbba2f7,0x1f08423e8ffd08fa1121a871f0cd513e3f1f6fbe8,0x1a8a1fff3fdadffb9657ff7f6acb4ff3ff3ad1855,0xc6bf6ab76ed417ad05eb48febfffffe8fff5fb56bf6a,0x1d36dba07edf32f9b6df4b2cadb6db,0xb6db9659596ea19d4346db2dba880dba88cdb,0x1f5b7eb6f6dbdb6dba556db6db6db,0x168d235efbefbbdef7efbefbbdef7efbefbbf7699,0x3bf2a86bbd9a87bbbef599b9cee3bd8bdbddea1c3db,0x77e2a28d8139bcdd9beb1d9d604d4520837bc46667ed3f,0xe9cae5dec3bd0ef7682ca37514cecedbeb2cec,0x1cfe91f68965976da3df4391bda6768a86dbd93b,0xdf7accdce771dec6c466f368de2379bdef7f,0xff7adea36aabb8a88f99b9cee3bd8bdbdaab,0x155dda6a2a59acfe7fac7675969a8abad5a3da2d28d6f7f,0xe7f331cae5dec3bd0ef7ff871fdd4568fc7dbe,0x1b3fdfd7d198ff2cb2fdbffbf0efefffdeb7a8,0x76b51057f1199b9cee3bd8d9acfe7f5ffefffc,0x3ffe6f7eef73d86fb3cb2cc0e921d243a48749f77bf7d,0x3efbbda7eef750ebddeea1f7bbdd443f77ba89199983bdfbb,0x7072cb32ca5599665999bde66f33335ad6bdddae,0xefdde6f79eef7ee6f799bf73bbcbbbc77795afe,0x1ef07b5dae7cfa7d311a8ae222223e35e34d3,0xd4584dd4599ce73111111f11a5f0ba86d395395b,0x19ce692692731111111169a6e739cc444673,0x19cc4444444447b8daf27b844492a49,0xc124cb29949751689290a43311111111e,0x3c7b8f2391cf9f4e7d398888889249,0x12492492222222d34dce7398888ce73,0x331111111111]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_21 : List (List Nat) := maskRows q41W [1,0,3,4,5,2,51,17] [45375,52287,90687,20279,223,6015,2687,5503,3199,2415,1903,6303,6079,2751,5567]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_21 : LevelN true q41T 8 q41d8_21 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x7b5daee5ee5ee55ee58e7cfa7d31111,0x155555a8b6a5554ad45c69d45d4dd45e9ce73111111,0x22aaaa9aaaaa888888ab595655559aa45,0xa455111111119ce731111111111ee858,0xc77418a8bf110444622258961c442484913,0x444444447b5daee8ee8e7cfa7d31111,0x188a8c1110ffffba8c339ce6222311f8888888,0x11111119ce731111111111ee72b97b99,0xb4db65c356ae0446739a49a49cc44651,0x6511e7cf9f3ee7dcfa7d311622213a09,0x1d369b6e739cc4445b6d3739ce622233,0x19ce6222222222223d39f4e739ce739ce73,0x3311482907a8eb752adea637d4f7f9f31111a8c5518ea32546569d466,0x29ba8ce2222d34d8888888888f08d45711111,0x4444444588888888e5468eeeeeeeeeeee,0xf777088a348d3751a5b739ce79998db73,0x19ce7999939ce6db739ce7e2862891f1e2a350f81,0x3e093e3c18558f1ff84f8f16eddbf1685462423b5de2d0,0xda08f1e11e3c780b7e134d3f0d8649cc320f8f03e35e3c78,0x1f1e3c5ee75e631e6555f3454601f30f9954547cdaa8d7e6,0xfffabf9add027b7e6bd463f379b5aef3f79ef7d5efe6f1af1a0b,0xeb5af1e03f07ef3799a69b0c939864f308f9b5e6a8d83e6f3111,0x1f1e2a369f07c08f780c546ef1e3bbc78f1e67e134d3f0d864,0x3e2739f80c951bc7c781bdcf8f061563c7fe137f16e8125b,0x3e2f519108bdd17ba3c78f1af1e3c78811d05d47080b80b1,0x47bcfe7ed79bc7869a6c324e619042c2c42e8639d05980b5,0x6a2da85c405fffa0b0bb76ed8584751942c2f5a08c23d058585f8d78,0x75ad0461185858585b4c33b29d45869a65fd3a8bad34fed3,0x14e572a69b4d34ed1502d69a69857a8cdb4d37e4fc3d3d3,0x29a6d34d8570300574ea34a6d3da7e35e34dbf0005a1b,0x534f69a69a615c000afb4d3da69a69a69ed34d34f7b4d3,0x29a7b6db6db6db6d36db6db6db,0xb6d975165b65b75179b75185b6fda056db60,0x6a33b7b6db6db6db606f6db7e35e340,0x10001bdef600001bdef7bdef7bd888f75471eee,0x3ddddddddcfbbb844527777752aeeeeeee,0xf77777088a2f7d3751c9b609cc19998db,0x582730666639cdb6de4f27c8e42108f08,0xa108bdd14329a130fe9a1d979cee28bd473ba044e1,0x517a8e86e51988bdd08421050510b0bad6be8,0x3f90d485b45ba18a8d6ae8ebe5f917a8ebabdefe6ba2f7,0xde8655f5abe8dceaf7bdef785bac5e9ed2b4d377,0xce771bdc6f98b75bdea3b2e2eafafdff7bdef7,0x6f7bf22fd745eeee987f4eeecbde739def51dc6f7,0x351e2f711386f7a8f26e6f988422f7ba2f7ba2e8,0x28ba0dca2161757d7effbdef7bdef7]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_22 : List (List Nat) := maskRows q41W [1,0,3,4,5,2,17] [1663,1263,1007,2047,2015,2559,5087,45503,8447,19711,26303,2943,2687,45631,18175]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_22 : LevelN true q41T 8 q41d8_22 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x1ed22a3d235d97ba10d34dde73b8dee3191abd47b,0x62f1accd6908d05e82c2c2d1745f5ad68e8ea86550ca,0x3ad42a299cc22175ad7f5fa195aa1956e865dba18fab28d922c452af,0xd88b11607f4d3407fb116213a8d29d951c934d34d34691ab2c,0x3620391209f9547c42751f6c28a3d8836547e0fe9a61fe866070750cc4f5a,0x53b3e8a6b28fd951fc3f87f4c383fa6987f4d30fe9d81fd39501fd3953,0x43a8660754804eca1988b448a19b65a2b033d4726ec6ecb2c0feec763,0x8181bdb7b6ecb1bb2c7658eca560ec76303,0x206f6def7bded1a469000076eca90366ecb0d947dec,0x9b2c0e0003b7659bb2cb29b2594f6ecb360b2cb376580f6c,0x4381eb6f3c08e08888f666765ea4179582371,0x222732e7330446f71cbdf2f7bdc6cb0713,0x1de34da6331a19d31a906339ce739ce63837cccc,0x370a5d9d84e51b34622958e5f1196659939c9111c,0x7aa425f391521517beaca19f51f1165481bce77c397b9cc1,0x88d97a19f65e73be5ef97bdef64e77cb2ccb1dec,0x2ed393933bcef3cca317410ef9d73d7ca90d99d8237,0x6f7bbba61fd3b1d939ce771a19c7baf8148e1ccc,0x38811c1114583711386e73332f7c1b313,0xef046739cc704444447aa4388d0ce11111111,0x4588888888e6666652b2cccccccc9ce731,0x88a348d6d3a8fa9eec9ce73c3987369a7b9ce73,0xe6664e739e6664e7399e2278893849,0x1cccccccccccccccc24924ad4882498,0x35224926594ca4ba9144929121484c9a916449c,0xd0433c489249249249249c249b2c,0xd964993264e666596596666659999999988cc,0x3999997a9048b2f99997ccccccbdf2f7bdf2c,0x1cb2cc69b4f3324c9c933933cccbd1d7cb9be5486c,0xe5ef7bbba61fd3b1d92673937ca5197c0a588ccccc,0x388b2f870df3332f7ccb32cb333324c9ccc,0x39d98238399d9814b231717231e4b92e3,0x1ccc4989324e0e66760e66666652b3cccccc,0x399999999988d23565951facb2c93264c9cccccc,0x3659659264c993999965965999999999999a11,0x1c111ecccecbd48cbeb565c72f7c45efa4d311,0x3718cc585c5111b33fbc69b4c46739ce73,0xce63837cccc55e5ec88ebe548dccecbeae8,0x11169a6e739cee31dcb8b1919999a11c1,0x111beb565c72f7c4d31b88c642c2e60d99f,0x3bc1198d48e9ce731ccccc8e818e8188c88,0x633333333333320c548f83111111ffffff,0x6c93264c9cccc888888962587111091242488,0x64d490818c8e818888888888c888fffffcc,0x7333333331199999997a9197422cbe65ef88,0xdee8cccbae2e665996598ecb1369dc3fe6649,0x193926f524672672679997a63d978]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_23 : List (List Nat) := maskRows q41W [1,0,3,5,4,2,17,23] [40063,66623,10847,7519,66879,2159,17087,16959,40383,40255,33727,33599,37567,37439]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_23 : LevelN true q41T 8 q41d8_23 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x1be548dba2e8cc69a6e4ce726f94f46f8b88ccccc,0x1cba1165f32f7c8c8be666599fb333324c9c,0x1cc5e51515e52b5249554aaaaaacab2ab5,0x2aa91522c9515c5e51cccc55555cccccc,0x39999998aaab65951fecb2c93264c9cccc55555,0x2aaaaaab8b6596599999999998db6e95a3,0x16d8888f0b6dce739888eb5ad08d493111,0x2d87f6dce739e6665292c1111116db9ce73,0xe66608b11111111c9ce739cdb95b9673,0x19cdf36dbe6ea4a36db6c445ce6df3,0x32b72e4adb6e95ab6db6db9cd888eaf7,0x74d87f6d827306596594a4f1b6c3fb04e60cb2c,0x1c739b6dcadcb99304db6dd2b66db72b,0x8b958b6db6db6db7ad6b4cba92acb,0x2db0fedbf7df7dcccc70d5c356db0fefd,0x7df7dcccc6db6d2348fd72bc7ce56db,0x17eb78dbcccccc9ce739ce739ce739ce73,0x673198ce734939cd26666652b7cccccccc111,0x11c11111d5efada752013dd823520c44733290e65294c,0xe6d34f62223523873329d0e53dccc1111b073313c,0x7798239dddddddde5de47b5dae7cf81c0,0x3d951c7bbbbc878787bca825f776775efe4f3357,0x6fe76db04e601cc1cceea369e5dde54aeb86a4b0f95af,0x1e1f234aebb5dae7cf81c0eca8e3d9525fbbb5aa931a,0xd499d3a1a1526a8683a93741a800a0d59e55273caa4ee6a3ceba5f3c3743425,0x1a1a12b741a83409009283506e0f9052f2a0e782e86850d0741a800a0d59a,0xeb18181d8f30141aa4d49eceeef2a0d5ddde5dddda,0x7b5cf9f0381d83c3c3de2825f77778eeece,0x7b57be9f930cedb609cc039837bf93cccce,0x1136bf849ee3dc791c8e7cf81c0ecece,0x1ee24a9260926594ca4ba93e49485210d,0x122684792449a94049249249249a94249,0xb4a4a7434400a1a39ad630303b1e602868c9a9459ddda,0x1ed7777775faf1cf9f0381d9daee1e1e,0x1eeecbeb57bf9f4fbb31b6eec33bb82a51cc13,0x6601cc1cced76bb97b97855785639f3,0x1e0703b3b155556a52295552b5295c8d4a6917529ee0,0x82f97be7772aaaaaaaaaaad4a8555752a5655,0x56595555436a552a45548915545556857a8b0303,0x363cc050d29352af3bbb5daebaf775fbbb9f3e,0x41c0eced0f0f7777766af7f3df5a7dcdb,0x2c1398073073333b5dae185e188ee8ee,0x31cf9f0381d9d9062a56418888a95b110fff,0x7eea575c00be5ef9ddd1112c4b0e221242480d,0x303142e222062222222222a57c443fbfbfbc,0x7016e4d4b0c]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_24 : List (List Nat) := maskRows q41W [1,0,3,4,2,5,23] [33599,4463,3071,1407,2815,1663,1247,991,2047,2559,2943,2687,1143,15167,20287]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_24 : LevelN true q41T 8 q41d8_24 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xf37ce95df3e7c2e5e172f73ee7cf9f3,0x2f9bd6b5a65d4b165b6c33b6fdf7df737bc,0xb86ae1ab619db7efbefb9bde77736d23,0x148fd72bdb6e56db7eb7b6de7befbbc1,0x3c351a0447baa4bf777777777773eeee11e1,0x88888888888888888f7777777753e0eee,0x3ddddc8d234dd4b26dce739b6dce739ce73,0x19f8f1c7b5aa967daed1275a30ab1afff54316ddb,0x3434d08ed76bc78f08478bdf5431de930ce9e9bbce771,0xdee3abdf5ad50c5d5fcc6faa9317b9a94117555bc54ade,0xdfaeabcbd7bd4b4bfffabdef7bdf5abebafd7e,0x1f3dea5adefabeaf7bd0c7beb57bdef7bb4d3779cef7,0x2237bdea5b0defc7af7a96fd7eb937f06faa9337b9,0x130ab17fff57bdef7bf062fd7a18b7bbba619d3bb,0x2ef79ce77bd4b81bdc7c78bdd17bdf57d6af7e8e,0x3e7d54b9ed779e202c2ceb4634b52917511afff5431eddb,0xd0d4d50caed79ea5d79f5dd7bea862b4d3779cee37b8eb5a,0x7417ad05eafabeb5431e863eb5431f4d34d9f2a934e9277917f,0x755299d3b9d7d8674e5728660cee86a82d13b440a1ad654720fee8daf93f2,0x34af1e9e98674d8660cec0c0d3b2a392752c93d6b5a6dd0d5,0x80143553f2f24c33a69867a1aa0050d54f5a4c338674c019d34c33a69867,0x534c143543aa5da6db6db6db65d49b6d96dd4a7,0x5b752b9b7eb6c0dd8db6db619db6db,0x5b6db6db74af5b6db6db6dbdeb5a,0x7400001bb2cd800006ecb37b000166c44e79549cc,0x386a50e5f2f89e6e739cf0686771ecb852ececbd08f,0x1cf03823d9d9d97a979e5608dc446f7bdda6d3,0x446739cc6fc7b2f41cfb3b091139e55277309,0x397cbe279b9ce73c1ebe54bdccee11bdef777,0x530ce9d8dce739dc73c0e08f95837111b8d931,0x686b8888e6b3518aab9152bf3f9b9ce73c1e8e,0x38abcbd97a1719a1c11ecececbd4bebeb566af7,0x3a4d311b888b4da731a1b02339ce637e8ecbd0af,0xf2f64408e6b3518b52a172233f9b9ce73c1,0x1ebe54bfcceebeafa1169a6e739cee39a1c11,0x46fad58374d31b8888ce734934939888e66549e,0xe6654a2ccca95799952c33313cccd8e0ce739ce73,0xce739ce739ce73198e666652becccccccc11,0x238223abdf5b4ea5da7bb0444769a7b1111111,0x2388a3b388a57f9c80a59c8a0ed88c46279b9ce73111,0x444451530348d54c1da753093a9869a7ba98939ce62222228,0xc6950ba8db4e54e5db9ce692692731111111,0x11da69ee739cc4446739cc4444444444f1,0x3417893c22249524c124cb29949753149,0x25214866222444444449a3b449c462313c,0x3b9ce739cc444444924d4c624a7531c9249,0x922224444769a7b9ce7311119ce731111,0xd4c81111111]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_25 : List (List Nat) := maskRows q41W [1,0,3,4,5,2,33,22] [40767,45631,91455,22071,255,2687,5503,3199,2415,1903,3935,7519,26815,26687,46015]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_25 : LevelN true q41T 8 q41d8_25 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xe6b34aaaab4f8579557968586279b9ce731111,0x155555a992a5554ad4cada7532d3dd4cc9ce73111111,0x22aaaa9aaaaa888888ab595655559aa45,0x522a88888888ce7398888888888c7450a28,0xc47418a99b110444622258961c442484913,0x88888888e6b35114c862233f9f9ce731111,0x188a99d111ffffffa99f39ce6222311f8888888,0x11111119ce73111111111172b6db959,0xb4db65c356ae0446739a49a49cc44651,0x3288b6db6db6db739ce6222213a09d3,0x5a6db9ce7311116db4dce7398888ce73,0x331111111111119ce739ce739ce739ce731,0x4520a41ca3b794b032991653e2c4f3622235342a68d4d2a9a7b4ea6a27b,0x1a9aa2223b4d3d88888888a1024508a9ac28141,0x49422a602104c2ac23ff09422ddbb6890a9a08f1c8e,0x512084211e108405b4269a687b44e72028f1535d081,0x228d21084211e027c78bdcebcc63ccaabe68a99c3e61,0x3e655151f36aa6c79bffd5fcd6e813dbf35ea68f9bcc84723917,0x6fe6beae8d23417ad6b5e64203f07ef3799a69b0fd3987e1,0x1f37987cdaf379888a115364a0a047908a9b484762108,0x3e6684d34d0f6844e7344854db1478a9b88408dee508,0x2615611ff84dd16e8125b45ea6923c5ee8ba2e842348,0x28423c04f8f1023a0ba9bb01701623c8476bcc8434d3,0x58473984621616217432885eaa6085859a98d016b532542e202fff,0x3a0b0bb76ed85847534c2c2d0808c230b0bd05a348d6b5a0b08c230b,0x8585e82c2d34c3feca69d4c2a987b4d34cd4c7dfd3a997b4d3fed3,0x14e5dca9a7b4d34ed1502dda69a615ea6a6d34ec4588b116213,0x534d34d3b02ba2c4057da69a69d4b24d1a46b7bda039121b,0x29d4de4f69a69a698570e0e0afb4d3da69a69a69ed34d34f7b,0xa69a69edbdedbdedb6f7b4dededededb,0x1db7bdeecd9dd4c4def677bdd4ccdef7533f7bdefda057b,0x7ddec3aa6ab6dd8ec763b1d80600e6f7b6f68,0x3a469000076f7537f7bd870001dbdef7bdef7bd88d0ce,0x22222244444444444444446a706231188c,0xa313cdce739ce79c8ce42348d6d3a9bc9eea6fce73,0xcc44769a7b9ce73f1ad789ce73db4f6d39ce73,0x8b17cdbe6d36db6d888ce73988b1,0x44446a64088888ca328888888b6db6db,0x16dce739ce613a09d369b6e739cdb6d373,0x19ce739ce649412492620928e3153849,0xfea7113fa9c66d9b67474492609262223ff,0x1ffeddbb76fc2348b7a25082493108d446bff,0xa242ddb4691a4128b5e4a38eaa7218a9c27f5394eaa731,0xdb32074751085d74469fe5fca87201b6d25b488,0x21ba145474d54e740c7e3f16e2dc6a356afdbfebfafd05b,0x6dd05ba0b753a2d9283416c9262223ffffeddbb76fc2348,0xf1e412498824c13fa9d24b6406d9d1,0xe18249b7a]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_26 : List (List Nat) := maskRows q41W [1,4,2,0,3,5,22] [22975,2807,1647,45887,20575,9567,9535,9503,9727,9663,33727,46079,1407,1391,1399]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_26 : LevelN true q41T 8 q41d8_26 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x3dddddd6bfbb8f772f7747774bd2f3eee,0x52724e070f67770f77771eeeee8eeeee,0x3ddddddc7460ba9d45b202038721c38,0x2080464636db6de6666612492521,0x982492492492492498888fffff,0x6f6eddfc5ee8260924924924988888,0x62222223fffffffffef7b77a9d77888830521,0xc188888888888826a70924927ffffeddb,0x1b76fc234824924924926d9353b09249,0x924924927fffffffffeddbb76ea76db3c59,0x1e249262221b6db6db6c924c1,0x25d0d924a4290fa44ec92249249249,0x924926222222222221b6db6fdf7d,0x7ddfa49a9c46a74924931111fffff6eddbb7e11a,0xa0924c13fa1b249b649b649a9dc494c98,0x49249249249249888888888888,0xfffffffffffff6eddbb753bedfffff9f9949249,0x62223fffffffffc93538cb249262222ddb,0x6ddbf08d20924c127d24db24d4f024ec9,0x1824924924988888888b76eddba9e36df3,0xb6df12e5729310e572c4125b691a4,0x5fd8bfb6c4b661b86db6db6db,0xb6d9f9825fc96cfa7d3b3b887f88,0x5b8fc7e3f1f6dfdb7f6dfdb7ff7df7d,0x1dfadb67f2b94c7dc3fbfbfbf9a3bccc5326,0x170fd60763d9a9e460fa686c9a9e6771ec5b8a9e91b,0x77ed0d90ea9ebe9d68a11e11a41262a7613fa9dc4fea781,0xdb3724927c1f0260924924988888,0xc7ffffdbb76fc5bb76eddb24eb462f78b4fff69bdb,0x1b77f17a8e77f1535fc75ea3a5fbc54f637a9ee62a761fd4f821353e4db,0x4dc9b93e09b893e063f1f8bc5e22f117,0x622e31171bfedffc7efff0ff2ddfe5bdedd0daa1b57,0x353eaf6ee1b74970dba4249e353ec93c492609,0x499653292ea7e12521484349a1b44931111f,0x7fffdeddbbf8bdd049249249249249,0x4c444444444447fffffffffdef6ef53f6fe108,0xebc1a1b44931111fffff6eddbb76fc5ba9fc49d61,0x28412609fa64ff6666d911f0493049,0x92622ddbb7e2d9d689d68c2ac69550498,0x256a7f93fb589fd4f236cdcdcf9892620c13f,0x3f27f5400db37373a26161616161617ebf,0x56dadb5f0ba5b7a26a721249274aa8d7fe890,0x6ddb47846904926a80d50224924924d0db26a7b9,0x492609249249249d2fd686dadb5f0ba,0x2b6afdbff8f84ffc5ba1b7685503b6620c4442aaaffff,0x7f7b76efabdf511110b5410c41883060c18,0x124c444444444442aaaaaaaaaaaffff,0xffffffef7b77aa0b7]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_27 : List (List Nat) := maskRows q41W [1,0,2,3,4,5,22,9] [2399,1919,1887,3967,10111,5759,23935,10879,7551,2159,46271,46143,22463,22335,5559,3263]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_27 : LevelN true q41T 8 q41d8_27 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x4935394d4ea24927ffffffffffff9044823c2348,0x24927e4fea83126d1126d449a9f0494c9f9,0x12493f249249ffffffffffffffffffff,0xfffffffffff890b55aaa83f8d210949452e7cc2ac136a,0x6ddb4af094129474cebff4127e4932ca6594b,0x59f4da8849d9f924ffe4fffffdabf21ff1f09,0x1f8484e9084a35420d5093f3f4ad7e86e254825784a094a24d4e6,0x2592493f46bf208904784690492686e927d,0x249a1b849a9f249d935400924924927f21f,0x1b57f5ff1e24286e5a1542bc1d613a423c234824d0de253,0x8404eea79999b8dc89f1542cdc92493e0f885,0x30be3e13ff1e3c5bb42d93e3c22a8623c6aa86f83543bc1855,0x31e3ff09f1e2ddbb7e2d0aa1e49d6142092164a699,0x13bd999b407c113a2493e09f1e23591a55,0xa2162286fc47ed1c47ea7a44e2e378185aa20b111f,0x7454e962221617eabfb7ab6ab6e2150ba5,0xc55113e14ac2affeabfaa24ab6edaadbaa27111ac8,0x1858888fa711fdc4e2e37815888ff88588,0x1b7e1e9ffc2348d78ff8ffc88ffc55143f3f117f,0x32cb2fdbfce76a1f1f1f1fffcf83e3fe1292a17c5515,0x18fc2f8ff8f16eddbf16aaa2dffdabffff8ff8f1a420259,0x253fa6fefe49090930ab1e3f6ab76c27ff7a7f,0x1d04fefffbfcb2cbf6ff39dc6ff109fffff094a4a,0x7fff1fffc242432da0196d0b61b684ed00db73f1685a1e2dda0196dd51709,0x426d0b76eddbcd54e8d65ba4c7e35af16f5ab7a0909d78d6bc78,0x6a75d024b753b6812dbd84d4ef4ed75b4c26a78eea7adb1f153eadd4fdf03aaa075417c54eb,0x1b753b7c04d507f013542bc78f1e2d84dbb55bd5bf1e02427c2a9d41,0xc2aa9d4509ed2d06dd7ffabd0e0b7409edeaf5463cd7bf9b5a5,0xaaae955797b5ad5ef7be95574bad2ad0e055,0x74d4332864502e2e968706bbbbbba8307771eeee,0xad03beeee8eee97a5e7dddc912724ee05519e1e,0x73bb87ba8eff777772f777777773eeeee,0x1077677769574dd51a6d800006666356a0,0x1502e2e2b6db6de666662a9d4144509e,0xaa931a5ed7ffabdbb77f35efe6d6955551a55,0x2aaabad5ef7ba15574bad2ad06d55d79d6870ad06d5,0x1905f3ae96836e955505141c5108e442aa90c721d0e1,0x6544be7680d9048849201a81f3d51b45476f38a1147811495501855,0x5551e7a8488a1c28a8992141b51208a0dbe745475f3d4b54215748a1c354711e7,0xd51d44822411e7479fceb43856836ac82f9d430b41b64242836f9e870f9e870d06d,0x32141b6836d51e9026a8f924924aa4249249249,0x26871552026a909249255557523228ba242fe2f741,0x4a92492492492aaaaaaaaaaab791,0x19091f123791bde8715ea915e351a24c7e3f16e2f178,0x1f36b5ad2c69574620c2fffffff5faa477b76efa,0x37be8930ab1f5fadb5b6a16ba5b7a]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_28 : List (List Nat) := maskRows q41W [1,4,2,9,0,3,5] [1647,8319,1215,1023,959,9215,2047,2559,5119,5887,9343,2911,2687,2655,33919,33911]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_28 : LevelN true q41T 8 q41d8_28 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xc444444442a48888888888888858885,0x1555fffffbdbb77d5efa885888888888588,0x56221555555555557fffffffffef7b77aa497,0x275a3a28434341254c1ffcdac974db3737,0x4f9893f3f3f249a1c943935a72caed3efb69dda6d3b,0x687268d1b7d6a92b1fc8d32991fd3e5d551a91a3d523490f55472d6b5bffb5ad6a1cb6a,0x1b550e5d6b5a27e4ffffffed64bb6b1b51a1ca6a92e8eaa931,0x49fdadfffed6fd0e591fc8d0e5fc8d527fd5289191b5bf2fe591b5a872d0e5,0x646d15aad148d0e5d272354a7554aa453b55adfb55adfb5ad6fdad6b7e872daa872d0e5,0xd52bb56b5ad7ff094aaa95154b1c44ab2b5596d6949,0x1bdbb77f35efe6d6b5a7e77e7d5ad6b68fcffff36b7ed6,0x13f2756b5ac10a5d4bbad69bb5a596d6965085bb4fbeda7769,0x6d3b4bb6b25db5b56b6ad64bbad6b5ab5ad6b5b410d52d087554bb4ed69421,0xbd4a9752ea5d4bbad6b475478746960e821a65410ea9f36984347d0217a,0x6a8ea5d4ba9752eeb5ad1354009d5523d50ddaa4652e94ba747449,0x14ba974214ba10a5dd04354bf554c0214ba97421f52efa10d0e6d6c21aa63aaa6410ed2ea5d,0xa5d4bb54cd2e9d68e8a1188c4124aa93154d0eaa9a9,0x9fdac4eaa9b136e813937aa6e7cc49d1d1a1cf5494937,0x9b92487e0fde6f36d34f61fa730fc3e6f30f9b5e6f35f597,0x73cf7d6af7d1b9bd0debeb46e6fe6b937bdef17,0x1aa70b0b75da69eef39dee237bdea9c8dc456eb17,0x18511d7effbdef7bdc93a3a2492a498,0x9bd53a27f6b13aaa766e6e6f7465f1049b9b9,0x4926e4def7bed34f779cee37b8eaf7bf9bcda,0x354f3cde6d553dbde3ccaabe68aa7c303e655151f36a87479bff,0xeafe6b7409edf9af54fc9d6b5acf3e79f5e63a3a0bd6a873d526,0x3439f57b9b9b921f83f79bcdb4d3d87e9cc3f79847cdaf355401,0x1f379a24646161aaf9f5f32262216223fa8885,0xa5c8589189189189185858885586b2cb2aaadb,0x57d5dada56fffdedea2f7858c55f39b98885,0x6223fa88a1d30b55063f1f88bd02788bd5428585858,0x5623ebf5bacd456e37beb5ad2aaaea464757,0x21582b5fcd7bf9955556aa1ad0df5d48d52791d552fb8560ad7f35efe6,0x152aaa5555555355555551555515511,0x554a8de442b48f9a46f22aaab7bd0eabd544bad0ea55555,0xd0e958d468ea0c442d5458fc7e2f17858558c,0x1550c442c44447f50b0b0b0b0b10ab0bf,0x57eb759a8adc6f78d55468a7b5a83a8d1bd547aa911f,0x63f143a6f17a1d6aabad6b5a55d6bffd5eddbbf9af7,0x7cd111afd528feaa985eddbbf9af7f3697fffadd6eb71,0x2b751bfedffcdfbfef7a1d37aa9375d6a46474d57cfa91,0x1d2aa99131f591d42c15555a1d8abafacaab7,0xc8db91f348de45557eaab695f576b695bc8c8de87669b,0x2db556f9b7cdb6db6db6db7f5,0x57ee576b395c376b36fdf7df77bdedcaaae5,0x54b556abf5fafd7eaaaadb48d23f58b,0x76db16db7eb7b6dfbefbeefd]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_29 : List (List Nat) := maskRows q41W [1,0,3,2,5,4,9,20] [46399,67967,37695,13695,13631,10879,7551,2143,20671,20543,41407,41279,92223,27055,14527]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_29 : LevelN true q41T 8 q41d8_29 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x15e56aabcabf555556aaa91522faa2bb5,0x15516db55556db6db6db55556ed6,0x16dfbefbeef7bdaaaaaaaaaaaaaab6db,0x5b7efbefbbf575e6bdfcd8abe7f35fc2aa9b980b,0x575abf9a15562f43a4aadd5556eb75a1dbe6ffef7,0xdef409ef7bd54a55daa6b759aaaadd447cd7bdef7,0x1aa97ad6b4aaab699191b4dc2b056bf9af7f32f2aaf2d54c5,0xaaada646a94c8da6a98dc2b056bf9af7f32d0ee55555555555,0xaaaaade442b48da646f22ad6555596f7a1df7aa9b750d5,0x522aaa45a1dab7d5f47506f143a55498ba8dfff,0x3abdef7555d69575abe95574bad5f4ab755,0x556eb695a1e0b75badd55555757bdef7aa9d7ed554f,0x1bd476d75c7543a2f1e61b8aaa9b8ddda65bcb69770d,0x1ba4ba4b86aaaeb5ad6957569a1e143c2d370fc1fafe6a8d97bd4b6,0x7cda55d5a6878552aa1e169aa6570fc1fafe6bd539bf9aaa05a568782dd6eb7,0x155baaded369bda6aa85ef5546d37a1db7a1db7a1db554aaa9df5a7e77e7,0x1f36b5e6d79bc7fc7fff3a3e6b5b5e6d78f10be658f355545,0x21f83f79bcde6115f32ebcd5555445cb2bb4ce769f308da7569,0xd5501bdefe6b7409edf9af555bffbdff7bffcde6beafa37d5557,0x1bdcd55885587769aab554ee9ded6bdef7ffefa,0x1777e7be827f7ffff6b6b57bdef7bdef7bb72de5,0x65779cef711bdef55446fffdef7b87eb87eb87eb87ebd559,0x6f7aab57b86de770dbcee1fae1faf409e813eb5ad6af4cb6faa7cfa,0x72f484af9aaa3daa1e343c75e6bdfcdaaa075416f548b5549354096a926a878d52ba1e3a,0x6a99f9af7f35e8125522d5e878def7aa897aa937d6ee9d0f14efbbd54b11,0xdeaa6deaa75552aaa771f35efe624925051c495aa3e4d0f2,0xd55b24315570990a0b84c8555d3a21824955f082498,0xaac6bff45eddbbf8bdd049526434492508,0x921855554061143c91208904062a3720308a9b44a2d7a389,0x86395555101868968794a87201a849209101a181454790c555e,0xa04ad51f3aaabe68795560218aac2640c81d10c06168792d05c5905,0x430a185a0b9212141703143c83143ca82e48505ca0b9558a40a282e1ee41249,0x12a4866aac64b648004864aac87470924985,0x158d7fe8bdbb77f17ba0955f0824a9321aee,0x1eeeeb5fddc7bb97bba3bba5e979f7724e,0xa4e070f67770f77771ee5eeeeeeeeee,0x7bbbbbb0a9d175594b6404070e356a0,0x540b8b8adb6db799999878b24f1,0x492549743cc9252242909f6ab3113b2489,0x492aaaadb6db6db649249249,0x924925555555555555b6db6fdf7d,0xfbbf493556c93558c924a92972879924da2a1e849,0x4d0f4aace49aad0494c92555552e7fe8ba242fe2f7,0x28249254924924924955555555,0xaaaadff21ff1fbfef7a1e97aad372182c92a7f29,0x927e970924fbe9369aad4424ef523228d48c8a09,0x4a924924c2c2aaaa93791b723e246f23791,0x19091f1237910909]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_30 : List (List Nat) := maskRows q41W [1,2,0,3,4,5,20] [7263,7231,7199,3439,3375,8703,8639,34111,26495,1663,1655,1659,1247,1023,991]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_30 : LevelN true q41T 8 q41d8_30 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x249aab84964925494b92924fb43cc926879d56b,0x926ab61276492aaaba919145d1217f17ba09,0x49254924924924955555555555,0x15bc8c848f891bc8def43cef55b6e5b2d55be6df3,0xb6db6db6db6db2a7e4b949729,0x25a5c25b3e9f4ecedcaaae5556d55a5c5,0x57ebf5fafd492db48d23f58bdb6c5b,0xbf5b7eb6f6dbdfbefbeefd3479196ab4fa1b,0x2dbf581d8f654d56e297252e53e9a1e66ab79db5,0xa5c5a1e6beaed6ab82bf5faf6f7bf6879875571f49355749,0x9aac849256a901340912124d0f5aace49355aaab5926ab91,0x49aae6492aaab74485f523228f17ba092495,0x92492492492aaaaaaaaaaab7919190,0x6f7aae97aaeb7f1237913479692b9a616ab4fa436abb55770da84d43d687ad44ea8df51dea5c54db,0x4ad520355e2abc9a048434d0f5aaf46abdd57c355f4d57e0d5a048b55fd687aad5805,0x3560543687a86d5820dab07561036ac2d586ab0f43d6ac450f53a3a24ad5212426ab41,0x484d56c26f43d89bd57224926e6e37478bdd049,0xa924924aac2c2f8fdff7bdef7a0497bd575b9,0x49d68e9575690909b4ded0b42fe2f51e2fe2a6e78ebd479bf78,0x35624ad5213aab14426ac5909ab186d03726e4f826e24f8,0x11b4a84add6eb755baadc556e2ab709b42fe2f7,0x7c787796efc4b7bd0f6bd58dbdc36e9287b24b86d58eab0b74849,0x4f13563eac8124f55912492a4932ca6525d592,0x492522429090dab264d0f62495555b4c8c8a2e890,0xdfc5ee824924924924924955555,0x55555556f232123e246f237bd0f7bd594b90c1c24a9,0x1bd0f62534c9dec99cc9bd573223724f8bdd17,0x2824a924924c2c2aaf8ffef7bde8125ef7,0x6aca937b98a9fe747449827ff27f55b89b76c9,0x6dd5783a217088d41263f1f8b7178bc783ad1,0x185582498527ff27f5658db37373a8585,0x185858585b7a26acbd50226aaf9249249249,0x49249a1f155e49ab144984468a98fc7e2dc5b8,0x751e09275ffa242ddb478469049249249,0x249b57edffc7c27fe2dd0f9b42acc5b858aa0854ac2c15,0x152aa554aa952b111049888888888,0x18888888fffffbdbb77d5efa88888888888,0x63fffffffffef7b77ab33724d56024d56524936b1,0x94b95424926d1502d249a1f555e893562c929924d2583f,0x64647e9712e7fe84b92089047846904924fc94b849,0x124926acd7fffffe47f23f91fc8da92e7e412e7fc25cf84a5c,0x3ff12143ead0ab37e0ffe4305926d624996532ca5b,0x127df49b4d57b21277a4212be615609bdbb77f17,0xdd2b47484a4127e4fd2e13a4a4a08687da54825784a094a,0x8484935672a83126ab092592494ba493ed02b249,0x1a1f955f093563093bd2109452e1d250429543ed2a412bc2504a51,0x9a3cc49d202144822411e11a41249356589249,0x49a1f7212010f80875e3c4850fbb42acef8]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_31 : List (List Nat) := maskRows q41W [1,0,3,5,2,4,20] [2047,5119,5887,9343,2687,5503,3839,1119,1233983,9791,1247551,23359,23487,46271,1237823,13631]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_31 : LevelN true q41T 8 q41d8_31 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x9d1c24dc94c2027755bc99cc9bd57d1b9137,0x6a875d1e2f74126e4926e6f0b0be3f7fdef7,0xdef724f8aa164307093e62534c9dec99cc9,0x6d0aafc3e08f8f08ab3c8f1aab3f730ab1e3ff09bf8b74092df8,0x6f56809d142093a21356689373727c7850c2b8,0x6162d65855965955b55f7d55b755fd6d2bb891918,0x1d7cc8988588fea22162462462462461622ff,0x3fbdbd2861722162aa2ac2affeabfdaace6ab7,0xd5801ba8c5ef06e621623fe2223f1f88bd0248,0x317ab430b0b117bc2d54184468ea0c447e3f17,0x3178550c2e442c50e955ffd57f55c1567355bd5811,0xdd461623fa588885bdd863c3fffc5ac447c78,0x1ab447c1f022fc4b2cbe1bf1e2739f8b42ac38f8f03e11a,0xa35e3fe3c7cf83e3c784a4a85f0b1e2ad1adef7f16e8125b,0x1f17ab49ffdeffbdffe3c3253ba6eed326e8b849,0x1b84d5a5bdc98558bf8bdef7ffd862efffbddde5,0xcb2ddbbde739def56206f71b84fee13f09094abdef7,0xfff7bdee1b79d5a69dc36abad585bcef685ed0bda17f17bdef7,0x109bda17a0494092f9aaac57a4dfacf153ae811dea915027bec26ab4a76bae984d56d,0x7755c6e37ab1b7ab2971f1ad78d5efad0484ebc5efe3c54ebbd522,0x755662accf809ab37e026acef8bdfc6ae137bdef7f17bf888888,0x18d46ba35111f8fc5b8b71a8f3c46b508888,0x3ffdbb7ad15d184450a388275fab4fffffffb76eddb,0x217ad05c4223fa8b7a8b7a8884228f3a292ca2211a8,0x18f3d428ffd15142428385bb68a0e1e74547af3d4ba42390a8a0dc83108,0x15d741f3d5a8756a7f2fead54b2a1c806db496d22037ce28a8f7e7,0xd5ab40c69108fd5acff9ead6a2ddb90479d1e78fc7e2dc5b8,0x1d479ed5fb7ff3ffcffa0e16e8385070ab5d6e3541c23bb51111a8,0x623f0e0116e35191074a4ea2851c4447fff,0x7f6eddbb617ad05eb51a888ffeddbd6a2351fd45b,0x1d45bd7777775063eee3dddcbdddd140ebbba5,0xf4bcfbb92724e070f67770f751e8eeeeeee,0x7bba3bbbb9f777703bb3bba35a86ead7b,0x5b00000cccc870e01008c8c6db6db,0x73333323a1c447445ad11110e22124248,0x7d818dc440b6dc44436db6db6db,0xb88886fedbf7df7ddef7b88888888888,0xc4436dbfb7f6dfbefbeefd6db7cdb,0xf370dc36db6db6db95fdcad63ff,0x30dfdb7efbefbbdef705cae5888886da4,0x1691fd8bfb6c621c438fc7e3f1f6db,0x16dbf7df7ddfb1a8d45e223f1f8b7178888,0x310170163a8d6b5a88d47f5ad153a8b71a88,0x62235437cc18fffffffedeaddbb76e235ad6a2f7,0x3169ffed37b76ee177b85ebaf51eefdaab6117bc5a7f56c7f69,0x6ad95eddbb85dead9dc2eada058dd6e3aa1dd1f8fc5e2f117,0x311788b8c1b8dff6ff69ab6bfbd5b6fda5fe5bbfcb7,0xde87edeadbdee1b74970dba4888]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_32 : List (List Nat) := maskRows q41W [1,0,4,2,11,3,5] [20847,46463,8319,1215,1023,959,9215,2047,2559,5119,2943,2911,2655,12031,5503,3839]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_32 : LevelN true q41T 8 q41d8_32 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xc7455b8888e88a1d11111112c4b0e221242480d,0x188a1fbad6b51111fffff7b76ee177b85c4447fff,0x7ffab737b76ee177b85c444444444447ffffffff,0x7f7bdbbd5babc79e323cd01743f6223f1f89c5b8110b,0xc4405eb417a83a2b11e23fad0590b8a1bf1111f,0x3ffffe17fab776eddbb76c2edd5bc888b7017111ffdb0b68,0x7efe6d6f925cb2bffbfb57ed3fd9d68a3e49,0xa983fa1ba6d9b51d10b3f24fc9fdab5fb56bff,0x3fab59fffead7fff6b127fffcbf97ffffff68bfffdabff,0xfead8ffff4ceb47ffa667fffffffffffb55aad56ad6b5a,0x127ff27ffa1bbf36a36a3a3affffffffffffff6a,0x1ffeadefffffffffffffffffffb55aad56aab7d6a871f965,0x312caad5f9feff6b13f6ff2cbf965fb7ff7f6a,0x1fda7fbd6b5affe1296adfafe209b55bb76a0bd682f5f,0x75ffe8fcfcffff3fffffffdab5fb57ed5fd7f5f,0x6d5afbd4bf974fef556b7f47db4f5548d2e927f4376d5effd,0x1b550fefef556cbf56e75bd6b5afffffd55c0d7eae0d0ddb55aa86eeb5a,0x1d1d68ff54cd35fa7d54376d56aa1bbad6b44eaa91935658da8d0dd,0x13a3afd0ddb57ed54377faab85fab87aa1bb6aa1bb4376ae25ab108cd1aa75a,0x124ed34f611ce6118858589d68a10492b571498,0xc13ff93aab8c4dbb64847571c859d12490b2423,0x4230b0b0bd0585e79fcf97b93b4d3dde73b8eaf56cefa1,0x460456eb178d08eb5ad6b5ad6b46e6fad1,0x21642c2c2e86f50ded6a3c42c2f8ab91afebf437b5437add0ffb649,0x1d55353a3a2492a49827ff2755724db34400d0de,0x7108cb92769a7bbce771bdc4e90837249,0x9242e880d101d6b5aa203a811d05d0ee80b8511cf3f9f35e6,0x24ed34f611ce6118e82eada0585888585eaae50585eaae585d0de80b,0xad5cc50b880bfff416176eddb0b08eae693ad682ce8eb5a,0x121642c2308c2c2c2c2e35190b111f8fc4e2e3781,0x616a88c2ac695750b0ab1fd153a8585858,0xac44442c2fd57f6f56d56dc446a34aab1f,0xa709fe2dc5b81d4058eaae755cfd6b5ad7ffaa1bf6edd0df0b,0xeb417a5a672baaba1afd5bdfeaae150dfb76e86f85eb417a2aa756a,0x1fdbf85ff5fd2afc2edd0df08eae8dba1bf437d568815b8888818,0x8c18188aba51110622220c444444445b8,0x6286fc4444450e988fc44444440c44440eb5a,0x1d7ffffdbb76ed85eb417ffffffab876eddbb617ad05ffff,0x1ffffffdbb76edd5d3b6b1544174ba3a52b1437d57ff5,0x2bfaba8ab6edaadbabab111e78c85888fc7e27171,0xde05622163fa858588b616fcff7fb5bff811,0xfc2eaeb47e3e22e595fe73b50fed356d7ff11d7c2f5a,0x42f417fff8f9d10bfe82f50a17575e3f0bfb505fc2ff6a,0xdaaddbb6176aabb1ffdabfff85fed416e213fa6feff11a,0x3ad68eb4615602ff6ab76ed5ffbf3fdfeffffdb,0x32fe595fe73b8fef56dbff11d7f5affc27ffd6b5f,0x7ffb56be17fffed5a]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_33 : List (List Nat) := maskRows q41W [1,0,3,2,5,4,63] [817695,46527,46655,19071,19007,17023,16959,1007,46783,46911,2047,2943,2687,1119,7244335]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_33 : LevelN true q41T 8 q41d8_33 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x36c342398650db730ca1186508ebaf04619423b75764230cb576add5dbb55a823b76eddb,0xe6aad75ba42facd5524a04f6ea76d023b7bb5276d3b56ed8eaadbdbab74163a,0x75ad5bd533bd5ba7d7ab55ab417ad05dba9dbaaa49aab31566756aab7d6ad55c4,0x42f5a0bb76ab76ab7aaba36eae98585dab56a25b2492db,0xb6db6db6db6ccaed7995f1d1d1696,0x4b67d20361db86ad5c36e572b6db,0x291a46062ec6d8b6d83df41bb2cdb6db,0x2dbdfa0059ef7774bd6bfbba5eee5eee8ee,0x3d2f4bcfbb92724e070f67770f77771ee,0x3ddddddcfbbbbbbb8e8e8b0a0b67d20,0x13871b6c1efa0cccc6db6dbcccccc,0x25b2db6d924924fcfe0babb87d3e9,0x76764ca6525924b7efbbdb9657efbefbb,0x77bdfbb3a65555569f6af2aaf2d5dd6db7eb,0x81d8f64a92a655532ac1fdac5d5dc3e9b9,0x6e764956aaaab440d55555556aef2ab59565,0x15550d548a915545556aefa8bfbfbfbfefda2077,0x6af07adb7f2b293292e595ffdffbfdff65b,0x4b64927e492eaf09f4fa76764964b,0xbffbbffbb8e8abc5111c658588329262225,0xc4b0e221242480d818abc7110274cc45352888,0xb6dbf581d8f64c1307ff2eaf09f4db3a,0x13b888887111116e22af24443fbfbfbfefd,0xdbb75797d6db9659524b2cadb6db6db649,0xb2c92496db6db6db965949357709,0x13578493e927d24ec93b249249249,0x3efbefbbdef7efbefbbf4d8cbb1d8db6fd60,0x5eec7bdbedd8fb7b373a3b080bd9f4dc9,0x3b27665d899762f7b77f7dbef7bdee36bb8,0x76afd7eb7b6f6dee56f72efddef7eef7ea4,0x1d86fa909278b24f12492a49825d104,0x92521487d276492db6db6db6db,0x164924924924924b6dfbefbeef7b,0x76db6db7efbefbbf4d986cdbb1d849b9,0x1d1dd10533371d9129a6764927677fb4ffc3,0xcae5defc7a1de939666dd8ecffe36aabb8abc9b,0x3ba20db9cee3bd89d9daa953bb4d5e6d6ad1fffb369,0x4eb7bfeffbdedcae5dec3bd0ef7ff767dc13f,0xeeaf3c7e3e49d7cffee595ffdf877f79666fff,0xc6d6aef2fe237fa20fb9cee3bd8ebfffff7ffffff,0x1def60b2c07bbdcf61becfc0707780e0e0e0ef77bf7df7d,0xfb9bb379eec1602c0580b3ddefddef7bded3f77b,0x35783ddeeaf2fbbdd02bf477bf77b1f1af1addaedef7eef7b,0x1defddefddef7bf77eec9357a0d5e924926c4588,0x534d34d34ec4588da69ec9249357aaaf5924feaf61,0x4a757b4926d1502d2490af57b894c9aa4a4927649,0x4929924a69a698570e0e0afb4d3da69a69a69ed34d3,0x29ef69a69a7b]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_34 : List (List Nat) := maskRows q41W [1,0,3,2,4,8,5] [1983,2495,5055,9279,2879,2623,11967,1071,23647,20959,722911,8799,720223]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_34 : LevelN true q41T 8 q41d8_34 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x9a375e5e54968f96bcb4100409a6100414422d0b4288427e551f3c93a9bde2af7f951ec,0xf9524ef157c0e8e8268828406d0368129929a69a698409a6105108,0x1b42d0a2109eb49f8feaa94ebfe2af88401027680409a6102698409f80813,0x32848409ca9da14422d0abe49f8a211685a2b42884f8b444924d5f324d5f4,0x49249abea49f921155f624da224d10a2420249,0xd25b3e48f2404411269a0229044821347926492484449,0x2492494c224d308a885c848510b4f5a4c2208939008934c224d3,0x108934e42885da157dd3da69a757e2afced34d3abf557ed34c20dfd3abf9b4d3,0x3fda69cbb9534f69a69da2a05bb4d34c2bd5fd249f2b0d9a,0x366934d34d34ec0eb03b69d47d4f699d55263566b5bdec871,0xda04a69929a69a698570e0e0afb4d3da69a69a69ed34d3,0x53ded34d34f767959e3fffd5fefd5fffffffffffffffff,0xd81d6076d34f7f3fac01f3fffffffff7ff01de2d5b4d3,0xeffffffff97f2ffffffff68a816fffffdaab00ffe9ffff,0xfffffffff4fffffffffffffffffffff69a69a7b,0x1d6b5afc8c8fed1da3ffed1da3a2196ab5510c4f5a4f5580a469acc8d3b9d5603,0x1fc8d52791fd5bdb47441ad1d10cb55aa88627ad27a32354a644eab027fe9fd3,0x3ffc8fe47ff4fff4d34d34ed568ff6ab47f4ed1fd3b47f91b47f,0x32c8da3fca9daa886057ac0a9d10ca2192368a46886daad17fffffff581bfffd607,0x1f9ffeb045609fffff3582bfffffff97f2ffffffed17fff,0x1b57ff68f5ad6bffffffffffffb55aad56a4f5a4fffaa51f,0xffffa20ffb55aad56a4f5a4ffffffffffffffffffffd3,0xfffffffffffffffa76ab55aab05a7b4d3ac19b4d3ac1bb29d60e,0x1da6994d3b47b4fe9cb2fe54d34eb07ed34d3b4540b769a69857,0xd610ffff67959e3f2367d34fff4d3b03ac0eda69eff2323f,0x1def7e03bc5a1b4d3dffffffe47f23ffa69ffe9a69fd3,0x14ffb4fe9a7fda69a69eeb08857ac2415eb09857ac2815eb0a857ac2c15ed75ae4d3,0x6d75aea05b40b6816d1bba3dd4972961530ca6b74efa9f75aeb5c9a76bad7275202a5da7541ea95d59bab7d6ba815dae,0x14eaf955f74ed7269dae4eb02d60b4d3b5c9a76b936db747bdb6db,0x5b6db6db6db037636df395cacb,0x61ab570dba116e56e565b691a46062ec,0x16d8a348d3697b6c1efa0dd966db6c1efa0,0x77659b6db6dbdfa0059ef777774bd2f1e,0xf72f77477774bd2f73a07fdddc912724ee05617,0x3c3dd95863bbb847ba8f8777777777777773,0xf777703bb3bb92b495a6c2a36c1efa0cccc,0x5b6c2a307be833331b6db6f333331b,0x2dbfb6daafdfe1b7ebf5ededb6db,0x16d2928ca65694d2e2536db69494dbf7ddedb,0x2d2a5952a5959295ed619f7df7df77bdedfafd7b7b,0xfbb7a694aaaabcaabcb5869b6dfac0ec7b,0x2aaaab56fd4acaa5657f4b9f7443afefb7ddefb55,0x5555aaaaaaaaafaaaaab586d555d0f3595565,0x54aa86d61c548aa9122aa8aaad61d517f7f7f7f,0x3bf68875eb0f7adb6feafee23edb6dfafd7b,0xbdb6db6d99652db27f2cbf9656dffd,0x3ff7fbfed2befefff6dbffdb7eff7f7f7f,0xbfbffbb]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_35 : List (List Nat) := maskRows q41W [1,0,3,2,4,6,5] [6111,21087,13791,2047,2559,5823,12863,2943,2687,5439,3775,1135,16319]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_35 : LevelN true q41T 8 q41d8_35 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x18e8ac3f1d10f4d2a2221d4296fedfac0ec7b,0x306258960c44418896258874366221242480d,0x6062b104440c4552c8887fffdd10fb7efb6f61295b88,0x188888711ec4444562188876fefff7ffbac45f,0x3bf6ddbac47ebb1d8ec7636dbf581ededf6ec,0x5f6f6957be9ec22dbddfdf6fbdd624def7b1dcbb1,0x1dcaf7bd844efefb7def7bdc6d771b57ebf5b,0xef6def6dee8826e56772ef7eef7bf77bf526c37d,0xa46dbe6db7cda6e1ab570db6da4,0x1691fadedb6db6db6db6db6db09,0x6f7d361036fdf7df77bdeeb12edb6c207efbefbb,0x77bdb6db6dbdfbefbeefdcb379b4f77d849,0x4ee73b8ef758937b116232a72bdb9465dd966ec,0xedd8ec213b080ececef7bd8484eff69f84ec3b61db,0x3bdededca132bdb97c4bbd877a1de927699b0b,0x249d1f924cb299652d9f4871de59bcd9,0xeefb4a27739df623bdeeb128eecb364ec22249,0x277b4a4aded2b695bdd626def7589f7bdb6db72cb2b,0x5b6e879b6acb6d5ab6db6fd6f6db,0x5b6db6db6db6db6db6d9758a1d629,0x2cb6ffad7fdf7df77bdee59656dfadbf5b,0x5edb7bffbff7fbfefdf7df77eb6dba1b2cb8,0x5b6db6db2dd62aac56db6659656dfadb,0x1f5b7b6dedb6e596570db6e1b6db,0x16db6db6db6db6fe10843ff7df7ddef7b,0x3ff7feff7fdfbefbeefdcb379ffc6d5577158877b,0x1dce771dec5eded55aaeed358b37659b763b35a,0x7768ff68ed1fcda4eb768f768ed1eed1effbfef7bd876c3b7b,0xef6f6e5b4caf6e5b4cbbd877a1defff0e3fbac5b1f,0x63edbb3ecebe7fffb7f965fcb2fdbffbf0e,0x1fef2cde7ff1b5ac36bf88dff739dc77b1dfffb,0x75fdffffffffffd037ffe81bfffffef7fdff7fdff7b,0x5b6e59656db6db74411b6cb6dbf5b,0x17b6db6db6db6db6db6db6db,0x16fc6bc699758b9d62f65b7efbefbbdef7589b6db,0xd630758c5d632758cdbf7df7ddef7b6dbf6815b6dfb58d25,0x1965f7df7ddfadb162cb16db6db6cb,0x2eb1ad6366db2dbac6edbac70dbf5b7ecb2cadb,0x2e59656db75889b6d8b6db16db6db,0x5b6db6db09d04ebdf7df77bdeeb13efdf7df77b,0xef7efbefbbf7ddee7b0df660b2c007070707070707077bb,0x3b0ed877bbf7df7dcdd9eef79bda7eef7587bddeeb11fbb,0x3bf477bf77b10580b01602cf77bb3767bbdef7b09,0xe8275eef76bb76bb76bb7bdef7eef76bb76bbddef7bdfbb,0x77bf77bdb6db6dd407a810dbac72dbac74dbf5b,0x17eb6f6dbdb6db6db0a1b6dd63b6db,0x5b6db6dd2c46db6db6dbd6b5af7df7d,0xef7bdfbefbeef7bdfbefbeefd]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_36 : List (List Nat) := maskRows q41W [6,1,0,3,4,2] [11839,7423,10495,11775,4415,11647,3071,17151,10559,6911,17215,4607,1023]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_36 : LevelN true q41T 8 q41d8_36 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x2db6db6db697b6db6db6db6db,0x347c5b6db6db6c0dd8db65cae565b,0x5d35e6dd3f16dfadb036ec6ded1a4681efa0,0xeecb360f7d06ecb37bf400b3d6db6dba86750d1b,0x1758f1b758f5b7eb6fd6dedb7b6db6db,0x16966db6db6db6db74b15b6db6db,0xb68d235efbefbbdef7efbefbbdef7efbefbbf5b,0x5b6db6db0a8db6eb1f36db6db6d9,0x2e572b2dbac7edbac80db7ed02b6db056416db,0x1b2b2136deeb21b747c9b6db6db6c0dd8db,0xa5692b40f7d06ecb360f7d06ecb37bf400b3d6db,0x16db6db758a2b14b7443db7eb6fd6dedb7b,0x2db6db7f6eb2236db6dbf5bdb6db,0x16db6db6db6ffad7fdf7df77bdeffeffd,0x3fdff7efbefbbf5b6d292e25c6eb22369559152a887d6457eb,0xfaf6f6f4d29842c3cda5535e6c3d5919fac0ec7b4a,0x421aa5a95aab809452a54a2952a57bed10ed84a56db7443bdf7df421,0x1d843591c3d59237443ab24d10eac95efbed10ef6815a5510eded2ab2584d64cdef7ed10e0e,0xd64df5b6db6db6dd62aac56dd10e6dfadbf5b,0x2f6dbdb6db76b36db75939b6db6db,0x16db6db6db6f410843af7df7ddef7bf7df7d,0xef7bdfbefbeefd758edb758f92a8875645fffeda556456eb273,0x6887fafda21ef7593dd650db61eaca2dfe9f8bd34a61e7f7eb,0x81d8f7f2952fe54a2dbfd10ff7dffb6aa21ffd84d652fd653,0x77bfeaa97257eae0a57bed10fd84a56ffefbff6d5f0f5654fd655defd,0x6887875656f5b6db6eb2bb6dbacb0dd62eac5edb75966b2d3,0x2dbacb75971b6fda056db7ed65d6f6db6da6db,0xb6db7eb7b6db6db6db6db6db,0x2df8d78d7befbeef7bdd65edfbefbeef7bdfbefbeefd,0x16dbdec227bdbdd64f7ebf5bdb7bdef7b763,0x363b1d8fd607b7b6f7637bda5692b495efa1db,0x77597f7bdecee5d9dca1defa1dbdef7bdeeb25eeb29ef7b,0x3eef7bf77bf7dd877beb6db6db6db6dd635,0x358d9b75981b75985b7eb6fd6f6db6d840db,0x16eb2836db6db7b6db6db6db6db,0xb613a09d7befbeef7bdd662dfbefbeef7bdfbefbeefd,0x2db7bda7bdedededefd7e8737bdb7b763,0x1b1bdd8def6ec763f581edef6772ecee54a,0x3a4ad257be876f7598f7bdef7bacc9bdeeb32ef7eefda057efbb,0xec3ab3336c3bdf43b7bdef7eef7bf77bdececd5f63b,0x4ef7bdef7bdef7bdef649b0b24926cb2c,0x1b2cb2cb37bdec92493599eb34124d669acd4493ed02b,0x92487566b2764924924ec9243838383b7b,0x3bdef7bdef7bb37604840106c27613b0ed876f7597f7bacc7b,0xb09976fc4a7cac366acd581d6076eca90366ea6fd8ed347dec,0x17e2b361d1d10e36813b277bdef7690e0eb4eed369df8,0x1acdb69aa6369ab73e2b376c3a88287566fdf8a20a1deda14443c7a49]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_37 : List (List Nat) := maskRows q41W [1,0,2,4,3,6,5] [2495,5055,9279,2879,2623,11967,1079,26591,34527,12383,12367,11359,11343,15327]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_37 : LevelN true q41T 8 q41d8_37 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x24d670abda49ace24964924d67224d67324fa49,0x6888934417766ec2111da56d2b695b4add65edeeb316c926c,0x28b11622c46ecb364924924924eed21c1d69,0xeed369dec3a889075674dedee5dbdcbbdef7bda7bdef7b,0xef7bdef7bdef6f7bb2b3aef7bdbacedbdd105def759df7b,0x3bacf1bdef7ed02bdfbbd875679249b2c3659659659659b,0x3bb37bd9d1d10e21c4ef64ec3838383b7bdef7b,0x77bdef7bdefffffdef7b7fdff7bfef7bdef7b,0x3bb2cb2cfbdd9b7fdfecb3f659659bdef7f3bacf5b,0x9feffaf1ff01de03b7bdeffba20ffdef7ed02bffbbd87567b,0x3bdefe1df0edd67cdff7bdef7bdef7bb3765a3b4768f610d647,0x1d87ab2a6c3b61dbdef7b769ac97b769acfb66acd5810d81eb03ac,0x876ecb3763b4d364b187ab3f6821aa5e10eaae15a4383ad3bb4da77a369,0x6a98da4eab3fda4383ad3bacf9bb4d680def7bdec3a883075681dda6883077b69,0x3444c3bdb4d107ad01f769ad05faca7b7f61ead07fa7b763f9d5684fd5b9d1,0x1fef7fa20e1deffdb55114b4d680a20dbb3767ffff87ab246ff595761db,0x10edef7bb3566be1eb3f607581dbb2cdff554c35fab87690e0e,0xda7769b4efe1dfb57f769ad01bad0bbd8751070ead0dbdbdef75a1f7b,0x77b75a236f766f7b7b3bad13bdecef7441b7bdefda057b,0x1f77b0ead15bdef7bdef7b4f7bdef7bdef7bdeecb2c,0x6cb2cb2cb2cb2cdef7bf010f8d780ef01dbdef61c1c1c1db,0xef7bdd685def7bdef7b0e0edd81c1d6568b0ead181d5a343ab470707502b,0x6815eecdd96bad7502ddd64ddd656def7bb28fcd94b1aca6cd653f2dd966ea855533,0x35676ae26eb37d674deeb40d686d93984888e66666664e73,0x662222224e5af2738e8e8a757a0eec33331,0x235a3c447231717231e4b92e39ce692692731,0x11111111da69ee739cc4446739cc4446c11,0x444444447bbad7f771eee5eee8eee97a5,0x3cfbb92724e988888888f77771eeeeee,0x7bbbbb8444444e8e8babd25b33331111,0xb6dce7398888ce73988888888889d61,0xae2aaaad3f45e555e5ad2189e6e739cc44449,0x155256ae292aa4ac14eaf51dd6673333111111,0x4576aaa9aaacd5566aa22222222ad655,0x32aaacd522a455111111119ce731111111,0x1111347ef0e2ad691c4f3739ce6222254d5c529d5eb,0x13bacd066662223b54d66b3511119ce73111,0x222222231d15a4a223898588244462225,0x62587110921244c44444444eb0c4453678c,0x3119fcfce739888893154d09883ff9fd66933,0x1331111888fc447e2227111311111111,0x19ce7311111111118ad27186a9a418fc7e2713,0x2222268fe61cfe6e739cc4444feaf61dd66a3333,0x2222339ce62222222222f9b6df12e5,0xb94970d5ab81119ce6926927311194651,0x896cb6db6db6dce73988889d1d1,0x4b4c96ccccc4445b69b4db9ce73111,0x119ce739ce7311111111111111]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_38 : List (List Nat) := maskRows q41W [1,0,3,4,5,2,14] [15279,15415,9183,2967583,19199,19135,8447,19583,8959,8895,2559,2527,5887,12927,2943,2687,17151]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_38 : LevelN true q41T 8 q41d8_38 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x2db65395ca5a6d39ce731111347f5974da5d3f5,0x19ce731111354d8d5c6333311119ce73111111,0x8888ce73999ccce739ce73988a4148268ff61,0x729b5653f6c4f3622226a9b9ab8e53abdc7759ac444769a7b,0x11111111111ad1e22249388c46279b9ce73,0x71188112222222222222222222235a52b4a9,0x9249249249111da69ee739cfc6b5e273,0x19cf7b4f7b4e739cf37bc1d8ef69ef7bdef7b1,0x1119ce7311b04472ccb32ccb3379b9ce7311,0x8442222222232ca3288888888a5692b5bda7b,0x3bdce739ef7bda7b9ce739ce73cc22272f9a,0x1c4f379939cf24d6961cca31670473c5076f1996649c,0x1ca9099997ad2fd9d9e2cccf1999e35af0ec766649,0x824833c7777770f0f1eee5eee8eee97a5,0x79f7772449c93b815a6387bb2821f7770f751ffee,0xf7777777773eeeee07776777778d78d3,0x5d5ef6d80000666636d80000666636db,0x2dbccccccf1e2e8cbd697c45e90df8bf95a5197ccc,0xe665ef7bdef7bd97b2d3b4f69def79379379de77,0x6f7bd201ccecccf2a93997cbe279bc9ce4e6524ccb852,0xe78ccececcbd699f2b332f9997bdeeec766649,0x824832f7b9113e2f7d6d34f779cee811ba09,0x11ccef1e02426f745ea42dd188bd21bcbd699f1e1188ccc,0x1f1ad78b026cf1e3c789368494211486c2920a07073911a,0x1542ea2c6132a25b1a0364a49292403707c508f41c1c,0x28a40194975188c46542bb32ca8a5941da4e49a0ed99520b2a5e62348,0x1d581357c116566c44993219e11960484d941da4c9a0ed9ad65926c,0x43b2cb3324d076935a6b0f91c11137372530809dd69b,0x99998dee397c41222222222237b8def7,0xdc6f71da7b4c6634456635a706739cc9ad3a49111,0x9249249249222290927caf745a50948,0x1bce77f17ba09249249249111b4dd2af7,0x673bdef7bde73bf8ad3d7bd6254abcef3cb337bb2cdb,0xd8ec3e476106f7bb4ef7bda7bdee73b8ef631b8,0xeef5a7e371bf15a82fbdee161777dedcb795edcbb,0x3b0ef43bddda72cde1f2d9da7bdee73b8ef62bb5,0x3fbfd76bfbfecdbb1d8106f7bbef7bdeefb858,0x55cae5deefedfdddee397cd65f357d6ad2237,0x22226f5a86e757ad449a623718bd6a3585ba88effb,0x7fb4f69cc688b08ce739ce7398dc6f7bd0dabaa95,0x13788cd5f0df55a92f735a944769a7b9ce73b8c1,0x95bac5e2f7a1ed71cbe6afad5a446e2229a637,0x4462f0b0b7ad4dbfefe2339ce637cbe78bf8f17,0x6fe0891bf8f1e3c5ef7f17bdf69a7bbce771b91,0x37badef7bd6a78bc5fc7effbdef7bdef7]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_39 : List (List Nat) := maskRows q41W [1,0,3,5,2,4,14,18] [34111,37759,41599,31103,31039,7551,53375,53311,27519,2143,15807,15679,42431,42303,27839,27711]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_39 : LevelN true q41T 8 q41d8_39 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x7c6b5e23a2b54474444447ffffdeddbbf8bdfc41,0x6060c0c45538888ffffffd66dbdbb77f17bf88888,0xc44b12c38884909203606286d41818888888,0x1888ad47111ffffffffff7bdbbd6a9bdf5abdf597c,0x1f3ead3abdefe6beaf5a8af7ad4f75badef6991bc8ed3da77,0x37bdef7bcef3bdef7aa737bc679ef97d56a4bdf69a7b,0x1bce77bdead9deeb7d6af7d6ad3abdee1778bc5ef7,0xd6aab4feffbdef7bdef7cd5f0889bdf774c204efb,0xd6abbde739def5ab06e46f78bf8f17bf8bf8f1e3c5ef7,0x1f17bdeeb75bdeb557891bc8def7bdef7baf2d6ad555,0x1e52a2a2a55555556595655575ab95555224,0x5522a86d6af515a1eca547c6b5e1555752323ab8560ad7,0x1f17bf855555ab91e246af8c884d66eb856f17f17bf8555555,0x1555555ad4cb7910ad23e246f237bd117bd6b0be27bc3b4d3,0x1deca7b4f6988ce739ec5932a72bdb95396c1,0x1763b13d88dc44769feffb8ec45edcae54e5,0x1119ce731b8459666ecdbb1d8448f8def7e37b,0xef77d6fc5a6d3e37bdce771d91da72eefbdeee103,0x3b7bdefc7a1deefc569e6db6db7cdbe6db,0x2db6db6db7e35e34e562e562d840db,0x1f7df7ddef7bad3db70d5c356dbf7df7ddef7b,0x5b6db48d23f5caf6cb95b6dfadedb,0x5fbefbeefdcb379b4d3ddf77def739df7bac49b4e5,0x366dd8ec09def77def7bbdef7bef6f6f7bb841b,0x1ddfdbfbbbd6259ce739ce739ce739ce739cc6633,0x6734939cd2679678cbe6b13cd88d483111ccbd21cc,0x39e2b4d78bdf5b4eaf927bacde22235a704444769a7b111,0x237ad537aa9b7ab757ad602223bda69ef69a6235a709249,0xe1ce24e8e89a2315ac49b2b59192640f9569d249f2,0x517bdee248eaf746d34f779cee37b89249,0x73cbca43c8924a309ca61e8c453f9cb32cca0bd2724d05e,0x732a43654bdc228b5f9c475085d2a22c689688c4b63,0x640364a4929101b8280a5e541cf04e8e8d118abe66cace264990,0x13e55a74e56b3b288c5118b282f4993417b35acb24d81d95ad2cb2b5ae649,0x1a0bd26b5b61ca0bc7bb09249d1d13656b725b20,0x4c9384892397c46279bc9ce48e609388,0xe49cc24939966677770f5afeee1eee5e,0x7ba3bba5e979f7724e49c0e1eceee1eee,0x7b8f777753faeeeeeeeee07767771d1d1,0x1757d0b6404070e36d80000666636db,0x5b7999998747449249373782646b5c1,0x4eab5c9b9b9bdd197c4122449249b937,0x6f7bed34f779cee37b8eaf7b9d68aaaaad3fb5,0xf2aaf2d6bad48c8eae1582b5fcd7bf98952548aa9,0x8ac191abea7559c885637373e624aaaaad1195555,0xaaaad6bb556b2acaaaa1aa91522aa8aaad0ed51,0x1bc885691f348de46f7a2337ad797]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_40 : List (List Nat) := maskRows q41W [1,0,3,4,18,5,2] [15743,15727,21343,5375,5343,5359,5327,5055,5887,12927,2943,2687,5439,3839,3775]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_40 : LevelN true q41T 8 q41d8_40 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x9d1d126ea49b9249ffc9d56bd373737,0x397c45d0244924926e4ed34f779cee37,0x371bdef7d5ef73ad18e8ad7d1d11114dc2223ff,0x7ffbdbb770bbdc2c8c29188260983ff9fd673,0x9b66e6e42c931112c4b0e221242480d818,0x687ec440c444444445b88ad7f111ffffffffff7,0x37b77ad81724d6b124d6b724926b5c127e484544109,0x9b4449a2344840493e57ba2d29a68ba242e9dee99,0x124924924924924a7694d3bdef7ba77,0x374ee112720112698449a611269de88d5eb60a66c2c93a3a,0x2772924ec22249f4871de599bdd966c489,0x249249deee95bddd2b64ee73bec477bdd6251,0x3b4addf7bad85bdeeb61ef7b24d6b224b24926b5c9,0x935af4908a524fa49a2084d69b249b2f6237659b,0x6c4597dd966c9249249249249277b,0x6e95bbdef7ddefbda56efbad85bdd6c4deef4412f5b1765b,0x12db6f9b7cdb6db6db6db6d9,0x1d1d1172917292c2225b3e9f4ecedc3,0xab86adb089844dfbefbeef7bd925b691a4,0xbf5caf6db95b7eb6fd6dedb7bf7df7d,0xefd34809974dc9d3fc6db7eb03b1ecd53b3572484529,0x5ca7d34410d69b3b75b1ab63ba209efb441375b22b64edfafd7b7b,0x1dfb44103ab657a246b4a935acc9222249249249,0x2491111111122222222235b2c4444449,0x1271188c4f3739ce64924924924ed3,0x53dce739ce739bb2c7bd98369dd6cc3b3b8885,0x2b0ed32cb2edb0ef7d0eb4ef2ccdeec3e476116f769,0x77bda7bdee73b8ef637def7bbef7bdd6cddeca9,0x37ffcfced55d963dee1561de5965db77f7d,0x1bdf7966f0f96ced3def739dc77b108b7bbef7b,0xeefbdef7bcd5f0462eaab78ad7fbbfed1fefbad913,0x19ce771306eaa54def43f72f88beb5691b889,0x37373abd6ce4d311b8888df69ed3119ce731b9,0xc1bde876953788cd5f0462eb5aed6f11bbffff,0x37dd6c99ce73b8e22f86faad9f7b9223b4d3dce73,0x33b88defad5a46e229a637111b88cc6b6867956b44a,0x34a4b04452b495a1ada23b4c229654e5dd6c29ce73cf2c4ac,0x759a1111c4f3739ce695a4ad08d6d2111da61127b,0x3589a739cc44444769a7b9ce731108844444673,0x19ce732ca72ca65976dbb2c623fbdfed3965,0x32edb9ce73b8e27bc3b4d3dec9da7b4c4673,0x673d88d960a7b111b88ed31bdc444762233,0x4688dcc6b698ed308a59539775896cf2ad6b7a5276088def7bed3,0x2114a9cbbad8779cefb4f69ed34eb6a6eb12a69ed3da6223b,0x19cd3b3cac4ab2f66b69a7bb273ba55efada61127bac4f7,0xce77dd6cd4d308b779cefb9cd3]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_41 : List (List Nat) := maskRows q41W [0,3,5,2,1,4] [969695,3327,3311,2495,2479,11903,13439,17343,5215,23551,23615,2301631,6271,10714623]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_41 : LevelN true q41T 8 q41d8_41 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xce734934939e67956b6bd294cc111bd4fdbd6bcbd594bd6c0ded3,0x35b053b5c9a7bad8bbad9435a706739ce739ce739ce739ce73,0x8cc73cb3c65f3589e6c4447c5efada757dd3dd6741,0x446b4e088ed34f622235b4044446b698888e665203c,0x1cca52b9994ddb3329ff66627999b9ce739ce73111,0x2222239d814b330e462e2e463c9725c73,0x673493493988888888a348d6d3abf09eec9ce731,0x444769a7b9ce7311119ce731111111111c,0x1adab94a572b6b656d7c4f3739ce622235432a9e559eab95b4eafca7baceb3,0x339cc444769a7b9ce7311119ce731111111,0x2222223ddd41abbb8f772f7747774bd2f3,0x3ddc939274c44784444447bba90277752c7eee,0x34ddfbba9fff773eee7ddd3eee9888f0d487111,0x4475ad69babf4db9ce7311116db9ce7311,0x88ce7398888888888f5496ea58fd5b63ab6cf3e7d3,0x7a623521c446a86d53dab3f572da757ed3759da739cc4445a69b,0x6739cc4446739cc4444444447359a5555,0x15e555e5adb589e6e739cc444555556ae62955,0x152b43bb69d5fc4f759de739cc4444445555535555,0x544444455acab2aaacd522a4551111111,0x2339ce622222222231d15b6e3a23359a888,0xc67f3f39ce6222306287444411118889625,0x30e22124248988888888c4553e888ffffffd678,0x339ce6222311f88888881111119ce7311,0x1111111117cdbe6db6db6db6e73,0x33988b11172b4db72b86ad5c088ce73,0x14934939888ca328884e8274da6db9ce73111,0x11ad962db69b9ce7311119ce73111111111,0x4446739cf2902e52c8ca6f39500313cd8888ce739ce73,0x339ce7311482906a87d53fab41573769d5fd4f759e4444769a7b1,0x111111116db886e22221b6db6db,0x16db6e24646197489196db0f9b60f7d06ec,0x1b3712b5895f43871ec022c8db6e856395b,0x195ab6d2348c0c5d8db16db6dbdfa0,0x4167bdddddd5b73bb8f4bcbddd2f774bd2f3,0xf7724e49c0e1eceee1eeeeeeeee8eeee,0x79f7777777448c8c3614db60f7d0666643,0x61c7b008c8c6db6dbcccccc6e1b8,0x16db6e222462222221fdb7bdc444898,0x175b763d8f6371b962588710ff2cb2b55f7df7d,0x1def7b7ffbf76df937e5122e1f48d2247de55b79d42d,0xb76b37eb03b1ee22464622221bfdadf758a1d629,0x1a239efb44737bf2f2dee2591589644c7ed6875b763d891891,0xc6dbfdad2cbf95d6df5a2381bea4f524886ec646b4ff956e0d8b,0x1a239f7fb59fed675b87fbf688e0756e2f5b6e22462d696225,0x15fcb2cadbf7df7ddef7b6e1b86cc19188,0xc443fb6f7b88871ec7b1b8dc3887ffb,0xfbb]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_42 : List (List Nat) := maskRows q41W [1,0,3,2,4,5,44] [26943,12895,47295,47423,2943,3807,1135,47551,47679,23871,34751,47807,47935]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_42 : LevelN true q41T 8 q41d8_42 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x13c6b71927892652a4994926594ca4b,0x1a1e649485210d226b721244925989170db,0x2dfac0ec7b2493049249649249,0x24ee3f0e3d8918918dbfbfbfbfefda23a1d5b97d5,0x2aaaad57eaab2cb2a49659555557eabf555,0xb6dc444444436db6dc456dd8888888,0x1f7df7ddef7b965962222222222222223df7d,0xfbbf5d8ec8b1c36dbf581ededf6ec7db,0xee246461fed1fdeefefb7def7bd9dd69fd9dee3fb,0xc6dc7b12311b88dc4bb189762fefedfdb,0x1fb7f95afe5dfbbdefddefd49b0df524444743,0x6223a0c456e6adcf11106b74444443888490923d,0x188db6dc44436db6db6dc44437f,0xb6fdf7df77bdee21c444444444436db,0x16dfbefbeefd8b3237f6ab6448c8c2c7f7a55,0x75109c2c4e24477030a9c2c44442c2efff,0x1db9565555977bb6abec436db6dd6e96db,0x162c5ab16dab56db6dfb2cb2b6db,0xb6db6db6db6db6eb70b6ff7bffdf7d,0x1f77bdeeb66ee59656db62db6c7feffdfeffb,0x3efbefbbf4165800e0e0e0ef77b9ec37d9db0e0eb7eef7b,0x21defbefa0b0167b9bb379eec1602cf77bdd9eef7b,0xefddeeb716eb72fbbb7ad5bf776bb7eef7bdef7b4fddefd,0x23bdfbbd8eed76f7bf77bdef7eef7eef6aaadb,0x16d5555b6db6db6db6cbfb6cb,0x1e5956570db95cae1b691a47f62fedb,0x11faafdbfb6c1efa0dd966dab5fafd7ebf,0x2adb6db7bf400b3deeeeeeadd5ddc7bba5,0x7a5e8eee97a5e7dddc912724ee056ebe1ecee,0x3c3dddddcbdddddddcfbbbbbbbbeabf,0x16fedb07be833331b57f5fafd71715b,0x5b6dbcccccc7e4fc9f7fefbf5bb1aafdb,0x5b7eb03b1ed557eaaabf6ffffbac54eb15dabd,0xfb6adf9796fe565597f0dfff2cbf95fe3e1bf49f,0x527fff1ffff5bb7e2febffafd7ebf5fabfbfb,0xfdff7eda83ab777a78d6ef3c4924b55fb6db,0x1f581d8f64924ca65304932ca6525d0d9,0x49290a421a44d6f024892a4924924b,0x924924b5fafd7ebf5fabfbfbfbfefd,0x36a0eade3ebb1d8d57edb6fd607b7b7dffbe,0x1fefeabf7fffdeefefb7def7bf9fffe7fb7f,0x15fffff5fafd7eabf55f8acbf1595fdfdb,0xfdbfb7f95c7e5dfbbdefdfefe93fffa45555,0xf2b555e52b5bc9554aaaaab55548a917d5,0x2bf6db55556db6db6db55556ed1b,0x2dfbefbeef7bdaaaaaab5555555556db,0xb6dfbefbeefd]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_43 : List (List Nat) := maskRows q41W [1,0,3,5,2,4,21] [828959,27071,27199,27327,48063,48191,15775,9327,24063,23999,9087,9023,24191,24127]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_43 : LevelN true q41T 8 q41d8_43 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x1f77b9ec37d982cb0170eb875ef7bfbbdfbefbefb9b,0x1b3ddef3ddeeb777bbdd6f1ded3f77bf477bf77b10580,0x1b01602cf77bf77bdeed57bdabdddaedfbbdef7bf77b,0xef76bb7bdef7eefdde666652cb88cc88111ccc,0x3939ce622222317bc61ca44d87337fabfdfdd93,0x67398888c462c46747e3f13898888e3c,0xcb92e39ce69269273111111119ce7311111,0x444444447bbab79f771eee5eee8eee97a5,0x3cfbb92724e988888888f777752cceeeee8,0x1eeeeeeee1111118bde1babfedb9ce7311,0x111870e271311119ce731111111111cf2,0x73c45f233af489b3bc56f4cfe6e739cc444622f7,0xc4088eff5803fbacf539ce6222223117588b98,0x7f1f89c4c4444476ff2fe5db9ce692692731,0x44444446739cc4444444444f1adea49e1,0x22249524c124cb2994975bd89290a433,0x22222222249317c8cfe6e739cc44449,0x926092492491111118fc7e271311,0x446739cc4444444445f36dbe65fdb,0xb310e572c4088ce734934939888ca3288b,0x5b70dc36dce7398888c7ff0dfdb73,0xce73111188710e271311119ce7311111,0x111111119ce739ce7389ce2739cc4520a41c,0xd228ca59b14df7233f9b11118aa85568637fac03fdd67b11118,0x3f8f88888888e6b34222311119fcfce73,0x33555511118888ffffffd67c9ce735555118,0x888888888888ad6f7888888881119ce735,0x2aaaaaaaab9acd408c67f379939cf24d6f81,0x7207168586b1572cc9398aabcbd8bad59a55,0xe96c5c55556ab6664955062f7777756f9ee,0xf1eee1e1e8eee97a5e7dddc912724ee056fa,0x787b3bb87ba914f77772f77777773eeee,0xf03bb3bbb4aba6eb0136c000033331ab5,0x40a05c5c56db6dbcccccc55d6b5a81,0x231bfff779cee3781c5ed07956d369bdef7c55,0xaaaaaeb41e42ae9688f2e2aaad8ab447a85807a8582ac9,0x21e555541456fb4522c414428a8e758e88f4a896c68,0x86c9492524806e087a85c223071148ab292fa3155551950bec,0x1cb2a2ae50b09392685866548cca97d885aa86baaba16511eac068b2b3f224c9,0x3219a4658b447968582c95c50f2d926c0ecb2ccc9342c24d6fc,0xe66b35a5542ac2888ea286fef5fb47fd6eb7ede73,0x371bc0e968772aaaeb5abdd554a9d284af855,0x2aba554aa23faa23eab21a53c6b7f1e249274aa8,0x3a42522411208f08d2092492224498249,0xcb2994975bfc9290a421a44d0da24892549,0x49249249249ad4249d2a52d11f5905f0ba5,0x1a23e952095e128252bc48511fb42b8078]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_44 : List (List Nat) := maskRows q41W [1,0,3,5,4,2,21,19] [34431,34367,255,223,7551,69759,69695,2159,25279,25151,54975,54847,22975,22847,34751]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_44 : LevelN true q41T 8 q41d8_44 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x1cd6b15751437c544637ffeef39dc6f03a53a,0xaae955575ad5efa5555555a240a16aaaba55,0x1a24143bb543b95423d2ebb55c07548b35caaba85151d1d3,0x344825a2412e9d0ee0d08d20469287706858ea87eea02c75ad6b4aba,0xea8905120d50ee08c23a1dc17ad05e955575aa24158128906ab3fd0ee08c23a1dc17a,0x35a8b55b382f4b448168772846a16ba5a1dc1184743b82e890682c2c23a1dc11d7020b,0xc07a32351a1118fc7e27131bdc71543cb1f,0x6d237b8e9574b02222222223ff8fd57e33,0x236e635c0c66ab388888888111888888881,0x111481ed07b51111fffff79ceeaaab10b111f,0xfffffd680bce7755558858888888111fce7f,0x2aaaaaaab89ef369ed38daaaee13119ce73,0x7e2e225595aaca9cb60bb1d97d27b1b84defa,0x3bda7b4c47e2223f117b72b953966344844673,0x19cc7f9666f76355b175b9191dc8ef4aba8151,0x31b4c55576abb555555dce7223b81facbb91,0x77b555555fef61cabefd5b6daab7cdb,0x3cdb6db6db6db7f55fb2eb8232db,0xbb46dbf7df7ddef7b72a8b172b516aadb,0xaafd7ebf5faaaab6d2348fd72bdb872b,0x5b6fd6f6dbf7df7ddfb39ce739ce739ce73,0x339ce73198ce734939cd266b3597c0f6279b11,0x44732f4e87303d5bf357aa897d55d1da758153dd6811111d5700bd54d,0x37ab29aae05b4d34d3d8888d703111111111ded34f7b,0x29a6235c0e222223233a3508888fc7e24c5b8,0x21e8888bdef7d0634181881fffff0f5eb82cedce771,0x2b71d47c3df8888cb61e888c46222119119f,0x396650a29392685166548dca97f8828a45e8ae0c830285ce81,0xd8ff2fe5b1c857070dae1125249a1449122037050a1ea15f831a,0x3551911574acfd606fd95a0d1264c8669191f8fc498b701e8c,0x6cfd9fcfd9992685149ae13919428a3bb2222351a88,0x31f870089319119acd0c40e7f3f939c91c,0xa8c4649ccd47ecfc444666777777570aeee,0x278797bb87bba5e979f7724e49c0e1ece,0x3dc3ddddddddd1ddddddddc0eeceee8,0xeb50dd6076d8000066664387008046463,0x16db6de6666646a35111111a8d1888,0x7f1f8b716e35ad6063031111a888fffffd5ef7,0x371d450e98811fffffbce7715b8fe2223cd6f5a,0x3aa45bad52d0d76a917ebb55c2e35a8d7ffaa1d16edd0e8f36b5e68,0x31111ad446bf5823f5827ffd5684a1d143a2ddba1d143a3cdaad49aad9fe68,0x11d2e8c0e9fe5fcba743a036da4b69287406f9874baa1dbe6,0x231f8fc5b8b71a8f35abf6ffe6febfe6b743a03f570cb7088,0x3a8d50e88275111111f8fc5b8b71ac0c60635a8,0xc0ea2874c408fffffff5fae1b7b739cf57ae1c37518,0x75111fffffabdef7fc44478b7a]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_45 : List (List Nat) := maskRows q41W [1,0,3,5,2,4,19] [17343,48319,12015,3839,1119,27583,27711,21439,48447,17471,17463,15903,35007]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_45 : LevelN true q41T 8 q41d8_45 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x9e35c3cf124d22e24c2351affd1216eda3c2348,0x924892a492224932ca6525d710249,0x14890a42436b8891343d892249249824feb051,0x4924926891135a94931f8fc5b8b71a8f16afdb,0x1ff8f84ffc5ba245685712b6db70dc3e6df36db,0xb6db6db6e3ff865fd96dbfb6fd,0x1f7df77bdee05cae058b9621b886e3f1f,0x18fc7e221b691a47f72bfb572b6dbfb,0xbfb6fdf7df77e8c0d6f7888888881118888,0x31110222222222302222222222239ac,0xea22233f9f9ce738888ffffffd6859ce73888,0xc44444e739c38fcb2c4b2ab5767dff5f091,0x8bfcb2cbf6e739cfe389ef369ed38daa6bf8,0x18119ce73f8d837fff637fffff4c7e223f11,0x22339cd24d24e7981eae137a7b9997a9fbaae197ab75aae24223b,0x3b4d34d3dec6b818ce739ce739ce739ce739ce633,0x8e6b3597cb789e6c46a47088dbbd549bdbaba7b4eb05a7b,0xd6861111ada03b4d34d3d888d7031111111111ccc,0x3994b4b1555733332739cc4444470e5231ccc,0x27395557231e4b92e39ce6926927311111,0x44450abada758313dd939ce62223b54d66b351,0x4446739cc4444444444447bbab89f771ee,0x797bba3bba5e979f7724e49d311111111,0x3ddddd4b4fb97bbbbbbbbbb84444474aba,0x5bac1adb9ce7311116ad66b3511119ce73,0x8888888888e6796678cef2a4639de2b8a62aeb13,0x39b9ce731111111f0aaabada758393dd6899ce731,0x222223e0aaaaea36d3ae2b2ca9cbbae2ceb444e73493,0x524e622222223b54d66b351111119ce731,0x11111111113c6b8b9e249270e2aa313c,0x7739ce6222222249524c124cb29949,0x2eb8c125214866222222224a9249249,0x2492222223b54d66b3511119ce731111,0x11111116db7cdbe6daab6db6db,0x339ce62222cb4d96feabf6da6d36e73,0x673111172aaaab94446739a49a49cc44651,0xca22daab4d566b3511119ce739ce73111,0x444444444445d23374b51b6daad4019ce73111,0x8b4eb8ca6eb44551255aba939ce62222d5539ce73111,0x23359a8888888888e5234ca5ab39ce78ab500b13c,0x1d8888ce739d51355ababb4eb0827bad1422233559ce73,0xcc4520a41daa6a22222222db6e96bb6db,0xb6db1119ce731111114691a6c3fb6d9,0x5d23565b9ce7311116db70d5c359ce73,0x111116dcadb96739cc4446739a49a49cc65,0x4444465111111]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_46 : List (List Nat) := maskRows q41W [1,0,5,2,4,3] [17599,8831,24319,5311,5279,3711,3679,5807,24383,24447,6399,17663,17727]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_46 : LevelN true q41T 8 q41d8_46 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0x2223ddd5c6bbb8f772f7747774bd2f3eee,0x149c93a6328f08888cb2f777752d8eeeeeeee,0x3cfbbb8447844475ad69b0cedb9ce7311,0x445b6e739cc4446739cc4444444445b,0xf937e1e9e9b6df7952357de2b8dce73988d493111,0x1f1af1a6d30813758b9d62f1119ce7311111ada422d3,0x29bf11a5d47859ce7311116d3942095bae389cb3,0x6739ce622222339cd24d24e6232ca2235b48465,0x4444444f1ae3a49e11124a92609265,0x653292e8821252148663288888ca492cb,0x50d0db739ce6222249249249649,0x24444445a69b9ce7311119ce731111111,0x11117a7a56aaaab5011b6d7955796b8f4e73,0x3311115aa2aaaaab575dfed1fdd63052aaa56b8fce73,0x198888ab5554d5444566aab355111111,0x11156b2aaacb39ce62222b3548a91546511,0x111194444445d23774b65b6daad7209ce731111,0xb4ed1a6eb18d72155ae4539ce62222d5539ce731111,0x66b3511111111118e8ae47111d062b924441,0x22231112c4b0e2212424898ca222232bd3,0x1d44453a68710db739ce6222311155522ad1c43,0xffff758ca739cc4446223f110e222711131,0x111111119ce739cc4444444444462b92c38,0x1ae4d15c9e3f0e27131111748e1d2da6db9ce73111,0x117fa06ff758ce739cc4446739ce73111111111,0x222339ce739ce739ce739ce62290520ba472e96db,0xd3a875015b6c4446a8b5556ab495761a76b93758d04445a69b1,0x8888888b6db6db6db6db6db60,0x16d36db2d36d970d5ab862e572b1,0x5b691a469b172b958a348d369b6c1efa0,0x7134f1b6c1efa0c4d3c6db6dbcf534d3c,0x7bbbbbab947771eee5eee8e1e97a5e1eee,0xf2449c93b815ca787ba597a5ee1eeeeeeeeee,0x7bb9f777703bbb3bbb827413a6d36d83d,0x7d0666636da6c1efa0cccc6db6dbcc,0x1cccc7e4c25f275ca934df275cad3ae58f4f4db6fd,0x581a75251ed36d84eaaab84d5a5d369a69bac6aeb1b04fbed123,0xed34d34eb6a27b4e1354d538629a72ca9cad314d30d,0xd72df527a9a4489a7b4c539534e59762eb74a69a6e891fbed123,0xed34f6fd7eb4f6f69efd4d34fd3c6b971e249,0x4968686db7eb034dec9249524c1,0x8932ca6524449290a421a44ca65224d558,0x92492492c92494c92d34dd124f7da249b,0x29a7b7ebf5edef7ea69a7ebd30955555e555,0x1e5ae5edb6fd6069bdaaaaa95552b5cc1fd3,0x7eeb1bdfdf6fb4d3daaaaab5555555555555,0x14d55445655595455436b98aa45548915545655,0x32a8bfbfbfbfefd4d34fd]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_47 : List (List Nat) := maskRows q41W [1,0,3,5,2,7,276] [735,3775,27839,27967,28095,28223,21567,21695,28351]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_47 : LevelN true q41T 8 q41d8_47 := levelStep_fast (nl := 1557) (nx := q41x7) (hExpand q41h8 11 11 2048 2048 [0xbd3098e8ae651d111110db6fd6069bdc1,0x62b99c18888887fffdd638bfbedf69a7b888818,0x32c4b031109212406c0c4b12c0c44443888,0x31109c443fbfbfbfefd4d34fd9ce69269273c,0x1cda7eef33dded3f77b4fdded3f77b4c4447633,0xce739ce739ce739ce739cc66396659966599b,0x1cf446c11109bdf5eed3dfbb1111ada63eef7b4fd,0x8888888ec4467939ce79995cd3332b9ae665736c,0x1ccae6f9989e666e793a04339ce7939ce739cc3673,0x339ce739ce73ccccca5b99999999939ce739865,0x6f70ca0b2b08d80b2739cc165809ce739ce739e4e73,0x6724364c9921b264c90d9326486c99366e4a7253b373933a0393,0xe4e739ce739cc36739ce61b39d939ce739cf24c9,0x1c934b7724e49cb32c9ce739cc32dee196c0eac241d6074e73,0xcecb875939ce739ce730d9c9c0dae7170d93939cee1b7,0xd739b86deb9d5f61a1a9daeba61a1bbae7730d9d0309ce739ce730d,0x6739ce73986ce739ce7393e527c49bc9aebd243a4874e73,0x33f17bd75ef013584fc07568b9ce730eb84de739ce739ce61b3,0x327036b9e5c364e4e73b86deb9edc36f5cfafb0d4ee986ee61b3,0x1a05d39ce61b3986ce739ce61b39ce739ce739ce4f949,0x1b424de4865921d243a739ced0bdc32875125ac296807568c9ce730ebd125,0xde739ce739ce61b39381b5cfee1b272e1a1b5d02e1a1b5d0673,0x19df61a9dd30ddcc36740da61b39ce739ce61b39ce730d,0x339cc36739ce739c90cb2432c9bc9b7243a4874e739dbbd559,0x1bdbabb21d6aac2b6a0ead1b39ce76ef6ef39ce739ce730d9c9c,0x10dae8570d93970d0dae8770d0dae8939cefb0d4ee986ee61b3a0693,0x19ce61b39ce73986ce739ce739ce739c90cb2432c9bc9,0x87a487490e9ce730cb7aab570cb57683a892d616a24a1d5a3a739cc3af4496f3,0x19ce739ce73dcfdcdd9eef79eef75d17ddeeba37bbdd747,0x7ddeeba44e739ee7449a739cec9cc36739ce61b39ce73,0x339cf739ce730580b01602cf77bf6739cea8bdef576fd,0x1ddaedfbb9ce73f77bddaef6739ce739ce73]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8 := (((((q41d8_0 ++ (q41d8_1 ++ q41d8_2)) ++ (q41d8_3 ++ (q41d8_4 ++ q41d8_5))) ++ ((q41d8_6 ++ (q41d8_7 ++ q41d8_8)) ++ (q41d8_9 ++ (q41d8_10 ++ q41d8_11)))) ++ (((q41d8_12 ++ (q41d8_13 ++ q41d8_14)) ++ (q41d8_15 ++ (q41d8_16 ++ q41d8_17))) ++ ((q41d8_18 ++ (q41d8_19 ++ q41d8_20)) ++ (q41d8_21 ++ (q41d8_22 ++ q41d8_23))))) ++ ((((q41d8_24 ++ (q41d8_25 ++ q41d8_26)) ++ (q41d8_27 ++ (q41d8_28 ++ q41d8_29))) ++ ((q41d8_30 ++ (q41d8_31 ++ q41d8_32)) ++ (q41d8_33 ++ (q41d8_34 ++ q41d8_35)))) ++ (((q41d8_36 ++ (q41d8_37 ++ q41d8_38)) ++ (q41d8_39 ++ (q41d8_40 ++ q41d8_41))) ++ ((q41d8_42 ++ (q41d8_43 ++ q41d8_44)) ++ (q41d8_45 ++ (q41d8_46 ++ q41d8_47))))))
theorem q41l8 : LevelN true q41T 8 q41d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append q41l8_0 (LevelN_append q41l8_1 q41l8_2)) (LevelN_append q41l8_3 (LevelN_append q41l8_4 q41l8_5))) (LevelN_append (LevelN_append q41l8_6 (LevelN_append q41l8_7 q41l8_8)) (LevelN_append q41l8_9 (LevelN_append q41l8_10 q41l8_11)))) (LevelN_append (LevelN_append (LevelN_append q41l8_12 (LevelN_append q41l8_13 q41l8_14)) (LevelN_append q41l8_15 (LevelN_append q41l8_16 q41l8_17))) (LevelN_append (LevelN_append q41l8_18 (LevelN_append q41l8_19 q41l8_20)) (LevelN_append q41l8_21 (LevelN_append q41l8_22 q41l8_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append q41l8_24 (LevelN_append q41l8_25 q41l8_26)) (LevelN_append q41l8_27 (LevelN_append q41l8_28 q41l8_29))) (LevelN_append (LevelN_append q41l8_30 (LevelN_append q41l8_31 q41l8_32)) (LevelN_append q41l8_33 (LevelN_append q41l8_34 q41l8_35)))) (LevelN_append (LevelN_append (LevelN_append q41l8_36 (LevelN_append q41l8_37 q41l8_38)) (LevelN_append q41l8_39 (LevelN_append q41l8_40 q41l8_41))) (LevelN_append (LevelN_append q41l8_42 (LevelN_append q41l8_43 q41l8_44)) (LevelN_append q41l8_45 (LevelN_append q41l8_46 q41l8_47))))))
def q41x8 := toC16 q41d8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41n8 : 719 = q41d8.length := by
  simp only [q41d8,List.length_append,q41d8_0,q41d8_1,q41d8_2,q41d8_3,q41d8_4,q41d8_5,q41d8_6,q41d8_7,q41d8_8,q41d8_9,q41d8_10,q41d8_11,q41d8_12,q41d8_13,q41d8_14,q41d8_15,q41d8_16,q41d8_17,q41d8_18,q41d8_19,q41d8_20,q41d8_21,q41d8_22,q41d8_23,q41d8_24,q41d8_25,q41d8_26,q41d8_27,q41d8_28,q41d8_29,q41d8_30,q41d8_31,q41d8_32,q41d8_33,q41d8_34,q41d8_35,q41d8_36,q41d8_37,q41d8_38,q41d8_39,q41d8_40,q41d8_41,q41d8_42,q41d8_43,q41d8_44,q41d8_45,q41d8_46,q41d8_47,wireMaskSize,wireBankSize] <;> rfl
def q41h9 : Array Nat := #[16777599,165255,34191,305041,182163,247701,42903,17823,66495,214723,321477,100295,337865,354251,157391,50647,9947,26844,59613,141534,297183,1263,75507,132855,239103]
def q41d9_0 : List (List Nat) := maskRows q41W [1,0,3,5,4,2] [1663,895,1855,767,2175,959,2879,1087,1791,1983,3391,1215,1599]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l9_0 : LevelN true q41T 9 q41d9_0 := levelStep_fast (nl := 719) (nx := q41x8) (hExpand q41h9 8 11 256 2048 [0xcc4d372226b2e626c26e270272275313b13c13d13e13f98a068507ba7da142143144,0x67bbbbbbb6d3db745177451a77c14714814998a578297453053453853e62691,0x226b315098a8cc54b53d0a9cf77767bbbb3f055262abe4455a22af100a158,0x63a1598eec77622b51f34014015addddddddf056c573cd6eeb774015a,0x3e79bbbbba2bbe0a68a70a78af0af8b00b08b04b16116216316416516600b00b167c78f1e3168,0x116916a16b15edc15f16c16d16e16f17000b17100b172173c78f1e317417517617717817917a17b17c17d,0x117e17f18018100be00be182183c78f1ed8f6c78c6128c28c30c38c40c4d18a00b00b18b,0x1c78f1e318c18d18e18fc78f1e319000b19100bc78f1e3192c73134dd15e15fc73193,0x8ca0cacc65865c6626333ae9f6866a7b9b9b4f6dcdc9df066e6339e5,0x1989a0af0af8ce8cf0cfcc68263433d4f53dc9ee4fc9f834434634834ba00d1a6,0x806e869f73737373c1a81a9f3401a01badcdcdcdcf06a86afcd6e6b73401ba,0x7cf37373706b3c160161c71135dd88d68d70d7c46c06c46ca236601c369dd1e1b5,0x8db0db8dc465cbda3b4b971a37237511bb1bcb113516016119d19e19f1bd1be1bf1c0,0x470470803803870c7125cb972e5cb1c51c61c71c81c91ca88e5c4732201c39b11ce1cf8cb,0x632e23a111d11d200e00e1d3972e5cb1d41d51d61d7972e5cb1d800e1d900e972e5cb,0x23b52e63b601f31361dc1dd98c98ef0effa3c1bd31e1d74fb43c53012012012db6,0x33d804878c04879277c1e598f379662c531bd1e71e81e998edfa3c13d4f53,0x404a60253f27e7a3d43d7eeb31eccf43da024024024025e0f70f7f9ee7eebd,0x2025e8097a3e1ef9acf59eb3d79e0090090090f8f82a02c634037c3ce3d03d301f2,0x11f31f41f3de1f41f50150151f693264c91f71f81f91fa1fb80fe407f47f87fc80202f701b0201,0x240440602a40802a40a40d264c99240e410412415000f1f220b800ac24c24c0832041b0,0x241c41e4204230e015212ee8109c92149242b0da4c9db6849216b0217218219,0x6164c9932486805486c0564c993248724cc76c04a627643a43d319621f22080f949,0x33221d74fb4445300f00fda7b007807cef84473224f2cc592637f31db,0x301f22252262279ea7a9807cc03e7e4fc2288408a7402e45402fa22b00f00f00f,0x201fe116116f9a800bc003e001f0f2045d0d007e803f402faf3c00f00f00f22f,0xf83e63e927d1ad230231f45fc8c88cfd1e0012f48d33ef7b3235f77b7b6f76de,0x1def691b11bfa4704734544594684703d1e01f31f422522622723acf323bdededede23c23d,0x123e23ff490090490bd243244cc9173246247dededede24824924a24bf73f73f77bdde,0xfa499e926ef67bd99276649f9ef6f6f6f1286f7774c50094494a63324a64a93,0x23c24aa4ad3221257258e259e980c00c6d3d806006277c25a992df9662a42cd3,0x470470a63eb323aeeeeee259980c4c0627e4fc25c25d25e25feeeee,0x1260018018018018f098498bce263eeee018018018018f0990997ceeeeeee,0x3de00c00c00c13379ddda1b3267268d0c1934935688d09ac9b344264da4ddc4b3da,0x2032033b6b6019019d5c09bf44e185d0a98b3e870c71343eda23be259eee,0x7bb4033a019d00deb0271272273274eeeee275019019019019c09d89df0ee,0xf700c80c80c80ce04f04f3877777777600320320324f585a0396d,0x49eeda4f96d27db693f5b7af527fb6ddb6bb5,0x6fca02db316898e2cc7de64793d4f53ffe7ffd281b6d,0x1a50450650850ba9450d2b450ffffff6dba952b5fffff6d,0xdfffffb6db6db7c154169f071871fc1f8f08f7c01bf006fc,0x7ff01fa5037c288b6da51251451651803604051a04003651c043ff810d28f290,0x948d292f0a4ca50618a546efc29601b02002001b021ffc08694b94c5f0a64a6885ca6c8e3c,0x2538037ff810d29d01b01b29ebe14f80df00d93879d7e043f2a0be010ff601f,0x2043fdbc01c288b6cc528a84a8a633854654931e62a52a699121539544c96f5d3,0x1ed154cc073fb4f601f01cf0a2008662aa2d531c81c998fccc8fa7a9ea7f,0x6603f6f85114aaa95595615695768088abc08b4560039ff80e52b12b2ba022022,0xe8073ff01ca56656975ff80e501bd5bf01cf95ad]) q41cfg q41l8 q41n8 rfl (by decide +kernel)
def q41d9_1 : List (List Nat) := maskRows q41W [1,0,3,4,2,5] [2239,1535,703,1407,831,4159,607,511,479,4607,1023,1279,2559]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l9_1 : LevelN true q41T 9 q41d9_1 := levelStep_fast (nl := 719) (nx := q41x8) (hExpand q41h9 8 11 256 2048 [0x6d021b695b5b4adeda5716d2b9b6f5ea5756d,0xddb6bb5bf2bbb6f82d7e0e5783f5e11ff92bcc3fffffff,0xdb6d2aaa57857a57c57f84a2c0958160fffffda5856dc254a,0x1c3ffffedb7ffffedb4b0edb6db11362c42c52c6,0x4b1e235b116c1a28fa3f6451e92e67993881181181181194114495595e44b237fd2c9911,0x96566597dd1eccb30b34b3a2046047b4760230238d2cf2d0896896952d32d42d5,0xc4b23d2c98e65ad12d72d88811c408e25b312daf73f73f408fd023f4b6fd2dc,0x1023cc08f32ddccb7b30230230230232df02315616d1a31cb1ea80fe40900904b80b8602f70196,0x12e22e325d026026272c58b16228328a2ac2bd2d32d42d58172172973172c82e62e70262e80262e92ea,0x1c58b1622eb2ec2ed2ee86f972177c009a18b143143117840bc4bc8bce05e85eb0,0x7809ba05ed8b1436c5b43117bd817c17c97d42e2c58b117d81317e01362,0x38b1622fdc5113b2fe2ff88d8180180c4b2008e05c98a2604050607dd1e304305306,0x13078efefefedb476df308df3098d30a30b8986186d88b70d2447ae1024225e,0x814014139efefefef94214595695f44b2205c861c61e62110283118989189c77e3bf1314,0x313153168014437e1bf0317818c437f7f7f7cc640a0c680a37f7f7f7cc6f7fd193,0x131c31df45fcc78c7cb94b9b17a592047e99067def66643ec891b7bb4891ed,0x991191fa64864b455c5bc694733d1fd1fe229f490c97f3cc9d24489120a14a30ab8affd2c9,0x4b94b98c38c3cc40c9b3327ccca0ca64489120ca8caccb0cb7dcfdcfd9123d9123d,0x265c65fe998198c8ce4666659999e72244890669222281a335d19b446ce22e1a,0x63a203d12277776b2680ab4037ac3bba259466e671130233933ae33b,0x7b2c40b326d1db201646e0679133dc2c4b9e264ddddddc6771,0xe4881644cfa38777701664c8059819f9a061dddddddd86402c,0x8161a0e41581711a61cd1ec20422a245eeeeee02d02d02d02d28628d2af2c02d62e8311327e,0xe5e02d02d02d02d342343344345eeee02d02d02d02d346347348349eeeeeeee,0x7bbb80b40b40b40b4d280b74333a34bd0c1e8d33bbb464069a69da2f634f350e,0x4cefb59726dadb265d5c0d4746a585d0b96873b440ba246e260ee,0xf7713aeb2680ab4037ac0b5cba4c48ca38cefbbbbbbb2e4c9970,0x1353354c38d57bbbb8d5b2e4c9970357358c3b2f7765eee359e,0x7b8d6bbb0c99729ade435c35d35e35feee360361362363cb972e5364365366367,0x45645cc69c73c7b48188ac91f2e5cb94a1ca38ac0b04b60ba8c4cca72e5cb94da0da4da8daf2e5,0x1cb94db0db4db8dbf2e5cb94dc32db4dc69b95b1174f23e103f8491e4a,0x7cc3ffffedb6d02eb6d373374b6d375376b6de,0x3d7ad377378b6ddb6bb5bf379b6c4bae26551946851,0x381b447f1fd37ab6db84a9587ffffdb6fffffd,0xdb4deedb6da2b42ea3503a03dc4104584924c205e05e4ec061ff818528f290,0x958d2c237c37d37e18637f19c3803812d92ec31432b33e02f34302f353369030ffc0c29bd5382383,0x1b6da70805e05e70a061ff8185386387a7107127145f071664871871a061ff8185,0x40bce3a9c79c8017f1c89a9017f5f8187ce4a8180187f6030030fec70405c707114a,0x9c99ca446ece54e5adb12d139739889861cc9cd44cf40c4e6fba3c73873a73c73f1,0x102efed1d80b80b8e08e0c0c222ec35311ef20922d24a26203103127702effc0ba9489595,0x18976c4cb22062689135436a8fe205d69c11c1d3a0a74206206274405dff8175,0x9d19d2502effc0ba9d28189d31d3dbf02ef9d45b6d3a93aab6d3ab,0x4eb2d030b69d6db4ebadbd7a9d7db6edb5dad,0x7e7616df05dfc1d1f082bc24bf257987ffffda5256d2da2ee315,0x4cb709468b2b036bfffffb6da74170952b0fffffb6d,0x7ffffedb6db6d]) q41cfg q41l8 q41n8 rfl (by decide +kernel)
def q41d9_2 : List (List Nat) := maskRows q41W [1,0,3,5,2,4] [2943,6463,4671,1471,1343,6015,2751,1919,543]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l9_2 : LevelN true q41T 9 q41d9_2 := levelStep_fast (nl := 719) (nx := q41x8) (hExpand q41h9 8 11 256 2048 [0x74315a1d2f47874763a3b2f48d3d20bd7bc4c7ddddac9a02ad00deb0,0x7d2ca3b33b43b53b6f4c83d2ef316f7bbbb8d540cb264032c0e10e870eeee,0x276fde81964dbddb20197b703b8f4ee70bdddddc76fee4f40cbd,0x2775ee1c065dddddddc777d8640320323bcc90221d1dec084f477d0,0x1302ccefe05ed99e077771dbf400cf3da1b660670b99e0c0f0b3ba,0x2317a1d3d4219f7776b2680ab4037ac338433eeeee356033,0x7264033c0e14e8b0e3b7eeeeece19c338670eeeeeeee,0x1c320198199e1e4f0633c1d4b69e253c5b7d20cf3df33f30fffff,0x6db6da78d4f1edf4bc0c5fdc33346cf036cfffffb6d,0x6d034b6f5ea7916dbb6d76b7e7936df73f73,0x7dffbfa7956db7ffffedb6db6d15b18d1aa1d51f0,0x61024c264035035278036ffc0da94b959d3cb3cc810bc0890f34f38b6e05e3032e32f33f,0x40d4d1c0d4d5cdb40dbff036a70c7474f3cf4205f1030c3d13d23ba801a81a81ac00da1f,0x1853caa7a67a96db40dbff036a06a7ab4f58f5e1d03c2035ebf036,0xfcf6281b01b436801b7f63d30343d4f4798f64f6bd2383db3dcf4b44f74f7bd3243df3e0,0x6dbe9dce7def667c3e81a7f6f760340343d33d403615c18e1ab1d6f48348bbd,0x24cb9e64f2069ff81a52982b4be97917998c7a66068199a4666b06dc069ff81a5387,0x13a4bee606fe81be7effd034b4f4cf529f15034fff3b99f1dbf034,0x3f3e4b6d3e5b69f35b4f9eda7d1681b5b6f75e,0x6d3e93eab6ddb6bb5bf3ebb6f831fe0ebf908126f92bc,0x1c3ffffedb4b7210331c251a4cac0dbfffffedb7084a,0xc3f0fc2db69f15fffffb6db6db74321a1d8,0xe886b449d6d3eca7db6f7777ffffda53b6d2dd2fb319332,0x36d3eea7df6f77771acfffffdb69d2db69f853f1,0xd3f2a7e76f7777ffffdb6f5eb6ddb6bb5,0x37e7e9ddddfeeeeeeeebdd6db6e896f47eba,0x49c347eda33d947efa352947f1a3b9947f3a3c2947f5d7b4071fdbfb64038,0x7bbb4323a1d9d10de893fbbbb5ff815501b29ed52c32de2fc31a333e,0x1eeee35a038ffc0e29bd9c71d31d3de3bbeeee038ffc0e29ea9f1de,0x7bbbaf77775f81c7cfee9fe7cff7e7fdf3fffa007d007e805f,0x2073fdb6d85746486b07687c48708bc9409980e40e49ea95015ad2df2fd31b33434103934a03935b,0x4dc29c91d453bc0390393c3a7b07c9681c9fdd]) q41cfg q41l8 q41n8 rfl (by decide +kernel)
def q41d9 := (q41d9_0 ++ (q41d9_1 ++ q41d9_2))
theorem q41l9 : LevelN true q41T 9 q41d9 := (LevelN_append q41l9_0 (LevelN_append q41l9_1 q41l9_2))
def q41x9 := toC16 q41d9
theorem q41n9 : 35 = q41d9.length := rfl
def q41h10 : Array Nat := #[157760,158273,51,551,262175]
def q41d10 : List (List Nat) := [[w1,w0,w2,w5,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l10 : LevelN true q41T 10 q41d10 := levelStep_fast (nl := 35) (nx := q41x9) (hExpand q41h10 4 9 16 512 [0x101cdb37ce339ceb3bcf09cf5573ecff40d0742d0f44d17463a39d2349,0x155d2b4bd334dd389d3d5750d4752d4d57543aa95,0x15d59]) q41cfg q41l9 q41n9 rfl (by decide +kernel)
theorem q41L : LowN true q41R q41T 11 := lowSearch q41B q41l10 (by decide +kernel)

def T_raw : Nat := 9851774511659941116
def wit : Circuit := ⟨[⟨.not, [5]⟩,⟨.or, [1,6]⟩,⟨.and, [7,0]⟩,⟨.or, [2,8]⟩,⟨.or, [2,1]⟩,⟨.or, [3,1]⟩,⟨.and, [4,9]⟩,⟨.or, [5,12]⟩,⟨.and, [13,11]⟩,⟨.not, [14]⟩,⟨.or, [8,15]⟩,⟨.or, [14,10]⟩,⟨.and, [17,16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := T_raw) (Tp := q41T) (V := 13) (p0 := 4) (p1 := 28) (p2 := 29) (p3 := 61) (by decide +kernel) (by decide +kernel) q41B (by change LowN true q41R q41T 11; exact q41L) h hlt
end PEqualNP.Outside.V_meta_128886__k13

theorem PEqualNP.Outside.V_meta_128886__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9851774511659941116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9851774511659941116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128886__k13.upper, PEqualNP.Outside.V_meta_128886__k13.lower⟩
