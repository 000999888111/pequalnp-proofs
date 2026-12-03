import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127873__k14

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
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L LN)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,n1,nl,cs,ps,nx):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa8 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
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
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC16 nx)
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
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0 q1 at h;dsimp only at h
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
theorem ad2 {R T t k nx s x y kR o u v p q hs ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q hs=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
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
theorem ad5 {R T E t k nx s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (h:ab8 (q1 t k nx) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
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
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hpk) k' (by omega) tl
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 hs ho fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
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
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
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
def w0:=0xcccccccccccccccc
def w1:=0xf0f0f0f0f0f0f0f0
def w2:=0xaaaaaaaaaaaaaaaa
def w3:=0xffff0000ffff0000
def w4:=0xffffffff00000000
def w5:=0xff00ff00ff00ff00
def w6:=0xffffff00ffffff00
def w7:=0xffffccccffffcccc
def w8:=0x2222222222222222
def w9:=0xeeeeeeeeeeeeeeee
def wa:=0xaaaaaa00aaaaaa00
def wb:=0xeeeeee00eeeeee00
def wc:=0x5555555500000000
def wd:=0xf0f0c0c0f0f0c0c0
def we:=0xeeeeeeee00000000
def wf:=0xaaaaaaaa00000000
def wg:=0xcccccc00cccccc00
def wh:=0x8888888888888888
def wi:=0x3333000033330000
def wj:=0xff000000ff00
def wk:=0x101010f0101010f0
def wl:=0x4444444444444444
def wm:=0xffffcccc00000000
def wn:=0xcccccccc00000000
def wo:=0x3333333300000000
def wp:=0x6666666666666666
def wq:=0x5555550055555500
def wr:=0x3030303030303030
def ws:=0x7777777700000000
def wt:=0xcccc0000cccc
def wu:=0xcc00cc00cc00cc
def wv:=0xeeeeeecceeeeeecc
def ww:=0xc0c0c0c0c0c0c0c0
def wx:=0xd0d0d0d0d0d0d0d0
def wy:=0xeeeeee0000000000
def wz:=0xaaaa8888aaaa8888
def w10:=0xffffff0000000000
def w11:=0xf0f00000f0f0
def w12:=0xffccffccffccffcc
def w13:=0x505050f0505050f0
def w14:=0xf000f000f000f0
def w15:=0xcccc0000cccc0000
def w16:=0xf0f00000f0f00000
def w17:=4008636142
def w18:=0xffffcccccccccccc
def w19:=0x3333330033333300
def w1a:=0xddddddddcccccccc
def w1b:=0xee00ee00ee00ee
def w1c:=0xeeeeeeeecccccccc
def w1d:=0x303030f0303030f0
def w1e:=0xaaaaaa00ffffff00
def w1f:=0xf000f000f000f000
def w1g:=0x2222220022222200
def w1h:=0xdddddd00dddddd00
def w1i:=0xa0a0a0a0a0a0a0a
def w1j:=0x5050505050505050
def w1k:=0xfafafafafafafafa
def w1l:=0xf0f0c0c0f0f0c0c
def w1m:=0xaaaa0000aaaa0000
def w1n:=0xeeeecccceeeecccc
def w1o:=0xddddccccddddcccc
def w1p:=0xff000000ff0000
def w1q:=0x5555444455554444
def w1r:=0x555555ff00000000
def w1s:=0x3333cccc3333cccc
def w1t:=0xee00ee00ee00ee00
def w1u:=0xeeeeeecc00000000
def w1v:=0xffff000000000000
def w1w:=0xffff8888ffff8888
def w1x:=0xfff0fff0fff0fff0
def w1y:=0x5555000055550000
def w1z:=0xa0a0a0a0a0a0a0a0
def w20:=0xcc00cc00cc00cc00
def w21:=0xffaaffaaffaaffaa
def w22:=0xaa00aa00aa00aa
def w23:=0xaa00aa00aa00aa00
def w24:=4294954188
def w25:=0xff000000ff000000
def w26:=0xeeeeeeaaeeeeeeaa
def w27:=0xffff2222ffff2222
def w28:=0xddddddccddddddcc
def w29:=0xf2f2f2f2f2f2f2f2
def w2a:=0xffffaaaaffffaaaa
def w2b:=0xf0c0f0c0f0c0f0c0
def w2c:=0xeeee0000eeee0000
def w2d:=0xfcfcccccfcfccccc
def w2e:=0xaaaa0000aaaa
def w2f:=0xeeeeeeaa00000000
def w2g:=0xffffee00ffffee00
def w2h:=0x2a2a2a2a2a2a2a2a
def w2i:=0x6666660066666600
def w2j:=0xfff0ff00fff0ff00
def w2k:=0xaaaa8888ffffcccc
def w2l:=0x3333222233332222
def w2m:=0xccccff00ccccff00
def w2n:=0xffffc0c0ffffc0c0
def w2o:=0xffff555500000000
def w2p:=0xffccff00ffccff00
def w2q:=0x6666666600000000
def w2r:=0xeeee0000eeee
def w2s:=0xff33ff00ff33ff00
def w2t:=0xdddddddd00000000
def w2u:=0xf0f0f0f000000000
def w2v:=0xfcfcfcfcfcfcfcfc
def w2w:=4294967040
def w2x:=0xaaaaaa0000000000
def w2y:=0xeeeeeeeeaaaaaaaa
def w2z:=0xf000f000f000f00
def w30:=0xaa88aa88aa88aa88
def w31:=4008635904
def w32:=0xeeee2222eeee2222
def w33:=0x88888888cccccccc
def w34:=0xfa00fa00fa00fa00
def w35:=0x44444444cccccccc
def w36:=0xffcc0000ffcc
def w37:=0xffff00000000
def w38:=0x3030f0f03030f0f0
def w39:=0xeeeeee00cccccc00
def w3a:=0x55555500ffffff00
def w3b:=0xff00ff00000000
def w3c:=0xaaa0aaa0aaa0aaa0
def w3d:=0x3232323232323232
def w3e:=0xffffcc00ffffcc00
def w3f:=0xeaeaeaeaeaeaeaea
def w3g:=0xeeeeeecccccccccc
def w3h:=0xbbbb8888bbbb8888
def w3i:=0xcccccc00ffffff00
def w3j:=0x222222aa222222aa
def w3k:=0x444444cc444444cc
def w3l:=0x5555550000000000
def w3m:=0xffffffff88888888
def w3n:=0xcccceeeecccceeee
def w3o:=0xaa22aa22aa22aa22
def w3p:=0xffff00ccffff00cc
def w3q:=0xffff00eeffff00ee
def w3r:=37532287543978
def w3s:=0xffffeeeeaaaaaaaa
def w3t:=0x888888cc888888cc
def w3u:=0xeeeecccc00000000
def w3v:=0xaaaa2222aaaa2222
def w3w:=0xbbbbaaaabbbbaaaa
def w3x:=0xcccc8888cccc8888
def w3y:=0x3300330033003300
def w3z:=0xffaaff00ffaaff00
def w40:=0xf030f030f030f030
def w41:=0xfa00fa00fa00fa
def w42:=0xaaaaaa0aaaaaaa0a
def w43:=1717986918
def w44:=0xeeee00eeeeee00ee
def w45:=0xeeeeeeff00000000
def w46:=0xaaaa888800000000
def w47:=0x55554444ffffcccc
def w48:=0x5555777700000000
def w49:=0x1111110011111100
def w4a:=0xaaaaaaff00000000
def w4b:=0x88888888aaaaaaaa
def w4c:=0xaaaaeeeeaaaaeeee
def w4d:=0xaaa0aaa0aaa0aaa
def w4e:=0xa8a8a8a8a8a8a8a8
def w4f:=0xc0c0c0c0c0c0c0c
def w4g:=0xf0f00000f0f0000
def w4h:=0xfff00000fff00000
def w4i:=0xcccc4444cccc4444
def w4j:=0xbabababababababa
def w4k:=0xaa0aaa0aaa0aaa0a
def w4l:=0x303000f0303000f0
def w4m:=4008636108
def w4n:=0xeeeeeeccffffffcc
def w4o:=0x5555444400000000
def w4p:=0xff55ff00ff55ff00
def w4q:=0x5050f0f05050f0f0
def w4r:=0xffff3030ffff3030
def w4s:=0x1111111100000000
def w4t:=0xdddd0000dddd0000
def w4u:=0xbbbbbbbb00000000
def w4v:=0xdcdcdcdcdcdcdcdc
def w4w:=0x22222222aaaaaaaa
def w4x:=0xbbbbbbbbaaaaaaaa
def w4y:=0xc8c8c8c8c8c8c8c8
def w4z:=0xaaeeaaeeaaeeaaee
def w50:=0xf0f000f0f0f000f0
def w51:=0x8a8a8a8a8a8a8a8a
def w52:=0xfcccfcccfcccfccc
def w53:=0x7777444477774444
def w54:=0x4444440044444400
def w55:=0xd0d0d0c0d0d0d0c0
def w56:=0xccffccccccffcccc
def w57:=0x2222222200000000
def w58:=0xffff4444ffff4444
def w59:=0xffffccccffff0000
def w5a:=0xecececececececec
def w5b:=0x3322332233223322
def w5c:=0xccc0ccc0ccc0ccc0
def w5d:=0xf0f0f000f0f0f0
def w5e:=0xf5f50000f5f50000
def w5f:=0xccc0ccc0ccc0ccc
def w5g:=0x5500550055005500
def w5h:=0xfc00fc00fc00fc
def w5i:=0xaafaaafaaafaaafa
def w5j:=0x5544554455445544
def w5k:=0xfefeeec0fefeeec0
def w5l:=0xfefeccc0fefeccc0
def w5m:=0x222222cc222222cc
def w5n:=0xfefefef0fefefef0
def w5o:=37533432868590
def w5p:=0xdcdcdcf0dcdcdcf0
def w5q:=0xdddddd00cccccc00
def w5r:=0x7777000077770000
def w5s:=0xffffff00ff00ff00
def w5t:=0xffffaaaa00000000
def w5u:=0xfffff0f0fffff0f0
def w5v:=0xcfcccfcccfcccfcc
def w5w:=0xffccccccffcccccc
def w5x:=0xcccccc00cccccc
def w5y:=0xffaa0000ffaa0000
def w5z:=0x3330333033303330
def w60:=0xffc0ffc0ffc0ffc0
def w61:=0x2222aaaa2222aaaa
def w62:=0xc000c000c000c0
def w63:=0xff30ff30ff30ff30
def w64:=0xe0e0e0e0e0e0e0e0
def w65:=0xcf00cf00cf00cf00
def w66:=0x30f030f030f030f0
def w67:=0x7777444400000000
def w68:=0x111100cc111100cc
def w69:=0xf2f2e2e2f2f2e2e2
def w6a:=0x1010f0f01010f0f0
def w6b:=0xaaaa8888cccccccc
def w6c:=0xee000000ee
def w6d:=0xffeeff00ffeeff00
def w6e:=0xeeeeee00ffffff00
def w6f:=0xf8f88888f8f88888
def w6g:=0xf2f22222f2f22222
def w6h:=0xffffddddcccccccc
def w6i:=0xd0d0c0c0d0d0c0c0
def w6j:=0x33333300ffffff00
def w6k:=0xc0ccccc0c0ccccc
def w6l:=0xeeeeaaaaeeeeaaaa
def w6m:=0x8888aaaa8888aaaa
def w6n:=0xccffccffcccccccc
def w6o:=0xcccccccccccc
def w6p:=0xffff3333ffff0000
def w6q:=0xfcfcfcfccccccccc
def w6r:=0xffff333300000000
def w6s:=0xaaaaaaaaaaaa
def w6t:=0xfcfcf0f0fcfcf0f0
def w6u:=0x8888cccc8888cccc
def w6v:=0xfc00fc00fc00fc00
def w6w:=0xf300f300f300f300
def w6x:=0xeeaaeeaaeeaaeeaa
def w6y:=0xc0ccc0ccc0ccc0cc
def w6z:=0xccccffccccccffcc
def w70:=0xcc88cc88cc88cc88
def w71:=0xffaa0000ffaa
def w72:=0xff330000ff330000
def w73:=0xfafa0000fafa
def w74:=0xeecceecceecceecc
def w75:=0xddccddccddccddcc
def w76:=0xaaaa0a0aaaaa0a0a
def w77:=0xa0f0a0f0a0f0a0f0
def w78:=0x7070707070707070
def w79:=0xc000c000c000c000
def w7a:=0x6666660000000000
def w7b:=0x909090f0909090f0
def w7c:=0xefefef0f00000000
def w7d:=0xeeeecc00eeeecc00
def w7e:=0xaaaaaa00eeeeee00
def w7f:=0x11111100ffffff00
def w7g:=0xeeeeeeee00002222
def w7h:=0x222222ee222222ee
def w7i:=0xf2f2c0c0f2f2c0c0
def w7j:=0x3030c0c03030c0c
def w7k:=0x7777770077777700
def w7l:=0xaaaa888888888888
def w7m:=0x2222eeee2222eeee
def w7n:=0xffddff00ffddff00
def w7o:=0xbbbbbb00bbbbbb00
def w7p:=0xe0e0c0c0e0e0c0c0
def w7q:=0x5555aaaa5555aaaa
def w7r:=0x5555dddd0000cccc
def w7s:=0xddddddcccccccccc
def w7t:=0xffffeeeeeeeeeeee
def w7u:=37529996894754
def w7v:=0xaaaabbbb00000000
def w7w:=0xeeeececeeeeecece
def w7x:=0x7777773300000000
def w7y:=0xccccfcfcccccfcfc
def w7z:=0xccccffffcccccccc
def w80:=0x4c4c4c4c4c4c4c4c
def w81:=0x8c8c8c8c8c8c8c8c
def w82:=0x4444cccc4444cccc
def w83:=0xffffffff0000aaaa
def w84:=0xcc00cccccc00cccc
def w85:=0xffffaaaaaaaaaaaa
def w86:=0xfafafafaaaaaaaaa
def w87:=0xc0c0c0ccccccccc
def w88:=0xff00cc00ff00cc00
def w89:=0xf3f30000f3f30000
def w8a:=0xfcf0fcf0fcf0fcf0
def w8b:=0xffaaaaaaffaaaaaa
def w8c:=0xcccc00cccccc00cc
def w8d:=0xffa0ffa0ffa0ffa0
def w8e:=0xff0fff00ff0fff00
def w8f:=0x5550555055505550
def w8g:=0xf0f0f000f0f0f000
def w8h:=0xa0aff0a0a0aff0a
def w8i:=0xfcf00000fcf0000
def w8j:=0xc0c00000c0c00000
def w8k:=0xff000f00ff000f00
def w8l:=0xeac0eac0eac0eac0
def w8m:=0xffcc0000ffcc0000
def w8n:=0xf5f0f5f0f5f0f5f0
def w8o:=0xcececececececece
def w8p:=0xffff00aaffff00aa
def w8q:=0x88cc88cc88cc88cc
def w8r:=0xffff00f0ffff00f0
def w8s:=0xaaaafafaaaaafafa
def w8t:=0xaa00aaaaaa00aaaa
def w8u:=0xf8f8f8f8f8f8f8f8
def w8v:=0xf0c0f0c0f0c0f0c
def w8w:=0x88aa88aa88aa88aa
def w8x:=0xf3f0f3f0f3f0f3f0
def w8y:=0xe0e0e0e0e0e0e0e
def w8z:=0xff0aff0aff0aff0a
def w90:=0xcc0ccc0ccc0ccc0c
def w91:=0x111100ccffffcccc
def w92:=0xffffcccc111100cc
def w93:=0xd0d0d0f0d0d0d0f0
def w94:=0x101010f0303030f0
def w95:=0x777755ff00000000
def w96:=0x88888888ffffcccc
def w97:=0x6060606060606060
def w98:=0xeeeeeeee000000ee
def w99:=0x8888aa008888aa00
def w9a:=0xff77ff00ff77ff00
def w9b:=0x88888800ffffff00
def w9c:=0xffff6666ffff6666
def w9d:=0x777777ff00000000
def w9e:=0x44444444eeeeeeee
def w9f:=0xaa88aa88ffccffcc
def w9g:=0x7777555500000000
def w9h:=0xddddccccffffcccc
def w9i:=0xbbbbaaaa33330000
def w9j:=0x1010303010103030
def w9k:=0xffeeffccffeeffcc
def w9l:=0xddddcccc00000000
def w9m:=0x2222333300000000
def w9n:=0x2232223222322232
def w9o:=0x3232222232322222
def w9p:=0xddddddccffffffcc
def w9q:=0xd0d0d0d0c0c0c0c0
def w9r:=0xffff8888ffffcccc
def w9s:=0xd5d5d5d5c0c0c0c0
def w9t:=0xeeceeeceeeceeece
def w9u:=0xeeeeeeccaaaaaa00
def w9v:=0xa8a88888a8a88888
def w9w:=0xfefeeeeefefeeeee
def w9x:=0x202222202022222
def w9y:=0x5454444454544444
def w9z:=0xddddddffcccccccc
def wa0:=0x5555444444444444
def wa1:=0x8888888800000000
def wa2:=0x8888880088888800
def wa3:=0xfffff0f0ffff0000
def wa4:=0xffff444400000000
def wa5:=0xbbbb0000bbbb0000
def wa6:=0x4444444400000000
def wa7:=0x5f5f5f5f00000000
def wa8:=0xafafafaf00000000
def wa9:=0xcceecceecceeccee
def waa:=0xaaffaaffaaaaaaaa
def wab:=0xaa00aa00aaaaaaaa
def wac:=0xcc00cc00cccccccc
def wad:=0xaaaaeeee0000cccc
def wae:=0xfafaaaaafafaaaaa
def waf:=0xa0aaaaa0a0aaaaa
def wag:=0x3f3f3f3f00000000
def wah:=0xcfcfcfcf00000000
def wai:=0xccfcccfcccfcccfc
def waj:=0x33330000ffff0000
def wak:=0xcccccc0000000000
def wal:=0x3333330000000000
def wam:=0xa0a0a0aaaaaaaaa
def wan:=0xffffaaaaffff0000
def wao:=0xffff5555ffff0000
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
set_option maxRecDepth 16384 in
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_2:=[[w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 783638292533873376
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (9838263505978427528,3,[2,3],false) := mkSlice (w := 3) s1_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s1_Z : List SliceD := [(2459565876494606882,3,[2,3],false),(9838263505978427528,3,[2,3],false)]
set_option maxRecDepth 16384 in
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_1
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [32,64,128,512,2048]
def s1_QM : List Nat := [1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,4,2,3,5]]
def s1_d_3:=[[w4d,w0,w1,w5],[w3c,w0,w1,w5],[w14,w2z,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 3 = s1_d_3.length := rfl
def s1_d_4:=[[w2,w0,w1f,w1,w5],[w2,w0,w1,w5,w1x],[w14,w2,w0,w1,w5],[w2z,w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 3) (nx := s1_x_3) (decHints s1_P 14 [9027059452215600]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
theorem s1_n_4 : 4 = s1_d_4.length := rfl
def s1_d_5:=[[w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 4) (nx := s1_x_4) (decHints s1_P 10 [0x5243002e101fe0]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 1736164148113840152
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,16]
def s2_QM : List Nat := [1,2,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,3,6,10,12,13,2,4,5,7,9,11,15]]
def s2_d_2:=[[wh,w9,w1],[w2,w0,w29],[w2,0xb0b0b0b0b0b0b0b0,w0],[w2,w5a,w1],[w2h,w0,w1],[w4e,w0,w1],[w3d,w2,w1],[w1i,w1j,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 8 = s2_d_2.length := rfl
def s2_d_3:=[[wh,w2,w0,w1],[w2,w0,w9,w1],[w8,w2,w0,w1],[w1z,w2,w0,w1],[w2,w0,w1,w1k],[w1i,w2,w0,w1],[wr,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 8) (nx := s2_x_2) (decHints s2_P 10 [2998798532864]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 7 = s2_d_3.length := rfl
def s2_d_4:=[[w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 7) (nx := s2_x_3) (decHints s2_P 12 [0x351b469820b710]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 16782920098433788136
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0],[1],[0,1],[1,0],[0,1,0]],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64,128]
def s3_QM : List Nat := [1,2,4,16]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3:=[[w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxRecDepth 16384 in
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_2:=[[w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 254702452749165192
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,6,[0,4,3,1],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (6124988953138320640,5,[1,2,4],false) := mkSlice (w := 8) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SliceProp true s5_R s5_T (3674993371882992384,3,[0,4,2],false) := mkSlice (w := 8) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_6 : SliceProp true s5_R s5_T (11038065953290,3,[1,3],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_7 : SliceProp true s5_R s5_T (723390690314813440,3,[1,3],false) := mkSlice (w := 17) s5_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s5_Z : List SliceD := [(1085102592571150095,6,[0,4,3,1],false),(6124988953138320640,5,[1,2,4],false),(264913582878960,4,[0,1,3],false),(11574427654092267680,3,[1,3,4],false),(13889313184910721216,3,[0,3,4],false),(3674993371882992384,3,[0,4,2],false),(11038065953290,3,[1,3],false),(723390690314813440,3,[1,3],false)]
set_option maxRecDepth 16384 in
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_7
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(6,[]),(1,[(0,0,1)]),(1,[(2,1,0)]),(0,[]),(1,[(0,0,2)]),(1,[(2,2,0)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(1,0,1)]),(2,[]),(4,[]),(5,[]),(7,[]),(1,[(2,0,1)]),(3,[]),(0,[(0,2,3)]),(1,[(1,0,2),(2,3,1)]),(1,[(1,1,2)]),(1,[(2,2,1)]),(0,[(2,2,3)])]
set_option maxRecDepth 16384 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,7,9,13,14,15,19,23,24,25],[0,1,2,4,5,6,8,10,11,12,16,17,18,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,128,512,8192,16384,32768,524288,8388608,16777216,33554432]
def s5_QM : List Nat := [1,2,4,16,32,64,256,1024,2048,4096,65536,131072,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 21 21 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[13,1,12,10,0,11,6,4,7,3,9,16,5,14,20,27],[37,17,24,25,26,29,66,15,19,21,22,23,28,30,33,40],[41,42,2,8,18,31,32,34,35,36,38,39,43,46,47,48],[50,53,54,55,58,44,45,49,51,52,56,57,59,60,61,62],[63,64,65,67,68,69,70,71,72,73]]
def s5_d_5:=[[0xc00ff000c00ff00,w2,w0,w1,w5],[0xc0cff0c0c0cff0c,w2,w0,w1,w5],[0xf0f0c000f0f0c00,w2,w20,w0,w5,w3],[w1l,w2,w20,w0,w5,w3],[w3w,w20,w0,w1,w5,w3],[wj,w2,w0,w6t,w5],[w1s,w2,w0,w1,w5],[w2,w0,0xf0ffc0ccf0ffc0cc,w5,w3],[0xf000c000f000c00,w2,w0,w88,w5,w3],[wj,w2,w0,0xfcfcf0fcfcfcf0fc,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 30 [0x1606b06b01e230e1,0x6b1e03001e23030e,35860587]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 10 = s5_d_5.length := rfl
set_option maxRecDepth 16384 in
def s5_d_6:=[[w2,w4y,w0,w1,w5,w3],[w3d,w2,w0,w1,w5,w3],[w2,w3x,w0,w1,w5,w3],[w2l,w2,w0,w1,w5,w3],[w2,w0,w1o,w1,w5,w3],[w6u,w2,w0,w1,w5,w3],[w2,w20,w0,w1,w2v,w5,w3],[w2,w0,w1,w6v,w5,w3],[wj,w2,w0,w1,w2v,w5],[w2,w0,w1,w6w,w5,w3],[w2,w0,w1,w5,0xffff0c0cffff0c0c],[w2,w0,w1,w89,w5],[wj,w4f,w2,w0,w1,w5],[w20,w0,w6x,w1,w5,w3],[w0,w6x,w1,w5,w3],[w2,w20,w0,w1,w8a,w5,w3],[w3y,w2,w20,w0,w1,w3],[w2,w20,w0,w1,w5,w3,w3e],[0x33ff000033ff0000,w2,w20,w0,w1,w5,w3],[w2,w20,w0,w1,w5,w3,w7],[wi,w2,w20,w0,w1,w5,w3],[w2,w20,w0,w1,w5,w3,w5u],[w4g,w2,w20,w0,w1,w5,w3],[w2,w0,w6t,w5,w3],[0x3300ff003300ff00,w2,w0,w1,w5,w3],[w2,w15,w0,w1,w5,w7],[wj,w2,w15,w0,w1,w5],[w2z,w2,w0,w5,w3,w7],[w1l,w2,w0,w5,w3],[w2,w0,w1,w25,w5,w7],[w2,w0,w1,w88,w5,w3],[w2,w0,w1,0xff003300ff003300,w5,w3],[wt,wi,w2,w0,w1,w5],[wt,w2z,w2,w0,w5,w3],[wt,w2,w0,w1,w25,w5],[w3w,w0,w1,w5,w3],[w2,0xcc00ff00cc00ff00,w0,w1,w5,w3],[wj,wi,w2,w0,w1,w5],[w2,w0,w5v,w1,w5,w3],[w2,w6y,w0,w1,w5,w3],[w2z,w2,w0,w5v,w5,w3],[w2z,w2,w6y,w0,w5,w3],[w0,w1,w5,w8b,w3],[w2,w0,w1,w5,w5w,w3],[w5x,w2,w0,w1,w5,w3],[wj,w2,w0,w1,w25],[w0,w1,w25,w5,w8b],[w2,w0,w1,w25,w5,w5w],[w5x,w2,w0,w1,w25,w5],[w2,w0,w6z,w1,w5,w3],[w2,w8c,w0,w1,w5,w3],[wj,w2,w0,w6z,w1,w5],[wj,w2,w8c,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 10) (nx := s5_x_5) (decHints s5_P 670 [0xe2000e22e02e29e0,0x90e0995e01e97e00,0xe0220e04e1b9e00e,0x3e64e5662e00e20,0xe50e066006000e6,0xe03e83e0887e066,0xe26e02e28e01e3,0xa0e21ea922a00e20,0x8e30e0b33e0b0e5a,0xa30e033002ea4e0a,0xe23e3b5e23e2b3e,0xe300fe00e20028e3,0xfe1008e35e02e200,0x300eb3e36e11e206,0xe2330e22e2b4e0fb,0xe20cbcb02e43003,0x2e27e02e22e4100,0x22acb005e1402fe,0xb122800e40e22e4,0x7b0b62280226100c,77577168755918987,0x2fe130db0010110,0xe22e19b6e35e12e2,0x114e23e1b6e30e12,0xe50e14b00e2004e2,0x9b00e24e10e20220,0x1c04e30e03e21e0,0xae3003e81e5331e,0x5e356b6b7b01fe,0xe32e1332e124e1,0x220e55e82e01e822,0xe01e81e0883ab3e0,0x1e22e05e23e00e80,0x4b10e00e20e00e8c,0x2e300222e5221e1,0x7e100e32e03e22e,0x8b04fe01e2111e21,0x883e6008e36e0566,0x64e30e12252e66e1,0x63e00e6004e11e26,0x3e92e5993e51e93e,0x4e31e7c90e3991e3,0x520e32e23e32e255,0x2e33e9331e93394e,0xe34e21e7c3324e59,0x8e3ae01e41e01e20,0x188551e1883e1de4,0xe27e10e27e81e33e,0x1be00e2112e24e13,0x5e44e3ce11e411fe,0x32e1332e188127e1,0x1e2127e11e82280e,0xe03e6211e21222e1,0x60e21e62e00e5661,0xe00e324e066003e,0xe02e2000e2026e1b,0x661e04e60e00e20,0x22e1b0e00e24e61e,6468724244510]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 53 = s5_d_6.length := by decide +kernel
def s5_d_7:=[[w2,w0,w9,w1,w5,w3],[wl,w2,w0,w1,w5,w3],[w2,w0,w1,w1k,w5,w3],[w2,w0,w1,w5,w3,w2a],[w1y,w2,w0,w1,w5,w3],[w2,w0,w1,w2v,w5,w3],[w4f,w2,w0,w1,w5,w3],[w2,w20,w0,w1,w5,w3],[w3y,w2,w0,w1,w5,w3],[w2,w15,w0,w1,w5,w3],[w2,w0,w1,w5,w3,w7],[wt,w2,w0,w1,w5,w3],[wi,w2,w0,w1,w5,w3],[w2,w0,w1f,w5,w3],[w2z,w2,w0,w1,w5,w3],[w2z,w2,w0,w5,w3],[w2,w0,w1,w5,w3,w5u],[w4g,w2,w0,w1,w5,w3],[w2,w0,w1,w25,w5,w3],[w2,w0,w1,w25,w5],[wj,w2,w0,w1,w5,w3],[wj,w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := levelStep_fast (nl := 53) (nx := s5_x_6) (decHints s5_P 579 [0x1e41e06e49e03e4,0x44e05e14ae04e4ae,0x25e0ae4be02e48e0,0xeb0bfe05e145e02e,0xe43e39e01e4fb2e0,0x5e46e02e4009e14,0x47b2e00c2e01e45e,0x8b3e0ae400fe13e,0x45e005fe48e09b0e,0xecb55a008e36e01e,0x30e71e02ea02e343,0x31e75e35aa4b001e,0xe31abbe31ea1c5e,0xe2b2e31e72b2b0e0,0x52bc2e3ac2e32c30,0x2e2775e32e2b2e05,0xc1e413c8e31e71e3,0x23ec0b0b09fe4dcc,0x20fc1245b40b0b3,0xc25b3e40b24b210d,0x41d0b6c0b3e45c24,0xb43b3b35323b3bee,0x500fe41205021545,0xb3e452522e45b41e,0xe008fe13e453b53,0xe1b0e172e1ad0e1,0x37e12d01e24e1bd1,0x5884c0afe013d6e,0x6e04d1e00e13e02d,0xe0dd2e05d0cd4e07,0xe8c6e00e1ae042,0x6d1e02e205fe0ed,0xd2e11e08d2e07d3e,0xf10e66e12e042e1f,0xd2e15665c05fe100,0x1e7de419d8e33e16,0xae42e147710011e4,0x12e320f0e310f0e3,0x1e30e702fe43e30e,0x9e31e40e73e31e47,0xe30e740f330f33e4,0xe02e4337d4d3de41,0xe159c9c6c00e308f,76808369903574532,0xdb112e01100ce11e,0x5dbdb1d3307fe00e,0xe450fae1009e36e0,0x41170f160f4e100f,0x8e3ce18d05d0e11e,0xe480f7e411bb06e4,0x1e41a0f90f113314,0xb0f8e04bb3e42e1,0x1e006fe47e0c0f0e,0xe03e49d2e03d01e4,0xf0d0f2e02e4bb046,0x3cab0ae4bb41e0e0,32320]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
def s5_x_7 := toC16 s5_d_7
theorem s5_n_7 : 22 = s5_d_7.length := rfl
def s5_d_8:=[[w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_8 : LevelN true s5_T 8 s5_d_8 := levelStep_fast (nl := 22) (nx := s5_x_7) (decHints s5_P 41 [0x7b2e4740c4fb4eb4,0xcab441c74b9b78b4,0xecdc44cc73cbcac2,0x46c5c44c0dfc75b7]) s5_cfg s5_l_7 s5_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 9 := lowSearch s5_B s5_l_8 (by decide +kernel)

def s6_T : Nat := 282605188830462956
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (361700864190383365,3,[1,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_Z : List SliceD := [(2459565876494606882,3,[2,3],false),(361700864190383365,3,[1,3],false)]
set_option maxRecDepth 16384 in
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,64,128,256,512]
def s6_QM : List Nat := [1,2,16,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 511 7 9 512 18049651735527937 9223372036854775807 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1]]
def s6_d_5:=[[w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 12 [0xe15e01e1004e14e0,1]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 502721979333871354
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (868082074056920076,3,[0,3],false) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (1080880403494997760,3,[0,1],false) := mkSlice (w := 8) s7_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_Z : List SliceD := [(4919131752989213764,3,[2,3],false),(868082074056920076,3,[0,3],false),(1080880403494997760,3,[0,1],false)]
set_option maxRecDepth 16384 in
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,128,512,1024]
def s7_QM : List Nat := [1,4,256,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,2]]
def s7_d_5:=[[w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 4 [50206688]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 241509215155913562
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (57421771435671756,3,[0,2],false) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s8_Z : List SliceD := [(1229782938247303441,3,[2,3],false),(14355442858917939,3,[0,2],false),(57421771435671756,3,[0,2],false)]
set_option maxRecDepth 16384 in
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,64,256,512]
def s8_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2]]
def s8_d_5:=[[w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 6 [42435749856]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 3238137542137097456
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (9838263505978427528,3,[2,3],false) := mkSlice (w := 3) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (12249977906276641280,3,[1,2],false) := mkSlice (w := 9) s9_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s9_Z : List SliceD := [(4919131752989213764,3,[2,3],false),(9838263505978427528,3,[2,3],false),(12249977906276641280,3,[1,2],false)]
set_option maxRecDepth 16384 in
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,32,64,128,1024,2048,8192]
def s9_QM : List Nat := [1,2,4,8,256,512,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2]]
def s9_d_5:=[[w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 8 [0x6e12e04e18e0]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 12442509728149187756
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,128]
def s10_QM : List Nat := [1,2,16,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_2:=[[w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 241734022334173136
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,6,[4,3,0,2],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,6,[2,0,3,4],false) := mkSlice (w := 2) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (71777214294589695,6,[1,4,2,0],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (6124988953138320640,3,[4,2,1],true) := mkSlice (w := 8) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (578721382704613384,3,[3,4],false) := mkSlice (w := 3) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (38281180957114504,3,[2,4],false) := mkSlice (w := 3) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (18764712120593,3,[2,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (1229764173535182848,3,[2,3],false) := mkSlice (w := 16) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (14355223815585792,3,[0,2],false) := mkSlice (w := 16) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SliceProp true s11_R s11_T (57420895262343168,3,[0,2],false) := mkSlice (w := 18) s11_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_Z : List SliceD := [(3689348814741910323,6,[4,3,0,2],false),(14757395258967641292,6,[2,0,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(71777214294589695,6,[1,4,2,0],false),(6124988953138320640,3,[4,2,1],true),(578721382704613384,3,[3,4],false),(38281180957114504,3,[2,4],false),(18764712120593,3,[2,3],false),(1229764173535182848,3,[2,3],false),(14355223815585792,3,[0,2],false),(57420895262343168,3,[0,2],false)]
set_option maxRecDepth 16384 in
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_10
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(6,[]),(7,[]),(1,[]),(0,[]),(3,[]),(8,[]),(10,[]),(2,[]),(9,[]),(4,[])]
set_option maxRecDepth 16384 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,6,7,8,9,10,11,14,15,17,19,20,22,24,25],[0,1,2,3,5,12,13,16,18,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,64,128,256,512,1024,2048,16384,32768,131072,524288,1048576,4194304,16777216,33554432]
def s11_QM : List Nat := [1,2,4,8,32,4096,8192,65536,262144,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 11 11 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,1,7,10,5,4,3,6,9,8,14,13,11,12,15],[19,20,16,17,18,21,22,23,24,25,28,26,27,29,30,31]]
def s11_d_5:=[[w5b,w1,w5,w5y],[w5c,w1,w21,w1x,w3],[w0,w1,w21,w4h,w1x,w3],[0xf0a0f000f0a0f00,w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 13 [0xe43e00e91e204fe0,13187]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 4 = s11_d_5.length := rfl
def s11_d_6:=[[w2,w0,w1,w5,w8d,w3],[w2,w0,w1,w8d,w3],[w1j,w1m,w0,w1,w5,w3],[w22,w0,w1,w21,w3],[w1m,w0,w1,w5,w21,w3],[w2,w0,w1,w5,w5y],[w70,w1,w5,w21,w3],[w5b,w1,w5,w21,w3],[w0,w1,w21,w1x,w3],[w4g,w0,w1,w5,w21,w3],[w0,w1,w5,w5y,w21,w3],[w0,w1,w5,w5y,w21],[w71,w0,w1,w5,w21],[w2,w0,w1,0xfafaf0f0fafaf0f0,w5,w3],[w2,w0,w1,w5,w3z,w3],[w2,w5c,w1,w5,w1x,w3],[w5z,w2,w1,w5,w1x,w3],[w4g,w2,w0,w1,w5,w1x,w3],[w2,w0,w1,w5,w4h,w1x,w3],[w2,w0,w1,w5,w2j,w3],[w2,w0,w1,w5,w8e,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 4) (nx := s11_x_5) (decHints s11_P 208 [0x19e0be10e02e14e0,0x101e1ae0ee1be05e,0xe28e05e20011222e,0xe32e04e400fe006f,0x2fe1de0884e21e00,0x9e20cfe01e25e00,0xb00fe02b35e20cfe,0x7e34331bde02de03,0x29e02e38e01e3ae0,0x2b03fe0332e0887e,0x2208fe0de35e2de0,0x224428e1002e12e0,0x4ce30e12e20e10e0,0x43e20e41e10b4402,0x90e40e00e93e43b4,0xe22e0990e01e900e,0x102e341e300e2445,0x7e10e010e311b810,0x3e343e13e43e15e0,1249]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
theorem s11_n_6 : 21 = s11_d_6.length := rfl
def s11_d_7:=[[w1z,w2,w0,w1,w5,w3],[w2,w0,w1,w1k,w5,w3],[w1i,w2,w0,w1,w5,w3],[w1j,w2,w0,w1,w5,w3],[w2,w0,w1,w5,w21,w3],[w0,w1,w5,w21,w3],[w22,w2,w0,w1,w5,w3],[w22,w0,w1,w5,w3],[w1m,w2,w0,w1,w5,w3],[w1y,w2,w0,w1,w5,w3],[w2,w0,w1,w5,w1x,w3],[w14,w2,w0,w1,w5,w3],[w2,w0,w16,w1,w5,w3],[w4g,w2,w0,w1,w5,w3],[w1p,w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 21) (nx := s11_x_6) (decHints s11_P 351 [0xe1551e03b2b00fe0,0x1e15e002fe16e0b,0x15e28e009fe200fe,76562417198178792,0x15e000fe12e0ee10,0xe05e10e85e2ee01e,0xe01e206fe01b0e26,0x1e34b3e00b1e200f,0x5e205fe074e06ae0,0x8b2e23e0aa1e07b1,0xe00e55b52e39b0e0,0xbbab1e30b556b332,0x12e21122be10cb33,0x1e20b3e2112200fe,0xb2212ae11e201fe1,0x8810e57e3122e150,0xe100e1dbbe10e311,0x221b6e13e20e1eb0,0x885e1244006fe14b,0xe1ae29e14e204fe0,0x5b50225e01e25e0a,0xe0334001400141e5,0x990060c992e20020,0x2e200e52e371c00,0x1e312c1e30e0fb33,0x100e30e0503fe014,0xe31e0206fe0559e0,0xe060e078e102fe01,0x13e00e120e03c02f,0xe120e14c10e309fe,0x2e130fb003fe16ba,0x330e162e17ae13ea,351720208655121]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
theorem s11_n_7 : 15 = s11_d_7.length := rfl
def s11_d_8:=[[w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := levelStep_fast (nl := 15) (nx := s11_x_7) (decHints s11_P 42 [0xb4b50b1b3b2b6776,0x76766baa5b59b8b7,0xcb5bbab57aa65675,63260973994]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 9 := lowSearch s11_B s11_l_8 (by decide +kernel)

def s12_T : Nat := 3233633873789201632
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (9838263505978427528,3,[2,3],false) := mkSlice (w := 3) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (12249977906276641280,3,[1,2],false) := mkSlice (w := 9) s12_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_Z : List SliceD := [(4919131752989213764,3,[2,3],false),(9838263505978427528,3,[2,3],false),(12249977906276641280,3,[1,2],false)]
set_option maxRecDepth 16384 in
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,64,128,1024,2048,8192]
def s12_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2]]
def s12_d_5:=[[w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 6 [8100124896]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 12660738957834976
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (578721382704613384,3,[3,4],false) := mkSlice (w := 3) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (19140590478557252,3,[2,4],false) := mkSlice (w := 2) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (47850746051952640,3,[1,2],false) := mkSlice (w := 17) s13_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(12297829382473034410,6,[2,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(56294136361779,4,[0,2,3],false),(3472328296227680304,3,[0,3,4],false),(67555025218437360,3,[0,1,4],false),(578721382704613384,3,[3,4],false),(19140590478557252,3,[2,4],false),(47850746051952640,3,[1,2],false)]
set_option maxRecDepth 16384 in
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(7,[]),(0,[]),(1,[]),(8,[]),(3,[]),(2,[]),(4,[]),(5,[])]
set_option maxRecDepth 16384 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,6,7,9,11,12,13,14,15,18,19,21],[0,1,2,3,4,8,10,16,17,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,64,128,512,2048,4096,8192,16384,32768,262144,524288,2097152]
def s13_QM : List Nat := [1,2,4,8,16,256,1024,65536,131072,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 9 9 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[4,5,0,1,6,7,2,3,8,9,10,11,14,15,12,13],[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]]
def s13_d_4:=[[w3c,w1,w12,w4h,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := rfl
def s13_d_5:=[[w3c,w1,w12,w1x,w3],[w2,w1,w12,w4h,w1x,w3],[w3c,w0,w1,w5,w4h,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 1) (nx := s13_x_4) (decHints s13_P 16 [0x9591e30e01e20e3,2318]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 3 = s13_d_5.length := rfl
def s13_d_6:=[[w2,w4i,w1,w5,w3],[w2,w0,w1,0xf0f0fafaf0f0fafa,w5,w3],[w2h,w0,w1,w5,w3],[w2,w0,w1,w5,w60,w3],[w2,w0,w1,w60,w3],[w2,w1,w12,w1x,w3],[w4g,w2,w1,w5,w12,w3],[w3o,w0,w1,w5,w3],[wu,w4z,w1,w5,w3],[wu,w3o,w1,w5,w3],[w61,w0,w1,w5,w3],[w2,w0,w1,w6t,w5,w3],[w2,w0,w1,w5,w2p,w3],[w2,w0,w1,0xf0f0fcfcf0f0fcfc,w5,w3],[w3c,w0,w1,w5,w1x,w3],[w3c,w0,w1,w5,w3],[w8f,w0,w1,w5,w1x,w3],[w2,w0,w1,w5,w4h,w1x,w3],[w2,w0,w1,w5,w2j,w3],[w2,0xccccc0c0ccccc0c0,w1,w5,w3],[0xa0a0aaaaa0a0aaaa,w0,w1,w5,w3],[w2,w0,w1,w5,w8e,w3],[0xf0f0f000f0f0f00,w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 3) (nx := s13_x_5) (decHints s13_P 195 [0xe02e34e25e012fe3,0x25e110fe37e07e30,0xe17e21e10e32e1ce,0x21e15e25e108fe25,0xaae20e0220de298e,0x5e24e83312e0500,0x8e35e112fe30e21e,0xfe35e10cfe30bfe0,0x114e82e16e25e112,0xe12e313e01e21e8,0xe31e00e5252554e0,0x3930e20e3ae08e24,0xfe35000b2202e55e,0x50e2333e08800212,0xa00b1e00e23e84e,0xde13e23e16e212e,0x110fe302fe03e19e,0xe06e14e84e13e05e,182472273]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 23 = s13_d_6.length := rfl
def s13_d_7:=[[wh,w2,w0,w1,w5,w3],[w1z,w2,w0,w1,w5,w3],[w1i,w2,w0,w1,w5,w3],[w22,w2,w0,w1,w5,w3],[w1m,w2,w0,w1,w5,w3],[w2e,w2,w0,w1,w5,w3],[w2,ww,w0,w1,w5,w3],[w4f,w2,w0,w1,w5,w3],[w2,w1,w5,w12,w3],[wu,w2,w0,w1,w5,w3],[wu,w2,w1,w5,w3],[w2,w15,w0,w1,w5,w3],[wt,w2,w0,w1,w5,w3],[w2,w0,w1,w5,w1x,w3],[w14,w2,w0,w1,w5,w3],[w2,w0,w16,w1,w5,w3],[w2,w0,w1,w5,w3,w5u],[w11,w2,w0,w1,w5,w3],[w4g,w2,w0,w1,w5,w3],[w2,w0,w1,w5,w3,w6],[w1p,w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 23) (nx := s13_x_6) (decHints s13_P 484 [0xe112fe33e17e3ce2,0x39e2130e05e3ee25,0x21e01e202fe3224e,0xfe301fe20e07e3ce,0x3300be31e01e206,0xfe31e08e302fe,0xe30dfe03300be35e,0xe092e365e35e000f,0x3be04e3ce020e0a0,0xb0e272e25e000fe,0xe1441e24b3b0afe2,0xce21e15e25e16e27,0x5fe28e122112211,0x6e31e21e15e23e1,0x42b002e20e41b41e,0xb2e372e33e61e064,0xe37e12e311333e15,0x12e63e311331100f,0x7b336b335e11e34e,0x7e03031e16633131,0x100e10e0110010e4,0x1e200e61e28b1337,0xb0e120e19b0e18e0,0x6e12e62e11e30e1a,0xbb1e18e035e10250,0x6e15e609fe020e0,0xbcb332e02203e2be,0x2e51e07eb003300d,0x331533151e41b422,0x1e022e02440e2005,0x2151e01fb1e02288,0xfe2120e00e2403fe,0x880e02207e24408,0x20c1e25e116fe20e,0x6fe06e13e20e100e,0x32e01c017e02e50,0xe2be00e13e024e06,0x2ee05e206fe004f,0x7e12c31e1771e12e,0x5e08e200e13c10e0,0x22e11e84e12b3e1,0xe016e00e31310bfe,0x4fe04c2e025e0332,0x3e105fe011007e10,24544]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
theorem s13_n_7 : 21 = s13_d_7.length := rfl
def s13_d_8:=[[w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := levelStep_fast (nl := 21) (nx := s13_x_7) (decHints s13_P 42 [0x4b43b7470b7a7669,0x7b6b6465b62b71b7,0xb4cbbb46ab69b48b,778575578906301]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 9 := lowSearch s13_B s13_l_8 (by decide +kernel)

def s14_T : Nat := 241734022334173136
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,6,[1,4,2,0],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (578721382704613384,3,[3,4],false) := mkSlice (w := 3) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (38281180957114504,3,[2,4],false) := mkSlice (w := 3) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (18764712120593,3,[2,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (1229764173535182848,3,[2,3],false) := mkSlice (w := 16) s14_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_Z : List SliceD := [(71777214294589695,6,[1,4,2,0],false),(578721382704613384,3,[3,4],false),(38281180957114504,3,[2,4],false),(18764712120593,3,[2,3],false),(1229764173535182848,3,[2,3],false)]
set_option maxRecDepth 16384 in
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,6,7,8,9,10,11,14,15,17,19,20,22,24,25],[0,1,2,3,5,12,13,16,18,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,64,128,256,512,1024,2048,16384,32768,131072,524288,1048576,4194304,16777216,33554432]
def s14_QM : List Nat := [1,2,4,8,32,4096,8192,65536,262144,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 5 5 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,3,1,4]]
def s14_d_7:=[[w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 21 [0x21e30e02e23e15e0,0xe1224401e11e]) s14_cfg (LevelN_nil true s14_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 13194139536384000
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (4919131752989213764,5,[2,3,4],false) := mkSlice (w := 2) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (2314885530818453536,3,[3,4],false) := mkSlice (w := 5) s15_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_Z : List SliceD := [(4919131752989213764,5,[2,3,4],false),(71776119077928960,3,[0,1,2],false),(2314885530818453536,3,[3,4],false)]
set_option maxRecDepth 16384 in
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(0,1,2)]),(0,[(0,1,2),(2,0,3)]),(0,[(1,1,2)]),(0,[(1,1,2),(0,0,3)]),(0,[(2,1,2)]),(0,[(2,2,1),(2,1,2)]),(0,[(2,2,1)])]
set_option maxRecDepth 16384 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[13,14,15,17,18,19,21],[0,1,2,3,4,5,6,7,8,9,10,11,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8192,16384,32768,131072,262144,524288,2097152]
def s15_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 10 10 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,0,10,12,13,15,16,3,5,7,9,11,14,17,22,1],[4,6,8,18,19,20,21]]
def s15_d_4:=[[w1p,w2,w0,w50,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := rfl
def s15_d_5:=[[0xf0000000f00000,w2,w0,w1,w5,w3],[w2,w0,w1,w5,0xff0f0000ff0f0000,w3],[w14,w2,w0,w1,w25,w3],[w14,w1p,w2,w0,w1,w3],[w2,w0,w1,w5,w2j,w3],[w2,w0,w16,w1,w5,w6],[w1p,w2,w0,w16,w1,w5],[w5d,w2,w0,w1,w5,w3],[w5d,w2,w0,w5,w3],[w2,w0,w8g,w1,w5,w3],[w2,w0,w8g,w5,w3],[w2,w0,w50,w1,w5,w3],[wj,w1p,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 1) (nx := s15_x_4) (decHints s15_P 21 [0xb005b5b0e011e010,0x7b7b20e02006b6]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 13 = s15_d_5.length := rfl
def s15_d_6:=[[w2,w0,w1f,w1,w5,w3],[w14,w2,w0,w1,w5,w3],[w2,w0,w16,w1,w5,w3],[w11,w2,w0,w1,w5,w3],[w2,w0,w1,w25,w5,w3],[w2,w0,w1,w5,w3,w6],[wj,w2,w0,w1,w5,w3],[w1p,w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 13) (nx := s15_x_5) (decHints s15_P 130 [0x13e0111e00e109e1,0xe10110b00211005e,0x11021b0e07e14301,0x3e0105e165101100,0x7101e700110e02e1,0x8b02b10100106e,0x52e8101105e85e03,0xe95e010100ab09b0,0x3b1e0991e0bb1105,0xe0640aa2e01125ea,946]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 8 = s15_d_6.length := rfl
def s15_d_7:=[[w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 8) (nx := s15_x_6) (decHints s15_P 14 [0xb141310b120cfe4b,177745]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 17957911103786144
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,6,[0,3,2,4],false) := mkSlice (w := 2) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (5787213827046133840,5,[1,3,4],false) := mkSlice (w := 4) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (187647121205930,3,[1,2,3],false) := mkSlice (w := 1) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (264913582878960,3,[1,0,3],false) := mkSlice (w := 4) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (289360691352306692,3,[3,4],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (578721382704613384,3,[3,4],false) := mkSlice (w := 3) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (38281180957114504,3,[2,4],false) := mkSlice (w := 3) s16_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_Z : List SliceD := [(14757395258967641292,6,[0,3,2,4],false),(5787213827046133840,5,[1,3,4],false),(187647121205930,3,[1,2,3],false),(264913582878960,3,[1,0,3],false),(289360691352306692,3,[3,4],false),(578721382704613384,3,[3,4],false),(38281180957114504,3,[2,4],false)]
set_option maxRecDepth 16384 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(5,[]),(6,[]),(0,[]),(1,[(1,1,2)]),(1,[(1,1,2),(0,0,3)]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,7,10,11,14,15,16,17,18,19,20,21],[0,1,2,3,4,6,8,9,12,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,128,1024,2048,16384,32768,65536,131072,262144,524288,1048576,2097152]
def s16_QM : List Nat := [1,2,4,8,16,64,256,512,4096,8192,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 9 9 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[3,1,0,5,7,2,6,8,9,10,11,12,4,13]]
def s16_d_5:=[[w71,w0,w1,w5,w3],[w0,0xf0f0a0a0f0f0a0a0,w5,w3],[w2,wg,w1,w5,w3,w6],[w2,wg,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 18 [0x62e01e506fe01e2,27395100256]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 4 = s16_d_5.length := rfl
def s16_d_6:=[[w0,w1,w5,w21,w3],[w0,w1,w5,w3,w2a],[w14,w2,w0,w5,w3],[w2,w0,w1,w5,w3,w6],[w1p,w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 4) (nx := s16_x_5) (decHints s16_P 69 [0x5fe085e09e105fe0,0x9e50be2de094e50,0xe30e0331e07e23e,0x34e00ba0e00e30e0,0xe02444e00e40e01e,0xe0440e0770e02e71,65]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 5 = s16_d_6.length := rfl
def s16_d_7:=[[w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 5) (nx := s16_x_6) (decHints s16_P 19 [0x15e1b4e192e189e1,47281955805726]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 777697768646569984
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,16,17),(1,20,22),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,6,[0,2,4,3],false) := mkSlice (w := 2) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (12297829382473034410,6,[1,3,4,2],false) := mkSlice (w := 1) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (71776119077928960,3,[1,0,2],false) := mkSlice (w := 16) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (4629771061636907072,3,[3,4],false) := mkSlice (w := 6) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (9259542123273814144,3,[3,4],false) := mkSlice (w := 7) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (2449995581255328256,3,[2,4],false) := mkSlice (w := 9) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (9799982325021313024,3,[2,4],false) := mkSlice (w := 11) s17_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_Z : List SliceD := [(14757395258967641292,6,[0,2,4,3],false),(12297829382473034410,6,[1,3,4,2],false),(14757170082422194176,3,[0,2,3],false),(71776119077928960,3,[1,0,2],false),(4629771061636907072,3,[3,4],false),(9259542123273814144,3,[3,4],false),(2449995581255328256,3,[2,4],false),(9799982325021313024,3,[2,4],false)]
set_option maxRecDepth 16384 in
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(6,[]),(3,[]),(0,[]),(2,[]),(5,[]),(7,[])]
set_option maxRecDepth 16384 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[12,13,14,15,17,19,22,23,25,27],[0,1,2,3,4,5,6,7,8,9,10,11,16,18,20,21,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4096,8192,16384,32768,131072,524288,4194304,8388608,33554432,134217728]
def s17_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,65536,262144,1048576,2097152,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 8 8 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,2,3,6,10,11,9,12,5,7,8,13,15,17,18,14],[19,21,1,16,20,4,22,24,23,25,26,27]]
def s17_d_3:=[[0xc0f0f000c0f0f0,w1i,w5,w3],[wu,w8h,w1,w3],[wj,w8i,w2,w1],[w2,w40,w50,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 4 = s17_d_3.length := rfl
def s17_d_4:=[[0xc4c40000c4c40000,w1,w5e,w5,w3],[wu,w1,w5e,w5,w3],[w15,w1,w5e,w5,w3],[w1i,w1,w5,w72,w3],[wj,wu,w1i,w1,w3],[w5d,w1i,w0,w5,w3],[w8h,w0,w1,w5,w3],[w2,0xf0300000f0300000,w1,w5,w3],[w8i,w2,w1,w5,w3],[w2,w40,w16,w5,w3],[wj,w2,w40,w1,w3],[0xc0f0f000c0f0f0,w2,w1,w5,w3],[wu,w2,w50,w1,w3],[w2,w8j,w1f,w16,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 4) (nx := s17_x_3) (decHints s17_P 17 [0x5a04150340660a0,14]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 14 = s17_d_4.length := rfl
def s17_d_5:=[[w0,w1,w5e,w5,w3],[wu,w1i,w1,w5,w3],[w1i,w15,w1,w5,w3],[w1i,w0,w1,w25,w5,w3],[wj,w1i,w0,w1,w5,w3],[wu,w1m,w1,w5,w3],[w1m,w15,w1,w5,w3],[w2,w40,w1,w5,w3],[w2,w1,w5,w72,w3],[wu,w2,w1f,w1,w3],[wu,w2,w16,w1,w5,w3],[wj,wu,w2,w1,w3],[w38,w2,w1,w5,w3],[w2,w15,w1f,w1,w3],[w2,w15,w16,w1,w5,w3],[w5f,w2,w1f,w1,w3],[w2,w0,w1f,w16,w3],[w2,w8j,w16,w1,w5,w3],[w5d,w2,w0,w1,w5,w3],[w2,w0,w50,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 14) (nx := s17_x_4) (decHints s17_P 190 [0x62e051ce04600a00,0xe01e90044e07100,0x221e071004b0b01,0xe9001e3220e0222e,0xe10e010e00e11e01,0x2b110e08b1b1e00,0xe15b1b10e2513b1,0xe10e01e21e0113e2,0xe210032b1b11e20,0x271223b0e19b2211,0x2880e32e00e10e82,0x322111e00e20e02,0xe10e01e21e0281e,0x3e206b0e22e033e2,0xb001036b080e0300,140039488288]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 20 = s17_d_5.length := rfl
def s17_d_6:=[[w1i,w0,w1,w5,w3],[w1m,w0,w1,w5,w3],[w2,ww,w1,w5,w3],[wu,w2,w1,w5,w3],[w2,w15,w1,w5,w3],[w2,w0,w1f,w1,w5,w3],[w2,w0,w1f,w1,w3],[w14,w2,w0,w1,w3],[w2,w0,w16,w1,w5,w3],[w11,w2,w0,w1,w5,w3],[w2,w0,w1,w25,w5,w3],[wj,w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 20) (nx := s17_x_5) (decHints s17_P 232 [0xbe040067e0a02fe0,0xb6e033de01715,0x5e303fe01e2de04b,0x8b5e11bae18e04e1,0xe12b2e10b3e161e1,0x146e15b1e10223b1,0x6b105e19b6e14b3e,0xe37e06e1022bb1e1,0xe01e22b13e01e13,0x3ae05e34e22e11e2,0xe2112e06b5e0db2e,0xe09e10be11e0cb01,0x6e02e32e01e15e34,0xe20bb3b5e01eb33,0xe3021e0cb20e0211,0x33e03e2021885e02,0x21e151002201e21e,0x122fb0223e13e912,0x20e12e90022e15e2,0xb2e9122711e20c00,505482789]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 12 = s17_d_6.length := rfl
def s17_d_7:=[[w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 12) (nx := s17_x_6) (decHints s17_P 32 [0x401e7b63e7ba5e7b,0x4b0b1eab71155eab,0x5b13b02b08b01b11,1]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 774894838628809408
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[0,2]],[6,7,9,11,12,13,14,15,22,23,25,27],[0,1,2,3,4,5,8,10,16,17,18,19,20,21,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [64,128,512,2048,4096,8192,16384,32768,4194304,8388608,33554432,134217728]
def s18_QM : List Nat := [1,2,4,8,16,32,256,1024,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,0,3,21,6,17,19,55,5,7,9,10,11,12,20,26],[30,31,33,37,38,54,87,2,8,13,14,15,22,23,27,32],[34,36,39,40,41,42,45,50,51,52,53,4,16,18,24,25],[29,35,43,44,46,49,56,57,58,60,61,66,69,70,75,76],[90,147,28,48,59,62,65,67,68,71,72,73,74,77,78,79],[80,82,83,93,95,96,97,98,101,102,103,104,106,111,113,115],[120,123,124,126,127,130,133,140,143,144,146,149,150,151,154,158],[159,162,164,165,166,173,174,175,176,179,180,183,186,187,188,190],[191,193,194,196,200,201,202]]
def s18_d_2:=[[w2b,w34,w3],[w23,w2b,w25],[0xccffcc00ccffcc,w23,w1],[w2,w2b,w8k],[w8l,w1f,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 5 = s18_d_2.length := rfl
set_option maxRecDepth 16384 in
def s18_d_3:=[[w2b,w1k,w5,w3],[w1,0xfac8fac8fac8fac8,w5,w3],[w1,0xf5c4f5c4f5c4f5c4,w5,w3],[wu,w1,w34,w3],[0x3a3a3a3a3a3a3a3a,w1,w5,w3],[w23,w2b,w5,w3],[w23,w1,w25,w12],[0xaaccaaccaaccaacc,w1,w5,w3],[wr,w1,w34,w3],[w30,w2b,w5,w3],[w3d,w1,w34,w3],[w2,w2b,w16,w5],[w11,w2,w2b,w5],[w2,w2b,w5,w8m],[w73,w0,w1,w34],[w2b,0xfaeafaeafaeafaea,w5,w3],[0x4cc04cc04cc04cc,w1,w34,w3],[w2,0xf0c00000f0c00000,w2b,w5],[0xf0c00000f0c0,w2,w2b,w5],[w2,w2b,w25,w5],[w11,w0,w1,w34],[w2,w2b,w5,w3],[w2,w1,w8k,w12],[0xccffcc00ccffcc,w2,w1,w5],[w2,w1,w5,0xffcc00ccffcc00cc],[0xace0ace0ace0ace,w1,w5,w3],[w11,w1i,ww,w5],[wu,0xf00ff000f00ff00,w2,w1],[w2,w1,w25,w60],[w8l,w1,w5,w3],[w23,ww,w1f,w3],[0xba30ba30ba30ba30,w1,w5,w3],[w11,w0,w8n,w5],[0x7530753075307530,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 5) (nx := s18_x_2) (decHints s18_P 13 [0xd0d9cb20212cb001,0]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 34 = s18_d_3.length := rfl
set_option maxRecDepth 16384 in
def s18_d_4:=[[wu,w2,w1,w5,w3],[wu,w2,w1,w12,w3],[w30,w0,w1,w5,w3],[w3d,w2,w1,w5,w3],[w2,w0,w2b,w5,w3],[w41,w2,w0,w1,w3],[w2,w0,w1,0xfafa0000fafa0000,w5],[w73,w2,w0,w1,w5],[w1,w1k,w5,w12,w3],[wu,w1,w1k,w5,w3],[w23,w1,w5,w12,w3],[wr,w1,w1k,w5,w3],[w30,w1,w5,w12,w3],[w3d,w1,w1k,w5,w3],[w2,w2b,w1,w5,w3],[w2,w2b,w5,w12,w3],[w2,w2b,w5,w3],[0x30003000300030,w2,w1,w5,w3],[w41,w0,w1,w1k,w3],[w2,w16,w1,w5,w12],[w11,w2,w1,w5,w12],[w2,w1,w25,w5,w12],[w11,w0,w1,w1k,w5],[w2,w1,w5,w8m,w12],[w73,w0,w1,w1k,w5],[w2,w8o,w1,w5,w3],[w3o,w0,w1,w5,w3],[w2,w0,w1,w5,w3p],[w2,w0,w1,w5e,w5],[wu,w4z,w1,w5,w3],[wu,w3o,w1,w5,w3],[w62,w2,w1,w5,w3],[w2,w40,w1,w5,w3],[w2,w1,w5,w12,w3],[wu,w2,w1,w5,w3p],[wu,w2,w1,w5,w72],[wu,w1i,w1,w5,w3],[wu,w23,w1,w5,w3],[wu,w5g,w1,w5,w3],[wu,w2,w16,w1,w5],[w11,wu,w2,w1,w5],[wu,w2,w1,w25,w5],[w11,w1i,w0,w1,w5],[w2,w74,w1,w5,w3],[w2h,w0,w1,w5,w3],[wr,w2,ww,w5,w3],[w23,w74,w1,w5,w3],[w2h,ww,w1,w5,w3],[w2,w1,w5,w60,w3],[wr,w2,w1,w5,w3],[w23,ww,w1,w5,w3],[wr,w23,w1,w5,w3],[w23,w0,w1f,w1,w3],[w14,w23,w0,w1,w3],[w23,w0,w16,w1,w5],[w11,w23,w0,w1,w5],[w23,w0,w1,w25,w5],[w11,w2,ww,w1,w5],[w2,w0,w1,0xfcfc0000fcfc0000,w5],[0xfcfc0000fcfc,w2,w0,w1,w5],[w23,w0,w1,w5,w3],[w2,w0,w1,w5,w8p],[w2,w0,w1,w89,w5],[w2,w75,w1,w5,w3],[w8q,w2,w1,w5,w3],[wr,w4j,w1,w5,w3],[wr,w51,w1,w5,w3],[w2,w1,w5,w63,w3],[wr,w5g,w1,w5,w3],[wr,w2,w16,w1,w5],[w11,wr,w2,w1,w5],[wr,w2,w1,w25,w5],[w11,w5g,w0,w1,w5],[w2,w1,w52,w5,w3],[w4d,w0,w1,w5,w3],[w2,w0,0xf0000000f0000000,w1,w5],[0xf0000000f000,w2,w0,w1,w5],[w3c,w0,w1,w5,w3],[w5z,w2,w1,w5,w3],[w2,w0,w1,w5,w4h],[0xfff00000fff0,w2,w0,w1,w5],[w2,w5v,w1,w5,w3],[w4k,w0,w1,w5,w3],[w2,w0,w1,w5,w8r],[w2,w0,w1,0xf0ff0000f0ff0000,w5],[w2,w1,w5,w5w,w3],[w5x,w2,w1,w5,w3],[w11,w2,w0,w16,w5],[w2,w1,w25,w5,w5w],[w5x,w2,w1,w25,w5],[w11,w2,w0,w1,w5],[w5d,w2,w0,w1,w5],[wa,w0,w1,w5,w3],[0x3333303033333030,w2,w1,w5,w3],[w2,w6z,w1,w5,w3],[w76,w0,w1,w5,w3],[w11,w8s,w0,w1,w5],[w11,w76,w0,w1,w5],[w2,w0,w16,w1,w5],[w2,w0,w50,w1,w5],[w2,0xcfcfcccccfcfcccc,w1,w5,w3],[w8t,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 34) (nx := s18_x_3) (decHints s18_P 65 [0xadb9c489b26c05c1,0xfeb8da2b1b8b10b,0x73ab62d5ac8cc0c8,0xeb3bdd2c642b1c1b,0xcd3d3c9bed94d3fb,0xf5b76b5b5d70f34b,0xdfd34c7b00f4b4a0,11]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 102 = s18_d_4.length := by decide +kernel
def s18_d_5:=[[wh,w2,w0,w1,w5,w3],[w2,w0,w9,w1,w5,w3],[w8,w2,w0,w1,w5,w3],[w1z,w2,w0,w1,w5,w3],[w2,w0,w1,w1k,w5,w3],[w2,w1,w5,w12,w3],[wu,w2,w0,w1,w5,w3],[wu,w2,w1,w5,w3],[w3y,w2,w0,w1,w5,w3],[w23,w2,w0,w1,w5,w3],[w23,w0,w1,w5,w3],[w2,w0,w1,w2v,w5,w3],[w22,w2,w0,w1,w5,w3],[wr,w2,w0,w1,w5,w3],[wr,w2,w1,w5,w3],[w1m,w2,w0,w1,w5,w3],[w2,w0,w1,w5,w3,w2a],[w2e,w2,w0,w1,w5,w3],[wi,w2,w0,w1,w5,w3],[w2,w0,w1f,w1,w5,w3],[w2,w0,w1,w5,w1x,w3],[w14,w2,w0,w1,w5,w3],[w2,w0,w16,w1,w5,w3],[w2,w0,w16,w1,w5],[w2,w0,w1,w5,w3,w5u],[w11,w2,w0,w1,w5,w3],[w11,w2,w0,w1,w5],[w1p,w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 102) (nx := s18_x_4) (decHints s18_P 152 [0x94812f202ff1fe1f,0xb42f2b32f0b22fdb,0xf3013b652f51d0cf,0x2f3c4b92f82f2c72,0xd5c7b04c6b5b5d0a,0x2f9c8c7c9b8b6ca6,0x3f9d60ff2f7d7be,0xdccc23f60fb2f13f,0x53fbd7abfcec8b0b,0x3f73ffded90fddad,0x3fbc00fb0fbc93f8,0xfd0fdcc2f1b5c0f6,0x1fc3fb3fe0f20f10,0xf30f33fd3f01fec1,0x1f31fe3ff3f21f40,0x71f56b61f04f51f4,0x44fbb34f24ffc14f,0x3fa3fabd2f62f54f,0xf30f50fbb7c610f4,0x1f84f50f81f74f64,0xfc1fbbb1fa1fbb9,0xfcdf0f7ac1ca4f4,0x94fd1fb4f8c3b2]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 28 = s18_d_5.length := rfl
def s18_d_6:=[[w2,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 28) (nx := s18_x_5) (decHints s18_P 52 [0xc6d5c7b0d25bcb01,0x1d0cac9c2b7c0ba6,0xbfbeb8c1b9b8b9d5,0x2dbc8d7ddb9484c6,0x4b4d3d2c1cad33b6,0x3cabfcecdccc7]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 552825289704212396
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (723401728380766730,3,[1,3],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_Z : List SliceD := [(14757395258967641292,3,[3,2,0],true),(71777214294589695,3,[0,1,2],false),(2459565876494606882,3,[2,3],false),(723401728380766730,3,[1,3],false)]
set_option maxRecDepth 16384 in
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[])]
set_option maxRecDepth 16384 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,128,256,512,1024]
def s19_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[1,0,3,2,5,4,6,7,8,9,10,11,12,13]]
def s19_d_3:=[[w4e,w8u,w2v,w5],[w5h,w4e,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 2 = s19_d_3.length := rfl
def s19_d_4:=[[w4e,w0,w1,w5],[w5h,w2,w0,w1,w5],[w4e,w1,w2v,w5],[w2,w1,w6v,w2v,w5],[w5h,w2,w1,w2v,w5],[w8v,w2,w0,w1,w5],[w8w,w0,w1,w5],[w2,w0,w1,w8x,w5],[w3c,w0,w1,w5,w1x],[w3c,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 25 [0x2422e15012001100,2062174724612]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 10 = s19_d_4.length := rfl
def s19_d_5:=[[w23,w2,w0,w1,w5],[w22,w2,w0,w1,w5],[w2,w0,w1,w2v,w5],[w2,w1,w2v,w5],[w4f,w2,w1,w5],[w2,w0,w1,w5,w12],[w3y,w2,w0,w1,w5],[w2,w0,w1,w5,w1x],[w2z,w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 10) (nx := s19_x_4) (decHints s19_P 119 [0x3001100337e02e13,0x12e0300e13e01e13,0x21210e07e1526e01,0xe017e064e0242311,0x11e09e103e128271,0x4e192200e21e125e,0x1121e1020b0e2a12,0x1214e02b1b0e0122,0x312213e00e30e02,862]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 9 = s19_d_5.length := rfl
def s19_d_6:=[[w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 9) (nx := s19_x_5) (decHints s19_P 22 [0x8176004051e01e1,115975692689]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 12448139313584057536
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[],[2]],[6,7,10,11,13,15],[0,1,2,3,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [64,128,1024,2048,8192,32768]
def s20_QM : List Nat := [1,2,4,8,16,32,256,512,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,2,3,4,6,9,1,7,8,11,12,14,15,19,21,22],[23,24,26,27,33,5,10,13,16,17,18,20,25,28,29,30],[31,34,36,39,42,51]]
def s20_d_2:=[[w2,w5c,w1f]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 1 = s20_d_2.length := rfl
def s20_d_3:=[[w2,w0,w64,w5],[w1b,w2,w0,w1],[w1j,w1z,w0,w5],[w1j,w0,w1,w5],[0xa000a000a000a000,w0,w1,w5],[0x50f050f050f050f0,w0,w1,w5],[w1z,ww,w0,w5],[wu,w23,w0,w1],[w1z,w0,w1,w5],[0x5000500050005000,w0,w1,w5],[w77,w0,w1,w5],[w4e,w0,w1,w5],[0x5454545454545454,w0,w1,w5],[w2,w0,w2b,w5],[w5h,w2,w0,w1],[w4z,w0,w1,w5],[0xa2a2a2a2a2a2a2a2,w0,w1,w5],[w2,w1,w52,w5],[w5f,w2,w1,w5],[w2,w0,w1f,w1x],[w3c,w0,w1,w5],[w8f,w0,w1,w5],[w2,w5c,w1,w5],[w5z,w2,w1,w5],[w5i,w0,w1,w5],[0xa0aaa0aaa0aaa0aa,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 1) (nx := s20_x_2) (decHints s20_P 2 [0]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 26 = s20_d_3.length := rfl
def s20_d_4:=[[wh,w2,w0,w1,w5],[w2,w0,w9,w1,w5],[w8,w2,w0,w1,w5],[wl,w2,w0,w1,w5],[w1z,w2,w0,w1,w5],[w1z,w0,w1,w5],[w2,w0,w1,w1k,w5],[w22,w2,w0,w1,w5],[w1j,w2,w0,w1,w5],[w1j,w0,w1,w5],[w2,ww,w0,w1,w5],[w2,w0,w1,w2v,w5],[wu,w2,w0,w1,w5],[wr,w2,w0,w1,w5],[w2,w0,w1f,w1,w5],[w2,w0,w1,w5,w1x],[w14,w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 26) (nx := s20_x_3) (decHints s20_P 38 [0x29b45c321167b8b0,0xb0b8ca947c58116c,0x3b0c2bfbeb5379c1,740532378443]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 17 = s20_d_4.length := rfl
def s20_d_5:=[[w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 17) (nx := s20_x_4) (decHints s20_P 28 [0x4b3b586b4ab32160,0x8bcb3c9bb7b1c75b,0x9bdb1b0b4ca2c]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 641772739575154920
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[0]],[3,5,6,7,11],[0,1,2,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [8,32,64,128,2048]
def s21_QM : List Nat := [1,2,4,16,256,512,1024,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 2047 5 11 2048 17600780175361 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,3,7,21,2,4,14,25,5,8,9,10,11,12,16],[19,20,22,23,24,6,13,15,17,26,27,32,33,34,39,40],[41,44,45,46,48,49]]
def s21_d_2:=[[wh,w64,w5],[w1b,wh,w1],[w14,w2h,w0],[w14,w4d,w0],[w4d,w5f,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 5 = s21_d_2.length := rfl
def s21_d_3:=[[wh,w9,w1,w5],[w2,w0,w64,w5],[w8y,w2,w0,w5],[w2,w0,w1t,w1],[w1b,w2,w0,w1],[w2,w5a,w1,w5],[w2h,w0,w1,w5],[w14,w1z,w2,w0],[w4e,w0,w1,w5],[w3d,w2,w1,w5],[w2,w0,w1,w34],[w41,w2,w0,w1],[w2,w0,w1,w8z],[w2,w0,w1,w6w],[w14,w1i,w2,w0],[w2,w75,w1,w5],[w8w,w0,w1,w5],[w2,w0,w8x,w5],[w77,w2,w0,w5],[w2,w1,w52,w5],[w4d,w0,w1,w5],[w14,w2,w0,w1f],[w2,w1f,w1,w52],[w4d,w0,w1f,w1],[w14,w2,w0,w1],[w2,w0,w1f,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 5) (nx := s21_x_2) (decHints s21_P 11 [2654863691792]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 26 = s21_d_3.length := rfl
def s21_d_4:=[[wh,w2,w0,w1,w5],[w2,w0,w9,w1,w5],[w8,w2,w0,w1,w5],[w1z,w2,w0,w1,w5],[w2,w0,w1,w1k,w5],[w1i,w2,w0,w1,w5],[wr,w2,w0,w1,w5],[w23,w2,w0,w1,w5],[w2,w0,w1,w5,w21],[w22,w2,w0,w1,w5],[w3y,w2,w0,w1,w5],[w2,w0,w1f,w1,w5],[w2,w0,w1f,w1],[w2,w0,w1,w5,w1x],[w14,w2,w0,w1,w5],[w14,w2,w0,w1],[w2z,w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 26) (nx := s21_x_3) (decHints s21_P 40 [0x1b0b2c30c9625100,0xc6cdb4b5c73c3b2b,0xac7b8b9c48c5b6b7,0x84c1c738449b9b4]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 17 = s21_d_4.length := rfl
def s21_d_5:=[[w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 17) (nx := s21_x_4) (decHints s21_P 26 [0xfb0ba38b9625b510,0x2b1beb89bab7b46b,20346026811]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 200413241481364168
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [8,64,128,512]
def s22_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 4095 4 12 4096 68736258049 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[7,0,1,6,2,3,4,5,12,13,16,17,20,21,22,23],[24,8,9,10,11,14,15,18,19,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],[48,49,50,51]]
def s22_d_2:=[[w1i,w4y,w5],[w41,w1i,w0],[0xcacacacacacacaca,w0,w5],[w0,w65,w1k],[w4y,w1,w34],[w41,w3d,w1],[w1k,w52,w5],[0xafa0afa0afa0afa,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 8 = s22_d_2.length := rfl
set_option maxRecDepth 16384 in
def s22_d_3:=[[w2,w0,w8u,w5],[w78,w2,w0,w5],[w2,w0,w64,w5],[w8y,w2,w0,w5],[w2,w0,w1t,w1],[w1b,w2,w0,w1],[w1i,w0,w1,w5],[w1i,w0,w1k,w5],[w2,w4y,w1,w5],[w3d,w2,w1,w5],[w2,w0,w1,w34],[w41,w2,w0,w1],[w0,w1k,w2v,w5],[wr,w0,w1k,w5],[w4y,w1,w1k,w5],[w3d,w1,w1k,w5],[w0,w1f,w1k,w5],[w2z,w0,w1k,w5],[w0,w1,w34,w1k],[w41,w0,w1,w1k],[w0,w1,w1k,w5],[w1i,ww,w0,w5],[w1i,w4f,w0,w5],[w1i,w0,w5,w1x],[w14,w1i,w0,w5],[w2,w0,0xf0faf0faf0faf0fa,w5],[w2,w0,0xf050f050f050f050,w5],[w2,w75,w1,w5],[w8q,w2,w1,w5],[w2,w0,w8n,w5],[w77,w2,w0,w5],[w0,w3f,w1,w5],[w2h,w0,w1,w5],[w4j,w0,w1,w5],[w51,w0,w1,w5],[w2,w0,w1,w63],[w2,w0,w65,w1],[w0,w6x,w1,w5],[0x22aa22aa22aa22aa,w0,w1,w5],[w2,w0,w8a,w5],[w66,w2,w0,w5],[w30,w0,w1,w5],[w5j,w0,w1,w5],[w2,w0,w2b,w5],[w8v,w2,w0,w5],[wu,w3y,w2,w1],[w0,w1,0xfaaafaaafaaafaaa,w5],[w4d,w0,w1,w5],[w2,w1,w52,w5],[w5f,w2,w1,w5],[w5i,w0,w1,w5],[w4k,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 8) (nx := s22_x_2) (decHints s22_P 18 [0x427603761542121,53]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_3 : 52 = s22_d_3.length := by decide +kernel
def s22_d_4:=[[wh,w2,w0,w1,w5],[w2,w0,w9,w1,w5],[w8,w2,w0,w1,w5],[wl,w2,w0,w1,w5],[w1z,w2,w0,w1,w5],[w2,w0,w1,w1k,w5],[w0,w1,w1k,w5],[w1i,w2,w0,w1,w5],[w1i,w0,w1,w5],[w1j,w2,w0,w1,w5],[w23,w2,w0,w1,w5],[w2,w0,w1,w5,w21],[w22,w2,w0,w1,w5],[w5g,w2,w0,w1,w5],[w2,ww,w0,w1,w5],[w2,w0,w1,w2v,w5],[w4f,w2,w0,w1,w5],[wr,w2,w0,w1,w5],[w2,w20,w0,w1,w5],[w2,w0,w1,w5,w12],[wu,w2,w0,w1,w5],[w3y,w2,w0,w1,w5],[w2,w0,w1f,w1,w5],[w2,w0,w1,w5,w1x],[w14,w2,w0,w1,w5],[w2z,w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 52) (nx := s22_x_3) (decHints s22_P 66 [0x9b8b7b6b03765421,0xdbcb0ba03bbab98,0xbeb1b5b4b3b2b1b0,0x82b5c4c3c2c1c0cf,0xcbcac99c8c7c6c3b,0xd2d2d1d0dfcecdcc,0x5b8d7d4b6d5da4d3,11]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 26 = s22_d_4.length := rfl
def s22_d_5:=[[w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 26) (nx := s22_x_4) (decHints s22_P 26 [0x9b8b7b6b03765421,0xb1bdbcb0babbab98,63178060722]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 1934888513964743386
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,64,128,512,2048,4096]
def s23_QM : List Nat := [1,4,32,256,1024,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3,4,24,5,6,22,23,52,7,25,26,29,47],[8,9,10,11,12,13,14,15,16,17,18,19,20,21,27,28],[32,33,36,41,42,45,46,48,50,54,58,30,31,34,35,37],[38,39,40,43,44,49,51,53,55,56,57,59,60]]
def s23_d_1:=[[w3f,w40],[w2h,w66],[0xea2aea2aea2aea2a,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_1 : LevelN true s23_T 1 s23_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1 := toC16 s23_d_1
theorem s23_n_1 : 3 = s23_d_1.length := rfl
def s23_d_2:=[[w2,0xee22ee22ee22ee22,w1],[wu,w3f,w1],[w2h,w20,w1],[w66,w2,ww],[w2,ww,w40],[w62,w3f,w1],[w2h,w79,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 3) (nx := s23_x_1) (decHints s23_P 8 [302121232]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 7 = s23_d_2.length := rfl
set_option maxRecDepth 16384 in
def s23_d_3:=[[wh,w2,w20,w1],[wu,w2,w9,w1],[w2,w0,w1t,w1],[w1b,w2,w0,w1],[w2,w0,w1,0xff22ff22ff22ff22],[w2,w0,0xdd00dd00dd00dd00,w1],[w8,w2,w20,w1],[wu,wl,w2,w1],[w2,w4y,w1,w5],[w3d,w2,w1,w5],[w2,w0,w1,w34],[w41,w2,w0,w1],[w2,w8o,w1,w5],[w2,0xc4c4c4c4c4c4c4c4,w1,w5],[w2,w0,w1,w8z],[w2,w0,w1,0xf500f500f500f500],[w2,w74,w1,w5],[0x44cc44cc44cc44cc,w2,w1,w5],[w2,w70,w1,w5],[w5b,w2,w1,w5],[w0,w3f,w1,w5],[w2h,w0,w1,w5],[w2,w79,w0,w1],[w62,w2,w0,w1],[wr,w2,ww,w5],[w2,ww,w20,w1],[wu,w2,ww,w1],[ww,w3f,w1,w5],[w2h,ww,w1,w5],[wr,w2,w1,w5],[w2,w79,ww,w1],[w62,w2,ww,w1],[w2,ww,w1f,w1],[w14,w2,ww,w1],[w2,w0,w1,w6v],[w5h,w2,w0,w1],[w2,ww,w1,w5],[w2,w0,w1,0xff0cff0cff0cff0c],[w2,w0,w1,w6w],[w2,w0,w1,w63],[w2,w0,w65,w1],[wr,w2,w20,w1],[wu,wr,w2,w1],[wr,w2,w1,w63],[wr,w2,w65,w1],[wr,w2,w1f,w1],[w14,wr,w2,w1],[wu,w2,w20,w1],[wu,w2,w0,w1],[w66,w2,w0,w1],[w2,w20,w0,w1],[w2,w0,w40,w1],[w14,w2,w0,w1f],[w5f,w2,w0,w1],[w14,w2,w0,w1],[w2,w5c,w1,w5],[w5z,w2,w1,w5],[w2,w90,w0,w1],[w2,w0,w1f,w1],[w2,w5v,w1,w5],[w2,w6y,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 7) (nx := s23_x_2) (decHints s23_P 16 [0x4364377614322100]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_3 : 61 = s23_d_3.length := by decide +kernel
def s23_d_4:=[[wh,w2,w0,w1,w5],[w2,w0,w9,w1,w5],[w8,w2,w0,w1,w5],[wl,w2,w0,w1,w5],[w1z,w2,w0,w1,w5],[w2,w0,w1,w1k,w5],[w1i,w2,w0,w1,w5],[w1j,w2,w0,w1,w5],[w23,w2,w0,w1,w5],[w2,w0,w1,w5,w21],[w22,w2,w0,w1,w5],[w5g,w2,w0,w1,w5],[w2,ww,w0,w1,w5],[w2,ww,w1,w5],[w2,w0,w1,w2v,w5],[w4f,w2,w0,w1,w5],[wr,w2,w0,w1,w5],[wr,w2,w1,w5],[w2,w20,w0,w1,w5],[w2,w20,w0,w1],[w2,w0,w1,w5,w12],[wu,w2,w0,w1,w5],[wu,w2,w0,w1],[w3y,w2,w0,w1,w5],[w2,w0,w1f,w1,w5],[w2,w0,w1f,w1],[w2,w0,w1,w5,w1x],[w14,w2,w0,w1,w5],[w14,w2,w0,w1],[w2z,w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 61) (nx := s23_x_3) (decHints s23_P 92 [0xb7b6b5b0b7643210,0xcfbebdbcbbbab9b8,0x4c3c2b1b5982c1c0,0xd2d3b6c5c1d0d3b5,0x9c8c57d6d5d4d7c3,0xb704bbcac9d8d7c5,0x4b4bcc8c1bad8cc4,0x8adc9c2b0b1bd9dc,0xaecedddecaac5ccd,0x10f00fbc6cfcafd9,252]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 30 = s23_d_4.length := rfl
def s23_d_5:=[[w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 30) (nx := s23_x_4) (decHints s23_P 30 [0xb7b6b5b0b7643210,0xcfbebdbcbbbab9b8,0x4c3c2b1b5982c1c0,59]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 16918030148870662856
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s24_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3:=[[w2,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def stop_T : Nat := 6076594772891542208
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17),(5,10,42)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,9,[2,1,5,4,0],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17361641481138401520,9,[3,5,1,4,0],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446744069414584320,9,[2,3,1,4,0],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,8,[3,5,1,4,0],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1085102592571150095,8,[3,4,5,1,0],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,8,[2,5,4,1,0],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (281470681808895,8,[2,5,3,0,1],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3689348814741910323,7,[2,3,0,4,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17294086455919964160,7,[5,4,1,0],false) := mkSlice (w := 12) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (23925738098196565,6,[5,2,1,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (71777214277877760,6,[1,2,4,0],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (4042322160,6,[0,4,3,1],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (18374966855136706560,6,[2,1,4,0],false) := mkSlice (w := 40) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1085102592318504960,6,[3,1,4,0],false) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (11574427654092267680,6,[3,5,1,4],false) := mkSlice (w := 5) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (17361641477096079360,6,[1,3,4,0],false) := mkSlice (w := 36) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (281470681743360,6,[2,3,1,0],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (264913582878960,6,[5,0,1,3],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (67555025218437360,6,[1,5,4,0],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (16711935,6,[2,0,4,1],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4222124651642880,5,[1,5,0],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1080863910820577280,5,[1,5,0],false) := mkSlice (w := 24) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (858993459,4,[0,4,2,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (23925738092625920,4,[1,2,4],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (144680345676153346,3,[3,4,5],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (19140590478557252,3,[5,2,4],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (75058848482372,3,[5,2,3],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (5764695485306654720,3,[5,4,1],false) := mkSlice (w := 12) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (23925373025976320,3,[5,2,1],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (14355223815585792,3,[2,0,5],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (57421771422302208,3,[2,4,0],false) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (225176545394688,3,[2,3,0],false) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (5242960,3,[1,4],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (10485920,3,[1,4],false) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (41120,3,[1,3],false) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (176609055211520,3,[1,3],false) := mkSlice (w := 37) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (3458817290378674176,3,[0,4],false) := mkSlice (w := 44) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (16492674416640,3,[0,1],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_Z : List SliceD := [(71777214294589695,9,[2,1,5,4,0],false),(17361641481138401520,9,[3,5,1,4,0],false),(18446744069414584320,9,[2,3,1,4,0],false),(17361641481138401520,8,[3,5,1,4,0],false),(1085102592571150095,8,[3,4,5,1,0],false),(18374966859414961920,8,[2,5,4,1,0],false),(281470681808895,8,[2,5,3,0,1],false),(3689348814741910323,7,[2,3,0,4,5],false),(17294086455919964160,7,[5,4,1,0],false),(23925738098196565,6,[5,2,1,4],false),(71777214277877760,6,[1,2,4,0],false),(4042322160,6,[0,4,3,1],false),(18374966855136706560,6,[2,1,4,0],false),(1085102592318504960,6,[3,1,4,0],false),(11574427654092267680,6,[3,5,1,4],false),(17361641477096079360,6,[1,3,4,0],false),(281470681743360,6,[2,3,1,0],false),(264913582878960,6,[5,0,1,3],false),(67555025218437360,6,[1,5,4,0],false),(16711935,6,[2,0,4,1],false),(4222124651642880,5,[1,5,0],false),(1080863910820577280,5,[1,5,0],false),(858993459,4,[0,4,2,3],false),(23925738092625920,4,[1,2,4],false),(144680345676153346,3,[3,4,5],false),(19140590478557252,3,[5,2,4],false),(75058848482372,3,[5,2,3],false),(5764695485306654720,3,[5,4,1],false),(23925373025976320,3,[5,2,1],false),(14355223815585792,3,[2,0,5],false),(57421771422302208,3,[2,4,0],false),(225176545394688,3,[2,3,0],false),(5242960,3,[1,4],false),(10485920,3,[1,4],false),(41120,3,[1,3],false),(176609055211520,3,[1,3],false),(3458817290378674176,3,[0,4],false),(16492674416640,3,[0,1],false)]
set_option maxRecDepth 16384 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(3,[]),(7,[]),(32,[]),(36,[]),(34,[]),(24,[]),(17,[]),(14,[]),(20,[]),(4,[]),(12,[]),(11,[]),(2,[(2,4,2)]),(4,[(2,4,3)]),(30,[]),(31,[]),(6,[(2,3,4)]),(5,[(2,4,3)]),(2,[(1,1,3),(2,4,2)]),(0,[(2,1,4)]),(1,[(0,2,4)]),(4,[(0,3,4)]),(37,[]),(13,[]),(4,[(0,3,4),(2,2,5)]),(5,[]),(6,[]),(1,[(0,2,4),(1,3,5)]),(6,[(0,3,4)]),(2,[(0,2,4),(1,3,5)]),(26,[]),(28,[]),(21,[]),(20,[(1,0,2)]),(16,[]),(2,[(0,2,4)]),(15,[]),(35,[]),(2,[]),(19,[]),(20,[(0,0,2),(2,1,3)]),(7,[(0,0,3)]),(23,[]),(7,[(2,1,3)]),(2,[(1,2,4)]),(5,[(1,3,4)]),(7,[(0,2,4)]),(29,[]),(1,[(2,4,2)]),(20,[(0,0,2)]),(1,[(1,0,3),(2,4,2)]),(2,[(1,3,4)]),(2,[(1,3,4),(2,5,2)]),(2,[(1,2,3)]),(2,[(1,2,3),(0,0,5)]),(2,[(1,1,3),(1,2,3),(0,0,6)]),(2,[(1,2,3),(2,5,0)]),(2,[(1,1,3),(1,2,3)]),(7,[(0,3,4)]),(2,[(2,2,4)]),(18,[]),(4,[(2,3,4)]),(2,[(1,1,3)]),(6,[(0,2,3)]),(6,[(2,2,3)]),(6,[(0,1,2)]),(2,[(2,1,3)]),(10,[]),(2,[(3,2,4),(1,3,5)]),(20,[(2,2,0)]),(8,[(1,2,3)]),(33,[]),(0,[(1,1,4)]),(5,[(1,3,4),(0,1,5)]),(2,[(2,4,3)]),(13,[(1,1,3)]),(4,[(1,3,4),(0,2,5)]),(20,[(1,0,2),(0,1,3)]),(4,[(1,3,4)]),(8,[(1,2,3),(0,0,4)]),(9,[(0,2,3)]),(0,[(1,1,4),(0,3,5)]),(21,[(1,0,2)]),(21,[(1,0,2),(0,1,3)]),(21,[(1,0,2),(2,3,1)]),(0,[(0,1,3)]),(6,[(0,1,4)]),(6,[(0,0,4),(0,1,4)]),(6,[(0,0,4)]),(2,[(2,2,3)]),(0,[(2,3,1)]),(5,[(2,2,3)]),(0,[]),(19,[(0,2,3)]),(1,[(3,2,4),(1,3,5)]),(8,[(2,3,2)]),(1,[(2,4,2),(1,2,3)]),(1,[]),(7,[(2,0,2)]),(4,[(2,3,4),(2,4,3)]),(20,[(2,1,2)]),(13,[(2,3,1)]),(6,[(2,1,3),(2,3,4)]),(6,[(2,1,3),(2,3,4),(2,2,6)]),(6,[(2,3,4),(2,1,3),(2,2,6)]),(1,[(1,2,3)]),(8,[(1,1,2)]),(8,[(1,1,2),(0,0,4)]),(1,[(1,2,3),(0,1,5)]),(1,[(1,2,3),(2,5,1)]),(1,[(2,2,3)]),(18,[(2,2,0)]),(6,[(2,3,4),(2,2,5)]),(8,[]),(1,[(2,0,3)]),(0,[(2,1,4),(2,3,5)]),(20,[(2,0,2)]),(1,[(2,4,3)]),(21,[(2,1,2)]),(0,[(0,3,4)]),(6,[(2,1,3)]),(20,[(1,0,1)]),(0,[(2,3,4),(1,1,5)]),(0,[(2,3,4),(2,1,5)]),(0,[(2,3,4)]),(20,[(0,1,2),(1,0,3)]),(22,[]),(6,[(2,1,3),(2,4,5)]),(20,[(0,1,2)]),(25,[]),(8,[(0,0,3)]),(6,[(0,0,4),(2,1,3)]),(19,[(2,2,3)]),(6,[(0,2,4),(2,1,3),(2,2,6)]),(6,[(2,1,3),(2,2,5)]),(8,[(2,0,3)]),(6,[(0,2,3),(2,1,3)]),(6,[(0,2,4),(2,1,3)]),(2,[(1,2,3),(0,4,5)]),(2,[(1,2,3),(0,0,5),(0,4,5)]),(2,[(1,1,3),(1,2,3),(0,4,6)]),(20,[(0,0,1)]),(20,[(2,1,0)]),(20,[(1,1,2)]),(8,[(2,1,2)]),(6,[(2,2,4)]),(6,[(0,1,4),(0,2,3)]),(6,[(0,1,4),(2,2,5)]),(6,[(0,2,4)]),(0,[(0,2,3)]),(6,[(0,2,4),(0,2,3)]),(27,[]),(6,[(0,2,3),(2,1,5)])]
set_option maxRecDepth 16384 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[6,7,9,13,17,20,21,25,28,29,38,39,41,42,45,46,50,52,54,58,60,62],[0,1,2,3,4,5,8,10,11,12,14,15,16,18,19,22,23,24,26,27,30,31,32,33,34,35,36,37,40,43,44,47,48,49,51,53,55,56,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [64,128,512,8192,131072,1048576,2097152,33554432,268435456,536870912,274877906944,549755813888,2199023255552,4398046511104,35184372088832,70368744177664,1125899906842624,4503599627370496,18014398509481984,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,32,256,1024,2048,4096,16384,32768,65536,262144,524288,4194304,8388608,16777216,67108864,134217728,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,1099511627776,8796093022208,17592186044416,140737488355328,281474976710656,562949953421312,2251799813685248,9007199254740992,36028797018963968,72057594037927936,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 154 154 4398046511103 22 42 4398046511104 (ofL [4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,16777215]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[5,4,31,33,3,0,38,23,8,40,16,72,35,2,83,43],[32,114,70,11,130,9,6,119,71,12,27,24,96,7,17,80],[129,10,84,48,73,29,14,15,63,50,145,45,47,54,117,13],[87,34,81,42,143,19,36,68,127,22,49,79,58,44,39,93],[37,75,136,90,64,142,77,59,20,60,91,121,62,101,98,61],[89,131,25,52,157,122,21,65,144,249,82,171,224,67,156,161],[123,125,154,155,158,162,107,152,160,66,86,139,159,422,55,85],[163,170,194,264,277,364,368,455,115,133,180,231,261,377,386,391],[53,97,120,164,167,183,193,195,198,210,235,246,284,287,376,99],[106,146,165,172,185,196,201,208,229,230,244,250,253,260,263,265],[385,388,414,432,459,475,41,76,88,102,149,169,173,174,177,179],[181,186,188,202,203,216,220,225,226,227,234,242,247,262,267,285],[290,292,363,380,480,512,94,150,166,168,175,178,182,184,187,190],[197,200,209,211,213,214,228,232,240,241,243,245,252,254,257,269],[276,282,289,291,293,295,298,310,313,317,328,367,370,401,402,405],[473,515,517,56,189,192,212,219,221,223,233,236,237,239,248,251],[255,256,268,274,281,286,296,299,301,306,307]]
def stop_d_4:=[[wk,w2i,w2,w7,w4],[wk,w2i,w0,we,w3],[w7a,w7b,w0,wb,w3],[wk,w7a,w2i,w0,w3],[wk,w2i,w0,wy,w3],[wk,w2i,w0,w7c,w3],[wz,w0,wb,w5k,w4],[wz,w0,wy,wb,wd],[wz,w0,wb,w5l,w4],[w91,wz,w0,wb,w1],[w2,w0,w7d,w5k,w4],[w2,w0,wb,w5k,wm],[w1g,w2,wb,w5l,w4],[wk,w1g,w2,wy,w7],[0xaaaa8880aaaa8880,w0,wb,w5l,w4],[wk,w2,w0,wb,w92],[wa,wy,w39,w1,w7],[w5m,w1d,wa,w1u,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [1]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 18 = stop_d_4.length := rfl
set_option maxRecDepth 16384 in
def stop_d_5:=[[wk,ws,w0,wb,w3],[w67,w2,w0,wd,w6],[w2i,w2,wb,w1,w7,w4],[wk,wh,w2,wb,w7,w4],[wk,w2i,w2,w0,w3,w4],[wp,w7b,w2,w3,w6,w4],[wk,wp,w0,wb,w3,w4],[w2i,w0,wb,we,w1,w3],[wk,wh,w0,wb,we,w3],[wk,w2i,w0,w9,w3,w4],[w2i,w7b,w0,wb,w3,w4],[w7a,w2i,w0,wb,w1,w3],[wk,w2i,w0,wb,w3,w4],[wk,w2i,w0,w3,w4],[w2i,w0,wy,wb,w1,w3],[wk,0x989898f8989898f8,w0,wb,w3,w4],[wk,wh,w0,wb,w7c,w3],[wk,wh,w0,wy,wb,w3],[wk,w8,w2,wb,w7,w4],[wk,wf,w0,wb,w7,w4],[wk,wc,w0,wb,w7,w4],[wk,w1e,w0,wb,w3,w4],[0x505050f0101010f0,w7e,w0,wb,w3,w4],[wk,w7e,w0,wb,w3,w4],[wk,0x555555f5101010f0,w0,wb,w3,w4],[wz,w0,wb,wd,w4],[wz,w0,wb,w5n,w7,w4],[w68,wz,w0,wb,w1,w4],[wz,w0,wy,wb,w1,w7],[w2,wg,wb,we,w1,w7],[wk,w2,w0,wb,we,w7],[wa,wg,we,w1,w7],[w17,wk,w2,w0,wb,w7],[w2,w0,wb,w5k,w7,w4],[w2,w0,w7d,wb,wd,w4],[w2,w0,wy,wb,wd,w7],[w2,w0,wb,wd,wm],[w5o,w2,w0,wd,w6],[w2,w0,wb,w5k,w3,w4],[wa,w0,wy,wb,w1,w7],[w2,wg,wy,wb,w1,w7],[w19,w2,wy,wb,w1,w7],[w1g,w2,wb,w5n,w7,w4],[wk,w1g,w2,wb,w7,w4],[w1g,w2,wy,wb,w1,w7],[w2,w0,wb,w5l,w7,w4],[w2,w0,wb,w5l,w4],[wk,w2,w0,wy,wb,w7],[w31,wk,w2,w0,wb,w7],[w68,w2,w0,wb,w1,wm],[w91,w2,w0,wb,w1,w7],[w2,w0,wb,w1,w92],[w2,w0,0xeeeeee0000002200,wb,w1,w7],[w4l,w2,w0,w2m,we,w6],[wk,wi,wa,w0,wb,w4],[wk,wi,w42,w0,wb,w4],[wk,wa,w0,wb,we,w3],[w1d,w2,w0,wb,we,w3],[wk,w42,w0,wb,we,w3],[w17,wk,wa,w0,wb,w3],[w17,wk,w42,w0,wb,w3],[w13,wa,w0,wy,wb,w3],[w31,w13,wa,w0,wb,w3],[wk,wa,w0,wy,wb,w3],[wk,wa,w0,wy,w3],[w31,wk,wa,w0,wb,w3],[w1d,w2,w0,wy,wb,w3],[w2,w0,w5p,wb,w3,w4],[wk,w19,w2,w0,wy,w3],[wk,w2,w0,wy,wv,w3],[w2,w0,w93,wy,wb,w3],[wk,w1g,w2,w0,wy,w3],[wk,w42,w0,wy,wb,w3],[w31,wk,w42,w0,wb,w3],[w1e,w0,w1h,w1,w1v,w3],[wz,w0,w69,w6,w4],[0x323222f2323222f2,w2,w0,w2m,w6,w4],[wa,w39,w1,w7,w4],[w2,wy,w39,w1,w7,w6],[w94,wa,w0,w39,w3,w4],[wa,w0,wy,w39,w1,w3],[w35,w2,wd,wm,w6],[w1e,w2,wg,w3g,w1,w3],[0xaaaa8888eeeecccc,w2,w0,wd,w6,w4],[wz,0xaaaaaaaaeeeeeeee,w0,wd,w6,w4],[wa,w2,wg,wy,w1,w7],[wa,w2,wg,w2f,w1,w7],[wa,wg,w2f,w26,w1,w7],[wa,wg,w2f,w1,w7],[wa,wg,w1u,w1,w7],[wa,wg,wy,wb,w1,w7],[wa,wg,wy,w1,w7],[w2,wg,wb,w2f,w1,w7],[w4l,w95,w2,w0,w6],[w13,wa,wg,w0,w2f,w3],[w1d,wa,w2,w0,wy,w3],[w1d,wa,w2,w0,w2f,w3],[wa,wg,w5p,wv,w3,w4],[w5m,w1d,wa,wv,w3,w4],[w5m,wa,wg,w1u,w1,w3],[w1d,wa,wg,w1u,wv,w3],[wa,wg,w1u,wv,w1,w3e],[wk,wa,w0,wy,wv,w3],[wk,wa,w0,wb,w1u,w3],[w4m,wk,wa,w0,wb,w3],[wa,w0,w5p,wb,w3,w4],[w13,wa,wg,w0,wy,w3],[w1d,wa,w0,wy,wb,w3],[w1d,wa,w0,wy,w3],[wa,w0,wy,wb,w1,w3e],[wk,wa,wg,w0,wy,w3],[wa,wg,wy,w3g,w1,w3],[0x101010f0f0f0f0f0,wa,wg,w0,wy,w3],[w1d,w2,w0,wb,w2f,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 18) (nx := stop_x_4) (decHints stop_P 253 [0x2f672f72fae11e01,0xf182f082f82f0017,0x92f0191f32f0e132,0x192f1e191f13f1e1,0xe00e6192f06013f0,0x3bd2f0ea3b008c24,0x2f53f3b00a2fa42f,0x4fd2f02e20e12214,0x42f84f000e275f08,0xb75f0ea3b0e02e20,0x1e7c3b2e43f1ea03,0xa2f94f94f11d8f3b,0xe0e8f11001160e0,0x94f7c66062e0d8f1,0x1153fa2263b007f0,0xaa07f60ea1aa1166,0xb12e07c4e65e067c,0x1e0b0e0694f7c7c3,0xf0ee70df61e20e7b,0xce70df663f1e2663,0x17c11045e17c63f7,0x112e20e1222e7c0e,0x7c17c1e163f7c17c,0x2f1147c7c3e8c3e,0x1160e01102f1202f,0x17c7c61e00e7c13b,0xe7c47c07c17c0e]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 114 = stop_d_5.length := by decide +kernel
set_option maxRecDepth 16384 in
def stop_d_6_0:=[[w2,w0,we,w1,w1w,w6],[w2,w0,wb,w1,w1w,w4],[ws,w0,wb,w1,w3],[w67,w2,w0,wd,w5,w3],[w67,w2,w0,w1,w7,w6],[w96,w2,w0,wd,w5,w3],[ws,w2,w0,wd,w7,w6],[ws,w2,w0,wd,w3,w6],[wj,ws,w2,w0,wd,w3],[wp,w2,wd,w5,w3,w4],[wp,w2,w1,w7,w6,w4],[wh,w2,wb,w1,w7,w4],[w2i,w2,w0,wb,w1,w3,w4],[wk,wh,w2,w0,wb,w3,w4],[w2i,wp,w2,w1,w3,w6,w4],[w2q,wp,w0,w1t,w1,w3],[w1b,w2q,wp,w0,w1,w3],[w43,wp,w0,w1t,w1,w3],[wp,w0,w1,w3,w2g,w4],[wp,w0,w1,w3,w3q,w4],[w6a,wp,w0,w5,w3,w4],[wp,w0,we,w1,w3,w6],[wj,wp,w0,we,w1,w3],[w17,wj,wp,w0,w1,w3],[wp,w0,wb,w1,w3,w4],[wp,w0,w44,w1,w3,w4],[wj,w97,wp,w0,w1,w3,w4],[wp,0x6f6f6f6f00000000,w0,w1,w5,w3],[wp,0x9090f0f09090f0f0,w0,w5,w3,w4],[wp,w0,w1,w5,w3,0xffff666600000000],[wp,0x6666ffff00000000,w0,w1,w5,w3],[w2q,wp,w0,w1,w3,w6],[wj,w2q,wp,w0,w1,w3],[w43,wj,wp,w0,w1,w3],[wh,w0,wb,we,w1,w3],[w2i,w0,wb,w9,w1,w3,w4],[wk,wh,w0,wb,w9,w3,w4],[w2i,w0,wb,w1,w3,w4],[wk,wh,w0,wb,w3,w4],[wh,w0,wy,wb,w1,w3],[w53,w2,w0,wd,w6,w4],[wh,w2,w0,wd,wm,w6],[w2,w0,wx,we,w3,w6],[w2,w0,wx,wb,w3,w4],[w8,w2,wb,w1,w7,w4],[w2,w0,w1h,we,w1,w3,w6],[w2,w0,w1h,wb,w1,w3,w4],[w8,w1d,w2,w9,w3,w6,w4],[wk,w8,w2,w0,wb,w3,w4],[wk,wl,w0,wb,w3,w4],[wf,w0,wb,w1,w7,w4],[wk,wf,w0,wb,w5,w3,w4],[wk,wf,w0,wb,w3,w6,w4],[wk,wf,w0,wb,w3,w4],[wc,w0,wb,w1,w7,w4],[wk,wc,w0,wb,w5,w3,w4],[w1e,w0,wb,w1,w3,w4],[wk,wc,w0,wb,w3,w6,w4],[w7e,w0,wb,w1,w3,w4],[wk,wc,w0,wb,w3,w4],[w6b,w0,w9,w1,w5,w3],[w6b,w9,w1,w5,w3,w18],[w2,w0,we,w1,w2n,w6],[w2,w0,wb,w1,w2n,w4],[0x2e2e2e002e2e2e00,w2,w0,wb,w1,w3,w4],[w1g,w2,ww,wb,w1,w3,w4],[wz,w0,w9,wd,w6,w4],[wz,w0,wb,w1,w7,w4],[wz,w0,wb,w1,w3,w4],[w1q,w0,wb,w1,w7,w4],[w2,w0,wb,w1,w7,w4],[w2,w0,we,w1,w7,w2g],[w17,w2,w0,w1,w7,w2g],[w2,w0,w1t,w2c,wd,w4],[w2,w0,w1t,we,wd,w3],[w17,w2,w0,w1t,wd,w3],[w6c,w2,w0,we,w1,w7],[w1b,w2,w0,we,wd,w3],[w2,w0,we,w1,w6d,w7],[w2,w0,w2c,we,wd,w5],[w2r,w2,w0,we,wd,w5],[w17,w2r,w2,w0,wd,w5],[w2,wg,we,w9,w1,w7,w6],[w2,w0,wb,we,w1,w7,w6],[w2,w0,wb,we,w1,w7],[w2,w0,we,wd,w7,w6],[w2,w0,we,wd,w3,w6],[wj,w2,w0,we,wd,w3],[w1l,w2,w0,we,w7,w6],[wa,w0,we,w1,w7,w6],[wq,w0,we,w1,w7,w6],[w2,wg,we,w1,w7,w6],[w19,w2,we,w1,w7,w6],[w2,w0,wy,w1,w7,w6],[w7f,w2,w0,w1,w7,w6],[w2,w0,we,w1,w7,w6],[w17,w2,w0,wb,w1,w7],[w2,w0,w6e,w1,w7,w4],[w2,w0,wb,wd,w7,w4],[w2,w0,w9,wd,wm,w6],[w5o,w2,w0,wd,w5,w3],[w2,w0,w7g,wd,w5,w3],[w2,w0,wb,wd,w3,w4],[w1l,w2,w0,wb,w7,w4],[w2,w0,wy,wb,w1,w5,w7],[w68,w2,w0,wb,w1,w3,w4],[wa,wg,w9,w1,w7,w4],[wa,w0,wb,w1,w7,w4],[wq,w0,wb,w1,w7,w4],[w2,wg,wb,w9,w1,w7,w4],[w2,wg,wb,w1,w7,w4],[w19,w2,wb,w1,w7,w4],[wk,w2,w0,wb,w9,w7,w4],[w2,w0,wy,wb,w1,w7,w6],[w2,w0,wb,w1,w7,w10],[w2w,w2,w0,wb,w1,w7],[w1g,w2,wb,w1,w7,w4],[w2,w0,wb,w5n,w7,w4],[wk,w2,w0,wb,w7,w4],[w2,w0,w7d,wb,w1,w7,w4],[w68,w2,w0,wb,w1,w7,w4],[w2,w0,wy,wb,w1,w7],[w31,w2,w0,wb,w1,w7],[w2,w0,wb,w1,wm,w7],[w24,w2,w0,wb,w1,w7],[w2,w0,w45,w1,w7,w6],[w5o,w2,w0,w1,w7,w6],[w2,w0,w7g,w1,w7,w6],[w2,w0,w98,w1,w7,w6],[w2,w0,w2m,we,w1,w6],[wi,wa,w0,we,w1,w6],[wk,wi,w2,w0,wb,w5,w4],[w4l,w2,w0,w2m,w9,w6,w4],[wi,wa,w0,wb,w1,w4],[wk,wi,w2,w0,wb,w6,w4],[wk,wi,w2,w0,wb,w4],[wa,w0,w2c,w1,w2g,w4],[wa,w0,we,w1,w3,w2g],[w17,wa,w0,w1,w3,w2g],[w2,wg,w0,w2c,w1,w2g,w4],[w2,wg,w0,we,w1,w3,w2g],[w17,w2,wg,w0,w1,w3,w2g],[wk,w2,w0,wb,w3,w4],[wk,w2,w0,wb,we,w5,w3],[wa,w0,wb,we,w1,w3],[w7h,w2,w0,we,w1,w3,w6],[w1d,w2,w0,we,w9,w3,w6],[w2,wg,w0,wb,we,w1,w3],[wk,w2,w0,wb,we,w3,w6],[wk,w2,w0,we,w3,w6],[wk,w2,w0,wb,we,w3],[w13,w2,w0,we,w3,w6],[w13,wa,w0,we,w3,w6],[wa,wg,w0,we,w1,w3],[w1d,w2,w0,we,w3,w6],[w17,wk,w2,w0,wb,w5,w3],[w17,wa,w0,wb,w1,w3],[w17,wk,w2,w0,wb,w3,w6],[w17,wk,w2,w0,wb,w3],[wa,w0,w6e,w1,w3,w4],[wk,w2,w0,wy,wb,w5,w3],[wk,w2,w0,wy,w5,w3],[w31,wk,w2,w0,wb,w5,w3],[w13,w2,w0,wb,w3,w4],[wk,wa,w2,w0,wb,w3,w4],[w13,wa,w0,wb,w3,w4],[wk,wa,w0,wb,w9,w3,w4],[wk,wa,w0,wb,w3,w4],[wa,w0,wy,wb,w1,w3],[w31,wa,w0,wb,w1,w3],[w1g,wq,w0,wb,w1,w3,w4],[wk,wq,w0,wb,w3,w4],[w7h,w2,w0,wb,w1,w3,w4],[w1d,w2,w0,wb,w9,w3,w4],[w1d,w2,w0,wb,w3,w4],[wk,w2,wg,w0,wb,w3,w4],[w2,wg,w0,wy,wb,w1,w3],[wk,w19,w2,w0,wb,w3,w4],[w19,w2,w0,wy,wb,w1,w3],[wk,w42,w0,wb,w9,w3,w4],[wk,w2,w0,wb,0xeeeeee0eeeeeee0e,w3,w4],[w1g,w2,w0,wb,w1,w3,w10],[wk,w2,w0,wy,wb,w3,w6],[wk,w2,w0,wy,w3,w6],[w31,wk,w2,w0,wb,w3,w6],[wk,w2,w0,wb,w3,w10],[w2w,wk,w2,w0,wb,w3],[wk,w54,w0,wb,w3,w4],[wk,w2,w0,wb,wv,w3,w4],[w2,w0,wy,wb,wv,w1,w3],[w2,w0,w93,wb,w3,w4],[w1g,w2,w0,wb,w5n,w3,w4],[wk,w1g,w2,w0,wb,w3,w4],[w1g,w2,w0,wy,wb,w1,w3],[wk,0xbababafabababafa,w0,wb,w3,w4],[wk,w42,w2,w0,wb,w3,w4],[wk,w42,w0,wb,w3,w4],[wk,w2,w0,0xdcdcdcfcdcdcdcfc,wb,w3,w4],[wk,w2,0xcccccc0ccccccc0c,w0,wb,w3,w4],[wk,w2,w0,wb,w3,0xffffffff101010f0],[wk,w2,w0,wb,w7c,w3],[wk,w2,w0,wy,wb,w3],[w31,wk,w2,w0,wb,w3],[w2,w0,w7i,w5,w27,w4],[w2q,wp,w0,w29,w5,w3],[w8,w2,w0,w7i,w6,w4],[w2q,wp,w0,wx,w5,w3],[w43,wp,w0,wx,w5,w3],[wp,w0,wx,w3,w6,w4],[wc,w0,wx,w1h,w3,w6,w4],[wi,w2,w0,wx,w1h,w6,w4],[w8,wi,wq,w0,wx,w6,w4],[w8,wi,w2,w0,wx,w10,w6],[w8,w2q,w0,w1,w3,w6],[w8,w3a,w0,w1,w3,w10],[w1e,w0,w1h,w1,w3,w4],[w8,w1e,w0,w1,w3,w10],[wz,w0,w69,w5,w3,w4],[w8,wz,w0,wd,w6,w4],[w8,w1q,w0,w1,wm,w6],[w2,w0,w69,w7,w6,w4],[w8,w2,w0,wd,wm,w6],[w1g,w2,wg,w1,w7,w4],[wa,w0,w1h,w1,w7,w4],[w19,w2,w1h,w1,w7,w4],[w8,wa,wg,w1,w7,w4],[wi,wa,w0,w1h,w1,w4],[w8,w4l,w2,w0,w2m,w6,w4],[w2,w0,w1h,w45,w1,w3,w6],[w2,w3h,w0,wd,w6,w4],[w2,w3h,w0,w1,wm,w6],[wl,w2,w0,wd,wm,w6],[w54,w13,wa,w0,w3,w4],[w2,wn,w1c,w1,w7,w6],[w2,w1c,wd,w7,w6,w4],[wa,w1c,w1,w7,w6,w4],[w2,w39,w1,w7,w6,w4],[w2,w1c,w1,wm,w7,w6],[w2,w1c,w1,w7,w10,w6],[wa,w0,w39,w1,w3,w4],[w94,w2,w0,w39,w3,w6,w4],[w2,w0,wy,w39,w1,w3,w6],[w35,w2,wd,w7,w6,w4],[w35,w2,wd,w5,w3,wm],[w35,w2,w1,wm,w7,w6],[w1e,wf,w2,wg,w0,w1,w3],[w1d,wc,wf,w2,w0,w3,w6],[w46,w2,w0,wd,w6,w4],[w47,w2,w0,w1,wm,w6],[wf,w2,w0,wd,wm,w6],[w2,w3g,w1,w7,w6,w4],[w3a,wa,w0,w1,w7,w4],[w3a,w2,w0,w1,w7,w10],[wa,wf,wg,w1,w7,w4],[w3a,wa,wn,w0,w1,w3],[wa,w0,w5q,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 2150 [0x1e00e24e12e07c7c,0x72f0afe16e0603b,0x5b3e10082f1e8c5e,0x182fb6fb6f1e8c1e,0xe5b3e182f201e21e,0xb2e12e5b7e11e8c1,0xe21e5b1e23e8c9b9,0x220e13e632f9e5b2,0x103b1e11e26091f0,0x63b92f3b92f32f0e,0x41ea6013f091f006,0x2e10e0b0040e01e,0x2e28c8c22669b9b0,0x1e2111e9b8c8c0e4,0x1e0b0e60e22e45e1,0xe0d2f2e10e01e10,0xe12e47e104fe26,0xe142f0e160e9b1e,0x2f53f101a2f4e100,0xf3e1a2f0d2f53f14,0x4f1d8f5e10075f84,0xf1e107f1e8f8c8c9,0x2f3e194fd8f2e163,0x1e8f1003e102f117,0xe5b3e2c02f004e,0xf110eec2e27e182f,0x6e12e5b82f010e8b,0xe00e20e7c000e7c,0xea10e260e0dbdb22,0x402ea085f01ea023,0x85f1dbdb15b5b0e1,0x603e13b11001e6db,0x664ea110e20e11e2,0xe066066062ea017f,0x60017f0e6060060,0x662ea100aa0e11e6,0xe1002e12ea027f00,0x160f8f010e60f8f4,0x37f9e1000b0df2e,0xf11001e609f1e62e,0x4b0e6006627f0037,0x1e43e01e0b0e40e,0x6e7c6e10e00e9b5e,0x2e15b10e00e10011,0xe25b0203b3b603b,0xb23b0ea3b3b1ea3b,0x8c2e23b3b1e247f3,0xf3b3bf3f2ea3b1e0,0x4e247f3b3ba19f57,0x6001e3b00ea0e20b,0x2ea3b0022111e20e,0xe26602ea00b0b3b0,0x2ea03b02ea11ea02,0xe7c1e07c7c2e02e2,0xe02e243f43f03ea4,0x9b9b0e02e23e43f0,0x1001ecc1ee40df00,0x4e7c0e100117ea5e,0xa4f10221a4f127e0,0xe02e20b607c0e12,0xe229f6602eaa4f22,0xcd6faa7c7c1e67c4,0x7c7c07c7c0e25e7,0xe25e7c1e0ae7c0e,0x21147e7c95f112e6,0x61195f127e7c1e02,0xc2ea3e7c117c0e16,0xc660e7c0e11e0ae7,0x1e06e7c1e12ea1e7,0x1e2001ea02e67e7c,0xe12267f00e21220,0x47f2212e22ea02ea,0x77f3b39f2ea3b1ea,0x6e249f00e3ba9bf2,0x6f003e3b1ea3b3b0,0x49f3b00fb0df0e0d,0xfb0df00ecc4e3b,0xabf0e23b2e02e266,0x3b3b609b9b003b,0x2ea11ea03e2003b,0xe13b2207c7c0ea,0x126e3b0e15b5b2e2,0xe11e2116e22e195f,0xe21b4f0e3b111e22,0x5b0e13b3b2e10e01,0xb5b111e3b603b2e0,0x13b3b3e120e1a4f5,0x73f3b0e13b0e120e,0xa1e10e3b4e21e3b1,0x5f12eac4f0e3b11e,0x3f10b4f167f29f18,0x100110b7c066c4f7,0x3b2e05b0e13b3b1,0x611aa04e61e3b660,0x10e3b60ea0e3b116,0x59fa5f1ea123ea1e,0xf1e100112ead4f22,0x3b3b3e0a5f10e0f3,0xb62e069f7c0df660,0x185f191f1e3b02e3,0xf3b27f17f3b3b13b,0xe3b87fb5f1e659,0x77faa03b02210b2,0x7f257f20663b3b22,0xe019f0b4f1e0109,0xc0df0e01e6d4f73f,0x3ea02e609bfb5f0c,0xea1aa116611dc0df,0x1e20e02e2aa87f60,0xb97faa03b02ea3b0,0xec0df6ea49f3b3,0xe3b60e20e3b62e2,0x43f03ea7e7c1e011,0x43f0043f43f0e01e,0x1e7c1e43ffb0df1e,8580719368978918,0x62e0fc0df4e13e7c,0xc8c002e122110e26,0x122006e21fc0df78,0x600c5f1160c5f1e,0x3b3b1e00e679f66,0x3b3b2e261e0c5f11,0x7c2e43b3b0e0b1e0,0xe2002e62e7c1e27c,0x7d7d41e243f43f1,0xf017c07c7c013b3b,0x660e3b43f043f43,0xe4c61e03b0e03b11,0x6602e20e01e10e60,0xf01e189f121e0e4f,0xe4f4c4ca4f00b89,0xf00e7c006e7c6060,0xe0e4f0a2f00e6bb,0x7c002e7c0e60029f,0x13e21e7c1e21e00e,0xc5e195f21e10e42e,0x10e00e60010067c7,0x6060099f02e22e,0x1a9f1e01e60099f1,0x4e23e067f099f1e,0xe60e7c0067c0e6,0xe0e40dfe40df7c0e,0xe20e00e21edb6615,0x2001e11edb0e0601,0x4f00e1a7f7d0df3e,8465911822457342,0xf09d0df33c5f0e3b,0xdf2e0110cbfad0d,0xdf1e0600b4f117d,0xe100e600ad0df09d,0x3b1166cbf5e1a7f6,0x11e0660e3b7b5b5b,0xe03b7b3b003b3b0e,0x1e189f115b1e161,0xb0e1dbf1b7f335e1,0x3f00bb7f00e13b03,0xe1ed0df3b00e17,0x9fbbf11ed0dfc4f1,0xb5b3b1160e03b00a,0xe7c6609d0df7c667,0xe7cad0df7c000e60,0xb0b66ed0df7c00,0x110660e3b6cbf11e,0x2e03b7b3b0e01e3b,0xe10e3b02e63b3b66,0xe6db0db0e63b63b0,0x3b1605e13b11000,0x10e2ebf114c60ebf,0xfdbf1a12f44001ea,0x12f01c7f59f0e1a5,0x11e3b2e13bc7fd4f,0xb3b3e60e04e13b1e,0xf3379f3b0e03b113,0x3b0e13b013be7fd7,0xb0e63b110e01e3b0,0xf0e60e3b0e600e63,0xe06003b0e03b063,0xd0df1e002f2e6d7f,0x5fc7febf00ad0df9,0x7f0e600e62e0600b,0xe10e687f6cbf1e1e,0x26e17b7b02e23e09,0x224422441ea4e11e,0x44e0204b0e12e211,0xe42e6442e10e014,0xb1b9f5b2e14b4b11,0xf00ecc110e4000e4,0x6e5bd5f7b2e200d5,0x22e7b0ea3e21e7ba,0x7b7b0e02e5bd5f2,0x3e21e7b002e7b11,0xb0ea3e5b2ea1e7b0,0xe11ea122110e23e7,0x7ea3e16e20e19e20,0x1e21e14e7b3e12e2,0xc0e7be5f01fe20e1,0x6e12e2ae12e2408,0x2e12e01e3d1e210e,0xe40e124e10e00e2,0x100110e6000e24e1,0xe61e5b7223e5b221,0x4f167e5b0e60e5b1,0x2e604f5b5b117e20,0xe5b6c9f660ee70df,0x661e5b1e21e5b664,0xf7e2663e5b665e5b,0xf66f7f66fbf2e104,0xc9ff7f67ce70dffb,0x21e11e5b3e8c7c66,0xf4f1e8c1e1f4f0,0x5e1f4f200e5b4e8c,0xe5c0771e215b5b66,0xc221e5b1e5c20e01,0x23e5c1ea447e05c5,0x20e5c004e5cf4f5e,0x25e5b3e5c005c5c2,0x5e27e5b2e13e5b1e,0xe24e10e5c3e12e5b,0x1e21121e12e26e12,0x9e22e12e466]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6_1:=[[w1s,w2k,w2,w0,w1,w5,w4],[0x222288883333cccc,w1s,w2,w0,w1,w5,w4],[wc,w2k,w2,w0,wd,w6,w4],[w2k,w2,w0,wd,w6,w4],[w2k,w2,w0,w1,wm,w6],[wc,wz,w2,w0,wd,w6,w4],[wc,w2,w0,wd,wm,w6],[wc,w1e,w2,wg,w1,w7,w4],[wq,w1e,w0,w1,w7,w4],[w1e,w2,wg,w1,w7,w4],[w1e,w2,w0,w1,w7,w10],[wc,wa,w2,wg,w1,w7,w4],[wc,wa,wg,w1,w7,w4],[w1e,w2,w3i,w0,w1,w3],[wc,wa,w3i,w0,w1,w3],[wq,w1e,w0,w4n,w1,w3,w4],[w1e,w2,wg,w4n,w1,w3,w4],[w1e,w2,w0,w4n,w1,w3,w10],[w1e,w2,w0,w3g,w1,w3,w6],[w2x,w1e,w2,wg,w0,w1,w3],[w13,wc,w0,wv,w3,w6,w4],[wc,wa,wg,wv,w1,w3,w4],[w13,wc,wa,wg,w0,w3,w4],[w7j,w1s,w2,w0,w5,wm],[w1s,0x7777dddd00000000,w2,w0,w1,w5],[w48,wz,w2,w0,wd,w6,w4],[w48,w2,w0,wd,w6,w4],[wz,w2,wn,w0,wd,w6,w4],[wz,w2,w0,wd,w6,w4,0xffffffffaaaa8888],[wz,w2,w0,wd,w6,w4,0xffffffffaaaaaaaa],[3435973836,wz,w2,w0,wd,w6,w4],[w2,wn,w0,wd,wm,w6],[wo,w2,w0,wd,wm,w6],[w3r,w2,w0,wd,w6,w4],[w46,w2,w0,wd,wm,w6],[w2,w0,wd,wm,w3s,w6],[w3r,w2,w0,wd,wm,w6],[w4o,w2,w0,wd,wm,w6],[w2,w0,wd,wm,w18,w6],[w2,w0,w1u,w1,w7,w6],[w1r,wa,w2,wg,w1,w7,w4],[wa,w2,wg,wb,w1,w7,w4],[wa,w2,wg,w26,w1,w7,w4],[wa,wg,w26,w1,w7,w4],[w3j,wa,wg,w1,w7,w4],[wa,wg,wv,w1,w7,w4],[wa,w0,w1u,w1,w7,w6],[w1g,wa,wg,w1,w7,w4],[wa,w3g,w1,w7,w6,w4],[w2x,wa,wg,w1,w7,w4],[w1r,wa,wg,w1,w7,w4],[wa,wg,wb,w1,w7,w4],[wq,w0,w45,w1,w7,w6],[w2,w0,w2f,w1,w7,w6],[w2,wg,wb,w26,w1,w7,w4],[w2,wg,w2f,w26,w1,w7,w6],[w2,wg,w2f,w1,w7,w6],[w19,w2,w45,w1,w7,w6],[w2,w3g,w1,w7,w10,w6],[w95,w2,w0,w2m,w1,w6],[w4l,w99,w2,w0,w6,w4],[w4l,w19,w2,w0,w2m,w4],[wi,w13,wq,wa,w0,w4],[wi,wa,wg,wv,w1,w4],[wi,wa,w0,w1u,w1,w6],[wi,w13,wa,wg,w0,w4],[wi,wq,w0,w55,w28,w6,w4],[w13,wa,w3i,w0,w3,w4],[w1r,wa,w3i,w0,w1,w3],[0x5656666656566666,w0,w1,w5,w3,w4],[w13,wq,w0,wv,w3,w4],[w13,w2,w0,w1u,w3,w6],[w3t,wa,wv,w1,w3,w4],[w1d,wa,w2,wg,wv,w3,w4],[w13,w3t,wa,w0,w3,w4],[wa,w2,wg,w0,w5p,w3,w4],[w13,w2,wg,w0,wb,w3,w4],[w13,wa,wg,w0,w26,w3,w4],[w1d,wa,w2,w0,wb,w3,w4],[wa,w2,wg,w0,wy,w1,w3],[w1d,wa,w2,w0,w26,w3,w4],[wa,w2,wg,w0,w2f,w1,w3],[wa,w0,w26,w1,w3e,w4],[wa,wg,w0,w2f,w26,w1,w3],[wa,wg,w0,w2f,w1,w3],[w13,w1r,w0,wv,w3,w6,w4],[w13,wa,wg,wv,w3,w4],[w13,wa,w0,w1u,w3,w6],[w1r,wa,wg,wv,w1,w3,w4],[w1r,w0,wb,wv,w1,w3,w4],[w1r,w0,w1u,wv,w1,w3,w6],[wa,wg,w0,w1u,w1,w3],[w5m,wa,wg,wv,w1,w3,w4],[w5m,wa,wv,w1,w3,w4],[w1d,wa,wg,wv,w3,w4],[wa,wg,wv,w1,w3e,w4],[wa,wg,w1u,wv,w1,w3,w4],[wa,wg,w1u,wv,w1,w3],[w4m,wa,wg,wv,w1,w3],[wk,wa,w0,wb,wv,w3,w4],[wa,w0,wy,wb,wv,w1,w3],[w31,wa,w0,wb,wv,w1,w3],[wa,w0,wb,w1u,w1,w3],[w4m,wa,w0,wb,w1,w3],[w3k,w13,wa,wg,w3,w4],[w13,w1r,wa,wg,w0,w3,w4],[wa,wg,w0,w5p,w3,w4],[w13,wa,wg,w0,wb,w3,w4],[wa,wg,w3g,w1,w3,w4],[w1d,wa,w0,wb,w3,w4],[wa,w0,wb,w1,w3e,w4],[wk,wa,wg,w0,wb,w3,w4],[wa,wg,w0,wy,wb,w1,w3],[wa,wg,w0,wy,w1,w3],[w3l,w0,w55,w28,w3,w6,w4],[w1d,w2,w0,wb,w26,w3,w4],[w1d,w2,w0,w2f,w26,w3,w6],[w1d,w2,w0,w2f,w3,w6],[w2,wg,w0,wb,w2f,w1,w3],[0x5555666666666666,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 948 [0xbaacbcb221ecb5e2,0xcbcb22cbcb221ec,0xecb22cbcb1ea445e,0xb0e06ecb1221e0a1,0xcbcb1e0cbcbaa0ec,0xe62e015b111ecb22,0x5b0e15b4e11ecb01,0xecb6e11ecb1173e1,0xe1221ecb7e122112,0x11ecb1170e122cb0,0xe4b101160110e2ee,0x5b440cf660cf5b00,0x1ecb4e21ecb0101,0xb22cbcb001ecba0e,0x1cfcb002aa077cbc,0x2e13e06262ee0df0,0xe10e01e10e00ea0f,0x1e1004e13e9d4e21,0xb02e5b333e5b01e2,0xfd6f2e25b5b225b5,0x5c0e01e5cf4f22d6,0x25c5c1e05c5c220e,0xead1fd1f3e01e5c2,0xe22ed1f0e03ed1f3,0x25b5b04e5b0e0204,0x1ecb1220e01e5b2,0xb1e0cbcbaa0ecb0e,0xea1f6e21ecb22cbc,0x3ea1f113ea1f3ea0,0x11e21e17e7c1e011,0xf12112cf31e1223b,0x6e3b0e1223b1e1d9,0xe21e3b2e108f1e9f,0xe11e20e12e22e12,0x126e3b0e15b5b8e2,0x12211204e22e1f9f,0x3e10e21147e7cf9f,0xe11e211222e14e7b,0x4e204f125e5b2e21,0xe5c6e104f17e5b44,0x1120e1211221e124,0xb0e1221ecb7e11e2,0x12111ecb1173e12c,0x13b0e120e10e3b1e,0x2e10af1f5f4e3b4e,0x1e09e7c1e0221e3b,0x1e9f105f22117e7c,0x1661108f1d9f105f,0xe7c2ea3e7c117c0e,0xc113e5b0e103e5b8,0x18f05e8c0e7d1e8,0x3e8c18f04e8c771e,0x3b3b2e23e13e29e7,0x122112e21e1212e2,0xe41e12e21e14e32e,0xb221e42e2ce11e23,0x2e7c5e20e3b0e15,0x2f10e24e1210e7c0,0xf2e13e5b1e1771ec,0xb03b0e10dbf331db,0xf00e1f10013cf0e3,0x6f0006f112cf4e1,0x3b2e11e3b0e1d9f4,0xb3b3b2e140b0b1e,0x2e13cf114c001e9f,0x100e108f7c1e10e4,0x3b5b5b110e3b4cf1,0xe11e7c1e21e02e2,0x1220e42e13e20160,0xb1afc2f0e1f9f21e,0x3b0e11e22e116f25,0x12af33111af3e10e,0x20e15b5b3b110e7d,0xe213b3b15cf331e1,0x1125cf2af4c216f1,0x23e12122e1211e7c,0xdf3af6cf3b3b0e12,0x5e14c6cf114c1201,0xe6003af0602e20e0,0x66201df62e24e100,0xbcb06e12e3d0e277,0x2e33e14cf1301dfc,0xedb301df12e31e1,0x2126f3b3b223b0e1,0x22e10e40e15b5b3e,0x7e10edb0e3b0e11e,0xe3b4e128f114f33,0xb2e14436f4e3bae1,0x5f3b1e1301df13b3,0xf14f01e183f0e3bc,0x83f11f5f4c4c036,0x2e1f7f1126f114c0,0x7c1e146f10e4128f,0x138f1a01df0e10af,0x17c7c6e106f138f1,6528538570766]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6:=(stop_d_6_0 ++ stop_d_6_1)
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 376 = stop_d_6.length := by decide +kernel
set_option maxRecDepth 16384 in
def stop_d_7_0:=[[w8,ws,w0,w16,w1,w5,w3],[w11,w8,ws,w0,w1,w5,w3],[w8,ws,w0,w1,w3,w6],[w8,w2,w0,w1,w7,w6,w4],[w2,w0,w16,w1,w5,w1w,w3m],[w11,w2,w0,w1,w5,w1w,w3m],[w2,w0,w1,w3,w1w,w6,w3m],[w2,w0,w1,w1w,w6,w3m],[ws,w2,w0,w16,w1,w5,w1w],[w11,ws,w2,w0,w1,w5,w1w],[ws,w2,w0,w1,w3,w1w,w6],[ws,w2,w0,w1,w1w,w6],[w2,w0,we,w1,w5,w3,w1w],[w2,w0,w9,w1,w1w,w6,w4],[wc,w2,w0,w1,w1w,w6,w4],[ws,w2,w0,w1,w9a,w3],[w5r,ws,w2,w0,w1,w6],[ws,w2,w0,w1,w3,w6],[w2,w0,w1,w6f,w5,w3,w3m],[ws,w2,w0,w1,w6f,w5,w3],[ws,w2,w0,wd,w5,w3,w7,w4],[ws,w2,w0,wd,w5,w3,w4],[ws,w2,w0,w1,0xff88ff00ffffff00,w3],[w1b,ws,w2,w0,w1,w3],[w2q,w0,w9,w1,w5,w3],[0x88888888eeeeeeee,w0,w9,w1,w5,w3],[ws,w0,w1t,w9,w1,w3],[w1b,ws,w0,w9,w1,w3],[ws,w0,w9,w1,w3,w6],[wj,ws,w0,w9,w1,w3],[w2l,ws,w2,w0,w1,w5,w3],[ws,w2,w0,w1o,w1,w5,w3],[ws,w2,w0,w1,w4p,w3],[wj,wr,ws,w2,w0,w1,w3],[w36,ws,w2,w0,w1,w5,w3],[w67,w2,w0,w1,w5,w3,w7],[w96,w2,w0,w1,w5,w3,w7],[ws,w2,w0,wd,w5,w3,w7],[ws,w2,w0,wd,w5,w3],[w1l,ws,w2,w0,w5,w3,w7],[ws,w2,w0,w1,w3,w7,w6],[ws,w2,w0,w1,w7,w6],[wj,ws,w2,w0,w1,w3,w7],[ws,w2,w0,w1,w2s,w3],[wi,ws,w2,w0,w1,w6],[ws,w2,w0,w1,w2d,w5,w3],[ws,w2,w0,w1,w2j,w3],[w9b,w2,w0,w1,w5,w3],[wq,ws,w0,w1,w5,w3],[0x7777770000000000,w2,w0,w1,w3,w6],[w9b,w2,w0,w1,w3,w6],[ws,wa,w0,w1,w3,w6],[wq,ws,w0,w1,w3,w6],[w2q,wp,w2,w0,w1,w5,w3],[w43,wp,w2,w0,w1,w5,w3],[wp,w2,w1,w5,w3,w7,w4],[wp,w2,w0,w1,w3,w6,w4],[wh,w2,w9,wd,w5,w3,w4],[wh,w2,w9,w1,w7,w6,w4],[wh,w2,w0,w1,w3,w3q,w4],[wh,w2,w0,we,w1,w3,w6],[wh,w2,w0,wb,w1,w3,w4],[wp,w2,w1,w5,w3,w9c,w4],[0x666600006666,wp,w2,w1,w5,w3,w4],[w2q,wp,w2,w1,w5,w3],[w43,wp,w2,w1,w5,w3],[wp,w2,w1,w3,w6,w4],[w2q,wp,w0,w9,w1,w5,w3],[w43,wp,w0,w9,w1,w5,w3],[wp,w0,w1t,w1,w3,w4],[w1b,wp,w0,w1,w3,w4],[wp,w0,w2c,w1,w5,w3,w4],[w2r,wp,w0,w1,w5,w3,w4],[wp,w0,we,w1,w5,w3,w4],[wp,w0,we,w1,w5,w3],[w17,wp,w0,w1,w5,w3],[wp,w0,w9,w1,w3,w6,w4],[wj,wp,w0,w9,w1,w3,w4],[w97,wp,w0,w1,w5,w3,w4],[wp,0x9090909090909090,w0,w1,w5,w3,w4],[0x6666000066660000,wp,w0,w1,w5,w3,w4],[wp,w0,w1,w5,w3,w9c,w4],[0x666600006666,wp,w0,w1,w5,w3,w4],[wp,0x9999000099990000,w0,w1,w5,w3,w4],[w2q,wp,w0,w1,w5,w3,w4],[w2q,wp,w0,w1,w5,w3],[w43,wp,w0,w1,w5,w3],[wp,0x9999999900000000,w0,w1,w5,w3,w4],[wp,w0,w16,w1,w5,w3,w4],[w11,wp,w0,w1,w5,w3,w4],[wp,w0,w1,w3,w6,w4],[wj,wp,w0,w1,w3,w4],[wp,w0,w1,w5,w1v,w3,w4],[w37,wp,w0,w1,w5,w3,w4],[wh,w0,w9,w1,w3,w2g,w4],[wh,w0,w1t,w2c,w1,w3,w4],[wh,w0,w9,w1,w3,w3q,w4],[w6a,wh,w0,w9,w5,w3,w4],[wh,w0,we,w9,w1,w3,w6],[wj,wh,w0,we,w9,w1,w3],[w17,wj,wh,w0,w9,w1,w3],[wh,w0,wb,w9,w1,w3,w4],[wh,w0,wb,w1,w3,w4],[wh,w0,w44,w9,w1,w3,w4],[w53,w2,w0,wd,w5,w3,w4],[w53,w2,w0,w1,w7,w6,w4],[w53,w2,w0,w1,w6,w4],[wh,w2,w0,wd,w7,w6,w4],[wh,w2,w0,wd,w5,w3,wm,w4],[wh,w2,w0,wd,w5,w3,wm],[w24,wh,w2,w0,wd,w5,w3],[wh,w2,w0,wd,w3,w6,w4],[wj,wh,w2,w0,wd,w3,w4],[wh,w2,w0,w1,w3,wm,w6],[wh,w2,w0,w1,wm,w7,w6],[w2,w3h,w0,w1,w6,w4],[w9d,w2,w0,w1,w3,w6],[w7k,wa,w0,w1,w3,w4],[0x88888888ffffff88,w2,w0,w1,w3,w6],[w2,w0,wx,we,w5,w3],[w2,w0,wx,w9,w3,w6,w4],[w2,w0,we,w1,w5,w3,w27],[w8,w2,w9,wd,w5,w3,w4],[w8,w2,w9,w1,w7,w6,w4],[w8,w2,w0,w1,w3,w3q,w4],[w8,w2,w0,we,w1,w3,w6],[w2,w0,w1h,w9,w1,w3,w6,w4],[w8,w2,wg,w9,w1,w3,w6,w4],[w8,w2,w0,wb,w1,w3,w6,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 376) (nx := stop_x_6) (decHints stop_P 1625 [0x6e40e11e06e16e2,0x5ebb3e44ebb5e41e,0x8fe17e53e13e50e0,0x3ea8e7b0e13e2441,0xe18ebb8e7b1e12e2,0x61ebbbe43ebb6e40,0x5ae10e400fe19e5b,0xe16ebb25fe101fe,0x103ebb7e11ebb8e4,0xe13e500fe17e5b9e,0xe26e00bfe16e50ef,0xe16e25e472f07e43,0xe182f12e25e12e01,0x5ecb01fe172f002,0x17fe11e44e60e10e,0xe46e19e002fe15e0,0x4406fe16e537fe14,0x3e169e1220e1debb,0x6605e1220e1bebb,0xe71f0e13e01100e1,0x1f0e12e014e01e11,0x2fe11e00e10e01e7,0x4fe0b0002fe15e01,0xe1d4412fe00afe10,0xfe0ee14b4b1efe09,0xe0b6e04409fe0b05,0x3fe001fe0b00fe07,0xe14e00e119fe0550,0xfe0b1ce032f13e09,0x2206fe04402fe004,0xe24e05e24e0be0b1,0xb71f71f2e22e5b14,0x9e0b12fe13e06e0,0xeb6f6e06eb6f00fe,0x3eb6f5e21e104e13,0x9e20e1229e11e20f,0x5b5b2e091fb6fb6f,0xb6f9e20e05e5b92f,0xf205e5b5e113fb6f,0x21e19e213f212291,0x71f0e12e05e5bd2f,0x1ebb3e8d1e01e11e,0x42f7eb6f9e8d5e5b,0xe08db6fb6f0a2f9b,0xe05e5b0e17e21e13,0x6f0e02e27e5b3e17,0xae13e5b4e142f5eb,0x108e12e202fe192f,0xb0e13e5bbe1d2f4e,0x80df080df3e09b9,0x13e0a2fb6fb6f9e2,0x19e002fe15e013fe,0x1f008ebb25fe103e,0xe105e1bbbb1e12e7,0xfe10002fe15e010f,0xe14b4b06fe11e012,0xe100fe00bfe0b01f,0xfe1440afe12e00bf,0x14b4b0afe12e5b0b,0xe14408fe14e50ffe,0xe60b0b18fe13e0b,0x5e4ae2be46e1d8e4,0xe600fe16e01e44e0,0x2e15e64e1ae21e17,0x2e053f2000fe22e6,0xe60e06e5b84f5b5b,0x3e11e01e15e0de21,0x1e084f0be14e04e2,0xde253f1e211445e1,0xe5b3e20e62e5b84f,0x2e23e5b3e275f100,0xe23e5b2e02e68eec,0x11e072f225e00e63,0x441e11e01e11e21e,0x2f03e1d8fdbdb2e2,0xe125e09e12e06e68,0x260e094f0e075f01,0xbbe60e04e5b3e09e,0x1e4b0e03e21e04e5,0xfe61e40cfe009fe4,0x11e8f18fe61e9b05,0x664e0440efe61e02,0xe21e0b3ebb3e02e1,0x63f0e0b07f3e0b3,0xe102f1aebb1d667e,0x1e21ebb5e9b3e62,0xa2e12e9b02f6607f,0xe19e04e585f5e54e,0xe163f01e2ce117fb,0x27f000e1de20af,0x52e05e27e05500e1,0x10e04e24e010e8c5,0x49e05e47edd6601e,0x1ebb0e14e1d0e01e,0xe06e4de1d1e21e9b,0xb0df4f8f105e80,0xfe11e20afe11d4e1,0xe20e0113e2037f06,0xf8f002e109f16e03,0x47f03e5110b0b2e1,0xf7e01e2005e20e0b,0x16ebb037f0e00b0d,0xebb3e1008c8c00e,0x12e21e9bcebbf3f1,0xe18e22e157f020e,0x3e05500e10019f00,0xebb9e20e04e28c8c,0xe201122a4f06e8c1,0xc5e2664e8c200bb3,0xe12e05e24e9b0e8,0x29f00112e059b9b,0xe03edd2e15e0be10,0xe41edd1e10e01e43,0x21e9b1ebb0e43e05,0x95f12e01e19e1d1e,0xe20afe11d11067f4,0xae14e2639f06fe11,0xe100febb001d3e0,0x7e18ebb1e07e1550,0x4e11e25e10e07ebb,0xde57e15511fe195f,0x67f02e200f3f5e51,0xe29e09e20f039f66,0xa2206e61e0505e1a,0x5f1e24e60e07e12e,0xe0118c6e2004e8c8,0x102e8c008e8c0e41,0x1e117f1e23e05e8c,0x2e227f1e2117e9b0,0xa2e1f8f2200ae200,0xe0b10e077f10112e,0x1ea0b0df22003e22,0x14437f2e26ecc0e0,0xe203e109f229bf0e,0x77f8e60e049f0e11,0x32f00fe1fb0dfae1,0xf008c8c0abf05fe1,0xe247f1e2de1b4,0x9eec5e22e02e9b,0xe073f4e8c70e091f,0xc6e22e192f008e18,0x1e06e173fecec2e8,0x8fe16e0ce13e03e1,0x4e173f220eec2e21,0x8c4e2d2f118bf8bf,0x772e1c4f12eec2e,0x3f228eec2e210770,0xf5b5b3e291f020e3,0x3e271113f0e122c4,0xe17225eec8e28eec,0x9b4e14e242f11774,0x24eec228e5b1e19b,0x5eec6e2a2f020e72,0x2e5b0e01b1b441e0,0x2e12e21e5b4e13e2,0xe5b0e092f010e10f,0x1c4fecec2e8c3e22,0xfe16e54efe13e25e,0x4e10e4de13e54406,0xe12e5b28fe100fe5,0x41e20efe44b4b0af,0x2e04e20e4a5f04fe,0xe3b59f3b07e3b1e2,0xb3b0e470e0a5f002,0x2e8d8e7c8ea5e03,0x2e5b1e03e5b2e1be,0x23e5b3e2d4f5b1ea,0x3e0b3ea8e7b0e03e,0x2e2a5f445e02e211,0x22e0442e27c0df11,0xf1e15b220e146602,0x2113b3b17c0df169,0x9f1123b4e104b5f0,0x60607b00e5b02116]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7_1:=[[w8,w2,w0,wb,w1,w3,w4],[wl,w0,wb,w1,w3,w4],[w1b,w2,w0,w1n,w1,w3,w4],[w2,w0,w1n,we,w1,w5,w3],[w4q,w2,w0,we,w5,w3],[w2,w0,we,w1,w3z,w3],[w9e,w0,we,w1,w5,w3],[wf,w0,w9,wd,w5,w3,w4],[wf,w0,w9,w1,w7,w6,w4],[wf,w0,w32,w1,w5,w3,w4],[wf,w0,wb,w1,w5,w3,w4],[wf,w0,wb,w1,w3,w6,w4],[wf,w0,wb,w1,w3,w4],[w9f,w0,w9,w1,w5,w3,w4],[w2k,w0,w9,w1,w5,w3,w4],[wc,w0,w9,wd,w5,w3,w4],[wc,w0,w9,w1,w7,w6,w4],[wc,w0,w32,w1,w5,w3,w4],[w1e,w0,w9,w1,w5,w3,w4],[wc,w0,wb,w1,w5,w3,w4],[w1e,w0,w9,w1,w3,w6,w4],[wc,w0,wb,w1,w3,w6,w4],[wc,w0,wb,w1,w3,w4],[wc,w0,w9,w1,w5,w3,w18],[wc,w9,w1,w5,w3,w18],[w2,w0,we,w1,w5,w3,w2n],[w2,w0,w9,w1,w2n,w6,w4],[w2,ww,w0,we,w1,w3,w6],[wj,w2,ww,w0,we,w1,w3],[w2,ww,w0,wb,w1,w3,w4],[w2,w0,we,w1,w5,w3,w4r],[wr,w2,w0,we,w1,w3,w6],[wj,wr,w2,w0,we,w1,w3],[wr,w2,w0,wb,w1,w3,w4],[w30,w0,we,w9,w1,w5,w3],[w17,w30,w0,w9,w1,w5,w3],[w36,w2,w0,we,w1,w5,w3],[w2,w0,we,w1,w5,w3,w3p],[wu,w2,w0,w2c,we,w1,w5,w3],[w38,w2,w0,we,w5,w3],[w2,w0,we,w1,w2p,w3],[wz,w0,w9,wd,w5,w3,w4],[w1l,wz,w0,w9,w5,w3,w4],[wz,w0,w9,w1,w7,w6,w4],[wz,w0,w9,w1,w5,w3,wm],[w24,wz,w0,w9,w1,w5,w3],[0x4444666644446666,w0,w9,w1,w5,w3,w4],[w1b,wz,w0,w9,w1,w3,w4],[wz,w0,we,w9,w1,w5,w3],[w17,wz,w0,w9,w1,w5,w3],[wz,w0,w9,w1,w3,w6,w4],[w1q,w0,w9,wd,w5,w3,w4],[w1q,w0,w9,w1,w7,w6,w4],[w2,w0,w9,w1,w7,w2g,w4],[w2,w0,w1t,w2c,w1,w7,w4],[w2,w0,w1t,we,w1,w3,w7],[w17,w2,w0,w1t,w1,w3,w7],[w2,w0,w1t,w9,wd,w3,w4],[w6c,w2,w0,w9,w1,w7,w4],[w1b,w2,w0,w2c,w1,w7,w4],[w1b,w2,w0,we,w1,w3,w7],[w17,w1b,w2,w0,w1,w3,w7],[w1b,w2,w0,w9,wd,w3,w4],[w2,w0,w9,w1,w6d,w7,w4],[w2,w0,w2c,we,w1,w5,w7],[w2,w0,w2c,w9,wd,w5,w4],[w2r,w2,w0,we,w1,w5,w7],[w17,w2r,w2,w0,w1,w5,w7],[w2r,w2,w0,w9,wd,w5,w4],[w2,w0,we,w9,wd,w5,w3],[w2,w0,we,w9,w1,w7,w6],[w2,w0,we,wd,w5,w3,w4],[w2,w0,we,w1,w7,w6,w4],[w2,w0,we,wd,w5,w3,w7],[w2,w0,we,wd,w5,w3],[w1l,w2,w0,we,w5,w3,w7],[w2,w0,we,w1,w5,w7,w6],[w2,w0,we,w1,w3,w7,w6],[w2,w0,we,w1,w7,w6],[wj,w2,w0,we,w1,w3,w7],[w1p,w2,w0,we,w1,w5,w7],[w2,w0,we,w1,w5,w3,w7],[w17,w2,w0,w9,wd,w5,w3],[w17,w2,w0,w9,w1,w7,w6],[w4s,w2,w0,wd,w5,w3,w4],[w4s,w2,w0,w1,w7,w6,w4],[w2,w0,w9,wd,w7,w6,w4],[w2,w0,w9,wd,w5,w3,wm],[w24,w2,w0,w9,wd,w5,w3],[w2,w0,w9,wd,w3,w6,w4],[wj,w2,w0,w9,wd,w3,w4],[w1l,w2,w0,w9,w7,w6,w4],[w2,w0,wb,w1,w5,w7,w4],[w2,w0,wb,w1,w3,w7,w4],[wa,w0,w9,w1,w7,w6,w4],[wq,w0,w9,w1,w7,w6,w4],[w2,wg,w9,w1,w7,w6,w4],[w19,w2,w9,w1,w7,w6,w4],[w2,w0,wb,w9,w1,w7,w6,w4],[w2,w0,wb,w9,w1,w7,w4],[w2,w0,wb,w1,w7,w6,w4],[w2,w0,wb,w1,w7,w4],[w49,w2,w0,w1,w7,w6,w4],[w2,w0,w9,w1,wm,w7,w6],[w24,w2,w0,w9,w1,w7,w6],[w2,w0,w9,w1,w7,w10,w6],[w2w,w2,w0,w9,w1,w7,w6],[w2,w0,w44,w1,w3,w7,w4],[w2,w0,w9,w1,w7,w6,w4],[w5o,w2,w0,w1,w5,w3,w7],[w5o,w2,w0,w1,w5,w3],[w2,w0,w7g,w1,w5,w3,w7],[w2,w0,w1t,w32,w1,w3,w4],[w1b,w2,w0,w32,w1,w3,w4],[w2,w0,w32,we,w1,w5,w3],[w17,w2,w0,w32,w1,w5,w3],[w2,w0,w32,0xfefef2f2fefef2f2,w5,w3,w4],[0x1010d0d01010d0d0,w2,w0,w32,w5,w3,w4],[wt,w2,w0,w1t,we,w1,w3],[w17,wt,w2,w0,w1t,w1,w3],[wt,w1b,w2,w0,we,w1,w3],[wt,w2,w0,we,w1,w3,w6],[wt,wj,w2,w0,we,w1,w3],[0x1111dddd0000cccc,w2,w0,w1,w5,w3,w4],[wt,w2,w0,wb,w1,w3,w4],[wt,w2,w0,w44,w1,w3,w4],[w9g,w0,w9,w1,w5,w3],[w2,w0,we,w1,w2s,w3],[wi,w2,w0,we,w1,w5,w6],[wi,w2,w0,we,w1,w6],[wi,w2,w0,wb,w1,w5,w4],[w2,w0,w2m,w9,w1,w6,w4],[wi,wa,w0,w9,w1,w6,w4],[wi,w2,w0,wb,w1,w6,w4],[wi,w2,w0,wb,w1,w4],[wa,w0,w9,w1,w3,w2g,w4],[w2,wg,w0,w9,w1,w3,w2g,w4],[w2,w0,w2c,w1,w2g,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 376) (nx := stop_x_6) (decHints stop_P 2321 [0xf022e00edb0e20e1,0x5b20e00e27ea59,0x160e087f0e0d4f22,0x65e097f15fe1db5e,0xde01e606fe03e7be,0xe01afe43e01e45e6,0xfe10cfe010fe400f,0xc6f3ea2e200fe01a,0x60e20e61e20075e0,0xcc0df1663e11e20e,0xbedd1122112213e0,0xc0df8e13e03e13ea,0x1e63e03e1ce63e0d,0xe15e61e0ec0df8e1,0xe61e0662e01e6000,0x4e0cc0df3e021219,0xeabe65e0fc0df4e6,0x75ebbbea3e002f,4972258235821755,0xeac5f100661e11ea,0xe17ea9edd11aa115,0xe04e1be00e15e4b5,0x4e1de63e079f8e13,0xe4f103e100e11e0,0xf13e04e1662e016e,0x4e61e089f8e100e4,0xbbf001e16e63e01,0x5e6c5f3e0a1a18e,0xedd04fe65e099f3e,0x44a9f1eddc0fc0f1,0xd0df07fe0de25e0b,0xe1d8e01e0b14fe07,0xa7f0e7c2eb0f8e04,0xe1002e13e0115e7c,0x2e19d0df104e3b7,0xe15e05e3b2e1a7f0,0xe11e0a7f2e7c0e02,0xe03e7cae000fe7ca,0x2e00e10012e02ea0,0xdf2e3bad0df0edb,0xe3b4e1cbf15e09d,0xe03e7c8e08e20e60,0xbe7c9e10e27e7c7,0x22e15e02e23e7c6e,0xe10e22e14e3b0edb,0xe600e3b1e11e21,0xb1e24c5e0b3e21e,0xa7e20e73e0b3e23e,0xea4ee40df03e7c1e,0xc1eccbe9b220e4c2,0x104e9b5e4cb0f7c7,0xe047c7c10e9b141e,0x7e1d18fe05e1d16f,0x21e6d5ea2e208fe0,0x1e022b7f20e9b33e,0xea3b6e25e03e40e2,0x1e2dbf3b4ea3b3b3,0xe42e25e3bb7f3b3b,0x5e9b43e6004b5e05,0x22e6d9ea1e23e6ab,0x9e041ecc1e28ea2e,0xe0b4e23e04b3e9b,0xe3b4e0ed0df3b6e2,0x27e01e6d2ea75e20,0x3b3b3ea3b3b2215e,0xe3b3e2ebf3b4ea,0xea0e3b555e21e3b0,0xb02e3b524e03b3b3,0xe0c7f002e3b12f3,0x1e3b000e3b0e2d7f,0x9b12f04ecc2e05e2,0x43e2e7f6d6d1e23e,0x5eccc7f04e9b6e0,0x5e623e0b9f20e61e,0x7f04e9b4e04b20e0,0xe213e0d5f203e9bd,0xde7f005e6d72ecc4,0x10d5f0e0b9f002e6,0xb4ea4e23e112f02e,0xe71e22e1e5f005e3,0x7c0e21e76e21e3b1,0x61e06ea6e9be5f1e,0x11e06e13e004f20e,0x22e6d1e13e77e24e,0x4f002e3b775ebb4e,0x1ea0e3b4e2070e00,0x6e3b12f15e00e1,0x3e02e23e3b2e1c9f,0x200fbf2665eac9f1,0xf9b2ebb1e032ea4e,0xe0fbf0e070e9be7,0x2e201e2e5f14e207,0x203ea00f7f2664ea,0xf21e01e21e00e14e,0xe6d5ebb6e271e0f4,0xf4f0e0f7f001e3b0,0xebb1ec6f2ebb2e20,0xe004f0e9bb9f9b1,0x2e20e0f7f0e0fbf,0xea0cf1e20e00e20e,0xdf1cf2e22e602210,0xb0b0e2e5f100ee0,0x1ecc1ec6f4ea6e0,0xe00ecc0e00ec6f4e,0x4e10e02e62e03e11,0x3e11ea1e10ea3e06,0xad6f6ea2e21e11ea,0xe7c2cf7c7c0e071e,0x2e9b1ebb0e02e25,0x1e20e9b2ebb0ea1e,0x7e7c1e01ecc1eb0f,0xb0f7c7c0e9f9bd9f,0xf7c7c661e03ea5e0,0xf6ecc12e9b5e7c08,0xc4ae7c2ecc1ee40d,0xe22e06e211d1d2e7,0xe7c667e07c7c0e00,0xe02e24e7c3e0d9f5,0x6aaf5f011f9f2e24,0xe10af10e01e100e,0x8f01b0ea5d2e005f,0xe7c2cf7c3cf6111,0xe7c40e7c92e7c08f,0xe61e06ea6e9be1f3,0xae1f1e123e0e9f20,0xe61e03ea5e0117e,0x7ce1f7c7c2e0b0f2,0x5f9baebbb0f1e05e,0xf4f0e070e070e9bd,0x4e21e101eae1f6e0,0x106f12e23e10e011,0xb9b0e77ebb11222e,0xb0f00700330e0ab9,0x100e12e21e02e200,0x21e100e1e1f004cf,0xe3bb7f5e21122112,0x221e3b663b3b3ea1,0xe3b1af3b22e3b51f,0xe3b28bf0ea2cfaa2,0xd2ea4e21e3b16f02,0x2e3bd6f001e3b5e6,0x9b9b2af0e0d6f00,0xe25cf65ec6f0016f,0x4e3b7661e3b5e6d5,0x7003e3b1e20e06e2,0x2e3b6cf3b02e3b,0x60e01e3b070e0d9f,0xea4e21e3b703e3b,0xe9f002e3b7001e3b,0x1e16e23e3b070e0,0x2e13af12e21e10e,0x12e9b1e3b4e108f0,0x6d6d16ecc1e14e9b,0xc2e1201df0e9b2e1,0xed0df23e02e29ec,0xe3b03b3e03e23b4e,0x3e60301df22f1f02,0x21e6004ea3e06cf2,0x25e126f11e21e18e,0xe1f9f122e114f12e,0x5e10e03e3b51e3b2,0xb5e10e00e1223b3b,0xf5f001e128f101e3,0xb3b0e12115e3b2e1,0x3b0e15b2e126f123,0xe183f136f1e3b5e1,0x23e3b2e10af10cf2,0x3e11e3b3e10e3b7e,0x105faa2e146f12e2,0x5b5b1020e15e3b2e,0x1cf00e103b11236f,0x6f1ea1e12e2600b1,0xdf00e11e0d4f0e23,0xee0df3ea2e60a01,0xb5e15b112e206f0e,0x128f101114f123b3,0x6f1e183f11005b5e,0x8f038f004e3b4e14,0x4e3bf1f5e3b2e11,0x2175f104af0e17cf,0xe00e1014f211d4f2,0xc0df0ebf0e2dbf21,0xdf21283f1c5f0e0c,0x3b01e61e01e1e01,0x1df011df3b0f01df,0xf66311df08cf2211,0x3af0e3b1af3b05a,0x2e20611df6693f2e,0xdf002e112f104e3b,0x5e3b1e12e04e2711,0x3ea3b3b0e00ea4e2,0x811df0e05d003e3b,0xe3b93f3b1e0331e2,0xf67e11e3b1ea16f4,0xe6114e20e10ea9c,0x16e3b611df167e3b,0x3b2e02e13b3b1e01,0xb7cf102e118f007e,0x10ea6af67e1668e3,0x7e3b1ea1e3b1e60e,0x6ea6e9b6e3b4af16,0x6000ea0e07e70e3b,0xe25e10e01e16e21e,0x2e1e1f002e112f12,0x4b22e0661ea5e3b,0xe02af43f43f1e24e,0xe43f811df43f43f2,0x642200fe01cfe0b5,0xe65cf22e6003ea6e,0xa4e25e7c9cf7c7c2,0x1e04e6d1e05e6d5e,0x1e04e3b01fe13e3b,0xfbbbb0e07ea9e1d,0x5fe12e00b0b114b,0x6dbe13e01e17bbbb,0xea2e22e19e00e11e,0x40df4ebb3ea4e3b5,0x1ee40df5ea4e01ee,0xbb02e22e141219e0,0x22be07eaae02e100,0xae08e7c3ea3e1e1f,0x9eade10e03ea5e7c,0x12f3e3b2dbdb13e0,0xe3b04ea1e10e23e1,0xe7003ea5e74e600,0xe05e0b440afe00e2,0x45e9b0bfe02e12af,0xfae62e04e12e9b10,0x15fae0b11df7e0e1,0xae9b2e66e01e19e0,0x16e65e048f4e14e0,0x31104e11e8c001,0x1df001e13e0acf07,0x1e1223e16e24e1b1,0xf002e125f12e00e2,0x7e12e010e04e115,0x7021dfae14e025f1,85461053229579783,0x2121be025f2e01ce,0x6e23e61e07afae0,0x2e3b58f3e03e20e,0xe08af002e3bdb3b,0xb18c8c3b3b2e468f,0xf1139af3b03b3b07,0x7e058fce0aaf621d,0xe03ea3b3b9af4e05,441811263668]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7_2:=[[w2,w0,wb,w1,w3,w2g,w4],[w2,w0,wb,w1,w3,w4],[w2,w0,we,w1,w3,w2g],[w17,w2,w0,w1,w3,w2g],[w2,w0,w2c,w1,w3q,w4],[w2,w0,we,w1,w3,w3q],[w17,w2,w0,w1,w3,w3q],[w6c,w2,w0,we,w1,w3],[w2,w0,w1,w3,0xffff00ee00ee00ee,w4],[w1b,w2,w0,w1,w3,w18,w4],[w6a,w2,w0,we,w5,w3],[w2,w0,we,w1,w6d,w3],[wa,w0,we,w9,w1,w5,w3],[w2,w0,wb,we,w1,w5,w3],[wa,w0,we,w9,w1,w3,w6],[w2,wg,w0,we,w9,w1,w3,w6],[w2,w0,wb,we,w1,w3,w6],[w2,w0,wb,we,w1,w3],[w2,w0,w44,we,w1,w3],[wa,w0,we,w1,w3,w6,w4],[w2,w0,w9h,we,w1,w5,w3],[w2,w0,we,w1,0xff11ff00ffffff00,w3],[w2,w0,we,w1,w2d,w5,w3],[w2,w0,we,w1,w2j,w3],[wa,w0,we,w1,w5,w3],[w19,w2,w0,we,w1,w5,w3],[w7f,w2,w0,w1,w5,w3],[wa,w2,w0,we,w1,w3,w6],[wa,w0,we,w1,w3,w6],[wq,w0,we,w1,w3,w6],[w2,wg,w0,we,w1,w3,w6],[w19,w2,w0,we,w1,w3,w6],[w2,w0,wy,w1,w3,w6],[w7f,w2,w0,w1,w3,w6],[w2,w0,we,w1,w3,w6],[w2,w0,w56,we,w1,w5,w3],[w17,wa,w0,w9,w1,w5,w3],[w17,w2,w0,wb,w1,w5,w3],[w17,wa,w0,w9,w1,w3,w6],[w17,w2,w0,wb,w1,w3,w6],[w17,w2,w0,wb,w1,w3],[w17,w2,w0,w44,w1,w3],[w2,w0,w6e,w1,w3,w6,w4],[w2,w0,w6e,w1,w3,w4],[w4s,wa,w0,w1,w3,w6,w4],[wk,w2,w0,wb,w9,w5,w3,w4],[wk,w2,w0,wb,w5,w3,w4],[w2,w0,wy,wb,w1,w5,w3],[w31,w2,w0,wb,w1,w5,w3],[w13,w2,w0,w9,w3,w6,w4],[wa,w2,w0,wb,w1,w3,w4],[w13,wa,w0,w9,w3,w6,w4],[wa,wg,w0,w9,w1,w3,w4],[wa,w0,wb,w9,w1,w3,w4],[wa,w0,wb,w1,w3,w4],[wq,w0,wb,w1,w3,w4],[w7h,w2,w0,w9,w1,w3,w6,w4],[w1d,w2,w0,w9,w3,w6,w4],[w2,wg,w0,wb,w9,w1,w3,w4],[w2,wg,w0,wb,w1,w3,w4],[w19,w2,w0,wb,w1,w3,w4],[wk,w2,w0,wb,w9,w3,w6,w4],[wk,w2,w0,w9,w3,w6,w4],[wk,w2,w0,wb,w9,w3,w4],[w1g,w2,w0,wb,w1,w3,w6,w4],[wk,w2,w0,wb,w3,w6,w4],[w2,w0,wy,wb,w1,w3,w6],[w31,w2,w0,wb,w1,w3,w6],[w2,w0,wb,w1,w3,w10],[w2w,w2,w0,wb,w1,w3],[w54,w0,wb,w1,w3,w4],[w2,w0,wb,wv,w1,w3,w4],[w1g,w2,w0,wb,w1,w3,w4],[w2,w0,0xe0e0e000e0e0e000,wb,w1,w3,w4],[w2,w0,wb,w5n,w3,w4],[wk,w2,w0,wb,w1,w3,w4],[wk,w2,w0,wb,w3,w4],[w2,w0,wy,wb,w1,w3],[w31,w2,w0,wb,w1,w3],[w2,w0,w45,w1,w3,w6],[w2,w0,w98,w1,w3,w6],[w7l,w9,w1,w5,w3,w18,w4],[wc,w0,w29,w5,w3,w27,w4],[w2,w0,w29,w5,w27,w7,w4],[wi,w2,w0,w29,w5,w27,w4],[w2,w0,w29,w3,w27,w6,w4],[wp,w0,w29,w5,w3,w4],[w8,wc,w0,w29,w3,w6,w4],[w2,w0,w32,w29,w5,w3,w4],[w8,0x3232f2f23232f2f2,w2,w0,w5,w3,w4],[w8,w2,w0,w7i,w5,w3,w4],[w8,w2,w0,w29,w7,w6,w4],[w8,wi,w2,w0,w29,w6,w4],[wp,w0,wx,w1,w5,w3,w4],[w8,wi,w2,w0,wx,w1,w6,w4],[w2,w0,wx,w1o,w5,w3,w4],[w2,w0,wx,w4t,w5,w7,w4],[w2,w0,wx,w2t,w3,w6,w4],[wp,w0,wx,w5,w3,w4],[w8,wl,w0,wx,w3,w6,w4],[w8,wc,w0,wx,w3,w6,w4],[w2,w0,wx,w32,w5,w3,w4],[w8,w2,w0,wx,w2p,w3,w4],[w8,w1q,w0,wx,w5,w3,w4],[w8,w2,w0,wx,w7,w6,w4],[w7m,w2,w0,wx,w5,w3,w4],[w8,w3w,w0,wx,w5,w3,w4],[w8,w2,w0,wx,w2s,w3,w4],[w8,wi,w2,w0,wx,w6,w4],[w2,w0,wx,w1h,w3,w6,w4],[w8,wq,w0,wx,w3,w6,w4],[w8,w2,wg,w0,wx,w3,w6,w4],[w8,w2,w0,wx,w3,w10,w6],[w2w,w8,w2,w0,wx,w3,w6],[wl,w2,w0,wx,w3,w6,w4],[wc,w2,w0,wx,w3,w6,w4],[wi,w2,w0,wx,w6,w4],[w2,wn,w0,wx,w3,w6,w4],[wo,w2,w0,wx,w3,w6,w4],[w2,w0,wx,w5,w3,w18,w4],[wp,w0,w1,w5,w3,w27,w4],[wp,w0,w4t,w1,w5,w3,w4],[w8,wc,w0,w1,w7n,w3,w4],[w8,w2,w0,w1,w7n,w7,w4],[w57,w2,w0,wd,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 376) (nx := stop_x_6) (decHints stop_P 2136 [0xdb3b2e02e3b8c8c,0x23b3b103b40e3b4e,0x64e03ef1f0e3b2e0,0xe0111e61e00e0b6e,0x3e020edbde00edb2,0xffe67e0bcf9e012f,0x1df0e0c7fbe08af0,0xe648e6ce027c7c62,0xd7f7e068fde007f,0x6e02243f43faaf0e,0xefe011fe70afe00b,0x1cfe04c4c09fe0b0,0x5f09fe004fe4cee7,0xe6de018fe719fe0e,0x27c7c0b19fe61e07,0xe19e02e4c09fe02e,0xedd01fe69e0c9f02,0xe01e4c5e40e17e21,0xb40e4c5e02e4c113,0xe61e09b9b0b4c4c0,0x8fe0b0fb0f921df6,0xe13e200e20e10e20,0xe4cbaf4c2e03e4c0,0xbc21df0ccf211442,0x2e4c0e1dcf10cf00,0x40e4c2e0baf4c2e0,0x61e024c4cdcf01cf,0x9e0f21df0e21df6e,0xbaf2e077f00b4e6,0x3e02ea4c2dcf00fe,0x31df4e64e0ee0df,0xcfe010fe0b00fe0,0xe12e0ce11e4004e4,0x5ea8e20e11e06e40,0x1e9b2e0b0fb0f266,0x7fe69e02e110fe0,0xe9b2eb0f3e04ebb,0xe02e110fe01e9b00,0x41e24c4c12fe40bf,0x1ea4e2444c4c04fe,0xe24c4e12ee3f5e4c,0x4e2ee62e118fe61,0x2e23e0131df445e,0x2444c4c1e20044ae,0x1e2ecf0e4c2e42e,0x5f22f9f22e10661e,0xbe4c2e05e4cfcf11,0xf5f7e04c00fe044,75310391283829774,0xe4c0662e1fcf1204,4759859977122066,0x8fb8f5e10af7c2e1,0x40e2001e11ea4e2b,0x9b0e4c3e105f25e1,0x18f7e02e4cee09b,0x6447e4c4e06e4c0e,0xcf666e4cae6000fe,0xe4cee099ae4c0e63,0xe05e4c0e0e1f7e02,0x1ee40df5e048e66,0x9e241e07ee40df5e,0xe63e01e14b4b3e0b,0x1dfce11e06e15e05,0x226e14c08fe07753,0xb2e1caf16e02e211,0xe1002e62e05e60b0,0x31dfce12e0caf106,0x19e0ce617e00e77,0xf3e021219e0caf2e,0xe0b7e0831df5e006,0xdaf104e100fe01cf,0x62e96e67e0be12e0,0xf3e02121de0daf6e,0x6e02e2be603fe04c,0x10e44c00daf100e1,0xe00e1dbdb60e42e,0x1df921df03b3b6d6,0xb111e3b1e00e3b53,0xc0df03b3b6d112e3,0x3b3b6d7b0e3b79fd,0xd2e3b0e6d48f6d6d,0xf6b31df0a31df3e6,0x10661e6d0077c31d,0x40e4c3e01e4c0e01,0x600201df0b4c4c0b,0xb31df0a31df8e06,0x11e6ee1000e604fe,0x3b04fe677c31dfce,0xeaf3b6e20e04e23e,0x470e0131df002e3b,0xaf023e04e23b3b0e,0xe2ce0dbdb2e25e0e,0x3b1e160e0e31df01,0x1df3b8e20e02e23b,0x47722ecf422e3bf3,0x11c20e15e23b3b0e,0x126f20e10e20e50e,0xe29e1fcf12e23e,0x60e0041df1edb3e2,0xe2110caf0e0baf8e,0x2e2f31df2edb1e10,0x4f22e122edb00660,0x1df2edb1e125f221,0x66241df001e3b014,0xedb2e102fe0341df,0x3e0441df0edb7e05,0xe67e0541df9e028f,0x1641df5b20e1011b,0x1b5f5e1b5f6e1ccf,0xe1faf1741df1e3b1,0xb2e1431df1c21df2,0x41df0641df1e11e3,0x201e1dcf136f00b7,0xf11faf112edb2ce1,0x1dbdb1e10e010ef1,0x3941df0e183f3b1e,0x22e1000e21a41df3,0xdb2e17ea0226edb2,0x2b41df0e146f222e,0x1df11dbdb1c41df2,0xfe21df03b6601004,0xb1e0107e3b60731d,0xf3b3e03b07b003b3,0xe0f21df002e3bbc,0xedbd41df00e3b007,0xf0049f006e41df01,0x87f0097f0e0041d,0xdf4e602e3b0a01df,0xb0e10831df0e0031,0xe5b441df21169f3,0xe3baf41df147b1,0xdf112e3b111e3b1e,0xb03b3b141df3be31,0x3b89fec0df541df3,0x941df021df3b7b0e,0xf001e3bb41df3b3b,0x251df6151df0051d,0xb3b351df00e3b077,0xe4c0e0110451df63,0x4c2e0241df4c0e01,0x4c4ca41df038f40e,0x2e0660e00e6c41df,0xb8e0151df0051df,0xdf166e103e1000e6,0xe7251dfce12e6341,0xe00edb2e00e17e60,0x7cf3e0f41df0edbd,0xe04e68e0351df9e0,0xedb2e616e60ee65,0xe64af3e6a0edb7e6,0xe1db2e17e6451df5,0xe2be65e0551df17f,0xdbdb0ea0e12edb12,0xdf22651df0edb2e2,0x60ea03ea1edba751,0x3b20e02210e20e10,0xf5b2ea127ea851df,0x51df22e01df0e2cb,0x11ab51df44a51df9,0x3b3b0edb0e03b1e0,0xe3b8e0bcf3b3b0e0,0xfe00edb2e011600,0x1df5e0951df0edb0,0x5fe68e0bcf5e0f0,0xe65e3b0e1221edb,0x3b003b4e03b110e0,0xdf03b6e65e03b03b,0x3be51dfd51df0c51,0xb1e0061df3bf51df,0x261df06161df61e3,0xdf97f087f0abf94f,0x51df03b0141dfe31,0xf99f0e0fc0df2e05,0xa51df3b651df941d,0x607af03b011df3b0,0x66361df001e3b006,0xdf8e0b4f3e0461df,0x751dfa41dfde0241,0x311df3e0b51df4c,0xe67e0361dfce062e,0xe6341df2e61ae609,0xdf5e65af3e6a1a19,0xf7e02e4c09fe6461,0xe66e05e4c0e0711d,0x66af7e62e4cee648,0x4c6ce4c3e65e4c0e,0xea9ebb4e68e04e2,0xf2bb4ea2e22ea1e4,0x1e05e2443e7b561d,0x43e05ea6e5b112ea,0x1e29e162e01e52e,0x1e03e514fe1661df,77662977566351588,0xbbbb04fe10e45e10,0x20e7b6e03e7d7b7b,0x3e23e07ea0e12e,0xe2561df3e5b2e7b,0x61df21ecc0e23ea7,0x22ea6e5b7b7b4e27,0x761df210e5b1e12e,0x2e25e1706e25e5b,0x103febb2e11e2110,0xe1bb126e48c8c00e,0x2be75e87e2002043,0x2e42e233770e05e,0xe4b111e04e44ea1e,0x1e21e9b5ebba0e02,0xebb961df11861df4,0x3e4bb421e48e45f3,0xdf221ea4e5a61df1,0x40e11e28e11e0a61,0xe4b43ea78f40e00e,0xebb4e2a421e42ea0,0xe1c3ebb3ea9e3b07,0x2eac2fc2f0e27ea2,0x112e23ea1eab3ebb,0xea5b5b2e22ea6e5b,0xb5b0e7baebb7e7b0,0xc2e27ea3ebbeea75,0x6e20ea0e27ea3e1,0xf2e27d6eaa3f1120,0x10e5ae61dfaad61d,0x78f5b5b1e51e7b1e,0x7e7b22a3f7b00e7b,0x5e5b2e05e5b660e4,0xbd61df7b1e411066,0x7b4210e213b3b1e7,0x41e5b2e00e47b27b,0xdf7b7b0e413e5b1e,0x5b2e61e5b8e4be61,0x3d1e20ecc0e7b17e,0xe14e3d227e17006e,0xe09e71220e01e3d0,0xe73e466cb2e01e40,0x415fe72e23e73e36,0x4e71ea0f3e71e02e,0x22e18e74e24e76e1,0xfea1f5ea7e42e73e,0xa5e8c00febb0e700,0xe02e50e102febb1e,0xea00113ea113ebb3,0x6e5b3bbbb114ebb5,0x68e20e11ea1e12ea,0x2ebb6e5b1ee6f6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7_3:=[[w57,w2,w0,w1,w7,w6,w4],[w2,w0,0xdddddd00ffffff00,w1,w3,w6,w4],[wp,w0,w2t,w1,w5,w3,w4],[w2,w0,w1h,w2t,w1,w3,w6,w4],[w2,w0,w2t,wd,w5,w3,w4],[w2,w0,w2t,w1,w7,w6,w4],[wa,w0,w2t,w1,w3,w6,w4],[0x22222200ffffff00,w2,w0,w1,w3,w6,w4],[w8,w2,w0,w1,w58,w6,w4],[w8,wl,w2,wd,w5,w3,w4],[w8,wl,w2,w1,w7,w6,w4],[w8,w2q,wp,w0,w1,w5,w3],[w8,w2q,w0,w1,w5,w3],[w43,w8,wp,w0,w1,w5,w3],[w8,wr,wp,w1,w5,w3,w4],[w8,wp,w0,w1,w3,w6,w4],[wj,w8,wr,wl,w1,w3,w4],[w8,w38,wf,w0,w5,w3,w4],[w8,wf,w0,w1,w2p,w3,w4],[w8,w47,w0,w1,w5,w3,w4],[w8,wf,w0,wd,w5,w3,w4],[w8,wf,w0,w1,w7,w6,w4],[w8,w9i,w0,w1,w5,w3,w4],[w8,wf,w0,w1,w2s,w3,w4],[w8,wi,wf,w0,w1,w6,w4],[w8,wf,wn,w0,w1,w3,w6],[wf,w0,w1,w6g,w5,w3,w4],[w8,wf,w0,w1,w2j,w3,w4],[wf,w0,w1h,w1,w3,w6,w4],[w8,w3a,w0,w1,w3,w6,w4],[w8,wf,w0,w1,w3,w10,w6],[w8,wc,w2,w0,w1,w7,w6,w4],[wc,w2,w0,w1h,w1,w3,w6,w4],[w8,wc,w0,w1,w5,w3,w2n,w4],[w8,w38,wc,w0,w5,w3,w4],[w8,wc,w0,w1,w2p,w3,w4],[w8,wc,w0,wd,w5,w3,w4],[w8,wc,w0,w1,w7,w6,w4],[w8,wc,w0,w1,w2s,w3,w4],[w8,wi,wc,w0,w1,w6,w4],[w8,wo,wc,w0,w1,w3,w6],[wc,w0,w1,w6g,w5,w3,w4],[w8,wc,w0,w1,w2j,w3,w4],[wc,w0,w1h,w1,w5,w3,w4],[w1g,wc,w0,w1,w3,w6,w4],[w8,wc,w0,w1h,w1,w3,w6,w4],[wc,w0,w1h,w1,w3,w6,w4],[w8,w3l,w0,w1,w3,w6,w4],[w8,w1e,w0,w1,w3,w6,w4],[w8,wc,w0,w1,w3,w10,w6],[w8,wc,w0,w1,w5,w3,w18],[w8,w2,w0,w1,w2n,w6,w4],[w8,0x9898989898989898,w0,w1,w5,w3,w4],[wj,w8,w4j,w0,w1,w3,w4],[w8,wz,w0,wd,w5,w3,w4],[w8,wz,w0,w1,w7,w6,w4],[w8,w1q,w0,wd,w5,w3,w4],[w8,w1q,w0,w1,w7,w6,w4],[w8,w1q,w0,w1,w5,w3,wm],[w24,w8,w1q,w0,w1,w5,w3],[w8,0x7777666677776666,w0,w1,w5,w3,w4],[w8,w1q,w0,w1,w3,w6,w4],[wj,w8,w1q,w0,w1,w3,w4],[w2,w0,w69,w5,w3,w7,w4],[w8,w2,w0,wd,w7,w6,w4],[w8,w2,w0,wd,w5,w3,wm],[w24,w8,w2,w0,wd,w5,w3],[w8,w2,w0,wd,w3,w6,w4],[wj,w8,w2,w0,wd,w3,w4],[w1l,w8,w2,w0,w7,w6,w4],[w24,w1l,w8,w2,w0,w5,w3],[w2,w0,w1h,w1,w5,w7,w4],[w8,w2,w0,w1,w3,wm,w6],[w1g,w2,w0,w1,w7,w6,w4],[w2,w0,w1h,w1,w7,w6,w4],[w8,wa,w0,w1,w7,w6,w4],[w8,wq,w0,w1,w7,w6,w4],[w8,w2,wg,w1,w7,w6,w4],[w8,w19,w2,w1,w7,w6,w4],[w8,w2,w0,w1,wm,w7,w6],[w24,w8,w2,w0,w1,w7,w6],[w8,w2,w0,w1,w7,w10,w6],[w2w,w8,w2,w0,w1,w7,w6],[w8,0x9999888899998888,w0,w1,w5,w3,w4],[wi,w2,w0,w1h,w1,w5,w4],[w1g,wi,w2,w0,w1,w6,w4],[w8,wi,w2,w0,w1h,w1,w6,w4],[wi,w2,w0,w1h,w1,w6,w4],[w8,w2,w0,w2m,w1,w6,w4],[w8,wi,wa,w0,w1,w6,w4],[w8,wi,wq,w0,w1,w6,w4],[w8,wi,w2,w0,w1,w10,w6],[w2w,w8,wi,w2,w0,w1,w6],[w8,w2,w0,w1,w59,w6,w4],[w1g,w2,wg,w0,w1,w3,w4],[wa,w0,w1h,w1,w3,w4],[w49,w2,w0,w1h,w1,w3,w6,w4],[w19,w2,w0,w1h,w1,w3,w4],[w2,w0,0xdddddd0000000000,w1h,w1,w3,w6,w4],[w8,w1r,w0,w1,w3,w6,w4],[w8,wa,wg,w0,w1,w3,w4],[w8,w4a,w0,w1,w3,w6,w4],[w8,w2,w0,0xeeeeee22eeeeee22,w1,w3,w6,w4],[w8,w1d,w2,w0,w3,w6,w4],[w8,w2x,w0,w1,w3,w10,w6],[w8,w3l,w0,w1,w3,w10,w6],[w2,w4u,w0,wd,w5,w3,w4],[w2,w3h,w0,wd,w5,w3,w4],[w1l,w2,w3h,w0,w5,w3,w4],[w2,w3h,w0,w1,w7,w6,w4],[w2,w3h,w0,w1,w5,w3,wm],[w24,w2,w3h,w0,w1,w5,w3],[wl,w2,w0,wd,w7,w6,w4],[wl,w2,w0,wd,w5,w3,wm],[w24,wl,w2,w0,wd,w5,w3],[wl,w2,w0,wd,w3,w6,w4],[wj,wl,w2,w0,wd,w3,w4],[wl,w2,w0,w1,wm,w7,w6],[w54,wa,w0,w1,w3,w4],[wq,w7o,w0,w1,w3,w4],[wl,w13,w2,w0,w3,w6,w4],[wl,w13,wa,w0,w3,w6,w4],[wi,w2,w0,w4v,w1,w6,w4],[w2,ww,w0,w3u,w1n,w1,w5,w3],[w5j,w0,w1n,w1,w5,w3,w4],[w2,w0,w7p,w3u,w1n,w1,w5,w3],[w2,w0,w7p,w3u,w1,w5,w3],[w2,w0,w1n,0xefefcfcf00000000,w1,w5,w3],[w9j,w2,w0,w3u,w1,w5,w3],[w2,w0,w3u,w1,w5,w9k,w3],[w2,w0,w1n,w1,w5,0xffeeffcc00000000,w3],[0xee00cc00ee00cc,w2,w0,w3u,w1,w5,w3],[0x4444888844448888,w7q,w2,w0,w1,w5,w4],[0x1111222211112222,w7q,w2,w0,w1,w5,w4],[w2,w0,w3n,w1,w2g,w4],[w2,0xcccc00eecccc00ee,w0,w1,w3,w4],[w2,w0,w1,w3,w6h,w6,w4],[w2,w0,w1,w3,w2o,w6h,w6],[0x8888cccccccc,w2,w0,w1,w3,w2o,w6],[w30,w0,w1o,w1,w5,w3,w4],[w2,w0,w6i,w9l,w5,w3,w4],[w9m,w2,w0,w6i,w5,w3,w4],[w2,w0,w1o,0xf0d0f0c0f0d0f0c0,w5,w3,w4],[w2,w0,0xd0d0c0c0f0f0f0f0,w1o,w5,w3,w4],[w2,w0,0xdd55cc00ddddcccc,w1,w5,w3,w4],[w33,w2,w1c,w1,w5,w3],[wt,w2,w1c,w1,w5,w7,w4],[w2,wn,w1c,w1,w5,w3,w7],[w2,w0,w1c,wd,w5,w3,w4],[w2,w0,w1c,w1,w7,w6,w4],[w2,w1c,wd,w5,w3,w7,w4],[w2,w1c,w1,w5,w7,w6,w4],[w2,w1c,w1,w7,w6,w4],[w2,w1c,w1,w5,w3,wm,w7],[0x22222222cccccccc,w2,w0,w1c,w1,w5,w3],[w2,wn,w0,w1c,w1,w3,w6],[w2,w0,w39,w1,w5,w3,w4],[wa,w0,w1c,w1,w3,w6,w4],[w2,w0,w39,w1,w3,w6,w4],[w2,w0,w1c,w1,w3,w10,w6],[w35,w2,wd,w5,w3,w7,w4],[w35,w2,w1,w7,w6,w4],[w35,w2,w1,w5,w3,wm,w7],[w33,wf,w2,w0,w1,w3,w6],[wc,wf,w2,w0,wd,w5,w3],[wc,wf,w2,w0,w1,w7,w6],[w1e,wf,w2,w0,w1,w3,w6],[wc,wf,w2,wg,w0,w1,w3,w6],[wf,w2,w0,w1,w2n,w6,w4],[wf,w2,w0,w1,w2p,w7,w4],[w1s,wf,w2,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 376) (nx := stop_x_6) (decHints stop_P 2292 [0xe16e5b3002e161e2,0xe54e15e5b1e10e01,0x3e91e16e0be10e01,0x50e16e01e4eebb11,0xecceebba5b5b2e15,0x5e12ea0e03e17e00,0x411aa111ea1e11ea,0x2e40e12e0ce1004e,0x994ea003e16e0ce1,0x18e7b0e03e2111e0,0x3f226e7b3e13e22e,0xe5b84f221e05ebb5,0x2e49e5b01e5b2e05,0x61df0e4661df3ebb,0x41e2de4110e22e48,0x41e218fe405e4224,0x1e1442e10e40bf7e,0xb961dfbbbb112ebb,0xebb7e820e14e22e9,0xdf120e16e22e1445,0x2110e25e12e2a61,0x7e22e411443e10bf,0x3edd5ea0e11e22e0,0x3edd1e17ea2e100,0xe21ee6f4ea8e260e,0x22e12ea0e25ea001,0x10ea5b5b5e21e12e,0x9ecc2e19ea5e5b1e,0x21e12e22e11e21e6,0x4e61e10e63e2113e,0x5e25e48e12e010e4,0x21e67ea2e12e00e4,0xe4b2e5b6e156e11e,0x115661e5b0e64e10,0x6b3f00e5b4e10e5b,0xe11e5b3e40e02e16,0x11e4b1e1b3f12e00,0x4b4b2e122022cb1,0xd6ebb601a5b5b0e5,0xedd2e16ebb1e04ed,0xa1e25ea03ebb1e03,0x22115ea12ea111e,0xecc1e1aa11aa1e10,0x12ea110e60e01e29,0xe4111e2111ea16ea,0xe100114e21e11e24,0xebb6ea0e45ea3e44,0xe16ebb1e01e20e16,0x1ea0e4144141e4b7,0x2e1444ea44113ea1,0x5e104b4b110e578f,0x1445e155171df14b,0x860df860df445b0e,0x4b12e4144000e411,0xe4b0e10e41e1004b,0xe4b171df11e4b112,0xdf445e11e4b0012,0xe4111bf11960df96,0x1bf12e02e13e4000,0xe2000e40e10e01e1,0xe5b1e23e04b5edd3,0xb11002e18e7b3e10,0x3e25e85e7b4e11e5,0x74e21e7b0e22e144,0x1df7b1e21e7b5ea7,0x471df23ecc8e5b37,0x1e21e5b7e21e7b22,0x471df1e7b0ea5b5b,0x6ea4e5b03ebb5e7b,0xea7b7b2e25b5b8e2,0xb1e7b571df04e7b1,0x571df7b7b5ea5e9,0xce244ee24e9b2ea0,0x7b0e0b2ea551e27b,0x371df226ea8e5b7b,0x7b7b2e07701e26e0,0x21e60e06e7b671df,0x7221e7b671df7b3e,0xb471df1e23ea6e7b,0x771dfa4e7b0ea2e5,0x3ea9e7b003e21e7b,0x2771df7b7b0ea0e2,0x9e29e7b662e24ea2,0x3ea6e7b7221e7b00,0xaa3e7b0ea5b5b2e2,0xa5e7b2e08e5b7b7b,0x7e21e12e7ba0e23e,0x5e66e7b1e13e25e1,0xbb6e24e9b2e10e7b,0x3e26e9b1e17ecc3e,0xe04e5b4e05e7b0e0,0x13e20e7b3e00e7b2,0x2e22ea0e5b4e7b0e,0x7b43e7b35f1221e1,0x24f1e5b5e10e5b3e,0x1170df170df5b7e1,0x1e1225e7ba71df1e,0xe7b0e11e24e17e7b,0xe15e22e124f5b5b9,0x7b43e7bb71df1221,0x3e18e7b3e10e5b3e,0x10e5b8e7b0e13e5b,0x6e135f5b5b4e7b3e,0xb4e1b71df1e5b100,0xe7b0e13e2ae7b117,0x2e23e1a71df5b5b9,0x60df3e2114ea3e5b,0x5d22334ea0e7b0ec,0x7b571df222ea4e5b,0x1ea771df1e7b007b,0x7b3e11e5b6ea1e7b,0x10e5b4e7b114e28e,0xe5b1006e14e7b3e,0x1e5b6ea116e7b1e1,0xe10ea0e5b8e7b3e1,0x22444e25e9b4e7b0,0xe08e27e10ebb8e9b,0x3fbe12e22e127720,0xdf10e170df200e2a,0xbe188f127e12e170,0x13377300e7d3e122,0x10e8c006e1777d1e,0xe14e21100d71df6e,0xf122e17720e11e21,0x2110e2112e21e188,0x61df4e0111e04e12,0x220e1010e05e177d,0xe61df4e0111e01e1,0x12e011010e05e177,0xea1e177a5e62eabe,0x7b3e00e4110e6112,0x21e7b5e10e04e48e,0x10e47e14e2dbdb0e,0xe1c08fe51135f21e,0xe188f2224f22e122,0xe1c41143e51ec2f1,0xe71df169f1141145,0x4e21e1c4e25b2211,0xe2a71df222e1c1e1,0x2e45b5baa5b40e11,0x1e1000e12e414400,0x1e2dbdb2e20e10e4,0x13e20e12e23320e1,0xe1b71df21e10e42e,0xe11e01e5b0e04,0xe23b0e11e5b1e1,0xe7b2e16007b05b22,0x5f4e15e7b1b5f110,0xe40e02e11e7b5e1b,0xe1b3f11e0111e5b3,0xe13e4000e41e4b1,0xe10e01e11bf10e0,0xe20e64e02e106ae2,0x71df2e8c6608e3d8,0xae20004fe16e022f,0x10e3d8e13e3d2e8c,0x1df026e1f71df20e,0x22e08e3d8e24e108,0x16e600081df0e8c2,0xf221e3d1e26604fe,0xe12e8c2e27e1f71d,0x9e3d1e21e156f023,0xe60056f0e8c224e0,0x6e3d7e28e3d114,0xe19b9b4e12e27e17,0x24e05e3d0e26e8c1,0xe23e1081df26e02e,0xdb7e156f1e3d2e02,0xe1be034fee1339e1,0xe19e0be106fe002f,0x1700334e21e3d02f,0x34e25e3d0e10e29e,0xe2009e134f117223,0xe22e74e216e20e12,0xe77e02266ce10e70,0xe077ce022661e21,0x4e200fe704fe07e7,0x41e01e9b1e07e766,0x5e4de09e74b6ea3e,0x71ea1e43e7de47e7,0x23e00e7d1ebb6e27,0x20e00e63e9b0e08e,0xe33e003fe59b9b1e,0xe56600fe02e36e07,0xea0e06e216fe006f,0x1fa1f0e601fea1f6,0x2e20e0a1fa1f8e2a,0xe03ea1f4b4b8ea1f,0x338c8c4e054b4b2,0x8c4e4b0e8c0e4b0e,0xb2e7ce20e8c3e03e,0x664e23e04e701feb,0xe78e2002ebb6e5b,0xe0b2e78e0ae72e0b,0xe4b7e000fe0b7e03,0x208fe606fe4b2e65,0x6ea2e03e24e5b0e,0xce2381df00e9b0e,0x1e9b1ec6f1ea1e5b,0xe66e23e6b0f3e6,0x26e6381df3e13e60,0x2113eae1f661e11e,0x6f5b5b3e677e2112,0x3e9b6e5b0e64e5b6,0x114ecc6e5b3e60e1,0x2e61bce6581dfae6,0x5b9e666f8e6681df,0xe6881df2e644f01e,0xea44f1e5b0e09e21,0x9b1e66e25edd1e63,0xe1ad61e14e23e61e,0x44111e0381df0e22,0xbdd4e10e62e17e7d,0xe24e61eb8f7e60ea,0xe69e1581df2e2664,0xe64c662e1981df12,0x1e6981df12e60e12,0x81df8e1681df62e1,0xe600b81df2e60e7a,0x1df0100e16e62e12,0x260e94e15e05e188,0x4e5bc81df60e15e,0x12e6be10be6d81df,0x1e81dfee1c81df7e,0xb2e0d81df207e27e,0x3e65e5be81df5b5,0xe10e62e00e66e12e,0x100bbbb7e22e7443,0xe23e5b664e5b4e,0xb2e6116e8b3e5b0e,0x1df05b02e5b664e5,0x81df0e1440ec2ff8,0xfe3f091df022006f,0xe5b0e08e78e15be3,0x2e2be15e74e11e03,0xdd4e1ce2114e23e1,6479902]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7_4:=[[w46,w2,w0,wd,w5,w3,w4],[w46,w2,w0,w1,w7,w6,w4],[w47,w2,w0,wd,w5,w3,w4],[w47,w2,w0,w1,w7,w6,w4],[w47,w2,w0,w1,w5,w3,wm],[w47,w2,wn,w0,w1,w5,w3],[wf,w2,wn,w0,wd,w5,w3],[wf,w2,wn,w0,w1,w7,w6],[wf,w2,w0,wd,w7,w6,w4],[wf,w2,w0,wd,w5,w3,wm],[wf,w2,w0,wd,w3,w6,w4],[wj,wf,w2,w0,wd,w3,w4],[w1l,wf,w2,w0,w7,w6,w4],[w2x,w2,w0,w1,w7,w6,w4],[w3a,w2,w0,w1,w7,w6,w4],[wa,wf,w0,w1,w7,w6,w4],[wq,wf,w0,w1,w7,w6,w4],[wf,w2,wg,w1,w7,w6,w4],[w19,wf,w2,w1,w7,w6,w4],[wf,w2,w0,w1,wm,w7,w6],[wf,w2,w0,w1,w7,w10,w6],[wf,w2,w0,w2m,w1,w6,w4],[wi,wa,wf,w0,w1,w6,w4],[w3a,w2,wn,w0,w1,w3,w6],[wa,wf,wn,w0,w1,w3,w6],[w6j,wf,w2,w0,w1,w3,w6],[w9n,wf,w0,w1,w5,w3,w4],[w9o,wf,w0,w1,w5,w3,w4],[w2,w0,w9p,w1,w5,w3,w4],[wf,w0,w28,w1,w5,w3,w4],[w2,w0,w3g,w1,w3,w6,w4],[w2,w0,w9p,w1,w3,w6,w4],[w3a,wa,w0,w1,w3,w4],[w3a,w2,w0,w1,w3,w10],[wf,w0,wv,w1,w3,w6,w4],[wa,wf,wg,w0,w1,w3,w4],[wf,w0,w28,w1,w3,w6,w4],[w1d,wf,w2,w0,w3,w6,w4],[wc,w2,w0,w1a,w1,w7,w6,w4],[wc,w2,w0,w5q,w1,w3,w6,w4],[w2,w0,w1a,w1,w5,w3,w2n,w4],[wj,w2,ww,w0,w1a,w1,w3,w4],[w38,w2,w0,w1a,w5,w3,w4],[w2,w0,w1a,w1,w2p,w3,w4],[w2,w0,w1a,wd,w5,w3,w4],[w2,w0,w1a,w1,w7,w6,w4],[w2,w0,w1a,w1,w2s,w3,w4],[wi,w2,w0,w1a,w1,w6,w4],[w2,w0,w1a,w1,w5,w3,0xffffd0d0ffffc0c0,w4],[w2,w0,w9q,w1a,w1,w3,w6,w4],[w2,w0,w1a,w1,0xffddff00ffccff00,w3,w4],[w2,w1a,w1,w2d,w5,w3,w4],[w6k,w2,w1a,w1,w5,w3,w4],[0xd0ddddd0c0ccccc,w2,w0,w1,w5,w3,w4],[w2,w0,w1a,w1,w2j,w3,w4],[w2,w0,w5q,w1,w5,w3,w4],[wa,w0,w1a,w1,w3,w6,w4],[wq,w0,w1a,w1,w3,w6,w4],[w2,w0,w5q,w1a,w1,w3,w6,w4],[w2,w0,w5q,w1,w3,w6,w4],[0x2222220033333300,w2,w0,w1,w3,w6,w4],[w2,w0,w1a,w1,w3,w10,w6],[wc,w2,w0,w1,w9r,w6,w4],[w2,w0,w1,0xf8f88888fcfccccc,w5,w3,w4],[w33,w2,w1,w2d,w5,w3,w4],[w2,w0,w9s,w1,w3,w6,w4],[w2h,wc,w0,w1,w3,w6,w4],[wc,w2,w0,w1,w2n,w6,w4],[wc,w2,w0,w1,w2p,w7,w4],[w2k,w2,w15,w0,w1,w5,w7,w4],[w1s,wc,w2,w0,w1,w5,w7,w4],[w1s,wc,w2,w0,w1,w5,w4],[w4o,w2,w0,wd,w5,w3,w4],[w4o,w2,w0,w1,w7,w6,w4],[wc,w2k,w2,w0,wd,w5,w3,w4],[wc,w2k,w2,w0,w1,w7,w6,w4],[w2k,w2,w0,wd,w5,w3,w4],[w1l,w2k,w2,w0,w5,w3,w4],[w2k,w2,w0,w1,w7,w6,w4],[w2k,w2,w0,w1,w5,w3,wm],[wo,w2k,w2,w0,w1,w5,w3],[w2k,w2,w0,w1,w3,w6,w4],[wc,wz,w2,w0,wd,w5,w3,w4],[wc,wz,w2,w0,w1,w7,w6,w4],[wo,wc,w2,w0,wd,w5,w3],[wo,wc,w2,w0,w1,w7,w6],[wc,w2,w0,wd,w7,w6,w4],[wc,w2,w0,wd,w5,w3,wm],[wc,w2,w0,wd,w3,w6,w4],[wj,wc,w2,w0,wd,w3,w4],[w1l,wc,w2,w0,w7,w6,w4],[w3l,w2,w0,w1,w7,w6,w4],[wc,w1e,w2,w0,w1,w7,w6,w4],[w1e,w2,w0,w1,w7,w6,w4],[wc,wa,w2,w0,w1,w7,w6,w4],[wc,wa,w0,w1,w7,w6,w4],[wq,wc,w0,w1,w7,w6,w4],[wc,w2,wg,w1,w7,w6,w4],[w19,wc,w2,w1,w7,w6,w4],[wc,w2,w0,w1,wm,w7,w6],[wc,w2,w0,w1,w7,w10,w6],[w7r,w2,w0,w1,w3,w6,w4],[wc,w3v,w0,w1,w3,w6,w4],[wc,w2,w0,w2m,w1,w6,w4],[wi,w1e,w2,w0,w1,w6,w4],[wi,wc,wa,w0,w1,w6,w4],[wc,w2,w3i,w0,w1,w3,w6],[wo,w1e,w2,w0,w1,w3,w6],[wo,wc,wa,w0,w1,w3,w6],[wc,w0,w9t,w1,w5,w3,w4],[w2,w0,w4n,w1,w5,w3,w4],[wc,w0,wv,w1,w5,w3,w4],[w2,w0,w7s,w1,w3,w6,w4],[wc,w2,w0,w4n,w1,w3,w6,w4],[wc,w1e,w2,wg,w0,w1,w3,w4],[w1e,w2,w0,w4n,w1,w3,w6,w4],[w2,w0,w4n,w1,w3,w6,w4],[w2x,w1e,w2,w0,w1,w3,w6],[wq,w1e,w0,w1,w3,w4],[w1e,w2,wg,w0,w1,w3,w4],[w1e,w2,w0,w1,w3,w10],[wc,w2,w0,wv,w1,w3,w6,w4],[w13,wc,w2,w0,w3,w6,w4],[wc,wa,w2,wg,w0,w1,w3,w4],[wc,wa,w0,wv,w1,w3,w6,w4],[wc,w0,wv,w1,w3,w6,w4],[w13,wc,wa,w0,w3,w6,w4],[wc,wa,wg,w0,w1,w3,w4],[wc,w0,w28,w1,w3,w6,w4],[w2,w0,0xdddddd55cccccc00,w1,w3,w6,w4],[w3j,wc,w0,w1,w3,w6,w4],[w1d,wc,w2,w0,w3,w6,w4],[w6b,w2,w0,w1,w5,w3,w18],[w6b,w2,w0,w1,w5,w3],[wc,w0,w1,w5,w3,w18,w7t],[w7u,wc,w0,w1,w5,w3,w18],[w2h,wi,w2,w0,w1,w6,w4],[w2,0xbbbb8a8abbbb8a8a,w0,w1,w5,w3,w4],[w30,w0,w6l,w1,w5,w3,w4],[w2,0xbbbbaa88bbbbaa88,w0,w1,w5,w3,w4],[w3o,w3w,w0,w1,w5,w3,w4],[w1s,wz,w2,w0,w1,w5,w4],[wz,w2,w15,w0,wd,w5,w4],[w1s,w1q,w2,w0,w1,w5,w4],[w7j,w1s,w2,w0,w5,w7,w4],[w1s,w2,w0,wd,w5,w4],[w1l,w1s,w2,w0,w5,w4],[w1s,w2,w0,w1,w5,wm,w4],[w1s,w2,w0,w1,w5,wm],[w24,w1s,w2,w0,w1,w5],[0x2222888822228888,w1s,w2,w0,w1,w5,w4],[w1s,w2,0xbbbbeeeebbbbeeee,w0,w1,w5,w4],[0x1111444411114444,w1s,w2,w0,w1,w5,w4],[w1s,0x8888222288882222,w2,w0,w1,w5,w4],[0x3030c0c03030c0c0,w1s,w2,w0,w5,w4],[w7j,w1s,w2,w0,w5,w4],[0x3333cccc00000000,w1s,w2,w0,w1,w5,w4],[w1s,w2,0xcccc333300000000,w0,w1,w5,w4],[w2,w0,0xeeceaa0aeeceaa0a,w1,w5,w3,w4],[w1q,wz,w2,w0,w1,w6,w4],[w48,wz,w2,w0,wd,w5,w3,w4],[w48,wz,w2,w0,w1,w7,w6,w4],[w48,w2,w0,wd,w5,w3,w4],[w48,w2,w0,w1,w7,w6,w4],[wz,w2,wn,w0,wd,w5,w3,w4],[wz,w2,wn,w0,w1,w7,w6,w4],[wz,w2,w0,wd,w6,w4],[w2,w7v,w0,wd,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 376) (nx := stop_x_6) (decHints stop_P 2390 [0x20e08e5c0e2772e2,0xe2002bf02e9b5c5c,0x3e5b2e00e61b1b2,0xc5c225c5c004e5b0,0x69e5c5e25e5c2bf5,0x63e25c5c225c5c2e,0xe63e5b2e6000e24e,0x25c5c2e62e25c5c1,0xe01e5c3bf00e5c1e,0xe00e21e5c006e5bc,0xe62e2003bf02e9b2,0xe2b0f1e03e627e00,0xdf1e2e1f3e06ebb6,0x1663e12e012e2381,0x266f2e211221100e,0x2bf221e5cc81df0e,0xe5b5c5c22cb26e5c,0x2e5c225c5c0e2112,0x1df5e21e5c391df0,0xe05c5c20e0ee5cd8,0x4e200391df09b9b2,0x5b0e720e05e5c4e7,0x5b5e72277220e01e,0x22e720e04e71e28e,0xe5b1e162e23e5c0e,0xe21e5c3e10e05e16,0xe5b4e5c6e1491df2,0xe15e5c1e10e05e10,0x5b5e14e5b2e10e68,0x4e5c1e15e64bf5b,0x661e5b7e166691df,0xf7e5b5e1581df1e2,0x4e2791df1221124b,0xe02e5b1e13e5c44,0xc1e10e06e5b5e166,0x6e5b5e1611e5b5e5,0xb2e1791df5b5b0e1,0x62e13e5c1e170e15,0x5b3e16e5b6e13e26,0xe81df0e244f2e26e,0xc3bf220e31e06e5c,0x1e25c5c2e00e21e5,0x2e5c0e0391df1e5c,0x6e5c5e1881df11e0,0xb2e1691df1e5b1e0,0x1663e5c0e10e00e5,0x10e7d3e13e6ae73e,0xe62e27e74e24e72e,0xe69e12e64e13e21,0xe1891df1012e03e2,0x18e24c0e02e27e47,0x1660e1447e1891df,0x446e10e05e10e60e,0xb4e04e20e65e04e2,0xe1773e25e11e03e9,0x7ea2e65e21e66ea6,0x9e1491df222e04e2,0x2ae11ea1e01e11e0,0xb6e67c2fc2f1e12e,0x12e63e50e14e62e5,0xe64bf3e602fe5de6,0x3f5e014fe6891df1,0x1fe0691df03fe0b,0x3ea0022e13ea25e1,0xae19e2012e211446,0x1df23e10e43e12e2,0xe11e00e15e21e179,0x1df5e7ce1004e5b3,0x1e71e1091df5e109,0x114b2e10e20ea100,0xe0120e00ebb04b4b,0xe06e18ebb7e01e1c,0xea1e9b2ee6f8ebb7,0x11e25e12e0114e27,0x1e1be0112211225e,0x7e16e04e214e27e0,0x18ebb20020e00ebb,0x1e9b4e05ebb7e06e,0xe08ea11aebb02fe0,0xe002febb7e01e1b,0x27e10e07e4b17e4b,77765028322603310,0xb5e11e05e10112e,0x1df121e12112110b,0x4b1e10e2330be199,0x8e12e20e14e2114b,0x3e100e13e0119b9b,0xecb7e11e4b1e15e0,0xecb0e14e60e10e05,0x9e1bbbb0e1bebb1,0xe14ebb1e64ebb0e,0x2e1de78e14e4b4e0,0xe71e1002e12e40e7,0xe7110e05e77e13,0xd1ecbbe17e74e12e,0xdf2ecbbbbb2e63ed,0xbba91df2200bba91,0xbbbbb91df26600,0xcb8ebb1e13eddce1,81713526287163470,0xe0cbcba0e02ecb2e,0xf60e25ecb22cbcb1,0xc91df622002c91d,0xbbb228c8c0ec80df,0xcbaa1ecb0e28ecbb,0xdfcbcb22bbbb22cb,0xe05ecb9e01ecbd91,0xd80df1e01e2a2e60,0xb001ecb0228c8c0e,0xcb00aa1ecb0e21ec,0xcbcb22cbcb0022cb,0xecb76f02ecbd91df,0xa003e03f5ecb9e01,0x76fcbcb22cbcb3e0,0xecbae07e23e4b4e0,0x4b0e62e4b1ecb001,0xcbcb1e066cb0e01e,0xdf22a0ecb0e080df,0x28d00f91df22af91,0xe18e20e1007ebb7e,0xe1221104e10e2001,0xfcbc91df6ecb1222,0xcbcbaa221ecbd91d,0xe8bf20ecbf91df,0xa1df02ecb22cbcb0,0xeecb8c220e01ecb0,0xbcb221e0cbcba0e0,0x6ecb1224e00a1dfc,0xe00ecb0e7a0e04e7,0xf480df3e701e7cb1,0x5e78c220ce7480d,0x13ecb0e02e677a0e,0x13e00e10e05ecb3e,72599343514700606,0x15ecb1e13e00e10e,0x41a1df660115b001,0xe10e5b001ecbce10,0x1101e15b2a1df105,0xcb4b3ecb1e13a1df,0x22cb2e14a1df02e,0x25ecb7e145a1df22,0xf1101e1200cb0e12,0xe13ecb41ecb1e123,0x105ecb4e1001e106,0x15ecb1e11e02a1df,0xa1df11a1df6ecb7e,0x23f15a1df115b5b3,0x13ecb1e173e15b11,0x211225ecb7e1003e,0xecb1220e05ecb0e1,0x1ecb76fcb0221e06,0xecb0022cbcb3e0aa,0x7e12ecb0e00a1df1,0x4a1df10111e06ecb,0x3ecb1e100e11e011,0xb1e11ecb9e100fe6,0xecb6ea0ecb2e01ec,0x1e00e10e09e73e12,0x2e05e18e719e74e1,0xe714e605e14e05e1,0x5e11e070e1009e13,78709497924555488,0xe02e18a1df1010e,0xe62e0110e0441e1,0xe10e03e17a1df1e1,0x1ae20e1443e10e00,0x2e1443e12e48a1df,0x10e25e16ea6e4b44,0x4c4c3ea0e11e4b1e,0xaea2e43e10e422e1,0x95e11e07e10e04e2,0xe16003e14b4b60e,0x1a1df2e0b1f81df0,0xaa1df9a1df1e1211,0x11e27e1ba1df6010,0x4c4caa1e1002e24e,0xbca1df4e19b9b1e1,0x2e5b0e012e4b64e5,0x440ec2fda1df05b0,0xe014b9a1df106fe0,0x1ce05e62a1df5e6b,0x30e1aa1df110102e,0xf81df2e101da1df3,0xcb5e10e4b11004e1,0xdf680df1e13a1df,93372855055453032,0xa1df03fe01bf02fe,0x441e14b4b01fe04,0xe05e71228e460022,0x2e71e466cb2e0440,0x14b4b5a1df0e7d00,0xfa1df22ea1df141e,0xa5e11e56e1aa6010,0x1228e4112214ea00,0x1e4044ea1df445e7,0xe10e71e47786f7cb,0xa1df110100e2332b,0x10e42e12286f1e1f,0x5e1221e123fcb3e,0xe01002e1aa3e11e,0x14b4b5e10330de16,0xe41e1440e12e45e,0xdf2e1091df5e7ae1,0xdd1e03f3e74e1091,0xe04b4e27d0df224e,0x4b1e21e9b221eeb4,0xb1eebde4ba9f09fe,0xe080df5eeb1e21e9,0xe20e43e01b06edd3,0x4b3edd1e2000e45,0x72e122de7de2443e,0x24e14e2be7bebb5e,0xe7be2ce76e24e71e,0x21e9b06604e3ce25,0x20e30e21e35ebb3e,0xd1330e9b2e05e3ce,0xdf02e33e25e8c8d8,0xe3111e35e22e11b1,0xbb112e9b5ebb1ea1,0x2ee32e18e75ecc3e,0xfe16e07ea0efe15e,0x31b1df1e35e20005,0xf1e04e32e21ea2e,0xe35e202fe19e39ec,0xbabab006e20cfe11,0xe03303fe20661e9,0x22e010e8cab0e8c1,0x2fe23e02112e05e,0xa0e12e9b0eab20e1,0x35e2de30e12b1dfa,0xbb1120e32e21ea1e,0xe15e2de10e38e1bb,0xedd6ea8e12e010f,0xcabab000e16e26ea,0x2e3ce79ebb8e01e8,0x30e20e0b0e23e322,0xdf22663b1df2262e,0x8ecbbbbb222e03b1,0xfcbcb1e2cbcba0e0,0xe09ecb1226e04b1d,0x2cbcb1e0cbcb00a0,0x705ecb4b1dfcbcb2,0xaa05b1df0ea007,0x1f220e35b1df60ea,0xb1df2bf28e322725,0x7f224b1df3b1df26,0x1df28e322471df2b,0x5b1df7e3f91df27b,0xc5c3e2be328b1df2,33790896131621]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7_5:=[[w2,w7v,w0,w1,w7,w6,w4],[w1q,w2,w0,w1,wm,w6],[w2,w0,w2y,wd,w5,w3,w4],[w2,w0,w2y,w1,w7,w6,w4],[w4w,w2,w0,wd,w5,w3,w4],[w4w,w2,w0,w1,w7,w6,w4],[w2,wn,w0,wd,w7,w6,w4],[w2,wn,w0,wd,w5,w3,wm],[w2,wn,w0,wd,w3,w6,w4],[wj,w2,wn,w0,wd,w3,w4],[w2,wn,w0,w1,wm,w7,w6],[w2,w4x,w0,wd,w5,w3,w4],[w4b,w2,w0,wd,w5,w3,w4],[wo,w2,w0,wd,w7,w6,w4],[wo,w2,w0,wd,w5,w3,wm],[wo,w2,w0,wd,w3,w6,w4],[wj,wo,w2,w0,wd,w3,w4],[wo,w2,w0,w1,wm,w7,w6],[w2,w0,wd,wm,w6,w4],[w2,w0,wd,wm,w6],[w2,w0,wd,w5,w3,w3s,w4],[w3r,w2,w0,wd,w5,w3,w4],[w46,w2,w0,wd,w5,w3,wm],[w2,w0,wd,w5,w3,wm,w3s],[w3r,w2,w0,wd,w5,w3,wm],[w4o,w2,w0,wd,w5,w3,wm],[w2,w0,wd,w5,w3,wm,w18],[w2,w0,wv,w1,w7,w6,w4],[wq,wa,w2,w0,w1,w7,w4],[w1r,wa,w2,w0,w1,w7,w6,w4],[w1r,w2,w0,w1,w7,w6,w4],[wq,wa,w0,w1,w7,w4],[wa,w2,wg,w0,w1,w7,w4],[wa,w2,wg,w1,w7,w4],[wa,w0,wv,w1,w7,w6,w4],[w1g,wa,w0,w1,w7,w6,w4],[w2x,wa,w0,w1,w7,w6,w4],[w1r,wa,w0,w1,w7,w6,w4],[wa,wg,w0,w1,w7,w4],[wa,wg,w1,w7,w4],[w2,w0,w28,w1,w7,w6,w4],[w2,w4a,w0,w1,w7,w6,w4],[wq,w0,w28,w1,w7,w6,w4],[w49,wq,w0,w1,w7,w6,w4],[w3l,wq,w0,w1,w7,w6,w4],[wq,w4a,w0,w1,w7,w6,w4],[w2,w0,w26,w1,w7,w6,w4],[w3j,w2,w0,w1,w7,w6,w4],[w19,w2,wg,w1,w7,w4],[w2,wg,w26,w1,w7,w6,w4],[w3j,w2,wg,w1,w7,w6,w4],[w1g,w19,w2,w1,w7,w6,w4],[w49,w19,w2,w1,w7,w6,w4],[w2,w0,w1,w7,w3s,w6,w4],[w3r,w2,w0,w1,w7,w6,w4],[w46,w2,w0,w1,wm,w7,w6],[w2,w0,w1,wm,w7,w3s,w6],[w3r,w2,w0,w1,wm,w7,w6],[w4o,w2,w0,w1,wm,w7,w6],[w2,w0,w1,wm,w18,w7,w6],[w2x,w2,w0,w1,w7,w10,w6],[w3l,w2,w0,w1,w7,w10,w6],[w2,w0,w1,w5,w3,w18,w3s],[0xaaaa00eeaaaa00ee,w2,w0,w1,w3,w4],[w2,0xbb3baa0abb3baa0a,w0,w1,w5,w3,w4],[w99,w2,w0,w2m,w1,w6,w4],[0x4444550044445500,w2,w0,w2m,w1,w6,w4],[w19,w2,w0,w2m,w1,w4],[w4l,w2,w0,w2m,w6,w4],[wi,w2,w0,wv,w1,w6,w4],[wi,w13,wa,w2,w0,w6,w4],[wi,w13,w2,w0,w6,w4],[wi,wq,wa,w0,w1,w4],[wi,wa,w2,wg,w0,w1,w4],[wi,wa,w0,wv,w1,w6,w4],[w1g,wi,wa,w0,w1,w6,w4],[wi,w13,wa,w0,w6,w4],[wi,w2x,wa,w0,w1,w6,w4],[wi,w1r,wa,w0,w1,w6,w4],[wi,wa,wg,w0,w1,w4],[wi,w2,w0,w28,w1,w6,w4],[wi,wq,w0,w28,w1,w6,w4],[w3j,wi,w2,w0,w1,w6,w4],[w1d,wi,w2,w0,w6,w4],[w4b,w0,w2y,w1,w5,w3],[wa,w0,w2y,w1,w3,w6,w4],[w2,w0,0xeeeeee00aaaaaa00,w1,w3,w6,w4],[w2,w0,w2y,w1,w5,w3,w18],[w2,w0,w9u,w1,w3,w6,w4],[w13,w2,wn,w0,w3,w6,w4],[wa,w0,w9u,w1,w3,w6,w4],[w13,wa,wn,w0,w3,w6,w4],[w2x,wa,wn,w0,w1,w3,w6],[w6j,w2,w0,w1,w3,w10],[w2,w0,0xcccceeeeaaaaaaaa,w1,w5,w3],[wa,w2,w3i,w0,w1,w3,w4],[wa,w3i,w0,w1,w3,w4],[w2,w3i,w0,w1,w3,w10],[wo,w13,w2,w0,w3,w6,w4],[0x1111113300000000,wa,w0,w1,w3,w6,w4],[wo,w13,wa,w0,w3,w6,w4],[wo,w1r,wa,w0,w1,w3,w6],[w9v,w0,w1,w9w,w5,w3,w4],[w2,w0,w1,w2d,0xfefeeeee00000000,w5,w3],[w9x,w9y,w0,w1,w5,w3,w4],[w2,w0,0xeeeecece00000000,w7w,w1,w5,w3],[4008627918,w2,w0,w7w,w1,w5,w3],[w2,w0,w1u,wv,w1,w5,w3],[w4m,w2,w0,wv,w1,w5,w3],[w1r,w0,wv,w1,w5,w3,w4],[wa,w0,w1u,wv,w1,w5,w3],[wa,w0,w1u,w1,w5,w3],[w4m,wa,w0,wv,w1,w5,w3],[w2,w0,w55,w28,w5,w3,w4],[w4a,w0,w28,w1,w5,w3,w4],[wq,w0,w55,w28,w5,w3,w4],[wq,w7x,w0,w1,w5,w3],[w19,w2,w0,w45,w1,w5,w3],[w13,w2,w0,wv,w3,w6,w4],[w1r,w2,w0,wv,w1,w3,w6,w4],[wq,wa,w0,wv,w1,w3,w4],[wa,w2,wg,wv,w1,w3,w4],[wa,w2,w0,w1u,w1,w3,w6],[w2,wg,w0,wv,w1,w3,w4],[w2,w0,w1u,wv,w1,w3,w6],[w2,w0,w1u,w1,w3,w6],[w4m,w2,w0,wv,w1,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 376) (nx := stop_x_6) (decHints stop_P 2196 [0xe5b4e60e1b2e04e2,0x3e5c1e25c5c0e06,0x1df1e0402fe05d2e,0xfe31e06e39e057,0x1ecc1ebb6ea2ebb,79553932749901630,8463948136573470,0x7ebb11aa113eae1f,0xea6e5b7e16ea6e5b,0x5b1df1aa9e5b2e14,0x70ea0f0e1220ea0f,0xdfaa4e11e8c4e10e,0x8ea0f774e01e19b1,78778475329113804,0x9e14e71ea0f3e70e,0x8e8c0e1d6fd6f1e7,0xb6e15e05ea6e73e0,0xdf1ea0f2e02e11e1,0xe9b6ebb2e25e19b1,0xe07e5b6604e26e02,0xe9d4e201e12e28d1,0x2110e2115e9d1e70,0x21e1ab1dfaa7e10e,0x3fd6fd6f008e9d4e,0xab1df0cccc2e23e3,0x11e05e9d4e74e200,0x9d4e2be75e10e20e,0xe9d4e2773e00e75e,0x1ea0e02e22e15ea5,0x30aa6e1ab1df1e9d,0xe30bb1df002bf01e,0xa1df2e8bf391df03,0xf03e3771e8bf1e30,0xe3ab1df2e8bf9b1d,0x6f771df16fc4f11f,0xdfdb1dfcb1df1e35,0x9b1df7e3fb1dfeb1,0x2fe3d6f8bf0c1df,0x20e0ded1f7ebb3e0,0x31e06e5babab204e,0x200bb1df09b9b2e0,0xcd81df22d6fd6f2e,0x9b2e05c5c20e09e5,0x1f3ea5e0cb1df09b,0x2009ed1fdb1df3ed,0xb3e05e5babab204e,0x8c222e0eb1df09b9,0x21e0cbcba0e09ecb,0x6e21e0fb1dfcbcb2,0xc1df3ea1f3ea0e0,0xe3b2e13e2777ea1f,0xe112f12e26e14ea1,0x51e3b2e11c1dfaa1,0x3e04e38e24e13e3b,0x1df22022cb3e11e2,0xe10e05ecbce142c,0x1222e15ecb1e13e0,0x31eb2f2e21e07e31,0x30e10e02e306602e,0x235f4e212f10e2de,0x71df2226f225e14e,0x2e1fc25e12e24e1b,0xf3c1df1e11e21e12,0x22e32eb2f135f283,0xdf4c1df112c1df11,0xf2de3116c1df25c1,0xf23f5a1df1e1791d,0x2de31e13fc332eb2,0x25e1c3f11e21e18e,0x8c1df122e114f12e,0x13e23e3b51e3b2e1,0x2e124f5b5b4e7b0e,0x7b9c1df1221e15e2,0x1ac1df2e23e7b43e,0xe124bf5b5b4e5c6e,0xe296f11e2111e5b1,0x225ecb7e13e5c444,0xdf1101e1200cb0e1,0x13ecb41ecb1e1cc1,0x9c1df1c3f3e114f1,0x3be1fc3ce12e34e1,0xc1dfdc1df1ce36e1,0xf1196f2e32eb2f19,0xe13fc332eb2fcc1d,0x7b3ea2e7b7e2de31,0x3e7b3ea5e7b1e13e,0x6e5b5e1660e0be1,0x15e5b115e5c1e10e,0x5e7b1e13e7b0e00e,0xe3b2e10e05e7b1e1,0xec1df002e128f101,0x1e11e0223b3b10e0,0x1df101ecb7e15e3b,0x1e10e01e1011002a,0x660e02e5b1e15ecb,0xe5c1e10e06e5b5e1,0xe08e103b3b1e0115,0x1e112f101e3b5e10,0xe25e3b2e1fc1df00,0x7b1e13e22e1ae7b5,0xe12e209fe135f18e,0xb0e15b11ce32e138,0xe15c1df14c1df3b3,0xf1e3b5e13b0e15b2,0x1d1df2e183f10d1d,0xe5b3e3b2e12d1df1,0x5b7e135f3e5b2e10,0xb4e16c1df1e5b15b,0xe7b0e13e23e7b117,0x2e23e1a71df5b5b4,0x2e2114ea2e5b35f1,0xdfaa2e146f124e3b,0x5ea1e3b0e14e23d1,0xa3e0d1fd1f00aa11,0xfed1f1ead1fd1f1e,0x3e20e04e261e002,0x2e5b01e231e03e5b,0xbb1df20225b5b0e0,0x1df225d5d2e25e5b,0xe21e5c3bf24e0e8,0xdf1e5c1e25c5c2e0,0xaa1e02e5c0e0cb1,0x1ed1f5ead1fd1f2e,0x4ed1f0ea4e0db1df,0xe22e04e24ed1f00,0xb0e00ea4e5b0e033,0xb1df205b5b1e25b5,0xe01220e01e5b1eae,0xb3e0aa1ecb76fcb4,0xfb1df1ecb0022cbc,0xa0ea1f8e22ecb0e0,0x3ea0c1df5ea1f05e,0x3ea1f0e0a1fa1f1,0x4e5c6e14d1df11e,0xe5b2e1691df10e,0x1ecb9e13e5c0e10e,0xe11e0114a1df10e0,0xe04e2663ecb1e100,0xe006fe701b1b7ea4,0xe8c0e7dee0ae218f,0x8c1e71e00e70e14,0x7e8c0e78c8c5d1df,0x4e8c0e01e76d1df7,0x2e090f8c8c0e70e1,0xe10e75e8c2e70e8c,0x7e18c7725e13efc8,0xe75e17d1dfde10e7,0x8c8cd71dfacf101f,0x1df3e301fe76d1df,0x1e20e16e201fe77d,0xaa1e10024e1227e1,0xe72e27efc8e24e10,0x1e78d1df70112e22,0x72e206fe7339e722,0x12e07e733be005fe,0xe08d1df1e02e25e0,0xfe17e20104e34e2d,0x221e14e20e16e205,0x22e125f123e15bf1,0x20e17e24e1ad1df0,0x2112e21e188f1277,0xe7337e74e122110e,0x78d1df71e28e7115,0xe12e74e2be7a6f3e,0x21e12e2000e60e76,0x9e13e712e0112e,0xe790df5e11e070e1,0x5bf2e125f6e14e33,0x116e20dfe1a6f5e1,0xce17721e108e12e0,0x220e101e12e010e0,0xce177cd1df1e11e0,0x8fe76e12e28e18e2,0xdfe40afe13e7110,0xde10e0442e10cfe0,0xbe14e44c001e11e0,0x5e46e07744ce14e0,0x2ea0e41e01e262e1,0x12e48e12e00e44e0,0xe0ae40e13e49e0ae,0x3e75e14e70e30e11,0x330ae12e40442e1,0xae40e14e44c441e1,0x7e14e70e30e10e40,0x91df18e24c1e43e7,0xfe1448e12e21e48,0xefe404fe10cfe00,0xe46e21e00e40cfe0,0x8a1df00114e0ae10,0xd1df9e1daf5e11e2,0xd9e1ed1df1e12e2d,0x7e102fe011fe10e9,0xe16e76e404fe1de0,0xe16e02e22e73e24,0x42e10e44c00daf10,0xdd1df117e76e410e,0xe20e12e75e2112e4,0x1443e12e4ed1df1a,0xbbbeafd1df22442e,0xe00e9b2eb0f2e07e,0xafd1df223e01e9b3,0x3e04e40ec6fae03e,0x3e61e9b6e61e41ea,0xe9b5e464ea4e42e2,0x23e12e2441ea3e20,0x43e20e11e4b1e10e,0x144140e12e43e10e,0xe15e20e12e21440e,0x12fe43e21e4c5e40,0x4c4c04fe41e24c4c,0x4b1e1ae20e40e144,0x4e1c1ea7de21e11e,0xe5b62e03e10e07ea,0x7b3e0b5b6ebb0e02,0xb01fe10e5b6604e,0xc1ea4e200fe00bfe,0x3b1e24e12ee3f5e4,0x98f3b1e21e53e25e,0x3b24e3b2e2ea1df2,0x221e1df021e3beaf,0x14b4b113b3b0e477,0xb5b0e1600220441e,0xe21edb1e12e1df15,0x2e21edb3e298f3b8,0xdb1e20edb0662200,0xedb2e212db1e20e,0xdb5b5bfa1df112e2,0xe06e21e327d3e1df,0xe02e23e01e1df445,0xe1444c4c1e20044a,0xe50e11c25e11e21,0xe22e4c19e2111e2,0x3e4c0e10e4c2e24c,0x4cee0441e4c002e2,0xe4c0e01c1df7e02e,0xe101ea447e4c6e05,0x2e24e11e25e11e23,41770148198]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7_6:=[[w3k,w13,w2,w0,w3,w6,w4],[w3k,wq,wa,w0,w1,w3,w4],[w3k,wa,w2,wg,w1,w3,w4],[w13,w1r,w2,w0,w3,w6,w4],[w13,wq,wa,w0,w3,w4],[w13,wa,w2,wg,w0,w3,w4],[w3t,wa,w2,w0,w1,w3,w4],[w1r,wa,w2,wg,w0,w1,w3,w4],[w2,w0,w9z,w1,w3,w6,w4],[wq,wa,w0,w28,w1,w3,w4],[wq,w3t,wa,w0,w1,w3,w4],[w3t,wa,w0,w1,w3,w4],[wa,w2,wg,w0,wb,w1,w3,w4],[wa,w2,wg,w0,w26,w1,w3,w4],[wa,wg,w0,w26,w1,w3,w4],[w3j,wa,wg,w0,w1,w3,w4],[w1d,wa,w2,wg,w0,w3,w4],[wa,w2,wg,w0,w1,w3e,w4],[w9d,wa,w0,w1,w3,w6],[w13,wa,w0,wv,w3,w6,w4],[w2x,w0,wv,w1,w3,w6,w4],[w1r,wa,w0,wv,w1,w3,w6,w4],[w1r,w0,wv,w1,w3,w6,w4],[wa,wg,w0,wv,w1,w3,w4],[wa,wg,wv,w1,w3,w4],[wa,w0,wb,wv,w1,w3,w4],[wa,w0,w1u,wv,w1,w3,w6,w4],[wa,w0,w1u,wv,w1,w3,w6],[wa,w0,w1u,w1,w3,w6,w4],[wa,w0,w1u,w1,w3,w6],[w4m,wa,w0,wv,w1,w3,w6],[wa,w0,0xddddddff00000000,w1,w3,w6,w4],[w1g,w1r,w0,w1,w3,w6,w4],[w1g,wa,wg,w0,w1,w3,w4],[w3k,w13,wa,w0,w3,w6,w4],[w3k,wa,wg,w1,w3,w4],[w13,w1r,wa,w0,w3,w6,w4],[w13,wa,wg,w0,w3,w4],[wa,w0,w3g,w1,w3,w6,w4],[w2x,wa,wg,w0,w1,w3,w4],[wa,w0,w9z,w1,w3,w6,w4],[w1r,wa,wg,w0,w1,w3,w4],[wa,wg,w0,wb,w1,w3,w4],[w1d,wa,wg,w0,w3,w4],[wa,wg,w0,w1,w3e,w4],[w2,w0,w55,w28,w3,w6,w4],[w7x,w2,w0,w1,w3,w6],[w3l,w0,w28,w1,w3,w6,w4],[w4a,w0,w28,w1,w3,w6,w4],[wq,w0,w55,w28,w3,w6,w4],[wq,w0,w45,w1,w3,w6],[wq,w7x,w0,w1,w3,w6],[wq,w0,w7s,w1,w3,w6,w4],[w3j,w2,w0,w26,w1,w3,w6,w4],[w1d,w2,w0,w26,w3,w6,w4],[w2,w0,w26,w1,w3e,w6,w4],[w2,wg,w0,wb,w26,w1,w3,w4],[w2,wg,w0,w2f,w26,w1,w3,w6],[w2,wg,w0,w2f,w1,w3,w6],[w2,w0,w2f,w1,w3,w6],[w3j,w1d,w2,w0,w3,w6,w4],[w19,w2,w0,w45,w1,w3,w6],[0x7777775500000000,w2,w0,w1,w3,w6],[w2,w0,w3g,w1,w3,w10,w6],[w2,w0,w7s,w1,w3,w10,w6],[w7l,w0,w1,w5,w3,w7t,w4],[0xff00ee00ee00ee,w2,w0,w1,w3,w18,w4],[w2,w0,0xf0f0d0d0d0d0d0d0,w5,w3,w18,w4],[w7u,wa0,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 376) (nx := stop_x_6) (decHints stop_P 1372 [0x222e3d0e52e22e3d,0xd2e1550e20e47e17,0x11e20edb220e11e3,0x5b5b3e100220e33e,0xe31e18e20e53e211,0x4e12e24e11e23e10,0x440e05e71220ce7,0x4e6b0e71e477cb2e,0x4e1df5b2234f0ce3,0xe32e598f221e03e3,0x6608d1df2e31e41,0xf22e35e1df3e6b2e,0x27e1df7e2eaf6e1d,0x3e386f116e234f12,0x1e10e02e5b2330e2,0xd003e15e06e1ce5b,0xe02ea4e12c1df0e7,0x10e20e5b10e95e15,0xe12e5bae033ee20e,0xe60e34e12e5bbe00,0xcae131104e5b0e05,0xdf5e12e1df7e10ee,0xdb0220bfe12e24e1,0xdf01e12016e1df11,0xf313c1df1227d8e1,0xae1df01121019e1d,7848173542174731,0xe120e17e1df1e1db,0x1df3b6e1ce1df3b0,0xf1de1df23323e15c,0x2e26e12e22e1ee1d,0x21e10e42e13e20e1,0xdf2e13e30e16c1df,0xe13e1df11faf18e1,0x1e36e1ae1df0e8c0,0xe7d10e31e10e34e1,0xd0e31e12e7df1f11,0x7e11e7dce1df11e7,0x4e1220e3446e11e3,0xe14e50ffe13310e3,0x3b4e23e3b114408f,0xdf3b2e2fe1df298f,0xe3bf31df3b4e20f1,0xb0e477221f1df422,0x2e11e211214e23b3,0x4b4b1144112e2002,0xf1df22fe1df141e1,0x1e55e14b4b110102,0xf1df11003f1df5e1,0xe10e21122440e14,0xe11c21e1221e10e2,0xe2c3f23e10e20e50,0x5f1df12e25e15bf0,0x1df2edb1e12db3e1,0xf1df2f1df112e20f,0xf1df2edb7f1df1c6,0xe15bf219f1df3b18,0xf1df20e3b223edb1,0xb22cf1df11bf1dfa,0xe21e12e23b1124ed,0xedb2e21edb3f1df0,0x1dfef1df22df1df1,0x622a8f02e21edbff,0xdf4f1df2110102df,0x20e12e200e106af1,0x22bf1df4c2e24c0e,0xca8f4c2e23e4c0e1,0xe0ce11e4006e42e4,0x2e20e11e06e40e12,0x1e21f1df0e4c2e4,0x228c1df22e10121e,0x5e4c5f1df1ad1df,0x14c4c0e144be4c2e,0xcf1df11e2114e23e,0xb2e1102df12e23e1,0xe12e0ce1004e49b9,0x4144110e40e12e40,0xe10e43e1440e12e,0x322e1db22dbdb0e2,0x110e211221e12e23,0xc1df21e10e43e122,0x1722334e21e3d119,0xe20e43e12e3d34f1,0x13e3d202df2e1550,0x2df01fe133ce1db1,0x1228e40dfe12e220,0x1e4044fe1df445e7,0xe10e71e4776bf7cb,0xdf7bf1ee3402df31,0x20f1df2234f12f31,0xe36bf112e2202df2,0x1e1a6f4e32e1a6f8,0xac1df2e2116e21e7,0xf12e27e1602df1e1,0x41e14c4c22e1981d,0x22e1981df11e2114,0x12e23326e1602df2,0x10e42e12116e2010,0x10e06e21e196f23e,0x446e1991df12e27e,0xdf110100e2332de1,0xe45e126bf1e12f1,0x1221e1cc1dfcb3e1,0xe17bf3e1db1e120e,0xb11702df112edb22,0xb2e125f011802df3,0x4e1dc1df3b1e12ed,0xa02df233233902df,0xfee11e36e1b02df1,0x30e18f1df2e1702d,0xe12e37e12e37e11e,0x1df1e17d7d802df9,0x1eb2f9e12e35e19f,0xde1790df790df1e3,0xe7b7e22e3be12e3,0x7b2ea5e7b2e1c3ea,0x40afe12e00efe10e,0x2df3e11e0101e14,0xe10e060e01003e1c,0xe1004e5b3e11e05,0xb005bc02df3e5b10,0x605e7b2e1ccd1df7,0xf7e04c00fe02e5b6,0xe66e05e4c0e0ec1d,0xb18fe13e0be10b8,0xe11e07e10114e00b,0x8e1425b23e10b0b5,0x2df1e3bae1ae1df,0xdf1e02df1e1faf1d,0xb3b1e11e3b2e1f02,0x1e3bde1ce1df10b3,0x90b0b2e1f1ff1f0b,0x2df021e13e3b2e1,0x1012df10d1df00bd,0xbe02df04de1df0e,0x4011012df11d1df0,0x62e1ee1df1be1df0,0x911f02df112e4c06,0x12d1df7c2e10010e,0x2e4cee0b8fb8f5e,0xe05e4c0e0fc1df7e,0xbbe15e7b7e148e66,0xe2001e11ea4e21e7,0x9b5e13d1df25e140,0x406fe16e50efe19b,0x14d1df0100e15e04,0x13e010e94e15e09e,0x60e91e15e07e100e,0xe73e03e4112df1e2,0x7e40e61e07e6de03,0xf220e700fea1f5ea,132780333]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7:=((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6)))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6)))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 927 = stop_d_7.length := by decide +kernel
set_option maxRecDepth 16384 in
def stop_d_8_0:=[[w8,ws,w0,w1,w5,w3,w4],[w8,ws,w0,w1,w5,w3],[w8,wh,w0,w16,w1,w5,w3,w4],[w11,w8,wh,w0,w1,w5,w3,w4],[w8,wh,w0,w1,w3,w6,w4],[w8,w2,w0,w1,w5,w3,w7,w4],[w8,w2,w0,w1,w3,w6,w4],[wl,wh,w2,w1,w3,w6,w4],[wl,w2,w0,w1,w3,w6,w4],[w78,ws,w2,w0,w1,w5,w3],[w2,w0,w1,w5,w3,w1w,w3m],[ws,w2,w0,w1,w5,w3,w1w,w4],[ws,w2,w0,w1,w5,w3,w1w],[wh,w2,w0,w16,w1,w5,w1w,w4],[w11,wh,w2,w0,w1,w5,w1w,w4],[wh,w2,w0,w1,w3,w1w,w6,w4],[wh,w2,w0,w1,w1w,w6,w4],[w2,w0,w9,w1,w5,w3,w1w,w4],[wc,w2,w0,w1,w5,w3,w1w,w4],[wo,w2,w0,w1,w5,w3,w1w,w4],[w2,w0,w1,w1w,w6,w4],[w2,w0,w1,w5,w3,0xffff777700000000],[wh,w2,w0,w1,w9a,w3,w4],[w5r,ws,w2,w0,w1,w5,w3],[w11,w5r,wh,w2,w0,w1,w5,w4],[w5r,wh,w2,w0,w1,w6,w4],[ws,w2,w0,w1,w5,w3],[wa1,w2,w0,w1,w3,w6,w4],[wh,w2,w0,w16,w1,w5,w3,w3m],[w11,wh,w2,w0,w1,w5,w3,w3m],[wh,w2,w0,w1,w3,w6,w3m],[ws,wh,w2,w0,w16,w1,w5,w3],[w11,ws,wh,w2,w0,w1,w5,w3],[ws,wh,w2,w0,w1,w3,w6],[ws,w0,w9,w1,w5,w3,w4],[ws,w2,w0,w1,w5,w3,w7,w4],[ws,w2,w0,w1,w3,w6,w4],[ws,w2,w0,w1,w5,w3,0xffff7777ffff0000],[ws,0x88880000ffff0000,w2,w0,w1,w5,w3],[ws,w2,w0,w9,w1,w5,w3],[ws,w0,w9,w1,w5,w3],[w1j,ws,w2,w0,w1,w5,w3],[ws,w2,w0,w1,w5,w3,w2a],[w1y,ws,w2,w0,w1,w5,w3],[wr,ws,w2,w0,w1,w5,w3],[ws,w2,w0,w1,w5,w12,w3],[ws,w2,w0,w1,w5,w3,w7],[wi,ws,w2,w0,w1,w5,w3],[w14,ws,w2,w0,w1,w5,w3],[ws,w2,w0,w16,w1,w5,w3],[w11,ws,w2,w0,w1,w5,w3],[ws,w2,w0,w1,w5,w3,w6],[ws,w2,w0,w1,w3,w6],[wj,ws,w2,w0,w1,w3],[w1p,ws,w2,w0,w1,w5,w3],[wp,w2,w0,w1,w5,w3,w4],[wh,w2,w9,w1,w5,w3,w7,w4],[w1b,wh,w2,w0,w1,w3,w4],[w2r,wh,w2,w0,w1,w5,w3,w4],[wh,w2,w0,we,w1,w5,w3],[wh,w2,w0,w9,w1,w3,w6,w4],[wp,w2,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1546 [0x26fe104fe43e15e4,0x1be52b3e541e1ae4,0xf1e10e2b7e14149e,0xe532f14482f172,0xe17ebb72f0ee22e,0xe08e4cebb1e2ae4,0xe5b2ebb82f08ebb,0xefe17e53e15530e5,0x26e10e40dfe132f0,0x7b3e3c9e7b0e2c3e,0x1e241e23ea0e3c3e,0xb2e64fbc7b7b5ea8,0xb0ea446e7b91f7b7,0xe3c3356e1c02e504,0xae513e55ead5e1c5,0xe3c91f22e13ead1c,0x1c1e00e4ae1c5e10,0x11fe504fe030e12e,0x33ae12e08e101fe0,0xe02e1003fe11b2e0,0xee46e10e0b16fe12,0x71f1171f71f01fe1,0x5fe1be40cfe171f,0xefe5441e171f71f,0xf6692f61e108fe2b,0xf114e675b6672213,0xee10df01fe542fd2,0x61e1330e08e12e0b,0x18e01e13ee10df2e,0x5e03e13e0ae404fe,0x10011001001008e1,0x4fe2b04fe52e2b0e,0x2253f00a2f2eb6f0,0xf110e071f5b0071f,0x1ecec3e2ce575f84,0xe192f111e06eec0e,0xec4e40e1aebba2f0,0xf1e17e41ebb1e43e,0x1e04eecc10dfc10d,0x18ebb53f0e113f11,0xd2f4e12eac7e12e2,0xe401fe1ae284f0e1,0xe1acac8e12e5ae10,0x56e15575f2e142fa,0xe01e59e221fe16e,0xc001e3b0e59e05e2,0x2e03e3bac222e3ba,0x3b4e0e10df0e0d8f,0xcb1224e05e594f3b,0xe4b2ecb0e01e4bae,0xf05e41e60e18e402,0xd4e21e60e08ecbe8,0x21e11e02e61e19e9,0xe31594f19e47e1ee,0x35e11b6e3e8f115b,0xfe3de2b02fe50afe,0xe12eac02fe12e508,0xe0ce10007f2e11b2,0x1fe06e10e40efe15,0xae507f19e02e2b0,0x19e0be2bde504fe,0x1ebb4e02e11e063f,0x11004ebb3e031e5b,0xcac3ebb2e0664e17,0x52e10e46e13e231a,0x63f2e11b04fe10e,0x53e2b02fe91bfe10,0x502f555eeb9e2b9e,0xf8e11b2e033ae15e,0x7e912fe16e57e102,0xe61e185f6113e211,0xbb1e01e692f63e13,0xe60e11e6ae40e1ee,0x3e69e44ebb4e6711,0x1e01e613f4e5b711,0xd2fae12e50e67ebb,0x2f8e11b1b1e142f,0xe412fe16e56e166,0x3e172f3e40e66e1,0xa2f03e13e01e117f,0x1e06e40e1debb3e0,0xbb3e00e71f1e04e1,0x1f4e082f4464e14e,0xebb3e053f4e5b0e7,0xf506fe11b0e10e06,0xf01e175f84fce132,0x6fe16e56e106e163,0xfe14403fe04e1440,0xe17e05e0b18fe007,0x7e03e10e00e15e08,0x9e1f8f27f1e11e01,0xe1be03e14e07e100,0x3e12e000fe17e0b,0x2e15e02e90ffe1ae,0x16fe104fe4b0cfe0,0xfe19e0ee1be0ae9,0x15e0be16e90b0df0,0xbd4e0901fe002fe,0x445e003fe0b3e5be,0xf0b0b1e58e0b9e2b,0xe009f01e106fe037,0x2b0e50e06e0b47f0,0xe057f11f3f2e0b9e,0xa4f0b19f12e01e12,0x40ffe0ae40044ce0,0x45e03e40e71f00fe,0xe09e0bde516fe03e,0x7e505fe029f2e012,0x7fae0b10e095fbe0,0xb5e0ce502fe0ae56,0x1f71f6e100fe01e0,0xf1171f71fee10e07,0xfe11e011fe171f71,0x1039f1e171f71f07,96009347165133310,0xe08e12e01177f0e1,0xbd49f11001199bf3,0x420046e5b1e03e2b,0x1f6eb6f1e0be2b00,0x71f200abffb0df7,0x4f73f15b5bebb4f0,0x1421149b11a5f9bc,0x59f19e02b00fe02e,0xe02b2b09fe0551e0,0x17e02b2b004e2bd,0x1144de1ee41e0d4f,0x1fee103fe407fe0b,0x72f0efe0442e11e7,0xe71f117c0df06fe0,0x1e069f17e02e1003,0xf0afe01e71f4e055,0x2e071f71f0071f71,0x2f0bfe00e171f71f,0xde06e8c71f02fe08,0x3fe58e1b5f110fe9,0x2e13e51efe187f10,0xe197f2e04e12e044,0x32f519f01cc0df0,0xec0df011dc0df56e,0xe1d4f01c4f73f2e1,0x902f05fe51e11e01,0xf0020f8e5a4f55de,0xe106fe020fa5f039,0xafe1be509fe002fd,0x32005e5de8de2b00,0xf0e699fc0df0e032,0xb0e80e51e41b1bc5,0x58855887e56e81e2,0x9f0e2b5e57e80e15,0xe03e41e60e00e2b7,0x9f1e21e04e5e4f16,0xe0acac5e08e25e67,0xbbbf5b5b2e089f24,0x9f08fe11e60e06e5,0xe00e130e19e86e19,0x51e837f2e18b0e10,0xec0e01eec06fe1ce,0x44e0442e2112e00e,0x9eec2e24e010e5b4,0xd2e40e08e22e05e6,0x1fe492e40d0d2e1,0xfe45e1d0e00e4d8f,0xe4a9f04fe41e20d,0x1e094f03e1e4f3e2,0xe19e00e51e0664e1,0x9e11e0bbf223e06,0xa9f002e17d0df12e,0x7f01e55e811442e1,0xf66ad0df009d0dfa,0x5b7f5501fe87e4cb,122958]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_1:=[[wh,w2,w9,w1,w3,w6,w4],[wp,w0,w9,w1,w5,w3,w4],[wp,w0,w1,w5,w3,w4],[wh,w0,w1t,w9,w1,w3,w4],[w1b,wh,w0,w9,w1,w3,w4],[wh,w0,w2c,w9,w1,w5,w3,w4],[w2r,wh,w0,w9,w1,w5,w3,w4],[wh,w0,we,w9,w1,w5,w3,w4],[wh,w0,we,w9,w1,w5,w3],[w17,wh,w0,w9,w1,w5,w3],[wh,w0,w9,w16,w1,w5,w3,w4],[w11,wh,w0,w9,w1,w5,w3,w4],[wh,w0,w9,w1,w3,w6,w4],[wj,wh,w0,w9,w1,w3,w4],[wh,w0,w9,w1,w5,w1v,w3,w4],[w37,wh,w0,w9,w1,w5,w3,w4],[w1j,wh,w2,w0,w1,w3,w6,w4],[0x7777222277772222,w2,w0,w1,w5,w3,w4],[w2l,wh,w2,w0,w1,w5,w3,w4],[wh,w2,w0,w1,w3,w2a,w6,w4],[w2,w0,0xdddd8888dddd8888,w1,w5,w3,w4],[wh,w2,w0,w1o,w1,w5,w3,w4],[wh,w2,w0,w1,w4p,w3,w4],[wc,wh,w2,w0,w1,w5,w3,w7,w4],[wc,wh,w2,w0,w1,w3,w6,w4],[wj,wr,wh,w2,w0,w1,w3,w4],[w36,wh,w2,w0,w1,w5,w3,w4],[w53,w2,w0,w1,w5,w3,w7,w4],[w53,w2,w0,w1,w5,w3,w4],[wh,w2,w0,wd,w5,w3,w7,w4],[wh,w2,w0,wd,w5,w3,w4],[w1l,wh,w2,w0,w5,w3,w7,w4],[wh,w2,w0,w1,w3,w7,w6,w4],[wh,w2,w0,w1,w7,w6,w4],[wj,wh,w2,w0,w1,w3,w7,w4],[wh,w2,w0,w1,w5,w3,wm,w7,w4],[wh,w2,w0,w1,w5,w3,wm,w7],[wh,w2,w0,w1,w5,w3,wm],[w24,wh,w2,w0,w1,w5,w3,w7],[w2,w3h,w0,w1,w5,w3,w4],[wh,w2,w0,w1,w2s,w3,w4],[wi,wh,w2,w0,w1,w6,w4],[wh,w2,w0,w1,w6f,w5,w3,w4],[w2,w0,w1,w6f,w5,w3,w4],[wh,w2,w0,w1,w2d,w5,w3,w4],[wh,w2,w0,w1,w2j,w3,w4],[wh,0x8888f8f88888f8f8,w2,w0,w1,w5,w3,w4],[wh,w2,w0,w7y,w1,w5,w3,w4],[w11,wh,w2,w0,w1,w3,w6,w4],[w11,wj,wh,w2,w0,w1,w3,w4],[w7k,w2,w0,w1,w5,w3,w4],[wq,wh,w0,w1,w5,w3,w4],[wh,w2,w0,w1,w5,w3,w10],[wa2,w2,w0,w1,w3,w6,w4],[w7k,w2,w0,w1,w3,w6,w4],[wh,wa,w0,w1,w3,w6,w4],[wq,wh,w2,w0,w1,w3,w6,w4],[wq,wh,w0,w1,w3,w6,w4],[w37,wh,w2,w0,w1,w3,w6,w4],[wh,w2,w0,w1,w3,w10,w6],[w2w,wh,w2,w0,w1,w3,w6],[wh,w2,w0,w1,w3,w6,w4],[w2,w0,w1,w5,w3,0xffff888888888888,w4],[wh,w2,w0,w1,w5,w3,w18,w4],[wh,w2,w0,w1,w3,w5s,w4],[wh,w2,w0,w7z,w1,w5,w3,w4],[w2,w0,wx,w9,w5,w3,w4],[w2,w0,w9,w1,w5,w3,w27,w4],[w8,w2,w9,w1,w5,w3,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1905 [0x1fe004fe5b7f02e5,0xebb115e8664e0442,0x9f0dbf01e21e9b1,0xde2b0e500ed0df66,0xe812f11e8ebf57e8,0xe7f1e8d7f0e8c7f0,0xf10be8d5f11e8b9f,0xe2b1e02e104f0be5,0xf7f5115fbf11c9f1,0xcfee0df1cf0cff4f,0x1e1de2be9fd9f112,0x5f5f152e1f9f108f,0xb18f1105f2e10af,0xf3f0ce5ebf82e51e,0xf5e50e14ea2e14e5,0xfe8e1f2e04e53c,0xe106f112e87e11e0,0xe10e557fde112f89,0x2c7f5e21e000fe8d,0x4cf000e18e20e02e,0xe1f8c4e05500e100,0x10e8c552e07e29e0,0xae2002e2d7f226e0,0xe1de7f01005e10e0,0xe018e06e48ea0e03,0xd09f07e1d0e01e45,0x2e800fe1db9f81d1,0xfe84e06e40e15e1d,0xf1e1016f41af1000,0x1d5f8ae12e87e147,0xaf1e1ee8ae12e8be,0xfebb07e108f1e202,0xbb1e07e15500e106,0xebb05e1f9f09e1ce,0xfe1f5fe5f2e10e0c,0x1e004fe10e519f06,0xe11af3e16cf15cf1,0x15e53afae57e155e,0xce50af04f554e0b,0x6f6e09e20f0e4a4f,0x105f1e2ae02af001,0xe61e0505e1ee205e,0x8f012e09e0b6e8c6,0xc3e11c449ea01e11,0x2e0ecec0e13e48ee,0xf2e0664e10e01eec,0x6fe84eec2e15ec2,0x9fe80e41e600de5,0xe43e3c9e80ea6e8c,0x5e8c6ebb1223e02,0x54f7e8c2e82ebb66,0xeecae20e829f020e,0xe63e5b3c220e05,0x5004eec3e28e5b2e,0xe21e51afe862e01e,0xe600de54e8226601,0xe02e42eac6e03e41,0x20e1b7e5b5e81e20,0x22e5b13e20e895f0,0x6605e5b2e8eded2e,0x12eac02fe12e50e2,0xae11e867f2e11b2e,0xa4e10e40afe19e8,0x446011bb066a4b22,0xad1e40e12e07e1ad,0x664e11e0e8f05e1,0xe10e41e11e01e12e,0xe43eec4e200aeec0,0x239f110e72e23e13,0x1eec711eec21e14e,0x11e20f3eec4e20e4,0x70e17229eec1e25e,0xe0220e15e277f117,0xe09bf000e1aeec6,0xe0201dfececce21b,98616504067929522,0xc0e18e02e2bce61e,0xb3e01b2e098e0ece,0x1be0be2b02fe02b2,0x228eec2e29e026f0,0x27f20e33f22201df,0xb14f21e1be2fb0df,0x283f12236f28f6e5,0x8d2eed3e8dbc8d8d,0xeec0e8dab0e8d70e,0xf1e8d0c0c1e8d720,0xebb2e8d89f2abff8,0xd8e8d3ebb116e5b1,0x1df9b46f5b5b9ee,0xb8d3eec5b1122e1a,0xf930df11002e26e9,0xb0e1be2b4f11930d,0xec4e12e22e1446e5,0x1b1b4e10e00eac2e,0xeac3e8cae273f11,0xe19b9b4e146f5eec,0xfae191f6e138f025,0x2e110fae126f301d,0xce12e26e1bbf1c4f,0x7cf01fe114f8e1ac,0xec4e9b0e17e5b7e1,0x2a5f020e1b21e04e,0xfecec0e020f20f7e,0x22440e241eeca01d,0x8f0aa0e0aa004b4b,0x2d228eec2e202e12,0xcecae21e09bf020e,0x7cf5b5b41eec36fe,0x41ec0f2e40e15e5b,0xe42d0e41e00eecde,0xf06fe42ec0f0092,0xf0e18e438fbe45ec,0xe2c0fc0f111b1149,0xfececae21e68eec2,0xd3d1eac5e5b5e183,0x2e9b1e02e2b0eac3,0x3d1e03d3d5e2b4e0,0x6005e2b3d3d1e11e,0xe06e3d00fe2b001e,0x1e11eac4afac111,0x12eac04fe11c111e,0xce10059f2e11b2e,0xac5e1acac0efe15e,0x20f3e13eac4af1ac,0xf2e11b06fe13c4e1,0xcec7ebb1bfe100d4,0x7f0e185f62e21e1e,0x49e1220e100febb1,0xe40eec440eac6ebb,0xdfc10df1eed4e01,0x10e22e11e01eacc1,0xeac1eed9ec10df1e,0x6005eac441e13e41,0xb0e02e42eac0e01e,0x110e1b2e22e107eb,0x3eed0e6cebb7c0df,0x11c1129e1bbbb1e1,0x11b2e13eac3305fe,0xfe15e0ae10069f2e,0x6ebb0eec4e10e40e,0xb02fe14e00e66e5b,0xe111f11f3e2001eb,0xe13e07ebb2e05e65,0x3e00eec0e01eec0a,0xe05eec5e09e12e8c,0xe8c5e5b2e0664e10,0xc0e05eec1e13eec3,0xe5bbe42e8c3e00ee,0xe42e05e65eec3e01,0x5fe13313e52eec2,0xae11b2e190e1ae53,0x881e13e512fe1ae5,0xeec8e102fe8de1,0xfe187f2e18b0e11e,0x2fe12e41e03e50e,0x92e18b0e11e00eec,0x9e406fe1de4ae100,0x31e132e12c3e12e5,0x2e11b5e11b1b1e13,0x12fe16e57e1e01df,0x2fe1331e158e10e4,0x7f0e14e51e11b1b0,0xf152e5b9e11b2e19,0xe57e1551afe1f01d,0x90f1e133ae14e532,0x8b2e1f01df7e190f,0xe57e10e5dc0df2e1,0x5b5b6e10e414fe14,0x11c1c2e13e57e11c,0x2e0664e10e00e35e,0xc2e5b6e153e5b5e1,0x301fe1552e5b8e11,0x18bae1c1fc1f1e13,0xe1550dfe1ec0df2e,0xbe13e60e00e61e07,0x64e10e00e34e12e4,0x11e5b1e04e5b2e06,0xfe2f1e133ce11c2e,0x6e197f2e18b2e1e2,0xe14417fe15e06e10,0x5fe11b0e1011df5,0xe11b1b1e133ce11c,0x4b0afe12e5b6e166,0xe13eac33ae12e54b,0xe56e10002f2e11ba,0x6fe46e10e412fe16,0xe10df0e42e05eac1,0xe41eac04fe4e10df,0xe2446ee10df8eace,0x1b1b11002e26e101,0x22e46e12e08e2911,0xac9e12e402ec0f2e,0x6e10092e11bae12e,0x103e28e40bfe1de4,0x1fe19e29115e66e,0x3e55e81e5ee83e56,0x3384e502fe00f5ea,0x11df41e81e3b70e8,0x58cf50e40c0c1e81,0xe55e0aeaae21e04e,0xb222e3b3c001e3b0,0xe0311df2e03e3b2,0x2b1e03e54e0540df,0xc3cbe0423e09e22e,0xf5b5b2e05af24e03,33401431022483]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_2:=[[wt,w8,w2,w9,w1,w5,w3,w4],[w1b,w8,w2,w0,w1,w3,w4],[w2r,w8,w2,w0,w1,w5,w3,w4],[w8,w2,w0,we,w1,w5,w3],[w8,w2,w0,w9,w1,w3,w6,w4],[w8,w2,w9,w1,w3,w6,w4],[w4u,w0,w9,w1,w5,w3,w4],[wl,w0,w9,w1,w3,w6,w4],[wj,wl,w0,w9,w1,w3,w4],[w22,w2,w0,we,w1,w5,w3],[w2,w0,w1n,w9,w1,w5,w3,w4],[0x4444eeee4444eeee,w2,w0,w1,w5,w3,w4],[w4q,w2,w0,w9,w5,w3,w4],[w2,w0,w9,w1,w3z,w3,w4],[w1b,w1m,w2,w0,w1,w3,w4],[w1m,w2,w0,we,w1,w5,w3],[w2,w0,0xeeee4444eeee4444,w1,w5,w3,w4],[w2,w0,w9,w1,w5,w3,w2o],[w2e,w2,w0,we,w1,w5,w3],[w1b,wf,w2,w0,w1,w3,w4],[w9e,w0,w9,w1,w5,w3,w4],[wf,ww,w0,w9,w1,w5,w3,w4],[wr,wf,w0,w9,w1,w5,w3,w4],[wf,w0,w9,w1,w5,w12,w3,w4],[wu,wf,w0,w9,w1,w5,w3,w4],[wf,w0,w9,w1,w5,w3,w7,w4],[wt,wf,w0,w9,w1,w5,w3,w4],[wf,wn,w0,w9,w1,w5,w3],[wf,w0,w1t,w9,w1,w3,w4],[w1b,wf,w0,w9,w1,w3,w4],[wf,w0,we,w9,w1,w5,w3],[wf,w0,w9,w1,w5,w3,w6,w4],[wf,w0,w9,w1,w3,w6,w4],[wj,wf,w0,w9,w1,w3,w4],[wc,w0,w9,w1,w5,w12,w3,w4],[wu,wc,w0,w9,w1,w5,w3,w4],[wc,w0,w9,w1,w5,w3,w7,w4],[wt,wc,w0,w9,w1,w5,w3,w4],[wo,wc,w0,w9,w1,w5,w3],[wc,w0,w9,w1,w5,w3,w6,w4],[wc,w0,w9,w1,w3,w6,w4],[wj,wc,w0,w9,w1,w3,w4],[wc,w0,w9,w1,w5,w1v,w3],[w2,w0,w9,w1,w5,w3,w2n,w4],[w2,ww,w0,we,w1,w5,w3],[w2,ww,w0,w9,w1,w3,w6,w4],[wj,w2,ww,w0,w9,w1,w3,w4],[w51,w0,w9,w1,w5,w3,w4],[w2,w0,w9,w1,w5,w3,w4r,w4],[wr,w2,w0,we,w1,w5,w3],[wr,w2,w0,w9,w1,w3,w6,w4],[wj,wr,w2,w0,w9,w1,w3,w4],[w30,w0,w9,w1,w5,w3,w4],[w2,w0,we,w9,w1,w5,w12,w3],[w2,w0,we,w1,w5,w12,w3],[w17,w2,w0,w9,w1,w5,w12,w3],[w36,w2,w0,w9,w1,w5,w3,w4],[w2,w0,w9,w1,w5,w3,w3p,w4],[wu,w2,w0,w2c,w9,w1,w5,w3,w4],[wu,w2,w0,we,w9,w1,w5,w3],[wu,w2,w0,we,w1,w5,w3],[w17,wu,w2,w0,w9,w1,w5,w3],[w7m,w2,w0,w1,w5,w3,w4],[w38,w2,w0,w9,w5,w3,w4],[w2,w0,w9,w1,w2p,w3,w4],[w1b,w2,w15,w0,w1,w3,w4],[w2,w15,w0,we,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1645 [0xea1e11ea3e5baebb,0xc611df06fe1c9e03,0x30e53357e82e54e1,0xe83e5001e60e00e5,0xe7b8e06ea2e81e57,0x440e23e00e7b0e01,0xe05ea1c0e7b444e0,0xe03ea4e24e09e7b5,0xf441e88e40e02e40,0xe4311df8e4111d,0xfe41e20ffe4883e4,0x2e00e10e4711df04,0x811df112e28cf02,0xf225e0211e00e52e,0x2ea5b5b9cf1e093,0x1c1c00b11df6af6e,0xe4ad0e0711df0e0,0xe002fe5dbdb2e560,0x664e04417fe01e57,0x5fe14403fe04e1,0x6fe1dbdb2e117fe,0xfe015f13e0de14e0,0xe54e004fe0b8e107,0xb3e414fe055ce02,0xb0b4403fe0b440b,0x41e24c4c12fe0b44,0xe53e2444c4c04fe,0xe03b3b3ea0e45e0,0xb9b0e56e65e01e9b,0x1b0e0acf4e048f9,0xe03302e57e0de50e,0x1e529fe06e8c1cf,0x3302e57e03e501fe,0xe5de01b2e025fae0,0xe06e14400be56e03,0x21df8e02edb2e5e,0x39c2e70afe01b2e0,0xe810e048f0e00ffe,0xd0e0acf29fe01e36,0xf2e425f001e8ae01,0xe04e4de092e4021d,0xe016fe50cfe01e4a,0x8e02e501fe01e9b1,0xe03e50afe01b2e09,0xe502fe05e0b4407f,0x60f2e09ae030b0b2,0xd3e044003e40afe0,0x40efe000fe492e00,0x9e008fe0b0cfe01e,0x6ee09e506fe60066,0x5fe15504fe05e1be,0x4edd0dfe07af9e00,0xe1444e04e10e44e0,0x2e60e0c6fc6f4e04,0x22e61e06e63e16e0,0xe20e01e15e00e12e,0x2fecc0b0b611e0b3,0x506110b0b4ea5e10,0x1e0b4ecc19b4e16e,0xe01e61e20b11becc,0x8f201bae69ea1e62,0x1ea3e9b8af012e05,0xe06e168f5e21e600,0xcfe0114e67ea3e65,0x6e0bbe1d4d00e1d0,0x9e04e501fe613fe0,0xe0cd09fe07e0b0e6,0x55de68e001fe0ba,0xf4e600fe08bee69e,0xe05e0b440e6de07a,0xe67e01e116fe01b4,0xe09af12e08e10e51,0x62e0b5e01e0b7e16,0x552e61e0ae62e01e,0x60e02e10e08af3e0,0x1b9e0aaf621df9e,0x4fe0b664e00b0bce,0xbee69e044de67e00,0x13e0b3e10e0bae01,0xa4e100fecc1e5bcf,0xecc1cc4e145ebb8e,0xcc1edd4e13e0b661,0xe10e010b0b1ae,0x7ea00921dfa3e01b,0xcf012e0bafabe066,0xebb1e6003ea3eccc,0x13e03e66e1c21df5,0x2bce0664ea0edd3e,0x2e0d2e10bfe063e0,0x3e110fe06e144ae0,0x2e09e11e5dcf17e0,0xb5e004fe0be21df1,0xb1e02e18e62e00b0,0xe0ad1e0f21dfae01,0x8e00e63e10e0ccf4,0xb09fe0131df031df,0xe604fe0b666e00b0,0x49e01b5e020f5e03,0xb5e0c0f14fe0ae64,0xecf7e0b4403fe01,0xb9e02b2b27fe0fcf,0x6d2c2c0e05e2b5b5,0x7702e3b7001e3b4e,0x70e0431df2e03e3b,0x31df0e3b2e00f3e0,0xeeb11fe81e05e3b5,0xe1d440e4c2eb0f6,0xd6eeb000e1d431df,0xc81eb0f01feeb6e1,0x13e0731df4caf7c7,0x1df2e3b1c04e13e0,0x3b7e11e06e11e053,0xaf002e1831df104e,0x2e3b7000fe3b2e1c,0xe04e3b0e47e011e0,0x2c2c003b3b0e0440,0x70e0731df004e3b,0xe12e8de12e85e10e,0xe03e51e109fe801f,0x25e3b5e6d6ea8e21,0x3b9e1daf2e03e172,0xeb0f6eeb8e81e04e,0xfdaf0eb0f440e4c2,0xf2eeb04fe800eb0,0xfdeeb0e22e1881eb,0x7c7cb0fb0f881eb0,0xe13e0b31df4a31df,0x2e18e3b5edb0e3b3,0x1e3b2e11e21e12e2,0x2e1c31df12e01e1,0xb70ee3b3e1a31df0,0x1e3b5e45220e03e3,0xb3ea3e21e04e3b55,0xb31df4e02c002e3,0xee51e12e50e070e,0x5eadbdb0e52e10e4,0xe2721edb1e52e0b,0xb2e4e31df11eaf47,0x1e0b2e21ea3e59ed,0xe0b17ecc2e0beaf2,0xe43e4c9222e4c97,0xe4cae47e24e4c1e2,0x4c0e92e11ea1e202,0xfe4c06fe91e2441e,0xcf31df0e4c029901,0xdf3e23e191e0b4c4,0xd3e0b5e9b2e0be31,0x20e0b3e1cd222e1c,0x3b003b3bce24e11e,0xea4e3b03e3b721e,0xaa5e3b5e6d4ea4e2,0x220edb270eaf31df,0x1e3b5e6d8eccae9b,0xe3b79b9b2e3b779b,0xc041dfcccc09b9b3,0xedb00f3b3b9b70ec,0x9b01ecc0e104e9b5,0xf3b3b139b9b7d7d1,0x141df0b3b3bf1ff1,0xbb9b4e4c0e47e0b7,0xe0b10e0b7ebb3e9b,0xb7c7c141df2e4c93,0x4e40e0b0e4c0b4c0,0xe4c041dfbe4c3e9,0x44c4c0e94e43e1d0,0xe1d4ae1d0b0b7c7c,0xb95e0b995e4cde91,0xbce9b19b4e14b5e9,0xb43f43f72e1cd3e0,0xabab7e0de2b0b10,0xfe02e2b01fe0331e,0x2b2b26fe0be2b04,0xbab009e2b02b03fe,0xe0241dfae0331e0a,0xedb8e01e2bde01b2,0x7e0be2b2e01c8e02,0x1df8e05edbf2ff2f,0xc6e10afe01b2e034,0x383e108fe006fe39,0xe1d1dfe02e3ce04e,0x1e0241df2e087e01,0xd8e0991e0341df4c,234750945]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_3:=[[wz,w0,w9,w1,w5,w3,w7,w4],[wz,w0,w9,w1,w5,w3,w4],[w1q,w0,w9,w1,w5,w3,w7,w4],[w2,w0,w1t,w9,w1,w3,w7,w4],[w1b,w2,w0,w9,w1,w3,w7,w4],[w2,w0,w2c,w9,w1,w5,w7,w4],[w2r,w2,w0,w9,w1,w5,w7,w4],[w2,w0,we,w9,w1,w5,w3,w7],[w2,w0,we,w1,w5,w3,w7,w4],[w2,w0,we,w1,w5,w3,w7],[w17,w2,w0,w9,w1,w5,w3,w7],[w4s,w2,w0,w1,w5,w3,w7,w4],[w2,w0,w9,wd,w5,w3,w7,w4],[w2,w0,w9,wd,w5,w3,w4],[w1l,w2,w0,w9,w5,w3,w7,w4],[w2,w0,w9,w1,w5,w7,w6,w4],[w2,w0,w9,w1,w3,w7,w6,w4],[w2,w0,w9,w1,w7,w6,w4],[wj,w2,w0,w9,w1,w3,w7,w4],[w1p,w2,w0,w9,w1,w5,w7,w4],[w2,w0,w9,w1,w5,w3,wm,w7],[w2,w0,w9,w1,w5,w3,wm],[w24,w2,w0,w9,w1,w5,w3,w7],[w2,w0,w32,w9,w1,w5,w3,w4],[w2,w0,w32,w1,w5,w3,w4],[w2,w0,w9,w1,w5,w3,w7,w4],[wt,w2,w0,w1t,w9,w1,w3,w4],[wt,w1b,w2,w0,w9,w1,w3,w4],[wt,w2,w0,we,w9,w1,w5,w3],[wt,w2,w0,we,w1,w5,w3,w4],[wt,w2,w0,we,w1,w5,w3],[w17,wt,w2,w0,w9,w1,w5,w3],[wt,w4s,w2,w0,w1,w5,w3,w4],[wt,w2,w0,w9,w1,w3,w6,w4],[wt,wj,w2,w0,w9,w1,w3,w4],[w6m,w0,w9,w1,w5,w3,w4],[w2,w0,w3n,w1,w5,w3,w4],[w2,w0,w9,w1,w2s,w3,w4],[w1b,wi,w2,w0,w1,w3,w4],[w2r,wi,w2,w0,w1,w5,w4],[wi,w2,w0,we,w1,w5,w3],[wi,w2,w0,w9,w1,w5,w6,w4],[wi,w2,w0,w9,w1,w6,w4],[w1b,w2,wn,w0,w1,w3,w4],[w4b,w0,w9,w1,w5,w3,w4],[w1b,wo,w2,w0,w1,w3,w4],[w2,w0,w9,w1,w3,w2g,w4],[w2,w0,w1t,w2c,w1,w3,w4],[w2,w0,w1t,we,w1,w3],[w17,w2,w0,w1t,w1,w3],[w1b,w2,w0,we,w1,w5,w3],[w2,w0,w9,w1,w3,w3q,w4],[w6c,w2,w0,w9,w1,w3,w4],[w1b,w2,w0,w2c,w1,w3,w4],[w1b,w2,w0,we,w1,w3,w4],[w1b,w2,w0,we,w1,w3],[w17,w1b,w2,w0,w1,w3],[w2,w0,w1,w3,w3q,w4],[w1b,w2,w0,w1,w1v,w3,w4],[w6a,w2,w0,w9,w5,w3,w4],[w2,w0,w9,w1,w6d,w3,w4],[w2,w0,w2c,we,w1,w5,w3],[w2l,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,0xffffeeee00000000]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 2015 [0x3e2abab8ea0e05e2,0xf3b3b0e21e3b0e23,0xb3b541df1e3b441d,0x741df06e3b641df3,0x1df5502e50faf0ea,0xe9b003b0e40ee594,0x4a41df3e51e05ea2,0xb41df000e3b004,0x41df56e02e4c41df,0xea52235e21e04e5d,0xe0332e033e0ababa,0xdf3b3b2e0e41df21,0x5e21e60e06e3bf41,0xf1e6d0e3b7ea4e05,0xd151df007e6d051d,0x1df2e03e6d5222e6,0x1df200351df0e025,0xe6d1e6000ea3e045,0xdf9e9b551df1e3b0,0x51df3e07ea4e0a41,0xe03e3b48f222e3b6,0x851df0e0751df2,0xe6000ea3e0951df2,0xf10e037ea2e07e21,0x51df9b2e01e2a51d,0xe201e2651df0e9b1,7615266152189440,0xf1e3b1b7e2c51df2,0xa0e06e2001e2551d,0x1df2e06e3b5e6d3e,0x1df200e51df0e0d5,0xe0b41df21e06e2f5,0xdf9b4e63e01b7ea4,0xf0e0751df0e9b251,0xf0e2d51df0e0b51d,0x61df21e0421e0ac,0x23e9b161df09b2e0,0xcc3e069ea2e6ae02,0xfa2e60e00e65e00e,0xcc361df016e0261d,0x2e20e03e605ea7e,0xe0420041e22e9b4e,0xd1d2e9b007c01e60,0x3e00ecc7e01d1d01,0x7c1b1b6600665d5d,0x561df461dfb0f6e,0xc7c8661df00b0f20,0x961df861df761df7,0xc249b78f0a61df9b,0x3f3e00e1d4c9b424,0xc41df4e20e03e6a,0xb351df9b2e05e22e,0xe01b0e0851df0e9,0x4b21e01b0e2e51df,0xdf012e0d61df21e0,0x32e02e2113e9be61,0xb00330e0ab9b9b0e,0xf001b1b1e0331e01,85006263842824867,0x21e6001ea3e9bb3f,0xae41df1e2441df5e,0xb51f221e3b5e6d9e,0xa7223e3b51f222e3,0xe0233f0ea461dfa,0xbf06e3b171df3b3b,0x8d89f20371df0ea1,0x2e9b1ebb2e8d5af2,0xfbc2baf0e058f1e0,0xf5ea0e9b2ebb5a,0xe3babab451df9b5e,0x1df06d6d33951df0,0x51df0e3b51f51fc5,0x261df061df07033f,0xcd61df0ec6f561df,0x3b3b9e00f0bf00c0,0xcc00571df9b471df,0xf5e200f3e3b1e00e,0x3b0e6d8ea4e0541d,0x3b2c222e3b2c001e,0xdf0e0661df2e03e,0x6e3b671df09b9b93,0xe9b1e1ae9b1e60e0,0xb4e6d3e10e6d6e15,0xdfcccc2e1771df19,0xb4e10b4e9b6e1761,0xdf9e22e3b2b2b3b3,0xe06ea3b3b2e0d41,0xb003e3b1b5e03b3b,0x5f3b1e03e3b1b221,0xb0e0861df002e3b3,0xe3b3e0471df23e01,0x3b1e60e02e3b1e00,0xe02e193f21bbf13b,0x2f41df0e2641df21,0x8af0a71df01124f,0x1e193f91f2ccf0e,0x1188f0e1b71df10e,0xfb23b3b1e13000e6,0x71dfd71df1b01e3b,0xdf0e1081dff71dfe,0xf161df056f033551,0x61df0e1961df361d,0x1df3bb3f010f10fe,0x3b5e1671df0e3b17,0xdf6634f00b0e3b9c,0x581df6666f00381,0x4f1e3b681df05e3b,0xb3e07ea4e059e9b4,0xf2e03e3b5222e3b1,0x71df2001b0e0a61d,0xd5e11e6000ea3e05,0x5e6d4ea8e244f1e6,0xae9b2e178f005e3b,0x6d7ea2e0741df200,0x2e3b5d001e3b5e,0xb5d0e2881df0e05d,0xb3b2e01bf21e03e3,0xc0f000e65e3b34f3,0x2fe05e0b4408fe0,0x2e09ae032e0babab,0x61b3e60afe0981df,0xfaf5e20e0a81df1e,0x661e3b5e6d5e22e6,0xe63e3b1b222e3b1b,0xdf3b3b2e6371df21,0xea5e017e25e3b381,0x400fbbbb1e03b3b7,0xb81df6d9e00b0b11,0xd81df4e0c81df100,0xbe2b0e0e81df0e0,0xf0e068f1e02e7d1e,0xf03b3b08fe2bc21d,0x3091df3b0088f81d,0x5e3c6d6d1e16d6d3,0x3c1e06e3b001e600,0xa4e055e21e01e12e,0x3b1b001e3b5e6d7e,0xa3f2e03e3b5222e,0xb3b2e000f2001b0e,0xbb1e60e06e3b44f3,0x4e6db81df01e6d4e,0x9e6d0e16ea3e21e0,0x22e103bf0e02bf00,0x6d1e14e3bc81df4e,0x391df7e06ea4e21e,0xebbd81df227e02e1,98695326384571586,0x1df1002bfe40df2e,0xe02e14e03e6de039,0xd1d7ea2e69e03e61,0xe1d1e00e1ae05e11,0xd000e63e1d420e00,0x4c0e1db0f10e00e1,0x3e1da3f1d1d40e1d,0xce1d1e63e01123e0,0x91df7e7c2e6113e0,0xdf5e21d8e04bf7c4,0x3bf12e0ae26e1e81,0xebb691df223e02e1,0xabab07e15e01e18,0x3e3b3c5e25ea1d3e,0x12e21e12e27e144f,0x2e1791df12e05e,0xc4e26e3b2e1491df,0x1df04e3b1ea4e3b3,0xfae04ea4e21e3b89,0x6fe02e501b0e04b,0x6e8c1e00e4991df,0xbbe0be30ffe521fe,0x8fe0112fe0ae32ea,0xb5dbee02e12e01c0,0x1b2e0a91df8e05ed,0xc07fe3ab2e70afe0,0x3311fe07e37e03ef,0xfcfc8e01e306fe0,0xe06ecc07fe09e3ae,0x1df4c02fe0a3f03f,0x1e9b0dfe0991e0a9,0xb91df05fe01d2e0,0x100bbe9b1e0c91df,0x2e04e9b1e16e9b0e,0xd91df11e03e1abab,0x5e0ee1b91df002e1,0x9e013e076fbe044f,0x5e12e03c8e0f91df,0x1e01a1df0a1df7e0,0xb2e0c91df2e0fcfc,0xfe006fe0b66be01,0x5e12e0ce1ee09e11,0x5fe10e42b03fe0,0xe006fe0b0dfe099e,0xcf00be117fe07e1d,0x558e02a1df00fe03,0x3a1df0e0051df3e0,0x4a1df8e02ea3b3b,0xe023f5a1df1e032e,0xdf2e07a1df2e0331,0xe65e00e0bde08a1,0xe01ef1f0efe0e1f,0x7e0151df5e06d6d5,0x1df0cef1f23f0f1f,0x7fe0ab001e8ae04a,0x1df01e85e902fe80,0x97a1df8e9002bf25,0xcdde804fecd1e08e,0xd03bf351df01e81e,0xb1e00ecd8a1df5ec,0xb2e40b0b4c4c6e0,0x4c4c0b0b4c4c00fe,0xc7c00b1e4c12fe0b,0xb4c4c07fe0b4e07,0x1df08fe006f0e00b,0xa1df000fe0b6e061,0x32e0b9c2e0b32e09,0xba1df2e0aa1df2e0,0x9edb5e0dbdbee0b,0xe010e03e63edb23f,0xfe0551df4e01c04f,0x7be08b2e0ca1df08,0x9a1df7e730e79cae,0xf5e03b3b48f13fe0,0xfe03001e89e0651d,0x2fe0b2e006fe0b07,0xb16fe01e69e01e61,0xb06e0b4c0b4c1e0,0xde80ca1df4caa1df,0x1df751df01e80660,0xba1df12fe8bae039,0xe01851df0de80e8b,0xe0b6e0611df099f2,0xb03fe32e06609e35,0xfe000fe3da1dfee0,0xbfe67e011ea1df0f,0x3b0b03c04fe04cf2,0x331e0abab006ea3b,0xfe01b2e0fa1dfae0,0x1c8e02edb9e0100,0xdbee0a51df02e12e,0x2e086f8e05edb23f,0xacf15fe606fe01b,0xe2141df20b7e01d,0x1df001e8de0b51df,0x991e086f4c1e0fa,0xe54fde301fe80ffe,0xfe32ecc7e308fe85,0xe3deeb5e306fe807,11]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_4:=[[w2r,w2,w0,we,w1,w5,w3],[w17,w2r,w2,w0,w1,w5,w3],[w2,w0,we,w9,w1,w5,w3,w6],[w2,w0,we,w9,w1,w3,w6],[wj,w2,w0,we,w9,w1,w3],[w2,w0,we,w1,w3,w6,w4],[w2,w0,we,w1c,w1,w5,w3],[w2,w0,we,w1,w5,w3,0xffffeeeeffff0000],[0x11110000ffff0000,w2,w0,we,w1,w5,w3],[w14,w2,w0,we,w1,w5,w3],[w2,w0,we,w16,w1,w5,w3],[w11,w2,w0,we,w1,w5,w3],[w2,w0,we,w1,w5,w3,w6],[w2,w0,we,w1,w3,w6],[wj,w2,w0,we,w1,w3],[w1p,w2,w0,we,w1,w5,w3],[w2,w0,we,w1,w5,w3],[w17,w2,w0,w9,w1,w5,w3,w6],[w17,w2,w0,w9,w1,w3,w6],[w17,wj,w2,w0,w9,w1,w3],[w4s,w2,w0,w1,w3,w6,w4],[w2,w0,w9,w1,w2d,w5,w3,w4],[0xe0eeeee0e0eeeee,w2,w0,w1,w5,w3,w4],[w2,w0,w9,w1,w2j,w3,w4],[wa,w0,w9,w1,w5,w3,w4],[w19,w2,w0,w9,w1,w5,w3,w4],[w2,w0,wb,w9,w1,w5,w3,w4],[w2,w0,wb,w1,w5,w3,w4],[w2,w0,w9,w1,w5,w3,w10],[wa,w2,w0,w9,w1,w3,w6,w4],[wa,w0,w9,w1,w3,w6,w4],[wq,w0,w9,w1,w3,w6,w4],[w2,wg,w0,w9,w1,w3,w6,w4],[w19,w2,w0,w9,w1,w3,w6,w4],[w2,w0,wb,w9,w1,w3,w6,w4],[w2,w0,wb,w9,w1,w3,w4],[w2,w0,wb,w1,w3,w6,w4],[w2,w0,wb,w1,w3,w4],[w49,w2,w0,w1,w3,w6,w4],[w2,w0,w9,w1,w3,w10,w6],[w2w,w2,w0,w9,w1,w3,w6],[w2,w0,w44,w9,w1,w3,w4],[w2,w0,w44,w1,w3,w4],[w2,w0,w9,w1,w3,w6,w4],[w2,w0,w56,w9,w1,w5,w3,w4],[w2,w0,w6n,w9,w1,w5,w3,w4],[w2,w0,w9,w1,w5,w3,w18,w4],[w2,w9,w1,w5,w3,w18,w4],[w6o,w2,w9,w1,w5,w3,w4],[0xeeeeeeeeeeee,w2,w0,w1,w5,w3,w4],[w2,w0,w9,w1,w3,w5s,w4],[w2,w0,w29,w5,w3,w27,w4],[w8,wl,w0,w29,w5,w3,w4],[w8,wc,w0,w29,w5,w3,w4],[w8,w2,w15,w0,w29,w5,w3,w4],[w8,w2,w0,w29,w5,w3,w7,w4],[wt,w8,w2,w0,w29,w5,w3,w4],[w8,wi,w2,w0,w29,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1904 [0x9902fe040e01d6e0,0xb11fe0ca1df4c1e0,0xfe0d51df0e27c7c0,0xcdcd9e04b0e0138,0x43f0b09fe08b8b1e,0x2fe0e51df0e243f,0x442e01b1df4c8e01,0x4cbb9b9b0b4c4c0b,0x4c994e67e00e124c,0x3e4c2b1df4c5e03e,0xfe01af0041e0de0b,0x711df6e03b1df04,0xc4b1df0e0161df4e,0x1fe6ae01b00aa4c4,0x4c1e06b1df5b1df0,0xe0b9de0b9e0ca1df,0x16f0e05e0b7b1df4,0xffe01b8e04408fe0,0xf4e01e6ce08b1df1,0x1e6002e10e0361d,0x1e905fe60e102fe,0xb1e0d0ffe601e65e,0x64e90cfe61e9b6ee,0xe01e64e01ecc28fe,0xe09b1df8e05e91af,0x6e9ab1df9ce01d0,0xe6ae01ecc3e608fe,0x4c4c444c4c6e404f,0xfe44c4c444c4cde4,0x40e07c7c2e1b0f0e,0x442e4c1eb0f02fe,0xeb0f1d0bb1df11fe,0x8fe03e27c7c4003,0xf4e0991e0cb1df4c,0xb0fb0f02fe01eb0,0xb0fb0fae0b0fb0f0,0xc7c4b0f12fe00e4c,0x997e0b40111fe047,0xdb1df4c442e01e4c,0x992e11e984c02e4c,0xf01761df7c091e4c,0xeb1df2e4c1d1b91d,0xfe4cfb1df4c08fe9,0xf0a9f442e4c3e904,0xc1df0c1dfae0711d,0xf06602c1df04c4c1,0xf861df0a31df00ca,0xfc91df0491df961d,0x6e04c1df4c4c3c1d,0x6c1df64c4c5c1df,0x4c3f05fe91e4c1e,0xdf00731df0e9be04,0x6fe04bfa61df0b31,0xfe01d0e08c1df0,0x78f02e10dfe0c3f9,0x5eeb02fe8990afe0,0xceeb3e01da3f01e9,0x9e691e00e9c3f99,0xb2e09c1df16e010e,0x3e1cd0b0bbe14b4,0xde0b3e1ac1df15e,0x10e0ce6c3fae011e,0xdf4e0ad2e096fde0,0xdf00fe01e10e0e61,0x8b8b1e0dc1dfcc1,0xd01fe0b900fe0b9e,0xe05e0bec1df4e0bc,0xffe04b4bde02af0,0xc1df1e03302fe0ad,0xfae0c3f0e00d1dff,0x5e10e0b3fbe01d1d,0xb4e055e2666e9be0,0x2c0000f00f2e06eb,0xbabab1e04224e00f,0xe030e01b0e030e9,0xf0ebb1b0e0bb1df,0xfe01e9b000e9b1e0,0xabab9e0400e00f01,0x3b3b0b1afe0331e0,0x1c08fe010afe06ea,0xedbababee02e12e0,0xe01b2e0cb1df8e05,0x4003fe51e12e50af,0x11e2dbdb0e52e10e,0xb702edb3e56edb1e,0xb1df41b1df0701e3,0x3e48b8b9c1df0e1d,0x1000e21e03e59edb,0xea0e9b00fedb443e,0xe3bdb3e10ea4e24,0xf3ea2e1ab9b9b0e1,0xedb0e01023e1eb1d,0xb0e7d0edb3e03e11,0xf5edb9b9b0bdbdb0,0x600fe000f00f2d1d,0xf6e03edbf1ff1f6e,0x1ae0ac1df0e02b1d,0xe0b0e15edb117d01,0xaf3e01edbf1ff1f2,0xd7d3edbe21df0e09,0x1f1edbf1ff1f2e17,0xd91df01771df3b0f,0x1f333d1df6edb1e1,0xf0e05ef1f4edb2ef,0x1b5d1df0e6994d1d,0xf1ff1fdedb0e0b1b,0x1e60e0f1ff1fdbdb,0xe06e14408fe015e0,0x2e098e05edbababe,0x22e015e20cfe08b,0xe01e11e58e06d1df,0xdfdb6e03e23e0227,0xe00c1df002edb7d1,0x10e211dbdb0e48b0,0xe01e28d1df2edb1e,0x224f22e10e500662,0xe11edb5bf1f91df2,0xfdb701e3b705edb1,0xdf05edba6fdbad1d,0xe11c1df8b1df3b1,0xedb1d1df08b8b96f,0x3e14e02edb2e055a,0xe01c4e0db3e07edb,0xfe05e10e0a71df4,0xf0e04edbcd1dfdb0,0xb0bde08b2e02c1d,0x9cf2e1200e1664e0,0xdd1df4e15bf120e1,0xc11ed1df112edb1c,0xb0e19cf4e10010e9,0x1df73377e1b71df3,0xf14b1df2e198f1fd,0xe20e120f2e13c1d,0xe2022aedb553e100,0xe121e12e26e10b0,0xf12e22edb3e188f2,0xe14c1dfaa2e11e1d,0x1edb0e010119b9b2,0xdb4e0ad1dfdb03e1,0x1df0d71df06af20e,0x2e1df5edb2dbdbfd,0xdbdbde67e03e1df0,0xcc1df0e05b1df2e0,0x5cf3e60e0dbdb3e0,0xe015f4e0ad1df2e0,0xb11df22db2fd1dfb,0xedb5e0e71df4e0,0xf03fe67e04e1df2e,0x1be0dc1df2e06b1d,0xe00e15edb116af01,0xedba6fdb7d1dfdb5,0x621df0cd1dfdb02,0x5e1df3edb031df0e,0x1df01f71df3b2e15,0x11e1df2edb98f10a,0xb00336e1df6edb1e,0xc1df07e1df3e01e3,0x3e01b1b8e1df0e65,0xdb2e0f1ff1faedb,0xae1df61edb9e1df,0xb11df06cf7d0df0,0xf0db0a6f7d1df15f,0x1df0e0aaf6e0be1d,0xe1dfdbce1df98f13,0x5f0c31df00831dfd,0xa1df0791df081df3,0xfe1df0ee1df06601,0xa1df01f1df0f1df0,0x62f1df00f1ff1f35,0xfe01c00fe03f1df6,0xf2e01b2e023fdb00,0x9e02edbae0114f1d,0xb0bbe05e10e056f,0xedb04fe0100664e0,0xedb4e066f4e01c02,0xe08b2e05c1df8e09,0xe002fedb9e1dfdb1,0x1df4e61bce6dbdb3,0x2edbde616607e65f,0xdb0e6581df4e61c6,0xeedbae1dfdb7e69e,0x550cfe0b3af00db6,0x7b1df0ffe00e5ae0,0xb505be0ec1df2e0,0xf7700770e9c5e06e,0xe0b6600891df681d,0xbde0100ee7373772,0xe044f3e0554e02ed,0xdb23fdb00fe05e10,0xde01b2e0c3f0e05e,0x8e013e2664e00b0b,0xce6d4edb3ea1e9b,0xc1df3e01e10e6d6e,0x3b448e013e203e18,0xe06e10e42e03e13e,0x3e193e01e10e4b9,0x44ecf6e0521e02e2,0xe0b996e67e05e0b,0x2e41e054e2ea1df,0xe01e0b4e01b0e090,0xcfae06f1df02fe65,0xe0b11fe09902fe0f,8974988189539845,0xe40e0116fe0915fe,0xfe032e0bab8e0b0,0x3fe65e010fe0b80,0x440afe0b13e04e0b,0x5edb996e0ee0b5e0,0x660afe01b2e090e0,0xe52ebb7f1df0dfe5,0x9f1df228f1df220,0xfef50df1ea82121e,0xe000fe5af1df5504,0xe8bf1df155001e63,0x3e522fe18e52e151,0x7f1df7e4882e41e0,0xe4b2ea6e1de4bde4,0x4b4b8e4cf1dfee40,0xe7d71ebbdf1df1e2,0xdf00443e12e28e02,0xea0e7d1c1c0e1ef1,0xf3e5b0e7b2e20e08,0x24223e02c0e28f1d,0x5ea81e241e23ea82,0x5b2e64fff1df264f,0x4b0ea446e5ba8f5b,0xbb2e13e5b8ebb1e0,0x4e12ea5e5b7b7b1e,0x4228220e00e5b22,0xf1df03e9b702e20e,0xc2e00e2400888e09,0x223e05ea49b9b0e1,16965377]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_5:=[[w8,w2,w0,w29,w3,w6,w4],[w8,wl,w0,wx,w1,w5,w3,w4],[w8,wi,w2,w0,wx,w1,w5,w3,w4],[w8,w2,w0,wx,w1,w3,w6,w4],[w2,w0,wx,w4t,w5,w3,w4],[w2,w0,wx,w2t,w5,w3,w4],[w8,wl,w0,wx,w5,w3,w4],[w8,wc,w0,wx,w5,w3,w4],[w8,w2,w15,w0,wx,w5,w3,w4],[w8,w2,w0,wx,w5,w3,w7,w4],[wt,w8,w2,w0,wx,w5,w3,w4],[w8,wi,w2,w0,wx,w5,w3,w4],[w8,w2,w0,wx,w3,w6,w4],[wl,w2,w0,wx,w5,w3,w4],[w1y,w2,w0,wx,w5,w3,w4],[wc,w2,w0,wx,w5,w3,w4],[w2,w15,w0,wx,w5,w3,w4],[wi,w2,w0,wx,w5,w3,w4],[w2,wn,w0,wx,w5,w3,w4],[wo,w2,w0,wx,w5,w3,w4],[w2,w0,wx,w3,w6,w4],[wj,w2,w0,wx,w3,w4],[w2,w0,wx,w5,w1v,w3,w4],[w2,w0,w2t,w1,w5,w3,w27,w4],[w8,wl,w0,w1,w5,w3,w27,w4],[w8,wc,w0,w1,w5,w3,w27,w4],[w8,w2,w0,w1,w5,w27,w7,w4],[w8,wi,w2,w0,w1,w5,w27,w4],[w8,w2l,w2,w0,w1,w5,w3,w4],[w8,w2,w0,w1,w3,w27,w6,w4],[wl,w2,w0,w1,w5,w3,w27,w4],[wc,w2,w0,w1,w5,w3,w27,w4],[wi,w2,w0,w1,w5,w27,w4],[w2,wn,w0,w1,w5,w3,w27,w4],[wo,w2,w0,w1,w5,w3,w27,w4],[w2,w0,w1,w5,w3,0xffffdddd00000000],[w8,wl,w0,w4t,w1,w5,w3,w4],[w8,wc,w0,w4t,w1,w5,w3,w4],[w8,w2,w0,w1o,w1,w5,w3,w4],[w8,w2,w0,w4t,w1,w5,w7,w4],[w8,w2,w0,w1,w7n,w3,w4],[w57,w2,w0,w1,w5,w3,w7,w4],[wt,w57,w2,w0,w1,w5,w3,w4],[w57,w2,w0,w1,w3,w6,w4],[w8,wl,w0,w2t,w1,w5,w3,w4],[w8,w2,w0,w2t,w1,w3,w6,w4],[w2,w0,w2t,w1,w5,w3,w7,w4],[wt,w2,w0,w2t,w1,w5,w3,w4],[w2,w0,w2t,w1,w3,w6,w4],[w8,w2,w0,w1,w5,w3,w58,w4],[w8,wl,w2,w1,w5,w3,w7,w4],[w8,wl,w2,w0,w1,w3,w6,w4],[w8,wl,w2,w1,w3,w6,w4],[w8,wp,w0,w1,w5,w3,w4],[w8,w4u,w0,w1,w5,w3,w4],[w8,wr,wl,w1,w5,w3,w4],[w8,wl,w0,w16,w1,w5,w3,w4],[w11,w8,wl,w0,w1,w5,w3,w4],[w8,wl,w0,w1,w3,w6,w4],[wj,w8,wl,w0,w1,w3,w4],[w8,wl,w0,w1,w5,w1v,w3,w4],[w37,w8,wl,w0,w1,w5,w3,w4],[w8,w1j,w2,w0,w1,w3,w6,w4],[w8,w2,w0,w1,w3,w2a,w6,w4],[w8,w2,w0,w1,w4p,w3,w4],[w8,wf,ww,w0,w1,w5,w3,w4],[w8,wr,wf,w0,w1,w5,w3,w4],[w8,wf,w15,w0,w1,w5,w3,w4],[w8,wf,w0,w1,w5,w3,w7,w4],[wt,w8,wf,w0,w1,w5,w3,w4],[w8,wi,wf,w0,w1,w5,w3,w4],[w8,wf,wn,w0,w1,w5,w3],[w8,wf,w0,w16,w1,w5,w3,w4],[w11,w8,wf,w0,w1,w5,w3,w4],[w8,wf,w0,w1,w3,w6,w4],[w8,wc,w2,w0,w1,w5,w3,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1980 [0xf1df0e531c5502e5,0xe60e55e1c00e5a,0x1df2e51cae513e50,0x102df22a8f22e1cf,0xe1c1e00e4ce1c5e1,0xe14ebb202dfbbbb2,0xdf1e12e460df03f,0x26e48c8c00e11e46,9008194416155569,0x7b447b7b44040ebb,0x1e51e00e46bf4c2f,0x2f0e14e45e7b2e1c,0x7b447b7b0e1c46ec,0x6e7b0e48e7b6bf7b,0x2df4e70cfe57b3e4,0xfe77bf5e77b7b40,0xb13fe404fe76e531,0xfe40e4b3ea2e41e4,0x2df3e4b444b4b10,0x2df45f554b4b8e46,0x5f4ee45fce53e870,0xbb421e49e45f82e4,0x41ea4e5802df13e4,0xe4de4b03fe41e82e,0x902dfee40e4b3ea5,0xa02df1e24b4b8e4,0x3ebb5e25ea2e7d2e,0x2df7d22bcbbbb44,0x4f64f2e29ea1e7db,0xe7b4227bf226e7b6,0x241e23ea402df223,0xbc7b7b5eac02df1e,0x7bd02df7b7b41e7b,0x2df2244b0ea446e,0x2ebb1ea3e7b8ebbe,0x246ea0e22ea6e5b1,0x9b002e27220e7b32,0x2df23ea7220e33e,0x9b7b7b440e240e2f,0x25ea40e9b012df9b,0x522112df29b2ea0e,0xe7b0e51e1c8cf2e,0x5212df50e7b0e572,0xdf3e5602df0e570e,0xdf2e5312dfae5802,0x2d02df0e2447b902,0xa7b7b412df112df2,0x2df40ea4e45e7b3e,0x45f2e84612dfaa51,0xe3d0e85e52e11f1e,0x1e81e40e4b0e8700,0x45f00fe81e11f0e5,0xe5712df559e11f9e,0xf0e7402df3e81e04,0xe3ee55e73e5ee345,0xb444b4b3e41cfe71,0x4e4b0ecb00fe44b4,0x4b00cbcb00dfe488,0xb4b8e4812dfee41e,0xe74e45f7d7d80e74,0xeabce3fdfd2e45fe,0x7810fe72e301fe71,0x27e71eab02fe340e,0xdf02fe7330afe72e,0x46e0c0efe49e7912,0xe45f8e4770ea0f8e,0xc8e4a12df03fe43,0xe9d8e46e0c7e40c,0xe0c1e42ea0ffe477,0x58cf58e4b12df44b,0x812df775be3712df,0xa12df1e3912df6e3,0x3de51cfe3b12df77,0xdf17fe49e747745e,0xfe70e44e745f4c12,0xfebb9e7eeab0e309,0xf2e61e4b0e32e40b,0xb2e04e45e03e540d,0x400fe2d12df221e4,0x3ebb1ea5e8c9ebb4,0xa9ebb5e4bea7f1df,0xbb1e4b440ea3e40e,0xb3e3c5e7b8f1df4e,0x7b8ea441e23ea2e7,0xb0e7b1e3c0e2441e,0xabab0ebb9f1df5eb,0xb8e2443ea0e01e9b,0xbbb3e81e20e013eb,0x20e85ea1e9bababb,0xe26ea2e9b3ebb12,0x1e7baf1df03e22ea,0x6e22ea2e5b1e03e5,0xe50ea4e7b5ea5b5b,0x5e3d6ebb7b7b1ea0,0x3c222e3d1e03c00,0xe56e08e21e54e24e,0x1e4b5ecb8ebb1e03,0x2ebb2e4b2ecb0e0,0x8ecb9ebb2e02e41e,0x3c9e342e3c1e60e0,0x1e05e35ebb1e030e,0x7fe32ecc0e3006e3,0x3c005ea0f01febb0,0xa0faea3c3c1e03e6,0xd4e21e540df0e0be,0x7e00e62e9d1e08e9,0x302fe51e08e9d8ea,0xe12df22be3deeb9e,0xebb3ea6e21ebb4e2,0xe45ebb3e02e50e17,0x12df1aebb5e07ea0,0xe81e21e00e48e4bf,0xea6e5b402dfbbbb6,0x8bcbc4ea1e811e22,0x7b7b3e23ea5e5b2e,0xb7bfbbbb2c2cbbbb,0x41e23ea1e3c003e9,0x2e55e2022df17ea4,0x5e3c5e1c3356e1c0,0x7e1c13e5000e60e5,0x22df26e1f12df6e5,0x10e49e1c5e10e3c0,0x2c2c0e061e21e00e,0x1b00333e5babab00,0x3e27e01b1b1e03e6,0xdf5b5b2e0122df20,0x604baa0e06e5b222,0xe1663e04e5b7e00e,0xe21e05e5babab002,0xe032e02c2e062e04,0x1e5de0322df00e18,0xe02e10e0222dfae0,0xbadad6e9be0adad0,0xe45e17ea422dfbbb,0x60e47e0ce1440e00,0x12ea602df442e01e,0xd2e13e51e0522df1,0x16e06ea550e041ea,0x8ea8e0a0e02e4b1,0xe03e6335e00ecc2e,0x22df012e0622dfa0,0xe04baa003ea3ecc7,0x4b1ea6e13e64baa7,0xdfe05e16ea7e04b,0xf5e00eadae0822df,0xe00ead3e10e0722d,0x9ee0922df00e102f,0xb0e03e2adad3e02e,0xbe24e03e7b3e09e7,0xf4e7b1e2b1e21e08,0x4b0e0446e7ba22d,0x1e0225e0be279f22,0x5b2e0b22df22e042,0xe60e06e5bc22df5b,0xdf020e03e2e4f221,0xf4e00e25e12e2712,0x18e08e13c0e0a22d,0x445e11e0c22df0be,0xfe004fe5b7f05511,0x11e53e8664e04422,0x2df202df1e5bf1df,0x2df0e5d12df8e570,0xe5422df40e10e5e1,0x2df41e21e9b1ebb4,0x4f22df11e22df4d2,0xe19e2b032df2e2b4,0xe5132df13e4bb121,0x102fe43e15e41ea4,0x1032df4e87e422fe,0xfe14ea2e4460df3e,0x32df1e13e460df1c,0x4e1cebb08f226e12,0x7e15500e12e08d8d,0x9fbbbb6e1cebb1e0,0x1e460df2e16ebbf,0x10e0f5f1132df10e,0x531fe12e2802df2e,0x20f3e5104fe57e15,0xf4ae20fee50e00af,0x28e06ea232df2e20,0xfe10ec0fee205f2,0x4ee12e46e61e0500,0x12e04e11ea18f00e,0xe4224e08e7b4e02e,0xec2f3e03e46e7b0,0x3e22e7b1e07b07b0,0x221e7b1e00e7b0e0,0x20e08e20e02e5bac,0x562e01e5004e7b4e,0x5e3c5e1c3357e82e,0x1c3e83e5000e60e5,0x1c4ea2e12e86e52e,0x2e10e01e0b0e4de,0xb3e13edd0e1ae42e,0xfe6f1d1d6e1005b5,0x4117ea0e14e411e6,0x13e44b4b4ea3e13e,0x2e10e22e143e1441,0xe4aedd6ea68f22,0x7d432df0e1332df0,0xe2eea1b1b22bea1e,0x6f6ea2532df1e241,0x5b5b42022632df2e,0x4b0ea446e5b732df,0x1e13ea5e13edd2e0,0xaea668e24edd7ea,0x12e00e240e0832df,0xb4b2e040e9b932df,0x32df014ea2e24004,0x16fe40e00d6e400a,0xf7e41e22e400fe1d,0x2df3e21e60e4b32d,0xf10e05e25e6ae4c3,0x226e5b1e0be4d32d,0xe65e41e0669e40e0,0x1e54ead3e0bbbb23,0x5e54eade32dfce50,0x2e1ad55f32dfae51,0x2e1a32df22732df2,0x45e11e01eadb32df,80692076801548318,0xa404b22663e0cbcb,0x60142df0bb220a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_6:=[[w8,wc,w2,w0,w1,w3,w6,w4],[w8,0x7777777722222222,w0,w1,w5,w3,w4],[w8,wc,ww,w0,w1,w5,w3,w4],[w8,wr,wc,w0,w1,w5,w3,w4],[w8,wc,w0,w1,w5,w12,w3,w4],[wu,w8,wc,w0,w1,w5,w3,w4],[w8,wc,w15,w0,w1,w5,w3,w4],[w8,wc,w0,w1,w5,w3,w7,w4],[wt,w8,wc,w0,w1,w5,w3,w4],[w8,wi,wc,w0,w1,w5,w3,w4],[w8,wo,wc,w0,w1,w5,w3],[w8,wc,w0,w16,w1,w5,w3,w4],[w11,w8,wc,w0,w1,w5,w3,w4],[w8,wc,w0,w1,w5,w3,w6,w4],[w8,wc,w0,w1,w3,w6,w4],[wj,w8,wc,w0,w1,w3,w4],[w1p,w8,wc,w0,w1,w5,w3,w4],[w8,wc,w0,w1,w5,w1v,w3],[w8,w2,w0,w1,w5,w3,w2n,w4],[w8,w2,ww,w0,w1,w3,w6,w4],[wj,w8,w2,ww,w0,w1,w3,w4],[w8,w4j,w0,w1,w5,w3,w4],[w8,w2,w0,w1,w5,w3,w4r,w4],[w8,wr,w2,w0,w1,w3,w6,w4],[wj,w8,wr,w2,w0,w1,w3,w4],[w8,w5j,w0,w1,w5,w3,w4],[w36,w8,w2,w0,w1,w5,w3,w4],[w8,w2,w0,w1,w5,w3,w3p,w4],[w8,w2,w0,w32,w1,w5,w3,w4],[w8,w38,w2,w0,w5,w3,w4],[w8,w2,w0,w1,w2p,w3,w4],[w8,wz,w0,w1,w5,w3,w7,w4],[w8,w1q,w0,w1,w5,w3,w7,w4],[w8,w1q,w0,w1,w5,w3,w4],[w8,w2,w0,wd,w5,w3,w7,w4],[w8,w2,w0,wd,w5,w3,w4],[w1l,w8,w2,w0,w5,w3,w7,w4],[w8,w2,w0,w1,w5,w7,w6,w4],[w8,w2,w0,w1,w3,w7,w6,w4],[w8,w2,w0,w1,w7,w6,w4],[wj,w8,w2,w0,w1,w3,w7,w4],[w1p,w8,w2,w0,w1,w5,w7,w4],[w8,w2,w0,w1,w5,w3,wm,w7],[w8,w2,w0,w1,w5,w3,wm],[w24,w8,w2,w0,w1,w5,w3,w7],[w8,w7m,w2,w0,w1,w5,w3,w4],[wt,w8,w2,w0,w1,w3,w6,w4],[wt,wj,w8,w2,w0,w1,w3,w4],[w8,w3w,w0,w1,w5,w3,w4],[w8,w2,w0,w1,w2s,w3,w4],[w14,w8,wi,w2,w0,w1,w5,w3,w4],[w8,wi,w2,w0,w1,w5,w6,w4],[w8,wi,w2,w0,w1,w6,w4],[w8,w2,w0,w1,w5,w3,w59,w4],[w8,w2,wn,w0,w1,w3,w6,w4],[w8,w4x,w0,w1,w5,w3,w4],[w8,w2,w0,w1,w5,w3,w6p,w4],[w8,wo,w2,w0,w1,w3,w6,w4],[w8,w2,w0,w1,w6g,w5,w3,w4],[w2,w0,w1,w6g,w5,w3,w4],[w8,w2,w0,w1,w2d,w5,w3,w4],[w8,w2,w0,w1,w2j,w3,w4],[w8,0x2222f2f22222f2f2,w2,w0,w1,w5,w3,w4],[w8,w2,w0,w7y,w1,w5,w3,w4],[w11,w8,w2,w0,w1,w3,w6,w4],[w11,wj,w8,w2,w0,w1,w3,w4],[w8,w2,w0,w1,w6q,w5,w3,w4],[w8,w2,w0,w1,w5,w3,wa3,w4],[w8,w2,w0,w2u,w1,w3,w6,w4],[w2,w0,w1h,w1,w5,w3,w4],[w8,wq,w0,w1,w5,w3,w4],[w8,w19,w2,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 2339 [0x1e0812df444e02e1,0x224e61e0242df114,0x1149e02e4b116e01,0x466142df1ead50e0,0xde109fe43e86001e,0xebb117e410fe13e5,0xdf3e13eddae41e81,0x13e44b4b11001342,0xeaaebb1441aa42e,0xbbb1e45ea8e10e4b,0xcea0e42ea1e46e1b,0xe0b8eaae13e4b3e4,0x4b1ecc1cc117ebb1,0x1e14edd8ecc3e44b,0xd6eac21df1ebb144,0xe1442df000e48ed,0x4b4b2e040e1542df,0xaa4a0dea117ea400,0x2dfabb5ea224ba4b,0xcc742dfa14a0aa64,0xbb2e04b0ea43ea3e,0xb4114b4b1ea1e17e,0x6ea1e09ea5edd6eb,0xdf12e00ea4000e4b,0x2e760df40ecc842,0xf011ea1e00ea4b0e,0xfe40ae41e0942d,0xe4760dfae44b3e45,0x2df7e41e204fe414,0xe4b42df4ebb0e4a4,0x42df10e07ea3ebb8,0x3e4cebb3e0be4c,0xe00e13ebb3e44b4b,0x8e4110e42e03ebb0,0x2e43e4b2e4d42df1,0x44e11e402fe12e4b,0xe00e11e4b440e10e,0xa902df44cf1df440,0xdff42df11e42df2e,79553050348703826,0x252df4b11152df6e,0xdfaa742dfa2e10e5,0xa42df0ead3e1942,0xead760df1e45e11e,0xd02fe41ead352df2,0xe49e4b05fe408e4a,0x17e4bae40e4b3ea1,0x4e1006ea6e4ad7e,0xe4c0f09fe402e40e,0x44e760df452df0cf,0xb0e5b4e760df02fe,0x5b5b9e7b1e64f3b3,0x66075b5b0e7b3e07,0xb342df4e5b10e5b0,0xf0e7b1ebc3e7b5e2,0xe01106605e7b552d,77690261353475602,0x2df7b5e10e7b0e10,0xe7b00fe13c0e7b55,0x2c2c0e41e00e402f,0x3e420f20f8e44e7b,0xe2020f20f3e44e7b,0x2e40ebc7e8652df0,0xf1e13ebc22fe14ea,0xe7b0e13e26e1752d,0x4e22ea1e03e14228,0xe06e1c1e14e7bbe1,0x113ea8e7b0e13e20,0xfe12ea6e7b2e10e2,0x23e02c2204fe7b00,0xdf03ea4e7b0e2c3e,0xdf13e44e7b3e4752,0x5e80e121e42ea232,0xa6e14ee86e5009e5,0x1e7b1e03e5de1c4e,0x3e7b4e20e41e7b00,0xb0edb2e21ea4e7b4,0xe23ea4e7b1e1c1e7,0xdb3e9b220e1c2ea0,0x5b2e7b1e1c4e7b0e,0x9b9b3e7b09b9b75b,0xb7b6ecc6e9b3ecc7,0xc0e144e9b5e1cbc7,0x1df0ebb2e00e11ec,0xa2e7da02df0ebbdf,0xb0e45e201ea4e26e,0xebc4ea4e7dbcbbb,0xe2b3ebc2c2cef1df,0x3c7b7b1e17b7b001,0x2bdebc3e01e6005e,0x32df3e011210e00e,0xe3c9e2b442df0e03,0xe1c001e2b1e01e13,0x5e3c5e1c33b02df6,0xc10e00e2b001e600,0xdf0e0432df2e07e1,0xc3cde1c00fe2b542,0x35e9b1e7b1e01e13,0x5ea84e21e7b1e20e,0x7b41e7b852df7b7b,0xea446e7b952df7b,0xe7b1e20e36e9b44b,0x52df7b7b5ea44e21,0xbb52df7b7b81e7ba,0x52df0eac52df06e7,0xc02df6e8e52df20d,0xe7b220b0e9b0b0b,0xb2ebb4ee812e82ea,0x2df7b7b9e85ea0e9,0x1e0b00062df0bf5,0xae7b162df7b3e20e,0x1f223e7b72251f22,0xf1e2852df1e23ea5,0x7b7b0e64f5eaa52d,0xa362dfa6e7b262df,0x5af20e8d2462df0e,0xb3ebc8bc80ebc00f,0x7b727b7b7279b7b7,0xa1ee6f122df2721e,0xdf25af28d8d622df,0x2df6e5b1ebb8db22,0xb2ebb642dfbbaa63,0xdf7b7b9ebc5ea0e9,0xcc7b7b662df9b562,0xc21e64f2e7b1ea0e,0xb3e02c220e37e9bb,0x1e241e23ea8220e7,0xe7b762df7b7b5ea8,0x3e9b0862df0ea446,0x5b9e7b3e13e7b0e1,0x16e9b3ecc962df5b,0x49e7b2b2b19b9b5e,0x22e7b2b2b7b7b4e1,0x7b0e3c0e7b0e2c3e,0x5b0e3c3e7b3e3c3e,0x52df1e255e22ea2e,0x5e7b0e3c3ea0e5bf,0xa1e7b1c1e7b562df,0xd0eaa62df02e7b1e,0xb44f93f20e10e7ba,0xb11b2fb2fa8f17b7,0x1e7b3c3c33d02df7,0xdf5b1e1b62df2fb2,0x2dfa1e1222df2c62,0x21c22df193f21172,0x2df0e2952df27b11,0x62df0e5bd62df2b5,0xdf142df11732df2e,0xf62df10e3c1e1742,0x2df7b1e1072df0e1,0x7b5e1762df0e7b26,0xdf11172dfa40e7b5,0x72df11372df12272,0xe2c7e9b91f7e7b14,0xe3c3e7b3e3c5e7b0,0x62df1e241e23ea0,0x62df7b7b1e23c1ea,0x4b0ea41ea41e7b6,0xe15e291f4e12e7b,0xe26ecc2e23ea8e7b,0x5d229e7b0ed60df3,0x5d220e7b1e02ea5d,0x2c52df1e2422a2e2,0x41e7b362df7b7b3e,0xbaa5e7b172df7b7b,0xe432e4eb2e402e44,0xe4c0f9e41e00e7b8,0xe4a62dfbe45ea08f,0xb0ee60df3e245ea8,0x220e7b3e61b229e7,0x2d52df1e24b3e21b,0xf1e7b462df7b7b3e,0xe7b272df7b7b862d,0xe02dfbbbb4e03e15,0xb445e00e24e06e5b,0xe02e22e08ea1c0e5,0xe27e191f3e7b3e20,0x7b6e13ea8e7b0e11,0xea4e7b3e203e5b4e,0x4e7b0e2c0e29e5b1,0x8572df22ea0e23ea,0xa2e3c2e9bf02df6e,0xc6e8c5e84ee8121e,0xe02e0b3e3c8e81ec,84995417453891088,0x1e6005e3c5e1c33,0xf1e06ec2f11e0110,0xa6e1842df0e0932d,0x1e01e13c3cde1c4e,0xe3b0014221070df1,0x1419b9b4bbbb3300,0xb9b9b779b0e17e9b,0x19b2e1ab9b9b3e1a,0x9b119b4becc672df,0xe00e15e3c03fe15e,0xf002c2c102df0720,0xdf2912df7112df6b,0x972df872df1e1772,0xc91f3e3c1e01e600,0x1e0111e0a72df3e3,0x2df011b72df21e01,0x942df0e0a32df0c7,0x72df66d72df03fe1,0xb3e09e7b3e00e40e,0x1e40e00e44e03e7,0x7e4f72df3e7b5ea8,0xe00e61e40e0441e0,0xe00e12eaa12df442,4800472361750033,0xe0f72df07e1b32df,0x12e40e10e4be13c0,0x27e423fe102fe43e,0x2e11e48e7b0e03e,0x6eadae49e16e24e,0x2b12df440e03e20e,0x4e10e013e05e12e,0xa42df2e01e23e12e,0xf50df4ebb10e45e1,0x26ea2e43ebcf50df,0x4220e422447ebb4e,0x7b440e3c6ebb228e,0xe0c32df1e01e40e,0xdff50df1ebcb42df,0xeabb241e3c1e0f50,0x50df2ebc4ef50df7,0xe41e3c1ebcf50dff,0xe6005e3c44121bb3,0xbb0e02e42e3c0e01,0xe3c0e03ebc2c2c4e,0x81e241e26ea2e9b3,0x9b3ebc0e63ebb0ea,0xe00e17ea1e9b220e,0xe3c5e1c0ebc6e1c0,0x2f11e011001e6005,0xdf0e0d32df1e06ec,0xe4de1c4ea6e1c42,0x4ebb0e7b1e00e1,0x44ebb4e06e5b0ebc,0xe2000e23e0ce4004,0xebc1e01ebc3e043,0xa81e041e06ea2e9b,0x1e7b7e01e9b5e01e,0x2e02213e00e7b0e0,0x7b3e00e5b0e02e7b,0xe5b1e05e7b1e00e,0x2e07b7b000e5b2e0,0xb0e05e7b60e01e7b,0xe5b6e0227b3e00e7,0x7b3e04e44e7b3e08,0xc3e63ebc664ebb2e,0x61e41e66ea2e40eb,0xe47e61e15e63e18,0x4e02e61e48e7b3e0,0x61e0de47e15e00e4,0x12e04e48e7b5e03e,0x3e12e565e46e7b9e,0x3e1cd42dfbe58e1c,0x962df7b156e1c0bb,0x1c1e1672df170df1,0xe1c3e41e1447e5ee,0x359e80e141143e59,0xe01e61e00e7b8e53,0x7b6e1401fe811e80,0xe03e59e1c4e1007b,0xb20e13e20226e1c1,0x87eaab9b9b1e10ea,0x6ea0e9b1c1c9e10e,1976289]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_7:=[[w8,w2,w0,w1,w5,w3,w10],[w1g,w2,w0,w1,w3,w6,w4],[w8,w2,w0,w1h,w1,w3,w6,w4],[w2,w0,w1h,w1,w3,w6,w4],[w8,wa,w0,w1,w3,w6,w4],[w8,wq,w2,w0,w1,w3,w6,w4],[w8,wq,w0,w1,w3,w6,w4],[w8,w2,wg,w0,w1,w3,w6,w4],[w8,w19,w2,w0,w1,w3,w6,w4],[w37,w8,w2,w0,w1,w3,w6,w4],[w8,w2,w0,w1,w3,w10,w6,w4],[w8,w2,w0,w1,w3,w10,w6],[w2w,w8,w2,w0,w1,w3,w6],[w8,w2,w0,w56,w1,w5,w3,w4],[w2,w0,w1,w5,w3,0xffff222222222222,w4],[w8,w2,w0,w1,w5,w3,w18,w4],[w8,w2,w0,w1,w3,w5s,w4],[w8,w2,w0,w7z,w1,w5,w3,w4],[wl,w2,w0,w1,w58,w6,w4],[wl,w2,w0,w1,w5,w3,wa4],[w2,w0,w1,w58,w6,w4],[w2,w0,w1,w5,w3,wa4],[wl,w2,w0,w1,0xffbbff00ffbbff00,w3,w4],[wl,w2,wa5,w0,w1,w6,w4],[wa6,w2,w0,w1,w3,w6,w4],[w2,w4u,w0,w1,w5,w3,w7,w4],[w2,w4u,w0,w1,w3,w6,w4],[wl,w2,w0,w1n,w1,w5,w3,w4],[wl,w4q,w2,w0,w5,w3,w4],[wl,w2,w0,w1,w3z,w3,w4],[wl,w2,w0,w1,w5,w3,w2o],[wj,wr,wl,w2,w0,w1,w3,w4],[w36,wl,w2,w0,w1,w5,w3,w4],[w2,w3h,w0,w1,w5,w3,w7,w4],[wl,w2,w0,wd,w5,w3,w7,w4],[wl,w2,w0,wd,w5,w3,w4],[w1l,wl,w2,w0,w5,w3,w7,w4],[wl,w2,w0,w1,w3,w7,w6,w4],[wl,w2,w0,w1,w7,w6,w4],[wj,wl,w2,w0,w1,w3,w7,w4],[wl,w2,w0,w1,w5,w3,wm,w7],[wl,w2,w0,w1,w5,w3,wm],[w24,wl,w2,w0,w1,w5,w3,w7],[wl,w2,w0,w1,w2s,w3,w4],[wi,wl,w2,w0,w1,w6,w4],[w2,w0,w1,0xf4f44444f4f44444,w5,w3,w4],[wl,w2,w0,w1,w2d,w5,w3,w4],[wl,w2,w0,w1,w2j,w3,w4],[w2,w7o,w0,w1,w5,w3,w4],[wl,wa,w0,w1,w5,w3,w4],[wl,w2,w0,w1,w5,w3,w10],[w54,w2,w0,w1,w3,w6,w4],[w2,w7o,w0,w1,w3,w6,w4],[wl,wa,w2,w0,w1,w3,w6,w4],[wl,wa,w0,w1,w3,w6,w4],[wl,wq,w0,w1,w3,w6,w4],[wl,w2,w0,w1,w3,w10,w6],[w2w,wl,w2,w0,w1,w3,w6],[w2,w0,w1,w5,w3,0xffff444444444444,w4],[wl,w2,w0,w1,w5,w3,w18,w4],[wl,w2,w1,w5,w3,w18,w4],[wl,w2,w0,w1,w3,w5s,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1665 [0x7b8e43446e1c02e4,0xb008fe419e41e00e,0x59e41c1cee4007b7,0x7b0e53356e1cdb2e,0x40e10e51c55020e,0x42df2e51cae512e5,0x72df22b62df22e1e,0x1c2ea1e1c082df17,0x50e13e1c0ea0e49e,0xfc2fc2f5e1c811df,0x1151e1c53e5b212d,0x51e1c2e10e5522df,0xe1cf42df5b5b1e,0xe51ec2f22872df5b,0x5811df112e5b6603,0xdf1c52e5b7e1c4e1,0xf11e32df52e1c182,0x2df3e1c052df242d,0xdf1c62df7b2e1028,0x82df2e1c972df170,0xdf170df5e1c1e13,0x10482df2e51e7b17,0x170df55ae1c05b1e,0xe1cdb2e5be1c7b11,0xe1c720e7b0e53356,0x40e10e5182df1c56,0xe51c9e514e5822df,0x2d62df22e1582df2,0x1e1c682df1b72df2,0x1c44110e4ae1c1e1,0xb3c2fc2f4e03e12e,0x3e52ec2f223e06e5,0xe01e5b55ae0551e0,0xc0e00e10e5b005b0,0x1e7b0033312df6e1,0xb10e01e6005e1c00,0x152df00e55e01105,0x2df7b2e1782df0e0,0xae1c5e1c72df01e6,0x882df112e1c2e055,0x3412df3e19cfdbdb,0x9e1082df1273373,0x682df12119cf1e14,0x11982df111c1c6e1,0x2df7b6e13c3c10e5,0x26e1c117d7d3e1f6,0xe13e23320e13e202,0xe2113ea382df120,0xe25e140e23c3c5e1,0xb9b3e1072df23e11,0xa3e60e00e61e0119,0x5e7b3e01e48e7b1e,0xe5b0e03e42e5b0e0,0xe00e46003e7b1ea0,0xe10e03e13e077443,0xe00e40e03e10e01,0x2df0011152df1e05,0xfe1352df1e004,0xe10ad4e11e0442e,0x33512df6e1c0e0,0x5e1c001e11e01e7b,0xe0a82df6e011e011,0x2df7b07e1cb82df0,0x9e1c5e1d72df0137,0xe11c0dfead0e41e0,0x633612df6e1c0e60,0x1e6115e1c661e7b6,0xa472dfaa7e1c5e61,0xe24b4bae1ce72dfa,0x13ea8e7b8e1c1e03,0x43eaae7b5e11e22e,0xe41e3c003e3c16fe,0xe46e3cce41e3c08f,0xdf44ebeb0e401e25,0xe3c0e03e3c2e4c12,0xe43e29441b1b0e43,0xea3e0452df1e4821,0xea443ea1e4221e41,0x5e3c3446e1c02e40,0xe41e206fe4104fe4,0x1e03e23e45e3c04f,0x4abab441e60e31e4,0x5ea861e41e66ea1e,0x3fe11b08e1ce65e4,0x6e01cfe12e02e100,0x1fe0de0b1ec0f4e6,0x112fe006fe0bc0f0,0x31e03e36e0a22df0,0xb4040cfe35e11b6e,0xbe3deeb9e35e06e0,0x8e101fe002fe12e0,0x9fe13de00afe19e0,0xfe10e0b08fe17e00,0x11b2e033ae12e00b,0xfe18e03e12e003fe,0x2e600fe25e13e909,0x4e10e00e64e02e9b,0x9b5e1c82df2003e2,0xe03e1de60e00e23e,0xfe17e0be11e07e12,0x2e01e41e2667e917,0xe8c0e01e58e00e9b,0x1fe65e01e9b7e02,0x9fe0ee518fe06e5,0x101fe501fe002fe1,0xe001fe0b4ce00efe,0xd12fe05e0bee501f,0x3e19e03e20e4ae3,0x1e3d02e1232df17e,0xf3e3d5e2001e3d55,0x22ae3d0e25e11e20,0xd00fe20e13e23e17,0x3d664e8c661e0be3,0xe82df1e3dd82df3d,0x215e3df82df3d3d,0xe20192df622092df,0x778cd82df229e3d1,0xd292df3d3d1e6de2,0x92df622392df06e3,0x11f3e8d00f8d8d04,0xe8dab0e8d70e8d2e,0xe8d70e8d700e3d0,0x8db22df2e8dc82df,0xfde8d4e02e9b1ebb,0xf9b592df3d3d9e11,0x8d3e3d1e02e1692d,0x24e0e82df3e25e9b,0x21e60e06e3d1e19e,0xc221b002e3d5e11e,0xe10e03e8c8e27e1a,0xe19b9b4e1592df26,0x2dfae144f5e11e05,0x1c22df03fe14aff8,0x92dfae10ce12e22e,0x3d7e1792df01fe12,0xacac6e03e9b0e17e,0xe0692df2009e24e0,0x9e3d1e21e60e0223,0x21e0ae2092df22e0,0x92df3d3d2e0392df,0x1ec0f2e00e65e3d7,0xfe0bc0f01fe0de0b,0xd1e2004e612fe006,0xd3dbe2192df229e3,0x2e05e3d5e1492df3,0x9e08e101fe002fe1,0xe13e026fae00afe1,0xe100cfe10e04e103,0x2e00e11f0bfe017f,0xf01fe01e10e3d113,0xe00b0b0e18e01e11,0xb7e02e1ac7ebb0cf,0xbb1e12e11f1e09eb,0xfe002fe13e09e1bb,0x7e00afe19e06e101,0xe16e0de102e13141,0x1afe18e470df303f,0x11e5111e03e470df,0xe1700e3d4e11e58e,0xe03e510fe1ce501f,0xb6e101fe002fe16,0x32e02c3e117fe0de,0xe003fe11b2e032e0,0xe0b16fe1892df13,0x2e28e102e13137e1,0xb04fe1992df102e1,0xdf1cfe1331e11b1,0xdb227e1470df47,0xe090f000e35e1db,0xe0a92df02de100e1,0x23e0227e00e20e18,0xf1e133ce1db2e12e,0xfe1892df0e190f90,0xfe11e01e2b92df08,0xe14e032e07e15512,0x92df7e1c1f2e033a,0xb12fe13e06e18e09,0xe033ae12e06e10e0,0x6e02e1003fe1e2f2,0xbfe10e60b0b16fe1,0xe11b2e633ae10e60,0xb160afe12e62e16a,0x60e02e494e014fe0,0x24e039e09e0b0dfe,0xe00ec0f42e26e11e,0x66e06e14e23e01b0,0x404fe03ec0f5e17e,0x4e69e05e0b23fe04,0x2e101fe0b5e09e1,0x8e0b07fe102fe]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_8:=[[w2,w0,w5a,w1,w3,w6,w4],[wj,w2,w0,w5a,w1,w3,w4],[w80,w2,w0,w1,w3,w6,w4],[wj,w80,w2,w0,w1,w3,w4],[0x3333202033332020,w2,w0,w1,w5,w3,w4],[wa7,w2,w0,w1,w3,w6,w4],[wi,w1z,w2,w0,w1,w6,w4],[w1z,w2,w0,w1,w5,w3,w18,w4],[w6o,w1z,w2,w0,w1,w5,w3,w4],[w2,w15,w0,w4v,w1,w5,w3,w4],[wi,w2,w0,w4v,w1,w5,w3,w4],[w2,w0,0xdcdc0000dcdc0000,w4v,w1,w5,w3,w4],[w2,w0,w4v,w1,w3,w6,w4],[wj,w2,w0,w4v,w1,w3,w4],[w81,w2,w0,w1,w3,w6,w4],[wj,w81,w2,w0,w1,w3,w4],[0x3333101033331010,w2,w0,w1,w5,w3,w4],[w2,wa8,w0,w1,w3,w6,w4],[w1j,w2,w0,w1n,w1,w5,w3,w4],[w82,w1j,w2,w0,w1,w5,w3,w4],[w2,w0,0xdcdc5050dcdc5050,w1,w5,w3,w4],[0x7373505073735050,w2,w0,w1,w5,w3,w4],[wi,w1j,w2,w0,w1,w6,w4],[w2,w0,0xdcdcdcdc50505050,w1,w5,w3,w4],[0x7373737350505050,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,0xffff505050505050,w4],[w1j,w2,w0,w1,w5,w3,w18,w4],[w6o,w1j,w2,w0,w1,w5,w3,w4],[w5b,wi,w2,w0,w1,w5,w3,w4],[w2,w0,0xccccffeeccccffee,w1,w5,w3,w4],[w2,w0,w1,w5,w21,w3,w18,w4],[wi,w2,w0,wa9,w1,w5,w3,w4],[0x3333002233330022,w2,w0,w1,w5,w3,w4],[w22,w2,w0,w1o,w1,w5,w3,w4],[w2,w0,0xccee00aaccee00aa,w1,w5,w3,w4],[0x33bb00aa33bb00aa,w2,w0,w1,w5,w3,w4],[w2,w0,0xcceeccee00aa00aa,w1,w5,w3,w4],[0x33bb33bb00aa00aa,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,0xffff00aa00aa00aa,w4],[w22,w2,w0,w1,w5,w3,w18,w4],[w2,w0,w1,w5,w3,w2o],[wc,w2,w0,w1n,w1,w5,w3,w4],[w2,ww,w0,w1n,w1,w5,w3,w4],[wr,w2,w0,w1n,w1,w5,w3,w4],[w2,w0,w1n,w1,w5,w12,w3,w4],[wu,w2,w0,w1n,w1,w5,w3,w4],[w2,wn,w0,w1n,w1,w5,w3,w4],[wo,w2,w0,w1n,w1,w5,w3,w4],[w2,w0,w7p,w1n,w1,w5,w3,w4],[w9j,w2,w0,w1n,w1,w5,w3,w4],[w2,w0,w1n,w1,w5,w9k,w3,w4],[0xee00cc00ee00cc,w2,w0,w1n,w1,w5,w3,w4],[w2,w0,w3u,w1n,w1,w5,w3,w4],[w2,w0,w3u,w1n,w1,w5,w3],[w2,w0,w3u,w1,w5,w3],[4008627404,w2,w0,w1n,w1,w5,w3],[0x1111333300000000,w2,w0,w1n,w1,w5,w3,w4],[w14,w2,w0,w1n,w1,w5,w3,w4],[w2,w0,w1n,w2u,w1,w5,w3,w4],[w3b,w2,w0,w1n,w1,w5,w3,w4],[w82,wc,w2,w0,w1,w5,w3,w4],[w4q,wc,w2,w0,w5,w3,w4],[w4q,w2,wn,w0,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1250 [0x10ae32e02e305fe0,0x6fe304fe006fe35e,0xfe32afe00bfe51,0x8fe1ae002fe11b00,0xe834fe08e517fe31,0xfe706fe806fe701f,0xe00afe700778e016,0xee07e70e38e03e7a,0xe00e15e73e309fe7,0x1fe79e0ce72e0770,0x5e74e0b0e202e21,0xeeb1b1b2e00e40e,0xe10e61e0de702fe0,0xe100e27e0ee42e01,0x440033be2be0be71,0x45f4e27e70eab5e3,0x4008e35e201fe72e,0x4e277be00eab5e34,0xf7e71e35e70e00e7,0xe43308febb00c92d,0x75e31e0778e45e31,0x35e1c1e1022022ae,0xf2e30e1c2e34e07e,0xe31e1c4e35e1c92d,0xe426fe31e01e600d,0x44e35ea0e44e309f,0xe00e17e39e44e32e,0xfe11b1b102fe3510,0xe313fe17e34e1000,0xf0efe4ee37e417f,0xeab00fe304fe05e2,0x3fe016fe70efe08,0x310fe700661e07e7,0x1e00bfe70e03e70e,0xe00e40e00e40044,0x41e72e0702fe05e4,0xe02e41e17e75e05e,0x71e1449e05e41e76,0xe30ffe06e76ebbbe,0x26fe71e2cae03e46,0xfe012fe40bfe38e0,0xc92df1e0ae70e31e,0xcae79e001fe710e0,0xe0c0dfe002fe73ef,0xee05e0b01fe03e46,0xfe004fe10dfe03e4,94545347028705559,0x1e02afe72e01e44e,0xe00e45e05e40044,0x1e09e76e07700fe4,0xe02e41e10e69ea1f,0x71e1449e05e41e76,0x9e32e73e07ebbbe,0xe04777e19e06e37e,0x70dfe5001e12e9b7,0x6fe7ae31eab0bfe,0x2e01e1ee48e0fcfc,0xe00e40e00e405fe7,0xb7701fe35e20e6b,0x79e10e73e14e24e1,0xe0b0e7224e11e33e,0x25e78eab01fe3420,0xafe70eab02fe72e,0xb0e20b2e28e7fcfc,0xe0b0e70e0b0e70b0,0x75e0b3e7be9b5e75,0x7ab19fe10dfe0bbe,0xb0b05fe36e0b18fe,0x8fe70cfe0bde7ab0,0xe10ffe48e0bfcfc0,0x105fe0b110b0b1af,0x4404fe18e4117e41,0x406fe113fe0b4411,0x15fe71e0b6e71efe,0xe10b2e202fe74e9,0xb0e10e0b5e74e0b,0x73e2ce40e91b1b2e,0xe50e11e43e12e47e,0x1e0be3deeb9e302f,0xe4b0e00e4b004b4b,0xe45e06e44b4b0e00,0x5e06e4be61e40e01,0xc03b3b0e404045e6,0x3e70e2cde71e0772,0xebebd92df8e71e2c,0x8e2be77e2c5e26e7,0xe7ebaa5e71e2c6e7,0xe75e9be92df29e58,0xe793ea9e51e71e55,0xae7be9bbe76e503f,0xe04e79cccc1e70e5,0xe41b1b8ea5e43e7a,0x4ae1b3e25e1b5e06,0xb5e05e4aa01fe06e,0x72c01e3b400e43e1,0xe2cbe7003e73e2c7,0x70a2df0f92df8e71,0x71b1bae71e03e26e,0xe2c2e7ae21a2df7,0x9e58e72a2dfaa5e7,0xe55e743e2e92df2,0xe73a2df3ea0e41e7,0xe501b0e74a2df01f,0xe70e59e79e9bbe78,0xce04e75a2dfcccc1,0x770ea1e1b0ea8e1b,0x7e07e1b1e46e05e4,0x442e0422440e01e4,0x1b3e5d2e43e04400,0xe5d2e9b00d92df3e,0xf92df0e06e41e1b3,0x442a2df21e00a2df,0xd445a2df9b3a2df2,0xe0b4047e5d1e45e5,0x1e5d1e94eeb4e5da,0x5dbe1b3e5d02feeb,0xb224b224b4b9e75d,0xe62e9b3e64b4b664,0xe6773e1b2e9b6673,0x1b4b4b1e74b4b771,0x42e73e21e1b7e75e,0x5e01e4de05d2e05e,0x40e7442271e42e1b,0xe78e45e73e40e70e,0xae09e71e48e71e43,0x71e0ce73e65e03e6,0xb0ecc4b4b3e004fe,0xb4b0e00e4b0e04b4,0x7e71e05e7de09e74,0x6e6ae45e02e4b1e1,0x2e46e09e14b4b4e0,0x4b004b4b17fe03e6,0xfe06e603fe4be07e,0xb1e45e06e40e4b39,15599585]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_9:=[[wo,w4q,w2,w0,w5,w3,w4],[wc,w2,w0,w1,w3z,w3,w4],[w2,wn,w0,w1,w3z,w3,w4],[wo,w2,w0,w1,w3z,w3,w4],[w7q,w2,w0,w1,w5,w4],[w2,w0,0xeaeac0c0eaeac0c0,w1,w5,w3,w4],[w2,0xbaba3030baba3030,w0,w1,w5,w3,w4],[0x5544ffcc5544ffcc,w2,w0,w1,w5,w3,w4],[w5j,w1m,w0,w1,w5,w3,w4],[w2,0xaaee00ccaaee00cc,w0,w1,w5,w3,w4],[w1m,w4z,w0,w1,w5,w3,w4],[w2,w0,0xeeeeccccaaaa0000,w1,w5,w3,w4],[w2,0xbbbb3333aaaa0000,w0,w1,w5,w3,w4],[w1m,w5i,w0,w1,w5,w3,w4],[w1m,waa,w0,w1,w5,w3,w4],[wf,w2,w3x,w0,w1,w5,w3,w4],[w2l,wf,w2,w0,w1,w5,w3,w4],[w2l,w2,w3x,w0,w1,w5,w3,w4],[w2,w3x,w0,w1,w5,w3,w5t,w4],[w2,w3x,w0,w1,w3,w6,w4],[wj,w2,w3x,w0,w1,w3,w4],[w2l,w2,w0,w1,w5,w3,w5t,w4],[0x3333222200000000,w2l,w2,w0,w1,w5,w3,w4],[w2l,w2,w0,0xccccdddd00000000,w1,w5,w3,w4],[w2l,w2,wn,w0,w1,w5,w3,w4],[w2l,wo,w2,w0,w1,w5,w3,w4],[w2l,w2,w0,w1,w3,w6,w4],[wj,w2l,w2,w0,w1,w3,w4],[0x33332222ffffaaaa,w2,w0,w1,w5,w3,w4],[w2,0xcccc8888ffffaaaa,w0,w1,w5,w3,w4],[w2,w0,w1,w3,w5t,w6,w4],[w2,w0,w1,w5,w3,0xffffeeeecccccccc,w4],[w2,w0,0xccccddddcccccccc,w1,w5,w3,w4],[w2,w0,w3n,w1,w5,w3,w83],[w2,w0,w3n,w1,w5,w3,w2o],[w2,0xcc00ee00cc00ee00,w0,w3n,w1,w3,w4],[0xcc00ee00cc00ee,w2,w0,w3n,w1,w3,w4],[w2,w0,w3n,w1,w3,w6,w4],[wj,w2,w0,w3n,w1,w3,w4],[w2,w4i,w0,w1,w5,w3,w83],[w2,w4i,w0,w1,w5,w3,w2o],[w2,w4i,w0,w1,w3,w6,w4],[wj,w2,w4i,w0,w1,w3,w4],[w2,w0,0xcccceeeecccccccc,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w6h,w4],[w2,w0,w1,w3,w2o,w6,w4],[w2,w0,w1,w5,w3,w2o,w6h],[0x8888cccccccc,w2,w0,w1,w5,w3,w2o],[w2,w0,w1,w3,w2o,w6],[wj,w2,w0,w1,w3,w2o],[w2,w0,0xcccceeee0000aaaa,w1,w5,w3,w4],[0x3333bbbb0000aaaa,w2,w0,w1,w5,w3,w4],[wf,w2,w0,w1o,w1,w5,w3,w4],[w2,ww,w0,w1o,w1,w5,w3,w4],[wr,w2,w0,w1o,w1,w5,w3,w4],[w2,w0,w1o,w1,w5,w12,w3,w4],[wu,w2,w0,w1o,w1,w5,w3,w4],[w2,wn,w0,w1o,w1,w5,w3,w4],[wo,w2,w0,w1o,w1,w5,w3,w4],[w2,w0,w6i,w1o,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 988 [0xcfe06e40e4b00fe0,0x4b3e0de1b6e01e41,0x9e000fe44b4b004b,0x5e605fe06e60dfe4,0xfe19e002fe110fe4,0xfe000fe19e09e40d,0xfbe009fe105fe401,0x1e52e07a2df06a2d,0xe46601e502fe81e0,0x2cde70e2c7e3040b,0x24fe71e2c00fe77e,0xfe7ae2c9e09e15e3,0x7de502fe706fe10c,0x702fe502fe71e58e,0xae7de012fe70e52e,0x20fe71e3ae7e92df,0x7fe7ab00fe714fe5,0xe37e715e010fe750,0xffe028fe702fe01,0x2fe48e1b5e42e1b,0xe004fe12bfe0be5d,0x6e307fe00cfe101f,0x1e3ee427fe701fe0,0xe63e027fe701fe0,0xd8e09e10e60e10e0,0xe68e08e0b3e11e7,0xbe0b4220e03e60e0,0xb2e60e2664e06e6,0xbe80e68e0225e02e,0xfe35ebb6605e3,0x64e004fe0b1e2066,0xe23e63e01e61e03e,0x1e1511eac01fe31,0xac2e301fe17e34e1,0x3fe12eac05fe10e,0x20f7d7d1eac17fe3,0xfde3ce00e20f01e,0xe01e17e3000e60e2,0xe61e03e64e0be0b9,0x601fe31e23e6de01,0xe9bce06e0b63e20e,0xe27e054f54f2ea2,0xe54f5e05e0b65ebb,0x6e05e0b2e8c9ebb0,0x4f5e05e0b0e63ebb,0xa2e0b5e8ccebb1e5,0x114eaee0b6e54f7e,0xe9b8e05e0b225e0,0x3e3c9e3123e3c4ea,0x22022001e6009e3,0xc9e31e05e30e3c3e,0x31e3cce31ea2e8c3,8975597929501438,0xe3ae022022001e60,0xe54f0e602fe02ea7,0xe06e8c15fe0ee0b1,0xcfe1ee008fe12af,0xe00e39e02e30dfe0,0xefe61e01e301e61,0xe61e9b10fe606fe3,0x9ce68e90cfe64e92,0xeeb7e313fe81e61e,0xfe5be302feebde3b,0xae32eabde0be30f,0xe32eabde0de331fe,0xab0e312fe510fe0a,0xfe003feab8a2df6e,0xe316fe00eab7e316,0xbe32e02e32ffe09,0xf2f001b03fe02e8c,0xbfe306fe05e3f2f,0xe00bfe5ae39a2df0,0xfe106fe30ffe520f,0x6fe30ffe512fe000,0x6fe125fe07e39e00,0x2e005fe11b002e30,0xbfe517fe303fe1,0x3ce6be30ffe520fe,0xeeb0efe4b10fe6ce,0xb4e4b4e92e21e9b1,0xde4baa2df4b4bdee,0xfe01e4b8e932e4b0,0xdf1e00e3be02e305,0x1e60e01e30010aa2,0xefe4b0afe313fe0,0x4b1e91e21e9b1eeb,0xa2df4b4b04feeb1e,0xe4b32e4b002fe4bb,0xe4b8eeb52e4b60f5,0xeeb09fe4b00e4b38,0xb4bbeeb1e4b6e8c1,0x5054b4b8e9ca2df4,0x30e001f01f0e34e0,0xca2dfba2df001fce,0x1e95e3de522fe30,0x6e66e41e00ffe49e,0xe40ffe037e002fe4,0x111fe439e004fe18,0x660e262e27e008fe,0x6e5b3e60e00e60e0,0x225e03e5b44e21e0,0xe83e65e06e0b0c0c,0xe71e84e72ebbde7e,0x4e7aebbbe700fe8d,0xda2df5e200fe71e8,0x9b1123e75e9b81e2,0x3e52f1e752f52f0e,0x70b5e9b06fe73e0b,0xe71bbbb3e7be9bbe,0xb77debb7e70e52f3,0xe0b0c0c2ea8e05e0,0xb7e1b5e24e06e1b6,0xb0c0c0ea03fe06e0,0x7febb3e1b5e06e0,0xbfe73e8be71e0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_10:=[[w2,w0,w6i,w1o,w5,w3,w4],[0xd0d0c0c0d0d0c0c,w2,w0,w1o,w5,w3,w4],[0x2020303020203030,w2,w0,w1o,w1,w5,w3,w4],[w2,w0,w1o,w1,w5,0xffddffccffddffcc,w3,w4],[0xdd00cc00dd00cc,w2,w0,w1o,w1,w5,w3,w4],[w2,w0,w9l,w1o,w1,w5,w3,w4],[w9m,w2,w0,w1o,w1,w5,w3,w4],[w14,w2,w0,w1o,w1,w5,w3,w4],[w2,w0,w1o,w2u,w1,w5,w3,w4],[w3b,w2,w0,w1o,w1,w5,w3,w4],[w6u,wf,w2,w0,w1,w5,w3,w4],[wf,w2,w0,w1,w4p,w3,w4],[w2,wn,w0,w1,w4p,w3,w4],[wo,w2,w0,w1,w4p,w3,w4],[w2,w0,0xd5d5c0c0d5d5c0c0,w1,w5,w3,w4],[0x7575303075753030,w2,w0,w1,w5,w3,w4],[0xaa88ffccaa88ffcc,w2,w0,w1,w5,w3,w4],[w1y,w30,w0,w1,w5,w3,w4],[0x55dd00cc55dd00cc,w2,w0,w1,w5,w3,w4],[w1y,w3o,w0,w1,w5,w3,w4],[w2,w0,0xddddcccc55550000,w1,w5,w3,w4],[0x7777333355550000,w2,w0,w1,w5,w3,w4],[w1y,w4k,w0,w1,w5,w3,w4],[w1y,wab,w0,w1,w5,w3,w4],[w1y,w2,w0,w6n,w1,w5,w3,w4],[w1y,w2,wac,w0,w1,w5,w3,w4],[wc,w2,w0,w1c,w1,w5,w3],[w2,ww,w0,w1c,w1,w5,w3,w4],[wr,w2,w0,w1c,w1,w5,w3,w4],[w2,w0,w1c,w1,w5,w12,w3,w4],[wu,w2,w0,w1c,w1,w5,w3,w4],[w2,w0,w1c,w1,w5,w3,w7,w4],[w2,w1c,w1,w5,w3,w7,w4],[wt,w2,w0,w1c,w1,w5,w3,w4],[wt,w2,w1c,w1,w5,w3,w4],[w2,wn,w0,w1c,w1,w5,w3],[0xee00ee00cc00cc,w2,w0,w1c,w1,w5,w3,w4],[w14,w2,w0,w1c,w1,w5,w3,w4],[w2,w0,w1c,w1,w5,w3,w6,w4],[w2,w0,w1c,w1,w3,w6,w4],[wj,w2,w0,w1c,w1,w3,w4],[w35,w2,w1,w5,w3,w7,w4],[w35,w2,w0,w1,w3,w6,w4],[wj,w35,w2,w0,w1,w3,w4],[0x3333222233330000,w2,w0,w1,w5,w3,w4],[wf,w2,w0,w9h,w1,w5,w3,w4],[0x8888cccc0000cccc,wf,w2,w0,w1,w5,w3,w4],[wf,w2,w0,w1,0xff55ff00ffffff00,w3,w4],[w33,wf,w2,w0,w1,w5,w3],[wc,wf,w2,w0,w1,w5,w3,w7],[wt,wc,wf,w2,w0,w1,w5,w3],[wc,wf,w2,w0,w1,w3,w6],[w2,w0,0xeaeaeaeac0c0c0c0,w1,w5,w3,w4],[wf,w0,w3f,w1,w5,w3,w4],[wf,w2,w0,w1,w5,w3,w2n,w4],[wf,w2,ww,w0,w1,w3,w6,w4],[wj,wf,w2,ww,w0,w1,w3,w4],[w2,0xbabababa30303030,w0,w1,w5,w3,w4],[wf,w2,w0,w1,w5,w3,w4r,w4],[wr,wf,w2,w0,w1,w3,w6,w4],[wj,wr,wf,w2,w0,w1,w3,w4],[0x55445544ffccffcc,w2,w0,w1,w5,w3,w4],[w36,wf,w2,w0,w1,w5,w3,w4],[w2,0xaaeeaaee00cc00cc,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1363 [0x7b7bed2ebb822822,0x73ebb776e5b88bc2,0x1e81ea3e51f1e9b7,0x1f7b7b1e77b7b9e7,0x2df21e7ea2dfa5e5,0x51f7e85e73e51ffa,0x3e2c1e9b17fe851f,0x2c0b0b19b1242ecc,0xb2e2c0e01e6005e,0x9e751f777e80e02e,0xf5e2be70e80e78e2,0x3e70b3e281e2da2d,0xe0b1e752f0e9b112,0x9e781e70b2df7e70,0x7aebbae77b7b7e9b,0x70e52f2e71bbbb2e,0xe0b772ea01febb7e,0x1b6e0bea2df03ea5,0x88002e73e24e05e,0x22be06e5b1b2df0,0x2e1b5e06e0bfa2df,0xe0b0e70e0b777ebb,0x75e0b2e7aebb5e73,0x73e63e01e6cebbde,0xcc2e008fe75e0b4e,0xe74bcc1e04b2002e,0xe1be75e0b1e77e09,0x8e08e14225e02e61,0xe04e22e15e09e166,0x59e07e0b7e600663,0x3fe65e002fe0b8e,0xe19e002fe119fe0b,0xfe000fe104fe00df,0xe0b09fe105fe0b01,0xe73e51fde719fe89,0xfe806fe706fe824f,0xec70df5e314fe706,0x2fe71ec70dfae73,0x70ec70df02fe72e2,0xe7da2df220e312fe,0xe5ae7de55e71e38,0xe0b1e52f5e312fe7,0xbde7ab9e78774e31,0x52f01fe71e52f5eb,0x79e312e70e310fe7,0xdfe020fe700fe57e,0xb01fe05e0b2e1b0,0x7fe004fe122fe05e,0x1e3ee0b7e00cfe11,0xb20fe700fe0b7e7,0x227fe701fe01e3ce,0x4b6e31222e4b005e,0xf4b3e002fe74e3de,0xe16ebb0e11e02b2d,0x1d7e67e7ee3de4b0,0x500fe6dc5e63b2df,0x61e9b3eeb00fe63e,0xeeb4e64e10e020fe,0xe10ec6f6e1660e12,0xeb5e22e61e1d3e61,0x1ae20eeb6e63e17e,0x3e65e10ec6f4ea0e,0x3fe9b0e63e1ebeb,0x93ea9e51e11e56e1,0x6e50611994ea7e19,0xb5de9b2ecc19b4e1,0x11e1d0ecc337ae19,0xf0e22e9b1e6ee9b1,0xb6e65b2df2ea4b2d,0x650e230e61b1b2e9,0xdf22e6a3f662e01e,0xe9b7b2df612e66b2,0xe61b1b21fe691ea3,0x9b2df7e68b2df02f,0xf665ecc1e6ab2df6,0x23e6bb2df2e04b2d,0x6e10eddce66e105e,0xe16e61d1ea4b2df6,0xdf007e61e1d3e61,0x39fe64b2df6ee7,0x6e40e11e1d44e1d6,0xfeeb4dcb2df993e6,0x60e1d5b2df3e1d01,0x5eeb00e6001e9b1e,0xfe68e50e9db2df99,0xe6996e6ae12e9b06,0x400fe64e42e65e18,0x1e10ec6f6e16610e,0xe6de51e64e1443e6,0xbe19b2df61e10e51,0x1eb2df15e63e10e5,0x5e60e5ae6992e63e,0x8e6fb2df09fe62e9,0xab2df67b2df3e600,0x5fe6db2df2e11e6,0xe6c3f2e61e10c2df,0x1e61c2df1e09903f,0x98e60010fe606fe5,94547136142632478,0x617e62c2df10fe60,0x3e12e9b1e63c2df,0xe11bce6994c2df2e,0xe1603fe11b2e633c,0xfe13c2df6de12e63,0xce606fe56e10e909,0xafe6be50cfe61e5,0x7e30efe007fe37e0,0xe0660e262e20cfe0,0x1f6e5b3e60e00e60,0xc0c225e04e201f0,0x1e13e60e06e5b2e0,0x68e08e14225e02e6,0x3e04e21e14e09e16,0xe5ce04e8b7e60066,0xb03fe64e02e1de08,0x1d1e83e4b4ebd6e8,0xe4b3b2df1d3e4bde,0xe1dce4b2e8080dfe,0xe4b5c2df4b4b5e89,0x2e64b23e0222e1b0,0x6c2df208e20e67e0,0x5e5b7c2df5b5b2e0,0xe5b4ebb4225e06e6,0xe04e1b9e20e66e12,0xe68c2dfae05c2df2,0x2df4e0ce52e6ee04,0x225b5b9c2df0e07c,0x2e18eeb0dfe646e0,0xe61e148e60eeb1e6,0x6e1408fe62e01af,0xc1e6060e01cfe64e,0xe5b3e63e5cbe72c2,0xc4e71e011771e05,0x3e09e7ac2df0e71e,0x14e08e78e10e00e6,0x2df2e70e03e71e15,0x607fe700fe11e0ac,0xc1e6060e20f0e01e,0x6e400e44e04e72c2,0xe07e1ce6020e07e7,0xe609fe1de603fe19,0x23e62e15e0be102f,0xe02e6ce7ce10e03e,0x5e74e13e066ae76,0x5fe75e11e23e10e,0xe23e0666e76e02e6,0x50e6000e22e47e01,0xfe502fe6de61fde,0xe71e5c0ffe66e10,0xe703e74e20e40e5c,0xe2720e79e5c2e29,0x16fe5220e8b4e211,0x1e62e102fe6de61f,184443113]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_11:=[[wf,w4z,w0,w1,w5,w3,w4],[wf,w2,w0,w1,w5,w3,w3p,w4],[w2,w0,0xeeeeaaaacccc0000,w1,w5,w3,w4],[wf,w0,w6l,w1,w5,w3,w4],[w38,wf,w2,w0,w5,w3,w4],[wf,w2,w0,w1,w2p,w3,w4],[wf,w2,w15,w0,w1,w5,w7,w4],[w46,w2,w0,w1,w5,w3,w7,w4],[w47,w2,w0,w1,w5,w3,w7,w4],[w47,w2,w0,w1,w5,w3,w4],[wt,wf,w2,w0,w1,w5,w7,w4],[wf,w2,wn,w0,w1,w5,w3,w7],[wf,w2,w0,wd,w5,w3,w7,w4],[wf,w2,w0,wd,w5,w3,w4],[w1l,wf,w2,w0,w5,w3,w7,w4],[wf,w2,w0,w1,w5,w7,w6,w4],[wf,w2,w0,w1,w3,w7,w6,w4],[wf,w2,w0,w1,w7,w6,w4],[wj,wf,w2,w0,w1,w3,w7,w4],[w1p,wf,w2,w0,w1,w5,w7,w4],[wf,w2,w0,w1,w5,w3,wm,w7],[wt,w2,wad,w0,w1,w5,w3,w4],[w2,wad,w0,w1,w5,w3,w4],[wt,0xaaaa222200000000,w2,w0,w1,w5,w3,w4],[wt,wf,w4c,w0,w1,w5,w3,w4],[wf,w4c,w0,w1,w5,w3,w4],[wt,w3v,wf,w0,w1,w5,w3,w4],[wt,wi,wf,w2,w0,w1,w5,w4],[wt,wf,w2,w0,w1,w3,w6,w4],[wt,wj,wf,w2,w0,w1,w3,w4],[w2,w9i,w0,w1,w5,w3,w4],[wf,w2,w0,w1,w2s,w3,w4],[wi,wf,w2,w0,w1,w5,w6,w4],[wi,wf,w2,w0,w1,w6,w4],[wf,w2,wn,w0,w1,w3,w6],[wf,w5i,w0,w1,w5,w3,w4],[w2,w0,w1,0xfafaaaaaf0f00000,w5,w3,w4],[wf,w0,w1,wae,w5,w3,w4],[wf,w2,w0,w1,w2d,w5,w3,w4],[w6k,wf,w2,w0,w1,w5,w3,w4],[wf,w2,w0,w1,w2j,w3,w4],[w3a,w2,w0,w1,w5,w3,w4],[wq,wf,w0,w1,w5,w3,w4],[wf,w2,wg,w0,w1,w5,w3,w4],[w19,wf,w2,w0,w1,w5,w3,w4],[w2x,w2,w0,w1,w3,w6,w4],[w3a,w2,w0,w1,w3,w6,w4],[wa,wf,w0,w1,w3,w6,w4],[wq,wf,w0,w1,w3,w6,w4],[wf,w2,wg,w0,w1,w3,w6,w4],[w19,wf,w2,w0,w1,w3,w6,w4],[wf,w2,w0,w1,w3,w10,w6],[wf,w2,w0,w56,w1,w5,w3,w4],[wf,w2,w84,w0,w1,w5,w3,w4],[wc,w2,w0,w1a,w1,w5,w3,w7,w4],[0xdddd0000cccc,wc,w2,w0,w1,w5,w3,w4],[wc,w2,w0,w1a,w1,w3,w6,w4],[w2,ww,w0,w1a,w1,w5,w3,w4],[wr,w2,w0,w1a,w1,w5,w3,w4],[w2,w0,w1a,w1,w5,w12,w3,w4],[wu,w2,w0,w1a,w1,w5,w3,w4],[w2,w15,w0,w1a,w1,w5,w3,w4],[w2,w0,w1a,w1,w5,w3,w7,w4],[wt,w2,w0,w1a,w1,w5,w3,w4],[wi,w2,w0,w1a,w1,w5,w3,w4],[w2,w0,w9q,w1a,w1,w5,w3,w4],[w2,w0,0xdddd0000cccc0000,w1a,w1,w5,w3,w4],[0xdddd0000cccc,w2,w0,w1a,w1,w5,w3,w4],[w14,w2,w0,w1a,w1,w5,w3,w4],[w2,w0,w1a,w16,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1950 [0xafe0b44ce06e65e0,0xbe74e9b0afe65e00,0x116e9b79b0e73e5c,0x4e75e61f0c778e9b,0x12e01e60ffe04e70,0xfe60e1008e66e02e,0xe06e1408fe62e01a,0x6006610fe01cfe64,0xe0332dfee60e1006,0x663e0de64e02e1d,0x432dfce04e8b7e60,0xe0bc2df02e106fe0,0x200fe16e8b03fe64,0xe2bc2df13e25e12e,0xe61b1bae2cc2df1,0xc5cce20e00e69e5c,0x2df5c5c2e0dc2df5,0xe61e03f0e06e5cec,0x2e60e09e5c000e24,0xfc2df5c5cde25c5c,0x6e5c0d2df5c5c2e6,0xe61e01bde61d2df0,0x2df3e63de640e618,0xdf2e61e9b05fe653,0x21e1b8e10cfe62d2,0x3e12e29e14b2df0e,0xb2df1e2a3f1e06e2,0x2e22e02d2df27e05,0x2e03d2df203e22e6,0x2e2113e9b4d2df01,0xe5c2c2df0e28b2df,0xdf223e5cdc2df229,0x72e25c5c22cb2fc2,0x5d2df5c5c0e06e27,0x5e33f6d2df06e5c,0xd6122df06b2df68d,0x5c5c1e75c5c5e0c8,0xc6c2df0771e5c77,0xe0c22632df258f22,0xc6c2df3e0c5e5b2,0xc3d2df01e21e9b1e,0x8d2df77d2df77de0,0xe262e20c3e5c6e7,0xe23e62e5c007e5b6,0x5c9d2df04e9b2e03,0xb2df2e9b1e60e06e,0xb8e5c3e10e5c5e19,0xe15e9b114e5b0e19,0x5c45c5c4e144e9b6,0x5c1b4e60e262e23e,0xe62e5c1e00e1b3e,0xe22e09e5b002e5b,0xdf2e5c0e25c5c0e0,0xe5c1e00e5c3e07d2,0x662e15c5c1e60e02,0x222df0ab2df7b2df,0xc1e15c5c3c2df166,0xdf61e5cec2df05c5,0x2df61e1ad2df00d2,0x8af2210f7c2df0bd,0xd2df2e22e0732df2,0xf3e10fdd2df0e5bc,0xed2df10e01e17c2d,0xf4d2df0fd2df0e1,0xdf0e5c5d2df5c1e1,0xf040e5c55c5e19d2,0xf1e2df2e10f0e2d,0x266e9b10f7e5c1e1,0x23e62e5c0e07e60e,0xd2df5c5c3e22e03e,0xf5e11e60e0223e08,0xb3e12e29e164e210,0x4c2df0e2bb2dfde9,0x2df222e5c3e0ee5c,0xf5c5c3e26e00e21d,0xe2df5c5c2e06d2d,0xe5c0e03e20e65e5c,0xe6dea9e160e26e68,0xe146e60e00e610df,0xe61d1e62e104fe61,0x1664e04e5c7e00ff,0x61e04e22e08e5c6e,0xe01e17e08e14221e,0xe04e0b3e65e0aea2,0xdfe65e00bfe0b48,0x17e5c1edd10e20e1,0x226ea0e22e14ea8e,0xdd4e1ee27e1cc2df,0x25e02e61e162e01e,0xe68e110f10f4e152,0xe12e25e16e5b5e10,0xe04225e02e69e5c1,0xe266ae5b1e00e5c3,0x220e00e1b335e60,0xfe0832df9e02e21e,0xe60e7007e6006602,0x6616fe03e8c04f,0x932dfce04e8b7e6,0x64e02e1ce02e8b3e,0x5e13e749e9b0afe,0x9b0e01e10e62e11e,0x10fbe002fe12e03e,0x600669e02e2df3e0,0xa32df6e60e1007e,0xe02e1ce03e2df3e,0xe0c3f4e0660e08e6,0x4e2df01fe0db2df4,0x5e2df7e0b32df9e0,0xf3e06e2dfce063e0,0xfe47e01e10e04d2d,0x9fe47e2df5e007,0xe62e00e0c27fe65e,0x1e0cde02e277401,0xe00e0c29fe60e78e,0x7e65e01e0b8e2df4,0xe262e210fe03e0b,0x9b660e00e60e03e6,0xc2e042001e23e02e,0xe9b5e0c6e20c0,0x2e61e13e65e01e9b,0xe1668e08e14225e0,0x3e02e64e01e14e09,0xdfce04e8b7e60066,0xe64e02e106fe0d32,0x69e2df0e68e8b0af,0x62e8bde9ee61f10e,0x1e62e16e601fe51e,0xfe0ae2df11fe60e9,0x9e07e0b7e600660a,0x13e7d0afe64e02e1,0xedd7337be11e7d6,0xedd0e7d111e7d010,0x4e7d2e8b0c110e04,0x4e11e8b1eb8f9b9b,0xe10ee3f7d1e15c5c,0x7e100e2441e1661,0x1ee3f661e12ee3f0,0x3e23e123e12e2ae1,0xe61f10e0be2df3e0,0xe53e08b8b7e03006,0x2e10e0ad2dfce0c,0x604fe8bbe08b8b0e,0xfe610e6ce2df0e,0x32df1e60e8b4e600,0x1fe6de2df8b8e6f,0x4e2df2e10e6bd2df,0xe6ee2df5e8b00fe6,0xbce5fe2df228e8b2,0xf10e5fb2df1e55e8,0xe8b770e5c0e55e61,0x2e18b55de2df8b65,0xdf13e2df22cd2df2,0x1e8b5e2df2e8b0f2,0x2df2e06e8b0e4ae7,0x667e08b8bae01f,0xd2df5e05e8b00fe6,0xe8bde60e02e10e0d,0x3378e10106162e18,0x14010119c2df1e17,0xdf2e10f2df120e15,0x12f2df114e61f9c2,0x12e8b01e10010e51,0x7d7d5e1ed2df5c0e,0x2551e1661e102211,0x63e140e2005e100e,0xe120e12e27e10116,0x9b5e1fd2df20e125,0x10e01c2df3e0119b,0x1e8b3e01e8b03fe0,0x42df1e0ee2df8b0,0xe2df006e61f00fe0,0xe8b00fe03e8b4e01,0x8e13e5c4e162e21,0xe08e11e72e03e24e,0xe10e00e63e03e64,0xe03e1418e09e10e6,0x2e22e12e07e5c4,0x6bbbb000ea4b2201,0xecb603f2df0bb01e,0x6ebb0e4b5e02e4b1,0xb5ecb5ebb3e07e4b,0xe19e02edd2ebb2e4,0x2e4b001e4b116e01,0xe63f2df4e04b2ead,0x61e4b114f2df8e00,0x2df4e1ee86003e96,0x3308e15eeb0015f,0xfe86f2df111ee6f0,0xee6f9ebb6ea3e100,0xe9b0e20e15ea5e12,0xa9e91e11e93e100f,0x4e145e9b6ea4e15e,0xe98e1ae9b3ecc19b,0xdfbe29b12e4b3370,0x17f2df00880e0691,0x1bea4b0e18f2df0e,0xb0075ea0ae27e05e,0x280e230e21b1b3e9,0x9f2df2bb0ea4e032,0x3e9baf2df2182022,0xe105e204b0ea91ea,0xea5e10e09ebb3ea6,0x881e04b4b005e27,0xe04b0e9bbf2df13e,0x220e02e9b1e01ead,0xebb00cf2df03ecc3,0xdf2df03e4b1e003f,0xb3304e4b4eeb00bb,0xebb4bef2df1ea2e4,0xff2df13e030e201f,0x27e03e4b2ebb7e4b,0xb4eddce4b2ebb07e,0x225e4b0e20e4b1eb,0x1404e42e4b117ebb,0xe13e4b3308e1de4,0xf22003dfce2411bb,0xdf224b2204ea103d,0xea1141e04ee6f203,0x4b4b00303df10e07,197765346528]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_12:=[[w11,w2,w0,w1a,w1,w5,w3,w4],[w2,w0,w1a,w1,w5,w3,w6,w4],[w2,w0,w1a,w1,w3,w6,w4],[wj,w2,w0,w1a,w1,w3,w4],[w1p,w2,w0,w1a,w1,w5,w3,w4],[wc,w2,w0,w1,w5,w3,w9r,w4],[wc,w33,w2,w0,w1,w5,w3,w7,w4],[wc,w33,w2,w0,w1,w3,w6,w4],[w33,w2,w0,w16,w1,w5,w3,w4],[w11,w33,w2,w0,w1,w5,w3,w4],[w33,w2,w0,w1,w3,w6,w4],[wj,w33,w2,w0,w1,w3,w4],[w33,w2,w0,w1,w5,w1v,w3],[0x3333111133330000,w2,w0,w1,w5,w3,w4],[wc,w2,w0,0xeeeeccccffffcccc,w1,w5,w3,w4],[0x4444cccc0000cccc,wc,w2,w0,w1,w5,w3,w4],[wc,w2,w0,w1,0xffaaff00ffffff00,w3,w4],[w2,w0,w9s,w1,w5,w3,w4],[w2h,wc,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w5,w3,w2n,w4],[wc,w2,ww,w0,w1,w3,w6,w4],[wj,wc,w2,ww,w0,w1,w3,w4],[0x7575757530303030,w2,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w5,w3,w4r,w4],[wr,wc,w2,w0,w1,w3,w6,w4],[wj,wr,wc,w2,w0,w1,w3,w4],[w9f,w2,w0,w1,w5,w3,w4],[w36,wc,w2,w0,w1,w5,w3,w4],[0x55dd55dd00cc00cc,w2,w0,w1,w5,w3,w4],[wc,w3o,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w5,w3,w3p,w4],[w2,w0,0xdddd5555cccc0000,w1,w5,w3,w4],[w61,wc,w0,w1,w5,w3,w4],[w38,wc,w2,w0,w5,w3,w4],[wc,w2,w0,w1,w2p,w3,w4],[wc,w2,w15,w0,w1,w5,w7,w4],[w4o,w2,w0,w1,w5,w3,w7,w4],[wc,w2k,w2,w0,w1,w5,w3,w7,w4],[w2k,w2,w0,w1,w5,w3,w7,w4],[w2k,w2,w0,w1,w5,w3,w4],[wc,wz,w2,w0,w1,w5,w3,w7,w4],[wt,wc,w2,w0,w1,w5,w7,w4],[wo,wc,w2,w0,w1,w5,w3,w7],[wc,w2,w0,wd,w5,w3,w7,w4],[wc,w2,w0,wd,w5,w3,w4],[w1l,wc,w2,w0,w5,w3,w7,w4],[wc,w2,w0,w1,w5,w7,w6,w4],[wc,w2,w0,w1,w3,w7,w6,w4],[wc,w2,w0,w1,w7,w6,w4],[wj,wc,w2,w0,w1,w3,w7,w4],[w1p,wc,w2,w0,w1,w5,w7,w4],[wc,w2,w0,w1,w5,w3,wm,w7],[wt,w7r,w2,w0,w1,w5,w3,w4],[w7r,w2,w0,w1,w5,w3,w4],[wt,0x5555111100000000,w2,w0,w1,w5,w3,w4],[wt,wc,w4c,w0,w1,w5,w3,w4],[wt,wc,w3v,w0,w1,w5,w3,w4],[wc,w3v,w0,w1,w5,w3,w4],[wt,wc,w2,w0,w1,w5,w3,w6r],[wt,wi,wc,w2,w0,w1,w5,w4],[wt,wo,wc,w2,w0,w1,w5,w3],[wt,wc,w2,w0,w1,w3,w6,w4],[wt,wj,wc,w2,w0,w1,w3,w4],[0x7777555533330000,w2,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w2s,w3,w4],[wi,wc,w2,w0,w1,w5,w6,w4],[wi,wc,w2,w0,w1,w6,w4],[wo,wc,w2,w0,w1,w3,w6],[wc,w4k,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 2026 [0xe6f0e0e6fe6f7ebb,0xe6f00fe01141e00e,0x981de4bbe041144e,0x300e93e10e9ce10e,0x4b3e1403df14b4b3,0xb3e94e11e4b5e15e,0x1ead1e10220221e4,0x3df011503df25e0,0xf22af2df22e14e06,0xef2df2ead2e1cf2d,0xdf00323200721e07,0x3df21e1803df703,0xe01e95e11e05ead9,0x6fe4b1eada03df1,0x6f2df000dfe4bad,0xe4b1e073e4b3ea0,0x7e29e07e4b30e4b0,0xad3e1ab222e4b00,0xb0e04b4b7e09e1be,0xcb0e01e4baecb104,0xe60e16e4b02e4b2e,0xecbb03dfcbcb4e01,0xb8c8c0e021e60e08,0xb6011bb0e066a024,0xe19e03e1ad4b4,0xe1ad4b4b2e05c2df,0x664e11e0b03df05,0xe11e93e11e01e13e,0xc03df0113ebb2e00,0x4e60e33e13e01e1,0xe07e1d03df8ebb2e,0x13e07e14b4b00e11,0xe14ebb4e0711e00e,0x11004ebb2e00eeb7,0x2e04e6333e8cabab,0xe11b1b1e16e08ebb,0xe11b1b1e133ce151,0x11e06e101102f00f,0xf0e915fe15c2df4e,0x4b106fe4b7e1080d,0xe01e20f4e4b1b8e,0x4b0e00e4b30e4b71,0xbe4b2e20f0e4b55e,0xd4b4b0e97e0ce20f,0xdfc0f0e9bec0f4eb,0x6e42ec0f0228e080,0xb00fec0f2e04b0e9,0x37e06e080df00fee,0x7e30efe08eab00fe,0xe4b004b4b10fe0,0x2e04b4b0e00e4b0e,0xe03e68e4b4e00e4b,0x4b1e15e65e01e4b2,0x5e66e12e4b5e02e,0x2e4b4e09e14b4b4e,0x4b4b004b4b8e03e6,0xe105fe4bce0ce70f,0x8fe85e605fe05e66,0x4b8eeb00cbcb2e11,0xdf7e7be4b1ecb06e,0xb04fe46e8de4be03,0xb00cbcb006fe44b4,0x4b8e4f03dfce41e4,0xaecb105f2df0e04b,0x2df0e00e73ecb3e7,0xc3e01e611778e034,0x9e7013df0e72e0,0x77e11e0e03df17e6,0xe71e1f03df14e05e,0x11e0013df2e73e00,0xbfe74e13e0664e,0x6f2df0e20f1e04b7,0x66e76e400e4ce010,0xe106fe82e0773e06,0xe1be806fe11ecb06,0xe0de10eeb4e4b0cf,0xe15e010e00e72e15,0x70e11e71e6008e7c,0xe05e75e1de75e00e,0xb09fe78e11e00e10,0x12209e75e01e74b4,0x4b2e00e6772e48e0,0xcb0e4bde70f2e98e,0x3fe4bbcf7e4b770e,0x2e8c8b8b0e4b2e10,0xb7e99e70f2e91e4b,0xe40ecb0e71ecb4b4,0x8b03e70eb8f04000,0x229e71220e10778e,0x277cbcb21f0e72aa,0xf4e96e4b1e70e8b,0x10cfe4b1ecb77de7,0x9ce70f3ecccbcb6e,0x1e49e4b5e44b4b7e,0xccbcb10ffe403e4b,0xe48b8bce40e4b0ec,0x6e719b9b0e14b4b7,0xb0e73ecb0e74e21f,0xcbcb7721fcccc9b9,0xcbcb0e121f1e79b0,0x4e75e70f0c779b77,0x4b0dfe02e8b04e70,0xe4b00fe02e12e01e,0x7e4b09fe420fe03,0x2df2dfe05e62e19e,0xf21f0e10e010e07f,0x2e1de0442dfce021,0xe08f2df05fe05e6,0xe0542dfce0de70f1,0x5e6113df02e106f,0x13df22000fe10bfe,0xe0113df5e15edd2,0xbbb2e6413df313df,0x3f09ecb1221e600b,0x6cbcb5e0a0e003f0,0xcb2e0513dfcb000e,0xe60e08ecb613dfcb,0x713df6002cbcb021,0xc8c0e03f60813df0,0xcb0e20e09ecb0228,0x3df220cbcb4baa1e,0xdfcbcb22000ecb21,0xcbcba13df1ecb913,0xfc13df08ecbb13df,0xe4b1e01b8e4b2e03,0xecb6e4b1e21f0e00,0xb4b0e03f4e4b0e00,0xcb03fe4b921df4,0xcbcb00e4b21f21f,0x4b6ecbd13df1e4b0,0x80df5e4be13df2e,0xf466004b220a1e4b,0x8e160023df0f13d,0xe13edd1ecbde10,0xf9e22b000ecb0ebb,0x3e010e01e2d3e001,0x123df209e2d13df2,0x113e9b223df012e0,0xfcb09ecb8c228c77,0xfcb713df3ecb513d,0x13dfcbcbaa22913d,0xcbbb0e33f20cbcbf,0x3dfcbcb0e022000e,0xe33f423df08ecb32,0xb0bf09f2dfbb8d05,0x1e721f21f5e0c8db,0xf0771ecb7721f21f,0xfbbbafbbbb0c6c2d,0x721f1e0c0ebb642d,0x21f6e0c6c2df3e07,0x1e0c00cbcb021f77,0xdf7523dfbe7123df,0xb1e0c480df3e7623,0xcb8c8c220e00c3ec,0x13dfcb02ecb1e04e,0xe6cbcb7e0a0e0a,0xe08ecb723dfcbcb,0x1f3e10e21f7e11e6,0x1f1121f119b9b8e2,0x4ecb7e105e19b0e2,0xe03ecb4cbcb4e14,0xe1b3ecb1b3e0122,0xbe13dfcb02ecb1e0,0xe0cbcb5e0a0e01ec,0xf3ecb22cbcb2e013,0x1f01f1ecb3e0523d,0x1e60e02ecb2e10f0,0xf2df3f2df2e1cbcb,0xcb1e1cbcb11b3f0a,0x13df1ecb613df0cb,0xf1e1823df0b13df8,0xf7c2df0a23df923d,0x42df142dfccf0110,0xdf0cbcb023df2e07,0xd23df011c23dfb23,0xe01e12e10f7c2df0,0xff23df0e1e23df10,0x323dfcb223df2e10,0xb9cb5e1723df0ecb,0xf2e10f033df040ec,0x10f7ecb1e10f133d,0xcb9e08c220e03ecb,0xcb7e0a0e04bcb02e,0xe0623dfcb000e6cb,0xf5e11e60e01ecb3,0x10e01ecbbe1cbcb1,0xb8c220e03ecb04e6,0x3dfcb02ecb3e0eec,0xe022cbcb7e0aac1,0xdfcbcb2e0423dfcb,0xcb8ebb3e67ecb033,0xb16e4bbea01fe13e,0xe4b1e0cbcb0e00e4,0xa6e10cfe4b1ecb08,0xb233df2e4b6ecb4e,0x13ecb8ebb4b228e4,0x11e05ea4e21f00fe,0x14e03e68e140ea0e,0x10ebb0e1eea2e02e,0xe14110e4b9ecb3e0,0xe4b5e400fea1e5b3,0xe4b3ea0ffe404e4c,0x4b4b8e4333dfce40,0x28e14223e00e11e0,0xee21e13e8c0e1b0e,77371113165020929,0x1e61e13edd8e13e,0xb7e210e08e14225e,0x1233df01e10e08eb,0xf4e1333df014e01e,0x4e13e0664e110f10,0xb112e00e10e05ecb,0xecb4b4bbecb110ec,0xe61ecb3e044a4e01,0xe01220e08ecb1e00,0xb4bbe00e6cb2e0a8,0x1f3e4b7e04b4b004,0xc1e002fe4b3e0de0,0xbf2df11fe01e66e8,0x42dfce0de70f10e0,0xe62e1ce02e8b3e08,0xe743e71ae605fe05,0xe3fe3f2e11e05e13,0xe0111e010e01e1ab,0xf3e010fbe002fe11,0x10e0cf2df9e0433d,0xf4e0533df00e18e0,0x1ce0633df3e0942d,0x2f1e066ae00e63e,0x17e0733dfce06be0,0xa42df1e0833dfae0,0x223df7e0933df7e0,0x4b07fe47e01e10e0,0xbcb00dfe4a33df3e,0xe48b8bce41e4b00c,308407]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_13:=[[w2,w0,w1,0xf5f55555f0f00000,w5,w3,w4],[waf,wc,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w2d,w5,w3,w4],[w6k,wc,w2,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w2j,w3,w4],[w1e,w2,w0,w1,w5,w3,w4],[wc,wa,w0,w1,w5,w3,w4],[wc,w2,wg,w0,w1,w5,w3,w4],[w19,wc,w2,w0,w1,w5,w3,w4],[w3l,w2,w0,w1,w3,w6,w4],[wc,w1e,w2,w0,w1,w3,w6,w4],[w1e,w2,w0,w1,w3,w6,w4],[wc,wa,w2,w0,w1,w3,w6,w4],[wc,wa,w0,w1,w3,w6,w4],[wq,wc,w0,w1,w3,w6,w4],[wc,w2,wg,w0,w1,w3,w6,w4],[w19,wc,w2,w0,w1,w3,w6,w4],[wc,w2,w0,w1,w3,w10,w6],[wc,w2,w0,w56,w1,w5,w3,w4],[wc,w2,w84,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w5,w3,w18],[w2,w0,w3f,w1,w3,w6,w4],[wj,w2,w0,w3f,w1,w3,w4],[w2h,wi,w2,w0,w1,w5,w3,w4],[w2h,w2,w0,w1,w3,w6,w4],[wo,w2,w0,w1,w5,w3,w2n,w4],[w2,w0,w1,w2n,w6,w4],[wag,w2,w0,w1,w3,w6,w4],[w6m,w2,ww,w0,w1,w5,w3,w4],[wi,w2,ww,w0,w1,w6,w4],[wj,wo,w2,ww,w0,w1,w3,w4],[w6s,w2,ww,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,0xffffc0c0c0c0c0c0,w4],[w2,ww,w0,w1,w5,w3,w18,w4],[w2,w4j,w0,w1,w3,w6,w4],[wj,w2,w4j,w0,w1,w3,w4],[wi,w51,w2,w0,w1,w5,w3,w4],[w51,w2,w0,w1,w3,w6,w4],[wi,w2,w0,w1,w5,w4r,w4],[w2,w0,wah,w1,w3,w6,w4],[w61,wr,w2,w0,w1,w5,w3,w4],[wr,w6m,w2,w0,w1,w5,w3,w4],[wr,wi,w2,w0,w1,w6,w4],[w4w,wr,w2,w0,w1,w5,w3,w4],[wj,wr,w2,wn,w0,w1,w3,w4],[wj,wr,wo,w2,w0,w1,w3,w4],[w2,w0,w1,w5,w3,0xffff303030303030,w4],[w6s,wr,w2,w0,w1,w5,w3,w4],[wr,w2,w0,w1,w5,w3,w18,w4],[w30,w2,w15,w0,w1,w5,w3,w4],[wi,w30,w2,w0,w1,w5,w3,w4],[w2,w0,w6l,w1,w5,w12,w3,w4],[w2,w3w,w0,w1,w5,w12,w3,w4],[w36,wi,w2,w0,w1,w5,w4],[w2,w0,w2y,w1,w5,w12,w3,w4],[w36,w2,wn,w0,w1,w5,w3,w4],[w36,wo,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w12,w3,w85,w4],[w2,w0,w1,w5,w12,w3,w18,w4],[0xffccffccffcc,w2,w0,w1,w5,w3,w4],[wi,w3o,w2,w0,w1,w5,w3,w4],[wo,w2,w0,w1,w5,w3,w3p,w4],[wu,w2,w3w,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1686 [0xe01e4b01e4b11fe0,0x5fe414fe03e4b0df,0xb0bfe06e61e45e01,0x3df0ebb003df2eb,0x104bbb1e04b25e0d,0xe04a001ebb4e0ab1,0x1e0c0ebb2e64ebb2,0xe18e04411400bb00,0x4bbbb4e01e14b4b1,0x1103df14e05e68e1,0xf8e06e61ebb4e09e,0xce0de70f10e0303d,0x5e62e106fe0c42df,0x3df0e4b8e8b0bfe0,0xbde9ee70f10e4bb3,0x7fe4bdcf4b4b2e8,0xcbcb08b8b0e4b2e1,0xe9de70f0e91e4b00,0x4b444b4b3e44b4b9,0xf4e4b0ecb00fe44b,0xcb08b8b11fe4c33d,0x48b8bce41e4b00cb,0xf4bbbbb2e14b4b7e,0x7abb8fb8fce11eb8,0xbbbb0bbbb0e7d733,0x8b0c11003e15ebb4,0x8f1e8b0014eb8f2e,0xb8f1e1cbcb4e10eb,0x4b4b1e10ee3f1b8f,0x3f007e10011441e1,0x3e8be3fe3f0e12ee,0x3fe3f110e23329e1,0x3fe3f0e1cbcb5e1e,0xe010e0d33df3e01e,95383999655489551,0xe0823dfae03e8b7e,0x15e8b2e9ce06e8b0,0xf001e8b8e0104b4e,0x4be33df15e8b8c2d,0xdf3e01e4b2e6be01,0x1e08b8bf33df0923,0x3df118e8b661e099,0x11903df4b143df04,0xdf3e01ecb005e70f,0x4bf21df016e8b243,0xf8b03e8b6e0252df,0xe13e8b8c2df0343d,0x1533df01a23dfcb2,0xf833df6e8b443df,0xf4e8b780df0e9ce7,0xe01224e12e8b543d,91835468240447670,0x11e67e0743df442e,0xf1e8b51e0448e040,0xe48b8b843df0b23d,0x503df4b2e10e8b1,0xcb775e70f111d1df,0x943df0e56e8b771e,0xe70f1e42df4a43df,0xb52e0cbcb0b43df2,0xf01c23dfcb2e13e8,0xdf6e8bc43df1633d,0x8b980df0e4ae7933,0x8bae0d43df0003fe,0xe010e0603df1e05e,0x343df8b01e8b02f,0xe06e8b0e0d23df6e,0x14b2e1666e00b0bc,0x173378e1010e43df,0x2df443df1f33df2e,0xe1f43df14010119c,0xdf11c43df1843df0,0x1053df11005e19c2,0x1011662e10010e91,0xfb8f5e1e23dfcb0e,0xe1a80dfa80dfb8,0xf41e1903df4b1e10,0x411005e10011e42d,0x23325e14e8b02e14,0xdfcb3e121e1221e1,0x1122e3fe3f5e1f23,0x3fe010e0a03df3e0,0xf8b01e8b3e01e8b0,0xfe0352df1e0543d,0x2e0133df006e70f0,0xe8b5e0de70f00e8b,0x14e08e13e21f6e11,0x4b1ee08e11e76e01,0x13ebb418e0be11e0,0x2e0662e10e07e6ae,0xf01fe9c0f4e90e1b,0xfecf022253df153d,0x42e27e0b452df4fc,0xddd453df44353df0,0xeb6e01f1e9b2eebd,0x3e01f1e9b3e01f9e,0xedb4e02e300fe011,0x6fe35e106e3502,0x20f20f16fe304fe,0x221fe042e02c06fe,0xe09e35e02e742282,0x3e00eab8e3400887,0x553df1e32e02e2,0xe501fe39e1c03e5,0x58e34e512e5000e6,0x1553df6e3f03df2e,0xe9d7e72e007fe35e,0xe15e03e13e9d3e71,0xf19e71e11e0c2e79,0x32eb2f1552df531d,0x2f013df11ac2df8e,0xe31e13e31b3e32eb,0xe000fe7be18e00ef,0x49e70bfe14e07e1a,0x11e02eec0e40e03e,0x8c0e42e0eb00de71,0x2f9e70e0be73e08c,0xe1553df109e74e3b,0x62e09e723fe1ae78,0x4005e17e704fe01e,0x1e0400e10e40e03e,0xbe7be00eebce711,0xeeb0e04012e6020e,0xe75eeb4e74409e70,0x10e0402dfe76eeb9,0xeeb8e71eeb104047,0xec0fee71ec0f2e77,0xb04fe17e35e15e03,0x27fe30efe1de31b1,0xc00e4de0752df1e0,0xf10afe00e309fe02,0x5e13e20e41e0653d,0x1e15e0ae15e70eab,0x1ae3de13e50012e3,0x79e311fe17e302fe,0xfe02efe15e79e13e,0xfe712fe15e03e103,0xe09e12e02e11e41b,0xe05e12e25e08e1a,0x72e2de76e42e01e7,0xe000fe74e2eb00de,0x15e73e13e706fe10,0x9e12e02e11e421fe,0x70e01e1cea8e1ae0,0xe76e07e72e60e0ce,0xe61b1bde70e08e16,0xe15e01b1b5e74e23,0x106e13e04e72c2c1,0xfe104fe71e14e79e,0xe40e01e410fe70f,0x4e20eebce72e21e0,0x4e7000e26e0669e7,0xb1b116eebbe703e2,0x70eeb2e08e20eeb1,0x7d0e19ea1f1e2c9e,0x6e7be11e7dabab3e,0x47e8c1e7d753df22,0x75e23e70e7d5e30e,0xe7441e7853df21e,0x5e74775e31e270e2,0xf5e2fcbe8cce72e2,0xfe11e72e0b753d,0x6fe70e0b3e1ab22,0xe0b3e7445e0bce2,0x71e305fe74e8c5e7,0xde72e22e7ae305fe,0xb3e41e100fe70eab,0xb2e11e402fe13e0,0x48ea7e1993ea0e,0xea0f0e7a0fa0f0ea,0x10775e13e20f7e10,0xe10e70e39e1221aa,0xe20e72e11e9d1e7a,0x9d5e74e27e103e75,0xe48e21e15e20e14e,0x73e0b4403fe75e20,0xe9ae74ea5e1ae2ce,0x994ea1b11ce94e72,0x74e90e71e0b440e1,0xfe72e202fe71e98e,0x1e7ab216fe70e902,0xe340e2953df220e4,0x9e30e03e25e74778,0x2fc1e32e72e9b4e7,0x3e9d3e79e9d4e9b2,0xe10c0e701fe9b2e1,0x9b9b2e0b4e104e75,0x9b9b2e0b1e7953df,0xebb2e9b8e74ebbab,33590108404407]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_14:=[[w2,w0,w1,w5,w3,0xffff00cc00cc00cc,w4],[wu,w2,w0,w1,w5,w3,w85,w4],[wu,w2,w0,w1,w5,w3,w18,w4],[w38,wo,w2,w0,w5,w3,w4],[w2,w0,w1,w2p,w7,w4],[wo,w2,w0,w1,w2p,w3,w4],[wz,w2,w15,w0,w1,w5,w7,w4],[w1q,w2,w15,w0,w1,w5,w7,w4],[w1s,w2,w0,w1,w5,w7,w4],[w1s,w2,w0,w1,w5,w4],[w2,w15,w0,wd,w5,w7,w4],[w1l,w2,w15,w0,w5,w7,w4],[w2,w15,w0,w1,w5,wm,w7,w4],[w2,w15,w0,w1,w5,wm,w7],[w24,w2,w15,w0,w1,w5,w7],[w4k,w2,w15,w0,w1,w5,w3,w4],[w1q,wz,w2,w0,w1,w5,w3,w4],[w48,wz,w2,w0,w1,w5,w3,w7,w4],[w48,w2,w0,w1,w5,w3,w7,w4],[wz,w2,wn,w0,w1,w5,w3,w7,w4],[wz,w2,w0,wd,w5,w3,w4],[w1l,wz,w2,w0,w5,w3,w4],[wz,w2,w0,w1,w7,w6,w4],[wz,w2,w0,w1,w5,w3,wm],[w24,wz,w2,w0,w1,w5,w3],[wz,w2,w0,w1,w3,w6,w4],[w2,w7v,w0,w1,w5,w3,w7,w4],[w1q,w2,w0,wd,w5,w3,w4],[w1q,w2,w0,w1,w7,w6,w4],[w1q,w2,w0,w1,w5,w3,wm],[w24,w1q,w2,w0,w1,w5,w3],[w1q,w2,w0,w1,w3,w6,w4],[wj,w1q,w2,w0,w1,w3,w4],[w2,w0,w2y,w1,w5,w3,w7,w4],[w4w,w2,w0,w1,w5,w3,w7,w4],[w2,wn,w0,wd,w5,w3,w7,w4],[w2,wn,w0,wd,w5,w3,w4],[w1l,w2,wn,w0,w5,w3,w7,w4],[w2,wn,w0,w1,w3,w7,w6,w4],[w2,wn,w0,w1,w7,w6,w4],[wj,w2,wn,w0,w1,w3,w7,w4],[w2,wn,w0,w1,w5,w3,wm,w7],[w2,w4x,w0,w1,w5,w3,w7,w4],[w4b,w2,w0,w1,w5,w3,w7,w4],[wo,w2,w0,wd,w5,w3,w7,w4],[wo,w2,w0,wd,w5,w3,w4],[w1l,wo,w2,w0,w5,w3,w7,w4],[wo,w2,w0,w1,w3,w7,w6,w4],[wo,w2,w0,w1,w7,w6,w4],[wj,wo,w2,w0,w1,w3,w7,w4],[wo,w2,w0,w1,w5,w3,wm,w7],[w2,w0,wd,w7,w6,w4],[w2,w0,wd,w5,w3,wm,w4],[w2,w0,wd,w5,w3,wm],[w24,w2,w0,wd,w5,w3],[w2,w0,wd,w3,w6,w4],[wj,w2,w0,wd,w3,w4],[w1l,w2,w0,w7,w6,w4],[w1l,w2,w0,w5,w3,wm],[w24,w1l,w2,w0,w5,w3],[w2,w0,w1,w3,wm,w6,w4],[w2,w0,w1,w3,wm,w6],[wa,w2,w0,w1,w7,w6,w4],[wa,w0,w1,w7,w6,w4],[wq,w2,w0,w1,w7,w6,w4],[wq,w0,w1,w7,w6,w4],[w2,wg,w0,w1,w7,w6,w4],[w2,wg,w1,w7,w6,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1856 [0x4406e70e91e42e9b,0xe76e94e796e794e7,0x78ebb02fe74e912f,0x3e466771e42e0b6e,0x2e90e74ebb0e44e7,0xe9b3e98e73e9b7e7,0xe10e98e74ecc3e18,0x7e114fe013ec0f1,0x1e2b7e001fe10afe,0xb113df11bc2df9e3,0x17e006fe35e137e2,0xe00ffe112fe000fe,0x660e04e38e23e13,0xe20e32e22e9b2e2,0xe2b53df3300a53df,0x4e9b4e02e9bcebb1,0xe2c53df0e20e32e2,0xea115e3d53df7e38,0xf2e3a53df5e32e21,0x7e2b313df112c53d,0xf4e3e53df0e35e13,0xdf063df00fe3f53d,0xdf33263df11e3163,0x3df563df463df363,0xdf11763df31e2b66,0x963dfab11abab863,0xab1131e2ba63df11,0x3df11cc2dfab11ab,0xdf2e39ebb06fe141,0xe8dbbbb1121e3b53,0x8de53df30e8d2e38,0x2fe106fe32ecc7be,0x1e37e12e29e12e30,0xe1007e1f53df30e1,0xf4ea332e16e02e39,0x15ea00fe3bea063d,0xe5d6e31e04e36e20,0xf163df34e5d2e34,0xe1306fe106fe3bec,0xdf30e11e35e16e3d,0xdf03e7dce37e1263,0x5e0de77e11e7db63,0xeab5e3441e13e7,0xe09e31e23e33e23e,0x5b1e06e5b5e00e31,0xe600c63df331e22e,0xdfcbcb20003f03f0,0x22e04b0e63df0d63,0xe03e03f3e69ecb12,0xbcb2200cbcb5e0a0,0x3dfcbcb2e0f63dfc,0xa01e03f0e08ecb07,0xdf0173df62ea0e0a,0x51f28d20e34b0273,0xdc2df206fe38d272,0x63dfd63df1ec80df,0x22852df2441df22f,0xdfc80dfc80df2ee3,0xdf1e3b53df6e3f13,0xb9bc80dfc80df173,0x2fe49e3373dfce39,0x41df7e4de31e02c1,0x3e41e25e41e38e45,0xe312acacfb212ce3,0xfec2df26e3c63df6,0x73dfe63df1ed80d,0x322952df2641df22,0xd80df23e3c63df6e,0xcac2e3023dfd80df,0xdfd80df273df3e3a,0xdfe3373df0e32d80,0xe406fe31e05d3e40,0x2be41e3ce4741df7,0x12fe4b9e300fe41e,0xbfaf2206fe31e61b,0xeac3e50cfe3ce4,0xe60e55e3acacee30,0xeac7e5d41df22000,0x1e3ac6e31e03e32,0x1b1bce208fe30066,0x4e62e5c007e5b4e6,0xc2e0473df5c5c3e2,0x60e06e5c573df5c5,0xd27051f28d00e31e,0x7070513df006fe38,0xdf2e41df22473df0,0x9e31e0de30ebba52,0xb2100afe39b9b660,0xe3c63df6e3121b0f,0x73df01010613df06,0xe0b52df2f41df225,0x2e31e08e3c63df22,0xf004fe306603e300,0x40e05d3e08e3673d,0xe0bc52df9e006fe3,0xdf001fe0b5e39e0c,0xe61b12fe69e0673,0xe6d52df1e606fe31,0x310e01b3e013fe33,0xf52df9e02e32e0ee,0x1e300e37e02e3be0,0xe01afe30e0b00fe0,0x62df0afe040e01b0,0xa6e04a01e115fe00,0x1e043ea1ecc1e0be,0x73dfa2e0a3f2e033,0xa3ecc873df012e07,0xe5b0e04e21e6003e,0xe041e24e04221e67,0x5b2e0973df201e26,0xaa0e06e5ba73df5b,0xaa173df8caa204b,0x9ea0e78ea0f0e722,0xf08ea0fb73dfa1e1,0x3df0e8d2e33fc73d,0x1ebb3e8d973df077,0xce0c3d2df3e011cc,0xe8da0fa0f0e70e8d,0x2e0c8d8d770ea0f0,0x3dfbe78d1e0c7e8d,0xcd6f3e7e73df7d7,0x8e8c8e00c3ea0f1e,0x10e08ea0f0e19ea6,0xa0f6e10e0119e01e,0xa8e11e07e13e1b2e,0xd5d0ea0f4e1d73df,0x873df6e11e06e15,0xaa273df7e1a73df,0x11b1bee14d2df4e1,0x1fe1b73dfbe10ee,0xe17ea0f7e1f73df,0xea665e0777e02e8c,0xa3e0e73dfa0fa0f9,0xf8c8c8e01e1b002e,0xfa0f7ea2e1b8ea0,0xfa0fa0f2e0c73dfa,0x16e20e17ea0ff73d,0xe07e1331e043e2ae,0xe23e9b5e1083df23,0x2e25e14e21e60e00,0x6e22b3e02e60e011,0x5e1183df202e21e1,0xe9d4e21e10e06e5b,0xaa3e33f3e751f229,0xe9d283df21e17ce2,0x2df02e33f383df06,0x3df00bf0083df012,0xd9d1e79d9d8e0c18,0x1e21e8d771e9d779,0xf0e0c2e02e9b0e0c,0x8d1ea2e11e0c123d,0x83df7483df77ee0c,0xe39e9b0c3e9d6e75,0xe03e930df2e61e10,0xe10e06e9d116ecc7,0xe1b3e9d1b2e04e21,0xe00e22e06e23e1c,0x9b9b4e1483df28e1,0xe1222df4e11e05e1,0x1e10f0e1bbe1b3f0,0x223df7e12e201fe1,0x1fe1283dfbe103e1,0xe17e9d7e1683df0,0xa7e0ce1b5e9d6e9b,0xea3e0583df9d9d5e,0x9e9d4e21e1b000,0x3e2d3e1b3e2d5d5d,0xd2e0383df21e0ae2,0xf0e15e9d683df9d9,0x92df262df171df14,0xd2df7e3373df2e32,0xf2e3323df8bf8bf5,0x8bfb73df3e351f51,0x3df01fe3283df8bf,0xaa28f8e3883df78,0x983df0dc2df09e3,0xd2df0513df0a83df,0x3f9e3423df2e33f6,0x2e33fc73df0773e3,0x3783df0afe3383df,0xf362df1bf36f15fe,0x83dfb83df9e3392d,0xdf9e3e83dfd83dfc,0xe3d6f33ff83dfc73,0xf02fe0c9e3883dfd,0x92df462df371df83,0xdf471df46f14fe34,0xe51f2e3592df562,0x3523df777d2df5e3,0xf77d73df3e351f6e,0xe31e51f00fe3483d,0x2df571dfa01df0af,0x78d2df5e3692df66,0x77e73df5e3623df7,0xdf101fe39e7583df,0xd2df7e31762df671,0x13e30e2c723df119,0xe02e0b40414fe31e,0xfe50fbe31eeb5e35,0x4fe36862df6112,0xe1b0e3be02e305fe,0xf0efe01e1b002e16,0x1fe31e5d9e31e10,0xd0e34e0a62df038f,0x31b1b0e5dce31e05,0xf22e14e31e5d04fe,0xeb2f11b62df2093d,0xad2df23193df9e36,0x211393df293df1e1,0x4fe311d62df224f,0xd2df2493df3193df,0xe3c23dfb23df1e1c,0xdf3593df190f90f2,0xee35ee31e12e3693,0xeb2f1893df793df1,0x1993df3493df3e32,0x190f90f2e3a93df1,0xe12e3c93df3b93df,0xf5b2e1ee374fee31,0x3dfee31156f0d93d,0x3df01e1823df0319,0x62df5ba71df011e9,0x93df3193dfee311e,0xdf01e1dd2df02e34,0xe31e13e3002e3d23,0x310a3dff93df10ef,0xf111a3df3493df6e,0x3e3c1fc1f2e32a3d,0x3a3df0e10efe31e1,0xf1b71df2e14a3df1,0x1593df2e33e1f62d,0x1e31eb2fee1b93df,0xdf114e303fe1fc31,0xa3df10ffe36e15a3,0x3693df6e317a3df6,0xf11ed2df2e3c93df,0xf33fc332eb2fe23d,0xcfe31e135a3d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_15:=[[w19,w2,w0,w1,w7,w6,w4],[w19,w2,w1,w7,w6,w4],[w2,w0,w1,wm,w7,w6,w4],[w2,w0,w1,wm,w7,w6],[w24,w2,w0,w1,w7,w6],[w2,w0,w1,w7,w10,w6,w4],[w2,w0,w1,w7,w10,w6],[w2w,w2,w0,w1,w7,w6],[w2,w0,w1,w7,w6,w4],[wj,w2,w0,w1,w3,wm],[w2,w0,w1,w5,w3,w7,w3s,w4],[w3r,w2,w0,w1,w5,w3,w7,w4],[w46,w2,w0,w1,w5,w3,wm,w7],[w2,w0,w1,w5,w3,wm,w7,w3s],[w3r,w2,w0,w1,w5,w3,wm,w7],[w4o,w2,w0,w1,w5,w3,wm,w7],[w2,w0,w1,w5,w3,wm,w18,w7],[w2,w0,w1,w5,w3,wm,w3s],[w3r,w2,w0,w1,w5,w3,wm],[w2,w0,w1,w5,w3,wm,w18],[w2,w0,w1,w5,w3,wm],[w3v,w2,w4c,w0,w1,w5,w3,w4],[wt,w2,0xaaaaeeee00000000,w0,w1,w5,w3,w4],[w2,w4c,w0,w1,w3,w6,w4],[wj,w2,w4c,w0,w1,w3,w4],[wt,w3v,w2,w0,0xfafaf2f2fafaf2f2,w5,w3,w4],[wt,0x5555dddd00000000,w2,w0,w1,w5,w3,w4],[w3v,w2,w0,w1,w3,w6,w4],[w2,w0,w1,w3,w6r,w6,w4],[wt,wj,wo,w2,w0,w1,w3,w4],[w9g,w2,w0,w1,w5,w3],[w2,wn,w0,w1,w2s,w3,w4],[wo,w2,w0,w1,w2s,w3,w4],[wi,w2,wn,w0,w1,w6,w4],[wi,w2,w0,w1,w5,w6p,w4],[wi,wo,w2,w0,w1,w6,w4],[wi,w4k,w2,w0,w1,w5,w3,w4],[wi,w2,w0,wai,w1,w5,w3,w4],[wi,w2,w0,w2u,w1,w6,w4],[w2,w0,w2m,w1,w6,w4],[wi,wa,w2,w0,w1,w6,w4],[wi,wa,w0,w1,w6,w4],[wi,wq,w2,w0,w1,w6,w4],[wi,wq,w0,w1,w6,w4],[wi,w2,wg,w0,w1,w6,w4],[wi,w19,w2,w0,w1,w6,w4],[wi,w2,w0,w1,w10,w6,w4],[wi,w2,w0,w1,w10,w6],[w2w,wi,w2,w0,w1,w6],[wi,w2,w0,w6n,w1,w5,w3,w4],[wo,w2,w0,w2y,w1,w5,w3],[w2,w0,w2y,w1,w5,w3,w6,w4],[w2,w0,w2y,w1,w3,w6,w4],[wj,w2,w0,w2y,w1,w3,w4],[w2,w0,w2y,w1,w5,w1v,w3],[w4w,w2,w0,w1,w3,w6,w4],[w2,wn,w0,w1,w59,w6,w4],[w2,w0,w1,w59,w6,w4],[w2,wn,w0,w1,0xff33ff00ffffff00,w3,w4],[waj,w2,wn,w0,w1,w6,w4],[w4b,w2,wn,w0,w1,w5,w3],[wo,w2,wn,w0,w1,w3,w6],[w2,w0,w1,0xfcfcccccf0f00000,w5,w3,w4],[w2,wn,w0,w1,w2d,w5,w3,w4],[w2,wn,w0,w1,w2j,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1434 [0xbce156f0e1b62df1,0x2df188fae14e31b1,0xf1133be17e33e107,0xf0fde36e13e35a3d,0xe19a3df18a3dfee3,0xbe31e135a3df4e32,0xefe3f23df11fd2df,0x3df0ec2df3e0aa10,0xe3613df0ba3df0aa,0x2e10f0e2df03e302,0xe1b1e10f3e1033df,0xf2e10ff73df03e32,0xfe3783df8e3683d,0x6e30e10f04fe3110,0x792df172df34f7cf,0x3dfda3dfca3df1e3,0x3673df2e3fa3dfea,0xd10f0b3dff73df7e,0xf7e3883dfae31e5,0x14e3be10f9e310f1,0x1fe31272df381df,0x1e35e104fe31b1b,0x4e1823df2e1ad2df,0x3e1133df2e11e2df,0xf8e11efe304fe100,0x1372df66f1110f10,0x32b3df111b3df5e3,0xefe32e1e2fe2f8e,0xdf1310f3301fe10f,0x1b01fe31472df581,0x3191f44f104fe31b,0xe31b1b2e31e10fbe,0x3ae040423fe31e13,0x7eaae04aae01e95e,0x1f6e0983dfd1fd1f,0x1fed1faa3dfd1fd,0x3e60e01ed1f3e044,0xb0e04e20e0d1fd1f,0x42236e04221e67e5,0x2e0a83df203e28e0,0xe06e5bba3df5b5b,0xdf225d5d2e204baa,0x1d2df20e09e5c4c2,0x3df5c5c3e26e00e2,0x5cca3df5c5c2e0b8,0xa6e04a2e00e03f5e,0x6e0c83dfd1fd1f7e,0xfed1fda3dfd1fd1f,0xed1f3e041ea0e600,0x40ea6e5b0e04e20,0x3e24e0425e0331e,0x3df5b5b2e0d83df2,0xc220e04baa5e5bea,0xac13dfcb0e09ecb8,0xfcb0e022cbcb7e0a,0xfa3dfcbcb2e0e83d,0xf09ea0ae20e67ecb,0xeb1ea1ff83df3ea1,0x8ea1f0b3dfa1fa1f,0xfe43e1b3ec0f1e5d,0x1e03e43b3df3e010,0xe4ae08e46e005fe4,0x13fe000fe0b44003,0x2209fe04b5e01e4,0xe93b3df3e06e0b22,0xe9b3eeb004400440,0xd02feeb4e1b6e5d1,0x40e1b5e5dde93e5,0x3deeb9e35e06e0b4,0x13e08e32e07e2bbe,0xe30eab7ebb2e5b0e,0xe5c6e03e64e07ea5,0x1dea9e1668e00e65,0x50e014e02e3ce02e,0xe3be05e35502fe0,0x34b3df017fe35e10,0xb03fe020f20f02fe,0xe20e123fe040e01,0x5e16e34ebb3ea9e1,0x3e64b4b1e10e36ea,0x15e00e4b4ecb8ebb,0x1e3c03e56ea6e08e,0x60e504fe32c2c1e5,0xdf2e5de312e5000e,0x7fe35e13c6e3333,0x19fe14e07e103fe0,0xea7e0662e9d0ffe3,0xe00e29e04e26e9d4,0x5991df5502fe9110,0xeb1e01f1e51eebce,0x2fe10efe03e01f5e,0x5e1b3e00dfe19e00,0xfe112fe000fe17e0,0x1103e10010fee00d,0x1ffe14e03e104fe0,0x16fe110fe07e13e0,0xfe18e03e103e1be0,0xdf21e007fe12e015,0xb5e33e20e41e05b3,0x79e0be33e25e70ea,0x1fe35e200fc1e34e,0xe13e72e24e10eab0,0x71e33e0224e12e3a,0x2df76f2bfe1ee0de,0xc7b3df776b3df1a7,0xc433df112e2df7ef,0x18b3df5efc0e31ef,0x70e1b9b3df2efc1e,0xf3300fe90f2efcae,0xb3df2114e7fc2e90,0x3df6efc11772df2a,8552966923351995,0x11b72df2f91df011,0x2df0db3dffc0befc,0xdf2e1633df01e13e,0xf2efcae11efceb3,0x11e7fc2e90f333e9,0xf2efc10c3dffb3df,0x3dffcdb3dffc1c3d,0xc3df2e13c3df112c,0xfe02efcae11efc4,0x5c3df7e0fc2e0330,0xe016e0fc7e010e0,0xcdb3dffc9e0c72df,0xc1f2efcee19e02ef,0xdf2e0fc2ec1f333e,0xfcdb3df2efc106c3,0xef6f2efc03fe11e0,0xdf105e12ef6f4e33,0xc3df1eb3df8e17c3,0x18c3df111efcee14,0xf0e33e65f1e318fe,0x2df2e18b3df12e65,0xe13e037fe100e177,0x1be03e1ee000fe73,0x333ee2f01b1b1ffe,0xe0d72df01fc6ee2f,0xfc02fe1bee17efc6,0xdf61fc2e1b333e1b,0x35e200fefc2e6e72,0x72e9bbe04b7701fe,0x9c3df7e04e11e3ce,0x45e2bce0dc5e00e6,0xe41e108fe0be2bde,0x3e10e902fe13e07,0xde4992e02e10e45e,0xde0111e62e0445e0,0x3e052e01ae0ac3df,0xe00e63e10e0873df,0x3f2e01e1bc3df00f,0xfe4666e04403fe0c,0x4403fe03e43e606,0x1e902fe06e62e41e,0xe0d05fe02e400fe0,0xee0bbe0cc3df8e41,0xe00ead003e50bfe0,0x57e01e58e00e155e,0x5e10e0a73dfae01e,0x3fe0adad4e044be0,0xe11b1b8e14e03e10,0xf72df00e16e021f,0x5e11b6e31e03e36e,0x2fe10efe00cfe3,0xe05e1b3e00dfe19e,0x3e101fe03e98e134,0x10ebd4e01ffe14e0,0xfe19c3df2e003fe,0x1e1b8e013fe13e00,0x441dfe1ee00e1ce0,0x2e1b2e00e0c0bfe0,0x18e01e0c03fe02e1,0xe0c9ebb0efe0440e,0xe0c2e14e03ea2e15,0x11fe09e1bbbb1e12,0x9e00dfe19e002fe1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_16:=[[wa,wn,w0,w1,w5,w3,w4],[wq,wn,w0,w1,w5,w3,w4],[w6j,w2,w0,w1,w5,w3,w4],[wa,w2,wn,w0,w1,w3,w6,w4],[wa,wn,w0,w1,w3,w6,w4],[wq,wn,w0,w1,w3,w6,w4],[w2,wak,w0,w1,w3,w6,w4],[w6j,w2,w0,w1,w3,w6,w4],[w2,wn,w0,w1,w3,w10,w6],[w6s,w2,wn,w0,w1,w5,w3],[w2,wn,w0,w1,w5,w3,w18],[w2,w4x,w0,w1,w3,w6,w4],[wj,w2,w4x,w0,w1,w3,w4],[w4b,w2,w0,w1,w3,w6,w4],[wo,w2,w0,w1,0xffccff00ffffff00,w3,w4],[w2,w0,w1,0xf3f33333f0f00000,w5,w3,w4],[wo,w2,w0,w1,w2d,w5,w3,w4],[wo,w2,w0,w1,w2j,w3,w4],[w2,w3i,w0,w1,w5,w3,w4],[wo,wa,w0,w1,w5,w3,w4],[wo,wq,w0,w1,w5,w3,w4],[wal,w2,w0,w1,w3,w6,w4],[w2,w3i,w0,w1,w3,w6,w4],[wo,wa,w2,w0,w1,w3,w6,w4],[wo,wa,w0,w1,w3,w6,w4],[wo,wq,w0,w1,w3,w6,w4],[wo,w2,w0,w1,w3,w10,w6],[w9n,w2,w0,w1,w5,w3,w4],[w2,w0,w9t,w1,w5,w3,w4],[0x3333003033330030,w2,w0,w1,w5,w3,w4],[w14,w2,w0,w1,w5,w3,w18,w4],[w9o,w2,w0,w1,w5,w3,w4],[w2,w0,0xceceeeeececeeeee,w1,w5,w3,w4],[w9v,w2,w0,w1,w2d,w5,w3,w4],[w2,w0,w1,w2d,w9w,w5,w3,w4],[w9x,w2,w0,w1,w2d,w5,w3,w4],[w9y,w2,w0,w1,w2d,w5,w3,w4],[w2,w0,w1,0xfcfccccc00000000,w2d,w5,w3,w4],[0x303333300000000,w2,w0,w1,w2d,w5,w3,w4],[0x2222323222223232,w2,w0,w1,w5,w3,w4],[w2,w0,w7w,w1,w5,w3,w4],[0x3232323222222222,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w86,w3,w6,w4],[wj,w2,w0,w1,w86,w3,w4],[w2,w0,0xcecececeeeeeeeee,w1,w5,w3,w4],[wam,w2,w0,w1,w3,w6,w4],[w2,w0,w1,w6q,w3,w6,w4],[wj,w2,w0,w1,w6q,w3,w4],[w87,w2,w0,w1,w3,w6,w4],[wj,w87,w2,w0,w1,w3,w4],[0x3333303033330000,w2,w0,w1,w5,w3,w4],[w2,w0,wv,w1,w5,w3,w4],[wa,w0,wv,w1,w5,w3,w4],[w3k,wa,w0,w1,w5,w3,w4],[w13,wa,w0,w5,w3,w4],[w1r,wa,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 1314 [0x70ea0f02fe112fe4,0x10fe0117e416fe17,0x9e00dfe19e002fe1,0xe91e8b05fe11e044,0xe10e92e09e12e8bd,0xdc3df444e19e914f,0x7e0ec3df449e1544,0x8e1500ac3df004e1,0xae15e2df1e0443e0,0xe10e4be190f000e3,0xd3df8e151fc3df3,0x11d3df2e0a0fa0f0,0x190f90f1e13301fe,0x7e1390df0e41dfe,0x33ae10e03e104fe,0xe00e0b1bfe1c1f2e,0xe14e03e103fe0116,0x1b2e032e032e02c3,0x11e056e13e915fe1,0xe15e91e11b1b02fe,0xdf4e11e05e10e8b4,0x490df0e915fe16e2,0x9fe02e12d3df4e1,0xe8be2f2e03302fe1,0xe011fe12d3df9e16,0x45e03d3df4e01e14,0xfe002fe4609fe0ce,0xc0f02ec0fcc3df02,0xdddd42241e26e40e,0xc0f3eeb1b1bdec0f,0xe9b3e5d9eeb1e06e,0xe12e03e14e03e5d1,0xe10e41cfe15e00af,561068221333062,0x33ee13e51ffe044,0x57e102f00fe11b2e,0x6e10e409fe1ce06e,0xfe112fe000fe17e0,0xfe111fe03e13e00f,0x2c00773e20bfe01e,0x2e18e02e9bce0c2c,0xe05e101e13e0c4ea,0xfe000fe17e03e1b1,0x4400e17e00dfe112,0x190e13e0110e98e1,0x12e8bde91e8b03fe,0xe8bbe17e49e914fe,0x4be10e9d0e4ab111,0x17e07e40bfe107fe,0xe00dfe114fe000fe,0x12e09e16e07e102f,0x2e17e909fe14e07e,0x14d3df11e07e1510,0xfe1733df7e15d3df,0xe8b4e13e00e9d01,0x6d3df3e10e911fe1,0x50e10e00e11e02e1,0x3e06e11d1df01e15,0xf44ae14d3df110e3,0x5e10e01e14e07d3d,0x33df00112e0443e0,0x3df0e15110e45e19,0xe8b4e11e9d7be18d,0x9d3df9e15d3df111,0xe1ad3df1e11e01e2,0x7e17e06e10e412f,0xfe18e0113e0de17e,0x7e17e06e10e0b0a,0xe06d3df9e11e8b9e,0x2fe811e91afe101f,0x1e7b005e1cbcbc0,0x2df00fe80e41e61e,0xfde1c4ea2e15e87e,0x33df0dfe51e03e41,0xdbce41f5ea8e41fa,0x41e144021e3b021e,0xb0e71ea3e59edb3e,0x76eab00fe72e40e0,0xe7fcfc21fe72e25e,0xe72e40e140e11e48,0x12e702fe40e10e45,0x2fe80e102fea1f5e,0xb1219b0b0bbcbc0,0xfe8001e6005e3c0b,0x880ebc2e88e2df01,0x3c1ebc1e85ea1e9b,0xfe02e0b2e3c2e01e,0xfe00e9b2ebb4412,0x9ebb1afe03302e50,0xdf1e20661e22e9b0,0xeed0e65ebb422bd3,0x601e21e9b220e9b3,0x5ebb5e0bd3df2e26,0xf1e02e00f2e03c,0xe9b41e29b9b2c01e,0xe030e9babab6e01,0xe0cd3df0e030e01b,0xb00f00f1e20e01b0,0x9b0e00ebc2c2cbbb,0xdd3df0e24224ea2e,0x9b3ebc0e63ebb0ea,0x49ebb7ea1e9b220e,0x3df2001e26e01e9b,0xe02e11f1e04ebbdd,0xeebb7e01e9b009b0,0xecc1e0c4ebbae1b,0x1ecc3e01ecc662e0,0x2c00773e24e05e1b,0xc0c6e02e9b3e0c2c,0x9b000e9b2e0c6e00,0xbc02fe82e1b5e01e,0xc0b0b1219b0b0b0e,0xb08fe8001e6005e2,0x2e0b00fe2c5ea1e9,0xe9b2ebb0ffe50e0,0xf05e2c5e55e2c5ea,0x1bfd3df0e699ed3d,0x80e02e4be2c3e41b,0xe49e10e7bae402fe,0xfe07e406fe10cf,0xe38e17e0ce328fe1,0xbfe041e00cfe40bf,0xe0ce50fae013fe13,0x105fe0ae3de13e6b,0x3fe103fe69e318fe,0x17e6ce30efe12e30,0x65e30dfe60bfe38e,0xfe11b6600fe322fe,0x6fe12e3ae17e306,0x24fe6ee37e617fe3,0xfe70efe007fe37e0,0x3dfee517e514e516,0xadbdb0e52e10e4c3,0xb021edb3e56edb5e,0xe1990e3df4021e3,0x9edb3e41b1b1e3df,0x3fe51e13e51ea3e5,0xb0e52e10e42e3df0,0x3e56edb1e11e2dbd,0x3df4721e3b722edb,0x5e3df0e14e3df43e,0x143e59edb3e48b8b,0x3111e58e11e51141,0x4fe5ae1710e3d2e1,0xedb1e13e510fe10,0x447743e304fe5de3,0x4b4b444b4b3e4ae3,0x3df4e4b0ecb00fe4,0xcbcb08b8b10fe42e,0x7e48b8bce41e4b00,19275]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_17:=[[w2,w0,w28,w1,w5,w3,w4],[wq,w0,w28,w1,w5,w3,w4],[wq,w3t,w0,w1,w5,w3,w4],[wq,w4a,w0,w1,w5,w3,w4],[w1g,w19,w2,w0,w1,w5,w3,w4],[w49,w19,w2,w0,w1,w5,w3,w4],[wa,w2,w0,wv,w1,w3,w6,w4],[w2,w0,wv,w1,w3,w6,w4],[w3k,wa,w2,w0,w1,w3,w6,w4],[w3k,w2,w0,w1,w3,w6,w4],[w13,wa,w2,w0,w3,w6,w4],[w13,w2,w0,w3,w6,w4],[wq,wa,w2,w0,w1,w3,w4],[w1r,wa,w2,w0,w1,w3,w6,w4],[w1r,w2,w0,w1,w3,w6,w4],[wq,wa,w0,w1,w3,w4],[wa,w2,wg,w0,w1,w3,w4],[wa2,wa,w0,w1,w3,w6,w4],[wa,w0,wv,w1,w3,w6,w4],[w1g,wa,w0,w1,w3,w6,w4],[w3k,wa,w0,w1,w3,w6,w4],[w13,wa,w0,w3,w6,w4],[w2x,wa,w0,w1,w3,w6,w4],[w1r,wa,w0,w1,w3,w6,w4],[wa,wg,w0,w1,w3,w4],[wq,w2,w0,w28,w1,w3,w6,w4],[w2,w0,w28,w1,w3,w6,w4],[wq,w3t,w2,w0,w1,w3,w6,w4],[w3t,w2,w0,w1,w3,w6,w4],[w2,w4a,w0,w1,w3,w6,w4],[w54,wq,w0,w1,w3,w6,w4],[wq,w0,w28,w1,w3,w6,w4],[w49,wq,w0,w1,w3,w6,w4],[wq,w3t,w0,w1,w3,w6,w4],[w3l,wq,w0,w1,w3,w6,w4],[wq,w4a,w0,w1,w3,w6,w4],[w2,wg,w0,w26,w1,w3,w6,w4],[w2,w0,w26,w1,w3,w6,w4],[w3j,w2,wg,w0,w1,w3,w6,w4],[w3j,w2,w0,w1,w3,w6,w4],[w1d,w2,wg,w0,w3,w6,w4],[w1d,w2,w0,w3,w6,w4],[w2,wg,w0,w1,w3e,w6,w4],[w19,w2,wg,w0,w1,w3,w4],[0x333333ff00000000,w2,w0,w1,w3,w6,w4],[w1g,w19,w2,w0,w1,w3,w6,w4],[w2,0xbbbbbbaabbbbbbaa,w0,w1,w3,w6,w4],[w49,w19,w2,w0,w1,w3,w6,w4],[0x888888aa888888aa,w2,w0,w1,w3,w6,w4],[w2,w0,0xccccccff00000000,w1,w3,w6,w4],[w2x,w2,w0,w1,w3,w10,w6],[w3l,w2,w0,w1,w3,w10,w6],[w2,wak,w0,w1,w3,w10,w6],[wal,w2,w0,w1,w3,w10,w6],[0x2233222222332222,w2,w0,w1,w5,w3,w4],[w2,w0,0xeecceeeeeecceeee,w1,w5,w3,w4],[0x2233223322222222,w2,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 2111 [0x2df01fe80e15e811,0x3df7b4ea2e18e8ae,0xe01e7b00de1c336e,0xe52f9e1c3e0b1e61,0xf01fe81e13e81e03,0x7b7b2e14e87e3d,0xde1c338e3df7b0e1,0x3e0b1e61e01e7b00,0xe1881e03e52f9e1c,0x1e00eec8e10dfe83,0xfe19e3df2e18b0e1,0xe3df6e03ec70df0e,0xe0b7e6006609fe07,0x20afe64e02e19e07,0x10eab22e1db1e202,0xe2116eaab9b9b1e,0x3e19ea4111c1c7e1,0x9b9b6e11c1e243e2,0xe2ae3dfaa114eaab,0x3e18ea0e9b00ae10,0x3b22edb1e15e51e2,0x3df112db2e2be3df,0x4edb0e250e20e5ce,0xfdb2112e21edb0e1,0xb2e2943df112de3d,0xfdb2e23edbee3dfd,0x2fe3df022edb7d1d,0x2155dbdb0e48b8b2,0x21edb0e15edb1152,0xdf11fe2df22edb2e,0xf22e10e5a43df643,0xf3df1ab3df22093d,0x3b025edb1e13edb0,0x23fdbce1dfdb021e,0x2f3df01f3dfa4edb,0xdb021b1b3f3df0e1,0x1db223edb1ea55ae,0x33e11e51e1dbdb1e,0xe130e101190f220e,0xe24f3df120e12e58,0x2112e22e10e56e12,0xe26f3df5e15f3df1,0x133ce1331e104e10,0x23e1503fe11b1b1e,0x9e6b7e15518fe12e,0xe5be3df0e501fe3,0xe70e5356e34f3df,0xe58d1df0e57f3df4,0x8f3df35be3b92df0,0xf2e3b43df40e70e5,0x7741e39f3df3bb3d,0xf56d1df50dfe32e4,0x3743df7757e3a92d,0x7ec3df1e3cb3df2e,0xdf2e002fe37d3df7,0x556e0be5ce0af3,0x1fe0193df0dfe055,0xe8b6e01220ce8b0,0xf442e014ce3df2e4,0x48e0401e57e07f3d,0xf0293df2e8b51e04,0xbe8b1e48b8bbf3d,0x1fe010e0cf3df0e,0xb7e0582df3e03e8b,0x8b0e0393dfae03e8,0x2df08e8b2e9ce06e,0x3dfef3df0df3df89,0xe3df52e00e33e0ff,0x8f3df2e6b5f3df5d,0xf301e6b066001e30,0xe0660db3df03493d,0x8f7d1df004df1e1a,0xdf2201082df223f9,0xf1082df20f3dfee3,0x3229f3df2e6b6f3d,0x4df11bf3df11220e,85654095239442448,0x2df25bf211892df1,0xdf790df5e6b1168,0x2790df790df1e379,0x3df843df1e10f2df,0x4df31404df5e6bc4,0xb2e1eb3df2335550,0x693df3593df222e6,0x25e6b1e1eb3df233,0x132e1db3e12e5311,0xe190f90f1e1331e,0x4df2e18b2e1f01df,0x414fe14e57e15560,0xedb2e1551556e10e,0xde3dfdb1e2704df2,0xf904df11804df2db,0x793df22e10e5a04d,0xfdbb04df1fb3df22,0x25edb1e12edbc04d,0xdbd04dfdb721e3b7,0x4dfe04df5edba6f,0xdf0e1114df014dff,0xedb8d3df28b8b214,0xb2e53edb3b11255a,0x20e7b0e53356e1cd,0xe10e5182df1c557,0x51c9e513e5314df4,0x893df22e1414df2e,0xe1c514df10c3df22,0xc44110e4ae1c1e11,0xf1e133ce1db112e1,0x2e1892df0e190f90,0x1e2614df3e15ce13,0x714df00fe15f3df1,0xe30edb7e15504fe1,0x2e3614df5704df5d,0xe3814df77538f3df,0xf1e3914df31c3df2,0xe5ae39d3df770d3d,0x56e61f10e5a14df3,0xf8b55770e5c0e533,0x5804df228b55de2d,0x993df22e154e8bce,0xe8bb14df12c3df22,0xe4ae71e8b1d3df2,0xf0c14df4b2e16e8b,0xecb775e70f118d3d,0xf904df0e56e8b771,0x2e70f1414df4a04d,0x8b52e0cbcb0814df,0xdf01a93dfcb2e12e,0x3df6e8bd14df13c3,0xe8b990df0e4ae7ad,0x1514dfa6fe14df17,0xc04dfb04df1892df,0xf2e6b714df1514df,0x790df33790df914d,0x5e6bd14df11b14df,0xf74f024df31f14df,0xe14c3df790df3374,0x3df3b93df312e6b2,0xe14c3df790df33c9,0x5e0311790df5e6b1,0x5b5b1e026e01e1,0x5b7e1c2e10e05b5b,0x5b2e01e5bdf3df3e,0xe01e5b6e031ec2f0,0xc3e102200110e5b2,0x1f2df02e1c2e27e1,0xf22e10e0d43df0e0,0x13e1c5c3df22d93d,0x5e1c33124df7b1e,0x1e6005e1c001e7b0,0x2e052f52f6e1c3e0,0x9e03e11c5b5b2e1c,0x5b5b2e05e1af3df1,0x664e10e00e35e11c,0x3e5b5e1005b5b0e0,0x31e11e5b8e1ef3df,0xb1b1e133ce151e13,0x11224df2e11bae11,0xdf1af3df2e5b6e10,0xdfc70df18fe1ff3,0x82df1e08e8b7e1c7,0x600661e09e8b7e07,0xe93df5e05e8b00fe,0x8e8bde60e02e10e0,0x32e032e0db3e12e0,0xe0992df0e1c1f2e0,0xfe1892df13e06e17,0xe1001006e10e0b11,0xdf01cdf3df5b5e02,0xe10e0424df0e0324,0xc6c3df01f93df7b2,0xc33524df7b1e13e1,0x5e1c001e7b005e1,0x2f52f6e1c3e01e60,0xfe01c2e02e1c2e05,0xe08b2e0cd1dfdb00,0xdb7e013e0624df2,0xbe05e10e00a3df9e,0x3e11c1664e00b0b,0x3df1ef3df2e5b2e1,0xfc1f1e13301fe1ff,0x1724df2e18bae1c1,0xe1c70dfc70df0ffe,0xfe010e0824df3e07,0x24df2e0343df8b00,0x1a3df4e04e8bae03,0xe00b0bce06e8b0e0,0x8b8bae0424df4e66,0x5e8b00fe600666e0,0xe02e10e02a3df5e0,0x924df0e18e8bde60,0xe1204df1104df4e1,0x4df112edb5924df4,0x10011b24df3b11a2,0x73377e16a3df3bae,0x24df2e198f1c24df,0x2e120f2e1e24df1d,0x502edb4e03edbee0,0xe05e10e03a3df3e0,0xf0e04edb23fdb00f,0xb0bde01b2e0f24d,0x1edb924df11664e0,0xe1082df1273373e1,0x304df122e1924df9,0x11034df111c1c6e1,0xf7b6e17c3df210e5,0x3e5117d7d3e17a3d,0x1c020e7b0e59e1c0,0xe512e5040e10e55e,0xf22e1f43df2e51ca,0x1c5e17c3df224a3d,0x4e12e1c44110e4ae,0x4df1a24dfce14e6b,0xdf1404df2e33e103,0x8c3df712e3de1f14,0xf10efe3ae12e3be1,0x2df7e31982dfed1d,0xc3df2e3053df112f,0x1b24df0e1ae35e18,0x4df1504df2e37e15,0xf6f1e31eb2fee102,0xe12e3de1f0f0e10e,0xb4e1082df1be307f,0xce12e2ee133e15e6,0x15a3df3ee1f0ff0f,0xde17e0be18e002fe,0xe909fe14e07e12e0,0x322e1db1e2022117,0xe24e1382df12e23,0xe140e2772df25e1,0xe18a3df2ae1082df,0x2e03e14e0119b9b3,0xfe132e01b1b09fe1,0xc1e25226e10e0b1f,0x2e11e1df12e21e11,0x2008e10e2134dfaa,0x3e19a3df2de10b0e,0xe133ee13e5119b9b,0x4df2e11bae11b1b1,0xe414fe16e57e123,0xe15e03e103fe06e1,0x906fe11b2e03313f,0xe0334df3e05e13e,0xdf8bae03006e61f1,0x1fee0a82df1e0ee2,0xe8b4e01b3df006e6,0x4df3e01e8b00fe03,0x3df8b03fe010e043,0x70fee0b82df1e054,0xe8b2e02b3df006e,0xfe01e8b5e0de70f0,0x32e032e0dbae109,0xfe12d3df3e1e2f2e,0xe07e17e01e14e010,0x9fe101fe06d3df19,0xdeab01fe811e91,0xe16e8c08fe8001e6,0x9eab0ffe504feab4,0x18fe02edb2eabbe0,0x40e00e438e401fe8,0x7e4de1c5ea14fe]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18:=[[w2,w0,0xeecceecceeeeeeee,w1,w5,w3,w4],[0x3333003333330000,w2,w0,w1,w5,w3,w4],[0x3333222222222222,w2,w0,w1,w5,w3,w4],[w2,w0,0xcccceeeeeeeeeeee,w1,w5,w3,w4],[w7l,w2,w0,w1,w5,w3,w18,w4],[w2,w0,w1,w5,w3,w18,w7t,w4],[w7u,w2,w0,w1,w5,w3,w18,w4],[wa0,w2,w0,w1,w5,w3,w18,w4],[w2,w0,0xf0f0c0c0c0c0c0c0,w1,w5,w3,w18,w4],[52983525027888,w2,w0,w1,w5,w3,w18,w4],[w2,w0,w1,w5,w3,w18,0xffffffccffccffcc,w4],[0xff00cc00cc00cc,w2,w0,w1,w5,w3,w18,w4],[0x2222333322222222,w2,w0,w1,w5,w3,w4],[w2,w0,0xeeeecccceeeeeeee,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 927) (nx := stop_x_7) (decHints stop_P 357 [0x2e5ee06e1440ffe0,0xefe04ecdce02e0b,0xcfe70efe08eabee3,0x8e401fe88e0fcfc0,0xcbe45ea16fe42e3c,0xe0b4411fe05e41e3,0x30b0b2e59e65e05,0x992e20afe0800fe,0x41e03f002e26e40e,0x34df1e26f1df2294,0x220e41edd2e25e45,0xe21e03f0e42e21e4,0xe0353df7e0534df1,0xb93e0b7e01ea0e43,0x61e047e2634df1e0,0xe401e201b0e092e,0xe22e4734df44ebeb,0x24e49441b1b44002,0x3e0453df1e4834df,0x443ea1e4221e41ea,0x6e0b440e23e04baa,0x21e01b0e090042e2,0x5e67e0834df2002e,0xeb04042e65e01e0b,0xedd2e7aeeb704047,0xfce73e2c3eeb7e72,0xe08e703e20e71ea1,0xe06e20eeb1b1b770,0x9ea1f1e2c2e71ea2,0x70e92e21e1ae20e7,0x992e14e99e71e9ae,0xb3e98e75e9b01b11,0x1998e74ecc1e18e9,0x34402fe80e11e91e,0x45ea0efe4ae1b8e4,0xb0e70ffe09e1bbe,0xb97e05e0b01fe04e,150865377]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8:=((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)))) ++ (((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ (stop_d_8_12 ++ stop_d_8_13))) ++ ((stop_d_8_14 ++ stop_d_8_15) ++ (stop_d_8_16 ++ (stop_d_8_17 ++ stop_d_8_18)))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 (LevelN_append stop_l_8_12 stop_l_8_13))) (LevelN_append (LevelN_append stop_l_8_14 stop_l_8_15) (LevelN_append stop_l_8_16 (LevelN_append stop_l_8_17 stop_l_8_18)))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 1179 = stop_d_8.length := by decide +kernel
set_option maxRecDepth 16384 in
def stop_d_9_0:=[[w8,wh,w0,w1,w5,w3,w4],[w8,w2,w0,w1,w5,w3,w4],[wl,wh,w2,w1,w5,w3,w4],[wl,w2,w0,w1,w5,w3,w4],[w78,wh,w2,w0,w1,w5,w3,w4],[wh,w2,w0,w1,w5,w3,w1w,w4],[w2,w0,w1,w5,w3,w1w,w4],[0x888800008888,w2,w0,w1,w5,w3,w4],[w5r,wh,w2,w0,w1,w5,w3,w4],[wa1,w2,w0,w1,w5,w3,w4],[wh,w2,w0,w1,w5,w3,w3m],[ws,wh,w2,w0,w1,w5,w3,w4],[ws,wh,w2,w0,w1,w5,w3],[ws,w2,w0,w1,w5,w3,w4],[ws,w2,w0,w1,w5,w3],[wh,w2,w0,w9,w1,w5,w3,w4],[wh,w2,w9,w1,w5,w3,w4],[wh,w0,w9,w1,w5,w3,w4],[w1j,wh,w2,w0,w1,w5,w3,w4],[wh,w2,w0,w1,w5,w3,w2a,w4],[w1y,wh,w2,w0,w1,w5,w3,w4],[wc,wh,w2,w0,w1,w5,w3,w4],[wr,wh,w2,w0,w1,w5,w3,w4],[wh,w2,w0,w1,w5,w12,w3,w4],[wh,w2,w0,w1,w5,w3,w7,w4],[wi,wh,w2,w0,w1,w5,w3,w4],[wo,wh,w2,w0,w1,w5,w3,w4],[w14,wh,w2,w0,w1,w5,w3,w4],[wh,w2,w0,w16,w1,w5,w3,w4],[w11,wh,w2,w0,w1,w5,w3,w4],[wh,w2,w0,w2u,w1,w5,w3,w4],[wh,w2,w0,w1,w5,w3,w6,w4],[wh,w2,w0,w1,w3,w6,w4],[wj,wh,w2,w0,w1,w3,w4],[w1p,wh,w2,w0,w1,w5,w3,w4],[w3b,wh,w2,w0,w1,w5,w3,w4],[wh,w2,w0,w1,w5,w1v,w3,w4],[w37,wh,w2,w0,w1,w5,w3,w4],[w8,w2,w0,w9,w1,w5,w3,w4],[w8,w2,w9,w1,w5,w3,w4],[wl,w0,w9,w1,w5,w3,w4],[w22,w2,w0,w9,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 1179) (nx := stop_x_8) (decHints stop_P 2150 [0x2b02fe52b556b0e5,0xe1de2b82f72f02fe,0x592f13e491f132f1,0xc56efd82e541144e,0x5e4d1b0e538e56c6,0xe51efd4dee52b3e5,0xfd1e4d3c2b13f2b1,0x2b1e4d4e5d2f559e,0xe016fe502fe86b0e,0x2b2e81e04e542f16,0xe830e82ed0f5e81e,0xfe82b3e85ee0f1b0,0xfd0fd0f9e89e2b02,0x6e41e81e04ed0fa2,0x4eded11eded01fe1,0xec8e12eb1f3e2bbe,0x453f2e10c2e1710e,0xed09fe100fe43e14,0xf1e2b2e57e41e13e,0xeacce51eec0ec10d,0xf1e584fe10df1e52,0x8fe52e2b55d8f75,0xb5b94f2eec08fe2b,0xe4ed5b11ed22e8f5,0x1401fe563f07f114,0x2b502f5441e10e41,0xdf582e352e356e3,0x32b6e385fe10dfe1,0xe10df2b1b2e32b2e,0x27f08fe317fe10df,0x5331ee10df906fe3,0x3dcdc02fe31e2b2e,0x3de2b02fe5f8f91e,0xe2b5e535acac08fe,0x11eaced00e10eac5,0x40e10eac6e50b0df,0xe5710e01e2b1e50e,0x1e51b1b4e5acaca,0x2b00fe52e2b0037f,0xe009f1eac1e100fe,0xe51e05e547fac113,0xe535e55eeb1e2b2,0xbde53e2bf3f0e91b,0x58e957f559eebde2,0xe50c0e550f1e2b2e,0xf3fbd551b0e584f8,0x1e1de2bde52e2b55,0xe529f13e4a4f119f,0x14404fe18e45ebd4,0xf04fe172f4e4b441,0x3ebd2e5000e175,0xae40efe102fe4ae1,0x148e12e41ebd41e1,0xeb3e2b82f554b4b4,0xf0e5d8f8e553f0e5,0x19e2b9e52e2b5537,0x539f14467f195f1e,0x2ebd0e92ebd0e90e,0x1e51b0e935e98eeb,0x92e06e0b72f477f0,0x19bf2e12eeb1ebd9,0x9f99eeeb1ebd9900,0xd959bd991ebdbe94,0xfb0df1e92eeb2b9b,0xb82f573fb4f5abf9,0x5a5f2e5c4febeb52,0xdf5d4febeb2b59f,0x5b5f2b69f2b52b7c,0xcc0dfeb97f587feb,0xdf5ec0dfdc0df5eb,0x9f80e2b2e5c5ffc0,0xe00e502f8e55e87,0x3e5b4f01e50d0d55,0xe1558855887e5be8,0xe2b5e55e8440e80,0xe01e60e00e2be4f,0xac0e889f182e56e8,0x1e899f41e8bbf0e8,0x4e5a9f55be8bdbd,0x2fe57d0df82e51e,0x1e04e5a7f551ffe8,0x2bad0df9d0df2e2b,0xe2b0e573f77f01fe,0xbf5b7f11cbf51e8d,0x1112febf8ed0df8d,0xe1e7f1d7f1e18c7f,0xe5f2e1d5f5b9f152,0x8443e8fd0e404f11,0xd88be4884488ae48,0x1e00eec8e42e83ee,0xe41e8c4f2e40c0e4,0xecec03e40eed05f,0x8e4c9f443eedae40,0x5000eec8e56e82e5,0xe581f81f1e5fbf85,0x8c9e8ee51e8a5f01,0x82e4660f7f2e816e,0x42e000fe5f4f55de,0xf3e80cf588441e4b,0x5ee0df19e810e81c,0x81e50e40e4b0e86e,0x1b1b1e52eac8e56e,0xe8de51e859f01e5,0x6601e20e52ebb2e5,0xe02e42eac6e02e4,0x4b444b4b3e44d0e4,0xe4b444b4b00fe44b,0xe485f8e48e84d4,0xcfe41e89444ebd0e,0xfce41e4b0012cf00,0xeed1e84b4b8e4d9,0xeded11ededee10e8,0x710eec04fe1bc8e1,0xae188d4f2e10c2e1,0xf1e13eed10fe12e2,0xd0f02fe12e56e1e9,0x2e18b2e170e130e1,0xfe1ce5be1557c0df,0xe108f0e1ac13e51f,0x2b2c3e2b13f2b2bb,0x2bab0e2b310eec0e,0x9f2b2bacac0eec0e,0x1e2b2d2d1e2bf5ff,0x122e2be4f269f9bf,0x82428245e5becec1,0xe11eacbe2b2cf112,0x21105f0afed2eec5,0xb5b1e1b1f18f11ed,0xb1106f9be1f3cf15,0xcf5b1126e1421149,0xbd2af0e116f41af4,0xeac5cf2bacac42bd,0xeac2bacac40eac80,0xc6cf11eaced00e10,0x2b400e13eac551ea,0xe2b710e03e2b3c2b,0x1e2b5eacab0e2b70,0x2b00b5f01e2b1b1b,0x8e2b4e02e9b1e02e,0x116e01e13e2bacac,0x11e01e11eac3afac,0x14400fe17e4e0f0e,0x7f02fe10e43e1441,0x9114ebd0e00e11,0x7e409fe102fe4ae1,0x17e53eed41f13eed,0xeb1f3e1be41144ee,0xe1ab2e132e10eed1,0xf2e18b2e1710eec0,0x3fe100fe47e14487,0x3c32f8e46e11eed0,0xdfac201df1eac1e0,0xecec9eed5ac11301,0x394f0eacecec7171,0x61b1b19f6003eac3,0xf4d7f0097f095f06,0x43e8448acac0e032,0xed1126facac5e02e,0xe10e22e1b1fb1f3e,0xc551eac14f14eed1,0xdb1fb1f1e40e13ea,0xe42eac2e02eac1ee,0xeed2c28f3eed0e02,0xeed440e80eed553,0x40e13eed10eed36f,0xe0bc91f0e41e14e,0x171ecec0eed6eb1f,0xec33e8f5b00ecec7,0xa4f6002c2c09f0ec,0xcc0df067f0660c0c,0xeb1f1e091f4e7f00,0xd2eb1f0e06e5bed0,0xeb1f3eed4e16e8ce,0x2e146f483f5b5b2,0xf11eded1e12e41e,0xeec8e19eed50e15,0x43e1009114ebd1e0,0x14411440ffe108fe,0x1ab9e12e57e405fe,0x31e1ab0e130e130e,0x3e5333e5fbfb1e13,0xdf2e18b2e1a01df1,0x8f103fe57e155dc0,0x10e4ae13e52afe13,0x92f511bd2e17cf3e,0x12c131a2f42f1d2f,0xf363f07facac312c,0xaf1fbfb47fac3127,0x157f1e01df131314,0x9f39f11b1dcdc29f,0x5b9fa7fa9fec0df4,0x4f5c9f11542f192f,0x11df11f01df5ac5f,0xf2e1d9f115111df0,0xac5e13afac1e1f3c,0xcf11ac0e56e183f1,0xfe515af11311df18,0x2c0e5d0f6e593f06,0x1e51b0e530e530e5,0x5fc0df91e522f22f,0xfe9f4420fde5d5f5,0x44b4b4ac20f06f20,0xac44b4b3e446f4ac,0x1fe17e53eacab13e,0xe10e54e13eac93f0,0xe11b2e13eac3303f,0x2fe15e0ae100c5f2,0xe1cd112e51e02e51,0x114b4b04fe19e530,0xe00e1302fe16e4b,0x1de4ae1009114ebd,0xc01fe4000fe406fe,0xac50e4611df44aca,0xe4e5f009446ebd9e,0xe43eac11711df17f,0x4811df07fe4bdbd1,0xbd0eac5e45eac50e,0x430e41b0e431e44e,0xfe410e49cf8e450e,0xc01fe404e4bdbd00,0xf009444ebd1e00ee,0xcfee42e8c0afe404,0x56e81e2bbdbd9e48,0xe5b11df8e56af8,0x52b2e83e5001e60e,0xf215f2005e56e8ee,0xe56e80e01e61e048,0x5f0e83c0e8acf582,0xd4d1e8021df41e82,0x51e04e57af55be84,0xe5be802fe50d0d2e,0xe04e558f550ffe81,0xb8afee80d0d2e2b1,0xefe89e2b2e82b2,0x51e02e19af0b68f1,0xbd0f1e0b550b0b3e,0x1e58e0b550b0bbed,0xdbdb5e0b4408fe0b,0x702edb1e5ce0b1e2,0xe0b621df2e0b1e3b,0x7e0bdbdbde0b8b2]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9_1:=[[w1m,w2,w0,w9,w1,w5,w3,w4],[w2e,w2,w0,w9,w1,w5,w3,w4],[wf,w2,w0,w9,w1,w5,w3,w4],[wf,w0,w9,w1,w5,w3,w4],[wc,w0,w9,w1,w5,w3,w4],[w2,ww,w0,w9,w1,w5,w3,w4],[wr,w2,w0,w9,w1,w5,w3,w4],[w2,w0,w9,w1,w5,w12,w3,w4],[wu,w2,w0,w9,w1,w5,w3,w4],[w2,w15,w0,w9,w1,w5,w3,w4],[w2,w0,w9,w1,w5,w3,w7,w4],[wt,w2,w0,w9,w1,w5,w3,w4],[wi,w2,w0,w9,w1,w5,w3,w4],[w2,wn,w0,w9,w1,w5,w3,w4],[wo,w2,w0,w9,w1,w5,w3,w4],[w2,w0,w1t,w9,w1,w3,w4],[w1b,w2,w0,w9,w1,w5,w3,w4],[w1b,w2,w0,w9,w1,w3,w4],[w1b,w2,w0,w1,w3,w4],[w2,w0,w2c,w9,w1,w5,w3,w4],[w2,w0,w1,w5,w3,0xffffeeeeffffeeee,w4],[w2r,w2,w0,w9,w1,w5,w3,w4],[w2r,w2,w0,w1,w5,w3,w4],[w2,w0,we,w9,w1,w5,w3,w4],[w2,w0,we,w9,w1,w5,w3],[w2,w0,we,w1,w5,w3,w4],[w2,w0,we,w1,w5,w3],[w17,w2,w0,w9,w1,w5,w3],[w4s,w2,w0,w1,w5,w3,w4],[w14,w2,w0,w9,w1,w5,w3,w4],[w2,w0,w9,w16,w1,w5,w3,w4],[w11,w2,w0,w9,w1,w5,w3,w4],[w2,w0,w9,w2u,w1,w5,w3,w4],[w2,w0,w9,w1,w5,w3,w6,w4],[w2,w0,w9,w1,w3,w6,w4],[wj,w2,w0,w9,w1,w3,w4],[w1p,w2,w0,w9,w1,w5,w3,w4],[w3b,w2,w0,w9,w1,w5,w3,w4],[w2,w0,w9,w1,w5,w1v,w3,w4],[w37,w2,w0,w9,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 1179) (nx := stop_x_8) (decHints stop_P 2333 [0xcf0e02b0e0aaf3e0,0xaf2e5921df006e8b,0x56e01e5ae09c2e5b,0xe01e9b1e0449e04e,0xdfae0ccf702e500f,0x3e50afe01b2e0c21,0x6e56e0dcf1e05500,0x3e5e21df2e00d3e0,0xe01e9b1e04408fe0,0x21dfae03302e500f,0x6610fe060f2e0f,0x57e001fe0be0f1e6,0xb4488ce003fe0b3e,0xb0b2e59e65e05e0,0xfe05e0d9ae0031df,0x1dfe0f02b6062b09,0xcf0e5881e06e0b13,0x1df431df0bfcf00e,0xf00731dfcaf00b53,0xbdaf2e0b1e0d831d,0xb31df3e0a31df0b0,0xc31df6e01e0b4e0d,0x4e0d00e31df0beaf,0x80dbe8dc5e82b4e8,0x41dff31df0b2e84d,0x241df141df00b0,0xd02fe8341df1e0d,0x541df441df09e80d,0x1df1e0b00641df0b,0xfe82b2b7e81e0d74,0xffd82b5e8ecf03,0xaf0e2b0b0b0edb3e,0xb2b001e60e00e2bf,0xf6b2e8ae2b4e82,0xe8331e8abab883e,0x8941dfeb1e81e3b7,0xe81e00f4e80c0c1e,0x41df0ba41df3b3b2,0x41df516e81e02e1b,0x6b814e82e00f1e8c,0xf0b0b0edb3e00f,0x60e00e00fd41df0e,0x8fcf02fe8188001e,0x2e1881e00f88bc2e,0xb1e86b884e00f4ea,0x1e3b70e8331e8aba,0xc0c1e8e41dfeb1e8,0x3e00f881e00f3e80,0x51df0bf41df3b3b,0xdb2e1551551e02e1,0xb02edb151dfdb56e,0xdf0e0b431df2e28d,0xedb0e9c2e10e5f31,0x3e9c6edb5ea0b0b1,0xe3b725e54e9c3edb,0x51df9251df0b70b1,0x90b8b8b451df0e13,0xedb023e9c09fedb,0xb60edb00edb551df,0xe50e0b0edb0ea0e0,0xb00edb651dfbedb6,0xe151e2b00edb60ed,0xb9bdbdb0e9c2e0b2,0xe0b531df0b0b3b3,0x2b0b7e2b0e5041df,0xdf2edb3e9c6edb5e,0x1df0b70b1e3b7751,0xa51df0e1951df985,0xb3e9cdedb90b8b8b,0x8fe02b2b7e00b110,0x82e0b51df00e2b0,0x51dfdb1e0c51df2e,0x2e02b9e09c9c1e0d,0xf2ff2f01fe03e2b,0xf51dfae0e51df11e,0x2be4f20afe01b2e0,0x22e9b1e02e2b15f2,0x200161df061df51e,0xe0caf08261df005,0x3b15f13f2141df,0x3e02b2b02b2b2e9b,0xe6d2c02c03001e6,0x1df0e3babab361df,0xfb561df06d6d3346,0x1b033661df0e3bfb,0x33523300fbfbaaf2,0x61df761df01b1b00,0xda61df01b0961df8,0x3f00f6e3b78f02d2,0xdf0000f200d61dfa,0xfb3f0bf3b2e08e61,0xb371df01bf9b171d,0xeccdb9b0b2db20b9,0xdf0471df2e00e2b1,0xd0d671df0e6571,0xdf2e2b520e00e2b0,0xf10e00e2b35f771,0xb2b0b0e2bdb0e2b0,0xe2b000e60e2b24f2,0x3e01121e02e148f1,0xb2b241df0e0731df,0x3001e600be2b48f2,0xababa71df0e6d1e1,0xb06d6d33b71df0e1,0x71df88f01b01e3b1,0xff71df0e1e71dfd,0xe06e3b081df080f8,0x6e02e134f3b56f11,0xe024f00381df2e08,0x66f0e080e030e050,0xc9c1e0581dfdb9e0,0x2e03c08fe02bae09,0xff0fce02b2e01e9b,0x1b2e0681df71e0f0,0xe0881df2e044f2e0,0x81df0981dfde01b2,0x2e2b3e02e2b9e0a,0xe05e0d831df03fe,0xe2b446e001fe0b4d,0xb81df2e0b9de0bb,0x2e080ffe05e0d9ae,0x9e0d50e00e6c81df,0xf09fe017e001fe0b,0xd0d5e06e10e4341d,0xd81df2e0b98e0b0,0xbf5508fe05e0d9ae,0x1e9c1e8daf02fe8c,0x71df361df01e80e5,0x9c6b89c0b0b6600a,0xdf6e84e9ce81df5e,0x91df91e8ab0e8f81,0xb1e07e82bfcd1e80,0xbbedb5e50e9c6e0,0xcfe0b18e0bdbdb0b,0x3b00b1edb4e0b550,0xe89c9c8e0b2ecc3b,0xe0b3bf2e0b1e3b75,0xb0bdbdb03fe0b8b2,0x9cdb0bdbbe0b0e00,0xfdb391df0b2edb2e,0xde8b7f882e0b491d,0xf02e8acf2e8a31df,0x8006600b71df461d,0x91df1e830e84bf5e,0x891df8b1e8791df6,0xb991dfbe6b1e07e8,0xccf2e8acf889f4e6,0xe6b88b8b031df833,0x1df681df33e51df1,0xf5e6bd81df8b8bb8,0xe0dbf0038b8ba91d,0xe03c0e02b0aaf14f,0x61df0e2751df20b2,0xb91df006e837e05,0x9c9c1e0c91dfdb1e,0x1e0f81dff1f03fe0,0xdf00e81e04e84bf7,0xfe80cfe01b2e0d91,0x2e0b660376f6e309,0x39cae36b4e36c4e3,0x1e3f91df9ae36b4e,0x50e02b6e033dcdc,0xdb1e09c9c7e01b2e,0xfe0ed0dfce0491df,0xe23b3b0b2e025f0a,0x1e0ababee0661df0,0xe00a1df04e84e033,0xe80e30cfe01a1df2,0xe31b0e366f0e3500,0xe31b5e36b2e39c8,0x86e32e025f0bbf9,0xafe3066044fae31e,0xfe82e0d4e0ebf000,0x3e0d5e8b31df003,0xe01e64e05e0b440e,0x9900fe001fe0b1b1,0x3e0dae0691df2e0b,0x82e05e0b6e001fe8,0x1fe8b31df2e812f8,0xb2e8021df806600,0x1df00b851df251df,0x6e0b0e0d0088f76,0xbf1e8091df96e81e,0xe8d91df0e8791df3,0xf2a1df07e80a1df0,0x40404a1df0b3a1d,0x991e02e43e82e0d0,0x93eeb0e0d1e91e0d,0x900d71df861df01e,0xe935e99eeb1e0d9,0x95a1df9901feeb1b,0x21df899f91e0dbe,0x8621df892e80d898,0x23f98f21df8c21df,0x9e41df88941df90d,0xf51df9951df351df,0xb881dfe71df961df,0xa1df97a1df1e92ee,0xf8aa1df89a1df898,0xda1dfca1df98ba1d,0x89e0dfa1dfea1df9,0x2fe8c7f889e0d86f,0x1df451df0b2e84d0,0xf71dfa61df00ba5,0xdf8b1e82bfcd6e80,0x1a1df0e81b0e8891,0xb2b1df1b1df07e8,0x6b9e84d2e803b1df,0x1b0e830e89c2e96b,0xf01e906fe886f0e9,0xf99ceeb00081df78,0xbdbdb6e0b8e94b1d,0x80edb1e0bdbdb0b0,0xb0b6edb41f0b0b4e,0xafe0b18e0bdbdb0,0x3b3b2e100f2e0b44,0xc0e00f1edb5e0b00,0xe0b1e3b702edb4e9,0x7e0b8b2e0b9a1df2,0xf007e0b6edb1e00f,0xb1df1e03c10fe0d7,0xb3b0b003e00f2b05,0x1df02e81e00f7ea3,0xab1e02c008e00f6b,0x32e01b2e0331e0ab,0x6e01b2e0aa1df2e0,0xe09c9c1e07b1dfdb,0xf00f0efe01e00fc,0xe00f1e000f00f000,0xedb3e00f2c004e80,0xe0bc0afe0e7fce00,0xcae00b3b3b0b00f3,0x31e0abab003e00f2,0x1df2e032e02c2e03,0xfe010ffe00c2e0ba,0xe06e0b1e6000e410,0x50f50f2e800f00f8,0x9ae032e0bababbe8,0x15513fe08e0b8e0d,0xedb9c9c2e0b2e155,0xedb8b1dfdb552e01,0xdf0e0c31df08db02,0xedb9c9c2e10e5441,0x981df010bf3b09c1,0xb1e19b1df2edb2b1,0xe9c5edb1e9c6ed,0xdbab1dfdb701e3b7,0xdf08db06edbbb1df,0xb1df0e1ca1df92a1,0xe9c08fedb908b8b1,0xe0b0edb1e63e03,0xd1edbcb1df0db1e,0x7afb9fa7fa9f000d,0xe068fa2f068f058f,0xdbdbeb1dfdb1df5,0x41df0e0eaf0fb1df,0xa41df58fd2f7af5,0xf171dfb3f0f41df0,0xbdb0c1dfa81df056,0x1edb3006601c1dfd,0xc1df1b030301b030,0x5c1df4c1df3c1df2,0xdf06b6b491df0edb,0xdf5a1df3a1df06c1,0xdcdc2b1df01b0da1,0x1e01edb1e04b1df0,0xc1df66c3f2e00e9c,0x1df9c1df00fe9c08,0xf551e0b96f5e9cac,0x9afd0f09af055d5,0x5641df0e0e31df6e,0xf0051df00b41df0e,0x2c0300660034f1b,0xf01b030301b0302c,0xdf01b0ea1df94a1d,0x5fe09022f22f3b1,0x883edb2b0e0cc1df,0xe096f8edbab03edb,0x1df06e15508fe01a,0x8e02edb2e9cee037,0xc01fe01b2e0fa1df,0x2b0e0dc1dfce03e9,0xe0bcd03edb883edb,0x6e14408fe017e0b,0xd98e02edb2e9cee,0xe0e5f5e0b05fe05e,0xf8e0b0e4741df11f,0xdf02b0fc1df0ec1d,0xf2e0b999e67e00d1,0xf0e080e092e0a91d,0x5e0d98e080e01d1d,0xc0e0b2d1df07fe0b,0xe600668e0ce69e09,0xb1b0e030e080e031,0x8fe004f3e000fe0,0xbabab00fe05e0b44,0xbfe05e0d9ae032e0,0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9_2:=[[wh,w2,w0,w1,w5,w3,w4],[w2,w0,w9,w1,w5,w3,w4],[w8,w2,w0,w29,w5,w3,w4],[w8,w2,w0,wx,w1,w5,w3,w4],[w8,w2,w0,wx,w5,w3,w4],[w2,w0,wx,w5,w3,w4],[w8,w2,w0,w1,w5,w3,w27,w4],[w2,w0,w1,w5,w3,w27,w4],[37529424241186,w2,w0,w1,w5,w3,w4],[w8,w2,w0,w4t,w1,w5,w3,w4],[w57,w2,w0,w1,w5,w3,w4],[w8,w2,w0,w2t,w1,w5,w3,w4],[w2,w0,w2t,w1,w5,w3,w4],[w8,wl,w2,w0,w1,w5,w3,w4],[w8,wl,w2,w1,w5,w3,w4],[w8,wl,w0,w1,w5,w3,w4],[w8,w1j,w2,w0,w1,w5,w3,w4],[w8,w2,w0,w1,w5,w3,w2a,w4],[w8,w1y,w2,w0,w1,w5,w3,w4],[w8,wf,w0,w1,w5,w3,w4],[w8,wc,w2,w0,w1,w5,w3,w4],[w8,wc,w0,w1,w5,w3,w4],[w8,w2,ww,w0,w1,w5,w3,w4],[w8,wr,w2,w0,w1,w5,w3,w4],[w8,w2,w0,w1,w5,w12,w3,w4],[wu,w8,w2,w0,w1,w5,w3,w4],[w8,w2,w15,w0,w1,w5,w3,w4],[w8,w2,w0,w1,w5,w3,w7,w4],[wt,w8,w2,w0,w1,w5,w3,w4],[w8,wi,w2,w0,w1,w5,w3,w4],[w8,w2,wn,w0,w1,w5,w3,w4],[w8,wo,w2,w0,w1,w5,w3,w4],[w14,w8,w2,w0,w1,w5,w3,w4],[w8,w2,w0,w16,w1,w5,w3,w4],[w11,w8,w2,w0,w1,w5,w3,w4],[w8,w2,w0,w2u,w1,w5,w3,w4],[w8,w2,w0,w1,w5,w3,w6,w4],[w8,w2,w0,w1,w3,w6,w4],[wj,w8,w2,w0,w1,w3,w4],[w1p,w8,w2,w0,w1,w5,w3,w4],[w3b,w8,w2,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 1179) (nx := stop_x_8) (decHints stop_P 2677 [0x38e52eb1f1e2b2e5,0x55f3f956ebd1b0e5,0x9eb1fde2bde52e2b,0x2b551ebd4e593f55,0xc1e80e52e0d02fe8,0x80e0d002b24f01e9,0x1b0e86b6b82e9c7e,0x85e0d86f91e830e8,0x1e04e9c96f9c9c9e,0x1df8e56cfd5582e5,0xe550f0e52c0e53d,0x1dfee54d1df3e5eb,0xdf6d1df1e51efd5d,0x4b4b45bf8d1df7d1,0xe5ad1df555efd2e4,0xd3e52e83e44b4b44,0xfbe4740e7b8e43ef,0x42ebc2efd0dfe4a6,0x1df7b7bbb1e4bc1e,0x4bcbc44bcbcde4cd,0xe4bcbc44bcbc00fe,0xd6af2e58e4dd1df8,0x5ed1df0e538e51ef,0xf3e5fd1df0e50c0e,0xbc44bc1e1dfee598,0x1df3e1df2e1df1e5,0xc2e44b4b45e1df4e,0x4e56e1df53e4bc4b,0x7e1df56af544b4b4,0xc58e1df332e51e6c,0x33ab1e6c9e1df0c0,0xdfbe1df33ae1dfab,0x9e6cde1df0c0cce1,0xbabfe1df3ee1df33,0x30c0c0f1df30c0ca,0xf50df1e5b11df2e5,0xe3cee5331e53d1df,0xf1df40e540df0e52,0xdf09fe52f1df3e51,0xf1df220e52ebb3f1,0xb2823c3c5f1df224,0xbc6e7b1ea6f1df22,0x57f1df54e4bc7b44,0xf5441e4b42ea00fe,0xe356e38f1df5b11d,0x40df540df582e352,0x3caf1dfae39f1df5,0xdfbf1df76f2e33c,0xcfe3cf1df540df54,0x6f2e5331e540df91,0xdcce36c2e36b2e36,0x2fe5df1df91e3dc,0x4fe32e44b4b49e3,0x2c2c1e533c5502e5,0x3c3cae5ed1df71e5,0xef1df3e5000e63e5,0x8f0e3cff1df09fe5,0x20e52ebb3c3c2b2a,0xc3c2ea0e3c102df2,0x2df51e3cbc00e43,0x3e40e4b0e3c6e52,0xd2e50e02e42e3c6e,0x8e56c2eeb6b2eeb0,0xeb04fe50e91b0e53,0x402df6bf01e51e,0x7bf559eeb4d4d0e9,0xeb2e41ead02e48e9,0x1f1df8e4fd1df2e4,0xf3e42e4d1e5000e4,0x2fe54d4d7e5602d,0xe40e4b3ea7e44e4d,0x7e45e4b444b4b02f,0x400e4b8e4702df,0xd0e91e06e42e4d99,0x802df01e93eeb5e4,0x99eeb1e4d00902df,0xdf99ceeb1b0e935e,0x79f8554d4d8e9a02,0x8e57e1df857e82e5,0xe01e60e00e58f1df,0xe82e55e81e2b1e80,0x4b0e83c0e8b02df0,0x887e58e81e51e40e,0xb5e57e80e1558855,0x60e00e2bc02df0e2,0xe5d02df16e03e41e,0x4fe57d0df8551e04,0x4e5e02df551efe80,0xd0df2bf02df2b1e0,0xfa6f14d1df150e8a,0xef1df52f1df2e598,0xdf02fe2b602df115,0x9e2b112df2e2b012,0xe1312df1212df1e1,0xe1512df5412df152,0xe4712df11612df2,0x8e40ebc7e82e4b1f,0x8844887e41e00e7b,0xfe8ce4884488ae4,0x7b7b03e40ebc3e40,0x812df443ebcae400,0xb8e53357e82e58e4,0xe60e50cf855000e7,0x52e81e58e83e5000,0x2e82b2e21e52e81e,0x55de82e46606f1df,0x4b42e000fe5912df,0x7e82e5fbf855441e,0xe52e3c8e58e1df75,0xe8a8f2e80e00e60,0xe86e5a12df59e82b,0xe53e82e50e40e4b0,0x5ea1e52e83e50e85,0xe4d0e02e43e3c9e8,0x5e51e4dee50d1e54,0xdf44b12df4dbe52b,0xe12dfd12df1e5c12,0x122df4022dff12df,0x2df4222df1e41e4d,0x4d4e5422df53e432,0xf447e82e4bd0e41e,0xe49f1df8e49e1d,0x44b4b0e47e4d1e50,0x444b4b00fe44b4b4,0xe844887e4be85e4b,0x22df05e42e4d0e50,0x22dfce41e4b00bb5,0x8bd722df0e4b8e46,0x1e1df445d1df440e,0x55ff1df43f1df2e4,0xe42b4b44b2b43e4d,0x4822df554b4b44b6,0x22dfa22df4922df4,0x22dfd22dfc22df4b,0x4032df2e4df22dfe,0x3e4232df4132df1e,0x532df4432df332df,0xe4d732df2e4632df,0xebc6efd3e81e2b1,0xe7b747b7b1e17b7b,0xe2beb41e1eb47bb1,0xd2b2b0e82e2b4480,0xf4bb7b7b2e4bc2ef,0x2e2b822df0e4b12d,0xdf0e2b440e1c1ebc,0xb4b0e2b3c0e2b832,0x2e4be2b2efd440e2,0x32df7b7b2efd2ebc,0xfd41142e1a32df49,0xc6efd0e80e11e89e,0x747b7b1e17b7b0eb,0xceb41e1eb4721e7b,0xd551ebcb32df81eb,0xebc440e1c2ebc1ef,0xebc3c0ebcc32df0,0x2df11e81440ebc4b,0xe4c12df1e26e411,0x2e1fdfd2ebc922df,0xbcfdfd0e40e141ea,0xdf7b7b3ebcfdfd1e,0x51ea2e1e32df4d32,0x56e1c3356e1cdb2e,0x59c9c54e1c3e59c5,0x5940e10e570e530e,0x5f32df1c00fe513e,0xe1c0e52e1a22df6e,0x23e509fe1c5ea441,0x40e1c042df0e1c3c,0xc51c1c0ea0e41e4b,0xe1c142dfbe1c8e59,0xe50e40e4b0e1c3c0,0xc9c0e53356e1cdb1,0xe10e570e530e55e1,0x22df01fe513e5940,0xe5de1c5e2b47e2bb,0x2b242df1e2b41143,0x2c6d1df0720e035f,0xe1df72e1dfbb002c,0x5e3cabbb1e1ab2a,0x7d7d82b2b0e01e60,0x2e7d1e010e02e2b,0xbc22df0e0d12df1e,0x2dfbc1e2bfdfd4e2,0xe2b442df1c1e2b34,0x2b40e2b4b3e3c551,0x2e3c6e05e12e3c7e,0x4f15f20e2b1e01e1,0x55f7d1df64f7b7b2,0x3e1df7b64f64f55f,0xc7b7b3239b7b7b33,0x27b7b334f1df23c3,0x3821e3cfbfb102df,0xbf2fbfba8f233423,0xb2b802dfa1b21ba6,0x4f22bc02df215f22,0x2df45e5b7b7b64f6,0xdf642df824282554,0x522dfaae12df2742,0xe9b64f64f7bd22df,0xc2e3c2b2b3c2b2b2,0xdf842dfbc5e7b2ec,0xf64fbc264f64f942,0x64faa7bfda42df64,0xdfc42dfb42df7b7b,0xf42df2e42df9bd42,0x1ecc1c9b421c249b,0x2df4052df2ea0e2b,0x24d4d252dfa4b215,0xbb51df352df2b2b4,0x2b43e2b40e2b80e2,0xb40e2b1c0e2bbc0e,0xe2b4b0e2b13f2b2,0xf17b7b2b48f1e2b4,0x11f60dff60df8d1d,0x1e17b7b334e1df7b,0x3c3c1e7b3c3c7b7b,0xb902dfa1e1402df2,0x5b1ebb0e2b48f0e2,0xe22dfbb11f12df6e,0xe12e7b5e13cbe2b,0x552df7b452df7b7b,0xc6f1df2e3c1ea2e1,0xe2b1e3c334276f3,0xf002c2c5bf0720e0,0x2be1df75e1dfcd1d,0xf0e3cab9b7279bab,0x3e3caf1df35f1d,0x652df80e3c0e01e6,0xe3c13f3c3c551e3c,0xdf1c1e3cbc0e3c40,0xc4b3e3c551e3c752,0x1e02b1e02b2b40e3,0xf0e0022df1e02e9b,0x2e3c2e9b002bf22d,0xe0852df02ecc3c2b,0xca52df3c952df3c7,0xd3e41e01ecc1e3,0x4ce1df2e4eb2e40e,0xd944000e4bf1df8e,0xe01e2b3e42e2b5e4,0xe45e4d122dfce410,0xae43c0e4b52df01f,0xe4c52df01fe43e2b,0x2e402e480e4be4d8,0x1df8e4de1df2e4eb,0x49444e4d0e00e4cf,0x40e4b52e4d52df2e,0xe43c0e4e52df01fe,0xa7e4032df02fe416,0x52dfbe44d4d1e42e,0x3e1c41f43e1c8e4f,0x5e41c1c440e1c7e5,0xc0bbe41c1c441c1c,0x740e7b8e40ebc6e1,0x7b2e1bc07fe41be4,0x1c1ebc9e4852df7b,0xe3c1e0ac32f8e46e,0xc44162df3c062df1,0x7b0ebc3efd4ebc53,0x5e3c7b7b1e1c7b,0x12df1e032f4001e6,0xe02e43e84480e3c2,0x3c132df0e0222df1,0xfd3ebc2b2262df0e,0x1c4ebc6ea1c1c4fd,0xb3e3c551e3c362df,0x1ebcfdfd0e40e3c4,0xe02e42e3c2e02e3c,0x3ebc2c462df3ebc0,0xf0ebc440e80ebc55,0x1c3ebc2b0ebc562d,0x1f440ebc4b04e40e,0x7b0ebc6efd0e0ed9,0x1e7b007b7b1e1c7b,0xf1e091f4001e61e0,0xdf6e5bbc2efd312d,0xc2efd232df0e0322,0x66007b7b041c1c4b,0xf7b7b2efd3ebc2e4,0x1e400762df4662d,0x50f441ebc002e40e,0xebc3efd4ebc50e4,0xe419e41e00e7b8e4,0xb07e42b6862df0bf,0xe4962dfee4007b7,0x58e4a62df02fe43c,0xab0e53356e1cdb2e,0xc0e7b0e5ab556e1c,0x2df1c54e1c3e53c3,0xe513e5940e10e5b6,0x2df2e5c62df1c08f,0xf7b151e1c552e133,0xc2b1952df3c1b42d,0x7fe1c2e1d62df2e1,0x1c0ead552e1c3e50,0x62df41c44110e40e,0xf92f5444d4d1e1ce,0xf1c3596f58f7af93,0xd1df1c1c6b6bad1d,0x3c3cee1df36e1dfd,0x2df53c3c3537f1df,0x172df072df1e1cf6,0x2df702df1ead7bf5,0x2df58f7af92f5a0,0x1c1c5412dfe02dfd,0xf53c5912df5812df,0x2df372df1c1c272d,0x22dfadad422df547,0xf1c1c932df432df6,0xd42dfc42df3cd32d,0x72dfa52df3c452df,0xdc52df672df1c1c5,0x62df1c3cf52dfada,0x1cadada62df2e1c6,0xdf772dfadad3c0e5,0x72dfadad972df872,0x9c6e5d2f06fe51ca,0x1df31e5d3fd3f1e5,0x1b0e51b0e530e5fe,0xfae5512df3e590e5,0xe32df44a32df532d,0xb43c552dfe42df3c,0xb3e4762df43c44b4,0x53e1cab53e1c44b4,0xb0e1cb72df0e1c7e,0xe4b3e3cd2f8e1c2,0xe53356e1c01e50e4,0x3e5000e60e52e3c8,0x2df26e1632dfee51,0x2e5be1c5e10e3cf4,0xe53e1ccd43e1c1e0,0xe44b4b444b4b0e47,0x6e1c06e4b444b4ba,0x9e40e00e438e4344,0x1c3ecc1cc008fe41,713934]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9_3:=[[w8,w2,w0,w1,w5,w1v,w3,w4],[w37,w8,w2,w0,w1,w5,w3,w4],[wl,w2,w0,w1,w5,0xff44ff44ff44ff44,w3,w4],[wl,w2,w0,w1,w5,w3,w58,w4],[w2,w0,w1,w5,w3,w58,w4],[75058848482372,w2,w0,w1,w5,w3,w4],[wl,w2,wa5,w0,w1,w5,w3,w4],[wa6,w2,w0,w1,w5,w3,w4],[wl,w2,w4u,w0,w1,w5,w3,w4],[w2,w4u,w0,w1,w5,w3,w4],[w22,wl,w2,w0,w1,w5,w3,w4],[wl,w1m,w2,w0,w1,w5,w3,w4],[w2e,wl,w2,w0,w1,w5,w3,w4],[wl,wf,w2,w0,w1,w5,w3,w4],[wr,wl,w2,w0,w1,w5,w3,w4],[wl,w2,w0,w1,w5,w12,w3,w4],[wl,w2,w0,w1,w5,w3,w7,w4],[wi,wl,w2,w0,w1,w5,w3,w4],[wo,wl,w2,w0,w1,w5,w3,w4],[w14,wl,w2,w0,w1,w5,w3,w4],[wl,w2,w0,w16,w1,w5,w3,w4],[w11,wl,w2,w0,w1,w5,w3,w4],[wl,w2,w0,w2u,w1,w5,w3,w4],[wl,w2,w0,w1,w5,w3,w6,w4],[wl,w2,w0,w1,w3,w6,w4],[wj,wl,w2,w0,w1,w3,w4],[w1p,wl,w2,w0,w1,w5,w3,w4],[w3b,wl,w2,w0,w1,w5,w3,w4],[wl,w2,w0,w1,w5,w1v,w3,w4],[w37,wl,w2,w0,w1,w5,w3,w4],[w2,w0,w5a,w1,w5,w3,w4],[w80,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,0xffffa0a0ffffa0a0,w4],[wa7,w2,w0,w1,w5,w3,w4],[w1z,w2,w15,w0,w1,w5,w3,w4],[wi,w1z,w2,w0,w1,w5,w3,w4],[w1z,w2,wn,w0,w1,w5,w3,w4],[wo,w1z,w2,w0,w1,w5,w3,w4],[w1z,w2,w0,w1,w3,w6,w4],[wj,w1z,w2,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 1179) (nx := stop_x_8) (decHints stop_P 1592 [0xf1df2e4eb2e402e4,0x4c72df443c3c8e40,0xe49446e4d9e3c50e,0x732df0afe4612df3,0x43e3c2b4d72df8e4,0xe72df07fe44d4d1e,0xd0e3c5e45e3c50e4,0x30e41b0e431e44e4,0xb0e4f72df8e450e4,0xe404e44d4d00fe42,0xe00e7b8e432e4eb2,0xea08fe4712df9e41,0x4d4d9e4772dfbe45,0xe12e53e89e12e0b,0xfe0b7e1be0b70e13,0xb0b116e0b1bfe107,0x35e01e2b2e0ae10,0xbbe01b1e06e8ab0e,0x4fe004fe2b0cfe02,0xb0b14e0082df010,0xe0f2e0182dfde0,0x86e32e0b02df02b,0x2e32b6e31e082e35,0x6fe306601b2e32b,0x382df907fe3282df,0x1e2b2e833dcdc1e3,0x6fe890e31b01fe3,0xe2b33e008fe39e2b,0x2e8470df0e075e03,0xfe02b01fe01e81e0,0x482df19e02e2b03,0xbe2bce0d0fd0f1e,0xb2e89e0582df01be,0x91b0e835e95e81e2,0x8be2b04fe83e2b0e,0xfe0f8e9682df999e,0xfe11ee0f8af0e0e0,0x15e08ee0f885e004,0xfe1be004fe1ae06e,0xaf01883ee0f7e00c,0xf3e06e0b012df48,0x98eeb2ee0f1e90ee,0xf2e14eeb1b0e935e,0xe0fe0f0e9001782d,0xe18e9882df999eeb,0x10b0b01fe13e59c0,0xe11e81e59e1be0b1,0x102fe5be0b70e131,0xe0dcf0e07e0b10fe,0x2df04fe02e58e042,0xa82df006e810e098,0xe0d0f2e5b82df2e5,0x13fe01e9bae0ae5e,0x6e57e055003e5bcf,0xe0c82df2e0e0f3e0,0xce504fe02e58e042,0xe00d0efe06e8c6e0,0x85e001fe0b0e40d0,0x7e600660e07ee0f8,0xe0ae0bce5be07e0b,0x19e8b1f0e10afe65,0x11f11f1111f11f8e,0xe3d02fe10e88e1,0xe1ee8112df18ae17,0xd82df1e13e11f0af,0x130e1504fe1db8e1,0x202e157e15ae170e,0xe1013ed0f22fe12e,0x24f2b2bbe1e82df0,0x310e3d0e2b2c3e2b,0xb00e3d0e2bab0e2b,0xe2b5cff82df2b2b1,0x2e2b782df0e2b1b0,0xe22e9b1e02bc02df,0x2e0be2b3e0520051,0x2df11f2e3d2e11e6,0xf0011f200192df09,0xf392df112e08292d,0xb9b11592df9b492d,0x92df2e06e10b2110,0xf892df0e6792df06,0x2b7e0f5f2e0e0fe0,0xfd0f1e0992df19e0,0xe075e01e2bde0d0,0x2b02fe02b04fe0ab,0x2df01be03e2b004e,0xfe17e0bdce0a9,0xf2b2b5e002fe1ce,0x100fe0b6e13e04ee,0x41f13e11f7e009fe,0x10b0bee17e83e11f,0x13e11fdb3e1be0b1,0xb3e1be0b700e3d8e,0x11e11f03fe100fe0,0xf03e8ac2e07e0b6e,0x70e07e11f3e8b92d,0x212df04fe0ab0e0,0x3e11f11c92df09fe,0xe0d92df1be02e100,0x1e11fce0d0fd0f1,0xe11f2c03e11f05fe,0x1f11f000e11f7e83,0xfe00e111f11f2e01,0xe03e11f2c2e0ed00,0x12df04fe0ab0e070,0xfe06e8c11f05fe03,0xe850f50f0e81e113,0x1101fe08e17e11f3,0x115fe00ffe108fe0,0x1311d0fd0fbe1db1,0x1e1331e11ed0f30e,0x30e130e180e1fbfb,0xf3e15ae1e92df0e1,0xdf1552e01e1d0fd0,0xf2afe18102e1f92,0x2df3e10e0bae13ed,0x6f68f0e0e0f2e10a,0x2c02c03093f42f19,0x82df3082df01b030,0xdf0fbfb582df0302,0xdf02a2df130311a2,0x1882df01b01b0682,0x2dfd02df68f042f,0xdf3a2df5e0412dfe,0xe11e05a2df0114a2,0x2df01492df392df2,0xed0f5e11e05e1a9,0x7a2df666a2df2e0,0xaf2e0ba2f06fed0f,0x302c02c0300e59c9,0x1b0901b030301b0,0x12df559af055901b,0xf0d82df0020f9e05,0x3de0660020f592d,0x8e0ab0e030e0ab0e,0x3303fe1de0a2fde1,0xe19e06e1be01b2e0,0x30e0cd0e039e00ef,0x1ae001fe18e080e0,0xde0b6e101fe002fe,0xfe0b42e03e10dfe0,0x80e08a2df0e0801,0xf3e05ee0f98e090e,0x9a2df13fe0b612d,0xfe67e02b011aa2df,0xf0e0bba2df0b0b07,0x1b0e0300fe69e0d0,0x600668e080e030e0,0x1fe0b46e06e0b7e,0x6fe0b712df01fe0,0xb5e6c0dfe813fe0,0x5e80066003300b33,0xe81e31b0e81e3ab,0xbca2df33be81e0c9,0x80e01e0b00da2df0,0xabab0e30e86e6c7e,0xe0c0e81b00e30e8,0x339e89e2b0cfe890,0x2e1fa2df0bea2df,0xf2e32b6e312fe81e,0x1afe32e0b6600b2d,0x880c0c8e8331e0c9,0xe82e0c0e37e97e0c,0xb1e0c003301e908f,0xc0c8e91b2df77cee,0x71b1b3e38005e2c0,0xe008fe72e077000e,0x1eabce38001e30cf,0xe2c0dfe02e301fe7,0xfe37e0333e2c883,0xe0770077be01eab0,0x336e709fe005fe72,0xeeb9e02b2df02fe7,0x4000e4993e0c8005,0xe46e0c20fe0ae0b4,0xe02e0c1e02e19e08,0x333eeb883eeb0bf,0x449e08e46e0c7e,0x43eebdc9e0ae0b44,0x2cbe0be0c6e00ffe,0x2df0e3ca2df0e30e,0xb2df0e31b04fe3ea,0x1e08e32e6b005051,0xe06601e32b2df6e3,0xe3da2df1e522fe32,0x590e31bbe3fa2df0,0xe06605e31e06e33e,10]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9_4:=[[w1z,w2,w0,w1,w5,w1v,w3,w4],[w2,w0,w4v,w1,w5,w3,w4],[w81,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,0xffff5050ffff5050,w4],[w2,wa8,w0,w1,w5,w3,w4],[w1j,w1m,w2,w0,w1,w5,w3,w4],[w1j,wf,w2,w0,w1,w5,w3,w4],[w1j,w2,w15,w0,w1,w5,w3,w4],[wi,w1j,w2,w0,w1,w5,w3,w4],[w1j,w2,wn,w0,w1,w5,w3,w4],[wo,w1j,w2,w0,w1,w5,w3,w4],[w1j,w2,w0,w1,w3,w6,w4],[wj,w1j,w2,w0,w1,w3,w4],[w1j,w2,w0,w1,w5,w1v,w3,w4],[w2,w70,w0,w1,w5,w3,w4],[w5b,w2,w0,w1,w5,w3,w4],[w2,w15,w0,w1,w5,w21,w3,w4],[wi,w2,w0,w1,w5,w21,w3,w4],[w2,wn,w0,w1,w5,w21,w3,w4],[wo,w2,w0,w1,w5,w21,w3,w4],[w71,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,0xffaaffaa00000000,w3,w4],[w2,w0,w1,w5,w21,w1v,w3,w4],[w2,w0,wa9,w1,w5,w3,w4],[w2,0xcc44cc44cc44cc44,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w8p,w4],[w2,w0,w1,w5,0xff55ff5500000000,w3,w4],[w22,w1y,w2,w0,w1,w5,w3,w4],[w22,wc,w2,w0,w1,w5,w3,w4],[w22,w2,w15,w0,w1,w5,w3,w4],[w22,wi,w2,w0,w1,w5,w3,w4],[w22,w2,wn,w0,w1,w5,w3,w4],[w22,wo,w2,w0,w1,w5,w3,w4],[w22,w2,w0,w1,w5,w1v,w3,w4],[w2e,w2,w0,w1,w5,w3,w4],[w2,w0,w1n,w1,w5,w3,w4],[w82,w2,w0,w1,w5,w3,w4],[w4q,w2,w0,w5,w3,w4],[w2,w0,w1,w3z,w3,w4],[0x5555ffff00000000,w2,w0,w1,w5,w3,w4],[w1m,w2,w0,w1,w5,w2a,w4],[wc,w1m,w2,w0,w1,w5,w3,w4],[w1m,w2,ww,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 1179) (nx := stop_x_8) (decHints stop_P 1692 [0x800e3ce0b44003e4,0x3eeb1b2e07e2c3e3,0x4b2df03b2df1afe4,0xeeab0e309fe77e0,0xe47efd548848849e,0x40efd5e6c1e48332,0x46b2df335b2df433,0xab1efd3e6c440c0c,0x1b7b2dfabab1e3ab,0xfd941e0c941b41e3,0x333e6cfdfd1e6c1e,0x4abab9b2df48b2df,0x6c543eb1f40c0c1e,0xe2babab0e30e2b8e,0xe0c0e2b1b2b0e30,0x336e40e2b82b2b91,0x9e6c9e2b3e6c1e48,0x2e1bb2df4ab2df33,0x2c86e32e04044114,0xbae31e01e670df1e,0x32e4660cb2df2e32,0xc0e9331e0c91afe,0xe0c3e06e0b40481e,0xe97e0c990c0c1e90,0x3301e96e0c0e37,0xe9db2df77de0c0e9,0x443e0670df0e08,0xe0eb2df03fe0ae4,0x1eab9e36e8fb2df,0xfe73e46e78e304fe,0xe400440e04e50f14,0x7e47e6006603fe0a,0x3e40e0c07fe49e0,0xe2c02fe03e43e65e,0x1b1b3e30c2df005,0xcfe710e05b2df0e,0xabce38001e30cfe0,0xc11fe77e300be71e,0x333e2c1c2df03e2,0x1eabce38001e37e,0x9fe72b0e06b2dfde,0x336e7000e706fe00,0xeeb9e02c2df06fe7,0xe0993e0c3c2df005,0xeebdc9e0ae400440,0x6e08e46e0c0efe06,0xe42e0c2e03e40e0c,0x4c2df03eeb04fe08,0x8001e0c7e0333eeb,0xe40044be08e43e0c,0x6e03e40e0c17fe0a,0xe2c02fe05e41e0c,0xab2df0e38b2df0e3,0xfdb2df0e31b04fe3,0xb6b1e300812df0c9,0xe36b6b1e31e07e36,0x30e06601e32c2df2,0xe39b2df0e32c28fe,0x490e31bbe3bb2df0,0x5e0d3fd3f1e30040,0x6601e3d3fd3f1e3,0x3ce400443e09e30e,0x7e2c3e35c2df00e,0x6c2df6e40e718fe,0x6fe38ae77e07c2df,0xe6b10fe59e0eeab0,0xe8b0e51b50e30e5e,0x5de6b5e2b7e6b910,0xe5ee6b7e541143e,0x5910e8b0e51b10e3,0x8c2df3317e6b04fe,0xe041143e59e6b5e1,0xce383e19e03e100f,0x75006e350e00ef2f,0x37e02cfe76e102fe,0x6e350e00ef0f00fe,0xe1be03e703fe0500,0x332e08c2df2e02b2,0xe409fe0fcfc0dfe7,0x4e8b0e902fe114f,0x1e9ee020fe1ce050,0xe902fe100fe0dc00,0xfe403fe05004e8b0,0xf8e508fe019fe10b,0xe3fb8e32b0e39c2d,0x9e306fe5900e8ba,0xcfe58e3be6b2e466,0x33051e8b556e10,0x8e509fe6b4e8b0e9,0xe48b8b0e93e8b0e3,0x11ac2df1e41e01df,0x3ec8f0e314fe77e0,0x2e9be3502e399ae7,0xc11550b55ce01b00,0x2e0b3355e0b812e9,0xf3310e6b1e9c5e6b,0xb2e9c5e6b2e1bc2d,0xb911b0b1e31b12e6,0x10b3e9cde6b911e8,0xe2b1ed0f80e2b0b1,0xe6b2e0b3356e0b51,0x2b1b2b0e30e2b01f,0x5e2b7e6b910e8b0e,0x50b110b3ed0fde6b,0x35abab0e34e0b50b,0x35eab1e0b82e352e,0x770bcc2df2e32b4e,0x3fb8e304fe6b2e0b,0x7e0b401331e8b9be,0xb0e92e080e8b0ecd,0x33091e8b996e18b8,0x6e8b06feeb1e8b00,0xb8b0e93e8b0e38e9,0xb770b0b0e75eab8,0xbdc2df1e0bee7ae,0x70bfe0b3e5ee310e,0x44ecd12fe70e0b7e,0xb44ae0b440b0b0e,0x4b444b4bce0b440b,0xb4e4b0ecb00fe44b,0xbcb08b8b0efe40b0,0xe48b8bce41e4b00c,0x2df13e30eab4b4b7,0xe704fe11b1b3e3ec,0xf2ff2fce17d7d0bd,0xef2fce3db3e17e7,0xf73e311fe74e1de7,0x70eab1b1b3e3fc2d,0xcfe72b0e7bc2df0e,0xef0f02fe340e70b0,0xf0ff0f5e72e28e70,0xfe7334e70ef0fae7,0xdf115e98e7fcfc02,0xb04fe1993e8b0d2,0x302fe11afe0b110b,0x8b117e416fe170e1,0x12e93e8b1d2df13e,0xdc3e0b110b0b04fe,0x5111e8bbe14e46e9,0x102fe4ee144110e4,0xe0b440b0bde40bfe,0x7993e32d2df40e3c,0xf2e717fe43e91bae,0x9fe70e44e7113d2d,0xe505fe73ec8f0e30,0xf05fe32b0e366f3,0x300fe54d2df932e6,0x8fe31e60f9e31e0,0xaf55982df55aaf55,0xf2c2c58982df558a,0x1b1b50efb2e5eb2d,0xc2c6d2df0e55d2df,0xd2df8d2df57d2df2,0xf1e1bad2df3efb59,0xdf1e2c3cd2dfbd2d,0xd2df3ed2df553dd2,0x2df0e2df5efb553f,0xe2df0e1b2e2df91e,0xdf2c594e2dfdcdc3,0x1b1b6e2df2e2c5e2,0x2df1b1b52efb2c2c,0x50e2b80e2b1e1b7e,0xe2b310e2c0e2b1e,0xb0e2b5efbab0e2b3,0xdf115151e2b910e1,0x2df1150efb2e5fb2,0xe10e1b111bae2b8e,0xb1e13efb1e11e2c2,0x5921df502fe6c1e1,0xb1b50efb2e5a82df,0x1efbab33ab9e2df1,0xfbbe2df1b1bae2df,0xaf51e1b31b1bab3e,0x51efb7e6bb82df5b,0xefb5e6bce2df1b1b,0xbee2df1b1bde2df1,0x91e1b1e8bfbfbde6,0x1b991b1b991b1b0e,0xb5e97eeb1b1b991b,0xe92e06e0b4045e1,0xb6e1b1e91eeb1b1b,0x2df803fe5de1baee,0x1e81e56e800fe5fe,0x60f0e007fe0b660,0xfe44b4b004b4b3e,0xe2df0e05d2dfbe00,0xdf2e49e2df006e88,0x51e05e01f92e4ce2,0x6e61e4de0be42e05,0xc0f2df775e30bfe0,0xe76d2df0e7333e2,0xae71eabce36b2e71,0x30e2c0e040400440,0x2c09fe72c2c4e7ae,25159470]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9_5:=[[wr,w1m,w2,w0,w1,w5,w3,w4],[w1m,w2,w0,w1,w5,w12,w3,w4],[wu,w1m,w2,w0,w1,w5,w3,w4],[w1m,w2,wn,w0,w1,w5,w3,w4],[wo,w1m,w2,w0,w1,w5,w3,w4],[w14,w1m,w2,w0,w1,w5,w3,w4],[w1m,w2,w0,w2u,w1,w5,w3,w4],[w3b,w1m,w2,w0,w1,w5,w3,w4],[w2e,w2,w0,w1,w5,w2a,w4],[wf,w2,w0,w1,w5,w3,w2a,w4],[w2,w3x,w0,w1,w5,w3,w2a,w4],[w2,w3x,w0,w1,w5,w3,w4],[w2l,w2,w0,w1,w5,w3,w2a,w4],[w2l,w2,w0,w1,w5,w3,w4],[w2,wn,w0,w1,w5,w3,w2a,w4],[wo,w2,w0,w1,w5,w3,w2a,w4],[w2,w0,w1,w3,w2a,w6,w4],[wj,w2,w0,w1,w3,w2a,w4],[w2,w0,w1,w5,w3,w5t,w2a,w4],[w2,w0,w1,w5,w3,w5t,w4],[93823560581120,w2,w0,w1,w5,w3,w4],[w2e,w2,w0,w3n,w1,w5,w3,w4],[w2,w0,w3n,w1,w5,w3,w4],[w2e,w2,w4i,w0,w1,w5,w3,w4],[w2,w4i,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w2a,w4],[0xaaaa00000000,w2,w0,w1,w5,w3,w4],[w2e,w2,w0,w1,w5,w3,w83],[w2e,w2,w0,w1,w5,w3,w2o,w4],[w2e,w2,w0,w1,w5,w3,w2o],[w2,w0,w1,w5,w3,w2o,w4],[w2,w0,w1,w5,w3,w2o],[w2e,w1y,w2,w0,w1,w5,w4],[w2e,wc,w2,w0,w1,w5,w3,w4],[w2e,w2,wn,w0,w1,w5,w3,w4],[w2e,wo,w2,w0,w1,w5,w3,w4],[w2e,w2,w0,w1,w3,w6,w4],[w2e,wj,w2,w0,w1,w3,w4],[w2,w0,w1o,w1,w5,w3,w4],[w6u,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w4p,w3,w4],[w2,0xaaaaffff00000000,w0,w1,w5,w3,w4],[w1y,wf,w2,w0,w1,w5,w3,w4],[w1y,w2,ww,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 1179) (nx := stop_x_8) (decHints stop_P 1733 [0xe7553e31f2df73e3,0xe730bfe72e40e00,0xe36b2e710e77d2df,0xe7ce32e27e71eabc,0x2df3e518fe72c2c7,0x4fce3db2e710e78d,0x2f2df774e33e50e7,0xe33f2df706fe58e7,0xbfe7441e70e57e73,0x2e53e34f2df73e32,0x50bfe76e55f2df07,0xdb2e710e79d2df1e,0x4f8e58e70e74fce3,0x10fe755be76e30e7,0xe1b6f2df00e1b3e0,76010144513526163,0xf2e4ae2df2e0eb2e,0xd1e05e5d92e4de2d,0xe40e7ae007fe45d5,0xbfe07e1b1e49e0e,0xb90e07f2df002e1b,0xfbe0ee40e77e01e1,0x2e0eb2e010e0bd2d,0x2e4ee2df2e4be2df,0xce0de492e0dc5e09,0x308fe01b1b6e01e4,0xdf442e53e341f43e,0x5e477440e73e58f2,0x410e45e2df1e4ee7,0xe47e71eabce3db2e,0xe01afe70e48e700f,0xf3e1b10e06e2df3,0x3eb002e33e1b50f5,0xe08e309fe01eabce,0x3cd03e332fe71e65,0x3e59f2df002e53e,0x5fe74b4b004b4b0e,0x2e010e07e2df1e00,0x302fe00e74fce3eb,0xe5fbfbee520fe78e,0xfe0b6605e36e802f,0x5e07e0b7e600660d,0xe0b0bfe01e54e01b,0xf2df2e0af2df2e01,0x89e0be50bfe61e0b,0x2dfee3ee83e306fe,0xfe3001e60076f3cf,0xe32e0b660cf2df05,0x2b3310e3df2df18f,0x80e2b81e2b52b80e,0x2df833acab11ab1e,0xab0e80e2b1e811af,0xe30e2babab1e31e,0xb90e2b1b0e2bacac,0xe16e32e2b0e37e2,0x2e1ff2df3ef2df33,0x2dfee301fe8311ac,0x3de8001e6002b3cf,0x5e3cf2df8e37e83e,0x3df18fe32e0b660,0xe856f1df331e54f0,0x31eab1e82e35f7f1,0xc3c1e33c3cabab1e,0x3df1e54f9103df3,0xb3e86f1df88f7f92,0xfbf2df8333cab33a,0xb33abab883854f54,0x54f303df3c1e33ca,0x4f54f6e3403df54f,0xb603df3503df3385,0xf54f3c354f54faba,8972796918891348,0xdf0e030e030e095e,0xdf2e012e08e0b703,0xe0b0afe03e81f303,0xb67e05e81f98e09,0x30e030e095e001fe,0xe0b11fe0803df0e0,0x2e0403df2e012e01,0x9e0b09fe081f81f,0xfb3e0912df0f4fbe,0x31e03e31b1b1e30e,0x3df2e3ef2df3fb6e,0x4fe33e06601e350,0x1e1b903df7e31efb,0x30efb3e050515fe3,0xf2df6e31e01b1b1e,0x33e0660603df2e3f,0x16fe0331e1b901fe,0xdf2df001e60e05e3,0x13fe61e0003df2e0,0x1e04e31e81f15fe3,0x2e81f2e06e0b4043,0x1e92eeb0e81f1e9,0xe92b6a03df990033,0xf3302feeb81f81f3,0xe90e81f02fe9903d,0x3df3e81e30e81f1,0x6fe8903fe32b0e3b,0xe09e5de3deeb5e30,0xe0c03df005fe32b1,0xe0de310fe0d03df2,0x5510fe0ae32eabb,0xe51e080558050055,0xb33abab001e34e02,0x808030066001e30a,0xe39c9ce03df0eab,0x1b0abab6b6bf03df,0x901b01b0901b01e3,0x3df3013df31e06e3,0x2e366f8e0660011,0x2e0213df007fe30e,0x7fe311fe0313df,0x580e2b0cfe07e39e,0xb4e02e52e053e2b5,0xb1e30eab0e2b83e2,0xe2b1b00e30e2baba,0xb0e37e2b90e2b1b0,0x3413df11e06e32e2,0xe3be81e02e1513df,0xf76f2e32b6e37e83,0xe54e81f1cfe31e81,0x3fe32b0e3613df3,0xeb9e302fe54d2df9,0xe3c03df3e5be3de,0x2df60f03fe3213df,0xf9e31e0300fe54d,0x44003e408fe31e6,0x60f2e30e60f9e37e,0xe4b0e05e315fe03e,0xefe310fe01e61e01,0x13df0e3d03df3e50,0xfe560f60f03fe33,0x4b09e30e001f01f0,0xe0b40404fe32e44b,0xf992e60f0e1b2e06,0x3301e92eeb1e60,0xf2e92b4b713df99,0x813df3307feeb1e6,0x60f2e90e60f04fe9,0x82df5e21df51e31e,0xf331e5ababebeb3c,0xbebeb39560f01f01,0x901f3301fab33aba,0xb5e399a13df913df,0xc13df3b13df330ee,0xf855301f31e9abab,0xe516fe804fe5fe2d,0xe44e1bae46601,0x1e60f3e06e47e044,0x4b4b004b4b3e0900,0x9e000fe49e000fe4,0xf0e0311fe06e61e4,0xe490e030e0d13d,0xe60f3e06e47e0440,8976830075801601,0xefe03e60f5e8c9e,0xe030e0e13df0e03,0xe06e47e044003e49,0xfe467e09001e60f3,0x60f6e01e413fe001,0xf0e30e1b08fe060f,0x5fe3413df0e3013d,0x3df813df1e3dcdc0,0x3fbfb1e33e0505b1,0x6601e3fb6e31e03e,0x3113dfbe508fe300,0x22f22fce3513df0e,0xe505fe3c13df91e3,0xcfae06605e31e03b,0x8f8851cf88a8f881,0xb8dc2df852f3e85a,0xf1e81b1bf13df1ef,0xdf52f123df88023d,0xf3efb52f323df223,0x3df523df1b1b423d,0xdf0e86c6c723df62,0x52f3923df6b6b823,0xf3b23df3a23df52f,0xb9c23df5efb52f52,0x3df852f9d23df1e1,0xc1b1bf23df2e2ce2,0xdf1b1b52f2efb2c2,0x2b0e80e2b1e1b033,0xb30e2b310e83e2b5,0xe1b0e2b5efbab0e2,0xf1e80e2b82b2b910,0x133df1efb811c70d,0x1e2c5e11bae2b811,0xdf1e1b1e13efb1e1,0x3e6b2e8a12df8ee0,0x6b81b1b233df1efb,0xf1b1b333df1efb5e,0x1e8bfbfbde6b433d,0xb40431e1b0e91e1b,0x991b1b1e96e1b6e0,0xb5e1b5e97eeb1b1b,0xb1b0e92e1b1e91ee,0xe081f0e0be1bbe71,0xb133df0e0f13df3,0x66be06e5233dfae,0xe0ce59e07e0b7e60,0x6e80afe65e01e0bc,0xdf0e7333e8533df7,0x31e51f4e310e7023,0x37e7de8ae71eab7e,0x7fe72e809fe75e83,1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9_6:=[[wr,w1y,w2,w0,w1,w5,w3,w4],[w1y,w2,w0,w1,w5,w12,w3,w4],[wu,w1y,w2,w0,w1,w5,w3,w4],[w1y,w2,wn,w0,w1,w5,w3,w4],[wo,w1y,w2,w0,w1,w5,w3,w4],[w14,w1y,w2,w0,w1,w5,w3,w4],[w1y,w2,w0,w2u,w1,w5,w3,w4],[w3b,w1y,w2,w0,w1,w5,w3,w4],[wf,w2,w0,w1c,w1,w5,w3,w4],[w2,w0,w1c,w1,w5,w3,w4],[w35,wf,w2,w0,w1,w5,w3,w4],[w35,w2,w0,w1,w5,w3,w4],[wf,w2,w0,w1,w5,w3,wan,w4],[w2,w0,w1,w5,w3,wan,w4],[0x55550000ffff0000,wf,w2,w0,w1,w5,w3,w4],[wc,wf,w2,w0,w1,w5,w3],[wf,w2,ww,w0,w1,w5,w3,w4],[wr,wf,w2,w0,w1,w5,w3,w4],[wf,w2,w0,w1,w5,w12,w3,w4],[wu,wf,w2,w0,w1,w5,w3,w4],[wf,w2,w15,w0,w1,w5,w3,w4],[wf,w2,w0,w1,w5,w3,w7,w4],[wt,wf,w2,w0,w1,w5,w3,w4],[wi,wf,w2,w0,w1,w5,w3,w4],[wf,w2,wn,w0,w1,w5,w3],[w14,wf,w2,w0,w1,w5,w3,w4],[wf,w2,w0,w16,w1,w5,w3,w4],[w11,wf,w2,w0,w1,w5,w3,w4],[wf,w2,w0,w1,w5,w3,w6,w4],[wf,w2,w0,w1,w3,w6,w4],[wj,wf,w2,w0,w1,w3,w4],[w1p,wf,w2,w0,w1,w5,w3,w4],[wc,w2,w0,w1a,w1,w5,w3,w4],[w2,w0,w1a,w1,w5,w3,w4],[wc,w33,w2,w0,w1,w5,w3,w4],[w33,w2,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w5,w3,wao,w4],[w2,w0,w1,w5,w3,wao,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 1179) (nx := stop_x_8) (decHints stop_P 2124 [0x7be83e3633df73e3,0x10e7123df1e80afe,0x87e71eabce36b2e7,0x8fe7886e7337e76e,0x10e7223df0e70e31,0x76e380e70e62fee3,0x57e72e28e7733df7,0x32e78702e7833df7,0xb0b1e70e62f6e73,0xe3933df73e32bfe7,0x33df51e7881e7883,0xdf0e7309fe72eaba,0x70e62fee310e7323,0x335e73e62f5ebb8e,0xe010fe762f62fae7,0x93e1bb33df00e1b3,0xe0b10e0423df0e09,0xdc5e092e0b333dfa,0xe76e00afe0b92e0,0x7e1b1e0b9e0ee0b,0xc33df002e1b0bfe,0xe0b0e77e01e1b90e,0xe0b10e0523dfbe0e,0x2fe092e0b433dfa,0x1b6e01e0b8e08e0b,0x341f0b3e308fe01b,0xe7d33df0b0b8e83e,0xbee75e0b770b0b0,0xb4e310e0be23df1e,0xb7e71eab8e3db0b0,0xafe70e0b4e704fe0,0x3e810e0f23df3e01,0xab01fe33e850f50f,0xe65e08e0b09fe01e,0x83e3cd03e332fe71,0xe0e33df2e082e08,0xfe7043df0e0f33df,0xe310e0033df1e006,0x78e0b02fe00e62fe,0x8eeb2b1e69e520fe,0xe53e6143df5e65e5,0x9b3eeb04fe63e0d4,0xe64e59e62e94e61e,0x65508fe62e0d1e98,0x2e51e6862e0d6655,0xf0e5143df0e0d2e6,0x43df5343df66243d,0x3df643df65543df4,0xdf96943df843df74,0x5361eeb363e0da43,0x361b6553b43df365,0xe0d86f923f61b636,0xd43df7e6c43df654,0x5e0d6f43df5e43df,0x8e66e50d2e60d0e6,0xe55ee0f1e98e62e5,0xe5be65e5aeeb0e62,0xfe62e93e62e16e6e,0x3e2b3ee0f81e2b0b,0xb0e2b30e2b360eeb,0xee0f1b0e2b30e2ba,0x2e51e62b2b52e2b5,0x5e2b053df7e2b4e6,0xf5153df16e60e199,0x663e01e62e1253d,0xe54e02e1bde57e60,0x1e64e01e56e008f,0x5050afe90bfe62e,0xb1b2e81f2e33e52e,0x53df2e32bae31e01,0xae81f18fe31e81f3,0xf0e0453df8e030e0,0xfe9653df59e0553d,0x9e57e600661e001,0xfe51e001f1e91e,0xdc0cfe65e01e56e0,0xe5be9753df2e84e,0xe51e801fde5143df,0x3df853df01e51e8b,0xe5a53df555e8095,0x3eebb53df0c65e0c,0x10eeb243df0eeb33,0xe10eeb3e0c6b2eeb,0x8770e5c0eeb5c5c0,0x44c53df0c00e0c0e,0xb12df4ecf010050c,0xc1e02e40c0eeb0e0,0xe61f2e0c2eeb2e0,0xe0cd53df0e0c44,0x5c5c2e10c9eeb0e,0xf772eeb8e0c0eeb0,0xe0c6e7f53df4e53d,0xe0c553e0c063df63,0xe61f3e0c2e40e00,0xe0c163df0e0c44,0x60e15eebdc0e0c0e,0xe18eeb10eeb343df,0x8770e5c0eeb5c5c0,0xe0bc12df4fcf220e,0x1e0cebeb2e0c2e06,0xc1eeb0e22e1ebeb,0xcebeb1e0cebeb1e,0x7363df4263df773e,0x1f10e5443df3e56e,0x3df8b64e8b2e5ee6,0xf220e970e530e546,0x52e12e907fe5431d,0x8b1e91e2441e8b0e,0x8b023e504fe61f4e,0x8b1e92e8b563df0e,0x63df63e8b3e9dc8b,0x763df08b2e53e8b6,0xe8b863dfbe61f6e5,0xe5543df0e58e8b00,0x970e530e5de61f10,0x1fe5531df9b9b0e,0x9719b1556e61f2e9,0x1b7e99e61f3e8b1e,0xe1b50e0963df005e,0xe1007e600660e01,0xe050e0a63df00fe6,0xe080f04fe0d12df3,0x8b1e0b63df2e0eb2,0x1e1ce0551e0c63df,0x1b0afe66e0d63df0,0x43df643df662b00e,0x5c053df2b666bf07,0x30361e5c2c02c05c,0x1b1b1e5c1b1b5c5c,0x330033665e63df00,0x3df0073dff63df66,0xe12df2caf222d85,0x2d0e0420046e5b2e,0x2e9b005c853df2e,0xf3e0173df20d63df,0xdf0c6e5c1e2d273d,0xf000c200473df373,0x673df5c2e0eb573d,0x73df9b873df773df,0xb428b249ba73df09,0x173df80f21e2d8b9,0x115e2d99b73df2e0,0x11d73df6c73df655,0x3df04155e73df036,0x183df200083df0f7,0x410c11e00c10e055,0x2d173df2418b18b1,0xdf843df66118e80f,0xc2b2b66402df0943,0xc5c1e11e5c1e15c5,0xdf01b1b1e5c1b1b5,0xdf2731df2280f953,0xf3e80f5e5b2e0f12,0xf0173df206e1953d,0xe5c1e80f1d00283d,0x83df5c383df11e06,0x83df03e1b1e02e14,0xb9e02d7e0553e1b5,0xdc5e0551e0683df8,0x7e600663e092e0,0x6fe0022dfee60e7,0x62e0283df2e01e9b,0x9e0883df0783dfde,0x3df4e986f1e90edc,0xf042e98005dee9a4,0xe06e0b122df4831d,0x3df01e9deeb0edc1,0x983df995eeb01d27,0x53e8b41f63e8b0e9,0xe8b3e5a83df442e,0xb448b8b5e48b8b44,0xf10e4c43dfce48b8,0x70e5c8e40e0c6e61,0xc2e10c0afe44e0b7,0xc445e0c0e4005c5,0x663e07e46e61f1e,0xebb83df00eeb1e60,0xfee60e70e07e0c3e,0x50e0c83df3e0222d,0xe83df0d83df06fe0,0x61e02e2774003e0c,0xe0551e0f83df8b6e,0xc03e0c05fe01e0cc,0xc0c6e0553e0c2,0xe61f0c0c2e00c0c,0xc2c3e6006601fe0,0x322dfee60e70e03e,0xe65e047740c09fe0,0xf10e5d43df3e50df,0xab556e8bab556e61,0x4e8b3e5770e5c0e5,0x1df550e9093df8b6,0x8b193df8b0bfe5c3,0x5c051e8b552e153e,0x3df1783df01673df,0x8b1e9393df2e8b29,0xae8b3e507fe61f0e,0x43df657f05edcae9,0x61f30153df67bf0e,0x1b1b30301b1b301e,0x593df61e8b493df0,0xdf5eaf05dca53df0,0x8b8b693df56e0422,0xfa53df3edc793df0,0x73df0263df00e53d,0x83df0383df873df7,0x993df8b8b893df8,0xe61f1e01edc983df,0xca93df1e01e91e01,0x3df7e5dc06fe51ed,0x52c0e5253df0e5f4,0x50e91b0e530e530e,0x53df2e9ae5e31df5,0xdf973df0363df00f,0xe022f22f0e900483,0x7e53e1bab03e1b9,0xfc93df0e0b93df0e,0x7e60066ee0dc8e61,0x2e16e0de59e07e5,0x7e901fe64e0a73df,0xb5e98e82b1e4b9e8,0x5e4b0e84e4b884b4,0xe4b3e802fe4b4e4d,0x1e4b0e0bbd93df01,0x3df0e4b06e4b8eeb,0x4bceeb1e4d4e4be9,0x880e4b8e9f93df4b,0x4b1e83e4d54b884b,0x3df0e81e4b84b82e,0x2a3df4b1a3df880a,0xa3df4a3df4b3a3df,0xf3e4d7a3df6a3df5,0x34b9934b1e838a3d,0xf34b1b9a3df9934b,0x84b5e4d1b4b3aa3d,0x3df8ca3df4bba3df,0x3dfea3df4b2eebda,0x4d1b3df0b3df4bfa,0x80e4b5e84d0e4b5e,0xf1e4b884b4b5e9ae,0x8e84d4b4b6e8753d,0xe00e4b2b3df8e4b,0x4fe4b3e80e94ebd,0x1e4b0e013b3df6e1,0x8e94b3df4b4bceeb,0xe2b52b2b5ebd4b4b,0xb0e2b30e2b310e83,0x5ebd1b0e2b30e2ba,0x82e2b82b2bf3f92b,0x53df4b84b82e4b1e,0xe19901fe2b1ebd7,0x4b2e16b3df15b3df,0x2e18b3df4b7b3df1,0xb4b3e01ebd9b3df9,0xe1bbe97e04b4b004,0xe4b1e00dfe4b4e02,0xcfe03e61e4b4e01,0x2e60f1e93e000fe9,0x1e1b86e32e04b04b,0x3df2e32bae35e60f,0xe60f19fe31e60fab,0x4e60f4d2df934]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9_7:=[[wc,0xaaaa0000ffff0000,w2,w0,w1,w5,w3,w4],[wc,w2,ww,w0,w1,w5,w3,w4],[wr,wc,w2,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w5,w12,w3,w4],[wu,wc,w2,w0,w1,w5,w3,w4],[wc,w2,w15,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w5,w3,w7,w4],[wt,wc,w2,w0,w1,w5,w3,w4],[wi,wc,w2,w0,w1,w5,w3,w4],[wo,wc,w2,w0,w1,w5,w3],[w14,wc,w2,w0,w1,w5,w3,w4],[wc,w2,w0,w16,w1,w5,w3,w4],[w11,wc,w2,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w5,w3,w6,w4],[wc,w2,w0,w1,w3,w6,w4],[wj,wc,w2,w0,w1,w3,w4],[w1p,wc,w2,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w5,w1v,w3],[w2,w0,w3f,w1,w5,w3,w4],[w2h,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w2n,w4],[wag,w2,w0,w1,w5,w3,w4],[wi,w2,ww,w0,w1,w5,w3,w4],[wo,w2,ww,w0,w1,w5,w3,w4],[w2,ww,w0,w1,w3,w6,w4],[wj,w2,ww,w0,w1,w3,w4],[w2,ww,w0,w1,w5,w1v,w3,w4],[w2,w4j,w0,w1,w5,w3,w4],[w51,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w4r,w4],[w2,w0,wah,w1,w5,w3,w4],[wr,w2,w15,w0,w1,w5,w3,w4],[wr,wi,w2,w0,w1,w5,w3,w4],[wr,w2,wn,w0,w1,w5,w3,w4],[wr,wo,w2,w0,w1,w5,w3,w4],[wr,w2,w0,w1,w3,w6,w4],[wj,wr,w2,w0,w1,w3,w4],[wr,w2,w0,w1,w5,w1v,w3,w4],[w30,w2,w0,w1,w5,w3,w4],[w5j,w2,w0,w1,w5,w3,w4],[w2,w15,w0,w1,w5,w12,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 1179) (nx := stop_x_8) (decHints stop_P 2290 [0xb4b004b4b3e030e0,0x8e01e91e07e97e04,0x9e0cb3df0e0bb3df,0x1e01fde9db3df4b,0x61e4b1e005fe4b2e,0x6e802e01f08fe06e,0xf0e8333e8eb3df0c,0x1f0e18e810e80a3d,0xeeb770ecb0e821f2,0xdf3e8fb3df0c5e80,0x2e0c2eeb03fe8822,0xc3df0e0c440e70f,0xeebdc0e0c0e00e0c,0x1e0c00cbcb2e10c9,0x3df772e81e0c3eeb,0xc0eeb3e72c3df41c,0xe83e0c3c3df4b5e0,0xe0c440e70f2e0cb,0x6e0c0e00e0c4c3df,0x18e810e81a3df0e8,0x70ecb0e821f21f0e,0xfe8922df1e80eeb7,0xcbcb2e1883e0c01,0xc881e0c2eeb1e0c0,0x6c3df45c3df773e0,0x4b2e10c0c0eeb3e7,0xe9ee70f10e92a3df,0xe97c3df8b4b4e8b2,0x31df0b1e5770ecb0,0xe8b446e0ba22df4f,0x8b1e90b0bcbcb402,0xb1441e8b0e92e18b,0xfe70f2e92e8b7cbc,0x8c3df0e8b073e905,0x3df4b5e8b0e98e8b,0x8b881e8b883e8b9c,0xbe70f0e4ac3df41e,0xdc2e8b00e8bbc3df,0xe93a3df4b0e15e9,0xecb0e99c99ee70f1,0xdf4041df0b1e5770,0xb48b8b0e93e0bb22,0xf8b8b1e90b0bcbc,0x92e8b7cbcb1996e7,0x1b8b8b7e99e70f2e,0xe1b80e0cc3df005e,0x8e010e04a3df0e01,0x3df0e08de0ab00e1,0xf04fe0c22df3e0dc,0xe0ec3df2e082e080,0x5e0991e0fc3df8b1,0x60d3df05e192e0dc,0xdf2b00e1b0bfe07e,0xb3df78f05a3dfd93,0x21f2c02c0cbcb2b3,0x1b1b21f21f1ecb1e,0x81d3df001b1b1ecb,0xb2d3df3300334bcb,0x53df04d3df3d3df4,0x22df141df02cf2d8,0xcbcb21f2e0d22df5,0xe04cb0045d3df2e0,0x1f00cb2e2d853df0,0xd3df021fcbcb21f2,0x1e2d3e06d3dfcb00,0x8d3df0c6ecb7d3df,0x3df000ccb009d3df,0x3dfbd3dfcb2e08ad,0xf0ed3dfcbdd3dfcd,0xcb4cb8bcb4cbfd3d,0x6d3df80fcb1e2d8b,0x90e3df2e2d01f01f,0x1e3dfbb88115e2d9,0x3df034b112e3df4b,0x884e3df041883e,0xe06e3df45e3dfbb,0xb18b1410c11e00c1,0xe80f2d6d3dfcb418,0x3dfbb2e1997e3df6,0xe1cbcb11081df06a,0xb21f21f1e11e21f1,0x53df01b1b1ecb1b1,0xfbb241dfbbbb80f9,0xf3e01121f2e0e22d,0xfcb06e12e80f953d,0xe80f008e3df06d3d,0xdf11e06ecb9e3df1,0x1f2e1be3dfcbae3,0x3df03e1b1e80f01f,0x9e02d7e0883e1bce,0xe01f991e0de3df8b,0x3df4e001f01f1e05,0xab00e78e02b0e07a,0xe3f06fe0f22dfce0,0x3e68e3df2e0e3f77,0xe0fe3df0ee3dfce0,0x90edc58e9f3f1e9b,0xe92b4e90edc01fae,0xb032df4341df049,0x3df01e91eeb1e06e,0xdf995eeb09e3df7d,0x8b41f43e8b0e90f3,0xe8b1f3df448e83e,0xb448b8b5e48b8b44,0x410e4ba3dfce48b8,0xe44e0b770ecb01fe,0x8b00cbcb2e10c0af,0xe46e70f1e0c6e41e,0xe0ca3df3e08b8b7,0xe82f3df03e85b3df,0x1f21f0e70e07e0c3,0x3df06e8132dfce02,0x3df04f3df06fe03f,0x6e64774003e0c5f,0xe0991e06f3df8b5e,0xc03e0c07fe01e0cc,0xc000e0c7e83e0c2,0xe00e70f0c0c2e00c,0xda3df1e05eebdc7,0x21f0e78e06b3df0e,0x9fe0232dfce021f,0xe10efe06e647740c,0xe70f10e9ea3df4b2,0xe9ab996e8bab996,0xb4b4e8b3e9770ecb,0x4441df01e57f3df8,0x1e8b993e0b332df,0x2e8b8f3df8b442e,0xb992e18b8b2e988b,0xdf01bd3dfcb091e8,0x3df2e8b9f3df1ee3,0x5fe70f1e92e8baf,0xe92e8b3e9ae8b3e9,0xf93df682df05edc1,0x4b3df4b1df0fa3df,0x1b301e70f307b3df,0xbf3df01b1b30301b,0xf0df3dfcf3df1e8b,0xf541df0d9fdca53d,0xf3df6e0432df622d,0x4df08b8bff3dfe,0x1c3df2edca53df0,0xd3dfcd3df05c3df0,0x4dffe3df0ae3dfd,0xdf2edc204df8b8b1,0xe91e01e70f1e00f3,0xedc304df2edc01f1,0xe91b5e9dc06fe91,0xe98b3df0e90b3df,0x51b0e930e930e92c,0xe0532df4641df01e,0x2c3df22f22f1e97,0xe3dfed3df06c3df0,0xf0e96e091e22f00b,0x3e1bab03e1b22f22,0x4df0e0404df8e088,0xb3dfee0dc8e70f50,0x2dfce0de70f10e01,0xfd3df02e106fe063,0xe1b007e900fe05e6,0xd2dfbe99b3df2e90,0x741df042e01f4e94,0x1f51e97e0b732df4,0xf604df3e91eeb3e0,0xb6e01f00feeb4e01,0x2e8c53df04fe82b2,0xb330b1e852e82b,0x1e3ab5e800660033,0x1e0c90e81e31b0e8,0x4df0b704df33be8,0xfd83e50e01e0b008,0x51b50e38e50e6c9e,0x4e52b2e5940e0c0e,0x1e6cfb3df9e5abab,0xb4b4904df332b1e5,0x5a04df335e6c2e44,0x2dffaf2b44b4b44e,0x2e357e32e55f2b83,0x55f0c3df77d53df8,0xc2e55f2e32b3e32e,0xcce3b04df772b2c2,0x6fe3c04df6e34e6,0x990c0c0e9331e0c9,0x7e0c0e90e50f0c0c,0xe0b4012e0c0e37e9,0x32e12eeb0e0c3e06,0x4df77de0c0e9003,0xe04df0e780e78e9d,0xe31e51f7e355f0e7,0xb904df70ae71eab7,0xe70e2bce72e2c3e2,0xe73e2b9e72e2c08f,0x10eeb9e7f04df00f,0xee11e50f1e1ebeb1,0xe14405e10e9debeb,0xe12e02e40c3e143,0xe1b04dfae12eeb,0xdf6e11e0c0ffe10e,0xf3704df0e36e1014,0x32dfa41df133a04d,0x11e53df8e32e6b19,0x4df4e31e6b1c3df,0xdf0e31b8e3fb2e3c,0x3f04df3e33e6bd04,0x3804df2bfe31e13e,0xa32dfb41df20f335,0xf53df2e32ed3f20f,0xbae31ed3f2c3df77,0x20f2e33ed3f90e31,0x100440ee3014df77,0xdf085e70eeb0e040,0xdf7de32eeb8e7114,0xe7beeb7e2c3e3214,0x70eeb4e711314df5,0xe89e7eeab0e30bfe,0xb0e8502fe8b32df4,0xe31b0e81e3ab8e86,0xe6c0e81e0c90e81,0x6c882e100332e188,0xb414df333e6c881e,0xf3e51e02e1514df0,0xe38e55e6c880eb1,0xdf55910e0c0e51b5,0x6e18e5abab5e5c41,0x335e6c5e1614df33,0x1df141144e5714df,0x82e35ae31c32dfd4,0xfae34c3df11163df,0x11ef60df1e2c814d,86445857182835550,0x2e42eeb1e0c99004,0x1e0c990e0c0e91e0,0xb1e0c00332e12eeb,0x701fe0c0e35e99ee,0xe70c0c8e9914df7,0xe7ce1f60df2e10e0,0x7e7be1a14df0800f,0x1ce71eabce36b3e1,0x3e36b73e315fe77e,0x614df10e00e71b1b,0x3e2c814dfce71e2c,0x73e3b14df0e788e7,0x2e27e71eabce36b7,0xe7338e72c2c02fe7,0xe0c9e7c14df06f,0xc0c9e11e50f2e10e,0x14df089e10c0c110,0x10eeb2e06e143e1d,0x11fe1770ea0f06fe,0xb3e1e14df1e13e0c,0x50fdcdc3e0c110ee,0xc0cee10e00e0c5e,0x16eebdc3e10c0c11,0xe13e0c6b6e1ebeb1,0x6e146e10e9debeb6,0xc0dfe1ebeb0e13e0,0xe36e1f14df1e13e0,0x6b714df0e3414df0,0x14df0e31b03fe31e,0xbe31d32dff41df19,0xb2e35c3df11263df,0xe13e3c14df2e36b6,0xf50e3514df2bfe31,0xe9f90e31bae31ed3,0x3d82dfe32df051df,0xe36c3df77363df5e,0x7e14df1e3d3fd3f2,0x32e40e0ee3f14df7,0x77e2c3e3024df7ee,0x87e72e23eeb1b2e,0xb1e7ebeb8e7124df,0x4e711224df4e7ebe,0xab06fe36bae70eeb,0x6b80e59c3e59e7ee,0x8b0e51b50e30e5de,0xfe5151df55940e,0xb0e52e6b1e4833df,0x4424df33324df6b6,0xb43e59e6b2e44b4b,0x6b550ed0f3e844b4,0x8b0e81b00e30e8de,0xb6e8f32df1e8900e,0x1e6b9e83f2df06b6,0xf9e6b2e0b6600330,0x1524df0e11e03ed0,0x7e702e1324dfce15,0xeab0ef2fce3db3e1,49471461383793]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9_8:=[[wi,w2,w0,w1,w5,w12,w3,w4],[w2,wn,w0,w1,w5,w12,w3,w4],[wo,w2,w0,w1,w5,w12,w3,w4],[w36,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,0xffccffcc00000000,w3,w4],[w2,w0,w1,w5,w12,w1v,w3,w4],[w2,w4z,w0,w1,w5,w3,w4],[w3o,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w3p,w4],[w2,w0,w1,w5,0xff33ff3300000000,w3,w4],[wu,wi,w2,w0,w1,w5,w3,w4],[wu,wo,w2,w0,w1,w5,w3,w4],[wu,w2,w0,w1,w5,w1v,w3,w4],[w2,w0,w6l,w1,w5,w3,w4],[w61,w2,w0,w1,w5,w3,w4],[wt,w2,w0,w1,w5,w3,w4],[w38,w2,w0,w5,w3,w4],[w2,w0,w1,w2p,w3,w4],[0x3333ffff00000000,w2,w0,w1,w5,w3,w4],[w2,w15,w0,w1,w5,w7,w4],[wo,w2,w15,w0,w1,w5,w3,w4],[w14,w2,w15,w0,w1,w5,w3,w4],[w2,w15,w0,w2u,w1,w5,w3,w4],[w3b,w2,w15,w0,w1,w5,w3,w4],[wz,w2,w0,w1,w5,w3,w7,w4],[wz,w2,w0,w1,w5,w3,w4],[w1q,w2,w0,w1,w5,w3,w7,w4],[w1q,w2,w0,w1,w5,w3,w4],[wt,w2,w0,w1,w5,w7,w4],[w2,wn,w0,w1,w5,w3,w7,w4],[wo,w2,w0,w1,w5,w3,w7,w4],[w2,w0,wd,w5,w3,w7,w4],[w2,w0,wd,w5,w3,w4],[w1l,w2,w0,w5,w3,w7,w4],[w2,w0,w1,w5,w7,w6,w4],[w2,w0,w1,w3,w7,w6,w4],[w2,w0,w1,w7,w6,w4],[wj,w2,w0,w1,w3,w7,w4],[w1p,w2,w0,w1,w5,w7,w4],[w2,w0,w1,w5,w3,wm,w7,w4],[w2,w0,w1,w5,w3,wm,w7],[w2,w0,w1,w5,w3,wm,w4],[w2,w0,w1,w5,w3,wm],[w24,w2,w0,w1,w5,w3,w7],[56294136348672,w2,w0,w1,w5,w3,w4],[wt,w2,w4c,w0,w1,w5,w3,w4],[w2,w4c,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 1179) (nx := stop_x_8) (decHints stop_P 2219 [0x2fe350e7624df0e7,0xe70ef0f6e34ef0f0,0x2e7424df5e72e28,0x7abab1e70ef0fae7,0x7e7fcfc0dfe7332e,0xe1be7724df2e71b,0x402e14ce151824df,0x6fe10e90b0b8c8c,0x925fe170e130e1cd,0x98e1924df0e1013e,0x8bee199110e9110e,0xc9c3e95ecd9c111e,0x2e14ee199110e99,0x13e922fe191e12e2,0x11e92e1a24df0e10,0xe350e380e33e1dc1,0xae3fb8e31b0e39c0,0xdf551df08f970e8b,0x563df9e3e82df042,0xdf4e35eab8c3df77,0xba24df77924df724,0x97e0b4018e300fe6,0x8b8b0e92e081e8b9,0x330ab1e8b996e1,0xe96e8b06feeb1e8b,0x28b8b0e93e8b0e38,0xdf770b0b2e76e42e,0x70e92e198e754b24,0x94e711c24df2e91e,0x73ec8f0e314fe70e,0xbe3d24df72e399ae,0xe82e2bce71b772e9,0xdf2e85f2df06b6bb,0x7e81e50e9c2e8763,0x8b90e81e31b06e6b,0x66003301e6b3e81e,0x51e03e9c9e6b2e0b,0xc6c56e6b2b0e583e,0xe8b0e51b50e38e56,0xa33dfce52b2e5940,0x332b5e6bac3df2e5,0xe6b2e44b4b4e24df,0x51df2b44b4b43e59,0x54e35eab2b142df6,0xbc3df77863df82e3,0xe32b2e32babab6e3,0xc8e3f24df772b1b2,0x9be3fb8e300fe6b6,0xb997e0b401331e8b,0x92eeb0e8b3e081e8,0xb0e90033091e8b4e,0xb0e38e909fe6b4e8,0xe71eab8b8b0e93e8,0xfc3e2be24df0e700,0x34df9e72b2b1e7ae,0x70ef0f02fe350e70,0xe70ef0f1e72e9b8e,0x3e2b2e7f0ff0f01f,0xe11ecd8e700fefc,0x1f24dfbe12e40e0b,0x903fe199118e900e,0xb4110e9ae199119,0xe914fe190e10e0b4,0xf7ee32e40e0b0e77,0xe91bae7993e3134d,0xf2e70e93e0b40b13,0x2e96e798e754234d,0xfe70e94e711334df,0xb05fe73ec8f0e309,0xa63df02efbde82b2,0xdf0b1e852e82b2e8,0x6601efb0b2b524,0x4efb0e830e8ab5e8,0xe0b3efbbe81e1b90,0xe52b0e583e50e02,0xe52efb8e5300e2c,0x1bae52b2e5900e1b,0x14df002bdc3df2e5,0xe02e46601efb1e5a,0x380e30e02e42efb6,0xe80f01fe33e2b50e,0xe2b1e80f9e31e2b2,0x2fe6c04fe35e13b,0xab2b342dfc51df2b,0xb1bb63df1efbab33,0x1efbab33abec3df1,0xb3efb434df1b1b2b,0x51df2b1e1b31b1ba,0x1efb5e6b2b442dfd,0x6bfc3df1b1bc63df,0xb0efb534dffbfb5e,0xfbde6b634df1b1b2,0xb1b0e91e1b1e8bfb,0xb991b1b991b1b991,98546334938608049,0x2e12eeb6e1b6e0b4,0x1bbe71b1b0e91e1b,0xb11abab1135e2bbe,0x3df834df33734dfa,0xdf39e2b0d3df11d6,0x34df934df3e2b534,0xb34df35e11bbe2ba,0x12eab1e1c34df0e3,0xdf11e34dfd34df0e,0x2fe180f8e03f34,0x34df2e0eb3e118fe,0xce092e1634df2e14,0xe17e000fe17e03e1,0x1f13e3044df10e00,0xbde7ee11b1b3e34,0xce3db3e1ce78e140,0x16fe77e19e71eab,0x3e1b50f003e314fe,0xe01eabce3eb002e3,0xe38e02afe7ce1a,0xe004fe11b1b3e3cd,0xef2fce3eb3e114f,0xe310fe72e302fe7,0xfe32b2acacfb22b2,0xfe63df283144df07,0x22344df244df1e03,0xfe322542df2061df,0xdf03f03f2144df06,0xac3e3734df6e35d3,0xb9b03f03f444dfac,0x44df4e3544df7e39,0xf407fe3744df5e36,0x33944df4b1e3844d,0xe580e580e5fb3e5,0xe5acac0e36e50eab,0x5161df55940e03f0,0x5abab4432e50e3ce,0x2e44b4b4ac33ac0e,0x44e5a44df31e42e3,0xb0fb22b00e344b4b,0x53144df07fe32b21,0x4df01b01b01d3df0,0x642df2261df22b4,0x1e05e3144dfae32e,0x660e03e3834df6e3,0x84e3c44df7e39b9b,0xdf007fe3d44df5e3,0xe800f44df61e3e44,0xbab0e38e850e8fb3,0xe81b0e8500e30e8a,0xab3e0b742df1e890,0x3300b330b6e835e8,0x54df36e02e0b6600,0xe01e0b00154df0b0,0xe35e2b6b4e3ae2b0,0xe2b6d3df11173df9,0xdf0e2b06fe35e137,0x1e03e2b354df0254,0xa004444df2e011cc,0xe2b4e2d273df0e04,0x2b310ea0f0e2b2c0,0xe1b0ea0f0e2bab0e,0xd2e1bbe2b2d2b2b3,0x54df0c6ea0f2b2e2,0x4df000ca00554df4,0xdf754df112e0eb65,0x14cc11954dfcc854,0xdf2e2d5d5d6e14a1,0xdf06bf05e2d99a54,0xe1bc54df078f0b54,0x11e9d2c02c09d9d0,0xd33111b1b9d9d303,0xe2d5e1bfbfb119d9,0x22e9b0e01e20e2b6,0xdf0e2d1e0420041e,0x2d2b3e01107e17d3,0x4dfd54df0c6e9d2e,0xebf54df000c200e5,0xb164df064df112e0,0x1421149b11264df9,0x5e2d99364df2e06e,0x92df842dfa3f0af,0xc44df2e3544dfae3,0x8d3df33f33f373df,0x1f51f3e3b34df6e3,0x54df33f33f454df5,0xe3464df5e36b8e3d,0x1e3664df564df07f,0x61df05f33764df0c,0xb1e6c192df942dfd,0x3df51f3351fab33a,0xb1e6c9d3df0c0c47,0x4df51f3351fab33a,0x39e6ce54df0c0c55,0xabab964df3864df3,0x2fe30c0c51f30c0c,0xdfe61df18f1e36c0,0x644df6e3292dfa42,0xdf930df573df82e3,0xc34df2e3ad3df930,0x30df654df2c2c3e3,0xdf1e3f54df930df9,0x3b64dfeb07fe3a64,0xbf133c64df50f1e,0xeab1e34eab1b42df,0xeabbd3df11673df8,0x32b1fbfbabab1e34,0x5eab9c0bfe32e13e,0x3cfee39c2e30e10f,0x2e3392dfc42dfb3f,0x3a44df3fb1e3fbfb,0xb773df3e3054df2e,0x30efb2e3cd3df1b1,0xb1b754df3e33efb3,0xe3864df8e3064df1,0x30e10ffbfbce36b4,0xc1e3e64dfd64df9e,0xdf171dfe1f5e3dcd,0x3b2fb2f3492dfd42,0x64dfd44df33744df,0x4df174df33074dff,0x3df10f10f873df27,0xdf0efb3b2fb2f3dd,0xf574df33474df374,0xf10f10f854df674d,0x4df0e3464df3164d,0xf3b2f10f10f2e3a6,0x74df774df9c0e340,0x4df3974df10f10f8,0x4df10f10fb74dfa7,0xf9e3d74df02fe3c7,0x3592dfe42df1bf06,0x973df154df2e356e,0xefb2e3ed3df1b1b,0x1b1b954df1b1b1e3,0x4e3964df4e3264df,0xf1e3e74df9ae3d3f,0x74df5eab8e322f22,0x1f42df371df14e3d,0x3fd3df11a73df9e3,0xcf08fe35e11b1b6e,0xe63df05e32e0aa4,0xd3df0084df0f74df,0xe2db73df002e3431,0xe3d34df6e30e3df2,0xda54df02e1b3e2d2,0x4df01fe3364df2e2,0x3774df9e3eb4e356,0x30e2d5e31e2d1efe,0xf052df471df1af0e,0x84df184df9e3692d,0x44df3484df384df2,0x34df6e3e44df2e38,0x2d584dfa54df2e3e,0xf4e3664dfce31e5d,0x6fe3874df1e3b64d,0x92e06e0b4040e2d0,0x92eeb1e2d2e95089,0x2d2e92e2d003301e,0x9d64df3307feeb1e,0x31e2d2e90e2d04fe,0xf152df571df16f1e,0xb33ababebeb3792d,0x4df684df95d335da,0xab33ababebeb3978,0x992d884df95d335d,0xf3e64df330eeb5e3,0xd35d31e9ababe74d,0xdf2af984df304fe2,0xae3892df252df671,0x6e3f44df2e3944df,0xf8e31b1b3e3f34df,0xf1e3c64df4e3764d,0x1b50e3800fe3974d,0x9ae36c2e36b2e30e,0x35e06e0b404984df,0xa84df05fe3deeb9e,0x1fe33e2b5a84df33,0xf0de35e2b0e00e60,0x5e2b4e3df0e0f73d,0x1e1b84df0ae3ceab,0x34e100be2b3e3df0,0x5e8ab6e82e2b04fe,0xe82b2e8083df003,0x86b6b1e89c9c9e85,0x81b0e890e81e350e,0xb66003300b330b3e,0xdf0bc84df36e02e0,0xe01e0b00d84]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9_9:=[[wt,w3v,w2,w0,w1,w5,w3,w4],[w3v,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w7,w4],[0xcccc00000000,w2,w0,w1,w5,w3,w4],[wt,w2,w0,w1,w5,w3,w6r,w4],[w2,w0,w1,w5,w3,w6r,w4],[wt,wi,w2,w0,w1,w5,w4],[wt,wo,w2,w0,w1,w5,w3,w4],[wt,w2,w0,w1,w3,w6,w4],[wt,wj,w2,w0,w1,w3,w4],[w2,w3w,w0,w1,w5,w3,w4],[w6m,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w2s,w3,w4],[w2,w0,0xccccffff00000000,w1,w5,w3,w4],[wi,w2,wn,w0,w1,w5,w3,w4],[wi,wo,w2,w0,w1,w5,w3,w4],[w14,wi,w2,w0,w1,w5,w3,w4],[wi,w2,w0,w2u,w1,w5,w3,w4],[wi,w2,w0,w1,w5,w6,w4],[wi,w2,w0,w1,w6,w4],[w3b,wi,w2,w0,w1,w5,w3,w4],[w2,wn,w0,w2y,w1,w5,w3,w4],[w2,w0,w2y,w1,w5,w3,w4],[w4w,w2,wn,w0,w1,w5,w3,w4],[w4w,w2,w0,w1,w5,w3,w4],[w2,wn,w0,w1,w5,w3,w59,w4],[w2,w0,w1,w5,w3,w59,w4],[waj,w2,wn,w0,w1,w5,w3,w4],[wo,w2,wn,w0,w1,w5,w3],[w14,w2,wn,w0,w1,w5,w3,w4],[w2,wn,w0,w16,w1,w5,w3,w4],[w11,w2,wn,w0,w1,w5,w3,w4],[w2,wn,w0,w1,w5,w3,w6,w4],[w2,wn,w0,w1,w3,w6,w4],[wj,w2,wn,w0,w1,w3,w4],[w1p,w2,wn,w0,w1,w5,w3,w4],[w2,wn,w0,w1,w5,w1v,w3],[wo,w2,w4x,w0,w1,w5,w3,w4],[w2,w4x,w0,w1,w5,w3,w4],[wo,w4b,w2,w0,w1,w5,w3,w4],[w4b,w2,w0,w1,w5,w3,w4],[wo,w2,w0,w1,w5,w3,w6p,w4],[w2,w0,w1,w5,w3,w6p,w4],[wo,w2,0xcccc0000ffff0000,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 1179) (nx := stop_x_8) (decHints stop_P 1746 [0xa84df2e38a84df33,0xb40e34b01fe37e2b,0xf60dfe84df0e38e2,0xe73df204fe3f60df,0xde33e2bf84dfa1e1,0xb5e3dfbb11183df2,0x83e504fe35e13be2,0xc1e56b6b1e52b0e5,0xe53c3c0e38e56c6,0xe39e52b2e590e51b,0xabab4436e3df3e50,0xe44b4b43c332b0e5,0x4e5094df31e42e32,0x2b13f24f2b44b4b4,0xb6e31e2d82e35ae3,0xe31e2d1b1b1e30ef,0xd74df1e39e55f6c8,0x35e2d984df907fe3,0xfe33e2b50e380e,0x9e2b5eeb9e31e2b9,0x303fe1410e00dfe3,0x12e80f1e30e80f0e,0x3df2e1e73df2e09e,0xe1bbe17e3df2e13e,0xb4010ffe310fe12,0x80f1e9508992e06e,0xf2e1b332e12eeb0e,0xeeb80f80f0e92e80,0xf02fe9194df3302f,0xb1e30e80f1e90e80,0xfcae2ba34dffb2b2,0x2baefb333efb4e2b,0x3dfab11abab1131e,0x1b06fe18e3df1128,0xd03fe1410e00e11e,0x81df0e1402df6e12,0xee11e9d1b04fe10,0x100be19e3df0e13e,0xf0e36e1294df04fe,0xe1b094df0e3c84d,0x10e1b8e3d74df8e3,0x31452df56f1194df,0xe3ae3df11383dfbe,0x12fe31e13e3fbfb6,0xbe30e1b50e3d84df,0x4f20f05fe3930e1b,0x83df5e320f552df3,0xbfb6e3be3df1b1b4,0x9e3294df1b1b20ff,0x82efb7e8652df4e8,0xe8ab8e876f0e852e,0x81e1b904efb0e830,0xb034df624df0b3e,0xfb6e02e0b6601efb,0x566f3e50e02e0b2e,0xb8e5300e2c0e580e,0xdf91e5dcdc1e52ef,0x1bde5381df55394,0xe5b14df00e04df1e,0xfb6e02e46601efb1,0x581df6cf0e02e42e,0xfb5e6b992df752df,0xde3df1b1b683df1e,0xb1b494df1efb5e6b,0x8bfbfbde6b594df1,0xe1b99004041e1b1e,0x1b0e91e02e42eeb1,0xb1e92eeb1e1b990e,0xe75e1b5e99eeb6e1,0xe02b002d8e0be1bb,0x5e5d991e0494df19,0x1e2b0ffe05d5d1e0,0x4e2bce0ab00e75e0,0x4df0101fe01e2b00,0xe1bdcdc3e1bbe069,0x94df19e02d7e0993,0x92e0dc5e0991e05,0xe0ab00e76e00e77e,0x10afe04e1b794df2,0xbe01b1b3e010e03e,0x1f73e39e0894df01,0xf70e00e71b1b3e34,0xb0e7a94df0e7994d,0xc7e340e70b07fe72,0x52df017e71eabbef,0x70e2cce70e2c0e08,0x8e7fcfc07fe7337e,0x33e1b50f003e37e0,0x1e617fe01eab01fe,0xb94df1bfe733be7,0x9c9c9efb333efb9e,0xf981df11e7fcfbfb,0xcf0ff0f2efc1952d,0x1783df3efcf0f1ef,0xcf0ff0f2e1ee3df1,0x2e11efc2b1f0f1ef,0xe1bf0ff0f01fefc,0xefbd74df3efb5efc,0x1df3af1e1bc94df3,0xb2dfa92dfa52dfa8,0xfd94df2c2df2c2c2,0x4dff94dffcfce94d,0xfe3df1b1b883df0a,0xdfc14df2c2cf04df,0x94df2a4dffcfc1a4,0xdf1efc894df1b1b6,0xdf3a4df2c1b1bb94,0x4efc5a4df1b1b4a4,0x4df8e01b1b3e3cd0,0x34e007fe72b0e06a,0xe711fe00ef0f00fe,0x9be7fcfc02fe7336,0xd0e9ce07e2b1e02e,0xf5e001fe450e03e0,0x6fe404fe2b7a4d,0x2b0afe02e0d1e95e,0x1e8549e0d03fe82b,0xb254df042b824df4,0xb6e87a4df1e0d002,0xe830e81b0e830e8a,0x4df09e84e0d86f91,0x400aa4df49a4df8a,0xb83e01e0dba4df1e,0x4d1e95e001fe45e2,0x9ce04e2b1e02e92e,0x2b9e001fe43e4d0e,0x51e4d83e50ffe07e,0xb0e538e5300eeb0e,0x2b9ee52b2e55e4d1,0x354df01e5d14df00,0xf56e01e40e4d002b,0x1e2b1afe04e5ca4d,0xe2b4e02e1bbe95e0,0x9da4df0109fe002f,0x2b2e2d1e93e007fe,0x2e356e32e0b52df0,0x2e2d2e32b6e31e08,0x4df06fe31e2d1b1b,0x4df934e2d03fe3ea,0xe05e2b38e04e2d98,0xe01e5dde9fa4df19,0x1e07e95e01e2b0ff,0xf0101fe09e2b5eeb,0x4df2e90e0be90b4d,0x4df005dae94edc1b,0xfe2b0e06e44e2b7a,0xe92b4df995eeb09,0x93e8b41f10e8b8e4,0x3e119fe41144ee19,0x770ea0f8e13e0cdb,0x17e46e11e0c0efe1,0xb4df003e1b16fe01,0xf0e70e07e0c3eeb3,0xc114b4dfbe0a0fa0,0x15e06e1b2e1003e0,0xe0cce0991e05b4df,0xe0c2c00e0c12fe01,0x2e00c0c000e0c993,0x6eebdc7e00e10c0c,0xe0c2c001e0c0dfe0,0xde0a0fa0f0e70e03,0x10efe03e0c5e8c0c,0xe1998e1508a4df0e,0x2e16b4df1442e01,0x8babde11e97b4df1,0xfb1e1331e1ab116e,0x8b4df114e8b3e9fb,0xe13e9ae13e92cfe1,0x4df057f02edc1e92,0x1682df0ca4df09a,0x4df9b4df6e0c52df,0x983df0bb4df011ab,0x1b302c02c0304edc,0x30ea4df3da4df01b,0xcb4df0fbfb0b4df0,0x2b4df0db4df11e8b,0x1854df754df2e1dc,0x4df2edc2e1694df0,0xedc5d1e95e11e02b,0xc06fe91edceb4df2,0x4049950aa4df6e9d,0x2c0e92e22f0e97e0,0xe91b0e930e930e9,0x954df0e14df0020f,0x6e092e22f1b1b20f,0xe1b8e022f22f0e9,0xdc01fe1993e1bab0,0x4e1b3303fe119fe0,0xe9ba4dfae017fe1,0xfb4df0e97e0b404,0xe9984dfbe90e1b2e,0xc4df3e91eeb2e5d4,0x96e5d00feeb6e5d0,0xe4ee002fe151e06e,0xee0f9e007fe1904f,0x4e87e00dfe14eeb1,0xf512ee0fbe8d52df,0xe830e8ab6e83ee0,0xe14ee0f0e830e81b,0x16e04e1001b54df6,0xe02e12c4df41c4df,0xfe10e91e02e984,0x6fe13e41b4df7e0,0x9e0be10e91ebd7e0,0xd3e57e00dfe12eeb,0xe5300eeb0e5800eb,0xf3f955ebd1b0e538,0x6e1904fe5c81df55,0xebd1b4df001c54df,0x4e53c4df16e01e11,0x2e1b4e901fe1be0,75996671751820286,0x82e356e32e0e52df,0xf1e1b794dfae31e0,0xe0ae80f18fe35e80,0x5d3e92e1b03fe138,0x94c4df00fe10ffe0,678625796590]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9_10:=[[w14,wo,w2,w0,w1,w5,w3,w4],[wo,w2,w0,w16,w1,w5,w3,w4],[w11,wo,w2,w0,w1,w5,w3,w4],[wo,w2,w0,w1,w5,w3,w6,w4],[wo,w2,w0,w1,w3,w6,w4],[wj,wo,w2,w0,w1,w3,w4],[w1p,wo,w2,w0,w1,w5,w3,w4],[w2,w5i,w0,w1,w5,w3,w4],[w4k,w2,w0,w1,w5,w3,w4],[w2,w0,wai,w1,w5,w3,w4],[w2,w90,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w8r,w4],[w2,w0,w1,w5,0xff0fff0f00000000,w3,w4],[w14,w2,w0,w1,w5,w1v,w3,w4],[w2,w0,w1,wae,w5,w3,w4],[waf,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w2d,w5,w3,w4],[w6k,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w2j,w3,w4],[0xf0fffff00000000,w2,w0,w1,w5,w3,w4],[w2,w8s,w0,w1,w5,w3,w4],[w76,w2,w0,w1,w5,w3,w4],[w2,w0,w7y,w1,w5,w3,w4],[w2,0xcccc0c0ccccc0c0c,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,0xffff0f0f00000000,w4],[w11,w2,w0,w1,w3,w6,w4],[w11,wj,w2,w0,w1,w3,w4],[w2,w0,w1,w86,w5,w3,w4],[wam,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w6q,w5,w3,w4],[w87,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,wa3,w4],[w2,w0,w2u,w1,w3,w6,w4],[wj,w2,w0,w2u,w1,w3,w4],[wa,w2,w0,w1,w5,w3,w4],[wa,w0,w1,w5,w3,w4],[wq,w2,w0,w1,w5,w3,w4],[wq,w0,w1,w5,w3,w4],[w2,wg,w0,w1,w5,w3,w4],[w19,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w10,w4],[w2,w0,w1,w5,w3,w10],[wa,w2,w0,w1,w3,w6,w4],[wa,w0,w1,w3,w6,w4],[wq,w2,w0,w1,w3,w6,w4],[wq,w0,w1,w3,w6,w4],[w2,wg,w0,w1,w3,w6,w4],[w19,w2,w0,w1,w3,w6,w4],[w37,w2,w0,w1,w3,w6,w4],[w2,w0,w1,w3,w10,w6,w4],[w2,w0,w1,w3,w10,w6],[w2w,w2,w0,w1,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 1179) (nx := stop_x_8) (decHints stop_P 2416 [0xe4993e8b41f13e8b,0xfe101fe41144de16,0x2fe4be10e9d4400,0x7e46e11e0c06fe1,0xeeb5c4df003e1b7e,0xe03e0c2c002e0c3,0xc4df1afe09d9d0e7,0xc5e02e1003e0c116,0xe0991e07c4df16e0,0xc03e0c05fe01e0cc,0xc0c6e0993e0c2,0xe00e10c0c2e00c0c,0xd9d0e70e06e0c05f,0xc5e02e10c16fe09,0xe199110e901fe09e,0x9d0e9ab116e8babc,0xdf114e8b0e92e10e,0x442e01e1999e18c4,0xac4df102e19c4df1,0x9ae13e929fe192e1,0x1c4df07bf02edcae,0xe1b3c4df04b1df0,0x301b1b302c02c030,0x1e8bbc4df01b1b30,0x1dc2b4df0cc4df1,0x4dfdc4df6e0f52df,0xdf2edcfc4df011ec,0x164df064df2e10f3,0xc2b4df2e1894df01,0xf1e01e95e11e02ed,0x9dc06fe91edc0d4d,0x90e1b50e92c4df4e,0xb0e930e930e92c0e,0x90e22f8e04040e91,0x4df0f14df00014df,0xf22f1e900294df26,0x3e1bab03e1b9e022,0x103fe0dcde18e099,0xe011fe112fe000fe,0xe88f2df06b6bee86,0xdf0e82b2e8a83df2,0x81e31b01fe41f1d4,0x3307e41f1e8b90e,0x3e41f9e6b2e4660,0xf2b0e52d4df3e51e,0x51b50e38e56c7e41,0x54e6b8e5940e8b0e,0xb1f3df2e5d33df2e,0x4994df33044df5e6,0xb43e59e6b2e44b4b,0x2e41f51140b444b4,0x31ce6b2e0b336e48,0x1bde41f2e1a94df3,0x41f1e8b90e41f1e3,0xb41143e41f6b6bde,0x6c2e6b3e2b5480e2,0xe6c8e6b2e0b332e4,0xe2b1b2b0e38e41f0,0xb4e6b4e2b910e8b0,0x3e41f6e6b6e6c5e2,0xe6b0e0b40b44114,0x32e6b1e482e357e3,0x47743d4df2e32b7e,0x8e38e6b4e6cce30e,0x1331e8b99e30ed3f,0x5e081e8b997e0b40,0xb0033091e8b8e41f,0xb0e38e96e8b0afee,0x4776e48b8b0e93e8,0x3e341f40e37e4774,0x3fe43e91b2e47e2c,0xe44e7114d4df5e71,0x9e7eeab0e30efe70,0x8c83df02efb00fe8,0xdf2e82b0e80e6c2e,0x6601efb0b330b5d4,0xe0b1efb1e6c8e800,0xb904efb0e81e3ab2,0xe02e0b3efb881e1,0xe6c2b0e56d4df3e5,0xe1b0e52efb8e55,0x2e51b5e5abab6e59,0x1efb1e51e6c3f3df,0x2e42efb6e02e4660,0x262df5b1df26f0e0,0xf57d4df1e6cc92df,0xad4df59d4df88d4d,0xd83df1efbab33ab8,0x55f2e6c4f3df1b1b,0xdf3efbab331eab0e,0x7e6c6c4df1e1b4b4,0xe0c1efb1e6c2e55f,0x5efbabab1e3abab1,0x9cd4df1e1b9bd4df,0xb1e1b31b1bab3efb,0xe2b8e6c50e2b80e2,0xe2b5efbabab0e30,0xab1e6c1e2b910e1b,0xf11e83df1efbab11,0x111b6e2b3e6c5f3d,0x13efb5e6c2e10e1b,0xdf7b1df14f1e1b1e,0x1efb5e6bd92df362,0x6b6f3df1b1bf83df,0xf1b1b5b4df1efb5e,0x1e8bfbfbde6b7c4d,0xb1b991b1b0e91e1b,0x7e97e0c991b1b991,0xeb5e06e0b4045e1b,0xe1bbeeb5e1b1e91e,0x2e82c2c5e8abbe8d,0x3ab8e8dd4df0e82b,0xb3e81e0c98e2c1e,0xc2e0b6601e2c0b33,0x4df3e50e02e0bbe2,0x8e5fb7e2c2b0e5ed,0xeab8e5900e0c5e2c,0x51e2c1e01e2c3e50,0xbe2c2e46601e2c1e,0x562df036f0e02e4,0xe033ab1e082e2c50,0x3e2cab33ab6e6c6,0xe2c1e3ab5e2c0066,0x66002fe2c1e0c98,0xe2c3e2b5080e2c2e,0x6c4e2b6e011ab6c2,0xe2cabab0e30e2c4e,0xbabab4e2b900e0c8,0xe1de2c5e11e2c2e2,0xc4e2c6e0b4041e01,0xe92eeb0e0c0e91e0,0xfe0c2e91e0c4e2c1,0x1e3ae2cbe96e2c06,0x2c2c332c2c332c2c,0xc2c0e1b7e35e2c33,0xe2c0e0662df083f2,0xe2c1e05e30e2c330,0xe3006601e32c3e32,0x2c2c00fe31e2c02f,0x2c332c2c332c2c33,0x3fe32c2c0e1b335e,0xe2c0e0762df046f0,0x602e32e2c1e02e30,0x7e50f04fe8be3006,0x332e1fd4df2e82b,0xe81e3ab06fe50f0,0xe4df337e50f1e31b,0x3e51e02e11e4df40,0x58e50f2b0e52e4df,0x6e55e50f1b00e35e,0x32e12e50f9e5abab,0x53e4df33ce50f003,0x53e6862df611e04e,0xe6c6e611ab82e50f,0xb09fe50f61e32e16,0xf1e31b0e50f1e3a,0x5e4df34e4df337e5,0x50e2b80e2b1e62e1,0xbabab0e30e2b8e6c,0x2b5e50f1b60e30e2,0xe50f6e611ab1e61e,0xe50f3e2b0e33e2b3,0xe17e4df36e4df33a,0xe32e0962df011e62,0x2b6e35e50f82e356,0x308fe50f8e4df2e3,0xa62df01ae50f04fe,0x33e4df00e4df3300,0x4df64e4df332e0de,0xfe36e1b94df8e36e,0x4041bfe3ae6b02,0xf4e97e3501e4df33,0x22f7e37e4df65e4d,0x3e54e36ed3f7e34e,0xc56e6b2b0e59e4df,0xf90f5e74f6e6b6c6,0xdf0e5940e8b0e590,0xfde6bf92df0e58b1,0xe590f90f1e32e74,0xe52e6b8f3df40e8b,0x4b490f3390f6b6b0,0xb4b43e59e6b2e44b,0x6bbe4df5ae4df544,0x1e74f2e6bce4df2e,0xe6bde4df8b8b590f,0xf3390f6b6b0e74f2,0x9c4df8b8b6b4df90,0x8b8b90f3e74fde6b,0x6b2b0e8ee4df3e83,0xe8b0e8555e62fee,0xe8c62df0e838f590,0xc1fc1f1e6b2e62f9,0x81e8b193df0e81e3,0xe0b66003301e6b3e,0xdf81e03e62f9e6b2,0x62f6e6b0f4df8fe4,0xb1f4df8b8b8c1f1e,0x7b4dfc1f33c1f5e6,0x62fde6bac4df8b8b,0xb80e2b38b8bc1f3e,0xb0ef2f2e6b3e2b52,0x293dff6f33f6f6b6,0xc6c2b9e6b9f3df11,0x1b2b2b7ef2f6e6b6,0x2bae6b910e8b0e2b,0xf2fde6b3e2b0e31e,0x8152f4df311f6f3e,0xf02fe6b5183f4df,0x11e8b9165f65f5ef,0xe6b1d62df9b1df19,0x11393df65f3365f5,0x6b1ef0f4e6baf3df,0x9e6b5e165f1e310e,0xb40131165f3ef0f,0x8b1e91e8b992e06e,0xb9900332e12eeb1e,0x7feeb1e8b1e91e8,0x8f7e91edc4e91e8b,0xe31e8b0e91ecd4ec,0xdfe62dfcb1df7cf1,0x9e2f33e2f5e6b0a2,0x2f33e2f5e6b98b8b,0xec8fce6b998b8b9e,0x51e38b1ec8f6b6b1,0xdf55f4df4f4df4af,0xe6b7f4df6f4dff62,0xf90f9f4df38f4df6,0x4df6b90f90f1e390,0xdf1e8b493df56baf,0xdff01df5cf4dfbf4,0xdf272df5eb1dfdb1,0xf90f5e6b4a2df3a2,0xf3e6b90f90f1e390,0x93df5df4df6baf4d,0xbff3dfef3df1e8b6,0x90f3f64df390f1e6,0x1e6bef4df6bd94df,0x6bdc4df8b8b9b4df,0x3e6b38b8b90f55ae,0xf105df005dfff4df,0x90f305df2e6b205d,0xdf6bdf4df6b90f33,0x1e6b505df8b8b405,0x4df90f3074df390f,0x4df1e6b605df6be9,0xfae6bec4df8b8bab,0xe6b38b8b90f74f74,0x5df705df1a2df06,0x5df905df6c1df08,0x1f1e3c1fc1f5e6ba,0xdf06baf4df6bc1fc,0x1dfb05df01e8bbf3,0x2dffb1df0111df01,0xe6b5a2df0472df37,0xc1fc1f1e3c1fc1f5,0x6bdf4df6baf4df6b,0x4df01e8b793df02e,0xf03174df301e6b00,0x6b2e06601e6bf94d,0xf2e6b2e062f62f6e,0xdfe05dfd05dfc05d,0xbc1f33c1f1e6bf05,0xb8b015df6bdf4df6,0xdf3c1f1e6b115df8,0x1e6b0a4dfc1f3274,0x6bfc4df8b8bbb4df,0x38b8bc1f62f62fae,0x5df215df4af13e6b,0x2df1515df415df31,0x6b1572df0c1df11a,0xf4df6bf6f33f6f1e,0x93df2e6b605df6be,0x15df9e6b104df118,0xdf3f6ff6f715df36,0xdff6f3340f40f815,0x16b915df1fbfb1a4,0xba15df11e8bcb4df,0x474df3374df313e6,0xdf3e6b1a4dff6f33,0xf2ff2fae6b1e1915,0xfb15df3e6b311f6f,0xfd15dfc15df1f62d,0x5f8e6be15df16c1d,0xf0f0e3fbfb2a4df6,0x6b915df165f65f0e,0xf15df11e8bbc4df1,0x1e6b1672df1c1df1,0x93df3e6b65f3365f,0xdf313e6b204df119,0xdf65f33674df3574,0x1e12e6b915df12a4,0x31165ff0ff0fae6b,0xb1b331b1b0e33e6b,0xfe31b1b331b1b331,0x4e0772df08cf1b02,0x1b6e31e03e31b0e3,0x1b1b01fe35e1b1e3,0x3df7e0872df012e3,0xf4e8bbf3df2e8b49,0x2e1304df2e8ba93d,0xdf03a4df01a74df3,0xf2e1bc4df2e8bcb4,0xe6b0d4df2e8beb4d,0xfe2f2ec8f3edc06f,0x3dcdc9e8b32e8be2,0x2df972dfc3f311df,0xdfe2f33e2f1e6b6a,0x7e6b125df8b8b025,0x4dfe2f3b74df3e2f,0x325df8b8b225df4a,0x1ec8f8b8be2fde6b,0x8c1df5af6b03fedc,0x1b1e6b7a2dfa72df,0xc74df31b7e6b1b33,0xb22fae6b5a4df1b3,6]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11:=[[w2,w0,w1,w3,w6,w4],[wj,w37,w2,w0,w1,w3,w4],[w2,0xaaffaaaaaaffaaaa,w0,w1,w5,w3,w4],[w8t,w2,w0,w1,w5,w3,w4],[w2,w0,w56,w1,w5,w3,w4],[w2,w84,w0,w1,w5,w3,w4],[w2,w0,w1,w5,0xff00ffff00000000,w3,w4],[w2,waa,w0,w1,w5,w3,w4],[wab,w2,w0,w1,w5,w3,w4],[w2,w0,w6n,w1,w5,w3,w4],[w2,wac,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,0xffff00ffffff0000,w4],[w2,w0,w1,w5,w3,w85,w4],[w6s,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w18,w4],[w6o,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w3,w5s,w4],[w2,0xaaaaffffaaaaaaaa,w0,w1,w5,w3,w4],[0xaaaa0000aaaaaaaa,w2,w0,w1,w5,w3,w4],[w2,w0,w7z,w1,w5,w3,w4],[w2,0xcccc0000cccccccc,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 1179) (nx := stop_x_8) (decHints stop_P 739 [0x1e6ba2fd2f96f93f,0x1e6b1edc3e6b1efb,0xe6b0efbd74dffbfb,0xedc9c9cae6b1edc1,0x331b1b10fe32e6b2,0x1b1b331b1b331b1b,0xe1b5e3ae040499e3,0xb2b2e85eabce801f,0xb909feab425df0ea,0xab2e0b660beab1e1,0xeab525df3e504fe,0xe5900e1b09feab2b,0x46609eab1e0ab01f,0xdfcc1df104feab2e,0xf9eab82eab511b72,0xbae6b404df11b93d,0xe1b906feab2e13ea,0xb3e2b5ab80dfeab1,0xb504df11c93df9ea,0xb0eabfb7eab01fe6,0x5e1fbfbdeab910e1,0xbab7e0b40104feab,0xeab5eeb2eab1e1ba,0xb09feeb2eab1e1b4,0x6b6bce84e1b09fea,0x82b3ecd2e89f2df0,0x1b5ecd8e8625df0e,0x3305e6b7ecd1e3,0xf3e57ecd9e6b4ecd,0xe5de6b2b0e5725d,0xf01fe55ecd1b00e3,0x3305e6b3ecde33d,0xdf17ecd9e6b4ecd0,0xe6b82ecd5114bdc1,0x6b2ecdf33df334b5,0x6b4ecd6a4df3319e,0x9e6bbecd1e31b1ce,0x5e6b3e2b54b8aecd,0xe6b3ecd043df334b,0x5ecd1b2b0e30e2be,0x9e6b2ecd6e2b7e6b,0x56e32e04b04b7ecd,0xf2e32bae31e082e3,0xe304fe6b5ecd825d,0xae89ecd2e96e22f8,0x4df41e83e81f5efb,0x82b41efb4234dfb2,0x2fe81e81f925df2e,0x7e81f32e8993efb0,0x25df3e55e81f3efb,0x5300eeb0e52b0e5a,0x2df955e60f2efb8e,0x114df94e51bee54d,0xf01efb1e5124df00,0xb6e01e41e60ffb4d,0x1df711df5e60f2ef,0xa2dfd72dffc1dfec,0xfebeb3b2dfaa2df9,0x93d2dfac2df96c2d,0x8c25df5b25df1efb,0x2e2d8e25df5d25df,0xdf1eeb314df604df,0xb9334dfc24df9224,0xeb93e2d0c4df96ef,0xb3f25df2e2c4d4df,0xefb3eeb3035dfebe,0x235df993135df993,0x9884df93efb7e2d3,0x2b80e2b4e2d984df,0xe2b310eeb3e2b50e,0xe80f5efbab0e2b30,0xdf0e2b0d1df2b2b5,0xfb91197c2df114b2,0xe2b0eeb111e80f1e,0x11e2c1e13e80f1b7,0x811df5e80f3efb1e,0xbba2dfe72df2d1df,0xb1edc1e6b1efb1e6,0xb1edc1e6b1efb1e6,0xab9e83e6b2efbee6,0x35df0e82b6e1b5e8,0x800fe1b1e3ab8e83,0xe1bbe75e1b47741e,0xe52b0e5435df3e5b,0xae1b6e51eab0eeb0,0xe5abab0077e1bde5,0x69cf9e1bbe75e1b0,0x1e682e1b566f72df,0xabab661e36e677ab,0xeab1eeb3ae1bab77,0xe1bbe700fe1b1e31,0x611ab1e63e2b568c,0xe31eab0eeb3e2b6e,0xe1b7e2bde1babab1,3189489271]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9:=(((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5))) ++ ((stop_d_9_6 ++ (stop_d_9_7 ++ stop_d_9_8)) ++ (stop_d_9_9 ++ (stop_d_9_10 ++ stop_d_9_11))))
set_option maxRecDepth 16384 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5))) (LevelN_append (LevelN_append stop_l_9_6 (LevelN_append stop_l_9_7 stop_l_9_8)) (LevelN_append stop_l_9_9 (LevelN_append stop_l_9_10 stop_l_9_11))))
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 493 = stop_d_9.length := by decide +kernel
set_option maxRecDepth 16384 in
def stop_d_10:=[[wh,w2,w0,w1,w5,w3,w4],[w2,w0,w9,w1,w5,w3,w4],[w8,w2,w0,w1,w5,w3,w4],[wl,w2,w0,w1,w5,w3,w4],[w1z,w2,w0,w1,w5,w3,w4],[w1j,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w21,w3,w4],[w22,w2,w0,w1,w5,w3,w4],[w1m,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w2a,w4],[w2e,w2,w0,w1,w5,w3,w4],[w1y,w2,w0,w1,w5,w3,w4],[wf,w2,w0,w1,w5,w3,w4],[wc,w2,w0,w1,w5,w3,w4],[w2,ww,w0,w1,w5,w3,w4],[wr,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w12,w3,w4],[wu,w2,w0,w1,w5,w3,w4],[w2,w15,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w7,w4],[wt,w2,w0,w1,w5,w3,w4],[wi,w2,w0,w1,w5,w3,w4],[w2,wn,w0,w1,w5,w3,w4],[wo,w2,w0,w1,w5,w3,w4],[w14,w2,w0,w1,w5,w3,w4],[w2,w0,w16,w1,w5,w3,w4],[w11,w2,w0,w1,w5,w3,w4],[w2,w0,w2u,w1,w5,w3,w4],[w2,w0,w1,w5,w3,w6,w4],[w2,w0,w1,w3,w6,w4],[wj,w2,w0,w1,w3,w4],[w1p,w2,w0,w1,w5,w3,w4],[w3b,w2,w0,w1,w5,w3,w4],[w2,w0,w1,w5,w1v,w3,w4],[w37,w2,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 493) (nx := stop_x_9) (decHints stop_P 2742 [0x591f32f2b82f72f5,0x59c56c92f1eb1f6c,0x2f13ffb59c56b56b,0xbd53f5fba2f42f5d,0x75fbdbd30f30f84f,0xf63f07fe8f94fd8f,0xfb1f532f2b72f502,0x527f517f2e585fb1,0xfb1fb1f2bf8fbdbd,0x9f2b52b37f50b0d,0xf5f3fbdbd2b47f2b,0xfa4fb1f19f557fb1,0x95f5b1fbdbd29fb1,0xfbdbd577f39f567f,0x7ffb0dfbdbd49f9b,0x3f8b4fabf02f63f0,0x4f89c1e873f91f87,0xdfd4f859f8a5f8c,0x82fabf69f80d0d7c,0x97f9c87f88b5fb4f,0xc0dfdc0df9ccc0df,0xd0d79fc5ffc0dfe,0xc6c86b86b86c8e4f,0xbbf6b840f40f89f9,0xd0df9c9ca9f6b99f,0xd0df9d0dfa7f8fb7,0xdfdbfb7fcbffb8a,0x830f30febf0e0ded,0x7f8d7f8c7f89c12f,0xfd5f9c80d0db9f8e,0xd0d9cc9f04f9ce5,0x2f5f4f0d0df7ffbf,0x6c51cfb4fabf0cf7,0xdfd31f31fee0dffd,0x59c5e9f6cd9f2cff,0x9f08ffb59c56b56b,0x4d05f5fb0aff5f5f,0xfabf72f53cf18f1e,0xfdfd54cf06fe1fb4,0xcf52af516f2e51af,0x201df3af6cf4d4d5,0x14f26f5301dffdfd,0x1df46f83f36f28f5,0x57cffd538f4d4da0,0x1dffde01dffd4af,0x1df011df5fd4d4df,0x4d4d5311df8cf511,0x8611df4d4d93f5af,0xc80cf32f2b1cf73f,0xd0fd0f6c86b86b86,0xd0fd0f6b86b711df,0xf6af89cf811dffb8,0xf1ee0f15f8fbb11d,0x1f73f832f2bacf48,0x5f8d0f1e84cf06fe,0xf58f87af8021df82,0xf2b8af882b8e0fe0,0xdf2b9af2bd0f2b68,0xfaafe0fe0f2b621,0x8baf8921df8bcf8d,0x1dfd0f8e0fe0fccf,0x1dfe21dfd0fdcfc2,0x31dfe0fe0fd0ff2,0x6becfe0fe0f131df,0x1df0e6cfcf0e6c0e,0xe6c9c30e6b3e6c43,0xe6cfb0e6c531df0,0x1f88585caf0e6cdc,0xc0c58332e56c2e3,0x731dfab33ab1e6c8,0xdf0c0cdaf831df33,0xf3b31df339e6ca31,0xeaf30c0cababc31d,0x1df0e6c0e6b30c0c,0xb3e6cf31df0e6ce3,0xc041df0e6c9c30e6,0xf0e6cdc0e6cfb0e6,0xe6c881af885f141d,0x1dfab33ab31f31f1,0xc80c0c341df83324,0xfab33ab31f31f1e6,0x641df541df33441d,0x6c1e31f741df0c0c,0xaf333e6c31f31f1e,0x30c0cabab941df3f,0x2e858530c0ca41df,0x3359c9c1e6b1e40f,0xb41df6e6b88b8b58,0x33d41dfc41df2e6b,0xdf8b8bf41dfe41df,0xb33e40f09fe6b051,0xdf0e6b151df0e6bf,0x1df6b6bdc0e6b251,0xf0e6b0e9c38b8b35,0xe6b551df0e6b451d,0xe6bfb0e6b651dfb,0x5c4f5751df0e6bdc,0x33540f40f6e6b25f,0xb951df8b8b5851df,0x51df6b6b0e40f2e6,0xb8bc51dfb51df33a,0xf3e40fde6bd51df8,0x1dffbfb38b8be51d,0xf0efb061df0efbf5,0xfb31f31f1efb161d,0xf6b1efb261df6c1e,0xfb40f40f1efb361d,0x5f5461df0efbdc3e,0x41df2c2c5021df5a,0xffb74f0e574f74f2,0x1df1b1b52efb561d,0x861df2c2c761df66,0x1efb5a61df961df5,0x1df2c5a3f1b1b78f,0xc1b1be61df2e2cd6,0xb0bf1b1b52efb2c2,0x3ab2e816f817f1e1,0xb3f3fb561dffbab3,0x881f81f171df2efb,0xb33fbab33abab883,0xaf3a7f3371df1bff,0x671df571df471df6,0x6c6e3771df81f81f,0x81f81f36b36c36b3,0xb39c3324f335f338,0x381f81fab6b39c36,0x1f81ffbb3ff51df3,0xe81fb71dfa71df38,0x1df42f30efb88f31,0xf71dff5f3e71dfd7,0x31e670df6c3081df,0xf39c36b36b39c36c,0x81df60f34f356fb3,0x66f60f60f30f30f3,0x9f544f681df581df,0x670df670df37af55,0xffbb3f3fb1e5abab,0x1df60f60f5fb881d,0xbab670df670df398,0xa81dffb33fbab33a,0xf6e3b81df60f60f,0xc81df33670df60f6,0x60f60fababd81df3,0x6ffbfb360f60ffb3,0xdf0efbe81df0efb5,0xb6c0efb6b0efbf81,0xf1efb091df6b1ef,0xbf0efbdc3efb40f4,0x2f62f2e82af827f2,0xefb62f62f851df86,0x81b1b3bffb881df2,0xf62f491df88391df,0xdf1efb62f691df4b,0x862f891df1b1b791,0x1ba91df2e2c991df,0xb1b62f2efb2c2c1b,0xf50edc1e1bb91df1,0x5f5d91dfc91df53,0x56beb6c5f91df76f,0x56b56b59c56ceb6b,0x51a1df0a1dffb59c,0x3a1df9fb2a1df34f,0x5cf57c0dfd4f530f,0x2e5341dfebeb558f,0xdf3e30f3bf5171df,0xa1dfebeb4a1df3a1,0x8a1df57a1df23f55,0x9ba1dfaa1df9a1df,0x1dfeb51e30fca1df,0xbfa1dfebea1df5da,0x1df51b1df86f52ee,0x15f88e30f3b1df2b,0xdf12f85b1df4b1df,0xb86b86c87b1df6b1,0x9c96b86b99c86c86,0x8f89b1df8b1dffb8,0xf3a1df9fbab1df8,0xe83af6cf69f8f8f3,0xf8661df8951df892,0x2e30f3a1df98981d,0x1df9cb1df88bb1df,0x1dffb1df9eb1dfdb,0xe30f2c1df1c1df0c,0xdf84c1df893c1df2,0x3f92eeb6c1df85c1,0xc1df9c1df98c1dfc,0xe6c1e30f96f2e9a,0x6c6cdc1df6ccc1df,0xe31f2b201dfb5f2b,0x33761dfab33ab6c2,0xdf0c0c4a1df391df,0xe6b2e6c1e31fbb1,0xe6cec1df0e6c9c3,0xc1df0e6cdc0e6cfb,0x2bab33ab6c3e31ff,0x1df0c0c2b0d1df33,0x1df332e31f6e6c1d,0xc0cabab3d1df32d,0xf0e6c30c0c4d1df3,0x31f6d1df0e6c5d1d,0xe6c9c30e6b2e6c1e,0xe6cfb0e6c7d1df0,0xb0df8d1df0e6cdc,0xb1e6c8af301df87f,0x91df33861dfab33a,0xccb1df0c0c5a1df4,0xfab33ab31f31f2e6,0xc0ca6fad1df335b,0x1f1e6c1e31fcd1df,0x3dd1df333e6c31f3,0xdf30c0cababed1df,0x6f97f37f30c0cfd1,0xf2e6b98f6e6b68f2,0x3f4bf33961df1e1d,0xf2e6bdb1df8b8b2,0x2e1df9c9c1e6b0e4,0x8b8b4e1df3e1df33,0x3e40f09fe6b5e1df,0xe6b6e1df0e6bfb3,0xf6b6bdc0e6b7e1df,0x1df0e6b38b8b8e1d,0xb0e9cae1df0e6b9e,0x6bfb0e6bbe1dfbe6,0xf2bce1df0e6bdc0e,0x40f2e6b2b14fcc0d,0x1df33a61df6b6b0e,0xeb1df8b8b7a1df69,0xdf332b40f40f6e6b,0x6bee1df8b8b2bde1,0x8b8bfe1df3e40fde,0xf1dffb0f1df0efb3,0xb28fdc0df2bfbfb1,0xf441df2c2c731df2,0xbf2fa51dfd41dff2,0xb1df1b1b8a1df1ef,0x1f1efb2f1dffbfbf,0xb3f1df6c1efb31f3,0xf1efb4f1df6b1ef,0xdf0efbdc3efb40f4,0xdf2b5bf2c2c2b5f1,0xb6f1dffbf2f2b2e1,0x2f7f1df1b1b2b2ef,0xf1df2e2c8f1df2cf,0xf2f2efb2c2c1b1b9,0x9f1e1baf1df1b1b,0xf55f39af36fec0df,0xfb33fbab33abab55,0xf3a7f3cf1dfbf1df,0xa1dfef1dfdf1dff5,0x5f55f30c1df2d2d9,0x6f1dffbab33abab5,0xda8f2efbff1df3fb,0x2df6c6e3102df2d2,0x5f6c355f55f6bf20,0xd2d331f402df55f5,0xdf602df7bf3355f2,0x3902df3802df3702,0xd2dab6b39c36b39c,0xdfbff1df2f1df332,0xdfb02dfa02df32d2,0x2df0e2dd02dfc02,0x2f3f02df330f30fe,0xf6af3112df012df4,0x6c30efb312df212d,0x6b39c36c31ef60df,0x12dfff1df39c36b3,0x12df1e80f512df34,0x83ffc0df2b712df6,0xbabf60dff60df32b,0xaa1dffb33fbab33a,0x60df31c1df80f80f,0xfbab33ababf60dff,0xb812dffbff1df3fb,0xe3912df80f80f2bf,0xdf33f60df80f80f6,0x80fababb12df3a12,0xefb380f80ffb380f,0xbd12df0efbc12df0,0xfb6b0efb412dffbf,0xbe12df6b1efb6c0e,0xbdc3efb40f40f1ef,0x6fc5f47ff12df0ef,0xf2c2c831df621df4,0x51dfe41dff0f541d,0xb1bba1df1efbf0fb,0xf2c2c0d1df2c1df1,0xe1df3e1dff0fad1d,0xffb812df2efbf0fd,0xf0f122df1b1b022d,0x322df2e2c222df2c,0xb422dffb2c2c1b1b,0xb1bf0f1efb522dff,0xdf53f91e1b622df1,0x2df922df822df722,0xa01df79f2b15f9a2,0xf9641dfebebdaf2b,0x1df78f9c51dff41d,0x1df9791dfa81df67,0xb96beb6c94e30fca,0xc96b96b99c96ceb6,0xf9c22dfb22dffb99,0x22df9fbd22df512d,0xdf9a6febeb2b30fe,0x2df2ba8f2b92b4e1,0xfeb9e22df3e30f02,0x32dfeb032df9f22d,0x332df232df92eeb1,0xdf2e9532df432df9,0x32df05f91e30f632,0xf932df12f9832df7,0x96beb6c90edca32d,0x96b96b99c96ceb6b,0x9c32dfb32dffb99c,0x2df9fbd32dff02df,0xaf38fe4ff3f30fe2,0x9741dfebeba31dfa,0xdfa3f9d51df051df,0x30f891dfb81df771,0xebeb1d1df3c1df2e,0xee1df5e1df9cd1df,0x912df102df7f1df9,0x2e30fe22df9122df,0xebf32df9e32dfeb9,0xf142df92eeb042df,0xf442df342df9242d,0xe6b542df0e6b5e30,0xb742df0e6b642df0,0x42df6e6b842df0e6,0xe6bdc0e6bfb0e6b9,0xf7cfc7f57fa42df0,0x61df1e6b6c2e6bbc,0xb8bda1df991df33d,0x1e6b6c2e6b4c1df8,0x22df222df338f1df,0x6c5e6be32df8b8bf,0xb42df3e40f6e6b1e,0xdf4afd7f19f38b8b,0xdffbc42df0efb921,0xefbab33ab3e6cd42,0xb5c1df1b1bea1df1,0xcf42dffbe42df0ef,0xbab33ab31f31f3e6,0x32df1b1b032df1ef,0x1efb052df6b4e6cf,0xefbdc3efb40f40f,0xfb1e6c1e31f152df,0x1b1bab3efb1e0c2e,0x6c252df0e6c1e1b3,0x452df0e6c352df0e,0xe6b3e6c552df0e6c,0x6cdc0e6c0e6b9c30,0x1dfe7fa4f652df0e,0x33ab6c2e31fbafe0,0xc0cfa1df2c332cab,0x3ab6c2e31f6c1df0,0xc132df2c332cab3,0x2e31f7e6c042df0c,0xbab852df3752df33,0x29f30c0c2c30c0ca,0xf0e6cccff01dfb9f,0x3e6ca52df50f952d,0x1df33e61dfab33ab,0xb52df0e6c1e30fa9,0x33ab3e6cc52df50f,0xf322df339f1dfab,0x6c9c30e6b0e6c4e3,0x31ffb0e6cd52df0e,0xdf3e52df330e6cce,0xf95f4e30fababf52,0x2e6bc21df011dfd5,0x3fb40f1e6b40f40f,0x62df6b062df6bfb3,0x62df6b262df2e6b1,0xf2e6bc3f8b8b86f3,0xf3fb40f1e6b40f40,0x62df6b422dffb37b,0xb232df562df2e6b4,0xf08fe6b142df8b8,0xedc40f40f2e6b3e4,0x38b8bfb9c9c0e6b0,0x6b762df662df6b6b,0xf67f6b6b30f30f1e,0xbb31dfdcf111dfe5,0xc81df35ffbfaf6b6,0x6b6b962df862dffb,0xc1b1dfb62dfa62df,0xb6b2d1df8c1dfdcd,0x2df602dffbdd1df6,0xdf522dffba12df70,0x32dfd62df6b6bc62,0xdf6bfb242dfdcdc3,0xdcdce52df2e6b752,0x2dfdcdcfb0e40f6b,0xdcdc072dff62dfe6,0x72dfde40f6b172df,0xf8cf04f39f1e40f2,0xfd3fd3fc31dfe21d,0xfbd81df24ffb941d,0x9c1df22f22f2b1df,0xed1dfd3fd3f3d1df,0xdffbb12df802dffb,0xfb342df22f22f432,0xff52dffb852dfd3f,0x22f22ffbd3f22f22,0x6b472df0e6b372df,0x672df0e6b572df0e,0x2df8e6b772df0e6b,0x72df0e6bdc3efb27,0x21df311dfc9f77f8,0x1b3b1df1efb5e6bf,0xffbfb5e6bac1df1b,0xb1b532df0efb902d,0xe40f00fe6b442df1,0x6b972df0e6b1e1b2,0xb72df0e6ba72df0e,0x2dfbe6bc72df0e6b,0xf9bf0e9cfb0e6bd7,0xbf5e6b031df5affb,0xe6b1e30fb91df330,0x30f622df33af1df5,0x5e30f2e40fde6b1e,0xaf131df93ff7f49f,0x351df9a41dfebebe,0xe72dffbfb99e51df,0x2e30f3efbf72dffb,0xd1dfebeb4d1df96f,0xfb99fe1df8e1df9f,0xfb182dffb082dffb,0xeb91e30f632df93e,0xceb6bfbfb99b42df,0xb6bfbfb2eeb3efb6,0xffbc8fc8f282dff,0x5e30fc8fc8f5efb4,0xf1b34f3fb4e30ffb,0x3482df1b88f3382d,0x2df3582df1b512df,0x36b36c3682df1bf0,0xc36b36b39c36c36b,0xffb0dffbfb1e30f9,0xbebeb3ecf611dff4,0x30f1b331bab33aba,0xbab33ababebeb31e,0xeeb6e31e30f1b331,0xab372df3e62df330,50787983157675]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 35 = stop_d_10.length := rfl
def stop_d_11:=[[w2,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 35) (nx := stop_x_10) (decHints stop_P 62 [0xf92f91f32f82f72f,0x2fd2f40f13f31f31,0x75f84f53fa2f40f4,0xfe8f94f30f30fd8f,0x2f63f40f07f31f31,0xf8f27f17f85f40f0,0xf37f30f30f0b0df,0x31f47f40f09f31f4,0xf30f30f57f31ff3f,0x9f40fa4f19f40f31,0x67f30f30f40f95f2,0x77f30f30f39f]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 12370149300818009407
def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [14]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [17, 15]⟩, ⟨.or, [16, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 6) (p2 := 14) (p3 := 46) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127873__k14

theorem PEqualNP.Outside.V_meta_127873__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370149300818009407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370149300818009407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127873__k14.upper, PEqualNP.Outside.V_meta_127873__k14.lower⟩
