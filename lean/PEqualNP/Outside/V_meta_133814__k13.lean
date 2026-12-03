import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133814__k13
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
def p0 (z:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x z then true else p0 z xs
theorem p0_eq (z:Nat) (l:LN):p0 z l=l.any (Nat.beq · z):=by induction l with | nil=>rfl | cons x xs ih=>unfold p0;cases h:Nat.beq x z<;>simp only [List.any_cons,h,bcf,bct,Bool.false_or,Bool.true_or,ih]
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
def q8e (vs:LN) (w vi vj:Nat) (ng:B) (r:Nat):Nat:=let q:=q8 vs w r;Nat.lor q (if q.testBit vi^^ng then Nat.pow 2 vj else 0)
def r3e (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w vi vj:Nat) (ng fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&Nat.blt vj 6&& !(vs.contains vj)&& !(m6 w vj)&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8e vs w vi vj ng r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSliceEq {u R T E R' E' G d L vs w vi vj ng fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3e u R T R' G d vs w vi vj ng fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3e,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,w6⟩,vj6⟩,vjn⟩,wjv⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr vjn;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r0e:∀ r,q8e vs w vi vj ng r<64:=fun r=>by unfold q8e;change Nat.lor _ _<2^6;exact Nat.or_lt_two_pow (r0 vs w r w6 fun v hv=>R6 v (hvs v hv).1) (by split;exact Nat.pow_lt_pow_right (by decide) vj6;decide)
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
 let f:a4->a4:=fun r=>⟨q8e vs w vi vj ng r.val,r0e r.val⟩
 have hne:∀ r i,i≠vj->(q8e vs w vi vj ng r).testBit i=(q8 vs w r).testBit i:=fun r i hi=>by unfold q8e;rw [n3,q9,decide_eq_false hi,baf,bof]
 have hvjn:vj ∉ vs:=decide_eq_false_iff_not.mp vjn
 have heq:∀ r,(q8e vs w vi vj ng r).testBit vj=((q8 vs w r).testBit vi^^ng):=fun r=>by unfold q8e;rw [n3,r1 vs w r vj hvjn,wjv,bfo,q9,decide_eq_true rfl,bat]
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases ivj:i=vj
  · subst ivj
    by_cases ivi:vi ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp ivi;obtain ⟨j6,jR⟩:=hR' j hj
      have hb:∀ r:a4,c1 (f r) (m4 (m9 i))=(c1 r (m4 (m9 j))^^ng):=fun r=>by rw [n1,n1,o5 ⟨i,i6⟩ (f r),o5 ⟨j,j6⟩ r];exact (heq r.val).trans (by rw [r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2])
      cases ng
      · rw [show q3 f (h8 (m4 (m9 i)))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;simpa only [Bool.xor_false] using hb r];exact .inl (m3m (m3m jR))
      · rw [show q3 f (h8 (m4 (m9 i)))=f6 (h8 (m4 (m9 j))) from funext fun r=>by change c1 (f r) _ = !(c1 r _);simpa only [Bool.xor_true] using hb r];exact h1 (.inl (m3m (m3m jR)))
    · exact .inr (.inl ⟨w.testBit vi^^ng,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),heq r.val,r1 vs w r.val vi ivi]⟩)
  · by_cases iv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
      rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r,hne r.val vs[j] ivj];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
      exact .inl (m3m (m3m jR))
    · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),hne r.val i ivj];exact r1 vs w r.val i iv⟩)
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
def canon (d x:Nat):Nat:=let dx:=Nat.xor d x;bif Nat.blt dx x then dx else x
def u1' (m:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x m then true else u1' m xs
theorem u1'_mem {m:Nat} {P:LN} (h:u1' m P=true):m ∈ P:=by induction P with | nil=>cases h | cons x xs ih=>unfold u1' at h;cases e:Nat.beq x m<;>rw [e] at h;exact .tail _ (ih h);exact (be e)▸.head _
def u1 (d:Nat) (P:LN) (m:Nat):B:=u1' (canon d m) P
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B):u0->B
 | (d,cL,cp,P)=>
  let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
  let gz:=cz||u1 d P mz
  let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
  if (u|| !gz)&& !(ca||u1 d P ma) then false else
  let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
  if (v|| !gz)&& !(cb||u1 d P mb) then false else
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if gz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,bo] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | h
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · have hm:=u1'_mem h;unfold canon at hm;dsimp only at hm;cases hb:Nat.blt (Nat.xor d (Nat.land w d)) (Nat.land w d)<;>simp only [hb,bcf,bct] at hm
    · exact hP' _ hm
    · have e:=hP' _ hm;rw [show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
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
 obtain ⟨hka',h⟩:=hk (u|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 obtain ⟨hkb',h⟩:=hk (v|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 have hka:u=true->(u3 d a||u1 d P (Nat.land a d))=true:=fun hu=>hka' (by rw [hu];rfl)
 have hkb:v=true->(u3 d b||u1 d P (Nat.land b d))=true:=fun hv=>hkb' (by rw [hv];rfl)
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,bl] at h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=hka' (by rw [hz];simp only [bnf,Bool.or_true])
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=hkb' (by rw [hz];simp only [bnf,Bool.or_true])
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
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
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,(r7 u (r8 s.1 s.2.2.1) c.2).map (canon s.1))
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
 have b2':t0 f bk ((r7 true (r8 (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1) q.2).map (canon (Z.getD q.1 (0,0,[],false)).1)):=fun v hv=>by
  obtain ⟨x,hx,rfl⟩:=mm.mp hv;unfold canon;dsimp only;cases hb:Nat.blt (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x) x<;>simp only [bcf,bct]
  · exact b2 x hx
  · rw [show r9 f (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x)=f6 (r9 f x) from funext fun r=>by have hd:=dm r;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]];exact h1 (b2 x hx)
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2',lo⟩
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
theorem aa9_in {l:L t} {b:L t} {x:t} (hb:b ∈ toC16 l) (hx:x ∈ b):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 rcases gm hb hx with hm | hm;cases hm;exact hm
def toC256 (l:L t):L (L (L t)):=toC16 (toC16 l)
def aa82 (cs:L (L (L t))) (i:Nat):Option t:=match aa8 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa92 {l:L t} {i:Nat} {x:t} (h:aa82 (toC256 l) i=some x):x ∈ l:=by
 unfold aa82 toC256 at h;cases hb:aa8 (toC16 (toC16 l)) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;exact aa9_in (aa9 hb) (p6 h)
abbrev Tabs:=L u0×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.mts (t:Tabs):LN:=t.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2
abbrev q0:=Nat×Nat×Nat×L (L u0)×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,n0,_,nx):=c
 match aa82 nx (Nat.sub i n0) with | some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&kd.all (p0 · s) | none=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):ST->Option ST
 | (ct0,ct1,ct2,ct3,rest)=>
  if k7o c.2.1 pq a b z u v ct0 then some (ct0,ct1,ct2,ct3,rest)
  else match rest with
   | []=>none
   | 0::tl=>if k7o c.2.1 pq a b z u v ct1 then some (ct1,ct0,ct2,ct3,tl) else none
   | 1::tl=>if k7o c.2.1 pq a b z u v ct2 then some (ct2,ct0,ct1,ct3,tl) else none
   | 2::tl=>if k7o c.2.1 pq a b z u v ct3 then some (ct3,ct0,ct1,ct2,tl) else none
   | h::tl=>
    let i:=Nat.sub h 3
    if Nat.blt i c.2.2.1 then
     match aa8 c.2.2.2.1 i with
     | some ct=>if k7b_2 c.2.1 pq a b z u v ct then some (some ct,ct0,ct1,ct2,tl) else none
     | none=>none
    else if ab0nx c pq a b z u v i then some (ct0,ct1,ct2,ct3,tl) else none
def ab2 (c:q0) (rl:Nat) (pq:LN) (a b z:Nat) (u v:B) (m:Nat):Option ST->Option ST
 | none=>none
 | some st=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some st
  else ab2s c pq a b z u v st
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (pq:LN) (st:ST):Option ST:=
 let m:=Nat.lor kR kz
 ab2 c rl pq a b z false false m (ab2 c rl pq a b z false true (Nat.lor m kb) (ab2 c rl pq a b z true false (Nat.lor m ka) (ab2 c rl pq a b z true true (Nat.lor m (Nat.lor ka kb)) (some st))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (pq:LN):Option ST->Option ST
 | none=>none
 | some st=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some st else ab3 c rl a b z ka kb kR kz pq st
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q:LN) (st:ST):Option ST:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y;let pq:=p++q
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) pq (some st)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) pq h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) pq h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) pq h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | y::bs,_::q,_::sfs,pk,st=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q st with | none=>none | some st'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) st'
 | _,_,_,_,st=>some st
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | x::as,_::q,_::sfs,pk,st=>
  match ab5 c rl s x p as q sfs pk st with | none=>none | some st'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) st'
 | _,_,_,_,st=>some st
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | some (_,_,_,_,hs')=>some hs' | none=>none
def k7b_0l (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c i0 i1 i2 i3 T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0l c i0 i1 i2 i3 T bm pn rm P Q ss hs'
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN) (Ws:L LN) (hs:LN):B:=
 let cs:=c.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,cs,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,toC16 t.cuts,toC256 nx)
def u9o (R:LN) (T:Nat):Option u0->Prop | none=>True | some ct=>u9 R T ct
def stOk (R:LN) (T:Nat) (st:ST):Prop:=u9o R T st.1/\u9o R T st.2.1/\u9o R T st.2.2.1/\u9o R T st.2.2.2.1
theorem k7o_ok {R T ct k r a b o u v} (hc:u9o R T ct) (h:k7o k r a b (n0 o a b) u v ct=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 cases ct with | none=>cases h | some c=>exact v0 (R:=R) hc h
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
theorem ab2x {c rl pq a b z u v m o r} (h:ab2 c rl pq a b z u v m o=some r):∃ st,o=some st/\ab2 c rl pq a b z u v m (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz pq o r} (h:k7b_1 c rl s a b z ka kb kR kz pq o=some r):∃ st,o=some st/\k7b_1 c rl s a b z ka kb kR kz pq (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0nx {R T t k nx r a b o u v hi} (_ :TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 unfold ab0nx q1 at h;dsimp only at h
 cases hn1:aa82 (toC256 nx) (Nat.sub hi t.cuts.length) with
 | none=>rw [hn1] at h;cases h
 | some sn=>
  rw [hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
  have ha:=ae.mp h0;rw [<-p2]
  exact m0 (a0 (p2 ..▸nk) (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨x,hx,rfl⟩:=mm.mp hw;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
theorem ab2s_pres {R T t k nx pq a b z u v st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b z u v st=some st'):stOk R T st':=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · cases h;exact ⟨h0,h1,h2,h3⟩
 · split at h
   · cases h
   · split at h <;> first | (cases h;exact ⟨h1,h0,h2,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h2,h0,h1,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h3,h0,h1,h2⟩) | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | (cases h;exact ⟨(ht rfl).1 ct (aa9 hg),h0,h1,h2⟩) | cases h
     · split at h <;> first | (cases h;exact ⟨h0,h1,h2,h3⟩) | cases h
theorem ab2s_ok {R T t k nx pq a b o u v st st'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v st=some st'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · exact k7o_ok h0 ‹_›
 · split at h
   · cases h
   · split at h <;> first | exact k7o_ok h1 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h2 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h3 ‹_› | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | exact v0 ((ht rfl).1 ct (aa9 hg)) ‹_› | cases h
     · split at h <;> first | exact ad0nx ht hn nk ‹_› | cases h
theorem ab2_pres {R T t k nx rl pq a b z u v m st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2 (q1 t k nx) rl pq a b z u v m (some st)=some st'):stOk R T st':=by
 unfold ab2 at h;dsimp only at h;split at h
 · cases h;exact hs
 · exact ab2s_pres ht hs h
theorem k7b1_pres {R T t k nx rl s a b z ka kb kR kz pq st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:k7b_1 (q1 t k nx) rl s a b z ka kb kR kz pq (some st)=some st'):stOk R T st':=by
 unfold k7b_1 at h;dsimp only at h;split at h
 · cases h;exact hs
 · unfold ab3 at h;obtain ⟨_,g3,c4⟩:=ab2x h;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
   exact ab2_pres ht (ab2_pres ht (ab2_pres ht (ab2_pres ht hs c1) c2) c3) c4
theorem ab4_pres {R T t k nx rl s x y kR p q st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab4 (q1 t k nx) rl s x y kR p q st=some st'):stOk R T st':=by
 unfold ab4 at h;obtain ⟨_,g3,r4⟩:=ab4x h;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 exact k7b1_pres ht (k7b1_pres ht (k7b1_pres ht (k7b1_pres ht hs r1) r2) r3) r4
theorem ad2 {R T t k nx s x y kR o u v p q st ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hst:stOk R T st) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q st=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m st' st'' ex},stOk R T st'->ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl pq a b z u v m (some st')=some st''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m st' st'' ex hs' hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk hs' br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.1 ht'.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {st1 st2},stOk R T st1->uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) pq (some st1)=some st2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz st1 st2 hs1 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp ((p0_eq ..).symm.trans hs');exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨s3,g3,c4⟩:=ab2x h4;obtain ⟨s2,g2,c3⟩:=ab2x g3;obtain ⟨s1,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
  have hs1':=ab2_pres ht hs1 c1;have hs2':=ab2_pres ht hs1' c2;have hs3':=ab2_pres ht hs2' c3
  cases u<;>cases v
  · exact cbr hs3' (ac4 hkR kz) (ep false false) c4
  · exact cbr hs2' (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr hs1' (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr hs1 (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨s3,g3,r4⟩:=ab4x hpk;obtain ⟨s2,g2,r3⟩:=ab4x g3;obtain ⟨s1,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 have hr1:=k7b1_pres ht hst r1;have hr2:=k7b1_pres ht hr1 r2;have hr3:=k7b1_pres ht hr2 r3
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) hst (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) hr1 (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) hr2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) hr3 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {R T t k nx} {rl:Nat} {s P Q:LN} {x:N4} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 (q1 t k nx) rl s x p ws ww (ab1 ws) pk st=some ho->stOk R T ho/\∀ w ∈ ws,ac9 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ hst _ _ _ hgo;unfold ab5 at hgo;cases hgo;exact ⟨hst,fun _ hw=>(by cases hw)⟩
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases pe:ab4 (q1 t k nx) rl s x hd (Nat.lor pk sf) p q st with | none=>rw [pe] at hgo;cases hgo | some st'=>
     rw [pe] at hgo;dsimp only at hgo
     have hst':=ab4_pres ht hst pe
     obtain ⟨hho,ihw⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo)
     refine ⟨hho,fun w hw=>?_⟩
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,st,st',hst,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st1,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=ihw w hw
       exact ⟨a,b,k',h1,h2,hh1,p'.trans (by rw [mp];exact perm_middle.symm),k'',e'⟩
theorem ad4 {R T t k nx} {rl:Nat} {s P Q:LN} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 (q1 t k nx) rl s p ws ww (ab1 ws) pk st=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x y\/ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases bk0:ab5 (q1 t k nx) rl s hd p tl q (sf::sfs) pk st with | none=>rw [bk0] at hgo;cases hgo | some st'=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 (q1 t k nx) rl s hd p tl q (ab1 tl) pk st=some st':=st1▸bk0
     obtain ⟨hst',hbk⟩:=ad3 ht tl q p pk st st' hst hq htl hkP bk
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk y hy';exact .inl ⟨a,b,k',h1,h2,hh1,(Perm.cons x.1 p').trans hm,k'',e'⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk x hx';exact .inr ⟨a,b,k',h1,h2,hh1,(Perm.cons y.1 p').trans hm,k'',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩) (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx i0 i1 i2 i3 s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (hi0:u9o R T i0) (hi1:u9o R T i1) (hi2:u9o R T i2) (hi3:u9o R T i3) (h:ab8 (q1 t k nx) i0 i1 i2 i3 T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=(p0_eq ..).trans (an.mpr ⟨x,hx,Nat.beq_refl x⟩);rw [pr.2] at this;cases this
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
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->stOk R T h1->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hh1 hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hh1 hpk) k' (by omega) tl
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 ht (k:=k) (nx:=nx) (rl:=s.length - 2) wi s [] 0 (i0,i1,i2,i3,hs) ho' ⟨hi0,hi1,hi2,hi3⟩ fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hh1 hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hh1 hpk
def ad7 (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts
theorem mkDagCfg {u R T E t n0 bm pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 bm pn rm am P Q=true):DagCfg u R T E t n0 bm pn rm am P Q (toC16 t.cuts):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨h0,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 bm pn rm am P Q cs nx} (hs:LN) (hC:DagCfg u R T E t n0 bm pn rm am P Q cs) (hI:LevelN u T k nt) (hnx:nx=toC256 nt) (h:ab9 u T k n0 bm pn rm am P Q cs nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,epn,ebm,erm,eam,eP,eQ,ecs⟩:=hC
 subst e0 epn ebm erm eam eP eQ ecs hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
 have hi:∀ i,u9o R T (aa8 (toC16 t.cuts) i):=aa8_u9o (ht rfl).1
 have lp:∀ (Ws:L LN) hs,k7b_0l (q1 t k nt) (aa8 (toC16 t.cuts) 0) (aa8 (toC16 t.cuts) 1) (aa8 (toC16 t.cuts) 2) (aa8 (toC16 t.cuts) 3) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0l at hl;cases h1:ab8 (q1 t k nt) _ _ _ _ T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) (hi 0) (hi 1) (hi 2) (hi 3) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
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

namespace Packed
def bt (v i:Nat):Bool:=Nat.testBit v i
abbrev BS:=Nat×Nat×List Nat
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+1024,ws)
def adv (s:BS) (n:Nat):BS:=(s.1>>>n,s.2.1-n,s.2.2)
def rH (c:Nat→Nat×Nat):Nat→Nat→BS→List Nat→List Nat
 | 0,_,_,a=>a.reverse
 | n+1,f,inp,a=>
  let s:=rf inp;let p:=c s.1;let b:=s.1>>>p.2
  if p.1=65536 then rH c n f (adv s (p.2+14)) ((b&&&16383)::a)
  else if p.1=65537 then rH c n (f+1) (adv s p.2) (f::a)
  else if p.1=65538 then rH c n f (adv s (p.2+4)) (ae0 (a.headD 0) ((b&&&15)+4) a)
  else if p.1=65539 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::a)
  else if p.1=65540 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::h::a)
  else if p.1=65541 then rH c n f (adv s (p.2+4)) ((f-1-(b&&&15))::a)
  else if p.1=65542 then rH c n f (adv s (p.2+7)) ((f-1-(b&&&127))::a)
  else if p.1=65543 then rH c n f (adv s (p.2+10)) ((f-1-(b&&&1023))::a)
  else if p.1=65544 then rH c n (f+2) (adv s p.2) ((f+1)::f::a)
  else rH c n f (adv s p.2) (p.1::a)
def hints (c:Nat→Nat×Nat) (o f:Nat) (d:List Nat):List Nat:=rH c o f (0,0,d) []
def rSt (ws:List (List Nat)) (w:Nat):Nat→BS→List Nat→List Nat×BS
 | 0,st,a=>(a,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→Nat→List Nat→BS→List (List Nat)
 | 0,_,_,_=>[]
 | n+1,pm,pn,st=>
  let s:=rf st
  let (rm,s1):=if s.1%2=0 then (pm,adv s 1) else ((s.1>>>1)&&&((1<<<nw)-1),adv s (nw+1))
  let s1:=rf s1;let kp:=mW pn s1.1;let s2:=rf (adv s1 pn.length)
  let (nn,s3):=if s2.1%2=0 then (1,adv s2 1) else if (s2.1>>>1)%2=0 then (2,adv s2 2) else if (s2.1>>>2)%2=0 then (0,adv s2 3) else ((s2.1>>>3)&&&15,adv s2 7)
  let p:=rSt ws w nn s3 kp
  gW (mW rs rm) (gW p.1 [])::rSs rs ws w nw n rm p.1 p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n 0 [] (0,0,d)
def u8 (w:Nat):List Nat:=[w&&&0xffffffffffffffff,(w>>>64)&&&0xffffffffffffffff,(w>>>128)&&&0xffffffffffffffff,(w>>>192)&&&0xffffffffffffffff,(w>>>256)&&&0xffffffffffffffff,(w>>>320)&&&0xffffffffffffffff,(w>>>384)&&&0xffffffffffffffff,(w>>>448)&&&0xffffffffffffffff]
def gB:List Nat->List (List Nat) | a::b::r=>(u8 a++u8 b)::gB r | [a]=>[u8 a] | []=>[]
def uCg:Nat->Nat->List (Nat×Nat×Nat)×Nat
 | 0,w=>([],w)
 | n+1,w=>let (gs,w'):=uCg n (w>>>12);((w&&&3,(w>>>2)&&&31,(w>>>7)&&&31)::gs,w')
def uCc:Nat->Nat->List (Nat×List (Nat×Nat×Nat))
 | 0,_=>[]
 | n+1,w=>let (gs,w'):=uCg ((w>>>8)&&&7) (w>>>11);(w&&&255,gs)::uCc n w'
def uC (ws:List Nat):List (Nat×List (Nat×Nat×Nat)):=ws.flatMap fun w=>uCc (w&&&255) (w>>>8)
end Packed
open Packed
abbrev LA:=@LevelN_append
def g_bank:=gB [0x33330000333300003300330033003300f0f00000f0f00000ff00ff000000000055005500550055000000ffff000000000000f0f00000f0f0aa00aa00aa00aa00,0xffffff00ffff000000000000aaaaaaaa55ff55ff0000000000f000f0f0f0f0f055005500ff00ff00f000f000f000f000aaaaaaaa0000000000000000ff00ff00,0xddccddccddccddccffffffffffff0000ff00ff0055005500fcfcfcfcfcfcfcfcffffaa00ffffaa00aa00aa0000000000ff000000ff000000cc00cc00cc00cc00,0xfcf0fcf0fcf0fcf0ffccffccffccffcc000000f00000f0f000ff000000ff0000ffffffffaa00aa00cccc0000cccc00004444444444444444bbaabbaabbaabbaa,0xfcfcccccfcfccccc0000ff000000000000f000f0a0f0a0f0fcccfcccfcccfccc00cc00cc00cc00cc000055ff0000000022aa22aa22aa22aa0000ff000000ff00,0xf000f000f000f000000000aa00aa0000ff00ff00000000f0f0f0f0a000a00011001100110011000f00ff000f00ff003030303030303030faaafaaafaaafaaa,0xffffffffff00ff0000aa00aaaaaaaaaaff000000ff00ff00ffff0000ffffaaaaffffaa0000000000f0f000f0f0f0f0f0eeeeeeeeeeeeeeee00f0f0f000f0f0f0,0xc0f0c0f0c0f0c0f0fafaaaaafafaaaaaffaaffaaffaaffaaffff0000ffffff000000f0f000000000aa00aa00aaaaaaaa00ff00ffff00ff00fafafafafafafafa,0xaa00ffffaa00aa000000ffff0000aa00ffffff00ffffff003300ff003300ff00c0c0c0c0c0c0c0c033330000ff33ff00000000000000f0f0f0000000f0000000,0xff00fff0ff00fff0f000f0f0f000f0f05454545454545454ffffff00ffff55000000cccc0000cccc00cccccc00ccccccaaaaaaaa00aa00aa0000aaaa0000aaaa,0xcc00cccccc00cccc3000300030003000fff0ff00fff0ff00ff00ff00ff00000050f050f0f0f0f0f032322222323222228888888888888888ff000f00ff000f00,0xaaaaaaaaaa00aa000000aaaa00000000ff00ffffff00ff00000000ff00000000ffffaa00ffff0000ffff00f0fffff0f0ffccff00ffccff00cc000000cc000000,0xffffff0000000000aaaa0000aaaaaaaaffffffffffffaa00f3f03300f3f03300500050005000500032323232323232320f000f000f000f0000aa00aa00aa00aa,0xa000f0f0a000a00022aa222222aa2222ccff0000ccff0000aafaaafaaafaaafaa0f0a0f0a0f0a0f0ccfcccfcccfcccfcccffccccccffcccc5050505050505050,0xffccccccffccccccfc00cc00fc00cc00feeefeeefeeefeeef0f0f0f0f000f00000f000f000f0f0f00000a0a00000a0a000000000ffffaa00000000f0f0f0f0f0,0x50f0f0f0f0f0ffffff00555555000000f0f00000a000000000f00000a0f077335500ff33ff00aa88aa00aa88aa0033cc33cc33cc33ccfcf0f0f0fcf0f0f0,0x322232223222322254445444544454443322332233223322fc00fc00fc00fc00ff55ff5500000000ffffaaaaffff0000000000000000ff00ffff5500ffffff00,0x5544554455445544fa00fa00fa00fa00fa00aa00fa00aa00f5f05500f5f05500dcccdcccdcccdcccf0a0f0a0f0a0f0a0baaabaaabaaabaaaccfcfcfcccfcfcfc,0xff00fff00000f0f0000050f0000050f0ff005500ff00ff005500ff0055005500020a020a020a020a0ccc0ccc0ccc0cccffcc0000ffcc00000300330003003300,0xbbbbaaaabbbbaaaa0500550005005500fff0fff0fff0fff0f3f0f3f0f3f0f3f0aa88aa88aa88aa88eecceecceecceeccff00ff00ffaaffaaaaaaaa00aaaaaa00,0x33ff000033ff000022aaaaaa22aaaaaa0fff00000fff0000ccfcccccccfccccccfccffcccfccffcc3300000033000000f0c0f0c0f0c0f0c0f5f0f5f0f5f0f5f0,0x50f00000f0f0ff0000ffff00ff00aaaaaa0000000000aaaaaa00aaaa00000000a0000000a00033330000bb33aa00550055f0550055f000cc000000cc0000,0xff005500ff005500aaaaaa0aaaaaaa0aff00fff000000000000000f0000000f00000f0000000f000ffff0000ffffaa00ff000f00ff00ff0055ff55ff55ff0000,0xecfcecfcecfcecfc0cfc0cfc0cfc0cfc50f050f050f050f0f8f8f8f8f8f8f8f8ffaaffaaff00ff00ffffffff00aa00aaccccccccffccffcc0000aa000000aa00,0xf0f00000f0f00003330330033303300f000ff00f000ff00f0ff0000f0ff0000eefeeefeeefeeefe5454444454544444aaffaaaaaaffaaaafcccfcfcfcccfcfc,0xf0c0f0c0f0c0f0c22222222222222222a2a2a2a2a2a2a2aff330000ff330000303000003030000000f0000000f00000ff0f0000ff0f00005555000055550000,0xaaaaaa00aaaaaaaaf0f0f0f0f0f0a000000000f0a0a0a0f0aa00faf0aa00aa00fffff0f0ffffa00055ff55ffaa00aa00a0f000f0a0f0a0f0ff33ff00ff33ff00,0xeeaaeeaaeeaaeeaaf8f0f8f0f8f0f8f00e0a0e0a0e0a0e0af000f0f0f000f0000000aa0000000000ff00ff00ff000f0000f0a0f000f0a0f0ffffaa00ffffaaaa,0xececececececececa0a0a0a0a0a0a0a00a0a0a0a0a0a0a0abb00bb00bb00bb008800880088008800440044004400440088cc88cc88cc88cc44cc44cc44cc44cc,0xaafafafaaafafafacdccddcccdccddcc3130110031301100d0c0d0c0d0c0d0c0b0a0b0a0b0a0b0a0e0f0e0f0e0f0e0f0c8fa88aac8fa88aacfcccfcccfcccfcc,0xe0e0e0e0e0e0e0e0feaaeeaafeaaeeaafecceeccfecceecc5550550055505500abaabbaaabaabbaa5150110051501100faaafafafaaafafa2233222222332222,0x300030003000300feaafeaafeaafeaafcfc0000fcfc000005000500050005005500000055000000feccfeccfeccfeccfafa0000fafa0000fefeeeeefefeeeee,0xfcccccccfccccccc0f0cffcc0f0cffcccf00ff00cf00ff00afaaafaaafaaafaacc00ff00cc00ff00cf00cf00cf00cf00babababababababaeafaeafaeafaeafa,0xf0f0f000f0f0f000020a0a0a020a0a0a000c000c000c000cc000c000c000c00030f030f030f030f02aaa2aaa2aaa2aaaa888a888a888a8883f003f003f003f00,0xf000f0f000f000ff00fff0ff000f00ffffaf0f00000000ffffffff0000a000ffffffff000050f0ff00fff05500f5f0000055ffffffaa000033000000330000,0xaa0aaa0a0a0a0a0a0000f0f00000f000aa000000aa00aa00f0f050f0f0f0f0f0aa00aa00aa00faf0ddccddccffccffccf0f0f0f00000a0a0ffff50f0fffff0f0,0xffff555500000000ffffffff0000aaaaffff55ffffff0000ffff55ff00000000000000aa0000aaaa000000aaaaaaaaaaaaaaaaaa0000a0a0555555f500000000,0xffff0f0f00000000ffffffff0000f0f000000000ff00fff0aaaa0a0aaaaa0a0a0000ff00000055000000ffff0000ff000000ff550000000000ff00ff00ff0000,0xfaf0faf0faf0faf07700770077007700f8fcf8fcf8fcf8fcaaaaaaaaaaaa0000aa00aaaaaa00aa00ffff00ffffff0000ffffaaaaffffaa00555555ff00000000,0xfeccfefefeccfefefeeefefefeeefefeeefefefeeefefefe1110110011101100fe00ee00fe00ee00f050f050f050f050a0aaa0aaa0aaa0aa0aaa0aaa0aaa0aaa,0xbbbabbaabbbabbaadddcddccdddcddccab00bb00ab00bb00cd00dd00cd00dd003200220032002200c3f0c3f0c3f0c3f0feaafefefeaafefea5f0a5f0a5f0a5f0,0xc8fac8fac8fac8fafac8fac8fac8fac83200320032003200eeffeeeeeeffeeee5444545454445454322232323222323244545454445454542232323222323232,0xddccccccddccccccfaff0000faff0000f5f00000f5f00000ddcc0000ddcc0000fcecfcecfcecfcecfca8fca8fca8fca8dc00dc00dc00dc00fa00fafafa00fafa,0xf3f00000f3f00000bbaa0000bbaa0000faeafaeafaeafaeaba00ba00ba00ba00fc00fcfcfc00fcfcdd00cc00dd00cc00a8fca8fca8fca8fc5400540054005400,0x44554444445544445544444455444444332222223322222244544454445444542232223222322232bb00aa00bb00aa00bbaaaaaabbaaaaaafcff0000fcff0000,0xa0a0f0f0a0a0f0f0ddddccccddddccccaaff0000aaff0000af00af00af00af00dcdcdcdcdcdcdcdcffeeffeeffeeffeeee00ee00ee00ee001010101010101010,0xffaaaaaaffaaaaaacfcfcccccfcfccccafafaaaaafafaaaafff00000fff0000033303330333033305550555055505550c0c0f0f0c0c0f0f0aa00ff00aa00ff00,0xff44ff44ff44ff44f0f0c0c0f0f0c0c044f444f444f444f4774477447744774444544444445444443c3c0c0c3c3c0c0c44f4f4f444f4f4f444f4444444f44444,0x30f0000030f0000fcf00000fcf00000dd550000dd55000033ccff0033ccff00030c030c030c030c2288228822882288020aaaaa020aaaaa2a0a2a0a2a0a2a0a,0xccccffccccccffcc3333330033333300f030f000f030f0000030f0f00030f0f0303030003030300000303030003030304444ff444444ff440033ff000033ff00,0xff00fff0550055f0550055f0ff00fff000ff0000ffffaa0055ff0000ffffaa0055ff55ffffffaa0055550000ffffaa00f3f3f0f0f3f3f0f0ffffccccffffcccc,0xffff00f0ff00f000000000f00000f00030f000f0f0f0f0f0500050f0f000f0f022220000aa22aa00ffffff0055ff5500aa0055ffaa00aa00ff005ff0ff005ff0,0xaaaaaafa000000f0aaffaa0000ff0000aaaa0000aaaaaa00ffff5fff00000000ffff0f0faa000a00f0f0f0f00000a000f00000f0f000f000ffff00f0fffff000,0xffffffffaaaaaa0acc00ff00000000008888aaaa008800aa000000ffaaaaaaaa0000ff00aaaaaaaa000000f0aaaaaafaf0f000f0f0f0a0f0ffff00f0ffffa0f0,0xff0000ff00505050f05050f0f0ffffaa0affff0a0a505050f0f0f0f0f0f0f0f0f0a0a0a000550055005500f500ffff0f0f0000f0f05500f50055005500,0xff55ff55ff550000ffffff55ffff00000000ffff000000aaffffffff0000aa00ff0fff0f00000000aa00ffffaaaaaaaa0000aaaaff00ff00000000ffff00ff00,0x50500000f0f0ff00aa00ff000000000055000000ff000000aa00ff00ff00ff00ff00ff005500ff00ff000000aa0000ffaaff0000000000aaffff00aa00aa,0xffffffff000000f0aa00aaa0aa00aaa05555f5f500000000ffffffffaaaa0a0a0000f0f000005050ffffff00ffffffaaff000000ff00aa0055555500ffffff00,0xf0f0000000f0ffff0f0fff000f000000f00000000000aaaaaaaaaaaa0a0aaaaa0a0aaaaaaaaa00fff0ff00000000ffffffffff000f00ffffff0f00000000,0x550055005500ff000000aaaa000000aaffffaaaaffff00aaffff00aaffffaaaaf0f0f0f00000f000aaaaaaaa0000aa005555ff5500000000ffffffffaaaaaa00,0xffffffff0000ff00aaaa00aaaaaa00aa00000000ffffff00000000000000aaaaffff00aaffff00aa00aaaaaa00aa00aaaaaa00aaaaaaaaaaaa00aa00aa00aaaa,0xffff00ff00000000]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x6666666666666666
def s0_R:List Nat:=[0,1]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 3 4 5 15 s0_PM s0_QM s0_C16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in2 g_bank 9
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [31]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 3:=lowSearch s0_B s0_l_2 (by decide+kernel)

def s1_T:Nat:=0x606060606060606
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[1,2],[0,3,4,5,6,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4]
def s1_QM:List Nat:=[1,8,16,32,64,0x80]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 63 64 65 0xfff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 9
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [63]
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 4:=lowSearch s1_B s1_l_3 (by decide+kernel)

def s2_T:Nat:=0xacacacacacacacac
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[2,3,5,7],[0,1,4,6])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[4,8,32,0x80]
def s2_QM:List Nat:=[1,2,16,64]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 15 16 0x1111 0xffff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 9
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [63]
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nx:=[]) (s2h 0 3 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 3:=lowSearch s2_B s2_l_2 (by decide+kernel)

def s3_T:Nat:=0x68a068a068a068a
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,2,10)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xc0c0c0c0c0c0c0c,3,[0,3],false):=mkSlice (w:=2) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0xf000f000f000f00,3,[0,1],false):=mkSlice (w:=8) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_3:SliceProp true s3_R s3_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s3_B s1_B s1_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xc0c0c0c0c0c0c0c,3,[0,3],false),(0xf000f000f000f00,3,[0,1],false),(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
 · exact s3_s_3
def s3_C:=uC [0x60080080004]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[1,3,7,9,10],[0,2,4,5,6,8,11,12,13,14,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,8,0x80,0x200,0x400]
def s3_QM:List Nat:=[1,4,16,32,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 4 0x7ff 0x800 0x100200400801 0x7fffffffffffff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65539,5) else (65538,5)) else (bif bt v 4 then (13,5) else (11,5))) else (bif bt v 3 then (bif bt v 4 then (9,5) else (7,5)) else (65541,4))) else (bif bt v 2 then (65544,3) else (1,3))) else (bif bt v 1 then (65537,2) else (0,2)))
def s3s:=Packed.states g_in4 g_bank 9
def s3h:=Packed.hints s3_code
def s3_d_2:=s3s 1 [0x2028dbb3e]
theorem s3_l_2:LevelN true s3_T 2 s3_d_2:=levelStep_fast (nx:=[]) (s3h 0 7 [0]) s3_cfg (LevelN_nil true s3_T 1) rfl (by decide+kernel)
def s3_x_2:=toC256 s3_d_2
def s3_d_3:=s3s 11 [0xe2c246b768dea04386848d40e1a5cd62ee092e131bf40519f25bd0baf280a33e3]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=s3_x_2) (s3h 2 7 [46]) s3_cfg s3_l_2 rfl (by decide+kernel)
def s3_x_3:=toC256 s3_d_3
def s3_d_4:=s3s 16 [0x1c54848df92071d3e10fa00c9ee18fa0009ee087247deb4051adcda1c73ed2f251b7]
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nx:=s3_x_3) (s3h 25 7 [0xeee7041b8e075e9ea2c25]) s3_cfg s3_l_3 rfl (by decide+kernel)
def s3_x_4:=toC256 s3_d_4
def s3_d_5:=s3s 9 [0x23077a0018000e58e019028df]
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nx:=s3_x_4) (s3h 55 7 [0x5e51dbf04c99878eef84c484048dfc22bc91034246a1]) s3_cfg s3_l_4 rfl (by decide+kernel)
def s3_x_5:=toC256 s3_d_5
def s3_d_6:=s3s 1 [0x7f]
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nx:=s3_x_5) (s3h 11 7 [0x1148ad]) s3_cfg s3_l_5 rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 7:=lowSearch s3_B s3_l_6 (by decide+kernel)

def s4_T:Nat:=0x1ab81ab81ab81ab8
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s4_B s0_B s0_L (by decide+kernel)
theorem s4_s_1:SliceProp true s4_R s4_T (0x3300330033003300,3,[0,2],false):=mkSlice (w:=8) s4_B s0_B s0_L (by decide+kernel)
theorem s4_s_2:SliceProp true s4_R s4_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s4_B s2_B s2_L (by decide+kernel)
theorem s4_s_3:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s4_B s2_B s2_L (by decide+kernel)
def s4_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0x3300330033003300,3,[0,2],false),(0xff00ff00ff00ff,3,[0,2,1],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s4_s_0
 · exact s4_s_1
 · exact s4_s_2
 · exact s4_s_3
def s4_C:=uC [0x60080080004]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[8,16,32,0x80,0x200,0x800,0x1000]
def s4_QM:List Nat:=[1,2,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 4 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65541,6) else (65540,6)) else (bif bt v 5 then (65539,6) else (65538,6))) else (65544,4)) else (bif bt v 3 then (65537,4) else (2,4))) else (1,2)) else (0,1))
def s4s:=Packed.states g_in4 g_bank 9
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 2 [0x9b8054a6abdab]
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nx:=[]) (s4h 0 7 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl (by decide+kernel)
def s4_x_3:=toC256 s4_d_3
def s4_d_4:=s4s 10 [0x744dce62711f5ed26f4f4d4025af67d350d39ee6bb]
theorem s4_l_4:LevelN true s4_T 4 s4_d_4:=levelStep_fast (nx:=s4_x_3) (s4h 14 7 [0x1f47f4e94]) s4_cfg s4_l_3 rfl (by decide+kernel)
def s4_x_4:=toC256 s4_d_4
def s4_d_5:=s4s 9 [0x30c14148283e60877800e58735f]
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nx:=s4_x_4) (s4h 58 7 [0x1f5ab37959491a181e76c8f2b3591a6863466e3]) s4_cfg s4_l_4 rfl (by decide+kernel)
def s4_x_5:=toC256 s4_d_5
def s4_d_6:=s4s 1 [0x7f]
theorem s4_l_6:LevelN true s4_T 6 s4_d_6:=levelStep_fast (nx:=s4_x_5) (s4h 8 7 [0x39d677]) s4_cfg s4_l_5 rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 7:=lowSearch s4_B s4_l_6 (by decide+kernel)

def s5_T:Nat:=0x9898989898989898
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s5_B s0_B s0_L (by decide+kernel)
def s5_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[3,4,7],[0,1,2,5,6])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[8,16,0x80]
def s5_QM:List Nat:=[1,2,4,32,64]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 31 32 0x421 0x7fff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 9
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [63]
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nx:=[]) (s5h 0 4 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 4:=lowSearch s5_B s5_l_3 (by decide+kernel)

def s6_T:Nat:=0x3e3e3e3e3e3e3e3e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s6_B s0_B s0_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[1,2,3,4,5],[0,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,4,8,16,32]
def s6_QM:List Nat:=[1,64,0x80]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 7 8 0x1249 0x7fff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 9
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [63]
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nx:=[]) (s6h 0 4 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 4:=lowSearch s6_B s6_l_3 (by decide+kernel)

def s7_T:Nat:=0x2e2e2e2e2e2e2e2e
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
def s7_Z:List SliceD:=[]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=fun _ h=>by cases h
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[1,2,3,5],[0,4,6,7])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide+kernel)
def s7_PM:List Nat:=[2,4,8,32]
def s7_QM:List Nat:=[1,16,64,0x80]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 0 15 16 0x1111 0xffff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 9
def s7h:=Packed.hints s7_code
def s7_d_2:=s7s 1 [63]
theorem s7_l_2:LevelN true s7_T 2 s7_d_2:=levelStep_fast (nx:=[]) (s7h 0 3 [0]) s7_cfg (LevelN_nil true s7_T 1) rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 3:=lowSearch s7_B s7_l_2 (by decide+kernel)

def s8_T:Nat:=0x89b889b889b889b8
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x1111111111111111,3,[2,3],false):=mkSlice (w:=0) s8_B s0_B s0_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0xf000f000f000f00,3,[0,1],true):=mkSlice (w:=8) s8_B s0_B s0_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s8_B s5_B s5_L (by decide+kernel)
theorem s8_s_3:SliceProp true s8_R s8_T (0xff00ff00ff00ff00,4,[2,0,1],true):=mkSlice (w:=8) s8_B s6_B s6_L (by decide+kernel)
theorem s8_s_4:SliceProp true s8_R s8_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s8_B s2_B s2_L (by decide+kernel)
theorem s8_s_5:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s8_B s7_B s7_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x1111111111111111,3,[2,3],false),(0xf000f000f000f00,3,[0,1],true),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[2,0,1],true),(0xff00ff00ff00ff,3,[0,2,1],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
 · exact s8_s_3
 · exact s8_s_4
 · exact s8_s_5
def s8_C:=uC [0x28040060080080006]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[3,4,5,7,8,11,15],[0,1,2,6,9,10,12,13,14])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[8,16,32,0x80,0x100,0x800,0x8000]
def s8_QM:List Nat:=[1,2,4,64,0x200,0x400,0x1000,0x2000,0x4000]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 6 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (65541,4)) else (bif bt v 3 then (65539,4) else (65538,4))) else (65537,2)) else (0,1))
def s8s:=Packed.states g_in4 g_bank 9
def s8h:=Packed.hints s8_code
def s8_d_4:=s8s 2 [0x139188f5084b7]
theorem s8_l_4:LevelN true s8_T 4 s8_d_4:=levelStep_fast (nx:=[]) (s8h 0 9 [0]) s8_cfg (LevelN_nil true s8_T 3) rfl (by decide+kernel)
def s8_x_4:=toC256 s8_d_4
def s8_d_5:=s8s 8 [0xef187de0fa41eea0061c1f]
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nx:=s8_x_4) (s8h 11 9 [0x971bac617346]) s8_cfg s8_l_4 rfl (by decide+kernel)
def s8_x_5:=toC256 s8_d_5
def s8_d_6:=s8s 1 [0x7f]
theorem s8_l_6:LevelN true s8_T 6 s8_d_6:=levelStep_fast (nx:=s8_x_5) (s8h 12 9 [0xf88fd9]) s8_cfg s8_l_5 rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 7:=lowSearch s8_B s8_l_6 (by decide+kernel)

def s9_T:Nat:=0xbb80bb80bb80bb8
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s9_B s2_B s2_L (by decide+kernel)
theorem s9_s_2:SliceProp true s9_R s9_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s9_B s2_B s2_L (by decide+kernel)
def s9_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
 · exact s9_s_2
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[3,4,5,7,8,9,11],[0,1,2,6,10,12,13,14,15])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[8,16,32,0x80,0x100,0x200,0x800]
def s9_QM:List Nat:=[1,2,4,64,0x400,0x1000,0x2000,0x4000,0x8000]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 3 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (0,1))
def s9s:=Packed.states g_in4 g_bank 9
def s9h:=Packed.hints s9_code
def s9_d_4:=s9s 1 [0x4edf]
theorem s9_l_4:LevelN true s9_T 4 s9_d_4:=levelStep_fast (nx:=[]) (s9h 1 6 [0]) s9_cfg (LevelN_nil true s9_T 3) rfl (by decide+kernel)
def s9_x_4:=toC256 s9_d_4
def s9_d_5:=s9s 1 [0x7f]
theorem s9_l_5:LevelN true s9_T 5 s9_d_5:=levelStep_fast (nx:=s9_x_4) (s9h 3 6 [0xba]) s9_cfg s9_l_4 rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 6:=lowSearch s9_B s9_l_5 (by decide+kernel)

def s10_T:Nat:=0x8bfa8bfa8bfa8bfa
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x1111111111111111,3,[2,3],false):=mkSlice (w:=0) s10_B s0_B s0_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xff00ff00ff00ff00,3,[2,1,0],true):=mkSlice (w:=8) s10_B s7_B s7_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x1111111111111111,3,[2,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[1,3,4,5,6,7,8,9,11,15],[0,2,10,12,13,14])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def s10_QM:List Nat:=[1,4,0x400,0x1000,0x2000,0x4000]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 2 63 64 0x41041041041041 0xfffffffffffffff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65541,2)) else (bif bt v 1 then (65537,2) else (0,2)))
def s10s:=Packed.states g_in4 g_bank 9
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 2 [0x2896c0639]
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nx:=[]) (s10h 0 5 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl (by decide+kernel)
def s10_x_3:=toC256 s10_d_3
def s10_d_4:=s10s 3 [0x30c143e31b]
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nx:=s10_x_3) (s10h 3 5 [19]) s10_cfg s10_l_3 rfl (by decide+kernel)
def s10_x_4:=toC256 s10_d_4
def s10_d_5:=s10s 1 [0x7f]
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nx:=s10_x_4) (s10h 3 5 [35]) s10_cfg s10_l_4 rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 6:=lowSearch s10_B s10_l_5 (by decide+kernel)

def s11_T:Nat:=0xead8ead8ead8ead8
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0x3030303030303030,3,[0,3],true):=mkSlice (w:=4) s11_B s0_B s0_L (by decide+kernel)
theorem s11_s_1:SliceProp true s11_R s11_T (0xff00ff00ff00ff,3,[1,2,0],false):=mkSlice (w:=0) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_2:SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f0,4,[0,3,1],true):=mkSlice (w:=4) s11_B s1_B s1_L (by decide+kernel)
theorem s11_s_3:SliceProp true s11_R s11_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s11_B s5_B s5_L (by decide+kernel)
def s11_Z:List SliceD:=[(0x3030303030303030,3,[0,3],true),(0xff00ff00ff00ff,3,[1,2,0],false),(0xf0f0f0f0f0f0f0f0,4,[0,3,1],true),(0x3333333333333333,4,[0,3,2],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s11_s_0
 · exact s11_s_1
 · exact s11_s_2
 · exact s11_s_3
def s11_C:=uC [0x60080080004]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[8,16,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s11_QM:List Nat:=[1,2,4,32,0x100,0x400,0x1000]
def s11_C16:=toC16 s11_t.cuts
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 4 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65537,2)) else (0,1))
def s11s:=Packed.states g_in4 g_bank 9
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 2 [0x13a9742db]
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nx:=[]) (s11h 0 7 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl (by decide+kernel)
def s11_x_3:=toC256 s11_d_3
def s11_d_4:=s11s 3 [0x1823d1f3457]
theorem s11_l_4:LevelN true s11_T 4 s11_d_4:=levelStep_fast (nx:=s11_x_3) (s11h 1 7 [3]) s11_cfg s11_l_3 rfl (by decide+kernel)
def s11_x_4:=toC256 s11_d_4
def s11_d_5:=s11s 1 [0x7f]
theorem s11_l_5:LevelN true s11_T 5 s11_d_5:=levelStep_fast (nx:=s11_x_4) (s11h 4 7 [25]) s11_cfg s11_l_4 rfl (by decide+kernel)
theorem s11_L:LowN true s11_R s11_T 6:=lowSearch s11_B s11_l_5 (by decide+kernel)

def s12_T:Nat:=0xaac8aac8aac8aac8
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide+kernel)
def s12_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000,0x8000]
def s12_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x4000]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in4 g_bank 9
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [0x7f]
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nx:=[]) (s12h 0 3 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 4:=lowSearch s12_B s12_l_3 (by decide+kernel)

def s13_T:Nat:=0x89b8f9a889b8f9a8
def s13_R:List Nat:=[0,1,2,3,4]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,4,20)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xf0000000f000000,3,[0,1],true):=mkSlice (w:=24) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0x1010101010101010,3,[3,4],false):=mkSlice (w:=4) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0x1111000011110000,3,[2,3],false):=mkSlice (w:=16) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0xf0000000f00,3,[0,1],true):=mkSlice (w:=8) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_4:SliceProp true s13_R s13_T (0xff00ff00ff00ff00,6,[4,2,0,1],true):=mkSlice (w:=8) s13_B s9_B s9_L (by decide+kernel)
theorem s13_s_5:SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s13_B s10_B s10_L (by decide+kernel)
theorem s13_s_6:SliceProp true s13_R s13_T (0xff000000ff0000,3,[0,2,1],false):=mkSlice (w:=16) s13_B s2_B s2_L (by decide+kernel)
theorem s13_s_7:SliceProp true s13_R s13_T (0xffff0000ffff,6,[0,2,3,1],false):=mkSlice (w:=0) s13_B s11_B s11_L (by decide+kernel)
theorem s13_s_8:SliceProp true s13_R s13_T (0xff000000ff00,4,[0,1,2],true):=mkSlice (w:=8) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_9:SliceProp true s13_R s13_T (0xff00ff00ff00ff,4,[0,2,4,1],false):=mkSlice (w:=0) s13_B s12_B s12_L (by decide+kernel)
theorem s13_s_10:SliceProp true s13_R s13_T (0x5500550055005500,3,[4,1,2],true):=mkSlice (w:=8) s13_B s2_B s2_L (by decide+kernel)
theorem s13_s_11:SliceProp true s13_R s13_T (0x5555555555555555,7,[3,2,1,4],false):=mkSlice (w:=0) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_12:SliceProp true s13_R s13_T (0x3333333333333333,7,[2,0,3,4],false):=mkSlice (w:=0) s13_B s4_B s4_L (by decide+kernel)
theorem s13_s_13:SliceProp true s13_R s13_T (0x3300330033003300,3,[4,0,2],true):=mkSlice (w:=8) s13_B s2_B s2_L (by decide+kernel)
theorem s13_s_14:SliceProp true s13_R s13_T (0xf0f00000f0f00000,3,[3,1,0],true):=mkSlice (w:=20) s13_B s7_B s7_L (by decide+kernel)
theorem s13_s_15:SliceProp true s13_R s13_T (0xf0f00000f0f,4,[0,1,3],false):=mkSlice (w:=0) s13_B s5_B s5_L (by decide+kernel)
theorem s13_s_16:SliceProp true s13_R s13_T (0xffff0000ffff0000,7,[0,1,2,3],false):=mkSlice (w:=16) s13_B s8_B s8_L (by decide+kernel)
theorem s13_s_17:SliceProp true s13_R s13_T (0x333300003333,3,[2,3,0],false):=mkSlice (w:=0) s13_B s2_B s2_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xf0000000f000000,3,[0,1],true),(0x1010101010101010,3,[3,4],false),(0x1111000011110000,3,[2,3],false),(0xf0000000f00,3,[0,1],true),(0xff00ff00ff00ff00,6,[4,2,0,1],true),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff000000ff0000,3,[0,2,1],false),(0xffff0000ffff,6,[0,2,3,1],false),(0xff000000ff00,4,[0,1,2],true),(0xff00ff00ff00ff,4,[0,2,4,1],false),(0x5500550055005500,3,[4,1,2],true),(0x5555555555555555,7,[3,2,1,4],false),(0x3333333333333333,7,[2,0,3,4],false),(0x3300330033003300,3,[4,0,2],true),(0xf0f00000f0f00000,3,[3,1,0],true),(0xf0f00000f0f,4,[0,1,3],false),(0xffff0000ffff0000,7,[0,1,2,3],false),(0x333300003333,3,[2,3,0],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
 · exact s13_s_3
 · exact s13_s_4
 · exact s13_s_5
 · exact s13_s_6
 · exact s13_s_7
 · exact s13_s_8
 · exact s13_s_9
 · exact s13_s_10
 · exact s13_s_11
 · exact s13_s_12
 · exact s13_s_13
 · exact s13_s_14
 · exact s13_s_15
 · exact s13_s_16
 · exact s13_s_17
def s13_C:=uC [0x62c860080c220b18720a122200830608838898c020c188218202440620828c090710722030642c62c8288884020b1022183044306248208290c10121620a4406188581108321630e44040c838c010b18322030043041c8601001830842c0588110b01e0380688010c0802160280480800e018028040060080080032,0x44461d080488c5a0c113205180618516022308c2ca2424c60d858098c420c18522002630882c04c62d060088c220b09318041612630682c244601060888c020c0e]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[3,5,7,8,11,12,13,14,15,19,20,21,23,24,27,31],[0,1,2,4,6,9,10,16,17,18,22,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[8,32,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x8000000,0x80000000]
def s13_QM:List Nat:=[1,2,4,16,64,0x200,0x400,0x10000,0x20000,0x40000,0x400000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s13_C16:=toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 64 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (109,11) else (108,11)) else (150,10)) else (bif bt v 9 then (148,10) else (146,10))) else (bif bt v 8 then (bif bt v 9 then (138,10) else (118,10)) else (bif bt v 9 then (117,10) else (115,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (114,10) else (113,10)) else (bif bt v 9 then (111,10) else (88,10))) else (bif bt v 8 then (bif bt v 9 then (83,10) else (75,10)) else (bif bt v 9 then (70,10) else (69,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (49,10) else (48,10)) else (bif bt v 9 then (40,10) else (35,10))) else (bif bt v 8 then (112,9) else (87,9))) else (bif bt v 7 then (bif bt v 8 then (77,9) else (76,9)) else (bif bt v 8 then (74,9) else (72,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (71,9) else (68,9)) else (bif bt v 8 then (44,9) else (42,9))) else (bif bt v 7 then (bif bt v 8 then (41,9) else (39,9)) else (bif bt v 8 then (37,9) else (36,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (33,9) else (30,9)) else (43,8)) else (bif bt v 7 then (31,8) else (29,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (28,8) else (26,8)) else (bif bt v 7 then (25,8) else (24,8))) else (bif bt v 6 then (bif bt v 7 then (21,8) else (20,8)) else (bif bt v 7 then (19,8) else (18,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (15,8) else (14,8)) else (23,7)) else (bif bt v 6 then (22,7) else (16,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (13,7) else (9,7)) else (bif bt v 6 then (6,7) else (5,7))) else (bif bt v 5 then (bif bt v 6 then (4,7) else (3,7)) else (65543,6))) else (bif bt v 4 then (bif bt v 5 then (65540,6) else (65538,6)) else (bif bt v 5 then (65536,6) else (17,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (11,6) else (10,6)) else (bif bt v 5 then (8,6) else (7,6))) else (bif bt v 4 then (65544,5) else (65541,5))) else (bif bt v 3 then (bif bt v 4 then (65539,5) else (12,5)) else (65542,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65537,4) else (2,4)) else (1,3)) else (0,2)))
def s13s:=Packed.states g_in5 g_bank 9
def s13h:=Packed.hints s13_code
def s13_d_4:=s13s 6 [0x1852b16e9d441e29b2c0a5472189bc07c4a5172fa7e3]
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nx:=[]) (s13h 0 67 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl (by decide+kernel)
def s13_x_4:=toC256 s13_d_4
abbrev s13L5:=LevelN true s13_T 5
theorem s13g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 4 64 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s13_PM s13_QM s13_C16 s13_x_4 Wp hs=true):s13L5 Wp:=levelStep_fast (nx:=s13_x_4) hs s13_cfg s13_l_4 rfl h
def s13d5_0:=s13s 32 [0x264df8ca2943b2d99369cc8656286385826a6a0a3630c4db395063ae6b9174762915187c3cfe3fe088a6e8997bc183ae7cd4d35de05bba6030c53ee67d13d8ff12229dcf293b8a47d0f3d9d686a3d755975c6d8aacc7712e607f9]
set_option maxHeartbeats 0 in
theorem s13l5_0:s13L5 s13d5_0:=s13g5 (s13h 8 67 [0x12ecc624c]) (by decide+kernel)
def s13d5_1:=s13s 32 [0x78d6ef09ed43be9bb067d26f026ec0a222579da198f774853b69f7743b61fc8a018f8b53d50a67a324bc530187e1a4ea9460617d64ea28143f2570c444db2d28bf863e9e810dd45056ac0325d14db9c9d9475c82ec52e187db]
set_option maxHeartbeats 0 in
theorem s13l5_1:s13L5 s13d5_1:=s13g5 (s13h 16 68 [0x2677b026333bc4bdec48]) (by decide+kernel)
def s13d5_2:=s13s 32 [0xa351ed148616a228b47ac520a5a881544a0edf889c8da7ded0f58fe421e9dd04351e8a7a58f951278c2959b74d287479c853ca87cc9a8a78c29576f387943f914061f574286e29bbf13d28ed6fda0c061f5b41bf]
set_option maxHeartbeats 0 in
theorem s13l5_2:s13L5 s13d5_2:=s13g5 (s13h 12 69 [0x3e1ff7f47fd9107f5]) (by decide+kernel)
def s13d5_3:=s13s 5 [0x52e2951498a447e2a8f5f]
set_option maxHeartbeats 0 in
theorem s13l5_3:s13L5 s13d5_3:=s13g5 (s13h 0 67 [0]) (by decide+kernel)
def s13_d_5:=((s13d5_0++s13d5_1)++(s13d5_2++s13d5_3))
theorem s13_l_5:s13L5 s13_d_5:=(LA (LA s13l5_0 s13l5_1) (LA s13l5_2 s13l5_3))
def s13_x_5:=toC256 s13_d_5
abbrev s13L6:=LevelN true s13_T 6
theorem s13g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 5 64 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s13_PM s13_QM s13_C16 s13_x_5 Wp hs=true):s13L6 Wp:=levelStep_fast (nx:=s13_x_5) hs s13_cfg s13_l_5 rfl h
def s13d6_0:=s13s 32 [0x6dc180c3ef69d1fbc4752f708897e30c55dd363f476926e4ee24a643017f51855e263e2291fc5511f10c38ff11aabb68eb289f8247be297f790a2bdd55fae5db04f572f7898563e7a29ef57]
set_option maxHeartbeats 0 in
theorem s13l6_0:s13L6 s13d6_0:=s13g6 (s13h 179 67 [0x942871c6549a673b396465504c67681084e44fc9d913db335b7b03a4f56f0e3b3030e1062398562786479e884824f610918323c42bf4f60710bed8260704d504c7690c11fa0303f1de6c05f206dec3a4931279391df65907b4bbeca0e9002f64]) (by decide+kernel)
def s13d6_1:=s13s 32 [0x6356a03376fb92e31d3f148aa5ea71ffa9097824149f2885a2f04af4298f45462bea51fa1237fa04cba2a5bfa5050f938c57a831d6efda2e2a315081a67fe1816ed3ea8ea7fc13f4f5f34fa3a315f4fbf]
set_option maxHeartbeats 0 in
theorem s13l6_1:s13L6 s13d6_1:=s13g6 (s13h 95 84 [0x1df64f69eaa4bf19213c701453f4c028a6767d318d3f4c4af34c4877ccadf3a27aed8399516d2151c12de7037a241391966206c8b3125098]) (by decide+kernel)
def s13d6_2:=s13s 32 [0x28b39ae31af5fc327e6bbf29bd5a8fa2505afaad1f504a2a750198a098e9bbfb45d7f40bd14af86bcd79af593f60193d44bf048f7c52fef23ef28954a3b2bf188a0bb44d78260a67ca2e0c7ef]
set_option maxHeartbeats 0 in
theorem s13l6_2:s13L6 s13d6_2:=s13g6 (s13h 179 93 [0x54fb05ece03897bc80504c4d918598d91243d97e2539131022fa412125f04cec8900fc00a7b0e2477c235874cbb20528ed219640c42f07e1b0f40c3817b3da14e49ec4250a73204285f77c32641ed224e6a8c05fa8d98451d8250fc32f7b49]) (by decide+kernel)
def s13d6_3:=s13s 32 [0x14518f7521afa051ad90bf4fd3d04c7cf14318ebf35ec1ad14318f8253c14c7a86978265ca5269cad43862250d7bf69f4252f04abbf3a828bb8626d7b598ac42af0c9f9ae315ebfbf]
set_option maxHeartbeats 0 in
theorem s13l6_3:s13L6 s13d6_3:=s13g6 (s13h 144 89 [0x1a6364ec8bf8032c62006e8d7f4890019233dd842cc4498ef2a7f01d23e0efc36923fb02620e3beff3121e5c018e301a2354fd33dffecedbf0415f67feb318f72248900c51f0848afed803747ec0618ce4034c7ec01823ffeffc05e8f893197a83d8ced21024e44a24c]) (by decide+kernel)
def s13d6_4:=s13s 32 [0x898ae456e3f2756ec19fd4605bb4fea129f945f50d9450287cddc22226d2b51f93a869a6043bd18b2be70663c0c9eb1b232299f9c1913d08c8fd8947c13055e63cd52bca06047cf]
set_option maxHeartbeats 0 in
theorem s13l6_4:s13L6 s13d6_4:=s13g6 (s13h 195 119 [0x54c4ef82d8265be0dff1e9b76bda5c2540982f5f445b7a23c386f4482403d7e5b916462c398444909cece44472332108133ddbf5ded1ee194ecf7115f8836c49c08d315f7b9b08f0c098cfe0803e107184598a56e0d3f1f703f7f526c038f090db10b225913c08403fae0d35a65b101d7bcc]) (by decide+kernel)
def s13d6_5:=s13s 32 [0xfcffa6f60a57e4f9418b3a7256a6f2176ff5132fc52be32f35ffab2112fc123df14bfbc8fbca257a8eba7e098299f2831af5149815a95d8fde504bc120a4f9447d2fa1496e89bd]
set_option maxHeartbeats 0 in
theorem s13l6_5:s13L6 s13d6_5:=s13g6 (s13h 122 83 [0xcc02263c898531b312120044c6a98914c42cfd20909cfc77800c7181fd893dc89c8ed219640c01a23022237786c3d030021e3041c0e04346240e240216364094cff23b3bf778042461d27d12849c29fa62f7c]) (by decide+kernel)
def s13d6_6:=s13s 32 [0x1a43d0eba082887a24504b147ec595f51855b1ff0631e0c4858d8c914cfd457fc1889083247ec4a3e0982af31e6ca5e098298f9051ab7851df412c31890087e53f34f008c7f]
set_option maxHeartbeats 0 in
theorem s13l6_6:s13L6 s13d6_6:=s13g6 (s13h 158 133 [0x21bd0f9ef81ff7c0fa7fd5e04bc66fe04bc685fdff57b2109132c8dfe0474613fe6012b191f3fabfc0938d1fe048c618766200c0908c41c782023e30c4047460793dc89036cc046c697a1c349d6c598812046460810117187a4c47b407e4ce711bfa50c0984537f0e0493b2250a62439ed07]) (by decide+kernel)
def s13d6_7:=s13s 32 [0xf4a1da2913aa218546c8d8a57ca886c28a564ef89f3b430a1cf88da39f0a54fc120a3553f64830e6aa7e09051b29fb1c1873653f04520527da4350eb9082886a7e08a80a5f]
set_option maxHeartbeats 0 in
theorem s13l6_7:s13L6 s13d6_7:=s13g6 (s13h 164 150 [0x34a47f813130a8fe14a2388805cc0f847347a0c334bc832ea110792ff00a8ba2061c0d2511cd45031df03ca271c09818a647824f06e3d0c94196ddf2c828318dbbf4542b4818ef883c22c98cbd420fec39a632f507b0f6838a621bd15e7bfdeaf3bdeafe94c]) (by decide+kernel)
def s13d6_8:=s13s 9 [0x3021e316787842221df1668b2c7e298d5f]
set_option maxHeartbeats 0 in
theorem s13l6_8:s13L6 s13d6_8:=s13g6 (s13h 74 163 [0x2daa13b3fa0463b3e231c91ec49893b04efa482c2c8ad83db3be16d48aa23c9f59c53f1208c727f2259120c8247f8]) (by decide+kernel)
def s13_d_6:=(((s13d6_0++s13d6_1)++(s13d6_2++s13d6_3))++((s13d6_4++s13d6_5)++(s13d6_6++(s13d6_7++s13d6_8))))
theorem s13_l_6:s13L6 s13_d_6:=(LA (LA (LA s13l6_0 s13l6_1) (LA s13l6_2 s13l6_3)) (LA (LA s13l6_4 s13l6_5) (LA s13l6_6 (LA s13l6_7 s13l6_8))))
def s13_x_6:=toC256 s13_d_6
abbrev s13L7:=LevelN true s13_T 7
theorem s13g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 6 64 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s13_PM s13_QM s13_C16 s13_x_6 Wp hs=true):s13L7 Wp:=levelStep_fast (nx:=s13_x_6) hs s13_cfg s13_l_6 rfl h
def s13d7_0:=s13s 32 [0xc37fa509f824149f18bfa48a0d15bdb20c716b838445c17ef98fa3a0390623ce08628ff8524ddc2225f8247be292f214c48d564b57125a62d10f7bf]
set_option maxHeartbeats 0 in
theorem s13l7_0:s13L7 s13d7_0:=s13g7 (s13h 424 67 [0x233948e8562fc0772890a8307070a673544307091bcecc4f4c2576fa3b58bf2370ed6631dad3d0c8487a095bd67c5910aa9ec9f1169110ecc470bc13d644fd0d911c18cdeab23e0cc9ec099c1c0bc1906d3d85fea18a9cca8c96be6a9c2fe49b92e93b37ea0ed6c9e37e971083685e8c4e37ce03690252e91b8bf23089704ce0,0x6caabe46f8906b217a094b8307070705793106d7d931645706157e0995128eaa3382cce1b32d82d2a369364eb7f22e35e0c1c30819596546d5be68b6445a8cbe8e9ae0c5a498ada48524aaf4a9a985b467cc4341cc4b23026720da0f63bd46a39]) (by decide+kernel)
def s13d7_1:=s13s 32 [0xfbd1231ebf048f7c52186bfbc8fbca20e5fbef18bf78afa48a12db20cfba346ba3f28a0a18e41ab234b8327e895e08bd0a4fa2a3ff4515e85bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s13l7_1:s13L7 s13d7_1:=s13g7 (s13h 699 121 [0xe242ec8050585f6299d939da774339ef87739267b2570e6042b621289c9d988ec89322091baa9cce15164ed67bcdc977690ad8f674ba4471cd56e2a836bde6185ed9babef37c8256a2b5ea18d62be0e1837c23bde2375ef27b9318e446513147f1df25a054289ca6be672ff65170ce0656ff867cca86f0332598c321bd484a5c,0x68c0544d7c0ff8ce0ad5a0c338812c8412262c9ee857ec8c8eae4406c2a26075d7c6e26e8d1dfb95672a4de14bf0261a86d62d137076903307fa4a970f7ab701ac8661810bd048dca92620decca8ee7246b1c938dd4b6370ae8562fc7be135fd94f0a410f7c8c306d5312773d14c77ef2810ee0812944181b8e4205c33eb919,0x4132851a3ba40b2216440845b1025f8a04c635f8345324a61498a3421d14822989067ddbf1942c8d777a2e9727b8ee504c89b1c8b816be4ad44fb51763187221df27b831011bb26b8bd6e13c7b13f722698dc3b8cea995ca64c316c42b8fdfedc7db1ee33f1a33cae4f70db61012e211155399d9d88e0b231043387514b21762,0x3877e6b688508b52d7ba061dc4cc]) (by decide+kernel)
def s13d7_2:=s13s 32 [0x9ca15a432b234c0627e089e0a4fa863f78515e8f8fdeb824149f30d0a525bc0a0ad101838444a17efd8fa123f049728775039764d80c450c8a5c22df16e8fc3386f]
set_option maxHeartbeats 0 in
theorem s13l7_2:s13L7 s13d7_2:=s13g7 (s13h 479 211 [0x2996c473f3188a92a3793adf0e122a8b381588e7f0c2c8840b86da18a98b7db39ed6e842f1f4741596e440b9d5b49809a053614d7325e2f11fc48b79eb31643675a0b9d302f1602df857e573108e7db60294b17e7e50848e6e5a2218178d26332a62591859184243a20b52c409d617084877f70b6944d78214c77ed1ef534d7a,0x40e299c08124c418ee752e542a218ed60bc8fe5dda42b63789ba4388e38dd75f1537c646d97bc843083b2e0ff230b0df8fe5cdf5456bd431ac56d0408a2c60df1af83c7e265f24bc8a0d0725b81941a8e4e76c21d939c0cbc150de1843656630c86f52123725e0c844ad41bd16e61bd13106fcc663d939c198e4e74ae5410c1c,0x5f16079de86c96470ec8c22d88401]) (by decide+kernel)
def s13d7_3:=s13s 32 [0x2091f82415793e501aa0d93fba47ee71728fc120a289f6a41446a814481c5c613f0448c7afc123df14861afef23ef2886d90c5151afc431ff7f]
set_option maxHeartbeats 0 in
theorem s13l7_3:s13L7 s13d7_3:=s13g7 (s13h 584 257 [0x9f3427c538e607f06ac96e2b222e17adc2780e27e704d31b80f39cd32b94c9862d8c95a8f9413421d83673871a5721b0d5dcead857cab3b1195a0a0c73a417c5a4a89b10350514e7591b815ab418e71024a8884274c483cf72650ec3a3340782049b1061037661be5cc1ccae4374b10a588b800a0828a1c53381339da0f473e4,0x382170ce3a84ac2daa6b97c815fce0b30d8e4e7165138d62c18aaf0649aa49890191362e85aa6897cec630eb177fc63df6704c2e271a0591845d7846711ef83084877221213a04eb0b8417c4b62d0c210656440845b102528acc4d6fc1a29985f28297a2f8a28cbcc5667dda515a2c5b87e9480d40fc96f787189445e4ec95a8,0x4988c4360ab7201410a90768e609414a738cf92a213320433264085d5ad8268707378be1082cde2ca8c91f134d60deac8c83bd9b45f267a469265a0c93087523731b231e8682631e868784b400b9c418a07c44212e812d072e63655412c8958f]) (by decide+kernel)
def s13d7_4:=s13s 19 [0x9d069860c600778bbc3162ed1759fb9510ab49c9f0527ea09c3e1fb123ee8bf]
set_option maxHeartbeats 0 in
theorem s13l7_4:s13L7 s13d7_4:=s13g7 (s13h 339 199 [0xfc71e7310c04e6374033a30c13e8c13d8f22604f2318268b604663409dc609d467310f5809cc6ee6304897af901148edb01185e7e4c17682251801931873dd2dc1128c3409c471e810d6e0992779e006546c026f1c79d443c8cc064c61a04da304d63cd8749a2c01138d582691826719d443d62e304897ae16a0442342390ee4,0x9b21b037a36743442190dad95a402911fb2fddb3a304317af43b900dd8c5c0d28ef0a08a2cbe47965a00a3c600a34791d0516300346310e82891886102391801a118c8989dadcd7011b8c1408c13c8d01185f11260b046230033a30050e310235182851820238be42491608c46180a0c71f9100a046ea5cf2dcd300cf8d5809,0x1d2d037e310297181a91802951a08d2f709205807a43a1a210c80faddab7444996080d38cd06ba202931870bf7681dd9]) (by decide+kernel)
def s13_d_7:=((s13d7_0++s13d7_1)++(s13d7_2++(s13d7_3++s13d7_4)))
theorem s13_l_7:s13L7 s13_d_7:=(LA (LA s13l7_0 s13l7_1) (LA s13l7_2 (LA s13l7_3 s13l7_4)))
def s13_x_7:=toC256 s13_d_7
def s13_d_8:=s13s 21 [0x1c04418f3f041df140c31782760a01c06078290501910187a0688e0313f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s13_l_8:LevelN true s13_T 8 s13_d_8:=levelStep_fast (nx:=s13_x_7) (s13h 717 67 [0x57e5c93b1ce86f1cdc76468e1179e3fa815c2bac1b7222dba9cef417e360afc1bc5a47e744eb8ad4ad5755dceaaa9b86a39ddde57eadbc48783fd537344e3bcaaade6eb68e1736437f964355eb6c38d7c7262d5759138ef643795ab83bf88e5a72a1e139ce86f23930d5b88fd996ab9c71cbaadcb22736e95037ab92de411d5c,0x5506b0b2271d2d46a0e2f94e8ab57f8b06d3fd73d638b83b178344445b6c55419f50f382756c4a463a7538ec7d05ef89b8fc1bc5a2715f9d475556a54663e21e3015fe289b2473f974707bbd1fab6f1ffc687fab2e21d308aab5b5cc363db470a7f3727618c247c9537f1c0b916c71703e29b0c31d68378ef643795c72d077f2,0x691f857eb4b284c4f0af11a0b5180294d1ca26c1b40ac2f3f2fe4f656263564e705688ffb0372943884d2368ef16e9fd704cdc1a0ea70342257685bf3a9c240895db939d2dd3fd741ac319142f1b55b0902af5f3a274291f857eb42a86430544d2d174a209a257684c971f67ba27e23f0afc689ce741ad15ae23b0adb370ae68,0x1383246e4284b8a23a9521341597e142590c5ebdde2d23f0afc6e461b8b598108a11d90a22e08a64e138678e8143a7022f8509640965a1630204022104f157accaef0]) s13_cfg s13_l_7 rfl (by decide+kernel)
def s13_x_8:=toC256 s13_d_8
def s13_d_9:=s13s 1 [0xff]
theorem s13_l_9:LevelN true s13_T 9 s13_d_9:=levelStep_fast (nx:=s13_x_8) (s13h 18 67 [0x3ab5ad6a56ab93d6a47e57]) s13_cfg s13_l_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L:LowN true s13_R s13_T 10:=lowSearch s13_B s13_l_9 (by decide+kernel)

def s14_T:Nat:=0xbebebebebebebebe
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s14_B s0_B s0_L (by decide+kernel)
def s14_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[1,2,3,4,5,7],[0,6])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,4,8,16,32,0x80]
def s14_QM:List Nat:=[1,64]
def s14_C16:=toC16 s14_t.cuts
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 3 4 0x555 0xfff s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in3 g_bank 9
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [63]
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nx:=[]) (s14h 0 4 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl (by decide+kernel)
theorem s14_L:LowN true s14_R s14_T 4:=lowSearch s14_B s14_l_3 (by decide+kernel)

def s15_T:Nat:=0x8ffa8ffa8ffa8ffa
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0x1111111111111111,3,[2,3],false):=mkSlice (w:=0) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s15_B s14_B s14_L (by decide+kernel)
def s15_Z:List SliceD:=[(0x1111111111111111,3,[2,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s15_s_0
 · exact s15_s_1
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x8000]
def s15_QM:List Nat:=[1,4,0x1000,0x2000,0x4000]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 2 31 32 0x4210842108421 0x7fffffffffffff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65541,4) else (65539,4)) else (65544,3)) else (65537,2)) else (0,1))
def s15s:=Packed.states g_in4 g_bank 9
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 3 [0x4120d91d4eca27]
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nx:=[]) (s15h 0 5 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl (by decide+kernel)
def s15_x_3:=toC256 s15_d_3
def s15_d_4:=s15s 4 [0x618bc13b051f]
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nx:=s15_x_3) (s15h 10 5 [0x110f2]) s15_cfg s15_l_3 rfl (by decide+kernel)
def s15_x_4:=toC256 s15_d_4
def s15_d_5:=s15s 1 [0x7f]
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nx:=s15_x_4) (s15h 4 5 [0x36e]) s15_cfg s15_l_4 rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 6:=lowSearch s15_B s15_l_5 (by decide+kernel)

def s16_T:Nat:=0x8bf88bf88bf88bf8
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s16_B s0_B s0_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s16_B s2_B s2_L (by decide+kernel)
theorem s16_s_2:SliceProp true s16_R s16_T (0xff00ff00ff00ff00,3,[2,1,0],true):=mkSlice (w:=8) s16_B s7_B s7_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0xff00ff00ff00ff00,3,[2,1,0],true)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
 · exact s16_s_2
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def s16_QM:List Nat:=[1,2,4,0x400,0x1000,0x2000,0x4000]
def s16_C16:=toC16 s16_t.cuts
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 3 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s16_PM s16_QM s16_C16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (0,1))
def s16s:=Packed.states g_in4 g_bank 9
def s16h:=Packed.hints s16_code
def s16_d_4:=s16s 1 [0x30df]
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nx:=[]) (s16h 1 6 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl (by decide+kernel)
def s16_x_4:=toC256 s16_d_4
def s16_d_5:=s16s 1 [0x7f]
theorem s16_l_5:LevelN true s16_T 5 s16_d_5:=levelStep_fast (nx:=s16_x_4) (s16h 3 6 [0xa6]) s16_cfg s16_l_4 rfl (by decide+kernel)
theorem s16_L:LowN true s16_R s16_T 6:=lowSearch s16_B s16_l_5 (by decide+kernel)

def s17_T:Nat:=0x8b808b808b808b8
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s17_B s7_B s7_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s17_B s2_B s2_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[8,16,32,0x80,0x800]
def s17_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s17_C16:=toC16 s17_t.cuts
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s17s:=Packed.states g_in4 g_bank 9
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 2 [0x2f0f28dd]
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nx:=[]) (s17h 0 5 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl (by decide+kernel)
def s17_x_3:=toC256 s17_d_3
def s17_d_4:=s17s 1 [0x7f]
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nx:=s17_x_3) (s17h 3 5 [22]) s17_cfg s17_l_3 rfl (by decide+kernel)
theorem s17_L:LowN true s17_R s17_T 5:=lowSearch s17_B s17_l_4 (by decide+kernel)

def s18_T:Nat:=0xeee2eee2eee2eee2
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s18_B s2_B s2_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s18_QM:List Nat:=[1,4,8,16,0x100,0x1000]
def s18_C16:=toC16 s18_t.cuts
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 63 64 0x41041041041041 0xfffffffffffffff s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 9
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [0x7f]
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nx:=[]) (s18h 0 4 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl (by decide+kernel)
theorem s18_L:LowN true s18_R s18_T 4:=lowSearch s18_B s18_l_3 (by decide+kernel)

def s19_T:Nat:=0x8bf8fbc88bf8fbc8
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,4,20)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0x2222000022220000,3,[2,3],false):=mkSlice (w:=17) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xff00ff00ff00ff00,5,[4,2,1,0],true):=mkSlice (w:=8) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0xf0f00000f0f0000,3,[0,3,1],false):=mkSlice (w:=16) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_4:SliceProp true s19_R s19_T (0xf0f00000f0f,3,[0,3,1],false):=mkSlice (w:=0) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_5:SliceProp true s19_R s19_T (0x1010101010101010,3,[3,4],false):=mkSlice (w:=4) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_6:SliceProp true s19_R s19_T (0xffff0000ffff,4,[3,1,0,2],false):=mkSlice (w:=0) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_7:SliceProp true s19_R s19_T (0x555500005555,3,[2,3,1],false):=mkSlice (w:=0) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_8:SliceProp true s19_R s19_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s19_B s16_B s16_L (by decide+kernel)
theorem s19_s_9:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,6,[1,0,3,4],false):=mkSlice (w:=4) s19_B s15_B s15_L (by decide+kernel)
theorem s19_s_10:SliceProp true s19_R s19_T (0xff000000ff000000,3,[2,1,0],true):=mkSlice (w:=24) s19_B s7_B s7_L (by decide+kernel)
theorem s19_s_11:SliceProp true s19_R s19_T (0x1111000011110000,3,[2,3],false):=mkSlice (w:=16) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_12:SliceProp true s19_R s19_T (0x5555555555555555,7,[2,1,3,4],false):=mkSlice (w:=0) s19_B s4_B s4_L (by decide+kernel)
theorem s19_s_13:SliceProp true s19_R s19_T (0x5050505050505050,4,[1,3,4],false):=mkSlice (w:=4) s19_B s6_B s6_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0x2222000022220000,3,[2,3],false),(0xff00ff00ff00ff00,5,[4,2,1,0],true),(0xf0f00000f0f0000,3,[0,3,1],false),(0xf0f00000f0f,3,[0,3,1],false),(0x1010101010101010,3,[3,4],false),(0xffff0000ffff,4,[3,1,0,2],false),(0x555500005555,3,[2,3,1],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f0,6,[1,0,3,4],false),(0xff000000ff000000,3,[2,1,0],true),(0x1111000011110000,3,[2,3],false),(0x5555555555555555,7,[2,1,3,4],false),(0x5050505050505050,4,[1,3,4],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
 · exact s19_s_2
 · exact s19_s_3
 · exact s19_s_4
 · exact s19_s_5
 · exact s19_s_6
 · exact s19_s_7
 · exact s19_s_8
 · exact s19_s_9
 · exact s19_s_10
 · exact s19_s_11
 · exact s19_s_12
 · exact s19_s_13
def s19_C:=uC [0x88c520918918841222640a300c30a00814601860098c420c01118b412122316830068098c5a0c091100418222300830244601060c4909113180418304430620848c590918b2103144240608110c18b2182004306208608290c107218314408200810c010c0160280480800e018028040060080080029]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[3,6,7,8,9,11,12,13,14,15,19,20,21,22,23,24,25,27,31],[0,1,2,4,5,10,16,17,18,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[8,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x80000000]
def s19_QM:List Nat:=[1,2,4,16,32,0x400,0x10000,0x20000,0x40000,0x4000000,0x10000000,0x20000000,0x40000000]
def s19_C16:=toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 41 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (65540,8) else (98,8)) else (65538,7)) else (bif bt v 6 then (26,7) else (17,7))) else (bif bt v 5 then (bif bt v 6 then (14,7) else (11,7)) else (bif bt v 6 then (5,7) else (4,7)))) else (bif bt v 4 then (bif bt v 5 then (65539,6) else (65536,6)) else (bif bt v 5 then (16,6) else (13,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (9,6) else (8,6)) else (bif bt v 5 then (7,6) else (6,6))) else (bif bt v 4 then (65544,5) else (10,5)))) else (bif bt v 2 then (bif bt v 3 then (65541,4) else (2,4)) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def s19s:=Packed.states g_in5 g_bank 9
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 1 [0x270cc07c3]
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nx:=[]) (s19h 0 44 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl (by decide+kernel)
def s19_x_3:=toC256 s19_d_3
def s19_d_4:=s19s 18 [0xa526f73e3240b1a87e015e70c62cc92050793aa158143ce18a5a232507ce157a9f277987aa3b14964ac8abc50e95640b0d27542b032aa3b279]
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nx:=s19_x_3) (s19h 4 44 [0x347be]) s19_cfg s19_l_3 rfl (by decide+kernel)
def s19_x_4:=toC256 s19_d_4
abbrev s19L5:=LevelN true s19_T 5
theorem s19g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 4 41 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s19_PM s19_QM s19_C16 s19_x_4 Wp hs=true):s19L5 Wp:=levelStep_fast (nx:=s19_x_4) hs s19_cfg s19_l_4 rfl h
def s19d5_0:=s19s 32 [0x814be41465688db187c3db0a65ca7e69e40c4ee0d47c8153c4428f8f8347e294345d4b27840abe0b0fea30ab65e70a21cf8993a9813da8c655855b08163862214ced4464d925f60a5a102c917c8c7d]
set_option maxHeartbeats 0 in
theorem s19l5_0:s19L5 s19d5_0:=s19g5 (s19h 29 44 [0x28db7384e38ea72fae1b5d6d99ecc370eccfe]) (by decide+kernel)
def s19d5_1:=s19s 32 [0x14c6a3e5590287c1e290cbd4441687693f7e8a65ea14e2051f2752e69a7f025cef149f51c7e8a727ced1078fc75447c9d4c057b2ac2058f9c319b4850c927dc3110a63e70c5da420c91fb264314b6f]
set_option maxHeartbeats 0 in
theorem s19l5_1:s19L5 s19d5_1:=s19g5 (s19h 81 53 [0xd4608b4e44979a30b061333df24672c3474680f673746160c4d1c37b47b8a160c1feae49a3065a7a5a7a1a3b8b1a2a4d30d1dc337e]) (by decide+kernel)
def s19d5_2:=s19s 5 [0x3021111fa8e5f7b629495f]
set_option maxHeartbeats 0 in
theorem s19l5_2:s19L5 s19d5_2:=s19g5 (s19h 23 49 [0xc18afa0f4e5e9601eae30bd2cc3]) (by decide+kernel)
def s19_d_5:=(s19d5_0++(s19d5_1++s19d5_2))
theorem s19_l_5:s19L5 s19_d_5:=(LA s19l5_0 (LA s19l5_1 s19l5_2))
def s19_x_5:=toC256 s19_d_5
abbrev s19L6:=LevelN true s19_T 6
theorem s19g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 5 41 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s19_PM s19_QM s19_C16 s19_x_5 Wp hs=true):s19L6 Wp:=levelStep_fast (nx:=s19_x_5) hs s19_cfg s19_l_5 rfl h
def s19d6_0:=s19s 32 [0x1c18a2a35f88615abf6980c5eb323e918fd12bc113df78291431fbc28af47cf5970569fc063d1443a5e111fb8444bd048f74525e4288311e239297fb27d]
set_option maxHeartbeats 0 in
theorem s19l6_0:s19L6 s19d6_0:=s19g6 (s19h 203 44 [0x6e2ac7de77bd0ed985f8b30b6cb0cd8212a3ed8aa22b04a168edbb88501cdffe268b8ecca138d88ee7c3d4bc252d078154f710bb469e09b141f89b1499785e0fc6d4647f70f8db8ad17e4e6630963e7a0965b983e232c1f10951f32702ee24649f05b87d6e1f]) (by decide+kernel)
def s19d6_1:=s19s 32 [0x81465d27238444293ed5442ac523538523260d53f364f54b04086a4144fd120a1c9f4fcf4891fb847de897e091ef8a5fde47de5062346d8c7f]
set_option maxHeartbeats 0 in
theorem s19l6_1:s19L6 s19d6_1:=s19g6 (s19h 296 73 [0xab08c9c49a96980629bfd82fdc3f3ddf51085d8f7d563767e142f4ef71d907e201a3f0b3b55591a17687051bff3f4e15a49f858d17c0b204e90cb48c41595217b8e0840963828fcacc2fcef71b07e3e8b79909f76683f68bbc9e87ef7ff83b7fe4c78b66eea9f73b7327ae985ac98c4d9bfc44cc7a2b73c4d2db2b5b894c77bc,0xd3940ce84ca633496da19a11e04ba71413629233e17e26bba0a09dee4222020671794bab17e618fd588510769d2643]) (by decide+kernel)
def s19d6_2:=s19s 7 [0x4e834c600778fea232a8558a5f]
set_option maxHeartbeats 0 in
theorem s19l6_2:s19L6 s19d6_2:=s19g6 (s19h 121 53 [0x7f108016579e580e0b98a950185742d68245770990018170ac0585c7470e504a0806f5c20414017d7684ac07378a13adf401e2e0342e0322f8c1ece942ce02a2e0372e1822015d75365653bfa001b5701b171b18285887080d4baec701ad79d16201daf899]) (by decide+kernel)
def s19_d_6:=(s19d6_0++(s19d6_1++s19d6_2))
theorem s19_l_6:s19L6 s19_d_6:=(LA s19l6_0 (LA s19l6_1 s19l6_2))
def s19_x_6:=toC256 s19_d_6
def s19_d_7:=s19s 16 [0xe0223f041df142f028070680608c1e04029021cfd93d]
set_option maxHeartbeats 0 in
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nx:=s19_x_6) (s19h 301 44 [0xc2735e182a8978b2331a9b2660b689309f9b56b57848a43b8a283dcc5e6914552855acb089430328ae079508b12098416a522855b707e4ab5a377b4f99e2225cc54629cb6e2d62ee88e9201db8b0b2266533226b715078acd6735bb966c88bb8b0bd214d194d4d0f42a29197754110a8524558b85c213305858c634cc4c53099,0x4beb501c33d575c8f78557edc58b44104f53a2fcc53248a952bc344d95a5090a30eaba44726d103656914746894622b]) s19_cfg s19_l_6 rfl (by decide+kernel)
def s19_x_7:=toC256 s19_d_7
def s19_d_8:=s19s 1 [0xff]
theorem s19_l_8:LevelN true s19_T 8 s19_d_8:=levelStep_fast (nx:=s19_x_7) (s19h 17 44 [0x18c634c9af9ce684cc99]) s19_cfg s19_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L:LowN true s19_R s19_T 9:=lowSearch s19_B s19_l_8 (by decide+kernel)

def s20_T:Nat:=0x2828282828282828
def s20_R:List Nat:=[0,1,2]
def s20_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s20_B s0_B s0_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[3,5],[0,1,2,4,6,7])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[8,32]
def s20_QM:List Nat:=[1,2,4,16,64,0x80]
def s20_C16:=toC16 s20_t.cuts
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 63 64 65 0xfff s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in3 g_bank 9
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 1 [63]
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nx:=[]) (s20h 0 4 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl (by decide+kernel)
theorem s20_L:LowN true s20_R s20_T 4:=lowSearch s20_B s20_l_3 (by decide+kernel)

def s21_T:Nat:=0x28c828c828c828c8
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xa0a0a0a0a0a0a0a0,3,[1,3],false):=mkSlice (w:=5) s21_B s0_B s0_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s21_B s20_B s20_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0xaa00aa00aa00aa00,3,[1,2],false):=mkSlice (w:=9) s21_B s0_B s0_L (by decide+kernel)
theorem s21_s_3:SliceProp true s21_R s21_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s21_B s7_B s7_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaa00aa00aa00aa00,3,[1,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
 · exact s21_s_3
def s21_C:=uC [0x60080080004]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[8,64,0x80,0x800,0x2000]
def s21_QM:List Nat:=[1,2,4,16,32,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 4 0x7ff 0x800 0x100200400801 0x7fffffffffffff s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (7,6)) else (65539,5)) else (bif bt v 4 then (11,5) else (9,5))) else (65544,3)) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s21s:=Packed.states g_in4 g_bank 9
def s21h:=Packed.hints s21_code
def s21_d_2:=s21s 1 [0x1421e133e]
theorem s21_l_2:LevelN true s21_T 2 s21_d_2:=levelStep_fast (nx:=[]) (s21h 0 7 [0]) s21_cfg (LevelN_nil true s21_T 1) rfl (by decide+kernel)
def s21_x_2:=toC256 s21_d_2
def s21_d_3:=s21s 11 [0x2b52545c2645215468c4951653f23e023b0b91d2564828439f0e150e9421d9b3e5]
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nx:=s21_x_2) (s21h 2 7 [0xf9]) s21_cfg s21_l_2 rfl (by decide+kernel)
def s21_x_3:=toC256 s21_d_3
def s21_d_4:=s21s 16 [0xad4495241148653d251f28313ff0f94409f0b88147de72843abc222193ee10ecdbd]
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nx:=s21_x_3) (s21h 22 7 [0x54af4fe1cdc85215dcb1fc3]) s21_cfg s21_l_3 rfl (by decide+kernel)
def s21_x_4:=toC256 s21_d_4
def s21_d_5:=s21s 9 [0x1783bca018100a40870ce828df]
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nx:=s21_x_4) (s21h 69 7 [0xf2ab6f06a3a5ce390415904588742450660828e6185906fc42c6]) s21_cfg s21_l_4 rfl (by decide+kernel)
def s21_x_5:=toC256 s21_d_5
def s21_d_6:=s21s 1 [0x7f]
theorem s21_l_6:LevelN true s21_T 6 s21_d_6:=levelStep_fast (nx:=s21_x_5) (s21h 9 7 [0x1b1853]) s21_cfg s21_l_5 rfl (by decide+kernel)
theorem s21_L:LowN true s21_R s21_T 7:=lowSearch s21_B s21_l_6 (by decide+kernel)

def s22_T:Nat:=0x1a1a1a1a1a1a1a1a
def s22_R:List Nat:=[0,1,2]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s22_B s0_B s0_L (by decide+kernel)
def s22_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[1,3,4],[0,2,5,6,7])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,8,16]
def s22_QM:List Nat:=[1,4,32,64,0x80]
def s22_C16:=toC16 s22_t.cuts
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 31 32 0x421 0x7fff s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in3 g_bank 9
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [63]
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl (by decide+kernel)
theorem s22_L:LowN true s22_R s22_T 4:=lowSearch s22_B s22_l_3 (by decide+kernel)

def s23_T:Nat:=0x2c802c802c802c8
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s23_B s22_B s22_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s23_B s20_B s20_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[8,64,0x80,0x200]
def s23_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 2 0xfff 0x1000 0x1001001001 0xffffffffffff s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65541,4) else (65537,4)) else (65539,3)) else (0,2)) else (65544,1))
def s23s:=Packed.states g_in4 g_bank 9
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 5 [0xc8c96cf974dcebe2f09d]
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nx:=[]) (s23h 0 5 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl (by decide+kernel)
def s23_x_3:=toC256 s23_d_3
def s23_d_4:=s23s 4 [0xc1183c081f]
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nx:=s23_x_3) (s23h 6 5 [0x3cba]) s23_cfg s23_l_3 rfl (by decide+kernel)
def s23_x_4:=toC256 s23_d_4
def s23_d_5:=s23s 1 [0x7f]
theorem s23_l_5:LevelN true s23_T 5 s23_d_5:=levelStep_fast (nx:=s23_x_4) (s23h 4 5 [13]) s23_cfg s23_l_4 rfl (by decide+kernel)
theorem s23_L:LowN true s23_R s23_T 6:=lowSearch s23_B s23_l_5 (by decide+kernel)

def s24_T:Nat:=0x8a808a808a808a8
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
def s24_Z:List SliceD:=[]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=fun _ h=>by cases h
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide+kernel)
def s24_PM:List Nat:=[8,32,0x80,0x800]
def s24_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s24_C16:=toC16 s24_t.cuts
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 0 0xfff 0x1000 0x1001001001 0xffffffffffff s24_PM s24_QM s24_C16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in4 g_bank 9
def s24h:=Packed.hints s24_code
def s24_d_3:=s24s 1 [0x7f]
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nx:=[]) (s24h 0 3 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl (by decide+kernel)
theorem s24_L:LowN true s24_R s24_T 4:=lowSearch s24_B s24_l_3 (by decide+kernel)

def s25_T:Nat:=0x2ce02ce02ce02ce
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s25_B s2_B s2_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[2,4,8,64,0x80,0x200]
def s25_QM:List Nat:=[1,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s25_PM s25_QM s25_C16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 9
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [0x7f]
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nx:=[]) (s25h 0 4 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl (by decide+kernel)
theorem s25_L:LowN true s25_R s25_T 4:=lowSearch s25_B s25_l_3 (by decide+kernel)

def s26_T:Nat:=0x2c2c2c2c2c2c2c2c
def s26_R:List Nat:=[0,1,2]
def s26_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s26_B s0_B s0_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[2,3,5],[0,1,4,6,7])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[4,8,32]
def s26_QM:List Nat:=[1,2,16,64,0x80]
def s26_C16:=toC16 s26_t.cuts
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 31 32 0x421 0x7fff s26_PM s26_QM s26_C16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in3 g_bank 9
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [63]
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nx:=[]) (s26h 0 4 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl (by decide+kernel)
theorem s26_L:LowN true s26_R s26_T 4:=lowSearch s26_B s26_l_3 (by decide+kernel)

def s27_T:Nat:=0x2c8cec002c8cec0
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0x808080808080808,3,[3,4],false):=mkSlice (w:=3) s27_B s0_B s0_L (by decide+kernel)
theorem s27_s_1:SliceProp true s27_R s27_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s27_B s26_B s26_L (by decide+kernel)
theorem s27_s_2:SliceProp true s27_R s27_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s27_B s6_B s6_L (by decide+kernel)
theorem s27_s_3:SliceProp true s27_R s27_T (0xffff0000ffff,4,[1,3,0,2],false):=mkSlice (w:=0) s27_B s12_B s12_L (by decide+kernel)
theorem s27_s_4:SliceProp true s27_R s27_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s27_B s23_B s23_L (by decide+kernel)
theorem s27_s_5:SliceProp true s27_R s27_T (0xaaaa0000aaaa,3,[1,3,2],false):=mkSlice (w:=1) s27_B s2_B s2_L (by decide+kernel)
theorem s27_s_6:SliceProp true s27_R s27_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false):=mkSlice (w:=1) s27_B s4_B s4_L (by decide+kernel)
theorem s27_s_7:SliceProp true s27_R s27_T (0xf000f000f000f00,3,[0,1,4],false):=mkSlice (w:=8) s27_B s7_B s7_L (by decide+kernel)
theorem s27_s_8:SliceProp true s27_R s27_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s27_B s25_B s25_L (by decide+kernel)
theorem s27_s_9:SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f,7,[0,3,1,4],false):=mkSlice (w:=0) s27_B s21_B s21_L (by decide+kernel)
theorem s27_s_10:SliceProp true s27_R s27_T (0x4444444444444444,3,[2,3,4],false):=mkSlice (w:=2) s27_B s7_B s7_L (by decide+kernel)
theorem s27_s_11:SliceProp true s27_R s27_T (0xf0f00000f0f0000,4,[0,1,3],false):=mkSlice (w:=16) s27_B s20_B s20_L (by decide+kernel)
theorem s27_s_12:SliceProp true s27_R s27_T (0xaa00aa00aa00aa00,3,[4,2,1],true):=mkSlice (w:=9) s27_B s2_B s2_L (by decide+kernel)
theorem s27_s_13:SliceProp true s27_R s27_T (0x5555555555555555,4,[1,2,3,4],false):=mkSlice (w:=0) s27_B s24_B s24_L (by decide+kernel)
theorem s27_s_14:SliceProp true s27_R s27_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s27_B s22_B s22_L (by decide+kernel)
def s27_Z:List SliceD:=[(0x808080808080808,3,[3,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x8888888888888888,4,[2,3,4],false),(0xffff0000ffff,4,[1,3,0,2],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xaaaa0000aaaa,3,[1,3,2],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0xf000f000f000f00,3,[0,1,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,7,[0,3,1,4],false),(0x4444444444444444,3,[2,3,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xaa00aa00aa00aa00,3,[4,2,1],true),(0x5555555555555555,4,[1,2,3,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s27_s_0
 · exact s27_s_1
 · exact s27_s_2
 · exact s27_s_3
 · exact s27_s_4
 · exact s27_s_5
 · exact s27_s_6
 · exact s27_s_7
 · exact s27_s_8
 · exact s27_s_9
 · exact s27_s_10
 · exact s27_s_11
 · exact s27_s_12
 · exact s27_s_13
 · exact s27_s_14
def s27_C:=uC [0x44c61d0480b19310441202631081864c41d048490c4209190104412304418240621048898c020611118040c2263088240480601318440812631082444461102083909187212316418620830c2904014204418244401030c21091872083104244108480988220910020c020038c010618620830841002804006008008002a,0x6208082218480e01a22430a810a0844c61d848820c4209280091188612504320110c2461c6190208b8c38c4309010185408122310824628849450c20c430901802631681861c621048c20c420912]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[6,7,9,10,11,14,15,19,22,23,25],[0,1,2,3,4,5,8,12,13,16,17,18,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[64,0x80,0x200,0x400,0x800,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000]
def s27_QM:List Nat:=[1,2,4,8,16,32,0x100,0x1000,0x2000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s27_C16:=toC16 s27_t.cuts
set_option maxHeartbeats 0 in
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 60 0x1fffff 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s27_PM s27_QM s27_C16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (84,9) else (82,9)) else (65540,8)) else (65536,7)) else (bif bt v 6 then (66,7) else (65,7))) else (bif bt v 5 then (bif bt v 6 then (28,7) else (12,7)) else (65539,6))) else (bif bt v 4 then (bif bt v 5 then (23,6) else (22,6)) else (bif bt v 5 then (18,6) else (13,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (10,6) else (6,6)) else (9,5)) else (bif bt v 4 then (8,5) else (7,5)))) else (bif bt v 2 then (bif bt v 3 then (65544,4) else (65541,4)) else (bif bt v 3 then (65537,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65542,3) else (1,3)) else (0,2)))
def s27s:=Packed.states g_in5 g_bank 9
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [0x3749559]
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nx:=[]) (s27h 0 63 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl (by decide+kernel)
def s27_x_3:=toC256 s27_d_3
def s27_d_4:=s27s 25 [0x58a223751d2bc9546cf52253b8487cb13d50e9e30ea5568579ba7c6707399e782a7278c3a8c0cb525d4f9a2aa93c369a9e684aacd4d1d5f4625cf899e6b93c56a4aa724ba9f344ab0a312e7d9]
theorem s27_l_4:LevelN true s27_T 4 s27_d_4:=levelStep_fast (nx:=s27_x_3) (s27h 3 63 [0xf905]) s27_cfg s27_l_3 rfl (by decide+kernel)
def s27_x_4:=toC256 s27_d_4
abbrev s27L5:=LevelN true s27_T 5
theorem s27g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s27_T 4 60 0x1fffff 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s27_PM s27_QM s27_C16 s27_x_4 Wp hs=true):s27L5 Wp:=levelStep_fast (nx:=s27_x_4) hs s27_cfg s27_l_4 rfl h
def s27d5_0:=s27s 32 [0x61e986adc9747aed121b5ba4e9a92ec68cbbc40d9a9e85896e939eaf9b325d8d10336fa326ee1112f49747bad130b4f497634675e206e54f42c57ae9f205d5ef50428c7f9]
set_option maxHeartbeats 0 in
theorem s27l5_0:s27L5 s27d5_0:=s27g5 (s27h 39 63 [0x965053cde4b6f15de4b3ae71a9f85939b5b605659beaa1e9b1f55459351755e9]) (by decide+kernel)
def s27d5_1:=s27s 32 [0x1b343d55d2ccb147cf14ba9a9d7b65797dedb4255044b84fb8d0f54f4612a9d9b62f912c2cda31e44c64bd9f3ba24dd1e912a68cf2cd02bdc4079aecf1375347a44abcf15b92a7b40a6a7ae1113e77]
set_option maxHeartbeats 0 in
theorem s27l5_1:s27L5 s27d5_1:=s27g5 (s27h 54 71 [0x2fff7f94c437fc0537effde028bf982f302780507f35c0be98ac5d794c24b2e4b2eb809efc04e7f26bbc04d7f35c8611660b7c86159]) (by decide+kernel)
def s27d5_2:=s27s 9 [0x2bcb14fb85791bae13d4457a1514704aa15142cc895f]
set_option maxHeartbeats 0 in
theorem s27l5_2:s27L5 s27d5_2:=s27g5 (s27h 16 84 [0x25057385573b9d57905159059159]) (by decide+kernel)
def s27_d_5:=(s27d5_0++(s27d5_1++s27d5_2))
theorem s27_l_5:s27L5 s27_d_5:=(LA s27l5_0 (LA s27l5_1 s27l5_2))
def s27_x_5:=toC256 s27_d_5
abbrev s27L6:=LevelN true s27_T 6
theorem s27g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s27_T 5 60 0x1fffff 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s27_PM s27_QM s27_C16 s27_x_5 Wp hs=true):s27L6 Wp:=levelStep_fast (nx:=s27_x_5) hs s27_cfg s27_l_5 rfl h
def s27d6_0:=s27s 32 [0x110c5fbbe6d8225f92e8f7da2fc6465db4ccc64544fddf48c1e225fb3e6e9b8f5c2225f92e8f7da2fde205db8814f4710162bf69f1ddfda08cbf710427d]
set_option maxHeartbeats 0 in
theorem s27l6_0:s27L6 s27d6_0:=s27g6 (s27h 276 63 [0x51d9691dc6942fb53da73caa40b458d8a7f4cdef5298de419263c59cc6af949e46b0313f91e156442e51627f0fa4721cfe81143cc2c982b1e62591698d02b27251130ff4ccf05b5bec474ad19ed3dd522277edaa991a61e23ed459277c88a2b37cfbdc2245e4720d3bab2a5e6256c28232a70e70871975acb24a5d24a935717e,0x916d73a92717f14eb11f7419063cec43b7b47f0315239e762df1e2a8382045da9c5c38d76097c1d304dc713cdc45d82dad31]) (by decide+kernel)
def s27d6_1:=s27s 20 [0x1a2bd0d35fa2709f689543bd1240e1a11f9128a8a166858a38444d13ee342251a2cda206387f]
set_option maxHeartbeats 0 in
theorem s27l6_1:s27L6 s27d6_1:=s27g6 (s27h 235 115 [0x51022f9988a85aac5219060c3aceec1916f8326ec690621d88963d890c57028a893abb9bc780477b0addca4ec45dc58ccaeb305b99907ac3218ae05c5a495bdee605abc9c4a1597b121aa295b4ccf05228840c97b5fc982307440e70c90c91a632216521a8e11359dbaf816f4713b60c1c1015e2952cb72d54c3cbc16f38cb6b,0x8a3ca7aa5c8845f6b6d5c0e660a20b13c2]) (by decide+kernel)
def s27_d_6:=(s27d6_0++s27d6_1)
theorem s27_l_6:s27L6 s27_d_6:=(LA s27l6_0 s27l6_1)
def s27_x_6:=toC256 s27_d_6
def s27_d_7:=s27s 10 [0x701101c7e4b877da01823078103f]
theorem s27_l_7:LevelN true s27_T 7 s27_d_7:=levelStep_fast (nx:=s27_x_6) (s27h 175 63 [0xd45aa24f0e9302b38d476306829378ad841644503a5086278ee43834652e6c2c6a78640c60da7aa3b81be89917b0c2184f6dd432a6b5b552c8636a675fdbaba670a6989daa6199e597419370ea51233aaf9f20e15bdc8e38ca2ebe7df6435a87de477a47d99489b54a24dbe7e4d5e8ea5bb461b586]) s27_cfg s27_l_6 rfl (by decide+kernel)
def s27_x_7:=toC256 s27_d_7
def s27_d_8:=s27s 1 [0xff]
theorem s27_l_8:LevelN true s27_T 8 s27_d_8:=levelStep_fast (nx:=s27_x_7) (s27h 13 63 [0x1249a3ddd03d8fe]) s27_cfg s27_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L:LowN true s27_R s27_T 9:=lowSearch s27_B s27_l_8 (by decide+kernel)

def s28_T:Nat:=0x88b8fc8888b8fc88
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,2,10),(4,4,20)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_1:SliceProp true s28_R s28_T (0x2222222222222222,4,[2,3,4],false):=mkSlice (w:=1) s28_B s20_B s20_L (by decide+kernel)
theorem s28_s_2:SliceProp true s28_R s28_T (0xff000000ff0000,3,[0,2,1],false):=mkSlice (w:=16) s28_B s2_B s2_L (by decide+kernel)
theorem s28_s_3:SliceProp true s28_R s28_T (0xf000f000f000f0,3,[0,4,1],false):=mkSlice (w:=4) s28_B s2_B s2_L (by decide+kernel)
theorem s28_s_4:SliceProp true s28_R s28_T (0x1111111111111111,4,[2,3,4],false):=mkSlice (w:=0) s28_B s20_B s20_L (by decide+kernel)
theorem s28_s_5:SliceProp true s28_R s28_T (0x5555555555555555,6,[2,3,1,4],false):=mkSlice (w:=0) s28_B s23_B s23_L (by decide+kernel)
theorem s28_s_6:SliceProp true s28_R s28_T (0xf0f00000f0f00000,3,[3,1,0],true):=mkSlice (w:=20) s28_B s7_B s7_L (by decide+kernel)
theorem s28_s_7:SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s28_B s16_B s16_L (by decide+kernel)
def s28_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0x2222222222222222,4,[2,3,4],false),(0xff000000ff0000,3,[0,2,1],false),(0xf000f000f000f0,3,[0,4,1],false),(0x1111111111111111,4,[2,3,4],false),(0x5555555555555555,6,[2,3,1,4],false),(0xf0f00000f0f00000,3,[3,1,0],true),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s28_s_0
 · exact s28_s_1
 · exact s28_s_2
 · exact s28_s_3
 · exact s28_s_4
 · exact s28_s_5
 · exact s28_s_6
 · exact s28_s_7
def s28_C:=uC [0x40615028098c220518718640a22430a814444611028c310518720a31641c614828c210500e018028040060080080012]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[3,7,10,11,12,13,14,15,19,20,21,23,27,31],[0,1,2,4,5,6,8,9,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[8,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s28_QM:List Nat:=[1,2,4,16,32,64,0x100,0x200,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s28_C16:=toC16 s28_t.cuts
set_option maxHeartbeats 0 in
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 18 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s28_PM s28_QM s28_C16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65539,6) else (65538,6)) else (29,5)) else (bif bt v 4 then (8,5) else (7,5))) else (bif bt v 3 then (65537,4) else (2,4))) else (bif bt v 2 then (65544,3) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (65541,3) else (1,3)) else (0,2)))
def s28s:=Packed.states g_in5 g_bank 9
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [0x1888f]
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nx:=[]) (s28h 0 21 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl (by decide+kernel)
def s28_x_3:=toC256 s28_d_3
def s28_d_4:=s28s 12 [0xd0a247e363191bc4301045a4683e938807c3e2e3150dd938807c6e263d87c996075]
theorem s28_l_4:LevelN true s28_T 4 s28_d_4:=levelStep_fast (nx:=s28_x_3) (s28h 2 21 [0x3fb]) s28_cfg s28_l_3 rfl (by decide+kernel)
def s28_x_4:=toC256 s28_d_4
def s28_d_5:=s28s 21 [0x1c4047e3e7f0f9be3a7f80dcef1fc0444393ed088842463f80845bc4bdc240422d11524ddc240422d11327d]
theorem s28_l_5:LevelN true s28_T 5 s28_d_5:=levelStep_fast (nx:=s28_x_4) (s28h 42 21 [0x2e237637a344b9a2d8b9ad9bf0dae6cdedcf8df040bc357dcb5d0d67a1ad]) s28_cfg s28_l_4 rfl (by decide+kernel)
def s28_x_5:=toC256 s28_d_5
def s28_d_6:=s28s 10 [0x7020022c22038642060787f48dd93d]
theorem s28_l_6:LevelN true s28_T 6 s28_d_6:=levelStep_fast (nx:=s28_x_5) (s28h 95 21 [0x32dc88930e19c61b360b956dc889348882b0c10fd5ab0d017de387f192ac4163e45758e9ec60dfc1d623383e20e81f10238acba187b6d]) s28_cfg s28_l_5 rfl (by decide+kernel)
def s28_x_6:=toC256 s28_d_6
def s28_d_7:=s28s 1 [0xff]
theorem s28_l_7:LevelN true s28_T 7 s28_d_7:=levelStep_fast (nx:=s28_x_6) (s28h 11 21 [0x2d2d2ef177]) s28_cfg s28_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L:LowN true s28_R s28_T 8:=lowSearch s28_B s28_l_7 (by decide+kernel)

def s29_T:Nat:=0x88faffaa88faffaa
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,25,27),(2,16,20),(3,0,8),(4,4,20)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s29_B s15_B s15_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s29_s_0
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[1,3,5,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,2,4,6,16,18,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,8,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x80000000]
def s29_QM:List Nat:=[1,4,16,64,0x10000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s29_C16:=toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 1 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s29_PM s29_QM s29_C16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s29s:=Packed.states g_in5 g_bank 9
def s29h:=Packed.hints s29_code
def s29_d_6:=s29s 1 [0xff]
theorem s29_l_6:LevelN true s29_T 6 s29_d_6:=levelStep_fast (nx:=[]) (s29h 0 4 [0]) s29_cfg (LevelN_nil true s29_T 5) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L:LowN true s29_R s29_T 7:=lowSearch s29_B s29_l_6 (by decide+kernel)

def s30_T:Nat:=0x88b8ffb888b8ffb8
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,8,24)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f0,5,[4,3,1,0],true):=mkSlice (w:=4) s30_B s17_B s17_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,5,[4,3,1,0],true)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[3,4,5,7,8,9,10,11,12,13,14,15,19,20,21,23,27,31],[0,1,2,6,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[8,16,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s30_QM:List Nat:=[1,2,4,64,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s30_C16:=toC16 s30_t.cuts
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s30_PM s30_QM s30_C16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in5 g_bank 9
def s30h:=Packed.hints s30_code
def s30_d_5:=s30s 1 [0xff]
theorem s30_l_5:LevelN true s30_T 5 s30_d_5:=levelStep_fast (nx:=[]) (s30h 0 4 [0]) s30_cfg (LevelN_nil true s30_T 4) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L:LowN true s30_R s30_T 6:=lowSearch s30_B s30_l_5 (by decide+kernel)

def s31_T:Nat:=0x8afa8afa8afa8afa
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
def s31_Z:List SliceD:=[]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=fun _ h=>by cases h
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide+kernel)
def s31_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x8000]
def s31_QM:List Nat:=[1,4,0x100,0x400,0x1000,0x2000,0x4000]
def s31_C16:=toC16 s31_t.cuts
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s31_PM s31_QM s31_C16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s31s:=Packed.states g_in4 g_bank 9
def s31h:=Packed.hints s31_code
def s31_d_3:=s31s 1 [0x7f]
theorem s31_l_3:LevelN true s31_T 3 s31_d_3:=levelStep_fast (nx:=[]) (s31h 0 3 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl (by decide+kernel)
theorem s31_L:LowN true s31_R s31_T 4:=lowSearch s31_B s31_l_3 (by decide+kernel)

def s32_T:Nat:=0x88a8f8a888a8f8a8
def s32_R:List Nat:=[0,1,2,3,4]
def s32_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,12,28)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s32_B s31_B s31_L (by decide+kernel)
theorem s32_s_1:SliceProp true s32_R s32_T (0x3333333333333333,4,[2,0,3,4],false):=mkSlice (w:=0) s32_B s24_B s24_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0x3333333333333333,4,[2,0,3,4],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s32_s_0
 · exact s32_s_1
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[3,5,7,11,12,13,14,15,19,21,23,27,31],[0,1,2,4,6,8,9,10,16,17,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[8,32,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x80000000]
def s32_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s32_C16:=toC16 s32_t.cuts
set_option maxHeartbeats 0 in
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 2 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s32_PM s32_QM s32_C16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65537,2)) else (0,1))
def s32s:=Packed.states g_in5 g_bank 9
def s32h:=Packed.hints s32_code
def s32_d_3:=s32s 1 [0x3017]
theorem s32_l_3:LevelN true s32_T 3 s32_d_3:=levelStep_fast (nx:=[]) (s32h 0 5 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl (by decide+kernel)
def s32_x_3:=toC256 s32_d_3
def s32_d_4:=s32s 3 [0x200443ecebb]
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nx:=s32_x_3) (s32h 1 5 [1]) s32_cfg s32_l_3 rfl (by decide+kernel)
def s32_x_4:=toC256 s32_d_4
def s32_d_5:=s32s 1 [0xff]
theorem s32_l_5:LevelN true s32_T 5 s32_d_5:=levelStep_fast (nx:=s32_x_4) (s32h 4 5 [50]) s32_cfg s32_l_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L:LowN true s32_R s32_T 6:=lowSearch s32_B s32_l_5 (by decide+kernel)

def s33_T:Nat:=0xeefaeefaeefaeefa
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
def s33_Z:List SliceD:=[]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=fun _ h=>by cases h
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide)) (by decide+kernel)
def s33_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s33_QM:List Nat:=[1,4,0x100,0x1000]
def s33_C16:=toC16 s33_t.cuts
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 0 15 16 0x111111111111 0xffffffffffff s33_PM s33_QM s33_C16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s33s:=Packed.states g_in4 g_bank 9
def s33h:=Packed.hints s33_code
def s33_d_3:=s33s 1 [0x7f]
theorem s33_l_3:LevelN true s33_T 3 s33_d_3:=levelStep_fast (nx:=[]) (s33h 0 3 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl (by decide+kernel)
theorem s33_L:LowN true s33_R s33_T 4:=lowSearch s33_B s33_l_3 (by decide+kernel)

def s34_T:Nat:=0xaac0aac0aac0aac0
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s34_B s2_B s2_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[64,0x80,0x200,0x800,0x2000,0x8000]
def s34_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def s34_C16:=toC16 s34_t.cuts
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s34_PM s34_QM s34_C16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s34s:=Packed.states g_in4 g_bank 9
def s34h:=Packed.hints s34_code
def s34_d_3:=s34s 1 [0x7f]
theorem s34_l_3:LevelN true s34_T 3 s34_d_3:=levelStep_fast (nx:=[]) (s34h 0 4 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl (by decide+kernel)
theorem s34_L:LowN true s34_R s34_T 4:=lowSearch s34_B s34_l_3 (by decide+kernel)

def s35_T:Nat:=0xeee2ece0eee2ece0
def s35_R:List Nat:=[0,1,2,3,4]
def s35_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xf0f0f0f0f0f0f0f,4,[3,0,4,1],false):=mkSlice (w:=0) s35_B s34_B s34_L (by decide+kernel)
theorem s35_s_1:SliceProp true s35_R s35_T (0xaaaaaaaaaaaaaaaa,4,[2,3,4,1],false):=mkSlice (w:=1) s35_B s33_B s33_L (by decide+kernel)
theorem s35_s_2:SliceProp true s35_R s35_T (0xff00ff00ff00ff,4,[2,0,4,1],false):=mkSlice (w:=0) s35_B s12_B s12_L (by decide+kernel)
theorem s35_s_3:SliceProp true s35_R s35_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s35_B s18_B s18_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[3,0,4,1],false),(0xaaaaaaaaaaaaaaaa,4,[2,3,4,1],false),(0xff00ff00ff00ff,4,[2,0,4,1],false),(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s35_s_0
 · exact s35_s_1
 · exact s35_s_2
 · exact s35_s_3
def s35_C:=uC [0x60080080004]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[5,6,7,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,12,16,18,19,20,24,28])
set_option maxHeartbeats 0 in
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[32,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s35_QM:List Nat:=[1,2,4,8,16,0x100,0x200,0x1000,0x10000,0x40000,0x80000,0x100000,0x1000000,0x10000000]
def s35_C16:=toC16 s35_t.cuts
set_option maxHeartbeats 0 in
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 4 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s35_PM s35_QM s35_C16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (2,2)) else (65537,1))
def s35s:=Packed.states g_in5 g_bank 9
def s35h:=Packed.hints s35_code
def s35_d_3:=s35s 1 [0x19197]
theorem s35_l_3:LevelN true s35_T 3 s35_d_3:=levelStep_fast (nx:=[]) (s35h 0 7 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl (by decide+kernel)
def s35_x_3:=toC256 s35_d_3
def s35_d_4:=s35s 3 [0xe1f8c5ecebd]
theorem s35_l_4:LevelN true s35_T 4 s35_d_4:=levelStep_fast (nx:=s35_x_3) (s35h 1 7 [0]) s35_cfg s35_l_3 rfl (by decide+kernel)
def s35_x_4:=toC256 s35_d_4
def s35_d_5:=s35s 1 [0xff]
theorem s35_l_5:LevelN true s35_T 5 s35_d_5:=levelStep_fast (nx:=s35_x_4) (s35h 7 7 [0x24d9b]) s35_cfg s35_l_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L:LowN true s35_R s35_T 6:=lowSearch s35_B s35_l_5 (by decide+kernel)

def stop_T:Nat:=0xddcc55f0ffcca000
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,12,13),(1,16,18),(2,9,13),(3,5,13),(4,2,18),(5,4,36)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0x300000003000,3,[0,5],false):=mkSlice (w:=12) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0xcc000000cc00,4,[2,5,0],false):=mkSlice (w:=10) stop_B s26_B s26_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0x808000008080,3,[3,5],false):=mkSlice (w:=7) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0xaa00aa00000000,3,[1,2,4],false):=mkSlice (w:=33) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0x50005000500050,3,[1,5,4],false):=mkSlice (w:=4) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0xf000f000f000f000,6,[4,1,0,5],false):=mkSlice (w:=12) stop_B s15_B s15_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0x5555555555555555,6,[5,4,3,1,2],false):=mkSlice (w:=0) stop_B s35_B s35_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[1,2,5,4],false):=mkSlice (w:=1) stop_B s34_B s34_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0xcccc00000000,3,[2,3,0],false):=mkSlice (w:=34) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0xf0f0f0f000000000,5,[0,3,4,1],true):=mkSlice (w:=36) stop_B s17_B s17_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0xffffffff00000000,6,[1,4,2,3,0],false):=mkSlice (w:=32) stop_B s30_B s30_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0xcccc0000cccc,7,[2,5,3,0],false):=mkSlice (w:=2) stop_B s21_B s21_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0x5555555500000000,4,[3,1,2,4],false):=mkSlice (w:=32) stop_B s33_B s33_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,6,[4,1,3,5,0],false):=mkSlice (w:=0) stop_B s32_B s32_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0xf000f000f000f00,4,[4,1,5,0],false):=mkSlice (w:=8) stop_B s31_B s31_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0xc0000000c000,3,[0,5],false):=mkSlice (w:=14) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0x55005500000000,3,[1,2,4],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[1,4,2,3,5],false):=mkSlice (w:=1) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0x333300003333,7,[2,5,3,0],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0xa0a0a0a000000000,3,[3,4,1],true):=mkSlice (w:=37) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[1,4,3,5,0],false):=mkSlice (w:=4) stop_B s19_B s19_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0x3333333333333333,9,[2,3,4,5,0],false):=mkSlice (w:=0) stop_B s27_B s27_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0x300030003000300,3,[4,5,0],false):=mkSlice (w:=8) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[4,1,2,5,0],false):=mkSlice (w:=8) stop_B s29_B s29_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0xa000a000a000a0,3,[1,5,4],false):=mkSlice (w:=5) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0x1111111111111111,4,[3,5,2,4],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0x222200002222,4,[2,3,5],false):=mkSlice (w:=1) stop_B s20_B s20_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0x2222222222222222,6,[2,3,4,5],false):=mkSlice (w:=1) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0xc000c000c000c000,4,[4,0,5],false):=mkSlice (w:=14) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_29:SliceProp true stop_R stop_T (0x1010101010101010,3,[3,5,4],false):=mkSlice (w:=4) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_30:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,6,[1,4,3,5],false):=mkSlice (w:=5) stop_B s16_B s16_L (by decide+kernel)
theorem stop_s_31:SliceProp true stop_R stop_T (0x333300000000,3,[2,3,0],false):=mkSlice (w:=32) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_32:SliceProp true stop_R stop_T (0x3333333300000000,4,[2,3,4,0],false):=mkSlice (w:=32) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_33:SliceProp true stop_R stop_T (0x3c3c3c3c3c3c3c3c,10,[4,1,3,5,0],false):=mkSliceEq (w:=0) (vi:=1) (vj:=2) (ng:=true) stop_B s13_B s13_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x300000003000,3,[0,5],false),(0xcc000000cc00,4,[2,5,0],false),(0x808000008080,3,[3,5],false),(0xaa00aa00000000,3,[1,2,4],false),(0x50005000500050,3,[1,5,4],false),(0xf000f000f000f000,6,[4,1,0,5],false),(0x5555555555555555,6,[5,4,3,1,2],false),(0xaa00aa00aa00aa,4,[1,2,5,4],false),(0xcccc00000000,3,[2,3,0],false),(0xf0f0f0f000000000,5,[0,3,4,1],true),(0xffffffff00000000,6,[1,4,2,3,0],false),(0xcccc0000cccc,7,[2,5,3,0],false),(0x5555555500000000,4,[3,1,2,4],false),(0xf0f0f0f0f0f0f0f,6,[4,1,3,5,0],false),(0xf000f000f000f00,4,[4,1,5,0],false),(0xc0000000c000,3,[0,5],false),(0x55005500000000,3,[1,2,4],false),(0xaaaaaaaaaaaaaaaa,8,[1,4,2,3,5],false),(0x333300003333,7,[2,5,3,0],false),(0xa0a0a0a000000000,3,[3,4,1],true),(0xf0f0f0f0f0f0f0f0,9,[1,4,3,5,0],false),(0x3333333333333333,9,[2,3,4,5,0],false),(0x300030003000300,3,[4,5,0],false),(0xff00ff00ff00ff00,7,[4,1,2,5,0],false),(0xa000a000a000a0,3,[1,5,4],false),(0x1111111111111111,4,[3,5,2,4],false),(0x222200002222,4,[2,3,5],false),(0x2222222222222222,6,[2,3,4,5],false),(0xc000c000c000c000,4,[4,0,5],false),(0x1010101010101010,3,[3,5,4],false),(0xa0a0a0a0a0a0a0a0,6,[1,4,3,5],false),(0x333300000000,3,[2,3,0],false),(0x3333333300000000,4,[2,3,4,0],false),(0x3c3c3c3c3c3c3c3c,10,[4,1,3,5,0],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact stop_s_0
 · exact stop_s_1
 · exact stop_s_2
 · exact stop_s_3
 · exact stop_s_4
 · exact stop_s_5
 · exact stop_s_6
 · exact stop_s_7
 · exact stop_s_8
 · exact stop_s_9
 · exact stop_s_10
 · exact stop_s_11
 · exact stop_s_12
 · exact stop_s_13
 · exact stop_s_14
 · exact stop_s_15
 · exact stop_s_16
 · exact stop_s_17
 · exact stop_s_18
 · exact stop_s_19
 · exact stop_s_20
 · exact stop_s_21
 · exact stop_s_22
 · exact stop_s_23
 · exact stop_s_24
 · exact stop_s_25
 · exact stop_s_26
 · exact stop_s_27
 · exact stop_s_28
 · exact stop_s_29
 · exact stop_s_30
 · exact stop_s_31
 · exact stop_s_32
 · exact stop_s_33
def stop_C:=uC [0x620828c391120f22204820c888490c420b08021220e444610890c510b113187416026208848098c411210422412231082c6188310291102222630882c8388890390608220c4184442406210590391109318841604061c8580b01e0380680988220b10721630842c4108580c1882160280480800e018028040060080080032,0x4a90721118a22441045064c411058c38c421401718442a0608308b84a8c421421418542a05885c61d0a84a90621108320e42240845441c839088ca90421419720442a22e118218c2c62c828c291109520842831030882c83020d088c9883a0b10720c42222e41884461c890ca90221520d22232e41085041c890c408220b21,0x83c41d088ca10421418622a22e11c218c2c2008590b8c2a1109218842422630884825c83d0a8c4041a14032504120218c2c61c8310a10a0c421409720c42a30e410850628828c290421420418642a1263108486208a14004888630b09620842860032a120c5483081d08907103a1118420442a41010685061c621059079171e,0x20c08342832a40e8546108190a84d8c804831520f22a0686188190a80d8ca04831518a08342830e45085c6210a0c291420c22841843485c61d0a04110b11420d42242830e85026c6482418a907841a1111718742830a31085061c8a90a0c221518422a42e3088546148a8c510930218409062a30830c8546288a10b8c321520,0xa0c2a1521718a4284184088542406210908b0c2a1518720a428122310848c588302298888a0c2a1420820c42830a41485081083d0a98104b8c931519420442a42830a84444c61d090cb10221511720c42806c4546110a8ca903a1120d08342232820e8502546290a10611520d10742220e45081c8a8cb903a151d,0x2588350890691711720c41a07064c41d090c40c221220f08342841e45083c8210a14c8c5041b1408322841841e854c0861024d8a94108984730b11520740c40c45446c6484418a08b907a1421418642a32c41085081c8a18b8c28c231520720842830e3148502548310a04a907a1402a05020c45c8318898a8419073111e,0x7cc5c6144418a04188b8c8314308185110628504110218c2ca6461c4418a08c8c20483151980951106282083108482646504418a01e083195110628074640411090c3907a1420a08342833612c220c5064c4110908a0c3a14083197110628124126218c2c61c6190a90390621418518442a41445061c621090c29062141b,0x30211518462a30e328220c50208868c20ca84831511528218462a232308126c54c1c6544418a04c88b8c931409520c42a106328220c5061083d0a84188b8c931409520f42a13232c220c5025ca086118a9060c321518420c42a61442811ac4461c83d0a8c290621520c18742a23630e310c5023824c4318588c8ca04831518,0xc086106498a9c108c8ca04841521b19709062a30832e120c5483c8390890d9410c231529808a20d622504524308c5420c6404418a1890c4041b1419920720c622504520308c54c006146418a80d9480c2315187236236320220c5061c45c6418a144041906b1109b18409062a22a12e308c5446065481d888c384a8c431416,0x11930218409082a60c22a308c54c484546118a98808a8c231501f31011518482a30c32e120c54e5c6144546120a8c288a8c231538211918409082a32812a220c50454a486118a907045107b1108319211062841c10641ec4420c6584418a04f8c808a84841521720e08d62232e12a220c50c086106418a8c290721114,0x21b18719062823a30812e321054e0861025c6420a8cb8cb04831504032e32a120c54e0846461024e0a90a106846b1111529018462a504232520309054464a406118a98318108a8c241511501b29018482a23260430812705465c2584418a0c584d8c804841511918419062a30e2363202210504646106498a9068c2a1114,0xe6c6546502420a8c28c808831408311b19211082820413632012105462c26c6482420a80288d8c908842130231009719282a62012e324c5426cc0861024e0a9c104d8c904841500511b19011084272e30a504309054614a086118a8c30ca84831530019719509082a30e12e320c5424865c4418a0c39490c431412,0x30a328220c5086025c6418a9858c28c831518b23c32432e120c5461c6404418a04b90b8c831538209b21719082a13642e320c54e0825c26c85c6428a88c84d8c2049c1509709b21719082a33432e22a12105426c61024d8a88f18b8c28c241501c31718518482a70032a3281210546546502418a8c388b8c931413,0x30812e320c5461c46c6484420a04188d8c808841403]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[13,15,18,19,22,23,24,25,26,27,28,29,30,31,36,37,38,39,40,42,44,46,50,51,54,55,56,58,59,60,62,63],[0,1,2,3,4,5,6,7,8,9,10,11,12,14,16,17,20,21,32,33,34,35,41,43,45,47,48,49,52,53,57,61])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[0x2000,0x8000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x100000000000,0x400000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x10000,0x20000,0x100000,0x200000,0x100000000,0x200000000,0x400000000,0x800000000,0x20000000000,0x80000000000,0x200000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x200000000000000,0x2000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 357 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (696,11) else (650,11)) else (bif bt v 10 then (544,11) else (526,11))) else (bif bt v 9 then (204,10) else (134,10))) else (bif bt v 8 then (bif bt v 9 then (78,10) else (73,10)) else (bif bt v 9 then (72,10) else (65,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (63,10) else (48,10)) else (142,9)) else (bif bt v 8 then (105,9) else (104,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (96,9) else (94,9)) else (bif bt v 8 then (91,9) else (90,9))) else (bif bt v 7 then (bif bt v 8 then (75,9) else (70,9)) else (bif bt v 8 then (62,9) else (61,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (60,9) else (47,9)) else (bif bt v 8 then (46,9) else (45,9))) else (bif bt v 7 then (bif bt v 8 then (44,9) else (42,9)) else (bif bt v 8 then (41,9) else (39,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (38,9) else (37,9)) else (bif bt v 8 then (34,9) else (33,9))) else (bif bt v 7 then (bif bt v 8 then (32,9) else (29,9)) else (bif bt v 8 then (27,9) else (25,9)))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (24,9) else (23,9)) else (65540,8)) else (bif bt v 7 then (36,8) else (28,8))) else (bif bt v 6 then (bif bt v 7 then (19,8) else (18,8)) else (bif bt v 7 then (17,8) else (16,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (14,8) else (3,8)) else (65538,7)) else (bif bt v 6 then (31,7) else (30,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (26,7) else (21,7)) else (bif bt v 6 then (20,7) else (15,7))) else (bif bt v 5 then (bif bt v 6 then (13,7) else (12,7)) else (bif bt v 6 then (11,7) else (10,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (8,7) else (6,7)) else (bif bt v 6 then (5,7) else (4,7))) else (bif bt v 5 then (65544,6) else (65539,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (9,6) else (7,6)) else (65542,5)) else (bif bt v 4 then (65541,5) else (65537,5))) else (bif bt v 3 then (65536,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65543,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 9
def stoph:=Packed.hints stop_code
def stop_d_4:=stops 3 [0x68cc1152961d28fe1]
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nx:=[]) (stoph 0 360 [0]) stop_cfg (LevelN_nil true stop_T 3) rfl (by decide+kernel)
def stop_x_4:=toC256 stop_d_4
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 357 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nx:=stop_x_4) hs stop_cfg stop_l_4 rfl h
def stopd5_0:=stops 32 [0x19780047cca695547969c4003e1ab654c11f0ca41c116000e4e313ecbad83438f8e211b5486fa3a80cb411f196c0466a7d975b09071f38823d5a51c9e4044683595a3298884d93a1ec4accb2823929f29caa9f08e94ae259e9007ba3c88b038f99c461fe4a2f6230cb4c58fad]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 5 360 [0x5beffb7887]) (by decide+kernel)
def stopd5_1:=stops 32 [0xc0464e70a6728e873961c60f98cf7cdd3ce6ab6aaabc9fa591b422b5243a51f1c550465a4ca6d5409928b2aa2c38f869c8e4a79c34c04725749ca18718209d87330fa50b52c2a641b22d445650b33144524f803e32c4e098d49f55db29be691d5530570fe5]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 18 360 [0xbfeff0a8d42b7fdfe56615da97fba52fb14f8]) (by decide+kernel)
def stopd5_2:=stops 20 [0x1a192bb911a0f2467e2105aa67a5c9d2672173b4738bcc3b9363214c27356dab42b27ca3aca08cd4f91ea9074a3e389268d8d723274a5969e2c10f8f]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 6 362 [0xbfc6b7f9542a5]) (by decide+kernel)
def stop_d_5:=(stopd5_0++(stopd5_1++stopd5_2))
theorem stop_l_5:stopL5 stop_d_5:=(LA stopl5_0 (LA stopl5_1 stopl5_2))
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 357 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 32 [0x46a7f61008dbb610ceec0e4e6d3a1f65dec001c7ce610df2dd5f4043dca71cb9c623bb5e7ec438d1fa66b507faef110cbcc8fd31fe9dc8208888fcc27788c32c92bd7ed4c593e803fd3b9a46d991f91a6fa6b0f7]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 66 360 [0x1da42560573e2ec2a59795adf50f5a6e56cfc7f55aecfc7e5ce1f860fdd00acbcf947f9f767b49fc3a50a8871ac67a5fe192da92613bb43af687979f]) (by decide+kernel)
def stopd6_1:=stops 32 [0xe5d2a8233d2653eaa04c949d550e6797d6846dab196826ca39b4a02db6356d2119e825ea5873794057d8cc803668ea418215b823959d483040e63b04dd471c6f3a13e825ebd073796c4d23a445f5557b]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 92 365 [0x12a06db87fef5d83b0ae7d98edd28c068a46df352bc1cdcfd2bc189095e51b091c40d1269d64ed4af5fe219adb895e2b327e956484a2e49562430bb8510140a98dbace6fbe3e2212cbbcef]) (by decide+kernel)
def stopd6_2:=stops 32 [0x980183e757471b333082930848d31b6653d235aed800aeb11865a6487c3d4a589580087cda66c44fa00df4472113b8823d1fba2eeda806cf1ba7758c03676a412772147d801c60f9cd613887afad08db5632d265b68232a0128fe5]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 75 369 [0x55e1d28709438f34aa18943bd6876fe7cb7510e5bacfd03d3f4c30f06cfc7f99aeccac93b30b183888c20d76a83699a81e0e6e7e81e04e20784aaea07a7e81e8e16b8aa5499a8162b31aa9695d]) (by decide+kernel)
def stopd6_3:=stops 32 [0x2c2011f56c6871f1e4237a47a3e942e13e01b94125add48d4fad8233db08047d5b241c7de5a50fa116e96eafb0117a94e39b8abe918a68a013a91e3f621c6cf5e266b58e8ff6eb11865e663d4c7faba906080110fbd]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 70 375 [0x415b78d5f34638fde3b29799ddfe9df788d42a5415b78d53b44ab18d516de54cd19f8ff0b5d9f8fcc5c3f1f99d9d76183f746f88546f8b7f3e10f87e51fe7ddb6d]) (by decide+kernel)
def stopd6_4:=stops 32 [0x96a812aec7520e080038fce48f349f56123d285c27c15c3ee500aaa3c826ea3ae379594d23e9f6dd4830411ac7a11ba90608b0cd5a74582358ea41c1009ad5b68ec747db3a942e13e096ca41a6c21ce5f1b58003939c4d11afd]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 83 385 [0x16cb517c5dedd6d2967840d3b8d231b3bc2b6e6aedaf54b6fcfb7edeedddbe6b9f6f96f2ae7c402a075cf88146fdbd5cd6f59f6f86ec5be759af36dbdd9d47651d8546b18357afb6b7c6a5]) (by decide+kernel)
def stopd6_5:=stops 32 [0xf34e8820e5a60230b54751011cd4f18664475100881fb2bc10e99d5b56cb1bb7558db2b52099d4a1ecc2a609827c8360a14b59962b644e099d49f55d99749645209baba2155e44106e97c1038c1f2e241c10e6a50b84f8034093e5]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 82 394 [0x3033b8e94db0347410c38b0ed0bb8ed084191976031f2ec19193abd440c848619781909018f97684cbc031d200c6cbb13b063a4a0543018c900636432b0a3bb063243671b1b53517c3b2bb]) (by decide+kernel)
def stopd6_6:=stops 32 [0x3a4f53cb3a2023969e20cda60230b54751011cd4f2f53041b2e4475100881fb2bc10e9baba214de44105e97c10187184e38e40010f9d63b889f5e11e6006f843e7523db747d8e4233a952f29ce9d48f20c3dd411ab4411ec7a10ee9e00e8ff5]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 80 402 [0x301aeb5d0a8546a146aeda15161958538e854cad8da3a543596d0aba202150a893b3af141387160a85413870e28be60aa26a51a47e6fbb6f936dbf3edf2cfc7e056674305dbb213159b735d]) (by decide+kernel)
def stopd6_7:=stops 32 [0x2ceb9c11caaeb69820b0e3ed6d1ee593da03a5a3e8467a45b6d04dd475c6f2b2964fa7baf67e9247d08cf48b6da09ba8e38de741647d54119e9329f550264a1ea4872f954591b4f122e8f95c936686408c39c9d6610702353969e0c10fdd]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 73 406 [0x12dfa3dfe97bd1edca4f1ab43c7159b4f0cb52b562a566e9fe153a952ad510a954ff3aa543fca0560352543fdd12a54a163742be689dda5e0a0a8b181cee08d63]) (by decide+kernel)
def stopd6_8:=stops 32 [0x25175549071f1e650466e7ca771d28e1f399326fe8948eedcb323374a59e9d2cdcf31f30119b9c291e912748d3c1277214bd9d262438c1f1ccb964c65e66b3db4c1011979e5bcc2ce67a69a5bed30418b025a4fe7]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 54 420 [0x141ae26b328d283a526dda9ffd53ab67c6a552954ea956abd59872ac6cc38546a53ae96ba56675d2d0c165574a4562c72dfeec7]) (by decide+kernel)
def stopd6_9:=stops 32 [0x820ec7b1890c3020a71c7ce7aca3fc8719beae4fcf31f30119b9c2710d59ee7eab69f5ab4747100b554771c60e1f399e57cc168d4d07c9ee4cab29f62554894113510eea8233726652151f29ddb0e949e6a8233d264beaa4808ff5]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 51 429 [0xdaa761529069ff6ce4c776cf9ddb3e1574b6ddb48373e76e0c3b72bf9d78d0a9dbb3e5b75eb5d8d48b4fccfda15f8edcf9a7e62a948b42a49a4da5]) (by decide+kernel)
def stopd6_10:=stops 32 [0x6dc8136757cbbee10d9deee208367d8891d23b8820d9f6125e911b28bb880440fc9e43ecbaec61dc42c6d9f614ef20b35f5b5bac82093bbdbad641a45a3beba9ada12642a7b6c3b92eb1042a3dc7ece7b842f18e3040ff3]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 36 433 [0x50a95034d720d485e8e0ac5628e92178b63b12568a30a8d4a79a5]) (by decide+kernel)
def stopd6_11:=stops 32 [0xd4e1762021f87f246f74b2e21c78420a7cf784bfb5a3bea70bb1010fc9f92677b5cf0869708419bf80f7301081f49f7085ce5a8d73cc7cc6c6373ca7d21853710114f96e611dc40456e5397798a3d01d1f2bc8a8ad9c2833f694efb3a62f5]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 44 422 [0x960daca441e24d0ddc3a0d94e26836b20dbc8cbc9b75cddc0dc4836f2b5e5eec66dee0d1d763fe6d1d97cbca21be0f1]) (by decide+kernel)
def stopd6_12:=stops 24 [0x1a575379e39e5dcc5673d91abb46110dc97a9dd2b2e51bd66ee739f1beea99ba23ee420adc26e68ffc64477dc54212b087c5fb79dfca2f4673c11aba069dcf16ad5e474565d20f6daf7]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 41 441 [0x50a8165fd5cf9f183d1dbb44dd735f1b4ea0d5c8d3a965e42635c97eb9ae87e48e1d]) (by decide+kernel)
def stop_d_6:=(((stopd6_0++(stopd6_1++stopd6_2))++(stopd6_3++(stopd6_4++stopd6_5)))++((stopd6_6++(stopd6_7++stopd6_8))++((stopd6_9++stopd6_10)++(stopd6_11++stopd6_12))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA stopl6_0 (LA stopl6_1 stopl6_2)) (LA stopl6_3 (LA stopl6_4 stopl6_5))) (LA (LA stopl6_6 (LA stopl6_7 stopl6_8)) (LA (LA stopl6_9 stopl6_10) (LA stopl6_11 stopl6_12))))
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 357 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 32 [0x1650468fed8427f60011eed8727b2357fb08047ddb001c7cf6f7e117f589f823dd20e5ecb73f94e7792435110e3432d323599082085fe01be98927d88998020d2364cff]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 421 360 [0x71d8b29df940de96d89143bd8bd62a219bd9ba54d88dec0dbeffb0a85e0a9d4efcd7d88622cb42f1bfbed1d7ea14465bc6891537ec6a13d16ca4a60d4c6f1eb2a3731b165b3da69ba41723d4566a588b28287d120c12eb28e87ff7e52ea63bc23f4dc0fec1c30496513d373270546a182255df0f7d808bd8646ce5969763d76d,0x8a42144a85610212ce7ccf0b4c1c4cb46a205af6cf11a946a92e7711fd89386c9665aada79849708623ab7b8e5128623937bb73755ffed0c27884d947915f0e6e6c3d7c2a55679f9bfabd821851e0361884433de7b489e28ee9478dfde0911cb66e8147c87c7b46e4f0ea40615b9bfb28271d45b293b8dca1c49e5ffd29b1f8a,0x9dc1618adde0cb04cb7a1545ce6784d0b565b966ee6788a17382a0d5d0aa446112863b676c2aa53958a0640b0285228a0404edc20ce196d59b5a5]) (by decide+kernel)
def stopd7_1:=stops 32 [0x9ba8e38de742fafdaa93ebef4237d58cf412f52439bca0abebf696493d24d5f5fb56f009f422fe410427e09771cbd9c4244fd351124b1ffa27d047dc01a1c7cf6113f04bb8eb8fb]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 470 392 [0x37f6150ebb9a103842d1d11a8952033a089a2a58630ea02474090b3b54550ddff68fe2865b8c1a8287e2e75b88245ce12a87e3d949915156b4a5bc478bbec10496d360a0e27542deffbf441398db4277c4a8bd5a1515251b0804457470456211adc125a2f88af040f2c53e66e52d25788de09c756c56827fb796af4432b702cb,0x48040abd577f4c84d1366c6efc310796cc6bad207bbf50f9669c2a8677e5168aa623ac5426215aefc4271dda66c6efc13b3fd533bf4acd426892c24b5dfd3092c2b7efc31d4efbf0d8c28b19b56f14288b9a129bd4290ace2ba150ac080950a737f2a0a83e153520c2ba08402ee03d01a2a10a3d04ee2028830507364fbe3eb3,0x13cd8e67646ee54c55b2566a0908a383b47da854c16add4488ec0add56d0f299b771d0e6ed56c6ee40df410a2c6189d62919d391525de894314fc22850a8e4c021520c8]) (by decide+kernel)
def stopd7_2:=stops 32 [0x333083042fd0101aeba34c6c0149922066a8017abf42444688f00808dba7f2a402deb087f08419ff84fe20233f3cbf984106086106cecddce55ea092d67720c10395edf7a11beac0070fbd]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 366 427 [0x6da441b59a665604e8afe0220d7ca6d8938972cee082f1a26d81b597453e65aac4423a7d064734d50d4ffbc1b591b629381b4910a71c1b39574c76ada9781b2910a71c1b19b61b6c734e276676108128eea09fce365db8a3e2ef06c241af914196e75aa5b3fc7c6989b3772ad80ad500e8d8743b2ab8a204e1b781ae9770a21,0x1c191effa7b01f606c1c0906fe59c1be967aebbdfa41606f64d837920b08cc6e80ef63bc20360b7d01bb90e4e7eabe106e67d9ff7f2c441ba910bbfec1b995031ba1020db4a044b33c3043116c1096912c20dc482c3fb9f9bfa2c5ed06de4f6246c453425e71add1028813d883170804bee9b2d07143f067aac6011af873776d,0x73241cb9360e54a101c0e249b839326c9b3838724b6115072371fc1c896629de3f8b071e4140e148fa2409c1071a41c59071241c39070a5984a6f7dff440d83fa04]) (by decide+kernel)
def stopd7_3:=stops 32 [0x97a801cde4d5c42ca8e88d6046fa414d8433d6d618097a801cbe5b1a47d7de846fab19e825ea0073796c9105b9fa00a74ea697144929bca3c4d118f131c6c7465a666600fd]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 473 448 [0xaf20fc31d80eb4a6b90c36f502701d5901d491d81c984939ec2430891d1bd881883a736f6780839320e44fb0ea9e3707325980b39bbeffb45f03a520e8c83993efbe953633c071a477a2de068041d1936ef553038b26e99e8a7b3e60e84dbd088be1f66c1cb92a83f8839f20cf45f7b5afb0732416039d20e6c9bf88dde6e8ee,0x3c83cd36f0796487c08d7c3070206a76884da2980792439b9b0e0ef483b3285a0ebcb3cfcdd03c73ec124e1b975a089a2101dc943ef3d8236a86885d078a41e194531b83c120eaca4471d80edca378f827b052354b4075a4c9c2b737077e41de940eec83b936f076e77341da91f60ecc8271d01d5907624e1c6e8a635f7abf83,0x981f6901f297407ae4c3c20fc4881f7907da419a101f0901f59b7a07aa565c841e79077646f9d44fb276be6165c20fa48df1107be6de0f4cacb81e7918e8099bc1f3907ca59e0f34fb079a41dc98e95607c6419c1f0907be5ddbc1ee907b6517ccfb71026df83d920f5c83d520f4c9c7841e59f60f2c83b736e9366783d1220f,0x6420095532678ef30d3ad0418e0ed03fb24fe933c134d3ed4526403ff2efb73b3207fa503fb242e07f24b783b52208dbb82c30cdcef55303f93ead9841fa907e6407a241df90e154f3c0cf6621663607c25d83f728be3becf0e8c6c0fa483d12ade0f7cb1199e083f120ef4bbd88ccf07ea41f7940f9cba0f64fd68083f321e,0x107fa63a7dd08]) (by decide+kernel)
def stopd7_4:=stops 32 [0x3c37d5cc833cbef4237d58219eba3cbf44106daf04186ea81a4c4fa41821841b3b37528584fb654b54095767520c10399e4237d20c10cf413751cbe4d4464965f5f7a11beac0170fbd]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 408 427 [0x40b243e01c3926b00e4c8e880415280812499c00e148039122d78420b9082a407fa41e69493ad1c43793a6903c0f34aed8209908227bfec2079081a431d840b2102480fec83cb22296e35f5bfb1bf274cd7ccf07967d87360e0cf7fd840727b114ce62ed09df112f89b5033bc0ad50c6787361e7eef28cf04e27d82029770a21,0x4bb54c0866442978086e50288e10d4bb08264201907ba41e290de10cc842d21044840120f6c83c3210c4842f2109ca081e41e09a6042d282159085252a1906f420c76820698e218109c882129084652db9028418ecff8102c83d933f9ff437f6e1084841f27fcff841b210648840920f5cc7c1bfb70e6fbebd080e4dfd841720,0x43f21144b2f832b0d307f162fe113c860b087a4222948cac113497fdd0ff951812f190844b2083020d94db26633838f22e584db027021f90224933e274422396619184111481064a6d821e97410bc64205dc088644206ff8105c83e729fbfe0a0df1effdff1082a41f29f781be3843f210f494c30217942938087650288e10e,0x120413889af19d0c1089e42269088e46be1c422b900722422a90226908a642259055382114c82c5e3]) (by decide+kernel)
def stopd7_5:=stops 32 [0x1c08fe54982b7efe3fbdf845fd620e9fefa3f823dd071cbdef63f844fc11eeba8e5ee531fdd6a64c6476a09118e88f636ebf422dd5928b1e2c7b4a945853ebef4237d58419ef800fd]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 233 550 [0x693eb3fbfec2349a8d370d084592115481c442d42c119cbb08ca446d86d0ecf62b546fb0e2118cc26af999e351a1184cfcdfd08c249add8d08be4f60cc5fce090887c7084c1045d2a0648d8f8e0ca7ba086209a2de0f8e145c2ee045b202091a213ec7b0c12989f6100a2f9b0bad08b242a90712ba710810dc1f99e983ffae86,0x30413893e3841101c3697a6c53821a0079ef23e81358874701c9697a27c9fc31081770422b904040229908d64039adb3f7784]) (by decide+kernel)
def stopd7_6:=stops 32 [0x3833fb663bade490eb532637d5811ae9529f5f7a11beac20cf5d786fab9906797de846fab0433d74797e8820db5e0830ceb00836d40d2627d20c10c20d40bb2ba906080c38f9e424a6ff]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 278 566 [0x1f4c49c48154e137410a3aa562a0a4cca957c3a8556a09a7040a0b3add4a08a560c5fc0a0b1ad556a92938a0856aa55d2ea766012b3673aabab01843988271aa15dcfa81b0945464557cc7574124e2102ee201409c2820141504e20a8293e82a577233de086218fc2402ec30410ca61201765514e1554fea30a96304e47c41b0,0x14e0a042a5c64ee145dc104e081d4102a88254aee207df44185dc2888570860a4cca1a4aa45f12a0ba7108119883]) (by decide+kernel)
def stopd7_7:=stops 32 [0x8b5bc11ee5872f7c5869015fe355eee17d08cfc8b6de097b961cded014fe119f825eebb8e57b08cf48b6fa097a921cde4b1c468454493e9d2bb9e57cc2ee58915f7891c38e14ff199dd2b7f]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 385 406 [0x96a45012bcc7456e961294ab13fc095a6dc094251ec0cb09664096242579404ad2e1a04ab2127cba0221d15cb109567d09524094e4252909465d0250974d093e405dc46c4024e9745c43103c5fd73c7520c403c14bc35dd40f04a98613c13d7430431081409c57a2da56022af044f404108224020aca8114182e8893c113d01,0x308db961a7f097642639098a49e4f4250b3a084214d9bb8ea0e76c9e95e0986542c5660852f419c905a5589ea0e48484180cdc86209ee898e1084c1204bf212f4a025d966d025c9093e5d011987096657f4f58fa12c4a8e12bcafc55db84ad2a58825b9427c63d420d30e4fa613e3d309f6e04b321c52c254956a59f18f42589,0x9b2413884258920702f52cb904d7296e27efe12fc84d52134c812bc8819e92880e123828425e9742689099e52cc4f4f84cd2196c2659099252095a4106764a16183f]) (by decide+kernel)
def stopd7_8:=stops 32 [0xf092aa7fdc119f9d29dc40467e797f30bb99e493910ff698419b9821841b3b316962ceddce55ea0b8f577b4c20cdcc104871f3da0a115fe343fa0a494fbdf845fd627f690411680ef]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 333 612 [0xc7d4b72b209da6984eb25bcfe13a4d3b706a191f05af972588cc0dcb6e8089b8908082d7cb87044112f9898cbc95ec070c56acc273909ca5f9c4f09c64becc270909be72a5f317536727bf8c0189fe88620c423f381e63623dc1884270909aa51522c0f46fea3cde884df204dd2134c8136c8214fcc0f23bc022102413dd3d01,0x9109e65584eb2afe770da51b610084f9213dc8871984df35f413e484f1293bc0847426e909ee409d2551c09c4136c9cc30278974427a97477f09b2410224f236c06804a31fde97f4d5ba588e9f413ccc70a0bde13c4a8072fc568ff4ad7e4745267fa757e031c27792938cb2fe9c70cb615061fe18861b11d022eafc4ff0a8db,0x45ccd2c101108c809e65ccc2bd0454c27d90397c27d]) (by decide+kernel)
def stopd7_9:=stops 32 [0x12ba72ba13931fdefc22feb1527f2b868993fd50246a52ee397b483f550467e4ca7f5409928bb8e38def42a47f08cfc13771c71bde84cd1ff530b96176c98cfccd67ab18fda3120840fbf]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 332 624 [0x2879740a1a529c91a02142c80873ed0a1269a7577a0af0a0a503423850922ad0b4285902839102849046cb0503239f9135d10a0e406dd1b56b968985052140c8abdf2c0fb4c3abf5d38eaf574edd5f2c13b2c50fb2ca4d9afc303a4140481cbe8a213e484ff22fc0e828709fa44c704b87a01e2b5f2f2c04acc3d7c13315f8eb,0xddc7516c29495e72bdd2c81a149cafe676058146c851d2bce57be58f4c9cbf851322ac140abc42d32b19fbde0828898eac0a3640a4a46dba595e148cab6cb0a71d8b0a325cfc89a6868e3052136c28f9662365828e9028b973f019788e3050f2146c89d0c49892d5e146485172bee46d3331a3a3e082869b757bff028990a224,0x25abdd2c828290a5645fa7658afc50fa09d52c4850147ca4395e263633757dff87d72dd2cafd6052327da63e52e1dc9f2caf14e274b23230a115e5b7431084d64]) (by decide+kernel)
def stopd7_10:=stops 32 [0x1a214827b3a5737f92fd3dee53fac4106f6f04186e6eb6284241c7c7b2e5931969820233f3cbf985dccf388d1fa9fed30433b316962cea05cbb3bda6081c70f9eed16810ff]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 290 662 [0x335d047edd113652a657a4cc656f2a62b2fa3f6e8ad66b78fa29a035159afc0e8a5528bf45661c6be151a81d156a2e597a8631d1528d5112a08315187ce89699ec5f81116cb1ce57bf5a1342fb22e28fb01b1fde4728c4d95afe5a757e47a65b159635cbfa616c562bfa67fabb78f96996f0be11301133f50eb969453a34287d,0x1085a91c611258e9aae1d9a28a0c806418549eac82bfba5a11d5a4fe4758db20afe6969a7d2dc34612d2edd00db8cff09652e32aa1025633c12cebcda4ee285541268d9a839b5f8c13b8fbc846b920610afbe6ab6b8552a23e0d26b055f4c3544798]) (by decide+kernel)
def stopd7_11:=stops 32 [0x3a95de432eafb720dddf6e201325dec858d3a74e953a3048287b23a14e7d777f55b5777b796d777b75ad77e74127527c8347369cc8244b3d9020c1008e53e777f9e89eed106d6d8931c40ffb]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 234 686 [0x62ffe5b24f23f300c70c482b79411d0810c7629c2570802b19762414e38272da018e056d215acc70a6202b49571c418802b3910056721594856522105672159492f8405632ec418810c562b0c4096ddd0d826ce470cb62ac63bb44bf806d8248f1176b741176b75ee3e3218306a4b0f82727fb784f203e4f49afcadc3f2c43e5,0x1890579231c1396d082ba9495882bb9298c3b0aee44142ac2bb904a30c18ec2bb9765b15fff0405752215cc96c5]) (by decide+kernel)
def stopd7_12:=stops 32 [0x245233d5b4ff30a76298afb308fefebd13bda20d9dd126cebc83777f52fc1275a23d0efb94fe710418eb628424047c71d0804e8f8d25e211d5abb9063edc40264be41a1b504f7]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 283 436 [0xc55e9f14774ddcb1e0cb7ef8e82c190afa63fbd134269941604857b2162c8161ca029a9027894011e4a199043f250d7b60585216248161c85853ae823b9087a42c1942f05812ec754bf5dd8db97eb8e8620afe4335c2bf902be9415ecdb167dffcd7418ad07ee1dab10b1e0c76add8b1e0c0ae64962560210ec85a6a3822dbb,0x165cba89ef505952ea27973c826c90b2650909ed25cf080d8219cc2c894ed9e0f142427b4973c203694b450b4740a168ebdfbd12b8302c791587c313f1c4444ff78acebc1f4fc70cb675e0fab408133f958a3d95c74031c53e8f64245265613ccab0b1e42c690b124102bb910b0a42bf93334b15847b37fc2c39058f07bd13]) (by decide+kernel)
def stopd7_13:=stops 32 [0x1311d1e10c6fb905ce61d30b5109ddefc22feb3627fdc87f10119f9e5fcc6c47710119f9e3fd2184ee5b9fe20a74185dfc4057fb73bf6a3e9e57f54c5bdac9313b9e57f2405dfb33fb8679c2f7]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 330 714 [0xacd6b5049a49c163879d0a8d5d3c1ebe55c8d4a86eb0e0a49a8dd9bc274472352a516344198235c8d1c5c45a0baafe2860bba895efc99ac5660fca296b87a2a4cf84e882192f35c1382241820825745c3173c10960229dc418a42404762af3bae208152f0d714504e782ee21979ae0860885ad76f5169cc35ed8212bb58bccd7,0x9c52f0d71e6504e20c77b201689bc5ce485aebba2510eeed774acc62d44d62cd0451e5c26bba2514306bc98ab5de6287476a5fae188a2108284bdd1af8af10736feea0f2361c54fe83c0831fdc1884441436423fb842a35657079ff0526d7682cd9e3d5fc04]) (by decide+kernel)
def stopd7_14:=stops 32 [0x1a99f976cbccd617acfd608087c7dae49a8ef11913b8457d035fdd2ef23a2b25fdf3e11afee5de79d2bb8465e79778808cfcf10478109fc222c308d16a91fa777db846eeb19bee1060fe7]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 358 727 [0x2e29d659a93ab895c170c86085c3250c10b6a5396dd692b8b3d43e0533152fd71059cdd04e225e0b3096b1af1f645b40ce897a0a27012d8b4ceebae6ce1889788105b7735c1d5cd71b14ee078ce17048e362dba216dc85b521525f16b92ad51676616fc816f48a5fafcd99442dc942f9a97eb827059bb35c2dd9173592c24da5,0xcb219cbe78b8eeb0bb2526c705c320ce176cf542ec9faeb8ed602ea98cb05d3246e094c59e4b50bae65fae1754bb44e6cb2ffe8805d328ddb3c2fee885d1205c52171c85c92576304a62cf2d5ea173c85cd3cf170b8e505b92ec617cf0b964b3526db085c93b5d77673a171c855421584b00b8e4c379cb75b05c525253167830,0x4962c305cd2178c85bd24b49cec1d210bc244ee3325f3c5d58851a85cd88b0886d21102177ca41774f3100a0b9642ad02dd939822bdb116121041881d960902d7102e290bb65d9c2edb7da49e2]) (by decide+kernel)
def stopd7_15:=stops 32 [0x8297ad7d2b1fe10b95beb3c15f5c2a5161cebbf7e3feab49be6537c222c46c4fde8111b10ff31410bd207c7f30bc77a9fdefc22feb0934ffbb0fe10833ff0bfae649a7b3a4f7089319fa5f84498c3f88d410faf]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 279 735 [0x710855b05ed2201a0155b085eb281155de821d9c983e9ec47dc7b8414bd271c4ae0b8a42f49010d05e72205c321794807e7f2c403e185f0e4f3735c2b83f2f5897e7e1f9621881390ae3656f8310885219090ae185707f582a7f2c3e0201f44e3a20109789a2050ccd880e082867e868043b3930f45dd3b82173c8615087cb4b,0x27f2feb3a7af9796178493a692e02f89243c339e27fa2cfcf7b9b100d008633094c596161af6c1061638d774413889782ce37c17bc9ae4f047a8504f7410804305dc10c40]) (by decide+kernel)
def stopd7_16:=stops 17 [0xf14227fd45ca6f7fd6bd7f6e5777fd99c227f2ecb79e98d7dd6498ddfc3088d25211066917285d97aff]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 173 761 [0x5353f0fcb10c40159620386c1430ba91de876726523bdf6219fda020cb7f335501c19c264c7a5fa1d9c987b31e4558c6a02cbcf17272c6afd6e78b8a2baf69bf5a58631f266944b854bf5d02dd16548aa5fae1e7f54617e820433d115e5b74310804f8d4ff0256744e5cb195e2fd053f3d111ab3939f9e828b4fd10]) (by decide+kernel)
def stop_d_7:=((((stopd7_0++stopd7_1)++(stopd7_2++stopd7_3))++((stopd7_4++stopd7_5)++(stopd7_6++stopd7_7)))++(((stopd7_8++stopd7_9)++(stopd7_10++stopd7_11))++((stopd7_12++stopd7_13)++(stopd7_14++(stopd7_15++stopd7_16)))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA stopl7_0 stopl7_1) (LA stopl7_2 stopl7_3)) (LA (LA stopl7_4 stopl7_5) (LA stopl7_6 stopl7_7))) (LA (LA (LA stopl7_8 stopl7_9) (LA stopl7_10 stopl7_11)) (LA (LA stopl7_12 stopl7_13) (LA stopl7_14 (LA stopl7_15 stopl7_16)))))
def stop_x_7:=toC256 stop_d_7
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 357 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nx:=stop_x_7) hs stop_cfg stop_l_7 rfl h
def stopd8_0:=stops 32 [0x88b108208480be825d472f2692e2364488b8a265f4222c420821202fe09771cbd9c424400915f5c00692e069b004481710d2600ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 1085 360 [0x593dc7d1284c114dc250c2df334ff46aca28e61ac5232938a136614d9539c5513327128b8538928d8f49655a27185130963366e29cdfc59429f990623c41b0a0e04a63c28910c020fa2330c467277143c229ac12988c642f1739e858f59633d4512d32896604178539c43f884af2029b2bb82c4a702f194e0fe09cf187a293e0,0x883e09963106e6107ee39fa258cdf7e29cdfdd29ef8a77e3ff04cb19bf879e0ecc6b5cd29e1e78e7e880f0e2c0a2aa194c231461e886f61787394518335470942a9b88c5630af40d36337ec52f0aad949dccaad6011655531546c49c4ac644e7a7b42d0413ed052a7946c87d158c2358950a7133c2ca14cbc831e213288f5619,0x5025745531ce21067a63c4acc4132954a731eaace64e2108f3d04e1e6ad6b306234331e23dd043125ff0645686082f0502239c42ff842a293522d0446f05075a91a9dab5ac5ad9b1c4120a17985342fe70de150155b8e144a0952c95ca9ce184dbf1130d3ed44d50d58d62db71a6a9639cb19b5430a7151ce94e0c5403051a1,0x20fa2330c10a219dc1189b35bb7d5c70bf9c8e38e33d0a2507f28c1e041791c61ef3a1fd7fc186e2b550ab4b34eb4f3410c270f56f252d6ad0d709b0da1f9e9ab7819d33098b56f0bf9c2c3ca486d2696397e89410f32a55b205e850847a41a61a81657255b094311e9ade34e74aae040a2955555571a731eee242d35a09c76a,0x729ee30c6b3332b6d8ad467a849a6cf66daa5aa9a9bacdae4d465e81e6c6bdd3c6a30dc616cf34d9b1c41a258cdbbc538c8e1654af1545c531e357812bf6c068946143cb9c7d1f48c2ed02a67a108a7c61888e0b1b2d915a1c1568f145afa33cc346870ca61a0c258cd9b8a737f1650a98e4526d11e08ce6115b35bb42895fc0,0x289cca12684cb19d66a81355902f45082d3d46d68d39c7a326a702058c48aed79855ad3e0c354340613563f9a4d3e67ba9188d5e627395a4c220ca79e896310aa218e6e1aa464c2ad63e65d5a4dd53cd661370d11e2114f3d7410c66e5a0c60bc43918e70a8b7524d3ad46d0de8a179c685fcf185128624add4b34e3537eccee,0x1153abf5128d2ad0c4a1abdac1ae1b01b05aa1ea2aa3136d2b6585fce82c76963f4a15]) (by decide+kernel)
def stopd8_1:=stops 32 [0x11ee4872f6d20a491a2c8bb9fe48e27db4841372085fc9122bec9e3c912682f42de3f84458841042405f411ea187279088b17f04bb8e3057b41c2ea3c77f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 767 538 [0xfc56b3098f044b1b30aa87a8b8d15ab18c55a0c0221cd1e14304518ed6203c3f784149951ce6f05142f36775b3ff837a0a4ca0fee53b1ce87f70dfa0d82955a975d685e21b0487f56325bb8520fc228621154d6205e21bc14ac54e71bf056b3539cb1887a8b29b0a28ac560141cd1e0502eb0a82b119073c7814d63dc5ef0f36,0x59530288d627a8bcef65fd01e502c7204e0a08a308609426ad42185f71f4442289cca3dcd657e403c31c6c2a1e5304a131c5cb5e2975e8cca6b3d2814acc56e39a03a8b56a93bae55dc1473c3c413aa8c99369596cf6e85b250f4152a0834129562acc6670a14cf5e139e1cc16366456ebd54126b5f9073c7b3e548c46af3120,0x3270e2e46fe63c0a464f3d1c2c23dcafde463ca252310afb634e20f4139154095d1f5c4b98f3d0128aa737f28557b3b8844304304c79eba2012a09650a828a45f50a35631b8453887d04104c447a0f014e8484842857420ba886b0842106533d362080a2208254c13d36208428094a6e82188f3d103c1108a67aef3c5c07862f,0x238c4ad036f1bd01469d681342d40312e7dd2b63942b338a8baf970de502d3b71e38c13bb8e34976fc11a5addddd4e5c2ea51a04cc34f7c3bb8fb9c6dbcbaa68a7a82ea132880b718465f5e2525e3470aa6050c4a45d2e6bc449583109139e896309f1814288510affe05045a5da646]) (by decide+kernel)
def stopd8_2:=stops 32 [0x9f459d25920472a77b4841372081c9edefc22feb13fb4821202116bf825dc71c5edad0711a548999c4fef7e117f7bf589690826e41090108b24ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 905 598 [0xa22504fb282739174e20428797459312e19ac87b0850d2530a1659aef8284909f25584e52b4613d12c786d288b0804283966530a0a427b90a0645df0138cacb8311e8218cc26993988111ee8804045388268909827109d5af097223c200992447a26b0280914e4bad7a02a3f820bd972984ff23301f65c099e425e988b0a1cc5,0xf028f90a3a428d90a325f0daf970a2e41878ffc40a26428890a164283914175830f2d73dfa984e132ecc26c9266d67bf02dba9b337f75efdaf97f4968487bff198630f8d7a3592f19e2db261f53104d726de18bb4beb107fe2428d788310295d325c42b10085132827e988b04e92b4e7701e1309aa434031165a7211e9126010,0xdd2c21e2052921484ab258ad7d0a9242a390a8a52bcd609c500e478054322c2a090a7e55eac29e90a76429c966b05372f666a9678b4c14d4a3c2999042989029790296915a0a565ecc2211e0cc57852921e82e8f666a8852721900e029295605232b160433d04290911e9581a10312d70809ba504db212fc84b526d60e80a8bf,0x5672159480fbf71f4c2d78d40ac65585613f72a9bc30b0d1c0abe55855d282ad987714d0053d214bc8130a4a4cec7dc972ac702ac9a76d58155ccb0aaa43eec7e3ab7e1858e10a7f700a6e42959026148c99f863f12e75b7fba0cd67a82a9902a8900a8642a79261534854b32c31a2df78770b52cb43d43c30503b00e159f721,0xcdcad2fba25c2a1d07ff0ade5580548795d88070baae1dc7dc87cb0a8e49ab485afd6813895a87708afd1a60c0a8a4325f58fff4158ca0aae500be9968de912e04154c8fa610888f10ade4a615b481584815ac8ac0aaa560c23cf4441544912e740d08242150ee0427ddd1210a864311e89ac0ad24539f750ee40d47f1062298,0xc8581202e66258139c882d6cfeb234abce6644c57042e160c85812e6602c990b2267f33f4b0b1e42c695715c2c291edc162c8df805892161ca6f34b09ca40b0642c090b0a49a570b0642c091057f215f488555204e3220b9a0e5695982bd90af263e6f60aee5edc2e082b743c475857532c2b995f343b908440a92429990a4e4,0x16bc85ad216ac85a9283785a72616805a52202ad9a613bc8272d9cc89b0f70cb60168c85a120167c880b3a59c2cd909da4a9c49c42f1832d91361ee82ca902ab975f04e920b85992165ca6fd202ca9262160]) (by decide+kernel)
def stopd8_3:=stops 32 [0x3c7fbf78820bfb820c2eed6c2109104104404f443901034f3c39026279a101714f2c19e7f7fa988ff690826e41092fa10692ea764284812d2f7]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 782 728 [0x2ba5437846a63caff36306a55288af1915a7a6a032308fbca268fdebce28bd62a7d4837991858c6d979e2e7bcfb6d81d4480a2462857bda5eea68f0c9ce0a096682a5ec2519d56d8531e0a0dbb6837952548c8d0c9ba1a5b6a68e9c9960a0a548b4152c6128ceaaec29c30506dc6072e1145ada78da196e3243c55187bc6837a,0x157291ce5879e2e220ca67a209cf05c0a8570a2051ac445359e86082f39ddc6732142106210804e6215c47a53d6211f30553690f80b326f4a2e730c1111fbce7304e0a01fc13982229afde7398154a2da3f1098178d1bd20a2a2b354084164068e4f8826537084daac34d36de6855c4fb16882f159ad9395c48d3eba64155b56,0x2288f1149e0c107d12964e2899a14a43175b4fe11e7a08a6e8804a1b9448d0a5618b6da6b03cf410582c094acc23c28aaec068430e3cee096f6100d4428305c57108a86149388315c4339e0b822e333d10204211c7916ce862b82eac156ee12ba3d29eb104b770ae05421060b8eb3994a794cabd1049db2424070e4533a86745,0x3a8064d31a6afe75a539a9651e348355a39350a705bb5ee39eb12867311476d36a088e2d13f7263905569575850ba18d554469a2b7b47cb4adc70635cfbd79ee697e5ef0a35de3632cdc5b982de1ad9636685a8510730a4631991a8d387864930454b9f5d55a5855879316c66b9ccb433a58cdd97853963e16a1a606d4785dc4,0xa310752a0c4134cd058952ac56943ea41b74617e7d3180506]) (by decide+kernel)
def stopd8_4:=stops 32 [0x86fac9451c5854a38b269404459692653fbfde83fbdf845fd627f6882ded785fd7320bdb44990495437045fce93bbfd2fc7f7bf08bfbdfac5ff71de22621e7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 894 436 [0x94ca6d851cf0171046f2101c863d2e5acd36cee06872088109a04065f22b05c79e243ad20d0a506832130cde40be243289405852716103307f30420621202193c88d614204c4034090433f939bab9e21742067d21884819949335867b2186481794867920b3e0c45f20ada4282900cee47d0cea424f917023695fc080a4ab360,0x2a75817dcf302c395a720fd38bee00d267d398067322b866b2199c8195c888047320840b250c82431c9afb768633283439034890d1e4346901163dcf174068b35f0d1240d0e75a033590cce5130cfa5067132c033090caa563c2e15bcd7c283908e2420490c7e69b8693d61a048b5cd4b0458f73c5d02dd0d0e53b84c1358821,0x61f14e6fe2c2ff902c995070a27108351931e2106c1820fa21a84eb0bfa40b22532705a1420434f97450701a7487c358220884e473e028693582730be644270f704f55c10b260d36448794c34c90d2a5050b295e5881433361a6ceb02f99e6058b282e46b0a12425094cb1cc034c9d605f93cc0b12569c2beed61e869727300d,0x113b811ecb308264dab4ee0ba5710d4a75886012ac2ca938b147b586c4799c5844303429e7ac410613d6198c82e1ab486272188ee180c220a1e4035591f65ab804792b0e020892a399dc41341822b5710166c23b9081e44198cab4bfe12b881a7cac1b5a09820421047521034ba18ae0bab107ce0d3a4a7ac435490d4e43529d,0x3dc4670ccf441aec86b9206053cc0b3256dc953461707a1adc9cc035a93606033cc0b2e56dcbd38c2e00d667d47310c11008fe4be4c20b929ff95f584c435893ff0abcb2f86af2202e19ac86672ac580cae206a921a8497d6375860866b2199cab0be1444847d2105484c45ab6030ae0b0dcb17562980c25700d4e4758826ee2,0x2e6b00d9259a653240222608ad0836390d8a50fc2660b848121134841f2106c837322114cf5d04e20509341880d864560b8f3c48ff88b348563a28138ca62992e1b0488b61820fa21890a35e210295d325c42b100866bffe144c82e3dc35e90d76435a921e086bf24b09a1983c10b83dc138d0e1060b806b92cd32990b806bd2,0x6872903ff0906421190c4365996cd5b0d9ef2c666c3106b1a1c08421218]) (by decide+kernel)
def stopd8_5:=stops 8 [0xd6a42e50bb209311a3348217aff]
set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 243 442 [0xb44883589170ae6428c9090a42179166187c8b03719272ce3c0b882dd2619f4a0dc26586df21b749c7b9e2e06db282a03c3135c9dc879f70db24426b8310bd0d16428b90c06fe61e181b5c9304d786d522ea6b980c7dd43d1ecb420d5e4344921e0df4883c36990da25d4e36be5fd25c3e984e12836790d9a499537daf973432,0x1afc86812209a10170c3e5093bc2662b8489210cc884533d740348903479570c1749de00a3e42439086243789a606ef280c3e4584d277984c2bcb40b7436590aea428e90d96437792584d06d52a660da6506bd2313810dda4375950f105c571ee1a34a169c1ba4a10a3661e530dce4372942b81b8c80832d1ec1]) (by decide+kernel)
def stop_d_8:=((stopd8_0++(stopd8_1++stopd8_2))++(stopd8_3++(stopd8_4++stopd8_5)))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA stopl8_0 (LA stopl8_1 stopl8_2)) (LA stopl8_3 (LA stopl8_4 stopl8_5)))
def stop_x_8:=toC256 stop_d_8
def stop_d_9:=stops 17 [0x102c168101b8081001167f04771c7b38090244fe18fa609fdfe807f]
set_option maxHeartbeats 0 in
theorem stop_l_9:LevelN true stop_T 9 stop_d_9:=levelStep_fast (nx:=stop_x_8) (stoph 516 360 [0x2c368756122c53c8b7d8e38e38c4a150dc2d6aacda23da9e7548e5c8c3995ab4467084629e5f638c30e1c1414b47ba2850a8a34f2a1734adbe9b792c99eea30b1f359714bec533f0a3ea7c64ca1514f1463dca1e58503738c2c7cd1428a8e38f9e9e93e4cf46163e6250a96612c6739ce9e8ee129d1c71817d8f9e9e8a648373,0xcb363113567c29dae1b19a0bd069cef375b6347f569580cb260a14e608846d1a3442635aacad373b45471a8f9a141c9a6cf728d1ed8d2c689c434581469a3fab6853e34f7398471855a2668f5b05a32db61a471a2da38d94cf729bcb1c60945432d4c1ad1adfbe6cb69f79ee58c0bacb1894f0c549f166c36d3c3ad23fb91873,0xd6526d36adade8d77b7b6911979cf78d3557353c68a50db49b81ae6e2685a0c3dca303a329fccb1eb0a49a4da65bcd5d43583cd9ac3e35cc6da68af95b8f5cda40660f30fb981c691aba65f106916b0390f72b0988f1e42ed62fd8a23dc2eb26f513ec542d17b577c53c23135c36d16b6d8e611c62556a5ba87320d2c62eb8e8,0x115ea9369469d6a16a2686228368b4bcdbed5e9a40e87911895ca2a8b1f32b269580cece7bc70fe2d2854a82a969ce33acd75976986862f7874b235348c88d]) stop_cfg stop_l_8 rfl (by decide+kernel)
def stop_x_9:=toC256 stop_d_9
def stop_d_10:=stops 1 [0x1ff]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=stop_x_9) (stoph 19 360 [0x8e38e312851458c7bc74f8cb4c59e]) stop_cfg stop_l_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 15982243671203160064
def wit : Circuit := ⟨[⟨.not,[4]⟩,⟨.and,[3,0]⟩,⟨.and,[5,7]⟩,⟨.not,[8]⟩,⟨.and,[4,1]⟩,⟨.and,[2,7]⟩,⟨.and,[6,2]⟩,⟨.or,[12,3]⟩,⟨.or,[4,11]⟩,⟨.and,[13,9]⟩,⟨.or,[14,5]⟩,⟨.or,[15,10]⟩,⟨.and,[16,17]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 36) (p1 := 52) (p2 := 60) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133814__k13

theorem PEqualNP.Outside.V_meta_133814__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982243671203160064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982243671203160064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133814__k13.upper, PEqualNP.Outside.V_meta_133814__k13.lower⟩
