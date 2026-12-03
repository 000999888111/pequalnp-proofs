import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133873__k13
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
def g_bank:=gB [0xffccffccff00ff00555555550000000000ff00ff0000000000ff000000ff0000ffffffffaaaaaaaac0c0c0c0c0c0c0c0ff000000ff000000cccccccc00000000,0x4444444444444444f000f000f000f000ffffccccffffcccca0a0a0a0f0f0f0f000cc00cc000000005555000055550000ff000000ffff000033330000ffff0000,0x3f3f00003f3f0000cccccccc8888888833003300ff00ff0022222222aaaaaaaa888888880000000055005500550055000000cccc0000ccccffff000000000000,0xeeeeeeeeeeeeeeeebbbbaaaabbbbaaaa00ffffff0000000000ff00ff00aa00aa00000000aaaaaaaa0000ff000000ff00ffaaffaaffaaffaaaaaaaaaa00000000,0xfafafafafafafafaff550000ff550000ff330000ffff000000000000ffff000077777777aaaaaaaaffffaaaaffffaaaa3333000033330000a0f0a0f0a0f0a0f0,0x3f003f003f003f0000f000f000f000f0d0d0d0d050505050ffff0000aaaa000000ffffff00aaaaaaff000000ff550000ff00ff0000000000f0f0f0f050505050,0xeeeeeeeeaaaaaaaafffff000fffff0003030303030303030cccc0000000000003300330033003300cccccccc0000ccccfff0fff0fff0fff0cc00cc00cc00cc00,0xcc00cc00cc00cc4444444400000000b0b0b0b0f0f0f0f0cccc0000cccc0000bfbfaaaabfbfaaaa0f0f00000f0f0000ffc0ffc0ffc0ffc05050505050505050,0xffcc0000ff000000c0c0f0f0c0c0f0f04040404040404040c000c000c000c000ffaa0000ffaa0000eaeaeaeaeaeaeaeaaaaa0000ffff0000aaaaeeeeaaaaeeee,0xffffffffff00ff00ffff00ffffff0000aaaa0000aaaa0000aa00aa00aaaaaaaaf0f00000f0f00000bbaabbaabbaabbaacccccccc44444444ffccff00ff00ff00,0xff000000000000ff330000ff330000ffffff00ffffff0055554444555544448888cccc8888ccccfcfcfcfcfcfcfcfcffccccccff00000088cc88cc88cc88cc,0xff55ff00ff55ff00aaff0000aaff0000e0e0e0e0e0e0e0e04c0c4c0c4c0c4c0c0000eeee0000eeee888888888888888800aa00aa00aa00aacccccccccc00cc00,0xa0a0a0a0a0a0a0aff55ff55ff00ff00aaffaaffaaaaaaaaffff000055550000ff00ff00aa00aa00ddddcccc55550000ff33ff33aaaaaaaaffff00ccffff00cc,0xd0d0c0c05050000000cccccc00ccccccf0f0c0c0f0f0c0c0ffffc0c0ffffc0c000c000c000c000c0ffaaaaaaffaaaaaa80c080c080c080c0c0f0c0f0c0f0c0f0,0xffccffccffccffcc0c0c0c0c0c0c0c0c88cc88cc88888888ffff0000ff000000ff00ff00ffaaffaaff33ff00ffffff003300ff00ff00ff00dddd000055550000,0xcc00cccccc00ccccd5c0d5c0d5c0d5c0aaffaaaaaaffaaaaff00c000ff00c000f5f5f0f0f5f5f0f00f000f000f000f000f00ff000f00ff00fff0ff00fff0ff00,0x55ff00ff55550000ffffffff5555000077770000ffff0000babababababababadcdcdcdcdcdcdcdcf0f000f0f0f000f0aa00ff00aa00ff0033ff000033ff0000,0x8c8c8c8c8c8c8c8cff0f0000ff0f0000f0c0f0c0f0c0f0c0a0a0a0a0a0a0a0a0ff00ff00ffffff00cc00cc000000000000aaaaaa0000aaaa0033000000ff0000,0x4444000044440000ff00aa00ff00aa00550000005500000000ffcccc00ffcccc3f00ff003f00ff00c0c0ffc0c0c0ffc0ffff4444ffff44440f0a0f0a0f0a0f0a,0x3333ffffaaaaaaaa77447744ff00ff008080808050505050a000a000a000a000ff003300ff003300aaeeaaeeaaeeaaeeff00cc00ff00cc00eeaaeeaaeeaaeeaa,0xaaaaaaaaaaaaffaaaaaaffffaaaaff550000ff000000ff00ff00aaaaaaaa5555ffff00000000ff55ff5500000000aaaaaaaaffffaaaaff000000ffaaaaaa,0xddccddccddccddcc3f3f2a2a3f3f2a2affc000c0ffc000c0fafaaaaafafaaaaaa2a2a2a2a2a2a2a2c4c4c4c4c4c4c4c4ffffaaaaaaaaaaaa00000000ff00ff00,0xc0c00000c0c000000055000000550000ddddccccddddccccffff5500ffff5500bbbb0000bbbb00005555004455550044a0e0a0e0a0e0a0e0ff3f0000ff3f0000,0xff55000000000000f0a0a0a0f0f0a0a0ffcc00ccff000000a0b0a0b0a0f0a0f00ccc0ccc0ccc0ccc0aaa0aaa0aaa0aaaaaaaffaaaaaaffaa5555550055555500,0xc0f0c0f000f000f0554455445500550033ff33ffaaaaaaaa55555555aaaaaaaaaaff00ffaaaa0000ffffffffaaaa0000ffffffff00aa00aa00aaffff00000000,0xaa000000aaaa0000ff22ff22ffaaffaa00ff00ffaaaaaaaa00cc00cc00880088ffff00ffffff00aa00ff000000aa00008888aaaa0000aaaabbbbaaaaffffaaaa,0x22222222222222225555000000000000ffffff00ff00ff00aa00aa00ff00ff0088cc88cc0000000055ff55ff00000000a0a0f0f0f0f0f0f000ff00ffff00ff00,0x7f3f4c0c7f3f4c0cfff0f0f0fff0f0f0ffafaaaaffafaaaaa0a0f0f0a0a0f0f0f0a0f0a0f0a0f0a055f500f055f500f030f030f030f030f0f030f030f030f030,0xeeeeee00eeeeeebfaabfaabfaabfaa5540554055405540b0f0a0f0b0f0a0f0ff3fcc0cff3fcc0c3f3f0c0c3f3f0c0c3fff0ccc3fff0cccbfbfaeaebfbfaeae,0x3f3fcccc3f3fccccffc0ff00ffc0ff00ffc00000ffc0000055dd00cc55dd00ccaaff88ccaaff88cc00ff00c000ff00c0b0f0b0f0b0f0b0f0ee00eeeeee00eeee,0xeeee0000eeee0000ee00ee00ee00ee004400550044005500ffbbffaaffbbffaaeeaaeeeeeeaaeeeeaaeeeeeeaaeeeeeeff00ccccff00cccc8080aaaa8080aaaa,0xffcc0000ffccffcc0000ffcc00001111000011110000a0f0f0f0a0f0f0f088cccccc88ccccccccff0000ccff000000004444000044444400440044004400,0xffff0000ffff00cc00ff00cc00ff00ffbbaaaaffbbaaaaf0f000c0f0f000c0ffccccccffccccccff00ffccff00ffcc00ff00cc00ff00cc5511000055110000,0x55dd00cc5555000080b080b000f000f07070707070707070a222a222a222a222c444c444c444c444fc00fc00fc00fc00fa00fa00fa00fa00ffffcc00ffffcc00,0xcccccccc004400440055ffff00000000c0d0c0d00050005033223322ffaaffaaff222222ffaaaaaaff555555ffff0000b0b0a0a0f0f0a0a0bb88bb88ff00ff00,0xff330000ff770000aa88aa88aa00aa008888cccc00000000f0f0f0f050500000cccccccc44440000cccccccc0088008833110000ff550000ffddccccff550000,0x22220000aaaa0000ff33ff330000000033cc33ccff00ff00bbbb0000ffff000000ee00ee00aa00aaff110000ff550000ff555555ff000000ff000000ffaa0000,0xffccffccff00ffcc8888888800008888a0a0a0a0f0f0a0a0ffff00ffff00000055ff000055550000aa000000aaaaaaaaaaffffffaaaaaaaa1111000055550000,0xffffffffff00000055550000ffff0000aaaaffff000000000000000055550000ffaaff00ffaaff00ddccddcc55005500ffaa0000ffff0000ffffffffaa00aa00,0xf2f2f2f2f2f2f2f2aa00aa00aa00aa0000cc00cc000000ccaaaa0000000000005500000055550000aaff0000aaaa0000cccccccc00cc00ccf0f0f0f000f000f0,0x2a2a2a2a2a2a2a2a3232323232323232c8c8c8c8c8c8c8c84c4c4c4c4c4c4c4cececececececececb0b0b0b0b0b0b0b0f4f4f4f4f4f4f4f4d0d0d0d0d0d0d0d0,0xfcccfcccfcccfccccf00cf00cf00cf00300030003000300033cc33cc33cc33ccbaaabaaabaaabaaa30c030c030c030c05454545454545454a8a8a8a8a8a8a8a8,0xc4c4c0c0c4c4c0c0f0a0ffaaf0a0ffaa0f0affaa0f0affaac0c4c0c4c0c4c0c4ff505050ff50505000fafafa00fafafaffa0ffa0ffa0ffa0ccfcccfcccfcccfc,0xafafaaaaafafaaaac0ccc0ccc0ccc0ccfff00000fff00000f5f0f5f0f5f0f5f0afaf0000afaf0000fafa0000fafa00000ff00ff00ff00ff0aaa0fff0aaa0fff0,0xd5c0f5f0d5c0f5f0d5c0c0c0d5c0c0c0b3f3a0f0b3f3a0f05f0f4c0c5f0f4c0cdfcfccccdfcfcccccc0ccc0ccc0ccc0c00f0f0f000f0f0f0ff0fff00ff0fff00,0xbfafaaaabfafaaaa4040444440404444ffffeeeeffffeeee00cc0ccc00cc0cccbfaaaaaabfaaaaaac0ffc000c0ffc000aa55ff00aa55ff009999cccc9999cccc,0xf0f04040f0f0404044ff000044ff0000bbff0000bbff000011ff000011ff00001f1f00001f1f00001f001f001f001f00ffe0ffe0ffe0ffe0ffbb0000ffbb0000,0x5f0f00005f0f0000ffffa0f0ffffa0f07733000077330000d0c0d0c0d0c0d0c0f0f00050f0f0005033770000337700003f2a3f2a3f2a3f2aff004400ff004400,0xe0e0f0f0e0e0f0f0d0d0c0c0d0d0c0c0ff33aa22ff33aa2233ff22aa33ff22aa77335500773355005500ddcc5500ddcc1500150015001500f0f0a0f0f0f0a0f0,0x7755330077553300aa88ffccaa88ffcc55440000554400001155000011550000dd55cc00dd55cc001515000015150000d5d5c0c0d5d5c0c0ddccccccddcccccc,0x5555404055554040c0ff0000c0ff00003f0000003f000000ffff00c0ffff00c03fff00003fff0000bfbf0000bfbf0000bf00bf00bf00bf004455000044550000,0xaaaaeeaaaaaaeeaa5555440055554400c0ffc0c0c0ffc0c0c0c000c0c0c000c03f3f3f003f3f3f00ffc0c0c0ffc0c0c0c000ff00c000ff00ff003f00ff003f00,0x3333cccc3333ccccc0f000f0c0f000f055551100555511003f0f00003f0f0000aaee0000aaee0000aaaaffeeaaaaffeebbffaaaabbffaaaaf0f030f0f0f030f0,0x5500000055000000ffaa0000ffaacc88cc88cc88cc88bb00bb00bb00bb000c0ccc0c0c0ccc0cf0c0c0c0f0c0c0c03f000f003f000f00ffc0fff0ffc0fff0,0xeeeeaaaaeeeeaaaaffff3300ffff330055445544554455440000cc000000cc00cc000000cc0000000000c0c00000c0c000ff00aa00ff00aacccc8888cccc8888,0xcecececececececeffffc000ffffc000ffffa000ffffa0003cfc3cfc3cfc3cfc5afa5afa5afa5afacccc00cccccc00cccccccc00cccccc003300ff003300ff00,0x77770000aaaa00000077007700aa00aa77007700aa00aa00ff880000ff5500008a8a8a8a8a8a8a8af300f300f300f300aeaeaeaeaeaeaeaef500f500f500f500,0x3322ffaaffaaffaaccdd00000055000033220000ffaa000033770000ffff0000f0c0c0c0f0f000009999aaaa5555aaaaa0b0a0f0a0f0a0f0f0b0a0a0f0f0a0a0,0x33bb00aaffff00aa33bb0000ffff000033330000ff770000cccccccc0088ccccf0f0f0f0f0500000cccccccccc44000033330000ffbb0000cc88ffaa0000ffaa,0xffa00000fff00000aa88ffccaa00ff00ffccffccff44ff0033113300ff55ff0088cc00cc8888000033223300ffaaff004c0c4c0c00000000ecfcecfca0f0a0f0,0xff440000ff00000022ff22ffaaaaaaaaff22ff22aaaaaaaaff220000ffaa0000ff888888ff00000066666666aaaaaaaaff880000ff00000080cc80ccc0ccc0cc,0x33000000ffff0000ffccccccffff0000d0d0f0f05050f0f055445500550055005511000055550000ffbbaaaaffffaaaa00cc00ccff00ff00ff444444ff000000,0xcccccccc88008800ff22ff22ffaaff22d0d0d0d05050d0d0ff88ff88ff00ff885555aaaaaaaaaaaa88cccccc8888ccccff00000000ff00007777000077ff0000,0xffff000000550000f0f0f0f000500050ffff0000ffaa0000cccccccccc88cc88ffaa000000000000cc88cc880000000044cc44cc00000000eecceeccaa00aa00,0xcc44cc4400000000cceeccee00aa00aa00aa0000ffff0000ffff000000aa000000000000ff550000ffffffffff5500000000ffaaffaaffaaf0a0f0a0f0f0f0f0,0xeeeeccccaaaa0000cccccccc88880000ffaaff0000000000cccccccc440044005f0f5f0f00000000773377330000000000aa00aaffff00aaffff00aa00aa00aa,0xffa0ffa0fff0fff0cccc000088880000cc00cc0088008800ffaa0000ff000000cccccccc8888ccccff55ff00000000005555ffff5500ff004444cccc00000000,0xcccccc00000000ffff00ccffff000000cc000000000000ff44ff44ff00ff00eeee0000aaaa0000ff88ff88ff00ff005f5f00000f0f00005f005f000f000f00,0xff00aa00aa00aa8888888800880088cccc0000cc0000008888888888008800aaaa0000aaff0000a0a0a0a0a0f0a0f0cccccccccc00cccccccccccccc000000,0xaaffaaff00000000ffffffff55005500005500550000000000000000ffaaffaaffffffffffaaffaaffaaffaa0000000022222222aaaa2222ff00ffaaffaaffaa,0xaaaaaaaaffaaffaa5555555555005500ffaaffaaaaaaaaaa0000000000ff0000ffaaffaaff00ff00]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x1818181818181818
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[3,4],[0,1,2,5,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[8,16]
def s0_QM:List Nat:=[1,2,4,32,64,0x80]
def s0_C16:=toC16 s0_t.cuts
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 63 64 65 0xfff s0_PM s0_QM s0_C16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s0s:=Packed.states g_in3 g_bank 10
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 15 [0x1a876a3526148851e0428de033d2a8d0a2c2890a1cb50a141850213f877c2d59]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
def s0_x_2:=toC256 s0_d_2
def s0_d_3:=s0s 12 [0x3501da05280838019e2702320f035e1f016af]
theorem s0_l_3:LevelN true s0_T 3 s0_d_3:=levelStep_fast (nx:=s0_x_2) (s0h 12 3 [0x340d00d]) s0_cfg s0_l_2 rfl (by decide+kernel)
def s0_x_3:=toC256 s0_d_3
def s0_d_4:=s0s 1 [63]
theorem s0_l_4:LevelN true s0_T 4 s0_d_4:=levelStep_fast (nx:=s0_x_3) (s0h 6 3 [0]) s0_cfg s0_l_3 rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 5:=lowSearch s0_B s0_l_4 (by decide+kernel)

def s1_T:Nat:=0x8e8e8e8e8e8e8e8e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[1,2,3,7],[0,4,5,6])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,0x80]
def s1_QM:List Nat:=[1,16,32,64]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 0 15 16 0x1111 0xffff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 10
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [63]
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nx:=[]) (s1h 0 3 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 4:=lowSearch s1_B s1_l_3 (by decide+kernel)

def s2_T:Nat:=0x2e2e2e2e2e2e2e2e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[1,2,3,5],[0,4,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,32]
def s2_QM:List Nat:=[1,16,64,0x80]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 15 16 0x1111 0xffff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 10
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [63]
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nx:=[]) (s2h 0 3 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 3:=lowSearch s2_B s2_l_2 (by decide+kernel)

def s3_T:Nat:=0x8bea8bea8bea8bea
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0x3333333333333333,3,[0,3,2],false):=mkSlice (w:=0) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xff00ff00ff00ff00,3,[2,1,0],true):=mkSlice (w:=8) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_3:SliceProp true s3_R s3_T (0x5555555555555555,5,[1,2,3],false):=mkSlice (w:=0) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0x3333333333333333,3,[0,3,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true),(0x5555555555555555,5,[1,2,3],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
 · exact s3_s_3
def s3_C:=uC [0x11820280c23c40101881081a0310220620c40c4008188090308020620840c20c81881903006008008000f]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[1,3,5,6,7,8,9,11,15],[0,2,4,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,8,32,64,0x80,0x100,0x200,0x800,0x8000]
def s3_QM:List Nat:=[1,4,16,0x400,0x1000,0x2000,0x4000]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 15 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65539,5) else (19,5)) else (bif bt v 4 then (18,5) else (5,5))) else (bif bt v 3 then (65544,4) else (65542,4))) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s3s:=Packed.states g_in4 g_bank 10
def s3h:=Packed.hints s3_code
def s3_d_2:=s3s 3 [0x1994aa07aae307020953e]
theorem s3_l_2:LevelN true s3_T 2 s3_d_2:=levelStep_fast (nx:=[]) (s3h 0 18 [0]) s3_cfg (LevelN_nil true s3_T 1) rfl (by decide+kernel)
def s3_x_2:=toC256 s3_d_2
def s3_d_3:=s3s 10 [0x2e21c16895fcc953286c4579ae30c4aea5952e1d399946104ab9]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=s3_x_2) (s3h 7 18 [0xfb979b9]) s3_cfg s3_l_2 rfl (by decide+kernel)
def s3_x_3:=toC256 s3_d_3
def s3_d_4:=s3s 22 [0x150853e3f710e664f1a27da12a7b9bf259b13ef72363e3bce27bdcd98fdc57cc98352da9d0a6c7ce1b84ccb779f]
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nx:=s3_x_3) (s3h 32 18 [0x25a15e36d2dc2e08d26d8b50350b68317ab]) s3_cfg s3_l_3 rfl (by decide+kernel)
def s3_x_4:=toC256 s3_d_4
def s3_d_5:=s3s 8 [0x5c070661f80ef1806a011f]
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nx:=s3_x_4) (s3h 97 18 [0x557558c221935f0e56ae24644ca387ace862ebf203278f69c9a338860a081fc3466c286910341d2850ec46d3796273b65c5883843d]) s3_cfg s3_l_4 rfl (by decide+kernel)
def s3_x_5:=toC256 s3_d_5
def s3_d_6:=s3s 1 [0x7f]
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nx:=s3_x_5) (s3h 7 18 [0x37768e]) s3_cfg s3_l_5 rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 7:=lowSearch s3_B s3_l_6 (by decide+kernel)

def s4_T:Nat:=0x2c002c002c002c0
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3],false):=mkSlice (w:=1) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[6,7,9],[0,1,2,3,4,5,8,10,11,12,13,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[64,0x80,0x200]
def s4_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 0x1fff 0x2000 0x4002001 0x7fffffffff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in4 g_bank 10
def s4h:=Packed.hints s4_code
def s4_d_5:=s4s 1 [0x7f]
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 4) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 6:=lowSearch s4_B s4_l_5 (by decide+kernel)

def s5_T:Nat:=0x808e808e808e808e
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s5_B s1_B s1_L (by decide+kernel)
theorem s5_s_1:SliceProp true s5_R s5_T (0xcccccccccccccccc,3,[3,2,0],true):=mkSlice (w:=2) s5_B s2_B s2_L (by decide+kernel)
theorem s5_s_2:SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s5_B s2_B s2_L (by decide+kernel)
def s5_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false),(0xcccccccccccccccc,3,[3,2,0],true),(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s5_s_0
 · exact s5_s_1
 · exact s5_s_2
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[1,2,3,7,15],[0,4,5,6,8,9,10,11,12,13,14])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[2,4,8,0x80,0x8000]
def s5_QM:List Nat:=[1,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 3 0x7ff 0x800 0x100200400801 0x7fffffffffffff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (7,3)) else (bif bt v 2 then (1,3) else (0,3))) else (bif bt v 1 then (65544,2) else (65537,2)))
def s5s:=Packed.states g_in4 g_bank 10
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 2 [0x2ae4b88aaa3]
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nx:=[]) (s5h 0 6 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl (by decide+kernel)
def s5_x_2:=toC256 s5_d_2
def s5_d_3:=s5s 8 [0x310ed472ae3b88223f20fc433d1caa8de22328ea8cf]
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nx:=s5_x_2) (s5h 4 6 [0x181c]) s5_cfg s5_l_2 rfl (by decide+kernel)
def s5_x_3:=toC256 s5_d_3
def s5_d_4:=s5s 6 [0x621e3b404033c11902d5f]
theorem s5_l_4:LevelN true s5_T 4 s5_d_4:=levelStep_fast (nx:=s5_x_3) (s5h 11 6 [0x1cba775a31]) s5_cfg s5_l_3 rfl (by decide+kernel)
def s5_x_4:=toC256 s5_d_4
def s5_d_5:=s5s 1 [0x7f]
theorem s5_l_5:LevelN true s5_T 5 s5_d_5:=levelStep_fast (nx:=s5_x_4) (s5h 10 6 [0x1296a4]) s5_cfg s5_l_4 rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 6:=lowSearch s5_B s5_l_5 (by decide+kernel)

def s6_T:Nat:=0xacacacacacacacac
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
def s6_Z:List SliceD:=[]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=fun _ h=>by cases h
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[2,3,5,7],[0,1,4,6])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide+kernel)
def s6_PM:List Nat:=[4,8,32,0x80]
def s6_QM:List Nat:=[1,2,16,64]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 0 15 16 0x1111 0xffff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 10
def s6h:=Packed.hints s6_code
def s6_d_2:=s6s 1 [63]
theorem s6_l_2:LevelN true s6_T 2 s6_d_2:=levelStep_fast (nx:=[]) (s6h 0 3 [0]) s6_cfg (LevelN_nil true s6_T 1) rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 3:=lowSearch s6_B s6_l_2 (by decide+kernel)

def s7_T:Nat:=0x2ca02ca02ca02ca
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s7_B s6_B s6_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0xff00ff00ff00ff,3,[1,0,2],false):=mkSlice (w:=0) s7_B s6_B s6_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xff00ff00ff00ff,3,[1,0,2],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,8,64,0x80,0x200]
def s7_QM:List Nat:=[1,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s7s:=Packed.states g_in4 g_bank 10
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 2 [0x7e1e33dd]
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nx:=[]) (s7h 0 5 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl (by decide+kernel)
def s7_x_3:=toC256 s7_d_3
def s7_d_4:=s7s 1 [0x7f]
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nx:=s7_x_3) (s7h 3 5 [22]) s7_cfg s7_l_3 rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 5:=lowSearch s7_B s7_l_4 (by decide+kernel)

def s8_T:Nat:=0x80ee80ee80ee80ee
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s8_B s1_B s1_L (by decide+kernel)
def s8_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s8_s_0
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[1,2,3,5,6,7,15],[0,4,8,9,10,11,12,13,14])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[2,4,8,32,64,0x80,0x8000]
def s8_QM:List Nat:=[1,16,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in4 g_bank 10
def s8h:=Packed.hints s8_code
def s8_d_4:=s8s 1 [0x7f]
theorem s8_l_4:LevelN true s8_T 4 s8_d_4:=levelStep_fast (nx:=[]) (s8h 0 4 [0]) s8_cfg (LevelN_nil true s8_T 3) rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 5:=lowSearch s8_B s8_l_4 (by decide+kernel)

def s9_T:Nat:=0x88ea88ea88ea88ea
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s9_B s1_B s1_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s9_s_0
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[1,3,5,6,7,11,15],[0,2,4,8,9,10,12,13,14])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[2,8,32,64,0x80,0x800,0x8000]
def s9_QM:List Nat:=[1,4,16,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in4 g_bank 10
def s9h:=Packed.hints s9_code
def s9_d_4:=s9s 1 [0x7f]
theorem s9_l_4:LevelN true s9_T 4 s9_d_4:=levelStep_fast (nx:=[]) (s9h 0 4 [0]) s9_cfg (LevelN_nil true s9_T 3) rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 5:=lowSearch s9_B s9_l_4 (by decide+kernel)

def s10_T:Nat:=0x8b808b808b808b8
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s10_B s2_B s2_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s10_B s6_B s6_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[8,16,32,0x80,0x800]
def s10_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s10s:=Packed.states g_in4 g_bank 10
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 2 [0x5c1e2d5d]
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nx:=[]) (s10h 0 5 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl (by decide+kernel)
def s10_x_3:=toC256 s10_d_3
def s10_d_4:=s10s 1 [0x7f]
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nx:=s10_x_3) (s10h 3 5 [22]) s10_cfg s10_l_3 rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 5:=lowSearch s10_B s10_l_4 (by decide+kernel)

def s11_T:Nat:=0xaea0aea0aea0aea
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
def s11_Z:List SliceD:=[]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=fun _ h=>by cases h
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide+kernel)
def s11_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s11_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s11_C16:=toC16 s11_t.cuts
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 10
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [0x7f]
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nx:=[]) (s11h 0 3 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl (by decide+kernel)
theorem s11_L:LowN true s11_R s11_T 4:=lowSearch s11_B s11_l_3 (by decide+kernel)

def s12_T:Nat:=0xeacaeacaeacaeaca
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide+kernel)
def s12_PM:List Nat:=[2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s12_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in4 g_bank 10
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [0x7f]
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nx:=[]) (s12h 0 3 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 4:=lowSearch s12_B s12_l_3 (by decide+kernel)

def s13_T:Nat:=0x808efa8a808efa8a
def s13_R:List Nat:=[0,1,2,3,4]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,4,12),(4,2,18)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,5,[4,3,2,1],true):=mkSlice (w:=1) s13_B s10_B s10_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0xff00ff00ff00ff00,5,[0,2,1,4],false):=mkSlice (w:=8) s13_B s8_B s8_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0xcc00cc00cc00cc00,4,[0,2,4],false):=mkSlice (w:=10) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_4:SliceProp true s13_R s13_T (0x4444444444444444,5,[2,3,4],false):=mkSlice (w:=2) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_5:SliceProp true s13_R s13_T (0xff00ff00ff00ff,5,[0,1,4,2],false):=mkSlice (w:=0) s13_B s9_B s9_L (by decide+kernel)
theorem s13_s_6:SliceProp true s13_R s13_T (0xffff0000ffff,4,[0,3,2,1],false):=mkSlice (w:=0) s13_B s12_B s12_L (by decide+kernel)
theorem s13_s_7:SliceProp true s13_R s13_T (0x333300003333,3,[3,0,2],false):=mkSlice (w:=0) s13_B s6_B s6_L (by decide+kernel)
theorem s13_s_8:SliceProp true s13_R s13_T (0x3333333333333333,5,[0,3,2,4],false):=mkSlice (w:=0) s13_B s7_B s7_L (by decide+kernel)
theorem s13_s_9:SliceProp true s13_R s13_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s13_B s5_B s5_L (by decide+kernel)
theorem s13_s_10:SliceProp true s13_R s13_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s13_B s4_B s4_L (by decide+kernel)
theorem s13_s_11:SliceProp true s13_R s13_T (0xc0c0c0c0c0c0c0c,3,[0,4,3],false):=mkSlice (w:=2) s13_B s2_B s2_L (by decide+kernel)
theorem s13_s_12:SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,4,[0,1,4,3],false):=mkSlice (w:=0) s13_B s11_B s11_L (by decide+kernel)
theorem s13_s_13:SliceProp true s13_R s13_T (0xaaaa0000aaaa0000,3,[3,2,1],true):=mkSlice (w:=17) s13_B s2_B s2_L (by decide+kernel)
theorem s13_s_14:SliceProp true s13_R s13_T (0xcccccccccccccccc,7,[0,2,3,4],false):=mkSlice (w:=2) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_15:SliceProp true s13_R s13_T (0x2222222222222222,3,[4,2,3],true):=mkSlice (w:=1) s13_B s6_B s6_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xff000000ff0000,4,[0,1,2],false),(0xaaaaaaaaaaaaaaaa,5,[4,3,2,1],true),(0xff00ff00ff00ff00,5,[0,2,1,4],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0x4444444444444444,5,[2,3,4],false),(0xff00ff00ff00ff,5,[0,1,4,2],false),(0xffff0000ffff,4,[0,3,2,1],false),(0x333300003333,3,[3,0,2],false),(0x3333333333333333,5,[0,3,2,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x5555555555555555,6,[1,2,3,4],false),(0xc0c0c0c0c0c0c0c,3,[0,4,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,4,3],false),(0xaaaa0000aaaa0000,3,[3,2,1],true),(0xcccccccccccccccc,7,[0,2,3,4],false),(0x2222222222222222,3,[4,2,3],true)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def s13_C:=uC [0x18910241220a20882824c621050888c220a19310641431642844c6110508310a091188414308428410850811091882141004046188500f18721420a4280708090410421c20e43820c820c410e18721c0346248480c0160280480800e018028040060080080028]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[1,3,7,9,11,12,13,14,15,17,18,19,23,31],[0,2,4,5,6,8,10,16,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[2,8,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x800000,0x80000000]
def s13_QM:List Nat:=[1,4,16,32,64,0x100,0x400,0x10000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s13_C16:=toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 40 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (65540,8) else (65536,8)) else (bif bt v 7 then (69,8) else (68,8))) else (bif bt v 6 then (bif bt v 7 then (67,8) else (66,8)) else (65538,7))) else (bif bt v 5 then (bif bt v 6 then (70,7) else (12,7)) else (65539,6))) else (bif bt v 4 then (bif bt v 5 then (17,6) else (16,6)) else (bif bt v 5 then (15,6) else (14,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (13,6) else (11,6)) else (bif bt v 5 then (7,6) else (6,6))) else (bif bt v 4 then (bif bt v 5 then (5,6) else (3,6)) else (65544,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (10,5) else (9,5)) else (65542,4)) else (bif bt v 3 then (65541,4) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s13s:=Packed.states g_in5 g_bank 10
def s13h:=Packed.hints s13_code
def s13_d_4:=s13s 1 [0x11b54f]
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nx:=[]) (s13h 0 43 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl (by decide+kernel)
def s13_x_4:=toC256 s13_d_4
def s13_d_5:=s13s 28 [0x1d09e3cd07895941bd4bc174b87c3cdd91d4fab30bc114b87c79b50ac47f88dca6e093f71311dc7baaf5daad0aac7fd104badd549214ecdbf45baa71f8f54c447d76a947e3cd078abc8ece5f]
theorem s13_l_5:LevelN true s13_T 5 s13_d_5:=levelStep_fast (nx:=s13_x_4) (s13h 17 43 [0x172fab848eeb4270b375a]) s13_cfg s13_l_4 rfl (by decide+kernel)
def s13_x_5:=toC256 s13_d_5
abbrev s13L6:=LevelN true s13_T 6
theorem s13g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 5 40 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s13_PM s13_QM s13_C16 s13_x_5 Wp hs=true):s13L6 Wp:=levelStep_fast (nx:=s13_x_5) hs s13_cfg s13_l_5 rfl h
def s13d6_0:=s13s 32 [0x74412e7fc4712f049fb8988a21b903dc400ae4fc509d8870e84c84ba12106dc042024e883d53170456e7e47c7621014e456a1d104ba0f54b8988a71c7f]
set_option maxHeartbeats 0 in
theorem s13l6_0:s13L6 s13d6_0:=s13g6 (s13h 212 43 [0x35710810c16509c23ccd27a89467496a10835714841272d147d45b0e09b5466c95a34362814121cc80b6c43667cdfb8c14ac8a6f614ce29a21e30a26d1b1c0ce8cdc77083b4630f774f2995092caad65d4e28cedc9f199dae9e7771cf58d89bfe222a2040f8b722bd3340b283c9cf1e105ac9c77a93cc911579]) (by decide+kernel)
def s13d6_1:=s13s 19 [0x5860de8fc127d60a2bf5f897e89f704b8f3469f78f142b225d7eaf476095fd17e3d6e2bddf23a15dbf]
set_option maxHeartbeats 0 in
theorem s13l6_1:s13L6 s13d6_1:=s13g6 (s13h 169 43 [0x6165661871769ef8b7d2a817d0572bf89cf33174828d11b5ef6dde3778b04c880fd0de0e44dfb5732f840b233e0461c493f68afcffb6e4a7c20a5d5b5f37cb00fdfc42e25fc37fc0101fc594e98ba020bf8816467c07c5d3341767881199d40bb]) (by decide+kernel)
def s13_d_6:=(s13d6_0++s13d6_1)
theorem s13_l_6:s13L6 s13_d_6:=(LA s13l6_0 s13l6_1)
def s13_x_6:=toC256 s13_d_6
def s13_d_7:=s13s 13 [0x40043a012e07a8b8310380a048190e0273f]
set_option maxHeartbeats 0 in
theorem s13_l_7:LevelN true s13_T 7 s13_d_7:=levelStep_fast (nx:=s13_x_6) (s13h 271 43 [0x4aa9602c855e5291b314e3aa4350be50946f9070d08731a62f13e0e2105f5bcbc132aa4e8d52cc56728f60fd391234a8d5eaa33041da9d821ac29e53102a540b38c5e4352cec48045c18138e72c78494e2af5c26631544e71413a8862a2bc68318432b3020c030455e3c10508f1e08f71cf84f308115781c22133321dc4630ac,0x3c4811aaa570b98f88a7646628a23244aa55eac851295724156c099c54]) s13_cfg s13_l_6 rfl (by decide+kernel)
def s13_x_7:=toC256 s13_d_7
def s13_d_8:=s13s 1 [0xff]
theorem s13_l_8:LevelN true s13_T 8 s13_d_8:=levelStep_fast (nx:=s13_x_7) (s13h 12 43 [0x8c118cba8af18eb]) s13_cfg s13_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L:LowN true s13_R s13_T 9:=lowSearch s13_B s13_l_8 (by decide+kernel)

def s14_T:Nat:=0x7a207a207a207a2
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xcccccccccccccccc,5,[0,2,3],false):=mkSlice (w:=2) s14_B s0_B s0_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xcccccccccccccccc,5,[0,2,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,32,0x80,0x100,0x200,0x400]
def s14_QM:List Nat:=[1,4,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in4 g_bank 10
def s14h:=Packed.hints s14_code
def s14_d_5:=s14s 1 [0x7f]
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nx:=[]) (s14h 0 4 [0]) s14_cfg (LevelN_nil true s14_T 4) rfl (by decide+kernel)
theorem s14_L:LowN true s14_R s14_T 6:=lowSearch s14_B s14_l_5 (by decide+kernel)

def s15_T:Nat:=0xaefeaefeaefeaefe
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
def s15_Z:List SliceD:=[]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=fun _ h=>by cases h
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide+kernel)
def s15_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def s15_QM:List Nat:=[1,0x100,0x1000,0x4000]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 0 15 16 0x111111111111 0xffffffffffff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in4 g_bank 10
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 1 [0x7f]
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nx:=[]) (s15h 0 3 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 4:=lowSearch s15_B s15_l_3 (by decide+kernel)

def s16_T:Nat:=0x80bfeeae80bfeeae
def s16_R:List Nat:=[0,1,2,3,4]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,6,14),(4,0,16)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xcccc0000cccc0000,3,[3,2,0],true):=mkSlice (w:=18) s16_B s2_B s2_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0xf000f000f000f000,4,[0,1,4],false):=mkSlice (w:=12) s16_B s1_B s1_L (by decide+kernel)
theorem s16_s_2:SliceProp true s16_R s16_T (0x303030303030303,3,[0,4,3],false):=mkSlice (w:=0) s16_B s2_B s2_L (by decide+kernel)
theorem s16_s_3:SliceProp true s16_R s16_T (0xcccccccccccccccc,5,[4,3,2,0],true):=mkSlice (w:=2) s16_B s10_B s10_L (by decide+kernel)
theorem s16_s_4:SliceProp true s16_R s16_T (0x5050505050505050,5,[1,3,4],false):=mkSlice (w:=4) s16_B s0_B s0_L (by decide+kernel)
theorem s16_s_5:SliceProp true s16_R s16_T (0x55005500550055,3,[4,1,2],false):=mkSlice (w:=0) s16_B s2_B s2_L (by decide+kernel)
theorem s16_s_6:SliceProp true s16_R s16_T (0xff00ff00ff00ff,4,[0,4,1,2],false):=mkSlice (w:=0) s16_B s15_B s15_L (by decide+kernel)
theorem s16_s_7:SliceProp true s16_R s16_T (0x4444444444444444,3,[4,2,3],true):=mkSlice (w:=2) s16_B s6_B s6_L (by decide+kernel)
theorem s16_s_8:SliceProp true s16_R s16_T (0x505050505050505,3,[1,4,3],false):=mkSlice (w:=0) s16_B s2_B s2_L (by decide+kernel)
theorem s16_s_9:SliceProp true s16_R s16_T (0xf0f00000f0f00000,3,[3,1,0],true):=mkSlice (w:=20) s16_B s2_B s2_L (by decide+kernel)
theorem s16_s_10:SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false):=mkSlice (w:=4) s16_B s3_B s3_L (by decide+kernel)
theorem s16_s_11:SliceProp true s16_R s16_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s16_B s14_B s14_L (by decide+kernel)
theorem s16_s_12:SliceProp true s16_R s16_T (0x3030303030303030,3,[0,4,3],false):=mkSlice (w:=4) s16_B s2_B s2_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xcccc0000cccc0000,3,[3,2,0],true),(0xf000f000f000f000,4,[0,1,4],false),(0x303030303030303,3,[0,4,3],false),(0xcccccccccccccccc,5,[4,3,2,0],true),(0x5050505050505050,5,[1,3,4],false),(0x55005500550055,3,[4,1,2],false),(0xff00ff00ff00ff,4,[0,4,1,2],false),(0x4444444444444444,3,[4,2,3],true),(0x505050505050505,3,[1,4,3],false),(0xf0f00000f0f00000,3,[3,1,0],true),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0x3030303030303030,3,[0,4,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
 · exact s16_s_2
 · exact s16_s_3
 · exact s16_s_4
 · exact s16_s_5
 · exact s16_s_6
 · exact s16_s_7
 · exact s16_s_8
 · exact s16_s_9
 · exact s16_s_10
 · exact s16_s_11
 · exact s16_s_12
def s16_C:=uC [0x19110241631002230ec28628818c38c420a18518841420831082864c409058898c320a19310441420e4100508110b011187414102410060880c2a0a18921620842841c850c290a18821430e428610850c510a18b21630042c41882081904186214100410048809041042082044102008180800e01802804006008008002c,0x30e20e82861c629050c388220a03]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[1,2,3,5,7,9,10,11,13,14,15,16,17,18,19,20,21,23,31],[0,4,6,8,12,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,4,8,32,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000,0x80000000]
def s16_QM:List Nat:=[1,16,64,0x100,0x1000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s16_C16:=toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 47 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s16_PM s16_QM s16_C16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (150,10) else (144,10)) else (bif bt v 9 then (143,10) else (142,10))) else (65540,8)) else (bif bt v 7 then (65538,8) else (33,8))) else (bif bt v 6 then (bif bt v 7 then (14,8) else (13,8)) else (11,7))) else (bif bt v 5 then (bif bt v 6 then (10,7) else (5,7)) else (bif bt v 6 then (4,7) else (3,7)))) else (bif bt v 4 then (bif bt v 5 then (65539,6) else (12,6)) else (bif bt v 5 then (9,6) else (8,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (7,6) else (6,6)) else (65544,5)) else (65543,4))) else (bif bt v 2 then (bif bt v 3 then (65541,4) else (65537,4)) else (bif bt v 3 then (65536,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65542,3) else (1,3)) else (0,2)))
def s16s:=Packed.states g_in5 g_bank 10
def s16h:=Packed.hints s16_code
def s16_d_2:=s16s 3 [0x2f3450449c150411bf43]
theorem s16_l_2:LevelN true s16_T 2 s16_d_2:=levelStep_fast (nx:=[]) (s16h 0 50 [0]) s16_cfg (LevelN_nil true s16_T 1) rfl (by decide+kernel)
def s16_x_2:=toC256 s16_d_2
def s16_d_3:=s16s 13 [0x13c3927c0a716f343e071c2240962ae3e068228656d720711271580870d81bc80c145cc250d021a67c19bf0cc27616e7d1]
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nx:=s16_x_2) (s16h 3 50 [0x2f75]) s16_cfg s16_l_2 rfl (by decide+kernel)
def s16_x_3:=toC256 s16_d_3
abbrev s16L4:=LevelN true s16_T 4
theorem s16g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s16_T 3 47 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s16_PM s16_QM s16_C16 s16_x_3 Wp hs=true):s16L4 Wp:=levelStep_fast (nx:=s16_x_3) hs s16_cfg s16_l_3 rfl h
def s16d4_0:=s16s 32 [0x94e6869a0af8b94cc4393a09e24d64205988874a6699023e43083edb124a998d56766c4eab07c84646b94216f298c404e44aeab1887971f889230410f899d310938bbec9a9d1439e998862e16ec4fb30e6a9f1cb4820b761719f08bbc7f1]
set_option maxHeartbeats 0 in
theorem s16l4_0:s16L4 s16d4_0:=s16g4 (s16h 10 50 [0x1abdfbd70d5efb3f]) (by decide+kernel)
def s16d4_1:=s16s 32 [0x3408449f8338639841529c442ae447c4c11d943c92a2e3e42143e1d698bde0a75cad11d95d2d6208b5c7caacf0dde24634eb88f34082244e06890d0fd466105ea23e4d6686e0a130ef202d56586e681403e1d648dd63accddc04d44202338b9848ccd021427c2c698867]
set_option maxHeartbeats 0 in
theorem s16l4_1:s16L4 s16d4_1:=s16g4 (s16h 13 52 [0x50d50d2d1d0d51d0d51d5]) (by decide+kernel)
def s16d4_2:=s16s 32 [0x2699294cda3010a96040b0efa933c2b911f88b46026551316eb16db315c89c89aeccc47cad964636440b2677d3324ec3ba98cd5e687e0d6ba3534086b9f8338e1119825c35cf81cd16164cada4e76c699a08d0da28eb912a7c893a16a8467]
set_option maxHeartbeats 0 in
theorem s16l4_2:s16L4 s16d4_2:=s16g4 (s16h 11 57 [0x57aa1a5aa5aa1a3ab]) (by decide+kernel)
def s16d4_3:=s16s 12 [0x7fa7208f5b1a7256ab851d3d209e1f0d11a205331a2b7d352ca4f0458d273ce87950f18473]
set_option maxHeartbeats 0 in
theorem s16l4_3:s16L4 s16d4_3:=s16g4 (s16h 2 62 [0xd5]) (by decide+kernel)
def s16_d_4:=((s16d4_0++s16d4_1)++(s16d4_2++s16d4_3))
theorem s16_l_4:s16L4 s16_d_4:=(LA (LA s16l4_0 s16l4_1) (LA s16l4_2 s16l4_3))
def s16_x_4:=toC256 s16_d_4
abbrev s16L5:=LevelN true s16_T 5
theorem s16g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s16_T 4 47 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s16_PM s16_QM s16_C16 s16_x_4 Wp hs=true):s16L5 Wp:=levelStep_fast (nx:=s16_x_4) hs s16_cfg s16_l_4 rfl h
def s16d5_0:=s16s 32 [0x1a2022ce8f843e6b35e22f246093ebbc6e48c22cd768fcf88857aeb3f3a66e7447ef87faece78fc5ba1ef4f9ed10af5d23f10809173a2e545c62ed1be010d59012ec43013e60b742e65e6723cdf041167f1]
set_option maxHeartbeats 0 in
theorem s16l5_0:s16L5 s16d5_0:=s16g5 (s16h 51 50 [0x25c45fde06a5126de1ab3a1d4b9687aba5b94b55758689a0bea9aa32a6f6b3f57d59da]) (by decide+kernel)
def s16d5_1:=s16s 32 [0x321029e88717cd0253d90db5baf51f8874dc134e898699366bccb76412f1f271f683553d68c05099b11ab33eabb1a299e010d59014ec431a3055b01317306cb2f339366214233104cee05e62043c7f1]
set_option maxHeartbeats 0 in
theorem s16l5_1:s16L5 s16d5_1:=s16g5 (s16h 47 63 [0x1a0e85a3a8b5561a5bd8a3bc4ada2c68ef7d3d156d963a259da1c3571d566f]) (by decide+kernel)
def s16d5_2:=s16s 32 [0x1fa9137449e13e105ea3010084ad0fc9b9f71d88404a78486917fa2fd8082e437802167482e502f50b4c04dc4202579a142bb5f67ed0d345f291057e022f71b88727c14263c469dd93c7d]
set_option maxHeartbeats 0 in
theorem s16l5_2:s16L5 s16d5_2:=s16g5 (s16h 69 77 [0x20d5409527dbd9c41a7a3c6e6ac6f6a94675a8d4a2efaad24d271761d0d2d9d4b449629f47e27e9281a3ab]) (by decide+kernel)
def s16d5_3:=s16s 32 [0x3c5eb0d2dc2145ccb592f4ec96a5f1017e3e3d858fe20ad4fb091f92d4de20265cae96eb9570822d3ac42897414263c46adde245eb070c143f34098f1b6916e75c3f10c04d3a261a6cef3392459c23034687e8477]
set_option maxHeartbeats 0 in
theorem s16l5_3:s16L5 s16d5_3:=s16g5 (s16h 52 96 [0x1528974d93e0d08b85461dedde5c3ddc68ea5bed0c81d0d9d21869e548860d238f443aa470ea47eb3f]) (by decide+kernel)
def s16d5_4:=s16s 32 [0x1ff43fa9f236516ec7431b1f93128bd63218b87ed18099744c34d9ae60d928cbb154626113710af08772065b52f1f65e8228a78bf256979f95b9f74622bb1aa513d8483bd76e82145cc539fb4ed879477]
set_option maxHeartbeats 0 in
theorem s16l5_4:s16L5 s16d5_4:=s16g5 (s16h 25 104 [0x10ea97debe95048c06aa0d422fa5a]) (by decide+kernel)
def s16d5_5:=s16s 32 [0x44c3411b35c5c8b7a0e5a6e21809a734225b364e5b9a08d9ae2117790c9519196e898682366b8842de41054dc558263c46add01a133578db41a2516ec8431f0fc17e63c56a0c1289f4020ecbf]
set_option maxHeartbeats 0 in
theorem s16l5_5:s16L5 s16d5_5:=s16g5 (s16h 51 109 [0xf45ac3f57b8fc50d058395043d730cebcddbdc7e24dc3bd85ccb55bb57bb1d2e1a97125]) (by decide+kernel)
def s16d5_6:=s16s 32 [0x3334dcd366785731fabbbf65cdab315b9d547ce3e53704ab8d944c9b2f4dcd16f6cdf39275b9dd43460ab69d130d5e6cd96a32b439a5b8269cd046cd70d74ddeb9615bb294b9db2df904687e7]
set_option maxHeartbeats 0 in
theorem s16l5_6:s16L5 s16d5_6:=s16g5 (s16h 87 120 [0x3f33eafbda32acf7a65a7fa765c597b07d814e58be7d815d0944a1a3aa1f59b9a2a8f86acd59992deb1b069689b4f2c755789f25610d47d50875169eaa]) (by decide+kernel)
def s16d5_7:=s16s 32 [0x5c56ee86eb103826cd9aa0d54dc4301309bb102a263a10289b326e82053710d9b453e99a04c1529982fcd3bd715ab71829726a9b88602c0d390142625bb460235df4c22e447f3]
set_option maxHeartbeats 0 in
theorem s16l5_7:s16L5 s16d5_7:=s16g5 (s16h 95 129 [0x2024e575d02779ff5c09295c08d9504bed725d0809295ca38f6f6ff1700919456cba431feb9fcdf3ff7f9fe04b2376deb80aebadc5da5c16680454a17d4b81133ba13c01172042c811b20464a17c08895]) (by decide+kernel)
def s16d5_8:=s16s 32 [0x69e1e054aeda68dfc0815db4b1f8d16929ba01215abe82c7e8252e594be304123d049b9651f8226aaf68e7ee1352c6b768a1a19fb413767e7acf47e4c4425e3fd66cec820fb46721a24a85cc8233777]
set_option maxHeartbeats 0 in
theorem s16l5_8:s16L5 s16d5_8:=s16g5 (s16h 33 72 [0x4b7812f208afb9ff9ff87fe04aca0256502025244a201b254]) (by decide+kernel)
def s16d5_9:=s16s 32 [0x41e85c4de0882a9cf28fc13554dc7f97609b7086ea76834de2101235346a22353710bd688f741212f43d687a57ad1013c47c46a24cc40c24ec9988579e31f825f2523f108086da6ed1010a95f]
set_option maxHeartbeats 0 in
theorem s16l5_9:s16L5 s16d5_9:=s16g5 (s16h 37 142 [0x6e0ebba02764474ba5c09d9175972e04e481332a70139204dcffc04d481332bb45c809890262562ac]) (by decide+kernel)
def s16d5_10:=s16s 5 [0x1e71f90510a76ae372e621107af]
set_option maxHeartbeats 0 in
theorem s16l5_10:s16L5 s16d5_10:=s16g5 (s16h 4 148 [0x2ee2]) (by decide+kernel)
def s16_d_5:=(((s16d5_0++s16d5_1)++(s16d5_2++(s16d5_3++s16d5_4)))++((s16d5_5++(s16d5_6++s16d5_7))++(s16d5_8++(s16d5_9++s16d5_10))))
theorem s16_l_5:s16L5 s16_d_5:=(LA (LA (LA s16l5_0 s16l5_1) (LA s16l5_2 (LA s16l5_3 s16l5_4))) (LA (LA s16l5_5 (LA s16l5_6 s16l5_7)) (LA s16l5_8 (LA s16l5_9 s16l5_10))))
def s16_x_5:=toC256 s16_d_5
abbrev s16L6:=LevelN true s16_T 6
theorem s16g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s16_T 5 47 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s16_PM s16_QM s16_C16 s16_x_5 Wp hs=true):s16L6 Wp:=levelStep_fast (nx:=s16_x_5) hs s16_cfg s16_l_5 rfl h
def s16d6_0:=s16s 32 [0x1091121a265e11ad8fd9044dc423441568097f093c2664c0bb7e6116f10f2f4b383e6091825e1ac83e2021013e416e0f783da7e2ec6fe1301edf0473]
set_option maxHeartbeats 0 in
theorem s16l6_0:s16L6 s16d6_0:=s16g6 (s16h 351 50 [0xc87cf5157ef158568fb820a5ad6b47aa85d275fcde762237e211ed85f8b7a4a2c46f7379dac5ea749e6110def1454eb717f727a93a51771e6dc575b7a1fbd4e90a3d2f5bc04549452820e8f535747dcded5054854857571f354cd0153adc5f51138208b328a3e706c1761562f711d82439f4209728943e3608ea2c54567c6d7b,0x12c742f6afa03aed509283a8a9bb88525403a058b105054176fb3a8ee051de0ece94c245c03bc55bbc45a3837a4725298be9f386f4b1e2f0714276de2d83ee844c]) (by decide+kernel)
def s16d6_1:=s16s 32 [0x344b5042fda13df88091b087e4c0bf087788513d108095f091121a4f0bf08916ed0bd488d7c345a52212b3f6a0245bb42850afa446ba0438fd9026f]
set_option maxHeartbeats 0 in
theorem s16l6_1:s16L6 s16d6_1:=s16g6 (s16h 327 107 [0x810131f02011b22207433b029c412760ada701fe6e640464d6c011721be01152bd360e044c8202224021e4086953a00216408495d88107200f527d0105238103203cc8101203fc84e03bca007e901f6401f26752700f722bb0403d4bfa9e03cca99a7403c480ef27e33ee2dc01da41038803ac80e120a128fb803a480df20947,0x237e1ac01493d8147276013522044c8105203f4a3c4e4ec080514813b28099904022277c07d91c028a40879a780a19ec0a099c09f902625ff44cc2853813d2202764409c9025e409b927021a6e601f26ff44cc0809a9026640989025e7ff0256410ff40464f6201ea40799025240939024a4091940ffdff1f1ff3884110d6c13,0x1ad8040ad942f137c0a891c421c1c4ac642070795b085c0ac900a79028e77cc61cad80a392bf10056c81592055c801552238153223389e0544814f2770d814d20814b]) (by decide+kernel)
def s16d6_2:=s16s 32 [0xbc835d39208941168214226e217ef7da20ab5fbdf049091121a4f09993f20ef4c0bf08516ed10342da82fc8a12b46853a1fb42d645097a223637f]
set_option maxHeartbeats 0 in
theorem s16l6_2:s16L6 s16d6_2:=s16g6 (s16h 269 174 [0x79d87d20c3c9fa78b1676114627cf61df10e9cc930cb32d84182638e97b300c34708d02d90e5beb8eef0eaeb24ba705be9b2515e1324caedeab2797c2fc4bdaac456b17daacb61fb55a5ad60fecf45beed5fa214cb4a94ab34208a1c1c367144759ca9359c0d9d4a535ed562ad78f5f6c7117d286a51274d7b55dad068a9bcdf,0xb5bf88736254ca53320cb6399528eeb365ec55883e9628f10d6313e03d62d0961a260a857c89632e4cfd5608a3c330c10fa55841c5998228f16]) (by decide+kernel)
def s16d6_3:=s16s 32 [0xef8ad3f77c60826a0ff83fa7e46cddb58fc4202c0af73010146d21a423811b382623f108d1055a025bbf344b734b3f09f93022e46ca83648216f77]
set_option maxHeartbeats 0 in
theorem s16l6_3:s16L6 s16d6_3:=s16g6 (s16h 456 257 [0x62f91e15e71962c248997e60bf1b26d2c454c45f360d6d8df822889f51113169620c67ea379164f97e6b95b2c608732d4db679b78210c37f125016d628a13ea2c1251dc6ced52d63bb83c359165336cc5c19b86ab30cbd6795c7b9b6282cbcabef704510f230fa93d561d66a1d86979ea6a77031586a0f2b83a8d62cf0ee30fa,0x8ba429b03c6c454c43a5e8c1a7c701a0a73a40225cf2f73a10aaf123b51c9e360a740a9dcf9d1434914301d29bb0225068f096dc3a1fda5b20d3713e61b86809a3e62af4dadc53ebb85321c36d130edc6d188e18a2c3eafe2505964a766a984f16dfd2197258c6169b513393669a166594564c42992666099406bd9a267a1acb,0x5b829761690988ba1dc5f71b5e2b774c4f9a427db2f65aa0b3251460d02dc5051286fc22a6a28dbf254b1020dd9205f55bb71c7636b7e1de802fd6f5c720425c837cd0433d4d36727]) (by decide+kernel)
def s16d6_4:=s16s 32 [0x41a7e234ddfd78021012fe1225db44dd102a246840a25fa030f7933010bf684f7cd025f8db37152021012fcd785db711ff844bb6de0fa86da7e344dc4a8fc17e6f]
set_option maxHeartbeats 0 in
theorem s16l6_4:s16L6 s16d6_4:=s16g6 (s16h 337 323 [0xe0202af2b7116464c15295ca63350d4e8156940aa4ae8f02ab20aa4826663669c8a73354cf82054e4152901509499363c14d0c538816e2042fb88151913330542448cc1014f9110388014e91138b714e4f1022f07d78ece237f0441053641e7a9c414c911273056ac23a38cdb47d1af0bfa5e294fbd2e25db712e6028d2089c5,0x58a416190502c1220afc82bd22427bc415d9057252f153cf5b849189466689a607bc4c6055a4ce5c158948cc056e502b520a8c8f9edce23862e0bd08e19ec39acb81bd382b520a749cc7f0da27ce212f9a468ee053a7b0567c3bc101599111b1d1878e2487bc415994847a490c46c70566502ab28302b12b88439333054e442,0xb4c8b68e9a42240e0b44a059e415b914a8d02cd20b2c88cd91446681a384db47d02c920b1ca]) (by decide+kernel)
def s16d6_5:=s16s 19 [0x1fe07d8fc43457b4415a2ddba82e61b982e23f156409a2bda1ba881c120d5010bf688f7c1427f]
set_option maxHeartbeats 0 in
theorem s16l6_5:s16L6 s16d6_5:=s16g6 (s16h 219 353 [0x82fc05be5081c40812ecfe205ce4550363bb438841012748efc40b848cf240a8c68100b9482e3202e124318082816f9550c1c16a906981044210382dd2816b99c5ae17050af105b6579db6538c420bd038c5619be7f98e0b4c882d129f9aae0b64a49e99fe6255d1714dcc16b9300cee33fcf712aeae2e0b548ce0a01679df5,0x5b24157927c620a3e6760bb4a4b74e220894c607f1a9c600bac802e720b9480baccf105be670534dfc05d2578bb090a63c713e]) (by decide+kernel)
def s16_d_6:=((s16d6_0++(s16d6_1++s16d6_2))++(s16d6_3++(s16d6_4++s16d6_5)))
theorem s16_l_6:s16L6 s16_d_6:=(LA (LA s16l6_0 (LA s16l6_1 s16l6_2)) (LA s16l6_3 (LA s16l6_4 s16l6_5)))
def s16_x_6:=toC256 s16_d_6
def s16_d_7:=s16s 19 [0x101a015601084110343c0cc3f01de301f843728220481903c1f3f]
set_option maxHeartbeats 0 in
theorem s16_l_7:LevelN true s16_T 7 s16_d_7:=levelStep_fast (nx:=s16_x_6) (s16h 558 50 [0xdea7685771677f13f8bc9e8864b5ac6c483327a459be11b9876e6f2e051c8e34ab5ad62ad6b590c972dd0712b4bd6f36bed56b5ad6b595c2ac54f65156dab6cb7bda0529815ad2d0b30dac586aa5dda825485ac494116b58bec5836a674e2ac5adb5177176b5a17714504a2ab1b15145152a14fdea7622a2a960a8a2c51bf3b1,0x5b1ee76b151514ad92c085f8b8361946c39f7acbe0bdb1613d51e0b530af3fd0220c5af8599a93d69696281e8931446a20e70dadb715a7bc54550168a08284d0e16d50a7897cbc4a6356b86b6d3849f3e3820cd7ac854509a053a09e29ae1e3ae39612e6292e7b9da8aadc4209ac31d1f11c686d7ad6120676a2ced771b4ab0f,0x97c8b28cf345c59dd71fb2264caa3338cca351b3b5153e889ba8302943c651d7d6373c28334d04b9a19e2639be8acc835dc6d3ac0409a8e6498631968d8a3fca829e4209230bd3075289866a0b6beee99c6b1ec27d3d96dc5b6ad70eb17873f50da76adc71087f302adf446993863ad2c6d15330fdb88032f8c48a30b935278a,0x16fe]) s16_cfg s16_l_6 rfl (by decide+kernel)
def s16_x_7:=toC256 s16_d_7
def s16_d_8:=s16s 1 [0xff]
theorem s16_l_8:LevelN true s16_T 8 s16_d_8:=levelStep_fast (nx:=s16_x_7) (s16h 12 50 [0xab5ad6b593cb5afb]) s16_cfg s16_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L:LowN true s16_R s16_T 9:=lowSearch s16_B s16_l_8 (by decide+kernel)

def s17_T:Nat:=0x8efe8efe8efe8efe
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s17_B s2_B s2_L (by decide+kernel)
theorem s17_s_2:SliceProp true s17_R s17_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s17_B s2_B s2_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0x3333333333333333,3,[0,2,3],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
 · exact s17_s_2
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[1,2,3,4,5,6,7,9,10,11,15],[0,8,12,13,14])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x8000]
def s17_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000]
def s17_C16:=toC16 s17_t.cuts
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 3 31 32 0x4210842108421 0x7fffffffffffff s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (bif bt v 2 then (6,3) else (1,3))) else (bif bt v 1 then (65537,2) else (0,2)))
def s17s:=Packed.states g_in4 g_bank 10
def s17h:=Packed.hints s17_code
def s17_d_2:=s17s 2 [0x2124a7083a3]
theorem s17_l_2:LevelN true s17_T 2 s17_d_2:=levelStep_fast (nx:=[]) (s17h 0 6 [0]) s17_cfg (LevelN_nil true s17_T 1) rfl (by decide+kernel)
def s17_x_2:=toC256 s17_d_2
def s17_d_3:=s17s 8 [0xe6a47212750a878a5239c11c839b4261f38e27]
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nx:=s17_x_2) (s17h 4 6 [0x1d6]) s17_cfg s17_l_2 rfl (by decide+kernel)
def s17_x_3:=toC256 s17_d_3
def s17_d_4:=s17s 6 [0x1c1fa80a51c04e0f9f]
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nx:=s17_x_3) (s17h 12 6 [0x66d1d8fe5c]) s17_cfg s17_l_3 rfl (by decide+kernel)
def s17_x_4:=toC256 s17_d_4
def s17_d_5:=s17s 1 [0x7f]
theorem s17_l_5:LevelN true s17_T 5 s17_d_5:=levelStep_fast (nx:=s17_x_4) (s17h 11 6 [0x4727818]) s17_cfg s17_l_4 rfl (by decide+kernel)
theorem s17_L:LowN true s17_R s17_T 6:=lowSearch s17_B s17_l_5 (by decide+kernel)

def s18_T:Nat:=0x2e002e002e002e
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
def s18_Z:List SliceD:=[]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=fun _ h=>by cases h
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide+kernel)
def s18_PM:List Nat:=[2,4,8,32]
def s18_QM:List Nat:=[1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s18_C16:=toC16 s18_t.cuts
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 0 0xfff 0x1000 0x1001001001 0xffffffffffff s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 10
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [0x7f]
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nx:=[]) (s18h 0 3 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl (by decide+kernel)
theorem s18_L:LowN true s18_R s18_T 4:=lowSearch s18_B s18_l_3 (by decide+kernel)

def s19_T:Nat:=0x80008efe80008efe
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,1,17)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xc0c0c0c0c0c0c0c0,3,[4,3,0],true):=mkSlice (w:=6) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xa0a0a0a0a0a0a0a0,3,[4,3,1],true):=mkSlice (w:=5) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xaa00aa00aa00aa00,3,[4,2,1],true):=mkSlice (w:=9) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0x555500005555,3,[1,2,3],false):=mkSlice (w:=0) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_4:SliceProp true s19_R s19_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s19_B s5_B s5_L (by decide+kernel)
theorem s19_s_5:SliceProp true s19_R s19_T (0xcc00cc00cc00cc00,3,[4,2,0],true):=mkSlice (w:=10) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_6:SliceProp true s19_R s19_T (0x333300003333,3,[0,2,3],false):=mkSlice (w:=0) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_7:SliceProp true s19_R s19_T (0xffff0000ffff,6,[0,1,2,3],false):=mkSlice (w:=0) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_8:SliceProp true s19_R s19_T (0x3333333333333333,4,[0,2,3,4],false):=mkSlice (w:=0) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_9:SliceProp true s19_R s19_T (0xff000000ff00,4,[0,1,2],false):=mkSlice (w:=8) s19_B s1_B s1_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xc0c0c0c0c0c0c0c0,3,[4,3,0],true),(0xa0a0a0a0a0a0a0a0,3,[4,3,1],true),(0xaa00aa00aa00aa00,3,[4,2,1],true),(0x555500005555,3,[1,2,3],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xcc00cc00cc00cc00,3,[4,2,0],true),(0x333300003333,3,[0,2,3],false),(0xffff0000ffff,6,[0,1,2,3],false),(0x3333333333333333,4,[0,2,3,4],false),(0xff000000ff00,4,[0,1,2],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def s19_C:=uC [0x20431281062024440d838830c4a0418801110760e31020281c6204150388110408120e20241c4148388390710620820641c200820838c420710318840e0240400718820e01802804006008008001b]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[1,2,3,4,5,6,7,9,10,11,15,31],[0,8,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x8000,0x80000000]
def s19_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s19_C16:=toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 27 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65540,7) else (65538,7)) else (9,6)) else (65539,5)) else (bif bt v 4 then (13,5) else (7,5))) else (bif bt v 3 then (65544,4) else (2,4))) else (bif bt v 2 then (65542,3) else (65541,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def s19s:=Packed.states g_in5 g_bank 10
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 8 [0x10ca350ba167084a45d8294449f036f2319c20e90f64e2727c14e37765]
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nx:=[]) (s19h 0 30 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl (by decide+kernel)
def s19_x_3:=toC256 s19_d_3
def s19_d_4:=s19s 19 [0x6c2ee879c43296ec11286fa711b0baa1e710ba57b09ca1bda1fb147d45dda321292ec51c52889647b147e05d5a520e91ec51e7139594e21b67]
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nx:=s19_x_3) (s19h 25 30 [0xb81c46e0721b8108c9ce40ddc091438881b]) s19_cfg s19_l_3 rfl (by decide+kernel)
def s19_x_4:=toC256 s19_d_4
def s19_d_5:=s19s 24 [0x1b11e5dd044a17542726f39a94ee1c1093d70a5e55c3833d42a2f14a473829c8f820e76e04bcaa86fe7684c5f38ce715ef85aae50dbf]
theorem s19_l_5:LevelN true s19_T 5 s19_d_5:=levelStep_fast (nx:=s19_x_4) (s19h 98 30 [0x4d6f06c8123a48542c7413e34947724ba49ee89fb9658345e9c0206193e6234e09531960d13a700bc7de6461a3738821802246078]) s19_cfg s19_l_4 rfl (by decide+kernel)
def s19_x_5:=toC256 s19_d_5
def s19_d_6:=s19s 13 [0x1c2fd4076814a020e006789c08c83c0d787c05abf]
theorem s19_l_6:LevelN true s19_T 6 s19_d_6:=levelStep_fast (nx:=s19_x_5) (s19h 157 30 [0x62e21b396516891b610b92ca9e2ba1ca9e998cc0fc7cc6aa3a2c2d43d820a0fa3f0e510791a789285a998d5303d7f0fd36947561a43d8933f120d2049e3e6183d06066298674437890240f06ebcc6eae2660c]) s19_cfg s19_l_5 rfl (by decide+kernel)
def s19_x_6:=toC256 s19_d_6
def s19_d_7:=s19s 1 [0xff]
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nx:=s19_x_6) (s19h 12 30 [0x19e5d9aa7bbbb]) s19_cfg s19_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L:LowN true s19_R s19_T 8:=lowSearch s19_B s19_l_7 (by decide+kernel)

def s20_T:Nat:=0x88eaffea88eaffea
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s20_B s17_B s17_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[1,3,5,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,27,31],[0,2,4,16,18,20,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,8,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x8000000,0x80000000]
def s20_QM:List Nat:=[1,4,16,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s20_C16:=toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in5 g_bank 10
def s20h:=Packed.hints s20_code
def s20_d_6:=s20s 1 [0xff]
theorem s20_l_6:LevelN true s20_T 6 s20_d_6:=levelStep_fast (nx:=[]) (s20h 0 4 [0]) s20_cfg (LevelN_nil true s20_T 5) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L:LowN true s20_R s20_T 7:=lowSearch s20_B s20_l_6 (by decide+kernel)

def s21_T:Nat:=0x2ecc0c002ecc0c
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,16,17),(1,0,2),(2,2,6),(3,6,14),(4,1,17)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s21_B s14_B s14_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[2,3,10,11,14,15,17,18,19,21],[0,1,4,5,6,7,8,9,12,13,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[4,8,0x400,0x800,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def s21_QM:List Nat:=[1,2,16,32,64,0x80,0x100,0x200,0x1000,0x2000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s21_C16:=toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in5 g_bank 10
def s21h:=Packed.hints s21_code
def s21_d_6:=s21s 1 [0xff]
theorem s21_l_6:LevelN true s21_T 6 s21_d_6:=levelStep_fast (nx:=[]) (s21h 0 4 [0]) s21_cfg (LevelN_nil true s21_T 5) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L:LowN true s21_R s21_T 7:=lowSearch s21_B s21_l_6 (by decide+kernel)

def s22_T:Nat:=0x2eee2e002eee2e
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,6,14),(4,9,25)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,5,[0,3,1,4],false):=mkSlice (w:=4) s22_B s7_B s7_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,5,[0,3,1,4],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[1,2,3,5,9,10,11,13,14,15,17,18,19,21],[0,4,6,7,8,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,4,8,32,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def s22_QM:List Nat:=[1,16,64,0x80,0x100,0x1000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s22_C16:=toC16 s22_t.cuts
set_option maxHeartbeats 0 in
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in5 g_bank 10
def s22h:=Packed.hints s22_code
def s22_d_5:=s22s 1 [0xff]
theorem s22_l_5:LevelN true s22_T 5 s22_d_5:=levelStep_fast (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 4) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L:LowN true s22_R s22_T 6:=lowSearch s22_B s22_l_5 (by decide+kernel)

def s23_T:Nat:=0x8afa8afa8afa8afa
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
def s23_Z:List SliceD:=[]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=fun _ h=>by cases h
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide+kernel)
def s23_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x8000]
def s23_QM:List Nat:=[1,4,0x100,0x400,0x1000,0x2000,0x4000]
def s23_C16:=toC16 s23_t.cuts
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in4 g_bank 10
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [0x7f]
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nx:=[]) (s23h 0 3 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl (by decide+kernel)
theorem s23_L:LowN true s23_R s23_T 4:=lowSearch s23_B s23_l_3 (by decide+kernel)

def s24_T:Nat:=0xeacafafaeacafafa
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,20,22),(2,0,4),(3,21,29),(4,4,20)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x3333333333333333,4,[0,3,2,4],false):=mkSlice (w:=0) s24_B s23_B s23_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x3333333333333333,4,[0,3,2,4],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[1,3,4,5,6,7,9,11,12,13,14,15,17,19,22,23,25,27,29,30,31],[0,2,8,10,16,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s24_QM:List Nat:=[1,4,0x100,0x400,0x10000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def s24_C16:=toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 0x7ff 0x800 (ofL [0x80100200400801,0x4008010020040,0x100200400801002,0x10020040080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s24_PM s24_QM s24_C16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in5 g_bank 10
def s24h:=Packed.hints s24_code
def s24_d_4:=s24s 1 [0xff]
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nx:=[]) (s24h 0 4 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L:LowN true s24_R s24_T 5:=lowSearch s24_B s24_l_4 (by decide+kernel)

def s25_T:Nat:=0xacfcacfcacfcacfc
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s25_B s2_B s2_L (by decide+kernel)
def s25_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s25_QM:List Nat:=[1,2,0x100,0x200,0x1000,0x4000]
def s25_C16:=toC16 s25_t.cuts
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 63 64 0x41041041041041 0xfffffffffffffff s25_PM s25_QM s25_C16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 10
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [0x7f]
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nx:=[]) (s25h 0 4 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl (by decide+kernel)
theorem s25_L:LowN true s25_R s25_T 4:=lowSearch s25_B s25_l_3 (by decide+kernel)

def s26_T:Nat:=0x28a028a028a028a
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
def s26_Z:List SliceD:=[]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=fun _ h=>by cases h
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide)) (by decide+kernel)
def s26_PM:List Nat:=[2,8,0x80,0x200]
def s26_QM:List Nat:=[1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s26_C16:=toC16 s26_t.cuts
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 0 0xfff 0x1000 0x1001001001 0xffffffffffff s26_PM s26_QM s26_C16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 10
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [0x7f]
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nx:=[]) (s26h 0 3 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl (by decide+kernel)
theorem s26_L:LowN true s26_R s26_T 4:=lowSearch s26_B s26_l_3 (by decide+kernel)

def s27_T:Nat:=0xefe0efe0efe0efe
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s27_B s2_B s2_L (by decide+kernel)
def s27_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s27_s_0
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def s27_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 1 63 64 0x41041041041041 0xfffffffffffffff s27_PM s27_QM s27_C16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in4 g_bank 10
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [0x7f]
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nx:=[]) (s27h 0 4 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl (by decide+kernel)
theorem s27_L:LowN true s27_R s27_T 4:=lowSearch s27_B s27_l_3 (by decide+kernel)

def s28_T:Nat:=0x2eee2eee2eee2eee
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s28_B s2_B s2_L (by decide+kernel)
def s28_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s28_s_0
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s28_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s28_C16:=toC16 s28_t.cuts
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 1 63 64 0x41041041041041 0xfffffffffffffff s28_PM s28_QM s28_C16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in4 g_bank 10
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [0x7f]
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nx:=[]) (s28h 0 4 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl (by decide+kernel)
theorem s28_L:LowN true s28_R s28_T 4:=lowSearch s28_B s28_l_3 (by decide+kernel)

def stop_T:Nat:=0x80b3ffb300faaaaa
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,32,34),(2,16,20),(3,17,25),(4,4,20),(5,0,32)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,5,[4,3,1,2],true):=mkSlice (w:=33) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0xff000000ff0000,6,[0,2,5,1],false):=mkSlice (w:=16) stop_B s17_B s17_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0x4040404040404040,5,[3,5,4],false):=mkSlice (w:=6) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0x4444444444444444,6,[2,3,5,4],false):=mkSlice (w:=2) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0xf0f0f0f000000000,5,[4,3,1,0],true):=mkSlice (w:=36) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,5,[0,5,2,4],false):=mkSlice (w:=10) stop_B s8_B s8_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0xc000c000c000c000,4,[0,5,4],false):=mkSlice (w:=14) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0x8888888888888888,5,[4,3,5,2],true):=mkSlice (w:=3) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0x1010101010101010,3,[5,4,3],false):=mkSlice (w:=4) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0xc0c0c0c0,3,[0,4,3],false):=mkSlice (w:=6) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0x55000000550000,3,[2,5,1],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0xaaaa000000000000,3,[3,1,2],true):=mkSlice (w:=49) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0x1111111111111111,4,[5,2,4,3],false):=mkSlice (w:=0) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0xffffffff,4,[0,2,4,3],false):=mkSlice (w:=0) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0x5050505000000000,3,[4,1,3],true):=mkSlice (w:=36) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0xffff000000000000,4,[3,1,0,2],true):=mkSlice (w:=48) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0xf0000000f,3,[0,5,1],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0xf000f000f000f000,5,[0,5,1,4],false):=mkSlice (w:=12) stop_B s8_B s8_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0xff000000ff,4,[0,2,5,1],false):=mkSlice (w:=0) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0xcccccccc,4,[0,2,4,3],false):=mkSlice (w:=2) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0x33333333,4,[0,2,4,3],false):=mkSlice (w:=0) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,5,[0,3,5,4],false):=mkSlice (w:=2) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0xcc000000cc0000,4,[0,2,5],false):=mkSlice (w:=18) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[0,2,5,1,3],false):=mkSlice (w:=16) stop_B s19_B s19_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0x50005000500050,3,[4,5,1],false):=mkSlice (w:=4) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0xffff0000ffff,5,[0,3,5,2,1],false):=mkSlice (w:=0) stop_B s24_B s24_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0xf0f00000f0f,4,[3,0,5,1],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0xc0c00000c0c,3,[3,0,5],false):=mkSlice (w:=2) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0xcccc0000cccc,4,[0,3,5,2],false):=mkSlice (w:=2) stop_B s12_B s12_L (by decide+kernel)
theorem stop_s_29:SliceProp true stop_R stop_T (0xcccccccccccccccc,9,[0,2,5,3,4],false):=mkSlice (w:=2) stop_B s13_B s13_L (by decide+kernel)
theorem stop_s_30:SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[0,2,4,5],false):=mkSlice (w:=2) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_31:SliceProp true stop_R stop_T (0xcccc0000cccc0000,6,[0,2,5,3],false):=mkSlice (w:=18) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_32:SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[0,2,4,5,1],false):=mkSlice (w:=0) stop_B s20_B s20_L (by decide+kernel)
theorem stop_s_33:SliceProp true stop_R stop_T (0x3030303030303030,4,[0,5,4,3],false):=mkSlice (w:=4) stop_B s27_B s27_L (by decide+kernel)
theorem stop_s_34:SliceProp true stop_R stop_T (0x5050505050505050,6,[5,1,3,4],false):=mkSlice (w:=4) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_35:SliceProp true stop_R stop_T (0xf0f0000000000000,3,[3,1,0],true):=mkSlice (w:=52) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_36:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[0,5,1,3,4],false):=mkSlice (w:=4) stop_B s16_B s16_L (by decide+kernel)
theorem stop_s_37:SliceProp true stop_R stop_T (0x808080808080808,3,[4,5,3],true):=mkSlice (w:=3) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_38:SliceProp true stop_R stop_T (0xa0a0a0a00000000,3,[4,1,3],true):=mkSlice (w:=33) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_39:SliceProp true stop_R stop_T (0x8888000088880000,3,[3,5,2],true):=mkSlice (w:=19) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_40:SliceProp true stop_R stop_T (0x5555555555555555,7,[2,5,1,3,4],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
theorem stop_s_41:SliceProp true stop_R stop_T (0x505050500000000,3,[4,1,3],true):=mkSlice (w:=32) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_42:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,6,[0,5,1,3,4],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
theorem stop_s_43:SliceProp true stop_R stop_T (0xf0000000f0000,3,[0,5,1],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_44:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,7,[0,5,3,4],false):=mkSlice (w:=6) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_45:SliceProp true stop_R stop_T (0x505050505050505,4,[5,3,1,4],false):=mkSlice (w:=0) stop_B s26_B s26_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xaaaaaaaa00000000,5,[4,3,1,2],true),(0xff000000ff0000,6,[0,2,5,1],false),(0x4040404040404040,5,[3,5,4],false),(0x4444444444444444,6,[2,3,5,4],false),(0xf0f0f0f000000000,5,[4,3,1,0],true),(0xcc00cc00cc00cc00,5,[0,5,2,4],false),(0xc000c000c000c000,4,[0,5,4],false),(0x8888888888888888,5,[4,3,5,2],true),(0x1010101010101010,3,[5,4,3],false),(0xc0c0c0c0,3,[0,4,3],false),(0x55000000550000,3,[2,5,1],false),(0xaaaa000000000000,3,[3,1,2],true),(0x1111111111111111,4,[5,2,4,3],false),(0xffffffff,4,[0,2,4,3],false),(0x5050505000000000,3,[4,1,3],true),(0xffff000000000000,4,[3,1,0,2],true),(0xf0000000f,3,[0,5,1],false),(0xf000f000f000f000,5,[0,5,1,4],false),(0xff000000ff,4,[0,2,5,1],false),(0xcccccccc,4,[0,2,4,3],false),(0x33333333,4,[0,2,4,3],false),(0xc0c0c0c0c0c0c0c,5,[0,3,5,4],false),(0xcc000000cc0000,4,[0,2,5],false),(0xffff0000ffff0000,8,[0,2,5,1,3],false),(0x50005000500050,3,[4,5,1],false),(0xffff0000ffff,5,[0,3,5,2,1],false),(0xf0f00000f0f,4,[3,0,5,1],false),(0xc0c00000c0c,3,[3,0,5],false),(0xcccc0000cccc,4,[0,3,5,2],false),(0xcccccccccccccccc,9,[0,2,5,3,4],false),(0xcc00cc00cc00cc,5,[0,2,4,5],false),(0xcccc0000cccc0000,6,[0,2,5,3],false),(0xff00ff00ff00ff,7,[0,2,4,5,1],false),(0x3030303030303030,4,[0,5,4,3],false),(0x5050505050505050,6,[5,1,3,4],false),(0xf0f0000000000000,3,[3,1,0],true),(0xf0f0f0f0f0f0f0f0,9,[0,5,1,3,4],false),(0x808080808080808,3,[4,5,3],true),(0xa0a0a0a00000000,3,[4,1,3],true),(0x8888000088880000,3,[3,5,2],true),(0x5555555555555555,7,[2,5,1,3,4],false),(0x505050500000000,3,[4,1,3],true),(0xf0f0f0f0f0f0f0f,6,[0,5,1,3,4],false),(0xf0000000f0000,3,[0,5,1],false),(0xc0c0c0c0c0c0c0c0,7,[0,5,3,4],false),(0x505050505050505,4,[5,3,1,4],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact stop_s_34
 · exact stop_s_35
 · exact stop_s_36
 · exact stop_s_37
 · exact stop_s_38
 · exact stop_s_39
 · exact stop_s_40
 · exact stop_s_41
 · exact stop_s_42
 · exact stop_s_43
 · exact stop_s_44
 · exact stop_s_45
def stop_C:=uC [0x8091d18923a08c110c9883a0304241830288062c818c8080a0102e42a31085c0f8c39031042063102068040f10b8c521d03806c40c8b8c4080a0110122e06841c818190301024086208b8c210302c0540a0c410310120204c40c808120220400780e01a0300580a0802000240400700c014020030040046208080039,0x60c8e84b90622418123a4164188746288310e80a0c42171842480741488a90621d1862504084908504050e90791d20b23a4184741388b90621d20823a42e2088906208e9060c1a2008020841820889065c4111210a0c4a1d18810342e09840c8e8c591d18124020045c85c619120c511d04a1062088904088b8c4080a1726,0x18410444841e2088902008390b841a2420310444843611e110c908104111210792418624840e490614920c1924015186448306208890850205120c592201520c44802a30889005481112107880a1d21418143a406474054411120ca88222421710343a10649061c9210a0c2a2408124841849005c6210b88090621d20,0x906504050b84b881a1720c18644812e20687465041112106101a1d1811044483102028744109208b901a1d203248206312874850411120c092411718744830c20889045c81d120c5080a1d11418143a12e3168744586050e88a8c1a1d11520343a02c2088902044111210a0c0a2420720c44831440c45c60d0e8cb0822241f,0x42830288020483d1214d906080b1d09710242e20231687465c4090b90d887880b1d29f30010c10182e432218202c5c20c8311204090622419908808164812e306874c0c2202059202a10320c43a41031287440c83d0e88a0c2a2418818943a22810289086c6582219208b8c1a2420810143a40641889044c611018811221b,0x42a504218c5c66c22020d92107844040b2420c28808164843032a110c90c0843040d8b8cc844041b2420c088083648136504218c5cc004304058b8cd844040b2421910c10362e410302874a6c830205921018c322418a20b43a2024168740548210e8c5101a1d20c08808164820231287420c83d120ca905a1d17,0x2d10320b43a42e32a110c9023c83080d920c491f09118840632e1068901604d90604432421930010c10182e20c40c830658221920c5881a1d29f20c08808184842a500218c5ca6c2206059218a906081b1d3150882036480ac83c22020d920c490321b08808364813642a50421905cc548302219210d844040b2419,0x10608a901b1d18909710363a22230880c04461d16106044101b2421928010c62e41842e106c908506542219210610b84432408220441842e32c11109085c6582219208908790631d10510440621e418406c7423c830221920498c420311]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[1,3,5,7,9,11,13,15,17,19,20,21,22,23,32,33,36,37,39,40,41,42,43,44,45,46,47,48,49,52,53,55,63],[0,2,4,6,8,10,12,14,16,18,24,25,26,27,28,29,30,31,34,35,38,50,51,54,56,57,58,59,60,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,8,32,0x80,0x200,0x800,0x2000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x100000000,0x200000000,0x1000000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x80000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,4,16,64,0x100,0x400,0x1000,0x4000,0x10000,0x40000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x400000000,0x800000000,0x4000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 250 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (620,11) else (600,11)) else (bif bt v 10 then (589,11) else (317,11))) else (bif bt v 9 then (325,10) else (148,10))) else (bif bt v 8 then (bif bt v 9 then (89,10) else (75,10)) else (bif bt v 9 then (60,10) else (59,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (58,10) else (54,10)) else (bif bt v 9 then (51,10) else (47,10))) else (bif bt v 8 then (bif bt v 9 then (45,10) else (38,10)) else (bif bt v 9 then (34,10) else (6,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (76,9) else (70,9)) else (bif bt v 8 then (63,9) else (55,9))) else (bif bt v 7 then (bif bt v 8 then (53,9) else (49,9)) else (bif bt v 8 then (48,9) else (46,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (44,9) else (43,9)) else (bif bt v 8 then (42,9) else (41,9))) else (bif bt v 7 then (bif bt v 8 then (40,9) else (39,9)) else (bif bt v 8 then (36,9) else (32,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (31,9) else (29,9)) else (bif bt v 8 then (27,9) else (24,9))) else (bif bt v 7 then (37,8) else (35,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (33,8) else (30,8)) else (bif bt v 7 then (28,8) else (26,8))) else (bif bt v 6 then (bif bt v 7 then (25,8) else (23,8)) else (bif bt v 7 then (22,8) else (21,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (10,8) else (4,8)) else (65540,7)) else (bif bt v 6 then (65538,7) else (20,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (19,7) else (17,7)) else (bif bt v 6 then (16,7) else (15,7))) else (bif bt v 5 then (bif bt v 6 then (13,7) else (12,7)) else (bif bt v 6 then (11,7) else (8,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (7,7) else (5,7)) else (65544,6)) else (bif bt v 5 then (65539,6) else (18,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (14,6) else (3,6)) else (65541,5)) else (bif bt v 4 then (65536,5) else (9,5))) else (bif bt v 3 then (65543,4) else (65542,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65537,4) else (2,4)) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 10
def stoph:=Packed.hints stop_code
def stop_d_4:=stops 9 [0xc30440f81603d563e018721d3e18b896540118f83259418713b3e000c563e18821be58fc3]
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nx:=[]) (stoph 1 253 [0x271]) stop_cfg (LevelN_nil true stop_T 3) rfl (by decide+kernel)
def stop_x_4:=toC256 stop_d_4
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 250 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nx:=stop_x_4) hs stop_cfg stop_l_4 rfl h
def stopd5_0:=stops 32 [0x189ea8218098418a98398e3d8e358e2d9c93b663618e1831c0285983a325c86276a635003a3e1b1d191e400c573589d443809c20e2a6830e307e3161594e50fb4b1be0134c10c569637cb273943152d8e1bef3]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 32 253 [0xafefedbfb74d1dfdb7f066e982c0d616a6cd1f7b60683558f271]) (by decide+kernel)
def stopd5_1:=stops 32 [0x10b2cb0440b1f42d138c63944a4801f06c728671011998941308eb41d319d435649b0088d562181102c9c0b10c0401558c320827e2761871793f18fcacc3910e0270838a9c1de95621aa34c80aca0a34cc00442c3910e022cb1c3831d32d4861c4f4fb9]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 16 259 [0x140be16f41b4841bc0deafb13508a11e]) (by decide+kernel)
def stopd5_2:=stops 18 [0xbe8994d524e5da9b952f224403933e3197b2058f896e45a997b9400f808f2058f89638bca83e38821c258f89649698074ccc51a7310c0459414ca569718e43af3]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 6 259 [0x1dc170ae1e]) (by decide+kernel)
def stop_d_5:=(stopd5_0++(stopd5_1++stopd5_2))
theorem stop_l_5:stopL5 stop_d_5:=(LA stopl5_0 (LA stopl5_1 stopl5_2))
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 250 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 32 [0x614733b76a9edd9b1d8c06e6ebd1d697b28a0081f1da357568f660c0103e3b752adba755dd2a0c0b0bfb119b1188066456ca195d40a9841ada3344620108bdd1a7b45a8ec43906b6e851cfa39d4736bdba4568a57980732fb]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 38 253 [0x67b33d86603fac2f4ac1fefec7bcfd399872cf0c60e31bedcf5f6]) (by decide+kernel)
def stopd6_1:=stops 32 [0x1810a3f2dac8fa21c04e107153418700609c7221011894fa48df7443c5233c11674b9451ada1f4f623ca2db00ef50391da3d8218ad6db0df00dccb20e18a9edb10d2428f87c12394aeeed1ba003b9476e3d9871be484daad8e0051cfbb]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 47 253 [0xde66fb1ee6cf4d935dd3e0d646f0c5068b5b8f33c5a6dafb726ac7bd46cf4df6edcb6e1fa5]) (by decide+kernel)
def stopd6_2:=stops 32 [0xc27451f86ec2ad8a10d561857b1db856b0c0851f95d64f619d31dd865b0c8081f8d93f4f638d41848b0e15ac32a147e5630d3dca55b14b061d48faac018b47b0c3931f0023279ac4fa21c04e10715383800c3f1c886026ea00c22c433014213ad]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 76 260 [0xf4f403fa2d86a45d23e8643c9f10d2886df15f18197c30ec09c10e5e0183539afbdb0345a4de269b4f68daf87bf62b7dc5bc2d778e6eb69a473deb6]) (by decide+kernel)
def stopd6_3:=stops 32 [0xe1c18e01cac833419d98d5830e47a7e72d8c5b1d887013841c54e0ef8e73e8cc6c38e1c18ee087013841a00a9c2ca6e0c3931f8f0346672fb7513d94914c76f9b6eec312002939b]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 124 268 [0x39be85f0fb7d0fbf67fbdcf757ab0ca2de0a2d8f9370894db5f6e6c351beeef1cdd6d348e57d5b13166941eb632f66cbd8a09b65bc1b5df4365b6e9bbffbf26405581f3ddda4dd8bbf6f7bbb56a672e64d5a310a7ed36bc299c727edbbd23255e33a2f8bf8607]) (by decide+kernel)
def stopd6_4:=stops 32 [0xf9b7aeea3865dc38b0e36e043959954bb0c09c1f95baacc146c7761c0441c6c72a9d993683191207e72d89fb3b1c6c7d589163b54e1cacc799988701006ab0c40b1f0e861b3b7cdca611150611e00fbb]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 87 302 [0x1a17c5ffdf6abc3faaff43885aaf2b0cb480f7ac1232a47d03b911880f0b5dfaef991aac38a206af3f2c40d5d7c57a1f0e7ebfbf90116870691126fe1e764d0fc9ab030f97c0d5b15323b]) (by decide+kernel)
def stopd6_5:=stops 32 [0x430130831530750007ce6fb6493d8860214bac49a7751d20a49245f70ab02841f27d4ac97df6c927b10c0429810c04665b5beda3f5edf6ddf751865dc3161adb810daccaa7b04e175acacfb]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 25 308 [0x733dadfd361edfd503c503cb2d24394a1fdf43e7fd]) (by decide+kernel)
def stopd6_6:=stops 32 [0x1062a60e5e6014371782b9bbf25710e0270838a9c1c76600c0c509c6266c6f9233ee9b2bb007d941188fa20c61b2ba8a39e094324835b4829ec1187380547cd6e89304eb5710c042973bdbd074f7]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 56 309 [0x190b31f6cd041a1f030b8cfd647eb975e21ed80b11643ed9e0b318ce1a3edc5baf3e0378391fe87f43c7fa1bfbd]) (by decide+kernel)
def stopd6_7:=stops 32 [0x1f37298445823c0304143b430ec43809c20e2a707287233021c04e10715383b739cbe6c929d8870100147d2b1c3141f1e451cf776c1083187e36dfb2960061f1d924ae218085333886020060ff3]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 50 263 [0x561bb1de08f7ddc11bab02755046aa08cd77f60462a08bd4e39ec04dea0ceebec09cd43f4f76d8138a82175030f7edbe0ce6]) (by decide+kernel)
def stopd6_8:=stops 32 [0x591b0eb4ce7b9d31d8248edadf6d228040a34c878e40110a3d886024c58f9ac720027a8f63b7263e1e29790401ad9641c42d0f0c027b44a4917c518c624323b0441c6c72b3b1c6c7d589167663cccc4380803558c2058fbb]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 67 315 [0x2607cf77693d02efdddbb85f49a1966c4e09d116e01403c8059edee3b60c1add7843189b6f99eff7fb06bb762b0fbe2b0fbe57f7f2db0697a0f5b]) (by decide+kernel)
def stopd6_9:=stops 32 [0x79e9ec43013083153077a67324a1adbcd47963ec03a67628d421138047b10c0459814ca4bac718d579f4a15c41280106b659070e143c94f60946755335a060a65260860261035a00a8ff3]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 60 322 [0x19c10c3a2c784f8b3d9008648c9379c30336ebcffbd1a1e34aad2dfecde82576f412c37819affe0356f79197ab65ec4def64d77ccff7]) (by decide+kernel)
def stopd6_10:=stops 32 [0x3db5e64071b258917b2a6b0521d2c51b0bd8066b04d2c889b5822058fa96f5d8f55921841ada4d31b0401b2e5102c7c242db11e29200f4d5ad03047b5b14a1c3959ac478060768207c5b11e01420593ac71796e6f0724b6d6f44bd8200924fdb]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 62 326 [0xdd9cdf827ddfde037de4d1bda646c0bba7f8268ee9f0962dff3b95ddd8ee70ee1406c6060d01aee706878aed83]) (by decide+kernel)
def stopd6_11:=stops 32 [0xa68996ba3ad2d8cb226b7492f627475a2dbe314a24685278b17c29ec9644b6092da574b24904aeb3c10eb147c6b7bec7bac226c33ea24c13a2658b608536592636955894dd31d8a314cd64983a596c10a74b74c363941103f259934a2cf288c82798032293cff9]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 52 332 [0x3832d819e885c0dfec787f6dc6156be0c5eaf55fe8700d7a5549e869c4f80d342531e]) (by decide+kernel)
def stopd6_12:=stops 10 [0x4a56df6af6faf22734be9750fa7227b34653d757ce3ebe536db122fa28fd7]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 12 334 [0xa73170cb7e96fbd]) (by decide+kernel)
def stop_d_6:=(((stopd6_0++(stopd6_1++stopd6_2))++(stopd6_3++(stopd6_4++stopd6_5)))++((stopd6_6++(stopd6_7++stopd6_8))++((stopd6_9++stopd6_10)++(stopd6_11++stopd6_12))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA stopl6_0 (LA stopl6_1 stopl6_2)) (LA stopl6_3 (LA stopl6_4 stopl6_5))) (LA (LA stopl6_6 (LA stopl6_7 stopl6_8)) (LA (LA stopl6_9 stopl6_10) (LA stopl6_11 stopl6_12))))
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 250 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 32 [0xc0a407480a85fd5f00adc8441315f3020bf8ff3002f700cfef7d319fe009ddff9fdfe9dd179edfd9fdfc9ed1687ee3f887410532d0c4528fd51f9a3f13edeec01a547de3da6100bb]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 279 253 [0xb69e77bc31c430249bb0a981805d75bc3bd6363a257378369ec0c31b6d6434830ae865ae9e11cf5b874305c9376c3a47e9df3364b92c172592e4b4ae0b0b7a360cf1858c931c23656fd2bb0b2585164b01a09809facb490d66f86619dbe2d33ca0d46db769309acefc9da29584ce69342256384dcd582434626121a31a313026,0xf5047c9b51b614791f233460b9c06f48cedf631828ccda3bd8370efd6131e9b57378]) (by decide+kernel)
def stopd7_1:=stops 32 [0x384db210a41f3edeec0147483a3d985009dc1b1fd3390034e8d2650090647b0079c082ebbc150e0a134e8c8bd943166bec1310443fa0610166c81e903402f702c7f7bb28a017b8127f46a3d98300bb]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 310 276 [0xc89684ac4263ddbe9024c7bb7e3126fc7712126df18e347ecf3825be0ee4b044b495cb04210958231b18ac27a35a1e1ec279ae217b3924430c6fcd3c239cd030ec91351bed44079b9d8e1d8932718e68ec4c1586f690b9c5318c069df62ecfc65df2bb605ed803192bb0b29ec57ecc2ce0eac895db30c7101f83370759f2bb6,0xd16db498bee5b6060a346258e5b76c306b4867fc90c73d86d18b5b3054ced7ea30cb976cea1a7f057f3b665711ac3f18d6d9b93b4561]) (by decide+kernel)
def stopd7_2:=stops 32 [0x300607ce4c48fa0936abf0a47f6c48a0a3ebed10f1fe28e7826b659838a311da0c5009ed358a47e0934abf09c7b145f90d04afa393ba373d9a33bc251fc00fb17e08a1f27b62426c51f5f68c38a4fe2c44daf708c3f8013628ffb]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 283 286 [0xf223e0d08e239a1c0facd39dc35df9054d3fd1a28355a8474b4674898aace74c690acf3c799fd2cc494cd736095c2dea30b1fe8ae2c962ba66d1410357f4e26db58f47833c42d332d8206f9bf15e319e2b9add398373f2768a95cf6de8b79351afeab8d1e5f13078b4b6c406e0bf8cbf8ce94e16dfadb024e2b104ff70d705b6,0xdc72e0e9bb4e32e0fc0c2f5863673e3f01739e839ac980a6ff467afed4c1e0d28b474518ccd80b8f39bb268b8d82528599db883de]) (by decide+kernel)
def stopd7_3:=stops 32 [0xc999cd84f619033b705ec532933b10c04c20cd0c54c2cc1cc22abec02667910c04df400c57218c2757df249fc43010a6dee91f8860261062a60e00cf6299e8850604c0ffd]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 299 308 [0xf70506a8d18148a87c149a95921a7234060a454147aa52c6bfc0502a0a3540512a027f52ff40a254e68143a87050aa0a0d758027d516300a056d827f504faad2ca39aebe51cf7597cd8c1e301ff04f2beab61f1f93122d78cecfc1833b99dff50c1c78483777dbec1c8ff8cf73fe09e54239ae7fc13aaf0279504eea6b82735e,0x7829d5052ea0180b05415fa82bd50576b3f82b950566a2dd959225782c0fe7c14aa9592514a16180add502b550bfbfc1b1855782b35f4158a82af50156a802ab559fe7828951682a959fc153aa0d20a1d49a9c6a782a553a64151a82a150c14fa829d5cfd91050aa6d08e37da5e1829b528a414ca8706620e7e095814ba82955,0x2dd505b6ac0b65416ba80b55502d35e220b454167a82cd50596aac164a82c7561815ba85667172c154a87060159a87cf8ba782a7539cfe8586af0158a829f51842058aa0b0d439c619c15aa82af59]) (by decide+kernel)
def stopd7_4:=stops 32 [0x615e9fdd383060428fb7b558833a4fe8105252410809216a19948569611c20c720860258af7618e1831d8218098419a18a98598398454dd8601f0fb9]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 446 367 [0x7f373fcee68f7fd05ccd293c29c78e56e59de34a8cc15224bc93a29867fe6ec88f67cbb90e71cd4f0262993f9d9f4c0d5c6372bca591de7e20f7cbe92a27879a579d5f8c356442cfb272fe33e066c534c9fc33a55830ef34d331e59bdd30cfbb3225b89ffc0dcf831a59a40488fba0fc626af035718cef2e66eb69ab48e30246,0x7484b77ec632c715895718c9a725ab764c41a496ac1815baafd5c632359a1cea9164b56bb4472681cf1345cb8cafc592d31319affbde391c329d4a359a1f3e2e9f6d39cfe0b5c2af195aed52f2a280467578e7f939ff89a2ce6ee312bc1607f3e74439bb05ac14c2fc88abff3f4885588ef062c97157bb06f7931d0d3939e4d5,0x2dbd5137eb73a6ac3e880dcbea45202644dfd2a36b8f21361fd373a64d0d813d6740f3137ea3a64f59182f1b8c8e893d2630da3d24809a1ce2bd45bd81d737e80705dba269b5310c905dbc657e0bb7e0a2d1d2debf1abe4b760def2b776bf0da951f4aa45a7]) (by decide+kernel)
def stopd7_5:=stops 32 [0x29292084047bd0009cd020a4a4821010934f681c2fef7ea058709fdf7dbff51418cbb83e5fb09fc320147cfda292293fbefb7fc928309d147d7ccd8fedac35f70c1421778632aff]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 280 406 [0x3d380d8543879b8801aea86e8a0d2d4e4e2fe8e4c62372de0d257bd283475e370e5068abcbd06bea01e6e1b0f186c5c607dc08363536146607a01ada83910e39f57fb78c48b7835957425bbb1d706c6a1cb7783ae6fd10837172f06bea3d1b7880debec0d8555ede0d0d78dc1b0a941a0af0c0d7d4a0d5d5e0d91365067ebcbd,0x80e154e490706b1e2e5e9c362c0f8381501bcab1b6172fc19037f506faa0ded46366f06eebcf8c6606f2a0377540dd5438373506e2aed803db8b29e00dad41b4a881b7a836d50e69b7172f4e1b1607c1b5aa297e3a5b9b4aa4bf06f41b4a80d9d6dc74dc7e373e31838786cdc40d95533a1608e17fd0fe74e1b86ce77636f0dc,0x40e0541bfabac6c1c3a]) (by decide+kernel)
def stopd7_6:=stops 32 [0x9bb8018ccc41a1a9419a613bbefb7fc9304eb66be66c7f8a10dbc57a7f0429b7bdfba6c85043f8860261062a60e00cf621808637d30d93a8a5fc11be324027b4039d1208fe08ef1ce013da0a0f7]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 281 452 [0x93692c9069e911d76fef62e7d4cd8d80b426c7fcf4c4879d60929c995b0d6e44458295aa79ba95ac4857e942a658df0fd928693160e515942832efba06283ce8748b497926f12f275be6431cd7ed981a01e1cf78744ae6f06f3d31c54c1ff12c3c620e1e6d0c6fce0de7c637a21d37ce2de7b28c6739d383f1399171405c594f,0x5acd1e7ec87b097997e4eda6731473deb426924948c085cdfec1725fb2d91f192fd8b630bec32bb3d692ebf9910a5f37186f1f2e684a1f9b2f6e506fbed97b729bf1bb7b65cd094dfd8f97b729b8766b32032e6c4ac64a5c880c7e6c52c918b]) (by decide+kernel)
def stopd7_7:=stops 32 [0x40c14ca4cec43013083153071fb003141f3ca057c52fe095f005ec12df106a006a461f1da019a852c7fa4778cd009eca5a7f19a0061f1da0414949042025dc02e70cd218a42f1181820ff7]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 356 320 [0x78aac61139a73dc60beba10851ecc0f0541dfa80f0d63c28a48d02d6d18b5d08421760782a03bd56072ea0dce2e8b9bd211247a077eab5d85c1dda9bc072aa2df412113191f1881deaa0776b2c0772b6c1dba83b5509a0ecd5d102911473deb608e0beb484491e0b5a01d8a833d21120ba0a29075ea11cd62ecf97075abd2e7b,0x7b01dda9f321f03b953d24399ec3e076ea7c481fedf0f601f03cf5f6303b55e7f72c62d60f3d41d9a8470147a8c4fb66bc1e6afb03c9e981e6a9ae03cb5b78cae28ff40796b2c6b65f647d81e4ab47ca100792a51cb69cf6967e31cc3fd39ef993cd76057e7078ea5f5384f2e7e7343380f1d5de73de56078aa9827c7cb96c0,0x2deb14620c1e9a83d1519c40f5d41eaa87f48b58069ccfc5ac63be730c1e9ae7fc0ef579c419ecf41e8af7c03e481e5ab]) (by decide+kernel)
def stopd7_8:=stops 32 [0x8602dcc86e891d0418a983b72821809841401530b2361cdef7266f242d21a804f6fbe48bf886021828fb7a430fe218098419a18a985983984559da866e0030fb9]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 436 492 [0xda6029d4b47260cf37b29db8d20258580b285260cbba6f77d2d9b69cf7198d6f24eefa6ac124e31cc7618ed6b498ad165264be9cfce125d283ffbe9cf7c99df4141931b390ff5628c4730d34c6524c3beed2a90751b4d6f6920a553ee7fa8d25ac867eac124e31cc761f1cb92694d5a18e7b100811b3cdcb8638abe9ceb69ab6,0xe5349dffdf932a64195a33ab033dddc60699cbb2aa4c890ff66f0bddd9553ee2d3ff80f94b0e193613c09a10682a42187448e0d119e740ced8e88c84cf93092fafd3a233437b8f973c29c65fd9e9f1422cfda8197b613c6185a2593ed390d4444b8b114cccdfe25f3adcfdda73d89e49365a3be3d39a604444b8a21cfe31777f,0x6ae529141786da7d06a1d82918f8d6caad0cec182f08f7824c432b1854e5da710657a5db2816f832af20cedbdd488ced369552b5c854c1a46bbe2aa599689868dc155294cdb2a]) (by decide+kernel)
def stopd7_9:=stops 32 [0x5329006d6f0010636d0decb36b31ac47abec711566b10c04c20c54c1df1892521caf7e8b9a060a65260860261050054c2c8d8737bf8a1bc8e1433abdda00f3]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 351 538 [0xda892822f9d299785e676cbc367251cf9121166d7a295e131e70a9b9d36bbe782e7cbb71a73e4445e69783cd96e976b12178a6319e8effeeefbf3ed8d262f3c8c0986159a339215607cf7769356a5dc51e0a8d8c4407dddb9177dd6d9044479f8238744671e787434159b9c594c1261d031b8e6186e2b09fb4ce5ca9ca69bb6,0xa36709992226f32b93efc9f0693514031d8ee0d13eca7ccd132e7df9dbba2f1c32b19990d27c2864c8544ee7f70c992b1fe8f78c2a4dd99525f9b79c281865cf35cf16ae0daf9c997304ca35ef97864cc957255afa4b7d97099b22a166f3fbae96eed8540cf132473b6f9c13b778e5d6d368e33dbf631e6da1b2521f9931170d,0x105e368dacff938293e0834e70dacff938219d1f4c4f]) (by decide+kernel)
def stopd7_10:=stops 32 [0x251619151049ec09f5f7a0835b79a071b1faddf6feb123a19ed50a6d663cb9c86f621808036b7800833417b54dad2696676fb6efb7edca6f70f4b35b876890c403984451e0e11e00ffb]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 383 584 [0x9c093ea0ef18d0cab0251aa0c638868e4120942a9989a2199327ec84a75094aa98aac251a820d268e4a1285427099528d4b3b8c6093aa5ff13049f50c62ab093aac5ff763b85121a31dd3bd24fa560ee9de927c5681824caa7c18aee22f33b29c9c2654c673a060932a3b8c125d44fa5ea4a6d56cf132e51b9518c51dc56a7f8,0x7d8096aa55631ce708e2690260cb2e6148d2c5227c4ac64fbb8ee30fb938e20c7706708e4013244c3958e37f7f0966a04a354ee1cf284c49322dc449dc0a04b358d04ad50952affc5a665898b28cc8685c0fbc24ea89f095ea0612b566098d29904ab565625dbbdff76812a55d8ed28ee128544d18cac0c1d88184def0c96a76,0x97eacede6967ee425ea9792c12ed7984bb58fcfe80425cabf736ddd1415b1f025ba8ec6d6c97bd04b7544610cbf93e24158471dc096ea2b13e32433a1b5c6b9d8644710cc093e652]) (by decide+kernel)
def stopd7_11:=stops 32 [0x908495f4aa894dd2ff10408ba1ab5edf6ddf6fdb24dec4eb5b13229bda715cc74a7b1421b58af4f7216d8214dadeedd2f69bd3b87e828d3da06b629827dbd825b64088b1b0e550032640ffb]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 375 607 [0x810ef675fc8ffa24eb217c92bb4469032894fbc071da098596a33c4e6d642f223a3383025e510943be3358206483de216868cf7a77c62b40c76350bdf8d66426e89a5318cc8678b1b10d119178134e885e1a094dd18ee71c191fa6e34776c4d09068ef080ad92bd4fdb429b10771de0b9c62dc1346631880f1910a1a32bacae6,0xd28246718dad17fdd7869b0bfaed2d365baf79ebc624df8ef4e2e78c45146d2eece5b718c0ed0fd12611783e6620a50e90a33f1cf7cb51f433d8c643df29da063b840ca1b3ea53663181209a8748867d6037d2813630a31c643e477a35c6302db650d26320f7885a710b2b34f7c6101287c8470a9c48848ef8cd6081911f2029,0x467a0e]) (by decide+kernel)
def stopd7_12:=stops 32 [0x95c527f7df24bf89d132afa753f8eb1ed3aafe3ac527b7df24bf89d1968be48a8b4f3422937a7389a9ec748a4de81225a44941d22c57b88e7f88a773426f8861ec8b8269e48afe490d6ca195f90c2409a7a59409950219628fef]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 251 624 [0x2da32bf28e57f9c961e73378cb6a0693436dbe70b71a319a0fe8cef79c64256fe8864e2df3861c034a9b84cb9d388dab1682a8c40bb78cb78c2a5630983982ab016058c42f2c178c67c6330c998b0b6e24054856f017f410b836de17d49c6e37fa24fa4b1d1fe84f5fd7ac83b052cd7ff45cea5be8358b1ccdbe62f237ebbf5b,0x5b40f3611c223ae05fe47a20661fcec860f8c6111110cadc39be742f]) (by decide+kernel)
def stopd7_13:=stops 27 [0x4f6897d229a25d427b90c22f917b4b6080d1a7715ebf9ad29e9f62892089e815e7f9534f29f720a4f69dd089a14d433e8815f2268534bfa776113614d619f3121520fdf]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 222 287 [0x440c84e758f8c67c62beb8503508f2f9b8140d7585015b6083870f0d9b86fd00a02a1bc23413a54102ede310cc125aa1709feb6f0be8136d43d6b8338cf547cb97c6417c9f192e13f548f0a5b81feb7ff433f45cbe0cd6b482ffa1e1e228cce72f1fe82495b72db04cea6cbe13d575c18b1a9709f6acd16d84f95f4df0dedb94,0x11ab70a1aa09585b8c719cde8776f0a0ea3b447fd8d6f060a16a1425416ac0283a8cc61c820a0aaaede9dc0274a80ba056f]) (by decide+kernel)
def stop_d_7:=(((stopd7_0++(stopd7_1++stopd7_2))++((stopd7_3++stopd7_4)++(stopd7_5++stopd7_6)))++((stopd7_7++(stopd7_8++stopd7_9))++((stopd7_10++stopd7_11)++(stopd7_12++stopd7_13))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA stopl7_0 (LA stopl7_1 stopl7_2)) (LA (LA stopl7_3 stopl7_4) (LA stopl7_5 stopl7_6))) (LA (LA stopl7_7 (LA stopl7_8 stopl7_9)) (LA (LA stopl7_10 stopl7_11) (LA stopl7_12 stopl7_13))))
def stop_x_7:=toC256 stop_d_7
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 250 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nx:=stop_x_7) hs stop_cfg stop_l_7 rfl h
def stopd8_0:=stops 32 [0x685f9440a413ebf80136bd94706142671fc0245ee2f88ba7f80771423dc8440bf80166bd945060cfef7e602064916c459115c45505b43421cff644013eaf66942617f]
set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 567 253 [0xa8dce0e1934c63856e6e6672e4274df07a65cc1c34b599d3e5edd7c591e4b18c49875319f4b8a58c14361072374633170b11c4048c33e697e7c12c662d0ac6d7374669c66f8b45c18fcf831890e8ce5c52c60eb6707bacc206581a4d4d4739e0d18ce3f48a6d39c9b98c81238e4d82ad2251c44d368ad426c09a61981238386,0x85046e7070c8778acb98499268c6108d117f2cede4c122b659c611f21072234ad942d991d1852c9dfc58a381ff3a9983033c1822259a38dd2d936610b20c31c262083da63199ced39c730ef718eb04bbc1168cb5d04444cd04c58e0e3aa3c5d3c1d3810d18b8761411b51a3b5b1a44502f424d813377b5add718e149e9b0b842,0x21b91cc172190839d86673e49861805e5894bd9a31aed188649b374a0997c61533a263123939c9c68c6f7173a8617c63be044d368ad040ed4d8d7ebba07ec9f335ecc8d72fb27b09f]) (by decide+kernel)
def stopd8_1:=stops 32 [0x933db5608320469c20c74149490410604bfb4b17b7bb007d86189f5020a4a4821012fe017b0cc17d4da23080a5fc12be00a2f69ac26904341ad7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 658 327 [0x68e372e0fc7070cc8c4f07a71860a30dca5c1846c65375b18c30c26cd12524b4c617930b09640d2e6591cd8e386d9b2df57b419f30b09b78e82fe0d596e6c2f4d30861aff0d39193432799208e37f59b0b7910b90a3305850485bc9cc4b1d13f1985162e96308748519f3086cf1b4467859d185f4c60b83a6bc6614e266452c6,0x8e6968e30774f26707e8c1fd382e589ba9ae5cfa7fe4d362429c48c7107b49d19cc1c4fe98ce99cb8e6707e4d30da48417c7074d01fc670b9616f5f4729f184d36d34e389312591b5cbd38884c61b0d7d1c0ff04d68684f47a497e3a6ba3d258431b045ffbc76b8c47e0b5dbcf1d09f4d363084208ff9edc72eb69bb0da211a9,0x4e265ae4e4d3fed68b96091630dd7bcf88905382e58cf8e2c63537da82820c045245d1b972c73c9a7fccd168a4a73a30dd1cd0542213285db9b4c2a66ed6d26260538b30127b017e26ce394be44178778dce194b6418d93843de4d38ce74dce4946e3488a014ce54893d48b8137e83733925339137533ca78e99e63f878ca72f,0x9b267ecf0ac4b271435d088a7e860f41439ba7f2dc55d9a8e53c76313f368ae484a8875be52bb29445429c172c5d641a33969610eb7ca0e8838110e942edcdce02c2e05462b52843a9a66b9c4050df86f694145442271]) (by decide+kernel)
def stopd8_2:=stops 32 [0x1521641c84553e2284dc401327b4082929208404bfbdd8018bdb420d0d48c468668c5fda30313ba0414949042025fc02f631b2fa3240e73fd077]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 910 440 [0x268c7b44cc2e24b8b3a2165ec47938938981509b2e22ef22ce89ef0ff25694d661de4af497e27e333605849757a4e0c61445ffbc98ea09a3b5b9e27f4d369ce68cc3844c460a63f32247f9eb9707eb83a6ed81de63fab6319e5bed0e39160feb83f27381b48890861de4aec34b70cc828760fe63670a31b85dcfcc2693406536,0xfc1eb94f30d2b1c4b5e9bb91d146155c9eb8cb0d21af4c416ce39ec2620b7ccb09fc209f192c238898883cc620bec9edc2398dc9a8cf6841ce2e0e12113c39bec97962693512535124d8f6118e3a978911ca0ca6cf063ada60c8a39aebe2e13b94e586d1199ac6d38d4f13f0e332c268460645a0123f4f04ad768331be4d979e,0x4f0f894423989288d74ebe09bed620893726d928ab152e55e94fc9b91d35d2972af48e8917d93d05f796bba2ab289bed56e450449b96f4e690973cb09818c5c7b27b241542aa4ab529f9353c71cdc9a6d11ce393735b59f6951108b7d2b9b6f20fe48cb6b29ba737373733ada7ad1133c6d8c67a684841b59398d74a38e755f5,0x261c82b1a31b9b9a89e6dd6d36fd8b09d68dd18dc709a29061375339738329a6ad10ac1e1207f6e8c64c4e2419badf35f203f826eb38c9bada6ad733023552ed8c743e39736d29a6ec929282787227a31703272dfb44731830208a79af1863e29446d675c6134da40460c883304c24b89335e36b5ccd7436520a3183da2398e8,0x8487933e4de93be52422b05c8be106385034a3bf1a3393024c60484ce5c1212b0e34c710cc8935e43da44ce556945db711fb9e0d34c17f33f1dfdb4adfc8ce28c677ccbc70bbfe0e4c1b84fb235fa949389a67149a3972d4600ed12da4c593564e4963e65721d5cf82a72655a444909d1462905325ef6e8d0cbc8f94a6621969,0x1c23deed09c36]) (by decide+kernel)
def stopd8_3:=stops 32 [0x1967f8a2a2b7a713ba733dc690d0e94407f89f14b7b827c58af719c7f13f496f8ca3f8a10b7c6302bc7f906f8214b7ba09bc0d51fe4220414854504fa5241080908100d0fb]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 768 261 [0x8c99ffa0932a125d423aa8473548204a83ef5072aa0c1d4174a82c554092d7998230a844b50862a109d48fbff17847f50982a12fd425ea85bca025da84b95025bab04b55178c12cd4e42d1f67fe2f67092aa11c54237ab7e47d3ff6095ea12b54090aa04ab50952a129d4252ab39c844101d43060aa0b9d50bc19f95884239bb,0x411dd431a42e65b5b03f5505dea8e63322164228a8184db511ce127540206a83f350732a0c2d4176a82c95104655089ea10e54215a8bff8434847f5090aa21809aea13554269a84d150267aba23de130d6ff84cd50996a3040b507e2a0e5d4184a82eb5058ea0a9d4e6245e484635089aa10dd4214a84c950263a84c5518261a,0xffd013b543a08b9660264aa2de4178ce12057583f9505eab6d20eb9b024d54c45c8455503040627504db509aaa302404c75030946a0479564c0fdd4178a88ff854dd84229aba184eb509d2a139d4272a82f09c6adffc74ec299cc69404e155cca907bc430ce137d44422cefc09baa20c691a30c29404c550966a150b1d182164,0x1d4a890536a14157d0a06a3a2026aaa00822a0e854199a82cd50552ab48b0501509feace5c2a6427ea84fb5284f954c904d3509a2ad1a073ea0e754196a82cb5d7453496d23bc27bab30a690b694827aa8904f35e7ae9c42d99013c540267a857488256440e8cc60959960135d511f4c127d4241ab26178c13bd4591f130e891,0xdaa8c6102efc028cab261027f51935d10a145d59c28aa834b9df815d601657c6610574289a84f182814456c88a58c050f54e2645e1104b4881d198c12d32c09b6a04135074aa0cf54167aae74e15389391a7634ce5c414354a323ffa0746a0ce575c198efe739814281a84f9510135d592f51032544850b51de142559840c814,0x209f6a330296a852b51d0c390a52a149d40a4ab6f9d15f318504e8291aae71050f50a42a990137d7d0b0cc3305ab23e846431852986697513de147d4103a3305964659471828eab3282426ea97d230c9076e61ecd98a092fa4518cc38147546972fa428aa81423899b0b028dac65b10a3aa2c10c051d028]) (by decide+kernel)
def stopd8_4:=stops 23 [0x3445e42fed6490bd9431fe41be8057a346ad0d692029e8d1532409e5121100a5fdefb7fbef925fc4eabe264520cb7f]
set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 463 663 [0xcc5913b268ca0529fc85669a731cbbd00f056262965e2ef2664cd93fa53b952e56096691cef730f9825de405023508457086649fb3ae9a718cf9c9b2d2f1ae0704173aa12a8b295a9076459660dce4d9694238ac448c893e675c43bd9f39b69a574f0a583ae321de6681338df3c832c0888e4640e86fc144445273e182910ccb,0x87905a1203b0c16f1f42c4091405aad31a0cf58a9e07a719ba156d8e63738cc146691c4afaf6e3189a3a4dd28bd939abf12ccebe0d874630c374e734f18286e998184fc8f6659cf838379c647a66301a28fb78c57d653f936bf5c42f4f0502984a38d6679a58198c2ceb70a31c48a323fe4946508d06636b54f35e3168a41190,0x1de9c50050cd1cf9c133157190b30c8198b15afdc8517f35d1947d936605ec5ca5134a60c0bd301175bd930bc6e1647dd46bd7893c6382ebe0e9af0a3327993a039966bd]) (by decide+kernel)
def stop_d_8:=((stopd8_0++stopd8_1)++(stopd8_2++(stopd8_3++stopd8_4)))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA stopl8_0 stopl8_1) (LA stopl8_2 (LA stopl8_3 stopl8_4)))
def stop_x_8:=toC256 stop_d_8
def stop_d_9:=stops 19 [0x480800a054409f14808008fe00f630360183005009b0900b30c827d7f]
set_option maxHeartbeats 0 in
theorem stop_l_9:LevelN true stop_T 9 stop_d_9:=levelStep_fast (nx:=stop_x_8) (stoph 516 253 [0xea682cf260ffd18cd309c9e0e196e607044d1c98c44669ba9a7fc664a698fe81a744f0cd28e3063c83fb09ba99cd3c98704f463732e743c27865c5a4c6c81258e269ae619113608590ae9109a38130e390e64238b29667439c6933809a938ae98c2c2571c0538134d06b4a0a9964b934d70932ba8dc297141246938cc7462632,0xfe0d627315710acccf99eff84be4639a9148863a2ac5d8c5139f33644e5219e11ad4070550ba18831a4c3c6445e7408c934c621a8ac8862e2945a8bf18a273e66c814a293c9a69ae4824f1c9a64b69a5c548aa1622dc45f00620cb1b03644c194d313753d7f1cf29a113ad100a4703f13d7ae10e86226cc4cde9101907f32226,0x6616192125d646e540956ac3226113662332269e48701e181bcd2d30284793109453b9666c310688de1562768a69f3eee3f459a5f29b4a70d3da8a89911848f8b21301bfe70d81c03a442a42a54394d314d9e66484efe9a20b227d21dd844f99784171649d664da7bf384894a3849a4837229a263ab81a9a4f14da1f92c9fb7b,0x15ab9ae8b0ca8110b45409]) stop_cfg stop_l_8 rfl (by decide+kernel)
def stop_x_9:=toC256 stop_d_9
def stop_d_10:=stops 1 [0x1ff]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=stop_x_9) (stoph 19 253 [0x7269a6b8e4726999f3c9a7704a29]) stop_cfg stop_l_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 9274037201966639786
def wit : Circuit := ⟨[⟨.and,[5,1]⟩,⟨.not,[6]⟩,⟨.or,[3,7]⟩,⟨.and,[0,6]⟩,⟨.and,[4,2]⟩,⟨.and,[2,9]⟩,⟨.or,[0,5]⟩,⟨.and,[3,4]⟩,⟨.or,[12,10]⟩,⟨.not,[13]⟩,⟨.and,[15,8]⟩,⟨.or,[11,16]⟩,⟨.and,[14,17]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 35) (p2 := 43) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133873__k13

theorem PEqualNP.Outside.V_meta_133873__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9274037201966639786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9274037201966639786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133873__k13.upper, PEqualNP.Outside.V_meta_133873__k13.lower⟩
