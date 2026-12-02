import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129520__k13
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
def w0:=0xaaaaaaaaaaaaaaaa
def w1:=0xff00ff00ff00ff00
def w2:=0xffff0000ffff0000
def w3:=0xcccccccccccccccc
def w4:=0xf0f0f0f0f0f0f0f0
def w5:=0xffffffff00000000
def w6:=0xaaaa0000aaaa
def w7:=0xffffffffcccccccc
def w8:=0xfffffffff0f0f0f0
def w9:=0xff000000ff00
def w10:=0xaaaaaaaa
def w11:=0xa0a0a0a0a0a0a0a
def w12:=0xcccccccc
def w13:=0xff00ff0000000000
def w14:=0xf0f00000f0f0
def w15:=0xaaaaaaaa00000000
def w16:=0xff00ff00
def w17:=0xaa00aa00aa00aa00
def w18:=0xaaaaaaaaa0a0a0a0
def w19:=0xffffffffffff0000
def w20:=0xff005500ff005500
def w21:=0xffff00000000
def w22:=0xa0a0a0a0a0a0a0a0
def w23:=0xaa000000aa00
def w24:=0xffffffff0a0a0a0a
def w25:=0xfff0fff0fff0fff0
def w26:=0xaa00aa00aa00aa
def w27:=0xffffff00ffff0000
def w28:=0xc0c0c0c0c0c0c0c0
def w29:=0xfafafafafafafafa
def w30:=0xffffff00ffffff00
def w31:=0xaa00aaaaaaaaaa
def w32:=0xcc00cc00cc00cc
def w33:=0xffffaaaaffff0000
def w34:=0xaaaa00000000
def w35:=0xff00ff00000000
def w36:=0xffffffffff00ff00
def w37:=0xff00ffaaff00ffaa
def w38:=0xa0a0a0a
def w39:=0xaaaa
def w40:=0x55005500ff00ff00
def w41:=0xf000f000f000f000
def w42:=0xff00ff00ff005500
def w43:=0xfafafafaf0f0f0f0
def w44:=0xaaaa0000aaaaaaaa
def w45:=0xffff00ffffff0000
def w46:=0xffff555500000000
def w47:=0xaa0000aaaa
def w48:=0x2222222222222222
def w49:=0xffffaa00ffffaa00
def w50:=0xaa000000aa
def w51:=0xff00ff00ff000000
def w52:=0xffff0000ffffaaaa
def w53:=0xcc00cccccccccc
def w54:=0xf000f000f000f00
def w55:=0xf0f00000f0f0000
def w56:=0xaa00aa00aaaaaaaa
def w57:=0xffffffff0000aaaa
def w58:=0xaaaaaaaa00aa00aa
def w59:=0xeeeeeeeecccccccc
def w60:=0xff00ff0055005500
def w61:=0xffc0ffc0ffc0ffc0
def w62:=0xffccffcccccccccc
def w63:=0xfff0fff0f0f0f0f0
def w64:=0xc0c00000c0c0
def w65:=0x8888888888888888
def w66:=0xaaaaaaaaaaaa0000
def w67:=0xf0f05050f0f05050
def w68:=0xff000000ff00ff00
def w69:=0xffffaaaaffffaaaa
def w70:=0x5050505050505050
def w71:=0xaaaa00aaaaaa00aa
def w72:=0xccccffffcccccccc
def w73:=0xfffff000fffff000
def w74:=0xa0a00000a0a0
def w75:=0xffff0000ff00
def w76:=0xf0f0fffff0f0f0f0
def w77:=0xf000f000f000f0
def w78:=0xffaaffaaff00ff00
def w79:=0xffccffccffccffcc
def w80:=0xffff0000ffffff00
def w81:=0xffffff00ffff5500
def w82:=0x55000000ff00
def w83:=0x3030303030303030
def w84:=0x4444444444444444
def w85:=0xcccc0000cccccccc
def w86:=0xff0aff0a0a0a0a0a
def w87:=0xffff55550000aaaa
def w88:=0xfffff0f0fffff0f0
def w89:=0x303000003030
def w90:=0xaaa0aaa0a0a0a0a0
def w91:=0xaaa0aaa0aaa0aaa0
def w92:=0xf0ff0000f0ff0000
def w93:=0xff00ffaacc00cc88
def w94:=0xffffff5500000000
def w95:=0xffffffffaa00aa00
def w96:=0xaa000000aaaa
def w97:=0xaaa0aaa0aaa0aaa
def w98:=0xa0a0aaaaa0a0a0a0
def w99:=0xaaaa0a0aaaaa0a0a
def w100:=0xaaaaaaaaaa00aa00
def w101:=0xaaaafafaaaaafafa
def w102:=0xff00ff00ff00ffaa
def w103:=0xffffa0a0ffffa0a0
def w104:=0xff00
def w105:=0xff0000000000
def w106:=0x44444444cccccccc
def w107:=0x550055005500ff00
def w108:=0x55ff55ff00000000
def w109:=0xc8c8c8c8c8c8c8c8
def w110:=0xcccceeeecccccccc
def w111:=0xfcfcfcfcfcfcfcfc
def w112:=0xff0055aaff0055aa
def w113:=0xffaaffaaffaaffaa
def w114:=0xffff00aaffff00aa
def w115:=0xffff55ff00000000
def w116:=0xaaaaaaaaaa
def w117:=0xaaaa0000aa00
def w118:=0xffaa0000ff00
def w119:=0xaa00aa00aaaaaa
def w120:=0xff000000ff0000
def w121:=0xffaaff00000000
def w122:=0x5500550055005500
def w123:=0xcccc4444cccc4444
def w124:=0xf0f00000f0f00000
def w125:=0xff00ff000a000a00
def w126:=0xff00ff00cccccccc
def w127:=0xffffaa00ffff0000
def w128:=0xffffff0000000000
def w129:=0xffffffffff005500
def w130:=0xaa00aa00
def w131:=0x505000005050
def w132:=0xa000a0a0a0a0a
def w133:=0xc0c0c0c0c0c0c0c
def w134:=0x4c4c4c4c4c4c4c4c
def w135:=0xaaaaaa00aaaaaa00
def w136:=0xf030f030f030f030
def w137:=0xff00ff00f000f000
def w138:=0xff00ff00ffaaffaa
def w139:=0xffa0ffa0ffa0ffa0
def w140:=0xffff5500ffff5500
def w141:=0xffffaaaaffff00aa
def w142:=0xffffaaaaffffa0a0
def w143:=0xffffffff0000aa00
def w144:=0xaa00ff00ff00
def w145:=0xaaaa000000aa
def w146:=0xff000000ffaa
def w147:=0xaa00aa0aaa0aaa
def w148:=0xff00ff000a000a
def w149:=0xff00ff00f000f0
def w150:=0xa0affff0a0a0a0a
def w151:=0xccc0ccc0ccc0ccc
def w152:=0xf00ff000f00ff00
def w153:=0x5555000055550000
def w154:=0x5f005f005f005f00
def w155:=0xaa00aa00a000a000
def w156:=0xc0c0eaeac0c0eaea
def w157:=0xcccc4444cccccccc
def w158:=0xeac0eac0eac0eac0
def w159:=0xecececececececec
def w160:=0xff00ff000000aa00
def w161:=0xff00ffaa0000aaaa
def w162:=0xff00ffffff00ff00
def w163:=0xf0f0f0f0
def w164:=0xffffff00
def w165:=0xf0000000f000
def w166:=0xffaa0000ffaa
def w167:=0xccaaee00ccaaee
def w168:=0xec00ec00ec00ec
def w169:=0xff00ff00ff0000
def w170:=0xff00ffff00ff00
def w171:=0xa000a000a0a0a0a
def w172:=0xaff0aff0a0a0a0a
def w173:=0x3232323232323232
def w174:=0x5050f0505050f050
def w175:=0x50f050f050f050f0
def w176:=0xa000a000a000a000
def w177:=0xaa00aa0000000000
def w178:=0xaa0aaa0aaa0aaa0a
def w179:=0xaaaacacaaaaacaca
def w180:=0xaaaaffaa0000ff00
def w181:=0xaf00af00af00af00
def w182:=0xb0b0b0b0b0b0b0b0
def w183:=0xcccc0000cccc0000
def w184:=0xcccc00cccccc00cc
def w185:=0xeaeaeaeaeaeaeaea
def w186:=0xeeeeeeeeeeeeeeee
def w187:=0xf0c0f0c0f0c0f0c0
def w188:=0xf0f0f000f0f0f000
def w189:=0xf0fff0fff0f0f0f0
def w190:=0xfaaafaaafaaafaaa
def w191:=0xff005500ff00ff00
def w192:=0xff00ff000a0a0a0a
def w193:=0xff00ffaa00000000
def w194:=0xfff0cfc0fff0cfc0
def w195:=0xffff5050ffff5050
def w196:=0xffff5555ff005500
def w197:=0xffffa000ffffa000
def w198:=0xff00ffaa
def w199:=0x707000007070
def w200:=0xaa0000000000
def w201:=0xaaaacccccccc
def w202:=0xaaaaff00ffaa
def w203:=0xffff0000aa00
def w204:=0xffff0a0a0a0a
def w205:=0xa000a000a000a0
def w206:=0xaa00aa00a000a0
def w207:=0xaaaaaa00aa00aa
def w208:=0xff00ffcccccccc
def w209:=0xffaaff0000aaaa
def w210:=0xf0000000f000000
def w211:=0xfff00000fff0000
def w212:=0x2a2a2a2a2a2a2a2a
def w213:=0x3030b0b03030b0b0
def w214:=0x3300330033003300
def w215:=0x4444c4c44444c4c4
def w216:=0x44cc44cc44cc44cc
def w217:=0x550055005f005f00
def w218:=0x55555500ffffff00
def w219:=0x5f4c5f4c5f4c5f4c
def w220:=0x7070707070707070
def w221:=0x8888c8c88888c8c8
def w222:=0x8888f8f88888f8f8
def w223:=0xa0f0a0f0a0f0a0f0
def w224:=0xaa00aa00aa00aaaa
def w225:=0xaa00aa00aa0aaa0a
def w226:=0xaa22aa22aa22aa22
def w227:=0xaaaa0000aaaa0000
def w228:=0xaaaa0000aaaaaa00
def w229:=0xaaaa00aaaaaaaaaa
def w230:=0xaaaaaaaa000000aa
def w231:=0xaaaaaaaaaaaa00aa
def w232:=0xaaaaffaaaaaaffaa
def w233:=0xbbb0bbb0bbb0bbb0
def w234:=0xcc00cc00cc00cc00
def w235:=0xcccc0c0ccccc0c0c
def w236:=0xd5c0d5c0d5c0d5c0
def w237:=0xf000ff00f000ff00
def w238:=0xf050f050f050f050
def w239:=0xf0a0f0a0f0a0f0a0
def w240:=0xf0c0f040f0c0f040
def w241:=0xf0f000f0f0f000f0
def w242:=0xf0f0a0a0f0f0a0a0
def w243:=0xf0f0f050f0f0f050
def w244:=0xf0f0fafaf0f0f0f0
def w245:=0xf0fff0f0f0fff0f0
def w246:=0xf500f500f500f500
def w247:=0xf8f8f8f8f8f8f8f8
def w248:=0xff000000ff000000
def w249:=0xff00ff00aaaaaaaa
def w250:=0xff00ff00cc88cc88
def w251:=0xff0aff0aff0aff0a
def w252:=0xff0f0000ff0f0000
def w253:=0xff30ff30ff30ff30
def w254:=0xffc05540ffc05540
def w255:=0xffccff00ffccff00
def w256:=0xffccff44ffccff44
def w257:=0xfff00000fff00000
def w258:=0xfff03f30fff03f30
def w259:=0xfff05f50fff05f50
def w260:=0xfff0fff0f5f0f5f0
def w261:=0xffff00ff00000000
def w262:=0xffff00ffffff000a
def w263:=0xffff0f00ffff0f00
def w264:=0xffff55ffffff0000
def w265:=0xffff8888ffff8888
def w266:=0xffffaa00ffffa000
def w267:=0xffffff0055555500
def w268:=0xffffffff000000aa
def w269:=0xffffffff00aa00aa
def w270:=0xaa00
def w271:=0xff0000ff00
def w272:=0xaaa00000aaa
def w273:=0x50f0000050f0
def w274:=0xa0f00000a0f0
def w275:=0xaa00aaaaaaaa
def w276:=0xaaaa0000a0a0
def w277:=0xaaaa0a0a0a0a
def w278:=0xf0500000f050
def w279:=0xf0a00000f0a0
def w280:=0xff0000000a00
def w281:=0xff0000005500
def w282:=0xffaa0000ffa0
def w283:=0xffff000000aa
def w284:=0xffff00000a0a
def w285:=0x22002200220022
def w286:=0x88008800880088
def w287:=0xaaffff00aa00aa
def w288:=0xc0a0e000c0a0e0
def w289:=0xfc00fc00fc00fc
def w290:=0xff00ff0a0a0a0a
def w291:=0xa0a00000a0a0a0a
def w292:=0xa0a0aaa0a0a0aaa
def w293:=0xa2a0a2a0a2a0a2a
def w294:=0xaff0aff00000000
def w295:=0xf050f000f050f00
def w296:=0xf0a0f0a0f0a0f0a
def w297:=0xf0c0f000f0c0f00
def w298:=0xf0c0f0c0f0c0f0c
def w299:=0xf0f00000f0f0a0a
def w300:=0xfff0aaa0fff0aaa
def w301:=0x22a222a222a222a2
def w302:=0x3330fff03330fff0
def w303:=0x3333000033330000
def w304:=0x3f3f00003f3f0000
def w305:=0x505050f0505050f0
def w306:=0x5050ff505050ff50
def w307:=0x5454545454545454
def w308:=0x5500ff0055005500
def w309:=0x55ff550055ff5500
def w310:=0x55ff55ff50f050f0
def w311:=0x55ff55ff55ff0000
def w312:=0x55ff55ffaa00aa00
def w313:=0x55ffffff0000aa00
def w314:=0x5f5f00005f5f0000
def w315:=0x5f5f5f005f5f5f00
def w316:=0x5fa05fa05fa05fa0
def w317:=0x8a8a8a8a8a8a8a8a
def w318:=0xa0a000a0a0a000a0
def w319:=0xa0a0a000a0a0a000
def w320:=0xa0a0ffa0a0a0ffa0
def w321:=0xa2a2a2a2a2a2a2a2
def w322:=0xaa000000aa00aa00
def w323:=0xaa00aa00a0a0a0a0
def w324:=0xaa00aa00aa000000
def w325:=0xaa00ffffaa00aa00
def w326:=0xaa88aa88aa88aa88
def w327:=0xaaa0fff0aaa0fff0
def w328:=0xaaaa00a0aaaa00a0
def w329:=0xaaaa0aaaaaaa0aaa
def w330:=0xaaaaa000aaaaa000
def w331:=0xaaaaaa00aaaa0000
def w332:=0xaaaaaaaa0000aa00
def w333:=0xaaaaaaaa0000ff00
def w334:=0xaaaaaaaaff00ff00
def w335:=0xafaf0000afaf0000
def w336:=0xafafaf00afafaf00
def w337:=0xb8b8b8b8b8b8b8b8
def w338:=0xbabababababababa
def w339:=0xc0c04040c0c04040
def w340:=0xc0c0ffc0c0c0ffc0
def w341:=0xc0f0c0f0c0f0c0f0
def w342:=0xc4c4c4c4c4c4c4c4
def w343:=0xcc0ccc0ccc0ccc0c
def w344:=0xcc44cc44cc44cc44
def w345:=0xccc0ccc0ccc0ccc0
def w346:=0xcccc4040cccc4040
def w347:=0xcccc4c4ccccc4c4c
def w348:=0xcceecceecceeccee
def w349:=0xccfcccfcccfcccfc
def w350:=0xcececececececece
def w351:=0xcf00cf00cf00cf00
def w352:=0xcfcf0000cfcf0000
def w353:=0xdddd0000dddd0000
def w354:=0xf000faaaf000faaa
def w355:=0xf0a0ffaaf0a0ffaa
def w356:=0xf0f00050f0f00050
def w357:=0xf0f000a0f0f000a0
def w358:=0xf0f05000f0f05000
def w359:=0xf0f05050f0f0f0f0
def w360:=0xf0f08080f0f08080
def w361:=0xf0f0a000f0f0a000
def w362:=0xf0faf0faf0faf0fa
def w363:=0xf0fcf0fcf0fcf0fc
def w364:=0xf2f2f2f2f2f2f2f2
def w365:=0xf4f4f4f4f4f4f4f4
def w366:=0xf5c4f5c4f5c4f5c4
def w367:=0xf5f5f0f0f5f5f0f0
def w368:=0xf5f5f5f500000000
def w369:=0xf5fff5fff0f0f0f0
def w370:=0xfaf0faf0f0f0f0f0
def w371:=0xfafaf0f0fafaf0f0
def w372:=0xfcfcf0f0fcfcf0f0
def w373:=0xff000000ff00aa00
def w374:=0xff000000ff00f500
def w375:=0xff00aa00ff000000
def w376:=0xff00aa00ff00a000
def w377:=0xff00aa00ff00aa00
def w378:=0xff00ff00f0f0f0f0
def w379:=0xff00ff00f5a0f5a0
def w380:=0xff00ffaaff005500
def w381:=0xff0aff0a00000000
def w382:=0xff0fff00ff0fff00
def w383:=0xff22ff22ff22ff22
def w384:=0xff50ff50ff50ff50
def w385:=0xff55ff00ff55ff00
def w386:=0xff55ff5500000000
def w387:=0xff55ff55f050f050
def w388:=0xff55ff55ff550000
def w389:=0xff88ff88ff88ff88
def w390:=0xffaa0000ffaa0000
def w391:=0xffaaffaacc88cc88
def w392:=0xffaaffaaffa0ffa0
def w393:=0xffaaffaaffaaff00
def w394:=0xffc0ff40ffc0ff40
def w395:=0xffcc0000ffcc0000
def w396:=0xfff0afa0fff0afa0
def w397:=0xfff0f0f0fff0f0f0
def w398:=0xfff0ff00fff0ff00
def w399:=0xfffaf0f0fffaf0f0
def w400:=0xffff0000ffffaa00
def w401:=0xffff00aaffff00a0
def w402:=0xffff00aaffffaaaa
def w403:=0xffff00f0ffff00f0
def w404:=0xffff00ff0a0a000a
def w405:=0xffff0aaaffff0aaa
def w406:=0xffff5500ffffff00
def w407:=0xffff55550a0a0000
def w408:=0xffff5555f0f0f0f0
def w409:=0xffff55ffff005500
def w410:=0xffff5f00ffff5f00
def w411:=0xffffaa00ffffaaaa
def w412:=0xffffaa0affffaa0a
def w413:=0xffffaaaaffffaa00
def w414:=0xffffaf00ffffaf00
def w415:=0xfffff050fffff050
def w416:=0xfffff0a0fffff0a0
def w417:=0xffffff0000ff0000
def w418:=0xffffff000a0a0a00
def w419:=0xffffff0055ff5500
def w420:=0xffffff00ffff0a00
def w421:=0xffffff550000aa00
def w422:=0xffffff55ffff0000
def w423:=0xffffffaaffffff00
def w424:=0xffffffff0000ff00

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w3,w364],[w350,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w11,w3,w4],[w48,w3,w4],[w3,w186,w4],[w3,w4,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [1]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [786]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 2893606913523066920
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32]
def s1_QM : List Nat := [1,2,4,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1:=[[w11,w48],[w65,w22]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2:=[[w11,w0,w3],[w48,w0,w4],[w65,w0,w4],[w22,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 4 [0x1100]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3:=[[w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [786]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1:=[[w0,w182],[w185,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2:=[[w83,w0,w4],[w84,w0,w4],[w0,w28,w4],[w0,w186,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3:=[[w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [531]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 7957419012188434030
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32,64]
def s3_QM : List Nat := [1,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1:=[[w321,w3],[w0,w342]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2:=[[w11,w0,w3],[w133,w0,w3],[w22,w0,w3],[w0,w28,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [1]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3:=[[w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [0x1302]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 16782920098433788136
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,64,128]
def s4_QM : List Nat := [1,2,4,16]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3:=[[w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 434041037028460038
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4]
def s5_QM : List Nat := [1,8,16,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1:=[[w11,w133],[w29,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2:=[[w11,w3,w4],[w133,w0,w4],[w0,w4,w111],[w3,w4,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 4 [0x1100]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3:=[[w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x1203]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2:=[[w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 7668058320836127338
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,64]
def s7_QM : List Nat := [1,4,16,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_1:=[[w0,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2:=[[w133,w0,w3],[w83,w0,w4],[w0,w28],[w0,w28,w3],[w0,w28,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 2 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3:=[[w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [0x10243]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3327647950551526958
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2:=[[w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 863015447165537274
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,64,128,256,512,2048]
def s9_QM : List Nat := [1,4,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x5e0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 1923066384551516848
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[3,1,0],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(0,[(0,1,2)]),(1,[]),(1,[(0,0,2)]),(3,[]),(1,[(0,0,1)]),(1,[(0,0,2),(0,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,5,7,9,11,12],[0,1,2,3,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,32,128,512,2048,4096]
def s10_QM : List Nat := [1,2,4,8,64,256,1024,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,4,8,9,5,10,6,7]]
def s10_d_3:=[[w70,w17,w3,w4],[w22,w17,w3,w4],[w0,w181,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 3 [0xa22]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 3 = s10_d_3.length := rfl
def s10_d_4:=[[w70,w0,w3,w4,w1],[w22,w0,w3,w4,w1],[w17,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 3) (nx := s10_x_3) (decHints s10_P 21 [0x2422411960358130,0x42560e]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 20 [0x1e18157760e0300,0x1e11e032e]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 11259170869739560
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5],[0,1,2,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32]
def s11_QM : List Nat := [1,2,4,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 16383 2 14 16384 16385 268435455 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0xae0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 3092331279373970154
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s12_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 12154274953883855020
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s13_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 30962719891783790
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,64]
def s14_QM : List Nat := [1,16,128,256,512,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x7e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 4389950722111454444
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(2,0,2),(3,3,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s15_QM : List Nat := [1,2,16,256,512,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,6,3,4,5,7,8,9]]
def s15_d_3:=[[w0,w3,w136,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [6]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4:=[[w32,w0,w3,w4,w1],[w214,w0,w3,w4,w1],[w0,w234,w3,w4,w1],[w0,w3,w4,w1,w79]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 12 [0x24020253102]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := rfl
def s15_d_5:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 4) (nx := s15_x_4) (decHints s15_P 19 [0x1e10e020015e0200,0x3e17398]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 16927037485566454504
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s16_QM : List Nat := [1,2,4,16,256,1024,4096]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [992]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 12163282290579646668
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s17_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 163820936154710598
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,4,[0,3,1],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,64,512]
def s18_QM : List Nat := [1,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x5e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 16764905425042204840
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s19_B s4_B s4_L (by decide +kernel)
def s19_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s19_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [992]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 202102117111825102
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,64,128,512]
def s20_QM : List Nat := [1,16,32,256,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 170576438676554334
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(71777214294589695,4,[1,0,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,64,512]
def s21_QM : List Nat := [1,32,128,256,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s21_d_3:=[[w289,w0,w4,w111],[w11,w0,w111,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := rfl
def s21_d_4:=[[w11,w0,w3,w4,w1],[w0,w3,w4,w29,w1],[w0,w4,w111,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 9 [0x542400323]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 15 [0x4e06001e125321e0,481]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 17213583384201326306
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s22_QM : List Nat := [1,4,8,16,256,4096]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 182961526633267850
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,128,512]
def s23_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 4095 4 12 4096 68736258049 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 17220338886723170042
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s24_QM : List Nat := [1,4,256,4096]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 15 12 4 16 18764998447377 281474976710655 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 12172289627275438316
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s25_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 175080107024450158
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(2,[]),(1,[(2,0,2)]),(2,[(0,0,2)]),(1,[(2,1,2)]),(2,[(2,0,2)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(2,[(0,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,512]
def s26_QM : List Nat := [1,16,128,256,1024,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,3,11,12,21,13,14,24,18,19,20,4,5,15],[16,17,6,7,22,25,8,9,23,26,27,31,35,10,28,29],[30,32,33,34,36,37,38,39,40,41,42,43,44,45,46,47],[48,49,50]]
def s26_d_2:=[[w168,w48,w22],[w48,w219,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 1) rfl rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 2 = s26_d_2.length := rfl
def s26_d_3:=[[w26,w32,w11,w3],[w26,w32,w48,w4],[w32,w48,w22,w1],[w32,w0,w3,w187],[w168,w22,w0,w3],[w168,w0,w3,w4],[w293,w0,w3,w1],[w48,w134,w22,w1],[w48,w134,w4,w1],[w48,w22,w159,w1],[w48,w22,w1,w79],[w301,w3,w4,w1],[w219,w0,w3,w1],[w22,w226,w3,w1],[w0,w3,w366,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 2) (nx := s26_x_2) (decHints s26_P 4 [0x5544]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 15 = s26_d_3.length := rfl
def s26_d_4:=[[w285,w0,w3,w4,w1],[w286,w0,w3,w4,w1],[w26,w32,w0,w3,w4],[w26,w11,w3,w1],[w26,w48,w3,w4,w1],[w32,w77,w0,w3,w4],[w32,w11,w0,w3,w1],[w32,w48,w0,w4,w1],[w32,w65,w0,w4,w1],[w32,w22,w0,w3,w1],[w32,w0,w3,w4,w79],[w11,w0,w3,w1,w79],[w298,w0,w3,w1,w79],[w48,w65,w3,w4,w1],[w48,w22,w3,w4,w1],[w48,w22,w3,w1],[w48,w0,w4,w1,w79],[w212,w0,w3,w4,w1],[w134,w22,w0,w3,w1],[w134,w0,w3,w4,w1],[w65,w0,w4,w1,w79],[w317,w0,w3,w4,w1],[w22,w0,w3,w159,w1],[w22,w0,w3,w1,w139],[w22,w0,w3,w1,w79],[w178,w0,w3,w4,w1],[w226,w0,w3,w4,w1],[w326,w0,w3,w4,w1],[w0,w343,w3,w4,w1],[w0,w344,w3,w4,w1],[w0,w3,w348,w4,w1],[w0,w3,w349,w4,w1],[w0,w3,w159,w4,w1],[w0,w3,w187,w1],[w0,w3,w187,w1,w79],[w0,w3,w4,w1,w383],[w0,w3,w4,w1,w253],[w0,w3,w4,w1,w389],[w0,w3,w4,w1,w139],[w0,w3,w4,w1,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 15) (nx := s26_x_3) (decHints s26_P 96 [0x8b2b2b0022b45021,0x80790e05747b1534,0xa1b00110b1102ab1,0x200b01a102060376,0x6db22bb4b3b101b2,0x21021329b012920,0xb128182c226b25b3,0x202b]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 40 = s26_d_4.length := rfl
def s26_d_5:=[[w26,w0,w3,w4,w1],[w32,w0,w3,w4,w1],[w77,w0,w3,w4,w1],[w11,w0,w3,w1],[w48,w0,w3,w4,w1],[w83,w0,w3,w4,w1],[w65,w0,w3,w4,w1],[w22,w0,w3,w4,w1],[w22,w0,w3,w1],[w0,w28,w3,w4,w1],[w0,w3,w4,w1,w79]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 40) (nx := s26_x_4) (decHints s26_P 227 [0xb0e02112dc4ec503,0x5730e0382b0e04,0xb1ba0b36211233ac,0x25b0e3637b7b736,0x1120e12cc2fc29c0,0xe05e10100e125b32,0x20e098b6b9b8b085,0xebab1e09343d3211,0x2116c002afb4b0e0,0xe0921e1212324d21,0xe0900355d321120,0xd2005c20d2010b0c,0x21120110e0ab0326,0x8c24c27c20101212,0xb1c3b2e0eb1e03b2,0xd2120e1203c023b1,0xb1cfb0c1220e1327,0xe3633cbcb040bc9,0x631db1211d2d2]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 11 = s26_d_5.length := rfl
def s26_d_6:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 11) (nx := s26_x_5) (decHints s26_P 26 [0x40308100ba04b06b,0x171335635b111b0]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 480203637594392234
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s27_B s5_B s5_L (by decide +kernel)
def s27_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,7,9,10],[0,2,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,32,128,512,1024]
def s27_QM : List Nat := [1,4,16,64,256,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2]]
def s27_d_5:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 17 [0x20011e01e21e11e0,0x22e11e0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 9851774511022115000
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s28_B s8_B s8_L (by decide +kernel)
def s28_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,16,32,128,2048,32768]
def s28_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 3377751260921868000
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s29_B s8_B s8_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,3,1],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(1,[(0,0,2)]),(1,[(0,1,2)]),(1,[(2,0,2)]),(1,[(2,1,2)]),(1,[(3,2,0),(3,3,1)]),(1,[(3,2,1),(3,3,0)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [32,64,128,512,1024,2048,8192]
def s29_QM : List Nat := [1,2,4,8,16,256,4096,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3,10,11,4,5,6,7,8,9,12,13,14]]
def s29_d_3:=[[w0,w341,w3,w1],[w0,w3,w351,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0xa0b]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 2 = s29_d_3.length := rfl
def s29_d_4:=[[w83,w0,w3,w4,w1],[w214,w0,w3,w4,w1],[w0,w28,w3,w4,w1],[w0,w234,w3,w4,w1],[w0,w3,w41,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 2) (nx := s29_x_3) (decHints s29_P 13 [0x1703603941852]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 5 = s29_d_4.length := rfl
def s29_d_5:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 5) (nx := s29_x_4) (decHints s29_P 17 [0x5222b4111b8e0300,0x1213b]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 211109453807616750
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,32,64,128,512]
def s30_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_3:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 12948046500200494
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,8,32]
def s31_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 4095 4 12 4096 68736258049 281474976710655 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3:=[[w0,w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 11921910093470442
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s32_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s32_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (281470681808895,6,[1,0,2,3],false) := mkSlice (w := 0) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (12297829382473034410,5,[3,2,4,1],true) := mkSlice (w := 1) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s32_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (9838263505978427528,4,[2,3,4],true) := mkSlice (w := 3) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (3472328296227680304,4,[0,4,3],false) := mkSlice (w := 4) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (264913582878960,4,[1,0,3],false) := mkSlice (w := 4) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SliceProp true s32_R s32_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_14 : SliceProp true s32_R s32_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s32_B s8_B s8_L (by decide +kernel)
def s32_Z : List SliceD := [(14757395258967641292,7,[0,2,3,4],false),(3689348814741910323,6,[0,2,4,3],false),(17361641481138401520,6,[0,1,3,4],false),(281470681808895,6,[1,0,2,3],false),(12297829382473034410,5,[3,2,4,1],true),(71777214294589695,4,[0,1,2,4],false),(9838263505978427528,4,[2,3,4],true),(3674993371882992384,4,[0,2,4],false),(3472328296227680304,4,[0,4,3],false),(14699973487531969536,4,[0,2,4],false),(56294136361779,4,[0,2,3],false),(225176545447116,4,[0,2,3],false),(264913582878960,4,[1,0,3],false),(57421771435671756,3,[0,2,4],false),(67555025218437360,3,[0,1,4],false)]
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_14
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(5,[]),(4,[]),(2,[]),(6,[]),(3,[]),(12,[]),(1,[]),(10,[]),(0,[]),(14,[]),(8,[]),(13,[]),(9,[]),(7,[(2,1,2)]),(11,[]),(7,[(2,0,2)]),(3,[(2,1,3)]),(7,[(1,1,2)]),(2,[(2,0,2)]),(7,[(1,0,2)]),(3,[(0,1,3)]),(6,[(2,0,2)]),(0,[(0,0,2)]),(7,[(2,0,2),(2,1,2)]),(0,[(0,1,2)]),(2,[(1,1,2)]),(8,[(1,0,1)]),(0,[(2,0,3),(3,4,1)]),(0,[(2,1,3)]),(2,[(1,0,2)]),(3,[(1,1,3)]),(3,[(3,1,3)]),(0,[(0,0,2),(1,4,3)]),(0,[(2,0,3)]),(0,[(2,2,3)]),(12,[(1,0,1)]),(0,[(0,1,2),(1,4,3)]),(0,[(0,1,2),(2,0,4)]),(0,[(2,2,3),(3,4,0)]),(0,[(0,0,1)]),(6,[(1,0,2)]),(9,[(2,0,2)]),(10,[(0,0,1)]),(0,[(0,0,1),(2,4,3)]),(0,[(2,0,3),(2,1,3)]),(3,[(2,1,3),(3,4,2)]),(7,[(1,1,2),(1,0,2)]),(0,[(2,0,2)]),(6,[(2,0,1)]),(11,[(2,1,2)]),(12,[(1,0,2)]),(12,[(2,0,2)]),(0,[(0,0,1),(1,4,3)]),(0,[(0,0,2),(3,4,1)]),(0,[(2,0,3),(2,0,2)]),(0,[(2,1,3),(0,0,1)]),(0,[(2,1,3),(0,0,2)]),(0,[(2,1,3),(2,0,2)]),(0,[(2,2,3),(1,4,1)]),(0,[(2,0,3),(2,1,3),(2,0,2)]),(0,[(2,0,3),(3,4,1),(2,1,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,5,6,7,9,11,12,14,17,19,21],[2,4,10,13,16,20,22,23,25,28,29,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,32,64,128,512,2048,4096,16384,131072,524288,2097152]
def s32_QM : List Nat := [4,16,1024,8192,65536,1048576,4194304,8388608,33554432,268435456,536870912,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 62 62 4095 11 12 4096 (ofL [281543712968705,281543712968705,1]) (ofL [1152921504606846975,1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,4,2,6,10,3,8,5,11,12,16,14,7,15,9],[17,18,13,19,20,65,21,63,68,69,62,75,82,22,28,64],[66,67,70,72,74,23,24,71,73,76,77,80,81,86,90,26],[33,38,78,84,89,95,96,25,27,37,39,79,83,85,88,91],[99,103,104,106,109,124,29,30,31,32,87,92,93,97,98,100],[101,105,107,108,110,111,112,113,118,120,122,125,128,130,131,138],[141,145,149,150,151,152,155,34,35,36,44,94,102,114,115,116],[117,119,121,123,126,127,129,133,134,135,136,137,139,140,148,156],[157,158,169,40,41,42,43,45,46,47,132,142,143,144,146,147],[153,154,159,160,161,164,165,168,170,171,172,173,177,178,179,193],[194,197,198,48,49,50,51,52,53,54,55,56,57,58,59,60],[61,162,163,166,167,174,175,176,180,181,182,183,184,185,186,187],[188,189,190,191,192,195,196]]
def s32_d_3:=[[w14,w71,w0,w61],[w14,w0,w1,w254],[w174,w0,w61,w2],[w0,w158,w2,w73],[w0,w240,w20,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [11]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 5 = s32_d_3.length := rfl
def s32_d_4:=[[w6,w14,w0,w156,w1],[w6,w14,w0,w1,w61],[w6,w0,w240,w1,w2],[w14,w9,w0,w61],[w14,w167,w0,w4,w1],[w14,w17,w0,w61,w2],[w14,w71,w0,w28,w1],[w14,w0,w28,w1,w140],[w14,w0,w236,w1,w2],[w14,w0,w158,w1,w2],[w26,w3,w4,w69,w73],[w288,w0,w4,w1,w2],[w97,w3,w67,w1,w2],[w213,w0,w67,w1,w2],[w174,w0,w28,w1,w2],[w316,w0,w3,w4,w2],[w17,w0,w28,w2,w73],[w71,w0,w4,w61,w2],[w0,w28,w1,w69,w73],[w0,w156,w41,w1,w2],[w0,w3,w67,w1,w103],[w0,w3,w243,w20,w2],[w0,w3,w4,w112,w2],[w0,w158,w41,w2],[w0,w136,w67,w1,w2],[w0,w67,w4,w394,w2],[w0,w4,w20,w256,w2],[w0,w4,w1,w254,w2],[w0,w4,w61,w2,w49]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 5) (nx := s32_x_3) (decHints s32_P 32 [0xb51b1b0b5c0bccb5,0x4ab4ce4f55fb577f,0xb5c75ab55e4ffb4c,0x50c]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 29 = s32_d_4.length := rfl
def s32_d_5:=[[w50,w0,w3,w4,w20,w2],[w272,w0,w3,w4,w1,w2],[w273,w0,w3,w4,w1,w2],[w74,w32,w0,w4,w1,w2],[w74,w0,w123,w4,w1,w2],[w74,w0,w347,w4,w1,w2],[w74,w0,w3,w67,w1,w2],[w74,w0,w3,w4,w1,w103],[w274,w0,w3,w4,w1,w2],[w23,w0,w123,w4,w1,w2],[w23,w0,w3,w4,w37,w2],[w6,w14,w26,w3,w4,w1],[w6,w14,w32,w0,w4,w1],[w6,w14,w77,w0,w3,w1],[w6,w14,w22,w0,w3,w1],[w6,w14,w0,w28,w1],[w6,w14,w0,w123,w4,w1],[w6,w14,w0,w3,w67,w1],[w6,w14,w3,w4,w1,w113],[w6,w26,w3,w41,w4,w2],[w6,w26,w3,w4,w20,w2],[w6,w167,w0,w4,w1,w2],[w6,w97,w3,w4,w1,w2],[w6,w213,w0,w4,w1,w2],[w6,w0,w28,w41,w1,w2],[w6,w0,w156,w4,w1,w2],[w6,w0,w3,w243,w1,w2],[w6,w0,w3,w4,w1,w114],[w6,w0,w3,w4,w1,w103],[w6,w0,w3,w4,w1,w49],[w6,w0,w136,w4,w1,w2],[w6,w0,w4,w1,w61,w2],[w6,w0,w4,w1,w256,w2],[w165,w26,w0,w3,w4,w2],[w165,w0,w28,w1,w2],[w278,w0,w3,w4,w1,w2],[w279,w0,w3,w4,w1,w2],[w14,w9,w26,w0,w3,w4],[w14,w9,w22,w0,w3,w1],[w14,w9,w0,w28,w1],[w14,w166,w0,w3,w4,w1],[w14,w32,w22,w0,w1,w2],[w14,w77,w17,w0,w3,w2],[w14,w175,w0,w3,w1,w2],[w14,w122,w0,w28,w1,w2],[w14,w22,w0,w3,w1,w103],[w14,w223,w0,w3,w1,w2],[w14,w17,w0,w28,w1,w2],[w14,w178,w0,w3,w1,w2],[w14,w71,w0,w3,w4,w1],[w14,w0,w3,w239,w1,w2],[w14,w0,w3,w4,w1,w114],[w14,w0,w3,w4,w1,w140],[w14,w0,w1,w61,w2],[w9,w0,w4,w61,w2],[w205,w154,w0,w3,w4,w2],[w26,w154,w0,w3,w4,w2],[w26,w0,w3,w241,w4,w2],[w26,w0,w3,w4,w20,w2],[w26,w0,w3,w4,w2,w73],[w26,w3,w41,w4,w2,w69],[w32,w97,w0,w4,w1,w2],[w32,w71,w0,w4,w1,w2],[w32,w0,w67,w4,w1,w2],[w32,w0,w242,w4,w1,w2],[w32,w0,w4,w1,w2,w195],[w32,w0,w4,w1,w2,w140],[w32,w0,w4,w1,w2,w103],[w32,w0,w4,w1,w2,w49],[w32,w0,w4,w1,w2,w73],[w167,w0,w4,w1,w2],[w292,w0,w3,w4,w1,w2],[w97,w151,w0,w4,w1,w2],[w97,w0,w28,w41,w1,w2],[w97,w3,w4,w1,w2,w69],[w151,w0,w4,w190,w1,w2],[w151,w0,w4,w1,w2,w73],[w300,w0,w3,w4,w1,w2],[w216,w0,w4,w1,w2,w49],[w70,w0,w3,w188,w1,w2],[w305,w0,w3,w4,w1,w2],[w174,w0,w3,w4,w1,w2],[w306,w0,w3,w4,w1,w2],[w175,w22,w0,w3,w1,w2],[w309,w17,w0,w3,w4,w2],[w315,w0,w3,w4,w1,w2],[w176,w0,w3,w4,w139,w2],[w318,w0,w3,w4,w1,w2],[w319,w0,w3,w4,w1,w2],[w22,w0,w3,w238,w1,w2],[w22,w0,w3,w67,w1,w2],[w22,w0,w3,w4,w1,w197],[w320,w0,w3,w4,w1,w2],[w17,w0,w28,w41,w2],[w17,w0,w3,w188,w4,w2],[w17,w0,w3,w4,w2,w73],[w17,w0,w4,w61,w2],[w328,w0,w3,w4,w1,w2],[w71,w0,w28,w4,w1,w2],[w71,w0,w184,w4,w1,w2],[w329,w0,w3,w4,w1,w2],[w330,w0,w3,w4,w1,w2],[w0,w232,w184,w4,w1,w2],[w0,w181,w3,w4,w2,w30],[w0,w336,w3,w4,w1,w2],[w0,w339,w67,w4,w1,w2],[w0,w28,w41,w190,w1,w2],[w0,w28,w41,w1,w2,w69],[w0,w28,w41,w1,w2,w73],[w0,w28,w4,w1,w2,w140],[w0,w28,w4,w1,w2,w49],[w0,w28,w1,w2,w73],[w0,w156,w4,w1,w2],[w0,w340,w4,w1,w2],[w0,w346,w4,w1,w2,w195],[w0,w123,w67,w4,w1,w2],[w0,w123,w4,w20,w1,w2],[w0,w3,w41,w67,w1,w2],[w0,w3,w354,w4,w1,w2],[w0,w3,w356,w4,w1,w2],[w0,w3,w357,w4,w1,w2],[w0,w3,w358,w4,w1,w2],[w0,w3,w361,w4,w1,w2],[w0,w3,w4,w1,w2,w405],[w0,w3,w4,w1,w2,w410],[w0,w3,w4,w1,w2,w197],[w0,w3,w4,w1,w2,w412],[w0,w3,w4,w1,w2,w414],[w0,w3,w4,w1,w2,w415],[w0,w3,w4,w1,w2,w416],[w0,w3,w4,w1,w197],[w0,w3,w4,w1,w103,w30],[w0,w3,w4,w1,w69,w73],[w0,w236,w4,w1,w2],[w0,w158,w4,w1,w2],[w0,w136,w4,w1,w2,w69],[w0,w4,w1,w61,w2,w69]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 29) (nx := s32_x_4) (decHints s32_P 447 [0xde2f0a10028d10fa,0x8d7b01cdd1c0dd2d,0xbc7575c2bc47fbc8,0x4550e7fb446632c3,0x73b277cb7bcbc774,0xc1020b0b21bc757f,0x20b5001d0c92219,0x1cdd0010f007bfb,0xb20b9d0052d5a90a,0x251b24c0b2030f0c,0x1b1b51b1b454450e,0xc1b2c1b021b440e5,0x77440e75db544662,0x221b3b077ab571b5,0x47cc5714eb77c714,0x6feb11b00db756c5,0x71b6c751b1b51b5b,0xf51b7ab751e7cb,0xc00ab75772e071e5,0x8c9b26b8c42232f,0xa00adc16b0ba02da,0x6b16d55060025c7a,0x1c001fc020ec01,0x550044660020f05,0xe5007d4057d0025,0x6c5002020053d0,0xf0c20e1db00fec6,0xbed050d29b06255f,0xd6b6b53deb064546,0x43b3b42e6b40d6b7,0x1d00225446646454,0x2237f057e2f77e2f,0xc2020075773e025,0x2002009c30f020b7,0x5a16b10d4f206b51,0xe020010d8c1e1a0e,0x227c50050e0220,0x529b50cc50020f05,0]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_5 : 137 = s32_d_5.length := by decide +kernel
def s32_d_6:=[[w50,w6,w0,w3,w4,w1,w2],[w74,w6,w0,w3,w4,w1,w2],[w74,w22,w0,w3,w4,w1,w2],[w74,w0,w3,w4,w1,w2],[w23,w6,w0,w3,w4,w1,w2],[w23,w0,w3,w4,w1,w2],[w6,w14,w0,w3,w4,w1],[w6,w26,w0,w3,w4,w1,w2],[w6,w26,w3,w4,w1,w2],[w6,w32,w0,w4,w1,w2],[w6,w77,w0,w3,w4,w1,w2],[w6,w22,w0,w3,w4,w1,w2],[w6,w17,w0,w3,w4,w1,w2],[w6,w0,w28,w4,w1,w2],[w6,w0,w123,w4,w1,w2],[w6,w0,w3,w41,w4,w1,w2],[w6,w0,w3,w67,w4,w1,w2],[w6,w0,w3,w4,w20,w1,w2],[w6,w0,w3,w4,w1,w37,w2],[w6,w3,w4,w1,w113,w2],[w165,w0,w3,w4,w1,w2],[w14,w9,w0,w3,w4,w1],[w14,w26,w0,w3,w4,w1,w2],[w14,w32,w0,w4,w1,w2],[w14,w77,w0,w3,w1,w2],[w14,w122,w0,w3,w4,w1,w2],[w14,w22,w0,w3,w1,w2],[w14,w17,w0,w3,w4,w1,w2],[w14,w0,w28,w1,w2],[w14,w0,w3,w4,w1,w113,w2],[w9,w26,w0,w3,w4,w2],[w9,w32,w0,w4,w1,w2],[w9,w70,w0,w3,w4,w1,w2],[w9,w22,w0,w3,w4,w1,w2],[w9,w17,w0,w3,w4,w2],[w9,w71,w0,w3,w4,w1,w2],[w9,w0,w232,w3,w4,w1,w2],[w9,w0,w28,w4,w1,w2],[w9,w0,w184,w4,w1,w2],[w166,w0,w3,w4,w1,w2],[w205,w22,w0,w3,w4,w1,w2],[w26,w22,w0,w3,w4,w1,w2],[w26,w0,w3,w41,w4,w2],[w26,w3,w4,w1,w2,w69],[w32,w70,w0,w4,w1,w2],[w32,w122,w0,w4,w1,w2],[w32,w22,w0,w4,w1,w2],[w32,w17,w0,w4,w1,w2],[w32,w0,w41,w4,w1,w2],[w32,w0,w4,w1,w2,w69],[w77,w17,w0,w3,w4,w2],[w77,w0,w3,w4,w1,w2,w69],[w97,w0,w3,w41,w4,w1,w2],[w97,w0,w3,w4,w1,w2],[w151,w0,w41,w4,w1,w2],[w216,w17,w0,w4,w1,w2],[w70,w0,w3,w4,w1,w2,w30],[w175,w0,w3,w4,w1,w2],[w122,w0,w28,w4,w1,w2],[w154,w22,w0,w3,w4,w1,w2],[w154,w0,w3,w4,w1,w2],[w176,w22,w0,w3,w4,w1,w2],[w176,w0,w3,w4,w1,w2],[w22,w17,w0,w3,w4,w1,w2],[w22,w0,w3,w4,w1,w139,w2],[w22,w0,w3,w4,w1,w2,w103],[w22,w0,w3,w4,w1,w2,w30],[w223,w0,w3,w4,w1,w2],[w17,w0,w28,w4,w1,w2],[w17,w0,w3,w41,w4,w2],[w17,w0,w3,w4,w1,w2,w49],[w17,w0,w3,w4,w2,w30],[w178,w0,w3,w4,w1,w2],[w71,w0,w3,w4,w1,w2],[w135,w0,w3,w4,w1,w2],[w0,w181,w3,w4,w1,w2],[w0,w28,w41,w1,w2],[w0,w28,w4,w1,w2,w69],[w0,w3,w41,w4,w190,w1,w2],[w0,w3,w41,w4,w1,w2,w69],[w0,w3,w41,w4,w1,w2,w73],[w0,w3,w238,w4,w1,w2],[w0,w3,w239,w4,w1,w2],[w0,w3,w241,w4,w1,w2],[w0,w3,w67,w4,w1,w2],[w0,w3,w242,w4,w1,w2],[w0,w3,w188,w4,w1,w2],[w0,w3,w4,w20,w1,w2],[w0,w3,w4,w377,w1,w2],[w0,w3,w4,w1,w2,w114],[w0,w3,w4,w1,w2,w403],[w0,w3,w4,w1,w2,w195],[w0,w3,w4,w1,w2,w140],[w0,w3,w4,w1,w2,w103],[w0,w3,w4,w1,w2,w49],[w0,w3,w4,w1,w2,w73],[w0,w136,w4,w1,w2],[w0,w4,w1,w61,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 137) (nx := s32_x_5) (decHints s32_P 2137 [0xb007b9d30f472bb1,0x8db45cf2f3d7246f,0x2f2f00e4eba2f924,0x4eb10014db006c0e,0x2cabf2f2c0e4b4f,0x5b118ccca40f725b,0xb0e1516100112210,0x36363550e1a5511b,0x647d3bb0f3bc4f88,0xd4ec8843345500f6,0x9cc4f3b44fc47dc0,0xde1f00201800c43b,0xba4f8180b820e389,0xb833223311c0b10,0xbf6f0b2a4f0b80b,0xf05b0bdc5b0b1d2,0xf55ab770077f4f71,0x2201f0e722100102,0xb05509c772270b0b,0x9286640c0b275007,0x21001ec83da2f6,0xf0f0442840f720b1,0x500546640077a7f7,0xf72242240b0b7722,0xe277fc2e42d7711,0x2226f00cc16f995c,0xf720f772270b0b77,0x1cbd7f10a7d0e703,0xc2d721d8d31036f6,0xf383c274db616f3,0xb721c83fb1026fa0,0x10b272830b108c07,0x320b0e20b0e3e0f1,0x7f1313830b0dd0f2,0x140e141001122106,0xe0643e1a44bd4aad,0xb5a1f54004880060,0x441f88566455b0f3,0xe53b4451f4750f5,0x1f61b0ad021f4054,0x7050f1b27f1bdc8c,0x5100177c6f22ab07,0x9c7960f773b792e7,0x418184850e7571b9,0x71b771b91f1b6614,0x1b0c41b70f845866,0x673b17c41450e41b,0x480e3880f823f81f,0x81b1b771e64940e3,0x60f07f2cec48471f,0x114c4141f442c2c,0xf17f90f5861f673b,0xe61e4bd4425e4570,0xe480f1b1b90f3e70,0x7441e733f0e74fc1,0xb0d40031f451f4e4,0x1310d0f13f86b1f1,0x10e063fad00207b3,0xf5b007b05b5b80e0,0x5151a0f1213b0150,0xe0157011e051e01,0xf165f110923125f1,0xe130e131141f9272,0x82e1a11e050e1220,0x195ffd113550055,0xf225011a5f25b0e1,0x6bd451e0b7f05085,0x3f0040052e044664,0xf10e0451f1e43e04,0xe01515120195f1a5,0x330e01573e050010,0x7f6631f1e0202031,0xd0f3e02033033e0e,0x6053f092f510013f,0xe01023d1f092f610,0x1df1f334006c0f0,0x2ad73f007b3e027b,0x29b1e29b39b88332,0x30b31315b5b9bf1f,0xf2100192e2992090,0xe050ac1050e272a3,0xe017112f10151511,0x10012255220e9092,0x60f925527abb3f7,0x1015151002005021,0xd10100110e07122f,0xe01183f210051e04,0x20110e07132f1010,0x729b270202266f77,0x27010152293f1e2,0xe050e051022e035,0x50302770f5504466,0xfd3f6d0e1013059b,0x10010330022011e3,0xf118b8baa8cb28f8,0x3f6d6d0e8b6d8df3,0x4f11e051e02106d8,0x142f1010e011d3f0,0x200502100110e07,0xe07124f10151511e,0x87f003b5f0100110,0x22520050330652f,0xe562f84c581000e1,0xf5110e596fe6f5a0,0x6621e0a8f020e061,0x21e020042e5f2025,0x153f192080f53e0,0xe130010011221060,0x1a0e5ad1f18138f0,0xf455f62f928b051e,0x51001122108b1134,0xe5a881198f48f1e1,0x62f692101001e1a0,0xf3671f8eb41034f2,0x5300345f0082f846,0x7c581000e101e200,0x1f511251e2521e38,0x56651e0b8f050e08,0x2022e045f5f402,0x90f500b2f050064f,0xe160e131e1a10050,0xb2f50112120e1340,0x124f5d9b154f0050,0x880e07b001015d81,0x1044f007b030035f,0x1e053311e02051e0,0xe050e055008558f8,0x6672f02201191f51,0xb5b113003100115f,0xf5bfda0f0efd85f5,0x1e005f6682f3e0a1,0xe07b0bbbb0031bb3,0x100112210131032,0x1212258168f0e150,0x3fc5f53e01b5f50e,0x42d74f41e0b2f05e,0xd5f406ee04bcd0e0,0xb2721e0404bd506f,0x70207776f73e2429,0x12402056261e474f,0x3f3018bc5f04f20e,0x131856f74f72f1ff,0x16bd5f42fed0114f,0x8b92f38b3101181,0x821f78f87e07b5e,0x6e00e310e38bd4f0,0xf00831f88f87e02,0x5063f535372fb1fc,0xe10e5a6f44252020,0x8381e41160061000,0x23c202097f04a2f3,0xdb3c02f0e3c43c44,0x30e436f633610014,0x3293f1e24220205e,0xf382f44644610013,0xe046e044f52f43c3,0x1010040440061469,0x2120551e1f110818,0x10e511561e1a1010,0x11031301e0f01301,0x1210102120250e13,0x1bb011511560e12,0x7b03135b9d5b1bb,0x621f6f7fc1f5b7e,0x59e04035375f055e,0x34e041e046160e42,0x20c7f02a3f0e245e,0xe301016460e40e20,0xf0e2e5f0300e30b2,0xf23fe0f20200e212,0xd4110100e167c608,0x6f94f0e4b4f36363,0x442020dd494fb3fd,0xbeb40101446f6363,0xdf5f303040fbb9b9,0x552020aa5d22f0e5,0xf110100e164c618f,0x3cb377f456f73f54,0xd32feded4406f46b,0x6060446b420204ae,0x2e91140106414141,0x701f66f75005955,0x51e05799751e050e,0xf04d554d05077957,0x4d0711f76f75e064,0xd4d572e04b04b4e0,0x4e043f4e0733f4]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 98 = s32_d_6.length := rfl
def s32_d_7:=[[w6,w0,w3,w4,w1,w2],[w14,w0,w3,w4,w1,w2],[w9,w0,w3,w4,w1,w2],[w26,w0,w3,w4,w1,w2],[w32,w0,w4,w1,w2],[w77,w0,w3,w4,w1,w2],[w70,w0,w3,w4,w1,w2],[w122,w0,w3,w4,w1,w2],[w22,w0,w3,w4,w1,w2],[w17,w0,w3,w4,w1,w2],[w0,w28,w4,w1,w2],[w0,w3,w41,w4,w1,w2],[w0,w3,w4,w1,w113,w2],[w0,w3,w4,w1,w2,w69],[w0,w3,w4,w1,w2,w30]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 98) (nx := s32_x_6) (decHints s32_P 885 [0xc7224b2c2f2070e8,0x5f7d6464abcb2b0e,0x2f00f0fb00d6c5c3,0x43dc33b23b320e37,0x1e38837ceb1d39c3,0xc2f227c2f2420c78,0x848c4fc282822cc7,0xe43434ab42e8db1e,0x41c468604242400,0xf673b3b70e64404,0xe8f0f8d40f9d1e63,0xb3b72e63d6768db1,0xf883b3b20f7b0f3,0x82e68662d1e60e8b,0xf31331f6c1810f1e,0x214b2d2fa00e3f21,0xf561641c12b041f0,0xf44ad0aa1e088162,0xf01e8101f00bd103,0xd2f3b00d2fa0450,0x10018008003b011f,0xc0081e081810f1e8,0x2f3e015f0e068e0a,0x38b360f1e080e09,0x37ceb61f35b032e,0x70f6e086f1e07b2e,0x1f1e05b8d8b5b1e0,0x2b02b2b02b02b000,0x1f2b02b04b2b064f,0xf771f0090f80f998,0x20f9790091f7cca1,0xd3f0e031e011f077,0xe061e04b2e02b0e0,0xf01e61e080e0a2f3,0x62e048cc1f41e0b1,0x1e04062d1e606ee0,0xe363300e32301e3,0xe355f0e304f3030,0xf2e23e65e367e38,0x403fd1f45e63e28,0x312b030314b2332e,0xf331ac31b3f33163,0x311e30330833165,0x2202e1f01e3030e,0x120202071f0220,0xe601015f0f5e0f1,0xa0f83f0e3091e209,0x84f1f73f013f093f,0x323284ab4cb2fa3f,0x4360f302f330e60e,0x4f2293e684f63dc3,0xf5e629242281f98,0x2ac22e04ad12f463,0x5a0f12b053f0214b,0xff4f8133163f5616,0x302f02308bb6c144,0x39c3bb310e03035,0xacac200ac20222f,0xf0032f120202090f,0xd1c3f0159d5bb1b1,0x22f1e601e2b00b,0x62b640c14f4e1f,0x402b02b02b075f2b,0xf0463d3e60042f6,0x3f324fa0f10aa005,0xf0032f11e63133f2,0xcd2a004fc52f4170,0x2f600212b43f004b,0x91f0cdcd00660064,0xf816610e040a0cd0,0x10e060841c154f05,0x1e31e04010412e6,0x22e031d1e3033e03,0xfd0f62e025f07fe0,0xf0e085e0c0f40fc0,0xe361f6e321e30051,0x2a1f6e214f24e380,0x1f452f2300e3033e,0x1e862e345f31e84c,0x1e038300e30382f3,0x81e0c3f0d1f4412f,0x7b2e032e0f3f01e,0x62e034f01e808fe,0x85e080]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 15 = s32_d_7.length := rfl
def s32_d_8:=[[w0,w3,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 15) (nx := s32_x_7) (decHints s32_P 45 [0xccdb667c2b4b4b2b,0x8c2b8fb0c8ebab9c,0x5c2b0e4b2b4b4b66,0x66c6dc82b4b84b4b,0x84cec86cb68]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 657293205198286
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s33_B s21_B s21_L (by decide +kernel)
def s33_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,6,7,8,10,12,14,17],[0,4,5,9,11,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,64,128,256,1024,4096,16384,131072]
def s33_QM : List Nat := [1,16,32,512,2048,8192,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_6:=[[w0,w3,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x1efe0]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 2920758150586474
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s34_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (281470681808895,6,[2,3,0,1],false) := mkSlice (w := 0) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s34_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (18374966859414961920,5,[2,1,0,4],false) := mkSlice (w := 8) s34_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (12297829382473034410,4,[3,2,1,4],true) := mkSlice (w := 1) s34_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s34_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (57421771435671756,4,[0,4,2],false) := mkSlice (w := 2) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (225176545447116,4,[2,3,0],false) := mkSlice (w := 2) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (280375465148160,4,[2,1,0],false) := mkSlice (w := 8) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SliceProp true s34_R s34_T (2459565876494606882,3,[4,3,2],true) := mkSlice (w := 1) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_13 : SliceProp true s34_R s34_T (187647121205930,3,[1,3,2],true) := mkSlice (w := 1) s34_B s6_B s6_L (by decide +kernel)
def s34_Z : List SliceD := [(71777214294589695,6,[0,1,4,2],false),(281470681808895,6,[2,3,0,1],false),(14757395258967641292,5,[0,2,3,4],false),(18374966859414961920,5,[2,1,0,4],false),(12297829382473034410,4,[3,2,1,4],true),(3689348814741910323,4,[0,2,3,4],false),(67555025218437360,4,[0,1,4],false),(57421771435671756,4,[0,4,2],false),(17294086455919964160,4,[0,1,4],false),(225176545447116,4,[2,3,0],false),(1095216660735,4,[0,1,2],false),(280375465148160,4,[2,1,0],false),(2459565876494606882,3,[4,3,2],true),(187647121205930,3,[1,3,2],true)]
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_13
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(2,[]),(3,[]),(0,[]),(9,[]),(8,[]),(4,[]),(5,[]),(1,[]),(11,[]),(12,[]),(6,[(2,1,2)]),(10,[]),(6,[(1,1,2)]),(7,[]),(7,[(3,1,2)]),(1,[(0,0,3)]),(10,[(0,1,2)]),(1,[(0,0,2)]),(8,[(2,1,2)]),(6,[(1,0,2)]),(8,[(1,1,2)]),(9,[(3,0,1)]),(13,[]),(10,[(3,1,2)]),(6,[(1,1,2),(1,0,2)]),(6,[(2,0,2)]),(6,[(2,0,2),(2,1,2)]),(7,[(1,0,1)]),(8,[(1,0,2)]),(8,[(2,0,2)]),(1,[(0,0,3),(0,0,2)]),(8,[(1,1,2),(1,0,2)]),(8,[(2,0,2),(2,1,2)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,5,6,13,14,17,19],[0,2,4,7,8,9,10,11,12,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,8,32,64,8192,16384,131072,524288]
def s34_QM : List Nat := [1,4,16,128,256,512,1024,2048,4096,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 34 34 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,4,1,5,2,9,6,7,10,11,13,34,15,36,37,38],[39,17,35,41,42,46,8,12,18,40,43,45,48,16,19,44],[52,14,20,21,47,49,50,51,53,22,23,24,25,3,26,27],[54,55,56,57,61,28,29,30,31,32,33,58,59,60]]
def s34_d_1:=[[w91,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_1 : LevelN true s34_T 1 s34_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 0) rfl rfl (by decide +kernel)
def s34_x_1 := toC16 s34_d_1
theorem s34_n_1 : 1 = s34_d_1.length := rfl
def s34_d_2:=[[w89,w91,w101],[w131,w0,w194],[w64,w91,w99],[w64,w0,w259],[w0,w179,w25],[w0,w101,w194]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_2 : LevelN true s34_T 2 s34_d_2 := levelStep_fast (nl := 1) (nx := s34_x_1) (decHints s34_P 7 [0x6b6b0b6b0b1d0b]) s34_cfg s34_l_1 s34_n_1 rfl (by decide +kernel)
def s34_x_2 := toC16 s34_d_2
theorem s34_n_2 : 6 = s34_d_2.length := rfl
def s34_d_3:=[[w89,w131,w0,w25],[w89,w14,w91,w0],[w89,w0,w101,w25],[w199,w0,w3,w25],[w74,w64,w0,w25],[w64,w14,w91,w0],[w64,w14,w0,w258],[w64,w22,w99,w1],[w64,w99,w0,w25],[w14,w215,w0,w25],[w14,w221,w0,w25],[w14,w91,w99,w3],[w14,w91,w101,w3],[w14,w0,w233,w3],[w14,w0,w3,w259],[w14,w0,w3,w396],[w14,w0,w258],[w14,w0,w194],[w222,w0,w3,w25],[w0,w179,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 6) (nx := s34_x_2) (decHints s34_P 27 [0xd0b5b4b0b0d1d7b,0xd2b6b4b92b6b4d3b,0xb7b5bcb3b7c0b2b0,0x4ba1]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 20 = s34_d_3.length := rfl
def s34_d_4:=[[w89,w131,w0,w4,w1],[w89,w14,w22,w0,w1],[w89,w14,w0,w25],[w89,w0,w101,w4,w1],[w131,w14,w0,w3,w25],[w199,w0,w3,w4,w1],[w74,w64,w0,w4,w1],[w74,w14,w0,w3,w25],[w64,w14,w22,w0,w1],[w64,w14,w0,w3,w25],[w64,w14,w0,w25],[w64,w99,w0,w4,w1],[w14,w84,w0,w3,w25],[w14,w215,w0,w4,w1],[w14,w65,w0,w3,w25],[w14,w221,w0,w4,w1],[w14,w22,w99,w3,w1],[w14,w22,w101,w3,w1],[w14,w91,w0,w3],[w14,w99,w0,w3,w25],[w14,w0,w101,w3,w25],[w14,w0,w182,w3,w1],[w14,w0,w235,w3,w25],[w220,w0,w3,w25,w2],[w222,w0,w3,w4,w1],[w0,w233,w3,w4,w2],[w0,w3,w360,w4,w1],[w0,w3,w4,w25,w265]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 20) (nx := s34_x_3) (decHints s34_P 89 [0x1b91b8c8c10bed1d,0x1dca7baec0b2bcca,0x4bfd4d3b7c0bac2b,0x1bec3c3c8b3d4b1c,0x6b9b4bbc9eba1b6b,0x19c09b8bdc95b6b9,0xcb37c38b4c3b5cfb,0x1b9b007b5b0cabcb,0xb1b4cab2b0c0cbfb,0x3b9c5c3b9ec30c]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 28 = s34_d_4.length := rfl
def s34_d_5:=[[w89,w14,w0,w4,w1],[w131,w14,w0,w3,w4,w1],[w74,w14,w0,w3,w4,w1],[w64,w14,w0,w3,w4,w1],[w64,w14,w0,w4,w1],[w14,w84,w0,w3,w4,w1],[w14,w65,w0,w3,w4,w1],[w14,w22,w0,w3,w1],[w14,w99,w0,w3,w4,w1],[w14,w0,w101,w3,w4,w1],[w14,w0,w235,w3,w4,w1],[w14,w0,w3,w25],[w84,w0,w3,w4,w25,w2],[w220,w0,w3,w4,w1,w2],[w65,w0,w3,w4,w25,w2],[w22,w0,w28,w1,w2],[w91,w0,w3,w4,w2],[w0,w182,w3,w4,w1,w2],[w0,w3,w4,w1,w265]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 28) (nx := s34_x_4) (decHints s34_P 182 [0x8c110b3b112ca191,0x3dbaa2baa8caa7ba,0xdeb03fc4bbd7c0b0,0x3c2e1fb10318bcd3,0x3c999b93c110ceb9,0xfab036d0994c99,0x37b9bbccc111c5b,0x9c10c3031e03030e,0x11accc3bdcbc3001,0xdc4b5d8b7d95d300,0xcb07d2b1b1b4cfb,0xf8e05c0ab1b1b1c,0xd8d08d75b1040ab1,0x300880322001c59,0xc50e0555e08dd033,0xd711788716d70405,0x5b20fad9]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 19 = s34_d_5.length := rfl
def s34_d_6:=[[w14,w0,w3,w4,w1],[w26,w0,w3,w4,w2],[w83,w0,w4,w1,w2],[w84,w0,w3,w4,w1,w2],[w70,w0,w3,w4,w1,w2],[w65,w0,w3,w4,w1,w2],[w22,w0,w3,w4,w1,w2],[w0,w28,w3,w4,w1,w2],[w0,w28,w4,w1,w2],[w0,w3,w4,w25,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 19) (nx := s34_x_5) (decHints s34_P 303 [0xb114b3b9b7bfb2b,0xb11eb0e030e0104c,0x4e00cce035e08b05,0x3368682e41e02e4,0x533003360e565330,0xe0201e20330333e,0x1035e00e21220e02,0x60cc0062622de01e,0x7660e261e10060e4,0x7226005b16cab122,0x616fc11e0403006,0x6221e08fc003032e,0x15c17104409c0072,0x6c1c12278860e21e,0x403006722700eb1,0x30060e01dbdb11e,0xdb2e0dbdb00ac083,0x3008722768678b,0x20e01e11e0403002,0x78871e021211e020,0x2012c81035e0ac0,0x12c72c2c10e030e,0xbc2e0ab6c6c1cde,0xc56e03e59e01e51e,0x4e00]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 10 = s34_d_6.length := rfl
def s34_d_7:=[[w0,w3,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 10) (nx := s34_x_6) (decHints s34_P 50 [0x42d04b00eb3b225b,0x9b8b1bbbb107b4,0x2bb1bb2104202b2,0xbbb0bb12d00fb0,0x4040]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 662979741899514
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s35_B s26_B s26_L (by decide +kernel)
def s35_Z : List SliceD := [(3689348814741910323,7,[0,2,3,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,3,4,5,6,7,9,11,12,14,17],[0,2,8,10,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,16384,131072]
def s35_QM : List Nat := [1,4,256,1024,8192,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_7:=[[w0,w3,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x20fe0]) s35_cfg (LevelN_nil true s35_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 8 := lowSearch s35_B s35_l_7 (by decide +kernel)

def s36_T : Nat := 863278256214440704
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,10,14),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s36_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s36_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s36_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s36_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (1085102592571150095,4,[0,3,4,1],false) := mkSlice (w := 0) s36_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s36_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (2459565876494606882,4,[3,4,2],false) := mkSlice (w := 1) s36_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s36_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_8 : SliceProp true s36_R s36_T (9838263505978427528,4,[3,4,2],false) := mkSlice (w := 3) s36_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_9 : SliceProp true s36_R s36_T (6148820867675914240,4,[2,1,3],false) := mkSlice (w := 16) s36_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_10 : SliceProp true s36_R s36_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s36_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_11 : SliceProp true s36_R s36_T (6124988953138320640,3,[4,1,2],true) := mkSlice (w := 8) s36_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_12 : SliceProp true s36_R s36_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s36_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_13 : SliceProp true s36_R s36_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s36_B s8_B s8_L (by decide +kernel)
def s36_Z : List SliceD := [(3689348814741910323,6,[0,3,4,2],false),(6148914691236517205,6,[2,1,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(1085102592571150095,4,[0,3,4,1],false),(18374966859414961920,4,[4,2,1,0],true),(2459565876494606882,4,[3,4,2],false),(4919131752989213764,4,[2,3,4],false),(9838263505978427528,4,[3,4,2],false),(6148820867675914240,4,[2,1,3],false),(3689292520605548544,4,[0,2,3],false),(6124988953138320640,3,[4,1,2],true),(14699973487531969536,3,[0,2,4],false),(14757170082422194176,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_13
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(6,[]),(0,[]),(3,[]),(1,[]),(5,[]),(2,[]),(9,[]),(10,[]),(6,[(2,0,2)]),(11,[]),(0,[(2,1,3)]),(1,[(3,0,2)]),(6,[(2,1,2)]),(6,[(3,2,0),(3,3,1)]),(6,[(0,0,2)]),(0,[(3,3,1),(3,4,2)]),(1,[(3,0,2),(3,4,3)]),(2,[(3,1,2),(3,4,3)]),(8,[(3,2,0),(3,3,1)]),(7,[]),(2,[(3,1,2)]),(6,[(0,1,2)]),(8,[(2,0,2)]),(8,[]),(12,[]),(0,[(0,1,3)]),(1,[(0,0,2)]),(2,[(0,2,3)]),(2,[(3,1,3)]),(8,[(2,1,2)]),(13,[]),(0,[(1,1,3)]),(2,[(0,1,2)]),(2,[(0,1,3)]),(8,[(0,0,2)]),(8,[(0,1,2)]),(1,[(3,0,2),(0,0,3)]),(2,[(3,1,3),(3,4,2)]),(8,[(3,2,1),(3,3,0)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[8,9,11,12,13,14,15,17,19,20,21,22,23,24,25,27],[0,1,2,3,4,5,6,7,10,16,18,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [256,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728]
def s36_QM : List Nat := [1,2,4,8,16,32,64,128,1024,65536,262144,67108864,268435456,536870912,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 40 40 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,1,3,5,4,7,6,8,9,41,2,14,40,42,47,10],[11,13,15,16,43,44,48,18,19,22,45,46,50,51,52,20],[21,23,49,12,17,24,25,26,28,29,30,61,62,63,64,27],[31,32,33,34,35,36,37,38,39,53,54,55,56,57,58,59],[60]]
def s36_d_3:=[[w120,w152,w3,w29],[w3,w92,w29,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3 := toC16 s36_d_3
theorem s36_n_3 : 2 = s36_d_3.length := rfl
def s36_d_4:=[[w120,w152,w0,w3,w4],[w120,w3,w124,w29,w1],[w210,w3,w29,w1,w2],[w54,w3,w92,w29,w1],[w54,w3,w29,w1,w263],[w152,w3,w29,w1,w2],[w211,w3,w29,w1,w2],[w0,w3,w4,w92,w1],[w3,w237,w29,w1,w2],[w3,w4,w92,w29,w1],[w3,w92,w29,w1],[w3,w92,w29,w1,w2],[w3,w245,w29,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 2) (nx := s36_x_3) (decHints s36_P 21 [0x1b9bd9db0b91b91b,0x5db1e0bdb0bdbdd9,149]) s36_cfg s36_l_3 s36_n_3 rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 13 = s36_d_4.length := rfl
def s36_d_5:=[[w120,w0,w3,w124,w4,w1],[w120,w3,w4,w29,w1,w2],[w210,w0,w3,w4,w1,w2],[w54,w55,w0,w3,w1,w2],[w54,w0,w3,w124,w1,w2],[w54,w0,w3,w4,w92,w1],[w54,w0,w3,w4,w1,w263],[w54,w3,w4,w29,w1,w2],[w54,w3,w29,w1,w2],[w152,w0,w3,w4,w1,w2],[w55,w0,w3,w41,w1,w2],[w55,w3,w4,w29,w1,w2],[w55,w3,w29,w1,w2],[w211,w0,w3,w4,w1,w2],[w0,w3,w237,w4,w1,w2],[w0,w3,w4,w92,w1],[w0,w3,w4,w92,w1,w2],[w0,w3,w4,w245,w1,w2],[w0,w3,w4,w1,w252,w2],[w0,w3,w4,w1,w257,w2],[w0,w3,w4,w1,w397,w2],[w3,w41,w29,w1,w2],[w3,w124,w29,w1,w2],[w3,w4,w29,w248,w1,w2],[w3,w4,w29,w1,w25,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 13) (nx := s36_x_4) (decHints s36_P 124 [0xb3b903c14c1b793b,0x5d79b2cb8b827722,0xc8086c7c54c1ab3b,0x81c2c9bab2b00446,0xb1bfb3b611e86c0e,0xb00bb2b4406bfc76,0x9ccdbb0c56bfc0e6,0x8bcb0b9c1c7c0b8b,0x163c162ccb8b8bcb,0x804b09d0e7b003b,0x50ad0eeb007b7b0c,0x4c12b0955eb50fb0,8]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 25 = s36_d_5.length := rfl
def s36_d_6:=[[w77,w0,w3,w4,w1,w2],[w120,w0,w3,w4,w1,w2],[w54,w0,w3,w4,w1,w2],[w55,w0,w3,w4,w1,w2],[w0,w3,w41,w4,w1,w2],[w0,w3,w124,w4,w1,w2],[w0,w3,w4,w248,w1,w2],[w0,w3,w4,w1,w25,w2],[w3,w4,w29,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 25) (nx := s36_x_5) (decHints s36_P 310 [0x1100660044001100,0xe04b4b30f02030e0,0x36631411430e0331,0x95523220320f0113,0x1140e2321b337bc5,0xb00331665c6115b4,0x8c00f10ffb0e20c2,0x5b5b5c88cbb3b85b,0x6141149bab30305c,0xc0e500fd332b2216,0xb1cec1e7ec7553c2,0x4041010cc4d20209,0x1016060e00d07b0,0xed0205b0e07dcc0e,0x4041010551c0e030,0x101606025001d050,0x7c030e08d77070e0,0x2d551b20020ab020,0xdc761617dc14145,0xb4b31e23222b050f,0x1336dbc14144b3d4,0x35b30306361313,0x8e1011ac1032240f,0xb3b03d0d0142e1ac,0x52d7e13c2c051d0b,149]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 9 = s36_d_6.length := rfl
def s36_d_7:=[[w0,w3,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 9) (nx := s36_x_6) (decHints s36_P 48 [0x414144bb14a11411,0xa1aa1aa16a112141,0x2fb2b1b3baba1a16,0x9220c9b2]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def s37_T : Nat := 12042856372553962
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s37_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s37_B s30_B s30_L (by decide +kernel)
def s37_Z : List SliceD := [(12297829382473034410,4,[4,3,2,1],true),(14757395258967641292,4,[0,2,3,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,3,5,6,7,11,14,15,17,19,21],[0,2,4,8,9,10,12,13,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [2,8,32,64,128,2048,16384,32768,131072,524288,2097152]
def s37_QM : List Nat := [1,4,16,256,512,1024,4096,8192,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 2 2 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,1]]
def s37_d_5:=[[w0,w3,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 4 [0x1e011]) s37_cfg (LevelN_nil true s37_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T : Nat := 16927042948764856288
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (71777214294589695,5,[2,1,0,4],false) := mkSlice (w := 0) s38_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s38_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s38_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s38_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (14757395258967641292,4,[2,0,3,4],false) := mkSlice (w := 2) s38_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_5 : SliceProp true s38_R s38_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s38_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_6 : SliceProp true s38_R s38_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s38_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_7 : SliceProp true s38_R s38_T (281470681808895,4,[3,2,1,0],false) := mkSlice (w := 0) s38_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_8 : SliceProp true s38_R s38_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s38_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_9 : SliceProp true s38_R s38_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s38_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_10 : SliceProp true s38_R s38_T (6124988953138320640,3,[4,2,1],true) := mkSlice (w := 8) s38_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_11 : SliceProp true s38_R s38_T (93823560602965,3,[1,3,2],false) := mkSlice (w := 0) s38_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_12 : SliceProp true s38_R s38_T (56294136361779,3,[0,3,2],false) := mkSlice (w := 0) s38_B s6_B s6_L (by decide +kernel)
def s38_Z : List SliceD := [(71777214294589695,5,[2,1,0,4],false),(18446462603027742720,5,[0,1,2,3],false),(6148914691236517205,4,[1,2,3,4],false),(3689348814741910323,4,[0,3,2,4],false),(14757395258967641292,4,[2,0,3,4],false),(1085102592571150095,4,[0,3,1,4],false),(18374966859414961920,4,[4,2,1,0],true),(281470681808895,4,[3,2,1,0],false),(71776119077928960,4,[0,1,2],false),(868082074056920076,3,[0,3,4],false),(6124988953138320640,3,[4,2,1],true),(93823560602965,3,[1,3,2],false),(56294136361779,3,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_12
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(1,[]),(0,[]),(2,[]),(3,[]),(4,[]),(9,[]),(8,[]),(6,[]),(7,[]),(10,[]),(11,[]),(12,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[7,8,9,10,11,13,14,19,21,22,25,27,30,31],[0,2,3,12,17,18,20,24,26])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [128,256,512,1024,2048,8192,16384,524288,2097152,4194304,33554432,134217728,1073741824,2147483648]
def s38_QM : List Nat := [1,4,8,4096,131072,262144,1048576,16777216,67108864]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 13 13 511 14 9 512 (ofL [18049651735527937,144397213884223496]) (ofL [1152921504606846975,1152921504606846975,63]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0,1,2,6,7,4,3,5,9,8,10,11,12,13,16,29],[17,18,20,22,24,25,14,15,19,21,23,26,27,28,30,34],[35,36,38,39,40,31,32,33,37,42,44,50,60,61,62,75],[76,77,41,43,45,46,47,48,49,51,52,53,54,55,56,57],[58,59,63,64,65,66,67,68,69,70,71,72,73,74,78,79]]
def s38_d_3:=[[w0,w109,w25,w88]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3 := toC16 s38_d_3
theorem s38_n_3 : 1 = s38_d_3.length := rfl
def s38_d_4:=[[w54,w0,w109,w4,w2],[w295,w0,w3,w4,w2],[w297,w0,w3,w4,w2],[w55,w0,w3,w29,w25],[w83,w0,w4,w255,w2],[w173,w0,w29,w25,w2],[w302,w0,w3,w4,w2],[w70,w153,w3,w25,w2],[w327,w0,w3,w4,w2],[w0,w337,w4,w1,w2],[w0,w109,w4,w1,w88],[w0,w109,w4,w25,w2],[w0,w109,w29,w25,w2],[w0,w3,w355,w4,w1],[w0,w3,w4,w1,w399],[w0,w3,w247,w1,w88],[w0,w3,w29,w25,w88]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 1) (nx := s38_x_3) (decHints s38_P 4 [0xe2b43]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 17 = s38_d_4.length := rfl
def s38_d_5:=[[w32,w83,w0,w4,w1,w2],[w11,w54,w0,w3,w4,w2],[w11,w0,w3,w4,w1,w88],[w54,w55,w0,w3,w4],[w54,w84,w0,w3,w4,w2],[w54,w65,w0,w3,w4,w2],[w54,w0,w3,w4,w29,w2],[w296,w0,w3,w4,w1,w2],[w55,w0,w3,w4,w29,w1],[w55,w0,w3,w4,w1],[w55,w0,w3,w4,w1,w382],[w55,w0,w3,w4,w1,w113],[w55,w0,w3,w4,w1,w25],[w55,w0,w3,w4,w25],[w55,w0,w3,w4,w25,w2],[w212,w3,w4,w1,w2],[w83,w65,w0,w4,w1,w2],[w83,w0,w183,w4,w1,w2],[w173,w0,w4,w29,w1,w2],[w173,w0,w4,w1,w2],[w304,w0,w3,w4,w1],[w84,w0,w3,w4,w1,w88],[w84,w0,w3,w4,w25,w2],[w84,w0,w4,w111,w1,w2],[w134,w0,w4,w1,w2],[w70,w153,w3,w4,w1,w2],[w70,w227,w3,w4,w1,w2],[w70,w0,w3,w25,w2],[w307,w0,w3,w4,w1,w2],[w153,w0,w3,w4,w25,w2],[w314,w0,w3,w4,w1],[w65,w0,w3,w4,w1,w88],[w0,w335,w3,w4,w1],[w0,w338,w3,w4,w1,w2],[w0,w109,w4,w29,w1,w2],[w0,w109,w4,w1,w2],[w0,w345,w3,w4,w25,w2],[w0,w183,w3,w4,w25,w2],[w0,w3,w352,w4,w1],[w0,w3,w353,w4,w1],[w0,w3,w185,w4,w1,w2],[w0,w3,w4,w362,w1,w2],[w0,w3,w4,w363,w1,w2],[w0,w3,w4,w365,w1,w2],[w0,w3,w4,w367,w1,w2],[w0,w3,w4,w247,w1,w2],[w0,w3,w4,w371,w1,w2],[w0,w3,w4,w29,w1,w2],[w0,w3,w4,w29,w1,w88],[w0,w3,w4,w29,w25,w2],[w0,w3,w4,w372,w1,w2],[w0,w3,w4,w1,w252],[w0,w3,w4,w1,w390],[w0,w3,w4,w1,w395],[w0,w3,w4,w253,w2],[w0,w3,w4,w384,w2],[w0,w3,w4,w385,w2],[w0,w3,w4,w139,w2],[w0,w3,w4,w61,w2],[w0,w3,w4,w255,w2],[w0,w3,w4,w257,w25,w2],[w0,w3,w4,w398,w2],[w0,w3,w4,w25,w2],[w0,w3,w4,w25,w88],[w0,w3,w29,w25,w2],[w0,w159,w4,w1,w2],[w3,w185,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 17) (nx := s38_x_4) (decHints s38_P 233 [0x18032ba300404432,0x440c80e013b31b9,0xb148b1e04400303b,0xe08b1e01e3776b55,0xa00a0a0a147b1411,0x72e02c1e07beb97b,0xb91bfb2b9b55ab0e,0x3533883373661e0d,0x5502981092509755,0x3fba7508a75162ca,0x298153b4b39b04b,0x77473a781c49442e,0x84bb9445e0491e34,0x954455b5845a6e06,0xb00200a1e04984cb,0x33404034304404,0x1e00b600226babaa,0x1e035530035]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_x_5 := toC16 s38_d_5
theorem s38_n_5 : 67 = s38_d_5.length := rfl
def s38_d_6:=[[w26,w0,w3,w4,w1,w2],[w32,w0,w3,w4,w1,w2],[w77,w0,w3,w4,w1,w2],[w11,w0,w3,w4,w1,w2],[w133,w0,w3,w4,w1,w2],[w54,w0,w3,w4,w2],[w55,w0,w3,w4,w1],[w55,w0,w3,w4,w1,w2],[w48,w0,w3,w4,w1,w2],[w83,w0,w3,w4,w1,w2],[w303,w0,w3,w4,w1,w2],[w84,w0,w3,w4,w1,w2],[w70,w0,w3,w4,w1,w2],[w153,w0,w3,w4,w1,w2],[w65,w0,w3,w4,w1,w2],[w22,w0,w3,w4,w1,w2],[w227,w0,w3,w4,w1,w2],[w0,w28,w3,w4,w1,w2],[w0,w183,w3,w4,w1,w2],[w0,w3,w186,w4,w1,w2],[w0,w3,w124,w4,w1,w2],[w0,w3,w4,w29,w1,w2],[w0,w3,w4,w111,w1,w2],[w0,w3,w4,w1,w113,w2],[w0,w3,w4,w1,w79,w2],[w0,w3,w4,w1,w25,w2],[w0,w3,w4,w1,w88],[w0,w3,w4,w25,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 67) (nx := s38_x_5) (decHints s38_P 868 [0x16260610f0567622,0x5a6240b429226241,0xa4115250520f0226,0x1b4295422522b55,0x1004d20e0507060a,0x61e021e0a80f4001,0x63811626921d6567,0x65360bcbbba0660,0x5505331152532750,0x336b1e24d9e21e30,0x403301e40bbdb05b,0xb80b83b40440343,0x30b48fb40e11b338,0x40b9b400beb01b3,0xb400cab031b34033,0x2442115775680b63,0xe1041c3118811800,0x2063070e64114100,0x50e6fd860e166269,0x60ad01e3730b663,0x11002200b0f91e07,0xc2b7050074bed800,0x73011670b61e073,0xe1574730b7152742,0x20530f0667531330,0x5a56c56568115259,0x701d01b4c5b5c0b5,0x1002200c0f91e050,0xa07c8c06009d8001,0x840f05775111e09c,0xb1b162244d0f4820,0x4ec180e16447c0b0,0x920650f050e64181,0x6ba4b56656811626,0xc50031f700600bfc,0x11002200e0f91e0d,0x11e00b60e068d800,0x626420660f056761,0x14a60e1468c661b1,0x2c0641f000f0148,0x2200f0f91e05035,0x35530e05cc800110,0x118150b560b61e0,0x5225501f4520570f,0x48140d50e1453c51,0x7661b1b330e56561,0x182972037070ba73,0x2e0570060b01e371,0x10e08b10220021f4,0x7cdbd50e06063300,0xdba6da3d66bcac75,0x66c781182992eb2d,0x21e3550e05057d67,0x5750e26227118297,0xf49629b47b090297,0x273a676a74114190,0x20e307023470e252,0x2aa71171a0f47245,0x75752932a696299,0x14424200ab42e202,0xe40cb2d04c33fc41,0x3e1343403303e11,0xc33a2e18b14405d4,0x4aa99a9c0a6d3d05,0x430d393dd0330ec4,0x11f0c1c05d400e23,0x944]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_x_6 := toC16 s38_d_6
theorem s38_n_6 : 28 = s38_d_6.length := rfl
def s38_d_7:=[[w0,w3,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 28) (nx := s38_x_6) (decHints s38_P 44 [0xab3b4c2c9bebbc1c,0x5c3c0c114b22b6c2,0xfb11ac2bbdc28b5b,0x18c1cc6b2cb9c7c2,0x4112db7b]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def stop_T : Nat := 94188667063946
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10),(4,7,23),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,1,3,5,4],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,2,3,5,4],false) := mkSlice (w := 2) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,8,[1,2,5,0,3],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,3,5,2,4],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,8,[4,3,5,2,1],true) := mkSlice (w := 1) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,7,[0,1,2,5,4],false) := mkSlice (w := 8) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (868082074056920076,7,[0,3,5,4],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4294967295,6,[0,1,3,2,4],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (217020518514230019,6,[0,3,4,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1080880403494997760,6,[0,1,5,4],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (16557098929935,6,[1,0,3,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (56294136361779,6,[5,2,0,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (264913582878960,6,[1,5,3,0],false) := mkSlice (w := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (9838263505978427528,5,[4,3,5,2],true) := mkSlice (w := 3) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (723401728380766730,5,[5,3,4,1],true) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3472328296227680304,5,[5,3,0,4],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (13889313184910721216,5,[0,3,5,4],false) := mkSlice (w := 6) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3674993371882992384,5,[0,5,2,4],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (280375465148160,5,[1,2,5,0],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (47851476196393130,4,[4,2,5,1],true) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14355442858917939,4,[0,5,2,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,5,0,4],false) := mkSlice (w := 12) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (187647121205930,4,[3,5,2,1],true) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (2863311530,4,[4,2,3,1],true) := mkSlice (w := 1) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (3435973836,4,[0,3,2,4],false) := mkSlice (w := 2) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (252645135,4,[0,1,3,4],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (65535,4,[1,0,3,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (578721382704613384,4,[3,4,5],true) := mkSlice (w := 3) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (217020518463700992,4,[0,3,4],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (13245679143948,4,[0,3,5],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (868082073854803968,4,[0,3,4],false) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3472328295419215872,4,[0,3,4],false) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (216176080698999552,4,[0,4,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3311419785987,4,[0,3,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (52982716575792,4,[5,3,0],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (211930866303168,4,[0,3,5],false) := mkSlice (w := 6) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (56075093029632,4,[5,2,0],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (16492674420480,4,[1,0,5],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (13889313181676863488,4,[0,3,4],false) := mkSlice (w := 38) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (9570295239278626,3,[4,2,5],true) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (37529424241186,3,[3,2,5],true) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (176609055252640,3,[1,5,3],false) := mkSlice (w := 5) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (263882790727680,3,[1,5,0],false) := mkSlice (w := 12) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (2852170240,3,[4,2,1],true) := mkSlice (w := 9) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (251662080,3,[0,1,4],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(1085102592571150095,9,[0,1,3,5,4],false),(14757395258967641292,8,[0,2,3,5,4],false),(281470681808895,8,[1,2,5,0,3],false),(3689348814741910323,8,[0,3,5,2,4],false),(12297829382473034410,8,[4,3,5,2,1],true),(18374966859414961920,7,[0,1,2,5,4],false),(868082074056920076,7,[0,3,5,4],false),(4294967295,6,[0,1,3,2,4],false),(217020518514230019,6,[0,3,4,5],false),(1080880403494997760,6,[0,1,5,4],false),(16557098929935,6,[1,0,3,5],false),(56294136361779,6,[5,2,0,3],false),(264913582878960,6,[1,5,3,0],false),(9838263505978427528,5,[4,3,5,2],true),(723401728380766730,5,[5,3,4,1],true),(3472328296227680304,5,[5,3,0,4],false),(13889313184910721216,5,[0,3,5,4],false),(3674993371882992384,5,[0,5,2,4],false),(280375465148160,5,[1,2,5,0],false),(47851476196393130,4,[4,2,5,1],true),(14355442858917939,4,[0,5,2,4],false),(17294086455919964160,4,[1,5,0,4],false),(187647121205930,4,[3,5,2,1],true),(2863311530,4,[4,2,3,1],true),(3435973836,4,[0,3,2,4],false),(252645135,4,[0,1,3,4],false),(4278255360,4,[0,1,2,4],false),(65535,4,[1,0,3,2],false),(578721382704613384,4,[3,4,5],true),(217020518463700992,4,[0,3,4],false),(13245679143948,4,[0,3,5],false),(868082073854803968,4,[0,3,4],false),(3472328295419215872,4,[0,3,4],false),(216176080698999552,4,[0,4,5],false),(3311419785987,4,[0,3,5],false),(52982716575792,4,[5,3,0],false),(211930866303168,4,[0,3,5],false),(56075093029632,4,[5,2,0],false),(16492674420480,4,[1,0,5],false),(13889313181676863488,4,[0,3,4],false),(9570295239278626,3,[4,2,5],true),(37529424241186,3,[3,2,5],true),(176609055252640,3,[1,5,3],false),(263882790727680,3,[1,5,0],false),(202116108,3,[0,3,4],false),(2852170240,3,[4,2,1],true),(251662080,3,[0,1,4],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(29,[]),(23,[]),(9,[]),(19,[]),(12,[]),(18,[]),(26,[]),(45,[]),(17,[]),(11,[]),(27,[]),(15,[]),(25,[]),(4,[]),(2,[]),(13,[]),(10,[]),(20,[]),(14,[]),(16,[]),(32,[]),(6,[]),(22,[]),(28,[]),(38,[]),(35,[]),(37,[]),(24,[]),(0,[]),(3,[]),(36,[]),(40,[]),(21,[]),(8,[]),(31,[]),(42,[]),(29,[(2,0,2)]),(33,[]),(2,[(3,2,3)]),(30,[]),(29,[(2,1,2)]),(32,[(2,0,2)]),(34,[]),(4,[(1,2,3)]),(4,[(1,0,2)]),(12,[(0,2,3)]),(43,[]),(11,[(3,0,2)]),(41,[]),(4,[(0,1,2)]),(12,[(3,1,3)]),(44,[]),(4,[(3,0,1)]),(12,[(0,1,2)]),(2,[(0,2,3)]),(2,[(0,3,4)]),(4,[(1,2,4)]),(46,[]),(4,[(2,1,2)]),(4,[(3,2,4)]),(4,[(1,2,4),(3,0,1)]),(6,[(0,0,2)]),(2,[(3,2,4)]),(12,[(3,1,2)]),(4,[(3,0,2)]),(12,[(0,1,3)]),(29,[(1,1,2)]),(10,[(2,1,3)]),(0,[(0,0,3)]),(2,[(0,2,4)]),(39,[]),(2,[(1,0,2)]),(5,[(1,1,3)]),(36,[(2,0,2)]),(4,[(0,1,2),(1,5,0)]),(29,[(2,0,2),(2,1,2)]),(1,[(0,0,2)]),(2,[(1,0,2),(3,2,3)]),(2,[(2,3,2),(3,5,4)]),(1,[(2,0,4)]),(4,[(1,2,3),(3,0,1)]),(4,[(3,1,2)]),(36,[(0,0,2)]),(1,[(0,2,3)]),(3,[(0,0,1)]),(29,[(1,0,2)]),(36,[(0,1,2)]),(4,[(1,2,3),(1,2,4)]),(0,[(0,2,3)]),(1,[(2,2,4)]),(9,[(2,0,2)]),(32,[(2,1,2)]),(1,[(2,3,4)]),(3,[(1,2,3)]),(4,[(1,0,1)]),(6,[(0,0,1)]),(11,[(0,0,2)]),(32,[(1,1,2)]),(1,[(0,0,3),(1,5,4)]),(31,[(2,0,2)]),(36,[(2,1,2)]),(4,[(1,0,2),(1,2,3)]),(1,[(1,2,4)]),(1,[(2,0,3)]),(3,[(2,0,3)]),(1,[(0,0,3),(3,5,2)]),(4,[(1,0,2),(1,2,4)]),(1,[(2,0,2)]),(4,[(1,1,2)]),(2,[(3,2,3),(0,2,4)]),(37,[(3,1,2)]),(1,[(2,0,3),(2,0,4)]),(3,[(1,3,2),(0,0,5)]),(32,[(2,0,2),(2,1,2)]),(4,[(3,2,3)]),(9,[(1,1,2)]),(32,[(1,0,2)]),(1,[(2,0,3),(2,2,4)]),(1,[(2,2,4),(0,0,3)]),(2,[(1,0,2),(0,3,4)]),(1,[(3,2,3)]),(6,[(0,1,2)]),(10,[(0,1,3)]),(11,[(0,0,3)]),(37,[(1,0,1)]),(1,[(2,0,4),(2,2,4)]),(1,[(2,2,4),(0,0,2)]),(1,[(3,4,3),(3,5,0)]),(2,[(0,4,2),(2,3,5)]),(4,[(1,1,2),(3,0,1)]),(0,[(2,1,3)]),(3,[(0,1,2)]),(1,[(0,0,2),(2,5,4)]),(1,[(2,0,4),(3,5,2)]),(0,[(0,0,2)]),(11,[(0,2,3)]),(1,[(0,0,3),(1,5,2)]),(4,[(3,2,3),(3,0,1)]),(6,[(0,0,2),(3,4,1)]),(3,[(0,0,2)]),(0,[(0,2,3),(2,0,5)]),(1,[(0,2,3),(1,5,4)]),(2,[(1,0,2),(3,2,4)]),(3,[(1,2,3),(0,0,1)]),(4,[(1,0,2),(3,2,4)]),(1,[(2,0,3),(2,0,4),(2,2,4)]),(2,[(3,3,4)]),(6,[(2,0,1)]),(29,[(0,0,1)]),(1,[(0,2,3),(2,0,5)]),(1,[(3,4,3),(3,5,2)]),(3,[(0,0,1),(3,5,2)]),(4,[(3,1,2),(1,5,0)]),(4,[(0,0,1)]),(17,[(2,0,1)]),(0,[(1,3,4),(0,0,3)]),(1,[(0,0,2),(1,5,4)]),(1,[(1,2,4),(0,0,5)]),(1,[(3,2,3),(3,5,0)]),(2,[(3,2,3),(3,2,4)]),(4,[(1,2,4),(0,0,1)]),(4,[(1,0,2),(1,2,3),(1,2,4)]),(20,[(1,1,2)]),(35,[(0,1,2)]),(0,[(0,0,3),(1,5,4)]),(1,[(1,2,4),(0,0,2)]),(1,[(1,2,4),(0,0,3)]),(1,[(2,0,3),(1,2,4)]),(4,[(1,1,2),(3,0,5)]),(4,[(1,2,3),(3,2,4)]),(6,[(0,1,2),(2,0,4)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(4,[(0,0,2)]),(15,[(0,1,2)]),(17,[(0,0,1)]),(29,[(2,0,1)]),(0,[(0,0,3),(3,5,2)]),(1,[(1,2,4),(0,5,3)]),(1,[(2,0,4),(0,5,2)]),(2,[(1,0,2),(0,2,3)]),(2,[(1,0,2),(3,3,4)]),(4,[(1,2,3),(3,0,2)]),(11,[(0,3,0),(2,2,4)]),(1,[(1,2,4),(0,5,3),(2,0,6)]),(1,[(2,0,3),(1,2,4),(3,5,6)]),(0,[(2,0,3)]),(0,[(2,2,3)]),(4,[(2,0,2)]),(6,[(3,1,2)]),(0,[(0,0,2),(3,5,3)]),(0,[(0,2,3),(1,5,4)]),(0,[(2,0,4),(0,5,3)]),(4,[(1,0,2),(0,1,5)]),(4,[(3,0,2),(1,5,3)]),(4,[(3,1,2),(0,0,1)]),(1,[(0,0,3),(1,2,4),(3,5,6)]),(4,[(1,3,2),(1,0,2),(0,1,6)]),(0,[(2,3,4)]),(9,[(2,0,3)]),(31,[(2,1,2)]),(0,[(2,0,3),(0,2,3)]),(0,[(2,0,3),(1,5,4)]),(0,[(2,0,3),(2,3,4)]),(0,[(2,0,3),(3,5,2)]),(0,[(2,0,4),(0,2,3)]),(0,[(2,1,3),(0,0,2)]),(0,[(2,2,3),(0,0,3)]),(0,[(3,4,3),(3,5,0)]),(0,[(3,4,3),(3,5,2)]),(1,[(2,0,2),(1,5,4)]),(1,[(2,2,4),(2,0,2)]),(1,[(2,2,4),(3,5,0)]),(1,[(3,2,3),(1,5,4)]),(2,[(0,3,2),(3,5,4)]),(2,[(0,3,4),(1,5,2)]),(2,[(1,0,2),(0,2,4)]),(2,[(3,2,4),(0,2,3)]),(4,[(0,1,2),(1,3,5)]),(4,[(1,3,2),(0,1,5)]),(4,[(3,2,4),(3,2,3)]),(6,[(0,0,2),(1,4,3)]),(12,[(2,3,1),(3,4,2)]),(36,[(2,0,2),(3,3,1)]),(0,[(2,0,3),(0,2,3),(1,6,4)]),(0,[(2,0,3),(2,0,4),(0,2,3)]),(0,[(2,0,3),(3,5,2),(1,6,4)]),(0,[(2,0,4),(0,2,3),(2,0,6)]),(2,[(2,3,2),(3,5,4),(1,0,2)]),(0,[(1,3,4)]),(0,[(2,0,4)]),(0,[(2,2,4)]),(0,[(3,0,3)]),(6,[(2,0,2)]),(6,[(2,0,3)]),(6,[(2,1,3)]),(6,[(2,2,3)]),(29,[(0,0,2)]),(31,[(1,1,2)]),(32,[(0,0,2)]),(32,[(3,0,1)]),(33,[(0,0,2)]),(38,[(1,0,2)]),(40,[(1,1,2)]),(0,[(0,0,2),(2,5,4)]),(0,[(1,0,3),(2,0,4)]),(0,[(1,4,3),(0,2,5)]),(0,[(2,0,3),(2,0,4)]),(0,[(2,0,3),(2,2,4)]),(0,[(2,0,4),(3,5,2)]),(0,[(2,1,3),(2,2,4)]),(0,[(2,2,3),(1,5,4)]),(0,[(2,2,3),(2,2,4)]),(0,[(2,2,4),(0,0,3)]),(1,[(3,4,3),(1,5,2)]),(2,[(2,3,2),(1,5,4)]),(3,[(0,0,1),(0,5,2)]),(3,[(0,0,2),(1,5,4)]),(3,[(0,1,2),(0,0,2)]),(3,[(0,1,2),(2,0,5)]),(3,[(2,0,4),(0,5,2)]),(3,[(3,4,2),(3,5,0)]),(6,[(0,1,2),(1,4,3)]),(6,[(2,0,2),(2,0,3)]),(6,[(2,0,2),(2,1,3)]),(6,[(2,1,3),(0,0,2)]),(11,[(0,0,3),(0,0,2)]),(11,[(0,2,3),(0,4,0)]),(11,[(0,2,3),(3,4,0)]),(12,[(0,3,2),(3,4,1)]),(0,[(0,0,2),(0,5,3),(1,6,4)]),(0,[(0,0,3),(3,5,2),(2,2,4)]),(0,[(0,0,3),(3,5,2),(2,6,4)]),(0,[(2,0,3),(2,0,4),(2,2,4)]),(0,[(2,0,4),(0,2,3),(1,5,6)]),(0,[(2,0,4),(0,2,3),(2,5,6)]),(0,[(2,0,4),(0,5,3),(1,5,3)]),(0,[(2,0,4),(0,5,3),(1,6,4)]),(0,[(2,0,4),(3,5,3),(2,0,3)]),(0,[(2,2,3),(2,2,4),(0,0,3)]),(2,[(0,3,2),(3,5,4),(1,0,2)]),(2,[(1,0,2),(0,4,2),(2,3,6)]),(2,[(2,3,2),(1,5,4),(1,0,2)]),(3,[(0,0,1),(0,5,2),(1,6,4)]),(4,[(1,4,2),(1,0,2),(0,1,6)]),(6,[(2,0,2),(2,0,3),(2,1,3)]),(3,[(2,0,1)]),(3,[(2,0,4)]),(3,[(2,1,4)]),(3,[(2,2,4)]),(3,[(3,1,2)]),(4,[(2,0,1)]),(10,[(1,1,3)]),(12,[(2,1,3)]),(32,[(0,0,1)]),(32,[(0,1,2)]),(0,[(0,0,2),(0,5,3)]),(0,[(0,0,2),(1,5,3)]),(0,[(0,0,2),(1,5,4)]),(0,[(0,2,3),(0,0,3)]),(0,[(0,2,3),(2,1,5)]),(0,[(1,3,4),(0,0,2)]),(0,[(1,4,3),(0,0,5)]),(0,[(2,0,4),(0,5,2)]),(0,[(2,0,4),(1,5,3)]),(0,[(2,0,4),(2,2,4)]),(0,[(2,0,4),(2,5,3)]),(0,[(2,0,4),(3,5,3)]),(0,[(2,1,3),(0,2,3)]),(0,[(2,1,3),(2,0,4)]),(0,[(2,1,3),(2,3,4)]),(0,[(2,2,3),(2,0,4)]),(0,[(2,2,3),(3,5,0)]),(0,[(2,2,4),(0,0,2)]),(0,[(2,2,4),(0,5,3)]),(0,[(3,4,3),(3,5,1)]),(1,[(2,0,4),(0,2,3)]),(1,[(2,0,4),(0,5,3)]),(2,[(0,2,4),(3,3,4)]),(2,[(2,4,2),(0,3,5)]),(2,[(2,4,2),(3,5,3)]),(3,[(0,0,1),(1,5,4)]),(3,[(0,1,2),(1,5,4)]),(3,[(1,2,3),(2,0,1)]),(3,[(1,2,3),(2,0,4)]),(3,[(1,2,3),(2,1,4)]),(3,[(1,2,3),(2,2,4)]),(3,[(2,0,1),(3,5,2)]),(3,[(2,0,4),(2,0,3)]),(3,[(2,0,4),(3,5,2)]),(3,[(2,2,4),(0,0,1)]),(3,[(2,2,4),(0,0,2)]),(3,[(3,1,2),(3,5,0)]),(3,[(3,4,2),(3,5,1)]),(4,[(0,1,2),(2,4,5)]),(4,[(1,0,2),(2,5,1)]),(4,[(1,0,2),(3,2,3)]),(4,[(3,0,2),(3,5,4)]),(6,[(0,0,1),(2,4,3)]),(6,[(2,0,3),(2,1,3)]),(6,[(2,0,3),(3,4,1)]),(6,[(2,1,3),(0,0,1)]),(6,[(3,1,2),(3,4,0)]),(9,[(1,2,3),(0,0,4)]),(12,[(0,3,2),(1,1,4)]),(0,[(0,0,2),(2,5,4),(2,1,3)]),(0,[(0,0,2),(2,5,4),(3,6,2)]),(0,[(0,2,3),(2,1,5),(1,5,4)]),(0,[(1,0,3),(2,0,4),(2,2,4)]),(0,[(1,4,3),(0,0,5),(3,6,2)]),(0,[(1,4,3),(0,2,5),(2,0,6)]),(0,[(2,0,4),(2,5,3),(3,5,3)]),(0,[(2,0,4),(2,5,3),(3,6,2)]),(0,[(2,0,4),(3,5,2),(0,2,3)]),(0,[(2,0,4),(3,5,2),(2,1,3)]),(0,[(2,0,4),(3,5,2),(2,2,4)]),(0,[(2,1,3),(0,2,3),(1,6,4)]),(0,[(2,1,3),(2,0,4),(2,2,4)]),(0,[(2,1,3),(2,2,4),(0,0,2)]),(0,[(2,2,3),(2,0,4),(2,2,4)]),(0,[(2,2,3),(3,5,0),(1,6,4)]),(0,[(2,2,4),(2,2,3),(3,6,0)]),(1,[(2,0,4),(0,2,3),(2,5,6)]),(3,[(0,0,1),(1,5,4),(1,3,2)]),(3,[(0,0,1),(3,4,2),(1,6,5)]),(3,[(0,0,1),(3,5,2),(1,6,4)]),(3,[(1,2,3),(2,2,4),(0,0,1)]),(3,[(1,3,2),(0,0,5),(1,6,4)]),(3,[(1,3,2),(0,0,5),(3,4,2)]),(3,[(1,3,2),(3,4,2),(3,6,0)]),(3,[(1,3,2),(3,4,2),(3,6,1)]),(4,[(1,0,2),(1,2,3),(3,2,4)]),(4,[(1,3,2),(1,0,2),(3,1,6)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,7,9,10,11,14,15,17,19,25,33,35,37,39,44,46],[2,5,8,12,13,16,23,24,27,29,30,31,38,43,45,51,54,57,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,128,512,1024,2048,16384,32768,131072,524288,33554432,8589934592,34359738368,137438953472,549755813888,17592186044416,70368744177664]
def stop_QM : List Nat := [4,32,256,4096,8192,65536,8388608,16777216,134217728,536870912,1073741824,2147483648,274877906944,8796093022208,35184372088832,2251799813685248,18014398509481984,144115188075855872,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 374 374 524287 17 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,35184439197824,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8388607]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0,2,3,8,4,5,7,6,11,21,26,10,13,25,16],[9,27,31,23,18,14,37,12,20,36,24,22,32,19,41,42],[39,46,45,35,44,62,28,17,61,50,53,57,38,54,47,60],[49,52,58,59,75,56,51,48,55,67,15,63,66,65,73,72],[74,70,76,64,78,87,33,77,83,81,82,102,125,79,86,80],[88,84,85,30,71,92,99,94,101,111,113,95,96,97,106,107],[375,381,93,98,100,374,378,379,43,68,89,90,105,109,114,376],[377,406,437,40,91,112,133,134,382,391,400,402,413,424,425,432],[439,448,104,115,116,124,126,129,130,144,386,388,390,399,401,405],[408,409,410,414,420,421,436,460,462,117,122,137,138,143,380,389],[393,395,403,407,412,422,428,431,434,435,442,447,452,455,527,120],[128,132,136,139,383,385,394,404,411,415,416,419,423,427,433,438],[440,449,450,457,458,459,464,525,108,110,121,123,145,146,149,153],[162,384,387,392,397,417,418,429,430,444,451,453,454,461,465,469],[472,483,485,29,69,103,118,119,127,131,140,141,142,152,163,164],[396,398,426,441,443,445,446,456,463,468,474,477,479,480,481,482],[484,490,494,496,505,507,508,509,510,515,518]]
def stop_d_4:=[[w10,w23,w4,w93,w2],[w10,w6,w9,w4,w93],[w10,w4,w112,w2,w7],[w116,w4,w20,w2,w7],[w23,w11,w93,w2,w5],[w6,w9,w11,w93,w5],[w166,w0,w51,w7,w8],[w31,w20,w2,w7,w8],[w0,w51,w391,w2,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 9 = stop_d_4.length := rfl
def stop_d_5:=[[w38,w10,w6,w9,w1,w7],[w38,w6,w60,w1,w2,w7],[w38,w6,w1,w52,w7],[w38,w0,w1,w2,w81,w7],[w10,w50,w4,w20,w2,w7],[w10,w23,w4,w37,w2,w7],[w10,w6,w9,w4,w20,w7],[w10,w6,w9,w4,w37,w7],[w10,w6,w9,w1,w7,w8],[w10,w6,w146,w4,w1,w7],[w10,w6,w3,w192,w1,w2],[w10,w6,w4,w250,w1,w2],[w10,w6,w4,w126,w1,w2],[w10,w6,w4,w1,w93,w2],[w10,w6,w4,w1,w45,w7],[w10,w277,w204,w3,w1,w2],[w10,w9,w18,w1,w2,w7],[w10,w18,w3,w1,w2,w27],[w10,w18,w1,w2,w142,w7],[w10,w3,w4,w112,w2,w5],[w12,w6,w9,w1,w5,w24],[w12,w6,w1,w86,w2,w5],[w163,w31,w3,w20,w2,w5],[w163,w0,w3,w42,w2,w46],[w163,w0,w3,w1,w2,w87],[w16,w6,w9,w0,w7,w8],[w16,w9,w18,w0,w2,w7],[w47,w11,w3,w20,w2,w5],[w47,w0,w1,w2,w7,w8],[w116,w6,w4,w1,w2,w7],[w116,w3,w4,w20,w2,w5],[w82,w0,w43,w1,w2,w7],[w82,w0,w1,w2,w7,w8],[w23,w11,w3,w112,w2,w5],[w23,w11,w37,w2,w5,w7],[w23,w0,w4,w93,w2,w5],[w23,w3,w37,w2,w5,w24],[w6,w201,w11,w1,w2,w5],[w6,w9,w148,w3,w5,w24],[w6,w9,w11,w20,w5,w7],[w6,w9,w11,w37,w5,w7],[w6,w9,w0,w4,w93,w5],[w6,w9,w0,w4,w7,w129],[w6,w9,w3,w20,w5,w24],[w6,w9,w3,w125,w5,w24],[w6,w9,w3,w37,w5,w24],[w6,w9,w1,w5,w24,w7],[w6,w31,w1,w2,w7,w8],[w6,w53,w1,w86,w2,w5],[w6,w121,w11,w1,w2,w7],[w6,w11,w157,w1,w33,w5],[w6,w11,w3,w20,w45,w5],[w6,w11,w3,w1,w127,w5],[w6,w11,w110,w1,w33,w5],[w6,w11,w126,w1,w2,w5],[w6,w11,w1,w93,w2,w5],[w6,w11,w1,w2,w94,w7],[w6,w11,w1,w45,w5,w7],[w6,w0,w42,w2,w7,w8],[w6,w3,w1,w2,w94,w24],[w6,w3,w1,w45,w5,w24],[w6,w3,w1,w262,w5,w24],[w9,w40,w0,w43,w2,w7],[w9,w40,w0,w2,w7,w8],[w9,w58,w0,w2,w7,w8],[w9,w0,w1,w27,w7,w8],[w119,w0,w1,w2,w7,w8],[w31,w18,w3,w1,w2,w19],[w31,w18,w1,w2,w7],[w31,w3,w20,w2,w5,w8],[w31,w4,w20,w2,w5,w7],[w122,w0,w51,w2,w7,w8],[w107,w0,w1,w2,w7,w8],[w56,w18,w3,w1,w2,w19],[w44,w18,w72,w1,w2],[w44,w18,w1,w2,w7],[w18,w0,w3,w1,w266,w19],[w18,w0,w51,w1,w2,w7],[w18,w0,w1,w2,w27,w7],[w0,w3,w359,w1,w2,w87],[w0,w3,w4,w42,w2,w87],[w0,w3,w4,w102,w2,w87],[w0,w3,w20,w378,w2,w5],[w0,w110,w4,w1,w2,w87],[w0,w4,w20,w2,w94,w7],[w0,w4,w112,w2,w5,w7],[w0,w4,w42,w2,w46,w7],[w0,w4,w1,w2,w87,w7],[w0,w20,w13,w2,w7,w8],[w0,w51,w113,w2,w7,w8],[w0,w1,w2,w141,w7,w8],[w0,w1,w2,w81,w7,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 9) (nx := stop_x_4) (decHints stop_P 73 [0xbbb2bb0e0df270f2,0x3f53f0220b4bb24b,0xfa2f1c52fa2f43f4,0x53f53f0470f43f52,0x2f33f0ba2fb2fb2f,0x462f0b33f52fc2fc,0x6d2b403cbbc2fb2f,0xd46d062f62f6d6d4,0xbb43f53f6d6d40e6,0x31fd3f36f062fa]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 92 = stop_d_5.length := rfl
def stop_d_6_0:=[[w39,w6,w9,w11,w3,w1,w5],[w39,w6,w0,w1,w2,w7,w8],[w39,w0,w3,w4,w42,w2,w46],[w39,w0,w3,w4,w1,w2,w87],[w39,w0,w3,w4,w1,w2,w115],[w39,w0,w3,w4,w1,w2,w94],[w39,w0,w3,w4,w102,w2,w46],[w39,w0,w4,w1,w2,w46,w7],[w104,w9,w0,w1,w2,w7,w8],[w38,w10,w6,w9,w3,w1,w5],[w38,w10,w6,w3,w13,w1,w2],[w38,w10,w6,w1,w2,w7],[w38,w10,w9,w0,w1,w2,w7],[w38,w10,w0,w3,w1,w2,w27],[w38,w6,w3,w60,w1,w2,w5],[w38,w6,w3,w1,w52,w5],[w38,w0,w3,w1,w2,w81,w5],[w38,w0,w13,w1,w2,w7],[w38,w0,w60,w1,w2,w7],[w38,w0,w1,w2,w52,w7],[w10,w12,w6,w9,w4,w1,w5],[w10,w12,w6,w4,w13,w1,w2],[w10,w12,w0,w4,w1,w2,w27],[w10,w16,w6,w9,w3,w4],[w10,w50,w6,w4,w1,w2,w7],[w10,w50,w3,w4,w20,w2,w5],[w10,w23,w6,w4,w1,w2,w7],[w10,w23,w3,w4,w37,w2,w5],[w10,w144,w6,w3,w4,w1,w2],[w10,w34,w6,w4,w1,w2,w7],[w10,w6,w9,w3,w4,w20,w5],[w10,w6,w9,w3,w4,w1,w46],[w10,w6,w9,w3,w4,w1,w57],[w10,w6,w9,w3,w4,w37,w5],[w10,w6,w9,w3,w1,w5,w8],[w10,w6,w9,w4,w1,w5,w7],[w10,w6,w9,w4,w1,w7],[w10,w6,w146,w3,w4,w1,w5],[w10,w6,w53,w4,w13,w1,w2],[w10,w6,w35,w4,w1,w2,w7],[w10,w6,w3,w4,w20,w13,w2],[w10,w6,w3,w4,w13,w37,w2],[w10,w6,w3,w4,w160,w1,w2],[w10,w6,w3,w4,w1,w193,w2],[w10,w6,w3,w4,w1,w2,w115],[w10,w6,w3,w4,w1,w2,w94],[w10,w6,w3,w4,w1,w45,w5],[w10,w6,w3,w13,w1,w63,w2],[w10,w6,w3,w13,w1,w2,w8],[w10,w6,w4,w20,w1,w2,w7],[w10,w6,w4,w13,w1,w62,w2],[w10,w6,w4,w13,w1,w2,w7],[w10,w6,w4,w60,w1,w2,w7],[w10,w6,w4,w1,w138,w2,w7],[w10,w6,w4,w1,w37,w2,w7],[w10,w6,w4,w1,w2,w46,w7],[w10,w6,w4,w1,w52,w7],[w10,w6,w1,w2,w7,w8],[w10,w9,w15,w4,w1,w2,w7],[w10,w9,w18,w3,w1,w2,w5],[w10,w9,w0,w1,w2,w7,w8],[w10,w146,w0,w4,w1,w2,w7],[w10,w21,w98,w3,w1,w2],[w10,w21,w18,w3,w1,w2],[w10,w204,w0,w3,w1,w2],[w10,w53,w0,w4,w1,w2,w27],[w10,w18,w3,w13,w1,w2],[w10,w18,w3,w1,w2,w142,w5],[w10,w18,w1,w2,w7],[w10,w0,w3,w192,w1,w2],[w10,w0,w3,w1,w63,w2,w27],[w10,w0,w3,w1,w2,w27,w8],[w10,w0,w4,w250,w1,w2],[w10,w0,w4,w126,w1,w2],[w10,w0,w4,w1,w62,w2,w27],[w10,w0,w4,w1,w2,w45,w7],[w10,w0,w4,w1,w2,w27,w7],[w10,w0,w4,w1,w2,w81,w7],[w10,w4,w1,w2,w33,w7],[w12,w47,w0,w4,w1,w2,w5],[w12,w23,w6,w11,w1,w2,w5],[w12,w23,w0,w1,w2,w5,w8],[w12,w34,w6,w11,w1,w2,w5],[w12,w6,w9,w11,w1,w5],[w12,w6,w9,w0,w1,w5,w8],[w12,w6,w31,w4,w1,w2,w5],[w12,w6,w11,w13,w1,w2,w5],[w12,w6,w0,w4,w42,w2,w5],[w12,w6,w1,w2,w5,w24],[w12,w9,w17,w0,w2,w5,w8],[w12,w9,w18,w0,w1,w2,w5],[w12,w9,w0,w1,w2,w5,w24],[w12,w21,w18,w0,w1,w2],[w12,w147,w0,w1,w2,w5,w8],[w12,w11,w0,w1,w2,w27,w5],[w12,w150,w0,w1,w2,w5],[w12,w172,w0,w1,w2,w5],[w12,w98,w0,w1,w2,w5],[w12,w17,w0,w1,w2,w8,w19],[w12,w90,w0,w1,w2,w5],[w12,w18,w0,w1,w2,w142,w5],[w12,w18,w0,w1,w2,w19],[w12,w0,w4,w1,w2,w81,w5],[w12,w0,w20,w1,w2,w5,w8],[w12,w0,w1,w86,w2,w5],[w16,w6,w9,w11,w3,w5],[w16,w6,w9,w0,w3,w5,w8],[w16,w6,w9,w0,w4,w5,w7],[w16,w6,w0,w3,w4,w45,w5],[w16,w6,w0,w1,w2,w7,w8],[w16,w9,w15,w0,w3,w43,w2],[w16,w9,w15,w0,w3,w2,w8],[w16,w9,w15,w0,w59,w4,w2],[w16,w9,w15,w0,w4,w2,w7],[w16,w9,w18,w0,w3,w2,w5],[w16,w9,w0,w1,w2,w7,w8],[w16,w9,w0,w2,w7,w8],[w16,w18,w0,w1,w2,w7],[w16,w0,w3,w43,w1,w2,w33],[w16,w0,w3,w1,w2,w33,w8],[w16,w0,w2,w30,w7,w8],[w198,w6,w9,w0,w3,w4,w5],[w50,w6,w11,w1,w2,w5,w7],[w50,w6,w3,w1,w2,w5,w24],[w50,w0,w3,w4,w42,w2,w5],[w50,w0,w4,w20,w2,w5,w7],[w47,w6,w11,w3,w1,w2,w5],[w47,w132,w0,w3,w1,w2,w5],[w47,w53,w0,w4,w1,w2,w5],[w47,w0,w3,w4,w20,w2,w5],[w47,w0,w3,w4,w42,w2,w5],[w47,w0,w3,w4,w1,w2,w5],[w47,w0,w3,w4,w37,w2,w5],[w47,w0,w3,w1,w63,w2,w5],[w47,w0,w3,w1,w2,w5,w8],[w47,w0,w4,w1,w62,w2,w5],[w47,w0,w4,w1,w2,w5,w7],[w116,w6,w3,w4,w1,w2,w5],[w116,w0,w4,w1,w2,w7],[w271,w170,w0,w3,w4,w2,w5],[w82,w15,w0,w4,w1,w2,w7],[w82,w0,w3,w43,w1,w2,w5],[w82,w0,w3,w1,w2,w5,w8],[w82,w0,w59,w4,w1,w2,w5],[w82,w0,w4,w1,w2,w5,w7],[w200,w6,w11,w3,w1,w2,w5],[w23,w6,w11,w3,w1,w49,w5],[w23,w6,w11,w1,w2,w5,w7],[w23,w6,w3,w1,w2,w5,w24],[w23,w11,w3,w37,w2,w5],[w23,w0,w3,w4,w112,w2,w5],[w23,w0,w4,w20,w2,w5,w7],[w23,w0,w4,w37,w2,w5,w7],[w23,w0,w1,w2,w5,w7,w8],[w96,w6,w11,w3,w1,w2,w5],[w96,w171,w0,w3,w1,w2,w5],[w96,w0,w3,w4,w20,w2,w5],[w96,w0,w3,w1,w2,w5,w8],[w96,w0,w4,w1,w2,w5,w7],[w144,w6,w11,w3,w1,w2,w5],[w34,w6,w9,w11,w3,w1,w5],[w34,w6,w11,w157,w1,w2,w5],[w34,w6,w11,w3,w1,w33,w5],[w34,w6,w11,w110,w1,w2,w5],[w34,w6,w11,w1,w2,w5,w7],[w34,w6,w0,w1,w2,w7,w8],[w34,w6,w3,w1,w2,w5,w24],[w34,w44,w3,w4,w1,w2,w57],[w34,w0,w3,w4,w42,w2,w5],[w34,w0,w3,w4,w1,w2,w87],[w34,w0,w3,w4,w1,w2,w143],[w34,w0,w3,w4,w1,w33,w57],[w34,w0,w110,w4,w1,w2,w57],[w34,w0,w4,w1,w2,w57,w7],[w145,w6,w11,w3,w1,w2,w5],[w145,w11,w3,w1,w2,w5],[w117,w6,w11,w3,w1,w2,w5],[w117,w0,w3,w1,w2,w5,w8],[w117,w0,w4,w1,w2,w5,w7],[w6,w201,w0,w4,w1,w2,w5],[w6,w9,w11,w3,w20,w5],[w6,w9,w11,w3,w1,w46,w5],[w6,w9,w11,w3,w1,w5,w57],[w6,w9,w11,w3,w37,w5],[w6,w9,w11,w3,w5,w36],[w6,w9,w11,w1,w5,w7],[w6,w9,w0,w3,w4,w5,w129],[w6,w9,w0,w3,w5,w8,w36],[w6,w9,w0,w4,w20,w5,w7],[w6,w9,w0,w4,w37,w5,w7],[w6,w9,w0,w4,w5,w7,w36],[w6,w9,w0,w1,w5,w7,w8],[w6,w9,w3,w1,w5,w24],[w6,w75,w11,w3,w1,w5],[w6,w75,w0,w3,w1,w5,w8],[w6,w75,w0,w4,w1,w5,w7],[w6,w132,w31,w3,w1,w2,w5],[w6,w31,w53,w4,w1,w2,w5],[w6,w31,w3,w4,w20,w2,w5],[w6,w31,w3,w4,w37,w2,w5],[w6,w31,w3,w1,w63,w2,w5],[w6,w31,w3,w1,w2,w5,w8],[w6,w31,w4,w1,w62,w2,w5],[w6,w31,w4,w1,w2,w5,w7],[w6,w53,w11,w13,w1,w2,w5],[w6,w35,w11,w3,w20,w2,w5],[w6,w35,w11,w1,w2,w5,w7],[w6,w35,w3,w1,w2,w5,w24],[w6,w148,w3,w1,w2,w5,w24],[w6,w170,w0,w3,w4,w2,w5],[w6,w121,w11,w3,w1,w2,w5],[w6,w121,w0,w4,w1,w2,w7],[w6,w171,w56,w3,w1,w2,w5],[w6,w11,w3,w20,w13,w2,w5],[w6,w11,w3,w191,w1,w2,w5],[w6,w11,w3,w13,w37,w2,w5],[w6,w11,w3,w160,w1,w2,w5],[w6,w11,w3,w42,w1,w2,w5],[w6,w11,w3,w42,w2,w5],[w6,w11,w3,w1,w193,w2,w5],[w6,w11,w3,w1,w2,w115,w5],[w6,w11,w3,w1,w2,w94,w5],[w6,w11,w3,w1,w45,w5],[w6,w11,w3,w102,w2,w5],[w6,w11,w20,w1,w2,w5,w7],[w6,w11,w13,w1,w62,w2,w5],[w6,w11,w13,w1,w2,w5,w7],[w6,w11,w1,w37,w2,w5,w7],[w6,w11,w1,w2,w46,w5,w7],[w6,w172,w3,w1,w2,w5],[w6,w56,w3,w4,w20,w2,w5],[w6,w56,w3,w1,w2,w5,w8],[w6,w56,w4,w1,w2,w5,w7],[w6,w228,w3,w4,w1,w2,w5],[w6,w44,w3,w4,w1,w33,w5],[w6,w44,w110,w4,w1,w2,w5],[w6,w229,w3,w4,w1,w2,w5],[w6,w66,w3,w4,w42,w2,w5],[w6,w66,w3,w4,w1,w52,w5],[w6,w66,w3,w4,w102,w2,w5],[w6,w231,w3,w4,w1,w2,w5],[w6,w0,w157,w4,w1,w33,w5],[w6,w0,w3,w4,w20,w45,w5],[w6,w0,w3,w4,w42,w2,w5],[w6,w0,w3,w4,w42,w52,w5],[w6,w0,w3,w4,w1,w127,w5],[w6,w0,w3,w244,w1,w33,w5],[w6,w0,w3,w42,w2,w5,w8],[w6,w0,w3,w1,w2,w408,w5],[w6,w0,w3,w1,w45,w5,w8],[w6,w0,w3,w102,w2,w5,w8],[w6,w0,w110,w4,w1,w33,w5],[w6,w0,w4,w126,w1,w2,w5],[w6,w0,w4,w42,w2,w5,w7],[w6,w0,w4,w1,w93,w2,w5],[w6,w0,w4,w1,w2,w94,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 92) (nx := stop_x_5) (decHints stop_P 1142 [0xafbb244f9153b23b,0xfc5f27f351af27f1,0xd70f216f791abb2a,0xfb50f269f70fa2f3,0x52fbbd0f222ebbfb,0x220b0b2bb43f50f2,0x5f1ebba2f50fbbbb,0x52f22e3fa2f3c201,0xeb622bb2bbfd0df2,0xe242242243f2bb2,0x1e0a0f1e2020053f,0x2e2002023e022a0f,0xe0df00253f1e052f,0x43f50f1e2022e040,0x1cdc0b5e024001e2,0xb570f70f25522f4f,0xc7fb2fdcbb76f558,0x56feb8c2f4b2f56f,0xd42ffb4cd0f15c2f,0xcdeb5529f536feb5,0xf7b70fd3f670f62f,0xf2270f70fe11dfd3,0x24b70f70fa2fe11d,0xcdcd29f29f36f62f,0xf29f50f50f29f29f,0xb4c4b70f97f3d229,0x4beb1bbf4fcd05ff,0xf50f70f05f3d10e,0x1fb50f36f2cdb2f5,0x2fb4c52f2fb4ca0f,0xdb11df4cfb5e0df2,0xd62fc2f4ba7f97fc,0x2bb2fb4c4b79f4bc,0xbbbb4b0e243fbb0e,0xfb22112bb4bb2422,0xf50f2b2bbbbb22bb,0x3c15f021c3ebbd3,0xe297f015fd3f3c2,0xea240e291fa222b6,0x42008c0222b02200,0xd2246f02202022e0,0x8c202b422b20200b,0x2089feb62e3f5e0,0xf2b89f2b7d442bde,0xae0415f450f1e050,0x20e3f0e21e069f22,0x141c1e0a7f1e22e0,0x5f21e0f4f220e01,0xf00e2ed53f0e2a0f,0x31f31f771e231f31,0x105d4031f931f911,0xb0e0b19f0bd2fd7f,0x1e0bfbfb1c5d25d7,0x9b10b21ce1f0bb7f,0xfbfb4c0b66fb6f0b,0x7f3c20b0bb7f0b22,0xa22b2e01e20020bb,0xe02a220b20a02002,0x422002cb2cbe1f21,0x3e00b002cb2cb404,0x5002266f2002a002,0xf553b50b562e58b,0xf80f70f1c33f80f7,0xf33f725f70f33f25,0xf10ed1f25fbb7070,0x3c117710f3f3c2a1,0xb3c3c770b0b7748f,0x2e3cf3f25fd1f2b2,0xe0f3f42e04204040,0x73c4470b0e741e71,0x70f33f1b72b70eed,0x8fbb16fd9f4cdceb,0x35f24cb2f98fa8f3,0x4f1e035f70252,0x221176fc7f6104f1,0xdfa11df2240e25b,0xdf9b0df49b0df29b,0x63f163f45f45f9b0,0x4468b47bf0b4b6cc,0xf1e48b86f75f455f,0x55d55f0e8b1ceb75,0xfc2f55fa8f186f8b,0x5440e033b23b0165,0x2f253b0b7b6cc53b,0x10f611df24f4b0bd,0xf0b7bfb8b624f28f,0xf0d0f5d42f0bfb28,0x51df0bfbd0f59f50,0x88f0a08cee0dfeb1,0xaf88feb5d0afeb5d,0x55441c1c44550052,0xe58b8b1c55d7fbb4,0xf1c14f0b5eba9f61,0x3b0b7b6d51df2533,0xb08f668b3b0e58b5,0x5d85f8b8b0b8b0be,0x70f3b3b8b8b33f8b,0x553b0be1f33f663d,0xbfb7b7b14f85f24b,0x95f0b0b7b7b0b0bf,0xb0b7b7b33f33f7b,0x7f36f14f3df7f33f,0x70f33fe7f62f85ff,0xf08f22c25f7bd3f2,0xfb7f95f0b0b66a9,0x2ab6696fb9f70f7,0xcbbbb553b0b2c2c0,0x51252bb4c0bb04c4,0x51a5f69bf165150b,0xba5f4b0be9f14b7b,0xc6f0bfb34f0ba6f4,0xb2d6d6f0bfbb6f0b,0xb62c4c96f6e6f0bf,0x3218fcd18f67c0b4,0x254c40e5444c35f2,0x1cbbbb4c4c550055,0xb4beb62c554c4c1c,0xb38f62c0b4b62c40,0x2cab234f3bd9f0b4,0xb3b3be1f3dd6f2c,0x40033f3b55e1fc6f,0xbb0e3bbbbb3b4c1e,0x18f4c20b3b3b4c4c,0xa0f0bfb0b7bfb14f,0xc9f4b0b85f55fe1f,0x62c2c22d7f0bfb4b,0x63133b3be1f2efb6,0x517b110f14b0b171,0xc34f24f5d110bb06,0xfeb17bf157bb4c04,0xf1bb3d1cc44fbb10,0xcc5f0f4fb6f9b728,0x79fc9f765f44fbb4,0x76fd9f98f7e7f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:=[[w6,w0,w4,w1,w2,w268,w7],[w6,w0,w4,w1,w2,w7,w129],[w6,w0,w4,w1,w45,w5,w7],[w6,w0,w4,w102,w2,w5,w7],[w6,w0,w13,w1,w2,w7,w8],[w6,w3,w4,w13,w249,w1,w2],[w6,w3,w20,w1,w2,w5,w24],[w6,w3,w13,w1,w86,w2,w5],[w6,w3,w13,w1,w2,w5,w24],[w6,w3,w125,w1,w2,w5,w24],[w6,w3,w1,w37,w2,w5,w24],[w6,w3,w1,w86,w2,w5],[w6,w3,w1,w2,w46,w5,w24],[w6,w3,w1,w2,w407,w5,w24],[w6,w1,w2,w5,w24,w7],[w202,w11,w3,w1,w2,w5],[w105,w9,w0,w1,w2,w7,w8],[w280,w0,w3,w1,w2,w5,w24],[w9,w26,w0,w2,w5,w7,w8],[w9,w148,w0,w3,w2,w5,w24],[w9,w11,w58,w3,w2,w5],[w9,w40,w15,w0,w4,w2,w7],[w9,w40,w0,w3,w43,w2,w5],[w9,w40,w0,w3,w2,w5,w8],[w9,w40,w0,w59,w4,w2,w5],[w9,w40,w0,w4,w2,w5,w7],[w9,w17,w0,w2,w5,w7,w8],[w9,w15,w0,w4,w78,w2,w7],[w9,w15,w0,w4,w2,w7,w36],[w9,w15,w0,w43,w1,w2,w7],[w9,w15,w0,w1,w2,w7,w8],[w9,w58,w0,w3,w2,w5,w8],[w9,w58,w0,w4,w2,w5,w7],[w9,w18,w0,w3,w2,w5,w36],[w9,w18,w0,w1,w2,w5,w7],[w9,w100,w0,w3,w2,w5,w8],[w9,w100,w0,w4,w2,w5,w7],[w9,w0,w3,w125,w2,w5,w24],[w9,w0,w3,w1,w27,w5,w8],[w9,w0,w59,w4,w78,w2,w5],[w9,w0,w4,w1,w27,w5,w7],[w9,w0,w13,w1,w2,w7,w8],[w9,w0,w1,w2,w5,w24,w7],[w118,w15,w0,w3,w4,w1,w19],[w118,w15,w0,w4,w1,w2,w7],[w118,w66,w0,w3,w4,w1,w5],[w118,w0,w3,w4,w1,w33,w5],[w118,w0,w59,w4,w1,w2,w5],[w282,w18,w0,w3,w1,w5],[w21,w44,w18,w3,w1,w2],[w21,w18,w0,w85,w1,w2],[w21,w18,w0,w3,w1,w19],[w21,w18,w0,w72,w1,w2],[w21,w18,w0,w1,w2,w7],[w75,w15,w0,w4,w1,w2,w7],[w75,w18,w0,w3,w1,w2,w5],[w75,w0,w3,w4,w1,w33,w5],[w132,w31,w90,w3,w1,w2,w5],[w206,w18,w0,w3,w1,w2,w19],[w26,w0,w1,w2,w7,w8,w19],[w119,w0,w3,w1,w2,w5,w8],[w119,w0,w3,w1,w2,w8,w19],[w119,w0,w4,w1,w2,w5,w7],[w147,w18,w3,w1,w2,w5],[w147,w0,w1,w2,w5,w7,w8],[w31,w90,w3,w1,w2,w5],[w31,w18,w3,w1,w2,w5],[w31,w0,w3,w1,w2,w8,w19],[w31,w0,w1,w2,w7,w8],[w31,w3,w4,w20,w2,w5],[w207,w11,w3,w1,w2,w5],[w53,w11,w0,w1,w2,w27,w5],[w53,w90,w0,w1,w2,w5],[w53,w0,w1,w86,w2,w5],[w35,w18,w0,w3,w1,w2,w19],[w35,w0,w3,w20,w2,w5,w8],[w35,w0,w4,w20,w2,w5,w7],[w169,w18,w0,w3,w1,w2,w19],[w290,w0,w3,w1,w2,w5],[w208,w11,w0,w1,w2,w5],[w121,w0,w4,w20,w1,w2,w7],[w209,w0,w4,w1,w2,w5,w7],[w11,w58,w3,w2,w30,w5],[w11,w0,w126,w1,w2,w5],[w11,w0,w1,w62,w2,w27,w5],[w11,w0,w1,w2,w45,w5,w7],[w11,w0,w1,w2,w128,w7],[w11,w0,w1,w2,w27,w5,w7],[w11,w3,w1,w2,w141,w5],[w150,w0,w85,w1,w2,w5],[w107,w0,w3,w1,w2,w5,w8],[w107,w0,w3,w1,w2,w8,w19],[w107,w0,w4,w1,w2,w5,w7],[w40,w0,w3,w43,w1,w2,w19],[w40,w0,w3,w1,w2,w8,w19],[w40,w0,w43,w1,w2,w7],[w40,w0,w1,w2,w7,w8],[w218,w0,w4,w1,w2,w7],[w312,w0,w3,w4,w1,w2],[w313,w0,w3,w4,w1,w2,w5],[w98,w44,w3,w1,w2,w5],[w98,w0,w85,w1,w2,w5],[w98,w0,w72,w1,w2,w5],[w98,w0,w1,w2,w5,w7],[w155,w18,w0,w3,w1,w2,w19],[w323,w0,w3,w1,w2,w5],[w17,w0,w1,w2,w7,w8,w19],[w224,w0,w3,w1,w2,w8,w19],[w225,w18,w3,w1,w2,w5],[w56,w18,w3,w1,w2,w5],[w56,w0,w3,w1,w2,w8,w19],[w56,w0,w4,w1,w2,w7,w19],[w90,w0,w3,w1,w2,w27,w5],[w90,w0,w1,w62,w2,w5],[w90,w0,w1,w2,w5,w7],[w44,w18,w3,w1,w2,w5],[w44,w0,w72,w1,w2,w8],[w44,w0,w1,w2,w7,w8],[w71,w0,w1,w2,w5,w7,w8],[w15,w333,w0,w3,w4,w1,w2],[w15,w0,w180,w4,w1,w2,w7],[w230,w0,w4,w1,w2,w7],[w58,w0,w1,w2,w7,w8],[w18,w0,w3,w376,w1,w2,w5],[w18,w0,w3,w13,w1,w2,w19],[w18,w0,w3,w51,w1,w2,w5],[w18,w0,w3,w51,w1,w2,w19],[w18,w0,w3,w1,w2,w401,w5],[w18,w0,w3,w1,w2,w45,w5],[w18,w0,w3,w1,w2,w266,w5],[w18,w0,w3,w1,w2,w27,w5],[w18,w0,w13,w1,w2,w7],[w18,w0,w1,w2,w142,w5,w7],[w18,w0,w1,w2,w7,w19],[w66,w0,w1,w2,w7,w8],[w0,w180,w59,w4,w1,w2,w5],[w0,w3,w4,w20,w2,w115,w5],[w0,w3,w4,w20,w2,w409,w5],[w0,w3,w4,w20,w2,w94,w5],[w0,w3,w4,w112,w2,w5],[w0,w3,w4,w13,w2,w196,w5],[w0,w3,w4,w42,w37,w2,w5],[w0,w3,w4,w42,w2,w46,w5],[w0,w3,w4,w42,w2,w27,w5],[w0,w3,w4,w1,w380,w2,w5],[w0,w3,w4,w1,w2,w87],[w0,w3,w4,w1,w2,w87,w5],[w0,w3,w4,w1,w2,w421,w5],[w0,w3,w4,w2,w419,w5],[w0,w3,w374,w1,w2,w5,w24],[w0,w3,w20,w13,w2,w5,w8],[w0,w3,w125,w2,w30,w5,w24],[w0,w3,w192,w1,w2,w5],[w0,w3,w379,w1,w2,w5],[w0,w3,w1,w86,w2,w27,w5],[w0,w3,w1,w260,w2,w81,w5],[w0,w3,w1,w2,w404,w5,w24],[w0,w3,w1,w2,w45,w5,w24],[w0,w3,w1,w2,w262,w5,w24],[w0,w3,w1,w2,w141,w5,w8],[w0,w3,w1,w2,w128,w24],[w0,w3,w1,w2,w418,w5,w24],[w0,w3,w1,w2,w27,w5,w24],[w0,w3,w1,w2,w420,w5,w24],[w0,w3,w1,w2,w81,w5,w8],[w0,w3,w1,w49,w8,w19],[w0,w72,w68,w1,w2,w8],[w0,w59,w4,w1,w78,w2,w19],[w0,w4,w20,w13,w2,w5,w7],[w0,w4,w20,w1,w2,w7,w129],[w0,w4,w1,w161,w62,w2,w5],[w0,w4,w1,w161,w2,w5,w7],[w0,w4,w1,w78,w2,w33,w7],[w0,w4,w1,w2,w196,w5,w7],[w0,w4,w1,w2,w33,w7,w36],[w0,w4,w1,w2,w141,w5,w7],[w0,w4,w1,w2,w267,w7],[w0,w4,w1,w2,w81,w5,w7],[w0,w43,w1,w2,w33,w7],[w0,w68,w1,w2,w7,w8],[w0,w20,w1,w2,w5,w7,w8],[w0,w60,w1,w2,w7,w8],[w0,w51,w1,w2,w7,w8],[w0,w1,w2,w52,w7,w8],[w0,w1,w2,w80,w7,w8],[w0,w1,w2,w114,w5,w7,w8],[w0,w1,w2,w33,w7,w8],[w0,w1,w2,w27,w7,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 92) (nx := stop_x_5) (decHints stop_P 1051 [0x5fc6f1f7f4cbb4c,0xfd5f704f1a4fbb4c,0x6a6ffba9f26a0fa5,0xb75fb9fbb3d0bfb,0x566ffb222c608ffb,0xbfb22cc0bfbbb665,0xbfb0b1efb95f7bf,0x41c8b44ab24400fb,0xb54fd1f0448b5454,0x53c3c4596f0b3c0d,0xf1b5f1b5f11ca1f5,0xf45f113c273f1173,0x1f48f3c73f63f1b5,0x3cf3f15f0248f3ca,0xb54f113b54f1b9f0,0x13d95f54f3c016,0x2b223e4334b0feb4,0x2bd240e264f6d22,0x2e23e00b2e26dbd,0x264f1e22b0e22e02,0xb7b47b22b7b2420b,0x4268f1e22b0e27,0x21027b7b47b000b2,0x58f0e058f0906c5,0xb6d3db0f6d2b2b1e,0x622b2b0102b3d2b2,0x2b41e0221c1c4554,0x8bf22f6f20e6d46d,0x21d04f200118bf02,0xba0dfa5f224222b2,0xf4ba0df22f6f2b22,0xf9b9b55ba0dfba0d,0xe45005bf9bf9be9,0x2cb0e250e41c1c,0x7feb0022a6f20022,0x2207b09bcbf07b0,0xe1f23e046e03d20,0x55441c1c554410e,0xc6f22e0a22b6f21e,0xe2a0f22a0f1e22b,0xa0f1d2a0fa0f4a0f,0xf1c1c31f31fcc522,0xb20a020054551ce5,0xbbf1bbf1e2aa220,0xe4787f45f711707,0xf87f787fb5f772b7,0x2b787f63f7110087,0x72b787f73f744747,0xf70e471c0087f87f,0x55c0df5c0df75c0d,0x6dbd0e22b629b9b5,0x1e2cbcb22002cb22,0xdb4db91f1e20022b,0x4dba1e2002cb22db,0x22b678f3dcb2dbdb,0x44226d6d46d002b4,0x6c46d2b41e062009,0x46d2b41e046c446d,0x7f02207f40e26d6d,0xbdb45220022b99a0,0xbdb4db22002cb22d,0xdbd22b200200cb2d,0x112bd40e268f26d6,0x2250f222b2022420,0xf450f2264f2b250f,0xb220b00241150f50,0x8f2b2250f50f0e22,0x1050f50f450f226,0xe07b8f115e0a043e,0x1e048f71e0400771,0x20f9f007b8bfeb3b,0x220e0217fe3f78f0,0x7f00f6f1e22b422b,0x9f0b6d6d46d6d221,0x9f0e059f02b0e028,0xe011bbf92e020e0f,0x98fc7f14e059f991,0xa8f56f8b3b0e8b3b,0xf08cbb58c03beb6b,0xaf4c8b8b099f0ac5,0xe49b9b446bfeb5d2,0x3b0d5f9bf521df21,0x7e01e28e022d0e20,0x31fe6fd6f020043d,0xed2d4ed1e22d2b8f,0x3af00e202b0f2e2,0x4741142b0044bf44,0x711d1fd1f7d1f704,0xe9f9972bd1f772b0,0xe5f97099716b0d5f,0x15e0df2e21b8f31f,0xdf2282f42ab0df1,0xab0df4ab0df2240e,0xf1ed03af5b2ab0df,0x92b90959f9d0f59,0xf911d0fd0f45f977,0xb00114474d0f9d0,0xf72b7d1fd1f772b7,0xe211d5f10d1fd1,0xe0df021e023af0e,0x9fabfdbf58f93e04,0x223e0991e0110e0f,0x4740e025e0240211,0xf0059f918e011770,0xfd0f63f977d0f59,0xb9d0f92b9d0f911d,0x4f9a0f17f04f9222,0x9a0f911a0fa0f005,0x2b91d92b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 444 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w270,w6,w0,w3,w4,w1,w2,w5],[w39,w12,w6,w0,w4,w1,w2,w5],[w39,w50,w0,w3,w4,w1,w2,w5],[w39,w23,w0,w3,w4,w1,w2,w5],[w39,w34,w0,w3,w4,w1,w2,w5],[w39,w6,w9,w0,w3,w4,w1,w5],[w39,w6,w11,w3,w1,w2,w5],[w39,w6,w66,w3,w4,w1,w2,w5],[w39,w6,w0,w3,w4,w42,w2,w5],[w39,w6,w0,w3,w4,w1,w52,w5],[w39,w6,w0,w3,w4,w102,w2,w5],[w39,w6,w0,w3,w1,w2,w5,w8],[w39,w6,w0,w4,w1,w2,w5,w7],[w39,w0,w3,w4,w20,w1,w2,w5],[w39,w0,w3,w4,w1,w37,w2,w5],[w39,w0,w3,w4,w1,w2,w46],[w39,w0,w3,w4,w1,w2,w46,w5],[w104,w9,w0,w3,w1,w2,w5,w8],[w104,w9,w0,w4,w1,w2,w5,w7],[w104,w15,w0,w3,w4,w1,w2],[w104,w0,w3,w4,w1,w2,w27,w5],[w38,w10,w6,w3,w1,w2,w5],[w38,w10,w9,w0,w3,w1,w2,w5],[w38,w10,w21,w0,w3,w1,w2],[w38,w10,w0,w3,w13,w1,w2],[w38,w10,w0,w1,w2,w7],[w38,w12,w0,w1,w2,w5],[w38,w35,w0,w3,w1,w2,w5],[w38,w0,w3,w13,w1,w2,w5],[w38,w0,w3,w60,w1,w2,w5],[w38,w0,w3,w1,w138,w2,w5],[w38,w0,w3,w1,w2,w52,w5],[w38,w0,w1,w2,w5,w7],[w130,w9,w0,w3,w4,w2,w5],[w130,w108,w0,w3,w4,w1,w2],[w130,w0,w3,w4,w2,w30,w5],[w10,w12,w6,w4,w1,w2,w5],[w10,w12,w9,w0,w4,w1,w2,w5],[w10,w12,w21,w0,w4,w1,w2],[w10,w12,w0,w4,w13,w1,w2],[w10,w16,w6,w3,w4,w1,w2],[w10,w16,w9,w0,w3,w4,w2],[w10,w16,w0,w3,w4,w2,w30],[w10,w50,w6,w3,w4,w1,w2,w5],[w10,w23,w6,w3,w4,w1,w2,w5],[w10,w34,w6,w3,w4,w1,w2,w5],[w10,w6,w9,w3,w4,w1,w5],[w10,w6,w35,w3,w4,w1,w2,w5],[w10,w6,w3,w4,w20,w1,w2,w5],[w10,w6,w3,w4,w13,w1,w2],[w10,w6,w3,w4,w13,w1,w2,w5],[w10,w6,w3,w4,w60,w1,w2,w5],[w10,w6,w3,w4,w1,w138,w2,w5],[w10,w6,w3,w4,w1,w37,w2,w5],[w10,w6,w3,w4,w1,w2,w46],[w10,w6,w3,w4,w1,w2,w46,w5],[w10,w6,w3,w4,w1,w2,w57],[w10,w6,w3,w4,w1,w52,w5],[w10,w6,w3,w1,w2,w5,w8],[w10,w6,w4,w1,w2,w5,w7],[w10,w6,w4,w1,w2,w7],[w10,w105,w0,w3,w4,w1,w2],[w10,w9,w15,w3,w4,w1,w2,w5],[w10,w9,w0,w3,w1,w2,w5,w8],[w10,w9,w0,w4,w1,w2,w5,w7],[w10,w9,w0,w4,w1,w2,w7],[w10,w146,w0,w3,w4,w1,w2,w5],[w10,w21,w0,w85,w4,w1,w2],[w10,w21,w0,w3,w76,w1,w2],[w10,w21,w0,w3,w1,w2,w8],[w10,w21,w0,w72,w4,w1,w2],[w10,w21,w0,w4,w1,w2,w7],[w10,w53,w0,w4,w13,w1,w2],[w10,w35,w0,w4,w1,w2,w7],[w10,w15,w4,w1,w2,w7],[w10,w18,w3,w1,w2,w5],[w10,w0,w3,w4,w68,w1,w2],[w10,w0,w3,w4,w13,w1,w2,w27],[w10,w0,w3,w4,w51,w1,w2],[w10,w0,w3,w4,w1,w2,w80],[w10,w0,w3,w4,w1,w2,w45,w5],[w10,w0,w3,w4,w1,w2,w128],[w10,w0,w3,w4,w1,w2,w27],[w10,w0,w3,w4,w1,w2,w27,w5],[w10,w0,w3,w4,w1,w2,w81,w5],[w10,w0,w3,w13,w1,w63,w2],[w10,w0,w3,w13,w1,w2,w8],[w10,w0,w4,w13,w1,w62,w2],[w10,w0,w4,w13,w1,w2,w7],[w10,w0,w4,w60,w1,w2,w7],[w10,w0,w4,w1,w138,w2,w7],[w10,w0,w4,w1,w2,w52,w7],[w10,w0,w4,w1,w2,w30,w7],[w10,w0,w1,w2,w7,w8],[w10,w3,w4,w1,w2,w33,w5],[w12,w16,w6,w0,w4,w1,w2,w5],[w12,w16,w9,w0,w4,w2,w5],[w12,w16,w15,w0,w4,w1,w2],[w12,w16,w0,w4,w2,w30,w5],[w12,w23,w6,w0,w4,w1,w2,w5],[w12,w23,w0,w4,w1,w2,w5],[w12,w34,w6,w0,w4,w1,w2,w5],[w12,w6,w9,w0,w4,w1,w5],[w12,w6,w11,w1,w2,w5],[w12,w6,w0,w4,w13,w1,w2,w5],[w12,w6,w0,w1,w2,w5,w8],[w12,w9,w11,w0,w1,w2,w5],[w12,w9,w17,w0,w4,w2,w5],[w12,w9,w15,w0,w4,w1,w2,w5],[w12,w9,w0,w1,w2,w5,w8],[w12,w21,w11,w0,w1,w2,w5],[w12,w21,w0,w1,w2,w8],[w12,w26,w0,w1,w2,w5,w8],[w12,w31,w0,w4,w1,w2,w5],[w12,w35,w11,w0,w1,w2,w5],[w12,w149,w0,w1,w2,w5,w8],[w12,w11,w0,w246,w1,w2,w5],[w12,w11,w0,w13,w1,w2,w5],[w12,w11,w0,w1,w251,w2,w5],[w12,w11,w0,w1,w2,w30,w5],[w12,w40,w0,w4,w1,w2,w5],[w12,w17,w0,w4,w1,w2,w5,w19],[w12,w17,w0,w4,w2,w30,w5],[w12,w17,w0,w1,w2,w5,w8],[w12,w56,w0,w4,w1,w2,w5],[w12,w44,w0,w4,w1,w2,w5],[w12,w135,w0,w4,w1,w2,w5],[w12,w15,w0,w4,w1,w2,w19],[w12,w58,w0,w4,w1,w2,w5],[w12,w18,w0,w1,w2,w5],[w12,w18,w0,w1,w2,w5,w8],[w12,w100,w0,w4,w1,w2,w5],[w12,w66,w0,w4,w1,w2,w5],[w12,w0,w4,w68,w1,w2,w5],[w12,w0,w4,w20,w1,w2,w5],[w12,w0,w4,w60,w1,w2,w5],[w12,w0,w4,w51,w1,w2,w5],[w12,w0,w4,w1,w2,w52,w5],[w12,w0,w4,w1,w2,w80,w5],[w12,w0,w4,w1,w2,w49,w5],[w12,w0,w4,w1,w2,w33,w5],[w12,w0,w4,w1,w2,w27,w5],[w12,w0,w76,w1,w2,w5],[w12,w0,w189,w1,w2,w5],[w12,w0,w43,w1,w2,w5],[w12,w0,w137,w1,w2,w5,w8],[w12,w0,w1,w63,w2,w5],[w12,w0,w1,w2,w30,w5,w8],[w12,w0,w1,w2,w5,w24],[w12,w0,w1,w2,w8,w19],[w16,w6,w9,w0,w3,w4,w5],[w16,w6,w35,w0,w3,w4,w2,w5],[w16,w6,w11,w3,w1,w2,w5],[w16,w6,w0,w3,w4,w13,w2,w5],[w16,w6,w0,w3,w1,w2,w5,w8],[w16,w6,w0,w4,w1,w2,w5,w7],[w16,w9,w11,w0,w3,w2,w5],[w16,w9,w15,w0,w3,w4,w2],[w16,w9,w15,w0,w3,w4,w2,w5],[w16,w9,w0,w3,w4,w80,w5],[w16,w9,w0,w3,w1,w2,w5,w8],[w16,w9,w0,w3,w2,w5,w8],[w16,w9,w0,w4,w1,w2,w5,w7],[w16,w9,w0,w4,w2,w5,w7],[w16,w21,w0,w3,w1,w2,w8],[w16,w11,w0,w3,w2,w30,w5],[w16,w106,w15,w0,w4,w1,w2],[w16,w108,w0,w3,w4,w1,w2],[w16,w15,w0,w3,w4,w1,w2,w33],[w16,w15,w0,w3,w4,w2,w30],[w16,w15,w0,w3,w43,w1,w2],[w16,w15,w0,w3,w1,w2,w8],[w16,w15,w0,w59,w4,w1,w2],[w16,w15,w0,w4,w1,w2,w7],[w16,w18,w0,w3,w1,w2,w5],[w16,w0,w334,w3,w4,w1,w2],[w16,w0,w3,w4,w1,w2,w33,w5],[w16,w0,w3,w4,w1,w2,w27,w5],[w16,w0,w3,w4,w2,w45,w5],[w16,w0,w3,w4,w2,w417,w5],[w16,w0,w3,w4,w2,w27,w5],[w16,w0,w3,w2,w30,w5,w8],[w16,w0,w4,w2,w30,w5,w7],[w16,w0,w1,w2,w7,w8],[w198,w6,w0,w3,w4,w1,w2,w5],[w164,w15,w0,w3,w4,w1,w2],[w164,w0,w4,w1,w2,w7],[w50,w6,w11,w3,w1,w2,w5],[w50,w6,w0,w3,w1,w2,w5,w8],[w50,w6,w0,w4,w1,w2,w5,w7],[w50,w0,w3,w4,w20,w2,w5],[w50,w0,w3,w4,w1,w2,w5,w57],[w47,w6,w0,w3,w4,w1,w2,w5],[w47,w31,w0,w3,w4,w1,w2,w5],[w47,w0,w3,w4,w13,w1,w2,w5],[w47,w0,w3,w4,w1,w2,w27,w5],[w47,w0,w3,w4,w1,w2,w5],[w116,w0,w3,w4,w1,w2,w5],[w82,w15,w0,w3,w4,w1,w2,w5],[w82,w0,w3,w4,w1,w2,w33,w5],[w82,w0,w3,w4,w1,w2,w5],[w200,w6,w0,w3,w4,w1,w2,w5],[w23,w34,w0,w3,w4,w1,w2,w5],[w23,w6,w11,w3,w1,w2,w5],[w23,w6,w0,w3,w4,w1,w49,w5],[w23,w6,w0,w3,w1,w2,w5,w8],[w23,w6,w0,w4,w1,w2,w5,w7],[w23,w9,w0,w3,w1,w2,w5,w8],[w23,w9,w0,w4,w1,w2,w5,w7],[w23,w108,w0,w3,w4,w1,w2,w5],[w23,w17,w0,w3,w1,w2,w5,w8],[w23,w17,w0,w4,w1,w2,w5,w7],[w23,w0,w3,w4,w20,w2,w5],[w23,w0,w3,w4,w1,w2,w46,w5],[w23,w0,w3,w4,w1,w2,w115,w5],[w23,w0,w3,w4,w1,w2,w5,w143],[w23,w0,w3,w4,w1,w2,w5,w57],[w23,w0,w3,w4,w1,w2,w5,w95],[w23,w0,w3,w4,w1,w49,w5],[w23,w0,w3,w4,w37,w2,w5],[w23,w0,w3,w1,w2,w5,w8],[w23,w0,w4,w1,w2,w5,w7],[w96,w6,w0,w3,w4,w1,w2,w5],[w96,w56,w0,w3,w4,w1,w2,w5],[w96,w0,w3,w4,w1,w2,w5],[w275,w0,w3,w4,w1,w2,w5],[w144,w6,w0,w3,w4,w1,w2,w5],[w144,w0,w3,w4,w1,w2,w5],[w34,w6,w9,w0,w3,w4,w1,w5],[w34,w6,w11,w3,w1,w2,w5],[w34,w6,w44,w3,w4,w1,w2,w5],[w34,w6,w0,w157,w4,w1,w2,w5],[w34,w6,w0,w3,w4,w1,w33,w5],[w34,w6,w0,w3,w244,w1,w2,w5],[w34,w6,w0,w3,w1,w2,w5,w8],[w34,w6,w0,w110,w4,w1,w2,w5],[w34,w6,w0,w4,w1,w2,w5,w7],[w34,w0,w3,w4,w20,w1,w2,w5],[w34,w0,w3,w4,w1,w2,w5,w57],[w34,w0,w3,w4,w1,w2,w57],[w145,w6,w0,w3,w4,w1,w2,w5],[w145,w0,w3,w4,w1,w2,w5],[w276,w18,w0,w3,w1,w2,w5],[w117,w6,w0,w3,w4,w1,w2,w5],[w117,w100,w0,w3,w4,w1,w2,w5],[w117,w0,w3,w4,w1,w2,w5],[w6,w9,w11,w3,w1,w5],[w6,w9,w0,w3,w4,w20,w5],[w6,w9,w0,w3,w4,w1,w46,w5],[w6,w9,w0,w3,w4,w1,w5,w57],[w6,w9,w0,w3,w4,w37,w5],[w6,w9,w0,w3,w4,w5,w36],[w6,w9,w0,w3,w1,w5,w8],[w6,w9,w0,w4,w1,w5,w7],[w6,w75,w0,w3,w4,w1,w5],[w6,w31,w3,w4,w13,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 444) (nx := stop_x_6) (decHints stop_P 5837 [0x914c4962df662df7,0x9cf04c5d022af6b,0x81080c2f02f1df31,0xc8be12df76b2f045,0x7c58dd284c8b0a08,0xb6cccc620f4ca2f,0x52df3b4c4c0b4b4b,0xc052dff42df4c3b5,0x7c7c008b8b20fbd4,0x4c1ebb0e4c8b8b4c,0x2df562df6a2fbd4c,0x12df9008b462df36,0x43f0a62df8362dfe,0x8b6a62df4462df4c,0x2df562df7bb4c200,0x72df914c36f0496,0x52fbbebeb02d62df,0x2f02372df972df91,0x3df358752fbb4c6,0x36f997c8c0603df3,0xb703df8b53f2243f,0xb0e8bbb0e8beb0e8,0x803df403df78b8be,0xa5d62f08c8bbb4c,0xd3f3b0791061dfeb,0xdf06bd3f6b07913b,0xa08c007053e02de2,0x84f5ebb083700500,0x7b7b0b10f20e62bb,0xfbd2605fbb3dbb0b,0xbeb0e2ebeb62bb46,0xfbdbbbba7fbbbb2e,0xf38f3bdbbbb69f97,0xf97f023c3c202016,0x73f2048f20e03cf4,0x3e20202022e02020,0x22e0bd20042008c0,0x220e0209bf2058f,0xf5e08c2069f0e202,0xfbe0f6f51f2e0279,0x6e056f0089f2e051,0x7f51f51f250f2424,0xfe04f4f450f3e02a,0xb242408fe0f1f00,0x40b40b1e020e0b2,0x200204c2df200b6e,0x2623d23e0db0201e,0x202021e023e03d20,0xe022d2e200e03df,0x22d21e0e3f7e0db2,0x1e0320202021e026,0x21e089f7e005f4e2,0xe04fd0df1e06215f,0x200f03df20e02020,0x43d3e0db27e03d4e,0x2024e0223d260e02,0xe246fbd0e200cc20,0x56f6e02000e260,0x6021e024e024224,0xe7b20b2424ce0ac0,0x47b40b7e051f020,0x256556e07bce0e3f,0x5453c561e565b0e5,0xd2df453c3c9b3c1e,0x9b9b551e42254558,0x4a03df441e645b77,0x17bbb551e49b9b1e,0xb0bbb0bbb11b11b,0xbbbcbcbbbb1b221b,0xb115dbb122000dbb,0xdbbbb66fb7fcd3eb,0x1dc5b9b0b1d2020c,0xe00e10e01c1cb7f0,0x1211e090f10200b1,0xcd2020e014103e,0xe007f11e0210e011,0x100101166f212021,0x41ebb14abab15bf0,0xb2c2c4b4b78b8b74,0x1c1c55bb0a0dfecb,0xa0df50a0df5bbbb,0x3c3c53c25523399f,0x9f0a0df2e542e515,0xdf2e477224477339,0xbbff1df551c1c0a0,0x6bf25f08fbbfc3d8,0x3f35fb9fbb46c0e8,0xcbb4cbb92f10f16f,0xf28826676f1bb8b7,0x70f70f6697f6211d,0x5f63fc7f86f2ab55,0xd555c5c2c2cbbbb4,0xfb7f75f65f29fcdc,0xfe2f55fe2fbdbd29,0x199f70f570f5211d,0x95fbb4cbb92f3dec,0xf25feb8bb14fec5c,0x185fc7f8b8b25c18,0x72dff0f69f2e0df1,0xb2285fe7f8b8b22b,0xbbbb4b96fa3f24f4,0x2e0df2ca5f2c1c1c,0xf2d155e8fe8f1ebb,0x4c66f34fbb92f1f0,0x5f2bb2e0dfa6fbb,0x21fabec22bb4c7bf,0xcbb28f92fbb3d2bb,0xbecd7f5cbb001df4,0xfb6f92fbb35feb8a,0x11bba9fab5ce7f86,0xbb8b20f22eb711df,0x4bbb0e8b22eb8b8b,0xb2ceb8b4b8ba3f8b,0xb04f8b45f8b8b2c8,0xb92f8b120feb1aba,0x11dfebbb4c5dc9fb,0xbab8bbbebbbbb8b7,0xb8b4b4bbb2e8b00a,0xb8bf7f63f8b2c2ce,0x6fbb0e2bb2bb2aba,0xf2bb2bb2bbab2e24,0x42242bb2e22c22d9,0xb62267b7b1616122,0xbeb12266bb6bbebe,0xbbbc6fbbbb2b2b1e,0xbbdbbbba6f55fbdb,0xbb0bbb11b11b11eb,0x1e4b1b221b7b0b,0xb1c9fbbbb1176f22,0xfbc6fbbbb0efbbbb,0xf65f90fbb801dfbb,0xbcdbbbb14fbbbb34,0x90f90f2ebb90fbbb,0xbbb801dffb176fbb,0x7bfbb28fbbfba7fb,0xb90fcdbbd9f90fbb,0xffb4c4cfbbb4b4bb,0xf0e4b18f6bfb6ff3,0xba3fa3f4b4ba3fa3,0xb4cfb4cfb4cfb4cf,0x5f0e90fcdfb4b4bf,0xa3f4b4ba3fa3fcd7,0xf50f4b4b90fcda3f,0x14b4b110e20e12a3,0x45e8f0e29d15102e,0x203c44f3c0131c1c,0xf38f55f016333c20,0xb3c7b83f20203cd6,0xdfd6f44f65f10016,0xdc44f20203c3c901,0x1b5b3c3cf4f901df,0x44cdcd0aa0dc22dc,0xf90f4edcbaf00baf,0x4cd50f50fdcbaf75,0xbaf90fbafbafcd4,0x7f0102233c3d3202,0xb1e00e1023ce6fd,0x4100e14b01e12120,0xe1200cd2023e01,0x191fa0e12120e602,0xe2b5f2b2014100e,0x202022e00e10e0bd,0x18c00e121062e020,0x73f02bd2010140e,0x21b7b0b0e20e121e,0x191fa110121120e1,0x20228c014141fb01,0xe108c048c90f20,0x1120e10020027b1e,0x10141410011a0112,0xe0113e090f2020e0,0xf21220e04b100210,0xe10154f01101196,0xa01121210e0220e0,0xf01cd168f1010011,0xe01015e014f22007,0x4d02e117f9e100f,0x4fe06be0744f799e,0xbd2b8bf2b7d442b0,0xbd1e0f6fbe09c2e0,0x173f6e058f0438f4,0xdf52552551e2441,0x540011001c1c540a,0xd1e0dfe9f54f64f2,0xe8f0e52254e0501e,0x42e0705e8f19d7e0,0xe53e027720a0df4,0xf95f2020223d3001,0x2332bc20e1013c68,0x2e8f0e212e8f230e,0x1e14b14beded4ed1,0x1e0df0e19d100e10,0xf9d9d29d9d1e279f,0xb4b1c1ceded0e2e8,0xd3b11005500eded4,0xf5bf78f122020222,0xe0df011ed1e0dfab,0xf2202022eded15f3,0x20032121101ed0f9,0xe01191f1aa5f0e21,0x210e00e1e9f01011,0x58f02a6f2122e020,0xabf011e0118c10e0,0x221225210e211011,0x1091f1a124f221c1,0x550f164f101011fb,0x210e3f1e0111c1c0,0x34f2122120e0200,0x178f1011010a1010,0x2089f1e023e01cd,0x7bf3e2120e021e02,0xcd2f9f25e0a21e0,0x22e022e045e0df1e,0x28f2212e21e0220,0xcd004b11df00a27e,0xe025e0bbf022e6f2,0xe20e02021e0256f1,0x21214b0e2d9f90f1,0xe4777e04224a25e0,0x45b623df42020401,0x448a0df242490f3e,0xdf1e4cd4a04050f,0xdf8a0df90f4dc48a,0x23df2e00e14008a0,0xf2424ee0d23df00b,0x4e02c6f51f51f250,0x6f450f2e0f6f051f,0x31f10f31f06fe04d,0x31f31f917c1e210f,0x77131f11001117f1,0x701191e190e131f1,0xe9b5b5b1cbb4c70,0xb0b1c9b11b11b13c,0x9b1775b5b1b771b9,0xc3c0e1c6b1c1c19b,0x7110e0210e010e03,0x5b1c704001711010,0xe71b0b77475b5b77,0x46b71179b7747442,0xc9b9b09b01af9b6b,0x49b9b0cbcb06b9bd,0x51df27f1c1c10014,0x9fd2f0bcd0922dfa,0xb6bdc0e1bcbf15d1,0xb1c776b1b1b275b5,0xb1c1b1bfbfb6b226,0x7f1c6b1c88f0b1c0,0xc6b661df98f0b0bb,0xb0c0b0b7b00fe0b1,0xb5de1f5d1af0b00,0xe0b5d4c4ccbf0b4d,0xc5f0b88f4e0bd5f9,0x272df1e0be1f4c4c,0xf5dc5f9b710af5d1,0xb00b0d2f0b66fa8,0x220cf7727f997b1e,0xbb92292b002b1001,0xb98f2e0baa0dfbb,0xb1e0b00b00bd2f1e,0xb1c221ccbfbfbcb7,0xb0b1c0b2002440b0,0x1c0b0b1c1c0b3af0,0x1ca1f0b440b88f0b,0x1b21b41bdc9b5b5b,0x9b0b5b5b449b229b,0x6b1c1c9b3c1b441b,0xb1dcdc761dfdbf1c,0x1c9b5b1d0b0119b6,0xf2227f7b1e0b00b0,0x2b002b1001779911,0xbb8f98f0b11fdbf,0xb1d3e0b3c3c9779,0x224afa0e2a007b2a,0x22004242e2cbcb,0x10a00e20b20b0a02,0xb000b0700b02010b,0x40b1107e11e09000,0x2d1df2b20b29272,0x97002b70b7920b0,0x4771d1d470bc02b0,0xb00710019711f722,0x7711f11f74472272,0x20e11cbc2bc0201d,0x21b07200cbcb2200,0xf224222b21e120af,0x2a005c2df2a1e1a8,0xe2cbcb226d1dfa0e,0x21e0220b2e1f2001,0x70042278e0402e1f,0x70e04071001970b,0xbdbcbcb0cb0e071e,0x20cba4cb4cb44fbc,0xbfbcbcb0b0efb20c,0x9c2df2a20020bfb0,0xcbed1df2a2002a00,0x22c5f2e2002cb2,0xbcb2004220b2ebf2,0xe4cb4cb4cbcb040c,0xb440b42023e4cb0,0xb04040b200240b4,0x4fb44cb40b40b40b,0xb3e40b424240b2e,0x19b9b74b07020024,0x9b71b110cb700220,0x4119b71170e41e17,0x7745b45b5af40094,0x49b44224e41b0b4,0x7f492277412fbc04,0x24002b1140e04142,0x1d445afdbf0e4277,0x20e15b5b25b020,0x6b21b20040cbcb22,0xe16b270e22b21e12,0x20e1cdbc2bc02042,0x1b27240cbcb2200,0x1e1cd0e22b21e120,0x40cb407745b5b040,0x744100129b41b277,0x1011e0101e46b47,0x200a0e011b0e1a,0xb71c71721be01109,0x71e077a040010011,0x406d0202b06d01c,0xe0acac00b00b06d,0x20b2bfbf2b7d442b,0xaa0df20b242421e0,0x24b8f40b21e022,0x2d1df20bd1df022,0x192b0b97d772b9e,0xb2b04002b25e0210,0xb41b2114be02b002,0x41e0770400100146,0x2111b9b779ae046b,0xb072e0990a001001,0x412720e419b9b79,0x71e17005b1e1cb07,0xcc3f1e9b09b0119b,0xcb06b9b21b21b1c1,0xb9b9b361df0cfcb0,0xb9b9b6b1001726b5,0xcb2000e212126e06,0x10011b2cd1df27e0,0x9b6b21c29a8e049b,0x9910017115b8e09,0xcb23e021210e2ae,0x46e010011e072240,0xe07171774e072724,0x6b6b0409b9b10011,0x272e4cb0402723e4,0x4b09bc10010e49b7,0xf19fe5f19f122f90,0x9e5f11202019f9e5,0xe179b79771190cb0,0xdf16b906b090e6b5,0xf120af2922ebf561,0x190cb02b982f6b5b,0xcb0207e170709b91,0x90cb0cb070cb0cb0,0xcbcb27d1dfcb1cb1,0x7cb1e120b2927242,0x70b793e19cb00cb7,0x705b05b05b0205e1,0xdcb15b15b05b05b0,0x20b2927242cbcb21,0xe19cbcb95b7001e1,0xcb0205e175b75b3,0x190cb0cb070cb0cb,0x27240e02f1fcb1cb,0xb9cb77cb1e120b29,0x70b7911cb2e19cbc,0x1df22b5e00e1a3e1,0x192b0b90e02b23d,0xb020e02b073e0710,0xcb0cb0cb0cb070c,0x9d1dfcb27241cb19,0xcb1e120b292cbcb2,0xcbcb91e179b79007,0x470b0b07070b7e19,0xb0b4e7974427247,0xb77002b100170b7,0xd0df20b242401fe0,0xdd0df02d5fdd0dfd,0x43af40b1e00c2e0,0x1df11f11f5af19fe,0xe0bd1df090b0b947,0x3e00e1be090b0b95,0x583385561b4e58b5,0x9f70f0e51cf80f5e,0x7861df2cf1c3cf9,0xb44cbb4c4cf742df,0xdf422df48b582df8,0xb4b4b0b62c2c6522,0x3b3b64c80f6ec4c0,0x1c1cbbbb4c4c5500,0xc1cf80f580f54c4c,0x70bb4c6074c3b3b4,0x702cf6afbbbb0170,0x553cf6afbb4c1070,0xb5a82df1e565256,0xc3c3325521e360e5,0xca1f551cf80f0e53,0xdf53c72e5d4f5111,0x1e5811df5cf1c6e1,0x80f9b9c0df11d4f1,0x1df7af1c7e1df3c3,0xe53385855772e581,0xe1df106710101e75,0x592df3c161610e39,0xb13360e367760b0b,0xaf2cf80f2b2b13b3,0xc6cf0e3c8e1df3c7,0x1010333c3c80f0e3,0x11b16b79e1df1077,0x1b0b0b692df3c11b,0xb1771b1b6b6b1b77,0xcf26fa1f0e3c16b6,0xc3c6cf0e3c7e1df3,0x109b9b3c3c6b6b3,0x11e06070111e0702,0xb0100e130e18c014,0x1e4660080f70e043,0xe42e346640b8c2df,0x2235441c1c4480f0,0x11007110e0210e0,0x15755151c7401711,0x779b9b55101e130e,0x3e743e7ce1df31f0,0x2ba72217551c1c44,0xe191fa101a7117,0x772b0e041ce1df17,0x10e07110e02105cf,0x11de1df13118c010,0x72217007af70e040,0xa101018c71172b4b,0x78c44d1f1171191f,0x7020106e1df78c8c,0x1011e07070111e0,0x1df740016b11711a,0x22e040204042e07e,0xf5e040e041e06040,0x4008e1df400be1d,0x1350e01100115040,0x1df31f7070775700,0x5b830530308717de,0xf8a1f3138787335b,0xb476e10e3113c14c,0x5b5b4742e3973375,0x72d2d6b6b1e132e7,0x9ed12282fed18337,0x670b745e12b9119b,0x7ed1d1d0e472e376,0x1331780f33c777cf,0xb2e71b0b7740e32b,0x3c777cf77d474475,0x7ed17117eded6b77,0xe10f2df2e05b7,0x4d1f4774ce0e23df,0xf1e0be1df2e046af,0x76cf9e1df7cf7d1,0x4c7084b1b10709fe,0x12e0270fe1dfebbb,0xe070e08c070e071,0x2df4e0407ad0df33,0x46b47740a04fe0fe,0x9e076b76bde0426f,0x4b4b3b6cccc66c3b,0x4c3bfc3b3b8b8b0b,0xbe1fe1f33352df3b,0xdf3b3d1e43b8b8b3,0xcfe1f3b3b5d3d1f1,0x3e0f6c6c3b3be1f8,0x672dfdc47fdc3deb,0xbf8cf3f1df7572df,0xf855103df8b88b86,0xb25f8b3b0e8b003d,0x3b86b3f1df6b85b5,0x962df91903df3beb,0xf1df27f1dfaf1df2,0x25f1df411df54964,0xcf6f1dfccf038b0e,0xe922503df8411dfa,0xf1df0066004b4b01,0x100122008f1df33a,0xdf229d9db61df9d,0xafdcf1c1c8b0df8b,0x11dfbcf411dfc4f0,0x62200204b2011554,0xc21e109d20032006,0xdf11c4f224222b2b,0xb0dfb90dfc4f48b0,0x4f193f1e1002df19,0xfecf9b502df0181c,0x2209537202df111d,0x170e50560054b00,0xdf9bfcf9b9b3e510,0x2df9cf55111df402,0x57b62dfcc61b4b26,0xf1022df1081702df,0xc63b3b583b6c9bb3,0x8b8b0b4b4b0b6ccc,0xc702df02f6c802df,0x1c1c3b6c252df4c4,0xc558b3bb02df3b8b,0x1c5d5d6ca02df6c6,0x68b8551af902df1c,0xebeb43b3802df554,0xdfc8fe02df46b76c,0xf23b3b4eb2f3f902,0xdf9d2df6b6b46b0d,0xb3b63b6c9bb3f4c0,0xe5441a0df6b1b44e,0x9b0e5ef2df58b511,0xdfb51dfeb9bc8f0e,0x2df3b6c9bb3f8903,0x543b6c9bb3f510ef,0x4180e59b0e597410,0xc02df882e49b41e5,0x8b6b8b7784103df8,0x9b35f8bb02df3b0e,0x853beb6be02df0e8,0x44ebeb0dbdb03b3b,0xf6ce0f2b002b1001,0x27f37f3bf6c4bf4b,0xbcb06b6b3b3b1e6c,0x3f100144c3fc8f0c,0x1df37f1edcb3f00b,0x9bb3f47fb3fb3f35,0x12df212df828819b,0x112df3b4c0df3860,0x85066004b4b08822,0xb1001225212df0e0,0xb412df6b886b49f3,0x204b20113b312df6,0x1082020050662200,0x118280e22b226b1e,0x30751852e16b886b,0x5005504f512df57,0x1e10570110560057,0x75119b9b75512255,0x61bb4f5c58115711,0xf64c4c612df258cc,0xf0b6610f0ecc1c0d,0xb712df4b7b4b912d,0x42df3b3b702df0b0,0xf8b8b7c7c812dfc,0xc4c8b22444c4c2b1,0xfc12df10f10f8b4,0x10fcbfa12df4c4c1,0xfbdcd162df6612df,0x1d12df18b062dfe2,0x2dfd2f0b4bcd010f,0xf062df712df15d76,0xdfc62df762df172d,0x2df1122df18b6611,0xc62dfcc0b7bbda81,0x1f0b7bbd010f1eb,0x2df10feb1ebe62df,0xffb7b1b162df8cb1,0x912df1222df172d,0x22df5d42ffb7b90f,0xfb12df76fa12df13,0xc85603df3beb9bc3,0xdf1bb4c803df0a08,0x12df511dfeb5d322,0x11dfeb5d222df8bd,0xf8bf12df8b122df5,0xf5f52df08b8b703d,0x10660074b047422d,0xe492f4100155133,0x1e71c1c77522df4c,0xb442b02bdb02e655,0xb662b1e6200262be,0x667d62b2b6d61e2,0x4b00e8486622df48,0x1845115066004b,0xbbbb3b9a0df3b3b1,0x2df3b86b822df6b8,0xe6ab53bab3b53b72,0x22df3b50b7b7b0b1,0xdf612dfa22df53bd,0x65665b22dfa2fc22,0xb56650b3b53b0b56,0xdf6651e651e63b53,0x50b3b3b0b50e6632,0x7b88f0bf22df7b0b,0x553b1cf5e22df3b5,0x22dfeb5e589b9b58,0xc232df1b5c7f0e5a,0x5032df461dfeb561,0x1bb4f45f65b22df2,0x563fc22df8b58cc6,0xe8b1e8558833586,0x1b86f8b66d22df3b,0xeb666b332df881b8,0x88b0e833fe1df83b,0xe22df3bd4f3b3b1e,0xb432df8d4f70f70f,0xb55663b132df81b6,0xb33eb0b0b6620e3e,0x1e60b0b3b223b66e,0xb1e6e0f55f0ee0f,0xf132df98f532df0b,0xb274b6b4b6cc662c,0xf232df77332df1b1,0xbfbfb6b226bb4fb4,0xbdc7bdcb4fb4f1b1,0x75f65f2edcf22df7,0xdf451df532df7b7b,0x1b1bb4fb4f3cf432,0x2800331e08820e08,0xdf3b3b558cc81b82,0xdfbbbb732df3b9a0,0x50e13b832df6b932,0xb32df042dfecab2d,0x4e0dfe32df]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w6,w31,w3,w4,w1,w2,w5],[w6,w53,w0,w4,w13,w1,w2,w5],[w6,w35,w11,w3,w1,w2,w5],[w6,w35,w0,w3,w4,w20,w2,w5],[w6,w35,w0,w3,w1,w2,w5,w8],[w6,w35,w0,w4,w1,w2,w5,w7],[w6,w121,w0,w3,w4,w1,w2,w5],[w6,w11,w3,w20,w1,w2,w5],[w6,w11,w3,w13,w1,w2,w5],[w6,w11,w3,w1,w37,w2,w5],[w6,w11,w3,w1,w2,w46,w5],[w6,w11,w3,w1,w2,w5,w57],[w6,w11,w3,w1,w2,w5,w36],[w6,w11,w1,w2,w5,w7],[w6,w56,w3,w4,w1,w2,w5],[w6,w0,w3,w4,w20,w13,w2,w5],[w6,w0,w3,w4,w191,w1,w2,w5],[w6,w0,w3,w4,w13,w37,w2,w5],[w6,w0,w3,w4,w13,w2,w5,w36],[w6,w0,w3,w4,w160,w1,w2,w5],[w6,w0,w3,w4,w42,w1,w2,w5],[w6,w0,w3,w4,w42,w2,w5],[w6,w0,w3,w4,w1,w193,w2,w5],[w6,w0,w3,w4,w1,w2,w115,w5],[w6,w0,w3,w4,w1,w2,w94,w5],[w6,w0,w3,w4,w1,w2,w5,w268],[w6,w0,w3,w4,w1,w2,w5,w143],[w6,w0,w3,w4,w1,w2,w5,w129],[w6,w0,w3,w4,w1,w45,w5],[w6,w0,w3,w4,w102,w2,w5],[w6,w0,w3,w13,w1,w63,w2,w5],[w6,w0,w3,w13,w1,w2,w5,w8],[w6,w0,w3,w1,w2,w5,w8,w36],[w6,w0,w4,w20,w1,w2,w5,w7],[w6,w0,w4,w13,w1,w62,w2,w5],[w6,w0,w4,w13,w1,w2,w5,w7],[w6,w0,w4,w1,w37,w2,w5,w7],[w6,w0,w4,w1,w2,w46,w5,w7],[w6,w0,w4,w1,w2,w5,w57,w7],[w6,w0,w4,w1,w2,w5,w7,w36],[w6,w0,w1,w2,w5,w7,w8],[w6,w3,w1,w2,w5,w24],[w202,w0,w3,w4,w1,w2,w5],[w105,w9,w0,w3,w1,w2,w5,w8],[w105,w9,w0,w4,w1,w2,w5,w7],[w105,w11,w0,w3,w1,w2,w5],[w281,w0,w3,w4,w1,w2,w5],[w9,w26,w0,w3,w2,w5,w8],[w9,w26,w0,w4,w2,w5,w7],[w9,w11,w0,w3,w2,w5,w36],[w9,w11,w0,w1,w2,w5,w7],[w9,w106,w15,w0,w4,w1,w2,w5],[w9,w40,w15,w0,w3,w4,w2,w5],[w9,w40,w0,w3,w4,w2,w5],[w9,w108,w17,w0,w3,w4,w2,w5],[w9,w108,w0,w3,w4,w1,w2,w5],[w9,w17,w0,w3,w4,w2,w5,w95],[w9,w17,w0,w3,w4,w49,w5],[w9,w17,w0,w3,w1,w2,w5,w8],[w9,w17,w0,w3,w2,w5,w8],[w9,w17,w0,w4,w1,w2,w5,w7],[w9,w17,w0,w4,w2,w5,w7],[w9,w15,w0,w3,w4,w78,w2,w5],[w9,w15,w0,w3,w4,w2,w5,w36],[w9,w15,w0,w3,w43,w1,w2,w5],[w9,w15,w0,w3,w1,w2,w5,w8],[w9,w15,w0,w59,w4,w1,w2,w5],[w9,w15,w0,w4,w1,w2,w5,w7],[w9,w15,w0,w4,w1,w2,w7],[w9,w58,w0,w3,w4,w2,w5],[w9,w18,w0,w3,w1,w2,w5],[w9,w100,w0,w3,w4,w2,w5],[w9,w0,w3,w4,w1,w2,w115,w5],[w9,w0,w3,w4,w1,w2,w5,w143],[w9,w0,w3,w4,w1,w2,w5,w95],[w9,w0,w3,w4,w1,w80,w5],[w9,w0,w3,w4,w1,w49,w5],[w9,w0,w3,w4,w1,w27,w5],[w9,w0,w3,w4,w2,w5,w269],[w9,w0,w3,w4,w2,w5,w95],[w9,w0,w3,w13,w1,w2,w5,w8],[w9,w0,w3,w1,w2,w5,w24],[w9,w0,w3,w2,w5,w8,w36],[w9,w0,w4,w13,w1,w2,w5,w7],[w9,w0,w4,w2,w5,w7,w36],[w9,w0,w1,w2,w5,w7,w8],[w118,w15,w0,w3,w4,w1,w2,w5],[w21,w26,w0,w3,w1,w2,w8],[w21,w11,w0,w85,w1,w2,w5],[w21,w11,w0,w72,w1,w2,w5],[w21,w11,w0,w1,w2,w5,w7],[w21,w150,w0,w3,w1,w2,w5],[w21,w98,w0,w3,w1,w2,w5],[w21,w17,w0,w3,w1,w2,w8],[w21,w44,w0,w3,w1,w2,w8],[w21,w18,w0,w3,w1,w2],[w21,w18,w0,w3,w1,w2,w5],[w21,w0,w85,w1,w2,w8],[w21,w0,w3,w68,w1,w2,w8],[w21,w0,w3,w1,w162,w2,w8],[w21,w0,w3,w1,w2,w5,w24],[w21,w0,w3,w1,w2,w8,w36],[w21,w0,w3,w1,w8,w19],[w21,w0,w72,w1,w2,w8],[w21,w0,w4,w1,w2,w7,w36],[w21,w0,w1,w2,w7,w8],[w283,w0,w3,w4,w1,w2,w5],[w284,w0,w3,w1,w2,w5,w24],[w203,w17,w0,w3,w4,w1,w2,w5],[w203,w0,w3,w4,w1,w2,w5],[w75,w11,w0,w3,w1,w2,w5],[w75,w15,w0,w3,w4,w1,w2,w5],[w75,w0,w3,w1,w2,w5,w8],[w75,w0,w4,w1,w2,w5,w7],[w132,w31,w0,w3,w1,w2,w5],[w132,w0,w3,w13,w1,w2,w5],[w206,w18,w0,w3,w1,w2,w5],[w26,w0,w3,w76,w1,w2,w5],[w26,w0,w3,w1,w2,w5,w8,w19],[w26,w0,w3,w1,w2,w8,w19],[w26,w0,w4,w1,w2,w5,w7,w19],[w26,w0,w1,w2,w5,w7,w8],[w119,w0,w3,w4,w1,w2,w5],[w119,w0,w3,w4,w1,w2,w5,w19],[w147,w0,w3,w1,w2,w5,w8],[w31,w53,w0,w4,w1,w2,w5],[w31,w17,w3,w4,w1,w2,w5],[w31,w0,w3,w4,w1,w2,w27,w5],[w31,w0,w3,w4,w1,w2,w5,w19],[w31,w0,w3,w1,w63,w2,w5],[w31,w0,w3,w1,w2,w5,w8],[w31,w0,w4,w1,w62,w2,w5],[w31,w0,w4,w1,w2,w5,w7],[w207,w0,w3,w4,w1,w2,w5],[w287,w0,w3,w4,w1,w2,w5],[w53,w11,w0,w13,w1,w2,w5],[w53,w0,w4,w1,w2,w27,w5],[w53,w0,w1,w63,w2,w5],[w35,w11,w0,w1,w2,w5,w7],[w35,w18,w0,w3,w1,w2,w5],[w35,w0,w3,w4,w20,w2,w5],[w35,w0,w3,w1,w2,w5,w24],[w35,w0,w3,w1,w2,w8,w19],[w35,w0,w4,w1,w2,w7,w19],[w148,w0,w3,w1,w2,w5,w24],[w149,w18,w0,w3,w1,w2,w5],[w149,w0,w1,w2,w5,w7,w8],[w169,w0,w3,w1,w2,w8,w19],[w208,w0,w4,w1,w2,w5],[w170,w0,w3,w4,w2,w5],[w121,w0,w3,w4,w20,w1,w2,w5],[w209,w0,w3,w4,w1,w2,w5],[w171,w56,w0,w3,w1,w2,w5],[w291,w44,w0,w3,w1,w2,w5],[w11,w294,w0,w3,w1,w2,w5],[w11,w58,w3,w1,w2,w5],[w11,w0,w3,w68,w1,w2,w5],[w11,w0,w3,w13,w1,w86,w2,w5],[w11,w0,w3,w13,w1,w2,w27,w5],[w11,w0,w3,w125,w1,w2,w5],[w11,w0,w3,w51,w1,w2,w5],[w11,w0,w3,w1,w381,w2,w5],[w11,w0,w3,w1,w2,w80,w5],[w11,w0,w3,w1,w2,w261,w5],[w11,w0,w3,w1,w2,w45,w5],[w11,w0,w3,w1,w2,w128,w5],[w11,w0,w3,w1,w2,w27,w5],[w11,w0,w13,w1,w62,w2,w5],[w11,w0,w13,w1,w2,w5,w7],[w11,w0,w1,w2,w30,w5,w7],[w150,w0,w3,w1,w2,w5],[w172,w0,w3,w1,w2,w5],[w299,w0,w3,w1,w2,w52,w5],[w106,w40,w0,w4,w1,w2,w5],[w106,w15,w0,w4,w1,w2,w19],[w106,w0,w4,w1,w2,w33,w5],[w106,w0,w43,w1,w2,w5],[w107,w66,w0,w3,w4,w1,w2,w5],[w107,w0,w3,w4,w1,w2,w5],[w107,w0,w3,w4,w1,w2,w5,w19],[w217,w18,w0,w3,w1,w2,w5],[w217,w0,w3,w1,w2,w5,w8],[w40,w15,w0,w3,w4,w1,w2,w19],[w40,w15,w0,w4,w1,w2,w7],[w40,w0,w3,w4,w1,w2,w33,w5],[w40,w0,w3,w4,w1,w2,w5,w19],[w40,w0,w3,w4,w2,w30,w5],[w40,w0,w3,w43,w1,w2,w5],[w40,w0,w3,w1,w2,w5,w8],[w40,w0,w59,w4,w1,w2,w5],[w40,w0,w4,w1,w2,w5,w7],[w308,w0,w3,w4,w1,w2,w5],[w218,w0,w3,w4,w1,w2,w5],[w310,w0,w3,w1,w2,w5,w8],[w311,w0,w3,w4,w1,w2,w5],[w98,w0,w3,w1,w2,w5],[w322,w0,w3,w4,w1,w2,w5],[w177,w0,w3,w4,w1,w2,w95],[w155,w17,w0,w3,w1,w2,w5,w8],[w155,w18,w0,w3,w1,w2,w5],[w155,w0,w3,w1,w2,w5,w8],[w324,w0,w3,w4,w1,w2,w5],[w17,w58,w3,w4,w1,w2,w5],[w17,w0,w3,w4,w1,w2,w264,w5],[w17,w0,w3,w4,w1,w2,w127,w5],[w17,w0,w3,w4,w1,w2,w27,w5],[w17,w0,w3,w4,w1,w2,w5,w143],[w17,w0,w3,w4,w1,w127,w5],[w17,w0,w3,w76,w1,w2,w5],[w17,w0,w3,w369,w1,w2,w5],[w17,w0,w3,w370,w1,w2,w5],[w17,w0,w3,w137,w1,w2,w5,w8],[w17,w0,w3,w1,w63,w2,w5],[w17,w0,w3,w1,w2,w5,w8,w19],[w17,w0,w3,w1,w2,w8,w19],[w17,w0,w3,w2,w30,w5,w8],[w17,w0,w4,w1,w2,w5,w7,w19],[w17,w0,w4,w2,w30,w5,w7],[w17,w0,w1,w2,w5,w7,w8],[w224,w0,w3,w4,w1,w2,w5,w19],[w225,w0,w3,w1,w2,w5,w8],[w56,w0,w3,w4,w1,w2,w5,w19],[w56,w0,w3,w1,w2,w5,w8],[w56,w0,w4,w1,w2,w5,w7],[w325,w0,w3,w4,w1,w2,w5],[w90,w0,w3,w13,w1,w2,w5],[w90,w0,w3,w1,w2,w5],[w228,w0,w3,w4,w1,w2,w5],[w44,w0,w85,w4,w1,w2,w5],[w44,w0,w3,w76,w1,w2,w5],[w44,w0,w3,w1,w2,w5,w8],[w44,w0,w72,w4,w1,w2,w5],[w44,w0,w4,w1,w2,w5,w7],[w71,w0,w3,w1,w2,w5,w8],[w71,w0,w4,w1,w2,w5,w7],[w229,w0,w3,w4,w1,w2,w5],[w331,w0,w3,w4,w1,w2,w5],[w135,w0,w3,w1,w2,w5,w8],[w135,w0,w4,w1,w2,w5,w7],[w15,w0,w180,w3,w4,w1,w2,w5],[w15,w0,w3,w4,w68,w1,w2],[w15,w0,w3,w4,w51,w1,w2],[w15,w0,w3,w4,w1,w78,w2,w19],[w15,w0,w3,w4,w1,w2,w80],[w15,w0,w3,w4,w1,w2,w27],[w15,w0,w3,w43,w1,w2,w19],[w15,w0,w3,w1,w2,w8,w19],[w15,w0,w59,w4,w1,w2,w19],[w15,w0,w4,w1,w78,w2,w7],[w15,w0,w4,w1,w2,w33,w7],[w15,w0,w4,w1,w2,w30,w7],[w15,w0,w4,w1,w2,w7,w36],[w15,w0,w4,w1,w2,w7,w19],[w15,w0,w43,w1,w2,w7],[w15,w0,w1,w2,w7,w8],[w230,w0,w3,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 444) (nx := stop_x_6) (decHints stop_P 7759 [0xdf52b2bbcbc60e16,0x22bb2df5c32dfd32,0x32df64e0df4b4b11,0x8b0dfabab6220e6a,0x8f142df1c1c8b0df,0xdff32df4e0dfc4fa,0x5716f1df5d1554e0,0x6fb32df5d242df4b,0xb012df8b3bd2f0b9,0xc3b622342df3b038,0x3b3b663b2cb52df2,0x3b3b0b0b3b4b7b4b,0x663b3b452df3b3b6,0xc3d542df3b3dec3b,0xbe1f442df4c3b3b4,0x52df3212df84c2e3,0xdfeb1342df862dfc,0x52dfeb1c2df31312,0xec0df6f62df0b7bd,0xf71412df7c2df13d,0xb7be52df4b012c2d,0x2df272df1b872dff,0xb5c818b108114f44,0xdf842df67ccc61b4,0x53b3e8b1c3b8b942,0xc72df8beb2c62c65,0xdf1c8b4b0b4b8beb,0xb5ab6656c8b5d652,0x5842df8b4c8b6aba,0xfb42dfa22df8b58b,0x1df8b702df03342d,0x22b42dfd42df8b4f,0x2d6182dfd72df2c6,0xb2de72df2d2d2c6,0x242df0b7b752df4b,0x52df1c1c4c4c4b0b,0x3b62d2d64c4cc5f8,0x8b333b4c4c3b553b,0x41e8bb02df3b8b5d,0x82df8beb2c62c61e,0xb4b8b4b0b8b0beb0,0x3b5d952df5d8b7b8,0x2dfd22df8b3b0e8b,0xabab8bab668b3bd4,0x2b8b8b4c8b152df6,0xeb4c2e8b22448b4c,0x68b66f0df8b2c68b,0xb8b4c8beb282df2c,0x2df4b0b8b0b7b8b4,0xf3b8bb22df8b5da5,0xe8bab6ab68b512d,0xb1e8b4c0e8b0020f,0xb8b2c62c6ebbb8be,0xf8b4b8b4b0b4c4cb,0xb3b8b8be42dfc22d,0x4008b4cab6ab68b8,0x3b4c8b3b8b622df4,0x4cbb3b2c62c6bbbb,0xdf1e3b4b3b4b0b4c,0xb63b61e3b4c3be22,0xb3b4c732df3b3b63,0xf902df0b0fb0cfb0,0xe4b652df8cf952d,0x7ba52df4c4ca12df,0xbfb0b7b7b4b4b7b,0xbfbfb0bfbfb0bfb,0xbfbfb7b0b482dffb,0xf22df0e7b0bfb4b4,0x442df4c4c852df0b,0x7b0b7b7b4b4b7b7b,0x7b7b4b4b7b0b7b0b,0x8335b5b60e160e0b,0x4b4b1122c52df0e3,0xab6220e6a42df63b,0x86be52df6b886bab,0xdf531e83bd52df3b,0x85fc32dfb42df7f1,0xc42df755730962df,0xfd42df5af1df70e5,0x203df0a4fe7fd32d,0xf58b138b5742df4c,0x59cf31f7f8abe42d,0x42df52f1df303df5,0x8c8c021f21f5525f,0x8f1df303df50aa00,0xf403df00e12df0e5,0xc0df4c2c0df92f92,0x21f5521f052df4c2,0x2af372df1c1cbbbb,0x55161dfd62dfbbbb,0xcab152df18b108b1,0xdf7ebcc61b4ba9f5,0x252dfb2f11801ef2,0xdf3cc61b4bb9f8ab,0x2dfc2f119cf01003,0x1b4b08fff1dfab35,0x1007073bcc6572df,0xf3b672dfbbabbb4c,0x8abbb4c10080022d,0xdf772df4c80018b0,0x5b5b8826962df032,0x1821862df3383b3b,0xf3b49f3b3b6b6b1e,0x6b95f49f8228452d,0xc83b86b872df1b88,0x884cf8553bf62dfc,0x8483380aa006b6b0,0x51df3b3b6b6b7007,0xbbbb8848552df3b0,0xf3b86b972df6b0e8,0x31acfeb1883b072d,0xb7ba5f2de32dfeb5,0xc03df31bcfeb1cc0,0x7b2da6ff32dfeb01,0x722df3ba72df0b,0x7832df6132dfbbeb,0x18f652df3f1dfc8f,0x2df942df772df21b,0xdf571ccf023df123,0xb7b24f042df4b752,0xdf71dcf123df11bf,0x42df4b852df10e13,0xf6ba72dffb7b34f1,0xb6f952dfc3f7e02d,0x4b472df4b1b332df,0x9f1b4ba52df62f10,0x322df922dffb7bc,0x822df011b4bbb4c1,0x432dfbb4c323df00,0xdf7737f99932df1b,0x52f011b12df22a23,0x92b002b7b007b100,0xc6fbb51fbb51f922,0xb7b0b7b0b51f7b7b,0x7b6afa72df532df7,0xfbfb0bfbfb0b0b5e,0xf1df082dfa02df0b,0xbc12df62c6c72df1,0xc2c6f0df282dfbbb,0xe6fb0bfb0b382df2,0xbd5f0b482dffb0b1,0x32df1e6fb2c2cfbf,0x542dfbbbbe72df66,0xe6642df2c2cf72df,0x6004b4b770076009,0x410010ab20133106,0x7477582dfeb0e45d,0xb0778b5751e71c8b,0x13b3bc92df80f0b7,0x26f83f7b03b682df,0xb682df16b6be92df,0x201e266222c2c226,0x222d252cb0224b4b,0x21c1c45222d1e22b,0x26620024b012211e,0x53e210019d252002,0xb22452254229b9b4,0xb36c0e33b1d2233,0xfe0f3b3633c60e3,0xb11f882df1d3b3de,0xf77226b6b333d0e3,0xb70b0bdc6b6b4d0d,0xc4d0df6b6b3c1b71,0x4f882df0edc6bdcd,0x22335b5b4d0df6b9,0xf3b3b363c3c0e33b,0xa1f3d4fe22df3bd4,0xfbfbcb353630ba1f,0x2440b0bdc22dccb,0xb0b83f7b7b007b20,0x7b7bdcdc7b0a2df0,0xb7bdcdcf22df7bdc,0xe7ba1fa1f0b440b7,0xc7b0119b6b10b0b1,0x531e11c9b5b1d0bd,0x11dfc82df9be82df,0x1171e50e15b82df0,0xf1e53361e565b0e5,0x11dfd82df9bf82d,0xb158136c9bdaf3c2,0x339b4e54453365b7,0x5b330e54855440e5,0xe3643b46266c2e4,0x4fe4f3b223b62646,0x3c3c64460b0b1e3e,0xbf6c6ce0fe0f6c66,0xc331e6cdbf092df3,0x1b446b446b41b24d,0xaf446b226b1b21b4,0x441b0b0b6b6bdafd,0x3edcdafdaf3c3c1b,0xdaf47f651df092df,0x3d5bd92df0e19b9b,0xd5b9c0df5192df53,0x1ecf3d15292df533,0xdfc82df3d30b7ba1,0x11402df3b15cf392,0xdf16fd82df30b7b0,0x2dfdf2df17af492,0x92df83f7b5b8c115,0x6b16e1dfdce82dfd,0xf6b83f7b10011fcf,0xdf492df44f1cf82d,0xdf17e1df292dfa01,0xdc22dc1202dfee2,0xfcaf00caf77990aa,0xdfa01df392dfdc44,0x3edc1c1cb82df192,0x51ecaf9779d0fd0f,0x3355656555b5570e,0xe5a82dfa1f0e51c5,0xf592df1c692df3c0,0x2e0f2bebeb2ba61d,0x264660dbdb0e0f2,0xe0f337d6ebeb6620,0xb0b38fe0fe0f6e0f,0x6b8f892df4f0df60,0x8668e1df792df664,0x53c66335b5b1e31e,0xdf3c3cd4f83d4f33,0x115013992df6ba92,0x100500e53365b7b5,0x550030e548005535,0xe75b87e500510330,0xe583e58833577580,0x45b85332e5818330,0x852258833544580e,0x6e51550e13315585,0xdf589be92df5b5b8,0x1e5335883353bc92,0xe33c55b6b3c4e53,0xfa1f3c8844330e56,0x5b5b3c3c333c0ed4,0xb101001551e61e3c,0x6c92df3cf92df0b7,0xdbdb016f2216f33,0xf00782df20026466,0x616f6616f16f213d,0xb0b3316f16f632df,0x66463af0a2df3c60,0x66982dfb92df3c3c,0x3b392b2b13b13b33,0x92df3c792df132df,0x63c0e3b30b3c3c39,0x7b1010016333c0e3,0xbe92df3cf92df83f,0xb3c16b16b776b5b1,0xf432df6ba1f3c996,0xc3c6ba92df3c292d,0xb1b1b3c0e6b0b0b3,0x2237f1b1b6b3c5b5,0x11682df7799ce2df,0x2b7b007b100d3f0,0xf7b882df092df2b0,0x92dfd6f492df532d,0xdf3cf92df97797b8,0xb0b7b7b6cf3c9e1,0x5817b83f0b0b3e7b,0x2df33d5b5a2df011,0x1711a2df2a2df84a,0x207bc0473b73b1e7,0x472272b007673b62,0xa223b711f3b711f4,0xba2e2cbcb22fc2df,0xa0200220e042424,0x20a00e200220b20b,0xba2e2dbdb22fbfb2,0xb0e22b22a24242c,0xba47b227b227b7b2,0xcb22fba0e20b1e27,0xba0e2004242e2db,0x42a227b27b0a0200,0xe2662a2aa0a024a2,0x242fc2dfa22fbfb3,0x22626060200e2624,0xb02cc2b0e261e2a6,0x2df0e23c0df0e202,0xfcb22cd2dfdb22ad,0x2b2622624242bd2d,0x61e2a6b5f2e20cc0,0x40773b46c1e41412,0x24002b66c46220bc,0xf61df6c44bf44277,0x2df50f0e121216c4,0x2011bd1bd140e1ae,0xcc2b2202627240bc,0x7a2df2b2bd226020,0xb2cc2b2271dfbd22,0xa2df227b0df22cc2,0xa2df0b2aa2df7b27,0x2b1e69a2df642428,0xb1e6eb442b0b2b7b,0x40b2626242427b20,0x222e6171df1e67b4,0x29c0e2cc2b22cc2b,0x22acdb209e2df0e,0x2b20022004242f1f,0x273f0200e202bcc0,0xdf20bba2df27b200,0x9a2df062244222d1,0xb11003e10b3e106,0x2b20b29272400b20,0xb07020b008a2df,0x2b70b791e09000b0,0xdfd1f1412b009700,0x180f0e17170e1c13,0xfbc0704427243b3b,0x2b607611371df80,0x17172e172b80f770,0xbc0704427243b13b,0xb0672b3b71111f3b,0xfb0201e27002b63,0x262602020042421e,0x172e162e022e020,0x3b73e02004040101,0x8e11e03b0061100,0xf027242e01103e10,0xe2df2e110fe09a2d,0xb11c13df2e10b11a,0x927242bc27b7b117,0x7b0b2aa2df2b27b2,0xbc7b9bc7b777b7b2,0xb792b0b0b2b97b7b,0x412b90b970b72b77,0x44026f01010172e1,0xe01b0011006b70e0,0x23df2e1be2df2e10,0x27247b110b110119,0xa2df2b2007b27b29,0x7b7b77b7927b00b,0x7b007b97002b7b70,0xe041171e02b0097b,0xe074010010013315,0xb0fb02c222c00554,0xb03df44782df1e0f,0x64e02c02c66063e0,0xe0811844514562e0,0xdfa010010051155,0x9a0df62c2c6ae09a,0x323304b4b03b22,0xdf3b3b00aa002002,0x33aa00732df3b9a0,0x2df0a08c01158100,0x22722df0ca2df8ea,0x113b0031131e03b,0x2df832df3b1e010e,0x1e03b2e00e32e0da,0x111b1e06b22822df,0xdf6ba2e01001001b,0x5e0772e0ca2df932,0x7b2df2fa2df0293f,0xf2625252db2cb1e2,0x2a32df2252e25f1d,0x2c2a22b221c1c452,0xbdb2db0e22d2e200,0x2d250e2aa452cb2c,0x2df442b40e252262,0x45f2df64404db02e,0x2b442b6d42b20026,0xdf446d6d46d44334,0x2b66707db04740b2,0x227441001673b622,0xb7337711f3b711f7,0x1f1b2df900310013,0x3b3b03b7b06c3b71,0x90093d003b63b3b6,0x11f3d01f3beb3b3b,0x3773d0e3b11f3b3b,0x22471b2df9007013,0x1170e07197f23df7,0x2272b007490df007,0xdf77882df70e477,0xdf490df71b2df749,0x4b5055fb71d7490,0x39d2300532500650,0x9b9b1c4e51c51001,0x51df2b2df1c4b2df,0xb2df59500305c4ff,0x603200dbdb02b2b3,0xb0f03410016b0f3d,0xb2b3d3db0fb0f300,0xb0f5b2df2bcd0df2,0xb0df3db0f1b0df2b,0xd3d443d1df6b2df1,0x2110bc20b0f93f3,0xf21b05200cbcb220,0x21145bc21e126f1d,0x5411b32df225222b,0x55423325513132e1,0x49b9b45155154224,0x9d29d26222d3b52e,0xdf29120080601292,0x223200db20119b2,0x51e12acf26266220,0x32df0e27b2df2b22,0xdb203e19b9b4511e,0x321e12bcf2603200,0x11f32df224200203,0x41b0df228b2df2b2,0x1ba0df1b0df1b0df,0x3f119b2df11ab2df,0x200dbdb220c02119,0xe12ccf2924b2025,0x229b25222b214b12,0x15450e120e1042df,0xdbcb220021e19b9b,0x20e12dcf21b07200,0x224222b22005b101,0x2690df120e1142df,0xf1411ab2df1ba0df,0x690dfa11df14690d,0x500750551c1690df,0xc510013753132106,0xb70e5cb2df7d0e51,0x750511552e79b9,0x5100130031321065,0x4b2a581e76b81e,0xb2cbfb2df2a20022,0x22242df2e2002c,0xb2005220b2db2df2,0xc51df11906b090e6,0x126f1df2922db2df,0x90cb02b982f6b54f,0xcb0207e170705511,0x190cb0cb0cb05070,0xcb2eb2dfcb25253e,0x500751e120b292cb,0x27e19cbcb91e1757,0x2001e2dbcb22fba2,0xc2dfa0e20b2bc2df,0x22a22442df21e09,0x9c2b22a2aa2a4a04,0xe29c0e2fd2df2b22,0xf022acdb203e2df0,0x22626f2df200f1,0xc2df0400e25e02b4,0xff2df2e84c0df820,0x9b8004c0df3b5588,0x3b1c2dfaa6b2c2df,0xdf23e0fb0201e200,0xf2e03df020262313,0xb12e024e0202542d,0x117b0114e2df1e,0xc2df0101619101,0x5e2df100110e094e,0xdf01011b100e1a01,0x110e092e09a09d0,0xdf63e0fb04042240,0x2df0e4041e064413,0x982df46e030464,0x442b429c2b442e04,0x4db02e2df4429c2,0x42bdb0020021e60e,0x2276600445e042b4,0x1171e01977b7004,0x1e073e070407071e,0x901e2df9eb95e07,0x3b091e061963e07b,0x992e03c2df571df,0x5b225b0e072e090,0x3e13e5b71e05b5b,0x29272405c2dfa21d,0xa0a5b05b701e126b,0x247e175b75b3e190,0x1e18102df785e072,0x1e12742df280a5e0,0xbc3f7e11e03e17e0,0x5516c2df8503beb9,0x5066004b4b06116,0xb88b8b1001182150,0x30233beb6b7c2df6,0x623232db2cb1e232,0xf23221d2e2112df2,0x1d1d3721df22a42d,0xad2df2bd02bd30e2,0xa2624242db2cb1e2,0xe20f0dfbd22bd3e2,0x3e22c22b20203230,0x5202cb0224b4b200,0xea4a223d0e2623d2,0xaa1e03542a51e20,0x45041e041ea5445,0x522df4ec2df541e5,0xa00a00504050045,0x2df58c2df450a0a0,0x4553b400440054a8,0xcb2df55ab5254456,0x41c1c50405580f52,0xe25420023043224,0xdf22d013df6afb2a,0x62282fdb2dfac2,0xe52c2532c52c3,0x504b0552d0e52323,0x2002652d500aa1e0,0x5005a562c51e052d,0x504b0552d0e5252,0xd2002322d300aa1e,0x20202c22c2230052,0xa222d2201e22c22c,0x20ea2cb204b24b03,0x2622d2232030e2fb,0x80f4002c646002a2,0x442522df44ab424,0xe03230e5444b040e,0x262c22c222b20021,0xc3b4a1f1e23b1e26,0x201e2cb204b24b01,0xe23b2032250e2625,0xdf2c62c6b0f3b330,0xdf3b49f3b3b3d313,0x3b3a1f249f23b452,0xe1fbc2df4b04b01d,0x2002e2a1f0e300e3,0xf22d26262c22c223,0x382f3e22d0e2613d,0xf2cb204b24b01d1d,0x203230e2cc2df2a0,0x3b0e22d202d1e232,0x13df2c62c62d2d3b,0x9d29d22d9d2d22d8,0x1c1c82f82f9d9d2,0xe5ebfdc2df4b04b,0xb2002e282f82f303,0x4e2db2dbfb2fb222,0xba250e2752df221c,0x2545227b2ac2df2c,0xbfb2a200221c1c0e,0xf2e2e3f0a022db2c,0xdc2df2002a22852d,0x20045c2dfa0e20b2,0xcb40b47ba20ea24a,0xb4424247b2e4fb44,0x7b47b47b3e40b447,0x7b2a040cc2df247b,0x2c02c2232c0b4400,0x6606621e62c442e,0xe626242422c22c2,0xe6fb44a22c222c22,0x21e624afafba26a1,0xe2c0322332662244,0x202c02c21e2c1e31,0xc2c22c232322c22c,0xaa1e3a32e2b52df2,0x6d1dfafba2fbaafb,0xe00e2aa223321e32,0x22422db020e03e22,0x9b74b07020021e04,0x110cb7002200e19b,0x747d0e41e179b71b,0x1010010119b71e1,0x200a0e011b0e1a,0x122f904b09bc1109,0xf9e5f19fe5f19f0e,0xcb09e5f11202019,0x205e179b7977119,0xcb0cb070cb0cb0cb,0x2f1fcb2e1cb1190,0xcb1e120b2927240e,0x1cb2e19cbcb9cb77,0x9530e1a3e170b791,0x2550560054b00220,0xdf9b9b1e51001657,0xe51df0d2df9b2d2,0x2044951d2df90021,0xbeb62b2b0dbdb062,0x42b42bebeb20026e,0xf0dfeb7d0eeb7deb,0xbeb2b2bebeb7d7d4,0x62b2b0dbdb00220e,0xbeb004210016ebeb,0xeb7d7d3bf2eeb9c2,0x7debeb2b440e2beb,0x72201753d2df05eb,0x2f7202df79110a70,0xe15d2df7d1417003,0xe41c1911df0e170,0x2f32f732fb82df77,0xf700517577535773,0x5656675b74754d2d,0x1e79b9b70e433776,0x6600db7072201155,0x70e41e16ecf76117,0xdf187f1f0df1f0df,0xdf717d1172b115d2,0x22013d2df11c82,0xe16402df76110db7,0x3bf3bf44747002b1,0x82df7116d2df187f,0x7d114d2df72b11d,0x9110db7074b70722,0x2f70e41e17502df7,0x82df71e132f32f73,0x1b110cb70022011e,0x70032f2e1717fcf7,0x116d2df17d4170e4,0xf1732f1171f82df7,0x2219b132f32f911d,0x5200226620024b01,0x9b451e21001629d2,0x22022452254229b,0x5711331066004b70,0xdf0b0df70e410011,0xe77d2df75c0df0b0,0xb0300377d0df77d1,0x1001646c6400204d,0x6c446d6c46d442b4,0x4030032b446c442b,0x50020660e0444b4b,0x9439f3e410015116,0xe691e4e01df4439f,0x6eb442bcb2bdbcb0,0x2db2cb202b02b21e,0xcb2a2a0e26262424,0x2dfdb26cb1e6db44,0x4421e627d1dfcbdd,0x2056005405526622,0x49b9b55100160052,0x58d2df44e5a3e52e,0x1e4ebb0f0549b9b5,0xbdb05b2dfcd0df2b,0x262b7f2df6eb2b02,0xd2e2b442b6c2b200,0x2b2bed2df2b2b1e6,0x6c6eb2b02bdb0b0f,0xd6d6c2b44100162b,0xe2b6c442b2b6d6c6,0x11e50560054b0550,0x9b99b2e51001650e,0x1e54543010352e9,0x52e79b9b75533550,0x5460854545450544,0x505443540458453,0x452245454540e510,0x5b45255255154145,0x62b0db407752e45b,0x244100166c462246,0x44fa0df6c44bf277,0x62b4db4cb776c433,0x233144166c462246,0x33443bf6c44bf277,0x52245654540e56c4,0xb452552551541654,0x402002b5433449b9,0x652205400e3b0f4,0xe52332100165454,0x1643353449b9b3,0x3b45af0e2df40091,0x6c46ebeb07b7b03b,0x6c006c6646cb13df,0xc01feb3b3beb9009,0x1e6c39f6c39f39f6,0x6644346640b1e344,0x6c443e4f1d1d4422,0xdf400910443346c3,0xdf2e41b0b4770e2,0x47f4dc1e4220e46a,0x5b446a0df446a0df,0x40114437f492277,0x7724002b40012f10,0xf412f44092df2e42,0x412f412f12f40e2d,0x1e2df494005620fb,0x66c4620030db4033,0x341d400402b41001,0x442e2df2b4776c43,0x51df6c441d1d339f,0x9022603346c337,0x114e2df5e2df2912,0x312df2620030db20,0x20fd2df2b21e12,0xb211d52df23221d2,0x1d1d339f223e2df2,0x2113114e2df30e1,0xf21b20040dbcb220,0x90df10120e12412d,0x52df270e22b2200f,0x40e12f90df120e1e,0x90df15e2df4f90df,0xb4031135b1f90dff,0x160052115066004,0x4d61df8d0df1e410,0x448d0df1e4951df4,0x542002b322b222b,0x7b2df22bd0df0e20,0xdf2cb7e2df2db1e2,0x2df250e2aa452eb2,0xbcb0e60e2522626e,0x2b21e65445cb2bd,0x2625252db2cb202b,0xb26cb1e654452e26,0x6529d1dfcb8e2dfd,0x4b40772662254265,0x12006233506600,0x1e41c1c041df0e41,0xcb220020bc201155,0x21e12001b27240cb,0xcdcd11cd0e22b2bc,0x266220020db205e1,0xdf2b21e120262724,0xf0dfbd11bd0e2ad2,0x623240db203e10,0x20020cc2b22e1212,0x29e2df2b21121bd2,0xe2df150fee0dfbd2,0xb2011bd11bd40e1b,0x7240dbdb220c0224,0x7f14b120e12021b2,0x120e190f0e22b225,0x150f1157f90f457f,0x200211cd0e1ae2df,0x12001b27240dbcb2,0xe22b22001b10120e,0x50f257f120e190f0,0xd1457f1411be2df1,0xb06c3bcd157f90fc,0x1001233663260dbd,0xf3de0f1e3b2b002b,0x1fce2df11f3b3b11,0xdc6b3b3b3d0e3b1,0x76b1b1b721b0cbcb,0xdc5d0df006b10012,0xfce2dfdcdc1e6bdc,0xdf6b6b5d0df3f0d,0x204b20116b6b5d,0xe129d26232506622,0x1c4f225222b2bc21,0x4b09d91e19b9b451,0x20e1965335066009,0x1df29929d9d10012,0x1df0e91c9c01dfc0,0xe30db4033559985,0xd4002b100126c462,0xd1d34bf446c43341,0xcb40773346c33441,0x401142dc41b27740,0x4770e400e90df100,0xdf2e4e90df4447f,0xf55b4e90df47f4e9,0xe2df013b3d6bdf2d,0x1c1c5722553e151e,0x5952e90057071100,0x59115e054b55220e,0x91a2df9913dd13df,0x4b70022445e70e0,0xd9d7e19d10011550,0xc9b01dfb01df1e29,0xe100e5002b994b1,0x13d101a0117ba110,0xa01f9161913d2df,0x1a92b92b99a00220,0x13b100117b01100e,0x1f010161914d2df,0x100110e091e021e0,0x11d13df117ba1010,0x8c8c22a91fa8c919,0x40e18c92b994b8c9,0x6f11223df7173e1,0xf711a070202470e4,0x72a2df79706f192d,0x42f106f06f70006f,0xdf11823dfd0f117f,0x42fb1f19191e1223,0xed0df202942f942f,0xf7202df797790a09,0x1f009b1f911b1fb1,0x2df77171713e747b,0x272470e47a0df77d,0xa0df1e797a0707d7,0x17000e7a0df7dc77,0xe01011423df70e10,0x292df71e02004040,0xe0ca2df009001100,0x11b116b11a01011,0x93e020090a0e01,0x1fb11a111e011007,0xe1823df115d2df2e,0x724251fa2ac2bac2,0x772b2a2fb251f292,0xdf79a2ba2b92ba9a,0xac9ac7a7acac7392,0xd2df2e1011acac9a,0xb11ac2e1033df116,0x200fb251f292724f,0x92df79251f00ac2b,0x7002bac700acac74,0xe02b009acac00ac9,0x1e0100117511331b,0x74e0fe2df3e0a04]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:=[[w332,w0,w3,w4,w1,w2,w5],[w58,w0,w3,w4,w2,w30,w5],[w58,w0,w3,w1,w2,w5,w8],[w58,w0,w4,w1,w2,w5,w7],[w18,w0,w3,w13,w1,w2,w5],[w18,w0,w3,w137,w1,w2,w5],[w18,w0,w3,w1,w392,w2,w5],[w18,w0,w3,w1,w2,w142,w5],[w18,w0,w3,w1,w2,w30,w5],[w18,w0,w3,w1,w2,w5,w36],[w18,w0,w3,w1,w2,w5,w19],[w18,w0,w3,w1,w2,w19],[w18,w0,w1,w2,w5,w7],[w18,w0,w1,w2,w5,w7,w8],[w100,w0,w3,w1,w2,w5,w8],[w100,w0,w4,w1,w2,w5,w7],[w66,w0,w3,w4,w1,w393,w2,w5],[w66,w0,w3,w1,w2,w5,w8],[w66,w0,w3,w1,w2,w8,w19],[w66,w0,w4,w1,w2,w5,w7],[w231,w0,w3,w4,w1,w2,w5],[w0,w85,w4,w68,w1,w2,w5],[w0,w85,w76,w1,w2,w5],[w0,w3,w4,w373,w1,w2,w5],[w0,w3,w4,w20,w13,w2,w5],[w0,w3,w4,w20,w1,w2,w5,w129],[w0,w3,w4,w191,w1,w2,w5],[w0,w3,w4,w375,w1,w2,w5],[w0,w3,w4,w13,w249,w1,w2],[w0,w3,w4,w13,w1,w161,w2,w5],[w0,w3,w4,w13,w1,w2,w95],[w0,w3,w4,w160,w1,w2,w5],[w0,w3,w4,w60,w1,w2,w81,w5],[w0,w3,w4,w42,w1,w2,w5],[w0,w3,w4,w42,w2,w5],[w0,w3,w4,w1,w161,w2,w5],[w0,w3,w4,w1,w388,w2,w5],[w0,w3,w4,w1,w78,w2,w33,w5],[w0,w3,w4,w1,w2,w400,w5],[w0,w3,w4,w1,w2,w402,w5],[w0,w3,w4,w1,w2,w406,w5],[w0,w3,w4,w1,w2,w196,w5],[w0,w3,w4,w1,w2,w264,w5],[w0,w3,w4,w1,w2,w127,w5],[w0,w3,w4,w1,w2,w411,w5],[w0,w3,w4,w1,w2,w33,w423,w5],[w0,w3,w4,w1,w2,w33,w5,w36],[w0,w3,w4,w1,w2,w141,w5],[w0,w3,w4,w1,w2,w413,w5],[w0,w3,w4,w1,w2,w267,w5],[w0,w3,w4,w1,w2,w81,w5],[w0,w3,w4,w1,w2,w422,w5],[w0,w3,w4,w1,w127,w5],[w0,w3,w4,w1,w49,w5,w19],[w0,w3,w4,w1,w33,w30,w5],[w0,w3,w4,w2,w27,w5,w36],[w0,w3,w4,w2,w30,w5,w95],[w0,w3,w76,w68,w1,w2,w5],[w0,w3,w76,w1,w162,w2,w5],[w0,w3,w43,w1,w78,w2,w5],[w0,w3,w43,w1,w2,w33,w5],[w0,w3,w68,w1,w2,w5,w8],[w0,w3,w20,w1,w2,w5,w8],[w0,w3,w13,w1,w86,w2,w5],[w0,w3,w13,w1,w2,w5,w24],[w0,w3,w13,w1,w2,w8,w19],[w0,w3,w125,w1,w2,w5,w24],[w0,w3,w60,w1,w260,w2,w5],[w0,w3,w60,w1,w2,w5,w8],[w0,w3,w51,w1,w2,w5,w8],[w0,w3,w51,w1,w2,w8,w19],[w0,w3,w1,w86,w2,w5],[w0,w3,w1,w387,w2,w5,w8],[w0,w3,w1,w63,w2,w27,w5],[w0,w3,w1,w2,w52,w5,w8],[w0,w3,w1,w2,w80,w5,w8],[w0,w3,w1,w2,w114,w5,w8],[w0,w3,w1,w2,w45,w5,w8],[w0,w3,w1,w2,w49,w5,w8],[w0,w3,w1,w2,w33,w5,w8],[w0,w3,w1,w2,w27,w5,w8],[w0,w3,w1,w2,w30,w5,w24],[w0,w72,w4,w68,w1,w2,w5],[w0,w72,w4,w1,w162,w2,w5],[w0,w72,w76,w1,w2,w5],[w0,w59,w4,w1,w78,w2,w5],[w0,w59,w4,w1,w2,w33,w5],[w0,w59,w43,w1,w2,w5],[w0,w4,w68,w1,w2,w5,w7],[w0,w4,w20,w1,w2,w5,w7],[w0,w4,w60,w1,w2,w5,w7],[w0,w4,w126,w1,w2,w5],[w0,w4,w51,w1,w2,w5,w7],[w0,w4,w1,w62,w2,w27,w5],[w0,w4,w1,w2,w52,w5,w7],[w0,w4,w1,w2,w80,w5,w7],[w0,w4,w1,w2,w114,w5,w7],[w0,w4,w1,w2,w45,w5,w7],[w0,w4,w1,w2,w49,w5,w7],[w0,w4,w1,w2,w33,w5,w7],[w0,w4,w1,w2,w128,w7],[w0,w4,w1,w2,w27,w5,w7],[w0,w76,w1,w2,w5,w7],[w0,w189,w1,w2,w5,w7],[w0,w43,w1,w2,w5,w7],[w0,w13,w1,w2,w7,w8],[w0,w137,w1,w2,w5,w7,w8],[w0,w1,w62,w63,w2,w5],[w0,w1,w63,w2,w5,w7],[w0,w1,w2,w30,w5,w7,w8],[w0,w1,w2,w5,w24,w7],[w0,w1,w2,w7,w8,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 444) (nx := stop_x_6) (decHints stop_P 4111 [0x1001188151157e0,0xe65b74780056e0a0,0xe4fe0df433776550,0x71c1c1e78c2df7d0,0x13df613213e0551e,0x400773e01001675,0x592df7000f2df5e,0xb7523df717215e07,0xe7a043e010e01171,0x92df7000f2df5e00,0x2b322b24e0700706,0x9c0e202b022b4232,0x58f020228b2df22,0x6d1e02f1f20ac2db,0x8f2df200229f2df2,0x22f2df20042262,0x2b332b234332b2b,0x2df2bcd0df2b22b0,0x2b1e02b0db0e025b,0xf660020021e6002b,0x34eb0e42b7deb4b0,0x4f1f40442026443,0xb2e42f0dfebac4db,0x66a2dfeb44660e4e,0x4eb20d0df0409c24,0xeb609feb0e62b2e6,0x71df68bfeb2026,0x2dffbfaf2dfdb0db,0x62002662b64eb41f,0x20e433eb442beb46,0x402f0df640b4424,0x6646440e646644db,0x400eb002b1e02002,0xe04792df45e0200,0xf1e0da2df0064002,0x1feb002beb2e001,0xdf2e020001feb2e0,0x2df2e0bd1df00bf2,0x3f2df0c2df002f,0xb4e029a2df060064,0xb2dfebed2df07b7,0xb0eb00c90df1e6eb,0xe6eb01feb01f07b7,0x607b07b0eb0001f1,0xf004f2df1e61e060,0x2b0e09a2df663c2d,0x27b2baf2df2b7d44,0x46d002b20fb0e0ac,0xe0ac2251f27b242,0x47b200fb2f6f051f,0xdf009f2df24892df,0xf02ac400acac2be1,0xac7bba2df20bf2d,0x72b00acf1f0ac7b0,0x1e0112b92b7b97d7,0xe02b26e02b021e01,0xb002b002b04002b0,0xf4621137e0fb1e02,0x331e010016722d,0xe04003992df34e04,0x144822df41b21145,0x3e0477043e010e01,0x391e041e04a92df4,0xdf3394e093a2df95,0x1e0191e0121160d2,0xf2df4e001f90e099,0xdf93b97e0900900c,0x1f99091e061961d2,0x6e090e091e093e00,0x1192111b2d2df779,0xf3e00e90a3e010e0,0x25ce090090e0cf2d,0xa051e01001275653,0x720e45e0141df0e5,0x110e9b79b070412,0x71e17005b1e1cb07,0xd2dfcb0cb201e19b,0x20b2927242cbcb2b,0xcb070cb0cb01e1,0xcb77cb3e1900cb,0xe57e170b793e19cb,0x449b9b5040552520,0x1001300322445060,0xb550055bb2df4e54,0xdf0e5a9be13df9b9,0x550e05261dfc03,0x5f13df855f31df5,0x5070552520e58551,0x5731e15060119b9b,0xe52520e511571e13,0x60999b99b5504b01,0x1350e153559950,0x72df211212255951,0x101220e1a1e011b,0x311dfeb5d023df02,0x51e05030e50039cf,0x51515501154051e0,0xf001001154103fe0,0x5622ed3e0df113d,0x306fe01e52525504,0x21f521f51001329d,0x521f521f1e50a9e0,0x5e021f521f514fe0,0x8b2216168b8b5d8b,0x23df1c8b4b04b08b,0x1dfebeb8b60605d1,0x11ab2155303031,0x504b080e50502e51,0x82030995060996b8,0x97223df100131135,0xe40135394a2df913,0x1e03230e5be02721,0x4521211e21c21001,0x2020224b0201c1c,0x100129d322522626,0xb0709b9b272470e4,0x5313155776060774,0xb06063b0e8b10015,0x23df4b04b06b8bb8,0x883beb60603b86b3,0x120808203df1515,0x49f1080849f49f10,0xe61df9d01dfd01df,0xe01df606011904b0,0x299d9d5e105050e1,0x1dfc01df29d2929d,0x911904b099bbc9c0,0x7511606092bf01df,0x21211e27e1353575,0x20224b0206b886b,0x10e2832252262602,0xd0df154a2df39100,0x9ea2df97423dfa,0x5ec2dfe5f0e51c55,0x501c1c31f520205,0x3df60501c523df4b,0x1573520e5961df51,0x442020483b0e4100,0x446060444b0406b8,0x21f2e21001483235,0x204b0eded4ed2121,0x3f422623df2ab0df,0xf293f0e202062609,0x209d01e203230421,0x29221e9d1001221f,0xb04b09b9beded29d,0x2f82fcd1df723df4,0xdfa13df6060eded8,0x21f021f521f53e0,0x100122eded21f303,0x6b9d109d09229d3b,0x602b811904b06b88,0x29b5e13030551160,0x52529d9d29d2b2bc,0xb9bbc2b1e129d292,0x95c11df77c11df52,0xf957753e1909bbc0,0xe175753e192bf01d,0x9b9b4400477f3e45,0x14145544b13df46c,0x74747d0e48815114,0x1e731f5b5b722f0e,0x1712e7595777d77d,0x6b82282f3b171751,0x1e13b8112b886b11,0xded331e481881188,0x43c660e4ed45b44e,0xfdb070412726e466,0x72b676011821df80,0xe180f71e160761e1,0x1f3bdb0702720e41,0xb71e16062b72b111,0x2470e41e16a06113,0x112f0df3ddb07020,0xe1b0f116062b72b,0x71e163d7617113d7,0x1f90e10f01f13d11,0xb0e5f90e1eb20290,0xb911823df1d0f90d,0xf7977110f1160692,0x1e190e1ce1df17ec,0x700e4127240e1619,0x3df1d1f3bf80fdb0,0x2b2e17130031e192,0xf72b117180f7700,0xdb01eeb26263b118,0xcfa23df3bfebdb0,0x2b100132eb36ceb,0xc2dfc03dfebeb2b0,0xdf202e23b3b3eeb1,0x2df2afb2fb0e2d72,0xf26a250e2aa452fb,0x2000e25222d2013d,0xfb20e0202e72df2e,0xf020262813df2be0,0xfeb10e0221e04c2d,0x1010902f2df19b2d,0x16191013e010107b,0xc22c00110031e010,0x2c02cf72df0e2c22,0x6782df913df6ae0,0xe0b92dfd03df041e,0x21e0209b05e20042,0x200262113df22e02,0x8e01e21211e04504,0x62a13df21e0b23df,0x4fd0df3022e01001,0xdf22b2df290022e0,0x3f2df096c0df6c0,0x131131e0c23df8e,0xe090e0991e0191e,0xdf93b2dfeb91e09,0xe0904f2df6c0df6c,0x92e099091e06196a,0x252522c22c0e0900,0xf2c2c22c202c232c,0x44522c222c22182d,0xba2fbaafbaa1e2c5,0x454545452ed1dfaf,0x202c02c21e2c2542,0xb0f2b0b0f02b2aa2,0xb2b1d1d2b0db036d,0x162bb0f63320302,0xd6e2df332b3d3310,0x82fe9f12acf29222,0xd2d1190db09b982f,0x32b90e13b3030e52,0x2202121227e1606,0xe02322400d23df6e,0x4e0cc021120e0124,0xe23df6e04072724,0xe0173e0703131770,0xc23be0f3b3e01170,0x1d3b311f3de0f26,0xe311ff23dfdb0db,0x2b10013d0e3b1e32,0xdf29f62df9332b00,0xd933c3d6f2df2312,0x110300e31190db01,0x12b90e190e13c313,0x344312b0090e1019,0xc61df6c44bf44232,0x6c46c3232e4db040,0x2b100144b13df4,0xe1eb202001f93b44,0xdb031f90e10f01f0,0x97711033df1d0f90,0xe1de1df13402df3,0x90e101912b90e19,0x12bcf292210f12b0,0xd9eded2d8f2dfabf,0x1133df1a0f90db0e,0xe13b3030c92df91,0x912b90e190e12d2d,0x66443b130030e101,0x40ed640b33442424,0x3df440e646644db0,0x40613df24464d0,0x720e466400713df2,0x6f7790df4b770412,0x17ddb07011790df2,0x1e17071b1e1c13df,0x12720e46b0e126f7,0xf6b4b071b7ff0df4,0xb71e1db07011ff0d,0xb2db1e176b01b116,0x42dbdb2cd2df2b2d,0xb191f1e127b29272,0xbdb77dbdb2bdbdb2,0xdb772b3e191edb9d,0xe177b793e192bdb9,0x6f706f202470e45,0xb0701106f06f4b07,0x9170e1d92df71e1d,0x3df1171e175a2df7,0x9d0f42fd0f42f1d1,0x9b1fb1f11202942f,0x9ed0df11904b9b1f,0x502df79771190db0,0xb2ac2b2db2db5e17,0x1e127b2927242dbd,0xdb77dbdb2bdbdb2b,0xb772b3e191edb9db,0x7911db2e192bdb9d,0xe17b0e191f1e177b,0x7dcb070412720e40,0x717001b1e1923df1,0x117126f77001b2e1,0x90df26f6b17790df,0x1b1a0df1a0df9b17,0xb0cb01e1a0df21b2,0xdcc8f551dfa23dfc,0xf0e0f13df1724b1b,0xdfc3f00c3f116c2d,0x2dfe13df6b0df6b0,0x121209b9b1ec3f2c,0x23df5e0db20e01e2,0xe011b2723df21e0b,0x21e045e0df1e0121,0x9c2dfa294f3e0200,0x2df2927242bc29b0,0x9b0a0107f1e1227,0xf9b3e190a0a9b0a7,0x93e199bbc90e07f8,0x4b2df29a07e179b7,0xf6e09d11dfd11df2,0x1e017111b1e0c23d,0xe090090e0991e019,0xf2922ac2df701df2,0x2b9a0fa0f64f12cc,0xe5a4f1bf1190db0,0x904b99b90e16b707,0x24e0221210e207e1,0x722400d23df00db,0xe011e0122e021e02,0xe23df4e07272444,0x2e071e0707171770,0xc6bdcdc3e011e017,0xb0cb0dcdc2dc26bd,0x1b21b7794ff23dfc,0xd0df6b776b3d0df7,0x5b3d0df006b10013,0x872df9bc2df94f5b,0x1f6b68f12412df29,0x1b771190cb09a1fa,0x1e16b6d0df1101b0,0xd0df0091e16d0df9,0xb040442722e45b16,0x4dc4d90df7272e4c,0x40114d90df47f0e,0x42f6b4400d90df10,0x2042f9d0f42fd0f,0xb09e5f17f142f112,0x7711033df1d0f90c,0xfb1f1423df7fcf79,0x191e1b1f9191e1b1,0x94f2b22f1b1f0091,0x2927242cc2dfa0f2,0xf1002df1e129d0df,0xf91d772b2bc23b0d,0x6d2bbc2b3e192ba0,0x3b0df30f3e176b79,0x3b0df91e130f7bc7,0xf5b113b0dfa0f9bc,0xdcf2922dc2df701d,0xb02b9a0fa0f78f12,0xf911133df1a0f90c,0x1bf0e16b7070e92d,0x91e11bf9191e11bf,0xd2df2b6b15b00911,0x27b2927242dbcb2d,0xcb772b200db1a1e1,0x79cb002b3e192b00,0x1db700dbdb1e177b,0xbcb11dbdb00db91e,0x2927242dbcb294f2,0x700200db1a1e127b,0xb002b3e192bcb9cb,0xdbdb1a1e176b79c,0xb00db90e1a11db70,0x40e02ac2b5b11dbd,0xdb1a1e127b29272,0xe192bcb9cb772b20,0x77b79cb002b11db2,0x11db700dbdb1a1e1,0xb11dbdb00db90e1a,0x2927241ab2df1e1c,0xdf2b200f5f2a72df,0xdf110112e3f009f2,0x7994f11f5f2e1133,0xf700f5ff5f7f92df,0xa0f00f5f97002bf5,0xdf22b1e02b009f5f,0xb7b90e02b02b26b2,0xb071e011e0112b92,0xb25253e02b076e02,0xbdb27e2df2b2db29,0xb5191f1e127b292d,0xe175757575db757d,0x9bdb9b92b9bdb2b1,0x47e192bdb93e199b,0x2dbcb28e2df2b272,0xb200db1a1e127b29,0xdbdb1e177b790072,0x2b3e192bcb9db700,0xdbdb00db91e1cb00,0x970e47272474cb11,0xb77b0b777b7cf5e7,0x7b100701177b7b77,0x247b70b77002b700,0x2482dffbfb2fb24,0x2df47b7e00c2e0fb,0x59f0e2df14fe040a,0xe097b7b959f1b2df,0xe0cf2df2e0bf2df2,0xc23df8e097b7b91,0xde00e1de]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 624 = stop_d_7.length := by decide +kernel
def stop_d_8:=[[w39,w6,w0,w3,w4,w1,w2,w5],[w39,w0,w3,w4,w1,w2,w5],[w104,w9,w0,w3,w4,w1,w2,w5],[w104,w0,w3,w4,w1,w2,w5],[w38,w10,w0,w3,w1,w2,w5],[w38,w0,w3,w1,w2,w5],[w130,w17,w0,w3,w4,w1,w2,w5],[w130,w0,w3,w4,w1,w2,w5],[w10,w12,w0,w4,w1,w2,w5],[w10,w16,w0,w3,w4,w1,w2],[w10,w6,w3,w4,w1,w2,w5],[w10,w9,w0,w3,w4,w1,w2,w5],[w10,w21,w0,w3,w4,w1,w2],[w10,w21,w0,w3,w4,w1,w2,w5],[w10,w35,w0,w3,w4,w1,w2,w5],[w10,w15,w3,w4,w1,w2,w5],[w10,w0,w3,w4,w13,w1,w2],[w10,w0,w3,w4,w13,w1,w2,w5],[w10,w0,w3,w4,w60,w1,w2,w5],[w10,w0,w3,w4,w1,w138,w2,w5],[w10,w0,w3,w4,w1,w2,w52,w5],[w10,w0,w3,w4,w1,w2,w30,w5],[w10,w0,w3,w4,w1,w2,w19],[w10,w0,w3,w1,w2,w5,w8],[w10,w0,w4,w1,w2,w5,w7],[w10,w0,w4,w1,w2,w7],[w12,w16,w0,w4,w1,w2,w5],[w12,w6,w0,w4,w1,w2,w5],[w12,w9,w0,w4,w1,w2,w5],[w12,w21,w0,w4,w1,w2,w5],[w12,w26,w0,w4,w1,w2,w5],[w12,w35,w0,w4,w1,w2,w5],[w12,w11,w0,w1,w2,w5],[w12,w17,w0,w4,w1,w2,w5],[w12,w15,w0,w4,w1,w2,w5],[w12,w0,w4,w13,w1,w2,w5],[w12,w0,w4,w1,w2,w30,w5],[w12,w0,w4,w1,w2,w5,w36],[w12,w0,w4,w1,w2,w5,w19],[w12,w0,w1,w2,w5,w8],[w16,w6,w0,w3,w4,w1,w2,w5],[w16,w9,w0,w3,w4,w1,w2,w5],[w16,w9,w0,w3,w4,w2,w5],[w16,w21,w0,w3,w4,w1,w2,w5],[w16,w35,w0,w3,w4,w2,w5],[w16,w11,w0,w3,w1,w2,w5],[w16,w17,w0,w3,w4,w1,w2,w5],[w16,w15,w0,w3,w4,w1,w2],[w16,w15,w0,w3,w4,w1,w2,w5],[w16,w58,w0,w3,w4,w1,w2,w5],[w16,w0,w3,w4,w13,w1,w2,w5],[w16,w0,w3,w4,w13,w2,w5],[w16,w0,w3,w4,w1,w2,w80,w5],[w16,w0,w3,w4,w2,w30,w5],[w16,w0,w3,w1,w2,w5,w8],[w16,w0,w4,w1,w2,w5,w7],[w164,w0,w3,w4,w1,w2,w5],[w50,w6,w0,w3,w4,w1,w2,w5],[w23,w6,w0,w3,w4,w1,w2,w5],[w23,w9,w0,w3,w4,w1,w2,w5],[w23,w17,w0,w3,w4,w1,w2,w5],[w23,w0,w3,w4,w1,w2,w5],[w34,w6,w0,w3,w4,w1,w2,w5],[w34,w0,w3,w4,w1,w2,w5],[w6,w9,w0,w3,w4,w1,w5],[w6,w35,w0,w3,w4,w1,w2,w5],[w6,w11,w3,w1,w2,w5],[w6,w0,w3,w4,w20,w1,w2,w5],[w6,w0,w3,w4,w13,w1,w2,w5],[w6,w0,w3,w4,w1,w37,w2,w5],[w6,w0,w3,w4,w1,w2,w46,w5],[w6,w0,w3,w4,w1,w2,w5,w57],[w6,w0,w3,w4,w1,w2,w5,w36],[w6,w0,w3,w1,w2,w5,w8],[w6,w0,w4,w1,w2,w5,w7],[w105,w9,w0,w3,w4,w1,w2,w5],[w105,w0,w3,w4,w1,w2,w5],[w9,w26,w0,w3,w4,w2,w5],[w9,w11,w0,w3,w1,w2,w5],[w9,w17,w0,w3,w4,w1,w2,w5],[w9,w17,w0,w3,w4,w2,w5],[w9,w15,w0,w3,w4,w1,w2,w5],[w9,w0,w3,w4,w13,w1,w2,w5],[w9,w0,w3,w4,w2,w5,w36],[w9,w0,w3,w1,w2,w5,w8],[w9,w0,w4,w1,w2,w5,w7],[w21,w26,w0,w3,w4,w1,w2,w5],[w21,w11,w0,w3,w1,w2,w5],[w21,w17,w0,w3,w4,w1,w2,w5],[w21,w44,w0,w3,w4,w1,w2,w5],[w21,w15,w0,w3,w4,w1,w2],[w21,w0,w85,w4,w1,w2,w5],[w21,w0,w3,w4,w68,w1,w2,w5],[w21,w0,w3,w4,w1,w162,w2,w5],[w21,w0,w3,w4,w1,w2,w5,w36],[w21,w0,w3,w4,w1,w5,w19],[w21,w0,w3,w76,w1,w2,w5],[w21,w0,w3,w1,w2,w5,w8],[w21,w0,w3,w1,w2,w8],[w21,w0,w72,w4,w1,w2,w5],[w21,w0,w4,w1,w2,w5,w7],[w75,w0,w3,w4,w1,w2,w5],[w26,w0,w3,w4,w1,w2,w5,w19],[w26,w0,w3,w1,w2,w5,w8],[w26,w0,w4,w1,w2,w5,w7],[w31,w0,w3,w4,w13,w1,w2,w5],[w31,w0,w3,w4,w1,w2,w5],[w53,w0,w4,w13,w1,w2,w5],[w35,w11,w0,w3,w1,w2,w5],[w35,w0,w3,w4,w1,w2,w5,w19],[w35,w0,w3,w1,w2,w5,w8],[w35,w0,w4,w1,w2,w5,w7],[w149,w0,w3,w1,w2,w5,w8],[w169,w0,w3,w4,w1,w2,w5,w19],[w11,w0,w3,w246,w1,w2,w5],[w11,w0,w3,w368,w1,w2,w5],[w11,w0,w3,w13,w1,w2,w5],[w11,w0,w3,w1,w251,w2,w5],[w11,w0,w3,w1,w2,w30,w5],[w11,w0,w3,w1,w2,w5,w24],[w11,w0,w3,w1,w2,w5,w36],[w11,w0,w3,w1,w2,w5,w19],[w11,w0,w1,w2,w5,w7],[w106,w15,w0,w4,w1,w2,w5],[w40,w15,w0,w3,w4,w1,w2,w5],[w40,w0,w3,w4,w1,w2,w5],[w108,w17,w0,w3,w4,w1,w2,w5],[w108,w0,w3,w4,w1,w2,w5],[w177,w17,w0,w3,w4,w1,w2,w5],[w177,w0,w3,w4,w1,w2,w5],[w17,w0,w3,w4,w13,w1,w2,w5],[w17,w0,w3,w4,w1,w2,w49,w5],[w17,w0,w3,w4,w1,w2,w5,w95],[w17,w0,w3,w4,w1,w2,w5,w19],[w17,w0,w3,w4,w2,w30,w5],[w17,w0,w3,w1,w2,w5,w8],[w17,w0,w4,w1,w2,w5,w7],[w56,w0,w3,w4,w1,w2,w5],[w44,w0,w3,w4,w1,w2,w5],[w71,w0,w3,w4,w1,w2,w5],[w135,w0,w3,w4,w1,w2,w5],[w15,w0,w3,w4,w13,w1,w2],[w15,w0,w3,w4,w1,w78,w2,w5],[w15,w0,w3,w4,w1,w2,w33,w5],[w15,w0,w3,w4,w1,w2,w30,w5],[w15,w0,w3,w4,w1,w2,w5,w36],[w15,w0,w3,w4,w1,w2,w5,w19],[w15,w0,w3,w4,w1,w2,w19],[w15,w0,w3,w43,w1,w2,w5],[w15,w0,w3,w1,w2,w5,w8],[w15,w0,w59,w4,w1,w2,w5],[w15,w0,w4,w1,w2,w5,w7],[w15,w0,w4,w1,w2,w7],[w58,w0,w3,w4,w1,w2,w5],[w18,w0,w3,w1,w2,w5],[w18,w0,w3,w1,w2,w5,w8],[w100,w0,w3,w4,w1,w2,w5],[w66,w0,w3,w4,w1,w2,w5],[w66,w0,w3,w4,w1,w2,w5,w19],[w0,w3,w4,w68,w1,w2,w5],[w0,w3,w4,w20,w1,w2,w5],[w0,w3,w4,w13,w1,w2,w27,w5],[w0,w3,w4,w13,w1,w2,w5,w19],[w0,w3,w4,w13,w2,w5,w36],[w0,w3,w4,w60,w1,w2,w5],[w0,w3,w4,w51,w1,w2,w5],[w0,w3,w4,w51,w1,w2,w5,w19],[w0,w3,w4,w1,w386,w2,w5],[w0,w3,w4,w1,w2,w52,w5],[w0,w3,w4,w1,w2,w80,w5],[w0,w3,w4,w1,w2,w114,w5],[w0,w3,w4,w1,w2,w261,w5],[w0,w3,w4,w1,w2,w45,w5],[w0,w3,w4,w1,w2,w46,w5],[w0,w3,w4,w1,w2,w49,w5],[w0,w3,w4,w1,w2,w33,w5],[w0,w3,w4,w1,w2,w128,w5],[w0,w3,w4,w1,w2,w27,w5],[w0,w3,w4,w1,w2,w5,w57],[w0,w3,w4,w1,w2,w5,w424],[w0,w3,w4,w1,w2,w5,w269],[w0,w3,w4,w1,w2,w5,w95],[w0,w3,w76,w1,w2,w5],[w0,w3,w189,w1,w2,w5],[w0,w3,w43,w1,w2,w5],[w0,w3,w13,w1,w63,w2,w5],[w0,w3,w13,w1,w2,w5,w8],[w0,w3,w137,w1,w2,w5,w8],[w0,w3,w1,w63,w2,w5],[w0,w3,w1,w2,w30,w5,w8],[w0,w3,w1,w2,w5,w24],[w0,w3,w1,w2,w5,w8,w36],[w0,w3,w1,w2,w5,w8,w19],[w0,w3,w1,w2,w8,w19],[w0,w4,w13,w1,w62,w2,w5],[w0,w4,w13,w1,w2,w5,w7],[w0,w4,w1,w2,w30,w5,w7],[w0,w4,w1,w2,w5,w7,w36],[w0,w4,w1,w2,w5,w7,w19],[w0,w1,w2,w5,w7,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 624) (nx := stop_x_7) (decHints stop_P 15819 [0xb1bdd7c62f1ddb2f,0x9fa2fcc66cc1b4b4,0xa82dfd3f8392df86,0xb8b20f5c97fb82df,0xf0aa008c8c05c5c8,0xf5c7c79f43f05f53,0x7c46f15f8b008bb2,0x5c36f4c7c4c7c92f,0x52ff4f1ebb5c5c7c,0x2f5c331dfa7fbbbb,0xf1e03302fe07c00c,0x8e05c00893df793d,0xc14fe01e5c1e7c0a,0xb59b2e51555e01e5,0xc2df8560f5535635,0xe5058005801e5851,0x9b886e5885005580,0x80e53be3f589b89f,0xa83df0e0ab0e058,0xa8e000f0060f00fe,0xe056f0500f581e50,0xf9c0038e0858514f,0xf8e09c0084fce068,0xe045f0e076f0e0c7,0x9c9c29c24244e060,0x25fce09c2e0266f,0x6e06bf045bf4bd1e,0x606062e09c6699f,0x1e9c0dbdb084f606,0xdb0db09c009c3e6,0x60f3f063f0060060,0x66060635f0004f1e,0x434545043df55155,0x4055458545ec5535,0x554540e5054005,0x2e49b9b44e555f45,0xf0e0ec00fe08d005,0x1e50a8e060e0c93d,0x65f4514fe058d58d,0xc0e00e1de0486f5,0xcf0e05b2e0f3f2e0,0xe01b0e0ff1df0e0c,0xd242400a2e00d06f,0xd10011275f4d4d2c,0xf4cd13e015e04d14,0x10e0110e014f14d7,0x3ae08d3e031e096f,0xaf00ec00fe0ab8e0,0x8d8d58d1e50a8e00,0xf5f7f4504fe0585f,0x8f6bb665c5cbb4e7,0xbbbb7bbb7bbbbb10,0xb6666fbb6bb8f0df,0x5c6bb34fbb7bfbbb,0xbb0eab65c5cbbc6f,0xb4c4c0bbbb92f92f,0xaba6fa9f28fb9f0b,0xc9fbbd9fbb108f0e,0x92fbb92f2ebb1b6f,0xbbbb5cbbbb5cbbbb,0xbb75fbbd6f38fa3f,0xcbbbb4cbb4cbba3f,0x4fbbe2fbb5cbbbb5,0xe5cbb8f0dfe2fbb4,0xbbbb18f24f5c95f1,0x5cbb5cbb5ca5f85f,0x2df520808820505c,0xf5b7b7b5bfcb5f4a,0x53c3665bf6339f0d,0x565c5c65333c386f,0xaa004b4b0fc22fc5,0x50e6f15445c5c0,0xc5cfcfc3cfc3cfc1,0xcfc55b5f95f5cfc5,0x54f48fbaf1c1c3c3,0x73fe2fbdbdbafd7f,0xc55c445c9f0dfe2f,0xa0df25c5ce7f3c53,0xc0df2e00e1ca0dfe,0x60202006699f060c,0xc12ab11ab2116202,0x8bf04b174f4be9f8,0xf10cc0df01f6fa01,0x8c21e078f414e6,0xc24240020fa2020f,0x8c042e020e5c25,0x5ca0a0a0408c008c,0x3e011ca0df1045c4,0x20202020060e0cc,0x118c01120e121e1,0x10141410011a0110,0xe100e15c202001,0x101196f10abf1010,0x110011cc0df109bf,0x33e011ec1010010,0x1020202020035f0e,0x1100118c0112121,0x115c11af1010011a,0xe01101a5f20200ec,0xe1011001107f12,0x10102fe031011001,0xbe03e1ebf3e100be,0x2e15e01e164f1011,0xe101e17b5f79110,0xbf00ac0df2e03e10,0x30320293dff0f206,0xca2ec001c2020202,0xec2525ab12ab210e,0xb1c11e0218fecec2,0x4b1bbf074f2af4,0xfa018c008c005004,0xa050401ac0df00a8,0xe6f1cbff9f10e0a0,0xe033e0114545e8f,0x202020f0f10004f,0x124f212210200102,0xe010108c100e100e,0x101114f10d5f1011,0xf10c5f101001010a,0x115c188f1011ac0d,0xf3e0201001101010,0xe0320076f0e0dc0d,0xe21021e02021e020,0x1e0dbf8e020034f3,0xec125c298f29e0a2,0x2022e02421f11e0,0xc2024e0c7f0e033e,0x2211e2021e02020e,0xf1e08c26e02007bf,0x4001df3e0a27e0b8,0xec12258f25c1e02,0xbc0df3e0202011e,0x2023e02020045f0e,0xe2c6f5c0e2021e06,0x3af6e02002121ab0,0x4e0242241e0a25e0,0x7b45b775c121e012,0x4365f44366463344,0x3033204065c46433,0x2e47d0e47a3df420,0xd5c4cd744724245c,0xd1df48a0df4b040e,0x4e2f44a040bd0e42,0x445c45cf7f5e45c4,0x8e07c001004027f1,0xc00a6e065e069e06,0x1fe0ab3e03e5c1e7,0x105c2e017f01e5c1,0xe0ab3df0e038e00e,0xe033e060e00c3df0,0x9c9c29c24243e062,0x9c019c10011244f,0x3d1df0e01ce068f,0xc5f1473f4bd2e010,0x9bf10e011e010e0,0x63f2e00c0e00e14e,0xe00d3df0e030f2e0,0xade01b0e04d3df0,0x238f0d0d20d24240,0xbe014b10064f10d1,0xe0df0e03d1df1e01,0x5f1448f490f2e01a,0x90f13e007f11e0d,0xd64f0d6e0abf11e,0xb8f0025f00ae0df0,0x1b090f03af0dbf0,0xd00da4b0d081f0e,0x6f0d0d4b0d4b0d4b,0xa00d4b0074f4b4bd,0xd1df90f1e0a0a0a0,0xf0074f74f90f54f2,0x74f0074f90f74f74,0x1df0e04d0efe074f,0x2df0e00e15e06f,0x6b47740a4e01b0e0,0x10e07d1df144af4,0xf9b5af79b11e015e,0x115b1001176d1d,0xd04fe1b00e1b01b1,0xb0bcb0b0d2f0e1b0,0xb6bfbf9d1df0d2fc,0x1b4d1bbcf5d5b6b5,0x15d052f05d1bd1df,0xcf0b4d0e0b4dd2f,0xd0e1b5d6b6b4dd2f,0x75f4d4d5d4d0e1b4,0xf1e1b0b6b0bd2f5d,0x2f1cf0bd2f1bbe0d,0xd1df1e1b0b631dfd,0xb6b4af6bed1df1bc,0xb1b05b1b1b05b1e1,0xb5b1b5b1b5b1b5b1,0xb5b5b1b5b5b1b5b1,0xbfbf9b40f0e1b5b1,0xb09b6b6b4d9b6b6,0xe5b0e1b06bcb9bcb,0xf1d16b09b06b19b0,0xf9b1c2cf0b0bbf0d,0xdf1e1b9b6b5b5b3c,0xb1cd7f1c4cf1bcd1,0xd1e1b0b9b5b0b5b9,0xb0bbf0df1d6af0b1,0xb6b5b9b1b1e5b1b1,0x11b11e1b5b6d1df9,0x1b072e01b02040f,0x14d1e11b11b001b0,0x2dfcb1e13f1df0e,0xf0e15b0e10c01e14,0xa2731df00e1011ac,0xe121b21b272405cf,0x11b01b0a070196f1,0x71b71b1e17af10b1,0x5b700e5b0711b6e1,0x4e5b774e5b45b45b,0x5b7cb5b074d5b40d,0x76b5b5b75b5b705b,0x1d170707171b5b5b,0xd45b75b444d1d41d,0x75b744746b46b5b4,0xd6e1df1d71e6b5b7,0x3e76b5b5b75b71d1,0x20a03df15b176b6b,0xb05b05b0073e05b0,0xf1df0e14d1e15b15,0xc01e1502dfcb1e12,0xe11b0e16b0e10110,0x272408e1dfa21d00,0xa5b05b701e126b29,0x2e175b75b3e190a0,0xb4dcb4d2ecb2e15b,0xbcb0bcb13fcb13fc,0xfcbce1dfcb2e0ca0,0x2dfacb0bcb0bcb6c,0x4d0b1e4daf3fcba0,0xf0b4daa4d0b0cf0e,0xaabe1df0b2cfde1d,0x405b5cfaa0b8e1df,0x1c445b71f9b0471f,0x5b5b445b1d5b1d5b,0xb40dc0fc0f6b5b6b,0x404cb9bcb409b5b5,0x9b102df41b9b4d4d,0x1d140404141b4fbf,0x5b45b4d444d4d44d,0xb449b2e44d46b4d4,0xdf46b1dfc0df6b9,0xb4fc0df1d1f1dffc,0x1df3e43cf9b8cf49,0xc0200d1faf146bfe,0xac190bc0bc072e0b,0xe1fcfcb1e10110d1,0x17cf0e15b0e10c01,0xe11b0e1202df0e,0xd2927240a4daa24d,0x90a0a0702e14d124,0x1e174cf7911ac2e1,0xe15f1df0e17d1df,0x3df167f11e0bc020,0xf1906b05b007001d,0xbe1dfa2531df0161,0x24117e1df14d0e10,0x14f1e12ed1df2927,0xc101802df1cb1e1,0x5e190a0a9b0a7011,0x90e11b0e1ecf0e10,0x5b445b6e15b179b7,0x5b075b704e5b774e,0xe1df0b41d1d40f1e,0x1b41b45b778cf44d,0x4d45b75b74f1df44,0x1b0b5b75b75b7447,0xb7cb5b075b705b1e,0xb5b5b71d1d902df0,0xb775b5b75b75b5b1,0xb1b75b1b5b75af75,0xa0ffe01707071771,0x100146b46b47740,0x11e015e04d2e09cf,0x5b176b5b5b75b5e0,0xb2e01b01003e1001,0xb6bfe1df0a12fe06,0xe05f1df11e1b19f6,0x5e04d2e0af1df010,0xb6e0100b02df0e01,0x5b2e0dcf010011e1,0xc1f1e02e10011b1,0xb00b0c1f0c1f0c1f,0xdf1f1df1e00c0c00,0xf0baa0df6e1dfaa0,0x1df10010b1cfaa0d,0xa0dff3f007f1df8f,0x10b6af902df0ba,0xf019e1df00702df1,0xb000b7af10b02d,0xa2df8b70a2f00c0c,0x762df662df708b00,0x1b4b4b1b8dabab8d,0xf00f6ec37fcc66cc,0xaa008c8c01e8600,0xd92f8d10010e5335,0x8558e02df4c8d4c8,0xf1c1c85fbb8dbb8d,0x12dfbbbb4af112d,0x2df00f500f5831df,0x655050c8f8837fc0,0xe35b59b2e5151050,0x366551c2df855351,0xe35033005801e53,0x3e5335538150e051,0x1e39b812df5b8533,0x552e352e353612df,0xe586f515656600f,0x31b9b59b1b5bb2df,0x512df00f6536563c,0x38582e50e3600f85,0x59b188588151e358,0x2df80f5df0df351c,0xc02df00f500f8321,0x7f3c5312df412df5,0x9b89b6b839b3c35e,0x3c6d1df9b912df3c,0xdf3712df3c3833b3,0x81000f83c83cdf0,0x51106070115e0702,0x1a01100118c01141,0x110150e130e1001,0xa12df1010110e014,0x101101e10100f711,0x1fe10102fe0b03df,0x280a5e03e1822df0,0x3e17e0101e12c8f,0x2c02c4606e10111e,0xda5ab0ababa5a064,0x4b04b0cb0113df8,0xa0813df460eca5cb,0xa53350aa1e033064,0xd53350a5041e041e,0x8d45e02df8d8d58,0xa00a00a0050305a0,0x212df5b12df350a0,0x50504004a0e30a53,0xe5ab0e5151050ab5,0x5351e34545043df0,0x35033005401e3854,0xd12df150e0518545,0x3445b5b31e51e353,0xf522df71e3553343,0xb04b005ab0ab5023,0xf700e12c0e02c004,0xf8c10e0756f0963d,0x2dfa1c12df01222d,0x15313710d0df0102,0x1c50ad0df1e12df,0x8d58d1e508da58d0,0x8c008c005072e05,0xf5f12df75a0a0507,0xe0702023f107312d,0x8c01101107070115,0x51310011a0110011,0x1004001181622df1,0x10322df101001010,0x10122df10117d1df,0xe1412df710d0df,0xe050e0ab501001e1,0x75853319e0707059,0x5a051e011e08d155,0x50200500577e00e,0x251551503108076e,0x3e010108c1010123,0xe11e01010a100e1,0x10353531181722df,0x11e03101de00e10,0x1237f291e10a5e01,0x9e13e03e11e0101e,0x707e1a22df5e11e0,0xe068083e076e070,0xf00f575ce0757544,0x80031713735512d,0x3df74765f410012e,0x83e35b7ed75b5b77,0x1e3922df36800f76,0x12df1e34fe0df45b,0x12df71e3800f483b,0xb6b5b81e37f7f44f,0xbc22dfed71e385b5,0x1e3b22df7e375af5,0x10e3137800f8300f,0x5e0873df0e09c0e0,0x60e01c3df0e00e1,0x4012df480f4334ce,0x422df010e0122df1,0x100d22df0e01be0,0x612dfb22df380f2e,0x3e013100113712df,0x4b7e0a12df10e01,0xe00e15e0973df0e,0x40ace01b0e05d3df,0xdf14112df426f477,0xdf0e019e010e0322,0x2df726f2e0100d22,0x117912df812dfc2,0xe026f13e0130f10,0xe0573df0e0ab9e01,0xe000f0e010e0301f,0x800f481e30a8e010,0x32df04fe0f22df0,0xe032e01e30301fe0,0xb8adad8fcfc800f2,0xf8fc1e8cc6681b84,0x6b5b88e82df8f82d,0x8b338833b3b35b6b,0x3f532df784432df8,0xf3b02f3b3b6b6b74,0x6ba9f02f8848132d,0xdf3b86b332df6b88,0x4b1b0e831e83b232,0xdf8b8bcc66cc1b4b,0x2dff32df02fad242,0x3f9b88d82dfa2f09,0x8b3b6c6c3b9bb3fb,0x5a42df58b8152df8,0xdf53fe42df042df5,0xfc6cfc4b0dffcb42,0xb9ffc8558142df6c,0x1df442df1c1c5d5d,0xdf342df8c0dfad9d,0x5b59b0e5ab1e5031,0x2df85390df553563,0x55eb2df5fb2df52c,0xe58585858580e58,0x42df9b884e585858,0x80e53b542df589b6,0xc35b54b585560e58,0x3df545a90df55356,0x56c59b59b0e54544,0xad85052dfad1e53b,0xb4e5742df5f42df5,0xf842df9b942df0e9,0x4b9b058855ad5f0d,0x3b6566c0509b4b5,0x2dfad390dfa42df5,0xdf050d42df15ad05,0xc5fc3b51c59b1c42,0xfc5fc5fc582e5fc6,0xf8877f53b9b6c9b5,0xf9b89b9b6b9b8577,0x5b3ffbf9b352dfb3,0x2df6c3b83b3b8588,0x585856c5f0df3b25,0xf05cb2fad8ad8858,0xb162df1b5c5cc52d,0xc1b1bd52df4b41f4,0xcc1c0df0e6f52dfc,0xdf682df88f32dfcc,0x22f998b8b7c7ce52,0xb10f10f2b22fbcbc,0xb22362df77042df2,0x8bb2f562df462df8,0xf0e20fe31df20f11,0x8f20f9229b52df10,0x1df262df501dfdd0,0xdf062df1c0dfddbd,0xe15c11a52dfdd1c0,0x661e11b01e10c4b1,0x93df0e130e1301e1,0xb2bc220f0e17c110,0x24210f0e20f220f2,0x6dbc2b3e12dd2927,0xddbcdd9bc7722f2b,0x97d772b3e19501df,0x5e17dd793e192bdd,0x1b0e6ab53833ab85,0x66cc5b1bb4fb4f5b,0x2df5383072df85cc,0xfc2ff62dfa52dfd6,0xb585ab5ab855e62d,0x65cc856cc51b8581,0x5fccc51c51b85856,0x55fc55c62df6fc66,0x1b595ffcfc5fc5fc,0x4f1b51b881b5cc66,0xb4fcd1df1b372dfb,0xcc272df6cc658665,0xdf5172df856231df,0xfd03df88b1188c02,0x88118652df8452d,0xdf0e3880aa006b6b,0x8100122203df8972,0x8482dff0f88abab8,0xe6881b1b8841f4b8,0x292df88688cccc80,0xf3b3b6b6bec86688,0xf0f8228872df3bf0,0x6bb72df6b886ba5f,0x2e83ba72df3b83b8,0xb7b7b0b631e6c8f,0xf132dff72df142df,0x2dfb52df6ab6d72d,0x2dfde6082df36f18,0x1e67b0b7b0b0e6f9,0xb382df7b0b6941df,0xf6c62df1e67b0cf0,0xdfe02df282dfe72d,0x9b5d8b9b881e6872,0xdf58b3888beb8b3b,0xdf55432df88b8a42,0x8b5d8b8b79f8b362,0x8bab686d72dfeb0e,0xb4b1ba6f8b85588b,0xcc5d792df1c8b4b1,0xbaf0dfebeb8b6cc6,0x8b6abab5ab665fc8,0x58b5c72df8b192df,0x72df582dfd62df8b,0x2df0aa00bcbc0889,0x993df393df8b11f3,0xba32df832df632df,0x82df0e3782df5118,0xfec100122e83df55,0xce72df2d0eecd31d,0xdf572dfecabecabe,0x24f0eec8228ab672,0xb41f892df4b1b18f,0xa4fa4f4b1b772df1,0xcced1df992df1c1c,0xccec0dfcc6492df6,0x2df8c0df60f2d2d6,0x60f68d37fec0df59,0x7f882df85588660f,0xb8b35b6b8b5b0e83,0x8b8338152df88b33,0xb705f8b784390df8,0x8bf72df3b0e8b6b8,0xb28f8b8848ab6868,0xf6b841f84b881b81,0xeb3b8686cc6ba92d,0x8782df072df3e83b,0xf8c82df6ab0e8668,0xb8bbc8b5d998e22d,0x8b77b42df2beb8b2,0xf8b8b118b08b8b22,0xfeb0e8b5d8b46f15,0x6ab8bab69229082d,0xbb6fc9f0e8bab68b,0x8b1b41f8b4b1b5d8,0xceb8b5db92df4b1b,0xdfeb6cc8bcc68b6c,0x2df88be62df8b431,0xbdd0e8bab6ab6885,0x2df0aa008c8b08b8,0x2df1e8b532df8be4,0x10e8b008b562df46,0xb182dfeb0e8b5d8b,0x6ab8bab6d9fbb4e8,0x5dc92dfbb8bab68b,0xdfebeb8b4b1b4b1b,0xf62df8b6cc6cc131,0xab68b8b88b8982df,0x6b6b0888b5cab6,0x2df10018483380aa,0x8b008008b62df896,0x3f3b3b6b6bf93df8,0xbbbb8848282df3b2,0xbd92df6b8ab8823f,0xb692df3b84b881b6,0xf8172df1e8686cc3,0xdf88686861e8882d,0xdb7b00b0e688d472,0x52df342df00bdb7b,0xb3dfeb3232df3eb2,0x7f0eb1062df69c64,0xb0b660600e61eb0a,0xe6eb9ceb9c0b1e7,0x44f9c9ceb9c0e69c,0x7b0b7b0b4e69c6eb,0x2df7b0b6541df1e6,0x72df5e67b1cf0be9,0x12df692df592df62,0xe1b6ccee6a72df0,0xdf0fbdb7bdb7b0fb,0x30fa92df352df442,0x3df792df30f332df,0x92df1262df0e4bfc,0xf41f1b92df0f4f0c,0xfb41f41f04b04b41,0x82df7b0dfb7b4b0d,0xb1b1b4b0d4b0d4b3,0xd4b0d0d1b4b1b4b4,0xb7b0e4bd6f38f0e0,0xb1b7bfb7bfb4b7b4,0x2df7bfb1bfbfb7bf,0xb4bfb7bbe0dffbe9,0xb372df0e40f1bfb4,0x112dfd92df992df1,0xf4b4b41f41fb72df,0xb40f1b40f1b41f41,0xe1b41f7b1b4b40f1,0x5b5503f9b3e50550,0x500f55335566531b,0x85855225853c2df8,0x5115588580e58585,0xf589b2a2df9b886e,0xb0e15880e53b1a2d,0xc4b1e1163df0e1a,0x301e1661e11b01e1,0x29b0e160f1100f11,0x2df2d2b31df2b2bc,0x1e1260f28252523a,0xa4f52b9bbc2b1e6f,0x89b9b6b9b85a4f88,0x2b3b82d582d853e1,0x553837e185853e18,0x54e388585b55ab58,0x6ae31b2e3fc33858,0xe6b55b0e34c2df33,0xc5fc85883fc1e350,0x5b85b1e81e35fc5f,0x3e36b6b5b6a2df6b,0x50e651e80e35a2df,0x5fc5ab5ab5fc50e6,0x665cb3b4b54b3bcb,0x3ba5a3b3a2df50e3,0x633651e60e3913df,0xb50b0e67c2df3e65,0xc665665fc33fc557,0xb55fc5fc5c62df6f,0x7b0b61c1e650b330,0xe3657b2cf0b8a2df,0x3212df57a2df3561,0x55ab55655fc551e6,0x1e3858580e580e56,0x5b59b53385850e35,0x6552c2df855351e3,0x353da2df50c2df56,0x2b2df5b85331e52e,0x53e3530b2df1e39b,0x5565ab56ab655353,0xf85871f585ab5ab8,0x50e385851e358371,0x36566c31b9b59b1b,0xf56ad85fa2dfad65,0x2df86f55c2dfea2d,0xfc6c5fc351c59bca,0x5fc5fc5fcfc5fc83,0x89b9b6b9b839b6c3,0xf3cf9b3b2dfdaf9b,0x31b2df6c3833b3da,0x115ad8ad86ca31df,0x2dfc32df58563df8,0x4b4b0fc22fc118e3,0xf05011577990aa00,0xb8b2df5b5cb5f156,0x31b5b9a2df7b03f7,0x533ef0df0e66b2df,0xdf5aa2df0e34b2df,0xf0efc556dddd6ba2,0x22f5b5ffc51efc10,0xf9b2dfcaf1c1c22f,0x10f10fcaf4cfab2d,0xef0df09f7b2df09f,0x412df55b2df59779,0x5805225dddd312df,0x1500565511503300,0xe53115080510e351,0x1b55b03f59b2e533,0x5339b9c2df5b8355,0x500f3536c2df3e36,0xe353366553c2df85,0x310e8184e35e8353,0x2df1e35b6b6b5b38,0xb2df8172df1e837a,0xe3db2df3d4f3c3c5,0xb5bac2df6b5b1e85,0xe38c2df7e31b36b6,0x2df300f2e3631e86,0x9ce0f9c3b252df54,0x7bdb3b00bf53df3b,0x1a2df0e30e603bdb,0x600e613b0e3f03b1,0xb2df0b7b7b0b660,0x6e0f5a2df331b2df,0xe0f7b2df6272df1e,0xb1e6cb2df6e0f73f,0x41df1e67b0b330b0,0x6af0bbc2df7b0b66,0xf36c2df61e33e67b,0x63712df612df8c2d,0x642df0e39e630e63,0xf6b4bdc4b6b352df,0xdb7bdb6b083f063d,0xf40f30f6b0e1b06b,0xf16b089f06b12a2d,0x3f6b07b06b03f03,0xa2df7b7bce0df83f,0x6b3b2df2b2df83f8,0xdc40f1bdc6a2df6b,0xf9b2df1b372df40f,0x3fdc54f48fdcab2d,0x6b7b6b83fdc7b7b0,0xb83f1b7b7b1b7b7b,0x7bce0df83fbc2df7,0x40f1b30f6b1b1b2e,0xdfac2df6b9c2df1b,0x3f03f6b912df812,0x1b40f1b03f6b7b6b,0x3f7b1b7b40f1b40f,0x1cf2df571310e1b0,0xd8f4b77455733815,0x7be2df3b735b5b77,0x86b041e875335337,0x4100168862206600,0x6b886b478228446b,0x70e877dc2df73b77,0x23df61d2df66288,0xf2ab2ab220f22e62,0xc4bfc2df7bcb220,0xf213fcbec2dfa4b2,0xa6213df432343a2d,0x2df6629e6cc1e626,0x6242427b2a21e6ad,0xa220f2220f220e62,0xd2dfa26a1e67b44,0xa66224421e625cfa,0x141653df441510e6,0xf4b0e4554a33df54,0x3df6c4371f5b44c0,0x1e87c45335334464,0x6ad462206600bc40,0x477f442882441001,0xd2df46c44b41dfad,0xe1ab214848ad0e43,0xd11d53df57f2e120,0x1b53dfbd11a53dfc,0x5c141411d0dfe2f1,0x6622cc020bc201e1,0x5c121e1202628240,0x5c120e15c0e22b21,0x14d2df1bd11601df,0x4e1ab4e162e15c1e,0x63df2e12c8e1ac4b,0xe1666e15c117c116,0xf220f2b2bc220f6c,0xdd292724210f0e20,0xbc7722f2b6dbc2b2,0x72b9c41dfddbcdd9,0xe17dd7992bdd97d7,0x11a53df0e1251df0,0xe1c83dfcb1e10c1b,0xf0e15b0e1220df01,0x1b200e10011b83d,0x240ec2dfa2c31df0,0x18bf1e121b21b27,0xe11b001b001b072e,0x10b111b01b0a0703,0xe171b71b1e17d2df,0xf790df11415111b6,0xd11b83df9b118c3d,0x12d0df3b11fa3df7,0xe41100f1e180e138,0xdf00fbc070412720,0xd2df17d606011e41,0x100f71e160761e18,0xc3df6b114141181e,0xb3df3b115b5b119,0x18100f8183e13311,0xb86b080412820e41,0x19d2df13b6060116,0x1183e1680611881e,0xa01100118c011414,0xe10180e130e10011,0xe02004014000f00,0xd2df12e011ed2df1,0x2e100e1881e011b,0xce1008e10180061,0x101e127240a5e03,0xd2df10117e03e19e,0x111e01e11e01e1c,0xb53df0e13c0df0e1,0xfcb1e1ac3dfdb1e1,0xb3df0e13611c83d,0x2a0e1611fa3df0e1,0x72426622d2df62bc,0xa1e61f6f1e126262,0x15e63e16a1e6bc77,0xe166e11e61e16161,0xdb1e1c53df0e19c1,0xe130e1c1f01e10c,0x20cc62e10113b3df,0xdf0e1262627240bc,0x6d2df6119bf17b0,0xe1600600bc070260,0x7af10b1fd2df17b0,0xbd2df0e11e61e011,0x60e1600611a12df1,0x6116006161cd2df1,0xf7b14d2df17b0df1,0x2df17d2df0b1dd2d,0x66cd2df68d2df19d,0x3d2df0b7b7b0b6cc,0x67b0dfdc2df7b0df,0xb7b0b1e65d2df2e,0xe1ee6741df1e67b,0x1b1b11d53df0e14b,0xc0c1e1ac3dfdb1e1,0xc3df0e19c3df0e10,0xb2bc272f0e18c118,0x42fc2df7b2de0df2,0xe9f1e1240f21b272,0x772f72f2b7bbc2b1,0xf7bbc40f1bbc72f7,0xb1b7b772b3e11b72,0x1dd2df17b111b2b7,0xe11b6e1740f71b1e,0xdb1e1e53df0e14b1,0xf0e10c01e1cd3df,0xb2e1011ec3df0e13,0xd2dfa2de0df01b1,0xf1e1240f21b27240,0xa0a07020072f1ab,0x1e1fd2df17b111b,0xed2df11740f71b1e,0x172f70072f72f0e1,0x2f7b0040f1b11b2e,0xab0e8b62df81b117,0x1e31e04b0e80088,0x81e0180e03312e30,0x4e2df0e3006b6b01,0x2df8472df1e81e30,0x3032e09a0df005e,0x6b07e2df0080080,0xe2df003003003030,0x881e083004e30306,0x886880660086b07c,0x9500300538310016,0xc887c3b6b6ba93df,0x6b886b57c50e7c87,0xb4b5b4b5b6bee2df,0x33b3bde2dfce2df3,0x870e83535883b33b,0xe3db3039c33887,0x31360e32c3df3e3,0xeb3df30300e31303,0xc43b39c2e349c41d,0x9cb0f49c9c744749,0x1f1d3b1e3441df34,0x2df490df73b1d1d1,0xfb0f1d76e1df1dfe,0x76e35a2df1e37db0,0x2df73bde2dfce2df,0xf40e33d3bb0f3bdc,0xfbdb7db1d070d30,0x76d3df6b1b74b4b7,0x7170707171b6b30f,0xfbd8f30f0704b30f,0x44b730f440dfb40d,0xd440d740d46b0d4b,0xfb1d77fb44b44b70,0xbfe2df7d76bfb94f,0x76bfb4b4bfb794ff,0x30f2e76a2df6b30f,0xee2df730f74b7d8f,0xfd8f4b4bd8f6b76b,0x3020bc20110e5bd8,0x320ab1209e2dfa22,0xec121e12832df282,0xe120e1222b2bc21,0x1c1120e1572df225,0x513f2df11c9f2df1,0xf2df10bf0e19b9b4,0x150e15410bf193f7,0xc3e1511c4f15f2df,0xbf93f024b1c4b201,0x2668e2df0bf62300,0xf26c4fec23532050,0x62a32df732dfd93d,0xf1cec21c11020211,0xcec293fecec2690d,0xcec2524f2df5ec2e,0x22112672dfecec2e,0x1df593f1c0bf1c11,0xdf1c1c5401df4440,0x690df1c4f1c1c690,0x44517e1df1caf2df,0xbf1c4f93f0bf93f5,0x54510bf93f8f2df0,0x1c4f6f2df115414,0xc161f11e0bc02,0x1df03e1906b05007,0x1df0e10df2dfa2d2,0x292525113f2df1f4,0xb1e1bbf1e12772df,0x1220df101ff2df1c,0x105e190a0a50a701,0x50e11b0e1ef2df0e,0xf2c0e326e15b1757,0x2ab232660e32123d,0xe320c4b0e32f0f23,0x13df3320e313fcb0,0x31ea0e3ec326332a,0xa303dfa23ba3da1e,0x3b2323291f2a235f,0x32e2872dff0ff0f2,0xfa23baa91faa1e3a,0x321e328e1dfa003d,0x353df17c12aa2a2e,0x11601100118c011,0xa060f00e16181010,0x1503df12e0200901,0x11e011403df14e01,0xe101e10113008101,0xdb1e1453df0e19c0,0xf0e1011c1f01e10c,0x2ff2f2e160e13c3d,0x72df2923230bc20f,0x5f00103df2b1e12a,0x1900bc0030030023,0xe03132e11e31e03e,0xb0090e1403df1131,0x53df0e14b0e13112,0xc01e1dd3dfdb1e15,0xb0e17d3df0e10110,0x94f01d3dff8f2e11,0xdf2927240003dfa2,0xf8f107f1e12b72,0xe03e190a0aa0a702,0x30f130f2e176b791,0x503df1130f700f8f,0x1f8ff8f00f8f90e1,0x253df0e39c0e35b1,0xe360e32e033db300,0xdb40633131e01360,0x3df670071e61e30,0x60030030066007,0xe09e1df0803df006,0x31e02e3eb0df0060,0xe60606030e00e,0x80153df87c83306,0xf08100161867e08c,0x400909051df8a060,0x800883e0903dfbe0,0xe60e30e080e083e0,0x2c3e6360e3650e31,0x52c51e352c5cb0e6,0x50e65652c332c5ab,0xbcb4b2ccb552c52c,0xb1e65cb33cb54b5c,0x5db6cfcbfbdbcb6c,0xa2c2c50e650e6566,0x353535013df2c2c5,0x684f2c3e62c3e635,0x22c2cb0e62c6625e,0x62424ab22c2ab232,0xcb222c222c220e62,0x3f2ccbcb0c2c4b2c,0x6cb1e6db44cb4b21,0x432342c22acbadb2,0x4423e620e620e62a,0x3df621ea0e326622,0x6adb3df5b3df2c31,0x2da53352c269e2df,0xa204fa6b3dfa22da,0xab2ec2ab2ec221c2,0xe72dfecec2ec2325,0x4b1ccb22ec22ec22,0xfdf2dfcba0cd13df,0x91faa5a33a54b213,0xe1dfae13dfa22daa,0x13df413df62aa52b,0x53533262d3a2df2c,0x60e32aa232a5a0e3,0x3e6363e3630e62c6,0xe32c342c4cb0e62c,0xb31e43e6ab2e32c2,0xcb1e64b2e3cb2e3c,0xe34ce1dfcbfbdb46,0xe3713df0e360e369,0x3631e60e31e633a0,0x3df0e62e3631e61e,0x302f347b40b0e67c,0xe4ab2e302f33e61e,0xcb361d1e61e30b31,0xf0bf13df7b44b2e3,0xb12df8e36334de1d,0xe3b13df31e63633,0xe600662c62e033a,0xc660608e62c0e62c,0x61e2c02c2c02c662,0xab01e2c002c2c3e,0x600db0db0ab2c3,0xcb04b0cb00a0a006,0x13df2ca00a1e64b0,0xe600632c2c0305,0xe30aa1e06600e606,0x330306341e041ea1,0xf23f43b1e30a402c,0x23f340044282df23,0xa003030ab33030,0xb03030cb00a0a00a,0xe30a0e37a2df1e34,0xe2df330306340043,0xe07e60661e03a04,0xc0aa00e60601e606,0x7c0ea007ca3e61e7,0x600a0a0abaa0ab0,0xb04b0cb00a0a0060,0x13dfaa00a1e64b0c,0x66a6600e63aa0306,0xfbdbfbdb0e0c660a,0x4e3dfadbfbdbfbdb,0xddb4b4bdba63fdb,0xdf0d0d4b7b4b0d4b,0x4b0da4b0d0d4b382,0x13df7b0c0e4b0c4b,0xfaae13df7b8a2dff,0xc0c4b4b0c0c003d,0xb4b0c0c0d2dfaa7b,0xc1ac10c4da0c0c4,0xbc0bc072e0bc020,0xb1e103e10d1ac119,0x1220df01e1623dfc,0xf0e1323df0e15b0e,0x24d00e11b0e1523d,0x124d2927240a4daa,0x2e190a0a0702e14d,0xf1e179a2df7911ac,0x70e1423df0e1c12d,0x10a7004b70722031,0x8d151e17c32df791,0xb11333df32f11411,0x1133df7d11323df9,0xf1e170e12b0df7d1,0xd0e4117d0df1e23d,0xf132f1c1c0e15747,0xaa2df717d1e1d23d,0x535051c23df150e1,0x5074b54b7058d53,0x93df7650e1076567,0x105071167e32df5e,0x8d8d58d7d51c59b1,0x158d58d58d558d55,0x57757d9b32f9b145,0xf132f9b9b32f9b9b,0x77517cf9b433df32,0x12b0df7d2b0df7d5,0x512b0df7d233df7d,0x7117ba2df5033df7,0x417d0dff23df0e15,0xb44c0f4b44355304,0x344743df6c4371f5,0x75584143df853353,0xfb0df42b4bc42bf7,0x541154742df49224,0x42bf4427724455f4,0xdf1e4fb0df449b9b,0x1e130e100e155ca2,0x1661e11b01e10c4b,0xe1ab0e100e1301e,0x2f0f0e160e10a3df,0x2f0ff0f2f0f2b2bc,0xf0f1e12f0f292724,0x72bf2bf2b6dbc2b1,0xf2bfbc2bf9bc2bf7,0xdf97d772b3e192b,0x92e1fb0df1192bfb,0x1d12df1e17da2df7,0x4b554f2df550552e,0xdf6c5371f5b55c0f,0x3df558d553355843,0xe545ad855543df24,0x4545452245454540,0x52552551155b33df,0x1e1ec1152e49b9b4,0x1661e11b01e10c4b,0x1a3df1e18d11301e,0x29b0e1661e1aa3df,0x5252ecec2ec2b2bc,0xb9bbc2b1e12ec292,0x95101df77101df52,0x57753e199b9bbc9b,0x75753e192b921df9,0x11503300540335e1,0x854522115005ab55,0x1e531150493df051,0xe5233254f2df55ab,0x35571f55bc0f54b0,0xe3a43df533445b5b,0xe385343df535343,0x4d90df46b8835335,0xfad5ad850e46c43b,0xe4884e460e8052d,0x445b9b9b477f5353,0xad545446c343444b,0x553ab453435fa2df,0xdf440a4008c405e4,0x33df454f42df48d0,0xf53535e410e4005b,0xf4b445b449b9b439,0x2df46c3430e4a21d,0x2e2df8483530e5ea,0x7c066007b7b08855,0x664adba3dfad467c,0x5004f33df951001,0x7c880e7c833df940,0x9fad77f77f57c51e,0xb4b5bfe1dfe43df3,0xfc43dfb43df6c4b5,0xadad6c36c36ce21d,0xb0e3880e48483535,0x83e35b46a0df45b5,0xf443421df368ad46,0x402f45b465f4ea3d,0xb2e38ad48302f1e3,0x5b5b6b5b81e31e4a,0xdf6a0df41e371f38,0x43df7e348cf5bf43,0xf4e348ad83fc1e3d,0x9c404db12fdb40e4,0x842df4c3df466c9c,0xf1404041464252df,0xf406c04e33dfc33d,0xe39c349c49c733d,0x49c9c2e49c49c9c4,0xe4f33e4fe4f49c9c,0x4fe4f12fe4f6c12f,0xfe4f053df12f46ce,0xc12f6c6ce4f41f1d,0xb2df0b2dfd43df36,0x436c3943df343431,0x2df46cc43dfb43df,0xb0d30f40e31e6c3d,0xb4b404db12fdb40f,0x42df8d3df41b47f4,0x40404141b4352df9,0xc0f404b04c0fc0f1,0x40d4b440dfb40dfb,0x40d440d40d4b430f,0x2f44fb44b44b40d4,0xf12f412ffb12ffb1,0x4b4bfb412ffb053d,0x2b2dff43df447ffb,0xb4c0fc0f2e43b2df,0xf447fe43df4c0f44,0x4d0ec0f4b4bc0fc0,0x90df4b205b0e1c0f,0x3df3323033024bf,0x268320332330263e,0x2652df552df2a3df,0xf25b5b110202116,0x2332f0f320e35b2f,0x82dff0ff0f2820e3,0xd41df2e311221124,0xdf185b5b6b5b81e3,0x12f1df5b553dff90,0x1e3133453df315e3,0xd1e18353df111e31,0xfe2f024b57f4b20c,0x6f03dfbd62301d0d,0xdf23432a33df4026,0x116205c5c265c533,0x20f220f2cd110202,0x20f220fbd2e2f20f,0x221120e5c25c2424,0xf44cde2fcdbdcd11,0x7f15c601df1e5c57,0x2f13f1dfcde53df5,0x53dfbd11e5cbd44e,0x45c45c11d0dfe2fc,0x8fc8515c5c11441,0x50568650805884b5,0x8653835686535356,0xb50e6b56b1508051,0x880e5855fc3b53b3,0x51e3b5fc5fc50e85,0x6b6b86b1e850e86b,0x1e858850e6b063df,0x5850e3bf53df3b3b,0x4b405b0e32e85858,0x302e303044be90df,0x41468fcadad4685e,0x5b402f45b5b14040,0x80ead484e302f1e3,0xb5b81e377f2e31e4,0x63dfe90df485b5b6,0x63df7e344f1df5b4,0xde1ec1148ad8ae33,0x2b2bc21c5e134e13,0x52e1ab112ecec2ec,0x2b1cbc2b2ec29252,0x301df51e1ac14b11,0xc1cbc1c95301df77,0xdf95775112c2e191,0x63df118d1192bc21,0xf06f114175750e1a,0xfb0f115b5b11bc3d,0x8d7173e133111b3d,0x47d0e41181b93df1,0xdf4b0700e1420247,0x63df106f0b0df0b0,0xf70e17d11a07011e,0xcc2df79170e14b2d,0x11863df18d171e17,0x1cc3dfb1f11ebf7c,0xdf10f11523df22f1,0xdf15a0df09f112b3,0x69193e1e23df1b93,0x20297c910f0e7c11,0x904b0201df90e17c,0x5a0df11f63df1b1f,0xf7977109f1190a09,0x190e1e12df17c32d,0xf7b77471e17c191e,0x3370e6735b5b77aa,0xdd76033df770e377,0x13371716677ca3df,0x7d0e477633df7713,0xdd722f0e74272474,0x77a0df4b0700b0df,0x77a0707d0e7073df,0x7fcf12df5e79777d,0x11f22df0701177dd,0x11a01100118c0110,0xe1814a3df1713100,0x20040e1004008d00,0x111e011173df10e0,0xe10115b2df71e010,0x18d015e2df009100,0x11601100118c0110,0xe16191f23df18100,0x100100a00da0df00,0x273df10100200910,0xdf1011e015f1df10,0x11e01c90df10c63,0x11e03e1011700910,0xa1423df01d63df8c,0x1c90df06166b63df,0x91961c23df1863df,0xc8c0da0dfdb0df96,0x1e7c0a7c0ea7c008,0xe0ab90ab0997c7c9,0xb009008c008c08c2,0x2c090a0a0a04b004,0x63df99dddd902c00,0xdb1e1a2e1956f007,0x1623dfcb1e1dc3df,0xf0e11b3df0e13ac1,0x60e12b3df0e1133d,0xcaa29c2b2bc2a0e1,0x19c129c2927242a9,0xca9bc77a2baa2b2e,0xe1373df1ac119aab,0xac2e192ba9a772b1,0x2df1e176b2df7911,0xe102e1b63df0e102,0x30e1c1f01e10cdb1,0x5c3df0e1233df0e1,0x84f9e0df2e160e1,0x9c129c2927240bc2,0x70209c0e09c2b2e1,0xf1ac11900bc00bc0,0xb2df791e01e1473d,0x7002b1122df1e177,0x12b0090e1c63df11,0x1e11bac118c11ac1,0xe10c0c1e1dc3dfdb,0xe1333df0e1bc3df0,0x4b0e17b0e1cc3df0,0xc0dfb0d20d2b24b2,0xe14b120d2927242a,0xc77acac2bfb4b2b2,0xb119acac4bac94ba,0xac97d772b1e10d14,0xb2df7911fb2e192b,0x3df0e1222df1e178,0xed3dfdb1e102e1d6,0xf0e130f0e10c01e1,0xb0e19d3df0e1433d,0xdaa20d04dac2e11,0x114b120d2927240a,0x702004b1164f10d,0x473df1ac0e190a0a,0x2df791e011ac1fb1,0x22df1173df0e179b,0xf0e1ac700acac113,0xac9115b0df1273d,0xd64f0dac11acac0,0xdf1acfb1373dfac1,0x1f63df1d23df1e63,0xb0dfbac4dac5b0df,0xd4b0d4b0d4b0dfb4,0xcfbacfb2e4b0d4b0,0xb4b4bfbacfbacfba,0xab2df073df5b0dff,0xeac4b4bacac5b0df,0x74b52e0acac4b4b1,0x535150067651e04b,0x2df75a3df5678d53,0xc8c50151e0176576,0x3dfa8daa58d008c1,0x8d8d0e5043df5011,0x5072e051e0758d5,0xf0973df008c008c0,0xf00a0a0507006f1d,0x3df750931df0873d,0x770057bb2df577,0xdff1facacf1f0e67,0x3dfae2dfc73dfd33,0x9c6862dfd73df6a2,0x9c9c66e9c3ac0c9c,0xfacf1f9c68f1e9c6,0xf1ff1facf1f6acf1,0xdff1f283dfacf1f6,0xcb2dfe73df6ac7f1,0x422dff73dfa73df6,0x183df083df6103df,0xdb2e05d2df6d2df6,0xbe33df2b00db2bdb,0xb5e6b23dfeb32b3e,0xbdb069c612b1e012,0x2b1e6eb9ceb9c0d,0xb09c660600602b1e,0x83df00600600db0d,0x6060f1f008f1df03,0x3df62b002b1e6ac0,0x606703df66060b7,0x2e06ac00e60601e6,0x3001e31e04b8c4b4,0x2df6a3df4683312e,0x141e01468b62dfa6,0xe30323f1e3008c40,0x32e041e04823f483,0x583df008006b0030,0xf003030303009cf0,0x3db2df1e3030483d,0xb8c2e0400833000e,0xdf900696a1e04b94,0x723df393683dff33,0x1969197c969823df,0xea7c008c8c0191e0,0xdd0e7c91e7c0a7c0,0x8c08c2e091e099,0x1df0983df009008c,0x3df0090a0a0a00af,0x99dddd90f21df078,0x3df8897e09009900,0x911e07c19619692,0x7e097e00e90a00ab,0xe0990093e0883df,0xd0df3b51c59b0e09,0x33df55213df80f52,0x1e5ab5bf2df5ab5a,0x8f45663df1500f58,0x4b7053b9b80f9b17,0x9b6b9b858854b507,0x9bec3df790df189b,0x5885650767051acf,0x3b3b3df7d183b3b8,0x500f7351e12d0df,0x500f851105081138,0x1800f0e15811800f,0xeb5a90df3b51c59b,0xf5356535655a90df,0x8b585a90df55a90d,0xb9b5a90df5a90df5,0xb509b4b9b053b9be,0xb89b9b6b9b858854,0x3fbcf9bfc3dfc3f9,0x858856503b6eb05c,0x3b4b3dfeb3b83b3b,0x5fca42df5ebaf0df,0x83df1538ab5ab8b3,0x90df851c03df050f,0x58e83df58390df53,0xdf8390df8203df8,0xf9d1413df0c0df39,0x12832df292215f2d,0x16b3d3df11bf1f9f,0x9b9a4fa4f1ef2df,0xbfb3df12d0e190bc,0x2b92d2d10c0df13,0xa22df722df0e190a,0x83030e51168183e1,0x116f2df7c1a08e1,0x1e010108c1012009,0x101061011e01011,0x1011e0117b3df10e,0x511010800e1619,0x81e10a6e01e10113,0x3e15e01e12882df2,0x11e03e13e03e13e0,0x1da3df113e01102e,0xe00e1011b03df05e,0xeca2ec001c200111,0xc52ec532ec232120,0xb3e020022ec2ec2e,0x5004004b2004b9,0xcf00d3df008c008c,0xdf0069b3df6a0e0c,0xa0a0a50a40623dc0,0x1e0dc0df0ab3df00,0x2df28a3df693df62,0x1f5121e012621f4a,0x200221e0221f4542,0x3dfa57f0df001c50,0x2df5ab5f33df5061,0xdf552c0df55ab50f,0x763df9560f582c0,0xb5004b9b3e0517f0,0x8006b005008004,0x6a0e0dcf02d3df,0xdf0080a0a50a8065,0xf9351e07f0df0bb3,0xf85181e015381560,0x900881e05860f560,0x2c0df91f2df7c9a0,0x4fe05009092c0df,0x100161965e0cb3df,0xe090e0885e099308,0x232ec32332bc25b0,0x2ec2811ec100e123,0xe3841df2e31ec1e1,0x111b1010c14b0e11,0x1e33e185b5b6b5b8,0x11e31131016130e1,0x3e13111e3110136e,0x8c204e160e19a3df,0xc2424020fa220f00,0x2625c2220f5c25c5,0x8c042e02002621,0xb8c004b2008c008c,0xff1df04d3df004,0x23bc0df00a0a0a04,0x3df006223df6a006,0x445c45c0bc0df00c,0x2344a2df232d83df,0x1e01221e020e0200,0xfa4cf0df008c4012,0x4800f4848840813d,0xb4762df7ab7953df,0x2e070af00963df7a,0x4b7008006b006b08,0xdf05d3df004b8c00,0x670080a0a0800002,0xf0df01c3df006a00,0xf781c2df8800f80c,0x80e0800738173800,0x6b55b171e01871e0,0xc85882e3fc1e350e,0xfc5fc65fc565855f,0x885b1e81e36b2e35,0xd3df6b5b88054b50,0x300e306e36b6b5b6,0x12e806fe32c3df1e,0x3b2b26b26b150805,0x82828282913df3b2,0xb3e1752df1ab0e12,0x86b5e86b82b3b3b2,0x5e11b1010c14b0e1,0x16160e11e83b2e8,0x161100e11e85e131,0x181e10132e184e16,0x3df1e35b6b6b5b3e,0x1e8292df1e82e3a1,0xaf49f188652df8ab,0x85b1e81e36b2e311,0xd3df6b188084b808,0x3300e30ae316b5b7,0xe306e31333c3df31,0x1883e1822df0e311,0x2b2bc25d1108081e,0xdfebea0df2ea0df,0x8b2927242621dfea,0xdf4e16161100e12,0x775d2bebbc2b11ea,0x41df5dbcda0df9bc,0x11b1010c14b0e19a,0xe192beb9eb772b5e,0xdf795e131016160,0x6e1952df130e17da,0xb3e1da0df1e101ab,0x2f6c402f3b402f46,0x802fad4ad8488440,0xb6c3b1e468386434,0x86b77f8877f6b3b6,0x406b8241df6b6bad,0x90df44bd90df044b,0x3b4102df6b8d3dfd,0x46403b83b3b83b88,0xdf3b4c3df6c466c0,0x482c2df88ad84b21,0xcad848438ab438ab,0xd8ba3dfad8052dff,0xf7e7c140404144a,0x7c7c991e7c92e7c1,0xf1ebf0e7c16907c6,0x1f22fb1f10f10f22,0x1df0edd9b1f22fb,0x4b9022f4bb1f0992,0x2df22f9d3dfb1f1,0xd910f09f10f09f12,0x10f09dd9dd5a0dfd,0x5c3df10f169009f6,0xa3dfdd915a0df09f,0xa3df193df9dd9ddc,0xf139e32dfd32df33,0xe1993e1622df4a3d,0x2332bc25b1109091,0x60f2823232b13df3,0xf3e1b32df1ab0e12,0xb5b81e3a4f2e3127,0x10c14b0e185b5b6,0xd3df13b0df1e11b1,0x1016130e17e31e1a,0x130e11e313134e13,0x10160f5e132e1013,0xb1bf9d6b3e160f1e,0x13df2d2d0c0df3b6,0x60f89d88343df3bc,0xd263df960f860f9d,0xab9a32df932dfab9,0xb1cbf88f9da63df1,0x4f88a4f6b3b6b2d3,0x341df6b6b60f86ba,0xf14b906b4b1bf098,0x83b1ecf6bbd3df1b,0xf3b3b60f82d3b82d,0x16903b62d0980c0d,0x810c0df3b6c3df2d,0x860f983c2df8860f,0xdfda3df81380b7f3,0x1e1893e1a22df722,0xdb0df0a5e0110809,0xb0df02e8bdb0df8b,0x8b20fe012e062e0d,0xf2e08bca0dfca0df,0xca0df2e032e0593d,0x5e80a8e0ab2e010,0xfe0ab2e0673df2e,0xe012e062e0801e82,0x1e30a8e032e01082,0x2e08d2e08d058d58,0x34c2df1e320fe01,0x2e062e032e01032e,0x23f1e40a8e00e2df,0x2e032e023f0423f4,0xa3df48d0df22fe01,0x3df045c2df0c2dfe,0x62e012e0ab2e049,0xdbdbcb0e03e2df2e,0x643df1e6933df6cb,0x63c0dfbe2df3c0df,0xbcbdbcb1e61aa11e,0xbcd3dfdb16cb1e6d,0x130e615e61402dfc,0xbdb5b16611aa11e6,0xaa11e62e361e35bd,0x3dfdb165b1e65e31,0x6315e31502df5bdd,0xcb166113311e3133,0x1e9c1e69c6cbdbdb,0xcbdbcb1e61aa11e6,0xed3dfdb16cb1e6db,0x6132e615e61fcfcb,0xc29b610e611aa11e,0x7f2df1bd0df0e12b,0xfa2753df2b232511,0x1e12492df2929e2d,0xb11e3df1db1e1a8f,0xb5a33a511ff2df1c,0x99b9bbc9b92b9ba2,0xfb3df0e13311a5e1,0x5353a5a350e160e1,0x207e192ba92e1313,0x118f2df19c0e10bc,0xf1e12592df292324,0x204f00a73df2b1c5,0x11c1f1010c1db0e1,0x11900bc00bc00300,0x11e01e1fd3df1f5f,0xe160e16c3df0e101,0x2e13136c2df39332,0xe17b3df1131e02b,0x2b0dbdb03112b009,0x2dfb0f9cb0fe33df,0xdf33943df9c2b2f,0x73df62b002b1e6cd,0xb2b00dbdb006600b,0x600600db00300d,0xe65e0702df00e3df,0x36360e3131e012b5,0x606330e03031e02b,0xdbdbcb3306000e60,0xf6bd0df33a43dfcb,0xb33cb1aa15e6853d,0xb2e3dfdb16cb5e6d,0x1363636361802dfc,0x16611336611e61a3,0x61e3d43df347b40b,0x4479c2e3363df31e,0x1e30b31e6e73df67,0x7db300e30361d1e6,0x67902df0b3e3df7b,0x2e3b22df8e36331e,0x130303137e636336,0xf0fb2c02e3030363,0xf84f2c62c84f2c84,0x84f84f6f92df84,0xb02c3000c2c2c84f,0x3df00600fb00fb0f,0xc3df62e0a02df04e,0xdf006b3df67c2df7,0x6603df008b3df303,0x1e2df006ad2df00,0x692df43b1e31e066,0xdf2e0f73df010014,0x11e017e09c2e0483,0x13138c2df1e39e0,0x2df10e01e13e0110,0xe06e2df2e062e0bd,0xce2df01fb43df00f,0x11e0c63df11e601f,0x83df2e0083df001f,0x3df1e017e09c2e07,0xe6ae01b02df0e05e,0x403df11e07b3df11,0x16132e0bb3df2e0,0xe13e0cd2df1610,0xf01fc43df07b7bce,0x183df2e601fde2d,0x7b001f00883df660,0x2e65e06006007b0,0x66903df00cb3df60,0x30060cd2df1e600,0x12d13df91f2f5f2b,0x2525119f2df14b0e,0xe12892df292bc29b,0x11e3df1db1e12af1,0x1f5791f75110c10c,0x92b91f99b2bbc2b9,0xf0e11b61f118c5e1,0x61f50e17b0e13d3d,0xe130f1757561f757,0xf07e199b9bbc9b92,0x14b0e10e13dfa2f5,0x2df29272411af2df,0x20061f1d5f1e1299,0xc1012e3df1db0e1,0x5f1190a0aa0a7011,0x111e01e1fd3df1f,0x2e11b0e1bd3df0e1,0x79c2df79a03df61f,0x70061f61f2e130f1,0x61f919d0df1e161f,0xf1d61f1161f61f00,0x43df44f13df7b494,0xf4440f41b430f77f,0xf74b430f74b7463d,0x4aaf72d1df44073d,0xb1b7b7b77b71d47b,0xb7b07db701d1b7b7,0xb794f1d3e3df7b7d,0x730f6b1b40f1b1e7,0x2df730f771b1b71b,0x30f77b7aaf30f7c2,0xb71b40f730f40f6b,0xf7aaf7b1b7b40f1,0xdf030f707ad3df13,0x7b07aaf30f17032,0x7740a1e00e5b30f7,0x173df14d92df46b4,0xb2e0583df2e010e0,0xf76b9e011e015e04,0x130f17ac2df6b30,0x2df10e01e13e0110,0x7e2df2e01b4e0ed,0xdf42fe43df0a00fe,0x1b40f40f1b42fee2,0x3df2e010e0273df1,0xdf0e015e04b2e098,0xf40f1bae01005e3,0x4e0503df10e011b4,0x11b130f2e02d3df,0x53dfbe00e13e0110,0x1f7b51ffe2df51f0,0x473df17be92df5,0x83df0c000c13d1df,0x7b51f63f00283df3,0x3df17bbc2df3e3df,0xc0c1d22df00fd,0x803df000e3df0c0c,0xcfd2df105e3df01,0xf07b007b0c0c000c,0x1e00c0c00cc1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 200 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w10,w0,w3,w4,w1,w2,w5],[w12,w0,w4,w1,w2,w5],[w16,w0,w3,w4,w1,w2,w5],[w6,w0,w3,w4,w1,w2,w5],[w9,w0,w3,w4,w1,w2,w5],[w21,w0,w3,w4,w1,w2,w5],[w26,w0,w3,w4,w1,w2,w5],[w35,w0,w3,w4,w1,w2,w5],[w11,w0,w3,w1,w2,w5],[w17,w0,w3,w4,w1,w2,w5],[w15,w0,w3,w4,w1,w2,w5],[w0,w3,w4,w13,w1,w2,w5],[w0,w3,w4,w1,w2,w30,w5],[w0,w3,w4,w1,w2,w5,w36],[w0,w3,w4,w1,w2,w5,w19],[w0,w3,w1,w2,w5,w8],[w0,w4,w1,w2,w5,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 200) (nx := stop_x_8) (decHints stop_P 1538 [0xc00c01b0ab46fab,0xf0600c3bb0df01b0,0x356f62f030c2f6b2,0xfb7f60a12df89f30,0xabab065c52f0e12d,0xeab0ab00abab0,0xb046fabab69f5eab,0x8c008c08c2e01ea,0xf025f6bf74f008c0,0xf0a0a0a0a074f0d3,0xdfbb0df099f0bb0d,0x3f5ca7f66f5c0bb0,0xf05c05f97f0015fe,0x1b81f1bf4f79f05b,0x1f1b0c1b81f1b81f,0xaf1e0c1e1b81f1b8,0x4d86f0c63feaf4de,0x5f1b35f4d1b4dc7f,0xf0ceaf0c4dd3f4d5,0xeaf0c1b0ceaf1bea,0x75f1beafeaf0c14f,0x5ff3fd7f65f1b04f,0xd62f076f1b96f1b4,0x1b037f18fab0ab8,0x306060301b00c00c,0xdf7bf60f2f34f24f,0xc0330600f53f0f12,0x8faacb0df008c8,0xd85f8d00f8d3395f,0xe08d97f00a5fa6f8,0xf008c008c008c032,0xa0a030300f3f0c9,0xf300f0cb0df0b6f0,0x34f24f3f7fe7f28,0xe6a9f0000fb9f0e3,0xb0c41f0c41f1b1b0,0xf44f3cc1e63cc1b1,0x2df8bf3c6f39bfe6,0xfabf73fb5f0eab61,0x2dfe9f52fa2f822d,0xbab1b41f0eab1b32,0x662eab58f6ab0e6a,0xb69f1eab6ab6abab,0x1f1b41f1bcc661ba,0x1b6021df1b1bfd64,0xcc41f35f1b64f41f,0xc61c0df66fd66cc6,0xfd667e0dfcc07f6c,0xf85fbbff6f648f0e,0xb8e6f38ffd6fd654,0x81b1b102df8abfca,0x331e6331b80c6b0c,0x2df878f68f0e30e6,0x1b122df853f43f92,0xf668e0df31b03ffc,0xfcf9f331af0af317,0x7ffc27f648f0efd6,0xb1b331b1b3663fca,0x1b6121df1b1bfd66,0x3303f04f1ba8f03f,0xdf398f6363636336,0x8f3cbf61e30e68e0,0xf1fd6fd63f7fe7f8,0x2dfdbfab1ab20f73,0xc0c9d1df72f1b100,0x3181f1b3af1b0c10,0xcc61c22df66d1df6,0xd1df78f10c37c0df,0xfd512df2d1df3133,0x72f20f1b661fd4af,0xcc2af667c0dfcc1b,0xdfd620fc5f20fd5f,0x1f4f79f20fb8f16f,0x72f1b72f1bcc661b,0x2f16221df1b1bfd6,0x6cc6cc176f1bfbf7,0xfcc5af7d1df6612e,0xebf16fdfd6617c0d,0x3fd664affd611a9f,0xbe31b0e30c0e3ab3,0x22df0e360e3022df,0xf0eab5bd12df0e3a,0x83ab3e3ab1e35bd8,0x11df2e31eab8abab,0x5b85b5b6b5b81e3f,0xd8fc7f5bed1dfd8f,0x82e3f9f4e30cf7e3,0x31ab331c5f8cd1df,0x310c0c0e31ff1df3,0xd22df1e3181f1b0e,0x22df3310e30c1e31,0xff0f5bf2f3163312,0xf82e34cf1e35bf8,0x2e3105ff0f1854ff,0xb5b6b5b81e3321df,0x3145f5b7aff8f185,0xe311e31335cf317e,0xab0cab186af1b9f2,0xdf6be1df613f60c6,0x432dfde1df2e68e1,0xab65eab9e1dfc2f6,0xf0c13f1eab658f0e,0x13f13f0c13f60c13,0xc63f13f8cf0c13f6,0xcf6cf617fce1df60,0xaf6fe1df64cf08f7,0xf0cc0f1b71f0e32,0x6780df331b71f0cc,0xf6ad0eab336780df,0x6ade6fd6f422df9c,0xfaf1df7f1df6f1df,0xf4f1df62f36fb22d,0xb331eab31eab5f1d,0x371fc0f37eab0e3a,0xadc0f71f3371f71f,0x1fad71f71fc0f71f,0xc0f86f71fdcfc0f7,0x80df3ad3780df2e3,0xd780df780df3ccf7,0xf1df31af0afbcf3a,0xd5fadacfad395f38,0x2dfac1b1ab46fab,0x1f1dffaf0c10c0cc,0x6a02df9af3181f1b,0x10c39afac61e22df,0x1df313402df7f1df,0xdf502df613f1df2f,0xf9eab16dd73f1522,0x1eacab146faeab9a,0xcfafddacfafacfaf,0x8facac1ddfaffafa,0xcac155ffafe02dfc,0xac9afdd9afac9afa,0xcacb02df9afac1dd,0x1dd27ffcfdd19afa,0x11a5fa6f702dfecf,0xb8f1dd902df802df,0xecf2f3ec61fec67f,0xbec7f1df136cff2f,0x38f1dfab12cf1cfa,0xcf1ecf6fec60fec3,0x2f61f3115fe3fece,0xc832df0c61f1b13f,0xf0c181f3cf1b67f0,0x60f61f67f3367f67,0x160f67f67f61f67f,0x1165f67f932df61f,0x3232dff22df6f2f3,0xf33f2f33610cf2f3,0xdff2f160f3f2f3f2,0xdf34f24f1f2f3032,0x1722df712df61cb0,0xbf360f331660f78f,0x134f24f912df0e3c,0x2f5b160f812df13,0xf33ce1df1e35baaf,0x2df36fdfd61e3bc,0xf66f02ffcfab2e32,0xb1b5b61e31b2e302,0xaf5b0c2e31b365b5,0xe3aaf75f5ba32dfa,0xf8e362e3332df02f,0xdf3fd6fd63fd3328,0x8c8c033d9f0e3622,0x23f81e307cf0e300,0xf323f00702df8bbf,0x32e0ab33030212d,0xb32df008006b003,0x300c030301b00d7f,0x30532df00303030,0xe388f2e30303030,0x3ebf0083e30912df,0xb0df0bd1df330306,0x666e0df008c8c03c,0xcd1df7cacf0fe1df,0x2df802df6fdfd67c,0xdf412df7c5bf0090,0xe0ab7c52f0ab0312,0xf006001b008c08c2,0xc01b0096f0c32d,0x600606060600c01b,0x6e0df0732df632df,0x6fdfd66030603060,0xfc12df6af00812df,0x37e1df53f030b12d,0xffdfd4affd60fd66,0xcf9c0c0cc1f6604a,0xf607f9c69c0cf9cc,0x112df9c99f9cb02d,0xcc1f9cc2f66012df,0xfc1f0cc1f60cc1f0,0xc1fd32df0cc1f6c1,0x2df60c66c1f0c14f,0x532df032df698f33,0x1df66132df5cfb6f,0xdf6732df632df66e,0x8cf4e0c1e65af7d1,0xf0ded1df0ddcf0c,0xe02dfc8f0d64f0d4,0xdfbe0c0d25f6bf0d,0xfa32df40f4e0cd32,0xfb32df932df40fa8,0x32df40f3e0c7afc9,0xc81f4e0cfbf40fc]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 17 = stop_d_9.length := rfl
def stop_d_10:=[[w0,w3,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 17) (nx := stop_x_9) (decHints stop_P 66 [0xab8af0cab0cab81f,0x36fab97fabd3f8af,0xab69fab53fabfdab,0x1f0c81f1e0caba2f,0x81f81f0c81ffd0c8,0x52f81f15f0c81ffd,0xaffd8af0c8af0c0c,0xf0c46f8af0cfd0c8,0xffdb2ff4ffd8af8a,0x5ffd62f43f79fa7,0xc2ffd]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18446649885042487669
def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.not, [13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 9) (p2 := 13) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129520__k13

theorem PEqualNP.Outside.V_meta_129520__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446649885042487669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446649885042487669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129520__k13.upper, PEqualNP.Outside.V_meta_129520__k13.lower⟩
