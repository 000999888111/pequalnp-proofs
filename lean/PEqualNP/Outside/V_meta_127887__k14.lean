import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127887__k14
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
def w0:=0xf0f0f0f0f0f0f0f0
def w1:=0xcccccccccccccccc
def w2:=0xff00ff00ff00ff00
def w3:=0xaaaaaaaaaaaaaaaa
def w4:=0xffff0000ffff0000
def w5:=0xffffffff00000000
def w6:=0xf000f000f000f000
def w7:=0xfffffffff000f000
def w8:=0x5555000055550000
def w9:=0xffaaffaaffaaffaa
def w10:=0xffffffffff00ff00
def w11:=0xff000000ff000000
def w12:=0xf000f000f000f00
def w13:=0xfaaafaaafaaafaaa
def w14:=0xfff0fff0fff0fff0
def w15:=0xffff0000
def w16:=0xffaaffaaff00ff00
def w17:=0xf000f000f000f0
def w18:=0xff00ff00
def w19:=0xff000000ff0000
def w20:=0xaa00aa00aa00aa
def w21:=0x5555555500000000
def w22:=0xfcccfcccfcccfccc
def w23:=0xf0f0f000f0f0f0
def w24:=0xfafafafafafafafa
def w25:=0xf0f00000f0f00000
def w26:=0xccc0ccc0ccc0ccc
def w27:=0xf00ff000f00ff00
def w28:=0xfcfcfcfcfcfcfcfc
def w29:=0xffffffff55550000
def w30:=0xff00ff00000000
def w31:=0x5500550055005500
def w32:=0xaaaaaaaa00000000
def w33:=0xffffffffaaaaaaaa
def w34:=0xaaaaaaaa
def w35:=0xfffffffffaaafaaa
def w36:=0xaa00aa00aa00aa00
def w37:=0xff55ff55ff00ff00
def w38:=0xa0a0a0a0a0a0a0a
def w39:=0xff000000ffff0000
def w40:=0x5050505050505050
def w41:=0xffccffccffccffcc
def w42:=0xfffffffff0f0f0f0
def w43:=0xaaa0aaa0aaa0aaa
def w44:=0xff550000ff550000
def w45:=0xffaa0000ffaa0000
def w46:=0x3030303030303030
def w47:=0xeeeeeeeeeeeeeeee
def w48:=0xf0f0f0f0
def w49:=0xf0f00000f0f0000
def w50:=0xff00ff00ff00ff0
def w51:=0xffffffffff000000
def w52:=0xa0a0a0a0a0a0a0a0
def w53:=0xfff0fff00000000
def w54:=0xfaaafaaaf000f000
def w55:=0xff00ff00f000f000
def w56:=0x5555555550005000
def w57:=0xaaaa0000aaaa0000
def w58:=0xaaaaaaaaffffaaaa
def w59:=0xff00ff0000000000
def w60:=0xff00ff00ffffff00
def w61:=0xffff0000ff000000
def w62:=0xf0f0f0f0f000f000
def w63:=0x3300330033003300
def w64:=0xf000ff00f000ff00
def w65:=0xffaaffaaf000f000
def w66:=0xfa00fa00fa00fa
def w67:=0xc0c0c0c0c0c0c0c
def w68:=0xf0a0f0a0f0a0f0a
def w69:=0xf000f0f0f000f0f0
def w70:=0xaa00aaaaaaaaaa
def w71:=0xfaa0faa0faa0faa
def w72:=0xfff0fff0f000f00
def w73:=0xfa00fa00fa00fa00
def w74:=0xffaaaaaaffaaaaaa
def w75:=0xffaaffaaaaaaaaaa
def w76:=0xfc00fc00fc00fc
def w77:=0xf0c0f0c0f0c0f0c
def w78:=0x4444444444444444
def w79:=0xff55ff00ff55ff00
def w80:=0x2222222222222222
def w81:=0xc0c0c0c0c0c0c0c0
def w82:=0xff00ff000f000f00
def w83:=0xffaaffaafaaafaaa
def w84:=0xffaaffaa
def w85:=0xf0a0f0a0f000f00
def w86:=0x5555555555005500
def w87:=0xf0aaf0aaf0aaf0aa
def w88:=0xf5f50000f5f50000
def w89:=0xffffffffffaaffaa
def w90:=0xf0a0f0a0f000f000
def w91:=0xf0fff0fff000f000
def w92:=0xf5550000f5550000
def w93:=0xff00ff000000ff00
def w94:=0xff00ff00fff0fff0
def w95:=0xffffffff0f000f00
def w96:=0xff0000
def w97:=0xaaa0aaa
def w98:=0xff000000ff00
def w99:=0xf0f0f0f00000000
def w100:=0xf0f0f0f0f000f00
def w101:=0xdcdcdcdcdcdcdcdc
def w102:=0xeecceecceecceecc
def w103:=0xf0a0f0a0f0a0f0a0
def w104:=0xf555f555f000f000
def w105:=0xff00ff00ffaaffaa
def w106:=0xffaaff00ffaaff00
def w107:=0xffff000000000000
def w108:=0xffff0000f5550000
def w109:=0xffffffff0f00ff00
def w110:=0x55550000
def w111:=0xfaaafaaa
def w112:=0xcc00cc00cc00cc
def w113:=0xff00ff00f000f0
def w114:=0xff00ffff00ff00
def w115:=0x3232323232323232
def w116:=0x50f050f050f050f0
def w117:=0x5454545454545454
def w118:=0x55005500ff00ff00
def w119:=0x55550000ffff0000
def w120:=0x55aa55aa55aa55aa
def w121:=0xaaaa0000ffff0000
def w122:=0xaaff0000aaff0000
def w123:=0xaf00af00af00af00
def w124:=0xbabababababababa
def w125:=0xecececececececec
def w126:=0xf0000000ffff0000
def w127:=0xf0f0f0f000f000f0
def w128:=0xf0f30000f0f30000
def w129:=0xf0f50000f0f50000
def w130:=0xfafa0000fafa0000
def w131:=0xff030000ff030000
def w132:=0xff050000ff050000
def w133:=0xffaa0000ff000000
def w134:=0xffff000055550000
def w135:=0xffffff00ff00ff00
def w136:=0xffffffff00f000f0
def w137:=0xffffffff00ff0000
def w138:=0xffffffff55005500
def w139:=0xf000f000
def w140:=0x55000000550000
def w141:=0xf0fffff0f00ff00
def w142:=0x8888888888888888
def w143:=0xa0a0f0f0a0a0f0f0
def w144:=0xa0f0a0f0a0f0a0f0
def w145:=0xaa00ff00aa00ff00
def w146:=0xaaaaaaaaa000a000
def w147:=0xaaaaaaaaffaaffaa
def w148:=0xaafaaafaaafaaafa
def w149:=0xaaffaaaaaaffaaaa
def w150:=0xafaaafaa0f000f00
def w151:=0xafaaafaaafaaafaa
def w152:=0xbbaabbaabbaabbaa
def w153:=0xddccddccddccddcc
def w154:=0xf0f00000ffff0000
def w155:=0xf0f0f0f00000f0f0
def w156:=0xf5f0f5f0f5f0f5f0
def w157:=0xfafaaaaafafaaaaa
def w158:=0xff50ff50ff50ff50
def w159:=0xfffffffff0f00000
def w160:=0xf000f0
def w161:=0xfff0fff0
def w162:=0x50f0f000f0f0f0
def w163:=0xffffff00f0f0f0
def w164:=0x555055500000000
def w165:=0x1010101010101010
def w166:=0x1100110011001100
def w167:=0x3322332233223322
def w168:=0x5544554455445544
def w169:=0x5f55ff550f00ff00
def w170:=0x8a8a8a8a8a8a8a8a
def w171:=0xaaaaffffaa00ff00
def w172:=0xafaaffaa0f00ff00
def w173:=0xafaf0000afaf0000
def w174:=0xcececececececece
def w175:=0xcfcccfcccfcccfcc
def w176:=0xf0f0f0f000000000
def w177:=0xf0ff0000f0ff0000
def w178:=0xf500f500f500f500
def w179:=0xf555f000f555f000
def w180:=0xfaaa0000ffff0000
def w181:=0xfaaafaaa00000000
def w182:=0xfeeefeeefcccfccc
def w183:=0xfefefefefefefefe
def w184:=0xff0aff0aff0aff0a
def w185:=0xff0f0000ff0f0000
def w186:=0xffaaaaaaff000000
def w187:=0xffaaffaa0000ffaa
def w188:=0xffaaffaaaaaaffaa
def w189:=0xffccffccfcccfccc
def w190:=0xffeeffeeffeeffee
def w191:=0xfff0f0f0fff0f0f0
def w192:=0xffffff00ffffff00
def w193:=0xffffffff50505050
def w194:=0xfffffffff000f0f0
def w195:=0xf000f00
def w196:=0xfaa0faa
def w197:=0xfff0000
def w198:=0x55005500
def w199:=0xff000000
def w200:=0x4400440ccc0ccc
def w201:=0xaa00aa0aaa0aaa
def w202:=0xaaaaaa00aaaaaa
def w203:=0xf000f0f0f0f0f0
def w204:=0xffffff00000000
def w205:=0xffffff0000f000
def w206:=0xffffff0000ff00
def w207:=0x55500000fff0000
def w208:=0xa00ff000a00ff00
def w209:=0xf000f00ff000f00
def w210:=0xf000f00ffff0f00
def w211:=0xf00ff000000ff00
def w212:=0xf0affaa0f00ff00
def w213:=0xf0f0f0f0ff00ff0
def w214:=0xfff00000fff0000
def w215:=0xfffffff0f00ff00
def w216:=0x50505050f0f0f0f0
def w217:=0x5500000055000000
def w218:=0x5500ff005500ff00
def w219:=0x5550555055505550
def w220:=0x55ff000055ff0000
def w221:=0x5f000f005f000f00
def w222:=0x5f005f005f005f00
def w223:=0x5f550f005f550f00
def w224:=0x5f5f00005f5f0000
def w225:=0xa0aa00aaa0aa00aa
def w226:=0xa2a2a2a2a2a2a2a2
def w227:=0xa8a8a8a8a8a8a8a8
def w228:=0xaaaaaaaafaaafaaa
def w229:=0xaaaaaaaafafafafa
def w230:=0xafaaffaaafaaffaa
def w231:=0xafafafafaf00af00
def w232:=0xb0b0b0b0b0b0b0b0
def w233:=0xc0f0c0f0c0f0c0f0
def w234:=0xc4c4c4c4c4c4c4c4
def w235:=0xcc00cc00cc00cc00
def w236:=0xd0d0d0d0d0d0d0d0
def w237:=0xececfcfcececfcfc
def w238:=0xf0000000f0000000
def w239:=0xf000f000f0f0f000
def w240:=0xf000f000f0f0f0f0
def w241:=0xf000f000faaafaaa
def w242:=0xf000f000ff00ff00
def w243:=0xf000f000fffff000
def w244:=0xf050f000f050f000
def w245:=0xf050f050f050f050
def w246:=0xf0f0f0f0fff0fff0
def w247:=0xf0fa00aaf0fa00aa
def w248:=0xf0faf0faf0faf0fa
def w249:=0xf0fcf0fcf0fcf0fc
def w250:=0xf2f2f2f2f2f2f2f2
def w251:=0xf3f0f3f0f3f0f3f0
def w252:=0xfafafafafa00fa00
def w253:=0xfc00fc00fc00fc00
def w254:=0xff00ff00ff55ff00
def w255:=0xff0cff0cff0cff0c
def w256:=0xff555555ff000000
def w257:=0xff55ff55f000f000
def w258:=0xffa0ffa0ffa0ffa0
def w259:=0xffa0fff0ffa0fff0
def w260:=0xffaaffaaf0a0f0a0
def w261:=0xfff00000fff00000
def w262:=0xfff0ff00fff0ff00
def w263:=0xfff0ff00ffffff00
def w264:=0xfff0fff0ff00fff0
def w265:=0xfff5ff00fff5ff00
def w266:=0xffff000000ff0000
def w267:=0xffffffff55000000
def w268:=0xfffffffff0000000
def w269:=0xfffffffff0aaf0aa
def w270:=0xfffffffffa00fa00
def w271:=0xffffffffffaa0000
def w272:=0xfffffffffff0fff0
def w273:=0xfa00fa
def w274:=0xf00ff00
def w275:=0x50505050
def w276:=0xaa00ff00
def w277:=0xaf00af00
def w278:=0xf0f00000
def w279:=0xf0fff0f0
def w280:=0xfa00fa00
def w281:=0xfafafafa
def w282:=0xff0fff00
def w283:=0xff50ff50
def w284:=0xff55ff00
def w285:=0xfff0ff00
def w286:=0xcccc0000cccc
def w287:=0xf0f0f0f0f0f0
def w288:=0xff000f00ff00
def w289:=0xff00aa00ff00
def w290:=0xff00ff00ff00
def w291:=0xfff0fff0fff0
def w292:=0x32003200320032
def w293:=0x50005000500050
def w294:=0x54005400540054
def w295:=0xa0f0f000a0f0f0
def w296:=0xaa00aa00fa00fa
def w297:=0xaa00aa00ff00aa
def w298:=0xaa00aaaaaa00aa
def w299:=0xaf00aa00af00aa
def w300:=0xeeeeee00eeeeee
def w301:=0xf0000000f00000
def w302:=0xf000f000ff00f0
def w303:=0xf000f0fff0fff0
def w304:=0xf000f0ffff00f0
def w305:=0xf0f0f00000f0f0
def w306:=0xf500f000f500f0
def w307:=0xfa00aa00fa00aa
def w308:=0xfafafa00fafafa
def w309:=0xff0000f0fff0f0
def w310:=0xff0000ff000000
def w311:=0xff0000ffff0000
def w312:=0xff00ff000f0000
def w313:=0xff00ff00f00000
def w314:=0xff00ff0f000f00
def w315:=0xff00fff000f000
def w316:=0x302030203020302
def w317:=0x330033003300330
def w318:=0x500ff000500ff00
def w319:=0x504050405040504
def w320:=0xa0aaaaa0a0aaaaa
def w321:=0xaff0a0a0aff0a0a
def w322:=0xe0e0e0e0e0e0e0e
def w323:=0xf000f000f0f0f00
def w324:=0xf000f000fff0f00
def w325:=0xf000f005f550f00
def w326:=0xf000f00af00af00
def w327:=0xf000f00ff00ff00
def w328:=0xf050f000f050f00
def w329:=0xf050f050f000f00
def w330:=0xf0a0f000f0a0f00
def w331:=0xf0affaa0f0affaa
def w332:=0xf0f00000fff0000
def w333:=0xf0f0000ffff0000
def w334:=0xf0f0f000f000f00
def w335:=0xf0fffff00000000
def w336:=0xf550f000f550f00
def w337:=0xfff0f0f00ff0000
def w338:=0x2020202020202020
def w339:=0x2a2a2a2a2a2a2a2a
def w340:=0x3000300030003000
def w341:=0x3300ff003300ff00
def w342:=0x3333000033330000
def w343:=0x3333330033333300
def w344:=0x44cc44cc44cc44cc
def w345:=0x4c4c4c4c4c4c4c4c
def w346:=0x5000500050005000
def w347:=0x5050000050500000
def w348:=0x50505050ff50ff50
def w349:=0x50505050ffff5050
def w350:=0x5050f0f05050f0f0
def w351:=0x50ff505050ff5050
def w352:=0x55005500f5f0f5f0
def w353:=0x55005500ffff5500
def w354:=0x5500ff000000ff00
def w355:=0x5500ffaa5500ffaa
def w356:=0x55505550fff0fff0
def w357:=0x5550fff05550fff0
def w358:=0x55550000f5f5f0f0
def w359:=0x55550000ff55ff00
def w360:=0x5555555550505050
def w361:=0x555555555aaa5aaa
def w362:=0x55555555faaafaaa
def w363:=0x55aa000055aa0000
def w364:=0x55aa00aa55aa00aa
def w365:=0x55f055f055f055f0
def w366:=0x55f500f055f500f0
def w367:=0x55f555f500f000f0
def w368:=0x55ff555500ff0000
def w369:=0x5f005f000f000f00
def w370:=0x5f555f550f000f00
def w371:=0x88aa88aa88aa88aa
def w372:=0x8c8c8c8c8c8c8c8c
def w373:=0xa0a0a0a0f0f0f0f0
def w374:=0xa0aaa0aaa0aaa0aa
def w375:=0xa0ffa0a0a0ffa0a0
def w376:=0xaa00aa00af00af00
def w377:=0xaa00aa00fa00fa00
def w378:=0xaa00aa00ff00aa00
def w379:=0xaa00aa00ff00ff00
def w380:=0xaa00aaaaaa00aaaa
def w381:=0xaa00ff000000ff00
def w382:=0xaa0aaa0aaa0aaa0a
def w383:=0xaa88aa88aa88aa88
def w384:=0xaaa0aaa0fff0fff0
def w385:=0xaaa0fff0aaa0fff0
def w386:=0xaaaaffffa0a0f0f0
def w387:=0xaaf0aaf0aaf0aaf0
def w388:=0xaafa00f0aafa00f0
def w389:=0xaafaaafa00f000f0
def w390:=0xaafeaafeaafeaafe
def w391:=0xaaffaaaa00ff0000
def w392:=0xaaffaaffa0f0a0f0
def w393:=0xaeaeaeaeaeaeaeae
def w394:=0xaf000f00af000f00
def w395:=0xaf00aa00af00aa00
def w396:=0xaf00af000f000f00
def w397:=0xaf00ff00af00ff00
def w398:=0xafaa0f00afaa0f00
def w399:=0xafaeafaeafaeafae
def w400:=0xafafaaaaafafaaaa
def w401:=0xbbbbbb00bbbbbb00
def w402:=0xcccc0000cccc0000
def w403:=0xccfcccfcccfcccfc
def w404:=0xccfeccfeccfeccfe
def w405:=0xcf00cf00cf00cf00
def w406:=0xcfcecfcecfcecfce
def w407:=0xe0e0e0e0e0e0e0e0
def w408:=0xeaeaeaeaeaeaeaea
def w409:=0xee00ee00ee00ee00
def w410:=0xeeeeee00eeeeee00
def w411:=0xf000f000f0fff000
def w412:=0xf000f000f555f000
def w413:=0xf000f000ff00f000
def w414:=0xf050f050f000f000
def w415:=0xf055f000f055f000
def w416:=0xf0a0f000f0a0f000
def w417:=0xf0a0ffaaf000ff00
def w418:=0xf0aaf0faf0aaf0fa
def w419:=0xf0f00000f0000000
def w420:=0xf0f00000f0ff0000
def w421:=0xf0f00000fff0ff00
def w422:=0xf0f0f000f000f000
def w423:=0xf0f0f0f00ff00ff0
def w424:=0xf0f0f0f050505050
def w425:=0xf0f0f0f0f000f0f0
def w426:=0xf0f0f0f0f0a0f0a0
def w427:=0xf0f0f0f0ff00ff00
def w428:=0xf0f0f0f0fffff0f0
def w429:=0xf0f0fffff000ff00
def w430:=0xf0ff0000f0000000
def w431:=0xf0ff00ff00000000
def w432:=0xf0ff00fff0f00000
def w433:=0xf0fff0f000ff0000
def w434:=0xf0fff0f0f0fff0f0
def w435:=0xf0fff0fff000f0f0
def w436:=0xf100f100f100f100
def w437:=0xf222f222f222f222
def w438:=0xf300f300f300f300
def w439:=0xf4f4f4f4f4f4f4f4
def w440:=0xf500f000f500f000
def w441:=0xf5a0f5a0f5a0f5a0
def w442:=0xf5f05500f5f05500
def w443:=0xf5f55555f0f00000
def w444:=0xf5f5f0f0f5f5f0f0
def w445:=0xf8f8f8f8f8f8f8f8
def w446:=0xfa00aa00fa00aa00
def w447:=0xfa00fafafa00fafa
def w448:=0xfaaa0000faaa0000
def w449:=0xfaaaaaaafaaaaaaa
def w450:=0xfaaaf000faaaf000
def w451:=0xfaaafafaf000f0f0
def w452:=0xfaaaffaaf000ff00
def w453:=0xfaaaffaafaaaffaa
def w454:=0xfac8fac8fac8fac8
def w455:=0xfaf0aa00faf0aa00
def w456:=0xfaf0faf0faf0faf0
def w457:=0xfafaaaaaf0f00000
def w458:=0xfafafafa0000fafa
def w459:=0xfafafafa00fa00fa
def w460:=0xfafb0000fafb0000
def w461:=0xfca8fca8fca8fca8
def w462:=0xfcecfcecfcccfccc
def w463:=0xfcf0fcf0fcf0fcf0
def w464:=0xfcfd0000fcfd0000
def w465:=0xff000000fff0f0f0
def w466:=0xff000f000f000f00
def w467:=0xff00ff000f000000
def w468:=0xff00ff000f00ff00
def w469:=0xff00ff0055005500
def w470:=0xff00ff00aa00ff00
def w471:=0xff00ff00af00af00
def w472:=0xff00ff00f0000000
def w473:=0xff00ff00ff50ff50
def w474:=0xff00ff00fff0ff00
def w475:=0xff00fff0fff0fff0
def w476:=0xff00ffff00000000
def w477:=0xff00fffff000f0f0
def w478:=0xff0a0a0aff0a0a0a
def w479:=0xff0f0f0fff000000
def w480:=0xff0fff00ff0fff00
def w481:=0xff0fff0f00000000
def w482:=0xff0fff0fff00ff00
def w483:=0xff330000ff330000
def w484:=0xff444444ff444444
def w485:=0xff505050ff505050
def w486:=0xff50ff00ff50ff00
def w487:=0xff50ff50fff0fff0
def w488:=0xff50fff0ff50fff0
def w489:=0xff55ff00ffffff00
def w490:=0xff55ff55ff50ff50
def w491:=0xff88ff88ff88ff88
def w492:=0xffa0a0a0ffa0a0a0
def w493:=0xffa0ffa0fff0fff0
def w494:=0xffaaff00ffffff00
def w495:=0xffaaffaa0f0a0f0a
def w496:=0xffab0000ffab0000
def w497:=0xffccccccffcccccc
def w498:=0xffccff00ffccff00
def w499:=0xffcd0000ffcd0000
def w500:=0xfff0f0f0ff000000
def w501:=0xfff0f0f0fffff0f0
def w502:=0xfff0ff00f0f00000
def w503:=0xfff0fff00000fff0
def w504:=0xfff0fff000f000f0
def w505:=0xfff0fff0ff00ff00
def w506:=0xfff0fff0ff50ff50
def w507:=0xfff5f0f0fff5f0f0
def w508:=0xfffaff00fffaff00
def w509:=0xfffafffafffafffa
def w510:=0xfffcfffcfffcfffc
def w511:=0xffff00000f0f0000
def w512:=0xffff0000f0000000
def w513:=0xffff0000f0f00000
def w514:=0xffff00ccffff00cc
def w515:=0xffff00f000f000f0
def w516:=0xffff0f000f000f00
def w517:=0xffffaaaaffffaaaa
def w518:=0xffffccccffffcccc
def w519:=0xfffff000f000f000
def w520:=0xfffffaaaf555f000
def w521:=0xffffff00ff55ff00
def w522:=0xffffff00fff0ff00
def w523:=0xffffffff00f00000
def w524:=0xffffffff00f0f0f0
def w525:=0xffffffff00fa00fa
def w526:=0xffffffff0f0f0000
def w527:=0xffffffff50005000
def w528:=0xffffffffa0a0f0f0
def w529:=0xffffffffa0f0a0f0
def w530:=0xffffffffaa00ff00
def w531:=0xffffffffaaff0000
def w532:=0xffffffffaf00af00
def w533:=0xfffffffff000ff00
def w534:=0xfffffffff0a0f0a0
def w535:=0xfffffffff0ff0000
def w536:=0xfffffffffafa0000
def w537:=0xffffffffff50ff50
def w538:=0xffffffffff55ff00
def w539:=0xfffffffffff00000
def w540:=0xfffffffffff0ff00

def s0_T : Nat := 13744632839234567870
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,128]
def s0_QM : List Nat := [1,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w78,w24],[w40,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w78,w3,w0],[w40,w3,w1],[w3,w1,w24],[w3,w47,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 4 [0x1010]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x1203]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1:=[[w1,w407],[w101,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2:=[[w80,w1,w0],[w40,w1,w0],[w52,w1,w0],[w1,w47,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [1]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x1203]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 1880844493789993498
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16]
def s3_QM : List Nat := [1,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1:=[[w3,w232],[w408,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2:=[[w46,w3,w0],[w78,w3,w0],[w3,w81,w0],[w3,w47,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [531]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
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
def s4_d_3:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 7957419012188434030
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64]
def s5_QM : List Nat := [1,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1:=[[w226,w1],[w3,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2:=[[w38,w3,w1],[w67,w3,w1],[w52,w3,w1],[w3,w81,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [1]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x1302]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 9114861777597660798
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64]
def s6_QM : List Nat := [1,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,6,1,2,4,5,7,8,9,10,11,12,13,14]]
def s6_d_2:=[[w142,w47,w0],[w170,w1,w0],[w372,w3,w0],[w52,w1,w24],[w226,w1,w0],[w3,w232,w1],[w3,w81,w28],[w3,w234,w0],[w3,w1,w236],[w3,w1,w250],[w3,w1,w439],[w3,w174,w0],[w3,w101,w0],[w393,w1,w0],[w124,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 15 = s6_d_2.length := rfl
def s6_d_3:=[[w38,w3,w1,w0],[w67,w3,w1,w0],[w80,w3,w1,w0],[w46,w3,w1,w0],[w78,w3,w1,w0],[w40,w3,w1,w0],[w142,w3,w1,w0],[w52,w3,w1,w0],[w3,w81,w1,w0],[w3,w1,w47,w0],[w3,w1,w0,w24],[w3,w1,w0,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 15) (nx := s6_x_2) (decHints s6_P 18 [0x41b6a33b8952b70b,0x210210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 12 = s6_d_3.length := rfl
def s6_d_4:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 12) (nx := s6_x_3) (decHints s6_P 12 [0x130b860a75492]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 10995706271387654296
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,128]
def s7_QM : List Nat := [1,2,4,32,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1:=[[w115,w3],[w117,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2:=[[w46,w3,w1],[w40,w3,w1],[w3,w1,w24],[w3,w1,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [16]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [786]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 2893606913523066920
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32]
def s8_QM : List Nat := [1,2,4,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1:=[[w38,w80],[w142,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2:=[[w38,w3,w1],[w80,w3,w0],[w142,w3,w0],[w52,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 4 [0x1100]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [786]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 434041037028460038
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4]
def s9_QM : List Nat := [1,8,16,32,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1:=[[w38,w67],[w24,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2:=[[w38,w1,w0],[w67,w3,w0],[w3,w0,w28],[w1,w0,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 4 [0x1100]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x1203]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 3327647950551526958
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32]
def s10_QM : List Nat := [1,16,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_2:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 7668058320836127338
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64]
def s11_QM : List Nat := [1,4,16,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3,4]]
def s11_d_1:=[[w3,w81]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2:=[[w67,w3,w1],[w46,w3,w0],[w3,w81],[w3,w81,w1],[w3,w81,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 2 [0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 5 = s11_d_2.length := rfl
def s11_d_3:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 5) (nx := s11_x_2) (decHints s11_P 5 [0x10243]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 4485090715960753726
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32]
def s12_QM : List Nat := [1,64,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 5 3 8 4681 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1:=[[w1,w250],[w174,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2:=[[w38,w1,w0],[w80,w1,w0],[w1,w47,w0],[w1,w0,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [1]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3:=[[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [786]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 12310777428973234904
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,64,128,512,2048,8192,32768]
def s13_QM : List Nat := [1,2,4,32,256,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x5e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 1074687859516641002
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64,128,512,1024,2048]
def s14_QM : List Nat := [1,4,16,256,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 10085965265112697848
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s15_B s10_B s10_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,3,[0,3,1],false),(18374966859414961920,3,[2,1,0],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(0,[(0,1,2)]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(3,1,2)]),(0,[(0,1,2),(1,3,0)]),(0,[(2,1,0),(3,3,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,64,128,256,512,2048,32768]
def s15_QM : List Nat := [1,2,4,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 10 10 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,10,11,4,5,6,7,8,9,12,13,14]]
def s15_d_3:=[[w3,w1,w0,w438],[w3,w1,w463,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0xa0b]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4:=[[w67,w3,w1,w0,w2],[w12,w3,w1,w0,w2],[w63,w3,w1,w0,w2],[w3,w235,w1,w0,w2],[w3,w1,w0,w28,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 13 [0x3071569031842]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 5 = s15_d_4.length := rfl
def s15_d_5:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 5) (nx := s15_x_4) (decHints s15_P 17 [0x222b143b15e032e0,0x51211b]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 18368774315436605162
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6,7,9,10,11,12,13,14,15],[0,2,4,8])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s16_QM : List Nat := [1,4,16,256]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 15 12 4 16 18764998447377 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [992]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 863015447165537274
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,256,512,2048]
def s17_QM : List Nat := [1,4,1024,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x5e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 4539134736135503614
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s18_QM : List Nat := [1,256,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 12 4 16 18764998447377 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x5e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 3092331279373970154
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s19_B s10_B s10_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s19_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 1079191527864536826
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s20_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x5e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 11022728281475029240
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,6,7,11,12,15],[0,1,2,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,64,128,2048,4096,32768]
def s21_QM : List Nat := [1,2,4,256,512,1024,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 3237011625050123500
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s5_B s5_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s22_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x5e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 4534068109244120812
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s23_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s23_B s12_B s12_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(6148914691236517205,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(4,[]),(0,[(0,1,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(4,[(2,0,1)]),(3,[(2,0,1),(1,3,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,7,9,10,11,12,13],[0,1,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,64,128,512,1024,2048,4096,8192]
def s23_QM : List Nat := [1,2,16,256,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 10 10 63 10 6 64 18300341342965825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3,4,5,12,6,10,11,13,14,7,8,9,15],[16,17]]
def s23_d_3:=[[w1,w0,w437,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [59]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
def s23_d_4:=[[w43,w1,w6,w0,w2],[w80,w1,w6,w0,w2],[w340,w3,w1,w0,w2],[w46,w3,w1,w6,w2],[w63,w3,w1,w6,w0],[w3,w233,w1,w0,w2],[w3,w1,w405,w0,w2],[w3,w1,w0,w22,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 1) (nx := s23_x_3) (decHints s23_P 13 [0x213040217281b1]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 8 = s23_d_4.length := rfl
def s23_d_5:=[[w80,w1,w0,w2],[w46,w3,w1,w0,w2],[w63,w3,w1,w0,w2],[w3,w1,w6,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 8) (nx := s23_x_4) (decHints s23_P 73 [0x1272b795e05e2010,0x30e05b4460e0321,0xe04b3360421123a0,0x28215129540b0042,0x40b4a3606b045351,0x343e3]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 4 = s23_d_5.length := rfl
def s23_d_6:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 4) (nx := s23_x_5) (decHints s23_P 19 [0x4090305e1080e10,0x343a6]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 169450521589580378
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s24_B s9_B s9_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,1,2)]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(3,1,2)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(1,[(2,0,2)]),(1,[(2,1,2)]),(0,[(0,2,1),(1,0,3)]),(0,[(3,0,1),(3,3,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,64,512]
def s24_QM : List Nat := [1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,13,12,14,15,16,17,18,19,20,2,3,4,5,6],[7,8,9,10,11,21,22,23]]
def s24_d_3:=[[w66,w3,w1,w0],[w38,w40,w1,w2],[w43,w1,w0,w2],[w222,w3,w1,w0],[w144,w3,w1,w2],[w3,w1,w0,w73],[w3,w1,w0,w258],[w3,w1,w156,w2],[w1,w0,w13,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x8b9b]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 9 = s24_d_3.length := rfl
def s24_d_4:=[[w20,w3,w1,w0,w2],[w17,w3,w1,w0,w2],[w38,w3,w1,w0,w2],[w12,w3,w1,w0,w2],[w40,w3,w1,w0,w2],[w31,w3,w1,w0,w2],[w52,w3,w1,w0,w2],[w36,w3,w1,w0,w2],[w3,w1,w6,w0,w2],[w3,w1,w0,w24,w2],[w3,w1,w0,w2,w9],[w3,w1,w0,w2,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 9) (nx := s24_x_3) (decHints s24_P 42 [0x1102103b7b016b01,0x4a1058012b690120,0x5b101b4b37100b01,16]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 12 = s24_d_4.length := rfl
def s24_d_5:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 12) (nx := s24_x_4) (decHints s24_P 22 [0x73bb964ab8011e0,0x52cba15e010]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 1925318218725464760
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[2,0,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[3,1,0],true),(71777214294589695,3,[0,2,1],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(4,[]),(3,[]),(1,[(0,1,2)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(2,[(3,1,2)]),(0,[(2,0,2)]),(1,[(2,1,2)]),(2,[(1,0,1)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,16,32,128,512,2048,4096]
def s25_QM : List Nat := [1,2,4,64,256,1024,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 12 12 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,3,2,5,4,6,12,13,14,17,8,15,16,18,19],[20,21,7,10,11,22,28,34,42,9,23,24,25,26,27,29],[30,31,32,33,35,36,37,38,39,40,41,43,44,45,46]]
def s25_d_3:=[[w116,w3,w102,w0],[w170,w36,w1,w0],[w227,w36,w1,w0],[w36,w383,w102,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [4]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 4 = s25_d_3.length := rfl
def s25_d_4:=[[w20,w46,w3,w1,w0],[w20,w3,w1,w0,w28],[w38,w46,w3,w1,w2],[w43,w3,w1,w0,w2],[w12,w46,w3,w1,w2],[w338,w3,w1,w0,w2],[w80,w46,w3,w0,w2],[w46,w52,w3,w1,w2],[w46,w36,w3,w1,w0],[w46,w3,w1,w6,w2],[w344,w36,w3,w0],[w345,w52,w3,w0,w2],[w116,w36,w3,w1,w0],[w116,w3,w1,w0,w2],[w371,w3,w1,w0,w2],[w170,w3,w1,w0,w2],[w52,w3,w1,w28,w2],[w52,w3,w125,w0,w2],[w374,w3,w1,w0,w2],[w227,w3,w1,w0,w2],[w36,w3,w1,w102,w0],[w36,w3,w1,w0,w456],[w36,w3,w1,w0,w28],[w36,w3,w102,w0],[w3,w233,w1,w0,w2],[w3,w1,w174,w0,w2],[w3,w1,w175,w0,w2],[w3,w1,w236,w0,w2],[w3,w1,w125,w0,w2],[w3,w1,w102,w0,w2],[w3,w1,w6,w28,w2],[w3,w1,w0,w22,w2],[w3,w175,w0,w2],[w3,w125,w0,w2],[w3,w102,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 4) (nx := s25_x_3) (decHints s25_P 62 [0xe4240b1480e06320,0x962033820076eb21,0x72427b20942010e4,0x9b66520b2041441b,0x9b2427b24]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 35 = s25_d_4.length := rfl
def s25_d_5:=[[w20,w3,w1,w0],[w38,w3,w1,w0,w2],[w12,w3,w1,w0,w2],[w80,w3,w1,w0,w2],[w46,w3,w1,w0,w2],[w63,w3,w1,w0,w2],[w52,w3,w1,w0,w2],[w36,w3,w1,w0],[w36,w3,w1,w0,w2],[w3,w1,w6,w0,w2],[w3,w1,w0,w28,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 35) (nx := s25_x_4) (decHints s25_P 228 [0x578b88b5e05e1010,0x2e0521120035bc30,0x3221dcc235c00295,0x30e122b51212113,0x32e032112dc55a0e,0x321120e353c00a3b,0xb30b335375b94b3b,0x3ac252112c0022b6,0xec4c305120e13121,0x50021120033fba2d,0x29c7c20104bbb0e0,0xb45e0400c28c2ab4,0x33223dfc23015b4c,0x120111e04001c252,0xd31201b02211221,0x621e1211216bdb23,0x50e38cb0506c5bb3,0x21125db3353]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 11 = s25_d_5.length := rfl
def s25_d_6:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 11) (nx := s25_x_5) (decHints s25_P 26 [0x104b5b0803b01b03,0x116ba1132b3ab307,9]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 1152376138517843966
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s26_B s12_B s12_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s26_QM : List Nat := [1,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0xae0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 16999659137676274666
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,6,7,8,9,11,13,14,15],[0,2,4,10,12])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,32,64,128,256,512,2048,8192,16384,32768]
def s27_QM : List Nat := [1,4,16,1024,4096]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x7e0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 3381691970726276846
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s28_B s10_B s10_L (by decide +kernel)
def s28_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s28_QM : List Nat := [1,16,256,4096,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 4466513084025683452
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s29_B s6_B s6_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,4,5,6,7,8,10,11,12,13],[0,1,9,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,16,32,64,128,256,1024,2048,4096,8192]
def s29_QM : List Nat := [1,2,512,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0xcfe0]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 542692035921446792
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s30_B s3_B s3_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,128,256,512,1024]
def s30_QM : List Nat := [1,2,4,16,32,64,2048,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x4e0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 11004713608083445944
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s31_B s1_B s1_L (by decide +kernel)
def s31_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,16,32,128,2048,4096,32768]
def s31_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x5e0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 12316407014408104684
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s32_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := []
def s32_d_3:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 461063047115834982
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s33_B s9_B s9_L (by decide +kernel)
def s33_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,32,64,512,1024]
def s33_QM : List Nat := [1,8,16,128,256,2048,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [736]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 1080317444951510782
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s34_B s10_B s10_L (by decide +kernel)
def s34_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s34_QM : List Nat := [1,256,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_3:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 9914825867892656536
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s35_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s35_B s12_B s12_L (by decide +kernel)
def s35_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(3689348814741910323,4,[2,3,0],false),(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[3,1,0],true),(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[2,1,0],true)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(4,[]),(3,[]),(5,[]),(0,[(1,0,2)]),(0,[(1,1,2)]),(0,[(2,0,2)]),(0,[(2,1,2)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(1,[(2,0,2)]),(1,[(2,1,2)]),(0,[(1,1,2),(1,0,2)]),(0,[(2,0,2),(2,1,2)]),(1,[(1,1,2),(1,0,2)]),(1,[(2,0,2),(2,1,2)]),(2,[(1,0,2)]),(2,[(1,1,2)]),(4,[(1,0,2)]),(4,[(1,1,2)]),(2,[(3,0,2)]),(2,[(3,1,2)]),(4,[(3,0,2)]),(4,[(3,1,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(5,[(2,0,1)]),(5,[(2,0,2)]),(2,[(1,0,2),(3,1,3)]),(2,[(1,1,2),(3,0,3)]),(3,[(3,1,0),(1,3,2)]),(3,[(3,2,0),(1,3,1)]),(4,[(1,0,2),(3,1,3)]),(4,[(1,1,2),(3,0,3)]),(5,[(3,1,0),(1,3,2)]),(5,[(3,2,0),(1,3,1)]),(3,[(1,0,1)]),(3,[(1,0,2)]),(5,[(1,0,1)]),(5,[(1,0,2)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,4,7,8,11,15],[0,1,2,5,6,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,16,128,256,2048,32768]
def s35_QM : List Nat := [1,2,4,32,64,512,1024,4096,8192,16384]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 42 42 1023 6 10 1024 1127000493261825 1152921504606846975 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,44,45,42,43,47,48,50,18,19,20,21,46,49,52],[22,23,24,25,51,53,26,27,28,29,30,31,32,33,34,35],[36,37,60,61,38,39,40,41,54,55,56,57,58,59]]
def s35_d_2:=[[w115,w152],[w167,w124],[w117,w153],[w168,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_2 : LevelN true s35_T 2 s35_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 1) rfl rfl (by decide +kernel)
def s35_x_2 := toC16 s35_d_2
theorem s35_n_2 : 4 = s35_d_2.length := rfl
def s35_d_3:=[[w165,w166,w3,w1],[w165,w3,w1,w190],[w166,w3,w1,w183],[w46,w167,w3],[w115,w63,w3],[w40,w168,w1],[w117,w31,w1],[w3,w1,w183,w190],[w3,w101,w41],[w3,w153,w28],[w124,w1,w9],[w152,w1,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 4) (nx := s35_x_2) (decHints s35_P 45 [0x6b3b5b4b6b3b5b4b,0x4b3d4b4bab4bfc4b,0x6b6b8b6b0d4b4b9b,0x6d1e3b6b6b7b6b4d,0x5d0e5b7b2d0e3b8b,0x9b1d0e5bab]) s35_cfg s35_l_2 s35_n_2 rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 12 = s35_d_3.length := rfl
def s35_d_4:=[[w165,w3,w1,w47,w2],[w166,w3,w1,w47,w0],[w46,w31,w3,w1],[w46,w3,w1,w9],[w115,w3,w1,w2],[w63,w40,w3,w1],[w63,w3,w1,w24],[w167,w3,w1,w0],[w40,w3,w1,w41],[w117,w3,w1,w2],[w31,w3,w1,w28],[w168,w3,w1,w0],[w3,w124,w1,w2],[w3,w152,w1,w0],[w3,w1,w101,w2],[w3,w1,w153,w0],[w3,w1,w47,w0,w190],[w3,w1,w47,w183,w2],[w3,w1,w24,w41],[w3,w1,w28,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 12) (nx := s35_x_3) (decHints s35_P 201 [0xb7b9570b9bab846a,0x8eb2b2b88c65c889,0xdc0e0b8c86eb884c,0x2c3d0ea1e844228b,0xc90c1b1b96c77c99,0x2cbc0ea6c970c99a,0xb8bfc0e0b1e95533,0xc0e71b1bdb1bfb7f,0xd1e61b22447c9bbe,0x9c2b1c61c1b1bcb4,0x555c8cbcc0e62b2b,0x22b2bbb0d1e72b33,0x33aa44884c5d88a2,0xb0b5599ac1d990b,0x1bdb6d1b22664466,0x9c2d2b337755771b,0x1b63ab3c92b72b2b,0xc9aa77fb77b3c28,0xb0beb81c0e6]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 20 = s35_d_4.length := rfl
def s35_d_5:=[[w46,w3,w1,w2],[w63,w3,w1,w0],[w40,w3,w1,w2],[w31,w3,w1,w0],[w3,w1,w47,w0,w2],[w3,w1,w0,w9],[w3,w1,w0,w41],[w3,w1,w24,w2],[w3,w1,w28,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 20) (nx := s35_x_4) (decHints s35_P 159 [0x1e11e21210e2dd22,0xd333e17b8c88bdc8,0xbc91e11e31310e3e,0xd220203e1bb6c9cb,0xc1bdbec1b7e04e2f,0xe04e300f33030bb7,0x1e07b5c2b4ccc2b7,0xe420f21e13e0101,0x33ab0e510f3229b,0x58beb0b8dad0b39e,0x77d9d71e11e53c2e,0x1e535e1ac2e5dbfb,0xdcda2c2e43e023e0,0xc2e41e11e4cb0ca7,0xe12114c1c68dbd69,0x1e43]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 9 = s35_d_5.length := rfl
def s35_d_6:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 9) (nx := s35_x_5) (decHints s35_P 32 [0xb507b203c40102c0,0xb519b21db418b30b,0x3242ab31c]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T : Nat := 16918030148870662856
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s36_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := []
def s36_d_3:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 718335101489383928
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s37_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s37_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s37_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s37_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s37_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s37_B s10_B s10_L (by decide +kernel)
def s37_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[2,0,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[2,1,0],true),(12297829382473034410,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_5
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(4,[]),(5,[]),(3,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(1,[(1,0,1)]),(1,[(3,0,1)]),(3,[(1,0,1)]),(3,[(1,0,2)]),(0,[(0,1,2)]),(2,[(3,0,2)]),(2,[(3,1,2)]),(3,[(3,0,1)]),(3,[(3,0,2)]),(0,[(2,1,0),(3,3,2)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[3,4,5,6,7,8,11],[0,1,2,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [8,16,32,64,128,256,2048]
def s37_QM : List Nat := [1,2,4,512,1024,4096,8192,16384,32768]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 18 18 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,1,2,3,4,5,19,18,20,6,7,8,22,24,9,10],[11,21,23,25,26,27,12,13,14,15,16,17,28,29,30,31]]
def s37_d_3:=[[w3,w1,w0,w436],[w3,w156,w28,w2],[w1,w251,w24,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 1 [12]) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 3 = s37_d_3.length := rfl
def s37_d_4:=[[w38,w63,w1,w0,w2],[w67,w31,w3,w0,w2],[w322,w3,w1,w0,w2],[w115,w1,w0,w24,w2],[w63,w1,w0,w24,w2],[w117,w3,w0,w28,w2],[w31,w3,w0,w28,w2],[w3,w1,w409,w0,w2],[w3,w1,w0,w251,w2],[w3,w1,w0,w156,w2],[w3,w1,w0,w73,w2],[w3,w1,w0,w253,w2],[w3,w0,w253,w28,w2],[w1,w0,w73,w24,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 3) (nx := s37_x_3) (decHints s37_P 22 [0x48bb060843a7500,0x16032]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 14 = s37_d_4.length := rfl
def s37_d_5:=[[w38,w1,w0,w2],[w67,w3,w0,w2],[w12,w3,w1,w0,w2],[w63,w3,w1,w0,w2],[w31,w3,w1,w0,w2],[w3,w1,w47,w0,w2],[w3,w1,w0,w24,w2],[w3,w1,w0,w28,w2],[w3,w0,w28,w2],[w1,w0,w24,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 14) (nx := s37_x_4) (decHints s37_P 200 [0xfb3b3e03e10101e1,0x3e20201e21e073b,0x4213311e06aeba3e,0x2413310055e0524,0x2422471b40e2049b,0x103ab02342135db2,0x15cb62b11311330e,0xb0830240e132121e,0xe01010031313538,0x531c104232003131,0x2020031310024423,0xe04542c2042420e0,0x2002b94b97b4493,0xb330b3e044b43c1e,0xc1e01001b0b5b0b6,0x35b34]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 10 = s37_d_5.length := rfl
def s37_d_6:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 10) (nx := s37_x_5) (decHints s37_P 28 [0x151071ab2b0217b1,0x6b2520629b8b01b,0x805]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T : Nat := 2947650933697816808
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s38_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s38_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s38_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s38_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s38_B s10_B s10_L (by decide +kernel)
def s38_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[3,5,6,7,11,13],[0,1,2,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [8,32,64,128,2048,8192]
def s38_QM : List Nat := [1,2,4,16,256,512,1024,4096,16384,32768]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0,1,2,3,5,4]]
def s38_d_3:=[[w339,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3 := toC16 s38_d_3
theorem s38_n_3 : 1 = s38_d_3.length := rfl
def s38_d_4:=[[w3,w81,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 1) (nx := s38_x_3) (decHints s38_P 5 [0x32041]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 1 = s38_d_4.length := rfl
def s38_d_5:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 1) (nx := s38_x_4) (decHints s38_P 15 [0xe021e035341e05e1,34]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 6 := lowSearch s38_B s38_l_5 (by decide +kernel)

def s39_T : Nat := 12303458967907904190
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s39_B s9_B s9_L (by decide +kernel)
def s39_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,2,3,4,5,7,9,11,13,15],[0,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [2,4,8,16,32,128,512,2048,8192,32768]
def s39_QM : List Nat := [1,64,256,1024,4096,16384]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [0x7e0]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 16927037485566454504
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s40_B s4_B s4_L (by decide +kernel)
def s40_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s40_QM : List Nat := [1,2,4,16,256,1024,4096]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_4:=[[w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [992]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 5 := lowSearch s40_B s40_l_4 (by decide +kernel)

def s41_T : Nat := 16921689289209014976
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (14757395258967641292,5,[2,0,3,4],false) := mkSlice (w := 2) s41_B s27_B s27_L (by decide +kernel)
def s41_Z : List SliceD := [(14757395258967641292,5,[2,0,3,4],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[6,7,9,11,13,14,15,16,18,20,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,12,17,19,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [64,128,512,2048,8192,16384,32768,65536,262144,1048576,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s41_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,131072,524288,2097152,16777216,67108864,268435456]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_5:=[[w3,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0x6e0]) s41_cfg (LevelN_nil true s41_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 6 := lowSearch s41_B s41_l_5 (by decide +kernel)

def s42_T : Nat := 67553917116874734
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s42_B s17_B s17_L (by decide +kernel)
def s42_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23],[0,4,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [2,4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,4194304,8388608]
def s42_QM : List Nat := [1,16,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_5:=[[w3,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [0xee0]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 6 := lowSearch s42_B s42_l_5 (by decide +kernel)

def s43_T : Nat := 18368771970384461000
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (281470681808895,5,[1,2,3,0],false) := mkSlice (w := 0) s43_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_1 : SliceProp true s43_R s43_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s43_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_2 : SliceProp true s43_R s43_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s43_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_3 : SliceProp true s43_R s43_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s43_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_4 : SliceProp true s43_R s43_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s43_B s36_B s36_L (by decide +kernel)
def s43_Z : List SliceD := [(281470681808895,5,[1,2,3,0],false),(18446462603027742720,5,[0,1,2,3],false),(93823560602965,4,[1,2,3],false),(1085102592571150095,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_4
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(4,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[3,6,7,10,11,12,13,14,15,17,19,21,22,23,25,26,27,28,29,30,31],[0,1,2,4,5,8,9,16,18,20,24])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [8,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s43_QM : List Nat := [1,2,4,16,32,256,512,65536,262144,1048576,16777216]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 5 5 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0,1,2,4,3,5,6,7,8,9]]
def s43_d_4:=[[w76,w3,w1,w0,w4],[w77,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_4 : LevelN true s43_T 4 s43_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 0 []) s43_cfg (LevelN_nil true s43_T 3) rfl rfl (by decide +kernel)
def s43_x_4 := toC16 s43_d_4
theorem s43_n_4 : 2 = s43_d_4.length := rfl
def s43_d_5:=[[w112,w3,w1,w0,w2,w4],[w67,w3,w1,w0,w2,w4],[w3,w1,w0,w28,w2,w4],[w3,w1,w0,w2,w41,w4],[w3,w1,w0,w2,w14,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_5 : LevelN true s43_T 5 s43_d_5 := levelStep_fast (nl := 2) (nx := s43_x_4) (decHints s43_P 9 [0x262530404]) s43_cfg s43_l_4 s43_n_4 rfl (by decide +kernel)
def s43_x_5 := toC16 s43_d_5
theorem s43_n_5 : 5 = s43_d_5.length := rfl
def s43_d_6:=[[w3,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := levelStep_fast (nl := 5) (nx := s43_x_5) (decHints s43_P 25 [0x35832672011e09e1,0x5e032920e0400]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 7 := lowSearch s43_B s43_l_6 (by decide +kernel)

def s44_T : Nat := 16923941123382962888
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (18446462603027742720,6,[3,2,0,1],true) := mkSlice (w := 16) s44_B s24_B s24_L (by decide +kernel)
def s44_Z : List SliceD := [(18446462603027742720,6,[3,2,0,1],true)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[3,6,7,9,11,13,14,15,16,18,19,20,22,23,25,27,29,30,31],[0,1,2,4,5,8,10,12,17,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [8,64,128,512,2048,8192,16384,32768,65536,262144,524288,1048576,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s44_QM : List Nat := [1,2,4,16,32,256,1024,4096,131072,2097152,16777216,67108864,268435456]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0]]
def s44_d_6:=[[w3,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_l_6 : LevelN true s44_T 6 s44_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 2 [0x1efe0]) s44_cfg (LevelN_nil true s44_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 7 := lowSearch s44_B s44_l_6 (by decide +kernel)

def s45_T : Nat := 1079455410655264506
def s45_R : List Nat := [0,1,2,3,4]
def s45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s45_B s22_B s22_L (by decide +kernel)
def s45_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  unfold s45_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_0
  exact absurd hs (by simp)
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27],[0,2,8,16,18,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s45_QM : List Nat := [1,4,256,65536,262144,16777216,268435456,536870912,1073741824,2147483648]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[0]]
def s45_d_5:=[[w3,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s45_l_5 : LevelN true s45_T 5 s45_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 2 [0x9e0]) s45_cfg (LevelN_nil true s45_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 6 := lowSearch s45_B s45_l_5 (by decide +kernel)

def s46_T : Nat := 1151232620654886904
def s46_R : List Nat := [0,1,2,3,4]
def s46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (18446462603027742720,7,[2,3,0,1],true) := mkSlice (w := 16) s46_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_1 : SliceProp true s46_R s46_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s46_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_2 : SliceProp true s46_R s46_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s46_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_3 : SliceProp true s46_R s46_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s46_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_4 : SliceProp true s46_R s46_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s46_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_5 : SliceProp true s46_R s46_T (1229782938247303441,5,[2,3,4],false) := mkSlice (w := 0) s46_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_6 : SliceProp true s46_R s46_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s46_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_7 : SliceProp true s46_R s46_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s46_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_8 : SliceProp true s46_R s46_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s46_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_9 : SliceProp true s46_R s46_T (6148820867675914240,4,[2,3,1],true) := mkSlice (w := 16) s46_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_10 : SliceProp true s46_R s46_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s46_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_11 : SliceProp true s46_R s46_T (3689292520605548544,4,[2,3,0],true) := mkSlice (w := 16) s46_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_12 : SliceProp true s46_R s46_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s46_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_13 : SliceProp true s46_R s46_T (1085086035472220160,4,[0,1,3],true) := mkSlice (w := 16) s46_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_14 : SliceProp true s46_R s46_T (71776119077928960,4,[0,1,2],true) := mkSlice (w := 16) s46_B s9_B s9_L (by decide +kernel)
def s46_Z : List SliceD := [(18446462603027742720,7,[2,3,0,1],true),(6148914691236517205,6,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(1229782938247303441,5,[2,3,4],false),(2459565876494606882,4,[2,3,4],false),(4919131752989213764,4,[2,3,4],false),(4222189076152335,4,[0,1,4],false),(6148820867675914240,4,[2,3,1],true),(12297641735351828480,4,[1,2,3],false),(3689292520605548544,4,[2,3,0],true),(14757170082422194176,4,[0,2,3],false),(1085086035472220160,4,[0,1,3],true),(71776119077928960,4,[0,1,2],true)]
set_option maxHeartbeats 0 in
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_14
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(5,[]),(3,[]),(4,[]),(6,[]),(7,[]),(10,[]),(12,[]),(13,[]),(0,[]),(14,[]),(8,[(3,0,2)]),(8,[(3,1,2)]),(9,[]),(11,[]),(6,[(0,0,2)]),(6,[(0,1,2)]),(7,[(0,0,2)]),(7,[(0,1,2)]),(0,[(1,0,2)]),(0,[(1,0,3)]),(0,[(1,1,2)]),(0,[(1,1,3)]),(0,[(1,0,1)]),(0,[(1,2,0),(2,4,1)]),(0,[(1,2,1),(3,0,4)]),(0,[(1,3,0),(2,4,1)]),(0,[(1,3,1),(3,0,4)]),(10,[(1,0,1)]),(10,[(1,0,2)]),(0,[(1,1,2),(1,0,3)]),(0,[(1,1,3),(1,0,2)]),(0,[(2,2,0),(1,4,1)]),(0,[(2,2,1),(1,4,0)]),(0,[(2,3,0),(1,4,1)]),(0,[(2,3,1),(1,4,0)]),(0,[(3,0,2)]),(0,[(3,0,3)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(0,[(1,1,2),(3,0,3)]),(0,[(1,1,3),(3,0,2)]),(0,[(3,1,2),(1,0,3)]),(0,[(3,1,3),(1,0,2)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(9,[(1,0,2)]),(9,[(1,1,2)]),(11,[(1,0,2)]),(11,[(1,1,2)]),(1,[(1,1,2),(0,1,2)]),(1,[(2,1,2),(3,4,3)]),(1,[(3,1,2),(3,4,3)]),(0,[(1,2,0),(2,3,1),(1,5,0)]),(0,[(1,2,1),(2,3,0),(1,5,1)]),(0,[(2,2,0),(1,4,1),(1,3,1)]),(0,[(2,2,1),(1,4,0),(1,3,0)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(5,[(0,0,1)]),(5,[(1,0,1)]),(5,[(2,0,1)]),(5,[(3,0,1)]),(2,[(1,1,2),(0,1,2)]),(2,[(2,1,2),(3,4,3)]),(2,[(3,1,2),(3,4,3)]),(5,[(1,0,1),(0,0,1)]),(5,[(2,0,1),(3,3,2)]),(5,[(3,0,1),(3,3,2)])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[7,11,13,14,16,19,21,22,23,25,26,27],[0,1,2,17,18,29,30])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [128,2048,8192,16384,65536,524288,2097152,4194304,8388608,33554432,67108864,134217728]
def s46_QM : List Nat := [1,2,4,131072,262144,536870912,1073741824]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 73 73 127 12 7 128 (ofL [72624976668147841,132104]) (ofL [1152921504606846975,16777215]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[0,1,6,4,7,2,3,5,8,11,12,10,9,19,20,21],[22,23,30,31,15,16,17,18,24,25,26,27,28,29,32,33],[34,35,36,37,38,39,73,74,75,76,107,13,14,83,84,85],[86,106,40,41,42,43,77,78,79,80,81,82,87,88,89,90],[91,92,93,101,102,104,105,108,119,44,45,46,47,48,49,50],[51,52,53,54,55,56,57,58,94,95,96,97,98,99,100,103],[114,115,116,118,120,121,122,123,59,60,61,62,63,64,65,66],[67,68,69,70,71,72,109,110,111,112,113,117]]
def s46_d_4:=[[w66,w1,w0,w2,w499],[w76,w3,w0,w2,w496],[w68,w1,w0,w464,w2],[w77,w3,w0,w460,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_4 : LevelN true s46_T 4 s46_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 4 [0xbb9bcbab]) s46_cfg (LevelN_nil true s46_T 3) rfl rfl (by decide +kernel)
def s46_x_4 := toC16 s46_d_4
theorem s46_n_4 : 4 = s46_d_4.length := rfl
def s46_d_5:=[[w292,w66,w1,w0,w2,w4],[w294,w76,w3,w0,w2,w4],[w66,w3,w1,w0,w2,w132],[w66,w1,w404,w0,w2,w4],[w66,w1,w0,w24,w2,w132],[w66,w1,w0,w2,w132],[w76,w3,w390,w0,w2,w4],[w76,w3,w1,w0,w2,w131],[w76,w3,w0,w28,w2,w131],[w76,w3,w0,w2,w131],[w316,w68,w1,w0,w2,w4],[w319,w77,w3,w0,w2,w4],[w68,w3,w1,w0,w129,w2],[w68,w1,w406,w0,w2,w4],[w68,w1,w0,w129,w2],[w68,w1,w0,w129,w2,w9],[w77,w3,w399,w0,w2,w4],[w77,w3,w1,w0,w128,w2],[w77,w3,w0,w128,w2],[w77,w3,w0,w128,w2,w41],[w3,w1,w0,w128,w2],[w3,w1,w0,w129,w2],[w3,w1,w0,w2,w131],[w3,w1,w0,w2,w132],[w3,w0,w128,w2,w41],[w3,w0,w28,w2,w131],[w1,w0,w129,w2,w9],[w1,w0,w24,w2,w132],[w0,w445,w24,w28,w2,w4],[w0,w454,w24,w2,w41,w4],[w0,w461,w28,w2,w9,w4],[w0,w2,w491,w9,w41,w4],[w0,w184,w41,w4],[w0,w255,w9,w4],[w248,w28,w2,w4],[w249,w24,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_5 : LevelN true s46_T 5 s46_d_5 := levelStep_fast (nl := 4) (nx := s46_x_4) (decHints s46_P 318 [0xab1e297cc473bc23,0x299abab2ab225033,0x4a60770e9ab1e92e,0xaacbcb4cb0e4cb24,0x3dc230eacb1ea2e4,0xb50339b1e297ec47,0x222e99b1e92e29b9,0xbb4bb244a607729b,0xb442eabb1ea2e4bb,0xa0e40eabbaa4bb4b,0x291e29baa44a4a44,0xb99220e99b0e9292,0x44a0e4a4acb1ea4c,0x2290e2922ab440ea,0xeabbaa220e9ab2e9,0x4aa4a1e4aa0e4bb0,0xe4aa4aacbaa4cbaa,0x9b0e99b9944a44a0,0xb99299291e2990e2,0x290e299299ab992a,0x1e171e371e12292,0xf31fb1f1e11e078e,0x11e038e01e7b1f31,0xe3a1f51f51fa1f1e,0x21f21fc1f1e01e11,0x11e01e70072e0c1f,0x1f41f41f91f1e01e,0x1e01e30032e09]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_x_5 := toC16 s46_d_5
theorem s46_n_5 : 36 = s46_d_5.length := rfl
def s46_d_6:=[[w20,w0,w28,w2,w4],[w20,w0,w2,w41,w4],[w112,w0,w24,w2,w4],[w112,w0,w2,w9,w4],[w66,w3,w1,w0,w2,w4],[w66,w1,w0,w24,w2,w4],[w66,w1,w0,w2,w4],[w76,w3,w1,w0,w2,w4],[w76,w3,w0,w28,w2,w4],[w76,w3,w0,w2,w4],[w38,w0,w28,w2,w4],[w38,w0,w2,w41,w4],[w67,w0,w24,w2,w4],[w67,w0,w2,w9,w4],[w68,w3,w1,w0,w2,w4],[w68,w1,w0,w2,w9,w4],[w68,w1,w0,w2,w4],[w77,w3,w1,w0,w2,w4],[w77,w3,w0,w2,w41,w4],[w77,w3,w0,w2,w4],[w3,w1,w6,w14,w4],[w3,w1,w0,w177,w2],[w3,w1,w0,w2,w185],[w3,w403,w0,w2,w4],[w3,w175,w0,w2,w4],[w3,w101,w0,w2,w4],[w3,w153,w0,w2,w4],[w3,w0,w249,w2,w4],[w3,w0,w24,w28,w2,w4],[w3,w0,w24,w2,w41,w4],[w3,w0,w22,w2,w4],[w3,w0,w28,w2,w9,w4],[w3,w0,w2,w255,w4],[w3,w0,w2,w9,w41,w4],[w3,w0,w2,w510,w4],[w148,w1,w0,w2,w4],[w151,w1,w0,w2,w4],[w124,w1,w0,w2,w4],[w152,w1,w0,w2,w4],[w1,w0,w248,w2,w4],[w1,w0,w13,w2,w4],[w1,w0,w24,w28,w2,w4],[w1,w0,w24,w2,w41,w4],[w1,w0,w28,w2,w9,w4],[w1,w0,w2,w184,w4],[w1,w0,w2,w9,w41,w4],[w1,w0,w2,w509,w4],[w0,w24,w28,w2,w4],[w0,w24,w2,w41,w4],[w0,w28,w2,w9,w4],[w0,w2,w9,w41,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_6 : LevelN true s46_T 6 s46_d_6 := levelStep_fast (nl := 36) (nx := s46_x_5) (decHints s46_P 1445 [0x10101e11e0fc0100,0x72e09d6e01009d4e,0x8e1018e01e79d700,0xb71e01000bce00b,0x1e11e0c0f01001e7,0xad6e0100ad4e1010,0x18e01e3ad30032e0,0xe01000bce00b8e10,0xe016617e01e30b31,0x5353f1f2dc2e2051,0x1e052520e05052e0,0x13312020e023303,0x30032f2bd2e2053e,0x20e0502330300355,0xcec3205252005050,0xb2db2dbdb054e03b,0x32db30038e0dbcdd,0x15511e0db8e0dbdb,0xe1f4ed0e24406be0,0x62e0477071e07667,0x14040e064640e060,0x2f4fd2e4063e0133,0x6047707007667001,0x40646400606040e0,0x4fbfb064e07ccdd7,0x78e0fb00ffb4fb,0xe0fb8e0fbfb74fb7,0x10084e13e01e1012,0xe01082e01e787be0,0xe08d8e11e0b0f010,0xe78d78d2e013e078,0x84e13e01e10101,0x1082e01e383be01,0xe07d8e11e06d010e,0xe37d37d2e013e038,0xd2e22e0516617e01,0x4e050505353d1f24,0xe02300303005252,0xf2e24e051331202,0x3553003030022f22,0x2205020e0551e023,0xeb4e05032d5d3525,0x2e0eb10feb2eb2eb,0xce0ebeb32eb35e03,0x2442e067e01551eb,0x700766770f440f0e,0x4644e06060470070,0x44e0613314040e06,0x7070002f460f2e,0x40e0661e0477667,0x6073d30f76464406,0x50f0c40c40c0c4e0,0xc740c75e072e00c,0x61f83f61f0cce00c,0x3e89e03e89e053f,0x81fa3f81f82e085e,0xe0b9e03e0b3e073f,0xf93f71f7e00b8e03,0xe89e03e89e063f71,0x42e79e01e68ce03,0x642e046e01e6469e,0xe6469e042e79e01e,0x19e01e142e046e01,0x26e01e6369e052e,0x9e052e19e01e122e,0x10022e026e01e636,0x2e13e01e11e0c0f0,0xc6c3e06c8e01006c,0x1013e06c6c1d1d6,0x1031311e031310e,0x34381e01e180e01,0x1314e01010080780,0x71e02c0e01031313,0x72c2c0103432c366,0xce042e73e01e63e0,0x1e042e01e6463e04,0x31310e0101003131,0x71c6367001c2e010,0xd015e03431c1c010,0x100fe05c6e11e06,0xe05c5c1d1d0e5c2e,0x313131310e01013,0xb1e10b010100b6e,0x42e71e69e070b343,0x642e060042e063e0,0x1e5259e01e51e64,0xe522e026e022e39e,0x22e39e01e5259e01,0x759e01e122e026e0,0xe026e062e19e01e5,0x9e01e5759e01e122,0x10022e026e062e1,0x4c2e13e01e11e0fc,0xd4c4c3e04c8e0100,0x3e01e57e04c4c0d0,0x1e5253e02ce022e3,0xe0313101010022e0,0x1e180e0101071713,0x1e08072781e03800,0x71710e0101003131,0x38b5353008b2e010,0x101007278b8b010,0xb0e010717131314e,0x107277b35531e07,0x1e0b0f015e037b7b,0x3c2e0100fe03c6e1,0x1013e03c3c0d0d0e,0xb6e071710031310,0x70b30b1e10b01010,0x53e022e31e59e072,0x1e52522e050022e0,0x11380f88e0100100,0x87883e08383883e0,0xe08bce010082e087,0xb32c38b2c37390f3,0xb72c70e8b2e01008,0x342f3e07bce01008,0x1007b71c77b7b73,0xe07b31c37b1c7b2e,0xb2e01001000b05f,0xb30b30b0b113a0f,0xb70b70e]) s46_cfg s46_l_5 s46_n_5 rfl (by decide +kernel)
def s46_x_6 := toC16 s46_d_6
theorem s46_n_6 : 51 = s46_d_6.length := rfl
def s46_d_7:=[[w20,w1,w0,w2,w4],[w112,w3,w0,w2,w4],[w17,w3,w1,w0,w2,w4],[w38,w1,w0,w2,w4],[w67,w3,w0,w2,w4],[w12,w3,w1,w0,w2,w4],[w46,w3,w1,w0,w2,w4],[w63,w3,w1,w0,w2,w4],[w40,w3,w1,w0,w2,w4],[w31,w3,w1,w0,w2,w4],[w3,w1,w6,w0,w2,w4],[w3,w1,w0,w24,w2,w4],[w3,w1,w0,w28,w2,w4],[w3,w1,w0,w2,w9,w4],[w3,w1,w0,w2,w41,w4],[w3,w1,w0,w2,w14,w4],[w3,w0,w28,w2,w4],[w3,w0,w2,w41,w4],[w1,w0,w24,w2,w4],[w1,w0,w2,w9,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_7 : LevelN true s46_T 7 s46_d_7 := levelStep_fast (nl := 51) (nx := s46_x_6) (decHints s46_P 982 [0x14b11011e3f101e1,0xcc110011bc109c4e,0xb9c2e09c2e100e1,0x101e10b00b09c9c0,0xac4e15b1101132f,0x100e1ec110011dc1,0xacac00bac2e0ac2e,0x1e0c0f51e00b00b0,0xe0111e0f1f61e011,0x3f01fe1f81e01b27,0x9e03e89e0f2f01f3,0x2b3e182e089e03e8,0x1107c4e101104f10,0x2e10113d1000e12d,0xc7c087c08082e07c,0xe1011b0f103b3e17,0x5d1000e14d1108c4,0xc08082e08c2e1011,0xe0b3f51e08c8c088,0x111e002f61e0111,0x11fd1f0b1e01b27e,0xb0b9e003f11f43f,0xb880b0b9e00b0b88,0x1e00b2e00b9e00b0,0xe03b100111e0c3f1,0x18e01001e140e02b,0xe062e14e012e042e,0x1e0d3f11e042e046,0x140e02be05b10011,0x8e042e12e015e01e,0x42e046e062e101,0x111e012f11e02b1,0xe012e01e120e02be,0x22e18e010052e14,0x11e04b10022e026e,0x20e02be0111e022f,0x15e052e1018e01e1,0xf22e026e022e12e0,0x50e0d2fe0f13fe0,0xe03e8be01010f3f,0x3e8be0101042f06,0x6e070f0e080e026e,0xe01e10105e182e08,0x50e150e10011514,0x90f106e101180f11,0x222e00e122e1011,0xe52500bd0e50022,0xf1105e1220220552,0x1172f106e101152,0x1614e01e101042e1,0xe00e160e160e1001,0x600ed0e600440442,0x5e14404406620e64,0xe01e1010e0115100,0x11a0f1050e150e12,0x3e02be10116d1100,0xe122022010f50055,0x15520e5252202200,0x82f11001162f105e,0xe01161004be1011,0x60e160e12e01e101,0x4044040f600663e0,0x20e6464404400e14,0xe0e2ff0f23ff0f66,0x6b6b001010d0f05c,0x10fc06ce06b6b88,0xe06b6b886b6b001,0xe06b5e06b9e070f,0x2d192f80f06b0e02,0xbc1b2fa0f071610,0xb2e00e13b3b143b1,0xffdfc603b8043,0xb3b043b03b6463b4,0xf6d003d1a2f90f03,0xb145b171610cc1c2,0x60f50f0fc62e05b5,0x45b00e15b5b045b0,0x2f05b6465b45b0b0,0x62f0315104d192f5,0x2b2b122b10dc1a2f,0xf502b8022b2e00e1,0x2b5252b20ddcdd0,0x1b2f72f02b2b022b,0x510ec1c2f82f005d,0xf52e04b4b124b131,0x4b024b030f20f0d0,0xb24b0b024b00e14b,0x4b5254]) s46_cfg s46_l_6 s46_n_6 rfl (by decide +kernel)
def s46_x_7 := toC16 s46_d_7
theorem s46_n_7 : 20 = s46_d_7.length := rfl
def s46_d_8:=[[w3,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_8 : LevelN true s46_T 8 s46_d_8 := levelStep_fast (nl := 20) (nx := s46_x_7) (decHints s46_P 43 [0x5d1fdec150f3d2e1,0xb11b1b100fbc160f,0xf1ddbd130f4d11b1,0x11b1b1edcc140f10,0xe1bcddc20f2d1b1b,9]) s46_cfg s46_l_7 s46_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 9 := lowSearch s46_B s46_l_8 (by decide +kernel)

def s47_T : Nat := 1074951742307368682
def s47_R : List Nat := [0,1,2,3,4]
def s47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s47_B s38_B s38_L (by decide +kernel)
def s47_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  unfold s47_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_0
  exact absurd hs (by simp)
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[1,3,5,6,7,9,10,11,12,13,14,15,17,19,21,22,23,25,26,27],[0,2,4,8,16,18,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := [2,8,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728]
def s47_QM : List Nat := [1,4,16,256,65536,262144,1048576,16777216,268435456,536870912,1073741824,2147483648]
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[0]]
def s47_d_6:=[[w3,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s47_l_6 : LevelN true s47_T 6 s47_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 2 [0x1cfe0]) s47_cfg (LevelN_nil true s47_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 7 := lowSearch s47_B s47_l_6 (by decide +kernel)

def s48_T : Nat := 66428000029900778
def s48_R : List Nat := [0,1,2,3,4]
def s48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s48_s_0 : SliceProp true s48_R s48_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s48_B s37_B s37_L (by decide +kernel)
def s48_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s48_Z_ok : ∀ s ∈ s48_Z, SliceProp true s48_R s48_T s := by
  intro s hs
  unfold s48_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_0
  exact absurd hs (by simp)
def s48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s48_t : Tabs := (s48_C.map (mkCut true s48_Z),[],[[]],[1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,19,21,22,23],[0,2,4,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s48_tp : TabsP true s48_R s48_T s48_t := mkTabsP (cutsGood s48_Z_ok (by decide +kernel)) (by decide +kernel)
def s48_PM : List Nat := [2,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,2097152,4194304,8388608]
def s48_QM : List Nat := [1,4,16,262144,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s48_C16 := toC16 s48_t.cuts
def s48_K16 := toC16 (s48_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s48_cfg : DagCfg true s48_R s48_T s48_E s48_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s48_PM s48_QM s48_C16 s48_K16 := mkDagCfg s48_B s48_tp (by decide +kernel)
def s48_P : List (List Nat) := [[0]]
def s48_d_7:=[[w3,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s48_l_7 : LevelN true s48_T 7 s48_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s48_P 2 [0x20fe0]) s48_cfg (LevelN_nil true s48_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_L : LowN true s48_R s48_T 8 := lowSearch s48_B s48_l_7 (by decide +kernel)

def s49_T : Nat := 9843636819304619912
def s49_R : List Nat := [0,1,2,3,4]
def s49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s49_s_0 : SliceProp true s49_R s49_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s49_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_1 : SliceProp true s49_R s49_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s49_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_2 : SliceProp true s49_R s49_T (6148914691236517205,6,[3,2,4,1],false) := mkSlice (w := 0) s49_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_3 : SliceProp true s49_R s49_T (12297829382473034410,5,[1,3,4,2],false) := mkSlice (w := 1) s49_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_4 : SliceProp true s49_R s49_T (3689348814741910323,5,[3,4,0,2],false) := mkSlice (w := 0) s49_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_5 : SliceProp true s49_R s49_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s49_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_6 : SliceProp true s49_R s49_T (18374966859414961920,5,[4,2,1,0],true) := mkSlice (w := 8) s49_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_7 : SliceProp true s49_R s49_T (281470681808895,5,[0,1,3,2],false) := mkSlice (w := 0) s49_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_8 : SliceProp true s49_R s49_T (18446462603027742720,5,[3,2,1,0],true) := mkSlice (w := 16) s49_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_9 : SliceProp true s49_R s49_T (2459565876494606882,4,[3,4,2],false) := mkSlice (w := 1) s49_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_10 : SliceProp true s49_R s49_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s49_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_11 : SliceProp true s49_R s49_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s49_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_12 : SliceProp true s49_R s49_T (3472328296227680304,4,[3,4,0],false) := mkSlice (w := 4) s49_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_13 : SliceProp true s49_R s49_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s49_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_14 : SliceProp true s49_R s49_T (17294086455919964160,4,[4,1,0],true) := mkSlice (w := 12) s49_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_15 : SliceProp true s49_R s49_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s49_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_16 : SliceProp true s49_R s49_T (17361376567555522560,4,[3,1,0],true) := mkSlice (w := 20) s49_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_17 : SliceProp true s49_R s49_T (280375465148160,4,[2,1,0],true) := mkSlice (w := 8) s49_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_18 : SliceProp true s49_R s49_T (71776119077928960,4,[2,1,0],true) := mkSlice (w := 16) s49_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_19 : SliceProp true s49_R s49_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s49_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_20 : SliceProp true s49_R s49_T (1085086035472220160,3,[3,1,0],true) := mkSlice (w := 16) s49_B s10_B s10_L (by decide +kernel)
def s49_Z : List SliceD := [(17361641481138401520,7,[0,1,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(6148914691236517205,6,[3,2,4,1],false),(12297829382473034410,5,[1,3,4,2],false),(3689348814741910323,5,[3,4,0,2],false),(71777214294589695,5,[0,1,4,2],false),(18374966859414961920,5,[4,2,1,0],true),(281470681808895,5,[0,1,3,2],false),(18446462603027742720,5,[3,2,1,0],true),(2459565876494606882,4,[3,4,2],false),(361700864190383365,4,[3,1,4],false),(723401728380766730,4,[1,3,4],false),(3472328296227680304,4,[3,4,0],false),(67555025218437360,4,[0,1,4],false),(17294086455919964160,4,[4,1,0],true),(264913582878960,4,[0,1,3],false),(17361376567555522560,4,[3,1,0],true),(280375465148160,4,[2,1,0],true),(71776119077928960,4,[2,1,0],true),(4222189076152335,3,[0,4,1],false),(1085086035472220160,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
theorem s49_Z_ok : ∀ s ∈ s49_Z, SliceProp true s49_R s49_T s := by
  intro s hs
  unfold s49_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_20
  exact absurd hs (by simp)
def s49_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(2,[]),(6,[]),(7,[]),(3,[]),(9,[]),(8,[]),(0,[]),(1,[]),(12,[]),(13,[]),(10,[]),(11,[]),(17,[]),(18,[]),(14,[]),(15,[]),(16,[]),(19,[]),(2,[(0,0,2)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[(3,0,2)]),(2,[(0,0,2),(1,3,4)]),(2,[(1,0,2),(3,3,4)]),(2,[(2,0,2),(3,0,2)]),(20,[]),(1,[(3,2,3)])]
def s49_t : Tabs := (s49_C.map (mkCut true s49_Z),[],[[]],[3,7,8,9,10,11,12,15,16,17,19,20,23,27,31],[0,1,2,4,5,6,13,14,18,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s49_tp : TabsP true s49_R s49_T s49_t := mkTabsP (cutsGood s49_Z_ok (by decide +kernel)) (by decide +kernel)
def s49_PM : List Nat := [8,128,256,512,1024,2048,4096,32768,65536,131072,524288,1048576,8388608,134217728,2147483648]
def s49_QM : List Nat := [1,2,4,16,32,64,8192,16384,262144,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s49_C16 := toC16 s49_t.cuts
def s49_K16 := toC16 (s49_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s49_cfg : DagCfg true s49_R s49_T s49_E s49_t 29 29 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s49_PM s49_QM s49_C16 s49_K16 := mkDagCfg s49_B s49_tp (by decide +kernel)
def s49_P : List (List Nat) := [[0,1,3,4,2,6,7,5,10,11,8,9,14,12,15,16],[13,29,30,31,32,33,19,34,36,37,38,39,20,21,22,23],[24,25,26,35,40,41,42,43,17,18,27,28,44,45,46]]
def s49_d_5:=[[w98,w19,w78,w3,w1,w0],[w98,w19,w3,w1,w47,w0],[w300,w3,w1,w0,w2,w4],[w3,w401,w1,w0,w2,w4],[w3,w1,w410,w0,w2,w4],[w3,w1,w0,w2,w484,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s49_l_5 : LevelN true s49_T 5 s49_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s49_P 8 [0xa0ba0b9bb23b]) s49_cfg (LevelN_nil true s49_T 4) rfl rfl (by decide +kernel)
def s49_x_5 := toC16 s49_d_5
theorem s49_n_5 : 6 = s49_d_5.length := rfl
def s49_d_6:=[[w98,w19,w3,w1,w0],[w98,w78,w3,w1,w0,w2,w4],[w98,w3,w1,w47,w0,w2,w4],[w19,w78,w3,w1,w0,w2,w4],[w19,w3,w1,w47,w0,w2,w4],[w341,w3,w1,w0,w4],[w343,w3,w1,w0,w2,w4],[w78,w3,w1,w0,w11,w2,w4],[w78,w3,w1,w0,w2,w4,w192],[w3,w1,w47,w0,w11,w2,w4],[w3,w1,w47,w0,w2,w4,w192],[w3,w1,w0,w2,w483],[w3,w1,w0,w2,w497,w4],[w3,w1,w0,w2,w514],[w3,w1,w0,w498,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s49_l_6 : LevelN true s49_T 6 s49_d_6 := levelStep_fast (nl := 6) (nx := s49_x_5) (decHints s49_P 194 [0x7c4e23b3e29e1211,0x12011b05e96b7c7b,0xb07b9bb1b1716b36,0x17b90d3b2726b023,0xe31e51e05e11e01e,0xa0b2247741e37e01,0x26c6c011002200ba,0xb8473610cb022662,0x9bb82b749b020122,0x722ab9fc2b818b71,0x1e31e21e51e082b,0x45c5c1e21e31e29e,0x1a0ba0b331e1747,0xe21e51e020021301,0x1e21e61e2be01e51,0x29e01e31e21e51e0,0x1e21e31e]) s49_cfg s49_l_5 s49_n_5 rfl (by decide +kernel)
def s49_x_6 := toC16 s49_d_6
theorem s49_n_6 : 15 = s49_d_6.length := rfl
def s49_d_7:=[[w286,w3,w1,w0,w2,w4],[w98,w3,w1,w0,w2,w4],[w112,w3,w1,w0,w2,w4],[w19,w3,w1,w0,w2,w4],[w63,w3,w1,w0,w2,w4],[w342,w3,w1,w0,w2,w4],[w78,w3,w1,w0,w2,w4],[w31,w3,w1,w0,w2,w4],[w8,w3,w1,w0,w2,w4],[w3,w235,w1,w0,w2,w4],[w3,w402,w1,w0,w2,w4],[w3,w1,w47,w0,w2,w4],[w3,w1,w0,w11,w2,w4],[w3,w1,w0,w2,w9,w4],[w3,w1,w0,w2,w41,w4],[w3,w1,w0,w2,w4,w517],[w3,w1,w0,w2,w4,w518],[w3,w1,w0,w2,w4,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s49_l_7 : LevelN true s49_T 7 s49_d_7 := levelStep_fast (nl := 15) (nx := s49_x_6) (decHints s49_P 978 [0xb0e0a3e040e070e0,0x51e060010e020e00,0x6631e83be035535e,0x10140e170e136633,0x10b0e1a0e100e11b,0xe11e97b3c8b3c22e,0x30e11b111e936631,0x3e136631e11b30e6,0xaa4e040e070e06b3,0xbc61e02000b0b1e0,0x12211e51e09c31e0,0xe812211e017e01e5,0x20240e2724221211,0x20b0e2a0e200e23b,0x94b9b4cab4c0e10e,0x4b994b1e312214b9,0x111e312211e31221,0x140e170e16b31122,0xe10e00b0e1a0e121,0x115859055030e160,0x808053b51b0e15,0xe18111b03b010011,0x73430e13b1189890,0xb0e3a0e363340e3,0xdc0551e013232313,0xe353351b51b585,0x30033001b01b0808,0x31b4e383381b81b,0x20e00b0e0a3e040,0x42e030e060e010e,0xbdb5e89e05e472e4,0xe151014119b7be,0xe163e10b0e1a0e1,0x11e51e4142e15e43,0xe90e19111e50e151,0x300e353034341e11,0x323130b0b1e3aa1e,0x35e50e4300fe4132,0xb335b2b5b2b0e353,0x1e53e04070e04e35,0xb0e0a3e01e51e1,0xe013e030e060e010,0x4070e01e11e81e15,0xe0aa4e01e35e53e0,0xb11e0cc21e00b0b1,0xe31e81e037e0300c,0x5050ce42e0440405,0xe70b0b7750505050,0x73717272710e7aa1,0x2b82b82b82b3760e,0xb1cfb1cab8b0cfb8,0x1e33e14170e11e9d,0xb333e101ac1011e9,0xb10b1a1a0e10e33,0x1e131122e11e33e1,0xe51e42e1441415e4,0xe5200e202510e211,0xe20b20b25b10e212,0x1210e492b92ba2a2,0x54b05502260e2322,0x7240e242510e2158,0x100100808051b51b,0xb2810e211b01b02e,0x210e081b81ba2e20,0xfe42260e23221b12,0x7530e535e5344300,0x35b2b5b2b5700e70,0x663a2e70b75b30e6,0x5500e4271727173,0x3655351b53b585ec,0x1b08080754675465,0x1b83b2e3003003b0,0xb3a2e60b6830e638,0xe02616261630e63,0x214b994beb2c0c2c,0x4b7240e242366312,0x236633b10e214b99,0x366312218c200e20,0x1311a2a2e20b20b2,0xe12e21]) s49_cfg s49_l_6 s49_n_6 rfl (by decide +kernel)
def s49_x_7 := toC16 s49_d_7
theorem s49_n_7 : 18 = s49_d_7.length := rfl
def s49_d_8:=[[w3,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s49_l_8 : LevelN true s49_T 8 s49_d_8 := levelStep_fast (nl := 18) (nx := s49_x_7) (decHints s49_P 32 [0xdb4bc4a4a48c49c4,0xb8bccfb1eaeb41d4,0x3dac5eacb6b2d0ca,0x9b7b]) s49_cfg s49_l_7 s49_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_L : LowN true s49_R s49_T 9 := lowSearch s49_B s49_l_8 (by decide +kernel)

def s50_T : Nat := 700864617634199720
def s50_R : List Nat := [0,1,2,3,4]
def s50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s50_s_0 : SliceProp true s50_R s50_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s50_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_1 : SliceProp true s50_R s50_T (3689348814741910323,7,[2,0,4,3],false) := mkSlice (w := 0) s50_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_2 : SliceProp true s50_R s50_T (18446462603027742720,6,[3,2,1,0],true) := mkSlice (w := 16) s50_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_3 : SliceProp true s50_R s50_T (6148914691236517205,5,[2,3,1,4],false) := mkSlice (w := 0) s50_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_4 : SliceProp true s50_R s50_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s50_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_5 : SliceProp true s50_R s50_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s50_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_6 : SliceProp true s50_R s50_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s50_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_7 : SliceProp true s50_R s50_T (281470681808895,4,[0,2,3,1],false) := mkSlice (w := 0) s50_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_8 : SliceProp true s50_R s50_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s50_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_9 : SliceProp true s50_R s50_T (1229782938247303441,4,[4,3,2],false) := mkSlice (w := 0) s50_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_10 : SliceProp true s50_R s50_T (5787213827046133840,4,[3,1,4],false) := mkSlice (w := 4) s50_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_11 : SliceProp true s50_R s50_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s50_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_12 : SliceProp true s50_R s50_T (6124988953138320640,4,[2,1,4],false) := mkSlice (w := 8) s50_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_13 : SliceProp true s50_R s50_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s50_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_14 : SliceProp true s50_R s50_T (71776119077928960,4,[1,2,0],true) := mkSlice (w := 16) s50_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_15 : SliceProp true s50_R s50_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s50_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_16 : SliceProp true s50_R s50_T (14355442858917939,3,[2,4,0],false) := mkSlice (w := 0) s50_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_17 : SliceProp true s50_R s50_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s50_B s10_B s10_L (by decide +kernel)
def s50_Z : List SliceD := [(18374966859414961920,7,[0,1,2,4],false),(3689348814741910323,7,[2,0,4,3],false),(18446462603027742720,6,[3,2,1,0],true),(6148914691236517205,5,[2,3,1,4],false),(17361641481138401520,5,[0,1,3,4],false),(12297829382473034410,4,[1,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(281470681808895,4,[0,2,3,1],false),(4222189076152335,4,[0,1,4],false),(1229782938247303441,4,[4,3,2],false),(5787213827046133840,4,[3,1,4],false),(3472328296227680304,4,[0,3,4],false),(6124988953138320640,4,[2,1,4],false),(1080880403494997760,4,[0,1,4],false),(71776119077928960,4,[1,2,0],true),(13889313184910721216,3,[0,3,4],false),(14355442858917939,3,[2,4,0],false),(12297641735351828480,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s50_Z_ok : ∀ s ∈ s50_Z, SliceProp true s50_R s50_T s := by
  intro s hs
  unfold s50_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_17
  exact absurd hs (by simp)
def s50_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(4,[]),(3,[]),(2,[]),(10,[]),(0,[]),(5,[]),(9,[]),(14,[]),(11,[]),(1,[]),(7,[]),(12,[]),(6,[]),(15,[]),(1,[(0,0,3)]),(9,[(0,1,2)]),(16,[]),(1,[(3,1,2)]),(1,[(0,0,3),(1,1,4)]),(1,[(0,0,2)]),(14,[(3,1,2)]),(0,[(3,0,3)]),(13,[]),(17,[]),(0,[(1,0,2)]),(1,[(2,0,1)]),(1,[(0,0,3),(3,1,2)])]
def s50_t : Tabs := (s50_C.map (mkCut true s50_Z),[],[[]],[3,5,7,11,12,13,14,15,16,19,20,21,23,24,27],[0,1,2,4,6,8,9,10,17,18,22,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s50_tp : TabsP true s50_R s50_T s50_t := mkTabsP (cutsGood s50_Z_ok (by decide +kernel)) (by decide +kernel)
def s50_PM : List Nat := [8,32,128,2048,4096,8192,16384,32768,65536,524288,1048576,2097152,8388608,16777216,134217728]
def s50_QM : List Nat := [1,2,4,16,64,256,512,1024,131072,262144,4194304,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s50_C16 := toC16 s50_t.cuts
def s50_K16 := toC16 (s50_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s50_cfg : DagCfg true s50_R s50_T s50_E s50_t 28 28 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s50_PM s50_QM s50_C16 s50_K16 := mkDagCfg s50_B s50_tp (by decide +kernel)
def s50_P : List (List Nat) := [[0,1,4,2,3,7,8,9,5,6,12,10,14,11,15,28],[16,17,29,32,18,19,30,31,20,21,34,22,33,35,36,13],[23,24,25,26,27,37,38,39,40,41,42,43,44,45]]
def s50_d_4:=[[w8,w3,w237,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s50_l_4 : LevelN true s50_T 4 s50_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s50_P 0 []) s50_cfg (LevelN_nil true s50_T 3) rfl rfl (by decide +kernel)
def s50_x_4 := toC16 s50_d_4
theorem s50_n_4 : 1 = s50_d_4.length := rfl
def s50_d_5:=[[w38,w3,w6,w22,w4],[w38,w1,w6,w13,w4],[w8,w143,w3,w1,w6,w4],[w8,w3,w237,w0,w2,w4],[w3,w125,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s50_l_5 : LevelN true s50_T 5 s50_d_5 := levelStep_fast (nl := 1) (nx := s50_x_4) (decHints s50_P 39 [0x25b70e00e71b0700,0x4b1eb020e0220e02,0x5b3e01e23e01e24b,0x1e01b5b1b]) s50_cfg s50_l_4 s50_n_4 rfl (by decide +kernel)
def s50_x_5 := toC16 s50_d_5
theorem s50_n_5 : 5 = s50_d_5.length := rfl
def s50_d_6:=[[w38,w3,w1,w6,w4],[w43,w1,w6,w0,w4],[w8,w143,w3,w1,w0,w2,w4],[w8,w3,w1,w6,w0,w4],[w8,w3,w1,w25,w0,w2],[w224,w3,w1,w0,w2,w4],[w52,w3,w1,w6,w4],[w3,w1,w6,w0,w13,w4],[w3,w1,w64,w0,w4],[w3,w1,w0,w178,w4],[w3,w1,w0,w88,w2],[w3,w1,w0,w88,w2,w4],[w3,w1,w0,w73,w4],[w3,w1,w0,w130,w2,w4],[w3,w1,w0,w157,w2,w4],[w3,w125,w0,w2,w4],[w3,w6,w0,w22,w4],[w1,w6,w0,w13,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s50_l_6 : LevelN true s50_T 6 s50_d_6 := levelStep_fast (nl := 5) (nx := s50_x_5) (decHints s50_P 361 [0xe23e17c2e17110e0,0x74b701e20227b201,0x201e2eb0eb01e707,0x60e025e03e2022e0,0xbbb435cb2018e01e,0x120066071b1b7262,0x62261e262200bb0e,0x2b1b442266269c26,0x4232b32b11230e13,0x37e01e5133122664,0x2be08b5b0e015e03,0xb75b73e01e23e01e,0x202006b2ab21e05,0x20062620e07b022e,0x3e06020e01b71b70,0xe01e25e01e21e612,0x1e37e01e3be01e65,0x31e11e3be01e55e0,0x2ba2b7e15e51e15e,0x4e10105e52e3030a,0x1e22baa2b110880,0x1e65e01e24e011e,0x100e7575220303be,0x23e0921108802e10,0x1e313317e04c9959,0xb0e01e55e01e35e0,0xb1b1b6b04b05fe08,0x4e03b3e072e01e66,0xbab6b0e0ab5e01e6,0xe062e022e01e6ab6,0x1e61e07b2]) s50_cfg s50_l_5 s50_n_5 rfl (by decide +kernel)
def s50_x_6 := toC16 s50_d_6
theorem s50_n_6 : 18 = s50_d_6.length := rfl
def s50_d_7:=[[w38,w3,w1,w0,w2,w4],[w49,w3,w1,w0,w2,w4],[w40,w3,w1,w0,w2,w4],[w8,w3,w1,w0,w2,w4],[w52,w3,w1,w0,w2,w4],[w57,w3,w1,w0,w2,w4],[w3,w1,w6,w0,w4],[w3,w1,w25,w0,w2,w4],[w3,w1,w0,w24,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s50_l_7 : LevelN true s50_T 7 s50_d_7 := levelStep_fast (nl := 18) (nx := s50_x_6) (decHints s50_P 467 [0xe150e150e10e0,0x441e1ac010118811,0x3011001e3bccc1e1,0x5001101e3033a300,0x101004ba101e505,0x130e120e1a0a0101,0x8811000e150e170e,0x1101e20e03c01011,0x77001101e402200,0x400110e0100101e4,0x20e020e01004040,0x32e0232320e04be,0x8c56c55e023232e,0x559b99b9b590e4be,0x6898a090bb121209,0x3939323239391e30,0x465a59b225433443,0x2e48b420ca2cb61e,0xe00d51e01001e40c,0x1e31c0e04be00b51,0xe01e55e01e36e030,0x350e353e3ae0fb0,0x3300e38303031313,0xe41e51e21e34be34,0xd2c0723b25e43e21,0x26204b11fb007b22,0x13b1003b71d3b0cb,0x60608803b6673b0,0x30fc0e072db2101,0xe050db0e08b2e47e,0xe045e01ae0db2e47,0x5c23e01103023235,0x2e15101102323023,0x100e1757505707,0x881e1dc010101001,0xa0a01140e1ec100]) s50_cfg s50_l_6 s50_n_6 rfl (by decide +kernel)
def s50_x_7 := toC16 s50_d_7
theorem s50_n_7 : 9 = s50_d_7.length := rfl
def s50_d_8:=[[w3,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s50_l_8 : LevelN true s50_T 8 s50_d_8 := levelStep_fast (nl := 9) (nx := s50_x_7) (decHints s50_P 32 [0xc1e8bb4b3c8b1e0b,0x440b1e81e0bcb441,0x487b442c1e8fb80b,132]) s50_cfg s50_l_7 s50_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_L : LowN true s50_R s50_T 9 := lowSearch s50_B s50_l_8 (by decide +kernel)

def stop_T : Nat := 1147010435838770368
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[5,0,3,2,4],false) := mkSlice (w := 0) stop_B s50_B s50_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,9,[2,3,1,0,5],true) := mkSlice (w := 16) stop_B s49_B s49_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,9,[0,5,3,2,4],false) := mkSlice (w := 2) stop_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,8,[1,0,5,3,4],false) := mkSlice (w := 4) stop_B s48_B s48_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,7,[5,1,3,2,4],false) := mkSlice (w := 1) stop_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1085102592571150095,7,[5,3,1,0,4],false) := mkSlice (w := 0) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (281470681808895,7,[5,3,2,1,0],false) := mkSlice (w := 0) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (1431655765,7,[1,4,3,2],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3472328296227680304,7,[0,5,3,4],false) := mkSlice (w := 4) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (14757170082422194176,7,[2,3,0,5],true) := mkSlice (w := 18) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1229782938247303441,7,[3,5,4,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71777214294589695,6,[0,1,2,5,4],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (18374966859414961920,6,[1,5,0,2,4],false) := mkSlice (w := 8) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (18446744069414584320,6,[0,1,3,2,4],false) := mkSlice (w := 32) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4919131752989213764,6,[5,3,2,4],false) := mkSlice (w := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689292520605548544,6,[2,3,0,5],true) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1085086035472220160,6,[0,1,5,3],true) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (9838263505978427528,5,[5,3,2,4],false) := mkSlice (w := 3) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (5787213827046133840,5,[1,5,3,4],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (217020518514230019,5,[5,3,4,0],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (868082074056920076,5,[3,0,5,4],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (6124988953138320640,5,[1,5,4,2],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (57421771435671756,5,[2,0,5,4],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3674993371882992384,5,[5,0,2,4],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (67555025218437360,5,[1,0,5,4],false) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (93823560602965,5,[3,2,1,5],false) := mkSlice (w := 0) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (187647121205930,5,[5,2,3,1],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (6148820867675914240,5,[2,3,5,1],true) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (12297641735351828480,5,[5,1,3,2],false) := mkSlice (w := 17) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (17361376567555522560,5,[3,0,5,1],true) := mkSlice (w := 20) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (71776119077928960,5,[0,5,2,1],true) := mkSlice (w := 16) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (6148914689804861440,5,[1,3,2,4],false) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (14757395255531667456,5,[0,2,3,4],false) := mkSlice (w := 34) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4042322160,5,[1,0,3,4],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (4278255360,5,[1,0,2,4],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (4294901760,5,[2,3,0,1],true) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (18446462598732840960,5,[0,1,3,2],false) := mkSlice (w := 48) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (1145324612,5,[2,3,4],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (2459565876494606882,4,[5,3,2,4],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (361700864190383365,4,[3,4,1,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (11574427654092267680,4,[1,5,3,4],false) := mkSlice (w := 5) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (12249977906276641280,4,[1,5,2,4],false) := mkSlice (w := 9) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (56294136361779,4,[3,5,0,2],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (16557098929935,4,[3,5,0,1],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (3689348813882916864,4,[0,3,2,4],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,1,3,4],false) := mkSlice (w := 36) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (21845,4,[1,2,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (43690,4,[1,2,3],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (844437815230467,4,[0,5,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (1157442765409226768,4,[3,5,4],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (1224997790627664128,4,[5,4,2],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (3377751260921868,4,[0,5,4],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (13511005043687472,4,[0,5,4],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (4919056694140731392,4,[2,3,5],true) := mkSlice (w := 18) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (9838113388281462784,4,[5,3,2],false) := mkSlice (w := 19) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57 : SliceProp true stop_R stop_T (217017207094444032,4,[0,3,5],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58 : SliceProp true stop_R stop_T (868068828377776128,4,[0,5,3],true) := mkSlice (w := 18) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59 : SliceProp true stop_R stop_T (3472275313511104512,4,[3,0,5],true) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60 : SliceProp true stop_R stop_T (57420895262343168,4,[0,5,2],true) := mkSlice (w := 18) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61 : SliceProp true stop_R stop_T (67553994426286080,4,[0,5,1],true) := mkSlice (w := 20) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62 : SliceProp true stop_R stop_T (286331153,4,[4,3,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_63 : SliceProp true stop_R stop_T (2290649224,4,[2,3,4],false) := mkSlice (w := 3) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_64 : SliceProp true stop_R stop_T (4919131751843889152,4,[2,3,4],false) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_65 : SliceProp true stop_R stop_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_66 : SliceProp true stop_R stop_T (808464432,4,[3,0,4],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_67 : SliceProp true stop_R stop_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_68 : SliceProp true stop_R stop_T (855651072,4,[2,0,4],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_69 : SliceProp true stop_R stop_T (2863267840,4,[1,2,3],false) := mkSlice (w := 17) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_70 : SliceProp true stop_R stop_T (6148820866244280320,4,[1,3,2],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_71 : SliceProp true stop_R stop_T (3435921408,4,[2,3,0],true) := mkSlice (w := 18) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_72 : SliceProp true stop_R stop_T (14757170078986272768,4,[0,2,3],false) := mkSlice (w := 50) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_73 : SliceProp true stop_R stop_T (72340172838076673,3,[3,4,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_74 : SliceProp true stop_R stop_T (2314885530818453536,3,[5,3,4],false) := mkSlice (w := 5) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_75 : SliceProp true stop_R stop_T (2449995581255328256,3,[5,2,4],false) := mkSlice (w := 9) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_76 : SliceProp true stop_R stop_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_77 : SliceProp true stop_R stop_T (5787213825698693120,3,[1,3,4],false) := mkSlice (w := 36) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_78 : SliceProp true stop_R stop_T (3472328295419215872,3,[0,3,4],false) := mkSlice (w := 36) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_79 : SliceProp true stop_R stop_T (2852170240,3,[1,2,4],false) := mkSlice (w := 9) stop_B s10_B s10_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[5,0,3,2,4],false),(18446462603027742720,9,[2,3,1,0,5],true),(14757395258967641292,9,[0,5,3,2,4],false),(17361641481138401520,8,[1,0,5,3,4],false),(12297829382473034410,7,[5,1,3,2,4],false),(1085102592571150095,7,[5,3,1,0,4],false),(281470681808895,7,[5,3,2,1,0],false),(1431655765,7,[1,4,3,2],false),(3472328296227680304,7,[0,5,3,4],false),(14757170082422194176,7,[2,3,0,5],true),(1229782938247303441,7,[3,5,4,2],false),(71777214294589695,6,[0,1,2,5,4],false),(18374966859414961920,6,[1,5,0,2,4],false),(18446744069414584320,6,[0,1,3,2,4],false),(4919131752989213764,6,[5,3,2,4],false),(3435973836,6,[0,2,3,4],false),(2863311530,6,[1,2,3,4],false),(3689292520605548544,6,[2,3,0,5],true),(1085086035472220160,6,[0,1,5,3],true),(9838263505978427528,5,[5,3,2,4],false),(5787213827046133840,5,[1,5,3,4],false),(217020518514230019,5,[5,3,4,0],false),(868082074056920076,5,[3,0,5,4],false),(6124988953138320640,5,[1,5,4,2],false),(57421771435671756,5,[2,0,5,4],false),(3674993371882992384,5,[5,0,2,4],false),(67555025218437360,5,[1,0,5,4],false),(93823560602965,5,[3,2,1,5],false),(187647121205930,5,[5,2,3,1],false),(6148820867675914240,5,[2,3,5,1],true),(12297641735351828480,5,[5,1,3,2],false),(17361376567555522560,5,[3,0,5,1],true),(71776119077928960,5,[0,5,2,1],true),(6148914689804861440,5,[1,3,2,4],false),(14757395255531667456,5,[0,2,3,4],false),(4042322160,5,[1,0,3,4],false),(4278255360,5,[1,0,2,4],false),(4294901760,5,[2,3,0,1],true),(18446462598732840960,5,[0,1,3,2],false),(1145324612,5,[2,3,4],false),(2459565876494606882,4,[5,3,2,4],false),(361700864190383365,4,[3,4,1,5],false),(11574427654092267680,4,[1,5,3,4],false),(12249977906276641280,4,[1,5,2,4],false),(56294136361779,4,[3,5,0,2],false),(16557098929935,4,[3,5,0,1],false),(3689348813882916864,4,[0,3,2,4],false),(17361641477096079360,4,[0,1,3,4],false),(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(844437815230467,4,[0,5,4],false),(1157442765409226768,4,[3,5,4],false),(1224997790627664128,4,[5,4,2],false),(3377751260921868,4,[0,5,4],false),(13511005043687472,4,[0,5,4],false),(4919056694140731392,4,[2,3,5],true),(9838113388281462784,4,[5,3,2],false),(217017207094444032,4,[0,3,5],true),(868068828377776128,4,[0,5,3],true),(3472275313511104512,4,[3,0,5],true),(57420895262343168,4,[0,5,2],true),(67553994426286080,4,[0,5,1],true),(286331153,4,[4,3,2],false),(2290649224,4,[2,3,4],false),(4919131751843889152,4,[2,3,4],false),(1347440720,4,[1,3,4],false),(808464432,4,[3,0,4],false),(1426085120,4,[1,2,4],false),(855651072,4,[2,0,4],false),(2863267840,4,[1,2,3],false),(6148820866244280320,4,[1,3,2],false),(3435921408,4,[2,3,0],true),(14757170078986272768,4,[0,2,3],false),(72340172838076673,3,[3,4,5],false),(2314885530818453536,3,[5,3,4],false),(2449995581255328256,3,[5,2,4],false),(2694881440,3,[1,3,4],false),(5787213825698693120,3,[1,3,4],false),(3472328295419215872,3,[0,3,4],false),(2852170240,3,[1,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_55
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_56
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_57
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_58
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_59
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_60
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_61
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_62
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_63
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_64
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_65
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_66
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_67
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_68
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_69
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_70
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_71
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_72
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_73
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_74
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_75
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_76
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_77
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_78
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_79
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(11,[]),(18,[]),(12,[]),(7,[]),(6,[]),(4,[]),(23,[]),(26,[]),(20,[]),(13,[]),(16,[]),(3,[]),(27,[]),(32,[]),(28,[]),(24,[]),(1,[]),(25,[]),(35,[]),(36,[]),(33,[]),(8,[]),(10,[]),(48,[]),(22,[]),(21,[]),(41,[]),(38,[]),(31,[]),(29,[]),(19,[]),(0,[]),(2,[]),(15,[]),(34,[]),(14,[]),(50,[]),(9,[]),(45,[]),(42,[]),(7,[(0,2,3)]),(65,[]),(30,[]),(37,[]),(51,[]),(49,[]),(52,[]),(43,[]),(47,[]),(17,[]),(61,[]),(70,[]),(67,[]),(4,[(0,2,3)]),(64,[]),(40,[]),(60,[]),(66,[]),(68,[]),(55,[]),(39,[]),(73,[]),(5,[(1,0,3)]),(57,[]),(3,[(1,2,3)]),(5,[(2,0,3)]),(16,[(0,1,2)]),(46,[]),(56,[]),(58,[]),(59,[]),(18,[(3,0,2)]),(54,[]),(74,[]),(3,[(1,1,3)]),(69,[]),(53,[]),(10,[(0,0,3)]),(1,[(1,1,4)]),(75,[]),(63,[]),(8,[(1,1,2)]),(1,[(1,0,1)]),(1,[(3,0,1)]),(6,[(2,1,2)]),(18,[(0,0,2)]),(15,[(0,1,2)]),(10,[(0,3,0),(1,4,1)]),(18,[(2,0,2)]),(3,[(3,1,4)]),(3,[(3,2,4)]),(10,[(0,0,2)]),(8,[(1,0,2)]),(77,[]),(2,[(1,1,2)]),(71,[]),(10,[(3,1,2)]),(62,[]),(1,[(3,1,3)]),(72,[]),(1,[(3,1,4)]),(1,[(1,1,3)]),(1,[(2,1,4)]),(8,[(1,0,1)]),(3,[(2,1,3)]),(18,[(2,0,2),(3,0,2)]),(3,[(2,2,3)]),(10,[(1,1,2)]),(44,[]),(0,[(0,2,4)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(3,2,4)]),(2,[(1,0,2)]),(2,[(0,3,2),(1,5,1)]),(76,[]),(2,[(3,1,2)]),(0,[(3,2,0),(3,5,4)]),(18,[(0,0,2),(1,4,3)]),(0,[(3,0,4)]),(1,[(0,1,3)]),(1,[(3,3,4)]),(18,[(1,0,2)]),(1,[(0,1,4)]),(2,[(3,2,3)]),(78,[]),(1,[(2,1,3)]),(2,[(0,2,3)]),(1,[(1,0,4)]),(1,[(2,3,4)]),(2,[(3,0,2)]),(39,[(0,0,1)]),(0,[(0,3,2),(1,5,0)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(0,3,4)]),(8,[(3,0,3)]),(0,[(0,2,0),(1,1,5)]),(79,[]),(1,[(1,3,4)]),(8,[(3,1,3)]),(0,[(0,2,4),(1,5,0)]),(0,[(3,0,4),(0,2,4)]),(1,[(0,3,4),(1,5,1)]),(2,[(0,3,2),(1,0,5)]),(0,[(0,0,4)]),(2,[(3,1,3)]),(59,[(3,1,2)]),(0,[(1,2,0),(0,4,5)]),(0,[(0,2,3)]),(1,[(3,0,3)]),(2,[(3,0,3)]),(8,[(2,1,2)]),(9,[(1,1,3)]),(10,[(3,1,3)]),(52,[(1,0,2)]),(68,[(1,0,1)]),(0,[(0,3,2),(1,1,5)]),(1,[(1,0,3)]),(1,[(3,0,4)]),(66,[(1,0,1)]),(67,[(1,0,1)]),(75,[(2,1,2)]),(1,[(0,1,4),(1,3,5)]),(1,[(0,1,4),(2,3,5)]),(1,[(3,0,1),(3,3,4)]),(8,[(1,1,2),(1,0,2)]),(10,[(1,1,2),(0,0,2)]),(8,[(3,2,3)]),(39,[(3,0,1)]),(0,[(1,2,0),(0,3,5)]),(1,[(2,3,4),(3,0,1)]),(1,[(3,0,1),(0,3,4)]),(0,[(3,0,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(9,[(1,0,3)]),(10,[(1,0,2)]),(10,[(1,1,3)]),(10,[(2,0,1)]),(10,[(2,0,2)]),(10,[(2,0,3)]),(54,[(3,0,2)]),(59,[(1,1,2)]),(59,[(2,1,2)]),(74,[(2,1,2)]),(0,[(0,3,2),(3,5,0)]),(0,[(0,4,0),(1,2,5)]),(0,[(0,4,0),(2,2,5)]),(0,[(2,0,2),(0,2,3)]),(0,[(2,3,0),(3,5,2)]),(0,[(2,4,0),(1,5,2)]),(0,[(2,4,0),(3,5,2)]),(0,[(3,0,4),(0,2,3)]),(0,[(3,2,0),(3,5,3)]),(0,[(3,2,4),(3,5,3)]),(1,[(1,3,4),(3,0,1)]),(1,[(2,3,4),(3,3,4)]),(2,[(2,3,2),(1,5,1)]),(10,[(0,0,2),(2,3,4)]),(0,[(0,3,2),(1,1,5),(1,5,0)]),(1,[(0,3,4),(3,0,1),(1,6,5)]),(10,[(0,3,0),(1,4,1),(0,0,5)]),(2,[(2,1,2)]),(7,[(3,1,2)]),(7,[(3,1,3)]),(9,[(1,0,2)]),(9,[(1,1,2)]),(10,[(3,2,3)]),(39,[(2,0,1)]),(50,[(3,0,2)]),(0,[(0,0,2),(0,2,3)]),(0,[(0,2,0),(2,3,5)]),(0,[(0,2,0),(3,5,4)]),(0,[(0,2,4),(2,3,5)]),(0,[(0,3,2),(2,5,0)]),(0,[(0,4,0),(2,3,5)]),(0,[(2,4,0),(3,5,3)]),(1,[(3,3,1),(1,5,4)]),(2,[(1,2,3),(0,2,3)]),(2,[(2,3,2),(1,5,0)]),(2,[(3,0,2),(1,5,1)]),(2,[(3,0,3),(1,5,1)]),(2,[(3,3,2),(1,5,1)]),(7,[(0,3,2),(1,1,4)]),(10,[(1,1,2),(0,0,3)]),(0,[(0,2,4),(2,3,5),(2,4,0)]),(0,[(0,3,2),(0,2,0),(1,1,6)]),(0,[(0,3,2),(1,1,5),(2,4,0)]),(0,[(0,3,2),(1,1,5),(3,2,0)]),(0,[(0,3,2),(1,1,5),(3,5,0)]),(0,[(0,3,2),(1,5,0),(3,2,0)]),(0,[(0,3,2),(2,5,0),(1,6,1)]),(1,[(1,3,4),(3,0,1),(2,5,6)]),(1,[(2,3,4),(3,0,1),(3,3,4)]),(10,[(1,2,1),(0,0,2),(2,3,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[6,7,10,11,12,13,15,18,20,22,23,24,26,27,35,37,38,40,42,44,46,47,49,51,53,54,55,56,57,58,59],[2,3,4,5,8,19,21,25,30,31,34,36,50,52,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [64,128,1024,2048,4096,8192,32768,262144,1048576,4194304,8388608,16777216,67108864,134217728,34359738368,137438953472,274877906944,1099511627776,4398046511104,17592186044416,70368744177664,140737488355328,562949953421312,2251799813685248,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488]
def stop_QM : List Nat := [4,8,16,32,256,524288,2097152,33554432,1073741824,2147483648,17179869184,68719476736,1125899906842624,4503599627370496,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 236 236 65535 31 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0,3,2,7,6,4,13,12,9,15,5,14,8,10,17],[18,23,19,20,26,40,27,21,11,36,22,38,25,41,34,39],[30,29,46,44,50,33,51,57,16,45,24,43,42,47,54,28],[52,58,32,56,37,61,64,62,66,55,35,65,71,48,59,53],[77,74,73,67,68,75,81,49,87,78,80,63,82,83,88,84],[79,85,90,96,86,89,91,60,94,70,72,76,92,98,100,95],[102,93,105,104,101,107,238,293,500,106,114,31,69,99,109,112],[240,241,111,113,116,117,118,122,243,247,248,250,301,97,110,115],[120,123,236,237,242,245,249,256,259,264,266,268,278,295,124,127],[239,244,253,255,260,265,274,291,292,103,119,121,126,246,251,252],[257,258,261,267,277,282,290,297,307,449,736,749,128,130,131,254],[262,263,270,271,272,273,275,276,279,281,283,284,285,286,287,288],[289,294,296,298,299,308,310,328,331,453,125,129,132,135,137,144],[156,269,280,303,304,306,317,321,322,325,332,345,346,348,352,388],[389,394,433,434,454,470,481,482,488,489,499,525,535,542,133,134],[136,141,142,143,302,312,313,316,320,324,326,329,330,333,335,336],[343,357,363,367,369,371,374,387,390,391,392]]
def stop_d_5:=[[w200,w0,w2,w65,w4,w35],[w23,w12,w21,w1,w2,w29],[w23,w85,w8,w1,w16,w5],[w23,w1,w0,w2,w37,w29],[w26,w0,w2,w65,w4,w35],[w27,w169,w1,w0,w2,w29],[w27,w1,w0,w2,w37,w29],[w1,w6,w65,w14,w4,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 3 [0x2cac0df1b]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 8 = stop_d_5.length := rfl
def stop_d_6:=[[w196,w1,w0,w13,w2,w4,w7],[w200,w3,w0,w2,w65,w4,w7],[w162,w85,w3,w1,w2,w4,w5],[w162,w8,w1,w0,w2,w16,w5],[w23,w12,w8,w21,w1,w2,w5],[w23,w12,w8,w32,w1,w2,w5],[w23,w12,w3,w58,w1,w2,w5],[w23,w12,w3,w1,w2,w5,w29],[w23,w85,w3,w1,w16,w4,w5],[w23,w8,w1,w0,w2,w37,w5],[w23,w8,w1,w0,w2,w16,w5],[w23,w8,w1,w0,w16,w5],[w23,w21,w1,w0,w2,w29],[w23,w3,w1,w0,w2,w29,w10],[w30,w50,w3,w1,w4,w7],[w205,w3,w1,w0,w39,w2,w7],[w207,w3,w0,w182,w2,w4,w5],[w26,w3,w0,w39,w2,w7],[w26,w3,w0,w2,w65,w4,w7],[w26,w0,w104,w2,w4,w5,w35],[w26,w0,w180,w13,w2,w5],[w26,w0,w13,w39,w2,w5],[w26,w0,w2,w9,w4,w7,w35],[w12,w8,w1,w0,w11,w16,w5],[w12,w21,w1,w0,w11,w2,w29],[w27,w8,w169,w1,w0,w2,w5],[w27,w8,w172,w1,w0,w2,w5],[w27,w8,w1,w0,w2,w37,w5],[w27,w8,w1,w0,w2,w16,w5],[w27,w21,w1,w0,w2,w29],[w27,w3,w1,w0,w2,w109,w29],[w27,w3,w1,w0,w2,w29,w10],[w85,w8,w1,w0,w11,w16,w5],[w212,w8,w1,w0,w2,w16,w5],[w50,w56,w3,w1,w2,w4,w7],[w50,w3,w1,w2,w4,w7,w35],[w8,w150,w1,w0,w11,w2,w5],[w8,w1,w6,w0,w11,w16,w5],[w8,w1,w6,w0,w133,w16,w5],[w8,w1,w90,w0,w11,w16,w5],[w8,w1,w0,w54,w11,w2,w5],[w8,w0,w54,w182,w2,w4,w5],[w21,w1,w6,w0,w11,w2,w29],[w56,w1,w6,w0,w2,w108,w7],[w361,w1,w6,w0,w2,w4,w7],[w362,w1,w6,w0,w2,w4,w7],[w3,w1,w6,w65,w14,w4,w7],[w3,w1,w0,w54,w2,w4,w51],[w3,w0,w22,w39,w2,w7],[w1,w6,w0,w2,w37,w4,w29],[w1,w6,w0,w2,w65,w4,w35],[w1,w6,w0,w2,w9,w108,w7],[w1,w6,w0,w16,w4,w7,w35],[w1,w6,w9,w14,w4,w7,w35],[w1,w87,w0,w2,w4,w7,w35],[w1,w25,w0,w2,w37,w29],[w1,w0,w92,w2,w9,w7],[w1,w0,w180,w13,w2,w7],[w1,w0,w54,w2,w4,w520,w5],[w1,w0,w54,w2,w4,w7,w35],[w1,w0,w13,w39,w2,w7],[w1,w0,w13,w2,w44,w7],[w1,w0,w13,w2,w257,w4,w7],[w1,w0,w13,w2,w37,w4,w7],[w1,w0,w13,w2,w65,w4,w7],[w1,w0,w13,w2,w16,w4,w7],[w1,w0,w13,w2,w108,w7],[w1,w0,w13,w2,w4,w7,w269],[w1,w0,w11,w2,w37,w29],[w1,w0,w2,w65,w83,w4,w7],[w1,w0,w2,w65,w4,w35],[w1,w0,w2,w9,w108,w7],[w0,w13,w22,w2,w44,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 8) (nx := stop_x_5) (decHints stop_P 276 [0x4f84f09b6c74feba,0x2b2b9b6c55fb2f08,0xd9b86b6c9b88fbfb,0xbbbb88ededb2f9ba,0xf2a0df72f881b55f,0xa4115b71bec84f72,0x6c153f153f11ca44,0xb863f84f8bb1bbc8,0xbeded1b63f8894f1,0xb0df881b94f88bbb,0x6b1b72f72f9b0df9,0x86c57b18b2f86c1b,0xb86c9b6bbc87c30f,0xbc9b87c30f86c9b6,0x1f30f1bbc59b9b6b,0xcab8b72f6bbbbb85,0xb80f3cab8bab80f3,0xd3f13b80f3cab8ba,0x70c9c0ca5bac0dfa,0x8b1d1b4c51f5c8d7,0x3dd3fab3b53f3d3b,0xcd0fab3b5d22cd0f,0xf1b1d1bed1b1d3f2,0x886b6b1b1bbc1b94,0x7007bc72c5d79c3d,0xdf59f0c8b8b78b8b,0xc0cab5dd0a0df0a0,0x9b8d79c9b70c8d79,0x8b0ead9b8b11ca17,0xb55f1bed1bab9b8b,0xb6b1b1b1d1d1b1d1,0xb74f2e3d8beba886,0xe8b5d0e3d8bbc8ba,0x8c779b7c9b1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 73 = stop_d_6.length := rfl
def stop_d_7_0:=[[w97,w56,w1,w6,w0,w2,w4,w7],[w97,w1,w6,w0,w2,w9,w4,w7],[w97,w1,w0,w13,w2,w4,w7],[w97,w1,w0,w2,w9,w4,w7],[w196,w3,w1,w6,w0,w2,w4,w7],[w197,w3,w1,w0,w11,w2,w7],[w34,w23,w12,w3,w1,w2,w4,w5],[w34,w56,w1,w6,w0,w2,w4,w7],[w34,w3,w1,w6,w0,w2,w4,w51],[w34,w1,w6,w0,w2,w9,w4,w7],[w34,w1,w0,w13,w2,w4,w7],[w34,w1,w0,w2,w9,w4,w7],[w34,w6,w0,w22,w2,w9,w4,w5],[w111,w26,w3,w0,w2,w4,w5],[w111,w26,w0,w13,w2,w4,w5],[w111,w1,w0,w13,w2,w4,w7],[w84,w15,w3,w1,w6,w0,w2,w4],[w84,w3,w1,w6,w0,w2,w4,w7],[w84,w3,w6,w0,w22,w2,w4,w5],[w15,w23,w12,w3,w1,w2,w5],[w15,w23,w3,w1,w0,w2,w5,w10],[w15,w163,w3,w1,w0,w2,w5],[w15,w27,w3,w1,w0,w2,w5,w109],[w15,w27,w3,w1,w0,w2,w5,w10],[w15,w141,w3,w1,w0,w2,w5],[w15,w50,w3,w1,w2,w4,w5],[w15,w3,w1,w0,w11,w2,w7],[w162,w3,w1,w0,w2,w16,w4,w5],[w140,w3,w1,w0,w2,w4,w7],[w20,w23,w8,w1,w0,w2,w5],[w20,w27,w8,w1,w0,w2,w5],[w20,w1,w6,w0,w2,w4,w7,w35],[w20,w1,w0,w13,w2,w4,w7],[w20,w1,w0,w2,w4,w267],[w20,w0,w13,w22,w2,w4,w5],[w201,w1,w0,w2,w4,w7],[w70,w1,w0,w2,w4,w7],[w70,w1,w0,w2,w4,w51],[w17,w8,w1,w0,w16,w4,w5],[w17,w21,w1,w0,w2,w4,w29],[w23,w12,w8,w3,w1,w2,w5],[w23,w12,w21,w3,w1,w2,w4,w5],[w23,w12,w32,w3,w1,w2,w4,w5],[w23,w12,w3,w1,w2,w4,w5,w33],[w23,w8,w21,w1,w0,w2,w5],[w23,w8,w32,w1,w0,w2,w5],[w23,w8,w3,w1,w0,w2,w5,w10],[w23,w8,w1,w0,w2,w9,w5],[w23,w3,w58,w1,w0,w2,w5],[w23,w3,w1,w0,w2,w37,w4,w5],[w23,w3,w1,w0,w2,w16,w4,w5],[w23,w3,w1,w0,w2,w5,w29],[w23,w3,w1,w0,w16,w4,w5],[w310,w114,w3,w1,w0,w2,w4],[w30,w26,w3,w0,w2,w4,w7],[w30,w26,w0,w13,w2,w4,w5],[w30,w50,w3,w1,w6,w4,w5],[w30,w3,w1,w6,w14,w4,w7],[w30,w3,w1,w0,w2,w4,w194],[w30,w3,w6,w22,w14,w4,w5],[w30,w3,w0,w22,w2,w4,w7],[w30,w1,w6,w13,w14,w4,w5],[w30,w1,w0,w13,w2,w4,w7],[w314,w3,w1,w0,w2,w4,w10],[w315,w3,w1,w0,w2,w4,w7],[w114,w3,w1,w0,w2,w61,w4],[w205,w3,w1,w0,w2,w4,w7],[w163,w8,w3,w1,w0,w2,w5],[w317,w50,w3,w2,w4,w5],[w207,w3,w1,w0,w54,w2,w4,w5],[w164,w26,w0,w13,w2,w4,w5],[w164,w1,w0,w13,w2,w4,w7],[w43,w50,w1,w2,w4,w5],[w43,w1,w0,w92,w2,w7],[w43,w1,w0,w2,w9,w4,w7],[w26,w53,w3,w126,w0,w2],[w26,w21,w3,w0,w2,w4,w7],[w26,w21,w0,w13,w2,w4,w5],[w26,w56,w3,w0,w2,w4,w5],[w26,w56,w3,w0,w2,w4,w5,w7],[w26,w56,w3,w0,w2,w4,w7],[w26,w3,w126,w0,w2,w5],[w26,w3,w6,w0,w39,w2,w5],[w26,w3,w0,w104,w2,w4,w5],[w26,w3,w0,w2,w9,w4,w7],[w26,w3,w0,w2,w4,w5,w35],[w26,w3,w0,w2,w4,w33,w7],[w26,w3,w0,w2,w4,w7,w35],[w26,w0,w181,w13,w2,w4,w5],[w26,w0,w13,w2,w4,w5,w33],[w26,w0,w13,w2,w4,w5,w35],[w26,w0,w13,w2,w4,w5,w10],[w12,w8,w21,w1,w0,w11,w2,w5],[w12,w8,w32,w1,w0,w11,w2,w5],[w12,w8,w1,w0,w2,w37,w4,w5],[w12,w8,w1,w0,w2,w16,w4,w5],[w12,w21,w1,w0,w2,w4,w29],[w12,w3,w58,w1,w0,w11,w2,w5],[w12,w3,w171,w1,w0,w2,w4,w5],[w12,w3,w1,w0,w11,w2,w5,w29],[w12,w3,w1,w0,w11,w16,w4,w5],[w12,w3,w1,w0,w2,w186,w4,w5],[w12,w3,w1,w0,w2,w187,w4,w5],[w324,w3,w1,w0,w2,w4,w5],[w325,w3,w1,w0,w2,w4,w5],[w210,w3,w1,w0,w11,w2,w5],[w27,w8,w21,w1,w0,w2,w5],[w27,w8,w225,w1,w0,w2,w5],[w27,w8,w32,w1,w0,w2,w5],[w27,w8,w3,w1,w0,w2,w5,w109],[w27,w8,w3,w1,w0,w2,w5,w10],[w27,w8,w230,w1,w0,w2,w5],[w27,w8,w1,w0,w2,w9,w5],[w27,w169,w3,w1,w0,w2,w4,w5],[w27,w3,w58,w1,w0,w2,w5],[w27,w3,w172,w1,w0,w2,w4,w5],[w27,w3,w1,w0,w2,w37,w4,w5],[w27,w3,w1,w0,w2,w16,w4,w5],[w27,w3,w1,w0,w2,w5,w29],[w85,w8,w1,w0,w2,w16,w4,w5],[w85,w3,w1,w0,w11,w16,w4,w5],[w85,w3,w1,w0,w2,w133,w4,w5],[w212,w3,w1,w0,w2,w16,w4,w5],[w213,w3,w1,w62,w2,w4,w5],[w213,w3,w1,w2,w4,w5],[w141,w8,w3,w1,w0,w2,w5],[w336,w3,w1,w0,w2,w4,w5],[w71,w8,w1,w0,w2,w4,w5],[w71,w3,w1,w0,w2,w45,w4,w5],[w71,w3,w1,w0,w2,w9,w4,w7],[w71,w3,w1,w0,w2,w4,w7],[w71,w3,w0,w22,w2,w9,w4,w5],[w71,w3,w0,w22,w2,w4,w5],[w71,w1,w0,w13,w2,w4,w5],[w50,w53,w3,w1,w2,w4],[w50,w8,w3,w1,w2,w4,w5],[w50,w3,w1,w6,w9,w4,w5],[w50,w3,w1,w13,w2,w4,w5],[w50,w3,w1,w2,w4,w5,w7],[w50,w3,w1,w2,w4,w7],[w50,w3,w22,w2,w4,w5],[w50,w1,w13,w2,w4,w5],[w72,w3,w1,w0,w2,w61,w4,w5],[w72,w3,w1,w0,w2,w4,w7],[w72,w3,w1,w0,w2,w4,w7,w10],[w72,w3,w0,w22,w2,w4,w5],[w72,w3,w0,w22,w2,w4,w5,w10],[w72,w1,w0,w13,w2,w4,w5],[w72,w1,w0,w13,w2,w4,w5,w10],[w215,w3,w1,w0,w2,w4,w5],[w215,w3,w1,w0,w2,w4,w5,w10],[w8,w21,w1,w6,w0,w11,w2,w5],[w8,w32,w1,w6,w0,w11,w2,w5],[w8,w3,w1,w0,w11,w2,w7],[w8,w150,w1,w0,w2,w4,w5],[w8,w1,w6,w0,w2,w37,w4,w5],[w8,w1,w6,w0,w2,w16,w4,w5],[w8,w1,w6,w0,w16,w4,w5],[w8,w1,w6,w9,w14,w4,w5],[w8,w1,w90,w0,w2,w16,w4,w5],[w8,w1,w87,w0,w2,w4,w5],[w8,w1,w25,w0,w2,w37,w5],[w8,w1,w25,w0,w2,w16,w5],[w8,w1,w0,w247,w2,w5],[w8,w1,w0,w54,w2,w4,w5],[w8,w1,w0,w11,w2,w37,w5],[w8,w1,w0,w11,w2,w16,w5],[w8,w1,w0,w11,w16,w5],[w8,w1,w0,w2,w133,w16,w5],[w8,w1,w0,w2,w9,w4,w7],[w21,w1,w6,w0,w2,w4,w29],[w21,w1,w6,w0,w2,w4,w7,w35],[w21,w1,w25,w0,w2,w29],[w21,w1,w0,w13,w2,w4,w7],[w21,w1,w0,w11,w2,w29],[w21,w1,w0,w2,w14,w4,w29],[w56,w3,w1,w6,w2,w14,w4,w7],[w56,w1,w6,w0,w2,w4,w33,w7],[w56,w1,w6,w0,w2,w4,w7,w35],[w56,w1,w0,w13,w2,w4,w7],[w86,w3,w1,w6,w0,w2,w4,w7],[w86,w3,w6,w0,w22,w2,w4,w5],[w363,w120,w1,w0,w2,w4,w5],[w364,w1,w0,w2,w4,w5],[w120,w1,w0,w2,w45,w4,w5],[w223,w3,w1,w0,w11,w2,w5],[w57,w1,w0,w2,w9,w4,w7],[w32,w3,w1,w6,w0,w2,w4,w51],[w32,w1,w6,w0,w2,w4,w7,w35],[w32,w1,w0,w13,w2,w4,w7],[w146,w1,w6,w0,w2,w4,w7,w35],[w146,w1,w0,w13,w2,w4,w7],[w3,w58,w1,w6,w0,w11,w2,w5],[w3,w171,w1,w6,w0,w2,w4,w5],[w3,w150,w1,w0,w11,w2,w4,w5],[w3,w172,w1,w0,w2,w4,w5],[w3,w1,w126,w0,w2,w7],[w3,w1,w6,w0,w11,w2,w5,w29],[w3,w1,w6,w0,w11,w16,w4,w5],[w3,w1,w6,w0,w39,w2,w7],[w3,w1,w6,w0,w2,w105,w4,w7],[w3,w1,w6,w0,w2,w44,w7],[w3,w1,w6,w0,w2,w256,w4,w5],[w3,w1,w6,w0,w2,w257,w4,w7],[w3,w1,w6,w0,w2,w37,w4,w7],[w3,w1,w6,w0,w2,w186,w4,w5],[w3,w1,w6,w0,w2,w187,w4,w5],[w3,w1,w6,w0,w2,w65,w4,w7],[w3,w1,w6,w0,w2,w16,w4,w7],[w3,w1,w6,w0,w2,w108,w7],[w3,w1,w6,w0,w2,w4,w5,w271],[w3,w1,w6,w0,w2,w4,w29,w10],[w3,w1,w6,w0,w2,w4,w7,w269],[w3,w1,w6,w0,w2,w4,w7,w89],[w3,w1,w6,w0,w254,w4,w5],[w3,w1,w6,w0,w133,w16,w4,w5],[w3,w1,w6,w0,w16,w4,w7],[w3,w1,w6,w0,w9,w4,w7,w10],[w3,w1,w6,w2,w14,w4,w7,w35],[w3,w1,w6,w9,w14,w4,w7],[w3,w1,w239,w0,w39,w2,w5],[w3,w1,w411,w0,w2,w4,w5],[w3,w1,w412,w0,w2,w4,w5],[w3,w1,w241,w0,w2,w4,w7],[w3,w1,w243,w0,w11,w2,w5],[w3,w1,w69,w0,w16,w4,w5],[w3,w1,w64,w0,w2,w37,w4,w5],[w3,w1,w64,w0,w2,w16,w4,w5],[w3,w1,w64,w0,w16,w4,w5],[w3,w1,w244,w0,w2,w44,w5],[w3,w1,w415,w0,w2,w4,w5],[w3,w1,w90,w0,w11,w16,w4,w5],[w3,w1,w90,w0,w2,w16,w4,w7],[w3,w1,w417,w0,w2,w16,w4,w5],[w3,w1,w87,w0,w2,w45,w4,w5],[w3,w1,w87,w0,w2,w4,w7],[w3,w1,w418,w0,w2,w4,w5],[w3,w1,w25,w0,w2,w29,w10],[w3,w1,w423,w2,w4,w5],[w3,w1,w0,w430,w91,w2,w4,w5],[w3,w1,w0,w91,w2,w61,w4,w5],[w3,w1,w0,w435,w2,w4,w5],[w3,w1,w0,w92,w2,w7],[w3,w1,w0,w179,w11,w2,w5],[w3,w1,w0,w54,w11,w2,w4,w5],[w3,w1,w0,w54,w2,w4,w7],[w3,w1,w0,w13,w2,w4,w7,w10],[w3,w1,w0,w451,w2,w4,w5],[w3,w1,w0,w452,w2,w4,w5],[w3,w1,w0,w11,w2,w29,w10],[w3,w1,w0,w39,w2,w4,w7],[w3,w1,w0,w39,w2,w7],[w3,w1,w0,w2,w105,w4,w7],[w3,w1,w0,w2,w60,w4,w7],[w3,w1,w0,w2,w44,w7],[w3,w1,w0,w2,w45,w9,w4,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 73) (nx := stop_x_6) (decHints stop_P 5416 [0xf3cab8bd7fdd79f,0x22cd0f3d38fddab8,0x9b9b04401caa1c5d,0xc9b0e09b9b19bdd1,0x8b0ead9bcd9b9bf0,0x8b1144aaab0e9b8b,0xd8b8bd6fbc0e8b5d,0x8b74f7b1e8b5d0e3,0xab7bbbbbc7b80f3c,0x8d79c0e00e7bb77,0xdde7f41f0bb0e71e,0x19ec3b80f3c5b8b9,0xd8bdd5b980f3c81b,0x401caa1c7b22c6d3,0x9b19bdd19b9b04,0xd9b110b9bcd0b10c,0xa5b0b0b9b7b7b0ea,0xb0bbc8b7b8b1144a,0xb8b0e7b0e3d0b8b8,0x7c6d3d8cfbfdf0f5,0xb9b0e19bfb4baa4b,0xc009b14b4b10440f,0xc80f1e9b59fed9b0,0x7c19b9b04401caa1,0x59fed9b0c009b19b,0x4401caa1c59f1e9b,0xc009b19bdd19b9b0,0xad9b110b9bcd0b10,0x20ab0b0b9b8b8b0e,0xbb1b6d3c23b9a0f9,0x126d3c8bdd1197b1,0xf6d3c4b3d5c13c6d,0x8d79c070e041f94,0xf1e6b5b79c00d020,0xb9c23f221e0c0fc0,0xf4d1e6b0076b26bb,0x5eb44eb6bbb3e0c0,0xb13314baa4b52d2d,0x708d9c09c9c0e05,0x77ab7bbbbbc0e05b,0x1e08d79c2e00e7bb,0x55f6c0306c3bb0e7,0x401caa7b77b2f09b,0xcab995b77b77b04,0x2b2b6b81b4e8779c,0x79c9b86b7788fbfb,0xb7556b870e81b787,0xf9b78d786b889b7f,0x401eaab3bd0f3db6,0xf79b0e07719b1104,0xaa4a88f9b89f9bc6,0xb8b77119b110e4a1,0x3b3e810b11e41e88,0x11e3b1e81e11e41e,0x4401e3b5e15e41e,0x79b0e07719b1ea11,0xa44f0f9bf0f9ba8f,0x9b5c77119b1aa144,0xe8b2e71e11e42ea1,0x11ea1e71e11e4a42,0xe41ea1e75e15e41e,0x1e4a41e8b1e71e11,0x15e41e11ea1e71e1,0xe81e11e41e81e75e,0x1e11ea1e81e11e47,0x5fb556c1e85e15e4,0xd5d5522880e522ab,0x8b2559b9b558c8c2,0xcab2ded5c5c2d28b,0xb1b82d0ebb2d84c4,0xfa80df0e2d3b993,0xd4c4c2d70f70f2d7,0x8c0702d2d72f72f2,0x7741fd3f1e08d0e7,0xa0453f41f053f63f,0xb2b41f063f41f01c,0x1b01dbb88fbfb0e1,0xf1b1bf3f6b1b01b0,0xf2a0df10f881ba4,0x9b88fbfb2b2b53f1,0x8e3f26f1e86b886c,0x9c063f9bad9b1b0e,0xb1b2b9c01b8ecb4f,0xbec001e1b7788fbf,0x881b1b779c2a0df1,0xbb66eded1b6becec,0xa0df10f0081b661d,0x40a4f403094f10f2,0xed409b26f40306c3,0x1b6b6becbbbb66ed,0x1f06b006bf3f6b1b,0xbb4fd3f31fbe0df3,0x36c9b884b4b22666,0xad9b86be3f1e8223,0xb3b27786b8865f9b,0x31eb446b4baa4b23,0xdf9b1ea7b1e77b13,0x771cc04409bccb90,0x40ea0e175f7cc0e0,0xb04401ea11cc1441,0xc0e07717c9b7ced9,0x117c144aa1156f77,0x4ba41133133a3500,0x1aa4b1a1e1441344,0x15baa5b2c1104f5b,0xe0df4a1a3e15b700,0x45b17104f41aa447,0xe0799007bfc8b7b4,0xc1122a93c3c977b0,0x2e14b700aa14b4b7,0x44db0df4a117141a,0x4409b3d3d9b44aa,0xf791f0e07713c1ea,0xc10ea144144a1108,0xe1550054c155a113,0x5151aa555e0df5a1,0xbdd9b04401ea5511,0x8f7ab0e0771ab9ba,0xab144140ea14a117,0x998b0e191144aa11,0x7911e414a99a4a8b,0xe104401ea1e8b799,0x71144a94a1170071,0xba4b0e52527b7171,0x8b2e31314bb46ba4,0x1e104401ea8bbcbc,0xcbc711ab736f0077,0xbb0e71144aa4abbb,0xe0fbfb2ec26b2b2b,0x6b0df0e6bec3e6b1,0xa1e41ea4a46bbc9c,0xc9c7c9c7c02fe45e,0xe9c5e46d7c1a0df7,0x6c60df46f1b0dd51,0xed04401caa1c0c9b,0xd0e0ed0c17c7c1ed,0xbed10f9b9bc4f0ce,0x401caa1c59f9bed9,0xb0c1ab98f1cdab04,0xf9b9bc2f0cab0e0a,0x9bdd10fadad59f00,0xe15115e5ab9bab,0xe41e01e13e42e52e,0x1e05e11ea1e01e11,0xb8bd5f8b74e01e8b,0xbc0c03d1e03e8b78,0xe01e8b75d5d70cbc,0xb78b71e8b70cbc79,0x8b770e18b1144aa8,0x142ea14a8b8bd5f7,0x8b700718b8b14040,0xcc8dcc8dcc8dcc1e,0x8d71e00ccc8d0c8d,0x7cccc74e01ecc78d,0x6d71e00c24f24f0c,0xc1e070c6d71e076d,0x6d10440cdcca1ca1,0x10f9b9b0c000c1cc,0xa1c80ffb80ffb10f,0xc0e11eed10440a1c,0xf9b9b0c000c17c7,0xba4b80f9bed9bed1,0x14b4b10440ededa4,0xb9b0e1edfb0c000c,0xc80f9bed9bed10ff,0xfed80f80ffb9b11c,0x440cd80fa1ca1c80,0xb9b0c000c1cc6d10,0xf9b80f9b10f10f9,0xccc8d0c8dcc8dcc8,0xcc8dcc78d8d71e00,0x71e00c24f24f0c8d,0xc6d71e01ecc76d6d,0xac74bcc7cc7be070,0x7c56f77c74b74b4b,0x1e70c70c74b777c7,0xe74bcccc7775fcc,0xf185fed1a4ba4b,0xc9bcc9b10f10fed1,0xc000c14b4b14040c,0x3eafb9b0e100ffb0,0xf66f770e19b1144,0xd47f70079b14040d,0x1feda4ba4bcc80f6,0x40400eed9b80f9b5,0x9b9b00c00c4b14b1,0xfbcccc6d6da1ca1c,0x16d1404080ffb80f,0xfbcd11fb00c00c6d,0xbd0f66fa1ca1c19b,0x80f00f80f9b80f9,0xb00c00c6d16d1404,0xa1c9b1ca9ba1c9b9,0x9b19b7c19b9b4040,0xf9b61f9bed9b0c00,0x4040a1ca1c9b9b59,0x1ed1ed9bcc9bfbfb,0xc7c17c1eded1ed,0x40a1ca1c9b9b00c,0xeed9b59f9b51fed4,0xb9b00c00c7c17c10,0x9b7c9b4040443ea9,0x1107077c17c0e1ed,0x7f53f95f081d1bbc,0xb1dab63fd4f86c59,0x2d4f86cabab062f1,0x5c5c4c224c0e8b4c,0xc0ebb4c8ab0e4ced,0xc4c62f3b993b1b84,0xc70f70f4c70f20f4,0xe0df95f4c4c2d0e4,0x3b153b94f61d81ba,0xbbb6bb81b6bbb6c1,0xc86cd3f095f6bbb6,0x10486c816c1d4f86,0x4b20b0b2181d9b18,0x6116133103304baa,0xb0b11e34b4b1001,0x2133103304baa4b1,0xc0c4c70f1991211,0x33771b1b9e0df41f,0x1b76f1b5779c8d00,0x881dbbfbfb1b1b8b,0x1ba5f6b1b01b01b0,0xdf390df881b67f1b,0x72b552b10f10f390,0xb2889b557fb7fd78,0x8d76b88786b88278,0xb9bfbfb857f559b7,0x1b88e4f2e86b1e89,0x1b8f4f8b9b9badad,0x728871b1b886f6b2,0xb871bec00884d7ed,0xd7fb7554d78d71b6,0x8d71bec0071b2e81,0xded76f21b6b889c7,0xdf0081b1e61dbbe,0xf8210f10f390df39,0x6bece4f8867f1b57,0xc6bf4f66bbbbeded,0x6ba5f6b1b1b6b6be,0xf8b0df8b0df06b00,0xcab2666b86f31f31,0x5f86c86c05f5586,0xb2f466c006c6365f,0x9441e34b4b69f083,0x91ebb1e31e4b1e59,0xe31e4b1e5390e41e,0x51e31e599441ebb1,0x95e31e91e4b1e35e,0xe0fbfb24d26b551e,0x16bbc0e6bec3e6b1,0x33103304baa4b100,0x1e34b4b299261161,0x222b0e02b2210101,0x2b8c2c2c551144aa,0x10165772b2b5578c,0x17b117b1140f1567,0x70071e104401ea4e,0x2f771144aaab995b,0xe14b114b1e14a2c6,0xc70071e11ea04404,0xf7711aa44ac3c3ca,0xba2ba0e14a8c9a0d,0xb112b7e100b0b0a2,0xaa4a3b2b2c2b7002,0x7712b1e12b1454a1,0x5b1e01e1be410e2c,0xb2e01e11ea7b5b7b,0x1e01e11e01e11ea7,0x9c09c7c4eb4eb1e1,0x5b0513314baa4b00,0xc2d50e00e55b2d5d,0x13444ba4450508,0x1157b7511515115a,0x4544535b1131a31a,0xe03e1a5a5353544a,0x1e01e11ea2d52d51,0x3434e4a45b5d2d5b,0xea2d52d57b5d5d7b,0xe05b3e104f5b2e15,0x1e01e12e4a3e4115,0x7f5d1e01e11ea1e4,0x11ea1e01e177f5d8,0x12e4a3e41e004f6e,0xe01e11ea1e41e01e,0x1e16d7c1a0df7c1,0xe4a441e05e11ea1e,0xea1e41e01e144552,0x1e01e11ea1e01e11,0xe05e12da80df2d5d,0x8b5b2c5b76710161,0x7115b0e104401ea,0x140ea14a12c4e170,0x15b0e195b0e1440e,0x11ea04409b5c5c9b,0x144114a4e170071e,0x4501ea1e14b110ea,0x170071e19b0b0b50,0x1e15114411aa4a4e,0x1e103301ea20b0b2,0x1144aa6b74e16006,0xbc15f8bc01e136b7,0xf6bbcbb851f90f1b,0xc30fa7f5c7f86c10,0xb78b009b6bbc9b87,0x8b77bbbb0e70c778,0x1e08d79c0bcbc0e7,0x222c2c552bbbbc7,0xf1e2b8c8c2b8c220,0x5c18f0bbc9c0df97,0x3b6c028b1d1b4c7c,0x7f552bc6c82bfbfd,0x56cdd6cb3f6cb3fa,0xc50ffbb3ffbabab5,0x89b2b2b558c8c7c7,0x9b5522abb3f289b8,0xe51177aab3fb5f9b,0xc5550f57c774c5d1,0xe52c551e75752b78,0xc6c82abfbfd3b6c0,0x11441e7aab7f552b,0xb2278c4c7c4cab55,0xb220e79b55220709,0xc0e1bc5f6b1b70e1,0xbc0e1b67f1b1d1b7,0x8222b86b6b1b1b4d,0x86c88c8cfb886b3e,0xb9b9b69f0e8e4f1e,0x2b2e81b1b6b6b2b2,0xb5e822b2b21e82b8,0x8c9c8c1e89b2b2b9,0x2b9b2b82b81e6b9c,0xb5e82b6b2b6b2b9b,0xab55bbdd68fbb1e6,0x1e8c50f96f7c7cab,0x61f209b09b229b9b,0x751b52261fc7f2ab,0xf1b7c0e1b99f6b1b,0x856b551d51b51ba4,0xcfb886b858558225,0x4f55a7f26f87c557,0xb56b56b556c5858d,0x1e8585825527e851,0x830f7c30f7c0e86b,0x81e6b7c557c8fb1e,0x6b05f55b7f8e3f1e,0x556b56b1e86c881e,0x5ffb857c86b85228,0x856b1e588555f85b,0x117bc144aa51b5,0x8d79c8d8b8b78b11,0x70dd778b779c78d,0x28b72f8b27bcabbc,0xedddabab18f8b2ab,0xca2f72fed5c72f5c,0x2d2d1e70f51f51f5,0xb72fbb1b872f4c4c,0x3bdd0e972f3b8bbb,0x72f72f4c2d2d4c3b,0x80f3c1ab8b72f15f,0x1b81b1b81e1bab3b,0xe1b1e80e1bc5f3e,0x70f30f4c4c70f8ed,0xb1b1e6b30f70f30f,0xb8a5f1b81b1b8bb1,0x6b4c72f4c72f1b81,0xcd9104401caa1c5e,0xc1ab98f0e19ab,0xadadd0f00f9b9b0c,0xb85e1b9599bdd10f,0x80e1b99f1b1b81e1,0xb830f51f30f51f0e,0x30f2d2d51f8ed0e1,0x15f8f3f0e1b81e6b,0xb1b1b1e6b95f2d2d,0x24c2d1e6b1b81b8b,0x2f4ced20f4c8b28b,0xf70f5c4c5c4c5ca,0xd2d4c2d3e4c2d4c7,0xb8bbbb4cbb1b84c2,0x8b77fd0f5b13b993,0xb8b3bab980f3c15b,0xcaa1cab3b80f3c1a,0xf0e19abcd9104401,0xf9b9b0c000c1ab98,0x9bdd10fadadd0f00,0x3c8bdd15b8b199b9,0x7c5c15c7c12b90df,0x484b8a858c1f3c4b,0xe5288b2551331eb4,0x81e11e41e856b581,0x81e11e41e3b0e50e,0xb5e15e41e11e3b1e,0x4884ba85515151e3,0xb23b3b22e31314eb,0xc8dbbbb3377003b3,0x8b78b771144aa779,0x8b008b75d79c3d8b,0x6d3c81b148f7fa8b,0x3ce7f48f8b25f5b9,0x9b0ea9b1cab3b80f,0x14f19b9b04401c1c,0x9b00f9b0c009b19b,0x5f0b990bdd9b0ead,0xab80f3c79f48f8b2,0x1c1c9b0ea9b1cab,0x9b19b14f19b9b044,0xb0ead9b00f9b0c00,0x81b81b9b999b61f9,0x10f6bbcbb651f90f,0xb8b7c3d15b3b153b,0x21260312b6c197f3,0x3304baa4b86b881,0xadad211260061331,0xabab0c1eab889b9b,0xc1eab77b7b71e00c,0x7b706d1e00ccc8d0,0xb71e08dcc8dcc77b,0x77b74e07b5e077b7,0xa0df30f015f81b5b,0xc31f6bbb6bbbbb67,0x86c2b84b30fa7f5e,0xb78f7ab79b2b7bbc,0xf78d08f78d77ab7a,0xc77b78d79c0c775,0xdd0e75b25b0e70c7,0x9b77b22c2c6d3c8b,0x3d73d778b78bc6f7,0xb78d79c9b7d0f78d,0x79b27b70c70c0e77,0xb1b15b16d3d81b0e,0x5bd0f3d18b88f7b8,0x1b25b6d3d8b98f5b,0x7bbc2b12b17c30f5,0xb12b16d3d183b304,0xf18bc21df7b3b8b2,0x6f5b5b1ca47f3d28,0x5b6d3d8b14f9b04a,0x9bf9b9b8b047b7b2,0xf9b9b38f9b8b9b8b,0xf9bad3c9b3c9bd7,0xb2c0e9b0ead9b9bd,0x5d9b2ab9b0c9bbb9,0x13b96d3c083b9b9b,0xf3c40fdd23b6b19,0x8b89f12c3b9bb6b8,0xd3c8bdd7b7b80f3c,0xc4b0b50b0c0b2c26,0x90c6630c0e32e4b0,0xb8b5f53340e37b0e,0x9b8b9b8b9b2b7b82,0xcc0e9b48fb3f9b8b,0x5b7b7b1c1c6d9b9b,0xb7b425b5bb3f9b5b,0xfd0f58f9b2c28b47,0x77441e1aa7b12c87,0xd0f40ea1a115d58f,0x6f007b171417b144,0xc60e34e4b52525ba,0xb7b9c7b0c21e3670,0xb0b20b2330c0c227,0x10330374b4ba4ba4,0xe311799716116133,0xf40f0b10c10c0b11,0xba0ca4b40fdd0e0d,0xf70f51f0ca4b0c4,0xc1331066070f0c7,0x110c990c1210c122,0xb5b19b18bc3f0e0c,0x1cdd3b3b9b9bdd19,0x9104400ead9ba1ca,0x13b993b10c009b19,0x9c01b1b9b9b5d9b1,0x2775e03370c778d7,0xe31e4b57b852529b,0xb8833227b9b2881,0xb22b2ec22b23b1b2,0x33cbcb4b4b2b5b82,0x9b52664422882b2b,0x6c64e34e4b52521b,0xb19b6c3327b7b267,0xb4ba4ba4b0b15170,0x2611613310330374,0xb30fb7f5ec1e3299,0x14f9b7bbc86c9b84,0x7b7b245b9b6d3d8b,0x164c150b632b23b0,0xf7711444e1aa6710,0xe10440a142ea9bb6,0x54b115b999b70071,0x304b4ba4ba4b0101,0x3329926006133103,0x6b1bbb1b1b1e6bec,0x5b6b86f6bbb6b80f,0x41ea661e6b44bb6b,0xe13e41e91e71e11e,0x5e15e41e11e91e71,0x96710167677101e9,0x4ba4ba0e4b0b20b2,0x600613310e30304b,0x5f8b77e01e8b1001,0x3d1e03e8b78b8bd,0x8b75d5d70cbcbc0c,0x71e8b70cbc79e01e,0xbc6c1e71e08b78b,0xbb3376c77008d79c,0x9b2b14bac7f100bb,0x919b195bf7f16031,0xe9b25f9b61f9b19b,0xa1c9b1ca9ba1c6d0,0x9b15b7b14040cccc,0xdd9bdd9b5b5b0c00,0x4b7c9b02025b999b,0x61331882020a4ba,0xb12b21ec12200260,0xa4ba4b2b2b5b2b82,0x6006133140408c8c,0x6becec0e6b882112,0xb80f6b1bbb1b1b2e,0xba0fbb6bbb6bb4f6,0x70c0c8bab8b661e6,0x70ca1ca1c9c0c0c7,0x9915b770c40400c7,0xbb7bb1e7100175b1,0xb0c0c5b5b0c1eab7,0xbbbab77b7b70caba,0xc0c6d5b5b6d0cabb,0xbcc77b7b70ccc8d0,0x5b75b0c5b0c8dbbb,0x7b7b75b7b5b0c77b,0x8b5b77b736fbb0e7,0x1c7b0e3c15b18b7b,0xb1e940402c7ba7ba,0x7b8b7b719917b00b,0x7ba1c7b73c3c8b7b,0xb991e799404077ba,0x5e8b10017171ab77,0x3d9b3e8b0e77b7b7,0xc77b7b79b3d2c2c,0x77b7b71e8b0cbcbc,0x7b7b8b8b0c9b0c9b,0x1e8b7b77b77b77b7,0x7b70dd17]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w3,w1,w0,w2,w45,w4,w7],[w3,w1,w0,w2,w74,w4,w7],[w3,w1,w0,w2,w106,w4,w7],[w3,w1,w0,w2,w65,w9,w4,w7],[w3,w1,w0,w2,w65,w4,w7],[w3,w1,w0,w2,w260,w4,w10],[w3,w1,w0,w2,w83,w4,w7],[w3,w1,w0,w2,w16,w4,w7],[w3,w1,w0,w2,w9,w4,w7],[w3,w1,w0,w2,w108,w7],[w3,w6,w0,w22,w39,w2,w5],[w3,w6,w0,w22,w2,w105,w4,w5],[w3,w6,w0,w22,w2,w44,w5],[w3,w6,w0,w22,w2,w37,w4,w5],[w3,w6,w0,w22,w2,w16,w4,w5],[w3,w6,w0,w22,w2,w4,w5,w89],[w3,w6,w0,w22,w16,w4,w5],[w3,w6,w0,w22,w9,w4,w5,w10],[w3,w6,w22,w9,w14,w4,w5],[w3,w90,w0,w462,w2,w16,w4,w5],[w3,w87,w0,w22,w2,w4,w5],[w3,w0,w91,w22,w2,w4,w5],[w3,w0,w54,w22,w2,w4,w5],[w3,w0,w54,w182,w2,w4,w5],[w3,w0,w22,w2,w9,w4,w7],[w3,w0,w2,w189,w4,w7],[w1,w6,w0,w92,w2,w9,w5],[w1,w6,w0,w104,w2,w4,w5,w35],[w1,w6,w0,w180,w13,w2,w5],[w1,w6,w0,w13,w39,w2,w5],[w1,w6,w0,w13,w2,w44,w5],[w1,w6,w0,w13,w2,w37,w4,w5],[w1,w6,w0,w13,w2,w16,w4,w5],[w1,w6,w0,w13,w16,w4,w5],[w1,w6,w0,w2,w9,w4,w33,w7],[w1,w6,w0,w2,w9,w4,w7,w35],[w1,w6,w75,w14,w4,w5],[w1,w90,w0,w13,w2,w16,w4,w5],[w1,w0,w91,w13,w2,w4,w5],[w1,w0,w92,w13,w2,w5],[w1,w0,w179,w2,w9,w4,w5],[w1,w0,w104,w13,w2,w4,w5],[w1,w0,w181,w13,w2,w4,w7],[w1,w0,w54,w13,w2,w4,w5],[w1,w0,w54,w13,w2,w4,w5,w7],[w1,w0,w54,w13,w2,w4,w7],[w1,w0,w13,w2,w44,w5],[w1,w0,w13,w2,w9,w4,w7],[w1,w0,w13,w2,w4,w5,w7,w10],[w1,w0,w13,w2,w4,w33,w7],[w1,w0,w13,w2,w4,w7,w35],[w1,w0,w13,w2,w4,w7,w10],[w1,w0,w55,w83,w4,w5,w10],[w1,w0,w2,w37,w4,w29],[w1,w0,w2,w75,w4,w7],[w1,w0,w2,w83,w4,w5,w7],[w1,w0,w2,w83,w4,w7],[w1,w0,w2,w9,w4,w33,w7],[w1,w0,w2,w9,w4,w7,w35],[w6,w0,w22,w2,w9,w4,w5,w33],[w0,w13,w22,w2,w4,w5,w10],[w0,w2,w83,w189,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 73) (nx := stop_x_6) (decHints stop_P 1604 [0x1ca1c9c0c0c71010,0xc77b0e71714040a,0x771e144aa0c7bc99,0x1e140401ea4abcbc,0x107b7bc99bc7007,0x40a7ba1c7b79c3d1,0xb998b7110e77b740,0x195b7b9ebadd8b15,0x8bbc8b18b91131df,0xa1c1e3d8b8ba9f8b,0x14040a1c84f1ca3d,0xb0c000c5b7b5b17b,0x3d3b8b1e48bbc5b5,0xb7b3b41122aa7b44,0xe8b1e73e11e41ea5,0x71e140402ea14a1,0x19197b8b5b998b70,0x1c7b0e3d8b8bbc8b,0x5b5b40407b9ba7ba,0x8b7b000c5b8b7bbc,0x70e17b1144aa5b11,0x140402ea14a8b8b7,0x7e8b5b998b70077b,0x1e3c9b3e94e8bd6f,0xc9b1e91ebb1e3c9b,0x1e9bb9bbb9b2c9b2,0xcf0f7f0f75e91ebb,0xc74b4b74b77c1f77,0xc7708f91f1e70c70,0xf8d1e70c4b0caca,0x9b74b6d3c8c4bfdf,0x4b74b77fd79ba8f7,0x3d3d770c70c0e74b,0x1e79b4b9bc1f6d77,0xfac3dcc4b7c5c8c,0x44b4bac3d8c4bfdf,0x9a0df6d3c4b7c5c0,0x9b91fb3f9bfd1e9b,0xe9bb3f9b8c9b1e4b,0xb44b4b44b9bacac0,0x411aa119b6d7ccbc,0x71414b1a17c6d774,0xbcc004450f40ea11,0x3d8c4b9b4bfdf0f4,0x11aa444e104b4bac,0xe11ea04409b37f77,0x14aac9b3c9b70071,0xa40405c9b5c9ba0e,0x170071e11ea44114,0xb9b19b19b110ea5e,0x9b9b91f9b61f9b19,0xb0ea9bcb7c9b4040,0xc009b14b4b14b4b9,0x8cad5c9b0e19b9b0,0x96f9ba9b9ba9ba9b,0xbfc9bfc9b9b91f9b,0x9baca4b8c9b7c9b9,0xea9b9b46f9b9d9ba,0xb11aa448cad5c9b0,0x40404a3d3d770e19,0xc3c3d70079b12ea1,0xc1e71ea1e11e43d3,0x1a2e19e4a41e11e3,0xfd7fd2e71ea1e77e,0xc80e577c7c7fb7fb,0xf8b722b52b52b876,0x500752b1e52277d5,0xb8b0b85f3d5ab70e,0xced5c0c5c0c1aba,0x70f70f51f0c5cc4f,0xab0c1b0c0c1b0c0c,0xcc2fab0c3b4c0c2,0xd70c0c2d0c3b3b0c,0x7c0c756f77cf0f78,0xb771b70c721e58d7,0x50c3b3b7778fab73,0x750f78ca8f78d775,0x72b2b21e58c77c9b,0xab77c6fab771b70c,0xc4c27c5c2b552bab,0x4f2b27cf0f3b98f4,0xb9b8c9b9b00e53b1,0xb2b2b21e51c1c7c9,0x5543b3b9b9b3bec9,0xb2c6d3d9babdd9b4,0x2f66f3dab17b2ab8,0xea4e128f58fab3b6,0xe70e4553e0df4a41,0x745547e145e11ea1,0x54545454555b5b1e,0x14f459b27cf0f1e7,0x400ea11ea4a0553b,0x1e150b0b9b441150,0x575e1b1e06e17007,0xb755704fe01eab75,0xe1b21b2b252571e1,0xd8d7aa9c8d575720,0x76c179c74c0b0b78,0x8b8b27226c110011,0xbc07040f7bc776c7,0xada1ca1c51f00fbc,0x4c2d2d4c0b00b0ad,0xb0b0e18b0b0b8b1,0xb0e100f3b1b001b1,0x8b9b8b9b40f10f59,0x1c9b1ca9ba1cad9b,0x4f19b9b4040adada,0xb00f9b0c009b19b1,0xc7c9b0b9bab0bdd9,0x8c8ca1c9b1ca9ba1,0x1b001b15510e5040,0xbdd9b0b9b0e19b0b,0xbab19b1ca9b9bab9,0xa1cad9b5ab9b25f0,0x40adada1c9b1ca9b,0x9b19b14f19b9b40,0x5f9b61f9bab9b0c0,0xb9b7c2b2b7c0e9b2,0xb1eab1e1b75571e1,0x1b2b1b2b557552b1,0x72b5572b9b2b9b2b,0xe1b575757573e1b7,0x14040442ea1aa4a1,0x79b18b8b770e19b1,0xbab74fddc21df700,0x1cadadd0fcd1151a,0x1ab17b7b4040a1ca,0xd15b5ab9b5bab1cd,0xcd11ab00c00cab1d,0xa1cadadd0fcd19b5,0x25f9b8b8b4040a1c,0xc00cab1dd10eab9b,0x40444ea14a9b9b00,0x1ab0e1dd9bdd9b40,0xaa1a114a110707ab,0xb13b0e1718b12e41,0xd5c3d5c3d5c3d118,0xc1d5c3d1b1e8b5c2,0x2f2d2d18f1e3b1bb,0xbc1d1dc5f1b1e8b6,0x1d99f1b0e21e3b1b,0x1e8b1b3e3b1bbc1d,0xe11e4a41e23e3b1b,0x9e41e11ea1e71ea1,0xe7ab8b8bab1e79e1,0xbab5e15e46ea14a1,0x5e70b2b0babab8b8,0x71ea1a1e11e4a411,0xe79e19e41e11ea1e,0xd1e7ab8b8b131df1,0x8b17b7b44aa7b0e3,0xab8b7b5b118b17b1,0x3d8b28b28bab5b2b,0x8b18b18b8b44aa1e,0x118b18b8ba9f8bdd,0xd9a0dffb0e8bbc8b,0x4a191f6dc1f5c6d3,0xa15c9b5c9b40400e,0x707f0f1f0f0e14e,0xe1a6e19e4a2e43e1,0xea1e71e5c1e71ea7,0x1e71]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 318 = stop_d_7.length := by decide +kernel
def stop_d_8_0:=[[w160,w100,w3,w1,w2,w4,w5],[w273,w3,w1,w0,w2,w4,w5],[w96,w12,w3,w1,w0,w2,w4,w5],[w96,w100,w3,w1,w0,w2,w4,w5],[w96,w3,w1,w6,w0,w2,w4,w5],[w96,w3,w1,w62,w0,w2,w4,w5],[w97,w3,w1,w6,w0,w2,w4,w7],[w97,w3,w1,w0,w2,w4,w7],[w195,w3,w1,w127,w2,w4,w5],[w274,w3,w1,w0,w2,w4,w5],[w197,w3,w1,w0,w2,w4,w7],[w110,w17,w3,w1,w0,w2,w4,w5],[w110,w12,w3,w1,w0,w2,w4,w5],[w110,w3,w1,w6,w0,w2,w4,w5],[w110,w3,w1,w0,w2,w14,w4,w5],[w276,w3,w1,w0,w2,w4,w5],[w34,w23,w3,w1,w0,w2,w4,w5],[w34,w12,w3,w1,w0,w11,w2,w4,w5],[w34,w12,w1,w0,w2,w9,w4,w5],[w34,w27,w3,w1,w0,w2,w4,w5],[w34,w3,w1,w6,w0,w11,w2,w4,w5],[w34,w3,w1,w6,w0,w2,w4,w7],[w34,w3,w1,w69,w0,w2,w4,w5],[w34,w3,w1,w64,w0,w2,w4,w5],[w34,w3,w1,w0,w2,w4,w7],[w34,w3,w1,w0,w2,w4,w51],[w34,w3,w6,w0,w22,w2,w4,w5],[w34,w1,w6,w0,w13,w2,w4,w5],[w34,w1,w6,w0,w2,w9,w4,w5],[w277,w3,w1,w0,w2,w4,w5],[w139,w3,w1,w0,w2,w9,w4,w5],[w139,w3,w1,w246,w2,w4,w5],[w48,w15,w3,w1,w0,w11,w2,w5],[w48,w8,w3,w1,w0,w11,w2,w5],[w48,w3,w122,w1,w0,w2,w4,w5],[w48,w3,w1,w0,w2,w60,w4,w5],[w48,w3,w1,w0,w2,w45,w4,w5],[w279,w19,w3,w1,w0,w2,w4,w5],[w280,w3,w1,w0,w2,w4,w5],[w111,w3,w1,w6,w0,w2,w4,w5],[w111,w1,w6,w0,w13,w2,w4,w5],[w18,w15,w3,w1,w25,w0,w2,w5],[w18,w15,w3,w1,w0,w11,w2,w5],[w18,w113,w3,w1,w0,w4,w5],[w18,w114,w3,w1,w0,w2,w4],[w18,w8,w3,w1,w25,w0,w2,w5],[w18,w8,w3,w1,w0,w11,w2,w5],[w18,w3,w173,w1,w0,w2,w4,w5],[w18,w3,w1,w6,w0,w9,w4,w5],[w18,w3,w1,w0,w93,w4,w5],[w18,w3,w1,w0,w82,w4,w5],[w18,w3,w1,w0,w55,w4,w5],[w18,w3,w1,w0,w2,w45,w4,w5],[w18,w3,w1,w0,w2,w4,w95],[w18,w3,w1,w0,w2,w4,w138],[w18,w3,w1,w0,w2,w4,w7],[w18,w3,w1,w0,w2,w4,w51],[w18,w3,w1,w0,w2,w4,w10],[w18,w3,w1,w0,w94,w4,w5],[w18,w3,w1,w0,w60,w4,w5],[w18,w228,w1,w0,w2,w4,w5],[w18,w1,w0,w13,w2,w4,w5],[w282,w3,w1,w0,w2,w4,w5],[w283,w3,w1,w0,w2,w4,w5],[w284,w3,w1,w0,w2,w4,w5],[w84,w15,w3,w1,w0,w2,w4],[w84,w12,w3,w1,w0,w2,w4,w5],[w84,w3,w1,w6,w0,w2,w4,w5],[w84,w3,w1,w0,w2,w4,w10],[w285,w3,w1,w0,w2,w4,w5],[w161,w30,w3,w1,w0,w2,w4],[w161,w3,w1,w0,w2,w4,w10],[w15,w17,w12,w3,w1,w2,w4,w5],[w15,w17,w3,w58,w1,w0,w2,w4,w5],[w15,w17,w3,w1,w0,w11,w2,w5],[w15,w302,w3,w1,w0,w2,w4,w5],[w15,w23,w3,w1,w0,w2,w5],[w15,w66,w3,w1,w0,w2,w4,w5],[w15,w113,w3,w1,w0,w2,w4,w5],[w15,w12,w3,w1,w0,w11,w2,w5],[w15,w12,w3,w1,w0,w2,w60,w4,w5],[w15,w12,w3,w1,w0,w2,w9,w4,w5],[w15,w209,w3,w1,w0,w2,w4,w5],[w15,w27,w3,w1,w0,w2,w5],[w15,w3,w58,w1,w6,w0,w2,w4,w5],[w15,w3,w123,w1,w0,w2,w4,w5],[w15,w3,w1,w6,w0,w11,w2,w5],[w15,w3,w1,w6,w0,w2,w60,w4,w5],[w15,w3,w1,w6,w0,w2,w9,w4,w5],[w15,w3,w1,w6,w0,w2,w4,w5,w10],[w15,w3,w1,w6,w2,w14,w4,w5],[w15,w3,w1,w413,w0,w2,w4,w5],[w15,w3,w1,w25,w0,w2,w5,w10],[w15,w3,w1,w0,w73,w2,w4,w5],[w15,w3,w1,w0,w11,w2,w14,w5],[w15,w3,w1,w0,w11,w2,w5,w42],[w15,w3,w1,w0,w11,w2,w5,w10],[w15,w3,w1,w0,w82,w2,w4,w5],[w15,w3,w1,w0,w55,w2,w4,w5],[w15,w3,w1,w0,w2,w94,w4,w5],[w15,w3,w1,w0,w2,w158,w4,w5],[w15,w3,w1,w0,w2,w264,w4,w5],[w15,w3,w1,w0,w2,w4,w193],[w15,w3,w1,w0,w2,w4,w7],[w15,w1,w0,w13,w2,w4,w5],[w15,w1,w0,w2,w188,w4,w5],[w288,w3,w1,w0,w2,w4,w5],[w289,w3,w1,w0,w2,w4,w5],[w291,w3,w1,w0,w2,w4,w5],[w140,w12,w3,w1,w0,w2,w4,w5],[w140,w3,w1,w6,w0,w2,w4,w5],[w295,w3,w1,w0,w2,w44,w5],[w20,w17,w8,w1,w0,w2,w4,w5],[w20,w23,w3,w1,w0,w2,w4,w5],[w20,w12,w8,w1,w0,w2,w4,w5],[w20,w27,w3,w1,w0,w2,w4,w5],[w20,w217,w1,w0,w2,w4,w5],[w20,w219,w1,w0,w2,w4,w5],[w20,w8,w1,w6,w0,w2,w4,w5],[w20,w8,w1,w25,w0,w2,w5],[w20,w8,w1,w0,w11,w2,w5],[w20,w8,w1,w0,w2,w14,w4,w5],[w20,w145,w1,w0,w2,w4,w5],[w20,w3,w1,w6,w0,w2,w4,w7],[w20,w3,w1,w69,w0,w2,w4,w5],[w20,w3,w1,w64,w0,w2,w4,w5],[w20,w3,w1,w0,w2,w4,w7],[w20,w3,w6,w0,w22,w2,w4,w5],[w20,w148,w1,w0,w2,w4,w5],[w20,w122,w1,w0,w2,w4,w5],[w20,w149,w1,w0,w2,w4,w5],[w20,w1,w6,w0,w13,w2,w4,w5],[w20,w1,w0,w73,w2,w4,w5],[w20,w1,w0,w13,w2,w4,w5],[w20,w1,w0,w130,w2,w4,w5],[w20,w1,w0,w157,w2,w4,w5],[w296,w3,w1,w0,w2,w4,w5],[w297,w3,w1,w0,w2,w4,w5],[w201,w1,w0,w55,w2,w4,w5],[w298,w1,w0,w93,w2,w4,w5],[w70,w17,w1,w0,w2,w4,w5],[w70,w19,w1,w0,w2,w4,w5],[w70,w12,w1,w0,w2,w4,w5],[w70,w49,w1,w0,w2,w4,w5],[w70,w1,w6,w0,w2,w4,w5],[w70,w1,w25,w0,w2,w4,w5],[w70,w1,w0,w11,w2,w4,w5],[w70,w1,w0,w2,w14,w4,w5],[w202,w23,w3,w1,w0,w2,w4,w5],[w299,w3,w1,w0,w2,w4,w5],[w17,w12,w8,w3,w1,w2,w4,w5],[w17,w50,w3,w1,w2,w4,w5],[w17,w118,w3,w1,w0,w4,w5],[w17,w8,w21,w1,w0,w2,w4,w5],[w17,w8,w32,w1,w0,w2,w4,w5],[w17,w8,w3,w1,w0,w11,w2,w5],[w17,w8,w1,w0,w2,w9,w4,w5],[w17,w119,w3,w1,w0,w2,w4,w5],[w17,w121,w3,w1,w0,w2,w4,w5],[w17,w3,w58,w1,w0,w2,w4,w5],[w17,w3,w1,w0,w39,w2,w4,w5],[w17,w3,w1,w0,w39,w2,w5],[w17,w3,w1,w0,w2,w44,w4,w5],[w17,w3,w1,w0,w2,w44,w5],[w17,w3,w1,w0,w2,w45,w4,w5],[w17,w3,w1,w0,w2,w74,w4,w5],[w17,w3,w1,w0,w2,w134,w4,w5],[w17,w3,w1,w0,w2,w61,w4,w5],[w17,w3,w1,w0,w2,w4,w5,w29],[w17,w3,w1,w0,w2,w4,w5,w51],[w17,w3,w1,w0,w16,w4,w5],[w17,w1,w0,w2,w75,w4,w5],[w203,w12,w3,w1,w2,w4,w5],[w303,w3,w1,w0,w2,w4,w5],[w304,w3,w1,w0,w2,w4,w5],[w305,w3,w1,w0,w39,w2,w5],[w23,w30,w3,w1,w0,w2,w4,w5],[w23,w204,w3,w1,w0,w2,w4,w5],[w23,w12,w3,w1,w2,w4,w5],[w23,w8,w3,w1,w0,w2,w5],[w23,w21,w3,w1,w0,w2,w4,w5],[w23,w32,w3,w1,w0,w2,w4,w5],[w23,w3,w1,w0,w2,w74,w4,w5],[w23,w3,w1,w0,w2,w9,w4,w5],[w23,w3,w1,w0,w2,w4,w5,w33],[w23,w3,w1,w0,w2,w4,w5,w51],[w23,w3,w1,w0,w2,w4,w5,w10],[w306,w8,w3,w1,w0,w2,w4,w5],[w307,w3,w1,w0,w2,w4,w5],[w308,w3,w1,w0,w2,w4,w5],[w19,w43,w1,w0,w2,w4,w5],[w19,w53,w3,w1,w0,w2,w4],[w19,w118,w3,w1,w0,w4,w5],[w19,w3,w1,w0,w2,w4,w5,w95],[w19,w3,w1,w0,w2,w4,w5,w7],[w19,w3,w1,w0,w2,w4,w5,w194],[w19,w3,w1,w0,w2,w4,w7],[w19,w3,w1,w0,w16,w4,w5],[w19,w1,w0,w13,w2,w4,w5],[w19,w1,w0,w2,w75,w4,w5],[w309,w3,w1,w0,w2,w4,w5],[w30,w26,w3,w6,w0,w2,w4,w5],[w30,w27,w3,w1,w0,w2,w4,w5],[w30,w3,w1,w6,w0,w2,w4,w7],[w30,w3,w1,w6,w14,w4,w5],[w30,w3,w1,w69,w0,w2,w4,w5],[w30,w3,w1,w64,w0,w2,w4,w5],[w30,w3,w1,w0,w55,w2,w4],[w30,w3,w1,w0,w2,w4,w136],[w30,w3,w1,w0,w2,w4,w137],[w30,w3,w1,w0,w2,w4,w7],[w30,w3,w1,w0,w2,w4,w159],[w30,w3,w6,w0,w22,w2,w4,w5],[w30,w1,w6,w0,w13,w2,w4,w5],[w312,w3,w1,w0,w2,w4,w5],[w313,w3,w1,w0,w2,w4,w5],[w113,w8,w3,w1,w0,w2,w4,w5],[w113,w3,w1,w0,w4,w5,w10],[w114,w3,w1,w0,w2,w4],[w114,w3,w1,w0,w2,w4,w10],[w206,w3,w1,w0,w11,w2,w4,w5,w10],[w206,w3,w1,w0,w2,w4,w5,w10],[w163,w3,w1,w0,w2,w4,w5],[w318,w3,w1,w0,w2,w4,w5],[w164,w1,w6,w0,w13,w2,w4,w5],[w208,w3,w1,w0,w88,w2,w5],[w208,w3,w1,w0,w2,w4,w5],[w38,w1,w0,w2,w45,w9,w4,w5],[w38,w1,w0,w2,w74,w4,w5],[w43,w3,w1,w0,w2,w4,w7],[w43,w1,w6,w0,w92,w2,w5],[w43,w1,w6,w0,w2,w9,w4,w5],[w43,w1,w6,w0,w2,w4,w5,w10],[w43,w1,w6,w2,w14,w4,w5],[w43,w1,w0,w13,w2,w4,w5],[w43,w1,w0,w11,w2,w4,w5],[w43,w1,w0,w2,w4,w5,w7],[w43,w1,w0,w2,w4,w7],[w43,w0,w22,w2,w4,w5],[w321,w3,w1,w0,w2,w4,w5],[w26,w53,w3,w0,w2,w4],[w26,w53,w3,w0,w2,w4,w5],[w26,w21,w3,w6,w0,w2,w4,w5],[w26,w3,w6,w0,w2,w9,w4,w5],[w26,w3,w6,w0,w2,w4,w5,w33],[w26,w3,w6,w0,w2,w4,w5,w10],[w26,w3,w0,w13,w2,w4,w5],[w26,w3,w0,w2,w4,w5,w7],[w26,w3,w0,w2,w4,w7],[w26,w0,w13,w2,w4,w5],[w12,w216,w3,w1,w2,w4,w5],[w12,w116,w3,w1,w2,w4,w5],[w12,w8,w21,w1,w0,w2,w4,w5],[w12,w8,w32,w1,w0,w2,w4,w5],[w12,w8,w3,w1,w0,w11,w2,w5],[w12,w8,w3,w1,w0,w2,w79,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 16194 [0xe34b6e3861dfbd33,0xb41e34b44b41e546,0xe51e31e59494bb4b,0xe95e31e91e4b1e35,0xe3a0e3230300e31,0x303e300e323034b,0x4b5e51e35e543363,0xe31e91e4b1e34b44,0x5e344944949b49b1,0xa35353351df731e9,0x1e57370e303404b3,0x97677637334b74b7,0x3020f3e374b4b7b9,0xe3eb3434b34b3535,0x63e31e4b1e593bb0,0x9334b94b4b1e9677,0xdf734b3a35350e39,0x7557370e303409c1,0x4b74b3c74b71e51b,0x76776370e374b4b7,0xe370e37b7b70e97,0x404d0c34b34b3535,0x3e4b1e593bb0e303,0x93397b2e967763e3,0x1caa1c9b9b337b0e,0xdf10440bc1df9b9b,0xc9b0e09b9b19b4b1,0x9b9b8bcd9bdb1df0,0x9b84f9b8b9b8bb2f,0xbad3c9b3c9b74f1e,0xe9b0ead9b9bd0f9,0x2ab9b31f9bbb9b2c,0xa0e98b999b9b5d9b,0x919094949091c0e9,0x9909001e910e9daf,0x5f7e8b0e95f1dfbb,0xe3c9b98b2e94e8b5,0x9b1e91ebb1e3c9b1,0xe9bb9bbb9b2c9b2c,0xd1df47e15e91ebb1,0xe71e11e41ea96e1a,0x91e71e11e4a41e91,0xe11e95e15e41e11e,0x1a0e1a0e120e10b0,0x160e103e100e140e,0xe91e71e11e41ea91,0x1e11e91e71e11e41,0x8b0e98b4e97e15e4,0xf9195e01c0e9a0e9,0x1e8b1e09010e9ea,0xe01e91e078b8b71e,0x1e03c073c3c703c1,0x1e91e063fce01e9,0xc646440c0062e09,0xcafca0c4b2d0c00,0xc0e30c104404b4b,0xc20b0b25d0e0c41,0xb0c64c0e0ced5c5c,0xd2d2d2992660c0eb,0xe0c70f0c2d70f2d5,0x4c4c1162d0e0c2d0,0xc4c114c64c6451df,0xc0cb4b4c0ea4c4b4,0x2c4c1331004c0e44,0xc224c0e0b4c22c4c,0x60c0c4c4ced5c5c4,0x4c2992664c0ebb4c,0xf70f4c70f4c2c2c,0x41f4c4c2d0c4c0c7,0xea0c4bab0c4c0df,0x1df0c0c116cb4b0c,0xe40c0110c60c6ac,0xc32c1df30c1000c,0x20b0c0b2ab0e0c11,0x5c0c0eab40f0b20c,0xf0c5c81f0ced5c0c,0xe0c70f0c70f70f51,0x6bbbb0cbb660c4c0,0xc2d0c220c0e90c2,0x2fa4c4b4c4cc3f2e,0x133104404b4b4ca0,0xbeb4c336334c6eb6,0xb22c4c2c4c2c4ce,0x5c81f4ced4c2c0b2,0xc70f70f5c4c5c4c,0x2d2d0c0c2e4c0c2d,0x9926bbbb4cbb664c,0xe1a0e121e1001e12,0xe103e100e140e1a0,0xb3e11e41e3b91120,0x91e71e11e41e91e3,0x21e97e15e41e11e,0xa0e8003b242443b0,0xe08618ec104401c8,0xcfb20b0b21b86680,0x2b5bb559b88fb9b5,0x9b6b3e8ec299252b,0x5ec186b8894f9bad,0x2b51b41f01544f11,0x4f2b544f8bb82bbb,0x5a115251125b20f9,0xc2b7b544f0e51154,0xbab52b52b55fb2b5,0x2b8c22b7b282b6c2,0xbec3b11255b2e52b,0x1c8a0e8113b2823,0x6680e08618ec1044,0xcfb2280e0bec21b8,0x52b889b559bfb5c5,0xad6b3e8ec29922b5,0x15ec186b889b9bad,0xf5dd51b0c015dd1,0xbbb8bb2b9b2b87c3,0x1c9b9bab65f9b2b6,0xbc1df9b9b1191caa,0x1df10440119b99b9,0xcd9b10c009b19b4b,0xb26f9b9b8b119b9b,0x3f1e9ba4f9b8b9b8,0xd0f9bad3c9b3c9bd,0x9b2c0e9b0ead9b9b,0x5d9b2ab9b31f9bbb,0x50024b5fc0e59b9b,0x350540e052523b9b,0x50b20b21b5600653,0x7c9b9bfb5cfb7b2e,0xb0e99b282b2b83e5,0xcb2ba0e2b8855226,0x12b22b23bec2b112,0xb600612bec104401,0xb22b20bec0b21b2,0x5cfb5cfb5b1e2bec,0x582b2b52b2b58c8c,0x8b99882b2b299285,0x94949091c0e9a0e9,0x900e910e9daf9190,0xb1e90b919bb90,0xb0e94e8be3f7e8b,0xe3c9b1e3c9b90b99,0x2c9b2c9b1e91ebb1,0x91ebb1e9bb9bbb9b,0x91994942e9a9987e,0x990b91962e96910e,0xb0e94e8ec7e8660b,0x1e91e85e3c90b990,0xe91e820f5d20f65f,0xb9b110e9b5e91e81,0x40119b3c9b9bf0f9,0x9b7f1df11caa1c04,0xf0e9bcd9b0c009b1,0xe9bf3f9bfd9b9bf0,0x8c9bfb8c0e9b91f1,0x3c9b9b31f9b30f9b,0x9b7c9bacac9b9b3c,0x1caa1c8cad9b9b7c,0x3bab9b53b9b3b115,0x19bdd19b9b044011,0x9b5c9bab9b0c009b,0x7c9b9b50f9b8cf0f,0x1d1b2b2b21e58c8c,0xb9b26fab9b3b1b9b,0xb5b552b552b3b3b9,0x2523bdd525a5b9b9,0xb7b5dd0e51515545,0x5cfb7cfbfdf3f5cf,0xb52b52b0e58c7c7c,0xe3f7ba4f286c6c82,0x7b0e52b1e5227b7b,0xa0e120e10b0e155b,0x3e100e140e1a0e1,0xe11e41e2b91160e1,0x1e71e11e4a45e2b1,0x11e97e15e41e11e9,0x115ca1122110b0b1,0x81712c7b0e1414ba,0xe17b1144aad2f7b1,0x402ea14a7b7b770,0xe15b995b70077b14,0x1eabd96e1ad1df4b,0xf4a41e91e71e11e4,0x1e91e71e12e47d0d,0xdc02e96e15e41e1,0x1e0c0f09d0801b06,0x6b0707b066005b6b,0x7b7b6b27b26b201e,0x7b2e0cc6b6d0e06b,0xb00606b026b6b200,0xe07c09d085001b1,0x6b2006b07050606b,0xb20e6b7b7b6b27b2,0x2d0df00e6bec6b26,0xb0b5006b2e08c6b,0xb665b070775b0605,0xeb615513b3bebaae,0xb3b03b044666b0e7,0xcb6bfccb3b3b6b3,0xbeb2992442002044,0xc9591b5443b443be,0x3909073397b94b93,0xb299697647b40303,0x7b7bcb7b0e3c3b23,0xb7b0e97b994040fc,0x207b0227b997b7b6,0xb856b0e0b3b52002,0x73373b3b4b5c5c4,0xe65b06b05b6b5b06,0xb3b403b03b0c6770,0x406bcbfccb6d0c3,0xb7b20203b3b0c3b4,0x3393b3b29923b3b7,0x51b1b5335b009007,0x6133103304baa4b,0x7b77b2b7b72b4460,0xe975b440e7447b7,0x1e17470e49c0c0e7,0xe1a0e1a0e121e100,0x1160e103e100e120,0x91e3b3e11e41e3b9,0x1e91e71e11e4a41e,0x19b51e95e15e41e1,0x3b1194baa4b59b0e,0x10540113b2593b9b,0xb8bab9b0c009b133,0xbdd0b8b9b8b0b9b0,0xbad3c9b5c9bab1e9,0xe9b0ead9b9bb4f9,0xe99b3b1b9bbb1b2c,0xc9b9b5d9b3b3b9b0,0xb3b9b3b119b1caa1,0xb9b0440113bab9b9,0xf9b0c009b19bdd19,0xf9badf0f9b5c9b40,0x8b1e9b0ead9b9b04,0xb3b1b9b1d1b44f9b,0x9b3b3b9b9b36fdd9,0xb1e9bdd9b9ba80df,0xb9dbb81b1b86006a,0x7b6b7b6b7b0c0fb,0xe6bbb5b5b05b5b0e,0x770e6b446b242420,0xb26b6b21e79c0e6b,0x630dcdc765b6bbb5,0x77b07b77b7871b83,0x6b7b0e7262027260,0xe737b37b232726b,0x2779c78d76b7b77b,0x54450e47b0e72277,0x435351e37e44b2e4,0x1434234343434343,0x8b58b545454b58b5,0x9bb4bbb4b1e49595,0x120e13111e95e41e,0x140e1a0e1a0e120e,0xea1e270e173e140e,0x15e21e72e1211e41,0xe11e71e11e41e21e,0xc2b66b6b61e11e41,0x9d9d8c82b6b0e1be,0x6b02b2b006b6b08c,0x46b24242776b9c6b,0xe6bec6b26b20e6b4,0x766b6b9c6b1e77c1,0x771b1b7566777b6b,0x76079c07c79d785,0x336b232727755776,0x77ec76b72726b6b7,0xb552e79c77c76b6b,0x7b1612b0b0b2b6,0x1cfcfc1c667b101,0xb0e0eb63b3b02b2b,0xb3b3b42423beb666,0xb3b133124424baa4,0xb3beb3beb6b29923,0x7b40e1211a150e13,0x4421211aa317b0e1,0xaa4a1a117b7b7711,0xb5b4420e1717b131,0x91168e105e1a6e15,0x41e91e73e11e41ea,0xe41e11e91e71e11e,0x1e10ce11e928e15,0x1e71e11e41ea97e1,0xe91e71e11e4a41e9,0xe11e928e15e41e11,0x97e105e1db40e1a6,0x41e91e73e11e41ea,0x1e11e91e73e11e4a,0x50b0b51e928e15e4,0x3b3b7b77b74b77b7,0x77626217127b2161,0x3b3b12123366777b,0x31314eb46ba4ba4b,0x3b2992333b333b0e,0x900fe143e1a3e13b,0x1e91e71e11e41ea0,0xe11e91e71e11e4a4,0xb20e12e98e15e41,0x27e175e142e1a3e1,0x1e11e45e23e15e20,0x11e51e41e11e51e7,0x8b0e18b0e11e528e,0xe1bd41e1a0e1a0e1,0xe191e170e103e101,0x91e71e11e41ea001,0x1e91e71e11e4a41e,0x82e12e98e15e41e1,0x64e16ae142e1a11,0x41e91e71e11e41ea,0xe41e11e91e71e11e,0x142e1a3e12e98e15,0x1e31e21e15e2039e,0x41e11e31e71e11e4,0x454952e33e11e31e,0x4945b9900e404949,0x55b5454b58b50e39,0x44b95958b58b5533,0xb4bbb4b4b334b5b4,0x945b45b4335b1e9b,0x923931435b35b494,0x7b3e94b2e959951e,0x54b58b50e360e969,0x958b57553358b58b,0x4b334b3c4b3c4b95,0xb7b337b1e96b774b,0x7b737b7b1e96b776,0x10b0e11e92393193,0x40e1a0e1a0e13b0e,0xb91170e103e100e1,0x1e91e3b1e11e41e3,0xe11e91e71e11e4a4,0xe1a0e12e97e15e41,0x10b0e100e140e1a0,0x3b1170e103e13b0e,0xe71a1e11e3b1e4a4,0xe15e41e11e41e3b1,0xb4252e3b7e15e3b1,0x4b0e4a0e4250b40,0x12e0141e3143e01,0x53351e04b58b52e,0x1e043341e095951e,0x51e0334334de01e9,0xe9a0e9250b90b91,0x3190912b42b094b,0x50e3690909691903,0x553352b52b53b53b,0xc2b2b4b95953b53b,0x9bb4bbb4b4b334b3,0x2bbb2bbb2b337b1e,0x933937b37b2b92b9,0x9250b90b9151e933,0x94949094b0e9a0e,0x329190929191e319,0x353b53b53b53b50e,0x4b9559553b53b553,0xbb4b4b334b3c4b3c,0xb6b7b337b1e96b4b,0xb7b37b7b1e96bbbb,0x9000b3e933933937,0xe91e25e91e2390,0xe293937e93e29909,0xe1b3c7b7b2e3c01f,0xb20f7b7b46f1bbb1,0x1191bbb2e1bbb1e1,0xb511511292c927b2,0x20f133104404baa4,0x5c4b20b0b2337b00,0xbbbb1b7b2c334b5c,0x7b4c227b0e92c21b,0xf7b0e37b32c4b4b,0xb21194baa4b51152,0x3104401122b2b927,0xbdd0b2337b000c13,0xf5c4b7bab0b2ab20,0x4b4b5c6d6d4b3c47,0xbbbb1b7b2c337b6d,0x37b227b0e975f21b,0xb991e246f7b332c3,0x9121e31394942e93,0x1e35e20321e3131e,0xb1e31e4b323e31e2,0x31b9e31ebb5e31e4,0xa0e9250b90b9251e,0x319091949094b0e9,0xe36919096919030,0x53358b58b54b58b5,0x4b4d4b95958b58b5,0x6b4bbb4b4b334b3c,0xbbbbb6b7b337b1e9,0x33933937b37b1e96,0xba9a4b91e53431e9,0xb910e3135b10e494,0x59e34334b6e35b95,0xe34b444b1e51e35e,0xe345b45b1e31e4b1,0x3910e41e9a991e51,0x391e3131e9191e31,0x44b1e31e51e35e50,0x5e34b31e4b1e34b4,0x1e09e343e34bb4bb,0x4baa4b52d2d51771,0x9c076f71e05b1331,0x5b0708d7b772e070,0xb050c0c0d60d60e0,0xb0c2d060c06bb803,0xb0e00c337b5b0e37,0xf0c0e0c0f09d0801,0xccc0c7b07b07b011,0xb7b0c5b0072e07b9,0xd50301460403365,0xc440c4b0c0d4b50c,0xd5b5b440c0e37b40,0xf7bac7b23b3b27b4,0xe07b65b5b0660c0,0xd0c7b9c0990667b,0x4d5b7b7b0c0c5b5b,0x608f660e06005b7b,0xe0c0f9e01e61e04e,0x1e01b81b822e0dc5,0xf1e01b81b81b81b8,0xb9c01f13f9c02e0d,0x85f2e06b01f13f6,0x1b3366b9cc4f6b1e,0xb50b0b5331b64644,0x1b49b441b4b1b5c1,0x23b1b3b3b441b0e3,0x220c0f7bac7b200,0x92661b0e07b63b3b,0x1b7b9c3b3b5d3b29,0x3b7b1b9c1b5b5b9c,0x90404490303b3b1b,0x4494b93c9598b533,0x3b3b2995b94334eb,0x69902203c7bac7b2,0xb3c2002667b0e07b,0xbb9c5b5b7b9bb3c7,0xdf70d697b1e97b7b,0x75b41f2cf7676551,0x71b80073341f735b,0xdc7767b7c0f79d78,0x8d79c8d7b7bb73e0,0x707085f707078d,0xb0c137760d65b0e7,0xc518a0f105b41f6b,0xab3b2251df3320f4,0xd11620f5b041f81d,0xf0d20f1173760d70,0xd11e01caa1c0d20,0xb3b20e00d11770d7,0x26078e0c0f7ac723,0xd072e08d20f0299,0x604e6e51df5e60e0,0xf7871b80e01e606,0xe074d00c0f8d78dc,0x1b81b826b766f272,0x1b81b8781b8081b0,0x1f8d8de1f704d4d0,0x4d006be1f8d6b7e,0xc6b7d4f76b04d070,0x3b023b0d60d650c0,0xb0b529bb681f3c08,0x1176760d71b11650,0x3b15511e01c1ba1b,0xf7ac70e3b23b20e0,0xe01b2c029927e0c0,0xcca1df0e03b072,0xb70c0606cc1df00c,0x1b01b0e07330c73a,0xbf0c0f9d09d00808,0x72e08d78d79c007,0x7b0057fbb007060e,0x5b0e71e071e0706b,0xf6d3c81b137760d6,0x500c0c7b7b9bb620,0x1df330c18a0f140f,0x8b1d82c6d3d23bab,0x190d146fab00c7b2,0xb6b6dac23b130113,0x4b52d2d500c5b29b,0x170e37b110014baa,0x77b2e05b7b337b1,0xb7b1c0df7b8d77b0,0x73e076f7b07008d7,0xd2b0e05b07b5b70,0x70116cbaacb2b0c,0x70c1eb44eb110376,0xb23b20e75b11770d,0xc8d79c0c7c0fac73,0x60070660e7066070,0xe70c75b0070e970,0xb2426b26b6b0e75b,0x86b6b06062e6b446,0xc0f6bbbcc6b1b81b,0x2d4f6bbb6b9dbbbb,0xbb6b06b06b026b6b,0xb6b5b05b06bbb95f,0xb0b5bb6b0e5bbb5,0x169b441bcb1ba1b5,0x51b0e176760d71b1,0x23b73b3b1175a0f,0xc8d3b73b3b07203b,0x2071b8d77c0fac79,0x6673b3b71b75b20,0xb77223b0e9726007,0xb0e35b2d2d3b3b73,0x8000d67b69c337b5,0xc0f9c7bcc9c1b81b,0x9d7b9d7b7b7bf7b,0x7b9c5b2e00e7070e,0x26b21e6b1e7b005b,0xc61e06b7b7b6b27b,0xb9c6d1b81b86b6bd,0x9dbbbbc0f6bbbcc6,0xb6b2000e7b07b0e0,0x56fbb6b66b66b626,0x6b6b007b77b76bbb,0x6776b0e37b20e32,0x87b6b6b7bdc33603,0xc0f7bbbcc6b1b81b,0x7bbbc4f6b9d7b7b,0xb27b6b27b6b9c07b,0x9770e7b77b70d7b6,0x1161e01c9a98b98b,0x91970e196960d79,0x3cac75b03b23b20e,0x29922e06078e03c7,0x92b98b2b0e00e907,0xd79110eb449cb9a,0xb299791970e19090,0x3c3c98b3b2723b73,0x3c77c0f73cac7ac7,0x79979c75b202073c,0x77270e0926007066,0xfc9598b5979970e9,0x33969643341e04b9,0xb23b20e0975b9336,0x7bae03cac5b5b3c3,0x929922e0605b990,0x4b1bfc1b50b0b50e,0x6331b61b643341e0,0xb3b2e03beb7b1b33,0xac7b7bc0f3b23b23,0x22e0601b01b8e01b,0x4b52d0d50e03b299,0xe37b7b1e04bfcfc,0x36335b17b6eb7b0d,0x23b20e07beb7b0d3,0x8e06dac7b7bc0f3b,0x7b29922e0607b07b,0x3e00e9fc993e20e0,0x1e27e0200e9a0f99,0xc1e01e21e01e21e0,0x1e91e01b01e3c03,0x93e0901e91e01bce,0xe9a0e98b0e98b0e,0x10e9eaf9195e01c,0xb71e01e8b6e01009,0x3c1e01e91e078b8,0x1e91e03c073c3c7,0x3e0901e91e057fce,0x3b5e01c0e1ba0e1b,0x1b173b3b0b3b0b0e,0xf5e03b0171b1ba0f,0x78d8d71e3b04e0d,0x3b00fe01e3b1e01b,0x1b01e3b1e03b01e,0xb1b82e03b01e3b1e,0x841b1b8eb1b1b8a1,0x171b80d1b18eb1b4,0xb73e3b0b3b0b0e3b,0x78d3d73d9c9c42f3,0x1e3b80d771b81e3b,0xd771b81e3b79c9c7,0x3b80d771b85e3b80,0xe10b0e10e3b701fe,0xe140e1a0e1a0e120,0xe190e160e103e100,0x661e11e41b81b800,0x1e11e41b81b80e67,0xe41e61e11ea1e61a,0xe10e67661e162e11,0x1a0e1a0e121e1001,0x120e103e100e140e,0x5453b53b500e190e,0x1e43b53b51e63e14,0x61e11e3b1e61a1e1,0x3b661e162e11e41e,0x5b0b5b0b5b25b0e6,0xb4b5ba5ba5b4b5b2,0x5b15b05b15b45b05,0x5b05b65b15b05b0,0xb05b95b35b05b65b,0xb1ebb1e7b1e5b1ee,0xbde5b1ebb1e7b5e5,0x53a61df737e5b1e7,0x7b370e303404b3a3,0x34b74b750b0b55b3,0x4b3b77b3b6776373,0xdf734b3a353e374b,0xb37b370e303402d1,0x74b70b0e50b70b55,0xe374b4b74b74b5c,0x77e4f7b73b677637,0xe1b22b3370e33b3b,0x6c9bfd6c4b9b22b1,0x9b36c6c9b0e64b6c,0xb6c26b62b622f6c3,0x1b2b1b2b26b8b9b8,0x660661b2b1b2e2b,0xb2b30f9b1b2b1b2b,0x30f8c30f8c9b30f2,0xb2b9b6b8cbc6b1e6,0xb2b6b0e62b0e62b9,0x666bbcbc6b1e62b9,0x2e5750b20b20e66c,0xb5546c50b5d550e0,0xc71e575fb55c50b0,0x1144aa258b288556,0xb558c8c58c2d5d55,0x430e4003559b9b52,0x81e401c8a8110083,0x86b86680e0864800,0x4a44b2240e0b426b,0x28b4232b431330e1,0x6ba5f1e81481448a,0xf2b2b86b481149b8,0xb2b0e02b72b72b7c,0xb0b12b16c10b12c2,0x2b2b72b55fb2b5c2,0xa22b8b2882b2b6c7,0xc2b8c2c2c551144a,0x18772b2b52b52b78,0x86180440a8a8111b,0xb0e16b86b86680e0,0xe14131a1a120e10,0x181448a218b12b13,0x8141a186bf4f1e81,0x4585853a1df18187,0x53b588588510b145,0x55e143e1fda0e13b,0xe11e41e169f3b0e1,0xe15e41e11e3b1e81,0x334b2e30b331e3b5,0xb52e0b50b0bde34,0xb52e0b10e3130b1,0x1e32b442b0e0b50b,0xb1e31e3b1b4b4b1b,0x3b5e342b42b42b42,0x77abc81df7ab771e,0x6c76c0baa0eab0e0,0xabab55114470b70b,0x7c7c7fb7fbfd75c7,0x78872b2b5578c8c7,0xb2277bc8b7286c0e,0x82b0e80e79b2b552,0x82bf81df0e82b82b,0x2b882b1b881e2b0e,0x822b42b2823e86b8,0xb4e86b5e842b482b,0xc30f8c9b2b2b9b8f,0x4f2e86c881e6b9c8,0x2b6b2b9b2b9b1e8f,0x585850e81e6b2b6b,0x58851b8592f1e858,0xe8585825527e86b8,0xe88d7c9c7c0e86b1,0xf1e81e6b75578fb1,0x86c881e6b75578a5,0xb20b21e57557571e,0xb1144aa2c550e050,0x2c556c56c0b50b50,0x8cfd55c55fb5fb2c,0xe52b2b52b0e52b8c,0xb128b5256c755882,0x510b14545a5a5010,0x1a113b56b56c8578,0xe40e18b1128e142e,0x3baa3b87781a1e11,0x73b1e182e15e41e1,0x7d1df19b1ea113b8,0xf79b0e07719b0440,0x1df9b0c1df9b5b1d,0x8b18b05f19b1aa7b,0x19b86f77119b1441,0x41a14a1d0f1a3d1a,0x530e1427b17170e1,0x8d1df730034b34b3,0x30e01e30340e01e3,0xb70b254b7b37b366,0x7b853533540b2520,0x1331334b4b74ba75,0x118833277b282b41,0xb04401b12ba2ba2b,0x6b2b662b0e02b612,0x2120b10b12ba5b2b,0x12b6b82b112b1441,0x18130e13141a11aa,0x7b0e16b18114218b,0xb1e407b1c8b1ea8b,0x8b78b7bd2f8b7b08,0xbae1dfbc8b8b0700,0x1ea0e8b97b98b8b7,0x18b7b118b1e48b8b,0xe8bbc8b778b8b18b,0xeb1aa1a3d443d9b3,0x49b1441a8ba8ba77,0x17b1717147b48b47,0x2df19b1178b78b7b,0xe07719b1ea044000,0x9b37f9b8f1df79b0,0x1fd19b77f19b191f,0x9b37f77119b1aa44,0x3d117170e14ba141,0xa1e144ac1f6d113d,0xe301e34b330b33,0x20b20e0b51e0bae3,0x55e0b50b10e3130b,0x1b4b4b1b1e31e40b,0xe3b5e35e41e31e3b,0x42e579e50e0bbe51,0xe57552e155110e5,0xba3b1e81551a44eb,0x6b43b484815513b6,0xb883b51515115114,0xb1e36600fe30b333,0xe3130b52e0b51e0,0xb51e0b10e0b50b1,0xe31e3b1e81e31e4b,0xa1e3b7e31e3b1e81,0x9b11044060f19b1e,0x9ba02df79b0e0771,0xf1a77f1a1ab9bab,0xb1125151a1aa4a15,0x3b1105fab1171712,0xab77119b1e14543b,0x1010b14545a5a59b,0x3b5ab5ab7577510b,0x1e71a4e1a111e4a4,0xe142e12113baa3b,0x3b8e18b1185e15e4,0x51ceba5aa1c53b77,0x50e0b0e102b45440,0xf1bab1b0500ab71b,0x9b0e3b50e3b5a12d,0x58c1a2e0ba7c447c,0xb1e3b1b771b18c5,0x2b152b5120b0b20b,0xb0b1143b43b4741b,0xb3b5e0b80b10b10,0xb82b1e3b51515151,0x882b882b2b442b82,0xb82b882b882b0e0b,0x40e8a889b449b3b2,0x3b6b6b3b1e848c9c,0xb4484481e4248248,0xb0e0b14881446b43,0x46b484843b888b83,0xfc82b3b886b83b3b,0xb80b00e2b02b882b,0x2b66882b8862b1e0,0xb9b2b2b9b3b2b3b,0x3b1e85ceb5ceb82e,0x2b9b20b0b20b0b1e,0x3b2b3b2b82b82b9b,0xe0b80b10e0b10b2b,0xe35e3b1e80b3b5,0x3034b0e3a0e31303,0xe3630303e300e32,0xe32e0b51e0b20e34,0xe4b0b55e0b50b0b2,0x1e3b1b4b4b1b1e31,0x31e3b1b9b5b1b1e3,0xe310e360e31e3b5e,0x300e343034b0e3a0,0xe390e363303004e,0xe0b50b0b2e35e0b2,0x3b1e81e31e4b0b55,0xb7e31e3b1e81e31e,0x1ab11e4a2ba2b1e3,0x2bab72b772b1e10b,0x1a0e11e4a48b2b8b,0xa1e71a3e1fb1a1fd,0x40e141e15120e11e,0xf8b1e180e173e15e,0xe71e18b4e121e187,0x10b1a0f11e4a8a81,0x8b88b8a0f887881e,0x781a3e1a1a0e11e4,0xe43e14140e11ea87,0xe18b0e120e153e15,0x8780e18b1182e120,0xe515517e520e5257,0xe543e50e140e548,0xe5411e420e545254,0x511a7ba5ba77eb10,0xb515151515e41415,0x517e520e52577b75,0xe540e570e578e515,0x20e575250e10e570,0xba7b1e81551a44eb,0x47b47b48481551a7,0xe11e851518115511,0x5452b52b511212b0,0x2b52b52b52b51e14,0x173e1511a0e1a0e1,0xe4a420e15b0e180e,0x4142e11ea1e71e11,0x4242b4241e75e15e,0xa0e45e2b5e41e2b4,0x414545411e4fb0e4,0xe85e420e45b42484,0x51e89e487e41e5b1,0x121213b13b0e1a5a,0x5ab575751e145451,0x11fb1a1ac1a0e15b,0x1ea1e71a1e11e4a4,0x8b1e180e173e1511,0x5e42e141221e197f,0x822b82b82b1e75e1,0x842b442b3b822b3b,0x2b82b882b882b42b,0x49b449b88fb8a1e8,0x5b6b6b5b1e84ebeb,0x280e414585814788,0xb440e83e420e88b8,0x85b46b4848445b45,0xe1454585850e86b8,0x858858853e1213b0,0xe83e1a1a0e11e485,0x5e43e14140e11ea1,0x21e1a7f8b1e152e1,0x5e50e87885e18112,0x1e47e520e5251551,0xc5a2e5fb5fb51551,0x5141a5ba5ba77eba,0x5151510e55e42e15,0xb0e520e570e58551,0x20e400275b75b255,0xe401b81b81100824,0xe60e08614410081,0xfb22480e421b81b8,0x8b421e61550e14a4,0x81b0e686114481b2,0xe360e366b661149b,0x2fe04b0e3a0e310,0xe01e0b20e390e303,0x1e01e0b3e00b2e33,0x1e3de01e3b1e01e3,0x508c2e0acf72e0,0xaa4b0070e0577171,0x5b2d5d5b0513314b,0x508c572d50e00e5,0x40e050e050e00e1,0xe540e048e030040e,0xe41e010100113e41,0x411e51e013311e51,0x101a4ba4b1e010e3,0x20e521e51e031310,0xe52542e50e142e5,0x4155155154151512,0xeb1e4ee515151515,0xb75b5e4a7ba5ba77,0x28b8b20b6c6c0b77,0x4c4cab2dfb5c5cfb,0xb21b82dbb1dbb2d8,0xd2d5502d02d028b8,0x2d002d552d2db7f5,0xc4c2d7c7c2d70f55,0xc0b2d2d10f10f2d4,0xb5fb55c525520b56,0x58b288556cbb1e5a,0x5f1e55d5d0e531f2,0x58c8c58c2d50055b,0x606c0559b9b52b5,0x1f0c0e07c09d0505,0x50e35006b09c0501,0xd2e50c50c5d0c335,0xb0052e057c8c0c2,0xfb55c50b0b5546c5,0x51d75520b0b25575,0xd5144aa259c21b85,0x57c2d5d550500112,0x59c9c0e54c557c7c,0xc506055d05059c2e,0x5ac5255266505046,0x6556cbb56550c5fb,0x4baa4b5005257b26,0x5b005b5513310440,0x9b52b558c0c58c55,0x40c40605b5b559b,0x5c7b20b0b266407b,0xb7b65b5b0c7bcc7b,0x27b7b2667b7b1db,0x104404baa4b00c2d,0xc0c2d50055b5b133,0xc7b5b5b7bcc0c7bc,0xb0b25b5b7b7b0c0,0x48400b00b0b40802,0x4c4cab2ded5c5c2d,0x992662dbb1dbb2d6,0x4baa4b5d2d1e0c2,0x55b007b1331044,0x4c2d10f70f2d70f5,0x532d2d10f10f2d4c,0xc3030734b34b323,0x1e30d73e36630304,0xa4ba4b5e5237b366,0x35b3340401e4b34b,0x13313315b0c5b0c,0xe35b7b7b5b1e340,0x34b0e34b0e320e35,0xb3e360e30d0e3ab3,0x4b1e51e39e520e37,0x5b0c1e4b1e34b35e,0xe31e5b35b2e35b0c,0x32352e35b7b7b5b1,0x46c303033734b34b,0x61e36c71e3663030,0x34b1e50501237b36,0x32b331e4ba4ba4b,0xe31312b9b2b9b404,0xe31e7b5b7b7b5b4,0x34b0e34b0e320e35,0xb0e360e36c3e3ab3,0x4b5e51e35e520e37,0x5e4b1e34b34b2b2b,0x7b2b9b2b9b32b2e3,0xb31e7b5e32b7b2b,0x303033734b34b353,0x7b3637366303040c,0xba4b34b5510503b3,0xe3131404030c33a4,0xb557b7b5b7b7b5b2,0x50551145454550e0,0x54644500b00b0b50,0xd0c51e1545a45456,0x401451a4ba4b5452,0x5d2d5b3003313140,0x50c5fb53c525525b,0x50e650504bb50605,0xe525926655bbbb,0xa4ba4b58c5d0e505,0xb9b404052b558c0c,0x5d00c5d01e531319,0x33734b34b353530c,0x3736630304bb3030,0xba4b34b3e57b3936,0xe3131404030c33a4,0xd20b0b27b7b01402,0x2c2cab5d80f5c5c5,0x2992665d0ebb5d6,0xe5d43b409049403b,0x505d5b7f5d2d2d0,0xb51f51f5df8f031f,0x31f5d2c2c5da4ba4,0x12d2d5d5d404031f,0x80c0c05050c0c313,0x74644114a47b41b4,0xe407b00e490e47b6,0xd52d55d7b0e40900,0x1441a4ba4baa7b42,0xc7b3130e1404044,0x34b2e322e3110303,0x522e382e325e3ab3,0x57b55b5f2e51e35e,0x1e34b34b2b2b4b0e,0xb9b2b9b343e35e4b,0x7b5b5e32b5b2b5b2,0xe144a5447b55b7b,0x1b5240b50b425445,0x4247b54425447544,0xbaebaeb17b55411e,0x414511a7ba5ba77e,0x7b51515151519e41,0xb557b5b2d772c541,0x3e146e010177b75,0xea22e105e1a6e15e,0xe01e11e5b1e01e11,0x40b4251e05e11ea1,0x7da1e4cb4b44250b,0x41103033e14400e4,0x5049433036404046,0xc575133145454b5a,0x4b13311e45b55b52,0x4113311a4ba4ba77,0xb75b33133131315e,0x44b4240b40b42475,0x434341414e044a0e,0x1e06d5d13f5dde01,0xe07b0d0d7b1e01e4,0xd0d7b1e0401f1e41,0x281e01e400fe07b0,0xd4b0c283b1b3b1b,0x65b1e64b0dac0cac,0xb32f0d30c30d0d0c,0x1b825b0d0c0d0d25,0xe60d661b81b81b8,0x2f0c1b81b81b81b8,0xfcc1e60c42f5b5b4,0x65b0d0d5b42fcc42,0xe5b0c5b0c0e65b0e,0x5b0d0d5b60603e62,0xb4233406b00e4030,0x7431330e14a44b23,0xb81b1b822490e423,0x46b006b1e401caa6,0x6b6b11666b0e06b6,0x16b10e46b11aa4eb,0x406b00e40206b6b4,0x40e14a4eb23b40e2,0xb82246b0e421e614,0x6b1e401caa6b81b1,0x10e60e06b6144100,0x46611aa4eb8866b1,0x146e0101666b6114,0x1e105e1a6e15e03e,0xf15fc7f2e01e11ea,0xea1e01e196f94fd7,0xe060e085f1e05e11,0x64e0dc5e0fb2e025,0xb80e638f3e61e01e,0x5f8f7f1b81e01b81,0x79f1b81be7f81ba,0xcad13f9c07c0df1e,0xc7f2e06bad13f6b9,0x40206b9ca6f6b1e0,0x20b0b0e2401b041b,0x1d55bb88fb5c5cfb,0xba0e1b299281b2b5,0xb611b18f104401c1,0x9f1e1b88661b0e01,0xf7c0df00f6b81b87,0x840201b6b8896f00,0xcfb20b0b0e240804,0x2b56c559b88fb9b5,0xc88fca1e8299252b,0x848f28f8104401c1,0xe81b86680e086418,0xf9bad9b886b8e7f1,0x4540e0b4586b8815,0xb40501550e14a4eb,0x43b1e60e400b00b0,0xe6861e14481b46b,0x801181b1b84eb81b,0x86644141660e4040,0x4266b1b81b8660e0,0x30e14a44b2240e0b,0x30e403033401b013,0x810e4a1b28b42374,0xebec1bf7f1e1b0e1,0x401b011a1b1b1c4,0x6b60064ec84480e4,0x20b0b21bec1bec1b,0xbb55bb88fb5c5cfb,0xb4020299281b2b5,0xb1b6b1b22400b00b,0x7c0dfcd0e1b86b81,0x4088d7fcda1b1b6b,0x1b061b6b6b11b140,0x4eb41b40e8061b60,0xe47b1e61440e14a,0xe40900e407b00e49,0xa4eb1b81b0e866b0,0x6b0446611a1ca6ba,0x6b64140e161e4040,0x3b421106606b01e6,0x37431330e14a44b2,0x3340eb022490e42,0x1b8a6f9c4ec0e403,0x11a1ca1caa4eb1b8,0x410e4040eb00e46b,0x10606c4f9c6b46b1,0xb01650030053631,0x6550660fb55c500b,0xb54d258b26650e05,0x3556c440c4b0c6c4,0x5b0c6c5b55456c0e,0xc0c58c2d0e54d0e5,0x300e3556c0c2b56,0x323034b0e3a0e313,0xe363303004e300e,0xe32e0b51e0b20e39,0xe31e4b5e0b50b0b2,0x3b1e81e31e3b1e81,0x40404241e3b5e31e,0x242400e4a0e44b41,0x404341434341414,0x81b1b82490e42464,0x1b881b885e41bf1f,0x1b85e4f1f41b81b8,0x2fe46bebec6b81b,0x22e5251b1b8ec1b8,0x250e18e070e570e5,0x15511e01e520e575,0x1e015511e02e52e0,0x115e01001a6ba6b,0xe7271e051510110,0xb7273b73b727277b,0xe7b0e18e077a0e77,0xb2e017711e07baa2,0xe017711e06baa6b7,0x11e010011e017715,0xe520e521e5011001,0x120e5250e172e572,0x105151515151515,0xb1e8a44ebee51515,0x847b47b4848a7ba7,0x7b7a77b2b7b72b1e,0xe70e975b110e744,0x1b507039309035b3,0x4a4ba4baa9c8d1b5,0x63130e1717130304,0x7a77b77b77b11060,0x997997ab5b7113e0,0xe739399735b30e7,0xc01b51b57bbbbb7b,0x5e0a4ba4babba7b9,0x15e0313171710101,0x3e077b77b77b77b1,0x437b30e70e977b07,0x51b56b7b0e739349,0xa4ba4b7bbb9c01b,0x75e03131770e073e,0xe71c0e7e4f0e78b,0x9797ab70e18e077a,0x17711e0ebaaeb77,0x9c1e0bcbbbbbc1e,0x1abbaeb1e01771,0x717101100115e01,0xdf2e34b2e322e31e,0x38330303300e3dc1,0xb5582e51e35e522e,0x4b1e81e31e4b0e57,0xe31e7b1e81e31e,0xb5771b51e82e3033,0x70b50b71b55e0771,0x71b5773b50e10e07,0x15511e1b07c1e03b,0x10011e0aebaeb1e0,0x111e1b1e015515e0,0x71b51e0515101100,0x57745441b5771b57,0x50e1270b50b72577,0x551a44eb271b5772,0x51a7ba7b1e71e1b1,0xb47b474741b41b15,0xb517117511515147,0x2e7551b1b1e75717,0xa0e74b7270b70b72,0x3714e012e016e077,0xe0eb6b2c6b279747,0x5b1e01e5b1e01e71,0xe7de01e5b1e01e70,0xb9b4b7c4b1ea1e01,0xe07714b0440b0f14,0xaac1a11e31df74b0,0xc17cc5f17c10ea14,0x6fcc117170e14117,0x144114b14cccc11b,0xb1b8181df16b114b,0xe07616b04401ea81,0xa1a1213b0e1666b0,0xe190e17130e14131,0x1710e410ea16b720,0xa9babab9b6b7116b,0x771ab0440bd1ab1e,0xab0e13b1df7ab0e0,0x78f1a11ab18b88f1,0x11410ea14a1b6f1a,0x1c2f1425b171715b,0x3a2e353311ab1441,0xe13e300e303bd2e,0xe51e3155c6f511e5,0xdf34b314ba25fa15,0xbaa4ba774b2e3db0,0xf5b171713d5f3aa4,0x75b75b7e35b5b1c2,0xf730034b34b35353,0x1e30340e01e3dd1d,0x4ba75252436630e0,0x277411331331e4b7,0x3447733227968f97,0x5b1ea2b1b1b2b70e,0xb0e07615b0440bd1,0x112123b13b0e1665,0xe131410ea11aa16b,0xb171441421917130,0xe41eaab5bab5b115,0xaab2e71ab101ab11,0x1e4a41e77e11e41e,0x111e71a5e1ac1a11,0xe38e11e40e142e12,0x548e300e301e34b3,0x4b1e31e45e51e35e,0x24423e41e3a2e41e,0x4fe31e4313312e3,0x4b5e51e35e573366,0x1e3a79792e71e31e,0x313314e3479492e7,0xab5babab8b5b7997,0xb1ceb1ea1c5b8b8b,0x7ab5b0e905b1e405,0xf6e1dfabab0700ab,0x48bebaa8b0e17e1d,0xbab778b17b7b1eb4,0xc1a6d446deb8b998,0x9a93ca77eb1ccaac,0xb474eb5b145b41aa,0x119911717124924e,0x5b8b5b6b5b799bb9,0xe5b05b6b6b5bfc6b,0x6b5b6b6b65b0e900,0x6b8b6b8b0e6b666b,0x6b8b6b8b6b5b5b8b,0xeb8b998b6b8b6b8b,0x6b3ceb3ceb3c5b5b,0x5beb5beba6b9a92e,0x25b9296b5b6b5b6b,0x5b996b6b19912e6b,0xdf191f9b91f37f9b,0x77191f1ea0440102,0xf0e16f1df791f0e0,0x1411c1f17cf0f1f0,0x78f3c117170e14ba,0x41125f144aacac11,0xab1ea1191f10ea14,0xb40f9b0440212df1,0xdf7ab0e0771ab9ba,0xc5f1af0f1a0e1902,0x70e1251510ea14a1,0x43b3b1188fab1171,0xe311ab14411c6f1,0x4b0e3a0e320e30b,0xe510e360e30302fe,0x1e01e51e01e31e01,0xfe04b994b1e01e3,0xe30b0e31e0391e30,0x323034b0e3a0e320,0xe363303004e300e,0x4b5e51e35e513030,0xb4b94b92e4b1e31e,0xe37b997b1e6b1e34,0x46c53637b997b395,0xb0b50b225665353,0x56550220fb55c52,0x3c4b5bb20026650e,0xd0e355eb44eb4b3c,0xbb0e55b995b55452,0x7c7c8c8c58c2d0e5,0x5fe38b0e59c9c2b5,0x444b1e3de505e320,0xb1e34b34b2e92e4b,0x343e34494494bb4b,0xbaa4b1e2342e31e9,0x7758f13317b44eb4,0x444b1e213315e27b,0xeb1331a774b1331a,0xb1ea4b1e23131474,0xb11331217b1e47b4,0x213315e20e17b777,0x331a444b22e3231e,0x331a2e34b3a774b1,0x13142e3eb3474eb1,0xbb0e3172e314f2e3,0x4baa4b25521336b3,0x4e310e31bbeb44eb,0x4baa5331e532e192,0x13bb33433eb44a33,0x73e36b7b7b0e317b,0x4b4240b40b4240e1,0x1414242400e4a0e4,0x2464040434143434,0xe4eb6bec6b140404,0x6b89f6b6b9c6b6b5,0xbbbbb6b5e4f1f41e,0x4f1f6bbbf1fbb6b6,0xb56f6b9c6b6b02fe,0x1a0e1001e10b1e16,0x103e100e150e1a0e,0xb81b820e190e160e,0x1b80e67663e11e41,0xea1e61a1e11e41b8,0xe162e11e41e61e11,0xfab1caa1c0e67661,0x40fab0440512df00,0xe0ab0c1abb02df1,0xced9b9b802df0cab,0x5ca9f00fed5c00f5,0xab2d2dadad51f00f,0xb1b1d1d1b4c4c2ab,0xb3bababd6fab00f3,0xb40f10f4c2d2d4c3,0xdf1b4425ab9bab9,0xe4fd0e422450469,0x4241e65602e404cb,0x45451b51b520e48b,0x51b55454550e6766,0x430f55441e61e41b,0xe45541e66b7cbc6b,0x4540e64d2e650e62,0xe1a0e121e1001e15,0xe104e100e140e1a0,0xb51b520e190e1221,0xb50e67663e145451,0xa1e61a1e11e41b51,0x164e11e41e61e11e,0x50b0b55c0e67661e,0xe50b51b85252525,0x7c0b8fb5c853b1b8,0xb525250b0c4eb48,0xb0b23b3b20e0b855,0x5a453b3b0b3b0b80,0xb40b10e5150e0b44,0x453b456644544650,0x1e3b2e82e0b4554e,0xe40b00b0b00b4554,0x4545420b0b20b0b5,0x8b0e11e3b5e0b545,0x8b115e01c8b1ea8b,0xf08b6e0118b8bd2f,0x1e8b98b90e8bed1d,0x8f8b115e01c8b1ea,0xe05e8b5e0118b8bb,0x8ba8b1e01aa103d1,0x18b101015e01001a,0xf0ab0ab5ab51e08b,0xb5602df554e0312d,0xd0e0abab5abab55a,0x7c3e0fb0fb0fd0f,0x78c558c70c8c8d0c,0xb0080e06c3e01eab,0x221e0531df8b1e02,0xcab0c75575e053e0,0x1540b155a5757ab0,0xab602df70e50e151,0xa514a1fb1afd1a15,0x1712b512b1151a55,0x15152211b8f8b118,0x5ab5007155140501,0xd1a13e5153b155ab,0xa550ea514a17c1a3,0x118b8b117170e151,0x4050440e152c5122,0x11e51105075150e1,0xe52e01e50e150e15,0xe550f5a50e155e12,0xe1a8f52e11ea1e02,0x51e01e51e056e109,0x2e15e01c1ca5aa1c,0xdf0ab6e0110b50b5,0xbabab5abab3b5312,0xb1caafb1c07c1e03,0x1c1e011c551c1aaf,0xe010050015e0a1ca,0xb29b5e0112525116,0x5101012ab8b9b8ba,0x80e11e085851e051,0x1e0858582e03e121,0x11ea1e03e1a1a0e1,0x102e15e03e10100e,0xe05e101120e18b0e,0xb8b11e08baa8b081,0xb20e8b27e8b2e018,0x1e01aa103d1e08b8,0xfb8baa8b8baa1c8b,0x2fe01001aa8b8baa,0xb8b118b8b1101010,0xe1de028b1128b11a,0x8bb8f11e01caa8b0,0x1e01e8b531df2e01,0x8ba1c1e01aa10d0f,0x18b101015e01001a,0xfdfd11caa1c5e0ab,0x1fd2e02efd2e01,0xc1e011caa1c15e01,0xc1f13d10101a1ca1,0x570e5053565051e0,0x515050b50b50570e,0x1550500556515050,0x47c04fe520e59525,0x1e51e6b1e81e57c4,0x1e87e546b46b4848,0x11e0a1ca1ca1ca1c,0x24fcc24fcc1e01aa,0x31df2e01cc6d11e0,0x11e016d6d11e07,0x1caa4b1c01011e01,0xaa11e0a1ca1caa4b,0xaa1c1caa1c1c1e01,0xfb0ecc24fccfbcc,0xe0114bcc4bcc115e,0x6d11e00e1b9f0cc6,0xfcc24f0ecc1e016d,0x1019e01001cccc24,0x5e0cccc116dcc110,0xc7c5c00fcca4ba4b,0xfcc11edcdcc8c8c7,0x110eccedf31df00,0xb0c000c14b4b1044,0xffbbbf00fedfb9b9,0xcc9b10f10fedfb00,0xf00f8c8c7c7ccc9b,0xfcc00fcc10f00f10,0xea8c7c7c8c1eccab,0x2f17c12ea14a5c10,0xe14b11441fb1fb1,0x18c4b0e1417c6d77,0x6d6d11dbf6d11717,0x14b4b14040114b14,0xd50f4b6d4bcc7007,0x4ba4b8c8c7c7c5cc,0xfbcdfbe9fcdedfba,0xecc9bcc9b6d6ded,0xfcdc3fcd8c8c7c7c,0xcdcdd9f80fcdccc3,0xc9fedcd1cd124fcc,0x7c8c24f24fcd1ed1,0xc4b14b140408c7c,0xa14aac1a9b9b00c0,0x7c17c741df17c14e,0xe1417c4b4b9b14b1,0xdcc11b0f6d117170,0x4040440e14cc4b16,0x1c1107074b14b0e1,0xb1c1e0aa1c1caa1c,0x1e01aa1aa4b1caa4,0x2f7c2e15e0a1ca1c,0x50f9b5e01150f9b1,0xbbfed50f9be9fed,0xb4b7c115e010015e,0x9fedcc9b5e0114b9,0xc10101ccedb4f9bc,0x1e0a1ca1c1e07c17,0xc1caa1c1c1e01aa1,0xaa4b1caa4b1caa1,0xd0fcc1e016d6d11e,0xbfccd0f80fd9f80f,0xb80fc9f80ffbd0fa,0x1001a31dfb31dff,0x1b0f6d11010102fe,0xcc114b6d11b6fcc1,0xe0a1ca1c0e1de04b,0xe0a1ca1c1e01aa11,0xfd0f1e01d0fdbf11,0xe01001cbfd0f341d,0x5e0b6f1b0f101015,0xa1c1e01aa1a1ca1c,0x2f15e010011e0a1c,0x4ffbfebf1e0150f1,0xf1741df10101a9f0,0xb252b2b25052e0c5,0x20e2b22b6e0fb2e2,0xb52b58e03002b6e0,0x51c2b52b51e01e52,0x55b1e01e5b1e0fc5,0x2e122e10111e055b,0x3e146e01e105e1a,0xb51e01e12b52b55e,0x5e11ea1e01e12b52,0x8b4c20b6c6c0b1e0,0xfb5c5cfb224c8bbc,0xcbb1dbb4c8ab0e4c,0x4c04c028b8b21b84,0x4c4cf9f2c4c2b2b0,0xf2b2b4c004c4c1cf,0x4c2d0e4c8c8c4c70,0x2b6c0b5a0dfc8f4c,0x222b2bdcf2b2b20b,0x2bab2b55fb2b5c2b,0xb8b2882b2b6cbb2b,0xe2b2c2c552b44f22,0x2b8c4c2b002bd8f1,0xcf2b2b52b52b8c8c,0x75a1df6c76ca0df0,0x9d785771b1b75667,0xbc73e0dc776557c7,0x341f532b72b006b7,0xcf0e757541f3cf73,0x7078d8c77c7cc8f0,0x676c6005050c7f70,0x2b04c13766c0c50b,0x2b41f]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=[[w12,w8,w3,w1,w0,w2,w4,w5,w10],[w12,w8,w1,w0,w2,w9,w4,w5],[w12,w119,w3,w1,w0,w2,w4,w5],[w12,w21,w3,w1,w0,w11,w2,w4,w5],[w12,w86,w3,w1,w0,w2,w4,w5],[w12,w144,w3,w1,w2,w4,w5],[w12,w57,w1,w0,w2,w9,w4,w5],[w12,w121,w3,w1,w0,w2,w4,w5],[w12,w32,w3,w1,w0,w11,w2,w4,w5],[w12,w3,w147,w1,w0,w2,w4,w5],[w12,w3,w58,w1,w0,w2,w4,w5],[w12,w3,w1,w127,w2,w4,w5],[w12,w3,w1,w0,w11,w2,w4,w5,w33],[w12,w3,w1,w0,w39,w2,w4,w5],[w12,w3,w1,w0,w39,w2,w5],[w12,w3,w1,w0,w2,w105,w4,w5],[w12,w3,w1,w0,w2,w60,w4,w5],[w12,w3,w1,w0,w2,w44,w4,w5],[w12,w3,w1,w0,w2,w44,w5],[w12,w3,w1,w0,w2,w79,w4,w5],[w12,w3,w1,w0,w2,w37,w4,w5],[w12,w3,w1,w0,w2,w45,w9,w4,w5],[w12,w3,w1,w0,w2,w45,w4,w5],[w12,w3,w1,w0,w2,w74,w4,w5],[w12,w3,w1,w0,w2,w106,w4,w5],[w12,w3,w1,w0,w2,w16,w4,w5],[w12,w3,w1,w0,w2,w134,w4,w5],[w12,w3,w1,w0,w2,w61,w4,w5],[w12,w3,w1,w0,w2,w61,w4,w5,w10],[w12,w3,w1,w0,w2,w4,w135,w5],[w12,w3,w1,w0,w2,w4,w5,w138],[w12,w3,w1,w0,w2,w4,w5,w29],[w12,w3,w1,w0,w2,w4,w5,w51],[w12,w3,w1,w0,w2,w4,w5,w89],[w12,w1,w0,w2,w75,w4,w5],[w12,w1,w0,w2,w9,w4,w5,w33],[w323,w3,w1,w0,w2,w60,w4,w5],[w326,w3,w1,w0,w2,w4,w5],[w209,w3,w1,w0,w2,w4,w5],[w210,w3,w1,w0,w2,w4,w5],[w211,w3,w1,w154,w0,w2,w5],[w211,w3,w1,w0,w2,w4,w5],[w27,w8,w3,w1,w0,w2,w5],[w27,w21,w3,w1,w0,w2,w4,w5],[w27,w225,w3,w1,w0,w2,w4,w5],[w27,w32,w3,w1,w0,w2,w4,w5],[w27,w3,w230,w1,w0,w2,w4,w5],[w27,w3,w1,w0,w431,w2,w4,w5],[w27,w3,w1,w0,w2,w9,w4,w5],[w27,w3,w1,w0,w2,w4,w5,w109],[w27,w3,w1,w0,w2,w4,w5,w33],[w27,w3,w1,w0,w2,w4,w5,w10],[w328,w3,w1,w0,w2,w79,w4,w5],[w329,w3,w1,w0,w2,w37,w4,w5],[w330,w3,w1,w0,w2,w106,w4,w5],[w85,w3,w1,w0,w2,w16,w4,w5],[w68,w57,w1,w0,w2,w9,w4,w5],[w68,w3,w1,w0,w2,w45,w4,w5],[w331,w3,w1,w0,w2,w4,w5],[w49,w3,w1,w0,w2,w37,w4,w5],[w49,w3,w1,w0,w2,w16,w4,w5],[w49,w1,w0,w2,w75,w4,w5],[w332,w3,w1,w0,w2,w4,w5,w10],[w334,w3,w1,w0,w2,w4,w135,w5],[w99,w3,w1,w0,w2,w61,w4,w10],[w99,w3,w1,w0,w2,w4,w51],[w100,w86,w3,w1,w0,w2,w4,w5],[w100,w3,w1,w0,w2,w61,w4,w5],[w100,w3,w1,w0,w2,w4,w5,w89],[w141,w3,w1,w0,w2,w4,w5],[w141,w3,w1,w0,w2,w4,w5,w10],[w71,w3,w1,w6,w0,w2,w9,w4,w5],[w71,w3,w1,w6,w0,w2,w4,w5],[w71,w3,w1,w0,w2,w9,w4,w5],[w71,w3,w1,w0,w2,w4,w5],[w50,w3,w1,w6,w2,w4,w5],[w50,w3,w1,w2,w4,w5],[w214,w3,w1,w0,w2,w4,w5,w10],[w337,w3,w1,w0,w2,w4,w5],[w53,w3,w1,w126,w6,w0,w2],[w53,w3,w1,w6,w0,w2,w9,w4],[w53,w3,w1,w6,w0,w2,w4,w10],[w53,w3,w1,w6,w2,w14,w4],[w53,w3,w1,w0,w11,w2,w4],[w53,w3,w1,w0,w2,w4,w7],[w53,w3,w0,w22,w2,w4],[w53,w1,w0,w13,w2,w4],[w72,w3,w1,w6,w0,w2,w4,w5],[w72,w3,w1,w6,w0,w2,w4,w5,w10],[w72,w3,w1,w0,w2,w4,w5],[w72,w3,w1,w0,w2,w4,w5,w10],[w348,w3,w1,w0,w2,w4,w5],[w349,w3,w1,w0,w2,w4,w5],[w351,w3,w1,w0,w2,w4,w5],[w31,w120,w1,w0,w2,w4,w5],[w31,w3,w1,w6,w0,w4,w5,w10],[w31,w3,w1,w6,w14,w4,w5],[w31,w3,w1,w0,w2,w4,w5,w95],[w31,w3,w1,w0,w2,w4,w5,w7],[w31,w3,w1,w0,w2,w4,w7],[w352,w3,w1,w0,w2,w4,w5],[w118,w3,w1,w6,w0,w4,w5],[w118,w3,w1,w0,w11,w4,w5],[w353,w3,w1,w0,w2,w4,w5],[w354,w3,w1,w0,w2,w4,w5],[w218,w1,w0,w2,w9,w4,w5],[w355,w1,w0,w2,w9,w4,w5],[w356,w3,w1,w0,w2,w4,w5],[w357,w3,w1,w0,w2,w4,w5],[w8,w21,w1,w6,w0,w2,w4,w5],[w8,w21,w1,w25,w0,w2,w5],[w8,w21,w1,w0,w11,w2,w5],[w8,w21,w1,w0,w2,w14,w4,w5],[w8,w221,w3,w1,w0,w2,w4,w5],[w8,w32,w1,w6,w0,w2,w4,w5],[w8,w32,w1,w25,w0,w2,w5],[w8,w32,w1,w0,w11,w2,w5],[w8,w32,w1,w0,w2,w14,w4,w5],[w8,w3,w1,w6,w0,w11,w2,w5],[w8,w3,w1,w6,w0,w2,w79,w4,w5],[w8,w3,w1,w6,w0,w2,w4,w5,w10],[w8,w3,w1,w6,w2,w14,w4,w5],[w8,w3,w1,w25,w0,w2,w5,w10],[w8,w3,w1,w0,w440,w2,w4,w5],[w8,w3,w1,w0,w11,w2,w14,w5],[w8,w3,w1,w0,w11,w2,w5,w42],[w8,w3,w1,w0,w11,w2,w5,w10],[w8,w3,w1,w0,w82,w2,w4,w5],[w8,w3,w1,w0,w55,w2,w4,w5],[w8,w3,w1,w0,w2,w94,w4,w5],[w8,w3,w1,w0,w2,w259,w4,w5],[w8,w3,w1,w0,w2,w4,w7],[w8,w1,w6,w0,w2,w9,w4,w5],[w8,w1,w25,w0,w2,w9,w5],[w8,w1,w0,w11,w2,w9,w5],[w8,w1,w0,w2,w37,w4,w5],[w8,w1,w0,w2,w16,w4,w5],[w8,w1,w0,w2,w9,w14,w4,w5],[w358,w3,w1,w0,w2,w4,w5],[w359,w3,w1,w0,w2,w4,w5],[w119,w3,w1,w6,w0,w2,w4,w5],[w119,w3,w1,w0,w2,w14,w4,w5],[w21,w3,w1,w6,w0,w11,w2,w4,w5],[w21,w3,w1,w6,w0,w2,w4,w7],[w21,w3,w1,w69,w0,w2,w4,w5],[w21,w3,w1,w64,w0,w2,w4,w5],[w21,w3,w1,w0,w2,w4,w7],[w21,w3,w6,w0,w22,w2,w4,w5],[w21,w1,w6,w0,w13,w2,w4,w5],[w21,w1,w0,w2,w4,w29],[w56,w3,w1,w6,w0,w2,w4,w5],[w56,w3,w1,w6,w0,w2,w4,w5,w7],[w56,w3,w1,w6,w0,w2,w4,w7],[w56,w3,w1,w0,w2,w4,w7],[w86,w3,w1,w6,w0,w2,w4,w5],[w86,w3,w1,w62,w0,w2,w4,w5],[w120,w1,w0,w2,w9,w4,w5],[w120,w1,w0,w2,w4,w5],[w365,w3,w1,w0,w2,w4,w5],[w366,w3,w1,w0,w2,w4,w5],[w367,w3,w1,w0,w2,w4,w5],[w220,w1,w0,w2,w9,w4,w5],[w368,w3,w1,w0,w2,w4,w5],[w221,w3,w1,w0,w2,w4,w5],[w369,w3,w1,w0,w2,w4,w5],[w223,w3,w1,w0,w2,w4,w5],[w370,w3,w1,w0,w2,w4,w5],[w375,w3,w1,w0,w2,w4,w5],[w36,w3,w1,w0,w2,w4,w7],[w36,w151,w1,w0,w2,w4,w5],[w36,w1,w0,w13,w2,w4,w5],[w36,w1,w0,w2,w45,w9,w4,w5],[w36,w1,w0,w2,w74,w4,w5],[w376,w3,w1,w0,w2,w4,w5],[w377,w3,w1,w0,w2,w4,w5],[w378,w3,w1,w0,w2,w4,w5],[w381,w3,w1,w0,w2,w4,w5],[w145,w1,w0,w2,w9,w4,w5],[w384,w3,w1,w0,w2,w4,w5],[w385,w3,w1,w0,w2,w4,w5],[w57,w3,w1,w0,w2,w4,w7],[w57,w151,w1,w0,w2,w4,w5],[w57,w1,w6,w0,w2,w9,w4,w5],[w57,w1,w103,w0,w2,w9,w4,w5],[w57,w1,w0,w13,w2,w4,w5],[w121,w3,w1,w6,w0,w2,w4,w5],[w121,w3,w1,w0,w2,w14,w4,w5],[w32,w3,w1,w6,w0,w11,w2,w4,w5],[w32,w3,w1,w6,w0,w2,w4,w7],[w32,w3,w1,w69,w0,w2,w4,w5],[w32,w3,w1,w64,w0,w2,w4,w5],[w32,w3,w1,w0,w2,w4,w7],[w32,w3,w1,w0,w2,w4,w51],[w32,w3,w6,w0,w22,w2,w4,w5],[w32,w1,w6,w0,w13,w2,w4,w5],[w146,w3,w1,w6,w0,w2,w4,w7],[w146,w3,w1,w0,w2,w4,w7],[w3,w147,w1,w6,w0,w2,w4,w5],[w3,w58,w1,w6,w0,w2,w4,w5],[w3,w58,w1,w25,w0,w2,w5],[w3,w58,w1,w0,w11,w2,w5],[w3,w58,w1,w0,w2,w14,w4,w5],[w3,w386,w1,w0,w2,w4,w5],[w3,w171,w1,w0,w2,w4,w5],[w3,w387,w1,w0,w2,w4,w5],[w3,w388,w1,w0,w2,w4,w5],[w3,w389,w1,w0,w2,w4,w5],[w3,w391,w1,w0,w2,w4,w5],[w3,w149,w1,w0,w11,w2,w5],[w3,w392,w1,w0,w2,w4,w5],[w3,w394,w1,w0,w2,w4,w5],[w3,w395,w1,w0,w2,w4,w5],[w3,w396,w1,w0,w2,w4,w5],[w3,w123,w1,w0,w2,w4,w5],[w3,w123,w1,w0,w2,w4,w5,w10],[w3,w397,w1,w0,w2,w4,w5],[w3,w398,w1,w0,w2,w4,w5],[w3,w150,w1,w0,w2,w4,w5],[w3,w173,w1,w0,w2,w4,w5,w10],[w3,w231,w1,w0,w2,w4,w5],[w3,w231,w1,w0,w2,w4,w5,w10],[w3,w1,w238,w0,w2,w4,w5,w10],[w3,w1,w126,w6,w0,w2,w5],[w3,w1,w6,w241,w0,w2,w4,w5],[w3,w1,w6,w87,w0,w2,w4,w5],[w3,w1,w6,w0,w91,w2,w4,w5],[w3,w1,w6,w0,w92,w2,w5],[w3,w1,w6,w0,w104,w2,w4,w5],[w3,w1,w6,w0,w54,w2,w4,w5],[w3,w1,w6,w0,w13,w2,w4,w5,w10],[w3,w1,w6,w0,w11,w2,w4,w5,w33],[w3,w1,w6,w0,w39,w2,w4,w5],[w3,w1,w6,w0,w39,w2,w5],[w3,w1,w6,w0,w2,w105,w4,w5],[w3,w1,w6,w0,w2,w60,w4,w5],[w3,w1,w6,w0,w2,w44,w4,w5],[w3,w1,w6,w0,w2,w44,w5],[w3,w1,w6,w0,w2,w79,w4,w5],[w3,w1,w6,w0,w2,w37,w4,w5],[w3,w1,w6,w0,w2,w45,w9,w4,w5],[w3,w1,w6,w0,w2,w45,w4,w5],[w3,w1,w6,w0,w2,w74,w4,w5],[w3,w1,w6,w0,w2,w106,w4,w5],[w3,w1,w6,w0,w2,w16,w4,w5],[w3,w1,w6,w0,w2,w9,w4,w5],[w3,w1,w6,w0,w2,w9,w4,w5,w7],[w3,w1,w6,w0,w2,w9,w4,w7],[w3,w1,w6,w0,w2,w134,w4,w5],[w3,w1,w6,w0,w2,w61,w4,w5],[w3,w1,w6,w0,w2,w61,w4,w5,w10],[w3,w1,w6,w0,w2,w4,w135,w5],[w3,w1,w6,w0,w2,w4,w5,w138],[w3,w1,w6,w0,w2,w4,w5,w29],[w3,w1,w6,w0,w2,w4,w5,w7,w35],[w3,w1,w6,w0,w2,w4,w5,w7,w10],[w3,w1,w6,w0,w2,w4,w5,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 17009 [0xb726bbb23b3b1bc1,0xbe41df334c5b20fa,0x1716c10b1041f4c2,0xf4c0e755fb75c70b,0xc21b8771d778c81d,0x1001174c144aa27b,0x778c4c7c4c44f551,0x4c772b2b74c54c5,0x16c6c2b1614c2c07,0xc2b22b2b2662b12b,0xbb2b60c2b55fb2ba,0x522b5b2662b2b6c,0x133104404baa4b50,0x8c2b8c555b005b55,0xf41f2b2b52b52b8c,0x2b1b1bc15b5bca0d,0x15b62f181d82b1d,0x510b196f2bc8f41f,0xb4c20b0b4c12122,0xc334b5c5c4b2250e,0x3329921bbbbb1b54,0x4c133104505a54b,0xb54c4c5335112b50,0x10b110113534c4b4,0xe55e03e146e000fe,0x1e01e11e51e01e11,0x15151211e05e11ea,0x2b52b55fb2b5c2b2,0xa22b8b282b72bab5,0x2b8c52c70e511545,0xd5b16152c002e52b,0xb0b2665b15b11d1,0x60c0e5bcc5b5c5b2,0xb5b2665b5b1dbb5b,0x404baa4b04c4c025,0xc2b0055b5b133104,0xb0e5bcccc5bcc4c4,0xb5b5a0df41f5b5b7,0x82b6c2b51ea1df15,0x15151df104eba86c,0x15f2b0cf41f014cf,0xe120e10b0e15b62f,0x51a1a18b7b1e1221,0x44aa1121917170e1,0x104401ea7b7b7711,0x114a2b7b3570071e,0xb0b4c18120b0b214,0xd5c5c4c884c10b10,0xbb1dbb4c6ab0e4ce,0x4c2c4c4c2992664c,0x3104404baa4b2c4c,0x70f2b0055b005b13,0x4c2d0e4c70f70f4c,0xe107e15a0df2cf4c,0xe01e11e01ea0e196,0xe1041e05b7b7b5b1,0x5e15e03e11ea1e01,0x8bb82bbb2b81b1e0,0x1d7f2b2b4c6b11b1,0x723b3b241f02c14c,0x10d0d7161334b7ac,0x770d77660e766717,0x4c54c5275b26675b,0x74ba4ba0e4b2c575,0x775b35b3740408d7,0x373710013313315b,0x53b73b5b2575b75b,0x34b4b5b7ac5b4b72,0xb765b5b70d5b670e,0x525b5b75b5b27ab5,0xc52c55b55b54b52c,0xb4b4b5b55b553352,0x78d4b8d4b5b4b4b5,0x5b72e5b4b5b4b733,0xe73371e5b35b0e3,0x4b2b255237375b5b,0x2bab32b32b334b2b,0x13153522b9282bbb,0x300e32ba334b2b4b,0xb3130041f7b0e340,0x737334b74b71e517,0x57b99767769c1df3,0x37a334b374b4b533,0x7370e370e340300e,0x22b2b2100131315b,0x16172b334b2bfd2b,0x2b662b12b16c6c2b,0x8b2661e2b6c72b66,0xb4b2b52b5010122b,0x32b8c774ba4ba4b2,0x731311e2b404032b,0x77b5b2c2c5b0e373,0xd0e2b251e2b2572c,0xab2b2b0e34b0e2bf,0xb22b60e2b6c2b62b,0xb52b52b520e2b8b2,0xb52b52b553352b52,0x73371e2b4b2b2b52,0x7b4b2c4b8c4b8c4b,0x375e2b32b0e32b2b,0xb57b2c2c7b373737,0x3737334b74b750b0,0x3b77b3b67762d1df,0x334b374b4b010153,0xe370e340300e37a,0xb237b35b31312b2b,0x35b35b331e4b20b0,0x25b5b21b5b1d1bab,0xe4b55b1cf5513153,0xb3340300e35ba330,0xb53112b30041f35,0x4c1581daaf811d1,0x334b75c750b0b533,0xe671711d1d716177,0x3b7bc3b66771d770,0x7a4ba0e4b4c71010,0x5b2e3131404030c3,0xb0e141f75b20f20f,0xb3e151a1a150e10,0x66111d711881e10b,0xc771e144aa3b1bc1,0x4014111ea4a44f4,0xb20f4c5b30071e14,0xb334b2b4b2b25525,0xb7b262b76ab32b32,0x4b372b4b10103522,0x373340300e32ba33,0x2b255237b35b3117,0x32bab32b334b2b4b,0x522b5b282b6c2bab,0x2b4b55bd8f513153,0xe300e32ba334b34b,0x1f35b34cf3340300,0x3b2b2b23115b3004,0x55fb2b3c2b222b2b,0x2b1bbbb2b1610c2b,0x2b2bbbbb2b0e62b1,0x5052b44f22b9266,0xa4ba4b2b8c2c2b55,0x2b404052b52b8c8c,0x55ba0df41f31312b,0x7571b52c2c04c2c0,0xbbb716177334b73c,0x6677bb770e67171b,0xb41f74c54c57b997,0x404030c37a4ba0e4,0xb120f701102e3131,0xcd1df976bbb6b1b,0x37334b74b7255233,0x335275b2ab376776,0xe37a334b374b4b5,0x101317370e374030,0xa1a122110b0b1101,0x20e190e17170e151,0xe5113b51e1221e1,0x41511a550ea4a553,0x110500e73e140504,0xc5c2c222c0e0b2c2,0xebb2c6ab0e2c80f5,0x1222c0e92c2662c0,0x3b3b2c191992c13b,0xf9f2c4c4c2c2c44f,0xf2cf8f020f0502c5,0xd0e2ca4ba4b70f70,0xa0df3cf40402c2c5,0xb20f2c31312c20fb,0x1a1811b14c4c0502,0xe16611bb71e141a,0x6b1e1991e17b0e19,0x4a4c54c520f62f6b,0x3e140404414113ea,0x4b20b0b2110300e7,0x21bbbbb1b34c331e,0x330e4b35ab34c299,0x41f3340300e34ca,0x411a0e1a0e137b03,0xe170e120e10b3e1,0x11e4a420e15b0e17,0x142e11ea1e71ea1e,0x1e71e5b1e79e19e4,0x4c7b4c55fb5c5cfb,0xb7b21b4c1d1bab7b,0x4c7c210b10b12127,0xc12b2b4457b54caa,0xb15b7b5b5b7b7b14,0x1e4b3e54c2c5b115,0x7b9976776039c3e3,0x34b334b30e4b5335,0x5b37b0e30d6e39c3,0xb0e137b3434335b,0xe1a0e1a0e120e1,0x90e100e103e100e1,0x1e11e02b52b520e1,0xe1041e02b52b51e0,0x5e0101e11e3b1e01,0x120e10b0e11e05e1,0x100e100e1a0e1a0e,0xa20e190e100e103e,0x20f0d1e01e11e01e,0x1e01e1041e00d20f,0xe05e15e0101e11ea,0xd22c0b0d0b0d22c1,0xd4b0da0da0d4b0,0xd30d1700d45b35b,0x71725b170720d173,0xccc2c8d2c25b00d0,0x2c72ca0f72c5b5b2,0x2fcc5b2c2c5b0d77,0x78d8d78d71f5b5b4,0xb75b0d0d5b0d770d,0x1df72e5b774d79c5,0x75b5b70d770d7755,0x221e43b3b442470d,0x404646cb0e4ac0e4,0x824040d4240e602e,0x85e40e64d661b81b,0xb4e1f5e41e61b81b,0x672e644e67b0d0d7,0x21e10b0b1e19e40e,0xe140e1a0e1a0e12,0xe100e1221e104e10,0x661e11e41b81b820,0x1e11e41b81b80e67,0xe41e61e11ea1e61a,0x286e67661e164e11,0xb7225cf87b51df1b,0x2e074d00fb8d78df,0x6601e60e06b70af7,0x81b80e6261df3e60,0x4f82af1b8081b01b,0x1df1b81b851df87f,0x8d8de1f704d4d065,0xd006be1f8d6b7e1f,0xb71af76b04d07004,0x1b18b1bd51df1216,0xc5cfb20b0b0e21b1,0xb52b881d2b5bbfb5,0x1c1ba0e1b299281,0xe01b611b3af1044,0x8651df1e1b88661b,0xf390df390df6b81b,0x10b811b6b8800f00,0xe14151a1a1e180e,0xa8a811218b12b15,0xb86680e0861e1044,0x5cf1e811448a6b86,0xdf121878141a186b,0xe28181fa1df8f51,0x59bfb5c5cfb20b0b,0x829922b552b889b5,0x80e480eb1c88aa1e,0x80e08618161df100,0x6b8851df1e81b866,0x186b889b9badad88,0xe14141a1a128183e,0x4a1b113b1ec18170,0xc1bb51df71b77114,0x61e104401ba1bae,0x8141a11bec1b6b60,0x4141a1a1213b11b7,0x16b0e17170e196b1,0xa11ea6b71b81b80e,0x761e10e4140400e,0x16b71170e1666b0e,0x4131a1a120e10b0e,0x1b218b18131880e1,0xaf71b770e181144a,0x41a1b1baa1ec1b2,0xc1b6b60068181404,0xa1a18b1ec11b71be,0x16b3e17170e14141,0xea11b81b80af726b,0xf73e17140400e414,0xb0e0b1b211060666,0x2b5bbfb5c5cfb226,0x21299281b52b88bb,0xb226b10b10b0b1b1,0xf0e1b86b81b1b6b1,0xa1b1b6b7b0df7b0d,0x6b11b1884040cdcd,0x88061b601b061b6b,0xe14131a1a1213b1,0x6b6b120e190e1713,0x414ea11b81b81af7,0x6b16b0e17140400e,0x50b0b5110606d4f7,0xb6776039c3e31e4b,0xe4b5335533b7b7b3,0xc6e39c334b334b30,0xb35b34332b2b0e36,0xb3e31e4b20b0b237,0x5b5b21b5b1d1b035,0xe4b55bbc55335532,0x5b5b3e35b334b330,0x3432b34d3bc35b33,0xb3e34b2b4b2b2552,0x3522b7b262b76032,0xb334b34b2b4b5335,0x3431d31d5e32b334,0x2b4b2b255237b35b,0x2b032bab32b4e34b,0x3353522b5b282b6c,0x4b2b4b55b361df55,0xe32b1e32b4b334b3,0x4d36cf35b3461df5,0x2b245452253435b3,0x2b52250b0bfb2b5c,0x5c22b3b282b72b0b,0x8c53b0e0b2e54455,0xb50e0b2b558c0b2b,0xc5c4b2e0b3b1b0b0,0x1b1d6647337334b5,0x71d71d6061b0741d,0xe0b90f0b1e3b661b,0xb331b4b5c1b4b4b5,0x343441d1beb41b41,0x811b0b1b083e3b2e,0xb00e1ba0e1b4b1b0,0x831b11b01b0b1b31,0x21b6801b01b68183,0xf81b1b821b91b91b,0x1b81b81b81b81be1,0x81b81b1b881b81b8,0x81b1b81eeb1e4d1b,0xb1b81e4d6bebec6b,0x81b1b86b4d4d6b81,0x1b84d1b86bebec6b,0x4b1b5c1b20b0b21b,0x1b6ec1df331b5b1b,0x21b1b0bc03360306,0xe1b41b41b1b21b5b,0xb4040fccbfccb5b1,0x65b5b0e1b5b1b1,0xc2b22b2b22b442b6,0xdf2b0e31e2b4b2ba,0x603062b60d1dffc1,0xb5b282b05d1df033,0xb5b82b42b40e2b22,0xb2bfccbfccb8c8c2,0x882b2b80e2b40402,0xe41b441b60065b5b,0x412e411e4eb0e4a0,0x4241b44240b40b42,0xb772e1b5e420e45b,0x771bde47be41e5b1,0x4b23b3b271b73e1b,0x6b6b133134434baa,0xbb03360306462992,0xc6bbbbb6b1b81b80,0x6bbbbb6bfc1cfc1,0xbb6b6bbb6b20f0bb,0x6b0bb06066b60e6b,0x7763e31e4b2552bb,0x4b5335275b2035b6,0x3e35b334b334b30e,0x35b433bb35b0e3bb,0x7997b7b23f3c7b34,0xb3b23b22e7b27b27,0xd7b6bbbbb6b7b0e6,0xb24247b0c4bb46b6,0x46b997b7b6b991e7,0x15e4990dfa0e482e,0xb6b44662e46410e4,0x8b6b8b5e46b8b6b8,0x92e6b5e48b998b6b,0xe404406e46b6b9fc,0xb0b47b996b24424,0xb4c200beb225225,0x5334b5c5c4b2250e,0x329921bbbbb1b533,0x1e540e5eb53c54b3,0x335452b5bb54c533,0x9332c8b4b4b594c5,0x34b3c3c4b51b1b59,0xb0740ebb66473373,0x7b669c7bb7bb606e,0x4bbcbb4c5bb57b99,0xb3323fbb3c4bbb0e,0x34349940ebb4bb4e,0x20b0b2995b445b2e,0x21bbbbb1b3e31e4b,0xb94b4b35ab34c299,0x433eb99334b334b4,0xb4d26b39bb33bb33,0xda4d4b4d26b0b4d0,0xd44d3bb0bb4b4da4,0x6b16b36b34d14d04,0x9bb06b66b0bb0bb6,0x6beb6bec6b06b1bb,0x6beb6bec6b4d6b4d,0xe6b961df6b6b4d6b,0xbbbbb6b1eeb1e4d1,0xde1f6bbbe1fbb6b6,0xbbb6b6bbbbb6b1e4,0xbbb6b6bbbbb6b6bb,0xb26b95f6b4d0e6bb,0x1bb3374baa4b23b3,0x1bb9229c6b334133,0xbbb6bbcbb06b6b21,0x2fbbbbeb02fbbec6,0xbeb4dbbbbeb9cbb0,0xbbb6bbbbb0e6bbb6,0xcf1540f30e10ebb6,0x2b37bd61df2b34b8,0x430313a2ba2b4e1,0xb2c2b7002b12b1e1,0xb159cf12b12ba5b2,0x2b2c72b12b114412,0x14a18c1a071df1a1,0xdf2c117170e1331a,0xc112b142c7b11e61,0xb2ba2b1e10b22512,0x72b1e10e312b1e34,0x315545a22b7b282b,0x4b2b4b57b40f51e1,0x4332b2b1e3a334b3,0x37b373c61df7b0e3,0xb2e10b2b002b537b,0xb433034b0e2ba0e2,0x2b62b111e31102b0,0xe2b92b22b62b02b0,0x454452b2b5a2b520,0x2b52b2b51133112b,0x44b0e2b52c2b57cf,0x4ba774b13312b2b4,0xb42b42b11e31a4ba,0x77b3131313142b42,0x12e4cba44544572c,0xa5a51e41e0103e13,0x51971df1571df0e1,0xe1471df1e1a8f1,0x1df1a0e17b55d51e,0xe00e1a1e1cb1a187,0xf1e100e103e11ea1,0x71df7b1e1771dfbc,0xb5eb451e0d5f6e12,0xeb1031499fa4cb4,0x3314b5a54eb47b40,0x3317b55d5acf0051,0x3101a4ba4ba004b1,0x3b3b2076f07b3131,0xe133134437a74b2,0x7033603065b62992,0xcaa76b1b81b876b0,0xe140404476ba1ca1,0x706066b66b76b170,0x4b7270b70b727110,0x714071e400e7a0e7,0x1440400776714070,0x6b442e6b07376707,0xc449c1e7b1e74774,0x71e41e7b1e747749,0x474470e47b47b474,0x5bab5bab5b3e7477,0xb1df0ab1e0ab5bab,0xc1eab75b7b71e00,0x203b03b0e00cabab,0xc8d0c77b7b73e020,0xf0cc0ac0ac0e00cc,0xb7bcc706d3e0731d,0x73e06b00d0e07cc7,0xe07b005b2e077b7b,0x7b5b17bd2f10e7b1,0x23b13b1aa7b77b5b,0xa1770e17b1144121,0x12ea14a16d1ac1f1,0x7b1471712c7b0e14,0xbaa70077b1404011,0xe17b715b1144917,0x7b9b17b12123b13b,0x4a16d1aac1a1ab7b,0xb171715b11412ea1,0x75b140400e145b5,0x7b11ea7b5b7b5b07,0xea7b2e01e415b2e1,0x11e01e40e17b5e11,0xe4ab0df4a40e1a5e,0x3e1271df42e11e02,0xa6b7b6b7b1e01e10,0x3e1216b0e11e01e,0x13b0e11e01ea6b2e,0xa0e11e06b2e03e12,0xe10100e11e03e1a1,0x5b1e101102e11e03,0x5b8babab5babab8b,0x7b115e01c1c1ea1c,0x1df0ab6e011ab5b9,0xb11e01caa1c0e10b,0xab3bab2ab1e017b7,0xaa1c106d1e03bab2,0x1c1caa1c1c1e011c,0x101ae01007b001aa,0xac5e025b1127b110,0xacac11caa1c1e01e,0x11caa1c1e0ac2e01,0x1001ac6e01c1fc1f,0x11e011caa1c11e0,0x3b11e3b1e01e3b01,0x6e0df1e03b2e013b,0x10015e01aa11e3b0,0x1011e013b3b11e0,0x4303131ea55b2c5,0x12c5e1700715b1e1,0x1a112c12c15f71df,0xea14a1cc1ad71df,0x1df5b117170e1331,0xe1440e145b5b11b7,0x1df5081df11315b0,0x5b5bc71df5b34be7,0xb4b250b5b0b5b251,0x5b4433034b4b1ea4,0xb070765b111e3110,0xa52e195b005b5b65,0xc57513315b5454b5,0xa4b444b4b5b55b52,0xa4baa4ba774b1331,0xb445b4745b11e31a,0x75b3113113131445,0x1e34baa4b255275b,0x25b6b775b10e315b,0x30e4b5335534e192,0x5b445b0e3a334baa,0x3a71df0e315b1433,0x2b0b2b0b4140e173,0x400e2ba0e2b4b2b2,0x1402b02b1402b10e,0xb02b62b02b02b62b,0xb1e42e2b02b92b32,0x42b446e2b42b2b42,0x1e41e3b1eeb47b7b,0x47b442b42b42b42b,0xb22b3e3b47b3b47b,0x2b1b2b22b0b2b0b2,0x2b12b5e02b2b1b0e,0xe01e2bde012b32b3,0xb1e01e2b1e01e2b1,0xfe01e3b1e01e8c02,0xb0b2b351e01e3b00,0xb1b0e2b1b2b250b2,0xb14e012e016e02b2,0x2b52b522b90e2b22,0x2b52b51e01e51e0,0x2c6b1e0755702b1e,0x111e05757de06beb,0xe150e150e150e13,0xe120e150e153e15,0x41e21e52e1215e52,0xe41e11e21e71e11e,0x1151311e25e11e21,0x512115150e150e12,0x1713150ea4a1a115,0x1131e1454451220e,0x353e12e56e158e15,0x53350f5a53e16e53,0x357e15111ea1e70e,0xa1a17b11e7353535,0x15b1917170e14141,0x212b1125b1e1291e,0x320e413ea4a0b20b,0xa17b0e178783e152,0x91e17100e10141a1,0x1e1291e1ab5b1e19,0x20b21e8b18b1128b,0x123251e46ea14a0b,0x1d2f1e178781e75e,0x100e140e1a0e1a0e,0xab0e190e170e103e,0xb1e718b2e11e41ea,0x1e71a1e11e4a41e8,0x51e75e15e41e11ea,0x5a0e54b5050b5350,0x5051505150b500e,0x90e5156505056515,0x1e55b445b04fe525,0x5b45b1e51e3b1eeb,0x1e3b5e5443b443b4,0x59e144e121e1a6e1,0x57545451122e1a5a,0x4a411a2e15b5ab57,0x182e15111ea1e71e,0x4e10de11e75e424e,0x21e1454585855e10,0xe11e485858858851,0xe4141e11ea1e81a1,0x250e878824e15115,0x51b0e51b5250b535,0x53535150540e500e,0x5050515251505251,0x7781e51e7c02fe52,0x1e3b87781e51e3b8,0xb1e10e3b73b3b7e5,0xa0e1a0e1001e10b0,0x20e103e100e140e1,0xe41b81b820e100e1,0x1b81b80e67661e11,0xe11ea1e61a1e11e4,0xe61e162e11e41e61,0x2e1025e152e15111,0x151e11e40e12110b,0x41e51e11e21e71e5,0x51e152e12111e21e,0x12542e571e55e21e,0xe21e0b10b0e210e2,0x21e71e0b1e51efb3,0x54e21e71e0b1e51e,0x55e21e0b70b1e21e,0xe5cb4b55250b5352,0x150510e500e57da1,0x2565050565150505,0x51e2b02fe5259535,0x3e52b51e5b1eeb1e,0x535051e5b5e55e2b,0x500e5a0e54b5050b,0x565150505150510e,0xfe52590e52565050,0xb4d4deb1e51e2b06,0xd2c5e55e2b1e52ee,0x6c0b0ab0ab04d2c4,0xab6c0b40f0bbc10f,0xabab691dfab40fab,0xcf8b2ab2bc10f8b2,0xf5cfb0eab00ababe,0x10f5cfb10ffb5c10,0xc2d2d10f0e70f50f,0xbb10fbb1b810f4c4,0x2ab8bbc8b10f281d,0xf10f10f4c2d2d4c2,0xb1b801b01b810fcc,0xb82882881b81b801,0xb81b81b81b1b81b1,0x84e1b8891df6b1b1,0x1bd81df4e1b82e1b,0xc10f8fb0e1b1e80e,0xf70f90f70f90f4c4,0xb1b81d1b1b1e6b90,0xf1b81b8651df1b81,0x1b85e6b4c10f4c10,0x1b81b801b1b8dc0e,0xb1b82882881b81b8,0x1df6b1b1b81b1b81,0xe1b82e1b88e1b8a9,0x51f0e80e1b191df0,0xfb0e1b890f51f90f,0x81e6b90f2d2d51f8,0xf2d2dccf879f0e1b,0x81b81d1b1b1e6bc8,0xc0b04c04c01e6b1b,0xb91df2c4c556c0b6,0x4c8b28b2554c4c,0x5cfb5cfb4cfb554c,0x3e4c2d4c8c8c5c4c,0xcbb1b84c2d2d4c2d,0xc11628b8b281dbb4,0xa1c00112b3766c76,0x11776c76c11e01ca,0xe0b726c4c6c4c06c,0x6078e0fb75c72270,0x4c6c0e06c77278b2,0xbabdd072e08d4c0,0x56c0bdd0b6c61f6c,0x91df61fab21eab5,0x981dffcf1eab2ab2,0x1f5cfbabab00abab,0x7c7c5cfb50ffbfd6,0xbb889b2b2b551e8c,0xbbc8b61f286cbb9b,0xf9b9b2b552b22ab8,0xb822b2b26e861f4a,0x882b0e86b5e82b82,0x2b2b882b882b882b,0x2be81df82b82b2b8,0xb2b9b8fb1e81b1e8,0xe6b30f8c30f8c9b2,0x1e8851df2e86c881,0x2b6b2b6b2b9b2b9b,0x858582552ae81e6b,0x5858858850e86b1e,0xf291df8558858858,0xf7c1b0e8585391d,0x557c8fb1e830f7c3,0x4af8e7f1e81e6b7c,0x3e86c881e6b0cf55,0xc0b50b544f56b56b,0x52521e52c2c556,0xcfd55c55fb5fb4c5,0x52b2b52b0e52b8c8,0x28b5256cbb55882e,0xc0606fd1df06c0e0,0xc7af7330c53ab70,0xe757508051b01b0,0xf07c9d09d0ccf4af,0x72e08d78c77c00b1,0xb005afbc007060e0,0x66c61e051e0706b6,0x7c5c7040f50b1377,0xc100c0c3bbc6c64c,0xf330c7bfb1df13bb,0x3d40fabdd23bda1d,0xe00c2c28bbb6b7c,0x35133110014baa4b,0x55005b2d5d5b0553,0x75002d50e00e56af,0xf505008c5550f57c,0x26b6b0557053e0ac,0x1df0e6b446b2426b,0x26b26b66b66b6b9d,0xb1b86b2b0e6bec6b,0xc6bbc7c6b1bec1b2,0x1af6bbb6b9d8c9d8,0xfbc6b06b06b06b6b,0x6b2b02b06b9c961d,0xaacb779c1e6b9c6b,0x760701166c44ebcb,0x2b11776c76c0e103,0xb70b05b0c6c5b2b,0xc6c72b72b770b070,0xfb7fb5c75c79c0cb,0xc2b2b606070c8c77,0x72600706672b2b70,0xe3500772277bc8b,0x52d5d6c6562d3355,0x7c7c58c8c2d6e52d,0x50e09d59d55b1f5,0xb2005bc56b4e0575,0x60e6b7b7b6b27b26,0xe6bec6b26b26b66b,0xdf1bec1b51b86b50,0xd7c6bbc8c6b9c6b0,0xe6b06b0e09d7c9,0x9c6b66b66b66b6b0,0x2570057576b9c89f,0x5e1df0e6b33520e3,0x6b26b33633566b6b,0xe58556b0e5ec0e52,0xd557c6b7c7c6b1b1,0xb9c0506b9ca6f6b9,0x571e56b5a0f56b56,0x6c1161e01caa1c00,0x8b1770e176766c7,0xb2720b70b25b995b,0x72c02c2c0e08b770,0x22b8b2ce08d7fb5c,0x4ebcbaacb0e78b07,0x176766c76c116eb4,0xb2b2b1177bc7bc0e,0xb2720b70b25b995,0x9c8dabab72b72b77,0xc8c77fb7fb5c75c7,0xb2b79c2b2b202078,0x270e072600706672,0xbfcfc4b00778b0e7,0x3633565653351e04,0x555b995b056c56c3,0x50e050b2520b50b2,0x505ae07c5c55fb2c,0xb0028b522e06058b,0xc0e3551e04bfcfc4,0x56c3363351566c56,0xb2557b4c6c7b056c,0xc55fb4c50e050b20,0x522e0605058e07c5,0xa0cabc1c0c0e028b,0xf0cbcbc175e01cbc,0xb98bbc0c08b017e4,0xe0bc8bbc8bbcbc98,0xb07bc8b591dfbc71,0xe0bc0e8bbc8b2e08,0xd0f078d3d70d0f1,0x5afce0bc8b8bbc1e,0xa1e0bc0ab78b71e0,0xb70b412df76c0ba,0x55110011740f1447,0xfb7fb5c75c740fdd,0xe75577c8d77c7c7,0x81d0e71b877cf40f,0x54c2277591dfbc72,0x7dd77ab779c756af,0x1b81b8abab07040f,0x41b1b8284821b288,0x1b1b81b1b81b1b48,0x1b8ec1b801b801b8,0xc4c70f8fb0e1b81b,0x1b9c70f90f9c90f4,0x1d1b1b6becec6b1e,0xe1b82af1b81b1b8,0xc4c9c1b81b80e1b8,0x86bec4c6b1e1b4c9,0x1b6b1b6becec6b0e,0x881b81b81b81b81e,0x50581b751b582552,0x7c1b1b8ec1b81b1b,0x578fb0e1b88d7c9c,0x6becec6b1b551b75,0x51b75578f7f0e1b8,0x1d1b76becec6b1b5,0x8851b81b822f0e1b,0x51b56b1b5ec7ec57,0xdf20b2e200fe0b1b,0x7c5c7c5c7c1e2122,0x5c7c1b5c557c5c55,0xcf55ecf1e21b7c1d,0x1dd81df1bbc55bc1,0x191df1b4e21bbc1d,0xd05bc1b3e25bc1d5,0x3b56e3b7e2500bc1,0x6e23b3b53b50e3b5,0xb8fb550efb553efb,0x5981dffcf1e281ef,0xdf55b81dfd8fb5f5,0x8bf6c6ce81df8361,0x391df8291df84e28,0x91df83e2858bf6c5,0x4aa7e2508bf6c054,0xb50b0500114c514,0xfb4c5d55eb56c0b5,0x4c8c8c5c55c55fb5,0x3e54c4c571e56af5,0xb8552c05050b20b2,0xb5e02bc5251d7551,0x5e04b5ba5ba5b4b5,0xb5e015b35b35b15b,0x1e3b23b93b43b23,0xe3b1e03b6c1e3b1e,0x3dcc3dcc05b1e01,0x1e3b00fe01e3b1e,0x7b23b03b03b13b1e,0xb07b4b7ba7ba7b4b,0x3b33b13b07b47b47,0x3b27b170727b13b3,0x2fe3b23b93b33b2,0x6b77b7b73d9c9c6d,0x6b77b7b71e3b6b77,0x77b777b71e3b6b77,0x4b50054e3b7b3b3b,0xc66c0c6c1164baa,0xb5513310440116c6,0x20c23b0c3b25b005,0xcfbac0cacfb553b,0x8c0c8c8c7c0cacfb,0xbb9bbb669b2b2b55,0x220c8bbc8b0c266c,0xb61f0c9b9b2b552b,0x4404baa4b50055b5,0x6c33633565613310,0xe52525b005b556c5,0xc8cac5ac55fb5fb0,0x2e52b2b52b0e52b8,0x5b25b5266cbb5566,0x5b6b1df111bbc15b,0x86d90fccf81b0c01,0xf5b7bbc81d2bbb5b,0x115b1caa1cabab00,0x18babab5b8b00f8b,0xc1ab8b1df104401,0xf00fab8b9b9b0c00,0xfabab8bab8b991d,0xf3cccab5791df51,0xd6d3cabf00fcc3d0,0xf5b5b7b7bcccc6,0x7b5b25b5b10fbbbb,0x24b1bfc0e1b5b7b,0xe01b21b28b00f1b0,0xb255600643340440,0x51b1b0b26b20b1b0,0xc7c5cfb5cfb7b51b,0x281b2b82b555b557,0xcb1ba0e1b8855299,0x1b21b28b10f1b112,0x611bec1df1044011,0xb20b1b0b22b2b600,0x5b2b1b2b1b1b0b26,0x2b5b8c8c5cfb5cfb,0x10f281b582b2b52b,0xe9882b2b225b98b9,0xb8b8ba5ba8b1c5b0,0x7b15b05b45b45b05,0x8bab5b17bab5b8b,0xb8b8b5b5b7e8b05b,0x20e928bbc3e8b7b7,0xd3c3d5b5b3d3d8b9,0xb3cbbbbbc3c7b7b3,0xbbc5b7b5bab8b998,0xb7bbc5b998b5bbb5,0xf8b998b5b998b7bb,0xc3d00f3d115ccd91,0x1c0440113d5c00f5,0xc191f9f1df11caa,0xc00f5cfd9b9b0c00,0x10f10f5cfd00ffd5,0xcc6d6d91f9b91f9b,0xf30f00fccccfbcc,0xf3c3d3c00fac10f3,0xd6dcc6d00facac00,0x10b1caa1cccadcc6,0xbab0b512df00fab1,0xb40fab1044011ab0,0xc1abb02df0e1aba,0xc00f5ced9b9b0c00,0xf00f5cbbf00fed5,0x4c2abab2d2dadad5,0xb00f3b1b1d1d1b4c,0x4c3b3babab991dfa,0xab9b40f10f4c2d2d,0xb6e2122df7e2ab9b,0x5ca2f5ca2f5ca2f3,0x2fbbbba2f1b5ca2f,0xdf691df3b993b1ba,0x891df1bf9fb7fb91,0xb993b1b5c0dfbbbb,0xc0dfbbbba91df1b3,0xb40f1e23b993b1b5,0xbab8b110b4baa4ba,0x310440118b25b0b8,0xe140f5b0c000c13,0xab8b0b40f0b8b59b,0xb9bab9b40fab0b8b,0xf00fed5c00f5ceda,0xadad51f00f5ca31d,0x1bbbbb1b4c4c2d2d,0xc3b3bab98b900f3b,0x1ab15b8b14c2d2d4,0xd3fd91df8bdd59b1,0xb9abb31df3cab40f,0x1caa1ccde91df3ba,0xeab8b00f8b1100f,0xab8b1df10440118b,0xfdd8b9b9b0c000c1,0xf8b00f8bf91df00,0x9be91df9b10f10f0,0xd0f3d00f3c00f74f,0xadd0f00f3ccbf00f,0xbbb00f62f0e00fad,0x1df00f3babab10fb,0xb1c8b0e900f00fc9,0x48b48b00e8ba8ba8,0xb18bab0e8b18b08b,0xc04fe8b08b08bbc8,0xc3d3d98b0e98b8bb,0xc3c3d3c3d3c3d3d3,0xf8b998b3cbbbbb,0xcbbbbbc62f00f62f,0xbbcbbbbbc8b998bb,0x54b338b998b8b998,0x20b5b0b252110b5a,0xb5000c1331045011,0xb2520b40f0b25115,0xdf5c4b5ab40f5330,0xb4b5c7c7c4b5c1a1,0xbbbbb1b54c3357c4,0x522ab98b90a1df21,0xb5fc54b334c33,0x40e50e020b40b252,0x455b5000c5335005,0x330b2520b20f0b25,0xb4b5c4b5c4b59bc5,0x21bbbbb1b5335334,0xb998b332ab98b98b,0x133121542e5a1e5a,0xa444b3e21e51b52e,0xb771ba2e34b31331,0xb42e3eb313311e21,0x3131310e31e24741,0x20e370e34a1df331,0xeb5a54b1e23320e3,0x25752a1df1331545,0xa774b1331a444b1e,0x11e2474eb13311e2,0xb533031e23131313,0xb500e5a0e54b5050,0x505651103033e10,0xe315e52590e52565,0x774b13311e45e511,0x5e4113311a4ba4ba,0xe072c77b31313131,0x1414e044a0e44b45,0x490e4245e0143535,0x5454551e06c56c52,0x55441e06c56c51e0,0xbc7cbc7c1e0430f,0xb4051e0545400fe,0xe4a0e44b4050b4,0x6414353514142424,0xb525050424640404,0x8b58b2e545458b58,0x9c7c4552e45b57b5,0x45545b7b7b5b9c7c,0xb7b7b5b54545457e,0x51171e4871b87785,0x3e20e177551b8115,0x81b551b1551a44fb,0x51b15511e280e71b,0x15114e247741b845,0x5e257751b8212151,0xe71b7250b70b735,0x51707474700e71b,0x6727180707681705,0x1b51b51b51b52535,0x7c1b51b5785872e5,0x7b877875579c7c9c,0x781e7b877875571e,0xb0e1787857575775,0xe1a0e1a0e120e10,0xe100e103e100e10,0xe01e11e01ea20e19,0xe1041e04c6c4c6c1,0x15e0101e11ea1e01,0xe120e10b0e11e05e,0xe100e100e1a0e1a0,0xea20e190e100e103,0xe01e5b1e01e11e01,0x1e11ea1e01e1041,0xc0712b1e05e15e01,0xca6ca6c4b6c22b06,0x706c42b32b06c4b6,0x2b0726c1736c36c1,0x26c96c96c26c22b1,0x2b6c2e2b6c2b6c2b,0x6c2b6c2b6c2b72b7,0xd78c30f2b2b30f8c,0x8cbc2c6c776c78c8,0x2b72b4d2b9c2b72c,0x775a1df72b2c2b2c,0xb76c76c2c7bc776c,0xb5b22b0b5b0b5b12,0x2b05b4b5ba5ba5b4,0x35b35b15b05b42b3,0xb65b05b05b65b15b,0xb8b2b22b12b95b25,0xb2b8b2b7b2e2b8b2,0xb5b5b2bbc8b2b8b8,0xc5b5b2b2b3d0e5b2,0xbbc8cbc8c3d7b7b8,0xb5b2b5b2b5b2b2e5,0xbbc7bbc2b5b2b5b2,0xe5253565255e5b7,0x4e012e016e070e57,0x51e01e520e595251,0xe01e51e01e51e01e,0x1e51e05ae01e6b1,0xe1a0e1a0e18b111e,0xe170e103e100e140,0x8b11e41ea8b0e190,0x11e4a41e8b1e72e1,0xe15e41e11ea1e71e,0xe1a1182f0b111e75,0xe0b0e13b1178e142,0x1e11e4a45e0b3e15,0x5e15e41e11e3b1e7,0x40e1a0e1a0e11e3b,0x70e103e10b1100e1,0xb1e4a43b0e13b0e1,0xe0b1e3b1e71e11e0,0xe15e0b3e15e41e11,0x5130b59c54b1e3b5,0xe54a1df351b85151,0xeb4884ba853b1b80,0x3b3b20e382e31314,0x1a113b3b33b38332,0x2e13a1df0b5e142e,0xb1e11e40e13b116,0x1e0b1e11e3b1e81e,0xe11e3b5e0bbe15e4,0x1a0e1a0e130e10b0,0x160e103e100e140e,0x10b115e0b20e190e,0xe71e11e4a45e0b0e,0x3b5e15e41e11e3b1,0x1a0e131e1001e11e,0x103e100e120e1a0e,0x15e0b20e190e160e,0x11e4a45e0b2e10b1,0x15e41e11e3b1e71e,0xe130e160e11e3b5e,0xe100e140e1a0e1a0,0xb20e190e160e103,0x1e45e0b0e10b115e,0x5e41e11e3b1e81e1,0x21e1001e11e3b5e1,0xe140e1a0e1a0e12,0xe100e120e103e10,0xe61e145451b51b52,0x61a1e11e41b51b51,0xe11e41e61e11ea1e,0x142e1a111e61e162,0xb1122e13a1df0b5e,0x1e0b1a1e11e40e13,0xe41e0b1e11e3b1e7,0x5e0b1e172e10b115,0x350b5b0b5b251e3b,0x5b4b5ba5ba5b4b5b,0x50515b05b12b42b0,0x65b05b05b65b15b0,0x8b58b525b95b3525,0xb58b58b2e52b52b5,0x557b5b2b2b5b5b55,0x5b2b552e5b1eeb7b,0x7b2b5b2b5b2b5b2b,0x251e5b55b55b57b5,0xca6c4b6c3504d06c,0xc12b42b06c4b6ca6,0x52516c050516c06,0xc96c96c26c26c04d,0x552b52b56c56c526,0x56c56c54d556c5eb,0xeb55ebeb2b2beb6c,0x2eeb6c6c4d4deb6c,0x2beb2b4d2b4d2b55,0x5eb5eb54d56c2beb,0xa0e8b0e04d6c4d6c,0xdf8b175e01c8ba8b,0xe8b08b0178b8bee1,0xf8b71e03e8b98b90,0x4e8b3e078b8b6a1d,0xb1e075d5d703d1e0,0xb1e08b78b7de01e8,0xb52b2b5a2b50b2b0,0xe0b10e5152b4542,0xb27e0b2b2b53b2b5,0xb20b0b00b00e0b20,0x771b75571e2b20e0,0x576e2b552b1e3b1b,0x525a1e3b53b53b57,0xb70e5115452521d7,0x7c7fb7fbfd75c75a,0x782b52b52b0e577c,0x522776a1df8b7287,0x55c5ab0070e52b1e,0xe51d4552521d4c52,0x5cfb5cfb53b0e0b2,0x2b52250e0b8c7c7c,0xb5523b3b287780b,0x1b50b3b000b52b0e,0x5158e01c1b1b5a1b,0xe3b500b0151b51d,0x71e0b07c1e00e3b5,0xb0bde01e3b1e0755,0xe0b20b3e00b20b20,0xab2e053b53b1e020,0xc0c1164baa4b00c,0x310440110c60c61d,0xc0b25b0055b5b13,0x5c0c0cab0b20c20b,0xd0c5c81f0cccac0c,0xb5b7b7bcc0ccccc6,0xc261dbb0cbb660c5,0xb7b7b5b220c0e8b0,0xc4c05b5b10f0e0c5,0x133104404baa4b04,0xb5b1d336335b65b6,0xc0b20b250055b5be,0x5c5b5b81f5bcc4c4,0x3e5b7b5bccccac5b,0x5b5b665b7b7b5b7b,0xa5b5b25b5b261dbb,0x1df104150e1df1eb,0xaf51b0c018af159b,0x86c2b9b2b87c30f4,0xb5b7a1df9b2b7bbc,0x1c1c9b0ea9b1c9b9,0xb9b5bbaf9b9b115b,0x1009b0e49b0119b8,0x9b9b4c1dfcb1df9b,0xb8b00f9b0c009b11,0x9b8b9b8b9a1df9b9,0xe9b8a1df9b61f9b,0xb9bd0f9bcc3d9b3c,0xb5b5b7b7bcccc6d9,0xb5b25b5b61f9bbb9,0x4b55fcfc1e55b7b7,0x2523e1df9b50021c,0xf35500559c450e05,0x21b560067553dc1d,0x7b5850b2520b9b0b,0xe57c9b9bfb5cfb55,0x7b98b99b282b2b83,0x2b2baa1e2b885522,0xe1df61f2b112cbcb,0xb0e42b0112b22b24,0xd1dffc1df2b1002,0xb21b2b6006112b2b,0x2b82b0b22b20bec0,0x8c5cfb5cfb2b2b5b,0x85582b2b52b2b58c,0xb5b0e9882b2b2992,0x1c8b8ba5bf2fa0e8,0xb05b45b45b05bb0f,0x5b17b8b5bfaf7b15,0x5e8bbc8b05b08b8b,0x3e8b7b7b8b8b5b5b,0x9b0b8b0e90b98bbc,0x7b7b3d9b3d5b5b3d,0x8b998b3cbbbbbc3c,0x5b9b5b9b5b7b5b9b,0x8b7bbb7bbc5b998b,0xe80e98b998b5b99,0x81884843e8990dfa,0xfe81b8860e86810e,0xc3d3c3d0b890b901,0x998b1e83c7b7b3d3,0xe862f7b7b7a1df8b,0x7b998b1e88b998b1,0xdf9b9b110e9b8998,0x9b0119bac9b9b202,0x9b0ea9b1c009b0e4,0xf1dfaf1df9b11c1c,0xf9b0c009b119b9bc,0xbfd9b9bf0f0e9b00,0xc2e9b91f9b61f9b9,0x1f9b30f9b8c9bfb8,0xcac9b9b3d3c9b9b6,0xcad9b9b7c9b7c9ba,0x151c1c9b0ea9b1c8,0x19b3b9b51bf9b9b1,0x19b9b009b0e49b01,0x119b9b0bfc02df9b,0x9b5c9bab9b0c009b,0x7c9b9b50f9b8cf0f,0x1d1b2b2b21e58c8c,0xb9a1dfab9b3b1b9b,0xd9b2b552b3b3b9b9,0xea9b1c1e9bab9bd,0xaf9b9b118b1c1c9b,0xe49b0119b8b9b8bb,0x1dfcb1df9b1009b0,0x9b0c009b119b9b4c,0x8bba1df9b9b8b00f,0x1df9b61f9b9b8b9b,0x9bad3d9b3c0e9baa,0xc0e9b0ead9b9bd0f,0xb2ab9b61f9bbb9b2,0xfa1e8b0e99b9b5d9,0x8bb0f1c8b8ba8bf2,0xf8b18b08b48b48b0,0xb08b00e8b10e8bfa,0xe98b9bc02fe8bbc8,0xb3d2c3c3d9b8b8b0,0xcbbbbbc3c5d3c3d9,0xb2c9b2c9b8b998b3,0xbbc8b998b2c9bbb9,0xb998b8b998bbcbbb,0x412120b10b1aa118,0x20e11ea7b7b77114,0xe104400e12b17b21,0x5c1a15b7b3570071,0x170e151a14a16d1a,0xc0e1422118b9117,0xb2ab20b40f0b20c,0x184baa4babab0c0c,0x10b810f80b40f0b1,0x55b000c133104401,0xfed5c10f5ced5b00,0x70f51f10f5c81f10,0x10f4c4c2d2d10f0e,0x10f261dbb10fbb66,0x4c2d2d4c22ab98b9,0xe610fca1df10f10f,0x64e81b7e81e61e80,0xe680804e8484883e,0xf90f4c4c10f6ed1,0x661e6b90f70f90f7,0x10f1e6e51df2e61d,0xe80e65e6b4c10f4c,0x83e68e81b3e81e65,0xf51f0e800e83838,0x51f6ed1e690f51f9,0x8f1e61e6b90f2d2d,0x6b2cf2d2dca1df60,0xc4c1e6b1e61d661e,0xb2c4c4c2c0b20b24,0xeb8133104404baa4,0x5b0beb0b338330b8,0xc81f4ced50055b00,0xc70f70f5c4c5c4c5,0xc2d2d4c2d3e4c2d4,0x299261dbb4cbb664,0x3b2b03b22b03b22b,0x2b3b2b3b2e2b3b2b,0x6c3b2b3b2b3b2b3b,0xb03b4b6ca6ca6c4b,0x6c36c16c03b22b22,0x26b0bb02b22b16c3,0xf8c23b03b03b23b,0x8c3d8c8c30f2b2b3,0x9c1e3b6bbbbb6b9c,0x3b2bbb2b6b2b9c2b,0x3b6bbbbb6b2b3b2b,0xb3503b254e3bbc3b,0x553b53b53b53b503,0x53b53b53b556c53b,0x4b6ca6ca6c4b6c3b,0x513b06c46c46c06c,0x26b0bb052513b353,0x3d7c23b13b93b23b,0xbbbb6b7c557c3d7c,0x1df55da1df1e3b6b,0x6b1e3b6bbbbb6be4,0x251e3b53b53b5bb5,0xe511e315e500e305,0x3033e1250540e548,0x5452565050565110,0xba774b13311e420e,0x315e4113311a4ba4,0x55e079c77b313131,0x545e52e03e51e01e,0x1535351514e040e,0x5451e020e545255e,0xde02c8c7c2c1e01e,0xe5052505251e01e5,0x1525250540e5405f,0x6505056515353515,0x1e5451e425050525,0x5b7b7b5b7c8c7c8c,0xb7b7b5b5e55e43e5,0x4e58ee5352565255,0x51500e5450570e57,0x5251505056515050,0xb1e81e51e7c25356,0x7e51e7b1e81e51e7,0x1e353e65e50e31e8,0xe5330350e6066ae5,0x1e67c4b7c4b0e570,0x51e67b4b6b4b5335,0xe65667b6b6b7b533,0xe535250b52535351,0x1525250540e5405f,0x6505056515353515,0xeb1e51e415050525,0xe3b7c3b3beceb7c,0xe11e3b5e55e41e5,0x11e02b52b511210b,0xe12b52b52b2e01e,0x3e100e100e1a0e1a,0x1e020e190e100e10,0x101e11ea1e01e104,0x13160e11e05e15e0,0xe10b111e01e0b1,0xe1a0e1a0e11e0b1e,0xe100e103e100e100,0xb1e01e11e020e190,0x11e05e15e01e11e3,0xe02b52b511210b0e,0xe12b52b51e01e11,0x3e100e100e1a0e1a,0x1e020e190e100e10,0x101e11ea1e01e104,0x310b0e11e05e15e0,0xe10b111e01e0b11,0x1a0e1a0e11e0b1e0,0x100e103e100e100e,0x1e1041e020e190e,0xe15e0101e11e3b1e,0xb50b51513511e05,0xe17170e12131a1a1,0xa3ba4a3b5120e190,0x150e140504451a55,0xb11310b2e105075,0xb1e00e10b111e01e,0x100e1a0e1a0e11e0,0x190e100e103e100e,0x3b1e01a1e11e020e,0xe102e15e0101e11e,0x512b050b2b051e01,0x2b2e52b52b52b52b,0xa1e2b52b52b2b52b,0x2b42b35054b0e2b,0x2b62b12b353512b,0xe2b92b22b62b12b,0x71d75571e2b8c2b2,0x76e2b552b1e2c1d7,0xb2572c72c5757575,0xb52b52b512b250b2,0xcf2b52b2b2e52b52,0xe2ba2e2b55b2b5d,0x512b02b42b35054b,0xb02b02b62b12b353,0x2b22b12b92b22b62,0x5b2e8c558c1e2b8c,0xa1df7e2b552b2b1e,0x5b55b55b59c0df5e,0xb0b2b3b3b423b21e,0x33124424baa4b0b2,0x3066b629923b3b1,0xcfc1c3bbc0bc0336,0xb02b03b2ceb6bfc1,0xb06060e3beb3b3b2,0x50b2b350b2b25eb3,0x2b2e52b52b52b52b,0xe2ba1e2b52b52b5,0x512b02b42b35054b,0xb02b02b62b12b353,0x2b02b12b92b02b62,0x8cebeb55eb1e2b8c,0x2b0e3b8c3b3b8ceb,0xb53b5eb5eb6e2b55,0xaa4b2e53531e3b53,0x6b776b133123324b,0x7c053b2118b9223b,0x3b8b7c55eb3b8b2c,0x55ec1e53b52b55eb,0xb12123b13b153bbc,0xac1a11b81b86b716,0x1170e1413ea14b1a,0x81df281df1221199,0x76b16b0e14040441,0xab0c1eab1106066b,0x20203b03b0e00cab,0xbabab5b77b7b73e0,0xc0ac0e00ccc8d0c5,0xc706d3e0b9f0cc0a,0x5babab5b7cc7b7bc,0x77b7b73e0600d0e0,0xb1dfab1e05b8e0,0xb77b75e07b00221e,0x53bab9b53b9b3b55,0xab1e9bdd19b519b1,0x50f9b8cf0f9bad9b,0x8c8c7c9ba4ba4b9b,0x9ba0f9b2b2b55255,0xb9bbc1dfab9b3bec,0x9b133105403b3b9,0x2b119b9bab9b10c0,0xb1560f19b1aa2b55,0xbab77119b1445e1a,0xa150f1a002df1a19,0x170e1331331a142e,0xab7b117d1dfab117,0xb5b70072e19b0340,0x12df1ab1e145b9ba,0xf1a1ab5ab51ab152,0x11ea4a1b0f1a102d,0x17170e13313310ea,0x43040ab5b11bdab1,0x70072e1ab4411bd1,0xe0ab5ab511ab5e1,0x59e02020312df01b,0x5abab55ab5602df5,0xfb0fd0fd0e0abab,0xc8c8d0c07c3e0fb,0xc3e01eab78c558c7,0xdf8b1e02b0060e06,0x75e053e0221e0ed1,0xb5757ab0cab0c755,0xbab8b512df00fab8,0xb1ab1702dfab1ab8,0xccab9bab9b10faba,0x31df00fcc3d00f3d,0xccca4ba4b6d6d3df,0xf5b5b25b5b7b7bc,0xe8b00f5b10fbcbc0,0xb7b5b4040ab5bab0,0xf5b0c000c13315b7,0x1bf9b9b559b0e100,0x19b519b159bab9b5,0xbad0e9bab9b61f9b,0xb9b50f9b8c202df9,0xacb9b4ba9ba4b7c9,0x1f9b2b2b21e58c8c,0xbbafab9b5b61f9b6,0x505049b40ab5b9b9,0x12b3ab39b12b552b,0x9b0e19b5b0c009b1,0xf9b40f9b1dd1515b,0x32c3bcaf27cf0f40,0xfab40f81b5b339b1,0xb8bb2bbbbb8b1f90,0xf1cd2c6b11b16bb,0x2723b73b20c0ab14,0xac70c5750c5ab53b,0xba0e4b7a3f74bac7,0x161330c774b8d7a4,0x660e76671710d0c7,0xfbb726670d770d77,0x335b404022776e1d,0x13313315b770c7,0xb5ab570c75b37371,0x253b902df3bab254,0x5ab50c55b53b72ab,0xd4b75b5ab553350c,0xdf4b4bac6f1dfac8,0xb5b4b4bac7a3fe31,0xcc70c4b8d4b0c4b4,0xe35b4bab4b7cc33,0xb5b760c0d70d0c67,0xe1dfab3b1dfab275,0xc5b0c22ab5bab77,0x3372e5b70e35b35b,0xbdd5237375b0c0e7,0xf4b4b13153552523,0xa334b34e4bfd7f1d,0x8bbbb82b32b32b33,0x3227b9daf94b1df2,0xc7b0e340302b1e,0x2e5a0f75517b3130,0xb74b42f74b753353,0x733a334b374b4b74,0xf9776776351df373,0x403071e37b7b79ea,0x3131ab7370e370e3,0x172721b71b21001,0x74bfd7fd70c57501,0xa4ba4b8c74b4b7fb,0x71612b2b330c774b,0xc776676671716c6c,0x77bc8b726676c776,0x2b9b40402b332b22,0xb5b0e373731312b7,0xb5ab570c77b5b0ca,0x12dfa02df1b9b254,0x52b52b51b72ab25a,0xb77b5ab50c575533,0x4b4bfd8f1dffd8d4,0x2b2b4b4bfd7fb50f,0x8d4b78c338c79b4b,0xb0e37b4bab4b0c4b,0x760c6c76c0c670e2,0x7ae1df8b5b1dfab2,0x2b0e32b322ab7b8b,0x9b2b7b2b9b2b9b2b,0xcab7b373737372b,0x1530b0e50b70b57b,0x74b74b30f74b7010,0x73733a334b374b4b,0xc7b73b6776a61df3,0x3403070e33b3b77b,0xb3131ab73373370e,0x20bb02df0b237b35,0x7becf55131530b25,0x4e4bac9f1df4b4b5,0x5b35b35b33a334b3,0x7b8b1df21b1d1d1b,0x305b0e3227b7b8b,0x3115b3000c35b334,0x11d14b5c40f1550b,0xbbe1df81dc61df2b,0xb8750b70b533033,0x4b90f75c70c71010,0xba4b8d74b4b7b1f7,0x711d0c71617733a4,0x3b66771d770e62b1,0xc3b3b77ce1dfbc7,0xf5b2e31314040733,0xb1aa0c75b0ceb1d,0xf771e14418150b1,0x4a1b1f1a5c1a1dd4,0x1e10b0b3e1512ea1,0xde1dfbc1161712b8,0xe140400e143b3b11,0x525bdd40f5b30071,0x4b710103552521d7,0xb374b4b74b74bfd7,0x762b32b32b33a334,0x32277ee1df7b7267,0x1773373340302b1e,0xbc02df5237b35b31,0xcf51315533552523,0xbacaf1df4b4b57bf,0x2b33a334b4b334e4,0x1df286c6c82b32b3,0x3e3227b7bfaf7bcb,0x38af3340300e302b,0xb3000c37b35b3b3f,0x12120b10b15a3115,0x1a157b750e131154,0x1a33a314a14b1a5c,0xf7b1181712b30e13,0x14030113132211d2,0xbdd37b35b3007133,0xd3d540fa4fe02df8,0x131e8f7b27b112c6,0x32b3abab75fe6fab,0x8f18bb12df1dd1aa,0x2df770e19b11441b,0xf1a402df1a184ff0,0xdf0e1412ea14a1db,0x27b17171e61dfd61,0x9b14040117c1df14,0xe6fbb1df70071e8f,0x20c23b0c3b2ab53f,0xabab550505abdd3b,0x3cfb0cfbfd0c3cfb,0xca4ba4b8c8c7c0c,0xbbb0c1612b2b558c,0xbbb669b660c1bb1b,0x20c9bb90c26bbbb9,0x19b9b40402b552b2,0xcab05531f0c313,0xf578751b71b50cab,0xb23f73c70c70c540,0xb8d74b4b7490df74,0xbbb71617733a4ba4,0x6677bb770e67171b,0x7330c6b7b79bb977,0xc701102e31314040,0xbb5b1bb14b3c5ec0,0x752330a71df7b96b,0x74b753355352523b,0x4b374b4b74b74bac,0x25b3767763733a33,0x3070e32277bb7b7,0x101101317370e374,0x530e50e12120b10b,0xa514a17c1a3c1a15,0x9117170e151a550e,0x3b51e1221e122119,0xe73e14050440e15,0x2ab20bdd0b211050,0xab5691df2eabdd0b,0x3c31f5c80f0dd050,0xdf31f5ca2f31f80f,0x4ba4b31f0ef8f1e0,0xbb6631f2c2c5d5da,0xb0e931f26bbbb31f,0xd1919931f13b122a,0x31f2c5d5d2c3b3bd,0x1df31f7af404031f,0xc0500e0c3131abfb,0x91df8a1df8bdd0c0,0xab9ab80f3c40fab7,0x3c8bc12df59bab3b,0x1131ab15b27b116d,0xb8bab8b0b40f0b8b,0xabab9bab9bab40f0,0xfcded5ccd5ced40f,0xa4badad51fcd5cc9,0xbbb1b4c4c2d2da4b,0x3b3bab0e9cd3b1bb,0x404c2d2d4c2abab,0x9b9b00c00c31314]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2:=[[w3,w1,w6,w0,w2,w4,w5,w51],[w3,w1,w6,w0,w2,w4,w5,w10],[w3,w1,w6,w0,w2,w4,w5,w89],[w3,w1,w6,w0,w2,w4,w33,w7],[w3,w1,w6,w0,w2,w4,w7,w35],[w3,w1,w6,w0,w2,w4,w7,w10],[w3,w1,w6,w0,w16,w4,w5],[w3,w1,w6,w0,w9,w4,w5,w10],[w3,w1,w6,w13,w2,w14,w4,w5],[w3,w1,w6,w59,w14,w4,w5],[w3,w1,w6,w2,w14,w4,w5,w7],[w3,w1,w6,w2,w14,w4,w7],[w3,w1,w6,w9,w14,w4,w5],[w3,w1,w239,w0,w2,w60,w4,w5],[w3,w1,w240,w2,w14,w4,w5],[w3,w1,w242,w0,w2,w4,w10],[w3,w1,w243,w0,w2,w4,w5],[w3,w1,w69,w0,w2,w9,w4,w5],[w3,w1,w69,w0,w2,w4,w5,w33],[w3,w1,w69,w0,w2,w4,w5,w10],[w3,w1,w69,w2,w14,w4,w5],[w3,w1,w64,w0,w2,w9,w4,w5],[w3,w1,w64,w0,w2,w4,w5,w33],[w3,w1,w64,w0,w2,w4,w5,w10],[w3,w1,w244,w0,w2,w79,w4,w5],[w3,w1,w414,w0,w2,w37,w4,w5],[w3,w1,w245,w2,w14,w4,w5],[w3,w1,w416,w0,w2,w106,w4,w5],[w3,w1,w90,w0,w2,w16,w4,w5],[w3,w1,w103,w0,w2,w45,w4,w5],[w3,w1,w103,w0,w2,w4,w5,w10],[w3,w1,w103,w2,w14,w4,w5],[w3,w1,w87,w0,w2,w9,w4,w5],[w3,w1,w87,w0,w2,w4,w5],[w3,w1,w419,w0,w2,w4,w5,w10],[w3,w1,w25,w0,w2,w37,w4,w5],[w3,w1,w25,w0,w2,w16,w4,w5],[w3,w1,w25,w0,w2,w4,w5,w109],[w3,w1,w25,w0,w2,w5,w29],[w3,w1,w420,w0,w2,w4,w5,w10],[w3,w1,w421,w0,w2,w4,w5],[w3,w1,w154,w0,w2,w263,w5],[w3,w1,w422,w0,w2,w4,w135,w5],[w3,w1,w155,w0,w2,w4,w5,w10],[w3,w1,w155,w2,w4,w5,w42],[w3,w1,w127,w2,w4,w5,w42],[w3,w1,w62,w0,w2,w9,w4,w5],[w3,w1,w62,w0,w2,w61,w4,w5],[w3,w1,w62,w0,w2,w4,w5,w10],[w3,w1,w62,w0,w2,w4,w5,w89],[w3,w1,w62,w0,w2,w4,w7,w10],[w3,w1,w62,w2,w14,w4,w5],[w3,w1,w62,w2,w4,w5,w42],[w3,w1,w62,w2,w4,w5,w272],[w3,w1,w62,w2,w4,w42,w10],[w3,w1,w425,w0,w2,w4,w5,w10],[w3,w1,w426,w0,w2,w4,w5,w10],[w3,w1,w0,w427,w2,w4,w10],[w3,w1,w0,w429,w2,w4,w5,w10],[w3,w1,w0,w247,w2,w4,w5],[w3,w1,w0,w177,w2,w4,w5,w10],[w3,w1,w0,w432,w2,w4,w5],[w3,w1,w0,w433,w2,w4,w5],[w3,w1,w0,w91,w2,w4,w5],[w3,w1,w0,w91,w2,w4,w5,w10],[w3,w1,w0,w179,w2,w4,w5],[w3,w1,w0,w104,w2,w4,w5],[w3,w1,w0,w442,w2,w4,w5],[w3,w1,w0,w88,w2,w265,w5],[w3,w1,w0,w443,w2,w4,w5],[w3,w1,w0,w446,w2,w4,w5],[w3,w1,w0,w73,w2,w4,w5,w270],[w3,w1,w0,w73,w2,w4,w5,w10],[w3,w1,w0,w447,w2,w4,w5],[w3,w1,w0,w450,w2,w4,w5],[w3,w1,w0,w54,w2,w4,w5],[w3,w1,w0,w13,w2,w4,w5,w7],[w3,w1,w0,w13,w2,w4,w7],[w3,w1,w0,w455,w2,w4,w5],[w3,w1,w0,w130,w2,w4,w5,w10],[w3,w1,w0,w457,w2,w4,w5],[w3,w1,w0,w458,w2,w4,w5],[w3,w1,w0,w459,w2,w4,w5],[w3,w1,w0,w252,w2,w4,w5],[w3,w1,w0,w252,w2,w4,w5,w10],[w3,w1,w0,w11,w2,w60,w5],[w3,w1,w0,w11,w2,w79,w5],[w3,w1,w0,w11,w2,w37,w4,w5],[w3,w1,w0,w11,w2,w16,w4,w5],[w3,w1,w0,w11,w2,w4,w5,w95],[w3,w1,w0,w11,w2,w4,w5,w7],[w3,w1,w0,w11,w2,w4,w7],[w3,w1,w0,w11,w2,w5,w137],[w3,w1,w0,w11,w2,w5,w29],[w3,w1,w0,w11,w16,w4,w5],[w3,w1,w0,w465,w2,w4,w5],[w3,w1,w0,w39,w2,w60,w5],[w3,w1,w0,w39,w2,w501,w5],[w3,w1,w0,w39,w2,w14,w4,w5],[w3,w1,w0,w39,w2,w14,w5],[w3,w1,w0,w466,w2,w4,w5],[w3,w1,w0,w59,w2,w61,w4,w10],[w3,w1,w0,w59,w2,w4,w95],[w3,w1,w0,w59,w2,w4,w7],[w3,w1,w0,w59,w2,w4,w51],[w3,w1,w0,w93,w2,w4,w5,w10],[w3,w1,w0,w93,w4,w5,w10],[w3,w1,w0,w467,w2,w4,w5],[w3,w1,w0,w82,w2,w9,w4,w5],[w3,w1,w0,w82,w2,w4,w5],[w3,w1,w0,w82,w2,w4,w5,w10],[w3,w1,w0,w82,w4,w5,w10],[w3,w1,w0,w468,w2,w4,w5],[w3,w1,w0,w470,w2,w4,w5],[w3,w1,w0,w471,w2,w4,w5],[w3,w1,w0,w472,w2,w4,w5],[w3,w1,w0,w55,w2,w83,w4,w5],[w3,w1,w0,w55,w2,w9,w4,w5],[w3,w1,w0,w55,w2,w4,w5,w7],[w3,w1,w0,w55,w2,w4,w5,w10],[w3,w1,w0,w55,w2,w4,w7],[w3,w1,w0,w55,w2,w4,w10],[w3,w1,w0,w55,w4,w5,w10],[w3,w1,w0,w2,w473,w4,w5],[w3,w1,w0,w2,w254,w4,w5],[w3,w1,w0,w2,w474,w4,w5],[w3,w1,w0,w2,w94,w4,w5],[w3,w1,w0,w2,w60,w4,w5,w42],[w3,w1,w0,w2,w475,w4,w5],[w3,w1,w0,w2,w477,w4,w5],[w3,w1,w0,w2,w478,w4,w5],[w3,w1,w0,w2,w185,w4,w5,w10],[w3,w1,w0,w2,w479,w4,w5],[w3,w1,w0,w2,w485,w4,w5],[w3,w1,w0,w2,w486,w4,w5],[w3,w1,w0,w2,w158,w4,w5],[w3,w1,w0,w2,w487,w4,w5],[w3,w1,w0,w2,w488,w4,w5],[w3,w1,w0,w2,w44,w79,w5],[w3,w1,w0,w2,w44,w14,w4,w5],[w3,w1,w0,w2,w44,w14,w5],[w3,w1,w0,w2,w44,w507,w5],[w3,w1,w0,w2,w256,w4,w5],[w3,w1,w0,w2,w489,w4,w5],[w3,w1,w0,w2,w490,w4,w5],[w3,w1,w0,w2,w492,w4,w5],[w3,w1,w0,w2,w493,w4,w5],[w3,w1,w0,w2,w259,w4,w5],[w3,w1,w0,w2,w133,w16,w4,w5],[w3,w1,w0,w2,w45,w14,w4,w5],[w3,w1,w0,w2,w45,w4,w5,w42],[w3,w1,w0,w2,w45,w4,w5,w10],[w3,w1,w0,w2,w186,w4,w5],[w3,w1,w0,w2,w74,w191,w4,w5],[w3,w1,w0,w2,w74,w14,w4,w5],[w3,w1,w0,w2,w494,w4,w5],[w3,w1,w0,w2,w187,w4,w5],[w3,w1,w0,w2,w495,w4,w5],[w3,w1,w0,w2,w260,w4,w5],[w3,w1,w0,w2,w9,w4,w5,w95],[w3,w1,w0,w2,w9,w4,w5,w7],[w3,w1,w0,w2,w9,w4,w7],[w3,w1,w0,w2,w9,w4,w42,w10],[w3,w1,w0,w2,w261,w4,w5,w10],[w3,w1,w0,w2,w500,w4,w5],[w3,w1,w0,w2,w191,w4,w5,w51],[w3,w1,w0,w2,w502,w4,w5],[w3,w1,w0,w2,w263,w4,w5],[w3,w1,w0,w2,w503,w4,w5],[w3,w1,w0,w2,w504,w4,w5],[w3,w1,w0,w2,w264,w4,w5],[w3,w1,w0,w2,w506,w4,w5],[w3,w1,w0,w2,w14,w134,w4,w5],[w3,w1,w0,w2,w14,w61,w4,w5],[w3,w1,w0,w2,w14,w4,w5,w29],[w3,w1,w0,w2,w14,w4,w5,w51],[w3,w1,w0,w2,w265,w4,w5],[w3,w1,w0,w2,w508,w4,w5],[w3,w1,w0,w2,w107,w4,w7],[w3,w1,w0,w2,w512,w4,w7],[w3,w1,w0,w2,w4,w515,w5],[w3,w1,w0,w2,w4,w516,w5],[w3,w1,w0,w2,w4,w519,w5],[w3,w1,w0,w2,w4,w521,w5],[w3,w1,w0,w2,w4,w522,w5],[w3,w1,w0,w2,w4,w5,w523],[w3,w1,w0,w2,w4,w5,w136],[w3,w1,w0,w2,w4,w5,w524],[w3,w1,w0,w2,w4,w5,w525],[w3,w1,w0,w2,w4,w5,w109],[w3,w1,w0,w2,w4,w5,w528],[w3,w1,w0,w2,w4,w5,w529],[w3,w1,w0,w2,w4,w5,w530],[w3,w1,w0,w2,w4,w5,w531],[w3,w1,w0,w2,w4,w5,w532],[w3,w1,w0,w2,w4,w5,w268],[w3,w1,w0,w2,w4,w5,w7],[w3,w1,w0,w2,w4,w5,w194],[w3,w1,w0,w2,w4,w5,w533],[w3,w1,w0,w2,w4,w5,w534],[w3,w1,w0,w2,w4,w5,w535],[w3,w1,w0,w2,w4,w5,w270],[w3,w1,w0,w2,w4,w5,w536],[w3,w1,w0,w2,w4,w5,w537],[w3,w1,w0,w2,w4,w5,w538],[w3,w1,w0,w2,w4,w5,w271],[w3,w1,w0,w2,w4,w5,w539],[w3,w1,w0,w2,w4,w5,w540],[w3,w1,w0,w2,w4,w136,w10],[w3,w1,w0,w2,w4,w137,w10],[w3,w1,w0,w2,w4,w527],[w3,w1,w0,w2,w4,w193,w10],[w3,w1,w0,w2,w4,w267],[w3,w1,w0,w2,w4,w138,w42],[w3,w1,w0,w2,w4,w29,w10],[w3,w1,w0,w2,w4,w33,w7],[w3,w1,w0,w2,w4,w268],[w3,w1,w0,w2,w4,w7],[w3,w1,w0,w2,w4,w7,w35],[w3,w1,w0,w2,w4,w7,w10],[w3,w1,w0,w2,w4,w159,w10],[w3,w1,w0,w2,w4,w42,w51],[w3,w1,w0,w94,w4,w5,w10],[w3,w1,w0,w60,w4,w5,w10],[w3,w6,w0,w22,w2,w9,w4,w5],[w3,w6,w0,w22,w2,w4,w5,w33],[w3,w6,w0,w22,w2,w4,w5,w10],[w3,w6,w22,w2,w14,w4,w5],[w3,w0,w13,w22,w2,w4,w5],[w3,w0,w22,w2,w4,w5,w7],[w3,w0,w22,w2,w4,w7],[w3,w0,w55,w2,w189,w4,w5],[w228,w1,w0,w2,w4,w5],[w122,w1,w0,w2,w9,w4,w5],[w1,w6,w0,w181,w13,w2,w4,w5],[w1,w6,w0,w13,w2,w9,w4,w5],[w1,w6,w0,w13,w2,w4,w5,w33],[w1,w6,w0,w13,w2,w4,w5,w35],[w1,w6,w0,w13,w2,w4,w5,w10],[w1,w6,w0,w2,w75,w4,w5],[w1,w6,w0,w2,w9,w4,w5,w33],[w1,w6,w13,w2,w14,w4,w5],[w1,w25,w0,w2,w75,w4,w5],[w1,w0,w178,w2,w9,w4,w5],[w1,w0,w441,w2,w9,w4,w5],[w1,w0,w88,w2,w9,w4,w5],[w1,w0,w88,w2,w9,w5],[w1,w0,w73,w13,w2,w4,w5],[w1,w0,w73,w2,w9,w4,w5],[w1,w0,w448,w13,w2,w4,w5],[w1,w0,w449,w2,w4,w5],[w1,w0,w13,w11,w2,w4,w5],[w1,w0,w13,w2,w4,w5],[w1,w0,w13,w2,w4,w5,w7],[w1,w0,w13,w2,w4,w5,w10],[w1,w0,w13,w2,w4,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 17200 [0x7a1df18b18ec11b1,0x3c1a140f540f565f,0xe1414ea14a16bf1a,0xe16b7b1199116170,0x440e145b6b1e1991,0xe10300e73e14040,0xa153351312123b15,0x30ea314a14b1aac1,0x1199117170e131a3,0x4030440e135b3122,0xf0b21103073130e1,0xf4b4b350b2520b40,0xa334b34e4b5cbf1d,0x6f21bbbbb1b34c33,0xe32c32c227b0e9e,0x37b0300c3340304c,0xbab8bd12dfcdab8b,0x5ab50eabe02dfab8,0x80f3ccd3ccdd91df,0xadadd0fcd3cd9fcd,0xcd2c2c5d5da1ca1c,0x199cd1ab1c3fbbbb,0x2c5d5d2c22eab19,0xc00cab1e6f1404,0xcddd8b19b5cd11ab,0xf02dfcd8bcd8b2bf,0x91df9baa1df9b86f,0xccd3ccde91df00fe,0xfcd3c341dfcd80f3,0xcdcda1ca1cadadd0,0xbc3fbbbbcd20f20f,0xd9af20f0eab3baba,0xcab1e6f1404020fc,0xdf1caf19b9b00c00,0xf9b1e8f18b18bf12,0x1a3c1a10a1df9be6,0x70e1414ea14a1b0f,0x71dfc71df127b171,0xab0e14040440e14b,0x54b5ab5110707ab1,0x2b59b2ab250bf9b2,0xfab5abab553352b5,0x4b5bab5abab5981d,0x50f4b4bcf1dfad4b,0x4b9b4b2b2b4b4b9b,0xf4b50f4b4bcb33cb,0xe2b0e35b4bab4b50,0x25b8b3f9bb3f89b0,0xb22ab5b9b4c1dfab,0xb9b2b9b42b0e3439,0xf33c1df2b5b2b5b2,0xbabab5b37b35b3b3,0xdd51154252dd25a5,0x4bdf1df4b0e3557b,0xb6b32c0e34baa32e,0xe4332c227be8f26,0xa51133ab1e35b343,0x160f151e151511a5,0x112d52d51e01e51e,0x515550f5a151ea1a,0x150e101571df50e1,0xd2d5b1e053351e13,0x2c5e1a5a551015b5,0x57553351e1012df1,0xd0df1a5e15b55b57,0xe4333d0df4a41e1b,0x149e145e11ea1e70,0x111e73434343433e,0xd52d57b5d5d7b17b,0xea4419f4a1a1a112,0xb5b1e101bcf40e15,0xe1c2f5b3e1015b17,0xa115e03432e435b3,0x1e40e17c1df5e11e,0x1c91df5d9af5d1e0,0x19f4a40e1a1e1a2e,0x1df42e11ea1e02e4,0x6e10117b1102e177,0x5a551e01e41e0c2f,0x53e31e15560f510e,0xdfa10e57b556af2e,0xf34b3a2e314baef1,0xa4ba4ba774b2e350,0x171713471df332b3,0xe3037b7b17c1df7b,0x77b77b9e35b2e300,0xb334b34e4b5332e5,0x99c76776439c3e34,0x39c0302e30e7b99c,0xc1df0c37b0e30c0e,0x1e01e53007b30308,0x2e31e01e51e056e3,0x4b1e02e32c0df34b,0xe3ee030010e0101e,0x11e21e01e3231e01,0x115e20e12111e21e,0xa1e71a1e11e40e1a,0xe1411029e14111e,0xd8d01f1e723e15e4,0xc20d0b0d20c01f8,0x1e07a0fa0f71e00b,0xc4b0da0d4b0c1e0d,0xd8d01f7042f1e0a0,0x1e0d1e042f0701f8,0xd01730c30d175e0,0xf06fe010e011e020,0x3e00d70d71e0cc1d,0x540b2520b70b251b,0x74ba751b75350e35,0x301331334b330e4b,0x287412b370300e30,0x70e388403033277b,0xb20b237b37b3006,0x5cfb0e1b57b57b1b,0x6b1b1b4b7c7c5cfb,0x9281b2b82b55ab55,0xb00b00b0b1b02029,0x1b40401b08855226,0x525255060634346b,0x32e4b74ba7533553,0x97277411331334b3,0x370300e30302270e,0xe37340304477335b,0x5e31e01e53403061,0x4b372e31e01e51e0,0x1e4b1e02e33c0df3,0x1e3ce030010e010,0xb10b1a1b1e01e33e,0x770e12b114412120,0xa1b1baa11aa1ec1b,0x181312b2b0e13141,0xc812b1404014218b,0xb21bec1b5b60061e,0xb6b1b0b26b20b1b0,0xcfb5cfb0e1b2b5b2,0x2baba1b1bcb8c8c5,0xc3f281b582b2b52b,0xb0b1b121226b0e9,0x40402b2b226b10b1,0x66b1b6b11b11b188,0x2123b13b12b2b060,0x1aa11b2b1b2b1ec1,0x917130e131414ea1,0x1404044145b5b121,0x51106065b15b0e17,0x305530b0e50b9c0b,0xc3e34b334b34e4b0,0x33b7b7b3b6776439,0xc0e36c0e39c0302e,0x37b37b30301d1df6,0x5530b2520b62f0b2,0xb334e4b57bbc5533,0x1b1d1d1b435b3e34,0x2e3227b7b8b7b8b2,0xc35b337b7b5b030,0x33e01e537b35b300,0xe01e51e01e32352e,0xb1e02e3fb34b2e31,0xce030011e01001e4,0x21e037b1e31e01e3,0xb50303552521d1d5,0x32b3e34b334b34e4,0x302e327b7b267764,0x37b3000c30c332b0,0x52523b112df5237b,0xb57bb81df5533535,0xb34e4bacff1df4b4,0xb2e3ab39b334b334,0xb4d1df286c6c8432,0x4e39b227b7bfaf7,0xc35b33d1df332b03,0xc2e0b37b35b3000,0xe0b00b00b0c0e0b,0xfc1b4b4b5c4b5c4b,0xb0c0607337331b4b,0x71d70c0e640701d1,0x1d1b40331e3b661b,0x23e3b2e3030401b0,0xb330e5451523b3b5,0x3b4b30e4ba4ba4b0,0x776b1331334b334b,0x3030223b0e9eb26b,0x3044335b3eb0300e,0x5340301b1e33b340,0x1e51e00b6e33e01e,0x2e350f34b2e31e0,0x30010e0101e4b1e,0x5a1e01e31e01e3ce,0x1315541e10b4c0b2,0x4ba4ba4b57b4c51e,0xe10e319b1e3a330e,0xe39b27b7b287781,0x37b373aaf334339b,0xf09b254ba5aa537b,0x3112b454452e1060,0x5c81df4c57ab5113,0xbaa4b4b7bab5ab4c,0x31a4b444b4baa4b4,0x9ba4ba4ba774b13,0x69b111e31100e324,0x99b94c27b64c0707,0x47b4749b11e3127b,0xab77b3131313149b,0xb81b86b6b3b23b27,0xcfc1c6bbba4ba4b1,0x26b6b1331bb6bfc1,0xb4dbb6b226b1996b,0xbbb6b6beb0bb06bb,0xb20b2bb6b06062e6,0xdf2e1b2b1b41b1b0,0xb1b4b5c1b6b1bd81,0xf331b1d1bfccbfcc,0xc1b030331b01b03a,0x4021b8b21b1b4db,0x860065b5b2e1b5b4,0xb3b23b21b6b2b46b,0xbe81df1e842b80e2,0xfccb8c8c84bac886,0xdf33830e86c8fccb,0x1df8030338080161,0xb9b288b22b2b4d66,0xb880e2b882b40409,0x6b1b46b1b60065b5,0xb1b2b0e6b8b6b8b8,0xccb6bbba4da6b1b2,0xb4416b4d177fccbf,0x6b04d6b6b0e96b6,0x7744dbb6b090396b,0xb5b06b00e40400e4,0x61b81b84406066b6,0x6b8ec1b81b81b81e,0x6b1b1b81b1b6b81b,0xb01b801b6b8891df,0x2c2c31f680f1e606,0xb30ff8f30ff8f30f,0x6261df2e6bb665e6,0x3e6b2c31f2c31f7e,0xb9d1df6b6b46b6b4,0x6b6b3b23b20e64e6,0xbba4ba4b1b2b1b2b,0xbb0fcbbbcb6bbb6b,0xe96b24413317336,0xb336036b06b6226b,0x1e4bb40c1e44dbb6,0xb66b66b6b0e5b45b,0x6beb6b444dbb6b66,0xb7b27b0b7b27beb,0x776b47b7b44d446b,0xb4b7ba7b4b2e7b6b,0x6b47b7b44d444da7,0x40710e402e7b6b77,0x140767b1407b07b1,0xe407b97b37b07b64,0x747447b47b4746b1,0x70e7b70e7b47b7b4,0xb41b4481e61b81b8,0x83b1b283b1b28481,0xc44d444d1e61b81b,0xac2e7bcb7b40e7b9,0xe41e646647e61e7b,0x7b47b4407b4407b1,0x7b27b7b47b40e64,0xe4b5335525220e7b,0xb67763e34b334b34,0x3227b7bb7bbb2435,0xb35b0e3bb5b0302e,0x83b23b207b30030b,0xc93c3ca4ba4b1b99,0x742133199fc991c3,0x33909022eb1e922,0xeb0e96b6b44eb03,0x60695b0e9eb5b09,0x1e01e8b1e01e8b99,0xc1cfc1c0cb1e05e9,0x2ae01e91c2e91e0f,0x1e8bae05e91e0900,0x1e41e91e01e41e0,0x1e41e91e01e4041e,0x4412e41e04002ae0,0x20beb0b254b8e041,0xbdd5350e35540b25,0x34b30e4ba4ba4b57,0xe30301331334b3,0x7beb287782b3eb03,0xb7b4403033241d2f,0xb53935b3000c3347,0x4b0cbb0c5bb51b51,0xfc4bfc0e4b3c4b3c,0x700ebb060733733,0x7b660c7bb7bb0e64,0xbb40337b0c9bb9bb,0x300c99bb40bb0bb,0x33552529904902e3,0x4b4b94b4ba4ba4b5,0x6b776b1331334b33,0xe943343422410e92,0xbb1e39340300e340,0xe4b350b20b234030,0x1bbbbb1b3e34b334,0xe9332b32c27b1e92,0x39030bb3340307b0,0x3ca3ca3c8b992e8b,0x7b199fc991c3c93c,0xb0e4244bb77bb17b,0x4409099440e947b7,0x1e544090bb9eb949,0x31e01e51e05e31e0,0x1e02e3aa0df34b2e,0xe030011e01001e4b,0x391e31e01e35b3e,0x47b7b41e01e8b1e,0xb40cb1e09442e91e,0x99444b2e91e047b7,0xb949941e09002ce0,0x1e35e58e0344344a,0xe4b1e31e4b1e35e5,0x6e3aa0df34b31e91,0x761df30e40e91ebb,0x1e94e392e3861df3,0xb47b7b45e8b392e3,0x7b43e3c2e94491e8,0x7b42e94491ebb47b,0x7b1e497b91ebb47b,0x4499ab990e4947b4,0x331e5252409403e9,0x4b4b94b4ba4ba4b5,0x6b746b1331334b33,0x300e3030227b1e92,0x7b1e96b6b3343eb0,0x61e393eb0300e30,0x4b0b331e52523903,0xb334b3b94b4ba4ba,0xe926b776b1331334,0xeb0300e3030223b1,0xe303b1e9bbbb3343,0x301b1e393eb0300,0xb7bac44eb06fe239,0xbeb47b7b4a7b7ba7,0x40e7b99eb7bacbbb,0x47b4bb4eb1e41494,0xe21e7b10e2124494,0x7b997b0e27b47b40,0x4bec6bbb6b3b23b2,0xfbbbbccb0fbba4ba,0x133140400e434313,0x5b464421926b336b,0x82b4406b06b0e5b4,0x2b0822e2b882be1f,0x2b0e82b82b82b081,0x9b82b82bf81df0e8,0xb884b8a0e89b2b2b,0x822b081e6b1e81ee,0xb2b82b9b2b9b32b0,0x182b6b2b6b2b2b82,0xb02b008868183838,0xb1e82898982862b2,0x3b23b20e86b881e6,0xa774b1b2b1b2b6b7,0x43736bacbacb0ea7,0xe9720e133140401e,0x7033603066b62270,0xb66b75b75b170e10,0xb5b2e6b110706066,0xb6b26b0b6b26b6b5,0xb4d5b6b6b5b7e6b0,0x4b6ba6b4b6b4d5b5,0xf6b5b1e6b1eeba6b,0x6b25b06b6b5b6be1,0x5b6b5b4d5b4d35b0,0x6b36b16b3e5b6b5b,0x5b006b6b66b16b3,0x5b06b06b25b65b5b,0xb5b5b6b6b5b1e6b1,0xb7271e01e6b5b1e6,0x1e7b1e01e70b7270,0x1e01e7a2e74b71e0,0xe012e0103fe01e7b,0x71e0702737672714,0x5eb5454b5a51e01e,0x513310bab250bab2,0x444b4b5b5ab5ab57,0x1aa4b4baa4b4ba4b,0xaa4baa4ba774b133,0xeb11e313303240eb,0x1e311445b445b474,0x620f07076bd1df11,0x13133e100bdab25b,0x552527ab75b31131,0x34b0ea4ba0e4b533,0x33eb440e3ab1e3a3,0xf26b776b10e31ab4,0x1df0e315b5e19920,0x12e01e6c0e1733cd,0x76c6c412df6c76e0,0x30f1e0bc2e6c3e0,0xf7a6c4b6ca6c4b6c,0xe030f0730f8d8d30,0xc36c1704fe01ebc1,0xc0011e0206c01736,0xd1df026c96c96c26,0xe8b1e0bc7bc71e0f,0x8b0b8b18b8b5b5b2,0x7b7b8b0b8b08b08b,0x3d5b3e8b5bbc3e8b,0x8b4b8b3d3d5b5b3d,0x3d7b7b3da8b4b8ba,0xb08b5b8b8b5b1ebc,0x5b7b5bab25b07b25,0x37b18b2e5bbc5bbc,0xb08b08b68b15b35b,0x5b18b008b8b25b68,0xb7b5b7bbc7bbc28b,0x506e55b8b8b5b5b7,0x54d444dde50b5053,0x6b87781e51b2e51b,0x515050b5056bebeb,0x51544d46b47481e,0xe525651505651505,0xe65e578785e52590,0x444d3e5250524e51,0x2e5cb2e57c51e64d,0x2e51e66b7c7c6bfd,0x3e644d46b4500e50,0x8b0e522e54e65665,0x81b81b81b81b825,0x1b81b80b1b080b1b,0x81b81b1b881b81b8,0xba0e1b4d5b5b4d1b,0x1b1b81e9c1b1b4b1,0xb21b01b5b8b8b5b8,0x1b85b4d5b4d21b01,0x31b31b11b1e5b81b,0x21b6801b01b6811b,0xb5b81b1b8280801b,0x15e0b1b81b85b8b8,0xb2e10b2e1310100e,0x83e1a1a0e11e45e0,0x43e10120e11e3b1e,0xe190e160e103e15e,0xb3b13b11e3b5e120,0xb53b3b0e13b18b13,0xa3baa11aa14a0b50,0xe1451e41414411e,0xb3e123b13b3e1717,0x151133b150e12e73,0x1aa14a0b50b5113b,0x4151321a55a3ba51,0x121917170e14550e,0x51175575150e13b5,0x3507251b5451b51b,0x51b5858557575507,0xb0e79b7c447c9b1b,0x6b87784554771b71,0x54250524076becec,0x51449b46b474845,0x9727680704141405,0x7878545454542797,0xb51d551be0ab5ab5,0xabab5abab53e05a,0x4b1da1d4b9b07c1e,0xab1e078c558c7a9b,0x12b35351702fe01e,0xb99b9ab29b0012e0,0x5ab51e057571e02a,0x1bf09b252b52b5ab,0x5abab2e519bab250,0xbab50eab5091dfab,0xb9b7c2b2b7c9bab5,0xb8c7d302dfaad4b9,0xc558c8ca9bcb50f4,0xb5b50f8c50f8c7c8,0xb250522b09b5baba,0xb5b2b9b2b9b2b559,0xb12b353519b2b5b2,0xb6131df09b061f69,0xab5b19b00bafab25,0x7b55b561f50e1df2,0x1caa1c5babab5b5,0xb9b1e01abdd0e11e,0xbd12dfabab9a1dfa,0x5991dfabab26fab9,0xbabab50bdd0babab,0xca1ca1cd0f00bdd0,0x9e0a1ca1ca1ca0e1,0xdab5b9b1e017b7b1,0xb9bab5bab999b99d,0x25b0b2950b90baba,0x115e05151ab1caf1,0xe15e01c1c1ea1c1c,0x1105f9bb12dfdd2,0x9b2bfddba1df9b5e,0xd0f1e0f91dfddb2f,0x1c1aa1c1caa1c1c0,0xe0a1ca1c1e011caa,0xbd2fdd115e010015,0x9ddbaf9b5e0118b9,0x1caf10101abab99b,0xb442b82b82b1e0ab,0xbeb840832b0822b2,0xb82b82b82b82b482,0xb4884b8a0e89b449,0x824081e6b1e84ebe,0x46b46b48481e4140,0x6414086814080814,0x46b4848428989828,0xb6b3b3b23b21e86b,0x4ba4b0b2b0b2b3b3,0x26b5ccb5ccb3bbca,0x244133140401e427,0x6b336336b66b6299,0x6062e3b43b44d9c,0xb0822e2b82b82b44,0x2b882b82b82b0822,0x9b2b2b9b82b82b88,0xc8c9c8c884b8a0e8,0x2b085b6b6b5b1e89,0xb82b9b2b9b22b082,0x38182b5b2b5b2b82,0x2862b02b08681838,0xb6b6b5b1e8280808,0xb23b03b26e3b1e85,0xf5b5b42f9b9e3b03,0xd9ca2e1b4b1b9b71,0xb1e3b81b1b89ccc3,0xb9b5b9b280821b01,0x1b11b1e3b81b1b85,0x3b03b23b11b31b3,0x823b03b03b23b23b,0x2e43b5d9e3b81b1b,0xe45e3b1e40414042,0xeb9ceb1e4a2e44b2,0xe4241424041e3bec,0x640404641434341a,0x51e3b5e42430e424,0x503b253b5453b53b,0x53b55ab53b5503b3,0x7c447c9b3b53b53b,0xa9b4b7ca2d4b9b9b,0x1e3bec7c9cec4554,0x49b455425052409b,0x53510e43b443b49b,0xb6ec09b02d69b143,0x4545454241493b23,0xb7c7c4e53531e3b5,0x37c557c3b8ba4ba4,0x6b13314559b44232,0x53b50b5421926b77,0x31e66e549c55ec1e,0xe31e61e4b2e56e35,0x31e7b5e31e61e4b5,0x7b4e31e6e0f36336,0xe31e65e53dc300e3,0xe61e4b2e53303352,0x7b5e31e61e4b5e31,0xe31e692f3633631e,0x30b20b237b5e37b1,0x1b191df1b1e51315,0x1ba334b1b4b4b1b5,0x1b31b40301b18f5b,0x1b1e321b7b2331d3,0x31180e30e03637b3,0x1315533552521b7b,0xb4b857b291df80e5,0x2b8a334b4b334b84,0x304cf338af2b28f,0xe3287b2336c38384,0xe03637b37b0e382,0x2bbc187b3111b0e3,0x1aa14a1b51b5bc71,0xe140304414413ea,0x5b1e1991e15b1917,0xb60706bb75e1715b,0xbcbc018bbc0e106b,0xa1401b51b5bcbbbb,0xe15e010015ea1a,0x91e1ab5b1e1991e1,0x2e07e1010dbb1e19,0xea1106bb3e057fbb,0x18b1de1df0e11e01,0xbcbbbbbc5af2e03e,0xe03e1a1a0e1041e0,0x5e03e10100e11ea1,0x119bf0e190e102e1,0xb51b5063f1e05e10,0xb553351e61b51b51,0xb9c4b1b757751b51,0x4b7b4b73371e69c4,0x1e7b73371e61e77b,0x3370e605e67661e7,0x1b81b82e37037337,0xb8ec1b83e61b81b8,0xb1b1b81b1b6b81b6,0xb1b801b6b8a91df6,0xdf30f7a0dfdc6b1,0xa0df680f1e630f7a,0xf1e65e6b30f5d5d7,0xe6b3cf5d5d7af638,0xe1df6b6b9e6bb665,0x850e636b6b32e6b5,0x5335825825858585,0xb85391df0e850e85,0xe830f4b30f4b8856,0xb4b1e84b334b84b1,0xd1df848f1e87b4b6,0xb6b7b1e8461df333,0x20e8280e36c887b6,0x8837b37b33080338,0x1e0eb6beb6b0e86b,0xb40b5b25b0b5b25b,0x5b1e01e5b1e046be,0x4a5b4b5ba5b4b5b0,0x14e01e5b1e04ebeb,0xb44145e012e01ce0,0xe05b45b41e025b95,0xe322e31e65e505b1,0xe34b31e61e4b2e52,0x2e31e62e4b2e34b2,0x631e7b5b2e38c1df,0x2337b4e31e6363e3,0x1b81b81b8337b0e3,0x1b281b81b81e61b8,0x5b1b81b83b1b283b,0xccccc9c1e61e5bcc,0xbac5b4b0e5b4b5b9,0xe61e5b665b1e61e5,0xf5b1e65b3e61e5b0,0xb22e5b30e5b35b32,0xa4b2e53321e522e5,0xac34b33a3f34ba4b,0xb370e35b40401e4b,0xd3e300613311e5,0x71e3664e34001330,0xe51e5b35b320e30d,0x35e4b2e52e322e39,0xac34b2e3a3f34b2e,0x5b3e35b31e5b1e4b,0x5b0d2e362e31e5b3,0x1ea335b0e325e31e,0x1e03e1210b0e11e0,0x1a1a0e1041e01e5b,0xe10100e11ea1e03e,0xe100e103e15e0103,0x705b1e05e120e190,0x7723f74b31e52525,0x94bb46b79ca4ba4b,0xe313114f31e71713,0x77e11e41ea71e374,0xa111e4a45b995b1e,0xa99a1e75e1fd0df1,0x2f5b6e15e44e1411,0xe11e41ea79977e1e,0x97f18b1222df1ab0,0xe4a48b998b1e73e1,0x1b0f1a1f2f1a0e11,0x10140e1a99a1e73e,0xf1170e103e15e43e,0xe41ea79977e1c21d,0xb1e72e1a7f182e11,0x90df1a111e48b998,0xe1411a99a1e75e19,0x77e16b1165e15e44,0x7b112123b13b1799,0x11aa11b9987b917b,0x4411441a99aa91aa,0x1190e12130e13e41,0x99192e171716b913,0x48b8baa8b1176967,0x78b18b8b0d8b18b4,0xb1aa1a443c5e98b7,0x14411e93c2e9a776,0x171494949494746b,0x9963e96b93919217,0xb0e11e01ea0e196,0xe05b995b1e03e121,0x99a1e03e1a1a0e11,0x3e15e03e10100e1a,0x3e130e160e100e10,0xb0e144aa1e00e19,0xa7b7b770e17b2e12,0x404112311ea1aa14,0x7b181718b7b0e140,0x995b700717b7b131,0x1210b0e11e01ea5b,0x41e05b995b1e03e,0xa99a1e03e1a1a0e1,0xe15e0103e10100e1,0xe130e190e100e103,0x7b1123b11e00e193,0x11aa14a8b998b17b,0x4411231a99aa91aa,0xe17170e14040441,0x2e17171ab9130e19,0xb8baa8b110907919,0xb778b15b5b15b445,0xaa1a5b443c5b5e98,0x45b14415e9a77bb1,0x7171409409494947,0x80e16e95b9391921,0x1210b0e11e01b81b,0xe11e01b9981e03e,0x1a99a1e01a3e1a1a,0x3e15e0103e10100e,0x2e130e190e100e10,0xe15e0b1e00e19110,0x2e10b2e1310b10b0,0xa1a0e11e41e0b1e6,0xe13b993b1e61a3e1,0x11e41e6143e10140,0x130e190e120e103e,0x1e0b1e60e191162e,0x10b1e1310b0e11e0,0xe1041e01e0b1e00e,0x3b993b1e03e1a1a0,0xe15e0103e10100e1,0xe130e190e100e103,0xe11e41ea1e00e193,0x1e73e121210b10b0,0x7d1a0e11e48b998b,0x1a99a1e73e1cb1a1,0x103e15e43e10120e,0x94e131e1001e160e,0xe11e41ea79971e1,0xa1eab1e76e1ab12b,0x2ea1112f1a5c1a14,0x122b0e11e4141441,0x3b112f1df8b11717,0x5b995b1e7118b2e1,0xe12120b10b144aa,0x1a14a7b7b770e12b,0x413212ea114b1a5c,0x181712b2b0e11e41,0x17b12b1311d2f7b1,0xdf18b15b995b1e71,0xb8b998b18b18b322,0xf1a3c1a14a8b2b92,0x41a99aa99aa11b0,0x94e17100e15e4141,0xe1992e19911391ab,0xb13b0e1799779971,0xb997b17b7b112123,0xaac1a14a8b2b92b7,0xa99aa99a1aa114b1,0x170e15e414411321,0x715b9130e1991e17,0x97799791ab93e171,0x1df0e11e41ea1179,0x187f18b1422df12f,0x1e4a48b998b1e73e,0xe1b0f1a1f2f1a0e1,0x140e1a99a1e71a3,0xe103e15e40e141e1,0x9971e193e1ab1170,0x98b1e77e11e41ea7,0x1d1f1a111e4a48b9,0x42e1211a99a1e75e,0x1e2f98f6e15e40e1,0x8b8baa8b7997ab3e,0x8b8b022df8b18b44,0x443c3c5e98b778b1,0x77bb1b0fa3ca1a3c,0x4bb14411e9cb2e9a,0x7144944944944947,0xe95b93ab91992171,0xb2e31e01e0b0e16,0xe01e0b1e00b2e313,0x93b1e0a2e34b2e31,0x391e3ce01ae03b9,0xe0b1e03390e3135e,0x1e60b2e3130b2e35,0x4b2e34b31e4b1e0b,0xdf33b993b1e6a2e3,0x1e64300e302e32c1,0x396e3662e33b993b,0xe310e313303220e,0x22e31e01e51e6339,0xb31e01e51e00b2e3,0x94b1e0a2e34b2e34,0x391e3ee01ae04b9,0x1e03390e3130012e,0xb2e322e31e01e5,0x2e34b2e31e01e51e,0xe01ae04b994b1e0a,0x390e3135e0391e3e,0x59597b3b23b21e03,0xfc7b7bcb7b0e3c1b,0x97b40403c994b7b9,0x97b7b6b7b0e97b0e,0x7b0227b39377b1e,0x3eb97b227b00922,0x9976967b93930090,0xb2e322e31e01e5,0x2e34b2e31e01e51e,0x3ce01ae01e4b1e0a,0x1e03390e3235e01e,0x74ec446bec6bec6b,0xb1e70b7270b72747,0xc9c448d9c7b6b6b7,0xb3e74b7a0e747749,0x724071e47bbbbb7,0x7144bb47b474724,0x1477477474740714,0xe737070727670704,0x2e54545885f1f851,0x5858858851405640,0x8444b4a1e4552e48,0x40b41445541e6b1e,0x5435143516e40b40,0x500446454545545,0x86b8820e49424355,0xba45331e5252530e,0x304e414b332e4b44,0x24923e341e313140,0x7b7b0300e3030636,0xe41e6b3400e30306,0x7b3e6b0b4240b426,0xb444b4a8e47b6b6b,0x6b7b6bf1f6b7b1e6,0x143418e400e412e4,0x434404004468e434,0xb7b1e6b7b0414640,0xb41442b2b43e01e2,0x2e2b2e00b2b22b0,0xb1b2b4ebeb402b1e,0x6bebeb6b1e01b2e2,0x43e010e016e018e0,0x90e2b22b5e06b4eb,0x2e31e01e0b1e022b,0x1e0b1e00b2e3130b,0xa2e34b2e34b31e0,0x1e3ee01ae01e3b1e,0xe03390e3230012e0,0x3130b2e33e01e0b1,0xe31e01e0b1e00b2e,0xe01e3b1e0a2e34b2,0xe3235e01e3ce01a,0x22e31e01e51e0339,0xe31e01e51e00b2e3,0x1e07d3a2e3cb34b2,0xce0316e034e01e4b,0xe03390e3235e01e3,0xb2e322e31e01e51,0xe34b2e31e01e51e0,0xce01ae01e4b1e0a2,0xe03390e3235e01e3,0x2e3231e652e35e51,0x1e61e34b31e4b2e5,0x1e61e32e4b2e34b3,0x31e7b2b2e31d1df3,0xb0e3231e6369e363,0xa4b2e53320501337,0xbfd34b33fb34ba4b,0xb32b40400e32b1e4,0xc3e30064e31311e2,0x6635b7b7b5b33006,0x7b37b320e36c71e3,0x2e3231e51e35e51e,0xb31e4b1e31e2b2e5,0x1e4bfd34b2e3fb34,0x2b32b31e2b2e32b3,0x31e7b6c2e369e31e,0xb1e69e2b337b0e32,0xe2b8c4e2b20e2b22,0x2e2b4b2b1e61e8c1,0xe61e2b6b2c2c6bfd,0xf2b1e61e2b2e62b1,0x2c2c6b30e2b32b22,0xe2b22b1e62b666b,0xb81b81b81b822b8b,0xb280b1b181b81b81,0x81b1b881b81b80b1,0xb2e3d1b8b881b1b8,0x1b4b1ba0e1b3d7b7,0x7b8b8b7b81b1b81b,0xb01b62f7b7b6b1df,0x7b81b1b841b01b41,0xb11b31b11b7b8b8b,0x1b681e7b81b1b831,0x281861b21b3801b0,0x30322e35e51b81b8,0x4b31e4b1e51e600e,0x1e4b1e6a2e34b2e3,0xe7b1e64300e302e3,0x313303228e362e31,0x5e0b1e633030320e,0xb0b2e3130b2e30b5,0x32b442b0b55e0b50,0x1b4b4b1ba2e34b2e,0x2b4300e302e31e3b,0x369e342b42b42b4,0x1e3b3390e320e303,0x4256822e53e08585,0x845541e085851e01,0x1e6b1e0884b8a0e,0x543e010e016e018e,0x1e0289898285e054,0xb2e322e31e01e5,0x2e34b2e31e01e51e,0x3ce01ae01e4b1e0a,0x1e03390e3235e01e,0xb2e322e31e01e5,0x2e34b2e31e01e51e,0x3ce01ae01e4b1e0a,0x1e03390e3235e01e,0x1df81e5335525235,0x4b84b4b834b57b49,0x67f2b833c1df4b33,0x84e38836cf330c2b,0x287b23303837b1e3,0x87b37b31b0e380e3,0x4ba4b550b3351050,0xc90f34b33b1f34ba,0x2e31313740400e30,0x7b5b33001d3e3006,0x7b37b33b37365b7b,0xb50b53b3b40407b,0x3bbc6bcbfccb9c6d,0x3b3b40405c4b5c4b,0x9c7b7b20200e3b0c,0xb629923b3b37373b,0xb1d9c6b646446b66,0x512520c3b76763b3,0x4ba4b0b30b33830e,0xeb46b4b334b3b4ba,0xe31319c330c3b9c4,0x3e363629923e33b1,0x3b73e363b3b1d36b,0x56822e5858585853,0x8856b85885885182,0x7c557c30f7c30f7c,0x6b6b7b3e84b8a0e8,0x8151df559b1df7b,0xb6b6b7b1e8480848,0x57b5858351835187,0x868283505086857b,0x451e14481b1e8281,0xeb81b660b40b50b8,0x8011a44eb81b1b84,0x51414166110e4040,0xb2450b40b00851,0x3b1e61b81b860060,0xb8551e1545a46b4,0xba4b54c4c50b50b5,0x145c5a55b1f5eba4,0x8553130e1404015,0x3003000b335330b0,0x53b67565b20f4c5b,0xb300e302e36e5eb,0x2e34b31e4b1e51e6,0x2e31e4b1e6a2e34b,0xe31e7b1e64300e30,0x20e313303228e362,0x3b2ae3b1e6330303,0x3b13b1b23b0b3b0b,0x6d3d6d3d6d7e3b1b,0x8a2e1b4b1b3d7b7b,0x7bab1df1e3b81b1b,0x1b41b01b251df7b,0x11b1e3b81b1b841b,0xe3b81b1b8381831b,0x3b23b23b03b03b22,0xe3b2c5e3b33b03b0,0x2c3b13b03b0b3b07,0x7beb1e5bcc5b7e3b,0xb4b5ba5b4b5beb7b,0x5b1e3becebbceba5,0xb0b3b03b33b03b1e,0x15b35b15b1e3b1e5,0xb1e3b7beb7beb35b,0x3b23b65b05b05b65,0xb3b2b1e3b33b43b9,0x42b3b42b1e42b3b2,0x144240b3b0b3b22b,0x3b2b3b3b2b3bab2b,0x6d446d8c3b3b2b3b,0xca4c4b8c47b7b48c,0x3bec8c9c8ca3d4b4,0xc2403b2403b1e41e,0x37b1443b43b49c4e,0xdf3b47b47b432b14,0x9c04c6ec3b3b41f1,0x33b03b03b23b64c0,0xe12b12b44aa1e3b,0xb20b28b27b7bbc8b,0xea7bacb2c3d0b8b0,0x7b4eb7b2ca4ba4b0,0x130e12b2b32320e4,0x7b95b5b7b7b77bc3,0x97b3935b5b7b5b99,0xb44aa11787835b39,0xb8b7bbc8b0e17b18,0x27be3f7b8b522df7,0xe3d0b28b20b8b0b,0x4ba8ba7ba7ba1c7b,0x2348b47b4040a4ba,0x31317b17b17b7b23,0x997bab5b7b7b00bc,0xab8b7bab5b7b997b,0xb77b35b32b92b393,0xbeb1ea8b11787878,0xe18b7b18b1eb1e48,0x91dfbc776a1df8b2,0xb55f8b622df8b8b5,0xaad0f1a6d446deb8,0xaa1c7baa1ceb1d0f,0xb1441a8baeba77eb,0xeb474eb4407b440e,0xb171718b8b7b47b4,0x7ce1dfbe1df7b17,0xf1dffe1dfe4f7b07,0x8b7bcab7b98b97b0,0x243b24241e2423b7,0xc3b3beb7b443d3b2,0x47b4223e43d7ba4a,0x3b9c2241417b4224,0x22e41f1df43b3bbb,0x1e525214d2f7b41e,0xb332e4ba4ba4b533,0x13140301e41746b4,0x303029923e35b1e3,0x67b7b4d36b0300e,0x41e01e6b3400e303,0xb26b0b6b26b47b7b,0xe07b6b6b7b1e00b6,0x6ba6b4b6b47b7b41,0x7b6b6b7b1e0a6b4b,0x43e010e018e018e0,0x1466b27b5e07b47b,0x1b2b881b4481e024,0xcb0ea44eb4eb1b2b,0x406b044661e1acba,0xe64140e141410e40,0x406b0499446b7b41,0x110600e62440900e,0x6b46b6b46b442e6b,0x776b0b6b26b0b6b2,0x4d444d5b6b6b5b6b,0xb6ba6b4b6b4ebeb4,0x6b6b5b6b776ba6b4,0x6b14072406b1e45b,0x1406b1445b45b474,0xb5b4eb6b4747406b,0x6b25b64140766b6,0x35e576b75b35b06b,0x4b1e51e60b2e322e,0xa2e34b2e34b34b44,0x300e302e31e4b1e6,0xe362e347b47b1e64,0x30320e313303228,0xbeb5b5b2eeb1e633,0xeb0beb2ebeb7b7be,0xc5b0d4d4d2c0beb2,0xbebeb5b5beb5b2c2,0x4bebaeb4bebeb7b7,0xbebeb4d4debebaeb,0xb5b7b5beb5bebeb5,0xd5b4d15b0eb45b0e,0x7b1eb07b1eb2e5b4,0xb7b7b5b7b4d7beb0,0x25b2eb04d05b25b5,0xb0d4d5b35b04d0eb,0x25133145454b5a55,0x7b59c5750b4250b4,0x2e44b413311e45b5,0x3311a4ba4ba774ba,0x3115e41e1240411,0x6433133131310311,0x5b33030424640404,0xe322e31e01e577b7,0xb2e31e01e51e00b2,0x1ae01e4b1e0a2e34,0x390e3235e01e3ce0,0xe322e31e01e51e03,0xb2e31e01e51e00b2,0x1ae01e3b1e0a2e34,0x390e3235e01e3ce0,0xe505055252551e03,0xbfd53c55fb5fb2c0,0x2b0e52b8c8ca4ba4,0x53131552b2b40405,0x5363bbbb5353660e,0x5529526bbbb5566,0xb4e53352c2c04c2c,0xb23f34b33490df34,0x4040370e30ca4ba4,0xb00e30600e313133,0xe3937b37360e30b,0x20b22c5d7b7b0140,0x5b91df2c4c4c2c0b,0x2f2c80f020f0502c,0xf70f3c2c5c2c5ca,0x3e2c5d2ca4ba4b7,0x12c2d5d5d2c5d404,0x6bbbb2cbb662c313,0x9eb3933b3beb2992,0x4c050520f2c33b39,0x54c520f7b1b4484c,0xaa3c4a446bf4eb4c,0x40440e1414a4ba4b,0xb467463130e10e40,0x34306b0499446b7,0x11030320f7b34309,0x1e600e30322e35e5,0xb2e34b34b444b1e5,0x2e31e4b1e6a2e34,0x347b47b1e64300e3,0xe313303228e362e,0x2e35e51e63390e32,0x4b1e51e60b300e30,0xa2e34b2e34b34b44,0x300e302e31e4b1e6,0xe361e347b47b1e64,0x3390e320e3130366,0xb71e0ab8b3c8b1e6,0x8b8bbbbb8b5b77b7,0x1e08b998b1e0ab5b,0xabb1c5b77b7b706d,0xbb99bb1e0a5b1cbb,0xb5b17bb7b1702fe0,0x8b7e0905b9971e0a,0xb78bbc71e0bc8b3c,0xbcbb8b8bbbbb8b8,0x23f1e08b998bbc2e,0xbbabb1cbb78d3c70,0xe0bb99bb1e0abb1c,0xabbb17bbbb1702f,0xc0095e090bb9971e,0x1e01e41e0bc2cbc2,0x7b7b5b0b4240b424,0xb41e047b1e41e05b,0xae05b7b7b5ba2e44,0x1e4341434147e01,0x71e5b1e2c6e07b9e,0x5b25bbb77bb77b7b,0xbcc2e5b0b5b25b0b,0xbbb77bb77b7b71e5,0xe5ba5b4b5ba5b4b5,0x5b5b775b75b5b71,0x2e71e5b45b05b35b,0xb5b75b735b1735b1,0xe5b75b1765b0765,0x1eab071795b05b7,0xbb2bb1e077b7b71e,0xbbbbb5b0bbb2bb0b,0xcc7b7bcc706d1e05,0xb4bbbabb4bbb1e07,0x706fe05bbbbb5bab,0x5b77b735b1737b1,0x1e35e50e01ae014e,0x4b1e500e303231e6,0xe34b31e61e34b31e,0xe3031e61e31e3ba2,0x32ae36331e3b4300,0xe3031e6310e3032,0xe3231e61e35e5039,0x34b34b444b1e50b2,0x1e4ba2e34b31e61e,0x7b4300e3031e61e3,0x10e30369e36347b4,0xb51b50390e3031e6,0x595951e053351e01,0x334b1e00b9250b92,0x2e94b97b2e91e04b,0x331933933908fe0a,0x1e04b58b5ee03319,0xb42595951e05335,0x91e043341e00b425,0x1fe0a2e44b47b2e,0x1433143343343e01,0x1e41e01e8bce033,0xb4240b4241e91e,0x4fc2e91e01e4041e,0x43e0101fe0a2e44b,0x53b5ce034143414e,0x3b53b5533545453b,0xe40b4150b4259595,0x41e9bb4bbb4b4332,0x42407e4334a2e44b,0x3143343343434241,0x46404641e933143,0x18b448b8baa8b0e3,0x922e98b778b18b8b,0x1aa1a443c0b9290b,0xa2e94b9a2e9a776b,0x94494494746b1441,0x1191171714409340,0x90962e9391139119,0xe3b1e01e3b0e1096,0x290b922e93b91e01,0xc1cfc1c03c1e00b9,0xa2e94b93b2e91e0f,0x1939193b2e908fe0,0xe51e03b53b5ce039,0x4250b42595951e01,0xb2e91e045541e00b,0xe0101fe0a2e44b43,0x351435145545543,0xb0e3b13b442e3bce,0x9390b922e91e3b18,0xa776b1aa1a443c0b,0x1441a2e94b93b2e9,0x944094494494746b,0x9119119117171440,0x109290922e939113,0x553b53b53b53b50e,0x90595951e65753b,0x5571e3c90b9050b9,0x557a2e94b2e91e67,0xe649094902e91e67,0x6051905195959671,0x2b3b2b0e6061606e,0x2b12b3b12b442b3b,0x922b92b92b3b2b3b,0x3c443c3c0b932b0b,0x93b2e9a77bb1aa1a,0x9474bb1441a2e94b,0x1714409340944944,0x9391139119119117,0x81b80e109690962e,0x9891e0181b11e01b,0xe00b9290b9291b2e,0x9a2e96b91e01aa11,0x102fe01001a2e94b,0x39116b9119911010,0x8baa8b0e1de03911,0x98b91e017b7b11e0,0xe00b9290b9298b2e,0xe91c91e01aa103c1,0xfe01001a2e94b9a2,0x1ab9119911010102,0xe8b0e1de03911391,0x8b91e077b7b71e01,0xc1e00b9290b922e9,0xfc2e91e077b7b703,0xf2e908fe0a2e94b9,0xa8bee03919391968,0x91e018b8b11e08ba,0xe00b9290b9298b2e,0x94b9a2e91e01aa11,0x10100fe01001a2e,0xe039113911911911,0x1e3b1e01e3b0e1b,0xb9290b922e93b91e,0xfc7b7b1c03c1e00,0xe0a2e94b93b2e91e,0x391939193b2e908f,0x81b81b81b81b8ce0,0x9290b922e91e6787,0x1e61e74d5b5b4d0b,0x91e61e7a2e94b2e9,0xe9671e649094902e,0x1606e60919091972,0x3b13b442e3b0e606,0x22e93b91e3b18b0e,0x3c443c3c0b9390b9,0x93b2e9a77bb1aa1a,0x9474bb1441a2e94b,0x1712409240944944,0x9391139119119117,0xb0e109690962e93b,0x902e91e63b8b9e3,0xd5b5b4d90b9090b9,0x2e94b2e91e61e3c4,0x2e91e65b4d5b4da,0x93912e91e6290929,0xe50e600e606e6391,0x2b0b2e3235e51e35,0xb33b2e91e4b1e31e,0xe3035e2b1e3a2e34,0xe303631e98e34300,0x235e51e35e539300,0x1e31e4b0300e3033,0xe3a2e34b31e91e4b,0xe3031e96bbbbb6b1,0x323231e9ae34300,0x91e69e3b393300e3,0xb9090b90902e93b,0xe91e63c7b7b2e3c9,0x7b7beb1dfa2e94b2,0x49094902e91e620f,0x6e639193912e91e6,0xb81b81b80e606360,0x2e91e61b81b81b81,0xd5b5b4d0b9290b92,0x96bb1e63c7b7b3c4,0xb5b4da2e94b96b2e,0x49094902e91e65b7,0x6e639193912e91e6,0xe51e35e50e606360,0xb1e31e4b0b2e3235,0x3a2e34b34b2e91e4,0x3031e96bbbbb6b1e,0x303631e98e34300e,0x35e51e35e539300e,0xa2e41e4b1e31e41e,0x324423e41e34b2e3,0x2e3133414e300e30,0xe5130330302e31e4,0xe31e4b1e35e51e35,0x991e75e3a2e91e71,0x92e3133918e34994,0xb11e30364e3631e,0xb1e010b0b11e01e,0x1e01aa10d0f1e01e,0x1015e010013b993b,0x3c08fe21e03b1910,0xfc2e93b2e91ebb7e,0x99093e21ebb1eeb,0xe29910e9191ebb9,0x190990902e91b2e9,0x1e6169f0e0b15e0b,0x1e61aa1a44eb1e0b,0x43b1e614413b993b,0xe21e63b191616149,0x91ebb5e43c4ee247,0x44906e4a2e43b2e,0x144143e21e40e244,0x144000b472e41e94,0xb94e299e23b7e204,0x96b0ebb3c6b5e3c0,0x2d2dfb1df1e93b2e,0x6b0ebb9d1df6b20f,0x5e1df6b1e9499499,0xe29910e9196b0ebb,0x6996960e960e9694,0x94e8b522df7e8b19,0xb7e3c9920e92998b,0xcab1e9a2e91c91eb,0x90949091ebb2c5d2,0xb910e9191ebb1e94,0x22e900e909bb2e9a,0x1b81b819920e900,0x1b9981e0181b11e,0x1a996b1e01aa11e,0xe06b19101015e010,0x8bd2f11e01caa8b1,0xbd1e08b998b1e01,0x1001a991c1e01aa1,0xb1e0ab19101015e0,0x98b94e8b622df7e8,0x2e91ebb7e3c98b3e,0x20fcd20fcda2e91c,0xbb49094902e91ebb,0x2e9ab910e912e91e,0xbaa8b0e900e909bb,0x78b17b7b18b448b8,0xc3c8b2e98b2e98b7,0x9a77bb1aa1a3c443,0xbb1441a2e91c9a2e,0x4094409249249474,0x9ab0e91191171714,0xe8b0e100e909bb3e,0x6bbbbb6b5e3c5e9d,0xb6b1eebfc2e9a2e9,0x99092992996bbbb,0x910e9196bbbbb6b9,0x909969963e96b0e,0x1e8b5e41e8b19099,0x6b5e43c41e91e484,0x4fc2e9a2e46bbbbb,0xe414414e4044909e,0x41e946446424420,0x5e51e35e51404406,0xe91e4b1e31e4b1e3,0x35b2e91e5b5e34b2,0x303e325e3033030,0x5e5392e31e933033,0x1e31e4b1e35e51e3,0xb5e34b34b2e91e4b,0x29e37b2e96bbbbb6,0x94e3631e92e305e3,0xa441fd1fd5c15c13,0xf722df770e19b11a,0xdf8cf0e14ba141f3,0x402df3d117171071,0xef1df144ac1f6d11,0x1df9b12ea1404011,0xfbf1df91f70071df,0xdfd5ccd5cfd91f47,0xf9b37f722df5cfdc,0xecd91f00f91f9b91,0x30fcde5fcdfb50f0,0xcd0e3ccdacc3f30f,0x15c5ccd1c1f1acac,0x50fcdc1fc1fcd15c,0xd4040cdcd1a0dfcd,0x1bf1df1a1ca1cada,0xf19b9b00c00c37f,0x1df13d17c822df1f,0xa1df9bbf1df9b1df,0xc117170e14ba1411,0xfe71df1acac113c3,0x4040440e144ad71d,0x791f191f0e14ea1,0x1ef1df111ea5e107,0xc1a0df7c1e01e40e,0x1871df42e1a116d7,0xdf4a40e1a5e102e,0xe10111ea1e02e459,0xe19e01e41e025f6,0xc5c111c1c1ea1c1c,0xf0f9b5e01177f9b5,0xae05c5cf0f9b5c5c,0x1eacb1c5e010015c,0x11fd9b5c5c11cb1c,0xc3c9b5c5cac9b5e0,0x1c1e011caa1c15c5,0xf0f1f0f10101a1ca,0x13d3d11caa1c5e0,0xfd3c3d2e3c3d3c1e,0x13c2e05c0e3c5c3c,0x11caa1c102fe0100,0xcaa1c1caa1c1c1e0,0x10101aacb1caacb1,0x3c1178f3c113c3c1,0xe00e1de0ac3c11ac,0x13d402df11caa1c1,0x2f2e03d3c3c3d1e0,0x11caa1c15e01001f,0x3c10101a1ca1c1e0,0x15c0e11e41e078f1,0xea3e1fd1fd1922df,0x40e13d3c3c3d1e71,0xe19e4a40e141e141,0xc1e170e170e1cba2,0x2e1acac1e1502df3,0x71ea1e71e13c4e1a,0x10b0b11e01e0b1e,0x108e0df1e01e0b1e,0x10013b993b1e01aa,0x51e03b19101015e0,0xb1155110e542e575,0xe53b550e120e0b20,0x781e0b1551a44eb0,0x481e0b15511e3b87,0x5110b50b43b43b47,0xb1e3b7e0b5151511,0xbebf9badf0f9b5c9,0xc9b1ca9ba1cad9b9,0x9b13b19b9badada1,0xb3b3b9b19b11bf9b,0x1b9b1d1b2c9b29b9,0xb9b9b612dfab9b3b,0xd9b409b049b403b3,0xbfc02df9b11e9b5,0xab9b0c009b119b9b,0xc1a19b9bab9bdd9b,0x12ea1aa4a112f1a5,0x1719cf40f0e12515,0x3b3b11b12dfdd117,0xb1140401160f1454,0xdd9b1dd40f770e19,0xedabdd40fab70071,0xd5ce9fcded5ccd5c,0x2da1ca1cadad50fc,0xd1d1b4c4c2abab2d,0xabd12dfabcd3b1b1,0xb0b40f1ab13b3bab,0xc2d2d4c0eab10b10,0xb9b5b9b7b7b40404,0xf15bab140f1ab15,0xed9b9b00c00cab14,0xd5cfbfcded5ccd5c,0x2da1ca1cadad51fc,0x1d1b4c4c8babab2d,0xdcd2bfddcd3b1b1d,0xc2d2d4c0eab3b3bc,0x9bab9bab40f40404,0xc00cab140f10eab,0xf1a822df1a19b9b0,0x251514ea14a1741d,0x2dfc12df117170e1,0xdf081df13b3b11f1,0x1dd4040440e14f71,0x1ab0e140f9b40f9b,0x1a1ac1a2e10707ab,0xa1a1e11e4a41139f,0xb4e14111ea1e71e,0x170e170e1221e10b,0x41221e1222dfab1e,0xb7e19e41e1012df1,0x75babab5b1e70e1a,0xdfb5c722df5cfb1e,0x5aa7b6d7c7c5cfb6,0xd1d1b2c7b2c7b4c5,0x522df7be02df21b1,0xab0e0b40f0e27b7b,0x1e7b444c57b57b22,0x5b7bab5b7b7b1ab1,0xe15540fab5b11ab1,0x4a40e1a111ea11a2,0x1ea1e00e455d90df,0x2e1971df42e1511,0x1e045540e160f5e1,0xe10112da80df2d5d,0x1b1e054541e0c6f6,0xb44eb1b1beb1ba0e,0xb1b772e1b4ebeb4e,0x7b1b140e75b6b6b5,0xb1b0b1b21b141b1b,0x1b6b1b21b0e421b0,0xe70e41b41b1e420e,0x41b41b445b45b440,0xb71b71b5b46b4747,0x111e471b1b6b74e1,0x11e21e71e5154e15,0x1e41e50e152e10b1,0x121152e1022e11e2,0x5e21e50e123e122e,0xb0b1e5a2e5fb44fb,0x1e21bfbfb1b1e0bf,0x41b42e0b1e512e0b,0xb50e210e212e24eb,0xe0b1e21e56e21e51,0x1ba1b8fb44fb5e21,0x1b81b551b45541b8,0x481e21b8fb1bfb1b,0x4551b45540b41b0b,0x141e2449c1b441b8,0x9e21b1b551b81455,0x551b81e255445544,0xbfb44fb9e2551b1b,0xb55fb45541bfbfb1,0xf455449c41b1e2f,0xb551b45541e24556,0x1a1a0e11e4a4ce21,0xe3b1e71a1e11e0b1,0x4111e0b110140e11,0xe103e10b115e40e1,0x10b13b0e13b0e170,0x4a41e3b5e15e0b2e,0xe71e0b1a4e1a111e,0xb0e142e12111e3b1,0xe182f0b2e15e41e0,0x3b3e10b2e13b1172,0xf1e01e3b5e0b0e1,0xb1b1b1c1ba0e1b09,0x1e3b1e078d5c71e0,0x71b1b1d1b1709fe0,0xb81e0b5e3b00b01,0x1e01e0b3b0b0b3e0,0x1e0b2e03b1e01e3b,0x11e01e3b1e01aa1,0xb1e010b0b15e010,0x45e03b13b101011e,0xe03e1a1a0e11e1b0,0x3e10100e11e01ea1,0xe03e11b10b0e15e0,0xe1ec0e102e12e1b2,0xe01b1e05e10113b0,0x1e01aa11e0b060f2,0xb15e010011e01e3b,0x101011e0b1e010b0,0x1c08c0df5e03b13b,0xc1e011caa1c1a1ca,0xa1c1caa1c1caa1c1,0xe010011e0aa1c1ca,0xdfab1e01abdd102f,0xfab36fdd2bfdd612,0xab0bdd1bf812dfd6,0xfc12df1101010b0e,0x2df1188fab11f12d,0xe1de03bab113bc1,0xdf11e3ba7c447ceb,0xa77eb16a0df556a0,0x5a51ceb0e3ba3b3b,0x4eb15515543baa1c,0x5450eb443b443b47,0xb50b57e3b1551440,0x5113b1151510b3b3,0x1b5051bec3e3b53b,0x1c08c0df1e00e107,0xc1e011caa1c1a1ca,0x15e010011e0a1ca1,0x12df1e0105fb12df,0xf10101d6fb2f2bf9,0x1e088f1f12d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3:=[[w1,w0,w453,w2,w4,w5],[w1,w0,w130,w2,w9,w4,w5],[w1,w0,w11,w2,w75,w4,w5],[w1,w0,w93,w2,w188,w4,w5],[w1,w0,w55,w2,w83,w4,w5],[w1,w0,w2,w75,w14,w4,w5],[w1,w0,w2,w188,w4,w5],[w1,w0,w2,w83,w4,w5],[w0,w13,w22,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 519 [0x3b1e01aa11e0b1e0,0xb0b15e010011e01e,0x3b101011e0b1e010,0xa1b85c449c1e03b1,0x81e0b49c5c41b81b,0x241b2481e3b81b1b,0x3b441b4481e0b1e4,0xb6e0b1481b1443b4,0x3b4841b40b80b3e3,0xe11e43e3b5e0b3b4,0xea1e71e1b3e1a1a0,0x3e19e43e14140e11,0xe16b0e171120e10b,0xe70e16b3e173e120,0xe11e471b1e72e1b2,0x7a1b1ba1a3e1a1a0,0xe43e14140e11ea1e,0xb0e170e12a0f2e19,0x176e13b0e10d0e13,0xb0d1b0d1e70e10d1,0xdf1a0e11e4a41e71,0xea1a3e112f1a1922,0x1e14140e11ea1e71,0xe12ab2e19e40e14,0x2df322df1e170e17,0x1022df8e13b1e142,0x1e7abddddab1e71e,0xeb4aebaeb15511e4,0x7ebac4a4454539f4,0x12df141a5ba5ba7,0x1515e40e11e41145,0xb524515151514455,0x5b5b4c772c0b4250,0x445244574451b455,0x1a44eb75b75b255b,0xe3b1b771b1e0b1aa,0x3b4741b1e0b14411,0xb171710b10b143b4,0x2feb1e3b5e0b3b13,0xb1e0b1aa1a60f441,0xe0b14411e3b1b771,0x10b143b43b4741b1,0x5e0b3b13b171710b,0xe0100149f6e01e3b,0xe0177f5c11caa1c5,0xaa1c15cf0f5cf0f1,0x101a1ca1c1e011c,0x1e0f0f1822df1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 777 = stop_d_8.length := by decide +kernel
def stop_d_9_0:=[[w160,w3,w1,w0,w2,w4,w5],[w160,w3,w1,w0,w2,w4,w5,w10],[w96,w3,w1,w0,w2,w4,w5],[w96,w3,w1,w0,w2,w4,w5,w10],[w195,w18,w3,w1,w0,w2,w4,w5],[w275,w3,w1,w0,w2,w4,w5],[w198,w18,w3,w1,w0,w2,w4,w5],[w198,w3,w1,w0,w2,w4,w5],[w110,w3,w1,w0,w2,w4,w5],[w34,w17,w3,w1,w0,w2,w4,w5],[w34,w19,w3,w1,w0,w2,w4,w5],[w34,w12,w3,w1,w0,w2,w4,w5],[w34,w49,w3,w1,w0,w2,w4,w5],[w34,w3,w1,w6,w0,w2,w4,w5],[w34,w3,w1,w25,w0,w2,w4,w5],[w34,w3,w1,w0,w11,w2,w4,w5],[w34,w3,w1,w0,w2,w14,w4,w5],[w34,w1,w0,w2,w9,w4,w5],[w139,w18,w3,w1,w0,w2,w4,w5],[w139,w3,w1,w0,w2,w4,w5],[w278,w3,w1,w0,w2,w4,w5],[w48,w18,w3,w1,w0,w2,w4,w5],[w48,w15,w3,w1,w0,w2,w4,w5],[w48,w19,w3,w1,w0,w2,w4,w5],[w48,w31,w3,w1,w0,w2,w4,w5],[w48,w8,w3,w1,w0,w2,w4,w5],[w48,w3,w229,w1,w0,w2,w4,w5],[w48,w3,w1,w0,w11,w2,w4,w5],[w48,w3,w1,w0,w82,w2,w4,w5],[w48,w3,w1,w0,w2,w94,w4,w5],[w48,w3,w1,w0,w2,w9,w4,w5],[w48,w3,w1,w0,w2,w4,w5],[w48,w3,w1,w0,w2,w4,w5,w10],[w281,w3,w1,w0,w2,w4,w5],[w199,w18,w3,w1,w0,w2,w4,w5],[w199,w3,w1,w0,w2,w4,w5],[w18,w15,w3,w1,w0,w2,w4,w5],[w18,w17,w3,w1,w0,w2,w4,w5],[w18,w19,w3,w1,w0,w2,w4,w5],[w18,w30,w3,w1,w0,w2,w4],[w18,w12,w3,w1,w0,w2,w4,w5],[w18,w49,w3,w1,w0,w2,w4,w5],[w18,w40,w3,w1,w0,w2,w4,w5],[w18,w31,w3,w1,w0,w2,w4,w5],[w18,w8,w3,w1,w0,w2,w4,w5],[w18,w3,w147,w1,w0,w2,w4,w5],[w18,w3,w1,w6,w0,w2,w4,w5],[w18,w3,w1,w25,w0,w2,w4,w5],[w18,w3,w1,w127,w0,w2,w4,w5],[w18,w3,w1,w0,w246,w2,w4,w5],[w18,w3,w1,w0,w24,w2,w4,w5],[w18,w3,w1,w0,w11,w2,w4,w5],[w18,w3,w1,w0,w2,w9,w4,w5],[w18,w3,w1,w0,w2,w14,w4,w5],[w18,w3,w1,w0,w2,w266,w4,w5],[w18,w3,w1,w0,w2,w4,w5],[w18,w3,w1,w0,w2,w4,w5,w42],[w18,w3,w1,w0,w2,w4,w5,w10],[w18,w3,w1,w0,w2,w4,w10],[w84,w3,w1,w0,w2,w4,w5],[w161,w3,w1,w0,w2,w4,w5],[w15,w17,w3,w1,w0,w2,w4,w5],[w15,w12,w3,w1,w0,w2,w4,w5],[w15,w40,w3,w1,w0,w2,w4,w5],[w15,w31,w3,w1,w0,w2,w4,w5],[w15,w3,w58,w1,w0,w2,w4,w5],[w15,w3,w1,w6,w0,w2,w4,w5],[w15,w3,w1,w25,w0,w2,w5],[w15,w3,w1,w155,w0,w2,w4,w5],[w15,w3,w1,w0,w428,w2,w4,w5],[w15,w3,w1,w0,w24,w2,w4,w5],[w15,w3,w1,w0,w11,w2,w5],[w15,w3,w1,w0,w93,w2,w4,w5],[w15,w3,w1,w0,w2,w60,w4,w5],[w15,w3,w1,w0,w2,w9,w4,w5],[w15,w3,w1,w0,w2,w14,w4,w5],[w15,w3,w1,w0,w2,w4,w5,w42],[w15,w3,w1,w0,w2,w4,w5,w10],[w287,w3,w1,w0,w2,w4,w5],[w290,w3,w1,w0,w2,w4,w5],[w293,w3,w1,w0,w2,w4,w5],[w140,w3,w1,w0,w2,w4,w5],[w20,w17,w3,w1,w0,w2,w4,w5],[w20,w19,w3,w1,w0,w2,w4,w5],[w20,w12,w3,w1,w0,w2,w4,w5],[w20,w49,w3,w1,w0,w2,w4,w5],[w20,w31,w1,w0,w2,w4,w5],[w20,w8,w1,w0,w2,w4,w5],[w20,w3,w1,w6,w0,w2,w4,w5],[w20,w3,w1,w25,w0,w2,w4,w5],[w20,w3,w1,w0,w11,w2,w4,w5],[w20,w3,w1,w0,w2,w14,w4,w5],[w20,w1,w0,w24,w2,w4,w5],[w70,w1,w0,w2,w4,w5],[w202,w3,w1,w0,w11,w2,w4,w5],[w301,w3,w1,w0,w2,w4,w5],[w17,w19,w3,w1,w0,w2,w4,w5],[w17,w30,w3,w1,w0,w2,w4,w5],[w17,w12,w3,w1,w2,w4,w5],[w17,w31,w3,w1,w0,w2,w4,w5],[w17,w8,w3,w1,w0,w2,w4,w5],[w17,w21,w3,w1,w0,w2,w4,w5],[w17,w36,w3,w1,w0,w2,w4,w5],[w17,w382,w3,w1,w0,w2,w4,w5],[w17,w57,w3,w1,w0,w2,w4,w5],[w17,w32,w3,w1,w0,w2,w4,w5],[w17,w3,w148,w1,w0,w2,w4,w5],[w17,w3,w1,w6,w2,w4,w5],[w17,w3,w1,w0,w11,w2,w4,w5],[w17,w3,w1,w0,w59,w2,w4,w5],[w17,w3,w1,w0,w2,w481,w4,w5],[w17,w3,w1,w0,w2,w9,w4,w5],[w17,w3,w1,w0,w2,w107,w4,w5],[w17,w3,w1,w0,w2,w4,w5],[w17,w3,w1,w0,w2,w4,w5,w136],[w17,w3,w1,w0,w2,w4,w5,w33],[w17,w3,w1,w0,w2,w4,w5,w10],[w203,w3,w1,w0,w2,w4,w5],[w23,w3,w1,w0,w11,w2,w4,w5],[w23,w3,w1,w0,w2,w4,w5],[w66,w3,w1,w0,w2,w4,w5],[w19,w30,w3,w1,w0,w2,w4,w5],[w19,w38,w3,w1,w0,w2,w4,w5],[w19,w12,w3,w1,w0,w2,w4,w5],[w19,w99,w3,w1,w0,w2,w4,w5],[w19,w40,w3,w1,w0,w2,w4,w5],[w19,w31,w3,w1,w0,w2,w4,w5],[w19,w21,w3,w1,w0,w2,w4,w5],[w19,w52,w3,w1,w0,w2,w4,w5],[w19,w36,w3,w1,w0,w2,w4,w5],[w19,w380,w3,w1,w0,w2,w4,w5],[w19,w32,w3,w1,w0,w2,w4,w5],[w19,w3,w149,w1,w0,w2,w4,w5],[w19,w3,w1,w6,w0,w2,w4,w5],[w19,w3,w1,w69,w0,w2,w4,w5],[w19,w3,w1,w176,w0,w2,w4,w5],[w19,w3,w1,w0,w434,w2,w4,w5],[w19,w3,w1,w0,w24,w2,w4,w5],[w19,w3,w1,w0,w11,w2,w5],[w19,w3,w1,w0,w59,w2,w4,w5],[w19,w3,w1,w0,w2,w476,w4,w5],[w19,w3,w1,w0,w2,w9,w4,w5],[w19,w3,w1,w0,w2,w14,w4,w5],[w19,w3,w1,w0,w2,w4,w5,w137],[w19,w3,w1,w0,w2,w4,w5,w33],[w19,w3,w1,w0,w2,w4,w5,w42],[w19,w3,w1,w0,w2,w4,w5,w10],[w311,w3,w1,w0,w2,w4,w5],[w30,w12,w3,w1,w0,w2,w4,w5],[w30,w49,w3,w1,w0,w2,w4,w5],[w30,w3,w1,w6,w0,w2,w4,w5],[w30,w3,w1,w25,w0,w2,w4,w5],[w30,w3,w1,w0,w11,w2,w4,w5],[w30,w3,w1,w0,w2,w14,w4,w5],[w30,w3,w1,w0,w2,w4,w42],[w113,w3,w1,w0,w2,w4,w5],[w204,w3,w1,w0,w11,w2,w4,w5],[w38,w3,w1,w0,w11,w2,w4,w5],[w38,w1,w0,w2,w9,w4,w5],[w320,w3,w1,w25,w0,w2,w4,w5],[w43,w3,w1,w6,w0,w2,w4,w5],[w43,w1,w6,w0,w2,w4,w5],[w43,w1,w0,w2,w4,w5],[w26,w3,w6,w0,w2,w4,w5],[w12,w31,w3,w1,w0,w2,w4,w5],[w12,w8,w3,w1,w0,w2,w4,w5],[w12,w21,w3,w1,w0,w2,w4,w5],[w12,w36,w3,w1,w0,w2,w4,w5],[w12,w57,w3,w1,w0,w2,w4,w5],[w12,w32,w3,w1,w0,w2,w4,w5],[w12,w3,w1,w0,w11,w2,w4,w5],[w12,w3,w1,w0,w59,w2,w4,w5],[w12,w3,w1,w0,w2,w9,w4,w5],[w12,w3,w1,w0,w2,w107,w4,w5],[w12,w3,w1,w0,w2,w4,w5,w33],[w12,w3,w1,w0,w2,w4,w5,w10],[w327,w3,w1,w0,w2,w4,w5],[w27,w3,w1,w25,w0,w2,w4,w5],[w27,w3,w1,w0,w2,w4,w5],[w68,w3,w1,w0,w2,w9,w4,w5],[w49,w31,w3,w1,w0,w2,w4,w5],[w49,w21,w3,w1,w0,w2,w4,w5],[w49,w36,w3,w1,w0,w2,w4,w5],[w49,w32,w3,w1,w0,w2,w4,w5],[w49,w3,w1,w0,w59,w2,w4,w5],[w49,w3,w1,w0,w2,w9,w4,w5],[w49,w3,w1,w0,w2,w4,w5,w33],[w49,w3,w1,w0,w2,w4,w5,w10],[w333,w3,w1,w0,w2,w4,w5],[w99,w3,w1,w0,w11,w2,w4,w5],[w99,w3,w1,w0,w2,w4,w10],[w100,w3,w1,w0,w2,w4,w5,w10],[w335,w3,w1,w25,w0,w2,w4,w5],[w214,w3,w1,w0,w2,w4,w5],[w53,w3,w1,w6,w0,w2,w4],[w53,w3,w1,w6,w0,w2,w4,w5],[w53,w3,w1,w0,w2,w4],[w346,w3,w1,w0,w2,w4,w5],[w347,w3,w1,w0,w2,w4,w5],[w40,w3,w123,w1,w0,w2,w4,w5],[w40,w3,w1,w0,w11,w2,w4,w5],[w40,w3,w1,w0,w2,w158,w4,w5],[w40,w3,w1,w0,w2,w4,w5],[w40,w3,w1,w0,w2,w4,w5,w10],[w216,w3,w1,w0,w2,w4,w5],[w350,w3,w1,w0,w2,w4,w5],[w116,w3,w1,w0,w2,w4,w5],[w217,w3,w1,w0,w2,w4,w5],[w31,w144,w3,w1,w0,w2,w4,w5],[w31,w3,w122,w1,w0,w2,w4,w5],[w31,w3,w1,w6,w0,w2,w4,w5],[w31,w3,w1,w25,w0,w2,w4,w5],[w31,w3,w1,w0,w156,w2,w4,w5],[w31,w3,w1,w0,w11,w2,w4,w5],[w31,w3,w1,w0,w2,w14,w4,w5],[w31,w3,w1,w0,w2,w4,w5],[w31,w3,w1,w0,w2,w4,w5,w42],[w31,w3,w1,w0,w2,w4,w5,w10],[w31,w1,w0,w2,w9,w4,w5],[w118,w3,w1,w0,w2,w4,w5],[w218,w3,w1,w0,w2,w4,w5],[w219,w3,w1,w0,w2,w4,w5],[w8,w21,w1,w0,w2,w4,w5],[w8,w143,w3,w1,w0,w2,w4,w5],[w8,w145,w3,w1,w0,w2,w4,w5],[w8,w32,w1,w0,w2,w4,w5],[w8,w3,w1,w6,w0,w2,w4,w5],[w8,w3,w1,w25,w0,w2,w5],[w8,w3,w1,w0,w444,w2,w4,w5],[w8,w3,w1,w0,w11,w2,w5],[w8,w3,w1,w0,w2,w79,w4,w5],[w8,w3,w1,w0,w2,w14,w4,w5],[w8,w3,w1,w0,w2,w4,w5,w42],[w8,w3,w1,w0,w2,w4,w5,w10],[w8,w1,w0,w2,w9,w4,w5],[w119,w3,w1,w0,w2,w4,w5],[w21,w3,w1,w6,w0,w2,w4,w5],[w21,w3,w1,w25,w0,w2,w4,w5],[w21,w3,w1,w0,w11,w2,w4,w5],[w21,w3,w1,w0,w2,w14,w4,w5],[w360,w3,w1,w0,w2,w4,w5],[w86,w3,w1,w0,w2,w4,w5],[w86,w3,w1,w0,w2,w4,w5,w10],[w220,w3,w1,w0,w2,w4,w5],[w222,w3,w1,w0,w2,w4,w5],[w224,w3,w1,w0,w2,w4,w5],[w52,w3,w1,w0,w11,w2,w4,w5],[w373,w3,w1,w0,w2,w4,w5],[w143,w3,w1,w0,w2,w4,w5],[w144,w3,w1,w0,w2,w4,w5],[w36,w3,w1,w6,w0,w2,w4,w5],[w36,w3,w1,w25,w0,w2,w4,w5],[w36,w3,w1,w0,w11,w2,w4,w5],[w36,w3,w1,w0,w2,w14,w4,w5],[w36,w1,w0,w2,w9,w4,w5],[w379,w3,w1,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 777) (nx := stop_x_8) (decHints stop_P 27613 [0xe07d0e020e00b0e0,0xdf7e0a63df2e0cb0,0x53351e04b5fc56a3,0xb334b1e07b5951e0,0xb00fe07b994b1e04,0x320e350e31e03937,0xc13df334b0e34b0e,0xe3bb0e3ac3df0e3,0x5db0e3cb3df933bb,0x4b52e3535e51e35e,0xb34b2e91e4b1e31e,0x2e91ebb1e34b2e34,0x374f3bd0e303037b,0xe303bb31e94e393e,0x6326630b62339300,0x663db603cb6637d6,0x51b552f2e632f630,0x51e653351b51b51b,0x334b3c4b3c4b1b59,0x3353f7b994b1e64b,0x63667b997b1e6b2f,0x50e31e63937b3e0f,0xe34b0e34b0e320e3,0xdf0e3323df0e3bd0,0x3db3df933bb33bc3,0xe3535e51e35e500e,0x2e91e4b1e31e4b52,0xb6b1e34b2e34b34b,0xe363f37b2e96bbbb,0x631e94e395e355f2,0xe1393e0f3bb0e363,0x1a0e120e13b0e100,0x70e138f0e1411a0e,0x18b0e158f91170e1,0x41e1a0e1a0e12b0e,0x70e173e165f411db,0xe71e11e41eabd911,0x91e71e11e4a41e91,0x2e97e15e41e11e,0xdf3e0cb0e07d0e02,0xe27e0e53df0e0763,0x1e01e21e01e21e02,0xe0fc1cfc1c0a90df,0xe11e01e2de01e21,0x40e1a0e1a0e12112,0x70e170e120e140e1,0x22110b21e1b6f211,0x40e140e1a0e1a0e1,0x3e16e21170e173e1,0x11e21e71e11e45e2,0xb3e27e11e21e41e,0x1cb0b0b17d0b0b12,0x6122100b0b1db0b0,0x216e20b260b0100b,0xaa1a44eb5e21220b,0x1b14411e21b771b1,0x3e212171711e2474,0xcbcb1e67d7d1e626,0x63df0e600e6db606,0x8e261e2d53df0e68,0xf5c81f5c81fae20b,0x681f1e65c81f5c81,0x6f3fe3f04fb4f1e2,0xdf1e61e26b80df1e,0x3b0e500255e26b80,0xe5fc3e500552525,0x3530e500e545054b,0x5d55291df50502e5,0x5ac0e5250b50b525,0xe5bb3e5ab55fb0e,0x7b06fe520e595258,0x8c1e58c59b2b2b9b,0xe57b8c7c7b7c8c7c,0x2b7b2b9b2b9b52b2,0x57b5d5d7b5e52b9b,0x635525253b0e5232,0x5ec5054b0e59d3e5,0x50560e53530e500e,0x50b50b5251b55650,0x2b0e5fb0e5ac0e52,0xe5952582e566f0e5,0x1e51e7c7b06fe520,0xe81e57b6b6b7b1e8,0x1e583e57b6b6b7b1,0xb253b0e2b21251e8,0xb52b2b53b12b2b22,0x42b05cb2b2b5a2b2,0x2b5bf1df51502b45,0x2df2b0502b2b515,0xb0b2b2b252c2b2b6,0xac0e2b222b50b2b3,0xbab2b2b0e5fb0e2b,0x92b22b80e2bbb0e2,0xb52b52b52b520e2b,0x2b52b552b547f552,0xc1e2b8c2b5b2e2b5,0xb5b2c2c5b2e8c558,0x75f5e2b52b0e52b2,0xc5b52c55b5ba0df5,0x2b2b2622b5b2c2,0xd3e2b662b2b0022b,0x42b42b02bcb0e2b9,0xb40e2bec2b42b02b,0xb2b2b62b02b02b62,0xb22b0b2b0b2b22b1,0x53e2bfb0e2bac0e2,0x22b82b2bd4f2b52b,0x2bec7e2b20e2b92b,0xb1e81e8c1e2b5bae,0x1e2b87e2b5b6b6b5,0xb51e85b6b6b5b1e8,0x5cbaba5aabcb5aba,0x253bbc2df3b9b012,0x4542b05013b9b2ab,0x15ab55d2df51502b,0xb3e2dfab050abab5,0xf0b9b25ab5ab50ea,0x2b50b9b2ab253b67,0x5ab55ab5e4f552b5,0xfacadfb9b3eab5ab,0xc9bfb50ffb8cfd57,0xc8c9b7c2b2b7c9ba,0xf8c50f8c7c8c558,0xf89b0e2b0e51eab5,0xb29b831fbb9bbb31,0x2abab99b95f956fa,0xb2b9b2b2b0e52b52,0xf5c4f2b9b2b9b2b9,0x82b1eab5ab5ab531,0x22bcb882bfc882b8,0x3b82822b3b83b800,0x2bdb2bdb2b02b00,0x862beb882bec882b,0x2b1b88668802b008,0xb822b0b822b82b8,0xb882b882bec82e2b,0x8ac0e86b2e82b882,0xf8c9b2b2b9b88fb,0xb881e6b1e830f8c3,0x80e2b85f85850e8b,0xe2b9b2b9b2898982,0x2b6b2b6b2b2b0e80,0x850e86b881e6b1e8,0x454805eb885a8858,0x28253b83b8212508,0x651585ec515613b8,0x51b88668805dc088,0x53b80b8258585858,0x885585ec550b8282,0x7c30f7c6b2e85885,0x57c88fb8ac0e830f,0x82b0e81e6b1e87c5,0xe875f55c4f2b846f,0x88280e5bb881e6b1,0x50e85522889876f9,0xe50e86b8856b56b5,0xe545054b0e58c3,0xb3552520e53530e5,0x500e53b0e523253,0xb52ce52c55893df5,0x51e2b5b7e50b5250,0xcfd5ac2e5fb5fb2e,0xe52b55b2c2c5b1e8,0xb0e589e55e2b52b3,0xc2c5b2590e520e5b,0xb5e23b2e23b225b2,0xefb0e23b2e23b223,0xefb3b0b0b3bfb552,0xb3b47f55e4f1e21,0xe2eca0fa0fec3b0b,0xb0b3b1e25a0f5ec4,0x3b1e1db0e17e20b3,0x193fa1e1221e178f,0x128f0e141173fa1e,0xe1c5f91170e170e,0x1a0e1a0e18b0e18b,0xe103e1001e186f41,0xe71e11e41ea91170,0x91e71e11e4a41e91,0x12e97e15e41e11e,0x1220e014d3df0b0e,0xcbcb0e017d7d0e0,0xe010e01953df010e,0xcaa8b5c3df0b3df2,0x8b1e018bf4f11e01,0xaa107d0df1e08b99,0x5e01001a991c1e01,0xe00b4e0ab1910101,0xf3e0cb0e07d0e020,0xf2e0c53df0e0963d,0xb81b81e01b81b817,0xfc1c1e01b9981e01,0xde06b996b1e0fc1c,0xe901041e06b996b,0xe95e2db1940909db,0x7b99140e23c0e9a0,0x970e928f1949968f,0x94fc9946e242bb0e,0x9494dbdb9404cb9,0x292bb90409940e20,0xb4ac3c443c3c03fe,0x1e4291e21ebb47b7,0x7b40e240e24bb4bb,0xdb93e04e290e27b4,0xe020e020e0663e0,0xe03cf3e03c0e0ac,0xe20062e0dc2e02cf,0x90e0cb0e9fc0e96,0xeb0e987f0e93e0db,0xe01e21e01e21e020,0x3cac3c03c1e01e21,0x2de01e21e03c0ac,0xf78e0201e21e005f,0xe01b0e0633e04b1d,0x33e04b0e09d0e050,0x3b6b27b9c7e070e0,0xbfc9ccb7b26b3b7b,0x27b0eb9e0cbebfc7,0xb6bec6b27b97b97b,0xb1e0eb7b7b6b1e0e,0xbeb06d1e07b6b6b7,0x7bbbbb7b1e0eb7b7,0x1e7b2e0eb07bbe0,0x52df55b3b01041e,0x8b5e20b13b40503b,0x40e2fbeba8baebfb,0x7eb1b8b1458b5eb1,0xb423b22421beb78b,0xb404cb3b3b4fc3b3,0x403b3b40e2043b4d,0x8e23b01fe277f3b0,0x4ebeb4ebeb44ebeb,0x4eb4eb1e41e21eeb,0x5e2eb4eb40e240e2,0x663e0672df3b3e0,0x5c0e0221e00b21e,0xf0e0d62df3e0fb0e,0xc0e3b0e027e0b62d,0xbc0e3b5e0cb0e3bf,0x21e09e2020eb0e3b,0xe03e22e0200e23b2,0xd01f3d01f0a90df1,0x2de01e21e05bf03,0x2002ae01e21e069f,0x5b3e05b0e05b0e02,0x3b220e027e05b0e0,0x3e00e23b223e00e2,0xb3b8b0e3b8b3b3e2,0x3b8b0e3b8b3b5e03,0x1c05b1e05e25e03b,0x2be01e21e0fc1cfc,0x80e01b4e01e21e0,0xb0e012e0eb0e0a0e,0xeb010613e0b43dfe,0xeb6beb6b47e010e0,0x43b426b3b6b241e0,0x1e6b69f2e046beb,0xcbebfcebcb40eb1e,0xbb6b1e04ebeb4fc4,0xeb1e06b04fe06bbb,0xeb3e026b9496b240,0xb1e005f1e06b4bb4,0x5b0e0a0e05b0e05,0x5b00100a63df5b2e,0x41e01c8bfc8b4be0,0x8beb43b425b3b5b2,0x5b1e05b995b1e04,0xc45b4cb5bfc5b5b4,0xfe05b995b1e041cf,0x25b9499248e05b06,0x5b4e05b949941e0,0x9e04b0e05b0e050e,0x5b7e0953df5b005b,0x8b1e01c8bfc8be2f,0x25b3b5b25beb7b7b,0x1e05b995b1e03b5b,0xbcb5bfc7b7b1c05b,0xe05b995b1e0fc2e5,0x5b1e95b4e05b06f,0xe21e025b1e925b5e,0xceb4b8b3e20b23b0,0x4f8b0e24beb5c8b5,0x3b853dfeb37b37bf,0x303b0b33b3b03b0,0xc1b8b983df3b5b3b,0x260f21b2c1d8b1d2,0x223b6e23b2e23b0e,0xeb6deb3e23b2e23b,0x3beb7b7bebeb6deb,0xecebbcebfc2e3bcb,0x3b03beb7b7beb1e2,0x22ceb2cebdb3b00e,0x7beb7beb3e260f0e,0x3b03b03b97f3b1e2,0xe020e020e09e23b,0xa63df3e0cb0e0cb,0x1e02e27e0953df0e,0xb0db1e01e21e01e2,0x1e02be01e21e01ec,0xe9ac0e95e21e01e2,0x9ac3df31e90e24b0,0xe9b53dfa53df993,0x909bd292bb0e9bb,0xe2db0e90309db399,0xcac3c5b5b3c3c0af,0xe29221ebbac7b7b3,0xb7b5bebfc2e9cb90,0xe290e25bbb5bbb5,0xbbdb9db900e90909,0xbb96e291e27bbb7b,0x92202e292200e909,0x2023b3bcb93b3bcb,0xb84f93b3bb5f902e,0xb263b0903b693b3,0x1edbcbdbae23b8e2,0x2db225edb1e25ecb,0xe15e2ecbbbbec0e,0xe1a0e120e13b0e10,0x18f0e140e140e1a0,0xe11b0e1d5f911711,0xe140e1a0e1a0e180,0x11661e152f72e140,0x1e91e71e11e41ea9,0x41e11e91e71e11e4,0x6610b6212e97e15e,0xdb601cb6617d6612,0x8e0f2e664f610661,0x6181b11b4481b81b,0x1aa1a44eb1b9981e,0xb1e61441a996b1e6,0x1e66b19161614946,0x6990019dc0e96619,0x93c0e9ac0e95e26,0x99690e200e971f9,0xe96e292669909dc,0x9eb94940e93c0e9a,0x218f11e925f7b991,0xac3cac3c05fe291e,0x6bbb773c6b77b7b7,0x7796f6b77b7b71e2,0x7bb7715f71e26bbb,0xdf0e40e293e290e2,0xb44155417b451991,0x41044144014b4417,0x4521e37b40104414,0xe144a3447b3253b3,0x4234473447b34430,0x3145454b5a524934,0x7b57b59c5754137b,0xba774b17b33411e4,0x15e41414311a4ba4,0x77b77b7b1e341313,0x7155711b75164f1e,0x4717b4014b7717b7,0x21e3670107617710,0x7a3777b3253b33b5,0xe17737743447b37,0x5454b5a527939723,0x7b575757137b31eb,0xb1e71331a444b7b5,0x47b47471331a4ba4,0xb1e371711731147b,0x21219af279f21e77,0x2f1e2f41aac1aca1,0x323232371712214e,0xe23223c2f2323232,0x331a444b1e213317,0x1474eb1331a774b1,0xe120e1db0e1313,0xb0e15f1df0e120e1,0x1db41e1a0e1a0e12,0x70e103e17f1df01e,0xe120e13b0e1bd11,0x70e173e1411a0e1a,0x41ea221e158f91e1,0x5b2c2c5b1e71e11e,0xe11ea1e71e11e4a4,0x141e75b7e15e4142,0xe466440014004466,0xe49d0e42b0e41b0,0x40461e402e404cb,0x420e43b424bd4464,0x12e411e4eb0e4a0e,0xec6b20e49424eb44,0xb5b6b776b5e4eb6b,0x5b6b776b5e45b6b6,0xb5bbe477e45bbbbb,0xf2b7b3b001476b75,0x3b3ba5f2b14742d,0xebfc4fcebcb45e20,0x40e2042b42b404cb,0x22eb21beb040eb1b,0xe2eb0e3ba0e3b24,0xe3b143b3b7b3b14,0xbce24ce2f7f0e3b7,0xb4ebeb4ebeb44ebe,0x24eb4eb1e41e21ee,0x4e2eb0e2eb4eb41e,0x20e120e120e120e1,0x1a0e1221e10b21e1,0x173e140e140e1a0e,0xe1a0e121121170e,0xe173e140e140e1a,0xe17e21e1b6f21e17,0xe71a1e11e45e2122,0x11e21e4141e11e21,0x3b6613b2e23e172e,0x6f3b13b772df3b7b,0x20b23b0e2663b3b3,0xfbbc5c75cbcfb73e,0xe209cbc7a1f9c07,0x23b22bc267070767,0x40e3beb0e3ba0e3b,0x3b7b3b13beb3b43b,0x23b3e23b03fe210e,0x5d73d9c9c3b0df6e,0x6bbc773b0df6b75d,0x77e7f6b79c9c71e2,0x7bc77a6f71e26bbc,0xb21122114e2bc0e2,0x7ba8b17ba8b13e20,0x12217b48b17b48b1,0x127b21b78b17b71b,0x2110e242e23b220e,0xb8b3b3e23b2e2112,0xb3b1e48b0e3ba0e3,0xe3b8b3b111e2113,0xaa1a44eb5e23b3b7,0x4eb14411e2a77eb1,0xe27b22171711e247,0xe1ab0e11b2df0e14,0xe120e100e1a0e1a0,0x1e1db41e100e1db0,0xa07f1170e103e100,0x12121c6f13b0e11e,0xb1e70e108f111e41,0x193f1a0e17babab7,0xa1e11e4a41173f1a,0xe173e14111ea1e71,0x41221e1c5f91e170,0x841e7ab7e15e42e1,0xcebcb486b1b41beb,0x7beb0014cbebfc4f,0x6ba4f4d14413df4d,0xb404db4db404007b,0xfebbb670407646b6,0xb6b26beb6beb6be0,0xb4eb446b3b6b26b3,0xbe7f6b79c76b46be,0xba6bebebaebeb2e6,0xb776b4ebeb4eb44e,0xeb140e76bbbbb6b6,0x6b26b0e4147b6b7b,0xb440e73e426b96b9,0xebbb6b474744bb46,0x96f6b9c76b6beb6b,0x7b4417b4417b4417,0x440011db0e47b441,0x401044144165f411,0xe424ebaa8b7b447b,0x778b14411e43b420,0x4a2e47b47b997b9c,0xa997ba77eb14411e,0x470e47b4111e42e1,0x41144112490e420e,0x7b7b2e414141495e,0x4412b4417b441799,0x41186f4117b4417b,0x417b44144102e4db,0x4ebaa8bbd7b447b4,0x8b14413b420e422e,0x4eb2e45b995b9c77,0xb144193f4a2e473f,0x11442e1a995ba77e,0x4eb4111e411495e4,0x1412490e420e470e,0x40e27995b5b2e414,0xcb0e45c0e43e20b2,0xb44b5f41402e404,0xe33df0e40b0b140b,0xe2421b40400e40e2,0x8e242242246e23b0,0x1e4a2e4eb2e4f1f4,0xe25e44e2eceb9ceb,0x4470e49c412e4141,0xe14e240e21e45e2,0xe1a0e1a0e180e11b,0xe120e160e100e140,0x61e1dc04e120e100,0xb0e11e41eae0f116,0x6f2e70e1ec1e1213,0xa0e11e47b6b6b7ba,0x140e11ea1e73e1a1,0xf91e172e15e43e14,0x76b7e1711221e1d5,0xb2111e211715f1e,0xf14ba5c17ba4b122,0x3e217b460f17b4f4,0x20e31b71d17b71b1,0x1231210e242e23b2,0x1a444b3e23b2e22e,0xb33b3eb3b17b336d,0x8f11e2a774ba3b3,0x443b343eb3b17b33,0x13ec12231e2474eb,0xb348f3b21e3217b3,0xe230e23223b373b3,0x17b44155417b4512,0x2e41044144014b44,0xe37b4010441593df,0x25133145454b5a50,0x57b59c5753b52343,0x73f4eb413311e45b,0xba774b93f4a44343,0x5e42e143141a4ba4,0xb45b1e3413131443,0xb23944324437443e,0x7187711b78177b75,0x4717b4717b7717b7,0x71177661102e717b,0x48bebaa8b7b7952f,0xb7273b7271771eb4,0x1a44eb7b997b1e73,0x97b1e7a2e77b7177,0x74477447b71441a9,0x771177114947b474,0xe17b0e7971711711,0xe2171e97271e9270,0xba7d17dacb10e210,0x6122104db1db401c,0x2216e2c2f2670107,0x7eb1aa1a44eb5e21,0xe2474eb14411e2a7,0xe4ce2c2f22171711,0x4db0e404cb0e4ac0,0x400e40e2913df01e,0xe40014bd242bb40,0x26a3df0e4db414db,0x221ebb5e43c40afe,0xe25e4a2e43c40e29,0x40e240e21e42e241,0x2d7f0e410e438f41,0xe2142272e4bb41e,0x914b9917b9910e21,0xb9910e217b4917b4,0xbe213315e27b9917,0xb1331a444b0e2323,0x33c9229290e2a774,0xe2474bb1331a9939,0x1449343eb9229240,0x93e2322332211313,0x7b1799393bb92292,0xbd41ad1f1d1fa121,0x2a2e271712214bd1,0xbc2721331eb2424b,0x74b1331a444b5332,0x474eb1331a334ba7,0x33bb2233131433eb,0x3b7d93b3bcb95e27,0xe203bdb93b3b093b,0xe20b263b0903b695,0xb7b6d3c6d3c6d05f,0x9f1e23cbbbbec3c7,0xecbbbbec9bf7b7b8,0x99f227bbb7bec1e2,0xb90b5b29214f4e2,0xb5bcb9cb5bcb925b,0xb290dbdb9dbdb09c,0x5b6925b09a63df5,0x8bcb8bdbdb965b09,0x8beb7b7b8b1edbcb,0x1edb5b995bbc8bbb,0x99cb5b2ecb7b7bcb,0xdbdb9db96edb5bcb,0xb9d6f95b7bbb7beb,0xd2e05b995ba9f5,0xf50c1e06060a91df,0x5de3f0cb81df531d,0x6dfc0cfc13f4b0c5,0x9c37b37b40c5e04b,0xe020e03b4e07b04,0xe011f2e0c0f0e0ac,0xd20e090e062e0dc2,0xb7b9c1e06d5d13f5,0xe07b5d5d7b1e09c7,0x9c01f7b7b01f9c1,0x3e07b6d6d7b1e06d,0x1e7b1e0b8f8e0a8f,0xf0d20f61672e07b0,0x7671f620f312df71,0xf1df62f2b2cdb10d,0xcb20f2b2cf3f20f6,0x45b00cbcca20fa8d,0xfcf1dfcbf170045b,0x270e00e5b17b2f20,0x8dc0f722c3b73b2c,0xf71f5bc0f8dac7ac,0xdc021f0670e011,0x25b9795b276671f7,0xf705b5b0cc2c8d2c,0x2c5b21f002c72cb9,0x1f5b5bc80df05b2c,0xcc00cc8d78d8d707,0x5b005b20f20f5b8d,0x1f0071f0a8f0071f,0xb31df75b05b002,0x1e00e5b720f7721f,0x60842df01b2e05b,0xb8fc1b1b85e21e06,0xa0f1b1b85e0cb1b1,0xe023e020eb1b1b8,0xe04cf3e0c0f0e0ac,0x1e0251df29e0c9f0,0xe21e01e2022e03e2,0x1f3d01f081f1e01,0x1bce01e21e01b03d,0x6163b2e0201e21e0,0xb6563b352df51b3b,0x8a1b1b85e20b13b3,0x1b4841b1b8fb1b1b,0x271e2175851b18eb,0xf0e3bac0e3b23b2,0xe200e3b71f3b03bc,0xfe263b03b03b63b0,0x3d9c9c81f8e23b01,0x28a0f771b875d5d7,0xa0f771b879c9c71e,0x4e28a0f771b81e28,0x65c0e63e26265e27,0xe60d0e60d0e60d0e,0x60e261e20d0e60d0,0xb80e3b83b3e26ee2,0xb83b03b80e3b00e3,0xe20200e23b3b80e3,0xc3d3c3d3c3d1e202,0xbf1e260d1e63c3d3,0xd1e662f531df62fd,0x264e260d1e61e260,0xc2b2dfdbfab0c0e,0xca8dcb0cababb4f,0xdf00d00100cb01fa,0xf176e01006060cf2,0x1753f0c6d2df341d,0x1fab8dab1e0ab0,0xe02020451df03b0e,0x1eab1e07abebf73,0xf5f0c0f09d0ac0e,0x8d8d01f701c0df3e,0xdab1e0c80df0701f,0x60e021f2e0ab01f8,0xe0351df93e0dc2e0,0xe0d9fce0fbf00221,0x662e0ab0ab7e9f71,0x66262604e63b2df,0x80e02e6066db6602,0xb8081b006601b81b,0x1f0e601b81b81b81,0x9dc80df071f9d008,0xc80df9d6b9dc80df,0xf31df60660dc606b,0x71f071f026606620,0xb96fc8f6b6b071f0,0xfc0e60d0e60d0e66,0x6064e0db0601c0e6,0xb81e060eb0e60d1e,0xb83e0203b0e01b81,0xc0e01b9981e01b81,0xc01f042f3e0c0f0a,0xb996b1e0603c01f3,0x31df0e0151df3e06,0xe092e0dc2e020e0e,0xe061e094e064e020,0xd0e62e0606b996b1,0xcb0e60d0e62b0e60,0xe60d0e63e02e6060,0xb01b81b80e00e640,0x83b1b283b1b28081,0xf01b99860061b81b,0xbc0f0c071f5b5b42,0xc3c9cac3c0d5bac5,0x5b995b60d00663cc,0xd000e605b05b00e6,0x41df0c5b90990600,0xd5b731df0c0d5b7,0xe026dc00d0e02266,0x95b60d006625b991,0x1b85e25b1e0665b9,0x41b00cb1b1b85c1b,0xb3b3b63b63b0048,0xdf3b1b3b60b63b0b,0x41b1b8a0f1b48d33,0x200e23b220e00e2,0xe2001e23b222e022,0xf3b071f5b5b81f02,0x9ccc3d9cac2e3bc0,0xb05b04e28cc001b8,0x3b20200a0f001b05,0x661e3bbbf0e3b0cf,0xb85e263bdc03b0e0,0x6621e03e28a0f001,0x620e6262ae64b2df,0x81b8dc3e6143df0e,0xb81b81e61b81b81b,0xd7bf9d7bf1b81b81,0x7bf9d7bf681f1e69,0xbf1e66b7bf9d6b9d,0xb31dfb8f1cfd9f6a,0x26dc666b05fd8f6b,0xe66b15ff9f6b22e6,0xb0e6a0e60d0e60d0,0x2f0d66eb0e640e6e,0x81b876e60d661663,0xd3b1b281b81b81b,0x1b83b720d28551df,0xc3c42f1b9981e678,0x7c0f0dac3c0d73c9,0xe6742f8d3c42f7ac,0x1f0d076b996b60d1,0x1e679c9c70d700d7,0x6222e66b996b60d,0x6b00e92726dc00d6,0xe66b1e97660d3e62,0xd0e650e60d0e60d3,0xd0e60d0e64b0e60,0x664f0d660d6633e6,0x1b81b81b81b80d2e,0x1b283b1b281b81b8,0x6d3c6d1b9981e63b,0x3c42f7b7b42f6d3c,0xc3c0d7bac7bc0f0d,0x1df7b997b60d1e6a,0xd7b00dcbf7b7b34,0x7b60d1e671f0d07b,0x1e97b660d6e67b99,0x26dc00d60622667b,0x27b3e627b990927b,0x5c1b1b8220b23b4e,0x860f1b1b84b1b1b8,0xb3831b1b8a0f1b1b,0xb33b3b63b63ba0f1,0x83df3b1b3b6363b0,0x3b2e23b0e21b1e28,0xe23b2e23b223b6e2,0xd7b7b6d3d6d3d6d3,0xe1b8ac2e3bc0f3b3,0x9f7b7bebf1e286d0,0xb871f3b00e3b03bb,0xf0e1b84e28a0f0e1,0xb03b663b3b1e28a0,0xf23b4e263bdc03b3,0x62f52c0e21b2e214,0xf52c04f20f5b2df,0xc02f20f02ff8f4b2,0x20f0045b45b004bc,0xeb620f49c37b37b4,0x20f6365bdb30d5b6,0xe00e5b493dfeb0d,0x5b5b0cc2cc80df2c,0x3b5b22c9c7b7b2c0,0x5b11f002c3b2c25b,0x7b9c05b5b05b2c2c,0xbf5f71fc0fcc9c7b,0xd71facccc0f5bac5,0xf5be1fcc00cccc9,0xf5b00fbf005b20f2,0x71f071f21f5b71,0xf9c0e05b05b0011f,0xb7b7b5b7b11f001c,0xc011f0e06671f4d5,0x25b95b95b25b65bd,0xc0e95e25b1e05b5b,0x49db49900cb0e9a,0x9b63df949813df09,0xe964698e00e240e,0xe2002e202201e2dc,0xcac3c03c5b5b3c0c,0x9226bbb003c6bac3,0xb05b0ac2e93c90e2,0x20020e0bb0071f05,0x9226bbb00d8f6b2e,0x31df2e9e41df90e2,0x6900696921e022a,0x9ac0e95e20e0dc90,0x13df0e9bd0e94b0e,0xdf9939bc3df31e97,0x969291e2653df553,0xe2dc0e9636903096,0xb7b3cac3cac3c0cf,0x9226b0ebb3c6bac7,0x7be9fac2e93c90e2,0x6b0ebbc8f6b20f7b,0x71f900e9090e2922,0x1e27bbbbb7bf9f6b,0x690969690e295e29,0x20e020e0922dc909,0x3df3e0cb0e07d0e0,0xe028e0053df0e0c6,0x1e21e01e21e02e20,0xc1cfc1c08d0df1e0,0xe21e02ce01e21e0f,0xb10e210e21021e01,0x1db401cba7d17dac,0x16601076122104db,0xeb5e212218e21220,0xcb0dfaacb0df1a44,0x674614411e267761,0x5e212216617611e2,0xe0cb0e07d0e00b00,0xb20e03b8e0373df2,0xb1e00b330b3e01e0,0xb1e04b334b1e01e0,0x61e033b33bde01e3,0x603cb6637d6630b6,0x230e622f630663db,0x60b336e0b26633b6,0x4b5c4b5c4b1e0b1e,0x331af1e3b1e64b33,0x2f63661e3b1e60af,0x300331e633b33b39,0x3533003320e3db0e,0xdb433034b0e34b0e,0xdf3303004e3001e3,0xe37b0e3f81dfe81,0x21e3c61df0b1e37b,0x3ab334b0e34b0e32,0xe37b0e380e36c3e,0x52e30e542e54b552,0x4b0e57b552af2e53,0xe35e4b1e34b34b44,0x47b47b49b49b32b2,0xdc0e320e31e7b5e3,0x4b0e353360e30033,0xe300e39c3034b0e3,0x37b0e3663303dc04,0xe3e61df0b1e37b0e,0xe34b0e34b0e3221,0xe382e3861df0e32b,0x9c2e54b5520e37b0,0x7b5582e5352e30e5,0xe4b1e81e31e4b0e5,0x383e31e7b1e81e31,0xe1632df0e2b1e81e,0x3cb2b2b3a2b2b30,0x2b360f2b302b4344,0xf1df2b2b0321f00e,0x2b32c2b2b3ef1dfd,0xb110b2b22115b2b,0xb2b1fd2b2b12582f,0x2b2b1ab2b10e34b2,0xb18b2b2182b2b16c,0x4452b2b5a2b522b2,0x2b512b12b3112b45,0x52c2b5e51df2b52b,0x13312b2b444b0e2b,0xe32b1a4ba4ba774b,0x42b42b42b42b32b0,0x3472c77b31313131,0x2b40032b002b2b26,0xb0e2b9d0e2b0e466,0x1b2b2b02b1e402bc,0x2b2b02b002b2b62b,0x445b0e2b6b0e2b66,0x22b82f0b440b2b22,0xb44b2b2b4fd2b2b4,0x961df434342b42b2,0x2b2b48b2b2482b2b,0x2b1e41e2b8c2b2b2,0xb82e2b42b42b2b44,0x8c42b441e2b6b2b2,0xb2b1e41e6b1e848c,0x48442b42b80e2b42,0x42df221e86b46b48,0x2323232323982dfa,0xfb5123232232230b,0x21582f182f515fb1,0x221d61df5153af12,0x774b1331a444b221,0x1e2474eb13311e2a,0xe254f3e231313131,0xb5e202dc00e20b7,0x2f6c0bfbfb0bfbfb,0xb6c3af0b6c82f0b8,0x85efb6e2661df6c0,0x6cf261df1e281efb,0x6c361df8e51df2af,0xc461df81e2822f6c,0xcb30e15e2822f6c6,0xc2dfab9bcb4ba3aa,0x302b434403d03dfc,0xb0300ab7ab3f6fab,0xab38d2df7d2dfaba,0xa5aa5ab7bab3ab7b,0x259cf8cf0b9b214b,0x3112b454450b12ab,0x1dfab57ab51ab1ab,0xa4b17bab5abab526,0x1fb50f4bafd7cffd,0x338c1a4b444b4bfd,0xe3a4ba4ba774b18c,0x876c16c7812b2b10,0xa61df8b761dfab21,0x10e32b322ab7b8b1,0x13149b47b4749b2b,0xb882b7ab77b31313,0x32bcb882bfc882,0x882832b723df0e8,0x802bdb2bdb2b02b0,0x68802b008862b1b8,0x82b6b882b6b882b6,0xcf80b822b882b02f,0xb9c2b2b0b82822ba,0xe82beb2e82b2b82,0xb6b82b361df0e82b,0xb2b9b884b8fd2e82,0x881e6b1e81eeb9b2,0x2bf51df83830e86c,0xb2b9b20e88b8280e,0x2b6b2b2b0e80e2b9,0x86b881e6b1e82b6b,0x3eb883a8830e10e,0x1b8392f0e8084344,0x883668803dc08863,0x445885a856b8836b,0x10b1250b82121845,0x850e8518183113af,0x4b8856b85461df0e,0x331814b8fd881a44,0x42b481a4ba4b1e81,0x484813312b1d51df,0x8210e36c8146b47b,0x131338183328818b,0x4b0e35330e86b883,0x1e3db433034b0e3,0x30b0e3002e3603df,0xf01e3373df0e320e,0x873df773df330311,0xe54b555b0e37b0e3,0xe32323352e30e542,0x56cf2e5161df30b2,0xb2e32b442b0e57b5,0x5e4bfd34b2e3fb34,0xb42b42b32b3e32b3,0xe36c0e389e342b42,0xb221e7b337b0e320,0x2282f2200e201e2f,0xb0efb44fbfb7e20b,0xb4fbfb4fbfb0bfb0,0x249c49c1e44e21ef,0x82f0b40b071df41e,0x82f0b9c0b271df9c,0xfb0afe29c49c43e2,0xff71dfc71df1e29e,0xdfd71dfa71df871d,0x1e2b71df4a0df4a0,0xf4a0df4a0dfe71df,0x51b8850e15e2971d,0xb686084544051b88,0xc080e611851b5110,0x1b8851b8851e606d,0x1218454458851b85,0xe61155116161862,0xa44eb8851b852e68,0xe6155161fb6fd661,0x1df62b661a6ba6b1,0x6b46b1e615516108,0x6618b6210e66c614,0x6b6651510e616562,0xd0e020e00b0e00e6,0xf3e011f2e0cb0e07,0xe01b51b520e05a3d,0xe01b51b51e053351,0x4bfc4b1e04b334b1,0xb37e037b37bde07b,0xe050e050e0633e0d,0xc2e032e04b0e04b0,0x37b0e07b0e062e0d,0xb0e34b0e350e350e,0xe3037e0db030e04,0x1e31e01e57b0e37b,0x1e34b31e01e51e0,0xe036e033e01e4b1e,0xdb0e303031e01e32,0x20e350e320e30303,0xe3ab334b0e34b0e3,0x1df7b1e36b0e30d3,0x350e350e3221e3cb,0xdb433034b0e34b0e,0xdf3303004e3001e3,0xe35e5433d81dfc81,0x1e34b34b444b5e51,0x4eb4eb35b2e37e4b,0xb5b7b7e3445b445b,0x832dfdbccf45b7b7,0xbdb3cb404cb05050,0x1db151db14042e0d,0xdb1db1db101001db,0x81df00513314b5a5,0xb1cb33cb17b55d52,0x313101a4ba4ba004,0x82df0e50a8f07b31,0x34553250b30b523a,0x55345535530e1455,0x55410e3255345234,0x1551054155015541,0x7e54155415501054,0x3411e45e5350e351,0x11a4ba4ba774b153,0x153131315e414153,0x2df6c3e079c77b34,0x20e00b0e0663e0b8,0x11f2e0fb0e05c0e0,0xe0bc0e062e0dc2e0,0xcfc13f4b0c0e020,0x353540c5e04b7cfc,0xfa80df7b0c05042d,0x7c57b5de3f0c491d,0x52af5fcf551e07c5,0xaf2d52ddcf52e050,0x7c01f5501f7c1e05,0x5d7c13f7c1e07c0,0x1e0ecf8e0281df3e,0x47b02051e059c59c,0x245b07b05c82df7b,0x7b7b5250b50b5252,0x5ab7b7bfb7b7b55c,0x7b7b51d7b1b55b5b,0x7b25b7b57b7b251b,0x7b5bfc7b4b5b5d7b,0x5b45b45b05b4b7b,0x7b7b5b47b353545b,0xc57c1e56af7b05b0,0xd52d5d2e52c55b57,0x7c7b557b7b555af2,0x7b7b55cc7bcc5b5b,0x5b7b7b5b6d7c6d7c,0x5b00f7b0e5b57b7b,0x55b57b57b2e5b00f,0xdf0e55b7b7b5b57b,0x553250b30b5238b2,0x345535530e145534,0x510e325534523455,0x55145014b551fc5,0xd5519c5010551551,0x510e3535e57b5515,0xa774b1533411e46e,0x5e41415311a4ba4b,0x79c77b31313131,0x40e044e052e00b5,0xe50e020e048e052e,0x1e3555e04b0e5fc0,0x57b0e55d0e55e055,0xe051e353e00e5fc5,0x1e05533451e01e51,0x59e053e07b4bfc4b,0x23e09b2df57e0353,0xfd0e020e00b0e02,0xe08b8e052e0fb0e,0xe04b0e5fc0e50e02,0xd0e5050553530e55,0x3e51e01e57b0e55,0x1e58c51e05d3e53e,0x53e02c8c7c2c1e0,0xf0e502051e01e59e,0xb52522550505ab2d,0xfb0e5ac0e5250b50,0x52580e56c3e5ab55,0xe535ffc4e520e57b,0x1e500e54505cb4b1,0xe54af0e535691df3,0xe57b55981df50500,0xb2b9b1e57b55dcfe,0xc8c7c8c1e58c59b2,0xb52b2e55b7b7b5b7,0x52b5b2b5b2b9b2b9,0x56e05b7b7b5b5e,0xe052e040e040e025,0xe5fc550e040e048,0x544e51e051e353e0,0x5e0551e3555e040e,0x533451e040e540e5,0x53e07b4bfc4b1e05,0x20e0cbae035359e0,0x1e014b5a55e0db00,0x17b55d51e013311,0x4b1e01cb33cb111e,0x10010101db01a4ba,0xe044e03131010100,0x4000e140e040e040,0xa540e048e040011f,0x55191df4511e04b5,0x55d5ecf2e0133141,0x1414b4fc4411e07b,0x1a4ba4b1e01eb334,0x15e01010011012e0,0x441591df441030e0,0x1e0313130010e07b,0x7b3253b345230b8f,0x93df0e40e144a344,0x4234473447b34435,0x145454b5a5247b34,0x1df455791df45d45,0x7b59c57513314187,0x435f4fc4411e45b5,0x4b17b334141cb44b,0x100e401a4ba4ba77,0x414415e414143114,0xe31310e39c40104,0x40e077b75b33417b,0x42e040e040e020e0,0x51e04ae06a3df400,0xd40e53351e04b5fc,0xe05b57b51e044555,0x35f4fc1e47b33441,0xc7b4b1e044cb44b4,0xfe043e07b5b4bf,0x343341e033443344,0x221e30b0b1e3ce03,0x3f6f334b0e34b0e3,0xe303030b0e30301e,0xb0e31b0e31d0e320,0xe542e54b5520e37,0xb55fcf2e5353e353,0x2e34b34b444b0e57,0x360f2e36e4b2e34b,0x4ebdb34300e30303,0x337b8e347b47b4eb,0xe37b0e30303091df,0xe03b0e01e7b337b0,0x2e0c0f0e0ac0e020,0x23e00a3df7b3e05b,0x2c5d2c20e07b8e02,0x5d7b55b1e7b1e05d,0x7b7b5b1e07b5b57b,0xb5b1e7bcc7b1e05b,0x1e07b5b4b7bfc7b4,0xde07b3e05b7b7b5b,0xb1e035b47b37b45b,0x7b5e07b05b7b7b5,0xe0cb0e020e00b2e,0x6a3df8e0db2e0cb,0x53351e04b5cb520e,0x3cb41e07b55d51e0,0x7b4bcb4b1e04cb3,0x44e034349e0db3e,0x42e040e040e040e,0x1e04b5fc524004ee,0x4557b57b51e05335,0x47b33441e07b4554,0x47b7b4bfc7b4b1e0,0x4fe043e07b2e44b,0xe033443344334334,0x7cfb5250b50b525c,0x5ab5d5dfb7c5c55c,0x5dbb5bb5d1b52c2c,0x20527b9597b251b,0x242c00b050b0b42d,0xb552c52c57c57c52,0x57b552d52d557b57,0xf7ccd2c2c7c2e7b5,0xf7cc3f7c7c5d55e5,0x4b2c7b7c5d7b1d0d,0x5d5dfc2c4b7cfc2d,0xb2ccd2ccd5d0e2c5,0x2c42c02c7b2c2c7,0xc57b57b55d55d42c,0xb5d5d7b3542d3542,0x2ce3f2d02d5d2c7,0x4b0e320e350e30e5,0x3bb3e307f334b0e3,0xcb3df91e3f63df0e,0x3db0e30303221e3,0x36e52e35e520e303,0xe34b34b444b52e35,0x2e34b2e34b37e4b1,0x47b447b4eb4eb3bd,0xe3db34300e303034,0x391df31e7b4e37b3,0xe020e034300e303,0xdb3e0cb0e07d0e02,0x20e028e0953df0e0,0xe01e21e01e21e02e,0x1e041cfc404d0df1,0x28e0891df2e01e2,0xe040e044e01e21e,0x11db6000e140e04,0x1b840e048e011004,0xf62a1df6611e01b8,0xb862e0144161081d,0xc6fc661041e01b81,0xaeba6b1e01441611,0x11001161010e0101,0xa1df661060e017e0,0x60010e0d91df6615,0xe00b1e061e04141,0xdb3e0cb0e07d0e02,0xe07a3df8e0dc0e0,0x1df41e01cfcfc1c2,0xf91df2e04d51df3a,0x1df46f4a1df1a1df,0x1cfc406d0df1e00a,0xf2e0fc1cfc1c1e04,0xdf46a1df4be0e91d,0xb0b230abf1e0c91,0xcb4cb3cb4cb32503,0x4630b0b304232403,0x4f38a3df42364030,0xb50bcb5cb0b5248,0x50b50b0b30b350b5,0xb4db44db0b50b50b,0x3bcb4bcb4b4cb33c,0xdbdb43db343b4bcb,0x3434344db43b4db4,0x320e33bbbf9c3b34,0x50e3030360e3dc0e,0xe34b0e34b0e320e3,0x6b2e39b1df0e35b0,0x3221e3db1df7b1e3,0xb0e34b0e350e350e,0xdc04e300e39c3034,0x51e35e5733663303,0xe4b774b1e31e4b5e,0x9c7b7b6b776b1e34,0x7b7b3e36b3e30e7b,0xbd1df0e5223577b7,0xb50b52522556535,0x4500cb0e5fd0e525,0xe58b5254552e055,0x554b0e59d0e50e02,0xc05060e53530e51b,0xb0e56b0e5665500d,0x505055000e57c557,0x81e504402e5004e,0x4042e050501e6b80,0x2e08081e5050e055,0x7cb32b50af3752b3,0xe12e043440077a37,0xb75177b2f3775b30,0x34b7719d77155711,0x771670100610010e,0x4b5a57b771da1df,0xb55d570051331054,0x7138d3104b444b07,0x3301a4ba4b7007,0x3101100114042e03,0xf7b77b2234070731,0x7b227467b37ba32d,0xe7b27b3b7b3b7b2,0x2e01e400cb0e7bac,0xb7b5422e7b27b0e4,0x9d7b7b4b457b1b41,0xc7b443f4b0e7b49d,0xc07b064743434749,0x1e6b0e0667b7b00d,0x6b006b47b7b40440,0x6b47b7b404401e7b,0x400e7b6d7b7b6b00,0xe0447b007b43e040,0x7b00e7b47b7b4040,0xe06030942df073e0,0x1b1b5250b50b5251,0x501b9e0cb1b1b5fc,0x1b0021b1b5ec1b2,0xe033e04b0e09d0e,0xb51b57b0e0ec8e07,0x51b51e01e5052e01,0xe0eb55eb07c1e01b,0xe01bae06bebec6b1,0x54f0e51e05eb56b2,0x537553250b30b523,0xe15537553455375,0x155710e325537523,0x6155105715501557,0x17e5715571650105,0x31a444b5e5350e35,0x1331a4ba4b877813,0x1153114eb47b4748,0xb223578783715317,0x1b61b35e82df1b71,0x1b5250b50b525227,0x1b1b5fb1b1b55c1b,0xb1b5c72df1b1b55b,0xb1b57b1b251b1b87,0x1b4b0e1b9d3e1b21,0x53571b00e1b9c1b0,0xe56801b01b6871b3,0xb2e51b51b51b51b1,0x7b551b1b551b8581,0xb87b557b6d7c6d7c,0xb1b87b552e7b81b1,0x7b1b1b51b81e7b81,0xe01b81b857b57b1b,0x51e06030392df052,0xe5fc0e5250b50b52,0xe58b525059e0cb0,0xe04b0e09d0e05002,0x7b0e06b8e050e033,0xe51e01e52e0501e5,0xe01e6b1e01e51e01,0x6f0e51e01e52e05a,0x37553250b30b5231,0xe155375534553755,0xd5510e3255375230,0x105519c5014b5519,0x16b5516501056155,0x6e510e3535e57b55,0xba4b1e81331a444b,0x46b47b48481331a4,0x661e831318115311,0x66366335622330b5,0x6376632b66376637,0x50e3266376230e65,0xe51b5051b0e51b0e,0x600e65500e35500,0x36e51b0e51b0e566,0xc4b7c4b1e53e651e,0x7b4b6b4b1e653357,0x67b6b6b7b1e65335,0x2351e63535656636,0x2556535bb2df0e52,0xac0e5250b50b5252,0x2df0e52b0e5fb0e5,0x520e57b52582e59a,0x543f4b1e59d9d4e,0x357af31e500e59c5,0x65050565ca1df0e5,0xc1e57b558ee51b55,0x1e51e7b1e81e51e7,0xe81e583e51e7b1e8,0x3256650e63366331,0x3766376637663766,0x637663cb2df0e656,0x3e651e36e50e33b6,0xe5750570e574e5,0x660600e655330355,0x7c4b7c4b70e570e5,0x57b4b6b4b1e65335,0x667b6b6b7b1e6533,0x5ab31e6353565663,0x77a377cb3751af37,0x7ab30e18e021f070,0xb0014b5a57753f37,0xe01aa1df0508af01,0x17b55d51e013312,0xe0143f04b09d09d0,0x4b1e018d337104b2,0x10e017010e0a4ba,0xb1dfea1df0e010e,0x300ba1df7b0e01,0x313101100116e01,0x637663766376631e,0x1e06034e0db06076,0x1b51b57663766306,0xe053353e0501b0e0,0x4b09d0e01b51b51,0x8d4b1e0733704b3e,0xf8e070e033e07b4b,0x6be03007b0e0fa1d,0xb7b27b1e037372e0,0x7bfc0e7b27b3b7b3,0x30a23df072e0cb0e,0x22e7b27b07bde060,0x7b3e0501b0e01e6b,0xb09d0e01e7b1e01e,0x1e7b1e01e7b3e04,0xb7e07b7e070e033e,0x1e01e7b2e07b2e07,0x66376632b6637663,0x30e66e0663360307,0x5401b51b57663766,0x653351b75574550,0x4b444b01b51b560,0x643349d774744b7,0x3300e37b4b8d4b60,0x1e0404060e060430,0x747b7661e0667433,0x434040e06674a7f7,0x5250b50b52506063,0x400cb1b1b55c1b1b,0xb0b7461b3500454,0x533df1b71b60b35,0x1b1b5ec1b250e40e,0x501b8a0df51b1b52,0x559c51b552e0550,0x7c447c01b51b580,0x549d1b1b41b44b1b,0xe56becec6b800845,0x535744042e040500,0xb47b1b641e068743,0x4040e0441b4ec1b1,0x63cb2df630808545,0xdc6321e636363636,0x1b51b5663843df63,0x1b5133116611b545,0x13311661a444b1b5,0x7b13311661a4ba4b,0x31316161dc614eb4,0x3777b3253b33b523,0x52f2e743447b377a,0x5277b377230e1773,0xf71b7516b5454b5a,0x3171971df7553b1d,0x444b7b57b5757513,0x43f74b79d79d771a,0x1a4ba4b1e7133171,0x4747133171049c40,0x701076177147b47b,0x17b3371173110e36,0x326633b6231e7337,0x3766376637663766,0x622330e652f76676,0xb51b51b51b566337,0xe677551b70e53351,0x79c4b9c4b1b51b51,0xb1e6774b79d1e733,0x9c70773377b4b7b4,0x733771e7b1e67707,0x3373376766366037,0xe33e60e3660600e6,0x34b0e3221e30b0b1,0x2df0e360f0e34b0e,0xe360e3030323e3df,0x520e37b0e31b3320,0x3e3530e51b2e51b5,0x4b0e51b551b2e535,0x87784b2e34b2e31e,0x89c300e302e31e4b,0xb1e31b6e31e7b877,0xe3dc03303660e37,0xe37878337b0e37b,0x4b0e34b0e350e35,0x3df03033db4330,0x3433dc0e360e38e0,0x5501e55b0e37b0e,0x402e500552e352e3,0xe343f34b34b2e304,0x2e4b004b9d34b2,0xe04042e0370e3003,0xe0663e3030e0330,0x337b0e37b0e3dc03,0x637663766307b07b,0x6376637663766376,0x6336633843df0e67,0x1b51b51b5276670e,0x1b51b51e653351b5,0xc4b9c4b1b7557755,0x7b4b7b4b1e673379,0xb1e673377b2e74b7,0x63667b700e7071e7,0x3770377337337676,0xb5250e300e606e63,0x1b55c1b1b5250b50,0x1b1b52c1b1b5fb1b,0x51b1b8bb1b5ef2df,0x71b223521b9591b2,0xb52271b60b350b0b,0xb51b551b51b51b51,0x2e1b557b55858557,0x7c557c90f7c90f7c,0x1b7b6b6b7b81b1b8,0xb85d555d6b2e1b4b,0xb01b7b6b6b7b81b1,0x1b1b51b86b1b00e1,0xb3571b57b57b1b5d,0x801b681b81b83571,0x7b3b6b27b0e501b6,0xc7bac9ccb7b26b3b,0xe42e01e400cb9ca,0xc37b27b97b97b27b,0x9c79c6434db47469,0x440ec6bec6bd63df,0xb7b6b006b47b7b40,0xbec541b456b7b6b6,0xb47b7b409c446d01,0xbb8a0dfbb7b6b006,0xb49d44b9c8a0df7b,0x7b3e040409d9c4,0x4040e0447b7b47b4,0x47434749c7b49c7b,0xe0640066b06b07b3,0xe34b0e320e350e32,0xff2df0e3bd0e34b0,0x3db3df91e3e0f2e3,0x60e3030320e3221e,0x3536e52e35e520e3,0x4b774b1e31e4b52e,0x76b1e34b2e34b34e,0x3030e7b9c7b7b6b7,0x37b33bb3e39c300e,0xe303636377b77b4e,0x7d0e65e2373dc300,0xe600e6db606cb0e6,0x6fe203e264f0e600,0xdac7ac9cac5d0df0,0xc9c71e2664f1e678,0xf1e61e2664f1e679,0x3542df0e5b7e2664,0xaa5b32b55b32c52b,0x305b434403cb4ba3,0x321f05b75b3bd5b,0xe1af1df9f1df5b5b,0xca4b1253b13b5b21,0x1ab5b10e34ba5b1a,0xb22116b75b10d75b,0x5a525be2f5b115b5,0x2c57513315b5454b,0x1a4b444b4b5b55b5,0xaa4baa4ba774b133,0x5b4745b35b0e35b1,0x15b3113131445b44,0xb5b263475b75b5b1,0xb5b665b40035b005,0xe5b2b5b1b5b1b5b2,0xb1e405bcb0e5b9d0,0x5b5b65bbd5b5b05,0x5b21e4665b5b05b0,0x4ac5b4b425b3b43b,0x345b45b5b44b5b5b,0x246b5b5bab1df434,0x5b1e6b25b5b45b5b,0x5b1e6b46b6b45b44,0x1e6b4cccc45b442e,0xb5b1e40e5bcc5b5b,0xe45b445b6b0e5b45,0x5b445b5b446b46b0,0xb3ab5ab3ab5ab32e,0x2dfababcb4ba3aac,0x5b434403b23dfdc,0x300ab7ab307fab3,0xe14d2df3d2dfabab,0xbe6f3bab214b5a50,0x31eb5453b12ab253,0x4b15b5ab5ab57513,0x1df4baac0c1dfaca,0x4b444b4bac14bf5b,0x4ba774b1cc33cc1a,0xb15b5b10e3aa4baa,0xdfab216b70d10d76,0xb5bab1eb1dfab7b1,0xb1338b1df35b322a,0x31445b445b474eb5,0xab75bab11ab31131,0xb86b1b5b1b6b85b7,0xbcb6b6b5bfc6bcb5,0x35b923df0e6b0035,0xdb5b05b006b6b26b,0x5be0f6b6b05bdb5b,0x666b6b05b006b6b6,0x6b26b3b6b24e6b5b,0x6b5b8e6b5b5b6b3b,0x4b6bac6b4b6b5b6b,0x6b2eeb5b5beb6b6b,0xe6b5b6b02f6b5b1e,0x1df6b36b30e6b0d0,0xfb1df0e6b21e5b6b,0xeb5beb226b5b6b6b,0x5b9c1e5b0e6b0e5b,0x6beb1e6b5b2e6b5b,0x1b31b5835b1e6b5b,0x403eb4ba3aa6b385,0x6b3e0f0e6b06b434,0xb6b03dc06b763e0f,0x6b5454b5a50e1666,0x513313b1253b6b21,0x4b7b56b56b6b56b7,0x16b14baaca4b1a44,0xaa4baa4ba774b133,0x15b1c91df45b46b1,0x446b447b4746b133,0xb16b6b210e30d6b1,0x311336b16b3327b6,0xe370e6b77b6b116b,0x4b0e34b0e350e350,0xaf2df01e3db43303,0xe320e3db0e3002e3,0x30311f01e3a63df0,0xe5433f43dfe43df3,0xb444b6e52e322e35,0x34b2e34bf34b2e34,0x38b1df35b37e4bac,0xb445b45b45b35b2e,0xd0e36b35bae3445,0xb33a9f5b1e3221e3,0x201e2890df3e21e5,0xfe2e2f5e2bd2200e,0xace2f44890dfcc02,0xccac9caccc4ccac4,0x9c49c1e4acac4ac4,0xbb1df49c49c40e24,0xb5239c449c4e2f44,0x4cb3cb4cb3250b30,0x3dbdb304232403cb,0x36a3df4236403046,0x35db5454b5cb5240,0xb55d54c1df59c553,0xb4cb33cb4db44db7,0xb4bcbcb4bcb4bcb4,0xdb4dbdb43db34cb7,0xe8f3434344db4db4,0x7ba31df9c7b3d7f4,0xb1ea6b7b881e1b88,0x66b606b1e407beb6,0x116b7be0f7b11e0f,0xe11e606dc06b0e6,0x3b6211b4481b81b8,0xe66b66181b16126,0x661a44eb1b881b88,0x7b1e61aa161cc6ac,0x91df65b661aa6baa,0x6b447b1e6144161d,0x6b622110e60d6144,0x7b110e6167b0e611,0x50e02e66b0e67b11,0x421250e4eb445a44,0x561442425e63df0e,0xdc040651545451,0x856b4456b4456644,0x4250804400885f1f,0x50b424250d1df40b,0x858588080554545,0x550e4cb4fd0e4044,0x40044001e6b80084,0xe50e04042e040504,0x50e05020e48b4240,0xfb220886b0854545,0xf22fd3df2e20b2e2,0xe3df1e3df4e20e3d,0xfb4554fb44fb3e22,0x5541e23efb0bfb0b,0x9c49c400b0b060f4,0xfc1df1e254544e24,0x882b0e05e20b9c0b,0x5e00b0801b882b1b,0x66e01b882b1b882b,0x2b1b882b1b882b60,0x2b7e082e0882b1b8,0x82b6063e0882b1b8,0x1c3e0fb04d0e082b,0x3e01e6b1e0fc1cfc,0x20e08b3e04d0e05,0xe1061e01e6b01fe,0xb0ab0cb1ca5aacb5,0x11ab5f6f5115e00,0x50eab5ec2df0ab6e,0x11c1ca5aa1c50eab,0x6e0101aaf0ab0010,0x5e011ab53d1df511,0xfd0010eab50eab5,0x107c2e01fb0fb0fd,0xa1ca1c1e011c551c,0x10e010e012b010e0,0x220e011d1df8b0e0,0x15101016e0100500,0xf0aaf01caa1c1e05,0x1ab3d1df11e08e3d,0xd0011eab2d1df2e0,0xe01fb0fb0ad1df0f,0x1e011caa1c1050f2,0x182f010e0a1ca1c,0xf8d1df0e010e010e,0xd1df00220e019d1d,0xd1df101016e01005,0xe202201e21e0ab14,0xefb0fbfb03e20202,0x82f082f01e2fb002,0x1df007d1df2022e0,0xb0acbacb0202e2aa,0xbaacb10cb1e07d0c,0xaf001acbacb1e01c,0xe01fb0fb05e1df0c,0xf1e0150ffd1df12,0xe0ed1df50f0e1df5,0xe010e010e01cb010,0xf0e014e1df3e1df0,0x100cb00cd1dfdd1d,0xb1df1baf101016e0,0xe120e10b0e11e05,0x21e10b0b1e100e12,0x73e1511a0e1a0e12,0x20e1d42df0e170e1,0x1e1a0e1a0e160f11,0x3e11f1df01e1db4,0xb0e1a02df0e170e1,0x512b2e14545a5a55,0xe11e4a44c54c5757,0x15e4142e11ea1e71,0xca1f4c6612b1e75e,0xf4cdb6c12b192df6,0xb0ba1f2b22b66a1,0xcfb2b22a1f2b0b2b,0xa1f2bfb8c5c2b5c8,0xdc021f062b0e011f,0xbbc2c22b66a1f700,0xa8dcb4c0e022cbc2,0x42b42b00cb8ca4c,0xf4cff1dfbe1df170,0xf44f5b4c0e2b170a,0xc2b5b2cf3f4cb02d,0xf4c2b02b2b04c2b4,0x2b2b7e51df2bde1d,0xc2b4ceaf2b02b0e0,0xa1f2b2b5bf0daf4,0x8d8c008c8c78c8d7,0xa1f2b002c8c8d2c,0x21f00a1f0281df0,0x1f00ae1df72b02b0,0x1f02c2c7ce1df772,0x292df0e5b2212b02,0x22b225b5bdb5b12b,0xb5b2b22b0b2b0b2b,0xe5b2bfb5b5b2b5c5,0xb5b2b1d5b1b2bab1,0x5b5b2b5b5b22b1b5,0xba5ba0e5b2c5b5b2,0xb05b42b42b05bcb5,0x5b10e5b002df5b15,0xc1e2bfaf5b05b00e,0xb4c2b7b2e2b4c2b4,0x2b2bdaf4c2b4c2c2,0x2bcc5b5b2b2b5b5b,0x8ccc7b7b8c5b5b2b,0xe5b2b3e5bcc8ccc,0x5b2b5b2b5b2b5b7b,0x7b5a0df7bfe1df2b,0x1c2df0e120e15e5b,0xdf0b1e100e10b0e1,0xa0e1a0e1221e1592,0x8b0e180e173e1511,0xa0e1a0e12b1120e1,0x17e1df01e1db41e1,0xb0e12c0e170e103e,0xe12b145452b52b55,0x4a42b52b52b52b52,0x142e11ea1e71e11e,0xe2b22151e75e15e4,0x2b5db2b12b4c2df0,0xb1a2df0b2b2b2522,0x2bfd0e2b222b50b2,0x1e062b0e00e5fb0e,0x20e2b8b2b22b62b,0xcb2b2b5a2b2b50e,0x402df515004542b0,0xb2b521f2b2b152b5,0x2b52b55b2b2b52c2,0x52b52f1df55052b0,0x52b2b52b2b0e02b0,0x755700e2b8c02c2b,0x55001e2c8c008c,0x75750072b02b2e05,0xf0e2b221502c02c5,0x222b5db2b12b5c2d,0xe2b250b2b0b2b25,0xb2b2b0e5fb0e2bac,0xb22b80e2b6c0e2ba,0x2b52b2b520e2b5b2,0xbcb0e2b5fa0dfa0e,0x2b2b45db42b2b05c,0xb5502df5156e1df0,0x1df2b0502b2b5152,0xb52b52b55b2b2bee,0xaf2b52b2b2e52b52,0x2b8c1e2b55b2b2be,0x2b1e5b2e8c558c1e,0x5d2f5e2b52b0e52b,0x1e5b55b55b5ca0df,0xe1a0e180e11b0e1,0xe1dc0e160e1411a,0x661e1dc04e100e10,0x1ea6b0e1543df0e1,0x12b1302df0e10440,0xfd2fae1df707073e,0xe4a0fe1df75f8f1d,0x70e1a1e1a1a0e100,0x101db140e11ea700,0x4042e0104e1e91df,0xb0e1c02df0e172e1,0xb31df77075e10115,0xe1a0e120e13b0e10,0x53df0e120e1411a0,0xe173e100e1db0e19,0x21e1253df5b1e170,0x2df12c0e11e41ea2,0xe73e1a71df12b1e0,0xf1a0e11e4a41e5b1,0xa1e73e1cb1a1fa0d,0x91df101db140e11e,0xe103e15e4144e18,0x1e71e15b3e15b117,0x250b0b110b2b2211,0x10e34ba5c15ca4b1,0xc03df60f4cf6f60f,0xb71d11d71b1d03df,0x7b60f1b83df2c211,0x12b454454ba5aa52,0x72f1df52e12b312b,0xf02df4c5de1df4c5,0x1a4b444b4b7b47f5,0x4baacb3a3cb4b133,0xe360f1a4ba4ba77,0x4eb4403430eb360f,0x1312b2b34eb47b47,0x3202df102df31313,0xb0bf35b7b0af3070,0x277b9f77b5b39bf7,0xc5b5b725b3b73b5b,0xe00e5bc0f5b5b7a,0xb171a3df0e5b2217,0x671e067225b5bdb5,0x1e2c25b5b75b5b27,0x2b5b77b7b705b5b0,0x2c5b5b2b5b2c5b,0xb700e5bcc01e5b2c,0xa5bcb5ba0e5b77b7,0x5b5b001e5b8d008d,0xe045b0045b007b00,0x7902df5b175b05b2,0xe5b75b770075b5b1,0x22b000e5b2e021f0,0x2c2b0b2b0b0b2c2b,0x2c5c2b5c2cfb2b22,0x2c1b2bab1e2c2bfb,0x95b22b1b2cbb2bbb,0xb2c4c2212b25b92b,0x222c4c0b0b12b0b0,0xdf4c2e2b4c2b4c2b,0xc2b4c2b4c2c2bf02,0xc2e5b2b2b5b2b2b4,0x5d8c2c2c2b2be5f2,0xbe5f8ce5f8ce5f8c,0x4ca4ccb2c5b2c2c5,0xd0e2c2b2c2ca2ccb,0xb5b2b5b2b2c2b2c5,0x1df42b04c42b04c2,0xc2c5b5d4c0df5d8f,0x2c14c0bf4c12c5b2,0x4c2c2c5b2c2c5b2c,0xc210e2b02cf3f4c0,0xc1aca4b1253b13b2,0xbd107fbd10e34baa,0x2211823df7bb1bb7,0xbd20f25bbd91195b,0x54b5a5b23dfc23df,0xce1df5751331eb54,0x2b30bf32b55b52c5,0x1a4b444b4b0f1df5,0xaa4baa4ba774b133,0xe3bd1aacb3a3cb4b,0x45b445b474eb3bd0,0x1131314403430eb4,0x20f70e5b35b3115b,0x2f303702df802df7,0xcb10e210e21e107b,0xb1db401cba7d17da,0x216701006100100d,0x2122102204e210e,0xeb1aa104402e20,0x2022e01004011e2a,0x840200e212217101,0xfcfccb4881b41b1b,0xe011f04d0cb1cfc4,0x4d4113df4d6b401f,0x4d0e01b81b86b6b,0xb862e0481b43e04d,0xc43e04d0a0e01b81,0xcfc6b1e041c1cfc1,0x4d7e04d0012e06b1,0x6b4eb405fe04d0e0,0xb10ba12df21061e0,0x7d17dacb12812df0,0x100db1db401cba,0xfd12df2166010061,0xeb2b12dfa4f19a3d,0xdfc12df10440ebaa,0x612df6021f061f51,0x401bf85f2bf912df,0x60061e1faae1f104,0x42e0100401aebaeb,0xf1f12df166106140,0xf31df621f066b1d,0xc5c4b424e0b2240b,0x360f40e34b4b5c45,0xb400b60f0bf6f41e,0x3b241b1b1d41d1d1,0xb12f1e0b23b3b43b,0xdf4e0b341e0b44e0,0x44b4b0b3b5e0b422,0xb3cb0b43345c4b4,0x1b4b5c1b12f0b0b3,0xb360f0b41e341e3b,0x41d41b0b30b30b30,0x434340b2b343b43b,0xd0b0b3522df0b343,0x33b0b0b33b0b0b34,0x64050461641e3b0b,0x240b40b424010465,0x45411e4fb0e4a0e4,0x20e4ec4241b44145,0x4cb0e49d0e41b44,0xe464040461e402e4,0x1b2b1b2b5b0e4ec0,0x1b2b82b82b42b6e4,0xbec6b87785e41b2b,0x2b78789e477e46be,0xb61b62b01b01b226,0xb0b2b0b2b22b0201,0x1b1b2b5c1b1b2b22,0x7b1b1b2b5b1b2bfb,0x1b1b8d72df1b1b2b,0x1b21b1b2b5b1b22b,0x42b01bcb0e1b9d3e,0x722df1b41b01b42b,0xb6801b01b6840e1b,0xb1b2e2b1b2b1b1e2,0xb2b1b82b81b2b1b2,0xb2b5b5b2b2b1b1b2,0x1b1b8cc8ccc8c5b2,0x2b1b82b5b2b2e5b8,0x2b5b2b5b1b5b1b1b,0x1b81b81e5b81b1b8,0x104646404042164,0xe4a0e4240b40b424,0x84414545411e4fb0,0xe42b4420e48b424,0xe4db0e404cb0e49d,0xe464040461e4001,0x2b2e41e2b5b0e46b,0xe6b1e85e45e2b2e4,0x2262b1e89e487e41,0x202b62b62b02b02b,0xb22b0b2b0b2b22b0,0x53e2bfb0e2bac0e2,0xb82b2baa2df2b52b,0xd4e2b20e2b5b2b22,0x2b02bcbcb1e2b9d9,0x2b002b2b42bdb42b,0x62b40e2b822df2b4,0xb1b2b2b62b02b02b,0x8c5e2b5b2b2b8ee2,0x2b87e2b1e5b1e81e,0xb4241e81e5b1e81e,0xe4eb0e4a0e420e43,0x104646404042161,0x45b4246b4412e414,0x2df41b4e41e6b20e,0x6b3e4b71df42b492,0x9d49d4e41e5b6b77,0xb6b776b3e4cb4cb4,0xe40404db0e4041e5,0x5b4464040465e479,0x4475b75b1e45b3e4,0x422b0b0b440b2b22,0x1b44b1b1b45c1b1b,0x4103df434341b41d,0x1b63640301b61b6,0xb4ec1b241b1b801b,0xb12f2b1b1b2b21b1,0x2b2b42b42b1e42b1,0xb2b1b82b81b2b2e4,0x48c448c1bec2b1b1,0x9d2e1bcb1b48c90f,0xe46b8cec6b81b1b8,0xb41b84401b4401b1,0x2b42c46b1b60f1b1,0xb686b4ec4841b40e,0xc0e1b5b1b6801b01,0x2b22b1b81b81b1be,0xc1b1b2b22b0b2b0b,0xbbb1b2bfb1b1b2b5,0x3df1b1b2b5d1b1b2,0x92b91b22b1b1b820,0x2b00b01b2262b21b,0xb2b1b2b0201b60b6,0xb1b6b2b1b1b2e2b1,0xb2b2b5b2b2b82b82,0x90f8c2c2b2b2c2e1,0xb6b5b81b1b890f8c,0xb2c6b2e1bcb1b5b6,0x2c1b1b2b1b82b2c2,0x42b01b2b5b2b5b1b,0x6b5b81b1b842b01b,0x6b1b40e1b41b5b6b,0x1b6801b681b81b8,0x26b3b43b6b240e2b,0xb44bccac4accc4b4,0x303df43434bd4bbb,0x5b9495b24e0fbd6b,0xf6364030bb6bd642,0xc6bec6b0623df020,0xe6b46bec42c446be,0xbbb2b6b5b6b6b5b1,0x4cc44cc1bec2b6b1,0x5b6bbbbb6b4ccf1f,0xcbccb0f5bbbb0fbb,0x1e49db0fcbbb9dbb,0x45bbbbdbbbb4bd6b,0xe40bb44020f445b4,0x3e5b445b446b4bb0,0xb66b0bb66b5b6b6b,0x60e020e0200e40b,0x23e060e068e060e,0xe01e21e01e20020e,0xc01fac01f1e01e21,0x1e06ce01e21e060a,0xe41b0e41e0201e2,0x433feb1e49da1e48,0x424073df0e42121e,0x406412e41461442,0x1e6b0e0664400dc,0x6b3e4243b424044,0x7b6b6b7b6b6b06b,0x6b3e4cb4ac0e4044,0xb7b6bf1f6b7b6b00,0x3e04040440044006,0x4247b440e06b0044,0x40221e4d22df6b4,0x4e200e6b07b5e40e,0xdf2e2bd3e2d1fb0f,0x2fe2523df5e2bf2,0xac6d47b7b4ac446d,0xacac7bac7b6dac9c,0x7b40bd49c49c1e4,0xbc22df0e27b47b44,0x253b43b2c259c7b7,0xe34b4bac4ac3c4b4,0xbbbd407f41e3bd40,0x2244313df9cbb4bb,0xfbd20f25bbd94499,0x2c5454b53c50c13d,0x55b595bc5bb55335,0x22df52b3032df32b,0xb43343c4b444b4be,0x5b9b0f94b3c4bbb4,0x4bcb3b0f3cb4bb0f,0x5b4bb49c41e34b0f,0x43bd20f4499bd944,0x44343474f3bd3db3,0x5b990e5b35b3445b,0xbb55f34d3f22dfbb,0xb5b881e1b880e44d,0x6b0cb6b6b5bfc6bc,0xb9c6b6b5b5e017f0,0xe06066e0eb6b6b5,0x3e0203b0e01b81b8,0x1b81b862e01b81b8,0xcfc1c3e04d04d0e0,0x5b6bfc6b5b1e0fc1,0xb5e04d0e07b3e06b,0x5b6b9c6b5b07fe06,0xe060e0200663e06b,0xe060e068e060e060,0xe01b81b80060e023,0x1b81b81e0781b81,0xd6b1e06078d8d71e,0xdf71e06ce06b01f8,0xa1c1eab1e06b7932,0x5c3df0042df01ca,0xdf2e01abd32df11e,0xf03b0011caa1cb32,0x2df12e012020242d,0xdf0ac0011e01abc3,0x1cd1df0890df0142,0x1caa1c10ab0df2e0,0xe010e01e2f014e01,0x1012e0100e32df2,0xcb5b0eab5b0eab5b,0xb3df0ab0cb1c1ea,0x11ab5b07f7b115e0,0x1c0e1ac2df0ab6e0,0x20203b03b0011caa,0xb5b1e017b7b12e01,0xac0ac001ab5b2ea,0x106d2e01dd1df0cc,0xaa1c5b1e011caa1c,0xe015b010e0aa1c1c,0x42dfab1e0110e010,0x1ae01007b1e0110,0xb5b11d32df7b1101,0x202e202205e25e0a,0xc02002e202203e20,0x90dfac890df0e2fa,0xe2f0ac00890dfac8,0xdf00f32df1e0e2f0,0xe018e3df0b00ba1,0x10e0cbcb0e017d7d,0x10e010e011c2df0,0xb220e01eb3df3b0e,0xb1e010b0b11e01e0,0xe01aa1050f1e01e0,0x1015e010011e3b1,0x7d0e00b3e03b13b1,0xe0273df3e0cb0e0,0xb20e03b3e03c2df,0x1e0b1e01e0b1e01e,0x3b1e0fc1cfc1c1e0,0xb3e01e3bde01e,0xb0e02b0e0373df2b,0xe02bce02b0012e02,0x3e0b20e0b20b2b0,0x1e0b1e03e0b00b2e,0xe0cb2b2b4fc2b2b4,0x22b2b43b2b2401f,0x3b1e041cfc402b1e,0x3e03b43b400fe01e,0xe012e0eb0e0a0e04,0x10613e0173df1b0,0x6b0e0ec8e010e0eb,0xb824082e01b81b8,0x81b2e0481b40b428,0x1b1b40eb1e01b81b,0x4ebeb41b4cb1bfc,0xb06fe06bebeb6b1e,0xe021b1b4ec1b2401,0xe01b1e06b4eb41b3,0x2b0e02b0e082f0b0,0xe01c2df2b002b9e0,0xb2e01e0b2b0e02b8,0xb0b20e0b24e0b00,0x51c02b1e01e0b1e0,0xc2b2b52b5cb2bfc5,0x53b0bfe01e3b1e0f,0x3b2b2b522b5e053b,0xcb0e0cb0e023e025,0x1c2df0e0373df3e0,0x2022e02e20e028e0,0xcb0db1e01e21e01e,0xe01e2de01e21e01e,0xb0e3bac0e3b23b21,0xdf3b35353b3b0e24,0x2df0e3bbb0e3b2c2,0x3e2fb3df23b0e26c,0x57b3df32b503b03b,0xc2df8c2df2b3b030,0xb7ceb05fe23b4e27,0xcebeb55ebeb7cebe,0xbeb0e202f22ecebb,0xb55ebfc7ccb5fc5c,0xe2bd222ceb2cebe,0xb5eb2b2c052b50eb,0x51bec6e2eb1e25e,0xe020e0eb220bc1b5,0xf3e0cb0e0fb0e020,0x28e00c2df0e0473d,0xe01e2021e02e20e0,0xe01efb0fb1e01e21,0x28e06e1df2e01e21,0xe020e024e01e21e0,0x573df3e0cb0e0fb0,0x20e028e0eb2df0e0,0x2e22e01e2021e02e,0x1e21e01efb0fb1e0,0x20e024e01e200fe0,0xdb3e0cb0e0fb0e0,0xe20e028e01c2df0e,0x1e21e01e2021e02,0xe21e04fbfb40fb1e,0x1e2be07e1df2e01,0x617d7d0e610b661e,0x10661db601cbcb0e,0x3df3b66210e654f6,0xe0b15e0b220e610c,0x44eb1e0b1e613af0,0x14411e3b1e61aa1a,0x3b1616143b43b1e6,0xe0bdb50b0b1e63b1,0x1150b0b150b0b10,0xb150b10b0b1150b0,0x150b0b150b0100b0,0xe522e0b20b50b0b,0xe5111e52e140e54,0xe0b20e5452540e54,0x511e45e0b52e0b17,0x55111e3b1b771b15,0xe3b515151515e411,0x50b0b5d3df0e0b1,0xb0b150b0b150b0b1,0x661150b150b0b150,0x150b0b10b0b1150b,0xe0b20e0b20b50b0b,0x570e57e0b52e0b17,0x1e51170e540e570e,0x44eb20e53b5252e1,0x5511e3b87781551a,0x1151143b43b47481,0xe1f6f111e3b51515,0xe120e100e1a0e1a0,0x1e1db41e100e10b0,0x2df0e170e103e100,0xb0e1a5a5ab0e17e,0x2e145451121210b1,0xe1ab5ab575751ab,0xe4a411fb1a127f1a,0x15111ea1e71a1e11,0xfe42df1e170e173e,0x42df141221e1f42d,0x1b42df3e15e41e1c,0xfc1b1b40e1b1e70e,0x1b51b0014cb1b1b4,0x400580b1b14f23df,0x76488404db4db40,0x1b1b4ec1b1b46804,0x8280b8281b81b86b,0xb881b1b841b4480b,0x81b81b81b881b88e,0x44eb1b8fb1ba1b1b,0xeb6b87784ebeb4eb,0x145851b140e76beb,0x421b1b8ec1b280e4,0x4744eb46b440e73e,0xb71b8ec786b4eb48,0xb0b150b0b160f0e0,0xb50e0b110b0b1150,0x150b0b150b1050b0,0xb0b150b0b150b0b,0x10b0b20e0b28e0b5,0x5fb51e45e0b52e0b,0xe3b1b771b1551a2e,0x1e5115e411552e11,0xe520e570e51b511,0x1e3b51515151253b,0x40e1a0e1a0e11b11,0xe120e160e100e1,0x1661e1dc04e120e1,0x51b51b56b0e1ec0e,0x121210b10b0e1454,0xb51b51b85785184e,0x7783e1a1a0e11e41,0x5e43e14140e11ea8,0x71120e1ec0e152e1,0x371b87780e1ec3e1,0x415501554155410e,0x105418b2df2e5105,0xe3517e5415541550,0x5e50b5230b325350,0x353fb5fb513311e4,0xba4ba774b27f5a55,0x42e153c42df141a4,0x1b5313131315535e,0xb23eb55325537553,0xfb0b0b120b279c77,0xb1db0b01cb0b0b1,0x60b0100b6122100b,0x8e20b2218e210e21,0x21b771b1551a44fb,0x511e24741b15511e,0x4ac0e4243e212151,0xe40e202e404cb0e,0x1c3df240e29c4040,0x414db4540b4143e2,0xe248e2db2df4540b,0xeb9ceb5e4f1f401f,0x2e4fb40e2f1f22ec,0x221e42e241e25e4a,0x41e2541454140e24,0x53b10e342272e41b,0x553b1553b1553b15,0xe21553b1553b1221,0x37e2320e321ce210,0x5337c1a444b0e232,0x3fb50e2a22a774b1,0xb1533b42df1a5535,0x353eb50e2422474e,0x3112115313ec1455,0xe17553531b53e232,0xf0b10b0b183f0b1,0x10b0b13e210b0b16,0x20b13b0b15d3df0b,0xb0b330b1331a444b,0xb133123b3b21b771,0x323b424741b0b330,0x30b30b3131313122,0x10e2123b3b230b32,0x1cb5fb1fb5cb10e2,0x56122105db1db50,0x1e218e210e216501,0xfb55fb1a44fb5e21,0x5152df11e2a77fb1,0xdf11e2474eb14af5,0x21221ca1df515252,0x12e212552df2013e,0xdb501cb5fb1fb5cb,0x6601056122105db1,0x552df2218e210e21,0x5fb1a44fb7e210e2,0x615511e267761fb5,0x21216615611e2674,0xbcb0e0bcb3e0b2e,0xf0b20b00e0bdb0b0,0xb60b20b00b373d,0xe0b3b0b20b60b00b,0x2e0bdb5e0bcb0b20,0xb2b2bdb6e0b161df,0xb1bcbcb1bcb55cbd,0xbdb2bdb2b55db1e3,0xb5eb51b2b3b2b3b2,0xdc20b221e3b53b53,0xdf20b2e29e0b00e2,0x203e2372dfbe2182,0x5cfb5cfb5cfb2e20,0x1bfbfb5cfb1b5cfb,0x5afc52df952df1e2,0x6f1d1da52df1bdaf,0xd1db52df1b1e21b0,0xe0db0605e21b06f1,0x64e01c0e6fc0e60,0xe60606c0e66c1e6,0x20e00b0e03b0e63b,0x2df3e0fb0e05c0e0,0xe020e0d52df0e0e6,0x1e0b20e03b2e0dc2,0xb6c1e0b0e00b00,0xf1e01e0b3b0b2e06,0x605c30f5c30f030,0xe067e064e01e3b1e,0x622f6c661e01e3b1,0x40e66c0e6a0e60b6,0xb7e66c661666c0e6,0xb02e0b20b3b0e63,0x6c6c75c6cfb7226c,0x606c6c7a1f6c07fb,0x3b26dc06c606222e,0xb0b6cbe0b22e3b2,0xf1e0b3b0b60b2e6,0xf2d5c30f75c9c5c3,0x2d71e3b66c1e6730,0x3e61e3b66c1e672d,0xb23b21e61e3b666c,0xb3b0b3b0b3b0b3b0,0x72df03fe23b0b3b0,0xb85efb1e20202e24,0x62dfe52df1e281ef,0xc6cf52df8eafdcf1,0x6c062df81e2829f6,0xcb0c0e05e2829f6c,0x100cb01fa0ca8d,0x1006060d23df06c,0xc9d2df362df176e,0xfddab0c0ab0171af,0x40f0eabb4f0c8e2d,0x200b00b0e040fab,0xfab072df40f73e02,0x2dfab2e0ab07261d,0x5c0e0952df0eabe5,0x50f3e0fb0fb09d0,0x50f0701f8d8d01f7,0xf2e0ab01f8dab1e0,0xbc3e0dc2e060e021,0x62df00221e0f62df,0x2df71e0262dfce05,0x262601e64e0ab746,0xf4e6066db6602066,0x6201b81b80e6213d,0x2df1b8081b00620e,0xf52df81b361df817,0xfb0e60a52df1b81b,0x5bf9d5bf0a1f9d00,0xdc606b5bf9d6b9d,0x1f06060612df6066,0xdf6b6b0a1f0a1f0a,0x6c0e60e06be7f662,0xe63e02e6060cb0e6,0xb0e63b3e640e66c0,0x1e00b00e0b01e0b3,0xe0660b6c3e0b20b,0xb30f01e0b3b0b00b,0xb6c2bfb6c030f2b2,0x65c8c5c8c5c6cfb2,0x2b00e61e3b66c006,0x2b0606c000e602b0,0x6c6c2b762df6c2b0,0xe022666c2b7a1df,0xe3b2b23b26dc06c,0x61e3b66c006622b,0x20e62627e6dc6606,0x943df3e6243df0e6,0x61b81b81b81b80e6,0x8272df1b86620e62,0x81b062df81b461df,0xdb1f9db1fb52df1b,0xdb1f9db1f6fb1e69,0x1df1e66bb1f9d6b9,0xecf862df262df6f9,0xb69f962df6bae1df,0xfa62df6b1e6dc666,0xe66c0e60b666ba6,0x33e66c0e66c0e64b,0x3b3e654f6c666c66,0x20e0b6cbe0b3b0e6,0xb0b26c20b00b00b,0x7c1e0b3b0b60b2e6,0x30f5530f7c5c7c5c,0x5c6cfb56c5fb6c5c,0x5362df1e3b66c1e6,0x6c056c506cbe1df5,0x6e61e3b66c1e6a1f,0x6226653b53b666c,0xe3b523b26dc06c6,0xf70f4b4c0e01e625,0x42b004b8c02f4c02,0xc42d353544c0042b,0xc6365db36c56eb64,0xb4c0e5f92dfeb6c4,0x2c04f4ca93df44f5,0xf55052b04c54c55b,0x250b52556cf5572d,0x162df5050e0550b5,0x2b2b0c52df4c54c,0x5fba1ffb8c7c558c,0x8c9da1f5c8cfb55c,0x8c5bf2ce1f8c008c,0xa1f2b00562df002c,0x1f00a1f0a1f21f2b,0x2df9c0e02b02b001,0x4d59c52c511f0086,0x65dc011f0e066a1f,0xf02c25bc2cbc522c,0xb0e3bac0e3b1e011,0x3b43b0042b42b00c,0x63b63b8e240e3bbc,0x3b3b6462bdb43b2b,0x2202201e26b2dfbc,0xb3bde2020e02e23b,0xd8c0a1f2b2b5bf00,0x26b8c008c6b9c8c3,0x2b5c2bfb8c0e2bc2,0xa1f02b02b05c8cfb,0xf6b2e20020e0bc00,0xe2bc226bbc00962d,0xbc2bbc2bc62df9c0,0xbc66b02024c1df9c,0x20e0dcbc0062b006,0xb4b0e3bac0e3b23b,0x53b3bbc0e3bbc0e3,0x3df23b3e2bc3b353,0xf33b563b63b3e22c,0xdfbc3b3b63658b3d,0xfe23b3e23b7e27b2,0x7c3d7c3d7c0b3b01,0x6b7cbbbb7c6b7c55,0xb55c5fb7c0e2bc22,0xe1df55462df5c7cf,0x6bbcbbbb662df6bc,0xc05bc50bc0e2bc22,0xbcbb5a62df6ba1fb,0x56bc66b6e2bc1e25,0xbbc22dcbc0bb650,0x7e0b60f2e0b83f0b,0xdc1e0b00e0bd92df,0x5cfb20b0b3b0b1e2,0x1e0b5cfb5cfb5cfb,0xb3b21bfbfb5cfb1b,0xffcf572df072df23,0xd172df1b1e0bde1d,0x1e23b3b21b92f1d1,0x1b92f1d1d272df1b,0xb0b00e0b23b3b2,0x23b3b0e20b0b220b,0xcb0e6fb0e61e201e,0x73df0e600e6db606,0xfe203e2c92df0e6b,0xf1e26fb1e65efb08,0xdf981df972df872d,0x1e61e2629f1e6ee1,0xbcb5b0eab7e2629f,0xab0125bcbaba5baa,0xb25be23dffc2df8b,0x5b45b05b018bab2a,0x5bad2df7b15b05b4,0xb05b0abab5b17bab,0xbab24eab5b5a2dfa,0xab2ab2ab0b082df0,0x7b7babab5b5bab0b,0xc3eab5b952df3eab,0xcacf72df5c91ffbc,0xc5c00ffbed1dffbc,0xb7b0ecc6d5b5b6dc,0xb91fcc10fcc6dcc7,0xf0e5b0e7b5babab5,0xf1d00f1d10f1b00,0xf8bb72dfab25b1b1,0x5b22ab5b8babe72d,0xf5b00f5b5b0e7b5b,0x10f7ba72df2e5b00,0xabab5b5b7b7b5b7b,0x28cb0e1bfc3e1b5b,0x1b21b133df0e1b00,0xb1bdb1b01b001b82,0xe1bf03df0e1b01bd,0xb801b001b1b68eb0,0xb8281b81b1e8661,0xb81b81b81b80b828,0x2df1b1b881b81b81,0xb1b86b881b1b88a5,0x5b5bcc1b8fb1b5c1,0xb1b890fcc90fcccc,0x1d1b1b5b6b6b5b81,0x81bf1b1b87b1b1b8,0x21b1b88b1b281b1b,0x1b5b1b5b00f5b00f,0xb81b1b81e5b1b80e,0xe1b86b1b85b6b6b5,0x1b41b01beb0e1ba5,0x73df0e1b212801b4,0xb11b611b821b21ba,0xb1b6810e1b343df1,0xb1e8661b801bdc01,0x80b8281b81b81b81,0x1b81b81b81b80b82,0xb1b88b52df1b1b88,0x890f6d90f6d6b881,0xb6d1b8fb1b5c1b1b,0xb6b7b81b1b86d7b7,0xa1df1b5b1b1b87b6,0x1df7b7ba72df1b80,0x7b6b6b7b81b1b8fe,0xb1b281b1b81d1b1b,0x80e1b7b1b21b1b88,0x1b1b86b1b81e7b1b,0x5bcc5b4b5b2c5b5b,0x5b42b42b05b4b0e,0x25b25b45b353545b,0xdf0e5b2325db35b5,0x2df5b05b00e5be92,0x2b52b54c54c1e56a,0xc2c50b5250b522e5,0x55b5b55c52df4c54,0xb557b5b2b2b5b5b5,0xb5b55b5fb5bfb5b7,0xbcc8ccc8cac5b5c5,0x5b2b5b2b5b57b3e5,0x2b5b2b5b2b5b2b0e,0x5b55b57b57b5b7b5,0xb1b51d5b5b51b5b5,0xb21e5b250e5b525,0x202cb0e0bcb0e0b2,0xe0bc73df0e0b02e,0xb00b00b60b992df,0x20b9e20b5e202e26,0xcbdbdb2b2bcbdb3e,0xbdb1e21bcbcb1b1e,0x1e22bdb2bdb2bdb2,0xb20b6e21b1d1d1b,0xb0b00bcb0e0b7d0e,0xb00b60b5e200e0bd,0xb5e20b00fe260b00,0x557c5c7c5c7c3e20,0x2df1e21b1d5c1b5c,0xb1d1d1b0f1df5568,0xe35e251d51b1e21,0xe53b0e53b0e53b5,0xe53b5221e322553b,0x3e21e303fe2553b0,0x4b23230b3235e23b,0x4bbb4b53353c4b3c,0x53537c50e28b223c,0x2ecbbbbec53355c5,0x5353782df50e28b2,0x2351e23535e22df5,0x221d553531b53e23,0xe6fb0e61e200e25,0x600e600e6db606cb,0x2d82df03fe254f0e,0xb1e67fbfb71efbae,0x4f1e679c9c71e26f,0x15e2654f1e61e265,0xfb1fb5cb10e210e2,0x100db1db501cb5,0x4e210e2165010061,0x2e200211e210220,0x11e2a00fb1551044,0x151012022e010050,0xe020e0200202212,0x3e060e068e060e06,0x1e21e01e20020e02,0x1efb1e01e21e020,0xe21e06ce01e21e06,0xe0eb0e0a0e043e01,0x613e0d73df80e012,0xe0dc2e010e0eb010,0x85856b0e06b0e062,0x50b4250b8252e080,0x8841e0858582e01e,0x6b1e0455484cb8fc,0x848b8240506fe01e,0xe081e0545453e028,0xcb0e07d0e020e021,0x92df0e0e73df3e0,0xe02002e20e028e0,0x90df1e01e21e01e2,0x1e21e0fc1cfc1c0a,0xb4e01e21e02ae0,0x3e0cb0e07d0e020e,0x8e0f82df0e0f73df,0xbfc0b1c20e0aa3df,0xb6c0b6c0e00b000,0xdf1e00b3b0b3b1e0,0xb1e0fc1cfc1c00d0,0xbc3b00fe03b1cfc3,0xe020e00b4e03beb,0x20e0db3e0cb0e07d,0x50b520e0ba3df8e0,0xb50b50e00b000b,0x45541e00b50b51e,0x1df2e03b1cfc3b1e,0xab111e054549e01f,0xb0e100e1a0e1a0e1,0x1db41e100e120e1d,0xb0e170e103e1001e,0x10b0e1a5a5ab0e1a,0x14545112121692df,0x1ab5ab575752e1ab,0x4a411fb1a1fd1a0e,0x5111ea1e71a1e11e,0x2df8b1e180e173e1,0x15e42e141221e149,0x84fc884882b1e75e,0x4a33df0e80014cb8,0x4dbdb84040088281,0x88641b840084db,0x6b8846b884668804,0x822b0b822b82b82b,0x482beb882b442b0b,0xe82b82b882b882b8,0xeb49b449b88fb8a1,0x8147881e6b1e84eb,0xe88b8280e414585,0x446b46b440e83e42,0xe86b886b46b4848,0x140e1a0e1a0e1811,0xe1dc0e120e100e,0x1661e1dc04e160e1,0x54585856b0e16b0e,0x2121892df10b0e14,0x5858858852e180e1,0x1e83e1a1a0e11e48,0x15e43e14140e11ea,0x181120e18b0e152e,0xeb5510e30e87885e,0xe51055145014b551,0x19c5010551a82df2,0xe3535e55b5512c55,0x5e50b5230b325510,0x353fb5fb513311e4,0x4ba4ba774bfd5a55,0x15535e42e153141a,0x5537553853131313,0x2172c77b238b5532,0xb2122160f21221fb,0x221982df882df220,0x44b221221d82df21,0xa774ba334b1331a4,0x74eb433eb13311e2,0xf313131312231e24,0x211e23232373792d,0xa7d17dacb10e210e,0x122104db1db401cb,0x18e210e216701076,0x1aa1a44eb6e210e2,0x74eb14411e2a77eb,0x3e2122171711e24]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1:=[[w145,w3,w1,w0,w2,w4,w5],[w57,w3,w1,w6,w0,w2,w4,w5],[w57,w3,w1,w0,w2,w14,w4,w5],[w57,w1,w0,w2,w9,w4,w5],[w121,w3,w1,w0,w2,w4,w5],[w32,w3,w1,w6,w0,w2,w4,w5],[w32,w3,w1,w25,w0,w2,w4,w5],[w32,w3,w1,w0,w11,w2,w4,w5],[w32,w3,w1,w0,w2,w14,w4,w5],[w3,w229,w1,w0,w2,w4,w5],[w3,w147,w1,w0,w2,w4,w5],[w3,w58,w1,w0,w2,w4,w5],[w3,w148,w1,w0,w2,w4,w5],[w3,w122,w1,w0,w2,w4,w5],[w3,w149,w1,w0,w2,w4,w5],[w3,w123,w1,w0,w2,w4,w5],[w3,w151,w1,w0,w2,w4,w5],[w3,w173,w1,w0,w2,w4,w5],[w3,w400,w1,w0,w2,w4,w5],[w3,w1,w238,w0,w2,w4,w5],[w3,w1,w6,w0,w13,w2,w4,w5],[w3,w1,w6,w0,w11,w2,w4,w5],[w3,w1,w6,w0,w59,w2,w4,w5],[w3,w1,w6,w0,w2,w9,w4,w5],[w3,w1,w6,w0,w2,w107,w4,w5],[w3,w1,w6,w0,w2,w4,w5],[w3,w1,w6,w0,w2,w4,w5,w33],[w3,w1,w6,w0,w2,w4,w5,w7],[w3,w1,w6,w0,w2,w4,w5,w10],[w3,w1,w6,w0,w2,w4,w7],[w3,w1,w6,w2,w14,w4,w5],[w3,w1,w240,w0,w2,w4,w5],[w3,w1,w242,w0,w2,w4,w5],[w3,w1,w69,w0,w2,w4,w5],[w3,w1,w64,w0,w2,w4,w5],[w3,w1,w245,w0,w2,w4,w5],[w3,w1,w103,w0,w2,w9,w4,w5],[w3,w1,w103,w0,w2,w4,w5],[w3,w1,w25,w0,w157,w2,w4,w5],[w3,w1,w25,w0,w59,w2,w4,w5],[w3,w1,w25,w0,w2,w9,w4,w5],[w3,w1,w25,w0,w2,w262,w4,w5],[w3,w1,w25,w0,w2,w4,w5,w33],[w3,w1,w25,w0,w2,w4,w5,w159],[w3,w1,w25,w0,w2,w4,w5,w10],[w3,w1,w154,w0,w2,w4,w5],[w3,w1,w154,w0,w2,w5],[w3,w1,w176,w0,w11,w2,w4,w5],[w3,w1,w155,w0,w2,w4,w5],[w3,w1,w127,w0,w2,w4,w5],[w3,w1,w424,w0,w2,w4,w5],[w3,w1,w62,w0,w2,w4,w5],[w3,w1,w62,w0,w2,w4,w5,w10],[w3,w1,w0,w177,w2,w4,w5],[w3,w1,w0,w178,w2,w4,w5],[w3,w1,w0,w88,w2,w4,w5],[w3,w1,w0,w88,w2,w5],[w3,w1,w0,w73,w2,w4,w5],[w3,w1,w0,w13,w2,w4,w5],[w3,w1,w0,w130,w2,w4,w5],[w3,w1,w0,w157,w2,w4,w5],[w3,w1,w0,w24,w11,w2,w4,w5],[w3,w1,w0,w24,w2,w4,w5,w10],[w3,w1,w0,w11,w59,w2,w4,w5],[w3,w1,w0,w11,w2,w74,w4,w5],[w3,w1,w0,w11,w2,w9,w4,w5],[w3,w1,w0,w11,w2,w191,w4,w5],[w3,w1,w0,w11,w2,w14,w4,w5],[w3,w1,w0,w11,w2,w4,w5,w33],[w3,w1,w0,w11,w2,w4,w5,w42],[w3,w1,w0,w11,w2,w4,w5,w51],[w3,w1,w0,w11,w2,w4,w5,w10],[w3,w1,w0,w39,w2,w4,w5],[w3,w1,w0,w39,w2,w5],[w3,w1,w0,w59,w2,w14,w4,w5],[w3,w1,w0,w59,w2,w4,w10],[w3,w1,w0,w93,w2,w4,w5],[w3,w1,w0,w82,w2,w4,w5],[w3,w1,w0,w469,w2,w4,w5],[w3,w1,w0,w55,w2,w4,w5],[w3,w1,w0,w2,w105,w4,w5],[w3,w1,w0,w2,w94,w4,w5],[w3,w1,w0,w2,w60,w4,w5],[w3,w1,w0,w2,w184,w4,w5],[w3,w1,w0,w2,w185,w4,w5],[w3,w1,w0,w2,w480,w4,w5],[w3,w1,w0,w2,w482,w4,w5],[w3,w1,w0,w2,w158,w4,w5],[w3,w1,w0,w2,w44,w4,w5],[w3,w1,w0,w2,w44,w5],[w3,w1,w0,w2,w79,w4,w5],[w3,w1,w0,w2,w37,w4,w5],[w3,w1,w0,w2,w258,w4,w5],[w3,w1,w0,w2,w45,w9,w4,w5],[w3,w1,w0,w2,w45,w4,w5],[w3,w1,w0,w2,w74,w4,w5],[w3,w1,w0,w2,w106,w4,w5],[w3,w1,w0,w2,w16,w4,w5],[w3,w1,w0,w2,w9,w14,w4,w5],[w3,w1,w0,w2,w9,w4,w5],[w3,w1,w0,w2,w9,w4,w5,w42],[w3,w1,w0,w2,w9,w4,w5,w10],[w3,w1,w0,w2,w261,w4,w5],[w3,w1,w0,w2,w262,w4,w5],[w3,w1,w0,w2,w505,w4,w5],[w3,w1,w0,w2,w14,w107,w4,w5],[w3,w1,w0,w2,w14,w4,w5,w33],[w3,w1,w0,w2,w14,w4,w5,w10],[w3,w1,w0,w2,w266,w4,w5],[w3,w1,w0,w2,w511,w4,w5],[w3,w1,w0,w2,w134,w4,w5],[w3,w1,w0,w2,w513,w4,w5],[w3,w1,w0,w2,w61,w4,w5],[w3,w1,w0,w2,w61,w4,w5,w10],[w3,w1,w0,w2,w4,w135,w5],[w3,w1,w0,w2,w4,w5,w136],[w3,w1,w0,w2,w4,w5,w137],[w3,w1,w0,w2,w4,w5,w95],[w3,w1,w0,w2,w4,w5,w526],[w3,w1,w0,w2,w4,w5,w193],[w3,w1,w0,w2,w4,w5,w138],[w3,w1,w0,w2,w4,w5,w29],[w3,w1,w0,w2,w4,w5,w7],[w3,w1,w0,w2,w4,w5,w159],[w3,w1,w0,w2,w4,w5,w42,w10],[w3,w1,w0,w2,w4,w5,w51],[w3,w1,w0,w2,w4,w5,w10],[w3,w1,w0,w2,w4,w5,w10,w89],[w3,w1,w0,w2,w4,w5,w10,w272],[w3,w1,w0,w2,w4,w5,w89],[w3,w1,w0,w2,w4,w7],[w3,w1,w0,w2,w4,w42,w10],[w3,w6,w0,w22,w2,w4,w5],[w1,w6,w0,w13,w2,w4,w5],[w1,w0,w13,w2,w4,w5],[w1,w0,w24,w2,w9,w4,w5],[w1,w0,w2,w75,w4,w5],[w1,w0,w2,w9,w4,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 777) (nx := stop_x_8) (decHints stop_P 13607 [0xf6c01dc0b54f0b21,0xba7d17dacb12661d,0x2166104db1db401c,0x1ca3dfbc21260107,0xb6c0ba0b6c23b36f,0x6cd92df0b0b10b40,0xb3b670b60b1661df,0x4b0df1a44eb0b3b0,0xba3b677614b0dfaa,0xeb43b674614413be,0x6763b1bc16617614,0xbaba5aabcb50e03b,0x20633df0ab00100c,0xed2df5156e010020,0xb50eab50ab015ab5,0xf00b0e0ab5ab50ea,0x2df553e020204a2d,0xabab5ab3e05ab52a,0xfb0fd0fd0e0abab5,0x8c558c707c3e0fb0,0x9e02b2e01eab1e07,0x500221e00a2df8b,0xe58c0e54e05757de,0x530e5005545004b0,0x2325db3552520e53,0xe511f55852df0e5,0xe505501e55b0e52c,0x50e0500b5250b524,0x5fb2e502b2b02c4e,0x8c008cfd5fd2e5fb,0x52b0e5005001e2c,0x3e50050e02b02b2e,0xc258b0e525651e06,0x260f2e2fb2202c02,0x22652df22552df5e,0xbfbfb552efb3e20b,0x1e21bfbfb1bfb0b0,0xa2df2f1df552a2df,0x1d1d1b422df0b0b3,0x1b1e251d51b4e21b,0xd0e60ee20b01b00b,0x600e6db606cb0e67,0x2452df0e6783df0e,0x81fac81f08fe203e,0xf1e6ac81fac81fac,0x6a2df5a2df1e2681,0x1e2606f1e6faf6af,0x5abab57e2606f1e6,0xababa545faababcb,0xd2dfab9b0125cbcb,0x1ab9b2ab25733df0,0xab2b45db4ab2b050,0xf2dffd2dfab51500,0xab5152df1ab5ab52,0xab5b872dfab050ab,0xdf0b9b25ab5ab5ab,0xb50b9b2ab253bea2,0xdfab5abab2e52b52,0x9bab5bab50eabe52,0xb8cacda2dfacadfb,0x2b7c9bac9bfb50ff,0x7c8c558c8c9b7c2b,0xabab5b50f8c50f8c,0xc61f89b0e2b0e55b,0xdfab25b861f6c9b6,0x5b8b9bba2df8b8a2,0x9b2b2b0e52b522ab,0xdf2b5b2b5b2b9b2b,0x5b57b55b561f57a2,0xc0e82b882b5babab,0x22bcbcb0e82b9df,0x882822bc33df0e80,0xdb2bdbdb82b02b00,0x2b013df882b0082b,0x8802b008862beb88,0x822b82b82b1b8866,0x82b82e2b0b822b0b,0x8f52df0e82b0e82b,0xb88fb8ac3e82b6b8,0xf8c30f8c9b2b2b9,0x6c885b6b6b5b1e83,0xe2b912df85850e8,0xb9b2b9b20e88b828,0x5b2b5b2b2b0e80e2,0xb885b6b6b5b1e82b,0x859da0e858850e86,0x50845480533feb0e,0x82825483df0e8212,0x43df443df8515618,0x8865252df18585a,0x85851b88668805dc,0xe50b8250b8258585,0xb88062df0e850e82,0x830f7c30f7c0e856,0x87c557c88fb8ac0e,0x82b0e87b6b6b7b1e,0xf557a2df2b81a1df,0xc887b6b6b7b1e8d2,0x8ca2df8b88280e56,0x7b57b550e855221e,0xdf8c4e50e86b885,0xe54505cb4b1e5ea,0x3552520e53530e50,0xe5752df0e52325db,0xe55b55972df50500,0x2df2e50b5250b52a,0x2e51e2b1e55b5516,0xe8cac5ac2e5fb5fb,0x2b52b3e52b51e5b1,0x520e56c0e589e55e,0xb220e01e5b255b0e,0xe20b220022000e20,0xe0bcb0b3e20b2002,0xb001e2000b0b7d0,0xb471df0e0ba92df,0xdf05e260b1e060e,0x5ccc0a90df5b5ba9,0x5b01e21b001b5ccc,0x21b001b2022e05b0,0x2e20b220b220202e,0xb3e20b2e20b5e20b,0xb00e0b7d0e0bcb0,0xb60b5e200bdb0e,0xc6d5c6d5e260b00b,0xb1d5c1b5c7b7b6d5,0x1df7b7b1b2df1e21,0xb1b1e21b1d1d1b5f,0x3e26ee267e21b1d7,0xb00e0b7d0e0bcb0b,0xbb92df0b00bdb0e0,0xe20b0b571df0e0,0x1f5c81f1e202e202,0x1f65c81f5c81f5c8,0xb2df1e2681f1d5c8,0x6f1dfb81df5b2df2,0xe2606f1d1d3b2df6,0x2606f1d1d4b2df61,0xbcd0df1e0b0e05e,0x61df1e0b000b0b00,0xe0bcb3e0b000b0bc,0x20b20b000b0b7d0,0x60b20bdb0e0b20b0,0xb3b0e0b20b60b1e0,0x1b001b4554044020,0x44042e040501e3b,0xb62603b03b545450,0xb50b50b50b566060,0xbd61df55d3df0b50,0xe60b50b50e60b660,0xe6db606cb0e67d0,0xdf621e620e606260,0x78d7c9c7c20e6da3,0x573b7c8d3b1e6755,0xe63b77f9c3b1e675,0xe0b4e65753b616f1,0x660b0b660be61df9,0xe0b7d0e0bcb2e0b,0xb20b00bdb0e0b0,0x600b00b6620bdc0b,0xc7c20b3b0e0b20b6,0xe3b677675575c7c5,0xdf61e3b677675571,0x653b53b616f75cb2,0xb122b0b0b213b63b,0xb1040b00b2b0b2b0,0x2b0b002b0b12b0b0,0xa7d17dacb10b2b0b,0x100100db1db401cb,0xea3df2c216701006,0xf445b0df023ba5f1,0x3ba00eb1aa105b0d,0x42e01004013beba,0x3b3b12c2df171014,0xb2e0bcb4e0b0c9f0,0xdf2e0b592df0b0bd,0xbcb0b0b3b5e0b1a2,0xdb0e0b00e0bcb0e0,0x20b20b1c2df0b00b,0xb60b00b00b60b00b,0xbcbdb20b3b0e0b20,0xbcb1b1ecbdbdb2b2,0xb2bdb2bdb1e3b1bc,0xb2b3b2b3b2bdb2bd,0x2e0205e3b1b1d1d1,0xb2b1e00b2b0b2b6,0xb2b0b2b62e00b2b,0xe060e068e060e060,0x8c90f8c3e060e023,0x3b8c90f3b1e090f,0x3bf7f6c2df3b00fe,0x1e0b3e01e0b062e0,0xcb0e0cb01e0b3e0,0x181df0e0fb2df8e,0x1ecb3e03b0e028e,0x1e3b00fe01e3b1e,0xdf00b0011b81b81e,0x181b12e0120206e3,0x7d0011b81b862e0,0x1aa12e01cb0cb07d,0x1f010e0a1ca6b1e0,0x3dffa3df0e010e02,0x15e01001220e014c,0x61e06b19c2df1010,0x1011c1c1ea1c1c0,0x2e16e0101aaf0ab0,0x118cf9b7d3df40f,0x8d3dfabea2df9b5e,0xc001082dfab67f9b,0x1caf050f00d3df05,0xb1caacb1c050f2e0,0x1c1e011caa1c1aac,0x160f012ab2e0a1ca,0x833df0e010e010e0,0x7e03b3b0e01933df,0x40f116e01004f2df,0xab9b5e011ab9bf6f,0xbabb7f9bbe2df40f,0xe0ab11d2df10101a,0x17e3df11b0e11ea1,0xf0e11e0117d1df18,0x2df2e03e1ab1dd2d,0xfc4f2d2df7a2df26,0x3f1a19d1a0e1a72d,0xe1a1a0e1041e0113,0xe10111ea1e01a3,0x4e160e100e1db0e1,0x643df1e1601e1dc0,0x1f32df6b1e1743df,0xe100e10101db100e,0xce2df0e102e15e02,0x9f1e05e1011ab0e1,0x1213b13b0e11ea0d,0xd3df1ab0e11e4112,0x1e73e1c71df1ab1b,0x1ac1a0e15babab5b,0xa0e11e4a4113bf1a,0xe71a3e1cb1a145f1,0xdb0e100e14111ea1,0x70e173e120e100e1,0x1221e1353dfab1e1,0xf140e10101db140e,0xe103e15e41e15f2d,0xe71e1ab3e1ab1170,0xf0b40f214ba5aa51,0xb123d1df250b7d3d,0x1ab31ab1eb454450,0x2df40f572a2df52e,0x7be4f5cd3dfab507,0xba83fcc3df5ca4b1,0x44b4b5c1fbfd1df4,0x4b150f3350f1a4b4,0x4ba774baacb3a3cb,0xdf60f60f10e3a4ba,0x2df532df432df332,0x211b71d11d71b163,0xfc83df2e2df1e2df,0x2c32df7bf4f1d83d,0xf1338f2df360f32,0xb474eb4403430eb6,0x313131abab34eb47,0xfbd2df308f13f2df,0xab7b1af30703cd2d,0x7bab389f7bee2df3,0xb03b0e01eab7ebf7,0x5b77b7b73e020203,0xbab5b1e0ab5b2eab,0xc0f0ac0ac0e05ba,0x7bcc706d3e0190df,0xcbabaabcb5b7cc7b,0xe05babab5b1e0a5b,0x2a3dfbb1e0105b2,0xe93dfbb9e0221e01,0x1702fe07b00221e0,0x1e0ab5b176e2df7b,0xab5e0ab05b77b7,0xe3df00b001cbaacb,0x1abf6f12e0120208,0x7d0cb0011eab1e0,0xacb10db2e01cb0cb,0xe0acbacb1e01cba,0xe010e010e01db01,0x220e015c3df0b3df,0xf101016e0100db00,0xbab22eab1e0ab107,0xab2ab2ab0b8d3df0,0xdeeabcd3df3eab0b,0xc1fdc3df5c37ffbc,0x5ccdfb0e1dffb50f,0xfcd50f2c2c50fcd,0xf37f50f5d5d50f5,0xcb2eab37f50fc3f5,0x2c0e5daabcbabaab,0xfbbcdbbc3f1bcd0e,0xf9fe2dfab2ab1bc3,0x1ab22abab9ab3c3d,0x1ab0b0bbe2dfab02,0xe5d2c2c22abab00b,0xeab2ccd2ccd2c2c0,0x2d2df4ab0ab4ab02,0xdfab12eab5dc3f5d,0xb4fab06eab1abee2,0x11caa1c0eab0ab,0xf08b09e3df0833df,0xab1e2df12e018d1d,0x2dfab8a2dfab1e01,0xabb72dfab56fabfe,0xababbe2df9e2dfab,0x3c001282df382df,0x13e1df0b0f01d3df,0x11caa1c1019f2e0,0x1caa1c1caa1c1c1e,0xd010e0aacb1caacb,0x1100110e010e01b,0x2ab00042dfab1e,0x10103fe01006f2df,0xb111f2dfae2df110,0x7fae2df117b1dfa,0xb5a50e1de0abab11,0xfad3df3b1d2df214,0x53b124d1df25ae3d,0x2df133f2df31eb54,0x7b5ab5462df575b4,0x2df5ab3ee2df3ab5,0xd1fec3dfaca4b168,0x4b4bac134fbaf4ba,0xb1b0f33b0f1a4b44,0xcb4baa4baa4ba774,0x1bdbd10e3aacb3a3,0x32df7bb1bb79c2df,0xdf91f2dfae2df219,0xdf22d32df7b917c3,0x2df642df342df442,0x474ebbd10e3bd354,0x403430eb44eb447b,0xb3ab311ab1131314,0xf5e2df7e9f77baba,0xc0e10753f3034e2d,0xdf0933df0011caa1,0x19d1df01d1df0be3,0x1761df2e2df12e0,0xf94f0f2dffa2df1e,0x2d3df0f2f001482d,0x9f2e014e1df0b0f0,0xa1c1e011caa1c101,0x10e01bd010e0a1c,0x7f2df002042df2e,0x11f2df101016e010,0xdf14b5a51e07b1df,0x115d1df5dd3df4f2,0x335c42df138f2df3,0x17b55d5562df0055,0x13cb311cbafc3dfa,0xb33590dfdbcbdbcb,0xb1a4ba4ba004b0ed,0x832dfdb732df4dbd,0x17f2df6f2df10101,0xf131010e0e32df7b,0xdb8b1df3135f2d,0xe20fbf07b3db3db3,0xe20e021e02020e01,0xcb07d0e01e21e01,0xfc1cfc1c02c0df3e,0xe0a63df3e01e21e0,0xdf00221e029e0db0,0x1e01e21e02be0af2,0x10e212e212e211e2,0xbcb1cbacbacb16e2,0x7cb1cbaacb1db44d,0x104db1db4011e2a7,0x2df2016701076122,0xbdb14db412e212bf,0xf22171711e24db4d,0x1cfcfc1c4e21bf2d,0xdf2df73e0200b0e0,0xdf9a2df1e07861df,0x7d0e0c72df66fef2,0xcfc703c0df3e0cb0,0x3e0fc1cfc1c1e071,0x1b3df8e0db0e0dc,0xdf7ee0003df0020e,0xaacb1e09b1df7ff2,0x20ce3df00b001cb,0x961df103df12e012,0x4f203dfaa2df1e01,0x1cb0cb001d72dfd,0xacb1e01cbaacb12e,0x16010e010e01acb,0x12b3df0010e010e,0x10016e010e0120,0x21e0ab1df1303df1,0x24e02020020e01e,0xfb0e01e21e01e20,0x21e01efb0fb3e0cb,0xdb0e0373df3e01e,0xe0603df0020e028e,0xf1e0b1e01e24e026,0x260f22e0b20b0b02,0xb3eb1e0b60f5e0b,0xb0b3b5e0b3a2df4e,0xb5c5c4b4b5c5c4b4,0xb334b5c4b4b5c4b4,0xbfc0b0b30b31c0b4,0xeb0e31e3b1b4b5c1,0x60f0b60feb1e3f6f,0x1deb1d4c1b1bdb0b,0xe3eb22e3b23b1b1b,0xf0b03030b30b3eb1,0xb31e3b1beb4c1b60,0xb33b33b3eb31b0ba,0xb0b300b03903df0,0x1e3b0b33b0b0b33b,0xdf00b0e00bfc0b1c,0xbeb2e00b2e0208e3,0xb3b0b3b1e00bab0,0xc050f3e0cb07d0e0,0x1cfc3b1e0fc1cfc1,0xdf8e0db0e023e03b,0xe0b03df0020e03b3,0x81e03beba03df3bc,0xb88ae082e00e81b8,0xe01e86063e00e81,0x1b81b0e83e04d04d,0xe6b1e0fc1cfc1c88,0x4d0e04d0e0282e01,0x805fe03b0e06b3e0,0x86066e01b0e81b0e,0x1e6b1e01b0e81b0e,0x6b3b6b22e6b061e0,0xb6b846b446b3b6b2,0x1df6b86bed3df6b1,0x6b76b46b6b41b4d7,0xe6b5b6b6b5b6b6b7,0x4eb44eba6beb6ba0,0x6bcb6b9d6bfc6bcb,0xb776b4ebeb46b4cb,0x1040e75b6b6b5b6,0x406b06b293df0e6b,0x147b6b7b6b14216b,0x40425b1e6b25b0e4,0xe4db406b04db6bdb,0xb6b445b45b440e73,0xb666b704006b764e,0x46beb6b74746b6b5,0xb870e6b75b6b5b6b,0x1b0b8281b02f81b1,0x81b1b80b821b280b,0xb82e1b88eb881b9c,0x8172df1b1b881b81,0x5c1b1b81bec81b1b,0xbcb1b5eeb1b84b1b,0xbec6b81b1b8fc2e1,0x831b1b81d1b1b6be,0xb1b01b08c12df1b3,0x22df0e1b03080b31,0xb1b8ec1b281b1b86,0x1bdb1b01b1eeb21,0x1b80e1b60f1bdb1b,0x81b1b1e86bebec6b,0x1b01b686bebec6b,0x1b1bec0e1b6b1b68,0x1b81b81b1b8ec1b8,0x1b81b83e0504d0e0,0x62e01b1b881b1b88,0xe04b04d0e01b81b8,0xb1cfc1c1cfc1c1c3,0x1e0fcfccb1cfcfcc,0xd004d9e06b1cfc6b,0xe07b0e04d3e021f4,0x6b5e06bebeb6b10f,0x61e06b6beb0e4d6b,0xb8280b8281b81b80,0xb6b81b1b81b81b80,0xb886b881b881b881,0xb8fb1b5c1b1b82e1,0xf90fe5fcd2c2ccd1,0xb1e6b81b1b890fe5,0x8bb1b1b6b2e1bcb1,0xb82bf1b1b85d1b1b,0x20821b9891b281b1,0x1b00b080b0b1b1b0,0x2c1b2ccd2ccd221b,0x1b01b1e6b1b80e1b,0xb81b1b8db1b01bdb,0x1b86b2e1b6b1b1e6,0x801b01b681b1b86b,0x1b81b1e801b61b6,0x1b81b83e08b06b0e,0x1b1b881b81b862e0,0xe04d04d0e01b1b88,0x6b6b1e0fc1cfc1c3,0xcb6bfc6bcb1e6bfc,0xe04d0e04d3e06b6b,0xb6b0bfe026b006b9,0xb6b4d6b4d3e6b9c6,0x6b2e0666e0663e06,0x26b3b6b26beb6bec,0xec6beb6bec6b3b6b,0xf6b6be0f6b6beb6b,0x86b1bbb82e6b662d,0x4bebaceb4b6b1bec,0x6bbbbb6b5eebac6b,0xeb02f6bbb02fbb6b,0xbfc02fcbbbfcbbcb,0x36b3eb9c2df6b0eb,0x26bbdbd6bf12dfeb,0xc6b96b8c3df99c6b,0x4dbb0e03df06b229,0xf4d9c0306bbb3df3,0xdbb1eeb132df232d,0xb9cbb6bbd6b0ebbb,0xc0bbdbbb0eb9c6bb,0xbeb6b6bbbbb6bdb9,0x8f6be0f4e6bebbb6,0xb0bb66b0bb66b6bc,0x3e202209e2ebebb,0x66cb6cb0e64e202,0xb0cb0661ecb0dbdb,0x60066db6001e266c,0x2512df0e6393df0e,0x60db0db01e21e00e,0xf066202060db0db0,0x3e266f90df0f90d,0xb6cbcb603fe200e2,0xdb6db61e21ecb1ed,0xb1e2412df6513df6,0x1b0e01e6b5e21ed,0x3b426b3b6b243e08,0xb6b7b6b2e047b7b4,0xcb43e0eb0a0e07b6,0x7b7b46b4cb6bfc6b,0x12e07b6b6b7b1e04,0x613e0093df6b0e0,0x2e0dc2e010e0eb01,0x7b5e06b00fe04006,0x3e027b6b46b6b240,0x1c06b1e07b47b47b,0x3e0200b0e01cfcfc,0xd1e0ebdc0dfa0feb,0xb07d0e00da0fa0f0,0x1cfc1c09d0df3e0c,0x3e0fc1cfc1c1e0fc,0x8e0212df0e0693df,0xe0813df9e020e0dc,0xc1e00deb713dfeb4,0xe0200b0e01cfcfc1,0x5d5d7b1e047b7b43,0x7b43e0cb07d0e07b,0xe07b1cfc7b1e047b,0x6a3df8e020e0db3,0xdf3e07f1df2e020e,0x21e07b47b44e0913,0x1e2023e02020e01e,0xe0cb0fb0e01e21e0,0xe01e21e01efb0fb3,0xe0112df0e0793df3,0x1e24e027e020e028,0xb0e01cfcfc1c1e0,0xebaba13dfeb3e020,0xcb07d0e01eab1e0,0xfc1cfc1c0aa0df3e,0x23e0fc1cfc1c1e0,0xc3df0b3df9e0db0e,0xf7e0f13df0021e05,0xebc13dfeb5e0023d,0x20f254b53c51e0ab,0x5eb520f53beb253b,0xb57b595bc5bb5533,0x782df5ab3d13df3a,0xac3c4b4bac3c4b4b,0x334b3c4b4b3c4b4b,0x2f94b3c4bbb4b4b,0x1c3fc31c4b02f7b9,0xb1e307feb0e3fc4b,0xf1ebbe03dfebbde,0x9e13df927ba22df2,0x20f22bd7b997c3df,0xbebeb1e3ebdbbdbd,0x23df9bd97b20fbbb,0x123df3bd3bd7b992,0xb3bb3ebbd20f0303,0xabab3ab3eb9abeb7,0x303b13dfbb7b997b,0xb81b8ebeb90bb63f,0x66260b6260dbdb01,0x1b866021f06781b8,0xb6cb0e60dbdb01b8,0x660cb067cbcb766c,0xdb06600db6001ecb,0xdb0db0600db00db0,0xdf621e621f0e61e0,0x7621f006620e64b3,0x6621f066b7823df,0x11e2fd3df22015e2,0x5e210e2fd3df2212,0x1cb5cb5cb1db44db,0x2a77cb1cb55cb1cb,0xdb510b105db5011e,0x2211e24db4dbdb15,0xe210e2165010561,0xe02207e212215151,0x20202e21e3df3e22,0xcb6cb0e60dbdb04e,0x66cb0cb0661ecb66,0xdb06600db6001e2,0x202060db0db060db,0xec1df0e6c93df0e6,0x90df0690df0668e2,0xdfce200e203e2666,0x6cbcb61edb4e22e3,0xedb6dbdb61e21ecb,0xdc1df6033df61e21,0xb40bdb0ba0bcb5e2,0xe3df3e3df0b0b210,0xb0b101071df2ab8,0xb0b1071dfab4e3df,0xdb0b3b0b3b0b70ba,0xbacbacb1dbdb44cb,0x77cb1cbaacb1cb1c,0x210424013bcba3ba,0x3b4db4dbdb14db41,0x70107610b0b14db4,0x5f15b3df333df216,0xb1433df1717123bb,0xb12f0b3b0cf73b3,0xf0e0b000b0b49f0e,0xe0b692df0b2e060,0xb1e04a2df0e0b9cf,0xb0b3b0e0b3b0e0,0xcb0b050f60f5c50f,0x5c50f5c50f7d2e0b,0x20b001e3b1b001b,0xb2e060f060f020b0,0xb20b20bdb0b3b03,0xe0b20b60b1e060e,0x2e3b1b001b20b3b,0x60db0b00b80b803b,0x8de3df0b81e00b62,0x3b6600b060b271df,0xb0e60dbdb00b3b0b,0x3b60061ecb66cb6c,0xb0260026003bcbcb,0xb0db0600db00db0d,0xc1df0e6d93df0e63,0x620e66b3df621e6b,0x63b9cb33df3b600,0xc0df1e0b066e90df,0x1e0b2e00b0b000be,0x1e0b6600660bacf,0xc7d2e0bcb0b04d4d,0x1e3b60065ce1f5c9,0x4d04d020b0020b00,0xb233df0b3b03b2e0,0xe0660b0b8a1df0e0,0x620b3b0e0b20b661,0x1b1b806061e3b600,0x242e0440801bf1f8,0x3e40b424240b40b4,0xf01b81b81b801b08,0xe4a2e4eb400e4f1,0xec6b80083e4cb45c,0x440044000e46beb,0xb4610e4042e0404,0x610b49a1df0e40b4,0x6b4641e06412e414,0x241b440e044ec0e4,0x83e40e04020e4ec4,0x3b6e23b2201b8ec0,0xc7c01fe23b223b22,0xb43b44b3b3d7c447,0xc7c9cec4554ac3b3,0x5c5cb7c0e2b0f22e,0xec45540e25c7ccb5,0x45020f0e242249c4,0xb43535433df0e405,0x4bb3b3b4b33df3b3,0xdf043df3b3b5e23b,0x84f33b50b30b5f33,0x241e254540b3b0b4,0x2209c1b5051bec6e,0xe1213b0e11e41ea4,0x71df181ee3df11b2,0xb6b6b7b6b2e73e1e,0xd1a2e1a1a0e11e47,0x1ea1e73e133f1a19,0x43e10142e14140e1,0x160e1dc0e120e15e,0x53df6b1e172e100e,0x61e1dc04e1221e14,0x1e16b3e17116b116,0x1e41e81b8876b1e7,0x1881161618661618,0xe81b882e680e62e,0x61b1f65c661a44eb,0xe6881b81b0e81aa1,0x6583df661a6ba6b1,0x844081441612a1df,0x1d6146b46b1e6440,0xb6616b6610e62866,0x1692f688111b8113,0xdc080e66b16b10e6,0x61b0e81b0e81e606,0x51ba51b1b50e66b6,0x1250b821211b4544,0x1b52e1831810b10b,0xb5272df1b1b851b8,0x1b1a444b1bec51b1,0xb13311b14b1b5c1b,0x8778a1b1b31b3eb1,0xdf460f41b1a4ba4b,0x34301b13311b13a1,0x1b14eb47b4748440,0x1b210e322f0e1b1d,0x11b3388321b1b1ec,0x33683ec1ec31331b,0x1b36b1b663307dc0,0x871b8ec781b3ec1b,0x83df66104401b81b,0xb2e4841441612b65,0xb01b81b86609c061,0x161cb6eb66100e4e,0x6b6006a2e4eb4144,0x116161006101aeba,0x1404060e0602e104,0x61193df6610e63e0,0x1040e01144115b6,0x6b4661e066414166,0xa50669c0644eb0e4,0x5683df45105404b5,0x1b54343851331415,0x55d5862df9c09c05,0x414b4eb44104407b,0x4333f4eb4413eb31,0xba4ba004b9d4a443,0x10010141004401a4,0x10e33e014042e02e,0x31e05b441b93df44,0x631e064313133010,0xc9c07b43eb4436b4,0xb81b81b81b801cf9,0x821b280b1b0b8281,0x1b881b6b81b1b80b,0x1f2e1b886b881b88,0xc1b1b890fb1f90fb,0xf5d5db1f1b8fb1b5,0x6b1b1e6b81b1b890,0xdf1b2c1b1b8a2e1b,0xf5d5d2d2df1b84a1,0x1b1e6b81b1b88f1d,0xbb1b1b41b01b41b0,0x821b9891b281b1b8,0x60b180b0b1b1b221,0xb80e1b5d1b221b1b,0xb1b10e1b11b1e6b1,0x1b681b1b86b1b86,0xb0e801b61b68dc1b,0x3b4240440eb6bec6,0x2df6b09c06b3e424,0x1f01b2e4841e6b96,0x3e4cb4ac0e400e4f,0xbbbf1fbb6b6b006b,0x4400a2e4eb4f1f6,0xe4006b3e04040440,0x3df944249c440e02,0xdb0e46414221e49c,0xe040ac1df0e46414,0x9c06b4410e416e40,0x82e06400640d8f6b,0x66b6611b4481b81b,0xe66b66181b1618b,0x881b1b881b881b88,0xf63c661a44eb1b1b,0xbaa6b1e61aa1616b,0x1aaeb6baa6b6baa6,0x1615a1df6193df66,0x6b446b446b1e6144,0x10e6bb614406b440,0x626b666b0e611661,0x6b116b110e616e0f,0xe66b6b11e0f6b11,0xe102e6dc6b05e66b,0xb6b21eb5454b5a50,0x75ec13ec313b1253,0xb56b5a62df6b5e0f,0xa444b1b5831b3857,0x1331ac14baaca4b1,0xb4baa4baa4ba774b,0xd49c2df1aaeb3a3e,0x6b1331bd16a1df4b,0x430eb44bb447b474,0x6b210e3bbbb14403,0xdf32f8c1df27b919,0x133bb1bb3332f9c1,0x77b6b6b36b3116b1,0xc30366b7f9f6be0f,0xf0efe20e1076363d,0xb67d0e6aca3faca3,0xe6aca3faca3f66c,0xdb6061e26632f6ac,0xdfe43df3d2df6606,0xf632f0e69f1dfc81,0xe632f0e61e26632,0xf632f0e61e203e20,0x3faca3f0efe26632,0xfaca3f6a3fac6aca,0x1dfd43df61e2aca3,0x1dff43df4d2df6b9,0xc43df61e2af1dfd8,0x45454b5a55e232f6,0xdf4551f3df42c451,0x5234325133141f71,0x1e45b55b52c5753b,0xb44b4ea0df4eb441,0x433bf4eb4133141c,0xba4ba774bac4a443,0x2df1414100e401a4,0xdf2e415e42e1435f,0x41e39c4010441991,0x6b433415b0e31314,0xb235b44324437443,0x33111e215e275b75,0x1f21a444b2332e21,0x74b13312122d1f2d,0x31212bd21a334ba7,0x2f21433eb474eb13,0x19af7c1df0e2121c,0xeb733153df223313,0xba0f21eb44ebebaa,0xf2a0f2f3dffe3df0,0xc0dfa0f10b12771d,0xda0fa0f0d67761c,0xd1cba7dacb1a44eb,0x610c0dfaa0c0df17,0x4db401aebaeb677,0xeb4eb67461441db1,0xd21260107216614,0xdf166176120d01dc,0x760d18f1653df553,0x2c210440ebaaeb76,0x2c853df10b122c0b,0x2c2c5bb62df002c1,0xeb0df44eb0df05b,0x1aa17d1cba7dacb1,0xdb401aeba5ba00eb,0x42e0100401db100,0x5b21670100610014,0x3df1710125bdb1db,0x5b5b28f1b53dfa5,0x1e23b0e215e202cf,0xfb5e210e23b22121,0x13b1cb5fb53b1a44,0xdb5011e2a77fb155,0xe2474eb15513b105,0xe21650105612211,0xb3e2122151510e21,0x3df21db44dbcbaac,0xab3f3df0f3df0b06,0xab163df10b12bcf2,0xdb1eabc62df77ab1,0xdfcbacb1dbdb44cb,0xcb1cb10ecba7d3d3,0xacbacba77cb1cbaa,0xdb14db4121042401,0xbdb14db4db4db4db,0x263df2167010761d,0x15c3df0b3df463df,0xdf171712bb1dfab0,0x8f1663df563df363,0xe41df7abbb1dfab3,0xb8e23231e2337e27,0xb3b4b334bfb4bfb4,0xbfb4bfb3b3b33b3c,0x1df335d2df1e2fb4,0xecdb3b033b303bbf,0xec2231e2eca0fa0f,0x363b30e2323a0f3,0x52e230e23226303b,0x255335055b04b57c,0xd62df0050b5230b3,0x334b04b5b05b52c5,0x7d4bcb37d3cb4b4b,0x5b4bcc4b02f004b,0xb5b00db3005b0030,0xe2f5b0e2f5b2e0d,0xbac3df35b300eb0e,0x25b631e06eb368f7,0x3cf05b23db5bdb3,0x35a0f5a0f54b57c5,0x50d60b5230b32553,0x2f4b42f4b7b55d56,0xbfb0df33fb0df4b4,0x67d4bcb37d3cb4b4,0x2df7b4b6d4b64b0d,0x309f2dfcf1df336d,0xd0d6db012df03db,0xe637b87fb63df7b6,0xb6332f0d36143df0,0xdf6325f7bbc3df37,0xb23032f0d0322c43,0x7b60d623dc7b0327,0x3231e2336e2cb22,0xcb33cb4db44db7e2,0xb4bcb4cb3cb3cb44,0xdb43db341e2cb4bc,0x4db4dbdb4030b304,0x30e23234342231e2,0x230e232263040364,0x481b41e01b81b82e,0x1b81b862e062e020,0x2e060401f13f41e0,0x6b01f13f6b62e06,0xdf462e062e0605fe,0xe060e021e06b4f63,0x53351e04b5cb5063,0x7b55d51e00b2e020,0xe0cb04cb33cb41e0,0xe07b4bcb4b1e0cb2,0x26e034344e0605f,0xe23236e23e088f0e,0xcb4db44db8e23231,0xb4cb3cb3cb44cb33,0xe2cb22cb4bcb4bc,0x403db304db43db34,0x342231e24db4dbdb,0x6304036423232234,0xb50b51e2030e2322,0xb35082f582f0b00,0xb0b230b3250b0b3,0x2b2b00b50b50b005,0xb37d3cb4b4b334b0,0x6d3b02f004b7d4bc,0xdb3002b003003b4b,0xe02b02b2e0db2b00,0x6eb37b33b300eb0,0xf7b7b3df323b631e,0x20ce204cf03b2398,0xe6cb6fb0e65efbde,0x7d2df1e266fb6fb2,0x6df1dfe81df773df,0x22f622f2e606db60,0x2e60622f0e61e266,0xfb19fe26622f622f,0x8d2df1e26fbfb65e,0x6ef1dff81df873df,0xf61e26b51df973df,0xb50b55e2622f673d,0xb0b30b350b50b50,0x5650b60b0b230325,0xb30f4b30f4b0b50b,0xb4b1b0df331b0df4,0x6c67d4bcb37d3cb4,0x9d2df3b4bbc3b64b,0xdb30403dfff1df33,0xb66c6c6db022df03,0x243df0e633bbcbc3,0x637b33b6322f6c36,0x3022f6c0322673df,0x21df7b8b3df323b2,0x23236e23b66c623c,0x3e2372df5e23231e,0x4b4b334bac4bac4b,0xac4b7d4bcb37d3cb,0xdf33ad2df1e2ac4b,0xdf03db30503df002,0xdfbcbcf03dfdb122,0xc3343df2231e2722,0xbc036bc2323223b,0xf206e230e232263,0xe23231e233220226,0x334b04bfb02e2001,0xfb4bcb3fb3cb4b4b,0xeb003001e2fb004b,0x22e0dbeb00db300,0x6eb3232300eb0e02,0x202230e2322631e0,0xc1df2e0b90f1e0b0,0x21e0b3792df0e0bf,0xb1b5e0b20e0b21b,0x4b5c4b5c4b0b3b8e,0x84b1b5c1b1b84b33,0xf0b0b30b390f0b1b,0xd2df1e3b81b1b890,0xb1d1b1b8102df33b,0xb3903df0b1b81d1,0x81b1b8522df0b0b3,0xe31d1b331b81e3b,0x33b33b331b3380b8,0xe3b23b0e300b1b0b,0xb66331b0e0b3322,0x3e3b0b33b0b0b33b,0x80b80b80b80b80b8,0xe60b1e6060b6260b,0xf90fb1f0b3b0b3b0,0xfb1f90fb1f90fb1,0xf3b3e6cb67d0e69,0x183dfcd2df3bb1f9,0x6db606202df091df,0x3b97f283df3b3e60,0xe692f66260620e6,0x21e63b48f383df3b,0x692f6620e69b3df6,0xf2e0bfc0df1e0b0e,0xe0b892df0b0b0d1d,0x3b1e0b660b0b2e61,0xcb1f5cb1f5cb1f0b,0x7d2e0bcb0b5cb1f5,0xfdd2df1e3b61d5c6,0xb302df191df683d,0x61d1d6db0b00e0b0,0xb00b20bdc0b1e3b,0xb661e3b61d1d62,0xb3b0e0b20b6600b,0x31e2337e23b63b62,0x4bfb4bfb4b7e2032,0x3fb3cb4b4bfb33fb,0xf1e264bfb6fb4bcb,0x703df402df33ed2d,0x1d6db222df03db30,0x631d3662231e261d,0x3226301d03663232,0x23231e233ce230e2,0x4bfb4b3e2472df5e,0xcb4b4bfb33fb4bfb,0x4bfb4bfb4bcb3fb3,0x32f2dffd2df1e2fb,0x803df502df691df3,0x3dfdb322df03db30,0x1e2822df8bf8bf01,0xbf3a43df443df223,0x83df2323227af38,0x30e23226308bf036,0x530e542e54b552e2,0xb30b2e32323353e3,0xe57b55572df2e50,0x4b2e34b2e34b444b,0xb83f34b2e3fb34b3,0x2e38f2df360f35e4,0xdb34300e3b03df30,0x7b47b4eb4eb360f3,0x3320e30b0e32ee34,0xb0e30303183df300,0x1d0e31b0e37b0e35,0x21e7b337b0e320e3,0xb2233e20b2e20b2,0xfb4b3e20b2e20b22,0xb3cb0b4b334bfb4b,0x1b4bfb1bfb0b0b30,0xb300b60f33f6f1e2,0x21b1d1d1bdb0b030,0xb323231d31b2231e,0x30e23226300b0360,0x42246e242e23b4e2,0x8c3e20b47e23b2e2,0x3b47b7b48c6d446d,0xec8c9c8cac2e3bcb,0x45c44b8c0e212f22,0x3b4403b1e45c8c4b,0x260f1e249c4ec440,0x2e83df227b47b45e,0x3460f434163df40e,0xb3b03b03b283df3b,0xa83df60f3b3b5e23,0x3b33bdb43b40b434,0xc1b41d41bec1e20b,0xb2e23b2260f221d9,0x3b2e2323e3230e23,0x4b0b322e323233e2,0xe4b2e34b2e34b31e,0x4b2e34b30e24b222,0xe3a03df2e33f2df3,0x3df22ecbcbcecbd2,0xf2e3a13df30e2e8,0x3df5e323e3ec1e36,0x21e3221e3bb0e338,0x320e320e322e399f,0x3231d2e31b32e20e,0x81b80dbdb01b81b8,0x11f00e6260b6261b,0xb0dbdb01b81b8660,0x1e6cb6cb0e61ec,0x600db0db01ecb6cb,0xdb0600db006600db,0x1f061e011f0e6db0,0x66bebf83df6b6601,0xf0620e6ab3df621e,0x54d04b57c506611,0x60b5230b3255335,0x4b04b4d07b55d560,0xd3cb4b4be1f33e1f,0x6d4b60067d4bcb37,0xdb3004d003007b4b,0xe07b04d2e0db4d00,0x6637b37b6300660,0xf7bbb3df327b631e,0x2201e2060623131d,0x2001e23230e23320,0x4b4b334b04bac02e,0x4b7d4bcb37d3cb,0xb300eb003001e2ac,0x220bd22e0dbeb00d,0xeb232322300eb0e0,0x2230e2322631e06,0x1e7b05b5b01e2c02,0x5b3b5b25b3b5b25b,0x2c5b5b55b2c5b5,0x1e7b05b5b01e5b2c,0x2e5b190df5bc0f5b,0x5bcc5b4b5bac5bac,0x1e5bcc00cc5b5b4b,0x45b002e5b007b00,0xb0e05b05b2e045b0,0xb007b35b45b35b45,0x5bdb5b35b223e5b7,0x65b2235b851df0e,0xb5b22e5b25b65b1e,0x4c5000e5b2e011f5,0x7b57b552b52b54c5,0xc54c50b5250b5255,0xb2b2c2e5b555b554,0xb2cfb2c7c558c2c2,0xc1f2c5c2cfb55c5f,0x2c2c5be5f8ce5f8c,0xc4b4c02f4c4b2c5b,0x2c2b2c2b2c55d1e2,0x2b5b2b5b2b2c2b0e,0xc5d542b04c42b04c,0x42c57b55b55d55d2,0x2cbb51b2c3544c35,0xc2595b9525b1b5bb,0xbeb4c0b0b3522eb4,0xc5b2c2c5b22350b0,0xe502c04f4c04c2c2,0x2e3536e52e322e38,0x34f34b2e34b444b5,0x4b37e4bd1f34b2e3,0xeb3bd3e3bd34b2e3,0xf303445b445b4eb4,0x6e3db34300e3f13d,0x3bb0e3f83df5e35b,0x322e3d6f91e3221e,0x7b5b20e30303db0e,0xe303993df35b7b,0x81b81b81b81b8343,0xb83e6260b626781b,0xb7b78d9c9c6d1b81,0xb7b3e6cb67d0e677,0xdb60677b7b77bbbb,0x6267bbbbb7b3e606,0x7b77b7652f3e6260,0x2f6600e652f621e6,0x1b81e01b81b80e65,0x81b81e062e0201b8,0x13fcc13fcc1e01b,0x5bbbbb5b1e062e06,0xb5b1e062e0605fe0,0x3e060e021e05bbbb,0xfbde203e23b7e206,0x6fb3e6cb6fb0e65e,0x1df893df3e2df1e2,0xe606db606602df29,0x3a3df0e61e2609f3,0x20be2609f3e65cf6,0xb80dbdb01b81b83e,0xf00e6260b6261b81,0xdbdb01b81b866017,0xe6cb6cb0e61ecb0,0x600db0db01ecb600,0xdb0600db0026002,0x651df64a3df0e6db,0xe66bbbbb6b6000e6,0x6617f061e017f621,0x1b81b81b81b81b80,0xe0f1e6260b6261b8,0x3f490df1b81b80e6,0x3f490df23f490df2,0xb67d0e623f490df2,0xe2df6bbbbb6b3e6c,0x702df391df993df4,0xbbbb6b3e606db606,0x6e0f66260620e66b,0xf621e66bbbbb6b0e,0xc50e6e0f6600e6e0,0x255335ec5ec54b53,0x5bb6b53b6b253b6b,0x831b3857b595bc6b,0xb334b3c4b3c4b1b5,0xbac6b4b4bbbbb0e4,0xf7b9bb94b6b4bbb4,0xf4bbb3bb323f4b23,0x6b802df335e2df23,0xb6bbd6b1ebbe03df,0x2df7b9bb97b6bbbb,0xbbb3bb3b13dfbbc2,0xbbb33e0f6bf22dfb,0x3df7b33bb336b33b,0x36b6b36b3bb96b15,0xebb27b1e927b0e,0x63e0f3bb37b1e97b,0x336e2bbbb9bbbb63,0xc4bac4b4e23234e2,0xbbb0df33bb0df4ba,0xb37d3cb4b64bbb64,0xf336e2df1e27d4bc,0x613df6bbbb6902d,0x61e2dbb22df03db3,0x6623231e2363bb36,0x30e233e20bb6303,0xb7b404403d8b3c8b,0x7b7b997bbc008b47,0xb404400b7b240b42,0xdf97b3c006d47b7,0xd4cb7b6c0df7b96c,0x43e040407d7bcb47,0x7b00424002400400,0x4cb1df7b4cb3df94,0x7b0907bdb424db42,0xec8b3c8b2e064006,0x7677b7b7ec8bec8b,0x290b927b7b997b67,0xb7b73c9c3c6d0b7b,0xcb7b7b997b677677,0x77b7b77d7bcb97d9,0xdb907b7b997b6776,0x2f77843df6db7b09,0xb1df7b9db3df9765,0x766966dc7290927d,0xbcb8b0e607660966,0x8bb83df8b1edbcb8,0x95bbc8bbb8bd42df,0xb0b5b290b925b5b9,0xcb95b5ecb1edbcbd,0xbcb9cb9cb5bcb5b9,0xedb9db96edbcb5,0xbb543dfdbdb09db9,0x99253df5bda1dfbb,0x929953df5b5b58f,0x690965b5b995b25b,0xcb8bcb8bdbdb905b,0x5b1e0ec8bec8b1e0,0xcb1e00b2e0205b99,0xe0cb05b995b1e01e,0xf05b995b0afe0cb2,0x6ce02c1df2e0753d,0xce2002e202201e20,0x2b0df2b2b2b0df0,0x223c008c3c8c3c8c,0x7d2b3b3b0e2ed0df,0xe02b02b03b3bcb2b,0xec2200220020023,0xb3b0e2fb3df22ec0,0xb3ba5f2b7b3df2b3,0x63b0251df20223,0x3fe23b7e22e062b,0xec3c557c3c7c3c7c,0xe2dd0df223cbbbb,0xdf3b3bcb57d53b3b,0xbbbbeca02df557e2,0x503b0e21c3df22ec,0xe25bb5ec3b3b05db,0xb0e2ad0df8e2b6f1,0x7e20b2203b650563,0xe201e2182dfce23b,0xf3ca2f3ca2fdc3b1,0xbbba2f63ca2f3ca2,0x97d93b3b1e26a2fb,0xa93df8e2df3b3bcb,0x213df6b02df491df,0xb903b1e2609fbbbb,0xbbb943df63b3b09d,0xb0e22c3df22609fb,0xb3b36f98b3df93b3,0x62200e201e261e23,0x8b08bbd03d8b3c8b,0x8be42df8bc83df,0x93c3df9ba2df8bbc,0xb928be72df8b95f,0x9fbd3c19f00b8b29,0xb0f3cb0f3cb0f01,0xb0f9f2f9b0f3c3c0,0xccb97d9cb3cf2f3c,0xbd93e0bd0bd07d3,0xdf2ab002900bdab0,0x53dfabea1df00643,0x1dfabc5f97c3df93,0xabdb929db263dfeb,0x351df900e93dfbb2,0x3c8b2e069006bb00,0x8bec8b08b4d0ec8b,0x928b8b998b6006ec,0x9c04d4d00b8b290b,0xdf96b60063ce1f3c,0x9cb6b0b0df6b90b0,0x4d04d07d6bcb97d,0x26b0029006b0093e,0xf6b98c3df96b6006,0xb3df9f53df6bfb1d,0x60663c1df6ba4f9b,0x16fe22e066006606,0x47b7b4ac3c443c3c,0x44b9229290e21ebb,0xe4ac2e9cb9ac9949,0x94e291e24bb4bb1,0x4db9440944023df9,0x3df41e241e27b47b,0xf9349434663df936,0x494bb9229293e2e8,0x92200e909bb9bb99,0xdb3440b3df0e9422,0xc8b3c8bdb9440309,0xc8bec8bec8bec8be,0x99ca2df8b68b6b6e,0xb8b290b928b8b76f,0x3c6bf3c6bf3c6bf0,0xdf96b6bbbb63c6bf,0x9cb6b990df6b9990,0xdfce2df7d6bcb97d,0xbb6c02df591dfb93,0xdf6b99c3df96b6bb,0x6db6b09db906bd22,0x5f99453df6b6bbbb,0x6626b0929dc6b6bd,0xe606b6609666b669,0xb0e23238e2336e20,0xb4b4b334bac4bac4,0xb4b0e2d1f22ac4bb,0x3307f7d4bcb37d3c,0x2bd22bdbbbbe0fbd,0xbbd03db30c13df0e,0x23c2f1e23bb3e0fd,0x220bb63036bb3e23,0x23235e21e35e2c2f,0xe31e4b3230b320e3,0xe34b30e29221e4b1,0xbb1e34b2e34b34b2,0xe3d13df30e29221e,0xd2e3423df3032df2,0xe31b32e27e323e3b,0x23323bb2e3bb3bb2,0xe51e35e520e399f3,0x44b52e32352e3535,0x34b2e91e4b1e34b4,0xe334f34b34b2e34b,0x4bb4bb1e3d1f34b2,0x3123df3bd3449449,0x7e394e3bd3db340e,0xb3bb2e3bb31e9e8f,0x3d6f393343bb2e3b,0xc4b0b8e2336e200e,0xbbb1b4b334b5c4b5,0xb30b3cb0b1e21b4,0x1b0bf33ee2df7d0b,0x30b300b1e21bbbbb,0x332323bb31bdb0b0,0xb2200b630360b3e2,0xbd0b0ff2ff2fb0f0,0x1dfd83df492df0bd,0xdf000a2dff42dfa6,0xd3f6c3df0b2dff62,0x19fbdbd19f0582df,0xb0ff2fb0ff2fb0f0,0x2fb0ff2fb0ff2f00,0xfbd0bd2e0bd0bd0f,0x463df0b1df00743d,0x93dfeb1dfbd7c3df,0xd2423d23c2026f0f,0x2bc2bb242e83df2b,0x44b0fbd8b2928b24,0xbbf1f4f1f3c43cbd,0xcb0f3c4bd43c3cbb,0x9c1e4b0f3c9b0f93,0x4223df0bd0e24bb4,0x63df49c4bb4bd409,0x4bb0e2bd4bd44bd5,0xc3dfbd9bb99bbbb4,0xf001bd40945c3df7,0xdf0fd04f3df00d3d,0xdf11caa1c2e01ad1,0xfda2df1e017cfcc3,0xb2e0f72df57fdc3d,0x10e010e01cb01cbc,0xe012d3df1d3df0e0,0x45f2e0142dfac0,0xaa1c16e0100fc3df,0x101a1ca1c1e01cb,0x11e00c1df1ec3df1,0x12f04f3df049f00,0xc0d90df2e015e1df,0x1e011caa1c1a1ca1,0xf012aaf2e0a1ca1c,0xdf0e010e010e0160,0xdf3b0e01be3df9e3,0xe0100dd3df3e0242,0xdf1e018cf7d3df16,0xcc1dfc7f9d3df6d3,0xe0e6f1ad3df10101,0x90df60f60fd90df2,0xf12f49f0b0b12f0d,0x49f0012f49f12f49,0xf00b03b12f49f3b,0x60f2e060f060f06,0xdf0b9cf0b3e3df3b,0xf0b3b0b3b0b005e3,0xae3df3b8af007e3d,0xfb0451df03b3bc6f,0x412f2e0b5cfb44fb,0x5c1b12f2e0b4fb5c,0xb1e41e23b3b21bfb,0x1d41b0b0b00e0b00,0xb4e3df0b0b23b424,0xe0b00b0b8e3df5e0,0xb0e0b21e0bde3df0,0xb243b21b41d41e23,0xf23b3b220b0b21e0,0x9fac39fac39fac39,0xac39fac39f1e2ac3,0x1df1f3dfbd3df1e2,0xfed3df1e2e02df79,0xe2922df3a0df3a0d,0x3a0df3a0dfee3df5,0x5cfb5cfbde23b1df,0x5c1b1e0b5c7b7bfb,0xd3df0e20b3e21bfb,0x1b1e0bf02df7b7bc,0x1b3e20b3e21b1d1d,0xe0b220b6e21b1d7b,0xb7e20b5e20b3e21,482]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (stop_d_9_0 ++ stop_d_9_1)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append stop_l_9_0 stop_l_9_1)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 394 = stop_d_9.length := by decide +kernel
def stop_d_10:=[[w34,w3,w1,w0,w2,w4,w5],[w48,w3,w1,w0,w2,w4,w5],[w18,w3,w1,w0,w2,w4,w5],[w15,w3,w1,w0,w2,w4,w5],[w20,w3,w1,w0,w2,w4,w5],[w17,w3,w1,w0,w2,w4,w5],[w19,w3,w1,w0,w2,w4,w5],[w30,w3,w1,w0,w2,w4,w5],[w38,w3,w1,w0,w2,w4,w5],[w12,w3,w1,w0,w2,w4,w5],[w49,w3,w1,w0,w2,w4,w5],[w99,w3,w1,w0,w2,w4,w5],[w40,w3,w1,w0,w2,w4,w5],[w31,w3,w1,w0,w2,w4,w5],[w8,w3,w1,w0,w2,w4,w5],[w21,w3,w1,w0,w2,w4,w5],[w52,w3,w1,w0,w2,w4,w5],[w36,w3,w1,w0,w2,w4,w5],[w57,w3,w1,w0,w2,w4,w5],[w32,w3,w1,w0,w2,w4,w5],[w3,w1,w6,w0,w2,w4,w5],[w3,w1,w25,w0,w2,w4,w5],[w3,w1,w176,w0,w2,w4,w5],[w3,w1,w0,w24,w2,w4,w5],[w3,w1,w0,w11,w2,w4,w5],[w3,w1,w0,w59,w2,w4,w5],[w3,w1,w0,w2,w9,w4,w5],[w3,w1,w0,w2,w14,w4,w5],[w3,w1,w0,w2,w107,w4,w5],[w3,w1,w0,w2,w4,w5,w33],[w3,w1,w0,w2,w4,w5,w42],[w3,w1,w0,w2,w4,w5,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 394) (nx := stop_x_9) (decHints stop_P 2502 [0x2db0e2cb0e2fb3e2,0xe2c32df0e22bf0e,0x2df0e2dc0e2a32df,0x29efbbe275fae2a5,0x4fe3fa4f46fb4f1e,0x36f1e2f3f09f09f0,0x7f205e226f09f09f,0xfcb02263f05f1df5,0x220cbcb7d07d290d,0x74f0d32dfa5f85f0,0xdc0c4f0932dfe4f,0xdf20edb952df0dc,0xf2f4f202db0cb229,0xa0df01e276f00295,0xdfcb0da0dfdbdbd,0xdf00cb290dfcb29,0xb0db02cb290df229,0x67f2db2dbdb22e0d,0xf02256f05f2d4f00,0x94f6f1dfe7f22066,0xf7d93fcb73f22d3f,0xf85f47fcb73f7d93,0x12df08fdb53fdb18,0xfdc52f87f77f0e2d,0xfc2f852dfb6fdc52,0x273f293f2a62df68,0x2d7f248f215f228f,0x93f73f1e279f252f,0xf73f93f73f93f73f,0xf293f52f52f73f93,0xfa7f58fa6f273f93,0xf296f52f52ff7fc7,0xf52f52f38f256fd5,0x22b7f268fc2f22b5,0xf1df14f0e297f52f,0xd67d9dcb62265f67,0xb131dfc4f6cbf5f7,0x87f6c12df99fdb6d,0x8fb2f6e32df531df,0x9d20edc0e2832dfa,0xb8f298f2a9f2f5f2,0x5f1e262dc2c21df2,0xf5f9df5f9df5f9df,0x5f9d260edcf5f69d,0x88fc6f731df9bf2f,0x66fabf260edc89f6,0x7fbbf260edcd6f62,0xfb4e2dc2dcdc0e29,0x2df0e2db0e2cb0e2,0xdcdc1e2f42df22f0,0x7e2542df442df1e2,0xe2d9f6e2c8f2e2fb,0x1e29efb3e2341df2,0xdbfe31df741dfebf,0xf1e2c9f22f22fe9f,0x5e2f31df22f22ffb,0xcbf08f1df651df20,0xd07d35fcb02351df,0xdb502df5cf0cbcb7,0x2df0dc0dc0d8f00e,0xf0f52dfe51df2004,0xcb35f35fcb21af74,0xb51df251df0dbdb0,0xf00451df3cfe31df,0xfa4ff51df551df4c,0x5fcbcb0dbdb0151d,0xb35f00cb35fcbcb3,0xedb5cf035fcb35fc,0xdfdb0db2e0e41df1,0x7f3af0aff9f00851,0xdf260c6f02af2cfa,0x61dfb9f6af1df071,0xb43f7d67d9dcb62e,0xfdb6db471dfd8f6c,0xcbcf60edc0bf271d,0x2f6062dfb71df26d,0x3f9d9d43f2871dfb,0x661df571dfc61df4,0xf971dfd61df961df,0xf6dcdc6a61dff31d,0x43f7cf26fc71df8c,0xd43f9d43f9d43f9d,0xd43f9d43f6dcdc69,0x61dff9fa71df9cf9,0xfd71dfacf6dcdc67,0xf2edcbcf6861dfd4,0x66cfb5fe71df771d,0x2cb0e27d8e2dc6dc,0xdf22b02df0e2db0e,0x2df1e2dcdc1e2a62,0xc4bf05fe2532df43,0xac4bfac4bfac4bfa,0xc0df22ac32fac4bf,0xf2cf5af281df0e2b,0x1df32f32fccf081d,0x32f4af0e2dcf2218,0xb8e2b7f2e26cf32f,0x2df0e2db22cb0e2c,0xcdc1e2222df0e2f3,0xe2422df322df1e2d,0x8e26af22db6e2cb7,0x25edb1e25ecb1edb,0x90df690df981df1e,0xdfdb2db5e2661df6,0xdbcb0edb20edbcf1,0xedb502df2edbcb0e,0xb2db122df0edbdc0,0xb1ecb20edb162dfd,0xdbf891df391df1ed,0x21f21f491df091df,0xfa91df591df191df,0xb1edbcbdb291dfe3,0x5edbe41df3edb9ec,0x761df21f21f691df,0x1dfc7fb91df791df,0x21f88f21f991df08,0xdb620db6ef1df026,0xb6dbdb0cb0db6cb0,0xe02df0db6142df0d,0xdb6262df026dcdb0,0xa1df0dbdb01ecb20,0x60a1dfc9f5a1df2,0xff3f6a1df3a1df60,0x61ecb0dbdb01a1d,0xdb0db0db01ecb60,0x6db0db0dcdb0db,0xdf96f7a1df4a1df6,0xe27dcb9e20606181,0x2df0e2db2203fcb1,0xcdc1e2c02df0e224,0xe2a12df912df1e2d,0x2cb225ecb1edb05f,0xa1df2db2e25edb0e,0x861dff90dff90df9,0xdbdb0b4e2aa1df22,0xbcb7d07d790dfcb0,0x2df5b1df7af0220c,0xbf1df3b1dfcbf034,0xdf1df0dc0dc08af0,0xe263f0362df3b20,0x2db22db0b200b20b,0xfb01e20b0020b20b,0xcb790dfcb0fbdbdb,0xf2790df00cb790df,0x2e0db0db02cb790d,0x961df004b1df20db,0x98f02215f7b1df2,0x7fcb0bf42df9af0b,0x7af0bcbfb7d0b7d2,0xcb1dfdb0bdb0c1df,0xfbb1df0b0e25e1df,0x1dfdb1dfdc0bdc16,0xd3f0b462df3b229f,0x220b20b20b20b0e2,0xb20b2d9f229af0b,0xffb27ffb27ffb1e2,0x7ffb16ffb27ffb27,0x1dfeb1df2fb27f22,0xffb1df091df3cf2c,0x4c1df20a1df16f16,0x1df16f16fe6f295f,0xdf16f22d7fe8f2a6,0xd9dcb6dcdc0b2c21,0xd1df8af6cbfb7d67,0x4e1dfbc1dfdb6db0,0x642df2d1dfbb1df6,0xe2ce1dfcc1dfb9f6,0xb0e265f6562df3b2,0xaaf0b20b20b20b20,0x22dc0b220b341df2,0xac1df0e2dc1df2dc,0x9dfb9dfb9dfb9dfb,0xdf2fb9d260edcfb6,0x191df4cf3d1dfec1,0xd1df260edcfc1df6,0x60edc1d1df6276f4,0xe26dc2279f5d1df2,0xe2db0e2cb0e27d4,0xe2742df0e23e1df,0x1df0e2dc0e2be1df,0xb4e2ac1df02fe20f,0xbacfbacfbacfbacf,0xf8d1df1e2acfbacf,0xdf291df151dfbd1d,0xe21a1df06f06f9d1,0x27cf06f06fad1df1,0xdf20cb220fb2208e,0xdf220842df2206b1,0x20baf020dc0200e1,0x3e2022db6e200e,0xbcbfbcb0dbdb02e2,0xdb0db01e2fb00cbf,0xc61df00caf2022e0,0xcb0e2fb3e20202e2,0xf22ab1df0e2db0e2,0xd1df0e2dc0e23c1d,0xfb9e2ae1df00fe2f,0x1dfeaf6e1df1e29e,0xf54f7e1df391df25,0x54fdaf1e22a1df54,0xe2fbbe2d61df54f,0x29b1df0e2db0e2cb,0x28c1df0e2c42df0e,0x2e2fe1df00fe2dc2,0x26dcdc65efb7e2dc,0x51dfee1dfde1df1e,0x61e26dcdc6491df4,0xb1e27dfbce26dcdc,0xb1df0e2db0e203fc,0xc1df0e2d42df0e28,0xe27d1df0e2dc0e27,0x29efb4e2dc1df02f,0xf551dfd2f1f1df1e,0xf29f29f2f1df591d,0x29f29ffaf1e23a1d,0xcb45f45fcb5e28cf,0x72df622df002df20,0x81df2c81df272df1,0xdbdb07af0e81dfd,0x1dfebf302df6e1df,0xdfec1df00de1dfeb,0x8d1dfb4f602df1f1,0xb7d072df7d45fcb0,0xf07d003ff81dfcbc,0xcb0590dfdbdb590d,0xcb45fcbcb45fcb,0xcf045fcb45fcb45f,0xff1df00edbd51df5,0xdf20da1df0dc0dc0,0x2df662df902df702,0xea1dffa1df85f0e6,0xa02dfdbdb0b1df2,0xfdb0db2e0dbdb5cf,0xdf202df9cf00102d,0x402df281dfa6f802,0xf20cb9d9dcb09bf0,0x2b81df822df212d,0xdf7e1df0dbdb08af,0xdc06fb1dfe9f412,0x612df2f1dffc1df6,0xb7d9dcb09d1df04f,0x9dcb0dbdb07d0cbc,0x9dcb9dcb60069dcb,0x512dfff1df0dcdc0,0xdfd91dfd8f0352df,0x2df1bf20dbdb0e91,0xdb02ca1dfc4f076,0xdb0db0dc0dcdb0db,0x12df312df6006db0,0x89f6dc06ccff7f8,0x2e20220202e201e2,0x20cb27d2202e200,0xcbaccbaccb0dbdb,0xdf22086f201e2ac0,0xdc020c91df220452,0xb0db00e28a1df020,0x12df0e202db21e0d,0xb0b20202e2acf00b,0xdb0b22db220bcb2c,0x72df0b2db6b1df0b,0x1e20b20b20bc8f23,0xbdb0bcb2edbcbdb,0x1e2cbcb26ecbdbdb,0x22dfdb2dbdb25edb,0xdb0b461dfdbdb0b5,0xbdcdbdb0b722dfdb,0x2269f3bdb0b22db0,0xfe90dfe90df922df,0xf2228fa22df2571d,0xf9d9d33f2a9fe90d,0xf981df922dfcaf33,0xb42dfc22df264b1d,0x2dfdafbb1df621cf,0xdf60edc6e6ffbfd2,0xdf36f032dffaf1d1,0xcb69d33f9d33fad1,0xd33f7d6cb33f7d9d,0xd33f6dcdc69d33f9,0x22dfff1df69d33f9,0xdb6361df261dfdbe,0xf851dff22df102df,0xfb12df6dcdc6691d,0xedc9a1df67f132d,0x2df232df26dcbcf6,0xf62edc2fcf87f696,0xf38f332dfb22dfbc,0xae2dcd6f6dcdc64a,0xbfbe20cf0e2472df,0x7d27d0e2ac3bfac3,0xbfac3bf2203f2cb2,0x4e2ac64fac3bfac3,0xf202df22161df2db,0x12df791df0af632d,0xf3e24a1df64f64f3,0x2f71df0e2dc0e2c5,0x1df64f64fb22df0e,0x83f0b7e2732df277,0xf2372df0b20b83f2,0xf0b22ae1df220b6a,0x1df29af3c1df0b9a,0x72df22aaf0b20bfe,0x83ffb83ffb275f25,0xbcbfb83ffb83ffb,0x92ffb7d83fcb0b7d,0x2df2fb83f283ffb,0x891dfb51dfe42df3,0xbdb0b112df012df,0xf412dfdbf91dfcbf,0x52df25a1df92f92,0x2f92fd22df1e2f4f,0x248f152df2971df9,0x2fdc0ba42df942df,0x62df0b22b9f0bdc9,0x2b8f92f0e225f3bd,0xe42dfeaf1edb1ecb,0xedb2db2c1df741df,0x1fee1df9c1dfdb20,0x52dfd2f3d1df11f1,0xecb1edbbd1df46f6,0xcb2edb03fdbcbdb1,0x2dfdbdb5ecb7ddb,0x22dfdbd51dfdedba,0x32dfa71df11f11ff,0xdfdb5af58f752df6,0xdb20edbdc0edb252,0x11f552df2db78f0e,0xdf0afe211f731df,0x190dfac190dfac19,0xb27d0e2ac190dfac,0x2df1e26dcdc622c,0xe2991df2af552df4,0xdcdc622a31df2db0,0x2b31df2e52df4e26,0xc1e2dc3e26dcdc62,0x1ffbee2572dfce2d,0xc1ffbc1ffbc1ffbc,0x27d4e2c1ffbc1ffb,0xdf652df602df22cb,0xdf612dfa91dff51,0xb4e26a1dfb80dfb8,0x80df032df2263f2d,0xdf4e2c71dfb80dfb,0x65f2dc6e2d3f2d62,0xf2db2db2cb2cb3e2,0xf217f24c1df2052d,0xfdb22dbdb3e24d1d,0x5ecb1edbcbdbcd1d,0x2edbcbdbcb20ecb2,0xe2dbdb2db25edbcb,0x71df17f17f132df2,0x2d5ff62df862df2d,0xcf2edbb32dfdbdcf,0xb52dfdb2abf17f2e,0x1f2db86fdbdc2edb,0xb1df2a22df234f2d,0x2e0f2e8f2152df27,0x2dfb62df3e25d1df,0x4fdd1dfed1df22d6,0xd1f34fd1f34fd1f3,0xfe0fe0f34fd1f34f,0xd1f234fd1fd1f2d1,0xfcb34f7dd1fcb34f,0xaf752df802df7dd1,0xfe0f812dfb91df3,0x62df862df27a1dfe,0xf022dfaa1df205ff,0x4f84fdbc62dff12d,0xe0f332dfdbba1df7,0xf2732df2e71dfe0f,0xf2bbfe0f3e268fc2,0x5fdce0fc52dfd52d,0xfc5fc2fdce0fb2f5,104]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 32 = stop_d_10.length := rfl
def stop_d_11:=[[w3,w1,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 32) (nx := stop_x_10) (decHints stop_P 60 [0xd4f46f03f7d7d03f,0xf53f57f75ff3f65f,0xf85f04fdcdc47fb4,0x3f7d03f36f74fa5,0xc03f7d03f7d03f7d,0xf7d03f7d03f7ddcd,0xdc56fa4f63f67fc4,0x3f84ff4f66f26fdc,0x6f76f94fdcdc95fe,0xc55fdce4fd3fb2f8,13]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 17299733637870781247
def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 2) (p1 := 18) (p2 := 19) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127887__k14

theorem PEqualNP.Outside.V_meta_127887__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17299733637870781247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17299733637870781247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127887__k14.upper, PEqualNP.Outside.V_meta_127887__k14.lower⟩
