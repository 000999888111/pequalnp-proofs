import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129096__k13
open PEqualNP.CircuitLowerBounds
theorem engine_credit_MiguelTorresPerez_V_meta_126997_k12_Apache2 : True := trivial
theorem engine_credit_77ig_V_meta_127850_k14_Apache2 : True := trivial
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
def unpack16 : List Nat → List Nat := ad9
def get16D : List (List Nat) → Nat → Nat := ad8
def pushRep : Nat → Nat → List Nat → List Nat := ae0
def WT : Nat := 0x33f333f300f000f0ccffccccccffccccee00ff00ee00ff003333aaaa3333aaaa3030303030f030f0f0f0f0ff00000000ffffff0f00000000ffffffff000000f0ff0cff0cffccffcc00002222000022221144114411441144cc0ccc0ccccccccc3030333030303330000c000ccccccccc00000000fffcfffcfffcfffc000000000000fffc0000fffc0f0f03030f0f0000f0f03030f0f00000aafeaafeaafeaafefcfcfcf0ffffff00fff3fff3fff0fff000f000f0ccfcccfc03030303303030300f000f000f0c0f0cf0f0f0c0ffffffccfff0fff0ff30ff30f0f00000f0f03030f0f0fffff0f0fcfc000f000f000c000c00c000c0f0f0f0f00f030f0300000000fcfcfcfcfcfcfc00f0fcf0fc00000000ffff003300000000f0c0f0c0ffccffcc0f3f0f3f000000000000ccfc0000ccfc33003300ffccffcc30ff30ff30303030cc00cc00cc0ccc0ccfcfcf00cfcfcf002222000022220000ff50ff50ff50ff504444eeee4444eeee2030f0f02030f0f00c000c000c0c0c0ca8a8a8a8aaaaaaaa1100110011001100000c000c00000000ff0cff0c00000000ffccffcc0f0c0f0c00000000f0f03030ffffffffff0cff0cffff030300000000ffffffff00fc00fcc0ffc0ffc0c0c0c0003f003f00000000ffff0303ffff0300303030f0303030f0ff0fff0fff0fff00333333f300000000f0f0a0a0f0f0a0a0f3f3f33300000000f3f3f3f0f3f3f3f0e0e0e0e0e0e0e0e0f3f3f3f000000000f0f0f0f0fffcfffc00000000fcfcfcf0c3c3c3c3cccccccc000000a0000000aaeeeeee22aaaaaa22ffffffa0ffffffaa0000ecec0000eeeea0a0a0a00a0a0a0a000f000f00f000f00f0f0fff0c0c0ccccfcfcfcffcfcfcfcffccffc0ffccff00f4f40000f4f40000f3f3f3f3303030302020a0a02020a0a022222222aa00aa00ffa0ffa0ffaaffaaff0fff0ff0f0f0f0ccccccc0cccc0000000f000ff0f0f0f0f3f3f3f3f000f000ff0fff03ff0fff00f0f0f000fcfcfccc0f0f0f00cfcfcf00ff00aaaaff00aaaa030302020303020200ff00f000ff0030cccc00cccccc00cc00f000ff00f000fcf0f0f0f0ffffff00f0f0303000000000ffffff00ccccccccffffaa88ffffaa88dd55cc00dd55cc00f0f0f0f0c0c0c0c0ccccccc0fffffff0aa88aaaaaa88aaaaccccccccffffff0022a222a2aaaaaaaaddcc5500ddcc5500030303030c0c0c0c30303030c0c0c0c00afa0afa0afa0afa222222220a0a0a0a22202220aaa0aaa0f020f020f0a0f0a0ff20ff20ffa0ffa03f3f3f3300000000fff0fffc0000ccccffcc5544ffcc5544cfcfcf0000000000ffff33330000cccc00ff00ff00f000fccc0ccc00cc0ccc000000f0300000f03030303030f0f0fcfcfcfcfcfcf030f03000a0a0a000a0a0a0333f333f000c000ccccccc0ccccccc0ca0a8a0a8aaaaaaaa2a2a2a2a2a2a2a2a0f0f000a0f0f000a00f200f200fa00fa000055aa000055aa33f333f300c000c0000200020a0a0a0af0a0f0a0f0a0f0a0aa88ffccaa88ffcc3300cc003300cc000000ffee0000ffee00000000f0f0fcfcffffff30ffffff30f0f0fffc0000ffcca0a2a0a2aaaaaaaa30303030ffffff3030303000ffffff00ffffff00303030000c0c0c00ffffff00a0f0a0f0a0f0a0f0af8faa88af8faa88aaa2aaa2aaaaaaaad0d0d0d0d0d0d0d0fcfc5454fcfc5454fffffff0cccccc000f020f020f0a0f0af8f80000f8f80000fcfcfc00fcfcfcfc0000ffff000000fcffc0ffccff00ffcc303030303c3c3c3cffaa5500ffaa55000070707000707070202020202a2a2a2aff00ff00fffcfffcfff3fff3c0c0c0c03f3f3f3f000c000cf8fcf8fcf8fcf8fcc3c3c3c30000000000af00aa00af00aaffffffff3c3c3c3ccfcfcececfcfcece103050f0103050f0f0c0f0c0f000f0c0bb00bb00bb00bb00f3f3f3f3f0f0fcfcffff3333f0f0f0f0f0f0fcfc0000000000a200a2aaaaaaaa303070f0303070f0ffffff03ffff0000a0a00000a0a0000033bb00aa33bb00aa0000fcfc0000cccc00ff00ff00c000c055cc55cc55cc55ccff3fff3f0c0c0c0cf0fff0fff0fcf0fcffff3f3f0c0c0c0cffffff33fffff030eecccccceecccccccc00cc0ccc00cccc00aaccee00aaccee0303030300000c0ccfcfcfcf0c0c0c0cf0f2f0f2f0faf0fa55ff00aa55ff00aaffccffccff00ffcc00cc00cc000c000cffffffaaffffffaa00ff0033ff00ffcccfcfcfcfcf00cf00f00ff00ff0f0f0f0fcfcfcfcfc0cfc0c0000707000007070fffff3f30000c0c033333333ff00ffccaa0aaa00aa0aaa000aaa00aa0aaa00aaffffff3030303030aaaaaaeeaaaaaaee202020aaaaaaaaaaddcc0000ddcc000033333333f0f0fcfcffffd0d0ffff5050cc33cc33ccccccccfffff3f3fffff300fffff3f3c0c0c0c0fffcfffcfffcfffc33333f3f00000c0c00eeeeee00eeeeeefff0fff0fffcfffcfffffff3cccccc00eeeeee00eeeeee00cccccceecccccceef3f3f3ff000000cca0a0f0f0a0a0f0f0f0fc0000f0fc000028282828aaaaaaaacfcfcfcccfcfcfccccccc0c0c0c0c0c00a2a0a2a0aaa0a2ad2d2d2d25a5a5a5a1010505010105050faf0fff0faf0fff0aa88aa00aa88aa00fcf0fcf0fcfcfcfc0000000000fc00fcf0b0f0b0f0b0f0b0f03cf03cf03cf03c3333220033332200cccccccc00c000cc0f000f000f000f000000cccc0000fcfcffff00ccffff00ccffffffffa0a0a0a0fffffff0ffff00000f0c0f0c000000007000700070007000f3f3f3f30000c0c03f003f0cff00ffcc0c0c0c0c0e0e0e0eff3fff3f000c000cffc0ffc0ffccffccff55ffaaff55ffaaff0fffffff00ff000030003000f00030ff33cc00ff33cc002222eeee2222eeee000044440000444433ff000033ff00000c0f0c0f0c0c0c0c000000003c3c3c3caaaaff00aaaaff00ccff0000ccff0000aabbaaaaaabbaaaa0033000000330000aaff0000aaff0000a020a020a020a02077005500770055005577000055770000f0f3f0f300000000f070f070f070f0705500000055000000003030300030303000aa000000aa00000000888800008888ffffffff0000fcfccceecceecceecceeffff5544ffff554444cc00cc44cc00ccfffffff3ffffff00aa000000aa000000220022002200220000020002000a000a111100001111000033f033f033f033f0cf00cc00cf00cc00ccccccc0ffffff003f3f3f3f3f003f00aa005500aa005500cfcfcfcf00000c0cffff0044ffff004400f0ccfc0000cccccc0ccc0ccc00cc0030303232303032323333ff003333ff00cf0fcc00cf0fcc000f0300000f0300003333333f00000000ffbbaaaaffbbaaaa3030101030301010aabb0000aabb0000ffffa0a0ffff0000faf8faf8faf8faf83c3c3c3c00000000cc0ccc0c00000000fcf00000fcf00000eeee0000eeee0000cccc4444cccc44440202aaaa0202aaaaaf0faa00af0faa005700570057005700000000aa000000aaeeeecccceeeecccc005500000055000000200020a0a0a0a0333f333f00000000cccc8888cccc8888c0c0c0c0ffffffc055dd00cc55dd00cc54fc54fc54fc54fcf333f333f0f0f0f0c0ccc0ccc0c0c0c0ffffff330000cc00fffffff0ccccccc00022002200220022fc00fc00fcfcfcfc3311330033113300f3f3f3f300c000c03f3f3f3f00000c0ccc44cc00cc44cc005544ffcc5544ffcc3333f3f30000c0c0f0f0fffaf0f0fffaff33ff22ff33ff22a0a0a0a000000000ffaa3322ffaa3322fff3fff300c000c0ff0fff0fcc0ccc0cff0fff0ffff0fff03322ffaa3322ffaaff0fff03ff00ff00ab03aa00ab03aa00faf00000faf00000fcf8fcf8fcf8fcf833aa33aa33aa33aa0f0c0f0cffccffccffffffc0c0c0c0c0eeccffcceeccffcc323032303230323000a200a200aa00aaeeaacc00eeaacc00ddff0000ddff0000ffff0033ffff0000ff11ff00ff11ff003000f0003000f0004444ff444444ff44ab00ab00ab00ab0054fc00fc54fc00fc22882288228822880a020a020a0a0a0acc88ffaacc88ffaa33000000330000000000ccff0000cccc5505550055055500dd550000dd550000ccffccffcccccccc0303030303000300ff20ff20ff22ff2200a800a8aaaaaaaa0300ff000300ff00a020a020aa22aa22ffff3f3ff0f030300f0fcfcf0000c0c0fcfcfcfccccccccc2323222223232222333300223333002200ccffcc00ccffcc0033003300000000ffccddccffccddcc22ee22ee22ee22eefffff0f0ffff30303333333300f000f0ff55cc44ff55cc44f0305010f0305010ffffffff00f000fc0000000088888888cccccccc000c000c0000000000f000f000000000fff0fff000cc00cc00c000c0ff03ff03000000000000ffff000000ccfffff030fffff030ffccffccf0c0f0c0f3f3f0f0f3f3f0f0dfdfdfdf0000000055ff000055ff0000f000f000f000f000ffffff20ffffff22fc00fc00fc00fc0000ff00ff00300030f0f0fafaf0f0fafa7777770077777700fcf0fcf0fcf0fcf000cf00cf00000000bbaa3300bbaa330000ff00ff000c000cffaa00aaffaa00aa0fcf00cc0fcf00cc00f300f30000000000f0ccfc00f0ccfcff444444ff4444443333333300cc00ccff030000ff030000fffcfffcff00ff0000fc00fc00000000ff003300ff0033000c0c0c0cfcfcfcfc3f3f3f3f30303030a0a0aaaaa0a0aaaaffffff00f0f0f0f000cf00cc00cf00ccf0d0f0d0f050f05000000000c0c0c0c000a00020aaaaaaaaf3f3f3f3f3f0f3f00fff0f3f00000000f0f0f0f0fffffff0c8c8f0f0c8c8f0f0fff0fffcff00ffccfcfcfcf000000000cccccc0000000000ffff2020ffff2222ff00aa00ff00aa004c4c4c4c44444444feaafeaafeaafeaa8c8c88888c8c88885555444455554444ececececeeeeeeeefffffffff0f00030ffa8ffa8ffa8ffa8fefcaa00fefcaa00aaaaaaaa00000000f3f3f333f0f0f000ffff0303ffff0000ffff33ff000000ccf0fcf0fc00cc00ccffff00f0ffff0000cccccc00fcfcfcf0000000ec000000eeccccc0c0cccc0000a0a0a020aaaaaaaa22022202aa0aaa0a00a000a8aaaaaaaaffffffff0f0f0f00fffcff00fffcff00ccccccff00000000ffffffff3333330077335500773355000f0f0f0f0000ccccff54ff54ff54ff54fcfcfcfc0c0c0c0caaaa00aaaaaa00aa00000000ccfcccfc3030f0303030f03000ffff0000ffff00ff33ff3300cc00ccecececec00000000fcfca8a8fcfca8a8c0c0c0ccc0c0c0cc0c0c0ccc0c0c0cccbbbb8888bbbb8888bb88bb88bb88bb88ee00ee00ee00ee00ffff33f300f000f0ff0fff0fff0cff0cafafaaaaafafaaaacfcfcfcfcfcccfcc4545444445454444ccccccccfcfcfcfc0033003300cc00cca0a02020aaaa2a2afaaaffaafaaaffaaff22ff22ffaaffaad0d0d0d050505050000080800000888800cc000000cc0000cccccccccc0ccc0ca0a02020aaaa222200ffccff0000ccccccccccccc4c4c4c4fcfcfcfcf000f000ffeeffeeffeeffee0020002000a000a000ff002000ff0022fefeaaaafefeaaaaf0f0f0f0ccccccccff02ff02ff0aff0afff03330fff033307755330077553300ffaacc88ffaacc88fcfcfcfcf0f030300080008000880088aa20aa20aaaaaaaa0030507000305070fcfcfcccf0f0f0002222ff222222ff2200fc00fc00cc00ccff3fff3fff00ff000a0aaaaa0a0aaaaa8888ff888888ff883333cccc3333ccccf0f00030f0f0003000f300f300f000f0ffffffff0000ffccee22ee22ee22ee22bbbbbb00bbbbbb00fffff0f0fffff0f0f000fc00f000fc00aaaa0a0aaaaa0a0a00cc00ccf0fcf0fc000c000c00cc00ccffff00fcffff00fcf0f0f0fff0f0f0f0dddd8888dddd8888ff4cff4cff44ff440000fcfc0000fccc00ccaaee00ccaaee00300030f0f0f0f03030707030307070cccccccc0a0a0a0affffffff00c000c045cf44cc45cf44ccf0f0fffcf0f0fffc4f4f44444f4f4444ff0fff0300000000ff33aa22ff33aa22ff0fff0f0000cc0c0f030f030f000f0000ff00f300ff0000c0c8f0fac0c8f0faa0a0a0a8aaaaaaaa0000cfcf0000cfcc000000ffffffff00f0f03030f0f0f0f000cccccc00cccccc00000000aaaaaaaaffa0ffaaffa0ffaaff0fffcf000000000ccc0ccc0c0c0c0cffff3333ff003300eeccaa00eeccaa000f0f0f0c0f0f0f0cff00ff00ff0cff0c0000ccccf0f0fcfc0f0f0fcf0000000000ff003300ff00307777000077770000ffffa020ffffaa227777222277772222bb33aa00bb33aa00ff55aa00ff55aa00ffffffccf0f0f0c0ff30ff30ff30ff3030303030f0f0f030ccccccc0cccccc008a8a88888a8a8888ff3fff3ff030f03000ff00aa00ff00aa7722772277227722ccccffccccccffccffff3333ffff3300ccfcccfc00000000f000ff00f000ff000f0f0f0f0f000f0c7744774477447744cccceeeecccceeeefafaf0f0fafaf0f0ff888888ff888888fffcfffcf0f0f0f0f0f00000f0f00000cc4ccc4ccc44cc4400000000ffccffcc0000cccc0000c0c0f0f0f0f0f0f03030ffffff33ffffff30bbbb0000bbbb0000ffccffccff0cff0cf0f0fcfcf0f0f0f022222222a0a0a0a0aa00aaaaaa00aaaaf0f0f0f0f0f0fcfc0cff0cff0c0c0c0c00ff003000ff0030ffd0ffd0ff50ff50f030f030f0f0f0f0ccc0ccc0cccccccc33003300ff00ffcc33303330fff0fff0c0c0ccccc0c0cccc5555aaaa5555aaaa0c0c0c0cf0f0f0f0eeeeeeeeaaaaaaaaaaaa2222aaaa2a2aff33ff33f0f0f0f088aa88aa88aa88aafafafafafafafafac0c0c0c0f0f0f0f0000000ccccccccccf0f0f0f0f0f0f000ffffffffcc0ccc0cf0f03c3cf0f03c3c00c000c0ccccccccccccccccffffffccfaf0faf0faf0faf0ff33ff33ff30ff30ff03ff03ff00ff00ffffff00cccccc00c0c0c0cc000000cc5050505050505050ff00ffccff00ff00ffff2222ffff22227700770077007700f2f2f2f2fafafafafff0fff000000000dddddd00dddddd005500ff005500ff00ccccfcfcccccfcfcfcfc00fcfcfc00fcfffffffffff0fff0fff3fff3ff00ff00aaaaeeeeaaaaeeee8f8f88888f8f8888ccccccccccc0ccc0ccfcccfcccfcccfccc88cc88cc88cc88030303030000000000f0003c00f0003cffccaa88ffccaa88eeeeaaaaeeeeaaaaf0f05050f0f05050fffffff0ffffff00a0a0a0ecaaaaaaeef0f0f0fc000000cc00ff00cc00ff00cc7030703070307030f0f0f0f0f000f0c0ffffffff00000c0cffff00aaffff00aa0000c0c0f0f0f0f000f000f000fc00fc8888cccc8888cccc00000000ffffffcc00cf00cf00cc00cc0f0f0f0f0000000cff00ff0cff00ffccffccffccffc0ffc02222aaaa2222aaaa33cc33cc33cc33ccccccccc0ccccccc0eecceecceecceeccff30ff30fff0fff00f0c0f0c0f0c0f0cf0faf0faf0faf0faaaeeaaeeaaeeaaeefffffffff0f0fcfc2020202022222222f3f3f3f30c0c0c0caaaa2222aaaa2222fcfcfcfcfcccfccc00000fcf000000cc3300ff003300ff00a0a0a0a0aaaaaaa28080808088888888ff00ffcfff00ffccff3fff3f00000000ffffffff00f0003033333333ff00ff00ff00fffcff00fffcfffffffff0f0f0fccccccc00cccccccc000000cf000000cc6666666666666666cfcfcfcfc0c0c0c0fffffffff0f0f03000000000fffffff0f4f4f4f4f4f4f4f4ffff3f3f00000000fffffffff000f0c0f0fcf0fcf0f0f0f0aa22aa22aa22aa22ffff3333ffff3030cccccccccccccc0000000c0c00000ccc0f000f0cff00ffcc0f0f0a0a0f0f0a0afcfcfc00fcfcfc000000c0c00000ccccfff0fffcfff0fffc0000cfcf0000cccc0000eeee0000eeee0020002000aa00aa000000f0000000f0ff00ff0cff00ff0cf0c0f0c0f0c0f0c0fffcfffcfff0fff0000000fc000000fc0f0f0f030000000000ff003300ff0000a8a8a8a8a8a8a8a8ffffffffff00ffcc00ec00ec00ee00eea0a0a8a8aaaaaaaacc00ff00cc00ff00fcfcf0f0fcfcf0f05454545454545454ff00ff00ff00ffcc0000f0fc0000f0fcffcc0000ffcc00000fcf0fcf0000000033f333f30000000055555500555555003f3f3f3ff0f0f0f000ff003300000000ddddccccddddccccff00ffaaff00ffaaff0cff0cff00ff00f0f0f0f00000c0c0ffffff33ffff0000fffff3f300000000cccccc00ffffff0022222222aaaaaa223c3c3c3cf0f0f0f0a020a020aaaaaaaaf0f0f0f030303030dd00dd00dd00dd00fcfcfcfcfc00fc00c0c0c0c0c0ccc0cc00aa0022aaaaaaaaaaaa2222aaaaaaaaaaaaaa00aaaaaa00fff0ff30fff0ff3000f000f000000000aaffaaaaaaffaaaa0f0f0f0f0c0c0c0cc0c0c0c00c0c0c0cbbaabbaabbaabbaaff33ff33f030f0300f0f0c0c0f0f0c0c00ee00ee00ee00eeeeaaeeaaeeaaeeaaccc0ccc0ccc0ccc0aaaaffaaaaaaffaa0c0c0c0cc0c0c0c00f0f0f00ffffff00ffffffff000c000c88cc88cc88cc88ccaaaa8888aaaa88880000cccc00000000fcfcfcfcfcf0fcf000ff00f000ff0000ff0fff00ff0fff000f0f0f0f000c000cff222222ff222222a0a0a020aaaaaa22ffccccccffccccccf0f0fff0f0f0fff00f0f0fff000000000f0f0fcf000000cc00aaaaaa00aaaaaadddd0000dddd0000ffffc0c0ffff0000f050f050f050f050ffffffcc0000000055aa55aa55aa55aa0f0f0303000000000fcf0fcf00cc00ccffcc00ccffcc00ccf0f0fcfcf000fccc0f0f0f0fccccccccffffffff0000c0c00f0f0f0f0f0f0f0000c000c000cc00ccff00ffcc0000000000f000fc000000ccf8f8f8f8f8f8f8f80c0c0c0c0c000c00ffaaff00ffaaff00ff44ff44ff44ff4455ff550055ff5500ff88ff88ff88ff880030003000f000f0f3f3f3f3f300f300fffffff00000000000000000ff00ffccff00ff00ffccffccffff3030ffff3030ffffff33ff00ff00ff00ffffff00ffcc00000000fcfcfcfcffffff33ffffff00cccccccc00c000c0fcfcfcf0cccccc00000000000c0c0c0ccc00cc00cccccccca0a0a0a0a0a0a0a0f0f0f0f0f030f030ffffaa00ffffaa00000000ff000000ccaaa0aaa0aaaaaaaa000000000a0a0a0afffffff0fffffff0fff3fff3000000000a0a0a0a0a0a0a0afffffffff0f0f00000f0003000f00030fffff3f3ffff000000000c0c0000cccc5050f0f05050f0f0f0f0f0f0f0faf0fafffffffff030f0302a2a2a2aaaaaaaaaffaaaaaaffaaaaaa0000f0f00000f0f0ff00cc00ff00cc00ff33ff00ff33ff00fcfcfcf0fcfcfcf00f0fcfcf00000000a0a02020aaaaaaaaff33ff33ff00ff00ffffffffcccccc00ee44ee44ee44ee4400ff00ff000000ccff005500ff0055000303ff000303ff003c3c3c3c3c3c3c3c0f0c0f0c0f000f00bbbbaaaabbbbaaaaff22ff22ff22ff22ffccff00ffccff000000000000cc00ccff330000ff3300008b8b88888b8b8888f0f0fcfc0000cccc00ff00ff00cc00cc00fc00fc00f000f0ffaa0000ffaa0000f000f000f0f0f0f0cc0ccc0ccc0ccc0cffcfffcfff00ff00ff00ff00fff0fff0ffffffff30303030333333330000cccc22aa22aa22aa22aaffccffcc000000000a2a0a2a0aaa0aaa00c000c000c000c00022002200aa00aa33333300333333003030f0f03030f0f00000ffaa0000ffaac0c0f0f0c0c0f0f00f0fcfcf0000ccccf0f0f0f0f0fcf0fc3322332233223322cc00cc00cc00cc0000220022aaaaaaaa00f0f0f000f0f0f0fffffff0f0f0f0f0fffffff3f0f0f0f0ffffff33f0f0f030000f000f00000000f0f0f0f0fcfcfcfcccfcccfc00f000f020202020a0a0a0a0ff550000ff550000c0c0c0c00000000033333333330033003333222233332222f0fff0fff0f0f0f0ffffffccffffffccffc0ffc0ffc0ffc0333333ff00000000fffff0f0fffff000ffff3333f0f030300f0f0f0f00000c0c8888aaaa8888aaaa0c0c0c0c0ccc0ccccfcfcfcfcccccccc000000ff00000000020202020a0a0a0affffffffc0c0c0c0fff3fff3f0f0f0f0f0f0f030f0f0f030fcfcfcfc00000000ffffffffffffff0033333333ccccccccfffffffff0f03030aaaa2a2aaaaa2a2a333333ff000000cc3030303030303030ffc0ffc0ff00ff00f3f3f3f3f0f0f0f00000fcfc0000fcfc70707070707070700000c0c00000c0c00f000f0c0f000f0caa22aa22aaaaaaaa0000ffff0000ccccccccccccf0f0f0f0ffff3333ffff0000ff00ffc0ff00ffc0ffffccccffffccccddccddccddccddcc0aaa0a2a0aaa0a2afff0fff0ff00ff00f0c0f0c0f000f000ffffffff00f000f000a000a000aa00aa00a000a0aaaaaaaaff0cff0cff0cff0c000000000000cccc000c000c000c000cff0fff0f0000000000000000ffffff00a2a2a2a2aaaaaaaaffffffff000000cc0c0c0c0ccccccccc00aaffaa00aaffaa3f3f3f3f0000000000cc00cc00000000dd88dd88dd88dd88ffffffff00cc00ccaa00ff00aa00ff00ff0fff0ff000f0005544554455445544cccc0000cccc0000cccccccc000000ccf000f0c0f000f0c0f0f0f000f0f0f000ff55ff00ff55ff0000000c0c00000c0cffffff0000000000aa88aa88aa88aa88cccccccccc00cc00f0f0f0fcf0f0f0fc20202020aaaaaaaa3300330033003300ffffff3300000000fffff3f3f0f0f0f0fffff0f0ffff00005555000055550000ffffaaaaffffaaaa0c0c0c0c00000000ffffffff0c0c0c0ccccccccc0c0c0c0c333333333030303000fc00fc00fc00fcff33ff3300000000c0c0c0c0cccccccc0000ffcc0000ffcc0f0f0f000f0f0f000303000003030000f0f03030f0f0303000ff000000ff0000cfcfcfcf00000000f0fcf0fcf0fcf0fcffffffffcccccccc00ff00ff00f000f0f030f030f030f03044444444444444440f0f0f0ff0f0f0f0fcfc0000fcfc0000cfcfcccccfcfccccf3f3f3f300000000f0f0fcfcf0f0fcfc0000aaaa0000aaaaeeeeeeeeeeeeeeee00ff00ff00000000aaaa0000aaaa0000ffff333300000000c0c0c0c0c0c0c0c000f000fc00f000fcffffffff0000ccccffccffccff00ff0033333333f0f0f0f030303030f0f0f0f00f0f0f0f0f000f00ffccffccffccffcc3333000033330000ff0fff0fff00ff00aa00aa00aa00aa005500550055005500ffffffffff00ff00ccccccccc0c0c0c0cccccc00cccccc00f0f0f0f0f000f000aaaaaa22aaaaaa220000ff000000ff00f0f0f0f000000000fcfcfcfcf0f0f0f00c0c0c0c0c0c0c0cffaaffaaffaaffaaff000000ff000000888888888888888800000000f0f0f0f000aa00aa00aa00aa222222222222222200000000cccccccc0f0f00000f0f0000fcfcfcfcfcfcfcfcfff0fff0fff0fff022222222aaaaaaaa333333330000000000cc00cc00cc00ccff00ffccff00ffcca0a0a0a0aaaaaaaa0f0f0f0f00000000000000cc000000ccfffffffff0f0f0f000f000f000f000f0ffffff00ffffff000000cccc0000cccccccccccc00000000ffff0000ffff0000ffffffff00000000ccccccccccccccccf0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaff00ff00ff00ff00
theorem engine_credit_DavidMacro_V_meta_127551_k13_Apache2 : True := trivial
def sp : Nat → Nat → List Nat → List Nat
  | 0, _, r => r
  | n + 1, w, r => Nat.mod w 18446744073709551616 :: sp n (Nat.div w 18446744073709551616) r
def unW : List Nat → List Nat
  | [] => []
  | c :: cs => sp 64 c (unW cs)
def gW (i : Nat) : Nat := Nat.land (Nat.shiftRight WT (Nat.mul 64 i)) 18446744073709551615
def rdI : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, b :: r =>
    if Nat.blt b 8 then b :: rdI f r
    else if Nat.blt b 13 then
      match r with
      | x :: r => Nat.add (Nat.add 8 (Nat.mul 16 (Nat.sub b 8))) x :: rdI f r
      | [] => []
    else if Nat.blt b 15 then
      match r with
      | x :: y :: r => Nat.add (Nat.add 88 (Nat.mul 256 (Nat.sub b 13))) (Nat.add (Nat.mul 16 x) y) :: rdI f r
      | _ => []
    else
      match r with
      | x :: y :: z :: r => Nat.add (Nat.mul 256 x) (Nat.add (Nat.mul 16 y) z) :: rdI f r
      | _ => []
def frc {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)
def grS : Nat → Nat → List Nat → List Nat → List (List Nat)
  | 0, _, _, _ => []
  | _ + 1, _, [], _ => []
  | f + 1, 0, n :: r, _ => grS f n r []
  | f + 1, 1, i :: r, acc => frc (gW i) (fun w => (w :: acc) :: grS f 0 r [])
  | f + 1, c + 2, i :: r, acc => frc (gW i) (fun w => grS f (c + 1) r (w :: acc))
def dS (F : Nat) (c : List Nat) : List (List Nat) := grS F 0 (rdI F (unpack16 (unW c))) []
def rdH (pal : List (List Nat)) (prev nw : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 10 then
      let h := get16D pal b
      rdH pal h nw n bs (h :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 10 (Nat.add (Nat.mul 16 (Nat.sub b 10)) x))
        rdH pal h nw n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 13 then frc nw (fun v => rdH pal v (Nat.succ v) n bs (v :: acc))
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.blt r 14 then rdH pal prev nw n rest (pushRep prev (Nat.add r 2) acc)
        else
          match rest with
          | x :: y :: rest2 =>
            if Nat.beq r 14 then rdH pal prev nw n rest2 (pushRep prev (Nat.add 16 (Nat.add x (Nat.mul 16 y))) acc)
            else
              let h := get16D pal (Nat.add 58 (Nat.add x (Nat.mul 16 y)))
              rdH pal h nw n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
    else
      match bs with
      | x :: y :: z :: rest =>
        let h := Nat.add x (Nat.mul 16 (Nat.add y (Nat.mul 16 z)))
        if Nat.beq h 4095 then
          match rest with
          | a :: b :: c :: d :: e :: rest2 =>
            let h := Nat.add a (Nat.mul 16 (Nat.add b (Nat.mul 16 (Nat.add c (Nat.mul 16 (Nat.add d (Nat.mul 16 e)))))))
            rdH pal h nw n rest2 (h :: acc)
          | _ => acc.reverse
        else rdH pal h nw n rest (h :: acc)
      | _ => acc.reverse
def dH (P : List (List Nat)) (nw n : Nat) (c : List Nat) : List Nat := rdH P 0 nw n (unpack16 (unW c)) []
def s0_T : Nat := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P_2 : List (List Nat) := []
def s0_d_2 := dS 4 [0x1323]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P_2 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 16918030148870662856
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s1_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P_3 : List (List Nat) := []
def s1_d_3 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s1_P_3 0 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 16918593107414149834
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s2_QM : List Nat := [1,4,16,32,256,1024,4096]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P_3 : List (List Nat) := []
def s2_d_3 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s2_P_3 0 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P_2 : List (List Nat) := []
def s3_d_2 := dS 4 [0x1323]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P_2 0 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 9849522676848167088
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs; unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,32,128,2048,32768]
def s4_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P_3 : List (List Nat) := []
def s4_d_3 := dS 10 [0x181304193204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s4_P_3 2 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 2 = s4_d_3.length := by decide +kernel
def s4_P_4 : List (List Nat) := []
def s4_d_4 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (dH s4_P_4 2 4 [0xd000f001fd]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 166072770328658510
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
def s5_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[1,0,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs; unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,64,512]
def s5_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P_3 : List (List Nat) := []
def s5_d_3 := dS 5 [0x781324]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s5_P_3 2 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := by decide +kernel
def s5_P_4 : List (List Nat) := []
def s5_d_4 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (dH s5_P_4 2 4 [0xd000f003f001f]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 16918036230544355408
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,0,4),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (57421771435671756,3,[4,2,0],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (12297829382473034410,4,[3,4,1,2],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (14757395258967641292,4,[2,4,0,3],false) := mkSlice (w := 2) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (18374966859414961920,4,[2,0,4,1],false) := mkSlice (w := 8) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (3689348814741910323,5,[3,0,2,4],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_6 : SliceProp true s6_R s6_T (17361641481138401520,5,[0,4,3,1],true) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_7 : SliceProp true s6_R s6_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_8 : SliceProp true s6_R s6_T (71777214294589695,5,[1,4,2,0],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_9 : SliceProp true s6_R s6_T (67555025218437360,3,[0,4,1],true) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceD := [(57421771435671756,3,[4,2,0],false),(12297829382473034410,4,[3,4,1,2],false),(3674993371882992384,3,[0,2,4],false),(14757395258967641292,4,[2,4,0,3],false),(18374966859414961920,4,[2,0,4,1],false),(3689348814741910323,5,[3,0,2,4],false),(17361641481138401520,5,[0,4,3,1],true),(18446462603027742720,4,[0,1,2,3],false),(71777214294589695,5,[1,4,2,0],false),(67555025218437360,3,[0,4,1],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs; unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_9
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(8,[]),(4,[]),(7,[]),(3,[]),(2,[]),(5,[]),(6,[]),(9,[]),(6,[(2,0,2)]),(0,[]),(5,[(0,0,1)]),(5,[(2,2,3)]),(8,[(0,0,1)]),(8,[(2,2,3)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0,1,2,3,0,1,2,0,1,0]],[4,6,12,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,5,7,8,9,10,11,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,64,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s6_QM : List Nat := [1,2,4,8,32,128,256,512,1024,2048,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 15 15 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P_2 : List (List Nat) := []
def s6_d_2 := dS 8 [0xf8aa952f3f8aa19e3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s6_P_2 15 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 2 = s6_d_2.length := by decide +kernel
def s6_P_3 : List (List Nat) := []
def s6_d_3 := dS 60 [0xf80ab7daa4f80aaac6e4aa1952f04f8e82faa24f80aaa05d473daa05d04f8119e54104f1b72f04f80aaa61e4f8aa05d34f80aaa24f8aaa3e24]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (dH s6_P_3 15 5 [0x10f012fd00ffd]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 12 = s6_d_3.length := by decide +kernel
def s6_P_4 : List (List Nat) := [[16,25,34,33,18,17,26,15]]
def s6_d_4 := dS 226 [0xf8343f3255daf80a125f81d6e255f80aaa24f8b7daa355f8aa3c6e55f80aaa125f8b7d1355f8aa3224d5f8e82f1255f8aa3252e5f80a105d55da0a105d05f8aa39ad5573d105d055f80a161e55da0a1b72f05f8aa361e55f80aaa325da105d305aa105d305f8105d355f88bd3255f8aa32d1d5168e254da0ae9125f8aa50d255b7de91355f80a1255f8aa325567df8aa32567d24eaa305f81a3e255aa1a3e205f86ae3255f8aa396e250bee93255b7d13055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 12) (nx := s6_x_3) (dH s6_P_4 15 29 [0x1ff061016f01ef2461024f3017fdd23d00af4ddd0ed1ed0ed]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 38 = s6_d_4.length := by decide +kernel
def s6_P_5 : List (List Nat) := [[5,0,4,2,9,10,1,11,23,15,3,7,12,29,61,51],[22,24,79,30,76,37,26,13,27,35,39,31,33,21,42,8],[44,45,6,25,46,47,48,84,49,34]]
def s6_d_5 := dS 385 [0x13ded2056ec132056523f13205613210d55aa132056136c3f205657e13255b7d13055b7d132056b7daa13056aa13c6e056f80a1255f892d13256da0a1205daf813256f8aa3255f8aa13256f813224d56f8132552e6f8139ad55f8139ad256f81361e55f80a13256da0a13206f8aa3205673d132056105d3055105d320568bd13205613e73f2056f81325d1d6aa1320d1d6f8150d255e9150d255dae913256e9aa13256f81325567daa1320667df81325667de91325667d24e130561329d3f556ae132056f81396e25688d150d2056da1396e20688daa32056f888d1325688de9132560be132056253f132056f8e81325613f63f2056f5e1320569cd1320560cd13255133c3f2056]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 38) (nx := s6_x_4) (dH s6_P_5 15 209 [0x312058f0114a891a1e0a11053f03ff7b9b056fcb1a055fbb9059f5aebdbab00029f04bf8aba555aea028f024f4a0a05af0a5a0032f86a011febdbfb3aca11cbbb6b4b0bfa66ab17b406b16aa02bf00164b8a004ef0baa340e000ef34ba04404affa435b30fb1b42b8b048f6046f65222a2a22a22b020f1b522a2a29a7a19a3a4a3a7a0041fca3e07057dada01cf7da00ea75040f9b5b87a01833666a3b1ad6a0014f012f1753b90003af01039f11d9d036f0a037f1add318b2312011]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 57 = s6_d_5.length := by decide +kernel
def s6_P_6 : List (List Nat) := [[0,2,1,3,4,6,7,5,8,11,9,10,57,36,32,21],[33,34,35,97,37,25,55,23,47,56,24]]
def s6_d_6 := dS 89 [0x13201a5618132056da132056132055c6aa132056f813255f813205613203956e91325567d13205688d1320569b13205613ca2056]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 57) (nx := s6_x_5) (dH s6_P_6 15 398 [0x43407ff2155644047f12450e455445044046f125410e811074f7811881812e81818001301af03af3030f0e30332aaa33211307ef663553307df433043f0e3041f0100202600042f07af040050533000e30e07a052f071f070f068f028f05df0330faeaca9a3a05bfba002112040f03ff03ef0e603df5a5445330a6a0a01cf03cf031f7029f027f703bf0a0a7073f02a0faca00a0a0b7014f07036f1035f1034f033f1032f0a1e710e21212211206af72112069fea2210e2067f330e1066f065f10e611544522030064f8a0260002af062f7400509a1e02084a8054f060f1a91a026f91a91a90aa03a080da91a09be28a22661e300cf00cf37a6a4a01ff6332113635533057f43301df003055f01bf053fba0bda00e604ff335a21120054456621e1204df71220e104cf6615441012f00143404af4d144224464d45544500554455]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 13 = s6_d_6.length := by decide +kernel
def s6_P_7 : List (List Nat) := [[6,1,7]]
def s6_d_7 := dS 6 [0x132055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 13) (nx := s6_x_6) (dH s6_P_7 15 44 [0xd101cf12012f201ef201af21023f022f0021f020f01001bf0027f220026f019f018f017f1016f015f014f013f101ff22011f001dfd0]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 182961526633267850
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,128,512]
def s7_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 4095 4 12 4096 68736258049 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P_3 : List (List Nat) := []
def s7_d_3 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s7_P_3 0 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 2006384248987589592
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,3,[3,2,0],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (17361641481138401520,3,[3,0,1],true) := mkSlice (w := 4) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (71777214294589695,3,[1,2,0],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,3,[3,2,0],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[3,0,1],true),(1085102592571150095,3,[0,3,1],false),(18374966859414961920,3,[2,1,0],true),(71777214294589695,3,[1,2,0],false),(6148914691236517205,3,[2,3,1],false),(12297829382473034410,3,[1,3,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs; unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_7
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(4,[]),(3,[]),(7,[]),(5,[]),(6,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0,2]],[3,4,6,7,8,9,11,12],[0,1,2,5,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,64,128,256,512,2048,4096]
def s8_QM : List Nat := [1,2,4,32,1024,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P_3 : List (List Nat) := []
def s8_d_3 := dS 20 [0x793f13049e2f13241aae20415de204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P_3 8 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 4 = s8_d_3.length := by decide +kernel
def s8_P_4 : List (List Nat) := [[15]]
def s8_d_4 := dS 88 [0x273f1304132a7e4139ad0413251d4d4d12048ed3204483f3204191e20418ac132578513f132513872f21a588d130a85e81c4d205e832f4e05781ca205ac191205]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 4) (nx := s8_x_3) (dH s8_P_4 8 8 [0xd0000ef009f00cfdd]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 16 = s8_d_4.length := by decide +kernel
def s8_P_5 : List (List Nat) := [[0,2,3,4,1,5,7,6,15,29]]
def s8_d_5 := dS 84 [0x18132051320a8513872f20592d13205f813205132b805e913205ac132057813205132f4e0588d13205e81320513ca2051913205]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 16) (nx := s8_x_4) (dH s8_P_5 8 259 [0x20e38201ef340e31003655322440e240441201cf5446400cf0e7373377d310339365340e0027f700016f20010e06550261e2015f322024f422100272020744000e40023f0500012f067226773447021f177010f071228721e0008f103440e0655000ef221e1009f013440e16551525749440551550e4500af53d344601bf67220e31001440d6d160172203440e01152575453d066019f50e1616d1018f60e1672213440e101]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 14 = s8_d_5.length := by decide +kernel
def s8_P_6 : List (List Nat) := []
def s8_d_6 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 14) (nx := s8_x_5) (dH s8_P_6 8 24 [0x23f015f014f013fdd01af019f012f01ff010f01df020f011f01ef00ff01cf01bfdd018fddd]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 12306273760625339080
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s9_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P_3 : List (List Nat) := []
def s9_d_3 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P_3 0 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 9851774511022115000
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(71777214294589695,3,[0,2,1],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs; unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,128,2048,32768]
def s10_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P_3 : List (List Nat) := []
def s10_d_3 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P_3 1 1 [0xf]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9851861750397851664
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[2,4,0,3],false) := mkSlice (w := 0) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (17361641481138401520,7,[3,4,1,0],true) := mkSlice (w := 4) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (3472328296227680304,3,[3,0,4],true) := mkSlice (w := 4) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (67555025218437360,3,[1,0,4],true) := mkSlice (w := 4) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (17294086455919964160,3,[4,0,1],true) := mkSlice (w := 12) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (71777214294589695,5,[4,0,2,1],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (280375465148160,3,[1,2,0],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,4,2,3],false) := mkSlice (w := 1) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_11 : SliceProp true s11_R s11_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_12 : SliceProp true s11_R s11_T (281470681808895,5,[3,1,2,0],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_13 : SliceProp true s11_R s11_T (5787213827046133840,3,[4,1,3],true) := mkSlice (w := 4) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_14 : SliceProp true s11_R s11_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_15 : SliceProp true s11_R s11_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_16 : SliceProp true s11_R s11_T (11574427654092267680,3,[1,4,3],false) := mkSlice (w := 5) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[2,4,0,3],false),(17361641481138401520,7,[3,4,1,0],true),(6148914691236517205,4,[2,3,1,4],false),(3472328296227680304,3,[3,0,4],true),(67555025218437360,3,[1,0,4],true),(17294086455919964160,3,[4,0,1],true),(14757395258967641292,4,[0,3,2,4],false),(71777214294589695,5,[4,0,2,1],false),(280375465148160,3,[1,2,0],false),(71776119077928960,3,[0,2,1],false),(12297829382473034410,4,[1,4,2,3],false),(13889313184910721216,3,[0,3,4],false),(281470681808895,5,[3,1,2,0],false),(5787213827046133840,3,[4,1,3],true),(18446462603027742720,4,[0,1,2,3],false),(17361376567555522560,3,[3,1,0],true),(11574427654092267680,3,[1,4,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs; unfold s11_Z at hs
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_16
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(2,[]),(8,[]),(5,[]),(6,[]),(12,[]),(0,[]),(10,[]),(9,[]),(14,[]),(3,[]),(1,[]),(13,[]),(16,[]),(11,[]),(4,[]),(1,[(0,2,3)]),(1,[(1,0,1)]),(1,[(3,1,3)]),(1,[(3,2,3)]),(1,[(1,0,2)]),(1,[(3,1,2)]),(1,[(0,0,1)]),(1,[(0,1,3)]),(1,[(2,1,2)]),(1,[(1,1,2),(0,0,4)]),(1,[(1,2,3)]),(1,[(1,0,3)]),(1,[(2,0,1)]),(1,[(0,0,3)]),(1,[(0,2,3),(1,0,2)]),(7,[(0,0,1)]),(1,[(2,0,2)]),(1,[(2,1,2),(2,3,4)]),(1,[(3,1,3),(2,2,3)]),(15,[]),(1,[(0,0,3),(1,1,4)]),(7,[(2,2,3)]),(1,[(3,0,2),(3,2,3)]),(1,[(0,1,2),(2,0,4)]),(1,[(1,0,3),(3,1,4)]),(12,[(0,0,1)]),(1,[(3,0,3)]),(1,[(2,0,3),(1,2,4)]),(1,[(1,0,1),(2,0,2)]),(1,[(0,2,3),(1,1,3)]),(1,[(1,1,2)]),(1,[(2,0,1),(1,0,2)]),(1,[(2,2,3)]),(1,[(3,1,3),(0,0,1)]),(1,[(3,0,2)]),(1,[(1,0,2),(0,2,3),(2,4,5)]),(1,[(0,1,3),(1,2,3),(3,4,5)]),(1,[(1,1,3)]),(1,[(1,1,2),(3,0,4)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[0,3]],[4,11,12,14,15,19,20,21,23,27,31],[0,1,2,3,5,6,7,8,9,10,13,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,2048,4096,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648]
def s11_QM : List Nat := [1,2,4,8,32,64,128,256,512,1024,8192,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 55 55 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P_3 : List (List Nat) := []
def s11_d_3 := dS 20 [0x5be13084da78a4d19419682f054da1924ad4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P_3 55 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 4 = s11_d_3.length := by decide +kernel
def s11_P_4 : List (List Nat) := [[55,57,56]]
def s11_d_4 := dS 198 [0xda78a4d13513682f055da1324ad55be13055132f2e085f3d14b05573d9bd20557d3f1c1d055183f7ad1325c73feae1325453f13068d51c1d266d5513266d68d525d1c1d05525d13068d5b53f13055e8dde1055daa4d3b305e8124ad551c3e21a55e882e1055daa4d19305da78192295e9e192055da194b05519124ad55da791921a5194b055c51921a5c085563f1305552d1c1d05515d52d130552d1357d55]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 4) (nx := s11_x_3) (dH s11_P_4 55 13 [0x12003afd1d003bf2d0d]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 33 = s11_d_4.length := by decide +kernel
def s11_P_5 : List (List Nat) := [[6,10,2,1,4,3,15,8,11,38,65,37,61,67,31,109],[63,66,0,71,75,64,102,7,81,59,72,70,41,95,83,85],[58,118,86,87]]
def s11_d_5_0 := dS 664 [0x1320603f56134b05d1d6e986d320561d7e320561368e20561320c7e56eae13205713f132068d6c13f13266d56ac13266d560a132068d6e913266d5625dac1305625dd91305625de9130563a2f25d13056e13f25d130563b3f25d13056e816a3f2056e8cdd3205619ae32056a4de813056cad3b3205613202bd56e8e0e13256e813266d56e825d13056da793b3206da3b322906e814b055da3b3d2e056e8a82f12056da8d3f32056e8134b05679e8121a56e8121a5086e89bd1205615de813206e81320f5d613203e2f513913f055e812099d5613823f20569cd3ca2056a4d13ca056b23f132056b73f1320513ca4b05613aae2056a82f13205613e6d2056e0e13ca25613ca2068d625d13ca056503f1320561fd3b3205619137e2056372f132056a4d1913056191200bd561320b6e5615de32056da79193206da19322906da781920561914b0557919121a5619121a5086da19201a5619201a55c6e6e1201a56e6e1912056e6e132056191c1d205616de3205615d19132061913257d5647e1320561fd193205630e1205530e132056137f2f0557952d1305652d130508652d1329056ac52d1305652d1301a560a52d1305652d130395652d13ca056b33f52d13056f03f52d1305652d19101a5652df3e1305652d13079d561912099d56]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_0 : LevelN true s11_T 5 s11_d_5_0 := levelStep_fast (nl := 33) (nx := s11_x_4) (dH s11_P_5 55 101 [0x451a25a06bf00ef34300b83070f04ef35a2aa06ef135a2aa06af1004af2049f0b19a065f067f8a21bca00034f0045f044f3ada07228a9063f7a6b6d82a7a0a3b0a6a060fba6a03cf1100902a03effa2a05dffa033fd64d5d606b1305af038f058f001ef0]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_1 := dS 332 [0xdde130555f2fa4d13056883fa4d13056ac6c132086abe132056ac13210d56daa4d1305da78132296e9e132056b83f134b056da134b056ad2f13d2e056bf2f134b056bfd134b056151e34b0561329a3f05da791321a6132059e56134b055c61320f2e561321a5c086da60d32056ec32055c6c9e13055c9e13055c61003f32051072f32056137a2f2056b1e13255ac132a9d561320a9d5c63ee13205673dc4d32056af2f73d3205682e9bd10550a9bd1205682e130551333fc1d2056aa1c1d2056743f1320561303d05589320551723f20551320782f5613209be5615dd4d13206d4d1320f5d615d123e32068bd13257d56]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_1 : LevelN true s11_T 5 s11_d_5_1 := levelStep_fast (nl := 33) (nx := s11_x_4) (dH s11_P_5 59 82 [0x9a08a24a2b9b71b7a0e20e79b0a5b7bba8b81a56a8b100cf3022f109900777b7ca3bd5b51a052f0d4b054f84bd073f24a4a22b4a4a03ea43a0e1eada3a0e1604cf050f61e1454]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5 := (s11_d_5_0 ++ s11_d_5_1)
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := (LevelN_append s11_l_5_0 s11_l_5_1)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 145 = s11_d_5.length := by decide +kernel
def s11_P_6 : List (List Nat) := [[1,2,4,0,6,7,3,9,10,8,5,12,11,15,14,13],[30,34,37,31,35,40,41,38,82,84,25,183,87,88,123,45],[116,228,44,120,95,246,245,122,290,92,19,39,236,124,126,86],[129,136,138,33,139,141,83,36,81,148,222,75,71,151,154,70],[73,167,169,170,200,316,66,177,65,113,179,68,309,330,331,189],[192,193,58,61,63,107,64,109,194,259,62,106,196,57,56,67],[98,115]]
def s11_d_6_0 := dS 714 [0x85d13205613fbd20560a1c4d320570ad9132057132047d5673d3205573d1320561c1d2055186d3205670a13206713201a577f8132057ec2f1320561320685611e132056711e132057163e320567163e3205715d1320515d13205615d132039613205043f613257d5513257d5d1d67132039571320395d1d7d4d132056d4d132039578bd1320568bd13205d1d7da1320395771320d1d60ae9132057e9150d32057ac150d32057e91323956e0e13255132068d5132066d5625d13055c1e1320561391e2056793b13205779e8132057e813205087e8132290577e8132057e8150d32057da3b32056da3b132057e81201a56e81c4d32057e86c132057e8132055c7e8d9132057e813203957e83b12056e83b132057e813bad2057bf3f132056132099d56e81320504e7e813ecd2057403f132056132076d56e8132076d577913ca205713ca20508713ca2290571fd1320561fd13ca205713201ce56134deca2057da13ca2057aa13ca2057713ca2057e913ca2057e81ca2056791913205719132050871913229057ac19132057da1932056191201a561913201a570a191320571913203957191ca20561913ca2057f3e191320573f2f132056132079d5619132079d5752d1305552d1913056e81932056]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_0 : LevelN true s11_T 6 s11_d_6_0 := levelStep_fast (nl := 145) (nx := s11_x_5) (dH s11_P_6 55 1202 [0x7f2e8086f8085f1a1a104017703661a1a2a2a04220e027211e31e4a33004220e04b173143146b084f2031027fe083f0113f770176c0c10bf111f2313007ff0060f4c07df3c0ccb4bdb7a7a11005510af7a9b7a7a22108f076f50106f8bb6b27fe2da4a4a252230e2330e26a2da066f0dff0eaf5b072f206fe0ffe070f520ddf51dfe1a0e50002fe502005fe00720703300100f6000fff4a00e2a0e20e02e16e62660e45660561dfed1000afe2da200674366882a2a445543e15e62323223030e0da2230071122356506cf20fcf51bfe21fe4a91133069f2399aaaa2255ab048f55366aaaa2a2a74224055022ab15068f1550a14e6221e52267a0f8f4a0f7fbbcb0f4f26fe0f2f4a0f1f0f0f0e4a202a20e0fa3b3111fe3a405ef0310cc7b05df660173625fe6fb80e8f405bf2b02c3a005af3a0cfe3a0efe3a6a059f3b2b1a1a5cea1a1a0a2e07a05b00e6f1a1e0220e00a00facc446a6aeaec556a6a050f04ff3318fe6a224204ef1cfe6a1afe4a000fe04cf01fe0dbf5506fe20fe60d9f51a1a5050e002fe50e044a19fe4a05fe0e423fe3a46a6887036600d6f800e2a0e40e02e14e63430e43030e046a430024fe60d5f11fe25fe0cfe1afe80cff80efe81cfe80d2f00d1f00d0f020fe08019fe8803cf80ccf80cdf803bf1e8010f010f80818fe00cbf0e800caf80c9f823fe824fe88002e82a884281e4000afe80402a00,0x1a1e304017700e31a1a2a2a04220e05a75a11e31e5a2424331e422096f07fe132f0a4f212fe5320a8f23e15e626642656601e15e9c0a0a2121207fe1e4a0e0a00a6f110136f0e9c4a01ffe2200e0a012fe111e1a01ffe22017703660134f1a00e2a004220e01e31e02bf1e32920a2f1e31e4a5950a1f1e31e5a52204df0a0a5151531e5a52200a0a51515fc1e5a52200fe2282e244090f24eb44040a0f03e6001660130f600e2a0012ff40009df21e02e16e62660e456601a1a0e90e1a4017703661a1a2a2a04220e04055a990965a91e5a42241e9881e40445a11991191eba51191e5a50ffe501fe2e1717171717172e177117711775e12a2a7422403303e604fe11098f550e150a11ba113e62554551e35e0b272ca1e31e0bca77ca1e31e0b101f2204af77036f991e4a220e7212af2203fe70a12df66467609bf70a6360e4a5217723664a4a2a2a0e2033004fe099f624771a02217703661a1a2a2a04220e0129f03fe22570a127f126f62288242a20e4108cf11af4a0fc02093f03aac7c3a111cf119f840092f03abc8c3aeb551a1a50e0121f52e04e0a1e1c40e0a11e1c44c063f402ee33a3edc0e33a08ff7711ff0e33a1edc11ef7700e31a1a3a3a010ef026fe05e19e62664bc664566011df66ac4e0a88c1180e0a1089f117c83c061f80a0a8181808]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_1 := dS 304 [0xf5e13205616cd32056fde1320561dbd3205635d13205635d132050879cd1320569cd13205087a4d13055cad132056132077d56ac1325086ac6c132057132010d5622e13205613cd32056da7913206da1322906da78132057da6c1320613208dd56134b055da13d2e056bfd132056da12d2f32057151e32056da13d6e2057db132056791321a5613205c086da13205c6da13201a5713201a55c7f3d132056f3d132055c7ec132056ec13201a5779aa13206acaa132057aa1c4d32057aa13205c61320a9d56]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_1 : LevelN true s11_T 6 s11_d_6_1 := levelStep_fast (nl := 145) (nx := s11_x_5) (dH s11_P_6 56 765 [0x5500e64639a9a1e1a0770661a001bfe100e3003661a1a2a2a04220e09a0e75132e0a32e0a13a152f0e33a117fe0e0a13a113a112f6c21fefb0a0a3a12e3a0c6f3a156f3a157f3a0c5f1030080f017700e31a1a2a2a04220e00a0a50a0a153e31e5a255455151e352c338b8b4422fe913ff93138b36322fe31efe1153f120c3f23e15e626641efe65660561e1840a0a551420366882a2a45505505a95a11e32e5a22095a335a5a1e2aa991b4b3b0aaaaa775577110e710e7ba779917fe9031f9916fe955db2b110b8f1e91116fe5c0a715fe1a3614ef8400bff090a1a0a00a111e00bfe0a03ba9e919119911919193030e068a68a80bef816688a14095f48a661e84115fe0b5f18a668a14df880bbf4079f075f067f055f4991a1a90e09b02e902a1a014fe013fe0e01a1a10664017703661a1a2a2a04221e07a014fe8002575156531e5a40553451160e545447a0013fe4a40017711775e1717171707101102ff02ff331b16bfa13149f13447035e90eaa9910fe0e7011104f7b991a1a0e502a1e91e070a1b0b2f0ea147f220146f6a2550b4f10fe2142f50dfeec72143f0e4a25220a7723664a4a2a2a0e2020e0a200e545b0a00dfe661a02217703660141f1a00e2a004220e00e25140f6a26a19a9a0e171e19a510aef119a309fe020adf0ca400acf09a9a1a1a500bfe50008fe000e10a0a2e18e6211409fe1108fe3030e0,0x90a1a1a10e066115f033077033660158f1a00e2a004220e0505156601e5a5254116550eff661a1a4e100e31a1a2a2a04220e00e1ba2e11e31e5a121415111e37260e4a114f243324664a4a2a2a0e20]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6 := (s11_d_6_0 ++ s11_d_6_1)
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := (LevelN_append s11_l_6_0 s11_l_6_1)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 138 = s11_d_6.length := by decide +kernel
def s11_P_7 : List (List Nat) := [[0,5,1,4,2,8,6,3,7,18,19,16,9,20,23,24],[73,28,21,22,32,13,17,29,79,42,46,55,26,257,300,91],[225,84,83,82,120,27,126,129,276,119,60,75,77,76,118,74],[301,104,140,201,141,154,155,161,72,115,71,211,267,70,164,69],[65,67,68,64,138,63,107,100,162,66,193,175,176,106,181,62],[48,105,95]]
def s11_d_7 := dS 98 [0x791320561320508613229056ac132056da13205613201a56aa1320560a132056713205613203956e9132056e813205613ca205619132056]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 138) (nx := s11_x_6) (dH s11_P_7 55 811 [0x8c341e034b70122f01e3a4dc0a0f4129f128f6b3ea309df09cf07701e3a0ebf0dfe3307fe0ffe1cc1e17e4a1e1bc44099f1e4a2e1098f111ef4420e4a20edf23c20e10112097f1124a1129112120f11211ff1129121e15e5a1ac2e1343094f1e5a1e1093f444c1e5a0eaf3306fe0e10113092f1135a1130b1130b13091f090f0e13119f08ef0e130e517e8a1ac1fb516568c60e8a61551508bfcb51e8a67c1c60bfb505eb6089f5064e8a6116088f087f057f6086f085f0c618084f083f082f4db810af1109f470703bfa78ebb0e7ba04cb07df407cf07bf0e5f8ea8104f103f07701ebb8ab841e083b70fc01eba818fe809fe1e03eda1e04c55075f1e01eda0fef5522e0fc00eda20f1f25c20fcf10e02071f0faf4e00f9fda0e02fafa0e020f8f00206df002fa020f6f0cfe13fe17fe5e0a37c3067f30f0f0eff0dfe3063f3e0a062f2061f2060f218fe20e0a20e8f05ef05df6a31b2105cf5b20e4f059f120058f6b2056f055f024e0a22b6a31a1b20def7b8b9b5e2b13051f050f0d9f310d8f030dbf0dafea3004ef4e2bba31c30d4f30d7f30d6f1e00ef6a0a382c83c80d5f85c1eba01fe16fe801fe86a39c0bfe15fe0d2fec00fe03fe5e1a06fe60caf605fe0cef607fe0ffe62e1a60cff08fe20cdf0ccf20cbf209fe22e1a210fe61b29c0bfe15fe10c7fd20c5f0c4f12003df0c6f2dd02d1ad5e1a216fe10fe60ad2,0x13e03e7a1e042a2a40e004fe001e7a412fe2a2acc41e01e7a06cf0cfe7becca2e07a0e000bf0e014af0e0149f0e00bef0e00bdf3e01e170010003eeca0bcf0bbfeb702fe7144f143f42a2a414fe076c701eca146f145f0afe7db70baf0b9f13ff42a0a3f2a407701eca0f4f13fe8b00fe2e10112e07e9a0b8f02e9a3e140139f3e0141f0140f0e01e9a411fe0e143e00b7f00b6f0e01e9a0f3f17fe9b03fe0e014fe001eaa1e0353074f0137f2e01eaa0b4f55bc1e01eaa0ecf3305fe100313df3e0aa0033a0033a0313cf0030b1f003112fe5511fe17e9155150aefdc51e910adf10efe51252ab20e92066f065f22c08fe2035f0efe5050afe20acf502135f90aaf5e92133f0a8f5b2131f0a6f0c2112130a5f402fe314704fe06c704b032f7de3a3]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_7 : 14 = s11_d_7.length := by decide +kernel
def s11_P_8 : List (List Nat) := [[11]]
def s11_d_8 := dS 6 [0x132055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := levelStep_fast (nl := 14) (nx := s11_x_7) (dH s11_P_8 55 30 [0x52f044f043f042f5e0dd049f048f041f04ef03ff04cf1e004ff040f04df03ef04bf04afdd1e0047fddd]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 9 := lowSearch s11_B s11_l_8 (by decide +kernel)

def s12_T : Nat := 12609145457021333244
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs; unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s12_QM : List Nat := [1,2,256,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P_3 : List (List Nat) := []
def s12_d_3 := dS 10 [0x12b804d93204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P_3 2 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 2 = s12_d_3.length := by decide +kernel
def s12_P_4 : List (List Nat) := []
def s12_d_4 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (dH s12_P_4 2 4 [0xfdd001f]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 628261734531467448
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs; unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,32,128,2048]
def s13_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P_3 : List (List Nat) := []
def s13_d_3 := dS 10 [0x181324193204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P_3 2 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 2 = s13_d_3.length := by decide +kernel
def s13_P_4 : List (List Nat) := []
def s13_d_4 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 2) (nx := s13_x_3) (dH s13_P_4 2 4 [0xd000f001fd]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 264027556895392682
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs; unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[1]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,128,256,512]
def s14_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P_3 : List (List Nat) := []
def s14_d_3 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P_3 1 1 [0xf]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 772942080207620794
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,128,512,2048]
def s15_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P_3 : List (List Nat) := []
def s15_d_3 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P_3 0 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12316407014408104684
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P_3 : List (List Nat) := []
def s16_d_3 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P_3 0 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 111426192011943304
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,5,[3,4,0,2],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (217020518514230019,3,[4,3,0],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (18446462603027742720,5,[3,2,1,0],true) := mkSlice (w := 16) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (361700864190383365,3,[3,4,1],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (264913582878960,3,[1,3,0],false) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (17361641481138401520,5,[1,0,3,4],false) := mkSlice (w := 4) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (71776119077928960,3,[2,1,0],true) := mkSlice (w := 16) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (1080880403494997760,3,[4,0,1],true) := mkSlice (w := 8) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (1085086035472220160,3,[3,1,0],true) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (1229782938247303441,3,[3,4,2],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (6148914691236517205,4,[3,1,2,4],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SliceProp true s17_R s17_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_17 : SliceProp true s17_R s17_T (18374966859414961920,4,[4,0,2,1],true) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_18 : SliceProp true s17_R s17_T (16557098929935,3,[1,3,0],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_19 : SliceProp true s17_R s17_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,5,[3,4,0,2],false),(217020518514230019,3,[4,3,0],false),(18446462603027742720,5,[3,2,1,0],true),(361700864190383365,3,[3,4,1],false),(264913582878960,3,[1,3,0],false),(13889313184910721216,3,[0,3,4],false),(17361641481138401520,5,[1,0,3,4],false),(71776119077928960,3,[2,1,0],true),(723401728380766730,3,[1,4,3],false),(1085102592571150095,7,[0,1,3,4],false),(1080880403494997760,3,[4,0,1],true),(1085086035472220160,3,[3,1,0],true),(1229782938247303441,3,[3,4,2],false),(71777214294589695,4,[0,1,4,2],false),(6148914691236517205,4,[3,1,2,4],false),(12297829382473034410,4,[1,2,4,3],false),(4222189076152335,3,[0,4,1],false),(18374966859414961920,4,[4,0,2,1],true),(16557098929935,3,[1,3,0],false),(868082074056920076,3,[0,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs; unfold s17_Z at hs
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_19
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(0,[]),(4,[]),(2,[]),(7,[]),(12,[]),(14,[]),(6,[]),(15,[]),(17,[]),(1,[]),(13,[]),(10,[]),(9,[(2,0,1)]),(11,[]),(3,[]),(0,[(2,1,3)]),(8,[]),(2,[(1,1,2)]),(16,[]),(0,[(2,0,2)]),(2,[(3,0,3)]),(9,[(1,1,2),(0,0,4)]),(18,[]),(6,[(2,2,3)]),(6,[(0,0,1)]),(9,[(0,0,1),(3,0,2)]),(9,[(3,1,3)]),(9,[(0,2,3)]),(9,[(1,0,2)]),(9,[(1,0,2),(2,0,1)]),(9,[(1,2,3)]),(9,[(1,0,1)]),(9,[(1,0,2),(0,2,3)]),(9,[(1,0,3),(3,1,4)]),(9,[(1,1,3)]),(9,[(0,0,2)]),(9,[(3,0,2)]),(9,[(2,2,3)]),(9,[]),(9,[(1,1,2)]),(9,[(2,2,3),(2,0,2)]),(9,[(0,1,2)]),(9,[(1,0,3)]),(9,[(2,1,2)]),(9,[(3,0,3),(2,2,4)]),(9,[(2,1,2),(1,3,4)]),(9,[(2,1,3)]),(9,[(1,1,2),(3,0,4)]),(9,[(2,0,2)]),(9,[(2,0,3),(2,2,4)]),(9,[(3,0,3),(1,2,4)]),(9,[(0,0,1)]),(9,[(2,0,3)]),(9,[(3,0,1)]),(9,[(0,0,1),(3,1,3)]),(9,[(3,0,3)]),(9,[(0,2,3),(1,1,3)]),(9,[(0,1,3)]),(9,[(0,0,3)]),(9,[(1,0,3),(0,1,4)]),(9,[(2,1,2),(2,3,4)]),(9,[(0,1,3),(2,0,1)]),(9,[(3,1,2)]),(9,[(3,2,3)]),(19,[]),(9,[(1,0,2),(0,2,3),(2,4,5)]),(9,[(2,2,3),(3,1,3)]),(9,[(0,1,2),(2,0,4)]),(9,[(0,1,2),(1,0,4)]),(9,[(0,0,2),(1,2,3)]),(9,[(2,0,3),(1,2,4)]),(9,[(0,0,3),(1,1,4)]),(9,[(0,0,2),(3,0,1)]),(9,[(0,0,2),(1,2,3),(3,4,5)]),(9,[(3,2,3),(3,0,2)]),(9,[(0,0,1),(3,0,2),(1,4,5)]),(9,[(3,1,2),(2,3,4)]),(9,[(0,1,3),(1,2,3),(3,4,5)]),(9,[(0,0,1),(3,1,3),(1,4,5)]),(9,[(2,0,2),(1,0,1)]),(9,[(1,0,1),(2,0,2),(2,4,5)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,7,8,10,11,12,14,15,16,17,19,23,24],[0,1,2,4,5,6,9,13,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,128,256,1024,2048,4096,16384,32768,65536,131072,524288,8388608,16777216]
def s17_QM : List Nat := [1,2,4,16,32,64,512,8192,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 82 82 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P_2 : List (List Nat) := []
def s17_d_2 := dS 40 [0xf8b6de83d0dbbe83790be6d3d0d0bca3d936d293bba0d2939ba0d1b37936de93b6d19e9389d191b3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s17_P_2 82 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_2 : 10 = s17_d_2.length := by decide +kernel
def s17_P_3 : List (List Nat) := [[90,86,91,89,88,87,85,82,84,83]]
def s17_d_3 := dS 195 [0xf8b6d134d0d130b4d0dbb1347999e134b6de913489d131b43bd90b294793be90b4bb102bd4b6de810479f8bbe84f8e81b084d0dc8e834d0de80a24d0de8b854bbe8293949be81b39479f80bca479c83e6d40be6d054d0dc83ca40bca293947936d10436d12904b6d19104bbd919294d936d0549bd9191b4c83a0d2940aa0d22949ba0db854a0db82954bba0d054a0d1b05489d19b85479bb19e9436de905419e91b084194fe054]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 10) (nx := s17_x_2) (dH s17_P_3 82 42 [0x24097583220d1ed16343d4d85915d671161dd789ddd]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_3 : 39 = s17_d_3.length := by decide +kernel
def s17_P_4 : List (List Nat) := [[110,85,95,105,88,118,83,93,112,21,86,109,108,107,106,114],[104,89,103,91,102,100,92,99,113,90,20,98,94,84,0,97],[87,96,2,101,115,116,111,119,120]]
def s17_d_4_0 := dS 574 [0x79e132905d932a62f55c83bd932953bd90b0553b89d325579c83be9353be90b05579c81399d5c83be1305c81302bd50a1202bd5e8193e055e8dbdb8055e815fd055e8b8077d551b802bd5579bbe8105bbe8129059be811b05e811b0085e81b80862f5e81b803ae5e8b8afe055e8b801ee55e8b805fe55e880d1b855e81b810d55e819de055f83c3e25579f8c8e83579f8e80a2579f8e8b855f8e8b85085f8bbe8055f8e81b055d0de83255c8e8329395e80a229395e83ed039559be8b83955e8b8293955bbe803955e81b03955a0db803955e8a0db8055c8132976d57910bca0510bca2905790cdc813579f8c83ca5f80bca055793e6d2553e6d25085c83e6d055d0d3ca255c83ca293950bca0395553e1329050a36d1055196cdb8055cdd19b80551b80b6e5579bb19105bb191290536d10549b1911b051911b00851980d1b855191b810d5511aeb8055e7e1b8055c8d91932950ad91922959bd919b855d919b82955bbd919055d9191b0559b3a0d2553a0d22955c83a0d0550aa0d2055a0db8054d9a0db80551a0db805547e1b8055faee9325589d19325579c819e935790a19e9257919e9b85519e9b85085bb19e905519e91b05553e1ca055c830e1055c8132979d5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 39) (nx := s17_x_3) (dH s17_P_4 82 108 [0x5ad2baaead3b9b0e80cb3d6ad1a00af0b02a03a04a1add2a3a4adca3d39a0b6afad37ad4d6b8ada8aaabad9baaddbaddad11b7b25bdd2b3b7d6ca29a27fa0a27ad4dd6bfaca9a7ad4d4dddd0a0e16ddddd]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 := dS 448 [0xc813bce295c8a92f13295c81329a8e5c8f82f12905c89fe12905b6d0a1305186d0b05510be2e055d62f132905c81304ad5d82fc8130579c860d305c860d3290579c8ec305c8ec32905ec173f3055af3fb1e2055f92fb1e2055c885d3992f059b1393e05cde13b805b6d1304b6d131b05131b047d592e131b0560d31b055ec31b05580d130b550a2f80d135580dec3255130b10d5585d3210d551b8c6db82f5560d32c6d55f3d12046d555e5e2f132555e132903f5d9130b295bbd9132959bd9131b51c1d1b055f8d0dc813579f8130b579f8bb135f8131b085f8c1db8055130b024d5c8d91324d5c8130e62f5d0dc8134d0dc813395d0dc813295d0dc81305130b0f5d5130b29395d0d0a13251cd1329395d0d13b855bb13293959b131b395d4d11b055c1db803955c81324d39579e9130b599e1305589d13b85579bbe913510b2f3055e9131b085134fe0557ad3b8055c87ad1355793b10b053b10b290536d10b055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 39) (nx := s17_x_3) (dH s17_P_4 115 56 [0x9011f019f4b004febbbcb7b018f4b8b8b00ff5a27ab8adb0eb5d1a2aba5dbdda3a5954ad36a0b9ea075fdab0a1bbd6d052fea1b5a5b]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4 := (s17_d_4_0 ++ s17_d_4_1)
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append s17_l_4_0 s17_l_4_1)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 171 = s17_d_4.length := by decide +kernel
def s17_P_5 : List (List Nat) := [[0,2,10,7,4,1,14,13,15,24,16,12,3,25,17,21],[18,20,5,33,6,30,26,62,57,41,22,114,86,136,144,186],[214,115,11,102,194,160,161,8,209,90,128,172,106,105,223,103],[87,122,88,89,219,104,221,148,147,146,191,145,190,138,141,140],[137,218,175,246,125,129,131,243,132,124,118,142,151,111,85,213],[152,210,135,110,208,143,108,158,139,200,163,100,91,109,165,170],[173,171,174,179,99,198,180,98,181,182,215,184,189,238,117,187],[203,193,196,195,123,66,205,83,159,9,112,19,207,229,107,82],[197,232,97,76,127,239,240,101,241,204,242,94,96,93,121,126],[130]]
def s17_d_5_0 := dS 656 [0xc8e8303956e80a203956e850d203956e8b803955e83b8039563a0d203956e83a0d2056e81b803956c8e83b1056e8136e2056e81ffd05513bad20086c813bad05e81badb8056e81b80504e613ecdb8056e81ecdb80561322976d56c813076d5613b8076d56e81b8076d56136a2f20579c813ca06c813ca290610bca05513204f2551324a2f55790cd132560cdc81305613ca1b05679f83ca256f83ca25086f8c83ca0563e6d20559b3ca239563ca2293956c83ca039563cab803956196cd320561913fad05619137e2056fae132056cb191305635d1912056cdd1932056372f1320561320b6e5679c8191306c81913290653e13055790a1912060a19122906c80a191056bb0a1910560a16de20569b191b805679191b8056191b805086191b829056bb1910551911b0556c191b80561980d132561913210d56131ae20566fd1913056f3d1912056191b8055c6e7e1320569bd9193256d919322956c8d91930560ad9192056d919b80553a0d2055d93a0d2056d9191b805613a0d2056191b80395647e1320567919e9325619e9325086c819e930560a19e9205619e9b8055c8191ca05630e120557908e132061322979d56c813079d567913c9d05613c9d0508613b63f05513c9d055c6d913c9d05613c9d03956]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 171) (nx := s17_x_4) (dH s17_P_5 82 307 [0xd2dfe3bd3b48fed7add88dd2252fe086f085f7a7add851fe3dfe0e04a550413e0da007a7a85ba7a0efe2a1d08ba811000bfe40c0cfe7c56fedd11004afe54fe0a0a00118b0e011000bfed12ada0c55fe3afe0afedd0ffeddd051f1e8a4d7cd4d55ba10fe3a633a05cf733a31a3a34fe37074ffb7b962c445fe1b1078f6d60a0a054f70a3a3a0a0a9c7b3c1b63a2d04ff40febc8d7b8c23a3a213fed86c1b5c5ddd9b2b00a23ad0a3add3a24dfe14fe3e2da219fe23fe1cfed4a1d1a1d53a34a4a03a3a244fed070bc21fe22fe2c3c5c2afed2dfe9bd48fe9bdddd4a7a8852fe7a05ffddd49fed0e7ad49fe7ad851fedca53febadfb9c8cd6cdd02bd2bddddca2e8049f0e83dfedd8945fe2a1d09233233770205]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 := dS 654 [0x132c6d395613472f03956d93b8039563c1d203956f8c813395613224d395689d1325579c8e9135c8e9134bd56e9130b05610d2f3055790ae91326e913247d56e986d320561d7e3205660de932056e43f13205679e913b856e913b85086bbe913056e9131b0562ede93b80566c2f13055e913210d561320c7e56e93b8039567ad32055c8e91339567ad132557ad132056972f13239561943f205513fa2f0559a2f130551374e03956391e2039563b13fad0562a2f132056cb3b1305619ae320563b1200bd561320a62f5679c83b1306c83b1329063b10b055c83b10b05679e130559b3bd932563bd9322956c83bd93056793be932563be9325086c83be9305679136e32067913299d56c813099d567913ffd05613ffd05086135b3f055e8dbd320563be13205613c3e2056e832077d5613202bd5679c8e81306c8e813290679e80a1206e80a122906c8e8150d056e813ed0559be81b805679e81b8056e81b805086e81b829056bbe8105562de81b8056e811b055e811bb80560ce81b8056e81672fb8056e82edb8055e82ed1b8056e88edb8055e8131b056e86c1b8056e880d13256e813210d56e81b8055c6e8d91b805679f8e83256f8e8325086f8c8e83056f8e80a2056f8e8b80559be8323956e832293956]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 171) (nx := s17_x_4) (dH s17_P_5 142 310 [0x7a500fe7a7ad5a02fe75a5ad404af04af35fe26fe22fe441cfbfa45b32fe3e4046f443d27fed00a04477009c5b00371a005b8c131fe6cdd2b3dd14fe16a2d388212771a118a2ffe41a1ad42efed88a8a44113e010338a8a637331a3700b0f1c425fe2cfe9608fe29fe10b1fdd28fe27fe10a071fd0a003a36d773326fe08fedd0d1c55fed0afed0ffed925fe2a1d09233230e24a224fe0a9f095f20fe0a8f0a7f0a2fdccb2ad04fe40efe1dbbeccb05febbd2a00da8a1efe553efe03fecbfcd08d0d1dfe01febb06fe8d0ddd4b3b003a0da2e0dadd001bfe18fe2200e2dd228d2d0e2023a022d22005507216fe12fe44fedd0d1cfebaca53fedcecfc11fe01fedd4b4d4bdddd88ba8225503fe21fed04fe05fe06fe2afe]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 := dS 664 [0xb3e13b8056c8130a9d5613b80a9d56c8d913295d9130b0560ad9132296d973d320563ee132056d9133ed05613a93f2056d9132046d6d9137b056d9ec320569bd913b856d913b82956bbd913056d9131b0562edd93b8056d98ed3b8056d99bd1b8056d913063f056150dc1d20561c1db8055d91c1db8056f8d0d13256f813fad05679f8c813579f8c81306f8c8132906f8c81307e56f8c8134bd56f8130b05679f80a1326f814ed3256153f132056f81cd130561320782f5679f813b856f813b85086f8bb13056f8131b056f880d13256f86fd13056f8f3d12056f8d93b8056f83c1d2056f8c8d91356c813024d5132024dd1d6d913224d56f8c813024d6f8383f13056f8c813052e6139b2f039561320e62f5613fad03956d0d13255d0d1323956d0d1322956d0d13205615dc8130396c8130f5d5c8130f5d3969bc813395679c8130396c81329395c813293956c813290396130b039560a132293961d92f3205613206b2f56132562f395613ea0395611e320395613209be561320f5dd1d613257d39561322939d1d61cd13039562b2f132056133ed03956c1e3203956d4d150d205613ea2f03956da2f13205613272f0395685d32039569b13b8395613b8293956bb1303956131b03956d4d1b8055d4d1b803956123eb8039561320663f56]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 171) (nx := s17_x_4) (dH s17_P_5 192 223 [0x9114408fe2c449a46b30fe66d28fe3c6b377a5015febc35fe6b5c8ad9b0a0d4dfe16a20d4f0ca3ca0ca0e0d0042fe00fe2e05ca500fe0d3fdc0ceb17fe441a5a36fed5a41ffefa9a4ffefa1fa13d4afe0cef60a0eceb46fe375a12aebfc39fe1afe01fe1d4b16ad1bfe42fe2ffed7a7a3cfe2efe19113cfe02fe2e1d1d5a5afa2a02fefa14ffe36fe5a0e3bfe46fe5a3bfe39fe11fe3afe0caf0c9f1ffe5a19a91e10c7f2a9a2a9a2afad9addd4404fe7c66ab2bfe5a5ad46dd54fed05feab7315a38fe2a1d051efe0537fe03fe8adab06fe6a1d00a3bd0c0f218fe0d770e5ba07abaaa]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 := dS 646 [0x1b800bd5513b8077d5679bb1305bb1329059b131b05131b0085492f131b056131b06ee561d2f131b056131bebe056131bb80086492f13b805613b806ee5613b8ebe05613b80862f513b803ae511f3f3b805613b8afe056790a13b8060a131b0514ed3b805613b8047d56186d3b805692e13b805613b857d05613b8290d1d6131b0d1d58fe13b8056ac131b05613cd3b8056131b01a5660d3b805560d13b8056ec3b805511a2f3b805613b801ee56fc2f13b805613b805fe566c130b056abe1320567c2f1320566cec32056d73f13205685d6c32056130a3f2056c880d135580d13b85580d13d13f55fe2f80d1325680d13aa2f2567880d1325680d1321a5680d13b8056c81310d55fb2f13210d561cb2f3210d5613b810d55c813010d56ac13210d561c4d3210d5613b8010d5680d13210d5622e80d1325622e13210d5619ddb805580d139dd256139dd210d56da60d320561320093f5613e63f055132c6db82f5613b8c6d55132c6d1a5613b8c6d05613b88dd5513b808dd560e2f1305513c53f055f3d1208b2f568a3ff3d1055786fd1305678f3d12056132059e56132046d5c6137b055c61320f2e56ec32055c657e13b805613b8cfe056139de055f3d1b8055aa130b0561072f3205660daa32056bb2f13205655e13205]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 171) (nx := s17_x_4) (dH s17_P_5 216 352 [0x1177880520feeb5bcb7b6916a0e7f96a90e16babbb1b1e1ea0e115fe37fe3efe40fe6a1330011d6ad001afe31fe1dfe13fe1936a16a12da220e930e27220e12110e2109df290e209cf27227509bf922002043fe3300232d3202050e4f5015d002005016a051e00e3f0e2f0d07a7a07a500d8a008a88a8a0882309af50053099f10e1f0def0e1514c3ffe173aa8bcc15414141e1d44114a4a16fe19fed1141fe41fe118b144a14a1db4c144a1dbd235a1e1d1a1ccdb111a1a12fe23fe5a15a1a1ddb1a114a111a0e1775511ac1a1a0aa030e2820dcfacaa6a6a8ad1e8daa506a6a1e81180773377332a07fe04a3a06a0e012a34a07fe2a4a0507012d502055aa00b08a32e2096f26a6a1e0550a008a8add]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 := dS 646 [0xc813077d56c81307e295733fc813056c813bce056c813294bd5c8132904bd6c8a92f13056c8833f13056c8165e329069b130b05679130b05130b2905130b29056062f130b056138e2f0b056fce130b05677e130b056c8130b2906062fc813056c8fce13056c877e13056c8262f132906c8130a8e56c811de32906e53fc813056c8f82f1055c89fe10550afd2f13206c813047d5679bb0a1306bb14ed3056bb13047d560a10b055c873d13056bb73d13056c8186d3056bb186d30561cd132905150d0b055c813066d56c8c1e13056c813e2e056c805e13056c813cd30567813fad0567978c8130678c8132906d62f13055dd2f13046d5132046dbd2f679132046d6c813046d579137b05613423f055c8bfd13056c8151e3056d93f32055ef2f3205513204ad56d82f132056c8130fdd579c81301a6c8132901a67960d3205660d3229056c860d305560d9d2f3205660d32050f2f6db60d3205660d320fdd56c860d1305679ec32056ec3229056c8ec30559f2fec32056ec32051a3f6ec37d2f055dbec32056ec320fdd56c8ec1305660dec3205613ed2f055b1e12055134d2f055c885d305585d3992f2056c885d13056c83fbd055c813fbd05616cd3b8056799b13b8061393e0551dbd3b8056135fd055cdd13b805613b8290086]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 171) (nx := s17_x_4) (dH s17_P_5 232 330 [0xe160fcf16611612ad2a13610fbf64194d34eaea669917fe32fe2cfe0cfeea4e61130fe2bfe29fe56fe6116ea0a6030a3a00a3661610e0a3a3a0a40faf2a1d660f9f0f8f4a612a6d06600660e06d220a0a04ef61636d191a9143fe41fe610111e009fe34a03a4a009fe8303ad80e438fe1ea116110f5f9002ad16639650fe0dfe10f4f6d220a73391220a0a1207fe592191271e0a920e3771100aaaa110050dfe50fe573911e04efe4bfedd4cfe33fe4efe1a04cfedd1a0e01aac01a01a004bfe0b033fedd0b1e0d4c3ffe00b00b08a080e0aa00b00361a044773341add441e077440eaf4220a0ad8bcc12a44220a0a0510fe0e9f47fed6a34e20a6f210524fe30e20a4f234fe150d1]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 := dS 66 [0x8f3f1305513223f055cde13205cb13290535d1322906c8ec8132906c8132900bd6cadc8132906c81329077d6cadc813056]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 171) (nx := s17_x_4) (dH s17_P_5 253 30 [0x77331a1a77331a47fe1a111a0e1ea15a42a9a49a45a12a]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 := ((s17_d_5_0 ++ (s17_d_5_1 ++ s17_d_5_2)) ++ (s17_d_5_3 ++ (s17_d_5_4 ++ s17_d_5_5)))
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append s17_l_5_0 (LevelN_append s17_l_5_1 s17_l_5_2)) (LevelN_append s17_l_5_3 (LevelN_append s17_l_5_4 s17_l_5_5)))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 490 = s17_d_5.length := by decide +kernel
def s17_P_6 : List (List Nat) := [[0,2,6,1,8,4,5,9,11,7,3,10,13,12,14,16],[18,15,17,19,20,22,21,26,23,30,33,45,48,55,51,65],[24,41,35,25,269,271,29,34,330,58,118,481,50,199,463,354],[462,279,254,404,67,28,342,226,231,248,230,225,224,221,49,341],[179,184,183,178,182,177,169,262,446,246,181,176,175,174,170,173],[255,143,155,147,146,154,142,141,256,529,266,140,130,121,96,129],[323,126,186,120,268,125,189,92,185,325,291,94,97,331,515,332],[337,343,110,93,270,516,119,122,222,355,364,366,104,304,107,207],[356,72,111,180,280,71,273,99,202,447,281,250,511,201,328,101],[54,440,302,105,205,466,223,471,200,282,305,108,208,357,258,116],[303,106,206,499,46,127,61,300,500,203,57,306,209,145,95,37]]
def s17_d_6_0 := dS 705 [0xd4d13203957123e3203957ac132039571c4d320395713b803956da13203957aa13203957d93203956f8132395679e913256e91325086c8e9130560ae9132057e913201a57e913b80566ce9132057e93203956e91323956e913203957972f132056de2f132056d9e9132561374e055e91374e0561391e2056f8e9320569b3b132057793b1320573b132050873b13229057c83b130563bd9320563be932056136e320561953f32056132099d5613ffd0559be813205779e8132057e813205087e813229057c8e813056e80a12056e8150d2056e81b8055e813b8056e86c132057e8132055c7e8d9132057f8e832056e83203956e813203957e83b1205613bad2056e813bad2057e81320504e7ad3f13205613ecd2056e813ecd20571c2f132056132076d56e8132076d57ce2f1320569b13ca20577913ca205713ca20508713ca229057c813ca056ae2f132056133d2f20564d3f1320560cd13205613201ce56134de205613cab8056f83ca20563ca203956e81ca20569b19132057791913205719132050871913229057c819130560a1912056191b80556c1913205719132055c7d91932056d919132057191320395719e932056191ca205608e132056f3e132056132079d5613c9d055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 490) (nx := s17_x_5) (dH s17_P_6 82 1683 [0x73e00e20e59a0010a0a1e9a008009ad8aa08820e8383870eaad22fa227aa03a0010a0a773e02ba2270a717d22d2e3a0e077803a3ad8770e2d2fa282255008802d120e0a0e822a02991e00e217fe500118fe096f819fe8a064466408a0556751afe1bfe4646601cfe64dd05010095f050073fe1dfe056fe0e02dfe8a4e0d0011004410d800d74e0440110687762a9900ee65500840010a0a883e0440d7d3a1e64710a0a1002a002a3003233240a413a3a03a5e02b441e510a0a8862a2a60e96e61e81e632e60d060606062e032a0e621fe00330033ddd050f82e646d6633dd66d8a4331e481e438ad4fa07a4604244e33dfe61fe53a3a12d315322fe6bfe23fe32fe05af4a4a057f1ad3d38d3d1ad329fed224fed3a3a33a056f25fe27fe3cfe44fe10a8059f13deaea1dd2bfe5a67fe74fe0e5a2dfe14a4a5a55a058f0e5a2a5a1a1a0c5a9b5a5a4a95a9d5a4a9ddd3b59fe31fe0a0a3300e30c3bd3b3b443dddddd9b1a9bd1a9b1a9b1a65fe7a38fe7a42fe55fe7a4dfe39fe7a1a9b9b1a5e356fe332a33d8a1dd43dd1ad3dd8a054fddddad0eaaddaaa771eaa22aaaadaadd24da053fdddadfa052ffaddd7ad0e6d7a6da3e622771e60e2ba22d7a467a41e3d4223d0e11e31e28771190e12a111e320a0a21e51e32210a0a8222a9983878287270a717d33d3a977ba5e37877ba720e72331dd11e9d2e9be312d2d2d21e91e3,0xa2a2990223322d01e255664251e20e5283880e580e90d2e906060606d0e900155282d2900660020e57a660e86620e58822a7a66000e205b06060306ba009900e6003e6d0300ba020e020e53a6672e67662322dc3a1643153ec5cfe0dcf4a80dbf4a0d9f1ad38d3d1a463efed3a3a353a3a0d8f00fe3d01fe10a13deaea1dd02fe03fe5a0cfe5a5a14a4a5a55a0daf0e5a05a1a1a5a5ad5ad4a95a9d5a4a9ddd8aaaaa6440044770e4da0e42b44ddd049f6642e6771e6090f66d0e11e3448771190e12a110e32440a8f342421e51e310a0a1442a992a0e320e424270a71d733d3a9772b5e32b740e727477331dd11e9d2e9be3464646461e930a7f1e36ffe06fe1557215272fe45fe4efe07fe2a0302d28d202a0353fe08fed0a0a20a6f0a62fe68fe5efe09fe2d80a0f12d2dd05afe0afe0bfe00cfe000a5f100a0a5005009ff0e0034f02a03c4e09dd05b10fe11fe303c2e044000a0a03000a0a00d03ef00e3d06612fe660a0a6633ddddd0d0dd0d0d2cfe7a28fe7a2efe49fe7a13fe14fe7add00d7a0a4f00a3f00a1f009df02a0e02a2a0e30d0303030306615fe003300e316a6a00a2f009ef4e033ddd0306df02a03d071fdfada062fddd7ad0e6d7a681e62fa231e23322dd22dfadd33fafadfad067fdd8844d24064fd7ad0e3d03232205bf321dd1e1228772e100ea10303220a30a300d03220a02a0030d12211011287,0x44114f438fa44113f0fadaa4fa4688d3add416a6a1dd66dd01a01add0603d63a3abb75febb6fc613fe15fe14fe21fe4dfedd3a3ad522787553aaaaa3ad371e8dca7d3a667224d2370e220fe59a550dfe59a1efe5cfe32fe52e87b551e8440e81b882e5046f046f16fe453efe24fed3e577d4e50ffe03fe74fe3e55a00504fe57a7a5d8cd4a959d54a9d31fe3b08d8c7a2d20d2d2dba0dddd7a0e6fc6d0e639fe6616a6a675fe6d1a60e95e68a18dd7553a663add73e80eef54d7a66420f3f2d42e283ad3a0eff4e5eaea1225d221b810a0a0e191102a11300320a0a20e17a7a12218822]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 := dS 704 [0x13b801a562ed13b80568ed13b8056c86c13056ac6c132057786c1320576c13201a576c1c4d320576c13b805680d1325580d1320566c80d132566c80d13205713210d55132010d566c13210d566c132010d576c22e132057139dd20566c139dd2057da13201a57da13b8056da6c13206132c6d55132c6d0561328dd5513208dd5613472f05513d6e205657e132056132cfe0566fd13055f3d12055f3d13205619c2f205578132055c713201a55c713b8055c6c8aa13056acaa132057aa13201a57aa13b8056aa13205c66caa13206b3e132056b3eaa1320571320a9d56aa1320a9d5713dc2f20569bd913256d91322956c8d9130560ad9132057d9150d3205778d9132057d913201a57d913b8056d9aa1320571cf2f320566f2f132056d99bd13205713c1d2056d913c1d205779f81325679f8132057f81325086f813229057f8c813056f80a132057f813205d1d7f8ac132057f813b8056f86c132057f8132055c7f8d932056f8d913256f8d9132057132024d56f8132024d57f81320552e74f2f132056131f2f2056cc2f13205615d132039571320f5d561320f5d39579b132395679132039571322939561322903957c813039560a132039577132039571320395d1d7150d3203957d4d132056]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 490) (nx := s17_x_5) (dH s17_P_6 286 1696 [0x9fe305cdad480d0dadaa315cf38d3d5dad77101f4d6dddddada2ffe6bb6ddaa2efe42feaa55fe16a6a1661a001a3315ef015bf015af3cbbb22112f51eea12e52e1515115155218a8a0e11b82e1300441d4dad7da83005b00a0103082e0d8800d1e0144f3afe2b040e030400d4da43883afe37feca7bcaca36feca7b35fe07fe19fecaca881eca44139fdca3acc83ad136f2eca3a3a33fe747708fe1afe4b0e7110e7577b05fe0b13bfdcadcad526feab50afe73fe3a3addebd142f113ff0a0a4a13df1cbab5a005a5594a4a9d10fed3aeb3a10a02d2cad3ad0a0a2141f0a8211cfdddd3a62ffe0e649fe1e616a6a6cb61a994e6d7543ad3ad60f9f53a3ad0e8d77aa70f7f87d7a66caca44140f0e20f5f42720f4f2e17110a4b170ad6e1d130eaea1220a20a2d2afe77b7d220a2afe7b3a3ad3ad1220e13a3a12217722a0023000e205b00a0137031e070e0223230e213a3a0e14b72e13001510e3aca135f10b3a3ad1e72871134f6e1125f130eaea10e4242770a720b133f0a0e771fe3a3a50fe5506fe17fe0b70a0e7227727b60fed0b3ad0a0a77ddd43fe66fe0e0b6dfe30fe0b4afe882209fe1cfe7d58fe810a4ad4ad1ddddddab04fe05a05a0e5ab50ffe0bfe1dfe3a3a4a94a97cd0a1d0311fed3a3a07c3ad443d3a3add43a0a3ad0ad3addd3a11ef3d4433ad12fed405b0d70e0115f004410a0a037732a992a443443,0x8a8a1141e11b9c2e1192f118ff4418d0e18a1dd13005b030107081e01100d000e4003401dd311d2d002189f7ba06a6a7a612e66a618af188f66187f186f66d1a699161a300311661e43e2172f422e0a5e2c7a0e0a686d62c7a6d2c60e0a2824cfe1e7a1e628e0a5e9a886d88309a9ad824cfe882726e0a7a5777a0a55657764bfe7a6d4bfe60a5525771e7a1e62ae57755775577557753ad577557721e50e902a2e906060606d0e900155252110f2900660021e0a0307082a00990e00a0e0223230e20e53a3a17af574e5152a505321526e0a3e9a309a9a179f0e42421e505010181f0545414147f45400070f2a9e9d3e92e0a6edb1e0a4146f451edb0a55050d00d0edb048fe4403e0a0180f05db0e0177f0e040448fe0e0a38770090e02a004434432e0a5e03cf1abe3464646461a641a1e3d1ad3d8a8a3d0a8ad044d0ba034d66d6a6ad96a16a1d6a1a6a6ad6a06a6a36a68a8a0e161628fe38fe0a110e0a1151170f15a0010a1e1d112a92a920d2d2d002300e160e10e611171f116ff1e13e610e0a0e60a2d0a0e27a120e1213110e59a9ad221878222a00830082870e277870e122d2e3a07733ad8770e2822047fe033606062e066047fe1e0223230e2504bf04bf46fedc61fe5570e52210bf0e5841fe50e9a40fe59a3ffe828801fe44fe80a0a880a0a880b855d0e526fe5502fe67fe3e55a005cb5dada5cd4a94a9d5,0x6a01330d3e031e033003d0d00d060391a1a91a1a160f0fcf991a1a0c1f1a0c0f1a1a16a6a1ad1ad0e1a31a1a2a2a1a1a30e90e1a15ff61a0e90bff1a7a1a1a16a6a1ad1ad1e1a2a0e1a31a1a990a10a10a0a1e11a4f51119cf198f115a0010a1e1d112a92a98197f10a10d019ff710a8a113d34dd77119ef78a1d48196f31d3118a8a16112cfe65fe111a3f19df11199f195f3e13311191f0116a1d1e1b115511b8a1d18a45411e8a40bcf4073f0e581b8a8d18d8d854fe4482e50e9a188dd9a9ad854fe4810a0a0e82a2a899082a300320a0a218a8a111e8a4e1193f1190f1514b9c18a119c173aca3a1d1e4b2e3a1caca1d3a3ad4b3a1d13a4ca4143a451fe4143a40bbf4072f7ca717ca7177d6e3a0773d77d3ad477247751fe1]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 := dS 671 [0x132077d5613229077d579bc81305679c81305c8132905c81329056c81307e056c81304bd56c8165e3056130b055c8130b056c8262f13056c811de3056790a132060a1322906c80a1305614ed320560a14ed32057132047d560a132047d57bb0a1305673d1320560a73d132057186d320560a186d32057132562f0561320685613ea05511e132056163e3205692e13205613257d056132290d1d61cd130558fe1320568bd132056c8150d3056e0e132056132066d56133ed055c1e13205613e2e2056c8ac1305613ff2f2056c92f13205605e132056ac05e13205713cd32056ac13cd320577978132057781322905778c81305678ac12056132046d5132046d561320313f5137b055bfd132056151e32056df2f132056db13201a571320fdd561320fdd1a577913201a571322901a57c81301a56ac1201a5660d3205560d3201a5660d13205660d13201a57ec32055ec3201a56ec132056ec13201a57c81c4d30561c4d201a56303f13205613272f05585d3205585d1320563fbd205513fbd20569b13b80567913b805613b80508613b829056bb1305562d13b8056131b055131bb80560c13b805613672fb80560a13b805613b805d1d6ac13b8056]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 490) (nx := s17_x_5) (dH s17_P_6 436 2198 [0xe772baba2d0660020d0d770ba3e00e70e02b01cba0dba661a8f217bf263fe772ba006600210a0a283322a2a2990223000e2d004ba02e55a2e55a5a551ddf51dbf1daf51d9f51a1a5a5a4a959d54a93553ad7370e377331e50e314e591552a15515121520e581e9d2e9be315568611bf81e91e30e58d1e044f1e9a7abe3d552825ffe1e7a21e3d7a331a6f552825ffe1e7a21e310a0a287722a992a3e30e59ad1e045f1e9a1a464646461a641a01ee3d8a464646461a641a3e3464646461a641a3e315dfe1e11cdf113a3a46fe50fe6ffe3dfe116a2e1600661d16ad6a6a4c6a6b6a6a4ffe6a4a4a35fe1efe4efe23fe6a6a16ad1a6a9906a6a600666ad66a6a110e6a5bfe96a06a6ad6a1a6a6a1ccf6a1c7f06a6a63a3ad6a6a633fe16fe53fe29fe0e1d116a16c6e157fe1316d101eaea3ffe4afe16d15efe3cfe1d6a6ad105a05a05a05a16a6a15ceb7c8c5a3c000c5afb3e98b3e916a14e1a0c6f1a0e11a11afb3e1a11a11ad16ad6a1991d1ad1a0efe11a1b7f6a1a1b5f1a1b3f1a2a1a1a2a1a116a6a1161f149f116f0fdf1add1a1a0c5f0bef094f075f1a1d991a1a0e91a91a91ad1ad9e1a991a1a6d1a0c4f1a91a95e1a90c3f1ad11a1ad6a1a1a93e1a661ad1a90e1a9116a6a1a99e1a6d1a0c2f1ad100d1033e0360d0d0090e02a1e060d033d00d6ad91e02a1e0d6a1e01e3003d006030d0033e0316a6a064e060d0,0xa115120af5a5a110a5afe5a1209f208f2e1d5a12a9192a12a91e53e3681870332a992a1e324427870e166d3a9772a5e34770e616a6a1990efb2e9be316a6a6169f6120f61e930ccf1e3d7a3312211ff3310a0a287722a992a3e3d8a4646464646463343e34662e4330e504e50e0207f0206f553e090e504df04df112e53e15ea1155115155211011884e02442d7a66820010a0a237722a0023000e2024d8a8a1b4f10a0a187782a002a3003881e02003bfe52fe4a4a1fdf1ad1f6f34fe10a1f7fea1dd50e5a1a1a5a5a1fef15a0a0a4a5a5a00e5a1fbf5a1faf5a995a5ad4a5a953a1e380e31dff83152fe71d1e6cfe111a11abe316d1167f7761a111a1e30e1d711871d11e6cfe1191e12a116e311617ef142422e0a5e6afe1abe31e0a57750e6afe1a1e37d711e9d2e9be31617df6166f7761e91e3d7a33773310a0a287722a992a3e3d8a3310a0a187722a992a1e3771e370e1011774e0d200d4020e01edf1e4f1ba01e718311f5f5e100130eaea14242000a01ecf1e3f776efe1f2f1eafdba077d69fe1f1f1e9f00a500d10dd5a5a1e0501f0f01ebf001e8f01e2fba4e03303a002e33ad3add1e2b2e3a0aa0aa0aa0aa2b001b2f00d4d464fe3a3a43a004aa0040d0d7703a3e00e70e0ba01cd8a8a1b1f418ef4174f43a3a64fe3a003aaa00aa10a0a183382a002a30031e01c27d7dd6eba06060606ba001b0f00d2d263f,0xa8b8b05a01e5a05a005a1a1e098b09dd4a4add2a05a02a4a0d0d1ffe05a020bf5a05a05a9901abf4a4a176f16df152f12df108fd00d0e5f5a0099f05a4ad2e4ad4a54a4a99d4a4ad0e4f00e4a94a90e4a1e94a4a94a94ad3e4a54ad4a5a004a94a4a994a91e4a94ad2e4ad4a54ad04a4ad5a0e4a994a994a91e4a0e9ac4ffe36fe0dfe45fe6bfe774cac214facac0a0a10e0a30ad0a0a1130eea140fe6dfe68fe27fe1770e13116c1e10a10a111e02bfe1050215f0e0210f020ef110e01ffe002a1e09090e59a1e09a1bdf3870e82a2a8990883008150f8424210a33b009a213f9a77877330e710e7d3a93a3a772a3a3a0e077303a3a1bcf47727105f0a1103b800212f3ad111e007cf10d0d0e020ff020df00efe10d002a00d7a661216bf21e030a0a287722a2a2990223000e203b003d7a024d8a8a1bbf40a414748490402a2a440a04034114104f0e00e40e03b030d8a2007e0a82a987e38129f42428e57755e35775571e51e92a2e9be3155656128f51e91e30e0a0e30a0a2127f330e0a287722a992a3e30a0a33464646464643e64641e34e53a3a1baf5755333e5757575727526e0a1e9a8008309a9a1b9f8124f42423e520cf570fe55113570fe57fe530fe0a0a55d505a8b5a05a05a1551514ef122f55a005a8b9e98b3e90a8a8a1b6f1e500133187782a002a3003000e0a0e60e5200133287722a0023000e20a1e15,0x42412448231f2e8a04438a1d0f111e8140d3f480b2233f8112e571fe2e1228fbc2e5151515192a2a953bfe6efe5537fecc60fe20fe5ec72fe18fe22fe4a6b4a6b4a4c6b227f4a6b4a6b4a6bbc7e0a01ff1e0a5534fe69fe51dd141fe505fe43fe58fe51dd100fe62fe1bfe25fe230f5122df22cf12a112a11229f6c1226f220f121cf121af110a4e51155115a011551566fe1dd7e1225f4a4ad554a0a0e4a2a4a4a94a4a5a04a154f54add4a4a991e4a994a4a0a0e4a2a1e4ad4ad0e04a4a5ad4a4ad153f109f2e4a1e94a94a4ad05a05]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 := dS 134 [0x13304f2056f5e13205616cd32056799b1320613fad0551337e2056fde1320561dbd32056cb1305535d132056cdd1320569cd1320561322900869b1322906c8e1322905713200bd561322900bd57cad132056cad13229057]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 490) (nx := s17_x_5) (dH s17_P_6 567 430 [0x1e5030107031e01172e040021e5661227766210a0a8820a0a7222a2a2990223000e258a8a1d8f124147424112a40431174408bf113a5dfe0e75751e8239f786e0a2e90a0a010205f08d0e9000e0a18158f13af81e90edf0008af3e0a03082a00990e00a0881e040020089f0a0a660a0a80e60e0a287722a0023000e20e0a8a8a1d5f1e0a82441b844042a40430a0e4840d6f4880a0a55238f505010705155157750ebf00087f2a9e9d3e90a237f0e0a071e0086f0e0a33770090e02a1e024420e0a8a8a1d3f0a471e4085f0e0a48474b7482a002a3003770a0a660a0a77620e0a287722a0023000e23a3ad3a0e8d1e3ad3a3a5bfe553a1575532e15236f2e10a0ea10301300805b1e0111e8001d1f0040020e9f010a3235f1e1caca232f7a661280e2116610a0a20a8277222a0023000e2ca234f1e80b4]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 := ((s17_d_6_0 ++ s17_d_6_1) ++ (s17_d_6_2 ++ s17_d_6_3))
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append s17_l_6_0 s17_l_6_1) (LevelN_append s17_l_6_2 s17_l_6_3))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 307 = s17_d_6.length := by decide +kernel
def s17_P_7 : List (List Nat) := [[1,3,0,2,5,4,6,8,7,12,11,13,15,17,10,23],[36,27,14,29,32,37,9,40,49,56,31,22,59,43,63,64],[28,42,38,152,230,375,19,156,169,170,53,100,303,157,44,107],[47,282,52,115,310,105,35,191,214,109,118,121,193,325]]
def s17_d_7 := dS 180 [0x9b132056791320561320508613229056c8130550a132056713205613205d1d6150d32056ac1320567813205613201a561c4d3205613b80556c132056da132056132055c6aa132056d9132056f813205613203956e91320563b132056e813205613ca205619132056]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 307) (nx := s17_x_6) (dH s17_P_7 82 1617 [0x83831a30dfc3dd035e15e0c2a1e154d40c2a4d0c41d1e16560acf1e2a1e460e1dd0e16dd0e162b2b0e16d80e160116d1162b16115d1e17d2e5d13b1e17fa1fa115e3b3ad1d1e17d102e15dd50e3bd3b3a1fa3e10e7f170c8f751e3a7082f705bf3113d1e2b332a32a3114d4d42b2a4d34ab30e1d10d8f60abf2a2a331e46fad3dd02fe6dd3c61a386831a60401fe6d406116d0e5d0ad5eba3ad55d0add0a0ebadba3a757d0c7f0c6f0c5ffb7db0a1e3a092f7081f705af059fd51715d76adb0a9a3a8783a9a70d5c7dd079afb79ddd9dd1eea2e9d4d4d994ea94dea4d6d6dddeb99b1e2a44080f6066f46dd161dd69aeb96a986896a60400fe6d4066a9b6d71d17ddd9d9ddebea9d7e9a7ba2e9dddddd07bc70dd99d0e9ad9a97d7dfbba7d7d90a1f0a0f09ff3a3a79707ff07ef065f7058f5d0ad50ad5e6a2ad5540a4d46a2a4d6a4d556db0a9b6ddd0e2a6091f0e4057f6d51615d6bad0a0e6a2a86d8d2aea6049c6d406ead6ddddd5e036f4abe07474d747d44a474a007df2e0d0e010e0d0e0d0e0aaaa1e0d84e0aa00ddddd6e1ad202d020200e1a0d1ad20d6d6dd6dd61e1a0d01c200dd121dd2ddd2ddd22e1a2aa2aa1c20e0ddddd6eaad21412d4d2d4d2d42eaa21a220202020aa20d201c1a274747d4d7472242e0d20056f0ddddd5e8c2adae0d8c0e0d6d6dd6dd1e2a62e0d0d0e010e0d0e0d0e01a1a1e0d84e01a00,0xb8f0aec5adddd3c5a5a335a094f089f06ff060fdd11dd162f1114df147f13ef130f126f10ef110ebf0def0cef0b7f0a6f093f088f06ef05ff0e1ad8d8d7c8dd8d8d83d11d3d6e7a101120020207a22114f2231130ddf0cdf0b6f0a5f1e7a0087f2205ef1e0ddac2dd03fe27a27c7ad3e7a2112ddfc2dd01fe22e15e6c4a1de01e1540b5f50e6c4a1e0100d0e0d0e01a1a1e0d84e0d0e0d3e0d1e12d0e18a8ad5d16ecc3e18a28a28a17a3e1002020cc20113f20d1e12d2e150ccf0b4f58a228a02203113d1e03af334a34a000e19e07a00d0e0d0e01a1a1e0d84e031130dcf40b3f44a334a0086f3e0d0d0e01e5d1e4b0ecb25202013df002c2004b22112f2210df550eaf50cbf0affcbcb22cb0220d51215d20e0da28282da2da2c2dd5c2dd9c2cadcadd5e4c4a1e0d9e010cf40eef40dbfcaca40e4c4a1e0dd1e0d11e0da001a1a1e0d84e0d0e0d0e0d21d12ddcadcad0e0d7eda21b221b21b20202c4b2d200125f00da20111f2010bf0fdf0edf0e9fdddd00fe2bc2dddd0dafcaca0a4f1b221b02200e50ad5e7b4a5e0d5e0d0e010e04b007b7b1e0d7b4e010af5540a40aef0a0e7b4a3e0d0d0d0d0e0ddddd8d8dd8d8dd0d0d0d00e1a109f0fcf0ecf0e8f0d9f0caf0adf0a3fd88d0085f084f067f05df03113d1efa333a33a3113ddddfa3a3d33a10fbf0e1ab370c9f70a2f1e3a7083f705cf2bab3dddddc3ddddec31a3,0x1181f115bb316ff1e5b0e935355359955b9311ef3935530e0f590bbf959339097f08cf072f063f6bbb31151a383831a305ac3d503d5dc3d502fe31d1e10a16ef17e8b0a164f2e10a140f132f0a0e8b11df8b8a1e10a0d2f0d1f0baf0a8f0a0e8b8a096f08bf071f062f0e16b10a1a1a0e10ad80e10a0110ad110ad110ad110a1e15b3e1178f5d16e0b111e0b2e9d1e1902e159950e0b11cf0b9d1e19d2e150d0f990a7f50e0b9095f08af070f061fbb5a0e1d15bd5a110a16df16cf01ee6b5a163f5a1151f15a0a13ff131f0a03fe5a0ddd05a6b5a311bf35a5a115a0dff0a0cff0b9f0]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_7 : 26 = s17_d_7.length := by decide +kernel
def s17_P_8 : List (List Nat) := [[39,13]]
def s17_d_8 := dS 6 [0x132055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 26) (nx := s17_x_7) (dH s17_P_8 82 36 [0xddddd5e01dddddddd0e0d01dddddddd0e01dddd]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T : Nat := 12153241773730757888
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,9,13),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,5,[1,0,3,4],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,5,[1,0,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs; unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[1]],[8,10,11,12,13,14,15,19,21,23,27,29,31],[0,1,2,3,4,5,6,7,9,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [256,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def s18_QM : List Nat := [1,2,4,8,16,32,64,128,512,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P_5 : List (List Nat) := []
def s18_d_5 := dS 6 [0x132055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s18_P_5 1 2 [0x8e000f]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 623758066183571624
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,128,2048]
def s19_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 4095 4 12 4096 68736258049 281474976710655 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P_3 : List (List Nat) := []
def s19_d_3 := dS 5 [0x13204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P_3 0 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 9851897656324454584
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,6,14),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,5,[4,3,1,0],true) := mkSlice (w := 4) s20_B s13_B s13_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,5,[4,3,1,0],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs; unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5,7,11,12,13,14,15,19,20,21,23,27,31],[0,1,2,6,8,9,10,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,16,32,128,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648]
def s20_QM : List Nat := [1,2,4,64,256,512,1024,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P_5 : List (List Nat) := []
def s20_d_5 := dS 6 [0x132055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s20_P_5 1 2 [0x5e000f]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 12315918779705650912
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,5,[0,2,3,4],false),(1085102592571150095,4,[0,3,1,4],false),(71777214294589695,4,[0,2,1,4],false),(868082074056920076,3,[0,3,4],false),(6148914691236517205,4,[1,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs; unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(4,[]),(0,[(1,1,2)]),(0,[(3,0,3)]),(3,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,6,7,9,10,11,13,14,15,17,19,21,22,23,25,27,29,31],[0,1,2,3,4,8,12,16,18,20,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def s21_QM : List Nat := [1,2,4,8,16,256,4096,65536,262144,1048576,16777216,67108864,268435456,1073741824]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 7 7 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P_3 : List (List Nat) := []
def s21_d_3 := dS 5 [0x13f5da84]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P_3 7 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_3 : 1 = s21_d_3.length := by decide +kernel
def s21_P_4 : List (List Nat) := []
def s21_d_4 := dS 66 [0x1324bd55165e2055181350859b13a8551ebd0a8551ebd205515d132051320f5d51339a855183b10553b10a855]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 1) (nx := s21_x_3) (dH s21_P_4 7 2 [0x7fd]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_4 : 11 = s21_d_4.length := by decide +kernel
def s21_P_5 : List (List Nat) := [[1,2,4,0]]
def s21_d_5 := dS 81 [0x9b13205613205086c8132056132058ae61813055130a8551320a8566c132056132055c613203956132f4e0563b12055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 11) (nx := s21_x_4) (dH s21_P_5 7 37 [0xef00ff0dd30d008f006f1101d0102d200009f007f213d005fddddd33]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 12 = s21_d_5.length := by decide +kernel
def s21_P_6 : List (List Nat) := [[2,3,1,0]]
def s21_d_6 := dS 6 [0x132055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 12) (nx := s21_x_5) (dH s21_P_6 7 31 [0xd2d2d0d02d0dd09e3d1d121d101d0d2e3]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 12297899880066247368
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(17361641481138401520,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(281470681808895,4,[0,1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs; unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,6,7,9,11,13,14,15,17,19,21,23,25,27,29,31],[0,1,2,4,5,8,10,12,16,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,64,128,512,2048,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s22_QM : List Nat := [1,2,4,16,32,256,1024,4096,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 3 3 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P_3 : List (List Nat) := []
def s22_d_3 := dS 5 [0x18a1a54]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P_3 3 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_3 : 1 = s22_d_3.length := by decide +kernel
def s22_P_4 : List (List Nat) := []
def s22_d_4 := dS 24 [0x1321a5518a3055f81325524e13055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (dH s22_P_4 3 2 [0x3fd]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_4 : 4 = s22_d_4.length := by decide +kernel
def s22_P_5 : List (List Nat) := [[1,2]]
def s22_d_5 := dS 6 [0x132055]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 4) (nx := s22_x_4) (dH s22_P_5 3 10 [0x3e000f0d1dd0d1]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def stop_T : Nat := 14766402540864670242
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,3,11),(4,3,19),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,8,[1,2,0,4,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,9,[1,5,0,2,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,9,[2,3,4,5,1],true) := mkSlice (w := 1) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,6,[1,3,4,0,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4222189076152335,5,[4,1,0,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (2814792717434890,3,[5,1,4],true) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3435973836,4,[0,4,3,2],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (56294136361779,4,[0,2,5,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (9838263505978427528,5,[5,4,3,2],false) := mkSlice (w := 3) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (57421771435671756,4,[4,5,2,0],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1095216660735,5,[2,5,0,1],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (37529424241186,3,[3,5,2],true) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1080880403494997760,3,[1,0,5],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (18446462603027742720,6,[1,5,0,2,3],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1030792151280,3,[5,0,1],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14757395258967641292,7,[5,0,4,3,2],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (2290649224,3,[4,3,2],false) := mkSlice (w := 3) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (280375465148160,4,[1,5,0,2],false) := mkSlice (w := 8) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (225176545447116,4,[5,3,0,2],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (150117696964744,3,[5,3,2],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (65535,4,[0,3,1,2],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (187647121205930,7,[2,3,5,1],true) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (71777214277877760,4,[1,2,0,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12249977906276641280,3,[2,5,1],true) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (18446744069414584320,6,[1,2,0,4,3],false) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (16492674420480,3,[1,0,5],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4222124651642880,3,[1,0,5],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (723401728380766730,4,[5,3,4,1],true) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (67555025218437360,4,[0,5,1,4],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18374686483949813760,4,[1,5,0,2],false) := mkSlice (w := 24) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (12249790989299875840,3,[2,5,1],true) := mkSlice (w := 25) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (16557098929935,5,[3,1,0,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3689292520605548544,4,[0,2,5,3],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2459528347070365696,3,[3,5,2],true) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (1080863910820577280,3,[1,0,5],false) := mkSlice (w := 24) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (281470681743360,4,[1,2,0,3],false) := mkSlice (w := 32) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (12297641735351828480,5,[3,2,5,1],true) := mkSlice (w := 17) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (43690,3,[2,1,3],true) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (12297829379609722880,4,[1,2,4,3],false) := mkSlice (w := 33) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (2863311530,4,[2,3,1,4],true) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (187647121162240,3,[1,2,3],false) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (11574427654092267680,4,[3,4,1,5],true) := mkSlice (w := 5) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (47851476196393130,5,[1,5,4,2],true) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,8,[1,2,0,4,5],false),(281470681808895,9,[1,5,0,2,3],false),(12297829382473034410,9,[2,3,4,5,1],true),(1085102592571150095,6,[1,3,4,0,5],false),(4222189076152335,5,[4,1,0,5],false),(2814792717434890,3,[5,1,4],true),(3435973836,4,[0,4,3,2],false),(56294136361779,4,[0,2,5,3],false),(9838263505978427528,5,[5,4,3,2],false),(57421771435671756,4,[4,5,2,0],false),(1095216660735,5,[2,5,0,1],false),(37529424241186,3,[3,5,2],true),(1080880403494997760,3,[1,0,5],false),(18446462603027742720,6,[1,5,0,2,3],false),(1030792151280,3,[5,0,1],false),(14757395258967641292,7,[5,0,4,3,2],false),(2290649224,3,[4,3,2],false),(280375465148160,4,[1,5,0,2],false),(225176545447116,4,[5,3,0,2],false),(150117696964744,3,[5,3,2],false),(65535,4,[0,3,1,2],false),(187647121205930,7,[2,3,5,1],true),(71777214277877760,4,[1,2,0,4],false),(12249977906276641280,3,[2,5,1],true),(18446744069414584320,6,[1,2,0,4,3],false),(16492674420480,3,[1,0,5],false),(4222124651642880,3,[1,0,5],false),(723401728380766730,4,[5,3,4,1],true),(67555025218437360,4,[0,5,1,4],false),(18374686483949813760,4,[1,5,0,2],false),(12249790989299875840,3,[2,5,1],true),(16557098929935,5,[3,1,0,5],false),(3689292520605548544,4,[0,2,5,3],false),(2459528347070365696,3,[3,5,2],true),(1080863910820577280,3,[1,0,5],false),(281470681743360,4,[1,2,0,3],false),(12297641735351828480,5,[3,2,5,1],true),(43690,3,[2,1,3],true),(12297829379609722880,4,[1,2,4,3],false),(2863311530,4,[2,3,1,4],true),(187647121162240,3,[1,2,3],false),(11574427654092267680,4,[3,4,1,5],true),(47851476196393130,5,[1,5,4,2],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs; unfold stop_Z at hs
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(4,[]),(7,[]),(28,[]),(11,[]),(36,[]),(3,[]),(12,[]),(26,[]),(16,[]),(15,[]),(31,[]),(24,[]),(25,[]),(30,[]),(29,[]),(32,[]),(9,[]),(10,[]),(14,[]),(18,[]),(22,[]),(39,[]),(24,[(2,0,3)]),(15,[(1,2,3)]),(23,[]),(15,[(1,0,4)]),(34,[]),(0,[(0,0,4),(2,0,3)]),(33,[]),(0,[(2,0,3)]),(41,[]),(0,[(0,0,4)]),(20,[]),(0,[(3,1,4)]),(19,[]),(17,[]),(0,[(1,1,4)]),(0,[]),(0,[(0,0,4),(2,2,5)]),(15,[(1,0,3)]),(15,[(3,3,4)]),(4,[(2,2,3)]),(15,[(3,0,4)]),(13,[(3,0,1)]),(2,[]),(15,[(1,3,4)]),(15,[(2,2,3)]),(0,[(2,0,3),(3,1,4),(0,0,4)]),(4,[(0,0,1)]),(0,[(3,1,4),(2,2,5)]),(0,[(2,0,1)]),(0,[(0,0,4),(1,1,4)]),(15,[(3,0,1)]),(0,[(2,0,4)]),(35,[]),(0,[(2,0,3),(1,1,4)]),(15,[(1,0,3),(0,4,5)]),(0,[(3,0,4)]),(15,[(3,3,4),(1,2,3)]),(1,[(2,0,3)]),(2,[(1,1,3),(3,0,5)]),(2,[(1,1,3),(0,0,5)]),(0,[(2,0,3),(3,1,4)]),(15,[(2,2,3),(1,3,4)]),(3,[(2,3,4)]),(0,[(3,1,4),(0,0,4)]),(0,[(2,0,3),(0,0,4),(1,1,4)]),(31,[(2,2,3)]),(0,[(0,0,4),(3,1,4),(2,2,6)]),(0,[(1,0,4)]),(0,[(1,0,1)]),(24,[(3,0,2)]),(0,[(3,0,4),(2,0,3)]),(2,[(3,2,4),(0,3,4)]),(37,[]),(2,[(0,0,3),(1,0,3),(3,5,6)]),(38,[]),(1,[(2,1,3),(2,2,5)]),(1,[(0,0,1),(3,3,5)]),(15,[(1,0,3),(3,4,5)]),(24,[(0,1,2)]),(2,[(3,0,3),(2,0,3)]),(2,[(2,0,4),(2,3,5)]),(2,[(1,0,3),(0,0,3)]),(2,[(0,3,4),(1,0,5)]),(27,[]),(2,[(0,3,4),(1,0,3)]),(1,[(2,1,3)]),(2,[(3,0,4),(1,3,5)]),(2,[(3,0,4),(2,3,5)]),(2,[(1,0,4),(3,1,5)]),(1,[(0,1,3),(2,0,5)]),(2,[(3,2,4),(1,1,5)]),(1,[(1,1,3),(0,0,5)]),(1,[(0,0,1),(1,1,3)]),(1,[(3,0,1)]),(2,[(0,3,4),(3,2,4),(1,1,6)]),(36,[(2,2,3)]),(2,[(1,1,2),(0,4,5)]),(1,[(1,0,3),(3,4,5)]),(1,[(1,1,4),(3,3,5)]),(2,[(0,0,4),(3,0,3)]),(1,[(0,0,1),(1,3,5)]),(2,[(0,3,4),(2,0,5)]),(2,[(3,0,3),(1,1,5)]),(2,[(3,1,4),(3,2,5)]),(2,[(0,3,4),(1,1,5)]),(2,[(0,3,4)]),(0,[(2,0,1),(2,4,5)]),(0,[(2,0,3),(2,4,5)]),(2,[(0,0,3),(1,2,5)]),(2,[(3,2,4),(0,3,4),(1,0,3)]),(2,[(2,0,4),(1,3,5)]),(2,[(0,0,4)]),(3,[(1,1,2),(0,0,5)]),(2,[(3,0,3)]),(0,[(0,1,4)]),(2,[(0,0,4),(2,3,5)]),(2,[(1,0,3),(0,4,5)]),(1,[(1,1,3),(2,0,4)]),(2,[(3,0,3),(2,4,5)]),(2,[(1,0,3),(3,1,5)]),(2,[(1,1,3),(0,4,5)]),(2,[(3,1,4),(1,3,5)]),(2,[(3,0,4),(1,1,5)]),(2,[(2,0,3),(2,4,5)]),(2,[(0,0,4),(1,3,5)]),(0,[(2,0,3),(1,4,5)]),(2,[(1,1,4),(0,3,4)]),(2,[(3,1,4),(2,3,5)]),(2,[(3,0,3),(1,1,2)]),(2,[(3,0,3),(0,4,5)]),(0,[(2,0,3),(2,2,5)]),(0,[(1,1,4),(0,0,5)]),(2,[(1,1,2),(0,3,4)]),(1,[(1,0,3)]),(2,[(3,2,4),(1,0,3)]),(2,[(1,0,1),(2,3,5)]),(0,[(2,0,4),(3,1,4)]),(2,[(1,1,2),(3,0,3),(1,1,6)]),(1,[(0,0,1),(2,2,5)]),(2,[(1,0,1),(2,4,5)]),(2,[(0,0,4),(1,1,5)]),(2,[(3,1,4)]),(2,[(1,1,2),(0,4,5),(2,0,1)]),(2,[(3,0,3),(3,2,4)]),(2,[(2,0,1),(2,4,5)]),(5,[]),(2,[(0,0,3),(1,1,5)]),(2,[(1,1,2),(0,3,5)]),(1,[(2,0,3),(2,1,5)]),(2,[(0,0,3),(1,1,2)]),(2,[(2,0,1),(1,3,5)]),(2,[(3,1,4),(2,0,5)]),(2,[(1,0,1)]),(2,[(0,0,3)]),(2,[(3,1,3),(2,0,5)]),(2,[(3,0,3),(3,3,4)]),(1,[(0,0,1)]),(1,[(1,0,4),(0,0,1)]),(2,[(3,1,3),(0,4,5)]),(10,[(0,0,1)]),(2,[(0,3,4),(3,0,3)]),(2,[(1,1,2),(2,0,4),(2,3,6)]),(2,[(1,1,2),(0,0,5)]),(2,[(3,1,4),(1,0,5)]),(2,[(3,1,3),(1,0,5)]),(2,[(1,0,3)]),(2,[(3,1,3)]),(2,[(3,0,4)]),(2,[(1,1,2),(1,0,3)]),(2,[(1,1,2),(3,0,4)]),(2,[(1,1,2),(3,3,4)]),(2,[(1,3,4),(3,1,5)]),(2,[(2,0,3),(1,1,5)]),(2,[(0,0,3),(0,4,5)]),(1,[(2,0,1),(1,3,5)]),(2,[(3,2,4),(3,3,4)]),(2,[(1,1,4),(3,0,5)]),(2,[(1,3,4),(3,0,5)]),(2,[(3,3,4)]),(2,[(3,2,4),(1,0,5)]),(2,[(3,1,3),(2,4,5)]),(15,[(1,2,3),(0,1,5)]),(2,[(3,2,4),(2,3,5)]),(1,[(1,3,4)]),(2,[(1,0,3),(0,3,4),(2,5,6)]),(2,[(2,0,1)]),(1,[(2,0,1),(2,1,3)]),(2,[(1,0,1),(1,0,3)]),(2,[(1,1,4),(0,3,5)]),(2,[(1,0,3),(3,0,3)]),(2,[(0,0,3),(3,0,3)]),(2,[(1,1,3)]),(2,[(3,2,4),(0,0,4)]),(1,[(1,1,4),(2,0,3)]),(2,[(0,0,3),(2,4,5)]),(2,[(0,3,4),(3,1,4)]),(2,[(1,1,2),(0,0,4)]),(2,[(1,1,2),(1,0,3),(3,1,6)]),(2,[(3,2,4),(1,0,1)]),(2,[(1,0,1),(1,3,5)]),(1,[(2,1,3),(2,0,5)]),(2,[(1,0,1),(0,4,5)]),(2,[(2,0,1),(2,3,5)]),(2,[(2,0,3)]),(1,[(2,0,4),(1,1,5)]),(2,[(3,0,3),(0,3,4),(3,2,4)]),(2,[(2,0,1),(1,0,3)]),(2,[(2,0,1),(0,4,5)]),(2,[(1,1,4)]),(8,[]),(2,[(1,1,2),(1,3,4)]),(2,[(1,0,4),(0,3,5)]),(1,[(0,0,1),(1,1,3),(1,0,4)]),(1,[(0,0,1),(2,2,5),(1,0,4)]),(15,[(3,0,1),(1,2,3)]),(2,[(3,2,4),(2,0,3)]),(2,[(1,3,4),(0,3,4)]),(2,[(0,3,4),(3,3,4)]),(1,[(2,0,1)]),(2,[(3,3,4),(1,0,5)]),(0,[(2,0,3),(0,0,4),(3,1,4),(2,2,7)]),(1,[(1,0,1)]),(2,[(3,1,4),(2,3,4),(3,2,5)]),(2,[(2,3,4),(2,0,5)]),(2,[(2,3,4),(1,0,5)]),(2,[(3,2,4),(3,1,3)]),(2,[(1,1,2),(3,0,5)]),(2,[(1,0,1),(2,0,1)]),(0,[(2,0,3),(3,1,4),(2,2,6)]),(1,[(2,0,4),(2,1,5)]),(2,[(3,2,4),(2,0,1)]),(2,[(3,2,4),(1,3,5),(0,3,4)]),(1,[(0,0,3)]),(2,[(2,3,4),(3,1,4)]),(2,[(1,3,4)]),(2,[(1,0,1),(0,3,5)]),(1,[(2,0,3),(3,4,5)]),(10,[(2,2,3)]),(0,[(2,0,3),(0,0,4),(2,2,6)]),(2,[(0,0,3),(3,2,4)]),(2,[(0,3,4),(3,2,4),(2,3,6)]),(1,[(0,0,1),(1,4,5)]),(1,[(2,0,3),(1,1,5)]),(2,[(3,2,4),(1,1,3)]),(2,[(1,1,2),(2,3,4)]),(2,[(1,1,2),(0,3,4),(1,1,6)]),(1,[(0,0,3),(2,1,5)]),(2,[(2,3,4),(1,1,5)]),(2,[(1,0,4)]),(2,[(3,3,4),(1,1,5)]),(2,[(1,1,2),(3,3,5)]),(2,[(0,0,4),(1,0,4),(3,5,6)]),(2,[(1,1,2),(3,4,5)]),(1,[(2,0,4),(1,3,5)]),(2,[(1,1,2),(2,0,1)]),(2,[(1,0,4),(3,3,5)]),(2,[(1,1,4),(3,3,5)]),(2,[(3,1,4),(2,0,1)]),(2,[(1,0,1),(2,0,3)]),(2,[(2,0,1),(0,3,5)]),(2,[(1,1,2),(2,0,3)]),(2,[(1,1,2),(2,0,4)]),(2,[(3,2,4),(1,1,3),(3,0,6)]),(21,[(2,2,3),(3,1,3)]),(1,[(2,1,4),(2,0,3)]),(1,[(3,1,3),(2,0,5)]),(2,[(3,3,4),(1,0,3)]),(2,[(1,1,2)]),(2,[(0,0,3),(2,0,3)]),(2,[(2,3,4)]),(2,[(3,2,4),(1,1,3),(0,0,6)]),(2,[(2,0,1),(1,1,2),(1,0,3)]),(2,[(3,2,4),(1,3,5)]),(2,[(1,0,1),(3,2,4),(1,1,6)]),(2,[(2,0,1),(1,1,2),(2,4,6)]),(2,[(1,1,3),(0,0,5),(1,2,6)]),(2,[(1,1,2),(1,0,4),(3,1,6)]),(2,[(2,0,3),(0,4,5)]),(2,[(0,3,4),(1,1,2),(2,4,6)]),(0,[(2,0,4),(3,1,4),(2,2,6)]),(2,[(1,3,4),(0,0,5)]),(2,[(1,0,1),(3,3,5)]),(2,[(3,3,4),(2,0,5)]),(2,[(3,2,4),(3,0,4)]),(2,[(1,1,2),(1,0,4)]),(2,[(3,2,4),(1,0,5),(3,1,6)]),(0,[(2,0,3),(2,0,1)]),(2,[(1,1,4),(0,0,5)]),(2,[(2,0,1),(3,3,5)]),(1,[(2,1,3),(2,0,4)]),(2,[(3,2,4)]),(2,[(1,1,3),(2,4,5)]),(2,[(1,1,2),(3,3,5),(2,4,6)]),(2,[(2,0,3),(1,0,3)]),(1,[(0,0,1),(2,1,3)]),(2,[(1,1,2),(0,4,5),(1,0,6)]),(2,[(1,0,3),(2,4,5)]),(1,[(1,1,3),(0,0,1),(2,2,6)]),(2,[(3,2,4),(3,1,4)]),(2,[(3,0,4),(0,0,4)]),(1,[(2,0,3),(1,4,5)]),(2,[(1,1,2),(2,0,4),(1,3,6)]),(2,[(1,1,2),(3,0,4),(1,1,6)]),(1,[(1,1,4)]),(2,[(3,2,4),(2,0,5)]),(1,[(1,1,3)]),(2,[(3,0,3),(1,1,2),(2,4,6)]),(1,[(3,0,3)]),(1,[(1,1,4),(0,3,5)]),(2,[(2,0,1),(1,1,2),(0,0,6)]),(2,[(0,0,3),(1,1,2),(3,5,6)]),(2,[(2,0,4),(1,1,5)]),(2,[(1,0,1),(0,3,4)]),(2,[(1,1,2),(1,3,4),(0,5,6)]),(1,[(1,0,4),(2,0,3)]),(2,[(0,3,4),(1,3,4),(3,5,6)]),(1,[(2,0,4)]),(2,[(1,1,2),(3,3,5),(1,4,6)]),(0,[(1,0,1),(0,4,5)]),(0,[(0,0,3)]),(1,[(2,0,1),(1,4,5)]),(2,[(2,0,1),(2,0,3)]),(1,[(3,1,3)]),(1,[(1,0,1),(3,4,5)]),(2,[(2,3,4),(3,3,4)]),(1,[(0,0,1),(1,1,3),(2,0,4)]),(2,[(2,3,4),(3,2,4),(1,1,6)]),(2,[(3,1,3),(1,1,3)]),(1,[(2,1,4)]),(1,[(2,0,4),(0,0,1)]),(1,[(2,0,1),(2,1,3),(2,2,6)]),(2,[(0,3,4),(1,1,4),(3,2,6)]),(2,[(0,3,4),(1,3,4),(3,2,6)]),(2,[(0,3,4),(2,0,1)]),(0,[(2,0,3),(0,1,4)]),(2,[(2,3,4),(3,2,4)]),(1,[(3,0,1),(2,0,4)]),(1,[(0,0,3),(1,1,5)]),(0,[(3,1,4),(2,0,5)]),(2,[(3,2,4),(1,0,3),(0,4,6)]),(15,[(3,0,1),(2,2,3)]),(2,[(2,3,4),(1,2,5)]),(1,[(2,0,3),(1,0,1)]),(1,[(0,1,3)]),(2,[(2,0,4)]),(1,[(1,0,3),(0,0,1)]),(2,[(0,0,4),(3,1,3)]),(0,[(2,0,4),(1,1,5)]),(1,[(2,3,4),(2,0,5)]),(1,[(2,0,4),(2,1,3),(2,2,6)]),(1,[(1,1,4),(0,0,5)]),(0,[(2,0,3),(1,1,4),(0,0,6)]),(1,[(2,3,4)]),(2,[(1,1,2),(0,4,5),(2,3,6)]),(1,[(2,3,4),(1,1,5)]),(1,[(0,0,1),(1,0,1)]),(40,[]),(2,[(3,2,4),(0,3,4),(1,0,6)]),(2,[(1,1,3),(0,3,4)]),(2,[(3,0,3),(3,1,4)]),(0,[(0,0,4),(2,2,5),(3,1,4)]),(1,[(3,0,3),(1,1,5)]),(0,[(3,0,4),(3,1,4)]),(2,[(1,1,2),(2,3,4),(2,5,6)]),(2,[(0,3,4),(1,1,2),(2,0,1)]),(2,[(1,0,1),(3,3,4)]),(1,[(2,3,4),(1,0,1)]),(1,[(0,0,1),(2,0,4),(2,1,3),(2,2,7)]),(0,[(1,0,1),(3,3,5)]),(1,[(2,1,3),(1,4,5)]),(1,[(0,0,1),(2,1,3),(2,2,6)]),(2,[(0,0,3),(3,2,4),(1,5,6)]),(2,[(2,0,4),(1,2,5)]),(15,[(1,0,3),(1,2,3)]),(1,[(3,0,1),(2,0,1)]),(1,[(2,0,1),(0,0,1)]),(2,[(2,0,1),(1,1,2),(3,0,6)]),(24,[(1,1,3)]),(1,[(2,1,3),(0,0,1),(2,0,4)]),(1,[(2,1,4),(1,3,5)]),(2,[(2,0,1),(1,1,2),(2,0,3)]),(0,[(0,0,4),(2,0,3),(1,4,6)]),(15,[(3,2,4)]),(2,[(1,1,3),(3,0,3)]),(1,[(0,0,3),(1,4,5)]),(0,[(0,0,4),(2,0,3),(2,4,6)]),(2,[(1,0,4),(3,2,5)]),(1,[(2,3,4),(2,1,5)]),(0,[(0,0,4),(0,1,4)]),(2,[(1,1,4),(3,2,5)]),(0,[(2,0,4),(2,0,3)]),(2,[(1,1,4),(1,0,3),(0,3,4)]),(2,[(3,2,4),(0,3,4),(2,0,6)]),(2,[(3,0,4),(3,1,3)]),(2,[(3,1,4),(3,2,4),(1,1,6)]),(1,[(1,0,4)]),(15,[(1,0,2)]),(2,[(1,0,1),(1,3,4)]),(2,[(2,0,1),(3,3,4)]),(2,[(1,3,4),(3,2,5)]),(1,[(3,0,3),(2,1,5)]),(1,[(3,0,1),(1,3,5)]),(1,[(3,0,1),(2,3,4)]),(1,[(2,3,4),(1,1,3)]),(1,[]),(2,[(3,2,4),(1,0,1),(0,3,4)]),(1,[(0,0,1),(1,1,3),(3,5,6)]),(1,[(3,1,3),(1,4,5)]),(2,[(0,3,4),(2,0,3)]),(2,[(1,1,2),(0,4,5),(1,3,6)]),(2,[(3,2,4),(2,0,3),(2,4,6)]),(0,[(3,0,4),(1,3,5)]),(2,[(1,0,1),(2,3,4)]),(1,[(2,1,3),(1,0,1)]),(2,[(2,3,4),(2,0,1)]),(1,[(1,3,4),(1,0,1)]),(2,[(2,3,4),(1,1,2),(2,0,1)]),(2,[(1,0,3),(0,0,4)]),(1,[(2,0,1),(3,3,5)]),(1,[(1,0,4),(1,1,3),(0,0,6)]),(1,[(1,0,4),(0,1,5)]),(2,[(1,0,3),(3,1,4)]),(2,[(1,3,4),(2,0,1)]),(2,[(0,0,4),(3,2,4),(1,1,6)]),(1,[(1,1,3),(1,0,4)]),(2,[(3,2,4),(1,1,3),(0,4,6)]),(15,[(1,2,4)]),(2,[(3,2,4),(1,0,3),(0,3,4),(2,6,7)]),(21,[(0,2,3),(1,0,2)]),(2,[(1,1,2),(3,0,4),(2,3,6)]),(1,[(0,0,1),(1,0,3),(3,4,6)]),(2,[(3,0,3),(0,3,4),(3,1,4)]),(1,[(0,0,1),(3,0,3)]),(2,[(1,0,3),(3,1,3)]),(2,[(0,3,4),(1,1,3),(3,0,6)]),(8,[(1,1,2)]),(1,[(1,1,3),(1,4,5)]),(1,[(0,0,1),(2,3,5)]),(2,[(1,1,3),(3,0,4)]),(1,[(1,3,4),(1,1,3)]),(2,[(2,0,1),(1,1,2),(3,3,4)]),(2,[(1,1,2),(0,3,5),(1,0,6)]),(2,[(1,1,2),(0,3,5),(2,0,1)]),(0,[(3,0,4),(0,1,4)]),(2,[(0,3,4),(1,1,3),(0,0,6)]),(1,[(1,0,3),(0,1,5)]),(2,[(0,3,4),(1,1,2),(3,0,3)]),(2,[(0,0,3),(3,0,4)]),(2,[(3,1,4),(3,2,5),(2,3,4),(1,6,7)]),(2,[(1,0,3),(1,1,2),(2,4,6)]),(2,[(1,0,3),(2,3,4),(2,5,6)]),(2,[(2,0,1),(1,1,2),(1,0,4)]),(0,[(2,0,3),(0,0,4),(0,1,4)]),(2,[(3,0,3),(0,3,4),(1,1,2),(2,4,7)]),(2,[(3,2,4),(0,3,4),(2,0,1)]),(21,[(0,2,3),(1,1,3)]),(2,[(1,0,4),(3,1,5),(3,2,6)]),(1,[(2,1,4),(2,0,5)]),(1,[(1,1,3),(3,0,5)]),(1,[(1,1,3),(3,0,1)]),(2,[(0,3,4),(3,2,4),(1,0,6)]),(1,[(0,1,3),(1,0,1)]),(1,[(0,1,3),(1,1,3),(3,5,6)]),(1,[(0,1,3),(1,0,5)]),(1,[(0,0,1),(3,0,1),(1,3,6)]),(2,[(0,0,3),(3,1,4)]),(2,[(1,1,2),(3,3,4),(1,0,6)]),(2,[(3,2,4),(1,1,5),(3,0,6)]),(2,[(2,0,1),(0,3,4),(1,1,2),(2,4,7)]),(2,[(2,3,4),(2,0,3)]),(2,[(1,1,3),(0,0,3)]),(1,[(0,1,3),(1,4,5)]),(2,[(1,1,3),(0,0,4)]),(2,[(1,1,2),(1,3,4),(2,0,1)]),(0,[(2,0,3),(3,0,4),(0,1,4)]),(2,[(1,1,2),(3,3,5),(1,0,6)]),(2,[(0,3,4),(1,0,1),(1,0,3)]),(2,[(3,2,4),(2,3,4),(1,0,1)]),(0,[(2,0,3),(3,0,4),(3,1,4)]),(1,[(1,0,3),(2,1,4)]),(2,[(3,2,4),(2,3,5),(1,0,6)]),(2,[(3,2,4),(0,3,4),(1,1,6)]),(1,[(1,0,1),(2,1,3),(2,2,6)]),(2,[(0,3,4),(1,1,2),(1,0,3)]),(2,[(3,3,4),(1,1,2),(3,0,3)]),(21,[(3,2,3),(3,0,2)]),(2,[(1,1,2),(2,3,4),(1,0,6)]),(1,[(3,0,1),(3,1,3)]),(1,[(2,1,3),(2,2,5),(3,4,6)]),(1,[(2,3,4),(2,0,4)]),(0,[(1,0,3),(0,4,5)]),(2,[(1,0,3),(1,1,4)]),(2,[(1,1,2),(0,0,4),(2,3,6)]),(2,[(1,1,3),(1,0,4)]),(2,[(3,1,4),(1,1,2),(0,4,6)]),(0,[(1,0,4),(3,3,5)]),(0,[(0,0,3),(0,0,1)]),(1,[(2,1,3),(0,0,1),(1,0,4)]),(0,[(3,0,4),(2,0,3),(2,2,6)]),(1,[(2,0,1),(1,1,3)]),(1,[(1,0,1),(3,3,5)]),(2,[(3,0,3),(3,2,4),(1,1,6)]),(2,[(1,1,2),(1,0,4),(0,3,6)]),(1,[(0,0,1),(1,0,1),(3,3,6)]),(2,[(1,1,2),(3,0,4),(1,3,6)]),(1,[(1,1,3),(2,1,4)]),(2,[(1,1,2),(0,3,4),(1,0,6)]),(2,[(1,0,3),(2,3,4)]),(2,[(3,0,3),(1,1,3),(0,0,6)]),(2,[(1,1,3),(2,3,4)]),(1,[(0,0,1),(1,0,1),(3,5,6)]),(2,[(3,1,4),(0,3,4),(2,0,1)]),(0,[(1,1,3)]),(0,[(1,1,3),(0,4,5)]),(2,[(3,1,4),(1,3,5),(3,2,5)]),(2,[(0,0,4),(1,1,3),(3,0,6)]),(2,[(0,3,4),(1,0,3),(3,1,4)]),(1,[(0,0,1),(3,4,5)]),(1,[(0,0,1),(2,2,5),(1,3,5)]),(2,[(1,1,3),(0,0,5),(3,0,5)]),(2,[(1,1,3),(3,4,5)]),(2,[(3,1,4),(2,3,5),(3,2,5)]),(2,[(0,3,4),(1,3,4),(3,1,6)]),(2,[(2,0,3),(1,4,5)]),(2,[(3,2,4),(2,0,5),(0,3,4)]),(2,[(3,2,4),(1,1,3),(0,3,4)]),(2,[(1,1,2),(1,3,4),(0,3,4)]),(1,[(0,0,1),(1,1,4)]),(2,[(1,0,3),(3,4,5)]),(15,[(3,2,4),(2,1,5)]),(15,[(3,2,4),(1,3,5)]),(2,[(3,2,4),(1,1,5),(1,0,3),(0,3,4),(2,7,8)]),(2,[(0,3,4),(3,2,4),(2,3,6),(1,0,7)]),(2,[(1,1,2),(3,4,5),(2,0,1)]),(0,[(2,0,3),(3,0,4),(1,5,6)]),(0,[(0,1,4),(0,0,4),(2,2,6)]),(2,[(2,0,1),(2,3,4),(1,5,6)]),(1,[(3,1,3),(1,3,4)]),(2,[(2,0,1),(1,1,2),(1,4,5)]),(2,[(0,0,3),(1,1,2),(2,4,6)]),(1,[(2,1,3),(1,0,4)]),(1,[(0,1,3),(1,1,3)]),(1,[(1,1,4),(2,1,3),(2,2,6)]),(2,[(1,1,2),(3,0,5),(2,3,6)]),(2,[(1,1,3),(0,0,5),(0,4,5)]),(0,[(0,0,4),(2,0,3),(2,2,6)]),(1,[(2,1,3),(3,4,5)]),(1,[(1,1,3),(3,4,5)]),(2,[(1,0,4),(1,1,2),(0,5,6)]),(2,[(1,1,3),(0,0,5),(2,4,6)]),(2,[(2,0,4),(1,1,2),(3,5,6)]),(2,[(0,0,3),(1,1,2),(0,4,6)]),(0,[(0,0,3),(2,0,4)]),(2,[(3,1,4),(2,0,3)]),(1,[(3,0,1),(1,3,4)]),(1,[(3,0,1),(1,1,4)]),(1,[(2,1,3),(1,1,4)]),(1,[(1,3,4),(0,0,5)]),(1,[(1,3,4),(0,1,5)]),(1,[(0,0,1),(1,3,4)]),(2,[(0,3,4),(1,0,3),(1,1,2),(2,4,7)]),(2,[(1,1,3),(3,0,5),(0,4,5)]),(2,[(2,0,1),(1,3,4),(3,5,6)]),(1,[(0,0,1),(3,1,3),(1,5,6)]),(2,[(3,3,4),(3,2,4),(1,1,6)]),(2,[(2,0,1),(0,3,4),(1,1,2),(1,0,3)]),(2,[(1,1,3),(3,0,5),(2,4,6)]),(2,[(0,0,4),(1,0,4)]),(2,[(3,0,4),(3,2,4),(1,1,6)]),(0,[(2,0,3),(2,0,4),(1,1,6)]),(2,[(3,0,4),(2,0,4)]),(2,[(3,0,4),(2,0,3)]),(2,[(3,2,4),(1,3,5),(3,0,6)]),(2,[(3,0,4),(1,1,3),(3,5,6)]),(2,[(3,0,4),(1,1,3),(0,0,6)]),(2,[(2,0,1),(1,4,5)]),(0,[(2,0,3),(0,0,4),(2,2,6),(3,1,4)]),(2,[(3,2,4),(2,3,4),(2,0,1)]),(0,[(2,0,3),(1,4,5),(3,1,6)]),(2,[(2,0,1),(0,3,4),(1,0,3)]),(2,[(0,3,4),(3,0,3),(3,2,4),(1,1,7)]),(1,[(0,0,1),(1,0,4),(2,1,3),(2,2,7)]),(1,[(2,0,3),(1,1,4),(3,5,6)]),(0,[(2,0,4),(2,0,3),(3,1,4)]),(2,[(2,0,1),(2,3,4),(1,1,2),(2,4,7)]),(2,[(3,0,3),(3,1,4),(1,5,6)]),(2,[(0,0,3),(3,0,4),(1,5,6)]),(1,[(0,0,1),(3,0,1)]),(2,[(1,1,2),(1,3,4),(3,0,6)]),(2,[(1,1,2),(2,0,1),(0,3,5),(1,0,7)]),(2,[(1,0,3),(2,0,4),(2,3,6)]),(2,[(1,1,2),(0,0,5),(2,3,6)]),(2,[(0,3,4),(2,0,1),(1,3,6)]),(1,[(2,3,4),(0,0,4)]),(2,[(1,1,4),(2,0,3)]),(2,[(1,1,2),(2,0,1),(3,3,5),(2,4,7)]),(2,[(3,0,3),(1,1,2),(0,4,6)]),(2,[(1,0,3),(2,0,4)]),(2,[(0,3,4),(3,2,4),(1,0,6),(3,1,7)]),(1,[(2,0,4),(2,2,5)]),(0,[(1,3,4)]),(2,[(1,1,2),(0,0,5),(1,3,6)]),(0,[(3,1,4),(3,0,4),(1,3,6)]),(2,[(2,0,1),(0,3,4),(1,5,6)]),(2,[(1,0,1),(0,3,4),(3,2,4),(1,1,7)]),(2,[(1,1,3),(2,0,4),(2,3,6)]),(0,[(0,0,3),(0,0,4)]),(2,[(2,0,1),(1,0,3),(1,1,2),(2,4,7)]),(2,[(1,1,2),(0,0,4),(1,3,6)]),(2,[(2,0,1),(1,1,2),(3,3,6)]),(2,[(3,1,4),(1,0,3),(0,3,4),(2,6,7)]),(2,[(1,1,3),(2,0,4)]),(0,[(1,0,3)]),(2,[(1,0,3),(3,1,4),(2,5,6)]),(1,[(1,0,3),(3,1,5)]),(1,[(0,0,1),(2,2,5),(1,4,5)]),(1,[(2,1,3),(1,0,5)]),(2,[(0,0,3),(1,1,3),(3,0,6)]),(2,[(1,0,3),(0,0,3),(1,2,6)]),(2,[(3,2,4),(0,3,4),(1,3,5),(3,0,7)]),(1,[(3,0,1),(1,4,5)]),(1,[(2,0,1),(3,4,5)]),(2,[(0,0,4),(1,1,3),(3,5,6)]),(2,[(1,0,4),(2,0,3)]),(2,[(1,0,3),(2,0,4),(2,5,6)]),(2,[(2,0,4),(2,3,5),(1,1,6)]),(1,[(3,1,3),(2,1,3)]),(2,[(1,0,3),(1,1,2),(0,4,6)]),(1,[(0,0,1),(2,2,5),(0,3,6)]),(0,[(2,0,3),(0,0,4),(1,4,5),(3,1,7)]),(1,[(2,0,4),(2,3,4),(0,0,1)]),(2,[(3,1,4),(3,2,5),(2,0,5)]),(2,[(2,0,1),(1,1,2),(1,3,5)]),(2,[(2,0,1),(1,1,2),(2,3,4),(2,6,7)]),(1,[(1,0,3),(1,1,4)]),(2,[(1,0,4),(3,1,5),(1,3,6)]),(2,[(3,2,4),(0,0,4),(1,3,6)]),(2,[(3,1,4),(2,3,4),(2,0,1)]),(2,[(1,0,4),(1,1,3),(0,5,6)]),(2,[(2,0,1),(1,1,2),(1,3,4),(0,6,7)]),(15,[(3,0,4),(1,0,1)]),(2,[(1,1,2),(3,0,5),(1,3,6)]),(2,[(2,0,1),(1,1,2),(2,4,5)]),(1,[(2,3,4),(0,0,1)]),(2,[(2,0,4),(1,1,3),(3,5,6)]),(0,[(3,1,4),(0,0,4),(1,0,5),(3,3,7)]),(2,[(3,2,4),(0,3,4),(2,0,3)]),(2,[(1,1,3),(0,0,5),(1,4,6)]),(2,[(1,0,4),(1,1,3),(0,0,6)]),(2,[(1,0,3),(3,4,5),(1,2,6)]),(2,[(1,0,3),(3,2,4),(1,1,6)]),(1,[(2,3,4),(0,0,1),(1,1,3)]),(1,[(3,1,3),(0,0,1)]),(2,[(3,2,4),(1,0,1),(1,0,3),(0,3,4)]),(1,[(2,0,4),(1,0,1)]),(1,[(0,0,1),(2,2,5),(3,3,6)]),(2,[(1,0,3),(1,1,4),(0,3,6)]),(1,[(2,1,3),(1,1,3)]),(2,[(2,0,3),(1,1,4),(3,5,6)]),(1,[(1,3,4),(0,0,1),(2,2,6)]),(2,[(2,0,1),(1,0,4)]),(2,[(3,2,4),(1,0,3),(3,4,6)]),(1,[(2,3,4),(1,1,3),(2,0,4)]),(2,[(1,0,3),(1,1,4),(0,5,6)]),(0,[(3,3,4)]),(2,[(2,0,3),(1,0,4),(3,1,6)]),(2,[(3,1,3),(2,0,3)]),(2,[(1,1,3),(3,0,5),(1,4,6)]),(0,[(2,0,3),(2,2,5),(3,1,4)]),(1,[(0,0,1),(1,1,4),(0,3,6)]),(2,[(1,0,3),(1,1,4),(3,2,6)]),(0,[(1,3,4),(3,1,5)]),(2,[(3,2,4),(1,1,5),(0,0,6)]),(0,[(2,0,3),(2,2,5),(0,0,4),(3,1,4)]),(2,[(1,0,3),(2,0,1),(2,5,6)]),(1,[(2,1,3),(2,2,5),(3,0,6)]),(2,[(3,0,4),(3,1,3),(1,5,6)]),(2,[(1,1,2),(2,0,1),(3,3,5),(1,4,7)]),(2,[(3,2,4),(1,3,5),(0,0,6)]),(1,[(2,0,4),(2,3,4),(0,0,1),(1,1,3)]),(2,[(1,0,3),(2,0,4),(1,2,6)]),(2,[(2,0,1),(0,3,4),(1,0,3),(1,1,2),(2,4,8)]),(1,[(2,0,1),(1,3,4)]),(2,[(2,0,1),(2,3,4),(1,0,6)]),(2,[(3,2,4),(3,1,4),(1,3,6)]),(2,[(1,1,2),(1,0,3),(2,0,1),(2,6,7)]),(2,[(3,2,4),(2,0,1),(1,3,6)]),(0,[(3,1,4),(1,0,5)]),(1,[(1,0,4),(2,1,3),(2,2,6)]),(2,[(1,0,3),(2,3,4),(1,2,6)]),(2,[(3,2,4),(3,1,3),(1,0,6)]),(2,[(1,1,2),(1,0,4),(3,3,6)]),(2,[(3,0,3),(1,1,5),(1,1,2),(0,4,7)]),(2,[(3,2,4),(2,0,5),(1,3,6)]),(2,[(3,2,4),(3,0,4),(1,3,6)]),(2,[(3,2,4),(2,3,4),(1,0,3)]),(2,[(3,2,4),(2,3,4),(1,1,3)]),(0,[(3,1,4),(1,0,5),(0,0,4)]),(2,[(3,2,4),(2,3,4),(2,0,3)]),(0,[(3,1,4),(1,0,5),(3,3,6)]),(2,[(3,0,3),(1,1,2),(3,0,6)]),(2,[(0,0,3),(3,2,4),(1,1,6)]),(2,[(1,1,2),(2,0,1),(2,3,4),(1,0,7)]),(2,[(0,0,3),(1,1,2),(1,0,3)]),(0,[(0,0,4),(3,1,4),(2,2,6),(2,0,6)]),(8,[(3,0,3)]),(2,[(1,1,2),(2,0,1),(0,3,4),(1,6,7)]),(2,[(3,0,3),(1,1,2),(2,0,3)]),(1,[(2,1,3),(2,2,5),(0,0,6)]),(2,[(3,0,3),(2,0,3),(2,4,6)]),(1,[(2,1,3),(2,2,5),(2,0,5)]),(2,[(3,2,4),(2,0,1),(1,0,3),(0,3,4)]),(1,[(1,0,4),(3,1,5)]),(1,[(2,3,4),(3,0,1),(2,0,4)]),(2,[(2,0,1),(0,3,4),(1,0,6)]),(2,[(3,3,4),(1,0,1),(1,0,3)]),(2,[(3,0,3),(1,1,2),(1,0,3)]),(2,[(3,0,3),(1,1,2),(0,0,6)]),(2,[(3,3,4),(1,1,2),(1,0,3)]),(2,[(1,1,2),(2,0,4),(2,3,6),(1,1,7)]),(1,[(1,3,4),(3,1,5)]),(1,[(1,1,4),(0,0,5),(0,3,5)]),(0,[(3,1,4),(2,0,4),(1,5,6)]),(2,[(1,1,3),(3,0,5),(3,4,5)]),(0,[(3,1,4),(2,0,5),(0,0,4)]),(0,[(3,1,4),(2,2,5),(2,0,5)]),(1,[(0,0,1),(1,1,4),(3,3,6)]),(2,[(1,0,1),(1,0,3),(0,3,4),(3,2,4),(1,1,8)]),(1,[(0,0,1),(1,3,4),(1,1,3)]),(2,[(2,0,3),(1,1,2),(2,4,6)]),(1,[(3,0,1),(2,0,4),(2,2,6)]),(1,[(0,0,1),(2,3,4),(1,1,6)]),(1,[(0,0,4),(1,0,4)]),(0,[(1,0,4),(3,1,5)]),(2,[(2,0,1),(1,1,2),(0,3,4),(1,0,7)]),(2,[(3,2,4),(1,0,1),(1,0,3)]),(2,[(1,0,3),(0,0,3),(1,1,6)]),(2,[(2,0,3),(3,2,4),(1,1,6)]),(2,[(1,1,3),(0,0,5),(3,4,5)]),(2,[(3,1,4),(2,0,1),(1,0,3)]),(0,[(0,0,4),(1,0,3)]),(1,[(2,1,4),(1,1,4)]),(2,[(3,1,4),(2,0,1),(1,0,3),(0,3,4)]),(2,[(3,2,4),(0,3,4),(2,0,5),(1,3,7)]),(2,[(2,3,4),(1,1,3),(3,0,6)]),(2,[(2,3,4),(1,1,3),(0,0,6)]),(2,[(3,2,4),(0,3,4),(1,1,3),(3,0,7)]),(2,[(3,2,4),(0,3,4),(1,1,3),(0,0,7)]),(2,[(1,0,3),(0,3,4),(1,1,4),(3,2,7)]),(2,[(3,2,4),(0,3,4),(2,0,1),(1,3,7)]),(2,[(1,0,3),(0,3,4),(3,2,4),(1,1,7)]),(2,[(0,0,3),(3,1,4),(1,0,6)]),(2,[(1,1,4),(2,0,3),(2,4,6)]),(1,[(2,0,1),(2,1,3),(1,5,6)]),(2,[(1,1,4),(1,0,3),(0,4,6)]),(0,[(0,0,4),(1,0,3),(3,1,4)]),(0,[(0,0,3),(3,1,4)]),(2,[(1,1,2),(1,0,3),(3,0,3),(1,1,7)]),(1,[(3,0,1),(0,0,4)]),(0,[(1,0,3),(3,1,4)]),(2,[(2,0,1),(1,0,3),(1,1,2),(0,4,7)]),(0,[(0,0,3),(0,0,4),(3,1,4)]),(1,[(3,0,1),(1,1,4),(0,3,6)]),(1,[(1,1,4),(0,0,1),(2,2,6)]),(0,[(1,1,3),(0,0,5)]),(2,[(3,3,4),(3,2,4),(1,0,3)]),(2,[(2,0,1),(1,1,2),(0,0,6),(1,3,7)]),(1,[(0,0,1),(2,2,5),(1,1,4),(0,3,7)]),(2,[(3,3,4),(2,0,1),(1,1,2),(1,0,3)]),(0,[(1,3,4),(0,0,5)]),(2,[(3,3,4),(2,0,1),(1,0,3)]),(2,[(3,2,4),(3,1,4),(2,0,6)]),(2,[(3,2,4),(3,1,3),(2,0,6)]),(1,[(0,0,1),(2,2,5),(2,3,5)]),(1,[(0,0,1),(2,2,5),(3,4,6)]),(1,[(1,0,4),(2,0,1)]),(2,[(2,0,1),(1,1,2),(3,0,6),(1,3,7)]),(2,[(3,2,4),(2,3,5),(2,0,6)]),(1,[(2,1,3),(2,2,5),(1,0,5)]),(2,[(1,1,2),(0,3,4),(1,3,4),(3,6,7)]),(36,[(0,0,1)]),(42,[]),(2,[(2,0,3),(1,1,2),(0,4,6)]),(2,[(3,2,4),(2,0,1),(1,0,3)]),(2,[(2,0,3),(1,1,2),(3,0,3),(1,1,7)]),(2,[(0,0,3),(1,3,4),(3,5,6)]),(2,[(3,2,4),(1,1,5),(3,3,6)]),(1,[(3,0,1),(2,3,5)]),(2,[(3,2,4),(1,1,5),(0,3,6)]),(1,[(3,0,3),(2,1,5),(2,2,6)]),(1,[(0,0,4)]),(2,[(2,0,3),(1,4,5),(3,2,6)]),(2,[(2,0,3),(3,0,3),(1,1,6)]),(2,[(2,0,3),(3,2,4),(3,0,3)]),(1,[(3,1,3),(0,0,1),(2,2,6)]),(2,[(3,2,4),(1,0,1),(2,0,3)]),(2,[(1,1,2),(0,0,3),(1,0,3),(3,6,7)]),(2,[(2,3,4),(1,0,1),(3,2,4),(1,1,7)]),(2,[(2,3,4),(1,1,2),(3,3,4)]),(0,[(2,0,4),(0,0,3),(3,1,4)]),(2,[(1,0,3),(3,1,5),(1,1,2),(0,4,7)]),(1,[(3,1,4),(2,0,5)]),(1,[(2,0,1),(2,3,4),(1,1,3)]),(1,[(1,0,1),(2,0,4),(2,5,6)]),(1,[(1,1,4),(3,3,5),(0,0,5)]),(2,[(1,0,1),(1,0,3),(3,2,4),(1,1,7)]),(2,[(3,0,3),(0,0,1)]),(21,[(2,0,1),(0,1,3)]),(0,[(3,3,4),(3,1,4)]),(2,[(1,0,3),(2,0,3),(2,4,6)]),(1,[(2,3,4),(0,0,1),(2,2,6)]),(0,[(3,3,4),(2,0,5)]),(1,[(2,0,1),(2,3,4)]),(2,[(3,0,3),(3,1,4),(2,0,6)]),(0,[(3,1,4),(1,0,3),(0,4,6)]),(2,[(1,0,3),(3,0,3),(1,1,6)]),(2,[(3,0,3),(1,1,2),(0,0,1)]),(1,[(3,3,4),(2,1,3),(1,0,4)]),(2,[(3,0,3),(0,0,1),(1,1,2),(0,4,7)]),(1,[(3,3,4),(3,0,1),(1,0,4)]),(2,[(3,0,3),(2,1,5)]),(1,[(1,0,1),(2,1,3),(2,5,6)]),(1,[(2,0,1),(1,3,4),(1,1,3)]),(2,[(3,0,3),(0,3,4),(1,1,2),(0,0,1)]),(2,[(3,0,3),(0,3,4),(0,0,1),(1,1,2),(2,4,8)]),(1,[(2,0,1),(0,1,3)]),(2,[(3,1,4),(2,0,1),(0,3,4),(1,6,7)]),(2,[(3,0,3),(0,3,4),(0,0,1)]),(2,[(3,0,3),(0,0,1),(1,1,2),(2,4,7)]),(2,[(3,1,4),(2,0,1),(1,0,3),(0,3,4),(2,7,8)]),(2,[(3,1,4),(2,0,1),(2,0,3)]),(1,[(1,0,3),(0,0,1),(2,2,6)]),(1,[(2,1,4),(1,0,1)]),(1,[(3,3,4),(2,1,3),(0,0,1),(1,0,4)]),(1,[(1,1,4),(3,0,5),(0,3,5)]),(1,[(1,0,1),(2,0,3),(2,5,6)]),(1,[(3,3,4),(1,0,4)]),(1,[(1,0,1),(0,1,3),(2,5,6)]),(1,[(1,0,1),(0,0,4)]),(1,[(1,0,1),(0,0,3)]),(1,[(3,3,4),(0,0,1),(1,0,4)]),(2,[(3,1,4),(3,0,3),(0,0,1)]),(2,[(3,1,4),(3,0,3),(0,3,4),(0,0,1)]),(1,[(1,1,4),(3,0,5)]),(2,[(3,2,4),(0,0,3),(1,0,3),(3,6,7)]),(2,[(3,2,4),(0,3,4),(2,1,6)]),(2,[(2,0,4),(2,3,5),(1,1,3),(3,0,7)]),(1,[(2,0,1),(2,3,5)]),(2,[(3,2,4),(1,0,1),(1,0,3),(0,3,4),(2,7,8)]),(2,[(2,0,4),(1,1,3),(3,0,6)]),(2,[(3,2,4),(1,0,1),(3,3,6)]),(2,[(1,1,2),(0,0,3),(1,3,4),(3,6,7)]),(2,[(3,2,4),(1,0,3),(2,3,4),(2,6,7)]),(2,[(3,2,4),(1,0,5),(3,3,6)]),(2,[(2,0,3),(2,3,4),(1,2,6)]),(2,[(1,0,1),(1,0,3),(0,3,4),(2,6,7)]),(2,[(3,2,4),(1,1,3),(0,3,4),(2,6,7)]),(0,[(2,0,3),(2,2,5),(2,4,5)]),(1,[(3,0,1),(3,3,5)]),(2,[(2,0,3),(1,1,4),(3,2,6)]),(1,[(1,0,4),(0,0,4),(1,3,6)]),(2,[(3,2,4),(2,0,1),(0,3,4),(1,6,7)]),(2,[(3,2,4),(2,0,1),(1,0,3),(0,3,4),(2,7,8)]),(2,[(2,0,3),(1,0,4),(3,2,6)]),(1,[(0,0,1),(3,0,4)]),(31,[(0,0,1)]),(1,[(2,1,3),(0,0,1),(1,0,4),(3,3,4),(2,7,8)]),(1,[(3,0,1),(2,0,4),(1,5,6)]),(2,[(2,0,1),(3,0,4)]),(2,[(2,0,1),(3,0,3)]),(2,[(3,2,4),(2,0,1),(2,0,3)]),(2,[(2,0,1),(2,0,3),(1,1,2),(2,4,7)]),(2,[(3,2,4),(2,0,3),(1,4,6)]),(2,[(2,0,1),(2,0,3),(1,1,2),(0,4,7)]),(2,[(0,3,4),(2,1,5)]),(2,[(3,2,4),(3,0,3),(0,0,1)]),(1,[(3,0,1),(2,0,3)]),(2,[(3,2,4),(3,0,3),(0,3,4),(0,0,1)]),(2,[(2,0,1),(1,1,2),(3,0,4)]),(2,[(3,2,4),(3,0,3),(2,0,3),(2,4,7)]),(2,[(2,0,1),(1,1,2),(3,0,3)]),(2,[(2,0,1),(1,1,2),(2,3,5)]),(1,[(0,0,1),(2,2,5),(1,1,4),(3,3,7)]),(2,[(3,3,4),(3,0,3),(0,0,1)]),(2,[(2,0,1),(1,1,2),(1,0,3),(0,3,4),(2,7,8)]),(1,[(0,0,1),(2,2,5),(1,0,3),(3,4,7)]),(1,[(2,0,4),(2,2,5),(2,1,5)]),(2,[(3,3,4),(3,0,3),(1,1,2),(0,0,1)]),(1,[(3,0,1),(1,1,4),(3,3,6)]),(0,[(0,0,3),(0,0,4),(2,2,6)]),(2,[(1,1,2),(0,4,5),(2,0,6)]),(1,[(1,1,3),(0,1,3),(1,4,6)]),(2,[(2,0,1),(1,0,3),(0,3,4),(2,6,7)]),(2,[(1,1,2),(0,4,5),(3,1,4),(1,3,7)]),(1,[(2,0,4),(2,2,5),(1,1,5)]),(2,[(1,1,2),(1,0,3),(0,3,4),(2,6,7)]),(1,[(3,0,1),(1,0,4)]),(0,[(0,0,3),(0,1,4)]),(1,[(3,0,1),(0,0,3)]),(1,[(0,0,1),(1,0,4),(3,3,4),(2,6,7)]),(0,[(0,0,3),(0,1,4),(1,5,6)]),(1,[(2,0,3),(2,1,4),(1,5,6)]),(0,[(0,0,4),(2,0,3),(2,2,6),(2,4,6)]),(2,[(1,1,2),(2,4,5),(1,0,3),(0,3,4),(2,7,8)]),(2,[(1,1,2),(2,4,5),(2,0,1),(0,3,4),(1,7,8)]),(2,[(1,1,3),(0,3,4),(2,5,6)]),(1,[(0,0,1),(0,3,4),(1,0,6)]),(2,[(1,0,1),(2,0,3),(3,2,4),(1,1,7)]),(2,[(3,0,3),(1,1,2),(2,1,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,5,9,11,17,19,21,23,25,27,37,38,39,42,43,46,47,50,51,53,54,55,58,59,62,63],[0,2,3,4,6,7,8,10,12,13,14,15,16,18,20,22,24,26,28,29,30,31,32,33,34,35,36,40,41,44,45,48,49,52,56,57,60,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,32,512,2048,131072,524288,2097152,8388608,33554432,134217728,137438953472,274877906944,549755813888,4398046511104,8796093022208,70368744177664,140737488355328,1125899906842624,2251799813685248,9007199254740992,18014398509481984,36028797018963968,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,4,8,16,64,128,256,1024,4096,8192,16384,32768,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,1099511627776,2199023255552,17592186044416,35184372088832,281474976710656,562949953421312,4503599627370496,72057594037927936,144115188075855872,1152921504606846976,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 912 912 274877906943 26 38 274877906944 (ofL [274877906945,18014398509547520,4294967296,281474976711680,67108864,4398046511120,288230376152760320,68719476736,4503599627386880,1073741824,70368744177920,16777216,1099511627780,72057594038190080,17179869184,1125899906846720]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P_2 : List (List Nat) := []
def stop_d_2 := dS 4 [0x184adb3f3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (dH stop_P_2 912 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_2 : 1 = stop_d_2.length := by decide +kernel
def stop_P_3 : List (List Nat) := []
def stop_d_3 := dS 40 [0x4a35e68a8438184a35e43858691d43865d48643858630d438b1d48641889674d41889684d4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (dH stop_P_3 912 1 [0xd]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 8 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[48,916,915,914,917,912,913,676]]
def stop_d_4_0 := dS 576 [0x758b9e20575869905796d58605758691d05765d486053818168c57d0e620571bd62058962093d5896208c5b1d8868a84532d5860685d52f62068558630d0685b1d4860685586268a85102d68a8454a168a82854a1668a854a168a8451668a8dfd5b1d668a84598668a8285732d58605758630d057b1d486051668a88c53817d620517d62068577a1684d578ee7a6257a16290e577a586257a95d1245385ed62056ad8962057a162c2d575862e1d503e88124503e162457cce62057a88b2d2457ab2d624558620f7e5f0e5862057858691d557865d48655381c170d45381b970d4518a2d533f2453871d5862538b2e6205385862f953816f92853818586253818102d4538184a128538184a165381670d28538181674d538184a1453861d186253858625a538481691d53865d6245381898628538181684d538d0e62053858330d4538b1d4834538b1d8824538586268538481630d538b1d624518a2d103d4538aee620538181610e53809e620538181660e54816cc6851889374d45381bd62058962074d538188962851889384d458962084d51889629c57a8889245aed8962057a89624548896cc0538181613d5785862685380dd620538181697d548167b685]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 8) (nx := stop_x_3) (dH stop_P_4 912 40 [0x4123d23410033bf0d641d365fd243f52323d0d0278f0667d0ed00]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 := dS 102 [0x23f40d20845f808d3b8d451889394d451370d46e45cb48896051bd620085fbe58620558620772f558620b0e540e586205381816f7d51889608285586391d08565d4863085d9d8819945d9d1699457586a7d05]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 8) (nx := stop_x_3) (dH stop_P_4 920 5 [0x73f0741]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 113 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[48,67,2,223,0,69,7,19,42,954,370,955,953,947,952,584],[936,534,942,919,918,928,915,929,920,935,972,944,39,950,951,945],[1015,912,17,946,949,959,960,957,939,926,943,916,1002,968,969,913],[28,1013,1017,1021,363,1014,1020,921,934,981,684,1006,985,1000,4,20],[991,992,1019,917,937,924,938,579,967,988,961,49,240,993,438,44],[730,927,925,962,671,931,973,933,676,986,923,922,148,984,990,941],[217,980,989,1005,996,648,997,266,998,999,983,1022,970,1011,643,1003],[982,987,21,343,948,1008,979,1012,1004,35,974,971,966,994,9,975],[965,1016,115,914,963,1]]
def stop_d_5_0 := dS 669 [0x38aed1620638162060e6387a16246384816cc06381816cc467a1324f0d64813cc68468812cc6846162cc68463818b3d1246381bd320468932074d4638188934286381888892463848896206388962028638188962468932084d461889329c46896209c5896209c468889209c4689efe209c46aed89320467a89324548893cc04688892cc0468962cc0461889a93246b3d8932046893237d0467818a2d124638785862063878181628638181313d4638162013d63818162fb63888178d04638881e4d04638962f12046b0da2d12046388822d2046bcd7832684678583268467848162686781626828678a2d12684678b3d12684678a2d89204678888926846893268fb4678b3d89204689a920fb46583067e546748164b06780dd62056781816597d6380dd32046381813497d63848164b063818164b4638edd1620638162097d6748167b063848167b0648137b68461627b684655da2d12046db16206fe6db7a16246db586205db4a120286db98620286433f38b20086bc38b2c5d0860fdbc38b2086bc38ba7d056140d8b20086138b00894d60fdbc320846bc3a7d05462abc38b056bc32c5d08462abc30546749586206134e2fa0461320923f46162fa0686132623f04601d399054601d32068467588a6206323fa6d20546c0d162068616206823d616268c3d46]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 113) (nx := stop_x_4) (dH stop_P_5 912 97 [0xd9ada7aa0ba09fed70ba8b6cdfb17fe18fe0bfe1afedea1efed09fe9a0bfedddcaa220fe21fe26ddc9add389f1e04fe0e215fe9a604feeaaa09fedddd212fe28bca08b0ed14fecad7b249fe55c49fe5c005cdd7b07b07b6cd440a5a8822fe88]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 669 [0x7162013d678181613d563871d58324638b2e32046385832f9463813f94286385b1c1246385b1b9246382b13046381858324638181c1428638181b94286381370d428638181374d4638181b92463861d18324638181c8d246388812f9463888582046385b8812468812a2e04609381888146381888142863818a2d1246d838583206d83818132863848162f9638586205384858620638dad1620638162f94638586204638102d2046385b162286384a120286384a1620638162074d6385b162463848160286384a12046162a2e0463818481626093818164638181628538181642863818162286381816221d6381816281d6381644d24638481625a6381625a286381691d24638483a160638183a16463869d162463806d16246384816590638181659463848986206389862028638189862463858632063818163286381344d2463818135946381898324638181384d4638162084d638181629c6a2d1209c4638d0e320463818140d24638f1e162063818162f0d6140d209c4616209cf0d6385832684638481330d4638b1d32453888130d24638481626863816268286381630d24638aee32046381813410e6381888103d46a2d103d204638481603d0638181603d463828e1620638162010e638e7d162463809e32046381813460e6387a8812463818881cc46]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 113) (nx := stop_x_4) (dH stop_P_5 931 146 [0x1cdb33ff3bcf1a092a1cb1bbddab3afe17fe9b0a3a4a11e1f1dfed0a24af1091a2a335bd326fe14fe5a6afbd33dfb94a14b3b38af3afe18fe0d3a1d011ddd00fe00fe8a00fe0d0dda0bfe00fed001d0138bf1bddd386f01010dfe26fe8ad025fe20fe25fe21feddc3acf7278fddaeb6afa0cfed0d60afeec6648fe0e6d8bfadbadd6c3a4f1bfe01dfed01bfedd3a2fda245fea]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 669 [0x3817d32046a2d1ab20463827d16206381620c2d617d320684627d1620686162068c2d6162688cd4600d758620600df4d1620600d162093d600d16ab028600d1620c2d61620684dd677a1384d4678ee7a324677a1613f2467a132490e677a58324677a1b924675ed62057233f1620677a16269e677a162582f6e7d7a1624677a48162675862ea0677a16228679862041e677a98624677a98324641d7a88124641d7a162467a16246a695d12ea046385ed32046386ad162066ad893204688892ea0468962ea0467a16268467a1324c2d67a16ab246162ea0c2d642d75862067192f1620671620292f642d7a88124642d7a16246881a4e204616a4e2046162068efd61620681ad67a13241ad675832e1d46748162e1d67162e1d28603e132458812eae1d46162eae1d468812e1d6846162e1d68467cce32046748b2d62067b2d62028688b2d206846b2d62068467ab2d324588b2d2ea046b2d62ea04658320f7e46f0e583204613f92cd546781c170d546781b970d54671d78586256392f58620567be5862056785862f956f9d5862056f0e48162065ad58620567816f9528678185862567818102d54678184a1528678184a1656781670d528678184a154661d781862567858625a5678481691d567865d62546781898652867785862067781816286]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 113) (nx := stop_x_4) (dH stop_P_5 961 97 [0x27fed3cfed3d2f3d1f3d0f45fe441cfe05fe3ffedd05fed45fed305fe378f40fe024f40fed1cfed0b0b604feeadaa0ed332fe0efe44fe0efe42fe4c746fe3c4c3c732fed4c3cdd0efed42fe46fedd3c4f4afe5cb5bbdb34dfd1a4afed592a4a4b340f3bab3a9b19fe5b10fed1bd0cac8aca0a01]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 668 [0x896209a46f33f1320462b130684608d7fd130461368a1d428632d58306846d52f320684658330d06846b1d48306846583268a8461c168a842861b968a842861b9268a8461368a84dfd6b1d368a845bcd8820684688582068468812b5d68467fd8812046881268a1d46b1d882068460988168a84688168a8428632d88168a84688130d68a846d858320686d81368a828639dadd16206f6e16068461672e06846933f1206846bcd6206846586206854858620686586206846162b5d6846102d2068464a120682864a162068648160682864a12068467fd1620461620852f4616268a1d4632d4816068616206898e616206890e6481630d0686b52f1620686162068dfd6b1d62068464816268a86091668a8461668a82851668a8428616268a828632d1668a8461630d68a846483a1606863a1668a8461626881e4601d62068464816590686165968a846d03f1620461626882d4687d620684648986206869862068286986268a84658632068616368a8286135968a846983268a846732d583046758330d0467b1d4830467b1d882046758620686732d4816067481630d067b1d6204671668a82861368a88c461620688c616268a89a685e16209a698620689a61626809d46d6d162684695d120684688acd2068467586ab206717d6205717d6ab206798620c2d6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 113) (nx := stop_x_4) (dH stop_P_5 981 92 [0x2afe3e3feb43fe0cfe13fe07fe1137fe2cfe1ffe5a0afe2cfe1ddf0ffe06fe1d5a16a32afe43fe307fe39fe3ffe306fe24fe28fe7a0ffed0dfa013fed37feecd1ffe01d11c7fddd16fe16fe02fe16feddd0110dfe39fe02fed021fca23fe30feeb36fe0cfe0afe23fe30fe6ad36fedfadec0ed4427fe3cfe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 := dS 670 [0x7184a102867184a1606716070d2867184a1046761d6205761d1862067882f16206758620a867102d0a84675b16a828674a10a828674a160a8674a10a84671816a82867162015e6722d6202867586205a6796d4816067481691d06765d620467165aa828673abdd160673a5862067bc3a620674c4a1206701d62028675862590674a1259067483a159067bdd1620671dd12046716282d28616282d863f46787d620286c7d16202861620e1e4672a98604679869904679880e20467f4d98620679802d20467984a202867984a6206706e98620679862093d67984a2046718986028679862081d679860a828674a1b920672a9830467983990467181608c6716203de67160a88c673a1608c67165908c67986208c672a1609a67169909a641d758620641d16208c616201ed9a67162049e67162853f06783d3a16067164e2f2067643f16206783d165906783d98620679895d206a67586206a672ee1620679895d2046d6d16209a6718a2d12463875862067dad1620638162093d67162074d638718162863818138c463816208c638181629a616209a0fe67162084d67d0e320467f1e162067481603d0674816cc0671bd320468932093d46748896206789620286893208c46896209a5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 113) (nx := stop_x_4) (dH stop_P_5 998 58 [0x4b361f3bab3a44339b07fe06fe24fe353f28fe0ffe29fe3efe5bd35fed1bd0c34fe34fe0e7a1aff0dfe8a02fe2cfc6a03fe44fe03fe2ffe02c2c2efed3e9fdba03fe2ffed0bd2efe0bd22]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 := dS 671 [0x18896208461858632086181302d084638181608286181608d3d286181a963286184a1308286184a16308616370d08286184a13084661d1863208658d181624618d2d12084658325a0846586325a08696d58630564816391d086586391d05665d632084665d4863056d2d125a08461391d590846d858620086983990a3d469832f908465b98320846bbd98320462b983205618cb98308461898320d08461898a9324609189830846189830842869ee98320846983f52f208461833d983084645d33d32084645d33d3a854633d32b5e5469832cbe08461834d98308463f13f205460ce983208461898630828698344d2084698620f8d4698d2d20084698391d2084618983a3084669d9832084606d983208461898359084698bdd32056d9d13994563d133ad046758399046758dc20467583a7d04675886e20467583ce204672b583206748582c2067582c2046758b9204671c25e204672b1c120672b1b92061b9226d04671c1070d4671b9070d468fd88199046881993ad04672b88120688120e1e46d9d88120468fd169904616993ad0461623ad046771d58620638d758620675ce5862068ce7586206758620f964fd75862067f4d586206748169906758620c96097586206725e6202867160f92867586202867484a120672b16206d9d162046718586206718102d046]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 113) (nx := stop_x_4) (dH stop_P_5 1006 70 [0x7c22a4a0d12f6f12fcf4b3b377fab3a9b83dfe5b29fe1b33fe4bfe3dfed3efe19fe33fe0c2b22fed35fe10feac2b2b238f8aac2b3f2f3f1f6601fe43bfe0e40cb0bbdd370fddbd31a01fe3d097a2a4a]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 := dS 670 [0x583ade20086cee6ed5832466ed58320846cee583204658320b0e4640e5832046091a93f94609583f908462b13f908462b58300846cbd583205658eb2c2056584cd32056f8132b8d4608d13b8d04613b8d042862b1a9304643d18140d2461897e140d0846182dd40d20846703f140d20846182dd320846e8e1813246181394d4e2d638181394d463818134f7d6188932fc461813162f084618130874d4618893084286181308b7e461813088ad286181346e42861c1370d084613070dafd461370d64e5461b9370d084618e13a842862dd88200846888920fc46cb8889204688134e20461320f3f04617e2f3204618132fe0846381888120d4618888920846091813dd34658320d8d461813d8d4286d858a93206d871d5832086d85886e2056d85832f9086d8185832086d8181a93286d861d183208658320f8d4658d58320461320d63f46187e2046b6f8e2a16046f9e16990462be1699546132ce0a3d4638ead16206381620f7d689620fc46cb896204638cb48160638481620d064889620086dad1620086481620b0e640e481620638586200865862008d3d658a96320671d586320865863a7d05658b9e3205631e5862008658620dfe558620692f56c0e5862008658632f908658eb62008658653d200862fd58620502e58620565863990568962008286163f9082861816308f7d618134be084638181620d46]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 113) (nx := stop_x_4) (dH stop_P_5 1014 80 [0x47fe6b3fff48fed11fe11fe738fe0e231febc0d12fe7c1afe331f9ccb54bfe70ed38febb52dfe0a2f2dfe25df37af322f15febccc20344fcc0d1efe08fe08fe2bfe47fe2bfe6b5ad0e0adb33af3bfe3eff8cd8c44d1a2c3f6b446bdd01fe7c59bc5d]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 := dS 98 [0x140da53f20846140d2049d468932094d46cb488930461bd3200846b2e320084612e5832008658320088ad671d58a9324671d5839ad084671d583a7d084658320ae0846fbe583204658320772f46]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 113) (nx := stop_x_4) (dH stop_P_5 1024 10 [0xd31fe2cc08fe335f883faf8c]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 := (((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7)))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 686 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[2,7,0,4,17,20,19,23,16,25,1,3,8,18,11,44],[15,21,48,9,10,28,36,67,42,64,69,14,35,68,52,29],[33,115,6,59,22,13,39,81,231,148,184,65,215,328,49,240],[56,26,55,217,98,75,266,422,282,66,433,216,223,162,343,241],[431,458,24,381,467,63,500,1012,1065,86,506,501,1378,1357,388,363],[300,370,376,354,5,1139,1256,1049,1363,1022,1023,57,1032,1041,456,455],[613,451,1465,1059,1138,1058,1060,43,548,1061,1005,1098,1062,1029,1078,537],[1081,72,1082,1009,430,1534,610,1056,1028,1438,1095,1084,1066,1398,1097,1076],[1027,1042,50,583,1096,1070,1093,1089,1092,1057,481,1072,1064,962,963,1079],[1071,477,1085,438,1491,1094,1402,1099,1054,1051,1047,1077,1045,1073,1086,1104],[1397,1053,139,1044,384,53,1050,27,1046,471,1163,1396,1039,1038,112,1117],[1120,352,80,1476,1043,1075,930,587,1371,1021,1024,1535,1528,1343,1529,1068],[1525,1026,999,979,1383,1538,1379,1000,538,1388,535,586,1331,533,983,1330],[1001,622,1253,1317,1384,1382,1514,1311,1395,1400,1308,1401,984,1513,581,1530],[733,1393,1405,964,208,974,1415,1274,1498,971,1524,563,1509,1551,1273,953],[916,948,1269,947,1244,944,920,943,923,1243,1412,1242,1240,1417,47,1007],[1241,1497,30,1496,601,1439,1456,1088,1224,1488,1444,97,1445,998,682,691],[1213,1484,1207,1483,1482,1210,1455,409,1206,1345,942,1486,1105,1188,1040,598],[1122,1485,1106,1048,1010,986,1171,1157,1192,1052,1571,1167,1055,1111,532,365],[1162,1069,941,1115,1576,1156,1006,1478,1116,1121]]
def stop_d_6_0 := dS 734 [0x460901d320547701d3204601d50d320468a2f01d32054713221e05613221e053c713221e054701d320543c731d1326846073f320546137b018d547137bfa0547553f3205461a93251d469832051d5477162051d473813251d46132fa51d084713251d0843c7b9d13dcd05472a13dcd05471399dcd0547132a63f008471324e3f008472a13f2d054796d13f2d05471399f2d054762d2a1304662d1399046b8e132070e473fe132070e470c132353f460c1313d546592f0c325460c13e4d546963f0c132460c13254abd70ed0c132460c1399546592f320546e8d58320565832f2d05662d58320460c583254662d1b920460c1b92546763f1b9205470c1327c46181325fd46e8d18132084718132f2d0847bed181324618c2f3200847132008ba2f4738d588a30547463f5832054758320e20547588a3054287d8588a32057588a6320577588a3204774818a6207718a620287718a25904771320e23f477db2f13204718a62068471320263f547163f1320547a6d1f53f20547103fa6d120547a6d12054d53f76d2fa6d120547c0d1a9320477c0d16206c0d1320684738c0d132047c0d137b05472ac0d1305471a9320423d77162023d6132068423d7381320423d7713282d4608d1382d546787d3204613590c3d54798320c3d54771620c3d4713268c3d46132c3d5490d7749c0d12047718a2fa047132fa0523d7c0d132053c7,0x1d32008]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 912 253 [0x5b0e1a0e5b1a200d0066005b0800fa331e11e0800881a1a223a43e380119b2e35e0688b0a8b0a410a410a0a0eca6a111e4a220e1b6a1e9a1a1a449a9a3e46aca1146a1e14140e1ca6a6aca11441e21a1a1e21a1a3e21a1a3e23e1a1e21b0a1e6a7b1a1a7b17b1a7b1a7b1a7b0e1a7b1a0a1a0a1a11a911990e13a0e1420ffe2b6feb6fe7cd220aa00aa392f391fba390fdcbb2a0abbd0fef01e30e271e30392f00dfa042770e32e0391ffadcd40020e311000a0a330a38b8b20111e0390f0e1fafad1e091002aa2aa]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 751 [0x300894d47132008633f47573f138b2008713f83f8b200876be38b2056138b2c5d086bc38b20086bc38b20c5d570fdbc38b205738dbc38b20572a138b05611d138b20087138b20fc0875838b2056132c5d0846138b2c5d08472a138b0547bc32054c979bbc32046bc3200846bc320508470fdbc32054738dbc320547bc38b205c97bc38b200847bc38b205287bc320c5d547bc320542871320473f08a5d71320fc08a5d7583205a5d62a13019d46b8ec5e132047c5e3fe1320475832019d466be3205464913c33f054713259d0f23f472a1359d0547139959d0547b9d1399054709495830547492b130547d849583205749586320577d5e1320477492a130477491399047713259d04774958320474913226d0477494816207749162028771320b43f477132e03f0474913268a847491620684777a49132471320d43f547132eb2f0547381849132472a13fa0547373f132fa0471a932fa04729e132046132fa0ee2f4739e13fa05471399fa054745e132fa057132fa0d7d2871320d7d428718132fa084713272d0d7d477132fa02877162fa06132fa0684738132fa047134bfa054729e49132047a6d12fa0547a8d1320684713248e0846132fa21e0571a932043c7181320843c774813203c713206843c738132043c7a6d120543c71320d7d43c74c1399054745e13205474c132068471327dd084601d32054c979b01d32046,0x92d1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 918 250 [0x3a1f3a0a0a14a47cfe41fb4afb3a1fdfb111e20e10a0a1e10a0a18fe18fe2d2f2d2f3a5f2d2f3b1eea3a5f1e9c3a4feafbfbd39ef1cd1cdfb0ffe0e6dfebb39ef351f1d4d11eaea3e24e90e0a18fe18fe990a0a39df939cf1b39cf1c04fe04fe3bfbea0e3b04fe3b3b0eea1e9ceafb3a0fea3bd1cfb1cd0ffed1cea39df91cdd1ceaea3e20e6acaeaea1e211228b06aca6a8b4a6abefeaa54aaa0cabefe0aad4aaaaa4aaa00220e0bcfe015154ca6a8d0d9188003a6a4a6a3a10a1a0aaaa5e30e0bcfe0e202a12a1dfa040d84a2adc990a0a0099080a1a4a312afa140396f1b395f91e1000e911ad80e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 744 [0x684f0d73878b3d12047381a920fb47381a920490d7781a9209c47781a9204f0d7781a9268463878888920473889320fb473889320490d778893209c4778893268467889a920464813067e547485834b05470dd320546d848134b057134b54d0547481634b057132983f05479834b20547748134b0477164b2047780dd3205477818135497d77848164b0577818164b54778edd162057781620597d73848134b0473818134b4638edd132047381320497d738164b204778783f1205473831d881204738132018d47134b018d5473813204abd7583f320546137b07c460ed1813246d848137b057481637b05798327b0547748137b04771627b0477848167b0577818167b5473848137b047381627b0471327b684678083f12054713205b2f5471320b03f5473855d881204713813f0546381320a0e47137b0a0e5473813204a9e767db4d320547b4d32058ae47f73fb4d320547bc2fb4d320547b4dd9e320547b4d320a6e547db132046fe7db7a1324676e58320565832075d56db583204609b4d320547db12c2046b4d32075d5287b4d32054287db1b92046db1b9204287132873f04671e5830546773f320546583ded0546db16204bae7db16dae2047db16289e047db4816206586201a5609db162047db16202864a1201a5287db16204287db3a162047db16259047db9862046986201a528792d140d200847673f13200847,0x78132]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 935 325 [0xfa0e043c0f3bcf443bbf08fe0380f04011d012e314e03befdcc00c381f3bdf3bbf0c0379f3e0d313d2e11e311d2e3d1e12e33bafdeaea1e2b5fe8b08b5fed2703b8f3b6f3b3b7f48fe3b5f0bb7fe3b7fb9fed3b2f0ad3b1f0a8ab7fe1613b5f4b9fe94e140e13b2f2a1d340d403b1fddddba9bfa0408c840441e21e11b0a001e1b11b1b13a1bbfe802bbfe0e0fe2aadf8fe00bbdfe48abdfe10e0fe4a408febadf8fe44c8fe14d0e1004d1e0d0a0a0e044002293f2aa83abf53aaf6aca11ca1b1b6a11ecec3e20b0b5e23a9f2277fed5fe222a2aaaaa11aaaa0dc7c7c1122001a1a1e21a1a22eaea3e218ff2ddba8a8a1e9a227c0e23a9f9a0e209fe0cfed248f0e20b0b217fe3e9a227c7c22dada3a8f2dfe2eff2eff3a7f2eff3c2cd22dfe21e7c29a3a7f3e9a001fed7cfe7a3a80e4a0a8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 737 [0x3848162047093816204738162028638162042873816692047381816246381625a46383a1620473816259047389862046384816320738163202873818163247381325904738983204638132084d4738181329c473816209c63816209c4738881209c47381efe209c4738f1e13204738181324f0d738140d204638140d204f0d738881204f0d7381620f0d63816204f0d713209c4f0d73848132684738132684287381330d246388812684638162684638481303d04738181303d463828e132047381320410e738e7d132463888103d2047381603d204738aed132047381320460e7387a13246384813cc047381813cc46388812cc04738162cc047132cc04f0d7132cc684638181a924638b3d1204638181a9324738b3d1320473813204f6d73813237d0471a93209c471a93204f0d7384889320473889320428738188932463888892046388962046893209c468932cc04689a9320463878583204738781813428738781888124778a2d120463878a2d1204738784816207387816202873878181624738132013d473818132fb47381620fb6381620fb4756d388812047381378d0463813e4d046383bd1320473818132490d7381620490d738b0d8812047381325a463822d3204639d78132684778132e9d684778481326847781326842877816268463878881268473813268fb473813268490d778132689c47]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 961 748 [0x3a0033fe03a0661e04033fe00dfcfed6afe5a3e36afe003efe06afe0e05a3efe0dd87fe20fe2a1d396fe52a501ffed0e180fe7ffe5530ff1d130ff5e1c8fe117b0e15d2b2b0555a5a8dfe5a5a55add0dfed54e31e0ba0088fe1e08a3f8f113fbf3faf3f7f92e17b2e13f6f2a1d3140d403f5f50dfe1990e152e1d54ddddddbac5fe2a1d3a2fe14eafe40fcfe39fe30fe199113eaf116194fe92e18a3ecf1096fe3d6f1d3f0f3ebf92e160e1d4d8dfe3d5fdddbadd88fe63d4f1d162a2ac8fe2a2ad4e2add0e0112a16d3fe3a911990e13a2e1d3aac0e3a5a5a3a0e5a08fe08fe7b689fe32af560043d2f440413a3a035ff43d1f040429ff3e1f2a1d33d6fa2fe012a3e3f0c03e0fd01d3e2f3dff9119913ddf2e189fe990e194fe11d11feac11fe00cebfe5a11fe5a5a3d5fcc5a0c5addd2efe0c4e3003dcf3dbf0e02efe003d4f2e305e1a2fedd35cfebfe0dd0d0d03e1afed2ad1e2ad2e2a33dd0e3112a1e3d5c0c30e13d3113d5e33cffa9fe63babfe0bfe46443d0fd427fe443c7f0e43acf59fe408fe08fe27fe3c1f3bff27fe8adb7febdfe454feabfe453fedaffeb9fe2a08fe143cdf3ccf41daffe9b4dd44e34004040e048c3caf3c9f3c8f11d2e33e11e011d0e312e042a12a9b2ad18fe3c6fccd1118fe010e35e011d0e313e0fafa3d354fed3e0fefa053feddfa02a0e31e0ba00f8fe0043bef2bd053bdf500fa00,0xefe8abadd32ffe3cddda0efe09fe2cfeda2bfedadaddda67fe1eb1fe69feb1fedfcfe2c1ffe3e0fb1fedbad29fed25fe09fe0dddddd9b9b6cfe6efe1e6ffe7afe6ffeddbaba1dfed6ffe6ffe40bf406f3f7f3ebf3a22fe3dff6ffe0dfe30fedd1dfed18fe0ba2e37e0dd08fe3cdba43cdbaddddd05fe9c6e30001fe2e08a41d23fe4d9b172fe73fe91d12ad0d05fe9c2e304fe2e011440df40cf403def11d40bf9b3a3ddfc5fedd14fe5e3003efe014fe0e03dcf30e04003efe33fe3dbf00ebfed5a433fe3d9fa4fe407f2a2a1d31eafe19b22fe406f3eafd3a41e3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 747 [0x162570978181654778181652867818165428778181625287781816221d577818162581d7781644d254778481625a57781625a5287781691d254778483a1605778183a1654769d781625477806d1625477848165905778181659547784898620577898620528778189862547785863205778181635287781344d2547781813595477818983254777858320477781813428777848162077781620287778181624713205dd4287132013d5dd47d8132013d571632013d577132013d4771620fb678181313d54778162013d577818162fb5771378d046713e4d046150d3e4d0467888178d05471378d0fb54778881e4d054713e4d0fb5477ce13e4d0463bd163205773bd132047783bd1620577818162590d778962f120547132015e54722d32054287722d3204622d50d32046e92f22d3205471320bde561320bde547788822d2054722d3205490d77ce22d3204638132f9463848132f9473858320463848583204738dad132047093848130473812c2046385b13246385b132428738481304287381c1204287381b92046381b920428738132074d4738136904287132a2e046381848132470938181346381813428638181324287381813221d473818132481d738181d5d324738488812047093888120473888120428738881692047381888124638a2d12046d8384813207d8381320287d83818132473813254d047384816206,0x781848]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1074 426 [0xb32fe2ffe4bddd2e9f2e9fe8fe2e9ffcdfc442cfed4feabfed4fed4fedfc29fefc2bfe4bd0b4ffe4b3dfe33dff2fe454fd5efe67feddeffe0b5ffe4b6cfe1dfee9fe1a0b60fe4b6efe15fe6bfe62fee8fe69fed7afee2fe17fe247fe6b65fed4fefc23fee4fe72fe73fe2e2fea9fe77fe77fe65fe0bfe6c8adb5febbfe254fe09fe65fe453fe3cdaaba44ff44ffaa4d4e34000e404444ef3cdf244ef3ccfdaffe70114a4a0070110011003caf083c9f0812e0443c8f8c201100110e08003c6f80012e0131fe1e164fe63fe0e92e160e18a61fe2a31fe5dfe95bfeeb58fe55fe45fe51fe47fedebd5fe46fe663e5fdeb7bfeebd3432f2a13e5f36140fe1e142e30e12e041fe42fe199162e144fe4afe4bfe6c6c8a0efe0dd44cfe03c4dfe19fe40e3dc2e0d19fe4efe43c14442f42bf403e4f2ad1e2a43bf427f0112a32fe6cd98a6c38fe2ffe1e17b0e16c0e136af4e1dd36fe34fe2cfe29fe23fe3cfe3cfe0bfed0bfedeafe663e3f3cfe19bd2bfe0bfe16c6c4ffed98a6c6c19bd3dfe50fe09fe4ddcc38fe52fed436fe56fe3c57fe5addd7dfe7dfeba0e9b447dfe7dfe3faf3f0f3e2f7dfe9b438f539fed35fe27fe27fe05a40af5a35fe5a3f9f5a5a1e27fe4491fed09fe34fe13cdba123cf23cf8a32fe1e8a5efe5ffe60fe1e24fe62fe24fe8ad3c0efe08fe08fed24fed24fe24fe0cfe20fe3f8f3ecf3e1f24fec5fed,0x4bd0b4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 750 [0x2ea0477a13246a67a132046a7162ea046a7386ad132047381320441e7388812ea04738162ea047132ea04f0d78932ea0467a1326846162ea068477a13ab246132ea04c2d716ab2ea04742d758320477192f13204771320292f477ab2f1204642d7481620742d7162028742d88120684742d1620684742d7a1324642d8812ea04742d162ea04713a4e204671620efd6132068efd47716201ad613206841ad7132ea041ad7748132e1d477132e1d428778812e1d467162e1d46132eae1d46788120e1d4771620e1d47132e1d6846748b2d320477b2d3204287788b2d20467b2d62046b2d3206846b2d32ea04671d785832547392f583205477be58320547785832f9547f9d58320547f0e481320475ad583205475ae481305477813f954287785b1c12547785b1b925471320a43f4287481302cd547782b130547136902cd5477818583254778181c15428778181b954287781370d5428778181b9254761d78183254778181c8d25477818ddd125477818117e2547788812f954778885820547f9d88120547785b881254778881207c474ae88120547097818881547781888154287d8785832057d878181352877848162f95778586205678485862057f9d48162057485ad16205778162f954778586205475ad162054778102d20547785b1625287784a1205287784a162057785b16254778481605287784a120547162fee0547,0x41d16]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1117 403 [0x2d4a6a6a112b064f064f1e2b48ef0e2b110eca12dd70fe2a1d3f6fe144039fe4489fd30feba6488f2a3eaf6d2a94fe1e2a33dd3e32a2e15487f12a993e1005bad1486f12b2bedfe2e2b0e1dfbfedd0483feb479f6471f9a482f471f3481faa0acac2255aaaad8a478f470f9addda477f46ff06fe41bfe46ef2b47cf47bfba2afedc46df07fe480f47ff147af116146cf1b0e1476f1e1d475f47ef46bfd474f47df646af476f1e2add1e0275e32e047cfdfa2770e32e047bffadcdd6478fd393fe0477facac093fe5a1bfe5a475f93fe5add5a4e32e02afe0474f00d1e2a00dd1e0fa5a1bfeba02afe3e1dd1e091470fd3f4fe046ff0f4fe5a46ef5a46bff4fe5add5a0e32e046df046af003e1dd1e0d1e2a00dd1e0464f44df34cf2463f3bde6fe1c1afffe5dfe276fe1a45ff468f1b45efd3bbb48fe75fe467f31fe44feaa4afe00cf00cfd40fe4afefe5bfe24b466f4cfe4b465f4efedd458f443f4dfe7c456fcdfe243ff1a1a64fe17fe58fe41fe5a5a38fef3fef9fe4bf5fe36fe55fe1e8f17fe68fe34fe4b0b75fefffe61fe0b0bfefe0b0b455fd0b6bfe0d4f45fe17fe3cff17fe17fe22db0bdd0b0bd7bfe76fe45efddd75fe63fedb51fe1a8f9fe56fe4b4bfe45aff7fe459f26fe85fe42fe0a0bd0efef3fe52fe8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 748 [0x785e162047798620684779832068471326809d461320688c4713268a89a471620689a61620689a4741d88120684741d16206847d6d132684683d1320684732d132046a713268a846a716206846a77bd881206847acd32068467583ab204771b9ab2047717d32046717d3ab20477881208cd4774816ab207716ab20287727d16206727d16ab20771620c2d6716ab20c2d77e7d162047716208cd4771628be0477986ab2047716320c2d771328be0477983ab20473827d1320473813204c2d738881ab20473816ab204727d132068471320684c2d7132688cd4616ab20684700d7583204700df4d13204700d132093d477c23f1204600d7481620700d7162028700d8812046a700d162046a71320a33f46a700d88120684700d1620684700d13ab0428700d13204c2d700d881ab204700d16ab2047713204dd287716204dd61320684dd47748132062e77162062e6132068462e7788120eed4771620eed471320eed46a771321b2f4675ed320467d83f1324677a13269e4777a1324582f777a1c83f3247e7d7a1324677a481324775832ea04777a132428771b92ea04777a88124677a8812047d877a1324776ad162067162041e677a1624677a16204777a162ea47716203fd477167ae2ea47748162ea077162ea02877a83f16204779862ea04777a16324779832ea04741d7a1324641d8812ea047]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1168 433 [0x4b9f0ba4b8f001fe02e195d8fe0e909914bcf4bbffa11ddbfefa2e2b14fe2bd14fed2bbad2e2bd2b0e7dfa4b5fca0e5defe1e100a4fe1bbbbcafaca2dd4b4f2b0e2a6ad01fe1e04b3f0224b2f224aff4abf3b3b4b1f45481fd482fe3fe0e2722d9a0e24adf4aaf1e57d27552eaf2eaf4b0f2eaf574acf4a9f4a3ffbfe4a4a2fbfe270dfe0eefeaa72daa04adf2a1d31404acf5ddd0dfe4aafd9fa01fe4a9f1e10e5eefe00ddbabad4a7f3b4a6f4a5facac2255aaaadd4a4a210fede3fe0afe74a4a05a2346f5a4a2f0bb0e3fe4a3f47efdd47df04a20afe5e32e2004a2f0e302a1dfa4a310fe770e31e0bbfabbfa5aba00eca1e26a6a21b1b6a5549bf2548cf0e577ca6a112ad499fd1b6a55d498f56a10e5497f11511d155990e1496f49df1b6a5deb495f549cf494f56ad19fe00fe0e5490f55480f2b2b0e539fe39fe54500feca6a9a9a550afe0e9ad9a0e570fe51e9a2e510fe5d2b2becfe2b55496f494f55cafecafe492fcafedd5f1fe48ef5edfe47ff5f1fe00fe00fe5cafecafed30fe2730fe487fca055baedfe500feca5500fe5d8a55d0e5dda5aa72dd05fe342f5491f1b56a5d05fe490ff1fe56a1100fe1b1b6a11d48df]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 740 [0x78962046893209a4639dadd132047f6e13068461372e068461320e9d47ed7bcd32068461eb32068475832068464858320684709481306847132b5d684612c20684612c3206847481306842871c1206842871b92068461b9206842871b93206847136906842877fd1320461320852f4613268a1d46e0d1320684732d48130684713206898e47132068490e7481330d06847b52f132068471320684dfd7b1d32068464813268a847091368a8461368a8428613268a8428732d1368a8461330d68a8461ebd32684639d88120684788120e9d68474888120684709881206847881206842878816920684732d88120684788130d206847881268a846d8481320687d8132068287d813268a84713254d06847add1620684739d1620684716206847ed71620e9d6847481620686481620684709162068471620682861620684287166920684732d16206847e7d162068471620683fd471630d20684716268a84685e162068473a162068474c162068471625906847114d620684798620684648163206871632068287163268a8471325906847d81620684798320684698632068477f6e1304671372e0467bcd32046758320684771b9206847732d48130477481330d0477b1d3204671368a84287732d8812047788130d20477881268a84774816206877162068287732d16204771630d2047716268a847]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1213 528 [0xfe1505fdc2c019fe19fe503ffaba504ffa2c00d50bf4fdf4e6fd0e100110e598fe000e1d3e14fcf4e4f00911e04e3f1d8a14e2fd9fa01fe4e1f87fe8a4e0f507fd4dff1502ffadc4def401f2a2ad2e2a501f2a2a4fbf4ddf12a12a8abafe6cd9adfebffe6c1151f3e138ef15e2addb4feb8fec1fec6fecefe328f328f1fadc2fe994f8f4d7f92a2a2e1991d1e14f7f4d6fd19110e2a33fa1e34f1fd2b50fe0cfed2badfe4d4e7fb4fe4ebf2c57fed54d4f8f5a480fe4f7f41bfed2b5a1bfedd44dd320f320fba2efa91fed0cfeb8fe12cdba23cf4f4fd8fed5defedddd07fe20fe8a4e3f4e0f0e8abafe8a4d5f4d1f49fe49fe4ccf49fe2c1cfec4fec4fed49fed49fe49fe1cfe8ad07febffe2cbadd1ffeda1cfe0cfedadac1fedac2fedd2f1f2f1f4cbf2f1fdc6fed25fe0cfeddbadd4d7f0ba0dfeddeefe487f7ffed4d6fddba2afed07fe02afedddddbabaddfafa4d4f4d0f1e25ff4caf25ff0ddc4fe2cbadbcfed07fefa2cdd392fd07febadd07fe005fedd05fed04fe04fed1fe04fe07fe07fe8a6b54fefa1dcefefa2c53fedfa014c7f4c6f9ddc1005fe05fed04fed1fe1e04fed1fe04fe04fe009770eca6a77111e4a222a2a22a4c5f4c4f4c1f46fe0ca4c0fd554bff4c3fd87fed1e2a4a4c2f4bef6dfe2a401f1e2a1e4a2ad6fe45ad9a80fe45a5a4c0f4bff8ad20fe5d6fe51ffedbbbad273d37ffeba0ddbfe0ca,0xdd0c2e3510f50ff0e32efe2efe3488f5e311f6feda6fe3dd3a6fe3cc0e34f4f50ef1154f3f1e5113e2a54f2f12a12ad6b1e2a500f4f0f6b2a3c5f2a46feeb50af508feb506f4fff4f6f4eff4edf4c9f3beba9feebeb4eef98a50df1e14fef4ecf003e1faba4e01c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 754 [0x7162009d4709716209a7716209a28742e7162047716208c477163208c741d7583204741d7481620741d13208c4741d16209a67881201ed47716201ed4713201ed9a47788156e204771656e204778812e5e0477162e5e04775832046a772ee1320477132049e477d6d8812047783d881204778816dd2047d8783d132077d6d16206a7783d16206783d16206a77166dd206a771816206a771620a86a7795d1206a6795d16206795d16206a7716205a6a773a16206a771625906a77986206a67d6d1620477ba16206a7783d1620477166dd204774816206a771669206a7795d12046795d16204779862046a7783d16320779832046a7d6d13209a47132009d46a713208c46a716209a6a671320753f471320e83f4678812014e47132014e46a77881d8e20477881216e04713216e046a77acd3204287788acd2046387583204738f4d1320477dad13204738132093d477132074d4738718134287387188812477a2d120463874816207387162028738718162473813208c4738181329a473816209a63816209a4713209a0fe473883d132047381813246a7388812046a738162046a713203c2f46a77132084d47716209c67f1e13204771620f0d67481303d047788103d204771603d204774813cc04778812cc0477162cc047132cc046a774889320477893204287788892046]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1300 378 [0x700d8fecaddfe07077227095fe62292fe6bd2527f95fe2d0e200531f0e30fa5a531fba011d27270277204ef528f527f0530f5410fe210fe99fe278f278f52ef52bf97fe97fe52af97fe5552cf52df97fe97fe1e5710fed700550052cfd77331e0529f2b2dd7d7ddecfed2e320099fedefe0702202d3d0e05a221e5a4b5f5a48df228caa526fac01e2aad2aa200199fe00eca672d770e9a22ddfeaa0112e208c0fa5a0eca62016fe225a4b4f25a523f46fe6515f9a16522f515f301521f4514f520faa009dfe0bfe65524f5d35feac35fe05a366f5a0e35fe5a4aef5a59fe59fe1e08fe8ad20fe70fe517f516f513f9a2d9dfed1ffed7512f06feda0feca0dfe00fe1451ef51df4511f1da0fe9b70fedd14fe5e30051bf050e0510f30e040e750ffccdcca4fe2a19bca505a2326f326f051afaa02d5e32e2014fe14fe0e30518f3d3d770e300701e6afe517f4d270516f096fe58dfe42700fed88fe0bbbb5bb513fd3f6fe06a2a0c0512fd000ca6fe5a11fe11fe5a489f5acc0c5a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := dS 756 [0x775e16204771620bbe477b0d1620287716a5e20477162cfd047722d6204674816205a7716205a287796d16204771691d204771625aa8477483a16067483a162077183a1604773a160a84773a168b20773a1620287769d1620477162081e4774c162028774c3a12047716207dd47701d62046706d16204771620ced47748165906748162590771625902877181659047716590a84773a12590477114d6202877114d259047716282d467162082d47787d62046c7d1620467986204c97748986206097986204779862028679862042877189862047798620a8477986205a477983a620477986259047745d9862047733d9862047734d986204772a16304771639904775863206716b92028774a1320287718163028771632081d771344d204771630a82877181359047713590a84771b92590477983204c97097983204779832042877189832047798320a847745d9832047733d9832047734d983204779863202877983205a477983a32047798325904772a1309a477139909a4771dc209a47712c209a4771b9209a4771c1208c4771123f208c477181308c47713203de477130a88c47d8713208c7716209a09d742e716209a7716208c6716209a8c771816209a771620a89a7716205a9a773a16209a771625909a77986209a6716209ac97]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1332 370 [0xd560f06fe2272722d20e31e005fe05fe0055ef55df8ad5efe7efe67fedd270d3effe038df0d228a8a21efe9a9a22d25ffe4d5f1efed552fda206cfeda4d4f2d7c7c2aaaa71dfe4d3fdaa556f06fe2551f02d20e32e04d2f0027e9fe8a8a1efe0e9a5e260fe4d1f1efe20e7cd22dda26efeda04d0fd7c0dda550f54ef06fe13fe2c2d62d24e32e0d0e001fe04cef2d20e32e04cdf002d24e32e0d00ddd243f243f3e9a16fe20e6bfe9a0e262fe4ccf2d16fed22dffe83fedd74fed06fe06fedecfe69fe4cbf2dd2d7afed4caf02216fe216fe21e4f350f39a74fe218bf9a18bf274fe168f78fe53df1b21fe53cf1b2e2fe202fe2befe2b6fe3e9a2247fe4c9f6b6baa53efd4a65feda8a23feaa0e4fecefe72fe04c7fdd20022016fe73fe4c6f32302274fe02200200535f7ca534f74a07070aa00aa00afe0aa53bf51ef53afaa02539f4bcf0afe0550afe5553bf539f2dfe7538f537f1e90fe536f90fe5551df4bbf5595fe0afe90fe90fe2d2da0feddbfe050d2ddfeaa7d2d3e32004b8f0e30dd77]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 := dS 737 [0x716ce204671c8d20467181c8d20472e2f132046748d3204671382f20467143e20461320193f46758320a84775b13a8428771c10a8428771b90a8428771b920a84771813a842877881e5d204778812e3d04772a88104672a88120477881990467881992047788120f94778858204609748881207788120b5d4775b881204778816920287788120a1d47c7d8812046881226d04609718881047718881042870978810a84778810a842877188812a847d87583206d8718130287d87130a8287716e5d20477162e3d04774ce16204772a1604672a16204771699046716992047780e1620477162078e477481620f9775862057485862064fd748162077f4d16206748f4d162077481620c9771620f947758620467f4d162047097481620771620b5d477102d204671602d2047738e16204775b162028774a12028674a1620674a16202877162093d67162093d28766e7162028775b1620477ba1620287748160286748162028774a1204674a1620477162093d47716692028771620a1d4716226d046716226d04771848162070971816047718160286718160428771816202877162021d6718162021d77162081d6718162081d771644d20477b62f1620477481620a87097160a8477160a82867160a8428771620a8287718162a847]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1378 554 [0x291fe34fedab8feda22772028a8a78fe78fe2edf2edf54bf2edf8a8a535f78a8aca78a725cfe25fe21fe21fe2eef2eef54af2eef534f725fe25fedd4a4a5cfe270d549f35bf008c070770e8a43fea8fe61fe02fea7fe9afe02fe02fe9a55ff9a559f9a555f9a9ad9a02fe9adaafeaafe9a6bfe9a0d4f9a9a02fe45fe523f4eff4c1f02fe4b3f4a7f495f483f9a92fe175f9ad9a9ad02fe02fe1e9a2202fe2d266fe3e9a27bfe4eef257cf57bf2d25548f2b10fe518ff0e2b4a6f522d2b28ada1fe243fe763fe202fed229ffe66fe3e9a1e292fe528f251fe4edf04ef04ef022d9efe4ecf22570f8afeaa056fe4ebf4a4a07547f357f074a774a9bfe2da4bfe771fe56ff565f216f772dfef7fe4eaf56ef564f557f554f3afe545f0e3afeaaaa1e3afe85fe4e9f552546f3afe2b0afe2b72b2b543f0e2b521f2b4a5f2b70e2b775d06fe742fe28a8a70e9a22722d220efe1cfe71fed06fe7d778ffe8cfe216f72dfe2dfe7552fe4e7f552542f3afe7070700e7d13fe7098fe4e4fd98fe0e9a1e2024adad8ada32fe22ffedad2dd2caf2cafdffe2caf8ad8ada12fe2cfeda9dfedadad8a229fe12fe8a2bfe0e278a8a1e2d3e9a22558a8adad78a4ffe277d2f0f2f0f540f2f0f570eda23dfeaa7360ff2fe2700fe4a8adadbafebffeda25fed2dadda12fedaddda7efe0e290fda83fe290fdadac1fedad6fe22dc6fe12fec2fed0,0xaa01100aa019fe19fe0043ff221100226a6a26a2a2aaa01e2a00aa011001122009afe506f9bfe2da505f19fe19feda504f503f12fe778fe50fe50fe8c8c721fe57fe57fedd8c8c5a5764feaafe1e258fe4fff21e5f2bdf71feacfe4fef41fed75a54fcf9a9a225ad25ad53e238fe8ffe2570fda50fe36feadfe57fe8cfe28afedab4feaa55fe4f6f1e8f1e8faafe2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 := dS 749 [0x984a3205471898632084718986305287986320581d798344d2054798630a852879875e32054712d986204616d98620547986200846b798d2d20546983a5e205479832cfd054798325a084696d9832054798391d2054798325aa8547983a320084748983a3205718983a30547983a30a8547983a38b2057983a320528769d983205479832081e547983207dd5479832590084706d9832054798320ced54718983590547983590a85479814d320528798320aad46983282d5469832082d5477b9d2a13047763d13990478fd139904613993ad0461323ad04672a04d1046704d19904671dc26bd04772a1dc04671dc9904671326bd04772a1dc304771dc39904774813990477481dc20477583204c97771d583204738d7583204775ce58320478ce75832047758320f9474fd758320477f4d5832047097485832077482b13207097583204774812c20674812c204774812c32077130f942877583204287712c20286712c32028775b1c120477ba1b9204771b920d1e4775b1b920477481b9204771b92093d4766e71c12047725e320428772b1304672b1320672b132028771c1692028771b9692028772b13204771b96920477130a1d42877e0d1320287c7d132042871320e1e46d9d13204613226d0428771858320477181c1042877181b904287713070d42877181b92047761d32046761d1832047]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1418 276 [0x542fd0fe7afecbfe59cf93ffe5a3fddffee8fe15fe540fd83fe0e9a204df04df8d885a1f6bd883ffe5a0f00cbcbd383cb30cbfe9c3ffecb59bfd02d2859dfcb59cfdd0d382e381e30808599f4a4ac3fec0fe1b4a6a6a4a6a4a4ad1e2a6a4a588f583f4a4ad4a13e5582f0e54a770eca6a771e6dfeca6a6aba6a6a771e6a1e71e6dfe4a4aaa05cfe598f1b2597f3ebd2da1fe581f36efdd244df580f31cfd257ff57efbceba8fe5dfe57cf657bf592f593fd34ff9ffe591f277d372f1172d38a8a43fe31fe2590f66fe70e2a771144fe4afe2d35707658ff9a4ad0577f2240fe50df4a4a114a4a58ef58dfddacfe9efe058cf2a2a50bf2013fe1e1586f54cf1e0912a0e1585f572f9911002da7fe5bfeda58bf4cfeda58af4efedd56df443f4dfe2256bf0e9a2ebeb3b3b56afcdfe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 := dS 755 [0x590547132595a08471391d59054713595aa8547483a1359057bdd16320571dd1305461dd135905471dd132054716320aad28713590aad46132590aad47163282d5287135982d5461325982d547335e282d5461359082d547e0d1620528787d6320528787d32590547d8481620087d85862056d8181620847983e5d205479832e3d05472a98305462a9832054798399054698399205472b3f9832054711d98320084798320fc0847cb98320084798320d20084798a9320464898320084798320f9547099832008470948983205798320b5d547693f983205475b983205479832008428706e983205479836920084798369205287983207c4698320a1d547189832084609189830547189830542879ee98320547099830a85479830a854287189832a8547593f9832054745d9832084645d9832a8547983f52f205479832443f0547c63f98320547983493f2054798320133f469832b5e54698320b5e54733d9832008471833d983054733d9830a854745d33d32054733d320ace54733d39ce20547be2f9832054798320cbe547283f9832054745d32e3e054734d9832008471834d983054734d9830a854734d32e3e054734d983a72f205734d983205213f70ce9832054798320393f54733d34d3205472a9863054798639905479880e3205474898632008798302d2054798632008287984a3205287984a63205706e98632057,0x1816359084712d16259047d2d1259054722d32]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1445 227 [0x4b6efe0a59cf2e1f0aba5bafd80e01efe552f59bf0ffe0800551f13fe8b381e3550f8b381e3088e3080813fe54ef7a28fe6bdababdb2db0e2abab7a0a15fe15fe53df375f8efe8efe302fd53cf302f08080289c5b3fcb01fe5b2f0cb5b1f37cf39c39c1e315fecb5b7fea5bd37feccfe5b4f5b6fdcbdcfe37fe8efed8d6b800abab0837feccfedcfedd73fed5acf5a7f01fe0cbcb5aefd2fed2d15fed8efe205b5b0f8f0e5b5abf5b5b05adfd2fecbcb5aaf3d383cb3382e35b33ab35a9f1e35b35b5acf5abfcb5a8fd5aaf3ddcbd5a6fd5b5b5a7f9c1e6fd2fecbd246f31dffd37fe2d237fe054bf1b54af1b549f08015fe62fe9c9c547fd0fe69fe546f545f26fe544f26fe18af]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 := dS 757 [0xd16320472b1632057163207c28718cb16308471816320d0847381816208471816208d3d47181a96324718481632087185863205709181630847181302d05471816308286184a1305287184a163057163070d528718163084287184a1305471816320828761d63205618163221d08761d18632057882f16320571816320881d7b93f3205461344d2084616344d20847586320a8571302d0a85475b163a852874a130a852874a1630a8574a130a854718163a852871620f8d4658d16204612d181620471816d162547181620846b712d1620a847d2d120084618d2d120547d2d120a8547dced2d120547993fd2d120547893fd2d120547d2d162008471632015e5722d6320528711d1325a08471325afc08471a9325a46481325a0847583205a5471325a084287135aa8542874816325a0875863205a5716325a0828796d4816305716391d208474816391d05765d63205471635aa8528712d16205a47dce162054716d1625a5471625a0846b7d2d1205a547483a16300873abdd1630573a58632057183a163084712d3a1620473ad2d120547bc3a63205769d163208474c4a1320573a1dd1305474c3a13052871eb620528701d6320528701d3205a5473a01d320547139959054706d132084613695900847135907c4613590a1d54745e135905471325907c47181359084606d163208474816359008758632590574a13259057,0xbb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1467 293 [0xfb15b5ffb09efe5b4f0ffe13fe8b5b3f93a1dcffe0ad5b2f9d7fed3a03adbad9fedafe7b6ba5b1f32af7b632fe4b0ae1fe0b4bda7fefefe2ffeccfefb4be7fed570ff9fe2cfed23fedd5c9f5c8f7a7a1e238fd0fe238ffc5c7ffcd56ff45afd56ef459f37ffd56df458f7a29fefdfedcfe3cfefcd8ffef3fe2bfe0afc0b0b56bf6b0e20b220eab224b4ffe0a0a5c5f0bd56af456f569f4b3dfe0a0a08001e6e4fe62c5f2c5ff2fe0a5a3f2c5f9afe8afe9bfe565f564f35af8cfe12fe88fafa167f167f5a2f167f79fe7a7a3e5b7a88c4fe80ed5c3f6b7a5c3f7a30ef7ad7a5bbf5a1f30ef561f560f3a818fe7b7b1e30a0a95c2f92d1a1c1ba25bff5efe15c1fd5c0f5bef55ffdb2455f67fe55efbbd5bffeffefb5bafbaba5bdf5a0ffbd55df454f5bcf8bddd55cf453fcb0ffe7efe0e85bbfd5ffe0b55af559f283f6cfecbfefb4b1a558f283f1dfe3ffe91a557f26fe8b2556f828160e19910a86b800abab80a0a0e672fe62e1f2e1f1a1ae9fe59df90a1a0b60fe555f554f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 := dS 753 [0x1a93247d81848132087d8185832057d8181308286d81813208287d861d32056d81813221d087d861d1832057d8181320881d7d858320a857d81813a85287d81888120847d8aa3f132047d87a3f13204732e1320846d832e132084708d1320f8d4712d5a3f1324613202a3f08471320082c2f4713200849d6b71a1e200846b78b3f132008471322de0846481320f8d4758d4813204713dbe200847132f90846b712d583204616d58320547583200846b713692044e47bbd132046b72ad132008475bd132046b75cd13207c471320c2e46b758d18132461813244e4618cb130846b7181320d0846b72a1ccd605472a160de0547163990a3d4763d16990547169901e054713992ce054713c93f200847ead163200871632008f7d71324be0084711d38162047381620fc4738cb162047381620d2047896200846cb4816300874816320d00873848162008748162008d3d7481a963207481632f9087481eb620087481653d200872fd481620602e4816205758632008671d5863205738d5863205731e5862056c0e586205648586320087586320f95758eb6205658653d205648163990571632f908475863205c97586320084709586320571302d2008475b16320828738162008287162008d3d2871a963202874a1320082874a1b9320574a163200875b16320847481630082871630f9528758632052874a13200847484a132057,0xd818cb130847d8181320d0847d818]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1491 388 [0x7a82fe7a84fe7a7ad7a7a34fed303f303f68fe7a68fe7a7a4b7a68fe0a0aecec22ab0e27a5f7f7ad7a0a5c3f160e1691e11e917a8c8c6a511ca1b1b6a11448810a1e164e160e915f6f97a2a986fe97a161e286fed2286fe3becd67a3ab0fe13a7a83a2a4a8dd7a7a9b79fe911990e13a0e17a7a13a282f282f44282f282f13a0a00cfdc0fe8b5eff5b8f1bc0fe8bddd45a45eef0a5d2f5edf00a5d1f5a3a3a5ecf9cfeba034bf3a5ebfa3fecffeddba8d82efe5e8f5d4fd85cff2efe0c8e5b889cfe0b0ba3fedd8a5e4f0cfedd09fe09fe2f6f5e3f2fcf09fe445e2f0b61fe5afe0aaefe2d7fc7fe2bcfb2fec9fe288f288f1e9a227c0e25d7f9a0e2b2fed2bcf5d6fd6b0be1fe0b45fed47fedd0e0b5c1fec28fe5e1f0b5def5dbf9c59fed581f464f33efd2e6fe580fdbcd1e2dbc22d22ab2bcd0ebc9ae6fe9aabab220b7bfe0baefec7fec9feead0ba8fe76fe2fffe6bd2c3f2c3f0e6b276fe25eab6bdd6b0e2d220eab225cfe8b5d5f5afe63fe1a0a0a1a5b7f90bddba1fe28fe51feea5c2fea59fe9ffe01ffe7fe56fe4bfe4bd7fe2cd3c3cd9fedafe3c5c9ff7fe53ef5c8f85fe382f42fe5b6f910a0b0efe5afe0bd43fe75fe66fefdfe52fe10a71fe26fe8b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 := dS 749 [0x4761d18320846181c8d3208471300b3f54618ddd132084718132084b4e7ede181320847181317e20847195e50d204648d50d320461fa3f32046ea3f130546130a8afd42871325c2f05472a881ccd0547881ccd205478813990a3d4763d8819905471399da3f0547881320a3d4763d8812054788150e20084788140d2008470ad8813008478813c4e00847d4e8812008478818de20084700e8813200878813200849d71e93f32008477de8812008471322fe0084711d3888120473888120fc4738cb88120473888120d2047888920084688132f90847881eb200847885832008470913dd320475b881320847bbd8813204713dd36920472b88132057881320c2e47e0d88120084718cb8813084718881320d08473818881208471813dd32460918881308471888130842872a130f1d4613990f1d469ed08d13204758320f1d469ed13204287132ca3ff1d4618130f1d4287130a8f1d4287481320d8d475832007d5471320d8d428718132d8d46181307d5428758e4e30546139972d0547cae132084658372d0546136972d008471372d0a1d54713272d07c47181372d0846d8ead132008713ba3f200847d8cb48130087d8481320d0087d8481a93207d848132f9087d858320086d871d5832057d84858320087d858320f957482ad1320087d82ad1320087d8132f90847d8583200847d81a9320287d8bbd132047d85bd132047,0x1c13070d5471b93070d547181b9320847761d32054761d50d3204694e1813208]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1530 320 [0xd58bf466f0b4a4ad0add7a58af465f0b4dfe1a6b3b226623b6ea1a1aea5f7f5c5fcdfe6ea1a1aea0e1aea1aea43ff0a1a1a0a0a223a10a0e1a0a1a1a113e31e6a22024a4a4e300a0a22ab0a2dc3fe4a6ac3fe4a6a5a4a85a845d3a85a685a03fe83a443a85a85a43a45110a603f80608f4cc336f607f8bfe4acdac11fedac601f11fe0eac11fe80e0c64fe610a1a658fe0b681feea1a600f41fe61d3a803fe3adacfe4a2a8b5ad85a3a13a18bfe3a10add3accd600f63a3a10e3a27cf27cf4427cf27cf38fed1fdfe36fee7fe4b63bfef5fe0e6aca0e2a6a4a4a6b81fe1e2ca1b1e11bca1b1b3bfe25df225df2a981fe93bd12a3bfe13bfe0e13a91e1991df5feeaea221691e19911a1a1e21e0a0e60e9b62c1f2c1f442c1f2c1f00a7a7a322f45fdf7a7aa5fe1e8fec84feec55fed5fcfec0b28fed376fdbd2ececa5feddb2d5f356f7a7a28fe82fe4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 := dS 740 [0xe13204287132046e42875b1b932084758b93205471324a3f00847140d69200847184e69200847136900894d47134e32046132b8d0461a932b8d047132b8d008471a9369042872b13008469b3f2b1305472b1303b2f5472b14cd30547cbd2b1305472b14cd32057de3f2b1320572b137b3f2057cbd2b13205714cd32052872b1c1320572b1b9320572a1307c465bd08d130465bde81320475bd191320471843f3204613206b3f4608d1bee30462b1307c46583207c46187e32046e0d2a130547e0d1c1205287e0d1b92052871324b3f05287cbd13205287c7de0d1320287e0d1320e1e4718132ae084618150e32084711d43d181324718140d2084618140d32084718184e20846180ad1308461819fd32084718132fc4e2d718130894d46d4e18132084718130847ee61813084f7d618135ee20847181320844ee711d3818132473818132fc4738181320d4618132089c4718132084f0d71813cc0846188932084612e18132084718132088ad471858e13084618b3d1a93247181a9324f6d743d181a93247181a9324e2d718b3d132084718132084f6d700e181320847181320849d47181a1e320847181eb3208471858320846091813fc0847091835d13084709181a934609181a93084743d1813084287381813084287181308d3d4287181a934286181c1308428718130afd4287181364e54287181b930842871370d084286,0x132008b7e471320088ad2875b1a9324613f90842865b1c132084718]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1551 452 [0xa611f1610f113a3a323f323f7a7a0e648fe48fe667a5afe31fe62f8f2f8f44fe16160af12ab3fe4afedb590f24a4a03fe03fe7a0a03fe7a3a87a3a5a0a3a11606f02e12e3000e4c620f4c4c387f4c4c04cd4cd4c03fe0a1e03fe4c61ffd4a0a40fed31ff0a4a2a2a4a8b58ef4a2a8b58df0e1bbb1b1b2e0a4a1e36b31e11e34c91e4a1e00e94a9934abb34a4a0a0a22ababeaeaababea1c1e2abab7b7b05f3f114a4a4e306aca4a1e0160e1691e13a661ef619fd67a2e622fe6d6e5fee5fede5fe3a3e6d6e5fee5fe22fe3a90a1ad900a1a7a7a3a3a1e9b2a8f2a8f3a5442a8f2a8f3a14e91e13a0d618f0a0a3ad3a3a617f3a0e250f2e3a250f250f3a13a3a1e130bf30bf1e13e3a7a5d2f616f3a301f301f48fe7a2e0a60a1a0a1a7a6122fe9b1d3a615f1d8bfecffe92e13a4e10a1a111a13a8c162e1691e1d1612f1e1601f5cff189fe0e9125af2e19917a1a0a3a610f0a1a1a12e90e1d3fe7b67b667b6d3fe3a0a1a3a3a1a3a0a0a1a0a3a7b13a6ea1a1aea84fee1fe5bfe61aea1aea0e1aea614f7b110e67b36cf7b3a3a13a32bfd3ad7fe60bfed1ad3cfe7ad7ad6cd9fe2faf7b7b82fedafe6c62fbf2fbf2f7f667a4cfe4b0a6b3fe60efb3fe60dfd60cf7a4efe0a4b60bf7a7a1e61a1a60ef1a1a60bf7a5c7f443f61e2b0f1a1a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 := dS 742 [0x1a930461a93c4e04600e1a9320471a932049d47b3d13204e2d7132028d4f6d713237d04e2d7132ffe00847cb481304e2d738cb481304738481320d04748893200847dad1320084712e481320087481320088ad713be3f200847cb13f908461320df908461a932f9461eb39905471eba920461eb32f90847481320b0e4740e481320471353d2f908471fb3f2054658399054658dc32054743d58320084758320084e2d7385832008475832008d3d4758a932046eb3f5832008475832008cb3f47583208d2f4671d5832084671d5839ad0547583a7d054671d583a7d05475886e320547583ce320547bfe583200847583200ae54731e583200847583a72f205658320dfe4658320692f5475837fe200847583ade2056bb3f58320466ed58325466ed58320547c03f5830546c0e5832008474858399054771d48583208475832f9084658eb3200847583201fe46583254e54658353d2008472fd583204602e58320547091a9337d0471a9dee32047091337d008471dee320084709481a930470913f90846094813f90847094858300847095830f9547482b13008472b130f95472b58305460958eb32057cbd481320572b1eb320572b1353d20572b5832056ab3f583205472b58320547481eb2c20574812c53d20574814cd320574813543f205748582c32057582c32054713226e08461320162f084713200874d4789320084287,0xc3f1a9320471a932ffe04713237d04f6d70ad]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1571 374 [0x3fe04c4c3a1e10e1afe0e6115e4c1e1afeb0fe4b0fe4c3a803fe803fe9cfe18a8334f63af8aa3fe1d29ff5e8f95c2a9639f95e7f690a9639f97a1637f331f11636f00a961a2e11e97a7a90a0e9690a629f1e641e11e2b7f66113e362bef5e6f62bf92befb2fe2a962af911661a1aeaea3b3bdb5d5f598f3bdb597f2221f6b1aea5e4f6d5fedddd77fe77fe1aea5e3f665fdf5e2f660e77fe6635f6bcea1a1ebfeaea1e25fcf5e1f44dfd08cf92e63b333fea634f633fea1a1ad1a66db5e0f596f6d1c5fbf595fdb594f0ffe21a632fd1a1c5defea1e7f6630feaea3e2d630f225ddf1e23bd5dcf135f62ff62cf662df1a1aea6bd0e22eab2262cfbc2e20ebcdbcbcdd3b1a1a1e25dbf1b1a9333f38ff61afafe0e61e1aa5feaefe5dfe608cf1a1a08cf2d8fc7fe6ec1a1a1e21a1a1e2ecea62af6c9fe6225d7f2262afd225d6fd3b364f14a14629f61ff1d1a1e10a313f0afafe313f627ffafe626fd1a1a0a627f626f31ffd8b6bd22624ff0fe625f8b2a4a8b1a1a593f3bf0fed1a2624f2a2c4ff0fe2c4f592fdddb591f2990a0a00994a0a614f110a613f85c12a612f0c85d4f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 := dS 389 [0x13d33f05461033f205462a130ac3f462a1354e546f8e2a130468fd63d1399047f9e13990462be13995462a130a3d4663d2a13054704d13990a3d4763d04d199054704d1320a3d4763d04d1205472a13027e461399027e461399c52f054706d1dc325471dc3990a3d4763d1dc9905471dc9901e054713996bd054711d150e3204743d140d2046140d2243f084697e140d2008472dd40d2008462dd32008460ad138c3f0846e8e13204619fd320fc47132094d4e2d7cb19fd32047293f132008477c3f1320084711d132049d47140d2028d4611d1a1e32047cd2f13200847ead132803f08471325c3f008471322c3f0084738132a52f04738132094d4738ead1320473813204f7d711d13209c47cb13204f0d789320fc46cb8932046b3d13204f6d7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 686) (nx := stop_x_5) (dH stop_P_6 1595 221 [0xa0a22110e6aca0e6aca78fe5f2f0eca6a599f4a4a21fe5f1f111e4aca6a21fe5f0f6aca110e1bbb1e1b6aca00cf6a4a0e6a081e6aca0e2a6a4a4a0e6a8b6a6a0a0061ef3a0e5b3a880e3a8660083a881e3a861bfd50e80e3a0e5b0e861df7cfe7a3a861bf3a5b1e5c5b61cf5c609f9e5b1e5c5b61af5c609f6e5b0e9691a1a2e19911619f3a1afe1afe111e0618f0085a480a63cf8d2e63a7e5b8805a480a0a3a83a0a13a3a12a617f063bf5eef2a48616f405edf833fe13a18c1afe3e5cd615f5c608f5ecf001e1afe63af2e1607f5ebf15c15c125af25af11881e30]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 := ((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)))) ++ (((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ (stop_d_6_12 ++ stop_d_6_13))) ++ ((stop_d_6_14 ++ stop_d_6_15) ++ (stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18)))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 (LevelN_append stop_l_6_12 stop_l_6_13))) (LevelN_append (LevelN_append stop_l_6_14 stop_l_6_15) (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1779 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[2,0,1,3,16,8,15,7,4,14,11,17,6,5,9,20],[23,13,18,10,19,12,22,21,25,28,26,36,27,24,33,39],[45,31,44,52,29,57,65,42,30,49,35,50,59,41,72,47],[43,66,86,56,73,55,40,63,81,80,68,46,64,60,109,102],[53,77,139,69,48,75,148,134,110,241,100,98,76,37,184,95],[133,162,348,92,115,101,78,128,160,300,120,67,187,74,79,216],[380,435,309,212,231,96,317,337,104,85,87,404,365,266,282,385],[345,409,94,358,466,136,341,268,97,394,34,333,112,215,503,1320],[391,217,446,292,289,1257,32,384,137,1063,158,955,90,321,373,354],[395,360,427,1934,208,388,1872,1835,225,2222,297,1896,1897,140,1954,2339],[376,1394,200,543,465,2134,2136,426,393,2260,434,1013,1266,1272,521,985],[243,590,234,1724,1302,399,83,1292,1841,1304,596,356,103,609,675,1043],[429,288,1473,990,499,1296,491,2102,533,532,359,488,1448,71,1294,513],[265,1324,1313,1306,497,454,1603,145,1300,1295,1285,585,164,1315,1312,1305],[1311,1310,1299,998,1293,1284,1265,352,1303,196,1291,371,1298,449,1290,453],[2175,1283,1245,1243,1064,1252,2152,1665,1263,452,2135,1262,470,1210,2381,1363],[949,1267,2348,944,2346,2345,2259,1051,735,2540,1052,1978,658,254,631,566],[2073,463,2176,928,612,2179,381,372,2139,1945,930,1942,1204,1206,536,518],[2217,514,443,2040,438,2035,710,618,2041,525,328,322,1931,932,915,1938],[654,367,2239,2243,2245,1036,350,1356,2247,1813]]
def stop_d_7_0 := dS 804 [0x132f2d05287132f2d054280862d132042870c132542871b92b8054762d136920470c13692547132b807c47462f132054718132b80847e8d181320540818132f2d0540862d18132047180c132547e8d1320a85408132f2d0a8540862d1320a8470c132a85471cc3f3205472a18a305476e2f132054711d18a3200840818a320fc0840818aa9320471320e20547481320e205408588a32054748588a32054084818a30542808362f1320547362f1320542808d84818a320508d818a3205280818a354d054718a3254d054084818a632050818a63205280818a359054718a325905408988a32054774818a320408718a32042808718a62047718a3209a408718a32046a0818a3206847718a3ab047718a3ea04718a320fb540818a3205490d083818a3204718a37b0547a6d120546c0d132054c908c0d13200847d8c0d132057c0d16320577c0d13204778c0d1320540813201be547c0d13201be5408c0d13205428087c0d18a320408e52f7132047f43f1320547132008423d716320523d771320423d77813205423d08718a320423d08c0d13205423d087114d320471320aad4613282d54687d320546755d1320471320a0e547bc3f1320547132c3d54c97d81320c3d540816320c3d540871320c3d4778132c3d5474918a2fa054084918a20543c0874918a204749c0d132054084913205423d0818a32fa0540818a320543c08,0x1eb2b805475832b8054709132f2d054080962d132047090c1325471320ee0547]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 912 1510 [0xcf3e77e8778e03e1a1e83a1f0e80e1a4e81e0a7e29e2aded3fedddd1e0a1e21e2a1ed3fed9fe22120a2e244e0fed1e1eff448a448a4e21a41a1a41e1eff041e8baba0e81100e1084f3fe2e812a6e80e1ba1e1882a82a880a110d10f4fe0e4a0e56610a16a5a09a3e4a881e0fed0a0a5a05a001ad0a2ad1a01a01e22e920e92ba92e291b9a9902e92d22121e2aba0e0f4fe9a06a56a6a055006a55660103dfe2e82e021e61b61e24e60e2609a9a996b6b60e48a48a1e20a6e21a41a0e439cfd2e263f2041ba0039ef2e00bba02a3e80e00a0a66a6a516a6a0e0a9a6a5a6a6a38fe6a06a0d6a01e27ff5a6a6a039cfd0a0a1a001ababa0d0a9a001000e2a0a0a100110eb50039bf60e0a2e80399f883a880770019fe19fe0003fe0e00e3a02e21e3a09e2a0e103a3a0e0a00e200e2a0be3a1e2a0e800e0a06e209e2a0e100d0e0a00e200e2a0caca810e801e28d1e2a0e800e0a06e209e2a0e100d0e0a00e200e2a0caca810e801e21e2a0e803c0e816a6a001fe0a0a3e80776e044ca4e2ca2e2a2e1ca09a3eca2a10e9111e913e910e21e1996b6b1220e9220e922990e20091b0e9201011e0396f9a02662262add08ff6565560e5660e0a01fed5665654e953e6d660a0a0e01fe0e024e80d000a002a2a002a2a3e80041baf4fe09a0e8392f00e9a00773e0d01390f9a09a009ababa0391fba04d2a1d9a2a9a2a2a9ababa2adba,0x2a5e4a33bdf33bcf351feaa33daa32332322caa2233221e9bfe3232033f2e32d31ba2a2aba12ad32a1e32a32a0a360a0e6390a363660a0a649a9a1e9651fe1e60a1e64233c3c92d1e90e29223231e90e23c01fe01fe1e9201fe2320122a233232a36561e533e51e01fe4e950e647701fe01fe62620e62232201fe01fe22660e23e9662a3e62a1e96da1e2b7a0edaae7ada7ada7a7ada7ada6b7a0e2b7ad9febaba5e7a337a1ee5fe9a0e7ae5fee5fe0e2b7afcfc271f2e20e7a01e29aba7a7a0e209a9a01e271f8a3a43b28ad28a2d21afe8afe03b8afe8afe003b08afe8afe1e03a5f039ff00e8afe1a1ade80229e0a01e22a2a2e0b0a2a2a9a09a01e273f2a2aba2a2a3b6f273f0edbc6fedbdb3b4f3b3f3b2f00fe13311ecec1e00fe1edb31133d05fe05fed05fe05fecb1c6fed072f0e2ad222a2e12a4a4a2e2a0e104410e210e2a3e4a6b6b10e2ababa10bd0e2a11e2a043e13013e800b00b3b1f0e2a0b0bdc9fe0b2a12a2a84880e11e8398f12e83aff2a01041e006fe114c4c2e05b0397f015e803b1f0a10b80bd89a0c9fe10a0add9a0e0d0f3fe10039ef6a00fa0396f09a1e038fe9e81e03acf6e09a010d09a00d5a5a05a3a5a1e75cd1e00e702fe3a3f739df2e7eb0e7395f2e72cfe71e6dfeea75a00e0a0e09a0a1e80a770a4e00e5a00e5052e805a550a5e800412ad2a400d1a1a2a1a394f773b00e70e0fe039,0x333e100112a2a334ad0e4ad0e4adaa4a4a1cfe00fe4a4ad34a4a1c1e33e4a0e32e4a12a0b0b14e50a50b4e549a9a4362f991e5412e7a0e6c1e7a20b21b660e26c1a1a229cf99261a1a0e26c06c6c1e0a1e22e2a24df6c0a3e2a1e24df337b6c0e30e7b1e0bbaba7b7b6c12a0a0a4e30a10e30b35a333c2f30e0b1e7b5a334330a6a221eaa1e31aaaa30e0b333c1f34e0b1e7b7e3ba7bd40e7bd33e7bd1e7b0e10e513e56e4a3a0e513a553bfe550e10e4a24a210fe7a223bff60e28e4a92e7a261a0e22e4a3a0a4a0e0a4a4ad24a0e20e4a22a4a2a3e4a2a3e4a2a222a2a4a4a2a2a4e4a3a0a4a0a0a04a1e21e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 793 [0x43c7781320543c08f62f49132054084913200843c08749132043c084992d120543c08132fa0543c084c132054c9084c13200847094c1320540874c13204713207dd5474c135905474c1eb2054701d3205464c01d3205474c132fa0574c132053c74c1320543c084913590547491eb205474901d32054731d18132547731d132047132018d54731d132018d540831d132054abd083d3f132054731d137b054731d132fa0540831d1320543c0849132018d540849132054abd0849137b0547c62f132054713202d3f54713251d084613251da8547d8132051d54081632051d54087132051d477813251d547c62f491320540849132054fc3f084913251d0847749132051d408132fa051d5408132051d543c0831d13251d5471320c2f0547132dcd0547132dcd054c9082a13b805472a13b8054c9081399b805471399b8054c90843d132b8008408132b80084e2d081325fd046e8d132008471320363f547132f2d054c908132f2d008471320762f547132f2d0762f5408132f2d590540862dba13204762d13204c9762d1320ec3f4762d132042f2f7132070e4662d132070e470c132f72f547a13f0c1325470c13254dc3f7662f0c132547bed0c1324631d0c1325470c1327b5470cba1325470c13254c970c13208461320f72f547662f1320547bed132046bed0c132047e8d4813205748132f2d05762d481320470c48132547,0xf62f132054713200843c748132053c7181320543c081320a8543c081632053c771320]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 967 1699 [0x913e2b1e11e90e611e61551e616d2b2b66d60a9a6641e91e60e1b60e136110a34e13e3a0e13a3a5a10e3a0e65a5a335a5a3bfe9a1e5a3bfe1e5a1e3a0e5a1e3a5a3a5a5a6a757573733a3a73736e701ee5ceadead5eea73ea71e5c6564e502fe6651e95a65a1e63a4e561b02fe02fe99eaea64a4a10fe1b4a4ad60e4a93fe33d337e4ad4a4a29cf1e4a4e1a4a4acccc12e61a2e63c8f7a66d7a66cc111e96111b1bd1a61a1a10fe1a1b31a1a93fe9a1e1a93fe3e1a1e27ef1e1a10e1a2e11e9615e7a1e11e9661aa7aa73e3b10fe71e1cbf7aaea71e3baa7aa7b1fe0e751fe70e3b72e1cbf7aa7aa2e72e3b1eea710fe10fe77a301fe01fe996621e9616d2e61a6221e96221a7a1a7a7ad0e7a10fe7a332e7a4e1a7a7a1a1a5e7a1a1a7a0e15e7a1e11e91e11e91e69a19a1223e7a66d621ecc61b1e99a0e61e16610e7aa7aa3732e79e3b117f7de117f1a71a70e3b770a5c720e7270e1a72e117f7caca0a0ca3a3a42eca3e39aca9acaca2a1e32e1ca09acacadcaca6b2eca10e9119917e7a1e1996b6b1ea1aea337371a51fe0eb1fe1a1a41a42e1a41a404ee3a45c2e3a48a1e3a1eea471a71a0e73e1a771a1a71a4e72e1a71a75c771a70a771e31e4aba0e13c6f4a1e1ba0e1ba1e312a2e10eca10b0b110b2e13c5fca1e12e31e4a13e32e13c4f4a13a3a91e30e145a1135e4a111b66332e13c3f4a129cf29cf93e3161a1,0xa360e3ca2a32e1ca09a8eca0400ba3e4f1007a7a3e815e7a0e0d800e6b003e1a3e8d1e60221e04da3e3f04fe040110ba01baba0e03e1a0024e8d1e0660222e0991199110a913a3a1e912a9a9a1e1996b6b1caca0662e3ca26caca2aca2aca0b0e1ca09acacadcaca6b2eca4aa4aaea3ea303feea4403fe33233e72eaea222c42c4489fe44d42ceaea42c42c402ee131f242cea41e91e232290e291b99220e924122043dff9a0399323d966a614e2b63cd9a660e03e91e689fe1e61b67a7a3c007a7a3e87ad1e06b4e7a1e04da9a2a04fe40e34434eab3ddf43dcf2e420e31eabeaea450e031d1b62662266260e362d7a7a2e87a006b0e7a0e01eda2e4a44a04aba4a4a9a9a4a04a4a2a9e4a10e53fe33cccc04400e11eccd32a32a75fe2a5ecc1e281f0e123daf75fe20e3ba33d6f7a3d3f6331bfe7a1e37a1c30efc7a7a1e7bba3e307a7a03babad61b6da2aba22bbbabb3d4f0a3d2f0abb0e0abbbb3c8f2bb0e2bb2a2abb2abb0a2a2a02a1e28bfbb66d61b62348a7527dfd1a1a41e2f353d58a75329e8a0e3b33fb3fbfb3bef0e8a33fb3fb01ee3b3e227f5e8afb33fb1e3bbcda3da3bdfda1e3b0e2b6f0eda8aeaea1eda2233da422da2b6feaeada1e11e913e7a992a119a9903e91a12d3d4f4b53fe3b3b8a448a0e53fe0e33bcf53fe42321e3b24245e1f9f9299a1e9113e7a992a92a91b9a9901e9211dd0b0b2a1e12e,0xba2e7a61b990eba4e62a61a609a9a996b6b60e4dada0eaa1edabcda3dada23da3fbfda1adada0e43f8fd4e1fbfda331e2a3fafaaba0e3833059f059f8363d2a33baba2a3ba32322a3849aba1e8ba8335e8059f880066a6a59a6a11d6a9a6a5a6a6a3dfe6a00e6a01e2b9f86a5a6a6a03f8fdbcbc1a01abcbc0dbcda601da004fe44da3dcf9a00100d0e0bcd3d04fe3f1f940e33eab04fe2e423443f2f1e30e43effab43a3aea443eef07fed0e10e81056600b0e03edf803a3a80e0d3e092911e91199d6e7a991b9a990e03e9331e810e0330b0b2e0338813306b1e0104113d3d03d407bd7b1047b01e30e100d00d0301017b7b0caca812e8d831e7b0e80331e811e03e30e06b8033111e852fe52fe331e052fe52fe803300dd331e0059f059f80d3e7f07fe330e0b2e812e0330b0b3e042a2e8100110e02a02a330032e810d1e01e3013e802361b922990e6262201fe201fe2b2b01fe2e816a6a6601a3e80e0d75e00eca0a0ca3a3a6caca1e04fec]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 811 [0x19d47132019d4c97c5e13204648132019d47132019d4287172f13205471320973f466d3f1320547d5e132054749d5e13205408ba4913254c908492a130547492a13054c9084913990547491399054c90813259d054713259d054c9084913259d05408b9d1320547b9d132054c908491a9320474958320547094948130540849462f1320540849136905428084913207c47491320ee0540818491320847d849481320508d84913205280849132029d54084913fcd05474948163205084916320528084913205a5408493a13054749983205477ba49132040874913204c9087494813204080974913204087491320428087491369204087184913204087491320a840874916204774913209a408749132046a08491320684774913206840874913ab04774913ab2040874913ea047749132ea04087818491325408491320fb54084913205490d08384913204749134b054749a6d120547132fa054c908132fa008471320d7d46132fa0d7d47132073e547132fa073e540848132fa057132fa05287132fa054280818132fa05408132fa0a8540809132fa05408132fa72d05408d8132fa0571632fa0577132fa04778132fa0540849132fa008408491320d7d4749132fa0d7d40849132073e5408749132fa04084992d12fa05408a8d13200847a8d7132047132048e547a8d132fa057a8d132fa05408491354d0547491b920547,0x572f13205a5d7132008a5d6572f1320547ba13205a5d71320084a5d74813205a5d7ba132]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 1021 1403 [0x2fe02fe771e23bf5661e00e5a65a65a05a1e85a5a1e05a5a4e01e0a35fe05a0e0a0e5a05a2e89a5a3e05a05a5a1e82e0d4afe0a05a05a5a05a00a5a1a85fe3229a0410d0400dbaba0d4afe3b074e8403f03f8f0eb1a0089fe701a1a3e802cfe8e0222a2a2e82a402f0e0222a02a2a332a2a32a400f33f7f30e0a1e31e7bd3fed3fe32a2a31b6dfbfeaaaa4b04fe448a8ad3a3a440ef8a0e04fe0e3408f04fe1a23b244403fd1a21a27e1b0f3a3a411561d0e3a5515409f6e50e143a3a440a41414141400ee3a541144b40efcaca0a4bca566caca40afca5407f5e16eca92910a993a3a0e9113e7a992a1e7a91b199016e94bd1b6211dd331133132e10eca1152fe1333e152fe52fe810eaadaadaaaa2a2a88406faa2a2a883f4f0ad12ad0a6362a1e32a32a0a6201fe01fe22a01fe0a512a39a0eaad2a0e184119a9a5e818812e84119a9a405f2e81e10e852fe52fe88338e852fe880056611d5a0a9a14b0d4b09a4e1392f5e4a403fd5a19fe1036fe15a04b4b0401ad4b1a01a2ad3e3faa0e404fe3ddfdad0e452eab143f6f2e4599411eab9940413f6f041a2a04fe6604fe04fe609a0e06a392f036fe0a5d40e30eabdada2e423443fef1e31eabeaea46a00d006a056601038fe2e82e01eba1e9ba0e9d6e7a991b9a990e03e98484883eafd812e8043e8f330032e80baba330baba3e80330b2e80baba0e0330b0e06b0e80,0xd4a13a3a9113e0a3e20e12e23e0b6a0a1e2abf1e9119913e910e22e1d910e6b111e3a1e23ace21a1a41a43a3a448a44e2403ee3aea4041e81baba2e02baba011e86b6b0dada422f388f2baba204402baba02a9a9a2a2a9a9a2a1e2a7f12a33421faa39a9a7b7b3412fbaba31b991e3227b7b991e39a0e32a429fbaba3ba222a2a420f0a9a9a241f241ffbfebaba71fe1e0a1e22ad2a2a1e241f3bafebaba4ffe04fe04fe12210ea1fe3a3aa1feda1fe2662bbbb2a9a2abafe2a41ffa1febb2abb2abbbb3e240f01b6dd204bb2ababb333e81221e03e31e86b6b03d04fe2eaa01eaa5e8410f03fcf08a1a003e1faa01a1a7e8033426f0e3424f423f41efaa311e7bcaecec1eaa4e305fe7b7bcaca3d1ba425f4002a2ad1ba20e42a2eab126fe26fe2e429942a1eab99402a2a233285feaa220e32408f33fbf38aeaea0e322371feaea3320e3293fe329ad9a9a0e2a0e9a1e2a2020221e2a3e8baba202a1e80d0fe2a9a9ad2a2a0e9acdfe2a9a9a2a2a42020e022002a2a0e82a10e0220e2a0040e06fe2e814c4c2e05b03e0f013e8001d0dd9a0d660d0fe09ad813faf9a09a009a19a0cdfe9a6a6a0406f6a6c06c0d651a85fe0e566556418fdd9a00a4e800405f106a6a00fa03dff09a1e03dfe3e81e0417f6e09a010d09a00d5a5a05a5a3a04afe4afed5cd1e0702fe02fe723bf23bf404f3fff3f9f3f3f57755a9fe707eb50,0x2210e23e4a110a55107fe10e23e4a07fe07fe17da7d1e20ade201ee3b7e130f5e21e3b12e91e192e214e910e21e1996b6b11e21e4a110a55107fe10e23e4a07fe07fe10e7da78a7da7d5e20a8e27e3b6e130f2e210e24e4a3e0a10e2107fe2e1d4a1071f071f07fe0e12e9119913e910e21e11e91224e9220e9d92992a92a9a99491b1e91e27e0a3e5c1e21e0aeadead1e21e0a1e5c1e0a23e0a03fe6e0a222a2a1222a2e4a1e0a99129912a2e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 790 [0x32018d540878132054abd085e3f13205471323e3f05470ed1320460ed1327b04748137b054713697b0547181327b547d81327b0540816327b0540871327b0470ed781320477848137b054087818137b547781627b05408381327b04755d7888120540855d1320fb540855d13205490d083855d13204755d137b0547781320a0e540878132054a9e081321c3f0547d9e132075d54081320a6e547132075da6e5408b4d320546b4d32075d547db13202e3f47db13204bae7db13dae2047db13289e04776e4813205748132075d57db48132047131e3f20547583201a54709132075d540809db13204713201d3f54712c201a5471320c72f5471320c72f542808132075d5287132075d542808db132042871b9201a5471b9201a542808db1369204713201a7c47ca2f13205471321aa1d54771e4813054771e136905471328f2f0547013f13205474813ded05470e3f1320547db1620464816201a570916201a540816201a528716201a542808ed3f16205473a16201a54081625901a5408986201a547dd3f13205472a92d13054713e33f2054711d92d13200840892d1320fc0840813bd3f204692d583205471320e20542808138b20086172f138b2057138b20c5d57bc38b2056ba138b2057138b205c97138b2054c908138b20084748138b2057138b2052871320c5d547138b20c5d5408138b20542808bc320546bc38b20547,0x31d1320fb540831d13205490d083831d13204731d134b0547781]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 1076 1765 [0xa4adada3e4a44a02e4ad10b0bd0b0b14a4ad40e4a5b5b4a5b4ad1e4a5b4e4a1e20e4a2e20e104414e23e4a6b6b10e2b7a445f43ff7a0eba7a7a1bfe0e7a430f3e7a337a354f997a007a7a5e29a9a1e7a02e2ba7a7a0e20ecc29a09a01e287f444fda8a3ad1a28ad22d443f432f8a3a8a2d8e201ee8a01ee3b3e229f5e21e8a1e3bdbdb1e1db0e1442f0e1431f0e11cfe00fe1142df00fe2edb105fe1e4acaca11e2aba0a9e2d77d0e244af3e201ee3bcea2fe449f1ea2fe1e3b0e22e1caca110a551210e24e1dca17cfe7cfeca111e7a22d0e7a2445f7a7e27a7a223ecc7a21e274f448f274f318f00fedbd318f1e00fe1edbcb0e0bfe4adb4ad4acb4a436f4a02ee06fe0e0bfe4a00fe4ad4adb4ad4acb7cfe7cfe2e4a0e22e1caca110a551210e20e12a2a3e11eca15e7ad7a5e27a7a1ecc2b7a1e260f438f260f2143ff2243ef97d7d0e21a0a4e21a1a8a448a1e2441f2440f1e243e3b1a41a44ea2fe43cf437f2ea2fe0e22a2a3e10eca110e0a10e212a4e1dca17cfe7cfeca111e0a3e210e0a220e2a12a2a4e0b2ababa1e251f436f251f3e23e9220e9d1e9ba93e2991b9a990921e90e2112dd2292435f92a12a2a07fe434f07fe0e0bfe4a4adbd4ad00fedbdddb4acb434f1e00fe1edbcb01ee06fe4acb1e7cfe1e0bfe4a00fe4ad4adb4ad4acb1e4a0e4bcacadbd4b4bdcacbd3e4bcadbcadcacbcad7e12eca6bcaca,0x5110afe0afe1145bf1e4a0e51b1b10b2e1469f4a13a3a91149fe69fe0e141b13cfe3cfe2e4a44a04a04a24aba4a2a00ee4ad0e4ad0e4ad2b3f4a4a1cfe00fe4a1c1c4a1c461f4a34a4a45ff4acb4a4a45af5e4a32e4a1d07fe0b0b12e56c459f550a50b4e5467f450e9a5435ef991e549aba7a9a6e7a2a17e2b7a9a2a9a2a1e295fba7ad1e7a2202e29a9a1e22f3f2f3f0b2a0b0b04403e0dfe0e10e0b0dfe0dfe5e0b1e29af12a0b17a7a1e9b112a2a9b9b1e0bbaba293f293fd293f7a1d07fe551e9c0e15159c9c2e0b464f463f0e0b458f456f0b1e2a1f1b41b420fe58fe0a6aba0bd40e0b0dfe0dfe00339a9a33222f5f2f5f0ebad0b0b0e10e513e58e4a3a0e513a55d554e193a0e90a2e92e21e12299222e92e28e4a3a44a4a0a04a4a04a2a4a9a4a2a5e4a22111e9220e10e90e21e1991e20e92331e4a1e7a9a9ad2e4ababa7a224a4a9a0eba9a7a7a4a2e7a4e4a2e7a4a4a7a7acaca0a7aca3a3a6e7aca2a9a0e1ca2a9a4eca3311caca11066126610b2e1dca10e6b11222a2a1222a4e4a2e22a0e1d4a0e1222a2e1caca1104410e210e2a1e1caca6b6b10efa4a45bf4a459f458f456f4a1efa9a9a4a0efa4455f4454f4be14ef4453f14ef14ef0e4a4d42efa4d4d3eab4a4a4d1f4f0e17c7c17c1109fe09fe5e4a1e10b0e1d4a0e1d0b0bd43fe0e0b9b9b0b9b119b9bd6cdada1e3ffe452f3ffebad16cdada4ada4,0xeca6b191a9337371a486f0eb1fe1a1a41a42e1a41a407ee3a45c2e3a48a1e3a1e941a71a773c9f77b1feb1fe0e34e72e1a771a71a1a0e70a1e71a733ba6e3485f484f482faa1e7b23441e3ba0e3000e37a7ababa3e7a30e7ad4e2b7a07a0e2f2f7ad4e2b7a2232033f2e321ba401d1330231ba409ad481f027a7a7b7b0e0d7b1a2b1a2b1a9a2e1ad0e2b1a1a001ad0e1a002b2b1a3a1a3a2b1a7a47cf2b2b0a7a0a1a1a3a7a0e07a7a71a1a4740e71a1a41a3e744993a3a0e7440a1e43a441c480f6047efaa2a007a1e1a47ff1a1a991a2e60e20e61a1a409afadd47df21a71a773b0e7eb77d4e71ad2e1a771a71a1a7d770a1e71a0e7478f01fed04d400d394f77d3e87476f0474f1e73e8778e03e1a1e8475f0e01a0d1a1e09a0e0d0a10ba02ad9a001baba0e0d0a332e4a44a01e34a0e3baba9e4a118c46ff8c0e0b7b2a0b0b1eaa3e311aa1e37b5e0b1e7b0b0b2a0e146ef7b0e4b4a7e5b4a468f465f4b4bdd4b1e5b01ee06fe3e0bfe4a4b1e5b4ad4ad1e4a2e4bca4e5bcaca466fcadd5e10eca6bcaca3a5e7a4e12e3a4e1b12e3a2e7a1b1b59a5a5a1b1b2cfe0e5a45ef1e3a0e1b3a3a0e1b3a1b1b6a15d3e55a5a45df549a53a3a96e50a0a1b51b55d0e5eb1e55a45cf51b1b551b1b551b4e51b1b51b508fe08fedada1e4a66ba0e146bf4a1e1baba3e1ba7c7c12a1109fe09fe0e12eca10b0b11660b0e146afca1e1,0x4479f40047af77d1e8748bf0489f089fe0e73e80a9fe78e01e22e8248af0e020477f21e0409a0e0d4b10ba2ad3e4f9a001bcbc0e0dbc331e1caca110a013a3a40e319a9a1e32e1dca10e6b117a7a1be7a3e12]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 783 [0x713205dd461320fb5dd47091320fb54081320fb5428086e3f1320fb5408132013d5471320fb13d5408d81320fb5716320fb5771320fb477813205dd4778132013d54087818132fb5408781620fb57781620fb540856d71320471378d054613e4d0546132e4d054756d7888120540856d1320fb5756d1320fb54087813229d547781378d05477813e4d0547e72f1320463bd132054716320590d771320490d7e72f78132047783bd1320540878181325490d08781620590d77816205490d08b0d13205428087b0d132047b0d1325a547132cfd0547b0d198d2054722d320546b0d22d320547b0d78881205408b0d1320fb57b0d1320590d7b0d13205490d08781325a5477822d3205473848132047093813204738132042873813692047381813246388812046d838132047381620463816320473813209c473813204f0d7381326846381303d204738132cc047381a92046381a9320473889320463878481320408387813204280838781813247387888120473878162047381320fb4756d38132047381320490d738b0d132047387813209c408387813204f0d087813268463878132684738781a920473878893204748134b0547edd13205471320d72f46d8134b2054081634b2054087134b20477848134b054087818134b54778edd132054087813205497d08781320d72f4778164b20540838134b204731d78881205408,0x77813209a408778132046a08778132684]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 1165 2219 [0x1a478f1e5efe1a1a5c1a4b3f4a8f5efed1ad33fe33fedddfa1a0fa3e8fa004c3f4c2f004bcf0fafa048ef047df1e0fa3e80e0e2fefa4e075e1a7d1ad0e1add1a3b5e1a3e20cf0cff1a0cff1a4b2f1a4adf4a7f20cf77d2e80e72e01a770d700d700fa2e82e0773e1ad1a1a7d1a3b1e1aeb1e1ad0e1a3e205f0e8f1a0e8f1a4b1f1a4acf4a6f205f77d070e81a0d2e70e0d803a3a82e77e01a0e01a01a04b0f4abf4a5f4b1a001a01a0e04aff4aafbc7d7dd7d2e75c1a01ad0ebeb0ebeb0701a07e18df870e801a01a0ebeb0ebeb77a9fe047cf70ebeb1e8077d072e8d0d03a5e73e80d0d3e704a9f004a4f8018df18df81e077d072e8d0d3e70e03a3e80d0d0d2e70e04a3f809afe9afe81e077d072e8d0d3e73e80d0d1e7d0e8025af0022baba0e22a49ff49df49af0a330f0e2a44222ad00d330f1e22a4e104410e210e2a2e1dca10e6b111e3a2e20e3a996e2a991a1a41a43a3a0e0a429940e2a401ee3a94d1ba042ad2a012ad1ba04499f008c8c0d8cd8cd0e516a6a1e50a0a1a1ad00a0a03bfe0a306f306f3a1e50a0a3a553bfe550e0a1c496f6492f0a3002497f0e1a495f61b92e2491f1e6261e2494f1a6d81a1a490f0a1a01a011a0d1a0493f1ababa01aba48ff0a5c2e91a1a0e4940e91a1a41a443a0e40a0e940e2441e94dddd049afa48ef2d7d1e7d7d2e7eb0e71a1ad4e1a71e27af82e7100f771a0e748cf3cd,0xf74fff74f9f74ecf774e2f77f1feb8feb9fe4d3f0e115fea74bfe77bbfe771eacddddacd1eacbe5efefabe3b4fcf8b4f6f8bacbefeac4e8f8b4e1f8b4d2f2e5efe3bd3bddd6efe3b4e8005c2e01a0fa77070d0fa2e82e01efaddddddfad1efa0e3bfafa0dfa0d0d0de119f0d119f119f804fef4fdf04f5f4f4f0fac1fefa4e7f04e0f08a0073fe004d1f0e119f80dddfa3b3b003b00efa03b03b01a0fafa00c3fefa0070d7e800d883a880e0fa6e03a3a3e0efe774e6f7d7d0efe4fcf0dd03bd1a01a8ad05e3ac7fe3ac7fe3a0efe3a4d7f3a4d0f3e3a3e1dfed74e5f0e7d1dfe3b4f6f1a01add0d0dd03e3ac7fe3ad0e3a1dfe3a3a4dff4d6f0e3a5a55a5d7d774bfe5a5ad7d5a05ad02e5a05a004ee3a0cefe1e3a04def3a0cefe3e3a80d7d1e7d7d77d0e7eb1e7dd87781a71e3a86e7fb0e7d7d77d0e7eb77d7d3e7dd701a0072e3a77dd5e7aa74cff3a0e70e8aaaaa7aa78ad1e8ad9e8a004ee3a08a2e3a08a3e3a80d8a3b03b00e8a07aaaa0d0d1e8a070d7e80d0d0cefe8a0fbaaaa04cef809afe9afe8001e16fed7d716fed1e16fed14fe814fed80e16fe814fe814fe8be3a1e8d1e3a816fe1e3a8d3a8d1e3a8dc4c8f1a7d8492f47ef1a01a0e3feaa0a71a4ccf1a04c7f1a01a04b5faa0a7d4cbf4c6fea1e73b3beaea74c4f74bdf7491f2e7551eea1e73b2e7f1fef1fe4e7d1a5efe1a01e1a4c1f1a4bbf0e1a48cf,0xa1a991a2eba42e1a41a405ee3a45c2e3a48a1e3a1e9433ba0e3ba540f53ffaa7b7b0eba30444e309a9a7b7b6b6b31e1ad6e1aba0662e82e03e1ad1a1a0a2bfe1e1aeb1a1a0e6a1a1e2aff2bfe1a5a1a1a3a1a01a1abcbc91a1a4940e91a1a41a40e1a41a44993a3a477440a1e43a441a53ef1a64befaa0e1a01a061b1a1a3c253df4bdf2e1ad1ad1a1a4e8002e1a1e8040d1aba4bcfbcbad53af07fe102b0e813e2b0e0539f803a3a800773e01e810e06b1e7a1e00e37a32e7a2e35e2b7a7a337a37a7a37a36b7a668816606b1e090905e5b7a017ad6e7a0e100d00d017a7a07a010caca815e98d87a0e807a7a1e817e7a0e06b801a4bbfdacc534f33fe2ba00e61e86b1662e02e1a0e0d1a662e04001ad533f07fe7a7acc007a7a2e810e0c3fe1e06b3e7a001e7ad007a7a2e810d004b9f0e0d4e7a3e8097fe745fe7dc98fe0edc99fe9efe8bfe9ffea0fe1e28fe770edc7d7d1a20fe45fe01a1a0d28fed2e28fe69fe72fe4edf4e3faaaa4d5f28fe4e6f0d0d0e7a4fe1e7a5fe94fe2dcf2dcf1e7fb0e720fe4e7d073b3b1a702dcf881e7077dd2e9c1a45fe49fed7a3fe7a6fe9ca7fe9c9c3bd1a01add07ffea8feaafe7dfeabfe3ebffed04e5f058feacfeaaaa4d4fbffe77d0e72dfe7749fe4e7aefeb0fe701a73e21ef3a5e73a77d0e7fb0e7dd7dd77afe2cb2fe2cb4feb7fe785fe2c7be115fd7d7ebeb7d2c2c72e115,0x1a33fe5a01a5a5a33fe5a3a1a001a5a5a05a5a3a2b2b5a05a2e83a3e2b005a05a00e5a05a3e82e03a003a3a4115915c0e3a5515551f6e50e143a3a448a414141414de3a954114caca0a4b2e1aca56caca5550f5e14eca0a553bf7a0ad0a512a37b2a7b17eaa110eaa7b54ff54ef54dfaa17b7b016e7baad2a1e1041d5e810010011041dfdfe03e1001006b100665e81e05e1a0ad0e1ad4b1a9a5e1a2e4a1a1a3a1a036fe1a5a0e1a4b4b0e91a1a0e48a44940e91a1a41a443a0e40a41e1a41a441e9461a54bf54af1a04c5faa1a01a2a1a1a1b62d549f3c24c4f12e1add1a5e8004c3f01e1a011e80041a001a4c2fba1a6a02b2b006a2b2b0548f2b00547f2b00fa2e82e00eba06e20be2a0eba00d0e0a00e200e2a01eba0e801e21e2a0e800eba05efcfe7a337a36e7a0eba00d00d037a7a07a3301eba2e87a838387a0e800e37a32e7a2e37a39e2b7a7a337a7a337a7a387a7a387abc4c1fbc1545f543f53cf1e1a00536f1a013e040ba535f544f542f222e12e80baba0e0baba3e803e2d0e022e8dbaba004c0f0e00a00200e23e801e7ad007a7a2e8dbaba004bff0e0d4e7a3e805eb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 808 [0x7a13204777a132ea47713203fd477137ae2ea47748132ea04087132ea04280878812ea047d87132ea04087162ea04771632ea040841d132ea047132ea046a738132ea047132ea0684713ab2ea04742d748132040842d713204280842d7881204742d716204742d1320684742d132ea04771320efd477132041ad77132e1d4671320e1d477b2d3204678132f95477848132f9540878583205477848583205408f9d1320547f9d48132054085ad1320547485ad1320540809784813054087812c20547143f13205475ae1320547785b132547785b1325428087848130542808781c120542808781b920547781b92054280813202cd54713202cd542808082f1320547082f132054280878136905428087813207c474ae1320547132fee0547781848132540809781813547781813542877818132542808781813221d540878181325481d0878181d5d254778181d5d3254087818133e2547784888120540809788812054087888120542808788816920540878188812547d878481320508d878132052808d8781813254087813254d05408784816205778481620540809781620540878162052877816205428087816692054087818162547781625a547783a16205408781625905408789862054778481632050878163205280878181632540878132590540878983205477784813204087781320428087781813247778162047,0x71320eed4776ad132047a73f713204771320441e77132653f04777a132467]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 1362 1872 [0xc2e6229a9a32fe7c1add33fe99fed1a583fa5fe571fd1a582f577f9b7ffe48fe33fedaefed1add280f280f4cfe2e3c1a1a280f280f337afe2ccf4cbf2ccf2ccf1a1a3c046f9a9a08fed9efe0bdf49ff485f1a1a7c580f1abca8febc9a9bdb2fe14cfe116fcfefcfe511faa233049ef30e7c56ff1e7c567f564f560f1e70fe55ef70fe7cd9b67fe9a9ad70fed70fe70fe8bfedcfe4c8fdcfedcfe11496f480fba7c70fe70fe1add1a67fe7cfadd8ba9ffe20d56ef94fe29bdd0e9b67fe7c56df9b56bf9b9bdd9b566f1e207f55df207f1a1aaafef0fe4c7ff0fef0fe0b0bbaba207f207fdfad56cfdba7dfe246fe7c04b0fe0d2ddddd3c3c563f55ff1ee7fe55cfe7feddfafa3562fd3e7fee7fe549f53dfb4fe279f4c6f279f279f495f47ff229a9add562fdcc0fa2e81e0509f5e0dd9a9bdfa508f29a9bdfadd507f35b5bddd5b06fe05b6e804c4c0506f1e05b0e05b0e807c554fdcfe11a1ada0fe4b49df484f1a1a55af1ac5fef0fe0b1abaabfe43fed3c552f279f2558f557f99a2db7fe9a62d0502faa2020e05b5bd5b06fe0e05b4e814c4c00501f0e025fe001049bf0483f3e80dc554f1a6d849af482f1a01a0e3fe49fe49fe61a555f1a0c5fe1a6a6a04b5f20fe20fe2bd3c552f92beb669a9a991e2b6eb0e69a661b1e6ebeb66dddfa9a0fa3e8fa00fdfe106a6a0fafa0499f0481f1e0fa3e82e0e2fefa2e00efa00,0xc588f581f57ef579f55bf556fadfe3113d1ccaececcaadfe52ffadfe4cdf1eadfe11cb33cb33dcacad1c57df1cd852efaa4a1f3159df59bf104587f2e82ababa2e0102a00eba2e86b6b057cfd82aba2e1a578f0e1a2ababa2a03a41a1a0a01a29a9a22ababa009a9a01e24cf57bfd0a2abad24cf07a97fe0a594f2a59af3e29a022e8baba52bf1e0202a002a2a0e801e21e81baba2e0200e21e86b6b07a7ad0e7a0e1a7a7a1a1a7a1a7a7a3a0e7a0a7e7a2e1a6b6b7a586f573f67a2669a9a996baba52af3e7a29969a0eba9a598f597f576f13fe13febaba529fba1c67fe0d595faa45feaad1a591f09bbaba527f0dfe0dfe58ef0dfe0b022e8baba526f1e00b0330020e80d0dfe590f9a9bbaba525f242a2a1a0a01a3a3a45e1a595f593f1a2a38e1a2e268f1a00add7a7a1e812a2a7e7a1e86b6b01a2ddbaa3fe0a1e2585f0e4943e9126fe26fe443a0e40a0e942244487f20e41e941e2584f6e81baba003a0e00a00202e22e86b6b00e1a7a1a7a7a3a0e7a0a9e7a1a570f4e1a7a7a1a7a1a6b7a56ff13fed91c13fe98fe1583f56ef2b7a1e2a4fe57571e213fe0e2341f1e21a1a0e2dd582f580f56df56cf55af555f299f2e6f2e6f40fed40fe331a1aa6fe299f4ccf299f299f1e323cd56bf40fea7fe30b213fe13fe56af33d91c51df113fe13fe23cd569f51cf323d392263c997e61b0e3c51bf223c233cd3c3c90e23,0x6ad6a5a1faddddfafaddd005a5ad0e18fe3ed7fedd7fe5a5cff5ccf5a5c8f5c4f88fe27fe88fe05b6f05a5cff18fe18fe5ad7fed7fe5a5adfa5a9a09a0e055a5a5d3a5a55a15d3e5dd0e055a4e518fe3a3a50e2b0e0c3afe1e0c10cdd3e0c0a3a3a0c3bfe3bfe1e0cd4e0cd5d55bbfe0e5eb3e5dd501a0052e3a55d3e5aa5d3a1e55a555a55a2e5eb0e5dae55ad8e5a555aea5d51e0c0a0ad559a0c0a0a0c0cd4e0c0a5bcfd8dc5affaa5a7f4ad35fe05bbfd9c5aefaa5a6f4efe11fe11fe035fe8b5baf8b8b5b7f8b35fe8b4a6a6a8bac1a8b8b5adf5aaf8b8b5a8b5a5f11fe8b29fe29fe4a8b8bd35fe0e8bdd35fe4e82e05b9f005b6f0e05b4f1005b2f6a00fafa005acf5a9f0027fe024fe0e038fe0e05a4f8023fe23fe81e03e7dd1e0975b3f75b1f0e7eb0e792fe2e72cfe75a3f976dfe6dfeea77d1e53a0add0e00a0a5b0f0a0a5abf50ad50e0aaa0a5a2f3a0e0a0e15610a110a6a110d109a1e124fe10ae3ad0a0a0e66a6a516a6a0e0a9a6a9a6a6a38fe6a06a0d6a08e3ad3ad0a0a6565d0ad1e50ad8efe08efed0508efe00a08efe007ee3a092fe1e3a0d50e0a1e8065656567e50add56eb556656e3a1e5eb51e3a55d2e50a0a6565d0ad1e50ad8ffe08ffed0508ffe00a08ffe005ee3a0d1e3a0d50e0a1e807a599f0e62589f57af67a69a2e97a16531f1e69a4e7a6221c57ff2599f59ef9530f33111c1c592f1,0x6565e56ddeb660e03e96d0e6eb60e3a1e6761b9965a5a5def0e4a5aeb55a5ad65a5a31fe2e5ad4a5a3a3a1e4a5a5cbf0e5a4a4a5a5a50e6a1e5bc56a6e524fe050e9a50358f881e506a6ad5a65a5aeb5a55a44fe9a1e5a03fe1e5a5ddf6a2e0c5a5a5caf0e5a4a7e5be4a3e53afe554a4a54a55e5f55e3f55e1f5a5dff5a5dcf5d3f5a416f5a59e87fed6d1e56d5a5a60e87fe65a5d1f65cef5a65c3f5a687fe5b8f610fe10fe5a2e87fe6d0e6bbfe66562e55e0f5dbf56651e916a6a0e60a3a3a609a9a993a3a665cdf6bbfe665c5f0e6771b992e63a705a55a0e55a5daf2e5a555a5a5eb0e55a5c3f2e51e5a0e5656510fe1e55a5d9f1e5a1e965a660e761b9965a55a0e510fe555a5d8f2e5a555a5a555a4e51e5a0e5ddc5d7f55a5a5d3a55a5a55a0e5d9c5ad5d6f5a55a6a5a15add5a5aac1a5a8b8b1e0c18fe4e5a5d0f5a5c9f2e5a5b7f0e0c1e5ad6efe5a518fe18fe518fe0a5d15a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 786 [0x7d6d1320477d6d132046a087ba132046a08783d132047783d132046a087136dd20477136dd2046a08748132046a08713692046a08718132046a0871320a846a0878812046a7d8713206a7716206a67162046a77163206a771632046a0813209a46a77bd71320428087bd788120477bd132046a77132014e47713d8e2047713216e0477acd32046387481320408387132042808387181324738788120473871620473813209a4738132046a7713209c47713204f0d771303d20477132cc04778932046add1320684739d1320684713206847ed71320e9d6847481320684709132068471320684287136920684732d13206847e7d132068471320683fd471330d20684713268a846881206846d813206847162068461632068477add13204739d71320477132047ed771320e9d47748132068408713206842808732d13204771330d2047713268a8477881206847d87132068408716206847716320684081320689a4741d1320684713206846a77bd1320684774813ab20408713ab2042808727d132047727d13ab204080d3f7132047713204c2d7713ab204c2d087133a3f20477e7d132047713208cd477881ab2047d8713ab20408716ab20477163ab204083813ab204713ab20684700d748132040800d713204280800d7881204700d716204700d132046a700d1320684700d13ab2047713204dd4771320462e7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 1520 2555 [0x5f9f0a0e1617f110e56610a16a005a5a0d4a13a3a8115a5a60cf608f0a0a5a05a00a1616f6ad3a6a6a551e0a6a1e50e0a03fe80a9a9a1e0c88550e0a66a6a516a6a0e0a9a6a5a6a6a24fe6a06a6a615f6a60ff1e2b8f5a6a6a05a6a60bf607f5f8f5c2f0a0a10e5a27fe614f5c2f4a1e50a0a6e4a80e53afe550e0a65a613f6516a6a660a0a689a9a998864bfe1e60e0a1e6563e50e0a61af612f5665563a56553a4e5606f1e50a0a4a6a6a5a1a5ad5a35fe0e0c4a5a27fe4e5a60af5a5f7f4e5a16a27fe0127fe27feddd1d6ad6ad1faddfa005a5a27fe18fed18fe3e20ffd20ff5a5a609f605f5f6f088fe088fe18fe0a0a1d5a009a09a00a0d0d3a77d7d774bfe4e7dd87781a71e3a84e7fb8e7d7d7eb2e7ebeb0e7d1e70c0cd9e0cea7600fd80d15f2f0a1044fe086fe05fffd05f9f31fe6a6a05f5f6a0a11fe11fe086fe8b5fef8b5fbf5f7f1e11fe8b86fe8b4a6a6a8b1a8b5eff8b5a11fe11fe4a4a8bd86fe0e8bdd8b4e81e05fdf005faf5f6f2e003fe0e805f4f1005f1f6a00fa05eef018fe00a0e03dfe3e80e01e60a0a5fef0e36fe0d0d01e3ad3a13a3a5edf5a3a34af3a562e56dd65651e95f3f65f0f1e63a3e567a99eaea60ad0ad550a0add0e00a0e3a2e55b5f550a0a0e5115611d10a31fe0e1d119a1e10a117e3a12e3a10e3ad10e3a0e66a6a0e544fe6a6a1d6a9a6a9a6a6a3dfe6a06a0d6a0ae3adbc3a,0xdfafa0e5cd0e1efe1efadddd02ee3efed1e3efe0faddfad0e5c9cfe0e5c25fe5c0efa5c5ce2fefa5cfafa5c5c417f5c3acf5c5c5775577573f3fd75cd4e3efedd2e3efe0e13e2b1e11e90e1661990e651e6a4e5bc566e524fe050eeb50315f880e5ebeb5506a6a66d2b2b66d60a9a5a5a6603fe5a5a6a6a1e90e5a1e65a1b64a7e53e4a55d4a4a3a3e4a1e5eb2e54a54a563bf63afdc634f5661d972fe5a65a66565638f5ad633f5a65a6acfed0e5637f632f5a5ac2fe516a6a4e50ebeb00ec2fe55623f2e57a7a5c2fe0e50eb550d1e50a16a6a550a3a3a51e0a636f631f2b55a5a0a8eb0a84fe0a0ad0a84fe3a0a80a4f0f8e5eb550e0a63a3a0e5d3e5635f630f651e962af6622f663a7e561b99eaea65a6a5a15aacd5a5adacd1e0cfa5e5a627f5a620f0e5abefeac5a1a5a5a5fbf5a5baf1e0c1e5a01660fa65a5a616a6a100ddd613f5d9fdfad5a5ad0e1efe3e3efed3efe629f628f5a626f621f5a1efe0efac1fefa0fa0605f5faf5c4f5b9f1efe1efe626f1e1efe1e3efe5a9a25fe9a0e05660d95a5a025fe5a65a660c6a0e0c0efe0efe1e0c1e0efed0c0efe0c0c0efe0c7d0c0efed0c0cdd0c5cde0c63e56dd65655a7e561efe1efe99eaea0e60c0c0e1dfe1e0c10cd0c2e1dfe0c1dfed0c0c7d0c1dfed5c1e0c2cfe1e0cd6e0c560e56d1efe6565995a7e5630af6d966dfe6dfeea66619f5befd3a5bff5ad618f,0xe762cf2e75a5a02fe02fe1eea7d8e5669f65bfbc54b8f5ea8e51efe1efe5ebeb02fe55315feaea0e51eea68afea625f1eead77eaead2e7ea5c5a5aeaea2cfe0e5a65af1e5a1eea55deaea00ee5668f659f4b5530af02fe54b7f5317f55d5317f6dfe5ea572fedc685f5bdfe5677f674f0edc670fdc667f660f658f657f647f0adce3fedc1f8f1f8f0e5775577558febdfed02fe02fe3f3fd1f8fd2e1f8f77d2e766ff77666f656f757558fe2e7eb0e7d2e7dd75c5c02fe772e4feaea1e75751e9cacfe9cbdfe69fed767cf79c9c66ef9c66df5cd02fe3fff02feddd665f65ff655f654f646f0a9c4b5f9c1e28df1e7d0e72dfe1e769fe7d0e7d0e7eb0e7d2e7664f653f75757d02fe71e2c0fea75755d4e566cf55663f652f75755a5a0ec2fe77571e53a0e5eb2e757575754bfe5e75a651f1e5ad7d0e7606f0e75a5a02fe02fe1eea7ea5ea550eea5c5f8e5ea5a650f5eaea5ea5ea53eea4f0f77d4e766bf77d7d0e7eb0e792fe2e7662f64ff75755a5a72cfe02fe784fe77d784fe6dfe7ea77575757573a7792fe7dd7dd7ebeb7d0e7d7661f02fe65ef02fe64ef645f02fea9fe77d502fe7757418f02fe705ee114f5ad5ad0eac1abefeacacddddd5a5ad0eacdac1ade149ffa04ee5c02fe00dd6efed5c02fe02fe9cfe1e0237f237f02fe02fe5775fa77fa73fffd7fafa9cfe1e237fdddd1efac1fefafadddddddddd0efa,0x96d0e6eb60e3a1e61b99610e516a6a1e50e0ad1b8f80a0a89a0a3a3a85e50e0a16a6a2e512e5d82fe509a0050e3a55d5e5aa3a3a5156115d2e5d0e108df11010101005ee3a061ff2e3a025fe3a1e80dc6aaf56d872fe5cbf0d0699f696faa692f4a10d0656adf3b06a9fd05caf0acfed6a6a0aa691f4efe5d6acf6a8f9559966a6f66a1f1e561b99eaea64bfe6e5680fe80fe2e610fe1e6dac11fe11fe03b153f8b6a0f8b1a8bbefeac8b1a60af8b5c9f1e11fe8b3b8b4a6a6a8b5a8b698f8b695f8b690f11fe8b29fe29fe4a8b8bd3b8b1a1adddfa3b4e8006a5f6a4f0069ff00fa0c1fefa00609f05c8f1e020fe3e8069cf10069af6a00fa0697f0694f08a0e0324f0e068ff8023fe23fe81e03a3a0e0efe1a5cbf7d7d0efe153f0dd0153f153f1a01a33fe03e3a6a6ad3a5a3a2f9f3a68ef3e3a0e1dfe1ad75caf7d1dfe3b6a0f1a1e291f0d0d03e3ad3a13a5a3a3a693f349f2e3a2e0efe55110ad0e1d119a1e18a115e3a12e3a13a0e0efe12e3a3e1dfed6a6a0e59a6a9a6a6a324f6a06a6ad6a01e3a6a3e3a6a0e3a1dfe1dfe3a5c7fbc3ad0e516a6a1e50e0add00a0a09a0a0e3a2e50a0e3a1e50e0a16a6a5510fe2e5d4e5dd509a0052e3a55d554def0e51e3a3e57a3a3a51e16fed5d51e16fed14fe014fed00e16fe014fe014fe09e3a0e80d1e3a01e16fe1e3a05c6f3a025af3e3a8068df4e75a65cf1e5aeaea50,0x6a0e2b6dbf6caf9913a3a3e2b609a9a993a3a66bff667625f1e2b1b2e63a705a5a6dbf146f6d7f56bff5a13a110bf6c9f5116a6a245f245f6daf6d8f6d6f6c8f6c1f23ff23ff56a6a156655a5a05a5a01e23ff6a2f624f5a5aaaaa5a05a05a5a6daf44fe6d5f0a5a13a6a6a50a16a6a1e50e0a6d9f6c7f0a83afe0a1e2a9f87e53afe550e0a5a5a44fe6d9f0a6d4f5a3a5a1058f6c6f5d3a11d10a6c5f3a5a653c0a6d3fd5a5a0a6a1f3a5a65a5a0e501fe0baf6d2f3a5a622f6a6ad5a5a1ad5a5ad1e0c39fe5a5a39fe6a2e5a15a6a0f5a5fef0e5ad5a5a2e85a005a05a0039fe39fe0e039fe3e0d5a5a4dfedd5a5ddf5ad4dfedd4dfeddd4dfe0d0d0d0be78fe0d78fe78fe8079fe77fe5a5a05a05a05a5e806a6ad6a6a4dfed6a6a4dfed6a6add6a6add6ad5a5a5e78fed78fe1179fe15a6a1069ff621f5fdf5ccf15a6a1d5a9a4e5a05a05a05a05a2e805a5a0e05a005a05a3e04b4b105a6a6a7bfed3a114b116a4a2bfe6a0e4ad6a4ad4ad4a2bfe2bfe6a0e4ad5e4a1015fedbc6b4f4efe2e18b8b620f4a4a39fe18b111a16b9f16b7f16b6f16b3f4a129fe29fe4a1103fe116a10e66a124fe24fe6a2e13a3ad6a1e16b8f16b5f1e16eb6565e56d0f4feb660e01e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 789 [0x1369226d047713226d047718481320408097181304771813042877181320428087132021d47718132021d408282f713204771320481d77181320481d0877cd13204771d5d320477181d5d3204087b62f132047764d132047182f713204771320483e771320d3e477481320a8408097130a8477130a8428771320a842808718132a84771ebd3204771320bbe477ba88120477881204c9774888120470978812047788120428778816920477188812047788120a847d874813207d871320287d87181320408d871320a84087132029d47713fcd2047713254d0477ba162047716204c97748162067481620470971620477162028671620428771669204771816204771620a8477b0d162047716205a4773a16204774c1620477162590477114d62047798620467163204c908748163207097163204087163202877163204280871816320408716320a8408713205a477163205a40873a13204773a1632040871325904771632590408d8716204779832046798632047713209a4c9087132009d47713209a09d40809713209a408713209a4280842e713204742e713209a408713208c47713209a8c40871813209a40871320a89a408d8713209a7716209a6716209a477163209a741d748132040841d7881204741d716204741d13209a47713201ed4771356e20477132e5e047]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 1759 2523 [0x101010100ffe0d0d0d5e803a880e0641f3e05dd1d6f0f6a1b6a6a68a60e15e2b26ff6eff9a61668a6014e966bef63a4e662cf661b99655a5a6faf5a2f9f26ff1b3a5a6bef5a6eef6a0a6bbfd151d6edf6a0a10e5316f6ecf1130cf2e50a516a6a4e503fe050e9a5030cf881e50116f9f316f0a31fe36ff106a6a16565115a5a6fef6fcf31fe6fbf6f8f6ebf6eaf9ad5a05a0ad05a5a3e1e3f6e7f6bdf5a05a06a7f62bf5a5aaaaa1e3f1e3f0a116f7f1385f31feaa6bdf560ad6f6f3c0a10ad16a6f5565655d6f5f01fe0a62af1d11e811005a0e801077fe3e05a5bfed5a5def5addd5a5bfedd5bfe77fe77fe076fe76fe05bfe0d0d0d0be76fe0d0e76fe079fe39fe5a5a6a5f0629f5a05a05a006e6f077fe002e76fe00e4a5bfed4a4afad4a4add4a4add0e4a2bfe0e4a2bfe9e4a6e6f4a079fe4a5a4a6a6a6a4f628f4a4a2bfe4a5a4a4a5ad9a4e5a05a05a05a0e09a5a5e80e05a005a4e806e8fd8104b6ddf6a7bfe11e11fe627f11fe5d0f7bfe11fe6a6a1a6a6e5f6a6e2f6a6e0f11fe11fe4a4a6a6c4f7bfe6a11d6a6a0e8006e6f6a1e0626f05cff1e039fe6a0fa06e4f06e1f06dff003fe2e80e01e61d6a6ad3e16a6a6baf16a6a6e3f13a3a6a6565564e56dd566565566565d1e6eb60e3a3e51b66a6a50a16a6a1e50e0add80a0a19fe9a0a1e3a82e50e0a19fe1e50e0a16a6a2e56a6a1e5dd509a0052e3a6e5aa5,0x3fe23fe82e064bf3e00e0b6a15fe6a734f1faddfad1dd1dd000b0b7efe1b8fd072ff03e57fe721f57fe6f2f6ccf507f64af27fe018fe0e082fe82fe1d10e0d0f3fe10fafa00dd001b8f4e80e0d8823fe881e0649f0e0d0024fe0e010ffed0ffed1ddd10ffedd0ffe06fe06fe10ffe0d0d0d00e23fe806fe18d80ffe8d8d23fe23fe86f1f106cbf6c2f00ffe506f0648f62ef0610f05d4f008df0008df2e80ddcc0cc0cc1a711f90afe0afe1554f10afe1d0fe13b1f0a8e4a110b119a3e19a9a11d4a0e1a0fe647f4b4b5a5a6c710f2e4f0b00b0b00b11718ffffe0b0b5a6a6a5ad0bc5fe0b21fe0bcdfe0bc9fed6c0a0a6a6a3e42fe709f42fe5a5aabfe646f43fe43fe16c6a6c00b6a6a6c70ff4efed3c552ffa0a714f70ef91d09a9a000ad0b7fed01fe9a09a05995595713f70df9645f60efa6fa0e2b660afa6cc0efa6fafa600e601e91e6c3fe1e61b6cc9a09a0e0500708f9012e56c56fe50509a9a56a6a3e5003dfe059a9a5056fe880e500a0a1e5016c1e0707f56fe0b0b00b0b00b5a50b0b566511dd000b57fe0b5a05a38fed0b0b03aff01e57fe502f644f5a05a0e0aaaa0b0b10b9a09a0e00a00706f57fe16a9a0e82e09cfe000e101010109a2e82e010ffed11dd10ffedd0ffe06fe0e123fe8e06fe818d80ffe8d8d23fe0e06fe80106c0f00ffe501f0642f62df060df05d2f025fe25fe1e801d06fe1e100ffe0,0xf16e8f60fe11e5afe5def1ddd110afed11777f62fe161fe10afe0afe7e4a1e1fa1d16a1e10d4a123fe23fe80e16e8f6c6f19ffe657f058f058f10d06ad6a6a75ff754f6c6c289f289f728f289f6eef6a94fe656f0a6a15fe6a6afa6ad6a16add6a289f886a06ad0d6a6a21fe62fe60fe61fe21fe75ef75cf753f751f21feddd21fe74df748f21fe73ff73cf734f730fce42fe727f1e42fedd6a5ddf6ad21feaafe6a9f655f633f21fe618f5fff5d6f5bbf15fe6a15fe15fe1e42fe6a6ad6a6a21fed6a6a21fe11d6ad6a6a764f75df752fd6ad0b0b5e42fe726f42fed6a6a06edf6a6a15fe7dfe654f0a6a0e1d1c7f1c7f60fe11fa1d16ace4a81e16c5fb0fe653f15dfe10d1d00a0adddddfafa5cfefa3c3c742f733f1e1c9f725f1c9fd1d6ad6ad1fa5cfefafa073efd01e1c9f6f6f6d3fb4fefa6a8ffafa0a0a613f0d016a6a15cfefaddddd0efadfafa01fe01fed0737f0fa745f741f732f7e198f724f198f6f5f6d2fd05d9f0fafa64effa630f0baf0baf1d10fa3e8fa00fdfe10fa0d0d0e0d8023fe23fe81e0fafa3e0ccfafa11fa00ddd73ef737fdfadcccc0efa0fa03e1e4f723f1e4f6f4f6cef363f01efe0509ffa0fa00f4f0f4fd1d73ff1dd6c6c73bf07efe056fe56fe722f56fe9a9ad6a15fe6ad9afaddfa0082fe7efe1e56fe6f3f6cdf508f64cf000a0a27fe018fe01d10d4e800405f10fa0d082fe0e0d802,0x1d1e4a0e11eac1343f18b5a10e6aac6a0eacd6ad6a6ad6ad1e2bbffa6acc6acc5a6a6a8bacacbcbc1dffe111e1f1e1f4a4a60fe3e11a1d16a1d4a129fe29fe4a3e199fe667f11a0f18b5a16ad6a6af5fe790f2bdf6a6a6ca5fe666fbcbc6a6a1a6ad6a4a6a2bdf4a4a6a767f6c6a8b5a5a0e6ad6a6a1a110e6ae1fe791f78ff1e2baf775f6a0b15fe6a0b5a6a6a8b7ffe665fbcbc0e1d1ddf1ddf111a1d16a5e4a6e1aefe664f1d18bd15a111d0fddacac59feac244f244ffa2e3c16a6a1ac59feacac1e244f0e3c5a7afeac6acfacac3c171f5a8b5a8b16a6a159feacdd0eacdacac5e1e0ffa4e01fe5a8b5a8bacac661fac635f01fe1a2f24af24af4a4a6a0e1d4a0e19efe660f0bdf0bdf5a5a0a0a60fe3e178cff2fe0b0b6a6a300f300f5a6aa8fe65ffbcbc0b0e6a0a0a0e6a15fe0b6ad16ab2fefa1010d65ef1010fa2e11e2b660a5e13e93e6160e4a550a4a0a9a9a4a2e50a0aae4a80e50a19fe553bfe550e0a2e16123cf1123cf23cf00be4a511f65df0a110aaaafafa0e176af4e4afa110efa1d1d3e4a88116c9ffafa10bf10bf10d00e6afa6a0efad6ad6a6ad6ad77bf6aac6adcccc3e210f72af210fd6a6a06f0f6afafa1b6a0afe0afe760f755f0e0afe1749f1744f743f1736f735f17e5afe1729f0e5afe10afe1d115fe62fe61fe19a19a11d5afed2e5afe10afe8bfe6aaf658f634f0afe619f600f5d7f5bc,0xe1550a11e5119fe50a0abe4a15a55a6e55a761f0e5a555a5a55a55a8e50e5a55a5760f9cd90afe9c98fef5fe75ff2b511e50aa4fe1e50a0a9c0aeb2e0a369f0a0aebeb1e0a9c9cdd791f78cf75ef75df718f555f9c312f312fdcddc119c64fea6fe9c6adf9c9c0e0a64fe3cd75cfdca7fe0a0a2edc4a4a0a4a0a0edc0a4a6a0edc4a4a75bf4e4ad4a4a3a2e4a5a05a0dcdc0e0a9c9c75afd90a16a0afe51df6a6a660a66a0e62dfe0a6d060e9a0e9881e600a0a3e9c19c9c0e0a9a6a5a6a6ad6a06a6a759f6a717f1e2b1f5a6a6a09c9c0a0a9c9c0a3cd758f10a0a51cf116611991660a0a1e1993a3a0e61663a60d6603c04afe4afe0a016a6a02e4afe9a9a7e804afe4afe3e06650a09a51bf565a756f0e5a65a6610fe2e60a65a0a0e5a1e9665a1e60e0a9960a0a1166111e911e2b1e10d963a3a81e611e600e50e6a1e5bc566e5d050e9a50355f881e506a6a661bfe2b2b9a69a66d606a6a1e91e60e1b613e51e11e5eb2e5ae4a1e53a55d2e515510afe755f9c90e9c99cd9670f10e5790f754f31ef0e566ff550a59c52dfe3e531ef0e511e9c1515d0e9c64fe9cdd78fff2fe753f752ffffe0e2e2f0e9c66ef9c638faaaa6560e565564fe01fed751f66df0ad60a59fe5cfe6590a9a60a0a990e60a0e65501fe01e516a6a5e57e80e066af54e065a65a0e65a5a665a5a74ef2e5a665a2e65a5a6acac0e4aac1e10eac1d,0x550]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 785 [0x99832054798320542879836920547189832054798320a854745d9832054798320ace5479839ce2054733d983205479832e3e054734d98320547482f9832054798632054c908986320084748986320570998632054089863205287986320542808189863205408986320a8540898620546b7b0d98320547983205a5479863205a5408983a320547983a632054084c9832054798325905479863259054089814d320547d898320547d89862054745d986320540833d986320540834d9863205408482f98620547713e5d20477132e3d0477198d3204774ce1320477ba1324c9772a1304672a1304c9772a132047713990467139904c97713992047704d1204c9771dc204671dc204c9771dc3204771dc3204c9087132078e4774813204c90871320f9477481320f940871eb320477583204674858320474fd74813204087f4d132047748f4d13204080974813047097481320709748132040871320b5d47712c2046712c3204709712c204709712c3204080971ece2047738e13204775b13204775b1320428087ba1320428087481304287748132042808097132028771c120428771b9204671b920428771b93204771b9320428087132093d477132093d4280866e713204280871369042877136920287713692042808748136920771320a1d4709713690477e0d132047c7d132046c7d1369204713226d046]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 1975 2203 [0x988652af1e61b1e609c67a6f7cbf7c8f772f9c19c529f17caf76af5116a10afe0afe6a6a1162fe1e4a9a6a1e1d1145febdfeaaaa0a6a117c7f61fe0ad4efe6a0e56a6a770a0a9a6a0e0add0e0a6a6ad6a6a1a110e6a7c0f7b5f7a5f1e298f38fe6a0b15fe6a0b6a6a5a6a6a7c5f527f680faaaad6a6a55fe7c7f6a6a7bdf55fe7b2f7a3f55fe0b0b6a6a9a055fe0d00b0712f09e156f0e80701f6a6a055fe526f067ff63cf061df05e2f003fe0003fe2e806a6ad6a6a55fe6ad0e6a7bff7b4f7a4f0e0b6a6a15fe6a71af1e156f7c6f6a6a0525f67ef0a6a0b00b00b00b00b00b00b00b056600b00b7e80067df3e00b0e6a71af0b0a0b66a6a0c0c560c0c0a31fe0e0c76ef765f0c9a1e0c0a3e0c6a0e0c6aff0c602f2e0c05ad76df6a0a6a6ad076cf6a6a5aaad4efe1e5d6a1e17bcf6a6a1e4aa3fe67cf110a0a10add0e0add7bbf0a771e0a10ad1de1fe764fd1fe7b7f50a0a1e4a0a0a19a1e1771e0a656561e5d550a2dfe2dfe60a0e60a795f763f566555e9563a6667af2e6679f660a0a4a0e54a4a551e0a4a550a9a0e0a4a4a0a1d0e10e82e101019a9a3e800678f0e19fe0e019fe19fe00156110ad1e50a794f0e15dfe050100a01007ee3a0d2e50e0a1e800e4a550a4a1e50a0a8e4a80e53afe550a0a4a52b4a4a55a55d567af554a0ad5e50a793f0e4a762f4a4a2b4a50e0a4a03fe54a41df4a0abe176f4a0a1e4a,0xecc6a6a1e95e6cc0cc1efa0cc0cc09a3efa00a0d7e80fafa3e0ddcc669a65a65a0e65a5a665a5a782f9a5a5a660a5a5a1e965a0e65a5a996dcd1d77bf57ddf960edc6dc0e2b7cff0edc661edc6679bf77af9a6606dc3e91e6531f1e61b60edc781f5117cff7d8f9530f1003e10101015e800688f3e04a2afed4a4a7d3f7cef4a2afe7b6f7a7f2afe79af4a78df4a4a780f779f71bf4a4a556f4a2afe4a41ef4a3b2f2e4ad4a2afe4ad092f092f2e4a6e9f6def4a2afe52ff6b2f687f63df2afe61ef604f5e4f5c0f0e1cfed4a4ad17d5f112afe2afe1177ff1e4a112afe1d17cef2e13a4a152ef686faaaa17d7f7d6f177efd810aa0e5a77df778f5a105a15a65a55a44fe5a05e0c116b1f5a603f0e5a1177cfd0c0116a6a1e2b1197fe685f0a0a6a6a0afe6a6a4a4a6a7c3f10e6ad31cf771e0a7d2f7d0f0e0a7c2fd0a6a1dffe777fd2e4f7d1f17bef6565560e5660e0a798f776f56655665653e6684f660a0a2b6a6a5dd57cdf6a2e56c6c6a6a9a052b2b5506c07e19df850e80702f6a6a5552bf0683f2e5003fe0003fe2e80d7ccf6c6a6a0506c00a06c09a6a6a056600a9a9a7e800682f3e06a2e56a6a1e57cdf6a4e56c6c519df881e507ccf6c6c09a4a2e56a6a550a0a6a1e50e0a3dfe6c0a36bf4a4a1e50a5a773f5a55a5e51e0a9a9a1e5a55a555a550a0a0e5a50a0a6a2b2b6797f76bf69c9916a6a3e2b609a9a9,0xfe0e00b0f8074fed14c4c10e74fe85bdd5b1174fe74fedd88706f74fe1810e82ffe2ffe2efe2efe8811ffe1721f2efe007b841d0e1825fe0e8d0e85b5b88dd882efe2e8084f880414c14e80112e010101013e800414c12e811e015b0e80ab720f0e806bf91036dfca71ff887b30fe12efeca71ef882efe8c130fe2ffe044a4c4e4a1e04a081f0e8010e516a6a1e50e0a7a1f78af0a89a0a307f307f83e50e0a16a6a2e2b12e2b7a0f789f5a05a01e2b5f82b7a7a5a05a07a7a1001e11e6efe01015e806efe6efe3e05a788f165a2e65a65a62e5a65a611e65a5a611611e611999a61e161edc79fffc6a6a787f71df1edc9e96fe2b0edc2e2bfc2bd1e96fe705f6a6a61edc660e1bfe0e91e2b66a6a660e6a67e7f6fc667e4f67e1f6a6a1e92dfe2b2b1e60e1b6dc6a6a2e2b79ef786f2b421ffc2b0e96fe2b552b11e2b6605a5a01e96fe2e2b67a7a5a05a065657dff2dfe2dfe55660a79dfbb6a6a785f71cf56650adbb0ade111f704f6a6a61e2dfe660ad6d51e0a0e966a6a660e6a61bfe2b2b7e6f6bb667e3f67e0f6a6a1e95e2b1b67dff6a6a1e50a16a6a1e50e0a79cf784f0a420fbb0a0a09a0a3e111f3a3e50a0a3a55d550e0a6a6a660e6a6d2b2b66d2b2b1e9fa6cc6a6a1e60e1b61efa7def6a6a2e2bcccc2efa2b2b02b0d07e1acf82b0e80703f6a6a01efa2e2b003fe0003fe2e806a6a660e6a6d2b2b66d2b2b0,0x57f5b82af820f14c4c184485b8dfe5b5b8118d8881bf14c4c10e296f85b5b8dfe5bdd0e5bd5b5b70df296f18188825f8d833f5b829f81ffca0e5bd309f5b5bd70cf309f85b06bf95b885b828f822f14c4c10440e8d825fd81bf01105b5b1eca1e85b5b85bd88d3e8ca2e85b8827f88ab0eca825fe0e8d0e85b5b88dd882efe3e8caca8826f2e8d2fedcacad2fed2fedd70bfd2fe88ddd88d6fe14c4c104405bdd5b8801102efed6fe8ab82ffe812e8d85b82ffe3e8d2e881ef8d4fedcacad4fed4fedd70afd4fe88cb8c8d6fed806fe1d4c30fe4cd104405bdd5b8801102ffed044a4e829fe4a2e04a04a04a04a1e80dd0172afd9ab5b815f813f80ef5babab806fab506f1eab5b5b47fe2eab5b5babab802f5babab7fefab7f5f6eab3aabab4bd16bf16bf729f4b0e155ef17fdf1e14eca1ffe3e106fe06fe1106feca0e1728f07fe1ffed1ffed1180df80af11727f1ffe709f1ffe1ffe55df452fddeefe7f0f4c4c30fed30fe4c3ffe3ffe14c726fd07fedd725f55cf7fcf7f2f91d0e9fed0d724fd0ebfe05b7fff7fbf7f1f91cad14b11d14bdd16eca5b5b1e812e05b0d0d0e0310f8010e5b0eedfe810e5bdedfe5b88de9feebfed5bd708fedfe5b85b880e5b85b884723f05b05b009308fd1deefe144dd707f308f8806fe1d4c4cd184485bdd5b0e8110e82ffe2ffe2efe2efe1722f0e11ffe2ffe8c041e812e05b0d02f,0x31dfd4cd4c4c83bf838f710f31df4c4c8444c5b4cd4c14c8114cd880e4c1e1ffed4c4c5b1ffed110e4c83ff83af837f14c4c04c30fe70ff1ffe30fe4c4cd30fe4c4bd0e1d21af21af1125fe811d4115b1d14c3e12eca815b5bd32df5bdd5b5b8dfe5b70ef32df5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 822 [0x540812d16204616d162054716200846b7181620546b081620a8546b08d2d120546d2d1620547b0d1632052808163a5e2054081632cfd05408198d62054722d6320547ba1325a5471325a08464813205a540813205a54280896d13205471325aa854716325a084748163205a508163205a5280896d16320540816391d20540816325aa8540816205a546b0856d16205a5408483a1305473a1632008408483a163057483a16320508183a163054083a1630a854083a1620546b083a1638b205083a163205280869d1632054081632081e54084c16320528084c13205a54084c3a1305474c3a13205408163207dd54081eb62054701d6320547ba132590540813259054c908132590084706d13205471320ced54748135905470913259054081369590547136925905408181359054713590a85471b932590540816325900840806d16320540816320ced54084816359057481632590508163259052808181635905408163590a85408162590546b08b0d13259054081325905a54083a1325905408114d632052808114d3590547114d32590540816320aad47163282d5471632082d5408e0d162054787d6320547d816200847d848162057d81816205408d81620a85408d816205a5408d83a16205408d81625905408162029d547d813205a5408d83a13205408d81325905408ba983205479832054c979832008464898320547,0x1630a852871630a854280816320a852808181632a8540875e1632]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 2120 1463 [0xad3f4f33daa32a0e3714faa558f32cdf2cdf1142e300113eaa20e7b22eaa7b713faa001e7b712f00b02a001a9b873ffa872f86ff507f386bf2447f5f1fdfd738f561f397f4f91ba02a30737f2ebfe94bd09fe09fe736f4b0e1560f1bcfe112eca7e1735f2abcfe10e0bd11734fd2ad9b733f55ff2a7f2f2cdf1009b0732f003869f2a7f1f7bdd200d7bd363fa6fa3dd2ad07efe0b00730f8cd43fe863f9b860fdefe7f0f8c85af3ffe040e10e0862f1e085ff85cf0dd2e8002a172ffaa861f385efd859f7b041d0e105dfe2e0112e026602a2a00dd6e8007eff883a880041d0e1072ef2e0112e026602a2a00dd6e8007eef88d880040472df0101299229902ad7edf9041d102a4e82e105dfe2e01006b0e80041d0e1072cf2e0112e027a7a02a0d3e8005b886b8804da6cfeda6bfedada4eab44da0e4dada20eab44bddada1eca11ba0e1dca0e1ba1ba1e1ba1badda1ba2ada2a4011619aba2a0bba10b0eda11edababa1ba9e4a114010100e19aba0112a09a2a1ba10102a2a115b5b10e5b11caca1184415b1d1d1e1caca8814c4c2fef4c4c8114c2e5bd4cd4c4cd4cd14c4c8711f2fef84c8d4d4d1e5b25fe5b5b849f847f842f840fd44d5b83cf1e5b47fe447fe44501f44d40e5b447fe447fe4087f087fab47fe2eab834f1e5bab82bfab821f0eab44bd1846f1116bf16bf1e11eca1184415b1d14c2e106feca110b0f811,0xa0e4cfe03feea4403feea89bf7899f3e72eaea2766fe466fe44c3fe44d466feeaea47466fe4de0f8fea7ababea41d327c2990e1d96fa6fa0b6fad898f0e31e2b7a7a337a7a37a38e7a37a37a6b6b3111e92a0e7ad7a7a0e92a91b001e944897f895fdbfe893f4488cf4509f2e44cfe66fe2e4fafa47486bf0e42e0f8f44802f40f8f0f8f4ea4d894f892f7c749fba1567f7add890f748fba0b566fd747f7a7b801f7b09a227a0dd1fa848746f565f8fa8c86af8c8fa8cd8800f8c0d745f0027a869f7fff9dd9addd411fa224e1222aca2a1144221e12a188af887f508f0cfe740cfe7fef0cfe3b9bdbfefa34bd744f4b0e1564f110eca1109fe09fe1bcfecaca3e1d1743fbcfe2a7fdf8c2ad867fd742f563f7fcf8c9b310e0741f7a0cfe0cfe7a7fbf0cfe9b3dd1740f18cd7faf8c0b0b173ffd8fe8ceefe8c9ad73ef562fe9fe99aba373df2992297f7f973cfdd8fe9ab6fe2a87ef3ffe420087df9040e1d8fe8810e07a7a1e0866fd0d73bf187cf8c864f473af09a03993937a37f6f9041d100331e11e01006b6e80041d0e10739f2e0112e030d0d333e8005b886b8802120e132353fe623d0eaa223b1eaa287af0eaa20eaa879f44874f1eaa44502faa2420e43e1fdf30e6d0e7a667a639912a2a7e7a602a2a996b6b69299a7e7a91b9a9901e93312e31e1caca1144330b0b6e133114bd1e21ecad4cacadd0e100eca0ea,0x19bd0e9b5ffe9b753f2dbffffe2dbf2dbf9b9bdd229b890fdada3e1dff80af1dff11da752fd2898f837f7b5ffe751f222ad5cfe2a38dfe902a374ff809f0cfe65ebada8abf8a8fda0e9ada488ff4886f486ef4be14ff4808f14ff14ff07fe42ebc8acf4dbc4bc4bc2e4bc07fe07fe41eda8aafda9a9ada88df1eeffe807feffedada8acf42eda88efdaeffeeffedadadda41eda4bdae6feda8a7fda8a1f1a1ada88cf3e211f806f211fddd8a6fd8a5f4adada4a0eda4a95fe4bdad95feda4adada4a0e95fe4bdadddade13ef1e4a95fe95fe4a4b4ad4ada4ad4ad1e4a4bd2e4bcadaca88bfca885fca86df1eca805fca13ef13ef0eca9a9acaca4188ef19a9acaca74dfdda89ff3ffe110b74cf08c8c00b8c804f8c1ba174bf37a2a7b7b0e0803f7bdada1da1006600baba0e0baba006b6e805b5b1d0e1074af2e0112e00e5b07a086cf3e805b5b886b88017a1e19910e7a6b3e7a0e104d4de]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 := dS 816 [0x2046132044e4643d13200846b081320fc0846b08cb13200846b08fed13200846b0813200828d46b081320d200846b08ba5cd132054085cd1320084713202de54712d4813204716d48132054084813200846b0813dbe205471320f9546b0858320546b712d136920471369200846b085cd13692054082ad132054713207c46b71320a1d546b0812d181320471816d132547181320846b713204b2f54712d1320a8477e3f132054718132a8546b08163e5d2054081632e3d054082a16305472a1632054081639905471639920540880e16320540811d163200840816320fc08408cb163200840816320d20084083816200847162008d3d471a963204748163200874816320f9508481eb62057481653d205758632056485863205748163205c90848163200840816320f9540858632054709163200840809481632050816320b5d54081302d2054716302d2054085b1632052808163200828716b9320528084a132052874a16320574a16320528085b163205408ba163205280816320084280848163052874816320528084a13205474a163205408163692008408163692052808163207c4716320a1d5408181632084718481632050809181630540818163052871816305428081816320528081632021d57181632021d50816320581d71816320581d0815d2f3205471344d2054716344d2054084816320a8508091630a85408,0x12d139e3f204712d1328e3f04758d16d132047132c43f054712dba13204758d13]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 2227 1838 [0x812f22fe8d5f76bf573f26843f9ba062076af1da2dfa6ffef8feda7dfe8d1f2899f842fbffe09fe09fe4bd62fe4b0e167fe1ba112eca11ba11d3e161fe8d0f2a2ab6fe0b2a2ad3ffe37fedbadbaba8bef8affba6c6c22fe767f37fe0e6c571f6c3e22fe2a22fe22fe9a066026622a9a9a2a2a9a9a2a1e22fe1ba766fba80ff22feba02a46fe7cd4b0fe43b0cfe70cfe879f0cfe43b0cfe840f0cfed43fe8cdf764fdefe8c0b8c83ff8c4b41d1e15dfe2e4114499129912a2a11878f875f0e14eca183efcaca3a19104ba763f0112992292a877f83df9fefefafef9fef8fe8bdfdd2c6bfee6fe2cb4fedb7fedd2c2c8a778a22887f3874f386ff2036f6bfe4ef7fe83cf80ef2ef7fe8bbf8b8f24fe0fafa32dbfe28b6f8b5f32f7fef7fed760f56ff9b2ad09fe9bd75ff56ef83bf8c19bd19b9bdf6fe9b75eff6fe718ff6fef6fe56df9b55af9b9bdddada1e246f80df246f7cd7c9b5ffedda75df56cfd83af2e6f7c1d5ffe75cf56bf2a0e7c0e1ba7c7c75bf4b4e17c112a2a11662a2e1d5eca11d9b75af56af2a2adba09fe2a2a9b9b1ba9aba759f2def717f2def2def9b9bbad662a2ababa1e253f80cf253fd9b758f569f2a12a2a040e0112e026602a2a000b3e80d886b06b033daa1e32a2a9aaaaa304e32a716faa3559f332a02a01e25efd9aba757f568f2a80bf25ef09fe755f229b2ad754f0cfe7a838f0cfe9b46fed,0x72f208fe6cfe3eb3fe815fb3fe7c8f0f9b6ffe8eff3b3b8eef20e3b28ebfb3fe8e6fb3feb3fed0e7c781f57cf157ffccfe28e5f4bd2d7f2d7f0e4b157cf15ecab6fe2e18e4fca0e14bd2bcf2bcfd4b0e1d1e12eca110b2e18e3fca0e154fe4b09fed2e54fe4b09fe8c6f8b4f09fe1780f54fe71bf1e54fe4b157ef55bf45af109fe1423f13b3f0e4b109fe1896f1888f1871f150fec0fe10bfe0bfeca4bcadca09fecad0a3f0a3fcad11d4a106feca29feca14bd09fe09fe77ff4b0e157df1cb1e12eca2e4b109fe1d18d2f1d0e1d3e1442f1eca17cdba77bf28e0f6ffe7c6cfe9ffe289bf23849f28fefa8e1fab3bab1a2ab8dffab1dccfeba77af09a57af39939223848f90e4b1109fed4b4bd18def8d2f11c0fe1e1779f4b0e1579f12e4b13189af1cb33114eca106fecaca29fecaca1fafe94fe0cfe7847f0cfe9b8ddf777f3846f8c2ad8cef776f299229845f9d5fedbaba8c4f8b3fb5fe2ab5fe1ed5fe026622a00b2aba0b775fd5fe0e0b577f0b2a02a03eb5fe0ba774fbaba814fb5fe8dcf8b2f772f576f19bd9b43fe9b6ffe7cf9fe9b8bdf9b9b1a1aaafedabfedd9b9b8d8f8d6f9b895f22dada3e1e6f813f1e6f71af9a8d7fba2a37fedba8d0f8c2f8b1fbad771f37fe719f37fe37fe575f457f1e22feba6c1e2a37fed8c1f8b0f770f37fe0e6c574f6c882f870fbaba0e22fe811f0e22fe1e9a1e22fe176ffba,0x2abe4a60a6baba25ad62badada55663c8abf65991baba1e5649a9a1e96908f1e60a1e64dada3c8aaf67a99908f4e7a626baba1a69a9a9669a9a662c036fd2c72c2cd2c8a3232dadadd1e2ce6fe0e2c3e1dcf323236fe5a1a1a1dcf1dcf2adada2a0441e33c3cdada39a2a1e1a1e3c9a2a9a2a3e235f656566dada3e501fe8a8f1e01fe4e950e647701fe01fe0e7a31e7a01fe01fe1e92baba4e61a609a9a996b6b660a629a110b78af8c00b8c855f8cba1789f27a7a7b7b0854f7b1e7cfc0eba787f2d9f71df2d9f2d9f7c7cfcfc7a667a37a7a3baba2e1b5f853f818f2e1b5f7c7cdd7a37a37cba786f2332852fe5fe109a01a2046fe46fe8e2fba2a0fdbb0eba785f2a0f71cf2a0f2a0f46fe46feddbbbb0a660a26622a71fed2ababa2e1bff851f817f2e1bff8e2f1ba04784f09a8c71fe87bf8c8c053fe8c850f8c783fba816f38cf00409a28faf3a8a8a89ef84ef3a43bd8f9f43b8a3a8a3a3a8a8a89df84df3a8f5f8ccf8f8f8a78a784cf3afa24fe43b48a748f4f8cbfdd0fa8f7f43b2724d284bf3a4d4d4fa8f3f8dbfd44d8caffa3b2e48a9eab0e4dada0e41efefa0e48a44dab0e4da414cf414cf14cf42e7f42e7f8f2f8daf8c9f2e7f1aaeab448f1f8d9f8c8f83fe003b083fe83fe1a083feaa0089cf83fe0fbfbaaaa2e024fe24fefa8e80084af889afe8804b7cdd7cfefe0e7c8bfeda0fedd0e7c897f288af8,0xebc3e50ebc549a53a3a96e50a0a5a55a55d0e51f2f1e5bcbc0e5a50e3a555a4e55a5a3a3a51a770eda1a771a1a71a4e72e1a71a75c771a70a770e1a7a1a7a7a3a0e7a0a0e7a9a3e34e7a2e1a7a7a1a7a1a6b7a161e19913e2b1e11e90e611e61ea1aea1a914fdada71a908f0e1f2f1a3b1a41a8acf42e1a41a404ee3a45c2e3a48a1e3a1eea47e8a3b3b0eaadada90ef1e8a1a907f0e8a1a01ee3b01ee13cf1e3b48adbc3a8a478a37906f71a1a8a1a36fe4aaaa1a1a21a2f41a1addad48a171f1ad7aaaa2905fd1a1a25a1a0eda2da2aa3da0eaa332e0f331e3b1a31e24ff2dada38aeaea320e3916f2e321a1a324ffeaea393933e9d2e7a33c5e7a995e3c3e9baba11dada3e4a0e5991ba2e1911f4a13a3a911914fd0e145a1da1a6910f9914f0a23261a208fedaada913f1a912f90ffeafe338fd1eda2e4a64a04a64a24a04a2abe4a61b6baba262dba50fe4a4ad4a3e1e5fd4a4a31e5fd34a4acb9e4a0e10e513e58e4a3a0e513a5536fe550e17dda90cfd909faaaa90afba2aba348fd4a0ebadada00ee4a3a64a4a0a04a4a64a24a9a4a2a7e4a3a4a64a4a0a4a0a64a4a2d909fd4a4a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 := dS 804 [0x888136920528088813207c47881320a1d5408e0d881205471888132084709188813054081888130542808404f13205470988130a8540888130a85428081888132a85408ba1320f1d471320f1d4c979ed1320469ed1320f1d47481320f1d47091320f1d471320f1d4287136920f1d473f3f1320f1d47132f3f20f1d47181320f1d471320a8f1d471320d8d46132007dd8d47ba13207d54748132007d5408132007d54280839e13205471813207d547481e4e30547ba13272d0540813272d054c90813272d00847cae13205471320fe3f547481372d05470913272d05408136972d05471369272d05408181372d05471372d0a8547d81320fc08408d8cb132008408d81320d2008408d81a932047d8481320087d8481320f9508d85832056d8485832057482ad132057d82ad132057d848132008408d81320f95408d858320547d8132008287d813692008408d813207c47d81320a1d5408d8181320847d818481320508d8181305287d818132052808d8132021d57d818132021d508d8181320581d08ee3f1320547d8481320a8508d8130a85287d81320a852808d818132a85408d8881200847d818881205408d888120a85408ce3f13205478812029d5471320982f46d813fcd2008408d81320982f47d81320ae3f540813254d0084732e13205471320a23f547d813254d008408d832e132054081320f8d4612d1320f8d47,0x881320f95408881eb20547885832054709881320084080948881320508881320b5d54085b8813205408881320084280888136920084]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 2333 1701 [0xcfeda934f933fab90cf1ddaba1010114aecec4a4aecec4a41fed4aecec1e4ac0fe8e4aec4aec4aec4a34a34acb3e4adadabcdada08fecafedacbfe0eda1adadaa8fed0e2d1fda20eda220eda9bdada08fed4913fd4126fe7e4a12e4141414140e141404ba101011c8fedacafedacbfedd922f2c2c6bfeb2fed1ee8fe927f925f0b1f0dadae8fee8fe2c2c8a778a23324cfe6bfe1ee8fe2332ddad1edad325f0eda78cf325f580fda305f305f08feda08feda65fedada9bda11d65fe08fe2a2a08fe08fe111eda1e1d3e4a11612a2a11ddaddada2a2adda10e2a334a0e38e4a64a04a64a04a04a2a5e4adadad223eda65fe0edaf2fe339f0e2cefda0e20eda9bda65fe0e22ad04bda922fda321fdada0e3bdada8b8bdada321fda8a7f3bdad8a6f8a5f0e31e2b7a7a37a37a38e7a37a37a6b6b30eda11edababa1e4a5e13a3a410e210a2e3a9e2a0e143a3a0e0a414141414be3a1e2a4114dada08fe3bd4423d4126fe7e4a12e4141414140e141404da0101011aaaa2daaa21eaa291ff0eaa2aaaada2eaafcfeaaaa44511faa2420e45e1d5f6366d0e7a0e30e61b63992ababa4e62a60eba6602a2a996b6b61e15e9117a7a99119a9905e908feda91ef0eda244dda1ba00e10101e90fe790fe753a3a7915f90fe90fe6e71e5c8adfce5c1e90fe5eea7dea71e5c6564e5bcbc02fe6651e91b65a1e63a4e561b02fe02fe99eaea6,0x3a3a448a42e1a41a403ee3aea4ea1aea1a5c0eea1a5cea1e1aeaea1aea5e1a4eea12e91199116b2e7a1e19910ad32a32fe1a991a1a9d961a61a0ad61a949f0e32e7a2e1a7a7a1a7a1a7a1a0a7a1a3a3a7a1e1a9a9a1e7a2e1a7a6b6b1a66d0e7ad7a7a0e61b2299169a0e61a1a69a9a96221e122aca2e2112a1dca0e12120e132a304fe3daa332204fe3438a1a946f0e320e3944f941f1e33e3b1a21a21a1a5e1e9f66d0e7a61e3c9912a2a4e62a9a9a2a2a9a9a996b6b692919e7a01fe01fe9a9905e93312e31e1caca10e39a9a4e1dca0e133114bd1e22e1d6c2e10eca10eaad6c33daa32a1e31a2e3c32aef2aef11331a1a9a9a2aef2aef11337b3c27b7b9a9a1e7b27b1e01fe9a4e7b3a8a91bf93ef92ffda0b1f78a738a77493df92efdda0da2aa24d293cf932f92df22bf3b1e03b3b0e022bf22bf5e81a00e22bffbfbaaaa7e800bdf08fedddac8fe0e08fe9efed1e1e7f08fe93bfdada1a1a93af1e7f938f1e7f1e7f227c6cfe936f935fd0e08feda937f41fe91fe34fed2e41fe91fe34fe92bf924f34fe4a78df0e41fe91fe4a581f4a34fe4a424f4a3b4f41fe41fe4a91fe4ad4a34fe4aec50fe50fe2e4aec4aec4aec4aec4aec4aec54fec0fe2e4a41fed34fe34fe1e4a0e41fe134fe1d1ec3e4a1cbcb1e12f4fd2d5f2d5f1e4a0e1ba11ba1e1314f314f4a1baba2f4fddada1e4a11ba2e4aba11baba11badada6,0x8d1fdffe0a532bdf2a8d0f95ef798f0a6266226961f797f586f1b6269a629ad1a956f7ffe8ddf9baa94bf48fed95dfaefe95cf1ad72944f21a04fe2de1fe0a52a2a34b95df1e1794f4b0e1585f11eca110a0a13a3a91129912a1942f11caca9915adba795f584f110a62661122a943f4bdcaca1e12a0e1794f4b0e1584f1caca11957f956fdd922f0e2c7afed0e2c1e1a3f4cfe2cd8a2c2c94af72c2c222c3941f31e2c1e1a3f2bfe5a1a1a1a3f1a3f3232df5fe583f7a527a8bef1d791f582f8c4f9b0a94ff2949f32fe331e3c33c21bf21bf02a2a106609a601fe9a2a9a9a2a2a9a9a2a1e21bf790f0a548fe8aff178ff8b3f9baa94ef59fe0a6232a39a12e9119917e2b1e11e91555e910e9d2b2b99d959a99491b1e97574b4b7951f2e77e5c02fe70bfe0bfeea4b1eea7dea71e5c57573a3a2e703fe502fe02fe0a1eea761b65a0e3a4e502fe661b1e956566e565656564bc4fe151125df25df1e1caca115a99159916a2e1dca13a3a911556a2e50a0a6a8e549a9a5359f991e56a6a5a66a6a5d94bf110e6a594ff94ef3e0b6a0a1e2b4f550e10e51135df513a3a5e53e12eca915a550e3a1e5a3a3a56a515519ef0e5d0e50e49a9a41e3a3e516a6a6e50a0a549a53a3a956694af0e5d55660a0a659916a6a5e5649a9a1e969597e5d4e50a59954e951e3aea1aea1a3a19efeac4fe794bf71e3a1a94af0e19ef1a1a41a4,0xdba79bf587f9a589f1b6322336234bd0e4b1587f11eca1e133114bd1e179af4b0e1588f1caca54fe111cfe4b11952f4b113194cf1948fcb11945f30e11eca1957fa5fed7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 := dS 793 [0x13208471813208d3d47181a93246181a9320847181320828d4718481320847181eb3205408185832054709181308461813084286181c130542808181b93054280813070d5428718132084287181b932054080913021d54713021d5428794e132054761d32054661d32021d5471813221d084794e181320540861d1832054716ce3205471c8d3205471813208481d7181c8d32054087cd130542871320eee4619f3f320547ddd1320547ddd1d5d32054081d5d32054b4e08181d5d32084718ddd1320540818132054b4e08181333e20847ede1813205408181317e205408fd3f1813204764d132f954764d13e3d0547195e32054748d32054664d48d320547195e320a8540848d320a85471382f320547143e320547143e320a854081320113f467f3f1320547132f9a85471eb320a8540858320a85470964d13054764d13054287130d3e542875b13a8542871c130a85428081b930a85428085b132a85471b9320a854081813a8542871320a818d54081320a854abd086f3f1320a854081320a85f3f54084f3f1320a847ac2f13205478813e5d20540888132e3d0540888198d205472a881305472a8813205408881399054788139920540843d8813200840811d88132008408881320084e2d08881320fc08408cb88132008408fed881320084088813200828d408881320d20084083888120084713dd320464888132008408,0x43d18132084711d18132084718132084e2d718132fc084718cb13084618cb1320847181320d08461835d13208473818]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 2406 2071 [0xe3a1e241141e214e819a9a003a0e00a004e21e86b6b09222e91e232290e291b920e9210103db3db3db33edb33edb924f8b4f7a7faadb33db2e7b33db2211ca1e21e10e2ca297ff12311e31e10eca32311330e122ddacaca8e2110eca0e21e7bda8b2f7a6faa7b7b221e7b1da7a5f9b2aad0dfe0dfeda7a4f2a9b22e6232261b621e92a0e62a2a1e967a3f33233034e2365fe5ffe64fe0a327b7b2e32a0a60e323232a33232332a2e3233232a0e323232a36561e533e51e01fe4e950e647701fe01fe221e1211eca0e04414e21e1caca6b6b17a1f7a527a2a9ad2a7a0f7a2b7a229a2eda1ba11eca1e1661132fe32feba0efc79ff37bf0efc32fefc2ebf2ebfbafc1bfe7afcfc955f9fc7a37a7a0efc2ebf99fcdfc7a37a379ef7a2b2332d9a9a329a48fe48fe2fdfdba0ebb79df2fdf0ebb48febbdbb2ecf2ecfbabb0a0abbbb954f9bbbb299bb2abbd0ebb2ecf99bb5ad79cfd9a0a52abb947f2a2a9a04fe2a8b8a422efd1a8a48a496af8a3ad1a44bdd0e8b8fef8a4969fd1a8a3a43a3a1a95bf968f8a71a2bfed1a1a8a71a8baa422dfaa2aa2dd195f8bd441a8a495af5a1a967fd1a8a721ad28bd8bd8bacd8b8bd959fac3e11fe43b8a8b2e3bdada8b8b383fac8bd11fe0e8b3b8b0e8aaaaa962faa95ff8a958f1e8a1e3b8a8a5e3bbe8a3b4e8abe16ef1e3b1e8a32fe99fe7caac4fe231a965f964f1a963feafe1a421a,0x1dfaa398af2c33989f3374f9bfe3ea33221e32321c0e32d012a012a33d00fe3cb330ecb926f8baf7b0f00fe58df3cacb3cb3cb3cb2e3cb3cb3cbcb3cacb22baba7aff1e0222a00eba2e00e200e2a4e86b00dfe0dfebaba7aef1e00dfe0dfe330b2a2a2e026602a00b4e86b0221eaa21e13fe31e21e322c33988f925f8b8f51cfaa1e27bf320e322331e2332d7adf58cf2a1e32a32a3e211cacadda111e22a3a3a410e210a2e3a9e2a0e143a3a0e0a414141414be3a1e2a41142210e0222a019a9a003a000a0a000e200e2a6e86b004fe04fe1e104fe1caca110a013a3a6119a6612a9a9a1e1caca6b6b10e04ba100233251bfaa22986f3985f38aeaea33e21e285fea331e23e32d58bf0a63c62a0e33c2a3c2a63d3baba2a3ba23323984f3983f351feaa3380feaa31e22caa1e23e21df23322e322332d31ba2a012ad32a358af0e32a32a0a360a0e6390a363660a0a649a9a1e9651fe1e60a1e64117a7a110e97a10e7a6b0e7a2e1661122111e91661220e10410e0d0e0101e12e010101016e86b04a7a64a5e1c7a7a4a7a36e7a2e4a7abf64ad7a4a7a4a34a34a7a2e4a64a7a4a7a4a34a34a7a1e4a991199111e915e7a2e16b911b0110109db9db0e93edb33edb91bdb99db5e90e20eba7aaf1e00e200eba2e04e24e86b004baba7a9f1e066339a222e036602a334e86b00e69a6603a3a4105ee20e143a3a44d414141414d,0xe72c2eea712ff1e722e7eaea7aa99af1afe995faa1afe2c92df2c8c8f1afeaaaa1afedaad1eaa1afeebb8feb9fe00ee9dfeaaaa1afeaa1afe8a8aaaaa1afeaa1afe0eaa1afe2e9dfe1afed8ad8a999f2eaa1e8ab8fe8ab9fe8a2cd8ad0e8a233778a6e9dfe8a8a1eaa1e8a32329dfe9dfeeadeadaaea0e2aa8aea2ea1e22ceaeadeaaa4eea203fe0eea1e2eaea221e32c8fefefe98feaa30e28aeaea313fe3399ef2c2c399df373f39bfe9bfeea0e321c0e3213fe32d010112a33d00fe3cb330ecb92bf8c6f7b6f00fe592f33cbcacb3cb3cb3cb2e3cb3cb3cacacb7da7d957fdadafafeda4fe77dd9e17ff01ee213fe228a6e217ffbe2aa8a338aaaddadaaa994f33991f956fcafedadaf9fef8feaaa6fedddaa01ee112f40fe990f40fe33232323232323232dda7b5f591f9b0a0ad2d98ffdda7b4f590f2a9b98efdada1eaa33da4e3daa0e3d33dda8c0f7b3faa58ff31e2a5f33221eaa0e31e2332322c3398dfcbfe8bdfa7feaa23321e112f233240fe0e320e32d7b2f58ef300b00b0b2a5e21e10eca2a987fca222aca1e2a3116e31e1caca110412e82ababa2e0ba0102ababa1e86b6b00e0bfe4a6e1c34acb34a3cb3cb0e3cb4a928f4a4a8bcf4a4a7b1fd4ad00fe1c1c4a34a34acb3e0bfe4a00fe1c1c4a34a34acb1e4aca1eaa5e3caca3caca1c1c4e34e1ca6b1eca2aaaaeaea3221e31e213fe13fe322927f8bbf5,0x9bef1e7998f0e79a5f0eea1e7eaea78a0e720e7d772d2c2c1eea720e7226f772d0e8ada1eaa8a9b1f8adafedafe8a0eaa0e8adafedafeea0e8a20e8a30e8add8a8ad2c8a8adafeeaea8a23328a8a1e79b8f7d1e7277dada1e72c77d79a4f2eea7ddfe1e7277affe2e7eaea78a8ad770e8a99cfaa0e8a28a2d8a38a9b0f8a8ad2c8a5e1bdf0e8a230e8a1bdf1bdf1e8a95bf92ff906f8ccf1e8a9e17bf0e8ad6e8a17bf1e8a33732e73731eea78a203f78a73231e720e78a233778a233773732e737373737221e32203f721e8a0e2d0e8a2295af92ef905f8cbf8a9aff1e8a1e201ee138f07ee299bfaa0e8a2c8a8ae4fee4fed8ad8af1fe8a8a233778a0ee4fe8a8a5a1a1ae4fee4fe32327d7d7997f1e7d77959f8caf72c7b8fe7b9fe2eea720fe4e7eaea7d7d0e720e7d7728a7dea79bfe9bfeea7720e710fe7727d7deb0e7996fd1e721e72c8c9f2c2c]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 := dS 796 [0xfc084080935d132008408091a932047091a9320084080948130084709130f95470948130f9540809485830547482b13054709481eb32050809481353d2050809485832057482b132057091eb320540809583205470948583205408482b13205408ba12c320540812c32008474812c320574812c3205408132026e54712c32026e540809413f1320471cd3f32054743d132008428085b13208465b1320842873813200842808132008d3d428081a9320428748130084287130f954287485830542871eb320542808583205428712c32052875b1c132054081c132008428081320afd4287132064e542808ba1b932054081b932008471320d1e5471b9320d1e54085b1b932054081b93200842808481b932054081320d1e5428081369e3d05472a136905471dc36920540811d13692008408136920fc08408cb136900847bbd13204635d136920084081a936920471a93692008408136900842872b1305462b136905472b1320562b132052871c136920528081b936920528082b13205471b936920540848583692057481369052875836920547ba13207c4713207c4c975bd13204613207c42871bee32046136907c42874813207c471320c2e46ba132a1d547130a1d54287e0d132054c908e0d13200847e0d13205287e0d1320542808c7de0d1320471320cf3f547e0d48132057e0d13207c47053f13692047132092f07c47,0x58320f954758eb32054713e5832054758353d205474c5832054709132]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 2497 1837 [0x1f0a1e7b2a2ababa2a2ad9c3fd7c0f9c6f0a52a9c4fd7bff9c5f9c3f2a1e0a3e2ba0e2a12fe3e0a1e22a95efbaba8cef7bef0a2a425f12a4e12fe6e2a04401e21eba12fe12fe2a2a09a9a01e12fe047bdf00b2a12a00b2a1e31131e10eca3105fe0e1caca11e2ba3e10eca2a2e1dbdb0e1dbdbcb111cfe00fe119c9f00fe2edbcbcb5e15eca112e9111e913e910e21e11e91224e92e2d93e2199497a2e92e25e0a4b930f90bf4b1e21e0a0bfe0bfeea4b1e20ad1e0aeadead1e0a23e0ad00ee0a3e20e11e0a0e2126fe1426fe8cdfd1fe0a112e26df2a7afb7afb5e0a0e10fb7a7a07e0a0d2e0a019fe0a04a4a8187a8fb8d1e0a4e803e2d26fecaca0a0a0e21e10eca2a0a1222a2a1222a1e1ca1e0a99129912a2e1dca13a3a9111e3a1e23a3e23a8e295df4909f43a3a44d44e2405ee3aea412e91199111e9112a9112a2a2e1910eda1e210e2da1e212e27bcf37ef110e2e3f2d2a1011b1b061b42e295cf0e422eab04fe41a443a0e48a444e21eabeaea42212add7bbf0a2a2add9c2f0a1e2a110defe1baba03bad1fe0a2a1d100a0e82e10100a013e800d1e0a001e193a0e90a2e92e21e11e2922e91e22a112a2a4a2a2a4e12a2a1e10a40a0a10e40a41144a0a0e1419fe19fe440a0a41141414140e14140e10e513e58e4a90e5119fe553afe550e1221e4a19fe19fe0a4a0e0a4a1e24a4a22e2a1e4a0a0a4a1e2a2e4a2a,0x3332f332f311e31e1ca05fe05fe3110eaa331caca110b6fe2ababa2aba2abaecec1eaa7e3caaaaa0e31339e7fec8d2f7cefaa3c6feca305fe05fecaca22ba0e2baba7cdf0a7ccf0a0a222a2ababa1e2a32cf32cf9ebf7cbf598f21b62639a9a029ad1a994f0eda527f49b2aa9e9f0e56a6a5a66a6a5d9e9f110e6a5993f97ef3e0b6a0a1e28cf61a61a0ad61a992f7caf00b09a2040dfe98df0dfedada526f1e40dfe0dfe331a222e43eaea22336eabea49299a6e7a999a91b9a990e01e97c9f00b02009e8f7c8f597f2600b09a20d0dfe991f0eda525f1a29bba7c7f2a1180b9a9a2a8d860e0dfe20b60dfe7a7acaca7a7aca2e7a97ff7a0e11eca1e2ba21bfe7a229d1f5e2b7a29c7ffc20e26cf2e22a2ababa26cf26cf042b0cc2a0cc2a17feda8a3ada2ddd2d17fe8a3a8a3a3a217fe717fe17fe3717fe3a3a2e717fe717fe717fe17fe70e24e717fe7e21e8a960f931f90df8cff5e201ee139fbe8ad6e8a17fe8a4fb21a42fbfb9def0efb384ffbfbaa7efb81a1efb8afb8dfbdfb773e22af8fb0e17fe8a448a724d0e217fe17feda1e20a29ddfda232e2a3fed0e2c2f24eba16afe0a2d6afe22e17c3f0e6afe0a1594f12de12fe2212fe10e6afe0a2dd2d11d1e12fe22caca6afe0acaca9caf0a2e23e11eca4e2babacaca1e28e0a7c2f1e0a1e21e2ade12fe1e0a1e21e2adddd1e12fe1e0a3e2ba2a9d3fbaba9d2f7c,0x6fa05fecfe0eaa0e2ecfe29ddfa03f0e27a0e2d2e2b7a7a2321c1c221c1c1e231bf2d1a04f31bf0e3a02f4bd12e4b1d1caca10e3eccaeca01f1ec4bd112a0eba22caca2e4b121d2e1dca112fe12feca112a2aa00f9f9f9f7f2a9fef50a2c4f9f6f2a9f8f9fdf337d5f00fe33d38c3cbcb9f5fcb9fcf3cb337d4f0a2a2a32a9f7fd0e0a4e3d3d3d7b312fe12fe8c330e2a1010112adbdbca2e00fedbdbec8def7d3f00fe426fcbcb8ccaca31e00fe1edb0ecb9f4f11cbdcacacb3107fe9fafba2a2ababa2a12fe12fed12fe2a2bdada09ada042e2dada52bf1e40e241adada2e422449f3fea41e26eabea4227d2f0a7d0f0a0a221e2ababa2c8f2c8fbabaddddd2c8fbaba7d1fba12a86c86c6c8d89ba99a3e9d0e93e2991b9a990e01e942b2202006a4e50a6a6a4e54531af431af991e540400661baba2e01baba02a014e86b075998fdbc7aa7aa3768fe2e7961fdada8d5faa52af779edfaa7337de68fe373703fe0e70a720e72337372e68fe7dada1eaa330eda39ebf339e8fda8dcf529faa1e68fe13fe0e30a3313fe3368fe68fe48a48a75997f3b48dbfaad33458fedbffe4da4ddad20fe71a20fe996f1a48daffbfbd1eaa8a3eaa9defaa995f1eaa1aaaaa0932f8d9f7eaa20feaa2e276faa22aaaa31c1c0eaadada6ffe45feaa0e2cff31e20e3cffe1e3dada31c1c33da331c1c0eda0e3daa33dadaccfe7cffaa599f,0xca1c1c1eaa3ca0e3daa0e3a04f31c7e3937f8e5f7d8faa359df1359ef30e069f3caca3069f2c9fd4aa00f4a4a2d8f2d8f4a4a8e4f1e4a34a4a50fe2e4a2c9f2c9f4a00fe4a59df4a34a34a05fe7e4a331e13c5f111cfeaa11daa111c311d311945f30e1084fca130dfd150fe0e1442f0e1d30df111cfe00fe11d1313105fe118e3f1e134e4aca13312e31e1caca11eaa3e30e129feca199cf9f2f99bffb1a442a08f0efb99af6efbd77311ffbaa4efb81a1a88fbdfb311f88fb999f72d8a448a42d20a297fedecfe2e2a07f2a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 := dS 774 [0x13c4e0084619fd32008471320fc4e2d713200894d47d4e13200847cb13204e2d7132ff3f0084713200847ee718de3200847132008ef3f471320084df3f71683f320084700e1320084713200849d4711d132028d471a1e3200847ead132008471320084f7d77de13200847135ee20084713200844ee71324c3f0084711d38132047381320fc4738cb132047381320d20471320089c471320084f0d7132cc0084789320084612e132008471320088ad4758e13200847b3d1a9320471a93204f6d79c3f1a9320471a93237d04743d1a9320471a93204e2d7fed1a9320471a932028d47b3d132008471320084f6d713237d008474813e5d05474813990547481dc320540843d48132008408481320084e2d08cb481300847481320d00847384813200840848132008d3d408481a9320474813e3d05474848d320547ba132f9547132f9084611e2f32054748132f908471eb32054c9081eb32008471320a03f547481eb320084081eb320f9540813e1eb205474813201fe474813254e547485d3f320547481353d20084082fd4813204702e48132054081353d20f954084c153d205474801d320547ba583205475832054c975832008467b2f5832054771d58320547583201b3f54738d58320547bfe5832054731e583205475837fe20547c0e58320547485832054c9084858320084771d4858320540838d48583054764d58320547,0x140d200846140d3200847184e2008460ad13008460ad13200847]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 2580 2508 [0xef118edf1e4a0e59910b2e1a0ef4a13a3a911a35fd0e145a12b2f8ecf1a9a0df9d0a23201a2dfc261b366362e33e10b1d1e13312e31e1caca118443e32e105feca116b80e1310e1c1e1caca2e4b1ec1cb331e11eca1dbdb1e221f0eca3e1cec3ececdecdb1ececdec8e0f7ddf221fcaeccadbdaadaa0e1cdb1cfe1c1c3db3db3db3dbdb99df0e1cdb963f93af933f90ff8ebf8dffaa52ffdddaa0e1cdbdb33db083f083f28fedbaaddaadba28f0e1cdbdb33dba22fa20fa1cfa16fdbdb1e11eca111cfe00fe11d00fe2edb1052fcb1e1caca1caca8cfe8cfed8cfe1c7b7b939f8eaf7dcf8cfe5a1f1c069f93caca0e31ecec10e8cfe00fecaca329fcbd3d3dcbd1159ff333e0bfeca00fe1c1cca1c3caca05fe5e4a3eca3ca3ca33ececaa0e3ec8e9f7dbfaa33b8f0e3ca33052fec1eaa4e3d11305fe30bfed1e4a17e0bfeca3cadca05fe334a4aca112a6fd118e8f5e4a11d0e150fe0e12a6f2a6f11d2a6f1131d105fe331e4a10bfedca05fe0ecad0ecad0bfecaca1cfe00fecacaddcaca1c3cacad3caca05fe05fe4e11eca0e1ca2c7fd4a4a8e7f8e4a12c7f2c7f4a00fe4a59ff4a34a34a05fecaca113ddb9aa3a05f2eaa331c33938f8e6f52efaaa14f33083fdb1eaa31c0e3a13f2e3a12f3a0ff328fe28fe3d7b3caca9329f3337f331e4a3caca0eaa334a1eca0e305fe305fe1e310e31e11eca11eaa1e32e1310fca1,0xfea32f1fffa15f2e1fffba7def18cc89a28a31f832bf8a48aeaa30fea22ff238a2244b32a44fda9e6fea8a5eaa2ffeaaadaa393ef8f5fa43faa0e2bff373377337a3cf1e37dada7231c1e32bff0e33a37aaaadada1eaa1caaaa93df8f4fa42faa0e2d0f222eaaa3bf3eaadddc8f3faa8a448a57a2ef28fe69fe23d28fe34d4dd49fe49fe322faf8f2fdeaea35eaa2dfeaa08f2eaa2f7faaaa93cf8f1faaaa0e49feaa1e257ffbaa8a0eaaa3af2eaaa38f8aa3b3b1a3eaaa2cf257faa9afe9afe8aaaa332211221e11eca0e1661222e13312e31e1caca111b993e32e105feca116b90e17a1e17a7a110e97a10e7a6b4e7a0e17aa7aa227303fe0e703fe363fea07f2cffe32d323d240fe32331c22965f934f912f8e1faa531f77daa3773233207ee63fe3300331221e05e34e86b0aa3a06f2eaa331c3393bf8f0f530faa1e63fe2aaaaeaea3233cffe33a37f3a34f3a13f63fe363fe63feea333cfed1010101143cfe99ef3cfe964f0e4d4433241a2e43eaea22336eabea41e11e913e7a999a1e19a990e05e93cfe8effaa08fe23cfea37f3ab1aa12fabd3cfe3cfe101010113313e31a33f1e13312e31e1caca115a99159910b2e1a11fca13a3a9113312e31e1caca111b9911a9910b2e1a10fca129fe29fe9113312e31e1caca11eaa1e310b2e105feca116bca112b2f08fe2a35faa8eefaa1aa34f433a0ffeafe15112bef2b,0xdfdada1adada8ada40eda43a4d6f3e3aaa70eaa7aa73a3a3e710fe0e720eaa2e79acf4e7aa7424473e3aea70e3a4d3a1e16fe3a16feeaa41f79f0f7d0e3a0e79abf0e16fe7966f14fe414fe8f6f43a3a444cef414feeaea414fe414fe405ee3aea43a0eda3adaa3ffda9aafda3b3bdada3b3b6e3a1eda2233da4da1e3b49e3a3e1edf3a1edfa3ef9eef32329a9f1edf5e3b6e3a3373a3a9a8f1e73b3b1a1a0e3a773730e3a220e712ff7723a3a21a721e3a9a7f8a001e8aa50f0e8a4dcf4daf8a0e81fe3e8afbfbaaaafb01a1a08aa50f1e81fe2e8aaaaafbaafb9a6f8a1a01a0e08a8aa50f8ad3e8aa4df4d9f8a2e19cf8afbaafbfb8a1efb81efb8fbfb7aa37dfaaaafbaafbaa2efb0e8fbaafb0eaa88fbaadaad8a80feaaaa1e8aa0cf0eaa4e8a1aaaaa0e08ad2eaa0e8a4d8f8a6e12af8a9a5f0e8adada8a8a2e3a1e8a4fbaaaa3e43a3a8848a8a3a8ad3aaa3a3ad3afb9a4f8a1e47744a48f4774a46f5e3a5eaa3e3aaa4aa48a48a3e43a3a8844d4d80fe2eaa8a1e4774a47f4477248e3a48a8aa48f0e8a9a3f8a444dcf8a4daf1e8a0e81fe3e8a44d1a1a772233241a1a41e81fe0eda3e8ada6e8a32328ad9a2f8a1a41a0e44d9f3e19cf8a8ad8a33da3d8a431e8a20a331e8aa0af0e38a0e30e8a444d8f12af2420e47e12af221122a1e1ca2e2987f2a0e11e20eba2e2ba8e2f7dff0a1fff4e0a1e2babaa39fbbbb71,0xa0e59b5f1e51a55458a1e284f758a4e7970f0e48a4477ddada443a9e76eabea45e3a3e23a4e23a0e244aa41aaa3aaa4e3a25e3a3e23a8e21aaaaa0e43aaa2e3a242e23a1e40e24ddada2e48a444e245e3aea41e73ada3da9a1fda96ffda3aa4af7e3a1a77228a8a241a1a44e3aa5ff0e3aa5ff2e3a2e204f1a3a204f338a28a23a3a9a0f204f96ef919f1a41a43aa49fae3ad4eaa8a3aa5df4e3a0e8a28ad48a8a43a3ad442ffffbfb99ff2fff4918f3a1e4eaea33ddada2e48a448aeaea228a8a49e3aea40e8a2e2940f8fdfa56f8a252f4e8a1e2affe2d1e2441a1a41e252f5e8a10bfda4e8adada3e2da2e29b4f1e21adada4da8fcfa55f8a2e25cf242e296cf0e48a4420eabddada443a2e422442cfeea41e21eabeaea41e8aaaaa9b3f6e8a44affeea422332e41e8a7eabea4be8aaaabab2aada9b2f8aceab0e8aabdaabd2eab0a8aab8a8a1a0eab38a1a1adeab8a8a9b1f8a96af8faf3a8aa54f3a8a3aaaaa8a1e3a2e8a78ad8a73fe08a3b3b1a8a8a2e3a8a3a5e8a7d8a9b0f8a969f8f9f8a8a01a0e8a3e3adada8a3a8a3a8a3aa52f1e3aa43f2e7968f8f8f3a3a78a78aeb7720fe20fe3e78a78a1e3a7a53f347f1e78a7a51f3a2e7a42f79aff1e7d7d2e7eb1e7967f8f7f781a71e3a84e78a0e70e3aa54f0e3ad2e3a2e0efe1a3a0efe7732329aef0efe441a41a43a4d7fae3a0eda0e3a5eda3ada3dada0e7d3a9a,0xd8e8aaaaadaaa9e5f8aaa4a5ef0eaa9bdf0e8aaa974fdada4473fe2e8aaa4d8a4daaaa401ee127f4d127f127fab441e8a49bcf8a974fdada4473fe444e8a4451faaaa41a3a3a443a2e423442cfeea422335eab44dabab3a4ea47e8aaaaadada9e4f1e8a1a9bbf0e8a1a01ee3b01ee140f1e3b1e3a73733a2a2f3a973fdada41e3aa4cf3a377401ee3a73731e3a2a2f77d7743742e3a33733e79baf772a2f2a2f773aaa73342e3a778a7ddfe0e3a220e7ddfe0e70e41a745e3a1e23a01ee2972fdada43a3a44a4bf44e2403ee3aea44a64f4304fa62f49b9f304fdada3a1e4eaea1a8a8a2e48a443eaea223345e3aea48a8ad3a8a0e3a2e8a3a3a8aa63f9b8f8a3ad441e3a30a33a8ad1e8a0a34e8a339e3f1e8a9b7f1e31a334a57f8a44ff37e1bcf8a48a8a9b6f8a971f0e48a3eab3a41a443a2e43eaea22331eabeaea48a8a0e72277a44f3e7d3a3a78a0e78a7affeaffe771e48a773e8a02ee78a741a73e222fea78a8a9e53a3e5d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 := dS 413 [0x88e1320547ba88e1320540864d13e5d0547ba48d32054714c2f3205477cd13e3d0547ba1320eee47132b13f0547c82f198d20547ba13205a2f47b92fba132047ba203f13205408b0d1892f20547ba22d3205472a1ccd30547792f2a1305472a130de0547b9d2a130547792f2a13054c908b9d2a13054c9081ccd32054713990a3d4663d13990547139901e054713990a3d4c9763d1399054c908139901e054c9081320a3d4663d13205472a139905471320a3d4c9763d132054c9082a04d1305472a04d1320540804d1399054704d1399205408132027e4c97132c52f054c908004f1dc32054081326bd05471dc326bd054082a1dc305472a1dc32054081dc39905471dc3992054081326bd054c9081322ae00847150e320084711d43d132047132a52f00847]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1779) (nx := stop_x_6) (dH stop_P_7 2668 969 [0xa70f97a2e92a79fa77fa6ffbafe1b1b4ffe61bbb6bb75fe61b62fcbba6ef1e3a2e20e3a991e2a3a6e2a977f26fe26fe43a3a0e0a429940e2a403ee3a9422976f0e02a2e81baba003a000a0a000e202e2a2e86b6b07a220e7a0eba7a1bfe0e7aa7af5e2b7a7aa79ffc7a0e20af0e27a2a8e7abb7a4ffe1e20af224e92e2d93e292a76f99497a2e92d2a75f004fe1b1b061b232fe32febafc7e7f90efc7a7a2d6f2d6f0ebafc1bfe7afcfca74f9fc7a37a7a37a7a2d6f99fc0e7a37a32b7a2b2337a7a9a9a029a48fe48fe345fdbabb7e6f90ebb9bbdbb2e5f2e5fba22bb0a0abbbba73f9bbbb299bb2abbbafe0ebb2e5f99bb5ad2bd9a0a52abba72f2a2a9a04fe2a555e910e9d2b2b99d959a99491b1e932a304fe3d2b02accba3aaaa7b27b9a3eaa7b7b9aaa0e7b7e2faa2a7b7b0e01e7bdfa7e5f2a001e7cbaba7e4f67e1f327f327f7a7a1eba7a667a37a7a37a7a3e234f0e7a37a32b2330e7a09a20ba0e46fe2d4fdbaba7e3f67e0f2d4f2d4f66dd1eba0a660a26622a4ffe75fe2ababa3e223f042b0cc2a4ffea6df2a2a0cc2a323cc623daa70eaa7aa3e7226f0e720eaa0e79c0f4e7aa741a73e3aea7a6cf4432ef9bff32ef975f43a1e40e748a41a2e48a443eaea223347e3aea48a8a9bef8a3a1e8a3aaaaad3a3a0e8aa6bf40e8a3a8aa65f3a8a8a33da40a1e8a1a0a331e8ada38a8a332e8aa58f8a1a41a45e1def,0x22002a01baba2e00e200e2a1e86b6b0dada09ada0221122110e91e21a82f21e12e9119917e7a1e11e917a7a00e7a12a2a9e7a4e86b03e217a97a12e2d7a212e9111e913e910e21e11e91332e4a44a0334a4a9a34a4a0e300de4a6611e61a81f0e12e9119917e7a1e11e91161e19913e2b1e11e90e611e610eda2da2660e1661d2e12e9119917e7a1e1998817a7a97cf904f2b7ad9febaba5e7a337a1e239ffc2e7a239f239f330efc0e33d6f1c1c31bfe7a33d9331c0e3d0e37a7b7b990e30e7ababa7a7a445f43ff7a7ad0e7a1bfe3e7afc903f1efc1e29ef7a7a0efc7a337ecfaa3fcfc7b7b3412fbaba37a992e37a7b7b990e3bb3daf1b6da64ffe429f7a7a97bf001e7a02ababa2e02a012a2a00eba5e86b01e0a5e24e0a3e2a97af26fe26fe902f0a7eaf1e0a1e21e2a05ee116f222a2a979f901f7ebf0a2abbbb2a228f228ffbfebaba71fe0a7eaf0ad1e0a1e2bbbb2a2a1e228f22bbbabb3d4fbbd0abb0e0abbbbd2bb0e2bb2a2abb2abb900f3ebb2a2a1e28af224e92e2a7af9292a78f99]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 := ((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ stop_d_7_15))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_8 stop_l_7_9) (LevelN_append stop_l_7_10 stop_l_7_11)) (LevelN_append (LevelN_append stop_l_7_12 stop_l_7_13) (LevelN_append stop_l_7_14 stop_l_7_15))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1490 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[0,1,2,3,6,12,11,10,13,5,9,15,16,21,17,8],[4,26,14,18,32,19,24,30,34,43,40,22,20,37,41,33],[46,31,36,27,54,38,28,79,51,7,58,77,23,71,60,94],[103,50,88,95,55,151,203,39,92,177,45,70,239,78,25,53],[141,196,96,189,117,232,136,267,249,268,109,52,120,323,100,82],[245,56,101,66,256,61,244,297,63,102,289,89,207,110,129,74],[321,1070,351,403,2095,341,429,349,212,104,322,216,132,73,134,2181],[311,440,215,399,176,1075,414,47,364,405,128,353,116,339,303,105],[159,332,139,178,371,122,114,462,186,490,121,108,385,461,326,106],[235,378,292,137,1894,195,350,242,448,377,1700,474,1656,160,1735,161],[464,369,1686,118,502,317,1699,1183,138,1698,340,91,1984,83,1790,973],[544,126,387,125,988,916,1789,302,210,62,163,1788,358,1893,2044,1206],[1933,90,1787,146,1684,87,2088,2219,1441,107,1868,142,1608,362,421,85],[498,130,1467,1352,615,1333,562,271,646,1110,1089,266,508,1090,336,1091],[1088,1799,411,460,396,931,393,655,119,1109,193,86,218,1346,310,1662],[410,530,629,124,520,1668,416,1084,619,1671,930,1340,1087,1350,220,482],[2111,1069,198,372,382,131,938,1074,1326,617,401,1327,158,205,84,515],[390,603,1664,230,624,574,174,492,1353,556,1373,1334,1136,1335,1336,386],[406,1337,2124,1338,275,1566,2372,2110,2096,417,1339,1354,1330,561,472,93],[345,951,926,1341,1081,1049,1085,1417,1392,182]]
def stop_d_8_0 := dS 812 [0x40813205490d77813205490d08b0d1320547b0d7813205408381320463878132047134b2054778134b20540831d78132054081327b0547781327b0540855d781320540876e1320547132075d547db1320464813201a54080913201a540813201a5428081369201a540871e132054713ded2054716201a547ba92d1320540892d132054c90892d132008474892d1320540892d1320542808138b2056138b2054713205a5d6132054a5d7132019d461320a7e547ba491320540849132054c9084913200847494813205408094913205408491320542808491369205408184913205408491320a85408d84913205408491632054087491320477849132054084992d120547132fa054749132fa05408a8d1320547a8d49132054081320543c7491320543c084c13205474c491320540831d132054731d4913205408132051d54749132051d5408ba132b805408132b8054c908132b800847e8d1320547132f2d054762d1320460c1325460c132054748132b80540809132b805408132b8054280813692b80540818132b805408132b80a85408ba18a320540818a32054c90818a32008474818a320540818a320542808d818a320540818a63205408718a320477818a320540818a2b80547c0d1320547c0d18a3205408e52f132054713205423d718a3205423d08114d32054755d13205471320c3d5474918a205474918a3205408,0x781320fb540856d132054756d7813205]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1490) (nx := stop_x_7) (dH stop_P_8 912 5005 [0x29b5a9b5ad5ad2e5a1e7d3e75a7bfe1e73b0f3abfccfe23a6f3a4fc0fe2da5af8fe2398f5ada2775a4c7bfe208ee5bfe2d2d5a5af7fe2d5a2d5a2d5a2e56fe24c20e56fe1e6a21e170e21221e123aff23a5f2e2bbbb22397f1e17e6a2d2d22d0e2622124422d11e242202fe22bb2240e6a4cfe4cfe21e67e1de79e47be4d72e41e23af1e61e11e75e40e0efe001d00efe0efe1d0efe10443acf400e0efe1e140d00d00d1e0efe0d010393f006ee69fe4403e0efedb01139cf0dd1044cc05d70cc07070db04e69fe0114422d60e400e4abfe3e61e10e4393f43e69fe0e22a2a21e11e4277254abfe1e69fe1e67e1be41e56d1e61e11e403ee118f54e65e13e40ffe44118f0e400fe0e40e18e70fe6d2e511e5170fe61d70fe18c2e512e52e62e17a0e57a7a5c1e57ad57ad0e70fe67ad7a17a392f7a0cee07ff3e63e13e47a27a0e2d60e47a0efeabfe4d6e61e10e4392f45e07ff1c41e67e1be40e026d1e61e11e40efe44ecec1e4d61e4bb11e4d14e4ec4405ee3afe44d43afe400fe400fe0e41e67e19e44b24b26d1e61e11e405ee7efed0e455e61e12e428fe447efe0e400fe0e40e78fe6d0e150e12e78fe3e1d1178fe60fee16bd6bd6d0e78fe61102fe171e1d4e110ee08ff2a22a210ee120e7be7dfe1e10e6a2d2d2e20e123e71e6a21172722d22662772721e742d2d1e21e12747e6a2d2d2e20e12746a6a4cfe4cfe2,0x4e33e00e34e0a01eba1e30fc00700700db007a0d00770e0d0a023af23af0a0011fa5fadfad6fa0e6fafad1fa0e1fa0a2e611fa43efa441e272f7a1e61e14dfa0e4fa0a0a4272f0a0a0e41eba3e37a7b7b57b7a7a7b7b6c0e7b557b7bdd7b7bdba7b7b5cba7b7bd37b7b3b32e7b0baba330e7b0e7a7b7bd7b4e7a0e7b7a5e7b112e0ad60a0e60a0ad10a0e11e0a1140a40a40cfe644d62e14d0a444e0a4be0a433d633d3d3d630e633d0e3eb3343e340e4b34433441e297f340a434343434eb2e30a0a430a0a4313131312e3d3d3d1a334efe630e102fe16b6b331e1d332e15e316b6b0e1332e133117e7b3113e9b1e800558e80dfe84e2dfe118e8277848839cf88d884882dfe4cfe4cfe8114e82e1d83e10b8829b80e10bd81e158a1e13b4f55107fe8a8a1bb0e139bf2e107fe15e1dbf8a12ad2ad1e16de1ca2aca2acaf7fe2acad2a6e1ca13b3f0e13a8f0e19a0e19be14c110aee0c7f192e14475fe1143caf3c6f3c1f60e4000e453e61e10e4342e1ffe0e422a2a21e1475fe2772d4dd1ffed2e1ffe3e63e175fe4d2e17a27a23c9f3c5f3c0f60e47add43acf0e41c3e61e10e4345e1a4f1c422add74e2723b2f020e53e23a239af277e6a272e218824422dd1e2422522cc2240e6a4cfe4cfe222add22723bff2e27220e72e218824422dd1e23b1f0223a7f53e2cb2399f270e2db224225c2244e6a22d6a6a4cfe3e6a,0xb4b0eeb11d114bd4bd4bd0e44fe8b1e11eeb1d0eeb1179fe4b10dee79fed3d1eba0e3dba6e3dba11eb22334b333e79fed3d38b8a8a310e3d33eb1e31379fe8a8a30300e3c2e0407fc5fe00ec5fe003faf1a00bb1000dfe3e014e0a000ec5fe00b0d007007003f6f004335e0a0110e27df60e02e3c0e0b51a1e0bdd0b0b50b40cf0b406f1a0b0b07fe07fe0b0b3f9f1a0b0bbb10bdd313dd10b07fe7e0b10b5e1f0fdbadba0e3c10cfe3c3ccaca40ef0eca40bf0eca3f5f91ecad9a1eca3f8f3cca1e3c1ca33131313113e0f0e3c1ca4c05eeca1caca04ee11ffca13311eca5e5cffeac3adcffe3a3f3f2e50ecffeac3a3dff3dbf3a03ee705ee102f0e5fc0e590e510e5d0e540e5fc0e52e70e5102f0e500fe0e50e5b0026fed05efe5b26fed5efe26fe0e72e5efe5b6c026fe26fe3f6f0dd26fe03f2f03edf3e9f3e8f00e5efe5b26fe3def3daf26fedb043edf6cd400bee709ee0d6f1e7d4afed4afe3f1f3ecf3e7f3e4f4afe3ddf3d9f4afe9e79e185f1e7d9d94afe3f5f9dd90cfe90cfe92e72e91e14fe3f0f3ebf3e6f3e3f1e14febe7de71fedddd14fed1e14fe3cdd7afe1e71e71fe1e14fed3c3c4ad3c3c4a14fe14fe0e3c1ad14fe0e3c331311e14fe3c4a7afe1a3d8f3c3c4a05ee707ee71fed4a51a54ad1a02fe1ad14fed3e14fe1a771a44a02fe1a3c4a41a4e71a4e71fe1a330d0e0d0e0dba008cba00d300ea3,0xe427f0add10fe0ad0a462fdd0a0ebc5b10fedd10fe70a4d7d40a0ad0a0ad0a0ad0ebc5b0ad0a10fe70aec0a70a40a0a87fe0a391f0bee87fe1e0abcd221ebcdbcdbc10fe41ffd0e3747422dbc7272d00396f5e87fe453f452f2a5fefafe020ebc5b10fe42cf41bf10fe21fea5fe21fe00391f396f1e87fe5e50e94fed94fe21e50e94fe21e30e522d0e94fe27a27a27a27a202ee12bf20e55c55295521552d552fc555c5212bf55200fe552332232e6add2552e23e33e6a221fe1e21e32d32d2e6a2db22553a4e16fe2eacd1e53a12e3a16feac3ad16fe3a7553afafa45d2e50e16feac3add3afa553afafa0ffe0e53afad5fad0e16feacfadfa3afa21fefa390f0dee21fe221e16fed341ef316fed34fa433fa2fa0e2d16fedfafa395f5e21febca5febcd53a2438f437f20e16feac3a42bf41af3afafa390f395f1e21fe0edb003d3db23ddb232fed30dbdb321e30e022d0edb23202033204ee32fe2bcfafe0cc29292cc21327fe2d3126cd3ccd2d32fed5e32fe2332232e6ad022dd1e23e33e6a2bc1e21e32d32d22d6a27dfe7dfe6a225220e02fe25eeb833131e811d0eeb16b26b22d0e02fe21881126b206ee91fe2dd525dd22e02fe262ebfbfe83cd81124e91fe21e32214e6ad2d2e2eb12fbfe1e33e6a2d2d1e2332d3212e6a21220e44fe8bd8b5358bd34e44fe8b4eeb1d44feebeb1fbfeeb331310e44fe1ebeb114,0xdf52eba2e30047b7b1b1b3707532737db0211d2e1481f64fafa4dbfe4462f55a6fe1e61e1fafa441edbfe346a2a2a1e10e46a774dbfe6a6a43e1fd0e41eba7e3491f0e373733450f3248cf488f480fba37a5e7b733533533db33466f465f3551c2eba4e347b7b1c1c31144d114344c644d62e10e447ff6400442743e1c2f05501e61e1003eaf4d441e1c2f33d634330e447ef6473f3440e34464f344cf368a8a333bfe0e33c1e344367f8a8a3343434342e343434343c3431313133e14e347dfba0e1332e17e7b463f344bf368a8a313302fe337331e10e3424f2e347b7b8a8a322add70e20e74e6a460f020e53e23a2423f273e6a272e232d2d422451f34e6a2db22522ec2250e22add227247cf2e2770e272e232d2d422436f36e6a22d6a6a7dfe6a6a245ff02244af53e2cb2422f270e24225220ffe22db2e6a2d20fed20fedddd20fedd20fe1e7d7e77bfe2be11ef0e6a245ef458faffe2449f445fc2fe220fe20fecdfe2421f41cf20fe20e756fe7bfe24e11ef2d2d220fee2fe2dd2dd2dd24c4c1e6a24c256fe20e4c2ebebdeb70e230e274e6a45df2448f2e2bbbb22420f1a2273e6a2d2d22d0e202fe2272d422428f34e6a2bb22422bb2202fe221e65e1639e41e23df1e611b1fe30aee4457f3444f30e62e3777b7bb1feb1fe33b5f4d40e5b0a0a10fed0abc5b10fedbc10fedbfafe0a2ebc0adbcd5bec0a10fe10f,0x108f0e192e14401141e042e0a85fe0e04aaf0e08c6004a6f62e1443e0a3e600e1042e0d0a023df23df0a003ccf003e63e10e02e6115e7a47a441e258f3d1fd44b5f4b2f4551c445c6444a5f62e1447a7a4258f1c1c429fe61d29fe1e61e140e29fe61dd1485fe4b5f401ee7ae73fed1e73fe1e72e29fe5b60d011dd1029fe5b1d29fe1d044d4b2f2e61e140e78c5b9095b8c0114a4f0dd10448c05d400dee704ee73fe0dd4e73fe01e73efe556d5513efe61d3efe14aaf551e61e1401ee7ce071f44e76e3efe1e51c66d1e51c11d1e51c113efe61d3efe18c1e51c44d1e51c2e61e140dee709ee071f1c41e79696d1d1d694a3f91d4d66991e1401ee7be177f941e71a61a6d0e150e14c61e1d914ee1440bee701ee13af4e141e7eb36dfe0eeb484f0dfe10011eaafe03a3a08b1a1a8b3a1a1a3a00111eaafe3322a2a07fe07fe6dfe433427721eaafed23a427f41ff0dd3a27fe20110e07fe26dfeebd2eebdd313dd10b20b2483f07fe10b0b13e1b9fddd51a251a41efdd246df55a3fe8b1a1a8b11a1a10b0b111e1b9f2aba2aba0eeb14cebeb313132a2a1148ef0eeb1ca2aca2a2ae2fe2a2ad2a12aca111eca12a06ee0acf2a46cf45cf9ffe2a44ef446fa0fe2a9a2a92a92a9a2a2eeb2a425feb41df312a0eca112a4e0acf2a33493f2e348df489f482fba301e7b41eba4e3435f230e732d7b37dfe7dfe7b33467f03344,0xe5752e71e5103f0e500fe0e50e5b00e74e1a7f001eeaacbcb4e8f04e4f4def4ddf00e1a7f5b4d2f04ddd400eaacb0bee79e0bffddde0bff1e71eda4e7f4e3f4dcf4d9f1eda1e74cff6e79e188f1e7d9d92eda9d9d92e72e90d0e0d0e0d21ff008c60eaea0ea01004d5f03004d1f017c7c004cef5e014e0a008b8a8a0d007a007a004d2f0018a8a07a2e0d0a00d3f0d3f8a00fa5fadfad5afafa66fa11fa106e1fa4cdf3efa111e255f7a18b8a8a1dfa1e178a7e1dfa10e711255f8a8a0e11e1abf0e7a531e7add7a7a557a7add7a7ad1abf7a7a5c67a3e3b7a3b0e010137a7a13b3b2e7add0e7a4ccf4cbf4e7a17a5e1eef2e0ad5a0a0a660a110a10e0a14d4f0a5e10a16bfe8b11d8a11d0a1e178a1e1bb0e1d1e16e0a1ae0a8a19b89b86eeb3d313d131311eeb3303ee705ee0b3fd85358d3689398632eeb3137e734e0b3f31e67e1dae144d0e455e65e10e410ee704ee122f400fe0e41e70e63fe005770e0d63fe3e77eaa7aaaad0ddd01e63fe1e71eaa7700e63fe07d01eaa10d0d007ee24fe0d24fe24fe0a01100e10011e0a14baf0114acf0110dfe8b114a9f1a4e13e0a0e165a5a0100e15e0a00e14a4f00d002e14e82e1d83e13e0b10b111e266fd81e158a1e14b9f4b8f10e51107fe8b114a8f8a4e10b0b1266f8a8a1fbdfbd1e16de17eca2e1ca2e105ee108f4bef4b7f1e14aef4abf1e1d9a1e14a3f9ae10eca11,0xf4a4f8f4a4a1eb9fe0ebafe25eaa8208d6e80e022d0ebafe2aa882820204ee65fe20bfeb3fe062929262aad84827fe2d842abd2d65fed5e65fe21e8d22882e6ad022dd22524f0e2bafe4e83e6a24a2e2d2e82ab22d6a2090f090f6a225221edadddddad1edadcadcadd1edacae2fecaf7fe01ee55fed9d9daddad9d930feddd0e55fe991edadfbdfbfbd0edafbdca2cad2da0ecadada2fb2ca2be55fe0e6a2d4ad2d4ad2cacafb511ffb50df24fbffb4f7f2dada24e55fe2d2d2ddad1efb230fe30fed2d0e55fe6a20e12fe21e67e1d6e63e144d0e450e44c61e4d61e4bb0e473e44ad4ad6d1e61e1446ff3e4bb470e40bee09af88d0e8d1e8d8d812fe0e8d1e870e83c0e84a4ad8e4a81e09af6a4a4a84a88d0e861e850cf0e84883c2e4a84a2e8d0e214e6ad2d22d0e202fe0e1a2d12c7fe84e6a2d2d2e2420f1a24a212e6a24220e1afe85e3c81d4a5854ad81afe4ad1afed3e1afe811773fbf2e3c1d313d11e1afe313c3cd1e3c1c7fe02fe34ad4ad4ad0e1afe80e4a2e174abb4a1428f34a3b6f10dee0a6f0e4a84a88d881afe1afe0e870e8bb88d0e8d3e84ad8e4a884a84a4a84a84a88d881afe1afe1e840e8c7fe884f6f81e4a84a81e1d0e214e6ad2d22d0e2622121122d13e6a2d2d2e2397f0e12eb2e6a202fe221e58eab3a4e9f2e50e2cbfac0eab3a772e5ce705ee103f0e513fe0e590e510e513fe0e540e5d0,0x24a0bfe0bfe4a4ad0bfe8e4a1d4ad0e4add0e4a71e4a13e4a3e97fe558f557f4a4ab3fe5b4a4a527f0bfe4a0bfe0bfe5b4a52e4a50ff4a4f9f4a4a1e97fe0e525eabdafe20e56e82e522d0edafe20b20b20b20b202ee126f20e513fe552955213fe55d40e52dd0e52aa52126f55200fe5521e8d22882e6add2550e2526f0e2dafe4e83e6a24a2e2d82d822d822aa2e6a2aa2255acd56e22fe2eac01ee01fe22fe4ad1e54a42e50e22feac0e01fe4a571e54abb5bb4e5d54ad0e22feac2e4a471f4a3b8f0beeb9fe22d4a3e22fe5e4ad4a4a1d4a71e4abb1e4add4e4a3eb9fe0bfe0e4a5ac4a541f540f4a4a525f22fe4a22fe22feac1e4a50e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 803 [0x88132054c9088813200847488813205408098813205408881320542808881369205408188813205408881320a854081320f1d46132007d5471e4e32054713272d0547d8ba13205408d813200847d848132057d84813205408d813205287d81369205408d81813205408d81320a85408d888120547132029d547d8132029d540813fcd20547d813fcd20540813254d0547d813254d0540812d13204616d1320547ba1320546b0813200846b75cd132054713f93f20547481320546b08136920546b08181320546b081320a8546b08ba1632054081632054c908163200847481632057481632054080916320540816320528716320542808163692054081816320540816320a854081620546b7b0d16320540813205a547163205a54083a13205473a1632054084c16320540813259054716325905408114d63205408d81620547d8163205408983205469863205477ba132047713204c9774813204709713204771320428771369204771813204771320a84778812046d87132047716204671632047713209a4741d71320477132046a77bd713204738713204713206846713206847713ab204700d71320477132ea04742d713204778481320540809781320540878132054280878136920540878181325477888120547d87813205408781620547781632054087781320471320fb547]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1490) (nx := stop_x_7) (dH stop_P_8 1379 6310 [0x88d88d881e181d4f1b1b81a81a8dd1dd881a1a1588f4b585f4b57df576f8571f0eddfe81473f4b101ee104fd1d1e1a1bbbb1dd717d4b12e104f1560f1a54df1a1ae7feddfe52af1eddfe1a516f13bfe1a503f4fdf81e10e8a1a713bfe1a77afe71a10e43fea1fe5e0c43fe4adddd0e43fea1fe4ad0e0c4a01ee0ecfaa5e701fe9e74a4a5559f54a543f4ae4fe43fe529f1e43fea1fe774a4a510f4a4faf3e0ecf701fe7ababdddab70e20e74e6a565f020e50e2e3fe0e2fc227251af2502f3e6a272e2bbbb22556f1a2112d2aa2e6a2aa22522bb225220e47fe26eaa2dddddd0e47fe2aad1eaa0e71e20eaa2daabb2d2d203eec8fe2d0ec8fe255ff55ef52554cf54bf22e1fe47fe528f1e47fe277aa512f24fcf2bb252aaaabb222ec8fe2aaaadddaa7722722fefe2247fe47fe21e7aa22727272e2aaaa2253ffaa2112d7e6a22d6a6a090f6a6a2564f022551f50e29bfe0e2db22aa2519f2501f20eaa225221eaa2e6a21edad9bd9bdad1eda1e7d2e7dada1e729e12df6a9b0e6a2563f4ae0fe2550f4adefe277da518f9bcdfe2500f9bf8fe2dada24e12df2d2d20eda2521fdad2e9b212fe12fe1e6a212fe12fe4c23eda920e5b0aaab3fe0a2e0bfe0ad0bfed0bfe0bfe0a7e0c0bfe4a70a14a74a10a0add0a0e0bfe5b509f0a1ddd10a0e0c4a0ad0a0ad0a0ad0e0bfe5b70abb0a70a12e4a0a472f0a3b9f09ee97fe1e0a,0xa9b2b5a5a477f476f2b3bbf5a75a0cfe2b0cfe2b0cfe5a02ee133f2e023f2b5a2b5a5ad5ad5a5a5d2f95a98fe5a95a98fe0cfe5a0e60e95a1a5a1a5ad5ad2e5ad2cfe22cfed22cfe22cfe22cfe22cfe203ee92d1e92d92d2e924c4e92d992d992da992d9920cfe9956fe56fe9e929b5a9b5ad2bd5ad2bd5ada5addd5ad5adadad5ad5ad2e5a995ad2bd2bdd5a9b2b5ab4fe5a2e0cfe5a5a475f474f2b3baf5a07eefffe2bd5ad2b5a5ad5ad5a5a98feb4fe5ad5a95a5b5f95a0cfe0cfe2b2efffe5a1a5a1a5ad6d5a5a1a1a6d52fe252fed252fe252fe26252fe207ee92d2e92d9962e92d992d992dada0e92dd0e92b4fe994c4c92d1e925bfe4e92eaea5a7f18efe1ea595f0eea58cf587f583f582f578f573f58fe10011e93fe110e58fe20eea1ad1ad3b3b8efe24a4a2d93fed2e93fe055058fef9fe58fe52cf1e58fe0051df1517f3505f34fef0e11e93fe509f04add2dd4a27fe0211d0e1594f1e158bf581f9b81181dffe156af5588c1fe0e861e83e11edffe3b122a2a4e1d21774a12dffe6a6a1d20e14d4a1424111e12fedd5e3b8efeead1599f1593f3b592f3b3b7d7a27add258af586f580f57ff577f572f12fe17a7a13e1a8fdd4a532534add2569f55f1fe12fef0fe12fe52bf1e12fe7a7a1330e11e1a8f1e8d0e80afe88ea812fe0e8d6e8fdfe57ef9b8110e82784e1d4f81b5588e9fe0e861e810e8504f8811,0xddd5e1f2b23fedd23fe08fe2bd02bddd02e08fe2b72b0e08fe2b2b56ff2b23fe2b47bf2b3bef07ee0b9f633f99ebfe2b99ebfeeafe2b2b611f95ecf2b92b92b908fe08fe2b2e0b9f91a2c2c5ad2c2c2e5ad39fe239fed239fe239fe239fe239fe2ce92d5e925ebf1e925bff92fc2e92eafe99da992d992d992d99246fe46fe9e920e9dd40fe2b5f7f2b40fe40fed2c2c40fedd5e4f2b5ccf2bddd2c2cd40fedd40fe08fe624f08fe2b3e0e0f08fe2bd2bd2c2bdddd2b56ef2b40fe2b47af2b3bdf03eeeafe1e023febfe08fe2bd2b9961bf992b610f95eaf2b92b5d4f95bef2b9f6fef6fe2b1e905a1a005ad2e5ad0e046fe00202020202ee92d1e925e9f2e92db4e9208fe99da992d992d992d9920ddf0ddf92d1e925bfe4e921edad5ad5adad1edadca2cad20eda2ca2ca200ee92d992d992da99f2feda0e925daf9925bdf99212fe6e92d992d992da99d992d992319f319f92d1e925bfe4e92dddd1edaf2fedadadddddddd0edaddadad3dfed3dfedd3dfe6bfe6bfe0eda3dfe521f1eda3dfe479f3dfe3bcf03eef5fed1ad5ad1ad5a1eda991ad5ad5ad5a5e0f1a5c7f1ad5adada1addadad2bd2bddda2b6bfe1a0eda2b2b56df1eda2b478f2b5a07eef5fed2bd1ad2bd1a1eda1af2feda9dada91a5d9f2b5d3f1a5bcf2b5b6f1a6bfe6bfe2b4ef5fe1a9b5a9b5ad5ad2e5addd5addd5ada5ad5ad5ada5a995ad2bd2bdd5,0xad0a70ac0fe5a04ee5dfe3e0a5a627f5a5ae9fe5a603f3e5a5e1f5add95addd5a91e65dfe0a0a5a1a5a1a5add6dd6dada5a62fedada666ff4b66bf4b65ef650f5a571f0eda5a647ef4b601ee0e9fddd6ddd6da62fe0eda6dd1e4bf8fe64e0e9f663cf1a626f1a1ae7feda614f1eda1e5a1e60e8a1a5e0f691ad1a96d1ad5ad1ad5a1a5a1a5a62feda1add5add5a1eda5ad0eda5a66ef6b66af6b65df64ff6b5acdfe1a6b1ad5a5a1a1a5a5a47df6b5a0bee0c9f63bf1a625f1ad1a91a5c7f1a91a0eda1a5fefda5f1f2e5a1a0e4efe0e8a1ad33fed33fedddd33fedd33fe9e152f25febe708fe635f624f61cf33fee4fe613f5fdf5f0f33fe5def5d6f5c3f5b8f1e152f70e0f702c2c0d02cd2c0acfeddacfe2e792fe5e7200ee49fe263af02623f2c2acfee3fe25fcf5eff25ddf25c2f2fcfc20e49fe20e7da0e0fe2d0da2d0affe2d0ccfe225fe792fe24e49fe2924c24c292dcbdcbddddddcbddcb0e7cbddcbddddce25fed1e25fe639f638f634f622f621f46fecbe1fe612f5fbf5eefcb5dcf5d5f5c1f5b7f46fe46fe634f0e46fe1e25fe0cbdcbd0ddd0cbddcb0e7092fe0e70cbcbfefe770cb77047cf7703bff0e70cbcbdefe2ddcb2ddc2fe2ddc0fe27d204ee25fe292dd4e25fe2637f02620f61ff2cb9bfe25faf5edf25dbf25c0f2dbdb24c2924c291e6a2990023fed23fe5f9f2b23fe23fedd23fe00dd05cef2bd,0x64fe1ad9bd8fe0d9bbbfe0d07070defe04e0e4f001a62df01eda2e9b1a0e0dfe0e8a1a5f9f091ad1a900eda64feda1ad3edaddd9bbffe1ab5fe1addd9b6baf2c2c2e9b7d0b0be0fe1a0b1adddd674f0b2c2c665f655f1eda9b483f0b9b07ee0f6fd1a91a5f7f1a91a645f2c2c1a1eda2e9b1a0e07fe0e8a1a01efed06b1f6b0f6aff60fe6cfe68fe01efe1efe68df67cf1efe1efe673f066df00664f663f654f00573f01efe0482f03c1f01ee89fe5dfe68fe01efe1efed8fe0dd1efe059fe60fe6cfed07070c2fe0d89fed5e89fe00636f628f01efef9fe616f606f5f5f1efe5e8f5d8f5c5f5baf0e8c1e89fe5cef09ddd909b2c2c5addd6ffe2c8afe5a5a68cf667bf5a6672ffa2cfa662f653f5a9bfa5a6481ffa6deb2fe642f2c2c5a5ac1fe5a605f2e5a1e60eb2fe5a59fe6ffe2cda5abffe6d5ada65dfe8afe6ddddfa67fadfaccfe64eb2fe695a5e4f6d5a966ffe145f2cdd17fe17feb5fe2c17fe17fed2c2c17fe60fe8c6cfeddd2c699f698f697f17fe68bf68af67af679f17fe7d7a7aaffe2c7a2cdddd671f7a66cf2c2c661f660f652f651f17fe572f7a17fe7a480f7a3c0f07ee59fedd92c5ccf2c9d641f2c2c61df17fef0fe615f604f5f4f17fe5e7f5d7f5c4f5b9f0e5c1e59fe0a5a9b5a68fe0a8afe5addd151f0e5a151f5a8cd0ada5abbfe5ad5ada5a145fd5a670f0e0a65ff0a5a9b0a5a5a47ff0a5a75,0xe6a220e6cbad3d36cba3dba37a7a5718f5c37408f2e6c35cba13d3d313d3d3dd1e6cbaba3d3d33fcfedb37a6f4f7a95fe7a64af0e6cba7a575f7a37a7a537a7a5cd7a436f37a3c4f3c3f0bee95fe6cd0e7a59c570df00e6c2cbddcbd0dd06c6cdd227a6f8fd7a658f6c649f6c6c57af4c8f7a27a0e27a7a0e6cba3dd337fea7fe37fedfcfe32705f704f26f4f6f8f6e95fe6d4f6d3f2e95fe22a0d0e02657f2e2002e218824422dd0e23b1f02db0e2d0e2aacb22dd2237fe2d22db4e6a226d2f6a6a3afe6a6a22d6a6a24fe6a6a25e50e57fed57fe2d2e50e57fe23add3a7751e23a2d2d2d201eec4fe26d0f0ec4fe20e51e57fe1e52d2e522ec4fe1e5222a051e702292fe2257fe57fe2002020202702e23a2d2d2d3e6a226d1f6a6a49fe6a6a2702e202020201e6a20e06fe31feddcddc06fe31fedcd06fedcdddd0e06fe31fedcdddc05fe6d1f05fe51fe05fe647f0e06fe31fe05fe574f05fedc05fe485f05fe3c2f0e51fe05fe0e06fe31fedcdddcdddd51fe05fe05fed0e06fe00dcddc06fe6adcd06fe6ad0ddd00e06fe6adcdddc05fe06d0f6ad05fe06a656f06fe646f1e06fe6adc579f6a4c7f06a06a06a05fe05fe02e06fe6a31fe6adcdcd6adddc6addd6addd6add6a0e51fe6a05fe02e6ad6adc6ad6ad51fe51fe6a6ad6a0e24fe6a0eda64fedada009b6a5f2e9b675f0e0666f01eda0484f09b01ee0e4f1eda,0x34241ea4fe05500e9cfe2aaaa90feaaddddd0eaadaaaa6b88fe746f6b65df9cfe64ff9cfe9cfe6b26b2aaaa6b6b61a1a611d27fe3271af3710f1120eaa1a739f1a733f11472bf3714f370bf4ab88feae13bf6ebf6dcf2e13bf550d782fe2e75b03a3a0d0e72e3a082fe5b3ad82fe3a1e703a3a00e82fe5b3add3ad7d0e71e5b03a0732f072af070af007ee0dbf06dbf0dbf0dbf1b0aaaa0d0e0265cf2e2002e2aaaa299feaa2282709f5e6a226daf6a6a65fe6a6a2564f02e2aa2d2d2d22122d6a224fe24fe6a220e1cfe80b83eaa4e1cfe8d5eaa8d1cfeaa8899feaa8d8d2e8d84871af848aa88d880b6f6f0b8ffe864ef0e1cfe80b0b581eaa0b53ff0eaacb8487f0b80bee8ffe0b0eaa0e1cfe200eaad1cfeaa22ddd727f710fdaad0b6fafd0b65bf1cfe64df1cfe1cfecb5d20eaa257cfaa2aa20b0b81a1a81ecb99fe82aacb28724f708f86f6f6faf6e8ffe6d9f6d8f2e8ffe1e67e1d8e63e144fa6f5ffa2ffe664cf1e61e14486f1e403ee2ffe771e456e65e13e40ffe0e470e42ffe0e400fe0e437fedd0d728f02a2addfa6f9fdfa65af37fe64bf37fe37fe57bf4c9f22fafa85a5a81881723f722f2a7fe4426f5f6f9f2e2ffe6d7f6d6f2e2ffe77d59c5d76c2a2a6ccbddcb0e27726c6ca7fe1e2ffe22a0d0e02659f2e2002e232d2dd2fcfe36e6a226d5f6a6a32fe6a6a245ff02e2cb2d26c2d22422d6a224fe24f,0xef72df070ff70ef4009fe7cfe003ee80fe06e1f0e80fe1e5b019fe0d09c5afe83fed0707d0040707785fe00d80fed2e80fe00e5b0019fed5b5bd0773f5afe083fe019fe19fe07cfe1e0663f5b0e0582f02e5b03073cf0730f400719f30e06e1b06f0f1b1b1ffe1b1b0e06a2a2a0cb0d050720f00770e0400700700db00d1b024fe24fe6a00adfed5d5575cf750ffa0e5662fadfe653fadfeadfe581f4cdffafa85a5a818814a6fe718f4552ea8fe6eff6e0f2ea8fe9c556a2a2a5cb5d5056a775dd5a8fe6a6a59c5538fed5511fe9c38fe11fed9c11fe5afe1dfe83fe0e9c38fe11fe75bf759f74ff74df11fe7a7a57a5d38fe661f9c652f1e9c38fe11fe580f577f4ccf7a11fe7a488f7a3c5fddd0e9c38fe11fe743f736f11fe4728f725f70df4706f0e508ee8bfe6dff1e8bfe555e9cd5511fed5511fe9cd00d5d55761f75af74ef7a5527a2e5660f9c651f9c9c57ff4cbfd5d7a7a0e9c63f1fe73bf34334558e8bfe6eef6def2e8bfe5bd0e0d187f187f1dfe00dbdb00d5b00cb0d052e065ff5b0e057ef00700f0072e085a5a018804400717f716f00700db007003afe0e08e1b06edf1b1b3afe1b1b0aaaad9efeaadddddaaaa90fecb4b81fe747f4b65ef9efe650f9efe9efe57dfaa576faaaa4b4b61a1a60eaa34472cf3715f370cf4ab81fe4ea4fe6ecf6ddf2ea4fed0d5d5d022a2a2aa90fecbcb2772d234727f4dd,0x1e58c36ba939ba631378ef3d3137e734e0b4f31e67e140e54e12e48c40e55e65e10e40eee704ee11bf400fe0e41e709fe00d03ebcfed003bcfed300455003a3abe0ad1e00ebcfe04a0d01c2e0d0a02efe2efe1c1e0d01e66fe08800166fedd00400e53a3ad1e066fe66fe00d66fe004a0d01c06ee0a1c04babd4b3e67fed4b1e01fe4b367fe67fed67fe01fe34b4b43a3a01fe01fe86fe4a1e4b747f2e4b3e1a9fd4b33e4b44b405500e67fe2b6b86fe4a4a1e4b1e1a9f6babd6b3e1a2fd6b33e6b16b103a3a00e1a2f2b3e01fe86fe01fe36b6b43a3a0e01fed01fe01fe1e6b746f4e6b9e190faaaa00eaa0768f1e0666f5b0e0aa0e08b1a1a0aaaa0073efaa011071ef004e1b06f3f1b1b2dfe1b1b0e06a2a2a0aa0d0d0740f007700aaaa007001eaa0e1b6a6a0551eb7fe5aa52eaad5d55d5d778f50b3e5aa0b0e5665fb7fe655fb7feb7feaaaa0c5d0b0b8b1a1a8b11a1a11a3fe71df1556e169f6f2f6e3f2e169f2ad2ad1eaadbaaaa77ef777f774f76ef767f762fd2a2adaa75ef1eaacaca74fe2a748fcaca2ae1fed9bfe2ad2ad2a2eaa2aca2aca2a0eca9a2a92a92a9a2a2eaa2a73dfaa738faaab2a172ffa0fe2a71cf712f12aab74fe2a0aee087f2a6f1f6e2f4e087f2a1dfe5b19fed2e1dfe5b19fe19fe75df751f19fe19fe0664f1dfe654f1e1dfe5b0583f578f4cef019fe0489f03c6f0e5b019fe0737f0472,0xa0e53eab885ab80a3a3a2e8d840a7b4f0a42e8d0e0a6f7f0a0a669f0e13fe8ab0aaa0a0eab0a0a556f0eab3a0a48bf0a807ee0fcf0a81e0a2e03a02e3a5503a3a003a03ee0a0e050510e02e5005056f7f0e05050e60a7e140a0e55e12e48c0e40a770e40aecec0e40ad66e13e42e0a668f1e61e10a48af2e40aec0a7440a04ee11df0a00fe442e0a352fd01e53a3a09fe002e5fcfc00d2a003a0d0502ee0a6a1e05050500e5000e5fc2e05050efc0a0a550afcba3dba3cc0a70a70a40a2efc0accba5cfe0ad3d0a5cfe30a0e57b0a1eba5cfe337b5cfe3557b2e0a667f0efcba0a584f0a370adb0a70acc0a0a451f7b0a3c8f3c7f08ee0def7b1e0afcd09fe00551e02a020d03a01e53a3a5503ee0a0e0505050540e02e51e05057abf5596fe79ff55799f96fe793f78ff96fe1e774af6e79e192f1e7f6fe55996fe7aaf9dd9d9d92e72e91e54fe1a0e53e01fe1a1a79ef5581e54fe4a792f0e01fe4a0e7dcfe749f00ee705eedcfebb4a0e54abb1a54fe1a7aaf54fed3e54fe1a771a44a78ef1ad4a41a4e71a4edcfe1a00d01a000dfe08b7e3a7a2f001be0aab2e3a03a00e3a03a3e0a1c1c0caabcadca92ecadca9acad3a3ad8e01fe4af6fe01fe01fe7a1f2eca1ca79df3a3a798fdddd4a791f0e01fe4a4eca748fdeca09ee0d5f1eca1f7f55bad5531f7fba3dba330e53797f1eba2e0f0e32e0f305ee705ee0b4f1797f,0x8ee0e3f7b1e73e3a057e0a006a03a00e3a03a3e0a6a6a1e0505050505050e050501fe052a3a2ad1e3afcabab7d8f7d2f3a7cff3a7cefd2a2ad3a7cbf0eab3a7bff0eca3a74fe2a2ae3fe2a2ad2a0eab2aca2aca2a06ee0adf2acaca3a9a2a92a92a9a2a2eab3aaa2a17b9f9ffe2a7b6f7b3f12aaa74fe2a4e0adf2a09fe09fe48fed3e09fe48fe48fe7caf7c3f48fe48fe066df1e09fe0587f048fe048df03caf01eed2fe0e09fe048fe0d00e5070700dd2fed2ed2fe0050505054050451dfe7cfe00505dd00550055009fed2e503a3a0057cfe7e0a006a2a2a03a0d052e0d0a049fe49fe6a2e0505050505050e0505796f06e56afeac3ad6afe3a509fe50e6afeac3a7c9f7c8f7c2f7c1f3a573e57a66cf0e6afeac7a586f7a3a7a48cf7a3c9f05ee10df7de544e59c3e533cfd00e53a3a09fe00fc6a00d2a003a0d0500ee0a6a1e05050505050579cf2e0505ababd32ffabd3ad3adabab72fe3a7bef4b4b81fe66bf32ff585fab1ed0fed0d0e5d022a2a2ab72fe3a3a20021ed0fe4b4b61a1a631a1a34334aa81fe1ed0fe440532d3044205500e2adf2abab72feabd3ad3ad0eabdabab7bdf6b6b88fe66af2adf02027e170f6b6b61a1a61105327b4f30112aa1a1aaa4334aa88fe1e170f5e50e5ffed5ffe5ffe1e51e5ffe3add3ade147f506ee71e5ffe2e57bbf3e5147f2e5745f7570a3a3a0aab0a0e50aab0a4e13fe8,0x4a0d050d00770e0d1b02efe2efe1b00700db000efe007004ffed5d55801f7fef50efa672f4ffe0efa58bffa1ef4fe5fa4ffe4ffefafa7f6f4ffefafa188fa4fa7e1ffa550ef4fefa550e4ffe54a5d51b50efa5f4fe1b1b5764ffa0e51e4dfed554a4dfed000e5806f800f7fdf1e7a1c0e7a671f4dfe0e7a58af7a3e1fef771f57a9c57a4dfe4dfe7a7a7f5f4dfe7a7a37a7ebf7a4330e7a1fef1c1c7a5bd0e0d1bef1bef0008fe5b00d5b004a0d052e0670f5b0e0fdfe00d007008e1b0068007f4f5a00188044007e0f7dff04400700bc0040e01e1b03ffe3ffed3ffe0cdd0c0c84fe4a7bef0e4b66ff3ffe0e4b588f0c0e4b1eeffeaa4b3ffe3ffe4b4b7f1f3ffe4b4b134b4b7e9f1a4b3444b37def31e4b0eeffe4b05500e3ffe2b6b84fe4a4a1e4b1eeffe77344b4d4b377405501e22df0c0c84fe0cdd0e0cd0c0c7bdf0e6b66ef22df4e6b0c6b7e19ffaa6b4efe66b6b7f0f8a6b6b111e6b7e3f8a1e6b38a8a1146b6b7ddf31e6b19ff8a8a6b90e08fed3cfed3cfedd3cfe7eff93cfeddddd99d3cfedd3cfe01ee7de158f1e78a88a8aa83e0c0e26ff898d9d868d6e0c880e7d8d2e8d8487e3f8488d0e0c80bee707ee0faf8a81e71e67e1dae14401ee7440efe0e455e65e10e45e70e408ee0e2f400fe0e40e194fbad3d3194fba3dba3db7b17e1f57bbc461f67b9ba97b6ba17bd3d7b13d7bd7bdd1eba7bd3d3310ee7,0x551e22ef50c52e0cd5d55d5d0b552e0b50e0b674f22ef0e0b0c0b3e200faa50b50b07fe8b0b0b7faf8a0b0b18a8a110b7e6f0e0b200f8a8a0bdddd0e0c4a08fe0c0c810f80cf808f807fdddd4a802f0e0c4a7bff3eca4ae4fed3eca0c0c5eca06ee0f7fcaaacacad9a0eca4a7eff90eca4a2e0ccaca4a1caca4a7e5f2eca4a0f7fcaca4a9caca4a5bd080bf0016df16df1e0673f5b0e058cf01e1b1dfe008c5b007f7f5b00307ecf07e8f4007e2f30e01e1b3e5b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 802 [0x4713992054c90804d132054c9081dc3205471dc32054c90843d1320084711d132008471320084e2d71320fc0847cb13200847fed1320084713200828d471320d20084735d132008473813200847132008d3d471a9320461a93200847ba481320540848132054c908481320084764d48132054081320f9547481320f954081eb320547481eb320540813e4813205408481353d2054084c481320540858320546485832054709ba132054080913200847094813054709481320570948132054081320b5d54712c3205470912c32054080913ece2054085b13205475b1320542808ba13205428081320084287481305428748132054280809132052871c13205428081b93205471b9320542808ba136920540813692054c908136920084713690542871369205287136920542808481369205748136920540813207c461369207c471320a1d5470913690547e0d1320547e0d136920540813692092f0540818132084618481320540809181305471813054287181320542808132021d54718132021d5408282f132054713205481d71813205481d087cd13205471d5d320547181d5d3205408181333e20540864d132054764d1320a85408182f132054713205483e71320a85483e081320d3e547481320a8540809130a8547130a8542871320a854280818132a854731d1320a854081320a8d23f54081ebd320547ba8813205408,0x139905461399054c971399205]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1490) (nx := stop_x_7) (dH stop_P_8 2079 5234 [0xe170e111cf0e100fe3e14e1b7f3e57e3b1a1ea5ea331313132e171e53d2e58bb5fe0e1b7f8b11a1a113310bee0caf111e8aea0e8a2e11e8a182af8a2e1ea8a1133e16b8a8ad8a8b18a8a18e8a10e5b0aea10af3fef3fe0e10adf3fe0bee182ef9e1bb8e12e0a67df0ef3fe5b10ad0a78e107ee0eef1e11e0a311331133133e10e3ea3e37c3f751f67cfba13315e7b0e68a8a31eea333b333b333b0e3d333b3b33d6b6b3d7b391fe91fe8a330e21cf6d02ee10e47fef3a3a750f667bf0e21cf65e105ee105f3b2e140afe9e14105f1e140e14e1bafba2afe32e3b11d3113bd113131dde3b18cfe3b1d33d7fdf7c2f3a3a74ff74efba67af0e1bafba13310e3b10bee0bef111ebaea31e153110e311331133131d31e16e31e133131e18cfe1e16b33d7c1f74df679fba133113316e7b113311e61e11e6110e4d4e14484fe72fe86fe90fe662fe1e613bfe1e11e405eed9fe5e4d9fed9fe6e4d9fe2e41a11a13e1a3bfe0e133e11a8b0e11a0e15e8ad1ad2e1a3c1a1a424f1a1a3c11a11e8a1a8ad8ad8ad0e8a4efe0e8a18a10e8a1eb8a0e13d8f8a1e13eb8a4e16b6b2e18a0e18e8a10e230f207ee16b26b22677f0e230f28e12d112511202fe112901ee1202fe120aee0ccf100fe1120c0c00e0c1e0675f5b0e00c01e1b000dfe5b007fbf5b00bbbb007edf1a01107e7f001e1b3e5b050d0d0d007702e1b070aaaa00bb00700,0xa40a7c7f0a0a758f0a0a689f0ed6fe670ad0a70a754f0aeaea0a30a30a46ed3fe0add00eed3fe41e0a0e68a8a2e3d62e344331e43b3b1e30e47c6f757f688f63d4b3591f33d3d3fe7efe38a330e433443343450e347c0e343431b1b41e67e19e41e56bffe1e61e11e403ee123f54e61e1440afe0e4d0e470e4123f0e400fe3e48e165f602ee3b38c30e3b34334434434340e3471e53d2e5756f56686f0e165f60e3b343340bee099f3e65e3d6341e3b31e41e30e44b33d7c5f755f685f6590f31e099f34ea0e32e4334342e343431c1c41e67e10e4d4e12e41e06bbfe1e61e11e405ee106fea444c61e4d62e12e4d0e470e4106f0e400fe0e40e28fe26eeb3343424320e344b24b22683f0e28fe21eeb4b24424b42dd525d754f22e28fe2622eeb37244724b4b1e420cee093f233d634330e4682f658ff358ef3344d3d368a8a333bfe3311333e41e093f8a334346a43432e4330e470e36a6a433d6343e3d3d3d63328fe28fe337afe3311331e44b4b58df34b331e43e242f0a434343430e428fe0e32e4330a0a40e225f05eea880eefe82afe32e82eea82e0d8fe0e225f81eea030807ee6efe11068909860ead83bd8d0707027fe0d6efed5e6efe0111a1a111e1a3e137c3e11a8b11a1a14e8a112e1a3b1a1a833f1a1a3b11ad6b6b1ad8a1a91fe91fe8a1a1a1e509ee11e5ac67ff0e2d3fac5e103ee11cf51160e1902ee1d,0x2e40a872f0a870f440a04ee06ff0a9442e0a0e61fe6ea10e0afe0e161fe61e1d61fe1e1dde14d6e1440e0afe6e144804f7ccf794f75ff6695f0e61fe611597f173e14d6f2e140fee095f1e57e159e1441e568afe1e61e11e403ee9dfe54e12e49dfe4e49dfe2e40eec001d0ec21dec2873f04dd1eec1e14803f0e0700f22693f0eec2020244204204ee0c5f2bc07270db2ec2692fecd3eec210597f2d0124472701e424e0c5f2110e0a114d0a0aec60a0ad62e1442e0a0e40e0a4ae0a691f60a0e60a1e11e475e0a112e0ad60a0aecec0a1e10e0a112e40a41d2f644d62e14ec0a442e0a2e40e0a48e0a4dddd862f85ff185ef85af1dd1863fd1802f7cbf791f75efde7fedddd148ef3e0f101ee101f853f184ef1163f163f1d4c1bbbb1846f1843f12e101f133d6341e30e47caf75df68df6595f331e68a8a1e33b3b33d4b4b3d368f37efe7efe8a0e34343434347c0e343434343b341e65e1d60e1801f3a3a75cf668cf1e61594f1e1de144f858f9e17e43b3e4bb8e4144f6e4bb4e44ee6fe6ae3b3de6fe3b3b3d33d800f7c9f3a3a75bf75af668bf0ee6fe63593f0e3b305ee0d1feadea3857f343e8fe434343b8cfe3343434343e63e3d61e31e433434348cfe3444b33d7c8f759f68af6592f343341e0d1f4334ea0e31c1c434342e343431c1c40ed6fe0a440a3ed6fe60a02eeea0a0ad44857f340a34341eea44d534ee,0x34fe5c234fed5c289bf5aefe887f0e5c234fe859f829f34fe7a1e5226a0f5c69ef1e5c27a59ff24dbf7a27a450f23e5f7a27a7a1e56c26c292926c234fe34fe59bf2dd127a7adb26c713f425520ceeaefe2551e5cd5534fe5cd5d0e5889f85cf82bf7a7e576df69ff5c69df5c5c59ef4daf330e7a2e59c576df0e5c6359afd34334557eaefe1100e10e00e1000dfe8b00883f1a00bbbb0087bf1e13e05e1b0e065a5a0104400d10440eaea00bb0042e01e1b0114e82e1d84e1550e1ea815107fe811882f8a5e1088d9b81879f0b15e1d9f8a1fbdfbd1e163e188ff11d5e10e0afe0e18c11d9a1e187cf9ce1807f7cef798f762fde9fefbfbdd7e1878f1ca0e10fee098fce511e50a76fe61d76fe1d5d5535fe0a76fe60a87ef611e8fe0a87af10a1e52e0a699f0e76fe60a599f0a11e0aded4fe0a15e0a1e67e135fe7e4ddce4d55d6698f1e61e12e4877f1e407eed4fe7e67e10435fe04e61e14d54545c644880f62e10e4050d806f55761f697f64491f044876f7a4bed4fe1c48e101ee4068fe1e61e11e40873f0e4005eeb0fe0e600e10435fe40eb0fe2e0d0eb0fe1b00e603e10e4d01148c60087df62e10547e07e1b1e600e10542e0d1b03afe3afe1b009696d1d1d6187cf9187df4d1e61e14805f7cdf795f760f6692f99d61598f4d8f14490f3e2f405ee06ff0e60a7e11e4d4e12e4d40a4c64e13e42e0a691f1e61e1,0x6a2a2a1e13e4fa0e4fafa477fe6a6a4110a2e11e5fad6fafa0ffe0ffefa1e11e45fa6a9f60efa1fa1e43e20ef51e61e10e40ffefa4fa3e420ef0a0a41a51a8b1a0e52e3b1a8b0f226f3b1a3354bfe131a1a13b31a82af33809f55769f8b6a7f0e226f8b35a3f0e3b1133105ee4bfe3b341a0e3b1a61a91a91a61a551a43ea1a3b341ad371a7359bf1a4e4bfe1a551eba1e50e355338affba0e30e50e382df338a5f3389df576ff6a6fba5a2f32e4bfe3b3b0e363b3bbaba360e32afe333b3b0e37a7a59af1e4bfe3a3a1ea2fe7e3a000e3a13a3a03a3a8a1f3a768f6a5fa2fe3e1b4f11e3aa2fea2fe3a60e3a2afe33a3ae8fe43a3a7a7af1fe1e1b4f0e19ba9a3939abad3a3abaddae3b15c3b3b8dfe8c38dfe31188ff113131185ef3b85af1e3b1ca8a4f9ffe3ca38a0f89cf808f7cff3a3a76ef767fbaf0fedddba0e3b113310dee0abfae5337c1e50294fba3dba33e5005afe0060fe0e294fba08efe0308ee0c0f5535fe00eba332afe0d32e0d0e0c0f1b00e41eba3e351c335fe02eba1e303389bf583fe6cfeba03375fe5e7b441eba2e3d7a7a3d7b31a4f1a4f1c331e57e157e1441e566ffe1e61e11e403ee128f00fe5ae4d6e4551e53fed554a53fed000e588af85df82cf51c2e7a51c0e7a6a1f53fe0e7a5a0f7a37a3e213f5c57a9c57a551c7a7a53fe53fe7a7ad53fe7a7a37ad7a4330e7a213f1c1c7a5c552d55,0xe8bcf8a7f884f1e03fe7c860f831f7c80df7d6f7d0f79af77af775f03fe6b6f1e03fe7c5adf4e5f7c4c0f494f3eef3cff0e42fed1e03fe7cdd7c42fed42fe42fedddd0e03fe1b1b3d1b03fe03fe3d03fe38c3f8bff8bbf8a9f3886f1b1e03fe7c0e37c31b7d5f00779f006b5f1e03fe05acf030303cef1e1b1e03fe1bd1b31bd342fe42fe7b1e0a884f886f1b4e03fe1b7c3d1bd37c1b8a7f8a9f3d0d1bd0d1b0e1ffe1b1880e103e9b88114e81eefe880e13a3a83a80e29df83b1e84e18b9f00129df8a8a13b81fb3afbd1e16118c6f8e185ff4e180cf3a3a774fdc1fefbfbdd5e105ee107f3b119a0e19be18b8f0e1ca0e1107f0e190e15e5b8fe5b1db8fe12e06b1f0eb8fe5b05a7f01de15fe111e5b01eefe0dd2e0d2e15fe4e57c6e515fe2e588efd551e18e66b0f1e60e131e4de15fe0e62e3554d3d3d0e15feb1fe38e48b7f6e488cfd441e63e1554e61e1480bf55773f6aff64493f043e15fe1b4e61e155dfafaa6fed15fed2e15fe51e61e10e48b6f00415fe1b1b4888fd40eb6fe6bb10e50e12eb6fe1e10e50eee14480af55772f66aef0eb6fe6115a5f177e140dee0aff0ffe552d5510ffe21d0ffe2dd77fe8a6f51e61e14fa0e5fa226adf0ffe6acf1e0ffe2fa5a6f24e1ffa2442fa42fafa1e57262929262115a5f2dd124472fafa1e420cee77fe21152e1556abf66aaf6611441e51e61e13e43e77fe8a6f54,0xfe38ddfcbfe8d3f5ecbfe0e302e31e01e1b11eba0ea10c6fe3012afe32e08d0f1b06efe6efe1b00111eba330d32e0d1b01ffe1ffe1b000e11a8b1a8b112eea34ec9fe3d5eea1dc9feeaea1c6feea345fe8c5f18aaf3131310eea311532eea11833feaea180ff7d1f79bf776f8b6b9f0ec9fe8b735abf1a71ad315aff0eea113310dee45fe1eaea1eba300e3dba0e38c4f0e3ea1e31eea1e37d7f77df6b8fba35aaf035aef33e45fe138b8a8a3ea0e3c6fe33ea338aaf338eaf38e2f38cff45fe345fe45fe8a330ecc002bfed00eccdcc250fe8bdf8a8f00ecc22bfe861f832f2bfe80ef0e0720f226b7f0ecc202020435f23eff020efe0fc25042db29292db2105abf2d0124052fc042dbbdfe20cee50fe2ccd08c1f002bfe2bfe0077cf1e030009fe0e0400cccc0605aaf02bfe0504003e50fe006a2a2a02bfe0d08a8f08e9f0e0bdfe007008cef50fe050fe50fe6a003302e31e01b1b01eba3e30d002efe0e08cdf1b02efe2efe1b003f2f008cba00dba00ea300d3007e2f30e0d1b01ffe1ffe1b00db00befed08c0f002b2f2b2f009fe0e085fe0e0dbefe00cccc00d0303040077bf1e036e0a000ebefe04a0d07a0cc0e02efe008e1f008ccf0a02efe2efe0a003302e31e01b1b01eba3e30bdfe0e0d008cbf1b032fe32fe1b00467f01eba1e30719f30e0d1b01ffe1ffe1b007001e03fed7cd7c03fe03fe7cd03fe7c42f,0x892f1e9a4a868f0e9a4a4a2a4a2a9aca6e9a0e4a2a4a2a05ee0fffd9a9a4ad9a9a4a30fe7e9a4a19a9a4ad9a9a4a99a4a0fff9a0e99a9a4a92ad992ad90eda9a9da98f7ffb8aeffbd1e92ad9a9a867f0eda9a812fca2aca781f2a9ca992ad1fe9cefe2a0eda2aca2aca2a08ee92ad992ad2e92a18efda991992ad992a9a92ad1e92a0c7f1e92a92ad992ad2e913ff9904fe04fe4a04fe4a13ff99afe999afe04fe8f6ffb8adffbd1e92a12e94a866f0e9afe4aca4a2a4a780f0eca3e9ca2a2e4a2a4a2a0bee904fe2a0e30fe9a8f5f8c8f8acf891f9a865f0e30fe9aca7d9fca77ff1e30feca9aca495fca3d2fd9ad9a9a4c9a4c9a9ad9ad9adad1fecefe03ee063f1f1f9ad0e9ad6e9ababa8c7fba890f9a9ad2ad1e9a864f1e9aca2aca2a9a2ad1fe9acefe9a9aca3e9a2aca2aca2ad9a9a2adae9a2a19a9a2ad9a9a2a99a2a0cee063f9a99a9a2aeaea00eea0100eaea1e01e1b2e5b0eaea008f2fea0052e08dff1b02dfe2dfe1b4e5b0ea0d4008f4f32e01e1b0ea004001eea00551e22ff0053eea5355d510e513a3a055d5778f6baf22ff3ee5fe2e18b1a1a8b11a1a1558eef0b0ba3fe8defe5fe8d4f2ee5fedbadba0eea38ceaea8c6f118dfe311dbaba3dbaea3862f2eea3810f7d8f7d2f79df77ef777fbaf9fedddba0eea1133107eecbfe0e19aba939ba9a32eea38f1fea8eff33b33b8dfe38edf8ebfca3ca8e5fa,0xf41fe41fe1a1a0e0b1e58b1a1a8b11a1a11496fd1557e07bf931f3e9fb9afb9a929bf98fbffb8b1ffb92a2a9a9a86ff0e29bf9a81af2a7a8f2a992a2a905f9a9afbfb2afb2a411f2a06ee92a9a1e92a132f132f991992ad992ad992aca7e92adbe9ababa3aba896f0e9a91cf0e9a86ef1e9a819f3a3a785f9a914f5e9a4c3fbaba3d4f05ee0fdf9ae9a10e9ad0e9add1e9adca1e9a0fdf9a0e92e9a5e9928f9914bf9d7fe04fe04fe5a04fe5a9d7fe04fed9d1e92ad9198faf3a3afb925f0e90efb86df0ed7fefbca1e92ad2a818f3a3a2a992a2a904f2a5a04fe04fe2afb2a410f2a0bee904fe2a0e9abad0e904ee9ababa8cafba895f2e9aba1bad9a9ababa86cf0e9aba817f7dcf7a7f784fba913f2e9abad9aca3e9aba4c2fbaba3d3f0fee096f0e9ad6e9a8f9f313894f19a13e9a86bf9a86af2e9a816f7dbf7a6f783f9a912f4e9a1133107ee0e5fd0e9ad3e9abb2e9a4c2e9a99a9ad0e9aca0e9a0e5f9a0e90e9a1e91e193e199e1815f2a7a5f2a1e9903f95e107ee9d0e1d1e9114efe3e1d0e1ca5e90e192ad992ad92ad3e904fe04fe304fe3163f9d5fe99d5fe04fe31319a9a3e9193863f0ed5fe3814f2a7a4f2aca1e92ad0e92a2a902f2a304fe04fe11332a0fee904fe2a6e9a118f8f2e12e9a0e1869f4e1d0e1d1e9a1e14c2e1bb3e1813f7daf7a3f782f9a911f1e9a7e1d1ca0e10dee0a5f7e9ababa8c9fba,0xe36fe66e0afe18fdf0afe0afe436fe64d61e1481cf55788f66c3f0e36fe60e0afe14dd403ee7ffe0e14e36fe3e50afe557e0afe1a1ea5ecfe1e5136fe8b1d1a2e193ff1e51a936f2e58b6c2f0e36fe8b11a1a11dd10bee7ffe1e67e18fdf40e55e65e10e48c40e50e44c61e4d66e13e481bf55787f66c1f1e61e14449cf4413f2e4d470e40fee7ffe114e82e1d816e5888a8a2e1ea810e5107fe811d8a5e193ef88935f9b8149bf412f11d0b17e7ffe8a15534ef552b50c52e0cd5d55d5d58a2e0b50b6c0f8a0e0b8a0b3e20bfaa50b0e50b07fe8b0b0bd8a0b0b18a8a110bd0e0b20bf8a8a0b41fe5526eaa28fcf55897f0e41fe21eaa0b1e5226bff41fe6bdf1e41fe22eaa20b20b20b0b1e572629292623eaa724d497f2dd425520cee07bf2551e41fe5aa52eaad5d55d5d0b5e56bef1a6bc]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 136 [0x13e5d20547ba13e5d20540864dba13205408132e3d0547ba132e3d054087cdba13205408198d320547ba198d3205408c82fba13205408ba13892f205408b0dba13205408ba13254c972a1305462a13054c972a13205472a132054c908]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1490) (nx := stop_x_7) (dH stop_P_8 2381 727 [0xa3820f3a3a78bf86caf0ecafe81881784a2f373d813310dee0a7f6e3a2e82e3a3e9b883a3a883a83a3a83a4e840e8edfe8895cf83a3a83a83a83a81100e10011000e8a111e8a0101e1d11e01e8a0ea010dfe8a11d8a1187bf0e11e01e8a1ea010ea9fe26eab203a3a00ea9fe21eab81ff0e0740f226c9f0ea9fe21eab020202aa013fe250aa213fe2929213fe2aa05213fe0aa2404a2f2d042aac3fe20cee0b7f23e3a1e03a3e03a02e3a03a03a5e0a006a03a00e3a03a0959f0e0c3fe0070e0a6a6a002e8a008a8a07e80d00702e8a0aa000dfe8a00d8a007edf2e8001e8a0aa003e3a2e0d1a000dfe8b0e3a0ab0d011e03a6e0a0e3a03a00e3a03a0ab0e0700955f2e0a002e8a008a8a07e80c3fe0e0d01e8a00c01e8a073ef2e80e0d8a02dfe2dfe8a0070003ee52e81e52e064fe0e2e8f806dfe08de14af8a81e0a3ebb04e81e01e8a01e18fe6eea7c81ef5578af18fe6c6f1e18fe0eea7cde1bfe898f0eea1e18fe0eea7cdddd1e1bfe0e54e18fe3e5ea557eea88941f1e58938f2e586c5f0e18fe83a883a07ee1bfe0afe5ecfe2e56e8d8d1e1bfe18fe5588eea30e53898f84e18fe84eea381df55789f86c4f0e18fe838834c5f849ef3415f33d6f807ee1bfe182eea3689398632eea313553d87378497f34e1bfe3553e80e50e81e588ecfe880e56e8940f88937f9b8849df414f85e1bfe4881e58e80b8496f1e1bfe,0x1e67e18fefae144bb0e455e65e13e4821f3a3a78cf66cbf1e61e13e4d470e40bee09dfae3a9e9b88d081e09df8a3a3a4e895ff0e84883b0e3a83a83a83a802e8a008a8a001e8a13e8a0d10edfe82e01e8a0111e8a08f2f0e82e0d8a02dfe2dfe8a000e10ecafe85e3b82e13b3ea84ecafe82e3b3118f4f313899f131311e3b11edfee]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 304 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[10,6,38,1,12,11,60,34,32,159,221,37,88,51,54,30],[71,325,346,96,70,310,79,94,308,319,120,267,235,186,136,398],[331,355,224,196,58,1152,1140,1108,306,116,913,317,156,1045,1141,345],[114,1151,1044,912,1153,168,1136,1204,117,108,170,1122,1002,293,188,915],[1115,169,206,1000,916,347,1125,181,919,955,272,951,45,1118,144,1006],[949]]
def stop_d_9 := dS 158 [0xba1320547132054c97132008464813205470913205471320542871369205471813205471320a8547881320547d813205471320546b716320547713204678132054713201a54792d1320547491320547132b8054718a320547]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 304) (nx := stop_x_8) (dH stop_P_9 912 1286 [0x9a9a1e0d9a1e020e0d0e0d0e0d3e010fe0e012fe0e01e0ad444a0a0a4ad0a4add4d4d1e0a4add4ad0e043c8c0a408f1e0a4a3f4f04a03c2f039ef05ee0dfe0043e0a944a4a15fe4dd24dd0ffe4dd0efe493c8c4e0dfe400a0d0ae8b5cd2e0aa0d44aa8b5caad8baad2e0d0d44d0e8b5caaddaa4e041ffde007ee0edf1e00e9cad8d89ca8d98dddddd0e9ca8dd8003c8cd00ca407f9406f1e9ca83f3f3f2f3d7f0803c1f039df0e03e9caca8802feddd88dd11feddd0afed0add09eefcdd5efcd5ad5adddd5add5ad0d0dd5a3f1f05a03c0f039cfde03fedddd5a09feddd5adddd0e61e03fe0efa0b7e2dddd0efa0b2d1e2d0d0dd0d0efa0b20e00e203bff039bf05ee14fedddddddd0b0bdfad3efa0b002dd16feddd05fed0e25e14fe0e5b1c00d0e0d0e0d5b01e5b1c007e2020dddd0e5b1cd2e0d01e21e0dae0223e007ee0d3f1e01ebad3d30ebadbabad1d10eba1e31be03bef2e01ce0bfe11e0dd0e01dd0e01baba0e01dba0e012001d0016c2e00bfe00112fe0011e6d3ad3a663ad63adddd1e63add3a0d0d0d1e60d03ad1e00c9c05ee00fedddddddd5e63a3adddd3a3a0e06c0c9c5e00fe1e4bd6ad6a4b4b6ad4b6a00d0e0d0e0d4b1e0661e0dd1e026a00dddd1e4b6add6a0605ee039af0007ee0fbf1e00e2b5d3d32b53d2b3d1d1e51e310d0d0d0e2b50d03010c9cd00ddd1ddd12e2b56123d1d3210016dd0cee6c1,0x9b410f0eeb9b1e23d5f3caf3b0f3a2f0bee0c2fdddd1e2622499f48df482f479fdddd246cf1e244ef442f431f428fd09fedddd1e23d4f3c9f3aff3a1f05ee10ef1e2ad7d72a2a7d2a748cf48bf48afacbb4ccb1e2a7746bf458f7744df441f440f42ef427f426f2a40ff1e2a73faf3ddf73d3f3c8f3a9f3a0f05eefb2c4ccb5e2a7713feddd77bcacbbdd0d0d11feddfbd6efb0e7a5d4437a53d7a3ddd7c4cc1e53346af1457f3144cf44425f540ef0e7a533f9f3dcf313c7f3a8f103ee08febc7c42e7a561230cfe1d3212ccc1dd010d0efe14e08fe17c7a48eeadadd1a1a06fe41a1ad441aeada1adea1aac2abbddd4478f477f476f0eeada1a469f468f456f455f1a0d0ffe404dd44bf43ff44424f423fda40df0eeada1a3f8f3dbf1a3d2f3c6f3a7f39ff0beebc0e8a5d3d38a53d8a34ccbcc1ddd0e51ec0e3ec12add2e8a1d8ad8a8a12301fe1d3217ad144af43ef42df422f540cf0e8a533f7f3daf313c5f3a6f101dd0d0afe10dee2c0e7b55e2d7b0e2dd1dd1e510e2db221449f43df42cf421f540bf0e7b523f6f1e213c4f3a5f105ee04feddd1ddd12e7b5612db0e21dd010d05fe14e04fe11e3bddd3ddd34e3b36e23db23dd3dd30e3b31e23d0e23448f43cf42bf420f3b40af1e3b0316fed0dd30e2333c3f3a4f30fee09bf1e9adabdab0e9ad9a9adddd1e9aabddab43bf4e0409f9a4e03f5f5e004ee10fe0900,0xe6b1b0e2dc6e249bf48ef483f47bf0e6b1b1e2450f443f432f42af1b411f0e6b1b1e23d6f3cbf3b1f3a3f05ee07fe0e23e6b1b1b2dc2dd13feddd01feddd0d0d02fed5e07fe0e28eeb9bdc22d9e2dddd0cfe406fe4dddd49af4447af0eeb9b1e20d15fe404dd44ff44429f]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 20 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[38,407,60]]
def stop_d_10 := dS 7 [0x1320546]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (dH stop_P_10 912 43 [0xe12d0d0120d10dddd0e120dd0dddd2d0e120dd0dddd03ee02df]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14766402540864670242
def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 11) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129096__k13

theorem PEqualNP.Outside.V_meta_129096__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766402540864670242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766402540864670242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129096__k13.upper, PEqualNP.Outside.V_meta_129096__k13.lower⟩
