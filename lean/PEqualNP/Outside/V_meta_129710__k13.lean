import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129710__k13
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
def WT : Nat := 0xffffffffff00cc00ffffffffff003300ffffffffcc00ff00ffffffff32ff0000ffffffff11ff0000ffffffff11550000ffffeeeeffffeeeeffffeeee00000000ffffeeaaffffeeaaffffeeaa00000000ffffee00ffffee00ffffee0000000000ffffcccc00ccccccffffcccc0000ccccffffcc00ffffff00ffffcc0033330000ffffcc000000cc00ffff8a0affff8a0affff444400000000ffff440000000000ffff373700000000ffff3333ffffccccffff3333cc000000ffff32faffff32faffff30f0ffff30f0ffff0505aaaaaaaaffff0000ffffcc00ffff000003030000fffafff0fffafff0fff03030fff03030ffeeeeeeffeeeeeeffcf0000ffcf0000ffccffffff000000ffccff44ffccff44ffcceeccffcceeccffccccccffccffccffccccccff000000ffccccccccccccccffcccccc00000000ffcc3300ffcc3300ffcc0f0cffcc0f0cffc00000ffc00000ffbbff00ffbbff00ffbbbbbb00000000ffaa0000ffaa0000ff55cc44ff55cc44ff444444ff444444ff33ff33ff00ff00ff33cc00ff33cc00ff33cc0033330000ff33bb33ff00aa00ff33bb33cc008800ff33bb3300000000ff333733aa222222ff333333ff330000ff333333ff222222ff333333ee222222ff333333cc00cc00ff32fafaff32fafaff323232ba323232ff323232aa222222ff303030ff303030ff22ff22ff22ff22ff111111ff000000ff11111100000000ff0fcc0cff0fcc0cff050505aa000000ff05050500000000ff010101aa000000ff00ee00ff00ee00ff00cf00ff00cf00ff00ccccff00ccccff00cc00ff00ff00ff00aa00ff00ff00ff003300cc000000ff000000ffccccccff000000ff00cc00ff000000ff005500ff000000ff003300fefefafa44440000fefef0f0fefefefefefef0f0fafaf0f0fefe0404fefefefefefe0404fefeccccfefe0000cccc0000fefe000044440000fefe000000000000fefaffff00000000fefafefa44004400fe32fefafe32fefafe000400fe000400fcfcf8f8f8f8f8f8fcfcf3f3f0f0f0f0fcfcf0f0f8f8f0f0fcfcccccfcfcccccfcf0fcfcfcf0fcfcfcf0f3f0fcf0f3f0fcf0f0f0fcfcfcfcfcccf000fcccf000fc30f0f0fc30f0f0fc30f0c0fc30f0c0fc30c0c0fc30c0c0fc00f000fc00fc00fbfbfbfbaaaaaaaafbfbfafabbbb0000fbfb3333aaaa2222fbfb000033330000fbfb000000000000fafaffffaaaaaaaafafafefe8888ccccfafafbfbfafafafafafafbfbf0f0f0f0fafafbfb00000000fafaccccfafaccccfafac8c8ffffccccfafac8c8c8c8c8c8fafa3232fafafafafafa323232323232f888f888f888f888f5f0faf0f5f0faf0f5f0aaa0f5f0aaa0f4f4f0f0fcfcfcfcf4f4f0f0f4f4f4f4f333f000f333f000f3003300f3003300f2f2f2f2f2f2f2f2f0f0f4f4f0f0f4f4f0f0f3f3f0f0f0f0f0f0f0f0f0fcfcfcf0f0c0c0f0f0c0c0f0f030f0f0f030f0f0cc00ccf0cc00ccf0c0f000f0c0f000f0a0f000f0a0f000f080f080f080f080f030f0f0f030f0f0f030f000f030f000f0303030f0303030f000fcccf000fcccf000f0c0f000f0c0eeeebbbbaaaaaaaaeeeeaaaa00000000eeee0000ffff0000eeee000000000000ee00ff00ee00ee00ee00ff00cc00cc00ee00ee00ff00ff00ee00bb00ee00bb00ee00aa00ee00ee00ee000000ee00ee00ecececececececece0e0c0c0e0e0c0c0dddddd00dddddd00ddddcccc00000000ddccffccddccffccddccccccddccccccdd55cc0000000000dd00dd00dd00dd00cfcfcf00cfcfcf00cf0f0000cf0f0000cf030c0ccf030c0ccf00ff00cf00ff00cf000f00cf000f00cdcdfafacdcdfafacdcdcdcdaaaaaaaacdcdc8c845450000cdcdc8c805050000cdcd888888888888cdcd0505cccc0000cdcd0000cccc0000cdcd000088880000cdcd000005050000cdcd000000000000cd05cd0500000000cd050000ffff0000cd00ffff8800aaaacd00ffff00000000cd00c800cd00c800cd000000ff000000ccffffffccccccccccfefefeccfefefeccfc00f0ccfc00f0ccccffffcc000000ccccfcccccccfcccccccdddd00000000ccccccccffcccccccccc8888cccccccccccc888800000000cccc333300000000cccc0ccccccc0ccccccc0000cccc4444cccc000033330000cc30fc30cc30fc30cc0ccccccc0ccccccc00ffffcc00eeaacc00ff0000000000cc00fefaff00fffacc00fefa8800fafacc00fefa8800aaaacc00ee00cc00ee00cc00dd55cc00cc00cc00cd0588008800cc00ccc0cc00ccc0cc00cc88cc00cc88cc00cc00ffffcc00cc00cc00ff00cc00cc00cc00dd00dd00cc000c00cc000c00cc000000dd550000cc000000dd005500cc000000dd000000cc000000cc444444c9cdc8c8c9cdc8c8c8c8ffff8888aaaac8c8fafafafafafac8c8fafa0000fafac0f0f0f0c0f0f0f0c0f000f0c0f000f0c0cc00ccc0cc00ccc0c0c000c0c0c000c0c000c0c0c000c0c000ff00c000ff00c000f0f0c000f0f0c000f000c000f000c000ccccc000ccccc000c0c0c000c0c0bbffbafabbffbafabbff000000000000bbbbaaaaffffaaaabbbbaaaa00000000bbbb8888bbbb8888bbbb0000ffff0000bbbb000000000000bbbabababbbabababbaaffaabbaaffaabb88ff00bb88ff00bb88bb00bb88bb00bb883300bb883300baffaaaabaffaaaababaeaeababaeaeababababababababab0b0b0b0b0b0b0b0aaffffff00000000aaffaaaaaaffaaaaaabb0000aabb0000aaaafff0aaaafff0aaaaffeeaaaaffeeaaaaff00aaaaff00aaaaeeeeeeeeeeeeaaaaeeee00000000aaaabbff00000000aaaaaaaaaaeeeeeeaaaaa000aaaaa000aaaa8a0aaaaa8a0aaaaa2a2aaaaa2a2aaaaa2200aaaa2200aaaa20a0aaaa20a0aaaa2020aaaa2020aaaa0aaaaaaa0aaaaaaa00a0aaaa00a0aaaa0088aaaa0088aaa0aaa0aaa0aaa0aa88ff00aa88ff00aa88faf8aa88faf8aa88ccccaa88ccccaa2aaa2aaa2aaa2aaa00eeccaa00eeccaa00aaaaaa00aaaaaa00aa22aa00aa22aa008800aa008800a8a8a8a8a8a8a8a8a888a888a888a888a0f000f0a0f000f0a0a0a0a0a0a0a0a0a0a02020a0a020208a8aff8a8a8aff8a8a8a0a0a8a8a0a0a8a8a00008a8a00008a0a8a0a8a0a8a0a88f888f888f888f888aaf8fa88aaf8fa88aacccc88aacccc88aa00aa88aa00aa88aa000088aa000088a888a888a888a88888f0f08888f0f08888cccccccccccc8888cccc0000000088888800888888008888222288882222888808088888080888880088888800888800cccc8800cccc80f080f080f080f077ff32fa77ff32fa77cc33cc77cc33cc7777fafa7777fafa777788887777888877707700777077007755ff007755ff007744ff447744ff447744ff007744ff007676fefe7676fefe7676fafa7676fafa75f5000075f500007575750075757500727232327272323270f070f070f070f070f030f070f030f070f0303070f03030700070007000700055ff44cc55ff44cc5555550055555500555544000000000055111111000000005500aa005500aa0054545050545454545454000054540000515100005151000050f070f050f070f04545000055550000450045004500450044fefefe44fefefe4444ff004444ff004444fafa4444fafa4444cc444444cc444444440044444400444400444444004444440000000000004400fefa4400fefa440054504400545044004500440045003f3f00003f3f00003ccc3ccc3ccc3ccc37373737aaaaaaaa37370505333300003737050500000000373704043737040437370000ffff00003737000033330000373700000505000037370000000000003636cccc3636cccc36363636cccccccc33ffffff30fcf0f033ffcccc00cccccc33ffcc00cc00cc0033ff330033ff330033ff32fa77ff72fa33ff32fa00ff00fa33ff22aa00ff00aa33ff010533ff000033ff00ff22aa00aa33ff00ff0000000033ff00ccffffcccc33ff00cc33ff00cc33ff0000ffffcc0033ff000022ff000033ff000000cc000033f300f033f300f033cccccc33cccccc3333ffffcccccccc3333ffff330000003333ffff0000cc003333ff330000cc003333ccccffff00003333cccc000000003333cc003333cc0033333333ffff0000333333003333330033332222ffffaaaa33330000ffffcccc33223300332233003300ffff330000003300ffcc3300ffcc3300f3f03300f3f03300f3003300f3003300bb003300bb0033000000ff000000330000003300330032fefefe32fefefe3232fefe3232fefe3232fafa7272fafa30ff303030ff303030fcf0f030fcf0f030f0fcfc30f0fcfc30f0fcf030f0fcf030f0307030f0307030f000f030f000f030c030c030c030c03030ff303030ff303030f0303030f0303030c0c03030c0c0303030f0303030f030300000303000003000ff003000ff003000f0f03000f0f03000f0003000f0002a2a2a2a2a2a2a2a2222ff222222ff222222aaaaaaaaaaaa2200ff002200ff0020a020a020a020a011ff44cc11ff44cc11ff11ff0000000011ff000000ff000011ddcccc11ddcccc11551155000000001111cccc1111cccc11110000ffff000010105050505050500ffff0000ffff0000fff0ccc0fff0ccc0f0f0f0f050504040f0f0e0e0f0f0e0e0f0f0c0c030f00000f0f000a0f0f000a0f000a000f000a000ccccccc0ccccccc0ccc0c0c0ccc0c0c0c0c08080c0c08080a0f0a0a0a0f0a0a070f0404070f04040505ffffaaaaaaaa0505fafaffff00000505cdcd0000cccc0505cdcd000000000505cccc0505cccc05050404ffffcccc0505040405050000040405050000000004040000ffff000003ff000003ff0000030f0f0f030f000003030000ffff00000105fafa0105fafa00ffffffffff000000ffccff00aa88aa00ffccff0000000000ff55ff0000000000ff33ff00aa22aa00ff33ff0000000000fefefe54fefefe00fc00f000fc00f000fc00cc00fc00cc00f0ccfc00f0ccfc00f0c0f000f0c0f000f0303000f0303000f0003000f0003000eeffff00aaaaaa00eeeeee00ee00ee00eeeeee00aaaaaa00ee00aa00ee00aa00ee00aa00aa00aa00ccf0fc00ccf0fc00ccccccffffcccc00cccccc33ffcccc00cccccc00cc88cc00cccccc00cc000000cccccc0088888800ccc0cc00ccc0cc00cc88cc00cc88cc00cc44cc00cc00cc00cc004400cc004400c0f0f000c0f0f000c0cccc00c0cccc00aaccee00aaccee00aa22aa00aa22aa0088cccc0088cccc00700070007000700055555500000000003333330000000000330000003300000000ffffcc00cc000000fff00000fff00000ffaa0000ffaa0000fccc0000fccc0000eeeeeeeeeeee0000c8c80000c8c80000c0c00000c0c000004444cccccccc000032fa000032fa000032320000323200000000ffffcc0000000000fcfcfcfc0000000033ff00000000000000ccccccfffffffffcfcf0f0ffffffffbbff0000ffffffff55554444ffffffff33000000ffffffff03030000fffff000fffff000ffffeeeeaaaaaaaaffffeeaaaaaaaaaaffffccccaaaa8888ffffcc00ffff0000ffffcc00aaaa8800ffffcc0033ff0000ffffbbbbffff0000ffff8800ffff8800ffff444444444444ffff4400ffff4400ffff440044004400ffff33ffffff0000ffff33ff00000000ffff32faffff0000ffff00f0ffff00f0ffff00ccffff00ccffff00aaffff00aafffafafa00000000fff0fcf0fff0fcf0ff88ffccff88ffccff77ff00ff77ff00ff440000ff440000ff00ffaaff00ffaaff00ff00cc000000ff00ff00aa00bb00ff00fa00ff000000ff00f0f0ff00f0f0ff00cc00ff000000ff00cc00cc00cc00ff003300ff00ff00ff003200ff003200ff001100ff001100ff000000cc000000fefe0000fefefefefefafefacc00cc00fefafefa00000000fefacc00fefacc00fe32fafafe32fafafe00fe00cc00cc00fe000000fe000000fcfcffff00000000fcfcfafafcfcfafafcf0f0f0f0f0f0f0fccc0000fccc0000fc00f300fc00f300fbfbfbfbc8c8c8c8fbfbfafa33330000fbfb333300000000fafefefefafefefefafafefe0000ccccfafac8c8fafa0000fafac8c800000000fafac800fafac800fafa323200000000fafa0000aaaa0000f0fcf0f0fcfcfcfcf0f0f0f0fcfcf0f0f000f030f000f030f000c000f000c000f0003000f0003000eeeeffffeeeeeeeeeeeeaaaaffffaaaaeeee0000eeeeeeeeeeee0000aaaaaaaaeecceecceecceecceeaaaaaaaaaaaaaaee00ffffee00ee00ee00ffffaa00aa00ee000000aa000000ddddcccc55550000dddd0000dddd0000cdcdc8c8cdcd0000cdcd0404cdcd0404cd05ffff00000000cd05cd05cc00cc00cd05cd0588008800cd00ffffcd00cd00cd00ff00cd00ff00cd00cd00ff00ff00ccfcfcfcccfcfcfcccf0cc00ccf0cc00ccccffccccccffccccccff00ccccff00ccccfafaccccfafacccc8888ffffaaaacccc000088888888ccc8c8c8ccc8c8c8ccc0cc00ccc0cc00cc00ff00dd00ff00cc00fefacc00cc00cc00fcf0cc00fcf0cc00fafacc00fafacc00dd5500000000cc00cc00cc00ff00cc00aa00cc00aa00cc000000cccccccccc00000088000000c8c8fafac8c8c8c8c8c80000ffff0000c8c80000fafafafac8c80000fafa0000bfbfaaaabfbfaaaabbffbbff00000000bbffaaaaaaffaaaabbffaaaa00000000bbff0000aaaa0000bbbbbb00bbbbbb00bbbbbababbbbbababbb03030bbb03030bbaa0000bbaa0000bb88bb88bb88bb88bafaeaeabafaeaeab8b03030b8b03030afafaeaeafafaeaeababaeaeababaeaeaaffffffaaaaaaaaaaaaeeeeaaaaaaaaaaaaccccaaaaccccaaaabbffaaaaaaaaaaaabbbb00000000aaaa22aaaaaa22aaaaaa0022aaaa002288cccccc88cccccc8888cccc8888888888008800880088008080f0f08080f0f07777cccc7777cccc777744447777444477773333000000007744330077443300770033007700330055554444444444445555444400000000555544004400440055551111000000005544cccc5544cccc5544444455444444545450505050505045450000454500004444ff444444ff44444455550000000044444040444440404400ffff4400440044004400550055004040fafa4040fafa3737ffff0000000037373333050500003737333300000000363636363636363633ff32fa33ff000033ff0000ffffcccc3333ffffcccc00003333fbfb0000fafa3333fbfb000000003333fafa3333fafa333333333300000032fefafa32fefafa32fac8c832fac8c832fa32fa000000003232ffff323232323232fafa0000fafa30f0c0c030f0c0c030f0000030f0000030b030b030b030b022aa22aa22aa22aa1111444411114444111111110000000010f030f010f030f00e0e0a0a0e0e0a0a0b0b0e0e0b0b0e0e05050000555500000404ffff0404040403030f0f000000000303000003030000010104040101040400f4fcfc00f4fcfc00ee00cc00ee00cc00ccffcc00ccffcc00cccccc44cc44cc00cccccc00000000005500aa005500aa00444444004444440030f0f00030f0f0003030300030303000300030003000300000ffffff0000000000ffff0000cc000000ff880000ff880000f0000000f0000000ccccffffcccc0000cccc4444cccc0000cc00cc00cc0000005555000000000000444444444444000030f0000030f000000000fcfcf0f00000000055554444ffff3300ffff3300ff88ff00ff88ff00ff44ffccff44ffccff33ffccff33ffccff005500ff005500ff000500ff00ff00ff000000aa00aa00fefefafafefefefefefefafacccc0000fefec8c8fefec8c8fc30fc30fc30fc30fc00cc00fc00cc00fbfffafafbfffafafbfbfbfbfafafafafbfbc8c8fbfbc8c8fbfb3333fafa0000fafafffffafa0000fafafefefafafefefafa3232fafa0000f0f0f0f0fcf0fcf0ee00ff00aa00aa00ee00cc00ee00cc00dd55cc00dd55cc00cdcd050588880000cdcd050500000000cceecceecceecceecccccccccc000000ccccc8c8cccc0000cccc0000dddd0000cc88cc00cc88cc00cc0c0c0ccc0c0c0ccc00fe00cc00fe00cc00fc00cc00fc00cc00dd00dd00dd00cc00cd00cc00cd00cc00cccc00000000cc000400cc000400cc000000ffff0000cc00000000000000c8c8ffffc8c8c8c8c8c8ffff00000000c0c0f0f0c0c0f0f0bbbb4444bbbb4444bbaabbaabbaabbaabbaa3300bbaa3300bafafafabafafafaaaaa8800aaaa88008aaa8aaa8aaa8aaa88cc00cc88cc00cc8888ff008888ff008800ff008800ff008800cc008800cc0077ff000077ff000077777700777777007744774477447744767632327676323255445544554455445050f0f05050f0f044cc44cc44cc44cc33ffffff22aaaaaa33ff000022aa00003333aaaa3333aaaa3232ffff000000000f0f0c0c0f0f00000a0a0a0a0a0a0a0a05050000000000000404ffff0000000001050000010500000101ffff0000000000fefefe00fefefe00f0fcf000f0fcf000ccc8cc00ccc8cc00cc000000cc000000c0c0c000c0c0c0008800cc008800cc000f000a000f000a0000ffffcccc00000000fefa0000fefa0000888800008888ffffffff00ccccccffffffff0000ccccffffcccc33ff0000ffffcccc33330000ffffbbbbaaaaaaaaffffbbbb00000000ffff3232ffff0000ffff3030ffff3030ffff111100000000fffafafafffafafaffc0ff00ffc0ff00ffaaffaaffaaffaaff00ff00cc00cc00ff004400ff004400fefefafaaaaaaaaafefe3232fefe3232fe00cc00fe00cc00fcfcf0f000000000fcf0f0f0fcf0fcf0fafafffffafafafafafac8c8fafafafaeeeeffffcccccccceeeeaaaaeeeeeeeecfcf0000cfcf0000cd05cc00cd05cc00cd000000cd000000ccffffff00000000ccffcc00ccffcc00ccccffff88888888ccccfcfcccccfcfccccceeeecccceeeeccccccccaaaaaaaacccccccc00cccccccccccccc00cc0000ccccc8c8fffffafaccccaaaaccccaaaacc00ffffaa00aaaacc00880088008800c8c8fafa00000000bbffaaaaaaaaaaaaaaaabbbbaaaaaaaa9999cccc9999cccc8888f8f88888f8f877ff444477ff444477ff440077ff440077553300775533007744ffcc7744ffcc55ff000055ff00005577000055770000554400005544000044440000ffff000044440000cccccccc4444000044444444440055554400440044005500440055003f00ff003f00ff0033ffffff00cccccc33ffaaaa33ffaaaa33ff22aa22aa22aa3333ffff0000cccc3333cccccccccccc33333232333300003232fafa00000000115500001155000011115555000000000f0f04040f0f04040d0d0c0c0d0d0c0c00f0000000f0000000cc0000cccccccc0000ffffffff00000000ffffcccccccc0000ffff0000cccc00000000ffffccccffffcc0000000000ffff0000aaaaaaaaffff000033ff0000ffc0ffc0ffc0ffc0ffbbbbbbaaaaaaaaff00fff0ff00fff0ff00ffccff00ffccff00ff00ff000000ff00bb00ff00bb00fefefefe44444444f8f8f0f0f8f8f0f0f0f0f000f0f0f000f0f000f0f0f000f0f0c0f0c0f0c0f0c0dd00cc00dd00cc00cdcdcdcd88888888ccfcccfcccfcccfcccccccccffffcccccc44cc44cc44cc44cc00ff00ff00ff00cc00dd00cc00dd00cc00cc00cc000000cc00c800cc00c800cc000000cc00ff00c0c00000c0c00000bbbbeeeebbbbeeeebbbb0000aaaa0000aa88ffccaa88ffcc707070707070707050505050505050504444fefe4444fefe4444c4c44444c4c4444444cc444444cc4400ffff0000000044005555000000003f003f003f003f0033ffcc0033ffcc0033ff33ff22aa22aa3333ffffffff000033333333cccccccc333232323332323233000000330000002222aaaa2222aaaa0f00ff000f00ff000505fafa0505fafa00ffffff00cccccc00eeeeee00eeeeee0000cccc00000000000033ff000000000000333300000000ffffcc00cc00cc00ffff3333aaaa2222ffff0000ffffccccffff0000cc000000fff0ff00fff0ff00ff550000ff550000ff323232ff323232fefefefe00000000fefa0000fefa0000fbfbfafafbfbfafafa323232fa323232f5f0fff0f5f0fff0f4f4fcfcf4f4fcfcf0000000f0000000eeaaffff00000000eeaaeeaaeeaaeeaaee00ffff00000000ee00ff00ee00ff00cdcdffff00000000cdcdcdcd00000000cd000500cd000500ccffccccccffccccccff0000ccff0000cc00ffff88008800c0f0c0f0c0f0c0f0bbbbaaaaaaaaaaaabb003300bb003300babafafababafafa8888ff888888ff88777732327777323255554444555500005544ffcc5544ffcc33333737000000003333333322222222333322222222222233330000222200003232fafafafafafa32323232fafafafa30f0f0f030f0f0f011110000555500000fff00000fff00000c0ccccc0c0ccccc00ffffff00aaaaaa00ffff0000ffff0000fafafa00fafafa0000ffff0000aaaa0000fefe0000fefe0000fafafafafafaffffffffcc00cc00ffffffffcc000000fffffafa00000000ffff0404ffff0404ff003300ff000000ff000f00ff000f00fe323232fe323232eeeecccceeeecccceeee0000aaaa0000ee000000ee000000cccc000088880000bbbbccccbbbbccccaa880000aa88000077550000775500005500ff005500ff0033ff33ff33ff000033ff32fa33ff32fa333377770000000030003000300030001111ffff00000000050537370000000000ff00aa00ff00aa00cccccccccccccc0000eeee0000eeee00000000ff00000000000000cccc0000ffffffffbbbb0000fffffafa55550000ffff8888ffff8888ffcc00ccffcc00ccffaaaaaaffaaaaaaff00000000000000fe00fe00fe00fe00cd050000cd050000ccccffff8888aaaacccccccc0000cccccccc0c0ccccc0c0cc8c80000c8c80000bbffbbffaaaaaaaaaaeeeeeeaaeeeeee75750000757500005555111155550000444455554444444433fffafa33fffafa33ff0000ffff000033ff0000000000003333ffff2222aaaa00c000c000c000c0000044440000444400000000cc00cc00ffffccccffff0000ffff050500000000ff88ff88ff88ff88ff880000ff880000ff00fa00ff00fa00fafa0000ffff0000f030f030f030f030f000f0f0f000f0f0cdcd0000ffff0000cccccc00cccccc00cccc00cccccc00ccc8c8c8c800000000c000c000c000c000aaaa0a0aaaaa0a0a4444ffff4444444433ffffff33ff000033330000777700003232fafa32323232222222222222222203030f0f0303000000cc44cc44cc44ccffff0505ffff0000ffff0505aaaa0000ff30ff30ff30ff30fbfbfbfb00000000eeaaffffaaaaaaaaccccffffcccc0000ccccfefeccccfefecccc888888888888cc0ccc0ccc0ccc0cbaba3030baba3030aaaaaa00aaaaaa00aaaa8888aaaa8888aaaa00aaaaaa00aaaa22aa22aa22aa228888aaaa8888aaaa777733335555000077007700770077003232c8c83232c8c832323232000000000f0f0f0f030f00000f0f0f0f030300000404cccc0404cccc04040404ccccccccffff0000cccc0000ffccff00ffccff00ff333333aa222222eeeeeeee00000000cdcdcdcdccccccccc8c8ccccc8c8cccc33ffffff0000000032320000323200000000fafa000000000000cc000000cc00ff33ff00ff33ff00ff330000ff330000fefefefeccccccccfefafefafefafefaeeeeffffaaaaaaaacf00cf00cf00cf00cc000000ff00ff00bbbbffff0000000033ff22aa33ff22aa32fa000032fa000000cc44cc00cc44ccffffffffff000000ffff3232ffff3232fefef0f0fefef0f0eeeeffff00000000cdcdcccccdcdcccccc00ffffcc000000cc00fefacc00fefac800fafac800fafa555544005555440033ff000077ff000032ff000032ff000030f0303030f03030fff0f0f0fff0f0f0fefefafafafafafafcf0fcf0fcf0fcf0fcccfcccfcccfcccee00aa00aa00aa00cccc0404cccc0404cc00ff00cc00cc00cc003300cc003300aa88aa88aa88aa88aa00aa00aa00aa005555aaaa5555aaaa4444000055550000030f0c0c030f0c0c00ff00cc00ff00cc00f030f000f030f0fafaffff00000000fafa3232fafa3232fafa000000000000ee00aa00ee00aa00c8c8c8c8ccccccccbbbbffffaaaaaaaaaaaa2222aaaa222233332222333322220f0f0a0a0f0f0a0a00cccccc44ccccccffffc8c8ffffc8c8fefeccccfefeccccfbfb0000fbfb0000cc008800cc0088008a8a8a8a8a8a8a8a0f0f0f0f0f0f000000aa00aa00aa00aaffff3333cccc0000fefe0404fefe0404eeee0000eeee0000cc000000ff00000088aa88aa88aa88aa5454505054545050444444440000000033330000000000003030f0f03030f0f01111000011110000ffffccccccccccccfc00f000fc00f000ddddccccddddcccccc00cccccc00cccc3300ff003300ff00ffff4444ffff4444ffaaff00ffaaff00ff0f0000ff0f0000b0b03030b0b0303033cc33cc33cc33cc333333333333000011ff000055ff00000ccc0ccc0ccc0cccffffffffcccc0000ffffcccc00000000ff33333300000000ff00aa00ff00aa00cc00cc0000000000bbff0000bbff0000555555555555000011ff000011ff0000ffffffffccccccccfafa0000fafafafacc00ffff8800aaaac8c8fafac8c8fafa5500000055000000ff00aa00aa00aa00c8c8c8c8fafafafa5555000000000000333332323333323203030c0c03030c0cffffaaaa00000000ff333333cc000000f0f0f0f0fcfcfcfccccccccccccc0000bbbbbbbb0000000000ffffff00000000fcfcf8f8fcfcf8f8fcfcf0f0f0f0f0f0ee00ee00aa00aa00ff333333ff000000cccc4444cccc44443333ffff333300000000ffcc0000ffccffccccccffccccccfefe0000fefe0000ee00ee00ee00ee00cc00cc00880088004444ffff00000000373700003737000000cccccc00cc00ccffffff00ffffff00ff000500ff000500ff000000aa000000f4f4f0f0f4f4f0f0cd00cd00cd00cd00cc000000cc00cc0005050000ffff00000000ccccccccccccfffffafaffff0000cdcdc8c8cdcdc8c8aaaaeeeeaaaaeeee0505ffff00000000888800008888000032fa32fa32fa32fa0f0f0c0c0f0f0c0cfcfcf0f0fcfcfcfc33ff000000ff00003737373700000000ffff000033330000aaaaffff0000000033330000ffff0000050504040505040433ff33ff00000000cccc8888cccc88880000f0f00000f0f00000aaaa0000aaaacdcd0000cdcd0000ffffcc00ffffcc00f0f00000f0f00000ccccc8c8ccccc8c8bbffaaaabbffaaaa0404040404040404ffff33330000000000000000ffff0000fefefafafefefafaf0f03030f0f03030eeeeaaaaeeeeaaaa00ff000000ff0000ffcc0000ffcc00000505050500000000fcf0f0f0fcf0f0f0eeeeeeeeaaaaaaaacccc0000cccccccccccc000000000000ccccffffccccccccc0c0c0c0c0c0c0c000000000cccccccceeeeeeeeeeeeeeeefefefefefefefefefafac8c8fafac8c8ffffffffffff0000cccc0000ffff0000bbbbbbbbaaaaaaaa7777000077770000ffff3333ffff000033ffcccc33ffcccc0000ff000000ff00aaaaffffaaaaaaaa4400440044004400fffffafafffffafaeeeeaaaaaaaaaaaaff003300ff003300ff00cc00ff00cc00cccccccc88888888cc00ffffcc00cc00cc00cc00ff00ff00ffffffff33ff0000bbbbaaaabbbbaaaaf000f000f000f000ff000000ff00ff00ffffffff33330000ffffaaaaffffaaaa555544445555444400f0f0f000f0f0f0ffccffccffccffccffffaaaaaaaaaaaa05050000050500004444cccc4444cccc444400004444000000f000f000f000f08888cccc8888ccccff00ff00aa00aa00330033003300330030303030303030303333ffff0000000030f030f030f030f0ffff0000aaaa00005555555500000000bbbb0000bbbb00003333cccc3333cccc3232fafa3232fafacc00ff00cc00ff00fafafafa00000000ffffccccffffcccccc00ffff00000000888888888888888800cc00cc00cc00cc0000cccc0000cccc0000fafa0000fafaaaaa0000aaaa0000cccccccc00000000fcfcf0f0fcfcf0f0ccccffff00000000ffff00000000000000cccccc00cccccc33333333000000003232323232323232fafa0000fafa0000c8c8c8c8c8c8c8c8cc000000cc00000044444444444444443333000033330000ffffffffaaaaaaaa33ff000033ff00000000ffff000000005555000055550000cccc0000cccc0000ff000000ff000000cc00cc00cc00cc00fafafafafafafafaff00ff00ff00ff00f0f0f0f0f0f0f0f0ffffffff00000000aaaaaaaaaaaaaaaaccccccccccccccccffff0000ffff0000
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
theorem engine_credit_derroeder_V_meta_127829_k14_Apache2 : True := trivial
def goG : Nat → List Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | n + 1, o :: i :: j :: bs, acc => goG n bs ((o, i, j) :: acc)
  | _ + 1, _, acc => (acc.reverse, [])
def goC : Nat → List Nat → List (Nat × List (Nat × Nat × Nat)) → List (Nat × List (Nat × Nat × Nat))
  | 0, _, acc => acc.reverse
  | n + 1, x :: y :: g :: bs, acc => match goG g bs [] with | (l, r) => goC n r ((Nat.add (Nat.mul 16 x) y, l) :: acc)
  | _ + 1, _, acc => acc.reverse
def decC (n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) := goC n (unpack16 ws) []
def s0_T : Nat := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,5],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,32]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 2 4 16 17 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 := dS 4 [0x2143]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1736164148113840152
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16]
def s1_QM : List Nat := [1,2,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[10,12,13,3,6,7,9,11,15]]
def s1_d_2 := dS 32 [0xbbe64e13b82437f3f143773f1432f64f432414f1321884f3696c43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 8 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 35 [0x2a2144bbe2144214644f3f2144dbd2144216c44692144]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 8) (nx := s1_x_2) (dH s1_P 0 10 [0x8542130d000fd]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 7 = s1_d_3.length := by decide +kernel
def s1_d_4 := dS 4 [0x2143]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 7) (nx := s1_x_3) (dH s1_P 0 12 [0xd1702ddd6ddd]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 10272304543006887566
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,2,7],[0,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,128]
def s2_QM : List Nat := [1,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 3 3 8 73 511 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 := dS 4 [0x2143]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 10007714027568007906
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (12297829382473034410,5,[2,3,1],true) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false),(12297829382473034410,5,[2,3,1],true),(17361641481138401520,4,[0,1,3],false),(71777214294589695,3,[2,0,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 15 [0x210030020010000,0x1030021121030221,0x1102001102132122,0x213110210110202,0x11021211021111,0x1021101]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,5,6,7,9,11,15],[0,2,3,4,8,10,12,13,14])
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,32,64,128,512,2048,32768]
def s3_QM : List Nat := [1,4,8,16,256,1024,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 15 15 511 7 9 512 18049651735527937 9223372036854775807 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,2,1,10,16,17,19,6,8,14,18,21,22,4,5],[7,9,11,12,13,15,20,24,25,31,32,33]]
def s3_d_2 := dS 12 [0x59083f236a2adad3dad8c1b3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 15 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 3 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 50 [0x59291e4459f4d2446adad144dad11b44593adad44596a2a242adad4545928c1b4dad8c454cf3f1454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (dH s3_P 15 7 [0xd5ba5dbad]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 10 = s3_d_3.length := by decide +kernel
def s3_d_4 := dS 128 [0x22bd1455c4d21455291e1455596a214559211b45593a244219cd455dad145459dad14552165e542165e4556a271450a21540a214556a2a2155592a245521458bd528c11b555928c45528c45ba52dd21455214506e5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 10) (nx := s3_x_3) (dH s3_P 15 47 [0x1da703a0602ad088ca80ddd1a5d3005a5a2114a171d0d60d12d2d30]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 22 = s3_d_4.length := by decide +kernel
def s3_d_5 := dS 48 [0x6a21455211b4553a2145559214552145ba52714552a2145528c1455]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 22) (nx := s3_x_4) (dH s3_P 15 150 [0xe211bea3a21e0a2211d0051e0a112e210b1270d011eaa31fa100e10d220e09a331ddd10012a1a1e400d22511d4d2e40420200d0d1e010063e8ad1e1011dd10e211411e7a31d2d020e09910d020e093302ddd02201dd100225e6a]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 8 = s3_d_5.length := by decide +kernel
def s3_d_6 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 8) (nx := s3_x_5) (dH s3_P 15 14 [0x2d2dddddd22d9e3]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 9262490506654054922
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,1,5),(3,4,12),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(14757395258967641292,7,[0,2,3,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[3,9,12,15,17,23,31],[4,7,8,21,22,25,28,29])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,512,4096,32768,131072,8388608,2147483648]
def s4_QM : List Nat := [16,128,256,2097152,4194304,33554432,268435456,536870912]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 255 7 8 256 282578800148737 72057594037927935 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_7 := dS 6 [0x214505]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_7 : LevelN true s4_T 7 s4_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 1 2 [0x1dee0]) s4_cfg (LevelN_nil true s4_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 8 := lowSearch s4_B s4_l_7 (by decide +kernel)

def s5_T : Nat := 200976200024851146
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,6,9],[2,4,8,11,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,64,512]
def s5_QM : List Nat := [4,16,256,2048,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 63 3 6 64 4161 262143 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1]]
def s5_d_3 := dS 10 [0x592144bbe1454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 2 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 2 = s5_d_3.length := by decide +kernel
def s5_d_4 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (dH s5_P 2 4 [0xd1d0]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 119347211219239336
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,5,8],[0,1,2,4,9,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,256]
def s6_QM : List Nat := [1,2,4,16,512,1024,2048,4096,8192]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 511 3 9 512 262657 134217727 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 1 2 [0xcee0]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 1781200831592798392
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[3,5,7,11,12],[1,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,128,2048,4096]
def s7_QM : List Nat := [2,64,256,512,1024,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 255 5 8 256 4311810305 1099511627775 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 1 2 [0xbee0]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 3327647950551526958
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,2,5],[0,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,32]
def s8_QM : List Nat := [1,16,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 3 3 8 73 511 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 := dS 4 [0x2143]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 0 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 9849522676848167088
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,7,11],[0,3,6,9,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,128,2048]
def s9_QM : List Nat := [1,8,64,512,1024,4096]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 63 3 6 64 4161 262143 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1]]
def s9_d_3 := dS 10 [0x6a2154691454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 2 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := by decide +kernel
def s9_d_4 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (dH s9_P 2 4 [0xd10d]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 9870352142957185274
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,3,4,11],[0,2,8,9,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,2048]
def s10_QM : List Nat := [1,4,256,512,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 31 4 5 32 33825 1048575 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 0 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9849649670441204784
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,22,23),(1,4,6),(2,0,4),(3,2,10),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (11574427654092267680,5,[3,4,1],true) := mkSlice (w := 5) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (6148914691236517205,5,[2,3,1,4],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (93823560602965,3,[3,2,1],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (187647121205930,3,[3,2,1],false) := mkSlice (w := 1) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (5787213827046133840,3,[4,1,3],true) := mkSlice (w := 4) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s11_B s8_B s8_L (by decide +kernel)
def s11_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false),(11574427654092267680,5,[3,4,1],true),(6148914691236517205,5,[2,3,1,4],false),(12297641735351828480,3,[1,2,3],false),(93823560602965,3,[3,2,1],false),(187647121205930,3,[3,2,1],false),(18374966859414961920,4,[1,0,2,4],false),(13889313184910721216,3,[0,3,4],false),(5787213827046133840,3,[4,1,3],true),(17361376567555522560,3,[3,1,0],true)]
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
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 34 [0x312120010100100,0x121004003020311,0x503122002103102,0x70000200110060,0x1211021011021311,0x2021100802011102,0x2120322103210020,0x2210009010011020,0x2102103012102103,0x102110101110302,0x1031320121010311,0x3032112103002112,0x211110]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,10,11,12,13,14,15,20,21,23,27,31],[0,1,2,3,6,7,8,9,16,17,18,19,22,25,26,28,29,30])
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,1024,2048,4096,8192,16384,32768,1048576,2097152,8388608,134217728,2147483648]
def s11_QM : List Nat := [1,2,4,8,64,128,256,512,65536,131072,262144,524288,4194304,33554432,67108864,268435456,536870912,1073741824]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 34 34 262143 13 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,68719738881]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[5,12,1,11,4,9,10,19,8,0,23,3,18,16,24,2],[22,14,13,29,40,15,21,73,198,41,39,184,67,68,277,7],[28,34,48,213,300,341,363,610,667,74,75,214,218,6,17,45],[69,70,76,129,166,250,364,378,27,36]]
def s11_d_2 := dS 20 [0x1bd715d3ca2f70835be8a738a2f7083962f8a73]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 34 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 5 = s11_d_2.length := by decide +kernel
def s11_d_3 := dS 215 [0x4fd120d54ca2544f0444e7408434e740842a28c2f049dd120d5459ca5a04d2d792f454595a4fc45a74fc41be5a4fc4595a4ccd48ce5a4fc4ed3f5a4042914ed28d4d8ca2974192f740845be297142a29715d41bd1515d41bd740846a1bd704ca2f10854ca8a70848a70828d4ca8a7048a7415d40a8a70848a708d0848a2f75048a74303f48a05d708405d71e704962f8a154e7e52e5048a752e0842905d7084205d708449ca787478720d0844959ca69438d0c1548a74084]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 5) (nx := s11_x_2) (dH s11_P 34 10 [0xfc0ed025fdd023fd7bd]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 43 = s11_d_3.length := by decide +kernel
def s11_d_4_0 := dS 598 [0x205d108553a205d505205d7505172f215052120d5c2e5215e20d50522ee20d505d7e2147b50d3f2150538d7855d50538d781505db7855d45560e781455ea2f14085549ca7815578120d085547d7817b0547d781505d82f1814559d3f14505914f145053a7820d50559ca78105ca78710549787408578720d50557d787405d2d787455f4d784505d95cd1455d8d91455d9148b5545dd9145559d914085d97140850ad9150538d69150500d51e145560e691455d0dd86945551e190d455bd3f145056a28e15056a69f7d50549ca6915569120d085547d6917b0547d69150551e18145528e18145559ca691054959694085596947b05495ce4505ca697105f4d69450580e2a695052a692bd505492a6990d556a2a697050a6915050c18cd4550c55d14550c185e4550c6cd14550cace14550c145e5e50cddd14550c145d2e580e0c1455d0d6a0c155c4d0c45050c4f7d5050c145d5e50c120d540c120d4550ca92f14550c1452ad5a5d0c14555900d0c14500d0c71450a0c15052a0c190d550c69120d55ace1454c4d91d450591d4f7d505814f145055991d14085e7e1450591d7140850a91d15058a1408553a8a45058a74505596914ccd569714ccd5aad145ccd50c2120d552714ccd5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4_0 : LevelN true s11_T 4 s11_d_4_0 := levelStep_fast (nl := 43) (nx := s11_x_3) (dH s11_P 34 23 [0xbd026f025f026fd025f7bd7b023f0ed1a1ad5a99290ed]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_1 := dS 599 [0x7ce5a14551d3f5a1505283f2150538d291505d8ca29155192f140855fce14085559ca291085592910828d52914084ed55929144ed559ca2910559291415d5291454ed5762f291455592914fc521e14085521e145fc53a21e4505d2d5fd145529714085ca297108529710828d5d82974085297408c2d5ca2971052971415d5f4d29450521e7450529714fc5f4d291405db0a291550a29108550a2971085297108d0855929140855929740852a291515d52a29740856a2a2970529149d40852914088bd51bd1408556a1bd15053a1bd45051bd74505298c74085db04e29145db291406e50a291505bce291408529ede140858a55d45058ac1e4505ca8a108558a108528d5ca8a15058a14515d58a2bd45058a35e45058aa9450545d8a4505db3a8a4553a8a408558ae7e45053ae7e4505598a140858a14589d58a145fc500d8a7405db8a74558a740848a7408058a7408556a8a74058a71b4050a8a75058a708d5058a7140853a8a74050a8a15058a71e74058a145303f58a749fe058a05d108553a8a05d5058a05d750505d71e15058a152e08553a8a52e5058a752e5058a29740852905d108553a2905d5052905d7505862f29140852916ee4085172f291505297afd40858a274085]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4_1 : LevelN true s11_T 4 s11_d_4_1 := levelStep_fast (nl := 43) (nx := s11_x_3) (dH s11_P 40 72 [0x3df003cf03efd7b03df035f034fdd033f03af032f031fd8b03af039f038f037fd038f037fddd44035f0034fd0033f032f007b02af0e7bdd031f8b5cfaddddd02cf02efd5c4d02cf4ddfaddaaaa4d7b0b]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_2 := dS 599 [0x34e74505f3e214550aead15050a0bd15050acad15050ad6d1505483f2150557d0a21050afad1505d2d0a21550a215fc50aa7d15050a21fb4f050a804f15050a504f15050acce15050a5d3f21550a2154f4f50a21e5e050a2cd15050a2f7d50547d271050af4d25050a271fc50af4d21050a0a2f15050a217b050adce15050ae5d15052119e08d055be27105f4d208d505383f2150559ca210559ca27050a7ce21550a215113f52a21c2f5052a3a2d2e05ca2a27052a2790d0852a2715d0596e2a27056a271fe050a21fe505ca2149d05ca218bd052f3f145054d3f145059dd14552d5499dd14556a2a56d7052a9dd190d5556d120d5059dd1455ae50a56d150538d21505ca28c7052a212ae0538d281505ce3f14505df3f14505ad3f14505ff3f1450559ca2810559f7e4505f7e45ba05592814fc55fd84e1455d2d84e145584e145fc5ca287105f4d28450528714fc5f4d281405efe0a28155672f0a281550a48281550a2815a0d5ca5a1505d85a45055a45c2d055a4599d055a452ad055900d5a405595a40805d2d5a45ba55a45fc45a45fcba5792f45ba055a145fc5595a4ba055a74ba05485a14550a5a150559692f5a4051be5a4ba055a145ccd5595a4503f058ce5a4ba05]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4_2 : LevelN true s11_T 4 s11_d_4_2 := levelStep_fast (nl := 43) (nx := s11_x_3) (dH s11_P 63 39 [0xd03bf048f03afd5a047f1a20ed7c3b02b07c3c3cd6c3c3c0042f040f3bd3b2bdd03ffd0041fddd]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_3 := dS 516 [0xdb38d215534e14085538d210855ca2bde105ca60e215560e21528d5ca21ef2f5544e14085547d210fe056a2bde105a63f21455c4dcce45058b3f24505c4dcad4505643f210855210858e4f557e2120d052120d2ae052120d515d56c3f217b0547d21817b547d218155c94e3f1455c9a4e145545dba2f1455a5d9dd14557a16c2f4552c3f1814557a18147b5c97a14556fd181455ace1814558e3f18145591d18147b5c991d1455a92f181455a14f145058d3f145053a34e45053a44e4505de3f14505c4de5d4505e5d120d5054fd14552d5d0d4fd1455494fd14554fd145bfe559ca2dde0559ca29c2f05214ed28d05592ddd4085592cd14085596a2f8e054959ca215592120d08559d6d140855947d210559ca21815f4de5d4505f4d0de45052120d589d521284f4052120d5fc559b7e14fc5595fd14fc5ef3f14505a7d120d505d0dc7e1455d2dc7e1455162fca27052beca2705d8ca2705ca27c2d050bd7140852cd71408544e745056a2eb2f105218c2f405ca2710549ca271527120d085d6d714085ca271815b7e714fc55fd714fc5dce714085]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4_3 : LevelN true s11_T 4 s11_d_4_3 := levelStep_fast (nl := 43) (nx := s11_x_3) (dH s11_P 74 24 [0xdafb9948c5ad0c03effc3bd03dfdafbd5b048f026f025f7b2bda]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4 := (s11_d_4_0 ++ (s11_d_4_1 ++ (s11_d_4_2 ++ s11_d_4_3)))
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := (LevelN_append s11_l_4_0 (LevelN_append s11_l_4_1 (LevelN_append s11_l_4_2 s11_l_4_3)))
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 386 = s11_d_4.length := by decide +kernel
def s11_d_5_0 := dS 683 [0x49596945065969450896593a6945066919cd450669714506d2d69145569145fc5496945ba065ce145055ce691450600d69714066971408066a697140669711b40669745ba060a6915050a69145060a6971506697108d5065969145065969745062a69190d5066a2a691506492a6945062a697450669149d4506691458bd0649698c4506698c745062dd6914506693cd1450600d0c14550c14552d5d0d0c14550c190d4556a0c145060c11b4506490c14550c1814553a0c14506590c145060c145ba060c7145062a0c145060c8c145060c9ce145060c145403f060cb92f145060c5a145060c6914552d6d0d0c691456490c6914569ce691450669145403f06b92f6914506db91d145591d1408556a91d1450691d11b45063a91d145065991d1450691d145ba0691d7145062a91d1450691d8c145060c145058a1450559aad691406aad6971406aad0c145060e3f6914506d52f691455d52f69145dcd669145ccd569145ccddcd6691f74f4506596914dcd0669714dcd060c145dcd06aad145dcd066a74e69150674e698c150674e0c1450674eaad14506033f6914506fc3f691450651e2145066ce214506692120d50657d6921406692147b06d2d69214560a69215060c214552d6490c214569ce21450659aad21406aad2714062145ccd52714dcd06]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_0 : LevelN true s11_T 5 s11_d_5_0 := levelStep_fast (nl := 386) (nx := s11_x_4) (dH s11_P 34 300 [0xd1a1a0d04ef1a1ada2449900e100100050f3a3ad0e100220035fd1102bffb11d1034f02af661ada1a1a90cd033f91afb1addad1a1ad1a1ada2e1ad1a036f035f0090d0d2e09d9d031f9d03ffba229d09d94c90d90033fbad2e020d9009dd9ddd0e909d90dd093e0909d1a9090903ad09dbad209099020095a090090090e00e5ad5a5a00e94400d5a990e05c02bf3e0fa009ddaadd0990ddd7a0b8a099090e0244d44dd1e41e09944990e0026f025f00fc0809fc21d0d09d2e02209215a5a320044023f1e465a5ad5a5a02557b005080d]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_1 := dS 676 [0x78145d5e0678120d50557d78140557d781450678147b0578147b506db7818145645d7814506781452ad06493a7845065900d7814065978140806593a784506d2d78145578145fc500d787140678714080649787450678745089678745ba060a7815050a7871506597874506dbd91455d914085549d91455d91814553ad91450659d914506d9145ba06d9714506673f21450621d64f4506dbd2120d506dbd0a21506db212d2f456473f2145066918cd45066955d14506db00d69145669175e4506695cd1450651e145056951e1450669185e4506696cd145066ce145056ce6914506691408552d6ca691505ca6914506d8694505d869145066945c2d05d0d691408566914cfd50669145e5e0669ddd1450628e145056928e14506db69190d45683e691450669145d2e0680e6914506d0d6a691506692bd1450669ee3f145066a6911b506c4d694505c4d691b4506c4d6914506694f7d505691b4f7d5066914f84f50669a9145066914599d06f14f1450549691408564969190d45669148b50669145d5e0669120d50569120d450657d69140557d691450669147b0569147b506992f14505992f6914506db69181456d0d6918145645d6914506691452ad06a5d6914506aa2f1450569aa2f145065900d6914065969140806596a691406596911b406]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_1 : LevelN true s11_T 5 s11_d_5_1 := levelStep_fast (nl := 386) (nx := s11_x_4) (dH s11_P 83 305 [0x184d070f06cf1e491e411406bf106bf1d0e10e4114d29d065f2d1d2050fdaa1d064f069f106af4110e4110e81001d06df1063fdd80bddd062f6da0e621e4904d1e40e0064f063fd2e0fa0d0e400e4d042e0aa0404d044040d40d20b5a2e9da0e5a02048fd2047f8060f05ff29d9905df9055f995a5a220e5a7c6c20e022d0059f0053f04ff0e8005ef2e01e100102d0022b042f20e005bfba9054f0022d0041fd004df040f903ffd08cda05af203ef8b222e105af103df02ff12a1ad2110e011d052f1058f00c220903cf9d03bf9032f994403af9944d0e1051f0e19944d1051f0e1002209d2d03a0038f2a0037f021100200036f1d052f15c1a11]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_2 := dS 683 [0x3fd291408565f3f2914506bce2914506291b64f450629140825d5291408525d6291084f4506193f291450629ede145062ce291408566a2ce29150600d8a14506db8a14558a1408558a14085068a190d45066a8a145068a11b4506688a4505688a145068a1845058a18145063a8a45053a8a14506598a145068a145ba068a745058a7145062a8a145068a8c145068a71e145068a1459fe068a05d15058a05d145068a152e5058a291408563a8a2945068a29745062971e14506291459fe062905d15052905d14506291afd40856862f29145062916ee4506291e64f45063a29afd4506297afd450659292140862927140860a2921506bce2145062ede145068a21408563a8a245068a274506271e14506205d1505216ee450627afd450636d2120d506333f21450636d2147b0621458d4f0636d0a21506492145c2e6133f21450649215e4506215e450896572f21505572f215e15064922ee450697d2120d506bf3f21450657d97d2140697d2147b06ec3f214506d2d97d214560a97d21506dbd7e21456d7e21458961e3f2145063a1ce245061ce274506278d2f45067855d45057855d1450678c1e4505db00d781456785cd14506d82f14505786cd14506ea2f14505781408552d6ca781505d8781450678a9145067814599d06497814085678148b506]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_2 : LevelN true s11_T 5 s11_d_5_2 := levelStep_fast (nl := 386) (nx := s11_x_4) (dH s11_P 119 362 [0x443004d4030304040e040b6f0e405a4404d40422000a4ffadd0abf0a3f1e494fa4e4dd0aaf0a7f0a2f0a0f09bf0044095f091f004d8a000a1f2e009ffd4dd09ef404400d040094040e0d01e477040e0dd094f090f000b09afdd09af02cfdd40b4daa02efddddddd00aa09afdd098f096f093f08ff77ddd8a7a4daa0092f4d4aa7d4d44dd44d4ca40e8a4d8a8a44dd0e8a47a408ef0e404408df6a08cf0d008bf044304044ddd0e4ca4ca8a48a408af089f087ffad030dd2aa00d0b086f600086f0085f0084f0d0083f044ddd0e4ca4caca4d29c3080f07ff212d02d5506ca6ca6caca6ca6ca2d0307ef31120d080d220807af8d014f1e877d0e10e8100d079f068f044073f0077044078f0070dd077f806ff06ef0e00e8067f0d06df076ffa066f]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_3 := dS 686 [0x29e04f1455ca2910855ca2914085629108528d5d8291408562914085c2d6ca291505ca2914506d8291450629145c2d06db6a2914566a291408562914515d56a2914515d66a29145a03f6292bd1450629135e4506db2911b4562911b408566a2911b506c4d29145062914f7d50629a9145062914599d06292de1450645d2914506291452ad06a5d2914506db3a2914563a291408562991e145063aae3f14506fce145053afce145065900d291406db5929145659291408559291408065929140856596a291406592911b406593a294506593a2914062914589d5592914589d65929145903f629145ba062919cd450629714506d2d29145ba629145fc529145fcba6db29145ba62914085ba629165e45063a2945ba06592914ba0621e1450521e145ba065fd145ba0600d2971406db2971456297140852971408062971408566a297140629711b40629745ba0629714ba063a29145063a29714060a2915050a29145060a2971506297108d506592914506592974506db2a2914562a291408562a29190d5066a2a2915062a3a2945062a297450629149d4506062f2914506291458bd06fed29145062a0f3f145061bd145052a1bd14506db298c1456298c1408563a298c4506298c7450604e29145062dd29145062914506e06293cd145062a298c15063fd2914085]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_3 : LevelN true s11_T 5 s11_d_5_3 := levelStep_fast (nl := 386) (nx := s11_x_4) (dH s11_P 184 340 [0x2245a45a5a40e4a00e2f0d4f0e5f2e00b3f01e6a00a00e1f0d3f6a2e00b2f0d0d2f0ea3ea30d1fd004a04a00def0d0f000b1f004a4a1e044006a0a3006a0ddf0cff0c4f6a1e00b0f0301b0aff2400aef38b3024002ff030adf30e00acf3043040020abf5a40aaf9b00e3faa44d0070aa0ea44ea0dbfdd0a7f5cdd9b0c5f44d30c5f0dcfd20cef0cbf30e0ac0ea3ea030409b1b20b41c0302c0ccf1e00a5f032c0d8f045adead0d9f00d7f4d44d0d7f0cdf1e4044dd0d040a4f9b0caf0a0a3fddddd0c3f0bbf330c8f0c7fea0c5f0a2f09bf08ef087f02bf44d330a1f0c5f0c9f6a0a0f0c2f209ffd209efddddaa0409af6dd66099f02afd09df2d1b09cfd03d5a5a40c3f0c1f0c0f00bff2440c2f0befd1b0bdf2dd20bcfd1b030430d200e4d44d8add1e47000baf0b9f0bbfd2d0330d240d1e044040e00b7f0e4]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_4 := dS 685 [0x56d1458bd0628c55d45062424f145062924f14506ead8c1450628c6cd45062a24f145060bd8c14506ca28c15062be214506d6d8c1450600d28c740628c7408060a28c75062824f1450628c120d506704f8c14506db2b4e145657e2140557e2145062142ae0557e28c140628c142ae06a5d28c1506db04e2140604e214052d628c19cd5062145cd4f5db21406e060a215050a23cd1506c4d23cd45060a28c15062a28c75062a2b4e15062dd2a215062855d14506281c1e4506ca281505d8281450628145c2d0628a9145062814599d0645d2814506281452ad06f7e145053af7e145065900d2814065928140806593a284506593a281406d2d28145ba628145fc528145fcba63a2845ba06592814ba0684e1450584e145ba0600d287140628714080628745ba0628714ba0648281455482871456287145a0d63a28714060a2815050a287150659287450600d5a145065a1408506685a4505685a145065a1845055a18145063a5a14506595a4505595a145065a45ba055a145ba065a71450691d5a14506692f5a145061be5a145065a145503f068ce5a14506c0d59214086c0d2714086c0d0a21506592147fe0627147fe06833f2145062a34f145062714203f06c83f2145062e34f145062918cd45062955d14506291c1e450629140855]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_4 : LevelN true s11_T 5 s11_d_5_4 := levelStep_fast (nl := 386) (nx := s11_x_4) (dH s11_P 230 288 [0x20d020114f0d0bbf61550e8050113f019f005080113f00baf2e02e1001000b9f61b6da0e122d3600d203d0e04a4a010df106f1e00fef04a00fdf03d00fcf00fbf0d0d2abc2a2a10cf10bf2a2a002410bf40f9f4dea0f8fd105f103f108f40f7f3c3c010af104f3e00f6f0f3f0e0310af107f00f5f3add0f2f0e3a0108f0d3a3add3a3a3d39bddd0f1f0f0f2e5b100f5b300fff0a61b60eff6dddd200f9f0e0d200f8fdd091e0dba040049091e0d7a00922090e03a3add1e1a0eef0ebf003a0f2f1a1a220f2f0dd0d0f2f1a1e3ad2a0edf0eaf9dd0f1f2add9d1a1a04d3a3ad69d3a3addd9d1a1aea9b1b0d2802d20b5f4400b4f30e0ea9b1e0fa0]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_5 := dS 697 [0xa2190d5060a211b50600d0a271060a27108060a275ba060a271ba060a4821506a9d0a215060a2150a0d60a28815060a3a215060a3a27106fed0a271062dd0a275066a0a271060a2711b0600d27108d0627108d08062708d5ba06482108d506288108d5060a271506c4d27450659214080659274080659271b406590a27506592708d506279cd4506593a27406590a21506472f0a215060ac92f215067ce27145627145113f62d3f2715062a255d4506683f2145062a2175e5062aead14506f73f2145062a2185e5062a26cd45062a0bd1450621764f4506ca2a2150621458c4f06db2a2190d562a2190d08562a215d2e0680e2a215062a21515d0696e2a215062a22bd15066a2a22bd5066a2a235e5066a0a21506492a2190d562ad6d145062a218190d562a3a290d5066a2a3a2506596a2a210600d2a274062a27408062a2790d5066a2a27056a2a275062a0a275062741fe5066a2a27106db2159e456a73f2145062a2159e90d562a2120d5062a2190d55ae62a404f1450621464f450600d2149d4062149d408066a2149d5060a2149d5066a2a2149d062a0a2150621456e4f5214088bd066a2a218bd066afed21506db56d1450656d145052d64956d145065956d1450656d7145069dd145052a56d190d5066a2a56d15062a56d745062a9dd1450656d14505ae656d149d4506]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_5 : LevelN true s11_T 5 s11_d_5_5 := levelStep_fast (nl := 386) (nx := s11_x_4) (dH s11_P 278 198 [0x63d6133f0c8fdddd100fd612dfd6d0fff0ad2e6116dd10c7fd5b01afd66dead0c5f62512af129f5bd5b08d0a62284b3040230420126f04a120f11ff0800322125f32d127fca04df7a124f0c4f4a123f4b8c1a660c7a7a0420ad2a1e6123f125fd0c3fd123f0a660c2f122f1a11af6dd0e166121fdd6fb1a5a022118f4204d10c1f16116f6110010d0c0f665a0dd011cf11bf118f202116f20dba0d0e01a1a119f118f11af116fd1a1ad20117f22d20dd]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_6 := dS 695 [0x2119e450627140806277c2f4506ead714506aa3f2145060bd714506ca27105ca2710806ca2714062710828d06d8274080627408c2d0600d271408627140852d6ca2715062745c2d06d0d27140862714cfd062714e5e062634f145062eb2f145062cd71450627190d4086d0d6a27106271415d0696e27140690e27140627142e406c4d271b406271b4f7d066a2711b06274f7d50621455d4f06cad7145064927140862714d5e0627120d506d6d71450657d2714062a3f214506fad71450627181408627142ad062765e4506271b4ba06f4d24505f4d2745062714fc52714fc06f4d21405f4d271406d2d27145627145fc6f4d214506a7d714506db48214564948214562a9145062724f14506255d14506482714086a9d482145627148b06271384f506275cd45060a2f71450600d27140627147b06271408a0d6dce714506d0d288145645d214506b0e21505b0e214506d8214506288145a0d645d271406b0e271506d8274506271b1e406e5d71450600d0a21506db0a215060a215052d60a21085060a6821506490a215060a21508960a21815060a215ba060a21664f506efe0a215060a2150de4f6672f0a21506fed0a215060a22bd15062dd0a215060afe3f21506373f0a21506d0d0a21506]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_6 : LevelN true s11_T 5 s11_d_5_6 := levelStep_fast (nl := 386) (nx := s11_x_4) (dH s11_P 314 206 [0x20bb0a9b0a14bf0a15af14af0a14df154f151fab12bf106f0d0f06ef04ffdd138f115cf15bf4a0d4f126f114fbb10d3fd0d2fd0d1fd12bf4a1159fbb113bf05b157f0e5bd13af6d125f6dbbbb124f0cff123fdd12139f1149f1d0a06df153f152fd4b0a06cfd148f0a0b146f106bf1145f1d0e102bf1019f5105f0cef137f12ef11136f155dd11104f0ccf103f0cbf11135f1144f106af5143f1069f04ef142f10e5b4b28814cf660e0a134f0a138f133f0a14efd132f0ad201e800d01af6611131f10cafd66d0c9f4a0ad6d64bdd133f6d602afdd6d102fd13bfd66d101f139fd61dd6dd60]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_7 := dS 689 [0xd0d291e1506291e11b506dbe5d14506e5d145052d6d0de5d145066ae5d14506e5d11b450649e5d145064fd145053a4fd14506e5d1450bfe63aba2f1450659218cd40659ead1450659ca210559ca21080659ca2140659210828d06214084ed06592144ed0659ca21506d0d5921408659214cfd06592ddd4506592f8e4506592cd14506f33f214506592190d4086d0d596a21065921415d065990e21406592142e40659cad145064959214086592148b06592120d50659d6d14506592147b0659fad1450659218140865945d21406593ae5d4506593a0de45063af4d245065921b1e40659f4d2140659e5d14506d0d214589d6533f21450649214589d659104f1450621e74f4506219cd90d5063a29cd45062145fc5d2df92f145ba6d2df04f145ba6f92f145ba06262f2145fc6b7e145fc55fd145fc5262f214506b7e145fcba65fd145fcba6d2d2145fc6db2145fc621454ed06ead145ba06762f214506ca215ba06d0d2145fc62145dd4f062ddd45ba062cd145ba0683e214ba06d2d211b456211b45fc6492145fc62145ed4f062120d5ba06d6d145ba06f83f21450659214fc559214fc06d2d3ce14553ce145fc5114f145ba06dba7d14506d0da7d14506a7d11b450649a7d14506c7e14505d2da7d1455d2da7d14506a7d145fc5c7e145ba06d2da7d214562718cd40627119e40600d2119e406]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_7 : LevelN true s11_T 5 s11_d_5_7 := levelStep_fast (nl := 386) (nx := s11_x_4) (dH s11_P 351 257 [0x2a05a5a082a0178f177f0dd1176fd102a0dd0d0e0200175f0e2a0daa040416ef16af10df0def06ff053fddbb12bf0e2fab0e1f172fd0e0f10dff12bf171f170fabd316ffd031adabab0ddfab166fd052f16dfccd167f3d03d051fd15c169f168fdd0d031a11001041c04108f0f7f830403c03c3c0164f150f3e00f6f0f3f0e05a0163f14ff000a5f03c0044164f107f0f5f1c163f0d8f41c085a0800dcf2030400dbf4a4a8ab80200e3c20330400d0165f1080204d4161f3040102dd0e1510af2c5510e41100114045a5a03a160f0dd103ad0e020111c108f15ff1c03a110010d00e3a130f]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_8 := dS 691 [0x49ca21085649ca21456492108528d621408eb4f5649214515d6843f214506492142e45621b74f4506492a914562190d48b56743f21450621a74f45062120d0855543f2120d50621dd2f20d5062b4e120d5063f3f2120d5062120d408566a2120d506211b20d50621dd2f4506d6d1408556ad6d14506d6d11b450657d21fd2f40657d9f3f2140621fd2f450647d217b0547d2147b06217b603f0521ed2f47b06233f2147b068f3f2147b0647d2150547d217b50647d214506217b5603f066a2147b0621454c4f0657d211b406211b47b06963f21450621ed2f45066afad14506fad11b4506218175e45621816c2f456ca218155ca218145621814cfd5683e2181456d0d6a21815621054f4506c4d21845062184f7d5062143a4f506218147b5218147b56c921455c921814562a9181456d0d45d2145645d2190d4562c24f1450645dbe3f1450645db14f1450621184f4506dba5d21456a5d21408566aa5d2150621364f4506873f214506a5d1f3f14506db7a1814567a1814589645d7a145067a1452ad06db91d181456d0d91d18145691d1814589645d91d1450691d1452ad06a5d91d145063a25cd45063aead145063a0bd14506ca3a21506d83a245063a2cd14506e83f21450683e3a214063a214d2e06c4d3a245063a2120d5063ad6d14506db21b1e456d0d21b1e456973f2145063a604f145062d24f1505]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_8 : LevelN true s11_T 5 s11_d_5_8 := levelStep_fast (nl := 386) (nx := s11_x_4) (dH s11_P 380 196 [0x195f4a194f0195f4a191f04a4a3e0add16df153f076f058f191f31ddd1e30e0cc152f00fa000e4a18ffcb138f4a4a075f057f3e14a111e0a1e14a07ef3d14a18efcb138f4a4a074f056f4a0e14a4a22e4a189f16af151f4a881e020208b3302ff020d13311187f182fd11dd186f181f01af2202d005a0e0302d299ddddd9065f17ef017ffbc4d44dddd400acf9d90038fd037f204d0404abb080d04020127f156fdc070f179f4aa045a202aa041e10010]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_9 := dS 689 [0x255d16a4f50600d38d21506db218cd456db255d1456e73f214506eb3f5cd145062e3f5cd145060c3f14505c73f214506fb3f6cd145065e3f6cd1450634e1450560e2145560e21408562185e4085626cd1408560bd140855218cd40856255d140856ca2dde1506162fca21506ca219c2f5062beca21506ca2108552d62dde145062108528d52d621c74f4506d8ca21506d821528d06ca215c2d06d0dca210856d0dd82145621408ef2f56ca21cfd506933f2145062b34f145062ddd140856d83f2145063e3fddd145062bde145062cd14085544e1450525cd190d456d82190d4562b24f1450621c2f1450680e2140856214984f506943f214052140fe052140fe5066aead14506d0d6a2108566a21cfd5066a21f8e506433f214506d0d6a21515d66aca215066a204f145062444f145066a9e3f14506ead11b45060bd11b4506db90e214562524f14506c52f90e21456211b75e5062844f1b45062e44f1b4506304f11b4506904f11b4506ca21505363f2145062142e45913f6ca211b506cce11b4506c4dfed24506214de2f55923f211b456211b4de2f566a21f7d5066f3f11b450623cd4f7d506e93f214506c4d6824506214a84f5066a2a914062a911b406183f21450621d74f4506211b499d066a22de15062624f145066acad14506cad11b4506cada914506cad14599d062ba9145062b14599d0649ca2155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_9 : LevelN true s11_T 5 s11_d_5_9 := levelStep_fast (nl := 386) (nx := s11_x_4) (dH s11_P 406 192 [0x4b014f1a1fd07af302068f903e40e02906c0e41a2f17df14df1e400079f05ff19ff19ef5030e0515afd05d8174f15ef04a4a11ff084a06ad173f8015dfd00d0015cf0e5f04aab04a0ab4a15bf800219df005efd4b014f014f171f0304042f4219af2330e0170f159f0019cf04d17cf158f1e4000a2020128f022030a0a11d0e11e0a114a0e0a2d16ff024b84b4a199f0e4a8abbb0e800d4a4a1198f1d197f1100104a4a205afd139f196f0e1d116ef154f077f059f02e4a]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_10 := dS 27 [0x263f21450638d2150538d21450638d255d1506]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_10 : LevelN true s11_T 5 s11_d_5_10 := levelStep_fast (nl := 386) (nx := s11_x_4) (dH s11_P 420 8 [0x1a3f1a1f112f0e6f07bf061f07cf014f]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5 := (s11_d_5_0 ++ (s11_d_5_1 ++ (s11_d_5_2 ++ (s11_d_5_3 ++ (s11_d_5_4 ++ (s11_d_5_5 ++ (s11_d_5_6 ++ (s11_d_5_7 ++ (s11_d_5_8 ++ (s11_d_5_9 ++ s11_d_5_10))))))))))
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := (LevelN_append s11_l_5_0 (LevelN_append s11_l_5_1 (LevelN_append s11_l_5_2 (LevelN_append s11_l_5_3 (LevelN_append s11_l_5_4 (LevelN_append s11_l_5_5 (LevelN_append s11_l_5_6 (LevelN_append s11_l_5_7 (LevelN_append s11_l_5_8 (LevelN_append s11_l_5_9 s11_l_5_10))))))))))
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 1004 = s11_d_5.length := by decide +kernel
def s11_d_6_0 := dS 725 [0x2918145063a291450659291450629145ba06297145062a2914506298c145063fd29145062914525d062ce29145068a145058a2914506291afd4506db29214562921408563a292145075929214507292145ba072927145073fd214506214525d068a21450621afd4506db36d2145074936d21450736d2145089736d3a21450736d27145072145c2e06215e14506212ee4506db97d21450797d2145052d74997d21450797d214508973a97d2145075997d21450797d2145ba0797d2714507d7e2145061ce214506218d2f450600d7814506db781450678145052d67814085066878145064978145067814508967818145063a781450659781450678145ba0678714506d914505dbdbd214507dbd2145052d749dbd21450759dbd214507dbd2714507212d2f450621864f450621457c4f06691450500d6914506db691450669145052d6691408506d0d691450669190d45066a69145066911b45066869145064969145066914508966918145063a691450659691450669145ba06697145062a6914506698c145060c145050c69145066914505ed691d14505aad691450669145dcd0674e6914506db69214507692145052d7496921450769214508973a692145075969214507692145ba076927145070c214506aad2145062145dcd06]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_0 : LevelN true s11_T 6 s11_d_6_0 := levelStep_fast (nl := 1004) (nx := s11_x_5) (dH s11_P 34 2296 [0xd0e02200d0d02009bf0070f21d10063f7e022d1e2ac087f079f06ff2062f8c035f0e209900e2acd11068f0031fd02ac2209900e2d086f078f1ddddd1067f061f0c8b0d022011e01001d1d3e10d009d9d0199085f07ef06ef06af060f9052f994499d9d9dd90e299007090e21e9d1d11d1d5e101084f0e1d9d9944d0d1e0100d0d0d2209005ff0e088021e0700083f2e105effb2a2a09919c4e1dd1ddddddd11071f1a1a05dfda042f039f1a1a099011d22068fd071f02200d911d011072f1e1d2e1077f0e105cf048fd1d3a3adddd1071fd106df069f099011ddd226d067fdd05bf047f041f038f6620201dd1d11d1e105af7ccaca220991d1d0e11e21d11d10e209101d1d1122059f6c034f3e20d09d900d99d0badbad0d99d0dddddbabad770d0d0dbaba02d09200dd0d1e0700040f0037f0033fbaba080e0d0d0d2202113e0990090920900210903b3e0400d99d009907ad7ad0990ddddd7a7add7e7d77ddd0e7036f7032f72a70990e0d228b21127036f0d9d9d0d001031f1d1212ddd7036f7d7703a700d22dd7d70e202209904cd4cd003e25a5a45a5a022003d020204d330aa440b3d202200220dd2020482a02203a1a025f502200220d020203a2ad662020fc7b20200dba0d2e070e808080808080e0d550ba220211070023e0dd2a773e2a70330e01e2a21120e70e2a003353d05001e3a12125d3a752e705773a3a7,0xd1100fdf30fbf1020220203ad0201ad202bc0f9f2020d09a00d0770e088080e02339a9a220d110022e0dd1a771e1a0e7003302512e1a001e1a0e7031025122e1d003a7211e7100e1080f5f880dff2c1e800e8449a228dd81d12e844d446b6b40e3f0d2f5e490e4846b224d11420e4d2e4880e40f0f1eec144dd1e425e4940e8d88446a88d86a28280ebf80def0d9f1d180d1f7e800412e810881d1d3e18092f814d8a8a41440e0f0d8f0d0f3e490e4d4d4d8a40e2448420e42b2e4d1d11d1d3e10e4110d7f09df2e4114d87a8144188d8d87a228480cff3e80071e8202d10ddf0e12a2a0cef2a2a112a844164e107df2a1dd1a1ad110d3f0cdf2e1a072f1a8448111e1a60d3f0e1a21d411d8111a5e11c10ccf3a08bf13a3a113add66dd10d3fd166844811d6d2e61ad0cbf2e69c1e620d44d05e20d44d0dddd3e2440400e202b404705aea990203d020d33099d2028072f6d1a1a9cd07a0e0d5507a22011032007700201e70e80e0660330e01e611250e674e670332e03e1a2566111a74e1a709905e209101072f19c1e23b5e704e200c2f00089f07bf066f0e0880e090d220d112e09d0e90adf9090f9904ef95a449900d229d1197099dd1e9009900b9f291d199dd9d99790065f9054f99440e0d00900b3f00d0d202009cf0088f07af0d0dd010e004df3e0809d0e200a9f2908ff064f9053f992299d9d900d1197099dd9,0x8f187fdccb160fbb2a2a137f136f129f11fffb0330181fcbd2215bf183fdc70d4d4d0ddddddddd179f165f1a1a135fdad0d0e3d0d179fd22152fd165f0440033d3d0ddd179f166f3a15df3addcccdd16ef16df3a3add4047d0134f048fdddddddcb165fdd15ff154f0330ddddd226d150fdd66133f132f128f11ef047f4040dd2dd2dd0e214ff22caca131f7c0330dddd214ff2270d4d4d0dddd14ff0e20330dddd2d1e2130f6c404044d4d4771e47470344324400d224d4d0e40344321e4d0d00244dd44d2e4774474d00d220e4721e470e204c44c40e4c44c0e4dd44dd8a48ad8ad8addd44ddddddddd8a8ad20e424d4d4dd8ad8a40e74d44dd0e47474747744772e4d4d4dd40e24401e4d2e4d4d422d00dd00442b0e477445a45a40a45a45a45a5445a45a3301e321e4330e811df11cf808024e808080800550e01e6a0118f0e02a117f102200440d1a0302200440303a20204110dd662020116f112f40400e4771e47470330e06b224d11436e4321e405001eec144d0e420230e4774474d44dd2e4747474747447700310d554d8a40e2442e721e4770310151d1e1001d0047212023100e15a5a5502810cf310af106fd20203d55d20d110109f1066d2202a1e5033e6a20d01d100770024e8080dd5566033010e6d6d2e600676760e70e61e70031010e61e1d150e1002a7211e7100e15a5a0fef3020220208d20203d0dd2,0x303000e300d0d0d22030e0139f138f0e021e0700dd18]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_1 := dS 738 [0x2711b45076827145074927145072714508972718145072745ba062714ba0627145ba0748214506482714507a9d2714507271450a0d7288145062887145073a2145063a2714063a27145070a215050a2145060a2715060a271450727108d50623cd7145075921450659274506592714507472f2714507c92f271450700d2a214507db2a2145072a2145052d72a214085072a2190d5066a2a21506492a2145072a218145072a3a24506592a2145072a2745062a27145072159e45062a2159e45072a214505ae7b73f2145062149d45062a2149d4507062f21450621458bd062a21458bd07fed21450656d145052a56d1450600d28c14507db28c1450728c145052d728c14085074928c1450728c18145073a28c45065928c1450728c7450628c7145079b3f214506623f28c145072b4e145062b4e8c1450704e2145062dd2145062dd28c14507214506e0623cd1450623cd8c145072a28c150600d28145062814085066828145062818145063a281450659281450628145ba06287145065a14505c0d2140856c0d3a214507c0d59214507c0d2145ba07c0d27145072147fe5062145203f062f2d1450621e8e4506291450500d2914506db2914552914085529140850629190d45066a29145062911b4506682914506]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_1 : LevelN true s11_T 6 s11_d_6_1 := levelStep_fast (nl := 1004) (nx := s11_x_5) (dH s11_P 409 1815 [0x31e01cef1cdf2e0d0d0ba2203020e03b0e0303000e300d0d07a22030e01ccf1cbf0e071e0200e2a1e4f1e3f1dff1d4f2a2acc0e2a1caf2a033061d4f1e2a3a1dff1e2ad2ad1add1e1add1def1d1f166f1a1c9f1c8f0e1a03303a1def1e1a61d1f0e1a0033d3d0d1def1a3e3a1dff2add1d9f1d8f183f3add5e3a1c7f1c6f0e3add1e61d4f1d1fdd66d0d0e3d02add6d2e61ad181f61c5f1e60d99d7e2dd99dddddddd3e23b055f997ddddd4e230e81bff1bef0e8001e80801b2f0e02cc1080d031bcf5166f508330208110183fdd21bbf1b8f8083181f330220e06a6a28dd1d17e871e320530e5001e9a155d5d6e8738330220d5587a22801e80e70282e700220151d1e13e3211e7100e101e31b2f05e20e30cc166f183f181f2e27e72b1e70330018ff175f1e0142f01b2f0030d220d0d2e00a1a7f0a1a0f195f18ef17df174f164f0a0a157f45a45a40a45a141f45a404ef5ad7e3d2e36a1a6f6a19ff6addd6a0194f18df18bf17cf173f171f0dd0163f6a6a156f14ef14df0149f148f0200200144f6a6a0140f12af0123f04df002e3003003300d0d2020033018cf172f0dd6e013ff0304e0a00a00e30162f200a0a025e013ef0dd4a1e219ef18af170f161f0e2143f213df8cd0d0e3d00e219efd15dfd152f0440dd219ef2203300e2d189f16ff15bfdd150f22404013cf0c30331e013bf13af2e0d0d0d22030700220e0,0x37f236f233f2161f206ff4a4a229f227f223f222f2221af2dd22ddd1f2f22222f1f2f1f8f226fdd06ef1121ff422ff7ad7a7ad21f3f27c100a082add2a2a160f2a2a65e1554e1211d1121ef1a61f2f66dd6ddd0e611d2e615ff66515161f4fd1a219f6d111f4f226f6606df111a21df6d07a0e0d5507a220110320e021e070e80d21f3f215af103082dd2d011217f410e010e0d551e10700220e0ddd0e60330111f8f6d1e611250e615ef2e606cfdd1166115216f60e513a15df11d010e30e52e17010e21003305d113e1a2520e5651551a15cf2e1a06bf1f2f6d661611215f1ad0e12a15bf11033062e17010e2100dd05e21d101d1d1e2d5e706e201dd11d1e1d15afcaca2201d1d1d0e11e2120afd1d1103204f1fdf1f9f157fd113d21d155d1fcf52dd2209f301d10156f1106af206f20223d21fef0e1032026c50e12abb66e11fbf0e6225dd6611d0e6155161f4f251e6154f111f4f1f5f0e1250e6069f3e10010e0d555e11e00e1d7a0d2d01f3f7a00dd05d5007a00a1e82e0111f3fddd0a3dd1e12a153f11033065e120220551f2f1a1a152f1a068f0330111a5650220111f2fd6603311d05d0e57e12120e5113a3a151f2120271011033011d6d1ad6150f6067f202011d1a51d1dd10e214ff112e20e12330030031e6f1dbf1e01d0f0e0309a220d0d3e00e3000e300d06a2020301e5f1daf0dd01b2f5e01cff003303,0xd260f2b1f263fd278f210e6288f0e1dd6d2a5f0a287f0a0d8f29ffdd6032a2f3d6d29afd286f16d0d7fd291fd03285f7a03306047f2e5d5dd5d11275f267f1d9f16ef5511dd4e1d1d274f1551d8f16df1e1dd15d284f16d1c077fd8d81d7f2e80e0d330d220d112e0d2a0f0273f266f1d6feb10ad0a272f0add6d0d6ddd00a292f271f0a6d1d5fd0e0d0dd00e288d1e83e0d270f265fdd6d350e10e2acc11033064e17010e21e126ef1125cf1d4fcb11d2e1660e125cf126ff155d6dddddddd26ff25bfd264f1d3f61bdf616af11bf610df60fff9b60c7f6076ffadddd228f241f6dd226f6dd66d6d6d6241f6d226f661f5f6169f2e6075f0330621161f7f62251e6dd26ef25ffdddddddd25bf25ff1d2f168f0d4f074f625af6259f26bfd235fd0e6dd235f208f661f7f61656dd1e6125efd166d0a0ad111f8f6264f1a25ef6167f0e6073f1e61f7f61dd25d1a1a51551a166f1a072f0330111a2256502255d5d525cfdd1d1f165f55d5665d51d1a0d3f071f1d6606d606ddfcd6bc223af22bf5081245fd110d024af164f232f4221f4d2d213d11d1d2dd331220f4249fd2239f163f0322af224f01d008dd22245fd240f23ef23df238f0ad0a1f3f1e2162f0e2070f230f3322ef1f3f0e322ff2221bf223cf23bf2]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_2 := dS 745 [0x2147b052147b50621484f45066a21450897211b450897fad14505db2181456218140856d0d2181456218190d4566a2181450721811b45072181458966821450668218145645d21450645d2181450721452ad062181452ad07a5d214506a5d218145077a181450691d181450600d3a214507db3a2145073a2145052d73a21408507d0d3a2145073a2190d45076a3a2145073a211b4507493a2145073a2181450721b1e45063a21b1e45073a21450bfe7a3e214506291e14506e5d145053ae5d145063ae5d2145073a0de145065900d21406db592145075921408065921408507d0d59214507592190d4507596a2140659211b40659211b45075968214507495921450759214508975921814507593a24506593a21406593a214507214589d0659214589d075921450903f73be2145062145ba06219cd450659219cd4507271450659dad214507d23f214506d2d21455d2d2145ba6d2d2145ba072145fc52145fc062145fcba62145fcba07db2145ba07214085ba07d0d2145ba072190d45ba072165e4506211b45ba07492145ba07218145ba073a245ba0659214ba063ce145ba06a7d14505a7d145ba06a7d2145ba0700d27140600d2714507db271450727145052d727140806271408507d0d271450727190d45076a2714066a27145072711b406]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_2 : LevelN true s11_T 6 s11_d_6_2 := levelStep_fast (nl := 1004) (nx := s11_x_5) (dH s11_P 704 1674 [0x2e6556181f69c202050211001030bf0553e107002200e1512f6f1512aaf1e14501ef100f1e01ef0dcf411080f02af01ee3553e10e512edf14112e5f12e1f11d1301fdd14301f1e2f180f42e4f0d3a5300f501d101512f5f12f4f1012eff512aef2a9f1e1d0e8d8855081100dbf81107ff00e5300f50035012fbf102d2012f4f1003102eef2adf1e1f1e017ff0021e070e8035301f2eff553e10e512ecf18112e3f10dd0e1d132eef1e0f17ef803a176f4d17df42eafdd3a30dbdd117cf803d3a22e9fd113d1d3a300a110d53a2051031025121e12b2f1e11e3a17bf202011dd1a1a2b1f22e8f4d42e7f07efdd3ad3a38d803a048f1e5111dffdc1121152e1dd2e11def179f1e1255151d411d80e53e10e51d3a713a115d501d10151d1d101512a7f1e1d7e71102711201dd11d00e53e10e51d176f0e3a11d03a11223af20af33277f269f551dbf175f2c07bf2dcf2d1fd2c4f11dd2d1f528cf9ad2a6f0a28bf0a174fd29dfd032a4f3d6eb2d0fd28af0a6deb2d1f2cdf2c7fdddd2c2f2bbf2b4f1dd1239f209f2a1f33299f10e329af276f268fdb261f1daf1bef173f172f11cf0d9f07afddd6261f28ffd030330289f6a171fd2c6f3297f27af66ddd3d3d6d2c4f2c2f238f30279f200a0a06d6237f6233f6626bf1e6556170f6079fdd62bff1515112bff55236f241f2551dd62bff661dd126af0e611e61a260f616ff6078f,0xd0d7a7a09005ff00139f138f0200eb082d9f195f346f433ff4d1d2a03296f12ad2ddf33ef4d1d1194f032dcf0330082a345f3341f2a33df2ad2a13d1dd23df2a0300a0a00623cf62222f33cf2556d16340f6622133bf20e0f1133af4d2ad2a2f0f2afb102f3f08d0d0e0296f330d22011315f28ef0310e021e070e802a192f1028ef3082ad011337f41e10010012a4f1d10221e1070022011d11d1e1031010e61e10e2a193f1120200dd01d101d1d1d101313f128df1e1d7e7110271120318f2e1d192f1101d128df4e12e2a02317f0e10e2ad11844164e172a11e6f18ff0dff089fdb5d551155335eb51335518ef55dbd1a2fdf5532cf326fdddd322f320f31af111e5f1bff18df18cf11df0def088f3535dd2dcf261f55d1a261f18bf302fffd325f1a312f3d5ddd1a53d5d5322f1a0330df200a0a0d1a23bf1a1a18af1a087fd51a5511552256512255dd55111a189f1a086f1e16260f5260f0e1d1a2b6fd085f310f3d5d1ad1a03293f55d1ad084f2bdfdd51ada0303351e4f188f525cfdd5530cf52b0fd51e3f187f11d5e125cf2acf1d125cf0ddf083fd1a2a8f1e50350d02d20d01293f10e8186f4e8055db185f5035db51ad184f00e51e800550d2202a2f3e0331130bf00e53e10e513a183f21202710111ad550330255255d25df1a1fbf1a1a661a182f4e1a082f511a55625dfeb2dcf661551660330111f8f6264f,0x5e31ddd1d1e336df3131cf129af1e13e301ffd01ffd1e01ff0e5f411094f02bf4e300e1380f137df2ddd2d237bf336cf131cf129af051633410ff4102f20200e4f093f1e31015137bf6e12332020115d4a2237afd115ddd11d2379f3e3101d1d3310131bf12b5f1e127e711027112055362f204f330e3f090f35cf5a04ef358f5a03d311d1e30d0d0031af2b4f0e010550e030bf00361f03880e004df00372f7a368f297f22337a08ff7a7a22357fd3000e10e3d03023ef7a0e01367f0022002200388021e0d360f228c0305d030dd35ef0d020c11d1d1100d3d331e135bf356f011e010e02a4f553e107002200e1010e0d1e1023e0dd01af01af319f291f1eaf198f000e2f08ef0330e0d2235ef311370d0e2d1e035af355f30508035330bf00e5050025019fd019f5131352b3f1e9f197f25202750e00e1f08df388296f0e80359f354fdd00d7a7a1fef7a196f0e7a08cf0220d55d00322377ad1e7a1e07a353f30208d07a1e0d00d0d07a220400cff3e01ccf1cbf0700d0d1e0d00d0]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_3 := dS 659 [0x218cd450600d218cd4507255d1450600d255d1450721c1e450600d21c1e4507db00d21456214085062175e450625cd14506217c2f4506ead145052185e4506493f21450626cd145060bd1450521408552d600d21450600d2140856ca21505ca2108506ca214506ca214085072108528d06d8214506d8214085072145c2d06214085c2d07d0d2140856214cfd5062145e5e062ddd1450621f8e45062cd14505db2190d4562190d4085683e2145062145d2e0680e2145062147a4f506db6a2145076a21408507d0d6a21506214515d066a214515d076a21450a03f796e21450622bd145066a22bd145072135e45066a2135e450700d211b4507db211b4507211b45052d7211b40850790e21450690e211b4507c52f211b4507211b450913f72142e45062142e1b45076a211b506fed211b4507c4d214506c4d211b4507214f7d506211b4f7d50723cd11b45076a6821450768211b45072a914506682a914507214599d0668214599d0722de14506cad1450568cad14506682b14506492140856492190d456496a21450749211b45074968214562148b5062145d5e062120d5052120d450621814506d6d1450557d2140557d214506]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_3 : LevelN true s11_T 6 s11_d_6_3 := levelStep_fast (nl := 1004) (nx := s11_x_5) (dH s11_P 907 1877 [0xf3b9f219ef2ac2e2222f3bdf16340f6d1a3b5f370f349f263f0e1a19df1a1a0a5f0a3f1a03302511a1a22561f6f1e1a2c1fd1f6f0a4f1a1103311d0125112213b9f3e136ff112bef0e10e3a19cf21202710110a2f13add0e1ad2c0f13b7f2d0a1f1f6fd1278f13b3f53aef23acf205d1d13b2f3aff3adf0d03abf200dd39df369f110330e0d223adf51161ecf19bf0edf09ff2020369f0053aaf3a8f0332e0255d5d1516111ebf19af20200ecf09ef2a4f003a9f3a7f00d2e10220151d1e10eba199f112020099009101d1d09101321f12bcf1e13b7e7110271120011e01001d1d3e1020e011e01001d1d3e1070033dddd39ff320f2bbf110ebf09cf3353d3399f394f0e300390f03300a39ff0a0a240f0a118a09bf39cf330e23110330e234ad3393f238ff253d33d392f2391f3d338ef211d4e13100e336bf17e3d1d1391f31ff29ff1293f103320200eaf09af1e310530e533251d1552a2f52baf3320200e9f099f1e3d32e0ad0ad1e3348f31ef2f2f2b9f22ff0a0ad2e344111f4105f40a4d0e8f40c8f4098f5c0ad2e0ad0ad2e0a50ad0a0a22ff0a0a206f20a20336e8a097f3031e0100296f5507a22031e8021e07001e3d02e0ad0ad0e30347f31df2f1f2b8f23ff0a0a20bf2ae72b1e705e31e13e31e020f0e7f411096f02cf1e3d1152b7f115d4451e315137ef1512b7f33454103f0e6f095f0e3011d22561150220,0x30db3293fd182d2f881acf800333d5f6a6ad0e6a32cf2cdfd297f0e6a0b3f55d3033e5f33e1f08e33d4f1e6a3c2fd6a6a203374f32bf2ccf1d12caf332e6a0b2f1e320530e5333e9a155d52cbf332e9a0b1f3d3332af2f9f7a7a0220d552caf7a2201e37a0b0f7a7a2027d0333d3f10221201151d1e130e1329f0e11e321202710111e3d05e20e3034df328f2f8f2c8f2e2ce7d1e7050e0a24af0a0a204f0e6b0adf01e0a3d330e2331e020550e020030326f2c7fd0249f6a3dbf3e802e0a373f34bf2f7f0a0a6b0acf0330e03223d110a02200353200e505005e0a155d34af5248f0e0a2520275ecec0abf0ad0e0a247f1e0a8a0aaf0310d550a32e0a30e022003112011d511dd4e101001e0a21202710114a1a7f554a4ad6a6a3d5f3d0f21a6f300a4ad4a372f325f2c6f0e24a4a20a9f4a3d1f4a0224a4ad1e4ad1e4a3c2f3d0f4a1e5032006a0e03c2f06a0203a1f01d10324f2c5f246f6a881a5f4e80dd21a4f501e4a2d1a3f00e50e052c4f245f9a0e8005509a0d111e00e56244f66033010e61f8f627ef1e65561a2f60a8f20205243f66241f255103101221662e154e12a1a1f212027101166222f25242f6d6550a3caf31a0f3c7f20223d9a9a2d3bff203032019ffd09a8323f2c3f0e80e02339a9a220d112e03c8f04ad4a4a6ad0ddd204a3c0f4a2d000a0d6a039ff0322f2c2f1d15e800d0ad0e4a2252bff222,0x62e10052e1001f0f1b3f212027100f6f18115eb58082a2f550f5f0c2f55d5d55a500e33fdf5300e3000e3003c2f06a202030db2dcf1293f10e81b2f4e800e0a3c7f2e0a2200e0a378f253f0a10a1212f332e6b0c1f0e33dff0a0a352f29df0a0a0e30296f510d22212f1e30f4f0c0f2d2027d00e311010512a4f1e131e12dbf111e321202710110e302e0a3d6f0a3ccf0e30351f334f2fef2daf252f0a0a211f2ae7d1e7033fbf33550e3225520a0a250f0a10a120ff332eec0bdf3150e133110e306554e17010e2100e33faf335524ff210f0e301556d2220ff1e30f2f0bcf2d2027d01e33f9f02e0a553cbf0e30350f552d8f24ef0a0a20ef2ae7d1e70e0d3d335d3f2f3f0f5d52d0f33d300f0f0b9f01e5eb0e80e0309a2202a2f112e030e052d1f8030200d0d1e04a4a003a6f4a4a376f834ff333f32df2fcf2d7f2cff1eff0e81abf880800eff8081b004a4a03e8f3d0f6a4adddd0881e0d004a83a5f8332f2d6f83eef3ecf0e81b0f4e803ebf00e6a04a4a06a3d0f6a3bff3a4f375f331f2d5f24cf6a6a20df6a1aaf2e6a0b7f0220322300d1120cf02203ebf06a6a01aff306a6a1e0d003c2f6a00a03a3f0330f2d4f13edf10e81aef0e802e803eaf3def0034ef28ff1eef1a9f0eef00b6f0b5f003103513d2220cf0e0220dd02d3f001adf030db31031130bf0115113133e102e12cef11edf1a8f21202710110b4f1,0x407f3f8f00550220233200335f2e0f1d1213f9a1b5f2e9a0c4f3f8f002406f3f7f0055255f214f03101336ddd0e2d213f881f1f1b4f0f8f0f7f880c3f202053ebd9a83f7f001031013311]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6 := (s11_d_6_0 ++ (s11_d_6_1 ++ (s11_d_6_2 ++ s11_d_6_3)))
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := (LevelN_append s11_l_6_0 (LevelN_append s11_l_6_1 (LevelN_append s11_l_6_2 s11_l_6_3)))
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 391 = s11_d_6.length := by decide +kernel
def s11_d_7 := dS 192 [0xd214506db2145062145052d621408506d0d2145062190d45066a214506211b4506682145064921450621450896218145063a214506592145062145ba0627145062a21450628c145062814505c0d21450629145052921450636d21450697d2145067814505dbd214506691450569214506]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 391) (nx := s11_x_6) (dH s11_P 34 1605 [0xddddddddd0f9f50d1f0d0f0c4f1a1a0aef09bf1a095f1a083f075f1a51a061f1e1a052f1a0c1a038f0bdd353dd5d0f9f5dd1e1aac5d0d1f0d0f7d1e1a75d1d3dd35dddd5d5d0f9f0d2f51d1d210bbf121d1151d1d1dbc0dbf1d1d50e4f0e3f0e2f1e109af3a094f3a082f074f2d3a3a7121dd7d3a53a060f1e3a051f3a11037f026fdddddd6d6d6dd6dddddd2c0d9f0d1f0d0fddd0c3f0c2f660adf0acfdd3d3dddddddddd6626d60a3fdddd099f6093f69c073f606af605ff1e6050f6fb6036f025f667d667ddddd1e2d22d1e21d1dd1d1dd2e20a1f2e2080fce2035f2dd313dd1ddd1ddd120a1f1e2d2d6e2dddd5e21d1dd1d1dd0a1f2e21d13d31ddd1ddd1dd2d5e207ffae2034f6e2d33d7e2d33ddddd1e208ef7e2d2e21e3d05e20e30dddd3e21e37e21e700e3d0e3d3302e20e3d0e3d330d233dd33dd232d2d2dd33dddddd22d0e2d7d7d227dd7d8b70d33d05e20330dddd4e2032e27722777e27722772277d0e7d7702e20e7d0e7d7703305d505e20dd0d55d2e21e7222e73e21e70d03037705e20e7d0e7d2e700dd05e20dd0dddd2e25e78e21e70d03037705e20e7d0e7d2e72dddd5e2dddddddd1e2dce27c220dd05e21d101d1d2e21e77e22e70d03030e7d0e7d7706e277d772dddd2d2d2d2dddddddddd22ddd7dd7d7d7d2270e20dd05e20dd0dddd2e2772277227722778e20e71e2d03030e7d0e7d7706e21e72,0x788080058f808042f01e3d3221e32217ef1e21e3145f3132f11ff100f0eef4e22e3ae2041f20e3d0e3d0e3233d0e3d0e3d236e20d33d02037e20ad0adc0d0a16df03320159f33144f0131f11ef0fff0edf0c9f2e20bef0d0ad0a0a9f04e2089f04ee2040f05d5d2d6e2cb2164f158f14af143f130f11df550ecf0ebf0c8f6e2088fae203ff2dd353dd51e2cb2dd0bbf5ddac55e2dddd3e2cb1e2dd3d3ddd1e2d2163f157f149f142f12ff11cf11bf0fdf0eaf0e9f1e21bddddd0a3fd1e2087f04ee203ef2033003101d1d3156f33113ff0111af10e8f1e109ef0e8086f880808110057f81103df0151f13ff0dd10af1dd129f1d120210bef0331d7d02022d0701e3d0e30a0ad0a0ad0ad3d2e312ef119f0fcf0e7f0c7f0a0a0b1f3e38a06df8a064f1e8a056f48c403cf02af0e3d0e3d0e3dd1e3221e3d33d71e3224e3d3d2e3d3d2e322e3d2e31d1d3140f3e3141f31118f10e6f1e12322e3d374e3021f06cf021f063f1e021f055f41103bffa0d33d00d33d07ad7ad13ff00e3d312df117f0fbf0e5fea7a7a0b0fdd0dd110f0dd0ddf0dd1e7a0a9f00e309df0e8085f880808080054f80803af02d2070208bd70dddd1d1d1d1d1d1d116f4b114fbc12c0d9f0c5f0e10aff109cf2a096f2a084f076f2a06bf2a062f1e2a053f2a11039faadd313dd110cf2c0d9fd121211b110ffbc1d7dd2122ad2a71d5d5dd1ad1ad1ad55,0x31a2f0e3196f003309a55175f0330136f123f550f4f0f3f0cdf9a9a0b5f0a0f0e808df88550808005bf8086c01a1f196f00e3dd1e9adc0dd10af0dd110f0702020703d4e30a0a186f0a0a180f0a174f1e3147f3135f122f102f0f2f0ccf0a0a0b4f2e308cf3078f36b06ef6b066f1e6b05af404ef43b02cf0e3d33d0e320e3d0e3d0e3d71e3225e3197f3e3198f320e320ad3e0a55173fd2e3d2e3134f550f1f0cbf0a0a0b3f2322e3d373e3445ec065f1eec059f404df42b02bf196f00e3d3dd00e3018cf33185f06a17ff6a172f20dddd2d6a6a16df0015af33146f0133f121f120f101f0f0f0eff129f0dddd0ddf00caf6a6a0b2f09ff8097f8808bf08af077f8808020702]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
theorem s11_n_7 : 28 = s11_d_7.length := by decide +kernel
def s11_d_8 := dS 6 [0x214505]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := levelStep_fast (nl := 28) (nx := s11_x_7) (dH s11_P 34 42 [0xdddd2d2d2d2dddddddddd22dd2d2dd2d2d1e2d2d2dd]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 9 := lowSearch s11_B s11_l_8 (by decide +kernel)

def s12_T : Nat := 12172852585818925294
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,5,6,11,13],[0,4,9,10,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,32,64,2048,8192]
def s12_QM : List Nat := [1,16,512,1024,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 31 5 5 32 1082401 33554431 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 2 [0x3e0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 17220338886723170042
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,4,9,10],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,16,512,1024]
def s13_QM : List Nat := [1,4,256,4096]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 0 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12154352160215985892
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1095216660735,3,[2,1,0],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (14757395258967641292,6,[4,2,3,0],true) := mkSlice (w := 2) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (16557098929935,3,[3,1,0],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (57421771435671756,5,[2,4,0],true) := mkSlice (w := 2) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (1085102592571150095,7,[1,0,3,4],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (12297829382473034410,4,[2,1,3,4],false) := mkSlice (w := 1) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(1095216660735,3,[2,1,0],false),(71776119077928960,3,[0,1,2],false),(14757395258967641292,6,[4,2,3,0],true),(16557098929935,3,[3,1,0],false),(723401728380766730,3,[1,3,4],false),(57421771435671756,5,[2,4,0],true),(18374966859414961920,5,[0,1,2,4],false),(1085102592571150095,7,[1,0,3,4],false),(12297829382473034410,4,[2,1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 58 [0x411300220010000,0x2030312005004003,0x2503231600603001,0x270210150303211,0x7042231027042131,0x4233112702103112,0x170080402312270,0x1115043010027010,0x1002704311002702,0x2100270302120433,0x1117043110227043,0x2131503001022703,0x1212270433211270,0x7021217021215043,0x2703101704023102,0x310302270310311,0x7040031127030017,0x4013122704203112,0x2300270303302220,0x1327031230227031,0x2704123002704023,0x412302270300302,0x1232327041032127,0x1702111701021704,0x302170313170312,0x7032317032117]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,5,6,7,9,10,11,13,14,18,19,21,23,27,29],[0,1,3,4,8,12,16,17,20,22,25,26,30])
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,32,64,128,512,1024,2048,8192,16384,262144,524288,2097152,8388608,134217728,536870912]
def s14_QM : List Nat := [1,2,8,16,256,4096,65536,131072,1048576,4194304,33554432,67108864,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 58 58 8191 15 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,5,0,8,17,4,6,7,20,26,23,11,16,3,58,10],[28,34,12,52,15,18,31,37,53,60,80,90,91,13,32,54],[73,78,79,104,105,19,33,38,44,47,50,57,59,63,64,66],[67,68,70,71,77,97,99,120,132,22]]
def s14_d_3 := dS 20 [0x87d21e84f42014f162e42921d84f487d2162e4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 58 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 4 = s14_d_3.length := by decide +kernel
def s14_d_4 := dS 144 [0x2f2d4afe052f2d95e50587d2f2d4552f2d98e45587d2e8e4550beb6d004f105462f87d1405462f87d2145ac3f87d21453fd87d2145b23f292162e5292162eea52162e9e4f05b6d2125d0523a2f1425d587d21425d52f2d425d052f2d45c2e50c2f2d45521425d5ed5cd3f21455214afe5ed52195e55ed578295e505]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 4) (nx := s14_x_3) (dH s14_P 58 6 [0xd4addd2]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 24 = s14_d_4.length := by decide +kernel
def s14_d_5 := dS 533 [0x63f215052b1d184506072f21505143f2181406072f2181506c0db1d1455c0d298e1456c0d5a21456c0d87d21456633f2f2d45062f2d454e4f06282f2d450693e2f2d450691d2f2d4506c0d282f2d456c0d218f2d456c0d282e8e4560beb6d21050beb6d21506463fb6d2105163fb6d21506cedb6d2105b6d2184d05ced2e0d1406b6d2e0d1506ced2181406b6d2181506c0d2e0d14562923a2f145687d14505292e0d145687d2145587d2921456ced2921406b6d292150687d2145065a29214563fd29214ea6292162e054921425d0621425d0ea6492921425d62921425dea68a21425d06c0d21425d06292f2d450636d2f2d450636db6d21506c0d2145c2e6563f21505292145803f62f2d451ae0693e7818450693e7824506781810d4506218f2d4506c0d7821845678292184567821425d06782d91845678214bd4f0621784f505782f2d4506782184535d6ced6921406b6d69215066921425d06c0d0c21456dae0c21456692f2d45062921455ed62195e50591d21455ed669214afe06692195e5068a6924506780c245067891d24506]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 24) (nx := s14_x_4) (dH s14_P 58 134 [0x2e5415e500407b08bac063c0d2add1ddaaaa5a0e5d50e000ef5500e506c03a3ad055dd048f5c3007c32d8cd21a1e2d223b2d21a1120032d8a1add041f1a0d4c0d01e5a00009f009f0377161553a03ef3c3c03dfd3ad3a3a4a002fdfa2c2d2d4a0d0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 78 = s14_d_5.length := by decide +kernel
def s14_d_6 := dS 610 [0xaf3f2145062214f14506dc3f2145060bd214506d6d21450649d6d2145072b1d14506492b1d1450749218450693e21450693e218145072110d4506218110d450749282145075a214506285a214507c0d4921456c0d2181456c0d21814507c0d2814506c0d2821456c0d282145072f2d45052f2d14506c0d2f2d4506c0d2f2d14507c0d2e8e4506ced21405ced2140ea621484d0ea6b6d21505b6d2150ea62e0d145062e0d1450ea72181450ea7281450ea6c0d2145ea64929214564929214507292181456291450ea6292145ea62921450ea72829214563fd292140621425d052921425d068a2145068a29214507c0d2914506c0d2921450736d28214507c0d36d21450736d21450ea736d292145072145c2e0621450803f6a23f21450621459d4f06c0d21451ae072921451ae07782184506c0d7821450778292145072d914506782d9145071dd2145062145035d6782145035d77a2145062869214507c0d692145076921450ea769292145070c2145060c69214507dae214506dae69214507214505ed669214505ed791d21450691d69214507786924506]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 78) (nx := s14_x_5) (dH s14_P 58 1251 [0x44070f440e0410050e0300071f01e027f3e51e8220e040e05a5a05a06df0e5a0404065f4058f4045a58c50995dd5d055a5d1e500d1e0d05a5a4406ff440e0492e501edb00100113310edb54406cfab4420e806cfd8ddb0066d1dda066005e510204e54d441005500400e024f1e1a05ef1024f024f11002244d0a201060f0a3a3a727b70e24112e3a211221122622e00e023fd02e24e5d55d5d062f05df5500d2d7a20d005ff55225542d4421221a1e2d220e3b21a112003b3bd3b233e22e8a1e321ad1a20e321e8a22bd20e321e8aac1a1a045f8a8ad1e2d221220e8a205cf1a1a22b2cbcb22cb77fa211213310ecb522711021ad227213a3a02e21e01202040d4d7310057f013d1211331d4b2132055f0015e23e3a2231eca12d221010e37e0d04e01ef0033e83020010d030055036a6a43e010e01df06a11021105e233223e3a2231e1a1244001232231d1013111e01bf1101bf01bf8b7bddd4a04cf00048f4a02ad6b11d446b77d1d14a4263a3a70e21223322e3a27112441012d1d14a4201e5005544001003300190e5d5008443e013e019f01012a060e06019f61012401dd23e543e21e520a44287c05c12110d1dba0a1dfa12041f1010e21e018f0a2d22c0a2e210e018f20a11212026c22c0fcfc2e010efc2a2a6070d0d725e05e015f3e820010d203cbbbb4a722122332211ebbdbb2272622d4a1dbadd6055dd554e1,0x31e03a3a4e010e031f06a11021e030e01330e0155d5009501e80e02e50e238e21e52ca11201e2331e20e33e2332210e030f21a11200fbfb001a1afbfb77211213310efb571120e077002e50a086f55211412413311e51e0a082f00e4ca5540a0a00770086f700111e02ef1102ef02ef021e100d02df02df226052f66100113310e02df2a2a607bf0e600e2053f22610b12e51040114133431155d5449541e84424228861d1dda0662051f22771eeb22ca0aeb0a080fcc44211213310eeb5221441cc2210e02bf66004d401102bf02bf0110700110002af02af008b6441102af02afdc1e68d22020b881e3a20221e006af201e5029f5d2e5079f077f229b4d0207cf0a064f1e06e2a06000b0dd01e2ad001b0059f054f01e2a6bd6d2a2a606a0b6a6a601e2a100113310e2a5006b665c66122a2a0dc0d5e00e2a06601b00d00e600e028f0e600d4e010e028f02a6070aa00580006efaaaa85405066f1e54849c1e01eaa7e300072f01eaa0e508]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 83 = s14_d_6.length := by decide +kernel
def s14_d_7 := dS 84 [0xd2145062145052d6492145062181450628214506c0d21450621450ea62921450636d21450621451ae067821450669214506]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 83) (nx := s14_x_6) (dH s14_P 58 554 [0x10e3112200210e3be12002331e11e038f2e11e312e038f3322e10e3d0e3d332112e33e1037f1e3092200210e307ee1d1e30d2200210e3111e037f7e17e5b4e1ec2e15b5b1e107ff07cf00067f066f1e11e5bce13e5b901ec1dd04af0dd4c03e17eda1e1ec06ee13eda921d1207bf07af06af065f21e11eda8b2e19c2ddddfa2e28eea20ad0a2caca0a20eea5079fdc077fab4bc24059f421e540a48c7abc2123232122eea592dd1e0a9c29ab41e06e9a06d06add6a6a609a9a62addd9b02b1b0058f051f00e9a2a7b66045f99b0103030103e9a90dddd1016d64c07a2b1b9b9a0dd3010301d12e0dd04ee90e804af088dd808d0e809985abea4d4d0064fcc062f4057f401e54847c1e26e7a27dd7d21a1a721e7abc22b1bddd2056f0b21e7aac776cead211d232d3d2123e7a92dd1e7fa29add32e11e4b10e3de1dddd11330e11e4b1e1d0e3d2e312e4b0e36e11e3d0e3d3112e3112e033f2e39310e305ee14d4d111e31e11e55e15e0c3e1d2e10c0c1e14d4d1e11e52e14a1ddd4ddd45e12e0c59414a5e15ebabe1dddd1e11eba4a3e1dddddddd5e15eba1d1e1]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_x_7 := toC16 s14_d_7
theorem s14_n_7 : 12 = s14_d_7.length := by decide +kernel
def s14_d_8 := dS 6 [0x214505]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := levelStep_fast (nl := 12) (nx := s14_x_7) (dH s14_P 58 32 [0xd1d16e1c11d1d1e11c1c19dddd1dd10e1c9d11d]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 9 := lowSearch s14_B s14_l_8 (by decide +kernel)

def s15_T : Nat := 9290504843165597934
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,2,5,15],[0,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,32,32768]
def s15_QM : List Nat := [1,1024,2048,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 4 5 32 33825 1048575 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 1 2 [0x3e0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 12298392341016521388
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(71777214294589695,3,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,5,9],[0,1,4,8])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,32,512]
def s16_QM : List Nat := [1,2,16,256]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 15 3 4 16 273 4095 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 1 1 [0x0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 9836011877962909872
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s17_B s9_B s9_L (by decide +kernel)
def s17_Z : List SliceD := [(281470681808895,5,[0,1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[4,5,7,23,27],[0,6,12,19,20,21,25,26])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,32,128,8388608,134217728]
def s17_QM : List Nat := [1,64,4096,524288,1048576,2097152,33554432,67108864]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 5 8 256 4311810305 1099511627775 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 := dS 6 [0x214505]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 2 [0x7e0]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 12154274953883855020
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[2,5,11],[0,1,4,9,10])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,32,2048]
def s18_QM : List Nat := [1,2,16,512,1024]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 31 3 5 32 1057 32767 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 0 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 17213583384201326306
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(71777214294589695,3,[2,0,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,6,10],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,64,1024]
def s19_QM : List Nat := [1,4,8,16]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 15 3 4 16 273 4095 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 1 1 [0x0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 12320910682756000508
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,4,9],[0,1,8,10])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,16,512]
def s20_QM : List Nat := [1,2,256,1024]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 3 4 16 273 4095 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 1 [0x0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 9867537350239750384
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[4,5,11],[0,1,3,8,9,12])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,2048]
def s21_QM : List Nat := [1,2,8,256,512,4096]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 3 6 64 4161 262143 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 1 1 [0x0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12163282290579646668
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[2,6,11,13],[0,1,4,8,10,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,64,2048,8192]
def s22_QM : List Nat := [1,2,16,256,1024,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 63 4 6 64 266305 16777215 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 := dS 5 [0x21454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 0 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 12153244848927342540
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,17,21),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s23_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,4,[1,0,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(12297829382473034410,4,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(71777214294589695,4,[0,1,2,4],false)]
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
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[6,9,12,21,27,29],[1,4,17,18,20,22,25,26])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [64,512,4096,2097152,134217728,536870912]
def s23_QM : List Nat := [2,16,131072,262144,1048576,4194304,33554432,67108864]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 5 5 255 6 8 256 1103823438081 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3,4]]
def s23_d_4 := dS 12 [0x214052d52914505]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 5 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := by decide +kernel
def s23_d_5 := dS 6 [0x214505]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (dH s23_P 5 12 [0x4d1033012d10]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def t_T : Nat := 18316763346955796480
def t_R : List Nat := [0,1,2,3,4,5]
def t_E : List (Nat × Nat × Nat) := [(0,16,17),(1,17,19),(2,16,20),(3,19,27),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem t_B : baseOK t_T t_R t_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t_s_0 : SliceProp true t_R t_T (6124988953138320640,7,[5,4,2,1],false) := mkSlice (w := 8) t_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_1 : SliceProp true t_R t_T (6148914691236517205,8,[5,3,4,2,1],false) := mkSlice (w := 0) t_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_2 : SliceProp true t_R t_T (23925738098196565,5,[5,2,4,1],false) := mkSlice (w := 0) t_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_3 : SliceProp true t_R t_T (4785147619639313,3,[2,5,4],false) := mkSlice (w := 0) t_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_4 : SliceProp true t_R t_T (23925738092625920,3,[1,4,2],true) := mkSlice (w := 32) t_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_5 : SliceProp true t_R t_T (18374966855136706560,6,[1,0,2,4],true) := mkSlice (w := 40) t_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_6 : SliceProp true t_R t_T (6148914689804861440,6,[1,2,4,3],true) := mkSlice (w := 32) t_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_7 : SliceProp true t_R t_T (868082074056920076,5,[3,4,5,0],false) := mkSlice (w := 2) t_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_8 : SliceProp true t_R t_T (1085102592571150095,9,[3,4,5,0,1],false) := mkSlice (w := 0) t_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_9 : SliceProp true t_R t_T (6124895494649937920,3,[5,2,1],false) := mkSlice (w := 24) t_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_10 : SliceProp true t_R t_T (864704322795998208,3,[4,5,0],false) := mkSlice (w := 10) t_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_11 : SliceProp true t_R t_T (6148820866244280320,3,[3,2,1],false) := mkSlice (w := 48) t_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_12 : SliceProp true t_R t_T (4919131751843889152,3,[2,4,3],true) := mkSlice (w := 34) t_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_13 : SliceProp true t_R t_T (1085086035219578880,3,[3,0,1],false) := mkSlice (w := 48) t_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_14 : SliceProp true t_R t_T (18374966859414961920,9,[4,5,0,2,1],false) := mkSlice (w := 8) t_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_15 : SliceProp true t_R t_T (723401728380766730,4,[4,3,5,1],false) := mkSlice (w := 1) t_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_16 : SliceProp true t_R t_T (5787213827046133840,5,[4,5,3,1],false) := mkSlice (w := 4) t_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_17 : SliceProp true t_R t_T (868082073854803968,3,[0,4,3],true) := mkSlice (w := 34) t_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_18 : SliceProp true t_R t_T (1080880403243335680,5,[0,1,4],true) := mkSlice (w := 40) t_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_19 : SliceProp true t_R t_T (17294086455919964160,5,[4,5,0,1],false) := mkSlice (w := 12) t_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_20 : SliceProp true t_R t_T (844437815230467,3,[0,5,4],false) := mkSlice (w := 0) t_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_21 : SliceProp true t_R t_T (5764695485306654720,4,[4,5,1],false) := mkSlice (w := 12) t_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_22 : SliceProp true t_R t_T (71777214277877760,4,[1,4,0,2],true) := mkSlice (w := 32) t_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_23 : SliceProp true t_R t_T (4222189076152335,5,[5,0,4,1],false) := mkSlice (w := 0) t_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_24 : SliceProp true t_R t_T (14757395258967641292,6,[3,4,5,0,2],false) := mkSlice (w := 2) t_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_25 : SliceProp true t_R t_T (14699973487531969536,4,[4,5,0,2],false) := mkSlice (w := 10) t_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_26 : SliceProp true t_R t_T (11574427654092267680,4,[4,3,5,1],false) := mkSlice (w := 5) t_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_27 : SliceProp true t_R t_T (4294901760,4,[0,3,2,1],false) := mkSlice (w := 16) t_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_28 : SliceProp true t_R t_T (3674993371882992384,4,[5,4,0,2],false) := mkSlice (w := 8) t_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_29 : SliceProp true t_R t_T (1085102592318504960,6,[1,0,4,3],true) := mkSlice (w := 32) t_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_30 : SliceProp true t_R t_T (18446462603027742720,6,[3,0,5,2,1],false) := mkSlice (w := 16) t_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_s_31 : SliceProp true t_R t_T (4222189075169280,3,[1,4,0],true) := mkSlice (w := 32) t_B s0_B s0_L (by decide +kernel)
def t_Z : List SliceD := [(6124988953138320640,7,[5,4,2,1],false),(6148914691236517205,8,[5,3,4,2,1],false),(23925738098196565,5,[5,2,4,1],false),(4785147619639313,3,[2,5,4],false),(23925738092625920,3,[1,4,2],true),(18374966855136706560,6,[1,0,2,4],true),(6148914689804861440,6,[1,2,4,3],true),(868082074056920076,5,[3,4,5,0],false),(1085102592571150095,9,[3,4,5,0,1],false),(6124895494649937920,3,[5,2,1],false),(864704322795998208,3,[4,5,0],false),(6148820866244280320,3,[3,2,1],false),(4919131751843889152,3,[2,4,3],true),(1085086035219578880,3,[3,0,1],false),(18374966859414961920,9,[4,5,0,2,1],false),(723401728380766730,4,[4,3,5,1],false),(5787213827046133840,5,[4,5,3,1],false),(868082073854803968,3,[0,4,3],true),(1080880403243335680,5,[0,1,4],true),(17294086455919964160,5,[4,5,0,1],false),(844437815230467,3,[0,5,4],false),(5764695485306654720,4,[4,5,1],false),(71777214277877760,4,[1,4,0,2],true),(4222189076152335,5,[5,0,4,1],false),(14757395258967641292,6,[3,4,5,0,2],false),(14699973487531969536,4,[4,5,0,2],false),(11574427654092267680,4,[4,3,5,1],false),(4294901760,4,[0,3,2,1],false),(3674993371882992384,4,[5,4,0,2],false),(1085102592318504960,6,[1,0,4,3],true),(18446462603027742720,6,[3,0,5,2,1],false),(4222189075169280,3,[1,4,0],true)]
theorem t_Z_ok : ∀ s ∈ t_Z, SliceProp true t_R t_T s := by
  intro s hs
  unfold t_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact t_s_31
  exact absurd hs (by simp)
def t_C : List (Nat × List (Nat × Nat × Nat)) := decC 953 [0x602312320210400,0x1060231221332240,0x1207026224104304,0x432410202120312,0x1004003070262241,0x4107026224103204,0x1150702622410323,0x17021332026021,0x2002604223002601,0x622512433380411,0x600c00b00a009007,0x1003002604023202,0x260312320210300,0x2231031230041220,0x4235033214e00d05,0x612400430380702,0x48061240031338,0x3800f07614303124,0x430310430312400,0x1132010141032,0x4003103804023122,0x200422310200612,0x22023214e042131,0x2112502001607114,0x1602422430310400,0x3240048032210322,0x3001600207312104,0x2300541211300350,0x1130035052231030,0x2112502101215432,0x211250210160303,0x3321125021316043,0x4800314322112504,0x380312430400310,0x1140048031043040,0x4303104806334305,0x323432410712400,0x3248005104172241,0x4324807124003134,0x14024e0762313400,0x8020112160364332,0x4807324105124004,0x13e0732410321422,0x10112162110032,0x4e00500614201002,0x2171730653401400,0x18100130015020,0x5104313800a10911,0x24332800c10b1603,0x6024233214e051,0x3123805224332806,0x422430210622540,0xe07402025403214e,0x4e07402025433214,0x180740202412321,0x803121000710d131,0x3213e03104334303,0x423311200540423,0x213e031043310038,0x1604001e16034233,0x33214e0320160100,0x214e006071160242,0x3214e07024235403,0x3400280702423543,0x24234003214e031,0x7024234033214e07,0x7024235003214e0,0x211004e031010028,0x1033214e07024233,0x512433480702423,0x1038032313174210,0x4233213e06514333,0x34e0402320200543,0x28064364032142,0x6003214234e04304,0x210320430210640,0x51240028054221,0x4003112804223022,0x311200532410280,0x4034233213e042,0x4233214e04223132,0x34103214e0712403,0x8031043328010342,0x4121003805403112,0x5034233213e0631,0x1110038043121320,0x2804312002006334,0x3421100380320100,0x28032210028063,0x6421004333805421,0x1d11014233213e0,0x614231033214e021,0x7634231033214e07,0x742100312433480,0x1240028052231228,0x3103803121002803,0x2023213e0430312,0xe065143031238050,0x3123805032023213,0x430312280632423,0x212024e043241021,0x4134003806406003,0x15432023213e0631,0x8041043021020213,0x4003806024323123,0x312320280312432,0x8031040028030110,0x3001d13124003103,0x14e0632410312380,0x214e076241020232,0x3214e07624122023,0x12024e0702412202,0x2031038060061032,0x1605224302803123,0x2114123214e0102,0x1113143031028054,0x3806105314203802,0x1211250631420100,0x8063142021338040,0x3103806105314223,0x1422100380631422,0x20040221125063,0x2504023222004332,0x1210432380403211,0x8063121040038063,0x4132806312134003,0x24032113214e0532,0x632114033214e071,0x3103805223102807,0x402213200632522,0x213e063121310038,0x4004303805404023,0x1321400430380311,0x106324004303800f,0x4323106224104303,0x35433213e0622410,0x214025403214e050,0x7124025403214e07,0x7214105403214e0,0x807214125403214e,0x4003804313104303,0x433210200631403,0x3138061240043338,0x4123222006023134,0x1380612502432380,0x3231338060243231,0x5024332103006024,0x300612432313380,0x3241031051243320,0x6401004323803234,0x380612400432380,0x43238043231140,0x3204324003803134,0x7214025433214e0,0xe07124025433214e,0x4e07214105433214,0x2380721412543321,0x1343238064031143,0x6023134323806423,0x380642320432380,0x8031110065143210,0x4003806315124003,0x2410320310633511,0x1064010031238062,0x3113806224103233,0x2400312380640100,0xd161240031138061,0x4123213e04223002,0x632410400380621,0x38065131340038,0x3124003806413124,0x532500410380642,0xe07633214004024e,0x3807633214004124,0x2410380632410321,0x5332041038060253,0x4e06225324103806,0x380763321400401,0x4104e063241042,0x4104223807633214,0x632410100380632,0x7216401003214e,0x3214e05224301003,0x3214e0721612400,0x3214e076340140,0x4033214e07234015,0x14023214e0721612,0x25003214e061162,0x4025033214e07214,0x602412312380721,0x214e060241231138,0x2031d17216431003,0x7124025003214e0,0x214e062241231238,0x3113807124025033,0x2100412380622412,0x805034023213e031,0x3214e03114121003,0x3214e0721410412,0x103213e070062141,0x4101033214e06214,0x6214123214e0721,0x8060242231238070,0x3123806024223113,0x2422311380612422,0x1038041220020061,0x3203103806113203,0x11005003214e0612,0x211035003214e072,0x7211005033214e07,0x380642100311380,0x2010038064051132,0x6123201003806113,0x14e0642100321380,0x214e074062110032,0x1023007236411033,0x2542213380522432,0x102012e04311e163,0x2023e05102022e05,0x411300250611402,0xe04023202d130315,0x4023e06512124003,0x14004013e0631400,0xe05114034023e063,0x4003e06124024033,0x2400410380651412,0xe06124024003e061,0x4103e06124024103,0x34014133e0103402,0xe06334014133e062,0x4123e06411034103,0x3531410380631400,0xe050043241038050,0x4103805125314003,0x2403410380503411,0x8050041141038061,0x4004e05004224103,0x1033e0712402531,0x4021021338063140,0x7234015314004e06,0x7411005314004e0,0xe074210052241048,0x1003e06124034003,0x210211480612400,0x4021021348073164,0x6401001034e07316,0x16215401004e0721,0x336534014004e073,0x7026534114104807,0x761422100410480,0x807026335234014e,0x3013506225334113,0x5124032e0542211,0xe074210053141248,0x1033e06124021003,0x5124024e0612402,0x5124023e074210,0x7022135224124806,0x100213412420480,0x33e01024034023e,0x1002134806024101,0x21001033e0712420,0xe06421001013e064,0x3e00816004214233,0x4213e0612403421,0x1250043138010341,0x3806125004213e06,0x210380600510431,0x2251043138063154,0x6125034213e00e16,0x13806104211033e0,0x3110038064210043,0x6211004213e06534,0x13806534211033e0,0x8042311060221343,0x6004233213e04331,0x32806125402023e0,0x402024123e051043,0x1106014233213e06,0x6125422013e0420,0x8031318031343328,0x4233e06215124333,0x2433400380611502,0x806024234033e061,0x1003e06124331003,0x2433210380602423,0x806024231033e061,0x3213e06124332133,0x2122023e0610423,0xe06402121033e064,0x4332806124233213,0x6124232023e0323,0x232e06025124233e,0x4302804301805124,0x3213e0410180433,0x234013213e042340,0x4211105224132804,0x13e04234103213e0,0x233213e042341232,0x4122803231105004,0x3411280320110531,0x2028054231128053,0x5104233213e04333,0x3213e0433100280,0x34233213e042310,0x3e04333124003801,0x32023e0423202410,0x3310031238041242,0x3e06124034233e04,0x14232e0103423410,0x806514231033e010,0x4233e06514332133,0x2023213e0621103,0x1228054231228064,0x6422023213e04323,0x22806102023213e0,0x213e043211032331,0x5314132805402023,0x2023213e0430110,0xe02024103213e040,0x3102804122023213,0x5102023213e0312,0x213e02021003213e,0x5314202805402113,0x13213e0531422280,0x114033213e054321,0x2132805312102802,0x5435403213e0531,0x3021020051243028,0x3202003114302804,0x200422312200412,0x212e01001d143020,0x3e04324202105433,0x2430280540400321,0xe05404103213e041,0x3213e05404123213,0x433400280540500,0x2043128031343128,0x4332804332102803,0x12e0511433280213,0x8010043128054032,0x2134312804312102,0x1432280502432280,0x28051243228051,0x5434003213e04324,0x23213e0432410280,0x434103213e054340,0x2805434123213e05,0x432313280432311,0x2043228032343221,0x2805435103213e03,0x432210210432100,0x13212e053240028,0x3212e04103202104,0x12e0323410210503,0xe032040028050032,0x3213e06234003213,0x1003213e0402400,0xe06124003213e064,0x3213e04014003213,0x24003213e0400410,0x1128031241028041,0x6234013213e04103,0x12e05004013213e0,0x104013213e040332,0x3e06214033213e06,0x23213e0612403321,0x431003213e040340,0x3e06114023213e06,0x23213e0402410321,0x4023213e040241,0x3112804123122805,0x280422300200412,0x24103213e051242,0x2804124103213e06,0x420311280312420,0x213e01034103213e,0x4223122806024123,0x1210200422311280,0x1020043131028043,0x2005302102804322,0x320310280402210,0x202105005103213e,0x6003211003e02103,0x32805001033213e0,0x8043221320054231,0x1003213e05023132,0x280541312280503,0x8054032028031110,0x4322002005423202,0x213280511320280,0x28051232028053,0x6411003213e03211,0x33213e0422100200,0x411033213e062110,0x2006421033213e06,0x1312400380422102,0xe064031131238031,0x2023e06402012023,0x311400380610201,0x8065331140038065,0x3113806524103113,0x25402013e0622540,0x806402014123e061,0x3113806403114223,0x14102013e0602543,0xe06024122013e062,0x3113806524122013,0x14002023e0642500,0xe060054131238062,0x6125422023e04031,0x23e0642312412380,0x231003e062110020,0x6122024103e05215,0x23e0322312400380,0x1110038041220221,0x6004113123803124,0x23e0602413312380,0x2231238065241020,0x6524122023e06514,0x23806214122023e0,0x122023e061142231,0x6421003123806024,0x12e0602213312380,0x124032113e052340,0x3806532114033e06,0x1100380321100422,0x4010032238065332,0x3e06124003223806,0x322380653212400,0x124002123e062241,0x3804122124003e06,0x24033e0410422322,0x214032123e065321,0x3806124032123e06,0x2322380602412322,0x4210032238061142,0x2e06411032123e06,0x4034122e0403402,0x4012e04004022e,0x4001e04031002e04,0x22e0642100412380,0x804004122e041040,0x1002e06401002103,0x33804001002e0402,0x1140038064010021,0x2e05104012e06205,0x4114032e0541103,0x114022e05124022e,0x3806225124003805,0x413380621512400,0x1240042038061240,0x2103805431002e06,0x2400213380612400,0x102e04134012e061,0x2e01034102e04014,0x500410280531400,0x124002e050341028,0x3806224104003805,0x11002e0622413400,0xe021340042038040,0x5401002e05421002,0x34003805411002e0,0x5121340038021021,0x3806522134003806,0x410380642502213,0x214004123e053150,0x2e06421004103806,0x522410280532400,0x4021028042241028,0x1003e04114102805,0x210410280631400,0x4103804034002e,0x6215401003e05225,0x3806401001033e0,0x1032e063254021,0x3806215124003e04,0x100380602522410,0x2241021038062241,0x3e06234014003e06,0x14003e0653401400,0x104014003e063340,0x3e06534114103806,0x420380103400410,0x42241038021341,0x3e06411004003e01,0x34013e0633523401,0x234011003e061352,0x3e06334011003e06,0x1413380653401100,0x3141310038050253,0x3e06215124033e06,0x34023e0612403402,0x115214023e065140,0x3806024122103805,0x31003e0602412213,0x2141210038062154,0x3806224121003806,0x2213380622412210,0x1052241238062241,0x3801004124203806,0x24102e0213412420,0x8021010041238050,0x4022e02131004123,0x6421004023e0103,0x123e060221341238,0x5214103e06214104,0x6214101033e0600,0x103e063351142038,0x4201003806235014,0x612420213380612,0x2038021142010038,0x2134203801002134,0x6421034103e0641,0x2038064221342038,0x5214123e06022134,0x3805014122e0600,0x242238065142210,0x6014121003e06125,0x23806215024123e0,0x2210038060051242,0x6421004123e06124,0x32e0602213422380,0x3154210038054010,0x2e06225421003806,0x2542100380102403,0x8062154210038052,0x2113806421002103,0x2100212380642100,0xe064210021338064,0x2111003801001032,0x643211100380633,0x3e06315401003e,0x5431003e05415401,0x602543210380542,0x1338050253121338,0x5411033e05025412,0x600541213380623,0x33e06215421033e,0x5421032e06315421,0x4101104234212e0,0x34212e04004212e,0x4312804104212e04,0x12805004212e0500,0xe05034212e051043,0x5204312805104212,0x2101105432122e0,0x34212e01004212e,0x4232e05004232e01,0x32e05034232e0501,0x804233212e051042,0x4232022e04333122,0x34232e04234012e0,0x122e04234102e040,0x2e04231002e04234,0x12e0312180103423,0x3218043118020232,0x3212e04003212e04,0x11804123212e0410,0x103212e032018031,0x3212e01003212e05,0x22802012022e0103,0xe04002012e031131,0x5433112805402012,0x14122e02014102e0,0x2e050031128020,0x2e05203112802011,0x5402022e0523103,0x422022e05412022e,0x3122805122022e05,0x22e02022122e0322,0x8031241128040020,0x2024102e04133122,0x22102804122022e0,0x122802021002e031,0x2802114032e02133,0x322410280322400,0x32122e04002122e,0x3222804123222804,0x22804122122e0422,0x801032122e021332,0x2804021e05314002,0x511400280510400,0x101e04121e04011e,0x4102805224002804,0x280413400280400,0xe021040028040042,0x2802134002801031,0x5214002e0531410,0x4221028041341028,0x4122e05422132805,0x2804004102e0502,0x8010041028041042,0x5304112802134102,0x11002805334012e0,0x1128050041128041,0x2805214032e05204,0x540213280502413,0x134122805114032e,0x4122804131002804,0x280522412280502,0x804024122e041242,0x4122102804121002,0x14102e0213412280,0x102e051142028052,0x2804124102e05014,0x213420280100420,0x2310028042110028,0x4222805214122e04,0x2280511422280502,0x8042210028051242,0x5411002805311002,0x1001e0521100280,0x1010028052210028,0x1002802111002802,0x2e0213100280212,0x805231002e052110,0x2102132805432102,0x12132805211032e0,0xe001050221328054,0x3211e04231e04211,0x21802021e02011e0,0x804001802121e032,0x4121804131804111,0x180422180420180,0x8021318021018010,0xe00]
def t_t : Tabs := (t_C.map (mkCut true t_Z),[],[[]],[17,20,21,25,27,28,31,32,33,34,36,37,40,41,42,44,49,52,57,58,59,60,62,63],[0,1,2,3,4,5,6,8,9,10,11,12,15,16,18,19,22,23,24,26,30,35,38,39,43,46,47,48,50,51,54,56])
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t_tp : TabsP true t_R t_T t_t := mkTabsP (cutsGood t_Z_ok (by decide +kernel)) (by decide +kernel)
def t_PM : List Nat := [131072,1048576,2097152,33554432,134217728,268435456,2147483648,4294967296,8589934592,17179869184,68719476736,137438953472,1099511627776,2199023255552,4398046511104,17592186044416,562949953421312,4503599627370496,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904,9223372036854775808]
def t_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,2048,4096,32768,65536,262144,524288,4194304,8388608,16777216,67108864,1073741824,34359738368,274877906944,549755813888,8796093022208,70368744177664,140737488355328,281474976710656,1125899906842624,2251799813685248,18014398509481984,72057594037927936]
def t_C16 := toC16 t_t.cuts
def t_K16 := toC16 (t_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem t_cfg : DagCfg true t_R t_T t_E t_t 953 953 4294967295 24 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,65536]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) t_PM t_QM t_C16 t_K16 := mkDagCfg t_B t_tp (by decide +kernel)
def t_P : List (List Nat) := [[6,20,19,85,17,46,16,31,76,58,108,64,82,386,378,98],[104,75,13,41,81,18,80,96,47,36,12,26,97,4,10,106],[21,38,83,51,53,79,14,7,3,105,401,86,211,646,127,175],[318,323,24,658,603,39,155,55,34,789,4095,4123,4126,4140,4141,4142],[4145,4152]]
def t_d_3 := dS 95 [0xb72f279143938b813d4b86dd23b4d4d98a83464d980ed3488e16fb4a6df8604b9c84858414d16fb439b85b5843938b892d4b8489bd3439b814d3438116d4a4985ba858492dc1d034389892da8458d98a8349814da834]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_3 : LevelN true t_T 3 t_d_3 := levelStep_fast (nl := 0) (nx := []) (dH t_P 953 4 [0x1f001f000f000f]) t_cfg (LevelN_nil true t_T 2) rfl rfl (by decide +kernel)
def t_x_3 := toC16 t_d_3
theorem t_n_3 : 19 = t_d_3.length := by decide +kernel
def t_d_4_0 := dS 600 [0xc848186585b948135853814d160514d1996053914d163514d1a8635c814d1605487916f95f0d14d16058816d1d585f0d1dc2f605716b03f58516ac4f035169c4f0353938b814a5b811e505853938b86b55b8c8509bd5b8a8e50585b81a64a05b85b6058539b87f9353938b87585b8709bd3538b892d60539b892d035b892d0ab35b858d6035b8486f93539b8483585b814d6035dbe164a051cc2f6058548d16f9351654f60353860d1a84a5381676d4a59be164a05b43f16035a6d65c035161c4f0353816b2d4a57be164a05393815c4a5116d5f93538116d5585116d4a0354de164a051c1d4a03538981a84a56bc1d503538986ba85598f864a0598724d0585985b605857c1d03585987a8f93538987a8585389892d6059a9892d0359892da803558d98603548986f9354898a835859814d603581df0d9805859a41d14a0541d1a85f9541d1a84a056841d65f956841d64a05c872d6085853de164a0528f6d7a835288814c35eb2816351064f5035b8706ed352898a8c9e3528984ba8352898f8a8552898a9a835482898a835289888a8352898792e3528d4e80da83528780da835d8f1d78635d86a5e035d878f860518e791605787c1d035487898a835786bfd035d8d96e835d89ad96359ad9980835d882dd9605d8d9607ed5d87882d605]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_4_0 : LevelN true t_T 4 t_d_4_0 := levelStep_fast (nl := 19) (nx := t_x_3) (dH t_P 953 43 [0x3c4f0d3bff3b9fd3c1f03c1f3c2f005f3c1fd3c0f3c1f005fd3bcf3bffdd3b3befeb0ed3bcf3bbf3bcf3bbf3bdf002f3bcf3bbfd3bbf002fdd3bafd3b9fd]) t_cfg t_l_3 t_n_3 rfl (by decide +kernel)
def t_d_4_1 := dS 600 [0x482116d3522cc1d53524bc1d03551d298a835389813d6059813da8035d4d986035682c1d08352f8c1d50598f87ee6052a9c1d0352985ba835cb987a835482c1d0354829879a8548298a83b5482134f03509d29879054870d98a83509d70d98035298779a8568d987a835288c1d03581dbdd9803581d298790581d70d98035482980ed354829892e35bb9849e035bb7c1d03548bb98a835bb980ed03509dbb9803564d987a83581d64d9803548298b0d35a6de0e603538662f160538ebd14a053814fe4a0538a6d1605d8679d05851637d32d05160d4f035381a865fe51a86bee4a5381a8632d5a1d1632d0538ebd6b505109e60b0538fbd16085a1e6b1605c888e160551d16fb585a6d686f93538681632d5a6d686035d8686f9356861ad03538686b60851f8632d05ded14c5f95ded14c4a05ded164a0518683d05851861ad03538b914a0538b96b505b9c8080585b9c84b0585b9c84ee505b9c8d1e0585b915d1d585b9c888058538130d4a05a1e5b1605382f160585395b16585fb2f16058588d16f935f34f16035c34f160355b1a865855b6b1605b9c87058538a1e160592d1637d05393892d165044f160359a3f160353892d1a865a1d92d16053858d16053958d163558d1a863558d791605384816f9548169bd354816fb585481603e35]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_4_1 : LevelN true t_T 4 t_d_4_1 := levelStep_fast (nl := 19) (nx := t_x_3) (dH t_P 965 31 [0x3c8fd3bdf000f000f3c7fd3c5f4b4b00bf00bf3c6fd4b3c5fd3c4f3c2f009f3bdf008f3c4f3c1f009f3bbf008fdb3baf3c0f3c3f]) t_cfg t_l_3 t_n_3 rfl (by decide +kernel)
def t_d_4_2 := dS 600 [0x381e7d18d051e7d18d03c5d4d118d03561e1883d035ece1883d035c9ece88035c92564f035c920a4f035c9614f88035c961e88035eb61e18035eb9a2f18035ebece1803598d19b4050cd19b405c921a4f035c922a4f035d820903b5583fc92035d82090fa567deb2791586eeb27945279184aae5288e14fb5a6d2f840510d41ad035214d14fb537e61e103538bbd1605381a86e3d5a1d16e3d053815d2f6053938113d6538113da865a1d113d60538d4d160539d4d1635d4d1a8635d4d112e6051f8e7d605d4d1f86051f84d2f6051f86e3d05d82bf8605d82b60fa59ad2f85059ad2a90359ad2b7d035b9eb20359ad28803561e13f2f0355b1cc6059ad27035482f6da835b72f482135b9c848235eb279165b948279156dd2163b5b948213b5278d791a8539482a8d35253f4821353909d27915482184c35b94828935eb70d1635b94870d13570d78d1a8355b16bd6053981d2791508e79160564d10ed63539b851d2353938b8cc5538b813d60539b813d035d4db86035b92bfd0357a6bfd035271d2f03539b825b3539b87aa35b8482abd35b8486dd23539b86dd23539b848279539b84823b5b8278d790539b84870d35b870d78d03539b82779539b870d735b8288d1d35b82db2f035b86dd2035514f6bfd035b8bb78d03539b864d735b8b948235]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_4_2 : LevelN true t_T 4 t_d_4_2 := levelStep_fast (nl := 19) (nx := t_x_3) (dH t_P 969 24 [0x3c6f3c5f3c3f4b3cafdb3c8f3c5f3cbf3c4fd3c9f8a3c7f00ed0b0b3c2f3c9f001fd001f]) t_cfg t_l_3 t_n_3 rfl (by decide +kernel)
def t_d_4_3 := dS 48 [0x223d89d85d359b489d85d35d8eb9a2f0351f8e7d18d0521f823d89d51f89b489d5d867d20fa562d1a61e035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_4_3 : LevelN true t_T 4 t_d_4_3 := levelStep_fast (nl := 19) (nx := t_x_3) (dH t_P 972 0 []) t_cfg t_l_3 t_n_3 rfl (by decide +kernel)
def t_d_4 := (t_d_4_0 ++ (t_d_4_1 ++ (t_d_4_2 ++ t_d_4_3)))
theorem t_l_4 : LevelN true t_T 4 t_d_4 := (LevelN_append t_l_4_0 (LevelN_append t_l_4_1 (LevelN_append t_l_4_2 t_l_4_3)))
def t_x_4 := toC16 t_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_n_4 : 308 = t_d_4.length := by decide +kernel
def t_d_5_0 := dS 698 [0xb87839e6036d8b87860367816b2e036b87868b03639b8787036b87870ab36b848786036b87888603648d7816036789824d50361cd9865036986a5e50369a7898080367898c1d503654e9865036387898a85367898a85e8367898a80803672d7898a85367898a8596d36781c1d50367898f8650678984c50369a7898703678987a803648789860367898b0d50366be7816036d87865c0367898b2d5036d87853d6036c5d25b1406d82d94e836d882d2140682d210950682d2881406d882d2d9406d82d9407ed638d9160b36d9160b03638d9165e8638d9160836d91608e836d8d96035d8d916036d9f6d6503616d94f50369ad9160836d9e9d65036d91642d036d916bcd036d91608ab36d980d65036d9168b036b9d915036d98816036b8d960803638d9986536d99865e836d9986080369ad9985036d998a85036d9987603682dd916080682dd9986506d9160807ed6d9986507ed6882f82d165061682e507ed6d87882d2406d87828d9436d878d960367882d1608067882d986506d916b5e03601d78108036d87a6035166b4f50361c3f1650367a1f865067a14c50366fd165036487a16036b87a608036b87a12d6036b84ce65036b87a760364ce1650367a98a8503621f822d506482122d0367a82d165061de16503682d2122d506d9130d5036d86c40aa36d86c4f5e03644d21c8d03644d21090364821c8d036]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_0 : LevelN true t_T 5 t_d_5_0 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 953 102 [0xe43c1f3bff3bcf3c1f1d13c0f1d01cf10d13bef3bbf3baf42422423bef04d3bdf43bbf3baf001e4006b000bf00bfd3bcf00bf042201bf04201b1b42019f8c4db43bcfd017f016f1d21d13b9f6b3b9f6b00d12444e064604baba4600ff00cb]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_1 := dS 695 [0x865062898a96036289818a8536392898763628987a83528987a803628987a86364828986036289888603681d289870362898769d036289871a83628981b2d536482f281503641d281a8536286b2f16536284cd1a853672d28160836b82898703673e281a8536b3d289de60362880da853528d4e80d60362880d1a85362871a8ab36b3d287603628780d60361fd2816036b82880d5036b82870ab3616894f5036685af86506685aa96036686fd650365a1f86506685a76036485a16036b85a76036281b8d608062871b8d6065a1b8d650628155ea863638e16503628130d08036287130d036d8782f8406f53f482103618e279140601d287103662d7860351cd160b0361cd16080363c3f1608036b3e78608036d8786e8036d878694d036d87872e6036d87868e2f0367872e608036d8ec78603678f9d608036d878996036f1d78160836781608d1d3616a5e08036160b4f5036d89a78603678a8d6080364be78603554e160803654e1642d036b3d78608036d878a8603678f6da8503673e78150367880da85036d8c8786036781603d03651d7816036d868786036781f8608067814c0803678184c5036c97865036b97d3f15036785b160367888d160361fd7816036394878163648781a8636487879160648781603b64818e16036787791606b87860b036786b2e035b8786b2e036b878642d036b8786af2f036b848d786036,0x2898f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_1 : LevelN true t_T 5 t_d_5_1 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 962 66 [0xdd3c9f2021f3caf3c9fdd0020fd00020f43c7fd40ed7601ef64003c3f3c2f5e43bef6beb4eb43c5f403c4fd41bd3bdf5e41b6b6b3c3f6bd4418a01df3c0f3c2fd8a4e4]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_2 := dS 699 [0x2804d1a8536281a868b366828168b362814c08352814c60836281a867b36281814c536c92816536d0e2815036b928108036b9c8285036b928195036b9281d1e036b9dd3f15036b9281a8536b9288810362888130d036285b160362871acd63628716abd3628f6d76036287f9d603671606ed3639287de1636392888d16362888d16036ec2871a8362871a89936392871a8362872c163628716fb3677d716036bad7160362871f860628714c036b92871036394828163648281a863649482816364828181636482879160648281603b6287791606392888163628881a863668288816362888168936fd3f716036eae28716362871692e36287132e606b81506ed36b8282c6536b8284b6036b8682860836b828f86506b828a9603639b82818536ecb8287036b82879903639b828703639b8287636b8287a8636b848286036b8288860362817cd6536c9d28160836281f1e65063928112d63628112da863648d281603641e1a8653641e716036b841e7603641e112d6036281a816d53660d281a8083660d2871a836281a87bd5362871676d36281676d083628716efd3628161f2fb2d362816b2d083628199b2d53615c506ed3639281b2d53628116d503630e287163628716b2d365ad2898a85362898a886d536281a84c53628981a80836c82898a853628982c653628984b6036289819a853668289860836682898a8536]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_2 : LevelN true t_T 5 t_d_5_2 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 973 50 [0x2443d2f3d2f8c0bc7b3d3f3cffd3d2f03caf025f3d1f0fadb3b3c9fdb40dd03c8f3cffd1e023fdec021fba0b2400021fd3c9f23cdfd3ccf3cbf]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_3 := dS 698 [0x986b5036986ba85036fbd9865036c8986080586c8984b60586986be2f50586689865f936689864a03698fdd6503698f865058698a96035861a986505869876f9036389876058698799605869a98703586987a8035869892d6035f0d987605864898603586988860358681d9870358698769d03586c89876058641d165f90641d164a0541d160805869a41d15058641d1a8505866841d65058641d1865058641d716058641d9876058672d165f93672d164a03672d1608358672d6b65036c872d650586034f1650363de1650586c8cdd650586782f1650586ebd2815036281acd60836f1d281608363928cde16362814bd642d362814bd6083628f6d1a85364ad281a85361a89956ed361a8656ed36a1d281a89956281f1ea8656281bc2fa8636281a86c9e36281a860b36d8281a8636ec281a80836281a899083628d7d1a8536281a8642d36281686d0836082f28165362816cee53628f5d2c1636872f2816536282c1608362819ee653639284b1636284b1a863651d2816036284b2c1636284b16fb3628d3d1a8536284b2f1653677d160803677d4b16036bad4b160362819165fb6bad191650611d2816083638a0e16506a0e1608036d86828163668281642d3668c8286083668281960836281f86080639281f8656281f8a865668281f8608668281608fa63928a9163628a91a863628a91f860628a9160fa62804d160836,0x981a84a03638986b65069a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_3 : LevelN true t_T 5 t_d_5_3 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 980 118 [0xd3e0f3d8f13e9f3e2f02bf3e1fdd3e0f03d5f3d7f3d6f3e8f00d0e03e4f3def03e3f3e2fdd3e1fddd3e0f3ddfd016fdd00d2e011e03dbfddd00d03d9f3d7f002af03daf3d8f3d6f2e0220ddddd010010e03d4f1003d5f08cdd8c0443d3f3cef223cdf3b9a006b03d1f20e4223ccffa2fadb028fdb3cbfdb]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_4 := dS 697 [0x81816358614d160354814d16036487916058648716f93648f0d160586714d160367791605867160413f3633e7160586716f9a0d368816f903638881605868819960586c88816058681df0d16058671dc2f6036a72f71605867165f2f058638b8164a06b81632d03616b2e0358639b815f9363938b81558639b814a036b81509bd36b814a0ab36b880d50358638b86b6506b86b60803639b86b5036b86b50ab36b8c8608058639b8c850586b8c850ab586b81864a036b87fd65036b81a650586b876f903638b8760586b87996058639b8703586b870ab3586b892d6035b8f0d760586b848603586b88860358638145e6506145e608036145e9965061845e650368ad160805868ad186505861656ae5851b0d64a0361b54f65036dbe16505866bb0d65036c8b0d650586112d6f903638112d60586112d996058648d160358660d124d50586d62f16505863860d164a0660d1a85f9363860d1a8558660d1a84a036167bd0805867167bd05861676d5f936381676d55861676d4a0369be1650586167f2f5058638165c4a06165c32d0366be160358616a2e08058616b2d5f9363816b2d558616b2d4a0367be1650586161edf903638161ed05863915c5f936393815c55863915c4a03615c509bd36116d50358698124d50586989c6505864de16505863898164a0698679d505869a9814a0361c1d503586981a85f93638981a85586,0x4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_4 : LevelN true t_T 5 t_d_5_4 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1004 213 [0xd0dd8a8adddd8a3fef3dcffafa51e0fa8adfa08a414f8ad8a3b3b8a0e3b8a8a08a3b3b8ad6b3dbf412f00d3bd40ef404f3b4beb0dd407f40ef40cf406fd403f040bf405f0402f3ecf00d40cf404f1ebd403f00402f3eafd8cd409feb7ebdeb407f400feb406f404fddd403f3fffd02df402f3e5fd0e1ddebebdeb00eb1ebdbadd0beb3b1000e44e20e13fdf4b4b1e0d18c8c3b3fbf3b3bddd3f9f3f8f23f0f3f9f3effd3eef3f8fd02cf3f7f2d23f3f4b3b3f1fd0dd3f3fd3f2f4b4b00d0e3b3f0f3f1f3effd3eefddd3e7f102bf3edf3ebf3e2f2d3e1f3daf3ecfd3eaf3e5f3e4f3d9f13ebf3e9f3e3f]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_5 := dS 688 [0x189e65058619967b058601d14a03514c5f93514c4a035ded14c5058614c65f93614c64a036ded16505863818164a0618165d1d586163fe5058638186b6506c8186080586c84b1860586d3d18650586387fd165061a165f9061a164a051a160805861a39d1605865b2f1650586c88818605861a88160586d818603586b915f903638b9150586b914a035b910803586b96b5035b9c850585b9c8150586b914ee5036e6eb9150586b91d1e03586b9164a036b919950586b96b65036b9c865058614ee65036e6e1650586b9c81850586b91a150586b988103586130d5f903638130d50586130d4a035130d0803586c8130d50586c81830d505861a130d5058688130d03586fbe16f90368b2f16f903638716f9063871626e067124d605863802d1605865b16058575b160586385b1605867160d1d5867166f2f058671637d0586e9d760358639716f936393871658671609bd36b9d716058688d16035867160ffd586780d6035861fd160358671a86f9363871a86586a1d71605863876b16067160fb586d3d7160586716003e36716050d586c8718605861a7160586b971035867130d035863892d16059a92d160363992d1603692d160ab3692d1a8603658d160354816f9354816f9036384816058648199605863948163586481a863586486b16036c8481605864948163586]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_5 : LevelN true t_T 5 t_d_5_5 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1053 284 [0x1e2111e2443f0e11e2442f0e211dd1441f1d14b3b43ef436f11413f438f43df143cf443bf3b109b9b0e0409f02109b040437f41cfd04bd0043ef43dfd032f032f08c1e0032f0043cfd032f032f3e0032f8c8c031fd00d031f43af8c439f031f0031f42cf00d438f00d04bd00031f437f008c0d041bfbc00436fd030f030f070e07008c007b8adb3b3b08a420f0e3b3e7f3b8a433f42ef8a42df408f3e6f8a8afafadfa8a42bf1d413f42af0407f431f406f429fd0405f041ffddd0dea3e4f3e3f426fd425fea1d4b4b41ef1041df42cf41cf04b0d041bf0429f426f404f3e2f424f3b4b4b113b3bfa3bd3e1fd101d403f423f0d10402fd0dd8a3e0f422fd8add00401f3dffd8a1e0420f8a01df025f00400f3def415f8a55420f5dbd41afdb419f3fff418fd025f025f3ddf417f0504b41cf416fd4bd]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_6 := dS 692 [0x80586582f16505863938164a51996509bd6199642d05864be1603586f72f1650586b3d64a03580d64a03511e80d650586d4e80d60358611e16505861a8632df936381a86526e6381a860b5861a86bee5586381a865f96381a864a5381a864a061a8608f936381a86085861a8632d0361a865d1d586a1d165f906a1d164a05a1d16080586a1d1a865f96a1d1a864a0616c94f5036169e2f50586386b160b0638bc6b6506386b9c6506383c2f1650638109e6506386b1608066b1637d50639386b1656386b1a8656a1d6b1650638fbd16506fbd16080363892d6b160658d6b16036d8c81605861603d0585c81603d0586c8e9d650586682f1650586c816509bd6c81642d0586c8d7d650586c816bcd0586c880d650586a8e165058616cee5058619ee6505869a165fb5866b1650fb6c816dfd0586d8e1650fb6c851d160586c8f5d1605864b160fb586d3d160805869ad3d150586d3d1a850586d3d4b160586681632df9363868165f963868164a06681608f93638681608586681632d036d86860358616ae2f5058638686b6506686b60803668c8608058668d3d650586381fdd65061fdd6080361fdd9965061f865f9061f864a051f86080586a916f903638a9160586a91996058604d165f93604d164a03604d6b65036c804d65058668e1650586167e2f5058619968b0586c8168b0586127d64a03613e2f650586189e50585,0x1637d0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_6 : LevelN true t_T 5 t_d_5_6 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1092 173 [0xd038f429f40ef3f1f3e2ab3e2d1e2113e24e040df0040df452f22454fdc454f00bf453f452fdc22036f426f3f9f3ebfd036fddc452f2dc00bf452f00bfd451f036f451f036f036f451f036f425fababdabab13b44ffd3b13bdfa445f44ef3b4bfa42af140cf429f3e9f426f425f144ef3b9ad04b1d050e0db6b6b0044040bf448c40af0e144bd44bf4b44b4bd11449fd4b4b449f2449f3b4b9a447f4b4b449f445f4dd444f204bdd1445f9ad2423b0444f034f034f444f21e13e8fd08a3b3b5e211]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_7 := dS 692 [0xe4829803609d482980364870d986036482987a83629877960670d987603629874e2f0362987a8a0d3668d98760369a2988803629888a803681df0d29803681d4829803629870ed03609d2987036298792e0364829869d0369abb987036bb987a803648bb98603681dbb9803581dbb98603664d9876036271c1d0361c98760362987f86062b9876036da9876036482981a83641d1650aa641d21a85e8621f54f5036c872d26083672d3b2f16083672d2987a836212fe503621b2d596d3629874c0362987a896d36b848298036b827096d362987b0d03621b0d596d3643d1632df906a6d16f9036abe1632d03612e2f632d036e0e1632d0360c2f16f9036783f15f9036118d5f9036124d60b058638ebd1505863814fe505867b2f165058638c7d16058619c60b058638165fe0538124d64a06381699e4a0638bc164a063819c64a06124d608058619c6080586381632d05a6d1603516083c4f0361608703f0586b3e608035862c2f60803586d816f9036161ad035d8161ad036d81694d058616081ad036160894d0586d819960586f1d199608586199650ce4f619966fe05861608d1d585f6e6505851996ff2f0586199608d1d586f6e996505860ee99650586e53f19965061164f99650617cd9965586199656ae5861ac2f99605861679d08058619962f2f05867b3f1996506389a164a069a1632d0361637d5f9061637d4a05,0x482987960648298603b68b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_7 : LevelN true t_T 5 t_d_5_7 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1111 204 [0xd46ff002fd465fdd46df466f01cfd01cfd462f017f46cfd468f002f467f6017f46bfdd017f3c9f3dbfddd466f01cfd9020f461f460f03df465f3c8fddd03df462f460f45ff03cfd01cf460f45ef0ddececd0d016f03cf3c1fec13c0f017f03d5f017f03bf045df01cf09d9020f4b20458f044af45cf04b4b456f451f0d444f004b3e045af450f459f3b8a44ff40e2454fd3b0e4b220e036fabab24b3bdd4b3b034ffa444b4b2452f449f2458f3b1e4b2d6b6b0448f003f5f4b0e04422eb00447f4b4b444b4b446f43ff0044044457f2e22e4413f3e22e144dabab039f456f039f456f039f039f456f2177039f42af]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_8 := dS 697 [0x64d76036b8b1d7603639b848213649b8482636b84821863621354f7cd6365c3f17cd6536217cd6083621b0d5abd3621b0d5d1d36280db0d50364821b0d636e82f139e603639b827b0d36b8b927036b8482b0d63648216d8d3639b827d8d36b84826d8d36c9d280d503621264f503621f1e6080621cc2f6036cb112d6036112d60aa3648d21554f60648d2160205f648d714f160362112dc1d03648d21b0d63648d216d8d3660d4821a8364821676d3648216efd36210d2f503621b0d5efd36216bfd036215c08d1d36213b4f5036382116d5362116d5e8362116d0803621ba4f16d0362116d42d03627116d03630e482163648216b2d363948215c36983f21603621c1d0803621454fc1d036cb981a8536298a8c9e036c82c1d50369a2982c5369a2984b0362984ba803651d29860361c986080361c98a8503694e98650361c984b6036219c1d50363829819a8563898cc650698cca850369813d60359a682980836682c1d5036298f8608069a298f8506298f8a850698f859d65069a298a9036298a9a8036298a9f8606298a960fa62b986080362b98a850362b98f865062b98650fa62b98a96036218c1d5036298724d0362985b6036cb987603698760aa36298749e03627c1d0352987c1d03629888d6036382987a8362987a8e83629874f2f036bdd98760369a48298036394829863648298a83548298a803648298a8636,0xb8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_8 : LevelN true t_T 5 t_d_5_8 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1139 115 [0xdeb1003ff01df0e0481f7045df09481f6d45df901a3fcf3b3b9480f017f63bff3eff9480f03ffd479f46af9474f93cef47ff47efdd47df3cdfd747cf47bfd016f7dd2e010479fd478f476fd000f3ccfd1d017f3cbf1146af3e7f475f3e6f474f003df464f473f46af9ecec3e5f01efec01efec463fec020fec3e3fdd469f017fd03ff017f017f3ddf0e03ef017f472f471f017f46ef3caf03ef03ef]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_9 := dS 698 [0x1dbb71036bb714c0363948bb163648bb1a863648bb79160648bb1603b6bb78d160364808e16036bb10ed603609dbb160363864d7163664d716e8363964d7163664d71a863681d64d1603624e64d7160664d7160d13f6b816e3d036b83bd650361e54f65036b82108d1d36211d2f503639972f2153639b815aa3639b82cde036b811e25036b8c8250ecd6b82a8e5036b822c5ab3639b824b036b824b0ab36b851d26036b81c6080363938b82195638b8cc6506b8cc60803639b8cc5036b89fd65036b813d6035b868208ab36b82f86080639b82f8506b82f850ab639b82a9036b82a90ab36b82b608036b82185d1d36b823fe5036b825c2f5036b8e72f250362186bfd036b8b9288036b828830d036b87a8860364ce1865036b92d9e5036b825b6036b8cb7603620eb827036b8760aa36b8270abd36b8270d1d363938b8273639b827e836b8270ecd36b9db82703639b827de03639b8288d036b8288d6036b8270ffd36b827c1d036b8bdd76036ecb8482036b84829903639b84823539b848203639b8482636b84820ab36b8482a8636b848279606b8482603b6b848278d036b8482fee036b84870d603639b8482736b82779606b8278d7036b870d7603639b827a0d36b868d76036ecb8288036b82889903639b8288036b82880ab36b826bfd036ecb8bb7036b8bb79903639b8bb7036b8bb70ab36b848bb6036]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_9 : LevelN true t_T 5 t_d_5_9 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1155 160 [0xe401df462f49df483fd461f049cf460f13b3b482f3b45ff3b45efd3b8adbdb8aeb0045feb00487f1b494f492f03ff640df40af47ff49bf647efd49af49af499febd498febd0e1d7deb00e1044f479f001f6478f03ff6476f4487f496f495f481f90bd0bd493f408f6492feb491f023f487fd406fdd603ff043f03ffba02df901ef01efdba03ff3fff48ef48df03ff48bf03ff042f9903ff042fdd0481f03ffba485f03ff486f473f03ff017fd48cf005fd03ffd48af03ff470fdd03ff489f488fd005f483fd03ffd0b03ffd0bd46afd041f041f482f041f463f041fd]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_10 := dS 699 [0x48216fb36481c16036481cc6036482127d63648eb2163648b1d16036c848218636b9482135b94821636b94821036482130d0363948279166482791a86649482791664827918166487916bd6064816bd603639482163b64821a863b649482163b648218163b64858e1603648278d1a836278d791606398be48213648216ea4f06482a8d60364821a8fee36b3d48260363909d48213609d27916064821fc2f60601d482103648214c036482186893648da16036394870d16364870d1a8636494870d16364870d1816364870d7916064870d1603b670d78d1603609d70d1603648bdd1603639277916627791a8662795b160677916bd606716bd603658e7160363970d7163670d71a863670d779160670d71603b62a2f7160367160713f363968d7163668d71a86364868d16036cb881603688160aa36288f9d6036f1d288163628816d1d36288a8d60362db2f16036b3d28860366dd2160361c88160362881f86062b881603601d288103628814c036eb216036da881603681dbdd160363981d48213681d279160681d70d16036271754f6362716b03f3648210ed636271fc2f606eae48216364821692e3639482169d36bb5b16036a82f7160367160e03f36bb7f9d6036bb1ec2f6036716da4f036bb7a8d6036bb149e6036bb88d16036cb3f716036b3dbb760361fdbb16036bb71f8606]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_10 : LevelN true t_T 5 t_d_5_10 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1182 122 [0x41ef0e0d4acf4a2f4adf41cfd0041bf004abf4a9f04a3f04a1f481f00046f481f004a3f00ba48ef4a5f009f472f4a8f008fdd3bfa08a48dfd471fd4a8f4a0fd48cf8a4a7f4a6fdd017f4a5f01df0d46ff8a4a4fdd48bf01df46ef4a0f0dd8adbd48af46df489f49ef009f46cf008f3b49ff3bd8a488f8adb046bf0487f413f486f485f43d2f3d1f469f49ef03ff01df0d468f8a467f411f0466f465f03ff8a041f041f464f44fa]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_11 := dS 700 [0xc92b7d6036a62fc9250369adc925036c9a4e65036a62fc9215369adc921536c9a4e165361a1650aa6e6d1608036e6d39d160363819b6506218683d036288184c036c92886036eb2186036e6d8816036b9cb15036b9150aa36b921bc4f036b9c8208036b9c824b036b9c81c5036b91c1503638b9219506b9da150369ad215036b9c823ee506b9217cd536b921f1e506b948d21036b9c82d1e036b9215d1d36b9b3d25036b9286d5036b9c9250369ad2185036b9e6d15036b921f8506b92b15036b9c8288036b928808936b9213f2f0362182fe5036c9230d503621f830d506c72f2130d0367a184c5036c97a650366fd1865036b96d3f1503677e5b1603677e716036cb02d16036cb5b16036392f71603627e160aa3678e160aa36387160aa678e16e80366a3f216036382f2160363925b163639cb7163639716aa363927a8d0362fb2f16036bb3f88d160361fd324f1603625b1a8636cb71a863671a86aa362f6d7a803673e2710362780da80368dd71603625b1916063871cc60671608ae3627184c036c9276036e6d716036b9c827036b92708936b921ca4f036fa2f71603648cb1603648160aa364821acd63648216abd36482f6d6036482f9d6036482e9d6036486dd21636396dd21636399a48213648280d6036ec4821a8364821a89936394821a8364822c1636]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_11 : LevelN true t_T 5 t_d_5_11 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1199 94 [0x4b5fd1e603b440f4b3f4a4f4b3f4b4f00045f43cf43bf8c64b0f047f047f660ba439f438f664b3f64adf437fd4a3fd090d01a4166460bc8a8a0e3b434f493f433f492f4a7f6432f4475f42ef474f4aff3d3f3c6f4b1fead04b0f4a4f4b0f4adf42cf4a3fd0ba8a8a0491f4aff490f04aaf48ff4a7fd025f025f]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_12 := dS 696 [0x2d7da8d5036b3dab3f9de6036b3dda2f608036cb1a860b361a86e3de836381a865aa61a86e3d036cb1a8608361a8608aa36212b4f50362d4e80da8036280d2fe5036b82f80da85036a1d1650aa6a1d1a865aa6280d86d50362d7d86d5036fa3f26503677df5d160362144f160368a3f2160363951d2163651d21a863651d279160651d1b2f1603651d22c163651d216fb368dd4b16036d81c160361c1642d03694e16080361c1603d0361c16dfd03651d1c160361cf5d1603638ebd2195063811d216086381cc60b063819d2f6506381cc6080639381cc656381cca8656a1d1cc65063819fd650638113d60539113d6036113da86036d4d1603538113dcc606d4d1cc60363819113d606d4d19160361cc650fb66816e3d03668cb160836681608aa3668eb2603638682196086d821f8606f3d1f8608062e9df8650621f8642d0621f86bcd06280df86506d0e21f850621f818d5061f89b65061f859d608061f89fd65061f87ee60568e159d650621f860b06cb1f865061f8650aa62f6df8650638159d6506159d608036d8682f8606d868260fa681e1608036cba916036a9160aa3667ea91f86062b160b036d82b6035d82b160362b1642d036d8682b60362b1f8608062b16080fa69ad6825036c92f86506c92a96036c92b65036f1d2168b361c168b03621f868b062b168b036b1d1f865069a214c0836]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_12 : LevelN true t_T 5 t_d_5_12 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1206 102 [0x444c7f1b4c7fd4c6f1b1b3c7f1bd49bf47df8a44bf0e40e3b049f4c4f49af4c3f4c2f3b14c4f4c3f4c1f3b499f47cf4bea113bdd4c0f498f0049fdd8a4bff47bfd8add497f47afd8a3e04b11014baf20045f24048f3c3ffad4bbf4bbf1dd3b11477f11d3b04b9f4b8f04e44b9f4b8fdd4b7f4b6fdd4]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_13 := dS 698 [0xe279140624e25b1406e9218483d0614e25b1406e9cb5b140648e9214fb6c848e921846a6de0e2403638662f21406382161d4a0638169e44a0638a6d214062109e40b0638fbd2140862a1e6b1406c8288e140651d214fb586a6d6824f936386821432d6a6d6824036d86824f93668241ad036386826b408670e21f840621f8432d062184dc4f036218483d058621841ad0363821094a0670e21090360ce210903638110d44a06d810d4035862a1e5b140625b6b1406e3e2109036382a1e14063858d2140658d27914063848214f9648214fb5864821403e36c84821845863dd482143638214d1406c8214d140640e482791464827914f96f0d214d1406282b1408fa6eb282143628e95b140628e9714fb6f63f218403638e2740362e0d42d4f036f8d21f840621f833d50621f8fe2f5062ab2f1f8406a5d37e2103637e210903619d210903619d2133d036266d1f8406482133d0362866d133d036287133d0367dd160b036ebdcb15036cbc7d160361e7d6e8036bbd16035bbd160aa36f0e16e3d036ade160aa360fd1650aa63816e3d05bbd16e8036117d6e3d036383bd16506b5d16e3d03605e160aa36d0e150aa367dd1608036b3ec14f608036d8160aa36d816f5e036add172e60361608f5e036f3d172e6036d8f1d21636f1df3d160836e62ff1d160836f1d2166fe36d53f216536d82679d036ea3f265036f1d21642d36,0x4821dc03b608]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_13 : LevelN true t_T 5 t_d_5_13 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1224 96 [0x49df45cf4ccf45bf8459f459f458f844ff44ef44df44cf4cdf44bfd44af449f8448f4ccf447f446f445fd444f440f43ff4cbf436f436fd435f42df42bf424f7a421f420f41ef4caf41df41cf41af416fd415f414f3d1f0bd43b4c8f6b6b04b1e0045f045f0048f000e24c7f4c8f3b224b4bd4b4c6f3b14baf0048f004404af048f6b0eeb3c5f4457f1a]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_14 := dS 699 [0xb403c625b1090362fd210903654d7109036c92709036482161d036453f4821036663f482103667d48eb21364967deb2136eb21450d364967d48213667d482103648218426d36482184aae36c848218093646d482181364854d18143638482181946482181943c648218450d3648eb218436482123d0364819b403648d5d21036eb27914549eb279146eb279140648279181096494827918464827910906482791ee2f06bed48279406487917d2f4064986e48279464827911e2f064828de7918460cd279140646d482791064827963d4064854d79140648279173d06279140aae6eb279143648279181946497ad48213b649eb2143b6eb21403b67ad4821813b648218b8e43b6482181093b6494821843b648210903b6497ad4821367ad48218136482181943b649279143b627918143b67ad48279106482184a4d36c9482184364821809893601d48da1036eb270d1436277910906277911e2f0625b16bd40646d2779106277963d40654d77914062779173d062791416e064827918ee06279140313f62710903b67ad2779106f3e2791406f3e21403b6382881431d6298d1914060cd21914063811d28814638682881946eb214e83667deb2103601dda881036298d1dc03621dc83d0362881f8dc0667d2881036eb21dc036da881dc036d8288f8406d8682dc03627998d140625b1dc036271f8dc06da71dc036482791dc06,0x38719b406719]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_14 : LevelN true t_T 5 t_d_5_14 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1230 16 [0x4d0f4cef4cffbaba4acfdbad0ed4a2f8a49ff0b7a]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_15 := dS 699 [0x1406298dac1406d3e28814060cd2ac1406388819b4068819b403c648218483d36c948288436218dc83d036c9288dc036eb218dc036c848218dc3648279181dc6482181dc3b648218dc8936d8218f8406d821840fa6d8482791846d84821843b6d827918406d8218403b648218494d3638109e9e506109e9e503c6e4d275d09036210903d03663e21090362180903d0363be209026d362096d4f026d3659209026d362195bd09506e2d21909506a43fc9209036c9275d09036c92b7d09036c92098fe0363bec920903659c920903651d2109036fae2109506d3e21095063819b0950619b09503c621f809080621f875d09062109080fa62175d090fa6298d109036cbd2881036e4d288090360cd210903654d88109036da3f21090362881090f2f062881090a13f6210983d03647e2109036eb210935a3d2881036eb2109036da8810903648288791096482881093b6288791090628810903b6d82090334d6d82090300e6d8482090362180983d036c928809036eb218090362881f809062881090fa6d820903b4d6d868209036c9d5d25036d5d21f8506c72f2109036c9222d503644d2130d036273f214036c9207d403621f807d40625b161d03625b1a9e03607e274036ba3f21403625bbc1940625b1cc406271f823d0671f89b406202d1f8406e1d27f840601dda987036e2d27194062fd21819406a3dc927036d3e271406,0x1aeb21436fae288]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_15 : LevelN true t_T 5 t_d_5_15 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1233 36 [0x4d7f4d6fdd0b4d1f04ef4d3f0b0b04dfdd4d1f1e9b0eba0b000b3eba4d3fd0bdbaba4d1fd1a0ba4b1f]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_16 := dS 698 [0x40664e1f89b506443f21f840621f84b4f506d4d21f840621f84d2f40662d21f840621f861d50621f84e3d067cd82f840621f873d0806d8eb2f840621f8dc08066821f823d08621f823d99d06681f89b40861f89b499d0662d682f8406cbd21f8506e2d21f84086d8eb240fa6d86ad6820fa662d68240fa6d86ad68203621f840831d6d82f840fa66ad21f80806cbd2a91036e2d2a9194062a91f823d06a91f89b4062a91f8dc062c4e1f8406e1d2a9f8406d822bf8406d822b40fa6c92b7df8406c92f848fe06a3dc92f8506c92b7d40fa6c9248fe0fa6a3dc9250fa6a3dc92a9036a3dc9218b36da1dc0803601d1003f035cbd2c4e1036e2d2c4e19406cbde2d219506c92b7d5a4f036a3dc92b7d036a3dc92ce2f036c926a2f5036c92274f4036f62fc925036c9219a4f536c91974f4536a3dc92b7d136a3dc921ce2f36c926a2f1536f62fc921536a3dc9210836a3d2b7d1036da10d2f503662da5d1a2036381e7d9b4061e7d9b403c6d4d19b40363819b18d50619b18d503c61e7d18d03515bd9b4506e2d19b4506d33f2184036ca3f2184036a5d21883d03664e21883d036b0e21883d036288195bd406298d1819406e2d288194060cd21819406b0ec9288036c964e288036a3dc9288036d73fc9288036a5dc9288036a5deb218036eb64e21803667deb218036772feb218036b0eeb218036a3dc928813667deb218136,0xf82f21f8506043f1f89b4061f8e7d9b406b63f1f89b5061f89b18d506591f89b40621f8e7d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_16 : LevelN true t_T 5 t_d_5_16 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1240 55 [0x4e9fd4e7f4bdf4bcf4ccf4bbf4baf0b0b4e8fd4e7fdd0b4b9f4b8f1e211ba04dfbaba6d4e4f4e3f4e2f4e4f4e3fddd07070e0dddddd4d4fddddba0b]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5_17 := dS 224 [0x3802d19b40638161de9e5063819b61d50662d2f89c4062e4e7963d4065907e2403659223d085d361e7d18de8036599b4085d36bbdf0e2403638bbd214062bc4cc4f03621dc03d0367c62d29c40666e2161d50638d821431d638d811d214638215d2f40638d4d21406d4d2112e406cbd6821083638682c8e4086f52f6821408638bed682408667d68eb2036d867deb2036d8772feb2036d867d682036d867d21036d868273d03668e2d21940865921f823d06]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_5_17 : LevelN true t_T 5 t_d_5_17 := levelStep_fast (nl := 308) (nx := t_x_4) (dH t_P 1258 15 [0xd4e4fd4c8f84c5f4c1f7a4bef9bbd4e6fbb4e8f]) t_cfg t_l_4 t_n_4 rfl (by decide +kernel)
def t_d_5 := (t_d_5_0 ++ (t_d_5_1 ++ (t_d_5_2 ++ (t_d_5_3 ++ (t_d_5_4 ++ (t_d_5_5 ++ (t_d_5_6 ++ (t_d_5_7 ++ (t_d_5_8 ++ (t_d_5_9 ++ (t_d_5_10 ++ (t_d_5_11 ++ (t_d_5_12 ++ (t_d_5_13 ++ (t_d_5_14 ++ (t_d_5_15 ++ (t_d_5_16 ++ t_d_5_17)))))))))))))))))
theorem t_l_5 : LevelN true t_T 5 t_d_5 := (LevelN_append t_l_5_0 (LevelN_append t_l_5_1 (LevelN_append t_l_5_2 (LevelN_append t_l_5_3 (LevelN_append t_l_5_4 (LevelN_append t_l_5_5 (LevelN_append t_l_5_6 (LevelN_append t_l_5_7 (LevelN_append t_l_5_8 (LevelN_append t_l_5_9 (LevelN_append t_l_5_10 (LevelN_append t_l_5_11 (LevelN_append t_l_5_12 (LevelN_append t_l_5_13 (LevelN_append t_l_5_14 (LevelN_append t_l_5_15 (LevelN_append t_l_5_16 t_l_5_17)))))))))))))))))
def t_x_5 := toC16 t_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_n_5 : 1732 = t_d_5.length := by decide +kernel
def t_d_6_0 := dS 768 [0x7a1650377a9865036229d7140377a29d165037382122d50372122d5e80372122d08036c82122d5037682122d50372122d50893727122d036229d122d50377a5a650367a130d50367a53d1650377ad9165367a82d2145077ad916503721de145367a165035d3721de1450377829d165037253d122d50372d9122d50372122d5035d3778130d5036d9110d45037343f21403662d26c403638215b4f50373821574f403721cd2f40b0373816c450aa716c4080aa3753e214e803753e2145c4f037d826c4e8037d826c494d0372146c4f036073f21403695d2140b037d895d2403621b8d40806382102e40372102e4e8037106d450aa37eed218fd4037d8206d40363821c8d503721c8d5e803721c8d08036eed21c8d5037218fdc8d0363821074f4037216d2f403638216d2f40373821a2d4e8073844d21403744d214e803744d2112e40644d2112e403744d2140105f621a2d12e40621a2d12e403721a2d40af4f3738218fd4037218fd4e80373821a2d0ad40721a2d404ae37eed21a2d403721a2dc8d03644d210ad4037aed44d21436aed44d21403744d2106d43644d2106d4037382191a2d40744d219140374944d21403721a2d4050d3744d218140371a21a2d403721a2d09036716c40aa37382710ad407271404ae37eed2714037271c8d03648210ad4037aed4821436482106d436482106d4037d8786c4036781c8d5036,0x7a1a865037c87a165037687a1650377a165089377a716036b87a65036b8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_0 : LevelN true t_T 6 t_d_6_0 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 953 351 [0x3c4f05ff1005ef607b2062d9a00e7b007d4d63c6f0d0e00e10664e005dfd11eb0e7d05df007d05dfd06005cfd05cf07d7005bf5e0105af10995e090dcb099009770d2e0207221e0bcbc070e070cbcb3bef0e0670e0059f20e100e12e0103c1f00ff3bff058f0d9a057f3bef2008b1a007b0073c0f1b1c096d01010dcb3bef900977bc070e070cbcb3bef00771e0d9a0e400445e0902a3404303bdf0d0d330044552a2a0e0443200e4aaaa004aaaa42a2aaaaafafa02a38b84be0908b0e97e093bbf0054f054f8e00e2a50e08a8a0e7afafa3b2a8a0e2a7e8a2a7a1e2a3b8a2a1efa2e8a2a2a083bbf08b6e00e2aaaaa1e06ebad00aaaaba3baf1e08d1a1a3e004af2a2a02a3b9f096e02e2a4e06ebad00aa01a1a1e0bc0ca2e0]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_1 := dS 776 [0x503778986508937789876036b878985036b878986503741d7816503772d7816503778165096d3778165c0803730e781650377816b2d503778161ed036397815c503778985c5036d8253d14037253d109503748253d14037253d8814037a7e27140372853d714037d878253d40377853d16080377853d9865037a7e78165037781650213f3738c5d27140748c5d214037c5d2871403738c5d781650738781cc4507382d9140b372d9140b037382d9145e87382d91408372d91408e837d82d94036d82d9140372d9148b0372d910950372d9881403782d214080682d2181450782d27140682d2d91408072d9140807ed738d91653638d9165037d9165e836d9165e8037d91608036ecd9165037d9199650379ad916503739d9165037d91650ab37d91a86503749d91653649d9165037d91816536d918165037d9716036b8d965036d99865036d99816503782dd916506d916507ed6882fd9165037d91682e5037d8782d940377882d21408077828d91408377882d281450778d9160803778d998650377882d16506271407ae371ddd91650377816507ae377816b5e0362d914b5e037b6e271036b6e78210803778da1408037782814f9e0377828140835d377816f9e036781608035d3701d7815036789865035d37d87a240367a21f8450726fd145037487a214037387a1650377a165e80377a16080367a19965037397a165037,0x78981a85037c87898650376878986]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_1 : LevelN true t_T 6 t_d_6_1 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 974 612 [0xf010010e015a00104101bd0d079f02b105a015a003fff110077f00e100e10e010e01b078f0077f01d0e10101003fefd020e105a010210d0e1220e1423f6f4323f5f23f4f423f3f3fcf03f2f4d076f43f8f3f7f0044076f076f3f1f076f4e4003fbf6b443f0f4323e7f03fafcb3bef43f9f7a3e5ffafad3f9f0efa3f9f00ffdfadfafa11d3ddf2d33dbf075f075f2e13e3f10a0a111b113f4fd075f0e19a3f4f075f3f3f2d5a9a13f4f2e13e2f1e100a0a211b1d074f3f2f0e2dd5a5a3edf3e9f00d4d43e5f3e4f3e1f3ddf5b5b23dbf1e01b073f000a1d111b0a11dd3e0fdc1bd11601bf1b1bd5a65add1d1b3cef1b072f3dffab1b01071f03e12e010071f0042d5a3cbf2e1014e01e10070f070f0015a3e5fd3bef9a003e13def5ad5a5a1eaea110006ff10e00e106efd1171eb2e105bf0e1dd06dfddd113dcf3daf1e011006dfd11fb100fafad2e1d3c1f1fa13d9f2e10a3e106bfd6e1d119a1db4b4b11b13d8f2e1d1b1105bfd1b13d7f6b3d6f3d5faa0e0d3d4fd5b1d3d4f5b003d3ffb11011fafad0e1dfa3c1ffafa00ff00ff1e1023d2f5a3c0f0015a0e070223d2f00770e032d6a6a446a0e143d1f43d1f0e40e5a01e100e10e010e0067f3d1f066f45a0065fd2e1717177661064f07063f05bf1a1a3d0f1a446e03cdf63c3f049ba3cbfba3cafba3c2f21da07b1210eda7b0e0d1e03c9f0225a01e2b2e0da0d1b07bd,0x7df404f2e10064f1dfb0064f11064f07d05bfddd0e010e0016f016f3def007cf07cf6e007bf010e0d0e100e10064fca07a]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_2 := dS 776 [0x7816080379a781995037781637d503778e9d6503678a8d65036393878165373978165e83739781608037399a7815037781650ecd37b9d78165037781642d03639781642d03754e1650363954e165037781650ffd377816bcd0367816080ab37b3d78650367880d6503638781a86537781a865e837781a8608037ec781a85037781a8995037781a850ab37a1d7816503778117d6503739781a85037c8781608037782c165037781650fb37784b1603678d3d1650373878191650768781608037781f8650678a9160367804d1650374968786503778165050d3778168b03678127d6503778167b036781608089377814c50367814c65037c8781865037781865089371a78165037b97815036b978165037387871603778716e8037ec7871603778719960379a787160373978716037787160ab377871a86037f0d787160374878160364878716037787160a0d3778881603681d787160377871669d03738b87865037b87865e8037b878608036b878996503739b87865037b878a865037b878b0d65037b878650d8d37b87812d6036b878160803739b87815037b878150ab3749b87865037b8781865037b87876036781b0d65037781650d8d3778112d603638789865037789865e80377898608036789899650379a78985036397898650377898a850367898a86503741d78986503772d789865037789865096d379a789815037,0x781650d1d3716a5e50361996a5e50379a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_2 : LevelN true t_T 6 t_d_6_2 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 1032 666 [0xaf1108dfd0e140ef0e10e011b001bd08df00e1b5a0e070223eaf00770e008cf439f0408bf03e9f1b077fd0e1717661100e1077f07435f0010e0223e8f0e008af74e040dfab1140cf1d40bf073f01d1089f1dd1bab01011b089f089fd00d25a01105a014210110d0e02e1012e0081f10110088f1211d0430f5b05a2fad0e1407ffa3cdffafa662e105a02e1012e0101104142df087f00115a4c4c1e0419f0223e7f00e2b00e086f01105a001e100e10e010e0085f3d1f42ff45a0084fd142ef084f41e1406f0e13ccf084f084f660e084f1406f06610081f1dd410105a017b0e08c8c3e6f3e07b0d0083f05a101ea10d01100e10100e101405f0101418f428f06ff0d0110417fd010082f404f427f10081f0101dd00416f403f8a8a5a3caf080fba55dd000e5ad0e5d1015a410415f05a0e04c00dbdb3e5f02b3e0079f51001100101d079f711079f079f3e4f3c9febeb41cf4d4d00041f041f61d079f6107ef079f41cf117402f079fd1714dd13c8febeb00079f0e1d415f00d041f418fca0e0417f408fca4d079f71079f415f71711dddd0e13c6f66ebeb00077f0e15a00402f0e105a014101d01003e1012e040df3e3f0064fd70d40cf3e2f064f0410f40bf1e0079f03e1f5e0d077fd3e0f7077f707ef7d7110064f07ef0ddd07dfd7740af409f1406f3dff3c4f07df07df1170d71064f007406fd05bf077f077f405f11d1,0x5a0d110101b08ffd0e1d000a0a2e1411f10d410f3edf043df008ef71701077f0103ecf1e0077f077fd1e1011717111b1b111b141b077f043bf1b7436f2e1b05a015a0d1e041ff0223ebf00e2b00e41b5a043]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_3 := dS 776 [0x1a865037c85a165037685a65036685a1650375a18650365a716036b85a1650375a165c50373d3f5a1650375a16aee5037285a1a86537285a71603795d28160803795d2871603795d5a165037281b8d6506281b8d6503728102e603628165da8653728155e6036287165d60377a2816080377a287160377a21d1650377a165d650372829d16503728130d503662d782403678cb140b0373821b84f50371cd2140b03778cb14080371cd21408037d87824e8037d8782494d037d878add4036d8c878240377821403d03751d78214037d86878240377821f84080771d782108037c9782450377825b1403778cb71403748782791407487821403b74818e21403778277914077868d7140377828140b037d878284036d878281403778282c145377828145fb3778284b1403768782814083778281f845077828a9140377828148b0377828147b037782814088937487828140377828881403778285a740377828155e40377828765d403728da71403701d281503678160b0363878160b03778124d6503787e1650363887e1650371cd165036381cd1650373878165e80720e78165037ffe1650361650013f3638781608037781608e803743d78160803750e7816080377816083ae037d8786035d878608036d8781603678608c2d036ec781608037781acd65037781650abd3778f6d6503678f9d6503678199608037f1d78165037,0xb828150ab375a1608036ec5a1650375a199650375a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_3 : LevelN true t_T 6 t_d_6_3 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 1090 570 [0xdd609ff72022e022522e00b0e00a0023f0dca260049a2262d200d42d00445dfd2043cbf0e24e060e0d045bf0d0e0115062e0d07047403c5f00760e200445af20540459fea040458f204456ffad77fad770efa76611d71e1775a577451100661e009ef457f709df4d0e451100661e0450f020f5a0405a09cf455f01cc454f2109af17b0746d771bcd1e7bcd77cbcb0e0771a00401a1a44ff1a440e02e4209444ef30e444df344af3fcf449f6b401a1a3e0434f0433f00432f431f453f6baad430f43d1f42df42bf8a3fdfba426fbaba451f425f424fdba2ad423f2a8a2a1426b400099f43d6f4aa3e4aa45a143115b5a2111e45a2a46a4450f0e4d12e42772625a0d1e0422f0223f5f00e2b00e423f6f5a044ef413f10098f0e0700e12e0660e00e21da0098f097f097f44df2e1412f2e10e011b0021d097f03f4f201b2e20e00e0a20e051e06002e200221096f1e1423f3f095f0d44af3f2f2241edb42b2b400dd040e2b46b6bd445f6b6b443f43ef44438f3fef6b6b03f1f3d5f443d0f0094f0400f0d6b6b1e40d0d0504c4c04404040044042e051e0d00e500434f6b6b0431f44041bf0400f06b6b3f0f0093f0e05a2e0404c0e4042e0d092f0444f0091f105a01101b077f07437f10e03eff3e0077f077fd0e10171711442f441fd090f0440fd10]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_4 := dS 780 [0x81653728881816037b92815036b928165037b92818150372818130d5037382871603728716e8037ec28716037287199603739287163639287160372871a86362871a86037c82871603728719160376828716037492871603728716089372871816037f0d287160374828160364828716037287160a0d3728881603681d287160372871669d037d6e2871603728715ee6037b8281608037ecb82815037b828199503739b8281503739b82816537b8281a86537b8c82865037b8281965037b8682865037b8281865037b82876036b828716037281e1e650378ad28165037281b0d65037c9d2816503728112d6036b828112d603741e165036b841e16503760d28160803760d281a853660d281a8503760d2871603760db8281503728167bd5037281676d536281676d503728165efd3628165c080372816a2e503730e28165362816b2d5362816b2d503728161ed036281995c5037392815c5037287165c037289816080373928981653728981a853628981a8503728981a86537c82898650372898196503768289865037289818650372898760362898716037289815c503741d28165037284cd16503772d2816503728cdd165037b82898150372821d1a865372821d19165072821d71603797e2816503728179e65037c3d287160372816bcd036281a85ab36b3d2865036b3d281650372880d650362880d165037287160ab37,0x281816589371a2816503728ac16503768281]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_4 : LevelN true t_T 6 t_d_6_4 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 1125 699 [0x54bef55a1450fd5a4b6f0d454f4bdf450e02edbdddd4a5f479f8a8a55080fba45cf3cafdd555a455a0e5dea05a5a50edbdddd4a4f478f5a0e545dbdb002b1a1e0477fba50a3f4ccddd0a3f5a476f2b1abadea0e04aef4a4f0b3c9f24a2f5409cf24aaf7023f4a9fd20abf4abf4a8f1bca7b4a7f4a0f4724a6f49ff09ef07ef749df6dd72161d6dd727d4a4f7672dddd463fddd1e10e0aaf463f6ebeb0a8f46ef0a7f0a7f0aaf49bf46ef645bf3c6f0a7fcc49cf112d25474457b607d6d25475ddd5451100661e00a3f63c8f40a9f49af0e4d0e4d1e200662202d07d47498f494f20b20a7f497f496f7d707ef7220a7fd2248df2d495f493f0a8f6676473fd720e0a7fd7722000a7fd062e274d1e04491f4521a0b114448cf2272110a7fd0a7f490f48ef1e0a7f48bf0e7474f0e70a7f0a7fd4548ef7701a60a7f5774577111e06600ddddcadd0a6f0a6f0a5f1a6487f482f478f46ff20e047df0a4f486f483f0a4f0a4f47cf0a4f475fdd472f470f2d1e7220a4fd481f47ef47bf0e23c4f247af77ddd7dfbfb7dd2dd0d478f200020fdddddddd0a3f46ef5a5a016f016f001e020f1e0d46ef1e0dd00dfbd272d72d07b7b00d000a2f0a2f0e277eaea100a1f7077452011227745221e021a00220e4d4446bf4469f4468f1e27712e466d4744467f275402e2d274d464f7221e0221a200d4466f464f74571e00a0fddd463fd56,0xdd4b6f09a9a5471d79a124b7f09a204b7f4d5f4d4f4bdf440e07bddd7b4c1f8c8c2e07bd7b0b0fdd083f254727bd0e0bcbcd7b0e0ea5d10e5c4caf4aafdddd5c5c4c9f4a9fccd4a7f47df4409ef4c8fddecec4c8f4a8f4c0f4b9f5decdd0a0f4c8f4a6f497f47cf47af475f09ef09ef0aef468f55d468f47bf4bff4b8f0adf06dd0acfdd0e14b7f45dfdea4]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_5 := dS 774 [0x3728bc1650372819c65037d82816036ec281608037281acd6536281acd6503728165abd3628f6d165037281f9d6503728199608037f1d281650374ad28165037281679d503716506ed361996506ed373928199653739281642d363928d7d16537392814bd65373928160836281642d03628d7d1650372814bd65037ec281a8536281a899536281a8996537a1d281a8653728117da86537c9d281a865375ad281a86537281a8686d53728cdd1a8653738281a86537281a865e837281a860836281a8608037ec281a85037281a899503739281a853639281a86537a1d2816503728117d650375ad28165037281686d5037c828160803739c82816537c8281a86537282c16536282c165037c8282c1653728165fb36c828165fb37284b16036c8284b1603728d3d16503777d165036c877d165037bad165036c8bad16503738281916507281916080373928191653728191a86537c828191650711d28165037c0e28165037a0e16503613d2f650366828160836682816080373968281653768281a8653768c8286503768281965037281f86506281f86503768281f8650768281650fa7b5d2816503728a9160366828a9160372804d16503749281a865374968281653728168b03628127d6503728167b03628160889362814c50362814c65037281a8658937281816080373928181653728181a86537c828186503728181965037,0x72d16503587cdd1650358728160b03628124d650]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_5 : LevelN true t_T 6 t_d_6_5 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 1247 711 [0x2517f0e23e4509f4f1f445221e021a0050af4457b0e0d4452020a7f4cafab727d2e7512fab2ab0b4f4c9fd470f0b5f0b5fd277dd7227abdabd09ef4e4f7ca48af7209efd7488f489f4d6f2d09ef0e20eca250cf50bf44224422d4b8f498f487f4a2f508f22009ef09ef0e201a0a7fd0e20b4fd2e44c8f1e272d0e2d09efcaab77172761d745201a64f0f503f2544faf4501f42d486f500f09ef4fcf74fbfd0b3f4c7f4b0f485f0b3fdd4fbf220b3fd45074fef0b3f1e2d24f7f0e44c6f114f7f9a4fdf4dd4aff484fd5451100661e0dd44f9f4f8fd2d660b2fd0b2f4c5f771e1006600d0b2f1e24f6f0e44c4f1e20066004f6fd474f4ffa5b5b4eff4f5f25b4f3f2483f7470fd2dd1fa0e023f11d10b1fd11771e100501106104e200111a0e211004f0f4eff4d44b7f4aef482f02204ebf5b5b24eaf4b7f1e5a4e5f4a2f2201e5a4424eef254024edf24e9f42d481f4ecfab4e8f09ef4e4f0ecad22d122fadddfa4c3f4adf480f1efa661145ef3cdf1e1d461f4e7ffa23cdffad2fa9a4e6f028f9a2fa9a5475add4acf47ff5a5451100661e04b7f460fdd405dd2204e3f09ef1e24e2f4ddf21e4dd445221e021a00272160e44dff45111e0660020e4224e1f24e0f25a44b6f1e044d0e4488f0e44def44c2f12e46623ccfd2488f71e609efd7488f45a454dbf455f0e04abf44b9f747ef09ef4b8f4d6f774daf229a4d9f9a9a2,0xdddddd1d100d00d17b21e450ef45221e021a002721645d70e0fa452026b4450df44f2f446b1e41a443d0f045a1e450e450cf51bf21b20e0a7f4d2f00a7f0a7fd072e2744d1f22516f4d0f20e0454cff27750bf51af209cf2d07515f2004521a1e2002e20a0e2513f0044cef4b1f48ff514f772ab44cdf2244509f44518f0e44cdf50af4dd44b9f224209ef2]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_6 := dS 755 [0x49164a0364919965058749c81650587165003e36165050d586168b03586127d65035871650613f3623e1650586165f98936164a08936167b035861996508958701d150358614c50358614c650358718165f90373818165058718164a0361816080358718199650587186b65036c818650586c81816505877fd1650361a16505861a18165058788181603587b91503586b916503587b9181503587130d50358618130d503587716f90363871605867199605869a7160358739716035877160ab358771a860358776b16036c871605864971603587718160358792d16035f0d716058648160358648716035877160a0d358788160358681d7160358771669d03587b8165f903738b81650587b8164a036b8160803587b819965058739b81503587b8150ab3587b86b65036b8c8650586b8186503587b87603586145e650368ad16505861b0d6503587112d60358660d165f90373860d165058760d164a03660d16080358760d1a850358760dc8165058760d71603587167bd505861676d503587165c5f903738165c50587165c4a036165c080358716a2e5058616b2d503587161ed035863915c50358798165f90373898165058798164a03698160803587981996505879a981503587981a8503587986b65036c898650586c89816505876898650358798186503587987603586987160358741d165058641d981650587]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_6 : LevelN true t_T 6 t_d_6_6 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 1318 1427 [0xff4b11ddd58ef58bf583fd7b0c6fd58df58afd582f54bfd0c5f0c5fd11dd0e1588f11581feb2e1573f0e100e10e0c5fd11dd5e1572f0e1fb0e1d6dd57ef757af578f0e1dd1166160e1ddd11d1ebd1dd1e1016f10baf1d10c4fd1d10a0a0e1575f11501100e1d3e10c3fd1d2e12d20e1fb1e1d61dd15a57bdd0e1dd1661d13e5d53e10056af565f20bff256bf569f564f2d2dd0c2f0c2f07568f0070e00b7f110563f222e011e00c1f2567f2ddd0c0f552f1fbfb06016f566f016f016f770bafd00220a0a000bafd110baf0bafddd0baf10bffd1155ff255cf20bbf4b558f556f560f20bef455bf4557f555fd2d0bdf0bdf55ff2e12155af04b4b11500e1554f7001e10e70d20bcf255dfd50b110bafd11210a0a1e177ddd10bbfd15a5670e1dd115510baf0baf51e73e177ddddd0054af540f053af52ef2525f20054ef549f547f539fdd2dd02af02af054cf548ffb053ff0e0535f0e077052dffb00a0a100524f222e012e0543f532f0052cf2523f2538fd10ad546f537f0a2f52bfdddd545f536f0b9f52af1d02af02af0dd00d0e0535f2e0110522f0101efb0b8fd521f51ef1100d0b8fd0b7f00b8f52ff10b7fdd6529fddd00d532f0528f20e016fdd016f07cf07cf016fddd016f016fd016f0d016fdddd00526f016f115a5a00d016f10e0527f1fbdfbfbdfb07af07afd0b6f0b6fdd00dd07afd110022fb0e100d001fb1,0x22019b5bff4b59ef5f1f5e0f2d9b9b2e0588f000a0a1010e0500083f2e09bd9b9bd0e9bd009b5bef587f53bf009b9bd9bd5e8f111e09b5f9f5e6f5def9a10d00ddb5e5f5ddf05acfd5a0e8cdd0e8cd8c7b7bd8c8cd8c0d8cd8c8c7b5bdfd8c8cdd7bd083f8cdddd11d55a00d00d8c7bd1ecbddcb77d7bcbcd3e700dcbbc5bcf7700d00dcbbcd7b5daf0eea5daf1eea115cff5c7f06ff0adf1100586f53af5b5f5b4f5a8f5a2f5a1fd55d04b4bead5cef5c6fea5c4f585f539feaea5bbfea3b5b3f5a0f44ead11d5ccf11d5a3fdddecec5ccfd11584f538f114b4b5b2f59ff59bfd4b4bcc537f5baf0c8f1d1d1dd583f5b9f5b1fd11d5d10c7f1d1d582f5b8fd5dd0e0adfd1536f5b7f5b0fd3e10100550e1012e05aff1e055000e15bff152ff4b4b5aef59ef4b4b0e1dd11e4b105adfd1d155a0d00d1dd05acf5a5d6eeadddd2e1010581f101535f03e5d5e504b50e0580f534fea1e55a7f559df54b0edb5a3fdbdb59bf14e8ad8add8a080f080f8addd8add8add57ff533fd8ad8a8ad8a555a5ad55d8a5d1d11dd1d58a0edbdddb2b2bdbd00ddb57ef532fdb3e58a0e56b5ba531f5dd11d15a2b2b1dba15a530f51598f596f1588f586f11575f2571f4b599f595f590f585f57df2570f40e1d0c5f0c5f598f11594f592f0e1589f11581feb174e1576f2215010e4b1000e1d0b58ff58cf57ef57cf22579f5d584f157bf4b56,0x2e22e02110105004b4b0e0613f770022615f4b612fd614f4b9a9a4e255200e20c9f0021220cbf5c1f6e2612f0010e20caf5c0f4e25520222b2b2d00d26b5d0e0c9f1d10a0a3e2155102266110022111e21122110e20e1dd1e18e21160df160af3e12e21004b14b115102260ef171160cf1609f110e20e12e2112e50e266160ff1e10e4bd4e20e1d10baf223e10e72e2d0e20e1d1084f2266d1e10e211dd66166d10025fff21004b5a1f5f7f5e4f607f604f2600f45a0f5f6f5e3f21d9b9b09a00220e0589f05fef9a00a0a1001004b0e05005f5f5edf075e2f73e0603f5f8f005fdf25a55f4f5e1fd578f4b59ff5ecf75e8fdd9b9b4e060011010e05f3f5ebf0e02e9bd119b5faf5f2f5eaf5e7f5dff51ef0022d9bd578f]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_7 := dS 748 [0xbe165f903712e2f65f9037e0e165f9037a52f1650367fd165f903738165f9063816526e0638160b0586124d65058638124d650587381699e5058738bc165058719c6505863819c65058738164a051608f903638160805861632d03543d1608058650e16080358716083ae03587d81603586d81608035871608c2d035871996080586f1d199650587b9d1996505871650d1d586199650d1d587117d996505878ad1996505874ad1996505871679d50586199679d505874cd1996505879a165f9037389a16505879a164a0369a1608035871637d50586e9d1650358739165f936393816558639164a0363919965058716509bd36b9d16505861642d03586d7d165035871650ffd586164a0ab3616bcd03586b3d650358680d650358680d165035871a865f9361a865f9037381a865586381a86505871a864a0361a8608035871a899650587a1d1650586a1d1a86505875ad16503587386b165066b16080369a6b165037396b1650376b1650ab376b1a865037fbd16503692d6b16036c8160805869ac8165058739c81650587c81650ab587c81a8650587c86b16506c8d8e16506c82c16505871650fb586c81650fb587c84b160586d3d1650586c8d3d1650587c816eee5058768165f93668165f90373868165058768164a0366816080358768199650587686b6503668c86505861fdd650361f8650586a9160358604d16503587,0x1632df9036a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_7 : LevelN true t_T 6 t_d_6_7 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 1559 1380 [0x9f2eab7704b4b022036f5b7f568f548f1010ddd0e073f65bf2d2036f036fd036f036fd0e036fd0ccf0ccf036f64df036f5c5fab0cdf0eab211dd0e0ccfab10d4bd4b4b651f64ff64ef628f604f4b5c4f590f547f64cf600f4b4b5bbf4b64af1e4bd4bd11dd1fa1dd5b04b4b00220627f0e058ff00552064bf0e05000b0e0546fca5baf0a2fd10101d58ef25b9f04b01014b01058df2105b8fdd1545f10ca5b7f0b9f10d034f034fd2e1544f1e1005011060e1d3e101010551e10101012e0d06e4b00626f603fd59ef58cf543f0044636f4d4d634f579f2263bf633fd11d58bfd4bd4bd1214bd1d58afd12151ef632f1d4b0100e102e163af04e4b0100e102e1638f4e14b636f9a9abe2dd22d0a210e210e45c3f4bd9a9a1d11635f40e1602f1542f11dd2e1d631f10e4b1fbfb081fdfbfbdd625f601f081f5c2f11fb0222e1fbfbd081f11fbfb1fb62ff034f034fd1123e1540f1e100a0a20e161bf0e162ff034f034f62df62bf0e2621f204b61ef4bd62ef62cf628f624f261df419ad034f034f62bf1123e153ff620f110a0a0e1005010e4b1061af77122ddd627f626fd623f261ff255a1622f034f61cf034f617fdd034f034fd3e16610a0a1100e1619f0e12e034fd0e1220e1d0e19a0e1618f110a0a11d1fad1d2e1011501662e153ef0e1d11d1fafad6611211617f2e153df2e1dd1661d2e153cf155108a511dddd662d,0xb2253e4b551e5b677f2265ff0e505b22062bf2205d0e50598f055ff00e40e51e4500450021edb44db54d2442b2b2d5dd0e6bd44093f093f6b68af00648f6b62af5f8fd6bd6b6bd6b5a5a5500445d2d2004206b5b5b1e041f689f4686f4683f4422d59ff579f67bfd22dd4bab5e21e4d440a0a265efd210e4606f45d3f4bdd2ddd221dddd4bfb0e108ffd1120e10a0a4e154df4bd1d11dcca677f2676f1eab678fababd039f039f677fdcdc20e7039f5baf754cf675fdc70a0a177ab704b4b022011000bfd09cf0cff2674f27d77d70baf0bafdcaca212e7650f0baf5d1f1100645f5d0f00d2e2038f5cff596f556f3e2ab21122672f24264ff45cef595f555f7e2ab0e2d4e2722038f5b9f594f554f3e25020e4b20ab201122671f4b670f4b0e20a0a4e255200e2d2ab22643f2000cef5cdf593f553f220e45ccf3e2ab2114e22e50e22b2b2d00642f2d500641f00d15a57b5e21e7110baf5caf5e24b24b2252022770e2766df212266cf20045f5b8f592f74e25520221e700640f20baf52e20e1d10baf221e73e15e2d20221e72200d20bafd591f70e063ff20baf5c9f591f700d15a57664f036f036fdabab2265af1eab1e2036f5c7f56af54af11664f036f036f661f65ff0e265df2e036f663f036f036fabab22036f64ef036f5c6f569f549f036fdd036fddcd662f036f660f2dcd036fd0e036f65ffabab722765cfab65,0x1e2696f224e4bd3e4b2668f6a9f226a8f630f26a7f220d5dbfcad676f1e036fd2265df271d621f9a9a0d4b2e22e00e0a20e051e00c9f0e0600f9b9b025fff214b5dbfdd3e2696f242664f62ff22600f45daf0e0a7e269df242667f2653f45d9f7e269df240e2666f2656f45d7f21e426a3f2269ef0e036f698fabab22abab1e2036f5d8f56df551f1169cf2036f036fd036f2269bfabab2ab69af655f2653f45d7fdd21e034f697f11fa1121e1d1e121e1550f11699f034f652f034fd654fd034f11e4b696f4b678f672f22663f662f1e4b62ef22607f1e4b5bbf4b599f56bf560f54ef0e4bd1e4b2d2d2d2d3e2551e240e4b255202661f2073f62df200690f5a1f1e2696f20e42660f2651f62cf445a0f220e4b42d22dd0e5]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_8 := dS 782 [0x2c650372984b6036c82984b60372986be2f50371c9865036c81c98650371c98165037382981965079a29819503729819a8503711d2986503798cc65036682986080379a68298503768298a85037298f86506298f86503768298f8650768298650fa7b5d29865037298a9603668298a960372986dee50376826dee50372b9865036682b98650372981f86507216dee50372b981650374b3f2165037da981650379a29818503729818a850371a29865037382987603729876e803729879960379a298703639298760372987a80362987a86037f0d298760374829860364829876037298760a0d3729888603681d298703681d29876037298769d036bb98760369a2987103729871a8037c8298760376829876037298760893748298160372981b2d5037482f21503641d2165e80741d2160803741d219965079a41d21503741d21a850376841d26503741d2186503741d271603726b2f16503741d298760379a24cd1503724cd1a850376824cd650373b3f216503772d216083672d216080373972d21653772d21a86537c872d26503772d2196503772d271603723de1650370b3f216503772d3b2f16503772d2981a853772d29876037216501f4f62160896d3621a86596d372716096d37215c5096d3729814c50372981a8596d3729876096d37c82cdd65037782f2165037b82987036b8215096d372981b0d5037b829876037,0x9ac82985037c8298a85037298]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_8 : LevelN true t_T 6 t_d_6_8 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 1708 614 [0x3cf47ff062e0dd106ebf610d8fd7d11005bf000e1ddd0d8f110d9f6bdf1407f02bf1e600d8f6bcf0e102e66bbf0076cdf77d6ccf0e247ef3c4f53bf076e1f539fd90d0d6e0f0d1538f007cf6ddf6cdfec537f020fec6c5fec020fec021fececdddecec96dcf0d7f47df021f0d007cfdd996dbf6daf6d3f6cff6ccf6c8fd6b4f6b0f16b1f021f536f47cf47bf021f021f03cf03cf0e021f6c4f021f03cf021f96d9f47af03cf6016f6cbf534f016f0dddddd000d6f6aff0d5f533f479f0d5f1e01cfdd00dd0d5fdd06caf6c6f5a6c3f0d5fd016f96c8f0d9dd0d0fd0dd0d0f2e0eb1e0532f478f01a2e0d0d1e0531f477f06c2f3e0dd990e01e0d4f0e91a6c1f10007cf9dd090900530f476f01a2e0ddd0dd0e0eb2e0016f016fd007cf07cf2e05a1e0405fec1d16baf1475f404f021f52ff016fdd016f10d96b1f0d0fd0d006aff00403f01cfba5016b2f6b3f474f3fff901e1473f2e03e66b8fd052cf01b0b6f7752bfd52af472f529f528f1527f002c471f711526f00d2f7d1470f05ff0706b6f1e0523f0e1a3e06b5f46ff001b7077d521f010e0082f51ff0707d06b4f40afd09100d1f2e22e00e200e1a002200e22e00e200e1a0e07106aef5a00cc00dd06b1f406f616b0f09df409f9dd0d0f006aef020f08c51ef51df07d01006aef1146ef1e00e16adf10101007cf07cf110e0d96acf1b1dd90a2f402f661907cf07cf,0x706f705f7d486f704f701fd0485f7ddd010016f016f484f062e0542f06fff541f60dbfd7d117d00fbd0dbf0dbf6bef10002bf6fdf6fcf02bf7dd483f6fbf02bf7dfb0daf07d70e0d1e0106f9f2482f6f7f06effd6f6f6f3f7d017f1481f6f5f6f2f6eef0d9fddd1e1480f02bf0d9f02bf602bf02bfd602bf02bf53df76f1f0d9f102bf6edf02bf6f0f6ecf02bf07dd0d0f0e01005]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_9 := dS 795 [0x60372112da8603748d21603639b82112d037b82112d0ab37b848d216037b82139e6037b821812d6037b84c3f112d60372112db0d60372112d60d8d3760d2124d5037d62f21650373860d21a853760d21a85e83760d21a80803721a816d503760d21f8650760d214c503760d271a803760d4821603760d21b0d50372167bd08037653f216503721a87bd503727167bd037167bde94f50373821676d53721676d5e83721676d080379be2165037216a94f5037271676d0377c3f1676d503727160efd37b82150efd372165c0b0372167f2f503720e215c50376be21603650e215c08037d82165c037f3d165c0803738216a2e507216a2e0803738216b2d537216b2d5e837216b2d080377be2165037216fa4f50372161f2fb2d0378c3f16b2d5037382161ed0372161ede803721995c080372199b2d5037215c50d1d373938215c53739215c5e83739215c080373921b2d5037215c50ecd37b9d215c503739215c42d0372116d5036392116d50372165c8b037216d9e5037883f2165037b9215c503730e27160372716b2d037392715c037482165c037288165c037bb7165c037298124d50372989c6503724de165037cb98165037981650aa37298679d50379a29810803721c1d50362981c1d50372984bd65037382981a85372981a85e8372981a8080375ad298a85037298a886d503721a84c5037298686d5037c8298608037,0x39c9d215037c9d2150ab3721f1e6506382112d60372112d6e80372112d996037392112d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_9 : LevelN true t_T 6 t_d_6_9 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 1800 418 [0x1b60dd70e5fd114a1f0e5f0e5f162e1570f0d0d0d56ff064a0f00def0649ff65556ef49ef5ba5414f5dd1e05d0d7f0e4f6009d0e3f41df971ff71ef50e2f99eb41cf402b9eb3c8febeb0e1f0e1f0d400a9f090d10a9f056df716f56cf07569f715f7714f498f713f499f089fca02bf6671df497f710f021fd71cf71bf0d0fba7719f71af567f00c1f70496f0c0f566f0670564f90e79494f0b0562f0706d495f600a7f0115a0d60493f96dd1b401a400561f1a4455ef4494401f0e400e400b1a400fd40041f400b0bef7755df00bcf55bf0e7400491f1a0559f0407007940492f1a00a7f1a1a106557f090707717f0bcb490f6dcb0555f715f7714f9713f0b48ef06d0e0f711f0e0fdd9d9d9710fca552f48df0eca99078f66078f078fcad9078f078f401a4001a0040077b01a670ff48cf008df00a5f070ef0def048bf1a00d7f70df0d7fd6ddd0d6f0dff08df0defebd1a079f079f0ddf041f6e9f1551f413f02bf0550f754ff70709f6e7f2e06e6f6b9f20e054df1a6f9f6cdf2410f70bf9d9d707f6fef6f8f6eaf996e4f96bff0eca54bf09ffca9909ff0eca408f0eca6e3f0a2f40ffca01a6fdf6e1f549f40dfd6e0f6b8f40cf6ccf22487f40bf48af0dcfd489f063f488f6101a6b6f543f0702f]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_10 := dS 784 [0x3739b82d7d503739b824bd503739b9215037b821642d037b82d7d65037b82150ffd37b821080ab37b8280d5036b821c1d50375adb8265037b8c8260803739b8c825037b8c8250ab37b822c65037b824b6036b81c6503638b82196507b821960803739b82195037b821950ab37b8cc65036b868260803739b86825037b868250ab37b82f86506b82a96036b82b65036b82168b037b8b1d165037b8218608037ecb82185037b821899503739b82185037b821850ab37b81a265037b82ac65037b8288186037b8b92185037b821830d5037b87a18650372186d9e5037b826d9e503738b8276037b8276e8037ecb827036b82799036b82799603739b82703639b8276037b8270ab36b827a86037b8f0d276037b84826036b848276037b82760a0d37b82886036b8bb7603639b8271037b82710ab3749b8276037b827186037b848216037b828816037b8bb7160373821e1e650721e1e60803721e1e996507218e1e650378ad216080378ad21865037217cd6536217cd6503721656ae3621b0d608037ec21b0d503721b0d9950373921b0d50373921b0d653721b0da86537dbe216503721954f650372139eb0d6037b921b0d503721b0d50ab37c82b0d65037219b0d65037271b0d6037e82f1b0d6503739b821b0d537b8b9215037b827b0d603721a865d8d3727160d8d37b8216af2f03739b8215d8d37b82760d8d37c9d21608037,0xb82150ecd37b9db821503739b82142d0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_10 : LevelN true t_T 6 t_d_6_10 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 1834 664 [0xddd114adf10eff162e102bf2e1dd0d6feb114acf16ebeb102e10eefd7170e170e1eb419f0402b73bf070407eb93c9f4746f7d745fd6744f4abfd6d743f6eaf587feb1e776df76cf738f76bfebdd76769f9d7ca05dfd716ddeb77762f585f975ffebd1d761fd91d758f746f114aaf1741f191e199d1910e975ffd757f745f1e14a9f0e10edf0edf1740f2e190e19584f16dd756f755f74cf748f744f0e8f583f4a8f0e0e8f73ff0e8f72ff72bf990e8f0ecfdd99dd0e8f1e0ecf072ef9754f4a7febd169d90d7fecec753f743fec582fecec463fec73efec6e4f9d99ec0ebf0d7f752f4a6f61021f580f10d6fdddddddd0d6f57ff4a5f0d6fbabaddebebdd0d6fd72df72af0d0f6aff0d6f0eaf99deb73df0d6fd1d90d6fdd0d6fd0d6fdddd0d6f1eeb57ef4a4feb0b0eeb00ebdeb0e9fdddddeb079feb11deb6611002e041f73af418f0e8f906ff0600417fec6bff9082f739f0eb91d72ef9738feb3c6f0d6fddd6aff416f0d6f9731f72cf5080f990415feb718f02b01e041fda101b77579f735f20402b578f20e7fd1e10e7f161d110e7f0e7fd404a3f172e21e1577f11e41611440009cf07d8cd60abf1b728f60e7574f10407007071ff4730f07b00b0f060d78c572f1006adf9d90cc0e1f0e1fd0b0f716072ff0e6f72ef607b0083fdd9d9eb0aaf16adf7990dccebeb41ef0402b72bf1b09d9ebd0aaf14a2f727f20402b,0x786f760f1b75ff1b6075ef0f4f0f4f075ef0f3fd61b07b0083feb41ff0402beb6075bf0c6f1b0d7f0779f743f70bf1b90d1e0591f464f4e0732f729f097701e0f2f75af9720f9709ff09ff658cfeb780f258bf783fd68c58afd784f782f707fdeb74b0f711dddeb114aff16ebeb102e10f1fd117170e170e677ff77ef677dfd77cf60076fefd10f0fd11d71d11deb2e100e1779f4aef778feb773f42044f777f775f676ffd776f770f774f6f8f0eff]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_11 := dS 788 [0x84821603748219160374948216364948216037482181636482181603748279160648279160374821603b64dd4821603748278d160378be4821603748216fee03709d4821603748216089374870d16036394827163748271a863748f0d21603727791606277916037482779160748271603b74dd2716037278d71603770d7160364870d71603733e27160372716036e372714e2f6037392716a0d37271a86a0d37482160a0d3768d71603668d7160a0d37382881603728816e8037ec2881603728819960379a288160373928816037288160ab372881a86037c82881603768288160372881608937ec81d27103781d271990373981d27103781d2710ab3781df0d21603781d48216037271854f6037a72f27160372710ed6037423f271603727160ee4f3709d271603727165f2f037eae2716037271692e0372719969d0373927169d0374821669d03738bb716037bb716e8037ecbb716037bb719960379abb71603739bb716037bb7160ab37bb71a86037c8bb71603768bb716037bb7160893748bb1603681dbb1603664d716036b82160b037b82bc65037b8cb165037972f216503720eb8215037b81650aa3750eb82108037b821083ae037d8b8216037b8f3d1608037216b2e036b8216b2e037ecb82108037b82150abd37b8219908037b82150d1d374adb829950374adb82650373938b82153739b8215e83739b82108037,0x4821a86037c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_11 : LevelN true t_T 6 t_d_6_11 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 1929 721 [0xafa5a5f8ad8a3b79cffa1fa7cffdb79bf8afa8a7cef8afa08dfd74af08df79af65add749f6d1f5a57b5f55a51155661e5a1e58add8a5a3f8a0d0d6d0f60fcf748f0fcf7cbf006cff0faf7caf7c9f55dd747f6cef7c9f5451155661e0d8a5a0f8a0d0d746f0d2cdd745f59ff02b6cdf0d0fdf744f0fcf4b9fd02bd0743fd0fbf6ccf0faf4b8f1a059ef6b0d44b7fddb40ddddd04b6f15c0ba115c7b7f0d7f06ffba0e09082f6cbf59dfd11d6cafdd7b2f0d6f5080f90102c59bfdd0606c9f01d0cc08df798f08df061090cc16c8f797fd10659af02b7b0f4b4f008df02b06c7f7aff04b3f1a11ba0d7f7aef0baddd0d6f5a6c6f2b08dfea796f40d0d795f0d04af741f5c041f0d0d5c5c740f5c0d041f6c5f041f0d0d00f9f73ff79ef794f06ff40d0dd073efd00f8f0082f46c4f79df797f0793f0adf0041f081f081f0acf0acf5adea0f7f0f7fdd5a45a4dd0073df6c3f8a8a5a5080f55a5dd00d797f005d079f06c2f6c1f0792f50e1f5dd001e079fececdddd0073cf6c0f5a1e5d55a5deaea1d0006ff0adf1e5a55eb422f0402beb77767f67725f42778af04007766f1b0d789fd765fd2724f048feb2b0b00eb2b2b41bf0093feb70cfeb0e1f0beb0405e404597f1e40b4421f41af0e4eb420f040f6f746f092f764f023f8c734f1b78cf745f0b0090fd0772f763fd733f1b0f5f677ff762f595f1bd761fd1b744f1b90b0,0xd6daf4bff0fafba57fef5aefdd5d4b4b05d739f005adf1a0e07f7f7f1f07defd2e0d004bef05d7bafd0738f0dd3e05acf1a2e07f6f7f0f07e2f5507ddf07e2fdd4bdf03caf500fadddd751f6d8f4bcffabafa426ffafad3b3b7edf7e6ffafa8a8a0efa7dcffafa5a9f8ad1e8add8a8add750f6d7f8a8a4bbf8aba8a425f8a8afadbdb4b4b8a7dbf8afadb0fcfdd74ff0fcf0ba8ad7dafd6d6fd8a7aff5ad0f8f0fcf5dd0d0f74efbad6d5fd7d9fd8a7b2f5080f0dddd50dddd74df6d4f8a8a55a080f080f5a5add55dd5a5a0fcf0fcf74cf7b7f7aef79ef0fcf7d7f7d1f06d3f079df0faf7d6fdb7d0f5a7fdb5d11dd74bf6d2ffa3b7b6f3bfafa8ad4baffaba3b423f3b3bd3b0efa0e8]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_12 := dS 772 [0x382130d50372130d5e80372130d08036c82130d50372130d508937c821830d503721830d5089371a2130d5037682130d5037288130d0362881630d037b92130d503721827d65037c87a18650377a1865089371a7a1650377a8816036b97a15036b97a16503727124d603738202d1603725b16036275b160373825b16037cb71603638cb716037382716e80720e27160372716013e377160aa36716e80aa37271acd603727160abd372f6d7603627f9d6036271ec2f6037f1d271603727160d1d3727166f2f0379a27199037271637d0372e9d7603627a8d603627149e60373938271637392716e837399a27103727160ecd37b9d27160373927de16037288d160362788d1603739288d1603727160ffd37b3d2760362780d60361fd2160361fd271603738271a8637271a86e837ec271a8037271a899037271a80ab37a1d271603727117d603739271a803727164f2f037272c1603727160fb372d3d7160371c716036382719160771cc6036271f8606204d7160372b71603649682760372716050d3727127d6037b1d71603601d2710362714c0362714c6037da716036c82718603727186089371a2716037b9271036b9271603727130d036bdd716036384821603748216e8037ec4821603748219960379a482160373948216363948216037482160ab374821a8636]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_12 : LevelN true t_T 6 t_d_6_12 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2055 784 [0xdf08df02b75cf6e2f500e08df5cbf4cbf08dfba08df42af08dfd08df1a08df7a5f08df75df0fcf4ccf008df103f75bf5caf00c7f7e8f7c1f11467f1617a3f10140e1981ff10e0809f5e05c9f466f01a1e03eec5c8f465f0eec429fec559944ecd47a2fec1000f8f6e1f5c6fdd16e0fd808f4cafd1807f4c9f0adfdd468f5c5f02c00adf806f4c8f0adf0adf6dff1a0805f4b04c7f4c5f04b4b0804f5c3fd14c6f105c2f6116bef803f7bff101f101f114c5f1610e0181cf1dd1e10100e12e0802f00551e016bdffa7beffafa4c3f162e17a1f1106116bcf5a7bdf5a5a1101612e5a819f5c0f0d06801f6073bf07fff0e0115062e07e4f7bcf4411450f0e17a0f190e6181af16b1f7e3f7bbf44114c2f162e179ff116b1f066116bbf7e1f7b9f4411550e611e0817f7fef5bffdd816f7e2f5bef04b0dd00d7fdf7fbf3e05bdf4c1f2e072ef00d01e102f72ef07fcf10906907faf091e05bcf454f01a2e0759f6def7d8f57b8f5101f1edbd6600eaea8a8a5b3f8a5ddb8a5d808f758fdddd100f807f757f5b2f5080f80af6ddf0fafd7eaf0fff756f754f73af70df6dcf0fcf5b1f01df0fcf428f0fcf7f9f7f3f7ecf7e7f0fcf7e0f0faf806f000fcf01dfddd806f755f4c0f0fcf5080f7c0f0fcf7e8fd753f0fef7c2fdd0fcf806f752f71df6dbf6d9f6baf000faf5b0f0e025f0faf427f0faf7f8f7f2f7eef7e9f550faf7dff,0x5e3f0907070e92e09005e1f455f00e1a0e05e0f090790076b3f708c5dffdd5def09070dcb09070076cf07faf07bd1e05ddf4d4f01a2e0eb076cf7b1a7b001a0970705ef162dd4d16019b07b10076bf03caf0e03d0f00dbdb3e5f02b2b4e07b0e08c8c3e6f3e07bca0d07b07b7ca6e9f5d8f68a5d7f8a0834f82bf824f8a81df768f6e8f8a7d5f50e08a8a5d6f8a8a4d3f8aba8a42bf8ad8afa8a5d5fd8a7adf8a5d4f08a833f82af823f767f6e7f813f7c8f440e50661e0eadd082ff6766f6ead0eea82ff0eea66829f822f00765f6e6fd55d0812f7c7f048f048fd0d811f4d2f2c11764fd0810f5c04d1f9821f80ff0e012e0016f016f4d0f01a2e09980ef7c6f99114cff160e17aaf1015c07a9f7c5fcc0e10763fd07c4f5d3fcc05d2f1a0cc15d1f00c8f80df011e05d0f105f01a2e011828f911017eaf7c3f9911104f160e17a7f16e5f010f9f17a6f762f5cefdd1761fd80afdcc820f760f02c75ff5ccf0d0675ef0fcf4c]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_13 := dS 781 [0x1d217b03601d2167b037214c08036ded214c5037215e2f4c5037214c7b036214c608037ec214c5037214c995037ded2165037215e2f65037214c67b03701d214c50379a2167b0379a2160889379a214c503721494f6503721a867b037a53f21650376824c50366824c65037da1608036da19965037da1a865037da167b036da14c5036da14c65037cb18165037181650aa37218f9d6503721d54f65037f1d21816537218165d1d372163fe5037218a8d65037215c2f65037b3d21865037e72f2165037218686d5037c8218608037c824b1860372d3d1865037c81c18650371c1816503738218196507c0e218650372184c50362184c65037c9265036c921865037c921653601d2181503721814c5037c92165037da181650371a2165e8071a216080371a239d1603725b2f165037e6d1650361ae6d165037e6d18165037382ac16507d0e215036d0e216503719b650362181f865072b18165037c8288186037288186089371a28816037d8218603638b9215037b9215e8037b92108036b9c825036b9c8215037b92195036b921508937b9213ee5037e6eb9215037c9db9215037b921d1e036b921608037ecb9215037b9219950379ab9215037b92150ab37b921a85037b9c8265037b921965037213ee65037e6e2165037b921d1e6037b9c82185037b9218508937b91a215037b968215037b92881036b928816037]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_13 : LevelN true t_T 6 t_d_6_13 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2111 608 [0x16f70622111e2000e61002e21e12e47e647c8f858f71e0861f200048f7c7f857f77c6f77400717c5f11772f7c4f849f606f40e0771f605f1a07c3f77400770f01a447c1f848f77176ff0401064847f855f603f4854f602f601f853f9a101f7bff852f701851f12211485cf845f83ef220e426283af261e20e4264d4dd4d485bf846f83df839f2845f1e10061e0115fdd0d47bcf71771af1481af47bbf84ff6b3f4def42ef23ccf1115f04819f4ddf042df204784ff0747b9f850f700d05fdf044860f5fcf4085ff5fbf60114fd114f818f7707710066009ad114f0114f859f844f700185ef1113f0e08c8c4dcf03e1a001a69ad9a112f00e10e050062e070e0fa7bef843f83cf3cdf15a7bdf842f70e0841f7fef5fafddd840fd7e2f5f9f4b0d40e045f8f401a03d0f7e0851f5f6fda07b0d0dda7b0855f1e05f4f4dbf3e0d01e111f108fd8c8c5f2f8c8c4daf8c108f8c00d108f8cd84ef8c84af108f8c110f0108f817f5f1f8c07b0d6d8c10ff08c08c8c4d9f3e010ff010ef7b010df816fd071afd6d0109f10cf5eff10bfd849f07b0083f6d8c07b847f0083fd0d1e05eef4d8f1e00e7b01e10af0402b7109fd5ecf0083fdada77b0d00b0f7d4d6f005ff05ff5eaf0075e8f10406402b108f841f5e7f8c6d840fd605e6f07b8c0d9b107fd8c07b0d6d00d7fdf7fbf1e05e5f4d5f2e076df090d01e106f76df07fcfeb902b,0x221e10e413e62244869f1e47bbf224e1f2e420b0e242ff260bf11b161e21e10e4162e1869f04e0f0b1a01b116608f10702e611b1b869f1bd1b11a64dff6110622110e41611223e60e47b9f1e200221a200611]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_14 := dS 782 [0x1f8608069a21f865073921f8650721f8650ab721f8a865072ac1f86507753f21f86507268e1f865071f859d65063821f8650721f865e80721f8608037ec21f8650721f8996507159d650366821f86080768216080fa7b5d216080372f24f16503781e165036382a9160372a916e8037ec2a9160372a919960379a2a916037392a9160372a9160ab372a91a860376867ea9160372a91f86062a9160fa6204d16080379a204d15037204d1a85037c8204d65037204d19650375b3f2165037268e165037204d1f86507204d1650fa7204da91603721f8682e50721682e50fa72a91682e037382b1650372b165e80372b16080362b19965037392b1650372b1a865037682b16080372b1f865062b1650fa62ba9160362b04d165037c53f216503749f1d2165372167e2f5037491c16503749682f8650749682a9603749682b6503768c92650374921f86507492b165037ec2165050d716508ae3621194f650374a2f165036ec2168b037219968b0379a2168b03721a868b037c82168b037682168b0372127d608037ec2127d50372127d995037b53f2165037213e2f6503768227d650372127d68b037216aee8b037b1d1608036b1d19965037b1d1a865037c8b1d16503768b1d165037b1d168b036b1d127d650372189e50362189e6503748e1650361650813f36ec2167b03721394f65037219967b037953f216503701d2108036,0x682196080372]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_14 : LevelN true t_T 6 t_d_6_14 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2154 534 [0xd4eff2fafad7bef778f6f7f4eeffadfa0bfafa889f430ffa6f6fd1122f121f777f4edfdfa16fad1d776f120f11ff6f5f4ecf61dd21d1882f1023f1886f16fad1dfafadfa166881f11d2e16f4f1e1881fdfa1d22fadfa61ff0880f11d111ef0e167d1fad772e1011501661e17700d4ebf7beffa2fa874fd4eaffadb4b2873ffa04087df6011dfd1177077100610061df08a1d1d1012c161cf066f3f0111cf775f0fcf4e9f05a0610774f5a011bf6f2f0faf4e8f6db87afdb5a5a16f1ffa7bef114e7f162e1d3e16f0f8adb1e14e6f1611dbdb104e5f1a0728f04e4f618f07617f06102bf0e611061102bf1e6106621d5a171225a5ad4d47bdf773f6eff2205a1e2b000a11611af1bd5a16119f6eef01d0874f873f7bdf5afafad0e16edf3cdffafa162e1118fd6e16ecf0e9a1db161e16ebf5a7bdf1e101610e01176600786ef616f0786df101f17871f870f486ffdd2d42d86cffa186af4086bf5a1701b4e25520226600117f81bf6220e00e20e060e01bd2615f02b1b4e3f1a0614f044d44e2fd2040d1a000c9f071612f061a01a22e00e200e1a1e077260040702d2040722e00e200e1a1e062e21e1611f11e413e6610f660e2110e20e060e104e21551022663e11b17060ff00e61e47bcf220e423d1f229]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_15 := dS 783 [0xd65037682f2165037c821650ecd7c821642d037c82d7d65037082f2165037c8216bcd037c8280d650372a8e165037216cee503722c16080379a22c1653722c165ab372f5d2c16037872f216503777d2c165037219ee650379a2165fb378dd165036c8216dfd037c88dd1650379a24b160373924b1603724b160ab3724b1a8603751d216036c851d216037c82f5d16037c8982f4b1603724b2c1603724b160fb372d3d16080379a2d3d150372d3d1a850371b3f216503724b2f1650372d3d4b1603724b16eee0371c1608036391c1650371c1a86503794e165036c81c16080371c2c1650371c1650fb371c4b160361cd3d16503738219160b07382bc196507382199c650738cb1916507382191608072191637d50739382191657382191a8657a1d219165072191650fb73811d21650711d216080372e24f165037216e2f5036216e2f6503731e165036c0e2160803739c0e215037c0e2150ab3721a54f65037381cc65061cc608036391cc650371cca86503719fd65036113d6035113dcc603638191cc650719113d6036c81cc6506682160b03768cb165037681650aa37386821608376821608e837d86826036d86821603768f3d1608037682f6d650376b3f2165037216ae2f50379a682160837682e9d650376821642d03768216bcd0376821608ab3768280d650375ad6826503768c82608037682d3d6503738682196507,0x21603d036c821603d037c82e9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_15 : LevelN true t_T 6 t_d_6_15 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2196 634 [0x5f0112cf783f8b7f501f0d0610782fd012bf704f8b6f500f68add781f703f8a8a4fff5ba8a432f8ad8a1e05d637f8b3f8b2f58abf4b4b636f408aaf081f081fd404fef4f9f04b4b0d635fd04fdf634f1a0633f1632f4fcf074fbf6110631f61106101f101fd7bff780f702f224faf8aef1e2b00d101f16701f6112afd0e1700f10a0a1171001b10e5b8aafd0101f8aaf170101fd1270e16fffdd1e14f9f1610e011fbfb6608a7f885fd881f884f893f8a8f8a5f4bfa7777ff8a4f6fdf8a3f8a2f19a4f7f898f8a8f4f4f9ad4f5ffa4f3f0063e21e10e411b2e11b60e2111e20011610e1a0023f006b7f007129f8a5f8a4f8a3f4f4f8a1f129f129f8a0f129f89cf129f81cf77ef6fcf0a0a11d129fd881f11d5b00128f0224f3f0e05001a2e077df0e0d89ff77cf0128f01dd189ef05ff106fbfd9a127f000a0a1010e05001b4e077bf0e0d6eea7d7d1e5d5e502e101077af1016faf004b0e50d3e10101010d0e00e103e189af0e1d1d02e10104b03e10101014e0126f00e100e100e1d3e14885f2042879f896f2884f287cf4271d895f883f20287bf048f893f62cf4b4bdd4b4b462af440b487ff87ef0044878f4875f44d404f2f431f4892f6b4877f7baf45a4891f5b0404882f0711070e1629f066f9f00bf9125f0890f0744f1f88ff2042876f88ef20407124f0779f123f24088df2047729f07626f4f0f42625f893f19a,0x440044006b6b647f6b2e40b4433f4646f0048adf645f07644f07786fda0642f0408aff8c641f507f0406640f040763ff0407785f40763ef76663df506f6440503f4faf0706f112ef1784f12df8b3f4505f8baf0504f104060b2fd10663cf502f6063bf1b0e481ef1e2006600639f0448acf8b1f47270]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_16 := dS 784 [0x620ee6503621996ff2f0372199608d1d37f6e2996503720ee99650372117d65d1d37217cd9965372199656ae3721ac2f996037216b94f50374ad8ad26503721679d080372161b4f5037219962f2f03724cd679d50379a2160b037d89a2160379af3d16080379a2199080374ad9a21503721637d5e80721637d080371637d994f5037582f216503721a8d60803739cb1653639165aa3639f1d2165373921a8d50372199650ecd72199642d0374be2160369a2d7d15037f72f2165037214bd608037392cde16037214bd642d037b3d2608036b3d29de6036b3dda2f65036b3d21608037280d60803611e280d650372d4e80d6036b82f80d6503611e21650373821a860b3721a86bee537cb1a8653638cb1a8653721a860b037cb1a8650371a865aa361a865e8aa373821a865e871a8650aa373821a86083721a8608e837d821a86037f3d1a8608037ec21a8080372f6d1a8503721a89908037f1d21a89953721a8995d1d374ad21a8503721a865d1d3773e21503673e21a85037280da85036280d1a85037a1d2165e807a1d21608037a1d21996507a1d21a865e87a1d21a8995072117d608037f1d2117d6537a1d2117d6507f1d21a865372d7d1a8503721a8642d03721f1ea8650721bc2fa860372169e2f50375adc9d26503721686d080372186d50ab3721a86c9e037392186d50372cdd686d5037d8c8216037c8f3d1608037,0xf1d21608037e62ff1d165037f1d219960837b9df1d216537219966fe03721608d1d36f6e26503]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_16 : LevelN true t_T 6 t_d_6_16 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2235 507 [0x9f12ff138f28d1f8d0fd2687f02b4e47c4f78cf717f22686f21e421b2441f0e211685f11e4166e11e21e00e200e1a0e0684f02b12ff683f2137f682f16681f0136fd67ef1667df1667cf061068cef40d67bf1a44001a1167af06d1b43ef135f94041f40404209cf717700bf12ff674f00cff70673f074008ef7c3f08ef443df482af2272e2134f829f789f71e27278cdf828f1b71af8ccf677d2670f02b0e466ff401a043cf01e42e07d71af66ef0406404517f1a0788f0fcf519f008df06404518f1a0e4220e42947c1f428caf7e8f7c1f1146cf161d10140e1077fd17717160e1710e47c1f439f204008bf20223e00e200e1a0e0787f66bf040798c2f90e0809f3e066af46af01a2e0077f078c0f0070e0223e8f0e008af72e0787f669f04007666f00bf8c9f665f7abab22133f823f7709f22ab2d133f2250ef1a0133f8c5f27726077abab8befab22132f822f8c7fd2ab8c7fdabd132f8c4f28bff0eab660f00bfd22d50df1a0438f09ef440041f44050cf821f2516f437f250bf073f131f0b5f0b5f130f515fd089f65ef70e4820f222e42436f0e21b1b46df1b21b1e2774d729fd2246bf2e421b0e4d4481ff729f8bdf6b3f469f435f2d065bf01b0ccf77d512f0ccf12ff02b0ccf0ccf0e78bcf950af089f509f1a0511f61510f60657f068bbf402508f1a06b3fd9708f50ff609d6d847f648f434f08b0fdb081f0404,0x51af12ff09cf0d131f12ff68]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_17 := dS 774 [0x3719d214e803719d2191403719d2181403719d2cb2f1403719d214093d3719d2e0d1403727cb2f1403727140cf4f37266d14e8037c8266d1403768266d14037266d14093d37c6d266d1403748214093d37482e0d140374821814ea3748279140ea7482140ea3b72779140ea728814093d376828814ea372866de0d1403728133d503628e0d133d503728714093d37287e0d1403762d2160362124d60b03721699e0b037ebd215036ebd216503738ebd21503738214fe503727b2f1650377dd165036382c7d16037387dd165037219c60b037d92f165036cb160b036cb124d65037cbbc165037cb19c65037205e16e803781e165e803721094f6503721294f65037592f165036d0e215e80372118d5e803719b65e803716e3d03516e3d0aa36f0e1650aa373bd1650363bd1650aa37381650aa616e3de8036117d650aa373bd165e8037b5d1650aa37ac1650aa372124d608037219c608037cb160803616080aa365a2f1608036216082c4f03721154f60803721608703f037b3e2608036b3e2160803722c2f608036d8216e8037d821694d037d82172e6037d82168e2f037d8add160362160894d0372172e608037add1608036092f1608036f3d1608e803750ef3d16036d8f3d16036e92f1608036d8ec216037ecf3d160803721acd6080372b3f216503721f9d60803721c54f65037d821996037f3d199608037f1d2160836,0xfd271403727133d03627133d0ea37271f840ea7271090ea]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_17 : LevelN true t_T 6 t_d_6_17 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2259 617 [0xdf46c6ccacabc8ecfcaca0ebcdd406b6b401a044ff01e42e06a3f1a221b13cf08c0e08c8c51cf3e013cf01e13df040da8a9f6a2fda013cf08eaf6a1f09076a0f6013bf8dbf11770e10e0660069ff08a08e9f218ebf13bf01885f40469efd1e21e00a0a0e20e0600221e48c9f4834f0e200e1a2022abab2644834fd7004884f4d102208ddf220660e2111e200660e08dcf0785ef5b5bd8e2f0e5b2252204b55e5b7228c6f0e505b220897f2205d0e5078ff7707e2048f048f223e78e5f220d830fd0d048f8dff9a13af0e078ef000a0a1010e050062e013af02d2048f830f0c6f71e28e2f240e28c7f28dff482ff7e2d3e2048f22028c8f7228e0f8def220d82efd8bffcad220e9a82efd883f9a9ad048f0861f1d7698f1afafa404697fd221e48c5f896f447c8f0e200e1a206e24225520048f048f2b2b28c4f00895f28d9f7c7f0e4545221e4221a40e01b401a04b2693f02b0e4692f1e49ebeb4ebdeb44bf40402b2e44e04691f400e1a1e0d44af4b68df6bd449f6b1a0448feb8d7f1a447f406b6b401a0501e40d0e00e6b68bf6bd6b4eb8d5f1a4446f0e40e02242e01a00441e03e40e0204af03e45440e01e4001e400550440d003e4040e05002242e00b0e0445f139f041f040451bf1b00107407c6f091f4444f400748d4f408cff68af0093f443f8d3f412ff04d7c5f00bf00bfd12ff138f12ff442f0e12ff8d2f12ff,0x81a1a8eef1a1a0e08ecf0e08f0f08ecf2a8eff8f1f0bad00babad002a2a6bd7a0e40babad0e03bdbdb2a3bdbdb48e]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_18 := dS 785 [0x8c3d21403768c3d2140837c3d2a91403738c3d27140748c3d214037c3d28814037c3d7140aa37c3d221d71407283bd145037287140aa37685a2f84507685a2a940376826fd450375a21f84507685a274037485a214037892f271403795d5a2740372821b8d4080728271b8d4075a21b8d4507221d102e4037282b1408037282b714037a6e21080362881865d403721865d095037d63f21845037a6e2827103738e2450367a2765d403738e2145037282122d080372827122d037221d122d50372165d22d503728110d408037287110d4037733f214036f8d214e8037f8d2141d4f037f8d214093d37d8214093d37f8dc82140372143d4f0367a3f214036d8c6d240362f4e14e8037f8dc6d24036f8dc6d2140372f4e14093d37d82e0d4036c8266de0d40370fd266d140372133d5e80372133d08036c82133d5037c82e0d33d50370fd2133d5037266d133d036f8d2e0d40362133d5093d372133d84d036c6d2133d5037266d133d0ea37f8d68214037682140893d37d868214ea37682133d503721f8484d062e0d1f845076821f8484d076821f8408ea76821484d0fa76821408eafa76821fe2f5037298e1f845072a914093d37682ab2f140372a91f840ea72a9140eafa7ebe2881403737e2181403721095093d37210984d036ebe210950372881090ea372d34f14036274c2f14037272c14ea3771cc40ea37c827e0d4037,0x221d714e807221d719140748221d14037221d8814037221d1c84f5037221d1474f403728e921d7140728e9179e4507d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_18 : LevelN true t_T 6 t_d_6_18 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2290 209 [0x110140f140f1e0ca0461f460f45ff445ef45df045cf08f9f45af459f458f400440eaa220b0b2ad4450f220e8b768f9f4d456f96455f454f909774455f40454f00e40e0813ff013ff7a330044553304e46a0e46a46a42e048e0d895e1a6c6c1e09091a08eef07b1a0e08edf2e046e091a1a0e00e8b1e098f0f7b8edf8f7f6b6a013ff06b6a08f6fcb09fafad8efffafa2a8eff6d8f4ffa2fa237a045fdb045f08f5fcb092a8f4f6d8f4f7a42ad2adbdb44d8f2f00991a1a3e09d7b50e08a8a802a0]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_19 := dS 790 [0x403640e482143648214f93648214f9037384821405874826b14037c84821405874948214358748218143587214d1403648214d14037fbe2140364827914058740e48271437482714f93748f0d21405872714d14037277914058727140413f3733e271405872714f9a0d3728814f903738288140587c82881405870ce214036282f5d2c14372822c14083751d282140372824b2c14372824b14fb37281c1408037281c2c14537281c145fb37281c4b1403777d2140803777d24b14037bad24b1403728219145fb7bad2191450711d28214083738a0e214507a0e21408037d8682821437682814083ed3768c8282408376828219408372821f840807682821f84087682821408fa7282a91f8407282a9140fa768282b140837282b1f84507282b1450fa7282ba91403768282148b37c92821453728210908037282881090372888110d40372825b1403728272c1437282714fb37281c71403777d2714037bad271403728271f840771d282710372827109037494828214374828218143748282791407482821403b7482870d140372827791407682828814372828814893727132e40627132e40372827132e4072870d714037271964f403728e919c4507d828e91403728e9145fb66828e914083728e9a9140373828e971407c828e971407f0d28e9714074828e91403728e9881403768221d140837221da914037221d1095037,0x7110d40358749e3e214037e3e218140372534f1403638292d140658d21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_19 : LevelN true t_T 6 t_d_6_19 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2299 314 [0x5bcf087abad00e2a00edb90af3b885c5c5bbf5cea113b3bfa3bdd8a002b2b5b6f2b8ad8a1e08a8a901f8a007a6a908f8a001e100f5b5f100f8a900f8a55908f55b4f02ad5b3f903f7a05005aff88905f5aef902fd85adfd02a0dd05acfd8ad8afafa50e08a8a100f100f5abf100f8a2a6a05aaffa0e8a2a2a7a2afafadd5a9ffa2a1005a8f15a7f8fff12ad8a2a05a6f2a3b8a5a5f02a3b5a4f3b5a3f8a8a5a2f08a2a3b5a1f3b5a0f8a59ef6b557a2a00505f3503f34fff4fef334fdf3e34faf4f9f4f8f4f7f34f6f4f5f33b4f4f3b9a4f3f3044f2f406b08fdf5b434f0f424eff324eef4ebffa2fa4eafdb141fdb8fefdb4e7fdb4e6f8fef5a1d104e2f204ddf455f7b4d4f4d4f4408fcf4d3f4c7f18fbf4c6f14c5f4c4f4c3f450f454f4bef8fdf4bdf02afa4bcf0efa4bbfdb54baf3b2a4b7fdb40d04b6f2a3b2a2e3b4b2f3b2a0445a2e48fbf0e2311325a21d1d0acf5db6adb6a324]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_20 := dS 785 [0xb140807a33f21403638fbd214507fbd2140803738292d6b140758d26b14037d8c8214058721403d0586c821403d058726b1450fb7c8214dfd05872d8e1450fb7c851d2140587c82f5d14058724b140fb5876821432df93738682145f9738682144a076821408f93738682140858770e682140376821432d037d8682403587386826b45076826b40803768c8240805873821fdd450721fdd40803721f845f90721f844a0621f840805872a914f9037382a91405875a3f214036053f214036c82148b0587d43f21403671d214a036da145f936da144a03638218144a0770e2181403701e218408037382186b4507c82184080587c824b18405873dd214080373dd2434f140373827fd145071a2145f9071a2144a061a2140805871a239d14058701e288184037c828818405873dd288140371a2881405870ce21814037d821840358721095f90373821095058721094a03621090803587c821095058701e218095037c821809505873dd210950371a21095058728810903587110d45f903738110d450587110d44a036110d40803587c8110d450587c81810d4505871a110d45058788110d4035872344f14036fbe214f903728b2f14f9037382714f90738271426e0738202d14058725b140586275b1405873825b14058738276b140727140fb5872714003e372714050d587c82718405873dd27140371a271405872710903587,0xa3f2140363826b140b07382bc6b45073826b9c45073823c2f14507382109e45073826]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_20 : LevelN true t_T 6 t_d_6_20 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2317 385 [0x552a2a1e03b656f923fda655f654f3b653f313b652fdfa919f922f3b651f8fa6e40e0922f64cf3b9ad64bf308864af1d0500649f0e0648f7a6b6b004433144f144f647f144f4646f0163af639f48638f637fd91ff8636f488d635f91dfd630f8891df62ff291df62ef3b89a91bf62df8891df919f62cf4918f2447add62bf917f2084d62afd4919f628f9ad4627f2626f423b624f340623f7c917f7c621f7c917f20e111ef11ef620f11ef1dd61ff08a2a3b61ef3b61df117a2a001e200614f1e2001e21160ef8b8b3e2113e21160ef70e183bda913f607f2910f11b912f0e00b4da604f1603f4602f0443b600f3105fffbbbb2e1a5fef1a0210bb05fdf405fcf0b2ad905f5fafd904f805f9f82c911f0e05f8f90ffd00905e4f913f5e3fd9b9b4e1a5e2f1a0d05e1f5e0f65dff0905defd07b5ddf005e4f910f35e3fd142f142f000e1a5e2f1a2e05e1f90ff5e0f142f5dff142f005def05ddf05ad2a2a50e00e8a5dcf7a3b3b08a2a5dbf908f3b5daf3b3b5d9f3b5d7f8a8a90df8a8afa8ad8a8a100f100f5d6f100f8afa8a5d5f90bf5d4f85c4f1d88907f5c3f80906f5c1f5c0f905f5bff904f0805bef890cf05bcf]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_21 := dS 789 [0xda71403748bb279140748bb21403b74808e2140374822b2f1403738264d71437264d714e83724e27140624e271403724e264d71407264d7140d13f72224f714037271402f4f372714e8f03f377122e40aa3738e92161d50738e92c7d1407e9219c40b07e9cb19c4507e9219c40807d8e921494d07d8e9add14037d8bc3f214037e9add1408037d8c8e921407e921403d063868e9214087d868e92403738e92a91407c8e9288184071ae92881407d8e9218403738e92109507e9210908037c8e92109507c8e9218095071ae92109507e9288109037c6e2881403738e9202d1407e925b1406e9275b140738e925b140738e9cb71407e927140fb7e92714050d7e9b1d714037292f2714037c8e927184071ae9271407e927109037c6e27140373848e921407c848e9214074948e92143748e9218143748e927914074814e21403748f0de921407e92779140714e271403733ee927140768de9714037cc3f271403738e92881407c8e92881407c33f21403643d21432df907a6d214f9037e0e21432d03720c2f14f9037218a4f5f903719b45f9037382161d5058738169e450587382c7d140587219c40b0587382145fe06382bc144a0738219c44a07219c40805872234f140363821432d06a6d214036d8214f90372141ad036d82141ad037d821494d0587214081ad0372140894d0587214ec4f0362fde14080372334ffde14037,0x271dc089374821dc036bb25b14037a82f271403727140e03f37bb271f840771dbb271037bb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_21 : LevelN true t_T 6 t_d_6_21 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2340 261 [0x91a146fd01a1a0055dd1e1a007adf8a7acffa2a7abf7a1ffa47a0f7a0f479cf92ff79bf799fd1796f00795ffa3b1efa0e8ad2a3bfa8a791f7a7afa8a790ffa008a00e46b6b1e0db3e40043420929fd81e07b145f8a08fcf1e8a3fdf8ad1e8a92bf8ad8892af08fbf08929f8002a8a5db929fd58dbe8a06b04e40e086abf20924f091ef928f06aaf880d6a7f917f00802a06a6f0906a4f301c06a4f926f6a1f925f36a1f3b69ff8a923f469ef23bd3b1b1b69df1b22e83bdad69af2d83b699f7cfa44697f2a6e08891df2924f3b1b1b696f1b21e82d6b6b1a91cf2e1a695f1a0e081e091bf690f880e48891af914f001e144f68ff144f0e6b68ef68df1e4068cf4468bf1e4002e402a4]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_22 := dS 778 [0x3b7993f2714037a9d271f8407a9d482791407a9d4821403b748f3e214037482140c03f3722a2f71403727140713f37271405f4f37271406f4f3727173d0a0d37693f2714037271090a0d3748214036e372b04f7140374868d214037298d1403628898d140372cb881403746d2881036e4d288403628863d40360cd21403654d8814036288140aa372882c1403721483d0362881483d03721c88140377c3828814072881431d362881431d03728814f2e36288173d036288143ad03747e21403638288191407288191403c711d28814037386828814376828814e837682881940372881f84062881f84037288140fa622b881403728814050d37288140a4d3728814e8893771d2881036eb214036eb28814037da8814036da28814037d9d28814e80728814e8000e7382881dc0372881dce8037c82881dc037682881dc0372881dc08937d82884e8037d8288494d037d8c82884037d8682884037d8d9d214037d821dc0362881494d0372885b140372798d1403728814013e37271483d03728871f840771d28871037eb2714037da8871403728814e2e03748288791464828879143748288143b6384828814374828814e8372887914062887914037482887914072881403b6482881403b74dd2881403728814036e3728814e8a0d37f3e214036d9d2714e80748d9d21403738271dc037271dce8037c8271dc03768271dc037,0x20b2f714037270d7791407270d714]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_22 : LevelN true t_T 6 t_d_6_22 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2355 357 [0x2a8a7cffdb2a7cef00114cfaa947f946f0dd7cdf8a8a7ccf8a8a400114bf07c9f6a6a8a944f8a935f50e01e8a1e3b100f93df47c8f6a7a42edb7a7a0b6a2a6edbaa7a446a4e06a6adb943f1edb7a7a557a7a6a6a446a0e7a40edb8a07c7f2a881eaa14af001e6b02a0b93cf7bff8a945f945f7a7a8e0d7a6a4e08a4e02a2a001edb7a2aaaaa941f942faadaaddaa941f7a408d7a2a2a0b93bf0b937f0b7bef0e7a0e0b7a7a2a0e7aaa2edb47bdf940f2a2a4493af0b7bcf0b6ad0b1e6a08fdf6a0b7baf002a2ad0b6a6a442a0b939f41a93af1a02a2a0b938f44d0b0b7b9f7bcf1a3b3bdd936fd7a9d1add00b0b936fd2e7ad1a1a2e091a1a1e0aa3bbaba934f40e3b2a002a102a6933f149f2a4962a496002a2a6932f42a3b3b2a0e3b2a2a7a2a3b2a4e7a2a0edb7a0eba7a2adbdb7a2a02a2a3b7a2a0e3b149f3b3bd3b3b8a8a7a08a6aba931f149f4e2c1e7a2a0e7a6b2edbba930f148f3b3b001e5002a2a6a0d9bd7a147f]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_23 := dS 779 [0x279181407485dd27914074825de79140786e4827914074828de7914074814e27914074827916bd4073848279140740d482791407482791403c74827914e8077c48279140748279191407494827914374827918143748216bd40374821416e03b77ad482103b6e4d482403b6482b8e403b6482b8e1403b749482143b6494821403b748218143b6482181403b7384821403b748214e803b77ad4821036e4d4824036482191403b7494821433b7482181433b72791403b6482791403b748258e14037482140a4d3771d4821036482184893648da1403648da214037482132e406482132e4037482140005f64948270d143748270d1814374820b2f1403748270d79140748270d1403b746d48271037482763d40374854d7140374827173d037282f271403748271090374826de14364826de14037482bdd140370dd3848214074821416e03748218ee036481a3f21403748214e2e3648214e2e0373848274d140748274d1403c7485dd214037482140313f37492779140727791814075dd2779140786e27791407278de7914072795b140614e27791407277916bd407382779140740d2779140727791403c7277914e8077c2779140727791914070dd27914062795b140372716bd40370dd48279140748274d79140749271403b727181403b77ad4827103b74827b8e403b77ad4827103748274d1403b727791403b7258e714037,0x48210903648218109037482110d4037494827914649482791407482791814648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_23 : LevelN true t_T 6 t_d_6_23 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2376 459 [0x1e1ad7faf975f95ff1e1a0e0956fba0e0baba7faf0ba971fbaba7f7f95bfbaba976fdbad976fdbadba976fba96ffba7f6f1eba95afbadbabad14cf3b2a3b8a8abaddfad7a94cfd7c8bad8a2ad8969f8a901f3b7f5f0efad8adba2addfa935f7aba94cfbad8a967f2ad02a95bfd2ad2a095af2a6a07f4f8a94cf7a7a8a8a966f963f8a959f7a7a88baba6e8a2a7a2a8a0e2a8814ef0e8a2a2a0e8a14df7a7a882a962f14df0e8badbaba7f1f95bfbaba960fbad960fddbabadbadba960fba7f0f95af2ebadbabadbb7a814ef0e7a95ef95df959f8a7a7a88ba4e8a2a2a6a5e2a95cf88d1a95bfd1a2a02ad95af8a94cf2e8a14dfdd2a2a8a7a881e8adba2a14df7a7eff2a958f1e2a6a0eba7e4fbabad0ebadbad0eba7e2f3ebadba2a2a6a1eba7e1f7e4fba2a2afafa3b2e2a1e8a2a2a8a8a2a2a7a1e2a07defd7ddf7dcf8a7dbfdb7a950f102a94ff7a7a94ef1094df102a2a0953f949f00edb2a2a5507d8f2a7a14ef2a94cf0e08a8a94bf8a1e02a8a0e08a8a2a2a5502a7a3b2a8a02a94af2a2a3bbabad2a2a3b3b2a8ababad2a8a2a8a2a2a3b1e2a8a8aba7d5f8a8a92cf951f92cf8a2a2a3bd7d4f3b2a8adba2ad2a3b7ad0e3bbabad8a18a2a8a8ad0e8a14df8a2a1e8a2a07d3fbad14df1d2a7ababad2a87a7a948f2a7a2a14df7a948f1dba2a14df2a8a7a2a12a7d2f]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_24 := dS 780 [0x718403740d1a2714071a2714e8071a202d140372e6d7140373827ac140727ac1403c727123d036719b4036382710903740d2710903727109033c727109e8037d5d271036c8271809037271809089371a271090372710903b4d727184050d37f0d271090372719140d03f72fa2f7140370dd25b14060dd3825b140738c23f27140738271416e074dd214e2e037e52f2719140727140fe4f37a93f2714037271090310e738274d5b1407274d5b140372fd274d1406274d14013e37274d71f840727144d4f03771d274d710373a3f2714037da74d714037385dd271437385dd2714075dd2714e8375dd271403c72714e8513f37482bc14037482cb14037480cd214037482edd1403746d482103648263d403648263d140374854d1403648298d14037e1d48214037482140aa374822c14364822c1403748214fb364821c140377c3848214074821431d037482173d03648282f21403756e4821436482143ad36482143ad03738482191407482191403c711d482140374821cc4037482140aae37494821450d3749482143bae748eb2143649eb214364948eb2143740d4948214374948214e83748214050d37482b1d1403748eb214037c84821843648218194361a48218143748218143b4d748218109363848218143740d482181437482181433c74821814e837c84821840374821819403749482184361a48214037482ac14037,0x38271819407271819403c7271840a4d37c9274036c92]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_24 : LevelN true t_T 6 t_d_6_24 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2428 356 [0x981f1dd980f958f6a2a6a6a6819fd66a2a44698ff957f46a4995f88818f994f1d993f97df2e0dd0097cf3e0d9660d0d097bf1e01a984fd956f09b0152f097ff11fa8a8a814f1e8a2a8a2a0e8a151f3b3b7a7a02a2a02a02a2a881eea82e7c10e150f0114ff3b3b0e7a2a0babad0e06a813fbabadba2a496ef7a06a6a983f96df8a7a7a841e8a008a8a96cf8a8e06a982f8a8a96bf8a7a7a842a0935f8a008a812f01eba805f2a2a5500e2a0e6aba92af907fba804f2a2a6a2a2a4803f7a2a0e08a8a96af8a1e02a8a02a2a1e8a2e2a6a8a8a008a8a2a2a5502a981f2a943f2a980f944f2a00802f0babadba8a985f969f97ff989fba800fd0eba97af968f2eba0e2a954f1e0d1ad0e1a1e0babadba979f965f97ef940fba97ffba7fff97efbabadba5978f964f6a4ba984f929f905fba7fef2a2a02ad1e2a6e0967f95cf0d02a02a1a1ad1a1a2e0977f961f0956f014bf981f2a002a2ad1a2a0980fd002a2a0e6add0e6a1e0976f960fd0e0d02a86abad5d]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_25 := dS 786 [0x9371a2122d5037288122d036382107d40372107d4e803744d2110d40372107d30d036c82107d40372107d408937c821807d403721807d408937c9210d450371a2107d4037682107d403721f810d4507d8210d40362107d09036d5d110d503627161d0363827161d03738202d1a9e037202d19c403738271a9e03777e25b1403777e2714037382795b140725bbc14037202d5b140372cb02d140372cb5b140373827edd140776e27140676e2714e807202d14e803725b14e8037e1d271403c7e1d38271407e1db5d27403727ac4085d3727123de8037719b4e8037952f4dd214037392f271403725de14013e37271ee2fe8037717d2f4e803727e21403627e2140aa37278e140aa373827140aa727e214e8037278e14e8037c827bc4037c8202d14037e1dc827403738272c1437272c14e837271bd2f40372714e8fb378dd27140377c38202d14077c25b14067c3825b14073866e27140738271431d07f93f2143ad0373827bc194073827199c40738202d19140725b1914063825b19140725b19140372fd21914063811d271407cbe27103631e71403638271cc40768202d14037e1d682740373868271940727ac1f840738271f8407271f84e8074968274e83768274050d37271408ae37b52f271403771d271e8037da714e803701dda7103625b181403746d27181037e2d27140372fd2181403754d7181403727184026d37,0x26fd1845037229d8814037229d1095037c821822d503721822d508]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_25 : LevelN true t_T 6 t_d_6_25 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2457 248 [0x42838fd09003c2f5e08ababa9a7f00d07b7071e07701a3e06b8b1ad0709a5f4d683df089a4f7a042ad683cf40e0490ff48e03baf07b1a1e01ebc002e1a98ef1a1a3e09a3f9a2f99bf4409a2f836f8a92cf835f2a3b99ffbabad003b3bbabad4834f8a92bf833f6a6a44eaea99af9a1fd994f3b9a0f832fd3b8a8a7a2a00831f02a830f3b82ff3b82ef6b0e2a081ef2e8a2a8a2a0e8a945f7a7a099ff99bf2a8a8a0eba81df3fdf99efd2a8a1997f3e10e81942f995f6a6a44116a6a4411881cfd499bf7a499af941f998f6d99af1dd2a8d8081bf955f93ef440e1450f0e17a0fd10eba992f1e0983f46a92c998f19610ba997fba991f0e02c990f982f0ebb986f]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_26 := dS 779 [0x3721825e095037cbd21815037e4d218095037e2d2109503754d181095037218095085d372181090f2f50721810950a13f7553f218109037c82180908037c821875d09037c824b1809037218095026d37c82095026d3721095026d3717e210950373821819095072181909503c72180950a4d3721875d0908937c92095036c9218095037c92109536a3d21815037c921095037da18109503740d1a21095071a21095e8071a2109080371a2175d0903722c1095037239d1090361a239d1090378ed3821095072109531d037210953ad03721095e80b4d72109103f03621090803b4d72175d0903b4d7263d095036382ac1095072ac109503c711d2109503719b095036682109083668210908037682175d090376821909503721f80950621f8095037210950fa62a91090362181f80950721810950fa73828810903740d288109037288109033c7288109e8037c62f28810903728810903e13f7b62f288109037c82881090372881090334d7288109893628810908937d9d2881090372881090300e7482881093648288109037d82109036d828809036c828818090372881809089371a28810903728810903b4d7682881093668288109037d821809036c8d5d2185037d5d2185089371ad5d21503768d5d215037d5d288103628810930d037288184050d37218095050d37682184550d3721095050d3721098b036c97a245037,0x21090889362175d0908937da109503638d5d215037d5d215e8037d5d2108036c8d5d215037d5d21508937215bd095]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_26 : LevelN true t_T 6 t_d_6_26 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2473 366 [0xb00b1a1a3e0b0e091a9008b06c6c8b8b66770993e01a099007caca1a6909d8f9b9b9c6f9b9b9c5f69d7f602e9b9c3f715ef99c1f699c0fbaba0e00bddd90d09dd9d5f6c6cdd9abf83dfdd6c6d9b1f61a3e01c6699bcf61c0d98ff096615df9baf69cef009b0991ad1a1a2e0915cf9cff6090d9b1a1a2e015bf009adf9006c1a1a2e0da9cdf6dda9ccf06dd1c1a1a2e00e1a0b0b4e00b0b09901e0b9acf9cbf9c9f0909caf9c8f090cb15afd15afd669aaf83cf9bd0e9bdcbcb66cbcb14bf1a1a2e015af9aff69b9aef9b9bd9bd1ad0d9bd00e9b159f0d9bbadd158f157f0bbaddba9b5f1e0bd0b1a1a0e00b0e0d1a0bdbad09b9b9b4f1a2e0dd0e014bfba9b3fdd1ad9acf1e1a2e0995e1add1a1a6e00b984f9bdd0bd956f156f9b9b0155f9b9adf0b1a1a2e01e0b900b0bba9acfdd91add1a1a6e0d090dcb090097bf5e01a154f0d153f1a097ff91a1a4e0839f69a8f]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_27 := dS 779 [0x372181483d03717e2881403747e218140373828818194072881819403c72881840a4d37c92884036c9288184037eb2184036eb288184037c92881436eb218143671d288181037c928814037eb21814037da88181403740d1a28814071a28814e8071a2881489372e6d88140378ed38288140728810e2f03628814e80b4d738288ac1407288ac1403c7288123d0368819b4036681a2881437288181f840728818140fa7c848288184371a48288143748d9d21814374821814300e74828879181474828818143b748288184893728879181407288181403b7c828818dc03728818dc089371a2881dc037482181dc36482181dc03740dd82184037d82184e8037d81a2184037d8218403b4d7d8218494d037d8218403cae7d8c82184037d821840334d7d868218436d8682184037d821848936d81a214037d81a2884037d8d9d2184037d821840300e7d848218436d8482184037d8218dc03628818494d03721090b0362109c5e036e4d209503654d109503640d210908037210908e803743d21090803721090803e8d7dfe38210950721095ae4f0373821b9e0950721b9e09503c7353f21095037109e9e5036382175d0903740d2175d090372175d09033c72175d09e8037c8210908037c82175d0903724b1090367c38210950721090ae0362109080334d72175d090334d738219109507219109503c7210950a4d3721097b036,0x54d881814037288184085d37288184026d37c82884026d37218483d03628818483d037c8218483d03728814026d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_27 : LevelN true t_T 6 t_d_6_27 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2525 380 [0x2c9c3f982f44d2abb986f2aaaaad9b2f92df915fd85df9f1fd9eff02a2a0aa000b0b9bff2a80b9bef0e0941f981fdddd980f958f6a9f0fd9eefd85bfdd44d9b1f957f44aaaad9b0fd85af6a97efdd6a497efd9edf46a3e0d1a2a2a9f8f0e1a9bdf1a4e0d1aaa0aa2a2a449bcf0b2a49bcf1a4aa00b9bbf1e00b9baf2a4489f5f08d859f8a945f9f7f8a4e0d161f942f9f3faaddd9f2f0097df4e0dd3e097cf5e0bb0b9aff2a9e8f2a0b9aefba9e7fbaba9ecfd02a02a2a00baba9b9fba9ebf9e6f2a3bba9b8fba9eaf9e5f7ad97efba9e9f2a04ef9b7f2a9e4f2a2c9b6f2a9e3f9b9ecfddd9e9f9bd1a1a4e0dd09e9f550d14bf14bf0e015ff9adf14af0160f0b14af9b5f14af1e0aaaa0aaaa00b9acfdd6a0e40e04e400bb07a15ff2b009b4f14af7a7a3e0dd0e059e2f4e097ef02b9b3fdd441e6a7a7a936f1a1a8e07ad14af91a1a2e091a1a2e06c6c9b9dff1ecb1e66c6c8b8b9b990f7799e1f999e0f1a0bafdd0baf1a8b1a1acaca0e1a771e1a0991a90d08b00b0d099d0f1a1a2e015cf9b1a1a2e0d09b5f906691a1a2e0]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_28 := dS 768 [0x6d8da14036da881408037da173d5036da1694f5036da14003f036863fda1503601dda108036cfe01d1503601d1503c13f601dda1594f503701dda1a8503701dda981503701dda17b03601dda14c5037e2d2c4e14037cbde2d215037d72f218408037b93f21408037218403d036c82184bb4f03724b184026d372181403d03763e218140372195bd4506218195bd4507e2d2194506e2d218194507e2d21914507c92b7d4036a3dc925036372fc9245037c92a4e45037c92b7d184037a3dc92185037c92944f14537793fc9214537c92b7d1436a3dc921536372fc9214537c92a4e14537a3dc92181537c92145e837c92140836c92b7d14037a3dc921503701dda18150371a21450aa71ac93f21450762d1a2140371a2161d50372e6d14080372e6d39d14037c91a21453751d2181403762d218403662d1a21840371a182f2145073821814531d71a214531d07fae21814507d3e2145062123d080363819b450619b4503c619b4080361e7d9b403619b18d503619b23d503638219b45072ac15bd4507e2d2ac14507d3e21814507182f2145063811d2181457381819b45071819b4503c71a19b450619b450b4d6386821819457681a214083768239d14037682123d50376819b450372181f84080721814080fa71a2a91403728815bd4037298d18140372881825e403746d288181037e4d288184037e2d288140370cd21814037,0xd8214e88937eb2140803721dc0808937d871d2103671d28810803727a2f1080362173d7b03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_28 : LevelN true t_T 6 t_d_6_28 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2573 475 [0x82a400291a1c91aa2af05e46a442a90b440b0b9222e05e46a442a0bd22111e2117e211a29f72e2112e493ef22e423d1f0b0b1e21e171e20e16bfd16bf2e166111e4224e116af761169f717999f766220e12e44e6a27f47aa28f1a6a4a26fcbd9cb63003aaaa168f9dcf1e414afbb0aa000b0b9def0b9ddf0e0333e17ca08f11ef9d8f33119a9ad9bd1e9ba06f9b9d7fbb998f116a6a167fd167f868fa24f167f446c6cd166fd166f867fd66d4867f167fd167f865f167f9d4f957f46a166fa02f66d0d02a3e0a1df1a2a2a66d166fd166f864fd6602a864f6d6862f166f9faf65e02a2aa19f1a2a046aa18f1a166f166fd166f996fd96493ef177d0861f0bb07a09860f85ff0baba9d0f00448e0d0bb945f0889f7fda9cff33bb995f9a9a4e34e033164fa15f163fa12f164f994f7e32e142fa14f162fa11f0e142f993f330032e01e1add1a1aa10f1a0d4e0dd165f0700770e0d001a0e070e00e34e03b163f85ef22a0ff2a0ef9b9b9f5f9b9cefbb2e0942f164f9f3f163f9cdfdd142f9f2f162f9ccf34e02e39a9a01c2e030e0941f20bb437a0403cb09039a01c9e8f2a0b0b9cbf9e7f80b0b9c9f08aaa08f044a07f100f9f6f100f9c7f1e02ad983f449c6f2c0b9c5f2a44a06f47a9c6f1a6a4a05f2c9f4f2c9c4f1e0]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_29 := dS 771 [0x1f8450aa79ed21f84080721f84080e8d7d821f840377c21f84080721f873d506382159d45072159d408037d8682f8406d8682f8408072881f840807682ac1f840876821f823d507681f89b45076821f840b07e2d21f84507e1d682f84507386821f840876821f8408e87d8682f840372f84509ae6d82140fa6d8214080fa7682140831dfa7d868240fa6d86824080fa76ad6821080fa7682140b0fa7682140831d37386821408fa76821408e8fa7d8682403fa76ad682108037682194080fa721f84531d0721f84080fa76ad21f8506281e14080372cba91403746d2a910362a963d403654da9140362a9140aa377c382a914072a9173d036382a91914072a914e2e037682c4e14037e2d2a914037e1d682a9403738682a919407682a91dc0372a9ac1f8407288a91f840767e2a91f8407382a91f84072a91f84e8072a91431d0fa76ad2a910fa62a91431d037382a9140fa72a914e80fa76ad2a910362a91940fa622b140b037d822b4036d822b14037d86822b403722b1f84080722b14080fa768c92b7d4037a3d68c925037c92f84506c92450fa6c92a94036c922b4503749a3dc9215372173d5050d6682a94050d37682140850d372a914050d37c9214550d3721c148b0372148b31d362173d8b036682148be83721f848b062148b0fa622b148b037c92148b36682148b50d372b1d1f8450748e1794f5036d82140a4d37,0x21f84c5e0646d21f8506263df8450654d1f84506e1d2f84506e1d21f845072]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_29 : LevelN true t_T 6 t_d_6_29 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2603 350 [0x331e1331e1331e1331e11e2170f99af16efd883f16efa4df4da3ef30ba4cf7cd1e13b881f340880f0b87ff9e8f0b0baaa3dfaaaaa34faad937f937f2a0bda49fa47f171fa3efda39fdcbda38fd9ada36f16ff2a43f3a36f2ad611a35f170f316ff2da3ef16efa3df221e10e6b0e0b6b6b0b9e7f0baa2e6baa880e7aa3ef7a8a41f0b0b87efa3df0b9e7f0e0baaa33faad7ada3cf7a8d37a8a3ef20837a0e8a3ff0ba3dfda3cf7a7a837a8a3ef22da3cf0b23d7c7cd0e60e187df87cf6a6a1e16a2e06a6a1e12a087bf8a2e02a2a04a36f7a4a3af6d6104a35f941fda37f7a96da35f1d2a6d149f87afd2a7ad7a118a7a1e6111e7a8a8a7a0e64e18a7a114879f1e416df16df878f16df4aa2e40aa877faa875fa34fa33faad874fd28fef873fa32fa2ff4a30fa2dfa2cf166f336871fddd65e2ddd66a6a6870fd66a166f86ffa2bf166f23e016cf86df22000e23e031e0b86cf2e20b0b0e2aa7a1e2486bf2e02ad1a86af221e10e4160e1]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_30 := dS 776 [0x1483d0372140883d0373862d219140738202dbc19407382bc1961d50738219161d507382c7d199c407382c7d19140721919c40b072bc199c4507e4d2194080638d82191407d82191403c763e2191406c3e2140806c3e2644f14507c3e214500f4f72191403d063811d21408611d214080e8d7d811d214037853f31e15036893f2145363821cc40b0738219d2f45073821cc40807243f21403638219fd4507382113d406d4d214036382113dcc407d4d21cc403738219113d407d4d2191403721cc450fb762d682403662d68214037682161d5037cbd6821503768214e3d037682cb14083768e2d21408376821408aa3743d6821408e879ed3868214087682c8e4080376821408e8e8d76821ee40803721f44f40803738682142ed087bed68240803740dd86824037d86824e8037d8682494d037d8682403cae768eb24036d8eb24036d868eb24037d8682408e8379edd86824037d868242ed03768eb240803738d86821437d868214e837d8eb214037682408c2de8376821dc08037682403d0367c38682140877cd86824037682173d0803768e2d219450738682194086682194080e8d7386821914087d8682194037b83f21f84080721f84085e4f07d821f8406d821f840807f3d21f84080721f84083ed0721f823d5061f89b450621f89b450721f859d4080721f89fd450721f87ee40621f840b062bc1f845072cb1f84507,0xd821431d36382140831d643d2140831d07d821431d0372123d531d03719b4531d037d8214f2e36d82173d036d82143ad037d82]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_30 : LevelN true t_T 6 t_d_6_30 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2639 374 [0xa6df6b1e0a6df945f220e822aadaa048cb039a06e40e0a5ff4e080e0aa08800388a50f899ffa4ff2a2a82880b33e5baaaa88a6cf82eaa3e082e08034e0a6cf942f176f8a8f7c2e3d0aa4220e12e410e71e00e303b8a7f3b8a6f33b8a5f049f0e40e03b8a1f31a6af3b80e04ef8a0f04efea113bdd8a2b2b89df2b8ad8a1e089cf0089bf088189af1899f013898f44a45fa40f00446a40a50f6b6a0a4ffcb09a68fa44fcba3bf9897fa4ef20045f896f24a5efda43fbb895f048f044a67f175fa66fd420d0424304a65f882ad30174f174f0b0b894fd0baaaa6aaa3e4dd1e40b0bd0ba4bfa42f0174f174f446b6a0e1a940f1a1ad1a4400936fa4af7a093340b0b4e4aaaa3aa6a4833a4df40ba5ffda4cf0ebba5efa3afbb2173f893f941f14ef227c3d33941f826b171f0b9e8f0b0ba4df0b0b892f453faaaa2aaa937f937f891ffa33d99dfd88bf33dddd33d99cf2ad688bfd88afda51f889f2aa51f6d1888f3dd3b2e023f887f023f133d99bf172f885f2a99bf6d884f]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_31 := dS 769 [0x61d50372cbc7d14037482e4e63d403762d214e80372161d5e80372c7d14e803707e24503607e21450372123d5085d37f82f215e80371e7d9b4e803719b18d5e803719b45085d3721e7d4e8037bbd214036bbd2140aa37f0e214e3d0372ade140aa370fd21450aa738214e3d06bbd214e80372ade14e80373823bd1450721aa4f5e8037b5d214e3d037205e140aa372161d080367dd21408037e4d24fc4f036b33f263d4036214a4f08036382c8e140807f52f2140806153f214080638bed2140807bed2140803c7093f21408037d82bc4036d829c4036d8e33f214037d846d21036d8e4d24036d8263d4036d854d14036d82140aa37d821409f4f37d8214f5e037d821584f036d8a04f14036d8214ad4f037d829b2f4036d821ee4036d82129e406d82129e4037d82140b13f621408f5e037298d140803743d28814e80728814e80e8d7d93f2140363821dc0803721dc08e803762dc8214037c8202dbc4037c82bc61d5037c82161d5037d847e214037c821dc080372881403d03751d2f5d2c1437d822c1403777d2f5d1403751d279140651d21b2f1403724b7914062f5d1403d03751d22c143651d214fb368dd24b14037d821c14037294e140803721c1403d03721c14dfd03751d21c1403721cf5d140377c3862d214077c382161d5077c382c7d14077c219c40b0766e2bc145077c38d8214077c21403d0643d2140831d6,0x62d2bc40362161d0b036382c7d1f840721f89c40b0762d29c403662d219c40377dd2140b037219c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_31 : LevelN true t_T 6 t_d_6_31 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2670 331 [0x4ae091a1a2e099bf2a16ff99bfa79fa6ffd3e46a4a50fa6ff6a48ebfa4ff908e9f0d881e2d9a1f90da15fa75fa12f07d1c0d3b8e8fa72f6b6b0e1a8e7f1a080e0a73f08e6f0e045fd8e5f0048f2a08e4f08e3f23ba72f3b1b1b8e2f1b0e288d8e1f83b8dff318defa4ef0048f2a08ddf91a1a4e048dbf6b6b40b0b4e4aaaa0e46a8e40e091a1a2e0a67f3b175f844a66f443b3e232c2c447a3e40e32a65f3b8178f177f7a0e044be00eaa5e46a8e46a2e4aaaa3e46a7e400ae46a48d9f3bdf04af0048f8d8f3bcf6b6e4007e400442e000ee400aaaa1e0aaaa0e0aa2e0800e3b8d6f3b3b43020e3baa0e0aa0e09b7ad0900a70f02a0bdaaaa0aa7aba8bafba8b5f30e2a0e8a2a8b4f332a2a333b3b8a8ababa8b3f2a2a01e391ffba8b2f2a2a32a8b1f08b0faa308aef0438adf8acf8abf8aaf8a6ff815cfa6ef2a8d3d8aa8a6df7e0223e020e6b]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6_32 := dS 103 [0x62d21494d03738bed2140b073821a9e0b037202d161d03638bc19b450738202dac1407123f382161d5073821b9e61d5073821f94f61d037389c3f215037382ac161d50738202d161d0373821174f4037]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_6_32 : LevelN true t_T 6 t_d_6_32 := levelStep_fast (nl := 1732) (nx := t_x_5) (dH t_P 2682 27 [0x3b998ef09b1a2e0164fa7cf163fa7afd99bfd909099bda4ff9b9a3f02a]) t_cfg t_l_5 t_n_5 rfl (by decide +kernel)
def t_d_6 := (t_d_6_0 ++ (t_d_6_1 ++ (t_d_6_2 ++ (t_d_6_3 ++ (t_d_6_4 ++ (t_d_6_5 ++ (t_d_6_6 ++ (t_d_6_7 ++ (t_d_6_8 ++ (t_d_6_9 ++ (t_d_6_10 ++ (t_d_6_11 ++ (t_d_6_12 ++ (t_d_6_13 ++ (t_d_6_14 ++ (t_d_6_15 ++ (t_d_6_16 ++ (t_d_6_17 ++ (t_d_6_18 ++ (t_d_6_19 ++ (t_d_6_20 ++ (t_d_6_21 ++ (t_d_6_22 ++ (t_d_6_23 ++ (t_d_6_24 ++ (t_d_6_25 ++ (t_d_6_26 ++ (t_d_6_27 ++ (t_d_6_28 ++ (t_d_6_29 ++ (t_d_6_30 ++ (t_d_6_31 ++ t_d_6_32))))))))))))))))))))))))))))))))
theorem t_l_6 : LevelN true t_T 6 t_d_6 := (LevelN_append t_l_6_0 (LevelN_append t_l_6_1 (LevelN_append t_l_6_2 (LevelN_append t_l_6_3 (LevelN_append t_l_6_4 (LevelN_append t_l_6_5 (LevelN_append t_l_6_6 (LevelN_append t_l_6_7 (LevelN_append t_l_6_8 (LevelN_append t_l_6_9 (LevelN_append t_l_6_10 (LevelN_append t_l_6_11 (LevelN_append t_l_6_12 (LevelN_append t_l_6_13 (LevelN_append t_l_6_14 (LevelN_append t_l_6_15 (LevelN_append t_l_6_16 (LevelN_append t_l_6_17 (LevelN_append t_l_6_18 (LevelN_append t_l_6_19 (LevelN_append t_l_6_20 (LevelN_append t_l_6_21 (LevelN_append t_l_6_22 (LevelN_append t_l_6_23 (LevelN_append t_l_6_24 (LevelN_append t_l_6_25 (LevelN_append t_l_6_26 (LevelN_append t_l_6_27 (LevelN_append t_l_6_28 (LevelN_append t_l_6_29 (LevelN_append t_l_6_30 (LevelN_append t_l_6_31 t_l_6_32))))))))))))))))))))))))))))))))
def t_x_6 := toC16 t_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_n_6 : 3213 = t_d_6.length := by decide +kernel
def t_d_7_0 := dS 818 [0x3087a214535d377a2145035d30878229d1450308782122d503778110d45037216c40b03738216c40b030821ad2f450373821ad2f4503083821cd2f45030838216c45e8008823f214503716c450aa3716c45e80aa30838216c4080308216c408e8030843d216c408030853e21403653e2140803753e216c4037214087e4f037d826c4036d826c408037d8216c403726c408c2d037272f2140803721774f4503721374f403638210ad4507210ad408037c63f214503738210ad6c450083895d2145030895d2145e8030895d2140803721b8d450621b8d450372102e4036214504ae372149f2f036216c4504ae308216c49f2f03721450ef4f372140c4f036763f215036382106d4503082106d45e803082106d408037eed2145037eed2106d45030821674f45037218fd06d403721c8d50362106dc8d5037eed216c450308216cc8d50373821a2d403721a2d4e8037173f21a2d403744d21403644d21a2d403721a2d40bf4f37218fd40363821a2d6c4030821a2d6c4e8030821a2d0ad4037aed21a2d403721a2d06d403744d216c4037218fd6c40373821916c450082191a2d40374921a2d4037216c45050d308216c48b0372181a2d40371a216c450308216c095037382716c403082716c4e803082710ad4037aed271403727106d403748216c403728816c4037387816c4503087816c45e803087816c40803778106d45037,0x229d1450377a229d1450308db3f21450372122d50367a2122d50377a5a2450377a110d450377a781650377a253d14503087a2d9145377a2d9145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_0 : LevelN true t_T 7 t_d_7_0 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 953 1865 [0xa0110bc0ca060606060090e03d0f066064e03b9f3e0eaea13def3b3b3ddf3d5fea3caf43eea3def1168b8b650d2ad2ad001101eea3def1eead118b68b63dcf3d4f2a02a0101084eea11e2a52a0e511e7a2a7a2a62a7a61101100e58ad8a8ad4e17dfba2a8aba3c9fba3c8fba3c6f1ebace5a2a2a8add8ad8a2a0e50eba2a80e2a2e5a2a2a52a552a2a552a2a52a50e2a4e5dd2aeaea12a2a01eba0e2a01100e52a2a11d00ba2a2a65a0e2a550101044e5d7a7ad4e2b1a0e505a4e50aa7a7a0aa0aa1e1a0554c01ee56e0ea3d3f4011002a1010807d1e10101010e03cff04ee03cef3cdf8e0d1102e605005a5a7e01d1103e6d6003ccf3cbf0e081e0503ee02a8abadbaddbabadd2eba1e5a2a5a0e2a52a2a005a1e2a83e2aaa7a7a0aa0aa01a0aa02a0e04c1e04c9e017cf3caf17cf21d1d02e1003e1010101ae0d04a6e03c7f1102e605005a5a8e0101017bfd17bf072a03220aa22004c0055001a0aa04cbe0d04a0e04a0e03c5f1103e63c4f60e080e059e0bbd02a0110bc0ca060606060090e0d06606ae083c2f4011002a101004af1dd1e10101016e03befde06a3bdf6a6e0d1102e62e05005a5a3e01d1103e6d65e03bcf3bbf0e05a1e05be02a8a2ad2ad6ababadd2eba001e5a2a5a0e2a52a2a005a1e2a5a3e2aaa7a7a0aa6a6a01a0aa0e02a0e04c004c7e0202a010122a0aa000e1ad1e00e51e0179f010e066d6ae0,0x2e185f440baa0aa03edfaa443e7f0aa0aa0be4c3baf4c0d6b6b1e400e185f05502e404040044042e05de0aa0aa0aa4401a0aa0aa0aa0aa440aa0aa4e03baf2e0aa051e0404c0e400e5be02a2aaaaa5b5b3e35034d431a1a9930e5b2e363311011084335031e61e4a103e9a73301e35e61e5d5e50be4a00ee56e03e30e184f3c2f3e0a2e34a4a33110a0a3300300e3221e01a1a99de04e33e14a3e10e01303135e10184f3d3f20e1323ebf4d2a9a173202213eaf82a2ad40eaa5a5aaaaa3ecf3aa882aa30050aa884aa1a1a991a225aaa1efadfa5e61e313131313be4a1e19efa66e12e3111e31130e12100310131303ee1d11d5e651105a5e50be4a00ee56e06e3221e32231010183f3c1f3e22e322081e5032231e3a0e5032203a22004c0e51e1a000ee54e01010183f3d2f072a03220aa22004c0055001a0aa04cbe06e3111e3113de12e311081e5031131e3a0e507e4a0e50101000ee52e02e31132e3a4be4a0e15e42e101ee90e622343d5fda3e6f07b132122083d4fda3e5f7bd7b03220aa0080e05002b1a093e4f91e03e7f01ee03300e30017ef3c0f1e9a0e321150388430699301100770e017ef3e8f181f3e3f07b12e3012e06600e9ae0180f0e0d7a7a0aa01e17ff3e2f17ff003ccf3cbf0e085e0dbe0dcbcbd5e9dbe906060606099003bff0606001eebc3b9f3ebc0bc0dcbcb060090e0d006604ee017ef3d1f02,0x3300e30018dfd0e32110440699301101e9a3070d00105af40bf10e32e03012e0660991a1e0180f00dcbcbd5e9d5e91e1a0dcbcb0d0d09900d000eeca0e971e01c1c2e1a409f1a0dcbcb03fff2e061a2e020e1ad1a222e00a0e1c000e1ad1a0e09a9a3fcf2e00a1e018cf0e070408f9a9a0407f405f00403f1e01e70e0401f11012e018bf0e73fdf70018af1e0d059f400f21e11a1ad1a112e00a1001c1c0d9ad057f3fff23fcf9e1d14e07b01c08b770dd1b3fefd000e1011c1c0e0701a1a3fdf1a1e0cbdcbcb1ad1ad5e1a1e01c1c01000e1ad1a4e09a9ad2e00a3e02a032203eef2200d0055000e189f0dae022343e1f42a023f7f0188f031101220080e05006600e901ee02343e1fdad0188f1234dd2a02343def3f6f00e20e04e2012e06995e00a3f6f0a77187f3f5f0e30180f0e73e9f4e70187f3c3f22d00e32343d5f4049f0aaaa332203f4f3d4f3f2f0d00454037a446b4d2e186f440baa0aa0aa440aa0aa0ae4c1e06bd6b6b080e4800e186f0500e4c3e4040400448e032244220e01a996e0aa0aa0aa440aa0aa8e0aa050e04c4c0032202e404c0e0442e02e46b4d]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_1 := dS 814 [0x8da145037387816503778165e8037781608036ec7816503778199650379a781650373978165037781650ab37781a865037c8781650377819165037687816503749781650377816508937781816503778716036b87865036b878165037789865036789816503778165c5037253d1408037253d1914507253d181450308253d714037a7e21450372853d14503778253d14080308a7e78214503087821450213f308782853d14503087853d16503738c5d214507c5d21408037c8c5d214507c5d2714037c5d281450372e14f145037c5d1cc4503738c5d782145008c5d78165037c5d253d14507781cc45037382d914537382d914503082d9145e8372d9145e803082d91408037492d914537492d914503082d918145372d91814503082d971403782d21450682d214503782d2d9145072d914507ed72d14f145037d9165036782d9140803087882d2145077828d9145377828d9145030878d91650371dd2714037214507ae37214b5e0361dd781650371dd2d9145371dd2d9145030878214507ae30878214b5e03778b1d145037214503f4f372145e835d37214f9e036b6e21503621814535d372714035d3778214f9e0377821408035d308b6e7821503778da145037782814535d377828145035d30878165035d37387a214503087a2145e803087a21408037c87a21450308687a214503087a21450893087a27140377a165036,0x782821d145030878285a4503778285a1450308782865d450377828165d4503082]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_1 : LevelN true t_T 7 t_d_7_1 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 1045 2523 [0x5add0a077120e15ad2e1dd110a0a0e1000e5a0193f776e1432f11407f405f01e5a057f057f1057f1e16a0e06a0e0433f11011e1a0e0500882e06e3221e323223001010192fd7e22e322081e5032231e3a0e5032203a22004c0e51e1a000ee52e0067f0e07022432f1e0770e0431f11010430f005a5a02e700c000c004e12e0404f1001c1c0327d042ff5a402fd001010115a0e0701a1ad1a2e03220d225e1a1e01c1c0e00a01a1a1e0300220e1a000a0e07e3111e31135e1be2be12e311081e5031131e3a0e502e101005a0e50101000ee52e02e31132e3a41e11e3a1e942ef91e12e3a1e42e102ee9699e14e09e100d19116160e10e05a12a115106a6a444a2e106a2e10e5a1e042bf01a1a429f1a7e1012e01012e01c42df1a442cf5a42af428f5a00065fd118b7e1218b1418b1e1427f2eca1190f7fd110a0a427f69e121714171e67e10020e10e20f7f0f7fd0f7fd8b70124e1005a15a11d1190f190fdd1711089f1089f6e1d115a0e10403f0190f190f11b22421f231da412f07b1420f3211220da411f7b0e1ad3e1a41ff1a032205a1e02b2b0e1a410f1a3e018ff41bf640ff07b2041af640ef2d9a00e7b008b1a470419fd640dfd2e1a418f1a0414f1101060e1a40cf1a7e0d9a9ad2e18cf7b07bd079a7d7d7d07b70d9a9a0d0d018cf18cf00d0dd77d0413f1e9a05a407f405f50e0500e18ef77409f76018af40af0,0xe0a1e33b30e0a2e3110e31fa1e30032e030e00e3225e1a1e033010e033e00e3110e0a11d11e0d0e0463f3e10101016e02e30a19ffd30a00331220e72213a3a24e31e1fa3e10e01303139e100e30104e1001010a1e1462f112461f20e1d119ef02e102e10e0102e1012e010101e0a0030e0330033e0a1e1d11c011e07e11e01010a3e019cf19cf2e10a0a1e119df19df451f19df1145efd19cf0e19a1145ef19cf45df32450fd5a9a145ef5e100a0a20e119bf19bf44ff19bf1d19af45cf32022144efdd5a5a199f199f00d4d4457f456f3453f882452f30e0441a1a991a03a20e5a199f199f44df199f1e5a0198f02e11e1a446f1a112e010e01c004322445fd5a423f2e14e03e1000a011a1a444f1a2e01c0015a457f057fd455f9a02011443f13fcf11005ad5a5a454f11880e1006991e1002a2a0e1197f197f442f197f1e12efadfa1e00ff1efa131d1efadfa1e00ffaefa2e11e3131313134e13e3111e3113ce1210031013130e102efad1e1406f10efa10e00ff4e100ff00ff43ef00ff4e10a3e1196fd5e1fa119a17a8810e195f6e1195f195f43df195f2e13311fa0e3104406998e1dd11dd5e5ad5ad11ddddd1e5a2e1dd1dd1e5ad5ad1057f1ddd10a10a0ad110c407f405f1e5a51194fd1d05ff10a0e10a1d439f5b438f436faa0e02fad11437f100ff00ff434f00ff5e131406f1efa1e00ff9e1710a0a1771e1771,0xd0e0085f1e0492f022446f445f2e01abf0e0d11010d005a5a0e0d770e00c000a0a0e01e1005a15a11d11aaf1aafd427f1711d1d0e104b1f01aaf41e147df115a0e1419f1aaf1aaf66111a9f0d0e0d0e0491f0d1101005a0e04a1f00dd073fdf71e09a9a444f443f2e01a8f0e00a0e00c0c00d11dd11ddddd2e1010490f10147cf0d110dd0dd0d0d05a5a010eea11442f101418f0080f106601e50e050d11d5e079fd079f717d7d7d1e079f1e1441f171417f72e079f0e7661e1d1d1d1e079f1064f47bf47afcaca1079fd11dd2e1d1d2e079fd079f171147bf47af1e1416f079f079f0e64e1d1d1d010e5a10e00eca11dfbfbd5e064fd07fb7dd7d7dd064f064f70dfbfb0d0d2e0079f47bf47af468ffbfb0440f435f0426f415f02e064f01a7f77471f700a000a00064f0dddfbfb0d0d0064f064f0e0d00dd07471f71d110d0d2e010e0fbfb43ff0e01a6f1a6f2e00a0e0600077fd2e1d1d05a5a11d00e1d70011079f1177d71e1717da110e60e11a5f1a5f03d46df3e30441a1a9933e5b33e5b33011e00e34e0a0e35e01a5f46df059fd30120e0dd1a5f1a5f0046cf6a6a16991e100880e146bf3e101e31a4fd9a9a3110110430393601100730330a31a3fd3322caca0a21122d469f002467f1101105a01070466f231010133111a1fd2e1d11d1d105a5a01a2f7712e0a2e1408f1a1f1a1f059f059f0e0a11331a0f465f30,0x8f4f3f5a05a04dbf4ccf7d74c6f10101b8f4acf49df48bf2244ff44ef11420f1d20d2101b8f1b8fdada5b5bd5b5bdd5b5b00e5a4ebf5b5b4e6f4e1f4daf4d0f4cbf0dd04c4f5b5b04bef04b5f00ddd0d04a1f049cf495f0476f48af0469f1e5b044df436f0428f41ff050e0501b7f1b7f0476f2b0550077fd11e077f4caf077f4abf71770a0a44cf7077f7da1e70e0a7d7d705a5a011d071d170da771da7701b6fd71174e0f4c9f77d4d7fd4c6f05a5a0111b6f4aaf49bf11489f10100a0a44bf41ef1b6f1b6fdada111e1b5f0dd100a0a077fd077fd4d9f1e077f4a9f77488f7481fdcdc44af7077f2e7ca7d1171b2f705a5a0e7d071d1701b4f7711b3f770dd08cfdd774c5f08cf4a8f49af494f472f487f22449f41df08cf08cf0e193f472f1b22d11d77d08cfd1e08cf01b2f4c5f01100e193f1d1d7717d71b0f5a1e077fd0e077fd1e74c8f7d7177d70077f4a7f7493f77221b1f710118ef77448f7077f708af1e722dd1affddd74c5fd7d11d7705a5a01b0fd1aff4a6f499f089f486f485f480f1010abab447f41cf1aff1aff1e089f05ff05ff10105ff05ff0caca1aefd2e14b2f1aef081f1e147ff0a2e141bf1aef1aef661e1d1d1d010e5a10d7710e0a11d11adf02e101adf01e100e1012e01011e00a0a0e10e0104e0a0e05ad114baf3e147ef115a41af5a5a6611d110a0a0e100d010e5a10d770e11acf11085f0,0x32e2077223e744d721ae21227115ad8b74d215a1e4d2e27d70e20a0a1e21e420e7262117220a0a14f8f0e1b9f4f4f4dcf4cdf0a4bff1b9f4adf49ef48cf0e0a2462f451f450f11421f1b9f1b9fdada0e0a4f8f11d1b9fd1e1b9f0d774d7f0110d0d1d1d04f8f1e0ad111b]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_2 := dS 822 [0x50358749165035871650893587181650358771603586b81650358760d16503587165c5035879816503587382816503728165e8037281608036ec2816503728199650373928165363928165037281a86536281a865037c8281650372819165037682816503749281650372816508937281816503728716036b82816503760d2816503728165c503728981650372821d165037c3d28165037281650ab375a165036285a16503795d2816503728165d650377a28165037782140b03738782140b030878cb1450373878cb145030887e21450373887e214503081cd2145037381cd2145030838782145e8008ffe214503721450013f3738782140803087821408e8030843d78214080308d87824036d8782408037d878214037782408c2d037362f21408037214087d4f037c8782140803087822c14503087821450fb3087824b14037387821914500868782140803087821f84507782a9140374968782450308782145050d308782148b037782147b037782140808930871d78215037c87821845030878218450893081a78214503087821095037387827140308782714e80308f0d782714030848782140374878271403087827140a0d3087828814037787122e403738782814503087828145e8030878281408037c878281450308782819145030868782814503084978281450308782814508930878281814503087828714037,0x1996505869a1650358739165035871650ab35871a865035876b165036c816505866816]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_2 : LevelN true t_T 7 t_d_7_2 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 1285 3104 [0x10f01a1a4edf1a0e03baf006b470f6b6b045af441e1a2e05a5e04404c0e4000e1a4ecf1a444e040e042e032244223e1a2e032202e4041e0444e046e0d4c4f0e0d25a050ff4c3f0e10105a0147050ef4c2f23101011d2e050df0664c1f67e10101016e01bff4bff461f110a0a0e1d50cf4bef0051cf5b05aaa02fad1150bf1664bdf65e131424f1efa1e65e15a0e050af0664bcf64e02e10101017e04baf44151af1bef4b9f001010115a4c4c1e0509f01a1a4b8f1a2e03220459f225e1a2e05a2e0508f0664b6f67e1012e01012e01c51bf1a442cf5a507f4b5f5a00065fd118b7e1218b1418b1e1427f14e6081f4b2f011d404b1f114b0f001105a0111c1c1a1a0e08b01a1a3fdf1a1e0cb46ffcbcb0458f6c6c5e1a2e04adf8465f110d0d01104acf0e1010081f4a5f100110110e0506f5a0dff0dff4a4f0dff5a2a52a8a46ef8a8a464f5a6a6a422f0e0dffba552a2add1e02a5a5a2ad2a04a3f2a2a52a2a5d12a00115a5a4d14a2f1015a5a0e04c00505f01a1a4a1f1a4e046df7a7a0457f6a6a1e1a6e02a003e2a1e0557e032d5a12e25b5b5a5a50cf507fd4d4505f001bdf1bdf2aaaa233438f4442af441bdf1bdf22aa3a3a242cf1bcf31ddd5a21bbf1130a0a1d11d0ad5a114422d5a1225add8b7405a15a505f78b4a10a3a20a4add5a5a001baf1baf504f2a2a502f2a2a46bf463f16a6a11baf1baf5516a4a501f1,0x1a6f02726071e40e2d2d4d25e421c9f772d2d20a24e409af09af252df0a3e2771c8fd4e20e727220a0e2422e727270a3e21b0f225a4422d25227722d27d4d44d4d4dd722da2e21e72271e22e1c7f422d0d22d1c5f22d0440d220dd22d01c7f1c7f00d0d0d020a00a200a0e20a050e0506d0d1a6f00c40af00e4d0e4d0e25e421c6f77272e21e4201c5f1c5f21a536f2240af00e25ad775ad77110e5a0e7d0e7dd70a0a2770c0c7d575a5a43e7220c770e2d6e25a422d522500f7220a2f0a2f1e4d7712e46618af1e252cf21c4fd771c4fd77d9a9a70e07b7b1e71a40af077d2d2275a5a75445cc0e7d0e720e75a0d1e0512f01a1a4fff1a2e0322045ff225e1a2e044fef23460f25a0528f02526f01c3f525f1c3f518f0a07712120a0a1220e7224a2113322d1c3f0221c2e1a4fcf1a03110100a0a23e0660991a3e04fbf231dadad01c1c1f1c1f524f3e11c2f1c2f4faf1c2f2e1fa0e1210041019164e124f9f2311d1c1f04f8f45ef22300e20e0201a1a4f6f1a0e021100a200100500883e1a008e241102291166e101e1b4f5f1b0e144f4f2345df21c0f0d03d3523f4f3f45cf3322044f2f0054037a446b4d2e094f441a1e4c511f1e4c01e094f4eff094f4c4c6b46af6b6b045bf43af44425f1e1a04c3baf0d6b6b1e41e1a04c00d05504c4c04404040044041e00e1a4eef1a442e056e01e500520f6b6b051df441e1a05,0x71b2f1b2f7544f41cf1d0fddd0a0a25cdf5c4f5aef1d0f59bf586f561f1e11d0f1d0f66543f41bf0a5cdfddd2d2d5befd1d0fd1e1d0f5d7757ff22d7d2d2d7d0a1cffddd5cdf0e0a5c3f5adf1cff59af585f560f0add225aaf5445d77559f0a0a554f1e0a1e0da6002d17d1275a5add5adddd25b9f25a9f5a599f584f55ff111e5a66542f541f2241afddd0a0a2dd0c5a9fd5ad1e5a5d7757df220c741af1e5a721e4d4d0e4598f221e026003e2d525a5a422d7720c21acf5e25a1e4d1e4d44500f2722d2d2d25a0e45acf4597f1118af3e4662419f9a9a1cefddddd5a9f22d1cef596f583f55efd22d5ad1e1cef4591f5dddd752af7d557f229a9a1e01a8f6540f02200a0270c0c07deaeaddeaeadccdd549fdddeaeaddddd582f581f575f567f55df55cfdeaea5dd5dd5d5d50e5a553f1eea550f0e50ecc549fcccc53ff539f537f530f418f52ef55dd550a6fddddd548fddddd0a6f0a6fd0a6fd7574f7556f1e10a6f0a6f0e1c6f548f653ef7417f416f7d22dd22dd0a6fd1e0a6f51cdf556f770e1c6f2d2d70a7fd0a7f0a7fdd0a7f0a7fd7d770b7f0b7f0e02e700d227dd72d2775440e71cdf767621b3f20e0a7fd727d7d277dd755a0e0a7fd0e0a7fdd3e0a7fd71caf0e755bf1e10a7f71ccf0e7218ef7761e753df71cbfd0a2fdddddddd1cbf1cbfd1cbfd556f77dd22dd22d54451cafd77fbfb1e01e0a2f07415f07,0x17d0e75e10e710efbdd0efbdfb1d4f1d4fd1a6f1a6ffbdddfbfbdfb0dfbdfbfbdd1d4f1d4fd1d4fd1771fb0a1011a6ffb0dfbd2efbd22d55a5a5117722e40e25ecf25d1f45a3f0a24e4dada2421f1e2d525a5a422d772d2d20a9e2422525ebf7225e3f5bef225aaf1d3f5a2f28e0a0e21d3f1d3fdada2420f20e5b2242255a5a4609f22603f09cf5f9f225eaf5e9f54455e0f225d0f5c8f5c7f25b5f25b1f5d44591f558cf578f56ff566f20e5b221e5442550e09cf209cf09cf547f2538f241ff52ff0a7fd22e0a7f5f5f5e8f0a7f0a7f5a1f58bf71e0a0a7f2e7546f70a7dd72d2775440e7d7d7da772da0e71d2fd70e0a0abf5fdf5f4f5e7f5f3f77d225e3f5445221d2f5a0f58af569f57ffdd559f1e0a1d2f1d2f4e0abf7dd27545f41ef1e0a0f720a7fd1e0a7f5dff225cff1e0a0f59ff0a0f588f77565f1e24422e727271e2d0e0a0f421b2f5e6f5e5fd2d2caca2e20a0f1e4d442745e6f45e5f5c6f445b0f459ef589f568f22e4221b2241df3e2d525a5a4221b2f2d2d2ca221e09efd7ab7dd1e09efdababd1e09ef1b0f5e6f5e5f5defabab5cef1e09ef59df09ef587f577f77564f562fdddd555fabab70e09ef71d1f7754ef77caca71b2f1b2f753af7532f7dababd2e09efdd09efdd7d2d54ef27d22d775445225c5f5baf5b2f5aff09ef59cf576f563f57dfdd557fababcaca09ef09ef05ff05ff221b2fcaca2,0xf2d210baf0bafd0bafd0baf64ef63af71e036fd036fdd036fd1e036fd0e036fdab05ff05ffab05ff0eabd72271eab105ffab05ffdabd2eab7755a5a522036f691f68af036f036f64df62df61af1d160ffdae4bd2e4bdddd0e4b0689f2e0a1167af10165ff04b4b0064cf0639f101619f0689f3e0a11d10165cf00e4b00648f5d061011a6f000ee4bd2e4bdddd1e4b0a0a11d1679f1672f165ef65df1e4b64bf4b638f162cf1618f617f0ad1d66cf1dd1d1e4b1dd1d634f10a0a2e1d1dd0e1d15a5ad661d11d11d1e123e1616fd110a0a0e1d110a0a0e19a1d510e5a11d7717e2d20221abf1abf2d00d221221d8f64afd220a0a0e2d220a0a0e211d520e5a22d7729a20e10a0e1d11d110a0a2e2d3e211d10f7f5a15a11d1522661dd1711d1d3e10e20e10e9bdd0e9bd0e9bd1a8f1a8f9ad9a9ad9a0d9ad9a9a12219b649f637f615f2e9ad9a0d9ad2e9a111e9b5a643f5dddd7d7d60ff224eeadead3eea611080f2eeadeadddd1eeadead0eea0e1d1d636f162bf1614f613f2eeadea5ead0eea15dd5dd5d5d50e5a0e1dd0e1d11d7f1d7fd166160e1ddd11d11d2e1d1d7f1d7fd1d7f170e1d110a0a1e10a0e1d11d221d510e5a11fb0e10e0b7fdd0b7f77d70baf0bafd2e7d00d0b7f0bafd71771d6f772e0b7fd0b7f70a0a177d22755a5a511fb70e1dd0e1d10baf0bafd10a0e11d5f0e10a0e1d0e121d15a5a11d51166160e,0xbe4bd4b2e76abf769af1e4bcaca4bd6a9fdddd8e4b67bf673f668f660f1e4b651f4b63cf7761cf634fddddd0edcdddc77d70baf0bafd7cccc770edc720e7dc694f68dfdc0baf650f761bf1daf772edcddc70a0a177ab755a5a522d1171e2d22d221e038fd038f038f22194f194f2d2722038f693f68cf038f038f64ff63bf621fd220a0a1e20a0e2d1e2d520e5a22ab2d111e20a2211d9f0e20a0e2d7e2d20baf5a25a22d25223e70e272692f68b]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_3 := dS 818 [0x16037682716037492716037271608937271816037f0d27160374821603648271603727160a0d372881603681d2716037271669d037bb71603638b821650308b82165e80308b821608037ecb8215037b821995037b8219965030839b821503739b821650308b82150ab37b821a8650308b8c8265037b821965037b86826503749b821650308b821865037b82181650308b8276036b8271603721e1e650378ad216503721b0d65037b821b0d650308323f216503721650d8d37b821650d8d308c9d21650372112d6036b82112d60373860d2165030860d2165e8030860d2160803760d21a8503760dc82165030860d682165030860d216508930860d271603760db82150372167bd503721676d503721650efd37382165c503082165c5e803082165c08037216a2e503730e2165037216b2d50372161ed03621995c503739215c5037492165c50308218165c5030827165c037382981650308298165e8030829816080372981996503089a298150373929816503082981a850372981a8650308c829865037c829816503082981965037682986503768298165030829816508930829818650372987603629871603729815c503741d216503741d298165030824cd16503772d216503772d2981650308723f21650372165096d37298165096d3082cdd165037b829815037b82981650308165f9036381650586164a035160803586,0x271a86037c827160372719]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_3 : LevelN true t_T 7 t_d_7_3 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 1728 3467 [0xdd07afd11fbfb612ffb07af55af07af07affb0b6ffb479ffb00d226eaf0440fb0a1101100efb70e1e2f00d001611f484f0b6ffbfb0101e2f1e1f0ddd2e0fb0d222e010e0fbfb559f00e1a1e00a00da001dff1dff0dd0dddd001dffd1dff610f558f0e1dff1dcf1dcf478f1dcfd11d0e04401e0f72101100e1dff708af7d00d0d00483f1dcf1dcf910d0f0201def2e22e00e200e1a002d200a0a1e20500990e0086f0e00a00dada4e2009442252022d202722084f2084f0e2d21019200e204d6dbfd22cc1e20a2e421b2477f29009dd0d0f00d1dcf006dbf0a2f0482f1b21ddf0d0e0d1101dcf2e07b7b1e060ff557f00e1a0e061e00a001dbf00e10e0d01100d0011556f0e047bf2e00e1d2e10a0101a6f1a6f11d017647af610971a6f1a6f6d2f4e4b6d2f02ee4b6c8f3e4b6c6fd4b4b1e0a6b4f6aef226a0f69ffd194f2205ffd1e4b1e0a680f67ff266bf2664fdd2265cfd1e4b653f4b640f631f628f620f1e4bd3e4b6c9f1e4b0e46c7f41e0a6b3f6adf2269ef69df1e4b1e0a696f0a67ef22663f1e4b652f4b63ff630f627f61ff4bd1e4bd0e4b42dd2d6a9f2d66cf2dd2dae4b6c6f2e4b6b2f6acf6a5f69cf5e4b67df674f66af662f1e4b648f563ef62ff626f61ef4e5bd5bd7e5bd5b55bd0e5b250e5a5b5b22093f2e5b6bff5b6b1f2269bf5dd51e5b695f5b68ef2e5b67cf22661f5ddd643f563df62ef625f61df,0xd6fef0a110a0a061cf01a6f489fda0a9d73cf732f72df71bf99715f9708f6fdf6f6f220eca61bf0a2fca99488f481f770a2f0a2f0eca07ef9171caddcaca9714f6f0f20d7f565f487f1b20907ef0d011e0f001a6fdd1e9fd9973bf731f72cf71af1e9f1e9f713f1e9f707f1dd16fcf6f5f6e8f226e0f12084fd6e1f9907ef61af564f563f0e07ef1e9f07ef0b9f0e07ef486f480f07ef07ef0b9f0b9f0e07ef9712f990d6eff6e4f10084f0562f0b9f60485f05ffca1e8fddd116eef6def11fbfb618ffbfb561ffb1e8ffb0e6fb00d727fd1e8fd1e8f077d0b7ffb7d7d01e8f706f1617f47fffb61090b7ffbddfb1e7f0ddfb0d1e077001106edf01003efb560f00e1a0e0d1e00d0fddd6fbf6f4f221105bf616f55ff05bf0d0f0d0f1e1e6fddddd00d0d0fd0d0f07171dd05bf7d7d00d0f705f1147ef1e6f61dfb0911d0d9096e1f0d0f704fdd047df611e5f0ddd00d0f0e070df0e07706faf002201e4f0e090e0615f55ef00e1a0415f3e0d016f016fd9016f9dd9d9ddd016f016f0dd0dd0dd9d906f7f016f016f06e7f06dff01e3f6dcf6d9f9905a000e0a8f614f0a8f0a8f55df1e0a8f007cf0a8f0a8fd1e0a8f007cf0007cf07cf016fddd016f016f0d0d06dcf6d9f0990d2e06f9f1106ecf06e3f015e0613f55cf06047cf1e007cf1e061e0500901d0e102e1006e2fd10e01155bf00110471f5e0fbd0e07afdfbddd0,0x4f002e1d2e1018bf18bf0e100777f1e0701f199d00d2277bf4e9d1170a009d101091990b7f0b7f62af0b7fca573fca91eca01d6fd700e059fcadd1e9dd11d9e9009d10100eca629f572f571f0eca996d2eca00e057fca3e20e94422529944229270e2927221010e09dd9221b3f1e20a44570f2e420e1eff2276ff476df4766f761f627f1eefd9d112775cf17276cf121769f4b765f760fd7171edf0e92976ef92276bf0d4945099764f75ff9d0e9d750f91e3f0e90041f625f56ff041fd041f1b7f1e041f476f041fd19d0e121769f0410710110a4e109911624f1156ef19110a101d5f11060e11e272144754f2256df2e4262475f2e2115023e977201100a0e21ccf220dd9dd11d3e9459d9763f975ef0e975ef2e9119753f10100eca702fca623f56cf56bf0eca9918efd5eca474fcad11d2e91e56e90e502e1010990e53e900e5622f5556af7e50655473f1e509d0e1d117775cfd10b7f7e1569f192e11ecf1ecf0e1dd9d9d0e9752f90d7fca621f568f0eca90eca472fcadd99d9d9d00ca1e1ebf401ad9d00177b01e4f09750fdd71a73e1d1d11d9001e3f110e90dd1e3f11e3f9911567f11eaf1160e1d1744f733f718f61ff48cfda209d90d02d00d743f727f0717f700f26eaf2200d48bfda290748f742f73df072ef0e070df0e09906fff2206f2f6f1f026e5f23e01e3f1e061df566f00e1a048af1e02b1e0500716f,0x60a3f0a3fd1e0a3f2e17a7f17a2f11f0f6dcf6d9f0e90a3f11f7f1f7f1e1dd2e1d1d9116dcf6d9f0dd9911581f161490f11e0a3f11d2e17abf17a5f1001e91511080f080f0e1d10c4fd1d0e1217b1f041010a100e1d5e1580f0c4f0c4f16110a10da2e10c3fd1d1e1634f10c3f57ff0c3f0c3f162e1dd12d21150199410fb0e10a11dada2e10e1fddddd7aefdd11d111e0e1f450d7b7bd72d0dd110e1fd785f6daf10100e1f633f57ef0e0e1f66ccd3e0e1f48ff0e1fd9794fd91d11e4f1c6f1498f11791f0e1f6daf20e1f1f6f1e21e10e416113e2150199410084f084f0e10a11dada4e21e19442252022722086f2d9210e20210e4d22cc1e20a2e426248ef29d09d11e4f1d1c6f0e1f497f0e1f11790f421f5f0defd11dd5e157df0def0def160e1d110a0a0e10e1f1501994101e0f0e10a11dada0e1d11d919d9d9d1e5d5e502e10101010994e5632f5557cf1e5065e548df1e50e1dddd0e1d91e11e3f1e3feb0e157bf161d1496f5e1d1d100990e15111f4f1f4f11078df630f77ff21f3f09d70702d078cf0777ef277bf2201f2f0e978bf0091e062ef578f00e1a0e0784f22077df221e0990e01f1f09dd9d0e9787f11ca62df577f576f0eca992e089fca782f92275afd907efcaca9162cf0907fb6fbd0b7f0911070d0f671df907d7071ff69d90e0d3e062bf575f062e0781f11077af0778f0101f0f3e0609903e157,0xf58cf203fd203f0b203f49cf495f0e203f7c0f227bdf7b8f227a1f50794f4d4d0e0990e203f1e202f09d0e17e3f997d5f90e158bf194e17b7f3e1dada0e199d11071919201fd99803fd0e17e2f201f201f7d4f201f1d4e158af1201f0e1200f200f6e17b6f0e100e0a1e1dada1197d3f91d163cf1649bf7bff0a79bf900a0a10adadd0d7fd7f6f7eff7ebf7e1f0d7f0d7f7d2f0d7f7c8f1fff63bf589f0e1fff0d7f1fff494f0e1fff7b5f7a9f7a3f7a0f797f0d7f991fff1e1fefdd99d0d7f0dd01fff1e1fef7a0f07b7a8fd97d1f9588f49af7b4f479af42194fd9d116107b19d90d7f0e9d7f5f7eef99d907eaf7e0f997d0f97c7fca63afcaca548fca9ca493f0eca747f9d7aef79ff796f90eca1e1fdf0d7f7cffd6587f61499f7b3f7a6f799f907ef01086f1ca05ff1fcfd11dd11638f11586f11fcf160e1d1deb1e1770e1d3e17adf0e1fb1e10a0a11d11fbfd11dd0e17defebeb72e1585f11fbf160e1d1e17acf0e102e11fafd11dd11584f11faf161d1e11e4f1deb1e1770e1d2e1220e10d0f2e19117c6f492f0401abfd9001e4f1d756f1f8fddddddd111f8f1f8f7cafebdd997d1e4f637f583f1e4f1f8f1e4f61e4f417fd0e1e4f7bef7bcf22793f1f8f00dd1e4f1f9f11f8f7c5f097c3f7a8f9491f1e4f416f107b757f01a8fd11dd919dd9ddd9dd11ebddebddeb1e3f99eb0e0a3f636f0a3f0a3f582f1e0a3f1,0x62e0d11010d990e05005a5a00550e0d002e100d1911d1d1e1877f11704f5a15a859f83af4411d1e1511597f160e181df1d0e0d07c5f0d11010dd09d91e0863f862f2e091e050e0649f596f060e0418f1e053e07cef711f1015855f5835f54b5eaea647fea5595f5ba54a5f55eaea2edb84cfdb850fdb99832f01101150edbddbdb8ad8a8add8a8adddddddd8a8ad5add859fdd7cdf7c4f786f751f710f703f0e5a646f5a5a594f1e5a5080f5a5a4a4f1e5a8add8ad8ad0e5dddd0e5ad2e5ad5a5dd007ccf70ffd8a8a0e5847f0e5834f5828f55a55645f593f5ba54a3f581cf51e5a55dddeaea1dd00d9982ef01105847f1e5d5d1d11d009830f9ddd1010e07cbf70ef5a847f5d550455644fdd3e5592f5ba54a2f0e5ddbdbdddbdbdddddddbdb0d0d07caf7c3f0750f70df00e505a4e504c2e5643f55591f1e502b554a1f7e50dddd1e3f070cf70bf0d5d55090955642f590f5ba54a0f581bf1e5d11ddddd001e1e3f3e90e51e204f0919d9d9d9dd9001e3f91015a909970af90d5959550955641f58ff52b959549ff0e5deaeaddeaeaddddddeaea0d0d07c9f7c2f074ff709f01e5d2e5d1e505a0e50eea55d1e50080f1e505a5a1e50807f7f1f7d7f63ff49ef7c1f279df42dad99803fd11d12d1806fd917def7d6f1d49df7b1f22179cf4b2da9980df80bf805f7fbfdd7f7f7f0f7ecf7e4febd7cafeb7c3f9090203f63d,0xdddd988bfd9d11d99207fd7cff787f713f712f707f1010869f868f856f848f83df82ef0d099206f64df59df59cf206f206f2e0adf3e206f4a6f206f820f206f2e1878f1706f867f83cf4b4b1164bf1159bf160e181ff0e1d1d1d9911e4b150e1d0e1d3e10100e10101012e0866f4e01159af061e0500d1e00e1880f1e1705f5a83bf5a5a11599f160e181ef1d11eaea0e100d990e1205f205f150e1d110d0e07c6f0865f864f3e064af598f]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_4 := dS 826 [0x8682165e803086821608037ec68216503086821996503089a68216503083968216503086821650ab3086821a865030868c8265037682196503721f8650621f8650376821f865076821650fa7b5d21650372a916036682a916037204d16503768204d16503086821682e503082b165036682b165037492160803749ec21650308492199650308499a216503084921a865030849c821650308496826503749682165374968216503082165050d3743e21650372168b036492168b0372127d65037492127d65030849216aee50308b1d16503649b1d16503723e216503721650a4d372167b0362167b089372160808937ec216508930821996508930801d21503601d2150893701d2165089308214c5036214c508937214c65037214c650893089a216508930821a86508930868265089374921658937da165036da16508937382181650308218165e803082181608037ec21816503082181996503089a21816503083921816503082181650ab3082181a8650308c821865037c821816503082181965037218650893721816589372181650893081a21650371a21816503082ac16503768218165376821816503082881816037b9215036b92165037b921815037b921816503082130d5036218130d50372181630d5030849218650377a181650373827160372716e8037ec27160372719960379a271603739271603727160ab37,0x1cc65036191cc650373868216503]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_4 : LevelN true t_T 7 t_d_7_4 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 2195 3008 [0x7b1e4f0701a8fdcbcbd5e9dbe90dcbcb08c4f0d09900873f06eca655fcaca52af1eca04e9bcbc3fdf3ebc0bc0d0e0d0e07dbf0dcbcb0d0090e0d007b8c1f1e0654f5a4f00e1a0e0409f1e0ca007b01e4f07dbf09d7bd001a7ca0e22e00e200e1a001e20e0d00a1e020bf0d0e0d0e07daf0d9a9a041af0018cf0e0d00dd07409f71e09a9a444f443f0e01a8f1a8f0e0540f000a000eea8b2f8a0f892fea885f7d7f718f3b3b871f844f44eaea652feaea5a3fea5cea4adfea827feaea8b2f11d9989cf011050d84cfddd01eeadeadea8b2f1eead1189ff891f9d988cf10107d6f717f870f843f850f0d04b4beaea5a2f2eeaddea05cea4acfea826fea11e9890f7d5f919986ff842f839f0e9eaea5a1fea9ea4abfea825feaea9d9d911d091d19009d05cea991198a5f88ff99d89cfd88cf117d4f7d3f11716f101086ef841f838f82af832f0d099eaea651feaea5a0fea5c1eea020af20afeaea4aafea824fea9d89ef2e9715f9708f86df840f99ec650fcc0eec4a9fec823fecd119209f0e9d091d19009d0082fec9ddd9988bf7d2f7d1f7c8f752f714f86cf86bf857f849f83ff837f829f44208f64ff59ff59ef0e208f06ff208f4a8f208f822f208fd11d99209f88bf011050d830fddd00e208f1e06ff0919d9207f1e988ef9d9199d907d0f97c7f99d9d9959086af83ef836f944ec64efccecec549f0eec4a7fec821fec,0xff7fff95b0f41df207b20d01a8f7b0d07e0fd483ef8d9f7212f7271af0d983df8d8f919905aff6041cfca211fd1e1211f8ecf8e5f8d7f8d2f8c7f6def9a9a65ef9a9a5aef9a211f9a69a8bff9a0022d211fd7bcf229ad01211f878f4b83cf8e4f8c9f65df4b2f9a41bf107b29add9a210f09a00220d0011010e08e3f8d6f1e03e9a5adf00e1a2e07e2d2dd2d1148ebf8d1f8c6f222e42628bef25e1d14e00e10e062e07b020ff0dd144877fd483af8e2f8c8fd05acf04b1f2419f19ad0e20efd0020ef876f7dff719f9a9a65bf9a9a5abf9a20ef9a9b9a4b0f9a009a211520efd1e20ef0d778d4f01100e9a7d7d1e020ef8eaf8d0f8c5f65af8bdf9a07b9a09a9add9a20df0e07def09a012e0dd09971e09a9a5aaf00e1a1e00a00d003e14e0110061e04e10a00e120cf0015a83bf8cff8c4f25a9f141af1d9a07b20dd0e0d07ddf0ddbdb083bf08cef8cdf008c3f8c2f1e0863f862f0e0d0090e0659f5a8f01a0e08bcf1e051e0d8c8cd5e7bd0dd8c8cd08cff0d2e7b875f1e7b658f7b7b5a7f8e7b4aff1e7b8cd8c8cd7aff7fff8d9fdd1e7b007a8f755f07b02e083f0e7bdd8c8cdd7fffdd1e7bdd7b874f7a8f0755f07b657f5a6f0e7b083f7b4aef7bd11d0e1f22157bd1e7b1e01100e7b1e083f7b7b0d0e0d0e0d8c8c0d07b7b0e0d2e0656f5a5f2e08bbf01e7b0e07b7dcf0908c1f01e083f7dcf07bd08c1f08baf7b0,0x2ef292af922f225a0e20483af2291bf1e25445b5f2e420b24b5f29d7929f70ad1171b9d9928fd11926f668f91af0a161e22e90e4d42e1218fdf1e987cf90eca667fcaca500f1eca192eca427f1eca1ae91170e63e291e4d4422110e22e11b3f1e1ca2e40e1084f6924f669d17924f7ca6084f61e22e084f0e4d4d22d921f2273ff1e084f1e191df12084f902f8fcf1e084f87bf084f1788f16e1f0e084f666f084f084f5b4f7e084f164e084f4b4f1e084f4e2084f1e4d442291924f91df110e22e1917f11e084f2e4161e1084f084fdd22d921f2273ff1e084fd11d722904401191cf901f084f87af1788f16e1f1010084f665f5b3f0e084f2e63e084f4b3f084f084fdd11791cf916f084f6619dd7d7cad1b215fd215fca73ffd919fca5b2f66e211d1d112e4160e10a112de10e060e00a11e04e22e214f0e4d4717d722d1e214f2e12214f8faf1e214f879f214f17171cf10a10a110a2210a25441540e1b3f71e60a0e10a13e2214f1e4d44221b3f1711d1d110e22e10a3e40e60e1904f28f2f4844f8e8f8ccf663f421f207b2010d228f9f212204b843f8e7f8cbf0d420f27b0909f002208e9f1e07e4f08f8f2205a0090e05008e6f8ddf098caf92e0661f5b1f00e1a0e041ff1e05007e3f9842f8dcf770a0d07d09bdd7e2f7bcf09841f8dbf98d4f0d0660f01a8f41ef0a71bf9840f8daf77ca0d010e1f0213f7e1f983,0xe18edf1d5a10e5a11d770e10a112022e00e200e1a003e20205f00948f990e050e0940f0e01b952f0a94ef9947f70a772d2d2673f01abf94df9946f9944f0d00a93ff1b94cf922ca791ef5baf6094bf922920fca93ef672f040d94af4b9a9a93df9a1e20e4262d200d42d3e2943f0e2900fd21e10068e13e08fef1021af0104880f5b9f04baf2d2040d949f5a193cf8fbf5e2422022d2722944f00101022219f87ff22670f0e20a22d2e2219f21b24b9f1e20e00e200e1a0022010500990e0d770e00a0e2d4e2522091e50d22dd22d0e50d220d22004c0e507e6f0758f00e566ff555b8f3e50e00e2b554b8f1e51e22e00e200e1a003e20900942f0941f0e050e093bf00086f086fddd22d11d72290440e0d8c0f086f87ef001010086f66ef5b7f0e086f1e0c9f3e086f4b7f086f6086fd086f0078c0f086f93af1ad9086f00ca71e22e218f422d0727d722d0440d220d220218f218f0087df07e5f77020a00a200a0e20a050e05060e7da00c00e18af1e22e00e20e06003e20d00218f218f0e0d770e00a1e211221e166cf11e416111e2150199411dd19971e10a0e2d8e2411022711926f2e10222e10a22d1e21217f16112e2511091e50935f22933f923f2291ff0e502e1010090e5010100e5669f555b6f7e506554b6f1e52e10094422930f192ff1192bf1925f110e22e1918f1e152e416114e20216f216f1e4931f29229,0x1221f101dcf1124f7ebf5c6f991f297af997a0f2963fd5a221690bf5add1d7eaf220f990f290df979f4779ff2721ff72cfd65c5f6198ffab978f9972f90991ca962f21efd11679f115c4f121ef161e1220e1d4e19a0e1971f1e10a0a11d121dfd112116f4f115c3f121df161e10a0a1100e1970f2e11efadfadddd1efa198af1d1efa1d1d1954f18eef1efa883ffa7e9f1789f172bf720f1e15c2f7efa162efadfafa4bdf1efa1d11d2efadd11d0e1210041017196ef4e172af0e10fafa11677f1fafa5c1ffafa16110a11d1e1fafad958f3e1729f115c0ffafa162e18eef1976ffa10efa1196df196af10a1e1fa0e1960f0e121cfd1e123e1728f115bff121cf160e1fa119a1975fdb10e4b1196cf1969f0e10a0e195ff0e121bfd0e1727f115bef121bf160e1fa119a150199410d770e10a0e1d0e1d11dd11ddddd2e10107e8f101726f051105a5e5095e5676f555bdf1e506554bcf7e50e1957f1e1725f5a83bf1e15bcf160e1d1d0e1d0e10196bf1968f0e15a5a150e195ef111e0f1e0fddddd1e0f882f11d11d1dcf22004401101101e0f675f5bbf0e1e0f61e0f4bbf1e0f662e1e0f0e10d0f61e0fddd1e0f1171e0f95df10d0f66ddd91e0f11ca7d11d5e5ad5a717d7d7d1e5a2e1953f18edf1e5a881f5a7e7f171722f71ef10a10a110c70e5a157175160e7da10a0e10e5ad11956f3e1721f1141af5a5a160e1d0e1d,0xd2e0a5e128fd01e0a7d7d128f128f701e0a115caf101d00e128f00d5d06101da09aaf0e0a0e1010128f128f00884f07edf10172ff02e0a1d1128f00e10e0d01102e100e1011d0e1012e010100a1e19a6f995f67ef198af297ff42967fd5a221d9a9a5f20e1d989f2022197ef4b2966fdd5a5a99ef99af997f994f2020d4d483bf7ecf72ef5a67cf5c8f5c7f0e5ad5a0b5a4bef5a993f988f984f5b5b2983f982f005083bf1e5a0974f997a1f221e5a965f5a961f01987f0a97df9110a7d111ef17d0e16f4f67bf16986f0a97cf91196ef1d1dc964fd72df992fdc97bf9973fcaca7d]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_5 := dS 827 [0x803721608c2d037f3d1608036ec2160803721acd6503721650abd372f6d16503721f9d650372199608037f1d2165037f1d2199650308b9d219965030821650d1d372199650d1d3082117d996503088ad21996503084ad21650374ad219965030821679d50372199679d5030824cd199650308389a216503089a2165e803089a216080379a2199503721637d50372e9d16503721a8d650373938216537392165e8373921608037392199650308399a21503721650ecd37b9d216503721642d0363921642d0372d7d165037392d7d1650308214bd6503739214bd65030821650ffd37216bcd036216080ab37b3d265036b3d2165037280d65036280d1650373821a865373821a865030821a865e83721a865e8030821a8608037ec21a8503721a899503721a89965030821a850ab37a1d2165037a1d21a86503082117d650372117da86503083921a850373921a8650308c9d21a86503085ad21650375ad21a865030821686d503721a8686d503082cdd1a8650308c8216080379ac82165030839c821650308c821650ab308c821a865030822c165037c822c165030821650fb37c821650fb30824b16036c824b160372d3d165037c82d3d1650308c8216eee503081c165036c81c165037382191650721916080379a21916503083921916503082191650ab3082191a8650308c82191650711d216503721650fcd37c0e2165037,0x21608e803743d2160803750e21608037216083ae037d8216036d82160]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_5 : LevelN true t_T 7 t_d_7_5 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 2484 3184 [0xe20210e4888f22686f22d1e20a445daf2e42624c2f24bd9a9a1685fd9a5d9f9bef9a119d8f429caf5eeadddd2e10107f3f101739f01e5d5e50905eea555d8f1e506554c1f7e53e1908f1738fdd1e1684f115d7f160e1d0e1d1d19d2f19d1f11e4b150e19c9f11081f081fdfbfbdd996f907f081f887f11fb110d22d04401102efb683ffb081f5d6f081f081ffb6fb4c0ffb662efb11fbfb682f6081fd081f117fb9c8ffbfb6681f6d9fb11ca71e0a5e101fd101f1e0a7d7d1e101f2e1959f1905f1e101f886f101f7f2f171736f734f1e0a115d5f717d157175160e7da12e0a1101fd2e1906f0e1735f10a0a115d4f1101f162e1d1d1d101f10e101f11d7710e0a11228f9c3f9c1f9c0f995f904f228f885f7f1f733f9bdf118f2f3b3b0a0a5d1f0a228f0ada0a4bff0e0a9b3f9acf0a11d228fd11d8f2f1fa198af0add5b004b00220994f0e07f0f05b09bcf222e09b7f9901e5b5d0f00e1a1e05009b2f0e0732fca6f6fca7d1010110227fd7eff9b6f95cff29b1f04b0101100da4b0107eef10109b5f7226f27dd1731f1096f5f10105cef60ca9b0f225f0100e10e05cdf0e062e19aaf0e1d110e0a2e1d11224fd2e1730f115ccf1224f1223f0e1fa3e10e0440d773e15caf0e10a5e100944115102291711d1d1e10a100e22e1d1e10a2e411b0e1222fd11dd1903f3e15cbf222f222f1023f4e1d221044001e10060e10a11,0xef224454ef2e421b0e24c8f2abd0e230fdabdab9bff230f88dfabab699fab230f5e4f230f230fab096fab4c7fababa07f92170440ab0a2201100eab70e096fabddaba07f698f5f2f096fabab9921ca096f04afdaba07fdcd04402204af88cf1010abab5e3f04af04afab096f1eab022ff22ffabab4c6fabdabd2096f5f1f096fabca05ff1e299488bf7a0f9fcf225e6f2e421b0e24c5f4e2992d2205ff05ff229275e5f1b1b29d905ff05ff7a0fa00f65f0f61dab7b3fd9972f0ca05ff22ef0998f0e07f8f00697f5e2f00e1a0e0d1109012e0086f010e00a0e060e0741fd05eff1a0921ca22df22cfd2e101909411500e19fcfd1011084f1084f190af3e173ef0e15e1f22cf22cf118bf1e10a1060e19d973ff0d740f19fbf5eef089fca610d6eff8d8f15edf1a005ffca4b4b2020997f909fd83cf7f7f73df5b5b68ef5b5b5e0f5bd5b0b5b4c4f5b009ecf22982f509dbf4d4d09d7f997bdf3e5b9d0f5b9ccf073cf68df9ebf9e5f9e1f99d6fcaca7d122bf17d17f6f68cf5dff9e0f429cffd4bd4bd11612d14bd1d7f5f68bf22afd2219eaf49dff42773bf66def68af5def619def99d5f99d3f1d1ca9cef9a9a229fddd11229f889f7f4f73af9a110111e229f450dd779d3f02e9a5ddf5dcf0e9a229f9a69a4c3f9a5d5fd2e9a114b9dbf9a9a687f5dbf5d4f0e19d9f229f29a9cbf3e2119442252022722dd229bef0a210,0xe924d2f2e22e91e56e90e509f0f22099bf220990e5997700e56a4f5554ff1e504e9554d1f1e55e2207f207f441e90e29a30f2a2df22a2cf2099af4483ef7fbf92209cf2e42924d0f2e22e90e4d4ceca6a3fcaca54df1eca12e910e61e190cf221d0e9412eca11d119d2e12190cf2e9896f911e91154cf191614cff11eca3e10221501994100770e10a0e11b1f112e25e9d6e9a10f90440d220999f2209900d07faf5eca6a2fcaca54bf1eca095ecad1eca0909a0ff9eff220999f220990e0895f007faf9099700d1101220990e0500109972e06a1f54af00e1a04cef01eca0018ef1e00a00235f235fabab1e2ab9c0f235f892f78df744fabab69efabab235fab0e096fab4cdfababa1ffd235f7272ddcab7d7da1ff235fa1df2269df5ecfabda2d922dcabdaba1ffabab7227a0bf0eab70a0a2922234f891f78cf743f1eabdd7234fab0e096fab4ccfabd234fa1cf1e2a0ef270eab5ebfabcadda2dd99a19fa17f922944a0df22a09f99044022d83df78bf742f7a1f09fff0233f69bf5eaf5e9f0e233fd233f1e073f3e233f4cbf233fabab9d110e9890f11abab5f5f5e8f0eca99096f0eab4cafabab927272cadcaca9abab232fd99d22da0af0eab9921eab232f88ffd6f5f111eab5f4f5e7f0eab232f0eab231f231fab096f0eab4c9fab0e9a06fda0cf0a20eab69af5f3f096fca05ffda0a7e2d2d7744d4d488ef79ff9f,0xc2f98a4f1010dcdc6b0fdc709afca91eca01dafd1eca4dffca909f6f099df0e08a3f0077d1101dcf012e01771e06aff1c5f00e1a04def1e01b4f1e00a009d11a39f92e1010e1f994115019971101e190ef998a2f9174e123af191611b3f1e10a114ddf1e14429c1f48a0f807f761f226adf24421b24dcf3e2770e2d5e2ab1e20a0a1e272239f89ff806f760f1e2d22239f21b24dbf4e2ab2e244290e483ff805f75ff225f9f2e421b24daf2e20e942209f202a33f0522093f093f0e2d26abf5fdf2194fa38f0aa37f9abab0a0a20ada0e489ef222e424d9f2299d293e2a35f22cccc22a12f96e242200e2d0a2abab229f4f210100cef89df804f75df0e20a20da1e20cef0cef21b24d8f22e489cf803f75cf226a9f21e421b24d7f2e250299420ab201100a22dada4e2522091e50929d922a04f0e509f3f22099cf2205d0e507fef9900e56a8f555f8f3e50e00e2b554d6f1e53e290e489bf802f75bf225fcf2e421b24d5f2e20e942a04f202a31f0522238f238f22237f237f0da05f9f2f022007fdf0e0d1101220090e05007b7b0012e06a7f5f7f00e1a0e018bf1e00a00801f989bf7fff95fbf193f20237fa05f2010236f08dfd2e1210094115011011e0f1121e1745f1e15f6f08df08df16118bf1e10a1e19d7a0f9800f5faf193f08dfd08df022165e24220220e7220a0e2910109897f7fcf9226a6f0e20a201d9f2e20,0xabf0e0770fb110d222e0100e0a1e0fbfb605f00e1a04e8f1e0da1e00a009d2e121d9941150110a100e1913f998aaf9172e1604f19161da1e10a114e7f1e10e9229a43fa17f99a5dfa5cfa5af2a57f2a53fa09f044022d841f80bf764f7bdf0a4af05b5b6bff5b5b603f5bd5b090f1e5b0090f090f5b5b4e6f5bdcdc12ff12ffdd12ffa3afa06f95bf911f12ff8a8fdcdc602f12ff12ffdc241fdc4e5fdc9117aba08f04400a72101100ccdcd1edcda16fa59fa08f6befdc241f9220abf0ad26bdf2240fa38fd9abab0ada5e29442251e4d4427220a20a0e2a13fd2122d204910f48a7f80af762f226bcf22cc1e20a2e421b24e4f29dddcdca15fdc2a50fdd6bbf0abf0a223ffa08fda0cf226bafab22ff0adaa4bf16b9f167bffddd9fb00ada23ef0a42fa14f0b7f0e0808f0e00b7f0b7f601f00e1a0e09110d222e00a0a0012e018bf0e00a00809fd06b8f023df0a111b5f08ff08ffd2e121d094115010110a4e1749f116b7f108ff600f08ff08ff118bf1e10a1060e19d11011a47f6b6f1b5f0a160d6fef116b5f023cf0ada6b3fab1bd922ca7ab2caca7a41f0eab2271b00bf00bf0e9a43f20e94041f99ef922fd840f041f748f041f6b1f09cf041fd0e041f4e1f041fa40f229209f904402209a3df023bf23bf99d772298a5fd6f6f0edc70abfca90eca0abf0abfca4e0fca0eab92211ca9dcd0e9d77dc0eab5e921edc9,0x5e2424b4b42202a1cf922a09f9a5f2982f220a72f843f2e2522d0e2a69f21b24f3f24423e4500455b5b6c5f5b44555b5b522b54f2f502e40edb99404db050e4d1e451e4550e45813f772f46c4f45a68f0e52b2b54f1f5d224e40e04d00e5093f093f1e424d7e4004455d4d44d4045812f946c3f452b40e5944f0f446b6bda65f6b6ba5ffa45f44a1bf9faf6b6b09a4f9a3f448e9f0811f0771f00e4c6c2f4c4c60af1e4c0093f4c4c4eff4edf3e4c6bd6b6b05a0e490d0d05504c44d0e404040044041e050046c1f40a67f01e4c001a04eef1e0d2244220e0d9900e50e4d1e42202e404c0e044044e046c0f40d01e5000e1a04ecf01e45b4d0e505a55a64f5b5ba5efa44f44a1af5d0e509f9f5b5b09a2f4405d0e50810f0770f050e5b505a5a1e50093f2e5d1e509921e9a19fd842f80df95b5b609f5bd5b95b4ebf5b5b9a63f22904402209a61f0242f5b9abab9d771eab8e98adf1010abab608f607f0eca991e096f3eca4eafca3e20e94422520220a20a0e292722101098acf80cf922da1e20a22606f1e20e924e9f2909a18ffb09a1f0e08]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_6 := dS 833 [0x8c6d21408037c6d2194503721d44f450372f4e14036c6d2145093d308c6d21484d0372f4e140ea37c6d2f4e140ea3082e0d145e803082e0d1408037c82e0d45037c82e0d14503082e0d19450370fd21450370fd2e0d14503082a44f145037266de0d140372133d50362e0d133d50372e0d145093d3082e0d1484d037c6d2e0d1450308266de0d140ea3082133d50ea372e0d133d50ea308682145093d3086821484d0376821408ea37682e0d145030821f8450ea76821f8450ea086821450eafa0868298e14503082a9140ea37682a9140ea308218145093d3082181484d037ebe218145030868218145ea30828818140ea308210950ea3721810950ea308852f27140372714093d372714093dea3082714e80ea308c827140ea3082719140ea308c6d27140ea30827e0d1403727e0d140ea3086827140ea3082718140ea308f0d27140ea30819d21403619d2140ea3719d271403719d27140ea30827140df4f37266d14036266d140ea37482140ea374827140ea308288140ea3728145093d3728e0d145037287140ea372160b036382160b0372124d65037382124d6503083821699e503082bc165037382bc1650308219c6503738219c650308cb16503638cb165037382165e807abe2165e8030820e21650372117d65e80308b5d2165e80308e1d21650372165085d372ac165e803081650aa36165e80aa373821608037,0xf8d2140ea3721408093d37d82140ea37c821484d03724c2f14503722c145ea3724b140ea372191484d037393f21450371cc450ea37c6d2145e803]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_6 : LevelN true t_T 7 t_d_7_6 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 2683 2198 [0xf248fa7dfabab221eab7229044022248f8b9f78ff74ef1010abab6cffab248f60df248f248fab1e096f3eab4fdfab2abab6cefda248fd248f227aba93fabab26cdf1bd9ab22ca7247f09a02200818f09a1101220090e0500dd09971e09a9a60cf00e1a0e04fcf1e00a029c6f28f2f48b8fdd6ccf4fbf20247f2010a92f246fa7cf1e1fa0e121009411501171d1e121e174df1e16cbf1160bf1246f161d1e10a1e1298af4d9c5f6cafd2d246f0221a91f1e22e245f0e4a7bf41e0a7a3cf22a25fa22f1e245f1e0a9a8f22915f1e245f8b4f245f817f7774bf8e0a250e45260e7da74fcf727d222e40e2a24f29c4f48b3f20a0a21e42da24fbf220e4d42245f245f422d772d2d20a1e21e42a1ff28f2f48b2f1e2a83f2442da0a4f8f1e0a4e2caca7a41fabab1b3e2244f8b1f815f774f0e2244f244f21b24f7f5e210440ab20110060e20a1e2a0efdc7aba81f2da211a7ff989f9a0d4b2d4e20e00e200e1a003e2012e0d771e04f6f0e00a7e29141151022711d1e1221e1d1e10a0e21243f161128f2f228f9f11dd0a7ef0ad3e0aa83f7e0a26e048fdd3e048fa7af048f1e0a7622da77a3bf22a21fa1ef1e048f1e0ad4f6f22dd9a7f22914f1e048f8aff048f814f7774af5e2d220a3e2d2048f221e048fdada2a20f722d2dd22d048f8aef24e42a1df29c3f9a6f44844f226c7f21e421b24f4f0e20e4b42d99202d050e2d0e2,0x2a0aa7f9a0fdfdaa7f0fdfac6fdaacf448bcbcbd0098b98b8bd8b06c6c3eca606bcbcabcf0e8bcaca0771c0dbcd76a6a446a1eea6a1169960110506a2ad2a6a0ea1e6aea1158969610102a02a0aaefaa8f13ff13ff3eeaaa3f0eea6aea1ab7fab0faa3f1abbfab3f2aac1f2aab2fd6a6a1d6a0acf101010abaf05d6a2a2aaaff04d06a6a1a0d110155660e1ad1a1e0aadf0e081e0500aa2f6e06a6a1082fdab6f045aa2f2aab1faa7fdea041082fdab9f0aacf452a7a7a6a6a2adb6a6a8a6ad2e24ef6a6aba2a8a2ad2a6abad1ebace5a2a2a8ad8a8a2a550e5a1eba2a80e2a2e5a56a8a6ad5524ef6a6aba2a6a6ad6a5a6a2e5a0e50e6a42a52a52a52a52a52a52a4e5d112a1e56994e2a2e52a502a11d0092a2a61015a5a0e2a50e2a0e56a7a6ad2e2b6a6a1ad7a7a0d6a6a1e1a00e505a7e504cce56e06a7a6ad0024df6a6a1ad6a6a05a6a56a0e5456a56a2e56a8a6ad550fff6a6aba2a6a6ad6ad6a5a6a2e5add2e56a42a52a55dea06adbdbddb6a000fdf6a6a1aaa6a6a0d6a5a6a56a0e5456a56a2e56e322324cfaa3f3e23a3a332224bfaa2f77332224bfd24afcadcad22001e26ad55249f6a6ad1e6a442e51e25220955e5ba46f22a23f0e505b2209a9f2205d0e50819f0776f01e5b5560ef3e50e00e2b554fff1e5222e40e2a27f29c7f48b8f226d0f21e421b24fef2e2942aa0f2a9ff202a96f050e2a94f22248,0xae6f3a0300221ad2e1a032203a0552005a5a0e05002b0e1aae5f1a000e3a6e03e3252fae8f253fae3f9a9a30e9a3e31a322770252fac1f8ab2f6ae4f07b22e30221a0011013e00a0a0034e03300e300251fac0f9a9a30e9a0e321150388430699301100771e0251fae7f250fae2f07b3010e30e0301222e0660991a0e0333e0180f0e0d06a6a1a0d7a7a0ab1f5502b0e1aae1f1a1e0aadf0e0ae0f00800aa6f6e06ccbcbd5e9dbe90dcbcb0ad8f6c6c09900abff07ecaaa5f7eca1e91e01c1c1a1a0d06c6c0e1a0dcbcb0ad8fcaca0090e0d0061a0e0aa4f6e02232122013ffab0f1badff3a03022d2e1a032203a220080e05002b0e1aadef1a000e3a6e02aaaff6addf207b1e6aaaff24dfadcfab6f44aa6f8bcbcbd0098b98b8bd8b06c6c3e8baddf8b8bbcbcabef8b8baa5f0e8bcaca0771c08b8bdbcd7aa4fadaf320221acff13ff3a3a332020dab1f5a5aad7f3ad5f5b5b2ad3f30050acef1e5a1a1a8b8b1a2207703ad5a5a125f3a33004d4aa7f3a0e5aad4f5b5b2ad2f00aa7f1e5a221e02a2aab1f6dad6f9a07b21efa32a33d3fa33122f3361e3131dfaabdf3fa32efa33faddad0facdffa22add39a9aaccf045f02a2aacef6dd9a07b0e6a11d0011cf6a6a610105a6a2e506a546a6a56a2e52adaa7fdd04032122013ffaa8f1bac9f3a0300220e032203a0080e05002b0e1aac8f1a6e05a5aacbf24ffac7f2007b2,0x46b4d00258f441aaecf4aebf44ae0f405e45a1e48405a1e450e46e251e32322013ff13ff32233220adaf2af2faa8f7e246b6bd6b400135f441aaeef4aa44ae9f404ad9f9e45a1e45a405a1e450e433201e3dab2f1e5b3e35034d431a1a8b8b3220770e3257fac4f5e308433503393602e9a30e9a73301e312ef311256fac3f2e30e9a001e30012cf3361010d31e53033453532e50e30022030e00e3225e1a5e02e35e1022101303135e107e37330180f300e30e730a0e30255fac2f210221aedf82a2a3344d42e0b0e5aaa32231e3a50aa5a5a4aa1a1a991a220e5a01e31121133e102e11e30e121003101313ce106a11d5e62e1010101051105a5e504a01ee56e021320221aeaf13ff3a3a3344d4d4aaff775a5a7732231e3a50aaff1e5a1a1a8b8b1a2207706a11d00254f6a6a610105a6a2e506a546a6a56a2e56a2a2aaaff04223212208ab3fda]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_7 := dS 845 [0xc82827140308282719140308682827140308492827140308282714089308282718140308f0d282714030848282140374828271403082827140a0d3082828814037d6e2714037d6e28271403082715ee4037282715ee403083828e91450728e91408037c828e9145076828e9145030828e918145030828e9714037221d145e807221d1408037221d191450768221d1450308221d181450308221d71403797e214503797e221d1450308221d179e45030828221d1914500828221d714030897e2821450308282179e45030828e921d1450738c3d214507c3d2140803768c3d21450308c3d2181450308c3d27140377e3f2145037c3d1450aa37c3d2827140308c3d221d14507281450aa375a21408037c85a21450308685a245037685a214503085a218450375a2714037892f21450376e3f2145037285a2714030895d2821408030895d282714030895d221d145030895d5a24503795d5a214503082821b8d45072821b8d450308282102e4037282b1450372165d40803721c64f450372155e4036a6e21503621865d45037282155e4037a6e282150372827165d403087a282140803087a28271403087a221d14503087a265d450377a2165d45030828229d1450308282122d503728110d45037214cb4f0362b44f145037523f214503721484de8037e43f21484d037f8d214036f8d21484d03721484d3e4f03721484d093d37,0xc828218450308282181945030828218145893081a2821450308282ac145030868282181453082828818140308282109503728218109503082818110d450308382827140308282714e80308]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_7 : LevelN true t_T 7 t_d_7_7 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 2804 1560 [0xe02e32002225cfd7e20320232301104e20e02e2015e1a4e0539f504f6a5b0bf014538f22b0af2054b06f0537fb0bf1b09fea04b05f032b07f49a220e7202e7afff274d536f71b08f204afdffadfad32e7535f773371efa2a2a1e763113d1171e3534f0e311321105a5457552e7533f0e75d11701e760e500110e75ad5ad3322e70a210e721120a1221445e20ac4225022b04f9222b1a0e21eaa223a2e20aaae20310131310e22e107e25e651105a5e50be4a00ee55e02e22e90e4d4be4a0e15e412e4a101ee90e68e2114d6d4d6e452e2025af25af531f25af2503f2e20025af25af26552001102e4b00f0e21e8b2e23e42118b22500fcaca226229dcc5a530f501f5502f01afef452ff225a09cfafcfaf8faa52ef0afef1ccafbfaf7f152df23109afafaf17e210e7d20e77b08b1a4d52cf726af9fd352bf32732711bcdbcd7caca2e752af0e7cadcbcb70e0991e71a07d0e7259fd3324e752af77259fd3a3a9a9a1e00a022002202e322081e5032231e3a0e5032203a2205d0e51e1a000ee52e03a030220e1a031101220080e0500660991a000e3a5e03e20e06e2015e1a4e08e322332233220af5fab3f4e23e42e53e3221a37a3037a3e46b4d2e258f441aaf1f6b6b0adbf441e1a0ae4c1e06bd6b6b080e481e1a05502e40400e400441e055e032244223e1a4e032202e404c0e044ae06e323221e32233220af3fab0f7e2,0xf01e5a5592f0edbdd5a0e545b28f5506a00fbf0fbf591f0fbf5505f0e5b21f7a7ab17f000e0fbf1a0aaaa00e506a6a2a52a0e52a0e5dd2a8812a2a006994e2a52a58ef52adea0d02a11d1e5692a62e2a52a52a543e502a0e558df02a50e4b2cf0e236e2d0e0a0e25b5b0e325a5a32b2ef3db28f4e3232234e288221e3262fb2bf0e0a0e3111e3d1e32330a0a0e3223d3132d5a39a9a3325ab28f78b3a323adeadeadeadd5a5a5516aea1261feaea463fb1ef0eea116a1eea2e23234b24f4e0a6e24e423b27f44b21f2256e41a1a9920aaaa5e22e3260fb23f333b321e311334a4a331e0ad1e32d4219a33234b21f09afd020021eaeadead3b3bdd44eab15f58106996011002a2a04eea01c032e031101222e0660991a5e030e2309afd1234d30227554f7731b1ef553f6aeaeab15f1552f227ca271227745b1df551f7221102e4d0e2d0e234e21e4b19f2e23233e20a4e32140f140fb1bf2db17f3e203202323032022d2132d140f022332140fb17f78b221120deadd140f140f0eeab15f116996011002a2a0eab16f4e20e06e2015e1a008e225ffd220a21e3232550fb15fea1b13f10e4d4e23230ade2722d25efd220e0a2e21e722024e1a547f1a3e2051e26e1a4e0543f049a2225df25df542f25df2e2d200d40e2d004b0ef541f0d204423f0e24e1a540f1a1e03e20e00a1a1ad0e1ad2e1a53ff1a0e0b0cf1105011e1a8,0x35aef0e29a25adf39a22db37f05acf0135abf9a39a543272177ca5aaf2739a1120b38f5a9f0119a20b38f0fbfb49fb3df445a8f5b48f0b03f0aa50bcdcacabcb3ff8bcaca2e8b52af0e8bcab25fcbcb8b0e0991a1a991a0660e8bbcd75a4fca8b0b02f06ca05a4f259fd78b21e0b2cf5a3f8b19f5d6a0eeab13f5a2fb24f2eeab2bf59bfdd0acf5dd1d159af463f5b23f10110b38f599fb0ef1dea45b05f0551b3ef598f55a6a51dcc5ab37f501f5597f0ccdb3df45596f5af7f04a1150b2af595f52adbdb7a2a7a2addb29f5a6a56a50fef0fef594f0fef5a506f5ab22f8a8ab18f550e0fefbab0df2a2a422f6a6add550e5ad55a5a2a5593f52a2a5dea5b33]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_8 := dS 840 [0x503721f84505872a91403587492144a03749c82145058082145003e372145050d5872148b0358721450613f3723e214505872145f989372144a089372147b0358771d21503587da14503587218145f903083821814505808218144a037218140803580801e218450372186b45037c8218450587c8218145058083dd21450373dd218145030827fd1450371a214505871a21814505808288181403580821095035872181095035808110d450358718110d4503580840e27140372714f90373827140587276b14037c827140587492714035808271814035808e3e214036e3e2714037292d14036f0d27140587482140358748271403580827140a0d358082881403587282140b037282bc145030828219c450308d8282140372814083ed037c8282140803082822c145372822c1450308c82822c145308282145fb37c8282145fb3082824b14037c82824b140308281c145037c8281c145030877d2145037c877d21450308bad2145037c8bad2145030838282191450082821914080308c82821914500811d2821450308a0e2145037213d2f4503768282140837682821408030868c828245030868282194503082821f845072821f8450308682821f845008682821450fa08b5d2821450308282a91403768282a914030868282b14503084968282145308282148b037282147b0372821408893771d282150372821814080308,0xc824b14058740e68214537682145f937682145f903083868214505808682144a03768214080358086826b4503768c8245058721fdd4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_8 : LevelN true t_T 7 t_d_7_8 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 2892 2206 [0xe500e35d7fdd45b62fb60f1b5ff1269fd269fb44f0a0a22e71e0a10e70e4a120e31ddd269f211268fd268fb43f33775d5f773110110441e7601100e35d4fd268f1e2b5df0e4b42f1e2267f267f5d3f267f2e23e42029260110220e35d2fb5dfd475d1f3b5bf3fa5b5bb56fb5cf25d0f0e382b5af235cdf3d23dd5ccf31fa330221d1266fd2e10e75caf70e14a3e1005018842e74e1221e13e41019911660e22e101e2023f023f5c9f023f13a4e14b57fb56f4d4b38fb2ef5a5ad123f123f5c8f123f5a50cf5ab27fb1bf5a5a123f123f02203a3ab54f5b5b2b53fb38f1e5a225a5ab50f001e5a443a5c7f22b55f2542b06f022aad35c4f0e2d5c3f310e2fadfab41f3131120f120f5c2f120ffa3fa50bf4efa0e120f63113b0ff11424f1e35c1f0e31132110d5c0fb12f1b52ffa2fab4ff424ffafa1d5bff21fa9ab51f141f9ab4ef9a2215beffa9a542772215a545b2df5506a011bf11bf5bdf11bf550af5b26f11b1af000e11bf601100e506a6ab38f5bcfb11f1dd45b4df0551d15addd5a2115b9f1e2b4cfb4bf20e4d4452e20e5265f265f5b8f265f2509f2e21e520265f265f21a0aa202e452e20264f264f5b6f264f2508f2e21e520264f264f2601100e20e40e25a4b37f0e2551e4263f263f5b5f263f2507f0e20e42263f2002e4b40f0e21e8b2e23e42118b22500fcaca22622945a4509cfb4af5b1f2af8f220aa20,0x8d1e1db70fddd11d3e101010551e10101012e0b7ef00e81e051e1a64cf1a7e1b8cf88b7dfb6cf88115c5c64bf5c1e1d1e8100b87f0b7cf64afd110d1584a0dd110d2c2cdb86f0b7bf85649f1d8e5cba1e1badbad1ebaaeea2e11e7ad7a2a7ab78f2a7a2a7a2a3e80eea181152a52a52a52a583e53e7a6a6a2a69960110110e50d2e84e2b1a2e101010103e5d5e5086e501e2b648f2b558e081e5b74f50e852c2c647f2c510e7ab70f7a14e8ad8a6a100f100fd100fdd100f100f8a8aba2a8a8add8add2e8a5100f100f646f100f8ad8ad8a8ad8a2ad8a5588dd2a52a5d8a5645fd112ad12a11dd16ad2a58a644f006a2c2cdd2c2c7a7a1aaa7a7a0d7ad7a5e58a0e56b7a7a57a5502c2c643f2c0e521e452e20e526df26df60ef26df2512f2e21e52026df26df21a23eef200e457ca60cf27221120fa45b31f60bf722110216b44b59f44b30f1e4026cf26cf60af26cf4511f510f1e46b4b1cf0026cf26cf41a03edfaa44425f00e45a1e453e405b4332e41e54b58f44541e502200220b57f35e0fb69f2542b65fb61f22326bfb46f26bfd3312df12df5ddf12df9a50ff9a30303312df12df1e10a323326bfd45335dcf33112735dbf1b67f26bf29ab64f110e2b5ef0e4b45fb2ff4e2026af26af5daf26af250ef0e21126af2110e35d9fb5ef9ab66f42b63f11d5450e303012bf12bf5d8f12bf550df53113000e12bf601100,0xe1b116ae101b1b669f1b5e2191411d1065f228e16eca667fcaca5e2d0e2126ef1411d10f7f2271165e14a4e10e7667f70e17b7b022bb5f2112208b6efdababf664f2ba1fbbefbbbf2bb6f4b6dfdabaaf663f2ba0f21dbbbb09a00220e0bb4f9a00a0a10010080e0500da0e1aba9f4e1a662f1a000a00b9ff0e0d0bbcf0bbafbacfbb8f220bb3f8851bba8f661f2b9efbbd1e1bbbb1f0e6ba6f69a9a7733224a4a22dbbbb031e0221e011010e0da1a1e00a0a1e1a65ff1a2e00ebbd119bbb0f9bba5f339b9b65ef9b9a9ab9cf0022dbb2201bbb8cf8b6cfdaba7f65df1b9df2bbd11bbb8bf9a9a01134a2115bbd1ebb069960110077119bbaff9bba4f07b4a0bbdbbbb2e0300a0a10010080e0500660994e1a65cf1a1e0180f0e0bbdbbbbd0ebbd00bbb8af339b9b65bf9b9a00bbbbdbb1103031e09bbaef9bba3f65af9ab9bf9a1d0dd7a7a0d2c2cba2fd0b7bfd8659f5b9af006ccbcbddcb9cb9cbcbdcbbcbcd3eca6060dcbbcb89f0ecb2eca655fca71c0d0ddcbcb0dcbbcd7654fca8b0e142fdd0e142fd0e142fd30180f703032e7655f2e70d142f142fb88f00654f0d00d142f142fd78b11e2c16ab82f6ab76f6a6a441eea1e81169960110506a2ad2a6a00eea0b96f1e8b96f2e81e2c96960e1010b81fb80fb75fb6ffb6efb78fd2a02a5d0884eea05c5c653f5cea8d8b90f88b84f83bb7ffb6df44eaea5c5c652f5cea,0xe1bb9f11dd1e15c5c684f5c1e1d0e87e10a0a1e172e13a3a110213abd6f7c7cd1122e11e11ef680f11ef2e100a0a20e172e1bd6f7c7cbd4f2abd1f1e267ffbcaf20221bc7f8dbd5fbd3fbcff67efbccf2bc6f419ad7c7cbd1f1122e111ef11ef67df11ef1bc9f110a0a0e1005010e811a1a8b8b3e103addddaabcefbcdfd67cfbcbf22aabc8f257cd7c7cd1e122e111ef11ef67af11ef110a0a1100e11a2e12e7cd1111ef11ef679f11ef1e1222e19a1e10a0a11d1fad1e14a0e12100841150119167e111ef11ef678f11ef1e10311dfa12a11d1fafad11ef1161128e111ef11ef677f11ef11e06a2c2cdd2c2c1163e1d11e5108a54e102c2c676f2c12e24e1a674f1a2211010500883e1a4e0672fbc3f89a9a6e288242252022922610102122270fb8ef2e201b1b671f1b28e1b20010e226ffb8df22001b1b670f1b6e2d21e5200e1b221aaa220d26b52e201b1b66ff1b2110a0a1e210118814115102291162e10225e10a101b1b66df1b2e211221e11b1b66cf1b1e24e10abe21dada175e1bc0f111e1b66bf1b3e21008181151022bc1f18b11da11a110e20e1bbff1e10a101b1b66af1b5e21d14e51]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_9 := dS 826 [0x7264d71403727140f03f373827122e4030827122e4e80308482122e403738e92140b0738e92bc145008e9219c450738e9219c4500838e9cb1450738e9214080743de92140807d8e9214037d8e9214080308e921408c2d0308f23f21408037c8e92140807e921450fb7c8e924b1407c8e91c145073868e9214500868e921408030868c8e924507e921f84507e92a914037c82f2145037e92145050d7e92148b037e9b1d145037292f214503723ee9214507e92147b03771de9215037dae9145037492f214503738e9218145008e921814080308c8e92184507c8e92181450081ae92145071ae9218145008e928818140308e921095037e921810950308c6e2145037c6e218145030838e9271407c8e927140749e927140308e92718140308f0de927140748e921403748e927140308e927140a0d308e928814037e63f27140372148b4f0362744f14503721432df9037e0e2145f90308a52f214503727fd145f90308382145f90738214526e07382140b0587382bc14505808219c45058738219c4505808382144a0621408f90373821408058770e21403670e2140803721432d03643d214080587d821403587d82140803580821408c2d03580801e214080372fde1450372734f140363826b1450726b1408037fbd2145037292d6b14037c8214080587c826b14507c82d8e14507c822c1450580821450fb587c821450fb5808,0xd9d2714037271dc03638bb27140308bb2714e80308c8bb2714030868bb27140308bb271408930848bb21403722b2f71403]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_9 : LevelN true t_T 7 t_d_7_9 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 3035 2026 [0xcbf11ef100bfaf7cbe7f7cdbe9f6cafd7c11e8bf7f81eda1e8bd5f22bbef1e8b84f81eda4e0a21eda6c9fda3e0a20e8d1e820eda2d2d8e2552e241e824225201b1b9221abd4f2aa220bf5fb6ef4e201b1b6c8f1b2e2bf7f20e42be6fbd3f44b6df221b1b6c7f1b0e20e8422d0ae1b1e8bd2f22bbdf0e272f1b00ee5b26e847a47a4d7a47abe5f3e42254554455444e50222e4221a994047a00e50d0e82253e84e2b221a0e508220bd1f2205d0e51e1a04e205e2b6c6f2b552e00e40e544500453320e2c6c5f2c503e47a2e46b4d44139f6b6b1aaa0aa0be0f6bbd0fbacf2e6b0139f139f6c2f139f0e6bd6bd6b6bbe5f6b0d6b885540404456c1fd220d242200e406b6c0f8820b0bbbcf1e0b1e5b0223beef22aa50aa4d4aa1a1a991a2e5b0bbd1e4a3110111ebb450d1e602e9a70301e85e62e101010101e5d5e504a01ee56e08be6fbcffbbbf8b90fdadabe4fbb6f88b84f8be2f1eda696fda2e0a88d8d11dd1fa1dd808800221abcef1e1a03055200be3f2200d0e057e1a695f1a4e0d7c7cd1e111ef11ef690f11ef14a3e100501884106996e1d3e101010551e10101012e0d01e81e1a68ff1a4e01e800bcdfbbafdb6cf33271f271f68ef271f5b0044bd9f4d4d22008018e1a689f1a3e1bddf04e8012e01eda688fda1e1bdbf6e18bd9f9a9a687f33be1b22d0a210e210e4b8ff2e20e1b686f1b28d9a9a1685fd11bd8f4,0x311278fc2cf279fc26f33e9a2e322e31278fc19f8c08fdac27f02033277fc18f30e9a331e09a2e311033000a0a33277fc2bf276fc25f03310dddb273fc24fc12fd8dbc23fdb0dcbbcdcacadcbbcc17fca1e8b3ecb8bcb8b0991a1a991a0660cbcbddcbbcd708bcb033275fc16f1e3770e32115038842e73011773275fd78b07b1c15fc09f44b2cf3eeab19fea465f3b3b881e1dc0cfdddeaeadeab19f1eea1c19fc14fc08f88b2bf7e1d1e81e1005511c13fd1581dd110dd5c5cdc12f851d10c0ff585b2af0e511003edbc0cfdb1e107a7a3e5d8ad8add1e8ab29f3e8a6a6ab18f274f274f8aba8a2a8a464f8a8ad8a5588d8a8a2ad8a552a2a5d1d112ad8a8ad112adbdddbddb558a0e56b2edbb28f3edb6a6ab17f273f273fdb1a0aaaa00e50e7a2a52a5edb6a6a2a699601101152a6e81e5032231e3a0e5032203a2205d0e51e1a000ee52e03a0300220e03110100a0a20e080e0500660991a6e02e2bf7f224e8d4e80e1b221abd7f2c04f220db97f4e201b1b6d8f1b212ad216d5fbcaf9a9a0d82e24e1a6d4f1a221100a200100500883e1a4e0bb6fbbbb022bb5f2118b97fdad6d3f2d3e2bf7f24dadabd6f22bb6f4b96f1e2dada6d2fda1e0a7e2bfcf242be8f4b95f22dada6d1fdaae2bfcf240e2bebf4b94f221b1b6d0f1b221e422bfdf22bfbfbeaf2be8f4b94fdad6ccf2d21e7cbf9f11fa1124e124e111ef11ef6,0xe2b55a0e5dd1e00e5d0055d51a5f1e7a6a6ac3ef69960110ae50dd1a1a005a0e505a5ddd881dd0069960112e5a2e52b2b81af2b3e506a16ad6ad009690e1a1010e05a6a2e506a55046e53b3b02a2a002a2a02a00d2a52a52a52a2a552a2a52a52e2a2e51e2a0e51e2a550e02a2a00e4c22f6e2323220e422c38f2e255244c22fdad23210280fc36f20e122e1b31fae14d23d280f11c37f10e4c1ef2e234e2d1e244c2ff44c09f6e23232e8422d2e25521e4532e5330220e0530e233db0331e52446bc31f6bc2efc2af1e6bb30f5e6b44b1cf27ff27ff6b1a0aaaa06b6bd6b88556bdd6b6b0e450440322d322336b6b03200e4532e53e3221a9930aaaa0538833dc08f30e5b022081e34d43220330055333e227ef20a210e210e4c1df20a0a22b2ff8e2322e31135e10e30e81e100553e3115e35e1c2ff1c2df432119ad3db2ef3ab1bf32583221e31e19e35e10a0a113322e131e103e3131313130e10a6e1d0e18a53e1b2df3e16a1b1af27df27df160e105510111e32e1333e1210031013133e11e210e227cfc1cf5e2000a2e320023e326b5be203202323032023e3227bfc1bf106e32000a5e227afc1af5e20320232301103e21122e10e29e10a0a2e30e21e1be2031013130e103e21e19e213132e1330e131131e21e13e2131313131e13e22e10a4e21e19e2031013133e14c09fdac29f232103c2af3885092fc28f0320e,0x7ad000e7a5d5bb3e51e7a812a6996011052e7a1e50d7a7ad91a91a91a91ad7a7a0d0d05e2bd3e2b1e509ce51e02e3b827f3b3bc44f6a40d06ad0826fc43fc3cfc3ef0d004af081f81ff081f0acf0acf81ef5adea0f7f0f7fd1a5a4d5a81df5a4002b2b81cf2b5c45f8a8a55a6a6a1]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_10 := dS 824 [0x7140308274d7140893085dd271403727140513f37384821403740d4821403748214033c748214e8037c8482140377c48214037482140334d74821914037494821436494821403748218143648218140374827914064827914037023f482140374821403b648214033b74dd482140374821408937d6e4821403748270d1403738482714030840d4827140308482714033c08482714e803087c48271403084827191403084948271437494827140308482718143748271814030848f0d2140370dd48214037482140310e748274d14037277914062779140374827791407482779140308271403b648271403b7482714033b084dd2714037270d71403748270d7140308a9d2714e80308a9dc827140308a9d6827140308a9d4821403727140c03f3733e2714037223f27140a0d3082714036e372714036ea0d30840d27140a0d3082714e80a0d3087c27140a0d3082719140a0d308492714a0d37271814a0d372718140a0d308482140a0d3768d271403768d27140a0d308382881403740d2881403728814033c728814e8037c8288140377c28814037288140334d72881914037682881403749288140372881408937d9d28814037288140300e72881dc036d82884036d828814037382887140308288714e80308c82887140308682887140308288714089308f0d28814037288140310e74828814364828814037288140a0d37,0x2718140310e0838274d7140738274d7140308274d71403c7274d714e80308c8274d714030868274d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_10 : LevelN true t_T 7 t_d_7_10 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 3159 2502 [0x3f7a1eaa289f2a2a0bc77f0bc72fc08fb6cf0b83cf00d6a6a1e0b0eaaddaa0aad0d7a7a2e08a4e07a0dd06ad6a002b0e1ad1abe06a0b0bd0b7a7a1aaaaa0e7a0d7a7a2a0e7aaa6edbdd07a7a0c88f0aa0d6a6a1e1a2e0288fce0dd0b0baad6a06a02a2a0bc76f287f0bc71fb38faa7f0b83bfddaa7ad7aaaaa01e0b1a6a6a3c3caa0aad06a0e0281f6a4e0d7a7a6a6a1e1a0e082e06a6a7a6ad6ad00d0b0b6a6a2b0e0b6aaaaa0e6a0d6ad2a2a0bc75f44d6ad6a6a56a0b37f6a0b83af7ad000e7a5c55f0e5c70f3e51e7a6a6ac5af2b2b7a1a0aa7a07a7a0e50e06a7a7ac65f7ad2b7a7a1aaa7a7a0e00e7a5508a0e56b6e5d7a7ad4e2b1ad7a7a0d0d05e2bc4ff0e2b55c6ffce56e047a4d2e2b441a0e50281f09ee507ad7a7a1e41e1a054c2e0d7a7a0d441e1a0d6b6b0281f281f0093f0e1ad1a9e0d7a7a03c6a6a1e1a1e00e3bc61f6a3b3b5cc54f406ad0dc60fc58fc5af0d0c56f82a8805cc53f285f2abb6c52f282fbbd2a6c51f281fd7a284f8d1a283f2a4d6c50f4d0e0112a0e5282f2e511e7a6a6ac5af2b2b7a1a0aa7a07a7a0e50e06a7a6ad2b7a7a1aaa7a7a0e00e7a52a0e56b6e52b7a7a1a2a02a1e1a06e50281f8e55e07add7ad7a1eba1e2a055a1e50d7a7ad0e2b1a2a02a0c55f8a8a5080f0e2bc4ff2b55281f281f8e5ddd7ad7add0e2b1a0aa6a00e506a7a6ad6ad4e2b6aaa6a6a0e0d6a52a0e546e5,0x802eeea2a2a1dba2ad0e2a8abacb7fcaefbabac62fc5bf5eba851fc47f2a2a8a9ccb6f2a7a1eba4e2a1bacb2fbadba2a288f2a52a52a8a2ad7a9cd2a2a8ababac5af0eba850f8a8a9c9c2a7a2a6994e2a02ad5a5a55a5c0df11d1e569960112e5a0e5b33f50f8f0f8f84ef0f8f52a2a1e52a0e52a2a584df2a2add02a5ca9f28cf28cf291f289faad4d7a4283faaca6f0055dd1e0cacf8a8a52a1e2b5283f1e56ac57fd2e6a2a16a82b7a96960010103e5d516cf6e51e2a6a6ababac0cfb70fba84cf28ff6a6a2a6996010e290f2a2a02ad2a2a8a8a28ff1e6a0158969610100e2a02a0ca4fc59f28ff28ffc0af0d028ef84bf2a2a8aca4f8ad7a28bfc58f2a8a8ad2a2a0bad2a1100101288f288f2a0e0281f2a2e0554e00e2a02e2a2e0283f2a7e04a0badbad283f2a04452a8a2ad551eba3e2aca2f2a2a5ba847f2a2a1e52a2a4ca2f545c0bf56a6a0f9f0f9f846f0f9f5513f0e5d11c0af1e5699601100e502a2ad2a2a845f07a0e6ac94fc8dfc8af6a3b3b6ac61f28dfc79f44c09fb6df28df844f28cf0e6a0e28df1a0aaaa6add6a06ad07a6a1e2c7a7a8a0e7a6b2edb6a6a28cf1e2c1a0aaaa5edb0e7a6a6a0e7a6ad2c2c6a6a2b0e2c6ad6aaa6a6ad6a07ac8cfd1e7a6a0e7a4dbddbdb6a6a55edb6a7a7a0e6a7a7a0e28af1ac89fc81faa0aa0c7bfc7af28bfc60fc5af0c65f028afc78f285fc74fb17f0d028af84,0xa6ad6a2ad2ad2a2a5a2a5ba859f2a2a82a2a6a4e2a5a5a1e2a50e2a50e2add2a8ad8a2a2a551eba1e2a5a5a2a8a8addc10f8a8ad50e5a0e0f8fba5a2a2a5ab3af5a0f8f0f8f858f0f8f5a1e2add555a5a0e52a52acd9fcd3fc61fcc7f852a2a57a7acc6f152a2a52a55badba2ad2a52a58acd2f7ad5c6cfcc5f1c60f2a52a5cc4f80150e2a0cc3f1bad52a2a52a0d002a2a07c2a52a5cc2f1100112a2a02a1e1a6e05e2a0053e02a02a002a04ccffcbcf4a052a2a5c67f2a2e02a02a1e1a4e055e03e2a00500e2a0babad02a02a52a5ccefcbbf04a03ebac0ffb74fba855f52add2a6a6a2eba2e2a52ad2a2a112a558811e2a80e2ad8a008a8acc1f8acbef8a8a1e02a5d6a6a5080f0e2bd2b55288f288f2e5d0e52a6ababadbad1eba5e2a5e8a290f3e2a8a0e2a5588dd002a5d6a6a1e2b57c4e5cbdf881cb7f1e05d000e294fbabadbad1ebadcc7fcc5f3b0e294fbad2a2ad9c2a3b2ac5ff3b1ebafafa2a2acc1f3bd2a3bb39ffaaa9ffa0e294f854f294fba514f2a2a3bd3bd3b3bfa2a2afafadddd0e294fba2ad2ad2a2a5810699601102ad8a3b8a2a3b9cc5effafa2a8a0290fd2a0c0effab72ffa294f853fc0df8ad0e8ababacaffbabac64fc5df5ebacbefbacbdfba852fc48f2a2afa3b1eba2e2a8cb6f0e2afa2acb3f2a2ad2adc63f2a52a52acb6f2abe5cba2e81badbad1eba3e8293f2a7a2ac5cf7a2a7a2a7a0e,0x7cf00e296f865f296f2e0d15fd05fbacfdfcf4f1eba1e2a002ace7f0d1ad1e1a0283fd1bf1e06addd6ad6ad296f6a6a1a6a2a6ad1bf6a0b3ef6a6a0296f864fd14fcfcf006a6a44d8a8a6a2a2a0e296f6a283f6a56ad6ac7ffd6a0e14bf1ad2a02ad1e1a0d0d014bf1a1ad1a0281fd1bf0c12f0b7bf00e14bf863f14bf6e0d13fd04fbacfbfcf3f1eba1a283f2a2acedf2a3e283f002ace6f0dddd0e14bf1add2ad6a0cedf6a2ad8a8ad2a2a1e14bfd14bfdba6a6ab3df0aacf014bf862f422f5d5d12fcfaf2e283f6a05052a802a0e294fba2add2add1e294fdd0bfd09fd0e294fbad2a2adb3cffaaabffa0e294f861f294fba517f2a2afadfadfac5ffc64fc5df0eba2a9c0e2afa2acf2f293fcf1ffafa2ace4ffa2adddd0e294fba2ad2addd2a2acd1f6a6a50e294fba7c2a2a288fc11ffab77ffa294f860fc10f8ad8a8a2acf2f8acf1f2ac5efc63f9cfa1e8a2a2a0e8a0e2a7a2a88293f8abacd5fcd4f1eba1e2a1e8a2a2a8acf9f8a8add5e295fbad2a8abaddbaddbadd1eba1e8ab3bf8aaaaf8a0e295f85ff295f8a516f2a2a8acf2f9ccf1fc5cfc62fc5bf0eba2a80e2a82a8a2ace3f0e2a6a8a8acd8fd8a8add8a4e295f8a8abad8a2a8a2a288f8a288f2a8a8addd8e8a9cd8ad8a8a2a7a7a880eba85ef2a8a8a2ac5af0e2a8a2a9c9cbacdcfcdbf1eba2e2a52ad1e2a8a2ad281f6a6adbaba2a2a080fbaba2a2a6,0x4a00d110bad2a85cd3f3b83bd4ff0e3b886e3b880e3bd3b2a9c3bcc7f88d50f6a80d02a9c083b1e7ad1e7acd2f7a80e7ad4df7a0e87eea3b0dd4efd4cf2a028ff03e7cd829cfdd1a288fd29bfd0ddd4dfd008a8acd1f0e507c2e59c9cccdf11d2a006996011005a5cd1f3e502a1128ff6ad0096961010e05a6a2e506a55044e58a0e6ad3cfd35f6ad21fc15fb7ff8a8a29af871fd0bfcf9f6ac61f8428bf0e6a0e29af6ad2a2a6a56ad6ac9bfd6a8a6a8a8ad2bfd20f8a8ad0af8a7a7a886a6a28bf1e100f8ad2a2a1e8a52a8acd1f0e8a6a6a0e8a6ad100f100f6a6a080f6abacf6f6a2a8a8ad8ad8ad34f6ad1ffd8a8a6a6a5a3e8aca1f8add09f8a7a7a846a8a8a0e6a8a8a0e299fbad2afd1ef2ad2ad19f8a8ab18f5d5299f870fd08fcf8f28cfc60f52acd8f2a888a2ebad26fd1dfbac14fb7dfba867f2a2aaa2e2a288f2add2a6ad6a2eba0e2a52ad580e2a80e2ad8a8a2a8a8a008a8ad07f8a1e02a2ad6a6a8a080f0e100fd100f8a8a288f1e8a52a8ad0e8ad2a6ababadbad1eba2a2a0e8a0e2a5e8a290f1e2a298f1e2a7a0e2add2a8a8a2a288f0d25fd1cf02a2ad6a6ad19f0e297fba8a8a297f866f464f5d5d06fcf5f002e288f2ad2a0e296f1a2a02a1e1a0c13f0b]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_11 := dS 822 [0xf1403746d271036e4d2740362763d40362763d140372fd2140362fd27140372e4e1403654d7140362714e803c7382714e807382714e80308b5d2714e80308e1d2714037e1d2714e803082714e8085d30827ac14e803084dd2714e80308952f2714e803082714013e372714e8013e30825de714e80308c3d2714e8030827140aa372714e80aa30838c827140308c82714e80308272c1403727140fb3721c7140377c38271407271431d03727140f2e3727173d03656e271403727143ad037382719140738271914030827191403c7271914e8030811d271403727140fcd37271cc4037386827140308682714e803086827194037271f8406271f8403727140fa622b71403740d4927140308492714e8030849682740372714050d37492714050d30849271403bae0843e27140372b1d71403727140a4d372714e808930871d271036da714036da271403738271814030840d2718140308271814033c08271814e80308c827184037271819403727184089371a27140371a271814030827181403b4d0827ac14037271090362718109037492718403727110d403738f0d27140308f0d2714e803087cf0d271407f0d27191407f0d271914030849f0d27140308f0d271814030826de71403727140d03f372bdd7140370dd38271407271416e03727140be4f372718ee036e52f27140372714e2e037271914010e74927140310e08,0x2cb714037382cb714030840d3827140727edd1403727934]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_11 : LevelN true t_T 7 t_d_7_11 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 3420 2178 [0x4a006a6a0011011e0881e0d25fd1cf8e04ad0066d6d0e6d69f4a283fcedf6a2a6a6a446a6a0e6877fdd1e0d1af2a1fbbbbc18fb8af2a2f876f004a8166996011050d80ebb00c16fd1e02a2fd68fd24f2a1f2a1f4a010bb4a002a1f002cd67f289f0d23f87add2a1f01060e1ad1a1e0d19f7e0500d0e0dddd91a91a6691a606060606060d65f0d5af0d18fcddf0ca5f29ef02a0f0e1a29ff0990c17f0b89f0b3ff0abcf0d1a9873f96e0d0e0d0d0d00e61e1ad22fd17f1e1a0e090e029ef29ef5e04a0e0d1bf6a6e0d04a050e03c3c00c16f1101550e609873f93e0d16f05a1e052e0b88faf7f6e03b7a6a52a2a552a52a7a7a02a52a2a4e02a7a8800117e02a02a0e02aae02ad64f0088004e81e10100e2a5887a7a00bad2abb854a0087a01e2c7a7acdcfcdbf0e7abb7a51102a2a69960111e7a858edb4e7a2a2a2e2c6a7ad4a6a1013c6a07a7a86a80156a06a2a6a6a48edbcdaf5101f3e7a6a6ad69960110086e2c872f2c1e512a5cd9f3b88eaea113b2ad2add5ff0e829df29df3b3b0eead8d5ff1e8d2e800969600101085cd8f0e505acd8f1e5086e51e8110096961010e05a6a2e506a0e5046e55e891a91a2e101010101e5cd7f5e508ce56e00e8d5df113b3b6a2a6a6a441eea1e81169960110506a2a290f2a6a00eea03e81196960e101088cd5fcd4f2a2ac65fd2a02a5c65f0883eead3e1010e00e2a8e02ad11058,0x846a6ad2ad80fd89fd1c89fd8af808812a4fd0e16a12a1288fc88f2a1e1881100e129cf2e61d8bf1d1e65e4a1e19c2acb0f2ac87fc69f1e62a11d55ffafa4ab41f1abdf10e6883f66e1c4bf2a2a1d11d1e60e18101e64e102a11d55f9cc86f2a110fafa6e102e86e62e86e4a1e8293f2a7a2ac85f7a1e6884a02eeea2a2a15ac84f5a5a1e105510e61e1002a2a1b05f166881f611e2a11d2bf7a8d86fd89fd2af128cf86ad6a2a6a6a6880f4a4a0044d88f1e6a5a5a2a6ad79f4a2e6a114a82a3f2a3f9696001010dd66f8080d29fc83f16cf16cfc1cfb8dfc1af0d02a3f87ffd30f001d66fc83f16cfd2ff16cf007a80e6a2e016cf011e1a0e0500884e0d28f0e0c1af11050106996e0c1bf06a6a0a5f0a5f87df0a5f0e02e6a101181e64e1d7af0e2a110ceffc82f28ff28ff3e1dd85f5c28bfc81fd84fea6a11d5e4a2a12ad53fceef2a6a2ac80fc68f994a1e1b40f6a6a2e1c4af2a2a100ee687cf0e616a11d5e69e4a2a12ad51fcecf2a6a2ac7dfc66f1e626ef26ef4a2e16a1501f6d1e62e12a1c49fcebfc7cf441e1501f6a6a11e6879f63e1c49f2a2a2e10015687cf610e61e1002a1011d7cf5cd73f5cd6ffd21f46a4a010dd77f2c2cd6efd20f87a04a04a4a0d64a0d7bfd2cd72f2cd6dfd0d1ff46ad004ad76f8104a05cd6cfd1ef28cf28cf110e6d6afd26fd1df2a2a2e289fc19fb8cf6878f006a6ad4abb4add,0xba8b0f02adb1f3b0dc56fd4ef2a5cd2a6feadb19feab16fb24f3eeadabfea115896961010dd2a02a5d0d41fc99f048f048feaeab16feab13fea0c7f0c7f8aff0c7feaea3c3feac3bfdeaddb16fea8aef29dfda5f6a8d2ad2a102a1f1d1da4fda2f0116cf18dd66112a1f1103e60110d40fd3ff2a2ac98f1ebb8085c98f0b46fac3f6889fb43f0d001116cf6ad5e61e4a10e6a4a4a16a6a86a80856a0d3ef6a2a6a6a44c1dfb8ffd6a6a0b45f6a6888fd3dfc95f101f101f1e1b43f6a6a10e61e100880e1b44f166886f611e2a11d3cfc94f88eaea112a2ad2ad2add9cf0e829df83b0eead8d9cf1e8d2e800969688001010d3bf0c93fc92f02a02a0885eea1e8110096961010e05a6a2a02a56a06a6ac91f6a0445eea5e891a91a2e101010108111ad3afcdff1aca7fc90f1e1a0880aeea5e00e14a4a16ad38f6a2a6a6a441eea1e83e60110506a2a290f2a6a00eea03e83e6880e1010d37fd36f2a2ac8ff298fd2a02a5c8ff0883eead8dfd7cfd93f11d73f88d35fc8df883b3b2a5f885f465fd90f11d4a4add73f4a4a1d8bfd2ad2ad88110101100d129df114a2e1d7bf0e1d72f11d12a88d34fc8cf1e83e129df01e10101d1100d33fc8bf7c7c114a3e1006991e1002a2a8e100d19116161e18100e6a05a12a115106a6a44d1e151e1d3e10101016e0d32f05a1e051e0100ac2f023f023f884f023f2e0d8df6ac8afd8bf,0xd4afc9ff441eea58106996011002a2a0eaea6a6a0c8f0c8f8b4f0c8fea518fea6aeab19f8c1ef8b3fdd01e6a44eaea2e6a8dbef83b0eeadbdf6a8d1e102e10101010e0d48f9e0551102a557a692a6011012a2a7a882eea2a2a0e11e82e16a1d81f1e8d47fce2f6a6ac9ef7a0e8ceea3e2c6a6a92c1190e2c92eea11e85e61e8cf6f2a6a2ac9df7a1e600eeea2a2a1ae4a184a4a1e16e5c6a6a1a2e101010108110d46fce1f6a6ac9cf1e1a088001eeea5e03e101010102e10101010e0d45f01e81e059e06e5c6a6aba8811d94f116abad7ff1ebaceea2e1d57f2e857a6a6a5a2a7a2a7a2a5e80eea0e2a1e8d57f82a2a6a2a7a2a7a2a7a0e82eea2a2a102a1e8506a6a569965e82eea01e82e2b6a6a1a2e1010101051105a5e508ce56e06e5c6a6a2c2e16a1d7ef5c5c12c1e8d44fce0f6a6ac9af1e2c7a0e805eeea6a6ad8d111e6adb9fd72f1e6a7a7a443eea88db8fd73f6a6a3b3b44b19fdabf2a9f8b2f1e80e6a8811dddb7f1d8afda4f02a8fdb8fdda6f0d8ef0d42f2e016cf1108011e1a8e0dd0101db6f298fd73f0dd76f115cdeaddb3f2acc4f7a3b3bd02a2a7f2a1128ff015892a2a62e2ad56f0e2ac6bf2a2ad2a2a]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_12 := dS 830 [0x300e08482881814374828818140308288181dc037d82184036d821814037d8288184037382109503740d2109503721095033c721095e8037210908036dfe2109503721b9e0950372175d09036c8210950377c21095037210950334d721910950372109508937d5d215036382181095030840d218109503082181095033c082181095e8030821810908037c62f21810950308218109503e13f08b62f21810950308218175d09037c8218095037c82181095030821810950334d0821819095037218095089372181095893721810950893081a210950371a218109503088ed210950372109503b4d7218109503b4d082ac1095037682109503768218109537682181095030828810903628818109037d5d2181503721810930d50308492881840374921809503721845050d37496821845374921095037218145050d308218148b037c87a2184503087a218450893081a7a214503087a288140377a21095037229d181450308218122d5037382110d4503082110d45e803082110d40803721874f450372107d40362107d10d40372110d30d5037c82110d4503082110d45089308218107d4037c821810d45030821810d450893081a2110d450308682110d450308288110d40372110d09503727bc140373827bc140308382719c40308202d1403638202d1403738202d714030825b14036275b140373825b1403738275b140308,0x28818140893081a288140371a288181403088ed288140372881403b4d7288181403b4d08288ac14037682881814376828818140308d9d2881814030828818140]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_12 : LevelN true t_T 7 t_d_7_12 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 3521 2308 [0xd7a7ad4e2b1a0e505a7e57add5f7a7a1adcff1add4f1e1a004c00ee56e0707075502b0e7dd6f700d0e086e0776e0bc00e70707070090e0d00670e073e0770e0dcbf70409f1e08d68c9f2aef3b9df07b0120077b008b7711004d68c8f42703c6f0e0dd3f0e0dd2f0e0dd0f7a7a0dcff02b0e1adccf1a0e080e057e0bbd68c7f2aefb9cf4d68c6fd4009bd9b8c5fb9bf07b03100702a2ad68c4fd9a07b012007c23f7a7a0aa5501e2adf8c3f2adf5e0d16f0e05a00d0e0b9afb48f6e0bc00e8bcbcb06caca0090e0d006600e96e08b8b01a1ad1a4e0da8f06a6a2a1f110188660e1ad1a1e0d4bf0e081e055e0d9af5cd73f5cd46a6a010dc2f8d8bfd99f406a6adc7f2a6a7a6adbbf2e2b6a6a1ada7f7a7a0d8ff6a6a1e1a00e505a7e502acfce55e07a7a0e6ada0fd98f3b3b6a6a2abfd44c22fb94f2abf8b8fdbbf0e6a0e2abf1a06ad0290fdc1f6a06adc0f2e3b5cd46adc1f02a6a8a6adbaf2e2aaf6a6aba2ad9ff8a2ad97fd95f2a6abad82f1eba2ad62f8a2accafcc0f5a2a6a2a5c6df1eba80e2a82ac21f8a8ab93f8a8ab47f6a6a8a0e2aaf8b7f2aaf8a519f2a2a8ad2a2a8a0e2a02a19c9c2a5810692a62e2ad62f8a2a2ad58f2a2a6abac6df5ebac20fb92fba8b6fd2a2a0c4ef2a2a8a8a0e6ad9efd96fd61fd6a6a88c1ffb91f2aaf8b5fdbaf0e6a0e2aaf6ad2a2a6a5dc1f6a8a6adbff6a8cc7fd61fd59f0d6a6a,0xcb0d2e02b3f1a6e06ccbcbdcbd91e9bd2e9bd9690e1a9bdcb6cbcbdcb00ecb09bd67f5ecb1c02b2f002b1f009bdf0fdadd1c1a1a0e02b1f0d2e0da1a3e0ca00d0e0146f0dd066146fd6d6c2e6de9f8c4fdd6cbdcb6600d060e961a1a990e608b8b01a062e0deff0062e03e69061c006146fdeef66cdd01c6cddddd1ad1ad29ff29ff1ad1ad1adeffdeef1add1e1a0d0d0d18fdd2a0f2a0f2b0f1add0c24f0ba2f0b49f0ac6f0de8f1a08c3fde7f6e0d0e0d0d0d0dd02b1a0e0d22fd17f02a0f1a0d0094e0bcbc0d0e0d0e0dcbcb0d0bcbc0e0d2e0ca00dcbf1e061a1aca1a1a001a1c0bc01f9f09d083f71e1a6a0e0d1bf6a4e0de6f6a6a05003c006c1a1a06c1e1a0e0de5f6c6c0e09006e3232322de4f160fd1bd1e23e01e4a22de4f0e00e4a06c1a1a06c3e1a0e0de3fcbcb060de2f00991e1a064e0330d160fd66f32122016cfc83f1bd3a03002202aff1e032203a0080e05002b0e1ad1a7e018ff8bff16dddf2d48befd16ddcf8bdf0019bddbf07b11a1a422f0e1a425f1e1a8bcf1a0e0ddff7a7a0457f02b0e1addaf1a6e01c1c4e1a409f1a0ddefcbcb0458f2e07b1a5e018dfd05afd300311c1c0d0e0d0e0dcbcb040ef0090e0d0061a0991a7e0234dd9fda8ccfba0f07b02100712208dd8fda8cbf077b03220aa2205a5a0e05002b1a098caf91e0dcdf6e0b9efaf8f6e02e301222e06600e94e01e3033e0180f0e0,0xd1aca0ddddbe90e29ff0e91ae4ef0e49f0e0cf0e43f03e9029ff29ff06eca1e96e0152fd152fdcb1e62b2f662b2f2b2fc27fba7fe3ef8c9f00e1df6c6c6d060e961a1a990e608b8bcbdcb1c1a1a0cb4e060e19f6c6c2e02b3f1a0991a7e06c66e18f91e9bd0e9bd9661a9bd660ecb0e65ecbdd1c1a1a00cbcb1ae0bf1e1a060e10f6c6c5e1a6e06cb6d0096966d606c6cd6c0969661a8f61a66147fd660e6c1e66cd68b66ca6cbe3df8c8fdcbcbd2ebc909d0dcbcb0de9f0d0ebc00d6bf006eeca5e1a0997e2bfe1afe12f15bfe04fda01c6c0de21f9b9be03fda0d06e1df1c1c1ad1ad0e2afd9be11f9be02fdad00de20fe17f60e18f02b5fe01fda1c1a1a0e32f006c6c0dedf1e0e1ff0e15f0e0efe0df002e29ef002b1a6e09e00f9b01c9b1c02b2f02b1f9dfffda9dfef6dd01c2b4f1a8fd1a1a0e31f0e0e28f0e0e1ef0e14f0e0cf02b1a002e29ef7e0152fd152fdcbcb66152fdf3f66c26fba5fdecf8c7f006c6cd152fdd06152fd6af152fdfdf601cd1c02b2fd9bdfcf6dd1c1a1a02b2f006c6c00cbcb1ae0bf1e1a0e0e13f1e06cd5e6c147fdd6cd66147fdf2f666c6cdebf8c6f0e61a1a01e6d60e0dfbf0060e060e01c01c1ad1a60147fd69fd147fdfaf6d0dd0e155fd1a1a155fd00155fd68fc25fba3fdeaf8c5f00d6ccb6d155fd1e155f1a1a996066008b8b1e0155fdf1f9b01c2b2f0cbdcb1c1a1a0cb0e00e,0x3e0d19f9e0500d0e0aa1ad0e1adeff1a2e0e6cf5e01eaa50aa3c0aa00b0bdeef6a2ae6bf2add6a3c0e02bdf9fe80fe67fbb289f02a1f2a1f7a289f289f002a1f7a7a0e02bdf8fe7ffe66f8d0d7a7a02b0e1adf7f1a1e0d0d014bf0e1ae76f1a00e65fbe0dd0e0e7cf5e283f0d2a2bdf6f14bfe75fe64f2add06aaa0d0e0d0d7a7a0c76f02b1a029ef29ef2e1add1a1a0e63f0095e04d4d2e2aff441ad0d0287fe6cfe6bf2aff1a1adedf1a0c2af4bacf1e400e2aff8e9f2aff0425f00dcdf00d0d02b7f44e6af41e1a05004c3e0d0d0dd04d41e1a0d6b6b0aa0093f0e1adf5f1abe03c3c2e050e0800d7a7a0c71f02b0e1adf4f1a00d0d0dd02aff0e1ad1abe0d006a6a0e052e0cb0e6c15bf15bf6c6ce59fe57f15bfe53fe4cfe48f15bfd6ffc29fbaafe41f8ccf2b6f6ccbcbd06c0e96c1a1a996066008b8bcbcb6c0e9be5df9be52f9bd6ef1ecb2b6fcb0991a1a991a0664ecb6c6c0ecb6c91e9bd1e9b6c6c9cb9691a8fcb1a9be56f9be51fdcb6cbcbe13fcb09be47f9bd6dfd1ecbca3ecb6ccbcb0e6ccbcb2b5fe5cf909061a91a2b5fe50f60602b5fd6cf8b08b0e40f8cbf6cd6cdd0d01e91a91a91a91a02a0f1a1a29ff0e4ff0e4af0e0efe0df6ce44f6c00df5f0029ef1e1a0c28f0ba8f0b4af6c6c1e01ae3ff1a98caf92e0dcb91a95e1a991ad6c6c4e1a06600eca0dd90e1a0e91a0e91ad6c6c8e1a60601eca1a0,0xd1aaa0d0bdfafd2a44d0dd00e85fd00d1afe81f2b8fe77fe69fe68fc2bfbaef2b8f8eaf00c98f6a6aaa0e2b8f1a0aa7a00ebb0c23fd1e0e85f2b8fdf1fd24fe72fbb289f0bbbbd7a7a0e08a4e07a0c93fc92f02b0e1ad1abe06a2c2cc8ff2cd2c7a7a1a7aaa7a7ac9cf7a00e7a02a1f7a7a008a0e7a6b6edb289f002a1f002cdf0f2a1fd23fe71f8dd002a1f0c8bf02b0e1ad1a]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_13 := dS 834 [0xfcd37218450a4d37c9245036c921845037c9214536c9218145372181450a4d308218145e889308218147b0372181408893771d21815037c92145037c92181450308da18145037da218145030840d1a2145071a2145e8071a214080377c1a2145071a21914507239d140361a239d140371a2bc14503082e6d1450371a2e6d145030840d1a2181450081a218145e80081a218140803081a2181945071a218145893082182c1450308239d18140371a239d181403082e6d1814503088ed382181450088ed1a21450721814531d3721814531d030821810e2f5037218edd450372181453ad0308218145e80b4d0821814103f037218140803b4d0821863d4503721819450b4d7382ac145072ac14503c72ac140803711d2ac145372123d50362ac123d5037e1d2ac45037573fac14503719b45036ac19b45037219b45037382ac181450082ac1814503c081a2ac145072ac1450b4d711d2181453711d2181450308218123d5037e1d218450371819b4503768218194537681a218145308386821814530868218145e83086821814083768218140803086821819450308681a21450308682ac14503082181f845072181f84503082181450fa72a9181403722b181450308382881814030840d288181403082881814033c082881814e80308c8288184037c82881814030828818140334d08288181940372881840893728818148937,0x17e214503717e218145030838218194507218194503c72181940803711d2181945372181945fcd3738218191450082181914503c08c8218194507218145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_13 : LevelN true t_T 7 t_d_7_13 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 3733 1923 [0xfd121ebaf30e038e0eb9f001e30a0e31ebb030e0d9a018e0eb8f002e16e05e1000a01d11c00e37c7cc8bf223fe10f4a02011c1c0300330e03cbcb0eb4f0090e0e87f0061a0991a7e02e200e22e04e20e00a1c1cdd1c2e0300330e0d309ad9a00eb3f002b9f0e0e86f00180f0e1ae0ff1a5e015e06e1010e85f02a109aeb7fc8af9a202a10011c89f02aa1ae6cf1e1aeb6f4e1ae0ef1a4e0aaaa03c3c0aa2e3a2a3a3ae6bf2a0b0be0df2eb2feb1f3c3c2d11c00137c7cc88f6e0bf2139a0bb2d32ad2a0e3bbeb0fbb213a106d21d39a0bb214cfd0e131e4a334e14cfc87f14cfe84f1e6e0af6e06f63110e368eef424f1dcef1102e3113fac86f6e09f2111ebbd9a0e69a9a121e4a1e9a111ebb8c85f7ae83f1e6e08f6e05f6224e9a14a0e04a1d1103e6e07f61e0283f283f2e081e054e05a5ac84f68b001218edf17e9dfe8cfe89fc8af28dfe04fd21f446a0dde90f2c2ce03fd20fe74f80d07ac98f1ad1ad0e9cfd2ce88f2ce02fdd1ff44d00de8ffe8afc89faa0c8ff028afe01fd1efe73f87a7aaaaa159fdf3fd26fd1dfe82f159fe79fbbbbc2cfbb0f159f8ecf006a6addddd00b0bdfdf2ae6ef289fdd289fd0bdfcfd2ae6df8dd289f006a6a007a7a0c88f2e0c9cf1e0d25fd1cf6e06ad1e6ad6adaaaa158fdf2fd6adcedf6ae7cf158fe78f446a6a158f8ebf0eaa0e8ef0daa0e1adfbf1a0e0daa0e0e6af1e0aa2e0,0x90f9be21f10e0ebef0e0161fe8ff2c0fe20f020e72f00eb6f2a1f2a1f2bffe1ff0bb3222e36e01e30e03de8ef02a7b0331bbc98f6e1df130033037a7a0eb5f02b0e1ae1cf1a1e0d0d1e081e058e02befe1bfd2a1f2a1f307a2bdf2bdfe8df78b4a01e9a8f3f9a78e8cfdae1af1eccf33ecafbb2e0210bbecbf3e00e9aebdfd9aeccf9a9a00221e011000a0a20e0c93f7e0d0ebb01e2d21008c92fdae19fbb09a00220e09a11010080e0e8bf0061a0991a7e02e300220011013e00a0a1e07b022118c8ff6e18fd03008e8afdae17fbb09a00220e09a11010080e0500da0e1ae16f1a7e02bcf0300e71f30087a1be15f3a0300220e0311010080e0c9cf00da0e1ae13f1a7e031ebb09a0e03016e0332bafd73f333b0e32215cf8f2f33ec7f3ec1f1e34a5e32ebbd72fd33117a0e3221e9a33ec6f39a330032e00e31e02b2b0e1aec8f1a4e0500ec5f0e00e16e0110a3e35e9d3e9331e1a03cbcb3eb4f3309900d71f000eeca1e92e00e30e00e32e061a3e0ca00ec2f0e02e2024e00a000e30e03012e02bbf1a0caca1a3e0180f00d33d33e2b9f1c33d039a9a38b331e1a0307073302b9f2b9f00d0180f77d7039a9a3eb3f3302b9f2b9f1a1ad70f1e1a2e00e34e0eb9f0e32e0180f0e1ad1a000a1e0d9a2b9f031101220080e05006609975e030707332e0180f0e78eff75e02bafe89f15cfe12febcf22ebbfd4ad9be88f9be11,0x2233a24a4ad2e2c2f2c5fd0e2c5f62dd23a3a32234a4a2e2c2fe9af2c2fe99f1e2c5fe27f2c5fe26f2c5f2c5f8fffde1f2dd1f233004a4ad2c2fd2c5f222a1104e606e4a010100e12e00e68fef62e1d11dd0e2c2f2a06d1e601100dd0e0ed1f1102c2f2c2f0e0e96f001e6e25f68e01cd64a4a0011032012c4fd7af31311028ffc82f6e46f0edcf1c81f3a0e0300222e0311010080e05001e6e45f67e03a00e3a0e6af1e030edbf3a4e1ae44f1a00e3a2e010e3a33121e4a3113112e2c3fc80f2c3fe94f228b18b12e69e24f2e68fdf63a11d2c2f3a2a3a3ad3a01e632234a1206e2c2fd79f2c2f2e6b4bf3a3a068fbf51af4a4a231131e01e152c2fd1e2c2f0696d1e63a3a4a4a1e207701c04a02c2fd78f12c2fe93f6e23f20e07be24f620110e3a33121e4a3113112e2c1fc7df2c1fe91f1e6e42f6e22f62211d62217174c7cf68b068faf2717108fdf62071033bbd77f9a9a3e30e09a9a3ec9f3e3002020161fd76f3d2c0f8f9f1e300a0a3e300bbbb03eb6f3e69f2a1f3bb3f2bff8f8f3e350388431a1a993032003ed3f0bb2e0210bb00ecbf6e0d00e30e038e01e30e0300a0a3e32e2b331a37a7a3eb5f331e1a00e50298f5e502acf01ee56e0330e00e3dd75f3bb2f2bef8f7f3e30e2bef3037a0bbbb303ed2f1e09bd75f9bd0bb3012bdfd2bdfd74f0113721104400e76011033778f5f773309a38f4fd2bdf0339be,0x333e4a1e9a2e3211503884300e63011007711bbe9ff6e2cf07b3012e3eb7f2c6fe9df2c7fe2bf0a0a2c7f904f3e3dd4e30e9b2e3d3d119be9cf9be2af5e9a330030300221e022033e0881e015e04e1006e100113e0110e0eb7f2c6fd7cfebcf8c8dfdae48f234a4a14a11bbd7bf1d8c8cfdae47f13300e18e03e303ce14e010e06e3232112c4fe9bf1be29f222e32232e3a432231e3a2c2f4460e25e420e2c5f900f2c5f23]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_14 := dS 806 [0x4f1450372b1d148b037214db4f03621684f503648e145036248e14503721450813f37214508f4f37b52f214503740d2147b0372147be8037c43f2147b0372147b03505f746e2147b0372147b0a4d37214080a4d3721408e88937d821408937288140808930840d71d21503771d215e803771d210803627a2f1503646e71d21503771d2150a4d3771d217b0367c2147b0377c71d215037214509ae372173d508937219147b03771d21915037293f2145037682450a4d3740dda145037da145e8037da14080367cda145037da19145037da1a2f145037cfeda145037da14503c13f7492fda14503701dda1503646eda145037da1450a4d37da147b03671dda1503601dda1508937da2140803721a2f14503701dda215037da2147b03771dda215037fad1450a4d37fad147b03671dfad15036218140b037215bd4503721815bd4503082cb18145030821825e4503721814c5e03746d21815037e4d21845037e2d2145037e2d218145030854d1814503721845085d372181450aa30840d218140803082181408e8030843d21814080308218140803e8d08d8218408037218408c2d037c8218408037c824b18403721845026d37c8245026d37c821845026d308c821c18450308c82181408030824b18140372145026d37218145026d30821c1814503087c38218145008218145f2e37218173d5037218140ae03721814080334d08,0x219148b037682148b03749682148b372148b050d372148b03bae72b1d1408037c82b1d1450308682b1d14503082c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_14 : LevelN true t_T 7 t_d_7_14 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 3823 2082 [0x7cec0f7ceaff11efe3cf0e4c9ff78b200212915f275e31e1bbeadf6e3bf229a9a3a0300220e0311010080e0500da0e1ae60f1a7e03a3a331221bbd81f3113111ebb4c9ef7aeacf220e9a1da9e3af0e9bda91e9a3a3a63a3113111ebb4c9df7aeabf1e6e5ff6e39f66e9a104a4a32120e4a1e3abbbb3a3a9a9aeecf3eeaf22bbd80f2e9aebff1e9a302115bbd1ebb0699bd1e9b1e3a0e20770eebf9bebff9beaaf9be38f24a007be3af62e3a331221bbd7ef3113112e9bc9af9bea8f0e9b8be5ef8be37f7229a9a17175e21e3112c9fea7f6e36f227b0ed7f21220048fc99f78b914f27e74f3887a1be5df330230e2e73f3228bf322028cf28cf1be5cf040042b2be5bf30037a0d004d220e042b2be5af404040044042e059e0300222e0500302e402aff0e4ae0bbbb22aaaa289f289f2c8fe32f3bbaf2c8f909f2e34d4322110e6e30f33289f289f3bb9f6908f1e3ef1f3bb37e21e4a14afea6f1be2ffde23322e3bbd114afea5f6e2ef0d14af09a3906f0aae6ef289f80b0be4ff0d230033031103e6e4df61e0ed0f2e081e055e04e2882422520221e60e20210e2021224a4a5e27b00304a14afd7df1114afea1f6e2df101fc95f68b4a0121905f1728c94fdae4cf1eccf3323a2e00e10e0c91f7e0bb09a00220e09a11010080e0c90f00da1a0991a7e0bb04a00220e09a11010080e05001e6e4bf67e0d03e6df380b0be4af,0xda11a110e20e1f03f1e10a1e13100302e102e1012e01015e02e31e133113e313132e13313113111e35e14a3e1022101303135e16e22e1220e13e23e12e31313136e18e3223322312132ccfd84f5e22e322326ef26ef46e08ef440b32231e3aaad40bc7dfd1e0b1e25e408efefff0e08ef0b2aa242cf1e23e16e2114ff4411e6d65e11e31e133113e3131313137e1222e15e416618bd8b2e1ce22e10e7efef72e2bc0f213a3a211d2cbf126ef26ef42e76e15e422d18b11616be1efdf1b4e21e1be2131313131e13e22e2caf0e4d42e122cafed8f1e2cafd83f2caf1d1d11ca0e2500f22e2caf4ca0e1427f1d117d2272caf447d1170e61e27e14e31313136e16e3111e31133e1227e12e31132e3a49e601ee4a1e15e46ef9f1e61e12e31132e3a4be4a1e15e405ee611b3f1b3f63e22caf1e4d4422110e22e1ca3e466917f6d660e4c7cf0e25e421e08ef91bf08ef2242cfaaaa2e23e4202931f9222b1a20aa201e22e15e406610e92e13e22e104a2e22e15e46e15e41e15e6222e15e411e6918f67e13e4106930f610e61e101e22e15e46e15e44e11b3f15e6119166e3111e31132e10227e12e31103a1e5031131e3a0e507e4a0e50101002ee52e02e31132e3a4be4a13eeca0e613a0300220ecff1e032203a0080e05002b0e1ae61f1a7e03a3a7c7c3a3a1e14a0e121008411501191611eeef1124e10a6e104a07b0eedf20,0x5e26e3223320e3223323220e06b7a6e22e04e21e01a1a991e02e2002d0f2d0f940f2d0f0e00e393df0407700700293cfd20407700720e00e2012e06991e07e22e04e22e00e2cff1e02e2002cff2cff93bf2cff0e04e311081e5031131e3a0e507e4a0e50101000ee52e02e31132e3a49e601ee4a0e15e4160e962e12e31132e3a49e601ee4a0e15e410e6d61e10e22e15e406619966e15e411e6937f62e15e210118814115102271167e11e7936f718e3111e31130e1022119e22cefd86f4e2011023032320118e2112e2101303135e108e322332231010883e2101e30044e53e311637a301100e54e2330e1022ba116de10e30e21e14e2101303135e106e313111e31132e10225e16e32322028ff28ff322332322022f0dfc82f3e24e322285f320e32228bf00f0cfc81f3e246b4d4d00f09f0b0b44093f0e0b4287faaaa44e6af40f05f1e44c5e482e406a41c2af08f1a4d2a0bdf04f03e23e12e3136e131318e322312132cdfd85f0e233223222e322399432231e3aaad44c80fd0e25e4251bfaaaa232231e3a0b4490baaaa92931f9f07f0b2e22e065f0e4d40dee60e15e42e19961e23e130e14e3136e131316e3113223e1222e13313113112e31132e3a4be4a0e15e4104ee6930f0e6221022012e04e22e01e6f06f60e06e21e10e65e21150f444e19610e61e10a0a6e2411022913e66e100e2ae10081811d102291911,0xe30022030e00e3225e1a6e03ad2a2a0e0b3a332020287f40eaab4cf3a0b949fd3aa2d2aa30050aaacac42e0b1a220aad2e01eaa22f10f2e1a1e0daa06e323221e3232230332202d2216cfc83f]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_15 := dS 819 [0x1d21f845072ac1f84507c82f21f8450721f859d45073821f8450740d21f8450721f84503c721f845e80721f84080377c21f845072191f845072159d450376821f840807682ac1f845008386821f8450086821f845e80086821f8408030868219f84507214080fa668214531d0fa0868214080fa76ad682150fa768214531d0308386821450fa08682145e80fa08682140803fa086ad6821503768219450fa721f8450fa7b5d21408037205e14036281e145037382a91403740d2a9140372a914033c72a914e80377c2a9140372a919140374a3f2a9140372a91403305f738682a9140308682a914e80308682a9194037682244fa914030868288a91403086867e2a91403082a91f84062a91f840372a9140fa62a91403fa73822b145030822b145e8030822b14080372024f1450376822b1408030822b1f8450722b1450fa722ba9140374924b140374921c145030849214531d37492173d5037492140ae0374911d21453749682f8450749682450fa749682a94037496822b45030868c924503749c921453749682145e8308496821408374921f845074921450fa7492a9140374922b145030821408050d377c2145050d7219145050d768245050d37682145050d308214508ae374968214550d308214bf2f03624a2f14503740d2148b0372148be8037f43f2148b0372148b03405f7c82148b0377c2148b0372148b0334d7,0x38682194507682194503c7682194080372194509ae376824509ae373868219145008682191408030821f8408061]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_15 : LevelN true t_T 7 t_d_7_15 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 3862 2061 [0x1300e32e031102e60e0500884e0959ff18f101f177117223e00e10f17f2e03e22e022f1df200a0a10010f16f00883e1a005e22e00e211010500880e00e63e07e11e02e36958f30e4a223e3f22f4a33e23320e4a3e2f21f4a26a6a6957f4a4a0044f1cf2e6af20f4a6a956f4f1ff3a3a6955f334a211d2d3fd6d34a2d24a33a4ad2d3f4a2c2f2c2f42e64a24ad0e22e01cd60022f19f110f11f002c2f2c2f0e00e63e01e1d89f0f15fedcf34e0aaaa0acac0aa22f1bf2e1a1e0edbfaa02e31334a4a266954f11f14f149f3fafa2a330e62e34a313f0ff12e2661e21224a4a5e211f13f7a20e8220e624a1e214a0e0281f6a6e0f1af1102e60e05005a5a4e0402953ff12f5a1771176e32322016cf16cf3232230332202f1bf2216cfc83f8e22e03e21a1ad1a2e00e30022032e00a200220e1a3e06e32e232322de4fd2d2f1d312de4f2d2fd88f323221d16cf6e288242252022722610102d1fd87f3e277951f7227f10fde4fd2e322081e5032231e3a0e5032203a22002acf0e51e1a000ee51e0220e02e2012e00e71e022000e794ff70e06e1b26b7a5e2023032320231e208e32233223f15f33220285f28cf4e23e42e53e3221a37a3037a00e54e2330e2022b2b221aaa220453e233201e3aaaa3bc3f0b94af3e3503acac42e0b32203d3e22e01e2d203a3a22e02b2b0e1ad1a0e08e2ac242252020b0b221a330e2aaaa7a5e2,0x5e62e101010103110298f5e504a01ee56e02d7fd3e1722104400e64e17166980f63e10e6af3fff3df3b3b6a6a88c2dfbc6f2d6f97ff28bf6a110e2d6f60110506a5a5a2a6a006ad116a118a7a3e128bf1e2c1e1002a2a4e16a6a0e16ad2c2c116164a1e1d1e15a12a1151e7a6a6a11d1e153e16a110e6a110e2d5f6101028bf28cf2a02a088b1af0d02d5f97efd110e08a02e10f2ff6a6a01e6d64e02e1d3e100e10101010e0288f6e04e11e2a52a0e511e7a6a6a2a62a7a60110110e50e06ababadba1162e150e12a2a55e1f38fc8aff33ff2ef46a6ad2add1c89ff32ff2df01f2ff18d0e16a1288fc88f1e1f2bf1100e17c19c7a7c7c2a6d281ff35f7a7b5a977ff34f7a5a5a1e61f33f1d1e65e4a1e10e9c2ac87fd1e62a19c9c3e4ab52f1acdf10e6976f66e1d2a2a1d11d1e60e16a101e64e102a119c9cc86f2a1109e1f2ef11dd6e61e4af2bf6e4a1e7a293f2a7a2ac85f7a1e63e4a1e1b51f1accf10e6975f62e17a2a2a0e16a11dd11dd17e64a7e1d115e7a8a7a9e1321967fd5a17711710221966f5a5ad4d4c84f322300e5a0441a1a991a03a25ab06f5a08bf08bf965f08bf5a1eaa33110e322104406994e133e10d05ab50f961ff26ff25fc84f5a0aaaafad11424f1efa2a2a10e66e1b4ff166960f64e12d4fd9e19a2217a8810e64e1b4ef16695ff62e15ac84f3e105510e61e1002a2a1b4df16695ef611e2a1,0xf023f98bf023f6e13e30e16ffd8bf0a0a2dbf98af3f64f11d16ff3fafa2a330e2dbf0e3d11313d0e322e10e31313138e133fa1e7cd7c7c33d11ef11ef116162e31134a1e1d5e1d1e1fa3e11e316ef16ef2a30e2daf5e30a0e31d2d21316efd8af31d12daf989f2e3dd3fafa0e2d9f1e32200441a1a993aaf66faa3dc86f203a33fabc8f32d9f988f30f63f07cd0e26e1f48f337c7c2a2a11e6d67e13e33e11e3131313137e1d1fad1e14a0e121008411500e716ae10e7985f72e12a2a0b0bf59ff5ff30eaadd0eaa33b54fad4f0b984feb2faac87fdaa0e9c2e0baa8f47faa33faaaf26faad6df5af1df36f171f9af48ff59f3f33f16ff2d2a33df58f1d131f48f1f32f16ef2dd3a033d33aaf47f3c86f9c22e32e130e10a11d11be86e2d8f21e2c7a3e8aa2aaeb1faaddaac85f7a1e0b06ee5b2f53f21f48f9a9af31f8f4dfd2a2af50f0e0baaf49f20e0bdd0e0bb53fad2f0b983f9cf47faaeb1faac85f7aaa0e82e0baa0e2aaf25f27cd1122e1f46f119a1f30f7a10e84e10e610e11efda11f4ef22f48f200f2ff8f4df339af2ef8d2a229af4cf2139a221f2df83adddf4af0b3a3aaf49fd3f47faaaa7a7c7cd1122e1f46f110a0a0e19a1f2cf7a10e84e1661e19da137c7cd1e122e19a1f2bf7a10e82e64e137c7cd2e7cdd13e60e10e9a1817a1e64a3e126e10a9e12a2a0e0b982f9c1e350388431a1a9932203f45f2e3,0x33f83f314ef1e12def995f3eb7ff38f14ef223e3eecfd4e35e1eeef1132e1d2e3d7c7c2ddf0e3202044b56f32ddf994f3882f49f00c88f288f2210a0a5e23e1be21e1f56f3e120e1f81feb7f14efd8dff3df8211eeafd300dc88f00380820efa4e2d9f0b1e3d3d30e2d9f3aa30beb2f0bdd0bc87ff60f1e0baaf66faa3b55f33fadfadfa0e2d9f993f2d9ffa3faf76f351cfaaaafa0e36e10e31313138e12e31171fd8cf11171f2a2a31e2dcfd2dcf1e3f6cff6bf32dcf98ef3fa31d3d1e32e132e13e3131313135e1fad131d2efadfa0e023f16f64f8e133023]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_16 := dS 810 [0x82140334d7d8214080334d0838219140b07382bc194507382bc19145008382199c45073821919c45008382cb19145008219140b0372199c45037e4d2194506593f2191450721945085d3738219140807219140803c743d21914080721914080e8d7d821914037562f21408037214081e4f03756e219145072191408034d7c3e214506c3e21914507c82191408072191450fb724b19140373811d2145373811d21450711d2145e83711d2140803711d214503c72124f1450373811d219145743e11d21453721914bf2f0372bc19450372145e8fcd37214df2f036cbe21503631e14503631e214503738219145fcd721914df2f037cbe2191503731e191450372ac145fcd37219123d5037e1d219450371919b450373821cc450721cc408037219fd450372113d40362113dcc4037382191cc45008219113d4037c821cc4507682140b037682bc1450308682cb145030868e2d21450308682edd4503768214c5e03746d6821503768263d450376854d145037e1d68245037e1d68214503086821450aa3083868214083740d682140803086821408e8376821408e8030843d682140803089ed68214080308682140803e8d08682142ed080308d86824036d8682408037d868214037d868214080308682408c2d03768f3d21408030868214083ed0308682881408030868c824080377c386821450087c68214080308682173d5037,0x2ac14531d03082149b4f03621408f2e362173d080362147b4f0362148f2f3ad037214083ad03763e21403663e214080372148f2f036d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_16 : LevelN true t_T 7 t_d_7_16 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 3973 2046 [0x24e1f6ef110a0a0e100f42f01884100e11ef3e103a3a1124e1f6df110a0a0e13a1f41f7a18841178b8b4e13e2f6cf2f5af2200f39f2e3f2e32002e3fd8eff6bf201c0312adfa1f9a7ff6af20221f40f048f72f9fff9af3f87ff83f3f81f4f8df4c8afc2ffbd3f2e1f9a6ff59f882f4dfc8af1e2e2f2228bf3a7c3a2e1f2e1f01e3add3a3af98f37a7a828bf0e30323a3afa0ff9df5a5a2e0f2e0f332020f91ff8cff8afc89fb1bfd2e0f9a5ff58f22f4cf0882f4efc89f1e28bf0e3a1e2f97f32022328cf8d3438543a2a337a37a3df90ff69f20828bfdaaaa02dff03a5adaadf82f4d22aaf68f257cd7cf8ffdaa380808804d4d2e287f440bc2ef4bd0f2e40e287f9a4f287f4f62ff57faaf52ff4bfaa2affe6cfe6bf0e0baa43edfaaf29ff27f4d4d2e40e287f2e4ddd4d4d4d440e287f440b5e4f61ff51f0054c71f440aa4434e4d4dd0b0baaf86faaf80f40b0be6cfe6bf2e0bb59fad9f0b9a3f51dfaaaa4f7dff67faa6bf55f6baaaa01e0b1a440aaf28faaaa02a0aac71fc7ffaad2a00aa4c71ff7cff54f0440e0f0bf4d333e4287f440b2e4aaaa00503a200aa2e49a2f5a44f7bf5b0404402a3a4b58ff7af5b0440042ac71faa2a0bd4f60f7a3c3c04332a2a0b33bcdfb57f30b997f4e34d43322aa30eaa28833af87ff3ff89a33ddf66f208f4ef3a0bf85f337cd1124e1f65f110a0a0e100f3ef010e811a1a993e10,0xe00a0a1e03e2be12e311081e5031131e3a0e502e1010080e50101000ee52e02e31132e3a41e11e3a1e9d92f913eeca912e31132e3a431131e3a8b4471e11e3a1e2e9fd91f2e9f18b171e15e42e8fd0e2e8f71e1222e15e412e8f0e79b8f77e13e410197116601ee135e16e3100302e102e1012e01015e02e31e133113e313132e13313113111e31e133113e31313131302ee10d12e010e06e3030e02e35e1a6e02e20206e2000a0a000e32e00e3030e02e35e1a4e02e7ffb2fb5bffb0f2e7f2e7ffaff2e7ffadf2e7fd90f0a0a330bef0bef9b3f0bef0a30a461f0a11d2e7fdf64f1130ad5b00128f03220b5af2200d0e05001a996e01e3000bcf0bcf9b2f0bcf2e0d9a2e6f0300a0a10010080e05006600e97e03003300bbf0bbf9aff0bbf1e0180f2e0d2eea4e2b1a1e5d5e502e10101010088e501e2b9aef2b551e02e1d3e10101010d08006e1000e79adf72e08fabf19acf30a11d1d02e10803e101ae1a9abf1a2e02e5f00e12e033023f023f9aaf023f3e1d5e13a3a332020d4d4d8ff2e4f9a9ff73f3f5cf882f4ff30050f3bf1e2e2f00e2e4f1a2203eeff2af0e02a2ad8ff6d2f72f9a0bb22fa3f1229a8ff71f2f44f4277227fa2ff84f2a2af3bf2ad612f5bfbbf3afbb3e31121e10a0a1104e13a3a1124e1f70f110a0a0e100501884100e11ef3e103a3a1122e1f6ff110a0a0e13a1f43f7a18848e19da0e13a3a11,0x20aa22004c0e51e1a000ee54e040b0bd0baaaa1aaaaa0e6b0b0be6df0baa6e6baac97faad887a7a40407ad1e3dd98f1e33b3222f1f9c7f3fb4f0e80e3fc3f0e3f73f5e32effd2f0fd22f0f2f0f9c6f3e3fc2f32effd9af8d98fdad233fc2ff72f11e3151fd11222eef9c5f1e3fc2f311151fd151fd99f2d2ad113f64f9c4f3f71f330030022030e00e3225e1a5e02e32e101e122e11e8fc1f81e61e81e31313131301ee0a11ae4a10a0a2e11e3110e34e1330a3e15e21e1221188f83f3f81f33fc0fc8dffb9f1e33b3222edf9c3f3fb2f1e833aaaa0e39c0e329df29df329df8832ecf2ecf3d3aa1e3fbffc8cf1e37a37e5b3030e03ae033030e030052e3080e0f82f0e080fb8f8e0dd06b6b1af80f1a1a0aa0fb7f441e1aae084e00e3034e00e3223e1a3e03322042203041e04404ae0331e4a113e0a1e3110e38d800e8030e0fbdf84e01e8d01e60e806e4a01010ae0a2e1d1d10e800e65e10800e1012e01016e0333e13036e03300d030355e3630a310e31334a4a1e123b5ef369bef3fa9f33e100e10101012e034e04e133e15e302e3fb9f3175f3ebcf175fd93f2ebf9bdf333b3b0a2b5bf2e3ec9f1e328e100a0a33d2e3d7c7c2eaf300dc8bfb5cf32eaf9bcf9c3e30e04303931a03a203b5af303e39e14a2e31e12e33e1022101303131e1035e131e19e34e11e03fb5f2e30022030e00e3225e1a5e03e300220011013,0x39a00ecbf11dad2d6e81e5032231e3a0e5032203a22002acf0e51e1a000ee52e07e8432231e3a044032203a221a1ad1a1ac91f1e1a000ee5b2e0ce89221e1a08220f85f221a1ad1a1ac90f1e1a0de5b92e06e81e5032231e3a0e5032203a22004c0e51e1a000ee52e0be81b221a220eaa220fccfc8ff3e28e824225209221a22aa23220fccfc8ff3e26e1b220b1e8fbef8aa20beeff1e0b02ee5b26e847a47a457a47a4c1e421e847a7a447a007a447a5e40222e4221a994037a1e406e84e2b221a0e5082]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_17 := dS 820 [0x2add1403740dd8214080308d821408e80308d843d2140379edd8214037d821403e8d7d82142ed037d8a3e2140372140894d037d82140894d0308d82140803cae082add140803740d21408c2d030821408c2de8030821408fd4f037d8214c2d037092f2140803738288140803082881408e8030843d288140372881403e8d728814c2d037d9d2140803721dc08036f3d21408e80308d8f3d2140372314f1408037e92f2140803721a64f408037214083ede80308d82143ed037c82140b037c82bc45037c82bc1450308e1dc8245037e1dc821450308d8c8214037d8c8214080308c828814080308c8f3d214080308c8214083ed0308c82f5d14080308e23f2140803721403d0362140803d037c821403d037c82140803d03083822c1453722c145e83722c14080372f5d2c1403777d22c145030821bd2f450372145e8fb37214dfd0368dd2145037c8214dfd037c88dd214503083824b1403724b14e803751d21403651d24b1403724b1407f4f372f5d14036c851d214037c82f5d14037c82f5d4b140308c8982f24b14030824b2c1403724b140fb3721c1408037294e145037c821c1408030821c2c145030821c1450fb30821c4b140377c382140b077c382bc1450087c38219c450083866e2145077c3821408077c43d21408077cd821403721408ab4f0377cc821408077c21450fb738214531d072140831d362140831d037,0x2129e408037214080b13f638d821403740dd8214037d8214033c7d8214e8037d821494d037f13fd8214037d821403cae7562fd8214037362fd8214037d8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_17 : LevelN true t_T 7 t_d_7_17 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 4049 2161 [0xe50eba2a80e2a82a52ad5352a3303552a2a52a50e2a4e5d32a8812a301eba60110330e501e300ba3361010298f350e3044e51e32e2b331a37a7a0aa331e1a00e50298f2e504c01ee56e032a2e3bdafba9dcf2a2a32a8833fe5f0e3fe4f32eba2a2a353fdef382a3382a0e301e32a2aaaaa3bd9f0b9dbf2e31e0b37a32f4fd303fddf02abb2f3f9daf081f081f33631331103e60110d32a334a4a83833530b67f369d9fb60f3303e34e630e4a310e30313383833530d32a334a4a3bd8fd330b66f369d8f101f101fdc95f0223b61f22fe1f0441a1a991a3e5bb65f5b0c1f0c1f9d0f0c1f5baaaa332f2fd11fa110a0a0e17104406996e10bff0bff9cdf0bff1e100839ccffddfd033101ffddf117120b64f9cbf33101fd1327220e1371b63f9cafdd2e13b60f3310e61e100880e1b62f1669c9f611e2a1122dda0f220e822fd9f223b0e231e288da0fdad133fd8f8dd2a2233228d9df220e8234e2dadad0e21e8f87f2fd7fc94f221e82aaaafd3f1e23b0e231e2884e01e200fd5ffd2fae07a0d6b6b0e1af86f0e1a3e080e0aa0fd4ffd1f04fcef400093f0e1afcdf1a9e06e820e0441e044ce082e02200d0aa225e0fbdfaa03e2623e4a7e234e2fd3f20e82eccf238d9cf6e0a0e28fd3f2e8d6e8202e1b221e1a02e80f4ef221a1ad1a1ac93f1e1a000ee5b1e02d5e24e8d0e842201b221a9221a22f4ef2203a220dc92f7e2,0x1e3dda7f1e5b3e350332fcf4300e2fbf32e5b0e30e19b9bd9bd1e9a3e3220bbda8f88da7f6d0bb2e28e3202fafda6f01c9a9a6b1e0be6ef0b0bc31fbe0f0b9faf520faa00febf441e0b0eaa0aafe2f088aac72fc8efaadc72f04407ac72f2a0bd0aafedf0fcaf9f9f081f0404400440042a3fe6f00e400e3aaaa1e43e32f4f431a9937a1e43e36b438433846e2f4f440b3fd6f6baafbaf3f88faa3aaef3fef0faa4c445fedf1e0bc30f6b6bbdff6b6e40e2f4f9f8f2f4f451ffaaaa402231e436b4344332e2f4f440b00448020aa44d9e40e3aa1e3aaaa3bdef0b9f7ffbaf3e35fe6f1e0baaaa343fe0f300fe6f33bbda5f1e39a9a0e30e9b1e19a9a339b9b1221bbda4f1e310a0a1e31e9a33bbbb2f9f3aa3febfc98f3e3084335033931a2230b69f32f9f9ecfb61f330332f8f3aa4e32f8f2f8f31a07a30fe5f3ddc98f0ebbb6af32f8f9e9ffeaf330268fd9e7f33107e308433500e7362f7fda3f10101e31e76e3230e2112f6fda2f3e22e322081e5032231e3a0e5032203a22004c0e51e1a000ee51e01e4da1f0e20e79e4f0e72e23e420e72601101e3201e3aaaa3bdcf0b9e3f3e350332f4f42e0b32203fdff339e2ffe3f4277222e38380e342eea332e5c301105033298f2a300eea4e32e5c31011e302a084eea1e32e2f5f33ba38a2a32a3baed0f1eba0e8a3b68f3350e2f5f9ddf2f5f551ef2a2a5d3298f298f8a3,0xe016cf1e41e1a000fe0de43e06bd6b6b1e41e1a0503e40c33f6b6b1e400e2fdf05004c4c044c34f0e42fdf2fdfa6ef2fdf0521f03e4006e47a04400231e4040f91fc74f833220e4005e402e40e300f4d04aaaa4e4220e451e42082e4f90f2e03080e040285f1e1aae03e4144f441a4aa44d40e09e42f4f1e43032e451e402fff1e1a0f8ffae00e84e0aa2e0dd06bd6b001c1e1a3e0aaaa0e0ff6f008e3416cf16cf3302f4f3402fef2fef31a9301e302016cfc6ef3bf0f36bd0e6b2fefa6df0e4040c73f0024040447a30e40e0322442204c4c2e01a991e04c32f0e41e02fdf2fdfa6bf2fdf2e06b023883322285f285ff8af2e3220e035e1a0e03ae040400e40044040e06e4050e0440e0401e1aa6af1a0e032206e4044e03b3b4232e2f1bff5fbbdff8fff7f7b03c0c74f3228bf32201bff4f7ad0020202e2f0e542e521e7a6a6a7b2b2b7a1a0aa7a07a7a0e50e06a7a6a3c7ad2b7a7a1aaa7a7a0e07a530308a0e546e5aa7a7a0aa6a6a1e1a0aa0e02a0d9e00e300e3500c70f4e53e35033231a1a99303200e50d7a7ad0e5099e2b0e57afeef7a7a0f89f0f0af05c6ff0e51e1a000ee52e0a69f3204af322040e1aa67f1a1e40400e4042e0501e44e033033500453e30321a1a993037abe40e050e00e1aa66f1a0e0322442204c4c5e1a003e40322042204c4c00550e40404ce0322040400e40044042e05006e4059e0332,0x1e30e533537a7a4e30321a1a99337a7a0ffcf537a7a06e506e84e2b221a0e508220aa2205ffbf0e51e1a000ee51e06b6b0e4fd7ffc0f4f8df7e481e46a4285f0e40e305f4d04aadaa2e4080e484406b46b6b304f304ff98fe74f3e6b887a7a44285f6b0e304f1a0aaaa1e6b006bd0e6b440e6b4d44e303f4d4aa44d406bfbff44d1e44c7e42f3f1e42fcf3e46a446b6b0e46b6b0e302f1af97ff8cff0cfe73faa0aa0b1cf0d0302fa72f523f3f2f0e285ff0cf285f285f0d028cfc74f44002fff44285f2e2fef1a00f96fe70faa0aa0c35fbf2fc33f0d02fefa71f522f3f1f6b06b016cf16cf6b6bc6efc73f6b6b402e6b1e40e06b0ac0e4fcef400093f0e1ad1a00ffef004c0e4d5e46b4285f442e301f6baa0aa0e0f95fe6ff8e6b16cf0e6b0887a7a43e06b6b442]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7_18 := dS 795 [0x161d50362bc161d50372169e45037382acbc14500838202dbc140308382161d5037382bc161d50308382169e4503082bc140b0372c7d140367dd21450373821f89c45008382c7d14037382c7d19c40308387dd21450308219c40b0372bc19c450308d92f21450372cb140b0372cbbc14503082cb19c450308382edd145072834f14036e4d2bb2f40362bb2f140362e4e63d40362e4e63d1403776e21450676e2145e8072140be80372bc145e80308219c45e80308205e14e8037281e145e80308e1d214503c72d04f145037e1d38214507e1db5d245037e1db5d21450308214cf2f036592f2145037214cf2fe80372ac45085d372ac145085d3082123d5e803719b45e8037219b45e80308214e3d036214e3d0aa37f0e21450aa30823bd14503723bd1450aa3083821450aa7214e3de8037f0e2145e8030823bd145e80308b5d21450aa3082ac1450aa3082bc1408037219c4080372cb14080372edd14080372125e40803746d2108036e4d2408036e4d21408037263d408036263d140803754d1408036e1d2140803721408085d37214080aa3740d43d214080743d21408e80729b2f140803721254f40803725a2f14080379ed3821408072c8e140803721c44f40803721408e80e8d7d72f2140803721ee1408037382142ed08072142ed0803c7bed21408037214080e4f03738a3e214080308a3e21408e803082129e40806,0x62d21403662d2140b0372140b2e4f037382142ed0b0738a83f2140b03083862d21403738202d140b0308202dbc140372]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_7_18 : LevelN true t_T 7 t_d_7_18 := levelStep_fast (nl := 3213) (nx := t_x_6) (dH t_P 4109 2205 [0x50aa42f3f4aa1a1a991a2e5b07e8432231e3a044032203a221a1ad1a1ac9cf1e1a000ee5b2e08032203a221a1a01007ffff0e1ac9cf2e1a032203a22002fcf0e052e1aae07e8432231e3a7a447a32231e3a7a01006ffff44c9af7a0e307f1b05ee5b2202200e22e02e2081e26e1a00ae2ac24225202a2a9221a1e322aaaa01ee2425a2422520048f048f9221aaa220fa1f201005ffffc99f1e21e1ba7af1b223f5f32c2c447a3e41e320e30202004301010ffff1e3442033fa0f3004ff8f3e41e302533220ebb03000fe1e032205a5a08823e05002b0e1ad1a9e02a2a0e0250e7a223c087a7a257a7a1a991a30304aa7a7a332edb7a7a1e450222e408440e21a994047a035521e2ca79f2c2e4f9ff443b220e842306f223201012ffff0e201011ffff28d8800e8022f9ef0e050e1a03222dff2dff22004c5e1a8e0803220aa22004c00552e1a00aaaa3e1a8e01e2d1e21e40e20f9df2004ff7f1e28821eaaef5f40eaa1e5b001e833c22aa50aa32f4f4aa1a1a991a2e5b00e8022f9cf0ffef1e032205a222e052e1a6e00e83322f9af443b0100fffff33e43e80e3306f306f1e4d33833e2c1e47a0100effff37e4dd06b6b01c030f99f0e051e1a3e03220822004c5e1a4e0322082202a04c01e52e1a030aa6e1a5e0322bcf6a7cd3228cf322028cffa0e2b331a0e501e30e51a1a37a3aa3305ffdf0e51e1a037a7a000ee52e0,0xa8cf60e15e204101e60e109e22a2201b2261010885e21e3d22e32233bb030afdb6fd601029ffff101025ffff8e309331a9330d309f309fdb5f308b3da8af1e3ec7f4e301c331a8b330702b9fd180fd30d2b9f2b9fdb4fec1f12208ddaa8af3070180fa89f02fe0e5b22522087e2b221a0e505b220fa4f2205d0e51e1a04e205e2ba88f2b551e08e20e048f227221a01021ffff220ddacf3e277a87f72272ad77a86f70d048f39a01fe9a1c1e1a0300a0a1001220080e0500660991a1e0b14f01a1aa85f1a5e0180f001c1c022d21048fdacf78ba84f7271e202fe240e201fe4dabf221e1ba83f1b223f6f9e2d3e2048f2208b221a01019ffff220dda9f0e201b1ba82f1b2210221d8d223212208da9fdada80f32ada7fff6af9a9ad048f32bb0ed7f178ba7ef273a03002200100cffff1e032203a08820e080e05002b0e1ad1a7e02a2a30aa29c3aa3a220084aa450aa1a991aaaaa3aa440100bffff42e0bc36fbf9f0ba7cfdaaaa220e4fa3f44c9ff0e25e41a1a9920aaaa222e40cff0cffa7bf0cff2525f21e300300e30e02e3225e1a6e01e80b6e30ac4335033931a1e3aaaa4e5b3307e8432231e3a7a01009ffff44c9ef7ace5b232231e3a7a4491b91b92e5b29e842e308f2e3a7a447a04ee5b2fc1f0e8231e3ac9df7a4d41e0baa0e5b21e80b3a0e82fc1f3aa1e3a7a01008ffff4aa4c9df7a2e0b6e5b20aa1e831e3a,0x101051105a5e504a01ee56e030ff01016ffff117166a99f65e121004101e63e116ff01036ffff2301035ffff2af72f3310e6afdaffc4f3b3b6a6a88c39fbfef310fa98f03fe6a110e310f60110506a290f290f2a6a006a01030ffff0fdafdfc5f406a6adc7f2aa97f231101032ffff30ff170110e3a32fd9f2f73f3d3a2201e290f450dc7f0e30ef1a3fd9f3fc3f44d4d4dc7f22c38fbfdf30efa96fd03f7f0f72fbb0fc2f22a2adc7f6d2e22e1aa95f1a1e200a0a1e2015e1a003e21e4dc0f0e25e400e30df2023f7f222e430df30dfa94f30df4528f1e4dc0f78b200212a92f27f71f4d10110e2c37fa91f721e38dbef33833e0a9e35e62e101010103110298f5e504a01ee56e01e85e61e8cf6f2a6a2ac9df7a1e600eeea2a2a1ae4a184a4a1e11e85e62e1010101051105a5e504a03ee56e06e5c6a6a1a2e101010108110d46fd6a6ac9cf1e1a0880aeea5e03e101010102e10101010e0d45f01e89e07e3a1e81e3a1e8dbdf81eda00ee0a22e323232323232e22e3223322332238dbcf3e2ce320e322332233220ddbbf5e2312208dbbfdad312108d213e3110e30cf31011e302a0883001018ffff030cfa90f022331a8ff9e2178fdb9f4e27a7a233e20e02e2012e00e75e04e2177fdb8f7e23b236e2f6cf3e30102bffff3230bfdb7ff6bf01c0102affff1e2511081e505e60e507e4a0e50101000ee51e00e2110e2166,0x46b405fe2e2acf441aff3f6b6b0fa8ffa7f44ecff1e1a00e6b1e400e2acfaa1f2acf0529f003faf06bd6b6b080e481e1a05502e40400e40044041e057e032244223e1a4e032202e402acf0e04404ce01e32243bd33e42e80e326a2a313f6b0e4fdcffc9f7e481e46a405fe0e40e2acf407fe04401034ffff01033ffff2e4080e484403b3b4231bdbb290fff2f06a6ad75f7a7a0d8ff6a6a02b0e1a01042ffff1a1e0d4bf0e007fe0085e06ccbcb04fe5e901017ffffbe90ff0fcbcb0fa6f6c6c09900dcaf000eeca1e91e01c1c1a1a0ff1f06c6c00ed4fcbcb0fa6f6c6c0090e0d0061a6e0311f031101220080e05006609976e0776e02baf01040ffff15cf0103bffff22df72ffc8fda0fd2abf0103affff446a0dc7fdc2fcb0e6c312f312f6c6cdd312fdfdbffc6f312fdc9fc3afc00fda9bf04fe6ccbcb01037ffff06c0e96c1a1a991a06c06fe008b8b0fc7ffdbfd312fdda01c6c006fe234ddaa9bfbfff0311f0210073a03022d1e032203a220080e05002b0e1ad1a7e06a1103fe5e62e1010]) t_cfg t_l_6 t_n_6 rfl (by decide +kernel)
def t_d_7 := (t_d_7_0 ++ (t_d_7_1 ++ (t_d_7_2 ++ (t_d_7_3 ++ (t_d_7_4 ++ (t_d_7_5 ++ (t_d_7_6 ++ (t_d_7_7 ++ (t_d_7_8 ++ (t_d_7_9 ++ (t_d_7_10 ++ (t_d_7_11 ++ (t_d_7_12 ++ (t_d_7_13 ++ (t_d_7_14 ++ (t_d_7_15 ++ (t_d_7_16 ++ (t_d_7_17 ++ t_d_7_18))))))))))))))))))
theorem t_l_7 : LevelN true t_T 7 t_d_7 := (LevelN_append t_l_7_0 (LevelN_append t_l_7_1 (LevelN_append t_l_7_2 (LevelN_append t_l_7_3 (LevelN_append t_l_7_4 (LevelN_append t_l_7_5 (LevelN_append t_l_7_6 (LevelN_append t_l_7_7 (LevelN_append t_l_7_8 (LevelN_append t_l_7_9 (LevelN_append t_l_7_10 (LevelN_append t_l_7_11 (LevelN_append t_l_7_12 (LevelN_append t_l_7_13 (LevelN_append t_l_7_14 (LevelN_append t_l_7_15 (LevelN_append t_l_7_16 (LevelN_append t_l_7_17 t_l_7_18))))))))))))))))))
def t_x_7 := toC16 t_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_n_7 : 1898 = t_d_7.length := by decide +kernel
def t_d_8_0 := dS 835 [0x45030828214508930828218145030828271403728e9145037221d14503728221d1450308c3d2145037c3d28214503085a2145037285a2145030895d28214503082165d45037282165d4503087a2821450308852f21450372145093d372145093dea3082145e80ea30821484d03621484d0ea37214080ea37c821450ea3082191450ea308c6d2145037c6d21450ea3082e0d1450372e0d1450ea3086821450ea3082181450ea30827140ea37281450ea373821650372165e803721608036ec21650372199650379a216503739216503721650ab3721a865037c821650372191650376821650374921650372165089372181650372716036b8216503760d21650372165c50372981650371650358628165036387821450308782145e803087821408037c87821450308782191450308687821450308497821450308782145089308782181450308782714037782814503778165036253d14503778253d1450308c5d2145037c5d78214503082d9145037782d914503081dd21450371dd78214503082145035d37782145035d3087a21450377a782145030838216c450308216c45e80308216c408037272f2145037210ad45037210ad6c45030895d2145037aed2145037aed216c45030821450ff4f372106d450372106d6c45030821a2d403621a2d6c403721916c45030849216c45030821816c4503082716c40377816c45037,0xc82821450308282191450308682821450308492821]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_8_0 : LevelN true t_T 8 t_d_8_0 := levelStep_fast (nl := 1898) (nx := t_x_7) (dH t_P 953 6437 [0xe4ade5a613e4add4a10a10a0a0e4a10c4a4ad50e4a1886e62e4a15a4a12e32202e3a032231e3a044032204a4a04a2031cf31cf003c0f04a04a002ee18af1e02d20a00a3a3a04a4a2d53a080883a05063a3a093a3a00c08e18af00a031cf032201e4a20031cf31cf0e03cff04a4a04a00ee0d11010d005a5a0e00e600c7e04a10a0e3ad4e3a3311384a82e4ad4a53e3a41e6d661e4a1da8e604ee4a1e11b3f4abe1acf62e1d9a9ad2e31af7b07bd04e31bf607b7b0dd1e9ad00e4a2e31af0803d3f5d03e31bfd31bfd31bf604a04a04a4a04a4a031af31af003bff04a04a00a03a00fee0c3b9f1e0c031af04a04a04a4a004a4a031af31af0e03cef04a4a04a0d1101005a0e03ccf001e6d6003ade03b9f7e0deaead4e319f6deaea2bdd2bdd1e2b54aea63caf63c9f63c6f1e60e5a05eefc4a4a5d11d5e64a1ea0e6d0e6d0e6d5e602a110d2a02ad00e600e5a01ee4a0cefc604afc2e02e4a51d1318f02e1010080e0d0110102e10318f05e1012e010100ade0317f032204a2200ac0e0d04a4a04a04a0e0317fbe0d11010d005a5a0e00e600c5e0316f04a04a04a04a003c0e0d04a4a04a04a0e04a2e0d1101005a0e03bdf001e6d60018afce01d11d5e64a180e6d0e6d0e6d5e602e10101010552a2a110d2a02ad00e603e5a09efc604afc3e4a51e01d11d2e314f2a02ad003ee6d6e600ee4a010100a0a3e1012e010104e0a,0xcf3e3a0a3a3ade1acf8e1005a15a11d1324f324fdd1ca1118bf165e1d1e10a11dd0e11eff1effd1eff6e15a0e13a20411f410f01e324f1eff1eff11b1e1d9a9ad2e323f7b07bd08b9a9a1a8b1a8b1e1a0d9a9a0d0d0323f323f1a1ad1e1a770707072e01e18efd18ef0c71e09add1e9ad05a413f412f508080500e18ef1a90d9d1a6018afd00cd01c0e0701a1ad1a1e09ad9a9a1add1a1add5e1a2e0d11012e018bf0e1ad1a0018af00d003a000a0a1407f0e322f403f2e0a3f5f0a3f2f3f1f223e4f2e322f3d9f322f3d2f0e1f3fda0a3cbf322f3c3f3e0a3bcf0a3bcf1e0a407f11d322fd1e322f06caca6d0d4a124a1d3a0201101e0a407f1e0ad11321f402f2a02a0ca6ca61e0a3f0f223e3f4a31d204a213dff302e321f3d8f321f3d1f0e1f2fda1010321f3c2f3e0add1e0a3bbf0a3bbf0a0a5bd5b5bdd5b5b00e5a8e1f1f03f8faa1e5b3f4f03effaa3a03aaa3e2f050ddd0d03d3f53ccf02e1f1faa2b0aa5b5b0aa0aa00ddd0d03bdf0aa0aa004ee320f3baf320f320f3baf1e320f501e0a5e31ffd31ff9e601ee4a06ee0a4a4ad4a4a13a4a4a1d50e4a1886e64a4a11e0a4a0ad2e0a3e31df33d02e31ef3360e31df04a4a1d13a03a13dff050808050619091604a0e0a0e101031df31df003c1f0101012ee0a2e1d131df04a100a0a0e101031df31df0e03d0f0110100e1012e010100a09ee1d11d5e5ad5a9e601e,0x426f7329f5a5a71e328f770e0a4a73a71b3fd428f77d0a0ad5e327fd327fd0a0addddd1e327fd0a0addddd1e327fd327fdd18bf466fdd45bf1e0a452f440f43bf437f425f41df415f3e327f0e18bfd18bf18bf4e0a5e1a5fd1a5f9e059f0a0a11d1131d1e1a5fd1a5f1e059f0a451f3d33a13a3441f13e1a5f513e059f61be0ad09ee0a11a5fd3e1d1d105a5a06caca4e1d1059f059fd059f1e13e0a0e1451f0e131414f1e1a5f1e059f0e0a1e1d2e0a2e326f1c33d01e0a8b331e1a0d0e0a0e1010326f326f00d010101e0ad03ee0a451f1d13a03a141af050808050619091601e0ad1d11c2e0701a1ad1a2e1d100a0a0e1012e010104e1012e010100a00d000a11dd11dd5e5ad5a5e057f1e5a2e1dd1dd1e5ad5a1e057fddd10a10a0ad1d10c413f412f3e5a513e057f610a14a14a1ce5a11e057fd057f9e5a10a0e15ad1e1d110a0a0e1000e5a06caca2e1dd0e1057f057fd057f2e14a1e10a3e1436f435f11413f412f01e5a1e057f113a1e12e32202e3a032231e3a044032203a220325f325f1a1ad1e1a00e203aae18af71e02d20a00a2e3a2d53a080883a05063a3a093a3a00c3a018af3a01c0e0701a1ad1a2e03220dd03a26e1a2e0d11010d005a5a3e1a00c00d000c003a10a0e3ad2e3ad0e3a3311383a82e3ad3a53e3a43113d3ace1eff441b1e14a10a14a10a2e3ad3a1e324fd324f1eff1eff11b1e11b3f3a1a,0x49ff1a498f1a1addd1ad1a48cf1e1a01e320f488f1e320f2e01e1b7f478f1b7f1e320f503baf05b5b465f45ff1e5b459f044bf43ff3a03a42af422f050d0d0502e1b7f1a2b01e320f3baf032dfd2e1496f32df081f2e1487f166471f61e10e0a0e1458f0e131421f1e32df1e63e1d1d1d010e5a2e614e0a11d11c02e1032cf03e1012e01010e0486f01a1a470f1a1e00e0a11450f0e1464f100a0a1e1012e010109e0a1e05ad1149cf2e1485f16646ff67e13a1420f1e5a1e61e1d110a0a0e100d010e5a2e60e104a0e10a111acf111c0d0e032bf1e0484f01a1a46ef1a2e0322044af449f03a3a26e1a2e0d11010d005a5a3e1a0e00a0e0432f000c0c000a000a003a001e1005a15a11d132af32afdd661118bf660e10495f032af40e1428f1e10a11483f16646df66e15a0e12141ff1e32af1e61e11c0d0e0d0e0d1101005a0e048cf0018bf0e1ad1a1e0482f01a1a46cf1a3e00a0040df009a463f9a9a0448f447f03a42df3a6e1a0e00a003a001e0c1e0d11d4e1eaf62e10101010d111add1add1e1a05a5a01efc481f1efc01e1eaf46bf1eaffcfc04a54a4a2efc0d01462f18081457f1446f143af042cf141ef02e1eaf1601e5080fc0504a4a0d0a0ad5e329fd329f8b0a0a78b78b78b5a5a7d0a0addddd1e329fd329f78b8b7d0a0a70e0a329f5a5a71e328f77dd4a74add7460f45cf0a0a456f743df43cf3a73a427f,0x1e3f161caf1caf46af469f3e1caf1d10a10a1d1ddd1ddd1d1e3fd3e1e3f9511f0f4eaf4e9f9910e1caf12e333f10a1d0b7f0b7fd5e9d6e9d0e970d0b7f0b7f0d0d09900d0cad5eca4d7fcaca4c3f1eca02e901e18bf1eca0d90a00a0e9d0e9dae971f0f90332fca90d11d5e9d9910a0e9d0e9d0e9d9515a2e9d4e9d99d7e972e1d1d1e9d991e3f3eca4f4f1eca4d6fcaca4c2f1eca12e9118bf3eca466f1eca1dfbfbd2e1f0f909d09fb9dd9d9dd0e90ddfbfbd0dd0dd02e1f0fd1f0fd04eaf4e9f0e9d9dd1efbd0ddd0ddd0500e90501e3fdd9900e1cdf4d5f1cdf1cdf4c1f1e1cdf02e1f0f01a6f1cdf1cdf468f467f1e1cdf01e1a6f5e1cdf0a04e4bd4bd7e4bd8e4bd4b1e0a18bf2e4bd4bdddd5e4bd4bd2e4bdddd1e4bd4bddddd0a0ad5e331fd331fd0a0ad330fdd4befdd1e331fd0a0addddd1e331fd331fddddd1e0ad0e0a3e331f0e330fdccccdddd41dfd0a0a14b0f0e32ff4adf0a4a0f32ff492f0a0a48af0a1eef1eef47af1eef0e0a3bcf3e0a45af0a453f44ff44ef13a3a21424f1e32ff0e1eefda0e0a3bcf0a4b0f11d32ffd1e32ff06caca601101e0ad0ad0d0d3a12d1d3a024b0f1e0ad1132ef4acf5a05a0ca6ca6101032ef491f489f1e0a01edf1edf479f1edf0e0a3bbf2e0a44df44cf12430f21423f441f31d20d2141af301e32ef0e1edfda0e0a3bbfd5b5bdd5b5b00e5a4e1b7f1e1a04a4f5b5b1a,0xaf1e0a0335f1e0a0da0a0a470f8e0add0e0a1d11d5e5ad5ad11ddddd1e5ad0e1d158df58cf58bf571f155bf55af1e5a545f5a52df1518f14faf4f9f0e5a4ddf5a5a4c9f7e5a165a5a46ff1e5a1ddd10a10a0ad1d10c55bf55afd5ad4e5a51dd919d520f11acf571f13e5ad5ad10a11e22e216f422d0d22dd22d0440d220ddd570f2551f0216f216f00544f052cf0508f00e18af4dcf18af18af4c8f1e18af0216f1e18af01abf18af18af46ef1e18af2d20a00a2d01acf570f2d216fd3e216f050dd909d4eef00c551f03e18afd18afd00a0d10a10a2d2e2570f18af29e205fdd0e205f0e4d4d11ddd9d523f192ddddd22d1e205f1e1571f5a1d1d2561f560f55ff1e205f543f205f1517f14f8f0e1acf4dbf1acf1acfdd7e1acf4c7f1e1acf1205f1e1acf161acf1acf46df1e1acf1d9a9ad2e334f7b07bd0d9a9addddd07b7b0dd9a9ad055bf55af551f0ddd334f334f00542f052bf52af0507f4f7f0dd1e9ad05add2e334f09053df5d0dddd90d9dd4ebf018afd00e0c4daf0c0c4c6f1e0c0334f1e0c01a8f0c0c46cf2e0c41dfd5e0c0a0deaeaddeaeaddddddeaeaddddd529f528f516f506f4f6f4f5fdeaea5dd5dd5d5d50e5a0efc4d9ffcfc4c5f1efc5080ffcfc46bf2efcd1efc5d11d5e1e3fd1e3fd919dd9ddd9d1e9d0e1d1d1d1dd2e1e3fd1e3fd1e3f9515f9914eaf4e9f0e1caf4d8f1caf1caf4c4f1e1caf12e,0x5e0a338f338f1e0a476f1e0adcddcdcd5e9d2e9d95ebf7e95c5fdcdc5b4f5a5f590f573f568f1e954bf91eca501f1eca4e3fcaca330f2eca95eca475f2ecad90a70a9971b2fae9d0e9d997337fca97d0e2d22e207f0e4d4929dd1e95cef5cdf1e95c4f225b3f5a4f22567f1e207f54af207f533f532f9509f9500f0e1b0f4e2f1b0f1b0f4cff4cef3e1b0f22e207f2194f1b0f1b0f474f1e1b0f2d20a20a2d2992d207fd3e207f4521b2f5cef5cdfdd523f2dd4eef20e1b0f22e194f20a2920a20a2d2e29207f2e95a4e9d4e9d9e95d3f3e95c3f225b2fd9d2e9d9d95a3f22566f1e9549f9531f4eca24e1f22330f0eca4bef1eca295eca473f1eca2ddababdd5e209fd209fd9ab9dd995cef5cdfd3e9dd1eabdd0e95e209f207fdd5c2fabab5b1f5a2f58ff572f565f1e209f548f209f530f51af994fff4fef520fddddd4ebfd0e1b2f4e0f1b2f1b2f4cdf4ccf3e1b2fca209f1e1b2fca2e05ff7e1b2f472f1e1b2fca1e0a5e336fd336f1e0adddd1e336f1e0a15b0f15a1f158ef1564f563f1e336f547f336f52ff1519f14fdf4fcf1e0a4def1e0a4cbf1e0a1336f1e0a160a0a471f3e0a5b0f1dd581f1dd59bf1d336fd3e336f4b51dd919d526f16e0ad0ad0e0ad2e0a2e335f4b04bd01e0adddd04b4b05b0f2e0a15a0f101562f0335f335f00546f052ef1014fbf00ad1d1589f0d155cf050909050d190914f1f06e0a4c,0x3a2e0c7272d6aeaea86add6aeaead0e5de082fdeaead4ad43af6a4a6addd6a6ad1e082fdeaea5dddd56ad6add55dd6a6ad50e082f50e5a1efc627ffcfc627fcefc2e53a0e2d2e20a0a332238e3a42e33df6e3a8b44732231e3ad2e3a1e33cfd33cf78b8b71e23e0a0e422e727271e0a261bf24e33bf0e4611f41e0a5f6f5eff225dbf5daf1e33bf1e0a5b6f0a5aaf2256df1e33bf54ff33bf539f51df511f505f1e0a4e7f1e0a4d4f1e0a233bf1e0a2da0a0a47af3e0a61bf0e0a2d33bfd3e33bf452dd929d5e9f2dd581f2dd589f23e0ad0ad0e0a61bf4e0ad0e0a25e33af610f6e33af1e0a5f5f5eef225d9f5d8f9dd2925d0fd1e33af1e0a5a9f2256cf59bfdd2d255cfd1e33af54ef33af538f51cf510f504f3e0a4d3f8e0add0e0a233af1e0a2da0a0a479f1e0a5bd5b5bdd5b5b50e5a608f5b5b603f5f4f5edf5e0f5d7f5dd55c6f5b5b5b5f5a8f593f57df56bf5ddd53df5537f51bf50ff503f0e320f4e5f320f320f4d2f2e320fd1e320f5093f320f320f478f1e320f51e0a5e9d90a7e95d6f2e91e0a5a7f592f57cf56af1e954df9536f2e93e0a4d1f2e0a4e90a0a477f3e0a99d0e9dbe9d0e9d997da0a92e0a5e339fd339f91e0a995f3f95ecf95d5f5d4f3e90add5e9fddd5d0fd5e339f4e0a5a6f591f57bf569f1e339f54cf339f535f534f950af9502f526fddddd4f1fd1e0a4e4f1e0a4d0f2e0a339f2e0ada,0xd225b3a3a2255332233e5a42e23bf1e3a22b2e3a54453223669f2e3a660f3a64ef2e3a5d4462af50e23bf1b1e23a320f3a3a02ee320f21e0a1183833d3342f3322bf3360a0a334a313365ff365ef33342f63bf0a0a30a32e0a33d334a213a334a33d333a3a0e3d535a5a4337caca32e0a3e30a0083833d3033227f33630e0a668f313365df3033341f63af33d313a203a3365af3e354437caca32330a35e0a2d30a23a11d5e5ad5a9e64a0e1d113ace64a02ee5a0e4a11d10a10a4a4a10c4a0a10a4a4a1d50e4a1886e62e4a12e5a10a13a11d0e5a3a2a3a3ad3a5a3a3a340f3a3a6330e3a4a21654f225a639f773a5a3a2e5a7732230c3a654f3a0e5ad5ad1e5a57caca70e27723a9a3ad2e33ff7b3a3ad02e08af3a3a1e1a0dd9a9ad064df1e3a033ff33ff00638f02e08af0dd1e9ad04a64df2e0c02e33ff08062ef5d00e08af1a90d9d1a603a3a01e0c628f09ee0c00a03a9a3ad0033ff3a7b3a3ad3a03a3a08af3a3a1a33654f3e3a2233ff637f7732234a3ad1e3a1e33ff462df5d0e08afcadcad73a3a628f3a0c3a2e0c0e72723a11d0e5a3a2a3a3ad3a5a3a3ad3a5a221f3a3a63313a3ad3a3a2643f5a636f3a5a3a2e5ad3d0a0a2d30c3ad3a643fd5ad1e5a57caca70e27723a9a9ad9a3a003c3a7b3a3ad3a03a3a213f3a3a6334a04a0643f0e3a33ef635f32235a3ad3ad1e33ef462af5d0e213fcadcad70e3a0c,0x5f247ff47ef3e25e427caca77223a0e20a3e21e4201c5f1c5f21a693f692f22417f00e24a225ad5ad75a5a2e74bbf0e75ad1170e5a2a2a1e76dd24a11e7dd70a0a2770c0c7d575a5a43e727d770c771e22e348f0e4d49e64a10a10a1d10a13a4a4a10a251880e4a1d51e6d60e4a1da67e4adae4a1de1acf611b3f4a1acf3e4a0a4a4a1acf2e4a9e25a422d522dca22cc71e4d772e2123af23af4baf23af247bf1e20a2247df47cf4e23e423af23af2618af0e24a12682f681f0e2347fd347fd70c0c2e74b9f0e70cd9a9a70e07b7b1e71a417f077dd0e7d2275a5a75445cc0e7d0e727d774a775e0a2e3a41e0a1e3a8b4471e0a1e3a1e346f63ff346f78b8b71e23a03ee0a3a0e0a2d53a482883a45263a3a290e3ad3a4a24a3a3a20a3e3a9e0a2de13ff673f13ff1e0a93629262e1b0e13ff1b1e0a4a3d24a265af3650f22646f1e13ff63ef13ff0e345f1bbe0a629f01ee0a23a220a0a1e20a7e20e13ff22675f213ff32233e1b3223665f33656f322313ff63df22629f07ee20a1e28282267af2344f0e32231b22da322366af33661f3223344f63cf9e23a5b5bdd5b5b55a5a0e320f52e343f3a3a1e2b5671f5b5b66df64ff3a3a645f5ddd62ef50e343f2b04ee320f53a25b3a3a2d2e255332230e5a3e3a52e343f1e3a22b2e3a54453223664f2e3a655f2e3a5d4462df578b8b71e23a320f3a3abe320f0e72723a28282,0x8f2247bf1e20a2e2134ef34ef4c7f34ef2483f2e218af5e434ef34ef2621241ff229a9a34dfddd6d3f22d34df6c7fd22d5ad1e34df46c2f5d0e212fcadcad7226b9f0c3a03a0212f212f4c6f212f0c482f1e0c267efd79a6b3f9a9a6a6f0e07b7b00e212f669bf024a689f4a200a024a4a71e0c073a3adeaead5eccdeaeaddddd1eccdeaea5dd5dd50ecc50e5a6b8f5efc627ffc551ecc4c5fcc0efc481f1efc1e5ea6b2f6adf1eea6a5f6a2f0e55ecc69af697f4a695f4a686f41ef684f55dddd55fc627ffcd0e0a225e34cfd34cf1e0a8b2278b5a5a7d2e0ad22d1e34cfd34cf78b8b71e0a23a6e0a34bf34bf5e0a456f0a6aaf6e0a22722e727273a7e0a22d24e34af0e4d49e09af1e0ad0ad22d1e34afd34af1e09af0a6a1f5e0a2548284523e09af62dd4a24ad698f20eee0a2e40e2d4d25e427caca2d2d2d5e209af09af4c0f09af2480f23a24e0a0e26a1f24e41e09af2694f2683f0a1e2d0e0a225e140fd140f1e0a8b2278b78b71e0ad22d1e140fd140f78b8b706ee0a6a1f0e0a25283825362939263d24a34a241af30ad2e2140fd0e22e74bff0e72d220a0a2e2722e727271e20a0e2422e72727d220a3e22e349f422d02e1c5f221a0440d220dd22d0349f349f1a1ad1e1a04e22e01e1c5f4bdf1c5f4e18af02d20a00a2d00a23a04a20a05080805061a9091a600c417f02e18af00a3e4d2e201c5f1c5f4bcf1c,0x351fd0a0a26eef6e8f6d8f351f6ccf6bbf2e0a13122af22af4cbf22af0a487f2e0a111e351f0e22af669ef11421f330a6eefddd2d2d6e2fd351fd1e351f57caca73e0ad0ad2d7d4a21d2d4a71d0a350fd6eef0e0a6e7f6d7f350f6cbf0add226d4f54457caca72e0a030226f226f4caf226f0a486f0a456f33e0a6b5f0a6aef2e0a0e08800e226f60110698f02d17d1241af07335a5add5add26def26d3f5a6caf6baf5a3a13a1220f220f4c9f220f5a485f5a6b4f116a7f3e5a0e220f669df69cf24a4a12420f3a3addd0a0a2dd0c6d3fd5ad1e5a57caca7220e5a768ef7d0c0c7420f3e5a4a7121e4d0e46c9f2e2034ff34ff4c8f34ff2484f2e21e42034ff34ff2604a205e2d525a5a4227caca20c223a0e20a221acf5e25a1e4d1e4d44d2ca22cc2725a0e46d6f46c]) t_cfg t_l_7 t_n_7 rfl (by decide +kernel)
def t_d_8_1 := dS 828 [0x3e214503746e214508930821450a4d3721450a4d8930840d21450893082145e80893082147b0362147b08937214080893771d21503671d215089377c214508930821914508930868245089374921458937da145036da14508937da2145037da2145089308fad1450893738218145030840d2181450308218145033c08218145e803082181408037c821845037c821814503087c21814503082181450334d082181945037218191450308218450893721814589372181450893081a21450371a21814503088ed218145030821814503b4d082ac1450372ac1814503086821814537682181450308288181403721095036218109503749218450374921814503087a21814503082110d45037218110d45030838271403740d27140372714033c72714e8037c827140377c271403727140334d7271914037682714037492714037271408937271814037f0d27140370dd271403727140310e7274d71403748214036482714037a9d271403727140a0d3728814036288714037bb271403727122e403738e9214507e921408037c8e921450768e92145030849e921450308e92145089308e92181450308e9271403740e21450372145f903738214505872144a036214080358701e214503726b145037c821450587682145035808492145035808214508935808218145035808271403587382821450308282145e803082821408037,0x2b1d145037492b1d14503082]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_8_1 : LevelN true t_T 8 t_d_8_1 := levelStep_fast (nl := 1898) (nx := t_x_7) (dH t_P 1791 6535 [0xdf1e870ef81eda7e0a11eda4defda5e0ad1d72af1dd1d1e810eda15e0a0e1d13a11d1dd15a12a11d15a5ad11ef1164a1e1d11d1e128e111ef11ef4ddf11ef1d110a110a114a11d110a0a0e19a1d510e8117caca3e16e2ac2422d200e1b2264a220d22122355f70df2e201b1b4dcf1b2d220a100a223a22d220a0a0e211d520e8227caca29a1e20e14a110a110a11d11d110a0a0e13a1e2d3e226ef1411d10f7f81811d150e1b116d1ca11da175e10e26e1d1e10a111b1b4dbf1b1003a9a9add9a3c1e9bd0e9bd9b9a9a6d9a4a9a9ad9a0d9ad9a9a1221bb70cfd9ad3e9ad9a0d9ad2e9a112e9b704f9bd0e9bcadcad7222e9a09b9b4daf9b1e9a1dd710e5cd2e5cd5cd03ee5c2c4a2e8d8d0e80e1d1d5c5c12cd8d2e8d858d0e82c2cdd2cdd1e2c50e8aeea11e5c4d9f5ceaea1e11e5122e40e26f0f46cef6bdf5e2354f354f4d4f354f0a48af0e0a0e26a9f24e4354f354f2da23f1f2424f3e2d525a5a4227caca2d2d223a222e0a9e24225ca2276e2f226d4f353f6cdf2e20e0a226a0f0e2352f352f4d3f352f2489f26b7f2200ee0a221e353f352f352f2da23f0f2423f0e20e5b2242255a5a45e09cf54456fef226eff6eaf6e9f26dbf26d9f5d446c2f51e09cf6bcf1e320f23a53a3a2e320f5d521e09cf4d2f09cf0e320f488f1e320f26b6f282826a8f21e5284320f2555e09cf69ff23eff696f68df2422f685f3a3a2,0xe24e1d1e10a0e22e10a114a110a22d3e2131313133e1d9a358fdd9ad9a31221358f766fd9ad1e9a3111e358f8761f5d0e357fcadcad7221e9a6b9f7e9a3a3a6a6f07b9a0357f357f9a604a4a00e9add0e9a141af00e9ad2eea4e356f5cd0eea0e1d1d356f356f15cd0eea15dd5dd50e356f50e84eea6b8f07eeea63ff0eea6a5fea0e356feaea16eaea14a0eea457f0eeadeaea1558817e0a2e3a46eda3a1e81e0a73bf2e3a1e8712f81eda11ee0a2d53a3e845263a3a290e3ad3a4a24a3a3a24e0a2759f5e8759f03ee8752f6e874efd8801eeda1e81e0a73af739f2729f2724f4add24a271afd1e8711f81eda06ee0a21eda4e8fda3e0a21e8d3e8753f1e80e4751f45eda1e81e0a746f0a738f22723f1e8710f81eda7e0a21eda4e7fda3e0a28d1e8d0e8420eda2d72af2dd22e0a2dae874ef55eda5e8737f730f728f722f1e8709f51eda9e0a1eda4e6fda3e0a0e523a2e8d8d2e8d8d2e8d858d5e8242f1e822b3e1b221e2c5749f2e8745f8742f2e8736f22721f5ddd704f50e242f1b5b5b3e851e21e521e242f4e5f242f3e5b29e8d85e61e80a0a5e6720f9e64a0cee0a0e4ad4a4a13a4a4a1d54a2e86e64a4a17e0a1dae8d04eda1a0e80741f2e0a11735f10171ff0880070ff02eda00a741f5e0a1d13a03a171af04e80709f5d0619091607e0a2e01eda4dffdade0a0be8d85eda1e80a0a11d1734f172ff171ef71,0x556c3f6a6a50e362f53ef362f548df2a2a2e5dddd4e361f2bddddddd3c0e361f2bd5d5360f7a3f7a2f361f2b2bd2b5acdd761f5704f56c2f562af50e361f53df361f548cf53bdf2e5d7a7ad4e2b1ad7a7a0d0d01e2bd0e2bd0e2bdd1e2bd4e2b5503c55d5508550360f55080f2e2bd2b0e50acac15ee50deaead4e2b1adeaea1ad1ad1e1a01e5d5e505a6e501e2b53af2bbe5d55080e2bd0e2bd5e2b5505a5a4e50deaead4e35ffba760f55080e56c1f0e562ff5502e35ff5502a02a02a02a02a02a050804a4e5d5e501e5a02ee548bf8e5035ef0e478df435df22da35ef44da783f22774f1e35ef769f35ef0e35dfda6bdf07ee0a26a9f22e35ef6e0a45af3e0a2d0e35ef420e35df2d779f2dd21e0ad0e0a6a9f3e0a22d2e5bd0e5b230e88e092f5787f0e5b23782f22773f5ddd761f51e092f4e5b6bcf06ee5b23a0e5b6a8f0e5bd5b5b2530e092f5b5b22b0e5b3f8f5b5b2459f38821e35cfd35cf35bf33da35cf88da781f131772f771f1e35cf768f35cf35bf35bf1da6bbf14ee0a458f0e0a13779f3d31d0e35cf810e35bf14e0ad0e0a458f3e0a11d15add1e126e16baf3e13a16a7f1e5a35af35af163e1d110a0a0e19a1d510e8117caca4e1d110a110a114a112e322122359f767fbe203202323032022d220a0a0e211d520e8227caca29a20a0e2d0e2d220a100a223a20d110a0a4e281811d1522d1ca11da171e1,0x7bff7bef3c1e1a02e3c80501e3c50766f070cf06c7f0635f00e367f542f367f2e041ef050d052e0d88d4e366fba2ad8baddbadbad1eba850e8557dbf2a52a7a5f52a52a50e8765fea8708f856c6f5634f50e366f541f366f5490f2a2a55ea55ea0e57ad7a7c8f2ad7a7d0f2a2e366f7a62a3c2a4a2a4e855760f2ad7a55d2e84e2b1a2e1010101083e57daf5e508ce56e0855d0e5d550080f2e2bd2b0e50365f365f7e53e5cd2e5cd03ee5cba4a8814a13c0e811d1badbad1eba8364f3e8557d9f2a52a7a4f52a52a50e806eeea1e11e51dd8d8d4e2b1ad881ad1ad1e1a0550e8557d8f5e50850364f2b2bd0e2bd5e2b5508813ee50dddd5e080fdddd360fdd7e8fdd1e080f764f5a707f5a6c5f5a62cf5a0e080f540f080f5a48ff5a3bef5adddddd3c7a3f7a2f1e080f0e360fd0e5add5adddd4e080fbabadbadbaddbadd1ebad2ad5d2ad57caf557bdf2a7a3f7a2f554e080f55a5a2a763f5706f56c4f562bf50e080f53ff080f548ef2a2a5799f55a5793f55a5dddd82ad8ddd2a0e52e080fba62a3c2a4a2a4a2a82a363f7bdf2a556c1f2add556a7a6ad2e2b6a6a1ad7a7a0d6a6a1e1a01e5d6e50ac07ee5d5508550363f4e2b5503c3c503c7e50d2a8d86add6ad6ad0e5ae362f6a6aba2ad2ad4a2a82a4a2a3c2a2ad6abadd1eba2a52a5360f7bdf360f2ad2a557a1f552a52a526ef26ef2a762f5705f5dd52a62ff2a,0x821f2e4a2a12a7fff7f6f2a7ccf2a7b6f7a8f1e6884a768f1170ef116ccf163bf10e6547f62e179cf2a2a1365f66d0e6d5e64a4a12e84a4a54a4a1d151d9e5c684a1e8110101010814f0e811a7f5f7e1f1a7c2f7b5f1e1a0880aeea6e00e8d0e8d880080f2e5cd5c0e80365f8058803c5eea3e8d2e8d2e8de64a4a3e87e4a364f4a364f2e87f4f2a7a2a7b4f7a1e6884a0ceeea2a2a1dd1d1d4e369f64a10e84a1837f101820f010104a4a1d182cf0d181bf02e369f160881813f812f1806f11a7f3f7e0f1a7c1f7b3f1e1a01e80503c0500e106cbf063af00e369f546f369f2e0457f050d051e01d11d5e61e4ad4a830f7e4a2a117fef360f2a7cbf2a7b2f7a7f1e65a5a4a1e16caf1636f10e6545f62e179bf2a2a1dd0e4a1d80e4a13c4e62e4a1363f363f4a4a54a4a1d1516ad6ad2e368f6a6a64a04a0d1e4a818f04a04a0811f0805f07f2f7f1f7dff7def6a7c0f6a7b1f1e1a0acac0767f070df06c9f6a6a00e368f544f368f6e0dd808dd00e4a2e368f1a603c818f03c57b1f02eac0505043af0d0504a184a4a1d16a11d4aac2e6d661e4a1080f4e68e4a81ff3e4a2a117fdf360f4a360f2a7e8f2a6a2a7b0f7a6f1e626ef26ef4a1e1d4ad1e4a1fc4a516c8f6a6a10e6543f62e179af2a2a1dddd4e367f6d4a04ad04a4a818f0d0e4a04a0dd808dd00e4a3e367fd367fd1a60acd0810f0804f07f0f7eff7ddf7dcf0,0xf447f2e01a8f0e1ad1a0069bf000a1e0d9a9ad2e36ef7b07bd08b9a9a78b78b7078b776bf70a00a7d04a72e0c02e36ef080d5d00e36df790554f9d760d9a9a0875f0d0e36ef00817f078b8b00a03a04e0c714f0c0c67ef1e0c036ef8e0c416f0c0c40df1e0c036ef076af9a9a04a3a3a003c0e0d001e36df553f36df00d0e0d4e0d9a9a0d036ef36ef0e0d0036df708bd8b000a2e0713f6cff6e0416f00e0c008866f0e885af859f2e36cf6a6a5c84bf846f88840f83ff839f6a6a825f0e36cf5c816f80cf88803f802f7faf7e5f6a6a7baf7aaf0e36cf5c0e8769feaea710feaea6cef6a6aea0e36cf54ff36cfea492fea3c3fea79efea795fea36af85af859f0e83e36cf66add4a6a4ad82cf6ad5dd7c8f6adddd56aeaea63ff6addeaea5cd9e5c2c2e1832f1824f5c5c12e2c7f9f7e4f2c7c4f7b9f1e2c7a0e804eeea188136af4e5c881d14a14a88150eead5eea4e836bf3e5c85bf5cd5c5c1e81080f5e5c6a6a2cd84a2e8d8d0e81183ef116a1823f5c5c12cd8d2e8d852e8801f87f8f7e3f6a6a7b8f1e2c7a0e8deaea1e81fc09eeea185af859f0e8d836bfdd0e8be36af5c5c84af8883df838f831f829f822f4addd4ad81bfd0e36af5c815f88800f7f7f7e2f7cdf7c3f7b7f7a9f7d0fd5ddd5d0e36af5c0e81eea6cdfea63cfea6a5fdeaeaddeaea0e36af54ef36afea491fea3c2fea79dfea794fead11d5e687e4a,0xa8f0e1ad1a00d000a6e00c00d0e02a1104e601e4ad3e4a01010d110283f283f008c5f00e6896f604a88df00e12e00e655bf66e001ee4a10c0c4a4a1e1d11d283f283f2a02add01e64ad88df3a3e4ad11d2e283f7b2f283f8c4f1e6897f6895f60e3a6d3f0643f0655af420f1875f1dd4a9ad9a4a4ad04a3c3c7b2e64a3a4a4a04ad0dddd4e29ff1add1add1a8c5f8c4f890f1addd0e1a0ddd0ddd07b2fdd3e29ff894f29ff893f1a2b07b1f890f0d0d07f0f7effdd29ff1a1ad1a0ddd00e3c076ef0717f06d2f0642f00e29ff559f29ff2e0886f050874f052e0dddd5e29efd29ef9d9d90e1a8f1e29efd29efdddd897f88cfd2e29ef81af29ef1a8f91a8f1a8f76dfca716fca6d1fca641fca29ef99cadcaca554fcaca493fca3c4fcadddd2e29ef1c01cd1ad1ad1ad1a8f1a8f1a29ef29ef1a1ad0dd0dd0896f895f88ff0ddd29ef29ef1a1a819f1e1a0ddd0ddd0ddd5e29efd29efd00e1a8f1a88cf88ff076cf0715f06d0f0640f1e01ad1a0553fd2e0885f0ca0873f0ca02e32202e3a032231e3a044032203a88df3a2b7f2b7f00d036ff1a1ad1a04e22e00e36ff551f36ff2e0d00ee3a00c0c4e3a03220d3a03a202b7f2b7f0e1a818f2e1a032204a4a00ac0e07b1f001abf0e1ad1a9e0d9a9a04a4a0d003c3c3e1a1e01c1c0d0e0d0e0d9a9a0420f00323f0e0d0018ef0e1ad4e1a550f1a0c0c00416f009ad9a9a0448,0x3a3a00e102e4a2e00e6560f66e04a9a3ad3a11d003c4a7b4a4ad4a284f284f3a2a3a3ad3a0d664a4a1a8f3e632231e4a13a202e284f81ff284f2e63113d4ad112e284f7b0f284f8ccf1e68aff689ef622d4ad4a4a0c4a06d6f3a3a0655ff495f4a4a241ff187af13d33d37e2a1fd2a1f2e2b1f339b1e2a1f3d9a9ad38ddf332e2a1f81ef2a1f0e2b1f9b770f9a9a719f9a36d5f339a2a1fbbbb9a0e2b1f55ef2b1f9a494f9a3c5f9a2b3f8ebf3372f30a30a34a3d2a1fd3e2a1fbb533e2b1f63371fd0a39a9a3a39a9a76bf3dd0a3dd0e2a1fd30d308e3f33d2a1f81df903f9a09a8ebf308ddf8e3f2e2a1f8cbf2a1f8caf1e2b1f89df2b1f89cf9b3376ff718f2b1f55df887f9a876f9a00d3a3a4ad2a1fd1e2a1f00e2b1f60289f4a34a3a030e9a076afd0dbbbb09a00220e0d9a00a10010080e08c9f00da0e1a89bf1a1e04e9a0dd2e01a8f0e1ad1a00d002b3f5e03a9a9ad9ad3c1e9bd2e9bd9b9a9a6289f9a4a9a9ad9a09a9ad9a01221bb81cf2a1f9a2a1f1e9a8eaf9a0112e9b8c8f9b8c7f1e9b89af9b899fda228e9a1d33d33e2a7fbb33d02e2b3f331e1a039a9a38dcf3302a7f2a7f1a1a81bf1e1a02a1f8ebf3223fd3508080500e2b3f1a90d9d1a60370fd00e9a36d4f332e00e2b3f55cf2b3f2e041af00ad0a0ddd00a1cdd1c0300330e0d309ad9a08dcf002a7f0e08c6f002b3f0e1a898f1a1e02a1f0dd2e01,0xe375f56bf375f2e0422f050880f0501e35e289fd289f2e2b2f336289fbbbb631e9a30e4a1e289f8d2f289f0e2b2f8a4f2b2f6772f9a9a71ef9a36d8f339a289fbbbb9a0e2b2f564f2b2f9a889f9a878f9a373f927f333a33a33d0e289fbb1e63ddd9a3d3289fd9a4a4a927f30e4a13312e289f821f289f2e63113112e289f7b6f289f8d1f1e68b3f68a3f633771f71df6563f496f4a4a9a421f187bf100908f3a3a4ad04a3c3c7b2e60e4add4a04ad0dbbbb09a1e0220e0914f9a00a0a10010080e07b5f00da0e1a8b2f1a7e04a0902f901f03ad3a3e01a8f0e1ad1a00373f002b3f000a00371f000a5e03a4a4a8fef3c1ebbd0ebbd1e6289f4a4a0e9a0121e4ad9ad1e9a111ebb87b4f7a8d0f1e68b1f68a2f6228e9a1d33d332e373fbb33d02e374f331e1a0289f927f3d33a03ad35e1a390af30e9a8f9f9a0288f8e4f8def373f373f008cff0374f1a1a8a1f1a03a00a00a0a8faf000e9a36d7f332e00e374f562f374f5e01cdd1c0d309a9a08e4f8def0330373f373f0e1a820f2e1a04a08e9f8e8f03ad3a6e1a0e0913f300a0a10010080e07b3f00da0e1a8b0f1a1e03a000a000a002b3fde01e3ad4e3a332238e3a432233a7e2b4f4463223d3ad3a0e4a1e284f8cef284f0e2b4f8a0f2b4f61e22e3a5e420e2b4f561f2b4f2888f2877f21e12a11002ee609e4a01010909f110d4ad4a284f284f008cdf00e689ff60,0x7af1b3fd3e1b3f60a10e4a10a14a4a4e226ef1e4d4422d11e1b3f66110e24e11e4a11acf1acf6e411e656ef67e10a7e46579f610e614e4a10a0e3ad4e3a331135a4a5a2e4ad4a53e3a43113d4a4e377f8e63e4a3e3a9e4a1e1acf111b3f4abe1acf62e19a0e3a2bcf2bcf3a3a3935f92ef3929f8e2f0e3a2bcf825f30a2904f28f8f38edf3a8e2f2e2bcf7baf2bcf8d6f1e376f8bbf376f8adfda22774f723f376f56df424f2882f228cf0e3ad03a3c3c7b3a00e376f3a03a4a24a0e3add3a03ad9a9a3a0e9b946f9b9b331221bb824f917f9a90df1e9a3112e9b7b9f9b8d5f1e9b8baf9b8acfda224e9a13a3a28cf5e9b68fff034ad4a302b3f034a4a1372f908f7e9a3a3a0e9a3a3c1ebbd1ebb3a3ad9b9b3a3a1a8f0e9b3ad3a4a3a3a8faf3a09a9a92df3928f1221bb823fd9ad1e9a18f7f38ecf112e9b7b8f9b8d4f1e9b8b9f9b8abfda22d9a9a3a3a0c8e9a13a9a9a0e3a9a9a28cf945f7b07b00e2b6f6338e1f2291ff4a8e6f20d24a028cf822f916f390cf0a0a28fdf328bf8e1f4a34a0a200a28fef2b3f302e28cf7b7f28cf8d3f1e2b6f8b8f2b6f8aafda226a6f0d02b6f56cf423f2881f23ad3add0d00e3c2e375f3a3a1e1a0940f93af0931f92cf08e0f8dff0e3a91df3a08befd8bdf0d03c1e1a0915f90bf8088fbf8f6f0360f8e0f8dff506e3c03e375f8b7f375f8a9f1a2b03a3a0773f0721f06d9f3a3a2e,0xc3aac426ef26ef43223977f3a00ee379f440b32233a360f3e3a91df3aaad40b7b0fd1e0b1e2968f3a95bf1e3a2320f3a53a6dbf0e3a2e420e379f57df379f2498faaaa23ad3ad5e378fd378f4a971f4a96df4a3a378f91cf1e378f828f378f777fca726fca6daf3a3aca378f99ca497f4a4aca696963a3a2e92e657af9d693a3ad0e3ad4e3a22e378f4a92e4ad4a378f3e3a43e4a3e3a5e4a1e195df4a957f2e4a954f4aca5e42e13113dade6579f0e614a110a0a1e210081811d1022d6611da663e10e20e1967f1e10a3e2d2e2129bf4411e6d65e14a110a0a1e310081811d1033d6611da661e1288f110e30e133d3e31313131311966f1e10a5e11e3ad4e3a331138e3a401ee61e12e4a5e410e6571f611e4a110a4a4a3a3a8e4a2e12e31102e4a031133e4a04409e4a010100e102e4a2e00e6570f61e0221100a9e3a04a4e3ad3ad5e26efd26ef8e1b3f64ad4ad4a3a26ef919f1e26ef827f26ef1e6dddd1acf3a3a47bf1e26ef1b3fd0e1b3f61acf4a4a428f3a3ad0e3ad4e3a24e26ef2e4ad4a26ef3e3a43113d4a4e1b3f8e63e4a3e3a9e4a1e10e1acf6e46d1e61e11e22e26ef0e4d48b1168b2268b4462e1226ef918f1e26ef826f26ef1e6776f0e1acf725f1acf1acf247bf20e3a1acf1acf12e26ef1acf1acf13e1b3f56ff1b3f1acf761428f10e4a1acf1acf1d10a10a1775f10a10e3a10a2518481541b3f1b3f5,0x82bf078b8b077af20a00a2d00a23a04a20a050808050679097600c03e18af77bf1e18af220e3a22e01e1ccf583f1ccf0e18af432f1e18af03a3a1e22e04e22e00e1ccf1e02e21ccf1ccf582f1ccf005e20d0037cf37cf0e078b8b0e00a0e01e3a03e31132e3a49e62e4a12e3a8e4a779f1172af15e410e6581f62e128ff0e3a4a2d50e4a1884a451da2e6d63e4a10a0a1e4add2e4a110a4e28181197ff17a22975f6611da661e10e20e1960f1e10a3e128ff4e31313136e11e3a213a223a20a13a10a2de28ff97df28ff311393619161b1b2260e28ff64a114a114a10a14a10a196bf1228ff925f920f1e28ff82af28ff1e61e1775f10a1d10a1e210e28ff10e37bf580f37bf2e14a0e14a1e10a7e20e28ff1197ef128ff311322974f11e37bf6631131196bf3e10e20e195ff1e2956f01ee281811983f17a1b1b979f1b1b11da1da110e20e196af1e10a1e133d2e31313131e100ee2d221182822982f22a4f2297cf22a4f3223978f1b1b22da2da3223228bf0e291ff12132a4f829f969f1e20a7e23ad3add5d526ef26ef3a3a320f52e37af3a3a1e2b54a972f4a96ef4a3a4a91ef526ef26ef4afc51e6778f5727f56dcf3a3a2e50e37af57ff37af5499f4a4a53a3ad0e3ad4e3a331130e26ef3e3a43113973f4a4e37af8e63e4a3e3a9e4a1e195ef4a958f2e4a955f4a55e410e657ef62e13a280e3ad2e3ad0e3a33223a,0x1e22e37cf422d08b2278b2270440d220d22037cf37cf0]) t_cfg t_l_7 t_n_7 rfl (by decide +kernel)
def t_d_8_2 := dS 831 [0x72145e8085d3082ac145e80308c3d2145e8030821450aa372145e80aa308382140803740d2140803721408033c721408e803743d214080379ed214080372140803e8d72142ed08037a3e21408037d8214036d82140803721408c2d0372881408037f3d21408037214083ed03738c821450308c82145e80308c82140803722c145037c822c145030821450fb37c821450fb30824b14036c824b1403721c145037c821c14503087c382145077c214080377cc8214507214531d03721450f2e372173d503656e214503721453ad0372140ae036214080334d7382191450738219145030821914503c7219145e803082191408037219145034d7c821914507c8219145030811d214503711d219145030843e219145030821450fcd372191450fcd3082ac191450308c5d219145030821cc450372191cc45030838682145030840d6821450308682145033c08682145e80308682140803768c82450377c6821450308682194503768219145030821f8450621f8450376821f845076821f845030821450fa66821450fa768214503fa08b5d21450372a914036682a91403722b1450376822b145030840d4921450308492145e80308492140803749c8214503087c49214503084921450334d08492191450308496824503749682145374968214503082145050d37492145050d30849214503bae0843e21450372148b036492148b037,0x382145e80308b5d2145e80308e1d2145037e1d2145e803082145085d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_8_2 : LevelN true t_T 8 t_d_8_2 := levelStep_fast (nl := 1898) (nx := t_x_7) (dH t_P 2448 6070 [0x3a432231e3a281f4460e25e420e380f58df380f2d32d233a88df3ad0e281f41e64a24ad29a1f05ee3a924fd3a3a2a1104e606e4a010100e12e00e658cf6005ee4a2e199ef110992f0e281f000e604a88df2e0922f4ad4a3a11d281f3a2a3a3ad3a01e632230e3a88df3a02e281f830f281f2e66def3a3a0658bf49cf4a4a2d34a2d24a300d04aacac42e64a2204ad09a0f113a11993f281f3a5a5a2a3a3a0e63a4a3a13a98df191bf4a2e3a223a224a20a23a20a2de16cfd16cf1e1abf2393629262e1b0e16cf1b3d22d30a3370f20a22b3f3dd2288ef88bf1e16cf82ff16cf0e1abf1b77df2272df2277af20a2d20a2e20e16cf20e1abf58af1abf249bf23c8f26e3221e3232230332202d2216cf82ef5e23a0e23a200a1e2991f16cf20e16cf2e1b288ef88bf1e27e3221e3223323220e0212237ff82df5e216cf0e21e3a2011990f7a20e82e1b29a1e23e32202e3a032231e3a044032202e3a02fcf2fcf1a1a82cf1e1a04e22e00e37ef589f37ef2e016cf1e3a2d53a080883a05063a3a093a3a0371f3a00a0e3ad1e3ad3add5d5acac3a3a320f52e37df3a3a1e2b5ddddd3a3a88af1eac3c50e37df2b77cf572cf56ddf3a3a2e50e37df588f37df549af53c7f52e32202e3a032231e3a044032203ad1e3a0acac1a1a7b1f1e1a04e22e00e37df587f37df2e0d0e3ad2e3a2acac3a02e37df0e3a88af3a053a3a098bf052,0xd6d69a6f68d8f1e6d5d5360f360f55a3c1e2b55a5a4a4afc577ff5731f56e1f5648f50e382f59af382f549df4a4a2e5d11d5e61e4ad4a9aef7e4a2a11d0e360f2a7b2fd1e63e4a1e16e0f1647f10e6599f62e1d2a2a1dd1e6dd1e68d8f4e62e4a15a5a4a4a54a4a19b7f151d11d5e5ad5a8b1168b68b60e5a62e19a5f18d7f1e5a833f5a1e677ef10a10a1d10c72e5a157818751669197610a10e4a13e5a68ef1e5a171711e1b1f595f1b1f5a7110e4a114a0e5ad119adf6e1420f1e5a2a2a10e62e16dff166594f62e1d0e1d0e18d7f1d5a10e5a2e60e10a0e11e4a114e1b221222fff832f5e21199bf7a20e82e1b29a6e2023032320231e20984fae3223322339aaf0e3220285f831f9e2985f2299af285f20e82e1b228cf1e23e3220acac432231e3a044032203a9a9f1e3a00ac1a1a7b1f1e1a04e22e00e381f593f381f1e029a4f28082e3a2363f363f3a02e381f3a3a03c3a053a3a098ff050e3200e31334a4a372ff658ef3e3d03acac42e632203d2e311997f282f30e8330e63289f4a31398ef3930f332e200e22e0229a3f200a0a10010996f00883e1a004e2d203a3a23e01abf0e1ad1a5e03a000a00370f000a5e2ac2422d20221e6330e2021224a4a5e2938f3e211995f7a20e8220e624a1e210e30022032e033d303a3a26e1a5e039a2f300a0a10010994f00883e1a0373f002b3f000a000a003a2e03e32232e,0x10a0a9d5f11373f8e4f8def9c6f0e288f7c1e61dd2e1d1288fd4a2e13118e4f8def02e288f837f288f2e60e13a18dcf1e288f1e69e19e6f110a0a0e1009cbf010e82e60e1970f2e101e9cd9c0e383f61e9cd9ecf9eafd1e9c0e383f64a9a8f4a8dbf1e9c836f9c1e64a9e7f4a9e6f6e6ffa64cf2efa0e383f59ff383ffadfadfa49ef4a4afad3d3d3d39e9cd9c6e383f3369cfafa64a4a1223f10a30a12b3f351838153619391634a1d14a1d11318daf1e9c835f9c1e64a10a14a10a1780f1fa1732f1fa36e5f331efa10e383f59ef383f177ef10a1d10a2e11e9cd9c5e619e2f1d1e9c1e69b0f00ee4a0e19dff16e4ffa64bffafa2a2a10e659df62e11e4a8dbf4a4a9c2f9c4a1e9cfa6e64a4a10a9d4f1e4a1fa0e4a9b9f4a4a1d11d2e9cd1e60e13a18dcf1e9c1e64a1e1d1133e4a1e1288f9e14a119d4f14a4a118daf19c1f9c19c9cfa2e610a5e19e8d86eda61e83e0a4a9a7f4a8d9f1e8834f81e605ee0a9d9f11d5e293fd293fdae61e4a9d5f4a9affde4a1e16e3f164af1293f2a2a10e659cf62e19c9d4f4a4a8d9f4a4a9c0f293f0e4a1886e62e4a10a4a4a19b8f10a0e13a7c7cdd7c7cd6e7cdd17e64a1e1288f14a4a1e1d112ce19c11d12e4a119a19bff7a10e82e64e13116e298fd298f9e601ee4a0e136e2f331298f2a2a10e659bf62e19c9c4a1372f4a3d50e4a1886e62e4a10a4a4a1d10a1dddd4e382f66,0x9f33a8e2f9d0f2e2f9c8f2e2e2f0e388fda0e23f1f9bef228bf3a11d2e2f3a5a5a2a3a3a0e388f3ad4a1213a3a213ad3a94bfd3a13a0e7ca0bf1124e19ebf110a0a0e19a19cff7a10e8110e11ef6e128bf7c7c2a2a1e11ef1d114a4a4e14a110a11223f110a1e13a3a0e13a5a1e7cd1e7c3a3ad11ef11ef116164a1e1d1e19f7f1122e1d1e15a3e1952f119eaf110a0a0e13a19cef7a1884110e11ef4e13a110e3a1128bf28bfa0afa09f2e28bf0e387f63329aaf28e1f1d2d4a218dcf28bf838f116a7f1d1387f5a9f9e9f39e1f0a0a29d8f328cf8e1f2b3f38dcf0a210a29daf4a319cdf28bf9c7f2e28bf0e387fda0e23f0f9bdf2d3ad3adddddd0e5aae386f0b9fcfaa9fafaa9f6f9f2f3a9a9f3a3a0b8e0f8dff0bddddd0b7b2f9fdf1e0b782f5a736f5a6eaf6e9f3a64ef3a5ad5ad5a0e386f5a8f386f5a49ffaaaa5a9f1f9e8f9e4f9e0f8aa9def89dcf9d7f9d3faa3c8e0f8dff3c57b2fd3e360f5aa2e386f0b2baa0e3a5a5a3effaa9bcf9baf5aa1e35e385fd385f9e6781f11734f136e8f331385f2a2a10e65a1f61288f2e4a13a01ee4a10a10a4a11289f00ee4a10a10a4a4a11d7c7cd1e124e19e7f110a0a0e1009ccf010e82e66e19daf3a3a7c7c2a2a11e6d611288f3e196cf11d33d335e288fd288f2e384f336288f7c7c64a4a113a33a33131313130e136e7f331288f7c7c10e384f5a0f384f2e19dff10a,0x3a33f3d35e2dffd2dff9e223f2e19b1f318e9f8e8f1e2dff83cf2dff1e223f0e136edf3312dff7c7c10e223f5aff223f2e19c9c9f0f10a10ad14a12b3f8f5f353818351639193610a14a14a10a10a16ecf1d10a1d3e31e13392bf30e133a30f0e38f5f31131313135e19e6f110a0a0e10e013031310288f0e10a113a2e100e30022030e033d303a26e1a5e039a2f3010d00883e1a0d002b3f3e04a10a10a128ff2e3ad0e3a3311383a82e3ad3a53e3a43113d3ace38af441b1e13a4a10a14a10a3a0a4e3a926f3a1e38bf83bf38bf38af38af11b1e1d3ad1e3a10a3a0a5e410e38af5aef38af2e14a110a0a0e3d33110081811d1033d138af11da161e1288f1e10a103392af32e1223f0e13a33a24f311313131311d1e10a4e15e3030e0338f5f0e3d35e1a003913f3012e0da0e1ad1a00d003a6e00a00d001e302e1011458f0e1012e010100331e0a11454f0e1464f0e1012e010101e0a1e0d2e0a2e389f128f0128fd01e0a8b78b7078b04e0a16ecf13a03a1d02e389f080d5d061909160a19f0e0a0e1010389f389f0083af0101000ee0a66bf0a2e01e1d5f5acf1d5f0e0a454f0a0a450f1e0a1d1389f02e1010080e0d0110102e103e1d0e1012e010100a1e01e31d5f1d5f5abf1d5f2e0454f00e0a0e10e3a2e2f2e2f3a3aa0cf3a2e2f39fbf9f8f39f3f3a3a28e2f2e2f839f783f738f11388f5aaf9ecf39e2f0a0a29d,0x1e60cee0a29e8a53f54eda60e851e0a4a9b2f4a932f0e84afc51e605ee0a8823a2e8d2e8d8d2e8d855e838ff1e822b3e1b221e2c7a8364f3e8a3df8aa2aa931faaddaa7b4f7a1e0b0eee5b21e29dfa45f29df2e38ef88da9f8f9f3f3392ef929f1e29df840f29df0e38efdaa36fa31f33a28f38f8f32e29df30e38ef30e0a6f0f330a29df880a0e38ef5b6f38ef0a4a0f0a3cbf0a45af30aa20fa1bf1e0ad0e29df830e38ef3dd4a34add38f8f34a39c9e6f9ecf330a3d1e0a1e30a0a1e30a0a332e0a33883ff33a37f313a3a0e384430eda38e0a0e311d030e8300eda3a2ef031d1302b3f334a129c333a022e0a38ef8e8a44f87eda1e8d0a4a2e0a19f7f13192df928f1e883ef81eda0ad3a33f0e38f7f32e8313130eee0a1330e0a38ef3e30e800eda330e0a331a22f20d210883df33a35f0e3a2df0e34a313a2028ff212b3f300e830eda38e0a3d33d33d38d800e82e38df331e1a0a3af30e8a3df89f6f9f2f3392cf1a1ad1a1a7b3f1e1a0364fa3af3a34f33a03a38f6f050d0d0502e38df1a2b088038836eff332e00e38df5b5f38df2e0459f050a1ff050dce8d05e60e809e4a01010d0ad11012e010100cee0a0038cf833d01e608801e4a927f3e4a010101012e010100a0a06eef332e00e65b0f62e0458f00a19f000e4ad8e4a13e0a1e13e3111e31131e0a1133111e3131313130a8e11e31d010e82e610a2e13dd3,0x54a1f4a4a2e51e35e687e4a93ff2e4a3113d2a33dd1e63e4a785f1173cf136f7f3310e65bcf62e1d2a2a1a38f66d0e6d5e64a4a12e84a4a54a4a1a6af1511e0a5e391fd391f1e0a8b68b68b68b62e19b5f1936f1e391f847f391f1e64e0a16f4f73a13a7d15781875166919761be0a6f6f5e0a11e1d6f5b8f1d6f0a0a110e4a114a0a1391fd2e193bf11458f110a0a1136f3f331391f8810e62e1784f1e16f5f1665b7f64e1d1d1d391f1391f391f101f2e610e0a0e14a110a111e8a65f81eda1e89fbf22935f1e8846f81eda00ee0a20e8d1e820eda2d4a24ad2e2a5ff3e87e0a238ef3e0a88d88d2e8d5e82e1b221e1a08a61f1e809faf221a1ad1a1a7b5f1e1a000ee5b2e00e8a5efa5df0e80a5af3a0e805880d0503e390fa59f390f0e80365f4e5b4e8d01e60e806e4a01010ae0a04e4ad8e4a103ee0a04a3e0a00a3cf4a88a5ff5e8d04ee8dd7e8deda1e83e0a9daf9b4f22902f901f4a9daf370f24a22b3fd1e8845f81eda0eee0a207ee82e3ad3a53e3ad3a841e0a91e3a262e3a1e81e0a4a3a3a24a2371f2e3a934f3a1e8844f81eda0eee0a29e8d85eda5e89f9f9b3f96ff933f1e8843f81eda0fee0a2e3a41e0a1e3a1e81e0aa3ef0a4a2e3a1e8842f81e611ee0a2d53a3e845263a3a293a3a20c3a0e4a3a3a24e0a208ee8a56f6e8a53fd887eda6292661e83e0a4a4a24a4a8fef4a4a3a24a20c8fef1e8841f8,0x30eda3dd34a4a1330e0a14a333a322a1f334a9e30e832eda30a0a1e31d2d4a213884af5e0a33a85f0e3a80f0e32b3f334a2116cf334a31a7af830e8330eda32e0a3e38830e88e395f0b8a61f0e8a3af39fcfaa30b940f93af0bdd0b7b6fd1e0b787f38742f836fef335bd5bd5b0e395f5c6f395f5b4a4faaaa5b365fa3af3a84f33a33a39d3f3a76f5a74fdd3dddd532e395f0b2b32e5b3f8f3a6ffa6df53d0e3d35e372fd372f5e394f39b9bbbbb639a4a34a4a34a3908f1e372f849f372f1e62a1f30a30a32b3f34a4a35e372fa76f372fd372f1e394f93663a34a4a0a30c908f0e9a36fdf6fcf366ff39a372fbbbb9a0e394f5c1f394f64a3f4a4a9a6f4fd0a3d39a9a1e36331e4a31334a4a1e3112e372fa74f372f31e630a131289f4a3373ff6fbf365c0f6f3f33134a4a0e34a31a71f372f3372f372fbb2e64a4a33a339a3a6cf33a20a20a216cf3a3a0e2d24a4a3322383a82e3ad3a53e3a402ee393f4463a60f22a39f30a3a0a3e3a0c3a3a4a3e3a1e2f3f848f2f3f1e6786f2273ef22d1e3a20a3a6faf0e3a2e420e393f5bff393f24a2f4a4a23e31183833d32f3f332e6324a330a3131289f34a4a31334a4a373dfd3316f9f365befa39f33372f0e31e4a31a70f2f3f32f3f2f3f42e630e23a6bf2d88d4e392f64a86a38f69b6f6939f1e6364f882bdd2bdd1e2b5884a4afc5ea8856f8f566ef50e392f5bdf392f,0xf2b0eee5b2d33d33530e85885536bf538805ee2b5533883a05f3305aaff3e5d5d551e1a00aee52e0d7a7ad0e505a6e2b1a0e50aa7a7a0aa0aa05aaef1e51e1a005ee5dd0e50d80e503c3c553c5e2b550363f6e50dddd5e093fa91fa63fa52fa41fa04fa02fac97bf8bef8bdf1e093f78bf4c74cf4c700f4c672f4c0e093f60cf093f4c4aaf4a8f4c3fcf3faf4cdddd0eac97bfacac1e093f3c7acf7abf4cdd4c4d4dd4d0d4d0acac4ce093f0a90f0a51f0a03fa01f44942f05d0aa6f07acf57abf1e1a078af474bf1e40a9cf04c0a97f04c00e093f60bf093f04a9f003fbf00dd808da40f03c43a03a480363faa6f02e093f1a2b01e504a6f0d0544d4da8bf48084d0843a03a43c4404026ef26ef4acaa6fac0ae397f42b00440aa0aa0a00faa44941f01e50d05aa0f1e1a0789f474af1e40d0503fdf052e00e397f60af397f04a7f003f9f00d7a7add0e5d5503cce2b557aa8ff7a7a09fdf097af0557acf57abf55d1e1a0d5508550360f360f1e50093f2e2bd2b0e50ac12ee5045b4d0e505a4e2b441a0e50a8ef5b5b09fff4405d0e51e1a07e56e2b609f2b4e5d55085505a5a7e2b0e5d0e5d2e5445b4d788f550855085503a3e505a1e50ae396f3e50a8df5b5b09fef440554a6f53fdf1e5d0e500e396f01e56fff03ee52e01e30a0e30a0a1e3884bf1e0a38ef33a86f333a3a0e3a7bf83884330eda32e0a0e388d830e83,0xb73e0a6a3f0a0a6a0f5e0a21e1d9f613f1d9f3e0a405f0aae2d220a1e282822d239ff221e39ff1b22da8b227d22dd22d39ff84cf3e26a3f20e0a221b1b612f1b22404f82e3a33acdf22ac7f38846e39ef441b3a65f22a45f3a0cf2e3aac3fabef447bafaa4f0e39ef1b78df22751f25e420e39ef611f39ef24adf2403f239bf3a23e842e39ef0e3ad0e3ad3a3a253a3a2d25283a2e8ad2f5e85e39df21e2c7a3223a0bf22946f7aabdfab4faa9f7b9f7a0e39df1b06ee5b288239bf8258823c3522e39df0e5bd0e5bd5e5b2e80e3a3e83a236bf836bf2e8ac6f1e8d8ce39cf2e3a7a447ad8d2e8d8d0e822a44f31e3a7aabcf447b8f7a0e39cf1bd5b5b1e82320f0bee5b23a20e81e3a2883ad1f32acaf231e83523c25302ee39bf1b3223a0afa09f397cf3945f9d3f3d2d28f6f3ac2fabbfab3faa8f7b7faa3f0e39bf1b5e26a8f252d252a9df2a98f20e39bf610f39bf24acf2402f23d33d385884538842e39af332b54453a64f88a43f3a08f33944f5ab2f44aa2f50e39af2b78cf3874df84433555b555b50e39af60ff39af54abf5401f0e533c33a33e842e39af7a2b3d7aa8bf3d7aa40f354788f4d453d3e853e84e2b221a0e508220a07f2205ab1f0e51e1a000ee52e0852399f399f7e2b0e5d0e5dae523a1e823c2e8d8836bf3e850e84398f1e822b3e1b222b5445d2e8d2e8a42f8a06f22943f5ab0f44aa1f50e398,0x4e0a0e3221e322332233223322332238859f7e20e8d820e8220eda2d2d1e28e3298f298f2a30e3a1f3af5f2af4f4a213298f858f31ae2f13a1f617f9e9f33a85f332b3f33d298f30e8330e3a1f30e23d2af6f22d23e2a6f1c22ad5f02e1b221e1a0a93fa92f22a22f0a0ffa0ef228e6f02a6f2a6f1a1a857f1e1a04e22e00e370f616f370f2e016cf20a00a23a00a23a04a20a05080805061a9091a602b3f8f2f00a04aff0d00a2e2d3e21c2201b221a1e2d2d28f2f202a6f856fbe24a222a6f881e1b232e24a10a10a128ff2e23a1e4a10a21e2a8f84a82e4ad4a3e2a8fad4f2a8f03ee61e4aa46f5e4a948f8e4a1e1d1e4a10a1e212a8f2a2a10e6615f61e1ce2370f221182822d22a8f221e2a8f2e1b2261e3224a212af0f2aeff2a8f855f7e21e38f8f4e30bb00e2b3f338f2f20d2d2a7f854f916f33a35f334a332a7f8831e2b3fd2b3f332330ae1f02b3f614f30a32d3d2e36a9f4e3223322332233a0f84ef0a226a3f2e26b7f221e0a0e232323232323225e0aae6f9e0a29e39ffdd3e39ffad3f39ff1e0a97629268b8b2278b78b71e0a4ad4aff24a2dda0df22947f1e39ff84df39ff78b8]) t_cfg t_l_7 t_n_7 rfl (by decide +kernel)
def t_d_8_3 := dS 157 [0x2140b036382140b0372bc145037382bc1450308219c4503738219c4503082cb145037382cb145030840d382145072edd1450372125e45037214c5e03646d215036e4d245036e4d2145037263d45036263d14503754d1450362145e803c7382145e807]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_8_3 : LevelN true t_T 8 t_d_8_3 := levelStep_fast (nl := 1898) (nx := t_x_7) (dH t_P 2814 1023 [0xd22e0a220e3a2e0a21e1daf61df1daf0e0a4b6f1e0a23a0a222e40e2a4bf4867f6a9f220a0a26e420e1daf24b3f2408f278ef3e21daf1daf61cf1daf24b5f1e20e4d423a3f3a3f42278b8b2d2d20a0e2de3a1e81e3a1e8866f81eda00ee0a205ee3a0e86e0ab05f6e0a22afff3a88d8e833addf02eda331a0e801e0a11a14f1018fff08800865f010104e0a0223f13a04a12b3f02e8050619091600fee0a09e8adcf85e61e84e0a4a4a13a4a4a1372f31e80e4a1d56e64a0a0a5e4a94ff8e4a0bee0a2e19e8320f55eda0e851e0aa13f3a3a94ef1e885df51eda05ee0a9e8adbf81e0aa12f3a3a94df1e8863f8de0aceda93e0a9e8adaf82eda3a3a61e803ee0aa48f2e0a94cf3a3a4ad1e81e64a1e0a9e8ad9f85e61e84e0aa48f0a0e4a13a0e4a94cf4a5e8862f86e64a0cee0a4a5e0a10c4a0e3a4a4a1d54a2e86e64a4a17e0a19e8ad8f85eda1e81e0aa11f3a3a8faf1e8d81eda05ee0a9e8ad7f02eda3a3a1a0e804e0a1a11f10e3a18faf05e8861f8860f04eda04e0a04a10e3a10c04e8085df5d06190916013ee0a09e8ad6f85eda1e81e0aa10f3a3a949f1e885cf81eda05ee0a3a3a0ad0ad0e0a9e3a3e837e3a32231e87e3a3af8f228f7f31e885bf81eda0fee0a3e3a3e306f36e3a2f44da1e3a3af6f228f8f31e306f85af306f0e3a2fda1e26a9f22ae6f21e420e3a2f61bf3a2f0a4b0f0a407f3e0ace3a1e20a,0x5f3a3a1e2b5a96f88a4afa18f3a3a953f5ddd86ff50e3a5f2b5b885703f3a3a2e50e3a5f626f3a5f54b8f540cf582e3a236bf36bf22d32e3a46e3a5f441b3a69f22a50f31e3add4486efd0e3a5f1b792f22757f25e420e3a5f625f3a5f24b7f240bf2afdf3a23e842e3a5f0e3ab12f0e3ab0bf3a3a250e3ab08f1e3a9a3aafcf2e313fbb3a3aae0f02e371f3a3a1e1a0a95fa94f9a9aa2ef0a17f1e3a0313f313f1a1a872f1e1a02a1f910f1e9a2b3f04aa17f1e3a0c02e313f08086ff5d00e371f1a90d9d1a603a3a00e9a0702f3a3a2e00e371f621f371f2e04b4f00a0d00e9a0e3a313f313f3a3a3a68fa4ff3a4ef22313f871f30a2a68f28f8f3d1e3a2e313f86ef313fd1e371fd371fdda22791f756f371f620f4b3f2d2afcf0e3ad03a313f313fbb3a00e371f1e3ab0af3a024ab0af3a03ab07f3a3a11afbf5e290fadff290f9e64a10a4a10a19c9c0e4a10a4a0a10c4a51880e4a1d56e63e4aa49f4a113ade4a1790f11755f11701f3a3a1290f2a2a10e661ff61d1e4a10a3e10e3a290f290f3a3a30a2a67f29ecf3d1e3a2e290fd290fd0e3a4fda3a67fa4df3a4cf22290f870f2278ff754f3a4f61efd2408f2afbf3a11d290f3a290f290f2a3a3a0e3a4f3a371fb0af3ad2e3a213ab06f11e22e3a3f0e4adef41e0a8b2278b4471e0aa16f22950f1e3a3f868f3a3f78b8b7ce0a254828452679297674b4f74a24a7,0x3a88afdf36bf885883a3a320f52e3a]) t_cfg t_l_7 t_n_7 rfl (by decide +kernel)
def t_d_8 := (t_d_8_0 ++ (t_d_8_1 ++ (t_d_8_2 ++ t_d_8_3)))
theorem t_l_8 : LevelN true t_T 8 t_d_8 := (LevelN_append t_l_8_0 (LevelN_append t_l_8_1 (LevelN_append t_l_8_2 t_l_8_3)))
def t_x_8 := toC16 t_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_n_8 : 320 = t_d_8.length := by decide +kernel
def t_d_9 := dS 165 [0x38214503740d21450372145033c72145e803721408036c821450377c214503721450334d72191450376821450374921450372145089372181450372714036e9214503721450358728214503721450ea372165036782145037216c45037]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_9 : LevelN true t_T 9 t_d_9 := levelStep_fast (nl := 320) (nx := t_x_8) (dH t_P 953 1354 [0x3cdfd0c0cdd0c0cdddd5e3aefdddddddd1e3aefdddddddddd0e3aef080f0e3c42dffc420ffc416ffc3fbffc0e3aef3eaf3aeffc3daffc3baffcdfcdfcd2e0a5e3adfd3adf4e3acfda3adf88dad2e0adddd1e3adfd3adf0e3acfda4e0a415f07ee0a40af0e0a412f0a4e3adf0a0e3acf0e0ada0e0a3c8f0e0a3d5f4e0ad2e0ad0ad2e0a3c4e8d8e8d8deda1e8d2e8d8d2e8dddd1e8d81eda01ee0a1eda3e5fda4e0ad0a0ad5e3abfd3abf6e330f5a5accd0a0addddd1e3abfd3abf0e330fccd5e3a6f3faf3a6f2e5a0a1e330f3e4f330f0e3a6f3d9f1e3a6f0add1e0add0e0a5e3abf3e330fccccdd3c5fddd3cdfd3a6f3faf3a6fd3a0e0a3add3a0a0ad0e0a9e3aafdd3e3aafd3aafae337f3a3a08af1e3aafd0a0addd3d1f3a3c2f3addd3a3ad1e3aafd3aaf0e337f08af1e3a6f3faf3a6f3a6fd02ee3a6f0ad0a0ad5e3a9fd3a9fd0a0addddd1e3a9fd0a0addddd1e3a9fd3a9fdddd0e3a6fd3a6f3a6fd1e3a6f0a3a9f1e3a6f0a18bf3a6f3a6f3d8f1e3a6f0ad0a0ad5e3a8fd3a8f9e18bfd0a0addddd1e3a8fd3a8f1e18bf1e3a6fd1e3a6f1e5a0a1e18bfd18bf3e3a6f3b9f3a6f0a0add1e0adddddddddd5e3a8f5e18bf1e3a6f3b9f3a6fd0a0ad5e3a7fd3a7f4e332f63a7f5a5a6d4a0e0a4addd4addd4add5e3a7fd3a7fd3a7f2e332f4ada64a0a4ad4ad4ad1e3a7fd3a7f1e604ee3a6f3b9f3a6f3a6fd1e3a6f0a0a,0x2f1e8446f81e60fee0add0ad0ad5e365fd365f6e3b2f88da4b0f4aff0e0ad0a49ef49df48af472f461f460f1e365f445f365f0e3b2fda364fdddd483fddd458fd5e365f3e3b2fdada4e0a41bf0a402f0a365f880a0e3b2f3eff3b2f0a3dff0a3bdf0a3d5fd0a0add0a0adddd5e360fd360f4e3b1f6360f5a5a6d4ad4add489f488f487f471f4a456f455f1e360f444f360f1e6431f5a424f5a41af5a3fdf2e5a0e3b1f3eef3b1f63def4a4a5adddd0a4ad0addd4a3c456f455fd360fd5e360f4a2e3b1f6da4a3aff471f4a5a5a3c5f4add0a4a3ad3ad5eacdac2e3b0f3a3a1abf1eacddddddd470f3a451f450f1eac443fac0e3b0f1abf430f18af423f18af419f3a3a18af0eac18af0e3b0f3edf3b0f18af3ddf18af3bcf18afdd0a3a0add3a3aff470f3adacd5eac3a3e3b0fda3a3c451f450f18af18af3d1f3add0a3ad4a0ad0a3add3ad3ad470fac3a9e363fdd3e363fd363f1e3affddce3aff26ef26ef64ad4ad471f360f4ad4ad3a45ff45ef45df1e363f442f363f1e642ff1acf422f1acfdddd0a4a3c2f4a3a6fd1acf1acf418f3a3a1acf363f26ef26ef1acf0e3aff3ecf3aff63dcf4a4a1acfdddd5e3cd3c5e1a8f1e3cdddddd456f455f451f450fddd1e3c441f3c1e1a8fdd0ad0addd360fdd5e3c438f3cd3c3e1a8fd1a8fd0e1a8facdd42ef0c421f0c417f0c3fcf0c0e3c0c0e1a8f3ebf1a8f0c3dbf0c3bbf0c,0xf36bf0e3b6fda434f0a0a42af0a0a41ff3a3a0a36bf880a0e3b6f3f9f3b6f0a3e3f0a3cbf0a3b5f4e5f4e4f0e0ad36bfd5e36bf3a3e3b6fda3add47ef3add483f3a0a0a40af3add0a0a8dae84d9f85eda5e84a4f490f47af469f1e844bf81eda08ee0a3b5f4e85eda0e0ad0e0adce0a36bf3e0a4e6f0a3c4e8dae84d8f8ddada2e0a18bf8eda1e8d0ad2e0ad0ad2e0a4b4f0a4a3f3a3a468f1e844af81edad4e0a3a6f0aee0a4e5f4e4f0e0ad0a36bfdd0e0a5e399f4d7f6e399f00ee3b5f88da4caf0a0a4b3f4a2f48ff479f467f495fddddd458fd1e399f449f399f0e3b5fda1e0a41ef0a407f0a412fd0a0add0a0a399f880a0e3b5f3f8f3b5f0a3e2f0a3caf0adddddddd0e3c9e3b4f4c9f4bff4b7f4b2f4a1f48ef476f466fdddd438fd0e3b4f093f433f320f428f320f41df320f404f320fd320fd320f0e3b4f3f7f3b4f320f3e1f320f3c9f320fd0a0ad5e364fd364f4e3b3f6364f8860a4bef0a0a4a4b0f4aff4a0f4a48df4a465f464f1e364f448f364f1e6432f0a0a425f0a0a41cf0a403f0a364f880a0e3b3f3f0f3b3f0a3e0f4a4a0a3b2f4b0f4affdd47ef4add495f4ad364fd5e364f4a2e3b3f6da4a2e0a3c8f4add0a0adae8d85eda2e8d2e849ff48cf473f463f1e8447f81eda05ee0a0e8d0e8d5e80e0a18bf2edadda1e0a3b2fae0ad2e0ad2e0a3c4e8d8e8d8ceda61e80a364f3e0a4b1f0a4a48bf4a46,0xa4f0f0e0a4e5f4e4f7e36bf4daf36bf2e3b6f3a3ada36bf88da4cbf4c0f0a0a4b6f4b5f4a5f3a3a46af1e36bf44c]) t_cfg t_l_8 t_n_8 rfl (by decide +kernel)
def t_x_9 := toC16 t_d_9
theorem t_n_9 : 21 = t_d_9.length := by decide +kernel
def t_d_10 := dS 7 [0x2145036]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t_l_10 : LevelN true t_T 10 t_d_10 := levelStep_fast (nl := 21) (nx := t_x_9) (dH t_P 953 49 [0xdddd5e3b8fd3b8f4e3b7f18bf1e3b8fdddddddd1e3b8fd3b8f0e3b7f18bfd3a6fd3a6fd3a6fd3a6f3b8f3c3c3a6f0e3b7fd3b7f3a6fd3a6fd3a6f]) t_cfg t_l_9 t_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem t_L : LowN true t_R t_T 11 := lowSearch t_B t_l_10 (by decide +kernel)

def T_raw : Nat := 18316763346955796480
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [1]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [14, 11]⟩, ⟨.not, [9]⟩, ⟨.and, [16, 5]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := t_T) (V := 13) (p0 := 32) (p1 := 48) (p2 := 49) (p3 := 51) (by decide +kernel) (by decide +kernel) t_B (by change LowN true t_R t_T 11; exact t_L) h hlt

end PEqualNP.Outside.V_meta_129710__k13

theorem PEqualNP.Outside.V_meta_129710__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18316763346955796480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18316763346955796480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129710__k13.upper, PEqualNP.Outside.V_meta_129710__k13.lower⟩
