import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129119__k13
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
def w1:=0xcccccccccccccccc
def w2:=0xffff0000ffff0000
def w3:=0xf0f0f0f0f0f0f0f0
def w4:=0xff00ff00ff00ff00
def w5:=0xffffffff00000000
def w6:=0xf0f00000f0f0000
def w7:=0xffaaffaaffaaffaa
def w8:=0xff000000ff0000
def w9:=0xffffffffaaaaaaaa
def w10:=0x5555000055550000
def w11:=0xf0f00000f0f00000
def w12:=0xffaa0000ffaa0000
def w13:=0xffff0000
def w14:=0xeeeeeeeeeeeeeeee
def w15:=0x4444444444444444
def w16:=0xaaaa0000aaaa0000
def w17:=0xffffaaaaffffaaaa
def w18:=0xaaffaaaaaaffaaaa
def w19:=0xffff000000000000
def w20:=0xa0a0a0a0a0a0a0a0
def w21:=0xffffff00ffffff00
def w22:=0xaa00aa00aa00aa00
def w23:=0x3333000033330000
def w24:=0xaaaaaa00aaaaaa00
def w25:=0x8888888888888888
def w26:=0xcccc0000cccc0000
def w27:=0xffff0000f0f00000
def w28:=0x5555555500000000
def w29:=0x5555555555550000
def w30:=0xaaaaaaaaffffaaaa
def w31:=0xf0f0f0f00000000
def w32:=0xffffffffffff0000
def w33:=0x2222222222222222
def w34:=0xccffccccccffcccc
def w35:=0xfffffffff0f0f0f0
def w36:=0xffccffccffccffcc
def w37:=0xffffccccffffcccc
def w38:=0xaaaa0000aaaa
def w39:=0xffff0000aaaa0000
def w40:=0xdddd0000dddd0000
def w41:=0xff000000ff000000
def w42:=0xff000000ff00
def w43:=0xffffaaaaaaaaaaaa
def w44:=0x55000000550000
def w45:=0xffffffff55550000
def w46:=0x3300330033003300
def w47:=0xcccccccc
def w48:=0xa0a0aaaaa0a0aaaa
def w49:=0xa0a0a0a0a0a0a0a
def w50:=0xfafafafafafafafa
def w51:=0xaa00aa00aa00aa
def w52:=0xff00cc00ff00cc
def w53:=0xafafaaaaafafaaaa
def w54:=0x5f5f00005f5f0000
def w55:=0xffffffff22222222
def w56:=0x55550000
def w57:=0xc0c0ccccc0c0cccc
def w58:=0xcccc8888cccc8888
def w59:=0xccccffccccccffcc
def w60:=0xfcfcfcfcfcfcfcfc
def w61:=0xfff0fff0fff0fff0
def w62:=0xffff000033330000
def w63:=0x2233222222332222
def w64:=0xffff0000ffff00
def w65:=0xc0c0c0c0c0c0c0c
def w66:=0xffffaaaafafaaaaa
def w67:=0x3322332233223322
def w68:=0xc8c8c8c8c8c8c8c8
def w69:=0xeeeeaaaaeeeeaaaa
def w70:=0xffaaff00ffaaff00
def w71:=0xffaaffaa00000000
def w72:=0xffffffffcccc0000
def w73:=0xffffffffcccccccc
def w74:=0x55005500550000
def w75:=0xaa00aaaaaa00aaaa
def w76:=0xffff0000aaaa
def w77:=0xcccccccc00000000
def w78:=0xcccccccc88888888
def w79:=0xfffafffaf0f0f0f0
def w80:=0xffffffff33330000
def w81:=0xffaaffaa
def w82:=0xcccc0000cccc
def w83:=0xffcc0000ffcc
def w84:=0xffff00000000
def w85:=0xf0f0f000f0f0f00
def w86:=0xf0f0f0f0f0f0000
def w87:=0x8888cccc8888cccc
def w88:=0xaaaaffffaaaaaaaa
def w89:=0xf0f00000ffff0000
def w90:=0xff22ff22ff22ff22
def w91:=0xfffa0000f0f00000
def w92:=0xffffffff88888888
def w93:=0xffffffffffaa0000
def w94:=0x3232323232323232
def w95:=0x88cc888888cc8888
def w96:=0xaaaa0000ffff0000
def w97:=0xccff0000ccff0000
def w98:=0xf0f0fffff0f0f0f0
def w99:=0xff00ff00ffccffcc
def w100:=0xffaaffff00000000
def w101:=0xffff000055550000
def w102:=0xffff0000cccc0000
def w103:=0xfffff0f0fffff0f0
def w104:=0xffffffff00550000
def w105:=0x33330000ffff0000
def w106:=0x3333333300000000
def w107:=0x5555555550505050
def w108:=0xaa88aa88aa88aa88
def w109:=0xafafafafaaaaaaaa
def w110:=0xcc00cccccc00cccc
def w111:=0xcfcfcccccfcfcccc
def w112:=0xf3f3f3f3f0f0f0f0
def w113:=0xff00ffaaff00ffaa
def w114:=0xff00ffff00000000
def w115:=0xaaaaaaaa
def w116:=0xffffaaaa
def w117:=0xff000000f00000
def w118:=0xa0a00000a0a0000
def w119:=0xd0d00000d0d0000
def w120:=0x3333222233332222
def w121:=0x3333333322222222
def w122:=0x3333ffff2222aaaa
def w123:=0x4444000044440000
def w124:=0xc0c0c0c0c0c0c0c0
def w125:=0xcccc0000ffff0000
def w126:=0xdd00dd00dd00dd00
def w127:=0xff000000ffcc0000
def w128:=0xffff3300ffff3300
def w129:=0xffffaaaaeeeeaaaa
def w130:=0xffffffffaaaa0000
def w131:=0xdd000000dd0000
def w132:=0x2f2f22222f2f2222
def w133:=0x55550000ffff0000
def w134:=0x7777000077770000
def w135:=0xaaaaffff00000000
def w136:=0xbbbbaaaabbbbaaaa
def w137:=0xcc88cc88cc88cc88
def w138:=0xcccc8888c8c88888
def w139:=0xcccccccc0000cccc
def w140:=0xccccffff8888aaaa
def w141:=0xddddccccddddcccc
def w142:=0xf0f0fafaf0f0fafa
def w143:=0xf2f2f2f2f2f2f2f2
def w144:=0xff88ff88ff88ff88
def w145:=0xffaaffaaf0a0f0a0
def w146:=0xffaaffffaaaaaaaa
def w147:=0xffff888888888888
def w148:=0xffffffff00ff0000
def w149:=0x550000ffff0000
def w150:=0x55ffff00000000
def w151:=0xaa000000aa0000
def w152:=0xaaaaaa00aaaaaa
def w153:=0xa0a0a000a0a0a00
def w154:=0xf000f000f000f00
def w155:=0xf0f0a0a0f0f0a0a
def w156:=0x3030303030303030
def w157:=0x3333330033333300
def w158:=0x4444cccc4444cccc
def w159:=0x5555000000000000
def w160:=0x5555555544444444
def w161:=0x55ff000055ff0000
def w162:=0x5f5f5f005f5f5f00
def w163:=0x7777777777770000
def w164:=0xaaaaaa88aaaaaa88
def w165:=0xaaaaaaaa00000000
def w166:=0xcccc0000dddd0000
def w167:=0xddffccccddffcccc
def w168:=0xeeeeeeeeaaaaaaaa
def w169:=0xf0f0f000f0f0f000
def w170:=0xfafa0000fafa0000
def w171:=0xff005500ff005500
def w172:=0xff00cc00ff00cc00
def w173:=0xff33ff00ff33ff00
def w174:=0xffc0ffccffc0ffcc
def w175:=0xffccccccffcccccc
def w176:=0xfff0fffff0f0f0f0
def w177:=0xffffaa00ffffaa00
def w178:=0xffffaaaabbbbaaaa
def w179:=0xffffffff0000aaaa
def w180:=0xffffffffa0a0aaaa
def w181:=0xffffffffaaffaaaa
def w182:=0xffffcccc
def w183:=0x444444444444
def w184:=0xaaaa0a0aaaaa
def w185:=0xffaa0000ffaa
def w186:=0xff0000aaffaaaa
def w187:=0xff00ff00f000f0
def w188:=0x1111000011110000
def w189:=0x3333000077770000
def w190:=0x5050505050505050
def w191:=0x5500ff005500ff00
def w192:=0x5555505055555050
def w193:=0x5555550055555500
def w194:=0x5555555544440000
def w195:=0x5f5f4c4c5f5f4c4c
def w196:=0x88888888cccc8888
def w197:=0xaaaa00aaaaaa00aa
def w198:=0xaaaa8888aaaa8888
def w199:=0xaaaaaaaaeeeeeeee
def w200:=0xaaffaaaaaafaaaaa
def w201:=0xb0b0b0b0b0b0b0b0
def w202:=0xc4c4c4c4c4c4c4c4
def w203:=0xcccc888888888888
def w204:=0xcceecccccceecccc
def w205:=0xeecceecceecceecc
def w206:=0xf0f000f0f0f000f0
def w207:=0xf0f0c0c0f0f0c0c0
def w208:=0xf0f0fff0f0f0fff0
def w209:=0xf5f50000f5f50000
def w210:=0xff22ff00ff22ff00
def w211:=0xff880000ff880000
def w212:=0xffa0ffaaffa0ffaa
def w213:=0xffaa0000ffeecccc
def w214:=0xffaaaaaaffeeaaaa
def w215:=0xffcc0000ffcc0000
def w216:=0xffeeccccffeecccc
def w217:=0xffff000022220000
def w218:=0xffff0000ffffcccc
def w219:=0xffffffccffffffcc
def w220:=0xffffffff0000cccc
def w221:=0x44444444
def w222:=0xcccc0000
def w223:=0xeeeeeeee
def w224:=0xffaa0000
def w225:=0xaa000000aa
def w226:=0xcccc0c0ccccc
def w227:=0xcccccccccccc
def w228:=0xfafa0000fafa
def w229:=0x22002200220022
def w230:=0x33000000330000
def w231:=0x44cccc0044cccc
def w232:=0x5500000f5f0000
def w233:=0x55ffff0000aaaa
def w234:=0xee00ee00ee00ee
def w235:=0xff000000550000
def w236:=0xff0000ccffcccc
def w237:=0xff00aa00ff00aa
def w238:=0x505000005050000
def w239:=0xf0a0f000f0a0f00
def w240:=0xf0f0c0c0f0f0c0c
def w241:=0x22ff222222ff2222
def w242:=0x3330333033303330
def w243:=0x3333222222222222
def w244:=0x3333222232322222
def w245:=0x3737000037370000
def w246:=0x5454545454545454
def w247:=0x5500550055445544
def w248:=0x5500555500000000
def w249:=0x5555444455554444
def w250:=0x5555555511110000
def w251:=0x7777555533330000
def w252:=0x88888888cccccccc
def w253:=0x8888aaaa8888aaaa
def w254:=0x88aa888888aa8888
def w255:=0x88aa88aa88aa88aa
def w256:=0x88ff888888ff8888
def w257:=0x8c8c88888c8c8888
def w258:=0x8f8f88888f8f8888
def w259:=0xa0a0a000a0a0a000
def w260:=0xa0a0a0aaa0a0a0aa
def w261:=0xa2a2a2a2a2a2a2a2
def w262:=0xaa00aa22aa00aa22
def w263:=0xaa22aa00aa22aa00
def w264:=0xaaaaaaaa0000aaaa
def w265:=0xaaaaaaaaeeeeaaaa
def w266:=0xaaaaeeeeaaaaeeee
def w267:=0xaaffaaaa00ff0000
def w268:=0xaaffaaffaaffaaaa
def w269:=0xbbbb0000bbbb0000
def w270:=0xcccc00cccccc00cc
def w271:=0xcccccccc44444444
def w272:=0xccccccccffffcccc
def w273:=0xccffffccccffffcc
def w274:=0xcececececececece
def w275:=0xd0d0d0d0d0d0d0d0
def w276:=0xddccffccddccffcc
def w277:=0xdddd5555cccc0000
def w278:=0xdddddddd00000000
def w279:=0xeaeaeaeaeaeaeaea
def w280:=0xeeee0000eeee0000
def w281:=0xeeeecccceeeecccc
def w282:=0xf0f0a0a0ffffaaaa
def w283:=0xf0f0fcfcf0f0fcfc
def w284:=0xf0f0ff00f0f0ff00
def w285:=0xf4f4f4f4f4f4f4f4
def w286:=0xf5f0f5f5f0f0f0f0
def w287:=0xf5f5f0f0f5f5f0f0
def w288:=0xfafa0000f0f00000
def w289:=0xfafaaaaaf0f00000
def w290:=0xfafaaaaaffffaaaa
def w291:=0xfafafafaf0f0f0f0
def w292:=0xfafffafafafffafa
def w293:=0xff000000ffaa0000
def w294:=0xff00ff00ffaaffaa
def w295:=0xff00ffccff00ffcc
def w296:=0xff00ffffaa00aaaa
def w297:=0xffaaffaa33223322
def w298:=0xffaaffaaffaa0000
def w299:=0xffff0000a0a00000
def w300:=0xffff0000bbbb0000
def w301:=0xffff222222222222
def w302:=0xffff2222ffff2222
def w303:=0xffff3333aaaa2222
def w304:=0xffffaaaaf0f0a0a0
def w305:=0xffffccccaaaa8888
def w306:=0xffffeeeeeeeeeeee
def w307:=0xffffffff44444444
def w308:=0xdddd0000
def w309:=0xddddcccc
def w310:=0xffeecccc
def w311:=0x222200002222
def w312:=0x330000003300
def w313:=0xaa000000aa00
def w314:=0xaaaa5555aaaa
def w315:=0xcccc4444cccc
def w316:=0xcccc5555cccc
def w317:=0xffff00002222
def w318:=0xffff0a0aaaaa
def w319:=0xffffaaaaaaaa
def w320:=0x22aaaa0022aaaa
def w321:=0x44cccccccccccc
def w322:=0x55000000ff0000
def w323:=0x550000ffffaaaa
def w324:=0x55005000550050
def w325:=0x55005500500050
def w326:=0x55ffff0050f0f0
def w327:=0x77000000770000
def w328:=0xa000aa00a000aa
def w329:=0xaa008800aa0088
def w330:=0xcc00cc00cc00cc
def w331:=0xdd00cc00dd00cc
def w332:=0xee00cc00ee00cc
def w333:=0xf000f000f000f0
def w334:=0xf5000000f50000
def w335:=0xf500f000f500f0
def w336:=0xff000000330000
def w337:=0xff002200ff0022
def w338:=0xff00aa00fa00aa
def w339:=0xff00f000ff00f0
def w340:=0xff00ff00550000
def w341:=0xff00ff00ff0000
def w342:=0xa0aaa000a0aaa00
def w343:=0xaff0a0a0aff0a0a
def w344:=0xd0d0c0c0d0d0c0c
def w345:=0xf0a00000f0a0000
def w346:=0xf0e0c0c0f0e0c0c
def w347:=0xf0f0f0f00000a0a
def w348:=0xf0f0f0f0d0d0000
def w349:=0xf0fafaf0000aaaa
def w350:=0xf0fcfcf0000cccc
def w351:=0xf0fff000f0fff00
def w352:=0x1111000055550000
def w353:=0x1111111111110000
def w354:=0x2200220022002200
def w355:=0x2200aaaa2200aaaa
def w356:=0x2200ffcc2200ffcc
def w357:=0x2222000022220000
def w358:=0x2222220022222200
def w359:=0x2222222233332222
def w360:=0x22222222ffff2222
def w361:=0x2222ffff00000000
def w362:=0x2222ffff22222222
def w363:=0x22ff00cc22ff00cc
def w364:=0x2a2a2a2a2a2a2a2a
def w365:=0x2f2f2f2f2f2f2222
def w366:=0x3300000033000000
def w367:=0x3300bbaa3300bbaa
def w368:=0x3322000033220000
def w369:=0x333300003f3f0000
def w370:=0x33332222ffffaaaa
def w371:=0x3333666666666666
def w372:=0x3333777700000000
def w373:=0x3333ffff00000000
def w374:=0x3333ffff3030f0f0
def w375:=0x3737222237372222
def w376:=0x3f2a33223f2a3322
def w377:=0x3f3f000033330000
def w378:=0x3f3f33332f2f2222
def w379:=0x4040444440404444
def w380:=0x4444000044444444
def w381:=0x4444000055550000
def w382:=0x4444444444440000
def w383:=0x4444444455554444
def w384:=0x44444444cccc4444
def w385:=0x44444444cccccccc
def w386:=0x4545444445454444
def w387:=0x4c4c44444c4c4444
def w388:=0x4c4c4c4c4c4c4c4c
def w389:=0x4f4f44444f4f4444
def w390:=0x5050000055550000
def w391:=0x50500000f0f00000
def w392:=0x5500000055440000
def w393:=0x5500554455005544
def w394:=0x5500555550005050
def w395:=0x5540554455405544
def w396:=0x5544ffcc5544ffcc
def w397:=0x5555000011110000
def w398:=0x5555000044440000
def w399:=0x5555000050500000
def w400:=0x55550000ddddcccc
def w401:=0x5555555500004444
def w402:=0x55555555ffff0000
def w403:=0x5555cccc0000cccc
def w404:=0x5555dddd0000cccc
def w405:=0x5555ffff5050f0f0
def w406:=0x55ff44cc55ff44cc
def w407:=0x5f0055005f005500
def w408:=0x5f5f0a005f5f0a00
def w409:=0x5f5f0f0f55550000
def w410:=0x5f5f13005f5f1300
def w411:=0x5f5f5f4c5f5f5f4c
def w412:=0x7777000033330000
def w413:=0x7777333355550000
def w414:=0x7777707077777070
def w415:=0x7777777770707070
def w416:=0x88888888dddd8888
def w417:=0x88888888ffff8888
def w418:=0x8888ffff88888888
def w419:=0x88cc88cc88cc8888
def w420:=0x8a8a8a8a8a8a8a8a
def w421:=0x8c8c8c8c8c8c8c8c
def w422:=0x8f8f8f8f88888888
def w423:=0x9999cccc9999cccc
def w424:=0xa000aa00a000aa00
def w425:=0xa000ff00a000ff00
def w426:=0xa0a0a080a0a0a080
def w427:=0xa0a0aa00a0a0aa00
def w428:=0xa0a0ffa0a0a0ffa0
def w429:=0xa0a0ffeca0a0ffec
def w430:=0xa8a8a8a8a8a8a8a8
def w431:=0xaa000000aa000000
def w432:=0xaa0aaa00aa0aaa00
def w433:=0xaa888888aa888888
def w434:=0xaa88aaaaaa88aaaa
def w435:=0xaaaa0000afaf0000
def w436:=0xaaaa0022aaaa0022
def w437:=0xaaaa2200aaaa2200
def w438:=0xaaaa8888ffffcccc
def w439:=0xaaaaaaaaffffeeee
def w440:=0xaaaaffff55550000
def w441:=0xaaaaffff8888cccc
def w442:=0xaaaaffffa0a0f0f0
def w443:=0xaeaeaeaeaeaeaeae
def w444:=0xafaf0000aaaa0000
def w445:=0xafaf0f0faaaa0000
def w446:=0xbabababababababa
def w447:=0xbbaa3300bbaa3300
def w448:=0xbbbbaaaaffffaaaa
def w449:=0xbbbbbbbbaaaaaaaa
def w450:=0xc0c0c0c0cccccccc
def w451:=0xc8c8ccccc8c8cccc
def w452:=0xcc0000cccc0000cc
def w453:=0xcc00ff00cc00ff00
def w454:=0xcc880000cc880000
def w455:=0xccc0ccc0ccc0ccc0
def w456:=0xcccc0000cccccccc
def w457:=0xcccc4444cccc4444
def w458:=0xcccc8888ffffaaaa
def w459:=0xccccc0c0ccccc0c0
def w460:=0xccccccccc0c0c0c0
def w461:=0xcccccccccccc0000
def w462:=0xcccceecccccceecc
def w463:=0xcccceeeecccceeee
def w464:=0xccccffff44440000
def w465:=0xcceecceecceeccee
def w466:=0xcdcd8888cdcd8888
def w467:=0xcdcdcccccdcdcccc
def w468:=0xcfcf0f0fcccc0000
def w469:=0xd0d0ddddd0d0d0d0
def w470:=0xdcdcdcdcdcdcdcdc
def w471:=0xdd00ff00dd00ff00
def w472:=0xdddd000000000000
def w473:=0xdddd0000cccc0000
def w474:=0xddddcccc55550000
def w475:=0xddddcccc8888cccc
def w476:=0xdddddddddddd0000
def w477:=0xdfdfccccdfdfcccc
def w478:=0xe0e0eeeee0e0eeee
def w479:=0xeaeaeeeeeaeaeeee
def w480:=0xeccceecceccceecc
def w481:=0xecccffccecccffcc
def w482:=0xecececececececec
def w483:=0xee00ee00ee00ee00
def w484:=0xeee0eee0eee0eee0
def w485:=0xeeeaeeeaeeeaeeea
def w486:=0xeeeeaaaaffffaaaa
def w487:=0xeeeeeecceeeeeecc
def w488:=0xeeeeeeeeaaaaeeee
def w489:=0xeeeeffff44440000
def w490:=0xeeeeffffeeeeeeee
def w491:=0xf0a0ffaaf0a0ffaa
def w492:=0xf0f0fffaf0f0fffa
def w493:=0xf0f0fffff0f0f2f2
def w494:=0xf0fcf0fcf0fcf0fc
def w495:=0xf0fff0f0f0fff0f0
def w496:=0xf2f2fffff0f0f0f0
def w497:=0xf3f3f0f0f3f3f0f0
def w498:=0xf3f3f7f7f0f0f0f0
def w499:=0xf3f3fffff0f0f0f0
def w500:=0xf3f3fffff2f2fafa
def w501:=0xfafafffff0f0f0f0
def w502:=0xfcfc0000fcfc0000
def w503:=0xfcfcffccfcfcffcc
def w504:=0xfef0fef0fef0fef0
def w505:=0xff00aa00ffccaa88
def w506:=0xff00ff22ff00ff22
def w507:=0xff00fffff000f0f0
def w508:=0xff00ffffff00ff00
def w509:=0xff00ffffff00ffaa
def w510:=0xff0aff0aff0aff0a
def w511:=0xff0cff0cff0cff0c
def w512:=0xff550000ff550000
def w513:=0xff5fff00ff5fff00
def w514:=0xff88ff88ff880000
def w515:=0xff88ff88ffccff88
def w516:=0xff88ffaaff88ffaa
def w517:=0xff88ffccff88ffcc
def w518:=0xffa0a0a0ffa0a0a0
def w519:=0xffaa000000000000
def w520:=0xffaa000033220000
def w521:=0xffaa0000f0a00000
def w522:=0xffaa0000ffaaffaa
def w523:=0xffaa3322ffaa3322
def w524:=0xffaacc88ffaacc88
def w525:=0xffaaf0a0ffaaf0a0
def w526:=0xffaaff88ffaaff88
def w527:=0xffaaffaa0000ffaa
def w528:=0xffaaffaa33220000
def w529:=0xffaaffaaf0a0f0f0
def w530:=0xffaaffaaff00ff00
def w531:=0xffaaffaaff00ffaa
def w532:=0xffaafffffaaafafa
def w533:=0xffaaffffff00ff00
def w534:=0xffaaffffffaaffaa
def w535:=0xffc0ffc0ffc0ffc0
def w536:=0xffc80000ffc80000
def w537:=0xffc8ffc8ffc8ffc8
def w538:=0xffcc5544ffcc5544
def w539:=0xffddff00ffddff00
def w540:=0xffeecccccccccccc
def w541:=0xffeeccccffaa0000
def w542:=0xfff0f0f0fff0f0f0
def w543:=0xfffaf0f0f0f0f0f0
def w544:=0xfffaf0f0fffaf0f0
def w545:=0xffff000011110000
def w546:=0xffff000044440000
def w547:=0xffff000088880000
def w548:=0xffff00aaffff00aa
def w549:=0xffff3333f0f03030
def w550:=0xffff555500000000
def w551:=0xffff5555f0f05050
def w552:=0xffff5555ffaa0000
def w553:=0xffff8888f8f88888
def w554:=0xffffaaaa33332222
def w555:=0xffffaaaacccc8888
def w556:=0xffffc8c8ffffc8c8
def w557:=0xffffcccc8888cccc
def w558:=0xffffcccceeeecccc
def w559:=0xffffffff0000ffaa
def w560:=0xffffffff11110000
def w561:=0xffffffff33220000
def w562:=0xffffffff44440000
def w563:=0xffffffff8888cccc
def w564:=0xffffffffaa00aaaa
def w565:=0xffffffffcc880000
def w566:=0xffffffffcccc8888
def w567:=0xffffffffdddd0000
def w568:=0xffffffffff880000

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
def s0_P : List (List Nat) := []
def s0_d_2:=[[w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1:=[[w0,w201],[w279,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2:=[[w156,w0,w3],[w15,w0,w3],[w0,w124,w3],[w0,w14,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3:=[[w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [531]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 7957419012188434030
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32,64]
def s2_QM : List Nat := [1,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1:=[[w261,w1],[w0,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2:=[[w49,w0,w1],[w65,w0,w1],[w20,w0,w1],[w0,w124,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3:=[[w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x1302]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9114861777597660798
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64]
def s3_QM : List Nat := [1,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 6 2 4 1365 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,6,1,2,4,5,7,8,9,10,11,12,13,14]]
def s3_d_2:=[[w25,w14,w3],[w420,w1,w3],[w421,w0,w3],[w20,w1,w50],[w261,w1,w3],[w0,w201,w1],[w0,w124,w60],[w0,w202,w3],[w0,w1,w275],[w0,w1,w143],[w0,w1,w285],[w0,w274,w3],[w0,w470,w3],[w443,w1,w3],[w446,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 15 = s3_d_2.length := rfl
def s3_d_3:=[[w49,w0,w1,w3],[w65,w0,w1,w3],[w33,w0,w1,w3],[w156,w0,w1,w3],[w15,w0,w1,w3],[w190,w0,w1,w3],[w25,w0,w1,w3],[w20,w0,w1,w3],[w0,w124,w1,w3],[w0,w1,w14,w3],[w0,w1,w3,w50],[w0,w1,w3,w60]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 15) (nx := s3_x_2) (decHints s3_P 18 [0x41b6a33b8952b70b,0x210210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 12 = s3_d_3.length := rfl
def s3_d_4:=[[w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 12) (nx := s3_x_3) (decHints s3_P 12 [0x130b860a75492]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 1736164148113840152
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16]
def s4_QM : List Nat := [1,2,4,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14]]
def s4_d_2:=[[w49,w190,w1],[w65,w156,w0],[w364,w1,w3],[w94,w0,w3],[w388,w0,w3],[w246,w1,w3],[w25,w14,w3],[w430,w1,w3],[w0,w201,w1],[w0,w68,w3],[w0,w1,w275],[w0,w1,w143],[w0,w1,w285],[w0,w482,w3],[w1,w279,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 15 = s4_d_2.length := rfl
def s4_d_3:=[[w49,w0,w1,w3],[w65,w0,w1,w3],[w33,w0,w1,w3],[w156,w0,w1,w3],[w15,w0,w1,w3],[w190,w0,w1,w3],[w25,w0,w1,w3],[w20,w0,w1,w3],[w0,w124,w1,w3],[w0,w1,w14,w3],[w0,w1,w3,w50],[w0,w1,w3,w60]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 15) (nx := s4_x_2) (decHints s4_P 18 [0x3b52b2081b1a0b10,0x674923]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 12 = s4_d_3.length := rfl
def s4_d_4:=[[w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 12) (nx := s4_x_3) (decHints s4_P 12 [0x410b860a75392]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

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
def s5_d_1:=[[w49,w65],[w50,w60]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2:=[[w49,w1,w3],[w65,w0,w3],[w0,w3,w60],[w1,w3,w50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 4 [0x1100]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3:=[[w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x1203]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2:=[[w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 4485090715960753726
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32]
def s7_QM : List Nat := [1,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1:=[[w1,w143],[w274,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2:=[[w49,w1,w3],[w33,w1,w3],[w1,w14,w3],[w1,w3,w50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [1]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3:=[[w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [786]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3097397906265352956
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,6,7,9,11,13],[0,1,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,64,128,512,2048,8192]
def s8_QM : List Nat := [1,2,256,1024,4096,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x8fe0]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 16918030148870662856
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s9_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 12172289627275438316
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s10_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 48414434739880108
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,128]
def s11_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 7318461065330714
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16]
def s12_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 8191 3 13 8192 67117057 549755813887 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x7e0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 110339874523447688
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,128,256]
def s13_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 8191 3 13 8192 67117057 549755813887 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0xcfe0]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 628261734531467448
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,32,128,2048]
def s14_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_3:=[[w333,w0,w1,w3],[w25,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 4 [0x2103]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 2304189318492200954
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096]
def s15_QM : List Nat := [1,4,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_5:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0xcfe0]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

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
def s16_P : List (List Nat) := []
def s16_d_3:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 283168147373949934
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,256,512]
def s17_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x5e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 264027556895392682
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,128,256,512]
def s18_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 1943895850660535034
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s19_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x5e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 12948046500200494
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32]
def s20_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 4095 4 12 4096 68736258049 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 844437815230467000
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,3,[0,3,1],false),(71777214294589695,3,[0,2,1],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(1,[(1,0,1)]),(1,[(1,0,2)]),(1,[(2,0,1)]),(1,[(2,0,2)]),(1,[(2,0,1),(1,3,2)]),(1,[(2,0,2),(1,3,1)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,7,8,9,11],[0,1,2,6,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,128,256,512,2048]
def s21_QM : List Nat := [1,2,4,64,1024,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2,3,10,11,4,5,6,7,8,9,12,13,14]]
def s21_d_3:=[[w0,w1,w3,w511],[w0,w1,w494,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [186]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := rfl
def s21_d_4:=[[w330,w0,w1,w3,w4],[w65,w0,w1,w3,w4],[w0,w1,w3,w60,w4],[w0,w1,w3,w4,w36],[w0,w1,w3,w4,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 13 [0x1307306824915]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 5 = s21_d_4.length := rfl
def s21_d_5:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 5) (nx := s21_x_4) (decHints s21_P 17 [0x42b2151b15e032e0,0x213b12]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 571402921639282670
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,7,8,9,10],[0,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,256,512,1024]
def s22_QM : List Nat := [1,16,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_5:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x8fe0]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 16918593107414149834
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s23_QM : List Nat := [1,4,16,32,256,1024,4096]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 3381691970726276846
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s24_B s6_B s6_L (by decide +kernel)
def s24_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s24_QM : List Nat := [1,16,256,4096,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 552262331160725418
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s25_B s1_B s1_L (by decide +kernel)
def s25_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,128,256,512,1024]
def s25_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x5e0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 12163282290579646668
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s26_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 273034893591184330
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,64,128,256,512]
def s27_QM : List Nat := [1,4,16,32,1024,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0xafe0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 1781200831592798392
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,16,32,128,2048,4096]
def s28_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5:=[[w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0xafe0]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 265624004829622176
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,24,26),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s29_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (18446462603027742720,4,[3,2,1,0],true) := mkSlice (w := 16) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (361700864190383365,4,[3,4,1],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (4919131752989213764,4,[3,4,2],false) := mkSlice (w := 2) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (56294136361779,3,[0,3,2],false) := mkSlice (w := 0) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (57421771435671756,3,[0,4,2],false) := mkSlice (w := 2) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (225176545447116,3,[0,3,2],false) := mkSlice (w := 2) s29_B s0_B s0_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,6,[2,1,3,4],false),(3689348814741910323,6,[0,3,4,2],false),(14757395258967641292,6,[0,2,3,4],false),(2459565876494606882,5,[2,3,4],false),(18374966859414961920,4,[4,2,1,0],true),(18446462603027742720,4,[3,2,1,0],true),(361700864190383365,4,[3,4,1],false),(4919131752989213764,4,[3,4,2],false),(14355442858917939,3,[0,4,2],false),(56294136361779,3,[0,3,2],false),(57421771435671756,3,[0,4,2],false),(225176545447116,3,[0,3,2],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(6,[]),(0,[]),(1,[]),(5,[]),(2,[]),(8,[]),(3,[]),(9,[]),(7,[]),(10,[]),(11,[]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(1,[(1,1,2)]),(1,[(1,1,3)]),(1,[(1,2,3)]),(2,[(1,1,2)]),(2,[(1,1,3)]),(2,[(1,2,3)]),(0,[(1,2,3),(0,2,3)]),(0,[(2,2,3),(1,4,0)]),(0,[(3,2,3),(1,4,0)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[5,7,8,9,10,11,13,15,16,17,18,19,21,23,24,25],[0,1,2,3,4,6,12,14,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [32,128,256,512,1024,2048,8192,32768,65536,131072,262144,524288,2097152,8388608,16777216,33554432]
def s29_QM : List Nat := [1,2,4,8,16,64,4096,16384,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 25 25 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[1,0,3,4,6,5,2,7,8,25,9,27,10,26,28,30],[31,11,29,32,33,34,35,36,12,13,14,15,16,17,18,19],[20,21,22,23,24,37]]
def s29_d_3:=[[w85,w20,w1,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := rfl
def s29_d_4:=[[w85,w20,w1,w4,w2],[w85,w0,w1,w3,w41],[w20,w1,w3,w41,w21],[w1,w3,w4,w518,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 1) (nx := s29_x_3) (decHints s29_P 2 [233]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 4 = s29_d_4.length := rfl
def s29_d_5:=[[w42,w6,w0,w1,w3,w4],[w42,w20,w1,w3,w4,w2],[w8,w154,w0,w1,w3,w2],[w8,w20,w1,w3,w4,w2],[w85,w0,w1,w3,w4,w2],[w20,w1,w3,w41,w4,w2],[w20,w1,w3,w4,w2,w21],[w0,w1,w3,w208,w4,w2],[w0,w1,w3,w495,w4,w2],[w0,w1,w3,w41,w4,w103],[w0,w1,w3,w41,w61,w2],[w0,w1,w3,w41,w21],[w0,w1,w3,w4,w542,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 4) (nx := s29_x_4) (decHints s29_P 51 [0xa703b2b952067a7a,0x9c25608c0b90a70b,0x1b447c0b10102560,0x521b60142b0e10e4]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 13 = s29_d_5.length := rfl
def s29_d_6:=[[w42,w0,w1,w3,w4,w2],[w8,w0,w1,w3,w4,w2],[w154,w0,w1,w3,w4,w2],[w6,w0,w1,w3,w4,w2],[w20,w1,w3,w4,w2],[w0,w1,w3,w41,w4,w2],[w0,w1,w3,w4,w61,w2],[w0,w1,w3,w4,w2,w103],[w0,w1,w3,w4,w2,w21]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 13) (nx := s29_x_5) (decHints s29_P 281 [0x38b0223355320660,0xe30e41bfb2b11430,0x1155110161311390,0xb0c3b40e1019b122,0x4030e10b1881186,0x11255452241e06,0x10101b0e43e08334,0x5852281e060800b4,0x886b85e041140325,0x7a2e705fe0980030,0x4b3b2b5b4b5e0a2e,0x24241b60406460db,0xbb40ac080e454525,0xe013cb30e1338ab4,0x1211006101101010,0x100e104c2c515112,0x637e013181bb0e,0xe053523232335c3c,0xb5b0013143ab3030,0x21233111c6c6110e,0xe1cb317b11051511,305]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 9 = s29_d_6.length := rfl
def s29_d_7:=[[w0,w1,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 9) (nx := s29_x_6) (decHints s29_P 41 [0x606060e07b06060,0x2e252e2022520606,0xb4b3b08b00b05b05,0x2b99]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 243100552079059626
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,17,21),(3,18,26),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (3689348814741910323,5,[0,3,4,2],false) := mkSlice (w := 0) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s30_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (1085102592571150095,4,[0,4,3,1],false) := mkSlice (w := 0) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s30_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (14355442858917939,4,[0,4,2],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (57421771435671756,4,[0,4,2],false) := mkSlice (w := 2) s30_B s2_B s2_L (by decide +kernel)
def s30_Z : List SliceD := [(3689348814741910323,5,[0,3,4,2],false),(14757395258967641292,5,[0,2,3,4],false),(1085102592571150095,4,[0,4,3,1],false),(18374966859414961920,4,[0,1,2,4],false),(18446462603027742720,4,[2,3,1,0],true),(3472328296227680304,4,[0,3,4],false),(14355442858917939,4,[0,4,2],false),(13889313184910721216,4,[0,3,4],false),(57421771435671756,4,[0,4,2],false)]
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(2,[]),(3,[]),(5,[]),(6,[]),(1,[]),(7,[]),(8,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,7,9,11,13,15,16,17,18,19,20,22,24,25],[0,2,4,6,8,10,12,14,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,128,512,2048,8192,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s30_QM : List Nat := [1,4,16,64,256,1024,4096,16384,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 9 9 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12]]
def s30_d_5:=[[w8,w0,w1,w3,w2],[w10,w0,w1,w3,w4,w2],[w16,w0,w1,w3,w4,w2],[w0,w1,w11,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 16 [0x21174221e15810e3,225]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 4 = s30_d_5.length := rfl
def s30_d_6:=[[w0,w1,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 4) (nx := s30_x_5) (decHints s30_P 39 [0xa110b533524421e0,0x2423262e055e0400,0x93115544111b]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 1067393862585034
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s31_B s13_B s13_L (by decide +kernel)
def s31_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,6,7,9,11,14,15,16,17],[0,2,4,5,8,10,12,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,64,128,512,2048,16384,32768,65536,131072]
def s31_QM : List Nat := [1,4,16,32,256,1024,4096,8192,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6:=[[w0,w1,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x20fe0]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 17215852836331126512
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (71777214294589695,4,[2,0,4,1],false) := mkSlice (w := 0) s32_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(1085102592571150095,4,[0,3,1,4],false),(71777214294589695,4,[2,0,4,1],false),(14355442858917939,3,[0,2,4],false)]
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,5,6,7,9,10,11,12,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,8,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s32_QM : List Nat := [1,2,4,8,256,65536,262144,1048576,16777216,268435456]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 5 5 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,2,3,10,5,8,9,4,6,7,12,13,19,20,21],[11,14,15,16,17,18,23,24,25,22]]
def s32_d_3:=[[w228,w0,w1,w61],[w0,w484,w3,w2],[w0,w14,w504,w2],[w485,w3,w61,w2],[w14,w3,w170,w4],[w14,w50,w61,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 6 = s32_d_3.length := rfl
def s32_d_4:=[[w228,w0,w1,w3,w4],[w234,w0,w1,w3,w2],[w234,w0,w14,w3,w2],[w154,w0,w14,w3,w2],[w242,w0,w3,w4,w2],[w242,w0,w3,w61,w2],[w157,w0,w3,w4,w2],[w15,w0,w3,w61,w2],[w10,w14,w3,w4,w2],[w193,w1,w3,w4,w2],[w0,w455,w3,w61,w2],[w0,w1,w3,w170,w4],[w0,w1,w3,w173,w2],[w0,w1,w497,w4,w2],[w0,w1,w50,w61,w2],[w0,w1,w60,w61,w2],[w0,w1,w61,w2,w103],[w0,w483,w14,w3,w2],[w0,w14,w3,w61,w2],[w14,w3,w50,w4,w2],[w14,w3,w4,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 6) (nx := s32_x_3) (decHints s32_P 10 [0x7494a54765]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 21 = s32_d_4.length := rfl
def s32_d_5:=[[w8,w0,w1,w3,w4,w2],[w154,w0,w1,w3,w2],[w6,w0,w1,w3,w4,w2],[w23,w0,w1,w3,w4,w2],[w15,w0,w3,w4,w2],[w10,w0,w1,w3,w4,w2],[w0,w1,w14,w3,w4,w2],[w0,w1,w3,w50,w4,w2],[w0,w1,w3,w60,w4,w2],[w0,w1,w3,w4,w7,w2],[w0,w1,w3,w4,w61,w2],[w0,w1,w3,w4,w2,w17],[w0,w1,w3,w4,w2,w37],[w0,w1,w3,w4,w2,w103],[w0,w1,w3,w4,w2,w21],[w0,w1,w3,w61,w2],[w0,w14,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 21) (nx := s32_x_4) (decHints s32_P 58 [0x110139b2ab863323,0xb58b2bcb9311b80b,0xbb5b16b04b371db3,0x24b3247b23b22b0b,0xbbaeb1b00db0cb10,6]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 17 = s32_d_5.length := rfl
def s32_d_6:=[[w0,w1,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 17) (nx := s32_x_5) (decHints s32_P 44 [0x6b0200b07104b5b0,0x3181211b1408b030,0xab29323b7b2619b1,0x532b3a2]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 171043104053242572
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,17,21),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s33_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s33_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s33_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (3472328296227680304,5,[0,3,4],false) := mkSlice (w := 4) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s33_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (71777214294589695,4,[1,4,2,0],false) := mkSlice (w := 0) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (18446462603027742720,4,[3,2,0,1],true) := mkSlice (w := 16) s33_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SliceProp true s33_R s33_T (2459565876494606882,3,[3,4,2],false) := mkSlice (w := 1) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SliceProp true s33_R s33_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_12 : SliceProp true s33_R s33_T (47851476196393130,3,[1,4,2],false) := mkSlice (w := 1) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_13 : SliceProp true s33_R s33_T (67555025218437360,3,[1,4,0],false) := mkSlice (w := 4) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_14 : SliceProp true s33_R s33_T (3689292520605548544,3,[2,3,0],true) := mkSlice (w := 16) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_15 : SliceProp true s33_R s33_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s33_B s0_B s0_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,6,[1,3,2,4],false),(3689348814741910323,6,[0,3,4,2],false),(1085102592571150095,6,[0,1,4,3],false),(17361641481138401520,6,[1,0,3,4],false),(723401728380766730,5,[1,3,4],false),(3472328296227680304,5,[0,3,4],false),(14757395258967641292,4,[4,3,2,0],true),(71777214294589695,4,[1,4,2,0],false),(18446462603027742720,4,[3,2,0,1],true),(16557098929935,3,[0,1,3],false),(2459565876494606882,3,[3,4,2],false),(13889313184910721216,3,[4,3,0],true),(47851476196393130,3,[1,4,2],false),(67555025218437360,3,[1,4,0],false),(3689292520605548544,3,[2,3,0],true),(264913582878960,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_15
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(8,[]),(6,[]),(0,[]),(4,[]),(1,[]),(7,[]),(5,[]),(12,[]),(14,[]),(11,[]),(0,[(1,1,3)]),(4,[(1,1,2)]),(13,[]),(15,[]),(0,[(3,1,3)]),(10,[]),(0,[(1,0,3)]),(1,[(3,1,2)]),(0,[(1,0,1)]),(4,[(1,0,2)]),(3,[(1,2,3),(0,1,4)]),(2,[(1,1,3)]),(2,[(3,2,3)]),(3,[(1,2,3)]),(4,[(1,0,1)]),(4,[(2,1,2)]),(0,[(3,1,3),(1,4,0)]),(2,[(3,1,3)]),(5,[(3,1,2)]),(0,[(3,0,3)]),(1,[(0,0,2)]),(1,[(2,0,1)]),(4,[(3,1,2)]),(5,[(0,0,2)]),(2,[(2,3,2),(1,4,1)]),(1,[(0,0,1)]),(4,[(3,0,1)]),(1,[(0,1,2)]),(5,[(0,0,1)]),(3,[(2,1,2)]),(5,[(3,0,2)]),(4,[(0,1,2)]),(5,[(1,1,2)]),(2,[(3,1,3),(1,4,2)]),(0,[(3,0,3),(1,4,1)]),(4,[(3,1,2),(1,3,0)]),(3,[(2,2,3)]),(4,[(0,0,1)]),(5,[(2,1,2)]),(1,[(0,0,2),(1,4,1)]),(4,[(2,1,2),(1,3,0)]),(4,[(2,0,1)]),(4,[(3,0,2)]),(5,[(1,0,1)]),(5,[(2,0,1)]),(1,[(0,0,2),(3,4,1)]),(3,[(1,2,3),(3,1,4)]),(4,[(1,0,1),(0,0,1)]),(4,[(3,0,1),(1,3,2)]),(4,[(3,0,1),(3,3,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[6,7,9,11,13,15,16,17,18,19,20,22,25],[1,4,5,12,14,21,23,24,27,29,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [64,128,512,2048,8192,32768,65536,131072,262144,524288,1048576,4194304,33554432]
def s33_QM : List Nat := [2,16,32,4096,16384,2097152,8388608,16777216,134217728,536870912,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 61 61 2047 13 11 2048 (ofL [36046397799139329,1126449931223104,4098]) (ofL [1152921504606846975,1152921504606846975,8388607]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,1,4,7,2,3,8,5,6,9,12,10,11,13,14,15],[17,20,18,16,19,21,22,23,25,26,27,24,28,62,29,30],[86,31,34,35,106,32,33,61,64,68,102,36,37,63,65,67],[69,71,90,100,38,39,66,70,72,73,74,75,79,82,88,92],[93,108,113,115,120,155,159,219,40,41,76,77,78,91,94,97],[99,103,104,107,109,114,126,127,152,230,239,249,281,286,42,44],[80,81,83,87,101,105,110,111,112,116,118,119,121,122,132,139],[140,149,156,158,175,190,204,209,216,235,43,45,46,51,84,85],[89,95,96,98,117,125,130,133,134,135,136,137,141,142,143,144],[145,147,150,151,153,154,160,161,162,172,176,189,191,192,193,210],[212,215,217,218,220,231,233,123,124,128,131,138,146,148,157,163],[164,165,167,168,169,170,171,173,177,178,180,181,182,185,187,188],[194,195,196,197,198,199,200,201,202,203,205,206,208,211,214,221],[222,224,225,228,232,234,236,237,238,258,259,284,287,47,48,49],[50,129,166,174,179,183,184,186,207,213,223,226,227,229,240,241],[243,244,245,246,247,248,253,254,255,256,260,261,262,263,264,265],[270,273,275,276,277,279,280,282,285,288,289]]
def s33_d_4:=[[w38,w6,w0,w34,w4],[w38,w0,w34,w3,w4],[w38,w0,w34,w142,w4],[w42,w0,w34,w11,w4],[w83,w54,w0,w1,w4],[w83,w0,w97,w3,w4],[w83,w0,w126,w3,w2],[w52,w20,w22,w1,w2],[w52,w22,w16,w1,w3],[w64,w24,w1,w3,w4],[w64,w0,w452,w3,w4],[w64,w0,w110,w3,w4],[w64,w0,w1,w11,w4],[w64,w0,w1,w169,w4],[w64,w0,w34,w3,w4],[w64,w0,w273,w3,w4],[w64,w0,w273,w3,w2],[w118,w22,w1,w70,w2],[w118,w24,w1,w4,w2],[w153,w24,w1,w4,w2],[w342,w24,w1,w4,w2],[w239,w24,w1,w4,w2],[w356,w0,w3,w4,w2],[w363,w0,w3,w4,w2],[w54,w432,w1,w4,w2],[w54,w108,w1,w4,w2],[w54,w24,w1,w4,w2],[w54,w0,w59,w4,w2],[w54,w0,w481,w4,w2],[w408,w22,w1,w4,w2],[w410,w0,w1,w4,w2],[w195,w22,w1,w4,w2],[w162,w22,w1,w4,w2],[w162,w24,w1,w4,w2],[w411,w0,w1,w4,w2],[w426,w164,w1,w4,w2],[w20,w22,w34,w4,w2],[w20,w22,w167,w4,w2],[w20,w262,w1,w4,w2],[w20,w263,w1,w4,w2],[w20,w164,w1,w4,w2],[w260,w24,w1,w4,w2],[w427,w24,w1,w4,w2],[w48,w22,w1,w212,w2],[w48,w75,w1,w4,w2],[w48,w16,w1,w4,w21],[w48,w197,w1,w4,w2],[w48,w24,w1,w4,w2],[w48,w0,w59,w4,w2],[w48,w0,w34,w4,w2],[w48,w0,w480,w4,w2],[w429,w0,w1,w4,w2],[w22,w16,w34,w3,w4],[w22,w16,w167,w3,w4],[w24,w1,w126,w3,w2],[w24,w1,w3,w210,w2],[w24,w1,w3,w90,w2],[w24,w204,w3,w4,w2],[w24,w34,w3,w4,w2],[w0,w97,w11,w4,w36],[w0,w284,w503,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 5 [0x8c02eb3c]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 61 = s33_d_4.length := rfl
def s33_d_5:=[[w38,w230,w0,w1,w3,w4],[w38,w8,w6,w0,w1,w4],[w38,w8,w0,w110,w3,w4],[w38,w8,w0,w1,w142,w4],[w38,w8,w0,w34,w3,w4],[w38,w52,w0,w1,w3,w4],[w38,w46,w0,w3,w4,w37],[w38,w23,w0,w3,w4,w36],[w38,w0,w1,w97,w3,w4],[w38,w0,w1,w34,w3,w4],[w38,w0,w34,w3,w4],[w38,w0,w34,w3,w4,w2],[w42,w8,w0,w110,w3,w4],[w42,w8,w0,w1,w11,w4],[w42,w8,w0,w34,w3,w4],[w42,w54,w0,w1,w4,w2],[w42,w48,w0,w1,w4,w2],[w42,w0,w1,w3,w90,w2],[w42,w0,w34,w3,w4,w2],[w83,w8,w0,w1,w3,w4],[w83,w33,w0,w3,w4,w2],[w83,w46,w0,w3,w4,w2],[w83,w20,w0,w1,w4,w2],[w320,w0,w1,w3,w4,w2],[w328,w48,w0,w1,w4,w2],[w151,w22,w1,w3,w4,w2],[w151,w24,w1,w3,w4,w2],[w329,w0,w1,w3,w4,w2],[w51,w52,w0,w1,w3,w2],[w51,w75,w1,w3,w4,w2],[w51,w108,w1,w3,w4,w2],[w51,w24,w1,w3,w4,w2],[w51,w0,w204,w3,w4,w2],[w51,w0,w34,w3,w4,w2],[w152,w49,w1,w4,w2],[w152,w6,w0,w1,w4,w2],[w152,w33,w1,w3,w4,w2],[w332,w0,w1,w3,w4,w2],[w8,w64,w0,w1,w3,w4],[w8,w20,w22,w1,w4,w2],[w8,w48,w0,w1,w4,w2],[w8,w22,w16,w1,w3,w4],[w8,w24,w1,w3,w4,w2],[w8,w0,w59,w3,w4,w2],[w337,w0,w1,w3,w4,w2],[w52,w33,w0,w3,w4,w2],[w52,w46,w0,w3,w4,w2],[w52,w23,w0,w3,w4,w2],[w52,w20,w0,w1,w4,w2],[w52,w22,w0,w1,w3,w2],[w52,w16,w0,w1,w3,w4],[w52,w0,w1,w11,w4,w2],[w52,w0,w1,w207,w4,w2],[w52,w0,w34,w3,w4,w2],[w64,w0,w1,w3,w4],[w64,w0,w1,w3,w4,w2],[w64,w0,w1,w3,w4,w21],[w64,w0,w1,w3,w2],[w118,w22,w16,w1,w4,w2],[w118,w16,w0,w1,w4,w21],[w118,w0,w1,w4,w70,w2],[w153,w24,w0,w1,w4,w2],[w153,w24,w1,w4,w2],[w153,w24,w1,w4,w2,w21],[w49,w24,w1,w4,w2],[w49,w24,w1,w4,w2,w21],[w49,w0,w59,w4,w2],[w49,w0,w34,w4,w2],[w239,w0,w1,w4,w70,w2],[w6,w22,w16,w1,w4,w2],[w6,w75,w0,w1,w4,w2],[w6,w16,w0,w1,w4,w21],[w6,w197,w0,w1,w4,w2],[w6,w24,w0,w1,w4,w2],[w6,w24,w1,w4,w2],[w6,w0,w1,w4,w113,w2],[w6,w0,w1,w4,w70,w2],[w6,w0,w59,w4,w2],[w6,w0,w34,w4,w2],[w85,w193,w1,w4,w2],[w85,w16,w0,w1,w4,w21],[w85,w24,w0,w1,w4,w2],[w85,w24,w1,w4,w2],[w351,w0,w1,w4,w2],[w355,w0,w1,w3,w4,w2],[w358,w24,w1,w3,w4,w2],[w33,w24,w1,w3,w4,w2],[w46,w54,w0,w1,w4,w2],[w46,w20,w0,w4,w2,w37],[w46,w16,w0,w3,w4,w37],[w46,w24,w1,w3,w4,w2],[w46,w0,w1,w97,w11,w4],[w46,w0,w1,w11,w4,w128],[w46,w0,w1,w3,w113,w2],[w46,w0,w11,w4,w36,w2],[w46,w0,w11,w4,w2,w37],[w367,w0,w1,w3,w4,w2],[w23,w20,w22,w1,w4,w2],[w23,w20,w0,w4,w36,w2],[w23,w22,w16,w1,w3,w4],[w23,w16,w0,w3,w4,w36],[w23,w0,w11,w4,w36,w2],[w157,w20,w0,w1,w4,w2],[w157,w16,w0,w1,w3,w4],[w191,w22,w16,w1,w3,w2],[w396,w0,w1,w3,w4,w2],[w161,w20,w22,w1,w4,w2],[w161,w22,w16,w1,w3,w4],[w406,w0,w1,w3,w4,w2],[w407,w48,w0,w1,w4,w2],[w54,w425,w0,w1,w4,w2],[w54,w22,w1,w4,w2],[w54,w0,w1,w477,w4,w2],[w54,w0,w1,w4,w513,w2],[w54,w0,w1,w4,w36,w2],[w54,w0,w1,w4,w2,w37],[w54,w0,w1,w4,w2,w21],[w195,w0,w1,w4,w2],[w195,w0,w1,w4,w2,w37],[w162,w0,w1,w4,w2],[w162,w0,w1,w4,w2,w21],[w253,w0,w3,w4,w36,w2],[w254,w0,w1,w3,w4,w2],[w254,w0,w34,w3,w4,w2],[w255,w0,w3,w4,w2,w37],[w424,w48,w0,w1,w4,w2],[w259,w24,w1,w4,w2],[w259,w24,w1,w4,w2,w21],[w20,w22,w1,w205,w4,w2],[w20,w22,w1,w4,w36,w2],[w20,w22,w1,w4,w2,w177],[w20,w22,w1,w4,w2,w37],[w20,w22,w1,w4,w2,w21],[w20,w75,w1,w4,w2],[w20,w108,w1,w4,w36,w2],[w20,w108,w1,w4,w2],[w20,w24,w1,w4,w2],[w20,w24,w1,w4,w2,w21],[w20,w0,w1,w59,w4,w2],[w20,w0,w1,w34,w4,w2],[w20,w0,w1,w4,w173,w2],[w20,w0,w1,w4,w175,w2],[w20,w0,w1,w4,w2,w128],[w20,w0,w1,w4,w2,w219],[w20,w0,w59,w4,w2],[w20,w0,w34,w4,w2],[w260,w0,w1,w4,w2,w21],[w48,w22,w1,w4,w2],[w48,w16,w1,w4,w2],[w48,w0,w1,w41,w4,w2],[w48,w0,w1,w4,w212,w2],[w48,w0,w1,w4,w2,w21],[w428,w0,w1,w4,w2],[w22,w16,w1,w3,w4,w177],[w22,w16,w1,w3,w4,w37],[w22,w16,w1,w3,w4,w21],[w22,w16,w1,w3,w70,w2],[w22,w198,w1,w3,w4,w2],[w22,w24,w1,w3,w4,w2],[w22,w0,w34,w3,w4,w2],[w22,w0,w167,w3,w4,w2],[w22,w1,w3,w4,w70,w2],[w262,w0,w1,w3,w4,w2],[w75,w0,w110,w3,w4,w2],[w75,w0,w34,w3,w4,w2],[w263,w0,w1,w3,w4,w2],[w433,w0,w1,w3,w4,w2],[w108,w16,w1,w3,w4,w2],[w434,w0,w1,w3,w4,w2],[w16,w24,w1,w3,w4,w2],[w16,w24,w1,w3,w4,w21],[w16,w0,w1,w34,w3,w4],[w16,w0,w1,w3,w4,w173],[w16,w0,w1,w3,w4,w128],[w16,w0,w1,w3,w4,w219],[w16,w0,w59,w3,w4,w2],[w16,w0,w34,w3,w4],[w16,w0,w276,w3,w4,w2],[w16,w1,w3,w171,w4,w2],[w436,w0,w1,w3,w4,w2],[w437,w0,w1,w3,w4,w2],[w24,w1,w487,w3,w4,w2],[w24,w1,w11,w4,w2],[w24,w1,w169,w4,w2],[w24,w1,w3,w41,w4,w2],[w24,w1,w3,w41,w4,w21],[w24,w1,w3,w4,w70,w2],[w24,w1,w3,w4,w36,w2],[w24,w1,w3,w4,w2],[w164,w0,w1,w3,w4,w2],[w164,w1,w3,w4,w2],[w0,w447,w1,w3,w4,w2],[w0,w270,w206,w4,w2],[w0,w1,w97,w11,w4],[w0,w1,w34,w11,w4,w2],[w0,w1,w126,w3,w2,w21],[w0,w1,w471,w3,w2],[w0,w1,w11,w41,w4,w37],[w0,w1,w11,w41,w4,w21],[w0,w1,w11,w172,w4,w2],[w0,w1,w11,w4,w175,w2],[w0,w1,w11,w4,w128],[w0,w1,w207,w172,w4,w2],[w0,w1,w169,w41,w4,w21],[w0,w1,w3,w171,w36,w2],[w0,w1,w3,w4,w506,w2],[w0,w1,w3,w4,w210,w2],[w0,w1,w3,w4,w516,w2],[w0,w1,w3,w4,w526,w2],[w0,w1,w3,w4,w215,w21],[w0,w1,w3,w4,w538,w2],[w0,w1,w3,w4,w539,w2],[w0,w1,w3,w113,w36,w2],[w0,w1,w3,w210,w2],[w0,w1,w3,w90,w2,w21],[w0,w1,w142,w4,w113,w2],[w0,w1,w284,w4,w2],[w0,w462,w3,w4,w2],[w0,w59,w11,w4,w2],[w0,w59,w206,w4,w2],[w0,w59,w3,w4,w2],[w0,w59,w208,w4,w2],[w0,w204,w3,w4,w2],[w0,w97,w3,w4,w36,w2],[w0,w34,w11,w4,w2],[w0,w34,w3,w4,w2],[w0,w34,w3,w4,w2,w21],[w0,w126,w3,w4,w2,w37],[w0,w126,w3,w36,w2],[w0,w276,w3,w4,w2],[w0,w40,w3,w4,w36,w2],[w0,w167,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 61) (nx := s33_x_4) (decHints s33_P 616 [0x2c02c2c2d2ccc2c,0x4f000bfbfb14f2d0,0xfa00fdc3cedddcc1,0x4391f81f2a2e0f30,0xfbd74d24dc00b7b4,0x1069f2f12b3d60d2,0xf0e0660e0260e0,0x2fa2f26ad41f1bdd,0x941903f70f1b03b,0xd05decec051f5979,0x74666df0f303c105,0x901f2bfd6cd2bed,0xeb9c11f10f22003b,0xabaafc010f11feb2,0xb5aabaaba02ab0ea,0xf0fb3b1e024f0b60,0x81fa029ca2f11220,0x1a61fab60fabeb0,0xb2f010b91f0b1cb,0xb03aa19a11aacc0e,0x2f3e00ea11aabfca,0x90f0080f94f180fe,0x34eb1630090f001,0xbbc2200a1fad84f0,0x5c244f1e2e0f54f2,0x33282fcb7c3d02,0x30df00e6b40f6b6b,0x31f00ea50f003a39,0xeaaba3c2fd0f1d0a,0x27d28b231f2282f2,0x51e04b50f2ec640f,0xb33a555c2edb330e,0x4f531fa5582f0eaa,0xf64f021f042f58d0,0x6630f8c68c60b592,0xca0fb0fb41f000b0,0x20b0b222b71f03af,0xc002b000b0202002,0xc2eb2371f0e09c07,0xf4b5d660033260f9,0x1f84f70f41f22111,0x18d0e0fb051f24ba,0x42f504f5610fa0db,0x70f3b0e0fb00b8c5,0xaba3030110b24ffb,0xa9aaba10ea9a62fa,0x1152fa20facd1e1a,0x30110b74f0b92f30,0xc30df080e182b66,0x80f03c2e03c90f1e,0x3c1e081e08406004,0x3f942fb30df42fed,0x1301fd40310b42ff,0xfebeb094f000b00e,0x4f8c11662e0cb913,0x82b6610b8c8c98c2,0xb0116611661e1,0xe014f014f0bd90f7,0x2c00b0dc2e03c0,0x43af34f30b0fb03f,0xba30df40e8660b6,0xf0b24f44660b64d4,0xfb000b0072]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_5 : 232 = s33_d_5.length := by decide +kernel
def s33_d_6:=[[w225,w51,w0,w1,w3,w4,w2],[w225,w0,w1,w3,w4,w2],[w311,w0,w1,w3,w4,w2],[w312,w0,w1,w3,w4,w2],[w313,w0,w1,w3,w4,w2],[w38,w8,w0,w1,w3,w4],[w38,w8,w0,w1,w3,w4,w2],[w38,w6,w0,w1,w4,w2],[w38,w46,w0,w1,w3,w4,w2],[w38,w23,w0,w1,w3,w4],[w38,w16,w1,w3,w4,w2],[w38,w0,w1,w3,w41,w4,w2],[w38,w0,w1,w3,w171,w4,w2],[w38,w0,w1,w3,w4,w113,w2],[w38,w0,w1,w3,w4,w36,w2],[w38,w0,w1,w3,w4,w37],[w38,w0,w1,w3,w4,w21],[w38,w0,w1,w142,w4,w2],[w42,w8,w0,w1,w3,w4],[w42,w8,w0,w1,w3,w4,w2],[w42,w8,w0,w1,w3,w2],[w42,w49,w0,w1,w4,w2],[w42,w6,w0,w1,w4,w2],[w42,w33,w0,w1,w3,w4,w2],[w42,w20,w0,w1,w4,w2],[w42,w16,w0,w1,w3,w4,w2],[w42,w0,w270,w3,w4,w2],[w42,w0,w1,w11,w4,w2],[w42,w0,w1,w206,w4,w2],[w42,w0,w1,w3,w41,w2],[w42,w0,w1,w3,w4,w36,w2],[w42,w0,w1,w3,w4,w2],[w42,w0,w1,w3,w4,w21],[w42,w0,w1,w208,w4,w2],[w42,w0,w59,w3,w4,w2],[w83,w0,w1,w3,w4,w36,w2],[w83,w0,w1,w3,w4,w2],[w229,w51,w0,w1,w3,w4,w2],[w229,w0,w1,w3,w4,w2],[w230,w0,w1,w3,w4,w2],[w151,w51,w0,w1,w3,w4,w2],[w151,w0,w1,w3,w4,w2],[w51,w8,w0,w1,w3,w4,w2],[w51,w6,w0,w1,w4,w2],[w51,w23,w0,w1,w3,w4,w2],[w51,w22,w1,w3,w4,w2],[w51,w0,w1,w3,w4,w36,w2],[w51,w0,w1,w3,w4,w2,w37],[w51,w0,w1,w3,w4,w2,w21],[w152,w0,w1,w3,w4,w2],[w8,w49,w0,w1,w4,w2],[w8,w6,w0,w1,w4,w2],[w8,w33,w0,w1,w3,w4,w2],[w8,w46,w0,w1,w3,w4,w2],[w8,w20,w0,w1,w4,w2],[w8,w22,w0,w1,w3,w4,w2],[w8,w75,w0,w1,w3,w4,w2],[w8,w16,w0,w1,w3,w4],[w8,w0,w110,w3,w4,w2],[w8,w0,w1,w34,w3,w4,w2],[w8,w0,w1,w11,w4,w2],[w8,w0,w1,w3,w41,w4],[w8,w0,w1,w3,w4,w36,w2],[w8,w0,w1,w3,w4,w2],[w8,w0,w1,w3,w4,w2,w37],[w8,w0,w1,w3,w4,w2,w21],[w8,w0,w1,w3,w2,w21],[w8,w0,w34,w3,w4,w2],[w52,w0,w1,w3,w4,w2],[w52,w0,w1,w3,w4,w2,w37],[w118,w16,w0,w1,w4,w2],[w49,w0,w1,w41,w4,w2],[w49,w0,w1,w4,w2,w21],[w6,w22,w0,w1,w4,w2],[w6,w16,w0,w1,w4,w2],[w6,w0,w1,w41,w4,w2],[w6,w0,w1,w4,w2,w21],[w85,w0,w1,w4,w2,w21],[w354,w0,w1,w3,w4,w2],[w357,w0,w1,w3,w4,w2],[w33,w0,w1,w3,w41,w4,w2],[w33,w0,w1,w3,w4,w2,w21],[w33,w0,w3,w4,w36,w2],[w33,w0,w3,w4,w2,w37],[w366,w0,w1,w3,w4,w2],[w46,w20,w0,w1,w4,w2],[w46,w16,w0,w1,w3,w4,w2],[w46,w0,w1,w97,w3,w4,w2],[w46,w0,w1,w11,w4,w2],[w46,w0,w1,w3,w4,w2,w128],[w46,w0,w1,w3,w4,w2,w21],[w46,w0,w3,w4,w36,w2],[w46,w0,w3,w4,w2,w37],[w23,w20,w0,w1,w4,w2],[w23,w22,w0,w1,w3,w4,w2],[w23,w16,w0,w1,w3,w4],[w23,w0,w1,w11,w4,w2],[w23,w0,w3,w4,w36,w2],[w23,w0,w3,w4,w2,w37],[w157,w0,w1,w3,w4,w2],[w191,w16,w0,w1,w3,w4,w2],[w191,w0,w1,w3,w4,w2],[w193,w1,w3,w4,w2,w21],[w161,w22,w0,w1,w3,w4,w2],[w161,w0,w1,w3,w4,w2],[w54,w0,w1,w4,w2],[w253,w0,w1,w3,w4,w2],[w255,w0,w1,w3,w4,w2],[w20,w22,w1,w4,w2],[w20,w0,w1,w41,w4,w2],[w20,w0,w1,w4,w36,w2],[w20,w0,w1,w4,w2,w37],[w20,w0,w1,w4,w2,w21],[w48,w0,w1,w4,w2],[w431,w0,w1,w3,w4,w2],[w22,w16,w1,w3,w4,w2],[w22,w0,w1,w205,w3,w4,w2],[w22,w0,w1,w3,w4,w36,w2],[w22,w0,w1,w3,w4,w2,w177],[w22,w0,w1,w3,w4,w2,w37],[w22,w0,w1,w3,w4,w2,w21],[w75,w0,w1,w3,w4,w2],[w108,w0,w1,w3,w4,w36,w2],[w108,w0,w1,w3,w4,w2],[w16,w0,w1,w281,w3,w4,w2],[w16,w0,w1,w3,w4,w70,w2],[w16,w0,w1,w3,w4,w36,w2],[w16,w0,w1,w3,w4,w2,w37],[w16,w0,w1,w3,w4,w2,w21],[w16,w0,w1,w3,w4,w37],[w16,w0,w1,w3,w4,w21],[w197,w0,w1,w3,w4,w2],[w198,w0,w1,w3,w4,w2],[w198,w0,w1,w3,w4,w2,w37],[w24,w0,w1,w3,w4,w2],[w24,w0,w1,w3,w4,w2,w21],[w24,w1,w3,w4,w2],[w24,w1,w3,w4,w2,w21],[w0,w453,w1,w3,w4,w2],[w0,w1,w463,w3,w4,w2],[w0,w1,w59,w3,w4,w2],[w0,w1,w465,w3,w4,w2],[w0,w1,w97,w3,w4,w2],[w0,w1,w34,w3,w4,w2],[w0,w1,w126,w3,w4,w2],[w0,w1,w40,w3,w4,w2],[w0,w1,w205,w3,w4,w2],[w0,w1,w281,w3,w4,w2],[w0,w1,w11,w41,w4,w2],[w0,w1,w11,w4,w36,w2],[w0,w1,w11,w4,w2,w37],[w0,w1,w11,w4,w2,w21],[w0,w1,w207,w4,w2,w37],[w0,w1,w169,w4,w2,w21],[w0,w1,w3,w41,w4,w175,w2],[w0,w1,w3,w41,w4,w36,w2],[w0,w1,w3,w41,w4,w2],[w0,w1,w3,w41,w4,w2,w37],[w0,w1,w3,w41,w4,w2,w21],[w0,w1,w3,w41,w4,w21],[w0,w1,w3,w41,w2,w21],[w0,w1,w3,w171,w4,w2],[w0,w1,w3,w172,w4,w2],[w0,w1,w3,w172,w4,w2,w37],[w0,w1,w3,w4,w113,w2],[w0,w1,w3,w4,w90,w2],[w0,w1,w3,w4,w173,w2],[w0,w1,w3,w4,w512,w2],[w0,w1,w3,w4,w70,w2],[w0,w1,w3,w4,w215,w36,w2],[w0,w1,w3,w4,w215,w2],[w0,w1,w3,w4,w175,w2],[w0,w1,w3,w4,w36,w2,w21],[w0,w1,w3,w4,w2,w548],[w0,w1,w3,w4,w2,w302],[w0,w1,w3,w4,w2,w128],[w0,w1,w3,w4,w2,w177],[w0,w1,w3,w4,w2,w21],[w0,w1,w3,w4,w2,w219],[w0,w59,w3,w4,w2],[w0,w34,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 232) (nx := s33_x_5) (decHints s33_P 3904 [0xf1b1614b2d0f40f0,0xb120113310714102,0x10415b0e11b1b114,0x1181a01df1201133,0x12f416150e10b5b,0xe16611812011331,0x3107711611df4116,0x682e166118120113,0xdcd3d5588bcdc006,0x3b64b4b11222dcc6,0x220e12cbc009dd0,0xe2112b1f4f131910,0x137f12c191021010,0x994d5d18a5f1c34,0x4ccc922115599770,0x10e0105019ec004c,0x2b012e012e01f1f,0xe14b32f2bf1f4b4b,0x4b11811bc8cf14b0,0xdf1414cf6cfbb374,0x170e15b1cc1ecf01,0x96b515110e5b953e,0xe11b1bd1e12194d9,0x9115111b1b51e182,0x22131912114b0e12,0x1121122112b18cf1,0x6880f51f8dc1e129,0x686611ed00f001e8,0xd910f03b7b71fe2f,0x100e1f2f01102bf,0x3360e26300103b5e,0x63366c1f0b636556,0x3b0e6eb2b62b1b0e,0xf911c4f12145f2b1,0x1f2b1100331107,0x74418b102b1012b0,0x66eafcb60811f23,0x366f8fa8f6365562,0xfcb6cb62b1b6003,0x6cb9f111b066066f,0x91616102bcb1b03b,0x81bbf2b11331112f,0xb121181e182b6611,0xcfcb13311acf911e,0xcb919cbebcb11009,0x1161210fd1012bcb,0x32b1bbf911bcf9,0xe108101182b6611,0xbb3743e060015010,0x771112f41161519d,0x2b66110020113310,0x51182e1610810118,0x16161181182b1166,0x18122b13311ccf91,0x16161181e182b661,0xbcf2b11ccf0b1179,0x74181e182b661181,0x3bf15141420f0bb3,0x11331001112f411,0xaf72f62f91101712,0xf1e141120f994af4,0x449b4648b21f752,0xdb0b9b01108b4043,0x2e022f402bf0500b,0xf7d100cc00b0e09,0xf4004b0065c1bac5,0xe01b2e07700b11d,0xd5060150e04b5c3b,0xb0d0fd0f06ac31f7,0xe201102230b0b322,0x5220e509600e22b1,0xf5447742b25565c5,0x6d0f261130f74521,0xf2540f51106154f,0x85510330744700d,0x864f2b0e641f6011,0xb32236674f32f008,0xb0be6f0b3b34b553,0x4b3b1e0661b3b333,0xf6f022e03b63b6,0x2f0e010330043f0b,0x408b002b002c2e09,0x8f4b00553e074974,0x1b0330009fb8f005,0x4b04b8d003b0e0,0x8d800d96f55c1b06,0x4b069f79f0058fc,0xc9f99f0e050e051e,0xc3b082e04b01b2e0,0x22f7b069f08b04bf,0xe03b2d03b0e092e0,0xbc02077b0e0ed2,0xe012e03300dcfdbf,0xfd3e03c0e0bc0bc0,0x10748060608052e0,0x2f4004b05052f070,0xb03b0e012e077002,0x1af3b09d74081e04,0x4e08103b04b61f89,0x1010e00e103b051,0x1af2e077b079f0fb,0xf000f1e03d03b0e0,0x22f4a1f7faf5530,0xc7b011011033077b,0xdc2f54fb2f3c91f9,0xf7b81f447b7b3cb,0xf60f4874113cd2f6,0xc3f20200113c70,0x2b013f0300b0202,0x90f07c0e02203f0,0x4f6656560023230e,0x663b63b1e630b356,0xb2a23230c3a0c1ba,0x51b51b5a4fb1f0e1,0x660e3b63b60b30b3,0x2219f22b222b02b0,0x201102230b0b322b,0x21e02002b4f22b2,0x300b010e0c3f20e,0xe022b4f002b005f,0xf26e046f0033f07c,0xe02b0010030b0074,0x9cf10c1a0056f0c0,0x21211e4f1d4f133f,0xf0c110e0102b9113,0xf115f21a113b3bda,0x11353f1a1135f125,0x44640e13b0e12b9,0xb660b6011084043,0xe040900b1d0d4844,0xdf800211dfb01df3,0xe06c40e00b1e0101,0xbf7cf7441f5048b2,0x743274565f8b114e,0x1df451e4fcf81e43,0x3db4245440e39b32,0x40ecf4437462f447,0x5b5b0e35b50e4004,0x79c0e424236b4544,0x60e082e04060504,0x366556061c2e0840,0xf1c61c3306e8f00e,0xdf0363f33636627,0x75f31c740a9f04cf,0x221dd1f4744010af,0xf03301c1c03a0f1d,0x1ccbf0d1f11cf195,0xc373f33a0f331c1d,0x1c95f744014331c1,0x436431c74685f7b3,0xa0f43360af454474,0x744328f420f4473,0x5f363f22f0e40044,0x1f1e41c43373f4d7,0x8f0304c052e04748,0xc04c83f0030e060c,0xf74809003003b0f4,0xb0e050e0500b5f83,0x1e070e0900b6f005,0x6cc5f004cb5f03b,0xdf0e09092e010902,0xe03003d5f0090530,0xf441481e4318f493,0xf00ecc5f3b0f7412,0x90e0901414473d5,0x60f113e01030510e,0x7094043011945410,0x449957f0b47f0110,0x3b6cd9f511b99119,0x51067f002beb01b0,0x807784221df48765,0x65081180e0208833,0xeb82b830df868060,0x1b11b1b91b08802b,0x1211aa911902f11b,0xe14b0e1653f1a112,0x7f77f800d49f55c1,0x421df4004b0108,0xb003b1e05012e077,0xc7f022022080e04,0xf4e20b7f08af0e0f,0x93fe0f01e201e2e5,0xf00e0ff5f027fe0f,0x33051450e0f0fd7,0x4c44011089c01df8,0x445442e918f1e04c,0x6440110755703305,0x1dac28f661dac886,0x6f6e5f03fe2730df,0x677f616f60e5ad60,0x83fad26fad6ada3f,0x60654e0608d636f6,0x30e06006003d8f06,0xbbbb0bb0bbbb3bb3,0x68f9b9ba3f9b393f,0x6360e359b59b578f,0x33072fb3f033b0f3,0xb06b26b0f5f6b36b,0xe5b26f5b3e7f9af6,0x60e030363f355b51,0xf0ea1ba3391f6b3f,0x6ff7f08fa0a2a0d7,0xb51b588f98f1e1b3,0xe060647f3b3f351,0x4f29fcaf1e323266,0x2e219f2237e2a7f4,0xf56f46f5e31e2c3f,0x82e070406092f01,0x2fe1fc0f080e061e,0x87f1139f55005c10,0xf5c59f76f203f0e2,0x3fb4f2b5f66f5567,0xa3f8b4706f748fcd,0x2b25c0f39f16f018,0x6f66f26f97f11847,0x36f4b18b2f82b258,0x7447002b25c0fd3f,0x4b0110514b50330,0x6fbc007d4b04b58f,0x54451e468f4547f,0xb9b4401105775033,0x9b89f21f0e9b78fd,0xb3b000b6b700addb,0x5e1f76f80013fa05,0xf0403bb4701b03b0,0xb0e0e3fc5f589f7a,0xa3b07c6b00118b36,0x3b033fa5e1f160c,0x5b8b8b7c6b707011,0xb3b555b66f05b00e,0x3f7c06b0e075f6c3,0x1b668890fa11c2fe,0xf51b55a6f1bd3f1b,0x7110015f0a057fe3,0x855003363206744,0x4feb118866eb6011,0x7c3206b50451166c,0x110830fd01df8033,0x5b86f5b5b6b5b440,0x4515b36b077c6b11,0x20a7447117c6b0e1,0x110501b503323f3,0xb1b88fa1b965f1b9,0xb40f1bc0f1ba4fa1,0xb0cad4fa1b11e1f1,0xb0e1a6fb1f98f511,0xa917f2f0df925fa1,0xbfc0fac6fabab38f,0xab91b11e1f1b82f9,0xba911985f9abf9a9,0xfe4fab115bfaabaa,0xa6fd6f48f61f117b,0xa11abab9119511b1,0x18bf35f1ab116bf1,0x80e656580e161f0e,0x88338078112f487,0xb9948840e0110e02,0xb4c504949009980,0x4948034011944911,0x8f54496440e90110,0x11949484949110ba,0x6990110074803404,0xc46440b446654464,0xb1d011045470340a,0x405d03b0055f500,0x5e047b0af1e0122f,0x47b80e0cbf1e0701,0x9f0bb8f544aaf7b4,0x47b47b00b40e0cd9,0x1047b17034007b40,0x662b657570bdbf01,0xf842b2b487584768,0x8833808becf48fc,0x8ebf2b3af0110442,0x50408b003b0e0710,0xf5e048b321df1e01,0x449b49b1e080011d,0xd480b0e40e0b9b5,0xbdb0110474503404,0xe00b05b5145b45b0,0x33442040046c0b40,0xb6b0110484f480,0x30cf1e032f2032f,0x30e0f9f0017e0e9f,0xe3bb2db2dbdbbbdb,0xbbbbd5f3a0f3a0f1,0x6b301101e3bb0bb0,0x373f336b2116b11e,0xf313136b6b0e0130,0xea11d2f11fbf1e9,0x3199a212115bf1a1,0xf9f45f1a10ea911,0xb16b0b6b43110e01,0x111e010443342116,0xea1170f112cf313,0x1199a212116bf1a1,0xe0103cf31a11aa9,0x4006506094770011,0xb0e9f2e080015e07,0xf2b02bf9f67bf7b2,0xcf0068bf686601e2,0xb0e080f94f8112b3,0x10f2f10e014e0113,0x47476f1f68565066,0x112b32f803084cf,0x5658668118081518,0xbfbf803044074768,0xb2cf407110110112,0xf6cf5052e4b117b2,0x1f4fbc30304747a5,0x4457571e8b01101e,0xdf430df30304747,0x8f011011f7cf4463,0x5950bf04f04ff3fc,0x300b0b4717449b6f,0x100e600112e09930,0xe060155e07406006,0xf9bf0e1b59f0e1b0,0x7475af5af1b51502,0x5fa36af3032a0aa4,0x3b00414470112e00,0x175e040140034f50,0xf0bd8f49d0e05cf0,0x3042e0480b45441b,0xabf011071480b0cf,0x6011715cf3bb479b,0x210114117011610e,0xe8b1151106131301,0x1011411041011710,0x8f11a2f118313012,0x415114bf1a9ff3fe,0x210111cf1f3f4110,0xe1b1101171831301,0x17101102f11b0e10,0x1518313012101141,0x102f11b10e1b1101,0x121011aa41175151,0x3f49110e01083130,0xdf1af0df1e3f0bb,0xe1411499451511bf,0x490e17b313012100,0x686c1f0b6f8f8c64,0x49484949611b9f86,0x1acf8c82b0b84119,0x4baf71f11807f0b1,0xf0e6f0b0b09f0fb4,0xdfbc9f0fb31ffb96,0x4a1f47b00b4006dd,0xdcf00b00b007b40,0x10f1af043f0e]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_6 : 181 = s33_d_6.length := by decide +kernel
def s33_d_7:=[[w38,w0,w1,w3,w4,w2],[w42,w0,w1,w3,w4,w2],[w51,w0,w1,w3,w4,w2],[w8,w0,w1,w3,w4,w2],[w49,w0,w1,w4,w2],[w6,w0,w1,w4,w2],[w33,w0,w1,w3,w4,w2],[w46,w0,w1,w3,w4,w2],[w23,w0,w1,w3,w4,w2],[w20,w0,w1,w4,w2],[w22,w0,w1,w3,w4,w2],[w16,w0,w1,w3,w4,w2],[w0,w1,w11,w4,w2],[w0,w1,w3,w41,w4,w2],[w0,w1,w3,w4,w36,w2],[w0,w1,w3,w4,w2,w37],[w0,w1,w3,w4,w2,w21]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 181) (nx := s33_x_6) (decHints s33_P 1018 [0x1792d1b8f97156d5,0xfd3d12e213211f22,0xdee5159fed2c179f,0x95d900f91e21e516,0xc22114e2cd91f0f1,0x63d1bd4d101f1dde,0xc8f64f97126f6515,0x2b217782f9dc13bf,0xd82254f2b313331f,0x34f69d9f50f176f7,0x668620f2b644fcb6,0x21f8cb92b96115c8,0xf82b2af2b8911989,0xd872f2b1130fcb2a,0xc562f10f52f50f17,0x651f84fd8f67ac59,0xa9f6fc92f0e55e27,0x6e59c8e589f62ccc,0xc60fac6ac81f61e2,0xf691f671f6e2a2fa,0x18f94f5054bfc061,0xd04bfb3fe6f90f70,0x203030207703f7b8,0x76f23f0d9fc1fb1f,0xb3b80f04b70f4b7b,0x4b61f4be2f0c2f3,0x3b3b00bd4d4bf2f,0x7ba4f0a1f7bc6f7b,0x2f0e013f03b03b00,0xf52fc1fb1f23f0d,0xe51e236e252562f1,0xc2f20fc4f33f5e39,0x230e25e38af32233,0xec2e4f271f2d4f23,0xd2f72f05ff4f5e32,0xf40e240e24554575,0xf8f8b51f40bf8b43,0x9f8b2d4e3f8b53f4,0x42422ae523e54750,0x7745f4747735f472,0xf34f25f15f36e24,0x1f487f6545643f47,0x5f40e7233433247d,0xe8f27fdc4b9f75f5,0xf86681e317f37447,0xf47734747765d665,0x833847795f41e7d1,0xa1f885f81e363f3,0x7b0f477f9505953f,0x1bf955f020303020,0xf07440e70a8f98d0,0x4ca2f4ca0f00e3a5,0x700740e0cd9973f0,0xe7b0f47047783f4,0x99030e037f03030,0x597f2e57afae2525,0xf3e5f317f3b7f35e,0xc580f44fc7fa7fa5,0xd43f8dafd7f7859,0x9f9af93f80e55e27,0x7f23e567f57f3d8c,0x21e5f5f0e59c6e59,0xdf7f0d80de7f81e,0x2f808f8d4f6e2a0f,0x3f019f28f7056d5e,0x32f6f0200e2076c5,0xffc02bfcaf93f020,0xe50503e50d5fc5,0x220506d5e5f5f50,0x3f48f065f6c38f6c,0x220202073f06ca,0xf05c16f06f0e4f02,0x363f346f306fe2f2,0x6fc3f35e237f329f,0xf0615f69d13f30f5,0x65693f0033f2b6a7,0xb00dd60866850b2f,0x79d99f66f7002b2,0x9d86f089dd3f855f,0xf0802b0302030200,0xf040f7d8f4f0e0c3,0xd849f96fc0fd6f23,0x7f3735f447723f07,0xaf9b81f9be7f1e3b,0x38f59b51f454bafa,0x2e74773479b00f9b,0x3f47477d1f74d1f4,0x346f0e3243422e38,0x6f21fb6fd3f0e71e,0x1f74ff1f4a6fe1fc,0xe5f3745f44778d44,0x48f5b60f5bf7f1e3,0x36f58f5bf0f11a3f,0x7747734755b2d151,0x4b0f4710e795f474,0x20e31129f2e3b0f7,0x1186f1e321312eaf,0xdc1f1f1faf69fa4f,0x925f1b97716afb4f,0xb08f1bc4fa1bc7fa,0x1f1116f06f1b91f1,0x188f98f68f78f1b0,0xa90c9547f51b2c15,0xf179911985f9b6f9,0xca0c0cab5f971f1,0xf2a05f0c1156fa0c,0xf307f30c2131239,0x1fb1f50f149f96fc,0xf40f1c1fd6fb1fc,5]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_x_7 := toC16 s33_d_7
theorem s33_n_7 : 17 = s33_d_7.length := rfl
def s33_d_8:=[[w0,w1,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelN true s33_T 8 s33_d_8 := levelStep_fast (nl := 17) (nx := s33_x_7) (decHints s33_P 44 [0x56d53d25cd254d57,0xf727325cc5dd52d,0x232325d7f0f7ec70,0xdc2c01ffdbd323ed]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 9 := lowSearch s33_B s33_l_8 (by decide +kernel)

def s34_T : Nat := 110544383686261640
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s34_B s28_B s28_L (by decide +kernel)
def s34_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,7,8,9,11,12,13,15,19,23,24],[0,1,2,4,5,6,10,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,128,256,512,2048,4096,8192,32768,524288,8388608,16777216]
def s34_QM : List Nat := [1,2,4,16,32,64,1024,16384,65536,131072,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_6:=[[w0,w1,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x20fe0]) s34_cfg (LevelN_nil true s34_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T : Nat := 12297339283754773740
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s35_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s35_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s35_B s16_B s16_L (by decide +kernel)
def s35_Z : List SliceD := [(1085102592571150095,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,5,6,7,10,11,13,14,15,19,21,23,25,27,29,31],[0,1,4,8,9,12,16,17,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,8,32,64,128,1024,2048,8192,16384,32768,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s35_QM : List Nat := [1,2,16,256,512,4096,65536,131072,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 3 3 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,1,2,3,4]]
def s35_d_4:=[[w49,w0,w1,w4,w2],[w0,w1,w60,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 2 = s35_d_4.length := rfl
def s35_d_5:=[[w0,w1,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 2) (nx := s35_x_4) (decHints s35_P 12 [0x210012042130]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 9001675928894202
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s36_B s22_B s22_L (by decide +kernel)
def s36_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,16,17,18,19,20],[0,2,8,10,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def s36_QM : List Nat := [1,4,256,1024,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_6:=[[w0,w1,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x20fe0]) s36_cfg (LevelN_nil true s36_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def stop_T : Nat := 6154915988473992
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,18,22),(3,20,28),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,9,[1,5,2,0,4],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,8,[1,3,0,4,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,3,5,2,4],false) := mkSlice (w := 2) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,7,[5,1,0,3,4],false) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,7,[1,0,3,4,2],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914691236517205,7,[5,1,3,2,4],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462603027742720,7,[2,5,0,3,1],true) := mkSlice (w := 16) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (868082074056920076,6,[0,3,4,5],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (57421771435671756,6,[0,5,2,4],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (67555025218437360,6,[5,1,0,4],false) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (16711935,6,[1,0,4,2],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (18446744069414584320,6,[4,0,3,2,1],true) := mkSlice (w := 32) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1080880403494997760,6,[1,0,4,5],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1229782938247303441,5,[5,2,4,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4919131752989213764,5,[5,3,2,4],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3674993371882992384,5,[5,2,4,0],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (14699973487531969536,5,[0,5,2,4],false) := mkSlice (w := 10) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4278255360,5,[1,0,4,2],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3377751260921868,5,[0,4,5],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (15728880,5,[0,1,4],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (5787213827046133840,4,[5,3,1,4],false) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3472328296227680304,4,[5,4,3,0],false) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (23925738098196565,4,[5,4,2,1],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,5,0,4],false) := mkSlice (w := 12) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (6148820867675914240,4,[2,3,5,1],true) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1085086035472220160,4,[5,0,3,1],true) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (71776119077928960,4,[0,2,1,5],true) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (1085102592318504960,4,[4,0,3,1],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (17361641477096079360,4,[4,0,3,1],true) := mkSlice (w := 36) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (71777214277877760,4,[4,0,2,1],true) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4294901760,4,[2,0,3,1],true) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (72340172838076673,4,[4,5,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (1224997790627664128,4,[5,2,4],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (289360691352306692,4,[4,5,3],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4899991162510656512,4,[5,2,4],false) := mkSlice (w := 10) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (216176080698999552,4,[4,5,0],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (864704322795998208,4,[0,4,5],false) := mkSlice (w := 10) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (64424509455,3,[1,5,0],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (1030792151280,3,[1,5,0],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (16492674420480,3,[1,5,0],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (13369548,3,[0,4,2],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (983055,3,[1,4,0],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (1157442765409226768,3,[5,4,3],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (19140590478557252,3,[5,4,2],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (22518341739479120,3,[5,4,1],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (263882790727680,3,[1,5,0],false) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (3422604288,3,[0,4,2],false) := mkSlice (w := 10) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (251662080,3,[1,4,0],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (67555025202708480,3,[4,0,1],true) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (16711680,3,[2,0,1],true) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,9,[1,5,2,0,4],false),(1085102592571150095,8,[1,3,0,4,5],false),(14757395258967641292,7,[0,3,5,2,4],false),(17361641481138401520,7,[5,1,0,3,4],false),(4294967295,7,[1,0,3,4,2],false),(6148914691236517205,7,[5,1,3,2,4],false),(18446462603027742720,7,[2,5,0,3,1],true),(868082074056920076,6,[0,3,4,5],false),(57421771435671756,6,[0,5,2,4],false),(67555025218437360,6,[5,1,0,4],false),(4042322160,6,[0,1,3,4],false),(16711935,6,[1,0,4,2],false),(18446744069414584320,6,[4,0,3,2,1],true),(1080880403494997760,6,[1,0,4,5],false),(1229782938247303441,5,[5,2,4,3],false),(4919131752989213764,5,[5,3,2,4],false),(3674993371882992384,5,[5,2,4,0],false),(14699973487531969536,5,[0,5,2,4],false),(4278255360,5,[1,0,4,2],false),(3377751260921868,5,[0,4,5],false),(15728880,5,[0,1,4],false),(5787213827046133840,4,[5,3,1,4],false),(3472328296227680304,4,[5,4,3,0],false),(23925738098196565,4,[5,4,2,1],false),(17294086455919964160,4,[1,5,0,4],false),(6148820867675914240,4,[2,3,5,1],true),(1085086035472220160,4,[5,0,3,1],true),(71776119077928960,4,[0,2,1,5],true),(1085102592318504960,4,[4,0,3,1],true),(17361641477096079360,4,[4,0,3,1],true),(71777214277877760,4,[4,0,2,1],true),(4294901760,4,[2,0,3,1],true),(72340172838076673,4,[4,5,3],false),(1224997790627664128,4,[5,2,4],false),(289360691352306692,4,[4,5,3],false),(4899991162510656512,4,[5,2,4],false),(216176080698999552,4,[4,5,0],false),(864704322795998208,4,[0,4,5],false),(64424509455,3,[1,5,0],false),(1030792151280,3,[1,5,0],false),(16492674420480,3,[1,5,0],false),(13369548,3,[0,4,2],false),(983055,3,[1,4,0],false),(1157442765409226768,3,[5,4,3],false),(19140590478557252,3,[5,4,2],false),(22518341739479120,3,[5,4,1],false),(263882790727680,3,[1,5,0],false),(3422604288,3,[0,4,2],false),(251662080,3,[1,4,0],false),(67555025202708480,3,[4,0,1],true),(16711680,3,[2,0,1],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(14,[]),(6,[]),(25,[]),(8,[]),(5,[]),(7,[]),(9,[]),(11,[]),(10,[]),(13,[]),(16,[]),(12,[]),(38,[]),(20,[]),(33,[]),(18,[]),(15,[]),(32,[]),(19,[]),(21,[]),(1,[]),(17,[]),(0,[]),(31,[]),(27,[]),(23,[]),(40,[]),(39,[]),(28,[]),(26,[]),(36,[]),(29,[]),(22,[]),(41,[]),(35,[]),(34,[]),(6,[(1,2,3)]),(6,[(1,1,2)]),(30,[]),(50,[]),(24,[]),(37,[]),(5,[(3,0,4)]),(5,[(3,3,4)]),(45,[]),(6,[(3,2,4)]),(5,[(0,0,4)]),(12,[(1,1,2)]),(4,[(2,0,1)]),(47,[]),(6,[(1,2,4)]),(43,[]),(3,[(1,2,4)]),(9,[(1,2,3)]),(0,[(3,3,4)]),(2,[(3,2,4)]),(5,[(0,2,4)]),(6,[(1,0,1)]),(46,[]),(42,[]),(4,[(3,1,3)]),(6,[(1,1,4)]),(13,[(1,1,3)]),(10,[(3,0,3)]),(48,[]),(33,[(3,1,2)]),(49,[]),(11,[(3,1,2)]),(6,[(1,1,2),(1,2,3)]),(0,[(1,3,4)]),(12,[(2,0,2)]),(1,[(3,2,3)]),(6,[(3,2,3)]),(4,[(0,0,1)]),(1,[(1,2,4)]),(2,[(1,2,4)]),(6,[(3,0,1)]),(44,[]),(6,[(3,1,4)]),(10,[(0,0,1)]),(1,[(1,2,3)]),(4,[(0,0,3)]),(1,[(2,3,4)]),(20,[(0,0,2)]),(0,[(0,3,4)]),(10,[(1,0,3)]),(35,[(3,1,2)]),(20,[(3,0,2)]),(13,[(1,2,3)]),(0,[(1,1,3)]),(7,[(0,2,3)]),(11,[(2,0,1)]),(0,[(3,3,4),(1,5,1)]),(0,[(3,1,4)]),(0,[(3,2,4)]),(1,[(0,3,4)]),(7,[(1,2,3)]),(10,[(2,0,1)]),(20,[(1,0,2)]),(6,[(1,2,3),(1,2,4)]),(8,[(3,0,3)]),(10,[(3,0,1)]),(13,[(1,1,2)]),(13,[(2,1,3)]),(6,[(2,4,1),(1,5,3)]),(1,[(1,3,4)]),(10,[(3,1,3)]),(2,[(2,4,2),(1,5,0)]),(1,[(3,2,4)]),(10,[(1,0,1)]),(11,[(0,0,1)]),(1,[(0,3,4),(1,2,5)]),(1,[(2,3,4),(1,5,2)]),(6,[(1,2,3),(0,5,1),(1,0,6)]),(0,[(0,0,4)]),(1,[(0,0,2)]),(10,[(0,1,3)]),(1,[(1,2,4),(0,3,4)]),(6,[(1,2,3),(0,5,1)]),(0,[(1,1,4)]),(7,[(2,2,3)]),(8,[(1,0,1)]),(8,[(3,1,3)]),(0,[(1,4,1),(3,3,5)]),(1,[(1,3,4),(3,2,5)]),(0,[(2,0,3)]),(0,[(2,3,4)]),(6,[(1,0,2)]),(8,[(1,0,3)]),(18,[(2,2,3)]),(19,[(3,0,1)]),(32,[(2,0,2)]),(0,[(1,1,3),(3,1,4)]),(0,[(3,1,4),(2,0,3)]),(0,[(3,2,4),(2,0,3)]),(6,[(1,2,3),(3,0,1)]),(6,[(2,4,1),(1,5,2)]),(10,[(2,0,1),(3,4,3)]),(0,[(2,0,1)]),(9,[(2,1,2)]),(0,[(1,1,3),(0,3,4)]),(0,[(2,4,1),(1,5,3)]),(6,[(1,2,3),(2,5,1)]),(7,[(2,2,3),(1,4,0)]),(8,[(2,3,1),(1,4,0)]),(9,[(1,1,2)]),(11,[(0,0,2)]),(0,[(1,3,1),(0,4,5)]),(0,[(1,3,4),(0,0,5)]),(0,[(1,3,4),(2,5,1)]),(0,[(2,0,1),(3,5,4)]),(7,[(1,2,3),(0,2,3)]),(0,[(0,0,3)]),(3,[(1,1,4)]),(8,[(1,1,3)]),(10,[(2,0,3)]),(20,[(0,0,1)]),(0,[(0,0,4),(1,5,1)]),(0,[(0,3,4),(1,5,1)]),(0,[(2,3,1),(3,5,4)]),(0,[(2,3,4),(1,5,1)]),(0,[(3,1,4),(0,0,3)]),(0,[(3,2,4),(0,0,3)]),(0,[(3,2,4),(3,3,4)]),(0,[(3,3,4),(2,5,1)]),(1,[(1,3,4),(0,0,2)]),(1,[(2,3,4),(3,2,4)]),(4,[(0,0,3),(1,1,5)]),(9,[(1,2,3),(0,1,4)]),(0,[(2,0,1),(3,5,4),(1,3,6)]),(1,[(0,2,0),(1,3,4),(3,2,6)]),(1,[(1,3,4),(3,2,5),(0,3,4)]),(0,[(0,2,4)]),(9,[(1,1,3)]),(20,[(1,0,1)]),(20,[(2,0,1)]),(20,[(3,0,1)]),(0,[(0,0,4),(3,3,4)]),(0,[(0,2,4),(3,3,4)]),(0,[(0,3,0),(3,5,4)]),(0,[(1,1,3),(0,2,4)]),(0,[(1,1,3),(1,3,4)]),(0,[(1,1,3),(3,3,4)]),(0,[(1,1,4),(0,0,3)]),(0,[(1,3,1),(0,0,5)]),(0,[(1,3,1),(3,4,5)]),(0,[(2,0,1),(1,5,3)]),(0,[(2,0,1),(3,3,4)]),(0,[(2,0,3),(3,3,4)]),(0,[(3,3,4),(3,5,0)]),(1,[(1,2,3),(0,3,4)]),(1,[(1,3,4),(0,3,4)]),(1,[(2,3,4),(0,0,2)]),(3,[(1,2,4),(3,1,5)]),(4,[(0,0,3),(3,5,1)]),(6,[(1,0,1),(3,2,3)]),(8,[(1,3,1),(3,0,4)]),(10,[(0,1,3),(1,0,4)]),(11,[(2,0,1),(3,1,2)]),(20,[(1,2,0),(2,3,1)]),(0,[(0,3,0),(1,4,1),(3,3,6)]),(0,[(1,3,1),(2,0,1),(3,6,4)]),(0,[(1,4,1),(3,3,5),(0,6,0)]),(0,[(2,3,1),(3,5,4),(0,2,4)]),(0,[(3,3,0),(1,4,1),(3,3,6)]),(0,[(3,3,4),(1,5,1),(0,0,4)]),(1,[(0,2,0),(1,3,4),(3,5,6)]),(6,[(1,2,3),(1,0,1),(0,5,6)]),(0,[(2,0,4)]),(0,[(3,1,3)]),(1,[(3,3,4)]),(9,[(2,1,3)]),(19,[(1,0,2)]),(20,[(0,1,2)]),(20,[(1,1,2)]),(20,[(2,0,2)]),(20,[(2,1,2)]),(20,[(3,1,2)]),(0,[(0,0,4),(0,0,3)]),(0,[(0,0,4),(1,3,5)]),(0,[(0,0,4),(2,5,1)]),(0,[(0,3,0),(1,5,1)]),(0,[(0,3,4),(3,5,0)]),(0,[(1,1,3),(0,0,4)]),(0,[(1,1,3),(2,0,1)]),(0,[(1,1,3),(2,0,3)]),(0,[(1,1,4),(2,0,3)]),(0,[(1,3,4),(3,2,4)]),(0,[(2,0,1),(1,5,4)]),(0,[(2,0,4),(1,5,1)]),(0,[(2,0,4),(1,5,3)]),(0,[(2,0,4),(3,3,4)]),(0,[(2,3,1),(3,5,0)]),(0,[(2,4,1),(3,5,0)]),(0,[(3,1,3),(0,2,4)]),(0,[(3,1,4),(0,0,4)]),(0,[(3,1,4),(0,2,4)]),(0,[(3,2,4),(0,0,4)]),(0,[(3,3,0),(0,5,4)]),(0,[(3,3,0),(1,5,1)]),(0,[(3,3,0),(2,5,1)]),(0,[(3,3,0),(3,5,4)]),(0,[(3,3,4),(0,3,4)]),(1,[(0,3,4),(0,0,2)]),(6,[(1,0,1),(1,2,3)]),(6,[(1,2,0),(0,4,5)]),(6,[(1,2,0),(3,4,5)]),(10,[(1,0,3),(0,1,4)]),(11,[(0,0,2),(1,1,4)]),(20,[(3,1,2),(1,0,3)]),(0,[(0,0,4),(1,5,1),(3,3,6)]),(0,[(0,0,4),(2,4,1),(1,6,3)]),(0,[(0,0,4),(2,5,1),(1,6,3)]),(0,[(0,3,0),(3,5,4),(3,2,4)]),(0,[(1,1,3),(3,1,4),(0,0,4)]),(0,[(1,1,3),(3,1,4),(0,2,4)]),(0,[(1,3,1),(0,0,4),(3,6,5)]),(0,[(3,1,4),(0,0,4),(0,0,3)]),(0,[(3,2,4),(2,0,3),(3,3,4)]),(0,[(3,3,4),(2,5,1),(2,0,4)]),(1,[(0,2,0),(0,3,4),(1,5,6)]),(1,[(1,3,4),(0,3,4),(0,0,2)]),(6,[(1,2,0),(1,2,3),(3,4,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[11,15,16,18,19,20,24,26,27,32,36,38,40,42,43,46,48,50,52],[4,8,10,13,14,22,25,28,30,31,41,51,53,54,56,58,59,60,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2048,32768,65536,262144,524288,1048576,16777216,67108864,134217728,4294967296,68719476736,274877906944,1099511627776,4398046511104,8796093022208,70368744177664,281474976710656,1125899906842624,4503599627370496]
def stop_QM : List Nat := [16,256,1024,8192,16384,4194304,33554432,268435456,1073741824,2147483648,2199023255552,2251799813685248,9007199254740992,18014398509481984,72057594037927936,288230376151711744,576460752303423488,1152921504606846976,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 263 263 524287 19 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,35184439197824,4398054899728]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,3,6,12,1,7,9,5,17,14,10,8,13,11,16],[15,4,23,18,27,26,24,33,30,19,36,21,37,29,39,31],[34,25,42,35,43,45,44,28,53,32,46,41,47,50,52,38],[22,20,57,54,62,49,61,56,60,65,67,63,48,51,68,69],[83,64,71,70,87,72,74,76,55,58,79,78,263,82,59,66],[81,85,86,40,73,75,77,84,88,90,97,98,269,264,299,89],[91,92,99,266,267,298,300,93,94,96,268,272,278,282,284,80],[101,102,104,107,265,271,273,275,277,283,95,106,109,110,274,276],[279,280,286,293,578,100,103,108,111,112,113,270,281,290,291,294],[114,115,116,117,118,134,285,287,288,289,292,296,297,306,334,342],[387,399,413,428,435,442,445,448,449,460,520,521,523,531,105,120],[122,123,124,136,143,144,295,302,303,307,309,310,313,316,317,320],[321,322,326,327,328,329,330,331,333,338,343,346,348,349,350,351],[359,364,367,370,371,373,378,380,386,407,415,416,417,418,429,440],[443,444,450,456,464,468,518,524,542,558,575,579,121,125,130,131],[132,133,135,137,148,301,305,308,315,325,332,335,336,337,339,340],[341,344,345,357,358,360,361,362,363,374,377]]
def stop_d_3:=[[w29,w25,w535,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4:=[[w74,w29,w0,w1,w91],[w67,w0,w1,w91,w32],[w29,w25,w124,w4,w27],[w29,w0,w1,w7,w91],[w29,w200,w1,w3,w27],[w29,w138,w3,w4,w27],[w1,w7,w91,w17,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 3 [0x3c11f3c]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 7 = stop_d_4.length := rfl
def stop_d_5:=[[w13,w28,w0,w1,w11,w12],[w13,w0,w1,w11,w12,w9],[w184,w29,w1,w3,w4,w27],[w232,w0,w1,w3,w2,w9],[w74,w29,w419,w3,w2,w5],[w74,w29,w0,w1,w3,w27],[w74,w29,w0,w1,w79,w2],[w117,w29,w0,w1,w3,w27],[w8,w6,w0,w1,w299,w180],[w6,w0,w18,w1,w39,w5],[w6,w0,w1,w213,w2,w5],[w6,w0,w1,w214,w2,w5],[w63,w0,w286,w2,w5],[w63,w0,w176,w2,w5],[w63,w3,w146,w2,w5],[w67,w0,w1,w91,w2,w5],[w67,w0,w1,w79,w2,w32],[w244,w3,w7,w2,w66,w5],[w371,w0,w3,w4,w2,w5],[w15,w29,w1,w3,w4,w27],[w29,w25,w1,w3,w4,w27],[w29,w0,w1,w3,w145,w2],[w29,w0,w1,w3,w529,w2],[w29,w0,w1,w3,w7,w27],[w29,w0,w1,w7,w79,w2],[w29,w1,w3,w4,w27,w66],[w163,w0,w1,w3,w4,w27],[w0,w30,w1,w11,w12,w5],[w0,w200,w1,w3,w27,w32],[w0,w138,w3,w4,w27,w32],[w0,w1,w3,w12,w100,w45],[w0,w1,w7,w91,w2,w9],[w0,w1,w7,w91,w17,w5],[w0,w1,w7,w91,w32],[w138,w3,w7,w2,w66,w5],[w58,w3,w7,w2,w129,w5],[w1,w3,w7,w27,w17,w9],[w1,w7,w79,w2,w17,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 7) (nx := stop_x_4) (decHints stop_P 66 [0x2b11f3c4dfc0df4d,0xb8b0ecbbbcbcb92f,0xa8b8b0ecbbbcbcb8,0xbaacb7c0dfbbbb3e,0xd93f4d222f22fbbb,0x2f2b92ff2f82f3c4,0xb44f4f12ff4f12ff,0x4422fab82ff4faba,0xad8a0df2b2babf4f,0x60f12f6]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 38 = stop_d_5.length := rfl
def stop_d_6_0:=[[w56,w0,w18,w1,w3,w2,w5],[w47,w6,w0,w1,w12,w2,w5],[w47,w0,w3,w12,w216,w2,w5],[w81,w29,w0,w1,w3,w7,w2],[w81,w1,w3,w7,w2,w17,w9],[w310,w0,w1,w3,w12,w2,w5],[w13,w44,w0,w1,w3,w2,w9],[w13,w8,w0,w1,w3,w146,w2],[w13,w6,w0,w1,w7,w2,w9],[w13,w132,w0,w1,w4,w2,w5],[w13,w122,w0,w1,w3,w4,w2],[w13,w28,w0,w1,w11,w7,w2],[w13,w28,w0,w1,w3,w12,w2],[w13,w28,w1,w69,w3,w4,w2],[w13,w251,w0,w1,w3,w4,w2],[w13,w0,w18,w1,w3,w2,w9],[w13,w0,w1,w140,w3,w4,w2],[w13,w0,w1,w277,w3,w4,w2],[w13,w0,w1,w11,w12,w5],[w13,w0,w1,w11,w7,w2,w9],[w13,w0,w1,w3,w12,w2,w9],[w13,w1,w14,w3,w7,w2,w9],[w116,w1,w14,w3,w7,w2,w5],[w183,w243,w0,w3,w4,w2,w5],[w183,w1,w3,w7,w2,w43,w5],[w184,w0,w1,w3,w4,w27,w32],[w314,w0,w1,w3,w4,w39,w5],[w226,w0,w1,w3,w4,w27,w32],[w316,w10,w0,w1,w3,w4,w5],[w76,w189,w0,w1,w3,w4,w5],[w76,w105,w0,w1,w3,w4,w9],[w76,w0,w166,w1,w3,w4,w5],[w318,w0,w1,w3,w4,w27,w2],[w231,w6,w0,w1,w12,w2,w5],[w321,w0,w3,w12,w2,w5],[w44,w6,w0,w53,w1,w2,w5],[w44,w6,w0,w1,w2,w5,w9],[w44,w0,w30,w1,w3,w2,w5],[w44,w0,w1,w3,w12,w5,w45],[w44,w0,w1,w3,w100,w2,w45],[w44,w18,w1,w3,w2,w5,w45],[w232,w0,w1,w3,w2,w5],[w149,w67,w0,w1,w3,w2,w5],[w149,w0,w1,w3,w12,w5],[w149,w0,w1,w3,w7,w2,w9],[w323,w0,w1,w3,w7,w2,w5],[w74,w31,w29,w0,w1,w3,w2],[w74,w15,w29,w1,w3,w2,w5],[w74,w29,w0,w1,w3,w71,w2],[w74,w29,w0,w1,w3,w2,w104],[w74,w29,w0,w1,w3,w2,w35],[w74,w29,w268,w1,w3,w2,w5],[w150,w10,w0,w1,w3,w12,w5],[w150,w0,w1,w11,w12,w2,w5],[w150,w0,w1,w3,w12,w17,w5],[w233,w0,w1,w3,w12,w2,w5],[w233,w0,w1,w3,w7,w2,w5],[w326,w0,w1,w3,w2,w5],[w131,w119,w0,w1,w40,w5],[w131,w119,w0,w1,w2,w5],[w131,w6,w0,w1,w40,w5],[w235,w0,w1,w11,w101,w5],[w117,w0,w1,w3,w27,w2,w9],[w117,w0,w1,w3,w27,w17,w5],[w117,w0,w1,w3,w27,w32],[w117,w0,w1,w3,w2,w66,w5],[w8,w119,w0,w1,w40,w5],[w8,w6,w63,w0,w2,w5],[w8,w6,w95,w0,w2,w5],[w8,w6,w0,w1,w40,w5],[w8,w6,w0,w1,w39,w5],[w8,w6,w0,w1,w39,w5,w9],[w8,w6,w0,w1,w102,w5],[w8,w6,w0,w1,w2,w5,w55],[w8,w6,w0,w1,w2,w5,w92],[w8,w6,w0,w1,w2,w55],[w8,w6,w0,w1,w2,w180],[w8,w33,w30,w1,w3,w2,w5],[w8,w132,w0,w1,w2,w5],[w8,w0,w1,w11,w101,w5],[w8,w0,w1,w89,w3,w2,w9],[w8,w0,w1,w3,w114,w2,w45],[w8,w0,w1,w3,w19,w2,w92],[w8,w0,w1,w3,w27,w2,w9],[w8,w0,w1,w3,w2,w147,w5],[w8,w0,w1,w3,w2,w66,w5],[w8,w0,w1,w288,w2,w5],[w8,w0,w1,w289,w2,w5],[w8,w30,w1,w14,w3,w2,w5],[w186,w6,w0,w1,w2,w5],[w186,w0,w1,w11,w2,w5],[w236,w6,w0,w1,w2,w5],[w338,w0,w1,w3,w2,w66,w5],[w119,w0,w57,w40,w4,w5],[w346,w0,w1,w12,w2,w5],[w6,w33,w0,w174,w2,w5],[w6,w33,w30,w1,w4,w2,w5],[w6,w63,w0,w18,w3,w2,w5],[w6,w63,w0,w18,w2,w5],[w6,w241,w0,w1,w2,w5],[w6,w23,w257,w0,w4,w2,w5],[w6,w23,w0,w78,w4,w2,w5],[w6,w122,w0,w1,w4,w2,w5],[w6,w376,w0,w1,w2,w5],[w6,w15,w0,w1,w12,w2,w5],[w6,w247,w0,w1,w2,w5],[w6,w395,w0,w1,w2,w5],[w6,w10,w160,w1,w4,w2,w5],[w6,w10,w0,w1,w12,w5],[w6,w250,w0,w1,w4,w2,w5],[w6,w194,w0,w1,w4,w2,w5],[w6,w25,w0,w174,w2,w5],[w6,w95,w0,w18,w3,w2,w5],[w6,w95,w0,w18,w2,w5],[w6,w256,w0,w1,w2,w5],[w6,w0,w30,w1,w7,w2,w5],[w6,w0,w18,w53,w1,w2,w5],[w6,w0,w18,w1,w2,w5,w9],[w6,w0,w57,w1,w12,w2,w5],[w6,w0,w57,w40,w4,w5],[w6,w0,w57,w4,w2,w55],[w6,w0,w1,w140,w4,w2,w5],[w6,w0,w1,w111,w12,w2,w5],[w6,w0,w1,w14,w12,w2,w5],[w6,w0,w1,w293,w2,w5],[w6,w0,w1,w127,w2,w5],[w6,w0,w1,w4,w217,w2,w55],[w6,w0,w1,w4,w62,w2,w9],[w6,w0,w1,w4,w299,w2,w180],[w6,w0,w1,w4,w300,w5],[w6,w0,w1,w4,w2,w178,w5],[w6,w0,w1,w4,w2,w129,w5],[w6,w0,w1,w211,w2,w5],[w6,w0,w1,w12,w216,w2,w5],[w6,w0,w1,w12,w2,w5,w9],[w6,w0,w1,w12,w2,w5,w73],[w6,w0,w1,w12,w2,w5,w93],[w6,w0,w1,w297,w2,w5],[w6,w0,w1,w7,w2,w5,w80],[w6,w0,w1,w7,w2,w5,w72],[w6,w0,w1,w7,w2,w5,w93],[w6,w265,w1,w4,w2,w5],[w6,w30,w1,w14,w4,w2,w5],[w6,w1,w69,w7,w2,w5],[w6,w1,w14,w7,w2,w5,w9],[w31,w15,w29,w1,w3,w4,w2],[w31,w29,w25,w1,w3,w4,w2],[w31,w29,w0,w1,w3,w7,w2],[w31,w163,w0,w1,w3,w4,w2],[w31,w0,w18,w1,w3,w2,w9],[w31,w1,w3,w7,w2,w17,w9],[w348,w0,w1,w40,w4,w5],[w86,w0,w1,w40,w4,w5],[w86,w0,w1,w90,w2,w5],[w86,w0,w1,w144,w2,w5],[w33,w30,w26,w3,w4,w2,w5],[w63,w248,w0,w3,w2,w5],[w63,w10,w18,w3,w2,w5],[w63,w0,w18,w11,w2,w5],[w63,w0,w18,w3,w2,w5,w35],[w63,w0,w3,w292,w2,w5],[w63,w0,w3,w114,w2,w5],[w132,w0,w26,w4,w2,w5],[w365,w0,w1,w4,w2,w5],[w94,w0,w3,w12,w2,w5],[w94,w3,w7,w2,w17,w5],[w67,w0,w1,w3,w71,w2,w32],[w67,w0,w1,w79,w2,w5],[w23,w0,w3,w4,w2,w147,w5],[w105,w0,w1,w3,w4,w39,w9],[w244,w0,w3,w4,w2,w66,w5],[w120,w0,w3,w4,w2,w178,w5],[w120,w3,w7,w2,w5,w9],[w122,w0,w1,w3,w4,w19,w2],[w122,w0,w1,w500,w4,w2,w5],[w375,w0,w3,w4,w2,w5],[w378,w0,w1,w4,w2,w5,w9],[w15,w29,w1,w3,w4,w2,w35],[w15,w29,w1,w3,w7,w2,w5],[w15,w0,w1,w3,w4,w27,w32],[w15,w1,w3,w7,w2,w43,w5],[w392,w0,w1,w3,w2,w5],[w394,w0,w1,w3,w2,w5],[w10,w403,w0,w1,w3,w4,w5],[w10,w95,w18,w3,w2,w5],[w10,w0,w1,w11,w4,w19,w9],[w10,w0,w1,w11,w12,w5],[w10,w0,w1,w3,w4,w27,w9],[w10,w0,w1,w3,w12,w100],[w10,w0,w1,w3,w12,w100,w5],[w10,w0,w1,w3,w12,w5,w104],[w10,w0,w1,w3,w12,w5,w93],[w10,w0,w1,w3,w12,w104],[w10,w0,w1,w3,w100,w2,w104],[w10,w18,w1,w3,w12,w5],[w10,w18,w1,w3,w100,w2],[w10,w18,w1,w3,w2,w5,w104],[w10,w18,w1,w3,w2,w5,w9],[w10,w18,w1,w3,w2,w104],[w28,w0,w1,w11,w12,w2,w5],[w194,w0,w1,w3,w4,w19,w2],[w107,w0,w18,w1,w3,w2,w5],[w29,w25,w1,w3,w4,w2,w35],[w29,w0,w1,w3,w4,w27],[w29,w0,w1,w3,w71,w7,w2],[w29,w0,w1,w3,w7,w2,w35],[w163,w0,w1,w3,w4,w2,w35],[w25,w0,w1,w3,w4,w27,w32],[w196,w30,w14,w3,w4,w2,w5],[w416,w30,w1,w3,w4,w2,w5],[w95,w0,w18,w11,w2,w5],[w95,w0,w18,w3,w2,w5,w35],[w423,w0,w3,w4,w2,w5],[w0,w30,w1,w473,w3,w4,w5],[w0,w30,w1,w11,w7,w2,w5],[w0,w30,w1,w3,w515,w2,w5],[w0,w30,w1,w3,w12,w2,w5],[w0,w440,w1,w3,w4,w2],[w0,w267,w1,w11,w2,w5],[w0,w200,w1,w3,w27,w2,w5],[w0,w18,w53,w1,w3,w2,w5],[w0,w18,w109,w1,w3,w2,w5],[w0,w18,w1,w11,w2,w5,w9],[w0,w18,w1,w3,w19,w2,w9],[w0,w18,w1,w3,w39,w2,w5],[w0,w18,w1,w3,w27,w2,w5],[w0,w18,w1,w3,w2,w43,w5],[w0,w18,w1,w3,w2,w9,w35],[w0,w18,w1,w3,w2,w181,w35],[w0,w18,w1,w286,w2,w5],[w0,w18,w1,w176,w2,w5],[w0,w68,w3,w12,w2,w5],[w0,w68,w3,w536,w2,w5],[w0,w26,w3,w4,w2,w301,w5],[w0,w26,w3,w4,w2,w147,w5],[w0,w166,w1,w3,w4,w19,w9],[w0,w166,w1,w3,w4,w43,w5],[w0,w125,w1,w3,w12,w5],[w0,w203,w3,w4,w2,w306,w5],[w0,w138,w3,w4,w27,w2,w5],[w0,w138,w3,w4,w2,w66,w5],[w0,w58,w3,w4,w2,w129,w5],[w0,w58,w112,w4,w2,w5],[w0,w58,w498,w4,w2,w5],[w0,w1,w464,w3,w4,w2,w5],[w0,w1,w140,w3,w4,w19,w2],[w0,w1,w34,w176,w2,w5],[w0,w1,w469,w4,w2,w5],[w0,w1,w40,w98,w4,w5],[w0,w1,w40,w496,w4,w5],[w0,w1,w475,w3,w4,w2,w5],[w0,w1,w489,w3,w4,w2,w5],[w0,w1,w11,w4,w19,w2,w92],[w0,w1,w11,w4,w19,w45],[w0,w1,w11,w4,w2,w147,w5],[w0,w1,w11,w12,w2,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 38) (nx := stop_x_5) (decHints stop_P 1139 [0x2b5c5b4d74414b3f,0x11f11f15bba110b6,0xf4411770e425f011,0x2f6122f11e411f22,0xab41b65b0c15f002,0x4ab41b93fab1b3b4,0xdfb90df3b28d0df4,0xb44aa4a660b0b7d0,0x9b684f3c84f140b0,0x90f82f49b4e4bb3c,0xe46c7bc0b1e49b4,0xf6ca2b445b6c4471,0x2f3c113c6c613795,0x3c4df2fb5f4d4d41,0xbc773301147192f1,0x140e10e414110e9b,0xe171144140e10e4,0xf2b2b0e40e14414,0xe2b3e435f80f3bc8,0x2b0e42b405f80f40,0x131e170c0b6c42b4,0x8b8b0dbb1e8b10e4,0xdbbbdbbb5e8bbb3c,0x144131e1bbdbbbbb,0x471f57733403f171,0xd8b18b1154774433,0x3f12b0e12b0e18be,0xb0e18b1180f49b1a,0x7b4430e144134e18,0xb342c2b9b74d7b2b,0x131e1441311520bb,0xf1e12b3c12b1144,0xbb2e102f1e10b2b6,0x33dbbb3cb4f102f1,0xc0b24bbdbdb6d0df,0x94948bf441e84970,0x90c0c9b5c22770e4,0x99bcfa0df998b8b9,0xa4c448b8b3e93993,0xd8b8beded0dedbb2,0xd3cededbbbbedbb0,0x18bbb3c8b8b0ebb0,0x8cc0e18b118bbb0e,0xed1e7ab977331e91,0xd7720f0b0df77449,0x1e14713bf599449e,0xdf99db8b41f73147,0x9b80dfdb2e9ecc90,0xbdbbbedbb0edb8b9,0xbbb0e1dbdb71f2eb,0x1e84970d103f3e1b,0x88990e494948bf44,0xd8b1e9eb4c888b8b,0xf434f77172e178be,0xe4988a3f41f77473,0xe175ab4739f0df51,0x9330e9bc2bdb7172,0xe91e494417bc449,0xc63c3c2b4433ab91,0xabbaa7f06fe162b8,0xf7c0dfbbd3fabb3e,0xfbbbb1ea22bbbbc3,0xa0b5eabbbbcb7c0d,0xbb0d0dbbdbbbbb2e,0x8b0d1ebbdb3c0d0d,0xdf3c0dbb0dbb3c8b,0xbb0eabba7c0df7c0,0xbcb22bbbbaabb2ea,0xbb0d1ead3fbb6eab,0xb0b22cb0d1ebb44f,0xc6e181e181bbbb0,0xe9b5c29b29b2a0e,0x4b04baa9b9b5c50f,0xb5cdc9dc9601df2e,0x1f009b22dc29b5c9,0xb6c773354f0b41f4,0xb5b0e6c5b6c9b6cd,0x4f77bc13fcbdbcbd,0x4ba20c2864f05b5,0x30f8c8c30f8c4b4b,0x980e030fad220e5c,0xf1c0df9aa1e0a3bf,0x1123f4ca3bf91c0d,0x9bbb3e4a4223f1b4,0xbbbbbdc31f221ebb,0x40e151bbbb5ea0b0,0xf3b01b4414144171,0x449b0e484f77a400,0x70b0ba445b49b84f,0x771711762e45b41e,0xc0e4a77a44a11aa1,0xb0e49ba4a4aa0e43,0xa4aa5b0e47714145,0xdf4dbb711f4144a4,0xfba0df3b3be3faa0,0xfe3f1b1bf2f90f00,0xf74f4dba0df00f23,0xdf93fd5f90f4d90,0xf7d90f00f00fba,0x3f4dc5f3c705f90f,0xf3b4ab41be5f74f3,0xbdba7f501dfe3fe5,0xadbdbbbdb2ebbdbb,0x125f1425f1e100bb,0x3230e42b60f12b7e,0x23403f41135f7dc7,0xb75b1a43c0df7dc1,0xbbdcc3fcb2ebb5b5,0x4fcb2ebb77bbbb33,0xbaa33bbbb33bbdc4,0x2ea0e0bdb2e9b0b0,0xb0bdb2e9b0b0b33,0x42245cab09b5d0df,0xb8a0dfec915f774,0xb8a0df9216ff5f9,0xe7b991e7b4b4ba2f,0xbcbdb77dbbbdbcb1,0xfe18b8b33bbdbbbb,0x11441b1445511500,0x4122f2b14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:=[[w0,w1,w11,w12,w2,w5,w93],[w0,w1,w11,w7,w19,w2,w9],[w0,w1,w11,w7,w2,w43,w5],[w0,w1,w89,w3,w12,w5],[w0,w1,w89,w3,w7,w2,w9],[w0,w1,w282,w3,w7,w2,w5],[w0,w1,w3,w290,w7,w2,w5],[w0,w1,w3,w127,w214,w2,w5],[w0,w1,w3,w127,w62,w5],[w0,w1,w3,w127,w218,w5],[w0,w1,w3,w505,w2,w5],[w0,w1,w3,w4,w27,w66,w32],[w0,w1,w3,w4,w27,w17,w9],[w0,w1,w3,w4,w2,w553,w5],[w0,w1,w3,w4,w2,w43,w80],[w0,w1,w3,w4,w2,w304,w9],[w0,w1,w3,w4,w2,w557,w5],[w0,w1,w3,w211,w2,w5,w568],[w0,w1,w3,w514,w2,w5],[w0,w1,w3,w520,w2,w5],[w0,w1,w3,w521,w2,w5],[w0,w1,w3,w12,w213,w2,w5],[w0,w1,w3,w12,w541,w2,w5],[w0,w1,w3,w12,w19,w2,w9],[w0,w1,w3,w12,w2,w552,w5],[w0,w1,w3,w12,w2,w43,w5],[w0,w1,w3,w12,w2,w5,w561],[w0,w1,w3,w12,w2,w5,w80],[w0,w1,w3,w12,w2,w5,w565],[w0,w1,w3,w12,w2,w5,w72],[w0,w1,w3,w12,w2,w5,w93],[w0,w1,w3,w12,w17,w5,w93],[w0,w1,w3,w213,w2,w5],[w0,w1,w3,w214,w2,w5],[w0,w1,w3,w71,w7,w2,w45],[w0,w1,w3,w528,w2,w5],[w0,w1,w3,w145,w2,w17,w5],[w0,w1,w3,w145,w2,w9],[w0,w1,w3,w145,w2,w32],[w0,w1,w3,w7,w27,w2,w9],[w0,w1,w3,w7,w27,w17,w5],[w0,w1,w3,w7,w27,w32],[w0,w1,w3,w7,w2,w66,w5],[w0,w1,w3,w146,w2,w5,w181],[w0,w1,w3,w532,w2,w5],[w0,w1,w98,w4,w2,w55],[w0,w1,w493,w4,w2,w55],[w0,w1,w112,w12,w2,w5],[w0,w1,w12,w543,w2,w5],[w0,w1,w12,w79,w2,w5],[w0,w1,w7,w91,w2,w5],[w0,w1,w7,w79,w2,w17,w5],[w0,w1,w7,w79,w2,w9],[w0,w1,w7,w79,w2,w32],[w0,w466,w3,w4,w2,w5],[w0,w3,w12,w540,w2,w5],[w30,w1,w40,w3,w4,w5],[w30,w1,w141,w3,w4,w2,w5],[w30,w1,w69,w3,w4,w2,w5],[w30,w1,w14,w3,w4,w2,w5],[w30,w1,w14,w3,w7,w2,w5],[w135,w1,w69,w3,w4,w2,w5],[w18,w1,w3,w146,w2,w5],[w109,w1,w3,w7,w2,w17,w5],[w203,w1,w3,w7,w2,w43,w5],[w1,w69,w3,w12,w2,w5],[w1,w168,w3,w12,w2,w5],[w1,w14,w3,w12,w2,w5,w9],[w1,w11,w7,w2,w43,w5],[w1,w3,w12,w7,w17,w5,w9],[w1,w3,w12,w2,w43,w5],[w1,w3,w71,w7,w2,w17,w9],[w1,w3,w7,w39,w17,w5,w9],[w1,w3,w7,w2,w129,w5],[w1,w3,w7,w2,w66,w5],[w1,w3,w7,w2,w17,w9,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 38) (nx := stop_x_5) (decHints stop_P 451 [0x45bbc4bc130f1714,0xfbc2b90e45b44774,0x4aa44bc120bc617b,0xba4a0b0bcbdb770b,0x5fd5fab7741f63fa,0x1b3bab41b4790dff,0x7250401df3b1b32f,0x40b4aa223e160fab,0x46c2424246c0b0b4,0x130f169e49b46c6c,0xb3fdbaa5b0b0b146,0x63fa4d1e4a9baa77,0xc6c227e0f4d7734f,0x70ddbbb0b0bbc0d6,0xbeb20f2b1d9b36c3,0x2b2b20f2b2beb0e2,0xdf1d82f6c2b9d5b,0xbd1f33f1dd1f2bfc,0x442b1d2be0f5b2b2,0x6c2b32f00e2bab1d,0xb2b1d6c332f0dc1d,0x2bab74f1dabab44a,0x1d442bab2babab2b,0xa5c5b721202b2bab,0xb9b440e9b9d1ebb1,0xe1ebeb3e1ebeb119,0xc335b5b449b5c221,0xe6c338e4cb5b6c46,0xb6c779b6c6ccb5b0,0xb7fabab335b9b445,0x31e413fab2b45fab,0x2b2b06f2bab2bab3,0xfb7f736c0ddbb2f,0x2b2b66ebad6f4f36,0xc2b2b6c5b66ebb2f,0xf4ff4f772b45f5b6,0xb2b54f5bc5ff4f66,0x6fab2b5bf4f5b9b2,0x4b662b7d1f72b2b0,0xdfec9ec97f0df0e,0xe049b6e46c225c08,0x1ea71d3f1ea0b9b1,0xbb5baa445b9dbbbb,0x2f0b0b4410b338c3,0xb2b2b0e0b50fdb47,0x5c1e46c33442b0ea,0xabab4ba2f662bb2f,0xab64f16fdcab2244,0x422dc24ab4abdc0e,0x60f32f68c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 332 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w221,w6,w0,w1,w4,w2,w5],[w56,w82,w10,w0,w1,w3,w4,w5],[w56,w44,w0,w1,w3,w2,w5],[w56,w8,w0,w1,w3,w2,w5],[w56,w6,w0,w1,w4,w2,w5],[w56,w15,w0,w1,w3,w4,w2,w5],[w56,w87,w0,w1,w3,w4,w2,w5],[w56,w0,w135,w1,w3,w4,w2],[w56,w0,w1,w141,w3,w4,w2,w5],[w56,w0,w1,w14,w3,w4,w2,w5],[w56,w0,w1,w11,w4,w2,w5],[w56,w0,w1,w3,w4,w2,w43,w5],[w56,w0,w1,w3,w7,w2,w5],[w115,w8,w6,w0,w1,w2,w5],[w115,w8,w0,w1,w11,w2,w5],[w222,w6,w0,w1,w4,w2,w5],[w47,w8,w6,w0,w1,w2,w5],[w47,w6,w10,w0,w1,w4,w2,w5],[w47,w6,w0,w1,w4,w62,w2,w5],[w47,w6,w0,w1,w4,w2,w9],[w47,w6,w0,w1,w99,w2,w5],[w47,w6,w0,w1,w7,w2,w5],[w47,w0,w1,w3,w127,w2,w5],[w47,w0,w1,w3,w12,w2,w5],[w308,w0,w1,w40,w3,w4,w5],[w309,w10,w0,w1,w3,w4,w2,w5],[w223,w6,w0,w1,w4,w2,w5],[w224,w0,w1,w3,w12,w2,w5],[w224,w0,w1,w3,w7,w2,w5],[w81,w6,w0,w1,w7,w2,w5],[w81,w10,w0,w1,w3,w7,w2,w5],[w81,w0,w1,w3,w12,w2,w5],[w81,w0,w1,w3,w7,w2,w17,w5],[w81,w0,w1,w3,w7,w2,w9],[w81,w0,w1,w3,w7,w2,w32],[w13,w44,w0,w1,w3,w2,w5],[w13,w8,w33,w0,w1,w3,w2,w5],[w13,w8,w15,w0,w1,w3,w2,w5],[w13,w8,w28,w0,w1,w3,w2],[w13,w8,w25,w0,w1,w3,w2,w5],[w13,w8,w0,w1,w14,w3,w2,w5],[w13,w8,w0,w1,w3,w114,w2],[w13,w8,w0,w1,w3,w2,w148],[w13,w8,w0,w1,w3,w2,w9],[w13,w6,w33,w0,w1,w4,w2,w5],[w13,w6,w15,w0,w1,w4,w2,w5],[w13,w6,w25,w0,w1,w4,w2,w5],[w13,w6,w0,w1,w14,w4,w2,w5],[w13,w6,w0,w1,w4,w2,w9],[w13,w6,w0,w1,w7,w2,w5],[w13,w33,w0,w26,w3,w4,w2,w5],[w13,w33,w30,w1,w3,w4,w2,w5],[w13,w67,w0,w1,w3,w7,w2,w5],[w13,w23,w28,w0,w1,w3,w4,w2],[w13,w23,w25,w0,w3,w4,w2,w5],[w13,w23,w0,w1,w3,w4,w2,w9],[w13,w15,w28,w0,w1,w3,w4,w2],[w13,w15,w0,w1,w11,w4,w2,w5],[w13,w15,w0,w1,w3,w4,w2,w9],[w13,w15,w0,w1,w3,w7,w2,w5],[w13,w383,w0,w1,w3,w4,w2,w5],[w13,w384,w0,w1,w3,w4,w2,w5],[w13,w158,w0,w1,w3,w4,w2,w5],[w13,w10,w28,w0,w1,w3,w4,w2],[w13,w10,w0,w1,w3,w4,w2,w9],[w13,w28,w0,w26,w1,w3,w4,w2],[w13,w28,w0,w1,w14,w3,w4,w2],[w13,w28,w0,w1,w11,w4,w2],[w13,w28,w0,w1,w3,w7,w2],[w13,w402,w0,w1,w3,w4,w2],[w13,w25,w0,w26,w3,w4,w2,w5],[w13,w25,w0,w1,w11,w4,w2,w5],[w13,w196,w0,w1,w3,w4,w2,w5],[w13,w87,w0,w1,w3,w4,w2,w5],[w13,w264,w1,w14,w3,w4,w2,w5],[w13,w0,w30,w1,w3,w7,w2,w5],[w13,w0,w18,w1,w3,w2,w5],[w13,w0,w136,w1,w3,w4,w2,w5],[w13,w0,w137,w1,w3,w7,w2,w5],[w13,w0,w26,w1,w3,w4,w2,w9],[w13,w0,w139,w1,w3,w7,w2,w5],[w13,w0,w1,w272,w3,w7,w2,w5],[w13,w0,w1,w40,w3,w4,w5],[w13,w0,w1,w69,w3,w4,w2,w5],[w13,w0,w1,w488,w3,w4,w2,w5],[w13,w0,w1,w14,w3,w4,w2,w9],[w13,w0,w1,w14,w3,w7,w2,w5],[w13,w0,w1,w11,w4,w2,w9],[w13,w0,w1,w11,w7,w2,w5],[w13,w0,w1,w3,w90,w2,w5],[w13,w0,w1,w3,w144,w2,w5],[w13,w0,w1,w3,w12,w2,w5],[w13,w0,w1,w3,w70,w2,w5],[w13,w0,w1,w3,w531,w2,w5],[w13,w0,w1,w3,w7,w2,w9],[w13,w30,w1,w14,w3,w4,w2,w5],[w116,w15,w0,w1,w3,w4,w2,w5],[w116,w28,w0,w1,w3,w4,w2],[w116,w0,w1,w14,w3,w4,w2,w5],[w116,w0,w1,w3,w7,w2,w5],[w182,w28,w0,w1,w3,w4,w2],[w182,w0,w1,w3,w7,w2,w5],[w183,w0,w1,w3,w4,w2,w43,w5],[w184,w0,w1,w3,w4,w27,w2,w5],[w82,w159,w10,w0,w1,w3,w4,w5],[w226,w0,w1,w3,w4,w27,w2,w5],[w315,w0,w1,w3,w4,w39,w2,w5],[w227,w23,w0,w3,w4,w2,w5],[w185,w10,w0,w1,w3,w7,w5],[w185,w0,w1,w3,w7,w2,w5,w9],[w84,w15,w0,w1,w3,w7,w2,w5],[w84,w0,w1,w40,w3,w4,w5],[w84,w0,w1,w3,w4,w2,w55],[w317,w0,w1,w3,w4,w2,w55],[w76,w31,w0,w1,w3,w4,w2,w9],[w76,w121,w0,w1,w3,w4,w2,w5],[w76,w10,w0,w1,w3,w4,w5,w9],[w76,w0,w77,w1,w3,w4,w2,w9],[w76,w0,w78,w1,w3,w4,w2,w5],[w76,w0,w1,w3,w7,w2,w5,w9],[w319,w0,w1,w3,w4,w2,w9],[w231,w0,w1,w3,w12,w2,w5],[w44,w238,w0,w1,w3,w2,w5],[w44,w6,w10,w0,w1,w2,w5],[w44,w6,w0,w1,w2,w5],[w44,w10,w28,w0,w1,w3,w2,w5],[w44,w10,w0,w1,w11,w2,w5],[w44,w10,w0,w1,w3,w12,w5],[w44,w10,w0,w1,w3,w100,w2],[w44,w10,w0,w1,w3,w100,w2,w5],[w44,w10,w0,w1,w3,w2,w5,w104],[w44,w10,w0,w1,w3,w2,w5,w9],[w44,w10,w0,w1,w3,w2,w104],[w44,w10,w18,w1,w3,w2,w5],[w44,w0,w1,w3,w287,w2,w5],[w44,w0,w1,w3,w2,w5,w45],[w44,w0,w1,w3,w2,w5,w9],[w322,w133,w0,w1,w3,w2,w5],[w149,w0,w1,w3,w7,w2,w5],[w324,w192,w0,w1,w3,w2,w5],[w325,w107,w0,w1,w3,w2,w5],[w74,w29,w0,w1,w3,w2,w5],[w150,w0,w1,w3,w12,w2,w5],[w327,w134,w0,w1,w3,w2,w5],[w131,w0,w1,w40,w3,w2,w5],[w131,w0,w1,w40,w3,w5],[w331,w10,w0,w1,w3,w2,w5],[w334,w0,w1,w3,w209,w2,w5],[w335,w10,w0,w1,w3,w2,w5],[w336,w0,w1,w3,w62,w2,w5],[w235,w0,w1,w3,w101,w2,w5],[w117,w0,w1,w3,w27,w2,w5],[w8,w6,w33,w0,w1,w2,w5],[w8,w6,w15,w0,w1,w2,w5],[w8,w6,w25,w0,w1,w2,w5],[w8,w6,w48,w0,w1,w2,w5],[w8,w6,w75,w0,w1,w2,w5],[w8,w6,w0,w18,w1,w2,w5],[w8,w6,w0,w53,w1,w2,w5],[w8,w6,w0,w57,w1,w2,w5],[w8,w6,w0,w110,w1,w2,w5],[w8,w6,w0,w1,w34,w2,w5],[w8,w6,w0,w1,w111,w2,w5],[w8,w6,w0,w1,w14,w2,w5],[w8,w6,w0,w1,w2,w5,w148],[w8,w6,w0,w1,w2,w5,w9],[w8,w6,w0,w1,w2,w5,w73],[w8,w31,w0,w1,w3,w2,w9],[w8,w63,w0,w3,w2,w5],[w8,w94,w0,w3,w2,w5],[w8,w105,w0,w1,w3,w2,w5],[w8,w15,w0,w1,w3,w19,w2,w5],[w8,w10,w28,w0,w1,w3,w2,w5],[w8,w10,w75,w1,w3,w2,w5],[w8,w10,w0,w1,w3,w114,w2,w5],[w8,w10,w0,w1,w3,w2,w5,w148],[w8,w10,w0,w1,w3,w2,w5,w9],[w8,w10,w18,w1,w3,w2,w5],[w8,w133,w0,w1,w3,w2,w5],[w8,w28,w0,w1,w11,w2,w5],[w8,w107,w0,w1,w3,w2,w5],[w8,w134,w0,w1,w3,w2,w5],[w8,w25,w0,w1,w3,w19,w2,w5],[w8,w95,w0,w3,w2,w5],[w8,w96,w0,w1,w3,w2,w5],[w8,w165,w0,w1,w11,w2,w5],[w8,w0,w30,w1,w3,w2,w5],[w8,w0,w53,w1,w3,w2,w5],[w8,w0,w109,w1,w3,w2,w5],[w8,w0,w68,w3,w2,w5],[w8,w0,w125,w1,w3,w2,w5],[w8,w0,w1,w40,w3,w2,w5],[w8,w0,w1,w40,w3,w5],[w8,w0,w1,w278,w3,w2],[w8,w0,w1,w11,w2,w5,w9],[w8,w0,w1,w89,w3,w2,w5],[w8,w0,w1,w3,w209,w2,w5],[w8,w0,w1,w3,w170,w2,w5],[w8,w0,w1,w3,w296,w2,w5],[w8,w0,w1,w3,w296,w2,w5,w9],[w8,w0,w1,w3,w146,w2,w5],[w8,w0,w1,w3,w19,w2,w9],[w8,w0,w1,w3,w62,w2,w5],[w8,w0,w1,w3,w101,w2,w5],[w8,w0,w1,w3,w39,w2,w5],[w8,w0,w1,w3,w39,w2,w5,w9],[w8,w0,w1,w3,w102,w2,w5],[w8,w0,w1,w3,w27,w2,w5],[w8,w0,w1,w3,w2,w43,w5],[w8,w0,w1,w3,w2,w5,w55],[w8,w0,w1,w3,w2,w5,w80],[w8,w0,w1,w3,w2,w5,w45],[w8,w0,w1,w3,w2,w5,w92],[w8,w0,w1,w3,w2,w5,w564],[w8,w0,w1,w3,w2,w5,w130],[w8,w0,w1,w3,w2,w5,w181],[w8,w0,w1,w3,w2,w5,w72],[w8,w0,w1,w3,w2,w55],[w8,w0,w1,w3,w2,w9,w35],[w8,w0,w1,w143,w2,w5],[w8,w0,w1,w112,w2,w5],[w8,w0,w1,w291,w2,w5],[w8,w0,w1,w176,w2,w5],[w186,w0,w1,w3,w2,w5],[w236,w0,w1,w3,w2,w5],[w237,w0,w1,w3,w2,w5,w9],[w52,w0,w1,w3,w2,w5,w9],[w340,w10,w0,w1,w3,w2,w5],[w187,w10,w0,w1,w3,w2,w5],[w187,w0,w1,w3,w2,w17,w5],[w343,w0,w1,w3,w2,w5],[w65,w0,w1,w3,w12,w2,w5],[w119,w0,w1,w40,w4,w2,w5],[w119,w0,w1,w40,w4,w5],[w344,w10,w0,w1,w4,w2,w5],[w345,w0,w1,w3,w12,w2,w5],[w6,w33,w0,w57,w4,w2,w5],[w6,w33,w0,w26,w4,w2,w5],[w6,w132,w0,w1,w4,w2,w5],[w6,w67,w0,w1,w7,w2,w5],[w6,w23,w25,w0,w4,w2,w5],[w6,w23,w0,w53,w1,w4,w2,w5],[w6,w23,w0,w57,w4,w2,w5],[w6,w23,w0,w1,w4,w2,w5,w9],[w6,w23,w0,w1,w7,w2,w5],[w6,w121,w0,w1,w4,w2,w5,w9],[w6,w379,w0,w1,w4,w2,w5],[w6,w123,w0,w1,w4,w2,w5],[w6,w15,w10,w0,w1,w4,w2,w5],[w6,w15,w0,w1,w4,w2,w5,w9],[w6,w15,w0,w1,w7,w2,w5],[w6,w158,w0,w1,w4,w2,w5],[w6,w386,w0,w1,w4,w2,w5],[w6,w387,w0,w1,w4,w2,w5],[w6,w389,w0,w1,w4,w2,w5],[w6,w10,w48,w1,w4,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 332) (nx := stop_x_6) (decHints stop_P 6511 [0x3390e7931e9392c3,0x94c9881df490e594,0x1df7b35fdb41f1e,0xb40c0bb2f474473,0x75e411f411447447,0x73370b220b7b4722,0xb438832e411f1144,0xb441144377398847,0x44abcb0202200e4a,0x14661b1b0e1df141,0x102df042df5e141e,0x2200294f4ab49b4,0x43773833898847b4,0xab107bcc7e4ab114,0x72733702207cab3b,0x441eab4411abab27,0x2b17711061dfbb11,0xb11551db18b0e131,0xb1e12b2bed12b112,0xe17711161dfbb112,0xe51171b4f1db18b0,0x4f12b111c146f110,0xfb4f12b2b0e1b4fb,0x44491df9413883b4,0xe43340e743949c1,0xbbdb74499491e44c,0x2b2b377dbbb261df,0xb45542b2b1dbed13,0xe2bdb2b2bdbed2b8,0x42b2b8b2b2bed8b1,0x4ab90fdb2b4ab411,0x911b1b41fdb2b945,0x1681df92b91b1b19,0xb1b2b990e1b84c88,0xe91e2bed2b4c8891,0x2b9ab973f931e2b1,0x1f2b2b92b2b1e91e,0xb2b199132b2b3db4,0x19091dfdb90e7992,0x2b92b2b91e2b9ab1,0xba0bdb22f2b2b92b,0xd20b70b9b70b0ba0,0xdf73f0b0b2420b24,0xc0bf02df40b0b012,0x1fdb5b1e0b4d1ea0,0xb70b0b10ba10b0b4,0x2dfc12df0b0b70b9,0x110ba12df40b0b72,0xe0b93f1ea220c0b4,0x7c400b0b22fdb5b1,0x448440220e044faf,0xe47c7c4ab1124428,0x3110c26003bcb112,0xe79381881991392c,0x881e91e845543390,0xb40c0b146c1ed8b,0xc522df45b1e47447,0x445b4e46c6c46c46,0x5b6c733702200220,0xabab5b6c445b6c0e,0x32b2b35bab5b5b44,0x1ab72b98b8b91331,0xd2bbc70e2b1e7ab1,0xe80df0e72b7bc2b0,0xb16c61d765b1122b,0x641e70b0c5b0b145,0x5b45b115b446165b,0xe75b0c5b0e6c6677,0x80df65b6c61e7bc0,0xb92f5b116bb05be,0x65b061d766c2b70c,0x6705b6c662b2b0e0,0x66a92f662b2baa00,0x6676ca6c77bc9daa,0xbab662b2be80df1d,0x2f1d6675b77ab0e5,0x1d7e80dfd1f0c0c8,0x5b771d5be80df1d7,0xc0b14b2f17447667,0x43c4114474470b40,0xb15b110e45b12f1e,0xf4542b43c14cf147,0xbaa1e10b47b0b680,0x5b5b3c5b65b662b2,0x147b12b7b551c0e6,0x6a224a49f680f43c,0xbb0e60e40b0ba41e,0x40e605f0e61e4bb4,0x40b0ba4664756564,0xbb1e64bb56557664,0xaa17b7b16550e45b,0x2f13f5a551662b2b,0x80f1c1c66bbbb661,0x3f159f147b151c55,0x47b41b4c454ab1b0,0x1df1b4c4ab147b19,0x7b7b11b1b9884959,0xc1b54c5511b1b991,0x2b1b1b2ba3f1b1bc,0xb9f137734c554c1c,0xbab77ab98b8b91ab,0xf442b2bab2b112b2,0xf07b2b112b442ba3,0x49b03b3b57f5402a,0x3f0e06c720b0b23b,0xb554f3b1e0407b6d,0xb0e03b4b947b43b4,0x7b4b7b004b3b04b4,0x3b4b03b04b024b0,0x7b3c55b6550e040,0x664f0e00e512f61e,0x1cb0e0290df7c44f,0xb6a0dfcc2e1b991e,0xf2b6a0df6a0df551,0x7b0e2b1b1b2b2b34,0xe65b5b2b2b1e011,0x5bc3f2b34f66117c,0xe15510e61b1b0e16,0x54507b1e160e1551,0xbcc4ab147b1101df,0x3b65b3b07b027b01,0x3b094f65b03b7b06,0x111f3c1611d0abab,0xc70b0c0c0babbbba,0x13f1e4115b5b7dc3,0x5b3c3cbbbb660e3c,0xc063b54b003b5b11,0xef0dfb3f3b2e00c0,0x7c402bab02abab02,0xe0640220e044faf,0xc4ab112442844846,0x142df61161e47c7,0x7b63b544fab024b0,0xbf33f1e03b200,0xcc9917b7b133f022,0xf0df23f595510e1b,0xc2b1c2bcccc1e1bf,0x1abdd1df1cc55cc1,0xb77ab73ab798b8b9,0x23f44abab112b2ba,0xb15f40eab2b2b34f,0x200ab7c02b112b4a,0x5b5b27728ebeb802,0x5b44abab5b7c6611,0xb702200ab7c05b11,0x66110e5b775b7ebe,0x5b115b44abab5b7c,0x70b40c0b14fd1df1,0x4fb66110e4774744,0xe415f44fb4c3fe3f,0x7044b0047c05b114,0xc4664110e4774744,0xab7b05b112e45b7,0x775b7ebeb704b4b0,0xb5b7c4665b110e5b,0x7c1d05b115b667b7,0xb10666c6c2b2b0e0,0xf662b2b7c33f00f,0x2fe3fa3f23f667c3,0xb4b00e3b01d111d1,0xb3b661b1b1e01103,0xb4d3c7c4d4c4c553,0x7c0b5f022094f1e7,0x66776733702200ab,0xd7c41f7cb5f11600,0x3b1e11efb7c7c4d4,0x3b3b661b1b0e03b0,0xb01e7bcb0e4b5522,0x770c7337022004b4,0x224b4b221160060c,0x265bcb110cfbfb8b,0x3d3d3ab4374f0c5f,0xa6ceb1440ab1b3b3,0xab4311ceb1dfd5f9,0x90b3d0dfec940423,0x222e0404024ab25f,0xe066000b0b440e05,0xe10e0100e10b0e41,0xb60a171e1711cda0,0x30fab16161dcd92,0x110b1f0b920f014b,0x1ff1dfeb1e101200,0x6e1412211aa11881,0x11012001109b9b3b,0x1aa118811432dfeb,0x11b1b1e13b0e1221,0xeb11012001103b2e,0x211aa118811532df,0x2e1cb3b1e13b0e12,0x53bcc65b91b693b,0xb90df02a8f1f0220,0xb13b5143b145f52c,0xb054b084f6a91b04,0xf5f5024f0b9ec04,0xfab60c80df692b6,0xe11b1e01d11d3,0x66111b1b1160e161,0xb9b70b0b10ba0e1,0xbb1f0b71170c0b7,0xb41e0b9b2ea0b5b,0x70b0b06fdb0bb1f4,0xc40b63f4e4dc4474,0xf0e4110b0b440c0,0x49b449b0e4115b49,0xe499f14a0f14314,0x40e14140e1414711,0x3e7a0f3e7142e141,0xb40d414a2f13e7fb,0x10d190f490f40e7d,0x411490f132f2e1db,0xd3c614140ddb0ddb,0xa0f1431441e1414c,0x41714141144d6f14,0x414142e1414140e1,0xa4a49c1dfa0e410e,0xc1df5c1df44111e4,0xba43c1df4c1df447,0x441771474470b4a0,0x4644a441415b4abf,0xf448af1e4aac1dfa,0x74470b4a0ba43c1d,0x9ba44a1e45b4c7f4,0x148af4c1df3c60e4,0xdf4d49b5b4c7f414,0x462f48af5c1dfbc1,0x130fcde6f614145b,0xdfa462f441414141,0xa48af47c1df44dc1,0x62f0e474470b4a0b,0xa4111e4a44a445b4,0xc1df449c1df3e4a4,0x1ac1df3c44dc1dfb,0x474470b4a0b7714a,0xa41a14aa5b4d7f0e,0xb5e144148b1410e4,0x1d7f14144e144110,0xe161fdc7f62f1abf,0x1179b9b110c110b5,0xa7aacd0ea143e19b,0x5b1a1a30fa9d0ea7,0x32f9da0ba0baa5ba,0x412f5b9b79b75b9d,0x46160e142160e141,0xb4117711410b1e16,0x140e142e16160e12,0x7ab02200ab40f016,0x5b77415b47332b37,0xf5b6e7f3e61ab0e6,0x26f45b0e2bab44bb,0x31321366ab0e645b,0x142e13131410b1e1,0xc31f0e32332e1314,0xab1e30b0ceb0b33b,0xb332b772beb31feb,0xf21fd331f320f2b2,0xf831df11a0f1a31d,0x1f1710c10b11731d,0xd1108f11ab1a2e18,0xdf0e1f7f18f0e11,0x9b70b5b0c0b15bc8,0x447117522df5b75b,0xf31fcbcbdbf38f66,0xb40e5b9b50f28f31,0xd10b11210b445b45,0x1710b10b1e10b0bc,0x22e10b0e14140e14,0x211221125e121221,0x14140e168f411771,0x414341df14118b14,0xa4a2e44e21a4aa11,0x12a1a141a2e12121,0x414158f418b46e21,0xa212117178b48b41,0x1210b0e1a1e1a0f1,0xa2e1ab15b0e1ab18,0xb5e1443132132e1,0x130e131171314411,0x1311717141414113,0xb11cd141e19b142,0x2e1411b0e1317141,0xdf40b240b0ba0e14,0xe0baa4aa40b0bf02,0xb40c40b0b0e47473,0x144cd14214114cb5,0xf144117144110b5e,0x1df4114141e1441d,0x443440e320e3442e,0x342bebf478f4a98f,0xe341e374340b0c0b,0x2b42b40e7440e341,0x1717ccf1bb14488f,0x5cf12c118b8b0d0e,0x18b1e18bed8b1313,0x8f1cf11fbf110e51,0xb7118b0e12b2b11e,0xc38b8b0edbedbb7b,0xe5db4111e8b2c32,0x12bdb71f2b71f4db,0x1717fcf1bb18b18b,0x1f132c118bdbdb0e,0xf11551db1e18bdb7,0xdf1bb2e18b12b12c,0x30e13130e17173e0,0xe1551db18b1e131,0xf17112b2b113cf2b,0x17132c11771711a0,0xb13c11551db18b1e,0xe717bb7bb73c0e12,0x7dcbb7bb7bb70e10,0x441e72c3bb3bb7bb,0xbbb8bc8fdbbb3c3c,0x3cbb2b3553bbb8f8,0xbb7a2fb71df32c2b,0xc32c30e1310e3bb7,0x2c8b8bdb440e32b2,0x7dbed32c1e2b7557,0x33dbdbbb72c70e8b,0x2b8b0e38b38b332c,0x55733eddb2c1ed13,0xb77bb2b2b441e2b7,0xdbb38b38b0e78b78,0x7db0dbb10d177db0,0x7442bbb3c2b35537,0x78b78b78b1e7bb8b,0x8b772c38b3db8bbb,0x35534477db18b1db,0xd8b0d71f2bdb8b2b,0x38b38b2e3bb78b70,0x3371f18b18b71f8b,0xed1e2b75572b2b44,0x8b8bbb78b70d8b0d,0x8b18b18b8b2c38b3,0xed8b2b4554118bdb,0x2b72b0e72b77bb2b,0xb1ed2b2b32b34477,0xb8bdbdb2b180df1b,0x2fc9f775353448bb,0xb1c2bbb7bb72b2b3,0xe2b12b12b32b32b2,0x41c2b8bdb8bdbed1,0x1f1151c545d8f36f,0xe2bbb78b72b2b0d7,0x71f18b12b32b38b0,0xcf8b40e2b8b2b2b,0xbc91df8b2b58b545,0xf62b6a6115b5b665,0x7b772b9d664bf6f8,0xa0baa0baa0b3e27b,0xa0baa0b0e2aa0b8b,0xe8b9ea04fe28a1df,0xbb3cbb3c1e8bb8f2,0xe21e3a0ca5caa1e2,0x5ca1e300fe21e2b0,0xe2b5e38b31e2b9ba,0x4a160b660ba26261,0x5526673370b550b1,0xb5c0e61e40b0b6a2,0x51154563c6a0b260,0x42e14a0f14117174,0x2fdbb670e1451511,0xfbb6749b66cf141,0x45611e6f6a121468,0xa4a4114171747545,0xe457557bb4bb4e4,0x161644a45a54aa5b,0x155164160e142121,0x60e133117711210b,0xbb716140e142e155,0xe2b3c60f3c3c2b7,0x2b60f7db2b8b2b1c,0x2b160f60f1145547,0xb60f2b2b4bf2b2b1,0xfbb7bb731f77b2b2,0xf60f9af60fb6f31,0x5410e30b220b1e36,0x360f2b2b33177645,0xb1121211717360f,0xe13171550b15511,0xf143c0e10b0e1416,0xba5e0b67cf61b51d,0xb9ea02fe0b9bf6e0,0x1edbc8fdbbbbbdbd,0x43c42626bb3cbb3c,0x370b220b547b5664,0x1660e47b65516673,0xe13c17171e1df1bb,0xdb18b0e12b3c12b0,0x1551771139f60f11,0xf12b112b1160f2b1,0x7b63cb2f3c3c2b60,0xb4cf49f447b3cbb6,0x70b220b7b7b449b9,0xf7b7b65516556733,0x2c3bb7bb763f3e1d,0x10b220b4431311e3,0x62b2b67557355351,0x5b4e1df2b332c32c,0xb220b663e35b75b7,0x39d616645540e310,0xb2e36e0ba0b0b63,0xe2b1ea1e35e0b0e3,0x2b5e3db35e0b1e31,0x417b14e245c1e2b3,0x273343774522547b,0x2121166442265562,0x51e1515121221211,0xe133117712112251,0xfbf14118b1414160,0x1213e21a4aa11414,0x2e12121a4a2e40e2,0x8b46e2112a1a141a,0x8b48b414141a8f41,0x21e2b1e61e211ea1,0x2b12b1616121210e,0xb6112e62116e21e1,0x9d5e1df2b2b118b2,0x2b12b1bb7bb72b2b,0x8bdb8bdb4bf4bf0e,0x1c9d79d79d9d2b2b,0x3232343c1154541c,0xb20b6f8f417b1643,0x655463350e355420,0x31311664662e340e,0xb115151e1321211,0x130e135151514211,0x34344bf141416113,0xf70df75751133232,0x115354520b20b344,0xb2ea642b63342e34,0xea6161a5bbbabbab,0xb3737aa20b20b5b0,0xb61a625525b9dbbb,0x42df0ea75babbbb5,0x7232dfa12b2b1ea5,0x7b662b2baa1e6a7a,0x737a620b20b6a66a,0xa1e6455462b2b9d3,0xb665b6e1df05f661,0x2b1c62ba0e6115b5,0x7270b70ba55111c6,0xaa41a10b0b40b242,0xb4437370b0b5656,0x11717114ad52250b,0x1e1515144cd14212,0x46f143117142110b,0x747e1df4154151e1,0xb20b41c656544272,0xa544d8f1e4373720,0x1c80f51636f41c51,0x545c415c13e245c4,0x20cf1e437370e252,0x48e1df4bd50b0b52,0x1434433232321e34,0xb342b09f47d4119f,0x1e34335354520b20,0x7d2b4540e7450e34,0x7665b5b49e1df0e4,0x20b20b1e6445b75b,0x5165545437372b1c,0x1a1a1a7a71ea22aa,0x71e8b1cf8b5e2616,0x115454180f1ad373,0x7670c70c0c220c5c,0xe25c15c15c5c6cb6,0x7378b8b01f8b5250,0x14d112250b50b443,0xe1616117176cf80f,0x79b9b112110b5150,0xb0ba145150e1311,0xb6160e10b70b74d,0x7dbdb2cfdb20b20e,0xa11545480f7cf373,0x15b1a1a6a6aa4d0e,0xc20b20baa5b6167a,0x63c5b37375b9d3c3,0x1167671c0ea11565,0x1c1c20b20baa6565,0x115450e437379b9b,0x5b0eabba5babb0ea,0xbb20b20ba0baa5ba,0xb5b37375b9dbbbb2,0x624d0b0b0ea5252b,0xdb25250b0ba1a162,0x52524437379b9bbd,0x21ea1e211ea10b0b,0x2e1a1a121211ea0e,0x18b8b2e2112e2a1a,0x80f1ad1e8be8f8b1,0x9d662b5b9dae1df1,0x2b12b1669d0e2b9d,0xb79d72b9d2ba2b9d,0x177a2b09f2c2c662,0xb0e21e31e211ea17,0x2b2e1313121211e2,0x8b32e2112e2322b1,0xc5b5b12b12b3e311,0xe60e21e31e20e5b5,0x69b7b7b9b1e31e21,0xa11e65e38b39e21e,0x10e6a664e31ea11e,0x3661a62e13131a1a,0x31129f31e6a11a1e,0x2e7de1df7716163e,0xdb1e66e30e7df1df,0xb7b7b9b1e3db0d0d,0x69b7b7b9b1e31e69,0x7a7a11e65e38b31e,0xa1a11ea2a1126ea1,0xea113ea1a2e1a1a1,0xdf02f11161dfb4f2,0x15b5b80f80f5b061,0xe0b29e0ba0b0b13c,0xbdb9e0b9ea5e0b20,0xdb5b261dfdbbbbbd,0xa6aa5b3cbb5b5bdb,0xaa5ba5b1a1a7a76a,0xf75b9d1c1ca0ba0b,0x5ab5ab1c5b81f781,0xa5b1a1272766aa11,0x8c1c8c20b20baa5b,0xb5ab1c5b8c88c85b,0x2e1a21a11717115a,0x1ab171a10b114a1a,0x470e1a2e13b15b0e,0xaab4aa41ea343737,0xb3b6aa73370baa0b,0xc2eaabab1eaaba63,0xaab0ea3dc3737a7d,0xb5ca0ba0ba0baaab,0x3d373763f73d63f8,0xea11e7163b3b6aa3,0x1a11e2b231122e31,0x32b12b2e1731331a,0xe311731e2ba11a1e,0xb7710ba112b12b3,0xd0b4110b40b9b0b7,0x770b7aa227a5b0b0,0x80e79b9b79b70b9b,0x1881187e18188184,0x1b0e168f41133181,0x14a8f14118b14141,0x8461df2e814eb114,0x81818bf48bf2e40e,0xc19c18b419c8b2e1,0x158f418b46e81189,0x4b81138b48b41414,0xc112211214b1e14,0xe141e19b11b0e10c,0xc0b146c1e19b14b1,0xc5b450f43e740b40,0x74740d9b746c3376,0x8b8899383887740e,0xe89898ebf1f888b,0x1df4c8e71df40e83,0x88999cf8b2e988f7,0xe8119a1df12ced8b,0xe10e51440e191e10,0x1e81ebeb3e1898b6,0x12ceb2ceb0e81e8b,0x80e58837731e8133,0x2c8beb1beb2c1b0e,0xcdb8b8b3db32c8b8,0x118b797713310e7b,0x8bdb8b2b8bdb2bab,0xf7bc7bc8bab0e797,0x888b0e181812c865,0x82c32c1e155443e1,0x842c830e8dcf982c,0x8382c89842c88448,0x80e4ab44ab1184c4,0x1df84c81b4c44585,0xab8b737354869f08,0xab778b0e18b8c199,0x4112b8b191df2b99,0x7b1df4419198bab4,0xb92c4c84c91b4c1b,0xe7931e9ec2c992cd,0x91b94c1b85583390,0x90e483832c2cdb2e,0x11b44c1b44377311,0xdb8b11458553e491,0x898981b1b4c201df,0x1193773112e938c3,0x8b991912b98c2bab,0x99448383db79fdb9,0x1b45543773115885,0x98c1e41e9111b94c,0x8e82c2c912c3dbac,0xc4c1b455437731eb,0x3f8c8b8c0e8eb1b4,0xe982c871f8b88b5,0x837730e18810e92c,0xb0e9111b94c1b855,0xec2c99dbb80df11d,0x83773188918811e9,0xcebeb1b4c2c1b855,0x40e132c2c8cec8c8,0x141411515147e141,0x1190f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w6,w10,w0,w53,w1,w4,w2,w5],[w6,w10,w0,w57,w1,w4,w2,w5],[w6,w10,w0,w26,w1,w4,w5],[w6,w10,w0,w1,w111,w4,w2,w5],[w6,w10,w0,w1,w14,w4,w2,w5],[w6,w10,w0,w1,w4,w2,w5,w9],[w6,w10,w0,w1,w4,w2,w5,w73],[w6,w10,w0,w1,w7,w2,w5],[w6,w10,w53,w1,w4,w2,w5],[w6,w160,w0,w1,w4,w2,w5],[w6,w134,w0,w1,w4,w2,w5],[w6,w25,w0,w57,w4,w2,w5],[w6,w25,w0,w26,w4,w2,w5],[w6,w25,w0,w111,w4,w2,w5],[w6,w87,w0,w1,w4,w2,w5],[w6,w257,w0,w1,w4,w2,w5],[w6,w258,w0,w1,w4,w2,w5],[w6,w16,w53,w1,w4,w2,w5],[w6,w0,w199,w1,w4,w2,w5],[w6,w0,w30,w1,w4,w2,w5],[w6,w0,w18,w1,w3,w2,w5],[w6,w0,w18,w1,w2,w5],[w6,w0,w53,w1,w7,w2,w5],[w6,w0,w269,w1,w4,w2,w5],[w6,w0,w136,w1,w4,w2,w5],[w6,w0,w57,w26,w4,w2,w5],[w6,w0,w57,w1,w7,w2,w5],[w6,w0,w57,w1,w174,w2,w5],[w6,w0,w137,w1,w7,w2,w5],[w6,w0,w26,w1,w4,w2,w5,w9],[w6,w0,w26,w1,w4,w2,w5,w72],[w6,w0,w26,w1,w7,w2,w5],[w6,w0,w26,w111,w4,w2,w5],[w6,w0,w139,w1,w4,w2,w5],[w6,w0,w271,w1,w4,w2,w5],[w6,w0,w78,w1,w4,w2,w5],[w6,w0,w78,w1,w4,w2,w5,w9],[w6,w0,w1,w111,w7,w2,w5],[w6,w0,w1,w40,w4,w2,w5],[w6,w0,w1,w40,w4,w5],[w6,w0,w1,w478,w4,w2,w5],[w6,w0,w1,w479,w4,w2,w5],[w6,w0,w1,w280,w4,w2,w5],[w6,w0,w1,w69,w4,w2,w5],[w6,w0,w1,w14,w4,w2,w5,w9],[w6,w0,w1,w14,w7,w2,w5],[w6,w0,w1,w491,w7,w2,w5],[w6,w0,w1,w3,w12,w2,w5],[w6,w0,w1,w4,w62,w2,w5],[w6,w0,w1,w4,w101,w2,w5],[w6,w0,w1,w4,w39,w2,w5],[w6,w0,w1,w4,w39,w2,w5,w9],[w6,w0,w1,w4,w102,w2,w5],[w6,w0,w1,w4,w2,w5,w55],[w6,w0,w1,w4,w2,w5,w80],[w6,w0,w1,w4,w2,w5,w307],[w6,w0,w1,w4,w2,w5,w45],[w6,w0,w1,w4,w2,w5,w92],[w6,w0,w1,w4,w2,w5,w130],[w6,w0,w1,w4,w2,w5,w72],[w6,w0,w1,w4,w2,w55],[w6,w0,w1,w4,w2,w180],[w6,w0,w1,w294,w2,w5],[w6,w0,w1,w99,w2,w5],[w6,w0,w1,w90,w2,w5],[w6,w0,w1,w144,w2,w5],[w6,w0,w1,w212,w2,w5],[w6,w0,w1,w12,w7,w2,w5],[w6,w0,w1,w12,w2,w5],[w6,w0,w1,w70,w2,w5],[w6,w0,w1,w7,w2,w5,w9],[w6,w0,w1,w7,w2,w5,w73],[w6,w0,w1,w174,w2,w5],[w155,w15,w0,w1,w4,w2,w5],[w155,w0,w1,w14,w4,w2,w5],[w155,w0,w1,w7,w2,w5],[w240,w0,w1,w7,w2,w5],[w31,w15,w0,w1,w3,w4,w2,w32],[w31,w10,w0,w1,w3,w4,w2,w9],[w31,w29,w0,w1,w3,w4,w2],[w31,w25,w0,w1,w3,w4,w2,w32],[w31,w0,w18,w1,w3,w2,w5],[w31,w0,w58,w3,w4,w2,w5],[w31,w0,w1,w3,w4,w39,w2,w9],[w31,w0,w1,w3,w4,w2,w17,w9],[w31,w0,w1,w3,w4,w2,w179],[w31,w0,w1,w3,w4,w2,w45],[w31,w0,w1,w3,w4,w2,w92],[w31,w0,w1,w3,w4,w2,w130],[w31,w0,w1,w3,w4,w2,w72],[w31,w0,w1,w3,w12,w2,w5],[w31,w0,w1,w3,w7,w2,w17,w5],[w31,w0,w1,w3,w7,w2,w9],[w31,w0,w1,w3,w7,w2,w32],[w347,w0,w1,w3,w4,w2,w179],[w86,w33,w0,w1,w4,w2,w5],[w86,w15,w0,w1,w4,w2,w5],[w86,w25,w0,w1,w4,w2,w5],[w86,w0,w1,w14,w4,w2,w5],[w86,w0,w1,w7,w2,w5],[w349,w0,w1,w3,w4,w2,w5],[w350,w0,w1,w3,w4,w2,w5],[w188,w87,w0,w3,w4,w2,w5],[w188,w0,w1,w3,w4,w2,w5,w45],[w352,w0,w1,w3,w4,w2,w5],[w353,w29,w0,w1,w3,w4,w2,w5],[w33,w0,w26,w3,w4,w19,w2,w5],[w33,w0,w1,w98,w4,w2,w5],[w33,w30,w1,w3,w4,w2,w5],[w33,w88,w1,w3,w4,w2,w5],[w359,w0,w30,w1,w3,w4,w2,w5],[w360,w0,w1,w3,w4,w2,w5],[w361,w0,w1,w40,w3,w4,w5],[w362,w0,w1,w3,w4,w2,w5],[w63,w0,w18,w3,w2,w5],[w241,w0,w1,w3,w2,w5],[w132,w0,w1,w4,w2,w5],[w94,w10,w0,w3,w4,w2,w5],[w94,w0,w3,w4,w2,w17,w5],[w94,w0,w3,w7,w2,w5],[w368,w0,w1,w3,w12,w2,w5],[w67,w0,w1,w3,w12,w2,w5],[w67,w0,w1,w3,w71,w2,w5],[w67,w0,w1,w3,w7,w2,w5,w32],[w23,w25,w0,w3,w4,w19,w2,w5],[w23,w252,w0,w3,w4,w2,w5],[w23,w87,w0,w3,w4,w2,w5],[w23,w0,w30,w1,w3,w4,w2,w5],[w23,w0,w139,w3,w4,w2,w5],[w23,w0,w78,w3,w4,w2,w5],[w23,w0,w78,w3,w4,w2,w5,w9],[w23,w0,w1,w3,w4,w19,w2,w9],[w23,w0,w1,w3,w4,w2,w43,w5],[w23,w0,w1,w3,w4,w2,w5,w45],[w23,w0,w1,w3,w12,w2,w5],[w369,w0,w1,w3,w4,w2,w5],[w189,w0,w1,w3,w4,w2,w5],[w189,w0,w1,w3,w4,w2,w5,w9],[w105,w0,w1,w11,w4,w2,w5],[w105,w0,w1,w3,w4,w2,w9],[w105,w0,w1,w3,w7,w2,w5],[w243,w0,w1,w3,w4,w2,w43,w5],[w120,w28,w0,w3,w4,w2,w5],[w120,w0,w3,w4,w2,w5,w9],[w120,w0,w3,w7,w2,w5],[w370,w0,w1,w3,w4,w2,w5],[w106,w0,w58,w3,w4,w2,w5],[w106,w0,w1,w3,w12,w2,w5],[w121,w0,w26,w3,w4,w2,w5,w9],[w121,w0,w1,w3,w4,w19,w2,w9],[w121,w0,w1,w3,w4,w39,w2,w5],[w372,w0,w58,w3,w4,w2,w5],[w122,w0,w1,w3,w4,w2,w5],[w122,w0,w1,w3,w4,w2,w5,w9],[w374,w0,w1,w3,w4,w2,w5],[w245,w0,w68,w3,w4,w2,w5],[w245,w0,w1,w3,w4,w2,w5],[w377,w0,w1,w3,w4,w2,w5],[w123,w0,w135,w1,w3,w4,w2,w5],[w123,w0,w1,w3,w4,w2,w5,w45],[w123,w0,w141,w3,w4,w2,w5],[w380,w0,w88,w1,w3,w4,w2,w5],[w381,w0,w1,w3,w4,w2,w5],[w382,w29,w0,w1,w3,w4,w2,w5],[w15,w10,w28,w1,w3,w4,w2,w5],[w15,w29,w0,w1,w3,w4,w2,w5],[w15,w29,w1,w3,w4,w2,w5],[w15,w96,w0,w1,w3,w4,w2,w5],[w15,w0,w30,w1,w3,w4,w2,w5],[w15,w0,w88,w1,w3,w4,w2,w5],[w15,w0,w1,w11,w4,w19,w2,w5],[w15,w0,w1,w89,w3,w4,w2,w5],[w15,w0,w1,w3,w4,w19,w2,w9],[w15,w0,w1,w3,w4,w39,w2,w5],[w15,w0,w1,w3,w4,w27,w2,w5],[w15,w0,w1,w3,w4,w2,w43,w5],[w15,w0,w1,w3,w4,w2,w5,w45],[w15,w0,w1,w3,w4,w2,w35,w32],[w15,w0,w1,w3,w12,w2,w5],[w15,w0,w1,w3,w7,w19,w2,w5],[w15,w0,w1,w3,w7,w2,w5,w32],[w15,w0,w1,w98,w4,w2,w5],[w158,w0,w1,w3,w4,w19,w2,w5],[w390,w0,w1,w3,w4,w2,w5],[w391,w133,w0,w1,w4,w2,w5],[w247,w0,w1,w3,w2,w5],[w393,w0,w1,w3,w2,w5],[w248,w0,w18,w1,w3,w2,w5],[w159,w87,w0,w1,w3,w4,w2,w5],[w159,w0,w1,w3,w4,w2,w45],[w397,w0,w1,w3,w4,w2,w5],[w398,w0,w1,w3,w4,w2,w5],[w399,w0,w1,w3,w4,w2,w5],[w10,w28,w0,w1,w11,w4,w2,w5],[w10,w160,w1,w3,w4,w2,w5],[w10,w107,w0,w1,w3,w4,w2,w5],[w10,w96,w0,w1,w3,w4,w5],[w10,w0,w30,w1,w3,w4,w2,w5],[w10,w0,w135,w26,w1,w3,w4,w5],[w10,w0,w18,w1,w3,w2,w5],[w10,w0,w53,w1,w3,w4,w2,w5],[w10,w0,w109,w1,w3,w4,w2,w5],[w10,w0,w68,w3,w4,w2,w5],[w10,w0,w451,w3,w4,w2,w5],[w10,w0,w26,w1,w3,w4,w5,w45],[w10,w0,w26,w141,w3,w4,w5],[w10,w0,w125,w1,w3,w4,w5],[w10,w0,w1,w11,w4,w19,w5],[w10,w0,w1,w11,w4,w2,w5,w9],[w10,w0,w1,w11,w7,w2,w5],[w10,w0,w1,w3,w4,w19,w2,w9],[w10,w0,w1,w3,w4,w39,w5],[w10,w0,w1,w3,w4,w39,w5,w9],[w10,w0,w1,w3,w4,w102,w5],[w10,w0,w1,w3,w4,w27,w5],[w10,w0,w1,w3,w4,w2,w43,w5],[w10,w0,w1,w3,w4,w2,w5,w560],[w10,w0,w1,w3,w4,w2,w5,w80],[w10,w0,w1,w3,w4,w2,w5,w562],[w10,w0,w1,w3,w4,w2,w5,w563],[w10,w0,w1,w3,w4,w2,w5,w72],[w10,w0,w1,w3,w4,w2,w9,w35],[w10,w0,w1,w3,w99,w2,w5],[w10,w0,w1,w3,w517,w2,w5],[w10,w0,w1,w3,w12,w7,w5],[w10,w0,w1,w3,w12,w2,w5],[w10,w0,w1,w3,w12,w5],[w10,w0,w1,w3,w71,w7,w2,w5],[w10,w0,w1,w3,w533,w2,w5],[w10,w0,w1,w112,w4,w2,w5],[w10,w0,w1,w501,w4,w2,w5],[w10,w0,w467,w3,w4,w2,w5],[w10,w30,w1,w3,w4,w2,w5],[w10,w18,w1,w3,w2,w5],[w10,w53,w1,w3,w4,w2,w5],[w10,w136,w1,w3,w4,w2,w5],[w10,w1,w69,w3,w4,w2,w5],[w10,w1,w168,w3,w4,w2,w5],[w10,w1,w14,w3,w4,w2,w5,w9],[w10,w1,w3,w4,w2,w43,w5],[w400,w0,w1,w3,w4,w2,w5],[w133,w0,w1,w11,w4,w2,w5],[w249,w28,w1,w3,w4,w2,w5],[w192,w0,w1,w3,w7,w2,w5],[w28,w0,w18,w1,w3,w2,w5],[w28,w0,w58,w3,w4,w2,w5],[w28,w0,w1,w11,w7,w2,w5],[w28,w0,w1,w3,w4,w62,w2],[w28,w0,w1,w3,w4,w2,w220],[w28,w0,w1,w3,w4,w2,w80],[w28,w0,w1,w3,w4,w2,w45],[w28,w0,w1,w3,w12,w2,w5],[w28,w1,w69,w3,w4,w2,w5],[w28,w1,w14,w3,w4,w2,w17,w5],[w401,w0,w1,w3,w4,w2,w5],[w250,w0,w1,w3,w4,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 332) (nx := stop_x_6) (decHints stop_P 6887 [0xeb44aba2f38531e1,0x398141892c83bc54,0x3e48890f4544abdb,0x14144188110e8155,0x814ec81e45549114,0x58541190f5440d31,0x2f2b3bf543bf0d8b,0xd2b5490f5451b113,0x135490f89f118140,0x3118b190e191ab71,0x411ab12b0e177113,0x3131199f1ab191e1,0x355342c1e42c40e1,0x90f442c45eb54e45,0x14e84c4c2c32c344,0x88194c1b45543773,0xc4c89f8c8b8b8c8b,0x10e4811371f8b884,0x1771133115541551,0xdf14142e1411b0e,0xb8b88993939311df,0x390e3988ebf0f888,0xecfdb5e94c443399,0x8ec12cdbbc65f899,0xe51441e10e51e18,0x9330e189db3e1911,0xc44338beb38eb2e8,0x8ec8b88bebeb8eb4,0x51199ec138171f8b,0x1551331177114115,0x81e19ab1e11b14c1,0xf0f99dbeb9eb18eb,0x85583773991331eb,0xcf99db1e91b94c1b,0x992ceb991e1dbbcd,0x377398891331eb2c,0xebeb1beb2c1b8558,0xc1e4940e13131e2c,0xf0e455eb3e4eb442,0xa0dfed7e932c3920,0x931b181b94c987fe,0xf1b88145543390e7,0x61f937b344edea0d,0xb9f459f591df447b,0x77398897b7b0e43c,0x7b7b1b5511b551b3,0xbabbbba1dc3e1df1,0x2f5b77110b0c0c0,0x1df4471dc1775bdc,0xdc7337dcbb7acf77,0xf13c7dc71711e7dc,0xcedbbbbdc1dcb71d,0x2f3c0e7eddc71fd,0xf1ed1ed10e73cdc,0xed3c1c9f1a0f0e1a,0xbbbbbcfedbb871df,0xedbb3cbb3c3bb113,0x3c3ced71f3ca0f11,0x3bc3930e131313c1,0xbeb33eb20f0e32b9,0x171e398b8b92b2ba,0x48383a2fbc1e2b71,0x55148c4ab1185854,0xe41b44c1b4437739,0x932c3ac471f1e490,0x511448b8c81811e8,0x4c1b455437738558,0x8849ac8b0e841b4c,0x9941142c88448843,0x5580e49430e58494,0x9393390e44c88334,0xe919132b93db0e3,0xe61dfdb90e7991e3,0x2bab9db91e2b7117,0x3939339dbd71df2b,0x72e35e932b932c0e,0xb2bab9331e2b798b,0x17790d930d32c8b2,0xab119790e70e9313,0xbcab990e72b90d2b,0x489d61df44c491b7,0xf9910e9ab73731b4,0x199441199c91691d,0x291df2b8b9ab7791,0x41e8449119ab92b9,0x8442c4ab11eb40e8,0x34485588444c8833,0x773442e919199838,0x97b4485581b551b3,0x181810e932c37b7b,0xc845543773111e91,0xdb0b0df94cdb9894,0x1b11b10e9ec932c3,0x814c8455437733e9,0xbc90df94c69f99db,0x39390e394c9811bd,0xd1e38c18b18beb9,0x8b770d2b2b8bab8b,0x80d181df1e2b7117,0x5151818818118184,0x11331811885153e1,0x118b141411b0e177,0xe814eb11414fbf14,0xe40e818188e71df2,0xb2e181818bf48bf2,0x1189c19c18b419c8,0x141341df418b46e8,0xb8b1e8998b48b414,0xe91918920f2c888,0x583390e7938910e8,0x92c2c8b1b94c1b85,0xf14f99ed20f8381,0x4f92c190dfed6e92,0xe793bc9913839391,0xf1b94c1b45543390,0x94595113e8ed190d,0x837730e841585494,0x982c81e41b44c1b8,0x691dfab94491910e,0x1585955c0df94499,0x94c1b85583773441,0x1b91b89e9f2d2d1b,0x910e938b3920f898,0x119e9f972f8b1e91,0x8b2b8b11937738b9,0x73db33bc0dd9f2b9,0x98b90e313170e373,0xb7ab1e2b7117338b,0x110b40c0b14bc172,0x3719b15b450f43e7,0xe7474779b9b74fb3,0x8344779b79b71710,0x441981df14ab4483,0x451b51b04f681df9,0x9d0df44747373439,0x14811344c58851e4,0x1481141e15150e19,0x1e190f1471711313,0x54ab448383415415,0x341c898441c1b51b,0x514c544d8f1e4737,0x844c4c511b36f44c,0xd41a81df14ab3e84,0xf1e473730e85854b,0x84c844c544c5880c,0xc2c32c34ceb4ceb8,0x81b11b19c14c18b9,0xf73731e8b1cf8b5e,0x84c811545414c1f1,0x8b191df2c32c3448,0xe8471df14c104f4c,0x738b34401f8b5850,0x399885450e474c73,0x1818c4c8c8c2c32c,0x41f71f41f8180e98,0x41cc99545473734c,0x81195152e12c1134,0x50e1717113134411,0xc3ebeb994c4c1451,0x1b11b0e19c9c2c32,0x73732cf41f8980e9,0x344991154544cf0f,0xb51b5119c9c2c32c,0x473731c1c8980e91,0x844994c4c115450e,0x4c141f291df2c82c,0x73bdbd858599a9f1,0x1ebeb14458584473,0xb0e81e8bf71df2e8,0x9c8b181814ceb4ce,0x2e89c14c2e18b8b1,0xe8f8b118b8b2e811,0x1b114c1581df1e8b,0x1e1b97e1b11b1b9c,0xe12b2b19c2b19191,0x98c1191e2b1b11b2,0x3cf2b112b2b8c94c,0x2b114c1781df1e2b,0x911e2b4e71e2b12b,0x2b12b2e137137191,0x56f71e2bab1191e7,0x75e2b12b12b3e711,0x71df2e71e91e2b4e,0x91e71e2bab973f90,0x7481df71e2b8b98b,0x71e81ebeb11e2b5e,0xdfebfa0dfeb0e81e,0x2e13713718181180,0x8b72e8112e89c19c,0xebeb11ab1ab3e711,0x90dfeb4e798b8b91,0x13719191180dfebc,0x1191e79c19c2e137,0x11b81df78b98b98b,0x7e313311ab1ab3e7,0xe133133191911e37,0x2bab1191e72b12b2,0x12b12b3e7118b71e,0x4313177ab7747373,0xc77bc8b98b9abfb7,0x2bab391df2b7711b,0x4bc17bc7bc0e7117,0x744d71df4181df41,0xf1d9f150f450f42e,0xf11fb113413fb179,0x1df450f1d81df199,0x1df50f4114406fc8,0x466f40e750f22fe8,0x48c414eb1141450f,0x919150f450f44e79,0x9c19c2e173713771,0xfb78c98c941141e7,0x2b90e2b14143e711,0xb2b9ce9f2b32b32b,0x991e2b12b19c30f2,0xc2b32fd81df8b98b,0x1ab1aba3f2b7373b,0x10e2b32b390e2b0e,0xdf0e2b92b2b8c18b,0xb78b70d0d2b0de81,0x37337ae392b18b1a,0x99cf99ecf90e32b3,0x2bab92c9171df2e7,0x71e2b8b98b93e31e,0x88932c31e2b5e78b,0x1b9b559398c31199,0x8c9ac1e91911b94c,0xe919188932c3acac,0x9b559398c38c9112,0x313312d2d1b94c1b,0xe391911e373117e,0x98c92b2b12b2b2e1,0x1fbfb1e2b8c1198c,0x33112b12e2bfbfb1,0x211e373113e31e21,0x12e22b12b2e11e21,0x2b0c0c11fb0c2e21,0x60118891df12b12e,0xbcccc4ccc0f63b5b,0xfd883b3bc0fdd3b3,0xc891df991df66f7f,0x7b7bfd3cfda91df3,0x3b65bc0ffd00fc0f,0xe1df18991dfb91df,0x5b0c0ba5bbba15b4,0x9b1e73c115b75b0b,0xc333c3c5bc91df9b,0x5b3c775b73c75b3,0xb0b7b97b0990099,0x7b97b6e97b557bbb,0xfcc67bcc961e7b99,0x63b7b5b61b98c976,0xeb3b3b04b4b00990,0x6993b97b55ebbbaa,0x3b7b7b3b83b8eb96,0xf3b2e43b3b9bcc7b,0x9b889b9bdd3b9be0,0xb3b3b1e0663b3b9b,0xc88eb966993b9cce,0xe43b3b1e07b3bdbb,0x9b9b88eb966993b0,0xb993b0e43b3b0066,0xbc1669b9b889b993,0xb475b0b5b0c0b15b,0xdf45b1fb15b445b9,0x75bbc9bbc3377a02,0x5b9b5b9b1e75b79b,0x976fcaf1130642df,0x60667bf73bc378b,0xe9617f65b62b60e,0x72b966976f662b2b,0xb62b67bf7bf5bbc7,0x91df7bf66ab6ab65,0x9b2b77d1f72be0fa,0x4b00990665b7bf5b,0x5ebbbaaeb3b3b04b,0x9eb91b1b993b97b5,0x1eb17b3b7b7b0e3b,0x2e1ebeb1313aa1df,0x1133110af81f112d,0x113b3b11f9f110e5,0x1bcbc11ec0e11b1b,0x112dec88cc3cc31e,0xb1b9b559b3ec81f3,0xf20fec1ec11b3b3,0xeb13eb1acacbcec2,0x11af81f11ec2e1eb,0xec11b13b11551331,0xcc3cc31e1ecbc1e1,0x20f20f0eec1ec188,0x9b381f81f3bcbc11,0x2d2d1b3b3b1b9b55,0xf11e373117e31331,0xb12b2e10e320f120,0xb11fbbc81f81fbc2,0xbfbfb11fbfb1e2bf,0x220033012b12e2,0x83553277200933eb,0x99eb9eb2e9890e09,0x37b0022009901e7b,0x8008355327720093,0xdf041e7b97b7b2e9,0x224e00b0b4404bd1,0x4a2202df1e140e0,0x3b1200277283382e,0x10c211ac01e41e02,0xe1500f1df44c0df,0x1ef1dfeb113311cb,0x110e51133115b5b1,0x11432df4c11ff1df,0xbcbebeb11ec0e166,0x83f7c8d1df7c3e1c,0x7c7c47c9b61f9b7c,0xe3b7cfaf47c7c44,0xa7f83f83f97f007c,0xfa7f59f97f83f2af,0x62e11b1b1cb0e14c,0xf110110661e10e51,0xe1cbf1f1e10ecbf1,0xb3bcd1df7b03b7c1,0x22003b3b07b283f7,0xb0e07b6277283380,0x7c3c7c007b551067,0x12001107b115e7b,0x118811002dfeb1e1,0xb9bcb6e1412211aa,0x8113311012005509,0x15510221177118,0x1cbf1f1e1610e011,0xea4a1df13feacb2e,0xea20ea21ea7a1df3,0xbbb5a1df0d3a1df2,0xd6a1df3cbcfacfb,0x70b7a1bb3cbb3c3c,0xe2121221ea1e2a21,0xa2e1a1a121211ea0,0x18b8b3e211a2e2a1,0x13c13c1e8bccf8b1,0x1881e8b1e81ebeb1,0x1812ceb2ceb0e818,0x9c2e18b8b19c8b18,0x3e8119a1df2e89c1,0xf1e8b5cf8b118b8b,0x1e4b24b2103f1f1,0x229b83384b9b4b4b,0xb9b4c1b0020ca9ba,0xf4b09b09b9b0e4b1,0x4b4b04b2e9b94b00,0xdf6f0df4b24b24b2,0xb04b4b86f5c4bd32,0x3d961f4b9b4b9b04,0xc5cdc5c33d383898,0x1b000c5ca2a2dc25,0xe01e200e201b4c4c,0x6f4b00e230309e20,0x2b2b02b2b04b4b08,0xcaba1df0c5e392e3,0xc4146c15e2b0ca0,0xb4122df42e0b7447,0xb2e40b40b46c225,0xb043e7140b1cb40b,0xb0e0b110b40b0100,0x77aa220ba0b0c0b5,0x7bc0e70c0b0b00c0,0x5b00b01e7665b5b7,0x220ba0b5b0e0b0c0,0xb70c0b0b05b077aa,0xf5b77bc0e7ea1df5,0x200b1125b3af77bb,0xfa1df476c3afbc7,0x66000b0b94b0e04b,0xbcb04f90e05222e0,0x224e00b0b440e040,0xb3b0202441e10e05,0xe03b3b0e042083f7,0x4b04b000b0e40524,0x522e03b3b000b0b9,0x20e3b0b1bf69f90,0x2df02020cf1df3b0,0x2bf1df01020ab651,0x77474470e145c10b,0x2115b4222df40e0b,0xb4410b10b0e45c2,0x200277223325e00b,0xb0e4000b6e023b3b,0x1200277283385e00,0xb52610b0e41e023b,0x895541491f5f44b3,0x985581b1b3773833,0x1e41b41b1b941b94,0xb4b001b1b1e01b1b,0xb1dfa61b90060e04,0xb770b73375e084f0,0x42b91e0602612000,0x3f1df1cd4f1b660b,0x4b24b274f2ad6fc0,0x7b8c84b7b4b4b04b,0xe4b007b557b2aa28,0xb8c7b7b4b07b0cb0,0x4b24b24b4b04b2e7,0x4b01c0e4b96f5c4b,0x88c8c1c8c7b4b7b0,0xe1ca2a25c1c8c88c,0x216e20220e051c50,0xe24b04b01e20e0,0xa94b4b096f4b0101,0x98b9fb8b118b98ba,0xca0c0ca11fb0c8b,0x80507b4e01fb1fba,0xe025521e02772833,0xa7b7b907b1e07b0,0xb9f1df94b4b04b1e,0x7b554b1e0b994b4,0xb5c10b7b7b903b1e,0x632df9b5b70c5b15,0x5b445bb1f4775b5b,0xb0b4f1df45b1fb1,0xd5b0b5b0b5c5c22,0x5f1b03b000b0b50f,0x249b02f1df1c008,0xb907b2e023b41c05,0x4b1e0b1e9af1df97,0x997b9007b2e07b55,0xb1df85e07b7b0b7b,0x255227728890e35,0x9d61df9002c0df9e,0xbb3f4b1dfa001df9,0x2009902c0df0e091,0x522772090e39b002,0xe9b9445e9088025,0xb339b833809b1e0,0x4e01b9b4c1b0031e,0xb9b90b0b009b040b,0x3122e042e00b9b99,0xb3b6002770b72242,0x40b0b00400b2e063,0x322e042e00b449b4,0x226002770b722423,0x449b4400400b4e06,0xb49b202df442df0b,0xbd1df10e00b4cb40,0x1140e11e0100480,0xf0b1012cb0e14110,0x772833802204b452,0x2d24e44b03b10442,0xbac0df10bac0df01,0x20120504b4bac4b4,0xe52cc0df9b1df10b,0x213b3b55bbbb1120,0xf6c0df08fcc0df12,0x891df4afacac6c0d,0x202083f404b01eac,0x20b1015020cb207c,0x404b0ac981b98c1b,0x34404b0064bec88,0xa6f80b2ec802404b,0xac4b010205af2020,0xb8a6f4af1bcc0b2,0x40b5c0b70b9b711a,0xb15b0b5c0b4110b,0xb79fdbaa22adb0b1,0x100205af604b00b0,0xb1f20f99b1df04b0,0xb32c332c11cbec0b,0x64c4c69b559b35b5,0xbcec20f20fec1ec1,0xb404b604b0acac88,0x8442772133802207,0xe49b0e4ab8843b14,0x11b41b11b14311b2,0xe177112b4118141e,0x4141e141e11b11b0,0x70e0a0e07011b0e1,0xe70afe05ea6afa1e,0xb4d4d5b1e7071df2,0x12a1e70e0a0e0705,0x711770afe01ea2a1,0xfa5b13c15b1e7a0f,0xaa5ca5b0ba5b542d,0xb5bce1dfdc5b7a0b,0xeabb2eabb115b775,0xea5ba66bba3a1df3,0xdfbb5b5b02fbbbb1,0xdf1412e41465b102,0x3382e044e14110e1,0x122600277472248,0x2204b4e40e0440e,0xb410064427728338,0x24133802203d4e44,0x4140e84644277472,0xb5451b3e49b0e4ab,0x52500f3c451160f2,0x25c2a4f4c4c2252,0x1e04b554b443b3b0,0x545c5ca4f5c89f8c,0x9b45a41b3b60f353,0x406116447b406060,0xc603b44ab0e40e04,0xb1047b44ab11b2f3,0x10b2a11770e14a49,0x111f15b0e1dc171a,0xe1a11419b1a1a141,0x11a10ea3c1e6f1a0,0xb1163f3118030e1a,0xcc5b35453045944a,0x339b83382e09b546,0x9b4c1b0030b0ba0b,0xb9aa3e09b0a0e01b,0x3342e04aa9ba99b9,0x1b0030b0b40b3344,0xe43e04040e01b44c,0x1a44dc0df12e49b1,0x1441e14e011212e0,0x41b1b22020204b41,0x40044b4040662422,0x114941441b1b551e,0x44ab0e414402dfcc,0x53e49400fc6f4141,0x4c6f5451b119d2b5,0x1133113171919115,0x141191ab12b0e177,0x11d6f1ab9919191e,0xfdc6f055005b61ab,0x3b103b03b0441c45,0x4400404044ab413b,0x44224b45fc0e3b0,0x40444b43b3b0202,0x434334343d0e4004,0x449b40e3b4030303,0xb400f7af404044ab,0x65b63e49b2e4009,0x40c2041c44ab113b,0x103b40c2a410103b,0xd12143b40b4da410,0xd547b013b16110b4,0xb9d61b94412140b4,0xab07af7d000f1163,0x476afa472b2b72e0,0xa0e063b3b600a77,0x2e014a4aab91e0ab,0x5b00177112a11917,0xa111e010a0e01ab1,0x40707077aab11cd1,0xa0044a06c0177471,0x1a6ca6c116c4a41e,0x77124114171410b1,0xfb2e1fb4114140e1,0x411d6f144114fb11,0x4fbfb114141499f1,0x4141747141414141,0xdf6c1419b1a1a11,0xa9b4cd1cd14fb12f,0xb2e45ca5ca4a5c44,0x12dbf46c1df49b49,0xe0f3c6922df761ab,0x111b171a10b116c9,0x1e1ab160e1771126,0x11cd1a0e1a1e1fda,0x83384b224b4b7b4a,0xb4b25b5b9b5b229b,0xb4b9b0e4b69b4c64,0x19b111e9b441e4b7,0xb5b113311319b19b,0xb3e141e19b160e15,0x4b40e19b11919b19,0xc0e422483384b224,0xe44b41b44c1b4420,0x53b3e44b44b444b1,0xb3b16e4042df03b0,0x74e47b407b50e413,0x4aa1141414147141,0x4a1dfaafb1dfa141,0xabba4a11a44abb4a,0x5ca4a11a44a9b4bb,0x9b4a0f411a0f45ca,0x13310305314149b4,0x49b40950e49b11e4,0x210e0522e49b1e49,0x40050e44b1004412,0x40e050e0103e4004,0x42df4000b0b40b0e,0x3e4005040e040e04,0xa0bfd1b1b0e050e0,0x5040e066000b0b,0xe0cba00aafda00f9,0x11606056445b1e40,0x815e01c056e41c46,0xe017711221133118,0xa112e01a0e012161,0x31188118141551e1,0x551b0e1771133113,0xb411b141e141e141,0xb53b53b511b0e141,0xb8c2213b3b164b64,0x7b8c7b7b3e055227,0x122103100210112e,0x11312b1601101331,0xbaa0b7aa7a5b3e13,0xa113c115b75bdc70,0xea15b13caa02f1e,0x5b5b02f3c3c1ea66,0xa0b0ba1e92e07b3c,0xb0a1e091e07b557b,0xba7b997b91e07b07,0x2b9792b92b92b7b7,0x9911ab112b8b7737,0xb2b92b2b12b12b2b,0xf2b60fec1df2b92,0xbcb4b4b03b34f2b6,0xaacb04f91b1b5e0c,0x55aa0e03b00aacb,0xa7b1b1b7b91e0a2e,0x44229b9b223b3b66,0x4f8c1e04b4b3b4b,0x3b003b3b5ccb1b1b,0xe00e17c11449b9b1,0xbcd5b001e11b0e11,0xdf475b9b70b5b0c0,0xcd6611411445bf12,0xfec1dfaa5b15b1cd,0x3f5b6c5baa5bbc50,0x90e03b1e07a0df0c,0x60e0a2e0440b0b9,0xf0df995c0df9003b,0x94f0044f7a0dfa8,0x77283382e03bcb0e,0x7b0a1e093e065562,0x3b3ba7b7b90e03b,0x77cb722cb8338021,0xbcb2e4b022005502,0x71df8c3b3b4b87fc,0x3bcb5ccbcb3b4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:=[[w194,w0,w1,w3,w4,w2,w5],[w107,w0,w1,w3,w4,w2,w17,w5],[w107,w0,w1,w3,w7,w2,w5],[w29,w25,w1,w3,w4,w2,w5],[w29,w0,w1,w14,w3,w4,w2,w5],[w29,w0,w1,w3,w4,w2,w35],[w29,w0,w1,w3,w7,w2,w5],[w404,w0,w1,w3,w4,w2,w5],[w405,w0,w1,w3,w4,w2,w5],[w409,w0,w1,w3,w4,w2,w5],[w412,w0,w1,w3,w4,w2,w5],[w134,w0,w1,w11,w4,w2,w5],[w413,w0,w1,w3,w4,w2,w5],[w251,w0,w1,w3,w4,w2,w5],[w414,w0,w1,w3,w4,w2,w5],[w415,w0,w1,w3,w4,w2,w5],[w163,w0,w1,w3,w4,w2,w5],[w25,w0,w26,w3,w4,w19,w2,w5],[w25,w0,w1,w11,w4,w19,w2,w5],[w25,w0,w1,w89,w3,w4,w2,w5],[w25,w0,w1,w3,w4,w27,w2,w5],[w25,w0,w1,w3,w4,w2,w35,w32],[w25,w0,w1,w98,w4,w2,w5],[w196,w0,w30,w1,w3,w4,w2,w5],[w417,w0,w1,w3,w4,w2,w5],[w87,w0,w1,w3,w4,w19,w2,w5],[w418,w0,w1,w3,w4,w2,w5],[w95,w0,w18,w3,w2,w5],[w256,w0,w1,w3,w2,w5],[w258,w0,w1,w3,w4,w2,w5],[w422,w0,w1,w3,w4,w2,w5],[w16,w30,w1,w3,w4,w2,w5],[w16,w18,w1,w3,w2,w5],[w16,w53,w1,w3,w4,w2,w5],[w16,w1,w3,w4,w2,w43,w5],[w435,w0,w1,w3,w4,w2,w5],[w96,w0,w1,w14,w3,w4,w2,w5],[w96,w0,w1,w11,w4,w2,w5],[w96,w0,w1,w3,w4,w17,w5],[w96,w0,w1,w3,w7,w2,w5],[w438,w0,w1,w3,w4,w2,w5],[w0,w30,w26,w1,w3,w4,w2,w5],[w0,w30,w1,w14,w3,w4,w2,w5],[w0,w30,w1,w11,w4,w2,w5],[w0,w30,w1,w3,w4,w2,w5],[w0,w30,w1,w3,w7,w2,w5],[w0,w439,w1,w3,w4,w2,w5],[w0,w441,w1,w3,w4,w2,w5],[w0,w442,w1,w3,w4,w2,w5],[w0,w88,w1,w14,w3,w4,w2,w5],[w0,w88,w1,w490,w3,w4,w2,w5],[w0,w88,w1,w3,w7,w2,w5],[w0,w88,w1,w3,w534,w2,w5],[w0,w267,w1,w3,w2,w5],[w0,w18,w1,w11,w2,w5],[w0,w18,w1,w3,w50,w2,w5],[w0,w18,w1,w3,w292,w2,w5],[w0,w18,w1,w3,w114,w2,w5],[w0,w18,w1,w3,w19,w2,w5],[w0,w18,w1,w3,w2,w5,w148],[w0,w18,w1,w3,w2,w5,w9],[w0,w18,w1,w3,w2,w5,w181],[w0,w18,w1,w3,w2,w5,w35],[w0,w268,w1,w3,w2,w5],[w0,w444,w1,w3,w4,w2,w5],[w0,w445,w1,w3,w4,w2,w5],[w0,w53,w57,w1,w4,w2,w5],[w0,w53,w1,w3,w7,w2,w5],[w0,w109,w1,w3,w4,w2,w17,w5],[w0,w109,w1,w3,w7,w2,w5],[w0,w136,w1,w3,w4,w19,w2,w5],[w0,w448,w1,w3,w4,w2,w5],[w0,w68,w3,w4,w2,w17,w5],[w0,w68,w3,w4,w2,w556,w5],[w0,w68,w3,w7,w2,w5],[w0,w68,w3,w537,w2,w5],[w0,w454,w1,w3,w12,w2,w5],[w0,w137,w1,w3,w12,w2,w5],[w0,w137,w1,w3,w7,w2,w5,w32],[w0,w26,w1,w3,w4,w19,w2,w9],[w0,w26,w1,w3,w4,w2,w43,w5],[w0,w26,w1,w3,w4,w2,w5,w45],[w0,w26,w1,w3,w12,w2,w5],[w0,w26,w1,w499,w4,w2,w5],[w0,w166,w1,w3,w4,w2,w5,w9],[w0,w125,w1,w3,w4,w17,w5],[w0,w125,w1,w3,w7,w2,w5],[w0,w203,w1,w3,w4,w2,w43,w5],[w0,w58,w3,w4,w2,w5,w9],[w0,w58,w3,w4,w2,w5,w566],[w0,w58,w3,w4,w2,w5,w73],[w0,w58,w3,w4,w2,w5,w35],[w0,w58,w3,w7,w2,w5],[w0,w458,w1,w3,w4,w2,w5],[w0,w77,w1,w3,w4,w39,w2,w9],[w0,w77,w1,w3,w12,w2,w5],[w0,w78,w1,w3,w4,w19,w2,w9],[w0,w78,w1,w3,w4,w39,w2,w5],[w0,w1,w140,w3,w4,w2,w5],[w0,w1,w140,w3,w4,w2,w5,w9],[w0,w1,w34,w3,w114,w2,w5],[w0,w1,w468,w3,w4,w2,w5],[w0,w1,w472,w40,w3,w4,w5],[w0,w1,w40,w3,w4,w19,w5],[w0,w1,w40,w3,w4,w5,w567],[w0,w1,w40,w3,w4,w5,w32],[w0,w1,w277,w3,w4,w2,w5],[w0,w1,w474,w3,w4,w2,w5],[w0,w1,w476,w3,w4,w2,w5],[w0,w1,w69,w3,w4,w19,w2,w5],[w0,w1,w486,w3,w4,w2,w5],[w0,w1,w14,w3,w4,w19,w2,w9],[w0,w1,w14,w3,w4,w39,w2,w5],[w0,w1,w14,w3,w4,w2,w43,w5],[w0,w1,w14,w3,w4,w2,w5,w45],[w0,w1,w14,w3,w12,w2,w5],[w0,w1,w14,w3,w7,w2,w5,w32],[w0,w1,w14,w98,w4,w2,w5],[w0,w1,w11,w4,w19,w2,w9],[w0,w1,w11,w4,w62,w2,w5],[w0,w1,w11,w4,w101,w2,w5],[w0,w1,w11,w4,w101,w5],[w0,w1,w11,w4,w39,w2,w5],[w0,w1,w11,w4,w39,w2,w5,w9],[w0,w1,w11,w4,w2,w43,w5],[w0,w1,w11,w4,w2,w5,w45],[w0,w1,w11,w4,w2,w5,w92],[w0,w1,w11,w4,w2,w5,w130],[w0,w1,w11,w4,w2,w5,w72],[w0,w1,w11,w12,w2,w5],[w0,w1,w11,w7,w19,w2,w5],[w0,w1,w11,w7,w2,w5,w9],[w0,w1,w89,w3,w4,w2,w9],[w0,w1,w89,w3,w7,w2,w5],[w0,w1,w282,w3,w4,w2,w5],[w0,w1,w3,w290,w4,w2,w5],[w0,w1,w3,w50,w12,w2,w5],[w0,w1,w3,w60,w12,w2,w5],[w0,w1,w3,w293,w2,w5],[w0,w1,w3,w127,w2,w5],[w0,w1,w3,w4,w19,w39,w2,w9],[w0,w1,w3,w4,w19,w2,w55],[w0,w1,w3,w4,w19,w2,w80],[w0,w1,w3,w4,w19,w2,w45],[w0,w1,w3,w4,w19,w2,w92],[w0,w1,w3,w4,w19,w2,w130],[w0,w1,w3,w4,w19,w2,w72],[w0,w1,w3,w4,w545,w2,w5],[w0,w1,w3,w4,w217,w2,w5],[w0,w1,w3,w4,w217,w2,w55],[w0,w1,w3,w4,w62,w2,w178,w5],[w0,w1,w3,w4,w62,w2,w5],[w0,w1,w3,w4,w62,w2,w9],[w0,w1,w3,w4,w546,w2,w5],[w0,w1,w3,w4,w547,w2,w5],[w0,w1,w3,w4,w39,w2,w43,w5],[w0,w1,w3,w4,w39,w2,w558,w5],[w0,w1,w3,w4,w39,w2,w5],[w0,w1,w3,w4,w39,w17,w5],[w0,w1,w3,w4,w39,w17,w5,w9],[w0,w1,w3,w4,w300,w2,w5],[w0,w1,w3,w4,w102,w2,w129,w5],[w0,w1,w3,w4,w102,w17,w5],[w0,w1,w3,w4,w27,w2,w66,w5],[w0,w1,w3,w4,w27,w2,w9],[w0,w1,w3,w4,w27,w17,w5],[w0,w1,w3,w4,w27,w32],[w0,w1,w3,w4,w2,w301,w5],[w0,w1,w3,w4,w2,w303,w5],[w0,w1,w3,w4,w2,w303,w5,w9],[w0,w1,w3,w4,w2,w549,w5],[w0,w1,w3,w4,w2,w551,w5],[w0,w1,w3,w4,w2,w147,w5],[w0,w1,w3,w4,w2,w554,w5],[w0,w1,w3,w4,w2,w43,w306,w5],[w0,w1,w3,w4,w2,w178,w5],[w0,w1,w3,w4,w2,w555,w5],[w0,w1,w3,w4,w2,w129,w5],[w0,w1,w3,w4,w2,w304,w5],[w0,w1,w3,w4,w2,w66,w5],[w0,w1,w3,w4,w2,w17,w9,w35],[w0,w1,w3,w4,w2,w305,w5],[w0,w1,w3,w4,w2,w305,w5,w9],[w0,w1,w3,w99,w62,w2,w5],[w0,w1,w3,w99,w2,w218,w5],[w0,w1,w3,w99,w2,w17,w5],[w0,w1,w3,w295,w2,w5,w9],[w0,w1,w3,w507,w2,w5],[w0,w1,w3,w509,w2,w5,w9],[w0,w1,w3,w90,w2,w5,w32],[w0,w1,w3,w211,w2,w5],[w0,w1,w3,w144,w2,w5,w32],[w0,w1,w3,w519,w12,w2,w5],[w0,w1,w3,w12,w71,w2,w5],[w0,w1,w3,w12,w7,w2,w5,w9],[w0,w1,w3,w12,w7,w2,w5,w93],[w0,w1,w3,w12,w7,w17,w5],[w0,w1,w3,w12,w216,w2,w5],[w0,w1,w3,w12,w544,w2,w5],[w0,w1,w3,w12,w19,w2,w5],[w0,w1,w3,w12,w2,w5,w9],[w0,w1,w3,w12,w2,w5,w73],[w0,w1,w3,w12,w2,w5,w35],[w0,w1,w3,w12,w2,w5,w93],[w0,w1,w3,w12,w17,w5],[w0,w1,w3,w522,w2,w5],[w0,w1,w3,w523,w2,w5],[w0,w1,w3,w524,w2,w5],[w0,w1,w3,w525,w2,w5],[w0,w1,w3,w71,w7,w2,w17,w5],[w0,w1,w3,w71,w7,w2,w9],[w0,w1,w3,w71,w7,w2,w32],[w0,w1,w3,w527,w7,w2,w5],[w0,w1,w3,w297,w2,w5],[w0,w1,w3,w145,w2,w5],[w0,w1,w3,w298,w7,w2,w5],[w0,w1,w3,w298,w2,w5],[w0,w1,w3,w7,w19,w2,w9],[w0,w1,w3,w7,w62,w2,w5],[w0,w1,w3,w7,w39,w2,w5],[w0,w1,w3,w7,w39,w2,w5,w9],[w0,w1,w3,w7,w102,w2,w5],[w0,w1,w3,w7,w27,w2,w5],[w0,w1,w3,w7,w2,w43,w5],[w0,w1,w3,w7,w2,w17,w5,w35],[w0,w1,w3,w7,w2,w5,w220],[w0,w1,w3,w7,w2,w5,w559],[w0,w1,w3,w7,w2,w5,w80],[w0,w1,w3,w7,w2,w5,w45],[w0,w1,w3,w7,w2,w5,w72],[w0,w1,w3,w7,w2,w5,w93],[w0,w1,w3,w7,w2,w9,w35],[w0,w1,w3,w7,w2,w35,w32],[w0,w1,w283,w7,w2,w5],[w0,w1,w492,w7,w2,w5],[w0,w1,w98,w7,w2,w5],[w0,w1,w112,w4,w2,w17,w5],[w0,w1,w112,w7,w2,w5],[w0,w1,w288,w4,w2,w5],[w0,w1,w289,w4,w2,w5],[w0,w1,w7,w79,w2,w5],[w265,w1,w3,w4,w2,w5],[w199,w1,w3,w4,w2,w17,w5],[w30,w1,w14,w3,w4,w2,w5],[w266,w1,w3,w4,w2,w5,w9],[w88,w1,w14,w3,w4,w2,w5],[w1,w69,w3,w7,w2,w5],[w1,w168,w3,w7,w2,w5],[w1,w14,w3,w7,w2,w17,w5],[w1,w14,w3,w7,w2,w5,w9],[w1,w3,w50,w7,w2,w17,w5],[w1,w3,w7,w2,w43,w5],[w1,w3,w7,w2,w17,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 332) (nx := stop_x_6) (decHints stop_P 7783 [0x554277283382e03b,0x3ba9f90e03ba4e04,0xbb3bfc1dfaaf0df9,0xf3398c993554eb5a,0x3223033002203360,0x1e30770eb11ab21e,0x2e160fbc39392b2b,0xb55fdbb0e1ac0e12,0xc0dfaa0dfaa0df13,0xdf1d1df1e18c0df8,0xc10b2025002e1991,0xf877f3b3b4c0dfa,0xdf3b3b6618f90f80,0xaf4d77f00f4af1d1,0x77f2c2c90f4d90fa,0xbdd7d7d90f00f00f,0x1df3b7d3b3b7d7d3,0x13170210113b3b2d,0xab10011017711221,0x1d11fdfd19b1df10,0x1df11a91dfaaf0e1,0x7283385e01182f3d,0x7b00a4e0655627,0x200330a7b7b9007b,0x277eb722eb033002,0xb2e9499408804554,0x318021005509b9be,0xb180550177112211,0x83385e00e19b4e13,0x1226002770b7224,0x415510b0b40b441e,0xe177113311318155,0x10e414142e1411b0,0x131802100550140e,0x3b10055017711221,0x3b3b00e15c1e10,0x77cb722cb8338055,0xf8c4b4b022005502,0xd3fcb5ccbcb8c04,0x1122103100550055,0x304e13b160550177,0xb722eb0330022003,0xc2e908804554277e,0x5500550dbbceb98,0x550177112211318,0xc0dfec0df1103b10,0x1e1b91df5d1df11e,0x2df14ab01f1df45,0xb011b302df451b15,0x3eb81206cc35b407,0xb47d40412df03ab4,0xb2eb1203f0df1b3,0x3b6e0fcc1b6d1df8,0xf5a0df1d1df5d1df,0x1eb131ec0e186d1d,0x4c1155133115b5b1,0xecbcebeb1e1ec161,0xf3ced1df27c3b3e1,0x22003b3b007b7d1d,0x5506006277283380,0x5b3e7b3c7c7c83f0,0x500550160712df06,0x5022117711813105,0x1ff0f2e1cb600105,0xba0b1ea0ba0b1e19,0xba0ba0ba0ba0ba0,0x9bfaeafb1df6ea0e,0xdfbbbb9d1dfdb1ea,0xbad1dfdb871df771,0xb70b1bb3cbb3c3cd,0xe0b20b1128e0b170,0xe1a1a10b0b1a0b11,0x110b0bdb2e0ba1a2,0xdb11dbdb1e0b5c0b,0x33013c13c1edbfcf,0x772055eb50102200,0x2e91163b3b680082,0x2c2c9ebeb9eb92c,0x4277203300220033,0xc9ebeb0e98008455,0x3b3b6e483f7b4dbb,0x41a1a10ea1e40044,0xaa44ea1a1a0fa141,0x41144aa41ea41144,0x9b4a0f411a0f41ea,0xe43131eb414149b4,0x4eb1e4940044eb11,0xe03e4667b2e45b2e,0xe742033002200330,0x4eb403b3b0442240,0x22094f1e4eb44eb4,0x83389884547b5cb0,0xe41b5511b1b3773,0x441b41b1b47b44ab,0xe7bbb1e01b1b442b,0xe7b0e43c7c49b9b0,0x33702200ab7c0663,0xc660610665b775b7,0x3b3b066442babab7,0x62772833802200,0xb4b7bcb0e4b05506,0xb042af7c142df1e7,0xbf7cbf0df02004b4,0xf97f44022020a7f0,0x3cdd1df4e4fe4f97,0x4f7b898897b7b0e4,0xb5511b551b37738e,0xe7b3c7be4f7b61f1,0xc49b9b7c94f3b3b2,0x3802203b3b0e43c7,0x7b05506006277283,0x7ce0f7c0bfabab1e,0x2207c1dabab3c3c,0xfb10600627727337,0x2ffd1dfb9fdd1df0,0x3b3bcb0e4b3b3bb,0x600627728338022,0x5c0e150501e7b055,0x2211771181310120,0x150501e160010550,0x811331101201142e,0x6181055022117711,0x52010cbad1e19b11,0xd1120c011ac120b0,0x1012060e16112b1a,0x1011022116611713,0x1e15b61162b11600,0xc160e166112b1ad,0x162e1261712b10b1,0x7a0e15b61162b116,0x2e12b12b1a1a17a1,0x2611261e2b1ea616,0x2b1e6a11a1e2b1e6,0x612e62b2b111e1df,0xf17171db10d10e71,0xc15e1df1a0f0e1a0,0xa1df0dbb9d1dfdb3,0xc3bb118bbb1e7bb5,0xd11db1e7bb3cbb3,0x3e7a0f773cdb0ddb,0xe7171aa7713c13c,0x331e7a7aa02fa9ba,0x115c5ca0b0ea0ba7,0xc5bdc114bf7dcdc7,0xf1eabba2e75b02fd,0xba7330e7a777a1d,0xbbb7a75cbba0b0ea,0x1775b3cbb5bbb11b,0xeabb0ea1542df5ba,0x61ea5ba1778a1df3,0xb0ba0ba0baa5ba6,0x77bb2e7de1df5b77,0xf144bb5b77bb115b,0x5b6e1df445b19e1d,0x5bbb665babba3c3c,0x3c5b7dc75b0b0c0b,0x7715b5b0e13c5b3c,0xb5ba1aa15b1eabba,0x6a1a66a6a6a66aa5,0x5b3e7bb7a0ba0e0b,0xe6f0ea771bb15bbb,0xa7aa66aa5ba5b1a1,0xf5e1dfa0ba0b0ea7,0x7dc7c91dfae1dfc9,0x17e1df13f6e1dfdc,0x5b0eabb0ea0e111f,0xa5ba5b0eabb0ea5b,0xbbb5cbba0b0ea0ba,0xbbdc7bb73cbe1dfb,0xb9b7dc77aa1bb10e,0x9af1dc102fae1df9,0xf33dc76a1dfad1df,0xbbabbadca02fbe1d,0xc0b0c0bdc7b6fdc,0x3c0df5b75b0e7dc7,0x12e71dc18e1df02f,0xba1a2e171710b1a,0xea2a112a1e70b1ea,0x7a0ba0ba110b1e71,0x14d15b1e7a0f7117,0x3002204eb4eb3030,0xeb44600644277203,0x33002209930300e4,0xeb98008455427720,0x31e9191339b9b9eb,0x338eb8988eb812c9,0xb2c93390e31b1b88,0x32c31b1b2c9331b1,0x2b2bab90e3131993,0x7233200e31010220,0x339393962b2b6700,0x35eb642df63fbc2b,0x399335b3398c9455,0x300220669642df1e,0x6006ab11eb233203,0x3b04b0655bbc6339,0x507b0e042e040026,0x65561e0277283380,0x9b09b4e0a7b7b900,0x9aa6b1df5f0df7e0,0xca93d33d3838983d,0xba0b30b3dc3aad,0xb09b8e01b4c4c1b0,0x83898990df90b0b9,0xdf9990df3990df3,0xb30b3da0df30bda,0x37e01b4c4c1b000e,0xb5e392e30b308fe0,0xe2b5e0bee1df0b32,0x2e30b35e030cfe01,0xbfe1df0b32b5e39,0xb1c1f0ba11e2b5e,0xb470b0b4a4a0bcd,0x322df0b0c40b40b7,0xb0b440b0b40b5b0b,0x3e7aa220ba0b1a10,0xb110b0b42120c20b,0xc2775b0b0c0b0c40,0x1077bc70c0b20b0,0xdf3b0076cbc7200c,0x204b04b04ab504b1,0x40b2dc0dfcb0100,0xbcd0b1842df0ba1,0x70b70b47114a2211,0x5b0b422df0b40b47,0xb0b0b440b110b0b4,0x935b5b39b33ae94f,0x97b9449b9694c69b,0xb503b01b99b9b889,0x45f42f1df1bf03,0x7bbb7b7b00444b4b,0xb1b7b24b227b4b4b,0x4b0667b227b27b1,0x778b02204b4b224b,0x10225b775b7332b3,0x1df45b0e2b8b2206,0x1df2742df6645b4f,0x1c93e07b07b3e05f,0xe1c0ba0baa1c3e9,0x9bd97b07b8e051c5,0x54b50ebd2e0bbd3e,0x94b4b9bd94b066e0,0xe90054b5bd2e0bbd,0xc99db90902e90903,0xcbbdb7d7b97b0e9e,0x2c0bdb0bbb0b9bfe,0xe095e0995ec57d2c,0x11991e0b06fe00b2,0x3e0b11fb0b1e9fb9,0xb4b4b404b01fb1fb,0x37b3887b024b2007,0x4b05502002277283,0x1df4b00e7b5c0e7b,0xb1942df0ba13b0b,0x9b70b0b1ea220bcd,0x10b40bd12df0b70b,0xdb0b0b5b0b5b0b41,0x1c204b1e00b0b50f,0x50504b4b606004b4,0x2002055027728338,0x5c1bf8c8c081df8c,0xba0ba20654fcf1df,0xc0e0b5b0b1e71ea0,0x60e0b5b0b770b0b0,0xf1df5b70b0b5b0b6,0xbb5b772277bb0e7d,0x7b4420200e909099,0x82552277203309,0xfc4ab40fc00e9b98,0x24428448442020cb,0xfc04ab14cb11e411,0x3b02e42020cbfc40,0x2484813b3b103b40,0xe1201010101e1424,0xb118189b9b1e1cb2,0x4a1a11212e91df1e,0x162e1201010100e1,0x9f1eb118189b9b1e,0x38be014a1a11212f,0x5f94e02552277283,0x64f51fa290df997,0xe0177112211318be,0x15050a1f3e13b121,0x11881a1fe2f20101,0x1500117711221133,0xfe2f1103b1100105,0xdf40ab11cb0e1e2,0x2d63b204b004b57a,0x207b0440e4b9b44,0x7728337b3887b4b2,0xb5c7b7b055020022,0xadfc2021e0ad0e7,0x10b10b2205020202,0xa72fa2a2b1f20e0b,0xc47a0c711aa42dfa,0xf0d5ba0ca41144a0,0xf92010072f0b0bd9,0xd0eec1ec10bb1f20,0x32c332ccbcb11cba,0x4c4c69b559b35b5b,0x1c112bf6fadcb886,0xf0e1b85f90e1bc6f,0x511cc1b1c2b85f85,0x99494191495cc5cc,0x31e438389451b51b,0xcc58853e47473734,0x1481143e15150e14,0x7113134414311841,0x46f1411bc0df1471,0x9191911414541511,0x991992e194199141,0x41e9411449944994,0xdf4994994341312e,0xb4ab4441df411bc0,0x1c1b51b54ab1414a,0x73731e4383889844,0xcc511b4cc51951e4,0xb2bb42df2b07f4cc,0x81b1b89891e1b442,0x1c2b1bd4fd4f8d4f,0x2e1511b554547373,0x18cccc1cc8119515,0x11313440e141f1b1,0x591e1402dfcc1717,0x91b11b0e19914151,0xdf9898994c98980e,0xcc302df7373db4d0,0x1b51b51199115454,0xb81b8994c98980e9,0x15450e473731c1c1,0x4c985850e9191991,0x7373dbbd1b81b899,0x71db10d144585844,0xfb113418bfb17717,0x7ec1df1baf1d6f11,0xddb41144db0d41e,0x2df46e7fb3e70ddb,0xb115f4fb1428f470,0xb42df2b07f144aba,0xb2bf6fabfb2b92b1,0xb2b2b37ab72b98b2,0x1ab2b447ab72b2ba,0x2b2b1e912bfb2b0e,0xb3e90e2b12b1930f,0xe9dbaf9797992b2,0xab1ab23ff6f7378b,0xbcc000e617f000e1,0x1bcc997b7b9660e1,0xcc7b7bccf8f0e61e,0x7f33ab0d02df0c0f,0x5b10e373ab202061,0x3ab1e61ab6335b77,0xb645ba02df45b62e,0xbcc3ccaf407b066a,0x72537b3557b20207,0xb887b557b8300327,0x497f97f2e7b3c1e7,0x207b0443cd02df4,0x22e7b35357b527b2,0xe7b3c65563003277,0xb39b30e7171dbdb0,0xba7bc50f0e9bbc39,0x9b0c0b0cee1df9b0,0x79b9b76c711ba1df,0xf9b5b411449b9b4,0xb5c22db10c1775b5,0x70b79b0c0e70b779,0xc5b411449b0c49b,0x171710b1a1775bdb,0xe75b14d2e124126c,0xc0b4110b40b0c0b1,0xe756f7113e75b0b0,0xbaa0b14145b44d44,0xa822dfe02df41e70,0x5ba4da4a73f46af4,0xb0c0b40b0c0b1e7,0x81df6e75b0b0c0b4,0x5b44d45b44d44e74,0x6cb0fc0cbfc513b0,0x1fe1feb8eb820206,0x5113b3badcba2a2f,0x3b4512df4ab53b3b,0xb1e4221e4cb422cb,0x51e153b3b53b41e3,0x4411402df10e4145,0xfcfc551413b1e1,0xf0f302dfebeb0066,0xab55113b3b7cf24f,0xb3b3e4006641c004,0xb4bd4ab53b3b5113,0x43b3b3e400fc1df3,0x242443838be0553b,0x3b5225001e474727,0x20cb3b60604ab3b,0xb3b4472724438382,0xc13b3b1510e03b53,0x20cb3bcb0fc0cbf,0x2581dfe1feb8eb82,0x3b0e13b3badcba2a,0xb4a9a0dfcb04013b,0x727242443838ce00,0x5225000b0b40b70b,0x1b3b2e03b2e03b3b,0xfaa9c0df681df91b,0xb044b13b00aa9c0d,0x4383820204b3b404,0xb50053b3b4472724,0x204fc60604ab3b3,0xb3b4472724438382,0xc0464ab3b3b50053,0x41c60604ab0243b1,0x4472724438382020,0xfcfc3b3b50053b3b,0x1cbbbb1e1c004400,0xf42df3b3b1ce5f1c,0xf1e43838be00e3b5,0x40b70b727242881d,0x3b3b53b3b5000b0b,0x4b4b24b02bd0e4ab,0xd8c24b22bd004400,0xb3b4b4b5cbdbbbbb,0x4fe1f6f1df0e4ab3,0x4f0ab398fdc343dd,0xf1b1b3b212df33dd,0xb7af27f002beaf85,0x5f2b1b001b85f1b1,0x1b3b1e1b85f1b668,0x1b1b09f0e2bebf2b,0x3d2c1e3b1b7f3b3b,0x4400dcf22dfeb0df,0xd003deb0df61f27f,0xd337d7b7ddc3d7d7,0x378fbbdcbb7b7b33,0xb2c2c7debeb7d3dc,0xf790df6d1df2c0e3,0xfb0df2e1ba6f790d,0xdf42b42b032df2b4,0x2d1df2e3b4d5f212,0x2b2b41e1bfb0df1b,0xb1e3b425f790df44,0xb2e1b7d1b1b2b1e1,0x3b88f0e42b41e1b3,0x60cbfcfccb0e1b3e,0x1df0ecbe1fcbfc60,0x38f1fe1f2020cb0f,0xcb03b7272adcb38,0xe0cb51cbcb10cb3b,0x381c93e01c6e0510,0x53b53b7272a1c38,0xb3e90903e90e062e,0x3090ec99db20209,0x272ec2db7d7b97b3,0x8802c2c53537db7,0xeb20201e930303e9,0xb0e9eb303090eb99,0x37eb7272eb27dbce,0xfc08980092c2c535,0xf24ff0ff0f60601e,0x2020fa1df1f1df24,0xf24f3838f0f502df,0x503b03b7272b51d,0x801f97b05cbce050,0xa7272cb2aacba383,0x1df10fad52251e07,0xb1df4e04041e025f,0xdfa3838981df952,0x7a72729a0df2aa9a,0xbd0e4b53b3b51e0,0xb7b4b2020bd0404b,0x2725cbd3838bd8c4,0x2dfab4b500502027,0x7a0df4b1e44b4b05,0xdf8c4b20208f1df0,0x725c080df3838a81,0xf31f3d5005020272,0x1f612df403d0dc60,0x7ddc3d20203d31f3,0xcbc0e7b35357d53d,0x731f7272dc27dbcd,0x2c0e87d52c2c0303,0xcab152dfab132df5,0x3dd4f31f31f1e4d,0xf21b1df20207f1df,0xbc3d3535d4f53dd4,0xdf7272dc219fbcdc,0xdf53b3b503037361,0x7f2c9d61b98c9252,0x4b4b01b612df63b2,0x20204b1c7b4b6060,0x72725c1c38381c8c,0x5067b500503b03b,0x27242ab92b72b7be,0xb0bf02df40b70b7,0x3f99e03b3b622600,0xf0b2bcb2b72b7977,0x72cb20b0b012df73,0x62263b3b0070b72,0x3f925c5e0ab0ab2e,0xfa2b73f2b72b7977,0x7a7112df73f0ea73,0x5b2e063b3b6007a,0x697975b91c93e05b,0x5ab5ab1c5b7a7a6,0xbbb72e3db0d0ddb0,0xb9bb6fbb9b332df9,0xbb1e3731e2b9bbbb,0x2b9bbbbb9bbb9b9b,0xe326e373371e31e,0xa5b1a1661e2b1e72,0x9d1c1ca0ba0baa5b,0x7a7a6681f781f75b,0x101e15ab5ab1c5b,0x18185be0f1120101,0x1711212110af1eb1,0x10b1a115b1e15b17,0x11cd1124126c1717,0xb0c0b1e75b1cd1cd,0x75b0b0c0b4110b40,0xdf44e7b81df7113e,0x10100e14145b4812,0x117175be0f112010,0x2df10e5b111af1eb,0x15b1e15b17171191,0x6c664cd41c1f46c1,0xbe32df40c0b5b6c4,0x32df4474cb416f40,0xe45b426f6e47477,0xe6c416c1661e45b,0xe75b0b0c0b0c0c5b,0x6c4bc2e7832df5b1,0xe5b6c7715b4fb5b,0x95f7726f45b115b4,0x266c6c6c42df065b,0xc5b7470e6caf31df,0xabcaa7170e6c5b66,0xac42dfab0ea6c0a0,0xfb76caa6c5c2ea00,0xc7a71176caa11fb7,0xc10c1220c6ca6ca6,0xc2e40b40b9b0c0e5,0xb70c70c70d0d93f0,0xe0bc81df0d8cf0c9,0xf2f0c5b7117cbcb1,0xb40d4bc419b1335b,0x9b474740e740b0c0,0xf1665b49b47113e7,0xb4cd41d42df4022d,0x4740b0c0b5bdaf4f,0x45b0e13e47471e47,0xdf6cd50fcda42df1,0xcdcd30fcd6cd6c80,0xb0c0baa0e5b15b1,0xb7bcbcd81dfbaf0c,0xc80df46c6caa9b79,0x1414e3fdafe31df4,0xc5c10c15c5c220e,0xf0d0e5b0b5b0bb1f,0xc40b0b9b70c7e81d,0x79b0b0b1414b1f40,0xbc19b1bcbc9bbc33,0xb779b0c0b0c0b9b7,0x49b9b775b75b0e79,0x8f9b9b49bb12df9b,0xe90df7714149b9b4,0xdf16c1df622df4d,0xdf0c0b0c0b50f1c8,0x9b79b79b9b66f702,0x17440e5b45b45b5b,0xc1bc1bc1a1a14417,0xacd1cd1fbcd16c16,0x11fba6ca5ca5ca5c,0xbcbc6c5ca5cafb5c,0xc63ffbfb11fbfb6c,0x622df6c0eabc63fb,0xf1ad11fb1fb38f6c,0xe12612612b12b1b1,0x11fb1e5b1e2b6162,0xb2b11fb2e2b1e6fb,0x12e675b1175b1e62,0x1e0b1e0fb13fe016,0xb1170b1e9fb91199,0x21211fb1fb1e0b70,0xb2e12212214b14b1,0x8b3e211fb6e24b14,0x170c1e8bfb8b113e,0xd11fb1fb1e0c70b1,0xe12312313131db10,0x4db81f41e32b12b2,0xe31172e31e2b4114,0x4142b42b47711773,0xdf0c0be42df040f1,0x66ccbf1162b79a32,0xe60602b2baa695f7,0x2b1ea0066ae42df0,0x2b9d2b2b66b32df6,0x1e6a6ca6e7f6a677,0x3d1df95f6695f95f,0x32df62b0c0c3af5b,0xd1f72bd1f2b2b66c,0xb95fab6ab65b62b7,0xc20206675b7795f5,0x76c5b20205b6c5b6,0xbab5b6c376c736c3,0x6c615b661165b6ca,0xe0b16fe05bab0e5b,0xb5b995b091df2e91,0x1d1d5b5e0ba12df0,0x3372e3dbeb0deb5b,0xe0febb22dfeb2332,0x3730e2bc22df2b2b,0xb0ddb6cdb81f6c1e,0xe373371e31e2b0dd,0x81f6c81fb12df6c5,0x22df2b2b1e7031df,0x50f5b6c20200e2bd,0x37376c5b5b6c2020,0x1711fbfb6c5b5b6c,0x2e5b116c65b5b671,0xc1bc1bc1b1f1b1f1,0x1f5b11d2e126c126,0xb1fb1f6cb1fbcbcd,0x5b1d1d5bfb11fb6c,0xfb11fbfb6cbcbc6c,0xb1176c5b1dbc5bfb,0x1fb15b5b6c1d5b75,0xf06060662b2bfcad,0x2bf6f62b0066fc30,0xb01e17c65bdaf5b6,0xdf40bab937379e00,0xb0b40b70b70b7a12,0xb6044ab1d1226000,0x20200eabfc6ab06a,0x4466c66cabab3737,0xdf06ab1d1006abab,0xb022ab1d1d106f42,0xe4b04b0052dfab4,0xcab8b37370e2020,0xab1d1006224470c7,0x2dfab132df033ab3,0xfabf22dfab0ab015,0xb3ab320203ab2bea,0x6c32b1e3ab33137a,0xb4ab7476c7b12df4,0xbab12b0e7ab6334a,0xfcadfc2b2b032df2,0xfc30fab661e2b5af,0x372b07f20203e6ab,0xab62625b022df37,0xdc252dfdc10060ab,0xab22df73bc378b90,0x13160f61d1f22df,0xbfb3737fb99e00b,0x4d0016161170b71e,0xab202060605b1d5b,0x65b61e5bab3737ab,0xb04b4b220e161611,0x91df8b2010224b04,0xc222df37378b8b1,0x70c70c7a22dfcb1e,0x1e14d1221010abab,0x7e0f1d1120101010,0x16161d922df11311,0xb01ab1010117171,0xf373799291df97e0,0xabab70b71e0b422d,0x2060605b4d001212,0x375bbc391dfd1f20,0x6fb1d3e5be90df37,0x6c5b1717ab5b5b61,0x69252df6691e2b99,0x5b2b002b92b02b06,0x6c9dbc662b7972b9,0xdf1d2b2bc22df2b,0x1f2b700702beaf4f,0xb2b2bd1faaf1d66d,0x9b2b71d7662be0f5,0x2b2bd22df2be0f9b,0xb2b032df2bab1d1d,0xe037e02b771d7662,0xfb0b3e31172e306f,0x10d112b12b3e0b11,0x2b12b2e11e3131db,0x1e2bab11ab1e71e3,0xe711fb74e31173e3,0x3120f1ad112b12b3,0xe5b1e36162e11e31,0x1172e31e6fb11fb1,0x2e65b5b11fb5b3e3,0xe4b7b4b7b2e4b161,0xb24b24b29f1df7b0,0xb5c37b38387b87b7,0x5b7b5b25b27b20e7,0x1e31e267b7b64b4b,0x2e3de21e61e4b0e2,0x1e5b632df5b5e38b,0x31931419191915e6,0x1b1b191b19119113,0x31e1b41141e34994,0x311330e1b91b1b4e,0x919111b11b1e329f,0x2e12b2b192b19191,0x91e2b1e91b1b191b,0x1131b1e2b1e1b911,0x2b2b0e1b91b1b31b,0xb11b12e1b39f2b11,0x32dfeb4e3dbeb0de,0xe6b32df66e0feba,0xb0ddb1e3ea1df2e7,0x7832df73e31e60dd,0x667e3932df31e61e,0xe0b14fe00e6c32df,0xb1e3b491df0e4941,0xe01e3b5e0bcf0df0,0x87f987f3e041e042,0xcb87f0ea87fa87f9,0x3f07d1df3b3b00aa,0xa7f7c7c03b003b08,0x7f3b3b1e49b9b83f,0x62e049fa7f591df9,0xea1c991c91e061e0,0x5010100551c1c0,0x1b1bcbcb11cbad05,0xbcb14f2d2d665566,0x2ee00bce02dcbadc,0x9691df2e91e0b5e0,0xfab5e0b842df0b1e,0x5e020bfe072fab72,0xb1e61e2b92b1e0b,0xa0e05e61e0b942df,0x4b1e0a004b4b2e0,0xa72f972f904b4b1e,0x2f00a2272f2aa72f,0x2b4b2e0a0e0b5f7,0xe9f961e062e04b60,0x3fad220eaa42df99,0x94b4b91e072f72f3,0xdc9008c0990e086f,0xe9bb99dcdc797dc9,0x9bbc9dcab7797ab0,0x41f009b33dc39bbc,0xfadab1e5b1e2b41f,0xadc5fad742dfab30,0x5e2bb42df2e2b1e6,0x261e5bd42df5b1e6,0x6fcab30fab2e6266,0x6f30f4b4b30f005e,0x2b2b0e30f4b4b009,0xcdc76f252df2b30f,0x630f60e30fc42dfd,0xb40f92fe42df30f6,0xf42dfab30f30f00b,0xf630f6630f30fab,0x6ab663]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 765 = stop_d_7.length := by decide +kernel
def stop_d_8_0:=[[w221,w0,w1,w3,w4,w2,w5],[w56,w10,w0,w1,w3,w4,w2,w5],[w56,w0,w1,w3,w4,w2,w5],[w115,w8,w0,w1,w3,w2,w5],[w115,w6,w0,w1,w4,w2,w5],[w115,w0,w1,w11,w4,w2,w5],[w222,w0,w1,w3,w4,w2,w5],[w47,w8,w0,w1,w3,w2,w5],[w47,w6,w0,w1,w4,w2,w5],[w47,w10,w0,w1,w3,w4,w2,w5],[w47,w28,w0,w1,w3,w4,w2],[w47,w0,w1,w11,w4,w2,w5],[w47,w0,w1,w3,w4,w62,w2,w5],[w47,w0,w1,w3,w4,w2,w218,w5],[w47,w0,w1,w3,w4,w2,w17,w5],[w47,w0,w1,w3,w4,w2,w9],[w47,w0,w1,w3,w99,w2,w5],[w47,w0,w1,w3,w7,w2,w5],[w223,w0,w1,w3,w4,w2,w5],[w81,w0,w1,w3,w7,w2,w5],[w13,w8,w0,w1,w3,w2,w5],[w13,w6,w0,w1,w4,w2,w5],[w13,w33,w0,w1,w3,w4,w2,w5],[w13,w23,w0,w1,w3,w4,w2,w5],[w13,w15,w0,w1,w3,w4,w2,w5],[w13,w10,w0,w1,w3,w4,w2,w5],[w13,w28,w0,w1,w3,w4,w2],[w13,w25,w0,w1,w3,w4,w2,w5],[w13,w16,w0,w1,w3,w4,w2,w5],[w13,w264,w0,w1,w3,w4,w2,w5],[w13,w0,w30,w1,w3,w4,w2,w5],[w13,w0,w26,w1,w3,w4,w2,w5],[w13,w0,w139,w1,w3,w4,w2,w5],[w13,w0,w1,w272,w3,w4,w2,w5],[w13,w0,w1,w14,w3,w4,w2,w5],[w13,w0,w1,w11,w4,w2,w5],[w13,w0,w1,w3,w4,w2,w9],[w13,w0,w1,w3,w7,w2,w5],[w116,w0,w1,w3,w4,w2,w5],[w182,w0,w1,w3,w4,w2,w5],[w38,w31,w0,w1,w3,w4,w2,w5],[w38,w0,w1,w3,w4,w2,w5,w35],[w82,w31,w0,w1,w3,w4,w2,w5],[w82,w10,w0,w1,w3,w4,w5],[w82,w28,w0,w1,w3,w4,w2,w5],[w82,w0,w1,w3,w4,w2,w5,w9],[w82,w0,w1,w3,w4,w2,w5,w35],[w82,w0,w1,w3,w7,w2,w5],[w227,w0,w1,w3,w4,w2,w5],[w185,w0,w1,w3,w7,w2,w5],[w84,w33,w0,w1,w3,w4,w2,w5],[w84,w15,w0,w1,w3,w4,w2,w5],[w84,w25,w0,w1,w3,w4,w2,w5],[w84,w0,w1,w14,w3,w4,w2,w5],[w84,w0,w1,w3,w7,w2,w5],[w76,w0,w1,w3,w4,w2,w5,w9],[w44,w10,w0,w1,w3,w2,w5],[w44,w0,w1,w3,w2,w5],[w8,w49,w0,w1,w3,w2,w5],[w8,w65,w0,w1,w3,w2,w5],[w8,w6,w0,w1,w3,w2,w5],[w8,w6,w0,w1,w2,w5],[w8,w31,w0,w1,w3,w2,w5],[w8,w33,w0,w1,w3,w2,w5],[w8,w23,w0,w1,w3,w2,w5],[w8,w106,w0,w1,w3,w2,w5],[w8,w15,w0,w1,w3,w2,w5],[w8,w10,w0,w1,w3,w2,w5],[w8,w28,w0,w1,w3,w2,w5],[w8,w25,w0,w1,w3,w2,w5],[w8,w75,w0,w1,w3,w2,w5],[w8,w16,w0,w1,w3,w2,w5],[w8,w165,w0,w1,w3,w2,w5],[w8,w0,w18,w1,w3,w2,w5],[w8,w0,w110,w1,w3,w2,w5],[w8,w0,w26,w1,w3,w2,w5],[w8,w0,w77,w1,w3,w2,w5],[w8,w0,w1,w34,w3,w2,w5],[w8,w0,w1,w14,w3,w2,w5],[w8,w0,w1,w11,w2,w5],[w8,w0,w1,w3,w50,w2,w5],[w8,w0,w1,w3,w60,w2,w5],[w8,w0,w1,w3,w114,w2,w5],[w8,w0,w1,w3,w19,w2,w5],[w8,w0,w1,w3,w2,w5,w148],[w8,w0,w1,w3,w2,w5,w9],[w8,w0,w1,w3,w2,w5,w73],[w8,w0,w1,w3,w2,w5,w35],[w237,w0,w1,w3,w2,w5],[w52,w0,w1,w3,w2,w5],[w339,w0,w1,w3,w2,w5],[w187,w0,w1,w3,w2,w5],[w341,w0,w1,w3,w2,w5],[w238,w10,w0,w1,w3,w4,w2,w5],[w65,w10,w0,w1,w3,w4,w2,w5],[w65,w0,w1,w3,w4,w2,w17,w5],[w65,w0,w1,w3,w7,w2,w5],[w6,w33,w0,w1,w4,w2,w5],[w6,w23,w0,w1,w4,w2,w5],[w6,w15,w0,w1,w3,w4,w2,w5],[w6,w15,w0,w1,w4,w2,w5],[w6,w10,w0,w1,w3,w4,w2,w5],[w6,w10,w0,w1,w4,w2,w5],[w6,w25,w0,w1,w3,w4,w2,w5],[w6,w25,w0,w1,w4,w2,w5],[w6,w48,w0,w1,w4,w2,w5],[w6,w16,w0,w1,w3,w4,w2,w5],[w6,w16,w0,w1,w4,w2,w5],[w6,w0,w53,w1,w4,w2,w5],[w6,w0,w57,w1,w4,w2,w5],[w6,w0,w26,w1,w3,w4,w2,w5],[w6,w0,w26,w1,w4,w2,w5],[w6,w0,w1,w111,w4,w2,w5],[w6,w0,w1,w14,w4,w2,w5],[w6,w0,w1,w3,w7,w2,w5],[w6,w0,w1,w4,w2,w5,w9],[w6,w0,w1,w4,w2,w5,w73],[w6,w0,w1,w7,w2,w5],[w155,w0,w1,w4,w2,w5],[w240,w0,w1,w4,w2,w5],[w31,w15,w0,w1,w3,w4,w2,w5],[w31,w10,w0,w1,w3,w4,w2,w5],[w31,w25,w0,w1,w3,w4,w2,w5],[w31,w16,w0,w1,w3,w4,w2,w5],[w31,w0,w26,w1,w3,w4,w2,w5],[w31,w0,w1,w3,w4,w2,w17,w5],[w31,w0,w1,w3,w4,w2,w9],[w31,w0,w1,w3,w4,w2,w32],[w31,w0,w1,w3,w7,w2,w5],[w86,w0,w1,w4,w2,w5],[w188,w10,w0,w1,w3,w4,w2,w5],[w33,w0,w26,w3,w4,w2,w5],[w33,w0,w1,w3,w4,w19,w2,w5],[w33,w0,w1,w3,w4,w2,w5,w32],[w94,w0,w3,w4,w2,w5],[w67,w0,w1,w3,w7,w2,w5],[w23,w10,w0,w1,w3,w4,w2,w5],[w23,w28,w0,w1,w3,w4,w2,w5],[w23,w25,w0,w3,w4,w2,w5],[w23,w0,w1,w3,w4,w19,w2,w5],[w23,w0,w1,w3,w4,w2,w5,w9],[w23,w0,w1,w3,w7,w2,w5],[w105,w0,w1,w3,w4,w2,w5],[w120,w0,w3,w4,w2,w5],[w106,w10,w0,w1,w3,w4,w2,w5],[w106,w0,w1,w3,w4,w2,w17,w5],[w106,w0,w1,w3,w7,w2,w5],[w121,w0,w1,w3,w4,w2,w5,w9],[w373,w0,w26,w1,w3,w4,w2,w5],[w123,w10,w0,w1,w3,w4,w2,w5],[w123,w0,w1,w3,w4,w2,w5],[w15,w10,w0,w1,w3,w4,w2,w5],[w15,w28,w0,w1,w3,w4,w2,w5],[w15,w0,w1,w11,w4,w2,w5],[w15,w0,w1,w3,w4,w19,w2,w5],[w15,w0,w1,w3,w4,w2,w17,w5],[w15,w0,w1,w3,w4,w2,w103,w5],[w15,w0,w1,w3,w4,w2,w5,w9],[w15,w0,w1,w3,w4,w2,w5,w35],[w15,w0,w1,w3,w4,w2,w5,w32],[w15,w0,w1,w3,w7,w2,w5],[w385,w0,w1,w3,w4,w2,w5],[w158,w0,w1,w3,w4,w2,w5],[w246,w0,w1,w3,w4,w2,w5],[w159,w10,w0,w1,w3,w4,w2,w5],[w10,w28,w0,w1,w3,w4,w2,w5],[w10,w87,w0,w1,w3,w4,w2,w5],[w10,w0,w135,w1,w3,w4,w2,w5],[w10,w0,w26,w1,w3,w4,w2,w5],[w10,w0,w26,w1,w3,w4,w5],[w10,w0,w77,w1,w3,w4,w2,w5],[w10,w0,w1,w141,w3,w4,w2,w5],[w10,w0,w1,w14,w3,w4,w2,w5],[w10,w0,w1,w11,w4,w2,w5],[w10,w0,w1,w3,w287,w4,w2,w5],[w10,w0,w1,w3,w50,w4,w2,w5],[w10,w0,w1,w3,w60,w4,w2,w5],[w10,w0,w1,w3,w4,w19,w2,w5],[w10,w0,w1,w3,w4,w2,w5,w45],[w10,w0,w1,w3,w4,w2,w5,w9],[w10,w0,w1,w3,w4,w2,w5,w73],[w10,w0,w1,w3,w4,w2,w5,w35],[w10,w0,w1,w3,w7,w2,w5],[w133,w0,w1,w3,w4,w2,w5],[w249,w0,w1,w3,w4,w2,w5],[w192,w0,w1,w3,w4,w2,w5],[w28,w0,w26,w1,w3,w4,w2,w5],[w28,w0,w1,w14,w3,w4,w2,w5],[w28,w0,w1,w11,w4,w2,w5],[w28,w0,w1,w3,w4,w2,w17,w5],[w28,w0,w1,w3,w4,w2,w37,w5],[w28,w0,w1,w3,w7,w2,w5],[w160,w0,w1,w3,w4,w2,w5],[w107,w0,w1,w3,w4,w2,w5],[w29,w0,w1,w3,w4,w2,w5],[w134,w0,w1,w3,w4,w2,w5],[w25,w0,w26,w3,w4,w2,w5],[w25,w0,w1,w11,w4,w2,w5],[w25,w0,w1,w3,w4,w19,w2,w5],[w25,w0,w1,w3,w4,w2,w103,w5],[w25,w0,w1,w3,w4,w2,w5,w35],[w25,w0,w1,w3,w4,w2,w5,w32],[w252,w0,w1,w3,w4,w2,w5],[w87,w0,w1,w3,w4,w2,w5],[w16,w0,w1,w11,w4,w2,w5],[w16,w0,w1,w3,w4,w19,w2,w5],[w16,w0,w1,w3,w4,w2,w5,w35],[w96,w0,w1,w3,w4,w2,w5],[w165,w0,w1,w11,w4,w2,w5],[w0,w199,w1,w3,w4,w2,w5],[w0,w30,w1,w3,w4,w2,w5],[w0,w266,w1,w3,w4,w2,w5],[w0,w88,w1,w3,w4,w2,w5],[w0,w18,w1,w3,w2,w5],[w0,w53,w1,w3,w4,w2,w5],[w0,w109,w1,w3,w4,w2,w5],[w0,w269,w1,w3,w4,w2,w5],[w0,w136,w1,w3,w4,w2,w5],[w0,w449,w1,w3,w4,w2,w5],[w0,w450,w1,w3,w4,w2,w5],[w0,w57,w1,w3,w4,w2,w5],[w0,w202,w1,w3,w4,w2,w5],[w0,w68,w1,w3,w4,w2,w5],[w0,w68,w3,w4,w2,w5],[w0,w137,w1,w3,w7,w2,w5],[w0,w26,w1,w11,w4,w2,w5],[w0,w26,w1,w3,w4,w19,w2,w5],[w0,w26,w1,w3,w4,w2,w5,w9],[w0,w26,w1,w3,w4,w2,w5,w72],[w0,w26,w1,w3,w4,w2,w5,w35],[w0,w26,w1,w3,w4,w17,w5],[w0,w26,w1,w3,w7,w2,w5],[w0,w456,w1,w3,w4,w2,w5],[w0,w125,w1,w3,w4,w2,w5],[w0,w457,w1,w3,w4,w2,w5],[w0,w58,w1,w3,w4,w2,w5],[w0,w58,w3,w4,w2,w5],[w0,w459,w1,w3,w4,w2,w5],[w0,w77,w1,w11,w4,w2,w5],[w0,w77,w1,w3,w4,w2,w17,w5],[w0,w77,w1,w3,w4,w2,w9],[w0,w77,w1,w3,w7,w2,w5],[w0,w139,w1,w3,w4,w2,w5],[w0,w271,w1,w3,w4,w2,w5],[w0,w78,w1,w3,w4,w2,w5],[w0,w78,w1,w3,w4,w2,w5,w9],[w0,w460,w1,w3,w4,w2,w5],[w0,w461,w1,w3,w4,w2,w5],[w0,w1,w40,w3,w4,w2,w5],[w0,w1,w40,w3,w4,w5],[w0,w1,w278,w3,w4,w2],[w0,w1,w280,w3,w4,w2,w5],[w0,w1,w69,w3,w4,w2,w5],[w0,w1,w168,w3,w4,w2,w5],[w0,w1,w14,w3,w4,w19,w2,w5],[w0,w1,w14,w3,w4,w2,w17,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 765) (nx := stop_x_7) (decHints stop_P 18268 [0x1e0771e080e036e0,0x7a3df0e050e022,0x1f2e91e0b14fe03b,0x5e0b0f0df0b1e3b1,0x2dfcc2df46441e3b,0x1ad2df7e4044b0fe,0xf3e412f4a3f41c41,0x3b11e493f0e44a0d,0x7c1e4ab405fdd13b,0x33df3b3b3e422f44,0x83b03b23b23b03b3,0xb73b23b83b33b33b,0x3b4a3df3b3b23b73,0xb9b4f2f7c03f7c0e,0x4a0df4abc3fab449,0x49b9b41e3b41c1c4,0x1e3b41c1c44abab4,0x1e3b92f0e4b3f2e4,0x5e3b82f0e44a0df4,0x770ea16e1df0ea71,0xb710ba212a0b1661,0x1df15151a17a3132,0xb2ea11ea142faa2d,0xa1a1a60ea1e6a2b2,0xba6a6aa62e1a12b1,0xfb4f6aa6a11aa2b2,0x662b2b644f2b11d3,0x1b1b11b1b31180f1,0xdf981899c11b1b13,0x1542df79c2b31922,0xf151519c1332b2b7,0x11b1b11b9c1b832d,0x2b191911e1b97e1b,0x9c1b1b2e12b2b19c,0xe1b8c1191e2b0e1b,0x2e1b44f2b112b2b1,0x98189911b1b111b1,0x1779931899199819,0x1515591918b392b7,0xb0f99083dff73df9,0x192b199191919191,0x2b1e91b91b991b2e,0x2b1b991b91192b99,0x2b91b0e91e1b2b99,0xb1bd3fb4f11ae0df,0xdf2e01cc11b1b2b2,0x80e033e06b2e08f3,0x93df00221e0771e0,0x941e0b16fe03b00e,0xd0df0b1e3b13f0e4,0xe0b70b1e3b5e0bc,0xa0e0b771e0b7e1df,0xb30b70b0e6a0e0b,0xdf0b50b50e0b70b3,0x21e0ba0b0b0e21d1,0xb60e0b60e22e0b2,0xa62ea2b2ba0b220b,0x20b20b20b20ba60e,0x2b8b2bdb8b61e266,0x80f80f662b2b654f,0x2df99c932e1b31b6,0x32b0e1b9c911f991,0x2b72b642df7e3f2b,0x5f59501f13f9332b,0x1b82e1b0e8732df1,0x98891e1b0e83e1b8,0x901f90e2b33f2b2b,0x2b0e1b23f1b1b64f,0xb1e81b1b898982b8,0x11e05e1b54f2e2b1,0xe05c2df41e07f2df,0xd4005e2dfa004094,0xb82e001f4b040508,0xba0b22bb0df81b1,0xa0e063b3b60020b,0xdfa64f9dd6e001f,0xfbe01b8e0600aabb,0xcfe09e64e060ef2d,0x9a2e61e1b91b1e60,0x9779932b6e81b85e,0xdf95950e98b392b7,0x2e92b0e92b8e8e73,0x8e81bae891b0e91b,0xb8b2b8b8b2b3e81b,0xbcccc1b1b2b2b1bd,0xeb3df0b004094e01,0xe05cb0690df0b00,0x81b83bee03b1e0cb,0xe0b20b2cb215f91b,0xb3b6226000b0bcb1,0xfb3df0b009094e03,0xb0cb3e04e0df0b00,0xf93bee03b0e93dfc,0xb1bcb1b81b89801,0xe0b20b2cb20b0bcb,0xdf0e062263b3b000,0x9090e06b0e09f3,0xf05040fa000c3dfa,0x3df01f1e0551e001,0x1f001f2e04b04b,0x801f97b0e0201f7e,0x1fa1b01f1b81b89,0xba0b20b201f2aa,0xfbe01bae063b3b60,0x602fe026b4e0f93d,0xb9962b1b63b01fe0,0x61b3b1b3b23f1b91,0xe3b63b6aa6a0e0df,0xe0220070e02bbe02,0xeb3df0e0fb3df0,0x92b991e0b618fe02,0xb5f0b63b3b6e3f2b,0x63b3b660b221e0b,0xb1e0771e070e03be,0xdf0e0fb0e0cd3df0,0x60afe027e02001e3,0xb633f2b92b991e0b,0xb61e0b74f0b62b2,0x801fe061d1d660b,0xe0221e0721e080e,0x8fe0200a93df0e05,0x2e21e8e5f2e81e21,0x265b5b0a1e3b1e2a,0xe700b25b25b00b06,0x5b35f5b0e6773730,0xbaa0b0e75b5bfb0e,0x684fab7fa0e61e70,0xc0b5e75b6a06f5b,0xe75b60b0c5b60c0b,0x1e745f761e76f5f6,0x65b16f5b66767766,0xf7ba466265d4745b,0x427b0b4a7b82f4d6,0x565743434740b7b2,0xc43ca2f43cf3c41e,0xbbf5b65651e43c43,0x32fd7fc7f031df64,0x80f61e542b2b4b2f,0x42b2b4abf680f26f,0xb63e5680f80f61e5,0x80e1b31b2e565642,0x2f4a12df7b9c431b,0x7b8487b13f49c7b9,0x1b534747434822df,0xf3e1b51b59e1b1e5,0xdf2b4cbfe7f08ff7,0xf1b1b1e52b42b831,0xe542b2b40e1b731d,0x51b51e1b3e51e1b1,0xb672df7c7b003b2e,0xca31df0e07b3b7c3,0x220e07c7c372df7,0xcbcb20b0b28ebeb8,0xe1b7c4d0f0e7c11,0x61df5b7c621f47c,0xf47c0e57c4667c5b,0xe7c667c0e3b7c67c,0xfd0f47f1e7cd0f0,0xe7f47fd0f18f57fd,0x223bcb11cb32f57f,0x682df0226003b646,0x48782df040e24004,0x4cf40e5420b0b284,0x4644641b1b4557c4,0xd0f38f6640e3b465,0xe50e428fe31df4ab,0xb4b4b7b003b0e544,0xffa2df0e07b3b4b3,0xb28ecec802200f2,0xd0facac10f10f20b,0x5b641b1b47c7cd0f,0xf7c63b3b6455465b,0x58f6bf68fd0f7cd0,0xbf48f52f52ff31df,0xfacac10fb2f6bfc,0x46003b6b163b43b1,0x44fe2dfcc2df406,0xf42e56e4044b06b,0xe466441b1b41cf4d,0x6610e3b16546a2f0,0x478f88f0e50e4ab4,0xbf60e540e54540e5,0xb03b07b3b7b03b6f,0x63b6e63e1b07b3b7,0x1df7ca8f7c6565be,0xc1e6c8f0e61e1bf3,0xf1e61e1b78f7b7b7,0x8f1b1e628f7b7b98,0xb003babf2e61e1bb,0x7b3b7c3bf13df7c7,0xbeb8022007c7c0e0,0xc11fc91f20b0b28e,0xb7c641b1b46bf0e7,0x4554667c5b161df5,0xd0f7c667c0e3b7c6,0xdf0c0df0c0df3e7c,0x6f38fd8f1a0df1a0,0x191fc7f1a0dff7f3,0x3b43b646003b91f1,0xe044623df7c40e06,0x4d0f42e56e4044b0,0x61df44641b1b4ebf,0x6640e3b465466443,0x1e57c7c40e544ab4,0x3b333df7b3b0e54,0xb3b03b4b00e3b7b0,0x17b3b7b3ba3b93be,0x41df7bd0f7b3b3b1,0xb621f47b0e1b7b44,0x50e67b5b461df5b7,0xc2cf667b0e53b665,0xe3b0e43c7c49b9b7,0xb7b4e3b113b2e7b1,0x7b3b7b3b7b3b07b3,0x7b3b7b3b7b3b7b3b,0x9b9ba31df9cf1e3b,0xf7b1e3b0e43ce8f4,0x641b1b47bd0f7b0c,0xb0e53b6655665b5b,0x3b7b3b3b1e7b667,0x3b226003b04033df,0x4480040e240e0622,0xc09f40e5420b0b28,0x46f454ab18fd8f47,0x4644641b1b45598f,0x40e5446640e3b465,0xe5455be0df545455,0x3b27b3b03b7b00,0xb0b3b93b7b1e3b7b,0x1df7b3b3b7b3b7b0,0xb7b3b3cf8f7b7cb5,0x665b5b641b1b43b3,0xe7b3b3b446556655,0xb3b7b3b3b7b3b3b1,0xb807b3b7b221e3b4,0x3b7b3b23b0c283b7,0x6cf341df7b7b7c3b,0x3b3b443b3b7b3b3c,0x641b1b7b1b21f47b,0xe7b6556655665b5b,0x3df9cf03b7b3b3b1,0xe02cf03faf3df13,0xb223b227b003b022,0xb0b2820f20f8007,0x7cd0f7c2d2dcbcb2,0xf57f29fd0f6bfd0f,0x4d0f57f7c7ca8f19,0x6455465b5b641b1b,0x7f57f08f47f63b3b,0x3df7b94cb2d2dcbd,0x8487b9497bb3f423,0x481b31b21f48497b,0x36f1e51b53474743,0x21f21f448f47f47f,0x5ce0df4ab49fab44,0xb8f1bcc39fcc1b1e,0xe54abab4421f21f4,0x51b51e41bcccc1b1,0x2b521f1b421fcc1b,0x2e51b51b42b1b3e5,0xe3b03b02e3b03b,0x1e63b3b63b1e1b3b,0x7c56b53b3b53b03b,0xcc1b1bcc58f7c19f,0xc7c5bf67c8cf5bf6,0xc1b1bcc0e688f1c1,0x1c1c46f65bf5bf6c,0xc62b1b61e3be31df,0xb731df1bcc1b39fc,0xbf61c5bf61b3b1b3,0xb3b51e3b63b626f5,0xb433dfe8f0ab3b53,0xab26cf0ab07cc3fa,0xab32b32b7ab0f8f2,0xdfab75b75b35fab7,0xc29f7c0efb0e6bd3,0xb0e6ab2b2bab68f7,0x67c8cf1d6abfbfba,0x5b5cfab2b2babc8f,0x1d6abfbfbabdbf5b,0x49fab2b5b2bab61d,0x2b2b6831df2bab2b,0x2f5bab5b261dfab6,0xfb6fbfb0e65b5b6a,0xe3b333df3b03b6,0xb83b03b23b23b03b,0x3b73b23b83b33b33,0xbcf7c2e502e523b7,0xf4dcc4c4ccc59f7c,0x590df4d7cccf590d,0x4c4cccacf2e3b1e5,0x4d590df590df4dcc,0x54ccc4ccc1e3b1e5,0x3e51e3b3e51e3b3e,0x200e3b533df3b03b,0x502e55e25e802e20,0xe269f221e81e22e,0x1e55e2dcf2e3b1e5,0x51e23e51e83e57e2,0x90b62dfeb90303e,0x890e3989880e9339,0x3b967b93390e7938,0xb009906693bc52df,0x5ebbbaaeb9eb04b4,0xeb9eb0e97b4e97b5,0xe3989880e91e7b99,0x63d93390e7938890,0x303390906690e3b9,0x999b4e92b3dfeb90,0x99eb4b04b00e9090,0xbb7dbceb9eb0e9eb,0x2caebaebae70dfeb,0x7b9030995eb57d2c,0x882e9339090c62df,0x883390e7931e8389,0x90e280099063b3b6,0xb557b20b0b287b00,0x887b87b1e84e9887,0xa04fe04b000e7b8b,0xe0dfa19194e052e0,0xfe0122f179f1aa17,0x7b1e01ea1e91ea0c,0xb1b5e0661e0e03df,0x66005ba00c4f9001,0x6600ff2df3b004b0,0xb20b0b289982e07b,0xe07b0e0a2e07b557,0xb7ba7b997b9007b2,0xe06b0e0bf3df0e07,0xdfa00b0f9001b1b1,0x3b3b004b066001c3,0xdf1e03b3b1e06600,0x7b07b4e0fa3df0b3,0x898991c93e01c0e0,0xc50e1c0b20b2a1c9,0x31e8389882e90051,0x63b3b6883390e79,0x1b3dfec903033909,0xe898890903e989,0xb87b0e8ec888b202,0xdb0b20b28b2db8b7,0xe0885ec57d2c2c0b,0x71e0771e00f3df3c,0xe02005d3df0b1e07,0xe027e060e08e3df0,0x11991e0b1e0fb06f,0x3e0b11fb0b1e9fb9,0xe080e03be01fb1fb,0xf0e050e0221e0761,0xdfe050e020e0e93d,0x62e089f5e06001b0,0xe60b6e61e1b91b2e,0x120c0101215d1015,0x11f3df3fb77100b2,0xb61771c1f7fb2e73,0xb1a165bfb19e3dfa,0x11fb117a0f771710,0xb5e75b1471df199f,0x4e75b0b0c0b0c110,0xb5e71fb2e7fb7711,0x5872df110051ab15,0x11472df110e0151,0x2dfeb1100112210e,0x12211a0b11881127,0x11b1b11cb0e1cb0e,0x115b5b112d0df2c1,0x3b11ecf110e51166,0x11cb0e16611771df,0x1cbf1f1e10ecbf1f,0x4b54b4bac005cb2e,0x200ac0b2df0e0ac5,0xaceccb2dfecac802,0xeac22ac0e0bac288,0x1b1b2c11cbcb10f0,0xb6ac55ac65b5b62c,0x52fa9fcb1cb163b3,0x2eac10f53facac0e,0x515123df1100510f,0x1001122100110e01,0xb118811d13dfeb1,0xac0e1fc0e122110b,0x66115b5b112c11b1,0xf1e1cb1613b11551,0xf1e124f24ff0ff0,0x3dfcb091f2e191ff,0x220e0cbcbcf3df83,0x800cb52522cb0050,0x88cbcbc73df20fcb,0x2dcb22cb0ba0bcb2,0xadcbaccb1cb1cbcb,0x2c1b1b2ccbcb11cb,0xb3b6cb552d65b5b6,0xbadcbcb14f2d2d63,0x1a33df101cb2dcbc,0x30e6106212601016,0x70e617766312f3df,0xfb614d3df5b0e617,0x2b12b1a9f1ad10e6,0xe5b1e2b6162e10e6,0xfb2e2b1e6fb11fb1,0xb5b0e62b662b2b11,0x10e65b1e65b5b11f,0x904b4b006606fb66,0xa1c6b0f91c0e1b1c,0xb63b3b661ca3c3df,0xdf3b1c661c06b6b3,0xf1c9b0dfe71df4a3,0x9f3b7b3b13b1b71d,0xcb9f3b3bd71df3bc,0xdf3b3b2cfcf3b1c1,0xdf3b3bbb1c1cb90,0x3b53b51c1e3b1c9b,0xc81dfa28d8d4110e,0xe4a4a40f2dfec2df,0x9e2df8e2df681df2,0x81df4b81df981df4,0xc10b4fbfb1781df8,0x4d81df1740b10c40,0xdf15b4aa171181df,0xb1a1a15b193f4e81,0x1df1fba1fb1a1419,0x1a44a9b4481df1a8,0x1581df45ca5ca4a1,0x714149b49b4d9f41,0xa0b3e7c1f7e740f7,0x66fa8dafba1e70ba,0xb0c0b0c0b1e75ba,0xb1e756f2e75b0b0c,0x1df373315ba2ffb5,0xe7177a71317373de,0x2123317311e74e31,0x1df15151310e30b3,0x1a1a163312b331bc,0x1e32b12b2e1371e3,0xb3e311731e2ba11a,0xa77337370e312b12,0x1e70e272e37221e7,0xe30e2733a0e3a0e3,0x60e32b0e38b35350,0xe2b1ea72e30b220b,0x20b20b20b31e2331,0xe31e2b375e37320b,0x4e7b12df77237370,0xf0e31e753572e373,0x50b32320e3a0e37a,0xbdb60e32b0e3531e,0x2b1e572e373db8b8,0x51e2b1e572e3731e,0xe53370e3732e5753,0x2df4a1df737d2f31,0xa1df73a1df56f7c1,0xba1df75357a1df78,0xdf32af35a1df32b7,0x32b35756a1df39a1,0xaff9faa1df1af2b,0x1e52b44f86f2b1e5,0xe31e52b54f3af2b,0x34e7852df7733737,0x3c1df0e30e67664e,0x3e30b32320e3a0e3,0x8bdb633ac1df3535,0x69b7b7b9b1e3db8b,0x8b9b1e30e6ea1df6,0xf0e67e3731e68b7b,0x2a72df2a2210e6c0,0xe2a21a0baa121727,0xa0ba0b0e2a0ba0b1,0xe1df30e210e20b21,0x151552121770e212,0xf0e217c1df6c1df2,0xaf60e210e1df8d1d,0x1a2e1a1a12a1e218,0x8b8b3e211a2e2a2a,0x2f1ad1e8bf9f8b11,0x5ca0b22720c0e213,0x40b40b0c2e2a0c0b,0x5c0e20c0b0c0b525,0x570e230e20e5a0e2,0xc260e29d1df0e252,0xa5ca1e54a8b41e25,0x3e51e22e5251e25c,0x725b0e21e58b48b4,0xb1e2a5b0b5ca0b22,0xe21e60e22b0b2b0,0x23e1df34e2a0e25c,0x5c1df25250e2771e,0x5ca7ba1e2b1e2622,0x61e2b8b2b6be21e6,0xba1e0b70e0b70b5e,0xb0e23e0b20b21e0,0x30b30b71e0b0e21e,0xb5c0b50b50e0b70b,0x20b0b60e0b5c0b60,0x20b20b20b9ea2a0e,0xbdbdb8b20b20b20b,0xdfdb8bdb8b0afdb8,0x178d74acb2fac2b1,0xdf4afa128d24715d,0xb1df18d40f2dfec2,0x1df458d51e4a4a44,0x210b40e55b1df46b,0x5a5713431740b124,0xa16182f4ad1df164,0x1df12e5a5419b1a1,0x1e5a54a9b496f17b,0x59b49b43e55ca5ca,0xf5baa66765b0e61e,0xe2b1ea5ba5babf2d,0xb62620e642f6e61,0xf65650e6763630e6,0xba1e2b1ea0e6fb1d,0xba1e2b6a2e696fa7,0x2ba6f2b6a1e65ca7,0xb716abf4e62b661e,0xb170b70b323df0e0,0x220b0b10b0ba0b10,0xb2211e0b0e23e0b,0x10b170b3130b710e,0xbd1df0b616af1515,0x10b0b212a260b0b1,0xb20b0ba1a2e1a1a,0xb20b5c2110b0bdb2,0xb8b1afdb11db8b20,0xa771c7f1b6fdb8bd,0x11e7cdbe7a77140f,0x7710b0b212a0b177,0x615d151512177313,0x10b1a16aa1cd1dfa,0xaa14b1df0e1a1717,0xba0ba110b1e75ba1,0xb1e73a1df71177a0,0x7a745daa47113c15,0x4a1a4723df0ea121,0xe5a4a45a51e4a4a,0x3134710ba212a0b1,0xaa1dd1dfa615a574,0x1a1a3e541a1a1a16,0xb43e51ea1e54aa4a,0x33df6a6611e59b49,0xb2ea12ea1617676c,0x661a610e6a2e61e2,0x4e1df30e610b6212,0x1df1515161776631,0x12b12b1a1a10e69b,0x11a1e2b0e616a61e,0x62b2b11c6f2b1e6a,0xa0e7a77a5e71612e,0x3df0e740f7e7a0e7,0xa0b0e7043df0e724,0xb2ea4af2ea1e70ba,0x2aa2aeb1df0ba0b5,0x73730e70b0bfa1df,0xd1dfa6a2a5a50ea7,0xba0ba0b1e760eae,0xb1e74a1df2e7a0ba,0xe20e7a775b3cbb5,0x1e70e21e7270e277,0xb2a20e0ba0ba0e0b,0x73733e75ea1e70b0,0xb60b0c0b50b50e27,0xb72727760e0b0c0,0xe720b20b0c20b20b,0xb3cbb5b1e77a1df2,0x20b0b71e0ba0b0b5,0xb5253e0b20b20b1e,0xba221e0ba0ba4e0,0x70b0e52ea2e54aa4,0xb60b52570b30b30b,0xb20b60e0bfd1df0,0xb43e520b20b23e52,0xe0ba0b0b1e59b49,0xe0b220b66760b0e6,0x66a6a3e60b660e22,0xa661ea1e2b0b220b,0xe6763630e60b2e6,0xb20b0e21b1df6565,0xb220e60e20b20b20,0xe7a775e61e2bdb2,0x2e70e23e7273e272,0x2e20b20b2e2b63df,0xb2e271e25ea1e70b,0x520b0e230e276e20,0x2e7220b0e260e252,0x5b3cbb5b1e78a1df,0xe272a2e2aa0baa0b,0xba0b0e2a0ba0ba2,0x7de29ea20b3e2a2a,0x60e25252a0e230e2,0xbaa1df2e8b22a0e2,0xdf77add7f2dad1e8,0x8bdb1e75758e7d33,0x1dfc6f1e51e7db8b,0xdb1e51e7a6fd3f9c,0x71e53e75758bdb8b,0x37372e34e7e33df7,0xe3731ea1e70e372e,0x1e2b9baf70dfa373,0x3234c1df30b2e373,0xb8ba8ba0b1df320e,0xe6f3375e371e31e2,0xb332b0e360e35353,0x1e31e20e75c771e2,0x31e21e70e272e272,0xb9ba5cadb2e2a21e,0x5e37323de23221e2,0x2b0e260e25252db2,0x2e7043df771e2b22,0xb676e6766e7b63df,0xfc1df0e61e70baa0,0x1e65b1dfa7ba66a6,0xb260b620e61e76a,0x631e60b1e60c0b0c,0x2b2e73676765e1df,0xe65d6565621e6766,0x4143df5b46031df4,0xe61e45b45b45b5b,0xe65b6656526765b,0xb2b42b1dfadadb6f,0xe566a67d1df0e642,0x642b2b40e69af661,0x634e61e5260b620e,0x565e5651e63e5367,0x671e68e7243df775,0xba1e70baa0b2e677,0xaa6aa5ba66b1dfab,0x1e75b5baaed1df5b,0xb0b5b0b60c0b0c0b,0x25b0b0b25b0b0b60,0x1e760e76ba1df2e7,0x5b6bbf0e5b630e73,0x43dfaa0e7562650e,0xe69d2b2b3ea66fa3,0xaed1df80f7a6a5b1,0x2b2eadc1dfec1df7,0x6a67b1dfa1ca9d2b,0xa5ca5c2b2ba2e6aa,0xa25c0ba6aa5ca65c,0x1c2b9c1df9d25c0b,0x62b1e1df2b686f2b,0x2b79d32b79dea1df,0xaf626f80f1c9af63,0xc82f80f51c3d1dfa,0x2a0c0b5ca0b0ea51,0x5b60e28b0b2b0b1e,0x2ba1e20c2e27260b,0x26a5c65ca5ca8b2b,0xb8b4e267e25c2e2a,0x62b2b63af2b8b2b8,0xdf2680fbd632e272,0xf7720b250e2525d1,0xe764e3734e7543d,0x2c3df372e3737376,0x7d9b72e3db8b8bdb,0xb62b1e1df2b69b7d,0x9b1e3735af2e3a32,0x30b362b2b68bdb8b,0xb64e363e37320e32,0x536d1df32b62b7d2,0x58e740f7737350e3,0x1e70baa0b1e7573e,0x51e75ba8e1dfa1e5,0x1e73e55b0b0c0b1e,0x5e23e56e271e21e5,0x25ba9e1dfa1e51e8,0xe51e83e51e21e51e,0xb1e33e56e371e31,0xe31e1b1e51e30baa,0xe51e33e51e1b1e51,0xaa0b5e377e371e31,0xe1dface1dfa1e30b,0xb8b0b1e361b1b6b,0x1b65e37361b1b68b,0x3e58e7643df7761b,0x1e51e70baa0b6776,0xb3b61e51e763b3b6,0x48441e567763e560,0xdf4b401f2dffc2df,0x3e4112d2df044ee2,0x948c43d4dd400f49,0xf0e433470f413314,0x111b44c1b443181d,0x1e4949b4491e4ab4,0x841e0811e02e49b,0x8c0405040a04b4e,0x8339b38892e09b8c,0xb4c1b00277a7229b,0x42e09b042e01b9,0x4e0aa9ba99b9b9aa,0x551e08c050a0a04b,0xb4e07b08c088c1e0,0xaa28c5e090e09b09,0xa93d33d3838983d9,0xb007a7272dc2aadc,0x70e02ae01b4c4c1,0xe08b0e08b0e070e,0xe03be029e060e02b,0x1df7375e372e3739,0xf1df8811e2b5e7ee,0xeb1813838b72df85,0x81e8b3f1df2e81eb,0x9c81f1febf1feb0e,0xe81742df70e810e8,0x2df8151558181330,0xbfc32df0e81eafd2,0x89c1e811b1b0e810,0x19c2e18b8b19c8b1,0x114f1df888b1e89c,0x8bf9f8b118b8b3e8,0x86d0e81e7f1f1f1e,0xf2e88c48f1df4883,0xf404f45851e49f1d,0x59c0e8f12df0e804,0xe858530e870e80e,0x7f1df81b0e8d32df,0x8b48bbf1df8b41e8,0x804f8caf1df8c1e5,0x43e51e82e5851e84,0xb4b2c0031e58b48b,0x2200990e0934b34,0x53fec8820b0b28ec,0x893891e898810fec,0x4c1b455437730e83,0x91e8998991e891b9,0xc0e8ec0e88b88b88,0x2dfec39db8bec8e,0xec20f9df1df93ec5,0xe88bdbdb8b98899,0x9c90e853fec53fec,0x1df938b797db399c,0xc1b9daf8c5958cef,0xc91b8c11f9e32df8,0x9102dfdb989c0e89,0xf9ff1df9ac9a5f8b,0xf898a5f953f9002d,0xba5f8b89898989a5,0xdb8bdb8b0afdb8bd,0xb18343accbfac53f,0xdffc2df408480036,0x455044b06b0441f2,0x988455dd400f452e,0x7334881334331884,0x9b11b44c1b543774,0x9b9b40e50e4ab441,0x9b40e570f52e4544,0xd13440e590f549b4,0xf02df702df184316,0x4f6f4a02df4baf14,0x500f400f4570f51e,0x2df18481ef1df40e,0xd9f471333a0df451,0xaf11b459c53156f7,0x1df117f11b192f4f,0xdf41e02dfab41ff,0xf1caf12e59c543a,0xf1e507f54abab40,0x90f500f64fd02df0,0x5ab4ab42e53a0df5,0x393423df9eb0031e,0x10090e2800990e09,0xebf0feb8820b0b21,0x381389881898891f,0xb45543390e7930e8,0x99819190e81b94c1,0x8899865f1e865f88,0xb8eb81810e88b88b,0xeb712dfeb31db8be,0x12df891ebeb19c13,0x8bebdb8b212df984,0x881f0febf0feb0e8,0x2df79cdb31a5f9c9,0x1519c1339c8b7184,0x42df9c1b1112df15,0xc98189c81b9c9c10,0x9c2e19c8b19cdb19,0x2a0df92a0df899c1,0x9897f1df81127f98,0xb1afdb112a0df8b8,0x31f7f1f0fdb8bdb8,0x11e39ae39c3319c3,0x1402df981899c133,0x812e31942df39c33,0x1b9c1b1b16d15151,0x3191912e1b1442df,0xb1baf0e19c13319c,0x1e1b8c1191e31b11,0x1b11b1e32af31133,0x940e083438480031,0x55044b0e044823df,0x845550f450f452e4,0x4388433133488198,0x11b44c1b543340e7,0xe499440e54494419,0x5455eb4eb40e5953,0x12dfeb181346d431,0x5951e4948c49c148,0x899c10e550f450f4,0xdf79c431202df981,0xb159c5339c471c42,0x11b9c9c1142df9c1,0xe549c419cab41919,0xe549ab49c19c19c3,0xab4ab43e58c98c91,0xf2e39c339c3e31e5,0xe31b3343f5e3943d,0x2df3320feb20feb3,0xeb2c812dfeb0e3d1,0xeb1e1bf02df702df,0x1df2c8eb82c612df,0xc5eb52c6deb5e3df,0x2c2c20f1e35e1b82,0xa1df2e31e1b8f1df,0x3943df331e1b1e35,0x83e3830e8330e80e,0x2df99c90e31b330e,0x12df9df1df99c903,0x122df3393f1df882,0xe31e1bf6f92c90e3,0x83e3f42df3222df3,0x8335e1b6d2c5950e,0xf1df898022df9383,0xa1df2e380e1b81b9,0x800804901e1b1e36,0x40e280e0822822,0xf475f45820b0b255,0x4549899889499451,0x730e83843840e855,0x841e81b44c1b5837,0xb80e5858484880e5,0x9420f44554559b89,0x8722df841e86d434,0x75f45851e4022df9,0x9c9232df99c475f4,0xf1df8827f9ef1df4,0xe0df49622dfab494,0x5f9422df907f2e5d,0x4585347474340e57,0x5f13f494f522df1b,0x98983e54898441b7,0x1e31e5ab4ab43e58,0x1e30e81e3833e838,0xdf2e89c2e8412df8,0xc8c0e3c22df33302,0x31e81e1ba02df2c2,0x3881b5e8722df2e8,0xe858586d0e830e8,0xa1df2e3881b0e81b,0x920f20f91e1b1e39,0x1e8bf22df2e832e8,0x814f20f14f20f0e8,0x32df8b98a5f3e89c,0xdf917f92d98b8b94,0x3ae88b1e814f9332,0x5858132df0e870e8,0xe8b88e5f0e81b0e8,0xf2d14f1e8baa1df2,0xe3a43df3032d08,0x70e373e303232303,0x31e960e32b0e3733,0x2bab9fb90e372e37,0x8b98b92e72e3731e,0x3771e370e3731e2b,0x32df73370e37371e,0xbb0fbe1b1e2b5e76,0xf9c1b1b30e1b34e1,0xf2b2b002df9c332d,0xaf1c1c9c0e2bd42d,0xf1e2b2e1b9c1e1bc,0xe1baf1df1c1c422d,0xa22dfb22df1b23f1,0x2b8cf1df11f4c84c,0xb72b32b1e1b86f2e,0x1b731df1e1b72b32,0xf4c54c932dfa32df,0x81e1b9c1b1b51c92,0x8381e1b0e82e1b2e,0xe42df2b2b1e81b2e,0xbd02df8cbd8c0e2b,0xe8012df2e89c81e1,0xe1b3af2e2b4e81b7,0x32df81e1b72e8381,0x12df381b850e858b,0x122df3c22df39c3d,0xb32b30e7532df373,0x3102df9c432df9c2,0xf2be02dffbfb9c0e,0xf77322df2b9cd42d,0x1dffbfb622df6f1d,0xdf2b33fe42df2bbf,0xb56f7fb7b42dfa42,0xb831dffb2b7f5f72,0x52df9c1e33e59e32,0x3252df33052df9c1,0xb1e51e31e1b1e50e,0x21e81e51e33e51e1,0x352df3e21e83e55e,0x1e51e21e1b1e50e2,0xc0031e51e23e51e2,0x990e0934b34b4bc,0xcec20b0b28ec0220,0x32e891e82b2dfeca,0x963b3b69b97b9377,0xb88ec8ec882e90e8,0x9b34310f452dfdb8,0xb2df49b313013df1,0x4b4b009b0d2df0e,0x7b0e45544aa49b9b,0xb7339b833898897b,0xd52df3b9b6993779,0x7b949be0f4669b3b,0x9b9b99dd552df7b9,0x9eb0033e9bdd49b4,0x990e09393523df,0x20b0b28eb0090e28,0x2e891e8a13df11eb,0x969b97b93390e793,0x90e86693be52df3b,0x88eb8eb88990e82e,0xb00391f752dfdb8b,0x990e09393843df9e,0x544aa49eb04b4b00,0x9383389880e90e45,0x2df3b969b93390e7,0xe97b949946693bf5,0x9901e9b94eb4eb2,0x9393c63df99b003,0x5420b0b289b0220e,0x732e84e982e98845,0x93b062df3b968837,0x889b89b8890e8466,0x7bb43df00e9b8b,0xbbbaa7b3d7b04b4b,0x553557b37b37b557,0x262df99d83df7b7b,0x52df7b9b7b97b93c,0x898952df7b0e97bb,0x7b38387b87b7b87b,0x7b30e7b3c7b97b93,0x7b67b7b9977b7373,0xe600e67b3bc0f3b,0xdf6e61b6600e6060,0xdf661e1b2e966b83,0x2df9b52df90e6362,0x98c91e61e1b0e655,0xf1b1e68c3b3b98c,0x2e61b81b1b82e1bb,0xf3ba52df1e6ea1df,0x61b7e6c0ffcf3bc0,0xf752dfc0f66c0f6e,0x661e1b452dfe2fe2,0x9b7b7b9b0e6462df,0x2dfc0f3bc0f3bc0f,0xb7b7b9b1e61e1b65,0x1b1e6c0f3b3bc0f9,0x1b1b8c0f82e1bc0f,0xf2e6c0f2e61b1b8,0xe3c43df3030e6c,0x70e373e303232303,0x633c83df0e3fb0e3,0xe0f9262df94e31e9,0x1e71e30e6362df66,0x7e372e31e68b98b9,0x2df3e61e7162df76,0xdf1e33e59e30e646,0x2df662df962df862,0xb1e50e3a62df3376,0x3e51e1b1e51e31e1,0xf2df4b40e01e51e3,0x4fd2df40e05e4112,0xd62df0122104b4dd,0x40020c0e42248448,0x444b411cb4e62df,0x201fe03e4000e404,0x817fe0550e055f,0x811881e21e022e02,0xe2a211221e84f1df,0xbfccb118f1172df1,0xf3f4cb0e1bcb4cbc,0xcb06066cb0e5bcb6,0x466cb0cb0ea3dfcb,0xcb6e63df4cb0e5cb,0xbcb66cb3b493df3b,0xccb0fc0cbfccbfcc,0xdf20200ecbe1fcbf,0x1fe1feb8eb8cb172,0x17ccbadcb0b20b2f,0xb1b112d1e1cbcb0e,0xc3df5b1137fcc111,0x73df110e51166114,0x5101066113b3b110,0x1f0e1373df110505,0xa1fa1fe2f101011a,0x12120101011a90df,0xf1eb11818e2fe2f1,0x1a10b1121211662d,0x1e804fe217c1e1cb,0x72df4b0e2e72df22,0x81e21e1bc72df4bd,0xe20b1df2e21e832e,0xe200220b2001e1b1,0xe20b0e20e070e233,0x20060e20b0e20b0,0xa0a0a00e270700b0,0x7002200220270a0,0x1df8e7202022020b,0x2df2e7082df2e76f,0xbdbf282df5b1e718,0xdf4b44e06b142425,0xe05e4556b0442f2,0xe21055dd40e2df4,0xb2248448582df01,0xb4c82df40020c0b4,0x50445050444b411c,0xfcb4b2620e541e50,0xb4b0664b24b2413d,0x6aa691b1b0e4b04,0x64b3b003df3b4b60,0xdf0cb0e24b04bcb6,0x420b0b289b9b8482,0xb0cb0cb2e4b00455,0xf8c007b04b04bcb4,0x228fcb5ccbcb8c04,0xe282e20224b204b2,0x2080802201e20e03,0x4b01505101e204b2,0x102204b2080804b0,0x811881e24b04b010,0x25c211221e87f1df,0x3df4138f1382df1e,0x44641b1b455fc4d4,0x23b2e93df442626,0x43b593df3b465406,0x2df04abcb382df66,0x42044cba82df40b8,0x548480e54289f402,0x42e540e540b20b25,0x91b1b0e4b04b4b05,0x64b0e3b4b6006aa6,0xb23b23b3b4b24b26,0x1e4b963dfa63df4,0x4b04b5ccb4bcb04b,0x882df982df0e01c0,0xc8caf1df8c24b202,0x20b25c1bf9b89b88,0x5454e31dfa82df0b,0xe233e200224b21e0,0xe20e00c0e270e270,0x2004b060e2ae3df0,0x4b04b00e24b04b00,0x2020c020204b04b0,0xb92020fb0022002,0xf1df8b98b8b98b0b,0xbd82df0c8b98b9b,0xab0b0c0b0c0c0b0c,0x4e43df7b00fbabfb,0xb005457b1e0f62df,0x2e62681b31b31b81,0xb2e0265656260e02,0xb0660392df601b01,0x1b0660292df60407,0x604007b0060601b0,0x61e1b192df1b2e60,0x2e59e27e61b1df6e,0xe2792df221e82e2,0x92df4b692df4b1e5,0x1e23e51e83e51e25,0x12313df14b2421e5,0xb04b4b09a2df44b2,0xb4bce2df9b4b44b4,0xb0e54b44aa470f44,0x2204b7b005d2df44,0xb5c0b22fd81b1b80,0xe4b63b3b60025b0,0xdd04b0e04b07b05c,0x4b05c5cfd5c00f8c,0x4b3f3df8c1e4b04b,0x4b4bbbaa4b43f94b,0x24b2c53df7b4b0e5,0x463df7b4b552554b,0x7b4b7b04b04b4b00,0x24b202992df7b0e0,0xb81b87b80e7b04b0,0xb27b20e7b5c1b7b1,0x63b3b6005b7b0b20,0x3df34e200224b200,0x5b0e270e2771e24f,0x5e0d53df0e2fb0e2,0x604b04b00e22b02b,0x20202020202060,0xb2b2b0b0b2b60022,0xba92df5b1e61e2b8,0x2e65b1e65b0b5b0,0xb0e1b4b4b3b3b066,0xf4b1c4b6aa6b0f94,0x4b4e06b6b3b6b53d,0x4bcc3b4b3b03b01e,0xb03b04bb92df5c4b,0xf8c3b3b023b203b3,0xbf8c83b88c3bcf1d,0xf3bc92dfa23b25c1,0x1f3e0b9f3b3bd92d,0x53df951f81e03b05,0x255220b0b28899a,0xe0cb0600b0901bce,0x91e07b00b1e051f0,0x40440b290df9975f,0x404040e03f2df002,0x4dd01e2df04b4040,0xdf3e41e07a2df010,0xdf40040b0b40bee0,0x4042e05a2df46a2,0x80e036e03e40040e,0xb0e04b0020e070e0,0xb5e00b0ffe060e03,0x494ef1df0e4941e0,0x4ac45e0bee0df0b9,0xb2e0241e0551e0ac,0x4b400550040a0404,0x1e020100ac4b04b0,0xba0b22cb0df8998,0xf2f7b2df10f0020b,0xe0ac0a1e091e010f,0xff1df900a0ba2df0,0xe024b1e0aacb0dfa,0x60a04b01b2e0261,0xf66004b3b004b04b,0x289981e0204b0010,0xa2dfacac10f20b0b,0xba2df0a1e093e0e,0xf9953f900a0e010f,0x891e8f31df10fa52,0x5950e9397979396e,0x981b0e98c91b98c9,0xf00fe894e8be96e8,0xf1e8bdb2e8b3e8a5,0xccbcbac48fac1b2d,0x65b5b641b1b4fcf,0x4b010f04b10f4b06,0xcbfc63b3b6455466,0x2df052fab2dfcbfc,0x2f10f3b2df10f06b,0x2010f0210f2052f5,0xb253f1b2dfec8ec8,0xf10f2b1df52f0b20,0xe0ac10f10f0eac6b,0x5500a0a04b04b2,0x24b1e0551e04b4b,0xa0ac0ac7e04b04b,0xac989898ac924b5e,0xb2ac2aaaca052df,0x59fac10f000ba0b2,0x55437731e81188ac,0x4b44b050554b0404,0x909981811b94c1b,0xfec8ec0e82020899,0xb0b20b28b2db8ba5,0xec53fec10f880bd,0xb04b060a04b01b2e,0x3b1e066003b3b004,0x10f010f7e0261e02,0x99002df924b5e0a0,0xb20b2a1e0df9898,0xfac4b2df58f3b2df,0x83892e898800acf2,0x63b3b69b98c93773,0x4bec4b030334b090,0x98890901e9890e89,0xec0e8ec888b20208,0xb20b28b2db8bec8,0xb2df53f8b2df0bdb,0x112da1f88acecec5,0xac65b5b6cc1b1bcc,0x4b0ac063b3b6ac55,0x1a1f14bac4b05055,0xac02e0dfbb2dfa1f,0xda2dfacca2df0ac0,0xdfacac202052f52f,0xc8ec8ac8452df8b2,0x2ac2acac762dface,0xac10fac0bac0b20b,0x70e036e0ac6bf1e,0xe04b0e00b0e020e,0x96e060e04b0e04b,0x91e0b5e00bee022e,0xb2df0b1e9102df2e,0xfbb2dfab2df5e0b9,0xe080e03be0a9f68,0xe04b0e050e020e06,0x5e01b0afe060e020,0x1b91b2e65e04b006,0xe03be05e60b6e61e,0xe050e020e070e080,0xafe060e03b0e04b0,0xb004b2e00b5e04b0,0x202df2e91e0b0e04,0xdf5e0bed0df0b1e9,0x2000e2acebfacdb2,0xb5e21e0886b8001e,0xb61b4b4b54b54b94,0x88088002020062e1,0x4b04b00e204b220,0x20202002001b01b,0x1e832e82e2020202,0x3b441e1b1e2db2e2,0x44b06f2dfed2df4,0xcb47b411bc2df7e4,0x466441b1b43c2df4,0x44c2dfdd14465b0e,0x79f44fc1e4ab4661,0x653b3b45dd5664e4,0x1b1b904b4b06b7b5,0x65ba481dfa66fd9,0xd6613b103df3b160,0x449b9b404b4b06bd,0xc2df4dd0e5dd44aa,0x3c0e6bba2df6b00b,0xe06b0dd06b07b0fd,0xfddd00f00f8c2df1,0xe0120178fdd96f0e,0xdfa11919d62df012,0xc2df0010b0b11db0,0xfa004094e0112f13,0xe050e08d4006e2d,0x1042e0dd02e2df01,0xb4e1a0e12e0a40e0,0x1b131f1cb15a2df3,0x1661e15b5b116611,0xe140e1505005fdd1,0x1de2df9b11014b03,0x411be2dfa1170f41,0xe1dc2df4115508d,0xe0511440e1fd9b9b,0x1e02011e02042011,0x20b0b40b2248448,0xdf0e051f4853df40,0x550043e06b003f2,0xe2df05040404042e,0x559541e05040dd03,0x54551b0df5407f54,0xe0206b0e0505454a,0xb0df2e42e04d2df3,0xc2df43d2df44a441,0xe41e04ae0a16fe0d,0xf011e07ba4a49492,0xb84e0f62df04273d,0x20b0ba0b22fd81b1,0x4f2df0e063b3b600,0x94e07b0a1e06b00,0xd0e04b0405040a04,0xe1aafda00f900d,0x18c181e02217a2df,0x3f1cb0010ca11221,0x101040e150500e1a,0x4d2df10ab4b4414,0x11f1df9b1170f411,0xb0e1991dfa118d41,0x5c0e1d5f1dd1e056,0x5054e0201002d0e1,0xb22a4f89980e0204,0xf973dfcb002a0ba0,0x2d0a4fa6e0cb03,0x404b0e0a1e05f2df,0x4b040e050e040a0,0x40e5aaa4fa17f94b,0x13470f1849184819,0x1df4718b32b0df48,0x3df11b4595317758,0xf9191911b1b3f448,0x8d2dfab41470f170,0xdf12e59542b0df41,0xab449948c2df17d2,0x1e48c98c91e59549,0x70f470f70f4570f5,0xab4ab43e53bf570f,0x11414111e56d2df5,0x1133180e133170f4,0xe1411b0e1d81df4,0x440101e140e15050,0xb91df4118d41e141,0xb9b0e14141405511,0x8848810e31808806,0x9b7339b585334535,0x96b1b9b4c1b00377,0x9b40e6b46b406b0,0xdf90e06b00f6b09b,0xe0c72df94b04b1d2,0x494aa499b9b99b91,0x4b3e9b99b9455959,0x422194b483380220,0x2779b7229b94b122,0x4b04b01b9b4c1b00,0x40404b09b044b4b4,0x944b4aa49b91e00e,0x1e9b4b94b94554b5,0x1b1b4023df4cb455,0xb4166465b0e46644,0xf3b16540603b3b46,0xf044ab46613b693d,0x446b406f2df4ed2d,0x4404b0dd9d2df0e5,0x52e4556d2df52e45,0xa2df11543e5455fd,0xd114c1cc1e62df16,0xe1e81df62f1162f4,0xe13b3b14c2dfdd1,0xd2df50503e140e16,0x1149b9b114b01013,0xa118d10e40e1fd9b,0x1c145050e1ae1df1,0xdf91b1b904b4b06b,0x666faa81dfa666b0,0xb56646610e3b1600,0xb5f2df5653b3b453,0x6b01c0fd1e6b00f6,0xb2e0dd6bdd06b6b0,0xe2dfcaf7d2df4b04,0xdffd9b49b4552df4,0xdfa4a47b1dffd6b0,0xd2dfbd2df488f9d2,0x4bbd005b71df545a,0xb22a4f81b1b80220,0x63b3b60020c0b5c0,0xb12242216c2df4b4,0xbd05c0e4b633df4,0xdf4b4b04b6b4b04b,0xf8c0e4b0dd0e09c2,0xca4f5c9b44b4d02d,0x5cd2df4b4a4a45c5,0xb98893d9b0054b54,0x9b7339b8339b3889,0x669b0e3b9b699377,0xb13343317c2df9b4,0xbe0f470f9b733df9,0xf4e2df9b99b949,0x999b70fac2df09b0,0x9b4dd41e9b4b04b0,0xe1df9ba4a8d9b44e,0x545dd2df9b49b9bb,0x4b21006bfb14459b,0x8dab713ab3179002,0xb0e05d1778da7122,0x61c3fabbe3df16a,0xfb1008d0e6b06b2e,0x4b04b06b06b06b00,0xb04b04b00100a0a0,0xab118d2df9abaa94,0xfabe0f9e0f9e02df,0x119e2df8e2df7e2d,0xa84faae2df8da99f,0x11e05151001ab1ab,0x3188fb2df1b00242,0xf661226681331b1b,0x651660e02176091d,0xe6b06b06b2e0615,0xb6b010010066b6b0,0x60601b01b06b6b06,0xdf1b2e6060400100,0x114e60e1b11b18f2,0xe561613e69b1df66,0x10e8188000e21000,0x1e521724b2211e28,0x613b4b3b164b1e0,0x4b22088088002020,0x4b4b05505500e20,0x202020209f2df4b,0xe83e52e202050050,0x2421044e51e23e51,0x12233010e316b301,0xb04e52173291df33,0x3319191610e1b161,0x50e31af2df331331,0x1b1e55e31b11b13e,0xe33e51e33e51e31e,0xdf051f1e051f1e51,0xe02051f1e0606173,0x455420b0b289981,0xa3e06b00303df2e,0x60a0901b2e051f0e,0xb0a060e03b0e04b0,0xa290df9975f91e07,0xe0204b00cb98f51f,0x289980e0206203b4,0xb23dfcb2dcb20b0b,0xcb00403dfcba8e0,0x60a04b01b0e0a2e,0xf960e03b0e04b04b,0x1b1ba8fcbacb9914,0x1b91b81b80e1bb0f,0x1b31b80e1bc4f1b8,0x1b51b50e1b30e1b7,0x9c4f3e90e1bc23df,0xe2bdf2df0e2b9c4f,0xb92e1b8c2df97b91,0x1b8c97b91e2b1e91,0xc4f2e1b1e2b1b91e,0xf5e1ba6f2e2b0e1b,0xd904b4b06b7b1bb8,0xe57b7bbbaa7b97b3,0x3b67b6d23df7b7b0,0x333df7b7b55655,0x3c1e6b61f6b403df,0x6b07b07b6b7b06b0,0xb4b04bcf2df7b0e0,0xf7b97b7b00592df7,0x7b61f1b7b1b91bc4,0xb7ba6a67b60e7b3c,0xf3b7b3b660e7b005,0x7b8c802204b7b6ac,0x4b67b557b20b0b28,0x23df4b7b556554b6,0x4b6b4b0cb0e4b00f,0x4b07b09f2df4b4b0,0xb97b7b000e4b07b0,0x8c1b4b1b4b1bc4f4,0x5b4ba6a64b60e7b,0xf3b4b3b664b7b7b0,0x2626006b66b6dc,0xb0e67626763630e6,0xe0e23df0e6fb0e65,0x6b06b060e6b06b5,0xa02b02b06b0066b0,0x2b6006004b04b0a0,0x62b661e2bdf2df2e,0x65ba5ba203df5b0e,0xe26c8f2e65b1e,0x2df4b5e25e8001e2,0x3b6b0e4b54b54b6c,0x88088002023e03b,0x4b04b4b00e204b22,0x4b3b03b3b09c2df,0x20020202020202,0xe21e8012df2e82e2,0x10f3b3b10f1e25c2,0x6b30928c2eb090e3,0x391df0e3223302e3,0xf5eb7c2df31f2373,0x1b6b1ba23dfeb531,0x3df6e31e901b81b8,0xc2df9803df91e390,0x98c95e3c4f33e1ba,0xfae3c4f2e31e1b8c,0xa2df0e51e1b1e35a,0x877f012072df210a,0x12267ffd81300f31,0x4e52177491df67f7,0x3df1010e3b16bdd0,0x2dfca2df1b03dfa0,0x67ffd177f100f1da,0x67ffd67ffd1d03df,0x77fdd3b13b3b13e5,0x7f67ffd77f00f00f,0xfddd3b3bdd1e5fd6,0x3bdd3e500f90f00f,0xe5652dfdd3bc03df,0x51003e5dd3b3bdd3,0x431840054511e051,0xf0b71223b0df4813,0x3b1640e02177691d,0x6b06b06b2e0613b4,0x6b01001006b6b06b,0xb00b0404b06b0,0x40b0b44b04b04001,0xb4112df411213df4,0xf113b0dfa4f49b49,0x4140b40b46af0ba4,0x50e055f2ce054e01,0xe022e00b00817fe0,0x9827f91198280b21,0xb20b0b11ad0df298,0x811d8f1813df0b20,0x99310e810e81890e,0x15151918b3997177,0x91583df91b1213df,0x91818198810e81b9,0x8897e89192e19919,0x18b8b3e89c9e8119,0xf1913df1e8bdb8b1,0xb1b410ffccbcb136,0x6066fc0e5bfc641,0xfc0fc03b3df91ffc,0x793df3bfc6455466,0xefccbcbfc66fc3b,0x4ff0ff0f0efc0fc0,0x2df813df202024f2,0xf0f913dfeb8eb838,0xc91fb6f24f0b20b2,0x8181e191f91f0e17,0x1015513311771181,0xc1513df110505510,0xe810101e1811b14,0x80e1821201010119,0x10b10b11212119c1,0x89889881f0f191f1,0x97d93390e7931e83,0x390906690e3b969b,0x90e8613dfeb90303,0xe865f8890901e989,0x888b282020908990,0xb2db8beb8eb0e8eb,0xc13df0beb0b20b28,0xe1881eb1b13dff0f,0x3df5b11cc11b1ac0,0x613b1155166116c,0x1713df1105055101,0x3df11010101e1a1f,0xb0df5a0df5a0dfa0,0x21201010117b0df7,0x1818752dfc13df11,0x1121211862df1eb1,0x17c1e191f10b10b,0x21e0761e080e03be,0xe0113df0e050e02,0x6001b0bfe06b0e02,0x1b2e62e0482df5e0,0xbe05e60b6e61e1b9,0x221e0771e080e03,0xe03b0e06b0e050e,0xdf5e00b0090bfe06,0xf911991e0b1e0582,0x11db0df0b1e9512d,0xe511cf1023df3e0b,0x4319481998189910,0x958b394717794318,0x11b991683df91b15,0x9419941491991919,0x9944994919193e54,0x9945951e41e91e54,0x43e5ab4ab43e5994,0x4641b1b4db2df4cb,0xa3df4406066445b4,0xdf3b465466403b04,0xfc044ab46643b893,0xfc40e54040923df4,0x551e4552e404b0fc,0xe3989880e9542e54,0x69b93390e7938890,0x303390906690e3b9,0x9499499f03dfeb90,0xb04b00e90901e99b,0xbeb9eb494eb99eb4,0xbaeba4ac1feb49b9,0x3df7b00e454549b9,0xb2427b0407b3b433,0x2681b31b31b81b07,0xc6b6565601e622e6,0xe1bea2df7cb23df7,0xf7b41e6e23df0e61,0xb1e6bc2df47bd23d,0xb5e647b7b41e61e1,0x1df6e61e1bc23df1,0x181b1b191b17e6fb,0x6f3df91b1b8191b8,0x1771b1b31880e1b1,0xf151511b18b30e1b,0x199191910e1b8f2d,0x1e10e2b192b2b199,0xe2b1e90e1b11b91b,0xe1b1e2b1e1b91191,0x6f2b112b2b0e1b92,0xfa02fe011b12e1bc,0x3b2e09f3df00ab0d,0x1e0771e080e03be0,0xe05c2df0e050e022,0xa0b0bade06b0e020,0xfa93b3b9912df2e9,0xb3b0baa0ba0bab0d,0xf7c0e3bcb3b3bcb0,0x372df7caf3df133d,0xf7c61f61f7cfa2df,0xdfd80df3c3ce4f61,0x7c3cd80df3c7c433,0xdfcc2df7b7b623df,0xe13df7b1e3b7bfe2,0xe4f07b2572df27b0,0x7b23c87b361f37b8,0x7b57b67b27b73c7,0x6b7b53b53b07b67b,0xdf3ce4f61f61fe4f,0xb033df3cd80dfd80,0x7b3b3b7b682df7b7,0x3dfe4f3c02f61f3c,0x7ba12df61f7b7b23,0xb7bd80df3c7b3b3b,0x7b7b3b3b7bd6f3c7,0xe0dfa02fe07b3b3b,0x3be0bf3df2e05006,0xe0221e0771e080e0,0x60e03b0e050e050,0xe51e93e5a0b0bade,0x833df14e50ba0ba3,0xb2df472df1cf3df,0x3df6611b1b11b1b1,0x16616613e50e61a3,0x108a2df212933df0,0x33df62181b3131b8,0x613e505220e6176b,0xe51e61e1b66016b6,0xe50e61b663e55e61,0xdf71ea0e73e51e63,0xfa40f723dfa7ae33,0xa343dfa0f2dfec2d,0x2dfaa223dfabf2df,0xf5da7af33df7a97,0x2dfa443dfa240fa4,0x5ca5ca5ca7a5c72c,0x2df7a0fd33df75ca,0xdf7543df7c12dfb1,0xf3cfa0f143df852,0x3df5e39c31e90e3a,0xdf92c823df90e3a4,0x2c091e1b1f2dffc2,0x55335309c3092eb2,0x952c8eb22e3236b3,0x343f362e1b61b890,0xf4e31e1b8c92c95e,0x1e37af3e31b5e343,0x3df5e31e90e31e1b,0xd2df9b43df90e3c4,0x3092eb2cc093e60,0x3dfeb22e3236b2e3,0x6eb2dfcc5eb5cc74,0xc98c95e386066b68,0xe365e3b0f2e31e68,0x4b001e61e33c1df3,0x4b004b004b024002,0x4b4b04b404b0b040,0x454b004b04b04b40,0x70b2484343484005,0xb43b4b640e02470b,0xb00b40404b064b3,0xb44b04b04004b004,0x9b4daf0e48c440b0,0x5c0b40b1f0df49b4,0xe2ac4ac40b40b4,0x4b2080800220204b,0x2f2df4b04b4b0220,0x55225204b04b04b0,0x1e050e4b5e25e800,0x2064b3b4b3b4b64b,0x2020020022022020,0x21e8f12df2e82e20,0xcfacd43df1e25c2e,0x80800202000e2ac4,0x6604b04b02204b20,0x5e25e8001e200660,0x69a2df4b54b50e4b,0x2020202022e06b0e,0x81b2e82e20020020,0xfe01e61e25c2e21e,0x21e0731e020e0816,0xe04a2df0e050e02,0x80085e080080e02,0xb2e30e838837e85e,0xe05517fe01e61e30,0x50e0221e0731e021,0xe060e01b0e080e0,0x80e080082e086e08,0x2e30e838832e832e,0x816fe01e1b1e30b,0x50e020e030e020e,0x80060e01b0e04b0e,0xe31e836e85e085e0,0xb16fe01e1b1e30b2,0x221e0731e020e06,0x1b0e03a2df0e050e,0x80e080e080e060e0,0x80e080e080e080e0,0xe838832e833e80e0,0x2e01e1b1e30b2e30,0xdf0330153df30803,0x1b01b01d2df0f43,0xdf0330253df30803,0x81b01b02a2df0053,0x338338365f833833,0x1b1e34c1df3e31b8,0x70e03be0202fe01e,0xe00c0e00c0e0200,0x6e070072e060e00c,0x2e7322df6e71e00c,0xf553df5b5e7453df,0x45e898942e945b5c,0xe80e52e92e5940e9,0x91b4585347474345,0xe844e81b994783df,0x3e53e85856e83e51,0xc473df41e58b48b4,0x4ab172df813df4f,0x1f653df4540753df,0x60644641b1b4555,0x3b465426203b0242,0x2420446643b993df,0xb255484840e52040,0xfae0543e54550b20,0xa0901b0e051f051,0x1e060e03b0e04b06,0x92df0a2df1e03b3b,0x92b92df7e01c0a0f,0xfd0df989899422df,0x446f653df0b20b2a,0xb00b090901fe0545,0x651f051f3e0a1f00,0x9522df95e0bd00b0,0x20b20bd90df98989,0x8982e9005252440b,0x383892e8990903e9,0x906690e3b9688377,0x81a2df9b90303390,0xb28202090890e848,0xb8b9b89b0e89b888,0x9b0b9b0b20b28b29,0xe0506fe08854549b,0xe0254e0aae0500ad,0x1ea3e51e93e51ea1,0x6b0e0df3df2e01e5,0x70e070e03de02be0,0xce3df0e02000b0e0,0x5e0fb000b6e060e0,0xb1e9622df2e91e0b,0xabfbab5e0b953df0,0x60e080e0314fe0fb,0x20e050e050e020e0,0x50065e01b0060e0,0xe63e51e63e52e65e,0x4b573df7b041e51,0xdf221e81e29a2df4,0x4bc53df7b40e2d53,0x802e2021e65d2df4,0x656068e288381b4e,0x1e81b4e804fe2665,0xe03e61e25c1df5e2,0x20e070e080e0316f,0xe03b0e050e050e0,0x1e0b4e05000b6e06,0x1e51e0b3e51e93e5,0xe070e080e0316fe0,0x3b0e050e050e020,0xb0e090e090e060e,0xe050e050e00b0e0,0xe0b992df0e0163df,0xe51e0b3e51e93e51,0x363df0b09092e01,0xf0f53df050509bfa,0x500b00b09090cf2d,0xb9e92df0063df050,0xf9263df93e5db0b0,0xb9bf0b9bf3e5952d,0xe020e0814fe01e50,0xe050e050e020e030,0x85e080060e01b0,0x3e51e83e52e85e05,0x1b91b90e1b1e51e3,0xe90e2b92b2b5e81b,0x6e81b80e1b91b1b1,0x50e1b30e1b71b31b,0xb01fe8192df1b51b,0xbdb2e2b3e81b5e81,0x92e07b07b6e05e1,0x551e07b050a0a09,0xb5e04b0892df7b1e,0x81b8987b9007b027,0xb27b2aa7ba1b7b1b,0x63b3b6000ba0b20,0x2df9e01b2e0608fe,0x1b1e600fe04b0029,0x63df1e6a2e65e1b9,0xef3df2e0c9f3b3b5,0xe03de029e06b0e0,0xfb0e00b0e070e07,0xe06be0200392df0e,0xb1e61e2b92b1e0b1,0xfe05e61e0b663df0,0x20e070e080e0314,0x20e050e060e050e,0xb0e03b00782dfae,0x93b3b9822df2e91e,0xb3b7b5e0b9e0df0b,0xe080e0316fe07b3,0xe04b0e050e020e07,0xb3e00b6e020e03b0,0x922df2e91e0b0e03,0xe0b8e0df0b93b3b9,0x14fe010f3b3b10f5,0xe020e070e080e03,0xe06b0e0f82df0e05,0x2df5e00b0092e020,0x2e91e0b0e03b0088,0xdf0b93b3b9a22df,0x91f3b3b91f5e0b8b,0x901b0e03b03b8e0,0xb0e0092df01c060a,0xdf00a9023b060e06,0x1e03b3b1e03b0982,0xf93b3b993bb22df9,0x63df0b3b0baa8b0d,0x71df3b3b863df3b7,0x30e020e081afe0d,0xe82df0e050e020e,0xe085e080020e080e,0x31e836e80e080082,0x14fe01e1b1e30b2e,0xe020e070e080e03,0xe020e03b0e050e05,0x3b2e05000b2e092,0x593b3b93e51e0b0e,0x513e01e51e0b3e,0x2206b206b06b051,0x6b06b06b1006b10,0x202020202200210,0x811e820202200210,0x2211e28138fe1df8,0x43b1640e02172e9f,0xe81811e81e2613b,0x211e21e8eafd22df,0xe27c1df6c1df0e21,0xcf4073df1e63df41,0x6b06b06b2e0ecf17,0x6b06b02206b206b0,0x2020202020202020,0x91df1e280f1df1e8,0xfc5ff63dfd63df28,0x2e01e21e81e2772d,0x6b206b06b06b06b,0x202020206b06b022,0xe61e21e820202020,0x8af2e21b2e81e21,0xe080e08ae0221fe,0xe03b0e020020e02,0x21e8132df2e81e26,0x9ae02d42d41e2a2e,0x2df6e0df3df0b3e0,0xe050e0303df2e03f,0xe070e080e038e0ad,0x3b0e020e050e020,0x32df2e9a0b0ba60e,0xa0ba0bbd0dfa1e92,0x9f2d473df0ba0ba,0xef3df63e01b8e02d,0x9fe062e04f2df6e0,0xe020e060e080e030,0x6b0e0f62df0e050,0x6e61e1b91b1e620e,0xdcb10f0ecbfc5e6a,0x73dfcb0873df0cba,0x420cb02cb202ecb6,0xb206065b5b641b1b,0x3b645542620cb02c,0x14fe1fcb820f863b,0xbd0fcbadcb0b20b2,0xa0093e00ecb2dcbc,0xdf02d02d2e0ff3df,0x4b024b5e0a0e0403,0x4b0e050e0a0a04b0,0xb04b024b1e0551e0,0x52df2d9898982d94,0xa0b20b22d2aa2da1,0xcbbcf2dcb00a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=[[w0,w1,w14,w3,w4,w2,w5,w9],[w0,w1,w14,w3,w4,w2,w5,w32],[w0,w1,w14,w3,w7,w2,w5],[w0,w1,w11,w4,w19,w2,w5],[w0,w1,w11,w4,w2,w5,w9],[w0,w1,w11,w7,w2,w5],[w0,w1,w89,w3,w4,w2,w5],[w0,w1,w3,w209,w4,w2,w5],[w0,w1,w3,w170,w4,w2,w5],[w0,w1,w3,w50,w4,w2,w17,w5],[w0,w1,w3,w50,w7,w2,w5],[w0,w1,w3,w502,w4,w2,w5],[w0,w1,w3,w60,w4,w2,w17,w5],[w0,w1,w3,w60,w7,w2,w5],[w0,w1,w3,w4,w19,w2,w9],[w0,w1,w3,w4,w62,w2,w5],[w0,w1,w3,w4,w101,w2,w5],[w0,w1,w3,w4,w39,w2,w5],[w0,w1,w3,w4,w39,w2,w5,w9],[w0,w1,w3,w4,w102,w2,w5],[w0,w1,w3,w4,w27,w2,w5],[w0,w1,w3,w4,w2,w550],[w0,w1,w3,w4,w2,w43,w5],[w0,w1,w3,w4,w2,w17,w5,w9],[w0,w1,w3,w4,w2,w17,w5,w73],[w0,w1,w3,w4,w2,w17,w5,w35],[w0,w1,w3,w4,w2,w37,w5,w9],[w0,w1,w3,w4,w2,w5,w179],[w0,w1,w3,w4,w2,w5,w220],[w0,w1,w3,w4,w2,w5,w55],[w0,w1,w3,w4,w2,w5,w80],[w0,w1,w3,w4,w2,w5,w307],[w0,w1,w3,w4,w2,w5,w45],[w0,w1,w3,w4,w2,w5,w92],[w0,w1,w3,w4,w2,w5,w130],[w0,w1,w3,w4,w2,w5,w72],[w0,w1,w3,w4,w2,w179],[w0,w1,w3,w4,w2,w55],[w0,w1,w3,w4,w2,w9,w35],[w0,w1,w3,w4,w2,w35,w32],[w0,w1,w3,w4,w302,w5],[w0,w1,w3,w294,w2,w5],[w0,w1,w3,w99,w2,w5],[w0,w1,w3,w113,w2,w5],[w0,w1,w3,w295,w2,w5],[w0,w1,w3,w508,w2,w5],[w0,w1,w3,w510,w2,w5],[w0,w1,w3,w90,w2,w5],[w0,w1,w3,w144,w2,w5],[w0,w1,w3,w12,w7,w2,w5],[w0,w1,w3,w12,w2,w5],[w0,w1,w3,w70,w2,w5],[w0,w1,w3,w71,w7,w2,w5],[w0,w1,w3,w530,w2,w5],[w0,w1,w3,w7,w19,w2,w5],[w0,w1,w3,w7,w2,w17,w5],[w0,w1,w3,w7,w2,w37,w5],[w0,w1,w3,w7,w2,w103,w5],[w0,w1,w3,w7,w2,w5,w9],[w0,w1,w3,w7,w2,w5,w73],[w0,w1,w3,w7,w2,w5,w35],[w0,w1,w3,w7,w2,w5,w32],[w0,w1,w142,w4,w2,w5],[w0,w1,w283,w4,w2,w5],[w0,w1,w98,w4,w2,w5],[w0,w1,w143,w4,w2,w5],[w0,w1,w112,w4,w2,w5],[w0,w1,w291,w4,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 765) (nx := stop_x_7) (decHints stop_P 5136 [0xf0e0004dfa0093e0,0xa0e0cb0cb0e05f2d,0x60a04b01b024b5e0,0x60e03b0e04b04b0,0x332df9261e023b1e,0xb20b2a1bf989899,0xf2d773df19f673df,0xaca1f1a1f1002d03,0x2d0a90dfb73dfa1f,0xa1fa90df11b03df0,0xb5b6cc1b1bcc2020,0xd063b3b62d552d65,0x2d2d22d205055202,0x20f82d82d8e2fe2f,0xb22d22d2d962df2d,0xecb2dcb2da2d0b20,0xf3df002de02dd0f0,0x8e02ce0004df2e0f,0xe020e020e020e02,0xba20e020e020e02,0xfa1e9432df2e9a0b,0xba0baa0ba0ba73d,0x13dfad29fb73dfad,0xf3f41b2dfe1fe1f9,0xb42b983df2b44f3f,0xb1b91b383df0e1b2,0x3df1b1b6d2df2e51,0xb44e1fe1f40e1bd7,0x581b91b80e1b42b2,0x3f1b81b1e41e1b1e,0xf1b1b51b531b81bf,0xb1b31b71b31e1bf3,0x1b6e51b51e1b3e51,0xb9a83df9d2b5e955,0xb7d2df91c94b0df2,0xc2b1e92e1b991b91,0x9cc91b8c98c92b98,0xd2b88c998cc991b9,0x1b9b0fcc1e1b2b99,0xfcc89b0fcc89b0f,0xdf9d2b1c4b0df2bb,0xcc32b1b2b2b1b9c1,0xccd73df1b79d32b7,0x83df283df1b39fcc,0x74e951cb3fcc5cc1,0xf98d2df9fb978b4e,0x8b95e7df2df9a83d,0x7d2f3e78b98b98b9,0xb983df5e7883df4e,0x7f47fa13dffb49ff,0xbe83df7b042b2df4,0xc83df3e3eb2df407,0xb83df6647b7b40e3,0x5e32407b27b040e6,0x35521f31e647b7b4,0xf6860e322e32353e,0x321f2e38866565c0,0xe61e3ac1df5e368e,0xb06b6b2e01e6c0f0,0x6b6b0510051006b6,0xb06b01001006b6b0,0x302400210030306,0xf531b01b04001003,0x13170f5e35131570,0x173a91df331227e3,0xe3610e1b161b0e02,0xb1b1e3bc1df33110,0x41e3931e91b11b11,0xe940e39338409890,0x29041e3931e1b940,0x31e1b49941e32409,0xe395e303536b3595,0x61b0e322e32331b8,0x1b1e3e6f4e362e1b,0xc6b96b906b06b91e,0x9b06b06b6b104dfd,0x3df90e061f6b9b6b,0xe0d72df94b04bf4,0x3d93d90088c80899,0xbaa993d33d383898,0x5538983d55950e9b,0xcbc7b93d933d3558,0xf7373dc3f70dfbcd,0x1b4c4c1b007f70d,0xb36b006b0090e06b,0x4df6b036b6b36b6,0x6b6b02b6b06b6b01,0x23153df300300300,0xb07070e72df32300,0x3730e02b02b04b04,0x2370e373375e372e,0x32b0e360e390e393,0xe21e2b5e7f83df73,0x9229404b99041e81,0xe21e1b944b9940e2,0xe85858de200e204,0x21e8334e81e23085,0x2db4e262e1b61b8e,0xb00e4b04b01e1b1e,0xe4b0909b4b9b04,0x83d90024b202990e,0x94b4baa933d38389,0xb552994b4b554b59,0xc5c4b94b924b2554,0x75c7272dc25c5cd,0x3032e01b4c4c1b0,0xb04b00e24b200220,0x2e2003002b02b04,0xe30e020202020202,0x290e270e2725e372,0xf7222b0e260e290e,0x3dffc1e2b5e7093d,0xf661e1b3b2dffc67,0x1cfc606601e60e3d,0xe61e1b0e69d2df1c,0xf1c1c653df606602,0x2df3b3b763dfa82d,0x73df1b0e61b3e6c9,0x3b3e69af6e65e1bd,0xb53b393dff71df66,0x3df0b04092e051c3,0xd93df00690df401e,0x1f05c2df4006b3df,0xdfcb0f93df3b0400,0xb000b00b04090ef2,0x3b0400cb0054005c,0x484348440b0b4cb0,0x4732df0e4e73df43,0xb2690df249b3b3b,0xfcb47c91df70b247,0x1d1df0bcb40b690d,0xb23b540e00b3b0b4,0xb2e0cb1e3b45cb23,0x6b6b06b6b06b06,0xb6b0100100510051,0x40a0404b06b6b06,0x3b04001002400210,0xf9434813182e44b0,0x2df4911083dff73d,0xf90df249b3b3b483,0xdffd4776f7421712,0x1df4fd11f90dff90,0x3b1540e0a3b3b42d,0x3dffc10e3b14510e,0x449b9b44b2dffc77,0x4390df4ab2e3dfab,0xf1c46401c62a3df0,0x3bfcad2df41c5a3d,0xabab449b9b450f3b,0x40171df23a3df044,0xf3b3b50f41c1c42,0x83df434843482e45,0x9b3b3b4932df0e41,0xe4390df474247424,0xe3bab3b3b43d1df0,0x3b451c03b6b3b540,0x60390df3e3df1c1e,0x3bfcbd2df6a3df60,0x3df4b04b03b50f0e,0x2df3b3b863df3b56,0x2df283df1b91b9d9,0x9b3b3b4a52df3ba3,0xb3b4aaf390dfa6a6,0x6b66393df3b3bab3,0xb393df53b1c6003b,0x21e81e23b3b1c7e3,0x8a3df040e24e3df2,0xd46c2df404b8b3df,0x4bcd2df44b9a3dfb,0x200e206e251f3b3b,0xae21e8b32dfae8de,0xd00e3b544e25d1df,0x1fb13dfbd1e3b45b,0x3f3f2e35b2dfe1fe,0xaa3df040e35e3df3,0xc2df40e61dfab3df,0xd2df47dca3df7d47,0xf30e1bba3df1b1bd,0x71df2e1f045e3f3,0x4e31e1b47d7d4240,0x3f3f1e350e35f3f5,0x3320e32322e31b5e,0xe36d1df4e37e91df,0x1b81b88f3f1b51b4,0xda3df1b7d1b1b51b,0xb6b06b06b2e01e1b,0x6b06b050506b6b06,0x60505060601b01b0,0x1e63e51e63e52e60,0xb2dffc873dffc1e5,0x4df66e3df661e1b6,0x1c1c923dffc1e620,0xe1b6e66f2dfed2df,0x2df1c1c753df1e61,0xdf25b3df0e53dfb8,0xf1b5e62492df0d61,0xb81b31b82e1b383d,0x20e6267d1df6e631,0x51c4a3df2a3df3e6,0x66b652e601c3b34f,0xb304df5b0df6b560,0x6b01c6b1c06b06b6,0x53df1c0e07b6b7b0,0xe0692df1c4b04bf,0xbb0f1c91c1c4b04b,0x2dfbb3df1b1c1b91,0x60e1c02f3d93d9b5,0xabb8e1df1ca6a61c,0xdf6a3df0e1c00abb,0x3b661c51c51c55a3,0xc53b5661c63b3b1c,0xb04b4b005653b3b1,0xe04b04b0bd4bbd04,0xb024b202163dfbd0,0x1b88c8bd8c0e4b07,0x5c8c4b4b91bbd1b8,0xc0b20b2bd25c5cbd,0xf4bbd00a4babb0c5,0x3b3b654b54b59a3d,0x24b5257b3df4bbd6,0xe3df43f3d0054b52,0xbb3df0e9b99b9dc7,0xd43f803df03d061f,0x7d898263df7d0e93,0x83d7ddc3d4b04b08,0xe7b97b933d38387d,0x7373dc37dbcdcbc0,0x3dabba40f3dbb77d,0xf3d7d2c2c99ce1df,0x3b2c653d53d5ca3d,0x59b3df3d7d662c0e,0x4b4b9953d5333d53,0x7b4b7b04b04b04b0,0x8c2020e00e4b01c0,0x4b1b4b1bb0f4b91c,0x5c1c8c88c88c8c1b,0xb29e1df4ba6a64b6,0x4b51c50e1c000b20,0x3df4b63b3b4b3b66,0xb3b4b53b5cb3dfdb,0x6b06b06b4e054b53,0xb6b0050506b6b06b,0xb006b6b006b6b006,0x50a0a04b04b06b6,0xb004b3b003b3b005,0xb3e54caa923b0023,0x3b83bc52df2e3b93,0xa0df3b3e533b83b3,0xb23b73b23ba2e3b0,0xdf0b09095e0de573,0xb050505e0dfa08e3,0xb3b00ff2df3b03b3,0xb09090503df3b003,0x3b003b0050500b00,0xb0b0b923b0023b00,0xb83b33b82e3b3e5d,0x3b3b0b57f3b3e533,0xe570b23b70b23b0b,0x2206b206b06b5e0b,0x6b006b6b006b06b0,0x206b6b006b6b006b,0x22002020202020,0xdf2e83e200220022,0xe28d1df2e2de8c32,0x71df2e3b493df3bd,0x50e3b53bb93df3b7,0xae3df221e81e20e0,0xb0e2df4b01f4b0e2,0xe3b03b003df2e3,0x252001fe2603df3b,0xe8d32df2e81e2520,0xb73bde29d1df2e2b,0xbe93df2e3b593df3,0x4b2e00e253b03b53,0x4b04ba04b0b04b0,0x3b004b3b03b3b04b,0xb04b04b023b002,0x3b003b004b04b00b,0xb0b0b923b0023b00,0x3be32df4c94c8c9d,0xdf5c33b83b33b82e,0xb5c3b5c0b5c0bfe0,0x23b70b23b0b3b3b0,0xb53b0a3df2e3b70b,0xdf1973df10e050e3,0x3df62f1cc14c17b2,0x13b3b2e162f4d1be,0xc51015101103df3b,0xd62f62f4dcc4c4cc,0xe3bc82df11853df4,0xccc4ccc23b012102,0xbfaf4c11483dfcc4,0xb813183bd52df2e3,0xd1df62f1162f4d33,0x7123b22e3b62f3ba,0x1693df3b73b73b21,0x3b5101516b113b3b,0x6b6b06b06b2e00e,0x6b006b06b06b6b,0xb06b6b006b6b006b,0x4b04b00b00b04b04,0xb0023b003b003b00,0xc583df9db0b0b923,0x2df2e3b042df4c94,0x4d33b83b33b83be5,0xbd1df0b4d0bdd0df,0x3b70b23b0b3b0b3b,0xf2e3b793df3b70b2,0xb5e050e3b53b1a3d,0xb06b6b06b6b06b06,0x6b006b006b006b06,0xa04b04b06b6b006b,0x3b003b004b04b0a0,0x94caa923b0023b00,0xb142df4c94c683df,0x3b33b83bf52df2e3,0xfa1cae90df4d33b8,0xb23b73b22e3bdd1d,0x3df2e3b893df3b73,0x9095e050e3b53b4a,0xd90dfa0ce3df0b0,0x3b03b03e2df0bd,0x90703df3b003b3b,0xa1f0bd00b00b09,0x23b0023b003b003b,0x94c783df9db0b0b9,0x3b062df2e3b94f4c,0x90df4d33b83b33b8,0xb3bfd1df0b4d0bd,0x70b23b70b23b0b3b,0xb53b22e3b993df3b,0x6b06b06b5e053b23,0xb06b050506b6b06b,0x5050a0a04b04b06,0x3e50a0dfaa94b03b,0xdf3e5562df3b3b9,0x6b2e01e5a3b3b0a,0x6b06b02206b206b,0x20202020206b06b,0x1e80bf2e82e20202,0xc93df1e20e1df2e2,0x2e1b1e9871df3b3b,0x2b62bee3df2b6b0f,0xb0e64e2df9bb3df9,0x1bb0f0e1b00e1b01,0x3b8c98c962b2b61e,0xe1b61b01b1b01b1e,0x3b82e1bb0f1b62b0,0x2b2b1e61b1b81b1b,0xb63b63b61e1df2b6,0x1b7d2e3b1b1b61b1,0x1b6b86b2e1bba3df,0x2fe2fc13df81b01b,0x2b637f2e1b8b2dfe,0x2c2c9b2b62bfe3df,0xbc03df2e3b1e1b9b,0x9b62b2b61e1b37f1,0xb61e3b1e1b9b2c2c,0xe61e1b7d1b62b0e1,0x61b1b81b1b3b81b0,0xb61b1b67d2b62b2b,0xd1b3b3b63b3b61b1,0xb0e62e1bda3df1b7,0xe01b1b81b1b83b81,0x502206b206b06b2,0x202020206b06b05,0xe83e52e202055055,0x6b2e01e51e23e51,0xb06b026b06b6b06b,0x707070706b06b06,0x2df6e7603b04b04b,0x61e7193df7677654,0x7072e063b3b6677,0xc3df00c2df7077,0x202020603b05e2df,0x2df6e72020202020,0x21e7293df7677664,0xb06b2e063b3b6672,0xb0505026b06b6b06,0x5050707070706b06,0x51e73e51e75b04b0,0x707072e01e51e73e,0x3df050501c2df707,0x50202020205b01c,0xe51e73e51e720205,0xe1b0baa0b1e51e73,0xe1b1e61e50e67661,0x1e63e55e61e51e61,0xb06b2e01e51e63e5,0x6b06b026b06b6b06,0xb0303030306b06b0,0xe372e31b01b04b04,0xb06b2e01e1b1e37a,0xb06b06b02206b206,0x2020202020206b06,0xe8742df2e82e2020,0xf4c3df5b1e272e21,0xb06b06b2e05b061d,0x6b06b06b02206b6,0x202020202020206b,0x3df2e7842df6e720,0x61df6c3df5b5e75c,0x6c0a1e70baa0b5b1,0xffba7c1f726c0a5d,0x3dfa7e2dfababc3d,0xb20c00b1e75ba9c,0x2df2e7453df720c0,0xb0c0b0c0b0c0b08,0x2dfce730e730e75b,0x3df65b1e7fb2e7a4,0x765b35f6cde3dfac,0xf0e78c3df2e7fb1e,0xdfcd5babfb5b7745,0xf83df79b2dfcda73,0x2c1ffb5dc1fcd7cd,0x8e2dffb3d3dffbcd,0xdfcdfc3dfcd9e2df,0xf7ee1df093df7203,0xdf081dfcc3df353d,0x82dffbfb953dff72,0xdf74f0d3df663dfd,0x72f1df7dc3df7a92,0x2df632df7fb883df,0xe7162df71d3df7b4,0xdf25f2d3df7c3df0,0xb261dffbec3df591,0xb00e6b06b06b2e0f,0x6b06b06b06b0726,0x4b04b04b07070707,0x1f2e7c42df6e75b0,0xb5b361dffb5b5e7c,0x6065d6061e70baa0,0xae2dfa8d3dfa0e62,0x6061e70e69d3df66,0xc0b182df2e726062,0xdf633e60c660c0b0,0xe62b8e73676767f3,0xdf0e6fb0e670e671,0x61e78c3df70e6191,0xb2e00e6ad3df4e67,0xb0626b00e6b06b06,0x1b01b06b06b06b06,0x2e60604b04b06060,0xfc5e676e61e1b71b,0x1e61e2bab2dffcad,0x606204df66e3df60,0xdf66abfbfbab666b,0x61e5b1e2b0e60e3,0xe6abfbfbab260626,0xf2b367630e61e2b1,0x65b674e61e2b983d,0xf3e61e5bec3df5b6,0xf3df002e6fb1e6c2,0x6b0104df6b006b0f,0xb1fb1006b0040f1e,0x6b6b0304df6b0fb6,0xb00100a0a04b04b0,0x4b0021363dffb004,0xa94b04b0792dffb2,0xb79fbfb11fb963fa,0x252dffb3fb71317f,0xdffb262df97e3df9,0xbafb113d3dffbbc3,0xb7a21715dfb5dfbf,0xb0e0ab7fa8d3df7f,0xccffbfb16fb1fb1f,0x100e24b04b2e061,0x4b04b04b10021001,0xe200fb0020202020,0x18b98b0b0b920202,0x23221217272fb8b1,0x1fb0c8b98b9352df,0x216d3df20c20c0b1,0xe00b0c0b0c727221,0x169f221621fb1fb0,0x102e11e313191912,0x32b12b1af2df1013,0x121038b1191e71e,0x2f3e3173e31e2b23,0xdf3737711fb71e3d,0x3712e737331317d3,0x312b3316312b12b,0x2b6b006b0004df0,0x6b0304df6b061e6b,0x66b6b66b006b006b,0x4b04b0a0a04b02b0,0x4b0024b006004b00,0x92ba83df92ba2b92,0xbee3df2b6d42df2b,0x2b7932b79362df62,0x71dfafc3df9c3df3,0x6f5ba9d3df666fa4,0xdf0e6267a5d42f60,0x3e3df68cf1d1d0e3,0xdfc3f1dfb1d2e3df,0xe24b02b5e0fbe71,0x2200604b04b04b0,0x2020202020204b20,0x92b0b0b92e200600,0xb2b6e42df2b92b8b,0xb0d3df0c32e27262,0xc5b0b0c60c0b0c0,0xf261d1d672e20c26,0x31e90e0fb2e24e3d,0xe0f97e3df90e372e,0x3032b62bee3df2b6,0xe71e373903df300e,0x30362b2b68b98b91,0x63e373371e323032,0x67761e71d3df74e3,0xb67372e3dd3df373,0xe3df32b62bfe3df2,0x1b73df1373fb2e35,0x10e6d1f12b1bb2df,0xdf101fb101611d2e,0x3dfd1f2b2bd1fd03,0xb11fb282df5b5b55,0xfb01210fb61d1d6f,0x11fbfb2b5b2bd1f2,0xf62bfe3df2b6fb2b,0x2b71317fb7fb462d,0x5b11fbfba62dffb3,0x616f5b5bad3df6fb,0x71fd3dffbed3dffb,0xbfb6fb67fb75bfb1,0x2e0fbc2ffb66161f,0x6b6b06b6b06b06b,0x3030306b06b0505,0xe51e31b01b050503,0x2e01e51e33e51e33,0x503300f3df30303,0x808080801b01b05,0x1e33e51e38080505,0xdfd13df1e51e33e5,0x3e3cb2df272dfc73,0xe31e61e50e32f3df,0x1e33e51e31e61e55,0xb06b2e01e51e33e5,0xb06b06b02206b206,0x2020202202806b06,0x21e832e82e202020,0xe21e1b1e22e1df2e,0x4b0e24f3df221e81,0x21e6ce2df4b3f3df,0xdf2e21e832e802fe,0xb06b2e01e61e23e1,0xb06b06b6b06b6b06,0x30306b6b06b6b06,0x2e360604b04b0303,0x1e34e1dfae35f3df,486]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 324 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w115,w0,w1,w3,w4,w2,w5],[w47,w0,w1,w3,w4,w2,w5],[w13,w0,w1,w3,w4,w2,w5],[w38,w0,w1,w3,w4,w2,w5],[w82,w0,w1,w3,w4,w2,w5],[w84,w0,w1,w3,w4,w2,w5],[w8,w0,w1,w3,w2,w5],[w49,w0,w1,w3,w4,w2,w5],[w65,w0,w1,w3,w4,w2,w5],[w6,w0,w1,w3,w4,w2,w5],[w6,w0,w1,w4,w2,w5],[w31,w0,w1,w3,w4,w2,w5],[w33,w0,w1,w3,w4,w2,w5],[w23,w0,w1,w3,w4,w2,w5],[w106,w0,w1,w3,w4,w2,w5],[w15,w0,w1,w3,w4,w2,w5],[w10,w0,w1,w3,w4,w2,w5],[w28,w0,w1,w3,w4,w2,w5],[w25,w0,w1,w3,w4,w2,w5],[w16,w0,w1,w3,w4,w2,w5],[w165,w0,w1,w3,w4,w2,w5],[w0,w26,w1,w3,w4,w2,w5],[w0,w77,w1,w3,w4,w2,w5],[w0,w1,w14,w3,w4,w2,w5],[w0,w1,w11,w4,w2,w5],[w0,w1,w3,w50,w4,w2,w5],[w0,w1,w3,w60,w4,w2,w5],[w0,w1,w3,w4,w19,w2,w5],[w0,w1,w3,w4,w2,w17,w5],[w0,w1,w3,w4,w2,w37,w5],[w0,w1,w3,w4,w2,w103,w5],[w0,w1,w3,w4,w2,w5,w9],[w0,w1,w3,w4,w2,w5,w73],[w0,w1,w3,w4,w2,w5,w35],[w0,w1,w3,w4,w2,w5,w32],[w0,w1,w3,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 324) (nx := stop_x_8) (decHints stop_P 3148 [0x1df020206b06b6b0,0x2086b6b036b6b0af,0x20e6b0032df76b6b,0x12df6b5056b6b05d,0x6b06b2e042f6b6b7,0x6b06b06b6b06b6b0,0x60a04b01b062e6b0,0x2b1b6603b04b04b0,0x1b692f1b91bf2f96,0x682fa6a1d0df661b,0x8d1df06b063b3b2e,0x31b806606b011f0,0x132df754f0b20883,0xf12f05d2a80df270,0xe2612dfc3f50544,0xf2064f0b0801b2e0,0xf3b003f0d3f0a80d,0x20202020b3f6013,0xf8281b261e260202,0x2681b8a3f1b81b34,0x26205f0b20ba80df,0xdf84f6b3b63b3b66,0xf3b6bf5f93f3b9d1,0xf1dfb7f23b206f12,0x26821f31b31b83b9,0xf0e50e62673b7c2f,0x1b21fc5fb5f16f25,0x6c2fb2fc2f621f1b,0x2f3b6d5f5535fc2f,0x1f1b1b21fe5f63b3,0x4f5545f6c2fc2f62,0x21f62b1b663b3b67,0x61b1b633f1b55a2f,0x53e6e3fc2f55c2f6,0xdf05020506b5061e,0xe50542df30e501f1,0x50232df70e506d80,0x22df0e500e55d20e,0xc12df60e50b22df2,0x6b06b6b06b06b2e0,0x6b06b056b1e506b,0x4b05050a0a04b04b,0xf93e5e70dfaa94b0,0xe70df3e5d7f9031d,0x1df0501e5ae70dfa,0xe5055f506b050ad,0xe506d80e50642df3,0xe55d20e50332df70,0x2e06550322df5500,0xd0df2008f0b0809,0xe7f0cbf026f50550,0x20521e5020202020,0xf8f7f83e5280b220,0xdf4e50b20b23e5bb,0xf0e520e56b0e5bd1,0x1e5742df31e5fe1d,0x21e5432df61e56d8,0xf18f28fdbf62e55d,0xe638f661e1ba31d,0x1e51e61e1b1e61e5,0x3e50e61b663e55e6,0xcd1df1cf763e51e6,0x72cf74cf7d8f48f7,0x7cf7b51df70e5d1e,0xf8f7a8f78f5cffbf,0xf0cfb8f5536f758f,0x768f6cf7c8f82f19,0x5f29f3cf88f55e8f,0xf341df5546f798f0,0x509febf739f7441d,0x20206b06b6b05e3f,0xb6b2036b6b4e1df0,0x5d20e6b0532df36,0xb0e02df6b5056b6b,0x6b2e066b6b01b6b6,0x6b06b6b06b6b082e,0x8080806b06b06b0,0x6d83838808080808,0x1e358f3e38383383,0x806b030806b01e1b,0x5830223088200e28,0x82e0883088308850,0x9cf032059f308803,0x81e2801b01b08cf0,0x880e202020202020,0x23320e838832e822,0x36b31e1b323268f3,0x2828336b0e3dd1df,0x822e3230e53e1df3,0xe61df60e31b0e30e,0x336d81e36d8ccf88,0x69f55171df0e3fcf,0x836d838386d81e1b,0x3881b81b855a9f83,0x80e56d6d880e380e,0xf3551e31b8331b85,0x9f351b51b1e3341d,0xdf3771df3071df39,0x1b31b30e6d1e3471,0xf3dcfacf871df79f,0x589fd2f3d2fc9fd2,0x1b92fb9f1bd61df5,0xbcf55ecf3d2fd2f3,0xd2f31ba3fb71df1b,0x1b32b3441dfd2f55,0xed1df36b3533f51b,0xe1df32828336b0e3,0x35350e322e321e32,0xf88181df0e8d02df,0x3781df338338f71d,0x1dfd7f481dfd9f0e,0x31e80e6581df6608,0x886868bbf856f838,0x88338833836d8383,0x81df661e3ebf2e36,0x80e202206b200e66,0x1e206d80e20842df,0x50e205d1e20632df,0xdfff1df2250f22df,0x22df422df0e20002,0x2020102df60e20c,0x2206b206b06b026b,0x2806b06b06b06b0,0x2a81df022022022,0xe8acf2e82e202022,0xfb81df1e278f2e21,0x1df0e218fb5fc81d,0xe280e20e56b0e20e,0x522df0e255f7e280,0x1e81e2191df260e2,0x6f554b0e2491df22,0x2091df4b391df4b6,0xf855885e2520e59e,0x1e288f255221e8bc,0x1df0e2574f5291df,0x942df84e26b0e21e,0x1df25258e26d81e2,0x1df221e81e26220f,0x9f4b891df4b0e299,0x2e81e2600fe21e6e,0xe61e298f2e21e81b,0x3034b806b6b02201,0xb76f0227070b2088,0xf4b60fd1df4b5054,0x206b064b11f0622d,0x7a1df0b0809026b0,0xe91df02af02bf20,0xbf02020f9f04a1df,0x2202020202bf2022,0xcf83a1df0af8280b,0xf71df85a1df8dcfc,0x20b2a8f0b20b2bf2,0x1dfc5f6a1df1af0b,0x1df76fc91df0e5a3,0xd1df3af2981df22b,0x461df35b1df870f2,0xd78d5d28d8d870f3,0xe6b28d48f7f31df8,0x22df9b1df6ba1df0,0xf6b6ea1df93f22f7,0x6b1df6be91df6b96,0x6bb6f8d8d6b70f6b,0x6b56b0e56b6b0e8d,0x7b1df70f86f6ba6f,0xffa1df1e8d70f8cf,0xb1df66f26f550b1d,0xf1e8de9f03f5af1,0xd61df69f554b1df7,0x8d081df70f6af70f,0xf1e8db8f8d8d550e,0x20e642f665d5f54a,0x863636861d1df626,0x1df65650e622e626,0x6bf9f6b7af1e6b6d,0xb6c1df666b1b6b1b,0x86f6b4c1df6b0e66,0x61e1b66b6b666b6b,0x1dfe7f5c1dfd6f1e,0x1df1b2e6b3f1e609,0xc8f5e61b661e1b3c,0x2bf6b02206e5f5e6,0x6b2086b6b036b6b0,0xd26b26b0732df76b,0xac1df6b5056b6b05,0x66b6b0822df6b6b0,0x6b06b06b02026b0,0xb06b06b06b206b6b,0x2065f20265f06b06,0x1df02890df0890df,0xb22020191df202bc,0x1df8ec1dfe6f8280,0x81df8fc1df879fe6,0x2fbf0b20b890df21,0x25f9afdc1df0b20b,0xdf020206b0550dbf,0x86b6b036b6b09a1,0xe6b0a32df76b6b2,0xdf6b6b08d6b6b5d2,0xb06b2e066b6b0922,0xb5c1f6b6b00e6b06,0xb06b06b06b6b5056,0x4b04b050a0a04b04,0x53d1df9c1faa94b0,0x95d1df989f171df5,0xf36fa55c1fc1fd9f,0x535f5aafac1fac1,0xa1df020206b06b6b,0xe6b0a42df30e6b08,0xc32df66b6b206d80,0x5056b6b05d20e6b0,0xb2e066b6beb1df6b,0x66b6b00e6b06b06,0x1b00e6b060e6b06b,0x604b04b060601b0,0xe61e1b7d1df1b2e6,0x302df06b05e60cf6,0xf00bc1df076f06b0,0xe1df0b080900a81d,0xdf0de1df5055f20e,0xf0ae1df00b1dffa1,0xb2088303980550d6,0xdfbe1df602e27070,0x206b91df12f0a22,0x5052555f20255f02,0xe1df8280b2202022,0x8ce1df8ecfa9f558,0xb2e8f0b5555f256f,0xb0545f59e1df0b20,0xb2e0606b0402df06,0xdf06208f1df60801,0x7f1df601b1df06f1,0x303680a80df60660,0x5056602260662088,0x2020200e2591df6,0x2860e26060e20202,0x8681b1b81b5f1df8,0x2e62623cf626626,0x808022bf0202026b,0x96f0baf022007f20,0x202207af0702df0,0x202020202202202,0xe200e202280228,0x2260225052202df,0xe8871df2e83e215f,0xf502df1e25cf2e21,0xaf88e6f28f16ff6,0xf8b7caf78b86d6d8,0x4b1df553d1dfca0d,0x3c1dff2f17f7d1df,0x8558e1df8788b1e8,0x6d7878834f85f1df,0xb6d6d86d6d8d2f6d,0xb78b46f755ca0df8,0xb86b5a2f5a02df78,0x6b2e86b6b86b6b96,0x12df6b336b112df3,0x1b6b1b6b6b1df6b0,0xdf35e1df383886d8,0x3d81df32833286e1,0xe6b81b81b8989838,0x3833836d83383380,0x2df322e32331b83,0xe31b0e360e35353f,0xe81e21e1b1e3f8f4,0xdf22aa1df2e26b21,0x1df4b27f4b0e2412,0x2802fe28221e1b7b,0x12df6e21e832e82e,0xe21b0e260e252522,0xdc1df1e1b1e26cf4,0xe1b1afb81df502df,0xdf66b1e6d32df661,0x4af55aaf666b6d12,0xe61e1b0e6512df66,0x59e1df26731df624,0x36863686e6291df5,0x2e61b1b55a02df1b,0xe609f6551e620e62,0xaf6b550e62e5c2f3,0xf6b012df6b2af6bb,0xf6be32df40f6b43,0xf6b58d3e56b540f4,0xf27f43f4c1df6bda,0xde1df51e40f43f9c,0xe53f1df52f1df2e5,0x2df6f1df691df522,0x51e40f891dfd3ff1,0xd71df532e56d584e,0x481df43f022df43f,0x572e55d524e540f5,0xf0e565e51e40f49f,0x2faf221e81e255ab,0xbfb1df2e56b2e50e,0x5e25c1df4b122df4,0xd584e55e2523e525,0xe51e8e71df582e56,0x2061df522e55d524,0xdf55c7f0e565e51e,0x3383383a1df88ec1,0x2e56b2e50e3042df,0xe583831e81e1bc6f,0x81b81b22e54f1df2,0x38d2f533e5853838,0xdf532e55d524e538,0x51b0e565e51e3161,0xb4a1df6b702df6b5,0x2df42f6bb0f6b1b6,0xf6bdaf6b42f66b14,0xf2e66b6b66b6ba6,0x642f42f6b0f1b1bb,0x1dfcbf122dfae1df,0x613f3b3b7f1df639,0xf3b23bbf1dfcf1df,0xf62b1b62a91df11,0xb6b9f1bb0f1b17fb,0xf581df61bd22df1,0xf42f631b83b31b8b,0x73b22e619f42f642,0x3b3b512df6742f26,0x3b812df912df632f,0xe6b5e31df93f3b5,0x4b0e294f221e81e2,0x63b3b65af4bf12df,0x26be27c1df2e26b2,0x2821e8b71df2e88e,0xb3b69e229f2e282e,0xf250e252a12df263,0xa1df88fc1df2a80d,0xe30bf336d80e385,0xf031df022df5d1df,0x31b61bd22df1b66a,0x886d88af36b0e36b,0x8f7f8ce1df838383,0x83328df1df381b86,0x8833836d83383382,0x5d322e339f7e3886,0xf1b6261df0e320e3,0x353b12df31b61bea,0x81dff6f9af0e850e,0x37f1b1b37f6a1dfc,0x770df442df770df6,0x563b3b61e5770df6,0xb1b37f9c1df2e56b,0x6770df770df637f1,0x5ef1df563b3b61e5,0xf1b63e562b1b622e,0x56d585681df61bea,0x51e63e5881df532e,0x55361df572e55d52,0xf6b07f6b5c2f5e56,0x5d76b112df6b7a1d,0x6bb6f6be32df6b0e,0x2df76c1df6b142df,0x1df777e1df759f41,0x1df08ffafee1dfe8,0x1df64f94f8f1df49,0xcf7042dfcaf2e799,0xdf781df70bf7c9ff,0xf7831df7932df832,0x32df723f7b32df48,0x38fb2f442dfd]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 36 = stop_d_9.length := rfl
def stop_d_10:=[[w0,w1,w3,w4,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 36) (nx := stop_x_9) (decHints stop_P 58 [0x5f6d13fc3f74f15f,0xe5da2f5d5d6d05fd,0xe3f54f82f35f23f0,0x3fe5f6d64f11f45f,0x92ff5f33f1e5d6da,0xdd3f22fb7fb5f44f,0xd84fc5f6d5d6d5d6,0x4f6d06f6db3f03f6,0xf25f1e5d12f2e5d3,0xf2f93f16]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18440589157721077623
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [1]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 12) (p1 := 44) (p2 := 45) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129119__k13

theorem PEqualNP.Outside.V_meta_129119__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440589157721077623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440589157721077623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129119__k13.upper, PEqualNP.Outside.V_meta_129119__k13.lower⟩
