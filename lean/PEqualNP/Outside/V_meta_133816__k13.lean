import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133816__k13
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
def g_bank:=gB [0x2222222222222222333322223333222255550000555500000f000f000f000f00f000f000f000f0005555555544444444ffffaaaaffffaaaaffffffffcccccccc,0xaaaaaaaa88888888000000003333222200000000ffffaaaaeeeeeeeeeeeeeeeeffffffffaaaaaaaa3333333300000000ddddddddccccccccffffaaaacccc8888,0x55555555000000000000ffff0000cccc5555555555550000ffffffffffff0000ffffffffeeeeeeeecfcccfcccfcccfcc303030303030303000000000aaaaaaaa,0x3333000033330000ffff0000ffffaaaaaaaaaaaa00000000ffffffff555500000fff0aaa0fff0aaa3300330033003300ffccffccffccffccfcfcfcfcfcfcfcfc,0xccccccccffffeeee00ff00aa00ff00aaffaaffaaffaaffaa5050505050505050bbbbaaaabbbbaaaa0000aaaa0000aaaaffffffffffffccccaaaaffffaaaaeeee,0xffffccccffffccccaaaaaaaaffffaaaa003300220033002203030202030302025555555555554444fcccfcccfcccfcccdcdcdcdcdcdcdcdcffff2222ffff2222,0x555500007777222233002200330022003030202030302020ddddddddddddccccf555f555f444f444ff55ff55ff44ff44f5f5f5f5f4f4f4f4cccc8888ffffaaaa,0xfff0fff0fff0fff000000000ffff0000000000002222222233333333333300000f0f0a0a0f0f0a0af0f0a0a0f0f0a0a0aa00aa00bb00bb00a0a0a0a0b0b0b0b0,0xffff000055550000ffffffff333300005555555566666666cccccccceeeeeeeeff00aa00ff00aa00dddd0000dddd000033332222000000000333022203330222,0x3333333322222222ffffaaaa00000000ffffffff3333222200f000f000f000f088888888aaaaaaaaaaaaaaaabbbbaaaaa0a0a0a0a0a0a0a00000ffff00000000,0xaa00aa00aa00aaff50ff50ff50ff50ffa0ffa0ffa0ffa0aaaa0000aaaa0000ffffaaaaffff0000ffffaaaa5555000055550000ffffaaaaffff0000ffff2222,0xffff5555cccc4444aaaaffffaaaaaaaa5555555511110000220022003300330020202020303030301111111111110000ddddddddeeeeeeee0000f0f00000f0f0,0xcccc0c0ccccc0c0c55005500550055000a0a0a0a0a0a0a0afafafafafafafafaff0aff0aff0aff0a5550555055505550ffdcffdcffdcffdcdc00dc00dc00dc00,0xaa00aa00ff00aa0bbb0aaa0bbb0aaa0b0b0a0a0b0b0a0a00bb00aa00bb00aa55555555eeeeeeeecfffceeecfffceeeffff2222cccc0000ffcc0000ffcc0000,0xffffffff0000aaaaffffffffcccceeee0000000055550000f0ffa0aaf0ffa0aaffccaa88ffccaa88cfcf8a8acfcf8a8a11111111000000000a0a0a0a0f0f0a0a,0xbabababababababa1010101010101010e0e0e0e0e0e0e0e0bbbbbbbbaaaaaaaaffff000000000000ffffaaaaffff888800000000bbbbaaaaffffffffffffaaaa,0xfaf0faf0faf0faf0eecceecceecceeccf500f500f500f500cececececececece230023002300230000dc00dc00dc00dc2320232023202320aafeaafeaafeaafe,0xc0c0c0c0c0c0c0c03030f0f03030f0f04444444444444444aa00aa00aa00aa00afaaafaaafaaafaa0f0a0f0a0f0a0f0afffafffafffafffa50f050f050f050f0,0x5454545454545454a8a8a8a8a8a8a8a800ff000000ff0000ffffff00ffffff00fffff0f0fffff0f0f0f00000f0f000000000cccc0000cccccccc0000cccc0000,0xffffeeee0aaa0aaa0fff0aaa000000000fff0aaa05550000055500007777777766666666ddddccccffffeeee0fff0fff0333022200cc00cc00cc00cc,0xffcceeccffcceecccfcfcececfcfcecefcfcececfcfcececccff88aaccff88aafcfca8a8fcfca8a85555aaaa5555aaaadddddddddddd0000eeeeffffeeeeeeee,0xffffddddffffccccdddd0000cccc000033330000bbbbaaaaffffffffbbbbaaaabbbbaaaa3333000055555555aaaaaaaaffffeeeeccccccccccffcceeccffccee,0xffff8888ffffaaaabbbbaaaa00000000bb00aa00bb00aa00b0b0a0a0b0b0a0a07777555533330000757575753030303022220000333300000000dddd0000cccc,0xffffffff2222222200000000eeeeeeeeffffeeeeffffeeee4444555544444444aa00aa00ff00aa00a0a0a0a0f0f0a0a0bbbbbbbbbbbbaaaa5555111155550000,0xffffaaaaaaaaaaaaffff3333ffff00008888aaaa8888aaaa55550000ffff0000eeeeeeeeccccccccaaaaffff00000000cccceeeecccceeeeffffffffaaaa0000,0xccccffffccccccccaaaa0000aaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaa00000000aaaaaaaaaaaa]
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
def s0s:=Packed.states g_in2 g_bank 8
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [31]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 3:=lowSearch s0_B s0_l_2 (by decide+kernel)

def s1_T:Nat:=0x9e9e9e9e9e9e9e9e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s1_B s0_B s0_L (by decide+kernel)
theorem s1_s_1:SliceProp true s1_R s1_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
theorem s1_s_2:SliceProp true s1_R s1_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true),(0x5555555555555555,3,[1,2],false),(0x3333333333333333,3,[0,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s1_s_0
 · exact s1_s_1
 · exact s1_s_2
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[1,2,3,4,7],[0,5,6])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,16,0x80]
def s1_QM:List Nat:=[1,32,64]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 3 7 8 0x1249 0x7fff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (65541,4)) else (bif bt v 3 then (9,4) else (6,4))) else (65537,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s1s:=Packed.states g_in3 g_bank 8
def s1h:=Packed.hints s1_code
def s1_d_2:=s1s 1 [0x624223e]
theorem s1_l_2:LevelN true s1_T 2 s1_d_2:=levelStep_fast (nx:=[]) (s1h 2 6 [0]) s1_cfg (LevelN_nil true s1_T 1) rfl (by decide+kernel)
def s1_x_2:=toC256 s1_d_2
def s1_d_3:=s1s 7 [0xff1f21127a41fa1f63d11b3121d]
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nx:=s1_x_2) (s1h 9 6 [0xe0306]) s1_cfg s1_l_2 rfl (by decide+kernel)
def s1_x_3:=toC256 s1_d_3
def s1_d_4:=s1s 3 [0x4424030f]
theorem s1_l_4:LevelN true s1_T 4 s1_d_4:=levelStep_fast (nx:=s1_x_3) (s1h 25 6 [0x5c578b463ad9bc48]) s1_cfg s1_l_3 rfl (by decide+kernel)
def s1_x_4:=toC256 s1_d_4
def s1_d_5:=s1s 1 [63]
theorem s1_l_5:LevelN true s1_T 5 s1_d_5:=levelStep_fast (nx:=s1_x_4) (s1h 9 6 [0x12624]) s1_cfg s1_l_4 rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 6:=lowSearch s1_B s1_l_5 (by decide+kernel)

def s2_T:Nat:=0x1e1e1e1e1e1e1e1e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[1,2,3,4],[0,5,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,16]
def s2_QM:List Nat:=[1,32,64,0x80]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 15 16 0x1111 0xffff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 8
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [63]
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nx:=[]) (s2h 0 4 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 4:=lowSearch s2_B s2_l_3 (by decide+kernel)

def s3_T:Nat:=0x1a1a1a1a1a1a1a1a
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s3_s_0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[1,3,4],[0,2,5,6,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,8,16]
def s3_QM:List Nat:=[1,4,32,64,0x80]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 31 32 0x421 0x7fff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in3 g_bank 8
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [63]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=[]) (s3h 0 4 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 4:=lowSearch s3_B s3_l_3 (by decide+kernel)

def s4_T:Nat:=0xbebebebebebebebe
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[1,2,3,4,5,7],[0,6])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,4,8,16,32,0x80]
def s4_QM:List Nat:=[1,64]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 3 4 0x555 0xfff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 8
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [63]
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 4:=lowSearch s4_B s4_l_3 (by decide+kernel)

def s5_T:Nat:=0xabdeabdeabdeabde
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x505050505050505,3,[1,3],false):=mkSlice (w:=0) s5_B s0_B s0_L (by decide+kernel)
theorem s5_s_1:SliceProp true s5_R s5_T (0x1111111111111111,3,[2,3],false):=mkSlice (w:=0) s5_B s0_B s0_L (by decide+kernel)
theorem s5_s_2:SliceProp true s5_R s5_T (0x33003300330033,3,[0,2],false):=mkSlice (w:=0) s5_B s0_B s0_L (by decide+kernel)
theorem s5_s_3:SliceProp true s5_R s5_T (0x3030303030303030,3,[0,3],true):=mkSlice (w:=4) s5_B s0_B s0_L (by decide+kernel)
theorem s5_s_4:SliceProp true s5_R s5_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true):=mkSlice (w:=4) s5_B s3_B s3_L (by decide+kernel)
theorem s5_s_5:SliceProp true s5_R s5_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s5_B s2_B s2_L (by decide+kernel)
theorem s5_s_6:SliceProp true s5_R s5_T (0xff00ff00ff00ff,4,[1,0,2],false):=mkSlice (w:=0) s5_B s4_B s4_L (by decide+kernel)
theorem s5_s_7:SliceProp true s5_R s5_T (0x3333333333333333,6,[0,3,2],false):=mkSlice (w:=0) s5_B s1_B s1_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x505050505050505,3,[1,3],false),(0x1111111111111111,3,[2,3],false),(0x33003300330033,3,[0,2],false),(0x3030303030303030,3,[0,3],true),(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true),(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff,4,[1,0,2],false),(0x3333333333333333,6,[0,3,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s5_s_0
 · exact s5_s_1
 · exact s5_s_2
 · exact s5_s_3
 · exact s5_s_4
 · exact s5_s_5
 · exact s5_s_6
 · exact s5_s_7
def s5_C:=uC [0x87840a0708d10340e20e41c0388190708120e01802804006008008000d]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[1,2,3,4,6,7,8,9,11,13,15],[0,5,10,12,14])
set_option maxHeartbeats 0 in
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[2,4,8,16,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def s5_QM:List Nat:=[1,32,0x400,0x1000,0x4000]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 13 31 32 0x4210842108421 0x7fffffffffffff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (14,6) else (6,6)) else (65542,5)) else (bif bt v 4 then (65540,5) else (65539,5))) else (bif bt v 3 then (65544,4) else (65541,4))) else (bif bt v 2 then (bif bt v 3 then (65538,4) else (10,4)) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s5s:=Packed.states g_in4 g_bank 8
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 3 [0x40cce940532c360ab]
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nx:=[]) (s5h 0 16 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl (by decide+kernel)
def s5_x_3:=toC256 s5_d_3
def s5_d_4:=s5s 6 [0x253153bf94e0e90546195260bb]
theorem s5_l_4:LevelN true s5_T 4 s5_d_4:=levelStep_fast (nx:=s5_x_3) (s5h 18 16 [0x3071cc46053e07f90]) s5_cfg s5_l_3 rfl (by decide+kernel)
def s5_x_4:=toC256 s5_d_4
def s5_d_5:=s5s 17 [0x8b8629fa83715489a7e94bf1110f2f0d1bfd215d5a7e91b85877b1cfc24daadf]
theorem s5_l_5:LevelN true s5_T 5 s5_d_5:=levelStep_fast (nx:=s5_x_4) (s5h 35 16 [0x68800c323180cc5744600f1f9bb10d74]) s5_cfg s5_l_4 rfl (by decide+kernel)
def s5_x_5:=toC256 s5_d_5
def s5_d_6:=s5s 12 [0x202647e0183342bc4a11912032c32424df]
theorem s5_l_6:LevelN true s5_T 6 s5_d_6:=levelStep_fast (nx:=s5_x_5) (s5h 99 16 [0x34c05167887c24f4228c6639e388528b4c1678a8c616e10abc814282b9ad0a422310c9883ad0a434c2110]) s5_cfg s5_l_5 rfl (by decide+kernel)
def s5_x_6:=toC256 s5_d_6
def s5_d_7:=s5s 1 [0x7f]
theorem s5_l_7:LevelN true s5_T 7 s5_d_7:=levelStep_fast (nx:=s5_x_6) (s5h 7 16 [0xbbbbbb33]) s5_cfg s5_l_6 rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 8:=lowSearch s5_B s5_l_7 (by decide+kernel)

def s6_T:Nat:=0x88abdede88abdede
def s6_R:List Nat:=[0,1,2,3,4]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0xff00ff00ff00ff,8,[0,1,2,4],false):=mkSlice (w:=0) s6_B s5_B s5_L (by decide+kernel)
def s6_Z:List SliceD:=[(0xff00ff00ff00ff,8,[0,1,2,4],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[1,2,3,4,6,7,9,10,11,12,14,15,16,17,19,21,23,27,31],[0,5,8,13,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,4,8,16,64,0x80,0x200,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000,0x8000000,0x80000000]
def s6_QM:List Nat:=[1,32,0x100,0x2000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s6_C16:=toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in5 g_bank 8
def s6h:=Packed.hints s6_code
def s6_d_8:=s6s 1 [0xff]
theorem s6_l_8:LevelN true s6_T 8 s6_d_8:=levelStep_fast (nx:=[]) (s6h 0 4 [0]) s6_cfg (LevelN_nil true s6_T 7) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L:LowN true s6_R s6_T 9:=lowSearch s6_B s6_l_8 (by decide+kernel)

def s7_T:Nat:=0xacacacacacacacac
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
def s7_Z:List SliceD:=[]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=fun _ h=>by cases h
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[2,3,5,7],[0,1,4,6])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide+kernel)
def s7_PM:List Nat:=[4,8,32,0x80]
def s7_QM:List Nat:=[1,2,16,64]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 0 15 16 0x1111 0xffff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 8
def s7h:=Packed.hints s7_code
def s7_d_2:=s7s 1 [63]
theorem s7_l_2:LevelN true s7_T 2 s7_d_2:=levelStep_fast (nx:=[]) (s7h 0 3 [0]) s7_cfg (LevelN_nil true s7_T 1) rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 3:=lowSearch s7_B s7_l_2 (by decide+kernel)

def s8_T:Nat:=0x39a039a039a039a
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x33003300330033,3,[0,2],false):=mkSlice (w:=0) s8_B s0_B s0_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0x1111111111111111,3,[2,3],false):=mkSlice (w:=0) s8_B s0_B s0_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xf000f000f000f0,3,[0,1],true):=mkSlice (w:=4) s8_B s0_B s0_L (by decide+kernel)
theorem s8_s_3:SliceProp true s8_R s8_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s8_B s7_B s7_L (by decide+kernel)
theorem s8_s_4:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,4,[3,0,1],true):=mkSlice (w:=4) s8_B s4_B s4_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x33003300330033,3,[0,2],false),(0x1111111111111111,3,[2,3],false),(0xf000f000f000f0,3,[0,1],true),(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
 · exact s8_s_3
 · exact s8_s_4
def s8_C:=uC [0x40060080080005]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[1,3,4,7,8,9],[0,2,5,6,10,11,12,13,14,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[2,8,16,0x80,0x100,0x200]
def s8_QM:List Nat:=[1,4,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 5 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65540,5) else (65539,5)) else (65544,4)) else (bif bt v 3 then (65538,4) else (65537,4))) else (0,2)) else (1,1))
def s8s:=Packed.states g_in4 g_bank 8
def s8h:=Packed.hints s8_code
def s8_d_5:=s8s 7 [0xf7447d8175787eca121f]
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nx:=[]) (s8h 22 8 [0x5697d02d3d12]) s8_cfg (LevelN_nil true s8_T 4) rfl (by decide+kernel)
def s8_x_5:=toC256 s8_d_5
def s8_d_6:=s8s 1 [0x7f]
theorem s8_l_6:LevelN true s8_T 6 s8_d_6:=levelStep_fast (nx:=s8_x_5) (s8h 12 8 [0x2377a69b9]) s8_cfg s8_l_5 rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 7:=lowSearch s8_B s8_l_6 (by decide+kernel)

def s9_T:Nat:=0x9a9a9a9a9a9a9a9a
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s9_B s0_B s0_L (by decide+kernel)
def s9_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s9_s_0
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[1,3,4,7],[0,2,5,6])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[2,8,16,0x80]
def s9_QM:List Nat:=[1,4,32,64]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 15 16 0x1111 0xffff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 8
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [63]
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nx:=[]) (s9h 0 4 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 4:=lowSearch s9_B s9_l_3 (by decide+kernel)

def s10_T:Nat:=0x2c2c2c2c2c2c2c2c
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s10_B s0_B s0_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[2,3,5],[0,1,4,6,7])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[4,8,32]
def s10_QM:List Nat:=[1,2,16,64,0x80]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 31 32 0x421 0x7fff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in3 g_bank 8
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [63]
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nx:=[]) (s10h 0 4 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 4:=lowSearch s10_B s10_l_3 (by decide+kernel)

def s11_T:Nat:=0x2e2e2e2e2e2e2e2e
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
def s11_Z:List SliceD:=[]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=fun _ h=>by cases h
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[1,2,3,5],[0,4,6,7])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide+kernel)
def s11_PM:List Nat:=[2,4,8,32]
def s11_QM:List Nat:=[1,16,64,0x80]
def s11_C16:=toC16 s11_t.cuts
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 0 15 16 0x1111 0xffff s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in3 g_bank 8
def s11h:=Packed.hints s11_code
def s11_d_2:=s11s 1 [63]
theorem s11_l_2:LevelN true s11_T 2 s11_d_2:=levelStep_fast (nx:=[]) (s11h 0 3 [0]) s11_cfg (LevelN_nil true s11_T 1) rfl (by decide+kernel)
theorem s11_L:LowN true s11_R s11_T 3:=lowSearch s11_B s11_l_2 (by decide+kernel)

def s12_T:Nat:=0x99bc99bc99bc99bc
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0x55005500550055,3,[1,2],false):=mkSlice (w:=0) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0xff00ff00ff00ff00,3,[0,1],true):=mkSlice (w:=8) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0x505050505050505,3,[1,3],false):=mkSlice (w:=0) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_3:SliceProp true s12_R s12_T (0x3333333333333333,3,[2,3,0],false):=mkSlice (w:=0) s12_B s11_B s11_L (by decide+kernel)
theorem s12_s_4:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true):=mkSlice (w:=4) s12_B s10_B s10_L (by decide+kernel)
theorem s12_s_5:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,4,[1,0,3],false):=mkSlice (w:=0) s12_B s9_B s9_L (by decide+kernel)
theorem s12_s_6:SliceProp true s12_R s12_T (0xf000f000f000f000,3,[0,1],true):=mkSlice (w:=12) s12_B s0_B s0_L (by decide+kernel)
def s12_Z:List SliceD:=[(0x55005500550055,3,[1,2],false),(0xff00ff00ff00ff00,3,[0,1],true),(0x505050505050505,3,[1,3],false),(0x3333333333333333,3,[2,3,0],false),(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true),(0xf0f0f0f0f0f0f0f,4,[1,0,3],false),(0xf000f000f000f000,3,[0,1],true)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
 · exact s12_s_3
 · exact s12_s_4
 · exact s12_s_5
 · exact s12_s_6
def s12_C:=uC [0x18028040060080080007]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[2,3,4,5,7,8,11,12,15],[0,1,6,9,10,13,14])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,16,32,0x80,0x100,0x800,0x1000,0x8000]
def s12_QM:List Nat:=[1,2,64,0x200,0x400,0x2000,0x4000]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 7 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (65538,4)) else (65541,3)) else (bif bt v 2 then (2,3) else (1,3))) else (0,1))
def s12s:=Packed.states g_in4 g_bank 8
def s12h:=Packed.hints s12_code
def s12_d_5:=s12s 4 [0x2647e2f1b061f]
theorem s12_l_5:LevelN true s12_T 5 s12_d_5:=levelStep_fast (nx:=[]) (s12h 12 10 [0x4e2a555]) s12_cfg (LevelN_nil true s12_T 4) rfl (by decide+kernel)
def s12_x_5:=toC256 s12_d_5
def s12_d_6:=s12s 1 [0x7f]
theorem s12_l_6:LevelN true s12_T 6 s12_d_6:=levelStep_fast (nx:=s12_x_5) (s12h 11 10 [0x1e132461f]) s12_cfg s12_l_5 rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 7:=lowSearch s12_B s12_l_6 (by decide+kernel)

def s13_T:Nat:=0x8ab88ab88ab88ab8
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s13_B s10_B s10_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s13_B s4_B s4_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s13_B s11_B s11_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s13_B s7_B s7_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
 · exact s13_s_3
def s13_C:=uC [0x60080080004]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[3,4,5,7,9,11,15],[0,1,2,6,8,10,12,13,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[8,16,32,0x80,0x200,0x800,0x8000]
def s13_QM:List Nat:=[1,2,4,64,0x100,0x400,0x1000,0x2000,0x4000]
def s13_C16:=toC16 s13_t.cuts
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 4 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (bif bt v 1 then (2,2) else (0,2)))
def s13s:=Packed.states g_in4 g_bank 8
def s13h:=Packed.hints s13_code
def s13_d_4:=s13s 1 [0x265f]
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nx:=[]) (s13h 1 7 [23]) s13_cfg (LevelN_nil true s13_T 3) rfl (by decide+kernel)
def s13_x_4:=toC256 s13_d_4
def s13_d_5:=s13s 1 [0x7f]
theorem s13_l_5:LevelN true s13_T 5 s13_d_5:=levelStep_fast (nx:=s13_x_4) (s13h 5 7 [0x1a0]) s13_cfg s13_l_4 rfl (by decide+kernel)
theorem s13_L:LowN true s13_R s13_T 6:=lowSearch s13_B s13_l_5 (by decide+kernel)

def s14_T:Nat:=0x8ade8ade8ade8ade
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0x33003300330033,3,[0,2],false):=mkSlice (w:=0) s14_B s0_B s0_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s14_B s3_B s3_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0xff00ff00ff00ff,4,[1,0,2],false):=mkSlice (w:=0) s14_B s4_B s4_L (by decide+kernel)
theorem s14_s_3:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,3,[3,0,1],true):=mkSlice (w:=4) s14_B s11_B s11_L (by decide+kernel)
def s14_Z:List SliceD:=[(0x33003300330033,3,[0,2],false),(0x3333333333333333,4,[0,3,2],false),(0xff00ff00ff00ff,4,[1,0,2],false),(0xf0f0f0f0f0f0f0f0,3,[3,0,1],true)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
 · exact s14_s_3
def s14_C:=uC [0x60080080004]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[1,2,3,4,6,7,9,11,15],[0,5,8,10,12,13,14])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,4,8,16,64,0x80,0x200,0x800,0x8000]
def s14_QM:List Nat:=[1,32,0x100,0x400,0x1000,0x2000,0x4000]
def s14_C16:=toC16 s14_t.cuts
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 4 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65541,2)) else (65537,1))
def s14s:=Packed.states g_in4 g_bank 8
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 2 [0x148daacf]
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nx:=[]) (s14h 0 7 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl (by decide+kernel)
def s14_x_3:=toC256 s14_d_3
def s14_d_4:=s14s 3 [0x4a1f2024df]
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nx:=s14_x_3) (s14h 1 7 [3]) s14_cfg s14_l_3 rfl (by decide+kernel)
def s14_x_4:=toC256 s14_d_4
def s14_d_5:=s14s 1 [0x7f]
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nx:=s14_x_4) (s14h 5 7 [0x212a]) s14_cfg s14_l_4 rfl (by decide+kernel)
theorem s14_L:LowN true s14_R s14_T 6:=lowSearch s14_B s14_l_5 (by decide+kernel)

def s15_T:Nat:=0x9a009a009a009a
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s15_B s9_B s9_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[1,3,4,7],[0,2,5,6,8,9,10,11,12,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,8,16,0x80]
def s15_QM:List Nat:=[1,4,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 0xfff 0x1000 0x1001001001 0xffffffffffff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in4 g_bank 8
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 1 [0x7f]
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nx:=[]) (s15h 0 4 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 5:=lowSearch s15_B s15_l_4 (by decide+kernel)

def s16_T:Nat:=0xbcbcbcbcbcbcbcbc
def s16_R:List Nat:=[0,1,2]
def s16_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s16_B s0_B s0_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[2,3,4,5,7],[0,1,6])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[4,8,16,32,0x80]
def s16_QM:List Nat:=[1,2,64]
def s16_C16:=toC16 s16_t.cuts
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 7 8 0x1249 0x7fff s16_PM s16_QM s16_C16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in3 g_bank 8
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [63]
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nx:=[]) (s16h 0 4 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl (by decide+kernel)
theorem s16_L:LowN true s16_R s16_T 4:=lowSearch s16_B s16_l_3 (by decide+kernel)

def s17_T:Nat:=0x606060606060606
def s17_R:List Nat:=[0,1,2]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s17_B s0_B s0_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[1,2],[0,3,4,5,6,7])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,4]
def s17_QM:List Nat:=[1,8,16,32,64,0x80]
def s17_C16:=toC16 s17_t.cuts
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 63 64 65 0xfff s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in3 g_bank 8
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [63]
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nx:=[]) (s17h 0 4 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl (by decide+kernel)
theorem s17_L:LowN true s17_R s17_T 4:=lowSearch s17_B s17_l_3 (by decide+kernel)

def s18_T:Nat:=0x99f0bc0099f0bc
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xf0000000f00000,3,[0,1],true):=mkSlice (w:=20) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_1:SliceProp true s18_R s18_T (0x5500000055,3,[1,2],false):=mkSlice (w:=0) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_2:SliceProp true s18_R s18_T (0x5000500050005,3,[1,4],false):=mkSlice (w:=0) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_3:SliceProp true s18_R s18_T (0xcccc0000cccc,4,[3,0,2],true):=mkSlice (w:=2) s18_B s3_B s3_L (by decide+kernel)
theorem s18_s_4:SliceProp true s18_R s18_T (0xf0f00000f0f0000,4,[3,0,1],true):=mkSlice (w:=16) s18_B s4_B s4_L (by decide+kernel)
theorem s18_s_5:SliceProp true s18_R s18_T (0xf000f000f000f,4,[1,0,4],false):=mkSlice (w:=0) s18_B s9_B s9_L (by decide+kernel)
theorem s18_s_6:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,6,[4,3,1,0],true):=mkSlice (w:=4) s18_B s13_B s13_L (by decide+kernel)
theorem s18_s_7:SliceProp true s18_R s18_T (0xff000000ff,4,[0,1,2],false):=mkSlice (w:=0) s18_B s16_B s16_L (by decide+kernel)
theorem s18_s_8:SliceProp true s18_R s18_T (0x444400004444,3,[2,3],true):=mkSlice (w:=2) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_9:SliceProp true s18_R s18_T (0xff00ff00ff00ff,7,[0,1,2,4],false):=mkSlice (w:=0) s18_B s12_B s12_L (by decide+kernel)
theorem s18_s_10:SliceProp true s18_R s18_T (0x505050505050505,4,[1,4,3],false):=mkSlice (w:=0) s18_B s17_B s17_L (by decide+kernel)
theorem s18_s_11:SliceProp true s18_R s18_T (0xf0f00000f0f00000,4,[3,0,1],true):=mkSlice (w:=20) s18_B s4_B s4_L (by decide+kernel)
theorem s18_s_12:SliceProp true s18_R s18_T (0x5555555555555555,7,[2,3,1,4],false):=mkSlice (w:=0) s18_B s8_B s8_L (by decide+kernel)
theorem s18_s_13:SliceProp true s18_R s18_T (0xcccccccccccccccc,6,[3,4,2,0],true):=mkSlice (w:=2) s18_B s14_B s14_L (by decide+kernel)
theorem s18_s_14:SliceProp true s18_R s18_T (0x555500005555,4,[2,3,1],false):=mkSlice (w:=0) s18_B s9_B s9_L (by decide+kernel)
theorem s18_s_15:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,5,[1,0,4,3],false):=mkSlice (w:=0) s18_B s15_B s15_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xf0000000f00000,3,[0,1],true),(0x5500000055,3,[1,2],false),(0x5000500050005,3,[1,4],false),(0xcccc0000cccc,4,[3,0,2],true),(0xf0f00000f0f0000,4,[3,0,1],true),(0xf000f000f000f,4,[1,0,4],false),(0xf0f0f0f0f0f0f0f0,6,[4,3,1,0],true),(0xff000000ff,4,[0,1,2],false),(0x444400004444,3,[2,3],true),(0xff00ff00ff00ff,7,[0,1,2,4],false),(0x505050505050505,4,[1,4,3],false),(0xf0f00000f0f00000,4,[3,0,1],true),(0x5555555555555555,7,[2,3,1,4],false),(0xcccccccccccccccc,6,[3,4,2,0],true),(0x555500005555,4,[2,3,1],false),(0xf0f0f0f0f0f0f0f,5,[1,0,4,3],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s18_s_0
 · exact s18_s_1
 · exact s18_s_2
 · exact s18_s_3
 · exact s18_s_4
 · exact s18_s_5
 · exact s18_s_6
 · exact s18_s_7
 · exact s18_s_8
 · exact s18_s_9
 · exact s18_s_10
 · exact s18_s_11
 · exact s18_s_12
 · exact s18_s_13
 · exact s18_s_14
 · exact s18_s_15
def s18_C:=uC [0x3c0700d1892123044300600b0143144240480800e018028040060080080013]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[2,3,4,5,7,12,13,14,15,16,19,20,23],[0,1,6,8,9,10,11,17,18,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[4,8,16,32,0x80,0x1000,0x2000,0x4000,0x8000,0x10000,0x80000,0x100000,0x800000]
def s18_QM:List Nat:=[1,2,64,0x100,0x200,0x400,0x800,0x20000,0x40000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s18_C16:=toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 19 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65542,7) else (65538,7)) else (65544,6)) else (65540,5)) else (bif bt v 4 then (65539,5) else (13,5))) else (bif bt v 3 then (65541,4) else (9,4))) else (bif bt v 2 then (65537,3) else (2,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s18s:=Packed.states g_in5 g_bank 8
def s18h:=Packed.hints s18_code
def s18_d_6:=s18s 3 [0x162eecf3f8eb7]
theorem s18_l_6:LevelN true s18_T 6 s18_d_6:=levelStep_fast (nx:=[]) (s18h 18 22 [0x835c2f28820]) s18_cfg (LevelN_nil true s18_T 5) rfl (by decide+kernel)
def s18_x_6:=toC256 s18_d_6
def s18_d_7:=s18s 7 [0x7dd627f27379289189088fbf]
theorem s18_l_7:LevelN true s18_T 7 s18_d_7:=levelStep_fast (nx:=s18_x_6) (s18h 65 22 [0x101decc714c1bca860f412418975d903b3f0dc21fca60de75dc24f2]) s18_cfg s18_l_6 rfl (by decide+kernel)
def s18_x_7:=toC256 s18_d_7
def s18_d_8:=s18s 1 [0xff]
theorem s18_l_8:LevelN true s18_T 8 s18_d_8:=levelStep_fast (nx:=s18_x_7) (s18h 16 22 [0xafd4a5276749b5b]) s18_cfg s18_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L:LowN true s18_R s18_T 9:=lowSearch s18_B s18_l_8 (by decide+kernel)

def s19_T:Nat:=0x2de02de02de02de
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s19_B s3_B s3_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xff00ff00ff00ff,4,[1,0,2],false):=mkSlice (w:=0) s19_B s4_B s4_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s19_B s7_B s7_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false):=mkSlice (w:=0) s19_B s11_B s11_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x3333333333333333,4,[0,3,2],false),(0xff00ff00ff00ff,4,[1,0,2],false),(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
 · exact s19_s_2
 · exact s19_s_3
def s19_C:=uC [0x60080080004]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[2,4,8,16,64,0x80,0x200]
def s19_QM:List Nat:=[1,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s19_C16:=toC16 s19_t.cuts
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 4 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (1,2)) else (2,1))
def s19s:=Packed.states g_in4 g_bank 8
def s19h:=Packed.hints s19_code
def s19_d_4:=s19s 1 [0x32df]
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nx:=[]) (s19h 1 7 [1]) s19_cfg (LevelN_nil true s19_T 3) rfl (by decide+kernel)
def s19_x_4:=toC256 s19_d_4
def s19_d_5:=s19s 1 [0x7f]
theorem s19_l_5:LevelN true s19_T 5 s19_d_5:=levelStep_fast (nx:=s19_x_4) (s19h 8 7 [0x17e4c]) s19_cfg s19_l_4 rfl (by decide+kernel)
theorem s19_L:LowN true s19_R s19_T 6:=lowSearch s19_B s19_l_5 (by decide+kernel)

def s20_T:Nat:=0x88ba88ba88ba88ba
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
def s20_Z:List SliceD:=[]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=fun _ h=>by cases h
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide+kernel)
def s20_PM:List Nat:=[2,8,16,32,0x80,0x800,0x8000]
def s20_QM:List Nat:=[1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s20_C16:=toC16 s20_t.cuts
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in4 g_bank 8
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 1 [0x7f]
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nx:=[]) (s20h 0 3 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl (by decide+kernel)
theorem s20_L:LowN true s20_R s20_T 4:=lowSearch s20_B s20_l_3 (by decide+kernel)

def s21_T:Nat:=0xafe0afe0afe0afe
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
def s21_Z:List SliceD:=[]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=fun _ h=>by cases h
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide+kernel)
def s21_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x800]
def s21_QM:List Nat:=[1,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in4 g_bank 8
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 1 [0x7f]
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nx:=[]) (s21h 0 3 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl (by decide+kernel)
theorem s21_L:LowN true s21_R s21_T 4:=lowSearch s21_B s21_l_3 (by decide+kernel)

def s22_T:Nat:=0xaefeaefeaefeaefe
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
def s22_Z:List SliceD:=[]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=fun _ h=>by cases h
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide+kernel)
def s22_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def s22_QM:List Nat:=[1,0x100,0x1000,0x4000]
def s22_C16:=toC16 s22_t.cuts
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 0 15 16 0x111111111111 0xffffffffffff s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in4 g_bank 8
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [0x7f]
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nx:=[]) (s22h 0 3 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl (by decide+kernel)
theorem s22_L:LowN true s22_R s22_T 4:=lowSearch s22_B s22_l_3 (by decide+kernel)

def s23_T:Nat:=0x88abdcfe88abdcfe
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0x11001100110011,3,[2,4],false):=mkSlice (w:=0) s23_B s0_B s0_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0x1111111111111111,4,[2,3,4],false):=mkSlice (w:=0) s23_B s3_B s3_L (by decide+kernel)
theorem s23_s_2:SliceProp true s23_R s23_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s23_B s3_B s3_L (by decide+kernel)
theorem s23_s_3:SliceProp true s23_R s23_T (0x55005500550055,4,[1,2,4],false):=mkSlice (w:=0) s23_B s2_B s2_L (by decide+kernel)
theorem s23_s_4:SliceProp true s23_R s23_T (0x3333333333333333,6,[2,0,4,3],false):=mkSlice (w:=0) s23_B s19_B s19_L (by decide+kernel)
theorem s23_s_5:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,6,[1,0,4,3],false):=mkSlice (w:=0) s23_B s14_B s14_L (by decide+kernel)
theorem s23_s_6:SliceProp true s23_R s23_T (0xf000f000f000f,4,[0,1,4],false):=mkSlice (w:=0) s23_B s4_B s4_L (by decide+kernel)
theorem s23_s_7:SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[1,0,2,4],false):=mkSlice (w:=8) s23_B s20_B s20_L (by decide+kernel)
theorem s23_s_8:SliceProp true s23_R s23_T (0xffff0000ffff0000,4,[3,2,1,0],true):=mkSlice (w:=16) s23_B s21_B s21_L (by decide+kernel)
theorem s23_s_9:SliceProp true s23_R s23_T (0xffff0000ffff,4,[1,2,0,3],false):=mkSlice (w:=0) s23_B s22_B s22_L (by decide+kernel)
def s23_Z:List SliceD:=[(0x11001100110011,3,[2,4],false),(0x1111111111111111,4,[2,3,4],false),(0x505050505050505,4,[1,3,4],false),(0x55005500550055,4,[1,2,4],false),(0x3333333333333333,6,[2,0,4,3],false),(0xf0f0f0f0f0f0f0f,6,[1,0,4,3],false),(0xf000f000f000f,4,[0,1,4],false),(0xff00ff00ff00ff00,4,[1,0,2,4],false),(0xffff0000ffff0000,4,[3,2,1,0],true),(0xffff0000ffff,4,[1,2,0,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
 · exact s23_s_2
 · exact s23_s_3
 · exact s23_s_4
 · exact s23_s_5
 · exact s23_s_6
 · exact s23_s_7
 · exact s23_s_8
 · exact s23_s_9
def s23_C:=uC [0x480800e01802804006008008000a]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[1,2,3,4,5,6,7,10,11,12,14,15,16,17,19,21,23,27,31],[0,8,9,13,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[2,4,8,16,32,64,0x80,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000,0x8000000,0x80000000]
def s23_QM:List Nat:=[1,0x100,0x200,0x2000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s23_C16:=toC16 s23_t.cuts
set_option maxHeartbeats 0 in
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 10 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (65541,4)) else (bif bt v 3 then (65539,4) else (65537,4))) else (bif bt v 2 then (bif bt v 3 then (13,4) else (11,4)) else (bif bt v 3 then (9,4) else (2,4)))) else (bif bt v 1 then (1,2) else (0,2)))
def s23s:=Packed.states g_in5 g_bank 8
def s23h:=Packed.hints s23_code
def s23_d_5:=s23s 3 [0x93e60bc10a5d]
theorem s23_l_5:LevelN true s23_T 5 s23_d_5:=levelStep_fast (nx:=[]) (s23h 3 13 [85]) s23_cfg (LevelN_nil true s23_T 4) rfl (by decide+kernel)
def s23_x_5:=toC256 s23_d_5
def s23_d_6:=s23s 7 [0x4ac4a4fddf147eef823f64b7]
theorem s23_l_6:LevelN true s23_T 6 s23_d_6:=levelStep_fast (nx:=s23_x_5) (s23h 38 13 [0x8457985798b48d8114cb4e06c35b2]) s23_cfg s23_l_5 rfl (by decide+kernel)
def s23_x_6:=toC256 s23_d_6
def s23_d_7:=s23s 1 [0xff]
theorem s23_l_7:LevelN true s23_T 7 s23_d_7:=levelStep_fast (nx:=s23_x_6) (s23h 12 13 [0xf8a7bfe15ce]) s23_cfg s23_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L:LowN true s23_R s23_T 8:=lowSearch s23_B s23_l_7 (by decide+kernel)

def s24_T:Nat:=0x1ada1ada1ada1ada
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x3300330033003300,3,[0,2],false):=mkSlice (w:=8) s24_B s0_B s0_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f0,3,[3,0,1],true):=mkSlice (w:=4) s24_B s7_B s7_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xff00ff00ff00ff,4,[1,0,2],false):=mkSlice (w:=0) s24_B s16_B s16_L (by decide+kernel)
theorem s24_s_3:SliceProp true s24_R s24_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s24_B s11_B s11_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x3300330033003300,3,[0,2],false),(0xf0f0f0f0f0f0f0f0,3,[3,0,1],true),(0xff00ff00ff00ff,4,[1,0,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
 · exact s24_s_3
def s24_C:=uC [0x60080080004]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,8,16,64,0x80,0x200,0x800,0x1000]
def s24_QM:List Nat:=[1,4,32,0x100,0x400,0x2000,0x4000,0x8000]
def s24_C16:=toC16 s24_t.cuts
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 4 0xff 0x100 0x101010101010101 0xffffffffffffffff s24_PM s24_QM s24_C16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s24s:=Packed.states g_in4 g_bank 8
def s24h:=Packed.hints s24_code
def s24_d_4:=s24s 3 [0x22372024df]
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nx:=[]) (s24h 2 7 [0x93]) s24_cfg (LevelN_nil true s24_T 3) rfl (by decide+kernel)
def s24_x_4:=toC256 s24_d_4
def s24_d_5:=s24s 1 [0x7f]
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nx:=s24_x_4) (s24h 7 7 [0x911]) s24_cfg s24_l_4 rfl (by decide+kernel)
theorem s24_L:LowN true s24_R s24_T 6:=lowSearch s24_B s24_l_5 (by decide+kernel)

def s25_T:Nat:=0x8bfc8bfc8bfc8bfc
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s25_B s0_B s0_L (by decide+kernel)
theorem s25_s_1:SliceProp true s25_R s25_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s25_B s2_B s2_L (by decide+kernel)
theorem s25_s_2:SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s25_B s16_B s16_L (by decide+kernel)
def s25_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s25_s_0
 · exact s25_s_1
 · exact s25_s_2
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[2,3,4,5,6,7,8,9,11,15],[0,1,10,12,13,14])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[4,8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def s25_QM:List Nat:=[1,2,0x400,0x1000,0x2000,0x4000]
def s25_C16:=toC16 s25_t.cuts
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 3 63 64 0x41041041041041 0xfffffffffffffff s25_PM s25_QM s25_C16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (0,1))
def s25s:=Packed.states g_in4 g_bank 8
def s25h:=Packed.hints s25_code
def s25_d_5:=s25s 1 [0x7f]
theorem s25_l_5:LevelN true s25_T 5 s25_d_5:=levelStep_fast (nx:=[]) (s25h 3 6 [36]) s25_cfg (LevelN_nil true s25_T 4) rfl (by decide+kernel)
theorem s25_L:LowN true s25_R s25_T 6:=lowSearch s25_B s25_l_5 (by decide+kernel)

def s26_T:Nat:=0xacfcacfcacfcacfc
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s26_B s11_B s11_L (by decide+kernel)
def s26_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s26_QM:List Nat:=[1,2,0x100,0x200,0x1000,0x4000]
def s26_C16:=toC16 s26_t.cuts
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 63 64 0x41041041041041 0xfffffffffffffff s26_PM s26_QM s26_C16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 8
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [0x7f]
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nx:=[]) (s26h 0 4 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl (by decide+kernel)
theorem s26_L:LowN true s26_R s26_T 4:=lowSearch s26_B s26_l_3 (by decide+kernel)

def s27_T:Nat:=0x256de560256de56
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,10,26)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0x33000000330000,3,[0,2],false):=mkSlice (w:=16) s27_B s0_B s0_L (by decide+kernel)
theorem s27_s_1:SliceProp true s27_R s27_T (0x3300330033003300,4,[0,4,2],false):=mkSlice (w:=8) s27_B s3_B s3_L (by decide+kernel)
theorem s27_s_2:SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false):=mkSlice (w:=0) s27_B s24_B s24_L (by decide+kernel)
theorem s27_s_3:SliceProp true s27_R s27_T (0xcccccccccccccccc,3,[4,0,3],true):=mkSlice (w:=2) s27_B s7_B s7_L (by decide+kernel)
theorem s27_s_4:SliceProp true s27_R s27_T (0xc0c0c0c0c0c0c0c0,3,[4,0,3],true):=mkSlice (w:=6) s27_B s7_B s7_L (by decide+kernel)
theorem s27_s_5:SliceProp true s27_R s27_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s27_B s19_B s19_L (by decide+kernel)
theorem s27_s_6:SliceProp true s27_R s27_T (0x330000003300,3,[0,2],false):=mkSlice (w:=8) s27_B s0_B s0_L (by decide+kernel)
theorem s27_s_7:SliceProp true s27_R s27_T (0xaaaaaaaaaaaaaaaa,4,[4,2,1,3],true):=mkSlice (w:=1) s27_B s26_B s26_L (by decide+kernel)
theorem s27_s_8:SliceProp true s27_R s27_T (0xffff0000ffff,6,[3,1,2,0],false):=mkSlice (w:=0) s27_B s25_B s25_L (by decide+kernel)
def s27_Z:List SliceD:=[(0x33000000330000,3,[0,2],false),(0x3300330033003300,4,[0,4,2],false),(0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false),(0xcccccccccccccccc,3,[4,0,3],true),(0xc0c0c0c0c0c0c0c0,3,[4,0,3],true),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0x330000003300,3,[0,2],false),(0xaaaaaaaaaaaaaaaa,4,[4,2,1,3],true),(0xffff0000ffff,6,[3,1,2,0],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s27_s_0
 · exact s27_s_1
 · exact s27_s_2
 · exact s27_s_3
 · exact s27_s_4
 · exact s27_s_5
 · exact s27_s_6
 · exact s27_s_7
 · exact s27_s_8
def s27_C:=uC [0x800e018028040060080080009]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[1,2,4,6,9,10,11,12,14,15,17,18,20,22,25],[0,3,5,7,8,13,16,19,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,4,16,64,0x200,0x400,0x800,0x1000,0x4000,0x8000,0x20000,0x40000,0x100000,0x400000,0x2000000]
def s27_QM:List Nat:=[1,8,32,0x80,0x100,0x2000,0x10000,0x80000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s27_C16:=toC16 s27_t.cuts
set_option maxHeartbeats 0 in
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 9 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s27_PM s27_QM s27_C16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65544,5) else (7,5)) else (65541,4)) else (bif bt v 3 then (65539,4) else (9,4))) else (bif bt v 2 then (65537,3) else (2,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s27s:=Packed.states g_in5 g_bank 8
def s27h:=Packed.hints s27_code
def s27_d_5:=s27s 3 [0x12f4969dd80e73]
theorem s27_l_5:LevelN true s27_T 5 s27_d_5:=levelStep_fast (nx:=[]) (s27h 12 12 [0x48d6122]) s27_cfg (LevelN_nil true s27_T 4) rfl (by decide+kernel)
def s27_x_5:=toC256 s27_d_5
def s27_d_6:=s27s 3 [0x30371c0c3f]
theorem s27_l_6:LevelN true s27_T 6 s27_d_6:=levelStep_fast (nx:=s27_x_5) (s27h 30 12 [0xc2129a0e508c88797c6c17]) s27_cfg s27_l_5 rfl (by decide+kernel)
def s27_x_6:=toC256 s27_d_6
def s27_d_7:=s27s 1 [0xff]
theorem s27_l_7:LevelN true s27_T 7 s27_d_7:=levelStep_fast (nx:=s27_x_6) (s27h 13 12 [0xcf59484e45f]) s27_cfg s27_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L:LowN true s27_R s27_T 8:=lowSearch s27_B s27_l_7 (by decide+kernel)

def s28_T:Nat:=0x8bde8bde8bde8bde
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0x1111111111111111,3,[2,3],false):=mkSlice (w:=0) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_1:SliceProp true s28_R s28_T (0x33003300330033,3,[0,2],false):=mkSlice (w:=0) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_2:SliceProp true s28_R s28_T (0x505050505050505,3,[1,3],false):=mkSlice (w:=0) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_3:SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s28_B s4_B s4_L (by decide+kernel)
theorem s28_s_4:SliceProp true s28_R s28_T (0xff00ff00ff00ff,4,[1,0,2],false):=mkSlice (w:=0) s28_B s4_B s4_L (by decide+kernel)
theorem s28_s_5:SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f0,3,[3,0,1],true):=mkSlice (w:=4) s28_B s11_B s11_L (by decide+kernel)
def s28_Z:List SliceD:=[(0x1111111111111111,3,[2,3],false),(0x33003300330033,3,[0,2],false),(0x505050505050505,3,[1,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff,4,[1,0,2],false),(0xf0f0f0f0f0f0f0f0,3,[3,0,1],true)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s28_s_0
 · exact s28_s_1
 · exact s28_s_2
 · exact s28_s_3
 · exact s28_s_4
 · exact s28_s_5
def s28_C:=uC [0x28040060080080006]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[1,2,3,4,6,7,8,9,11,15],[0,5,10,12,13,14])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[2,4,8,16,64,0x80,0x100,0x200,0x800,0x8000]
def s28_QM:List Nat:=[1,32,0x400,0x1000,0x2000,0x4000]
def s28_C16:=toC16 s28_t.cuts
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 6 63 64 0x41041041041041 0xfffffffffffffff s28_PM s28_QM s28_C16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (65540,4)) else (bif bt v 3 then (65539,4) else (65537,4))) else (1,2)) else (0,1))
def s28s:=Packed.states g_in4 g_bank 8
def s28h:=Packed.hints s28_code
def s28_d_5:=s28s 7 [0x1f8fa20f7607d9a1df29f]
theorem s28_l_5:LevelN true s28_T 5 s28_d_5:=levelStep_fast (nx:=[]) (s28h 21 9 [0x596ca51722]) s28_cfg (LevelN_nil true s28_T 4) rfl (by decide+kernel)
def s28_x_5:=toC256 s28_d_5
def s28_d_6:=s28s 1 [0x7f]
theorem s28_l_6:LevelN true s28_T 6 s28_d_6:=levelStep_fast (nx:=s28_x_5) (s28h 11 9 [0xc63f7d]) s28_cfg s28_l_5 rfl (by decide+kernel)
theorem s28_L:LowN true s28_R s28_T 7:=lowSearch s28_B s28_l_6 (by decide+kernel)

def s29_T:Nat:=0x888bdcde888bdcde
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xff00ff00ff00ff,7,[0,1,2,4],false):=mkSlice (w:=0) s29_B s28_B s28_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xff00ff00ff00ff,7,[0,1,2,4],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s29_s_0
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[1,2,3,4,6,7,10,11,12,14,15,16,17,19,23,27,31],[0,5,8,9,13,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,4,8,16,64,0x80,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x80000,0x800000,0x8000000,0x80000000]
def s29_QM:List Nat:=[1,32,0x100,0x200,0x2000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s29_C16:=toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 1 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s29_PM s29_QM s29_C16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s29s:=Packed.states g_in5 g_bank 8
def s29h:=Packed.hints s29_code
def s29_d_7:=s29s 1 [0xff]
theorem s29_l_7:LevelN true s29_T 7 s29_d_7:=levelStep_fast (nx:=[]) (s29h 0 4 [0]) s29_cfg (LevelN_nil true s29_T 6) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L:LowN true s29_R s29_T 8:=lowSearch s29_B s29_l_7 (by decide+kernel)

def s30_T:Nat:=0x2ee02ee02ee02ee
def s30_R:List Nat:=[0,1,2,3]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
def s30_Z:List SliceD:=[]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=fun _ h=>by cases h
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide)) (by decide+kernel)
def s30_PM:List Nat:=[2,4,8,32,64,0x80,0x200]
def s30_QM:List Nat:=[1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s30_C16:=toC16 s30_t.cuts
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s30_PM s30_QM s30_C16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in4 g_bank 8
def s30h:=Packed.hints s30_code
def s30_d_3:=s30s 1 [0x7f]
theorem s30_l_3:LevelN true s30_T 3 s30_d_3:=levelStep_fast (nx:=[]) (s30h 0 3 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl (by decide+kernel)
theorem s30_L:LowN true s30_R s30_T 4:=lowSearch s30_B s30_l_3 (by decide+kernel)

def s31_T:Nat:=0x8f808f808f808f8
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s31_B s11_B s11_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[8,16,32,64,0x80,0x800]
def s31_QM:List Nat:=[1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s31_C16:=toC16 s31_t.cuts
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s31_PM s31_QM s31_C16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s31s:=Packed.states g_in4 g_bank 8
def s31h:=Packed.hints s31_code
def s31_d_3:=s31s 1 [0x7f]
theorem s31_l_3:LevelN true s31_T 3 s31_d_3:=levelStep_fast (nx:=[]) (s31h 0 4 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl (by decide+kernel)
theorem s31_L:LowN true s31_R s31_T 4:=lowSearch s31_B s31_l_3 (by decide+kernel)

def s32_T:Nat:=0xacecacecacecacec
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
def s32_Z:List SliceD:=[]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=fun _ h=>by cases h
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide)) (by decide+kernel)
def s32_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s32_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x4000]
def s32_C16:=toC16 s32_t.cuts
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s32_PM s32_QM s32_C16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s32s:=Packed.states g_in4 g_bank 8
def s32h:=Packed.hints s32_code
def s32_d_3:=s32s 1 [0x7f]
theorem s32_l_3:LevelN true s32_T 3 s32_d_3:=levelStep_fast (nx:=[]) (s32h 0 3 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl (by decide+kernel)
theorem s32_L:LowN true s32_R s32_T 4:=lowSearch s32_B s32_l_3 (by decide+kernel)

def s33_T:Nat:=0xac00ac00ac00ac
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
def s33_Z:List SliceD:=[]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=fun _ h=>by cases h
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide)) (by decide+kernel)
def s33_PM:List Nat:=[4,8,32,0x80]
def s33_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s33_C16:=toC16 s33_t.cuts
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 0 0xfff 0x1000 0x1001001001 0xffffffffffff s33_PM s33_QM s33_C16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s33s:=Packed.states g_in4 g_bank 8
def s33h:=Packed.hints s33_code
def s33_d_3:=s33s 1 [0x7f]
theorem s33_l_3:LevelN true s33_T 3 s33_d_3:=levelStep_fast (nx:=[]) (s33h 0 3 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl (by decide+kernel)
theorem s33_L:LowN true s33_R s33_T 4:=lowSearch s33_B s33_l_3 (by decide+kernel)

def s34_T:Nat:=0xacffec00acffec
def s34_R:List Nat:=[0,1,2,3,4]
def s34_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,6,22)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s34_B s32_B s32_L (by decide+kernel)
theorem s34_s_1:SliceProp true s34_R s34_T (0xa0a0a0a0a0a0a0a,3,[1,3,4],false):=mkSlice (w:=1) s34_B s11_B s11_L (by decide+kernel)
theorem s34_s_2:SliceProp true s34_R s34_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s34_B s11_B s11_L (by decide+kernel)
theorem s34_s_3:SliceProp true s34_R s34_T (0x5555555555555555,4,[1,3,2,4],false):=mkSlice (w:=0) s34_B s30_B s30_L (by decide+kernel)
theorem s34_s_4:SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s34_B s21_B s21_L (by decide+kernel)
theorem s34_s_5:SliceProp true s34_R s34_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s34_B s33_B s33_L (by decide+kernel)
theorem s34_s_6:SliceProp true s34_R s34_T (0xff000000ff0000,3,[0,1,2],false):=mkSlice (w:=16) s34_B s7_B s7_L (by decide+kernel)
theorem s34_s_7:SliceProp true s34_R s34_T (0x3333333333333333,4,[0,2,3,4],false):=mkSlice (w:=0) s34_B s31_B s31_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xa0a0a0a0a0a0a0a,3,[1,3,4],false),(0x3030303030303030,3,[0,3,4],false),(0x5555555555555555,4,[1,3,2,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xff000000ff0000,3,[0,1,2],false),(0x3333333333333333,4,[0,2,3,4],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s34_s_0
 · exact s34_s_1
 · exact s34_s_2
 · exact s34_s_3
 · exact s34_s_4
 · exact s34_s_5
 · exact s34_s_6
 · exact s34_s_7
def s34_C:=uC [0xe018028040060080080008]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,23],[0,1,4,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[4,8,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x800000]
def s34_QM:List Nat:=[1,2,16,0x10000,0x20000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s34_C16:=toC16 s34_t.cuts
set_option maxHeartbeats 0 in
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 8 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s34_PM s34_QM s34_C16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (65539,6)) else (65544,5)) else (bif bt v 4 then (65541,5) else (65538,5))) else (bif bt v 3 then (bif bt v 4 then (9,5) else (8,5)) else (2,4))) else (65537,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s34s:=Packed.states g_in5 g_bank 8
def s34h:=Packed.hints s34_code
def s34_d_3:=s34s 1 [0x64ad69]
theorem s34_l_3:LevelN true s34_T 3 s34_d_3:=levelStep_fast (nx:=[]) (s34h 0 11 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl (by decide+kernel)
def s34_x_3:=toC256 s34_d_3
def s34_d_4:=s34s 6 [0x325b6887d9485cab47ac926b955bd]
theorem s34_l_4:LevelN true s34_T 4 s34_d_4:=levelStep_fast (nx:=s34_x_3) (s34h 4 11 [0x5c4]) s34_cfg s34_l_3 rfl (by decide+kernel)
def s34_x_4:=toC256 s34_d_4
def s34_d_5:=s34s 10 [0x2647e377c7f310fdb23f5789424049bd]
theorem s34_l_5:LevelN true s34_T 5 s34_d_5:=levelStep_fast (nx:=s34_x_4) (s34h 28 11 [0x1f93e4ec86e775b4607197c64]) s34_cfg s34_l_4 rfl (by decide+kernel)
def s34_x_5:=toC256 s34_d_5
def s34_d_6:=s34s 1 [0xff]
theorem s34_l_6:LevelN true s34_T 6 s34_d_6:=levelStep_fast (nx:=s34_x_5) (s34h 29 11 [0xd9c071369586be038883c3a]) s34_cfg s34_l_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L:LowN true s34_R s34_T 7:=lowSearch s34_B s34_l_6 (by decide+kernel)

def s35_T:Nat:=0x3aa03aa03aa03aa
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0x3333333333333333,3,[0,3,2],false):=mkSlice (w:=0) s35_B s11_B s11_L (by decide+kernel)
def s35_Z:List SliceD:=[(0x3333333333333333,3,[0,3,2],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[2,8,32,0x80,0x100,0x200]
def s35_QM:List Nat:=[1,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s35_C16:=toC16 s35_t.cuts
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s35_PM s35_QM s35_C16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s35s:=Packed.states g_in4 g_bank 8
def s35h:=Packed.hints s35_code
def s35_d_3:=s35s 1 [0x7f]
theorem s35_l_3:LevelN true s35_T 3 s35_d_3:=levelStep_fast (nx:=[]) (s35h 0 4 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl (by decide+kernel)
theorem s35_L:LowN true s35_R s35_T 4:=lowSearch s35_B s35_l_3 (by decide+kernel)

def s36_T:Nat:=0xaacfaa00aacfaa
def s36_R:List Nat:=[0,1,2,3,4]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,8,12),(3,0,8),(4,8,24)]
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
theorem s36_s_0:SliceProp true s36_R s36_T (0x3333333333333333,4,[0,2,4,3],false):=mkSlice (w:=0) s36_B s35_B s35_L (by decide+kernel)
def s36_Z:List SliceD:=[(0x3333333333333333,4,[0,2,4,3],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=by
 intro s hs;simp only [s36_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s36_s_0
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[1,3,5,7,8,9,10,11,14,15,17,19,21,23],[0,2,4,6,12,13,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide+kernel)) (by decide+kernel)
def s36_PM:List Nat:=[2,8,32,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000]
def s36_QM:List Nat:=[1,4,16,64,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s36_C16:=toC16 s36_t.cuts
set_option maxHeartbeats 0 in
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 1 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s36_PM s36_QM s36_C16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s36s:=Packed.states g_in5 g_bank 8
def s36h:=Packed.hints s36_code
def s36_d_4:=s36s 1 [0xff]
theorem s36_l_4:LevelN true s36_T 4 s36_d_4:=levelStep_fast (nx:=[]) (s36h 0 4 [0]) s36_cfg (LevelN_nil true s36_T 3) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L:LowN true s36_R s36_T 5:=lowSearch s36_B s36_l_4 (by decide+kernel)

def s37_T:Nat:=0x7f007f007f007f0
def s37_R:List Nat:=[0,1,2,3]
def s37_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem s37_B:baseOK s37_T s37_R s37_E=true:=by decide+kernel
theorem s37_s_0:SliceProp true s37_R s37_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3],false):=mkSlice (w:=1) s37_B s3_B s3_L (by decide+kernel)
def s37_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false)]
theorem s37_Z_ok:∀ s ∈ s37_Z,SliceProp true s37_R s37_T s:=by
 intro s hs;simp only [s37_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s37_s_0
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide+kernel)) (by decide+kernel)
def s37_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x400]
def s37_QM:List Nat:=[1,2,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def s37_C16:=toC16 s37_t.cuts
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s37_PM s37_QM s37_C16:=mkDagCfg s37_B s37_tp (by decide+kernel)
def s37_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s37s:=Packed.states g_in4 g_bank 8
def s37h:=Packed.hints s37_code
def s37_d_4:=s37s 1 [0x7f]
theorem s37_l_4:LevelN true s37_T 4 s37_d_4:=levelStep_fast (nx:=[]) (s37h 0 4 [0]) s37_cfg (LevelN_nil true s37_T 3) rfl (by decide+kernel)
theorem s37_L:LowN true s37_R s37_T 5:=lowSearch s37_B s37_l_4 (by decide+kernel)

def s38_T:Nat:=0xaca0aca0aca0aca
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s38_B:baseOK s38_T s38_R s38_E=true:=by decide+kernel
theorem s38_s_0:SliceProp true s38_R s38_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s38_B s11_B s11_L (by decide+kernel)
def s38_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z,SliceProp true s38_R s38_T s:=by
 intro s hs;simp only [s38_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s38_s_0
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide+kernel)) (by decide+kernel)
def s38_PM:List Nat:=[2,8,64,0x80,0x200,0x800]
def s38_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s38_C16:=toC16 s38_t.cuts
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s38_PM s38_QM s38_C16:=mkDagCfg s38_B s38_tp (by decide+kernel)
def s38_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s38s:=Packed.states g_in4 g_bank 8
def s38h:=Packed.hints s38_code
def s38_d_3:=s38s 1 [0x7f]
theorem s38_l_3:LevelN true s38_T 3 s38_d_3:=levelStep_fast (nx:=[]) (s38h 0 4 [0]) s38_cfg (LevelN_nil true s38_T 2) rfl (by decide+kernel)
theorem s38_L:LowN true s38_R s38_T 4:=lowSearch s38_B s38_l_3 (by decide+kernel)

def stop_T:Nat:=0x8a88dfdd8bbbceee
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,5,13),(4,0,16),(5,0,32)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0x100010001000100,3,[4,5],false):=mkSlice (w:=8) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0x222200002222,3,[2,5,3],true):=mkSlice (w:=1) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0x5000500,3,[1,4],false):=mkSlice (w:=8) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0x333300003333,6,[5,3,0,2],false):=mkSlice (w:=0) stop_B s24_B s24_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0x10001000100010,3,[4,5],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0x55555555,5,[2,3,1,4],false):=mkSlice (w:=0) stop_B s37_B s37_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0x55005500,4,[1,2,4],false):=mkSlice (w:=8) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0x300000003,3,[0,5],false):=mkSlice (w:=0) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0x1100110011001100,4,[5,2,4],false):=mkSlice (w:=8) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0x1111111111111111,5,[2,3,5,4],false):=mkSlice (w:=0) stop_B s37_B s37_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0x500050,3,[1,4],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0x50505050,4,[1,3,4],false):=mkSlice (w:=4) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0x1010101010101010,4,[5,3,4],false):=mkSlice (w:=4) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0xff00ff00,6,[1,0,4,2],false):=mkSlice (w:=8) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0xffff0000ffff0000,7,[2,5,3,1,0],true):=mkSlice (w:=16) stop_B s34_B s34_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0x30300000303,4,[3,0,5],false):=mkSlice (w:=0) stop_B s16_B s16_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0xf0f0f0f0,6,[1,0,4,3],false):=mkSlice (w:=4) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0x3300330000000000,3,[2,4,0],true):=mkSlice (w:=40) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0xf000f000f000f,7,[0,1,5,4],false):=mkSlice (w:=0) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0x303000003030,4,[5,3,0],false):=mkSlice (w:=4) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0xff000000,3,[2,1,0],true):=mkSlice (w:=24) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0x3333333333333333,8,[5,0,4,3,2],false):=mkSlice (w:=0) stop_B s27_B s27_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0x2222000022220000,3,[2,5,3],true):=mkSlice (w:=17) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0xf000f00000000000,3,[4,0,1],true):=mkSlice (w:=44) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0x1000100010001,3,[4,5],false):=mkSlice (w:=0) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0x3300330033003300,6,[5,0,4,2],false):=mkSlice (w:=8) stop_B s19_B s19_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0x303030303030303,6,[3,0,4,5],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0x303030300000000,3,[4,0,3],true):=mkSlice (w:=32) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0xffffffff00000000,5,[4,2,3,0,1],true):=mkSlice (w:=32) stop_B s36_B s36_L (by decide+kernel)
theorem stop_s_29:SliceProp true stop_R stop_T (0x5000500050005,4,[1,5,4],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_30:SliceProp true stop_R stop_T (0x3333333300000000,4,[2,4,0,3],true):=mkSlice (w:=32) stop_B s26_B s26_L (by decide+kernel)
theorem stop_s_31:SliceProp true stop_R stop_T (0xff00ff0000000000,4,[4,2,0,1],true):=mkSlice (w:=40) stop_B s38_B s38_L (by decide+kernel)
theorem stop_s_32:SliceProp true stop_R stop_T (0xffff0000,4,[2,3,1,0],true):=mkSlice (w:=16) stop_B s31_B s31_L (by decide+kernel)
theorem stop_s_33:SliceProp true stop_R stop_T (0xf000f000f000f0,7,[0,1,5,4],false):=mkSlice (w:=4) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_34:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,8,[0,1,5,2,4],false):=mkSlice (w:=8) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_35:SliceProp true stop_R stop_T (0xf0f00000,3,[3,1,0],true):=mkSlice (w:=20) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_36:SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,4,[2,5,3,1],true):=mkSlice (w:=17) stop_B s33_B s33_L (by decide+kernel)
theorem stop_s_37:SliceProp true stop_R stop_T (0xf0f0f0f00000000,4,[4,1,3,0],true):=mkSlice (w:=32) stop_B s35_B s35_L (by decide+kernel)
theorem stop_s_38:SliceProp true stop_R stop_T (0x50005,3,[1,4],false):=mkSlice (w:=0) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_39:SliceProp true stop_R stop_T (0x3333000033330000,4,[2,5,3,0],true):=mkSlice (w:=16) stop_B s32_B s32_L (by decide+kernel)
theorem stop_s_40:SliceProp true stop_R stop_T (0xf0000000f0,4,[1,0,5],false):=mkSlice (w:=4) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_41:SliceProp true stop_R stop_T (0xf000f000000000,3,[4,0,1],true):=mkSlice (w:=36) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_42:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,8,[0,1,5,3,4],false):=mkSlice (w:=4) stop_B s29_B s29_L (by decide+kernel)
theorem stop_s_43:SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[5,1,3,0],true):=mkSlice (w:=16) stop_B s30_B s30_L (by decide+kernel)
theorem stop_s_44:SliceProp true stop_R stop_T (0xf000f,4,[0,1,4],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_45:SliceProp true stop_R stop_T (0xf0000000f00000,3,[5,1,0],true):=mkSlice (w:=20) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_46:SliceProp true stop_R stop_T (0xf000f000f000f000,4,[1,0,5,4],false):=mkSlice (w:=12) stop_B s20_B s20_L (by decide+kernel)
theorem stop_s_47:SliceProp true stop_R stop_T (0xff0000ffff0000ff,9,[0,1,5,2,3],false):=mkSliceEq (w:=0) (vi:=3) (vj:=4) (ng:=false) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_48:SliceProp true stop_R stop_T (0xf0f0f0ff0f0f0f0,9,[3,2,4,1,0],true):=mkSliceEq (w:=0) (vi:=2) (vj:=5) (ng:=true) stop_B s18_B s18_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x100010001000100,3,[4,5],false),(0x222200002222,3,[2,5,3],true),(0x5000500,3,[1,4],false),(0x333300003333,6,[5,3,0,2],false),(0x10001000100010,3,[4,5],false),(0x55555555,5,[2,3,1,4],false),(0x55005500,4,[1,2,4],false),(0x300000003,3,[0,5],false),(0x1100110011001100,4,[5,2,4],false),(0x1111111111111111,5,[2,3,5,4],false),(0x500050,3,[1,4],false),(0x50505050,4,[1,3,4],false),(0x1010101010101010,4,[5,3,4],false),(0xff00ff00,6,[1,0,4,2],false),(0xffff0000ffff0000,7,[2,5,3,1,0],true),(0x30300000303,4,[3,0,5],false),(0xf0f0f0f0,6,[1,0,4,3],false),(0x3300330000000000,3,[2,4,0],true),(0xf000f000f000f,7,[0,1,5,4],false),(0x303000003030,4,[5,3,0],false),(0xff000000,3,[2,1,0],true),(0x3333333333333333,8,[5,0,4,3,2],false),(0x2222000022220000,3,[2,5,3],true),(0xf000f00000000000,3,[4,0,1],true),(0x1000100010001,3,[4,5],false),(0x3300330033003300,6,[5,0,4,2],false),(0x303030303030303,6,[3,0,4,5],false),(0x303030300000000,3,[4,0,3],true),(0xffffffff00000000,5,[4,2,3,0,1],true),(0x5000500050005,4,[1,5,4],false),(0x3333333300000000,4,[2,4,0,3],true),(0xff00ff0000000000,4,[4,2,0,1],true),(0xffff0000,4,[2,3,1,0],true),(0xf000f000f000f0,7,[0,1,5,4],false),(0xff00ff00ff00ff00,8,[0,1,5,2,4],false),(0xf0f00000,3,[3,1,0],true),(0xaaaa0000aaaa0000,4,[2,5,3,1],true),(0xf0f0f0f00000000,4,[4,1,3,0],true),(0x50005,3,[1,4],false),(0x3333000033330000,4,[2,5,3,0],true),(0xf0000000f0,4,[1,0,5],false),(0xf000f000000000,3,[4,0,1],true),(0xf0f0f0f0f0f0f0f0,8,[0,1,5,3,4],false),(0xf0f00000f0f0000,4,[5,1,3,0],true),(0xf000f,4,[0,1,4],false),(0xf0000000f00000,3,[5,1,0],true),(0xf000f000f000f000,4,[1,0,5,4],false),(0xff0000ffff0000ff,9,[0,1,5,2,3],false),(0xf0f0f0ff0f0f0f0,9,[3,2,4,1,0],true)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact stop_s_46
 · exact stop_s_47
 · exact stop_s_48
def stop_C:=uC [0xa082a1521418541c312438628870c110e20324420643813041082a1504a0901180b082a1510321a200438618871009221812423064481001f03c3124484148901d0380480d81a1032060640c04111502a05c4008188291502c1024540a0131812240446148701001e0380680c0160280480800e01802804006008008003d,0x2f06020e4bc4149790192f1012440a8170c090d19510041c0b44149510092a05820043415900901a221072061222068346588051110192a19910308d61c20e4481488111905030243861440d0702718510041c08481c8702221]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[1,2,3,5,6,7,9,10,11,14,15,16,17,19,20,21,23,24,25,27,31,32,34,35,36,38,39,40,41,42,43,44,46,47,51,55,57,59,63],[0,4,8,12,13,18,22,26,28,29,30,33,37,45,48,49,50,52,53,54,56,58,60,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x2000000,0x8000000,0x80000000,0x100000000,0x400000000,0x800000000,0x1000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x800000000000,0x8000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,16,0x100,0x1000,0x2000,0x40000,0x400000,0x4000000,0x10000000,0x20000000,0x40000000,0x200000000,0x2000000000,0x200000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 94 0x1ffffff 0x2000000 (ofL [0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (152,11) else (149,11)) else (bif bt v 10 then (148,11) else (147,11))) else (bif bt v 9 then (101,10) else (98,10))) else (bif bt v 8 then (bif bt v 9 then (97,10) else (60,10)) else (bif bt v 9 then (59,10) else (56,10)))) else (bif bt v 7 then (bif bt v 8 then (69,9) else (68,9)) else (bif bt v 8 then (67,9) else (62,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (58,9) else (57,9)) else (bif bt v 8 then (55,9) else (54,9))) else (bif bt v 7 then (bif bt v 8 then (51,9) else (50,9)) else (bif bt v 8 then (49,9) else (48,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (47,9) else (45,9)) else (bif bt v 8 then (42,9) else (40,9))) else (bif bt v 7 then (bif bt v 8 then (39,9) else (36,9)) else (bif bt v 8 then (32,9) else (30,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (29,9) else (12,9)) else (bif bt v 8 then (11,9) else (3,9))) else (bif bt v 7 then (44,8) else (43,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (38,8) else (37,8)) else (bif bt v 7 then (35,8) else (34,8))) else (bif bt v 6 then (bif bt v 7 then (33,8) else (31,8)) else (bif bt v 7 then (28,8) else (27,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (26,8) else (25,8)) else (bif bt v 7 then (24,8) else (22,8))) else (bif bt v 6 then (bif bt v 7 then (21,8) else (9,8)) else (23,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (20,7) else (19,7)) else (bif bt v 6 then (16,7) else (14,7))) else (bif bt v 5 then (bif bt v 6 then (10,7) else (8,7)) else (bif bt v 6 then (5,7) else (4,7)))) else (bif bt v 4 then (bif bt v 5 then (65544,6) else (65540,6)) else (bif bt v 5 then (65538,6) else (18,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (17,6) else (15,6)) else (bif bt v 5 then (13,6) else (6,6))) else (bif bt v 4 then (65543,5) else (65542,5))) else (bif bt v 3 then (bif bt v 4 then (65541,5) else (65539,5)) else (bif bt v 4 then (65537,5) else (7,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65536,4) else (2,4)) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 8
def stoph:=Packed.hints stop_code
def stop_d_4:=stops 7 [0x1c581247116cc56733018c88688060831391]
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nx:=[]) (stoph 0 97 [0]) stop_cfg (LevelN_nil true stop_T 3) rfl (by decide+kernel)
def stop_x_4:=toC256 stop_d_4
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 94 0x1ffffff 0x2000000 (ofL [0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) stop_PM stop_QM stop_C16 stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nx:=stop_x_4) hs stop_cfg stop_l_4 rfl h
def stopd5_0:=stops 32 [0x538f270cee15d10d100cc8002409f84dd88386443a041821fc2240f3403730644340833a89008c00dc30f96414cd0af69cd8e1761a19a9a4c8299824810fc628163310e060830fc2039587398e810c3380e561cd621b422cc06608393b1]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 34 97 [0x7f87bf86184ffdfc220710318d6602c930207d61861]) (by decide+kernel)
def stopd5_1:=stops 32 [0x8b52cc230e67255a3270e049164c0106c7c0bce38c8120da64824e9c7080870a8048e1138e100cb1b3999a2a21d020c48227844830e829aee3e4c809cc6db157004301f03621c0c69c55b28166655206983a0273838e1028d0002c011399]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 47 99 [0x70a19020708390c37f9e532790c9fe39cd22038476ffdfe2040a0cebc7280810cc4331]) (by decide+kernel)
def stopd5_2:=stops 5 [0x1534239c0524aca6636600922cfb9]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 4 97 [0x6bc2a52a5]) (by decide+kernel)
def stop_d_5:=(stopd5_0++(stopd5_1++stopd5_2))
theorem stop_l_5:stopL5 stop_d_5:=(LA stopl5_0 (LA stopl5_1 stopl5_2))
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 94 0x1ffffff 0x2000000 (ofL [0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 32 [0x211e1c7e395caab24b763380cac39bce84f6a94e443819c4493811c4c39c6490a6071c20e3610734c8224c36414ec20e71924856071c69b8d841cd3340928d9c500698e3e3b5aa7730a841f3aad47b8654aea9168982428fd9]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 81 97 [0x98414c6e723f9d238cd69358443a08af8110ea2bf1188dc231089788c44b8c61b8462112f119ce6e118852e2d7a0]) (by decide+kernel)
def stopd6_1:=stops 32 [0x11879bca0d9dbeaed36b7d5ec3d6fb3003179d8b48cefb3003351f1cc4191a0831f2b92348edb257044851f166032b0e673a10ed6390843858e420cd3310e06731e4e64729e0e621ce6337088801e1cb13b9]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 138 97 [0xc3f65fcb96a17e98c144917e60a97e828b56b5febb57e9838ed83ad7e1dd857e9068498bf0d1af124c966b4202162a621b9c32793511e738394ca67397f9fe1af303c43881881c4406231c280c3131c2f1814cc70976]) (by decide+kernel)
def stopd6_2:=stops 32 [0x38b5ec5a623bf26006369ea38aae68cd822410facb547728d90dd06aec80863704918cc80663643710d020c10fad404e47621030f72051403021d8860637500082144e72d2053b88606666118799c885000c30ff3]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 150 104 [0x12048a41a190ea4161b0ea6241189302132a460280a0c98f1040540100c81cb5073c08590e2b9e590c3cde3c26bc58e906973c336de05112992864341325dfa61c81c47023b3f431640c6031e7334303f9741a80d3850754eb5a]) (by decide+kernel)
def stopd6_3:=stops 32 [0x104dd3c69a7406e5bad8120595c830d88703389846811e719206b621a0019d4de823400f0c3eac885020cd5c815f3cc4a9c65d10a4d8662ba0d66df8b0031b2ed1c627bf16006365ec3894f7e4c00219613d3]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 180 110 [0xe41f911fc5b32c9880d05694b2181169432393ca647ccbbe4ecfe48148977f1064c81c470291d51419fa640c6031cd266c3088a05911f8c05165a9c28321d53b04721a0cc8b21fa8a35e07d781cb92e6bc74d7c45cb96b67e2990146101482d0158084507596a02daed08a74386d4bd839b]) (by decide+kernel)
def stopd6_4:=stops 32 [0x1028d00c0c36f9d34d753ac766310ed37b33a304303355e4cc8d37833135538c20cba69c4eb8ecc710ee9bd9ce8e087033aa94719e4e6474de0e626d5004821f6c82dcdd]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 113 129 [0x232c191450a3247a0c8e52041189a325e08978c644a7a2650385319d88ca248a0618a481d8c0a42c8fc328f248a4b8448a569b4011020acc106da8d9162bf6a51b4c3f]) (by decide+kernel)
def stopd6_5:=stops 32 [0x40438ba461338e100cd006cc2ef800e38dc41c766388770dece747043819c5793991c3783989c5490470c9c7081e6816e61d206927c0029c7c36686f905570020d1f85c826b8634e2ed875c002287139b]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 211 131 [0xf8012dc7feb204cf1ffd8f379625d2268c52fb531836925e91292012fc04b70c23e640e10243923ff76ff9ff06024b847dc8184091e023f8b423029128e31146209b08c7530090e023f9307eb93b28023b8023b90acfc8fd30046f110233808cea7689e4dc206c044f4b41a75af022f834044704a7a7022f81836a021fa3e298,0x5f2c012dc18139c04ef3a28139c011d7fe079fdff094e060409be8cb1ff0d0137cc015693f024b80c0812fd7fcffe809ae43fffe591c8fff]) (by decide+kernel)
def stopd6_6:=stops 32 [0x19768e466ea776db6533a552007c9240d7201bd6b844fab324876019d781117562bb44a8227d8e603a4bd009144d32d914cdb8248769534cbb3b53640b1aa86d3962a1a65728d922f39a6c1255a74e14f9041a66c0021071397]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 94 157 [0x35e9358135d1294e1ce190c842318e739d04762817f1e1481c4118845a20cd29af48c905d7afb4615383018f4c9229e28654bc52e48965d332e8265dfb662834e07]) (by decide+kernel)
def stopd6_7:=stops 32 [0x3acc118df2626138870304733e4caf825992f4e728b67aa108c3a992319c03cc45a3df0ccd50863758dcd42463c2b30ca98de032b1448025d61f3b6b3044ef931233804bb3945afaa108976017d007bc1f3b458fabb10f7]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 103 159 [0xe788225dfc2191048a11d099431008c673964325908ec4639caa5034cc756bf8f1443d6fcd7bf0bfd6395cbac31d2a7e6bc79fda7fa48f8f2de35a8c942823b1086d1cebd1f9abf]) (by decide+kernel)
def stopd6_8:=stops 12 [0x1c2df4cfa0424f40368454548ef01958431bac64248c670141ab25b804810fb3]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 75 107 [0x1312bfc1b5ebcff0297ad285d7814bcc6fd3205276fd737f8147c211952210b5a440502939331d0147c9074052d627ef99fc6427f84f31dffc507ca1804c7]) (by decide+kernel)
def stop_d_6:=(((stopd6_0++stopd6_1)++(stopd6_2++stopd6_3))++((stopd6_4++stopd6_5)++(stopd6_6++(stopd6_7++stopd6_8))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 stopl6_3)) (LA (LA stopl6_4 stopl6_5) (LA stopl6_6 (LA stopl6_7 stopl6_8))))
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 94 0x1ffffff 0x2000000 (ofL [0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 32 [0x210315700851c7c3621031577cd80a038f9dd047f30bd5f56a3faa4faa04377489cd406307c0840c7ba6089f67ebf922f621819aab8d461dd4c57d730b0a4dd30698986f8218d6cd2fe307d981438fd9]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 195 97 [0x2b42211191c101c0a3a48f81c5a2062111b30e710104a049922488230325925d0449d18bfcf3ee11910f5103a60ff0e9a25f48f6c40ca7030c7114e83405315e18e911bb466fe935c408188221d37f104624c408221d49108c423738c457c10c911b821923246]) (by decide+kernel)
def stopd7_1:=stops 32 [0x68af886066aeb98818598e8535d700928a2faa1cbed0c3fac6426762181999bee4233b3c399cb624c4cced632137b50aec00467910c0cb55f32fd914a7cd800438fbb]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 370 111 [0x6cd04b2112872de6808e42050cb61ce9e31859a035443114545d4c2853054a2ce997920504110e8219cce5c571839c43028db445da64e7723188221d04d915d30814a15312571464b61ce6c7828910d891e2444123439d02f9c570db4365bd0658038e58030410773088e502ec98cb34c8a05da2d1031088cf98873880804698,0x18c4a486e84092301484118f8c4029acb46310859ac805180e80e231e8ae7146189723de3124b65189741189538a321152a631e880f2b93b288f0d4110e91e74c610103cae622372d1188fe7]) (by decide+kernel)
def stopd7_2:=stops 32 [0x1e0008a780011e3e7d10819777bb00317b7061c44d820d7fb49b16fb0433523b886067cd5d1a092fb4464691ce37a2348e5060bbae348fc1125ed4a3f96349fa8c3f885020c28fd5]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 383 144 [0xd2e8b597b0277809ce82503d23812fc910bfa020137c04d76b2395ad358c53284099effe1ce7a7604bf2416127f74096e7fe185f6966b1128a874108f7fc3581447c431ff0d668c6bc7465fdff3fe810c318815e5a518985786b02918831c41c0ac62b457830125c84208f024b81168a2228c409087e508c6feb4fca923fac03,0x971fb013fc982014dc051707407a41a71d02014bc050f0682fa020547014fc53fb491b5a07440537014bc0149c02c0a3e46892b027b97b009de6009bed60133ce804b724f66b053c20e8605170143c0507013fc02d9e6a047b66027b85c09ce026bbffbff121697b0dc03d95e217b9bb1b8b3d87c7297d07d28612408b9e013d,0xf704324b6502af80aae48c7b8c673a02a780a0e191c086e98f708c]) (by decide+kernel)
def stopd7_3:=stops 32 [0xa54be69800b023e3ee0251abf387f05712f9a2ee0847c3eaee900491068bb820df0fabb60a85dc42810666f808a1a4ff00fe710813f10c0ccdc2180023c7cf5a20bf9a27e21818fb800450fbb]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 443 172 [0x6c0820eb0e4f35915c4611ee3965c0f88307480a2d3f3bf3c81c0c42fc41831202114239b99f8e40fdc109273e6f9cc89231ee925c10acdc8fc60dd30467b60410750e4b230a5fda497f6794c9102d97b5606e01e95f1b7a6440f104607dfa00d3cb4cc879038ea0885f1046073f60600f3db3279033de209916a3ca34428c7a,0x1189728c4b188631202c26406f4e924578d39042378f18c4996a630c1189222dc710c62d62498999613eb08c56a0578a9d25a1ac54eb6149d0e65b679e1a2762d14163e0b61589e0c88fb0112e02c739432731c9608130102e1284facd60c050469f58208cbcdbd262615e519794895e248c9102d1ee794432e78f942f7374cf,16]) (by decide+kernel)
def stopd7_4:=stops 32 [0x4c01afbc007997443033577cd8018d6de0c38c4da106d7ed33634fb0a19a995da1a65250c8d31ce93fb2997464734b5d14c68ee541a5aec26347a3a5734c00b94fbed82248a55f]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 436 112 [0xc8d817fc20a164bc9fdd02fb80bde0302f39a592f43215150e825245fc61919f2d18c5fe9d267c37198cf8538c4bcd61a7465038042592f1d0312924fe21967c4993f83f84fe3040eebc2acfcb0dc6b4cf8c62a296bc2a25e1b03180bbe421047a496988221d481900bbe041905da1b024380bae492210822859692c368afa12,0x30503a4ff606af01a9c069f01a5c068f0333cd047b480c9e031f80c4e030780bde6034380cfecf86e2fd819dc1af1d23d019bcc0199decdd80c6e030f80c0e02f398963d28f691926bd23a98065f0195c0193d2e2cb65e7fd8191c063f084a063724702ff810c85fd0100c5e03138d6061f35a4bc610cca1030b80c1e038181,0x3357c602070f200cde038380dfe1f81603478af81bdc0c06d701abc203806870197c9069d23a831f036780d4e1018067f0195c8081bbc06e714e06df2060a0746036b80d9e00d8e06035f91a37b4ac0c9e00323980317a5e0185ce805f724035b9]) (by decide+kernel)
def stopd7_5:=stops 32 [0xc0a28698fe04be718418fcc621d87f667460860662ef9d08c4cc7cf29d00718e8835f7cf9a6be9d63f3188769fd99d18218196b8028a6de00775e000410fdf]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 549 226 [0xeb593053da4914b0bc9929ec0a19090fe833268a7b0a4915a7bdc9b281c0282314b3df64e140d0d8b9efd2210ccbcbb93650381121a9739fa124818b2d2de4c940e31f12d3051822b3171569914914c8a4893f311146afa43544311448ba9b948e62e23188398c63a4f8e79ab28519f5f66cf35138c4210441b04208c16010da,0x90381ce7f148188d08b3903cc5e69914914c8a4893f31515c96be80d510c45168ba57e2912569889ba95f10443a909ca8c62662be9223f88119994afc7dbb2c64c15e15a3c62c83b2a06d7fb0758f2b932aa4ba45257650cfb609cb32b192a92b451e572acf6d593256525376cf8b2d0d63aa39f8f4919cabf6a3c5846242031,0x81307c4262e7d14e98dd32633e1189314426cfa447a4859132f948519566f22cc94dcb2ae7fd964358e874b9f8a305622198a0470b03a19657288a472fb15c5a33390b165c1162857d4e2a82258564f605311685e4f61045a7bcc81c023188967bdc81c77f1135b14b9]) (by decide+kernel)
def stopd7_6:=stops 32 [0x152feb90b3843f09119eafd1da011fbc001221f7d697e7f8077a7eed0fe68e32720d3ad95357ea294f53e9a94b40834c74a2440634c6c950abcc621d87f66746085020c50f97]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 262 294 [0x7d86e9898eaaa08c408f67654364b9ed1c62fe3187754d614c4127f03ba31872d40d098a843308b6d969c48404e98df481cccb09c0e282826532d105c2d3891bd5064b997f952523e89d8b589aac7cdeab13c8b4b23ea697335ea449e267d65a649284e061f41af5062d4725e8d606d00fa0e06c0283e8304323583010314182,0x488eca89312f118c40c08af8210941188af8c0957d2208c43191e92954454e8ca933e7bd]) (by decide+kernel)
def stopd7_7:=stops 32 [0x244a895c43031460430331708c4cc7c43032d700518dba08c4cb7c02e63efb64914697c01663ea54be21819abaa63c5afae61670c7d525f10a5019ab92149ec41380cf7]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 254 301 [0x90c5bd526b88118b7aa40c5622e6a110e822eea57c480baaa4498926b1090106481846320088360c57c4085810db57d2042491958443a90bba85dd6d0dc432089ea811080baa8ad106d316fe7186e0c11e51892210c1db538cd69168c63069183b6a8dcb5224089788863114631e9466b48b423036a7484ed488228cd686335a,0x19963bcff481d23bd2061ac1046060]) (by decide+kernel)
def stopd7_8:=stops 32 [0x2bed11929e89181aef11e97deec02f6d0eb44a24e771152fb50bb885160ccdd3e4ec22801e67a10be885160cf8fbbd643f88316bc18f8eeb1908033f8ce97dab9feaa1f8047da19ea744d7]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 159 305 [0x23d83047ded4a368147dcdc5148d6fb520451886331c40532d11c663820642602931d73fba0c89262c7514881fa681046203d01417d0c24811b9e7b807a0bec065d7f1ea2993e2cd5fc79ee04490dd0c94218f76d2]) (by decide+kernel)
def stopd7_9:=stops 32 [0x22460a93bc65cbed9cff651dec69614afa5757b5cad6b75cc22265ed72b7add777c9797b687592449cee22a4fab15f806f42205f6b63f92408ec4123c320420655ca200789f]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 259 310 [0x3127c49d1441842b96d3a443b1442329c3a2a215cb41321d85dd4639eb6891795059cf52d49080aa15c56887684915e4088405dd4473d46b521080bcaa161cf51925a9127c43a082329c40ae0b39eb696d2457059cf51dac7106aa49740cbd2df1e8dc5fb65803c23b14879e76cc421b603ca07589ce8dc1006293005245ec51,0x89fd3124c41ed52d4c46b3baa07181027c43a90282]) (by decide+kernel)
def stopd7_10:=stops 32 [0x189021819bb94677c9991b7f06625ee009043e7b58bf84f49f54257d300287c76b12127f50019fa63c9f403d52f88246865dd763f8840d197769e696d5fdb296b5bdb651ad29dda23254ef]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 346 317 [0x5c7edea8a61fb1beb447ec2e5d7e81fa647dd098f608321e15b5d6924439482baa1faf33dc974110e83203d083c6a9358e8c82fa1661df549ac102d2cf8c01e2bd077d4dc599f0f3d2a5f0dd08116cb4dee4b807a470ca448eeaa44040f4ab5a302181045ace7a7714890706083a17da59ac10e8241846217f4c568c620ffa88,0x562a40911203691a9e07de281674190af9409cf47be0293d54479b6b1b2f9115d204d80a4bed0c2510139e82fe2292f67458cac1e786ccc8bc8515ed6366fe810db207288d533147b0608fb91e8d49eea]) (by decide+kernel)
def stopd7_11:=stops 32 [0x48231dac67e13d33d50a1f10c0ccdd3eaed30463d58c84cfd31e67af547e02565fd7a9ff84ed527fe17b549fd637750219ba44e6b1bba80cc6eb1908a28025d1d8840cbbf24c8b7f008f7]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 410 243 [0xbfb648df0a1e08afad382a3dad260782a7c848152e4adfad60a8707402a3d8e01c150e486f35d17c0afaeba70c1092300a7f212053b9329fdbd6823014be0da70c3a91e0a6f0c9339e0a672611b6f8f052fade6e0a3f0c53c1a32ca829c3098e0ced3c1a32ca829c308295c0a4f36391052f0b422992080291c08220a5e0c9d0,0x7e834052218630be90132e1084083c132eb7a4971ff62a5fc7a40aaf26050f87fdca2d2fe3d81fa4c980aa77b8218f602fd829bc06832051390263defd1500a677bb7bf6548df0a9098a311ec47b35242baa02a7dad029fc18c8143e37d81e6b03b31a363abd273b00a97029dcacf73dfd292e08221d351410c67ba7cf6cc2d7,0x11c15de0573902b3c086f0ae9015be0ab600ad721da4375f8269c078474056780157ee704cf8154e0563bd88157e37e062186303c156e2]) (by decide+kernel)
def stopd7_12:=stops 31 [0x1791fdbe9775bdc2572eabbdcc681fee278454210a1222e27820ca90a2a277b8a7f6f47d5144404ac8fd63210866e9119ac6420ca0860666fc999197f0500c410fb7]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 455 350 [0x6fe2074c265c7514c6fcdaaeb1c87cd8dec98cd6fae59dc8cca1e214aea8c314e92375366a2d64fe2095b4c26506514ea9f87eb362a1aa7a381f38a57d4d9aa37e184b62671c8bb4f11c2fce295f5366a89f861ccb61671ed2694362a297804f208ea714d9a8208064116c964f286d5452f04994ea43650286dd402444c0e8ec,0x2e0b5e24e9bd53c2a719ad21b4182a1be8105ae39acc9461bf7f882d638f6a08c34542835d6848894e99ad243454a3e248c6b15e082d71cd9443923e8356d6105ac71d222150c713faa8a6488571f5a03e98924480f8247b0ca64d144218d63a918448a7b362a21cae4d94f73d9b3525c10443a1b550648fd69c0dba96435894,0x8345688360920653108ed445a924416a4d6902220c1b0424950e924d6080c41b4840b11cd7e38e895e064b3]) (by decide+kernel)
def stop_d_7:=(((stopd7_0++(stopd7_1++stopd7_2))++(stopd7_3++(stopd7_4++stopd7_5)))++((stopd7_6++(stopd7_7++stopd7_8))++((stopd7_9++stopd7_10)++(stopd7_11++stopd7_12))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA stopl7_0 (LA stopl7_1 stopl7_2)) (LA stopl7_3 (LA stopl7_4 stopl7_5))) (LA (LA stopl7_6 (LA stopl7_7 stopl7_8)) (LA (LA stopl7_9 stopl7_10) (LA stopl7_11 stopl7_12))))
def stop_x_7:=toC256 stop_d_7
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 94 0x1ffffff 0x2000000 (ofL [0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001,0x10000008000,0x80000040000020,0x200000100000,0x800000400,0x4000002000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) stop_PM stop_QM stop_C16 stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nx:=stop_x_7) hs stop_cfg stop_l_7 rfl h
def stopd8_0:=stops 32 [0xa17f10819777bb00bdbee8a47df04393d0bf9fda428e469f7e80e4245142fe21031ee61c697d0d264bda2e42cbfbee8a47df047f981cfb]
set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 519 97 [0x964437c7c8788d140496390323e6b8ee364308c7c82088750264670f75633869eb3d08f435e9448e842124a7820a10e8b9ef4b9cb674455d31b37fa4884a48c918575c914ad014c4a11fe30228c6c80b0213c7508619c220c33a4498931b291041dcf337f61a39efe91a22d0125c440bc4688ac1694405313324f45148c31106,0x30c963e6b8ef9a08c0a4318ee799e624e6f2199dcacc8db3721029128d9a4cc3c9a92da5999a25adfc17622911bfa62568176031421866101668ab4098d49ea4361a7a1a7a3386d0b3112d1eb450c4b5eb0263dcc1725a37d031421864054592624cd18c31164c451a911c09af2ca66293d19e7ba46358ec688c1ce0c868a096,0x4676488868f3891e8322ca3b28470a943860adf03ca3f28470b14]) (by decide+kernel)
def stopd8_1:=stops 32 [0x22460abae440858813a57cd0fff11eeaf8840cbbbdf945fdefc0024183fbe57da2325bd12305dd722042c8e8ff7dd04292f8840cbb8254abf813f8a5f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 863 152 [0x4ec08103fa353119fcf452788834b52d7116f84be4a81013a4892344116a64e458841a7a23de13948ac344640524369272862291a18cac86111061069e88b5228c82023193908c7a351ea0a451240e3475c433d68a5df11c77ab69947477fb98699e622494d620381a4896a461d6101c63be80c63be9890988fa0c9de225a3d6,0xd1105108c8a5663b26647dcb65186b0c653c36c470de91bec2318c1bb1d2dd062239ab1f3ed6693348c819248dad03a1999a48c8f4634ff08e62da2deb5b8a778eb677176de2deb0829e2041fb98920b042b88148874634172220d18fc5184081fc6065aebf8693c441a2089ef52f41474b718369523248c90d3df11068c96b8,0x596ca623d2d48836268a67a5a91911088c97bc64d947dc94286ca09cadf44fef2d41da95c15222df27cc2223a17bc22cc1651e7240a1728232c7d1ef27892d06c0accb1f5ef272d88e10f50290d1d8e96e20466118888803e98dcb04443022d4199048220901f06419a435829e1d72d86f106fb0a460fa9474b7102334f93b3e,0x119fc893a1707f0d510baa93c4a1a912e2a0d14881709c363441a285b5a1b8c52bf393d11ef09c23ea81759a1012295661a7b10619f7fc46b43708a8404219459a6316586cadc9728cb8abcb8ec4acca9a15b9476542bfc1417a843fb20db324232fbc52646e6c7a4c4]) (by decide+kernel)
def stopd8_2:=stops 32 [0x2042c8e852381fc42065dca23df805fda2325bd12305dc54457dde7f045fc18fe6913aafcc443a9fd93a20840cabbcf9457de7c020c57da10264cf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 649 236 [0x7cb40c9460d881f05d45a29910510a45177dc730814d1567986847d45d182c73cfdc524484304414429884209ea2efbcf35591733ceff8e664a07ca86489030503a2cc9f99eb0246a62617256a11cd2b8b0cbdf1a7a232f644fd62eb13c49fe8682e457fb4c2a9382e0fec6844172789635478b245174afac4f78138b92d1bef,0x2aca2a54a51462c9292d1df48f7df14c66acda54a94a7aa24e80541fd0eff420ab2c54a94a7a20158250dac1c55423d402b175319ab2c54a94a3104a4f125a1dfec5be8f7b4e51ca152145c56fa27f796844d7be4654893e71f60f7c586ca3912a128acb1f47bc9e24b6216bdf222bef278b28862eb47348d1110f868a2ea20,0x5730a4a8324071827101b04e30321761225c459a17652c330dcc1cfb96c032ad0bb0316a17628c64742ec0c4b42ec208c63685d8231304f55bd19e3988d686d1efbd07a9382e30c81a2118c98a33792a533e98a9ca3432914a8f24a4c29b9e5aa5094aa33e67557a807f41b48765cd67d06c6b963d04624a547a079563686cf5,0x21014d548ac4984bd027ea6ec86124629ea20d3d1320930a8aa625ea46484ed4974c6496a101b0cc63d887f]) (by decide+kernel)
def stopd8_3:=stops 32 [0x2c810013f7c9797f68b7a25dcb3a4ff1214e5fc38403f8840cabbcf9457de7c02bed11929e89182aeb910216474985470891450af8840cbbae14ff]
set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 471 319 [0x18146e431851d5622829fc31ad5053bad0d9b150d3d051f81149518c452d6f1414de88c64c92d486c14ce052f840a370295c7a0a4f0291c0a3f0314d5668c64c22d40a2f0289c300a3734b0567ac8145e3be984ed4a0a88e0a1704fad0289c24889ea9435184705078779dfd647d214551623d11df3581d0c0a1f11061069e88,0x52f93bfbfac2727aa50d415ee05778102e00ab70320055b9231902083a0ae702b7c02adc02b5c0acf22eaa5e5417618c60a18c74158e055f902adc900aaf02a9c6b54153e054b8014ee182eea2b05d90c0fec81704ef199077d12d02ec981fd902e09de3302077a2d40bb02a5d686cd7a88ef8ef0f3a88151e05438148e11455,0x43205a38167e972d8ae1a02c7decb6248c8f524fa4059b930165e25c6310ba8c24c29747a168680b172fe12c340587a7f0059395b112d1eb2100b1f23d0162eb602c3ced1be832434f53b406c34f59815ee605738158e4efef8171534aa91c14ced689c9da941505839dec815de6056f8157e4302bfcc32efb173534eb4f470]) (by decide+kernel)
def stopd8_4:=stops 32 [0x7c9797f688c96f448c1775c813f2c7f69f7d1e817f69f7de2044483ad1e29f1142fe208b065dd3e0997f288f7e011f25e5fda2325bd111660f7]
set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 452 361 [0xee2335040ea592337956c516464869e8ce84118b9101a07d233a0678ce73fb8b6647b6351d3108405224aaa91210e88df3e6a2ad9c8828ab680a485524486719e273542c6315be3ee5b43240d3dd03cc4f883622be7f7411274494d5069e8ac190c6208c26b5cc8f0345fc67b506895d5233a0349fc672d41a2455b599c4c6c,0x115fabf70623c612611ba3d4cb444657f1bf212c349ca9554c9622b33f8c40a06c34bca83508a444541a7a3386d244833112d1eb031ece41844e4143aa628e6b31b3cc968df41860c831137576f4919c373dcf34c47a382820c869a55488b4072228c61069e8462886a4f4a3163c53faa038df119a820551c8f9aca0b50191f1,0x6e27d95fb81b82c65eb235]) (by decide+kernel)
def stopd8_5:=stops 32 [0x44f4898023800f27f10819f2ee8d18b1187f10578327748934250c937a4491128609dc027ef92f2fed0ef5c89777f6483e2285fc42065dca23df8040ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 750 377 [0x5352a0caf0329c90ed5b57124f4345bb8327cadc192e4765406478190e018fe0b6031dc0ed262a293154c9233b2b8219511c6031bc30c7a2bd1ac7a863018ce610834f457a4c96030dc1c06139be12c0617830183e8f8ee5b48c1a0305c1f10317dee6e4b062b92338680c0f7b889c551b884840c4f7b882319d5880603bd8d1,0x92134a96b0738b4ecb699823141496a8b2782b5767869ec379aec5b892d5d876555c67b6118998d74f9ac0e2b8323c093e24e8033dc21819de11c60b124f5231af4e6b03a8d518190e0570d17f2dc4e2a031fcae4b1dcd7b415c349fc7735c063b95cb4b70673901d95066f819ae06678198e065f9032dcec061fada92b7292f,0x56491d01abe278355c1a006a781a8efca560d3f1a0b9ac656c1a6ea7b3b834bdad93b06939d6b7068f920067b805942b02ec1ac0e99237cd7453902a48dfd611f35d14e44ac923e6beb38c36d4c219281a2e568bfa61aa8d523080ec932da01a1e484f6a0c8e31930864a06839313f8462a356432448aa248ed9218151aa067f,0xf6c6a45ce0be7ab06d3ade2ba15510361dee9109cbe8a927b2979515a434f41b3e06cb825c1b1e40361dee5e7e14bda8c2b96d921a035fded2235d09fdca32aa3035dc00d5f6b1909fecd3ccba9ae23835bdad301aae0cd42128427c41e94203817c1aeed60d6f0668359c1f9159ee93e69995e703f581c3604215a3d6491267,0x6339c58c6208c63a4f06ff81bee06f795b036dc242aa84818ae1567dc5a4c5825ee52eebe4a79545633d5cf66a06f39806ef8de0375cec1b9e976c1b8eb7836fc8dc4243036ddee919d58680daf7b1cb3c]) (by decide+kernel)
def stopd8_6:=stops 32 [0x31e3ffc450211207c450192a0ee210326f8d44ba3e514144fd2e1f23fac4849f8840c9b844f48990f27eb1212fe9147bf50bf8840c7b80289d847f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 902 112 [0x378397dae840e57223e5f00c1c9e42d70de98d6e0e27037dc44be90172e402afc1820dc06172b66f4881c8e071f993b181bde06d38055b8d041780c1e56e0e375b40b498916bb2838bc0e2713d80189e016ee180557813ae041380c0e040b86318158cf57124f4345bb8387c8b60e1720db8383c8760e073b2d25b06579233c4,0x4c071f86074f92b006cbb9fdc167e3d8115cc21dab69073a3db0c302b43b0d15b074b8101a5b6107b301fd817c1cced6c0e4f060e8f316cd01d0ef633cf740d8f1bef9cb7ac7618113cc8f699273c1039fc1a5bb7839dc93d2a567bdb37da1039bc86f878070733921bd26ba01c5e06ff888783a0b9f5b0158e0e083f0187c08,0x372583bdc338680eef7b05eb99ec847b0de742d08405253ce74c843a1cf4dce0ee703b7c02e3c0ed70369cc8076795c1d9e01d6e0159e044f9004673383b1c0ebf4b92c1d6e044b80c7e023f857180757bd96c6037d9462a2eb18c0e1839bc0e570391d1e036fc0d9f0317dce0b470808be344a4a30e869ec1d4e47b173c1cfe,0x7c0f57073796d03cdc0ee700ae707045f80cae47fc01e9ed73783d1c0f3f061bcb681e5e076f8056f83045b80c9e5ae6f0092eb70e71631882913bce0f3703cbc4f06f7903bdc03b3c00ad7027bc08af0191c08a70c630048f0121caecf493d868b3783c9c8d7078f906dc1e2e41d283c3ceb004772b83c1c919c1d9e01dfef7,0x2dedab63b610c201f0e1007c492db20d01efe0f8038dc218340f84633ab63b610c201eee1007c492db20071b92212b0d3d1921a7a919d07b648a8a90383d7c0f4730391c03bfdce0ec71ed8545038ffcd0d69180e1a00f6f7b034b6c20f6603b017c1eaed60f3f060e8f2071f8d01ecef633cf740ebf1bef9c0fd6070effb03d,0x85b681f6e005179be6b8a96507d79da760faf30c9318380f4f0397c91dd89602c1c1c12ae035b8d7884601a9c1ad221dc56d203e9c1a0491903e7c060393c98607c79807cb80144e8fab728a071468a0f8f06840ee5bb068a0ba700aff06093f01a5cb5ddd00af707048b80d1e492db32505d71035b82bbc18243c068730a0a9,0x8f423190c601b1c3bd6980fc70748807df980733929]) (by decide+kernel)
def stopd8_7:=stops 9 [0x66465c2f46545c1e02a1931917f]
set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 243 505 [0x9221856247ac91263665d643359823d0ad27a9254432b71476778eb64ee26dade21b4a4254482a3308493e0af3ceb7c86a4aacac5bd93e6fa63880e91a213eb5a03a0fd060eb10e74c4797cde416a4aaca3572960a8f64a5a29bda5212a8b3ab02c5560ea9098b9ab1e86967516238fe6d23055888f522185608d0f44095a3d6,0x4c6b6ec19bd08830b5e748c810c2b4687ab0a0bb4768d04330b53d61aa]) (by decide+kernel)
def stop_d_8:=(((stopd8_0++stopd8_1)++(stopd8_2++stopd8_3))++((stopd8_4++stopd8_5)++(stopd8_6++stopd8_7)))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA stopl8_0 stopl8_1) (LA stopl8_2 stopl8_3)) (LA (LA stopl8_4 stopl8_5) (LA stopl8_6 stopl8_7)))
def stop_x_8:=toC256 stop_d_8
def stop_d_9:=stops 28 [0x2447c0a03dcfe20063bbbf287f77e003e178fed03237a20c0eeb8200583a3fbdf14221fdef820a9038187f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stop_l_9:LevelN true stop_T 9 stop_d_9:=levelStep_fast (nx:=stop_x_8) (stoph 1075 97 [0x4f7918a4e84adca2f12de6c0c4f5ca30ee23dec9189de9461dc4432acdb3cc8847d05da247df168b72e7999fa5963de31293ee4ff608ccc52c89af1663b96cb71d9eb06c522b4631dcccd86330cd02fdfd9833576d66851f733446b8ee248ecb705fbf8d9a08c0a618c7730ccceda42f62688d71dc491d96e6feb3330ccd222f,0x58a80b0cb58a33f92a511332288bb221129b2be2d1293c8b11f4761b9db0648d999e6d122a2456798c3130b34b7fe32e6c77ddfe4ac50af8afcb9a0408efa48811dca66b3ceb2d8adcac8ef81d16e223be3bce053d64c51cd662cf3259144f598ee5b2dc762f6234545228fbd453146b1547359e647d68915122b3cc994c94a1,0xcdabb8d14919132ad2bb845b45de520aa8cca8bd85133578a8bb3f2cf8b20bacbf8b2c5728aaac34f460c9ab0ee15f5760bf3ecdb59a4568c63b99133cf3cd1132556d795c96e17795a260aae2b3147dccd116c7710ecb70f6588696c894d94488fb137310843ba424aa0c210ecb748a3984056244cf351b623448bb0896d72,0xcad0af0aa597197b9489a9a5b378eedc9fa8bd9923240f9999325665765226a69afac0e196e23b9ae5b8ef36064935d0c920742335192a55e56e5037d35f581c36cd087c942ae2b62c32db2f0290753520bddedc4d431867d4346a0ee2f60a15716dc32db2f02907534d1a867d6dc5ed9a10b92655a5685845b45de520aa682f,0x8d4a3a96b53e6aee5dd4ccadb85b48ee2d105ed90bf4a4854a2a9a5b3b6a3bb763623b0a145f9db0d8a768089530c0b28ac612a236a4fd658bcd3d1d82fcedaccd18cd728c36ab16897917b679d82f02909525aa69ae6f0d4adb959517b044f6244ccd491211ae98c9890833ea98ee26f22a2c2f6332a2b12d2b1cf7264a68ac,0x76d0cc3b7cd650fcb5ca8ada9a5bd63b0cf4772d96e3bcd8d04996c4118ec1b33968fa7e51d29e2b3028c4b6d9951aab42bb598ecb4cadf4beb16c768c54c1a9a55648c3bb690a9ae60cb34324cb764c9511539583f6a382d02dbd05f45206a4a54a6a97150bea99f5d78bbe699165b325ca80a94ac28a6a59a5b794bdcbf8a4,0x9888a3352db705761095f6582b366ac7a3b0d8e]) stop_cfg stop_l_8 rfl (by decide+kernel)
def stop_x_9:=toC256 stop_d_9
def stop_d_10:=stops 1 [0x1ff]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=stop_x_9) (stoph 34 97 [0x33cc6318a31b333cf368915122b3cf3cf311148cbbe62f]) stop_cfg stop_l_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 9982474716691812078
def wit : Circuit := ⟨[⟨.and,[3,2]⟩,⟨.not,[2]⟩,⟨.and,[3,7]⟩,⟨.or,[0,4]⟩,⟨.or,[8,1]⟩,⟨.or,[1,5]⟩,⟨.or,[11,6]⟩,⟨.and,[9,12]⟩,⟨.or,[11,9]⟩,⟨.and,[10,0]⟩,⟨.not,[13]⟩,⟨.and,[14,16]⟩,⟨.or,[17,15]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 33) (p2 := 41) (p3 := 45) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133816__k13

theorem PEqualNP.Outside.V_meta_133816__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9982474716691812078 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9982474716691812078 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133816__k13.upper, PEqualNP.Outside.V_meta_133816__k13.lower⟩
