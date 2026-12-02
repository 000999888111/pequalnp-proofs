import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130075__k13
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
def b0:=0xcccccccccccccccc
def b6:=0xaaaaaaaaaaaaaaaa
def c8:=0xf0f0f0f0f0f0f0f0
def c9:=0xffff0000ffff0000
def d0:=0xffffffff00000000
def d2:=0xff00ff00ff00ff00
def d3:=0xffffffffffff0000
def d6:=0x5555555500000000
def e2:=0xfffff0f0fffff0f0
def e3:=0xfff0fff0fff0fff0
def e4:=0xa0a0a0a0a0a0a0a
def e7:=0xaa00aa00aa00aa
def e9:=0xfafafafafafafafa
def f1:=0xaaa0aaa0aaa0aaa0
def f3:=0xffffaaaaffffaaaa
def g3:=0xffff0000
def g7:=0xcccccccc88888888
def g8:=0xffff00000000
def h0:=0xaaaaaaaa00000000
def h2:=0xffffaaaaffff0000
def h4:=0xf0f00000f0f0000
def i0:=0xffffffffaaaaaaaa
def i1:=0xfcfcfcfcfcfcfcfc
def i2:=0xaaaa0000aaaa
def i3:=0xf0f00000f0f0
def i4:=0xffffccccffffcccc
def i5:=0xf5f5f0f0f5f5f0f0
def i6:=0xf0f0f0f00000000
def i7:=0xaaa0aaa0fff0fff0
def i8:=0xfff0fff0fff00000
def i9:=0xf5f5f5f5f0f0f0f0
def j2:=0xfffff0f000000000
def j3:=0xfffffafaffff0000
def j8:=0xa000a000a000a
def j9:=0xfafafafa00000000
def k1:=0xffff0a0affff0a0a
def k4:=0xffffff00ffffff00
def k6:=0xaaaa0000aaaa0000
def k7:=0xf5f5f5f500000000
def l0:=0xffccffccffccffcc
def l1:=0xffff000000000000
def l2:=0xffffaaaa00000000
def l3:=0x3333000033330000
def l4:=0x5555555555550000
def l5:=0x5555000055550000
def l6:=0xffff5555ffff0000
def l7:=0xfffff0f0ffff0000
def l8:=0xaaaaaaaaffff0000
def l9:=0xfffffffff0f0f0f0
def n8:=0xa0a0a0a0a0a0a0a0
def n9:=0xfffff0f0
def o2:=0xfafafafaf0f0f0f0
def o4:=0x5500550055005500
def o6:=0xff000000ff00
def o7:=0x5555505055555050
def p3:=0xcc00cc00cc00cc
def p4:=0xfafa0000fafa
def p9:=0xfcfc0000fcfc0000
def q2:=0xffff0f0fffff0000
def q4:=0xf0f0a0a0f0f0a0a
def q7:=0x4c4c4c4c4c4c4c4c
def r0:=0xaaaaaaaaaaaa0000
def r2:=0xaaaaa0a0aaaaa0a0
def r4:=0xfffff0f0f0f0f0f0
def s0:=0xfffffafafffffafa
def s1:=0xaaaaaaaa
def s2:=0x555500000000
def s3:=0x4444444400000000
def s4:=0xf0f0f0f000000000
def s5:=0xaaaaaa00aaaaaa
def s6:=0xaaaaaa00aaaaaa00
def s7:=0xccccc8c8ccccc8c8
def s8:=0xcccccccc08080808
def s9:=0xf0faf0faf0faf0fa
def t2:=0xff55ff55ff00ff00
def t3:=0xffaaff00ffaaff00
def t4:=0xffaaffaaffaaffaa
def t6:=0xfffffafa00000000
def t8:=0xffffffffaaaa0000
def t9:=0x8888888888888888
def u4:=0xffffffff0a0a0a0a
def u5:=0xff00ff00ff0000
def u6:=0xffffaaaaaaaaaaaa
def u7:=0x5050505050505050
def u8:=0x55550000ffff0000
def v2:=0xff000000ff000000
def w0:=0xf0f0f0f0a0a0a0a
def w1:=0x55555555aaaaaaaa
def w2:=0xaaaa0000ffff0000
def w3:=0xaaaaaaaaffffaaaa
def w4:=0xf5f5f0f0f0f0f0f0
def w5:=0xfa00fa00fa00fa
def w6:=0x505050500000000
def w7:=0xa0a0a0a0f0f0f0f0
def w8:=0xaa00aa00aa00aa00
def w9:=0xccccc8c888888888
def x8:=0xcccc0000cccc0000
def x9:=0xfafafafa
def y0:=0xfcfcf0f0fcfcf0f0
def y1:=0xfff0aaa0fff0aaa0
def y2:=0x4c4c4c4c0c0c0c0c
def y5:=0xfffffafaaaaaaaaa
def y6:=0xffffaaaa
def y7:=0xf0f00000000
def y8:=0xff000000ff0000
def y9:=0xf0f0f0f0f0f0000
def z0:=0x4444444444444444
def z2:=0x4c4c4c4c08080808
def z4:=0x5555ffff00000000
def z5:=0xff00aa00ff00aa
def z6:=0x5555000000000000
def aA:=0xaaaaa0a0fffff0f0
def aB:=0xffaa5500ffaa5500
def aC:=0xc0c0c0c0c0c0c0c
def aD:=0xf5f5f5f5f5f50000
def aE:=0x5555505000000000
def aF:=0x5f5f5f5f0a0a0a0a
def aG:=0xaaaaaaaafffffafa
def aH:=0xf0f0f0f0fffff0f0
def aI:=0xf5f5f0f000000000
def aJ:=0xffff555500000000
def aK:=0xffcc0000ffcc
def aL:=0x88aaaa0088aaaa
def aM:=0xfff0fff0aaa0aaa0
def aN:=0xfffffafaf0f0f0f0
def aO:=0xfffffafa
def aP:=0xf0fffff0000
def aQ:=0x55555050fffff0f0
def aR:=0x55555f5f00000000
def aS:=0xafafafafaaaaaaaa
def aT:=0xfafafafafafa0000
def aU:=0xff330000ff330000
def aV:=0xffff5500ffff5500
def aW:=0xf0f0f0f0
def aX:=0xffff0000f0f0
def aY:=0xff00cc00ff00cc
def aZ:=0x555f555f000a000a
def bA:=0x555f555f555f0000
def bB:=0xaaa0aaa0aaa0fff0
def bC:=0xf0f0fafaf0f0fafa
def bD:=0xff33ff00ff33ff00
def bE:=0xfff5fff0fff5fff0
def bF:=0xffff0a0a0a0a0a0a
def bG:=0xffffffff0f0f0000
def bH:=0xa0a00000a0a
def bI:=0xffff0000aaaa
def bJ:=0x5050000ffff0000
def bK:=0xa0a0a0affff0a0a
def bL:=0xc0c0c0c08080808
def bM:=0x444c444c444c444c
def bN:=0x5555550055555500
def bO:=0x555f555f00000000
def bP:=0x8888aaaa8888aaaa
def bQ:=0xaaaaaaaafafafafa
def bR:=0xaaaaffff00000000
def bS:=0xff55ff55ff550000
def bT:=0xfff5fff5fff50000
def bU:=0xf5f50000f0f0
def bV:=0xf000f000f000f0
def bW:=0xaaaa0a0aaaaa0a0a
def bX:=0xaaaafafaaaaafafa
def bY:=0xcccccccc0c0c0c0c
def bZ:=0xf0f0a0a0f0f0a0a0
def cA:=0xf0f0f0f0f0f00000
def cB:=0xf0f0ffff00000000
def cC:=0xf5f50000f5f50000
def cD:=0xfafa0000fafa0000
def cE:=0xffffa0a0ffffa0a0
def cF:=0xffffaa00ffffaa00
def cG:=0xfffff0f00000f0f0
def cH:=0xfffff0f0aaaaa0a0
def cI:=0xfffff5f5ffff0000
def cJ:=0xf0f0f000f0f0f00
def cK:=0x2222222222222222
def cL:=0x5555555550505050
def cM:=0x55555555ffff0000
def cN:=0x88888888cccccccc
def cO:=0xaa88aa88aa88aa88
def cP:=0xccccc0c0ccccc0c0
def cQ:=0xccccccccc8c8c8c8
def cR:=0xccccffccccccffcc
def cS:=0xf0f0fff0f0f0fff0
def cT:=0xf5f5f5f5a0a0a0a0
def cU:=0xffffffff55550000
def cV:=0xffffffffaaa0aaa0
def cW:=0xfffffffffafafafa
def cX:=0xffffffffffffaaaa
def cY:=0xffff0a0a
def cZ:=0xfafa0000f0f0
def dA:=0xffaa0000ffaa
def dB:=0xa000a000aaaaa
def dC:=0xff00fa00ff0000
def dD:=0xa0a0a0a00000000
def dE:=0x5500ff005500ff00
def dF:=0xaaa0aaa0fff0aaa0
def dG:=0xaaaa8888aaaa8888
def dH:=0xaaaaffffaaaaaaaa
def dI:=0xafafaaaaafafaaaa
def dJ:=0xcccc00cccccc00cc
def dK:=0xcccccccccccc8888
def dL:=0xf0f0f0f0a0a0a0a0
def dM:=0xf0f0f0f0fafafafa
def dN:=0xf5f5f5f5f5f5f0f0
def dO:=0xfafaf0f0fafaf0f0
def dP:=0xffff0a0a00000000
def dQ:=0xffff5050ffff5050
def dR:=0x50500000f0f0
def dS:=0xcccc0000cccc
def dT:=0xff00aa00ff0000
def dU:=0x5555aaaa5555aaaa
def dV:=0xaaaaaaaa0000aaaa
def dW:=0xf0f0a0a0f0f00000
def dX:=0xfafaf0f0fffff0f0
def dY:=0xfcfc5454fcfc5454
def dZ:=0xff0fff00ff0fff00
def eA:=0xffaaff88ffaaff88
def eB:=0xfff5fff5fff0fff0
def eC:=0xffff0a0affff0000
def eD:=0xffffaaa0ffffaaa0
def eE:=0xfffffafa0000fafa
def eF:=0xfffffafafffff0f0
def eG:=0xfffffffffffff0f0
def eH:=0xffff0000fafa
def eI:=0xffffffff0000
def eJ:=0xffff0000ffff00
def eK:=0xa0a0a0a0a0aaaaa
def eL:=0xa0a0a0aaaaaaaaa
def eM:=0xf000f000f000f00
def eN:=0xf0f0a0a0a0a0a0a
def eO:=0x3030303030303030
def eP:=0x3300330033003300
def eQ:=0x555f0000555f0000
def eR:=0x5a5a5a5a5a5a5a5a
def eS:=0xa0a0a0a0aaaaaaaa
def eT:=0xaaaaaaaa0a0a0a0a
def eU:=0xaaaafafa0000f0f0
def eV:=0xcc00cc00cc00cc00
def eW:=0xeeeecccceeeecccc
def eX:=0xeeeeeeeeeeeeeeee
def eY:=0xf0f00000f0f00000
def eZ:=0xf0f00000ffff0000
def fA:=0xf0f0f5f5f0f0f0f0
def fB:=0xfafafafaaaaaaaaa
def fC:=0xfafafafafafaf0f0
def fD:=0xffaaaaaaffaaaaaa
def fE:=0xfff5fff5fff5f0f0
def fF:=0xffffaaaaf0f0a0a0
def fG:=0xffffffccffffffcc
def fH:=0xffffffff0000aaaa
def fI:=0xfffffffff5f50000
def fJ:=0xfff00000fff0
def fK:=0xaa00aa00aa0000
def fL:=0xcc00cc00880088
def fM:=0xff000a00ff000a
def fN:=0xff00fa00ff00fa
def fO:=0x3333cccc3333cccc
def fP:=0x50505050f0f0f0f0
def fQ:=0x5555050555550000
def fR:=0x5555444455554444
def fS:=0x5555f5f50000f0f0
def fT:=0xa0a0f0f0a0a0f0f0
def fU:=0xaa00aaaaaa00aaaa
def fV:=0xaaa0fff0aaa0fff0
def fW:=0xaaaaa0a0aaaa0000
def fX:=0xaaaaaaaaf0f0f0f0
def fY:=0xbbbbbbbbffff0000
def fZ:=0xc0c0c0c0c0c0c0c0
def gA:=0xc4c4c4c4c4c4c4c4
def gB:=0xccc0ccc0ccc0ccc0
def gC:=0xeecceecceecceecc
def gD:=0xf000f000f000f000
def gE:=0xf8f8f8f8f8f8f8f8
def gF:=0xfafaf0f000000000
def gG:=0xfafafafa0000fafa
def gH:=0xfca8fca8fca8fca8
def gI:=0xff00ffaaff00ffaa
def gJ:=0xffcc0000ffcc0000
def gK:=0xfff0aaa0aaa0aaa0
def gL:=0xfff0aaa0fff00000
def gM:=0xfff5fff50a000a00
def gN:=0xffff0000ffffaaaa
def gO:=0xffff0f0f00000000
def gP:=0xffffaaaa0000aaaa
def gQ:=0xffffaaaaaaaa0000
def gR:=0xffffbbbbffff0000
def gS:=0xffffffffffff0a0a
def gT:=0x55550000aaaa
def gU:=0xf5f500000000
def gV:=0xfafafafafafa
def gW:=0xffff00000a0a
def gX:=0xaa00aa00ff0000
def gY:=0xcccccc00cccccc
def gZ:=0xff000f00ff0000
def hA:=0xff00ff00aa00aa
def hB:=0x5050505f0f0f0f0
def hC:=0x808080808080808
def hD:=0xa0a0a0a0f0f0a0a
def hE:=0xa0a0a0affff0000
def hF:=0xa0a5f5f0a0a0a0a
def hG:=0xf0c0f0c0f0c0f0c
def hH:=0xf0f0000ffff0000
def hI:=0xf0f0a0a0f0f0000
def hJ:=0xf0f0f0ff0f0f0f0
def hK:=0x444c444c000c444c
def hL:=0x444c444c444ccccc
def hM:=0x50505050fafafafa
def hN:=0x5544ffcc5544ffcc
def hO:=0x555550500000f0f0
def hP:=0x5555505055550000
def hQ:=0x555550505555f0f0
def hR:=0x5555555505050000
def hS:=0x5555f5f500000000
def hT:=0x55ff55ff00aa00aa
def hU:=0x5f5f5f5f00000000
def hV:=0x8880888088808880
def hW:=0xaa00aa00ff00ff00
def hX:=0xaaa0aaa0aaa00000
def hY:=0xaaaaaaaaa0a0a0a0
def hZ:=0xaaaaffffffff0000
def iA:=0xaaff0000aaff0000
def iB:=0xafafafaf00000000
def iC:=0xbbbbbbbb00000000
def iD:=0xc8c8c8c8c8c8c8c8
def iE:=0xcccceeeecccceeee
def iF:=0xddccddccddccddcc
def iG:=0xf0f0fffff0f0f0f0
def iH:=0xf2f2f2f2f2f2f2f2
def iI:=0xf4f4f4f4f0f0f0f0
def iJ:=0xf5f5a0a0f5f5a0a0
def iK:=0xfafaaaaaf0f00000
def iL:=0xfafaaaaafafaaaaa
def iM:=0xfcf0fcf0fcf0fcf0
def iN:=0xfcfc00fcfcfc00fc
def iO:=0xfcfcfc00fcfcfc00
def iP:=0xff55ff55aa00aa00
def iQ:=0xff55ff55ff55ff00
def iR:=0xffccff00ffccff00
def iS:=0xfff5fff0fff0fff0
def iT:=0xfff5fff0fff50000
def iU:=0xfff5fff5ff00ff00
def iV:=0xffff00ccffff00cc
def iW:=0xffffa0a0fffff0f0
def iX:=0xfffff5f500000000
def iY:=0x505000005050
def iZ:=0x5050f0f0f0f0
def jA:=0x5555ffff0000
def jB:=0xaaa00000fff0
def jC:=0xaaaa00000000
def jD:=0xaaaa0000fafa
def jE:=0xaaaaaaaaaaaa
def jF:=0xeecc0000eecc
def jG:=0xf0f00000fafa
def jH:=0xffff0000aaa0
def jI:=0xa000a000afafa
def jJ:=0xa0a0a000a0a0a
def jK:=0xf000a000f000a
def jL:=0xaa000000aa0000
def jM:=0xaa00aa00ff00aa
def jN:=0xaaaa0000aaaa00
def jO:=0xcc000000cc0000
def jP:=0xcc00c800880088
def jQ:=0xcc00c800cc00c8
def jR:=0xccff0000ccff00
def jS:=0xfa00fa00fa0000
def jT:=0xfc00fc00fc00fc
def jU:=0xff00f000ff00f0
def jV:=0x505000005050000
def jW:=0x505050505050000
def jX:=0x50505050a0a0a0a
def jY:=0x5050f0f00000000
def jZ:=0xa000a000a000a00
def kA:=0xa0a0a0a0a0a0000
def kB:=0xa0a0a0af0f0f0f0
def kC:=0xa0a0f0f00000000
def kD:=0xa0aaaaa0a0aaaaa
def kE:=0xa0affff00000000
def kF:=0xa0affff0a0a0a0a
def kG:=0xf050f050f000f00
def kH:=0xf050f050f050000
def kI:=0xf0f000000000000
def kJ:=0xf0f000c0f0f000c
def kK:=0xf0f0a000f0f0a00
def kL:=0xf0f0f0f0a0a0000
def kM:=0xf0fffff00000000
def kN:=0x2a2a2a2a2a2a2a2a
def kO:=0x3333303033333030
def kP:=0x3333330033333300
def kQ:=0x444c444c000c000c
def kR:=0x444c444c444c0000
def kS:=0x444c444c444c000c
def kT:=0x4c4c4c4c08080c0c
def kU:=0x4c4c4c4c4c4c0c0c
def kV:=0x5050505000000000
def kW:=0x5500770055007700
def kX:=0x55555050ffff0000
def kY:=0x55555555f0f0f0f0
def kZ:=0x555f555f555f000a
def lA:=0x55ff44cc55ff44cc
def lB:=0x5f5f0a0a0a0a0a0a
def lC:=0xa0a0a0a0f5f5f0f0
def lD:=0xa0a0aaaaa0a0aaaa
def lE:=0xa0a0f0f00000f0f0
def lF:=0xa0a2a0a2a0a2a0a2
def lG:=0xa5a5a5a5f0f0f0f0
def lH:=0xa8a8a8a8a8a8a8a8
def lI:=0xaaa00000fff00000
def lJ:=0xaaa0aaa0fff00000
def lK:=0xaaa0aaa0fff0faf0
def lL:=0xaaa0aaa0fff5fff0
def lM:=0xaaa0afa0fff0fff0
def lN:=0xaaaa5555ffff0000
def lO:=0xaaaaa0a0ffff0000
def lP:=0xaaaaaaa0aaaaaaa0
def lQ:=0xaaaaafafaaaaaaaa
def lR:=0xaaff88ccaaff88cc
def lS:=0xaaffaaccaaffaacc
def lT:=0xb0b0b0b0b0b0b0b0
def lU:=0xbbb0bbb0fff0fff0
def lV:=0xc0c0ccccc0c0cccc
def lW:=0xcc00ff00cc00ff00
def lX:=0xcc44cc4488008800
def lY:=0xccc4c4c4ccc4c4c4
def lZ:=0xcccc888888888888
def mA:=0xccccc8c808080808
def mB:=0xccccc8c8cccc8888
def mC:=0xcccccccc00000000
def mD:=0xcccccccccccc0808
def mE:=0xccccff00ccccff00
def mF:=0xccff0000ccff0000
def mG:=0xccffccccccffcccc
def mH:=0xcf00cf00cf00cf00
def mI:=0xddddccccddddcccc
def mJ:=0xeaeaeaeaeaeaeaea
def mK:=0xecececececececec
def mL:=0xeeeeeecceeeeeecc
def mM:=0xf0c0f0c0f0c0f0c0
def mN:=0xf0f0f0f0a0a00000
def mO:=0xf0f0fcfcf0f0fcfc
def mP:=0xf0fff0faf0fff0fa
def mQ:=0xf3f0f3f0f3f0f3f0
def mR:=0xf500f500f500f500
def mS:=0xf5fff0faf5fff0fa
def mT:=0xfafa0000f0f00000
def mU:=0xfafafafaaaaa0000
def mV:=0xfafafafafafaaaaa
def mW:=0xfafafafaffff0000
def mX:=0xfcf00000fcf00000
def mY:=0xfcfc5400fcfc5400
def mZ:=0xfcfca8a8fcfca8a8
def nA:=0xff00cc00ff00cc00
def nB:=0xff00fff0ff00fff0
def nC:=0xff44ff44ff00ff00
def nD:=0xff550f05ff550000
def nE:=0xffaa0000ffaa0000
def nF:=0xffaaaa00ffaaaa00
def nG:=0xffccccccffcccccc
def nH:=0xfff00000fff00000
def nI:=0xfff0aaa0fff0fff0
def nJ:=0xfff0fff0aaa00000
def nK:=0xfff5fff5faf0faf0
def nL:=0xfffafffafffaaaaa
def nM:=0xffff0000fafa0000
def nN:=0xffff050500000000
def nO:=0xffff0505ffff0000
def nP:=0xffff0f0cffff0f0c
def nQ:=0xffff0f0fffff0a0a
def nR:=0xffff3300ffff3300
def nS:=0xffff505000000000
def nT:=0xffff5050ffff0000
def nU:=0xffff555fffff0000
def nV:=0xffffa0a000000000
def nW:=0xffffaa88ffffaa88
def nX:=0xffffaaa000000000
def nY:=0xffffaaaaffff0a0a
def nZ:=0xffffaaaafffffafa
def oA:=0xfffff5f5f0f0f0f0
def oB:=0xfffff5f5fffff0f0
def oC:=0xfffffafa0000f0f0
def oD:=0xfffffafa0a0a0a0a
def oE:=0xfffffafaaaaa0000
def oF:=0xfffffafaffffaaaa
def oG:=0xfffffff0fffffff0
def oH:=0xffffffff50505050
def oI:=0xfffffffff0f00000
def oJ:=0xfffffffffafa0000
def oK:=[c9,d0]
def oL:=[d2,c9]
def oM:=[e2,d0]
def oN:=[d0,d3]
def oO:=[e2,d3]
def oP:=[f3,d0]
def oQ:=[h2,d0]
def oR:=[d2,d0]
def oS:=[c9,d3]
def oT:=[d0,i0]
def oU:=[c8,d2]
def oV:=[c8,c9]
def oW:=[d2,d3]
def oX:=[c9,i4]
def oY:=[c9,k4]
def oZ:=[d0,l9]
def pA:=[l0,c9]
def pB:=[e3,c9]
def pC:=[l7,d0]
def pD:=[k1,d0]
def pE:=[l6,d0]
def pF:=[j3,d0]
def pG:=[q2,d0]
def pH:=[s0,d0]
def pI:=[d2,i4]
def pJ:=[b0,c8]
def pK:=[l2,d0]
def pL:=[t3,c9]
def pM:=[c9,e2]
def pN:=[r4,d0]
def pO:=[u6,d0]
def pP:=[c9,i0]
def pQ:=[e3,d0]
def pR:=[i8,c9]
def pS:=[d0,u4]
def pT:=[c9,t8]
def pU:=[d2,h2]
def pV:=[i0,d3]
def pW:=[d2,e2]
def pX:=[d2,j3]
def pY:=[f3,d3]
def pZ:=[t4,c9]
def qA:=[e3,d3]
def qB:=[c9,t6]
def qC:=[j2,d3]
def qD:=[bD,c9]
def qE:=[c8,d3]
def qF:=[aN,d0]
def qG:=[c8,d0]
def qH:=[c9,f3]
def qI:=[y5,d3]
def qJ:=[c9,l2]
def qK:=[h2,i0]
def qL:=[j2,d0]
def qM:=[c8,i8]
def qN:=[cI,d0]
def qO:=[bF,d0]
def qP:=[aJ,d0]
def qQ:=[k1,d3]
def qR:=[b0,d2]
def qS:=[i1,c9]
def qT:=[aB,c9]
def qU:=[c9,cF]
def qV:=[y5,d0]
def qW:=[c9,j2]
def qX:=[d0,cW]
def qY:=[d0,cX]
def qZ:=[b6,c8]
def rA:=[c9,aV]
def rB:=[r4,d3]
def rC:=[eF,d0]
def rD:=[eE,d0]
def rE:=[d2,l7]
def rF:=[eC,d0]
def rG:=[d0,bG]
def rH:=[cE,d0]
def rI:=[d0,t8]
def rJ:=d2::oK
def rK:=c8::oL
def rL:=c8::oK
def rM:=c9::oM
def rN:=e3::oK
def rO:=c9::oN
def rP:=e2::oN
def rQ:=c9::oP
def rR:=c8::oR
def rS:=c9::oT
def rT:=b0::oU
def rU:=d2::oQ
def rV:=b0::oV
def rW:=i1::oL
def rX:=d2::oM
def rY:=d2::oX
def rZ:=d2::oO
def sA:=d2::oS
def sB:=b0::oL
def sC:=c9::oZ
def sD:=c8::oW
def sE:=e9::oK
def sF:=d2::oN
def sG:=l1::oK
def sH:=d2::pA
def sI:=b0::oO
def sJ:=d2::pC
def sK:=p9::oL
def sL:=d2::oY
def sM:=e3::oM
def sN:=c9::pG
def sO:=c9::pK
def sP:=e3::oO
def sQ:=c9::pO
def sR:=c9::pD
def sS:=c9::pH
def sT:=b6::pJ
def sU:=d2::pM
def sV:=c9::pN
def sW:=t2::oK
def sX:=s9::oK
def sY:=y0::oL
def sZ:=c8::oS
def tA:=b0::oM
def tB:=c8::pU
def tC:=i8::oK
def tD:=f3::oN
def tE:=c9::pE
def tF:=d2::pF
def tG:=d2::pP
def tH:=c9::pS
def tI:=c8::pI
def tJ:=c8::oY
def tK:=c8::pQ
def tL:=d2::oP
def tM:=j2::oM
def tN:=c9::oQ
def tO:=v2::oL
def tP:=c8::pB
def tQ:=c8::pR
def tR:=l6::oM
def tS:=d2::pZ
def tT:=c8::pX
def tU:=b0::qG
def tV:=j9::oL
def tW:=y1::oK
def tX:=d2::pT
def tY:=c8::pL
def tZ:=k1::oM
def uA:=b0::oK
def uB:=c9::qO
def uC:=c9::qP
def uD:=c8::oN
def uE:=c9::qL
def uF:=d2::pE
def uG:=i1::pI
def uH:=d2::qH
def uI:=d2::pB
def uJ:=b0::qM
def uK:=i5::oK
def uL:=e3::oN
def uM:=d2::qK
def uN:=e2::oT
def uO:=d2::qT
def uP:=cS::oL
def uQ:=i5::oW
def uR:=c8::qA
def uS:=b0::qE
def uT:=k7::oL
def uU:=d2::qW
def uV:=e3::oS
def uW:=aM::oK
def uX:=d2::qJ
def uY:=c9::qX
def uZ:=t4::pA
def vA:=d2::qU
def vB:=l0::pB
def vC:=c8::rE
def vD:=d2::qB
def vE:=d2::qC
def vF:=c9::qN
def vG:=d2::pY
def vH:=i9::oK
def vI:=c9::rG
def vJ:=c9::qY
def vK:=d2::pG
def vL:=c9::pC
def vM:=e9::oL
def vN:=b0::pL
def vO:=d2::rA
def vP:=c8::qD
def vQ:=c8::pW
def vR:=w4::oW
def vS:=c8::pY
def vT:=c8::oQ
def vU:=c8::oO
def vV:=c8::pF
def vW:=aH::oK
def vX:=eB::oK
def vY:=j2::oO
def vZ:=r4::oN
def wA:=e2::pV
def wB:=d2::qQ
def wC:=[c9,dP,d0]
def wD:=h2::oN
def wE:=c9::pF
def wF:=bE::oK
def wG:=l1::oN
def wH:=[c9,d0,cU]
def wI:=c9::pV
def wJ:=f3::oM
def wK:=c9::rI
def wL:=b6::qR
def wM:=d2::pL
def wN:=[d2,gI,c9]
def wO:=[d2,aU,c9]
def wP:=e3::pM
def wQ:=w9::qE
def wR:=j9::pB
def wS:=[c8,i8,d0]
def wT:=cG::oM
def wU:=c9::qV
def wV:=e3::pE
def wW:=e3::pF
def wX:=c9::qF
def wY:=d2::rF
def wZ:=e3::oQ
def xA:=e2::pH
def xB:=d2::pD
def xC:=[c9,d0,cV]
def xD:=k1::oN
def xE:=aT::oK
def xF:=[c9,fF,d0]
def xG:=c8::qB
def xH:=l2::oQ
def xI:=[d2,c9,bG]
def xJ:=bS::oK
def xK:=c9::rH
def xL:=e9::oR
def xM:=f3::oZ
def xN:=[c9,d0,fH]
def xO:=c8::rJ
def xP:=b0::rK
def xQ:=b0::rL
def xR:=c8::rN
def xS:=d2::rM
def xT:=e9::rJ
def xU:=d2::rO
def xV:=b0::rR
def xW:=c8::rU
def xX:=d2::rQ
def xY:=b0::rJ
def xZ:=b6::rT
def yA:=e3::rM
def yB:=i9::rJ
def yC:=c8::sA
def yD:=b6::rV
def yE:=c8::sE
def yF:=d2::rS
def yG:=d2::rP
def yH:=b0::sD
def yI:=b0::rM
def yJ:=c8::rO
def yK:=b6::sB
def yL:=b0::rW
def yM:=g7::rL
def yN:=i5::rJ
def yO:=c8::sF
def yP:=c8::sJ
def yQ:=c8::rY
def yR:=b0::rZ
def yS:=c8::rX
def yT:=e9::rN
def yU:=o2::rJ
def yV:=b6::rK
def yW:=b0::sM
def yX:=d2::sC
def yY:=b0::rP
def yZ:=c8::sH
def zA:=d2::sG
def zB:=c8::sL
def zC:=c8::sW
def zD:=d2::sN
def zE:=b0::sK
def zF:=b0::sZ
def zG:=b0::sP
def zH:=b0::rX
def zI:=b0::rN
def zJ:=c8::tL
def zK:=c8::tG
def zL:=c8::rS
def zM:=c8::sX
def zN:=d2::sR
def zO:=d2::sS
def zP:=i1::rY
def zQ:=b0::tJ
def zR:=b6::tA
def zS:=b0::tK
def zT:=d2::sO
def zU:=b0::tI
def zV:=c8::sU
def zW:=b6::tU
def zX:=c8::tC
def zY:=c8::rZ
def zZ:=c8::tV
def A0:=e3::rP
def A1:=c9::tM
def A2:=k7::rJ
def A3:=e3::rO
def A4:=j9::rJ
def A5:=b0::tP
def A6:=b0::uD
def A7:=b0::tY
def A8:=d6::sI
def A9:=b6::uA
def B0:=b0::tQ
def B1:=b0::tB
def B2:=c8::rQ
def B3:=c8::uM
def B4:=c8::rM
def B5:=d2::sV
def B6:=d2::sQ
def B7:=c9::uN
def B8:=d2::tE
def B9:=d2::tN
def C0:=c8::tO
def C1:=c8::rW
def C2:=b6::uJ
def C3:=b0::tT
def C4:=c8::sQ
def C5:=c8::tW
def C6:=c8::tF
def C7:=o2::rN
def C8:=c8::uT
def C9:=c8::uU
def D0:=e3::sC
def D1:=c8::uX
def D2:=e3::rQ
def D3:=e3::sG
def D4:=d2::tH
def D5:=e3::rS
def D6:=c8::tX
def D7:=b0::uP
def D8:=b0::uK
def D9:=b0::uR
def E0:=c8::sR
def E1:=b0::vC
def E2:=c8::vE
def E3:=g7::rK
def E4:=c8::tD
def E5:=c8::vG
def E6:=aH::rJ
def E7:=c8::sG
def E8:=d2::uC
def E9:=d2::vL
def F0:=d2::uE
def F1:=b6::rW
def F3:=i1::sH
def F4:=b0::vP
def F5:=c8::uH
def F6:=b0::vQ
def F7:=b0::sY
def F8:=d6::rV
def F9:=b6::sI
def G0:=b6::uS
def G1:=s8::rL
def G2:=b0::vT
def G4:=b0::vV
def G5:=w4::rJ
def G6:=i5::sF
def G7:=c8::uW
def G8:=s7::rL
def G9:=d2::tR
def H0:=c9::wJ
def H1:=c9::rP
def H2:=c8::vM
def H3:=c8::vK
def H4:=c8::uF
def H5:=d2::tD
def H6:=dM::rJ
def H7:=s6::sB
def H8:=cR::rK
def H9:=b0::sL
def I0:=c8::tS
def I1:=dJ::rK
def I2:=c8::wO
def I3:=x8::rK
def I4:=b0::vS
def I5:=b0::vU
def I6:=b0::vW
def I7:=b0::sV
def I8:=dX::rJ
def I9:=b0::wS
def J0:=c8::uB
def J1:=c8::wB
def J2:=c8::wY
def J3:=c8::vD
def J4:=c8::xB
def J5:=e3::sO
def J6:=aD::rJ
def J7:=dN::rJ
def J8:=c8::tH
def J9:=c8::xE
def K0:=b0::xG
def K1:=c8::sO
def K2:=c8::uV
def K3:=b0::sX
def K4:=c8::xJ
def K5:=c8::uL
def K6:=i5::rN
def K7:=i5::wF
def K8:=d2::uB
def K9:=c8::vH
def L0:=c8::sN
def L1:=e9::rO
def L2:=c8::sC
def L3:=fB::rJ
def L4:=s4::rK
def L5:=d2::xK
def L6:=bC::rJ
def L7:=c8::xL
def L8:=c9::xM
def L9:=c8::sS
def M0:=b6::uG
def M1:=b6::sK
def M2:=c8::uO
def M3:=c8::wM
def M4:=c8::uZ
def M5:=c8::vA
def M6:=c8::v2::oY
def M7:=c8::d2::qD
def M8:=aL::rV
def M9:=c8::sY
def N0:=c8::uI
def N1:=b0::uI
def N2:=b0::sU
def N5:=b6::wQ
def N6:=[b6,g7,c8,j3]
def N7:=t9::rL
def N8:=b6::rL
def N9:=b0::c8::qQ
def O0:=b0::tZ
def O1:=w9::sD
def O2:=b0::c8::qI
def O3:=f1::tA
def O4:=d6::rL
def O5:=b0::vR
def O6:=b0::uQ
def O7:=iI::rJ
def O8:=c8::gK::oK
def O9:=c8::d2::qI
def P0:=c8::e9::pX
def P1:=dK::rL
def P2:=b0::c8::qC
def P3:=c9::e2::qV
def P4:=l8::rV
def P5:=c8::wR
def P6:=b0::c8::pD
def P7:=b0::c8::oP
def P8:=c8::k7::oS
def P9:=c8::aD::oK
def Q0:=c8::k7::oK
def Q1:=c8::cB::oL
def Q2:=[c8,d2,l1,d3]
def Q3:=c8::xI
def Q4:=c8::t2::oS
def Q5:=d2::tZ
def Q6:=e9::rU
def Q7:=aH::rN
def Q8:=e3::sV
def Q9:=e3::sQ
def R0:=c8::j9::oK
def R1:=c8::tE
def R2:=c8::vJ
def R3:=c8::rP
def R4:=c9::f3::oT
def R5:=cT::rJ
def R6:=[c8,d2,f3,t8]
def R7:=k7::sA
def R8:=dO::rN
def R9:=d2::vF
def S0:=d2::vI
def S1:=dO::rJ
def S2:=d2::uY
def S3:=iL::rJ
def S4:=d2::wD
def S5:=d2::wE
def S6:=b0::xO
def S7:=b6::xQ
def S8:=b6::xP
def S9:=b0::xR
def T0:=c8::xT
def T1:=b6::xV
def T2:=c8::xX
def T3:=b6::xY
def T4:=b0::xW
def T5:=c8::xU
def T6:=b0::yE
def T7:=b0::xS
def T8:=b0::yC
def T9:=c8::xS
def U0:=b0::yJ
def U1:=g7::xO
def U2:=b0::yA
def U3:=c8::yF
def U4:=b0::yO
def U5:=b0::yP
def U6:=c8::yB
def U7:=b0::yQ
def U8:=b0::yS
def U9:=b6::yW
def V0:=b6::yI
def V1:=b6::yL
def V2:=b0::zB
def V3:=b6::xO
def V4:=b6::yY
def V5:=b6::yH
def V6:=c8::yT
def V7:=c8::yU
def V8:=s4::xO
def V9:=b6::zS
def W0:=b0::zC
def W1:=b0::yG
def W2:=b0::yN
def W3:=c8::zT
def W4:=b0::zM
def W5:=c8::zA
def W6:=b6::zI
def W7:=b0::zL
def W8:=c8::yX
def W9:=c8::zD
def X0:=b6::zP
def X1:=b6::yM
def X2:=b6::A6
def X3:=w3::xQ
def X4:=b0::zX
def X5:=b0::yB
def X6:=c8::zN
def X7:=b0::zJ
def X8:=c8::A4
def X9:=b0::zK
def Y0:=h4::yK
def Y1:=b6::zE
def Y2:=b0::zV
def Y3:=b0::zY
def Y4:=b0::A0
def Y5:=c8::B6
def Y6:=c8::A2
def Y7:=c8::yG
def Y8:=b0::C0
def Y9:=d6::yH
def Z0:=b6::zG
def Z1:=b0::C4
def Z2:=s7::xO
def Z3:=b0::C6
def Z4:=b0::C8
def Z5:=b0::zZ
def Z6:=b0::C9
def Z7:=b0::B4
def Z8:=b0::B2
def Z9:=c8::B8
def a0a:=b0::xT
def a0b:=e9::xU
def a0c:=b0::yZ
def a0d:=s5::xP
def a0e:=b6::A5
def a0f:=d6::C2
def a0g:=b6::D9
def a0h:=b0::E0
def a0i:=b6::B1
def a0j:=b0::C5
def a0k:=b0::E2
def a0m:=b0::E4
def a0n:=d6::xQ
def a0o:=b0::D1
def a0p:=b0::E7
def a0q:=g7::xR
def a0r:=c8::E8
def a0t:=c8::zO
def a0u:=c8::F0
def a0v:=c8::A3
def a0w:=b6::F3
def a0x:=l3::yV
def a0y:=b6::zQ
def a0z:=b0::F5
def a0A:=x8::xP
def a0B:=f1::xQ
def a0C:=e4::A8
def a0D:=b6::G2
def a0E:=b6::G4
def a0F:=b6::D8
def a0G:=b6::xS
def a0H:=b6::E1
def a0I:=b6::zH
def a0J:=b6::yR
def a0K:=b0::B3
def a0L:=b6::G8
def a0M:=s8::xO
def a0N:=b0::E5
def a0O:=d2::A1
def a0P:=b6::zF
def a0Q:=c8::D2
def a0R:=b0::H2
def a0S:=b0::H3
def a0T:=b0::H4
def a0U:=c8::H5
def a0V:=c8::D3
def a0W:=c8::B9
def a0X:=b0::D6
def a0Y:=c8::E9
def a0Z:=c8::D5
def a00:=c8::H6
def a01:=b0::I0
def a02:=b6::yZ
def a03:=b0::I2
def a04:=b0::C1
def a05:=f1::F9
def a06:=d6::zF
def a07:=l4::xQ
def a08:=d6::yR
def a09:=b6::I9
def a1a:=i7::xQ
def a1b:=b0::J0
def a1c:=b0::C7
def a1d:=b0::J4
def a1e:=f1::A9
def a1f:=b0::G7
def a1g:=b6::E3
def a1h:=b0::J9
def a1i:=b6::K0
def a1j:=b0::K1
def a1k:=b0::B5
def a1l:=b0::K4
def a1m:=d2::B7
def a1n:=b0::K5
def a1o:=c8::K8
def a1p:=b0::K9
def a1q:=b0::L0
def a1r:=c8::L1
def a1s:=b0::L2
def a1t:=c8::L3
def a1u:=b0::L4
def a1v:=c8::L5
def a1w:=c8::yA
def a1x:=bY::xO
def a1y:=b0::L7
def a1z:=b0::L9
def a1A:=c8::D4
def a1B:=k6::zU
def a1C:=b0::M2
def a1D:=b0::M3
def a1E:=b6::zU
def a1F:=b6::H8
def a1G:=s6::xP
def a1H:=b6::F4
def a1I:=b0::M5
def a1J:=b0::M6
def a1K:=b6::A7
def a1L:=k6::xP
def a1M:=b0::M7
def a1N:=bP::xP
def a1O:=b6::F7
def a1P:=b6::I1
def a1Q:=b6::D7
def a1R:=b6::I3
def a1S:=b0::N0
def a1T:=i7::zR
def a1U:=z2::O4
def a1V:=d6::B0
def a1W:=b6::C3
def a1X:=f1::yY
def a1Y:=bB::xQ
def a1Z:=dF::xQ
def a10:=i7::yI
def a11:=b6::B0
def a12:=b0::O8
def a13:=b6::I6
def a14:=b6::I7
def a15:=b0::O9
def a16:=b0::P0
def a17:=b6::P1
def a18:=b6::P2
def a19:=b6::P4
def a2a:=d6::yV
def a2b:=d6::xP
def a2c:=b6::P6
def a2d:=q4::zW
def a2e:=b6::P7
def a2f:=b0::J2
def a2g:=b6::I5
def a2h:=b0::J3
def a2i:=e7::zW
def a2j:=b0::J8
def a2k:=b0::P8
def a2l:=b0::P9
def a2m:=b0::Q0
def a2n:=l8::xP
def a2o:=b0::Q1
def a2p:=b0::Q3
def a2q:=b0::Q4
def a2r:=b0::K2
def a2s:=b0::E6
def a2t:=b0::G5
def a2u:=b0::G6
def a2v:=b6::K3
def a2w:=c8::Q6
def a2x:=c8::Q9
def a2y:=b0::xU
def a2z:=b0::R0
def a2A:=b0::R1
def a2B:=b0::R2
def a2C:=b0::R3
def a2D:=c8::R5
def a2E:=c8::R7
def a2F:=c8::J6
def a2G:=e3::A1
def a2H:=b0::zO
def a2I:=i9::xT
def a2J:=c8::S3
def a2K:=c8::S4
def a2L:=c8::L6
def a2M:=eY::xO
def a2N:=b6::S6
def a2O:=b6::S9
def a2P:=b0::T0
def a2Q:=b0::T5
def a2R:=b0::T2
def a2S:=b6::T4
def a2T:=f1::S7
def a2U:=b6::U0
def a2V:=b0::T9
def a2W:=e7::S7
def a2X:=d6::S6
def a2Y:=b6::U2
def a2Z:=b6::U5
def a20:=b6::U8
def a21:=b6::T8
def a22:=i7::S7
def a23:=b6::U4
def a24:=b0::U6
def a25:=b0::U3
def a26:=b6::U7
def a27:=b6::U1
def a28:=b6::T7
def a29:=b0::V6
def a3a:=b0::V8
def a3b:=b6::V2
def a3c:=b0::V7
def a3d:=b6::W2
def a3e:=b0::W8
def a3f:=b0::W9
def a3g:=f1::T6
def a3h:=b6::X4
def a3i:=b0::W3
def a3j:=b6::W4
def a3k:=b6::X7
def a3l:=b0::X8
def a3m:=b0::W5
def a3n:=b6::X5
def a3o:=b6::Y4
def a3p:=d6::S8
def a3q:=aS::S6
def a3r:=b0::Y7
def a3s:=l3::S8
def a3t:=b6::Z3
def a3u:=b6::Z4
def a3v:=b6::Z6
def a3w:=d6::V5
def a3x:=h0::S6
def a3y:=b0::Y6
def a3z:=b0::X6
def a3A:=b6::X9
def a3B:=b0::Z9
def a3C:=b6::a0c
def a3D:=b6::a0j
def a3E:=b6::Z5
def a3F:=b6::a0k
def a3G:=u8::T1
def a3H:=b6::W7
def a3I:=b6::Z7
def a3J:=e4::S7
def a3K:=b0::a0u
def a3L:=bQ::S6
def a3M:=z4::S8
def a3N:=w3::S6
def a3O:=b0::Y5
def a3P:=b0::a0v
def a3Q:=b6::Y8
def a3R:=h4::S8
def a3S:=b6::Y2
def a3T:=f1::V0
def a3U:=d6::a0g
def a3V:=w1::S8
def a3W:=b6::W0
def a3X:=b6::W1
def a3Y:=b6::Y3
def a3Z:=b6::T6
def a30:=b6::a0p
def a31:=b6::Z8
def a32:=bX::S6
def a33:=h0::S8
def a34:=b0::a0t
def a35:=b6::a0S
def a36:=b6::a0T
def a37:=b0::a0r
def a38:=b0::a0U
def a39:=b0::a0V
def a4a:=b6::a0a
def a4b:=b0::a0W
def a4c:=b6::a0X
def a4d:=b0::a0Y
def a4e:=b0::a00
def a4f:=c8::a0b
def a4g:=b6::a0A
def a4h:=b6::Z2
def a4i:=d6::a0i
def a4j:=b6::a1c
def a4k:=b6::a1d
def a4l:=b6::a0K
def a4m:=b6::a1f
def a4n:=f1::X2
def a4o:=b6::a1h
def a4p:=b6::a1j
def a4q:=l4::S6
def a4r:=b6::a1l
def a4s:=l8::S6
def a4t:=b6::a1n
def a4u:=b0::a1o
def a4v:=w7::S8
def a4w:=b6::a1p
def a4x:=b6::X3
def a4y:=b6::a1q
def a4z:=b6::a0m
def a4A:=b0::a1r
def a4B:=b6::a1s
def a4C:=b0::a1t
def a4D:=b6::a0o
def a4E:=b0::a0Q
def a4F:=b6::a1x
def a4G:=h0::T1
def a4H:=b6::a1z
def a4I:=b0::a0Z
def a4J:=y8::S8
def a4K:=b6::a1M
def a4L:=b6::a0z
def a4M:=b6::a03
def a4N:=b6::a04
def a4O:=b6::a1S
def a4P:=bB::S7
def a4Q:=w5::S7
def a4R:=eR::T3
def a4S:=d6::a0e
def a4T:=e4::a0B
def a4U:=b6::a2f
def a4V:=j8::S7
def a4W:=b6::a2h
def a4X:=e4::a06
def a4Y:=e4::a07
def a4Z:=e4::V4
def a40:=e4::X3
def a41:=bK::S7
def a42:=b6::a2k
def a43:=b6::a2l
def a44:=b6::a1b
def a45:=l4::S7
def a46:=w1::S6
def a47:=d6::S7
def a48:=b6::a2m
def a49:=b6::a2u
def a5a:=l8::T8
def a5b:=aG::S6
def a5c:=d6::T8
def a5d:=hJ::T3
def a5e:=fV::S7
def a5f:=d6::W0
def a5g:=b6::a0q
def a5h:=d6::V3
def a5i:=b0::a2w
def a5j:=b0::a2x
def a5k:=b6::a2y
def a5l:=b6::a2z
def a5m:=b6::a2A
def a5n:=b6::Z1
def a5o:=b6::a2B
def a5p:=b6::a2C
def a5q:=b0::a2E
def a5r:=b0::a2F
def a5s:=i3::W6
def a5t:=q7::V3
def a5u:=b6::a1u
def a5v:=b0::a1v
def a5w:=b0::a1w
def a5x:=o7::S6
def a5y:=e4::T3
def a5z:=b6::a1y
def a5A:=b6::a0h
def a5B:=q4::S7
def a5C:=w0::S7
def a5D:=y9::S7
def a5E:=aF::S6
def a5F:=b0::a1A
def a5G:=bR::S6
def a5H:=dH::S6
def a5I:=b6::a1k
def a5J:=b6::a2H
def a5K:=u7::T3
def a5L:=fX::S6
def a5M:=b0::a2J
def a5N:=b0::a2K
def a5O:=b0::a2L
def a5P:=b0::a2M
def a5Q:=b6::b0::iE::rK
def a5R:=b6::b0::c8::wN
def a5S:=o6::y8::yD
def a5T:=aK::S8
def a5U:=cK::S8
def a5V:=fU::S8
def a5W:=y8::a0y
def a5X:=aY::S8
def a5Y:=o4::S8
def a5Z:=bP::S8
def a50:=w8::S8
def a51:=b6::a01
def a52:=b6::b0::eW::rK
def a53:=b6::a1D
def a54:=b6::b0::mF::rK
def a55:=b6::a1J
def a56:=[b6,b0,c8,d2,gJ,c9]
def a57:=[b6,b0,c8,d2,c9,nR]
def a58:=o6::S8
def a59:=eP::S8
def a6a:=b6::b0::c8::mO::oL
def a6b:=aC::S8
def a6c:=fJ::S8
def a6d:=[b6,b0,c8,d2,c9,iV]
def a6e:=jU::S8
def a6f:=b6::lV::xP
def a6g:=b6::eV::xP
def a6h:=[b6,b0,c8,d2,dZ,c9]
def a6i:=cJ::S8
def a6j:=[b6,b0,c8,d2,c9,oG]
def a6k:=e4::a08
def a6l:=bA::S7
def a6m:=y2::a2a
def a6n:=d6::a1a
def a6o:=e4::a2b
def a6p:=d6::b0::c8::e9::pB
def a6q:=e7::a0D
def a6r:=dT::a0D
def a6s:=b6::b0::c8::fA::oR
def a6t:=b6::b0::P5
def a6u:=b6::b0::c8::wZ
def a6v:=b6::b0::i9::rX
def a6w:=e4::a0I
def a6x:=q7::a0G
def a6y:=b6::b0::yT
def a6z:=[b6,b0,c8,d2,cG,d0]
def a6A:=b6::b0::J5
def a6B:=e4::Y9
def a6C:=w2::T1
def a6D:=b6::b0::D0
def a6E:=e4::T1
def a6F:=e4::d6::yI
def a6G:=d6::aF::xQ
def a6H:=d6::a0h
def a6I:=b6::b0::c8::wC
def a6J:=b6::b0::c8::vF
def a6K:=b6::b0::c8::xD
def a6L:=r0::a0m
def a6M:=b6::b0::c8::wD
def a6N:=d6::a2g
def a6O:=b6::l8::xQ
def a6P:=b6::l8::zF
def a6Q:=b6::b0::c8::xF
def a6R:=b6::b0::c8::wE
def a6S:=d6::a19
def a6T:=b6::b0::c8::o2::oR
def a6U:=s3::U1
def a6V:=z2::d6::xO
def a6W:=d6::a0J
def a6X:=d6::U1
def a6Y:=aF::T7
def a6Z:=b6::g7::yC
def a60:=b6::g7::xS
def a61:=b6::dK::xO
def a62:=w3::S9
def a63:=b6::b0::yU
def a64:=g7::c8::O7
def a65:=d6::b6::yC
def a66:=d6::a0G
def a67:=b6::w3::xO
def a68:=l4::V3
def a69:=dU::T1
def a7a:=b6::b0::c8::wV
def a7b:=w1::S9
def a7c:=f1::a0P
def a7d:=i7::V0
def a7e:=i7::T6
def a7f:=b6::b0::c8::nI::oK
def a7g:=b6::b0::Q7
def a7h:=b6::b0::K6
def a7i:=b6::b0::K7
def a7j:=b6::b0::Q8
def a7k:=b6::b0::e3::tR
def a7l:=g7::U6
def a7m:=b0::e9::yA
def a7n:=b0::e9::D0
def a7o:=bW::S6
def a7p:=b6::b0::c8::xC
def a7q:=b6::a2n
def a7r:=b6::a2t
def a7s:=b6::bR::xQ
def a7t:=b6::dH::xQ
def a7u:=b6::g7::zL
def a7v:=b6::b0::c8::cB::oK
def a7w:=b6::b0::c8::wG
def a7x:=b6::b0::c8::uE
def a7y:=b6::b0::c8::vI
def a7z:=b6::b0::c8::wH
def a7A:=b6::b0::c8::wI
def a7B:=[b6,b0,c8,d2,l7,t8]
def a7C:=b0::c8::d2::wU
def a7D:=b6::bY::xW
def a7E:=g7::V7
def a7F:=b0::c8::e9::tF
def a7G:=b0::c8::aT::rJ
def a7H:=b0::c8::J5
def a7I:=b0::a2G
def a7J:=b0::c8::e9::sA
def a7K:=e7::a0n
def a7L:=b6::a2Q
def a7M:=d6::a2N
def a7N:=b6::a2P
def a7O:=b6::a2R
def a7P:=b6::a2V
def a7Q:=h0::a2N
def a7R:=e4::a2N
def a7S:=i6::a2N
def a7T:=b6::a24
def a7U:=b6::a25
def a7V:=b6::a3a
def a7W:=b6::a3f
def a7X:=d6::a2O
def a7Y:=b6::a3l
def a7Z:=b6::a3c
def a70:=b6::a3e
def a71:=b6::a3i
def a72:=b6::a3r
def a73:=b6::a29
def a74:=g8::a2N
def a75:=b6::a3m
def a76:=b6::a3y
def a77:=b6::a3z
def a78:=b6::a3K
def a79:=b6::a3B
def a8a:=b6::a3P
def a8b:=n8::a2N
def a8c:=h0::a2S
def a8d:=e4::a2X
def a8e:=b6::a37
def a8f:=d6::a21
def a8g:=l4::a2N
def a8h:=b6::a3N
def a8i:=b6::a39
def a8j:=b6::a4b
def a8k:=b6::a4d
def a8l:=b0::a4f
def a8m:=u7::a2N
def a8n:=p4::a2N
def a8o:=h0::a2P
def a8p:=b6::a4E
def a8q:=b6::a3O
def a8r:=l5::a2N
def a8s:=k6::a2N
def a8t:=aA::a2N
def a8u:=b6::a5q
def a8v:=b6::a5r
def a8w:=d6::a33
def a8x:=j8::a3J
def a8y:=e7::a3J
def a8z:=e4::a3x
def a8A:=e4::a2O
def a8B:=h0::a2O
def a8C:=b6::a5v
def a8D:=q4::a2N
def a8E:=e7::a3I
def a8F:=e4::a28
def a8G:=o7::a2N
def a8H:=n8::a28
def a8I:=r2::a2N
def a8J:=b6::a34
def a8K:=b6::a5w
def a8L:=r0::a2N
def a8M:=e4::a2U
def a8N:=b6::a4A
def a8O:=b6::a5G
def a8P:=b6::a5H
def a8Q:=b6::a38
def a8R:=b6::a5L
def a8S:=b6::a4s
def a8T:=b6::a5N
def a8U:=b6::a3q
def a8V:=b6::a4e
def a8W:=b6::a5O
def a8X:=i3::a2N
def a8Y:=b6::a5P
def a8Z:=o6::a3s
def a80:=l3::a3b
def a81:=e4::a4q
def a82:=l4::a2O
def a83:=b6::a7G
def a84:=b6::a7H
def a85:=b6::a7I
def a86:=d6::a4v
def a87:=d6::a24
def a88:=e7::i6::S7
def a89:=e7::h0::S7
def a9a:=dD::a2N
def a9b:=eL::a2N
def a9c:=b6::b0::bZ::zJ
def a9d:=bH::a2N
def a9e:=y7::a2N
def a9f:=s2::a2N
def a9g:=g8::a2W
def a9h:=e7::a2U
def a9i:=[b6,b0,c8,d2,c9,gO,d0]
def a9j:=g8::a3p
def a9k:=u8::a4G
def a9l:=h0::a3A
def a9m:=i6::a2O
def a9n:=bW::a2N
def a9o:=e4::a30
def a9p:=r0::a2U
def a9q:=b6::b0::c8::L8
def a9r:=w6::a2N
def a9s:=b6::b0::eZ::xO
def a9t:=bK::a2N
def a9u:=h4::a23
def a9v:=l5::a23
def a9w:=d6::a5E
def a9x:=d6::a2P
def a9y:=d6::a25
def a9z:=b6::g7::U3
def a9A:=b6::b0::c8::cB::rJ
def a9B:=b6::b0::c8::d2::wG
def a9C:=b6::b0::c8::d2::wC
def a9D:=b6::a4u
def a9E:=b6::b0::c8::R9
def a9F:=b6::b0::c8::S0
def a9G:=b6::b0::c8::d2::wH
def a9H:=b6::b0::c8::d2::vJ
def a9I:=b6::b0::c8::d2::wI
def a9J:=b6::b0::c8::d2::xD
def a9K:=b6::b0::a0b
def a9L:=b6::b0::a0O
def a9M:=b6::b0::a1m
def a9N:=l5::a2O
def a9O:=[b6,b0,c8,d2,c9,nO,d0]
def a9P:=b6::b0::c8::d2::c9::rF
def a9Q:=w0::a2N
def a9R:=y9::a2N
def a9S:=w7::a2N
def a9T:=kY::a2N
def a9U:=fS::a2N
def a9V:=aF::a2N
def a9W:=b6::a5a
def a9X:=b6::b0::c8::E6
def a9Y:=b6::b0::c8::fA::rJ
def a9Z:=b6::b0::c8::yN
def a90:=b6::b0::a2D
def a91:=b6::b0::c8::i9::sW
def a92:=b6::b0::c8::i9::rN
def a93:=b6::b0::c8::i9::vX
def a94:=b6::b0::c8::S1
def a95:=b6::b0::c8::B5
def a96:=[b6,b0,c8,d2,c9,oB,d0]
def a97:=b6::b0::c8::G9
def a98:=b6::b0::c8::e3::tE
def a99:=b6::a4I
def b0a:=b6::b0::c8::D0
def b0b:=b6::b0::i9::xS
def b0c:=b0::c8::i9::yF
def b0d:=b0::c8::e9::xS
def b0e:=b0::c8::e9::yX
def b0f:=cL::a2N
def b0g:=b6::b0::cA::xO
def b0h:=b6::b0::c8::J7
def b0i:=w2::a2N
def b0j:=b6::eU::S6
def b0k:=b6::b0::eY::xW
def b0l:=b6::b0::dW::xW
def b0m:=b6::b0::c8::iK::rJ
def b0n:=b0::c8::cD::xT
def b0o:=b0::c8::o2::yF
def b0p:=b0::c8::e9::B9
def b0q:=b0::c8::a0O
def b0r:=i2::a2N
def b0s:=b6::b0::c8::d2::xN
def b0t:=h4::a2N
def b0u:=b6::a5F
def b0v:=eS::a2N
def b0w:=d6::a7T
def b0x:=b6::b0q
def b1n:=1880844493789993498
def b3p:=[0,1,2]
def c0G:L N3:=[(0,0,1),(1,4,6),(2,0,4)]
theorem b2w:baseOK b1n b3p c0G=true:=by decide+kernel
def c0I:L SliceD:=[]
theorem b64:∀ s∈c0I,SliceProp true b3p b1n s:=fun _ h=>by cases h
def c4H:List (Nat×L N3):=[]
def b31:Tabs:=(c4H.map (mkCut true c0I),[],[[]],[1,3,4],[0,2,5,6,7])
theorem c3r:TabsP true b3p b1n b31:=mkTabsP (cutsGood b64 (by decide+kernel)) (by decide+kernel)
def c3p:=[2,8,16]
def c3q:=[1,4,32,64,128]
def c0F:=toC16 b31.cuts
def c0H:=toC16 (b31.kws.map mkKwM)
theorem b3q:DagCfg true b3p b1n c0G b31 0 0 31 3 5 32 1057 32767 c3p c3q c0F c0H:=mkDagCfg b2w c3r (by decide+kernel)
def b5v:L LN:=[[0,1,2,3]]
def b3r:=[[b6,lT],[mJ,c8]]
theorem c0K:LevelN true b1n 1 b3r:=levelStep_fast (nl:=0) (nx:=[]) (decHints b5v 0 []) b3q (LevelN_nil true b1n 0) rfl rfl (by decide+kernel)
def c0P:=toC16 b3r
theorem c0N:2=b3r.length:=rfl
def b3s:=[eO::qZ,z0::qZ,[b6,fZ,c8],[b6,eX,c8]]
theorem c0L:LevelN true b1n 2 b3s:=levelStep_fast (nl:=2) (nx:=c0P) (decHints b5v 2 [16]) b3q c0K c0N rfl (by decide+kernel)
def c0Q:=toC16 b3s
theorem c0O:4=b3s.length:=rfl
def c0J:=[sT]
theorem c0M:LevelN true b1n 3 c0J:=levelStep_fast (nl:=4) (nx:=c0Q) (decHints b5v 4 [531]) b3q c0L c0O rfl (by decide+kernel)
theorem b30:LowN true b3p b1n 4:=lowSearch b2w c0M (by decide+kernel)
def b1r:=7957419012188434030
def b3u:=[0,1,2]
def c1m:L N3:=[(0,0,1),(1,0,2),(2,3,7)]
theorem b1W:baseOK b1r b3u c1m=true:=by decide+kernel
def c1o:L SliceD:=[]
theorem b8i:∀ s∈c1o,SliceProp true b3u b1r s:=fun _ h=>by cases h
def c4I:List (Nat×L N3):=[]
def b4e:Tabs:=(c4I.map (mkCut true c1o),[],[[]],[1,2,3,5,6],[0,4,7])
theorem c3N:TabsP true b3u b1r b4e:=mkTabsP (cutsGood b8i (by decide+kernel)) (by decide+kernel)
def c3L:=[2,4,8,32,64]
def c3M:=[1,16,128]
def c1l:=toC16 b4e.cuts
def c1n:=toC16 (b4e.kws.map mkKwM)
theorem b3v:DagCfg true b3u b1r c1m b4e 0 0 7 5 3 8 4681 32767 c3L c3M c1l c1n:=mkDagCfg b1W c3N (by decide+kernel)
def b5G:L LN:=[[0,1,2,3]]
def b3w:=[[0xa2a2a2a2a2a2a2a2,b0],[b6,gA]]
theorem c1q:LevelN true b1r 1 b3w:=levelStep_fast (nl:=0) (nx:=[]) (decHints b5G 0 []) b3v (LevelN_nil true b1r 0) rfl rfl (by decide+kernel)
def c1v:=toC16 b3w
theorem c1t:2=b3w.length:=rfl
def b3x:=[[e4,b6,b0],[aC,b6,b0],[n8,b6,b0],[b6,fZ,b0]]
theorem c1r:LevelN true b1r 2 b3x:=levelStep_fast (nl:=2) (nx:=c1v) (decHints b5G 2 [1]) b3v c1q c1t rfl (by decide+kernel)
def c1w:=toC16 b3x
theorem c1u:4=b3x.length:=rfl
def c1p:=[sT]
theorem c1s:LevelN true b1r 3 c1p:=levelStep_fast (nl:=4) (nx:=c1w) (decHints b5G 4 [0x1302]) b3v c1r c1u rfl (by decide+kernel)
theorem b3t:LowN true b3u b1r 4:=lowSearch b1W c1s (by decide+kernel)
def b1X:=12442509728149187756
def b3y:=[0,1,2]
def c12:L N3:=[(0,4,5),(1,0,2),(2,1,5)]
theorem b0O:baseOK b1X b3y c12=true:=by decide+kernel
def c14:L SliceD:=[]
theorem c0i:∀ s∈c14,SliceProp true b3y b1X s:=fun _ h=>by cases h
def c4J:List (Nat×L N3):=[]
def b4q:Tabs:=(c4J.map (mkCut true c14),[],[[]],[2,3,5,7],[0,1,4,6])
theorem c4f:TabsP true b3y b1X b4q:=mkTabsP (cutsGood c0i (by decide+kernel)) (by decide+kernel)
def c4d:=[4,8,32,128]
def c4e:=[1,2,16,64]
def c11:=toC16 b4q.cuts
def c13:=toC16 (b4q.kws.map mkKwM)
theorem c15:DagCfg true b3y b1X c12 b4q 0 0 15 4 4 16 4369 65535 c4d c4e c11 c13:=mkDagCfg b0O c4f (by decide+kernel)
def c4K:L LN:=[]
def c16:=[sT]
theorem c17:LevelN true b1X 2 c16:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4K 0 []) c15 (LevelN_nil true b1X 1) rfl rfl (by decide+kernel)
theorem b0R:LowN true b3y b1X 3:=lowSearch b0O c17 (by decide+kernel)
def b1Y:=3327647950551526958
def b3z:=[0,1,2]
def c2f:L N3:=[(0,0,1),(1,0,2),(2,2,6)]
theorem b0H:baseOK b1Y b3z c2f=true:=by decide+kernel
def c2h:L SliceD:=[]
theorem c0v:∀ s∈c2h,SliceProp true b3z b1Y s:=fun _ h=>by cases h
def c4L:List (Nat×L N3):=[]
def b4t:Tabs:=(c4L.map (mkCut true c2h),[],[[]],[1,2,3,5],[0,4,6,7])
theorem c4o:TabsP true b3z b1Y b4t:=mkTabsP (cutsGood c0v (by decide+kernel)) (by decide+kernel)
def c4m:=[2,4,8,32]
def c4n:=[1,16,64,128]
def c2e:=toC16 b4t.cuts
def c2g:=toC16 (b4t.kws.map mkKwM)
theorem c2i:DagCfg true b3z b1Y c2f b4t 0 0 15 4 4 16 4369 65535 c4m c4n c2e c2g:=mkDagCfg b0H c4o (by decide+kernel)
def c4M:L LN:=[]
def c2j:=[sT]
theorem c2k:LevelN true b1Y 2 c2j:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4M 0 []) c2i (LevelN_nil true b1Y 1) rfl rfl (by decide+kernel)
theorem b0J:LowN true b3z b1Y 3:=lowSearch b0H c2k (by decide+kernel)
def b1s:=4485090715960753726
def b3B:=[0,1,2]
def c2m:L N3:=[(0,0,1),(1,0,2),(2,0,4)]
theorem b1Z:baseOK b1s b3B c2m=true:=by decide+kernel
def c2o:L SliceD:=[]
theorem c0w:∀ s∈c2o,SliceProp true b3B b1s s:=fun _ h=>by cases h
def c4N:List (Nat×L N3):=[]
def b4u:Tabs:=(c4N.map (mkCut true c2o),[],[[]],[1,2,3,4,5],[0,6,7])
theorem c4r:TabsP true b3B b1s b4u:=mkTabsP (cutsGood c0w (by decide+kernel)) (by decide+kernel)
def c4p:=[2,4,8,16,32]
def c4q:=[1,64,128]
def c2l:=toC16 b4u.cuts
def c2n:=toC16 (b4u.kws.map mkKwM)
theorem b3C:DagCfg true b3B b1s c2m b4u 0 0 7 5 3 8 4681 32767 c4p c4q c2l c2n:=mkDagCfg b1Z c4r (by decide+kernel)
def b6a:L LN:=[[0,1,2,3]]
def b3D:=[[b0,iH],[0xcececececececece,c8]]
theorem c2q:LevelN true b1s 1 b3D:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6a 0 []) b3C (LevelN_nil true b1s 0) rfl rfl (by decide+kernel)
def c2v:=toC16 b3D
theorem c2t:2=b3D.length:=rfl
def b3E:=[e4::pJ,cK::pJ,[b0,eX,c8],[b0,c8,e9]]
theorem c2r:LevelN true b1s 2 b3E:=levelStep_fast (nl:=2) (nx:=c2v) (decHints b6a 2 [1]) b3C c2q c2t rfl (by decide+kernel)
def c2w:=toC16 b3E
theorem c2u:4=b3E.length:=rfl
def c2p:=[sT]
theorem c2s:LevelN true b1s 3 c2p:=levelStep_fast (nl:=4) (nx:=c2w) (decHints b6a 4 [786]) b3C c2r c2u rfl (by decide+kernel)
theorem b3A:LowN true b3B b1s 4:=lowSearch b1Z c2s (by decide+kernel)
def b1t:=1736164148113840152
def b3F:=[0,1,2]
def c2y:L N3:=[(0,2,3),(1,1,3),(2,0,4)]
theorem b1v:baseOK b1t b3F c2y=true:=by decide+kernel
def c2A:L SliceD:=[]
theorem c0x:∀ s∈c2A,SliceProp true b3F b1t s:=fun _ h=>by cases h
def c4O:List (Nat×L N3):=[]
def b4v:Tabs:=(c4O.map (mkCut true c2A),[],[[]],[3,4],[0,1,2,5,6,7])
theorem c4u:TabsP true b3F b1t b4v:=mkTabsP (cutsGood c0x (by decide+kernel)) (by decide+kernel)
def c4s:=[8,16]
def c4t:=[1,2,4,32,64,128]
def c2x:=toC16 b4v.cuts
def c2z:=toC16 (b4v.kws.map mkKwM)
theorem b3G:DagCfg true b3F b1t c2y b4v 0 0 63 2 6 64 65 4095 c4s c4t c2x c2z:=mkDagCfg b1v c4u (by decide+kernel)
def b6b:L LN:=[[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14]]
def b3H:=[[e4,u7,b0],[aC,eO,b6],kN::pJ,0x3232323232323232::qZ,q7::qZ,0x5454545454545454::pJ,[t9,eX,c8],lH::pJ,[b6,lT,b0],[b6,iD,c8],[b6,b0,0xd0d0d0d0d0d0d0d0],[b6,b0,iH],[b6,b0,0xf4f4f4f4f4f4f4f4],[b6,mK,c8],[b0,mJ,c8]]
theorem c2C:LevelN true b1t 2 b3H:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6b 0 []) b3G (LevelN_nil true b1t 1) rfl rfl (by decide+kernel)
def c2H:=toC16 b3H
theorem c2F:15=b3H.length:=rfl
def b3I:=[e4::sT,aC::sT,cK::sT,eO::sT,z0::sT,u7::sT,t9::sT,n8::sT,b6::fZ::pJ,[b6,b0,eX,c8],[b6,b0,c8,e9],[b6,b0,c8,i1]]
theorem c2D:LevelN true b1t 3 b3I:=levelStep_fast (nl:=15) (nx:=c2H) (decHints b6b 18 [0x3b52b2081b1a0b10,0x674923]) b3G c2C c2F rfl (by decide+kernel)
def c2I:=toC16 b3I
theorem c2G:12=b3I.length:=rfl
def c2B:=[sT]
theorem c2E:LevelN true b1t 4 c2B:=levelStep_fast (nl:=12) (nx:=c2I) (decHints b6b 12 [0x410b860a75392]) b3G c2D c2G rfl (by decide+kernel)
theorem b2P:LowN true b3F b1t 5:=lowSearch b1v c2E (by decide+kernel)
def b1u:=2893606913523066920
def b3K:=[0,1,2]
def c2K:L N3:=[(0,2,3),(1,1,3),(2,1,5)]
theorem b3J:baseOK b1u b3K c2K=true:=by decide+kernel
def c2M:L SliceD:=[]
theorem c0y:∀ s∈c2M,SliceProp true b3K b1u s:=fun _ h=>by cases h
def c4P:List (Nat×L N3):=[]
def b4w:Tabs:=(c4P.map (mkCut true c2M),[],[[]],[3,5],[0,1,2,4,6,7])
theorem c4x:TabsP true b3K b1u b4w:=mkTabsP (cutsGood c0y (by decide+kernel)) (by decide+kernel)
def c4v:=[8,32]
def c4w:=[1,2,4,16,64,128]
def c2J:=toC16 b4w.cuts
def c2L:=toC16 (b4w.kws.map mkKwM)
theorem b3L:DagCfg true b3K b1u c2K b4w 0 0 63 2 6 64 65 4095 c4v c4w c2J c2L:=mkDagCfg b3J c4x (by decide+kernel)
def b6d:L LN:=[[0,1,2,3]]
def b3M:=[[e4,cK],[t9,n8]]
theorem c2O:LevelN true b1u 1 b3M:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6d 0 []) b3L (LevelN_nil true b1u 0) rfl rfl (by decide+kernel)
def c2T:=toC16 b3M
theorem c2R:2=b3M.length:=rfl
def b3N:=[[e4,b6,b0],cK::qZ,t9::qZ,[n8,b6,b0]]
theorem c2P:LevelN true b1u 2 b3N:=levelStep_fast (nl:=2) (nx:=c2T) (decHints b6d 4 [0x1100]) b3L c2O c2R rfl (by decide+kernel)
def c2U:=toC16 b3N
theorem c2S:4=b3N.length:=rfl
def c2N:=[sT]
theorem c2Q:LevelN true b1u 3 c2N:=levelStep_fast (nl:=4) (nx:=c2U) (decHints b6d 4 [786]) b3L c2P c2S rfl (by decide+kernel)
theorem b6c:LowN true b3K b1u 4:=lowSearch b3J c2Q (by decide+kernel)
def b1w:=182398568089780872
def b2Q:=[0,1,2,3]
def c2W:L N3:=[(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
theorem b4x:baseOK b1w b2Q c2W=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c21:SliceProp true b2Q b1w (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) b4x b2w b30 (by decide+kernel)
def b6e:L SliceD:=[(12297829382473034410,4,[1,2,3],false)]
theorem c0z:∀ s∈b6e,SliceProp true b2Q b1w s:=fun s h=>by unfold b6e at h;rcases mc.mp h with rfl|h;exact c21;cases h
def c4Q:List (Nat×L N3):=[(0,[])]
def b4y:Tabs:=(c4Q.map (mkCut true b6e),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
theorem c4A:TabsP true b2Q b1w b4y:=mkTabsP (cutsGood c0z (by decide+kernel)) (by decide+kernel)
def c4y:=[8,128,512]
def c4z:=[1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def c2V:=toC16 b4y.cuts
def c2X:=toC16 (b4y.kws.map mkKwM)
theorem c2Y:DagCfg true b2Q b1w c2W b4y 1 1 8191 3 13 8192 67117057 549755813887 c4y c4z c2V c2X:=mkDagCfg b4x c4A (by decide+kernel)
def c4S:L LN:=[[0]]
def c2Z:=[xZ]
theorem c20:LevelN true b1w 4 c2Z:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4S 2 [0x7e0]) c2Y (LevelN_nil true b1w 3) rfl rfl (by decide+kernel)
theorem c4R:LowN true b2Q b1w 5:=lowSearch b4x c20 (by decide+kernel)
def b0X:=2948776850784790764
def b1y:=[0,1,2,3]
def c23:L N3:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem b1x:baseOK b0X b1y c23=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c3b:SliceProp true b1y b0X (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) b1x b1W b3t (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c3c:SliceProp true b1y b0X (18374966859414961920,4,[0,1,2],false):=mkSlice (w:=8) b1x b3J b6c (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c3d:SliceProp true b1y b0X (17361641481138401520,3,[0,1,3],false):=mkSlice (w:=4) b1x b0H b0J (by decide+kernel)
def b6h:L SliceD:=[(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
theorem c0A:∀ s∈b6h,SliceProp true b1y b0X s:=fun s h=>by unfold b6h at h;rcases mc.mp h with rfl|h;exact c3b;rcases mc.mp h with rfl|h;exact c3c;rcases mc.mp h with rfl|h;exact c3d;cases h
def c4T:List (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def b4z:Tabs:=(c4T.map (mkCut true b6h),[],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
theorem c4D:TabsP true b1y b0X b4z:=mkTabsP (cutsGood c0A (by decide+kernel)) (by decide+kernel)
def c4B:=[4,8,32,64,128,2048,8192]
def c4C:=[1,2,16,256,512,1024,4096,16384,32768]
def c22:=toC16 b4z.cuts
def c24:=toC16 (b4z.kws.map mkKwM)
theorem b3O:DagCfg true b1y b0X c23 b4z 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) c4B c4C c22 c24:=mkDagCfg b1x c4D (by decide+kernel)
def b6g:L LN:=[[0,1,2,3,4,5,6]]
def b3P:=[kN::rT,[b6,b0,mH,c8]]
theorem c26:LevelN true b0X 3 b3P:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6g 0 []) b3O (LevelN_nil true b0X 2) rfl rfl (by decide+kernel)
def c3e:=toC16 b3P
theorem c29:2=b3P.length:=rfl
def b3Q:=[eO::xZ,b6::fZ::rT,b6::eV::pJ]
theorem c27:LevelN true b0X 4 b3Q:=levelStep_fast (nl:=2) (nx:=c3e) (decHints b6g 8 [0x11334051]) b3O c26 c29 rfl (by decide+kernel)
def c3f:=toC16 b3Q
theorem c3a:3=b3Q.length:=rfl
def c25:=[xZ]
theorem c28:LevelN true b0X 5 c25:=levelStep_fast (nl:=3) (nx:=c3f) (decHints b6g 10 [0x5e1614225be0]) b3O c27 c3a rfl (by decide+kernel)
theorem b6f:LowN true b1y b0X 6:=lowSearch b1x c28 (by decide+kernel)
def b10:=623758066183571624
def b3R:=[0,1,2,3]
def c3h:L N3:=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem b2R:baseOK b10 b3R c3h=true:=by decide+kernel
def c3j:L SliceD:=[]
theorem c0B:∀ s∈c3j,SliceProp true b3R b10 s:=fun _ h=>by cases h
def c4U:List (Nat×L N3):=[]
def b4B:Tabs:=(c4U.map (mkCut true c3j),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem c4G:TabsP true b3R b10 b4B:=mkTabsP (cutsGood c0B (by decide+kernel)) (by decide+kernel)
def c4E:=[8,32,128,2048]
def c4F:=[1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def c3g:=toC16 b4B.cuts
def c3i:=toC16 (b4B.kws.map mkKwM)
theorem c3k:DagCfg true b3R b10 c3h b4B 0 0 4095 4 12 4096 68736258049 281474976710655 c4E c4F c3g c3i:=mkDagCfg b2R c4G (by decide+kernel)
def c4V:L LN:=[]
def c3l:=[xZ]
theorem c3m:LevelN true b10 3 c3l:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4V 0 []) c3k (LevelN_nil true b10 2) rfl rfl (by decide+kernel)
theorem b4A:LowN true b3R b10 4:=lowSearch b2R c3m (by decide+kernel)
def b03:=1799215504984381688
def b1A:=[0,1,2,3]
def b6D:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem b1z:baseOK b03 b1A b6D=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7a:SliceProp true b1A b03 (18374966859414961920,5,[0,1,2],false):=mkSlice (w:=8) b1z b1v b2P (by decide+kernel)
def b33:L SliceD:=[(18374966859414961920,5,[0,1,2],false)]
theorem b5w:∀ s∈b33,SliceProp true b1A b03 s:=fun s h=>by unfold b33 at h;rcases mc.mp h with rfl|h;exact b7a;cases h
def c3s:List (Nat×L N3):=[(0,[])]
def b2S:Tabs:=(c3s.map (mkCut true b33),[],[[]],[3,4,5,6,7,11,12],[0,1,2,8,9,10,13,14,15])
theorem c0T:TabsP true b1A b03 b2S:=mkTabsP (cutsGood b5w (by decide+kernel)) (by decide+kernel)
def c0R:=[8,16,32,64,128,2048,4096]
def c0S:=[1,2,4,256,512,1024,8192,16384,32768]
def b65:=toC16 b2S.cuts
def b66:=toC16 (b2S.kws.map mkKwM)
theorem b67:DagCfg true b1A b03 b6D b2S 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) c0R c0S b65 b66:=mkDagCfg b1z c0T (by decide+kernel)
def c3t:L LN:=[[0]]
def b68:=[xZ]
theorem b69:LevelN true b03 5 b68:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3t 2 [0x8fe0]) b67 (LevelN_nil true b03 4) rfl rfl (by decide+kernel)
theorem b32:LowN true b1A b03 6:=lowSearch b1z b69 (by decide+kernel)
def b04:=12465028069888666876
def b1B:=[0,1,2,3]
def b6E:L N3:=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem b1o:baseOK b04 b1B b6E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7g:SliceProp true b1B b04 (6148914691236517205,3,[1,2,3],false):=mkSlice (w:=0) b1o b0H b0J (by decide+kernel)
def b34:L SliceD:=[(6148914691236517205,3,[1,2,3],false)]
theorem b5x:∀ s∈b34,SliceProp true b1B b04 s:=fun s h=>by unfold b34 at h;rcases mc.mp h with rfl|h;exact b7g;cases h
def c3u:List (Nat×L N3):=[(0,[])]
def b2U:Tabs:=(c3u.map (mkCut true b34),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
theorem c0W:TabsP true b1B b04 b2U:=mkTabsP (cutsGood b5x (by decide+kernel)) (by decide+kernel)
def c0U:=[4,8,16,32,64,128,1024,2048,8192,32768]
def c0V:=[1,2,256,512,4096,16384]
def b7b:=toC16 b2U.cuts
def b7c:=toC16 (b2U.kws.map mkKwM)
theorem b7d:DagCfg true b1B b04 b6E b2U 1 1 63 10 6 64 18300341342965825 1152921504606846975 c0U c0V b7b b7c:=mkDagCfg b1o c0W (by decide+kernel)
def c3v:L LN:=[[0]]
def b7e:=[xZ]
theorem b7f:LevelN true b04 3 b7e:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3v 1 [0]) b7d (LevelN_nil true b04 2) rfl rfl (by decide+kernel)
theorem b2T:LowN true b1B b04 4:=lowSearch b1o b7f (by decide+kernel)
def b0V:=9849522676848167088
def b1p:=[0,1,2,3]
def b6F:L N3:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem b05:baseOK b0V b1p b6F=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7n:SliceProp true b1p b0V (12297829382473034410,3,[1,2,3],false):=mkSlice (w:=1) b05 b0O b0R (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7o:SliceProp true b1p b0V (17361641481138401520,3,[3,1,0],true):=mkSlice (w:=4) b05 b0H b0J (by decide+kernel)
def b35:L SliceD:=[(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem b5y:∀ s∈b35,SliceProp true b1p b0V s:=fun s h=>by unfold b35 at h;rcases mc.mp h with rfl|h;exact b7n;rcases mc.mp h with rfl|h;exact b7o;cases h
def c3w:List (Nat×L N3):=[(0,[]),(1,[])]
def b2W:Tabs:=(c3w.map (mkCut true b35),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
theorem c0Z:TabsP true b1p b0V b2W:=mkTabsP (cutsGood b5y (by decide+kernel)) (by decide+kernel)
def c0X:=[16,32,128,2048,32768]
def c0Y:=[1,2,4,8,64,256,512,1024,4096,8192,16384]
def b7h:=toC16 b2W.cuts
def b7i:=toC16 (b2W.kws.map mkKwM)
theorem b3Z:DagCfg true b1p b0V b6F b2W 2 2 2047 5 11 2048 17600780175361 36028797018963967 c0X c0Y b7h b7i:=mkDagCfg b05 c0Z (by decide+kernel)
def b6G:L LN:=[[0,1,2,3]]
def b2x:=[bV::wL,t9::rT]
theorem b7k:LevelN true b0V 3 b2x:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6G 0 []) b3Z (LevelN_nil true b0V 2) rfl rfl (by decide+kernel)
def b7p:=toC16 b2x
theorem b7m:2=b2x.length:=rfl
def b7j:=[xZ]
theorem b7l:LevelN true b0V 4 b7j:=levelStep_fast (nl:=2) (nx:=b7p) (decHints b6G 4 [0x2103]) b3Z b7k b7m rfl (by decide+kernel)
theorem b2V:LowN true b1p b0V 5:=lowSearch b05 b7l (by decide+kernel)
def b1q:=211109453807616750
def b18:=[0,1,2,3]
def b6H:L N3:=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem b06:baseOK b1q b18 b6H=true:=by decide+kernel
def b6I:L SliceD:=[]
theorem b5z:∀ s∈b6I,SliceProp true b18 b1q s:=fun _ h=>by cases h
def c3x:List (Nat×L N3):=[]
def b2X:Tabs:=(c3x.map (mkCut true b6I),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
theorem c02:TabsP true b18 b1q b2X:=mkTabsP (cutsGood b5z (by decide+kernel)) (by decide+kernel)
def c00:=[2,4,8,32,64,128,512]
def c01:=[1,16,256,1024,2048,4096,8192,16384,32768]
def b7q:=toC16 b2X.cuts
def b7r:=toC16 (b2X.kws.map mkKwM)
theorem b7s:DagCfg true b18 b1q b6H b2X 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) c00 c01 b7q b7r:=mkDagCfg b06 c02 (by decide+kernel)
def c3y:L LN:=[]
def b7t:=[xZ]
theorem b7u:LevelN true b1q 3 b7t:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3y 0 []) b7s (LevelN_nil true b1q 2) rfl rfl (by decide+kernel)
theorem b1C:LowN true b18 b1q 4:=lowSearch b06 b7u (by decide+kernel)
def b07:=767875453316237992
def b1D:=[0,1,2,3]
def b6J:L N3:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem b19:baseOK b07 b1D b6J=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7A:SliceProp true b1D b07 (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) b19 b1Z b3A (by decide+kernel)
def b36:L SliceD:=[(12297829382473034410,4,[1,2,3],false)]
theorem b5A:∀ s∈b36,SliceProp true b1D b07 s:=fun s h=>by unfold b36 at h;rcases mc.mp h with rfl|h;exact b7A;cases h
def c3z:List (Nat×L N3):=[(0,[])]
def b2Y:Tabs:=(c3z.map (mkCut true b36),[],[[]],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
theorem c05:TabsP true b1D b07 b2Y:=mkTabsP (cutsGood b5A (by decide+kernel)) (by decide+kernel)
def c03:=[8,32,128,512,2048]
def c04:=[1,2,4,16,64,256,1024,4096,8192,16384,32768]
def b7v:=toC16 b2Y.cuts
def b7w:=toC16 (b2Y.kws.map mkKwM)
theorem b7x:DagCfg true b1D b07 b6J b2Y 1 1 2047 5 11 2048 17600780175361 36028797018963967 c03 c04 b7v b7w:=mkDagCfg b19 c05 (by decide+kernel)
def c3A:L LN:=[[0]]
def b7y:=[xZ]
theorem b7z:LevelN true b07 4 b7y:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3A 2 [0x7e0]) b7x (LevelN_nil true b07 3) rfl rfl (by decide+kernel)
theorem b6K:LowN true b1D b07 5:=lowSearch b19 b7z (by decide+kernel)
def b08:=283168147373949934
def b1F:=[0,1,2,3]
def b6L:L N3:=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem b1E:baseOK b08 b1F b6L=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7G:SliceProp true b1F b08 (6148914691236517205,4,[1,2,3],false):=mkSlice (w:=0) b1E b2w b30 (by decide+kernel)
def b38:L SliceD:=[(6148914691236517205,4,[1,2,3],false)]
theorem b5B:∀ s∈b38,SliceProp true b1F b08 s:=fun s h=>by unfold b38 at h;rcases mc.mp h with rfl|h;exact b7G;cases h
def c3B:List (Nat×L N3):=[(0,[])]
def b2Z:Tabs:=(c3B.map (mkCut true b38),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
theorem c08:TabsP true b1F b08 b2Z:=mkTabsP (cutsGood b5B (by decide+kernel)) (by decide+kernel)
def c06:=[2,4,8,32,64,128,256,512]
def c07:=[1,16,1024,2048,4096,8192,16384,32768]
def b7B:=toC16 b2Z.cuts
def b7C:=toC16 (b2Z.kws.map mkKwM)
theorem b7D:DagCfg true b1F b08 b6L b2Z 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) c06 c07 b7B b7C:=mkDagCfg b1E c08 (by decide+kernel)
def c3C:L LN:=[[0]]
def b7E:=[xZ]
theorem b7F:LevelN true b08 4 b7E:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3C 2 [0x5e0]) b7D (LevelN_nil true b08 3) rfl rfl (by decide+kernel)
theorem b37:LowN true b1F b08 5:=lowSearch b1E b7F (by decide+kernel)
def b09:=646276407923050744
def b1G:=[0,1,2,3]
def b6M:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem b20:baseOK b09 b1G b6M=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7M:SliceProp true b1G b09 (12297829382473034410,3,[1,2,3],false):=mkSlice (w:=1) b20 b0H b0J (by decide+kernel)
def b39:L SliceD:=[(12297829382473034410,3,[1,2,3],false)]
theorem b5C:∀ s∈b39,SliceProp true b1G b09 s:=fun s h=>by unfold b39 at h;rcases mc.mp h with rfl|h;exact b7M;cases h
def c3D:List (Nat×L N3):=[(0,[])]
def b21:Tabs:=(c3D.map (mkCut true b39),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
theorem c1b:TabsP true b1G b09 b21:=mkTabsP (cutsGood b5C (by decide+kernel)) (by decide+kernel)
def c09:=[8,16,32,64,128,2048]
def c1a:=[1,2,4,256,512,1024,4096,8192,16384,32768]
def b7H:=toC16 b21.cuts
def b7I:=toC16 (b21.kws.map mkKwM)
theorem b7J:DagCfg true b1G b09 b6M b21 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 c09 c1a b7H b7I:=mkDagCfg b20 c1b (by decide+kernel)
def c3F:L LN:=[[0]]
def b7K:=[xZ]
theorem b7L:LevelN true b09 3 b7K:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3F 1 [0]) b7J (LevelN_nil true b09 2) rfl rfl (by decide+kernel)
theorem c3E:LowN true b1G b09 4:=lowSearch b20 b7L (by decide+kernel)
def b1b:=264027556895392682
def b1H:=[0,1,2,3]
def b6N:L N3:=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem b1a:baseOK b1b b1H b6N=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7S:SliceProp true b1H b1b (3689348814741910323,3,[0,3,2],false):=mkSlice (w:=0) b1a b0H b0J (by decide+kernel)
def b4a:L SliceD:=[(3689348814741910323,3,[0,3,2],false)]
theorem b5D:∀ s∈b4a,SliceProp true b1H b1b s:=fun s h=>by unfold b4a at h;rcases mc.mp h with rfl|h;exact b7S;cases h
def c3G:List (Nat×L N3):=[(0,[])]
def b22:Tabs:=(c3G.map (mkCut true b4a),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
theorem c1e:TabsP true b1H b1b b22:=mkTabsP (cutsGood b5D (by decide+kernel)) (by decide+kernel)
def c1c:=[2,8,32,128,256,512]
def c1d:=[1,4,16,64,1024,2048,4096,8192,16384,32768]
def b7N:=toC16 b22.cuts
def b7O:=toC16 (b22.kws.map mkKwM)
theorem b7P:DagCfg true b1H b1b b6N b22 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 c1c c1d b7N b7O:=mkDagCfg b1a c1e (by decide+kernel)
def c3H:L LN:=[[0]]
def b7Q:=[xZ]
theorem b7R:LevelN true b1b 3 b7Q:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3H 1 [0]) b7P (LevelN_nil true b1b 2) rfl rfl (by decide+kernel)
theorem b2a:LowN true b1H b1b 4:=lowSearch b1a b7R (by decide+kernel)
def b1c:=642335698118641898
def b1I:=[0,1,2,3]
def b6O:L N3:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem b2b:baseOK b1c b1I b6O=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b7Y:SliceProp true b1I b1c (14757395258967641292,3,[0,2,3],false):=mkSlice (w:=2) b2b b0H b0J (by decide+kernel)
def b4b:L SliceD:=[(14757395258967641292,3,[0,2,3],false)]
theorem b5E:∀ s∈b4b,SliceProp true b1I b1c s:=fun s h=>by unfold b4b at h;rcases mc.mp h with rfl|h;exact b7Y;cases h
def c3I:List (Nat×L N3):=[(0,[])]
def b23:Tabs:=(c3I.map (mkCut true b4b),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
theorem c1h:TabsP true b1I b1c b23:=mkTabsP (cutsGood b5E (by decide+kernel)) (by decide+kernel)
def c1f:=[2,8,32,64,128,2048]
def c1g:=[1,4,16,256,512,1024,4096,8192,16384,32768]
def b7T:=toC16 b23.cuts
def b7U:=toC16 (b23.kws.map mkKwM)
theorem b7V:DagCfg true b1I b1c b6O b23 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 c1f c1g b7T b7U:=mkDagCfg b2b c1h (by decide+kernel)
def c3J:L LN:=[[0]]
def b7W:=[xZ]
theorem b7X:LevelN true b1c 4 b7W:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3J 2 [0]) b7V (LevelN_nil true b1c 3) rfl rfl (by decide+kernel)
theorem b6P:LowN true b1I b1c 5:=lowSearch b2b b7X (by decide+kernel)
def b0M:=2015391585683381240
def b0Q:=[0,1,2,3]
def b6Q:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem b0P:baseOK b0M b0Q b6Q=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b79:SliceProp true b0Q b0M (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) b0P b1Z b3A (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8a:SliceProp true b0Q b0M (3689348814741910323,4,[2,3,0],false):=mkSlice (w:=0) b0P b1W b3t (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8b:SliceProp true b0Q b0M (6148914691236517205,3,[2,3,1],false):=mkSlice (w:=0) b0P b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8c:SliceProp true b0Q b0M (14757395258967641292,3,[0,2,3],false):=mkSlice (w:=2) b0P b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8d:SliceProp true b0Q b0M (1085102592571150095,3,[0,3,1],false):=mkSlice (w:=0) b0P b0O b0R (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8e:SliceProp true b0Q b0M (18374966859414961920,3,[2,1,0],true):=mkSlice (w:=8) b0P b0O b0R (by decide+kernel)
def b4d:L SliceD:=[(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[2,3,0],false),(6148914691236517205,3,[2,3,1],false),(14757395258967641292,3,[0,2,3],false),(1085102592571150095,3,[0,3,1],false),(18374966859414961920,3,[2,1,0],true)]
theorem b5F:∀ s∈b4d,SliceProp true b0Q b0M s:=fun s h=>by unfold b4d at h;rcases mc.mp h with rfl|h;exact b79;rcases mc.mp h with rfl|h;exact b8a;rcases mc.mp h with rfl|h;exact b8b;rcases mc.mp h with rfl|h;exact b8c;rcases mc.mp h with rfl|h;exact b8d;rcases mc.mp h with rfl|h;exact b8e;cases h
def c3K:List (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(1,0,2)]),(1,[(0,0,2)])]
def b25:Tabs:=(c3K.map (mkCut true b4d),[],[[]],[3,4,5,6,7,8,9,11,12],[0,1,2,10,13,14,15])
theorem c1k:TabsP true b0Q b0M b25:=mkTabsP (cutsGood b5F (by decide+kernel)) (by decide+kernel)
def c1i:=[8,16,32,64,128,256,512,2048,4096]
def c1j:=[1,2,4,1024,8192,16384,32768]
def b7Z:=toC16 b25.cuts
def b70:=toC16 (b25.kws.map mkKwM)
theorem b1J:DagCfg true b0Q b0M b6Q b25 8 8 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) c1i c1j b7Z b70:=mkDagCfg b0P c1k (by decide+kernel)
def b24:L LN:=[[0,1,2,3,4,5,8,9,10,11,13,15,12,14,16,17],[18,19,20,21,6,7,22,23,24,25,26,27,28,29,30]]
def b2y:=[[b6,b0,gD,mQ],[b6,b0,mR,e3]]
theorem b72:LevelN true b0M 3 b2y:=levelStep_fast (nl:=0) (nx:=[]) (decHints b24 0 []) b1J (LevelN_nil true b0M 2) rfl rfl (by decide+kernel)
def b8f:=toC16 b2y
theorem b76:2=b2y.length:=rfl
def b2z:=[bV::e4::wL,bV::eP::sT,[e4,b6,b0,d2,e3],eM::xZ,hG::xZ,[eP,b6,b0,gD,c8],0x5f005f005f005f00::xZ,[n8,b6,b0,d2,e3],lH::rT,0xaa0aaa0aaa0aaa0a::rT,cO::rT,b6::b0::mH::oU,b6::b0::0xdd00dd00dd00dd00::oU,[b6,b0,gD,c8,l0],[b6,b0,c8,s9,d2],[b6,b0,c8,iH,d2],[b6,b0,c8,mQ,d2],[b6,b0,c8,mR,d2],[b6,b0,c8,0xfaf0faf0faf0faf0,d2],[b6,b0,c8,0xfc00fc00fc00fc00,d2],b6::0xccfcccfcccfcccfc::oU,b6::mK::oU,b6::gC::oU]
theorem b73:LevelN true b0M 4 b2z:=levelStep_fast (nl:=2) (nx:=b8f) (decHints b24 28 [0x5223ab2206110710,0x29b32243270163]) b1J b72 b76 rfl (by decide+kernel)
def b8g:=toC16 b2z
theorem b77:23=b2z.length:=rfl
def b2A:=[e7::xZ,bV::xZ,e4::xZ,eM::xZ,cK::xZ,eO::xZ,eP::xZ,n8::xZ,w8::xZ,b6::b0::gD::oU,[b6,b0,c8,i1,d2],[b6,b0,c8,d2,l0],[b6,b0,c8,d2,e3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b74:LevelN true b0M 5 b2A:=levelStep_fast (nl:=23) (nx:=b8g) (decHints b24 257 [0xe020042bb2123102,0x31c3414b240e0420,0x250e4756450e4114,0x220eb2520012310,0x551331200268020e,0x242cb20e015450e4,0x320023121e017b25,0x200211316b3530e1,0x1311330e143db313,0x11222c321027a1,0x240b020e022b252,0x42fb211223c321,0x3131020202002002,0xb3213445490e4a8b,0x11313130e1030203,0x30205b32133530c,0x111b33458b3130e1,0x954543131020280b,0x445]) b1J b73 b77 rfl (by decide+kernel)
def b8h:=toC16 b2A
theorem b78:13=b2A.length:=rfl
def b71:=[xZ]
theorem b75:LevelN true b0M 6 b71:=levelStep_fast (nl:=13) (nx:=b8h) (decHints b24 24 [0x10603b0800b01b01,0x977b4b2b16b1a15b]) b1J b74 b78 rfl (by decide+kernel)
theorem b4c:LowN true b0Q b0M 7:=lowSearch b0P b75 (by decide+kernel)
def b1d:=1943895850660535034
def b1K:=[0,1,2,3]
def b6R:L N3:=[(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem b26:baseOK b1d b1K b6R=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8o:SliceProp true b1K b1d (3689348814741910323,4,[0,2,3],false):=mkSlice (w:=0) b26 b1W b3t (by decide+kernel)
def b4f:L SliceD:=[(3689348814741910323,4,[0,2,3],false)]
theorem b5H:∀ s∈b4f,SliceProp true b1K b1d s:=fun s h=>by unfold b4f at h;rcases mc.mp h with rfl|h;exact b8o;cases h
def c3O:List (Nat×L N3):=[(0,[])]
def b27:Tabs:=(c3O.map (mkCut true b4f),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
theorem c1z:TabsP true b1K b1d b27:=mkTabsP (cutsGood b5H (by decide+kernel)) (by decide+kernel)
def c1x:=[2,8,16,32,64,128,512,2048,4096]
def c1y:=[1,4,256,1024,8192,16384,32768]
def b8j:=toC16 b27.cuts
def b8k:=toC16 (b27.kws.map mkKwM)
theorem b8l:DagCfg true b1K b1d b6R b27 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) c1x c1y b8j b8k:=mkDagCfg b26 c1z (by decide+kernel)
def c3Q:L LN:=[[0]]
def b8m:=[xZ]
theorem b8n:LevelN true b1d 4 b8m:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3Q 2 [0x5e0]) b8l (LevelN_nil true b1d 3) rfl rfl (by decide+kernel)
theorem c3P:LowN true b1K b1d 5:=lowSearch b26 b8n (by decide+kernel)
def b1e:=273034893591184330
def b1M:=[0,1,2,3]
def b6S:L N3:=[(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem b1L:baseOK b1e b1M b6S=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8u:SliceProp true b1M b1e (6148914691236517205,5,[1,2,3],false):=mkSlice (w:=0) b1L b1v b2P (by decide+kernel)
def b4h:L SliceD:=[(6148914691236517205,5,[1,2,3],false)]
theorem b5I:∀ s∈b4h,SliceProp true b1M b1e s:=fun s h=>by unfold b4h at h;rcases mc.mp h with rfl|h;exact b8u;cases h
def c3R:List (Nat×L N3):=[(0,[])]
def b28:Tabs:=(c3R.map (mkCut true b4h),[],[[]],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
theorem c1C:TabsP true b1M b1e b28:=mkTabsP (cutsGood b5I (by decide+kernel)) (by decide+kernel)
def c1A:=[2,8,64,128,256,512]
def c1B:=[1,4,16,32,1024,2048,4096,8192,16384,32768]
def b8p:=toC16 b28.cuts
def b8q:=toC16 (b28.kws.map mkKwM)
theorem b8r:DagCfg true b1M b1e b6S b28 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 c1A c1B b8p b8q:=mkDagCfg b1L c1C (by decide+kernel)
def c3S:L LN:=[[0]]
def b8s:=[xZ]
theorem b8t:LevelN true b1e 5 b8s:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3S 2 [0xafe0]) b8r (LevelN_nil true b1e 4) rfl rfl (by decide+kernel)
theorem b4g:LowN true b1M b1e 6:=lowSearch b1L b8t (by decide+kernel)
def b1f:=180146733915832960
def b1N:=[0,1,2,3]
def b6T:L N3:=[(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b2c:baseOK b1f b1N b6T=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8A:SliceProp true b1N b1f (12297829382473034410,5,[1,2,3],false):=mkSlice (w:=1) b2c b1v b2P (by decide+kernel)
def b4i:L SliceD:=[(12297829382473034410,5,[1,2,3],false)]
theorem b5J:∀ s∈b4i,SliceProp true b1N b1f s:=fun s h=>by unfold b4i at h;rcases mc.mp h with rfl|h;exact b8A;cases h
def c3T:List (Nat×L N3):=[(0,[])]
def b29:Tabs:=(c3T.map (mkCut true b4i),[],[[]],[7,9],[0,1,2,3,4,5,6,8,10,11,12,13,14,15])
theorem c1F:TabsP true b1N b1f b29:=mkTabsP (cutsGood b5J (by decide+kernel)) (by decide+kernel)
def c1D:=[128,512]
def c1E:=[1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384,32768]
def b8v:=toC16 b29.cuts
def b8w:=toC16 (b29.kws.map mkKwM)
theorem b8x:DagCfg true b1N b1f b6T b29 1 1 16383 2 14 16384 16385 268435455 c1D c1E b8v b8w:=mkDagCfg b2c c1F (by decide+kernel)
def c3U:L LN:=[[0]]
def b8y:=[xZ]
theorem b8z:LevelN true b1f 5 b8y:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3U 2 [0xcfe0]) b8x (LevelN_nil true b1f 4) rfl rfl (by decide+kernel)
theorem b6U:LowN true b1N b1f 6:=lowSearch b2c b8z (by decide+kernel)
def b1g:=182658344891772620
def b1O:=[0,1,2,3,4]
def b6V:L N3:=[(0,8,9),(1,0,2),(2,25,29),(3,1,9),(4,2,18)]
theorem b3a:baseOK b1g b1O b6V=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8G:SliceProp true b1O b1g (1085102592571150095,6,[0,1,3,4],false):=mkSlice (w:=0) b3a b1x b6f (by decide+kernel)
def b4j:L SliceD:=[(1085102592571150095,6,[0,1,3,4],false)]
theorem b5K:∀ s∈b4j,SliceProp true b1O b1g s:=fun s h=>by unfold b4j at h;rcases mc.mp h with rfl|h;exact b8G;cases h
def c3V:List (Nat×L N3):=[(0,[])]
def b3b:Tabs:=(c3V.map (mkCut true b4j),[],[[]],[2,3,6,7,9,10,11,13,14,15,19,23,25],[0,1,4,5,8,12,16,17,18,20,21,22,24,26,27,28,29,30,31])
theorem c1I:TabsP true b1O b1g b3b:=mkTabsP (cutsGood b5K (by decide+kernel)) (by decide+kernel)
def c1G:=[4,8,64,128,512,1024,2048,8192,16384,32768,524288,8388608,33554432]
def c1H:=[1,2,16,32,256,4096,65536,131072,262144,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def b8B:=toC16 b3b.cuts
def b8C:=toC16 (b3b.kws.map mkKwM)
theorem b8D:DagCfg true b1O b1g b6V b3b 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) c1G c1H b8B b8C:=mkDagCfg b3a c1I (by decide+kernel)
def c3X:L LN:=[[0]]
def b8E:=[S8]
theorem b8F:LevelN true b1g 6 b8E:=levelStep_fast (nl:=0) (nx:=[]) (decHints c3X 2 [0x20fe0]) b8D (LevelN_nil true b1g 5) rfl rfl (by decide+kernel)
theorem c3W:LowN true b1O b1g 7:=lowSearch b3a b8F (by decide+kernel)
def b0B:=240848898293738188
def b0E:=[0,1,2,3,4]
def b6W:L N3:=[(0,8,9),(1,0,2),(2,17,21),(3,1,9),(4,0,16)]
theorem b0F:baseOK b0B b0E b6W=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8V:SliceProp true b0E b0B (1085102592571150095,7,[0,3,4,1],false):=mkSlice (w:=0) b0F b0P b4c (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8W:SliceProp true b0E b0B (3689348814741910323,6,[0,3,4,2],false):=mkSlice (w:=0) b0F b1z b32 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8X:SliceProp true b0E b0B (17361641481138401520,6,[1,0,3,4],false):=mkSlice (w:=4) b0F b1L b4g (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8Y:SliceProp true b0E b0B (12297829382473034410,5,[3,1,2,4],false):=mkSlice (w:=1) b0F b1E b37 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8Z:SliceProp true b0E b0B (71777214294589695,5,[1,2,4,0],false):=mkSlice (w:=0) b0F b26 c3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b80:SliceProp true b0E b0B (3472328296227680304,5,[0,3,4],false):=mkSlice (w:=4) b0F b1v b2P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b81:SliceProp true b0E b0B (6148914691236517205,4,[4,1,2,3],false):=mkSlice (w:=0) b0F b06 b1C (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b82:SliceProp true b0E b0B (18374966859414961920,4,[0,1,2,4],false):=mkSlice (w:=8) b0F b1a b2a (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b83:SliceProp true b0E b0B (723401728380766730,4,[3,1,4],false):=mkSlice (w:=1) b0F b1Z b3A (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b84:SliceProp true b0E b0B (47851476196393130,4,[1,2,4],false):=mkSlice (w:=1) b0F b2w b30 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5M:SliceProp true b0E b0B (4222189076152335,4,[1,4,0],false):=mkSlice (w:=0) b0F b1W b3t (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5N:SliceProp true b0E b0B (868082074056920076,3,[4,3,0],true):=mkSlice (w:=2) b0F b0O b0R (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5O:SliceProp true b0E b0B (16557098929935,3,[0,1,3],false):=mkSlice (w:=0) b0F b0O b0R (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5P:SliceProp true b0E b0B (2459565876494606882,3,[3,4,2],false):=mkSlice (w:=1) b0F b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5Q:SliceProp true b0E b0B (361700864190383365,3,[4,1,3],false):=mkSlice (w:=0) b0F b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5R:SliceProp true b0E b0B (13889313184910721216,3,[4,3,0],true):=mkSlice (w:=6) b0F b0O b0R (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5S:SliceProp true b0E b0B (3674993371882992384,3,[0,4,2],false):=mkSlice (w:=8) b0F b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5T:SliceProp true b0E b0B (67555025218437360,3,[1,4,0],false):=mkSlice (w:=4) b0F b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5U:SliceProp true b0E b0B (1080880403494997760,3,[0,4,1],false):=mkSlice (w:=8) b0F b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5V:SliceProp true b0E b0B (264913582878960,3,[0,1,3],false):=mkSlice (w:=4) b0F b0O b0R (by decide+kernel)
def b4k:L SliceD:=[(1085102592571150095,7,[0,3,4,1],false),(3689348814741910323,6,[0,3,4,2],false),(17361641481138401520,6,[1,0,3,4],false),(12297829382473034410,5,[3,1,2,4],false),(71777214294589695,5,[1,2,4,0],false),(3472328296227680304,5,[0,3,4],false),(6148914691236517205,4,[4,1,2,3],false),(18374966859414961920,4,[0,1,2,4],false),(723401728380766730,4,[3,1,4],false),(47851476196393130,4,[1,2,4],false),(4222189076152335,4,[1,4,0],false),(868082074056920076,3,[4,3,0],true),(16557098929935,3,[0,1,3],false),(2459565876494606882,3,[3,4,2],false),(361700864190383365,3,[4,1,3],false),(13889313184910721216,3,[4,3,0],true),(3674993371882992384,3,[0,4,2],false),(67555025218437360,3,[1,4,0],false),(1080880403494997760,3,[0,4,1],false),(264913582878960,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem b5L:∀ s∈b4k,SliceProp true b0E b0B s:=fun s h=>by unfold b4k at h;rcases mc.mp h with rfl|h;exact b8V;rcases mc.mp h with rfl|h;exact b8W;rcases mc.mp h with rfl|h;exact b8X;rcases mc.mp h with rfl|h;exact b8Y;rcases mc.mp h with rfl|h;exact b8Z;rcases mc.mp h with rfl|h;exact b80;rcases mc.mp h with rfl|h;exact b81;rcases mc.mp h with rfl|h;exact b82;rcases mc.mp h with rfl|h;exact b83;rcases mc.mp h with rfl|h;exact b84;rcases mc.mp h with rfl|h;exact b5M;rcases mc.mp h with rfl|h;exact b5N;rcases mc.mp h with rfl|h;exact b5O;rcases mc.mp h with rfl|h;exact b5P;rcases mc.mp h with rfl|h;exact b5Q;rcases mc.mp h with rfl|h;exact b5R;rcases mc.mp h with rfl|h;exact b5S;rcases mc.mp h with rfl|h;exact b5T;rcases mc.mp h with rfl|h;exact b5U;rcases mc.mp h with rfl|h;exact b5V;cases h
def c3Y:List (Nat×L N3):=[(3,[]),(4,[]),(1,[]),(8,[]),(6,[]),(10,[]),(7,[]),(11,[]),(9,[]),(12,[]),(5,[]),(0,[]),(16,[]),(19,[]),(13,[]),(14,[]),(17,[]),(15,[]),(1,[(2,0,2)]),(5,[(2,0,2)]),(18,[]),(1,[(2,1,2)]),(9,[(1,0,1)]),(0,[(2,0,2)]),(1,[(0,0,2)]),(0,[(1,1,2)]),(5,[(2,1,2)]),(9,[(3,1,2)]),(2,[(2,1,2)]),(2,[(1,1,2)]),(2,[(1,2,3)]),(5,[(1,0,1)]),(0,[(2,0,1)]),(1,[(0,0,1)]),(2,[(1,1,3)]),(0,[(1,1,2),(0,0,4)]),(5,[(0,0,2)]),(5,[(3,1,2)]),(2,[(1,2,3),(0,1,4)]),(0,[(0,0,2)]),(0,[(3,1,2)]),(5,[(1,1,2)]),(0,[(1,1,3),(0,2,3)]),(0,[(1,2,3),(2,0,2)]),(2,[(1,2,3),(3,1,4)]),(0,[(1,2,3)]),(5,[(1,0,2)]),(5,[(3,0,1)]),(0,[(0,0,2),(1,4,1)]),(0,[(1,2,3),(0,0,2)]),(0,[(2,0,2),(2,2,3)]),(5,[(0,0,2),(1,3,1)]),(0,[(2,2,3)]),(1,[(0,1,2)]),(5,[(0,0,1)]),(5,[(3,0,2)]),(8,[(1,0,2)]),(9,[(0,1,2)]),(10,[(0,1,2)]),(0,[(1,3,1),(2,4,2)]),(1,[(0,0,2),(3,4,1)]),(0,[(0,2,3)]),(0,[(1,1,3)]),(0,[(2,0,3)]),(5,[(0,1,2)]),(5,[(2,0,1)]),(0,[(1,1,2),(0,3,4)]),(0,[(2,0,3),(1,4,2)]),(1,[(0,1,2),(2,0,4)]),(5,[(0,0,2),(3,3,1)]),(5,[(0,1,2),(1,0,3)]),(5,[(0,1,2),(2,0,3)]),(5,[(1,0,1),(0,0,1)]),(5,[(1,1,2),(0,0,3)]),(5,[(1,1,2),(3,0,3)]),(5,[(2,0,2),(3,0,2)]),(5,[(3,0,1),(1,3,2)]),(5,[(3,0,1),(3,3,2)])]
def b3c:Tabs:=(c3Y.map (mkCut true b4k),[],[[]],[6,7,9,11,13,15,16,17,18,20,22,24,25],[1,4,5,8,14,19,21,23,26,27,28,29,31])
theorem c1L:TabsP true b0E b0B b3c:=mkTabsP (cutsGood b5L (by decide+kernel)) (by decide+kernel)
def c1J:=[64,128,512,2048,8192,32768,65536,131072,262144,1048576,4194304,16777216,33554432]
def c1K:=[2,16,32,256,16384,524288,2097152,8388608,67108864,134217728,268435456,536870912,2147483648]
def b8H:=toC16 b3c.cuts
def b8I:=toC16 (b3c.kws.map mkKwM)
theorem b0Y:DagCfg true b0E b0B b6W b3c 78 78 8191 13 13 8192 (ofL [4504149450301441,144132782409646112,68727866368]) (ofL [1152921504606846975,1152921504606846975,562949953421311]) c1J c1K b8H b8I:=mkDagCfg b0F c1L (by decide+kernel)
def b1P:L LN:=[[3,0,1,5,4,7,2,6,9,10,8,12,13,19,15,14],[16,18,17,20,22,27,11,21,24,78,87,26,79,80,86,25],[82,81,83,84,91,144,85,106,109,117,28,88,105,121,128,29],[30,92,96,98,104,108,110,113,114,118,155,162,23,31,33,34],[35,89,90,93,97,100,107,116,119,126,130,140,142,156,36,37],[94,95,101,111,120,122,123,124,125,127,131,132,141,143,145,146],[147,148,149,150,151,153,154,157,161,163,164,165,166,211,220,38],[99,102,103,112,133,136,137,138,152,158,160,171,174,175,182,201],[210,213,240,39,40,41,42,43,44,115,129,134,135,139,167,168],[169,170,172,173,176,177,179,180,184,185,186,187,194,202,204,209],[214,216,217,219,221,222,273,45,46,47,48,49,50,51,159,178],[181,183,189,190,191,192,193,195,196,197,200,203,205,206,207,208],[215,218,223,268,271,272,274,32,52,53,54,55,56,57,58,59],[60,188,198,199,212,224,226,231,233,238,241,244,247,249,250,255],[256,257,258,260,261,262,263,264,265,266,267,269,270,275,276,277],[278,279,61,62,63,64,65,66,67,68,69,70,71,72,73,74],[75,76,77,225,227,228,229,230,232,234,235]]
def b2B:=[i2::gH::pI,[i2,i1,eA,i4],[h4,b0,aB,k4],[h4,b0,t3,aV],[l3,c8,aB,l0],b6::lS::qS,b6::0xfcecffccfcecffcc::pL,b6::mY::pI,[i1,d2,aB,i4],i1::aB::pA]
theorem b8K:LevelN true b0B 3 b2B:=levelStep_fast (nl:=0) (nx:=[]) (decHints b1P 0 []) b0Y (LevelN_nil true b0B 2) rfl rfl (by decide+kernel)
def b85:=toC16 b2B
theorem b8Q:10=b2B.length:=rfl
def b2C:=[i2::e7::uG,[i2,h4,b0,t4,k4],[i2,l3,c8,t4,l0],i2::fR::uG,i2::dG::uG,i2::b6::dY::pI,[i2,b0,c8,t3,i4],[i2,b0,c8,eA,i4],i2::b0::gH::oL,[i2,i1,d2,t4,i4],i2::i1::uZ,jF::F1,o6::aY::b6::qS,o6::b6::p9::pI,dA::M0,aK::o4::b6::qS,aK::M1,aK::b6::0xfcfc0030fcfc0030::oL,aK::b6::i1::pZ,jN::eJ::rV,aY::w8::b6::qS,aY::M1,eJ::s6::rV,0x300ffcc0300ffcc::M1,0x302ffaa0302ffaa::yK,0xf0a05000f0a0500::b0::uO,[h4,o4,k6,b0,k4],[h4,o4,s6,b0,c9],h4::o4::vN,h4::w8::vN,[h4,k6,b0,d2,aV],h4::H7,h4::s6::vN,h4::b0::uO,kK::H7,[cJ,o4,s6,b0,c9],[l3,o4,k6,c8,l0],l3::hN::b6::oU,[l3,b0,c8,d2,aB],o4::k6::uG,o4::k6::i1::pA,o4::s6::b0::qS,o4::b6::p9::pA,[o4,b6,i1,c9,fG],kW::b6::i1::oX,hN::F1,0x5554550055545500::zE,bN::zE,bN::zP,lA::F1,w8::k6::uG,0xaaa8aa00aaa8aa00::zE,s6::zE,s6::mL::rW,s6::zP,b6::lR::rW,b6::lS::rV,b6::b0::0xf0a0ff00f0a0ff00::pL,[b6,b0,p9,d2,cF],b6::b0::0xfcfc0054fcfc0054::oL,b6::b0::mY::oL,b6::b0::0xfcfca800fcfca800::oL,b6::cR::sK,b6::iF::sK,b6::gC::sK,b6::gH::rY,[b6,p9,d2,c9,fG],[b6,p9,d2,f3,i4],b6::p9::uZ,b6::iN::rY,b6::dY::sH,b6::dY::rY,b6::dY::pI,b6::mZ::rY,b6::iO::rY,[b6,i1,d2,aV,i4],b6::i1::eA::oX,[b0,c8,d2,aB,i4],b0::c8::aB::pL,b0::c8::aB::pA,b0::c8::aB::oY,b0::c8::nF::pL,b0::c8::nF::oY,b0::c8::t3::rA,b0::c8::t3::qU,b0::c8::eA::qH,[b0,c8,t4,c9,nW],b0::bC::uO,b0::i1::uO]
theorem b8L:LevelN true b0B 4 b2C:=levelStep_fast (nl:=10) (nx:=b85) (decHints b1P 52 [0xeb3ceb1c1b1c5c2c,0xc2c6c6c2c97c39fb,0xe3b0e037cfb3c5c5,0xceb30bc08c7c0b0,0xfb3c3b1cbc0e932b,0x3cfb6c19f19f2c5c]) b0Y b8K b8Q rfl (by decide+kernel)
def b86:=toC16 b2C
theorem b8R:89=b2C.length:=rfl
def b2D:=[0xaa000000aa::Y0,i2::e7::h4::sB,i2::e7::l3::rT,i2::e7::zU,i2::e7::yL,i2::y8::h4::wL,[i2,h4,b6,b0,d2,k4],i2::h4::b0::tS,[i2,l3,b6,c8,d2,l0],i2::l3::b6::tI,[i2,l3,b0,c8,d2,t4],i2::fR::zU,i2::dU::xP,i2::a1B,i2::dG::zU,i2::Y1,i2::b6::b0::dY::oL,i2::b6::iE::tI,i2::a0w,i2::X0,i2::M0,i2::a1C,i2::a1D,[i2,b0,c8,d2,t4,i4],i2::A7,i2::b0::M4,i2::b0::c8::t4::oY,i2::b0::bC::tS,i2::b0::i1::tS,jF::S8,o6::aY::yD,o6::Y1,o6::X0,0xff220000ff22::S8,dA::Y0,dA::l3::xZ,dA::a1E,dA::b6::b0::0xf0f0fffaf0f0fffa::oL,dA::V1,aK::a0x,aK::o4::yD,aK::b6::b0::c8::pZ,aK::a1F,aK::a0w,aK::F1,e7::Y1,e7::X0,s5::h4::sB,s5::U7,s5::yL,aY::a0x,aY::w8::yD,aY::F1,aY::X0,eJ::yD,eJ::a0y,0x202aaaa0202aaaa::Y1,0x300ff000300ff00::Y1,0xf0a0f000f0a0f00::b6::vN,h4::o4::k6::sB,h4::o4::b6::b0::oY,[h4,dE,b6,b0,c9],h4::bN::sB,h4::bN::H9,h4::w8::k6::sB,h4::fU::yK,[h4,k6,b6,b0,d2,k4],h4::s6::yK,h4::H7,h4::s6::H9,h4::b6::iA::qR,h4::b6::b0::wN,h4::b6::b0::wM,h4::b6::b0::vO,h4::b6::b0::vA,[h4,b6,b0,d2,aV],h4::b6::vN,h4::b6::b0::t4::oY,h4::b6::cR::oL,[h4,b0,d2,fD,c9],0xf0f05000f0f0500::b6::b0::vO,kK::b6::b0::vA,cJ::o4::b6::b0::oY,cJ::bN::sB,cJ::s6::yK,cJ::H7,l3::o4::k6::rT,l3::o4::b6::c8::pA,l3::bN::xP,l3::w8::k6::rT,[l3,k6,b6,c8,d2,l0],l3::a1G,[l3,b6,b0,c8,d2,aV],l3::b6::M4,kP::o4::yD,o4::a1B,o4::k6::A7,o4::k6::b0::c8::pA,o4::k6::zQ,o4::k6::yL,o4::dG::xP,o4::s6::rV,o4::s6::zQ,o4::a1H,[o4,b6,b0,c8,c9,fG],o4::Y1,o4::b6::b0::i1::oY,o4::X0,o4::b6::i1::pA,o4::A7,kW::b6::b0::c8::oX,[dE,k6,b6,b0,c8,i4],dE::b6::b0::eW::oV,dE::b6::b0::c8::oX,dE::b6::b0::qS,hN::S8,fR::X0,bN::U7,bN::yL,dU::xP,lA::S8,0x7733550077335500::S8,bP::a01,w8::a1B,w8::k6::yL,w8::Y1,w8::X0,w8::A7,fU::V1,cO::a0w,cO::b0::c8::pZ,[k6,b6,b0,c8,t3,i4],k6::a0w,k6::M0,k6::a1C,k6::b0::c8::vO,k6::a1I,dG::X0,dG::a0z,s6::V1,s6::b0::mL::rK,s6::a1J,a1G,s6::a1I,s6::U7,s6::A7,s6::yL,0xaaaaaa88aaaaaa88::xP,b6::iA::zU,b6::lR::xP,b6::0xaaffaa00aaffaa00::zQ,b6::0xbb33aa00bb33aa00::xP,b6::0xcc88ffaacc88ffaa::xP,b6::b0::eW::tY,b6::b0::0xf0a0ffaaf0a0ffaa::oL,[b6,b0,c8,d2,nE,i4],[b6,b0,c8,d2,0xffaacc88ffaacc88,c9],[b6,b0,c8,d2,0xffcc5544ffcc5544,c9],[b6,b0,c8,d2,c9,0xffff0022ffff0022],[b6,b0,c8,d2,c9,nW],[b6,b0,c8,d2,aV,i4],[b6,b0,c8,0xff22ff00ff22ff00,c9],a1K,b6::b0::c8::t3::oX,[b6,b0,c8,eA,c9],b6::b0::c8::eA::oX,b6::b0::bC::wN,b6::b0::gH::oL,b6::b0::p9::0xfefeaaaafefeaaaa::oL,b6::b0::p9::tS,[b6,b0,p9,d2,0xfffcff00fffcff00,c9],b6::b0::p9::uH,b6::b0::p9::sL,b6::b0::iN::oL,b6::b0::dY::oL,b6::b0::mZ::oL,b6::b0::iO::oL,b6::b0::i1::vO,b6::b0::i1::vA,b6::b0::i1::pL,b6::cR::rW,b6::cR::0xfcfcfffcfcfcfffc::oL,b6::mG::rW,b6::iF::rW,b6::mI::rW,b6::gC::rW,b6::eW::rW,b6::p9::sH,b6::p9::rY,b6::i1::nA::rY,b6::i1::d2::t4::oX,b6::i1::d2::gJ::pA,[b6,i1,d2,nG,c9],[b6,i1,d2,c9,f3,i4],[b6,i1,d2,c9,i4,k4],[b6,i1,d2,c9,fG],b6::i1::uZ,a1C,b0::c8::d2::fD::oX,b0::c8::fD::oY,b0::c8::t3::qH,[b0,i1,d2,fD,c9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8M:LevelN true b0B 5 b2D:=levelStep_fast (nl:=89) (nx:=b86) (decHints b1P 913 [0x1c0eb3eba03dc29f,0xc2cc0f2b2c1c81f0,0xf5cbc1b8c01b5cf6,0xd30b62f52b7c5040,0x2b1b1b02b1b72f50,0xb2b2b6682f2b7c2b,0x3f2bc4f6c5cebf,0x421f0e4fbfd1a0e4,0x4c2f881b888c81ba,0x13f03f41ce3f2c0d,0x70f560f0923cfb0d,0xc6552f59c35d901f,0x3f506d1009270f39,0xb7d2480f20c0b6db,0x61f0c0c5b4f30c35,0x1f0c0c80f7d55668,0x1cf0b0eb00b0b0c5,0x1b1b1e31b31b1e38,0x6655338d05f41f88,0xb70f0b41f53f0b8d,0xfa8331ba90f541f8,0xb0b39b4f3b1b3aa0,0xad81f1b1b7788780,0xe38fbf1d9d839dcc,0xcdc29f1e0d4f4cf1,0x3f3cf1d809d3b0fd,0xf0e039f1dbd3b3b4,0xdcccb0f30383887c,0xe05b6cfdc300ad0,0x8815f8827f880ad3,0xab335581c388ccbd,0xf1e0381e03880cf3,0xb0bcd7000b0bcd83,0x5bddc0fcd73b50f0,0x3f3bdde4fd4f0dd2,0x21fecfd2c220f5b4,0x13f9dae3fddedc2f,0x3b3bd0f477eced0b,0x912f2d405fcd3b1d,0xf51ba2f2dd0f91f0,0xf35b30b32d0ec93,0x2d5b91f4bed4b5b3,0xb770b0bad2f4480f,0x1b30e1b5b3a1fcc8,0xe4fb1f2881b1b1e3,0x1e0d4f0e0f06c1b6,0xbd4fd1f0be0f0b0b,0xb0b3d590e1f8001,0xde1f508a3f911f3d,0x770b0b400f748d03,0xb4f2f740b36b0f3b,0xb1b8c2cf3b770b0,0xb2e1b6b1bedb1f53,0xd2fa21f807fec3d4,0x61ba1fb2fa00fad1,0x1fd0f0b65e2f3b5c,0xb0b44a0f39ff3ff,0xb02f83f3b00fdc3b,0xb0b400f747a43f3,0xd0f0b0bf1fbd3b77,0x43f0b02f0b0b3b0b,0xb7b0e54443ff0f0b,0x1b099023a93f21b1,0xf2f907b4901b0055,0x485775515ba2f904,0xb81b8c887780b4a7,0xf3b770b0b4e2f741,0xb027f3bb2fbc27,0x80b22f1e0b003c0e,0x4f63f842f009b0b8,0x2b32f09b4f8bc1ff,0x30035b9ac3d1ff0f,0x2b62f00580c52f0e,0x582b2b82f72f2b,0xcbf0584b92f4b9b,0xf0580bd3f0b0b00b,0x3f650b5c3f5b65a2,0xb881b1b0b0b525fa,0x3039b880e0b1b0b0,0xb0e501f53cb56603,0x500501f530c52e39,0xf4b5660e0558660b,0xb0e58660b51e0512,0x511f5360f5660034,0xf91f42f58660b500,0x2f51fac995571fb4,0x853fac9c89985583,0x1b0b0522ffb50b39,0x2f32f1e65800cb6d,0x5d3f3e0f02f6b059,0x505ac1e52d0b650b,0xb0b0b335cb50b500,0x20f42f0e0b20f0d4,0xfdac2f013f7d0b66,0xf421f81f073f0c0f,0x383a331b1b01bae3,0x881b881b22af3f1b,0x1b1b330044a37faa,0x31b8800]) b0Y b8L b8R rfl (by decide+kernel)
def b87:=toC16 b2D
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8S:202=b2D.length:=by decide+kernel
def b2E:=[0xaa000000aa::S8,0x222200002222::S8,i2::e7::xP,i2::a4J,i2::Y0,i2::l3::xZ,i2::a3s,i2::l5::xP,i2::a1L,i2::a5Q,i2::a5R,i2::a3C,i2::a26,i2::a3b,i2::a1E,i2::b6::b0::bC::oL,i2::V1,i2::a01,0xeeee0000eeee::S8,a5S,o6::Y0,a8Z,o6::a26,o6::V1,dA::S8,aK::a3C,a5T,0x22002200220022::S8,0x33000000330000::S8,jL::S8,e7::Y0,e7::a3s,e7::a26,e7::V1,a0d,y8::Y0,y8::a5U,y8::a5V,y8::a26,a5W,y8::V1,a5X,aY::a26,h4::o4::yK,h4::l5::yK,h4::w8::yK,h4::k6::yK,h4::b6::b0::tO,h4::b6::b0::tS,h4::b6::b0::uH,h4::b6::H9,cJ::b6::H9,0x2222000022220000::S8,cK::a3b,0x3322332233223322::S8,l3::a5Y,l3::a5Z,l3::a50,l3::k6::xZ,l3::b6::0xbbbbaaaabbbbaaaa::xP,l3::b6::lW::xP,l3::a4K,l3::a51,l3::a4L,a80,l3::a02,l3::b6::yQ,0x3333222233332222::S8,kP::S8,o4::a1L,o4::a26,o4::b6::b0::c8::pA,o4::a0y,o4::V1,dE::k6::yD,dE::yD,l5::a26,l5::V1,fR::a26,bN::xP,bN::V2,0x55ff000055ff0000::S8,a5Z,w8::a1L,w8::a26,w8::V1,a5V,cO::a3C,cO::S8,k6::a52,k6::a53,k6::a3C,k6::a26,k6::a3b,k6::a1E,k6::a1K,k6::V1,k6::a0z,dG::S8,dG::a26,s6::S8,s6::a3b,a1G,s6::V2,b6::iA::xP,a5Q,b6::b0::H8,a54,b6::b0::mG::rK,b6::b0::iF::rK,b6::b0::0xdddd0000dddd0000::rK,b6::b0::mI::rK,b6::b0::gC::rK,b6::b0::0xeeee0000eeee0000::rK,a52,b6::b0::c8::v2::rY,a55,b6::b0::c8::nA::rY,a5R,[b6,b0,c8,d2,0xff22ff22ff22ff22,c9],a4K,[b6,b0,c8,d2,nE,c9],a53,[b6,b0,c8,d2,t4,c9,i4],[b6,b0,c8,d2,gJ,l0,c9],a56,[b6,b0,c8,d2,nG,c9],[b6,b0,c8,d2,c9,0xffff2222ffff2222],a57,b6::b0::c8::vO,b6::a1I,[b6,b0,c8,d2,c9,f3,i4],[b6,b0,c8,d2,c9,i4,k4],[b6,b0,c8,d2,c9,fG],a1K,b6::b0::M4,b6::b0::c8::t4::oY,Y1,b6::b0::i1::tO,b6::b0::i1::tS,b6::b0::i1::uH,b6::b0::i1::sL,a1F,a0w,X0,[b0,c8,d2,fD,c9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8N:LevelN true b0B 6 b2E:=levelStep_fast (nl:=202) (nx:=b87) (decHints b1P 3390 [0x449940645633f44,0x4eb3b0b0b44a4740,0x424720044954050e,0x420e40e247b0e54b,0xc6c3b5ca0e41e124,0xe0a7c1431ba1c3b2,0x3eb72f397b7b9880,0x80081cbc002b2b00,0x66884b4b7c8c2b2b,0x2b17f6bfb1117f2b,0x4b6b3c86b6b82c0d,0x70f2b17ffb82b059,0xb411a11aa01be7f1,0xf411a0e40e18001,0xe89c81b114463fa,0xf6b102b61f57b644,0x2739654142448b0a,0x9653c7d73ffcf474,0xfb6b90f149c14165,0x4122735d2b02bc4f,0xf6db9c2b08c149d1,0xf16116c4f2b66b61,0xd2b6b60f116d6c71,0xb0e42bc4ffb0e6b8,0xd005b40af40e0947,0x2b2b3b2b1b00441,0x952b2b65561b1b2b,0xb0b3cf0df2b51f5,0xb001b5ccc2b2b003,0x6b8d90f6b6b7d001,0x3f242401d2b80f6b,0x1fa73f0cc112bf15,0xe18a9d14bc0110d7,0x7721e0902b064562,0x2f822b05506b1e12,0x8331baa22aa72e20,0x1f7b33ab0034c5b3,0x335b0c4c0e399332,0x55b359650b81e3ab,0x3ad25b3bd6272596,0x3366337af5369b00,0xb0e3bf0df5b3395,0x5bdc5b3cbbd2e39b,0xe4f065561e11b0e3,0xc0f1e124721e090,0x39627783f0e0cddd,0xe291f641147752d8,0x20049f0e90c06cb0,0x1f0ccbedd0f77266,0x770c49fec550ecba,0xce0df474045050e4,0x5741147b0e54484,0x4564480e580e7075,0x4a74a474f7404806,0xb7b9338fcab1e80b,0xbffcab8ebab80097,0x4a41cab300300fcb,0x1f6ca4542cfc0415,0x550b65563372fc0c,0x30031b0b9b0b009b,0xb0bc1f0b0b005c9b,0x3434a4a4fcb1f0b9,0x20e3e1f33a4a41e2,0x2e31e28ebfe0f81e,0x22f00830881e2d1f,0xe841f334c8987b8,0x65474b483837c833,0x1e27a1b31be8f741,0xb22770e80b771,0xb660b58af50b628f,0xb0b1e30b0b1b550,0x41141b30b3880b1b,0x4f26627707902752,0xb570b0bf0f8b0b7f,0xdf1f2ad741f8b3d0,0xe6f085b05741f8b3,0x30907b2e035b5b,0x30e062f800a2f92f,0x8803c3f3e6f0b3f,0xab0907b2e0809f80,0xf385b381e0ab8030,0x937b3ab3005bf8,0x8ab11f033083d3f3,0xb82b800831f88008,0x5f388b2f82f83987,0x31f0880b3f11f002,0x1e3808838abf8ac8,0x97b30d1f3abc2f30,0x4d20f4d0338381e3,0xdcf04d00908ab4d,0x9ab20fbc2e030e,0xf083f08abfd0ab7b,0xb010f010f0040fd6,0xab0037b0091e080a,0xc3ffd2e35da4f02b,0xeb042f52f32f8cac,0x3837b97b901f12f0,0x700e34c0b0b330e8,0xf7ab77e2f700ff3f,0x330e731b30b779d2,0xfe0df742045050e4,0xb4742780e5842244,0x209051e03e190144,0x70e05011850b5247,0x5b01589f17b00b57,0x3ff2f865f65257f,0xcf286b6592b3b541,0x60e1635f655b025b,0x68866b0e8db88118,0x45f881b8f2f35f88,0x76b6958d6f0415db,0x5a4f8b55965525b3,0x274d0f7f19565527,0xcd89504f0dccf115,0xfcb5d36b956b40f0,0x55291e5956513f55,0x5f03f04f66225522,0xe5ec0e56690e53c4,0xe585585fb811e691,0x209051e03e1663d0,0xe0501e1644b6277,0x57741147b04b5a5,0xb62262772090e50,0xf17b50b5771e575f,0xf714f164f412bf99,0x5fa24f0a5f11a706,0xfe9fa95fb3f0f2f8,0xf147f85f9cf151b9,0xf26272234f5b0e5,0x233f5f34ba24f443,0x2ed34fe6f303f4b2,0xfc5f4a95facf2827,0xf375f34f3d5fa4b5,0x9af5060022f3f3c3,0x4af0305b0506600,0x4b0e0a5f31e05b1b,0x5b67f4be5f33f5f3,0x7f0e4a474f4a3d5f,0xb44a4a4348459f48,0x4a4a4de20e877f81,0x80e3a7f33a4a4343,0xbdb25f2e3859f97f,0xaaf506001b01bd,0xb1b0300b01b05066,0x1b1b4b9b001b1e09,0xf016f5160f4db688,0x77a0e0d7f00de109,0x1f6e013f0bc7f0ba,0xe0b33f7a7a7a7a0,0x8b0707012f8b0b77,0x641147a1e7a7d2f7,0xb442212210330655,0x9940145144228331,0x5445611624720044,0x442b3b3b6b844f7f,0xf70e456f4114433f,0x5f44f3b26f114418,0x444f79f25211f3b3,0x360b3f4f25b036f1,0x3005b3536633baf5,0x6f03305b5b1b35af,0x5b330f36f33009b2,0x104906456445b08f,0x3b28fa4472112147,0x4438f47712622f3b,0x4140e64104901221,0x48f74544584de0df,0x44f8f3b3b30fa0e4,0xa0f1db81b87fc9f6,0x4271b01414f42a44,0x45f54f1424fb7f47,0x7f881b9c4b97ff9f,0xc1495fa271b031f0,0x77f46f666b9c1b0a,0x1bdb1185f44f4b4b,0x431f07f88db1b23f,0x484840b4c9f463f4,0xf81b448414f4a42a,0x51b66b1b881b8846,0xb31b551b661b5caf,0xa7f31b0b6af0b1,0x4f0e01b1b0a5f26f,0xe81b1b23f1bdbdb5,0x1be7f1811aa5bfa0,0x145144141a11800,0x122442f0df742049,0x466f47f443b45166,0x9f3f0df31f3b3bdb,0x1f3b58f456d16db6,0x4f74104906456443,0xa4a4a4a412211447,0x76fa4a4b5fa44744,0x47c5f712732f3b3b,0x3b40b468f400f3ba,0x6f4b5fa478f743b4,0xf3b0ba9f50f0ba49,0x55f0ba6f0ba77a50,0xf3b50f50f3ba77a,0xb17ac5f77a7a42f5,0xf73b52f8b0b770e0,0xe786f7e2f78b7750,0x2821e065563e17a1,0xf80e08b9f01b112e,0x5441410e40e28262,0x2005595506b56b2e,0x14a55a7b56116277,0x21e37af3530e2a14,0x3393505cb5cb1e,0x614147b36cb761e2,0xe20330552230b765,0x5577141450b22833,0x77205505877558af,0x9af055e17b526622,0xb581e21e054b2200,0xb16164416167b054,0x8844277208805581,0xe0585a00aaf057e1,0x10e47b0466827721,0xf2233baf350e2a14,0xb0f5812210330530,0x5501b46563e17b35,0x410e4801127721e0,0x5505855caf55441,0xf3bf7b516612772,0xf224bf2a0b1b31be,0x3f2721b38331ba86,0x42575b3faf2202f9,0x5676a70b0b1410e,0x2112a74472f8b907,0x1212570b0b161644,0x74420f8b97907070,0xb141457f7781f78a,0x7070755272570b0,0x62267877a4f8b979,0x65601b180e183e1a,0x7280e0983e08d9f5,0xf74117a874a274f8,0x4133f7406f7a4718,0x76a77a0b0ba0fa71,0x8b97907070a77a56,0x71f12217a7a4482f,0xdd9f274d0955688f,0x7cb5260bf151ecfd,0x8055262681b14147,0x514141e762620e80,0x33030581e2331bf3,0xb16164476681e27b,0xd6fdbf1616554b4,0xa44727294b90904b,0xf356765530b14142,0x215e290b303030a4,0x4af2e164f1e164f,0x92f0e0565665fe9f,0xa113e29e3f3e0a2f,0x33f96f4a456f40e2,0xd3f3565635afa141,0x212122937f303030,0xf0955698f166f0e,0xa8fc7fa6f14166b4,0x4f7267272955d356,0xb6f55171418cf743,0x5070707b57550b55,0x4a4a4a4a47cb7797,0xf45bfa406fa4778f,0xbf6f80b6af1b8a63,0xf6f880bf9f80b770,0x2f0e8f6f8a3f1b77,0xfa7448f74227a78b,0x6760b0bb8f8b0b73,0x720f8b7704f0b227,0x4749da22d0f76466,0xe7fd8b770b70b0b7,0x81e9227474f1e780,0xf1af08f805f6f0df,0x998880f2af867fb1,0xe9daf990899bb7bf,0xf0df89899eaf9980,0x38dc3af899815f88,0x56330e1f39b6bf30,0x531b1b0e36361bf3,0x331b30b0e38831b,0xbb8f0b0b00cc2e03,0xf04d0b88f56060b0,0xb4d1af905005f0d,0x40f0c0f01b9b0b0,0x98f4b9b3e01b09b0,0x40f40f2af56064b,0xb0b00390500df0df,0xa9f0b76fd5f0b06,0x8f0b0b33d7f0b00b,0xd560b6b6f0b560ba,0xf0df0b5d5d3af0b5,0xe0b31b390b50b5e,0xa0e2a221e3a55a33,0xb1e20e3301df331e,0x221f2e31e2591f5c,0xf30bb8f0b395591e,0x7d9b54f9b5538ff5,0xf93035953995939b,0xf0b30b30e69595da,0x95595a1f2db6f50b,0x3f1be5fc1f88f36f,0x5558f1b8d90f98f2,0x5995eaf99595916f,0xf1b95055bbc6f959,0x1f5b6f5faf1bbda8,0x20e06bf000e6f0ff,0x11e284b3bf81e11e,0x4bf221e1c2f2e03e,0x1e10e2]) b0Y b8M b8S rfl (by decide+kernel)
def b88:=toC16 b2E
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8T:146=b2E.length:=by decide+kernel
def b2F:=[i2::S8,a58,e7::S8,a4J,Y0,a5U,a59,a3s,a5Y,l5::S8,a50,k6::S8,b6::b0::eX::rK,a3Q,a51,a3C,a4L,a26,a3b,V1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8O:LevelN true b0B 7 b2F:=levelStep_fast (nl:=146) (nx:=b88) (decHints b1P 1179 [0x1c467ffb6484f3c4,0xf0949980f3b0066b,0xaeb4d7f0d24bb010,0x1f14101014140e12,0x2b0bc1e13c412c46,0xa6b60fa10f06b51f,0x2b07c8c6b6d70f6b,0x9ca5c2b02b10f0a0,0x5f1e2a21210e26ca,0xe2931e2661e233fd,0x21e31ea4c2e2bb01,0xe371f331ea0e2a2,0x1e253fcba0fcb1e2,0x640e290f3e28d2e3,0x10094aa006a1d4aa,0x414aaeb4aab0f40e,0xc4a1421e12210101,0x72c8f00b81ffc012,0xf02032dc0bbd0b27,0xf77272adfc0fcc8,0xf0b67f2fe4f171ab,0x397980360bcc7f5,0xa3adda0b0e24cec7,0xd1b3a6ca8277231b,0xbc0f8277294f30be,0x2cd83894f3233280,0xe9bbde990f22ec72,0x1fc1f2dade0fb1f1,0x8d3dd1f5e9a1f5ce,0x9495000e10e6cd,0xf0f42a1d4e7f4b24,0x16669f4b1c418f4b,0x614141414101061e,0xfa99099bf0a090be,0x622a21210e2ddaf1,0xe228f3e200e230e2,0xe2a221e31e6e5f0,0xe21e6262e23e61ea,0x1b3ff0f51e292e31,0xd8f56ac6f3f05f15,0x25f25050e9595bb0,0x9954e62c3fcc579f,0xa3f893fdc01f15f5,0x2f6684e687c8c12f,0x8f595950e6ac3e62,0x3e1853f11f89858d,0x100e100e160e106f,0xe134f0e138f0e121,0xe092f001e152f12b,0x4b62f4b0e272f220,0x82f222d2e01e293f,0xe160e177f3e10e2,0xf1120e1a0e100e10,0xfd00bc7e1a6e184,0xf6e084bb2f81ea0e,0xe287f0e2a221eaa1,0xe20e100e230e260,0x10141437f0e248f,0xa141d2f4110e20e1,0xf30f1e2303e2f30,0xf303301e215f30f0,0x35f6410f3c41e2b1,0x9498006dbf0f4a7f,0x99ff7f85f45f2400,0x40e1a2f2d3fab0f4,0x2f141d2f41010141,0x4f1b0113c424f115,0xf8adb55fa84f01b1,0xa01b0a3f8db75f65,0x8a04fac1f80884f0,0x101be61602fe1611,0x7f0e1a0e120e100e,0x35ea96e0117d0e19,0x83f2a278f210e21e,0xe366f331ea1e212,0xfb7f83e26236f0e2,0xf2e33e20230e28e8,0x1e216f2294f2e2d1,0x76f00161f8e127e1,0x2e161a2764f720e0,0x201f0b44f0b02f,0xf2e09102e1bb1012,0x9f17a256f721a1e0,0x39a31e61163f0e18,0x13f03f72f2764f72,0x6a60fa55f1a1d717,0xe2662621e696f90e,0x39703233222f2e62,0x720e699398bf3950,0xd73f23f708f26f72,0xe124f0e1a9e1cc79,0x6f4b1ea0e068f004,0xe032f2e16112f4b4,0xa9102e1bb101e1f6,0x1e6110f1a2e1211e,0xf62fbd44f00f5995,0xb2f6d70f46f75f65,0x6121f1c51595fa5f,0x5ac66acbe6a6f90e,0xc6f059959c6f5959,0x54fb7f0e950595bb,0x2523f52c7fc0fa0f,0xaf1fa0b0e6d0f91f,0xf82f2756f7234ca3,0xf57f47fb5fa9ca04,0x3c2fe3f1aeb717c5,0xb27724c30b86f4c,0x723f760b11f0b54f,0x34c4c3233242f0b6,0x8b0397bb4c033d4c,0x7ec72216f229f4f9,0x2f1e91e60e2ec94f,0x68f14f92f81f76fe,0x2e696f66966fd51f,0xf1e958f2e90e6a6f,0xed71f86f66]) b0Y b8N b8T rfl (by decide+kernel)
def b89:=toC16 b2F
theorem b8U:20=b2F.length:=rfl
def b8J:=[S8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8P:LevelN true b0B 8 b8J:=levelStep_fast (nl:=20) (nx:=b89) (decHints b1P 44 [0xd0dbb99bb67c70f6,0x6fbeb51f60f3c2c6,0x68c680f6bb9690f9,0xbbbb9bb9bbbc661f,0x6c1c7d9c5c9bb9]) b0Y b8O b8U rfl (by decide+kernel)
theorem c3Z:LowN true b0E b0B 9:=lowSearch b0F b8P (by decide+kernel)
def b0D:=255485270668585600
def b0I:=[0,1,2,3,4]
def b6X:L N3:=[(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
theorem b0K:baseOK b0D b0I b6X=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9o:SliceProp true b0I b0D (12297829382473034410,7,[1,2,3,4],false):=mkSlice (w:=1) b0K b0P b4c (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9p:SliceProp true b0I b0D (1085102592571150095,6,[0,4,3,1],false):=mkSlice (w:=0) b0K b1x b6f (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9q:SliceProp true b0I b0D (14757395258967641292,5,[0,2,3,4],false):=mkSlice (w:=2) b0K b19 b6K (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9r:SliceProp true b0I b0D (71777214294589695,5,[0,1,4,2],false):=mkSlice (w:=0) b0K b05 b2V (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9s:SliceProp true b0I b0D (3689348814741910323,4,[0,3,4,2],false):=mkSlice (w:=0) b0K b20 c3E (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9t:SliceProp true b0I b0D (17361641481138401520,4,[0,1,3,4],false):=mkSlice (w:=4) b0K b2R b4A (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9u:SliceProp true b0I b0D (18374966859414961920,4,[0,1,2,4],false):=mkSlice (w:=8) b0K b1a b2a (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9v:SliceProp true b0I b0D (18446462603027742720,4,[3,2,1,0],true):=mkSlice (w:=16) b0K b1o b2T (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9w:SliceProp true b0I b0D (9838263505978427528,4,[2,3,4],false):=mkSlice (w:=3) b0K b1Z b3A (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9x:SliceProp true b0I b0D (868082074056920076,4,[0,3,4],false):=mkSlice (w:=2) b0K b3J b6c (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5X:SliceProp true b0I b0D (2459565876494606882,3,[3,4,2],false):=mkSlice (w:=1) b0K b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5Y:SliceProp true b0I b0D (11574427654092267680,3,[1,3,4],false):=mkSlice (w:=5) b0K b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5Z:SliceProp true b0I b0D (47851476196393130,3,[1,4,2],false):=mkSlice (w:=1) b0K b0O b0R (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b50:SliceProp true b0I b0D (3674993371882992384,3,[0,4,2],false):=mkSlice (w:=8) b0K b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b51:SliceProp true b0I b0D (1080880403494997760,3,[0,4,1],false):=mkSlice (w:=8) b0K b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b52:SliceProp true b0I b0D (12297641735351828480,3,[3,2,1],true):=mkSlice (w:=17) b0K b0O b0R (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b53:SliceProp true b0I b0D (71776119077928960,3,[2,1,0],true):=mkSlice (w:=16) b0K b0H b0J (by decide+kernel)
def b4l:L SliceD:=[(12297829382473034410,7,[1,2,3,4],false),(1085102592571150095,6,[0,4,3,1],false),(14757395258967641292,5,[0,2,3,4],false),(71777214294589695,5,[0,1,4,2],false),(3689348814741910323,4,[0,3,4,2],false),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(18446462603027742720,4,[3,2,1,0],true),(9838263505978427528,4,[2,3,4],false),(868082074056920076,4,[0,3,4],false),(2459565876494606882,3,[3,4,2],false),(11574427654092267680,3,[1,3,4],false),(47851476196393130,3,[1,4,2],false),(3674993371882992384,3,[0,4,2],false),(1080880403494997760,3,[0,4,1],false),(12297641735351828480,3,[3,2,1],true),(71776119077928960,3,[2,1,0],true)]
set_option maxHeartbeats 0 in
theorem b5W:∀ s∈b4l,SliceProp true b0I b0D s:=fun s h=>by unfold b4l at h;rcases mc.mp h with rfl|h;exact b9o;rcases mc.mp h with rfl|h;exact b9p;rcases mc.mp h with rfl|h;exact b9q;rcases mc.mp h with rfl|h;exact b9r;rcases mc.mp h with rfl|h;exact b9s;rcases mc.mp h with rfl|h;exact b9t;rcases mc.mp h with rfl|h;exact b9u;rcases mc.mp h with rfl|h;exact b9v;rcases mc.mp h with rfl|h;exact b9w;rcases mc.mp h with rfl|h;exact b9x;rcases mc.mp h with rfl|h;exact b5X;rcases mc.mp h with rfl|h;exact b5Y;rcases mc.mp h with rfl|h;exact b5Z;rcases mc.mp h with rfl|h;exact b50;rcases mc.mp h with rfl|h;exact b51;rcases mc.mp h with rfl|h;exact b52;rcases mc.mp h with rfl|h;exact b53;cases h
def c30:List (Nat×L N3):=[(2,[]),(3,[]),(4,[]),(1,[]),(5,[]),(8,[]),(9,[]),(6,[]),(7,[]),(0,[]),(10,[]),(11,[]),(16,[]),(13,[]),(15,[]),(14,[]),(3,[(2,2,3)]),(1,[(0,1,3)]),(1,[(3,1,2)]),(1,[(0,1,2)]),(12,[]),(0,[(3,2,3)]),(0,[(0,0,3)]),(0,[(3,1,3)]),(0,[(2,0,2)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(1,1,3)]),(0,[(2,0,3)]),(0,[(0,0,3),(1,4,1)]),(0,[(2,0,2),(3,4,3)]),(0,[(2,0,1)]),(0,[(2,2,3)]),(1,[(0,2,1),(2,0,4)]),(0,[(1,1,2)]),(0,[(0,0,2)]),(0,[(3,1,2)]),(0,[(0,0,2),(3,4,3)]),(0,[(1,1,2),(0,4,3)]),(0,[(2,2,3),(1,4,1)]),(0,[(2,2,3),(2,0,2)]),(0,[(2,2,3),(3,4,0)]),(0,[(0,0,2),(1,4,1)]),(0,[(0,2,3),(3,1,3)]),(0,[(1,1,3),(0,2,3)]),(0,[(1,2,3),(0,0,2)]),(3,[(0,0,1)]),(8,[(1,0,2)]),(0,[(0,0,3),(1,4,2)]),(0,[(1,1,3),(0,0,4)]),(0,[(1,2,3),(2,0,2)]),(0,[(2,2,3),(3,1,3)]),(0,[(3,1,3),(1,4,2)]),(1,[(2,2,1),(3,4,3)]),(0,[(2,0,2),(3,4,3),(1,2,3)]),(0,[(1,1,3),(3,2,4)]),(0,[(2,0,3),(1,4,2)]),(0,[(3,1,2),(3,4,3)])]
def b3d:Tabs:=(c30.map (mkCut true b4l),[],[[]],[7,9,11,13,15,16,17,19,23,24,25],[0,1,3,5,6,8,10,12,18,21,22,26,27,29,31])
theorem c1O:TabsP true b0I b0D b3d:=mkTabsP (cutsGood b5W (by decide+kernel)) (by decide+kernel)
def c1M:=[128,512,2048,8192,32768,65536,131072,524288,8388608,16777216,33554432]
def c1N:=[1,2,8,32,64,256,1024,4096,262144,2097152,4194304,67108864,134217728,536870912,2147483648]
def b9a:=toC16 b3d.cuts
def b9b:=toC16 (b3d.kws.map mkKwM)
theorem b0Z:DagCfg true b0I b0D b6X b3d 58 58 32767 11 15 32768 (ofL [35185445863425,35185445863425,1073774593]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) c1M c1N b9a b9b:=mkDagCfg b0K c1O (by decide+kernel)
def b1Q:L LN:=[[0,1,2,5,4,3,6,7,10,8,12,11,13,14,16,15],[17,9,19,18,21,22,23,59,62,24,20,26,58,60,25,27],[28,29,30,61,31,33,66,67,68,69,71,95,32,34,63,70],[80,82,84,35,64,65,72,74,78,81,86,89,91,92,94,141],[155,36,37,38,39,40,41,73,75,76,77,83,87,88,93,101],[106,111,42,43,44,45,79,85,90,96,98,99,100,103,104,105],[107,109,113,114,115,129,130,132,151,152,153,157,46,47,48,49],[50,51,52,53,54,97,108,110,116,117,120,121,122,124,125,126],[128,133,137,138,139,142,145,146,147,150,154,158,167,102,112,118],[119,123,127,131,134,135,136,140,143,144,148,149,156,172,173,55],[56,57,159,160,161,162,163,164,165,166,168,169,170,171,174]]
def b2G:=[[aL,b0,c8,cF],[s5,h4,lY,d2]]
theorem b9d:LevelN true b0D 3 b2G:=levelStep_fast (nl:=0) (nx:=[]) (decHints b1Q 0 []) b0Z (LevelN_nil true b0D 2) rfl rfl (by decide+kernel)
def b9y:=toC16 b2G
theorem b9j:2=b2G.length:=rfl
def b2H:=[0xaa000000aa00::M8,o6::M8,[o6,p3,aC,h4,b6],[o6,p3,b6,y0,c9],[o6,p3,b6,i1,e2],jJ::s5::h4::qR,0x8800aa008800aa::M8,0x88aa880088aa88::p3::rV,aL::h4::rT,aL::xP,aL::F6,[aL,b0,c8,aU,k4],aL::F4,aL::zQ,0xa8aaaa00a8aaaa::xP,jN::s5::rV,s5::aC::h4::qR,[s5,h4,b0,c8,dZ],[s5,l3,b0,c8,k4],s5::lY::rK,[s5,b0,c8,dZ,c9],s5::F4,[s5,b0,c8,iR,c9],s5::F7,s5::b0::i1::pW,s5::0xcccecececccecece::rK,p3::b6::mE::oV,[jR,b6,b0,c8,aU],jR::yD,0x3030c0c03030c0c::fO::b6::oL,fO::b6::sY,0x8088aaaa8088aaaa::xP,bP::I1,bP::D7,cO::sY,b6::b0::0xcfcfccc0cfcfccc0::oL,b6::b0::cS::qD,b6::b0::0xfcfc000cfcfc000c::oL,b6::0xfc30f030fc30f030::sY]
theorem b9e:LevelN true b0D 4 b2H:=levelStep_fast (nl:=2) (nx:=b9y) (decHints b1Q 6 [0x823fcbcb61c]) b0Z b9d b9j rfl (by decide+kernel)
def b9z:=toC16 b2H
theorem b9k:39=b2H.length:=rfl
def b2I:=[o6::jO::yD,o6::p3::aC::b6::oV,o6::p3::h4::sT,o6::p3::l3::b6::oV,o6::p3::b6::x8::oV,[o6,p3,b6,b0,c8,e2],o6::p3::b6::c8::qS,o6::jT::yD,o6::aC::h4::wL,o6::a1N,[o6,b6,b0,c8,aU,c9],o6::a1H,o6::a1O,o6::b6::b0::i1::pW,fJ::V1,jJ::a0d,0x22222200222222::a0d,0x88888800888888::a0d,aL::p3::xP,aL::a03,aL::xP,jL::a0d,s5::aC::xP,s5::h4::rT,s5::h4::xP,s5::l3::xP,s5::a0A,s5::a04,s5::F6,s5::zQ,p3::0xccffcc00ccffcc::yD,p3::aC::h4::b6::oL,p3::kJ::yK,p3::l3::b6::tJ,p3::b6::c8::sK,p3::b6::M9,p3::b6::sY,p3::b6::i1::sU,gY::a0x,gY::b6::C1,0xfcfcfc00fcfcfc::S8,y8::a1N,eJ::yD,[aC,h4,b6,b0,v2,d2],0xccc00cc0ccc00cc::h4::yV,h4::b6::gB::sB,h4::a1P,h4::b6::cP::sB,h4::b6::cP::oL,[h4,b6,b0,c8,v2,dZ],[h4,b6,b0,c8,d2,aU],[h4,b6,b0,c8,d2,iV],kJ::yK,0xfcf00cc0fcf00cc::S8,0x3030333030303330::a1Q,l3::a1P,[l3,b6,b0,c8,v2,k4],l3::a1Q,fO::a1R,fO::yV,0x333f0000333f0000::S8,0x3f3300003f330000::S8,bP::Y8,bP::V2,cO::I3,lP::xP,b6::0xc0c0ccc0c0c0ccc0::D7,b6::x8::D7,b6::x8::y0::rY,b6::dJ::c8::0xfcfcf0fcfcfcf0fc::oL,b6::dJ::C1,b6::cP::sY,b6::cP::rW,b6::0xccccccc0ccccccc0::rK,b6::b0::mE::rK,b6::b0::0xcf0fcc00cf0fcc00::rK,b6::b0::c8::mX::oL,b6::b0::c8::iN::oL,b6::b0::c8::iO::oL,[b6,b0,c8,v2,dZ,c9],b6::b0::c8::v2::qD,[b6,b0,c8,v2,iR,c9],[b6,b0,c8,d2,0xff030000ff030000,c9],a4M,[b6,b0,c8,d2,aU,e2],[b6,b0,c8,d2,0xff33f030ff33f030,c9],[b6,b0,c8,d2,0xfff30000fff30000,c9],b6::b0::c8::aU::qD,b6::b0::c8::aU::oY,[b6,b0,c8,aU,k4],b6::b0::0xf0fcf0f0f0fcf0f0::oL,b6::b0::0xfc00f000fc00f000::sY,b6::b0::mX::iM::oL,b6::b0::p9::sY,b6::b0::p9::uI,b6::b0::p9::sU,b6::b0::y0::tO,a1O,b6::b0::0xfcfcfcf0fcfcfcf0::oL,b6::b0::i1::v2::pW,b6::y0::sH]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9f:LevelN true b0D 5 b2I:=levelStep_fast (nl:=39) (nx:=b9z) (decHints b1Q 298 [0xbdb8c7d1b2c2c6fd,0x70610fd1f02c640d,0x58c6426630f1b0cb,0x313f3df0f01f0ddb,0xfcbcdc9d1ceccb4d,0xa81f3b3daccd2bcb,0xdd3b3bcdac3bd0fa,0xede0f1b1fcc83ba1,0xaac6d91fa6d15dac,0xad11e0faac0fa3ba,0x262e1f282627d2c0,0xba2b1db228c1b882,0x5b0b446531fcd2b2,0xc27d0f9a90e0b644,0x1bd1f84191e0b45b,0xf6130f10f0be0f71,0xf301e311f6621,0xb006620f61b33cc3,0x21f8b4491b470b40,0x45b21b428848825b,0x4845b21b42884882,0x21e10547d0492278,0xc30bd3fd5db1f3dd,0xbfdfc74d302dc70c,0xc1f793fec93f93f4,0x6ed865b5b2678487,0x8488226428848622,0x23f1b23f6d21b428,0x2265b6620f6]) b0Z b9e b9k rfl (by decide+kernel)
def b9A:=toC16 b2I
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9l:101=b2I.length:=by decide+kernel
def b2J:=[0xcc000000cc::S8,0xc0c00000c0c::S8,dS::a3R,dS::a0x,dS::a1R,dS::a6a,0xfcfc0000fcfc::S8,o6::p3::yD,a5S,o6::a6b,o6::h4::xZ,o6::a3R,a8Z,o6::a4g,o6::a4N,o6::b6::F6,a5T,fJ::a4O,a6c,0xc000c000c000c::S8,0xf0000000f0000::S8,a0d,jO::S8,p3::aC::yV,p3::a3R,p3::a0x,p3::a1R,p3::a4M,p3::a6d,p3::a3S,p3::a0y,p3::b6::C1,gY::S8,jT::S8,y8::a3R,y8::a3s,y8::a4N,a5W,a5X,a6e,0xc0c00000c0c0000::S8,aC::Y0,aC::a3Q,eM::a4g,h4::a6f,h4::a6g,h4::a4g,h4::b6::b0::0xf000ff00f000ff00::rK,[h4,b6,b0,c8,v2,d2],h4::a3Q,h4::a6h,h4::a3b,h4::b6::N1,h4::b6::N2,0xf0f0c0c0f0f0c0c::yK,a6i,0x3030f0f03030f0f0::b6::x8::sB,l3::a3Q,a80,kO::yV,kO::b6::zV,0x33ff000033ff0000::S8,a1N,cO::xP,a6f,b6::0xc0ccc0ccc0ccc0cc::xP,b6::eV::zQ,b6::0xcc00cccccc00cccc::xP,b6::lW::rV,b6::gB::xP,b6::x8::b0::M9,b6::x8::Y8,b6::x8::Y2,b6::x8::F7,b6::x8::yZ,b6::x8::yQ,b6::dJ::xP,a1P,b6::cP::xP,b6::cP::Y2,b6::cP::rK,b6::cP::zV,b6::0xcccccc00cccccc00::xP,a54,a6a,b6::b0::c8::uP,b6::b0::c8::0xf0fcf0fcf0fcf0fc::oL,b6::b0::c8::0xf0ff0000f0ff0000::oL,b6::b0::c8::0xf0fff0f0f0fff0f0::oL,b6::b0::c8::iM::oL,b6::b0::c8::sK,b6::b0::M9,b6::b0::c8::i1::tO,b6::b0::c8::i1::sL,b6::b0::c8::v2::pW,a55,[b6,b0,c8,d2,0xff00ffccff00ffcc,c9],a6h,a4M,a4K,a56,[b6,b0,c8,d2,iR,c9],[b6,b0,c8,d2,nH,e3,c9],[b6,b0,c8,d2,nH,c9],[b6,b0,c8,d2,0xfff0f0f0fff0f0f0,c9],a6d,[b6,b0,c8,d2,c9,0xffff0f00ffff0f00],a57,[b6,b0,c8,d2,c9,0xffffcc00ffffcc00],a6j,a1H,a1Q,b6::b0::iM::oL,a1O,b6::b0::i1::uI,b6::b0::i1::sU,a1F]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9g:LevelN true b0D 6 b2J:=levelStep_fast (nl:=101) (nx:=b9A) (decHints b1Q 2499 [0xe892725240e28232,0x71425b2282329270,0x9456462288466212,0xe324e09a6633e3f0,0x21e8002a620e0823,0x52451e01e3522002,0x1f144001e3001771,0xa0f71e10e01a0f12,0xda0fa0fdc1c11a0f,0x12fa12c3d8cdbcb9,0xb11a1ca2b72e12b1,0xbbccb542021612b2,0xb3b53b3b63f3b4b4,0x63f8b77993b3b553,0xb3b2c3bbc8b63f3b,0xf01b3b95432f64b3,0xf8c1eccc2b692f72,0xb1c18b4d634f20c2,0xc9da5f0015454f0d,0x5a95995992b9ad1f,0xa8bfc2ba2b2b5597,0xe01e3977993b993d,0x1e30012715445092,0xe47b5177660e0900,0x90e19520022b3390,0xbd2ba2b2b4415515,0x40e282327794498b,0x46227846e5f29262,0x7b470e420020b434,0xbcdfbd0f0e70b40b,0x13c1e1fbc0ffbacf,0xac5dc1facfbaab1f,0xaac1e101faa7d1e1,0x20e111f11ed6dafd,0x725522f5f41e2823,0x121211c770e840f2,0x66212211e050e282,0x261f2cb1b00f60e8,0xf1702b3f62f454,0x600990066330a2c,0x828c10f3e320111e,0x1e82292006212121,0xb0012212230f31f2,0x710201e0f3229db1,0x4107d1f601240f22,0xd020dd5f242a4f95,0xd4fc4f0e71153f73,0x4b753f53f4b07007,0x23311700710f1b1b,0x61b021e30e04b525,0x2329d4b020f0160d,0xf00210015242118,0xbe1f2112a3f81884,0x970012411e01e311,0x14ad744001e3c5f7,0x9ba00210173b5415,0x1a7a7a007541702f,0x1e01e31170e2b01e,0xa001e31291005445,0x414412002a337970,0xb7a46f4b170e5714,0x2823290e7aa441b1,0x466262127150f40e,0x6556404040264288,0xb5540040b0e4644,0x61bc41f00f61e0b6,0x214b141f205d312,0xb1464f1445420542,0x5b542020023b5411,0xa3b43b55425f6417,0x7b3b7752f5753b5a,0x3bed3b81f3b3b81f,0x2e3b53b541f7b81f,0xba546d0b174f1451,0x48b3b552f5441443,0x14411441460b43b5,0x422f0b0b40e0b551,0x5460b490e43b3b55,0xf442f40b90e0b01e,0x33433455a49a4451,0xe31e0646464641e0,0x20b434a99a5e09,0xb40b51151471442,0x6864b4b947441b0b,0xe2886228826250f2,0xfb226226621b21b0,0x1f3184f1040f0f3f,0xf1704f2b82fe1f00,0x433de082f9010fc2,0xa99a46464646be34,0x40b90e0b465b4646,0xf46a44a9a1e46434,0x1a054452002a3370,0x70f170f70f11000e,0x31e011a12211a70f,0xcc04ff3f5e69e0be,0x5e061e0be31e002f,0x13f713f5e61e014f,0x10240220e8628327,0x6283262245002127,0x2921001024011818,0xa1ea1f162112455f,0x28321100a1a0e171,0x102705240e21e8,0x31e0131e10ea2271,0x321e65e08e12e07e,0x20e120220e862628,0x6224245f29202500,0x25b2562222f6622,0x194f02017bf4f7d3,0xe822882025b65420,0xb2621b21b2560e22,0x4f02e32244f221b5,0xe0a116605f61b001,0x644f02e39002060,0xa0e05b06e3f0d3f0,0x1181882882283202,0x54f2029010015242,0x88272f2921e183f2,0x18b0fb0f8b0fb0f2,0x275f28992b1b0f1e,0xf1e172f2921e183f,0x6228321e132f9983,0x2250f420220e8626,0x2b2f422025012710,0x42f6626262625b62,0x288242f6245b4054,0x1b843fa643f445b6,0x62a2f428992b843f,0x646466292a21b25b,0xb40ba99a51f4645b,0x40465b48440b90e0,0x246a44a9a51f1e49,0x2216f41e22e82283,0x9274b20110027055,0x54450012e0313e32,0xb3440b4611001e1,0x416464220200e20b,0x440b0b440b500517,0xe102028b448b0b13,0xb4659451e14948b3,0x220101220b0b3440,0xf4b4944b10016464,0x4502024b13a34b66,0x440b40b5e1441145,0x70e402024b40b0b3,0x6446aa155117414a,0x20262420b13440b,0x9495f011046465e1,0x20f4e0605e3034,0x46e2f26550fd2f45,0x4660b00177146f2f,0x624420b0b3440b64,0x231f640205b425b4,0x5501741464646462,0x103f54a3f0c1f30,0x70b5f71544b0f1f,0x1fafda91faa91f7b,0xa99a3b55aa7b03f9,0xb11f12b112b2b77a,0x12f917182f91b192,0xe2373a7a56f4b11,0x197224545a7aa020,0x373f773f73f4b100,0xe414144020271b37,0x7c5171550e774f70,0x7c3ddf0f7c37c32e,0xfa4f45452201017c,0xc4f70dc10b4f01b3,0xe65e07e3227dcd4f,0xf7ec784f0045451,0x6645453e05e32114,0x33f33f4b00772171,0x5450200e237333f7,0x494150110794f224,0x202380f31e80f7b4,0xb447751514415150,0x2027b43440b0b140,0xb4557b1e147b1e10,0x923932b92b2ba2b2,0x59562f9901019192,0xb22010177c3f9454,0x402023932b2b12b2,0xe02e31335e145454,0xb12b2b003e145455,0x50200e23932b92b2,0xb40b0e101011454,0x21b43434465f40b7,0xe70e490402085f4,0xf5e69e0de31e0494,0xb90f0b90f7ec7b4,0xf1e10b90f4490f0b,0x5f4424f0b992b190,0xb1e192f9934f1e13,0x71f0b26621e14948,0x71f171f1e1871f44,0xe162623e162428a8,0xc666c21e14a4e4f1,0x86c6c86c446c0b26,0x4a2f286c86c86c1b,0x62630f205f625b62,0xf464d2f41b406f62,0xb40b60b1b4d1bf4,0x141442421b65540e,0xbbd4554e2f12114,0x420d65542e0b40b6,0x250f1e4f2f442b2f,0xe33e0551b4fc03f4,0x61e1be01e3131e13,0x1e11e]) b0Z b9f b9l rfl (by decide+kernel)
def b9B:=toC16 b2J
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9m:117=b2J.length:=by decide+kernel
def b2K:=[dS::S8,a58,p3::S8,a4J,a6b,eM::S8,a3R,a59,a3s,a6g,a4g,a4N,a3Q,a3C,a4O,a26,a3S,a3b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9h:LevelN true b0D 7 b2K:=levelStep_fast (nl:=117) (nx:=b9B) (decHints b1Q 1164 [0x2abdb25c832335c2,0x4fa1256cb2a4f3d5,0x5c620020e01a1c2f,0xb35c1b35ca35c5c3,0xdb2020202023932,0x9a2c696a61b68c1e,0xf01e11d0e130e1a9,0xf1e1a5f95f110137,0xd0c2e1551e107fd5,0xd1d2b1d8b2b1d2b1,0xb2b992b11d1e12b1,0x9fc1ad1e18bccbd8,0xcec9c0f98b1e14d9,0xeb83233eb2bc3e1d,0x56f0f2e5f4b520e1,0x1f1c2b6ffd5d20e0,0xebeb3eb6200216fc,0x23eb3eb1eb73eb13,0xd211e0110ed200f0,0x611f6167101f0207,0x3a9b77ad121f716d,0x34fa070a5d79ba37,0xc0d75add7c4fa57,0xe9b4b1b9b9b1b0e1,0xbaa9b19b779b14b1,0x1b17714b1b30f1b9,0x20faa4b177131faa,0x32339c2bc110d711,0xf0f266120e055266,0x9c266cb266f1f216,0xb39c9c59c1e52600,0x51e05239c39c39c1,0x2f6e502020ed2602,0xe130e11bcc1b12f0,0x1165f10100e160f0,0x60fb4f0e1c6f3e15,0xf1e1560f1e50b66,0x1e11e50ba0b60f16,0xe11e5152e16a641f,0x1f4bb0b3430bbb41,0x561f514f25f0406f,0x5142fdd450fb3f14,0xbb5bb1e50b66bb0e,0xbbbbb0bbbbb0bbb,0x22f502f1e50bbbbb,0xc3f5562c632f66d6,0xf51f52f0e561f3e5,0xe030e020fdcec62,0xf0e010050e063e03,0xe13e31e040f0e0d6,0x1e11e017e01e3131,0x31e06b31e01e11e6,0x3f1e050e063e0f3f,0xab0044f11e0f6f0,0x1f5e06000fe31e03,0xdd3f92f5e68c4e00,0x2118d130e131f4,0x18d1e138d8d38d62,0xfd4f1e1eb113a38d,0xe6f0e10e0551e117,0xe10e020255f0e1,0x1122f6a61e102020,0x32ab833ab20e124f,0xabab3ab62ab00ab2,0xab3ab3ab1b3abab3,0x6f85f54f525cdb23,0x125582f6f1f227f0,0xb20e011b5d276f1b,0xe07d2c2f025b0205,0x41f61b600db264f0,0xbfc1ba2f32f6b2f6,0x2e030531e51e0301,0x53e000f8e05008e3,0xe536f2e526f550,0xe0f5f0e010f0e01,0xc30fbdd2fe4f009d,0xc3cfb3c7bfb3cfb3,0x1f13c16b130e17b3,0xf7bfbaa3c13c3e1b,0x1d1f100e17b12fe4,0xf0e192faaa2f1e10,0x2fae2fa7b3e151a6,0xe1f2f119b2e151f5,0xf03011e313e31e01,0x61e01e36b032e004,0x6611e0c2f5e010e0,0x1710eb02e62e0501,0x661b00cd0e005f07,0x12d772d152d1e50b,0xb2d30b2d4342d0b,0x17610e526f550b2d,0x61b06f0f40475f1b,0x3f2e52e15515161b,0xf496f86f71710e5c,0xe31e0dd4e0fd0f15,0x64f7e032e03000f,0x5f062e050505e64e,0x5c0e1f2e010a99a3,0x4ca54c1e50b664c0,0x4c994c2b0b4c4c0b,0x5530b4c4344c0b0b,0x6b2f611f6a0e536f,0x484f94fb5f74f69,0x1f7e5e3f45f06cb4,0xac0f99e2fa61f556,0xb0e5a3fa1415f41a,0xc0c2b0c4b1b0c2b1,0xb992b10c770c12b0,0xf1b32b0c7370c2b2,0x121f7724f14b1bd2,0xc707c5f1bd3f991b,0xb62f994b177101b1,0xf1172f4b5715f754,0xe10d9b70d711f2]) b0Z b9g b9m rfl (by decide+kernel)
def b9C:=toC16 b2K
theorem b9n:18=b2K.length:=rfl
def b9c:=[S8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9i:LevelN true b0D 8 b9c:=levelStep_fast (nl:=18) (nx:=b9C) (decHints b1Q 32 [0xc57e6b51e6b51e6b,0xfdcad2cfccc5dbe,0xd5cd53d5bd5bc1cc,0x8ccbd0f4d9]) b0Z b9h b9n rfl (by decide+kernel)
theorem c31:LowN true b0I b0D 9:=lowSearch b0K b9i (by decide+kernel)
def b1h:=2964867464726664
def b1R:=[0,1,2,3,4]
def b6Y:L N3:=[(0,2,3),(1,1,3),(2,17,21),(3,17,25),(4,1,17)]
theorem b3e:baseOK b1h b1R b6Y=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9I:SliceProp true b1R b1h (12297829382473034410,4,[1,2,3,4],false):=mkSlice (w:=1) b3e b1a b2a (by decide+kernel)
def b4m:L SliceD:=[(12297829382473034410,4,[1,2,3,4],false)]
theorem b54:∀ s∈b4m,SliceProp true b1R b1h s:=fun s h=>by unfold b4m at h;rcases mc.mp h with rfl|h;exact b9I;cases h
def c32:List (Nat×L N3):=[(0,[])]
def b3f:Tabs:=(c32.map (mkCut true b4m),[],[[]],[3,7,11,15,17,19],[0,1,2,4,5,6,8,9,10,12,13,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
theorem c1R:TabsP true b1R b1h b3f:=mkTabsP (cutsGood b54 (by decide+kernel)) (by decide+kernel)
def c1P:=[8,128,2048,32768,131072,524288]
def c1Q:=[1,2,4,16,32,64,256,512,1024,4096,8192,16384,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def b9D:=toC16 b3f.cuts
def b9E:=toC16 (b3f.kws.map mkKwM)
theorem b9F:DagCfg true b1R b1h b6Y b3f 1 1 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) c1P c1Q b9D b9E:=mkDagCfg b3e c1R (by decide+kernel)
def c34:L LN:=[[0]]
def b9G:=[S8]
theorem b9H:LevelN true b1h 4 b9G:=levelStep_fast (nl:=0) (nx:=[]) (decHints c34 1 [0]) b9F (LevelN_nil true b1h 3) rfl rfl (by decide+kernel)
theorem c33:LowN true b1R b1h 5:=lowSearch b3e b9H (by decide+kernel)
def b0L:=4117172830773388
def b0N:=[0,1,2,3,4]
def b6Z:L N3:=[(0,6,7),(1,0,2),(2,2,6),(3,2,10),(4,1,17)]
theorem b0W:baseOK b0L b0N b6Z=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9V:SliceProp true b0N b0L (12297829382473034410,6,[1,2,3,4],false):=mkSlice (w:=1) b0W b1L b4g (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9W:SliceProp true b0N b0L (3689348814741910323,6,[0,2,3,4],false):=mkSlice (w:=0) b0W b2c b6U (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9X:SliceProp true b0N b0L (71777214294589695,5,[1,0,4,2],false):=mkSlice (w:=0) b0W b2b b6P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9Y:SliceProp true b0N b0L (281470681808895,5,[0,2,1,3],false):=mkSlice (w:=0) b0W b05 b2V (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9Z:SliceProp true b0N b0L (2459565876494606882,5,[2,3,4],false):=mkSlice (w:=1) b0W b1v b2P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b90:SliceProp true b0N b0L (14757395258967641292,4,[4,3,2,0],true):=mkSlice (w:=2) b0W b1o b2T (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b91:SliceProp true b0N b0L (225176545447116,3,[3,2,0],true):=mkSlice (w:=2) b0W b0H b0J (by decide+kernel)
def b4n:L SliceD:=[(12297829382473034410,6,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(71777214294589695,5,[1,0,4,2],false),(281470681808895,5,[0,2,1,3],false),(2459565876494606882,5,[2,3,4],false),(14757395258967641292,4,[4,3,2,0],true),(225176545447116,3,[3,2,0],true)]
theorem b55:∀ s∈b4n,SliceProp true b0N b0L s:=fun s h=>by unfold b4n at h;rcases mc.mp h with rfl|h;exact b9V;rcases mc.mp h with rfl|h;exact b9W;rcases mc.mp h with rfl|h;exact b9X;rcases mc.mp h with rfl|h;exact b9Y;rcases mc.mp h with rfl|h;exact b9Z;rcases mc.mp h with rfl|h;exact b90;rcases mc.mp h with rfl|h;exact b91;cases h
def c35:List (Nat×L N3):=[(2,[]),(0,[]),(1,[]),(3,[]),(4,[]),(5,[]),(0,[(1,1,2)]),(0,[(2,1,2)]),(6,[]),(0,[(1,1,3)]),(4,[(1,0,1)]),(0,[(1,2,3)]),(0,[(2,1,3)]),(1,[(2,1,3)]),(1,[(1,1,3)]),(3,[(0,0,1)]),(4,[(1,0,2)]),(1,[(1,1,3),(3,2,4)])]
def b3g:Tabs:=(c35.map (mkCut true b4n),[],[[]],[2,3,7,13,15,17,18,19],[0,1,4,5,6,8,9,10,11,12,14,16,20,21,22,23,24,25,26,27,28,29,30,31])
theorem c1U:TabsP true b0N b0L b3g:=mkTabsP (cutsGood b55 (by decide+kernel)) (by decide+kernel)
def c1S:=[4,8,128,8192,32768,131072,262144,524288]
def c1T:=[1,2,16,32,64,256,512,1024,2048,4096,16384,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def b9J:=toC16 b3g.cuts
def b9K:=toC16 (b3g.kws.map mkKwM)
theorem b1m:DagCfg true b0N b0L b6Z b3g 18 18 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) c1S c1T b9J b9K:=mkDagCfg b0W c1U (by decide+kernel)
def b2d:L LN:=[[0,1,3,2,4,5,20,19,6,18,7,21,25,8,9,10],[22,23,26,31,11,12,28,30,35,13,24,27,29,36,37,39],[40,14,15,16,17,32,33,34,38]]
def b2L:=[lF::vB,r2::vB,[b6,l0,e3,nP]]
theorem b9M:LevelN true b0L 3 b2L:=levelStep_fast (nl:=0) (nx:=[]) (decHints b2d 0 []) b1m (LevelN_nil true b0L 2) rfl rfl (by decide+kernel)
def b92:=toC16 b2L
theorem b9R:3=b2L.length:=rfl
def b2M:=[0xa0a00000a0a0::r2::rT,i3::r2::rT,[i3,b6,b0,e3,k4],i3::b6::vB,bV::r2::sB,hG::b6::vB,lF::yZ,r2::N1,r2::yZ,lP::xP,b6::mM::vB,[b6,c8,d2,l0,nP],b6::c8::nB::pA,b6::l0::wP]
theorem b9N:LevelN true b0L 4 b2M:=levelStep_fast (nl:=3) (nx:=b92) (decHints b2d 7 [0x7677969]) b1m b9M b9R rfl (by decide+kernel)
def b93:=toC16 b2M
theorem b9S:14=b2M.length:=rfl
def b2N:=[0xf0000000f0::S8,i3::bV::yK,i3::b6::F6,[i3,b6,b0,c8,d2,k4],i3::b6::N1,i3::a02,a6c,bV::a0e,bV::b6::N2,a6e,hG::a02,a6i,r2::xP,r2::Y2,b6::b0::0xf0f0f000f0f0f000::rK,[b6,b0,c8,d2,nB,c9],[b6,b0,c8,d2,c9,0xffff00f0ffff00f0],a6j,b6::b0::c8::e3::oY,b6::b0::d2::wP,b6::mM::yZ,b6::c8::d2::l0::pM,b6::c8::vB]
theorem b9O:LevelN true b0L 5 b2N:=levelStep_fast (nl:=14) (nx:=b93) (decHints b2d 58 [0x5b00b0cb60b60700,0x3b06b2b1c30fb49c,0x357177c5b1b8c7b9,0xb0308b1b2610ccb2,0x6bbb1e4b8b47bb,0x330b8b]) b1m b9N b9S rfl (by decide+kernel)
def b94:=toC16 b2N
theorem b9T:23=b2N.length:=rfl
def b2O:=[i3::S8,bV::S8,a4O,a3S,a3b,a02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9P:LevelN true b0L 6 b2O:=levelStep_fast (nl:=23) (nx:=b94) (decHints b2d 173 [0x9bc0223553ab11ab,0x75b2ebeb6bab2260,0x3553a11a20b2262,0xb0e01ea29cc201b0,0x881818808877b001,0x1b005353005c04b,0xbdb202c1b05b3c0e,0xb13b1cb8b3b3b22f,0x227b3c53536c4c13,0xb9b2620c0db00e26,0xb202c53530019b19,0x2020e01c9dbac0,0xe05c007e41e01e4,0x2b6b4c2bbb55dc,0x52b52b1e03]) b1m b9O b9T rfl (by decide+kernel)
def b95:=toC16 b2O
theorem b9U:6=b2O.length:=rfl
def b9L:=[S8]
theorem b9Q:LevelN true b0L 7 b9L:=levelStep_fast (nl:=6) (nx:=b95) (decHints b2d 30 [0xb301e33e101105e1,0x290b207601e30336,0x205b0]) b1m b9P b9U rfl (by decide+kernel)
theorem c36:LowN true b0N b0L 8:=lowSearch b0W b9Q (by decide+kernel)
def b1i:=2869974457266746
def b1S:=[0,1,2,3,4]
def b60:L N3:=[(0,0,1),(1,4,6),(2,0,4),(3,3,11),(4,4,20)]
theorem b3h:baseOK b1i b1S b60=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c0b:SliceProp true b1S b1i (3689348814741910323,4,[0,2,3,4],false):=mkSlice (w:=0) b3h b06 b1C (by decide+kernel)
def b4o:L SliceD:=[(3689348814741910323,4,[0,2,3,4],false)]
theorem b56:∀ s∈b4o,SliceProp true b1S b1i s:=fun s h=>by unfold b4o at h;rcases mc.mp h with rfl|h;exact c0b;cases h
def c37:List (Nat×L N3):=[(0,[])]
def b3i:Tabs:=(c37.map (mkCut true b4o),[],[[]],[1,3,4,5,9,12,13,17,19],[0,2,6,7,8,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
theorem c1X:TabsP true b1S b1i b3i:=mkTabsP (cutsGood b56 (by decide+kernel)) (by decide+kernel)
def c1V:=[2,8,16,32,512,4096,8192,131072,524288]
def c1W:=[1,4,64,128,256,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def b96:=toC16 b3i.cuts
def b97:=toC16 (b3i.kws.map mkKwM)
theorem b98:DagCfg true b1S b1i b60 b3i 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) c1V c1W b96 b97:=mkDagCfg b3h c1X (by decide+kernel)
def c39:L LN:=[[0]]
def b99:=[S8]
theorem c0a:LevelN true b1i 4 b99:=levelStep_fast (nl:=0) (nx:=[]) (decHints c39 1 [0]) b98 (LevelN_nil true b1i 3) rfl rfl (by decide+kernel)
theorem c38:LowN true b1S b1i 5:=lowSearch b3h c0a (by decide+kernel)
def b1j:=3000189275777192
def b1T:=[0,1,2,3,4]
def b61:L N3:=[(0,2,3),(1,1,3),(2,1,5),(3,17,25),(4,1,17)]
theorem b3j:baseOK b1j b1T b61=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c0h:SliceProp true b1T b1j (12297829382473034410,5,[1,2,3,4],false):=mkSlice (w:=1) b3j b1E b37 (by decide+kernel)
def b4p:L SliceD:=[(12297829382473034410,5,[1,2,3,4],false)]
theorem b57:∀ s∈b4p,SliceProp true b1T b1j s:=fun s h=>by unfold b4p at h;rcases mc.mp h with rfl|h;exact c0h;cases h
def c4a:List (Nat×L N3):=[(0,[])]
def b3k:Tabs:=(c4a.map (mkCut true b4p),[],[[]],[3,5,7,11,13,15,17,19],[0,1,2,4,6,8,9,10,12,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
theorem c10:TabsP true b1T b1j b3k:=mkTabsP (cutsGood b57 (by decide+kernel)) (by decide+kernel)
def c1Y:=[8,32,128,2048,8192,32768,131072,524288]
def c1Z:=[1,2,4,16,64,256,512,1024,4096,16384,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def c0c:=toC16 b3k.cuts
def c0d:=toC16 (b3k.kws.map mkKwM)
theorem c0e:DagCfg true b1T b1j b61 b3k 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) c1Y c1Z c0c c0d:=mkDagCfg b3j c10 (by decide+kernel)
def c4c:L LN:=[[0]]
def c0f:=[S8]
theorem c0g:LevelN true b1j 5 c0f:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4c 2 [0xde0]) c0e (LevelN_nil true b1j 4) rfl rfl (by decide+kernel)
theorem c4b:LowN true b1T b1j 6:=lowSearch b3j c0g (by decide+kernel)
def b1k:=2525543849851128
def b1U:=[0,1,2,3,4]
def b62:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,19,27),(4,4,20)]
theorem b3l:baseOK b1k b1U b62=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c0o:SliceProp true b1U b1k (12297829382473034410,4,[1,2,3,4],false):=mkSlice (w:=1) b3l b06 b1C (by decide+kernel)
def b4r:L SliceD:=[(12297829382473034410,4,[1,2,3,4],false)]
theorem b58:∀ s∈b4r,SliceProp true b1U b1k s:=fun s h=>by unfold b4r at h;rcases mc.mp h with rfl|h;exact c0o;cases h
def c4g:List (Nat×L N3):=[(0,[])]
def b3m:Tabs:=(c4g.map (mkCut true b4r),[],[[]],[3,4,5,6,7,11,12,13,14,15,19],[0,1,2,8,9,10,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
theorem c2a:TabsP true b1U b1k b3m:=mkTabsP (cutsGood b58 (by decide+kernel)) (by decide+kernel)
def c18:=[8,16,32,64,128,2048,4096,8192,16384,32768,524288]
def c19:=[1,2,4,256,512,1024,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def c0j:=toC16 b3m.cuts
def c0k:=toC16 (b3m.kws.map mkKwM)
theorem c0l:DagCfg true b1U b1k b62 b3m 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) c18 c19 c0j c0k:=mkDagCfg b3l c2a (by decide+kernel)
def c4i:L LN:=[[0]]
def c0m:=[S8]
theorem c0n:LevelN true b1k 4 c0m:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4i 1 [0]) c0l (LevelN_nil true b1k 3) rfl rfl (by decide+kernel)
theorem c4h:LowN true b1U b1k 5:=lowSearch b3l c0n (by decide+kernel)
def b1l:=180331451869342336
def b1V:=[0,1,2,3,4]
def b63:L N3:=[(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,11,27)]
theorem b3n:baseOK b1l b1V b63=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c0u:SliceProp true b1V b1l (12297829382473034410,6,[1,2,3,4],false):=mkSlice (w:=1) b3n b1z b32 (by decide+kernel)
def b4s:L SliceD:=[(12297829382473034410,6,[1,2,3,4],false)]
theorem b59:∀ s∈b4s,SliceProp true b1V b1l s:=fun s h=>by unfold b4s at h;rcases mc.mp h with rfl|h;exact c0u;cases h
def c4j:List (Nat×L N3):=[(0,[])]
def b3o:Tabs:=(c4j.map (mkCut true b4s),[],[[]],[7,9,11,13,15,23,25],[0,1,2,3,4,5,6,8,10,12,14,16,17,18,19,20,21,22,24,26,27,28,29,30,31])
theorem c2d:TabsP true b1V b1l b3o:=mkTabsP (cutsGood b59 (by decide+kernel)) (by decide+kernel)
def c2b:=[128,512,2048,8192,32768,8388608,33554432]
def c2c:=[1,2,4,8,16,32,64,256,1024,4096,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def c0p:=toC16 b3o.cuts
def c0q:=toC16 (b3o.kws.map mkKwM)
theorem c0r:DagCfg true b1V b1l b63 b3o 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) c2b c2c c0p c0q:=mkDagCfg b3n c2d (by decide+kernel)
def c4l:L LN:=[[0]]
def c0s:=[S8]
theorem c0t:LevelN true b1l 6 c0s:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4l 2 [0x20fe0]) c0r (LevelN_nil true b1l 5) rfl rfl (by decide+kernel)
theorem c4k:LowN true b1V b1l 7:=lowSearch b3n c0t (by decide+kernel)
def b0y:=4921379170791520504
def b0z:=[0,1,2,3,4,5]
def b4R:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,19,27),(4,4,20),(5,4,36)]
theorem b0A:baseOK b0y b0z b4R=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b6q:SliceProp true b0z b0y (71777214294589695,9,[1,5,4,0,2],false):=mkSlice (w:=0) b0A b0K c31 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6r:SliceProp true b0z b0y (14757395258967641292,9,[5,2,3,4,0],false):=mkSlice (w:=2) b0A b0F c3Z (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6s:SliceProp true b0z b0y (18374966859414961920,8,[1,2,5,4,0],false):=mkSlice (w:=8) b0A b0W c36 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6t:SliceProp true b0z b0y (1085102592571150095,7,[1,4,5,0,3],false):=mkSlice (w:=0) b0A b3n c4k (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6u:SliceProp true b0z b0y (281470681808895,7,[1,2,3,0,5],false):=mkSlice (w:=0) b0A b3a c3W (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6v:SliceProp true b0z b0y (57421771435671756,7,[5,4,0,2],false):=mkSlice (w:=2) b0A b0P b4c (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6w:SliceProp true b0z b0y (18446744069414584320,6,[1,4,2,3,0],false):=mkSlice (w:=32) b0A b3j c4b (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6x:SliceProp true b0z b0y (868082074056920076,6,[4,5,0,3],false):=mkSlice (w:=2) b0A b1z b32 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6y:SliceProp true b0z b0y (14699973487531969536,6,[2,5,4,0],false):=mkSlice (w:=10) b0A b1L b4g (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6z:SliceProp true b0z b0y (1080880403494997760,6,[1,4,5,0],false):=mkSlice (w:=8) b0A b2c b6U (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4V:SliceProp true b0z b0y (1095216660735,6,[1,2,0,5],false):=mkSlice (w:=0) b0A b1x b6f (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4W:SliceProp true b0z b0y (12297829382473034410,5,[1,4,2,3,5],false):=mkSlice (w:=1) b0A b3h c38 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4X:SliceProp true b0z b0y (18446462603027742720,5,[1,5,2,3,0],false):=mkSlice (w:=16) b0A b3e c33 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4Y:SliceProp true b0z b0y (4294967295,5,[0,1,2,3,4],false):=mkSlice (w:=0) b0A b3l c4h (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4Z:SliceProp true b0z b0y (280375465148160,5,[2,1,0,5],false):=mkSlice (w:=8) b0A b2b b6P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b40:SliceProp true b0z b0y (14757395255531667456,5,[4,2,3,0],false):=mkSlice (w:=34) b0A b1E b37 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b41:SliceProp true b0z b0y (71777214277877760,5,[1,4,2,0],false):=mkSlice (w:=32) b0A b19 b6K (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b42:SliceProp true b0z b0y (281470681743360,5,[1,2,3,0],false):=mkSlice (w:=32) b0A b4x c4R (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b43:SliceProp true b0z b0y (23925738098196565,5,[1,5,2,4],false):=mkSlice (w:=0) b0A b05 b2V (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b44:SliceProp true b0z b0y (6124988953138320640,5,[1,5,2,4],false):=mkSlice (w:=8) b0A b05 b2V (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b45:SliceProp true b0z b0y (864704322795998208,5,[4,5,0],false):=mkSlice (w:=10) b0A b1v b2P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b46:SliceProp true b0z b0y (67555025218437360,4,[0,4,5,1],true):=mkSlice (w:=4) b0A b1o b2T (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b47:SliceProp true b0z b0y (47851476196393130,4,[1,4,5,2],false):=mkSlice (w:=1) b0A b1a b2a (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b48:SliceProp true b0z b0y (17294086455919964160,4,[0,4,5,1],true):=mkSlice (w:=12) b0A b1o b2T (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b49:SliceProp true b0z b0y (187647121205930,4,[1,2,3,5],false):=mkSlice (w:=1) b0A b06 b1C (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5a:SliceProp true b0z b0y (14757170082422194176,4,[5,2,3,0],false):=mkSlice (w:=18) b0A b1a b2a (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5b:SliceProp true b0z b0y (1085086035472220160,4,[1,5,0,3],false):=mkSlice (w:=16) b0A b2R b4A (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5c:SliceProp true b0z b0y (71776119077928960,4,[1,5,0,2],false):=mkSlice (w:=16) b0A b2R b4A (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5d:SliceProp true b0z b0y (2863311530,4,[1,2,3,4],false):=mkSlice (w:=1) b0A b06 b1C (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5e:SliceProp true b0z b0y (3435973836,4,[0,2,3,4],false):=mkSlice (w:=2) b0A b06 b1C (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5f:SliceProp true b0z b0y (1085102592318504960,4,[1,4,0,3],false):=mkSlice (w:=32) b0A b2R b4A (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5g:SliceProp true b0z b0y (876173328588,4,[0,2,5],false):=mkSlice (w:=2) b0A b1W b3t (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5h:SliceProp true b0z b0y (57421771422302208,4,[4,2,0],false):=mkSlice (w:=34) b0A b1Z b3A (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5i:SliceProp true b0z b0y (225176545394688,4,[2,3,0],false):=mkSlice (w:=34) b0A b2w b30 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5j:SliceProp true b0z b0y (1095216660480,4,[1,0,2],false):=mkSlice (w:=32) b0A b3J b6c (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5k:SliceProp true b0z b0y (19140590478557252,3,[5,2,4],false):=mkSlice (w:=2) b0A b0O b0R (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5l:SliceProp true b0z b0y (22518341739479120,3,[4,5,1],true):=mkSlice (w:=4) b0A b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5m:SliceProp true b0z b0y (54044020174749888,3,[0,4,5],true):=mkSlice (w:=6) b0A b0O b0R (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5n:SliceProp true b0z b0y (4899991162510656512,3,[5,2,4],false):=mkSlice (w:=10) b0A b0O b0R (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5o:SliceProp true b0z b0y (5764695485306654720,3,[4,5,1],true):=mkSlice (w:=12) b0A b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5p:SliceProp true b0z b0y (13835269164735971328,3,[0,4,5],true):=mkSlice (w:=14) b0A b0O b0R (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5q:SliceProp true b0z b0y (868068828377776128,3,[5,0,3],false):=mkSlice (w:=18) b0A b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5r:SliceProp true b0z b0y (730144440490,3,[1,2,5],false):=mkSlice (w:=1) b0A b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5s:SliceProp true b0z b0y (57420895262343168,3,[5,0,2],false):=mkSlice (w:=18) b0A b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5t:SliceProp true b0z b0y (868082073854803968,3,[4,0,3],false):=mkSlice (w:=34) b0A b0H b0J (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5u:SliceProp true b0z b0y (11141290,3,[1,2,4],false):=mkSlice (w:=1) b0A b0H b0J (by decide+kernel)
def b3S:L SliceD:=[(71777214294589695,9,[1,5,4,0,2],false),(14757395258967641292,9,[5,2,3,4,0],false),(18374966859414961920,8,[1,2,5,4,0],false),(1085102592571150095,7,[1,4,5,0,3],false),(281470681808895,7,[1,2,3,0,5],false),(57421771435671756,7,[5,4,0,2],false),(18446744069414584320,6,[1,4,2,3,0],false),(868082074056920076,6,[4,5,0,3],false),(14699973487531969536,6,[2,5,4,0],false),(1080880403494997760,6,[1,4,5,0],false),(1095216660735,6,[1,2,0,5],false),(12297829382473034410,5,[1,4,2,3,5],false),(18446462603027742720,5,[1,5,2,3,0],false),(4294967295,5,[0,1,2,3,4],false),(280375465148160,5,[2,1,0,5],false),(14757395255531667456,5,[4,2,3,0],false),(71777214277877760,5,[1,4,2,0],false),(281470681743360,5,[1,2,3,0],false),(23925738098196565,5,[1,5,2,4],false),(6124988953138320640,5,[1,5,2,4],false),(864704322795998208,5,[4,5,0],false),(67555025218437360,4,[0,4,5,1],true),(47851476196393130,4,[1,4,5,2],false),(17294086455919964160,4,[0,4,5,1],true),(187647121205930,4,[1,2,3,5],false),(14757170082422194176,4,[5,2,3,0],false),(1085086035472220160,4,[1,5,0,3],false),(71776119077928960,4,[1,5,0,2],false),(2863311530,4,[1,2,3,4],false),(3435973836,4,[0,2,3,4],false),(1085102592318504960,4,[1,4,0,3],false),(876173328588,4,[0,2,5],false),(57421771422302208,4,[4,2,0],false),(225176545394688,4,[2,3,0],false),(1095216660480,4,[1,0,2],false),(19140590478557252,3,[5,2,4],false),(22518341739479120,3,[4,5,1],true),(54044020174749888,3,[0,4,5],true),(4899991162510656512,3,[5,2,4],false),(5764695485306654720,3,[4,5,1],true),(13835269164735971328,3,[0,4,5],true),(868068828377776128,3,[5,0,3],false),(730144440490,3,[1,2,5],false),(57420895262343168,3,[5,0,2],false),(868082073854803968,3,[4,0,3],false),(11141290,3,[1,2,4],false)]
set_option maxHeartbeats 0 in
theorem b4S:∀ s∈b3S,SliceProp true b0z b0y s:=fun s h=>by unfold b3S at h;rcases mc.mp h with rfl|h;exact b6q;rcases mc.mp h with rfl|h;exact b6r;rcases mc.mp h with rfl|h;exact b6s;rcases mc.mp h with rfl|h;exact b6t;rcases mc.mp h with rfl|h;exact b6u;rcases mc.mp h with rfl|h;exact b6v;rcases mc.mp h with rfl|h;exact b6w;rcases mc.mp h with rfl|h;exact b6x;rcases mc.mp h with rfl|h;exact b6y;rcases mc.mp h with rfl|h;exact b6z;rcases mc.mp h with rfl|h;exact b4V;rcases mc.mp h with rfl|h;exact b4W;rcases mc.mp h with rfl|h;exact b4X;rcases mc.mp h with rfl|h;exact b4Y;rcases mc.mp h with rfl|h;exact b4Z;rcases mc.mp h with rfl|h;exact b40;rcases mc.mp h with rfl|h;exact b41;rcases mc.mp h with rfl|h;exact b42;rcases mc.mp h with rfl|h;exact b43;rcases mc.mp h with rfl|h;exact b44;rcases mc.mp h with rfl|h;exact b45;rcases mc.mp h with rfl|h;exact b46;rcases mc.mp h with rfl|h;exact b47;rcases mc.mp h with rfl|h;exact b48;rcases mc.mp h with rfl|h;exact b49;rcases mc.mp h with rfl|h;exact b5a;rcases mc.mp h with rfl|h;exact b5b;rcases mc.mp h with rfl|h;exact b5c;rcases mc.mp h with rfl|h;exact b5d;rcases mc.mp h with rfl|h;exact b5e;rcases mc.mp h with rfl|h;exact b5f;rcases mc.mp h with rfl|h;exact b5g;rcases mc.mp h with rfl|h;exact b5h;rcases mc.mp h with rfl|h;exact b5i;rcases mc.mp h with rfl|h;exact b5j;rcases mc.mp h with rfl|h;exact b5k;rcases mc.mp h with rfl|h;exact b5l;rcases mc.mp h with rfl|h;exact b5m;rcases mc.mp h with rfl|h;exact b5n;rcases mc.mp h with rfl|h;exact b5o;rcases mc.mp h with rfl|h;exact b5p;rcases mc.mp h with rfl|h;exact b5q;rcases mc.mp h with rfl|h;exact b5r;rcases mc.mp h with rfl|h;exact b5s;rcases mc.mp h with rfl|h;exact b5t;rcases mc.mp h with rfl|h;exact b5u;cases h
def c3n:List (Nat×L N3):=[(18,[]),(11,[]),(6,[]),(17,[]),(3,[]),(10,[]),(12,[]),(13,[]),(9,[]),(21,[]),(16,[]),(26,[]),(24,[]),(28,[]),(15,[]),(14,[]),(7,[]),(19,[]),(36,[]),(2,[]),(25,[]),(0,[]),(30,[]),(22,[]),(33,[]),(29,[]),(34,[]),(1,[]),(23,[]),(32,[]),(41,[]),(5,[]),(42,[]),(3,[(2,2,3)]),(20,[]),(37,[]),(27,[]),(4,[(3,1,3)]),(45,[]),(44,[]),(3,[(0,2,3)]),(7,[(2,1,2)]),(9,[(2,2,3)]),(31,[]),(0,[(2,1,3)]),(9,[(1,1,2)]),(33,[(1,0,1)]),(18,[(0,0,1)]),(3,[(0,1,2)]),(18,[(2,2,3)]),(10,[(3,1,2)]),(7,[(0,1,2)]),(39,[]),(40,[]),(20,[(2,1,2)]),(3,[(2,1,3)]),(7,[(0,0,1)]),(2,[(2,2,4)]),(4,[(0,1,3)]),(2,[(1,2,3)]),(19,[(0,0,1)]),(35,[]),(19,[(2,2,3)]),(1,[(0,4,0),(1,5,3)]),(3,[(0,1,3)]),(2,[(1,3,4)]),(9,[(0,2,3)]),(20,[(1,0,1)]),(2,[(1,2,3),(2,2,4)]),(1,[(2,0,4)]),(7,[(2,0,2)]),(0,[(1,3,4)]),(8,[(1,1,3)]),(2,[(1,4,2),(0,0,5)]),(9,[(0,3,2),(1,4,1)]),(2,[(1,2,4)]),(1,[(1,3,4)]),(2,[(2,2,3)]),(0,[(1,1,2),(1,2,4),(2,1,3)]),(9,[(2,1,2)]),(0,[(2,1,4)]),(33,[(3,1,2)]),(20,[(1,1,2)]),(0,[(1,1,2),(2,1,3)]),(1,[(0,0,4)]),(1,[(3,3,4)]),(1,[(3,4,0),(1,5,1)]),(2,[(1,3,2),(3,4,5)]),(0,[(1,2,3)]),(9,[(3,1,3)]),(2,[(1,4,3),(0,5,2)]),(0,[(1,1,2),(2,3,4),(2,1,3)]),(0,[(1,1,3)]),(9,[(0,1,2)]),(1,[(1,1,3),(0,5,0)]),(2,[(1,2,3),(1,1,3)]),(5,[(2,0,2)]),(9,[(1,1,3)]),(1,[(3,1,4),(2,0,4)]),(2,[(1,1,3),(2,2,4)]),(3,[(0,3,2),(3,5,1)]),(1,[(1,4,3),(0,5,0)]),(1,[(3,4,0),(1,5,3)]),(4,[(0,3,1),(3,5,0)]),(1,[(3,4,0),(1,1,2),(3,5,6)]),(2,[(1,2,3),(1,1,3),(2,2,4)]),(9,[(3,1,2)]),(10,[(0,2,3)]),(1,[(0,4,0),(1,5,1)]),(1,[(2,4,1),(1,5,3)]),(2,[(2,2,3),(2,2,4)]),(20,[(1,0,2)]),(0,[(1,1,2),(1,2,4)]),(0,[(1,2,4),(2,1,3)]),(0,[(2,1,2),(2,1,3)]),(1,[(1,4,1),(0,5,0)]),(1,[(1,4,1),(2,5,3)]),(1,[(2,4,1),(3,5,0)]),(1,[(3,4,3),(1,5,1)]),(0,[(1,2,4),(2,3,4),(2,1,3)]),(0,[(2,1,2),(2,3,4),(2,1,3)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(1,[(1,0,4)]),(1,[(1,1,3)]),(10,[(0,1,2)]),(10,[(0,1,3)]),(0,[(3,3,1),(1,5,4)]),(1,[(1,1,4),(2,0,4)]),(38,[]),(1,[(1,0,3)]),(1,[(1,1,4)]),(1,[(2,0,1)]),(2,[(1,1,3)]),(7,[(0,0,2)]),(0,[(2,3,4),(2,1,3)]),(1,[(1,0,3),(2,0,4)]),(1,[(2,4,3),(3,5,0)]),(0,[(0,1,4)]),(9,[(3,2,3)]),(0,[(1,3,4),(0,1,3)]),(1,[(1,1,2),(2,0,4)]),(1,[(1,1,4),(0,0,4)]),(1,[(1,1,2),(1,3,0),(0,5,6)]),(1,[(2,0,3)]),(1,[(3,1,4)]),(20,[(0,1,2)]),(20,[(3,0,1)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,1,2),(1,3,4)]),(0,[(1,4,2),(0,5,1)]),(1,[(1,0,3),(1,1,2)]),(1,[(1,0,3),(1,1,3)]),(1,[(1,0,3),(1,1,4)]),(1,[(1,0,3),(3,1,4)]),(1,[(1,0,3),(3,2,4)]),(1,[(1,0,4),(3,2,4)]),(1,[(1,1,3),(2,0,4)]),(1,[(1,1,3),(3,4,5)]),(1,[(1,3,0),(3,4,5)]),(1,[(3,0,3),(1,1,3)]),(9,[(2,1,2),(1,4,3)]),(0,[(1,1,2),(1,2,4),(2,3,4)]),(1,[(2,4,2),(0,4,0),(1,6,3)]),(43,[]),(0,[(1,2,4)]),(20,[(2,0,1)]),(0,[(1,3,4),(2,1,3)]),(1,[(1,1,2),(0,4,5)]),(1,[(1,1,3),(1,1,2)]),(1,[(2,0,3),(2,0,4)]),(1,[(3,2,4),(2,0,4)]),(3,[(0,3,1),(3,5,2)]),(1,[(1,1,2),(0,4,5),(1,1,3)]),(1,[(1,1,2),(0,4,5),(1,3,0)]),(1,[(1,4,1),(0,5,0),(1,6,3)]),(1,[(1,0,1)]),(1,[(1,1,2)]),(1,[(3,0,3)]),(1,[(3,2,4)]),(9,[(2,1,3)]),(0,[(1,1,2),(2,3,4)]),(0,[(1,3,1),(0,0,5)]),(1,[(0,3,0),(1,4,5)]),(1,[(0,4,0),(3,5,3)]),(1,[(1,1,3),(0,4,5)]),(1,[(1,1,3),(3,1,4)]),(1,[(2,0,3),(1,1,2)]),(1,[(2,0,3),(3,1,4)]),(1,[(2,3,0),(1,5,4)]),(1,[(3,0,3),(1,3,4)]),(1,[(3,1,0),(1,5,3)]),(2,[(1,1,3),(0,5,2)]),(2,[(1,2,3),(1,3,4)]),(2,[(3,4,2),(1,5,3)]),(9,[(0,3,1),(1,4,2)]),(9,[(1,1,2),(0,1,2)]),(1,[(1,0,3),(1,1,3),(2,0,4)]),(1,[(1,4,1),(1,3,0),(0,5,6)]),(1,[(1,4,3),(1,1,2),(0,6,5)]),(1,[(2,4,1),(1,3,0),(3,5,6)]),(1,[(2,4,1),(3,5,0),(1,3,0)]),(1,[(3,4,0),(1,1,3),(3,5,6)]),(2,[(1,2,3),(1,3,4),(2,2,4)]),(0,[(2,3,4)]),(1,[(0,0,3)]),(1,[(0,3,4)]),(1,[(2,3,4)]),(1,[(3,0,4)]),(0,[(0,3,1),(1,5,2)]),(0,[(0,4,1),(1,5,2)]),(0,[(1,2,4),(2,3,4)]),(0,[(2,1,2),(2,3,4)]),(0,[(3,3,1),(3,5,4)]),(1,[(0,3,0),(1,1,5)]),(1,[(0,4,3),(1,5,1)]),(1,[(1,0,3),(1,3,4)]),(1,[(1,0,4),(1,1,2)]),(1,[(1,3,4),(1,1,2)]),(1,[(1,3,4),(3,2,4)]),(1,[(1,4,1),(1,5,3)]),(1,[(1,4,3),(3,1,5)]),(1,[(1,4,3),(3,5,0)]),(1,[(2,0,3),(3,2,4)]),(1,[(2,3,0),(1,5,1)]),(1,[(3,3,4),(3,2,4)]),(1,[(3,4,0),(1,5,2)]),(2,[(1,2,4),(1,1,3)]),(2,[(1,4,3),(2,5,2)]),(1,[(1,1,2),(0,4,5),(3,3,0)]),(1,[(1,4,0),(1,1,2),(0,6,5)]),(1,[(2,4,2),(1,3,0),(3,5,6)]),(0,[(1,1,4)]),(0,[(3,3,4)]),(9,[(0,1,3)]),(20,[(3,0,2)]),(0,[(1,2,1),(3,3,5)]),(0,[(1,3,4),(1,5,2)]),(0,[(1,3,4),(2,5,2)]),(1,[(0,4,3),(1,5,0)]),(1,[(1,0,4),(3,1,4)]),(1,[(1,1,2),(0,0,4)]),(1,[(1,4,0),(3,1,5)]),(1,[(2,4,1),(1,5,0)]),(1,[(2,4,3),(1,5,1)]),(1,[(3,0,3),(1,1,2)]),(1,[(3,0,3),(3,1,4)]),(1,[(3,3,4),(1,1,2)]),(2,[(1,2,4),(2,2,3)]),(2,[(1,2,4),(2,2,4)]),(1,[(0,4,0),(1,5,3),(3,5,0)]),(1,[(1,0,3),(1,1,2),(2,0,4)]),(1,[(1,0,3),(1,1,3),(1,1,2)]),(1,[(1,0,3),(1,1,3),(3,1,4)]),(1,[(1,0,3),(3,1,4),(2,0,4)]),(1,[(1,1,2),(1,1,3),(0,6,0)]),(1,[(3,0,3),(1,1,3),(1,1,2)]),(2,[(1,4,2),(0,0,5),(3,4,6)]),(2,[(1,4,2),(3,4,2),(0,0,5)]),(2,[(3,4,2),(1,5,3),(1,1,3)]),(1,[(3,1,3)]),(20,[(0,0,1)]),(0,[(1,3,2),(0,5,1)]),(0,[(1,3,2),(3,4,5)]),(0,[(1,3,2),(3,5,1)]),(0,[(1,4,2),(3,3,5)]),(1,[(0,0,3),(1,1,2)]),(1,[(0,0,3),(3,1,4)]),(1,[(0,4,3),(3,5,0)]),(1,[(1,0,4),(1,1,4)]),(1,[(1,3,0),(3,1,5)]),(1,[(1,4,1),(3,5,0)]),(1,[(1,4,3),(3,2,5)]),(1,[(3,0,3),(3,2,4)]),(1,[(3,1,0),(1,5,4)]),(1,[(3,1,4),(0,0,4)]),(1,[(3,2,4),(0,0,4)]),(2,[(1,1,3),(2,5,2)]),(2,[(1,4,3),(3,5,2)]),(2,[(3,3,2),(1,5,4)]),(9,[(1,3,2),(3,1,4)]),(9,[(3,2,3),(2,2,3)]),(0,[(1,3,4),(0,5,1),(1,6,2)]),(0,[(1,3,4),(1,2,1),(0,5,6)]),(0,[(2,3,4),(1,2,1),(3,3,6)]),(0,[(2,3,4),(1,2,1),(3,5,6)]),(0,[(2,3,4),(3,5,1),(1,2,1)]),(1,[(0,4,0),(1,5,1),(1,1,2)]),(1,[(0,4,0),(1,5,3),(3,2,6)]),(1,[(1,1,2),(0,4,5),(2,3,0)]),(1,[(1,1,3),(1,3,0),(0,5,0)]),(1,[(2,4,1),(1,5,3),(2,3,0)]),(1,[(2,4,1),(2,3,0),(1,6,5)]),(1,[(2,4,2),(2,3,0),(1,6,4)]),(2,[(1,4,2),(0,0,5),(1,1,3)]),(2,[(1,4,2),(0,0,5),(3,3,2)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(3,2,3)]),(0,[(1,2,1),(3,4,5)]),(0,[(1,3,1),(3,4,5)]),(0,[(1,3,4),(0,5,1)]),(0,[(1,3,4),(3,5,1)]),(0,[(2,3,4),(1,5,2)]),(0,[(2,3,4),(3,5,1)]),(0,[(3,3,1),(1,5,2)]),(0,[(3,4,1),(1,5,2)]),(1,[(0,0,3),(3,2,4)]),(1,[(1,0,4),(0,0,4)]),(1,[(1,1,0),(3,4,5)]),(1,[(1,1,2),(2,3,4)]),(1,[(1,1,3),(3,5,0)]),(1,[(1,3,0),(0,4,5)]),(1,[(1,3,4),(0,3,4)]),(1,[(1,3,4),(2,0,4)]),(1,[(1,4,1),(0,5,3)]),(1,[(1,4,1),(2,5,0)]),(1,[(2,0,3),(1,1,4)]),(1,[(2,4,0),(1,5,1)]),(1,[(3,0,3),(1,1,4)]),(1,[(3,1,3),(1,5,4)]),(1,[(3,3,4),(2,0,1)]),(2,[(1,2,3),(1,2,4)]),(2,[(1,3,4),(2,2,4)]),(9,[(2,1,2),(3,4,3)]),(10,[(0,2,1),(3,4,0)]),(0,[(1,3,4),(1,5,2),(0,0,6)]),(0,[(1,3,4),(1,5,2),(0,6,1)]),(0,[(1,4,2),(1,2,1),(0,5,1)]),(1,[(0,4,0),(1,5,3),(1,4,0)]),(1,[(0,4,3),(1,5,0),(1,4,3)]),(1,[(1,0,3),(3,2,4),(2,0,4)]),(1,[(1,1,2),(0,3,0),(1,4,6)]),(1,[(1,1,2),(0,4,5),(0,3,0)]),(1,[(1,1,2),(1,3,0),(3,4,6)]),(1,[(1,1,2),(2,3,0),(1,6,4)]),(1,[(1,1,3),(0,5,0),(1,4,6)]),(1,[(1,1,3),(1,1,2),(2,0,4)]),(1,[(1,1,3),(3,1,4),(2,0,4)]),(1,[(1,4,0),(1,1,2),(0,4,6)]),(1,[(1,4,1),(1,4,0),(0,5,0)]),(1,[(1,4,3),(1,1,2),(0,5,0)]),(1,[(1,4,3),(3,1,5),(2,3,0)]),(1,[(2,0,3),(1,1,2),(2,0,4)]),(1,[(2,0,3),(3,1,4),(2,0,4)]),(1,[(2,4,1),(0,3,0),(1,5,6)]),(1,[(2,4,1),(1,3,0),(3,4,6)]),(1,[(2,4,1),(2,3,0),(1,6,4)]),(1,[(2,4,2),(3,4,0),(1,6,3)]),(1,[(3,0,3),(1,1,3),(3,1,4)]),(1,[(3,0,3),(1,3,4),(1,1,2)]),(1,[(3,4,0),(1,3,0),(3,5,6)]),(1,[(3,4,0),(1,5,2),(1,3,0)]),(1,[(3,4,0),(1,5,2),(1,5,3)]),(2,[(1,2,3),(1,2,4),(1,1,3)]),(20,[(2,0,2)]),(0,[(1,4,1),(3,3,5)]),(0,[(2,4,1),(1,5,3)]),(0,[(3,4,1),(1,5,3)]),(1,[(0,0,3),(1,1,4)]),(1,[(1,1,2),(0,3,4)]),(1,[(1,1,3),(0,0,4)]),(1,[(1,1,4),(2,3,4)]),(1,[(1,3,4),(1,1,4)]),(1,[(1,3,4),(2,0,1)]),(1,[(1,3,4),(3,1,4)]),(1,[(1,3,4),(3,3,4)]),(1,[(2,0,4),(0,0,4)]),(1,[(2,3,0),(3,5,4)]),(1,[(2,4,1),(0,5,0)]),(1,[(2,4,1),(2,5,3)]),(1,[(2,4,1),(3,5,3)]),(1,[(3,1,0),(3,5,4)]),(1,[(3,2,4),(0,3,4)]),(1,[(3,2,4),(2,3,4)]),(1,[(3,3,4),(2,0,4)]),(2,[(1,2,3),(2,2,3)]),(2,[(1,4,3),(1,5,2)]),(20,[(0,2,1),(1,3,0)]),(0,[(3,3,1),(1,4,2),(3,5,6)]),(1,[(0,4,0),(1,5,3),(1,1,2)]),(1,[(0,4,3),(1,4,3),(3,5,6)]),(1,[(1,0,3),(1,1,4),(2,0,4)]),(1,[(1,0,3),(1,3,4),(2,0,4)]),(1,[(1,1,2),(0,3,0),(1,1,6)]),(1,[(1,1,2),(0,4,5),(1,6,0)]),(1,[(1,1,2),(0,4,5),(1,6,3)]),(1,[(1,1,2),(0,4,5),(3,6,0)]),(1,[(1,1,2),(2,3,0),(1,6,1)]),(1,[(1,1,3),(3,4,5),(1,3,0)]),(1,[(1,4,1),(0,5,0),(2,3,0)]),(1,[(1,4,1),(1,3,0),(0,4,6)]),(1,[(1,4,1),(1,5,3),(0,6,0)]),(1,[(1,4,1),(1,5,3),(2,3,0)]),(1,[(1,4,1),(2,3,0),(3,6,5)]),(1,[(1,4,3),(1,1,2),(0,4,6)]),(1,[(2,4,3),(3,5,0),(1,1,2)]),(1,[(3,3,4),(3,2,4),(2,0,4)]),(1,[(3,4,0),(1,1,2),(0,4,6)]),(1,[(3,4,3),(1,1,2),(3,5,6)]),(1,[(3,4,3),(1,5,1),(1,1,2)]),(1,[(3,4,3),(1,5,1),(1,6,2)]),(2,[(1,1,3),(1,3,2),(0,5,2)]),(2,[(1,1,3),(1,3,2),(2,5,2)]),(2,[(1,4,2),(0,0,5),(1,3,2)]),(20,[(3,1,2)]),(0,[(0,3,1),(1,5,4)]),(0,[(1,2,4),(0,3,4)]),(0,[(1,3,2),(0,4,5)]),(0,[(1,4,2),(3,5,1)]),(0,[(2,3,1),(1,5,4)]),(0,[(2,3,2),(1,5,4)]),(0,[(2,3,2),(3,5,1)]),(1,[(0,3,0),(2,4,5)]),(1,[(1,1,4),(0,3,4)]),(1,[(1,1,4),(3,1,4)]),(1,[(3,0,4),(1,1,2)]),(1,[(3,0,4),(2,0,4)]),(1,[(3,0,4),(3,2,4)]),(1,[(3,1,4),(2,3,4)]),(1,[(3,3,4),(2,3,4)]),(2,[(1,4,2),(3,3,5)]),(9,[(3,1,2),(1,4,3)]),(0,[(0,3,1),(1,5,2),(0,4,6)]),(0,[(1,1,2),(1,2,4),(0,3,4)]),(0,[(2,3,4),(3,3,1),(1,5,6)]),(0,[(3,2,4),(2,3,4),(2,1,3)]),(0,[(3,3,1),(1,5,4),(2,4,2)]),(0,[(3,3,1),(2,4,2),(1,6,5)]),(0,[(3,3,1),(3,5,4),(3,6,0)]),(1,[(0,4,0),(1,1,3),(3,5,6)]),(1,[(0,4,0),(1,4,0),(3,5,6)]),(1,[(0,4,0),(1,5,1),(1,5,3)]),(1,[(0,4,0),(1,5,1),(3,5,3)]),(1,[(0,4,3),(1,5,0),(1,1,2)]),(1,[(1,0,3),(1,3,4),(3,2,4)]),(1,[(1,1,2),(0,4,5),(3,6,3)]),(1,[(1,1,2),(1,1,3),(0,4,6)]),(1,[(1,1,2),(1,1,3),(3,4,6)]),(1,[(1,1,3),(1,1,2),(0,0,4)]),(1,[(1,1,3),(3,4,5),(2,3,0)]),(1,[(1,3,0),(3,4,5),(1,6,2)]),(1,[(1,3,4),(3,2,4),(2,0,4)]),(1,[(1,4,1),(0,3,0),(2,5,6)]),(1,[(1,4,1),(0,4,0),(1,6,3)]),(1,[(1,4,1),(0,4,0),(3,6,3)]),(1,[(1,4,1),(0,5,0),(3,6,3)]),(1,[(1,4,1),(1,3,0),(3,4,6)]),(1,[(1,4,1),(2,3,0),(1,6,4)]),(1,[(1,4,1),(2,5,3),(0,3,0)]),(1,[(1,4,1),(3,4,0),(0,5,0)]),(1,[(1,4,1),(3,4,0),(1,6,1)]),(1,[(1,4,1),(3,4,0),(2,5,0)]),(1,[(1,4,1),(3,4,3),(2,5,3)]),(1,[(1,4,3),(2,3,0),(3,6,5)]),(1,[(2,0,3),(1,1,4),(2,0,4)]),(1,[(2,0,3),(3,2,4),(2,0,4)]),(1,[(2,4,2),(0,4,3),(1,6,0)]),(1,[(2,4,2),(1,3,0),(3,4,6)]),(1,[(2,4,2),(1,4,3),(3,6,0)]),(1,[(2,4,2),(2,3,0),(3,6,4)]),(1,[(2,4,2),(3,4,3),(1,6,1)]),(1,[(3,1,0),(1,5,3),(3,4,6)]),(1,[(3,4,3),(1,1,2),(0,4,6)]),(2,[(1,1,3),(2,5,2),(1,6,4)]),(2,[(1,4,3),(1,5,2),(0,0,6)]),(0,[(0,3,4)]),(20,[(0,0,2)]),(0,[(0,3,4),(1,5,2)]),(0,[(0,3,4),(3,5,1)]),(0,[(0,4,1),(1,3,5)]),(0,[(1,1,2),(3,3,4)]),(0,[(1,2,1),(0,4,5)]),(0,[(1,3,1),(0,4,5)]),(0,[(2,4,1),(3,5,3)]),(0,[(2,4,2),(1,5,3)]),(0,[(3,2,4),(2,1,3)]),(0,[(3,2,4),(2,3,4)]),(1,[(1,1,0),(0,4,5)]),(1,[(1,3,4),(0,0,4)]),(1,[(2,4,3),(0,5,0)]),(1,[(3,1,3),(3,5,4)]),(1,[(3,3,4),(1,1,4)]),(9,[(0,3,1),(3,4,2)]),(9,[(0,3,2),(3,4,1)]),(9,[(1,3,1),(0,4,2)]),(20,[(1,0,1),(0,0,1)]),(20,[(2,0,1),(1,3,2)]),(1,[(0,3,0),(1,4,5),(3,2,6)]),(1,[(0,4,0),(3,5,3),(1,1,2)]),(1,[(0,4,3),(1,5,1),(1,1,2)]),(1,[(0,4,3),(3,5,0),(1,1,2)]),(1,[(1,1,3),(3,1,4),(0,0,4)]),(1,[(1,3,4),(3,2,4),(0,0,4)]),(1,[(1,4,1),(0,4,3),(1,6,0)]),(1,[(1,4,1),(2,3,0),(3,6,4)]),(1,[(1,4,3),(3,2,5),(0,5,0)]),(1,[(1,4,3),(3,2,5),(2,3,0)]),(1,[(2,3,0),(1,5,4),(2,6,2)]),(1,[(2,4,0),(3,4,0),(1,5,6)]),(1,[(2,4,2),(0,3,0),(1,4,6)]),(1,[(2,4,2),(0,4,0),(3,6,3)]),(1,[(2,4,2),(0,4,3),(3,6,0)]),(1,[(2,4,2),(1,4,3),(0,6,0)]),(1,[(2,4,2),(2,4,3),(3,6,0)]),(1,[(3,0,3),(1,3,4),(3,2,4)]),(0,[(3,1,4)]),(0,[(3,2,4)]),(18,[(3,1,3)]),(21,[(1,1,2)]),(36,[(2,0,1)]),(0,[(0,3,4),(3,5,0)]),(0,[(1,1,2),(0,3,4)]),(0,[(1,3,2),(2,4,5)]),(0,[(2,1,2),(0,3,4)]),(0,[(2,4,1),(3,5,0)]),(0,[(2,4,2),(3,5,1)]),(0,[(3,2,3),(0,1,4)]),(0,[(3,2,4),(0,1,3)]),(0,[(3,3,1),(0,5,4)]),(0,[(3,3,4),(1,5,2)]),(0,[(3,3,4),(3,5,1)]),(1,[(3,0,4),(1,1,4)]),(7,[(0,2,1),(3,4,0)]),(20,[(0,2,0),(1,3,1)]),(20,[(3,1,2),(2,1,2)]),(0,[(0,3,1),(2,4,2),(1,6,5)]),(0,[(0,3,4),(1,2,1),(3,5,6)]),(0,[(0,3,4),(3,5,0),(1,2,1)]),(0,[(0,3,4),(3,5,0),(1,4,2)]),(0,[(0,3,4),(3,5,0),(3,2,1)]),(0,[(0,3,4),(3,5,1),(1,2,1)]),(0,[(0,4,1),(1,5,2),(0,3,6)]),(0,[(1,2,1),(3,3,5),(3,6,4)]),(0,[(1,3,2),(1,2,1),(0,5,1)]),(0,[(1,3,2),(3,4,5),(1,2,1)]),(0,[(1,3,4),(3,3,1),(3,6,4)]),(0,[(1,4,2),(1,2,1),(0,4,6)]),(0,[(3,3,1),(0,5,4),(1,6,2)]),(0,[(3,3,1),(1,2,1),(0,4,6)]),(0,[(3,3,1),(1,5,4),(1,2,1)]),(0,[(3,3,1),(1,5,4),(3,2,1)]),(0,[(3,3,1),(3,5,4),(1,4,2)]),(1,[(1,1,4),(2,0,4),(0,0,4)]),(1,[(1,1,4),(3,1,4),(2,0,4)]),(1,[(1,4,1),(0,4,3),(3,6,0)]),(1,[(1,4,1),(2,4,1),(2,5,3)]),(1,[(2,4,1),(0,5,0),(1,6,3)])]
def b2v:Tabs:=(c3n.map (mkCut true b3S),[],[[]],[3,5,11,12,14,15,19,35,46,50,51,58,62],[1,2,8,9,10,17,18,21,23,26,27,30,31,33,34,39,42,43,44,45,47,48,49,55,56,59,60,63])
theorem c0E:TabsP true b0z b0y b2v:=mkTabsP (cutsGood b4S (by decide+kernel)) (by decide+kernel)
def c0C:=[8,32,2048,4096,16384,32768,524288,34359738368,70368744177664,1125899906842624,2251799813685248,288230376151711744,4611686018427387904]
def c0D:=[2,4,256,512,1024,131072,262144,2097152,8388608,67108864,134217728,1073741824,2147483648,8589934592,17179869184,549755813888,4398046511104,8796093022208,17592186044416,35184372088832,140737488355328,281474976710656,562949953421312,36028797018963968,72057594037927936,576460752303423488,1152921504606846976,9223372036854775808]
def b6i:=toC16 b2v.cuts
def b6j:=toC16 (b2v.kws.map mkKwM)
theorem b0C:DagCfg true b0z b0y b4R b2v 548 548 268435455 13 28 268435456 (ofL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,15]) c0C c0D b6i b6j:=mkDagCfg b0A c0E (by decide+kernel)
def b0G:L LN:=[[0,3,1,2,5,9,8,11,13,4,18,12,6,7,10,14],[17,15,24,16,20,22,26,23,29,30,25,32,33,34,38,37],[35,39,40,28,41,42,47,45,46,44,49,48,54,51,36,60],[50,63,62,65,82,56,59,53,55,19,58,68,57,81,31,73],[75,77,64,67,69,70,71,21,43,74,76,52,66,679,78,79],[699,98,80,85,86,95,87,99,90,110,675,1011,27,89,94,93],[1860,61,91,97,102,111,128,100,101,133,103,104,105,108,109,124],[551,554,671,84,107,115,116,117,154,548,550,557,561,563,999,1528],[118,119,120,552,564,565,606,607,609,613,614,702,83,106,123,125],[126,137,145,186,188,549,566,569,571,578,585,600,602,611,677,1579],[130,131,132,134,136,149,558,567,580,581,582,583,584,589,590,591],[595,597,599,601,605,608,615,618,619,621,690,693,753,771,805,880],[1195,127,140,141,142,143,148,158,159,176,556,559,560,562,568,570],[572,573,574,577,586,587,593,594,596,603,604,622,632,676,678,682],[685,695,698,750,762,763,798,804,808,815,853,1610,144,146,151,152],[153,155,157,160,161,162,163,175,208,553,555,576,579,598,610,612],[616,617,623,624,626,646,647,648,658,697,705]]
def b11:=[hC::fY::pW,s3::gE::pR,hK::gE::oK,[t9,fY,e3,e2],f1::wQ,f1::w9::oO,b6::w9::qM]
theorem b6k:LevelN true b0y 3 b11:=levelStep_fast (nl:=0) (nx:=[]) (decHints b0G 0 []) b0C (LevelN_nil true b0y 2) rfl rfl (by decide+kernel)
def b6A:=toC16 b11
theorem b6n:7=b11.length:=rfl
def b12:=[0xcccccccc::bM::b6::oO,g3::bM::t9::oM,j8::b6::s8::oO,j8::b6::g7::oO,j8::aG::sI,0xa000a000a0a0a::A8,dB::A8,jI::F8,jP::N5,fL::N6,p3::N5,p3::N6,[0xff00bb00ff0000,s3,g7,c8,gR],dC::N6,u5::N5,hC::s3::rZ,e4::hO::b0::oW,[e4,d6,b0,bT,e2],e4::aZ::sI,e4::0x5f555f550a000a00::sI,e4::fY::b0::pW,[bL,s3,c8,d2,gR],s3::t9::tQ,s3::t9::sP,[s3,g7,c8,e3,gR],z0::cN::tQ,z0::cN::sP,kQ::t9::rM,hK::N7,0x444c444c000ccccc::N8,kR::N7,kS::N7,bM::t9::rP,bM::lZ::rL,hL::b6::rP,kT::b6::uQ,y2::b6::vR,aE::C2,hO::b6::b0::qA,[d6,b6,b0,w4,i8],[d6,b6,b0,w4,0xfff5fff0fff00000],[d6,b6,b0,i5,iT],[d6,b0,c8,i8,u6],[d6,b0,c8,bT,k1],d6::b0::gE::pR,aZ::N9,aZ::O0,t9::f1::mC::oO,t9::O1,t9::g7::tT,cN::gA::rZ,f1::b6::g7::oO,f1::w9::rL,f1::w9::rM,f1::g7::vS,f1::O2,f1::b0::e2::qI,dF::b0::gE::oK,[i7,b6,l8,b0,e2],[i7,b6,b0,w4,d3],i7::b6::b0::rB,[i7,b0,c8,u6,d3],[lL,b6,b0,i5,d3],r0::O1,[b6,fY,b0,e3,e2],b6::mA::sD,b6::w9::uR,b6::w9::sP,b6::s8::tT,[b6,s8,c8,bT,c9],[b6,g7,c8,i8,f3],[b6,g7,c8,e3,j3],[b6,g7,i8,e3,e2],[b6,b0,c8,i8,y5],b6::b0::i8::qF,[b6,b0,bT,e2,u4]]
theorem b3T:LevelN true b0y 4 b12:=levelStep_fast (nl:=7) (nx:=b6A) (decHints b0G 17 [0xff3f53fa5fe3fe3f,0x3febf84febf84fa5,0xfebf63f84f53f0cf,99]) b0C b6k b6n rfl (by decide+kernel)
def b3X:=toC16 b12
theorem b3V:76=b12.length:=rfl
def b2e:=[0xcccccccc::a05,g3::jQ::b6::s7::qG,g3::e4::aQ::b0::oR,g3::e4::O3,g3::z0::O3,g3::bM::zR,g3::aQ::b6::b0::pQ,g3::hV::zR,g3::t9::O3,g3::a1T,g3::b6::s7::tK,g3::b6::s7::sM,[g3,b6,b0,c8,e3,t6],[g3,b6,b0,e3,e2,t6],g3::b6::b0::e3::qF,g3::b6::b0::e3::rC,cY::j8::zR,y6::i7::yD,n9::e4::o7::b0::oW,n9::o7::b6::b0::qA,n9::a05,n9::b6::s7::rN,n9::b6::b0::wR,n9::b6::b0::e3::qB,[bH,b6,b0,e3,cG,d0],0xa0affff0a0a::U9,aP::e7::G0,[aP,u5,b6,b0,c8,j2],[aP,b6,b0,c8,e3,j2],[aP,b6,b0,e3,j2,e2],aP::U9,0x444444444444::a0B,s2::a0f,gT::b6::g7::tB,jA::V9,jB::a1T,dS::a0f,[i3,jH,f1,b6,b0,d0],[i3,bI,f1,b6,b0,d0],i3::d6::b6::b0::pR,i3::bA::A9,i3::f1::b6::g7::oK,i3::bB::A9,gV::a0B,[0xfff50000f0f0,b6,b0,c8,bS,d0],g8::j8::b6::s8::oV,g8::e4::z2::rK,g8::e4::aZ::rV,g8::z2::d6::rK,g8::z2::yV,g8::a0f,g8::f1::b6::g7::oV,eI::f1::zW,j8::a0C,j8::bK::zR,j8::s3::G1,j8::a1U,j8::d6::G1,j8::d6::N9,j8::d6::O0,j8::b6::s8::sZ,j8::b6::s8::rM,j8::b6::mD::rL,j8::b6::b0::k7::oO,j8::b6::b0::e2::qN,[j8,b6,b0,e2,d0,gS],[j8,b6,b0,e2,u4,d3],dB::a1V,dB::a06,dB::a07,dB::V4,jI::S7,0xa555f000a000a::S7,0xc444c444c444c::S7,0xf555f000a000a::S7,0x8844cc0088cccc::a0D,e7::a0C,e7::bL::s3::rL,e7::q4::d6::uS,e7::a1U,e7::d6::0xcccc8888cccc8888::uS,e7::d6::N9,e7::cN::I4,e7::b6::g7::vU,[e7,b6,b0,c8,cH,d3],e7::l8::I4,e7::aG::I5,jP::b6::w9::rL,[fL,b6,g7,c8,j9,c9],p3::a0C,[p3,d6,b0,c8,e9,j3],p3::b6::b0::c8::rD,p3::b6::O2,[p3,b6,b0,c8,j3,i0],jS::a0E,[dC,d6,b6,b0,c8,j3],[dC,d6,b0,c8,e9,j3],[dC,b6,b0,c8,j3,i0],u5::a0C,u5::aE::G0,u5::b6::O2,[bJ,f1,b0,c8,e9,d0],bJ::b6::b0::o2::pQ,hB::a1W,hC::a08,jZ::a0C,jZ::a1U,e4::eM::A8,e4::s3::yR,e4::z2::xS,e4::aE::yH,e4::aE::yR,e4::hQ::b0::sF,e4::aQ::b0::sF,e4::d6::w8::sI,e4::d6::hW::sI,e4::d6::l8::b0::pW,e4::d6::hZ::rT,e4::d6::eV::sI,e4::d6::C3,e4::a1V,[e4,d6,b0,c8,bT,c9],e4::d6::O5,e4::d6::O6,e4::d6::b0::0xff00ff00ff000000::oO,e4::d6::b0::d2::rB,[e4,d6,b0,d2,e2,fI],a6k,e4::d6::b0::t2::oO,e4::d6::zG,e4::cM::zH,e4::aR::yR,e4::aZ::zF,e4::aZ::yI,e4::bA::xQ,e4::kZ::xQ,e4::cN::yR,e4::a1X,e4::a1Y,e4::a1Z,e4::a10,e4::0xaaa0aaa0fff5aaa0::xQ,[e4,r2,b0,d2,cG,d0],e4::aA::yR,e4::b6::s8::rZ,e4::b6::g7::rZ,e4::b6::b0::bT::oM,e4::l8::zH,e4::l8::yR,e4::aG::yR,eK::a08,bK::U9,hF::Y9,bL::s3::iC::rK,bL::s3::c8::nC::oK,bL::s3::O7,bL::b6::lX::rL,h4::a0f,eN::Y9,q4::b6::g7::sD,[0xf0f0a0a5f5faaaa,b6,b0,c8,d2,t8],[0x3333333322222222,b6,c8,d2,gQ,h2],s3::f1::yM,s3::a11,s3::Z0,s3::lU::yM,s3::iC::g7::tP,[s3,g7,c8,d2,gR],z0::aQ::zI,z0::a1V,z0::d6::zG,z0::bA::xQ,z0::f1::I6,z0::f1::D8,z0::f1::I7,z0::a1X,z0::a1Y,z0::a1Z,z0::a10,z0::a12,0x444c444c00080008::X1,kQ::V0,hK::S7,kR::S7,kS::S7,bM::a13,bM::a0F,bM::a14,bM::V4,bM::Z1,hL::b6::zX,hL::b6::yJ,0x444ccccc000ccccc::i7::N8,z2::d6::w8::rL,z2::d6::hW::rL,z2::d6::zC,z2::d6::xS,z2::a0G,kT::b6::yN,y2::z6::b6::sD,y2::d6::b6::tB,y2::d6::b6::rZ,y2::w1::yV,y2::z4::yV,y2::hW::b6::rM,y2::w2::b6::rX,y2::b6::G5,y2::b6::I8,kU::0xaa00aa00aa00ff00::N8,q7::d6::b6::rZ,q7::w8::b6::rP,q7::b6::G6,z6::a0f,z6::i7::G0,l5::a0f,aE::a0g,aE::Z0,hO::V5,o7::a09,hQ::b6::b0::uL,aQ::b6::gB::uA,aQ::b6::b0::uL,aQ::gA::xY,d6::lB::yH,d6::t9::B0,d6::t9::zG,d6::a05,d6::f1::yM,d6::lJ::yD,d6::i7::F9,d6::i7::yM,[d6,b6,l8,b0,e3,e2],[d6,b6,hZ,b0,c8,e3],d6::b6::gB::sI,d6::b6::x8::uJ,d6::b6::bY::tB,[d6,b6,b0,c8,i8,l1],[d6,b6,b0,c8,i8,f3],[d6,b6,b0,c8,i8,e2],[d6,b6,b0,c8,e3,j3],d6::b6::b0::w4::qA,[d6,b6,b0,w4,iS,d3],d6::b6::b0::i5::qA,[d6,b6,b0,i5,bE,d3],d6::b6::b0::i8::pM,d6::b6::b0::i8::oO,d6::b6::b0::e3::rB,d6::gA::yR,d6::iD::B1,d6::iD::C3,d6::g7::tB,d6::cQ::c8::vX,d6::b0::c8::e9::pR,[d6,b0,c8,e9,e3,j3],[d6,b0,c8,d2,bF,d3],[d6,b0,c8,i8,nL,c9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4C:LevelN true b0y 5 b2e:=levelStep_fast (nl:=76) (nx:=b3X) (decHints b0G 134 [0xbb0b0e7a5fa5fe3f,0xfb9fa4fb5fbb6b0e,0xcff3ff3f6cfc9f47,0xc3cfbf63f63ff3f7,0x4f0c0b53f0c0b0c0,0x14f09fb6f04ff8f8,0xb39f24fc6f24f29f,0xb5fb9febfa4f47fa,0x53f1f3f2cfb5fc9f,0x184f94fa4f7cf6b1,0x9fd5f4cf49fbbc5f,0x7bc5f7b0b0b7b0b5,0xf69f19f0c0c59f7b,0xfe5f0cff32dfbc79,0xf0e6fe3fd6f0ea1c,0xf17f17f07fababf6,0x4ff5fc4fd4fa9f37,0xf49ff5fef1df99f9,0xfb4f261dfd5f052d,0xfa9fc4ff5f037fb4,0x63f27f3cfc42dfc4,0x4d7b7b0e0b2cfa7f,0xfbf4dbbbb]) b0C b3T b3V rfl (by decide+kernel)
def b2f:=[[d6,b0,c8,e3,u6,d3],d6::b0::e9::sP,w1::a1a,cM::U9,aR::Z0,eQ::bO::G0,bO::a05,aZ::X1,aZ::a0h,0x555f555f050f0000::S7,bA::t9::xQ,a6l,bA::V0,bA::V4,bA::T6,kZ::S7,hV::V4,hV::Z1,0x888088808880ccc0::S7,0x888088808880cccc::S7,0x88808880ccc08880::S7,0x88808880ccc0ccc0::V0,t9::a1X,t9::a1Y,t9::a1Z,t9::a10,t9::b0::c8::d2::rD,t9::a15,[t9,b0,c8,d2,j3,i0],t9::a12,cN::a11,cN::Z0,cN::a16,w7::b6::l8::b0::pW,w7::b6::O5,lC::b6::O6,lI::a1T,hX::V4,f1::b6::mC::sI,f1::b6::g7::sZ,f1::b6::g7::rM,f1::a17,f1::a18,f1::a0E,f1::b6::b0::i5::oN,f1::b6::b0::tR,f1::b6::b0::nU::oM,f1::b6::b0::vY,f1::b6::b0::wT,f1::b6::b0::vZ,[f1,b6,b0,e2,cV,d3],f1::b6::b0::wA,f1::lZ::xQ,f1::g7::yE,f1::g7::B2,f1::b0::c8::e9::pF,f1::a1b,f1::b0::c8::wU,f1::b0::c8::u6::oN,f1::b0::c8::f3::pV,f1::b0::P3,a4P,bB::V0,bB::V4,bB::T6,0xaaa0aaa0faf0fff0::S7,lJ::S7,dF::T6,lK::S7,lK::V0,i7::w2::zR,i7::a19,i7::X1,i7::b6::0xcccccccc888c888c::rL,[i7,b6,b0,c8,l1,d3],[i7,b6,b0,c8,c9,nX],i7::b6::b0::c8::qJ,i7::a13,i7::b6::b0::w4::oK,i7::a0F,i7::b6::b0::0xf5fff0f0f0fff0f0::oK,i7::b6::b0::dX::oK,i7::a14,i7::b6::b0::tR,i7::V4,i7::0xaaaaaaaafffaaaaa::xQ,i7::Z1,i7::b0::i9::sE,i7::b0::e9::rM,i7::b0::e9::sC,lL::a0F,lM::S7,lM::V0,0xaaa0fff5aaa0aaa0::S7,lN::V9,[r2,b6,b0,e3,cG,d0],r2::w9::xO,aA::Z0,r0::a15,b6::l8::E1,b6::l8::C3,b6::l8::B0,b6::l8::yW,b6::l8::zG,b6::aG::zG,b6::0xaaaaafafffff0000::yH,b6::lU::yM,b6::0xccc0888088808880::xQ,b6::0xccc4ccc408000800::G1,b6::mA::xO,b6::w9::yH,b6::w9::zY,b6::O1,b6::w9::xR,b6::w9::yA,b6::s8::zZ,b6::s8::J1,b6::s8::c8::gM::oK,b6::g7::C3,b6::g7::dL::tB,b6::g7::P5,b6::g7::c8::0xfcf4fcf4f8f0f8f0::oK,b6::g7::J1,b6::g7::tT,b6::g7::C5,b6::g7::tQ,b6::g7::c8::e3::pY,b6::g7::c8::nK::oK,b6::g7::sP,b6::b0::c8::aI::qA,[b6,b0,c8,aI,bE,d3],[b6,b0,c8,i5,i8,d0],[b6,b0,c8,i5,iT,d0],b6::b0::c8::k7::pR,[b6,b0,c8,k7,bT,c9],[b6,b0,c8,d2,oD,d3],[b6,b0,c8,d2,oE,j3],[b6,b0,c8,d2,oE,d3],[b6,b0,c8,d2,j3,u4],[b6,b0,c8,d2,j3,t8],b6::b0::c8::bS::pD,[b6,b0,c8,gL,l1,d0],b6::b0::c8::gL::pK,[b6,b0,c8,y1,gP,d0],b6::b0::c8::aM::qJ,b6::b0::c8::i8::pK,b6::b0::c8::i8::pO,[b6,b0,c8,i8,f3,i0],[b6,b0,c8,i8,j2],b6::b0::c8::e3::rD,b6::b0::c8::e3::qI,[b6,b0,c8,e3,j3,i0],b6::b0::c8::0xfff5aaa0fff0fff0::oK,b6::b0::c8::0xfff5aaa0fff5fff0::oK,b6::b0::c8::gM::oS,b6::b0::c8::0xfff5fff5fff0aaa0::oK,[b6,b0,c8,bT,c9,u4],b6::b0::c8::bT::pD,b6::b0::c8::0xfff5fff5fff50a00::oK,b6::b0::c8::0xfff5fff5fff5aaa0::oK,b6::b0::aI::i5::qA,[b6,b0,aI,i5,bE,d3],b6::b0::w4::wV,b6::b0::w4::iS::pE,b6::b0::i5::wV,[b6,b0,i5,iT,d0],b6::b0::i5::bE::pE,b6::b0::k7::sP,b6::b0::cT::rZ,b6::b0::gG::sM,b6::b0::o2::tC,b6::b0::o2::wW,b6::b0::fC::tC,b6::b0::y1::wX,b6::b0::i8::pN,[b6,b0,e3,c9,oC,d0],b6::b0::e3::l6::pN,b6::b0::e3::j2::rB,b6::b0::e3::cH::oO,b6::b0::e3::e2::rD,b6::b0::e3::e2::qI,b6::b0::e3::aN::oN,b6::b0::e3::j3::oZ,b6::b0::0xfff5faf0fff5f0f0::oQ,b6::b0::fE::sN,b6::b0::fE::rP,l8::a16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4D:LevelN true b0y 5 b2f:=levelStep_fast (nl:=76) (nx:=b3X) (decHints b0G 178 [0xe5fb9fc9f37fd4f,0xf0cf97f1cf57fd6f,0x79f69f67fd9ff32d,0x7ff6f13f07f117f1,0xf9fe9f77f77f16f5,0xf06f16fe6f77f13f,0xf9f87f16fbc0dfe9,0xc4fa7fd4fb4f089f,0x99fa26f3cfd4fa7f,0xc0bd9fe4fbc084f,0xc0b0bd9fb7f0bb6f,0xff8f0c0b26f0b0b0,0xff4f06f29f0c0cf4,0xc0b67f5c5cfb7f87,0xe0b67fd7fbb09f0,0xb14f0c0cd7f04f0c,0xbbabdbbbbbc7fdbd,0x7f6c6cc7f16fabab,0x62df6c6cabab53f7,0xfaae4f1e55f0eabc,0xbebc7f37f0afaa5c,0xf755febebf5fe7fe,0xd7fe7ff4fe9f755,0x55fbb047f07cf6cf,0x55fbbdc27fbbdcdc,0xf7755f6c6c6b6bbb,0xea3ca0afb7ff9f55,0x3c3c443]) b0C b3T b3V rfl (by decide+kernel)
def b13:=b2e++b2f
theorem b00:LevelN true b0y 5 b13:=LevelN_append b4C b4D
def b02:=toC16 b13
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b01:443=b13.length:=by decide+kernel
def b2g:=[0xfafa::a4Q,0x55505550::a22,0x5a5a5a5a::a4R,s1::a6m,s1::a6n,0xccccc8c8::a4h,aW::a4i,x9::e7::F8,x9::w5::F8,x9::a6o,x9::a4S,x9::a6p,x9::a2T,x9::a3g,0xfff0aaa0::a3D,g3::bH::U9,g3::y7::U9,g3::s2::V9,g3::bU::T1,g3::g8::f1::zW,g3::j8::e4::zR,g3::j8::a2c,g3::jK::a2d,g3::e7::e4::zR,g3::e7::a2d,g3::e7::a2c,g3::a6q,g3::fM::a2c,g3::a6r,g3::z5::a2d,g3::e4::o7::xV,g3::e4::o7::zH,g3::e4::d6::zH,g3::a4T,g3::e4::r2::zH,g3::e4::h0::zH,g3::e4::U9,g3::hI::T1,g3::q4::V9,g3::q7::b6::zJ,g3::q7::b6::rX,g3::o7::V9,g3::o7::U9,g3::aQ::T1,g3::d6::U9,[g3,f1,b6,b0,c8,eD,d0],g3::f1::a2e,[g3,f1,b6,b0,c8,e2,d0],g3::f1::zR,g3::a3g,g3::a22,g3::r2::U9,g3::h0::a0H,g3::h0::U9,g3::b6::s7::yS,g3::b6::s7::rR,g3::a6s,[g3,b6,b0,c8,j9,d2,e2],[g3,b6,b0,c8,j9,d2,j3],g3::a6t,g3::a4U,[g3,b6,b0,c8,d2,e2,t6],[g3,b6,b0,c8,d2,t6],[g3,b6,b0,c8,d2,aN,d0],g3::a1W,g3::a3t,[g3,b6,b0,c8,d2,eF,d0],[g3,b6,b0,c8,y1,f3,d0],[g3,b6,b0,c8,e3,k1,d0],[g3,b6,b0,c8,e3,l2,d0],g3::a6u,[g3,b6,b0,c8,e3,s0,d0],g3::a6v,g3::a4j,g3::b6::b0::e9::sM,g3::b6::b0::e3::tM,g3::b6::b0::e3::xA,cY::a4V,cY::fM::S7,cY::a6w,cY::a3u,0xffffaaa0::a2T,y6::a4S,y6::a2T,y6::a0H,y6::a3D,n9::e7::a2g,n9::e4::o7::xY,n9::e4::a0J,n9::a6x,n9::o7::V5,n9::o7::W6,n9::aR::S8,n9::a2T,n9::a3T,n9::a4h,n9::a3E,n9::a4W,n9::a4k,n9::a0i,n9::a6y,n9::b6::b0::e3::sS,n9::Z0,aO::e7::yD,aO::w5::yD,aO::z5::yD,aO::fN::yD,aO::b6::s7::rK,aO::a0e,aO::b6::b0::wP,bH::a6z,0xa0affff0a0a::a20,aP::a3v,[aP,b6,b0,c8,d2,j2],[aP,b6,b0,c8,d2,j2,e2],aP::a3F,aP::a20,aP::T1,aP::V5,0xf0ffffff0f0::S8,0xf0ffffff0f0::a3v,dR::a3G,dR::a4i,dR::a4l,dR::b6::b0::wZ,iZ::a6A,s2::u5::d6::G0,s2::a6B,s2::a3U,s2::a2T,s2::a22,s2::w2::V9,s2::b6::l8::yH,gT::a3V,gT::a4l,jA::T1,0x5555ffffaaaa::S8,0x555f00000000::a2T,0x5a5a00005a5a::a4R,jB::a22,0xaaaaffff0000::a2S,i3::g8::e4::d6::sB,[i3,g8,d6,b6,b0,e3,c9],i3::g8::a1e,[i3,gW,e4,b6,b0,d2,d0],[i3,bI,e4,b6,b0,d2,d0],i3::bI::b6::b0::pQ,i3::e4::d6::b0::sA,i3::e4::l4::xY,i3::e4::b6::s8::rJ,i3::e4::b6::g7::rJ,i3::d6::a1e,i3::d6::i7::A9,i3::a4i,i3::d6::b6::b0::uV,i3::l4::W6,i3::a3V,i3::bO::a1e,[i3,f1,b6,b0,c9,eD,d0],i3::f1::b6::b0::rQ,i3::f1::b6::b0::xC,i3::f1::b6::b0::rS,i3::f1::b6::b0::rO,i3::i7::A9,i3::b6::g7::rN,i3::a4l,i3::b6::b0::J6,i3::b6::b0::J7,i3::b6::b0::tW,i3::b6::b0::uW,i3::b6::b0::tC,i3::b6::b0::e3::uC,i3::a6A,i3::b6::b0::wZ,jG::a2W,gU::a4V,bU::a2W,bU::a3w,bU::a6C,bU::a3W,bU::b6::b0::c8::vX,cZ::a2W,cZ::a3G,cZ::a4j,cZ::W6,p4::e7::h0::xQ,p4::w5::h0::xQ,p4::l5::V9,p4::a2T,p4::a3g,p4::b6::s7::rR,[p4,b6,b0,c8,d2,t6],[p4,b6,b0,c8,e3,l1,d0],p4::b6::b0::i5::oR,p4::a6D,p4::U9,gV::a2O,0xfff00000aaa0::a4m,g8::j8::e4::F8,[g8,j8,b6,b0,c8,k7,c9],[g8,j8,b6,b0,c8,c9,u4],g8::e7::e4::F8,g8::e7::b6::g7::oV,g8::e4::d6::w2::rT,[g8,e4,d6,b0,c8,d2,l6],g8::a6B,[g8,e4,d6,b0,c8,t2,c9],g8::e4::d6::A5,g8::e4::d6::N2,g8::e4::aF::xP,g8::a4T,g8::e4::b6::s8::rK,g8::e4::a1g,g8::a6m,g8::q7::a2a,g8::q7::b6::zK,g8::d6::aF::xP,g8::d6::f1::yD,g8::d6::i7::yD,[g8,d6,w2,b6,b0,c8,e3],g8::d6::bW::xP,[g8,d6,b6,b0,c8,e3,l6],g8::a3U,g8::d6::b6::b0::wP,g8::a6p,g8::fS::S8,g8::bO::f1::yD,g8::aF::S8,g8::n8::a1g,[g8,f1,b6,b0,c8,c9,cV],[g8,f1,b6,b0,c8,c9,i0],g8::a4n,g8::a3T,g8::a3g,g8::a22,g8::aA::S8,g8::b6::g7::tP,[g8,b6,b0,c8,k7,e3,c9],[g8,b6,b0,c8,cT,d2,c9],g8::a09,g8::a4j,gW::a4V,jH::a2T,bI::a2T,aX::a2T,aX::a3u,aX::a6y,aX::U9,eH::a2i,eH::w5::zW,eH::V9,eI::a2i,eI::a6E,eI::V9,j8::a4X,j8::a6F]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4E:LevelN true b0y 6 b2g:=levelStep_fast (nl:=443) (nx:=b02) (decHints b0G 855 [0xf5bd63df1d00b260,0xdffb00b9b623df8a,0x3b0b23b3b805bf03,0xb2911dfcbcbdb23b,0x1df0e250b0b2808d,0x2df2911dfcbcb91,0x5b6b50660e911dfd,0xf06ff6fe5f59f69f,0x446b0c4506b53f16,0x5f1f3af0c408400c,0x51ff3f6aff7f53f6,0x6c770dab2b53f46b,0xf45f4441f541df1e,0xf6b31f723df63ff3,0x453df6b53f466b04,0xfebffbf6b6ba1f6b,0xf04fac173df84ff8,0xa83df1b783df383d,0xf1b1b09f0b63f24f,0xb6fa5f0c0e0b981d,0xfb1b1b14f750c80c,0x29f0c19ffbfb0e0b,0xb9b1b2b9b0e0b2b,0x4f2b1b1b779b9b0e,0xf7a29f053b3df2b2,0x16b19fb6f9b3df24,0xab6b4dc3df24f7c5,0xf6b46c09f7d3df79,0xa4f94f94f66bab14,0x2df779b9b0e89b81,0xfecfb5fa391df8a7,0xb2b79abb5f1391d,0xb3b6bc6fac6fb5f1,0xb49f1bc5f0b39f66,0xaa9ba10b1bd5f2b1,0xf3ba01b1b779baa7,0xc83dfd5f73bc5f49,0xfebeb447abebabab,0x70eebc6f7391df39,0x253b23b82e7391df,0xc252282552a55cba,0x9b559b9b0e2a0e58,0x2a1b0b2a0e59b0e2,0x5db5adba1e59b52e,0x2e5eb5aeba7ab71e,0x111b1b69f59f0b57,0x9f3c0cffbfb0e8fb,0x2b12be5ff32df3c8,0xb0babab7b7b0e87b,0x9fbb9b9b12b9b9b0,0xb5a59ba11779b9b7,0xb7dfc06b01b559,0x77d05b00b7dfc05b,0x7dfcfcebeb777d0e,0xdf5b1750e70eeb7d,0xb183dfd6f0bb0cb2,0x5b05b1283df48f6,0xf7b7b0e0b7bbbe6f,0x7f7d779b9b22bbf6,0x757811df811df400,0x11df99febebbb7bb,0xb60e9df1febeb8,0xf6a9f431f7dfc05b,0xacf5f6b6b7d05b37,0xffca1f99f6b2c27f,0x6c1f0eac446bc42d,0xc6cbbabbbab3e1d6,0xbb6c6cabab9d27f6,0xd05b0bbbabab9d6c,0xb66ebeb774477667,0x6c6cbbab4476bebe,0xb1e7446cbb6c6c66,0xba9fab6b7fcfcebe,0x76b6b7abeb76bebe,0xe75bb2e793d3df7,0xeeb7d7dfcfcebeb,0x464610cbbb0cb0e7,0xfcebeb554457dfc5,0xbfcafc66570eebfc,0xb0b1e59b52e2a1b0,0x9b3df1e59b52e2a1,0x4477558c50e2a115,0x95eb0e5aeba7ab99,0xb9f3c3b00c57f47f,0xc0c20f1e3b8cb0c,0x1992df0b20f721df,0x1df3bb9f3bc9ff1f,0xf0d9f67f0fe2df72,0x2cfbbc03df5b8f0d,0x1df67f4b67f031f4,0x65a1f077fe1f3b72,0xfdcdc3b3bbb721df,0xb3b3bdcdc721df77,0x7bb77bb0721df0eb,0xbdb2cf3bdbdb3b0e,0xa3b699ff5f811df3,0xeb5aeba1e94473b7,0xa83b55cba23e5eb5,0x82a2e58c250e23b2,0xb440e5db5adba572,0x6b48db83b6b3cdb6,0xf446bdb6b06fdbdb,0x7fb4fd92df0c8a2d,0x87fc4f9a2df8]) b0C b00 b01 rfl (by decide+kernel)
def b2h:=[j8::a4Y,j8::a4Z,j8::a40,j8::a41,j8::kF::S7,j8::a6G,j8::a6H,j8::d6::a2j,j8::b6::G1,j8::b6::s8::J8,j8::a42,j8::a43,j8::a6I,j8::a44,j8::a6J,[j8,b6,b0,c8,c9,d0,gS],[j8,b6,b0,c8,c9,u4,d3],j8::a6K,j8::b6::b0::k7::rM,j8::b6::b0::c9::tZ,[j8,b6,b0,c9,k1,s0,d0],[j8,b6,b0,c9,e2,d0,u4],j8::b6::O0,dB::a3h,dB::a2U,0xa000a00ff000a::a41,0xf555f00000000::a3D,fK::a45,fK::a6L,fK::a6M,e7::a4X,e7::a6F,e7::a4Y,e7::a4Z,e7::a40,e7::hD::X3,e7::a41,e7::bL::X1,e7::q4::a0n,e7::q4::X2,e7::w0::a0n,e7::w0::X1,e7::y9::V4,e7::s3::yM,e7::a6G,e7::a6N,e7::d6::yM,e7::a6H,e7::d6::I4,e7::w1::xQ,e7::aA::S7,e7::h0::yM,e7::a6L,e7::a6O,e7::a6P,e7::a0L,e7::b6::G1,e7::b6::g7::B4,e7::b6::g7::sZ,e7::b6::cQ::rL,e7::a17,[e7,b6,b0,c8,i5,d0,d3],e7::a42,e7::a43,e7::a4o,e7::a44,[e7,b6,b0,c8,c9,nQ,d0],[e7,b6,b0,c8,c9,l2,d3],e7::a6Q,[e7,b6,b0,c8,c9,j2,d3],[e7,b6,b0,c8,c9,cH,d0],e7::a6J,e7::a1i,e7::a6R,e7::a6K,e7::b6::b0::c8::tR,e7::a6M,e7::b6::b0::c8::vY,e7::a18,e7::b6::b0::c8::vZ,e7::b6::b0::c8::wA,e7::a0E,e7::b6::b0::i5::oN,e7::aG::Z7,e7::aG::xQ,e7::lQ::xQ,gX::a6S,gX::a6O,gX::a6P,jM::a40,jQ::a0L,fL::b6::g7::yE,jS::a4o,w5::a0L,w5::b6::cQ::rL,w5::a4o,w5::a1i,w5::a6R,w5::a0E,0xff000a000a000a::a44,fM::a6I,[gZ,l5,b6,b0,c8,q2,d0],gZ::fQ::S7,[dT,b6,b0,c8,l1,h2,d0],dT::a4p,dT::b6::b0::c8::xH,z5::a0L,z5::a17,z5::a6Q,z5::a1i,[dC,b6,b0,c8,j9,j3,d0],[dC,b6,b0,c8,e9,j3,d0],dC::a0E,fN::a0L,fN::a1i,u5::a4X,u5::a4Y,u5::a4Z,u5::o7::X2,u5::a6S,u5::d6::b6::I4,u5::a6N,[u5,d6,b0,c8,e9,c9,d3],u5::l4::T6,u5::a42,u5::a43,u5::a4o,u5::a18,[bJ,b6,b0,c8,j9,d2,l9],[bJ,b6,b0,c8,j9,e3,d0],bJ::a6T,[bJ,b6,b0,c8,e9,e3,d0],bJ::a3t,w6::a22,jX::a2X,jX::a46,hB::a3E,hB::a3n,0x5050505fafafafa::S8,0x505fafa0505fafa::T1,0x50f050f000a000a::a47,0x5af05af00aa00aa::S7,0xa000a00fff0fff0::a48,kA::a3X,e4::bK::a0I,e4::kE::a2b,e4::h4::Y9,e4::s3::a0M,e4::a6U,e4::a6V,e4::z2::xO,e4::z6::Y9,e4::l5::Y9,e4::aE::S6,e4::aE::T7,e4::o7::U4,e4::o7::W1,e4::aQ::xY,e4::d6::aZ::xQ,e4::d6::hT::xQ,e4::a6n,e4::d6::w2::zH,e4::a6W,e4::d6::a2n,e4::d6::bR::xP,e4::d6::a0M,e4::a6X,e4::d6::a2o,[e4,d6,b0,c8,cC,d2,d3],e4::d6::Z5,e4::d6::b0::Q2,e4::d6::a0o,e4::d6::a2p,[e4,d6,b0,c8,d2,c9,cU],[e4,d6,b0,c8,d2,c9,fI],e4::d6::b0::J1,e4::d6::a0N,e4::d6::Y3,e4::d6::a2q,e4::d6::a2r,e4::d6::a2s,e4::d6::K3,e4::d6::b0::cC::rX,e4::d6::a2t,e4::d6::W2,e4::d6::b0::I8,e4::d6::a1k,[e4,d6,b0,d2,c9,e2,d3],e4::d6::b0::Q5,e4::d6::b0::G9,e4::d6::W1,a6k,e4::d6::b0::t2::rM,e4::d6::U2,e4::hR::S6,a81,[e4,l4,b0,c8,iQ,c9,d0],e4::l4::S9,e4::l4::T7,e4::l4::W1,e4::cM::S6,e4::aR::T7,e4::aZ::xQ,e4::a6Y,e4::f1::a0p,e4::f1::U0,e4::f1::yI,e4::a1a,e4::r2::W1,e4::aA::S6,e4::aA::T7,e4::h0::W1,e4::r0::W1,e4::b6::s8::yC,e4::b6::s8::xS,e4::a6Z,e4::a60,e4::b6::mD::xO,e4::a61,e4::a3F,e4::a3t,e4::a4r,e4::a3h,[e4,b6,b0,c8,bT,c9,d0],e4::b6::b0::s9::rO,e4::a49,e4::b6::b0::k7::rZ,e4::b6::b0::aD::rX,[e4,b6,b0,d2,dQ,d0,d3],e4::b6::b0::G9,e4::b6::b0::d2::vY,e4::b6::b0::d2::wT,e4::b6::b0::d2::vZ,[e4,b6,b0,d2,e2,cI,d0],[e4,b6,b0,d2,e2,d0,fI],[e4,b6,b0,d2,e2,d0,gS],[e4,b6,b0,d2,e2,u4,d3],e4::b6::b0::d2::wA,e4::a3o,e4::a4s,e4::a5a,e4::a62,e4::a5b,e4::aG::T7,eK::a5c,eK::a4q,eK::a3X,0xa0a0a0aa0a0a0a0::a5d,eL::a5c,kB::a3u,kB::a63,hE::a3u,hE::a2N,hE::a21,bK::a20,bK::a2O]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4F:LevelN true b0y 6 b2h:=levelStep_fast (nl:=443) (nx:=b02) (decHints b0G 988 [0xb6b2df5afcbba2df,0x2df87fe4f26ff4f6,0xfcb3d16f66b4cb1b,0x7f0b4fc4fc23dff9,0xbc9dbc093df0ebc9,0xf9dd4f97fbce9f2e,0xc97fbc993dfb9fa7,0x653b26faa3df3b2,0x2c3df4cf64c53df,0x3dfeb3dfe4f2c3cf,0xf1c3df40f4fa7f0c,0xc5d6426f6b4cf0b4,0xa5e4ff4f2cd4f66f,0xfa555ca1e55d55c5,0xb3b6b794fe4f66c4,0xf6cf05cf6b0b7f06,0x4bc0df3cbb3b40c7,0xb8cf8cf572df0c3c,0xcb46bcb6b8cf46bc,0x72df0c2dfcbbc240,0xbccb9cf3c49cfcb1,0xfcbcbdb2cb6bcbcb,0xdfdb82db28cb101d,0xbb372dfcb0b0b172,0xbdb23b0b8cf0b13f,0xb2db283b201dfcbc,0xdf0bbb572df0b3b3,0xbbbbc0df0c0cbc0,0x44672df0b0cbc0df,0xb0b472df972df0b,0x8db0e03cdb2e09cf,0x83bbc3cdbdb3b3b2,0x82400b3c2288db8,0x55cba25972df40c4,0xbdb3b3b0b8282a8a,0xe3bdbdbbc3bbc9dd,0x772df2bc621dfbb0,0xc491df0cdbdb3b3b,0xe0bdb3bcb3b3b0b0,0xb772dfdb0b3b3b0,0x2a83b55cba253b0b,0xd1dfcbcbdb23b23b,0x3d6b3c23b2db83b1,0xb0408cb003b3c3b8,0xa55cba251af3ccbc,0x3df420bcb00b82a8,0x42301df0572df0b,0xc4c0df8bb291df3c,0x4c0df80c4c0df3c3,0x1df80b0b86e1df3c,0x1f261df86b79f86e,0xf83d1af772df0b3,0x80c3ce0fe0f3c3ce,0xa71df80b0b8a71df,0x86b6b3c3c6b440b8,0x8bb80b0b820fbb6b,0x3ba72df0d1df44bb,0x2db83b9bfcbcbdb2,0xa8a55cba250b3b0e,0xb6b0c5b05b3b0b82,0x5f0e9b8c9b1e5aac,0x2df03bc72dfdb4da,0x8282a2e58c252228,0x6282a2e58c25220b,0xb82a2e58c252280,0xc3ce0f83c8820b46,0x71df80c3ce0fe0f3,0xb8a71df80b0b8a,0x9b9b22063d0bb8c0,0x79b9b220b1b29b55,0xb29b559b9b0e29b7,0xf482df3de0f6b0b1,0x9b1b3d779b9b3de0,0x1b9b382df582df9b,0xa0e59b221b1b9b9b,0x1b2a0e59b220b1b2,0xcf1acf16b3bacf0b,0xf13f5bbc0df5b3bb,0xf1b0604033bacfbc,0xb1bb779b9bbb4c0d,0xdf10e9bbcfccf9b9,0xfa82dfa82df71f32,0x62b6b41b6b4982d,0x50e2a80bac5b82df,0x500558c50e2a558c,0x6b62a8a55cba00ac,0x2fe9fdb9cf1f16f1,0xfe82df101dfcb9c6,0xbcabbc6c6cbc4df9,0xdfabab6c6cababbc,0x2df28fc9fabab192,0x2dfdcf73f992dfe9,0xaa7b5f392dfdcf39,0x592df01f4ea203df,0x2df113fabf1f0f3f,0xf3b892df00b8cf69,0x92df73f201df3b97,0xa2df01a2df223dfb,0xcf00bbc0df0bb4f2,0xf36f2aff82df36fd,0xc00661dcbcb0c92d,0x73fe92df2a2df0c0,0xab6aff1fc4f1a2df,0x82dfb13dfc82dfab,0xdf092df73f0b87fd,0x392df792df2afca2,0xf8b2df892df3b2df,0xcf0a2dfd72dfa92d,0xa2df36f0b2df2afa,0xac01d021f3aff1fe,0xa2df001d1d0c23df,0x192df57f8a2dfac9,0xaf4af0650c53dfab,0x66a52ca1e52c5665,0x1dac5b1d5b53f5af,0xb2df21fac0b2df1d,0x92df3aff1f592df3,0xf1893dfa7f3bf1f4,0xb4b2df1d4f5c4b2d,0xf08f1e93df491df3,0xf3b3cf3b08f2621d,0xba3df4c0dfbb1d1d,0x2bea3dfe0f3ddcf1,0x3b6b0b3df00b92df,0xf09a3df3b6b7003c,0x3df6b1c3df00c92d,0x2dfd92df0aa3df0c,0xf73f816b4cb00c6b,0x91df2301dff1f826,0xf16bf7f6b392df12,0xe4f2a2df84cf1a2d,0x61df4b2dff1f1f4f,0xb08ff1f0bcc3df12,0x36f5af7bc3dfab46,0xf6bcf1df8b2df6af,0xecf20d1df9bffa2d,0x51f060e07af6b7af,0x51f649]) b0C b00 b01 rfl (by decide+kernel)
def b2i:=[hF::a2X,hF::a2N,bL::s3::V3,bL::s3::xO,0xf050f050a000a00::S7,kG::b6::b0::vH,kH::S7,kH::a2U,h4::a3U,h4::a4n,h4::a22,[h4,b6,b0,c8,k7,d2,d3],[h4,b6,b0,c8,aD,d2,d0],[h4,b6,b0,c8,aT,d2,d0],h4::a09,eN::a2X,eN::a23,q4::a3w,q4::a27,[q4,b6,b0,c8,d2,i0,d3],q4::a2v,q4::b6::b0::mP::oK,0xf0f0a0affff0000::T1,i6::a22,i6::a5e,i6::a3D,w0::a5f,w0::d6::X5,[w0,b6,b0,c8,iP,c9,d0],w0::a2v,y9::a6W,y9::a4r,0xf0f5a5a0f0f5a5a::T3,0x4444404044444040::Z2,s3::a5g,s3::iC::E3,s3::a64,s3::g7::c8::nC::oK,s3::a0q,z2::a5h,a6V,z2::V3,y2::z6::V3,y2::d6::h0::yV,y2::a65,y2::a66,y2::w2::V3,0x4c4c4c4c0c0c4c4c::a67,kU::a68,q7::l5::b6::yO,q7::a65,q7::a66,q7::a68,q7::a67,q7::b6::bR::xO,q7::b6::dH::xO,q7::b6::W3,q7::b6::Y5,q7::b6::E6,q7::b6::yN,q7::b6::a0O,q7::b6::B5,q7::b6::a1m,q7::b6::yG,0x50505050a0a0a0a0::a3V,0x5050a0a05050a0a0::a69,0x5550555000000000::a4m,0x5550555055500000::a3h,z6::a3U,z6::w7::V5,z6::a22,z6::a7a,l5::a3U,l5::a4n,l5::a3g,l5::a22,l5::a09,[l5,b6,b0,c8,e3,q2,d0],l5::a7a,[u8,lE,b6,b0,o2,d2,d0],u8::b6::eU::xV,u8::b6::b0::dW::rR,[u8,b6,b0,c8,s9,d0],u8::a5i,fQ::a2O,aE::a3Y,aE::V5,aE::a2O,aE::a2Y,o7::a4t,o7::a3o,o7::Z2,hQ::a23,kX::a2Z,kX::T1,aQ::a23,aQ::W6,d6::a7b,d6::lB::S6,d6::aF::W0,d6::a6Y,d6::n8::a0J,d6::w7::a0i,d6::w7::a0J,d6::a7c,d6::a3T,d6::a3g,d6::f1::W7,d6::i7::a0P,d6::a7d,d6::a7e,d6::i7::W7,d6::a5e,d6::0xaaa0fff0fff0fff0::S7,d6::w2::U9,d6::bW::T8,d6::h0::b6::bY::rK,d6::h0::E3,d6::r0::a0N,d6::b6::l8::B1,d6::b6::l8::F6,d6::b6::l8::A5,d6::b6::bR::A5,d6::b6::hZ::rT,d6::a5g,d6::b6::b0::dW::tB,d6::b6::b0::cA::rZ,[d6,b6,b0,c8,fA,d2,d3],[d6,b6,b0,c8,cB,e3,c9],d6::b6::b0::c8::vR,d6::b6::b0::c8::uQ,d6::a6t,d6::b6::b0::J1,[d6,b6,b0,c8,d2,cE,d3],[d6,b6,b0,c8,d2,iW,d3],[d6,b6,b0,c8,d2,h2,d3],[d6,b6,b0,c8,d2,r4,d3],[d6,b6,b0,c8,d2,l7,d3],d6::a1W,[d6,b6,b0,c8,t2,e2,d3],d6::a3D,d6::a7f,d6::a4m,d6::a11,d6::a3h,[d6,b6,b0,c8,i8,c9,d3],[d6,b6,b0,c8,e3,l1,d3],[d6,b6,b0,c8,e3,c9,l2],[d6,b6,b0,c8,e3,c9,bG],[d6,b6,b0,c8,e3,c9,cU],[d6,b6,b0,c8,e3,f3,d3],d6::b6::b0::c8::sP,[d6,b6,b0,c8,0xfff5fff5aaa0aaa0,c9,d0],d6::a7g,d6::b6::O5,d6::b6::b0::w4::rN,[d6,b6,b0,w4,iS,c9,d0],d6::b6::O6,d6::a7h,d6::a7i,d6::b6::b0::i9::rZ,d6::b6::b0::dX::rN,d6::a7j,[d6,b6,b0,e3,c9,e2,d3],d6::a7k,d6::a3o,d6::Z0,d6::a7l,d6::g7::zC,d6::a0q,d6::cQ::U6,[d6,b0,c8,j9,e9,e3,c9],d6::b0::c8::e9::pU,d6::b0::c8::e9::rZ,d6::a16,d6::b0::c8::e9::uV,d6::a4u,[d6,b0,c8,d2,u6,d3],d6::a0K,d6::a5j,d6::b0::c8::eB::uY,d6::b0::i9::yT,d6::b0::i9::e9::vX,d6::a7m,d6::a7n,hR::a2O,l4::a2T,l4::a4P,l4::a7o,l4::a3h,a82,l4::a2Y,l4::a3o,l4::a29,w1::a4v,w1::a1g,w1::b6::b0::dL::rK,w1::a24,w1::a3c,w1::T4,w1::W0,a7b,cM::a2S,cM::a20,cM::a2O,0x55555a5a55555a5a::S6,aR::fW::a0H,[aR,b6,b0,c8,d2,c9,l7],aR::a21,aR::a0H,aR::a3Y,aR::a2Y,dU::b6::b0::bZ::rR,[hS,b6,b0,c8,d2,c9,q2],hS::a21,fS::a21,z4::a4v,[z4,b6,b0,c8,s9,c9],z4::a0H,0x555f0000000f0000::a22,eQ::bO::S7,eQ::a4n,eQ::a3g,bO::a7c,bO::a3T,bO::a3g,bO::a7p,aZ::a3H,bA::a2T,a6l,bA::a2U,0x55ff50fa55ff50fa::S7,hT::a4w,eR::a5k,0x5f5f5a5a5f5f5a5a::T3,aF::a28,n8::a60,n8::a49,w7::w2::a0I,w7::a7q,w7::a7r,w7::b6::b0::I8,lC::a3d,fT::b6::b0::rU,0xa5a5a5a5aaaaaaaa::S6,lG::a3n,lG::T3,0xaa00ff55aa00aa00::S7,lI::a22,hX::a3h,hX::a2U,f1::0xaaa0aaa0ffffaaa0::S7,f1::0xaaa0ffff00000000::S7,f1::0xaaa0ffffaaa0aaa0::S7,f1::a4x,f1::a7s]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4G:LevelN true b0y 6 b2i:=levelStep_fast (nl:=443) (nx:=b02) (decHints b0G 1233 [0xdfdb59cab60cb2df,0xf6cdb4b4b9c6c172,0xdb2dfdb05f6cfb2d,0x7b0e4b7b7bdb6c4b,0xa665c5cba555c500,0x31f6cba555c500cb,0x6b6b71bc1fa1ffcf,0xbfcfabebeb76b0e7,0xf0b2c2df2c2dfabe,0x3c2df3c2df4d3b9c,0x1e60c3ccbacba1e0,0xbfb0e8fb770c7cba,0xfcbacba1e050577f,0x2a29b9b227750513,0xd0b8cbeb9b9baa1e,0x2df9c180dfe83df4,0xb8224b282101df6c,0xf4b0b0bbc2df0b8c,0xfcbac2df4b4bdb2d,0x2cb101df9c4bfb2d,0xdbcb05fdb82cb2db,0x9c0b0bcb8cb101df,0xc2df9c2df101dfdb,0xccbcbdbdb6cdbdba,0x4ddcdbdb101df6cd,0x6cbc372df5e2dfbc,0x6e2df7e2dfabab1e,0xfabab8e2df0eabbc,0xabbcbcabab1e6cd9,0xdf67fabab9e2df1e,0x9be2dfda1df692f2,0x6de2dfbe2dfce2df,0xdfde2df18f70f2df,0xf9bf18ffe2df93f2,0x7f2df4f2df66541d,0x5f2dff2f7a65f2df,0xa606a1df0609bf06,0xa6ca6ca60541df09,0x70ea701faa0fa99a,0xab9f2f7f2df99aa7,0xabab99aa01faada7,0xb2eebab6a8b9e2df,0x75f2dfabcc6f2dfa,0x5b006b05b7ab991e,0xdfc03df413dfcaf0,0xdf1643df8f2df9f2,0xdfa73dfcb3df4be2,0xf6c3df9f2dfac273,0xc0df9af613df283d,0xdfdb3df650053df1,0xdc6b77ac373df163,0xcdcbb4e6b7a3df6b,0xdf45bbdc9afbb00d,0x6b06b107d5b8c3,0x46900a4e1df1e00c,0x2b0b2bcf2df392df,0xb0bfbd83df2e2bfb,0xcaaffbfb0b0bdcf0,0xaf9f73df44bcf0c0,0xf4cf2df49083df4a,0x2df8a1df4ef2dfaa,0x59b51e2a2c6fabcf,0xdf492df2b10b1b1e,0xb0bc2f0b0bfbaff2,0x2b0cc2ffb2bfbfb0,0x9a00103df592df2b,0xa003dfaacc2dfa9a,0x23df5b63f103df0e,0xab8e2df7e2df28f6,0x13f5f2dff1fcc3df,0xb0b05bce2dffb00b,0x3fde2dff1f543df2,0xe0df603df0241df1,0x665603df6b153df3,0xb63df9f2df703df0,0x773df6903df803df,0xcb73df903dfa63df,0x63df6ba03df5baca,0x331fa63df6b75b61,0xf183b3b2232f03df,0xc0df3b4d4b3b11ba,0x93f543df5b093f1b,0x63dfb03df892df2b,0xb110b03df0803dfb,0xb992df0b0b7b2b2,0xdbbc03df7b7b110b,0x201df703dfc63df4,0xb13f7af05b00b4d,0x92df0b42b643df01,0x3f0b2bbb413df0be,0xdf313df0bb613df7,0xb1a2df2b475b0572,0xb3c783df2ba13df0,0x883df2e2bfb2b0b2,0xb0b0bb92df0b0bfb,0x82df0c0c313dffbf,0x6bfb3df13f2af2b3,0xdf7c2df3b3b005b6,0x8f2df803df00f243,0xc2df403df6bd6f6b,0x23df0c92df023dfd,0x3df9af113dfb7f03,0xf813df213df17fe0,0x76b663df6bfcfa9,0xf983df2cf013df3b,0xfe63df2cf913df5c,0x48f013dfa13dfca,0xaf0113dfbc0df3c0,0xf500213df36f38fa,0x43df2b7b2b11173d,0xb0b7b12b442b2b46,0xdf7b7b0b0be92df0,0x3df273df511bb513,0xdf273df5413df46c,0xb7b0b11513df47c3,0xb0b7b10e0b743df0,0xdf7b7b110b0b73f0,0x3df373df511bb713,0xdfe73df5613df48c,0x2bdf1df713df4ac3,0xdf5573df5113ff1f,0xf4a13df44d3df673,0xf4773df301df813d,0xaba83df873df6b31,0xf13f343df8c2df0e,0xdf583dfcf2df903d,0x2df503dfb83dfb03,0xfd03df13f603dfec,0x13f13f913df13f13,0x3b23b2db23b201df,0x3b3b8cb201dfdbcb,0xa03df201dfdbdb0b,0xabbb3b3bdbdb3b4d,0xf13dfbb3b3b201df,0xb0b10b0b123df3b,0x5b005b00bc13df0,0xb38ff1f0b5b00b0,0xdfed3df4e0b443df,0x92dfe72df0c0bd13,0xc0b0b0c123df0bb,0x3df023df38f482df,0xb12b42b2b47b2b22,0xc2df0bbbcaf0b0e7,0x1e02b7b2b110b0b2,0xa105b11baf17b5b,0xdf6caf0a73df105b,0xdf9b73dfb73dff13,0xdf67cd73df38fc73,0xf76b06b63c3df563,0x163df63b76cf3b00,0x1f363df6b7263df6,0xb8af4b463df9ab43,0x4d4b3b22113b3b05,0x5b087b5b05b05b3b,0x5bfb8fb5b005b12b,0xabbb005b0edb3c5b,0x3df0723df3af2b00,0xbfb2b1559b5a9b72,0xfb88ca0df88fb2b2,0xaf21f2b3cca0dffb,0x7b10e06bdaf472bd,0x6b1e00c006bfe2df,0x7b0e12b00a3e1df0,0xdfbbca0df7b7b0e8,0x1df923dfeafac473,0xdf0923df0923df8a,0x5a23df6b253dfa23,0x2df0e01db23df006,0xdfe23df55733dfbd,0x33df4af233dffc2,0x55c00133df0c42df,0xe7600550b80e2a2e,0xb69e2df0b7eba221,0xf7bab621df9e2dfa,0xb36b18f8146b7f2d,0x2df7b2543df0b3b4,0xb3f2df643df46b2f,0x43df46bae2df7b26,0x7b7b0b10e87b1e77,0xaccbac0e5fb58a77,0xbfb2bfbcb0e2fbcb,0x8220f5520fcb00a2,0xdf1d5b973df0b8bb,0xf5b00fac5d0df4e2,0xb773b2e2dfdb843d,0xeaf43e2df000f3b6,0x6b6b06b943df]) b0C b00 b01 rfl (by decide+kernel)
def b2j:=[f1::a7t,f1::X1,f1::a7u,f1::a7v,f1::a5l,f1::a7w,f1::a4y,f1::a5m,[f1,b6,b0,c8,c9,nU,d0],[f1,b6,b0,c8,c9,nX,d0],[f1,b6,b0,c8,c9,0xffffaaa0aaa0aaa0,d0],f1::a4p,f1::a5n,f1::a7x,f1::a7y,f1::a7z,[f1,b6,b0,c8,c9,d0,0xffffffff555f0000],[f1,b6,b0,c8,c9,d0,0xffffffffffffaaa0],f1::a5o,[f1,b6,b0,c8,c9,cV,d3],f1::a7A,[f1,b6,b0,c8,eD,d0,d3],f1::a4z,f1::a5p,f1::a13,f1::a0F,[f1,b6,b0,c9,eD,e2,d0],f1::b6::b0::H0,f1::b6::b0::A1,f1::a14,[f1,b6,b0,c9,e2,d0,cV],f1::b6::b0::B7,f1::b6::b0::H1,f1::V4,f1::b0::c8::cD::sE,f1::b0::c8::j9::sE,f1::b0::c8::e9::sG,[f1,b0,c8,e9,c9,eD,d0],f1::b0::c8::e9::rQ,f1::b0::c8::e9::xC,f1::b0::c8::e9::rS,f1::a4A,f1::Z1,f1::b0::c8::R4,f1::b0::e9::sC,a4P,bB::a2U,dF::a4x,dF::S7,i7::w2::S7,i7::a4w,i7::a3Z,i7::a30,i7::a5m,[i7,b6,b0,c8,c9,0xffffaaa0fffffff0,d0],i7::a31,i7::a3I,i7::a3H,i7::a4B,i7::a2U,a7d,a7e,0xaaa0fff0aaa0aaa0::S7,fV::a3Z,k6::a3t,w2::a6s,[w2,b6,b0,c8,d2,iW,d0],w2::a6v,bW::a3i,0xaaaa0a0affff0000::a2N,lN::T1,fW::a7B,r2::a3F,r2::a6z,r2::a3o,r2::a5b,r2::Z2,r2::a7C,0xaaaaa0a0f0f0f0f0::a2N,lO::a2N,lO::a2Z,a8t,aA::a21,aA::a3Y,aA::a3W,aA::a2O,aA::a2Y,aA::a2P,h0::a7D,h0::b6::g7::dL::rK,h0::a3h,h0::a3o,h0::a7E,h0::g7::xW,h0::a0q,h0::a4u,h0::a5j,dV::a2Z,dV::W4,r0::a3F,r0::a2Z,r0::a3t,r0::a4r,r0::a3h,r0::a3o,r0::a32,r0::a4C,r0::b0::c8::mV::rJ,r0::a7F,b6::fX::T4,b6::l8::a1u,b6::l8::b0::cA::rK,b6::l8::T4,[b6,l8,b0,c8,d2,h2,d3],b6::l8::a0N,b6::l8::U8,b6::l8::Y3,b6::l8::W0,b6::l8::a2q,b6::l8::S9,b6::l8::a2r,b6::aG::Y3,b6::aG::S9,b6::aG::U2,b6::0xaaaaafafaaaa0000::U4,b6::eU::T4,b6::eU::zI,b6::0xaaaafafaaaaa0000::S6,b6::0xaaaafafaaaaaf0f0::S6,b6::0xaf05af05aa00aa00::xQ,b6::0xafafaaaaffff0000::xV,b6::0xc4c4c4c400000000::a0M,b6::0xc4c4c4c480808080::U1,b6::0xc8c8c8c888888888::U1,b6::lX::yM,b6::0xccc0ccc088808880::yM,b6::0xcccc4c4c0c0c0c0c::a0r,b6::w9::T9,b6::w9::xO,b6::0xccccc8c8c8c8c8c8::xO,b6::mB::xO,b6::mB::yP,b6::s7::c8::cD::oR,b6::s7::J3,a4h,b6::s7::yO,b6::s7::xR,b6::s7::yN,b6::s7::yA,b6::0xccccc8c8cccccccc::xO,b6::s8::Y6,b6::s8::T0,b6::s8::X6,b6::s8::xR,a7D,b6::g7::zM,b6::a64,b6::g7::a2D,b6::a7l,b6::g7::zZ,b6::a7E,b6::g7::V6,b6::g7::X6,b6::g7::a1v,b6::g7::xW,b6::g7::B3,b6::g7::E5,b6::g7::yP,b6::g7::zY,b6::g7::c8::iP::oK,b6::g7::G7,b6::g7::a0Q,b6::g7::a1w,b6::g7::K2,b6::g7::yA,b6::cQ::zZ,b6::cQ::xR,b6::dK::xR,b6::b0::eZ::J2,b6::b0::0xf0f00f0fffff0000::rR,b6::b0::dW::B3,b6::b0::dW::o2::rU,[b6,b0,bZ,c8,d2,gP,d0],b6::b0::bZ::R6,b6::b0::bZ::d2::wX,b6::b0::0xf0f0a0a0ffff0000::xW,b6::b0::mN::R6,b6::b0::dL::B3,b6::b0::cA::J7,b6::b0::cA::fC::rJ,b6::b0::c8::s9::tN,b6::b0::c8::s9::wK,b6::b0::c8::s9::pT,b6::b0::c8::s9::oQ,b6::b0::c8::0xf0fff0faf0fff0f0::oQ,[b6,b0,c8,cC,k7,d2,d3],[b6,b0,c8,cC,d2,cI,d0],b6::b0::c8::0xf5f5a0a0f0f0f0f0::rJ,b6::b0::c8::iJ::sF,b6::b0::c8::aI::uQ,b6::b0::c8::aI::oW,b6::b0::c8::aI::rN,b6::b0::c8::aI::wF,b6::b0::c8::w4::uF,b6::b0::c8::i5::uF,b6::b0::c8::i5::uL,[b6,b0,c8,i5,bE,d0,d3],b6::b0::c8::0xf5f5f0f0ffff0000::oR,[b6,b0,c8,k7,0xf5fff5ff000a000a,c9,d0],[b6,b0,c8,k7,d2,c9,q2],b6::b0::c8::k7::xI,[b6,b0,c8,k7,d2,c9,fI],a8u,b6::b0::c8::k7::wB,b6::b0::c8::k7::rZ,b6::b0::c8::k7::uV,[b6,b0,c8,k7,iU,c9,d3],b6::b0::c8::cT::sA,a8v,b6::b0::c8::aD::rX,b6::b0::c8::aD::rN,[b6,b0,c8,aD,0xfff5fff5fff5ff00,c9,d0],b6::b0::c8::0xf5f5f5f5f5f5a0a0::rJ,b6::b0::c8::0xf5f5f5f5ffff0000::rJ,b6::b0::c8::mS::oK,b6::b0::c8::0xfa50fa50ff00ff00::oK,[b6,b0,c8,cD,d2,t6],b6::b0::c8::cD::tF,b6::b0::c8::0xfafa0a0afafa0000::rJ,b6::b0::c8::0xfafa0a0affff0000::rJ,b6::b0::c8::iK::rU,b6::b0::c8::0xfafaaaaafafa0000::rU,b6::b0::c8::gF::rN,[b6,b0,c8,j9,mW,d2,c9],[b6,b0,c8,j9,d2,nM],[b6,b0,c8,j9,d2,c9,u4],b6::b0::c8::j9::tX,[b6,b0,c8,j9,d2,c9,oJ],[b6,b0,c8,j9,d2,j3,l9],[b6,b0,c8,j9,e3,l1,c9],[b6,b0,c8,j9,e3,c9,i0],b6::b0::c8::j9::wW,b6::b0::c8::0xfafafafa00000a0a::rJ,b6::b0::c8::gG::rX,b6::b0::c8::gG::rN,b6::b0::c8::0xfafafafa0a0a0000::rJ,b6::b0::c8::mU::rJ,b6::b0::c8::mU::tX,b6::b0::c8::o2::tF,a83,b6::b0::c8::aT::rX,b6::b0::c8::aT::tF,b6::b0::c8::aT::rN,b6::b0::c8::e9::tW,b6::b0::c8::e9::uW,b6::b0::c8::e9::tC]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4H:LevelN true b0y 6 b2j:=levelStep_fast (nl:=443) (nx:=b02) (decHints b0G 1299 [0x3b8d2df0ebcc62df,0xbc953df6c2dfbc3b,0xdf703dfbcbca53df,0xdf77fb43df27fc43,0x3df0662c703dfb23,0x6ffafe53df6bf4,0x53dfeaf153df6abb,0xb06a6b06b06a06b2,0xe43df66b0d53df6,0x333dfeafeafd23df,0xf0653df02cd43df,0x53dfb43dff53df00,0xaf40f53df06b0e07,0xdd2dfa556e43df65,0xed2dfa55660d2dfa,0x666b6b551d2dfa44,0x6a063df0e6b053df,0xafd2dfa55353df6b,0xdf6bfaf66552d2df,0x3df2cc43dfc1f653,0x33df0e6b033dfa75,0xa23df653df0e2df4,0xfa33df133df943df,0xdf603df753df3d2d,0x6639f353dfe3fa43,0x82dfb53df5606b6b,0x953dfac6547f5659,0xf533df233df0652c,0x1cf853df6b6b1e2d,0xb6be53df6b556b6b,0xf53dfa53df341df6,0x66000e52c662ca6b,0xdf00cd2df633df00,0x2df463df4d2dfb33,0xdfb1f037f263dfea,0x33df06b6b066b363,0x2dfc33df00ad2df8,0x6b6bfa2df763df5d,0x65a63df5bac573df,0x3df5b6605bb73df0,0xe63dfac673df5ba7,0x6b6b5bf63df773df,0xb2dfc73df4a4f48f,0x3df51dc63df00ac0,0xdf873df5b663dfd7,0xf9d2df933df66e63,0xd2dfd33df07f843d,0xd1d04f873dfacac6,0xb1d1dac1d66cbac1,0xcd73dfacc73df5b5,0xbbbdcdc00dcdc00a,0x6026b2bfa3df640b,0xb283df7bcb0e27b0,0x383dff7f2b12b0bc,0x3df559b59badafab,0x3df3b2df2b2b0248,0xf03df1583df94458,0x6b77ec3df3bb93df,0x3df31f103df7000f,0xaf1811bb87b84d72,0xbdb4dbbbb4d7b7bb,0xbdb3b4dbb4dab4dd,0x41df2b4abbb3b3bd,0xbb00a441df000c04,0x83df2bda3df4c0df,0x3dfe0f3d11b6bba6,0xf3b3c03b3c002bfa,0xf3b6b70070d3d,0x1f4ff2df76b943df,0x3df3b0b010b1bab3,0x5b0783df3b0b78,0xf6af0c0b972df93f,0xdf2df8b2df2ba83d,0x60783df93fb83df,0xa83df06663df950c,0x2dfecf983dfb83df,0xdf9bfc83df2b0ba7,0x6963df0d1df56863,0xfc1ba2bc83df574,0xd75a44fcfc2d2d7d,0x7d60201b601e2d7,0x887787b1e55c52a0,0xd9c4b777b7b772b1,0xb24b3b4d9c25c3b4,0xfdbcbcb3bcb3b4d3,0xdbcbcbdbcbcb060d,0xdb0c2dfdbcbd93df,0x3bdb4d1edbbcbc0c,0xdfdcdb6cdc6cdb3b,0xdf393df693df2483,0x2dfcb2822cb22051,0xf80bcb8cb593dfb7,0x2822522a0b0b493d,0x9b2e29b0b81e58c5,0xe1b1e89b0b1b779b,0x2a0b1b779b89b9b0,0xb50e2a0b8558c50e,0x559b50e2a0b1b559,0xb1b0b0b0e89b0b1b,0xb1b1b779b89b9b1,0x571e5eb755aeba1b,0x5280e252ab6f7557,0xeb0e5aeba0b8558c,0x5f509f7571e5eb55,0xc32b1b559b50e2ac,0xb3793df4d3b3b4db,0xbcbcdbdb893df4d3,0xabbb3b3bdbdb3b3b,0xfbb7b7bbb3b3b4d,0x9d1e77b7bf03df1e,0xcb9dcb3c3b3b0ecb,0x4d23b4d20c0ccbbc,0xb0e2451df3b4d23b,0xb3bcbc93dfc72dfc,0x4d30b0bf93df0b83,0xbc93dfbc3b953df2,0x887babe93df4d3b3,0xb7bbaf10b1e188bb,0x1184dbb18bb4d817,0xe7bbaf11e0b7b0b,0xb4dbb1b93dfbb4d1,0xb0b7be6f0e1bc1b,0xf0b0e7b1e10b0bbb,0xb0b3c2df0bbb2a3d,0x7b7b0e11e87b1e10,0x7b7b811881abab18,0xb0b772dfbb08fab,0xa3dfbbab2e7bab11,0xe23b22db5e1abab4,0xa3df3b8dbcb223b0,0xbcdbdb0b3b3b8cb3,0x3b3bdbdb0e3b4dbc,0x3dfbb3b3b40fabbb,0xab2a3df4d0a3dfa5,0x491dfb43dfdbdbab,0xbdbdb3b3bbb2a3df,0x4a3dfbbab3b3bdbb,0x1a3df3b491dfabab,0x43dfdcdc3bbb3b3b,0xbbdcdcbbbb621dfc,0xbb621df3b3b621df,0xbab4a3dfabbbabab,0xba0b81e58c50e2ab,0x55ab1e5db3b3b5ad,0xdb1d1dfd43dfdbdb,0x57b5858a773b3bdb,0xb06b8c06b45b05b5,0xb805bb93df4c2df0,0x3c0df3e00c056465,0xa3c0df00c02df6ba,0xae0f00ae0f3e03c0,0xba75b5b005b7eb5b,0x106280800775b7ae,0x7bbb6a3dfbb4c3df,0xf110e7b2b882b0b8,0xb440e10e2bbb5a3d,0x6a3df63b45a3df93,0xf4cb8c3dfcb6c3df,0xf6a3df47a3df5a3d,0x12b7b7b0e87b8a3d,0x1bc3df4e011bbc2f,0xcc3df09a3dfbc3df,0x5acba00603b606,0xcb002fb6b3d0e55c,0xb8558c50e2a00fb,0xa0b4905b00600602,0x3df0b844558c50e2,0xf211fa3dfea3df79,0xfbb3dfc93df5b82d,0xdf91dc3df147fc3d,0xb001b6001b604dc3,0x1b60fc3df1fa3df6,0x660703b08e0f3d8,0xb7d7f3b0023df066,6]) b0C b00 b01 rfl (by decide+kernel)
def b2k:=[b6::b0::c8::e9::wW,b6::b0::c8::mW::rJ,b6::b0::c8::0xff00fa50ff00fa50::oK,[b6,b0,c8,d2,c9,dP,u4],[b6,b0,c8,d2,c9,0xffff0a0af0f00000,d0],[b6,b0,c8,d2,c9,l2,0xffffaaaaf0f0f0f0],[b6,b0,c8,d2,c9,0xfffff5f50000f0f0,d0],a4W,[b6,b0,c8,d2,c9,0xfffffafa00000a0a,d0],[b6,b0,c8,d2,c9,oC,d0],[b6,b0,c8,d2,c9,oD,d0],[b6,b0,c8,d2,0xffff0a0a00000a0a,k1,d0],[b6,b0,c8,d2,bF,d0,d3],[b6,b0,c8,d2,k1,u4,d3],[b6,b0,c8,d2,k1,i0,d3],[b6,b0,c8,d2,q2,j2],[b6,b0,c8,d2,nS,d3],[b6,b0,c8,d2,l6,r4,d0],[b6,b0,c8,d2,gQ,h2,d0],[b6,b0,c8,d2,gQ,h2,i0],[b6,b0,c8,d2,gQ,f3,t8],[b6,b0,c8,d2,0xffffaaaaf0f00000,h2,d0],[b6,b0,c8,d2,h2,j2],[b6,b0,c8,d2,h2,t6],[b6,b0,c8,d2,j2,r4,d3],a3F,[b6,b0,c8,d2,0xfffff0f0aaaa0000,l7,d0],[b6,b0,c8,d2,cH,e2,d3],[b6,b0,c8,d2,cH,d3],[b6,b0,c8,d2,l7,t6],a7B,[b6,b0,c8,d2,e2,eE,d0],[b6,b0,c8,d2,e2,y5,d3],[b6,b0,c8,d2,t6,j3],[b6,b0,c8,d2,t6,d3],b6::b0::c8::d2::rD,b6::a15,[b6,b0,c8,d2,aN,d0,d3],a3t,[b6,b0,c8,d2,j3,d0,l9],[b6,b0,c8,d2,j3,i0],b6::b0::c8::0xff00ff55ff00aa00::oK,b6::b0::c8::0xff05ff05fa00fa00::oK,b6::b0::c8::nD::sN,b6::b0::c8::nD::oK,b6::b0::c8::0xff55aa00ff550000::oQ,b6::b0::c8::0xff55fa50ff55fa50::oK,b6::b0::c8::0xff55ff550f050000::oK,b6::b0::c8::0xff55ff55aa000000::pT,b6::b0::c8::0xff55ff55fa50fa50::oK,b6::b0::c8::t2::tR,[b6,b0,c8,bS,fE,c9,d0],b6::b0::c8::bS::rM,b6::b0::c8::bS::rP,b6::b0::c8::0xff55ff55ff55aa00::oK,b6::b0::c8::0xff55ff55ff55f050::oK,b6::b0::c8::0xfff0aaa000000000::tW,b6::b0::c8::gK::sQ,b6::a12,b6::b0::c8::gL::oK,b6::b0::c8::gL::oQ,b6::b0::c8::y1::sO,b6::b0::c8::y1::rS,b6::b0::c8::y1::sC,[b6,b0,c8,y1,c9,d0,0xfffffffffff0aaa0],a7f,b6::b0::c8::nJ::oK,b6::b0::c8::nJ::pT,b6::b0::c8::aM::rQ,b6::b0::c8::aM::rM,[b6,b0,c8,aM,c9,0xfffffff0ffffaaa0,d0],[b6,b0,c8,i8,nL,c9,d0],[b6,b0,c8,i8,l1,d0],b6::b0::c8::i8::pP,b6::b0::c8::i8::oP,b6::b0::c8::i8::oM,b6::b0::c8::0xfff0fff0fff0aaa0::oK,[b6,b0,c8,e3,l1,l6,d0],[b6,b0,c8,e3,l1,h2,d0],[b6,b0,c8,e3,c9,nN,d0],b6::b0::c8::e3::wC,b6::b0::c8::e3::uB,a84,[b6,b0,c8,e3,c9,l2,i0],b6::b0::c8::e3::xF,[b6,b0,c8,e3,c9,cH,d0],b6::b0::c8::e3::qB,[b6,b0,c8,e3,c9,t6,d0],b6::b0::c8::e3::wU,b6::b0::c8::e3::xH,[b6,b0,c8,e3,l2,d0,d3],[b6,b0,c8,e3,gP,f3,d0],[b6,b0,c8,e3,u6,d0,d3],[b6,b0,c8,e3,f3,i0,d3],b6::b0::c8::e3::qC,b6::b0::c8::wW,b6::b0::c8::gM::oK,b6::b0::c8::gM::tH,b6::b0::c8::nK::rS,b6::b0::c8::iU::vF,b6::b0::c8::fE::oK,b6::b0::c8::fE::rO,b6::b0::s9::uK,b6::b0::s9::vH,b6::b0::aI::uQ,b6::b0::aI::K6,b6::b0::aI::K7,b6::b0::w4::uF,b6::b0::i5::mS::oK,b6::b0::i5::vD,b6::b0::i5::vK,b6::b0::i5::uF,b6::b0::i5::rU,b6::b0::i5::sJ,b6::b0::i5::uL,b6::b0::i5::bE::oN,b6::b0::k7::yA,b6::b0::cT::xS,b6::b0::i9::zD,b6::b0::i9::E9,[b6,b0,i9,d2,nT,d0],b6::b0::i9::G9,b6::b0::i9::sJ,b6::b0::i9::yG,b6::b0::aD::xS,b6::b0::aD::yG,b6::b0::dN::zD,b6::b0::dN::yG,b6::b0::mT::C7,b6::b0::gF::R8,b6::b0::j9::C7,b6::b0::j9::yA,b6::b0::j9::D0,b6::b0::o2::D3,b6::b0::o2::A3,b6::b0::fC::A3,b6::b0::e9::A0,b6::b0::y1::rM,b6::b0::aM::rM,b6::b0::i8::rM,b6::b0::i8::rP,[b6,b0,e3,c9,aJ,e2,d0],[b6,b0,e3,c9,l2,e2,d0],[b6,b0,e3,c9,l2,aN,d0],[b6,b0,e3,c9,f3,aN,d0],[b6,b0,e3,c9,j2,r4,d0],a85,[b6,b0,e3,c9,cH,e2,d0],[b6,b0,e3,c9,e2,iX,d0],[b6,b0,e3,c9,e2,t6],[b6,b0,e3,c9,e2,t6,d0],b6::b0::e3::P3,b6::b0::e3::wX,b6::b0::e3::c9::rC,b6::b0::e3::tZ,b6::b0::e3::q2::oM,a7k,b6::b0::e3::h2::oM,b6::b0::e3::h2::rC,[b6,b0,e3,j2,l7,e2,d0],b6::b0::e3::j2::rP,b6::b0::e3::vY,b6::b0::e3::wT,b6::b0::e3::vZ,b6::b0::e3::wA,bQ::a0o,bQ::T4,l8::a2P,l8::a7J,w3::W4,w3::a29,bX::T4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4I:LevelN true b0y 6 b2k:=levelStep_fast (nl:=443) (nx:=b02) (decHints b0G 1361 [0xfa11df123dfb53df,0xb9b000e29b1b60e0,0x59b50e2a0e07cb09,0x21b3d3df21b2b1b5,0x2ba3df604b193df0,0xdf1e0893df0223df,0xb1b559b5858a0e93,0x9b9b2b1e0b9b2b11,0xdf1b2b1b1b779b2b,0xb05c2df0bb5b04d3,0x8aa0cbb6b093fbb5,0xb0e1b779ba2b0b0e,0x1b779ba2b0b0e8a2,0xb0e89b5d3df2b0e,0x2b11779b2b9b9b2b,0xafbb7b7b6d3df0e1,0x1e1abab1e7b2b0b1,0xb779b2b9b9b0e89b,0xb3c0dfbb7b7b2b1,0x3df11abab12e7b0b,0xb18d3df393df0b7d,0x9b2b9b9b2b0b0e89,0xb0e89b1b2b1b1b77,0xb1b779b2b9b9b2b0,0xc2e0be33df1b2b1,0xc80e0c9b3dff72df,0xc0b0bf33df1b0b0,0xc0b683df2b2b0b0b,0x3df0b293df082df0,0xb0b0cab3df0b0b49,0x3df0bda3dfccf0c0,0xb9b2b0b0e89b1b9d,0xad3df1e1b779b2b9,0xf0c2b2b0e0b043df,0xf93df0ba93df182d,0x2df0c0cbb3df0b0b,0x29b0bca3df0b0b58,0x5002a559b89b9b00,0xcb80f0cd3df1e58c,0x3c05cbcb580fcb00,0xbd3dfbba7cfbb3e0,0xe2a4400e0fe0fabb,0xb0b8a84aa4acb000,0x553bdbdbcb00cbd,0xbdbdb6bdbdb3e0db,0x6b3b003b3c0dfaa3,0x1df3b855acb002a,0x3b6b052df6b5cb23,0xdb3c3cdd3df3b3c5,0xa3b8553b8dbcb002,0x745f3ba55acb00cb,0x7d2df143df66b6b7,0x6b6b00e7ff83df00,0x70eeb0e5b700eb5b,0xdf5b2e70707a1df0,0xb0e5b700eb5b71b3,0x1e70707a1df070ee,0xe71d3df72b3df75b,0x76b0af6beb0a3df0,0xebeb00ebeb76b5,0x5b3b6b5b00db5b77,0x6b003bdbdb6bdbdb,0xb5b3b6b6b3ba3b6b,0xbdbdb5b3b6b5b00d,0xa3b6b6b003bdbdb6,0xb3df6b6b3b6b3b6b,0x323df3b5bab43b4,0x3df3b6b6b3dfdbdb,0xdf6bab3bdbdb6b01,0xb73b6b3b76b6b2d3,0xfbb7b3df00dbdb3,0x1a3df3bdbdbbb3b0,0x3b3bababbbab3b3b,0xf76b00ebeb0e3b6b,0xebeb7eb113df7b3d,0xf7ebeb775b3df2e7,0xeb7eb213dfabef2d,0xab77ab0e7912dfab,0xbdb00dbdb778b3df,0xf7af6f4d3df7700d,0x649c53df09591b3d,0xb4ab504b3dfeb095,0x557571e5eb5aebaa,0xd53df19f0e7519f7,0x5ab3df63b8b593df,0xb3df9d3df2b3df7a,0xafe53df3b3dff6f5,0x2a3dff53df6b3dfc,0xe43dfebeb007b3df,0xeebaafab3df4c0df,0xc0df0e75d3dfbb71,0xbeb70cf778b3df74,0xdfbb3dfe0ff43dfe,0xd3df773d71eeb313,0x3c9d3c1e03c02e7a,0xf03ceb3df001e59d,0xd5c3a3df009d993d,0x5c55c00a55ca0059,0xcdd3df2e53ccc1e5,0x55c0044cba06b5c,0x55c00cba6b3c505,0x10e7b0e80b0b87b0,0xb411bb5c3df10e81,0x4b0dfbb4c3df4ddb,0xb7bcb0e27b5c3df4,0xba0e12bcb7c3df12,0x2a6b3c0e55c445ac,0xb5858a0b8558c50e,0xb0e27b118c510e57,0x8a11cbac3df187bc,0x1fa18aa7ba0b10e,0xdf187b7b0e87b11,0xb053dfdcdc11bb4b,0xbbdc6bdc613dfbb6,0xb6bbb6bbb4c3df44,0xbb6b053dfdcdc446,0xf44bbdc6bdc713df,0xc3dfbb0e6bbb5c3d,0x6bc3df476446b6b9,0x2bfbcb0e2fbcc3df,0x2301dfcb2bcbacfb,0xacfb2bfbfb0e8fb2,0x6b62b2b16b3c2b3c,0xffc3df470f78816b,0xcad3df49f547a82d,0xd3df745ec3df7751,0xb66ebeb76b438f50,0xdc66dcdc6b0e7ebe,0xdfbbaaebeb1eabdc,0xb2e76b7bb0eeb813,0xbc7f943dfebeb776,0xe76bab0eeb913dfa,0x29faab54774776b2,0x95d3df40d51d3df9,0xaeba7476d3dfab74,0xd5f514f7572e5eb5,0xf063dfd5f514f747,0xa58d3df6bb8b693d,0xf70e5000e55c5a5c,0xeb5aeba5529f9d3d,0x5524f757500500e5,0x54745eb0e5aeba,0x4745eb5aebaab799,0x153dfebeb5544995,0x97301dfebeb301df,0xe7aaeb1eaeba449,0x1eaeba7744977900,0x4f1e700700e7aaeb,0xbebab7e5f7ab4772,0x8d3df291df353dfe,0xf7841df1eebcf2df,0xe789f7ab0e7291d,0x383df6b453dfadad,0x6b1e4adad6bad59f,0xaf6c6cabab99446b,0x6c6b6ca13dfab6bf,0xb6b2d3dfab0e6bab,0x3df6c6c4475d3df6,0x6c0eab31f261df75,0x1df1eab4a3dfab0e,0x244ab6d3df0eab26,0x10e87b10e77bcb1e,0xc11e7177187b7b0b,0xb9bf440ecb7e1df0,0x89b6b763df91e6bc,0x1b1b779b9b0e87]) b0C b00 b01 rfl (by decide+kernel)
def b14:L LN:=((b2g++b2h)++(b2i++(b2j++b2k)))
theorem b0S:LevelN true b0y 6 b14:=LevelN_append (LevelN_append b4E b4F) (LevelN_append b4G (LevelN_append b4H b4I))
def b0U:=toC16 b14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b0T:1196=b14.length:=by decide+kernel
def b2l:=[0xfafa::a7N,s1::i3::a3p,s1::a5s,s1::a8n,s1::a7K,s1::a86,s1::a87,s1::a5f,s1::d6::S9,s1::a3j,s1::a3v,s1::a2Z,s1::a2Y,aW::a8w,aW::a8c,aW::a4D,aW::a2S,x9::a8n,x9::a2W,x9::a4Q,x9::w6::S8,x9::a7R,x9::i6::S8,x9::a3p,x9::d6::a0R,x9::a73,x9::a2O,g3::bH::a20,g3::y7::a20,g3::y7::T1,g3::s2::T1,g3::g8::a2i,g3::g8::a6E,g3::g8::V9,g3::a8x,g3::a8y,g3::a88,g3::a89,g3::e7::a2e,[g3,e7,b6,b0,c8,e2,d0],g3::z5::a2e,g3::a9a,g3::a8d,g3::a8z,g3::e4::a4k,g3::e4::a3k,g3::e4::a20,g3::a8A,g3::a6w,g3::a9b,g3::q4::a3k,g3::q4::T1,g3::a5t,g3::o7::a20,g3::o7::T1,g3::d6::a20,g3::a7X,g3::n8::a3k,g3::n8::a0I,g3::a2T,g3::r2::a20,g3::h0::a5u,g3::a8c,g3::h0::a20,g3::a8B,g3::a8o,g3::a9c,g3::a3j,g3::a76,g3::a7T,g3::a3E,g3::a7Y,g3::a7Z,g3::b6::b0::c8::e9::rX,g3::a73,g3::a4k,[g3,b6,b0,c8,d2,dQ,d0],[g3,b6,b0,c8,d2,cE,d0],[g3,b6,b0,c8,d2,l2,d0],g3::a2S,g3::b6::b0::c8::d2::tM,[g3,b6,b0,c8,d2,j2,d0],g3::a2Z,g3::b6::b0::c8::d2::xA,[g3,b6,b0,c8,d2,s0,d0],[g3,b6,b0,c8,e3,f3,d0],g3::b6::b0::c8::sM,g3::U9,cY::a7R,cY::a77,0xffffa0a0::a8C,y6::s2::S8,y6::a2W,y6::z5::S7,y6::a7R,y6::a8D,y6::a3p,y6::a5u,y6::b6::a0N,y6::a8p,y6::a2O,n9::a9d,n9::y7::S8,n9::a8E,n9::a2W,n9::a7R,n9::a8F,n9::i6::S8,n9::a8G,n9::a8H,n9::a8I,n9::a33,n9::a7N,n9::a8J,n9::a3Y,n9::a8K,n9::a2O,n9::a2Y,aO::b6::a0R,aO::S8,aO::a4L,aO::a3S,[aO,b6,b0,c8,d2,c9,s0],0x50500000000::a2N,bH::a5x,bH::a78,bH::a2Y,0xa0a0000aaaa::a2Z,y7::a2W,y7::b6::b0::eZ::rR,y7::a3v,a9e,y7::a35,y7::a2Z,y7::a23,y7::a2O,y7::a2Y,0xf0f00000a0a::a2N,iY::q4::T3,dR::a8c,dR::a2S,iZ::a71,s2::a2W,s2::z5::S7,s2::a8d,s2::a7R,s2::a3w,s2::a7X,s2::a6C,s2::a7T,s2::a4D,a9f,s2::a36,s2::a2S,s2::a23,[s2,b6,b0,c8,0xff00ff55ff00ff00,c9,d0],s2::a3W,s2::a2O,0x555500005050::a2N,0x5f5f00000000::a2N,0xa0a0f0f0f0f0::a8e,i2::a5s,i2::a9g,i2::aX::T1,i2::a7K,i2::a9h,i2::a5x,i2::a4q,i2::a4F,i2::a27,i2::a3j,i2::a7Y,i2::a9i,i2::a71,i2::a78,i2::a2Z,i2::a2Y,i2::a3L,i2::a32,jD::a2N,jD::a3L,jE::a2X,0xaaaaf0f0fafa::a2N,0xafaf00000000::a2N,0xafaf0000aaaa::a2N,i3::g8::a5y,i3::a9j,i3::g8::W6,i3::bI::T1,i3::e4::d6::T3,i3::e4::d6::xY,i3::e4::h0::xY,i3::e4::b6::b0::A2,i3::e4::b6::b0::zN,i3::e4::b6::b0::xX,i3::e4::b6::b0::D4,i3::e4::b6::b0::yF,i3::e4::a5k,i3::q4::T3,i3::w0::T3,i3::y9::T3,i3::a9k,i3::a8w,i3::a8f,i3::d6::a3n,i3::d6::W6,i3::a8g,i3::a1e,i3::a9l,i3::a8c,i3::h0::W6,i3::a8L,i3::a27,i3::a8e,i3::a71,i3::a2S,i3::b6::b0::L6,i3::a3n,i3::b6::b0::D2,i3::b6::b0::D5,i3::b6::b0::A3,jG::a2N,0xf0f0aaaafafa::a2N,gU::a7R,gU::a2N,bU::a7M,bU::a7T,bU::a2N,0xfafa00000000::a2N,0xfafa0000aaaa::a2N,cZ::a7Q,cZ::a7Z,cZ::a2N,p4::g8::T1,p4::a2W,p4::a4Q,p4::jV::T1,p4::a7R,p4::a5y,p4::h4::T1,p4::a7S,p4::l5::T1,p4::n8::T3,p4::a7Q,p4::a8o,p4::a7Y,p4::a73,[p4,b6,b0,c8,d2,l1,d0],a8n,p4::a70,p4::a3k,p4::a20,[p4,b6,b0,c8,d2,s0,d0],p4::a2O,gV::a2N,g8::a8x]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4J:LevelN true b0y 7 b2l:=levelStep_fast (nl:=1196) (nx:=b0U) (decHints b0G 5735 [0xe3f3b0b06d16df02,0xab97d05b0c2df11b,0xb6c8b8bab7cab9ab,0xabb0eab47747d66a,0xb7dababfcfc6c6ca,0xb1b00b06cbb6c6ca,0x80880faf80e00b1,0xdb80e03cdb03b020,0xf4b6e4df83b3b800,0x5b0889e4df05b53,0x23b883bce4df2b3b,0x3c5b5bfb1e0fb2b2,0xdb3bde4df584df3b,0x84f5bdbdb0e3bab,0x2c0e0abbb005bdb0,0xb03c0605060503c0,0x80df3c4e03c0cb06,0xe15115812b100ab,0xb118aa7ba220e8a8,0x1b18161918181812,0xb7b18110e87b1181,0x8b8b0ea18abab187,0xbaa55a4774a66adc,0xeadcbb2eadcab,0x4dffb02aaababaab,0x8195df63f305b89,0x2163f105bc75dffb,0xe1d2f9b1129c6df,0x6df0e193fcb0e12b,0x7b75e1dfbb7b7b92,0xac6df8101755772e,0xdf7b116d9b110011,0x115b5b102b1eb5,0xe0fbb7b7b11711b1,0x17117711e7b763f1,0x30b1b71b30b310e7,0xb2623b003b800b0b,0x3b84600683b83b03,0xdf3cdbdb3b3b224,0xbf3b223b8db83bb8,0x60563b0b83b3b8f,0x682c8591df082628,0x53b220be3f80b605,0x80df3c3cb80df3b5,0xf8f82288591df55b,0xdf280b0b55591df8,0xe2525c0e25582ea3,0x90390558c50e2a10,0x5304f83b80df3b00,0xb11334b5225390e3,0x3032023554b58584,0xb11e254b0e231008,0x3bfbf3b0e204f224,0xb0b0028283bb6f4b,0x24c1df3e24c1df20,0xcb09f204f4c1dfcb,0xf7c095b9f8fcb0e2,0x55b80df3b509f14,0xdb3b8b3b03b0e93b,0xb74a80df063b9059,0xb80df19fdbdb5543,0xe3b0edb3bb6f3b3b,0x392df3bbb55abbb0,0x1892df24f0b0bdcf,0xb11992df2b12b94f,0xe87b12b117b2b2b0,0xa2df2b1abab7b7b0,0x11e2bf9f7b2b1e1b,0x4bba4f7b7b0e0b7b,0xb86b3b0e4f13df8,0xcdb6b1e48bbbb80b,0xb1023df8db83b6b3,0xb0e4123dfbb46b42,0xbabbbdba4fbb3b46,0x6bdb6bc6fdbdb44a,0x623df06b723df044,0x9f6bc5f0ce6f4650,0xa0643df04843df03,0x8ccd5f469f0c46b6,0x8479f08953df84a,0xc0c6b44840b40044,0xb9f1df86b0e46b0,0x9f0b0b9f1df0b844,0x4cc442f460e40b85,0xe6b41f6b6a0df6b4,0x5f41f6a0df6a0df4,0x40e6a0df41f0b0bd,0xc6b441b40b400884,0xb1f1df86b446b0c0,0x889f0b0b1f1df440,0xce3df1a7f024df0b,0x4dfd6f72f1c8d3df,0xf5d50e007f37ca31,0x4df0bfd6b400b1c5,0xfe5fab10b6b49122,0x14df04324df05d17,0x7fe6f45cf6b49505,0xcb04df1e4c4b3df1,0x1dfd51dfabababf4,0xb16b6b39f6b5dd5,0x5dd51dfd51df114c,0x7f1cf0b0bf6fd5f,0x800c0cd51df5dd6f,0x5d0b6b4186b40802,0x651df11771e4c89f,0x2b49f5d0b0b651df,0xb0b651df651df2b,0x9f0c651df5d59f5d,0x6c8b8bab0e0c5d9,0x54dfaab90ab954df,0x770dab066099abae,0x41f541dfabab3e6c,0x2dff2f0eabf2fa9f,0x46bab1ab770eabc4,0xe0b82e0b37f0b1cf,0xb0e0b0e10b8b1df0,0xbe5f1e0b8b1df2b2,0xe0c27f8b1df0c0b0,0x62df31ffe4df0c80,0x2dfd6f2b2b46babc,0xf1cdb4df0f4df05,0xb052dfa4f42cf6b0,0x70dab0b4c46ba9f7,0xc42df6c0eab4cab7,0x6c6c0b0bab0e6bab,0xc6c6c0b0b41f45f,0x25df006bf15df0ab,0x6121df6b2c6b06b2,0x6b666b6bc35dfa6b,0x1df121df6b6bbd0e,0xdf121df6bb9f4412,0x6b6bc9fe6f67f121,0xe6bd9f6b57f121df,0x6f0b1abd65dfc6f2,0x3b0b70b295df77ff,0x795df0b1495df06f,0xdf2b87f07f47ff4f,0xf4c7fabe7f7cab95,0x46bad5df3bc6df87,0x6bdc6dfcb6b00b4c,0xdf6b2c6b685df06b,0xc0e6b655665566a0,0x6b0c440e0c6a0dfc,0x6b6b6a0df6b0c41f,0x6df3c1e6b0c6b41f,0x531c52b146b44f30,0x2b5f146bc62df1c3,0x6df0b55681df0b2,0xc2e0b681df2b2bd,0xcc4f681df0b681df,0x4cf1bb4f440b97f0,0x52b1e4f526df0b1b,0xb1f4fe7f7c3537c,0x6b40af4c0b716df1,0x955bec6df197f10b,0xb40af67f816df454,0xdf4c003bc4f4d7f6,0x1bf26df4c0055321,0x9f5d321df321df1b,0xd5cf0e321df5d116,0xc0cf32df5d4c0b5,0xba0b996c0b222b2b,0xc0c4e0b6c1b1b0b0,0xc11abab0cab6c0b6,0xb0dab99002b2bab0,0xc1141f45f6c6c1b1,0xb2bab0c11abab1e6,0xb0e10e87b1102b12,0xb6cf2b17b2b7b7b2,0x12b12b12b2b26fb,0x5b071a17b19b1018,0x79fbb7b7b112b101,0xbc7f9b11e7b0b0e1,0xbb0cfbb17f5ff4fb,0x12b17cf1b911b0e1,0xb0e87bd36df1192b,0x2b7b2b7b7b12b2b0,0x12b12b2b0e1abab1,0xb17b18b1585df181,0xb7b112b1bb16191a,0x7b106f0b0b41fbb7,0xe1bbab0e1abab12e,0x7b16f0b346df11b0,0xb0b1d4f6b44c8cf,0xb981df1b1b746df,0xb981df981df0c4e,0x4c0e0cd7f0b0be9f,0xb3cf2b0b0c80e0b,0x4f76df46b0e4002b,0x6bc9fe51dfe51df7,0xdfe51df6be51df44,0x6bb7f99fd7f44e51,0x4990e494a4f6cf0e,0xafab6c6c740d46b,0x27fd7f6b57fab17f,0x6c6c6b6cab6c6cab,0x4abab6b6b1eab1e4,0xa1f446c6df446bae,0xdf6c6c001df001df,0xe6bd9f6b001df001,0x87f37f24f8cf77f1,0x1df6b052dfabab,0x1df6c001df1e6b,0xe6b1e46cabab6c6c,0x34c094fabab7cf3,0x2df3172df3b9504c,0xcf3b2b04c372df47,0x1b31b2b0ab1b31b9,0x7224b2281ca2df21,0x79b9b22123b3b0e2,0x3b03b2423b004407,0xb22400463b8683b8,0x3b4e0df3cdbdb3b3,0x3b883b3b223b8db8,0x9b8bb0220604683b,0xb3b22401b46bb868,0x8cb4e0df3c3c20f3,0x1b1b7789b22820f,0x34e0df3b9504c038,0xe0df3b4c752b3738,0xb221e08300237734,0xb0e213b3b0e27224,0x3573833b672df4b3,0x34b3b74b83b2284b,0x7111af170e3b73b3,0xe89b111b181143b,0x1b71b771b0e9b1e1,0x72df676df041e11b,0x3b044073b74e0df9,0xdf663b9559db3b8b,0xfdbdb3b3b40744e0,0x672df3b4e0df772d,0xabbb3b3bdb3bdbdb,0xcf873b3b4e0df3b7,0xba1bb92df1b131ba,0xa59ba11b51b119b1,0x864a773df559b557,0xcb0a3ba72df511df,0x3b2873df23b003b,0x6646446db3bdb3b0,0xb41f41fdbdb1e3b4,0xb0edb3badbdb41f3,0x14df0380bb3ba3b3,0xfa351acf41f3b506,0xdf1511df94ca714d,0x5539353c72dfab72,0xa54b4b1155334b5a,0xba220a2554b554b,0x2dfb72dfa33b41f1,0xfd72df9abe72dff7,0x5df02575df07511d,0xb3322a3082df30f6,0xb4b11bcf1a1e54b4,0xba4b3b4b4ba3baa4,0xbccfa616df223023,0x26df0b3482df41f3,0xf3b982df4b382dfc,0x1d95df3582df1b41,0xb9b11d36df1b19b1,0x1ba72dfbbc72df79,0xfbb71b1e9b7e72df,0xd9494495e177a82d,0x3be95df055755ab0,0xb0e43b9db3b8b3b0,0xb55499441f443b93,0x41f182dfabccfdbd,0xbbb0e3b1edbab3ba,0xa73b3b41f3b553ba,0xdc8b8bbbabbf95df,0xab944ab511df44bb,0xdcdc556b6dfbb499,0xf982df511df282df,0xdfbbbb2edcaaf72d,0xabbb511df3b3b511,0x5bb7aba82dfab7ab,0x2e2522a822382bb5,0xe5258c54b225c225,0x212c82df5223b521,0x4b24b4bee322321b,0x2df3b23b525274b2,0xe3b5755721212b8,0xb55092df551e154b,0xe211e29b12237e13,0x55220e74b220e9b1,0x121d82df2cb223b2,0x1b2aa5579ba13131,0x554b1b1b9b9b5572,0xb50e11b1155192df,0x46f281b0b1b151b1,0x2f82df29b9b54e2a,0x223b2522e54b24b2,0x4b4b2e21be82df25,0x26620529b5df9b22,0xe2a46f2b21b2002,0xf4dfa1b2b1b559b5,0x5a9b1b1b51b9b1b1,0xbc26df559b5575a7,0x64eb58b5a51b1b11,0xf5bb0e5eb6df7546,0x5eb5a0e5aeba8b6d,0xb70f1b24f757000e,0xb61b91b719b1b8b1,0xd9b9b2b110e1bbb1,0xb0e9b1b81b1b22f3,0xdf28008a0779b9b1,0x8a8cd8db80082973,0xe8a8a553ca5588cc,0xd5df12b7b2b2b0b0,0x5117b5858a12b117,0xb1b51b119b1b81b5,0x9b5858a011336df1,0x1b4b1b02202b1b55,0xa11b11b01b60119b,0xb1b1b811559b5858,0x8a336df2b1b01e19,0x81b111b1b559b585,0x1b0e19b1b8b1b81b,0x1e89b2b1b11bb1b6,0xb11b779b2b9b9b2b,0xdf11b119b1b1b811,0xb2b10e89b911bd36,0x505a01e17712b9b9,0xd575466055eb58b,0x7557571e5eb5aeba,0x4664eb58b5a5a5ab,0xa6b6df0e5fb6df75,0x594f7572e5eb5aeb,0x9b1b4b1b0220bb0e,0xba100111b01b6011,0xf72111b1559b5a59,0x767221b252e2444d,0x81a5df9b9b0e29b6,0xfce92dfd92df05b0,0x1b1bfc6df81b07d,0xb1b071b9b1b9b1b0,0xb110e1b001b1b5b5,0x73fe0f3dfc79b9b2,0xf3d71b1e9b7e92df,0x80e1b71b1b770a2d,0xb91a2df125bbd1f1,0xf2db0e2bbcb272b2,0x2cb820b262a2bc1d,0xcb611dfcbcb611df,0xb8bc1df82bc1df8,0x2729b29b0e23bcb2,0x9b779b9b22821b26,0x5b424df0b1b9b82,0xb06524dff1ffc3df,0x4dffb2b2e1611dfc,0xfb2b11058f1e2b3a,0xf0b0bfb8a2df0e2b,0xc0c2affbfb0b0bf1,0x1b4df5bbb42a2df0,0x1f73af611df7b4df,0x7b0e2a65df122af2,0xe27b2e11e2565df,0x9e5df22cb21f7bcb,0x229b22cb611df58c,0xb0121b293fcb0e27,0x1b779b2b9b9b0e29,0x2092529b24b0e22b,0xb0e29b1212002266,0x79b0e2117712b9b9,0xb9b0e29b2b2011e2,0x1b9b1b2e1779b2b9,0xb5b5b1b071b71b9b,0xe89b2b1b11001b1,0x1b779b2b9b9b2b0b,0xe1b79b1b0e11b10e,0x9b2b10e89b011b11,0x29b0e21e17712b9b,0x2b21b20cb262729b,0xb779b2b9b9b0e29b,0x628c2fb2fb0e22b1,0xb0e2fb2b20b24cb2,0x2bcb611dffb2bfbc,0x9eb78b7bb72b2bcb,0xdf611df70e677955,0xfebeb676df0e7566,0x77cb7ebeb611df36,0x24b0e2a4f77611df,0x120022662092529b,0x1779b9b2e29b1232,0x1129b1b4b1b02201,0xe89b2b0e1b01b609,0x12b1b779b2b9b9b0,0x92b9505bca5df7b0,0x6b667eb78b744977,0x74477fc2df7ab747,0xbeb44746bfcebeb4,0xb00e0b200b074746,0xb1b59b1b1120e310,0xaa9ba11b12213351,0xb0b00b0e0779baa7,0xc0c00b0e03b02000,0xb0044d81df0b2e00,0xb3b80b0b0ed81df0,0x1b0b00b0c00b0200,0xba0b221b50b1b0b,0xa71b0b9ba000b0b7,0xb33221b70b1b1177,0x1b19b9b000b0b9b0,0x7797b74b7117719b,0xb7b1331173b663b9,0x777b7b117122fbb7,0xbc0bab0b4b0b7b11,0x1331223bbb0b3b0b,0x12210b0bbb0b0b7b,0xe1cbbb4d7b7b0e,0x605060500c00c0e,0x6b4e00c00c00c0cb,0xe0be0df0ca22f0c0,0xb011b2b0b2b00b0,0xb00b002b130102b0,0x1b8b1b111b1b11b2,0x29bb1b61b91b799b,0x9b9b2b111b990e1b,0xb0e9b1b221b22f3d,0x7eb78b744779b9b1,0xdf7bb79559476b66,0xb7744746baeba1b6,0x71147740074746be,0x23b663b97790b70b,0xb7b110e0b7b13312,0xb1b0b1b7717b717,0xb9b0b1b220b1b99,0x71b0b9b9b000e0b7,0xb0b1b0123210770c,0x302201b6090090b1,0x9b9b12210e0b9b03,0xb72e11b7719b1b1,0x1223b663b97790b7,0xb7b12210e0b7b133,0xb0b0100e11e717,0xe011002b07b2b02,0x7012321005b12b5b,0x123066090090b70b,0xe7b110e0b7b03303,0x9b1b4b1b02207710,0xa2b0e1b01b600110,0x2b1b779ba2b0b0e8,0x1100b1b0b1b0220,0xba2b001b2201b60,0x1b0e71b0b9ba220e,0xb2df6b110b1b1b0b,0xf003df0b2b503df1,0x979f7f1b2df1bbe1,0x8b7bb7bb0e747447,0xebeb0e476b667bb7,0xebf7fbb746b3b2df,0x31447474bbeb746b,0xe1b119b1b221b23,0x9b11b0e11b333b3b,0x9b7811dfbb08f79b,0xab2776b2dfbb711e,0xbfcacaa1dffc6ac,0xbab64f1c01c1c00b,0x9c9cacaa1df9c9ca,0xc1e9c7cfcaa1dfac,0xcfc7c1b2df6af0c0,0xdfc99aa07c7c07cf,0xdfc1c0efc2d2efc2,0x50bfc6fc1c9ac0e2,0xcdd6b0e26fc182f2,0x8becf1c9fc9d6fc4,0x1c1c9d4b2df4c6fc,0xabf08f4c6fc8b7af,0xffc6afac2dffc16b,0x1b2271b4c6fc8b2d,0x676779b991b1b50e,0xe9b82f3d9b9b116,0x55abab522111b51b,0x66ab6abab7b99331,0x7b119dbb7b7b1511,0x3310e1b0e157b17b,0xb9b116676779b7fc,0x4df01b19b9bccbb9,0xdfc1b05b080c2f47,0x7dfcdb2df105b027,0xf794df0b0bbf4df,0xe205f6af131f3b0,0x91c9ac1cba1dfac9,0xbabc1f1cbbbb0e1c,0xe6acac9c8b8b9ca,0x47747c2dfaccb2df,0xb7dac51f9c9c7c7d,0x5facac1e9cab7da,0xb1f0e4df229a2f7f,0xf8b2df469bc2df3b,0xe2f9e6466466fb2d,0xfc2c2df6b3e2c4e6,0x2cfcffc4c2dffc6b,0xffc6bfc3c2df6b3e,0xb1e2c6b51ffc5c2d,0xdf6b6c2df6b1e2c6,0x2df9c2df05b023b2,0xb0801b1a5df07d0c,0x7c97dfcdb2df1005,0xb0e7c97c92a5df7d,0xd8b8b2dababaabbb,0x1d2df77d47d667d2,0xcfc2d2d1c7d447d7,0xdf01e2d7dabab7df,0xc905b0d85df094a5,0xbc22ab7dfc11b64f,0xbbab3b117b4b4bab,0x311ab3b3babab40f,0x19dbb7afab7b7b13,0xdfbbab7b10e7bab1,0xe1bb11ab1abab8c2,0x2b9a26df205b00b0,0xbbd1f865df8fc2df,0xd2df11b2b9d26df0,0x1bfc6df81b01b1b0,0x1b0119b1b9b1b01b,0x1e1b0e01b1b5b5b,0x3dfc79b9b2b111b0,0x9b7db2df9c2dfe0f,0x1b771d2df3d71b1e,0x5b1b71b000e1b51b,0xb70b0b110b9b1e1b,0xc2211661b0b9b9b0,0xb0e51c1c50b0b9c1,0xacba1df999c9c2b2,0x11ba1df0e6ac3e9c,0xebeb797947447755,0xbeb0e47446b3c2df,0xdf76b748b77eb746,0xd2df477467676cc2,0xab9bbabbbab7ab70,0x7d9d5c2df6c6cab9,0x6cbb6c6cab1c0eab,0xb8bab8b8c2dfab6c,0xdc2dfab9dab9d8ba,0x74ab4bbab6ab6ab6,0x744abab6b2dfab74,0xdfebeb797977a1f4,0x777d05fab476b6c2,0xbabeb746bebfb2df,0x676ec2df76b8b77e,0x1b0220447471e467,0xb661b010019b1b4b,0x9b9b133111b001b1,0xb9b11b2d2dfbbfc7,0x200e11b77bb71b19,0x660100184b8ab02,0xb112e87b13210110,0x3d061ababbbab7b7,0xb1b4b1b02203d2df,0x1b1b661b012519,0xb9b9b0e89b2b0e1b,0x2291c22b1b779b2,0xd2df1b3d7d2df05b,0xdf558c121c5d2df6,0x4b1b022051b3d8d2,0xb1b661b012519b1b,0xd9b9b2b330e1b001,0x1b1e9b71ba4d2df3,0x220b5f1b1b551b77,0xb6010019b1b4b1b0,0x89b2b1b0bf1b1b01,0x779b2b9b9b2b0b0e,0xb1b0b1b02201b1b,0xb001b2201b601001,0xb0b9b9b220e0b9b2,0x1b08097c0779b9b1,0xbbd2df17dfcad2df,0x19b1b4b1b022051,0xb2b330e1b01b6010,0x9b79d2df3dfc79b9,0x1b77cd2df3d71b1e,0xb221b331b20e31b5,0xe8789b0b1b1b59b1,0x73d79b89b9b0b0b0,0xbe0df02200cb0b07,0xb3b82240040bdb0b,0x2f1e0c22f0b0c0b3,0xbbe0dfcbcb0bcb2,0xdf0b0bdd2df220e,0x220605680b0babe,0x260560b2c0bbe0df,0xf0b550b0be3f0b82,0xe0df1e522f1e0c22,0xb0bed2df220e0bb,0x3df20b80b55be0df,0x5e2df525c0e211fa,0x190558c50e2a80e2,0xc7d70b1b22f0c090,0xc0c772200229950,0x220e0bfc0bfc0cfc,0xb222df0b7d0c0bfc,0x51b1b75221e15780,0xb110558c50b50ba7,0xdf0e2110020b1b52,0xdf82e25e2df525c1,0x2df5c1dfcb2e25c1,0xb7220022770ecbfd,0xb220b0b1e70c0e70,0x801b0b070b70bebe,0x2dffcdd2dffc0b1b,0xb1b2b0b130b1bed,0xdf57d1e2df4090b,0x746df0b0b5522fee,0x22e0b1c1df31b31b,0xf1c1df0b1c1df0c2,0xb1b0c8550e0c4e2d,0x10b1b0b1b02201,0x9b2b331b2201b601,0xb0b9b9b220e0b70b,0x31b1b0b51b770c71,0x1b201b0b6e2df0b0,0x9b4e29b11001b200,0x280e252277cb720e,0xba11011b2911b1b9,0x9b5571b221ba5579,0x1b0e57e2df551b9b,0x54e2a1b0b021b1b8,0x22e5222e2df29b9b,0xb70990223e2df81e,0x540649075997eb78,0x7ebeb376df3b3b75,0xfd2df722f0e2df7d,0x2df750c770eeb7eb,0x74e2df76e2df577e,0x10b4b0bbb1df0220,0x321b31b230660100,0xb0b0c1e0bbb1df2b,0x8e2dfbb1df0c0b80,0xf403d2dfdaf00e0c,0xbe2dfce2df3c6f2d,0xae2df]) b0C b0S b0T rfl (by decide+kernel)
def b2m:=[g8::a8y,g8::e7::d6::yD,g8::a8E,[g8,e7,b6,b0,c8,c9,i0],g8::e7::X2,g8::e4::a3p,g8::a6o,g8::a8d,g8::a8z,g8::e4::a3u,[g8,e4,b6,b0,c8,d2,c9,u4],g8::e4::a3A,g8::e4::a23,g8::a8A,g8::a8F,g8::a9m,g8::a5t,g8::d6::n8::S8,g8::a86,g8::d6::w2::xZ,[g8,d6,b6,b0,c8,i9,d2,c9],g8::d6::a3S,[g8,d6,b6,b0,c8,d2,l6],g8::a3w,[g8,d6,b6,b0,c8,t2,c9],g8::a4S,g8::a7X,g8::d6::a0R,g8::hU::S8,g8::n8::a3A,g8::a2T,g8::a9n,g8::a8I,g8::a8B,g8::a1g,g8::a3j,g8::a3u,g8::a7T,g8::a7Z,g8::a73,[g8,b6,b0,c8,d2,c9,gO],[g8,b6,b0,c8,d2,c9,aJ],g8::a4D,g8::a3v,g8::a35,g8::a36,g8::a2S,g8::a2Z,[g8,b6,b0,c8,e3,c9,i0],g8::a4t,g8::a2Y,gW::a7R,bI::a2W,bI::a7R,bI::a3k,bI::a2O,aX::a2W,aX::a7R,aX::a7N,aX::a20,aX::a2O,eH::a5z,eH::T1,eI::T1,j8::e4::a0n,j8::a9o,j8::a8M,j8::e4::V0,j8::a48,j8::a5A,j8::b6::a2j,jK::a5B,0xf000f000a000a::a5C,0xf000f000f0000::a5D,fK::a9p,e7::w6::S7,e7::e4::a0n,e7::a9o,e7::a8M,e7::e4::V0,e7::h4::X2,e7::q4::a31,e7::a5B,e7::i6::b6::b0::eZ::rL,e7::i6::a4y,e7::i6::a2U,e7::i6::b6::b0::sC,e7::a5C,e7::w0::a3H,e7::a5D,e7::y9::a2U,e7::l5::X2,e7::u8::zW,e7::o7::S7,e7::d6::a4w,e7::d6::a3I,e7::d6::a4B,e7::d6::a2U,e7::d6::a0P,e7::d6::T6,e7::d6::Z8,e7::d6::W7,e7::cL::S7,e7::a45,e7::l4::a2U,e7::z4::yD,e7::z4::S7,e7::h0::a2U,e7::h0::T6,e7::h0::Z8,e7::h0::W7,e7::dV::xQ,e7::a9p,e7::a4x,e7::a7s,e7::a7t,e7::b6::dI::xQ,e7::b6::aS::xQ,e7::X1,e7::a7u,[e7,b6,b0,c8,dM,c9,d0],e7::b6::b0::c8::vW,[e7,b6,b0,c8,bC,c9,d0],e7::a7v,[e7,b6,b0,c8,iG,c9,d0],e7::b6::b0::c8::uK,e7::a48,e7::a4w,[e7,b6,b0,c8,dO,c9,d0],e7::a5l,[e7,b6,b0,c8,o2,c9,d0],e7::a8N,e7::a7w,[e7,b6,b0,c8,c9,gN,d0],e7::a5A,e7::a4y,e7::b6::b0::c8::uC,e7::a5m,e7::a4p,e7::a5n,e7::b6::b0::c8::tN,e7::b6::b0::c8::H0,e7::a9q,e7::b6::b0::c8::c9::tD,e7::b6::b0::c8::A1,e7::a7x,e7::b6::b0::c8::sV,e7::b6::b0::c8::B7,e7::b6::b0::c8::H1,e7::a4H,e7::b6::b0::c8::xN,e7::b6::a2j,e7::a7y,e7::a7z,e7::b6::b0::c8::wK,e7::b6::b0::c8::uY,e7::a5o,[e7,b6,b0,c8,c9,d0,eG],e7::b6::b0::c8::pT,e7::a7A,a6q,e7::a4z,e7::a5p,e7::a0F,e7::X3,jM::a4x,0xaf00aa00af00aa::b6::dI::xQ,0xaf00af00aa00aa::b6::aS::xQ,fL::X1,w5::w6::S7,w5::d6::T6,w5::h0::T6,w5::a5l,w5::a8N,w5::a4H,w5::b6::b0::c8::uY,fM::a5A,gZ::a4y,0xff00aa00aa00aa::a5n,dT::b6::b0::c8::tN,a6r,z5::a5B,z5::a4p,z5::a9q,z5::a4H,z5::a5o,z5::a4z,fN::a4H,0xff00ff00aa0000::b6::b0::c8::pT,hA::a5C,hA::X1,u5::a8M,u5::a5D,u5::d6::a0P,u5::a45,u5::a8N,u5::a4z,u5::a5p,bJ::a7Y,[bJ,b6,b0,c8,j9,d2,d0],bJ::a5z,w6::a8d,w6::a7X,w6::eS::S6,w6::w7::T3,w6::a3E,w6::a7W,a9r,w6::a7L,[w6,b6,b0,c8,0xff05ff05ff00ff00,c9,d0],w6::a3W,w6::a2O,w6::a3n,w6::a3q,jW::a2N,jW::a7L,jY::a3M,jY::a2N,0x505555500000000::a2N,0xa0a0000ffff0000::a76,dD::a9s,dD::a7W,dD::a7L,dD::a3q,kA::a7L,e4::a9t,e4::0xa0afafa0a0afafa::T3,e4::kE::a2N,e4::kF::a2N,e4::h4::a2X,e4::a9u,e4::i6::a2X,e4::u7::a5k,e4::z6::a2X,e4::l5::a2X,e4::a9v,e4::o7::T3,e4::a5x,e4::o7::T7,e4::a9w,e4::d6::w2::S6,e4::a8f,e4::d6::a28,e4::d6::b0::c8::cC::rJ,e4::d6::a3y,e4::a87,e4::a9x,e4::d6::a3m,e4::d6::a3z,e4::d6::a3B,e4::d6::a2R,e4::d6::a2V,e4::d6::a5F,e4::a9y,e4::d6::a3e,e4::d6::a2Q]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4K:LevelN true b0y 7 b2m:=levelStep_fast (nl:=1196) (nx:=b0U) (decHints b0G 6506 [0x2df8bb3c46b08bb0,0x8080b040e048cbde,0xbbbb0bbb0b88c1df,0xe0be1f0c0ce1f0b,0x8c1df40b0b48c1df,0xc6a0b0bde2df0b0b,0x8cbbb86b683b6c,0xf3b3b0b83b3bbb8,0xdf0b0c8f0df0c0c2,0xf0b20f0e0b20f270,0xbbb1e8bb440b0b8a,0xdf3cdbdb4401e48b,0x83b8db3b3b83b871,0x1fbb703df00443b8,0x1e011de2df74f0be,0xcf2df5f2df72f18f,0x4f0b0b851df851df,0x851df851dfae2df7,0x2df0f2df74f2f2df,0xf2df0c851df74ffe,0x1b2df4f2df0c74f3,0x30e074f30118f301,0xdf3b0074fbe2df3c,0xf3b7f2df74f2bce2,0xf2df74f213df8f0d,0x8f2b3871df401b18,0x113dfbb6b407bb01,0xbabf113f2df6f2df,0x7479549954f2df16,0x77907b54df0eb78b,0x773eeb0d0e706609,0xe79afaaf25f212df,0xaf7b74f213df0ab4,0xb74f1cf4dfbbe1f9,0x1e10bbbe1f9f2df7,0xb0e12b12b11f94df,0xbfe2df0b0b7b2b2,0xdfabbff2df7b7b0b,0xf1bbe1f74f30bd12,0x8f4f2dff03df2b31,0xfb2b0e13fb2b1e12,0xf2df0b0bfb112b2b,0xc103dffbfb0b0b0,0x312b112b12b3e12b,0xf884b30e2b4b2b0e,0x3b203df4b3b83b18,0x2b2b02b06b2b2b33,0xb2b0b2bcb2bfb2b0,0xb0b0e2bbb2bfb2b0,0xfb0b0b2f2df0b0bf,0xbb04045b40ce1ffb,0xf203dfe1fe1f0bb,0xf751df751dfbbbb0,0x2df103df4ef2dfe1,0x3df751df751df4ff,0xfe1fdf2df3f2df40,0x7f28fbbbbe1f751d,0xb5bbb4047e1fe1ff,0xb203dfbb47e03df6,0xf0b0b8000b110b00,0xdf1e0b130b0b7c1d,0xb74f7c1df0c0b7c1,0xe011e0b0c403df0,0x1372b0099fb2b001,0x8778fb12b2b1fb2b,0xf0dfaaf4b77fbfb8,0xdf0803df703df3b8,0x36f425df005af125,0x65e0df2c2c5e0df0,0xdf1e6bbdb03df6aa,0xf903df445e0df5e0,0xdf5e0df5e0df603d,0x2dfa03df6f2dfd03,0x3df5e0df5e0dfdf,0xf6bb03df6b3b2dfc,0x2b36b41b001b10c6,0x7402b301b10003df,0x1e1f477413df0bb0,0xb7b7b0e31e13bae,0x2df0b803df7b0b4b,0xb8afbb0bbb3b0b8f,0x7b3b4b7b4b7b1e13,0xfbb3b1e13b7b7b4b,0xcb05e1bb3bbb013d,0x56390df2c2c3c0cb,0xdf6b6bcc3c655665,0x25f0c0c440e3c390,0xb3c0e6b390df3c3c,0xe012b5fb2b003c6,0xb88138fb44f2b001,0x2b2b3c113df0efb2,0xb1011b2b2b12b2b1,0x95413df1211b2b46,0x4403dfd03dfbb557,0x130e11b0e19746b,0xb9b9b2b0b0e89b19,0x1b0110131b1779b2,0xe0b9b10e0311001,0x31b1779b2b9b9b13,0xe11b11b1b112211,0x9b9b110e89b12013,0x1b11b131b1779b2b,0xd36df0e11b11b0e1,0xb2b0b0e89b11b013,0xb1131b1779b2b9b9,0x101331b11b0e11b1,0x12b9b9b2b10e89b1,0x11b12213130e1b77,0x10e89b11013321b1,0x3131b7712b9b9b2b,0x1b11b11b011b0e10,0x31b13001b1011b1,0xb9b9b2b10e89b110,0x1b11b3130e1b7712,0xb111b0e1911b11b1,0xb110131b13911b11,0x7712b9b9b2b10e89,0x3bbb8f0df003131b,0xfa03dfdcdcbbbb3b,0xfbb0edcbbe1f8f0d,0xebb3b3bbbbb013d,0xb77bb44bbbb8f0df,0xb03dfdbdb91e477b,0xedb203df3b871df,0x313df3b871df443b,0xb78b7a7bb7443b3b,0x49559a1f476b667b,0x8fbb6bc03dfebeb4,0x470e474bbeb6beb2,0x13df3b01b1077447,0xcb0b04b2df11b5,0xa0b60bdb0b20f022,0xc20f3b3b4004226,0xfcbcb0bcb5a1df0c,0xf20f0b0bbb220b20,0x3b3b811df0bbb20,0x8f11b5a1df3b01b1,0x2e29b1e032001200,0x3b23b20e71820e9b,0x9bb78b707bb032e2,0x3b43b3bbb667955,0x75a1df713dfebeb4,0x1e73b3b7bbebebbb,0xbcb03b3b7bb6b2df,0x4bbdbbb20f02200c,0xf3b3b46643b3b48a,0x5fbbbb0e25f20f20,0xb20f20faa20f20f2,0x901b103b3baa20fb,0xb5913df31b125f3b,0xb125f3ba13df1221,0x79ba11013390e191,0x51b9b9b5571baa55,0x31b1b51155b13df5,0x997bb78b707bb031,0xeb49945546649575,0x25f813df7a13dfeb,0x753b3b7bb0eeb77a,0xb3b7bbbb757b13df,0x2252e2522a1221b3,0x1e5258c54b225c28,0x3282d13df5223b52,0xb24b4b1e3ae12212,0xdf3b23b525274b24,0xe3b5755723232c13,0x3b55baf551e354b0,0x4b84b4b1e3de15e3,0xf1e48023df8ab4b8,0xb1e41e4b1e34f13d,0x30e4123df441e344,0xee3df2c3df0e05e,0x3df2e09d3dfac01d,0xdf0a23dfac01d092,0x23df00661d1d0b23,0xdf4ae2df223dfac3,0x656b0133df00c0f3,0x4df0404df1f3df4,0x3df433df6b533df3,0x23dfeaf0333df0e2,0xf3dfa65638fcaf02,0xf552c52c55e62c62,0x3e56b55a33df733d,0xca633df5933df56b,0x38f66323dfa5a552,0xf5df03c01d0e039f,0xd2c1d3e01d2e03b4,0x633df56561d1d2c1,0x3d2df233df6b55ac,0xe0be2dfe23df006b,0xe045d0e082f0a2f0,0xea2fa23df6e0a2f0,0xdf733df52ca2f2c0,0xf6833df56582fa33,0xdfc5f533df005682,0x2df172df333df033,0x6df2e09d09d0e03d,0x3df2e09d0486df58,0xdf0e9db23df3e0b2,0x9d2c9d2cc23dfd23,0xf5656559d933df2c,0x333df6bce2df433d,0xb5a505500513df6b,0x75657655934df55e,0x5eba757565765575,0x55c5a505549f7757,0x5ab5ab565a6553b5,0x55ca653b66b5ab0e,0x5a50553b5ab5abaa,0x55757575753b55eb,0xb575eba653b66576,0x6b143dfa85df3b43,0xb043dff33df00f3b,0xcba251b3df2a03b3,0xb2a2cd2db0e28a55,0x3c3df2e02a82420,0x3df2e09d3dfac01d,0x3b0353df201d005,0xfac343df00661d1d,0xf00c46bde2df243d,0x404df46b6a40563d,0xdf3b4e63df104df0,0x43df363df03b0263,0x51e6543df443df02,0x44aa42ca3e62c656,0x43dfaa22a2ca44a2,0xe46bd5f543df663,0x448bb1e6bcc80f6b,0xf80fbb484cc480f,0x404466bb80f0b0b8,0x5454040502265dcb,0xea5834df5acda5,0x8400422cdadba022,0xa43dfa22cda83b3b,0x84cc59fb43df82fa,0x5641f843c64883c6,0x668a01e6db866db6,0xda55824df5a0a050,0x2200ea5144df5ac,0x4a663df422cdadba,0xac43dfa22cda6006,0x44dfcbcb03b3b9d,0x22cdd43dfc43df6,0xcda55a24df5a0a05,0x3bcdadba0220aa55,0xcacda644648cc43b,0x4dfab24df6b3b3bc,0x6b3b3be43df68434,0x6b6b3c3c6b44b8f4,0x63df420f484bb6b8,0x20fbb482e4673df1,0xf9e044bb8000b0b8,0x48e0674df005f1d,0x5e05f1df2e09e40e,0x8bbbb8d0faa4e1df,0xba2ab05df2a8bba8,0x24420a2a0e282eac,0xa1e2a823b2026002,0xbcbc05df0b8820b2,0xf6ac1fbb02262203,0x3df653df2a24f63d,0x211f3b153df0234,0xb3b8953df84cb03b,0xc0c00f2e3b80b023,0xccbcb00f0b0c00f0,0xb40bb41df0b3b3b0,0xbb41dfa53df0b40,0x453df0b0b243df0b,0x41df0b3b03b00b0b,0x2cb80b0b153df0eb,0xd28cb2cbaccbcbac,0x21d0061e260e21,0xb0b0bfbf3b0e20b2,0x341dfcbcb341df2c,0x40e2ab1df28cb2cb,0x1df82ab1df0041e2,0x3df80b00a43df2ab,0xdb23b3b0e20b0b45,0x22cb83b9f0dfcbcb,0x253df2db3b82e0db,0xb20b3bc43df0e2,0x80eacba23b3b23b0,0x420b202a0a2a0e2,0x23b3b20b2a22a026,0xbb1fcbcbb1f23b3b,0x2a2ac1df2db0e28c,0x2ac1df0240020b06,0x1df83b20b2443df2,0x8040b84cbb1f3bac,0xf006f1dfbe03b23b,0x8a8bb8bb88e0df4d,0x3e06f1df2e01e4bb,0xe4d0faa3e1df0e04,0xb8bb86e03c3c4e05,0xe0480e00e4268a6b,0x1e48bba88bbbb82,0x1e03b80b0b448f3c,0x80602bf0e0800a3c,0xdd2df80082bf20e0,0xe08003c3c0e03b3b,0xf2080440e0de1df0,0x3b3b8800a88de1d,0xe0db03b1e03cdb0e,0xf3bdb3b8faf3b020,0xae0bb3ba0e3b753d,0x2fe0685df00cc1df,0xaa441dfbe0cc1df0,0xb3bdb4cc1df1e4db,0xa3b3b441df1e4db3,0x448fa85df043b1e4,0x2403b3b853df20b4,0x2286b6bcbcb6b424,0x3df29bf2db2521df,0x21df23b282424264,0xb2020042a262db25,0x3c3c6b806b01e403,0x244820f202086b6b,0xe48068a6bb8bb82,0xcb2cb4484bb82200,0x1dfcbcb20fb15df2,0x6a1df220f228cb71,0xa262db220f280b22,0xb8bb8200400b202,0x286b6bacb6b42424,0xa202a2a2824a22a2,0x2a2a4823b2820040,0x2a2280eacba5a5df,0x40a202a2a2820ba2,0xfbc0e3b200620b2,0xcbbcaa5dfcbdbcb4,0xcb0bcb40fbcfb5df,0xbccb83bcb3b80b0c,0xbcf43df2db2c90df,0x753df820b20b2bc2,0x3dfdb9d253df23b2,0x3b80b20fdb0bdb94,0xb80b9dd53df0b83b,0x83be53df3b0b83b3,0xb40fcbcbdb23b8af,0x3b22dbdc5df2cb83,0xf2db3b8253df1e2,0xb0b3bd43df229d3,0xe0503c0e023b0b22,0x3b00db88cd84e086,0x463b2642d2df843b,0x6b06b56b56bcd6b4,0xcd2020aacda0e6b0,0xe43b3b1e4dbaacda,0xe0500c0e063b3b61,0xdb0b0bcd0b4e00b6,0x3b3b840b240b0b00,0x6b06b3c3c6b440b,0xb0b2020820f86b8,0x48a86a6bb88bbbb8,0xa055cda554485e48,0xacdacd2020cd1ea0,0x4bb3b488bba88dba,0x6bcd6b44bbbb4664,0x6b6b56ba86df56b,0xa0e6b050406df56b,0xfaacd20202a2acd,0xbba81e422dbaacdd,0x163df83b3b804408,0xe03b80e03c3c0e04,0xa61d881ddb83e084,0xdf0048b63df48a26,0xb86df5acda558263,0xcd1ea0503b53b0a5,0x2dbaacdaac202022,0x6044d2dfa488aca2,0x3e0cd7e050cd1e06,0x822e400dbaacdacd,0xf3c3c11f83c83b3b,0x2082bf8cb80cb011,0x62bf882bfdb80e20,0x73dfd63df848a060,0xcd0e00b0b2244885,0xacdacd3e0cd7e050,0x849d2dfa48800dba,0x8200bcb07d1df266,0xdb6b4423b2463df4,0xdb3b3b83b46b6b3c,0x3df3b8db40b3b488,0x13df3b43b43b8437,0xe085e03c3c0e044f,0x3b00a686bb88bb86,0x82fa2f0e043b243b,0xf4e0a2f0e045d6e0,0xdba2fdb0ea2f353d,0x69fe63df00a424aa,0xc80fccbbbb83b3b8,0xcb0cb0cc03c3cccc,0xfcccc056dff46df,0xb0e80f20208880f8,0x1e8a43b4aadb80fd,0xb5e00c0c0e06446,0xf80b8f1dfdb0b3e0,0xb240b40b6a68f1d,0xc0c2c0df0bbb000b,0xb03b00bcb2c0df0,0x20220bc51dfcbcb,0x51dfdb0bc51df0b2,0x3dfc51dfc51df0bc,0x4080b220b6a60bf6,0xd1f3c3cd1f8bb04,0x202087f1df8cb404,0x7f1df87f1dfdb80e,0x408045e1df886a68,0x6b24220e8763df08,0xf1df86b4246bcbcb,0xb224f1df280e2424,0x844840204a226d,0xb8e02e5dfbbf0e02,0x2fbbf7e0bbf0e04b,0xbbbfdbbbf62fbbf6,0x800a6a6ae0fae0fd,0x2046b2448879f48f,0x2863df20bb2020a6,0xdf44200b4cb0423b,0x460c0df20203b763,0xc42f8bb8a3b173df,0xdf83c80cb042f3c3,0x1dfdb0e820208501,0x48a4646501df8850,0x73df8963df684686,0x56b56bcd6b441e82,0xaacda0e6b06b06b,0x81e4dbaacdacd202,0xdf86684373df1e48,0xcd53df20170df3e0,0xa22a63df473dfa62,0x63df4a64856df66b,0xa5acba25863b63b9,0x282e2a8a256df2a5,0x30f2db22b53df2cd,0x2c63df820b820b2a,0xcdb0e02b82df3b2,0xb3b3e03b2e00b7e0,0x6db3b3bdb3bdbdb0,0x2e00b4240b3ba63b,0xe0db0ec3b6e09ddb,0x3bdb3bdb3b3e03b0,0x30f3bdb3b3bc53df,0xb43b4bb3ba626a3b,0xb3b6bccdb6b4400b,0x56df3b6b03b03b06,0xbdb20200b3bdbdb3,0x63b6a3bdb3b3bdb3,0x83b6b3cdb6b7e4a,0x3b82020228db803b,0x4044863b683b3b8,0xae03e5dfdb0e0224,0xbdbdb47e0db0ec3b,0xdfdb3b3bdbdb3b3,0x23e4a63b6a3b3b3c,0xf2a83b55cba25004,0xdf2db0e23b2a556d,0x4242a30f2db22f53,0x23b23bc13df20b22,0xcb83b971dfcbcbdb,0xb80e23b2dba56df2,0xf2db22063df2db3,0xdba5523b20ba2263,0xf3ba03b03b0a3b55,0xdbadb2020dbab56d,0xe3bbb3badb3b3b,0xe04e5df009c1df5e,0xe09c1df2e0456dfd,0x1df1e4dbaa3c0dfb,0xdf1e4db3b3bdb49c,0xb3b3b1e4a3b3b3c0,0xc0b0c241df0cdbd,0xbdb3bcb3b3b15f3b,0xbdb0b3b03b03b1e0,0x3bdb3b3be53df3bd,0xb0b3b43b40b473df,0xdf00bbf5e0400403,0xbf8e0156df5e05e5,0xfbbf62faae0fbe0b,0x8bbf62f862fbbf62,0xf88e0fa8ae0fae0f,0xc3c1c0df44879f48,0xc0df80c0e41c0df3,0xb0b84483b1df3c1,0xdf80853df0453df8,0xb43df83b1df883b1,0xfcc1e480048f01e8,0xc3ca1fcc6bcc6b80,0x80f80f956df0ecc3,0xdf473df88543dfcc,0x6cc6442e80fcc153,0x273df8173dfe43df,0xb2e4866cc68a72df,0x96df6b6bdc1df2e6,0x6b80e6b81e40e6b0,0x2adc1df2a2dc1dfa,0xfaacd282824242a,0xba81e48bbbb81e4d,0x2e6b3e4673df448b,0x6bdc6df6b6b521df,0xf6b83b6b3b81e40e,0x1df2db2521df521d,0x24242743df29bf52,0xb521dfdb9bf23b28,0x3b81e483b3b81e4d,0xb6b02422424e483b,0x22f1df2286b6bcbc,0x2f1df3b224d73df2,0xb28242428c262db2,0x277cb6b024224423,0x427262a2a24722a2,0xba02a22472828242,0xa2a28a22a2280eac,0xb282620b20b2a262,0x1edb0e3b1edb40fd,0xb4b3b4b1e7bdb40f,0xf73df6c3e4bdb4b3,0x3b3b4b4b1e7b6c4d,0x4b1e7b4b3b3b8e4b,0x4b3b4b3b4b4b3b3b,0x22e58c25223b257b,0x20b20b2525c22c0e,0xbaccbcbac0e252a8,0x261e260e21d28a2c,0x8f80e20b225b21d8,0x5b0e0aa5b550b0bf,0x82bf221e8662bf88,0x1f8550e8ed2df800,0xbf55065611f3c3c1,0x882bf2c80e202082,0x83df80b5506562bf,0xb226b0b88683df5,0x83df8825b0b5640b,0x23e58c250e2e3f23,0x83df25c282e2a554,0xb820b252c22c221,0x2c82df822483df82,0xae46df23e58c250e,0xc22283df25c0e282,0x20b226b20b252c22,0xb779b5b0028d13df,0x6b01b0e09b5b1e01,0x671b9b1b1b9b1b9b,0xdff32df1b0071b1b,0x9b3dcc1b9cf1b883,0xf1b9b9b01bbb779b,0xba83df1b1b5b983d,0xb671b9b1b1b9b1b9,0xb1b61bab1b1b71b1,0x46bcbcb6b24221b6,0x80e2428e1df86b02,0x48c2262c228e1df2,0xb5b0028284484422,0xb09b5b2e01b5b779,0x9b5b5b6b01b05b01,0xb79b1b1b9b9b1b1b,0x83df0071b1b671b1,0xb1bc83df1b0cf1bb,0xf2e5b005b5b001b6,0x5b5b6e5df5b7021d,0x5b05b5b01e5b0e07,0x5b01b0705b0021df,0x7eb9b75b5b05b5b0,0x21df1b1b021df9b,0x9b021df9b021df9b,0xdf01f701f771b1b7,0x646561b0cf1bd83,0x934df5cbeb8c5a05,0xb42279b78c022075,0x1b22ebeb7bb78401,0xf3c3cd1f8889f71b,0x80f1df8cb0646d1,0x9b80f1df9b80e202,0x845b81b477868c68,0x2093df5221b881b0,0xcb5cb579b9b0e2bb,0xdf29b2e29b626df2,0xb21b272c29b22e83,0x2df822193df820b1,0xdf2cb779b9b0e2d8,0xdf29b9b80e29bd46,0x1b72262c29b22f83,0xb1b44779b9b48282,0x1b01b00b0b4489b1,0xe1b81b71b9b81b9b,0x23e59b22441b05b1,0xb22593df29b2e2a0,0xf820b1b21b252c29,0xb002e82df822693d,0xb6b5e3b4b3b003b3,0x4b4b04b4b1e01e13,0x301105b105b05b0,0xe11e314b1e11e4b3,0xb5a05063b6565e31,0x203b33b53b53b3b4,0xb30331e1221e4b02,0x40f3b331133224b4,0xb40f5e3b4b0e3b22,0x4b24b4b3b2e31e13,0x233212124d2ab4b2,0x1e11e31e11e4b323,0x3df311b03b6b16e3,0x793df1a3df335b0a,0x4656993df893df5b,0x3b53b3b4b3ba0546,0x374b74b78c75b3b5,0x311714b4b1e31e13,0xb3b4b3b00f00f3b3,0xf114b4b0e33b00f3,0xf4b4b3b93df12a2d,0xb1c93df793dfe93d,0xb46311d93df4b135,0xb1e3bb1f40b1f643,0xc61e4b33b1f3b3b4,0xdf4b4b1e31e168c8,0xb4b13311893dff93,0xf93df5be93df03b6,0xc0df8c332a3df11b,0xb141b1b779b9bbb1,0xe15bc93df0e19b9,0x11b71b19b19b1b9b,0x9bbbcc1e15b11b0e,0x9b9b14a1f76b779b,0xdf1a93df1b993df7,0x19b19b1b9b9b7d93,0x113a3df11b0e160e,0x3df10b21b1e1611b,0xf2b8a3df0b2b2b8a,0x82b10b18fb0b2b0b,0xbfb2bfb7b2b2b0b8,0xdf2b16a3df1fb2bf,0xb6b42b4a3df3c5a3,0xb10b10b0b2b2b42,0x2e0bc2f0b0beb1df,0xbeb1df0b80b0b0c,0xf0b4ceb1df0c7b0b,0xb0b440b0e0c7a3d,0x5b932b112b46b6b,0xec5bab91cabdc3df,0x2b9a3df51c57a4df,0xe2b52bfb2b815df8,0xa15df1c255fb58a1,0x75d0dfcb0e2fb0e2,0xbcb1c1cfb1c22b22,0x2a2bfb2bfbcb0e2f,0xa0b0e202b252fb0e,0xf2b2b52b55fb50e2,0x906df1b1bbcca96d,0x62052fb24b0e28c5,0xe2a2b2121b200226,0xf1b146b52b55fb50,0x2fb2fb0e28c5526d,0xe2a2b20b20b20525,0xb2fb0e252b55fb50,0x20b2506dfcb28c2f,0x55fbcb0e2fb2b20b,0x650555c58b5a5a2b,0xa5ca7c54570e450e,0xe2551c51c1e55c5,0x220b68f50e2052fb,0x2252b55fb50e2a2b,0x50e2a2b0e252fb20,0x25c24b0e252b55fb,0x32121b2002266205,0x146b558c50e2a2b2,0xb012b8c5d16df1b,0x6b0117b2b7b2b02b,0x8a12b0e12b1e102b,0xb4b2b0220aa7ba0e,0x2b0e1202b60117b2,0x12b12b557b5858a1,0x662092527b24b0e2,0xb0e27b1212120022,0xf1b12bcb1c12b7bc,0x906df2b2b146b044,0x5f5df0b11b16d5df,0xb0306df44f11b5b0,0x52bfb2b815df82b5,0x6b455fb5858a1e2b,0xb3dfef5df44f311b,0x204c723df5d35b03,0xe60c1e94b3df609,0xb0b206000b220b0b,0xb0b68b0bfc60b0b8,0x3df02b16b41b0108,0x64f7760dafbb1b5b,0x76b3dfbc3df0d3df,0x34df1f24df16b41,0xc9903036b3dfabf7,0x4df60804dfd05df1,0xc3df05b1cbd3df68,0x1ccd3df34fbb3df8,0x3df8c3df1d3df05b,0x3df504df816b47cb,0x21ea2ae05df2a0cb,0xb0e2522a2902202,0x225c5750b801fa82,0x5a00a50a5c1b1b55,0x2e58c555cadb3df0,0x575e5ffb3dfdd5dd,0xdf5a5aa5c521e55c,0xf5dd0e55c8c5aeb3,0xdf2b72df51cf0c3d,0xb3df005b923df9a1,0x72f1cdd3df5b09c9,0xf3babfe2df5c3df0,0x3df72f0b18a4df00,0x3df0cb3df4d3df24,0x4df562c1ff05df6c,0xdfa2343df64f4c90,0xbad3df1ccd3df6c3,0xc3df5b3df2d3df05,0x5b922ab05b003abc,0xb005b0e92accbab0,0xf04d4df04fdc3df5,0xdfec3df74f1ced3d,0xdf5b01c20e3dfa23,0x72f0f2df1e3df3d3,0xd3df5b024c341df0,0xf3dfdb3df9fc3df4,0x5d3df1c64f5e3df5,0xc9c3df1e0b23df3b,0xc3df09f0df3b5b09,0xdf31c7c0235b09ca,0xec3df5b02e3df314,399]) b0C b0S b0T rfl (by decide+kernel)
def b2n:=[e4::a5c,e4::a5f,e4::d6::S9,e4::d6::a0a,e4::d6::T7,e4::cL::S6,e4::a8g,a81,e4::l4::a2Q,e4::a5E,a4T,e4::r2::T7,e4::h0::a3m,e4::h0::a2Q,e4::h0::T7,e4::r0::a2Q,e4::a8h,e4::b6::bX::xY,e4::a8O,e4::a8P,e4::b6::a0M,e4::b6::s8::a1A,e4::a27,e4::a9z,e4::a9A,e4::b6::b0::c8::cC::sF,e4::a8u,e4::a8v,e4::a7Y,e4::a9B,e4::a9C,e4::a9D,e4::a7W,e4::a79,e4::a71,e4::a8q,e4::a78,e4::a9E,e4::a9F,e4::a9G,[e4,b6,b0,c8,d2,c9,d0,fI],[e4,b6,b0,c8,d2,c9,d0,gS],e4::a9H,[e4,b6,b0,c8,d2,c9,u4,d3],e4::a9I,e4::a9J,e4::a8Q,e4::a72,e4::a8i,e4::a8a,e4::b6::a2s,e4::a2v,e4::b6::b0::cC::rX,e4::a3d,e4::b6::b0::k7::xS,e4::a9K,e4::b6::b0::d2::c9::tZ,[e4,b6,b0,d2,c9,k1,s0,d0],[e4,b6,b0,d2,c9,dQ,d0],e4::b6::b0::d2::H0,e4::a9L,e4::a5I,[e4,b6,b0,d2,c9,e2,d0,u4],e4::a9M,e4::b6::b0::d2::H1,e4::a5J,e4::b6::b0::Q5,e4::a3X,e4::a2Y,e4::a3N,e4::dI::S6,e4::a3q,eK::a7L,hD::a8h,hD::a2N,eL::a2X,eL::a7L,a9t,kC::a2N,kC::a3d,0xa0a0f0f0a0a0a0a::a2N,kD::a2X,bL::a27,kG::a47,kI::a35,h4::a3w,h4::a7X,h4::a2T,h4::a76,h4::a7Y,h4::b6::b0::c8::e9::sF,h4::a4k,h4::a35,h4::a36,h4::a2S,h4::a4t,hH::d6::T1,hH::a4G,0xf0f050500000000::a2N,0xf0f05050f0f0000::a2N,0xf0f0a0a00000000::a2N,eN::a8q,eN::a2N,hI::a2N,hI::a2S,q4::a5K,q4::a7M,q4::a71,a8D,q4::a7U,q4::a23,q4::a2O,q4::a4a,q4::a28,q4::a5J,0xf0f0a0affffaaaa::a2N,i6::a5d,i6::a9N,i6::a3G,i6::a8f,i6::a7X,i6::a3M,i6::a2T,i6::a27,i6::b6::a2o,[i6,b6,b0,c8,0xf5f50000ffff0000,d2,d0],i6::a3u,i6::a3E,i6::a9O,i6::a9P,i6::a77,i6::a79,i6::a8j,i6::a3v,[i6,b6,b0,c8,d2,c9,u4],i6::b6::a2p,i6::a4c,i6::a4U,i6::a2S,i6::a8i,i6::a8p,i6::a3d,i6::a3n,i6::a63,i6::a5I,i6::a2Y,i6::a6D,0xf0f0f0f00000a0a::a2N,0xf0f0f0f05050000::a2N,kL::a2N,kL::a4c,w0::a5K,w0::a7M,w0::a2X,w0::a3x,w0::a27,w0::a7O,a9Q,w0::a2O,w0::a4a,w0::a28,y9::a7M,y9::a8f,y9::a8g,a9R,y9::a2O,y9::a28,y9::a3X,0xf0f0f0f0f0f0a0a::a2N,0xf0f0f0faaaaaaaa::a2N,a5d,0xf0f0f0fffff0000::a2N,0xf0fafaf0000aaaa::a2N,kM::a3p,s3::a27,a6U,y2::a5h,q7::l5::V3,q7::a5h,q7::b6::W5,q7::b6::T2,q7::b6::U3,q7::b6::T5,a6x,kV::a3n,u7::a3G,u7::a3M,u7::a27,u7::a4c,u7::a2S,u7::a3d,u7::a3n,0x5050505055555050::a2N,fP::u8::a2N,fP::a3G,fP::a2S,hM::a3x,hM::a2N,hM::a2P,0x50505050ffff5050::a2N,0x5050555500000000::a2N,0x5050555550505050::a2N,0x5050f0f000000000::a3M,0x5050fafa5050fafa::a2N,z6::a3w,z6::a7X,z6::a9S,z6::a7T,z6::a36,l5::a3w,l5::a7X,l5::n8::a23,l5::a2T,l5::a3j,l5::a7T,l5::a7Z,l5::a73,l5::a35,[l5,b6,b0,c8,d2,dQ,d0],l5::a36,l5::a2S,l5::a2Z,l5::a4t,u8::d6::T1,u8::lE::a4G,u8::a8o,u8::h0::a1y,u8::b6::b0::s4::rR,u8::a7Z,u8::a6T,u8::a5z,u8::a2S,u8::V9,0x5555050500000000::a2N,fQ::a7W,fQ::a2N,aE::a7P,aE::a2N,0x5555505050505050::a2N,hP::a8k,hP::a2N,hP::a2Z,o7::n8::T3,a8G,o7::a7L,o7::a72,o7::a23,[o7,b6,b0,c8,0xff55ff50ff55ff50,c9,d0],o7::a2O,o7::a3d,o7::a2Y,o7::a2P,o7::a2R,o7::a34,aQ::a2N,d6::a3V]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4L:LevelN true b0y 7 b2n:=levelStep_fast (nl:=1196) (nx:=b0U) (decHints b0G 6632 [0xbef0dfef0dfabab,0xf3d3df223df72f0b,0xdfef0dfef0dfcc3d,0xdff1fbb3df72f6d3,0xef0df72f414df7c3,0xdf0c72f7d3df0c0e,0x6af3e3dffd3df5d3,0xf793df072f06b3df,0x1d5b784df5b18f74,0xe0661d1d3b3b0022,0x4e3df5bac0e5b1d1,0xb2f2df6d3df05bac,0xb3b001c5b9c5bab5,0x4c3df5b5b999c9c3,0x3df005b9c0002f5b,0x2df7d3df5b5b1c5e,0x22022df20020203f,0x220b202005b2e020,0x884dffe3df0b0b00,0x3df64f251df251df,0x3df2ad3df0e3df32,0xe3df251df251dfcd,0xdf5c3df1e3df64f4,0x1df64faa6f3dfeb3,0xffd3df1c1caa0025,0xf2dfd6f3e3df2e3d,0xa5c3355225c5a54,0x2e58c551c0e05a0e,0x1df206b1f3b7551c,0xdfa51df77443dfc1,0xb1bcafc11df22a51,0x99a51dfa51df331,0x1df0e0c11df8e3df,0xdf9e3dfcba51dfc1,0xb8b2dfae3dfcbc11,0x1dfbe3df072f0e31,0xab06c0ab0893dfc1,0xabab3df6cabab0e0,0xb05b1e05b0e099ab,0xdfab00abfe3df005,0x2cae06002c8e05f2,0xf3df665e2c1e6be0,0x6f1f3df0f3df4e62,0xca3e55c5996f2dfe,0xfc008c5de3dfa5a5,0x385df3f6f4f3df5,0xf3dfce3df72f37ca,0x81eace1dfa995b07,0x1c3df3eace1df1ea,0x3dfa7c0001fa64fa,0x72f0331b3aa07f7f,0x6b4ab5b08f3df34f,0x9296022643df5d22,0xe26228b220e6cb12,0x68b0b202002280b0,0xc3df02b16b42b010,0xbab602711dfcb708,0xdfbc7a5df4b4bbca,0x3df0ebc3b3bbcbb5,0x3bc1bccb5df13bc2,0xcab7b3dfbcab5df3,0xfbc5cbc5cbcabbcb,0xbcbc4dbc4dbc9c3d,0xf3df5c5cecfaf3df,0x3bcd23df3b7f2df9,0x8b9c3dfbcbcab5df,0xdf4b4bbcabab4dbc,0xf0ebc3b3bbc228a5,0x3381bc6c5df13b40,0xbcab22ab8b3dfbc8,0xc4dcb4dbcac3df2e,0xfcbcb7afcf3dfcbb,0xdf40f3b8f2dfbf3d,0x104dbc8bac3df1c5,0xbc3df702b16b42b0,0xdf007e5df16b41b9,0xe11df30504df0cc3,0x7e5df9f5dfe23df,0x11df30604df072f0,0x6704df34f0eafd,0x2bf06df11f3c309,0xb44c004df0dc3df9,0xfec3df2b31036df6,0x33df3c023dfc04d,0xd0952b726df104c0,0xbccbb60921133df5,0x955f5df10b01011,0x101b011b2c0dfbb6,0x10d1fbb904df34f,0xb4095fc3df02b12b,0x6df042fbb6022fd6,0x95adb3df012b10e2,0xdf1b233df3dff3df,0xf34f0ef5df0308e5,0x6f5df3176b4d04d,0x606e3df00d3df803,0xf01d3df8030836b4,0xdf0307f5df36b434,0x4df34f02d3dfef5,0x4f0ef5df333df3be,0xb60f04df8bdf3df3,0xdf34f206df971df3,0xdf433df3b608bef3,0x3df072f0044f1136,0x241df3b00014df9f,0xf072fdf5df1236df,0x33df3d0114dfbf3d,0xdf009f5df136df15,0x5df1c0df400803d3,0x1bcc4084d3df81ae,0xdf7ff5df1af5df11,0xabf214df5d3dffb3,0x576df06b49ff3df9,0x3b476b4950f3df40,0xdf006df03b0bf5df,0xdf9e3df07d3df1f3,0x235c5a56204df214,0xca3315516b1e5335,0x58d3dfa5a0e52255,0xcae069e05599008c,0x1e69d3df6e062e02,0xc5e61e2c0c2c2c0c,0x54c5a53c0c404df0,0xad3dfa55a55ca115,0x4ce04df54c58c8c5,0x5445225c57b5a500,0xca8115154c146b0e,0x8c5cd3dfaa552255,0x3df4c504df990550,0xcd04df56a64f9863,0x6085d200b3604df4,0xf92654c14c5733df,0xa0e9fc08c54c833d,0x60b0b8b0ba0ba0e6,0x2200668b0b68b1e2,0x26522fd6b0b804df,0xc9aeb3dfa10c0df2,0x6b1e55c5a5a04df4,0xa55ca2b2b11520e1,0x5008c5ed3dfa5225,0x1933df4cc04df995,0xdf658baf3df64f9a,0x23e0df4cf04df014,0x8bcf3df64f2996df,0xa6df5116b114df65,0x4c65ae3dfafd3df0,0x8c5282e2a122e525,0x5220b820b2002022,0x54c5a33df1e55c57,0xc50e3dfa55a55ca5,0x2dff04df99008c58,0xbfdf0dfdf0df7737,0x4df81a1f6b38f6ba,0xdf604df014df1150,0x6df704dff04df3b3,0xfabfdf0dfdf0df1a,0xc3df884f3df543d,0xf6c3df114df7f3df,0xdf8f3df3e3df2e3d,0xabf0edf0dfabfbe3,0x9c72dfa04df993df,0x6458b58b5994c4c9,0x54455eb6df75441e,0xb8b896df5bb5441e,0xfa5a55662f3df6a8,0x4df99000e68b5e3d,0xdfb51dfabab17f21,0x6b623df6b5d22b51,0xb51dfb51df33116b,0xd0e0d73df05d9229,0xb5d514dfcbb51df5,0x5754c4ccbcb4c4cc,0x705007a115522eb,0x25c5a54c7558c57a,0xa0500aba2b2b552,0xf311b6b41e58c599,0x814dfef5df02044,0x924c60a14df914df,0x208c522743df26b4,0x656005225c54b502,0x5225ca0330100106,0x802b0554c2e58c5a,0x2b099fb2b020e02,0x2bc14df0e05b5b2e,0xdf802044f311b6b4,0x421df02206080c14,0x5d3523421df4b4b,0x301001066d33df60,0xdf5d421df421df03,0x21df4c421df5d843,0xc4c224df5d324df4,0xb4b2b02204c4c0c0,0xe12b002b60117b2,0xe1557b5858a12b00,0x554117b57b582251,0x8a151e1296df1514,0x502202e10e57b585,0x6656005227b54b,0x11a5227ba1001011,0x20b0103e11e57b5,0xb0997b0b0031e,0x5b17b7b15b0e011,0x4bab6c22bc110011,0xfdb6cdb3b3bdb0e,0xb4b833817b7b13b4,0xfdb724df4b624df4,0x551e4bab4b4b943d,0xb7b7bdb6c4b4b54b,0x6cb657b4b4bdb4b4,0xcb5b5baccb006005,0x24df5cb61dcb2c0e,0x5b6bcb0c6b66cb59,0x5bcb5baccbcb1d5b,0xab1517b1180c0c3c,0x557b5858a117d5df,0x10b2b1e12bab512b,0xb7b0b1e131f17b1,0xb6b3df0b0b7b10e,0x411bbc24df7b7b0b,0x4a4df8b4dfc1f747,0xba0c24df47e24df6,0xb2c6b2c6b06ba006,0x6b235df6b66e2f66,0x62ca442ca66725df,0x1726bd24df666b0e,0x4df17462b6f5df2b,0xb70b1752b2b170f2,0x5001134df6b40b11,0xa5eba5775001b1b7,0x17117117511558c5,0x557b5a57ba11711b,0x1711b17122117511,0x997710e7b0e0b7b1,0x1701b17171017011,0xba0b1aa7ba1e1710,0xf747447117799777,0xbd24dfebeb7474a1,0xabeb6bebc24dfab6,0x4477234df76b9944,0x2b1c97b2b8b2b5e1,0xb12b442b2b662b49,0xe12b0b0b1c0b0b7,0xe12bbb1c12b7b7b,0x2b8b2b3e16a5df2b,0x12b42b6492b7c97b,0xb7b2b0e1887c887b,0xb2b4b2b0220bb7c7,0x2b121b102b6052bf,0x52b55fb50b50ba2b,0x6601b1b75750220,0xb50ba2b332b121b1,0x2b02201b1b558c50,0xb102b6052bfb2b4b,0x5858a2b2b12b0e02,0xb42b2b52b52b55fb,0xc54b502208c52296,0xb100106656005225,0xfa5a55225ca2b002,0xdf554c2e58c5334d,0xb1b757502204c434,0x150e051066560051,0xe58c5a5eba2b332b,0x7a0170f5f71b51b0,0x5b5b770071b1b7a,0xeb2eaeba2b112b77,0x27f5f0e71b71b0e7,0xb52e2676700e05df,0x25720b7eba0e2a21,0xa43df24c758c5b00,0x19312bd1fbb534df,0x2757502204c7752b,0x32b1001066560052,0x1e58c5a522eba2b3,0xdf72255b04c71b1b,0xb11734df8c5eb634,0xeb772b2b771b1b7e,0xdfb43df712df78eb,0xe71eeb77534df734,0x7575044074c773d0,0xb5907946656000e5,0x71e5eb5a75eba753,0x500520052099f755,0x28c5282251e2a656,0x575990b81b2e25d5,0xba01521151b16656,0xe1b59b51b221ba59,0xb52e2a022e5224c1,0xb1b21b225d25229,0x352374b7eb022022,0xb107011706676007,0x7ebeb71e8eb2b322,0xb4b2b82b82b3380e,0x1e391e162b62b4b2,0xab432b63b63b84b9,0xc34df6954174df45,0xb2b7b2b02b0b01e1,0xe8a12b02b6b0117,0xb712b0e12baa7ba,0x6955bab90953b2b1,0xb0b0190e011b34df,0xb6b0117b2b7b2b02,0xe8a12b0e191e102,0x2ca0aa00aa0aa7ba,0x66baa25df6b6a2ca,0xa66a662ca662ca1e,0x3b334b84b8822866,0xb3383b84b381e11e,0x1333b0e383bab4b3,0x191013117b2b2b0b,0x513197b5858a112b,0x7b2b02b0b00e12b5,0xa12b02b503e17b2b,0x12b0e12b557b5858,0xe0352bfb2b02b2b0,0x5858a2b5f5df0090,0xb50e2b552b32b9fb,0x2b352bfb2b2b222,0x2b9fb5858a0b2b92,0x2b1b0e2b52b552b3,0x2b6d5df1b1b2b101,0x651212b4c1b65121,0x11b1b10b01b2b1b1,0xfb2b82b65ab21b2b,0x1b336df1b2b52b11,0x5fb5858a91b0132b,0x5002b2b52b132b95,0xa54b4b351100334b,0xb0e353955334b533,0x54b4b3511334b550,0xb0b00e3539554b5a,0xe103b3b0331e4b00,0x4b3b18a3b4b4b3a1,0x2b800e35393ba4b1,0x2b5052bfb2b9b2b0,0x2b2b6d5df1b1b2b0,0x2b52b2b55fb5858a,0xb9b2b02b8052b8c5,0xb1b2b02b5b011fb2,0x2b1e8a2b2bdd5df1,0x2b01fa1712baafba,0xb57547954ab9594a,0xb57b582256d34dfa,0xf151455431311327,0x7b5858a151e1296d,0x2b222b0e153130e5,0x96df52b05332fb2b,0x2b55fb5858a0e2ba,0xfb2b02b2b052b353,0xb5858a0e2b500330,0x7b2b82b52b3532bf,0x12b01330e12b12b5,0x132b0e12b7b5858a,0x446648b58b5a5a53,0x41e50e455fb6df75,0x994e68b6a8b8b994,0x668b55a3b0e5abab,0xe68b6a8b8b2e95ab,0x4b54b5022099bb52,0xb4b30031e1066033,0x2203533554b5a54,0x31e10660334b54b5,0x33554b58584b323,0x56005334b54b5022,0xb4b350e0331e1066,0x350e3511554b5a54,0x3b331e4b00b0b0,0xb4b3a1e106b3ba3b,0x3ba4b14b3b1aa3b4,0x6a002a0e350e3a11,0xa0e2a2320b52e26a,0xab55b0202002556c,0xb0abac43df3b258c,0xf4b4b03ab3b224b4,0xb3a3be34dfabf34d,0xb33113b3bab3b4b3,0xa3b334b4baa1333,0xb4b3b3a10ea4b4b0,0xab22bc33113b3ba3,0xf3bab1e3b221e4b,0xb224b4b1e31e13b4,0x4b3b4b4b33d43df3,0x333b33113b3bab3b,0x208c522ab2256b01,0x656005224b54b502,0x5224b4b30031e106,0x3533111e54b533a,0x56000e5ab58b505a,0x55ca903b94574466,0x3b5ab1e55caba5aa,0xa656500320052055,0x23b528c5282251e2,0x57b5995530e20b0e,0x7ba31320e1516656,0x15110e57b51122a5,0x58c7535b02572331,0x72244df2b100f3b,0x22058c75b1f3b722,0x1066560053375750,0x554b5a54b4b1e31e,0xe5757505703311,0xba94499579466560,0x75753b571e5eb5ae,0xa01330e11b166565,0x131b111b19b5a59b,0x1f6b1e79b73b3df3,0xe43dfbb9b9b1711a,0x11b0e10e9b244df1,0x522757502200e11b,0xb4b1e31e10665600,0x33111e54b5a5224,0x3b032084b84b022,0x84b30031e1066860,0x3b333ba4b3b3383b,0xe61e4bab88b14df3,0xb84b84b4b1e31e11,0x3b61e31e11e63b64,0x5e31e11e31e11e6,0x3b1e374b74b022,0xb1e3112b1e106676,0x7714b3b17cc3b4b4,0x4b0ba02201e3173b,0x911b21066003300b,0xa6c0b6ca2e0ba900,0x12b011010e011e,0x42b2b4997b2b0e13,0xb0b0b1c0b0b7b114,0x5df24b0e2bb1c7b7,0x3b2240fcb22ab20c,0xb2431df82120b23b,0x8b3df26c4b2290f4,0x2f43dfcb22dbcb22,0x24df4b282820b20b,0xb4b8cb644df4b4b6,0x844df24b90f4b0b0,0xdbcb2944dfcb26c2,0x2e4b744df80b20b2,0xb4b4b0b4e4b724df,0xa44dfdbcb84b4b80,0xb80b7b7b0bdbcbdb,0xbcb80bcb7b0b84b4,0xc7b80b4b4b0b80e4,0x9abab1e9c8b9c8b9,0xa1df0e6acac91c1c,0xf77e44dfda1dfacd,0xf1c1c7cf44df254d,0x53fabf44dfacda1d,0x4df1c154df1c1cab,0xba0f8ba0f9f2df05,0xfaf2f9075b0a0f08,0xe0605b099ddaf54d,0xdda54dfababf2f3,0x4dfddf2f05b0071e,0x9c08b9c8b9cf2f55,0x605b09aa90ab5b0,0xe01c00f2f77f2f1e,0xf1c754df05b00ab1,0xbad8b2ead9af654d,0xdf042f541df0d0d8,0xf2fa90d0df2f0d54,0xdf2fa90d9164df,0x7abab0e7abab606,0x73e078b77eb5b0eb,0x673e07979770770,0xc07ab7c54dfa9f70,0xb8bd44dfab6c5b06,0xb0ab3e0ab8bab8ba,0xa9a9ab264df05ba,0xab7f2faafab65b3e,0x77ebabeb72eeb007,0x54df7cc012df778b,0x854df070654dfab5,0x70797977364df1e7,0xb7ab1e7ab7676060,0xb8b778b1e68b63e8,0x1e6112df62e8b778,0x264dfaa77af2f77a,0x7f2f0e99e6754dfa,0xdf7c42dff2f364df,0x2fb0e27d72df7064,0xb250e2a15df915df,0xe2fb2b0e2c96df0,0x1a2bcbacfb2bfbcb,0xe0a0ba0b00b10b0b,0x2b112b1e06b00b0,0xb0e05b5b2e00b00b,0xe0a0ba0b00b2b112,0x10b0b11e06b00b0,0x20e05b5b2e00b00b,0xfcb22ab26c24b0e,0x8232120b23b3b224,0xb6ccb2822ab1e26c,0xb00e0bab8ababcba,0xe06b00b0e0a0b4b0,0xb0a330b10b0b11,0x1e05b6c0b5b4e00b,0x5b070e0a7a7075b,0x802b112b71b1b11e,0xa0e271e075b4e070,0xb244226b6b22a2a2,0x1fa22002a8212120,0xe2a2a0e20b8a66a0,0xca22002a2b220b50,0x20a24b0e255a66a9,0x2920022662002233,0xa6ca2251e2a92321,0x2fa106b019a1551e,0xa01c2fa15b09a1c,0xb05b0e0a7bac2f2e,0xf0c2fa2b112b1e06,0x5b0ac2f2e0a0b02d,0x2e0702b2b005b05b,0xb11e05b070e0a7a7,0x70eb02b112b71b1,0xb77005b075b0a73e,0xc033008ab08702b2,0xe08005b5b081e0a6,0x11b1b15e084b8ab1,0xb5b084e080809322,0x86c922e098ab0e05,0xb02201e8aa006ca,0x29106600330a0b4b,0xa1e0ba1e0ba93321,0xb24b0e23ea6c0b6c,0x1220022662092527,0xbcb227227b121122,0xa24b0e2117712b7,0x2121200226620025,0x11777ba22522a123,0xb2b7b2b02b0b012b,0x2b2b6b6b2b0117,0xe12b1e1ef4df12b1,0xdf7b7b0e87b12b0,0x5e00b70b71e0bbca,0xe00b02b332b11b22,0xb12b10e0770b5b4,0xdf5a4df17b15d4df,0xb2b11f94df3e1eb4,0xb442b2b4964df2b7,0xb0bbb3df0b0b7b12,0xf711bb864df7b7b0,0x4df5b1cfb4df7d4d,0xdfa64df6be94df59,0xdf9e5df864df4b64,0x4df7b25d0df69415,0x8c71c5964df46be4,0xffe5df27b0e246b5,0x12a65df0b2e2f86d,0x64df12b7bcb0e27b,0x7b10b12b3e12bcbb,0xb5e11c4df6a4df1,0x3df0b0b7b10e0b7b,0xdf7b7b10100b0bcb,0xf742e4df411bbc64,0x4df494df5b1c2c4d,0xdff64df6be94df9b,0xdfae5dfc64df4274,0xb8146b554df7b115,0x1df6b2c6b06b8d06,0x66b6bd35dfa6b6fc,0x25df6b335df6b006,0x1df1e04fc1df0e03,0xb6b006b00e64dffc,0x2c6bcb6b6bd64df6,0xa86df56b6361df6b,0xb5406df56b0e66b5,0x1df3c6b3c6b00666,0xb0df6b06b2e0cb36,0x72521c56b3c00cb4,0x5b7c2527c506b58c,0xf365df69459955b0,0x11b1fd2df404e64d,0xb11a2e1296df517b,0xb174df7b7b000e87,0xa0f0e211983dfbbb,0xa280b2aa0e2990e2,0xe2111ea01fa002e2,0xe2396df0f5df27b0,0x7bcb000e27b120b2,0x9b100e1cb274df18,0xdf711496dfa117b1,0x801e13e05b010715,0x5b5b0e010e011e08,0x17b18b11b0e15b00,0x66119911596dfdd1,0x1e170f12d0dfbb11,0xbdd187b7b000e87b,0xdf1f5df4dc47411b,0xfdcdcbb4bb4e4696,0xc00c64dfbb6bd64d,0x4dfbb6b44bbdc6bd,0x7b2b04e1446b6b07,0x2b0c2f2ba2b7b2b,0xe011e00b0b4e06b,0x74df070e05b12b5b,0xf374df05b080c2f4,0x774df774df7dfcc2,0xb0e080a0db1df00,0x8005b005b08db1df,0x87b1e13f5df2b1e1,0x2b7b7b2b882b00b0,0x6b6b2b00e12b7b7b,0xe1bbc2f12b002b2b,0xa15b7c11b17c52b0,0xf1a1374dfa1ad2df,0x1df5e01b1df0474d,0x5b07baa1b1dfa1b,0xb1e02b2b005b05b0,0xb00b10b100b2b112,0xdf0b2e00b00b0e00,0x5b005b07b0b0bdb1,0x2b112b06b00b4e0,0x13e071a17b19b11e,0xe015e0774df7b01e,0x2fac2f05b1e7b5b0,0x4401e16b5b3e0ac,0x1df5b05b5b000fe4,0x6b006b005b05b09e,0x6bd0faac2f5b05b0,0xfbbbbdc1e6b9e1df,0x1e6babbac2f0e0d0,0x1122522fb24b0e2,0xb2b2121b20022662,0xcb2bcb1cfbcb0e2f,0xb1bbcc12a6df2b0b,0xe2a83dfcb1b21b01,0x1122522ec1df24b0,0x232021b0e0226620,0xdfcb1b1e2ec1df2b,0x194691cb874dfec1,0xfc74dfeb3df575df,0x1122fb24b0e2974d,0x2992200226620922,0xe2db3df22fb2b212,0xcbb74dffb2bfbcb1,0x2b2ba74df2b0ba2b,0x200221120a24b0e2,0xa2b2321292002266,0x8551ea01fa2251e2,0x1b1b01991bb6910b,0x1122a0f24b0e21b2,0x29920e0226620922,0xe2dd22a0f2b23202,0xcbdda0f8a0fcb1b2,0x89a0f88b81b1b0b8,0xe6889981596dfdd,0x112b70f82d0dfbb8,0xb81b0e8dd88a0f2b,0xb83cdda0f8a0f3c1,0xea2a290220221a20,0xb0e20b801fa71e24,0x2266200221120a24,0x51e2a2b2320290e0,0x10b81ea01fa1b0e2,0xa1ba23230b1b146b,0x1974df4cc710b01f,0x2df8e74df1b0c3df,0xe18581df81b1b8e7,0xb0ba74df2b0b0e80,0xf1e8581df0a5df82,0x81df3c0b0b88fb3d,0x1e3cd74df581df85,0x2a2a0e20b0ba93df,0xb2620a26226b6b2,0xcb0b0e2a1e2a8282,0xb8ba0f550b8a82ea,0xa0e4aa0a0e4a9a8,0xaa3b3bb74df09940,0xfdda77aa5a5aa0f,0xd74dfaaddadd1eaa,0xb6b22a2a2a0e227f,0x2a8212120b244226,0x81ea01fa0b0e251e,0xea8b8b6b1df550b,0xaa4994791dfaa0e4,0xa6b1dfaabbac74df,0xfaa6b1df5a5a77a,0xa37fe74dfadd1eaa,0xe00e200e2a2f72df,0xe5258c525c820220,0x4e29b20b81b2e21,0x277cb720e9b000e2,0xe2a20b1b21b0e252,0x522f74df29b9b503,0x20220b1b21b0e22e,0x110a4b4bea1df02,0x2b33209a900a0660,0xaa1c3df1eaea1dfa,0x84dfaa01faaea1df,0x20047f384df1ea4,0xe4df2a23f1df24b2,0x20120b21e05b0206,0xe00b0b0083f1df00,0x5b5b0]) b0C b0S b0T rfl (by decide+kernel)
def b2o:=[d6::a46,d6::a9T,d6::a9U,d6::a3M,d6::hT::S7,d6::a9V,a9w,d6::n8::a21,d6::a8H,d6::eS::S6,d6::w7::a33,d6::w7::a21,d6::w7::a28,d6::w7::a0a,d6::fT::T3,d6::0xa0a0f0f0f0f0f0f0::T3,d6::a2T,d6::a22,d6::w2::a20,d6::w2::a2O,d6::a7o,d6::a8t,d6::h0::a21,d6::h0::a0R,d6::h0::X9,d6::eT::S6,d6::r0::a21,d6::a8R,d6::a7q,d6::a8S,d6::a9W,d6::b6::bR::xP,d6::b6::0xafaf0000ffff0000::xV,d6::b6::iB::xP,d6::a4F,d6::a27,d6::b6::b0::s4::yC,d6::b6::b0::cA::yC,d6::a9X,d6::a9Y,d6::b6::a2o,d6::a3j,d6::b6::b0::c8::G5,d6::a9Z,d6::a90,b0w,d6::b6::b0::c8::i9::sA,d6::a91,d6::a92,d6::a93,d6::a94,d6::b6::b0::c8::I8,d6::a3E,d6::a7Z,d6::a73,d6::b6::b0::Q2,[d6,b6,b0,c8,d2,c9,gN],d6::a77,d6::a7W,d6::a8C,[d6,b6,b0,c8,d2,c9,iW,d0],d6::a4D,[d6,b6,b0,c8,d2,c9,h2],d6::a8j,d6::a95,d6::a8k,[d6,b6,b0,c8,d2,c9,e2,d3],d6::a96,d6::b6::a2p,[d6,b6,b0,c8,d2,c9,oH],[d6,b6,b0,c8,d2,c9,cU],d6::a4c,[d6,b6,b0,c8,d2,c9,oI],[d6,b6,b0,c8,d2,nT,d0],d6::a97,a4i,d6::a2S,d6::b6::a0N,d6::a2Z,d6::a72,d6::a3Y,d6::b6::b0::c8::t2::rM,d6::b6::b0::c8::t2::sC,d6::b6::b0::c8::t2::rO,d6::b6::a2q,d6::a8i,d6::a98,d6::a8p,d6::a8K,d6::a99,d6::b0a,d6::a8a,d6::b6::a2r,d6::a7r,d6::a3d,d6::b0b,d6::a2Y,d6::a3L,d6::a32,d6::a3q,a6X,d6::a4e,d6::b0::c8::a2I,d6::b0c,d6::b0::c8::i9::S2,d6::a5M,d6::b0::c8::j9::vM,d6::a4C,d6::b0d,d6::b0e,d6::a8l,d6::a7J,d6::b0::c8::e9::sW,d6::a29,d6::a3O,d6::b0::c8::t2::rS,d6::a4I,d6::b0::a2I,0x5555555500005050::a2N,hR::a2N,0x5555555550500000::a2N,b0f,[cL,b6,b0,c8,0xff55ff55ff50ff50,c9,d0],cL::a2O,cL::a2P,l4::a8b,l4::0xa0a0a0a0a0a0f0f0::a2N,l4::a8L,l4::b0g,l4::b0h,l4::a7P,a8g,l4::a72,[l4,b6,b0,c8,iQ,c9,d0],l4::b6::b0::c8::iQ::rO,a82,l4::a8a,l4::a2P,l4::a8l,l4::a2R,l4::a38,0x5555555555555050::a2N,w1::a3x,a3V,w1::a2N,w1::a3A,a46,a9T,cM::a7Q,cM::a2N,aR::a7P,aR::a2N,dU::a3k,a69,hS::a2N,a9U,z4::a5u,z4::b6::a0R,z4::a0e,z4::a2O,eQ::a2T,bO::a2T,eR::a4a,a4R,0x5f5f0a0a5f5f0a0a::a2N,0x5f5f0f0f55550000::a2N,0x5f5f50505f5f5050::a28,0x5f5f555500000000::a2N,0x5f5f55550f0f0000::a2N,hU::a21,a9V,0x5f5f5f5f5f5f0000::a2N,n8::a8h,n8::a8O,n8::a8P,n8::a27,n8::a71,n8::a8q,n8::b6::a2s,n8::a3d,n8::a9K,n8::a9L,n8::a5I,n8::a9M,n8::a5J,n8::a3X,eS::a2P,0xa0a0a0a0f0f0a0a0::a8h,w7::b0i,0xa0a0a0a0ffffa0a0::a2N,lD::a2P,fT::h0::T3,f1::a3Z,f1::a30,[f1,b6,b0,c8,c9,eD,d0],f1::a31,f1::a3I,f1::a7p,f1::a3H,f1::a4B,f1::a2U,a3T,a3g,a22,a5e,k6::a9c,k6::a3j,k6::a7Y,k6::a2Z,w2::a7T,0xaaaa0a0aaaaa0000::a7W,bW::a7L,bW::a2R,fW::a8k,fW::a2Z,r2::a78,r2::a7L,r2::a72,r2::a2Y,r2::a2P,r2::a2R,r2::a34,aA::a7P,a8t,h0::a8R,h0::a8S,h0::b0j,h0::a4F,h0::a27,h0::b6::g7::zK,h0::b0k,h0::b0l,h0::b6::b0::dL::zK,h0::a3j,h0::b0m,h0::a7W,h0::a79,h0::a3v,h0::a8k,h0::a8T,h0::a2Z,h0::a72,h0::a8i,h0::a8a,h0::a3d,h0::a2Y,h0::a3L,h0::a32,h0::a3q,h0::U1,h0::a4e,h0::b0n,h0::a5M,h0::a4C,h0::b0o,h0::b0p]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4M:LevelN true b0y 7 b2o:=levelStep_fast (nl:=1196) (nx:=b0U) (decHints b0G 6455 [0xe4df2b4b2b4b2b00,0xbce4df3b2b0ab2b9,0xf884b001e13b02b2,0x84df4b3b0022aa3d,0x9005b023bac333b5,0x10e05b02ca1dfac,0xdf2ba2b7b2b7b2b,0x101e11e06b02b0ca,0xe00b0b0130012b00,0xdb2db0e21e05b5b1,0xb20b2ac2c05df2,0xb3df3b3bdb03b21e,0xb23c3df22db03b0,0x5b00b3b3b83b020,0xdf25b04bb44df20e,0xb6c6c0e0053df9a1,0xb009a1df784dfaba,0xab32ababc44df6ca,0xdf0abab06c6c03ab,0xdfcf2dfab00ab884,0xf654df4b72fdf5,0x6df984df19a4df3b,0xf754df64ffd7a699,0xb5fb2b02b984dfc1,0x2b5b0020381e02b2,0xbf44dffb02905bab,0x5df964df2a84df05,0xf054df4b72f331,0x5b84df0b1aa4df3b,0x4f22215df7e12df6,0xc2b84dfc1f154df6,0x82812dfcb2e29c21,0x9ccb29ccb1c20e1c,0x2921c20b0bcb81e2,0x2442266227b28b0e,0xe27bcb1c1c212121,0x21c20e18187bcb13,0x42266227b28b0e29,0x7bcb1c1c21212124,0xe12b12b7bcb13e2,0xf0f84df50f0cb4df,0xaa6e81df2c2ce81d,0x2e06b36fb25df6b6,0xfe81df1e0ece81df,0x4df00f84df00e84d,0xbdf2dfc84df51fd8,0x3fd55df394df65b5,0xf655dfac03f1d1d0,0x955dfa64dfac9a3d,0x3f005b5b555df3af,0xf03f10f5b0ec03f0,0xdf5b4c3df294df03,0x2df194df84f5b394,0xdf1bef2df094dfcb,0x31f2246b215df765,0x5df6b7694df5c3df,0xf1c5c4df21f455,0xc0abff2df694df5b,0xe01b1b005b0999c9,0x9c9c5b0030e029c0,0xb003df794df0e05b,0x58f3ab71df875df1,0xb0e02002e2025b01,0xb02f12df000d4df0,0xe024b2022005b005,0x20e06d4df10e04b1,0x5b22994df24b4b0,0xb09aa91e4b0320a2,0x24b0e01e11e0605,0xa305b34b4b0e031e,0xf158f00f3b331300,0x3b11f335b003a94d,0x15df0b0b4b1e3002,0xb2b93f3b0b0b3b3,0xf0b0bf51df000b2b,0x1dff51df1e0b7c3d,0xb94df0a73df00cf5,0xdf0bf51df0c2b0e0,0xbc94df0cd94dff51,0xb032b13b995df330,0x3ba95df32b2b3005,0xc158f00f3b8a2df1,0x202010222bb93df0,0xdf227b102012e27b,0xcb11310012b228c3,0x21210e2cbe94df7b,0x226622921c27b28b,0xe12e21c227b1244,0x2212bcb1c12b7bcb,0x20aa0e290e202090,0xb00fb2b22a22a2b0,0xc91e4b33aafba2b0,0x10e3b0e6ac3b91c1,0x1c1c4b4b3894df1e,0x4b3b0e3894dfac3b,0xb24b0e21333b3b1c,0xf3b22ab22c5df24,0x24b3212123b3b224,0xb3b22ac3df2ab24b,0x221212253df3b223,0xf384b3b322994df3,0xf144f1333b3b0a4d,0x3b00fc14df0b295d,0xf0b395df3c1da4df,0xf1da4df3b00f814d,0xb252ab5b12df2a4d,0xe2db4df8d3df46ba,0x22565df758c9250,0xb57b2b113a4df05b,0xb112b12b2b010102,0xb1010bc3df0b0b7,0xbb4a4df7b7b12b0b,0x1dcb2c0ecb113100,0xb0e6cb5b86df5cb6,0xbcb0c6b66cb53b53,0x3dfac0cb0cb1d006,0xcb00ccbcb0cb09d,0xf2520c0c00cbac3c,0xfe5df46b9252415d,0xcbfb4df02bd3df21,0x252dd2525a4df05b,0xd3df210f5df46bab,0xa4df05bcb2c4df0c,0x8c92205b02005b06,0xf30bc12df05b0225,0x2df13b00f4c4df72,0xc05bcb5b2256225d,0x3b9d4df655df5951,0xdf655df65ac05b5b,0xf50cb5b8d4dfad4,0xf55b2006b70f2527,0x46b575df21b2515d,0x2fb0e25c4dfdd3df,0xfb0b0e20202b0225,0x2b222b020dc3df22,0xb00cb7a4dffbcbfb,0x27c52b2bea4df0b2,0x599525b02005b323,0xce84df5b755df695,0x33b6f7a4df0ec5ba,0x11442b2b472b4b2b,0xc3df0b0b4b32b12b,0xb115d4df10b0b3be,0x4df3b6b4df4b14b3,0xb10b00b0331331ca,0x5b2e05b815b4e010,0x353df4c21b24c1b0,0xc7a96df8a4df5b00,0x965df21b21b1bbc,0xd21b2fd1b0632b5b,0x665df1b3d69a4dff,0x22aa4df575df21b2,0x1b293fcb0e27229b,0xfc3df22fb0201022,0xdffb2bfbcb102022,0x102b02b0e0cb7b4,0xb00b30b2b0b2b00b,0xf0dffb0b5b7e00b0,0x5baf0dfaf0df0ba,0x5b4e00bdb2dfa0b,0x1323211b1b105b0,0xd5322b0b58f2b5b,0x75df2521536df46b,0x4df6c4df02ed3df2,0x1b1b1bb69b96dfca,0xbda4df375df21b21,0xffd3df675df0b132,0xb33575df58c17c4d,0x4b30b113b0b554b0,0xb000b3b0d3df0b0b,0x303b8b4df34b4b3,0x323b3b0e290e2133,0x3003ba384b3b0022,0x224b3210e24b0e21,0xf384b3b00221d3df,0x4b0b0313003b9b4d,0xb00b0ab0ba0b4b0b,0xe00b0b0e01e11e06,0x4b4b14b0e030e011,0x94b0b331331e05b3,0xb4b30b11443b0b49,0xb3b30300b3b1c0b0,0x11c3b1c34b4b14,0xdf1c22fb28b0e213,0xfcb2266229922c96,0x2fb2b20b21b2a12d,0xfb2bfbcb2b2e21c2,0x96df2b0bcb2bcb1c,0xe3df2213d656df7d,0x6d4df031f28c4df1,0xdf2ba2bfb2bfb2b0,0xb58f2b0e05b00a84,0xaf0df2e0b94df2,0xbaaaf0dfae00d4df,0xdffbaf0df05b1e0f,0xa4df0e05b00fbaf0,0xb015b2e0ae92dfa1,0x2b072ba2bfb2b9b2,0x495df1b111e05b0,0xe06d4df12e0880e,0xa2b05b2bfbfb2b5b,0x58f2b1e05b02b63f,0xb0bf71df0b112b0b,0x1df695df0b42b110,0xc0e0b4d3df0b0bf7,0xb0a94df011453df0,0xf0bf71dff71df0c0,0xb0b534df0b0cab4d,0x2b0058f0c93df0c0,0xf1c2b9fb2b8b2b11,0x662b2b992b2be96d,0xb1b2b2d0dfbb2b2b,0x1c88fb2b2b475df1,0xcfb2bfbfb1812b88,0x2bda4df3c2b2b0e1,0x5df1b2b4cc7f96df,0xe2b9c4df12e3df79,0x4df5c0df5c0df110,0xb31ffa4dfb84df4c,0x5df2ba74df974df2,0xc0df895dfc94df77,0x1d4df984df5c0df5,0xf3e3df5d3df6c3df,0x5c0df0b0b153df31,0xf0e5c0df31f5c0df,0xf31fac4df31fbb4d,0x1f244df2a4df1131,0x68c2bda4dfd93df3,0x75df28c26b656df4,0xf5fa4dfc1f4e3df8,0xb995df2b2b43b211,0xf0b3b3b2b2b5bcb3,0xb2b0b2b3b3b061d,0xb0b061dfa95df0b,0xf0c000e0b3b6d3df,0xc00f0e061df0b00,0xccb0c0b0bfa4df,0xb4855df6b2b2b00f,0x5b7d4df4176df075,0xf6b4dfe1f1c6c4df,0x47b64df955df2c0d,0x6b000f103df8c4df,0x41df473b447b55df,0x4dfab4df5b0b4df3,0x55df69559672df7b,0xf975df55b74df47c,0xbb4df1c5e3dfbd4d,0xdff84df0d55df5b,0x4df9c0a4df3b5b9f,0xf7ce55df65905b2b,0x4f55df6b3b3bcd4d,0x4df9c4df3bb95df7,0x3b203df6b4df5b4b,0xf00fbf0dfbf0df3b,0xdf42af4864df094d,0xdfbf0dfc95dfd94,0x84df7d3df3d4dfbf,0xc64dfab4df00fc,0xdfbf0df00fbf0df,0x7c4dfbb4df3b3bbf,0xfc24df05fac4df,0xf00f3b4df5b4df,0x7b27b0e2203dfe1f,0x226b6b22415df252,0x121122f86df12244,0xbcb12e2bd3df227b,0xe12bcb0c4df12b7,0x27b27b0e211eb4df,0x4226b6b22615df25,0xb121122396df1224,0x10e210e2cd3df227,0xe18cb3c4df187bcb,0x96df58c9111c4df0,0xf2c1f64f22765dfd,0xb8b151dfbbbb4c4d,0xf0e6c1fc1f151df8,0x4df4065dfc1f194d,0x44694df70c6df78c,0xdfaaa75df55c74df,0xc1fd84df151df151,0xec1f151dfbbabba,0x4df1c1cc1fc1f0ec,0x52dfac4df9c4df7c,0x21c24b24b0e228f0,0x212123b3b2266229,0x1c4b3b32e20224b3,0xe29c231e21333b3b,0xe29c8221bcb0e290,0xb8cb1c9ccb32e201,0x252fb2020220b0bc,0xbcb02e2322fb2b2e,0xb22b0ba2b0eab2bf,0xb2bc4df24b4b24b4,0x123b3b2cc4df3b2a,0xe3b1e4b3994df312,0xf3b3b1e31e13b4b1,0xe11e31e10e3bdc4d,0x3b2e84b816e33b31,0x33bab004b3b84b00,0xcb9d4df1c91c2323,0x34dfbc4df5cbac02,0xc4df1c023b9f0dff,0xb203b8d4dff34dfe,0xb121240e231e2927,0xe2cb1c02187bcb27,0xe22c1df20e1832,0x2c1dfcb22c1df1e2,0x28cbfc4df2dc3df,0xe20b0b2d4df0b80,0xcb0e20202290e2fb,0x2fb2bfbcb2fb2b2,0x2b0bcb2b02e2cb1c,0xfbd4df64fb75df21,0x3023cd4df7c31d4d,0xf0b80baccb3bc6df,0xdf2e0b330b0be71d,0x71df0c0be71dfcc6,0x4df0b72fe71df0be,0xc04e0b1d4df0c3d,0x60e21d280be93df0,0xaccb21d82cb261e2,0xbcb83b2e2cbac25b,0x91c9d4df99c9c0b0,0x294dfacac991c3b9,0xc1c9c5b5b165dfac,0xbd4dfcbcb5b5b1e9,0xac7a0df1ccd4df1c,0xacac3b09f3bfc4df,0xe27b2403df3d4df,0x7bcb120202210e24,0xdf2cb7d4df12b27b,0x15d4df0e12b22334,0x222b23b2fb200e21,0xc4df2fb3b2bfbcb6,0xe34df2cb9f0df22c,0xbdb22b2b3b223b2b,0xb3b5b394df9f0dfd,0xbdc4df3b0edb93b5,0x9f0dfab3babbb1e3,0x3c1df23b3bbb1e3b,0xb23c1df8252e21c2,0x2cbad4df023c1dfc,0x4b24b0e20b0ba81e,0x1212002266209252,0x3b30e21c224b0230,0x4b0e21333b3b1c4b,0x20022662092524b2,0x6e3df224b0230121,0xd4df384b3b3210e2,0x92524b24b0e23bd,0xb023012120022662,0xc384b3b30e21c224,0x504b24b0e233b3b1,0x3012120022662002,0xa4b3b30e25224b02,0xb262a2a2a0e2353b,0xa22a82620b20b203,0x9c55a80eacb3b0e2,0xa0e6aa0559a8b8b,0xa559ca0995b47740,0xa1ca3b3ba9c3b3ba,0x220e00e200e2a2a,0x2e21e5258c525c02,0xf4b34f06206df553,0x2df62253bb1f854d,0xb1f454df4b34f251,0x3df3b30e05b3323b,0xdf02ef5df23838f3,0xb1f914df23b690e5,0x1f34f2258c92283b,0x70f21b21b46953bb,0xe23e4df1b2ae3df,0x22662092524b24b,0x34f224b02300210e,0xe4df384b3b3210e2,0xf1b84cc73a6df3b2,0x4e4df11bbe3df131,0x8c29b1df2db0e288,0x23b20b20b203b262,0xe28e3df229b1df8,0x9b1df8b1fcb3b20b,0xb3b0b884cb8cbb1f,0x3b3bb1fcb3b23b85,0x59e41df8b8be41df,0xfd4df0e6b1fb1f95,0x445b0774155dfb1f,0x5e4dfe41dfe41df0,0xb77b1fed4df9e3df,0xf3b3bb1fe41df3b3,0x255df6bfb2df3e4d,0xe4df0e3b70400f74,0x2fb1df2b1f1e4df4,0x1df02022031e290e,0xdf234ffb1dfcb2fb,0xb3321b0e2cb5e4,0xe29b2f93dfcb321b,0x771820e9b000e202,0x89b830e211212272,0x181b0e9b1810b118,0x1b11b111b1b71b77,0x2504b24b0e20e1,0xb02300210e022662,0xba4b3b3210e25224,0x4b04b2e0a884b033,0x4df13e0ab0ae4df0,0x5b32b4b0301100be,0x64df84b8fa1df2e0,0x19a2df811e08a84,0xe04ba4bfa1df00fe,0xe05b0017b4b105b1,0x3033e010c2dfa10,0x11e0955984b84b0e,0x3b0080808086e01e,0x30e010100faf0e0,0x33805b83384b030e,0x84b020013311e08,0x4b4b020e020e0110,0xfa1df24b227e4df2,0xb23e0a228e4df05b,0xb4b84b84b4b12215,0xe103b3b08ba3df8a,0x4b0e3b01e4b00331,0xbde4df3b01e31e10,0x3010101e31e13b03,0x1e4b00322302e30,0x1e1003b0e6a0025,0x4b33a3baa4b4b033,0x333b333ba4b3b4b,0x4b0b02201ee4df30,0x1001066095594b0b,0xdf0b0b4b0330022b,0x4b3b3310b0b3bce3,0x4df3b0f4df34b4b1,0x5df13211b91331fe,0xf4df7f4dfde3df57,0xb4b2b1e0082df2b6,0x11b1b21e09112fb2,0x5bfb2b5b3e0880e0,0xb4f4df00ca0df2b0,0x20e020110e02002,0xdf05b7b22d71df5b,0x21285b23e0a228f4,0xdf0b7b0bd71df1e0,0xb1181e00ba0b564,0xd71dfbe0d71df2e0,0x811805b1e07baa,0x4b2b5e081180e05b,0x1e0602b01251fb2b,0xb5b2e080e011b1b2,0xaf4df002ba05bfb2,0x519c4b4b9c02202b,0x200ca1df0e6ac012,0x1df9c9c033011b1b,0xc1e1c2e9c1cacca,0x112b503dfbf4df0c,0x87b12b1102b1010,0xb2b7b7b2b882b00b,0x2b2b6b6b2b0117b7,0xdf0e1ef4df12b100,0xb012b12b0b0bbca0,0xf00b1e00b00b0e00,0xb005b07b0b0b122d,0x10b0b106b00b4e05,0xfbbd0fbbdc05b5b0,0x1e41e6bbbaaca0d,0x5b0be1df5b05b5b,0xdf40406b006b005b,0xbbe1df6bd0faaca0,0xb3b07e40e01e41e6,0x6b9559bb8b8bdc05,0xe0dc5b001e46b66,0xfbbbbdc6bdc5b05b,0xbabbaca0df4400d0,0xb2c6b2e06b1e41e6,0xb791dfa6b64b1df6,0x6b435df6b00666b6,0x44b1df0e0025df,0x4b1df0005df0e06b,0x5df6b6b0e0205df,0x381df2e0605df6b1,0xf6b6aa6381df2c2c,0x81df2e06b5afc25d,0xdf0005df005d1df3,0x505df381df0e0605,0x305dffcf405df0e0,0x20062e0200603df,0x6021e0608b228b1e,0x8b1e0282820b20b0,0xbea2dfa0b061e01e,0xb0604fe08f3fa80,0xb5e088b8b80b8b8b,0xb7eb1e080bd05df0,0x6071e011750e274,0x5b4e0eb02b332b2e,0x4b802204c0e70070,0x1006600e13312ab8,0xb7b7b0e87b123101,0xb99116670b1e1aba,0x990e68b70b60b0b8,0x527b2b4b2b1e00b7,0xb0b0e012111e092b,0x110e05b12b5b3e00,0x951b270b70b0220,0x70b7b03301211066,0x33117710e7b0b0b7,0xbeb7ab12b12babeb,0xeb0087cc312df77e,0x2b7070992e7eb70e,0x4df6cab00ab0e02b,0x9322ab4b4bab4bd4,0xe011b1b10605b1e0,0x6c5b0ab4e0ab06c2,0xabf05df005b0ab,0x4b7eb0220703dfab,0x1b00667600793327,0x2df77ebeb033001b,0xc4c1e7ab0eebccf0,0x29bf246b954df4b4,0xba54df7b2b010602,0x4df7b524df02b146,0x606a1dfcb711dfb5,0x6cab0e4bababbcab,0x40fbcab3b22d44df,0xab7c5df13b3babab,0xc2abab26c6c83381,0xb0eab6c6cababbcb,0xdfababcbab015dfc,0xbbd1fc54df7b803,0x54df7b09a2b12b01,0xa55602245f4c46bd,0x6ba0b0be54df6c0e,0xc0ea226ca3311a0e,0xaa7b7baa1e599006,0xe6ba422f54dfa0f,0xa0fa81181afd144a,0xaa001fa77aa2552,0x5fd05dffd115df99,0xb90c0df064df6074,0xba164dfad0ea557a,0xda2b2b0b0b11a0e6,0xb99550001fa22aaa,0x5df3e0df264dfaba,0x725ab6a8b015dff0,0xa1e2e05df20e7a0e,0x220b7272002022eb,0xb7364dfeb0e7abf7,0x8a1dfebeb5e7a1f6,0xb0eeb984dfab87cc,0x5020807ab991e7a,0xb5005005b055c90e,0x6b354df4b54c22b2,0x75df1645f229bf24,0xdf46b254df7b1195,0xfcf4df9515df1665,0x6c4b4bab0220215d,0x330100106602339,0x6c41f45fabab6c6c,0xb077ab0cabab6c,0x5b05eb0b0e0502,0x7c7c8897c9115005,0x8146647b88b811bb,0xe87b221e1715df1,0x602c0e07b7b2112,0x6062e02c02c0660e,0x5df0e64df0a45df0,0x2caa2c6ae84df0c4,0x6b0e2dfa6b6a6a00,0xdf6b6ba19fa825df,0xe25df044d41dfd41,0x5dfd41dfd41df6b0,0xf6b035df00f3df84,0xdf2c6b6b06b0e45d,0xb6145df6ba66bd41,0x925df6b60f3e6b66,0xd1df281df0e06b6b,0xf281df06b06b1e04,0xdf2c281df4e0945d,0x62c2dfe35df2c281,0x5dfb9f935df00a6a,0x5af572df535dfd2,0x6b6b1e04b81df0e,0x6b1e0a45dfb81df,0xf2cb81df0f45df6b,0x3c2dff35df2cb81d,0xdfc9fa35df00a6a6,0x36f772df635dff25,0xa0a064a44a62ca66,0xa062f3df6a6a62ca,0xb2e62caa2c6aa6a0,0xfb35df66a6a66b66,0xe0a182dfa135df57,0x605df1e03b181df0,0x45df181df0605df0,0x181df2c181df4e0b,0xa6a64c2df245df2c,0x35df6b903df735df,0x351df2e0613df6b5,0xdf010f705df1e03b,0xe0f45df0c45df351,0x51dff84df0f84df1,0x1df2c525df625df3,0x345df2c351df2c35,0xdf835dfa6a65c2df,0x13df6b635df6ba03,0xa0663b6a2ca66007,0xa066055df6a2caa0,0x6a1e6a2caa2ca6a0,0xb6b66813df6ba6ba,0x5df44ea0dfea0df6,0x5df735df105df93,0xdf0535df0e15df03,0xdf905dfa05df805,0xf3dfd45dfea0dfea,0x835dfd64dfa35df1,0xd4df0635df0c84df,0xcea0df2c2eea0dfe,0x545df445dfb35df2,0x6ba6a6d24df6c2df,0xf60fb03df6b925df,0xa0dfa0e66b6bb03d,0x6bda0dfda0dfa2cd,0x245df2ea6bae35df,0xfa2cda0dfa405dfa,0xf35df6bda0dfda0d,0x84dfa345df2ea6ba,0xa0df6bda0df2c6bd,0xa0df2cda0df2caad,0x5df445df6b0e62cd,0x45dfc03dfd9f6b54,0x2c02c2c0a282dfa0,0xf0945df01e60602c,0x505df0b45df0205d,0xe07e2c552c2c1e6,0x645df0e6055df3e6,0x14f5745df51e2df5,0xdf67fd45df845df5,0xf05ba5f10f05bd03,0xc03f03f1d1d03f03,0xfac05d0df45d0dfa,0xdffa2dfa55dfc15d,0xf5b10f10f5b5bff4,0xdf5b03f03f5b1d03,0xbac02f5b165df755,0xf5bf64df5bb55df5,0xc1d1dac10f5bd55d,0x1d03f1d03f1d03fa,0x65dfc55dfac1d03f,0xface24df7c2dfac0,0x855dfb34dface55d,0x6be03df2cff55df,0x1e6bf81df6b00e6b,0x1df5b1e6b2e403e4,0x81dff81df5bd0ff8,0x44b0df5b365df5bf,0xdf494df5bbb5b1e,0x1e4d0f361dfd0f4b,0xb0df3e4d0fbbbbdc,0x4df1e4c34dfbbbb4,0xf02c1e06bbd5df8f,0x6b0605060503d1d,0xf3c004e5df3e5df0,0xdf006b2e00c0df4d,0xdf0e03d1df6baae0,0x5df2b016df2b0a16,0x70f17b18b11b1146,0x46df0e181bb16191,0xfbb7b7bef4df0e12,0xbb70f12e7b22ae0d,0xb765dfa1c11b11c5,0x211bccbb6d2df146,0xb45b001b1b9f4df1,0xdf8030af4df311b6,0xe09b0600e4df0794,0x1b9b1b9b5b01b020,0x865df001b2e09907,0xe1b3f4df1219911b,0x86f8b8b86f1b1b00,0x2b88bb66bb9170f9,0xf4df1246df1b65df,0xf86f86f5f4df2b2,0xb8ae0df412df70f7,0x70f70f3e86f81b1,0xf70f0175df2b1201,0x304f4df311bc65d,0x3df6f4df18175b08,0x570fc65dfe65df4f,0x4a44a5b1df8b8ba5,0xfa7f4dfabb0ea499,0xb1dfa55a77aa5b1d,0x7fe65dfa7d000ea5,0x55c80e050205c07,0x9b01b1b5005005b,0x51b071b9b5b01b02,0x1f4df1ba9ba001b0,0x1b1b075df1b9b9b5,0xf3df291194e1b0e5,0xf0220775dfa75df6,0x119ac0df4b4bac0d,0xdf0330299106602,0xf3dfb75dfac0dfac,0xdfaa653dfb71df5,0xaab71df975df3eac,0x95df33f03df675df,0xb1495df3300311,0x8474df1a5df9005b,0xc7c91e4b337d0fc0,0xf1c75df13b663b97,0xb4b3894df1e1eb5d,0x4df0e311f3b7c7c4,0x84b8333b7c4b3b89,0x11e3bab84c5df84b,0xb84b221e18c5df18,0xf3b81e3b8bc8ab84,0xdf323321e13b753d,0xb383b4d834b3b994,0xf183b3b4b8231333,0x24b7e4df28119c5d,0x4d24b4b3b994df2e,0xe2bc23b2d75df3b,0x5b080b110a06df01,0xf79d5df10a06df00,0xdf05b081a4df574d,0x5bd75df8e4dffd5,0x605060502bf02c1e,0x6b005e5df2e5df00,0x1e0a03c0cb0674df,0xa11f003c003c00a,0x11b0010b1a06df10,0x303011b5b00b01b0,0xb2b52b2b5fb2b110,0xb46f0e2b1ba36df1,0xba22b2b288a88a21,0x1b011b1b12b2baaf,0xe4df58f12b06f0b0,0xc9fb2b8b2b115b0e,0xb2b2bbb2b62b92b7,0x4df184df2b1b0bf1,0x10e87c88fb2b2b28,0xb3c7cfb2bfbfb2b1,0xdf31f384df1b06f2,0xb2bf75df7f3dffe4,0x40676df00d9a6df2,0xf7ca0485df4276df,0xf0f4df00f477aa6d,0x7b8115be75dff75d,0xf181486b4a5587b8,0x188a88a221e1496d,0xea0e18aa7ba21121,0xa4a66a7b1df8b8b0,0x6df5aa44a71c6df7,0xfac1fa484dfaa5db,0x7b1dfaabb0ea7b1d,0x87ff75dfa7c000ea,0xb987c94b84b833aa,0x1e1ac6df1813b663,0x3b233283b0084b22,0xd0e831833b7c384b,0x1bfc6df1b8cb8992,0x3c3388080882d228,0x2b5fb2b82b3c7c2d,0xafba0088338a220e,0x85df84b4b84b4b8a,0x1185df111e3bab80,0xe3b1e4b3994df30e,0xf3b3b1e31e13b4b1,0xe11e31e10e3b285d,0xb084b34e04b05e31,0x11997b81e305b004,0x7b7b87b220e18144,0x99fb2b3388bb7c00,0x8fb222b2bcb2b82b,0x883c7c00fb2bfbfb,0x85dfae4df0b2b00,0x5b00b774dfa3a5b]) b0C b0S b0T rfl (by decide+kernel)
def b2q:=[h0::a8l,h0::a5i,h0::a29,h0::a3O,[h0,b0,c8,d2,h2,d0,i0],h0::a4I,dV::a7V,dV::a2P,[eT,b0,c8,d2,c9,nY,d0],eT::a2R,hY::a2P,r0::a7V,r0::b0g,r0::a8T,r0::a8Q,r0::a72,r0::a8a,r0::a2P,r0::a8l,r0::a2R,r0::a38,a8R,a8S,a9W,b6::a62,b6::aG::a2V,b6::a5b,b6::0xaaaaafaf00000000::S6,b6::lQ::S6,b6::0xaaaafafa00000000::S6,b0j,b6::bX::a2Q,b6::bR::S9,b6::dH::S9,b6::0xafaf0f0faaaa0000::S6,b6::0xafafaaaa00000000::S6,b6::0xafafaaaa0f0f0000::S6,b6::dI::U4,b6::dI::S9,b6::iB::X9,a8U,b6::aS::S9,b6::0xafafafafafaf0000::S6,b6::0xafafafafafafaaaa::S6,b6::0xc0c0c0c080808080::U1,b6::s7::T0,b6::s7::T2,b6::s7::T9,b6::s7::a0t,a4h,b6::a0M,b6::bY::T2,b6::g7::V8,b6::g7::dL::xO,b6::g7::T0,b6::g7::T2,b6::g7::T9,a6Z,a5g,b6::g7::a0Z,b6::cQ::T0,b6::cQ::xO,b6::dK::T2,a61,b0k,b6::b0::0xf0f0a0a0a0a0a0a0::Y5,b0l,b6::b0::bZ::W3,b6::b0::bZ::zO,b6::b0::0xf0f0a0a0ffffaaaa::xO,b6::b0::s4::Q2,b6::b0::s4::D1,b6::b0::s4::D6,b6::b0::s4::xW,b6::b0::s4::yN,b6::b0::s4::yB,b6::b0::s4::yU,b6::b0::s4::B5,b6::b0::mN::D6,b6::b0::0xf0f0f0f0aaaaaaaa::xO,b6::b0::cA::yG,b6::b0::c8::0xf0f0f0f0f0f0fafa::rJ,a8V,b6::b0::c8::dM::rN,b6::b0::c8::0xf0f0f0f0ffff0000::rJ,b6::b0::c8::Q7,b6::b0::c8::0xf0f0f0f0fffffafa::rJ,b6::b0::c8::0xf0f0f5f500000000::rJ,a9Y,b6::b0::c8::0xf0f0fafa00000000::rJ,b6::b0::c8::0xf0f0fafa0000aaaa::rJ,b6::b0::c8::0xf0f0fafaf0f0f0f0::rJ,a8W,b6::b0::c8::bC::rN,b6::b0::c8::0xf0f0fafafafafafa::rJ,b6::b0::c8::cB::rN,b6::b0::c8::iG::rN,b6::b0::c8::s9::sG,b6::b0::c8::s9::rQ,b6::b0::c8::s9::rS,b6::b0::c8::s9::rO,b6::b0::c8::mP::rQ,b6::b0::c8::0xf5f50000f0f00000::yB,b6::b0::c8::cC::A2,b6::b0::c8::0xf5f5555500000000::rJ,b6::b0::c8::0xf5f55555f0f00000::rJ,b6::b0::c8::iJ::xX,b6::b0::c8::iJ::rJ,b6::b0::c8::aI::yN,b6::b0::c8::aI::rJ,b6::b0::c8::0xf5f5f0f055550000::rJ,b6::b0::c8::G6,b6::b0::c8::K6,b6::b0::c8::K7,b6::b0::c8::k7::yB,b6::b0::c8::k7::zN,b6::b0::c8::k7::xS,b6::b0::c8::k7::R9,a76,b6::b0::c8::k7::D4,b6::b0::c8::k7::yX,b6::b0::c8::k7::xU,[b6,b0,c8,k7,d2,c9,l9],a8u,b6::b0::c8::k7::rN,[b6,b0,c8,k7,iU,c9,d0],a90,b6::b0::c8::cT::yF,b6::b0::c8::i9::zA,b6::b0::c8::i9::B8,b6::b0::c8::i9::xX,a7T,b6::b0c,b6::b0::c8::i9::xU,a91,a92,a93,a8v,b6::b0::c8::aD::xU,b0h,b6::b0::c8::dN::xU,b6::b0::c8::0xfa50fa50fa50fa50::sE,b6::b0::c8::mT::yU,b6::b0::c8::cD::A4,b6::b0::c8::cD::yT,[b6,b0,c8,cD,d2,s0,d0],b6::b0::c8::0xfafa5050fafa5050::rJ,b6::b0::c8::0xfafaaaaa00000000::rJ,b0m,b6::b0::c8::gF::S1,b6::b0::c8::gF::rJ,b6::b0::c8::0xfafaf0f0aaaa0000::rJ,b6::b0::c8::R8,b6::b0::c8::0xfafaf0f0fafafafa::rJ,b6::b0::c8::j9::yU,b6::b0::c8::j9::yT,[b6,b0,c8,j9,d2,l1,c9],b6::b0::c8::j9::xS,b6::b0::c8::j9::S5,a7Y,b6::b0::c8::j9::yX,b6::b0::c8::j9::xU,b6::b0::c8::j9::tG,[b6,b0,c8,j9,d2,c9,l9],[b6,b0,c8,j9,d2,c9,cW],b6::b0::c8::j9::tF,b6::b0::c8::j9::rN,b6::b0::c8::gG::rJ,b6::b0::c8::0xfafafafa50505050::rJ,b6::b0::c8::fB::xU,b6::b0::c8::o2::zA,b6::b0::c8::o2::B9,b6::b0::c8::o2::xX,a7Z,b6::b0o,b6::b0::c8::o2::xU,b6::b0::c8::o2::rU,b6::b0::c8::C7,b6::b0::c8::0xfafafafaf0f0fafa::rJ,b6::b0::c8::aT::xT,a83,b6::b0::c8::aT::xU,b6::b0::c8::mV::xU,b6::b0::c8::fC::rJ,b6::b0::c8::fC::xU,[b6,b0,c8,e9,d2,nM,d0],b6::b0::c8::e9::zN,b6::b0::c8::e9::zD,b6::b0p,b6::b0::c8::e9::vD,b6::b0::c8::e9::S5,b6::b0::c8::e9::D4,b6::b0::c8::e9::S0,b6::b0::c8::e9::d2::wK,[b6,b0,c8,e9,d2,c9,d0,oJ],b6::b0::c8::e9::tX,b6::a5i,b6::b0::c8::e9::yG,b6::a7F,b6::b0::c8::e9::D3,b6::b0::c8::e9::D2,b6::b0::c8::e9::D5,b6::b0::c8::e9::A3,b6::b0::c8::0xfafafafafffffafa::rJ,[b6,b0,c8,d2,l1,q2,d0],[b6,b0,c8,d2,l1,l6,d0],[b6,b0,c8,d2,l1,h2,d0],[b6,b0,c8,d2,l1,l7,d0],[b6,b0,c8,d2,c9,nN,d0],a9O,[b6,b0,c8,d2,c9,dP,k1,d0],a9C,a9D,a9P,a77,[b6,b0,c8,d2,c9,k1,d0,u4],[b6,b0,c8,d2,c9,k1,d0,i0],[b6,b0,c8,d2,c9,k1,d0,l9],[b6,b0,c8,d2,c9,0xffff0a0affffaaaa,d0],[b6,b0,c8,d2,c9,gO,d3],[b6,b0,c8,d2,c9,0xffff0f0faaaa0a0a,d0],a7W,[b6,b0,c8,d2,c9,nQ,d0],[b6,b0,c8,d2,c9,nS,d0],[b6,b0,c8,d2,c9,0xffff505050505050,d0],[b6,b0,c8,d2,c9,aJ,e2,d0],[b6,b0,c8,d2,c9,aJ,oA,d0],a8e,[b6,b0,c8,d2,c9,aJ,d3],[b6,b0,c8,d2,c9,0xffff5555aaaa0000,d0],[b6,b0,c8,d2,c9,0xffff5555f0f05050,d0],a79,[b6,b0,c8,d2,c9,0xffff5555ffff5050,d0],[b6,b0,c8,d2,c9,0xffff5f5fffff0000,d0],[b6,b0,c8,d2,c9,nV,cE,d0],[b6,b0,c8,d2,c9,nV,d0],[b6,b0,c8,d2,c9,0xffffa0a0a0a0a0a0,d0],[b6,b0,c8,d2,c9,cE,d0,i0],[b6,b0,c8,d2,c9,0xffffa0a0ffffaaaa,d0],b6::b0::c8::d2::c9::xH,[b6,b0,c8,d2,c9,l2,e2,d0],[b6,b0,c8,d2,c9,l2,aN,d0],a71,[b6,b0,c8,d2,c9,l2,i0],[b6,b0,c8,d2,c9,l2,d3],[b6,b0,c8,d2,c9,l2,cX],[b6,b0,c8,d2,c9,0xffffaaaa0f0f0a0a,d0],[b6,b0,c8,d2,c9,0xffffaaaa55550000,d0],[b6,b0,c8,d2,c9,fF,f3,d0],b6::b0::c8::d2::xF,a8j,[b6,b0,c8,d2,c9,h2,i0],[b6,b0,c8,d2,c9,nY,d0],[b6,b0,c8,d2,c9,0xffffaaaaffffa0a0,d0],[b6,b0,c8,d2,c9,f3,t6],[b6,b0,c8,d2,c9,f3,aN,d0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4N:LevelN true b0y 7 b2q:=levelStep_fast (nl:=1196) (nx:=b0U) (decHints b0G 7397 [0x70cb1df05b00b0b,0xd4df80774df0e08,0x8005b005b08cb1df,0x995b5b92d5b5b011,0xda2d7ca1c2e5ba5b,0x3b0a7ca7ca1e05b2,0x222e12b1447b2b3b,0x88a8bb485df80e7b,0x1010e07b0e00e12b,0xb5b0be4df106d4df,0x105b11185df17b12,0x2e5bdb5b00105b0a,0xb5bdbde4df3b5b3b,0xbb003b3b285df3bd,0x200b0e03b3ba3bab,0x85df06b441df00b1,0xdf22e00b0900b015,0xfe1df0b5b00bfe1,0x33116b00b2e05b0,0x77b715b01012e07b,0x675e0797917074b7,0x10e07b01330e100,0x7979074b777b5b01,0x5c01330e100673e0,0x5b055c20e05020,0x3b20a16df0335005,0x5df05b0e85df32b6,0x1e5df20d16df0188,0xf05b0f85df3763b9,0x58f11143dfbb885d,0x111c0df45b000e18,0xa94df1853dfbb0b,0x1bcc43b3df705b08,0x1b8f3df31f1084df,0x85df785dfac85df1,0x476be15df7ba6df8,0xf03b3b72e4df00f4,0x81df05bb85dfc85d,0xa781df26e070907,0x5b00781df781df5b,0x31b20b331b1b5b00,0xe01022e09b05b03,0xb071b071b9b1b15b,0x3dfbb9b9b3311001,0xe9b18a94df0e104,0xb1b71b7719b19b1b,0x303320110011b111,0x3311f3b7c7c4b4b2,0x1e1066020091e4b,0x7c34b4b3b4b4b033,0xc6df4b4b2020333b,0x318953df3b314dfb,0x3b95591e4b0b0e,0x495df1066b73df6,0x14b3b00b0e30210e,0x95df3bb95df4b34b,0xe310e33b3295df17,0xb414dfcc6df4b4b0,0xb0b31695dfa53df3,0x595df1c73df3b4b4,0xf4b34b14b3b30b11,0x95df1895df3bc95d,0xdf44313393f33b33,0x4dfec6dff41dff41,0xb3b441e6b225df51,0x9f41df8b8bf41df3,0x6455df6b355df955,0xb3b3b040446b666b,0x46b6b1e46bf41df5,0xf65df773df714df4,0x202575df1b164592,0x24b22d95dff95df1,0x873df3b0e2614df2,0x2252924b24b31e21,0x3220221210662200,0xb3be95df384b3b03,0x2288a88a20201333,0x2b600110fb2b4b2b,0xba22002b1b1b2b00,0xe2522a222b2baaf,0x4b2a22b1b2973dfa,0xb200662200201202,0xb8aa01fa2002b01,0xb4b2b220e8fb2020,0xb2b002b601001fb2,0xfbfb22002b1b0bf1,0x20200b2b3c7cfb2b,0x11fe02dffc7c2d2d,0x66010012d4b4b2d,0x32b00474df1b1ba0,0xa5df7d7c2e2d7c23,0xd85df0b1baa7c7c2,0x3a5df0b311b6b412,0xcdc70bb00b6cb232,0xce94dfbb6b325dfd,0xb666b9559bb8b8bd,0x4bbdc6bdc4e4bb06,0xfdcdc7744bb46b2e,0xcbbbb77711df425d,0x1dfbb9559bb8b8bd,0xb0bb66bb6265df71,0xcbcbdcdc403b4473,0x20bbbb711df0ebb,0xab4b4ba18aa7ba2,0x120e1066a600a033,0x10ea7b17ba1a0e01,0x2b2288a88a20201a,0x2b6002b507b2b4b,0xbaa7ba22110e02b1,0x777ba20200e12b12,0x7051b074b7a0b1aa,0x30e10e0710667600,0x787b1e171777ba23,0x7471b77b110b1847,0xa441e147187b41e1,0x5078b7a446ba55eb,0xba90497667600795,0x4772e46beb73b3,0xa280b0b00ab82e2a,0x2a1e2a2a29aa226c,0x32024b2a22b2252,0x921b2106622002,0xea556ca1e5aa6ca2,0xa9550ab8b8baab0,0xc903b94774a66a60,0xa2020aaabaab1ea6,0x4b7a0b0b87aa77eb,0x1b10667600703307,0x20e7ebeba233921b,0x32024b2a22522a2,0x32921b2106622002,0x4b4b2bc2ab77eba2,0x3b0e4bab4b4b9ddb,0x13b3babab40fdbab,0xbab4b4b83381ab7b,0xb4b4bab7babab0e4,0x252e2522a7b4b4bd,0xe5258c59b225c282,0x183df522641df521,0x2df1b222b5df0b22,0xb1e29b0b8282822e,0x20e79b220e9b1e21,0xdf2cb22641df2552,0xba28280b1b21be83,0x1b2075df1baa5579,0xb9b9b557f74df1b2,0xb0e58b5df559b1b1,0xe1b51b1b51b50e1,0xe2a1b382df1b816f,0xe54b29b9b5f74df4,0x3df2522641df2522,0x820b1b2e2df21b59,0xfa2f82df8223b5df,0x2527544df2a2cd0d,0xb2b53dfa2641df5,0x1df57557282821b2,0x1b0b5e73df8c9b64,0x5df558ebf9b80b1b,0x751b1b7641df556b,0xb858c50b1b1b5575,0xb1be9f0b5b5df1b0,0x3babbcbb5dfab3e4,0xb3e31e13bc53df1e,0xe31e13b4b1e3b1e4,0xe10e3bdb5df3b3b1,0x7b16e33b31e11e31,0xe7b0e171182fbb7b,0x3b73b7979774b770,0x4b1330e1716763b6,0xb4b80e3883b28288,0xf3b83b0e384b3b84,0xe1bc5df1811e3b40,0x1333b80e33bab381,0x9d3b0e2bc2ab4b4b,0x4b3b3e4b0e3d75df,0x3b40f3bab3b2234b,0x3b3bab3b1e31e11e,0x22d01df1333b3311,0x9a5df2822cb2e2ab,0xdf2bcf73dfcb4b22,0xcb223b3b20ecb5c5,0x3c5df8220b21240f,0x227b0b0bcb823322,0xb7bcb211e210e2cb,0x22abcbfc5df4b227,0xf2cb223b23b634df,0xe1ac5df11211840,0xf3df015df7b7b232,0x112bc2bcd53dfbbc,0xb0d5df4b7b4b2e7b,0xe1ab11bbbb2d5dfb,0x1ab11bbbb3bbb3b0,0x4b4b1330e1cc5df1,0xf3df0bab4b0b4b0b,0x113be53df1e3b0bb,0xb1e4b3e30e1ac5df,0x1e314b1e13b4b1e3,0xf110e3b1d5df3b3b,0x3b31e11e30e1cc5d,0xdbdb9d0df4d314e3,0xc5dfaba44df644df,0x4d4d525df4dab4d5,0xbb4dfc5dfbb4d40f,0xa4df3b3b285df4d,0x40fab6cdbabdc4df,0xbbdb40f4ddbba5df,0x3bdb3b3bdbbbdcdb,0xab2d5df0d5dfab0e,0xbab3b3babbb8c2df,0x3b40f40fbb40f4db,0x1d5df3bbb4d40f3b,0x5dfdbdb013dfbb3b,0xa4df0e3b4d40f62,0xb8b3b0edbdc4df3b,0xfab3b3bababbb3b3,0x3bec5df3b40f3b40,0xbbbbb3b40f3b4d3b,0x2e2522a3b3bbb3b3,0x258c54b225c28225,0x2283df5223b521e5,0x33223d5df8220b21,0x52a4b24b24b4b552,0x1212f53df3b23b52,0x3b54b554b3232332,0x5df551e31e154b0e,0x31e11e31e13b554d,0xe9b1e211e29b5e35,0x3b23b7220e74b220,0x20e121f83df2cb22,0xdf274b24b24b4b23,0x63df3b23b3b2ef3,0xb74b4b7232321212,0xb3b1e31e13b4b1e3,0x1e31e10e3b5d5df3,0xbb10807b7b5e31e1,0xe7b17b9b10b1e0f,0x7100115b5b101b17,0xf22546b7755771e1,0x7a1df1080ebeb645,0x9b71a4df8d5dfe0f,0x5b701b1b70eeb7eb,0xe72b112b7700775b,0x319bbd1f0e71b1b0,0x3e2779cd5df2b12b,0x4df20e7cb7229b9b,0xb1b21b2245f2cb44,0x88ab88202086c220,0x1066023396c3c4b,0x4ba877abab932910,0x3b4b2b1883b2b0b8,0x2b442b2b4334b14b,0x173b732b11d36df1,0xb9b88228fb31330e,0xb0e2b11fb2bfbfb2,0x6f0e2b1b1b2b93fc,0x4b4b2e2b5772b24,0x4b183c0df3b0b00b,0xb00e34b4b14b3b1e,0xf1ab1003b3b6b3ba,0x3533bab3a1e1246d,0x2b2b0e82b0808fb3,0x11fb2bfbfb2bfb9b,0xb2b002b2b5b5b2b0,0xa34df72b1b0bf1b2,0x72b772b110e72b2b,0xb87b7b0e8282887b,0x4886b6b840e187b7,0xdf151e1596df1814,0x88228fb1133bb4b0,0xa3df2bfb2b0efb2b,0x6dfb96df2b50e2bd,0xb52b333cac1e2be9,0xdf2b0efb2b88008f,0xb333e2b5b5b2be14,0x12b0e7b2b0e82b87,0x2e12b12b2b6b6b2b,0xb00b04b4b330e12b,0x4b1ed5df3c0df3b0,0xb00e34b4b14b3b1e,0xf1ab1003b3b6b3ba,0x3113bab3a1e1246d,0x383b202084b33a0e,0x3384b3b4b884b3,0x3bab30031e106602,0xccbba14df79b9b33,0xf6b711e9b72a4df1,0xe1911b0e171177a1,0x4b07557755e04b00,0xe0605033110e0500,0x54b36e0801e31e11,0xe0330e05004b04b5,0x90e05c5b33231e11,0xb55abab5ab5b0090,0x643b5ab51e055c8,0x204b4b93b5947540,0xb3b1e4b1841f3b20,0x1ab3bab2e34b4b14,0xe30e191ab1066033,0x50a55a5ca0e33b1,0xc8b55abab55ab5aa,0x400e453b5ab5e455,0x5884b5593b59499,0x334b54b554b85202,0x2351e106600e32e5,0x2b8820208fb351e3,0x53fb2bfbfb2bfb4b,0x2b2b662b02b57723,0xe2b112b1b1b2b100,0x5757a5202022eba1,0x2b1b1b1e5228c575,0x11b1b10050e6502b,0x208fbf9f72b332b,0xb2bfb4b2b2b0b882,0x2b5770303fb2bfbf,0xb1b0bf1b2b102b60,0x20200beb70e2b112,0xbeb70b0b70b70b0b,0x60770303ebeb70be,0x2b002b1171b27106,0x5b07557575e0eb0,0x2b2b1b1b005b050,0xb02b332b11b1b11e,0xe05005b075575e00,0x32b11b211e01b1b0,0x5009090e0eb5b2b3,0x475751e05eb75577,0xb053b579759006,0x5005b04b555c0b8e,0xeb2b322b11b214e0,0xbb6b725df70bb0eb,0xb6beb7bb8b74a4df,0xb667551e45959bbe,0x447470e4990e4793,0x557575a705075eba,0x75906645773e5eb7,0xc501dfab75549949,0xc42f6b0cb0440e0,0x6560e6b501df2c6b,0xb3c6b3c0e6b56565,0x6b06b2e0cba2f6b6,0xcba2fcb82fcb3c0e,0xfcb5656cb6002ccb,0x3c0044565446834d,0xe0cb9dcb3ccb3c0c,0xcb9dcb9d0ecb03c2,0x2ccb2ccbcbfb5df,0x6144dfcb5656cb60,0xc0c824dfcb5656cb,0xf80f000c6bcb6b0,0xc3c3c44404dfcc8,0xc3e80fcccb0cb00c,0x56cccc6b6b2c80f2,0x4df5656cc63c3c56,0xe3c6b3c6ba24dfb2,0x5b005b7cbeb6b6b0,0xeb77ebcbeb76b0e7,0x6934df75656766b7,0xc73c0c0e70056544,0x1546b58c1b51c573,0x5df05b1b3ef5df18,0x5df18e5df06b2b7f,0x2b7b4b2b5e00b07e,0x2b005b295912b5b0,0x7b111e012111e060,0xb7b4b0e0b20200b,0x1c295917b7b17b7b,0xb0e60b00e11cbb,0xb1e21bb033012110,0xf7e0a0f005b0e06,0x1fd195b04ba0f4ba,0x5b0ddfd005b00e2,0xdae5df2b332b5e06,0xb351bbd86df20e1f,0xf2b1bbee5df1dd46,0x12b88202087bbe5d,0x312b7b7b2b7b4b2b,0xe1bbde5df2130e1,0x2b1002b2b662b02b,0x5df0e12b12b0e191,0x88188202087b11ce,0x30e13187b7b87b4b,0xe080e68011bbdd21,0xb7b0e12310119180,0x81b8504df8115df7,0x3e7b6a4df1163df4,0xf41f5df40e17b7b4,0x42f5df5e11e4696d,0xca5e1ce5df1be5df,0xc555c5aa050a55a5,0x5dd6e455c8b555c5,0xe5df0994003e45bb,0x5ca41f5df5453b5d,0x5c555c5aa656a55a,0xb0df6e455c2c555c,0xee5df1e40445bb54,0x2b42f5df0e545bb5,0xb05b0505b58c32b2,0xf5df5b04c1b314c1,0x46896df5472df2b9,0x2b5af5df121b111b,0x4f2b11b2b3d786df,0x2bfb4b2b5e08004,0x2b505b2353fb2b5b,0xe011b1b11e0602b0,0xfbab5df0032b44f1,0xb7c562b305b1e05b,0xb2b5b0024df1b146,0x3355c8c500a55ca2,0xd14df558c52b2b55,0xdf9c0df913df5005,0x8263dfe11df339c0,0xfbf5df5e9c0df008,0x55f24dfaf5dfe11d,0x12b12be11dfcf5df,0xe11df0124dff14df,0x9c5b2b2b0a3df00,0x8b9c8b9c1e05b03b,0xdf0059599c9c5b9c,0xdf0e65b5b551c896,0xb5b0047743b3b2b3,0x8085b113dfbf5df5,0xfb2bfbfb2b1e02b0,0xc5b2b68c2bfb2b5b,0xb786df2b0e02b8c3,0x2bcf5df02b006b2,0x5b04b9c4b9c7e09c,0x6df005b022539c9c,0xb1b11e0605b01c99,0x2213dfdf5df3e011,0x505b0e05b9c1c5df,0xbd96df075146b1c,0x191b11b1bb2c0df5,0x5ca8c5522fd06b22,0xb555c51ca5202022,0x2b2b1c2e5228c54,0x33011b1b10050e65,0x5b51c5c2c5df2550,0x51cf96df8c502200,0xc55331c44f1b146b,0xaca5202022cd01f8,0x228ccdfb8cfbcd8c,0xbac8c924dfcb55cb,0x8c0b0050e65cb2b2,0xaacb0662b0b7d2df,0x55c51c5aa050a55c,0x65451c1c3e55c8b5,0x550995b47540050e,0x5c55c5aa656a55ca,0xc5924df2e55c2c55,0x58d2df56b00e5aca,0xc0df8c0df2e5665b,0xf363dfd11df20208,0xdf4b8c0df4b8c0d,0x1df006df23533e8c,0xc2df0a6dfff5dfd1,0xf0e6106df0034dfa,0x33001b1b0e0d11d,0x344f1b146b1a6df,0x225ca1a3dfd11df,0xc54b555c55ca5202,0x65058bc2df2e5228,0xf033001b1b0e050e,0x1b146b50e5df3a6d,0xa8c5033ef5df344f,0xacb280e206020602,0xb20b5e0a62c222c,0xf1151b4a6df28282,0xdf2b116df1b3d16d,0x47595645df0b1706,0xdf25c8c52e2a456b,0xa3df20b20e5222b5,0x22606df80e20b8f,0xb5b00ba4b0b7e00b,0x22914e05b1e086f0,0x288202087b2b332b,0x9097b7b2b7b4b2b2,0xe02b102b60bb7c0,0xfbb20207b7b220e1,0xb7b4b7b4b7b0b111,0x601abb7c09097b17,0x330e10e0a06df106,0x7b2b1170f35a6df2,0xb2b7b4b2b8820208,0xbc06df030312b7b7,0xe1912b102b602b1b,0xdfbb20207b7b12b1,0xb7b4b7b4b7b18ae0,0xbb70f030317b7b17,0x12119170f10660a1,0x5b0505c5b1a0e01,0xb555c5c555c00909,0xbb570f1e41e055c8,0xb5c06df499400445,0xb04b557b16e08053,0xb132120e14e05005,0xfc16df32b6a6df02,0xdf745df95b256a3d,0x3df426df3b595fc4,0xbfb5511fd21df7a,0x16dffb2bfbfb220e,0xb46f2b2b442b50c3,0xdf0b2b2b1b1b2b21,0x2b97f101b111b7a6,0xc18a3df1b2b482df,0x8fb0b2bb4f2b11f3,0x2bfb4b2b22882020,0x3c7c0303fb2bfbfb,0xbf1b2b102b602b5,0x6df30b2b22112b1b,0xb11b1c1b46df2b8a,0x2451df0b2b11f3c0,0x1dfcb451df81e200,0xf223c5df2451df45,0x6df0b80052cb416d,0x5ca20b0e280b0bc4,0x53355c8c555c22a5,0xa3df216df552b2b5,0xc52e2a50b5ca3df4,0x520e5223d5df25c8,0x20b22ea3df280b85,0x2b882b8fb22e06df,0xbfb2bfb9b2b2b0e8,0xf2b7c16df2bfb2bf,0xc2b2b216df3c516d,0xb2b18a3df2b3d2b3,0xd2db4f2b293df3c2,0x6df11f825df90902,0xd8b2d8b2d7a4df41,0x7c95b6a6df591e2,0xa6df57c7a6df3c3c,0x16df43b0611f57c8,0x5445a3df7386df75,0xba81dfc4f316df5,0xba81df1e0b20200e,0xdf0ba81df0c4b0b0,0xe0c816df0303a81,0xb20b106600b716df,0x8080b2332b110b1,0x5b1e05b08a4b87e,0xf0b2232b11b1b14e,0x16df311b6b42e85d,0x519a6df0b6cb202a,0x111b1b157c5b2b27,0x122157c5b5b0191b,0x555c55c5e05c05b0,0xb2b005b05005b04b,0x2332b11b1b11e02,0x27c257c5b5c4c5df,0x11b57caa6df5b052,0xe00b1df05b05337c,0x9baa0b1dfa0b1df7,0xd5df005b05b005b0,0x1ba06df1e02b2ba9,0x5c5b5b02b112b11b,0xc555c0090905b050,0x57c1e055c8b555c5,0x754006457c57c57c,0x555c5e00b05997c4,0x11b214e05005b04b,0x1df86030b202332b,0xdf6c0df88383dfb1,0x63dfb11df20206c0,0xdf4b6c0df0b0b884,0x3033e6c0df4b6c0,0xfe16dfb11df026df,0x83df600b11df134d,0xb0bf1bf16df10660,0xb480b80b2332b281,0x82a3dfb11df211b6,0x11b6b42f85df0b0b,0xe05c06cb202d16df,0x5005b04b555c55c5,0x21b1b106053e05b0,0x51e5dfba6df2332b,0xb0233d16df11b6b4,0x25c282252e2522a5,0x224421e5258c54b2,0xe06df8220b2126b5,0xb4c5b025b5523322,0xdf11bccbb6021291,0x15b00b0860212806,0x522a6021b2111b1b,0xc59b225c282252e2,0x522741df521e5258,0x22606df0b22483df,0xb82822b23e2df1b,0x706df583df3d0b20,0xb60232d16df81b1b,0x25b8bbb5df20020,0xb6023293f06df5b,0x232916df536b420,0xb33016df6b0200b6,0x4200b60232a16df0,0x2d16df3116df186b,0xb00b0e00b026023,0x4b0b0bee1df0b4e0,0xe05b00ee1df0b5b0,0x6df10b0b106b00b4,0x70e0805b00b33b1,0xdf0d4df80e082e07,0xe05b005b09b88cb1,0x11b1bb06df05b084,0xf1d4df85b02b112b,0x6df11bcc4ca6dfab,0x80e78788cbf981e1,0x80b0b88095df883c,0xbf3c9b88cbf2d4df,0x426df8004dfcbf8c,0x3c88a11df3d80e3c,0x81b1bf16df8683df,0xb8393df3c2b882b,0xe2df546b495845df,0xfbb316df4e2df448,0xdf4959740459a45d,0x5c5df1cc45df6126,0x593b416df03b598b,0x4dfd45df6226df59,0x95ca6df5e4df5b3d,0xdf53b5026df476b4,0xc54b225c4e2a6326,0x21066220021e5258,0x87b55233222b221b,0x15abab7b17b7b11e,0x2dfab112babab12b,0x20e0b7b1b330e199,0x176df12b7b17b7b2,0xdf0b112b1536dfbb,0x10800e87b3311ba2,0x2b117b9b17b7b2b1,0xb012b17a1bb276df,0xdf112bb83dfbb105,0x10e87b1b330e10b2,0x12b17b8b17b7b188,0x2b1bb61190d1bb0d,0x200e0bfb3311ab11,0xdf2bfb4b2bfbfb20,0xb2b0602b1510c376,0xb9b1e1b231b30c2,0x1b0b9b9b2020220e,0x1b151b770b1b1b0b,0x32b1b2b22601b051,0x31b4c0883df3c1b3,0xbfb20200e8fb1b1b,0x3c476df2bfb4b2bf,0xd2b2b06072b2b151,0x2b2b1b02b302b033,0x5d951df951df0e1b,0x5df20205d563df5d,0xdf951df5d4d4df38,0x76df4b951df4b951,0xdf60605d051215d5,0xdf4c03030c0c6783,0x9b01b002b4c4c036,0xb9b9b1b1b9b5b8e0,0x1b151b1b7074b1b1,0x7f1b2b0061b7e051,0xb6e09b01b332b1ba,0xb074b1b1b9b1b9b5,0x1b0061b5e0512151,0x9bcb5df01b332b4c,0xf1b4c136df5b05b0,0x6c5df1b334c3726d,0xb4c236df5b05b09b,0x26df51b651b224c1,0x1b9b5b6e0801b328,0x61b3e05121074b1b,0xb9b9b1b322b81b00,0xb19b9b0b0b11bccb,0x330e1bb19779b9b1,0x209dbb7b7b1ab11,0xab4b7b7b17b7b112,0x60ab03121abab4b,0x1001e12131bb6ab6,0xb202011bccbb9b9b,0x774b1b1b9b1b19b9,0xb601b01b0313111b,0xb9b9b1330e11b161,0xb19b9b2020663dfb,0x2111b774b1b1b9b1,0x1b161b601b01b031,0x2b20200e0bfb1331,0x2b2bfb4b2bfbfb0b,0xb2b06019190c0dfb,0xf2b1b22b392b93a2,0x2e0ba0e1b2b436d,0xea0ba4b0b01fa202,0x82393a8606010101,0x11b1b6df1b232b0b,0xb092b2bab21b2b1b,0x2b2b7b4b2b5b6e00,0x23133e02b95905b1,0x3311b0e0b9b0011,0x719b9b0b1b19b9b0,0xb111b313101011b7,0xb0b7b15b8e00b010,0x595905b17b0b7b4,0xe0ba4e01122133e,0xba4b0b7b17ba2020,0x131a60602b050aa0,0x20220e0b9b033023,0xb1b1b0b1b19b9b20,0xb0591b911b7719b0,0xe0ba03301122601,0x1b0b1b19ba202022,0x601b0501b0770b1b,0x1bcc3d9b9b033022,0xb1b9b1b0e9b20208,0x393971b779b9b4b1,0xb1b1b61b601b01b0,0xb1b31bab003301b2,0x2bfbfb20200e8fb1,0x6019193c0d2bfb4b,0x2b302b033d2b2b0,0x5fadad0e1b2b2b1b,0xad4b0ead202042f4,0xc606012190d0d4b,0x2b7abab703030c,0xbfdab608b7c5df1b,0x9b5b6e0801b22fd1,0xb3e01219074b1b1b,0x11d1fbb1b322b81,0xb11b2b6df2131b1b,0x2b3b6df12bab01b2,0xe87b12b926fa0e,0xb7b4b2b7b7b0e202,0x2b959bb676df2b12,0x2b0312b2b06012b,0x2000e27b221e1013,0xd2f29b227b87bcb2,0x3f2cb0027cb776df,0x9b9b281201080229,0x9b220e11b763dfbb,0xb1779b19b9b1b19b,0xb31193f1cb1b1171,0xb9b2e29b10b0e131,0x20e7d2f29b229b89,0xf282111b2293f2cb,0x1182fbb7b7bca2d,0x774b770e7b120201,0x303676060705929,0x4b85b8e0802330e1,0xe18e0595905b87b,0x7b7b3a093dfbb223,0xe7b2020a1863dfbb,0x59bb876df4b7b4b0,0x103031a6060172b2,0x1b15bae09b02330e,0x1b1074b1b1b9b11b,0x61b7e0591b911b,0x5b016e00b02332e1,0x105b117b7b17b7b1,0x105b4e019c2dfa,0xb013e012e09b03e1,0x1b074b1b1b9b1b15,0xe10061b5e059291,0xb1b9b5b6e09b0233,0x3e0521b91b1074b1,0x1e29b2330e10061b,0xe79b220e9b1e21b,0xf2cb22741df25522,0x2822b0b1b21b193d,0x218c55cd5df4b6df,547]) b0C b0S b0T rfl (by decide+kernel)
def b2r:=[[b6,b0,c8,d2,c9,nZ,d0],[b6,b0,c8,d2,c9,0xffffafafaaaaaaaa,d0],[b6,b0,c8,d2,c9,0xffffafafffff0000,d0],[b6,b0,c8,d2,c9,0xffffafafffffaaaa,d0],[b6,b0,c8,d2,c9,j2,r4,d0],[b6,b0,c8,d2,c9,j2,l7,d0],b0x,a78,[b6,b0,c8,d2,c9,j2,l9],[b6,b0,c8,d2,c9,j2,d3],[b6,b0,c8,d2,c9,j2,eG],[b6,b0,c8,d2,c9,0xfffff0f055555050,d0],[b6,b0,c8,d2,c9,cH,e2,d0],[b6,b0,c8,d2,c9,cH,d0],[b6,b0,c8,d2,c9,e2,iX,d0],[b6,b0,c8,d2,c9,e2,t6],[b6,b0,c8,d2,c9,e2,t6,d0],b6::b0::c8::d2::P3,[b6,b0,c8,d2,c9,0xfffff0f0fffffafa,d0],[b6,b0,c8,d2,c9,iX,d0],[b6,b0,c8,d2,c9,oA,d0],a9E,a96,a4W,[b6,b0,c8,d2,c9,t6,s0],[b6,b0,c8,d2,c9,t6,d0],b6::a7C,b6::b0::c8::d2::wX,[b6,b0,c8,d2,c9,0xfffffafafafafafa,d0],b6::b0::c8::S5,[b6,b0,c8,d2,c9,oF,d0],[b6,b0,c8,d2,c9,eF,d0],a8J,a4U,b6::b0::c8::Q5,a9J,[b6,b0,c8,d2,q2,f3,d0],[b6,b0,c8,d2,q2,e2,d0],[b6,b0,c8,d2,dQ,f3,d0],[b6,b0,c8,d2,dQ,d0,d3],[b6,b0,c8,d2,l6,f3,d0],a97,[b6,b0,c8,d2,cE,d0,d3],b6::b0::c8::d2::xH,[b6,b0,c8,d2,l2,f3,d3],[b6,b0,c8,d2,l2,d0,d3],[b6,b0,c8,d2,gP,f3,d0],[b6,b0,c8,d2,u6,d0,d3],[b6,b0,c8,d2,h2,f3,d0],[b6,b0,c8,d2,h2,e2,d0],[b6,b0,c8,d2,h2,eF,d0],a2S,[b6,b0,c8,d2,h2,d0,i0],[b6,b0,c8,d2,h2,d0,l9],a8T,a4l,[b6,b0,c8,d2,f3,l7,d0],[b6,b0,c8,d2,f3,d0,fH],[b6,b0,c8,d2,f3,d0,t8],b6::b0::R6,[b6,b0,c8,d2,f3,i0,d3],[b6,b0,c8,d2,j2,l7,e2,d0],[b6,b0,c8,d2,j2,l7,d0],b6::b0::c8::d2::j2::rP,b6::b0::c8::d2::vY,[b6,b0,c8,d2,j2,d0,d3],a3F,b6::b0::c8::d2::wT,b6::b0::c8::d2::vZ,[b6,b0,c8,d2,l7,oF,d0],[b6,b0,c8,d2,l7,d0,i0],[b6,b0,c8,d2,l7,d0,d3],b6::b0::c8::d2::wA,a3t,[b6,b0,c8,d2,s0,d0,d3],b6::b0::c8::iP::rS,b6::b0::c8::t2::tE,a4r,b6::b0::c8::bS::rO,b6::b0::c8::y1::rQ,a3D,a4m,b6::b0::c8::aM::rS,a3h,b6::b0::c8::i8::rO,b6::b0::c8::e3::wG,[b6,b0,c8,e3,c9,gN,d0],b6::b0::c8::e3::sR,b6::b0::c8::e3::sN,b6::b0::c8::e3::uC,a98,[b6,b0,c8,e3,c9,l2,f3,d0],a84,b6::a5j,b6::b0::c8::e3::tN,b6::b0::c8::e3::R4,b6::b0::c8::e3::L8,b6::b0::c8::a2G,b6::b0::c8::e3::uE,b6::b0::c8::Q8,b6::b0::c8::e3::B7,b6::b0::c8::e3::sS,b6::b0::c8::e3::xN,b6::b0::c8::e3::tH,b6::b0::c8::e3::vI,b6::b0::c8::e3::wH,b6::b0::c8::e3::wK,b6::b0::c8::e3::uY,b6::b0::c8::e3::vJ,[b6,b0,c8,e3,c9,d0,eG],b6::b0::c8::e3::pT,b6::b0::c8::e3::wI,a6u,b6::b0::c8::e3::tD,b6::b0::c8::A0,a7g,b6::b0::bC::xS,b6::b0::aI::yN,b6::b0::i5::xT,b6::b0::i5::zO,a49,a7h,a7i,b6::b0::a2I,b0b,b6::b0::R8,a4j,b6::a7m,b6::a7n,b6::b0::e3::H0,a85,a7j,b6::b0::e3::c9::xA,b6::b0::e3::B7,[b6,b0,e3,c9,e2,d0,l9],b6::b0::e3::H1,[b6,b0,e3,c9,e2,d0,eG],a3o,bQ::a2R,[bQ,b0,c8,d2,c9,nZ,d0],w3::a2P,bX::a2R,dI::a2P,aS::a2P]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4O:LevelN true b0y 7 b2r:=levelStep_fast (nl:=1196) (nx:=b0U) (decHints b0G 5819 [0xb220e9b0e210e29b,0x2602020522977184,0xe26c233221211216,0xab4b226c6ccb22b2,0xb8626020203229ab,0x9b20090b0b1b223a,0xb0b202081bcc3d9b,0x74b1b1b9b1b0e9b0,0x601b01b0393971b7,0xb23391b2b1b1b61b,0x29774b220e9b2e29,0x32921b6260202032,0x6df10d2b115b6df2,0xb131b1b9111b13c3,0x7b1b131b196b6df1,0x2b7b7b12b20200e8,0x313bb0d12b2b7b4b,0x2b1312b2b0602b11,0xa11b11d36df1e139,0x335517b7b51aa57b,0x9b170e10d10e512b,0xb11b1b1963dfbb9b,0xb11b1b19b9b1a0b0,0xb15111b1b17710e9,0x31b131155f1511b1,0xa59ba1492df111b1,0x5151b15519b9b51a,0xc92df0e11b1155f1,0xba20202e8ab92df1,0x6010101ea8a4b87,0x17b6df1231e10106,0xfbb7b7b2f36dfab1,0x4b0e7b1a2020a63d,0xb1bb976df17b4b7b,0xe12131a60601213a,0xb6df1000e1046df0,0xa1b1b231b11b11b8,0x9b55721b2aa5579b,0x59b6df559b1b1b9b,0xb51b1b51b50e1b0e,0xb582df1b2bd4f0e1,0xb1d4f1b11bab6df1,0xdf1b582df1b2b031,0xbb6df8bda5df2175,0xa1b0221446df6451,0x1b9b9b5202085578,0xb1601b0111e54b1b,0x6e0801331211b111,0x5bfb2b2bfb4b2b5b,0x31b33e02b52b3530,0xc2020a55ca000e1b,0xe2b554b555c8c555,0x3301b31b35560601,0x81bb63df3d9b9b0,0xb1b1b9b1b0e9b202,0x531b371b779b9b4,0x3301b2b1b1b601b,0x9b9b5572020a59ba,0x601b01b0e54b1b1b,0xa2881dfa03301b1b,0x741df52527881df2,0x2b21b20b2c63dfa2,0xc9b741df57557282,0xb0b1b1b0b5881df8,0x55a76df552bfb9b2,0xb752b51b1b7741df,0xb2b58c2b0b1b1b52,0xa1b3cf0b546df1b2,0x223b5df29b9b54e2,0xdf2522e5881df29b,0xb1b693df2522741,0xe8fb3283e2df21b,0xb2bfbfb2822b2020,0x6df2bfb9b2b2bfb4,0x2b752b2b3533cb7,0x2b1b32b58c2b2b06,0xdf2b1b2b1b2b30bf,0xdf221b3cf2b0b646,0xcb222b2e2cb22051,0xea5df2051df051df,0x6df051df84b24b22,0x626020205223cbc7,0xb846df80b1b223a8,0x5ca202046f2b20b0,0x5c8c555c2020a55a,0xb2b55cb6df554b55,0x1b35560602b52b52,0x6f2b526f946df1b3,0x5281e251e2a23534,0xb24b22fa5df25c8c,0x3556260202022e54,0x46f2b20b821b2232,0xfd63df3d9b9b2322,0xb0b202081b1b465d,0xb1b9b9b1b1b0e9b0,0x371b1b0e79b9b4b1,0x1b03d1b1b3d531b,0xb1b2b0e1b61b601b,0x46f2b1b1b4cfe4f1,0xf20e9b4e29b231b3,0x779b84b24b220b5d,0xb21b626020205223,0x9ba232246f2b20b1,0xb9b9b5572020a557,0xb0e5db6df554b1b1,0xb61b601b01b01b51,0x1b346f2b1bf4f0e1,0xb5df29b9b54e2a23,0x202022e54b24b224,0x6f2b20b1b21b6260,0xe0322df2e0233224,0xb9b05b1e0755700f,0xb002bfb9b2b9b1b1,0x2b752b51b1b70e05,0xba7f1b2b1e05b2e0,0x571b01b0a5579ba1,0x55eb6df551b9b9b5,0x10e00e1b51b91b1,0xf3d9b9bacf1b1190,0x8a4df236df11e63d,0xe9b1b0e9b1b01b0,0xb01b1b51b71b771b,0x1b01b1b2b1b1b001,0x1b00e89b1b4c1b00,0x51b771b0e9b111b0,0xa1b2b1101b002e1b,0x9b9b55781ba5579b,0x1b91155fb6df551b,0x1b1191b0111b1b11,0x2e2a1b1b336df2b,0x77a729b9ba0e201b,0x110200922a2a0e29,0xcc3d804df79b9b82,0xb1b0e9b220b0b81b,0xba9911773d71b0e9,0xb1b436df2b0e1ba1,0xe29b1b0b1b291b91,0x79b820e9b0e20100,0x22b2110200122727,0x3df3d904df79b9b2,0x79b9b1b1e9b722f6,0x11b91b9770c6df3d,0xb9b1b2b1192991b1,0x9a4dfab11cc3d9,0x9911779b9b1b0e9b,0xb001b01b1b2b0e1b,0xb810800e8fb1bab1,0xb9b2bfb9b2bfbfb2,0x2b2b7a2b3cd76df2,0x2bd83df3c2b05b07,0xe89b1b110e1b113d,0x9b89b9b1b1b0e140,0x2df1bbb1b0e71b9b,0x7b0e1b0b111e1b61,0x7b2b7b7b2b0e10e8,0xb946dfbbe76df12b,0xf12b11b0e12b12b2,0xb40b6c1df11ba2d,0xb6c1df6c1df41100,0xe40bad5df4f76df0,0x4487b110011440b1,0x4115d4df10b1e148,0xdf84086df1887b7b,0x2e10b2e148418434,0xb9b5b0e01012e080,0x1b071b1b7079b1b1,0xb112b11005b1b3e0,0x7aa801b00ea79ba1,0xdfa79b1b1b9b9baa,0xb1b111b91b9771c6,0x91b01b0905b01b01,0xf11b1a36df2b1b11,0x801b00ea79ba1bbc,0x79b1b1b9b9baa7aa,0x1b70e1b0e72c6dfa,0xb5b1b5b01b01b00e,0x1b36df2b1bf4f0e1,0xfe06d2e01bbcf11b,0x1b9b05b1e07aa702,0xe05b002b112b9b1b,0x2e02b112b71b1b70,0x2e0801b112b1e05b,0x85b0106d4df11e01,0x19b118c5df17b811,0x5b0a117811805b6d,0x636df0b1185b17e0,0x10a1aa7ba001b11,0x7aa9b117b7baa7b8,0xb0101a01fa12b0e1,0x9b9b111b11936df5,0xb801058f0e148fbb,0x779b119b19b1b0e9,0x10101b1b711771b,0xe11b0e11b5b15b,0xf6d4dfde0941df2e,0xdf05b1e07baa941d,0xdf7b7b941df7b941,0x5b00941df7b119c5,0x5dfa73fa8d5df0e0,0xf5b2e05b2e0a11fd,0x110e89b4af11736d,0x8b1b1b0e9b1b01b0,0xdf1bbb791b9779b8,0x1b09061b61b1b2d0,0xb1af11b12b1b91b0,0xb5b2e010e00b0111,0x10b000b005b180b7,0xb5b4e010e080e014,0x80811805b811887,0x1df4e0180b11812e,0xaaa41df1e019e0a4,0x1dfa41df05b1e07b,0x17b7ba41df0b0ba4,0xbbd5df0e05b007b1,0xb2e0a11ed5dfa0b0,0xb0b11836df5b2e05,0x10b110b0bbb0b0b7,0xdf17b0b0e7b10010,0xdf0bbb186df11ac5,0x100e141e10b0b734,0xb113c6df10010100,0x2b2b882b0e8fb0e1,0xb2b2bfb8b2bfbfb8,0x2b2b0d110d93c0df,0x10e1b113d2b2bbb6,0x2df4c6df1b1d36df,0x4df79b9b2b1b1189,0xdf446df173df3da0,0x9b781b1bc65df974,0x5c6df3d79b1b1b3e,0x3d1b1bbb1b1b1177,0x11b1b692df111b1b,0x2b112b2b1e87b1b1,0xab2b112b7b2b7b7b,0x2b112b2b112b11ab,0xf11992df12b11b11,0x1df89b8221df221d,0x41dfbb7ff3df8722,0x6df82b8273df3c88,0x1785dfa74df2b884,0xb221dfbb7eb9b781,0xf2b9b221df4a0df9,0xb2b221dffb9b221d,0x286df4c0df79b119,0x1c36df2b841dfbb7,0xfbb2bbb3c2b71171,0x2df3a3dfbb11841d,0xadada92df592df79,0xd65df42f4b04df0d,0xf40d0ead4ad0ddcf,0x3e11e40e19446c6d,0x73df4c04dfab7b7b,0x7b47babca4df1883,0x711447c6df4ab11e,0x6df1c36df0e142e1,0xb80e1b1e89b3e1d3,0x1b1b1b5df1b0e9b1,0x711b9779b88b1b8b,0x1b61b1b2d0df1bbb,0x146df2b1b0b0e1b6,0xe11e87b1b1af11b1,0x5df17b187b7b12b0,0x981abab8b18b11bc,0x112d0df1bb18ab11,0x111b11e36df81616,0xa4df181bccbb9b9b,0xb1b0e9b811885dfd,0x711911778b119b19,0x11b616112d0df1bb,0x7b7b0e11b11d36df,0xb473dfbb114dfab,0xf13e7bab0e131f0b,0xb8c6dfbbab11cc5d,0x46df1f36df7e1aba,0xbf89b8cbfcbf3e10,0xa11df3d7004df87c,0x1b985df8573df3c8,0xdf2b8c46df82b81b,0x9bcbf3d7eb9b7ea4,0x9b1b1b9b9bcbfe0f,0xf72bcbffb9bcbf2b,0x7a11df3d7386dfe0,0xd2b7b46df2b71b1b,0x93df3d1b1ba11df3,0x546df2b2b3d3c2b4,0xe8789b1b4cfe4f1b,0xb0e9b1b1b0b0b1b1,0x3d79b81b1b5b5df1,0x1b646df2b3e1b0e7,0x2db1b0b1b1b0bf1e,0xdbcb0e203b0203b0,0x2db22dc5df2db3b8,0x229dcb686df060df,0x20b0b3b1e08044df,0x20e0b161df0e00b2,0xdf0b2c0df0c20202,0xdf0b161dffb0b161,0xf0c2c0df161df161,0xcb0b0b68c60b656d,0xb0e2b22cbcb6060b,0xcb7e0df7e0df03b3,0x4dfcbcc7e0dfcbdb,0x6bcb0cb3b03bcb10,0xcccb3b3b3c6b0ccb,0xdb7e0dfcbdb80fdb,0xdb6bcb7e0df7e0df,0x3b3b7e0dfdb6b20f,0xdf756dfcbdb7e0df,0xdf6ba24dfcbcc886,0xb3c3b3b3c6bcc856,0xb6b3b3bcb6bcb0c6,0xb3c44dbdbbb3b3b6,0xcb3b3ba85df0c3bb,0x3bdb3bdbdbbbdbdb,0xdfb24df986dfdb3b,0x344df3b3bccbb956,0xb6b03b6b3b0c3cbb,0xb00ebeb0e3bbb0e3,0x4eb770eeb76b0e75,0x7f0e7676b78d3e70,0xf5b7972df7166dfb,0xdf7c0df5beb7c0d,0x8d05b75b126df77c,0x6df5b6b776b6b06b,0xf7ebeb70b4df5b26,0x7c0dfeb7c0df7c0d,0xdf6b776beb7c0df,0x91df7eb7c0dfeb7c,0xf7da6df77045f748,0x34df7366df77cc2d,0x66dfc56df6b776bd,0xb76b76be33df29f4,0xf6e0df5bdb6e0df5,0xbab5b226df5b6e0d,0xf5b664df05b50f05,0xdf3b3b5bbb5b866d,0x6e0dfab6cdbab2b4,0xe0df6e0dfdb6e0df,0xb3bdbbbdcdbbbdb6,0x3b3b49d1dfabdb3,0xdfabea6df966dfab,0xfbbab3b3babbbdc2,0x3b50fbb9e2dfa66d,0xdbdbbb3b3bbb5b3b,0xb3b2b4df0e3b5b00,0xdb3b3bec5df3b0ed,0xababbb03b6e0df3b,0x63b5b3b50fab3b3b,0x3b3bbb3b3bbbbb3b,0xa8fa8fdbdba8fa8f,0x15df7204df326df7,0x4df0b33dfb66df0d,0x4df6b7e66df76b76,0x3bd66df3be75df07,0x7ebdb73b4df4b4df,0xdba8fa8fdba8fa8f,0x8fdb6ba8f77a8f6b,0x8d1df7dba8f3b3ba,0x6dff66df7703b3b4,0xb7234df7ec2df7fa,0xb3bbd6b776bab3b3,0x6b3b3bc66df0e6b3,0xfe15dfdbdb313df7,0xdf5b4df3bbb7c33d,0xdbdb1e4df3b3bb85,0x4db3b3bdb3bdb7bb,0x73b3b0e70b6df774,0x3df3b70e3b763b6b,0x25dfdbdb6b3b3b31,0x6b4df3b4086df6b9,0x4ab443bdbdb46bdb,0x6b3b6b3b7447c6df,0xb43b43b3bc66df3b,0x42e0eb5b44123df3,0x8b77bb5beb5b5b40,0x6765b75b59597700,0xeb5b43b3b43b3b00,0x7eb5beb4042e075b,0x7eb6df75008b77eb,0x4647475b59797595,0x3b476df5cf700676,0xf7cca25dfebeb73b,0xeeb874df070174d,0xb6df75bb78b77eb7,0x4747ab597975957f,0x5b94497ab5567646,0xf005b03b0e0c81df,0x1df8bc81df5bc81d,0xfc2df1b6df008bc8,0x745b5b65b65b5959,0xfb25dfebeb000e74,0xdf03b0274df72c0d,0xb78b77eb70eeb2e4,0xdf5959770c6df77b,0x5b7176df776762c0,0x1f166df74b6df044,0x1df551df773b747d,0xdf4040d1ff25df55,0xd1f551df7b4df776,0xeb8b551df8b551df,0xd2df2b6dfbbbbeb,0x2df9cb6df3b6df59,0x6d1f60ed1f77591a,0x45bd76df74d1fd1f,0xe76cfe76df706cf,0xb035dfc41dfc41df,0x5df1e46b6be45df6,0xdf6bc41df7d4df48,0x91e48bc41df8bc41,0x6dfd56df6b6b4595,0xe46b6b66b66b6e5,0x3b676df44086df40,0x405b070e0eb5b70,0xbeb77eb5beb5b5b4,0x71c6df0e7008b77e,0x9db6df75971d2df7,0x56df75b5b775b597,0x7f7276df0067676f,0xff45df744676df7c,0x6df5b266dfebfc5d,0x776df74186df6b86,0xf6366df95743b43b,0x95549490d755876d,0xf135dfadad553b74,0xaab74df0c76df042,0xbbadad8bad8b0ead,0x5b6df490d690dfbb,0xe42f5bbbb54bb94,0x490d9442f42f43b4,0x557ab286dfab79ab,0x55ca0505aa55a5ca,0xd5e48b555c55c5c5,0x494554044545bb50,0x8b0d5df5990d4ab9,0xdfab6966df5959ab,0x5a5a57eba53b5976,0xb556b5df5eb5eb75,0x545570e570e58b58,0x6df5d7f757656064,0x92df3b55a76dfb7,0x3b0e05b5b00db5b5,0xb3bdbdbbb5bdb5b0,0xb5b5959abbb008b3,0x743b473b63b65b3,0xb03b0e05b5bdb5b0,0x5bdb3b5b03b93b03,0xb3bdb5df3bdb3bdb,0x955abbb008b3b8b3,0xa80df3b5b3b5b595,0x743b4bb3b63b63b6,0xf3b6b235dfdbdb00,0xbdbdd4df03b08b4d,0x1e48b3b3bdb3bdb6,0x6a80df3b6b595955,0xdb0e49494463b63b,0x9b4df3b6b335dfdb,0xbdb6bdb2e4df03b0,0x59591e48b3b3bdb3,0xb5b0e401e463b66b,0x3b05b03b045b00d,0xb3b3bdbdb46bdb5b,0xbab44008b3b3bdbd,0x6b3b3b6b5959a3b3,0x63b63b6666df3b6b,0x5a3b3b5adba005e4,0x58b554d5df5db5db,0x6064541e5ab0e58b,0xb53bbaf574545465,0x4df971df635dfdbd,0xb5d5df3b0edb3b2e,0x9773b3b8b3b8b3b3,0x6076df3b971df595,0x75dba0e3b763b63b,0xb55db5db57a0505a,0x6064540e53b70e58,0xf5b05b5b053b5765,0x6b005b05b02b1d,0xb5b03b04405b406b,0x1e6b2b1df6babaaa,0xb3b3bdb42b1df1e4,0xe4a3b3bab3e40e0d,0x6b6b3b3b766df6b1,0x41df835dfdbdb1e4,0x3b03b00fbb186df2,0xf3bdbdbbbdbdb3b0,0xc6dfbbab1e3b1d5d,0x3b241df3b3babab8,0xb3b43b43b3bd66df,0xb05b5b040443b3bb,0x5b00705b0c71df5,0x5b05b5b05b0705b0,0xe5bc71df5b7aa75b,0xdfebc71dfeb77eb1,0x72c6df770e0ebc71,0x66df5ba7a770a2df,0xc7f7d76df3e5b770,0x41c0dfa35dfebeb7,0xb7070ab4df186df4,0xdf1e744ebeb70ee,0xe76df0e7e66df71c,0xdf7ebeb44705b1e7,0xccb35df7214dfca6,0xeb7bb4dfabd74df7,0x71e4abeb70eeb7eb,0xf7cc7979779ab7ab,0x77286dfab0e7f66d,0xadb481dfa4479979,0x6ba55a481df481df,0xba1e46b6b55c35df,0x6bab55abdb4df3b3,0xdb1e46b6b55481df,0x49494402e4db3b3b,0x3b56b6b1e453b5ab,0xb00b5110ba1e456b,0x11b15669b5571b01,0x7b0b0e1b51b10010,0xb87b7b810e828288,0x4886b6b840e187b7,0xdf151e1596df1814,0x6df0e1550e1bbe86,0x82251e20502a11c8,0x5220018c57b225c2,0x1226b52244256650,0xb8212825e2df0b22,0x25c8c5283e2522a0,0x22e57b27b227b5df,0xe2df20b6b2522424,0x21122196df820b85,0x8115df7b87b87b7b,0x14673df1e48504df,0xe41e7b1e11c4df2e,0x96df445e17b147b1,0xa03fe1c86df10e47,0x1df091dfa5c091df,0xb55d35df6ba55a09,0xc2c4dfabba1e46b6,0x6b55091df6b5c555,0x4e45cbbbbdc1e46b,0x5bb5d86df4949440,0xdf4456b56b46b1e4,0xfa5c191dfa0e4696,0xf6ba55a191df191d,0xbba1e46b6b55d35d,0xdf6b5c555c3c4dfa,0xbbdc1e46b6b55191,0x5bb5e86df6e45cbb,0x56b6b56b6b46b1e4,0x20502a0e4796df44,0x58c525c282251e,0xb0e268f52566502,0x22a5995ca55222b2,0x1550e6555c8c555c,0x6df51c1e51211515,0x5b5b02b2bc62dff9,0x5005b050ae1df5b0,0x5c5b05b040406b00,0xb6b55ae1df6b5c55,0xe45cbbbbdc1e46,0xbb55a6df4949440e,0x5b01e456b56b1e45,0x5b050f11df5b05b,0x5b05b05b05b0050,0x5f11df5b5c555c5b,0x11df5cf11df5b5b5,0xcf11df5cf11df5cf,0x6df54a6df0e05455,0x6df5cd2dfbd2dfdb,0xb55b55b55b57c56a,0xfe7faa6df9a6df55,0x500e6a998b8b413d,0x8b8b558bbd4dfa50,0x7554541e64458b56,0x6df450544547e2df,0xa6df9900e65bb57a,0x6a998b8bccf50afc,0x50cd4dfa66055df,0x663b658b568b58b5,0xb1e58a6df56e2df5,0xb99a13df500e6505,0xe47446bf35dfebe,0x6b748b77eb6beb77,0x4740467676da6df7,0x7bb72b6df9559477,0xf045dfff0dfff0df,0xc74dfabb6dfa0c0d,0xf0df0c0dfff0dfaa,0xfff0df8bff0df8bf,0xf4bb40e0c0dfff0d,0xc0df0c0dfbb690d,0xd947cf493c6df94,0x7cf5c6df4c6df70d,0xdfa5bbbb0e5bbbb7,0x81df081dfa5c081,0x1e46b6b55145df6b,0xf6b6c4dfabbaa55a,0x55c1e46b6b55081d,0x6b1e45cbbbbdc5c5,0x456b6b56b6b402e4,0xf0e47c6df4494494,0xe5a5aeba5bb55b6d,0xb5df5ebeb55eb5a0,0x464541e58b58b558,0x8cf77e2df5757656,0xdfab6df5982df0e5,0xcdc5192dfbb559b6,0xbabba3e0df345dfd,0xd5dfbb0edcbbc1fb,0xdfbb8bbb8bbb8b2,0xe0dfbb3e0df03b3e,0xb6bb6bb6ea6dfbb3,0xbbab8c6dfabbbaba,0xbaa5bb57b6df7474,0x8b68ba55aa56a8b8,0x9964643e68b558b5,0x5b13df574554abab,0xbeb99554545455bb,0xdfbb47746b445dfe,0x46beb3e4df77a7c4,0x7748b77ebbbeb477,0x67676fa6df76b0e4,0x4459590e7472e474,0xeb5eba55aa55aeba,0x6464541e58b55eb5,0xb5b13df57ab75765,0xf0dfcf0df5bb1e5b,0xfcf0dfcf0dfebebc,0x1fa1f6b6b545dfa1,0x5dfe74df77e65dfa,0x9c4dfab8c6dfabf7,0xe4df77c85dfac4df,0xa1f6b6bcf0df80f4,0xbcf0df6ceb77ebeb,0xeb77ebebcf0dfaba,0xf6bab6ba1f447a1f,0xba1f770b6dfa1fa1,0xb75c6df4c6dfa1f6,0xe47977977a82dfa,0xbcb1e231e211e27b,0xb722977184b227b7,0xf121121626223b23,0xe211e27b23229c6d,0x229774b227b7bcb1,0x21121626223b23b7,0xc1df233229c6df1,0xf200200e231e2922,0xf24c0c1dfcb20c1d,0x16b6b0e20ecbec6d,0x3e29b0b0bcb831e2,0xcb720e9b22000e20,0x1b21b0e2cb0e2977,0xe2000e2022a280b,0x1e5258c52eb28020,0xe2022a0b72210e2,0x8c525c290200e200,0x55222b0e21e525]) b0C b0S b0T rfl (by decide+kernel)
def b15:L LN:=((b2l++(b2m++b2n))++(b2o++(b2q++b2r)))
theorem b3U:LevelN true b0y 7 b15:=LevelN_append (LevelN_append b4J (LevelN_append b4K b4L)) (LevelN_append b4M (LevelN_append b4N b4O))
def b3Y:=toC16 b15
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b3W:1424=b15.length:=by decide+kernel
def b2t:=[0xaaaa::a2N,0xa0a0a0a::a2N,s1::a8X,s1::a2W,s1::a7S,s1::a8m,s1::a3p,s1::a7M,s1::a2X,s1::a3x,s1::a7V,s1::b6::b0::0xf0f0f0f050505050::xO,s1::a8V,s1::a7N,s1::a7O,s1::a7P,s1::a3A,s1::a2O,aW::b0r,aW::i6::T3,aW::a7M,aW::a7Q,aW::a7O,x9::a7N,x9::a2N,g3::g8::T1,g3::a2W,g3::a7R,g3::a7S,g3::a8m,g3::a7M,g3::a8b,g3::a7Q,g3::a7V,g3::a7N,g3::a3k,g3::a20,g3::a2O,y6::a7O,y6::a2N,n9::a7P,n9::a2N,bH::a7P,a9d,y7::a74,y7::a7S,y7::a7P,a9e,iY::a7O,s2::a74,s2::a7M,s2::a7O,a9f,jC::a74,jC::a2N,i2::a8X,i2::a74,i2::a2W,i2::a7S,i2::a8m,i2::l5::T1,i2::a7M,i2::b6::b0::0xf0f05050f0f05050::xO,i2::a7V,i2::a8W,i2::a7N,i2::a8e,i2::a7O,i2::a7P,i2::b0s,i2::a7U,i2::a70,i2::a7L,i2::a3k,i2::a2O,jE::a2N,0xf0f000000000::a74,i3::a74,i3::a5y,i3::a7M,i3::a7Q,i3::a7O,i3::a7U,i3::a7L,a5s,p4::a7N,a8n,a9g,g8::a7R,g8::a7S,g8::a8m,a9j,g8::a7M,g8::a8b,g8::a7Q,g8::a7V,g8::a7N,g8::a7O,g8::a7P,g8::a3A,g8::a23,g8::a2O,bI::a2N,aX::a2N,a8x,a8y,e7::h4::S7,a88,e7::l5::S7,e7::a47,e7::k6::S7,a89,e7::a3Z,e7::a30,e7::a31,a8E,e7::a3H,e7::a4B,a9h,w5::a3Z,z5::a31,hA::a3H,u5::a2U,jV::a7N,w6::a7S,w6::a7M,w6::a7N,a9r,dD::a7S,a9a,e4::b0t,e4::a7S,e4::a5K,e4::a8r,e4::a7M,a8d,a8z,e4::b6::b0::c8::cC::rJ,e4::a76,e4::a7N,e4::a75,e4::a77,e4::a7O,e4::a7P,e4::b0u,e4::a7U,e4::a70,e4::a7L,a8A,e4::a4a,a8F,a9b,kD::a2N,kI::a7S,h4::a7S,h4::a7M,h4::a7Q,h4::a7N,a9u,h4::a2O,hH::T1,q4::a7O,a8D,i6::a8r,i6::a7M,i6::b0v,i6::a8s,i6::a7Q,i6::a8U,i6::a9s,i6::a7N,i6::a75,i6::a7W,i6::a7O,i6::a7P,i6::a7U,i6::a70,i6::a7L,a9m,i6::b6::b0::yX,a9Q,w0::a7U,a9R,y9::a7L,kM::a2N,a5t,kV::a7M,u7::a8r,u7::a7M,u7::a8s,u7::a7Q,u7::a75,u7::a7O,u7::a7U,u7::a7L,fP::a7Q,z6::a7M,l5::a7M,l5::a8b,l5::a7Q,l5::a7V,l5::a7N,a9v,a9N,u8::a7Q,a9k,a3G,o7::a7P,a8G,d6::a8b,d6::a9S,d6::a8s,d6::b0i,a8w,d6::a7Q,d6::a8Y,d6::a7V,b0w,d6::a7N,d6::a75,d6::a79,d6::a7O,d6::a7P,d6::a7U,d6::a70,d6::a7L,a8f,d6::a3W,a7X,a9x,a9y,b0f,cL::a70,a8g,l4::a7L,a3M,z4::a2N,hU::a2N,n8::a75,n8::a7O,n8::a7U,n8::a7L,n8::a4a,a8H,b0v,lD::a2N,fT::T3,a2T,k6::a7V,k6::a7N,k6::a3k,k6::a2O,0xaaaa0000aaaaaaaa::a2N,a9n,r2::a7P,a8I]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4P:LevelN true b0y 8 b2t:=levelStep_fast (nl:=1424) (nx:=b3Y) (decHints b0G 19571 [0x6df0e04b0e04b3e0,0x42e062e090e057,0xb704fe04b2e03001,0x14b1e104b1e074b4,0x1e31e10e05b001e3,0x4b0e04b3e01e35e0,0x10e018e0676df00,0x54b301fe04b2e030,0x1e31e104b1e04b5,0x35e01e31e10e05b0,0x10203dfab10101e,0x1ab17b18b17c1991,0x4bab08803e141619,0xab0e5bab0117b4b,0xbfcab7b7b13311a0,0x7bab1a5f11b80dfb,0xababf3fbbab7b10e,0x1df0e030fbe011a1,0xe060e0c93df0e02a,0x50f0040e09a3df0,0xfe004f002a1df5e,0x80df84fbe02a1df0,0xb8bb20fdbbbdbaab,0x3b8ab80dfabb83b3,0xdc4df8383b3b883b,0x35363935383832b3,0x34b84b8088033131,0xb84b381e103b3b03,0xe383ba4b3b383383,0x80e09e4df8033b0,0x8200b072e090808,0x11e05b080e0a84b8,0x84e08080833818a,0xb5df325df2e05b5b,0x55df9e01a1df5e03,0x21a1df24b2031e0c,0x20b20e05b00ebf2a,0x4ba4b1a1df00fe01,0x5b0017b4b105b1e0,0x5df82e01a5fa10e0,0x12e080808080e04b,0xb8a84b84b8032010,0x80e01e11e05b080a,0x84f0e03b00808080,0x3384b0331e010100,0x313311e0833805b8,0x303306b5df425df3,0x32e0330985df304b,0x4b4b2b4b4b2b1e30,0xbfbf3b0ab2b63f2b,0xb01e4b0e01e13b02,0xf3b01e31e104b0e3,0x101e31e13b03bf8,0x4b2e090e02e30301,0x4b2e03ae0e16df00,0xe104b1e01e4b3de0,0xe31e10e05b001e31,0xf8383832b2e35e01,0x3133b3639383376d,0x83383b808084b331,0xe384b3b84b4b83,0x9f181003b3b5b3b8,0x3180e33bab381e10,0xe0676df808080e0,0x838e080301015e08,0x5b080e04b084b4b,0x330e05b1e31e11e,0x8083e08080e16df0,0xb38e080301012e09,0x30e05b004b04b884,0x78f001e31e11e03,0xe0cc6df809050808,0x8080e080200b082,0x5b04b88a02df84e,0x53f8105b084e05b0,0x70808080e083381,0x20b17df8010e014e,0xb5b010e01014e080,0x3e0a88ab05b4b887,0x8b1a11330e1005b8,0x101e1416191517b1,0xdfa1010637df1b10,0x180801ea7ba11f27,0x4ba4b7b7baa7b1a1,0x5b00e1a11aa19faa,0x3313b6f1a11a15b0,0x932e019e04b5e01,0xb1e01e4b3de04b2e,0x5b003322331e104,0x22336e032231e10e,0x8b08b5b5b05b5b03,0x776df5b900a1df5b,0x5b6065b5b095b5b0,0x5b5b0a77df5b405b,0x5b05b5b050f5b3b4,0x5b005b05b00a1df,0x5b3b5b05b05b05b0,0x1df5babaaabf8f0e,0xdbbbdcdbbb1e5b0a,0xb19faab0e0db3b3b,0x2e5ba3b3babaf3fa,0x3bb3b3bbb5b3b3b,0x10e01313ad2df710,0xf9b1100115d2df0b,0xb1071cc2df7b1181,0x7b74b75e100115b6,0x1331173b663b9779,0x7b7117122fbb7b7b,0xf3317117717b710e,0x2b07fe3ec4df894d,0x4b4b2b4b4b2b82b8,0x4b4b3931e162b62b,0x31e11e63b64b84b8,0xe34b31e11e63b61e,0xb5df525df6e31e11,0x35df032585df2307,0x45df4b3390f4b33d,0xec03310f3b302b36,0x1c1c91e4b1e31313,0xf1e10e3b0e6ac3b9,0xfac3b1c1c4b4b314,0x34b4b3b4b4b0e314,0xf31333b31c333b1c,0x16df830936df406d,0xf4b336d4b330033a,0x335b3b302b3706d,0xc7c91e4b1e313130,0x94f129f13b663b97,0xb7c7c4b4b314f1e1,0x3b4b4b14f0e311f3,0x313a333b7c34b4b,0x1d26df012ea7df21,0x1756df7b11f0f9b1,0x131e140118d6b107,0x7df71323427df213,0x71182fbb7b7b11a1,0x717b4b771e7b70e1,0xb63b73b171179797,0x31324f1711716763,0x31df78f082928013,0x3c6df88905988b8c,0xdf220be3f80b0660,0x2285852e8ab88c31,0xf3c4b88c31df59f8,0x9f8c5fc31df8c31d,0x3c883b3b8550e3c6,0x233281a4f813bc6f,0xe39933030b0b39f8,0xf0e34b0e34b0e301,0xe363039303676d,0x84b4b0e310e310e3,0x1e3b8c5f8ab4b84b,0xb3d5f3e31e13bb5f,0xb31e13b4b1e3b1e4,0x10e3b79f3b3b1e34,0x312e31e149f2e31e,0x1e101fe3363df13e,0x2e189f5e14b11e5f,0x8ab4b84b84b4b313,0x4b1e341cf1e48d6f,0xe6f441e344b1e41e,0x400e46b4045e30e4,0x1e48c3df593df440,0xf0e430f0e4393df0,0x60e4d93df0e4111d,0x11df2e6b0e4bd2e4,0x6b440e6bb7f6b6b1,0xf6b6b3b6b3b6b0e4,0xf0bdb0b111df111d,0x440b07f0b41f111d,0xf0b3b3bf5f0e499f,0xdf1e4db6a0dfdb41,0x9f44db3b3bdb4111,0xe417f3b3b41f0e4a,0xdf504df4c0031cf3,0xdf4c0e04c34c3174,0x4c004c4c964df434,0x4df54c96f0df8b8b,0xf0e4c0660994c565,0xf4b4b6f0dfababd3,0x6f6b445d0b0b6f0d,0xcf4c052df146b6bf,0xf5cf3327f114c4c7,0xb0b0bab6f0df6f0d,0xf4cb9f5d07f5d5da,0xdf4c6f0df5d37f47,0xcc9f0c5d57f0c6f0,0xe4c0c0c4c4cd9f4,0x3a383fc4dfab3d6f,0x313536393534b34b,0x331e4bab0b0b27f3,0x189f12b1e143b3b4,0x3b1817f3b4b4b3ab,0xe3ab1ab3bab4b14b,0xf0b0b323310e33b0,0x220920b30b3be4d,0x66090ba96c0b8b0b,0xc0b4b0e0b770b0b0,0xb0b6b6b0b4ab0b6,0x110b0b8cf0b0b144,0xbab1e0b6cab330b,0xab0cab6c0b6c0c1e,0xb38770bab0c0b0e,0x34b34b302209b5df,0x313033b01c3a45df,0xb4b0b4b0b3315f3,0x3b6b3b0b4ab0b6cf,0xb1e5f12b1e1443b,0xb0b3b37f0b0b4b3,0x34b4b14b3b0e30b1,0x310e33b1e9f3bf9f,0x3ab31e5dfabab003,0xbab0ab0d5df0e0ab,0xba6d5dfaab96c8b8,0xcab770dab066099a,0x6f6cab0e4babab4,0x144ab0e6bab40b0b,0xb11abab172dffdab,0xbabab0b6c6cab33a,0x1e6cfd97f41f45f0,0xbabb4ffdab0c0eab,0x6df3ab77abab0ca,0x4b34b30380a36df5,0xb1e313033b07c3a3,0x4ab27fc62dfab1e4,0x1372df13cf143b3b,0xb47fe4f4b4b30b1e,0x14b3b0b0e318f5f3,0x4f126f3b4cf4b34b,0x26df383310e33b3d,0x3876dfab34b34b3a,0xb4b33133b36393ab,0x841f3b0b67f0bab4,0x4b14b3b1e4b3d4f1,0x3b3b6b3bab40e34b,0xab1e1672df1ab144,0x33bab0e31ab3bab3,0xb20b7df20b0310e,0x9f31df0b8b0b46f0,0x3fe6df20b30b3955,0xb0660bc6df0b0b32,0xb0b0bf31dfa6f0e0,0xbe4f1e0b0c2e0ba,0x1df0c4b0b0bf31df,0xaf0b4cf31df0bf3,0xb0b440b0be7f0e0c,0xb1af0b0b146b6b0,0x30b3c7fd7f0b110b,0x140180e0b0c0c0b3,0xe41414141414104,0xfeb0dfb8f41257df,0xfeb0df0b7b0beb0d,0x499f1e40bb9f0b97,0xf7beb0df0b1180e1,0xf4eb0df1e47beb0d,0xdf0b0beb0dfeb0d,0x4972df4481187beb,0xf2cf0b1af0bf4f0e,0x44c42df2e4811877,0x1e5f0b119cf84411,0x1419414914141414,0xf070df41767df0e4,0xb8bf8bf7b7b8bf8b,0x4abd9fc9fe7fb4fa,0xaf772dfa7f4a9f1e,0x126f16f87ff32df1,0x8bf6c7b8bfabe9f1,0xb8bf8bf48bf1e4ab,0x47b117b7b8bf8bf7,0x11e4b72df4a72df4,0xf44113e4ab11ab0e,0x9f0cf11572df472d,0xe45b0e4c36df0e48,0xf44945f0df0e48b0,0xe4991e4797df976d,0xf0dfbd2e46b0e460,0xf5f0dfdbdb5f0df5,0x6bab57f0afab5f0d,0xe4972df441e6bc4f,0xcdbabf9f3b3b4cf0,0xe41e6b5f0df6bab6,0x4db3b3bdb45f0df1,0x1e4b72df4a72df2e,0xb6b6b1e4ab3b3bab,0x220e6f3e46b6b3b3,0x4110180718181810,0x7b22617df8110011,0x80e7b220e18110e8,0xdf88abbbbcf814b8,0x8bb3b83b83b17382,0xe1acf118118182df,0x34303f72df123320,0xe34b0e34b0e300e,0xe3630390e3a76df,0x4b4b0e3130310e30,0xb8282df8ab4b84b8,0x2e31e13b082df1e3,0xb4b1e3b1e4b482df,0xccf3b3b4b2e31e13,0x1e3582df31e10e3b,0xd36df116e33b31e1,0x416191417b18b1a1,0xdfa27df1190e1411,0xdf192df7b7b11b27,0x2dfdcfb82dfbbe82,0x7b1a092df982df59,0x792df17b4b7b4b2e,0x1ab11bbbb992dfbb,0xab115bb3bbb3b51e,0xf11b331e1692df11,0xe3e36df303a82d,0xe340e34b0e34b0e3,0xe310e300e3630390,0x492dfab3e4b0e310,0xc82df1e3babd82df,0x4b1e3392df31e13b,0x4b31e13b4b1e3b3e,0xe3b892df3b3b1e3,0xb31e1f82df2e31e1,0x9b1b8b1ba1b16e33,0xb1b41b64897df51b,0x11b52f1b1b647df1,0x1b0a5579ba237df1,0x9b5570a2df1ba1b0,0x52a2df559b1b1b9b,0x1b501b01b50e1b0e,0xdf1b1a2dff32df0e,0x1df0e04b3e01b982,0xf6df7e0086df0027,0x2e0737df0e030e0a,0xe0755700fe0271df,0x71df9b1b1b9b05b1,0xe05b009b271df9b2,0x4c5e0575751b1b70,0x81b81b911b1b4c1b,0x41b6b4119b1b4b1b,0xf43df11b053df11b,0xe11b11b11b11b11b,0x9b114af0e11b11b3,0x17712b9b9b2b10e8,0xfb2b4b2b82b82b4e,0xb2bab2b52b62b0e1,0x9b2b82b82b9a4df2,0xb2b152b52b11fb2b,0x2b2b36f12b8a2df1,0x2b1512b55fb5858a,0xb8b1ba1ba1b2b2b5,0xf1b1b41b640e19b1,0xbaa27df1b311947d,0x9b55781b1baa5579,0x5ca2df559b1b1b9b,0x1b51b1b50e11b10e,0x11b13af2b1b0cf0e,0x1b046df801ba82df,0x4b9b731df1b0873f,0x1b0e1731df9b4b1b,0xf8a2df1b0561b650,0xfab27df3af2b107d,0x7557731df8a8731d,0xb1b152afa8991df5,0x1df575572b112b11,0xb1b15731df8c9b73,0x5ba2df552b112b11,0x112b11b1b1991df5,0x112b112b11b1b12b,0x21b7df22189f14af,0x228d6b20729b29b,0x1252f22a47df1b24,0xe9b1e21b3e29b82,0xf27292977cb78b22,0x2622102df2cbea2d,0x11b28280b1b21b6,0x71b71b9b1b4b1b11,0x1b441b1b60f6b1b4,0x1be43df11b153df1,0x1b11b11b11b1e121,0x9b1105f0e11b11b1,0x17712b9b9b2b10e8,0xf2fb24b21221221e,0x2210f5b201c2b45d,0xe2165df2b20b2ec0,0xcb2272ecf2fb29b0,0x22801dfcb220c2df,0xb28b2df12cb2df1b,0xcb12e24b2df22fb2,0xbcb2bcb6affb2bfb,0x21222b2b6b2df2b0,0x28d6b2072729b29b,0x82322c47df1b2402,0xb220e9b1e211e29b,0x1df2cb7220e79b89,0xb21b3b2df2cb2280,0x72df1227af2b20b1,0xb24b9bed0df2112f,0xc76df792ed0df9b4,0x6fb2dfcb029773f2,0xdf1b40801dfcb626,0x7df7af2bb07dfcb2,0x29b2ed0dfed0df61,0x1dfcb208f27ed0df,0x2b21b212f7fcb280,0xed0dfcb7eb9b7212,0xb19bed0df4a0df9b,0xdf11ed0df2b11b1,0xcb7fcf801df72bed,0xb112b11b1b1801df,0xf112b112b11b1b12,0xb1151f11b1e5f105,0x6b471b71b9b1b4b1,0xdf11b253df11b41b,0x1b11b0011b0e1d43,0xb1e101b1011b11b1,0x7712b9b9b2b10e89,0xe1df0e04b3e01e1,0xf7e090e0f76df0e0,0x707df00757dfe17d,0xaa702fe00e1df2e0,0x12b11b1b105b1e07,0x11b1b10e05b002b1,0xb0901e15e02b112b,0x991b01b0c13df1b1,0xdf71b99b1b8b1b11,0xb41b1e4991b1bcf2,0x2df0b1b09f2df111,0x9b1b9b1b001b1b6d,0xb41b00445b41b011,0x4fc79b9b0d2df111,0xb49b49b7141b122f,0x4141b1445c2df471,0x1f11b0300e10101b,0x1b71b9b1b4b1b115,0xf11b3130e11b1e47,0x11b0011b0e10d43d,0x1e1041011b11b11b,0xe11b16c2df49b9b,0x1b14719b1b19b40b,0xdf0e030fbe01e141,0x60e0e93df0e01e0,0xdf0e0ab3df0e08d0,0x2df001e0df5e0ca3,0x47e01e0df02fe0ec,0x62faa22f8c2df2e0,0xdf1e0df62f1e0df4,0xe0df62f1e0df41e0,0x2fa22f422fa462f1,0xb06c2df49c2df4a2,0xb0b0a00d4dfa0b02,0x1df4b4ba11684df2,0x332b885665955914,0x41dfa9ba00b0b02b,0x711b1b106b6b0111,0x1fa1881aa141dfa7,0x717aa141df141df0,0xb0e0fe4df70aa1,0xb00b022e090700b,0x1e05b070e0a7a707,0x700b0a11711b1b1,0xdf42e0770b5b074e,0x2442041e01ee0db5,0x4004424424a1df4,0xe04a1df2e012120e,0x5b1e07baa4a1dfb,0x81180e05b008118,0xb00b00b0e0112e,0x12b0e030e022e00b,0xba7771df0b9b0b0,0x11b1b11e05b00b07,0x8c2df2e00b0b0e0,0x71df0b5b0e01010e,0xb0e00b0b0e05b0e7,0x70e0086df700b00,0x78e00b00b00b075e,0xb070e070b5b07aa7,0x7a11711b1b11e05,0x90eb74b7111b1b0e,0x70e97070e76df770,0x2b332b773b663b97,0x2f502df700b0ebeb,0x70eeb7eb9b718712,0x775b6b7011ebeb,0xa74171b3d2df1b71,0xe00b00b0e07110e7,0xb00b072e097073,0xb5b070b0b778e00b,0x11e01b1b0e070070,0xb0e00b11711b1b,0xe06b6df0b090500b,0x70e00b00b00b022,0xb2e1df0b00b4e07,0x2e1df0b5b09b0b,0x1b1b105b00b4e05b,0xb0e00b11fc2df1,0x3100b2e00b00b00b,0x4e012e00b1e010e0,0xb65f9b0b65f0b5b,0xe00b7a705b65f65f,0xb011e00e1b11b13,0xb00b012e070700b0,0xb1b45b0110413e00,0xb1b4079b1b1b9b41,0x45b1b7e071b1b741,0x111b111d2df1b41b,0x97df51b99b1b8b1b,0x9041b1e4991b1b8,0xb991b01b052f1b1b,0x1a4a79ba507df111,0xf1b0b01b01b0141b,0x1b9b1b49b4a7ac2d,0xb10e44d2df479b1b,0x41b1b44040440e11,0xb00b0e01b112d2df,0xd57df12e00b00b00,0xe00b0707df1013e0,0x17b17b7b15b4e012,0x3e13e0a11705b9b1,0xe00b00b00b00b2e0,0x7df1010e030e022,0xb01010e014e00b09,0x1dc2df17b17b7b15,0xe0a11705b81f19b1,0x4b4ba11003e15b15,0x13311a566595597b,0x7df10b030331010,0xb0b01011a1aa7baa,0xaa9b117b7b17baa7,0x4116b0101a1a0e17,0xb4b1b1e17c2df1e1,0xf11b1e471b71b9b1,0x807df11b0e311b8,0xb07df11b03033101,0xe11b19c2df49b9b,0x4bc2df10b010100b,0x479b119b19b1b19b,0x5b1401010711711b,0xd57df0094ee05e1,0xa71e049e0e61df5e,0x2e61df9b05b1e07a,0xe61df9b89be61df2,0x87a772270e05b008,0x44028281e05b2e0,0x7f0df5b8b08b5b5b,0x5b0975b0186df790,0xb08d5b75b5b6066b,0x7df5b5b0a87df5b5,0x7f0df5b05b5b0d7,0xb7405b006b00705b,0xb7aa75b05b045b45,0xf45b5b6b6b7f0df5,0xf0df47f0df777f0d,0xf740e0eb7f0dfeb7,0x4a7a745c2df74d2d,0x74746b5b6b5b477,0xf0e0d91df0e04b3e,0x10e048e090e0286d,0xf2e0707df0e030e0,0x9d2df2e01ee0d91d,0x105b1e07baad91df,0x410e05b008118144,0xf11b1e15e0811814,0x9b1b4b1b81b81b21,0x441b1b60f6b1b411,0xc43df11b353df11b,0x1b1e11b11b11b11b,0xe89b2e11b11b0e1,0x91e17712b9b9b2b1,0x81b21f11b331e191,0x19b1b4b1b343df1b,0xe11b1e460f41b41,0x1b11bc43df11b313,0xe11b0e1911b11b1,0xdd2df79b9b2e1414,0x9b7ed2df11b125f4,0xfd2df4719b1b19b4,0xdf991e140e11b144,0xe905e9534df99604,0xf63e8b4e985f9902,0xc5e2df14c4e6dd1d,0x2dffc7e2dffc14cf,0xc1e6dd1df63e8b4e,0xe2dffc4cfc6e2df4,0x2df1e2dffc8e2df3,0xc5e67e8b1e68b62e,0x929dd2df4c9e2df4,0x91c9fb5df625df1c,0x85df21c0d05df21c,0x4b4b1c835df01c26,0x1c5b10f5b1c0119c,0x2b332b170df1cec0,0xf2df99c8b8b9c11,0xac4991c1cdf2df1c,0x11b1b144cd1df0e6,0x2df1c1c9c9c7c8af,0xaccd1df2e2df1c1e,0x1c4e9c1c1a5f18af,0xc11c1c11c1c18fac,0x9ed2dffe2df0c0,0x97c9246df606df7c,0x7c8b16df87c0e07c,0xb7c0112d4b4b7c00,0x12b332baa007c0e5,0x497c7c92d8b8b2d1,0x1baaf1b5f2df1466,0x2d2d1c8af41de2df,0x2df3e2df7cfc7c7c,0xc8af114f2df11f60,0x7c6f2df7d7c2e2d7,0x21b7df21b01aa17c,0x119b1b9b1b44f01b,0x941b40448d41b0,0x6df1b1b92952f21b,0xe2df79b9b8111baf,0x49b70e11b1482f46,0xf478b1b1b9b1b49b,0xb91b9141b144ef2d,0x61b5e4ae2df1b791,0x2201b119af41b1b4,0x5bab0117b4b4bab0,0x3311ab3b0ab5b50f,0x7df1ab3213219191,0xdbb8e2dfab7b7b00,0x7bab11c0e14f2df9,0x8f2df17b17b7b10e,0xff2dfbbab8b18b11,0xab1191911ab1abab,0x16114141bbbe2df1,0xb110e2df1e141e16,0xb1b7f5df1b346df1,0x1e4bd41b4119b1b4,0x11b0e311070df11b,0x1b331331919ff6df,0x9e2df79b9b107df1,0xf2dffe2df111bcc4,0xb19b49b72f2df117,0x3df478b119b19b1,0xf1711919111b1440,0x141161411414ce2d,0x8b1e9e2f9947e93e,0xf2df41e63f2df63e,0xf2df6f2df45c2dfe,0x8b41e68b618ff3ff,0xf41e646641e8b41e,0x3f0220fd2df4003d,0x10b0b90590b8b0bb,0x3f0be3f0b8220660,0xb50b0e70b70b0bb,0xb0bb3f0b813df225,0x3dfb3f0bb3f0c9b0,0xca13df213df0b11,0xb0bee0df0c0b550e,0xf1b20b0bf03df0c0,0x13df013df0b2023d,0xb01b80b0ba4f0b9,0x4b0bb3f1b00b91b9,0x6df791bb3f0b4b1b,0x61b60b01b1701b08,0xf1b52f023df1b00b,0xf6df0b31b30b803d,0xb3f0b9b0bb3fb3f4,0x3df113df0b613df7,0xdf0c0bee0df0c721,0xb1bbaf1b0b0be03,0xb53f0b713df513df,0x2f9bb3f0c7eb9b70,0xf1b1bb3f0b9bb3f2,0xf79bb3f9bb3f0bb3,0xdf7ee0df123df22,0x13df1b7ee0df0cee,0x7d13df7313df71bf,0xf0c0b1b1b0b413df,0x1bb13df0b22f0c22,0x60fbb08d03df1b0b,0x8793df80806b60f8,0x30fbbfd0df808f7f,0xfbb68fd0dfbb30f8,0xdafbb6bb2af80a3d,0x3c6b3c60f6b3e4bd,0x6b743df3c6bfd0df,0xfbb846b6b43c60f,0xd0dffd0df60f86b6,0xf825ffd0df820f8f,0x3df8846c2df848ca,0xdf20f25f38f8872,0xdf8420f20f420f39,0xdf48fd0dfbbbbfd0,0xb448bbbb8425f623,0xdf1001b1cf44dafb,0x1403df28f1b1804,0x8b95f008f734df0e,0x3df0660955995f8b,0x4b95f774c4cd3f03,0x6b444d0df8895f4b,0x1b1b1460f6b323df,0xd23df313e23df2b1,0x88795f95f843df2b,0x3df5dcaf5d4d0df7,0xfb23df923dfeafc2,0x133df3c1e95fa23d,0xd2df233df3c4d0df,0x2b1d6f4c033df4cd,0x2b12b0e1991e121f,0xe12b0e1912b12b1,0x82b82b113312b12b,0x42b6b4337b2b4b2b,0xb12b1e1053df12b1,0xdf12b7b7b2b10e87,0x13112b3132bbb333,0xbd2df71b171921b3,0x779eb78b70220121,0x74b7870b0e706609,0x1447760f6b7477eb,0x778eb2b332b11b1b,0x7eb8ebeb0b0b8878,0x4725df112b82e73c,0xb0112b1102b1102b,0xbaa0df12b1aa0df2,0xdf1012b102b12b12,0xaa0df2b0e115fb33,0x3df2baa0dffb2b7b,0x3df0c2b633df2b83,0xf0b11270dfbb2bc3,0xdf1733df12ba33d,0xdf0b7b0baa0dfaa,0xdff33df0b533dfaa,0x70dfbb0ba23df923,0x10b0b10b38f0c0b2,0xbb7baa0df7baa0df,0xbaa0dfe1f7b270df,0x33dfe1fbb17b7b17,0x33df1270dfbbe1fd,0xf211bbbb11ed2df9,0x121210121001e151,0x1012b12b12b12b10,0xb2b4b2b33113302b,0x6b2b472b943df2b7,0x3df12b1442b2b60f,0x23df887b12b1e115,0x2b7b7b311312b88b,0xb112bbbe33df2b11,0x1b33df3112b112b2,0x3c2df71b171001b3,0xb78b7072d5df0e01,0xf70d0e706609779e,0x33dfeb777b4b7795,0xb1447760f6b74774,0x3df2b731372b11b1,0xf202df0e78ebeb04,0x1eeb533df143df25,0x1e1001ab2e73c0e7,0x12b0e10e0151f2b,0xb1012b12b12b12b0,0x7b2b4b2b33113302,0x42b6b472ba43df2b,0xf12b1e1253df12b1,0x188c23df887b270d,0x543df12b7b7b2b33,0xb12b12b12b3131bb,0xe121f2b1e199112,0x312b12b0e12b0e19,0xb1882b882b87b113,0x12b7b7b2b7b4b2b2,0x442b2b60f6b2b433,0x712b1e1353df12b1,0xb8022031312b3317,0xdf81b9559d31df88,0x18173f21b121803,0xd31df0b0ba6f8066,0xb0b0e83c80e78788,0x4b88d31dff33df80,0x95fd31df8d31df3c,0xb884480e3cb43df8,0x3df1b81b118460f6,0x80b80b2b332b1d0,0x11b11b11b1012121,0x3001b8f11041011b,0x18489b2e151f2132,0xb1b9b9b40b1e11b1,0x3e471b1b747184b1,0xdf11b1e11b160f1b,0x1b11b11b11313e43,0x4140e11b0e1911b1,0xb1313991070df0e1,0x33df79b9b2e121f1,0x1b1b443df623df42,0xb9b9b49b7933df18,0x4653df4719b4b1b1,0xe11b11e40e11b114,0xe1313f43df11b1,0x300e106e17b100e1,0xb0b4b0b7b7b0e10e,0xb3b0beaf0b143df7,0xf2e13b723dfbb0bb,0xb3b4b7b4b7b1270d,0xf17b2e13b7b7b4b7,0x3dfbb3b0e133643d,0x4e1332e1bb3bbb45,0xb1105f3e1331e133,0x3133132e14af5e14,0x3df874b84b84b4b9,0xf2e34daf0e3b4703,0x3b474b4b71e3b33d,0xaf3b45e34b344b0e,0xbb5b703fe33b43bf,0xdf75bbbfcf7546df,0xb0dfbb8b78bbbbb0,0x7ba2df7486df797b,0x760fbb6766b60f79,0xdfbb0df0e4bdfaf,0xbb0dfbb0dfebebbb,0xf60f7133dfb43df7,0x7460f60f6b6b243d,0xbb453dfbb543df47,0x7ebeb7d33dfe33df,0xb60f6b6bbb0df60f,0xbbbbbb0dfdc4774e,0x653df71e4ebbb0df,0x333df7bb74fd2df7,0xb6b60f460f7760f4,0x1e6f44faf7446bb,0x4b0e17b10151f0e1,0xe100e15af0e190e1,0xb1100e3110e30160,0xdf0b77b0b4b0b7b7,0x53dfbb0bbb3b7953,0x1331e1a53df113b8,0x7b7b4b7b3b77b4b7,0xb11337b117b1e13b,0x1e1bb3b7b53dfbb3,0x113b2e133110e2df,0x2df0e10111e31133,0x90e14b0e17b1012c,0x160e100e121f0e1,0x4b7b7b111e3110e3,0x53dfe53df77b7b4b,0x13bc53df0ebb3b7d,0xb7b7133117c2df1e,0x7b7b4b7b3b77b7b4,0xbb3b133117b1e13b,0x53df11bb3b7063df,0x133113b2e1331e1f,0x24df0e040e011e31,0xe0754df6002c2e0e,0xe06002c0e02c00f,0x3df0e06b0e0963df,0x2c2e0863df0e0a6,0x2c1e6463df6e063e,0x63df4e6763df665e,0xe0323dff6f663df5,0xf60e02c5e044e060,0xc0e030f02fe0754d,0x40e0aa3df0e06002,0x2a3df0e0bb3df0e0,0x648f6e063e02c2e0,0x4e6373df665e2c1e,0xcaf07f273df173df,0xe62c2e62e4046404,0x4893df4043e61e43,0x442c0e430f0e400e,0x93df0e4cb3df3e46,0xe41e62c0ba0b2caf,0xb2c1e41e60ba0ba1,0xf441e6462e42cbbb,0x1e600e6060e4473d,0xdf808de62c2e671f,0x2c2c808f63df8993,0x73df62c2c30f830f,0xf8ba3df873df486a,0xa82ca0e64773df2a,0xc1e62e8a8a1e62c8,0x73df4e682c2c81e2,0xb4817f973df80e6a,0x6b6b0440850df46,0x9f4df6b0671df6b,0xb806b6b040406b6b,0xdf44230f4428d426,0xc3df1a3df0e42671,0x3df4420e0660e427,0x671df0693df442db,0x42002020671df202,0xfd0f4b0df2020400,0x8bbbb81e4d0f361d,0xf73df448bbbb81e4,0xdf825df10fcb0e4,0xcb0cb10f0ecec0c5,0xf0d45dfcb0ba0df,0x80cbcb00b0cb0cb1,0xa0df250f983df2cb,0xfba0df30f230f1db,0x3a3df283df62ba0d,0x3df0b426acf63df2,0xa0df1e040bf7f2da,0x783df20ba0df202b,0x2df0883df20248f0,0x84f00983df20028c,0xa0df1d0bac1d1dac,0xba0df1dba0df80bb,0xbac383df0b8ba0df,0x83df0b8ac483df80,0xfde038f80b683df5,0x3fe02f5df00571d,0xdf0e0571df0e030f,0x3df1e040060e04a3,0xfe83df1e02c3dfeb,0x43e0571df2e0d83d,0x1e4d0faaae0df5e0,0xd0fbbbb20f4571df,0x1e4abbaae0df1e4,0xe0d06df00411dfde,0xe0411df0e030f01f,0x3df1e060e06a3df0,0x83df41e04c3df0b,0xdf00411df2e0ec00,0xdf2e0193df2e0093,0xdf62faa11f1e0293,0xf862f411df62f411,0xa11fa11f8411df62,0x8f5ff83df8811fa8,0x66002c60660b0f60,0x9e0df1b6df1e600,0xc2022c0660660606,0x202066262006002,0x1e6783df202093df,0x30f2c2c230f22c2c,0xe082c2c80b2c2c0b,0xf0b9b3df240b5e60,0x3df25a3df842e03d,0xdf0bf63df2b5f8fb,0x1df2e6b0e480b7a3,0x40e6b586df6b6b33,0xb80e6b83e4046b40,0xd0f0b331df331df6,0x73df0b42f331df0b,0x3e404fa3df4040b1,0x1dfd0f42f0b80b8,0x331df430f0e4d0f5,0xb3df0e48bbbb83e4,0xf2e48bbbb83e4646,0x4401e48a3df4460,0xfcb0bd0dfcb0cb8d,0x2e406b0cb8d0686d,0x2bd0df0cb80cbcb0,0x4002020bd0df20,0xdf202193df044242,0x482fa2fa2f82f883,0xdfbd0df4bd0dfa2f,0xa2fbd0df230f2bd0,0xdf48bd0dfa2f830f,0xb3df2682f482f1b3,0xdf8673df573df629,0x3b3df40e0882f2b3,0xea3df8899f45c3df,0xf7f2082df80c3df2,0x46e2f4e62c2e60e4,0xc2ca5e600e606466,0x46373df1e62c2ca2,0xa9b3dfa0a4a1b3df,0xdfa7b3dfa183dfa0,0xc42c2c462c1e6383,0xc30f2c2ca30fa2c2,0xf44e62e4664641e2,0x3dfa9f46c3df8b3d,0x3dfa5b3df4b3df62,0x2afac82dfb82df1c,0xdfcb0cb50f03b3b0,0xb50f0786dfcb0c90,0xcb80cb3b00b0cb0c,0x90df0ecf67dfeccb,0x202020c90df202c,0x983df200293df002,0xdb9ddb9d983dfec2,0xbc90df80b20fdb0b,0xc90dfdb8c90df3b3,0xf230f2a93dfb93df,0xfc90df30fdbc90d,0xb3b80b9d7b3df0b3,0x3df62fb3df269d83,0x3c3df3b0bb73dfc7,0xc3df240b723df83b,0xb660e0853df0b420,0x6600e60ee62c2e63,0xdfa1e62c2cadb2ca,0x483df3b3babba2b3,0x3dfa03bfb3df3b0a,0xbb2cdbbb62c1e6a8,0xf3b2cdbdb3b3bdb,0x3df7e630fdb2c3b3,0xb3b3bbba73df66a7,0xbb43b1c3df3b4bbb,0xbbd6b0e40e6c53df,0x86dfcc6b6bfbd6bd,0xd46bbd6b4ccbd6b8,0x6bbdbd3bbd3b6bb,0xdfbdbd03bbd3b6bd,0xdb6bf6bf177df277,0xf7a3dfcc6bf6bfdb,0xc3df3b3df4cc273d,0x83dff73df49c2df5,0xf583df3b3c3df3bf,0xc3df3b0493df683d,0xccb83dfc83df03b0,0x20fdb6bf4db80fdb,0x6bf3b3b6bfdb46bf,0xbf3b30f3b6bfdbdb,0xc3df8b3df430fdb6,0xf3b3bcc473df4cc6,0x3b1c3df3b6cc973d,0x3df44d73dfe73df6,0xaf60fbbdafbb448a,0xe6b0f66262660e4d,0xc5b7e64b0f7e62c2,0x62625b1e62c25b22,0x282fc3df820b20b6,0x22c22c2c1e6ec3df,0xc2c80b2c2c0b0e2c,0xdf26b0b5e65b6682,0xdf86b2f03df0b2d3,0xdf2c6f83d3df20d3,0xd6b80b1d3df0bdc3,0xfcb6b9b8d6b44228,0x8d6b986dfcb7011d,0xb86bcb82e41b1b47,0x7011df25b2011df5,0x42425b1b45b425b2,0x1b1b47eb9b728284,0x11df22c2011df9b4,0xb48011df9b82c9b0,0xf762cd3df26741b1,0x5b1b87bd3df79d3d,0xc42df4ed3df1b45b,0xf8dd3df2ad3df81b,0x250f3b3b2df2182d,0x3b50f5e3b4b0e3b2,0xb4b433b33b2e31e1,0x12125b25b4b24b24,0x4b310f2320e35b32,0xdf34b2e34b31e11e,0x1e12c34b332322e3,0xe31e3df3323262e3,0xd3b0e31332321312,0x13bbd5e3b4b2e3bb,0x34f73e4b4342e31e,0xe18e3df1173e3df,0xdf2e35b35e3df2e3,0x314b1e174b4b76e3,0xdf114b2e34b2e34b,0x3df2e362e30e19e3,0x7df221e313e3134e,0x2a97df525c28b22b,0xb2b0f022662052f2,0x82252e2522a82820,0x21e5258c57b225c2,0xf0b2211226b52244,0x2b2b0b82128013d,0xdf52bfb2b4b2b82b,0x1f52b2b662b2b2b4,0xdf2b2b12b4a4df17,0x82b9f3df22b2b3a4,0x52bfb2bfb2bfe3df,0xb2b2f3df2b52b52b,0x2b55fb5858a2b2b0,0x5df2292252b2b52b,0x20155df2fb24b278,0x2120b2ec02210f5b,0x2fb2fb0e2855df2b,0x20f3df1c28f3df52,0xe21df5226f3dfcb2,0x3df22fb2b20b20b2,0xffb2bfbcb2b2e2de,0xf222b0ba2bcbee3d,0x97df525c28b23b7d,0xb2b0f0226620322f,0x2252e2522a820b20,0x1e5258c5fb225c28,0x2dc3df522e21df52,0x221f3df2b220b20b,0x46df9f3df25539f8,0xfb4b24bfbf01df2c,0x7a6df8f3df5f01df,0x1df562665f3df502,0x3f25f6df0b1240e2,0x3c6df1f3df2b10b7,0x2af01df2a2f01dfa,0x2f63dfa2e21df525,0xb551c2822b20b20b,0xf01df8cfbf01df5f,0xfb2b0bf01dffb0b5,0x1df557f3df552bfb,0x52b1c52b51c50be2,0x2b2b558c52b0b58c,0x2b02f0e2b0b4f3df,0xb4df52bfb2b4b2b8,0xf5a4df2b152b62b3,0x2b1a4df12b2bda4d,0xb304df82b2a4df2b,0x52bfb2bfb2b002b2,0xdf2b104df2b02b50,0x55fb5858a2b2b004,0x4b3e052b2b52b2b,0xe01d6df00171df0e,0x411e0547df9f6df9,0x171df2e0a96df00,0x5b1e0fb555c00fe,0x2bfb171dffb171df,0x57c0e05b002bfbfb,0xf2b5e02b7c52b57c,0xdf550102b27f204d,0xb58b599115050094,0x4df75141e6445958,0x50c74df1151155f7,0x8b58b50055a64dfa,0x44df599066085f95,0x599598b8bc34df5a,0x960e965904dfa0e6,0x5502b04ca04df995,0x9902f2b50301c4df,0x2e671f65958b54b5,0xa4df352b156a4df1,0x4dfa502a4df2b53a,0x60958b58b50055b6,0xb8b994c5444df506,0x5b04dfa0e6599598,0x9006699599560e96,0x92920906fe07c5df,0x92e54df921e090e0,0x600fe08b2e092929,0x88b8b80b8b8b0b0,0xf4c080bc04df0b5e,0x3a1df07b0e08c5d,0x104c006b0e04002,0xa1df8b8b4c04c801,0x994c5954df54c93,0x4cb44df4c3e0605b,0xdd0e03a1df0634df,0x5b0e04df0e04c2e0,0x4cf04df4c4c005b0,0x4b0e0ec5df925df0,0x10f0e0ec002061f0,0xdf2b03010d55df00,0x5961f8b8b61f0124,0x44df4c1e0605b095,0x61f09c0e04c08f5,0x1c0724dfa14df0,0x4df0048f0e0780df,0x124df0e0e04df0e1,0x5b061f61f5b0e0,0x14df001e2df614df,0xd24df314df923df5,0xf61f09c61f0a25df,0xb2f724dfa14df61,0xdf00463df00780df,0x3024df0714df0c14,0xc9c61f61f814df30,0xf914df91c61f61f9,0x524df5b0091cde3d,0xdfd04df0780df05b,0xe0414df4b2dfd14,0x5b5b61f01c9c9c1c,0x1f9c61f9c61f061f,0x24df5b009c61f9c6,0x14df1c0780df05b6,0x4df2e2df1c824dff,0xb04df1c224df1c90,0xdf5b005b005b05b0,0x37f424df324dfb14,0xe091e0a23dfb23df,0x3ae078f00311df6,0x1fbe094e0311df6e,0x1df05b1e07caa7c6,0x311df2d311df2d31,0xe05b0e02d311df2d,0x3e2df7c234dfa7c1,0xf034df5e0a7ca7ca,0xb0e0c23df47f134d,0x6df4c00b0371df07,0x4c1e06b0e0400af,0x371df0b86df011e,0x8b4c714df8e0dd0e,0x71df4c5b08b371df,0x594c9954df4c593,0x54c854df4c5005b,0x4cc44df4c3e0605b,0xe04cd34df00704df,0x3b96df080c3f0fb0,0x863df0e0031df00,0xf0e0b86df0796df0,0x1c0e0c3f1e0b96d,0x4df5e061f814df3e,0xf5b08bc3f8bc3f81,0xdf005b05959c3fc3,0x605b0554e2dfa54,0xe04c28f944df4c1e,0xb0900d23dfe34df1,0xf0060e0b0f008b08,0x803e6df00b0ed6d,0x4df2e0990991e08b,0x90608b558b9559a1,0xe0595959591e05b0,0xdf5113df54c06061,0x1df0d0d5c5f5044,0x5d0b0bb01df4b4bb,0x1046b6b563df6b44,0x4c08f6df4c344df0,0xb332b14c4c0e14c0,0xb0b0db01dfb01df2,0xf05d173df5d5d0d0,0x14df034df4c0744d,0x1df8b4cb01df5db,0x590c5d454df0c8bb,0x4c4c594c9164df4c,0xc95f0e4c0c0c6060,0x9b0e04c4c144df4,0xf21df00ed6df033f,0x4c04c4e0963df0e0,0x3f0796df0bf6df01,0x5b0c14df8e070e03,0x5b08b33f8b0e33f,0xe2df664dfc54df50,0xf9564dfd54df5955,0xdf0065b5e0595e2d,0x4df244df052df154,0x9b0e028fc72dfd4,0x8d0e040020d61df,0xf86dfe86df0101b0,0xe070e0d61df08010,0xf5b0e14df04c04c4,0x5b08bd61df8bd61d,0xf2596e2dff54df00,0x65b3e05929564d,0x4df644dfb9f254df,0x58b59908f282dfe4,0xf1b5141e6445958b,0xf1b50104151b647d,0x96df11544501b052,0xe659950e98b8b8,0x14dfa114df5a0505,0x6998b558b659559f,0x2e93d0df699864df,0x4df9960605959595,0xd82df5844dfc9f35,0x6df03f0df04b0e05,0xa63df0e03b003e,0xb96df3e010bf6df,0x3f0df0a96dfb96df,0x3e0024df5e0ab0e0,0x3f0df5b061f024df,0xdf8b834df934df0e,0x5b08b3f0df8b3f0,0x959557e2df264df0,0x23dff44df65b5e05,0x753df4cd44df4ce,0x3b00200f0df04b2e,0x10cf6df0050f0e0,0xf02a6df3a6df0803,0x24df4e0ab0e00f0d,0xdf5b061f124df01,0x8ba34dfb34df0e0f,0xb08b0f0df8b0f0df,0x9598e2df364df005,0xceaf054df65b5e05,0x900953df4ce44df4,0x2e63b65958b54b59,0xdf50e35515df6df1,0x30335050e96dfc96,0x99598b8b7a6df550,0xa05050224dfa0e65,0x8b558b6559924df5,0x60665951e9560e9,0x3f7799d53df554c6,0xa6fb54dfd3f4b4bd,0x6b663df6b445b0df,0x747df1b154df14bd,0xdf204df11d34df1b,0xd96dfe34df0e3f44,0x44df0404df0f96df,0xea6dff34df03033d,0x54df7d3fd3fda6df,0xdf5d5b0df7c04dfb,0xff04df254df5d273,0xdf514df054df134d,0xf0334df0424df324,0xfc24dfa24df0e44d,0x8bd3f8b4ed3fb24d,0xdf5d5b0df554df5d,0x2df764df464df354,0xb0df05959a04df9e,0x4df4c63e3df60605,0x33df95f033df4c14,0x8b00e8b09904c4c0,0xe60066440095b90e,0x45b5b0b77df5b401,0xf5b5b0b87df5b5b0,0x908b8b08b8b00a6d,0x6e24df6000e95b9,0xb05b5b05b05b0660,0xb1e68b61e9624df5,0x4e9864df990e05e8,0x57f554df454df5e6,0xf03fe0996e0133df,0xc724dfee0900f91d,0xf8b0b05b1e08b225,0x8f91df8b80bf91d,0xb564df20b005b3e,0xf0b5e028282213df,0x8b85f50e980bb54d,0xf0e63d0df585f5c5,0xc54df155e2f6763d,0x151854df4c5664df,0x544954df55564df5,0xb85faa54df5264df,0x63d0df585f85f8b8,0x4caf54dfa5373df6,0xdfa5564df5f24dfa,0xdf234dfa214df014,0xf5824df614dfa364,0xb85f8b4c585f6685,0xb85f8b85f8b555c8,0x9656560560565658,0x4c764df464df4c0e,0xdf5064df233dfd9f,0xe08b0e04b3e05e82,0xe062e040e090e090,0xe030e010e0ef6df2,0x92e08b2e0a96df0,0xb061e01e9f64dfee,0x90e090088b8b81e8,0x867f074df85e05e,0xe090e08b0e04b3e,0xe042e062e040e09,0x2e0c86df0e030e01,0x4df2e01ae092e08b,0x8b0e41061e01e957,0x4910e09008b118b1,0xf2b2e15e09119199,0xdf517b14b1818121,0xb0a4df1e151614b4,0x117b2b7b2b82b0b2,0x1e1874df12b42b54,0xe12b557b5858a12b,0x13318c4df54e12b0,0x18b14b1a18121f2b,0xf11358f31e161619,0x18b58b5a50b50a4d,0x1e1084df15146641,0x19119965658b8b19,0x5df0b1121e160e19,0x10220ce4df21e1cc,0x15b0170df17b14b,0x45df113865df31e1,0x495597b0b8b0b11c,0x4df10b1440b0e60b,0xdf0b0b7b10b1e118,0xf10e7b0e10e0b904,0xf0e1a11c11bba74d,0x846dfa1000e1974d,0x17b14b10180e01e1,0xba0e1330e1015b0a,0x1a1466495597b8b8,0xea7ba10b1e1284df,0xe1a11aa7ba0b0e11,0xe5df0522b7df2500,0x2f25001958b58b52,0x90660086df551215,0x5990b8b854e6df59,0x8b558b0ba0e650e9,0x64459950e9695965,0xf1313df75511541e,0x110be74df511d74d,0x70df117b5e1946df,0xdfe74df73e7bae10,0x2e14473df1e47a04,0xe477b7b71e1974df,0x84df445e17b147b1,0xbf0e4ee192e10e43,0x8b0e48b0e45b0e40,0xe960e460e4e2f949,0x86df0e4c87df0e40,0xe6b74df61e93e8b3,0x1e9a74dfabba1e41,0x4991e8b1e41e68b6,0x41e6461e44e940e9,0x14141410e4384df4,0x3e8b1e1414191914,0xf11584df461e41e9,0x118b461e41e9484d,0x22041149114e98b,0xd6b774072279b7eb,0xeb7118977101b108,0x7a573df701df22eb,0xe7eb770eeb74c0e,0x27694df2571b1bcb,0x8c57701df75ea2df,0x84df2cf0e79d3df7,0x71547057382df7f,0xdf74b54b7dd0df5,0x1df552f694df5dd,0x50566b63df565407,0x84df51705af6df71,0xd0dfab76df735378,0x57dd0dfdd0dfaebd,0x1df5d84df75494df,0xa4c77a5673dfaa70,0x57557e84dfa194df,0xb5dd0df8c8cdd0df,0xd0dfebdd0dfeb77e,0xdf55394df55d5ebd,0x2df7594df575d701,0x58c58c57557575ae,0x777f4c294df74c8c,0x4df12b9c5df18121,0x17b87b8022012127,0xe1df4df181086b01,0xdf5117b14b181181,0x1f511661199111b4,0x18110e87b1330e17,0x80e18bb994df7b7b,0x2b92b902f22b0e1,0x2b2785df22b09290,0x33fb2b4b2bd25df0,0xb12be55df102b5b0,0x2b9fb2b4b2b332b2,0x2b2b992b2b2b4df5,0x7a4df171f52b2b66,0xb04df88fb2b2b12b,0xffb2bfbfb3832b88,0xfa2b31c32b3cc94d,0x2bc46df882bb94d,0xab8ab8fe3df82b80,0xb88ab8ab8085b0a8,0x5665935984b8a2b2,0x2b88558a93391a81,0x1558a88aa6ca2b,0x1df3df12b646df1a,0x117ba7ba00b0b0e0,0x4b1a11a1e106b6b0,0xf31e1516191517b1,0xa7bad94df113ca4d,0xe10ea7b17ba0e18a,0xf2b2b92b9002b1a0,0x2bc16df82b0e0902,0xb033fb2b4b2b002b,0xb2b12bf06df102b5,0xf52b9fb2b4b2b332,0x52b62b992b2b3b4d,0xb2bea4df8a4df2b1,0x8a88a2b2ba94df12,0x3a32baafba2b330e,0xdf22b304df82ba2b,0x8a8ab8ab800e89f3,0x2b2b880b8ab0ba8a,0x984b8a2b2b88558a,0xa815668671f58953,0x558a88aa6ca93391,0xbab7bab0b0b004df,0x6b411107df1abab7,0xb1ab36f12b1e146b,0x18773dfbb1a817b7,0x3517b17b7b17b4b1,0x5abab1330e151619,0x7df2500e150e1ab1,0x8b58b5ed5df0523b,0x502f22b323002b95,0xfd6df50660676df5,0x650e959988b990b5,0x6959654b558b880e,0x512e671f659950e9,0x533a4df2b51413df,0xb82b0b2b662b49f3,0x142b6b4337b2b4b2,0x2b1e121f12b9190e,0xe87b12b1e10f6df1,0xf17b4b17b7b18810,0x194b4df151bbfa4d,0x3312b15613132b19,0x3dfab104df1330e1,0xbb11ab9b9b6cab2f,0x2b874df12babccab,0x6c6c771e18a2df1b,0x8a8a88873df231df,0x55abab4bab4b2e6c,0x5671fab517175931,0x2093391e2b556ab6,0x6b011c61df89b802,0x4181b847df1b8108,0xb727df28884df82b,0xdf77966df8873f22,0x1df3c0e1811e8c61,0xb4df4b88c61dfc6,0x671f85171759593c,0x2b332b0e8aa86865,0x4664118b58b5a5a5,0xe14151b947df1b51,0x9944521f1b2b3130,0x6559855a65598b8b,0xe95b4df694b558b,0xab993e619190e191,0x2df3539a4df2b5ab,0x334b84b802202bf8,0x6df38381e103b3b0,0xb32b0e3883b84b37,0xb33f94df34b384b3,0x53390e383bab8b34,0x1136363371f3533b,0x64b54b5a5a533133,0x95594b4b9391e11e,0x334b659559833a65,0x13b6996b4df6994b,0x316336360e39391e,0xf3dfab204df93313,0x143b3b4331e4bab4,0xdf3ab3714af12b1e,0x18973df3b4b4b876,0xb14b3b833ab94df3,0xab3bab4b334b34b4,0x1f3533b53390e371,0xb50e310e31636337,0x5ba7f3df5d46dfa5,0x6b4df90e8b50e8b5,0x5c77dfab453e6469,0x93e8b0e94abba2df,0xb4dfa1e6e94df61e,0xc94dfaaba994dfa0,0x6995e8b1e68b61e9,0x96b4df3e95b4df99,0xdfababfa4df7e60e,0xb4b4b2b82b82b333,0x931e152b62b4b4b2,0x54b84b84b4b93933,0x5e31e15a73df663b,0xe15e31e154b663b5,0xc46dfa0501fe3531,0x4b4b2f0df50a02f5,0xdf50e32f0dfab4b5,0x566c63df56540c21,0x115af5207dfab110,0xb2f0dfa9ab00e395,0xf5a2f0df2f0df4b4,0x21df5bb4dfa53c4d,0xa0c4df15b73dfaac,0xdfcb4df33eb4dfa1,0xb2f0df54b55abdb4,0xb17b4b152f0df8c4,0x552c4df53b54b334,0xab4c4df513bc21df,0x5bb151e3ab1be2df,0x22013313b533551,0xbab3b3b03b221e4b,0x93ab30331e1050f3,0xe3ac73df3b224b4b,0x4b3bdb4df3cb4df0,0x34b33fb4df34b34b,0x3113b3bab3b2f0df,0xdf3533b323323ab3,0x1131e3df33b33c21,0xdf5f46df70533133,0xb54b7e01df507af3,0xb21df50e3e01df74,0x110566d63df56540,0xe3951121f5107df7,0x1df4b4be01dfa971,0x21df57557e01dfe0,0x33a17715d73dfaab,0xbe01df575575c4df,0x34b17715e01df8c4,0x21df559c4df554b3,0x71ce2df7ac4df51b,0x3313b335157151e3,0x74b7bf3df7404df1,0xbd3b73b443b3374b,0x9371e314af171e14,0xdf317e73df3b4b4b,0x14b3b7c4df33a6c4,0xf173b74b334b34b7,0xdf353e373311bc4d,0xe314e3df33b33b21,0x1ef3df0e1010e310,0x13190e14b0e18b10,0x130e10140e100e19,0x41e98b88b88b8b4e,0x41e91d4df6e1461e,0x13e91e18b2e1461e,0x1e8b07e146e192e,0x905e8b00e68b01e9,0xf00600ff1df09909,0x9d4df05d4df08d4d,0xdf0e900e906d4df0,0xdf606060604e9bd4,0x433df06fad4df7d4,0x24b2f85df2202f22,0xc02210f5b201c2fb,0x5df122d65df0b22e,0x28b0e2545df2b244,0x229922cd4df1c2fb,0xb272702dfcb2266,0xcb2b2e21c22fb2b2,0xbcb2bcb1cfb2bfb,0x2922715df221222b,0xb20e0a0f27b0e212,0xef4df0b2240226b6,0xf28b0e282121122,0x62099222e4dfa22a,0xf8282009e0df0226,0xcb702022dd0202a0,0x220b8cb5b5bdda0f,0x2f22322d95df229,0xb20e09c24b2b2f22,0x22120b2ec02210f5,0x2545df2b22965df3,0x23e4dfa229c28b0e,0x29e0df0226620992,0x221c02029c000b27,0xb5b1c9c89ccb8020,0xb6b6df00e0b00cb5,0x6b00b0e0a0ba0b00,0xe0a110b10b0b11e0,0x22e090a086f08b0,0xed4df8000e4dfab0,0xb5b0e072e00b00b0,0xcc6df080e05b86f0,0xb080e0a84b878f08,0xe02b332b18a11e05,0xdf73e090a02d08b0,0x8020dd4df0b001e4,0xe05b5b0e082e080,0xb40d0bad0b4b0e0b,0xb112440b0b6b6b0,0xe10b90b2407df0b,0xe0bad2b332b10b0b,0xbad0c20200b0b0d1,0x9a90e0c0d0bad8b0,0xe70b0b0c860600b,0x20e0eb29b0e270b8,0x47df1b2240228d6b,0x92252f221224122a,0x2270202eb8212422,0x8b22ebebcb0e2070,0x84df2722929775b7,0x700626029e0df20d,0xe06c24b1e28280b,0x120b23b02250f5b2,0x2922b46df8223322,0x26cc46df2232232,0x6ccb0e208022ab02,0x28b22fd4df26cab8,0xa22929ab5b5bab8b,0x29e0df20e0bb4df2,0x6f7007220e0b6260,0x7bd6b7477eb74b7a,0x171bb47df1b71447,0x7332337972ab3371,0x4df77ebebe46df7,0xb0b87cc7d1df7c,0x77ebabeb70eeb202,0xdf7079791e7cc78b,0x70b1e787676069e0,0x1e078f0a01d6df0a,0x5b05b0e0a4b4b7c,0xe02b332b17ca11e,0x4df76e0a0e02d08b,0xc06e4df5e4df007e,0xa7c00ab3e0a02d01,0x222b2b005b05b5b0,0x7b24b2695df2251f,0x1c22185dfe45df22,0xc02210f5b20335df,0x27b0e2345df1212e,0x222f4df23f4df27b,0x24f4df1244226b6b,0xe2d04df227b12112,0xcb1f4df12b7bcb12,0x2122110f4df0e12b,0xe251f223227a5df2,0x5dff45df227b24b0,0xf5b20235df1c2228,0x65df32200ec02210,0xb27b0e2345df122a,0x6b6b20dd2af4df27,0x1122ff4df1224022,0x2022e04df227b00,0x6f4df187bcb10201,0xfd115f4df1100cb,0xa0f8b8bfd07f86df,0xb099dda7d5dfafd9,0xd5dfababfd3e0605,0x4dfa0f007b7b1e01,0xfd040e06b0e0205d,0x2e0dd0a0f0801010,0xfddfd005b05b0e07,0x101b17df01fd7f4d,0xc11816dfa117b14b,0x313e05b0103e5df7,0xbf4df07b07b0e013,0x1100005df13e0dd0,0xe010e011e088020,0x27b14b170e105b5b,0x1990e12296df80e1,0x66119911e66dfdd1,0xb1330e1a80df3b11,0xb7b8181188202087,0x6b6b800e187b7b87,0x81e1105df1814088,0x8b0e21180e1bbdd1,0x22a97df522a61df2,0x92212252f2212299,0x828200b0f0226620,0x2cb1e20dd02a61df,0xb22a61df280b0202,0xbcf4df00a61dfcb7,0x206b6b22402cb5b5,0x21282513df0b2211,0xe17b2e1b8f110b8,0xb03fe1c97df396df,0xf87f4df7b87b87b7,0xe14f73df1e48f04d,0x1e7b1011015f4df2,0xdf445e17b147b1e4,0x48d4403fe10e4205,0x4494631df0e48b0e,0x4991e4d97df496df,0xe40f5df6b1e4661e,0x5b446df0e4d87df3,0xf631df5bd0f631df,0xbdd5bcf4df5b631d,0x45b2e41e6b8f4df6,0xd0fdd6f4df5bbb5b,0xe6b631df6bd0fa0f,0x6e4d0fbbbbdc1e41,0x6b1e4994dfbbbbdd,0x10e4205df441e6b4,0x17b14b11e0e17df0,0x7b0e013313e07c1a,0x5e4df0805df07b0,0xf7b011e0b05df15e,0x7b15b0e015e0505d,0xe01de2dfa105b17b,0x757df0b05df01e11,0x5df1a17b17b11e0,0xf0e07b3e01e11e04,0xf0e0905df0e08b0d,0xf2e0305df7e06e4d,0x18e0605df008b0d,0x5b1e07baa8b0df1e,0x2b0e05b002b112b0,0x4141410142e02b11,0xb8b0df01e1014041,0x5df08b0df8b0df07,0x83df0040dd4df0a0,0xb8b0df305df01000,0xb0df0e407b8b0df7,0x4c05df407b117b08,0x10a94df11705df40,0xa9a8b8bc8f1b1b40,0x9144a0e6a499a144,0x8faa11015df0aa19,0x1b1baa214df5a5ac,0xa2df1ba125df1b2a,0xfaac8f01faac8f0,0xba0b0eae15dfaaa,0x87f915dfadd1ea0e,0x2f125df28092dfa8,0x2c8fa4b24bac8f25,0x15dfa1244d15dfa9,0xfa6266b15dfa0206,0xb9290b1240901d,0xf36df83238115df2,0x615dfac8f2a2c8fa,0x14df014dfaf15df2,0x2183dfa2901dfa21,0x2ac2df0b025df20b,0x1fc8faddaadd2828,0xc8fa0f0bac8f01f0,0x15dfaa8c8fa0f80b,0x1dfa901dfa901dfc,0xb8dda80bdda0b90,0x15df0b8a3c80ba0c,0x55df816f0ba15df8,0x8b8b9c0ab2a6df00,0xfd1e0605b09aa99c,0xf4b0061f1e0fd77,0xf0e0206d4df9c009,0x10f55df0ec0e010,0xab2e01c09c02b03,0x5df005b09c9c5b0e,0x533dfb25df001cc2,0xabab7a6df1c155df,0x1c21c9929c8b8b9c,0xd0df0e6acac0f3df,0xf772f4df5d0dfac5,0xf21c07ce25df0e5d,0xb1c1c61f01c2585d,0x24d4df9c1c4b90f4,0xec01c5b10f5b1c02,0x9c2b33011c065df1,0xdf21c135df1c29c,0xabebfabe25dfac5d,0xdfcb1c1ccb2e9c1c,0x5dfcbcb2b2b1c035,0x1907df00b633dff2,0xf0ba0b7b0b7b0b0,0x2e01e11e06b00b07,0xe01c0655df07b04b,0x5df100b65df30022,0x10e011e00b0b072,0x10e05b17b7b15b0e,0xb7b0b11b07df10b1,0xe5df0b5f5df0b7b0,0x12440b0b6b6b0b40,0x22010b8b2df120e,0x1c1755df17b14b1,0xf11315f31022015b,0xb414df0b0b7b725d,0xb17b7b0e10b220b0,0x635dfbb735df17b7,0x90ec0733df2e1cb1,0x2a2fb2fb20c35df0,0x20b20e05b00e25df,0x5dfae0f61df5e00b,0xf61df6e0f65df26,0xaaf61dfae0b35df0,0x61dffb0b05b1e0fb,0x8afa0b0e05b000bf,0xfb2b4b2b3031e00b,0x1e05b02b07c2ba2b,0x4b030012b016df1,0xdf3e01c0955df0fb,0x305df100075df365,0xb1e0c35df31e0880,0xfa2b05b2bfbfb2b5,0xba35df2b1e02b14,0xb1127b0b8b0b112b,0xe1ef3df12d86df10,0x40b0e60b490b1c90,0xdf1200b7b10b1e14,0xb1c0b2574df10d85,0x17b7b17b4b1e10e0,0x110f5b101c117b7b,0x113c65df31e1ec01,0xbb0e11cbb1c1d4df,0x992fb2b4b2b330e1,0x2f2b2a96df2b2b,0x2b2bf66df1c2b909,0xdf3b2b2b662b2b99,0x8fb2b2b12b71a80,0xf64df2b0f85df2b2,0xb4b2b3832b881c82,0x2b033fb2bfbfb2bf,0xf2b1ec02b2b10f5b,0xdf12b2b275df565d,0xb2b330e1c2b2b484,0xfb85df2b845df3c2,0xc291f5c5c91f8a6d,0xe1c8f3df52cd4df1,0xcaa6df8c355df590,0x6df3f4df68f568f8,0xf91faa5f5dfecf5a,0x4df995dfa85df291,0x14df03c85df20291,0xdfa283df68f261f9,0x1f4b0e91f63fab85,0x55dfcb221e91f4b9,0xf2df385dfcb68f4,0xb10f5b555df02b2b,0x3df765df1ec068f5,0xf255dfaa0332b150,0x522b2f28b0e2833d,0x23229229922f97df,0xf022662092202f2,0x29c2b2f000b20b2b,0xe2724dfa14df01c0,0x83dfcb227a0dfcb1,0x2b35df8020b20b27,0xf8b2fcb4b22b2f80,0x2cb5b5ba55df00b2,0x20b21010f5b22ec0,0x2d5f322855df2b2,0xb7b2b4b2b330b0b0,0xb6b2b40d2b4a6df2,0x7df12b112442b2b6,0xdf12b101051f1270,0xf0b0b7b12b1e11f6,0x695df1200b0bb14d,0xb7b3132b29d2df10,0xb975df12b17b4b17,0xb105b011c465df1b,0x5df31270df113312,0x792f0b9b0b0e13b5,0xdf0c0b0b70b5a6df,0x12131dfbb0b0b077,0x1e1cb2df1b24f4df,0xdf0b0b92f016df0b,0x10b2020220b0bd14,0xb0b92f0b92f0c10b,0x75df92f92f0b92f4,0x65df0b0be65df0ca,0x2cbcb0b05b00b1c7,0x2ba33df2b0b0b2b2,0x9b0e2000b315f30b,0x20726a6df2a31df2,0x47df1b2240228d6b,0x51f223221224122c,0x14df22a31df00422,0xe2010883dfcb0e2e,0x31dfa31dfcb10200,0xb75dfa31df84b22a,0x2ec20e84df221ccb,0x5df80b1e010f25b0,0x22165df2b20b0b17,0x8b8b7bf112482df3,0x50a7df5385df97bf,0xe6575df499035df,0xf1be65df144170df,0xdf241635df1bd47d,0xf1b765df115df015,0xf935df73f1b2a37d,0xbf7bfaa306df206d,0x614df095dfc25df7,0xf170df824dff14df,0xf7bf1a1a2020383d,0xf4b7bf7bf170df7b,0xfc75df7bf7bf4b7b,0xc170dfc1f485dfc1,0xcaa5b05b00e11c11,0x5df375df665df1c1,0x2b332b933dfe9f47,0xab28a6df24b24b2,0x12123b02250f3b2,0x124df2ab24b24b0e,0x2983df3b223b3b22,0x3b330c35df302121,0x4b22745df24b384b,0xf221c3bd75df90f2,0xf23b02ec20e0cb4d,0xe4b330e012211310,0x3b0e6675df595591,0xdf3f35df3a1e13b5,0x24df195df4b4b936,0x33200e3a483df3b2,0xb34b4b3b4b4b2330,0xe31c3be75df4b334,0x31133b03033b32b0,0xf9a6df71e4b1e313,0xbbd3b775df474f3d,0xf105f12b1e1443b3,0xa36df3145df3a35d,0x3b324df295df4b4b,0x2e3a35df18583df,0x4b334b4b14b3b202,0x5df3bf75df4b334b,0xcb94df33845df137,0x303b333b5c4df331,0x55df3110f33b03ec,0xf0b3e31b33df313b,0xdf0b96f96f0b4b96,0xdf0c3bf25df0b255,0xf4df115f3b0b875,0x45df116b2df0b0b1,0x6f96fb36df045df2,0xbb25df96f0b4b0b9,0x424df514df395df0,0x683df0c0b15f3b0b,0x4df10b175df0b13b,0x96f0b0330e35df5f,0xdb4b15f3b4b96f4b,0x96f7b4b96f13b96f,0xf3b4b96f3396f4b1,0x115f3b00f085df00,0x1fe2df475df665df,0xc4df33945df974df,0x3315f03b13bbb16,0x3df270df15e3df3b,0xe0df250f795df2b3,0x22e0dffb2c22cfb2,0xf3df2aa6df355df6,0xb6b24ececcb6ac6,0xb6b0b0c2df2077df,0xdf25b22e0df0e5b2,0x4df5b495df25b2e0,0x20b2ec5b2ec5b252,0x5b8795df25b2b20b,0xdfcbfb1dfbacfbf,0xffb0bcb10f5b5b2e,0xbfb2e0df2b0b2e0d,0xb10f5bcb2b2e0dff,0xc575df0b774dfcb5,0xb2bac675df2b0ba,0xcbcb5bcb2b0bcb5b,0xb875df775df2b2b,0x95dfd75dfc33df2b,0x9c8b9c88f88f50f8,0x455df91c88f88f8b,0xc7f3dfee3dfba6df,0xb6610f5b10f10f91,0x5df10f535df10f65,0x7dfa75df41f4dffe,0x5b4735dffcf6afe7,0xb88f88f5b9c88f1e,0x4df5b595dfa55df5,0xf5b5b435df5b1c62,0x4df5bb75df5b5b10,0x895dfd75df5b5b6f,0xd1c9c9c1cf8f5b5b,0x88f9c10f5b5b88f1,0xc88f9c88f9c88f9c,0xdfc75df1cececac9,0xf1ca74df18f1c485,0x5b10fc94df1ce75d,0x10f5b10f10f5b10f,0xff75df975df5b10f,0x33dfe33dff9f085d,0x92b2fb2f29cb2f2d,0x5df1c2995dfa85df,0x99585df223292913,0xa0dfcb2495dfcb52,0x8fb35df80b20b257,0x2b2fb2f1c9c9c1c7,0xfac9cb2fcb9cb2f2,0x9c80bb2f9c0bcbb2,0x24df61fa14df8b2f,0xdfcb1c595dfaccb7,0xf80b1c095df0b7a0,0xb27a0dfcb81c195d,0xdf820b20b2ec3dfc,0xb0c0b2359f832e85,0xf0b8cbcb3ccb80bc,0x33df80b395df295d,0x85df24b4b24b4b2f,0xb3b2795df3b2ab2b,0x3ec23c35df312123,0x1e13b4b1e3b1e4b9,0x22885df34b2e34b3,0xe3b895df3b3b0e3,0x1db4df32322e31e1,0x2314e3223e33b31e,0xb4b531df23321e32,0x6dfa92531dfa4b24,0xe95dfa020a02f27a,0xb1240461df3b6266,0xc2112c2df2c07df0,0x4b2531dfa083233e,0xdfa0a5df2a531df2,0x3dfa2461df3b2924,0x1c20e32820b212a8,0xdb4b531df3b4ba4b,0x33817b4b13b531df,0x61df3baf95dfa3b8,0x13bbb1833811ca14,0x4b3313313ba33a3b,0x3b53b0e6a595591e,0xb554b4b03a1e31e1,0xb3b4b4b2e32a33a3,0x380e3a3ba4b334b4,0x323313313b333b35,0xfd8f4b24b4bd8f23,0xf2fa6df5a5df92d8,0xdfcb0292a5dfaf3d,0x40ce0df3b62669a5,0x20151f2b07df0b12,0xb2d8fd8f083233ec,0xda5df21a5dfd8f24,0xdf3b2b24dfa24df,0x5df212b83dfcb2ce,0x20e3282bc2df0bfa,0xbd8f3b4bd8f4bd8f,0xf817b4b13bd8fdb4,0x5dfb1f3b8d8f33d8,0x5df1ce0df3bb1fba,0xbbb1833812f2df6a,0x4b3313313b333b13,0xf47bf3df0b6df71e,0xe1443b3bbd3baa5d,0x2e315f30b105f181,0xea5df4b4b033a5df,0xdf18c83df3bc24df,0x23a5df0b1e3110b5,0x34b34b4b14b3b2e3,0x18a5df3bca5df4b3,0xf33b7c4df334a5df,0x316e3df33b33ce0d,0x7b0725df100e310e,0x1cf3df1ee4df17b1,0x7bc01df01e10410,0x1c5df0c01dfc01df,0xd83df0040ed4df0,0xc01df7bc01df1040,0x14410c01df0e407b,0x4014414042c5df40,0xe17b100ec1310010,0x1df3df0e190e14b0,0x1e130e10040e1001,0x4080807b8087b1e0,0x110010100e83df00,0xe401e7b725df100,0xf407b2e17b2e107b,0x10c5df2e14043c5d,0x11001010d94df2e,0xec2b38005e1410,0x8b8b4b2b4b8b8b2b,0x62b66001e930e9,0xc2df2bd07dfab12b,0x908b8088b1e01ab3,0x8006005d1df09909,0x68b01e92b0080080,0x2b1e8b2b1e8b00e,0x60060608e900e9,0xf2babdc5dfab2b2b,0x7b4b0d0d4c0d043d,0x40b0b7d4dfad0d4b,0xd0d010440d0e6b0d,0xd0e10d00d0017dff,0xbadad2b332b10df,0x5df042f45f0b0d0d,0xc8bad8b0eadfd05d,0xad5dffda90c0d0d0,0xc0c60600dfda90d9,0x1e07abab0e7abab0,0x208d4dfeb00f0f9b,0x70101b040e08d0e0,0xe070eb080108c5df,0x708b77eb5b07074,0x7929cd5df279770,0x74d5df97f700673e,0xdf6c004b4b1e07ab,0x3b0e050f0e0209d4,0xfab0803010117df0,0xab4e0ab06c0ec5d,0x5dfab6cab6c5b0ab,0x5b08bab8bab8b3d,0xb5e0a9a9abbd5df0,0x7ab7fd143dfab65,0xfeb774b4b77d3f70,0x4477bd6b7477ad4d,0x771171be47df1b71,0x37070dc5dfab70e3,0xfebebfc5df770303,0xf7cc002df0e78d5d,0xdf070b25dfab7f4d,0x77ebabeb70eeb1a5,0x77dd5df77cc0e78b,0x7ab7676060707979,0x5df6c5df8e07ab1e,0xb228bde0904fe07c,0xb80b8b8b0b061e08,0x5df20b0063e088b8,0xe028282613df0bcd,0x85f9980b8d5df0b5,0x2f60e9bd4df8b4e9,0xac5df9910e912e9e,0x1e6791df63e8b1e9,0xdfa7cd5df7afd77a,0x6c25dfabd5dfa615,0xb778b8b778b1e68b,0xe92e606602e62e8,0xdf7b4ffddd5df7fd,0x4b3e07192df79d5,0x676df0e0471df0e,0x10e0217df8e090e,0x471df2e090e030e,0xd25df00fe0ed5df0,0x71df05b1e0abaaab,0x8abab86c471df6c4,0xba8aabaab0e05b00,0x4b3e08abab85e08a,0x86df0e01e1df0e0,0x30e010e048e090e0,0x1e1df2e0bc5df0e0,0xa71e01be02e5df00,0x117b144105b1e07a,0x1711e410e05b007b,0x91991be91e15e0a1,0x1441461e43e8b911,0x61e4235df113e5df,0x414418b118b14414,0xc8a0df06601e1411,0x1df08a0df8a0df02,0xf06e5df0640c0f2d,0x5c5df09e5df04c5d,0xdf8a0df02c8a0df0,0xf0ee5df4e5df08a0,0xf4df07e5df06e24d,0x2c6435df0ae5df08,0xc8a0df2c8a0df62c,0x62c8a0df2c8a0df2,0x3f2df6de5df8e5df,0x94df6be5df6b74df,0xdfc4fce5df5e5dfe,0xf10107b14b171243,0xf1991010bb6df70,0x66df31e13b161917,0xb07b7b0c5df113c,0x7b0e18ae0dfbb0b0,0x6b70f00e17b7b13e,0x4f5df170f100bb0e,0xe0a0e1bb70f1a1e1,0xb09050e91df08b0,0x5e6df0022e0fe4df,0xb01c5df8007e6df,0xe00b2e00b00b0e0,0x5b07b0b0be91df0b,0xb4e05b00e91df0b,0x13f5df10b0b106b0,0xdb5dfcb5dfee00b1,0x6e0f57dfe57df0e0,0x31df1e019e0931df,0x931df05b1e07baa9,0x187b931df22931df,0x221f5df0e05b0081,0x1281e05b2e08118a,0x1df4408b4405b402,0x1a7dfcb6df449086,0x46b4406440990e40,0x297dfe87df0e400e,0xb02c5df3c5df0e40,0xb05b0861df5b05b5,0xe4045b46b006b005,0xbd0faa70f5b05b00,0x1df1e41e6b861df6,0x40e0d0fbbbbdc486,0x1e6b1e4abba70f3e,0xe07b0e04b3e01e4,0xe018e090e0db6df,0x7b2e0411e031e01,0x1e07baa7b17e019e,0x5e10e05b005e105b,0x8b0e04b3e01e15e0,0x62e040e090e090e0,0x30e010e0af6df2e0,0x2e08b2e0eb5df0e0,0x9835df5e044f7e09,0xe09007e8b061e01e,0x4c7f5df4c5e05e90,0xdf8b8ba1b1b343df,0x14664911a499a9b0,0x5df11a715dfaa199,0x24df5a5a9b0dfaab,0x106df1ba1b1baaf,0xdf01faa9b0dfa01b,0xaef5dfaa62faa9b0,0x70f5b05b01eafd0e,0xfabf5dfa7fdf5dfa,0x9b0df0e04b3e0adc,0x10e098e090e040e0,0xf2e0bb5df0e030e0,0xdf8e0ff5df009b0d,0xe062faa70f4e0006,0xfd9b0df62ffd05b1,0x62f9b0df62f9b0df,0xfa70fafd0e05b00,0xcf5dffd5e0a70fa7,0x443dffd]) b0C b3U b3W rfl (by decide+kernel)
def b2u:=[h0::a8Y,h0::a7V,h0::a7Z,h0::a7N,h0::a75,h0::a8j,h0::a7O,h0::a7P,h0::a7U,h0::a70,h0::a7L,a9l,a8c,a8B,a8o,h0::a25,dV::a2N,eT::a2N,eT::S6,hY::a2N,hY::a70,a8L,r0::a7L,b6::a3L,a8h,b6::a32,a8O,a8P,b6::dI::S6,b6::iB::S6,a8U,a4F,a27,a9z,b6::b0::bZ::T2,b6::b0::s4::W5,b6::b0::s4::T2,b6::b0::s4::U3,b6::b0::s4::T5,b6::b0::s4::yX,b6::b0::dL::U3,b6::b0::cA::T5,a8V,a9X,a8W,a9A,b6::b0::c8::iG::rJ,a3j,a9Z,a76,a7T,b6::b0n,b6::a5M,a94,b6::b0::c8::j9::xT,a7Y,b6::a4C,a7Z,b6::b0::c8::e9::zA,b6::b0::c8::e9::xX,b6::b0d,b6::b0::c8::e9::zO,b6::b0::c8::e9::yF,b6::b0e,b6::b0::c8::e9::S2,b6::a8l,a73,a9B,[b6,b0,c8,d2,c9,gN,d0],[b6,b0,c8,d2,c9,0xffff0000fffff0f0,d0],a77,a9i,a7W,[b6,b0,c8,d2,c9,dQ,d0],a8e,a79,a8C,[b6,b0,c8,d2,c9,l2,f3,d0],a71,a8q,a8j,b6::b0::c8::d2::H0,[b6,b0,c8,d2,c9,f3,s0,d0],b6::b0::c8::d2::R4,b6::b0::c8::d2::L8,b6::b0::c8::d2::c9::tD,[b6,b0,c8,d2,c9,f3,d0,cX],b0x,a78,a95,a8k,b6::b0::c8::d2::c9::xA,b6::b0::c8::a1m,[b6,b0,c8,d2,c9,e2,d0,l9],b6::b0::c8::d2::H1,[b6,b0,c8,d2,c9,e2,d0,eG],a8J,b0s,[b6,b0,c8,d2,c9,d0,0xffffffff0000f0f0],b0u,a9F,[b6,b0,c8,d2,c9,d0,oH],a9G,[b6,b0,c8,d2,c9,d0,0xffffffffa0a0a0a0],b6::b0::c8::d2::wK,[b6,b0,c8,d2,c9,d0,oI],b6::b0::c8::S2,a9H,[b6,b0,c8,d2,c9,d0,eG],a4c,a9I,a2S,a8Q,a2Z,a72,a8i,a8p,a8K,a99,b0a,a8a,a3d,a2Y,a3L]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4Q:LevelN true b0y 8 b2u:=levelStep_fast (nl:=1424) (nx:=b3Y) (decHints b0G 10936 [0x6df0107b8b8b7b11,0xc90e10108b6df1e0,0xf1a06df1466497c7,0x807b7b10b1e1466d,0xbb7c7c1010026df1,0x7b17b4b10b0e111f,0x115b5b107c17b17b,0xe1abb7c1330e100,0xb2b090fb2b4b2b33,0xb0e92b02b03c6df2,0x2b992b2b076df7c2,0x2bd66df72b13b2b6,0x8fb2b2b705df12b,0xc82b02b0126df2b8,0x2bfb4b2b2b330e87,0xb5b2b033fb2bfbfb,0xf216df2b1002b2b5,0x2b584df12b2b416d,0xd4f2b2b33a3c7c2b,0x9a0a3e023f05c0e0,0xf004d6dffc6df3e0,0x955df0905df805d,0xf4e078fa2e0a023f,0xa4b23fa23f00226d,0x2b005b05b005b04b,0x32b1a03dfa11e02b,0x905098f08b0e02b3,0xf0e6df3e09e4df80,0x20a05df0b008e6d,0xe078f008082e0808,0x8008080800093df0,0x5b04b8898fb35df,0x3df8105b084e05b0,0xb4b2b332b332b171,0xb40d2bec6df2b7b2,0x617df12b01042b6,0x1e12f6df12b1e101,0x8088034df887b12b,0xb2b3311010726df1,0x16df2b117b4b17b7,0x105b012b17ca1bb6,0x9b0e01330e13312b,0xf18e070fc6df06d0,0x5df365df0110b05d,0xe019e0326df6d026,0xd4b6dfb6dfb6d5b0,0xf2dfaa06df05b4b6,0x5b5b7e0a7ca7ca5,0x32b2b3cf316df2b0,0xf0fd1df09b0e02b3,0x457df1b3e0700d6d,0xf2e0880201104100,0xb0e0101010e0193d,0x87c05b4b88fd1df5,0x332b88005b83e0a8,0x59961df8b8ba112b,0xb557df1ba1466495,0x347df1ba0a041a1,0x170dfa225dfaa01b,0xaa234df1ea961dfa,0xfaa961dfa11a8080,0xdfaa4ba4b961df01,0xb05b00e1a10ea916,0xf2ba26f516dfa7c5,0xe02b392df3a3116d,0xab02d6df04b04b0,0x30201100857df13e,0xb00808080804b5df,0xe010100293df0e03,0x83384b030c35df31,0xb6d34b33806df34b,0xb37e0a337c833805,0xe4b3300133113315,0x57df1a1566595591,0xb4b7b5df3a3a1e19,0x300e30a0e3a3baa4,0x4b334b4b3b4b4b80,0x3033b32b0e3a3ba,0xdf71e4b1e313313b,0x143b3b47204df3d6,0xdf1e1a57df1316df,0x5df38b5df15f3a35,0x134df426df4b4b9b,0x35df0e318f83df3b,0xb34b4b14b3b8030a,0x16df3b716df4b334,0xb33b03030a337c15,0x31df5e00e310e315,0xe0b57dff17dfae04,0xdf2e03b5df5b5df3,0x431dfc35dfde0431,0x7b4b105b1e04ba4b,0x31df4b22906df4b1,0x14f2dfa10e05b004,0x2215b6e0a22c06df,0xdf0e06d0e06d3e01,0xdf7e07e4df0e04d6,0xf65df075df004b05,0xfce0526df006d2e0,0x1e0fbaa6d1e0826d,0xbfb2bfb6dfb6d05b,0xab06df0e05b002bf,0xe02b29fa2bafa2df,0x3cf316df2b1e05b2,0xb08b5b5b05b5b02b,0xdf5b5b901f0df5b8,0x990e5b02a7df5d6,0xb5b405b5b6065b5b,0xe5b0497df287df5,0xb5b0ec5b5bc05df4,0x26df5b01f0df5b05,0xb05b005b005b5b06,0xe5b0926df0e5b05,0xe5b1f0df5b7caa7c,0xf2d1f0df2d1f0df1,0xe02d1f0df2d1f0d,0xa6f2df7c916dfa7c,0xf616df5e5ba7ca7c,0x98f0543df4cf716d,0x89a0a9098f98f02d,0x50e050ae4df8e4df,0x5df0526df326df0,0xcb2fb35df8605df5,0x98f8898f98f7caa7,0x8f098f5b5b78f02d,0x898f2d82d98f2d9,0xc78f05b626df5b1e,0xb878f087ca8a7ca7,0x3df8f16df0fc3df5,0x5b05b083830e881,0xb08e4f426df8805b,0xb0226df04b4b04b4,0xdf3110826df12e0a,0x6b5df32b5df33c35,0x31e104b0e3b01e4b,0x2e3d16df34b2e34b,0x1e13b03b926df3b0,0x30301010eb4df6e3,0xf0e04b6e07e30330,0x90e06d6df0e0071d,0xe030e0411e049e0,0x46f00071df2e0ec,0xe030015e0393df7e,0x5b1e04ba4b071df0,0xb334b1071df0e410,0x26df14410e05b004,0x4b3e013315e0a33a,0xe090e090e08b0e0,0xe0027df2e062e04,0x4b0e0ec0e030e01,0xf0e090e090e08b0e,0xd26df2e062e0ad1d,0xd35df0e030e010e0,0x4b18b4b1061e01e9,0x3919910e09004b33,0xb04b8b013315e093,0x600ad1df090908b8,0x35df03010c26df00,0x8b4b100e68b01e9d,0x991900e904b334b1,0x3316030106093391,0xe0ed1df0e04b3e01,0x7df8e090e01d6df0,0xec0e030e010e012,0xe0e26df00ed1df2e,0xb1e04ba4b7c0e03c,0x4b334b17b4b105,0xa337c17ca10e05b,0x95591e4b3313315e,0x95df3a1e31e15665,0x302e3a3b554b4bd,0xa4b334b4b3b4b4ba,0x13b030353a0e3a3b,0x1df0e04b3e033133,0xe090e0bd6df0e083,0xdfe17df3e062e040,0xc1e0431e011e0757,0x536df00831df2e0e,0xf1e034e0736df9e0,0x105b1e04ba4b831d,0xb1831df7b4b831df,0xdfa10e05b004b334,0x15e0a33f26df17f2,0xfcd6df71e4b33133,0xe63df3b443b7404d,0x57df1136df14bd3b,0x15f3e35df2e31e1a,0xf4b4b7a5df33a5df,0x493df3b334df636d,0x1e311836df1236df,0x3a5df0300e3e35df,0x4b334b34b4b14b3b,0x6df1336df3b436df,0x15b33b03030a3303,0xb28b8b3320e310e3,0xf6920e92998b20e4,0x622e62561df6561d,0x25d2df0bea7df211,0x85df20e32a16df81,0x2998b20e4b28b8b5,0xe6240561df692099,0x2df0b427df211022,0x1e9ec20e3208127d,0x38b818b4b11e68b6,0x1933919913e988b3,0xdf33213316336166,0xb0df24b2db0dfdb0,0x34df0b7df20d5dfd,0x93df442442964df4,0x2812421128c3df45,0xb2db0dfdb0df20e3,0x29fd5dfdb0df20e4,0x2e64dfd64dffe6df,0x2649c3df44240449,0x20e3208120442110,0x4bdb0df4bdb0dfec,0x33814414db0df1e4,0x814410e4c36df448,0x4314433441441833,0x8b28b28b8b992413,0x1df692534df920e9,0x1b7df20b626626bd,0x82b16df826d2df0b,0xb8b4b28b8b685df2,0x534df9921e98b24,0x22e6240bd1df612,0x12c13df0b52f200b,0xd05df23832146df8,0xb8b8b0b1e68b61e9,0xe69e960e988b8b80,0xe10180b346df0b5,0xf7b87b87b7b51f10,0xdf1e48634df81d5d,0x17b1345df6e14693,0x274df0e190e14b0e,0x1311010140e100e1,0x47b1e41e7b0e142e,0x4446df441e17b2e1,0x7b7b151f206fe10e,0x34df22d5df7b27b2,0x12793dfcb2bbcb27,0x127b112121120e12,0x2474df11291124b1,0x20102660e12400e1,0xe7b1201320e12113,0xe17b2e1cb1e7bcb1,0xbbcbbb546dfbbcb1,0xa2041dfa11204fe1,0xdfa2b7df27041df2,0x112893df42442a64,0xb2041dfa21281242,0x52f207041df24ba4,0xf442404492094df7,0x120442110264ac3d,0xce4df23132746df8,0x4414041df1e47aa7,0x4410e40bf4481181,0xf114114144181171,0xc46df802b141946d,0xb88b88b8b02f2b08,0xa8a1e6902df63e98,0x45df2b8b46df82b8,0xb8b4b2b4b8b8b2b5,0x62b6602b1e939098,0xdf2b627dfab12b06,0xb1e68b64e91abbd2,0xe6de92b8b8b2b1e8,0x2babab2b2b1e62b1,0x2211dfa9f3df02f2,0xfa3b7df2a211df2a,0x3dfa2661dfa2b64d,0x2c16df820b20b299,0x4b2211dfa785df28,0xdfa320a211df24ba,0xa6240661dfa921c4,0x7df210b0266bc3df,0x8329812cd2df0b72,0xc211dfaabaaab920,0xdf6c0ba211df01f6,0x6dfaa8abab80b211,0xbaba0b661dfaad4,0xaba80ba0c0b8aba8,0x4b8b8b80bab0b8aa,0x6302df61e98b8b4b,0xdf1cc2df756df11e,0x8b61e9645df33706,0x94b334b18b4b11e6,0x361661933919913e,0x4b4b35f35f133163,0xf3d5df3d4df2d4df,0x3bfd4dfa34dfa56d,0xa93df40f40f6b0df,0xdf1dc2dfb56df13b,0xf745df33d16df806,0x674df4b056df885d,0x3dfdb4b6b0df3b4b,0x4b334b17b4b13bcc,0xf3b40fe56df40f3b,0x18f2dfc56df16b0d,0xbbb1f94df33856df,0x6b0df336b0df3b13,0x643df13d56df313b,0x4df2ab4b24b24b4b,0x2b93df3b23b3b2b3,0x2320e3906df32121,0xb1e4b885df3745df,0x2e34b31e13b4b1e3,0x3bf56df3b3b8b34b,0x232956df2e31e10e,0x2e33b31e1fb4df33,0x33b332326b0df33b,0x332321312e32e3df,0xdf0e2020ebeb0e31,0xdd0e71f5df82f891,0x28b770eeb7eb9b77,0x101b140778d6b702,0xcb0e78117094df77,0xf7929866df271b1b,0xe767676891df782,0xb87b7ab7766dff4f,0xb12b1881882b80b2,0x7b4b17b7b2b7b4b2,0xb2b6b6b2b43312b1,0x19b27df12b0e1442,0xb1e13f6df12b1e19,0x9176df10d1bb0d12,0x12b13b612b331191,0x8eb13a66df30e133,0xb9b70e1710e82020,0x11eb84b770eeb7e,0x7df1b7140778d6b7,0x47df279794171bc5,0x97787794df779292,0x6a80df73b7117797,0x66df2b780e76763b,0x2084b2b582df373b,0xb4b832b0e3883b20,0x856df34b384b3b84,0x50f3b80338b34b33,0x1a67df1813b03b3b,0x33babdc4df38381e,0xdf33b33bab33980e,0x3313311363633a80,0x7074dfdc6df74b4b,0x26df845df317cc3b,0x714b3b74b4b7833f,0xd3b74334b334b34b,0x1b67df171443b3bb,0x173b7fc4df37371e,0xa80df33b733970e3,0x3133a66df3163633,0x61e94b84b84b4b0e,0x4b1e95e31e11e63b,0x3e95e31e11e63b69,0xc4df3933930e1911,0x204b4b01fe31e1e,0xc0e3c06df9d3b0e2,0x34b34b4b3b1e4b31,0xb0228b34b33956df,0x1e13b03b3b50f3ba,0xab3b1c4df3ab3033,0xab323320e3113b3b,0x636339d1df33b33b,0x6df74b4b33133113,0xf317cc3b7c64dfad,0x4a5df33036df945d,0xb34b714b3b74b4b7,0xb3bbd3b74334b334,0xe31e1b67df171443,0x6df173b78c4df371,0x8d1df33b75e31147,0xdf00e310e3163633,0x500e31df808e31,0xa91df0980095008,0x16df010800c93df0,0xb4b55ab985df803e,0xbe31df54b5e31dfa,0x1df5b4be31df04b4,0x1e0833817b4b10e3,0x91df05b55b776df5,0x5650051e381ab51a,0x3dfab637df511006,0x105b0951e3981110,0xb0e0dfa13313b030,0xdfa0e0df0e0df4b4,0xdf50aa654df556d5,0xdf1e44e4dfa05fe6,0xa45df33a14414d93,0x4b0e0df550e0dfab,0xe0df54b50e0dfab,0x44140e0df1e44b4b,0x76df440e34b334b1,0x1144111e4797df49,0x941102e40451e3ab,0x1441951e39ab1194,0x4f0df01331443344,0x7005004f0df0b00b,0xb91df097009500,0xb00b00b0700e93df,0xf54b54f0df775570,0xb5b4f0df04b74f0d,0xdf0b770b04f0df5,0xf51e0eb4f0dfeb4f,0x7b91df05b55b186d,0x7575cf2df7897df5,0x752f517006565005,0x735d76df715c13df,0x5b00b070684df53,0x87b87b7b70b70b5b,0xe1017c34df877b,0x14f93df1e4ce4df1,0x7b177b7b7c45df6e,0x7b2e147b1e44b2e1,0xdf4421f130e192e1,0x10a4df6e10e4386,0xe192e131e10140e1,0x5577b7ba7b7ba01f,0xbb5de4df100e1017,0x557b75e150a3dfaa,0x1e7b54b2e17b177b,0x5486df55121f6e15,0xe10160e10ae1bb5,0xe63e2cde13134e13,0x2f5df642e6754df1,0xf9f4dfec2df686df,0x45df04f786dfd06d,0x1fe65e2c62c5e6d,0x3dfb7f886df586df,0xa54f54fa7b54fa74,0x54df5a97df57d5df,0xa0552f50a2e4dfa9,0x4141a3df1e4715df,0x554f5cf45df11a14,0x554f5c7b7b54f57b,0x54f1e44b7b54f54b,0xe40e17b117b14414,0x13e4d97df4496df0,0x1e1e66dfdd111e41,0x64596df4041b4df5,0x6df01949411401e4,0x74df53131196df09,0x396df11411414412,0x80c3f808c3f0141,0x31df0ec2b0038008,0x800808002a3df000,0x3f2bfb9cfb1c2b00,0xf04b2bc3ffb4bfbc,0xffbc3f0c3f5b5bc3,0xc3ffbfbc3f2bfbc3,0xc7a6df696df92b2b,0xb0a6df5b002f2b31,0x1c896df1c031df05,0x96dfc96df2bc74df,0xdf5b002a4df2b1ce,0x40031df062b661a6,0xf2b937df996df12b,0x5b1e01ff3df403d,0x96df2b2b005b005b,0x843df2b5cff96dfd,0xf5a91f91fa5c91fa,0x5350a3e4dfa5f97d,0x3dfaa68f5d95dfa0,0xaaf4dfa6a6dfa53a,0x5591f1c91fa8a6df,0x1f54b591f5c1c91f,0x91f8c8c91f54b5c9,0x5c91f5c91f5c91f5,0xf58f3df02f55c91f,0x68f68f55ba6df568,0x5df2df1c0a7df51c,0x2b4df51c5f66df1c,0x68f56566ca6df505,0xdfa37df51a86df40,0xf696df15703df603,0xc58c50531c35a96d,0xdf4a6df8c558c558,0xb31df943df6cf9a6,0xb20200b0b70f0b0b,0xbf16df2250b50e0,0xb31df0bb31df8b0b,0xf0bb31df0c7b0b0b,0xb6df0b4c0959b31d,0xc13df0b0b550e0c4,0x80b6e6df0b220660,0xb246b6b0b0b440b,0x13b6df1120b5b6df,0x8b28b28b8b80b0b1,0x26420e4112929299,0x212026df81242114,0x24b28b8b1e9d85df,0x81441461e44b8b8b,0x913e909929299811,0x6464424044911919,0x7b6df81204421102,0x141441ef3df23132,0xdf07b7d0df01e141,0xa005007d0df7d0,0x4a3df00409a0095,0xdf5c655df0101040,0xdf5c7b7d0df557d0,0x4b7b7d0df54b57d0,0x7b144107d0df0e40,0xdf4cb6df41e07b11,0x70f11441140441a7,0x949411001e400511,0x3131ab6df9b6df11,0xe140101040df3df5,0x278f80887c88a3f1,0xdf82285850e89820,0xb88a3f8a3f8b8e85,0xdf0959a3f8a3f3cf,0x8550e3cfb6df8044,0xdf2e6df80b066038,0xc822ce3df0b88ae6,0x80d3df3c88d21df3,0xdf828913df83b6df,0xb0b1f3df2b288c6,0x87ca3f8fb8a3fa3f,0x92b089802b8044df,0x85a3df3c8d21df3c,0xf82b8fc2df83f5df,0xfb7c855df2b86c6d,0xffb4bfba3f2bfb2d,0x11ffba3f3c4b2ba3,0xbfba3ffba3ffba3f,0x92b2ba3ffbfba3f2,0x2b37c1d6dfeb6df,0xdf3c7cac6df11f3c,0x74df7c1c6df7cd21,0xb7c7c6df4c6df2bd,0xc62b63c02b3a4df2,0xf9c6df2c6df12b03,0x803df2bd67df147d,0xdf2b41be3dfae3df,0x11f3c11f3c02f1f3,0xf0c6df2b2b3c3c2b,0x8b8b2bc7fd7f5c6d,0x69929292998b28b2,0xb20b6266266d1df,0x9f85df282126df82,0x4b8b8b24b28b8b1e,0xb80b8b8b0b1e68b6,0x6be90932929981e8,0x10b022e62406d1df,0x812903df0b247df2,0x5e602f208323c6df,0x5c23f080bdc6df0b,0x500a0050023f23f0,0x3df00691df09a009,0xbf4df00d6df006a,0x23f5c955df02d6df,0x54b523f5c5c23f55,0xf5b5b23f04b5c23f,0x23f5c23f5c23f023,0x5d6df51e05c23f5c,0x691df05b52a7df5b,0x7c5076df7c57c57c,0xdf006565003b4df5,0xfb03df347df512b6,0x3c6dfeb6df15c03d,0x5b05b002f537c35,0xf3d6dfec6df5b05b,0xb761dfa43dfc62d,0x200b0b0c2e0b0d0b,0x4b0b0b761df0b820,0x761df8b0b761df0c,0x90e0cbe6df0b4c0b,0x46b6b0b0b440b595,0xb0b047df0b2110b,0xe0b110b112223df,0x30c6df2b0b1b13df,0xe0b0c860602b130b,0x2b61df0b0b80b80,0xe200b022cb1e207,0x1dfcb9b22b61df28,0x6df008b22b61dfb6,0xf2522929cb5b5bce,0x1208d6b22402494d,0x2f2290e2baf1b224,0xb0f2021281229225,0x8b28280b80062602,0xdf500e650e95998b,0x5dfaf15df5202ff5,0x558b658b558b5909,0xe93a7df6985f598b,0x1b41541e64455952,0xf1b24451f13df1b5,0x111c6df11201b052,0x8e7f9e6df9960605,0x252e2522a5492df5,0x59b225c28f15df1e,0xb28b22156df25c8c,0x94df22e5564df258,0x2d3df522de0df524,0x23df1b25b6df0b22,0x2b0f20282810e20,0x1e6df820b820b626,0x2d01df2a92df822,0xe208022cb1e20ab,0xdfcb4b22d01dfb2f,0xf2d01dfd01df8d01,0x6df008b28b22a56d,0xf2522929cb5b5bde,0x50f5b223b023c4d,0x33226c6df8220b21,0x2f2232232290e2,0x20e0b62602b0f20e,0x50e95998b8b000b2,0xe26df50195dfa0e6,0xb558b590a5df5202,0x7df69598b558b654,0x12e63b655952e94a,0x6df4c6df51d13df5,0x321d6df0e533537c,0xb60606602f520303,0xe2522a99e53df550,0x25c0a5df0e282252,0x22066df25c8c54b2,0x3c4df22e5258b28b,0xb2123d3df5223b52,0xf0e23328c6df8220,0xb62602b0f205502,0x163df20b22dd6df2,0xdf78d5df5bf5bf28,0xa3dfa6fa6f0e7b54,0xf0b0b426df88a6f7,0xf636df0395df295d,0xa5dfea5df202536d,0xbfa6f4b5bf4b5bfd,0x4dfd3f8b5bf8b3e5,0xe6df0ea6fee6dfb5,0xb44a6f5959e74df9,0xf1b814bd6b1d3df6,0x335c6df1181be67d,0xf9d6df7d6df4f3df,0x3df233e3f3328d6d,0x6b0fa6f0af3dfbf,0xb0b0e80b80b634f6,0xdf62e95b1e93e8b0,0xdf5b2e6ee5df64e5,0x26df5bcf4df5bce6,0x5dfa55df5bde6df6,0x8b58b8b0e98b9959,0x95e8b1e68b60e8b5,0x2e93a7df996995b9,0xc0f6b0f60e94a7df,0x987df544b6df44e6,0xb6df45123dfa13df,0xf69ff87df5ac6dff,0xbe6df5e67f3df579,0xb4bb43df0afee6df,0x8144df8ab4b84b84,0x357df1148a3df1e4,0x4b1e3b55df2e30e1,0xb314b1e144b1e41e,0x110e4977df445e34,0xe3a66df30e1867df,0xdf313318e3431e15,0x807b8087b00e3363,0x10e09a3df00bb070,0x1013011004100100,0x4b7b077b4b7c55df,0xe17b14b4e107b5b,0x1bb07a77df5b0133,0x1330e191637df4e,0x103011006100101,0x8b111e30e11e310e,0xbb61e98b8b4b4b8b,0x101427df102e11e6,0xe68b698b1e91330e,0x338b0e18b14b4e11,0x19191e191e13e911,0x30e1016103e1330e,0x11e30e11e310e313,0xf033f33f09b33f01,0xdf00f21df070ed6d,0x1b004c001b0e0aa3,0x5df0cf6df014c004,0x5b5b33f07eb9b7d5,0x33f1b1b33f9b033f,0x33f1b4b1b33f9b9b,0xb09b33f9b33f4b9b,0x1b7f21df07b77df5,0xb17f74df71b647df,0xdf7094df791b52f1,0xb001b006a4df7df6,0x5b0061b4f21df005,0xe05b05b064d3df6,0x1b7cf4c747df1b4c,0x2df31b7f6df6f6df,0xb88b8b403df1b3d7,0x1e6402df61e98b88,0x27df802b10d2df81,0x2b112bd05df2b085,0xb18b8b11e68b61e9,0xb4b2b8b8b4b8b8b2,0x931e19913e92b112,0xe602b166199113e,0xab112b61162b62b0,0xdf1121f2b31107df,0xdf0e9c43df11ff6,0xfb0df9b9bfb0dffb,0x444dffd6df7fb0df,0xa3dfcccc231dfbb7,0xdf11b847df1b1bbb,0x727df1b06f5dfdf4,0x6dff05dfe05df01b,0xb7eb9b7e55df11f0,0xbfb0dfcc9bfb0dfb,0xfb0df1b1bfb0df19,0xdf1b4b1bfb0df9b1,0xcc79b117b4b9bfb0,0x1b1231dfbb7c77df,0xe1084df11b947df,0x1ab1178c4df791b3,0x1b4231df0bb11b1b,0x1bb65d3df63d01b6,0xdf18a2df21f1bbb1,0x319ab053df0e10f6,0xb0b8b0b8b8b91b31,0x802df69e54df1e98,0xb1ba47df1b0b1e6,0x1b52f1b00bef4df,0x1e90ba0ba715df0b,0x8b1b1b8b0b1e68b6,0xb8b1b4b1b8b0b0b,0x190ce960e91e8b4b,0x61b00e61b1b661e9,0x7df1b0b0e93e601b,0x307df0b1b8cf0bb4,0x5f0bd2df1b30b31b,0xb00b065f0b00b6,0xb00ca3df00c91df,0x100ec2b00310010,0x5f07b65f7b65f2b0,0xb17b7b1065f5b5b6,0xb2b65ffb4b7b65f2,0x5b02b65f1165f2b4,0xdf1c91df05bd77df,0x7df92b19f2df507,0xdf2b94c2df837df6,0x105b02b112b684,0x12b0010062b0065b,0x151f2b31b07df0b1,0xe0d43df11807df1,0x792f0b9b0b92f92f,0xb131dfbb7544df0b,0x7df1b10bda3df0c0,0x1b3101ff4df11bc4,0xb11016df7a5df0b0,0x2f9b92fbb7eb9b70,0x2f1b1b92f19b92f9,0x92f1b4b1b92f0b19,0x9b92f1192f7b4b0b,0xdfbb7e77df2c0df7,0xdf11bd47df1b1131,0x791ba37df1b97184,0x1b17a4df117784df,0xb60b01b61b00b11b,0x1cb2df51f1bbb11b,0xf0b153df0e11f6df,0x8b8b001b3131707d,0x4d1df090908b8b0,0x41b00fd001b0e060,0x55df0117df01fd00,0xb1b8b00e68b01e9f,0xb8b8b1b4b1b0e8b1,0xe91be900e901e8b4,0x660061b00601b01,0xde47df1bfd0e0606,0x7dfe07df1b172dff,0x2df1b3e72df31bf0,0x120201811e8d2f3c,0xf8d2f9b8d2f3c221,0x3cf77df89b7b88d2,0xf88766df87327df7,0xdf8bb806b077f84d,0xcb8ad3df83c88601,0x2df0481457df81b1,0x111b8057df81b81d,0xaf2b21917df10e23,0xdfd2f87b8d2fd2f7,0x1dfbb8644df84d5,0xd2df818ea3df3c86,0xdf12b11014802b11,0x7bd2f165df2b1717,0xfd1f7bd2fbb7bd2f,0xbd2f2b17b7b17bd2,0xf12b4b2bd2ffb4b7,0x7dfd1fbbd2f2b1d2,0x7df1601dfbbd1f08,0xdf517df92b19af41,0x884df2b91b2dff37,0xb12b24f11b66df2b,0x62b0bb63c02b1bbb,0xdf112b93f1193f2b,0x7dff47dfe17df317,0x17df1102b9cf3175,0xe43df19cf1157df8,0xdf7b0df51f7af2b,0x5d5df7b0df27b27b,0xa3df420e42744df2,0x6df811212421142f,0xb7b0df695df21272,0x7b0df1e47b7b0df7,0x27b0df7b0df14414,0x81184b7b7b0df24b,0xdf14410e4187df44,0x84df92047df29566,0x414418118a84df9,0x4466d3df44024244,0xf411043242114411,0x32617df84141357d,0x6d6d09b6d051f201,0x1d0df0700e6df0,0x457df1b0e00b3df,0x110041b00005df10,0x5df365df0f17df10,0xd5b5b6d07eb9b726,0x6d16d1b6d1b6d106,0x4b9b6d1b4b1b6d9b,0x7287df5b09b117b,0x7df1b466df11d0df,0xb97284df1aaf1b55,0x7b84df791b347df1,0x1005b1b008a4df11,0xb0061b41d0df005b,0xe05b01067d3df65,0x2df1a57df12f6df1,0x7df317df253df137,0x79b9b51f1b313161,0x11b141b3df4f54df,0xf1b202006df1b00e,0x1b1b9b9b49b7025d,0xa7df479b1b1b9b8b,0x591b91b911b10e45,0x61b3e411594df1b,0x991b41b1b41b4404,0x7df99201b052f1b2,0x3e29b1b1181b1141,0x220e9b025df3e21b,0xf29b22256df29b9b,0x52866df20e7cb7f0,0x2de0df2527694df2,0x6b02420cd3df2cb2,0xb1bbaf21b21b8d2,0x22227df822828922,0x22cb227b2c92df1,0xb7bcb0e20100e201,0x2b56df27b184b227,0xabcb387dff0f29b2,0xc4df227194df22,0x420e050f25b023b2,0x67df11008d26b02,0x12a53df2122420e1,0x32240e23322717df,0xbb7b7b0051f22322,0xb20200e1a112b3df,0xf9b117b4b7b4b2e7,0x180e175959bb487d,0x1a6bd3df6563bbb5,0x7df1334e1a16b010,0x12331332d17df1c1,0xb3df49b9b112c2df,0x36df100b3e11b113,0x1b19b4fa5df12027,0x9b19b4b1b1b9b11b,0xb1b711b1b1479b11,0xd1b3e41441711771,0x4111b18d1401410b,0x13817df11b0e1411,0x30332e17df11b133,0xe211e29b1151f120,0x184b220e9bfa5df3,0xf0f29b22266df29b,0x23b23b72277220e7,0x6b02420dd3df2cb2,0x12a53df20e1218d2,0x2151f0e2332917df,0x64df9d5df32f32f,0x537dfa4b3df690df,0xa2df8bf5df015dfa,0x8b32f8b2e32faa81,0x32f32f7b32f7b32f,0xf6a7df690df587df,0x910d10d690df690d,0xb42fbb6464551e14,0xf19167df915542fb,0x67df1b0d0d94472d,0x3111b472df467df3,0xf2b1b1e27df10e1b,0xd32f87b832f32f3a,0x8690dfbb8844df80,0x12d2df8185b3df3c,0x5df2b08e37df802b,0x2bb6f11116df2b11,0xf7b32fbb7bad7b0d,0xf2b17b7b17b32f42,0xb4b2b32ffb4b7b32,0x42fbb2b32f1132f2,0xf1690dfbb0d687df,0x314827df92b10d32,0x4df2b1c27df12b11,0xbb63c02b1bbbb19a,0x2b55f1155f2b62b0,0x319267df9927df11,0xfd27df1192b572df,0x1572df1667df567d,0xdfa21f3af2bf43df,0x6d0df6d0dfa7b6d0,0xe4a164df55ad5dfa,0xdf50a144146b3df1,0xdf11a215dfa05047,0xd0df556d0df5c465,0x144146d0df1e47b6,0x6d0df54b56d0df5c,0x87df447b117b4b7b,0xe144111e47a7df47,0x4b4df511176df0d2,0x4111e400e4041441,0x867df11943194114,0x131b27df827df141,0xdf61e93e8b21f53,0x7df1b4f5df11e62d,0xf105df13d2df1bc5,0xf01b247df1b09f5d,0x11216df415df315d,0xb11e68b61e9565df,0x1b0e8b18b1b8b1b8,0x118b8b4b8b8b1b4b,0x12e912e913e98b8b,0x161b61b619119113,0x96110e601b61b066,0xf1b67df13f6df10e,0xf927df353df1672d,0x9ba21f1b3131b27d,0xb21b106df1baa557,0x9b9b5571ba125df1,0xb356df1b9b9b1b1b,0x8a7df558b1b8b1b1,0x4df1b51b50e1b0e5,0x641b41b451b1b559,0xdf1bf13df1e1b61b,0x592df1b801b1b772,0xb1337df437df1b1b,0x5df7b7b1bd92df11,0x207b3dfbb364dfbd,0x2e7b1170df0e1a20,0x56df17b17b4b7b4b,0xfbb887df8b18b11c,0x90e1ab11bbbb9a7d,0xb05b04c4df151191,0x11ab1616114141a5,0x37df1334e1c67df,0xf11b321321137df1,0xa55a65598b8b115a,0x8b4b558b6559a11a,0x91199aa7df698b11,0x11412e6190e190e1,0x5f53df1e141e1916,0x3141413313c27df1,0x9b9b1121f11b3313,0xb1b18b3df4464df7,0x815df1b1bcf5df11,0xb76a5df11a665df1,0x1b1b9b11b1b19b49,0x7df478b119b19b4b,0x119192e11b1144ba,0x412e41441ac4df15,0xb0e141e11b161411,0x191913313d27df11,0x9ba1121f11b33133,0x57a11aa1b1baa557,0xb119b4b1b1b9b9b5,0xe11b1155ca7df558,0x1451b1b5ac4df150,0x53df1e11b1616114,0x11b1331e27df11bf,0xdf2a2cd0dfa1121f,0x564df52cd5df7cd0,0xb29b3dfa2de0df52,0x125df715df221b20,0x9bcd0df575572828,0xb1b1b0b5cd0df8c,0x56df456dfcd0df9b,0xdf4b9bcd0df24b25,0x558cd0df9b88bcd0,0xde0df5de0df987df,0x4df551b1b7de0df5,0x1b1b55757694df09,0x6502624de0df050b,0x3df1b858c56fd3df,0xe67df1b0b023dfc1,0x7dfc37df81b1af0b,0x3e92df832b37dfd3,0xb00b4b073f2b92df,0xdf003b00b00b04b0,0x110d57df100ab3,0xe4bec30033003003,0x314b1e104b0e3b01,0xf3b04b2e34b2e34b,0x92e31e13b03ba87d,0x30010107b4df2e3,0x1312e36300330030,0xb61e93e4b0e012e3,0x300e302e31e11e63,0xe63b694b1e9a95df,0xb2e34b2e314b1e11,0x92e3930e19113e94,0xe302e3631e192e3,0xe312e31312e3630,0x3e6df04b4b04b4b0,0x100bb3df003b0ab0,0x3393003300330010,0xb0e3b01e4b3ec300,0xdf34b2e34b31e104,0xdf3b08b34b2e3656,0xdf2e31e13b03bb87,0x101c4df2e393aa4,0x3003343003003001,0xe012e31312e3636,0x7a44df4e6df73e4b,0xf2e31e14cb3df1e4,0xb95df300e303865d,0x31e144b1e474b4b7,0xdf444b2e34b2e34b,0x358f2e31e10e4c87,0x2e31e18c4df2e39,0x12e313634300e343,0xb84b84b4b0e312e3,0x2e31e11e63b61e94,0x95df300e303965df,0x2e31e11e63b61e9d,0x3931e13e94b2e34b,0xe3631e19300e392e,0x12e312e36300e302,0x8ab4b84b84b4b0e3,0x14db3df1e48b44df,0xe303a65df2e31e,0x44b1e41e4b7a5df3,0x4b2e34b2e34b31e1,0x2e31e10e4d87df44,0x2e31e18b4df2e39,0xe312e3134300e3,0x4b4b04b4b00e313,0x101006003b0909,0x1e9ec30033003003,0x2e34b31e100e63b0,0x1e1900e904b2e34b,0x101092e392e393,0x12e3630033003003,0x4b04b4b1e012e313,0xf0040ab05e6df04b,0x110e57df100eb3d,0x3300b65df300330,0x104b0e401e4bec30,0x4b34b2e34b314b1e,0x1404e87df404b2e3,0xca4df2e3c66df31e,0x10109b4df2e393,0x4300334300430033,0xe012e31312e31363,0x1e1461e41e93e4b0,0xf300e303c65df2e3,0xb1e1461e41e9c95d,0x94b2e34b2e34b314,0xe392e3930e19113e,0x300e302e3431e192,0x4b0e312e312e3134,0x23b5252a4b24b24b,0x323321212fb3df3b,0x54b554b3d95df232,0x34b2e31e154b0e3b,0x58b34b33232166df,0x2e31e13b55f87df5,0x302e3531e131c4df,0x24312e3636302324,0x4b0e3263df313323,0x2e44df274b24b24b,0x12120c3df3b23b3b,0xb4b737a5df223232,0x4b31e13b4b1e3b74,0x33232366df34b2e3,0x3b097df3b3b8b34b,0xdf3323292e31e10e,0x2324302e31e1cc4,0x73e4b1e312e36363,0xe151c3df0e3b5755,0x71b5df300e302e31,0x154b0e3b574b554b,0xdf554b2e34b2e31e,0x4df2e31e13b55197,0xe34302e31e138c,0xe0df01e312e36363,0xf0fe0dffe0df04bf,0xdf00400e4df07e6d,0x30410f57df4002c3,0xdf4bfe0dfb65df0,0x410fe0df0e404bfe,0x404b334b1fe0df0e,0x76df1441404297df,0x3401040ab4df332,0xb4b4b13310e3df4,0xb054df0bab4b0b4b,0xdf113b3c3df1e3b0,0xe303315f30e1067,0x13b4b1e3b1e4b330,0xe3d56df34b314b1e,0xb397df3b3b1e34b3,0x5e30e1c67df110e3,0x310e300e304e31e1,0xd6d03303341e314e,0x4df08e6df06d6d06,0x4c3df001d0df01e,0x7df0005df0457df0,0x5df075df0b57df85,0x6d5b5b6d01e6df6,0xf05b497df5b05e6d,0xdf657df666df1d0d,0x7dfd66dfc84df0b2,0x1d0df0ea4df94f95,0x5b05b08d3df5b05b,0xf372dfa57dff47df,0xb88d0df8d0dfdb2d,0x47254df878d0df89,0x80e145c3df3c8b8f,0x6df175df81067df1,0xb5df8011836df023,0xb8f9bb8f47eb9b70,0xb1b8d0df9b48d0df,0x118d0df89b8d0df1,0xb8f49b119b88d0df,0x7df1b7b8f47597df,0x178117294df71be6,0xed3df3d41bb8f471,0xe3dfbb11b8f48114,0xcf11157df057df88,0x7df457df1b05f1ba,0x105f1b011757dfa5,0x62d0df61e93e8b44,0xff1f967dfaf5df1e,0x9fa67df416df515d,0xb1e68b61e9275df0,0xdf267df5e6be97e8,0x4bf9a2df672dfb67,0xdf74bf4bf9b9b4bf,0x4df354df9e6dfdd5,0x3dfcccc070df4776,0xbe67df1bdf5df46c,0x516dfa15df915df1,0x75df375df1c67df1,0xbf78a5df11336df4,0xb070df474bfeb9b4,0x1b1b4bf9b44bfcc9,0xb4bf114bf7b9b4bf,0xf697dfcc49b119b9,0x70df4a1f7da7dfa1,0x476df97ab1170e10,0x43d41b4bc4df7911,0xdfbb11070df4bb11,0x7df467df367df9e3,0x1b692df11667df56,0xb9119b67df91b4af,0x1dfa01df4414af1,0x1dfa01dfd0fd0fa,0xb0d454dfbe6df0da,0x7df0e41e6b5e5df6,0xbbb616df3e45b418,0xd0fadd0f0d975dfb,0x8b0e41e6ba01df6b,0xfbbbbdc3e4a01df4,0x7df4787df491e4d0,0xfbbbb0d5e494947a,0x6b3e46b460e4fa4d,0x7df4460f2e43e6b4,0x5bebad0df5b1e497,0xce6df7ad0dfad0df,0x8d6b6b7e5df5b75b,0xdf5b2e45b745b45b,0x7ebeb7b75df5b387,0x4eb8d6b6bad0df8d,0xdf78b7ad0dfeb477,0xdfebad0df8bebad0,0xf75a7df71e4ebad0,0x797987df7974ef2d,0xb4df7487df7394df,0x7df8d8d48d778d40,0xd66b8d767477df37,0x45b5b76b8d6b8d68,0x7df7972df4597df7,0xbcf097df7087dff7,0xdf0e93e8bfcf7ccf,0xe5df699864df93a7,0x87df55ba47741e68,0x887dfac15dfa5b59,0x998b98b0e9c75dfa,0xb58b8b47741e68b6,0x49945e94994e8b58,0x5b4df0e9aa7df0e9,0xe91e61e41e641e64,0xf7a72df4697df740,0xf197df5687df587d,0xbba2df5892df792d,0xf9d0df5bdb9d0df5,0xbab5bde6df5b9d0d,0xb5b50f5b5bae5df5,0xdf5b5bbb5b387df5,0x95dfd75df5b3b926,0xbab895dfecd75df8,0xb9d0df840dfab6cd,0xbbdcdbbbdb50f5b5,0xf9d0dfdbdb3b3bdb,0xf3b8b3be56dff56d,0xb8b9d0df8bdb9d0d,0xb9a7df887dfab0e3,0xab3b3babbbff2dfa,0xfab93bf87df3b9ab,0x50f5b50f5bbb2c4d,0xf50f5b50f3b3b50f,0xb63b577df677df50,0xf3bbb650f65b50f3,0x4bb453dfbb3b397d,0x53dfbb43b097df3b,0x7df993e8b5b5b3bb,0xfa1e6be5df60e94a,0x75df3b3babba487d,0xdfa5b5f87df55bae,0xb1e68b698b1e9f95,0xb58b50e8b3b3b2e8,0x6e9aa7df996990e8,0x4ce66b4df996b4df,0xdf54bbbb3b3bbb66,0xf0e9063dfbb45197,0x73bf3bfdbdb3bf3b,0x5dfbd7554dfee6df,0x97df74bdbd6b6bce,0xf3b716df205df475,0x85dff75df3b397d,0x3b097df3b5b436df,0xbdb7ba5dfca5df5b,0x4dbbd6b6b3bfbd7e,0x3b3bfdb43bf773bf,0x8b3b3bfdbdb3bf3b,0x7df71e48bdb3bf3b,0x3df7da7dfba7df69,0x7ab3b3b7384df400,0xc4df793b197df3b9,0xdbd6b3b3bbd47749,0x3b63b777df877dfb,0x4977df446bd66bbd,0xf0e4faf60f7faf74,0xf54f54f7b7b54f54,0xdf954dfb97df7d5d,0x144147c3df1e4d15,0xb54f285df11816df,0x441454f1e47b54f7,0xe4e97df447b117b1,0x74df11997df14410,0xc97df11411414413,0xb8b9a0df9a0df141,0xdfe2f9a0df9a0df8,0xa7df4e2fe2f66de5,0xa7dfef5df44d2df5,0x916dfe15df2a2df8,0xf2c485df19f9a7df,0xdf8b48be2f669a0d,0x9a0df8b9a0df49a0,0x8b9a0df8b9a0df8b,0xfe2f4e2f6b6e2f4,0xe96e2f6e2f0e46c,0x72df4da7dfba7df4,0xca7df6a7df653dfb,0x4b8b8bca2df992df,0x6561df61e98b8b4b,0xdf18d2dffa7df11e,0x8b61e9585df33a16,0x94b334b18b4b11e6,0x361661933919913e,0x133163]) b0C b3U b3W rfl (by decide+kernel)
def b16:=b2t++b2u
theorem b6l:LevelN true b0y 8 b16:=LevelN_append b4P b4Q
def b6B:=toC16 b16
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6o:380=b16.length:=by decide+kernel
def b17:=[s1::a2N,aW::a2N,g3::a2N,b0r,a8X,a74,a2W,a7R,b0t,a7S,a8m,a8r,a7M,a8b,a8s,a7Q,a8Y,a7V,a7N,a75,a7O,a7P,a7U,a70,a7L,a2O]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6m:LevelN true b0y 9 b17:=levelStep_fast (nl:=380) (nx:=b6B) (decHints b0G 2619 [0x8b4bdbf083f04f0,0x43df19f90dbf4b8b,0x606040909fa5f0e,0x341e3f0863df1404,0xf04bdbf0c50df94f,0xdf0ebf014f0dbfdb,0x1029f0053f00921,0xf8f63ffbf94f304f,0x4bdbf04bdbf4bdbf,0x334b17b4b10dbf5b,0x921df05ba4f5b04b,0x84f33b6f1f3f24f1,0x9313313b030105b0,0xe93f93dfb33df0e,0x8b0e93633df533df,0xe9343df8b0e9312f,0xc0f40e93ed60e930,0x8f934193963df193,0x1e98b8b4b4b8b8be,0xb5f49f11e6af1df6,0x698b1e939f33c5f1,0x38b4b18b4b11e68b,0x939919913e94b8b3,0x33163361661c6f0e,0x33df443c33df4431,0x932b0df4438b4434,0x430e439443f43df4,0xb0df970df434410e,0xf2b0df4b4b2b0df2,0xff32dff6f1cf2b0d,0x1407f41479f1e489,0x4b2b0dfe5f33d6f4,0x42b0df1e44b2b0df,0x4b334b12b0df0e41,0x41417f410e4f5f44,0x334414410cf33e6f,0xf044069f41434144,0x81f81f8b08b81f81,0xcf47f0053df4cf90,0xe7fb7f4060604093,0x583df6cf16f0f0f,0xf81f0e63dff4fe3f,0x4f0e4f081f81f081,0xf40097f00a21df0c,0xf0c7f04a7f4e7fb7,0xf5b5b81f01e81fd4,0x1e81f41e81f4081,0xcf4a21df05b0af5b,0x4fb5fd7f26f4e9f5,0x62df45b05b04040b,0xe9d33df0e9f9f4c,0x98b0e98b0e9123df,0x3f99c0f41e9ed64e,0x63df0e9683df0e94,0x1df499cf1e93e8bb,0x4e9f572df440e6bf,0x2dff3f672df472df,0x440e68b498b1e937,0x1af60e91e8b41e8b,0xdf46462e41e947e9,0x116f87f172df4772,0x23df106f67ff33df,0xbf18b7b8b11bf7b0,0x52df253df198cf1,0xf1416bb61449157f,0x1bf1bf441970dfcc,0xf182df1bf1bf7b7b,0xf4e72dfc72df482d,0x4b72df60f60fa70d,0x1282df1f9f582df1,0xbff72df082df1bcf,0x7ba70df47b1bf7b1,0xf7b17b7b141bf60f,0x2df60f47b1bf111b,0xfacf1a70df460f98,0x72df11382df1172d,0xccf141bb1141441d,0xded6c0feded69f41,0x353df663b0dfed6e,0x6eded6ed6ed66ed6,0xf3b0df3b0dfeded,0xf63b0df3b0df30f3,0x2dfdcf6d82df492d,0xf392df092df97f69,0x30f6192df53f892d,0x3b0df30f3b0df62c,0x3b0df30f3b0df30f,0x6e82df6792df630f,0x592dff82df6992df,0x990b72df79fa92df,0x5f75f8b08b8b75f0,0xdf0b0fecffa2df7,0xd6c82df060c0f4cc,0xa63df1b2df4040e,0x4b2df36f045af47f,0xafea2dfa5f0783df,0x9075f75f08b75f0f,0x98a2df9ecffa2df,0x82df00780dfcc0df,0xa2df0f7f0780df0d,0xdf4af008fca2df09,0xf6675f098b8b9ba2,0x75f8b75f8b75f075,0x98b2df6008b75f8b,0x7af3b2df90cc0df0,0x1f96b2df93af9cf9,0xaf0b2df606060602,0xdf441c72dff32df6,0x8b441913df441043,0xe4143f44401df441,0x883df1419910e410,0x1df401df153df141,0x401df401df8b8b40,0xe82df1e493affcf9,0xb2df110c2df14414,0x4401df1e498b8b9f,0xc2df498b117b1441,0x5f11949944914493,0x2c2df11411414410,0xdfcc2df36f2af141,0x9c2dff1f0a2df243,0xf1e8b76f76f813df,0xf7d2df4d2df76f76,0x2df471f1e6471fe8,0xb9fc63df0d2df4db,0xf76f0e94dc2df57f,0x2df976f76f8b8b76,0xdf6671f71f921fec,0x1d2dfac2df71ff82,0x2dfbc2df7c2dfb4f,0x98b8b98c2df84f3d,0xb76f8b76f6671f2c,0x8b76f8b76f8b76f8,0x2df971f696d2df69,0x2df4d2df9905f92d,0xf671f671fc6f997d,0x2df671f71f671f71,0x9d72df0cf5d2dffc,0xe98b0e98b0e9b0f9,0xdf0e9c0f41e9ed64,0x9983df0e940e9d63,0xdf2e93e8b143df0e,0x2df1e69e0df698a2,0xffd2dfc4f4e2df1e,0xe2dfebf5e2df2e2d,0xe95e8b1e68b61e90,0x2df3e2df5e69e960,0x1f0f44e72df89f6e,0x4491fc0df4418b44,0xf90e41d93df453df,0xf1e41ed1e41a13d,0xf141a83df141441c,0x7bfc0dffc0dfe33d,0xe2dffc0dffc0df7b,0xfd2df9a2dfde2dfa,0xa7f1e414092df1e4,0xdf9e2df11be2df4,0xdf1e47bfc0df7bfc,0x447b117b14414fc0,0xe2df14410e4fe2df,0x411414417c2df11c,0xa03df28f1418af11,0xb90f8b0e90fc50df,0x2df9ed2df90f90f8,0xff1f1a2df653dfdf,0x6703dfec4ec96f2d,0x2dfc0f4ecec6eced,0x2cff63df003df48e,0xf2df9af48f2df06f,0xdf5f2df3e90f83f9,0xba2df4af903dfef2,0xec192df1eec0e2df,0x2dfd4f103df7f2df,0x3df28f9f2df9af9e,0x1e90ff8f63ffbfa0,0xec7e90fec90f1eec,0xdfaaf0eec803dfec,0x2dffb2df372df203,0xc8c2df39f403dfcf,0x3df503dfff2df7ee,0xf72df082dfe5f60,0xe9012f8b0e9075f9,0x690900e9dd2df8b0,0x48f990c0f49090ed,0xf990b83df9904990,0xf98b8b08b8b0113d,0x2d1df00e909613d,0xae2df0313df0060,0xb01e95f2df0413df,0x900e9005e8b00e68,0x60604e9713df990,0x1cf513df213df606,0x8b44081f40182df,0x953df490ec0df44,0x4044140404040944,0x4140193dfc83df41,0xec0df0f03df013df,0xdf0ec0dfec0df07b,0xdcf00401e2df0d13,0x2df01041404baf40,0x7bec0df7bec0df7f,0xdf0e410ec0df0e40,0x13df407b117b1ec0,0xf11c13df1441404f,0x1e140101040ac2d,0xb08b6d83f0dbf04f,0xdf623df9083f83f8,0x4097e2df36f0d53,0x33df923df4040606,0xf16f0393df473df0,0x9af2f2df418f0f2d,0x3f06d83f0ec9f2df,0x233df723df083f8,0x821df02e2dfca2df,0xf0a23df00392df00,0x33dfeafc23dfbe2d,0x83f9f2df9af04f03,0xf5b5b83f06d83f6d,0x83f6d83f6d83f083,0xb133df5b06d83f6d,0xfb23dfcaf821df05,0x23df38f0c2df472d,0x5b05b0bc2dfc5fd,0xd6fe23dfdaf5b05b,0x53df9913e8b282df,0x461e42e91cb2df98,0xb991aaf11caf1441,0xe41461e42e918b98,0xe910e98b118b18b0,0x1491c0f40e91ed40,0x9cd2df191d83df19,0x414419119919945e,0x3df0e93e8b1e1411,0x6a80df63e951f9c5,0xf26f843dfc13df1e,0xfb6f943df38fce2d,0x63e98b98b0e9cf2d,0x9ed64e97e8b1e68b,0xdfe73df1e9c0f41e,0x1f994c2df41e9593,0xf5e61e9b43df9e97,0x82dfe6fa43df743d,0x6f66f8b8b66f66f3,0xecffa2df9613df96,0xf492df660eb0f2e9,0xff53dfd13dfb0fb0,0x33df723dfde2dfe4,0xdfef2df14f263df2,0xb66f66f98b8b9903,0xf2c8b8b66f66f8b8,0x6f8b66f8b66f66b0,0x2df8b66f8b66f8b6,0xf663df69ecf75ffa,0x63df9b0f6b0f9b0,0xec2df9363df9fcf9,0x2df0e6c0f4b0fb0f,0xf4753df4b0fed6b9,0xdf972df483df163d,0x53dfa53df473fa72,0x9fd5fe83df463dfb,0xb0f6b0ff1f2a2df5,0xdfe53df6b0f6b0f6,0xdc0df482dff6f563,0xdfdc0df7b7bdc0df,0x2dfe53df213dfdc0,0x4592df1e43e2df0b,0x41417cf4373df441,0xc0dfff2df11daf14,0xdf1e47bdc0df7bd,0x41dc0df48b4414dc,0x93df447b117b1441,0x4194d73df4910e47,0xfc2df11743df1441,0x4411441441412e41,0x63df41a70df41441,0xf313df3ef0f41417,0xdf44e2dff7ff53d,0xbaf44692df8d8d85,0xfa23df2e4e7fb7f4,0xef0f103df29f773d,0xf44f0f8d8df0f41,0xef0f8b0ef0f4f0ff,0x893df8d41ef0f8b0,0xdf573df4850df48d,0xf673df9643df4572,0x2df5c2df9d9f483d,0xf49f873df843df6c,0xdc0f850df3e41d2d,0xd4edc92df68d4468,0xdf4e7f81fb7f8d48,0x82df07f4493df973,0xa73df273df173df5,0x6f77fa9f99ff83df,0x3f43f8b8b43f43f0,0xb2df063df713df94,0x2df665a0df497af3,0x3df45cf573df4479,0x83dff73df323df22,0xf2df3f2df47f37f4,0xdf24f083dfb23df4,0x4943f8b8b43f9203,0x443f8b4443f6643f,0x43f43f8b8b43f43f,0x698b43f8b43f8b8b,0x2f9e93dfe2f993df,0x92e4994995a0df4e,0x663e42d2df9183df,0x83df40e964646644,0x3dfacf17f4693df2,0x93df383dfc73dfb7,0xf57fc9f27fc42df0,0xf35f35f4b4b35f35,0xe2df08f263df413d,0xdf50f50fc50df3b5,0xf1c7f773df13b892,0x94f3333dfeafc23d,0x3dfec28fa03df28f,0xdf3b4b35f4b35fa0,0xb4b13b35fdb4bc50,0x4b4b35f3335f4b17,0x8b3443df543df35f,0x3b12f35f8b4b35f3,0xdf3b50fa93df50f,0xdf1672df083df1c5,0x9c43df3d2df33943,0x2df9d2df93e83df3,0x3c50df3b13bbb18d,0xc50df43b3bc50df3,0xdd92df63b4363c0f,0x341bcf13293df31e,0xbf3a82df143f83df,0x8f4b4be8fe8f94fd,0x96b2df363df9e8fe,0x3b992df668e0df3b,0x3d23df1d7f873df1,0x733df833df403df3,0xfc03dfa5f3e83df3,0x9e8f8b4be8f9b03d,0xb4b13be8f66e8f3b,0x8b3e8f4b4b334b17,0x9b93df698b4be8f3,0x9919183df18e0df6,0xd2df4d2df93b43df,0x617d2df71f4d2df7,0xe0df338e0df3b13b,0x1133166436343b68,0x3b82df143093df34,0xf56f4b4b56f56f99,0xf6af563df513df56,0xdfbdbd970df46e2d,0xf493df973df14a92,0xdf3e23df8af1c62d,0xdf603df503df3293,0xf3f83df3933dfa33,0xb56fd03dfe03dfe3,0xdb4b970df44b56f4,0x156f7b4b56f1456f,0x6f4b4b56f3356f4b,0xfbd48b4b56f38b35,0x3df1970df4bdc93d,0x2df1772df693df28,0xdf5d2df33a43df2c,0xd2df93093df39d43,0x43b3341441ad2dfb,0x63b4363c0f970df4,0x43763df41ede92df,0x443ccfa70df1ccf1,0xdf8b8b1b0df1b0df,0xdf663df91b0df1b0,0xded66b13dfed98b2,0xdf0af893dff13dfe,0xa4fa93df133dffe2,0xdfed98b8b9803df,0xf8b1b0df8bed661b,0xdf8b1b0df8b1b0d,0x993df9edc0f68b1b,0xf93c2df1af9e93df,0x6ed6ed6d2df9b93d,0xc93df793df6ed6ed,0x982dff5f]) b0C b6l b6o rfl (by decide+kernel)
def b6C:=toC16 b17
theorem b6p:26=b17.length:=rfl
def b4T:=[a2N]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b4U:LevelN true b0y 10 b4T:=levelStep_fast (nl:=26) (nx:=b6C) (decHints b0G 56 [0x6ffbfb5f14f3e12f,0xf63fededc0fc0fb,0x24f09f53f39f29fc,0xf1e12f19fe3f49f,0x2fc0f12fededc0fc,0xc0fed69fedc0f5e1,0xff8f84fc5f94fc0f,0xedc0f04fa5fd5fa4,0xfedc0fedc0fedc0f,0xebff3f59fc6]) b0C b6m b6p rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c3o:LowN true b0z b0y 11:=lowSearch b0A b4U (by decide+kernel)
def T_raw:=4921379170791520504
def wit:Circuit:=⟨[⟨.and, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool, wit.eval (List.ofFn x)=fOf T_raw x:=witOK_sound wit_legal (by decide+kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13:=⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t):13 ≤ t:=by
  by_contra! hlt; exact tooSmall_two_not (T:=T_raw) (Tp:=b0y) (V:=13) (p0:=4) (p1:=28) (p2:=62) (p3:=63) (by decide+kernel) (by decide+kernel) b0A (by change LowN true b0z b0y 11; exact c3o) h hlt
end PEqualNP.Outside.V_meta_130075__k13

theorem PEqualNP.Outside.V_meta_130075__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4921379170791520504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4921379170791520504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130075__k13.upper, PEqualNP.Outside.V_meta_130075__k13.lower⟩
