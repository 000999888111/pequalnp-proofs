import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127207__k13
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
def b0:=0xff00ff00ff00ff00
def b6:=0xffff0000ffff0000
def c8:=0xcccccccccccccccc
def c9:=0xf0f0f0f0f0f0f0f0
def d0:=0xffffffff00000000
def d2:=0xaaaaaaaaaaaaaaaa
def d3:=0xaaaaaaaa00000000
def d6:=0xffff00000000
def e2:=0xf0f00000f0f0000
def e3:=0x3333000033330000
def e4:=0xff000000ff0000
def e7:=0xccccffffcccccccc
def e9:=0xffffff00ffffff00
def f1:=0xffffccccffffcccc
def f3:=0xfff0fff0fff0fff0
def g3:=0xffffffffffff0000
def g7:=0xf0f00000f0f00000
def g8:=0xf0f0f0f00000000
def h0:=0xfcfcfcfcfcfcfcfc
def h2:=0x3333330033333300
def h4:=0xffccffccffccffcc
def i0:=0xff00ff00000000
def i1:=0x3333333300000000
def i2:=0x55550000ffff0000
def i3:=0xffff000000000000
def i4:=0x3030303030303030
def i5:=0xcfcfcccccfcfcccc
def i6:=0xf000f000f000f0
def i7:=0xfffff0f0fffff0f0
def i8:=0xf0f00000f0f0
def i9:=0xf0f0f0f000000000
def j2:=0xffffffffcccccccc
def j3:=0xff00ffff00000000
def j8:=0xff00ffffff00ff00
def j9:=0xf0f0ffff00000000
def k1:=0xfcfc0000fcfc0000
def k4:=0xcfcf0000cfcf0000
def k6:=0xeeeeeeeecccccccc
def k7:=0xf0f0fffff0f0f0f0
def l0:=0xfafafafaf0f0f0f0
def l1:=0xffff0000
def l2:=0xf0f0f000f0f0f00
def l3:=0xcccc0000cccccccc
def l4:=0xccccffff00000000
def l5:=0xffffaaaaffff0000
def l6:=0xff00cc00ff00cc
def l7:=0xaa0aaa0aaa0aaa0a
def l8:=0xf0f0c0c0f0f0c0c
def l9:=0x5555000055550000
def n8:=0xff55ff00ffffff00
def n9:=0xcfcfcfcfcccccccc
def o2:=0xf0f0f0f0f0f0000
def o4:=0xeeeeeeeeeeeeeeee
def o6:=0xa0a0a0a00000000
def o7:=0xfcfcccccfcfccccc
def p3:=0xffff0f0fffff0000
def p4:=0xf0f00000ffff0000
def p9:=0xff00ff00ffffff00
def q2:=0xffaaffaaff00ff00
def q4:=0xff00ff00cc00cc
def q7:=0xccffccccccffcccc
def r0:=0xff000000ff00
def r2:=0xaaaaaaaa88888888
def r4:=0xcccccc00cccccc00
def s0:=0xff000000ff000000
def s1:=0xcccc0000cccc
def s2:=0xf0fffff00000000
def s3:=0xaaaaaaaa0000aaaa
def s4:=0xcc00cc00cc00cc
def s5:=0x303000003030000
def s6:=0x5555ffffffff0000
def s7:=0xf0f0a0a0f0f0000
def s8:=0xcc00cc00cc00cc00
def s9:=0xcccc0000cccc0000
def t2:=0xf000f000f000f00
def t3:=0x3300330033003300
def t4:=0x4444444444444444
def t6:=0xaaaa0a0aaaaa0a0a
def t8:=0xff0fff00ff0fff00
def t9:=0xe0e0e0e0e0e0e0e
def u4:=0x5550555055505550
def u5:=0x50505050f0f0f0f0
def u6:=0xf0f00000f0f0f0f0
def u7:=0xf0fff0f0f0fff0f0
def u8:=0xff0fff0fff00ff00
def v2:=0x33000000330000
def w0:=0x3330333033303330
def w1:=0xf0f0f000f0f0f000
def w2:=0xff00000000
def w3:=0xffffffffff00ff00
def w4:=0xffffcccccccccccc
def w5:=0xaaaaaaaaaa00aa00
def w6:=0xaaaaaaaaaaaa0000
def w7:=0xf3f0f3f0f3f0f3f0
def w8:=0x333300000000
def w9:=0xaaaa000000000000
def x8:=0xaaeeaaeeaaeeaaee
def x9:=0xff00fff0ff00fff0
def y0:=0xaa00aa00000000
def y1:=0xee00ee00cc00cc
def y2:=0xf0f0000ffff0000
def y5:=0xfff00000fff00000
def y6:=0xf0f0c0c0f0f0c0c0
def y7:=0xff0fff0f00000000
def y8:=0xfff0fff0ff00ff00
def y9:=0xccccccffcccccccc
def z0:=0xff00f000ff00f0
def z2:=0xfafa0000f0f00000
def z4:=0xffaaffaaffaaffaa
def z5:=0xfff0fff000000000
def z6:=0xffff0000cccc
def aA:=0xc0c0c0c0c0c0c0c
def aB:=0xf0fffff0f0f0000
def aC:=0xaa0aaa0a00000000
def aD:=0xaa0aaa0aaa00aa00
def aE:=0xfafaf0f0f0f0f0f0
def aF:=0xfcfcfcfccccccccc
def aG:=0xff33ff00ff33ff00
def aH:=0xffffff00ff00ff00
def aI:=0xfff0ff00fff0ff00
def aJ:=0xffffffff00ff0000
def aK:=0x2222222200000000
def aL:=0xa0a0a0a000000000
def aM:=0xffffff0000000000
def aN:=0xfcfc0000fcfc
def aO:=0x5500550055005500
def aP:=0xa0a0a0a0a0a0a0a0
def aQ:=0xccccccccffffcccc
def aR:=0xddddccccffffcccc
def aS:=0xff0f0000ff0f0000
def aT:=0xffffcccc00000000
def aU:=0xffffffccffffffcc
def aV:=0xfc00fc00fc00fc
def aW:=0x3030000030300000
def aX:=0x3333000000000000
def aY:=0x33ff000033ff0000
def aZ:=0x55f555f500000000
def bA:=0xdddd0000ffff0000
def bB:=0xffffcc00ffffcc00
def bC:=0xffffffff33330000
def bD:=0xfffffffff0f0f0f0
def bE:=0xf0000000f0000
def bF:=0xf0ff0f00f0ff0f0
def bG:=0x3333333333330000
def bH:=0xaa00ff000000ff00
def bI:=0xaaaa0a0aaaaa0000
def bJ:=0xaafaaafa00f000f0
def bK:=0xf000f0f0f000f0f0
def bL:=0xf0f0fffff0f00000
def bM:=0xfcfcfffffcfcfcfc
def bN:=0xfffff0f0ffff0000
def bO:=0xfff00000fff0
def bP:=0xff000000000000
def bQ:=0xff30ff30ff30ff30
def bR:=0xffffffff0f0f0000
def bS:=0xf0f00000000
def bT:=0xffffffff0000
def bU:=0xf000f00000000
def bV:=0xaa00aa00aa00aa
def bW:=0xaaaafafa0000f0f0
def bX:=0xc0c0c0c0c0c0c0c0
def bY:=0xccfcccfcccfcccfc
def bZ:=0xf0f0a0a0f0f00000
def cA:=0xf0f0f0fff0f0f0f0
def cB:=0xfcfc0000ffff0000
def cC:=0xfcfcffffcccccccc
def cD:=0xff00ff00ff0000
def cE:=0x3333303033333030
def cF:=0xccccfcfcccccfcfc
def cG:=0xccffccffcccccccc
def cH:=0xcfcfcfcfcfcfcccc
def cI:=0xffff3333ffff0000
def cJ:=0xfffff0f000000000
def cK:=0xf0f0f0f0
def cL:=0x33003300000000
def cM:=0xf0f000000000000
def cN:=0xf0f0f0f0f0f00000
def cO:=0xfafa0a0af0f00000
def cP:=0xffcc0000ffcc0000
def cQ:=0xfffcfffcfffcfffc
def cR:=0xffff0f0f00000000
def cS:=0xffffaaaaffffaaaa
def cT:=0xffffcccc
def cU:=0xaaaa00000000
def cV:=0xffcc0000ffcc
def cW:=0xffff0000ff00
def cX:=0x303030003030300
def cY:=0xf0f0f00ffffff00
def cZ:=0xfff0f0f00ff0000
def dA:=0x3030ffff30303030
def dB:=0x3232323230303030
def dC:=0xcccccfcfcccccccc
def dD:=0xf5f5f0f0fffff0f0
def dE:=0xfcfcccccffffcccc
def dF:=0xfcfcfcfc00000000
def dG:=0xff00fff0ff00ff00
def dH:=0xffccffffcccccccc
def dI:=0xffccffffffccffcc
def dJ:=0xffcfffcfcccccccc
def dK:=0xfffff0f0f0f0f0f0
def dL:=0xffffff00
def dM:=0x3030000030303030
def dN:=0x3030333330303030
def dO:=0x3333333333003300
def dP:=0x5050f0f0f0f0f0f0
def dQ:=0x5f5f0000ffff0000
def dR:=0xaaaaaaaaa0a0a0a0
def dS:=0xcfcfcfcf00000000
def dT:=0xcfcfffffcccccccc
def dU:=0xf0f0c0c0ffffcccc
def dV:=0xf0f0f000ffffff00
def dW:=0xf0f0f0f0fffff0f0
def dX:=0xf3f3f0f0f3f3f0f0
def dY:=0xffccffff00000000
def dZ:=0xfffffcfcfffffcfc
def eA:=0xfffffff0fffffff0
def eB:=0xfffff00000000
def eC:=0xcccccc00cccccc
def eD:=0x303030300000000
def eE:=0x5050f0f0f0f0000
def eF:=0xf0f0f0f0f000f00
def eG:=0x3030ffff00000000
def eH:=0x33cc33cc33cc33cc
def eI:=0x5555f5f500000000
def eJ:=0x8888888888888888
def eK:=0xaaaa000aaaaa000a
def eL:=0xaaaaaaaa0a0a0a0a
def eM:=0xcccc0000ffff0000
def eN:=0xcfcf0000cccc0000
def eO:=0xcfcfcf00cfcfcf00
def eP:=0xf5f5f5f5ffff0000
def eQ:=0xfcfc0000fcfcfcfc
def eR:=0xfcfcfc00fcfcfc00
def eS:=0xff00ff33ff00ff00
def eT:=0xffccffffff00ff00
def eU:=0xffff00ffffff0000
def eV:=0xffff0303ffff0000
def eW:=0xffff3030ffff3030
def eX:=0xcfcf0000cccc
def eY:=0xf0f000000000
def eZ:=0xcf00cf00cc00cc
def fA:=0xff000f00ff0000
def fB:=0x303ffff00000000
def fC:=0xf000f0f0f000f00
def fD:=0xf0f0f0f03030000
def fE:=0xf0f0f0f0c0c0c0c
def fF:=0x3030000033330000
def fG:=0x3333333330303030
def fH:=0x5555aaaaffff0000
def fI:=0xaa00ff00aa00ff00
def fJ:=0xaaaa0a0a00000000
def fK:=0xaaaaeeeeaaaaeeee
def fL:=0xaaaaffaaaaaaffaa
def fM:=0xcc0ccc0ccc0ccc0c
def fN:=0xcccceeeecccccccc
def fO:=0xcfcfcccc00000000
def fP:=0xf0f0f0ff00000000
def fQ:=0xf0f0f3f3f0f0f0f0
def fR:=0xf0f0f5f500000000
def fS:=0xfcfcffff00000000
def fT:=0xff00ff0fff00ff00
def fU:=0xffddff00ffffff00
def fV:=0xffff0000cccc0000
def fW:=0xffffffffffffcccc
def fX:=0xaaaa0000aaaa
def fY:=0xf0000ffff0000
def fZ:=0xee00ee00ee00ee
def gA:=0xf0ffff00f000f0
def gB:=0xa0a0a0a0a0a0a0a
def gC:=0xf0a0f0a0f000f00
def gD:=0xf0f0f0c0f0f0f0c
def gE:=0xf0f0f0f0f0f0c0c
def gF:=0xf0f0f0f0f0f0f00
def gG:=0x1111000033330000
def gH:=0x2222222222222222
def gI:=0x3030300030303000
def gJ:=0x3030333300000000
def gK:=0x3300333333003300
def gL:=0x5050f0f0f0f00000
def gM:=0x55554444ffffcccc
def gN:=0xa0a0f0f00000f0f0
def gO:=0xcc00cccccc00cccc
def gP:=0xcc00ff00cc00ff00
def gQ:=0xccc0ccc0ccc0ccc0
def gR:=0xcccc00cccccc00cc
def gS:=0xccccff00ccccff00
def gT:=0xcfcfcfcccfcfcfcc
def gU:=0xee00ee00cc00cc00
def gV:=0xee00ee00ee00ee00
def gW:=0xeeeecccccccccccc
def gX:=0xf5f50000ffff0000
def gY:=0xfafaaaaaf0f00000
def gZ:=0xff000000ffff0000
def hA:=0xff0aff0aff00ff00
def hB:=0xff33ff33ff00ff00
def hC:=0xff550000ffff0000
def hD:=0xfff00000fff0fff0
def hE:=0xfff0ccc0fff0ccc0
def hF:=0xffff00f0ffff00f0
def hG:=0xffffcfcfffffcccc
def hH:=0xffffffffffffff00
def hI:=0xf0000000f0
def hJ:=0x303000003030
def hK:=0xffff0000f0f0
def hL:=0xc000c000c000c0
def hM:=0xcf00cc00cf00cc
def hN:=0xf0000000f00000
def hO:=0xf00000ffff0000
def hP:=0xf000ff00f000f0
def hQ:=0xf0ffff00000000
def hR:=0xff00ff00f000f0
def hS:=0xff00ff00ff00cc
def hT:=0x3030000ffff0000
def hU:=0x303ffff03030000
def hV:=0xe0e0e0e0c0c0c0c
def hW:=0xf0f0fff00000000
def hX:=0x2020202020202020
def hY:=0x30300000ffff0000
def hZ:=0x3300ff003300ff00
def iA:=0x3322332233003300
def iB:=0x3333030333330000
def iC:=0x3333333033333330
def iD:=0x5555444455554444
def iE:=0x55555500ffffff00
def iF:=0x5f5f5f5fffff0000
def iG:=0xaaaa0a0aaaaaaaaa
def iH:=0xaaaaaa0aaaaaaa0a
def iI:=0xbabababa30303030
def iJ:=0xbb00bb00bb00bb00
def iK:=0xbbaabbaabbaabbaa
def iL:=0xc0ccc0ccc0ccc0cc
def iM:=0xccccc0c0ccccc0c0
def iN:=0xccccffccccccffcc
def iO:=0xcdcdcccccfcfcccc
def iP:=0xcececececccccccc
def iQ:=0xcfcccfcccfcccfcc
def iR:=0xcfcfcccccccccccc
def iS:=0xeaeeeaeeeaeeeaee
def iT:=0xececececcccccccc
def iU:=0xeeaaeeaaeeaaeeaa
def iV:=0xeeee0000cccc0000
def iW:=0xf0f0000000000000
def iX:=0xf0f0f3f300000000
def iY:=0xf0f0fafaf0f0f0f0
def iZ:=0xf0f0ffffc0c0cccc
def jA:=0xf0fcf0fcf0fcf0fc
def jB:=0xf0fff0f000ff0000
def jC:=0xf0fff0fcf0fff0fc
def jD:=0xf0fff0fff0f0f0f0
def jE:=0xf2f2f2f2f0f0f0f0
def jF:=0xfbf0fbf0fbf0fbf0
def jG:=0xfc00fcfcfc00fcfc
def jH:=0xfcf0fcf0fcf0fcf0
def jI:=0xfcfcf0f0fcfcf0f0
def jJ:=0xfcfcfffff0f0f0f0
def jK:=0xff00cc00ff00cc00
def jL:=0xff00ff00fff0fff0
def jM:=0xff00ff30ff00ff30
def jN:=0xff00ff3300000000
def jO:=0xff00ffccff00ffcc
def jP:=0xff00ffffcc00cccc
def jQ:=0xff0fff0fff0fff00
def jR:=0xff11ff00ff33ff00
def jS:=0xffc0ffc0ffc0ffc0
def jT:=0xffccccccffcccccc
def jU:=0xffccff00ffccff00
def jV:=0xfff0ff00ffffff00
def jW:=0xfff0ffff00000000
def jX:=0xfff0fffff0f0f0f0
def jY:=0xfff0ffffff00ff00
def jZ:=0xfffc0000fffc0000
def kA:=0xffff00000f0f0000
def kB:=0xffff0000fffff0f0
def kC:=0xffff00ccffff00cc
def kD:=0xffffff00cccccc00
def kE:=0xcfcfcccc
def kF:=0xfafa0000f0f0
def kG:=0xf000f000c000c
def kH:=0xff00cc00cc00cc
def kI:=0xff00cf00ff00cc
def kJ:=0xff00fc00ff00fc
def kK:=0x303000033330000
def kL:=0x50500000f0f0000
def kM:=0xf030f000f030f00
def kN:=0xf0f0c0cffffcccc
def kO:=0xf0f0f0000000000
def kP:=0x30300000f0f0f0f0
def kQ:=0x3033303030333030
def kR:=0x3300333300000000
def kS:=0x3303330033033300
def kT:=0x3322332233223322
def kU:=0x3330330033303300
def kV:=0x3333333333333300
def kW:=0x3f3f0f0f33330000
def kX:=0x50fa50faf0f0f0f0
def kY:=0x54545454fcfcfcfc
def kZ:=0x5500000055000000
def lA:=0x5555550055555500
def lB:=0x5f005f005f005f00
def lC:=0x8888cccc8888cccc
def lD:=0xa0a0ffff00000000
def lE:=0xa0aaa0aaa0a0a0a0
def lF:=0xaaaa00aaaaaa0000
def lG:=0xaaaa00aaaaaa00aa
def lH:=0xaaaaaaaa000000aa
def lI:=0xaaaaaaaaaaaaaa00
def lJ:=0xafaf00000f0f0000
def lK:=0xafafa0a00f0f0000
def lL:=0xafafaaaa0f0f0000
def lM:=0xbbbbaaaabbbbaaaa
def lN:=0xccccfcfccccccccc
def lO:=0xcceecceecccccccc
def lP:=0xccff0000ccff0000
def lQ:=0xcfcfccccffffcccc
def lR:=0xcfcfcececfcfcccc
def lS:=0xcfcfcf00cccccc00
def lT:=0xcfcfffff00000000
def lU:=0xdcdcdcdcfcfcfcfc
def lV:=0xf0f0f0f0f0f0c0c0
def lW:=0xf0f0f0f0fffffff0
def lX:=0xf0f0fffff000ff00
def lY:=0xf0faf0faf0f0f0f0
def lZ:=0xf3f3f3f3f0f0f0f0
def mA:=0xfafafafaf8f8f8f8
def mB:=0xfcfcccccfcfcfcfc
def mC:=0xfefef0f0fcfcf0f0
def mD:=0xfefefefefcfcfcfc
def mE:=0xff005500ff005500
def mF:=0xff00ff00ff33ff00
def mG:=0xff00ff0f00000000
def mH:=0xff00ffaaff00ff00
def mI:=0xff00ffffff00ffcc
def mJ:=0xff0fff00ffffff00
def mK:=0xff0fff0fcc0ccc0c
def mL:=0xff0fffff00000000
def mM:=0xff0fffffff00ff00
def mN:=0xff22ff22ff00ff00
def mO:=0xff330000ff330000
def mP:=0xff44ff44ff44ff44
def mQ:=0xff55ff00ff55ff00
def mR:=0xffa0ffa0ff00ff00
def mS:=0xffaa0000ff000000
def mT:=0xffaaaaaaffaaaaaa
def mU:=0xffaaff00ff00ff00
def mV:=0xffccff00ffffff00
def mW:=0xffcfccccffcfcccc
def mX:=0xffcfff00ffcfff00
def mY:=0xffcfffccffcfffcc
def mZ:=0xffcfffcfffccffcc
def nA:=0xfff00000ffff0000
def nB:=0xfff0ff00fff0fff0
def nC:=0xfff0fff0ccc0ccc0
def nD:=0xfff0fff0fffffff0
def nE:=0xfff0fffffff0fff0
def nF:=0xfffcfffccccccccc
def nG:=0xffff2222ffff0000
def nH:=0xffffcfcfffff0000
def nI:=0xfffffcfcffff0000
def nJ:=0xffffff0fffff0000
def nK:=0xfffffff0ffff0000
def nL:=0xffffffffcfcf0000
def nM:=0x33cc000033cc
def nN:=0xeeee0000eeee
def nO:=0xf0f0f0f0f0f0
def nP:=0xfffff000f0000
def nQ:=0x55000000550000
def nR:=0x55000000ff0000
def nS:=0xaaaaaa00aaaaaa
def nT:=0xcc00ff00cc00cc
def nU:=0xee00ff00cc00cc
def nV:=0xf0000000ff0000
def nW:=0xf00000f0f0f0f0
def nX:=0xf000f000000000
def nY:=0xf000f000c000c0
def nZ:=0xf000ff00000000
def oA:=0xf0f0f000f0f0f0
def oB:=0xfa00fa00f000f0
def oC:=0xfe00fe00fc00fc
def oD:=0xff000000cc0000
def oE:=0xff000f00000000
def oF:=0xff00aa00ff0000
def oG:=0xff00aa00ff00aa
def oH:=0xff00cc00000000
def oI:=0xffff0000ffff00
def oJ:=0x303030033333300
def oK:=0x303333300000000
def oL:=0x5050a0a0f0f0000
def oM:=0x505ffff0f0f0000
def oN:=0xa0affff00000000
def oO:=0xf0f0c0c0c0c0c0c
def oP:=0xf0f0f000f000f00
def oQ:=0xf0f0f0f000f0000
def oR:=0xf0f0f0f03030300
def oS:=0xf0f0ff00f0f0ff0
def oT:=0xf0f3c3c0f0f3c3c
def oU:=0xf0f3f3f00000000
def oV:=0xf0fffff0c0ccccc
def oW:=0xf0fffff0f00ff00
def oX:=0xfff00f00fff00f0
def oY:=0xfff0f0f00000000
def oZ:=0x11ff000011ff0000
def pA:=0x2200ff000000ff00
def pB:=0x2222000000000000
def pC:=0x2222323200003030
def pD:=0x2222aaaa0000aaaa
def pE:=0x2222ffff00000000
def pF:=0x2a2a0a0a2a2a0a0a
def pG:=0x3030300033333300
def pH:=0x3033303330303030
def pI:=0x30f030f030f030f0
def pJ:=0x30ff303030ff3030
def pK:=0x3232303030303030
def pL:=0x3300333033003330
def pM:=0x3303330300000000
def pN:=0x3303330333003300
def pO:=0x3330000033300000
def pP:=0x3330333033003300
def pQ:=0x3332333233303330
def pR:=0x3333330000000000
def pS:=0x3333330033003300
def pT:=0x3333330333333300
def pU:=0x3333333300330000
def pV:=0x3333333303030000
def pW:=0x333f0000333f0000
def pX:=0x33cc000033cc0000
def pY:=0x5050505050505050
def pZ:=0x5050505070707070
def qA:=0x55505550fff0fff0
def qB:=0x5555000077770000
def qC:=0x55555050fffff0f0
def qD:=0x5555555500000000
def qE:=0x55555555ffff0000
def qF:=0x5555fff500000000
def qG:=0x5f0a5f0aff00ff00
def qH:=0x5f5f00005f5f0000
def qI:=0x5f5f0a0affff0000
def qJ:=0x7070707070707070
def qK:=0x75753030ffff3030
def qL:=0xaa00aa00aa00aa00
def qM:=0xaa0aaa0aaa0aaa00
def qN:=0xaa0aaa0aaa2aaa2a
def qO:=0xaa0aaa0aaaaaaaaa
def qP:=0xaa0aaaaaaa0aaaaa
def qQ:=0xaa22aa22aa22aa22
def qR:=0xaaaa0000aaaa0000
def qS:=0xaaaa8a8aaaaa8a8a
def qT:=0xaaaaaaaa00002222
def qU:=0xaaaaaaaa00aa0000
def qV:=0xaaaaaaaa0a0a0000
def qW:=0xaaaaaaaa22220000
def qX:=0xaaaaaaaa8888aaaa
def qY:=0xaaaaaaaaaa00aaaa
def qZ:=0xaaaaaaaaaaaa8888
def rA:=0xaaaaf0f00000f0f0
def rB:=0xaaaafffa0000fff0
def rC:=0xaaaeaaaeaaaeaaae
def rD:=0xaafaaafa88f888f8
def rE:=0xaaffaaaa00ff0000
def rF:=0xaaffaaaaaaffaaaa
def rG:=0xc0c0ccccc0c0cccc
def rH:=0xc0c0f0f0c0c0f0f0
def rI:=0xc0f0c0f0c0f0c0f0
def rJ:=0xcc88cc88cc88cc88
def rK:=0xccc0fff0ccc0fff0
def rL:=0xcccccc00cccccccc
def rM:=0xccccccccfcfcfcfc
def rN:=0xccccccff00000000
def rO:=0xcccfcccccccfcccc
def rP:=0xcccfcccfcccccccc
def rQ:=0xccffcccccccccccc
def rR:=0xcdcd0000cfcf0000
def rS:=0xcfcf8a8acfcf0000
def rT:=0xcfcfcfcfcfcf0000
def rU:=0xcfcfffff03030000
def rV:=0xcfcfffffcfcf0000
def rW:=0xcfcfffffcfcfcccc
def rX:=0xd0d0f0f0f0f0f0f0
def rY:=0xddddccccddddcccc
def rZ:=0xeeee0000cccccccc
def sA:=0xeeee0000eeee0000
def sB:=0xeeeeaaaaeeeeaaaa
def sC:=0xeeeeffffcccccccc
def sD:=0xf0f00000f0f03030
def sE:=0xf0f00000f3f30000
def sF:=0xf0f000f0f0f000f0
def sG:=0xf0f00f0f00000000
def sH:=0xf0f00f0ff0f0f0f0
def sI:=0xf0f0c0c0f0f0f0f0
def sJ:=0xf0f0f000f0f0f0f0
def sK:=0xf0f0f0c0f0f0f0c0
def sL:=0xf0f0f0f0f0f0f000
def sM:=0xf0f0f0f0fffffcfc
def sN:=0xf0f0fcfcf0f0fcfc
def sO:=0xf0f0fff0f0f0fff0
def sP:=0xf0f0fffff0f0fcfc
def sQ:=0xf0f0ffffffff0000
def sR:=0xf1f0f1f0f1f0f1f0
def sS:=0xf2f2f0f0f0f0f0f0
def sT:=0xf8f8f8f8f8f8f8f8
def sU:=0xfafa0000f0f0f0f0
def sV:=0xfc00fc00fc00fc00
def sW:=0xfcccfcfcfcccfcfc
def sX:=0xfcfc0000cccc0000
def sY:=0xfcfcfcccfcfcfccc
def sZ:=0xfcfcffff30300000
def tA:=0xfcfcfffff0f00000
def tB:=0xfcfcfffffcfc0000
def tC:=0xfcfcfffffcfccccc
def tD:=0xfcfffcfcfcfffcfc
def tE:=0xff003300ff003300
def tF:=0xff00aa00ff00aa00
def tG:=0xff00ffaaff00ffaa
def tH:=0xff00fff000000000
def tI:=0xff00ffff00ff0000
def tJ:=0xff00fffff000f0f0
def tK:=0xff00ffffff00fff0
def tL:=0xff03ff00ff03ff00
def tM:=0xff03ff0300000000
def tN:=0xff03ff03ff00ff00
def tO:=0xff05ff00ff0fff00
def tP:=0xff0fcc0cff0fcc0c
def tQ:=0xff0fff0000000000
def tR:=0xff0fff00ff00ff00
def tS:=0xff0fff0cff0fff0c
def tT:=0xff0fff0fff0cff0c
def tU:=0xff0ffff0ff0ffff0
def tV:=0xff300000ff300000
def tW:=0xff50ff50fff0fff0
def tX:=0xff55ff00ff77ff00
def tY:=0xff55ff55ffff0000
def tZ:=0xffaa0000ffaa0000
def uA:=0xffaaffaaff88ff88
def uB:=0xffc0fff0ffc0fff0
def uC:=0xffccffccffffffcc
def uD:=0xffcfffcfff00ff00
def uE:=0xffeeffeeffccffcc
def uF:=0xfff00000ff000000
def uG:=0xfff0f0f0fff0f0f0
def uH:=0xfff0fff00000fff0
def uI:=0xfff0fff0fff00000
def uJ:=0xfff0fffff0f00000
def uK:=0xfff0fffffff00000
def uL:=0xfffafffafff0fff0
def uM:=0xfffcccccfffccccc
def uN:=0xffff0000cccccccc
def uO:=0xffff0000f0f00000
def uP:=0xffff0000ff000000
def uQ:=0xffff000f00000000
def uR:=0xffff000fffff0000
def uS:=0xffff0033ffff0000
def uT:=0xffff00aaffff0000
def uU:=0xffff030300000000
def uV:=0xffff0a0affff0000
def uW:=0xffff0f0fffff0c0c
def uX:=0xffff3300ffff3300
def uY:=0xffffa0a0ffff0000
def uZ:=0xffffccc0ffffccc0
def vA:=0xffffcccc0f0f0c0c
def vB:=0xffffcccccfcfcccc
def vC:=0xffffccccfffffcfc
def vD:=0xffffee00ffffee00
def vE:=0xfffffcfcffffcccc
def vF:=0xffffff0fffffff00
def vG:=0xffffffffcfcfcccc
def vH:=0xfffffffff0f00000
def vI:=0xfffffffffcfc0000
def vJ:=0xfffffffffff00000
def vK:=[b6,d0]
def vL:=[b0,b6]
def vM:=[e9,d0]
def vN:=[f1,d0]
def vO:=[b6,g3]
def vP:=[c9,b0]
def vQ:=[b0,d0]
def vR:=[i7,d0]
def vS:=[d0,g3]
def vT:=[f3,b6]
def vU:=[b6,j2]
def vV:=[p3,d0]
def vW:=[j3,b6]
def vX:=[d0,j2]
def vY:=[c9,b6]
def vZ:=[h4,b6]
def wA:=[b6,e9]
def wB:=[c8,c9]
def wC:=[l5,d0]
def wD:=[b0,g3]
def wE:=[w4,d0]
def wF:=[b0,l5]
def wG:=[j8,b6]
def wH:=[aH,d0]
def wI:=[z4,b6]
def wJ:=[d0,w3]
def wK:=[aU,d0]
def wL:=[b6,f1]
def wM:=[q2,b6]
def wN:=[i3,b6]
def wO:=[b6,i7]
def wP:=[bN,d0]
def wQ:=[d0,bD]
def wR:=[b6,w3]
def wS:=[cI,d0]
def wT:=[b0,bB]
def wU:=[b0,e9]
def wV:=[n8,b6]
def wW:=[d0,aJ]
def wX:=[aT,d0]
def wY:=[aM,d0]
def wZ:=[c8,b0]
def xA:=[b6,bC]
def xB:=[dK,d0]
def xC:=[b0,cP]
def xD:=[s0,b0]
def xE:=[c8,b6]
def xF:=[c9,n8]
def xG:=[b6,bR]
def xH:=[b6,aJ]
def xI:=[dZ,d0]
def xJ:=[cJ,d0]
def xK:=[eA,d0]
def xL:=[b0,f1]
def xM:=[b6,cS]
def xN:=[eV,d0]
def xO:=[i3,d0]
def xP:=[cR,d0]
def xQ:=[b6,l5]
def xR:=[eU,d0]
def xS:=[eW,d0]
def xT:=b0::vK
def xU:=c9::vL
def xV:=b6::vM
def xW:=b6::vN
def xX:=f3::vK
def xY:=b0::vO
def xZ:=i3::vK
def yA:=h4::vK
def yB:=c8::vP
def yC:=c8::vL
def yD:=b6::vR
def yE:=c9::vK
def yF:=c9::vQ
def yG:=b6::vS
def yH:=b0::vT
def yI:=b0::vW
def yJ:=b6::vX
def yK:=b0::vN
def yL:=b0::vU
def yM:=j8::vK
def yN:=b0::vM
def yO:=h0::vL
def yP:=b0::vZ
def yQ:=j9::vL
def yR:=c8::vY
def yS:=u8::vK
def yT:=p9::vK
def yU:=b6::vV
def yV:=n8::vK
def yW:=q2::vK
def yX:=b6::wE
def yY:=y8::vK
def yZ:=b6::wC
def zA:=w7::vL
def zB:=b0::wG
def zC:=t8::vK
def zD:=d2::wB
def zE:=j3::vK
def zF:=b6::wH
def zG:=b0::wA
def zH:=z5::vK
def zI:=x9::vK
def zJ:=aG::vK
def zK:=f1::vM
def zL:=b0::wI
def zM:=s0::vL
def zN:=b0::wM
def zO:=b0::vV
def zP:=c9::wF
def zQ:=b6::wJ
def zR:=b6::wK
def zS:=b0::wL
def zT:=aI::vK
def zU:=b0::wO
def zV:=l0::vL
def zW:=b0::wR
def zX:=b0::vS
def zY:=c9::wD
def zZ:=k7::vL
def A0:=y7::vK
def A1:=y5::vK
def A2:=b0::wN
def A3:=b6::wX
def A4:=b6::wY
def A5:=c9::wU
def A6:=b0::xA
def A7:=bQ::vK
def A8:=b6::xB
def A9:=c9::xC
def B0:=c9::wV
def B1:=b6::wW
def B2:=b6::wQ
def B3:=b6::xJ
def B4:=c9::xD
def B5:=c9::wT
def B6:=d3::wZ
def B7:=bL::vL
def B8:=c9::vM
def B9:=dJ::vK
def C0:=aS::vK
def C1:=b0::xG
def C2:=b0::xH
def C3:=dH::vK
def C4:=b6::wS
def C5:=b6::wP
def C6:=dI::vK
def C7:=dG::vK
def C8:=b6::xP
def C9:=b6::xK
def D0:=d2::vL
def D1:=c9::vT
def D2:=b0::xM
def D3:=c9::xL
def D4:=b0::xN
def D5:=f3::vO
def D6:=b0::xO
def D7:=b6::xI
def D8:=o4::vP
def D9:=c9::wA
def E0:=bX::vL
def E1:=k1::wD
def E2:=c8::vQ
def E3:=c8::vK
def E4:=eP::vL
def E5:=cB::vQ
def E6:=q2::vO
def E7:=e7::vP
def E8:=[b0,f3,d0]
def E9:=[b6,d0,bR]
def F0:=b0::xQ
def F1:=fT::vK
def F3:=eS::vK
def F4:=cQ::vK
def F5:=b6::xR
def F6:=d2::vP
def F7:=jF::vL
def F8:=o4::vL
def F9:=[b0,b6,kC]
def G0:=[c9,b0,i7]
def G1:=[c8,s0,b6]
def G2:=c8::xF
def G4:=k6::vY
def G5:=k1::vQ
def G6:=fR::vL
def G7:=[b0,y7,b6]
def G8:=b0::wP
def G9:=[b0,f1,g3]
def H0:=y7::vO
def H1:=j8::vU
def H2:=hD::vK
def H3:=jQ::vK
def H4:=jV::vK
def H5:=eT::vK
def H6:=hB::vK
def H7:=dY::vK
def H8:=[b6,d0,bC]
def H9:=[b6,hF,d0]
def I0:=i3::vO
def I1:=c9::xT
def I2:=c8::xU
def I3:=c8::xT
def I4:=b0::xW
def I5:=b0::xV
def I6:=b0::xX
def I7:=h0::xT
def I8:=b0::yA
def I9:=c9::xY
def J0:=b0::xZ
def J1:=b0::yD
def J2:=c8::yE
def J3:=d2::yB
def J4:=g7::xT
def J5:=k7::xT
def J6:=c9::xV
def J7:=b0::yG
def J8:=l0::xT
def J9:=o7::xT
def K0:=b0::yM
def K1:=c9::yI
def K2:=c9::yK
def K3:=d2::yC
def K4:=b0::yJ
def K5:=c9::yN
def K6:=o4::xU
def K7:=c9::yL
def K8:=c9::yP
def K9:=e7::xU
def L0:=c9::yQ
def L1:=k1::xT
def L2:=i9::xT
def L3:=i5::xT
def L4:=b0::yS
def L5:=c9::yH
def L6:=c8::yF
def L7:=b0::yU
def L8:=d3::yB
def L9:=c9::yV
def M0:=b0::yW
def M1:=l4::xU
def M2:=b0::yX
def M3:=c9::yO
def M4:=c9::zB
def M5:=c9::yT
def M6:=b0::zE
def M7:=b0::yZ
def M8:=d3::yC
def M9:=j9::xT
def N0:=c8::zA
def N1:=b0::zI
def N2:=c9::zN
def N5:=b0::zH
def N6:=b0::zQ
def N7:=c9::zL
def N8:=b0::yY
def N9:=b0::zC
def O0:=u7::xT
def O1:=b0::zJ
def O2:=b0::zR
def O3:=d2::yR
def O4:=c9::zG
def O5:=l3::xU
def O6:=aF::xT
def O7:=b0::zF
def O8:=b0::zK
def O9:=c9::zM
def P0:=c9::zS
def P1:=bM::xT
def P2:=h4::xV
def P3:=d2::xU
def P4:=b0::A4
def P5:=c8::yH
def P6:=c9::zV
def P7:=aE::xT
def P8:=c8::zP
def P9:=c9::zZ
def Q0:=cC::xT
def Q1:=cA::xT
def Q2:=b0::A1
def Q3:=b0::A0
def Q4:=b0::A3
def Q5:=i5::xU
def Q6:=k6::xU
def Q7:=c9::zO
def Q8:=d2::xT
def Q9:=b0::zT
def R0:=b0::B1
def R1:=f3::xW
def R2:=c8::B4
def R3:=c9::zU
def R4:=c8::yO
def R5:=c8::xY
def R6:=k4::yF
def R7:=k4::xT
def R8:=c8::zY
def R9:=g7::xU
def S0:=c9::A6
def S1:=j8::xX
def S2:=dE::xT
def S3:=b0::C6
def S4:=b0::yT
def S5:=c9::A2
def S6:=b0::B2
def S7:=b0::A8
def S8:=b0::B3
def S9:=b0::C9
def T0:=c8::A9
def T1:=c8::D1
def T2:=c8::A5
def T3:=c8::D3
def T4:=d3::yR
def T5:=cH::xT
def T6:=c9::B7
def T7:=z2::xT
def T8:=cN::xT
def T9:=b0::D5
def U0:=b0::A7
def U1:=c9::C2
def U2:=b0::C3
def U3:=c9::zW
def U4:=c9::C1
def U5:=b0::C4
def U6:=b0::C5
def U7:=b0::C0
def U8:=b0::C8
def U9:=b0::D7
def V0:=dX::xT
def V1:=f3::xZ
def V2:=c8::B5
def V3:=c9::D2
def V4:=l9::yC
def V5:=c8::B0
def V6:=e7::xT
def V7:=c9::E5
def V8:=b0::E6
def V9:=h0::xY
def W0:=p4::yF
def W1:=u6::xU
def W2:=e7::yF
def W3:=c9::D4
def W4:=eQ::xT
def W5:=b0::B9
def W6:=dF::xT
def W7:=c9::D6
def W8:=bL::xT
def W9:=b0::F1
def X0:=b0::F3
def X1:=b0::F4
def X2:=h4::yD
def X3:=c9::zX
def X4:=b0::F5
def X5:=f3::yG
def X6:=iQ::xU
def X7:=c9::F9
def X8:=c8::G0
def X9:=c8::D9
def Y0:=bX::yC
def Y1:=c8::E1
def Y2:=s6::B6
def Y3:=d3::G2
def Y4:=d3::xU
def Y5:=n9::yF
def Y6:=cO::xT
def Y7:=c9::yA
def Y8:=d2::E2
def Y9:=l0::xY
def Z0:=c8::B8
def Z1:=k6::yE
def Z2:=b0::E9
def Z3:=b0::H0
def Z4:=eR::xT
def Z5:=dD::xT
def Z6:=b0::H1
def Z7:=dW::xT
def Z8:=b0::H2
def Z9:=b0::H3
def a0a:=fQ::xT
def a0b:=b0::H5
def a0c:=b0::H6
def a0d:=b0::H7
def a0e:=b0::H8
def a0f:=f3::yJ
def a0g:=b0::H9
def a0h:=c8::D8
def a0i:=c8::zM
def a0j:=q7::xU
def a0k:=c8::F7
def a0m:=s9::xU
def a0n:=[c8,c9,b0,f3]
def a0o:=[c8,c9,b0,h4]
def a0p:=[c9,b0,y5,b6]
def a0q:=s9::yB
def a0r:=[c8,c9,b0,cS]
def a0t:=c9::jA::vL
def a0u:=[c9,b0,mO,b6]
def a0v:=c8::c9::vZ
def a0w:=fM::yC
def a0x:=[c8,c9,j9,b6]
def a0y:=c8::yI
def a0z:=d3::E7
def a0A:=k1::zX
def a0B:=h4::yY
def a0C:=g7::zY
def a0D:=d2::E3
def a0E:=bZ::xT
def a0F:=c9::G9
def a0G:=c9::b0::vR
def a0H:=c8::xX
def a0I:=c9::G5
def a0J:=b0::nC::vK
def a0K:=p9::xX
def a0L:=p9::nD::vK
def a0M:=c9::yM
def a0N:=w1::xT
def a0O:=gY::xT
def a0P:=b0::mG::vK
def a0Q:=j9::yL
def a0R:=iZ::xT
def a0S:=b0::j3::vU
def a0T:=b0::jP::vK
def a0U:=b0::hE::vK
def a0V:=b0::nF::vK
def a0W:=fP::xT
def a0X:=[b0,b6,i7,g3]
def a0Y:=iY::xT
def a0Z:=b0::hA::vK
def a00:=jG::xT
def a01:=cB::xT
def a02:=b0::nA::vK
def a03:=c9::C7
def a04:=b0::C7
def a05:=jJ::xT
def a06:=b0::mI::vK
def a07:=c9::G8
def a08:=t8::yA
def a09:=c9::zJ
def a1a:=c9::zF
def a1b:=c9::zC
def a1c:=c9::zK
def a1d:=[b0,b6,d0,fW]
def a1e:=b0::b6::xS
def a1f:=b0::mY::vK
def a1g:=b0::jY::vK
def a1h:=[b0,b6,d0,hH]
def a1i:=b0::mZ::vK
def a1j:=b0::H4
def a1k:=[b0,b6,hG,d0]
def a1l:=[b0,b6,nI,d0]
def a1m:=c8::I1
def a1n:=d2::I2
def a1o:=c9::I4
def a1p:=c9::I5
def a1q:=d3::I2
def a1r:=e7::I1
def a1s:=d2::I3
def a1t:=d2::I1
def a1u:=g7::I1
def a1v:=c9::J0
def a1w:=c9::I8
def a1x:=c8::I9
def a1y:=c9::I6
def a1z:=i5::I1
def a1A:=c8::I7
def a1B:=c9::I7
def a1C:=c8::J4
def a1D:=c9::J1
def a1E:=c9::K0
def a1F:=d3::I3
def a1G:=c8::K1
def a1H:=c9::K4
def a1I:=c9::J7
def a1J:=n9::I1
def a1K:=c8::J6
def a1L:=c9::J5
def a1M:=c8::L5
def a1N:=c8::L3
def a1O:=d2::J2
def a1P:=q7::I1
def a1Q:=c9::M0
def a1R:=c9::M2
def a1S:=c8::M1
def a1T:=c8::K2
def a1U:=c8::L0
def a1V:=c9::J8
def a1W:=i9::I1
def a1X:=c8::K8
def a1Y:=c9::J9
def a1Z:=c8::K6
def a10:=c8::M3
def a11:=c8::L9
def a12:=k6::I1
def a13:=d3::I1
def a14:=d2::L6
def a15:=c8::I6
def a16:=c9::M6
def a17:=d3::K9
def a18:=c8::K7
def a19:=c8::L2
def a2a:=c8::M5
def a2b:=p4::I1
def a2c:=c9::M7
def a2d:=c8::N7
def a2e:=c9::L7
def a2f:=u6::I1
def a2g:=c9::O1
def a2h:=c9::O2
def a2i:=t9::K3
def a2j:=u4::I2
def a2k:=l3::I1
def a2l:=c8::K5
def a2m:=k4::I1
def a2n:=c9::O6
def a2o:=c9::O8
def a2p:=d2::N0
def a2q:=c8::O4
def a2r:=x8::I2
def a2s:=c8::L1
def a2t:=y9::I1
def a2u:=l4::I1
def a2v:=w1::I1
def a2w:=c9::L1
def a2x:=c9::L4
def a2y:=c9::P2
def a2z:=c9::N6
def a2A:=c9::O7
def a2B:=s8::I2
def a2C:=c8::P0
def a2D:=d3::J2
def a2E:=c8::J1
def a2F:=c9::M9
def a2G:=g7::I6
def a2H:=c8::O9
def a2I:=c8::N2
def a2J:=e7::M4
def a2K:=c8::I4
def a2L:=c9::Q1
def a2M:=c9::Q2
def a2N:=c9::N9
def a2O:=c9::Q4
def a2P:=c9::P4
def a2Q:=l9::I2
def a2R:=d3::O5
def a2S:=c8::J9
def a2T:=c8::J8
def a2U:=c8::M4
def a2V:=h2::Q8
def a2W:=r4::I1
def a2X:=aQ::I1
def a2Y:=bY::I1
def a2Z:=c9::Q0
def a20:=c9::O0
def a21:=s9::I2
def a22:=c8::R3
def a23:=l7::I3
def a24:=c8::R7
def a25:=i2::L8
def a26:=d3::R8
def a27:=r2::I2
def a28:=c8::P9
def a29:=c9::P1
def a3a:=y6::I1
def a3b:=i9::I7
def a3c:=c8::J5
def a3d:=c9::R0
def a3e:=c9::S3
def a3f:=c9::N1
def a3g:=c9::Q9
def a3h:=c9::S6
def a3i:=b0::R1
def a3j:=c8::P7
def a3k:=d3::L6
def a3l:=d3::P8
def a3m:=c8::S0
def a3n:=aR::I1
def a3o:=c8::Q7
def a3p:=t6::I3
def a3q:=c8::I8
def a3r:=c9::U2
def a3s:=cG::I1
def a3t:=p4::K5
def a3u:=dV::I1
def a3v:=c9::U5
def a3w:=h0::J0
def a3x:=c9::S2
def a3y:=c9::U7
def a3z:=c9::N8
def a3A:=c9::S4
def a3B:=b0::V1
def a3C:=d2::T0
def a3D:=d2::R2
def a3E:=c8::V3
def a3F:=s6::L8
def a3G:=d3::V5
def a3H:=c8::P6
def a3I:=d3::R4
def a3J:=c8::W0
def a3K:=d3::R5
def a3L:=c8::W3
def a3M:=dC::I1
def a3N:=c8::N1
def a3O:=c8::M9
def a3P:=c8::U1
def a3Q:=dT::I1
def a3R:=dU::I1
def a3S:=c9::W5
def a3T:=dS::I1
def a3U:=c9::W6
def a3V:=c8::L7
def a3W:=c9::W8
def a3X:=c9::X0
def a3Y:=c9::U0
def a3Z:=c9::X1
def a30:=h0::I6
def a31:=b0::X2
def a32:=c9::Q3
def a33:=c9::U9
def a34:=c8::I5
def a35:=b0::X5
def a36:=h0::I5
def a37:=aP::K3
def a38:=d2::Q5
def a39:=fK::I2
def a4a:=c8::X7
def a4b:=i2::I3
def a4c:=d3::P5
def a4d:=e7::R6
def a4e:=c8::V9
def a4f:=c8::T5
def a4g:=c8::Q6
def a4h:=c8::T6
def a4i:=c8::R9
def a4j:=d2::W2
def a4k:=d2::K9
def a4l:=d2::V6
def a4m:=c8::T8
def a4n:=d2::K7
def a4o:=c8::N8
def a4p:=eO::I1
def a4q:=bI::I3
def a4r:=c8::N5
def a4s:=c9::V8
def a4t:=fN::I1
def a4u:=c8::U3
def a4v:=i5::I6
def a4w:=c9::Z6
def a4x:=i5::L2
def a4y:=g7::L4
def a4z:=c9::W4
def a4A:=c9::Z8
def a4B:=bK::I1
def a4C:=c9::a0a
def a4D:=c9::a0b
def a4E:=c9::a0c
def a4F:=c8::X3
def a4G:=c8::S5
def a4H:=c9::N5
def a4I:=c9::a0d
def a4J:=c9::a0e
def a4K:=cF::I1
def a4L:=c9::U8
def a4M:=h0::J1
def a4N:=c9::V0
def a4O:=c9::X4
def a4P:=b0::a0f
def a4Q:=c9::S9
def a4R:=d2::K8
def a4S:=d2::K6
def a4T:=t3::O3
def a4U:=e3::J3
def a4V:=d2::P5
def a4W:=d2::T1
def a4X:=d2::a0m
def a4Y:=t4::P3
def a4Z:=fL::I2
def a40:=c8::a0p
def a41:=iK::I2
def a42:=c8::a0t
def a43:=c8::a0u
def a44:=d2::X9
def a45:=d3::Y1
def a46:=aZ::I3
def a47:=d3::T2
def a48:=d2::Y5
def a49:=c8::Y6
def a5a:=bH::J2
def a5b:=d3::T3
def a5c:=e7::I7
def a5d:=e7::P1
def a5e:=i5::I8
def a5f:=c8::a0C
def a5g:=c8::T7
def a5h:=c8::R6
def a5i:=c8::W1
def a5j:=e2::a0D
def a5k:=d2::L3
def a5l:=d2::K2
def a5m:=c8::a0E
def a5n:=c8::a0F
def a5o:=d2::a0H
def a5p:=d2::L2
def a5q:=c8::a0I
def a5r:=k6::I9
def a5s:=aD::I3
def a5t:=e7::I6
def a5u:=c8::a0M
def a5v:=c9::a0O
def a5w:=c9::Y9
def a5x:=c8::O0
def a5y:=c9::a0Q
def a5z:=c9::a0R
def a5A:=c9::a0S
def a5B:=c9::a0T
def a5C:=c9::a0U
def a5D:=c9::a0V
def a5E:=o7::I6
def a5F:=gT::I1
def a5G:=c9::a0W
def a5H:=c9::Z4
def a5I:=c9::a0Y
def a5J:=l0::J1
def a5K:=h0::J7
def a5L:=eN::I1
def a5M:=lQ::I1
def a5N:=c9::a00
def a5O:=c9::a01
def a5P:=c8::V7
def a5Q:=c9::a02
def a5R:=k7::I6
def a5S:=c9::a05
def a5T:=c9::W9
def a5U:=c9::a06
def a5V:=c9::S1
def a5W:=c9::a08
def a5X:=d2::Z0
def a5Y:=d2::J6
def a5Z:=c8::a09
def a50:=c8::a1a
def a51:=c8::a1b
def a52:=c8::a1c
def a53:=c9::a1d
def a54:=c8::U4
def a55:=g7::J1
def a56:=c9::a1e
def a57:=c9::S7
def a58:=c9::U6
def a59:=c9::a1f
def a6a:=c8::L4
def a6b:=c9::a1h
def a6c:=c9::a1i
def a6d:=c9::a1j
def a6e:=c9::a1k
def a6f:=c9::S8
def a6g:=d2::a1m
def a6h:=d3::a1m
def a6i:=c8::a1o
def a6j:=d2::a1r
def a6k:=c8::a1p
def a6l:=h2::a1t
def a6m:=c8::a1u
def a6n:=c8::a1v
def a6o:=d3::a1x
def a6p:=c8::a1y
def a6q:=c8::a1w
def a6r:=c8::a1B
def a6s:=c8::a1D
def a6t:=c8::a1I
def a6u:=c8::a1z
def a6v:=d2::a1C
def a6w:=d2::a1K
def a6x:=d2::a1T
def a6y:=c8::a1J
def a6z:=c8::a1E
def a6A:=i1::a1n
def a6B:=d2::a1A
def a6C:=d2::a1X
def a6D:=d3::a1S
def a6E:=d2::a15
def a6F:=c8::a1Q
def a6G:=c8::a1R
def a6H:=c8::a1Y
def a6I:=c8::a16
def a6J:=c8::a1W
def a6K:=d2::a1M
def a6L:=d3::a11
def a6M:=d2::a18
def a6N:=d2::a2a
def a6O:=i4::a1s
def a6P:=c8::a2b
def a6Q:=c8::a2e
def a6R:=c8::a1P
def a6S:=c8::a1L
def a6T:=d2::a10
def a6U:=d2::a2k
def a6V:=e2::a1s
def a6W:=d2::a2l
def a6X:=d2::a1H
def a6Y:=d2::a1o
def a6Z:=c8::a1r
def a60:=c8::a1V
def a61:=c8::a1H
def a62:=c8::a2u
def a63:=c8::a2c
def a64:=d3::a1G
def a65:=d3::a1r
def a66:=d2::a2t
def a67:=c8::a12
def a68:=d2::a1G
def a69:=e3::a1t
def a7a:=s3::a1m
def a7b:=c8::a2G
def a7c:=d2::a1p
def a7d:=d2::a1Z
def a7e:=d2::a2d
def a7f:=d2::a2B
def a7g:=o2::a1s
def a7h:=d2::a1z
def a7i:=d2::a1N
def a7j:=d2::a1U
def a7k:=d2::a19
def a7l:=w5::a1m
def a7m:=c8::a2x
def a7n:=c8::a2M
def a7o:=c8::a2m
def a7p:=c8::a2w
def a7q:=q4::a1O
def a7r:=w6::a1m
def a7s:=c8::a2F
def a7t:=c8::a2g
def a7u:=c8::a2z
def a7v:=t3::a1n
def a7w:=d2::a2q
def a7x:=l7::a1m
def a7y:=d3::a1C
def a7z:=d3::a1U
def a7A:=h2::a13
def a7B:=t6::a1m
def a7C:=c8::a2N
def a7D:=r2::a1m
def a7E:=c8::a2n
def a7F:=c8::a2O
def a7G:=c8::a2A
def a7H:=c8::a2h
def a7I:=d2::a2H
def a7J:=d2::a1J
def a7K:=bW::a1m
def a7L:=d3::a19
def a7M:=d2::a2W
def a7N:=d2::a1x
def a7O:=c8::a3f
def a7P:=c8::a3g
def a7Q:=d6::a1q
def a7R:=c8::a20
def a7S:=d2::a2K
def a7T:=c8::a2o
def a7U:=t2::a1n
def a7V:=t4::a1n
def a7W:=d2::a2C
def a7X:=d2::a21
def a7Y:=d3::a3j
def a7Z:=bJ::a1m
def a70:=d2::a2S
def a71:=d3::a3m
def a72:=i2::a1m
def a73:=e3::a14
def a74:=d2::a1P
def a75:=c8::a2X
def a76:=c8::a3v
def a77:=c8::a3d
def a78:=e7::a1u
def a79:=e7::a2f
def a8a:=e7::a1L
def a8b:=e7::a29
def a8c:=e7::a1E
def a8d:=e7::a3e
def a8e:=e7::a1y
def a8f:=c8::a2v
def a8g:=c8::a3a
def a8h:=d3::a1A
def a8i:=c8::a3A
def a8j:=c8::a3b
def a8k:=c8::a3y
def a8l:=c8::a3z
def a8m:=c8::a3h
def a8n:=c8::a32
def a8o:=c8::a33
def a8p:=d2::a2E
def a8q:=e3::a1s
def a8r:=d2::a34
def a8s:=r4::a1p
def a8t:=c8::a2P
def a8u:=c8::a2y
def a8v:=aO::a1n
def a8w:=aA::a1n
def a8x:=s4::a1n
def a8y:=d2::a22
def a8z:=d2::a3J
def a8A:=y1::a2D
def a8B:=d3::a2T
def a8C:=d2::a2U
def a8D:=d2::a24
def a8E:=c8::a3n
def a8F:=d3::a1N
def a8G:=d3::a2s
def a8H:=d2::a3L
def a8I:=d2::a3o
def a8J:=d2::a4m
def a8K:=d2::a3N
def a8L:=d2::a3q
def a8M:=d2::a3P
def a8N:=c8::a4s
def a8O:=d2::a4u
def a8P:=d3::a2E
def a8Q:=c8::a3S
def a8R:=c8::a4y
def a8S:=l3::a1L
def a8T:=c8::a3t
def a8U:=c8::a3R
def a8V:=c8::a3u
def a8W:=c8::a3x
def a8X:=c8::a2Z
def a8Y:=c8::a2Y
def a8Z:=c8::a3Y
def a80:=c8::a3Z
def a81:=c8::a30
def a82:=c8::a2f
def a83:=c8::a3X
def a84:=d2::a3c
def a85:=d2::a4F
def a86:=g8::a1s
def a87:=c8::a4H
def a88:=c8::a4I
def a89:=c8::a4J
def a9a:=c8::a4K
def a9b:=c8::a3T
def a9c:=c8::a3U
def a9d:=c8::a4L
def a9e:=c8::a4M
def a9f:=c8::a4N
def a9g:=d2::a3V
def a9h:=g7::a1p
def a9i:=w1::a1p
def a9j:=i9::a1p
def a9k:=r0::a1n
def a9l:=e4::a1n
def a9m:=e3::a1n
def a9n:=l9::a1n
def a9o:=d2::a3E
def a9p:=d3::a2J
def a9q:=i1::a38
def a9r:=l7::a1A
def a9s:=d2::a2J
def a9t:=d3::a5f
def a9u:=d3::a5g
def a9v:=i2::a3k
def a9w:=aB::a1q
def a9x:=s6::a1q
def a9y:=d3::a4h
def a9z:=d2::a28
def a9A:=q4::a5j
def a9B:=aC::a1m
def a9C:=d3::a4e
def a9D:=s7::a1F
def a9E:=d3::a5m
def a9F:=d3::a5n
def a9G:=d2::a3M
def a9H:=bF::a1s
def a9I:=d2::a4o
def a9J:=g8::a2V
def a9K:=h2::a5p
def a9L:=d2::a5t
def a9M:=d3::a1T
def a9N:=i4::a1F
def a9O:=d2::a5u
def a9P:=d2::a3O
def a9Q:=e3::a4n
def a9R:=c8::a5v
def a9S:=c8::a5w
def a9T:=d3::a4t
def a9U:=d2::a2m
def a9V:=i1::a1t
def a9W:=d2::a2X
def a9X:=aD::a1m
def a9Y:=d2::a1y
def a9Z:=d3::a12
def a90:=d2::a1Y
def a91:=d2::a2n
def a92:=c8::a3w
def a93:=l3::a2f
def a94:=c8::a5L
def a95:=c8::a4x
def a96:=c8::a5M
def a97:=c8::a3Q
def a98:=c8::a5N
def a99:=c8::a4z
def b0a:=c8::a5O
def b0b:=c8::a3r
def b0c:=c8::a4A
def b0d:=c8::a5Q
def b0e:=e7::a1B
def b0f:=e7::a1w
def b0g:=i5::a1w
def b0h:=n9::a1w
def b0i:=c8::a4B
def b0j:=d2::a1S
def b0k:=c8::a2L
def b0l:=l8::a1s
def b0m:=c8::a4C
def b0n:=e2::a1F
def b0o:=c8::a3s
def b0p:=d2::a2s
def b0q:=c8::a3W
def b0r:=d2::a4G
def b0s:=e3::a5X
def b0t:=h2::a5Y
def b0u:=d2::a5Z
def b0v:=d3::a1K
def b0w:=d2::a50
def b0x:=eL::a1m
def b0y:=dR::a1m
def b0z:=d2::a51
def b0A:=d2::a52
def b0B:=c8::a55
def b0C:=c8::a56
def b0D:=c8::a57
def b0E:=c8::a58
def b0F:=d3::a15
def b0G:=c8::a4O
def b0H:=d2::a6a
def b0I:=d2::a1R
def b0J:=c9::a3i
def b0K:=c9::a36
def b0L:=c8::a6f
def b0M:=d2::a6i
def b0N:=d2::a6k
def b0O:=e3::a6g
def b0P:=d2::a6n
def b0Q:=d2::a6m
def b0R:=i1::a6g
def b0S:=e2::a6g
def b0T:=d2::a6t
def b0U:=d3::a6i
def b0V:=e4::a6g
def b0W:=d2::a6r
def b0X:=d2::a6p
def b0Y:=d2::a6s
def b0Z:=d2::a6q
def b00:=e3::a6h
def b01:=d2::a6z
def b02:=d3::a6m
def b03:=d2::a6R
def b04:=g8::a6g
def b05:=i2::a6h
def b06:=d2::a6I
def b07:=d2::a6G
def b08:=d2::a6u
def b09:=d2::a6S
def b1a:=i0::a6g
def b1b:=d2::a62
def b1c:=e4::a6x
def b1d:=l6::a6g
def b1e:=l8::a6g
def b1f:=i4::a6g
def b1g:=d2::a6y
def b1h:=d2::a61
def b1i:=d2::a6Z
def b1j:=d2::a6J
def b1k:=d2::a6H
def b1l:=d3::a6q
def b1m:=d3::a60
def b1n:=d2::a6P
def b1o:=e3::a6X
def b1p:=d3::a6n
def b1q:=d3::a63
def b1r:=d2::a7t
def b1s:=d2::a7u
def b1t:=h2::a7c
def b1u:=d3::a6k
def b1v:=d2::a7C
def b1w:=i4::a6h
def b1x:=d3::a6F
def b1y:=d3::a6r
def b1z:=d3::a6p
def b1A:=d2::a7E
def b1B:=d2::a7F
def b1C:=d2::a7s
def b1D:=d2::a6Q
def b1E:=e3::a6W
def b1F:=h2::a6g
def b1G:=d2::a7G
def b1H:=d2::a7H
def b1I:=d6::a6g
def b1J:=l2::a6g
def b1K:=d2::a7b
def b1L:=d2::a7O
def b1M:=d2::a7P
def b1N:=i6::a6g
def b1O:=d3::a67
def b1P:=d2::a8i
def b1Q:=u5::a6h
def b1R:=d2::a7m
def b1S:=d2::a8m
def b1T:=e3::a6Y
def b1U:=d2::a7T
def b1V:=cZ::a6g
def b1W:=d2::a83
def b1X:=w9::a6h
def b1Y:=e2::a86
def b1Z:=e2::a6h
def b10:=g8::a6O
def b11:=g8::a6v
def b12:=g8::a6B
def b13:=d2::a7o
def b14:=d2::a8j
def b15:=d2::a7R
def b16:=d2::a7p
def b17:=d2::a8k
def b18:=d2::a7n
def b19:=d2::a8l
def b2a:=d2::a77
def b2b:=d2::a88
def b2c:=d2::a89
def b2d:=i1::a6h
def b2e:=i1::a7N
def b2f:=bG::a6g
def b2g:=d2::a75
def b2h:=d2::a76
def b2i:=d3::a6J
def b2j:=d3::a6s
def b2k:=d2::a8o
def b2l:=d2::a8s
def b2m:=d2::a8t
def b2n:=d2::a8u
def b2o:=i6::a6j
def b2q:=e4::a6j
def b2r:=e2::a6j
def b2t:=dM::a6j
def b2u:=d2::a8S
def b2v:=d2::a8T
def b2w:=d2::a8U
def b2x:=d2::a8V
def b2y:=d2::a8W
def b2z:=d2::a8X
def b2A:=d2::a78
def b2B:=d2::a79
def b2C:=d2::a8a
def b2D:=d2::a8b
def b2E:=d2::a8c
def b2F:=d2::a8d
def b2G:=d2::a8e
def b2H:=i6::a6B
def b2I:=aV::a6g
def b2J:=e2::a6E
def b2K:=i4::a6E
def b2L:=w0::a6g
def b2M:=d2::a8Y
def b2N:=d2::a8Z
def b2O:=d2::a80
def b2P:=d2::a81
def b2Q:=d2::a8g
def b2R:=d2::a8f
def b2S:=d2::a82
def b2T:=d2::b0k
def b2U:=d2::b0m
def b2V:=e4::a6h
def b2W:=i0::a6V
def b2X:=d2::b0o
def b2Y:=s5::a6g
def b2Z:=e2::a7k
def b20:=y2::a6g
def b21:=aB::a6g
def b22:=d2::b0q
def b23:=d2::a87
def b24:=d2::a8n
def b25:=d2::a9a
def b26:=d2::a9b
def b27:=d2::a9c
def b28:=d2::a9e
def b29:=d2::a9f
def b3a:=e3::a6E
def b3b:=d2::b0G
def b3c:=d6::d3::a28
def b3d:=e4::a8I
def b3e:=cX::a6l
def b3f:=d3::c8::c9::T7
def b3g:=e2::a6x
def b3h:=d2::c8::g7::K5
def b3i:=cL::a6g
def b3j:=y0::a6h
def b3k:=i0::a6A
def b3l:=i0::a6h
def b3m:=i0::a6M
def b3n:=q4::a6g
def b3o:=cD::a6g
def b3p:=e2::a7i
def b3q:=e2::a9P
def b3r:=aK::a6h
def b3s:=bE::a6g
def b3t:=v2::a6g
def b3u:=i6::a6V
def b3v:=d6::b09
def b4F:=3327647950551526958
def b6e:=[0,1,2]
def c2I:L N3:=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem b3N:baseOK b4F b6e c2I=true:=by decide+kernel
def c2K:L SliceD:=[]
theorem b9o:∀ s∈c2K,SliceProp true b6e b4F s:=fun _ h=>by cases h
def c5W:List (Nat×L N3):=[]
def b6E:Tabs:=(c5W.map (mkCut true c2K),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem c4S:TabsP true b6e b4F b6E:=mkTabsP (cutsGood b9o (by decide+kernel)) (by decide+kernel)
def c4Q:=[2,4,8,32]
def c4R:=[1,16,64,128]
def c2H:=toC16 b6E.cuts
def c2J:=toC16 (b6E.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c2L:DagCfg true b6e b4F c2I b6E 0 0 15 4 4 16 4369 65535 c4Q c4R c2H c2J:=mkDagCfg b3N c4S (by decide+kernel)
def c5X:L LN:=[]
def c2M:=[zD]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2N:LevelN true b4F 2 c2M:=levelStep_fast (nl:=0) (nx:=[]) (decHints c5X 0 []) c2L (LevelN_nil true b4F 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b3Q:LowN true b6e b4F 3:=lowSearch b3N c2N (by decide+kernel)
def b4o:=1736164148113840152
def b6f:=[0,1,2]
def c3j:L N3:=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem b4n:baseOK b4o b6f c3j=true:=by decide+kernel
def c3l:L SliceD:=[]
theorem c0B:∀ s∈c3l,SliceProp true b6f b4o s:=fun _ h=>by cases h
def c5Y:List (Nat×L N3):=[]
def b6R:Tabs:=(c5Y.map (mkCut true c3l),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem c5e:TabsP true b6f b4o b6R:=mkTabsP (cutsGood c0B (by decide+kernel)) (by decide+kernel)
def c5c:=[8,16]
def c5d:=[1,2,4,32,64,128]
def c3i:=toC16 b6R.cuts
def c3k:=toC16 (b6R.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b6g:DagCfg true b6f b4o c3j b6R 0 0 63 2 6 64 65 4095 c5c c5d c3i c3k:=mkDagCfg b4n c5e (by decide+kernel)
def b8i:L LN:=[[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14]]
def b6h:=[[gB,pY,c8],[aA,i4,d2],0x2a2a2a2a2a2a2a2a::wB,[0x3232323232323232,d2,c9],[0x4c4c4c4c4c4c4c4c,d2,c9],0x5454545454545454::wB,[eJ,o4,c9],0xa8a8a8a8a8a8a8a8::wB,[d2,0xb0b0b0b0b0b0b0b0,c8],[d2,0xc8c8c8c8c8c8c8c8,c9],[d2,c8,0xd0d0d0d0d0d0d0d0],[d2,c8,0xf2f2f2f2f2f2f2f2],[d2,c8,0xf4f4f4f4f4f4f4f4],[d2,0xecececececececec,c9],[c8,0xeaeaeaeaeaeaeaea,c9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c3n:LevelN true b4o 2 b6h:=levelStep_fast (nl:=0) (nx:=[]) (decHints b8i 0 []) b6g (LevelN_nil true b4o 1) rfl rfl (by decide+kernel)
def c3s:=toC16 b6h
theorem c3q:15=b6h.length:=rfl
def b6i:=[gB::zD,aA::zD,gH::zD,i4::zD,t4::zD,pY::zD,eJ::zD,aP::zD,d2::bX::wB,[d2,c8,o4,c9],[d2,c8,c9,0xfafafafafafafafa],[d2,c8,c9,h0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c3o:LevelN true b4o 3 b6i:=levelStep_fast (nl:=15) (nx:=c3s) (decHints b8i 18 [0x3b52b2081b1a0b10,0x674923]) b6g c3n c3q rfl (by decide+kernel)
def c3t:=toC16 b6i
theorem c3r:12=b6i.length:=rfl
def c3m:=[zD]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c3p:LevelN true b4o 4 c3m:=levelStep_fast (nl:=12) (nx:=c3t) (decHints b8i 12 [0x410b860a75392]) b6g c3o c3r rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4G:LowN true b6f b4o 5:=lowSearch b4n c3p (by decide+kernel)
def b4H:=12442509728149187756
def b6j:=[0,1,2]
def c3T:L N3:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem b3H:baseOK b4H b6j c3T=true:=by decide+kernel
def c3V:L SliceD:=[]
theorem c2w:∀ s∈c3V,SliceProp true b6j b4H s:=fun _ h=>by cases h
def c5Z:List (Nat×L N3):=[]
def b61:Tabs:=(c5Z.map (mkCut true c3V),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem c5A:TabsP true b6j b4H b61:=mkTabsP (cutsGood c2w (by decide+kernel)) (by decide+kernel)
def c5y:=[4,8,32,128]
def c5z:=[1,2,16,64]
def c3S:=toC16 b61.cuts
def c3U:=toC16 (b61.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c3W:DagCfg true b6j b4H c3T b61 0 0 15 4 4 16 4369 65535 c5y c5z c3S c3U:=mkDagCfg b3H c5A (by decide+kernel)
def c50:L LN:=[]
def c3X:=[zD]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c3Y:LevelN true b4H 2 c3X:=levelStep_fast (nl:=0) (nx:=[]) (decHints c50 0 []) c3W (LevelN_nil true b4H 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b3P:LowN true b6j b4H 3:=lowSearch b3H c3Y (by decide+kernel)
def b4J:=12948046500200494
def b6l:=[0,1,2,3]
def c30:L N3:=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b4I:baseOK b4J b6l c30=true:=by decide+kernel
def c32:L SliceD:=[]
theorem c2x:∀ s∈c32,SliceProp true b6l b4J s:=fun _ h=>by cases h
def c51:List (Nat×L N3):=[]
def b62:Tabs:=(c51.map (mkCut true c32),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem c5D:TabsP true b6l b4J b62:=mkTabsP (cutsGood c2x (by decide+kernel)) (by decide+kernel)
def c5B:=[2,4,8,32]
def c5C:=[1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def c3Z:=toC16 b62.cuts
def c31:=toC16 (b62.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c33:DagCfg true b6l b4J c30 b62 0 0 4095 4 12 4096 68736258049 281474976710655 c5B c5C c3Z c31:=mkDagCfg b4I c5D (by decide+kernel)
def c52:L LN:=[]
def c34:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c35:LevelN true b4J 3 c34:=levelStep_fast (nl:=0) (nx:=[]) (decHints c52 0 []) c33 (LevelN_nil true b4J 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6k:LowN true b6l b4J 4:=lowSearch b4I c35 (by decide+kernel)
def b4s:=10004899234850573016
def b5I:=[0,1,2,3]
def c37:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b5H:baseOK b4s b5I c37=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c4c:SliceProp true b5I b4s (3689348814741910323,5,[0,3,2],false):=mkSlice (w:=0) b5H b4n b4G (by decide+kernel)
def b8A:L SliceD:=[(3689348814741910323,5,[0,3,2],false)]
theorem c2y:∀ s∈b8A,SliceProp true b5I b4s s:=fun s h=>by unfold b8A at h;rcases mc.mp h with rfl|h;exact c4c;cases h
def c53:List (Nat×L N3):=[(0,[])]
def b63:Tabs:=(c53.map (mkCut true b8A),[],[[]],[3,4,6,7,9,11,15],[0,1,2,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem c5G:TabsP true b5I b4s b63:=mkTabsP (cutsGood c2y (by decide+kernel)) (by decide+kernel)
def c5E:=[8,16,64,128,512,2048,32768]
def c5F:=[1,2,4,32,256,1024,4096,8192,16384]
def c36:=toC16 b63.cuts
def c38:=toC16 (b63.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c39:DagCfg true b5I b4s c37 b63 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) c5E c5F c36 c38:=mkDagCfg b5H c5G (by decide+kernel)
def c54:L LN:=[[0]]
def c4a:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c4b:LevelN true b4s 5 c4a:=levelStep_fast (nl:=0) (nx:=[]) (decHints c54 2 [0x8fe0]) c39 (LevelN_nil true b4s 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8z:LowN true b5I b4s 6:=lowSearch b5H c4b (by decide+kernel)
def b4L:=10014469530089851642
def b6n:=[0,1,2,3]
def c4e:L N3:=[(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem b4K:baseOK b4L b6n c4e=true:=by decide+kernel
def c4g:L SliceD:=[]
theorem c2z:∀ s∈c4g,SliceProp true b6n b4L s:=fun _ h=>by cases h
def c55:List (Nat×L N3):=[]
def b64:Tabs:=(c55.map (mkCut true c4g),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem c5J:TabsP true b6n b4L b64:=mkTabsP (cutsGood c2z (by decide+kernel)) (by decide+kernel)
def c5H:=[2,8,16,32,64,128,512,2048,32768]
def c5I:=[1,4,256,1024,4096,8192,16384]
def c4d:=toC16 b64.cuts
def c4f:=toC16 (b64.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c4h:DagCfg true b6n b4L c4e b64 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) c5H c5I c4d c4f:=mkDagCfg b4K c5J (by decide+kernel)
def c56:L LN:=[]
def c4i:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c4j:LevelN true b4L 3 c4i:=levelStep_fast (nl:=0) (nx:=[]) (decHints c56 0 []) c4h (LevelN_nil true b4L 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6m:LowN true b6n b4L 4:=lowSearch b4K c4j (by decide+kernel)
def b4M:=16918030148870662856
def b6o:=[0,1,2,3]
def c4l:L N3:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b65:baseOK b4M b6o c4l=true:=by decide+kernel
def c4o:L SliceD:=[]
theorem c2A:∀ s∈c4o,SliceProp true b6o b4M s:=fun _ h=>by cases h
def c57:List (Nat×L N3):=[]
def b66:Tabs:=(c57.map (mkCut true c4o),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem c5M:TabsP true b6o b4M b66:=mkTabsP (cutsGood c2A (by decide+kernel)) (by decide+kernel)
def c5K:=[8,64,128,512,2048,8192,16384,32768]
def c5L:=[1,2,4,16,32,256,1024,4096]
def c4k:=toC16 b66.cuts
def c4m:=toC16 (b66.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c4p:DagCfg true b6o b4M c4l b66 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) c5K c5L c4k c4m:=mkDagCfg b65 c5M (by decide+kernel)
def c58:L LN:=[]
def c4q:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c4r:LevelN true b4M 3 c4q:=levelStep_fast (nl:=0) (nx:=[]) (decHints c58 0 []) c4p (LevelN_nil true b4M 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c4n:LowN true b6o b4M 4:=lowSearch b65 c4r (by decide+kernel)
def b4N:=17220338886723170042
def b6q:=[0,1,2,3]
def c4t:L N3:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem b6p:baseOK b4N b6q c4t=true:=by decide+kernel
def c4v:L SliceD:=[]
theorem c2B:∀ s∈c4v,SliceProp true b6q b4N s:=fun _ h=>by cases h
def c59:List (Nat×L N3):=[]
def b67:Tabs:=(c59.map (mkCut true c4v),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem c5P:TabsP true b6q b4N b67:=mkTabsP (cutsGood c2B (by decide+kernel)) (by decide+kernel)
def c5N:=[2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def c5O:=[1,4,256,4096]
def c4s:=toC16 b67.cuts
def c4u:=toC16 (b67.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c4w:DagCfg true b6q b4N c4t b67 0 0 15 12 4 16 18764998447377 281474976710655 c5N c5O c4s c4u:=mkDagCfg b6p c5P (by decide+kernel)
def c6a:L LN:=[]
def c4x:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c4y:LevelN true b4N 3 c4x:=levelStep_fast (nl:=0) (nx:=[]) (decHints c6a 0 []) c4w (LevelN_nil true b4N 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8B:LowN true b6q b4N 4:=lowSearch b6p c4y (by decide+kernel)
def b4O:=12316407014408104684
def b6r:=[0,1,2,3]
def c4A:L N3:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b68:baseOK b4O b6r c4A=true:=by decide+kernel
def c4D:L SliceD:=[]
theorem c2C:∀ s∈c4D,SliceProp true b6r b4O s:=fun _ h=>by cases h
def c6b:List (Nat×L N3):=[]
def b69:Tabs:=(c6b.map (mkCut true c4D),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem c5S:TabsP true b6r b4O b69:=mkTabsP (cutsGood c2C (by decide+kernel)) (by decide+kernel)
def c5Q:=[4,8,32,64,128,512,2048,8192,32768]
def c5R:=[1,2,16,256,1024,4096,16384]
def c4z:=toC16 b69.cuts
def c4B:=toC16 (b69.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c4E:DagCfg true b6r b4O c4A b69 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) c5Q c5R c4z c4B:=mkDagCfg b68 c5S (by decide+kernel)
def c6c:L LN:=[]
def c4F:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c4G:LevelN true b4O 3 c4F:=levelStep_fast (nl:=0) (nx:=[]) (decHints c6c 0 []) c4E (LevelN_nil true b4O 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c4C:LowN true b6r b4O 4:=lowSearch b68 c4G (by decide+kernel)
def b4t:=12376080620017724352
def b5K:=[0,1,2,3]
def c4I:L N3:=[(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem b5J:baseOK b4t b5K c4I=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c4N:SliceProp true b5K b4t (6148914691236517205,5,[1,2,3],false):=mkSlice (w:=0) b5J b4n b4G (by decide+kernel)
def b8D:L SliceD:=[(6148914691236517205,5,[1,2,3],false)]
theorem c2D:∀ s∈b8D,SliceProp true b5K b4t s:=fun s h=>by unfold b8D at h;rcases mc.mp h with rfl|h;exact c4N;cases h
def c6d:List (Nat×L N3):=[(0,[])]
def b7a:Tabs:=(c6d.map (mkCut true b8D),[],[[]],[6,7,8,9,11,13,15],[0,1,2,3,4,5,10,12,14])
set_option maxHeartbeats 0 in
theorem c5V:TabsP true b5K b4t b7a:=mkTabsP (cutsGood c2D (by decide+kernel)) (by decide+kernel)
def c5T:=[64,128,256,512,2048,8192,32768]
def c5U:=[1,2,4,8,16,32,1024,4096,16384]
def c4H:=toC16 b7a.cuts
def c4J:=toC16 (b7a.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c4K:DagCfg true b5K b4t c4I b7a 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) c5T c5U c4H c4J:=mkDagCfg b5J c5V (by decide+kernel)
def c6e:L LN:=[[0]]
def c4L:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c4M:LevelN true b4t 5 c4L:=levelStep_fast (nl:=0) (nx:=[]) (decHints c6e 2 [0x8fe0]) c4K (LevelN_nil true b4t 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8C:LowN true b5K b4t 6:=lowSearch b5J c4M (by decide+kernel)
def b36:=16928163402653428460
def b4v:=[0,1,2,3]
def b8Z:L N3:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem b32:baseOK b36 b4v b8Z=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9u:SliceProp true b4v b36 (1085102592571150095,3,[0,1,3],false):=mkSlice (w:=0) b32 b3H b3P (by decide+kernel)
def b6F:L SliceD:=[(1085102592571150095,3,[0,1,3],false)]
theorem b78:∀ s∈b6F,SliceProp true b4v b36 s:=fun s h=>by unfold b6F at h;rcases mc.mp h with rfl|h;exact b9u;cases h
def c4T:List (Nat×L N3):=[(0,[])]
def b5P:Tabs:=(c4T.map (mkCut true b6F),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem c2Q:TabsP true b4v b36 b5P:=mkTabsP (cutsGood b78 (by decide+kernel)) (by decide+kernel)
def c2O:=[4,8,32,64,128,512,2048,8192,16384,32768]
def c2P:=[1,2,16,256,1024,4096]
def b9p:=toC16 b5P.cuts
def b9q:=toC16 (b5P.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b9r:DagCfg true b4v b36 b8Z b5P 1 1 63 10 6 64 18300341342965825 1152921504606846975 c2O c2P b9p b9q:=mkDagCfg b32 c2Q (by decide+kernel)
def c4U:L LN:=[[0]]
def b9s:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9t:LevelN true b36 4 b9s:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4U 2 [0]) b9r (LevelN_nil true b36 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4u:LowN true b4v b36 5:=lowSearch b32 b9t (by decide+kernel)
def b37:=550010496986777506
def b4x:=[0,1,2,3]
def b80:L N3:=[(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem b4w:baseOK b37 b4x b80=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9A:SliceProp true b4x b37 (14757395258967641292,5,[0,2,3],false):=mkSlice (w:=2) b4w b4n b4G (by decide+kernel)
def b6H:L SliceD:=[(14757395258967641292,5,[0,2,3],false)]
theorem b79:∀ s∈b6H,SliceProp true b4x b37 s:=fun s h=>by unfold b6H at h;rcases mc.mp h with rfl|h;exact b9A;cases h
def c4V:List (Nat×L N3):=[(0,[])]
def b5Q:Tabs:=(c4V.map (mkCut true b6H),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem c2T:TabsP true b4x b37 b5Q:=mkTabsP (cutsGood b79 (by decide+kernel)) (by decide+kernel)
def c2R:=[2,32,128,256,512,1024]
def c2S:=[1,4,8,16,64,2048,4096,8192,16384,32768]
def b9v:=toC16 b5Q.cuts
def b9w:=toC16 (b5Q.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b9x:DagCfg true b4x b37 b80 b5Q 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 c2R c2S b9v b9w:=mkDagCfg b4w c2T (by decide+kernel)
def c4W:L LN:=[[0]]
def b9y:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9z:LevelN true b37 5 b9y:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4W 2 [0xafe0]) b9x (LevelN_nil true b37 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6G:LowN true b4x b37 6:=lowSearch b4w b9z (by decide+kernel)
def b3Z:=628261734531467448
def b4g:=[0,1,2,3]
def b81:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem b4f:baseOK b3Z b4g b81=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9H:SliceProp true b4g b3Z (12297829382473034410,3,[1,2,3],false):=mkSlice (w:=1) b4f b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b9I:SliceProp true b4g b3Z (71777214294589695,3,[0,2,1],false):=mkSlice (w:=0) b4f b3H b3P (by decide+kernel)
def b6J:L SliceD:=[(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem b8a:∀ s∈b6J,SliceProp true b4g b3Z s:=fun s h=>by unfold b6J at h;rcases mc.mp h with rfl|h;exact b9H;rcases mc.mp h with rfl|h;exact b9I;cases h
def c4X:List (Nat×L N3):=[(0,[]),(1,[])]
def b5R:Tabs:=(c4X.map (mkCut true b6J),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem c2W:TabsP true b4g b3Z b5R:=mkTabsP (cutsGood b8a (by decide+kernel)) (by decide+kernel)
def c2U:=[8,16,32,128,2048]
def c2V:=[1,2,4,64,256,512,1024,4096,8192,16384,32768]
def b9B:=toC16 b5R.cuts
def b9C:=toC16 (b5R.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b6w:DagCfg true b4g b3Z b81 b5R 2 2 2047 5 11 2048 17600780175361 36028797018963967 c2U c2V b9B b9C:=mkDagCfg b4f c2W (by decide+kernel)
def b82:L LN:=[[0,1,2,3]]
def b5l:=[i6::zD,eJ::yB]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9E:LevelN true b3Z 3 b5l:=levelStep_fast (nl:=0) (nx:=[]) (decHints b82 0 []) b6w (LevelN_nil true b3Z 2) rfl rfl (by decide+kernel)
def b9J:=toC16 b5l
theorem b9G:2=b5l.length:=rfl
def b9D:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9F:LevelN true b3Z 4 b9D:=levelStep_fast (nl:=2) (nx:=b9J) (decHints b82 4 [0x2103]) b6w b9E b9G rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6I:LowN true b4g b3Z 5:=lowSearch b4f b9F (by decide+kernel)
def b4h:=12609708415564820222
def b4V:=[0,1,2,3]
def b83:L N3:=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem b5S:baseOK b4h b4V b83=true:=by decide+kernel
def b85:L SliceD:=[]
theorem b8b:∀ s∈b85,SliceProp true b4V b4h s:=fun _ h=>by cases h
def c4Y:List (Nat×L N3):=[]
def b5T:Tabs:=(c4Y.map (mkCut true b85),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem c2Z:TabsP true b4V b4h b5T:=mkTabsP (cutsGood b8b (by decide+kernel)) (by decide+kernel)
def c2X:=[2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def c2Y:=[1,256,4096,16384]
def b9K:=toC16 b5T.cuts
def b9L:=toC16 (b5T.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b9M:DagCfg true b4V b4h b83 b5T 0 0 15 12 4 16 18764998447377 281474976710655 c2X c2Y b9K b9L:=mkDagCfg b5S c2Z (by decide+kernel)
def c4Z:L LN:=[]
def b9N:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9O:LevelN true b4h 3 b9N:=levelStep_fast (nl:=0) (nx:=[]) (decHints c4Z 0 []) b9M (LevelN_nil true b4h 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b84:LowN true b4V b4h 4:=lowSearch b5S b9O (by decide+kernel)
def b38:=3092331279373970154
def b4y:=[0,1,2,3]
def b86:L N3:=[(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem b4W:baseOK b38 b4y b86=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b9U:SliceProp true b4y b38 (14757395258967641292,3,[0,2,3],false):=mkSlice (w:=2) b4W b3N b3Q (by decide+kernel)
def b6K:L SliceD:=[(14757395258967641292,3,[0,2,3],false)]
theorem b8c:∀ s∈b6K,SliceProp true b4y b38 s:=fun s h=>by unfold b6K at h;rcases mc.mp h with rfl|h;exact b9U;cases h
def c40:List (Nat×L N3):=[(0,[])]
def b5U:Tabs:=(c40.map (mkCut true b6K),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem c22:TabsP true b4y b38 b5U:=mkTabsP (cutsGood b8c (by decide+kernel)) (by decide+kernel)
def c20:=[2,8,32,64,128,512,2048,8192]
def c21:=[1,4,16,256,1024,4096,16384,32768]
def b9P:=toC16 b5U.cuts
def b9Q:=toC16 (b5U.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b9R:DagCfg true b4y b38 b86 b5U 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) c20 c21 b9P b9Q:=mkDagCfg b4W c22 (by decide+kernel)
def c41:L LN:=[[0]]
def b9S:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9T:LevelN true b38 3 b9S:=levelStep_fast (nl:=0) (nx:=[]) (decHints c41 1 [0]) b9R (LevelN_nil true b38 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b87:LowN true b4y b38 4:=lowSearch b4W b9T (by decide+kernel)
def b30:=200976200024851146
def b4j:=[0,1,2,3]
def b88:L N3:=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem b4i:baseOK b30 b4j b88=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b91:SliceProp true b4j b30 (12297829382473034410,3,[3,2,1],true):=mkSlice (w:=1) b4i b3H b3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b92:SliceProp true b4j b30 (71777214294589695,3,[1,0,2],false):=mkSlice (w:=0) b4i b3H b3P (by decide+kernel)
def b6M:L SliceD:=[(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem b8d:∀ s∈b6M,SliceProp true b4j b30 s:=fun s h=>by unfold b6M at h;rcases mc.mp h with rfl|h;exact b91;rcases mc.mp h with rfl|h;exact b92;cases h
def c42:List (Nat×L N3):=[(0,[]),(1,[])]
def b5V:Tabs:=(c42.map (mkCut true b6M),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem c25:TabsP true b4j b30 b5V:=mkTabsP (cutsGood b8d (by decide+kernel)) (by decide+kernel)
def c23:=[2,8,64,128,512]
def c24:=[1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def b9V:=toC16 b5V.cuts
def b9W:=toC16 (b5V.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b6x:DagCfg true b4j b30 b88 b5V 2 2 2047 5 11 2048 17600780175361 36028797018963967 c23 c24 b9V b9W:=mkDagCfg b4i c25 (by decide+kernel)
def b89:L LN:=[[0,1,2,3]]
def b5m:=[s4::zD,gB::yB]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9Y:LevelN true b30 3 b5m:=levelStep_fast (nl:=0) (nx:=[]) (decHints b89 0 []) b6x (LevelN_nil true b30 2) rfl rfl (by decide+kernel)
def b93:=toC16 b5m
theorem b90:2=b5m.length:=rfl
def b9X:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b9Z:LevelN true b30 4 b9X:=levelStep_fast (nl:=2) (nx:=b93) (decHints b89 4 [0x2130]) b6x b9Y b90 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b6L:LowN true b4j b30 5:=lowSearch b4i b9Z (by decide+kernel)
def b4l:=12172289627275438316
def b4X:=[0,1,2,3]
def b9a:L N3:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem b33:baseOK b4l b4X b9a=true:=by decide+kernel
def b9b:L SliceD:=[]
theorem b8e:∀ s∈b9b,SliceProp true b4X b4l s:=fun _ h=>by cases h
def c43:List (Nat×L N3):=[]
def b5W:Tabs:=(c43.map (mkCut true b9b),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem c28:TabsP true b4X b4l b5W:=mkTabsP (cutsGood b8e (by decide+kernel)) (by decide+kernel)
def c26:=[4,8,32,64,128,2048,8192,32768]
def c27:=[1,2,16,256,512,1024,4096,16384]
def b94:=toC16 b5W.cuts
def b95:=toC16 (b5W.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b96:DagCfg true b4X b4l b9a b5W 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) c26 c27 b94 b95:=mkDagCfg b33 c28 (by decide+kernel)
def c44:L LN:=[]
def b97:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b98:LevelN true b4l 3 b97:=levelStep_fast (nl:=0) (nx:=[]) (decHints c44 0 []) b96 (LevelN_nil true b4l 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b4k:LowN true b4X b4l 4:=lowSearch b33 b98 (by decide+kernel)
def b39:=12465028069888666876
def b4z:=[0,1,2,3]
def b9c:L N3:=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem b4m:baseOK b39 b4z b9c=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c0e:SliceProp true b4z b39 (6148914691236517205,3,[1,2,3],false):=mkSlice (w:=0) b4m b3N b3Q (by decide+kernel)
def b6N:L SliceD:=[(6148914691236517205,3,[1,2,3],false)]
theorem b8f:∀ s∈b6N,SliceProp true b4z b39 s:=fun s h=>by unfold b6N at h;rcases mc.mp h with rfl|h;exact c0e;cases h
def c45:List (Nat×L N3):=[(0,[])]
def b5Y:Tabs:=(c45.map (mkCut true b6N),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem c3b:TabsP true b4z b39 b5Y:=mkTabsP (cutsGood b8f (by decide+kernel)) (by decide+kernel)
def c29:=[4,8,16,32,64,128,1024,2048,8192,32768]
def c3a:=[1,2,256,512,4096,16384]
def b99:=toC16 b5Y.cuts
def c0a:=toC16 (b5Y.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c0b:DagCfg true b4z b39 b9c b5Y 1 1 63 10 6 64 18300341342965825 1152921504606846975 c29 c3a b99 c0a:=mkDagCfg b4m c3b (by decide+kernel)
def c46:L LN:=[[0]]
def c0c:=[J3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0d:LevelN true b39 3 c0c:=levelStep_fast (nl:=0) (nx:=[]) (decHints c46 1 [0]) c0b (LevelN_nil true b39 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b5X:LowN true b4z b39 4:=lowSearch b4m c0d (by decide+kernel)
def b3O:=16928186492397617132
def b3X:=[0,1,2,3,4]
def b9d:L N3:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem b34:baseOK b3O b3X b9d=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c0n:SliceProp true b3X b3O (18446462603027742720,5,[0,1,2,3],false):=mkSlice (w:=16) b34 b32 b4u (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c0o:SliceProp true b3X b3O (6148914691236517205,4,[1,2,3,4],false):=mkSlice (w:=0) b34 b4K b6m (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c0p:SliceProp true b3X b3O (3689348814741910323,4,[0,3,2,4],false):=mkSlice (w:=0) b34 b33 b4k (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c0q:SliceProp true b3X b3O (1085102592571150095,4,[0,1,3,4],false):=mkSlice (w:=0) b34 b4m b5X (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c0r:SliceProp true b3X b3O (361700864190383365,3,[1,3,4],false):=mkSlice (w:=0) b34 b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c0s:SliceProp true b3X b3O (1085086035472220160,3,[0,1,3],false):=mkSlice (w:=16) b34 b3H b3P (by decide+kernel)
def b6P:L SliceD:=[(18446462603027742720,5,[0,1,2,3],false),(6148914691236517205,4,[1,2,3,4],false),(3689348814741910323,4,[0,3,2,4],false),(1085102592571150095,4,[0,1,3,4],false),(361700864190383365,3,[1,3,4],false),(1085086035472220160,3,[0,1,3],false)]
theorem b8g:∀ s∈b6P,SliceProp true b3X b3O s:=fun s h=>by unfold b6P at h;rcases mc.mp h with rfl|h;exact c0n;rcases mc.mp h with rfl|h;exact c0o;rcases mc.mp h with rfl|h;exact c0p;rcases mc.mp h with rfl|h;exact c0q;rcases mc.mp h with rfl|h;exact c0r;rcases mc.mp h with rfl|h;exact c0s;cases h
def c47:List (Nat×L N3):=[(0,[]),(1,[]),(3,[]),(2,[]),(4,[]),(5,[])]
def b5Z:Tabs:=(c47.map (mkCut true b6P),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27,29,30,31],[0,1,4,16,17,20,24,26,28])
set_option maxHeartbeats 0 in
theorem c3e:TabsP true b3X b3O b5Z:=mkTabsP (cutsGood b8g (by decide+kernel)) (by decide+kernel)
def c3c:=[4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def c3d:=[1,2,16,65536,131072,1048576,16777216,67108864,268435456]
def c0f:=toC16 b5Z.cuts
def c0g:=toC16 (b5Z.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b5n:DagCfg true b3X b3O b9d b5Z 6 6 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) c3c c3d c0f c0g:=mkDagCfg b34 c3e (by decide+kernel)
def b6O:L LN:=[[0,1,2,3,4,9,8,11,12,14,5,6,7,10,13,15],[16,17,18,19,20]]
def b5o:=[a2i,0xf0a0f0a0f0a0f0a::K3,[t3,d2,c8,c9,s0],kZ::J3,a2j,l9::a0h,[l9,c8,c9,b0,z4],fI::J3,[d2,c8,c9,s0,h4],[d2,c8,c9,b0,tZ],[d2,c8,c9,b0,mT],a3C,[d2,c8,c9,b0,y5],a2p,d2::X6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0i:LevelN true b3O 4 b5o:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6O 4 [0x404]) b5n (LevelN_nil true b3O 3) rfl rfl (by decide+kernel)
def c0t:=toC16 b5o
theorem c0l:15=b5o.length:=rfl
def b5p:=[a7U,a7v,a8v,l9::J3,a7d,a6T,a3D,a7e,a6C,a6K]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0j:LevelN true b3O 5 b5p:=levelStep_fast (nl:=15) (nx:=c0t) (decHints b6O 39 [0x73b50e05628ba39b,0x6955b0b2718411,0xba2b106b904b1b28,7]) b5n c0i c0l rfl (by decide+kernel)
def c0u:=toC16 b5p
theorem c0m:10=b5p.length:=rfl
def c0h:=[a1n]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0k:LevelN true b3O 6 c0h:=levelStep_fast (nl:=10) (nx:=c0u) (decHints b6O 34 [0xe0613b12141312b1,0xb21e01b393237252,0x1e082e00b24]) b5n c0j c0m rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c48:LowN true b3X b3O 7:=lowSearch b34 c0k (by decide+kernel)
def b4a:=16909588253209455852
def b4A:=[0,1,2,3,4]
def b9e:L N3:=[(0,4,5),(1,0,2),(2,1,5),(3,22,30),(4,1,17)]
set_option maxHeartbeats 0 in
theorem b50:baseOK b4a b4A b9e=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c0A:SliceProp true b4A b4a (18374966859414961920,5,[0,1,2,4],false):=mkSlice (w:=8) b50 b32 b4u (by decide+kernel)
def b6Q:L SliceD:=[(18374966859414961920,5,[0,1,2,4],false)]
theorem b8h:∀ s∈b6Q,SliceProp true b4A b4a s:=fun s h=>by unfold b6Q at h;rcases mc.mp h with rfl|h;exact c0A;cases h
def c49:List (Nat×L N3):=[(0,[])]
def b51:Tabs:=(c49.map (mkCut true b6Q),[],[[]],[2,3,5,6,7,10,11,13,14,15,17,19,21,23,25,27,29,30,31],[0,1,4,8,9,12,16,18,20,22,24,26,28])
set_option maxHeartbeats 0 in
theorem c3h:TabsP true b4A b4a b51:=mkTabsP (cutsGood b8h (by decide+kernel)) (by decide+kernel)
def c3f:=[4,8,32,64,128,1024,2048,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648]
def c3g:=[1,2,16,256,512,4096,65536,262144,1048576,4194304,16777216,67108864,268435456]
def c0v:=toC16 b51.cuts
def c0w:=toC16 (b51.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c0x:DagCfg true b4A b4a b9e b51 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) c3f c3g c0v c0w:=mkDagCfg b50 c3h (by decide+kernel)
def c5b:L LN:=[[0]]
def c0y:=[a1n]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0z:LevelN true b4a 5 c0y:=levelStep_fast (nl:=0) (nx:=[]) (decHints c5b 2 [0x5e0]) c0x (LevelN_nil true b4a 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c5a:LowN true b4A b4a 6:=lowSearch b50 c0z (by decide+kernel)
def b4p:=16928749450941104110
def b4Y:=[0,1,2,3,4]
def b9f:L N3:=[(0,0,1),(1,0,2),(2,26,30),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem b6S:baseOK b4p b4Y b9f=true:=by decide+kernel
def b9g:L SliceD:=[]
theorem b8j:∀ s∈b9g,SliceProp true b4Y b4p s:=fun _ h=>by cases h
def c5f:List (Nat×L N3):=[]
def b52:Tabs:=(c5f.map (mkCut true b9g),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,25,27,29,30,31],[0,4,16,20,24,26,28])
set_option maxHeartbeats 0 in
theorem c3w:TabsP true b4Y b4p b52:=mkTabsP (cutsGood b8j (by decide+kernel)) (by decide+kernel)
def c3u:=[2,4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def c3v:=[1,16,65536,1048576,16777216,67108864,268435456]
def c0C:=toC16 b52.cuts
def c0D:=toC16 (b52.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c0E:DagCfg true b4Y b4p b9f b52 0 0 127 25 7 128 (ofL [72624976668147841,580999813345182728,283691315109952]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) c3u c3v c0C c0D:=mkDagCfg b6S c3w (by decide+kernel)
def c5h:L LN:=[]
def c0F:=[a1n]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0G:LevelN true b4p 4 c0F:=levelStep_fast (nl:=0) (nx:=[]) (decHints c5h 0 []) c0E (LevelN_nil true b4p 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c5g:LowN true b4Y b4p 5:=lowSearch b6S c0G (by decide+kernel)
def b3R:=634186281140426
def b35:=[0,1,2,3,4]
def b9h:L N3:=[(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem b4q:baseOK b3R b35 b9h=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c0R:SliceProp true b35 b3R (71777214294589695,5,[0,1,2,4],false):=mkSlice (w:=0) b4q b4i b6L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c0S:SliceProp true b35 b3R (281470681808895,5,[1,2,0,3],false):=mkSlice (w:=0) b4q b4f b6I (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c0T:SliceProp true b35 b3R (12297829382473034410,4,[3,4,2,1],true):=mkSlice (w:=1) b4q b6p b8B (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c0U:SliceProp true b35 b3R (14757395258967641292,4,[2,0,3,4],false):=mkSlice (w:=2) b4q b4I b6k (by decide+kernel)
def b6T:L SliceD:=[(71777214294589695,5,[0,1,2,4],false),(281470681808895,5,[1,2,0,3],false),(12297829382473034410,4,[3,4,2,1],true),(14757395258967641292,4,[2,0,3,4],false)]
theorem b8k:∀ s∈b6T,SliceProp true b35 b3R s:=fun s h=>by unfold b6T at h;rcases mc.mp h with rfl|h;exact c0R;rcases mc.mp h with rfl|h;exact c0S;rcases mc.mp h with rfl|h;exact c0T;rcases mc.mp h with rfl|h;exact c0U;cases h
def c5i:List (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,1,3)]),(1,[(2,2,3)]),(0,[(2,0,2)]),(1,[(0,0,1)])]
def b54:Tabs:=(c5i.map (mkCut true b6T),[],[[]],[1,3,6,7,14,17],[0,2,4,5,8,9,10,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem c3z:TabsP true b35 b3R b54:=mkTabsP (cutsGood b8k (by decide+kernel)) (by decide+kernel)
def c3x:=[2,8,64,128,16384,131072]
def c3y:=[1,4,16,32,256,512,1024,2048,4096,8192,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def c0H:=toC16 b54.cuts
def c0I:=toC16 (b54.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b4B:DagCfg true b35 b3R b9h b54 8 8 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) c3x c3y c0H c0I:=mkDagCfg b4q c3z (by decide+kernel)
def b53:L LN:=[[0,1,2,3,8,9,10,11,12,4,5,13,14,6,7]]
def b5q:=[[s1,bV,eJ,c9],[s1,d2,sT,b0],bV::qJ::xE]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0K:LevelN true b3R 3 b5q:=levelStep_fast (nl:=0) (nx:=[]) (decHints b53 0 []) b4B (LevelN_nil true b3R 2) rfl rfl (by decide+kernel)
def c0V:=toC16 b5q
theorem c0O:3=b5q.length:=rfl
def b5r:=[s1::bV::zD,s1::aA::F6,s1::eJ::F6,bV::eJ::yR,bV::aP::yR,qJ::K3,d2::c8::sT::vL]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0L:LevelN true b3R 4 b5r:=levelStep_fast (nl:=3) (nx:=c0V) (decHints b53 7 [0x5646454]) b4B c0K c0O rfl (by decide+kernel)
def c0W:=toC16 b5r
theorem c0P:7=b5r.length:=rfl
def b5s:=[s1::J3,bV::O3,gB::a1n,a8w,eJ::a1n,aP::a1n,d2::bX::I2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0M:LevelN true b3R 5 b5s:=levelStep_fast (nl:=7) (nx:=c0W) (decHints b53 28 [0x2827009353493611,0x3b8670b1b52b4aa2]) b4B c0L c0P rfl (by decide+kernel)
def c0X:=toC16 b5s
theorem c0Q:7=b5s.length:=rfl
def c0J:=[a1n]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0N:LevelN true b3R 6 c0J:=levelStep_fast (nl:=7) (nx:=c0X) (decHints b53 30 [0xe1051e02620b2328,0xe0141e11e03731b1,0x1e01e11]) b4B c0M c0Q rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c5j:LowN true b35 b3R 7:=lowSearch b4q c0N (by decide+kernel)
def b3C:=9271468568852750218
def b3E:=[0,1,2,3,4]
def b9i:L N3:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem b3G:baseOK b3C b3E b9i=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c08:SliceProp true b3E b3C (3689348814741910323,6,[0,2,4,3],false):=mkSlice (w:=0) b3G b4w b6G (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c09:SliceProp true b3E b3C (17361641481138401520,6,[0,1,3,4],false):=mkSlice (w:=4) b3G b5H b8z (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1a:SliceProp true b3E b3C (12297829382473034410,5,[3,4,2,1],true):=mkSlice (w:=1) b3G b4f b6I (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1b:SliceProp true b3E b3C (3472328296227680304,5,[0,4,3],false):=mkSlice (w:=4) b3G b4n b4G (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1c:SliceProp true b3E b3C (14757395258967641292,4,[0,2,3,4],false):=mkSlice (w:=2) b3G b4K b6m (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1d:SliceProp true b3E b3C (18374966859414961920,4,[4,2,0,1],true):=mkSlice (w:=8) b3G b4W b87 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1e:SliceProp true b3E b3C (281470681808895,4,[1,3,0,2],false):=mkSlice (w:=0) b3G b4m b5X (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1f:SliceProp true b3E b3C (217020518514230019,3,[0,3,4],false):=mkSlice (w:=0) b3G b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1g:SliceProp true b3E b3C (2459565876494606882,3,[3,2,4],true):=mkSlice (w:=1) b3G b3H b3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1h:SliceProp true b3E b3C (868082074056920076,3,[0,3,4],false):=mkSlice (w:=2) b3G b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8m:SliceProp true b3E b3C (12249977906276641280,3,[4,2,1],true):=mkSlice (w:=9) b3G b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8n:SliceProp true b3E b3C (17294086455919964160,3,[4,0,1],true):=mkSlice (w:=12) b3G b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8o:SliceProp true b3E b3C (56294136361779,3,[3,0,2],false):=mkSlice (w:=0) b3G b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8p:SliceProp true b3E b3C (264913582878960,3,[1,3,0],false):=mkSlice (w:=4) b3G b3H b3P (by decide+kernel)
def b6U:L SliceD:=[(3689348814741910323,6,[0,2,4,3],false),(17361641481138401520,6,[0,1,3,4],false),(12297829382473034410,5,[3,4,2,1],true),(3472328296227680304,5,[0,4,3],false),(14757395258967641292,4,[0,2,3,4],false),(18374966859414961920,4,[4,2,0,1],true),(281470681808895,4,[1,3,0,2],false),(217020518514230019,3,[0,3,4],false),(2459565876494606882,3,[3,2,4],true),(868082074056920076,3,[0,3,4],false),(12249977906276641280,3,[4,2,1],true),(17294086455919964160,3,[4,0,1],true),(56294136361779,3,[3,0,2],false),(264913582878960,3,[1,3,0],false)]
set_option maxHeartbeats 0 in
theorem b8l:∀ s∈b6U,SliceProp true b3E b3C s:=fun s h=>by unfold b6U at h;rcases mc.mp h with rfl|h;exact c08;rcases mc.mp h with rfl|h;exact c09;rcases mc.mp h with rfl|h;exact c1a;rcases mc.mp h with rfl|h;exact c1b;rcases mc.mp h with rfl|h;exact c1c;rcases mc.mp h with rfl|h;exact c1d;rcases mc.mp h with rfl|h;exact c1e;rcases mc.mp h with rfl|h;exact c1f;rcases mc.mp h with rfl|h;exact c1g;rcases mc.mp h with rfl|h;exact c1h;rcases mc.mp h with rfl|h;exact b8m;rcases mc.mp h with rfl|h;exact b8n;rcases mc.mp h with rfl|h;exact b8o;rcases mc.mp h with rfl|h;exact b8p;cases h
def c5k:List (Nat×L N3):=[(2,[]),(5,[]),(3,[]),(10,[]),(6,[]),(4,[]),(7,[]),(2,[(0,0,1)]),(11,[]),(0,[(3,2,3)]),(9,[]),(12,[]),(8,[]),(13,[]),(1,[(2,2,3)]),(3,[(1,0,1)]),(0,[(0,0,3)]),(0,[(2,0,2)]),(1,[(0,0,2)]),(1,[(2,0,3)]),(2,[(2,2,3)]),(3,[(2,0,2)]),(0,[(2,0,2),(3,4,3)]),(1,[(2,0,3),(3,4,2)])]
def b56:Tabs:=(c5k.map (mkCut true b6U),[],[[]],[1,3,7,8,9,10,11,12,14,15,17,19,21,23,31],[0,2,4,5,6,13,16,18,20,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem c3C:TabsP true b3E b3C b56:=mkTabsP (cutsGood b8l (by decide+kernel)) (by decide+kernel)
def c3A:=[2,8,128,256,512,1024,2048,4096,16384,32768,131072,524288,2097152,8388608,2147483648]
def c3B:=[1,4,16,32,64,8192,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def c0Y:=toC16 b56.cuts
def c0Z:=toC16 (b56.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b4C:DagCfg true b3E b3C b9i b56 24 24 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) c3A c3B c0Y c0Z:=mkDagCfg b3G c3C (by decide+kernel)
def b55:L LN:=[[2,0,1,3,4,6,5,7,8,24,9,11,25,26,29,30],[31,13,14,27,28,10,12,32,33,15,34,37,41,16,17,18],[19,20,21,22,23,35,36,38,39,40,42,43,44,45,46,47],[48,49]]
def b5t:=[r0::bV::aP::xE,bV::hX::aP::vL,bV::lB::aP::xE,nS::aP::yC,hX::lB::D0,hX::qH::D0,gH::lG::xU,aP::lG::yC]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c01:LevelN true b3C 4 b5t:=levelStep_fast (nl:=0) (nx:=[]) (decHints b55 4 [0xeb007]) b4C (LevelN_nil true b3C 3) rfl rfl (by decide+kernel)
def c1i:=toC16 b5t
theorem c05:8=b5t.length:=rfl
def b5u:=[0xaa000000aa00::a1n,fX::r0::J3,fX::a3D,[fX,d2,c8,c9,mE,b6],[fX,d2,c8,c9,tG,b6],r0::bV::O3,r0::gH::P3,r0::a37,r0::qL::O3,r0::qR::J3,bV::aP::yC,nS::a1n,hX::aP::D0,gH::d2::O9,0x5500ff005500ff00::a1n,lB::a37,qH::a37,aP::d2::a0i,[aP,d2,c8,b0,b6,0xffffa0a0ffffa0a0],lG::a1n,d2::c8::bK::vL,d2::c8::c9::mE::vL,[d2,c8,c9,mE,b6],[d2,c8,c9,b0,b6,0xffff00aaffff00aa],[d2,c8,c9,tG,b6],d2::a0j]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c02:LevelN true b3C 5 b5u:=levelStep_fast (nl:=8) (nx:=c1i) (decHints b55 73 [0x195b14b19772217,0xb0b7932b31b7c110,0x11b6c3b59b54e08,0x78b13b0ab2b9b0ab,0x22551e35b4bab0eb,0x33e2881e39c8c1e7,0x22651e]) b4C c01 c05 rfl (by decide+kernel)
def c1j:=toC16 b5u
theorem c06:26=b5u.length:=rfl
def b5v:=[fX::a1n,a9k,bV::a1n,a9l,gH::P3,a37,qL::a1n,qR::a1n,a7I,a7w]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c03:LevelN true b3C 6 b5v:=levelStep_fast (nl:=26) (nx:=c1j) (decHints b55 271 [0x5d29b95005066014,0x3c0e143e13d2d8b2,0x506600d1191b2b5c,0xcb7b5b4ba2244500,0x47b7baa7ba1bdb3b,0x2115202026212422,0xe1211fb80e1424d,0x226d62231123b288,0x340e21d522002200,0x3e010140e288321e,0xe0be1bb6bb6bb336,0xbc1e010134b30c5,0xfb7e1ec5fc5dc335,0x301235b31c5e02e1,0x23e1393411300506,0x4046014cb34c2c1,0x6b0b145e1cc22450,0x1ac146b1c0c0bdb4,0x40b40606b0b2b477,0x32440e2a46b40504,0x225622088121322e,0x2a1e2420]) b4C c02 c06 rfl (by decide+kernel)
def c1k:=toC16 b5v
theorem c07:10=b5v.length:=rfl
def c00:=[a1n]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c04:LevelN true b3C 7 c00:=levelStep_fast (nl:=10) (nx:=c1k) (decHints b55 26 [0x4b10013b019b0100,0xcb04fe01915b12b1,0x8b1bdb]) b4C c03 c07 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c5l:LowN true b3E b3C 8:=lowSearch b3G c04 (by decide+kernel)
def b3S:=12316500472896487404
def b31:=[0,1,2,3,4]
def b9j:L N3:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem b4b:baseOK b3S b31 b9j=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c1t:SliceProp true b31 b3S (3689348814741910323,4,[0,3,2,4],false):=mkSlice (w:=0) b4b b33 b4k (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1u:SliceProp true b31 b3S (1085102592571150095,4,[0,1,3,4],false):=mkSlice (w:=0) b4b b4m b5X (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1v:SliceProp true b31 b3S (17361641481138401520,4,[0,1,3,4],false):=mkSlice (w:=4) b4b b5S b84 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1w:SliceProp true b31 b3S (18446462603027742720,4,[0,1,2,3],false):=mkSlice (w:=16) b4b b68 c4C (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1x:SliceProp true b31 b3S (361700864190383365,3,[1,3,4],false):=mkSlice (w:=0) b4b b3N b3Q (by decide+kernel)
def b6W:L SliceD:=[(3689348814741910323,4,[0,3,2,4],false),(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(361700864190383365,3,[1,3,4],false)]
theorem b8q:∀ s∈b6W,SliceProp true b31 b3S s:=fun s h=>by unfold b6W at h;rcases mc.mp h with rfl|h;exact c1t;rcases mc.mp h with rfl|h;exact c1u;rcases mc.mp h with rfl|h;exact c1v;rcases mc.mp h with rfl|h;exact c1w;rcases mc.mp h with rfl|h;exact c1x;cases h
def c5m:List (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def b57:Tabs:=(c5m.map (mkCut true b6W),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27,29,31],[0,1,4,16,17,20,24,26,28,30])
set_option maxHeartbeats 0 in
theorem c3F:TabsP true b31 b3S b57:=mkTabsP (cutsGood b8q (by decide+kernel)) (by decide+kernel)
def c3D:=[4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def c3E:=[1,2,16,65536,131072,1048576,16777216,67108864,268435456,1073741824]
def c1l:=toC16 b57.cuts
def c1m:=toC16 (b57.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b5w:DagCfg true b31 b3S b9j b57 5 5 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) c3D c3E c1l c1m:=mkDagCfg b4b c3F (by decide+kernel)
def b6V:L LN:=[[0,5,1,2,3,4,6]]
def b5x:=[[d2,c9,s0,h4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1o:LevelN true b3S 3 b5x:=levelStep_fast (nl:=0) (nx:=[]) (decHints b6V 0 []) b5w (LevelN_nil true b3S 2) rfl rfl (by decide+kernel)
def c1y:=toC16 b5x
theorem c1r:1=b5x.length:=rfl
def b5y:=[a3D,a4R]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1p:LevelN true b3S 4 b5y:=levelStep_fast (nl:=1) (nx:=c1y) (decHints b6V 2 [17]) b5w c1o c1r rfl (by decide+kernel)
def c1z:=toC16 b5y
theorem c1s:2=b5y.length:=rfl
def c1n:=[a1n]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1q:LevelN true b3S 5 c1n:=levelStep_fast (nl:=2) (nx:=c1z) (decHints b6V 12 [0x412306005432]) b5w c1p c1s rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c5n:LowN true b31 b3S 6:=lowSearch b4b c1q (by decide+kernel)
def b3B:=16928182042811497440
def b3F:=[0,1,2,3,4]
def b9k:L N3:=[(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem b3L:baseOK b3B b3F b9k=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c1I:SliceProp true b3F b3B (6148914691236517205,6,[1,2,3,4],false):=mkSlice (w:=0) b3L b5H b8z (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1J:SliceProp true b3F b3B (1085102592571150095,6,[0,1,4,3],false):=mkSlice (w:=0) b3L b5J b8C (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1K:SliceProp true b3F b3B (281470681808895,5,[2,3,0,1],false):=mkSlice (w:=0) b3L b32 b4u (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1L:SliceProp true b3F b3B (18446462603027742720,5,[0,1,2,3],false):=mkSlice (w:=16) b3L b32 b4u (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1M:SliceProp true b3F b3B (361700864190383365,5,[1,4,3],false):=mkSlice (w:=0) b3L b4n b4G (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1N:SliceProp true b3F b3B (3689348814741910323,4,[0,3,2,4],false):=mkSlice (w:=0) b3L b33 b4k (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1O:SliceProp true b3F b3B (14757395258967641292,4,[2,0,4,3],false):=mkSlice (w:=2) b3L b6p b8B (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1P:SliceProp true b3F b3B (71777214294589695,4,[1,2,0,4],false):=mkSlice (w:=0) b3L b65 c4n (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1Q:SliceProp true b3F b3B (18374966859414961920,4,[4,1,2,0],true):=mkSlice (w:=8) b3L b4I b6k (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c1R:SliceProp true b3F b3B (868082074056920076,3,[0,4,3],false):=mkSlice (w:=2) b3L b3H b3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8s:SliceProp true b3F b3B (6124988953138320640,3,[4,1,2],true):=mkSlice (w:=8) b3L b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8t:SliceProp true b3F b3B (93823560602965,3,[2,3,1],false):=mkSlice (w:=0) b3L b3H b3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8u:SliceProp true b3F b3B (1085086035472220160,3,[0,1,3],false):=mkSlice (w:=16) b3L b3H b3P (by decide+kernel)
def b6X:L SliceD:=[(6148914691236517205,6,[1,2,3,4],false),(1085102592571150095,6,[0,1,4,3],false),(281470681808895,5,[2,3,0,1],false),(18446462603027742720,5,[0,1,2,3],false),(361700864190383365,5,[1,4,3],false),(3689348814741910323,4,[0,3,2,4],false),(14757395258967641292,4,[2,0,4,3],false),(71777214294589695,4,[1,2,0,4],false),(18374966859414961920,4,[4,1,2,0],true),(868082074056920076,3,[0,4,3],false),(6124988953138320640,3,[4,1,2],true),(93823560602965,3,[2,3,1],false),(1085086035472220160,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem b8r:∀ s∈b6X,SliceProp true b3F b3B s:=fun s h=>by unfold b6X at h;rcases mc.mp h with rfl|h;exact c1I;rcases mc.mp h with rfl|h;exact c1J;rcases mc.mp h with rfl|h;exact c1K;rcases mc.mp h with rfl|h;exact c1L;rcases mc.mp h with rfl|h;exact c1M;rcases mc.mp h with rfl|h;exact c1N;rcases mc.mp h with rfl|h;exact c1O;rcases mc.mp h with rfl|h;exact c1P;rcases mc.mp h with rfl|h;exact c1Q;rcases mc.mp h with rfl|h;exact c1R;rcases mc.mp h with rfl|h;exact b8s;rcases mc.mp h with rfl|h;exact b8t;rcases mc.mp h with rfl|h;exact b8u;cases h
def c5o:List (Nat×L N3):=[(2,[]),(3,[]),(5,[]),(6,[]),(0,[]),(1,[]),(4,[]),(8,[]),(7,[]),(9,[]),(10,[]),(12,[]),(11,[]),(4,[(2,0,2)]),(4,[(3,0,2)]),(4,[(0,0,1)]),(4,[(3,1,2)]),(4,[(0,0,2)]),(4,[(1,0,2)]),(4,[(1,1,2)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(0,[(1,0,3)]),(1,[(0,2,3)]),(1,[(2,2,3)]),(4,[(0,1,2)]),(4,[(1,0,1)]),(4,[(2,1,2)]),(0,[(0,0,2),(1,4,3)]),(1,[(0,1,3),(3,4,2)]),(0,[(2,0,3),(3,4,2)]),(1,[(0,3,2),(2,1,4)]),(4,[(0,0,2),(1,3,1)]),(4,[(0,0,2),(3,3,1)]),(4,[(1,0,2),(0,3,1)]),(4,[(1,0,2),(2,3,1)])]
def b58:Tabs:=(c5o.map (mkCut true b6X),[],[[]],[5,6,8,9,11,12,14,18,19,21,22,23,25,27,29,30],[1,2,3,4,10,17,20,24,26,28])
set_option maxHeartbeats 0 in
theorem c3I:TabsP true b3F b3B b58:=mkTabsP (cutsGood b8r (by decide+kernel)) (by decide+kernel)
def c3G:=[32,64,256,512,2048,4096,16384,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824]
def c3H:=[2,4,8,16,1024,131072,1048576,16777216,67108864,268435456]
def c1A:=toC16 b58.cuts
def c1B:=toC16 (b58.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b3Y:DagCfg true b3F b3B b9k b58 36 36 1023 16 10 1024 (ofL [1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1099511627775]) c3G c3H c1A c1B:=mkDagCfg b3L c3I (by decide+kernel)
def b4r:L LN:=[[0,1,2,3,5,4,7,6,8,9,10,11,12,13,14,17],[15,16,20,18,19,21,22,23,24,25,70,76,26,27,49,50],[78,38,51,55,56,57,58,290,306,41,42,43,46,52,64,66],[67,68,71,73,39,40,44,45,47,48,53,54,59,69,72,74],[75,79,80,89,129,142,154,160,186,289,300,28,29,36,37,60],[61,63,77,105,109,110,113,133,138,139,143,178,190,303,62,65],[81,82,84,86,87,88,90,93,97,98,99,100,101,102,103,104],[111,118,120,123,126,127,128,131,132,137,144,145,146,147,150,151],[152,161,163,166,167,175,179,184,185,187,188,189,194,195,196,210],[212,214,215,216,217,221,222,223,225,226,233,234,236,271,272,273],[274,276,277,296,298,299,305,308,83,85,91,92,106,107,108,112],[114,117,119,121,122,125,130,134,135,136,140,141,148,149,153,155],[156,157,158,159,162,164,165,168,169,170,171,172,177,180,181,183],[191,192,193,197,200,202,204,206,209,211,213,218,219,220,224,227],[228,230,235,237,238,239,240,243,245,248,252,256,257,259,260,261],[262,263,264,275,282,284,285,288,291,292,293,295,297,301,302,304],[307,313,30,31,32,33,94,95,96,115,116]]
def b5z:=[nM::eH::zD,nM::eH::F6,[r0,t2,d2,c8,jI],0xa0e0a0e0a0e0a0e::c8::iS::vL,0xe0a0e0e0e0a0e0e::K3,t9::oZ::d2::wZ,t9::aY::d2::wZ,t9::d2::gR::vL,[t9,d2,c8,0xf1ff0000f1ff0000,b0],[t9,d2,c8,b0,0xffff0e00ffff0e00],t9::d2::c8::wT,[t9,d2,c8,b0,vD],t9::rC::yC,t9::x8::yC,[t2,d2,c8,gS,c9],hZ::u4::yR,pW::u4::yB,pX::eH::zD,pX::eH::F6,aY::u4::yB,0x33ff00f033ff00f0::J3,t4::d2::gS::vP,t4::fL::s9::vP,0x5150515051505150::a0k,0x5550545055505450::I2,u4::0xbbbf0000bbbf0000::yB,[u4,c8,c9,b0,0xffff4440ffff4440],u4::V2,[u4,c8,c9,b0,uZ],u4::c8::sR::vL,u4::N0,fI::x8::yR,d2::gO::iN::vP,[d2,gP,c8,c9,jO],d2::0xcc00ffcccc00ffcc::yB,d2::iM::zA,[d2,r4,c9,b0,jT],[d2,c8,gS,c9,f3],d2::c8::0xddddcc00ddddcc00::vP,[d2,c8,c9,jK,jU],[d2,c8,c9,b0,0xffcccc00ffcccc00],d2::gS::D8,x8::N0,c8::iS::yH,c8::o4::F7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6y:LevelN true b3B 4 b5z:=levelStep_fast (nl:=0) (nx:=[]) (decHints b4r 2 [119]) b3Y (LevelN_nil true b3B 3) rfl rfl (by decide+kernel)
def b6C:=toC16 b5z
theorem b6A:45=b5z.length:=rfl
def b5L:=[0xe0e00000e0e::a2i,0x555000005550::a2j,s1::a2i,s1::a2j,s1::fI::J3,s1::d2::lM::yB,s1::d2::gP::yB,[s1,d2,c8,c9,b0,mT],s1::a2p,s1::d2::X6,nN::a2i,r0::fZ::O3,r0::aA::d2::c8::vT,r0::a2i,r0::t2::d2::s9::wB,r0::t4::d2::s9::vP,r0::a2j,r0::u4::T1,r0::d2::gO::yB,[r0,d2,s9,c8,c9,f3],r0::d2::s9::D8,[r0,d2,c8,c9,u7,b0],[r0,d2,c8,c9,jI,b0],r0::a2r,cV::t2::zD,cV::t2::J3,cV::t4::J3,cV::d2::s8::yB,cV::a3C,[cV,d2,c8,c9,f3],bO::a2j,0xe000e000e000e::a2i,s4::a2i,s4::t9::d2::F8,s4::fI::O3,s4::a2p,s4::a38,eC::a4S,0xccffcc00ccffcc::a1n,fZ::a2i,fZ::aO::c8::o4::vY,0xeeeeee00eeeeee::a1n,aV::aA::K3,0xfcfcfc00fcfcfc::a1n,e4::a2i,e4::iD::J3,e4::d2::iJ::yR,e4::d2::c8::iN::vP,e4::a2p,oG::a4T,z0::a4U,oI::J3,aA::w0::d2::yH,aA::u4::P5,aA::d2::gQ::yH,aA::d2::c8::sO::vL,[aA,d2,c8,b0,uG,b6],aA::d2::c8::f3::wA,0xc0f00000c0f0000::a2p,0xe000e000e000e00::a2i,0xe0e00000e0e0000::a2i,t9::aO::c8::F8,t9::d2::s8::yC,t9::d2::s9::yC,t9::d2::s9::F8,t9::d2::c8::gV::vL,t9::d2::c8::sA::vL,t9::d2::a0i,t9::d2::c8::zG,[t2,e3,d2,c8,c9,e9],t2::a3C,[t2,d2,c8,c9,jO,b6],[t2,d2,c8,c9,aG,b6],[t2,d2,c8,c9,jU,b6],t2::d2::c8::jI::vL,t2::a2r,t2::c8::iS::xU,0xf000f0c0f000f0c::a1n,0xf00cfcc0f00cfcc::a1n,kM::a1n,0xf0c0f000f0c0f00::a1n,0xf0e0f0e0f0e0f0e::K3,[e2,d2,c8,c9,jK,b0],e2::a2p,e2::a2r,l8::a4V,l2::a4U,l2::a3D,0x1110111011101110::a2j,oZ::d2::a0h,t3::a2j,t3::u4::T1,t3::d2::iM::xU,t3::a2r,hZ::d2::c8::c9::wI,hZ::a4W,0x3300ffcc3300ffcc::a1n,kT::aO::I2,0x3322ffaa3322ffaa::a1n,w0::a2j,w0::a4X,0x3330fff03330fff0::a1n,e3::t4::d2::A5,e3::aO::K6,e3::a2j,e3::d2::gQ::xU,[e3,d2,c8,c9,b0,jO],[e3,d2,c8,c9,f3,e9],e3::d2::o4::A5,e3::a2r,cE::d2::s8::xU,h2::a4Y,0x3333cccc3333cccc::J3,pW::d2::a0n,eH::a1n,eH::O3,eH::P3,aY::d2::c8::iU::vP,aY::d2::a0h,[aY,d2,c8,c9,jH,b0],[aY,d2,c8,c9,h0,b0],[aY,d2,c8,c9,b0,z4],aY::d2::a0o,aY::d2::a0n,aY::d2::V2,0x33ff00cc33ff00cc::a1n,0x33ff30f033ff30f0::a1n,0x33ff330033ff3300::a1n,0x3f330f003f330f00::a1n,0x4440444044404440::a2j,t4::a3C,t4::a2p,t4::d2::a0k,t4::d2::iN::xU,t4::d2::A9,[t4,d2,c9,b0,jT,b6],t4::a4Z,0x4444554444445544::a1n,0x4444ff444444ff44::a1n,0x4455444444554444::a1n,0x44ff444444ff4444::a1n,aO::a39,aO::s9::K6,aO::c8::gV::o4::vY,aO::c8::sB::xU,0x5511000055110000::a2r,0x5544444455444444::a1n,0x5550000055500000::a2j,u4::a2B,u4::gQ::I2,u4::a21,u4::a2H,u4::a40,u4::a2C,0x5554555455545554::I2,l9::d2::r4::yB,l9::a2p,l9::a2r,l9::a41,iD::d2::a0q,iD::a2d,lA::a1Z,0x55dd00cc55dd00cc::a1n,0x7755330077553300::a1n,qQ::a4a,0xaa88ffccaa88ffcc::a1n,d2::fL::a0q,d2::0xaaeeeeeeaaeeeeee::I2,d2::iK::N0,d2::0xbbaaffaabbaaffaa::I2,d2::lM::T2,d2::0xbbbbbb00bbbbbb00::I2,d2::0xbbbbbbaabbbbbbaa::I2,d2::rG::K8,d2::iL::P5,d2::iL::P0,d2::rI::c8::lP::vL,d2::s8::T0,[d2,s8,c8,c9,mQ,b6],d2::gO::a0r,d2::gP::X8,d2::gP::T1,d2::0xcc88ffaacc88ffaa::I2,d2::rK::I2,[d2,s9,c8,c9,jK,b0],d2::s9::N0,d2::gR::K6,d2::gR::M3,d2::iM::R2,d2::r4::R2,d2::r4::K6,d2::c8::gS::vP,d2::c8::lP::zA,d2::c8::0xccffc0f0ccffc0f0::xU,d2::c8::0xccffcc00ccffcc00::xU,d2::c8::0xcfcc0f00cfcc0f00::xU,d2::c8::0xdd55cc00dd55cc00::xU,d2::c8::rY::A5,d2::c8::gV::D9,d2::c8::0xee00eeeeee00eeee::xU,d2::c8::iU::B5,d2::c8::0xeeaaeeeeeeaaeeee::xU,d2::c8::0xeeaaffaaeeaaffaa::xU,d2::c8::0xeeee00eeeeee00ee::xU,d2::c8::0xeeeeaaeeeeeeaaee::xU,d2::c8::0xeeeeee00eeeeee00::xU,d2::c8::0xeeeeeeaaeeeeeeaa::xU,d2::c8::o4::B5,[d2,c8,o4,c9,b0,vD],d2::c8::c9::sN::xD,d2::c8::c9::0xf0fcfcfcf0fcfcfc::vL,d2::c8::c9::0xf0ffc0ccf0ffc0cc::vL,d2::c8::c9::u7::xL,d2::c8::c9::jC::vL,d2::c8::c9::0xf3f0fff0f3f0fff0::vL,d2::c8::c9::jG::vL,d2::c8::c9::jH::wT,d2::c8::c9::0xfcf0fcfcfcf0fcfc::vL,d2::c8::c9::0xfcf0fff0fcf0fff0::vL,d2::c8::c9::0xfcfc00fcfcfc00fc::vL,d2::c8::c9::0xfcfcf0fcfcfcf0fc::vL,d2::c8::c9::eR::vL,d2::c8::c9::0xfcfcfcf0fcfcfcf0::vL,d2::c8::c9::h0::wT,[d2,c8,c9,s0,mP,b6],d2::c8::c9::tE::vT,d2::c8::c9::tF::vZ,[d2,c8,c9,0xff00ccccff00cccc,b0],[d2,c8,c9,b0,0xff33cc00ff33cc00,b6],[d2,c8,c9,b0,0xff33f030ff33f030,b6],[d2,c8,c9,b0,0xff444444ff444444,b6],[d2,c8,c9,b0,0xffaa3322ffaa3322,b6],[d2,c8,c9,b0,0xffaabbaaffaabbaa,b6],[d2,c8,c9,b0,0xffaacc88ffaacc88,b6],[d2,c8,c9,b0,0xffaaeeaaffaaeeaa,b6],[d2,c8,c9,b0,z4,bB],[d2,c8,c9,b0,0xffcc00ccffcc00cc,b6],[d2,c8,c9,b0,0xffcc3300ffcc3300,b6],[d2,c8,c9,b0,jT,e9],[d2,c8,c9,b0,0xffccf0c0ffccf0c0,b6],[d2,c8,c9,b0,jU,f1],[d2,c8,c9,b0,h4,bB],[d2,c8,c9,b0,0xfff03330fff03330,b6],[d2,c8,c9,b0,hE,b6],[d2,c8,c9,b0,0xfff0f3f0fff0f3f0,b6],[d2,c8,c9,b0,0xfff0fcf0fff0fcf0,b6],[d2,c8,c9,b0,f3,bB],[d2,c8,c9,b0,f3,uZ],d2::c8::jA::zU,d2::c8::u7::yO,d2::c8::sR::vL,d2::c8::w7::0xfbfafbfafbfafbfa::vL,d2::c8::w7::zL,d2::c8::w7::yH,a2p,[d2,c8,w7,b0,b6,uX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7v:LevelN true b3B 5 b5L:=levelStep_fast (nl:=45) (nx:=b6C) (decHints b4r 221 [0xc0d39320ffbaa5b3,0x71f8d6dfbacbc6c4,0xe9669a1fb0e66c6,0xb3b5c05d773c7ed6,0x9c0bfb6d83c18cf1,0xc7bdcd2b3014b74d,0x6c094cecdd3fc1d3,0xacf742f1c110b60f,0x17c2b5c17d774dec,0x171f8dfb20f1ac4d,0x1f00f21ffd102d1b,0xe08c1bfb0fc11f3,0xa3370f351f32f3b7,0xf6b75d604ba12bc1,0x40f77c62d3d78c61,0xbc10260b11315d61,0x1b9c1b000c8460f0,0xb30f0c990d50f0c0,0xf0e134c8dac71f0,0xd0b1d0b10ad40304,0x30f000e17cf1240d,0x1f51410c0c50f00c,0x3b003d9cf61f01f4,0x4d3b3]) b3Y b6y b6A rfl (by decide+kernel)
def b5M:=[d2::c8::w7::D2,d2::c8::w7::zU,[d2,c8,w7,b0,b6,0xfffff3f0fffff3f0],d2::c8::w7::zG,d2::c8::dX::yH,d2::a0k,d2::o4::A9,rC::I2,x8::a1Z,x8::a42,x8::c8::c9::0xfafefafefafefafe::vL,x8::a10,x8::a2H,x8::a43,a2r,x8::a4a,x8::a3E,[x8,c8,c9,b0,b6,0xffffaaeeffffaaee],x8::a2C,x8::a22,rF::a1Z,iJ::a1Z,c8::iS::xU]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7w:LevelN true b3B 5 b5M:=levelStep_fast (nl:=45) (nx:=b6C) (decHints b4r 37 [0xb3b70f01b37d037d,0xb33aa993a83b10f3,0xb270f22c0062b3c2,0x2b60f9d2b22]) b3Y b6y b6A rfl (by decide+kernel)
def b5A:=b5L++b5M
theorem b6z:LevelN true b3B 5 b5A:=LevelN_append b7v b7w
def b6D:=toC16 b5A
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6B:279=b5A.length:=by decide+kernel
def b5N:=[s1::a7U,s1::a7v,s1::a4U,s1::a8v,s1::l9::J3,s1::a7d,s1::a6T,s1::a3D,s1::a7e,s1::a6C,s1::a6K,nN::a7d,aN::a6T,r0::a8x,r0::e4::J3,r0::a8w,r0::t2::O3,r0::e2::J3,r0::a7V,r0::d2::a0q,r0::a7d,r0::a6T,r0::a7e,r0::a6C,r0::a6K,r0::a4W,0xffaa0000ffaa::a7e,cV::J3,cV::d2::a0o,cV::a6C,bO::a6K,0xc000c000c000c::a1n,0x44004400440044::a1n,s4::a7U,s4::e2::a1n,s4::a7v,s4::a4T,s4::t3::P3,s4::a9m,s4::a4Y,s4::a9n,s4::qQ::I2,s4::d2::s8::xU,s4::a7d,s4::d2::a42,s4::a6T,s4::a7I,s4::d2::a43,a8x,s4::d2::a4a,s4::a9o,s4::a7W,s4::a8y,s4::d2::a0v,s4::a4S,s4::a2r,eC::a1n,fZ::a7d,fZ::a1n,aV::a6T,aV::a1n,e4::a8w,e4::a7U,e4::a7v,e4::a7V,e4::a7f,e4::a7d,e4::a6T,e4::d2::a0r,e4::d2::T3,oG::a1n,l6::a1n,z0::a1n,0x300030003000300::a1n,0xc000c000c000c00::a1n,aA::a7I,aA::a7w,aA::d2::R4,aA::a4V,t9::d2::c8::F8,a2i,t2::a4T,t2::a9m,t2::d2::iL::I2,t2::a7X,t2::d2::c8::X6,[t2,d2,c8,c9,0xf0ff0000f0ff0000,b0,b6],t2::a6C,[t2,d2,c8,c9,b0,b6,0xffff0f00ffff0f00],t2::a7W,t2::a7w,t2::d2::a0v,t2::a44,t2::a4V,0xf0c0f0c0f0c0f0c::a1n,e2::a7v,e2::a7f,e2::a6C,e2::d2::T3,l8::a1n,l2::a1n,0x1100110011001100::a1n,t3::a7V,t3::a9n,t3::d2::a41,t3::d2::rI::yC,t3::d2::s8::yR,t3::a7X,t3::d2::c8::lP::xU,t3::a7e,t3::a6K,a7v,[t3,d2,c8,c9,b0,b6,uX],t3::a9o,t3::a8y,t3::a7w,t3::a4W,t3::a2p,t3::a4R,hZ::a1n,kT::a7e,kT::a1n,w0::a6K,w0::a1n,e3::a7V,e3::a4Y,e3::a8v,e3::a7f,e3::a7e,e3::a6K,e3::d2::X8,e3::d2::T2,e3::a4S,0x3333222233332222::a1n,cE::a1n,h2::a1n,aY::d2::s8::yB,aY::a7f,aY::J3,0x4400440044004400::a1n,t4::d2::iJ::I2,t4::d2::0xbbbb0000bbbb0000::I2,t4::a4X,t4::a7I,[t4,d2,c8,c9,b0,mP,b6],t4::a6C,[t4,d2,c8,c9,b0,b6,0xffff4444ffff4444],t4::a7W,t4::a7w,t4::a4R,t4::a1Z,aO::a7X,aO::a7W,aO::a1Z,aO::a2d,0x5544554455445544::a1n,u4::a1M,a2j,l9::a7f,l9::a6C,l9::d2::T2,iD::a1n,lA::a1n,lC::a1n,0x88cc88cc88cc88cc::a1n,fI::a1n,d2::a39,d2::a4Z,d2::a2r,d2::rF::I2,d2::iJ::I2,d2::a41,d2::lM::I2,d2::rG::I2,d2::iL::I2,d2::s8::c8::iU::xU,d2::s8::a1Z,[d2,s8,c8,c9,jH,b0,b6],d2::s8::a10,d2::s8::a2d,d2::s8::a1X,d2::s8::a1M,a7f,d2::s8::a3E,[d2,s8,c8,c9,b0,b6,bB],d2::s8::a2C,d2::s8::a22,d2::s8::a2q,d2::s8::V2,d2::s8::a0v,d2::s8::K8,d2::gO::I2,d2::gP::I2,d2::rJ::a2d,d2::rJ::I2,d2::gQ::a1M,d2::gQ::I2,d2::s9::a1Z,d2::s9::a10,d2::s9::a2d,d2::s9::a1X,d2::s9::a1M,d2::s9::a0r,d2::s9::T3,d2::s9::K6,d2::gR::I2,d2::0xcccc8888cccc8888::I2,d2::iM::I2,d2::r4::I2,d2::c8::iN::xU,d2::c8::a0j,d2::c8::X6,d2::c8::Q5,d2::c8::0xddccddccddccddcc::xU,d2::c8::rY::xU,d2::c8::gV::K6,d2::c8::gV::xU,d2::c8::iU::xU,d2::c8::sA::K6,d2::c8::sB::xU,d2::c8::o4::O9,d2::c8::o4::O4,d2::c8::0xf000ff00f000ff00::xU,d2::c8::c9::sN::vL,d2::c8::c9::sO::vL,d2::a42,d2::c8::c9::u7::vL,d2::c8::c9::0xf300f300f300f300::vL,d2::c8::c9::zA,d2::c8::c9::dX::vL,d2::c8::c9::sV::yO,d2::c8::c9::sV::vL,d2::c8::c9::jH::vL,d2::c8::c9::k1::yO,d2::c8::c9::jI::vL,d2::c8::c9::h0::zM,d2::c8::c9::h0::zG,d2::c8::c9::s0::zL,d2::c8::c9::s0::yP,d2::c8::c9::s0::yH,[d2,c8,c9,s0,b0,i7],d2::c8::c9::s0::wU,d2::c8::c9::tE::vL,d2::c8::c9::tF::vL,d2::c8::c9::jK::vL,d2::c8::c9::0xff00f000ff00f000::vL,[d2,c8,c9,b0,jO,b6],[d2,c8,c9,b0,0xff0cff0cff0cff0c,b6],[d2,c8,c9,b0,t8,b6],[d2,c8,c9,b0,aG,b6],[d2,c8,c9,b0,mP,b6],[d2,c8,c9,b0,mQ,b6],[d2,c8,c9,b0,tZ,z4,b6],[d2,c8,c9,b0,mT,b6],[d2,c8,c9,b0,z4,b6,f1],a3C]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7x:LevelN true b3B 6 b5N:=levelStep_fast (nl:=279) (nx:=b6D) (decHints b4r 3914 [0xf0b2cd827f8157f1,0x90018f01100bbdd3,0x1a1fc0100ec1a0f1,0x17b00510110519f8,0xc0b1b1bad003101a,0x6bf011daf005b016,0x1df161100300d16,0xf1614bf61046f10b,0x1b3100b9d7b611d,0x10f40f310311d0b3,0x1d6f1a92f01106b,0x918668100ac00f0e,0x4040ed104f6f2921,0xb80b848848986b0,0x916b010e0b4c0880,0xb0060100b0e0411,0x8f509f21ea0df10b,0x134af011a9f7c2d,0x4c8c060bc107c9c0,0x3c0b9caaf131b5f3,0xf0df131c5f310dd8,0x2d6bcb1036f1b10f,0xb0b44990b6b01668,0xced0bfd6b0b6b66c,0x61006600b0b880b8,0xa320df932f33ade1,0x936361f3939a66a9,0x3033d41f51f642f6,0x9339961e363a33aa,0x64d6b040b313d036,0xb0e25522a6fa2261,0xe2dca1e2a0110622,0x753f9011062422b0,0x230f01773f020b09,0x32322b7d3b90f34f,0x4f863323291e244f,0x4f64f220e8a33665,0x222b52e2522101b0,0x6c0df080e2a21b2a,0x2dca2fb610579f02,0xa1b299f262722b0e,0x22a6201e260e2aa2,0xf6d2b324b5f0f226,0xcf4b722f94222b2c,0x2011bb6f1036f1b4,0x422b0e25522dca0e,0x9f5cf61e2a011032,0xf1b112105c6f0129,0x731df7bf10bb631d,0x2901df112014abf7,0xaa50e3223032291e,0xb221ba33a2b4ba55,0xe25a28820f2b0ea2,0x6f25cf2622b22cf0,0x52bc0df261e2ab,0xd1e01231426f0df2,0x3a5f0f00828cf228,0xdca653350f2b30c8,0x1033462b42332562,0x5c8dd669336a6601,0x3422b4233256a533,0x6335c2b62ea01103,0x74f80b0b0120902b,0x2200b0df010db72f,0xdf016af1b0162f6a,0xdb1b7af0303a5831,0xf0df0304bbf0170f,0x101002c75f050b,0xf10100eaf20181b1,0x325005180052f16b,0x6a6011011462c423,0x200256a51160be6f,0x33011011469f0df4,0x114004233256a511,0xb682f1a16a061e10,0xcc90e3533b30e16d,0x4b0e2524b2011083,0x9088220020e12082,0x2f911201407f1002,0x5c3323723031e27c,0xcce0f93889984477,0xa2f33b2f9980f5e7,0x374373797edc2f44,0x3f20f0e3d2f7370e,0x1d323f350f313f30,0xcf95d9ccf7332e73,0x3e2f6e7337921f9d,0x43f33f36c3f2f36d,0x9828824248470f3c,0xa8f080b48849883b,0x5f82381f837f0108,0x87e0df0849747f4,0x4982384c891f4a1f,0x1f17f682b840b801,0x1801e9f340b80185,0x2286db890b7f0df1,0x944888b98b992b66,0xb0bdb006641f0b0e,0x449981f0b9b0b9b0,0x60e701e445f87788,0x3233258b95864486,0x33a98b9011042643,0xb010477f300b066,0x100b030d9f30120,0xf14001c11000b102,0x6811200251c95163,0x1987f331c9011086,0x411233259b0b51,0x116697f19b101104,0xe11df91e33b3183f,0xaa89830110834433,0x515f037c0df0794f,0x33bb9fa53301769f,0x30b380e3cc93733b,0x2302380e3998955f,0x5ba5f46f0e292233,0xb7cbf3055f5af110,0xb38693f3b4b4e0f4,0x224433cc91e3533,0x130bdbf896232011,0xe6f81b113017ebf0,0x3f5e0df113104fbf,0x693b6af100b0cf3b,0xb93b90b4b9449946,0xb3b9f3882299a3f3,0x5af3dbf383490e33,0x8603361e3a8980e3,0x133158dc0df50e36,0x28b7f3e048af0df4,0x3b363c1f2008c3f2,0x11023534390e323,0xf996339c1f3b3b3,0x636a2fd7f3b2494e,0x43233cc91e3533b3,0x390e393b3a011023,0x55bb1b233bb3e7f6,0x1bab113322aa1bab,0xbfe1f0180a01bd1f,0x5f6486f0af060017,0x308ff7f1b1af0609,0x85f040100ab01f1f,0xc9f82f10012ab910,0xd1ff3f4af1080100,0xe30097f181ff1f12,0x1b1b33a391311350,0x991310e3e1f1b993,0x343931120031bf3f,0x1e131b3031e10836,0x320031153ab31b19,0x314f93ab30110836,0x439311530d0df311,0x633924f301102003,0x21b38f212c0f9911,0x122828211f248f1e,0xb21bb0f2de02c0f0,0x81b68f811f1bacf1,0xf88278f211f258f2,0x424b0e24b2811f88,0xcf28220020e12082,0xb220127c8f2a2266,0xe211220e121b221,0x1b1b22a25b1b1b25,0x8f83bf02a01df07c,0x4f233b2a28221b2f,0x1b21b1b2201232f8,0x4f2d1ffc0df11201,0x8ba8ba55a3b88332,0x7030e2aae8f1ba22,0xe322323326cf22,0x18a02f529f1008a,0xdcf0fa622aa2a118,0x7e1f02faa771e577,0x57760c6b4f7d2f0e,0x3233551e7c1f601e,0x30110526548ba423,0xf751e7a78ba66993,0xe7d7f66d4fa3f680,0x64d6f4ffd6776760,0x49f5e7ac70dfab8f,0x93f66c4f1e7a31fa,0x4f5e7f7f9d05fd0f,0x65f208e0df062d6e,0xf10109c0df030018,0x9ba159f1510800f5,0x1c1c4200211009b1,0x35f9933011086684,0x52f11c1e125f11bb,0x500549ba4233211,0xba11660baa89f011,0x8262427b20031129,0xdca22007b227b1e0,0x105232422b0e2322,0x42332511581e2a01,0xb886b2e080e0486b,0x10e08006b86bad0f,0x3301119f0e7b221,0xe10110866847b7b4,0x3211886b6b09f6b1,0x110055046b6b423,0xe2a16b16b6b1a9f,0xaa66a2ba2ba2af0f,0x4a2b4233279fac6f,0xa831df0e01105635,0x4a2c4233200662ca,0xb6cf353b51e05115,0xf3b84528338283b3,0x828201102244881c,0x5f3b881e362f883b,0x255843b3b423321,0x20033003b3baa011,0x2e0866841bab4211,0xb2257b20c9f0abec,0x20826231120e00b1,0xb0e0202d9f20b2e0,0x2b2525a31df22b20,0x104422322322b1e2,0xb45f2e9f81e22b01,0xfaa2238f16f5a222,0xaf9422e2f4bb0fca,0x6f3b58f2bf2b48ff,0xf3278f76f34f68f2,0xbf9984c4f4b61ff9,0x2424b1e254b288f9,0x20122620020e1203,0x164f010c0f121b11,0x74f0114f298f1120,0xb2faf1e201f16f2,0x32291e2820c0f282,0xf68338a0e30e244f,0x5f258af266228854,0x311242df0df20e07,0x500f0e020262e020,0xdf421121b8859af,0xfc0332e080e048ef,0x22630080085f895f,0x252424b1e24b234b,0x4d4f4b264b201103,0x6b2f28fb11df3948,0x324b0e2a2254b226,0xb0020e1203224422,0xb337b208f0e26224,0xf060b7f60b01f2f5,0xf6d0f1b10d3f10c7,0x108ce7f2e3f060c3,0xa05b10e01b1b50,0x91025f12311b31e1,0xaf003218f10066f0,0xb02f1b1b5b225512,0xf5b33aa1b5b7b0e1,0x25baf29c1b311303,0x230420bf2112b5f,0x30211822c5f0110,0x108262425b21121b,0x15b125b255b21101,0xb021e10826230021,0xf213af21e1b3f225,0x1159f12e5f252f0d,0x1e10300242201df2,0x31d5f20e1260b202,0x89311da0df335d8f,0x103023039340e133,0x4f335d6f1919901e,0x31123934006300a,0x3890e38b3358b31e,0xb011032343932cd3,0x30f393001c33531,0x32a31e0363831120,0x3323539343833a3,0x1312bb399011310,0x363839340300390,0xb4f250f5f090031e,0x3f4ba7f4f0df63a3,0x2583284b254b5331,0x18033484b4388338,0x4b1e2806f980080e,0x44b4b4aa3232884b,0xf5b1331b01103558,0x9f1b1b5b00220323,0x66841b5b43131002,0x3033fcb1b8d31e08,0xe5ff3f89f510071f,0xf0df01606f43f0b3,0x1143232856b53111,0x7b50b7b0080b3e04,0xe1913030227b10b5,0xb6b1daf011086681,0x3232f6f0b0b56b50,0x2b01100440118811,0x993230e22b52b51e,0x11046342babf6622,0xbbbf02c2c52c5aa0,0x400660e0eaf3232d,0x32853b50ac3e0411,0xe89384cc8942232,0x53b593b3b9011022,0x9e0f80e323239399,0x110244877f9fbf98,0x123395ab51b9ab90,0xe0866800986f0012,0x32324b8854b53361,0x1103384b244b40e,0x3230e24b54b54b4b,0x3101103440e82299,0x2205b5b55b51e5b0,0x800a1f5b0e093131,0x10060f30bc2e0866,0xf1b1040f6b3111bf,0x3af090eb010b0be4,0x56f0a611010e0401,0x92f101083f11d5f0,0x307cf885c01df500,0x84bf84811df42230,0x281b050511011011,0x884eb411b85bf323,0xe1081e10111b10b,0xf33020285e01df58,0x163f184911df412a,0x85eb580e1081e101,0x118cb04043232eb8,0x22a1a5656a110110,0xf46427f6a0f13030,0xa901e1060e1611b1,0x9434963230e2a565,0xaa5650116100622,0xe014140b600b3232,0xa56560ea0062e061,0xecf46437f6121233,0x63230e2a535a65e0,0x11063bf228b4648b,0x63232665f1515a60,0x880615e09b4649b,0xb1b4eb40d032321e,0xdf35f52e0a51510e,0xf84f396f3a611d01,0xe0a66a9a220df9e8,0x691e0363f9f39391,0x5e017f6]) b3Y b6z b6B rfl (by decide+kernel)
def b5O:=[[d2,c8,c9,b0,cP,h4],[d2,c8,c9,b0,cP,h4,b6],[d2,c8,c9,b0,jT,b6],[d2,c8,c9,b0,jU,b6],a6C,[d2,c8,c9,b0,h4,b6,cS],[d2,c8,c9,b0,h4,b6,i7],[d2,c8,c9,b0,0xffeeffeeffeeffee,b6],[d2,c8,c9,b0,y5,f3,b6],[d2,c8,c9,b0,uG,b6],[d2,c8,c9,b0,f3,b6,f1],[d2,c8,c9,b0,cQ,b6],d2::V2,d2::c8::c9::h4::vT,d2::c8::c9::f3::wA,a2p,d2::o4::K8,a2r]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7y:LevelN true b3B 6 b5O:=levelStep_fast (nl:=279) (nx:=b6D) (decHints b4r 419 [0x339961e363a33aa3,0xf8f303d31133d369,0x31e038396b0df335,0xe056f21310993340,0x220aa565a6aa0032,0xf46491f6066f3131,0x35a30062e061e0fc,0x229334960e3262a3,0x1b1065bf01131003,0xe3a663118bf10311,0x33667f3933434960,0x60b4f4f1b0113100,0xfcbeb5eb5cbeb061,0x41411e088323207,0x1960b87f405fbb3e,0x5359aa3611711df0,0x336391e312f3a33,0xb201fcaf2011310,0x801f26f80b01f9cf,0x8276f20b22bf21e1,0xaa95e180b9bf81e1,0x464626260e966a69,0x42f0b0e642446696,0xf0bc2f0ba6aa66aa,0x40606646460b96f1,0xf994f333b60b0400,0x3b83bcbf893bf11d,0x7d38393969f3bebf,0xf989e0f83bd3a5f3,0x72f80cf8bcf9621d,0x351e383e35aa993a,0x23396f1b33a93993,0xa66a2ba3cfa2af0f,0xb222f239fa531dfa,0x4f2631df290f2622,0xb731df2b53f662b0,0x610f64cf73f2]) b3Y b6z b6B rfl (by decide+kernel)
def b5B:=b5N++b5O
theorem c1D:LevelN true b3B 6 b5B:=LevelN_append b7x b7y
def c1S:=toC16 b5B
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1G:274=b5B.length:=by decide+kernel
def b5C:=[s1::a1n,a9k,a8x,a9l,a8w,a7U,e2::a1n,a7v,a9m,a7V,a8v,a9n,a7f,a7X,a7d,a6T,a7I,a7e,a6C,a6K,a9o,a7W,a8y,a7w]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1E:LevelN true b3B 7 b5C:=levelStep_fast (nl:=274) (nx:=c1S) (decHints b4r 1500 [0xe10e050e1a9f0e1,0xe19bf0e140e12bf,0xb27bec20e1611df,0x109d7bbd7b0b7b7b,0xf2cd20b2fc2ad00e,0xb1d0b06c0110031,0xe100e10d0011021f,0xdaf0e150e1bc0df0,0xe13bf0e11f0df0e1,0xf6b9c6b0e10e040,0x86bbc80b6b6b0b0,0xc10f80b7cac0b011,0x51f41f800e18c083,0x1100fd00e102d80b,0x1dfb9ff6fa5204c0,0xaf5c25571fa6d253,0x642b5d24bf70f420,0x6f121e6f0286f80f,0xba50f2ab2f60f20d,0x20ca82faa66a2ba2,0xf7d80f65c22b252f,0x662b40f292f28d30,0x662ffb2ba2f2b20f,0x50e0dc0df0e063c,0xe04af0e06f0df0e,0x3fa0e010040e05bf,0xa66adba2ca03fa2,0xbd2f33fdb0e043f0,0xe081f00f2f6613fd,0x5204c6e0e2f66db0,0xf24b1f0e42577277,0x26bf95d2b11df9a1,0x1e4720e720912190,0x920e4b1f4425e747,0x3f4e457f44929292,0x852e757d2f7c47f5,0xf91f87f0df87fa1f,0xdf081e490f445f77,0x1e41e7097f181c70,0x20fa3f83f81e47e7,0x63f21fa7f73f67f8,0xb3f93f84e490f0e4,0xe050e070e0e2f2d8,0xe0100d9f0e0eaf0,0xe70e0201df0e0abf,0x1e40e07001e71e41,0xc7f00c3ffbc1fd3f,0xfd2e042e01e40e0,0x3be3f3fc0dff7f53,0xbf38f94386fb0f35,0xf84408f991f35cf7,0xf3f13118f030afa0,0xf893b3b9d1f333b0,0x9e1f3b28f3b83b04,0x30f7db0f3a0f8393,0x4f14f8331f3f1f8d,0xf8c3f934f967f895,0xe00d0df0e0f2f844,0xe0901df0e010050,0xe05af0e0bbf0e04,0xab964fc0f3c8f31b,0x1e098f1ba8f1b91b,0xc2e0340f374f3939,0x84f0063f9b8f906,0x5525d0f50e094f2e,0xf29fa4f247727742,0x2c9f0b0df6d2e11d,0x552019f1216b0df0,0x39f2772772ce5d0f,0x9f02f2d1f50f2d4f,0x4fb4f5e764fc0f24,0xa4f8512f503f00fc,0x4799fae3f89f0dfa,0x50a181a080e542e7,0xe512f0e575e505f5,0x9df4fe4f8aa81e74,0xe0100a8a87e798f,0xe07c0df0e0af0df,0xe0f11df0e040e07,0x52e09e50e09c0df,0xe0e1f0c25f15f1e7,0x35f2e07001e70ad1,0x54bdf0dfe9f520e0,0x81e4b24b55f2a4f2,0x15f4b1af4b84b75f,0xc01dff9f4272f5c2,0x224fa0f844ba1f2,0xa0df124cf13af2af,0xb265f2ea0df009fd,0xf85c2e5fd5f85f4,0x84b95f874f2a5f2a,0xf8c5f8d3f4bb5f4b,0xf20050ff0df0e013,0xb5b1b02f21bbaff5,0xf00e4f1b7af1b5b1,0xe0e01df0e012e09a,0xe048f0e00cf0e040,0xf1f216f25b206f20,0x3f5b8af5b2e0aaf0,0xd0f5530e508c5e07,0xe505f5e5755d0f55,0x6f355f30e7375531,0xc3baff5f3b2f60fc,0x7ecf7734477c8f3e,0x6f3fafbf0df43fcf,0xef0dfe3f3bcfc2fa,0xbf0bf5e7031dd130,0x474477373723f9c1,0x1f1e47e75373570e,0x6f352f365f44343b,0x1df5e4b1f443fc30,0xcfccf22f3b01dfa0,0x1ed130d01df91f3d,0xf1b33fac36f26f03,0xcb1beb1bb4f1b0b,0x81b46f80050e0f0e,0xe0cb53f26fcb1e0,0xf56f80007f0621df,0x402cf1e00d1e0862,0xe066f008cb8bf800,0x2fbe52e076f1e012,0x675f1e71e512f551,0xa6f66af5e0df04f6,0xbdcc7af68f58f6d6,0xe53e740e744e7a8f,0x2f160cbf6bc646f0,0xd4f39f3c6f3a0613,0x3a6f35aa66a9a8b9,0x93925fa1cfa59fa5,0xf380f6e5fd5f85f3,0x3cd316fb0f24f3b0,0xf349a3f83f6b6f69,0xc1f996f9b7f94322,0xf610f656f80f72f6,0x3d42f13dbf0ebffb,0x70e47441e70361f1,0x9f69f7750e75754e,0xf695f457f1e41e77,0xdf7e0df54f14f6b6,0x88f78f5d622f68e0,0xf3e4b8f1d3cf8af,0xfdc68bf4e490f449,0x614d160f0f651f41,0xf1e72e0110509e50,0x19af028f82f1cf1a,0x7d8f2e12f0df100e,0x1072e141700e101e,0xf2e1711df143f00e,0xb1c949f33bb0e117,0x10110f4fbbccbb9b,0xf3a5f393989f2e15,0xcf92e0110aaf0392,0x141c7f00e10a7f93,0xdf181f00e10d7f2e,0x41e70e127f2e1811,0x2e151700e101e71e,0x34fa2f96fb5f1e47,0xf2e1caf184f00e10,0x66f3e0110401e4e8,0x37f2e1911df100e1,0xba9bac4fa1bfa0e1,0x15135f00e10a66a0,0xb47f36f0b6c0df2e,0x4f00e1044f66c5f0,0x60bf8f2e14f0df19,0x1410110b3f93f6dc,0x12e011076f0e7f2e,14]) b3Y c1D c1G rfl (by decide+kernel)
def c1T:=toC16 b5C
theorem c1H:24=b5C.length:=rfl
def c1C:=[a1n]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1F:LevelN true b3B 8 c1C:=levelStep_fast (nl:=24) (nx:=c1T) (decHints b4r 40 [0x1d5fd54575cd54c5,0xfed4ad7c4dd59c5,0xc4bd21fac3c0d6c0,0xf10f2dfc4bc4ec48,0x9d31]) b3Y c1E c1H rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c5p:LowN true b3F b3B 9:=lowSearch b3L c1F (by decide+kernel)
def b3D:=12303777061775854604
def b3M:=[0,1,2,3,4]
def b9l:L N3:=[(0,22,23),(1,0,2),(2,2,6),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem b3T:baseOK b3D b3M b9l=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c16:SliceProp true b3M b3D (6148914691236517205,6,[1,2,3,4],false):=mkSlice (w:=0) b3T b4w b6G (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c17:SliceProp true b3M b3D (17361641481138401520,6,[0,1,3,4],false):=mkSlice (w:=4) b3T b5J b8C (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c18:SliceProp true b3M b3D (14757395258967641292,5,[2,4,3,0],true):=mkSlice (w:=2) b3T b4i b6L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c19:SliceProp true b3M b3D (5787213827046133840,5,[1,3,4],false):=mkSlice (w:=4) b3T b4n b4G (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c2a:SliceProp true b3M b3D (71777214294589695,4,[4,0,1,2],false):=mkSlice (w:=0) b3T b4K b6m (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c2b:SliceProp true b3M b3D (1080880403494997760,3,[0,1,4],false):=mkSlice (w:=8) b3T b3H b3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c2c:SliceProp true b3M b3D (4919131752989213764,3,[4,2,3],true):=mkSlice (w:=2) b3T b3H b3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c2d:SliceProp true b3M b3D (361700864190383365,3,[1,4,3],false):=mkSlice (w:=0) b3T b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c2e:SliceProp true b3M b3D (13889313184910721216,3,[0,3,4],false):=mkSlice (w:=6) b3T b3H b3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c2f:SliceProp true b3M b3D (23925738098196565,3,[4,1,2],false):=mkSlice (w:=0) b3T b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8w:SliceProp true b3M b3D (17294086455919964160,3,[0,1,4],false):=mkSlice (w:=12) b3T b3H b3P (by decide+kernel)
def b6Y:L SliceD:=[(6148914691236517205,6,[1,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(14757395258967641292,5,[2,4,3,0],true),(5787213827046133840,5,[1,3,4],false),(71777214294589695,4,[4,0,1,2],false),(1080880403494997760,3,[0,1,4],false),(4919131752989213764,3,[4,2,3],true),(361700864190383365,3,[1,4,3],false),(13889313184910721216,3,[0,3,4],false),(23925738098196565,3,[4,1,2],false),(17294086455919964160,3,[0,1,4],false)]
set_option maxHeartbeats 0 in
theorem b8v:∀ s∈b6Y,SliceProp true b3M b3D s:=fun s h=>by unfold b6Y at h;rcases mc.mp h with rfl|h;exact c16;rcases mc.mp h with rfl|h;exact c17;rcases mc.mp h with rfl|h;exact c18;rcases mc.mp h with rfl|h;exact c19;rcases mc.mp h with rfl|h;exact c2a;rcases mc.mp h with rfl|h;exact c2b;rcases mc.mp h with rfl|h;exact c2c;rcases mc.mp h with rfl|h;exact c2d;rcases mc.mp h with rfl|h;exact c2e;rcases mc.mp h with rfl|h;exact c2f;rcases mc.mp h with rfl|h;exact b8w;cases h
def c5q:List (Nat×L N3):=[(4,[]),(5,[]),(2,[]),(3,[]),(9,[]),(7,[]),(2,[(2,1,3)]),(6,[]),(8,[]),(2,[(2,0,2)]),(0,[(2,0,3)]),(0,[(0,0,3)]),(0,[(3,2,3)]),(10,[]),(0,[(1,2,3)]),(3,[(0,0,1)]),(0,[(2,0,2)]),(3,[(2,0,2)]),(3,[(3,1,2)]),(1,[(0,2,3)]),(1,[(2,2,3)]),(1,[(0,2,3),(2,1,4)]),(1,[(0,1,3)]),(3,[(1,0,1)]),(3,[(2,1,2)]),(0,[(2,0,2),(1,4,3)]),(0,[(2,0,2),(3,4,3)])]
def b59:Tabs:=(c5q.map (mkCut true b6Y),[],[[]],[3,10,11,15,16,17,18,19,20,21,23,27,29,31],[1,7,13,22,26,28])
set_option maxHeartbeats 0 in
theorem c3L:TabsP true b3M b3D b59:=mkTabsP (cutsGood b8v (by decide+kernel)) (by decide+kernel)
def c3J:=[8,1024,2048,32768,65536,131072,262144,524288,1048576,2097152,8388608,134217728,536870912,2147483648]
def c3K:=[2,128,8192,4194304,67108864,268435456]
def c1U:=toC16 b59.cuts
def c1V:=toC16 (b59.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b4e:DagCfg true b3M b3D b9l b59 27 27 63 14 6 64 (ofL [18300341342965825,266305]) (ofL [1152921504606846975,16777215]) c3J c3K c1U c1V:=mkDagCfg b3T c3L (by decide+kernel)
def b4Z:L LN:=[[1,3,0,2,4,6,5,7,9,27,8,31,33,34,28,37],[10,11,12,15,17,29,30,39,13,14,32,35,38,41,43,45],[46,51,61,63,16,18,36,40,42,44,48,49,50,54,55,56],[57,58,59,60,62,19,20,21,47,52,53,65,71,22,23,24],[25,26,64,66,67,68,69,70,72,73,74,75,76,77]]
def b5D:=[[d2,c8,0xffc000c0ffc000c0,b6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1X:LevelN true b3D 3 b5D:=levelStep_fast (nl:=0) (nx:=[]) (decHints b4Z 0 []) b4e (LevelN_nil true b3D 2) rfl rfl (by decide+kernel)
def c2g:=toC16 b5D
theorem c12:1=b5D.length:=rfl
def b5E:=[s1::hL::D0,s1::l9::E0,[s1,d2,b0,jS,b6],s1::fK::E0,[r0,d2,c8,jS,b6],nQ::i6::l9::xE,hL::V4,hL::d2::G1,0xc0c0c000c0c0c0::eC::D0,0xc0cccc00c0cccc::i6::D0,eC::l9::xU,eC::d2::E0,i6::e4::l9::xE,i6::kZ::l9::xE,i6::l9::G1,i6::0x5555005055550050::yC,i6::fK::yC,oA::V4,e4::d2::fM::xE,oI::O3,0xc0ccc0c0c0ccc0c::K3,pI::V4,aY::l9::yB,0x50f000f050f000f0::V4,l9::lC::E0,l9::0x88cccccc88cccccc::xU,l9::0xa0f0f0f0a0f0f0f0::yC,l9::a0w,l9::c8::sF::vL,l9::V2,[l9,c8,b0,jS,b6],0x5555004455550044::I2,0x5555440055554400::I2,d2::0xcc0c0c0ccc0c0c0c::yC,d2::fM::s9::vL,d2::fM::G1,fL::Y0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1Y:LevelN true b3D 4 b5E:=levelStep_fast (nl:=1) (nx:=c2g) (decHints b4Z 9 [0xac94961676]) b4e c1X c12 rfl (by decide+kernel)
def c2h:=toC16 b5E
theorem c13:37=b5E.length:=rfl
def b5F:=[s1::s4::P3,s1::i6::K3,s1::a2Q,s1::d2::E0,s1::a4X,s1::a39,r0::e4::O3,r0::a2Q,r0::d2::Y0,nQ::a2Q,hL::K3,s4::a2Q,[s4,d2,c8,c9,s0,b6],eC::a1n,eC::P3,i6::e4::d2::xE,i6::V4,i6::d2::a0w,i6::d2::s9::yC,i6::d2::G1,[i6,d2,c8,b0,aS,b6],[i6,d2,c8,b0,b6,hF],oA::K3,e4::a2Q,e4::d2::s8::yR,pI::K3,aY::a1n,0x4444000044440000::a2Q,kZ::a2Q,l9::lC::I2,l9::fI::I2,l9::Y0,l9::a2B,l9::a21,l9::a2H,[l9,c8,c9,b0,mQ,b6],l9::a2q,lA::I2,d2::bX::a0i,d2::gO::I2,d2::a0w,d2::gR::I2,d2::r4::I2,d2::c8::sF::vL,d2::c8::c9::s0::wA,d2::a43,d2::a4a,[d2,c8,c9,b0,b6,bB],[d2,c8,b0,jS,b6],a39,a4Z]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1Z:LevelN true b3D 5 b5F:=levelStep_fast (nl:=37) (nx:=c2h) (decHints b4Z 249 [0xbbb13b792013c942,0xa9ab3b79b7331e19,0xd1eb07b5cbb126ba,0x60080fb40b0a18c3,0x2b11b02b981b6606,0x4b0e4cd0ccd1c103,0xac220ac004c0e022,0x2c11fbcc112d1bcb,0xe4242bd9d2b7c0cb,0x16002bc8600e22c0,0xcbec4228d0020dc,0x70d00e2fc4202280,0x51d16ccc7bfd1ed5,0xdfc13b51b5d1e16c,0x1142cec14b550d4,0xe8b801c32b0a00db,0xb104c9d87c3e02d1,0x5c400e2dd03d420d,0xd0106d150f01260f,0xd30f0e00e6227d14,0x5170b0e0aba010a5,0x40f8c14143c9b551,34]) b4e c1Y c13 rfl (by decide+kernel)
def c2i:=toC16 b5F
theorem c14:51=b5F.length:=rfl
def b5G:=[s1::a1n,a9k,a8x,i6::K3,a9l,a2Q,d2::Y0,a7f,a7X,a7I,a7w]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c10:LevelN true b3D 6 b5G:=levelStep_fast (nl:=51) (nx:=c2i) (decHints b4Z 368 [0xb115b5b11f5bfb1,0xb75b0e3200201103,0x30b90e3bb9b3ab75,0x112221f4223b9b0e,0xc0f0221122a0f232,0x2bd0c2b0e42400e2,0x4b0022109c01b2e,0x34d0f0e0f1e010e,0x93230203001c9c9c,0xc084b010100cb1e0,0x1e1dd0fc011090fe,0x4c20023c3e120102,0x7b0dc0205c283b8,0xb07b223e080f0301,0x202dc2e06cdb01d7,0xc9d3d1e14d552d1b,0x1c57d1e16d1e15db,0xc2e13c1e15ab58d5,0x1e31301101d2b8c7,0x1f003136d3e1001,0xbb2e3003a0a004b0,0xd424214200c000f3,0xf0e2ed0221122027,0x28b1e2320e3fd2f0,0x76b736b6b16b16c2,0x3e32002011030b8d,0x1e4221424c20f30b,0x2c2cc3232ad00f7c,0xd0e20d201212cb22,0xb02210f200e25c2a,0x70f0eb001018cebe,0x10f23e0300b0fdb0,0x220e02]) b4e c1Z c14 rfl (by decide+kernel)
def c2j:=toC16 b5G
theorem c15:11=b5G.length:=rfl
def c1W:=[a1n]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c11:LevelN true b3D 7 c1W:=levelStep_fast (nl:=11) (nx:=c2j) (decHints b4Z 29 [0xb31131b1fbbe1331,0x1bb1e13930c3ab32,0xb3b4bbc2e]) b4e c10 c15 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c5r:LowN true b3M b3D 8:=lowSearch b3T c11 (by decide+kernel)
def b4c:=47184510724842
def b4D:=[0,1,2,3,4]
def b9m:L N3:=[(0,0,1),(1,4,6),(2,2,6),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem b6a:baseOK b4c b4D b9m=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c2p:SliceProp true b4D b4c (14757395258967641292,4,[0,2,3,4],false):=mkSlice (w:=2) b6a b4I b6k (by decide+kernel)
def b6Z:L SliceD:=[(14757395258967641292,4,[0,2,3,4],false)]
theorem b8x:∀ s∈b6Z,SliceProp true b4D b4c s:=fun s h=>by unfold b6Z at h;rcases mc.mp h with rfl|h;exact c2p;cases h
def c5s:List (Nat×L N3):=[(0,[])]
def b6b:Tabs:=(c5s.map (mkCut true b6Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem c3O:TabsP true b4D b4c b6b:=mkTabsP (cutsGood b8x (by decide+kernel)) (by decide+kernel)
def c3M:=[2,8,32,64,128,512,2048,8192]
def c3N:=[1,4,16,256,1024,4096,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def c2k:=toC16 b6b.cuts
def c2l:=toC16 (b6b.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c2m:DagCfg true b4D b4c b9m b6b 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) c3M c3N c2k c2l:=mkDagCfg b6a c3O (by decide+kernel)
def c5u:L LN:=[[0]]
def c2n:=[a1n]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2o:LevelN true b4c 4 c2n:=levelStep_fast (nl:=0) (nx:=[]) (decHints c5u 1 [0]) c2m (LevelN_nil true b4c 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c5t:LowN true b4D b4c 5:=lowSearch b6a c2o (by decide+kernel)
def b4d:=16918030294899550954
def b4E:=[0,1,2,3,4]
def b9n:L N3:=[(0,0,1),(1,4,6),(2,2,6),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem b6c:baseOK b4d b4E b9n=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem c2v:SliceProp true b4E b4d (71777214294589695,4,[1,0,2,4],false):=mkSlice (w:=0) b6c b33 b4k (by decide+kernel)
def b60:L SliceD:=[(71777214294589695,4,[1,0,2,4],false)]
theorem b8y:∀ s∈b60,SliceProp true b4E b4d s:=fun s h=>by unfold b60 at h;rcases mc.mp h with rfl|h;exact c2v;cases h
def c5v:List (Nat×L N3):=[(0,[])]
def b6d:Tabs:=(c5v.map (mkCut true b60),[],[[]],[1,3,5,6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,2,4,8,10,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem c3R:TabsP true b4E b4d b6d:=mkTabsP (cutsGood b8y (by decide+kernel)) (by decide+kernel)
def c3P:=[2,8,32,64,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def c3Q:=[1,4,16,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def c2q:=toC16 b6d.cuts
def c2r:=toC16 (b6d.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem c2s:DagCfg true b4E b4d b9n b6d 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) c3P c3Q c2q c2r:=mkDagCfg b6c c3R (by decide+kernel)
def c5x:L LN:=[[0]]
def c2t:=[a1n]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2u:LevelN true b4d 4 c2t:=levelStep_fast (nl:=0) (nx:=[]) (decHints c5x 1 [0]) c2s (LevelN_nil true b4d 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c5w:LowN true b4E b4d 5:=lowSearch b6c c2u (by decide+kernel)
def b3w:=17279748776509033472
def b3x:=[0,1,2,3,4,5]
def b7z:L N3:=[(0,32,33),(1,8,10),(2,16,20),(3,2,10),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem b3y:baseOK b3w b3x b7z=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem b8M:SliceProp true b3x b3w (12297829382473034410,9,[1,5,3,4,2],false):=mkSlice (w:=1) b3y b3L c5p (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8N:SliceProp true b3x b3w (3689348814741910323,8,[5,3,0,4,2],false):=mkSlice (w:=0) b3y b3G c5l (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8O:SliceProp true b3x b3w (71777214294589695,8,[1,5,0,2,4],false):=mkSlice (w:=0) b3y b3T c5r (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8P:SliceProp true b3x b3w (18446744069414584320,7,[0,4,2,3,1],true):=mkSlice (w:=32) b3y b4q c5j (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8Q:SliceProp true b3x b3w (1085102592571150095,7,[3,4,1,5,0],false):=mkSlice (w:=0) b3y b34 c48 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8R:SliceProp true b3x b3w (17361641481138401520,6,[1,5,3,0,4],false):=mkSlice (w:=4) b3y b50 c5a (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8S:SliceProp true b3x b3w (2459565876494606882,6,[5,3,4,2],false):=mkSlice (w:=1) b3y b5H b8z (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8T:SliceProp true b3x b3w (47851476196393130,6,[1,2,5,4],false):=mkSlice (w:=1) b3y b5J b8C (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8U:SliceProp true b3x b3w (14355442858917939,6,[5,0,2,4],false):=mkSlice (w:=0) b3y b4w b6G (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b8V:SliceProp true b3x b3w (6148914691236517205,6,[1,5,3,4,2],false):=mkSlice (w:=0) b3y b4b c5n (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7D:SliceProp true b3x b3w (18374966859414961920,5,[1,5,0,4,2],false):=mkSlice (w:=8) b3y b6S c5g (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7E:SliceProp true b3x b3w (281470681808895,5,[5,3,1,2,0],false):=mkSlice (w:=0) b3y b6c c5w (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7F:SliceProp true b3x b3w (18446462603027742720,5,[2,0,5,3,1],true):=mkSlice (w:=16) b3y b6a c5t (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7G:SliceProp true b3x b3w (723401728380766730,5,[3,4,1,5],false):=mkSlice (w:=1) b3y b32 b4u (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7H:SliceProp true b3x b3w (11574427654092267680,5,[1,5,3,4],false):=mkSlice (w:=5) b3y b32 b4u (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7I:SliceProp true b3x b3w (3689348813882916864,5,[4,2,0,3],true):=mkSlice (w:=32) b3y b4f b6I (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7J:SliceProp true b3x b3w (71777214277877760,5,[0,4,2,1],true):=mkSlice (w:=32) b3y b4i b6L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7K:SliceProp true b3x b3w (9570295239278626,5,[2,5,4],false):=mkSlice (w:=1) b3y b4n b4G (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7L:SliceProp true b3x b3w (1431655765,4,[1,4,3,2],false):=mkSlice (w:=0) b3y b33 b4k (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7M:SliceProp true b3x b3w (5787213827046133840,4,[1,5,3,4],false):=mkSlice (w:=4) b3y b68 c4C (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7N:SliceProp true b3x b3w (217020518514230019,4,[3,4,5,0],false):=mkSlice (w:=0) b3y b4m b5X (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7O:SliceProp true b3x b3w (6124988953138320640,4,[1,5,4,2],false):=mkSlice (w:=8) b3y b5S b84 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7P:SliceProp true b3x b3w (3674993371882992384,4,[5,0,4,2],false):=mkSlice (w:=8) b3y b4K b6m (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7Q:SliceProp true b3x b3w (4222189076152335,4,[4,1,5,0],false):=mkSlice (w:=0) b3y b4K b6m (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7R:SliceProp true b3x b3w (187647121205930,4,[3,5,2,1],false):=mkSlice (w:=1) b3y b65 c4n (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7S:SliceProp true b3x b3w (12297641735351828480,4,[2,5,3,1],true):=mkSlice (w:=17) b3y b4I b6k (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7T:SliceProp true b3x b3w (3689292520605548544,4,[2,0,5,3],true):=mkSlice (w:=16) b3y b4W b87 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7U:SliceProp true b3x b3w (16557098929935,4,[3,5,1,0],false):=mkSlice (w:=0) b3y b33 b4k (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7V:SliceProp true b3x b3w (2863311530,4,[1,4,3,2],false):=mkSlice (w:=1) b3y b33 b4k (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7W:SliceProp true b3x b3w (12297829379609722880,4,[3,1,2,4],false):=mkSlice (w:=33) b3y b6p b8B (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7X:SliceProp true b3x b3w (18446462598732840960,4,[2,0,3,1],true):=mkSlice (w:=48) b3y b4I b6k (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7Y:SliceProp true b3x b3w (4785147619639313,3,[5,4,2],false):=mkSlice (w:=0) b3y b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b7Z:SliceProp true b3x b3w (22518341739479120,3,[1,5,4],false):=mkSlice (w:=4) b3y b3H b3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b70:SliceProp true b3x b3w (144680345676153346,3,[3,4,5],false):=mkSlice (w:=1) b3y b3H b3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b71:SliceProp true b3x b3w (1224997790627664128,3,[5,4,2],false):=mkSlice (w:=8) b3y b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b72:SliceProp true b3x b3w (45036683478958240,3,[1,5,4],false):=mkSlice (w:=5) b3y b3H b3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b73:SliceProp true b3x b3w (844437815230467,3,[4,5,0],false):=mkSlice (w:=0) b3y b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b74:SliceProp true b3x b3w (2459528347070365696,3,[2,5,3],true):=mkSlice (w:=17) b3y b3N b3Q (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b75:SliceProp true b3x b3w (47851476185251840,3,[1,2,4],false):=mkSlice (w:=33) b3y b3H b3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b76:SliceProp true b3x b3w (14355442855575552,3,[4,0,2],true):=mkSlice (w:=32) b3y b3H b3P (by decide+kernel)
set_option maxHeartbeats 0 in
theorem b77:SliceProp true b3x b3w (3689292519746568192,3,[2,0,3],true):=mkSlice (w:=48) b3y b3N b3Q (by decide+kernel)
def b6s:L SliceD:=[(12297829382473034410,9,[1,5,3,4,2],false),(3689348814741910323,8,[5,3,0,4,2],false),(71777214294589695,8,[1,5,0,2,4],false),(18446744069414584320,7,[0,4,2,3,1],true),(1085102592571150095,7,[3,4,1,5,0],false),(17361641481138401520,6,[1,5,3,0,4],false),(2459565876494606882,6,[5,3,4,2],false),(47851476196393130,6,[1,2,5,4],false),(14355442858917939,6,[5,0,2,4],false),(6148914691236517205,6,[1,5,3,4,2],false),(18374966859414961920,5,[1,5,0,4,2],false),(281470681808895,5,[5,3,1,2,0],false),(18446462603027742720,5,[2,0,5,3,1],true),(723401728380766730,5,[3,4,1,5],false),(11574427654092267680,5,[1,5,3,4],false),(3689348813882916864,5,[4,2,0,3],true),(71777214277877760,5,[0,4,2,1],true),(9570295239278626,5,[2,5,4],false),(1431655765,4,[1,4,3,2],false),(5787213827046133840,4,[1,5,3,4],false),(217020518514230019,4,[3,4,5,0],false),(6124988953138320640,4,[1,5,4,2],false),(3674993371882992384,4,[5,0,4,2],false),(4222189076152335,4,[4,1,5,0],false),(187647121205930,4,[3,5,2,1],false),(12297641735351828480,4,[2,5,3,1],true),(3689292520605548544,4,[2,0,5,3],true),(16557098929935,4,[3,5,1,0],false),(2863311530,4,[1,4,3,2],false),(12297829379609722880,4,[3,1,2,4],false),(18446462598732840960,4,[2,0,3,1],true),(4785147619639313,3,[5,4,2],false),(22518341739479120,3,[1,5,4],false),(144680345676153346,3,[3,4,5],false),(1224997790627664128,3,[5,4,2],false),(45036683478958240,3,[1,5,4],false),(844437815230467,3,[4,5,0],false),(2459528347070365696,3,[2,5,3],true),(47851476185251840,3,[1,2,4],false),(14355442855575552,3,[4,0,2],true),(3689292519746568192,3,[2,0,3],true)]
set_option maxHeartbeats 0 in
theorem b7A:∀ s∈b6s,SliceProp true b3x b3w s:=fun s h=>by unfold b6s at h;rcases mc.mp h with rfl|h;exact b8M;rcases mc.mp h with rfl|h;exact b8N;rcases mc.mp h with rfl|h;exact b8O;rcases mc.mp h with rfl|h;exact b8P;rcases mc.mp h with rfl|h;exact b8Q;rcases mc.mp h with rfl|h;exact b8R;rcases mc.mp h with rfl|h;exact b8S;rcases mc.mp h with rfl|h;exact b8T;rcases mc.mp h with rfl|h;exact b8U;rcases mc.mp h with rfl|h;exact b8V;rcases mc.mp h with rfl|h;exact b7D;rcases mc.mp h with rfl|h;exact b7E;rcases mc.mp h with rfl|h;exact b7F;rcases mc.mp h with rfl|h;exact b7G;rcases mc.mp h with rfl|h;exact b7H;rcases mc.mp h with rfl|h;exact b7I;rcases mc.mp h with rfl|h;exact b7J;rcases mc.mp h with rfl|h;exact b7K;rcases mc.mp h with rfl|h;exact b7L;rcases mc.mp h with rfl|h;exact b7M;rcases mc.mp h with rfl|h;exact b7N;rcases mc.mp h with rfl|h;exact b7O;rcases mc.mp h with rfl|h;exact b7P;rcases mc.mp h with rfl|h;exact b7Q;rcases mc.mp h with rfl|h;exact b7R;rcases mc.mp h with rfl|h;exact b7S;rcases mc.mp h with rfl|h;exact b7T;rcases mc.mp h with rfl|h;exact b7U;rcases mc.mp h with rfl|h;exact b7V;rcases mc.mp h with rfl|h;exact b7W;rcases mc.mp h with rfl|h;exact b7X;rcases mc.mp h with rfl|h;exact b7Y;rcases mc.mp h with rfl|h;exact b7Z;rcases mc.mp h with rfl|h;exact b70;rcases mc.mp h with rfl|h;exact b71;rcases mc.mp h with rfl|h;exact b72;rcases mc.mp h with rfl|h;exact b73;rcases mc.mp h with rfl|h;exact b74;rcases mc.mp h with rfl|h;exact b75;rcases mc.mp h with rfl|h;exact b76;rcases mc.mp h with rfl|h;exact b77;cases h
def c4O:List (Nat×L N3):=[(5,[]),(3,[]),(18,[]),(15,[]),(10,[]),(4,[]),(8,[]),(12,[]),(16,[]),(14,[]),(11,[]),(9,[]),(1,[]),(30,[]),(2,[]),(21,[]),(13,[]),(26,[]),(17,[]),(27,[]),(0,[]),(29,[]),(22,[]),(25,[]),(19,[]),(40,[]),(32,[]),(20,[]),(23,[]),(24,[]),(37,[]),(34,[]),(4,[(0,3,4)]),(38,[]),(3,[(2,1,2)]),(36,[]),(3,[(0,1,2)]),(1,[(2,3,4)]),(31,[]),(15,[(0,0,1)]),(4,[(1,1,2)]),(4,[(3,1,3),(0,3,4)]),(8,[(2,0,3)]),(1,[(2,0,3)]),(4,[(3,1,3)]),(8,[(3,2,3)]),(9,[(1,1,3)]),(16,[(2,1,3)]),(4,[(1,0,1)]),(4,[(1,1,3)]),(3,[(2,1,4)]),(4,[(3,1,3),(1,5,2)]),(33,[]),(2,[(3,3,4)]),(2,[(2,1,4)]),(1,[(2,0,4)]),(4,[(1,1,3),(0,3,4)]),(1,[(0,0,3)]),(4,[(1,0,1),(3,2,5)]),(4,[(3,0,3)]),(1,[(0,3,4)]),(2,[(0,3,4)]),(39,[]),(2,[(0,1,4)]),(4,[(1,2,3)]),(1,[(0,0,2)]),(16,[(2,0,2)]),(28,[]),(0,[(2,1,3)]),(17,[(2,1,2)]),(9,[(0,3,4)]),(4,[(1,0,3)]),(1,[(2,0,3),(0,0,2)]),(0,[(3,3,1),(1,5,0)]),(8,[(2,0,2)]),(1,[(1,3,4)]),(0,[(0,1,3)]),(2,[(2,1,3)]),(2,[(3,0,4)]),(4,[(3,2,3)]),(2,[(3,4,1),(1,5,0)]),(1,[(0,0,4)]),(17,[(3,0,2)]),(35,[]),(1,[(3,4,0),(3,5,3)]),(2,[(1,3,4)]),(2,[(2,1,4),(0,1,2)]),(0,[(1,1,3)]),(1,[(3,3,0),(1,5,4)]),(2,[(2,3,4)]),(1,[(2,0,3),(2,3,4)]),(0,[(3,1,3)]),(2,[(0,1,2)]),(2,[(0,1,3)]),(1,[(0,3,4),(0,0,2)]),(1,[(3,4,3),(3,5,0)]),(0,[(2,1,3),(2,3,4)]),(1,[(2,3,4),(0,0,2)]),(1,[(3,3,4)]),(1,[(0,2,0),(3,5,3)]),(2,[(0,3,4),(3,0,4)]),(2,[(3,3,4),(3,0,4)]),(4,[(1,2,3),(3,0,5)]),(8,[(0,0,3)]),(0,[(2,3,4)]),(0,[(2,3,1),(1,5,2)]),(1,[(2,0,4),(0,3,4)]),(0,[(2,1,4)]),(17,[(3,0,1)]),(2,[(0,3,4),(0,1,2)]),(2,[(3,3,1),(3,5,4)]),(0,[(1,3,4)]),(8,[(1,2,3)]),(17,[(0,0,2)]),(3,[(0,0,1)]),(0,[(0,3,4)]),(0,[(1,2,3)]),(3,[(2,0,2)]),(6,[(0,0,2)]),(17,[(0,0,1)]),(0,[(1,2,3),(3,0,5)]),(0,[(2,1,3),(0,3,4)]),(0,[(3,1,3),(2,1,3)]),(1,[(0,2,0),(1,5,4)]),(1,[(0,4,3),(3,5,0)]),(1,[(2,3,4),(2,0,4)]),(3,[(2,1,2),(2,1,4)]),(1,[(0,2,0),(3,5,3),(3,3,0)]),(0,[(0,1,4)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(3,2,3)]),(0,[(3,3,4)]),(3,[(0,0,2)]),(1,[(2,3,4),(0,0,4)]),(2,[(0,3,4),(3,5,1)]),(2,[(3,3,4),(0,1,3)]),(2,[(3,3,4),(3,5,1)]),(2,[(0,2,1),(3,4,1),(1,6,0)]),(17,[(0,1,2)]),(1,[(0,4,0),(3,5,3)]),(0,[(1,0,4)]),(1,[(2,0,1)]),(0,[(1,1,4),(2,1,3)]),(0,[(2,1,3),(3,0,4)]),(0,[(2,1,4),(0,3,4)]),(0,[(2,3,4),(0,1,4)]),(0,[(3,4,1),(3,5,3)]),(0,[(3,4,3),(1,5,0)]),(1,[(3,4,0),(1,5,3)]),(0,[(2,1,2)]),(0,[(3,0,1)]),(17,[(2,0,2)]),(0,[(1,0,1),(2,1,3)]),(0,[(2,1,3),(3,2,3)]),(0,[(3,4,1),(1,5,0)]),(1,[(0,2,0),(2,5,1)]),(2,[(2,3,4),(0,1,2)]),(2,[(3,3,1),(1,5,4)]),(3,[(0,0,1),(1,5,2)]),(4,[(1,2,3),(0,4,5)]),(4,[(1,3,0),(0,4,5)]),(0,[(1,1,2)]),(0,[(1,2,4)]),(0,[(3,0,4)]),(17,[(1,0,2)]),(0,[(2,1,3),(1,0,4)]),(1,[(2,4,3),(3,5,2)]),(2,[(0,1,3),(3,0,4)]),(2,[(0,3,1),(3,5,4)]),(2,[(2,1,3),(0,3,4)]),(2,[(2,3,4),(3,5,2)]),(2,[(3,0,4),(0,5,3)]),(4,[(1,1,3),(0,4,5)]),(1,[(0,2,0),(0,4,3),(3,6,0)]),(0,[(1,0,1)]),(0,[(1,1,4)]),(0,[(3,1,4)]),(0,[(3,2,4)]),(6,[(3,0,2)]),(0,[(0,3,1),(1,0,5)]),(0,[(0,4,1),(3,5,3)]),(0,[(1,0,4),(0,1,4)]),(0,[(1,1,2),(2,1,3)]),(0,[(1,2,4),(0,3,4)]),(0,[(3,1,4),(2,1,3)]),(0,[(3,3,1),(1,5,2)]),(0,[(3,4,1),(1,5,3)]),(2,[(2,1,3),(3,0,4)]),(2,[(3,0,4),(2,5,3)]),(1,[(0,2,0),(3,4,3),(3,6,0)]),(2,[(0,2,1),(0,3,4),(3,6,1)]),(0,[(0,4,3),(1,0,5)]),(0,[(1,0,3),(2,1,4)]),(0,[(1,1,3),(0,1,3)]),(0,[(1,1,3),(0,3,4)]),(0,[(1,3,4),(0,3,4)]),(0,[(2,1,3),(1,2,4)]),(0,[(2,1,3),(3,2,4)]),(0,[(2,1,4),(3,0,3)]),(0,[(2,1,4),(3,0,4)]),(1,[(0,2,0),(3,5,4)]),(2,[(0,2,1),(1,5,3)]),(2,[(2,3,4),(3,3,4)]),(2,[(3,0,4),(0,1,2)]),(3,[(0,0,1),(3,5,2)]),(4,[(0,4,3),(1,5,0)]),(1,[(2,0,3),(2,3,4),(0,0,2)]),(15,[(2,2,3)]),(17,[(1,1,2)]),(17,[(3,1,2)]),(0,[(0,4,1),(1,0,5)]),(0,[(1,0,1),(3,2,5)]),(0,[(1,0,3),(0,3,4)]),(0,[(1,0,3),(0,4,5)]),(0,[(1,0,3),(2,3,4)]),(0,[(1,0,3),(3,4,5)]),(0,[(1,0,4),(0,5,3)]),(0,[(1,1,3),(1,0,4)]),(0,[(1,1,3),(2,3,4)]),(0,[(1,2,3),(0,3,4)]),(0,[(2,1,3),(0,1,3)]),(0,[(3,1,3),(1,0,4)]),(0,[(3,3,1),(1,5,4)]),(0,[(3,3,1),(3,5,0)]),(0,[(3,3,1),(3,5,4)]),(0,[(3,3,4),(2,3,4)]),(1,[(0,0,3),(2,3,4)]),(1,[(2,0,1),(2,3,4)]),(1,[(3,4,3),(0,5,0)]),(4,[(3,2,3),(1,5,1)]),(9,[(1,1,3),(0,3,4)]),(0,[(0,4,3),(1,4,3),(3,5,6)]),(1,[(0,2,0),(2,5,1),(3,3,0)]),(2,[(0,2,1),(1,5,3),(3,4,1)]),(2,[(2,2,3)]),(6,[(1,0,3)]),(0,[(0,1,3),(3,0,4)]),(0,[(0,1,4),(3,0,3)]),(0,[(0,3,4),(3,0,1)]),(0,[(0,4,1),(1,5,3)]),(0,[(1,0,1),(2,3,4)]),(0,[(1,0,1),(3,0,3)]),(0,[(1,0,3),(0,1,4)]),(0,[(1,1,3),(3,0,4)]),(0,[(1,1,3),(3,4,5)]),(0,[(1,2,3),(0,4,5)]),(0,[(1,2,3),(2,1,4)]),(0,[(1,2,3),(2,3,4)]),(0,[(1,3,1),(0,4,5)]),(0,[(1,3,4),(3,0,4)]),(0,[(2,1,2),(0,3,4)]),(0,[(2,3,1),(1,5,0)]),(0,[(3,0,4),(3,5,3)]),(0,[(3,1,3),(1,0,3)]),(0,[(3,1,3),(3,0,4)]),(0,[(3,2,3),(3,5,1)]),(1,[(2,0,1),(0,3,4)]),(4,[(0,4,3),(2,5,0)]),(0,[(3,0,4),(3,3,1),(1,6,5)]),(0,[(3,0,4),(3,5,3),(3,3,1)]),(0,[(3,4,1),(1,2,3),(3,5,6)]),(0,[(3,4,1),(3,5,3),(1,2,3)]),(2,[(0,2,1),(1,5,3),(2,3,4)]),(17,[(1,0,1)]),(0,[(0,1,3),(1,0,4)]),(0,[(0,4,3),(3,5,1)]),(0,[(1,0,1),(0,3,4)]),(0,[(1,0,3),(3,0,3)]),(0,[(1,1,2),(0,3,4)]),(0,[(1,1,2),(2,3,4)]),(0,[(1,1,3),(1,2,4)]),(0,[(1,1,3),(2,1,3)]),(0,[(1,1,3),(3,0,1)]),(0,[(1,1,3),(3,2,3)]),(0,[(1,2,1),(3,3,5)]),(0,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(2,1,2)]),(0,[(1,2,3),(3,2,3)]),(0,[(1,4,2),(0,5,3)]),(0,[(1,4,2),(2,5,3)]),(0,[(2,1,2),(2,3,4)]),(0,[(2,1,3),(3,0,1)]),(0,[(2,3,4),(3,0,1)]),(0,[(2,4,3),(1,5,0)]),(0,[(3,0,3),(3,5,1)]),(0,[(3,0,4),(3,5,1)]),(0,[(3,1,3),(1,2,3)]),(0,[(3,1,3),(1,2,4)]),(0,[(3,1,3),(3,3,4)]),(0,[(3,2,3),(2,1,4)]),(0,[(3,3,4),(1,0,4)]),(0,[(3,3,4),(2,1,2)]),(0,[(3,4,1),(1,5,2)]),(0,[(3,4,3),(3,5,1)]),(2,[(0,2,1),(2,5,3)]),(2,[(2,1,4),(0,1,4)]),(2,[(2,2,3),(3,3,4)]),(4,[(1,0,3),(3,2,5)]),(0,[(0,3,1),(1,3,1),(3,5,6)]),(0,[(0,4,1),(1,2,3),(3,5,6)]),(0,[(0,4,1),(3,5,3),(1,6,0)]),(0,[(0,4,3),(1,0,5),(3,4,1)]),(0,[(0,4,3),(3,4,1),(1,6,2)]),(0,[(1,0,3),(3,4,1),(3,6,5)]),(0,[(1,0,4),(0,5,3),(1,3,1)]),(0,[(1,0,4),(3,3,1),(1,6,0)]),(0,[(3,0,1),(3,4,3),(1,6,0)]),(0,[(3,0,3),(3,4,1),(1,6,0)]),(0,[(3,0,4),(3,5,3),(3,4,1)]),(0,[(3,3,1),(1,5,0),(1,5,2)]),(0,[(3,3,1),(1,5,0),(1,6,4)]),(0,[(3,3,1),(3,5,0),(1,5,4)]),(0,[(3,4,1),(1,2,3),(3,0,6)]),(0,[(3,4,1),(3,5,3),(1,0,6)]),(0,[(3,4,3),(1,2,1),(3,5,6)]),(0,[(3,4,3),(1,2,3),(3,0,6)]),(0,[(3,4,3),(1,5,0),(0,4,1)]),(0,[(3,4,3),(3,3,1),(1,6,0)]),(2,[(0,2,1),(2,5,3),(0,3,4)]),(2,[(0,2,1),(2,5,3),(3,4,1)]),(2,[(0,3,4),(1,3,4),(3,5,6)]),(17,[(2,0,1)]),(18,[(2,0,2)]),(0,[(0,3,1),(1,2,5)]),(0,[(0,4,1),(1,5,2)]),(0,[(0,4,3),(1,5,2)]),(0,[(1,0,1),(0,1,4)]),(0,[(1,0,1),(3,3,4)]),(0,[(1,0,1),(3,3,5)]),(0,[(1,0,3),(0,5,1)]),(0,[(1,0,3),(2,5,1)]),(0,[(1,0,4),(2,5,3)]),(0,[(1,1,2),(3,3,4)]),(0,[(1,1,3),(3,2,4)]),(0,[(1,2,3),(0,5,1)]),(0,[(1,2,3),(2,5,1)]),(0,[(1,2,3),(3,4,5)]),(0,[(1,3,1),(3,0,5)]),(0,[(1,4,1),(0,3,5)]),(0,[(1,4,3),(3,0,5)]),(0,[(2,4,1),(1,5,0)]),(0,[(2,4,1),(3,5,3)]),(0,[(2,4,2),(3,5,1)]),(0,[(2,4,3),(3,5,1)]),(0,[(3,0,1),(1,5,3)]),(0,[(3,0,4),(1,5,3)]),(0,[(3,1,3),(2,1,4)]),(0,[(3,1,3),(3,2,4)]),(0,[(3,1,4),(1,0,3)]),(0,[(3,1,4),(1,2,3)]),(0,[(3,2,1),(1,5,3)]),(0,[(3,2,3),(0,1,4)]),(0,[(3,2,3),(1,5,1)]),(0,[(3,2,3),(3,5,4)]),(0,[(3,2,4),(2,3,4)]),(0,[(3,3,4),(3,2,3)]),(0,[(3,4,3),(1,5,2)]),(1,[(2,4,3),(1,5,1)]),(2,[(0,3,1),(1,5,4)]),(2,[(1,3,4),(0,3,4)]),(2,[(1,3,4),(3,0,5)]),(2,[(2,3,4),(1,5,0)]),(2,[(2,3,4),(3,5,1)]),(2,[(3,3,2),(3,5,1)]),(0,[(0,4,1),(1,2,3),(3,0,6)]),(0,[(0,4,3),(1,2,1),(3,5,6)]),(0,[(0,4,3),(1,2,3),(3,0,6)]),(0,[(0,4,3),(1,3,1),(3,5,6)]),(0,[(0,4,3),(3,3,1),(1,6,0)]),(0,[(0,4,3),(3,3,1),(1,6,5)]),(0,[(1,0,1),(3,4,3),(3,2,5)]),(0,[(1,0,1),(3,4,3),(3,3,5)]),(0,[(1,0,1),(3,4,3),(3,6,5)]),(0,[(1,0,3),(0,4,1),(3,6,3)]),(0,[(1,0,3),(0,4,1),(3,6,5)]),(0,[(1,1,2),(3,3,1),(1,6,0)]),(0,[(3,0,3),(0,4,1),(1,0,6)]),(0,[(3,0,4),(1,3,1),(3,5,6)]),(0,[(3,0,4),(2,3,1),(1,6,0)]),(0,[(3,0,4),(3,3,1),(1,6,0)]),(0,[(3,3,1),(1,5,0),(3,6,4)]),(0,[(3,4,1),(1,5,3),(3,2,3)]),(0,[(3,4,1),(1,5,3),(3,2,6)]),(0,[(3,4,3),(0,4,1),(1,6,2)]),(1,[(0,2,0),(2,5,1),(3,5,3)]),(1,[(0,2,0),(3,5,4),(2,5,1)]),(1,[(3,4,3),(3,5,0),(3,1,0)]),(2,[(0,2,1),(2,3,4),(1,6,0)]),(2,[(0,2,1),(3,0,4),(3,6,1)]),(2,[(2,1,4),(3,0,4),(0,1,2)]),(2,[(2,3,4),(3,5,2),(3,6,1)]),(2,[(3,0,4),(0,3,1),(3,6,4)]),(3,[(2,0,3)]),(13,[(2,1,2)]),(0,[(0,1,3),(1,2,4)]),(0,[(0,1,3),(3,2,4)]),(0,[(0,1,4),(3,0,1)]),(0,[(1,0,1),(0,3,5)]),(0,[(1,0,1),(1,3,4)]),(0,[(1,0,3),(0,1,3)]),(0,[(1,0,3),(3,5,1)]),(0,[(1,0,4),(0,5,1)]),(0,[(1,1,2),(1,3,4)]),(0,[(1,1,2),(2,1,4)]),(0,[(1,1,3),(0,1,4)]),(0,[(1,1,3),(2,1,4)]),(0,[(1,1,4),(1,0,3)]),(0,[(1,1,4),(1,2,3)]),(0,[(1,1,4),(3,0,3)]),(0,[(1,2,1),(0,3,5)]),(0,[(1,2,3),(0,1,3)]),(0,[(1,2,3),(3,5,1)]),(0,[(1,3,4),(2,1,2)]),(0,[(1,3,4),(3,2,3)]),(0,[(1,4,1),(3,0,5)]),(0,[(1,4,1),(3,3,5)]),(0,[(1,4,2),(0,5,1)]),(0,[(1,4,3),(0,5,1)]),(0,[(1,4,3),(3,2,5)]),(0,[(2,4,1),(1,5,3)]),(0,[(2,4,2),(1,5,3)]),(0,[(2,4,2),(3,5,3)]),(0,[(2,4,3),(1,5,2)]),(0,[(3,0,1),(3,5,3)]),(0,[(3,0,3),(0,5,1)]),(0,[(3,1,3),(0,1,4)]),(0,[(3,1,3),(1,3,4)]),(0,[(3,1,4),(3,0,3)]),(0,[(3,1,4),(3,2,3)]),(0,[(3,2,1),(3,5,3)]),(0,[(3,2,3),(0,5,1)]),(0,[(3,2,3),(1,5,4)]),(0,[(3,3,4),(3,0,1)]),(2,[(0,1,4),(3,0,4)]),(2,[(1,3,4),(0,5,1)]),(2,[(1,3,4),(3,0,4)]),(2,[(2,1,4),(2,1,3)]),(2,[(2,1,4),(3,0,4)]),(2,[(2,3,4),(3,0,4)]),(2,[(3,0,4),(0,5,1)]),(2,[(3,0,4),(1,5,3)]),(2,[(3,0,4),(3,5,1)]),(2,[(3,0,4),(3,5,3)]),(7,[(0,1,3),(3,4,2)]),(8,[(3,2,0),(1,4,3)]),(8,[(3,2,0),(3,4,3)]),(17,[(1,2,1),(0,0,3)]),(0,[(0,4,1),(1,5,2),(3,2,3)]),(0,[(0,4,1),(1,5,3),(3,2,6)]),(0,[(0,4,1),(3,2,3),(1,6,5)]),(0,[(0,4,1),(3,5,3),(1,6,2)]),(0,[(0,4,3),(1,4,3),(3,2,6)]),(0,[(0,4,3),(1,5,2),(3,2,1)]),(0,[(0,4,3),(3,5,1),(1,6,0)]),(0,[(0,4,3),(3,5,1),(1,6,2)]),(0,[(1,0,1),(0,1,4),(3,0,3)]),(0,[(1,0,1),(0,4,3),(3,2,5)]),(0,[(1,0,1),(0,4,3),(3,6,5)]),(0,[(1,0,1),(2,3,4),(0,1,4)]),(0,[(1,0,1),(2,4,3),(1,6,0)]),(0,[(1,1,4),(3,3,1),(1,6,0)]),(0,[(1,2,3),(3,0,5),(0,4,5)]),(0,[(1,2,3),(3,0,5),(0,6,4)]),(0,[(1,2,3),(3,0,5),(2,5,1)]),(0,[(1,2,3),(3,0,5),(2,6,4)]),(0,[(1,2,3),(3,0,5),(3,4,5)]),(0,[(1,2,3),(3,5,1),(1,6,0)]),(0,[(1,4,2),(0,4,3),(0,5,1)]),(0,[(1,4,2),(3,3,1),(1,6,0)]),(0,[(1,4,2),(3,3,1),(1,6,2)]),(0,[(1,4,2),(3,3,1),(3,6,5)]),(0,[(2,1,3),(3,1,3),(1,6,2)]),(0,[(2,1,4),(3,1,3),(1,5,6)]),(0,[(2,1,4),(3,1,3),(1,6,2)]),(0,[(2,3,4),(0,1,4),(3,0,1)]),(0,[(2,4,1),(3,5,3),(1,2,3)]),(0,[(2,4,2),(3,3,1),(1,6,0)]),(0,[(2,4,2),(3,5,1),(1,3,1)]),(0,[(2,4,3),(1,5,2),(3,4,3)]),(0,[(3,0,1),(1,5,3),(0,4,3)]),(0,[(3,0,4),(2,3,1),(1,6,5)]),(0,[(3,2,3),(1,3,1),(0,4,6)]),(0,[(3,2,3),(3,3,1),(1,6,0)]),(0,[(3,3,1),(1,5,0),(1,5,4)]),(0,[(3,3,1),(1,5,0),(1,6,2)]),(0,[(3,3,1),(1,5,0),(3,5,4)]),(0,[(3,4,1),(3,2,3),(1,6,5)]),(0,[(3,4,1),(3,5,3),(1,6,2)]),(0,[(3,4,3),(1,5,2),(3,2,1)]),(0,[(3,4,3),(3,5,1),(1,0,6)]),(0,[(3,4,3),(3,5,1),(1,6,2)]),(2,[(0,2,1),(1,5,3),(3,0,4)]),(2,[(0,2,1),(2,5,3),(3,0,4)]),(2,[(0,3,1),(1,5,4),(3,0,6)]),(2,[(3,0,4),(0,3,1),(1,6,4)]),(2,[(3,0,4),(0,3,4),(3,6,1)]),(2,[(3,0,4),(0,5,3),(3,6,1)]),(2,[(3,0,4),(2,3,4),(3,6,2)]),(2,[(3,0,4),(3,5,3),(2,2,6)]),(2,[(3,3,1),(1,5,4),(3,0,6)])]
def b5k:Tabs:=(c4O.map (mkCut true b6s),[],[[]],[10,14,15,16,17,18,19,22,23,24,25,30,31,32,34,36,37,38,39,40,41,43,44,45,47,48,50,51,54,55,56,57,61,62],[0,2,5,6,7,8,13,21,29,33,35,49,52,53,60])
set_option maxHeartbeats 0 in
theorem c2G:TabsP true b3x b3w b5k:=mkTabsP (cutsGood b7A (by decide+kernel)) (by decide+kernel)
def c2E:=[1024,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432,1073741824,2147483648,4294967296,17179869184,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,8796093022208,17592186044416,35184372088832,140737488355328,281474976710656,1125899906842624,2251799813685248,18014398509481984,36028797018963968,72057594037927936,144115188075855872,2305843009213693952,4611686018427387904]
def c2F:=[1,4,32,64,128,256,8192,2097152,536870912,8589934592,34359738368,562949953421312,4503599627370496,9007199254740992,1152921504606846976]
def b8E:=toC16 b5k.cuts
def b8F:=toC16 (b5k.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem b3z:DagCfg true b3x b3w b7z b5k 501 501 32767 34 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,35185445863425,35185445863425,35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) c2E c2F b8E b8F:=mkDagCfg b3y c2G (by decide+kernel)
def b3A:L LN:=[[2,3,0,1,13,6,4,8,9,5,7,15,17,10,18,25],[19,21,16,11,26,22,24,31,28,32,27,33,34,23,35,36],[37,29,40,42,39,41,44,45,30,46,43,47,51,48,49,58],[50,54,55,56,59,57,69,53,14,12,52,63,66,64,65,72],[62,70,60,71,68,61,73,20,74,86,82,75,78,79,84,76],[77,80,85,87,92,81,88,89,91,67,94,96,113,90,93,95],[97,102,105,98,99,101,139,103,106,110,108,109,119,120,104,112],[123,161,107,126,504,505,511,522,553,580,582,111,122,124,125,127],[134,136,502,503,509,513,591,608,610,622,642,784,996,1222,38,83],[116,118,135,137,138,152,501,506,508,517,519,521,523,554,555,559],[565,567,583,592,619,621,669,699,740,894,1102,1109,2335,129,130,131],[140,158,173,507,512,518,520,526,540,569,570,581,587,590,593,594],[597,604,605,609,611,613,620,626,667,672,683,690,698,707,719,720],[724,725,730,2161,2289,114,128,143,148,149,156,510,525,527,531,533],[541,543,544,547,548,549,560,568,571,576,578,598,599,602,607,612],[623,624,641,644,649,650,652,653,657,673,675,676,681,696,697,715],[718,721,733,741,747,895,969,971,977,115,117]]
def b4P:=[[d6,eE,d3,c8,n8],[d6,i2,c8,cO,b0],[eE,s6,d3,e7,b0],0x505f5f50f0f0000::M8,i1::aZ::i5::vL,[gL,s6,d3,e7,b0],[s6,bH,d3,e7,c9],s6::d3::e7::xF,[iF,d3,c8,k1,b0],bH::c8::cO::vK,aC::Y1,[d3,c8,eP,k1,b0],c8::gU::cO::vK]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8G:LevelN true b3w 4 b4P:=levelStep_fast (nl:=0) (nx:=[]) (decHints b3A 0 []) b3z (LevelN_nil true b3w 3) rfl rfl (by decide+kernel)
def b8W:=toC16 b4P
theorem b8J:13=b4P.length:=rfl
def b4Q:=[[i8,d6,i2,c8,l0,b0],i8::a3F,i8::d3::c8::z2::wD,i8::d3::c8::aE::wD,i8::d3::iO::xT,i8::c8::bA::l0::vQ,aN::qE::L8,d6::y0::iE::yR,d6::y1::T4,d6::y1::d3::e7::vY,d6::nU::d3::e7::vY,d6::oC::T4,d6::e4::s7::B6,d6::eE::i2::B6,d6::eE::Y2,d6::eE::M8,[d6,o6,i2,c8,g7,b0],[d6,o6,d3,c8,k4,b0],d6::e2::aC::yC,d6::e2::Y3,[d6,s7,d3,c8,g7,b0],[d6,s7,d3,c8,bZ,b0],[d6,g8,d3,c8,k4,b0],[d6,pA,d3,c8,bA,c9],d6::pQ::Y4,d6::e3::Y3,d6::h2::i2::d3::vP,d6::gL::i2::B6,d6::gL::Y2,d6::dP::c8::zN,d6::kX::I2,[d6,i2,bH,d3,l3,c9],[d6,i2,bH,d3,e7,c9],d6::i2::d3::l3::xF,d6::i2::d3::e7::xF,d6::s6::bH::d3::wB,d6::s6::Y3,d6::qG::I2,d6::qK::L8,d6::aC::R4,d6::d3::lK::yC,d6::d3::l3::B0,d6::d3::c8::rR::vP,[d6,d3,c8,k4,b0,f3],d6::d3::c8::rS::vP,d6::d3::c8::rV::vP,[d6,d3,c8,bA,c9,fU],d6::d3::c8::aR::xF,[d6,d3,c8,c9,dD,n8],[d6,d3,c8,c9,tO,b6],[d6,d3,c8,c9,jR,b6],[d6,d3,c8,c9,hC,e9],d6::a3G,[d6,d3,c8,c9,n8,f1],[d6,d3,c8,c9,n8,i7],[d6,d3,c8,c9,fU,b6],d6::d3::c8::cO::vL,d6::d3::c8::mC::vL,d6::d3::c8::0xfefef0f0fcfcfcfc::vL,d6::d3::e7::k4::vP,d6::d3::e7::B0,d6::d3::iO::xU,[d6,r2,c8,c9,tX,b6],d6::bJ::O5,d6::bJ::K9,d6::rD::I2,z6::e2::l7::E2,nP::a1q,0x55ffff00ff0000::a1q,y1::s2::T4,y1::d3::a0x,y1::d3::l4::G4,y1::d3::e7::yE,nU::d3::e7::yE,i6::a45,e4::aB::L8,[i0,e3,d2,c9,kD],q4::e2::l7::E3,q4::e2::qN::E3,s5::a46,[hU,d3,c8,c9,k1,b0],hU::a1q,oL::a4b,oL::fH::I3,eE::i2::Y2,eE::s6::M8,0x505f0f00f0ff0f0::a1F,[oM,d3,c8,c9,z2,b0],oM::a1q,o6::aB::M8,o6::i4::aR::xT,o6::i2::c8::G5,o6::d3::c8::B7,o6::a45,gB::d2::e7::k4::vQ,e2::i1::aZ::yC,e2::aZ::c8::yL,e2::iF::M8,e2::aC::R5,e2::l7::V6,e2::d3::c8::E4,s7::s2::M8,s7::aB::M8,s7::i2::c8::G6,s7::d3::a0y,s7::c8::k6::G6,l8::a46,g8::d2::e7::k4::vQ,bF::d3::c8::yQ,s2::h2::Y4,s2::a3G,aB::a2R,aB::a47,aB::a4c,aB::a17,0x1111ffff33330000::a1q,[pE,d3,c8,c9,fU,b6],i4::d3::c8::E4,dN::a23,0x30303333cfcfcccc::a1n,0x3030cfcf3333cccc::a14,dA::a17,0x3330330033333300::d2::V7,w0::d3::M1,e3::a3F,e3::aZ::K7,e3::d3::c8::aE::wD,e3::d2::lS::yF,h2::qE::Y4,h2::d3::L0,h2::d2::V7,i1::qD::i5::i9::vL,i1::l7::L3,0x3333cfcf3333cccc::a48,0x5050a0a0f0f00000::fH::I3,gL::i2::Y2,gL::s6::M8,dP::c8::V8,kX::a1K,0x55005500ff00ff00::a49,i2::s6::d3::l3::vP,i2::s6::a0z,[i2,d3,e7,c9,b0,j8],i2::a49,qD::a4d,fH::a5a,fH::a11,s6::gN::L8,s6::bH::T4,s6::a2R,s6::d3::c8::E7,s6::d3::c8::aR::vP,s6::d3::c8::g7::vP,s6::d3::c8::u6::vP,s6::a5b,s6::a3G,s6::a0z,s6::a17,s6::a3H,s6::a2I,aZ::a1N,0x55f555f5ffff0000::c8::c9::G7,qI::a11,iF::a3I,aL::a45,lD::a2I,aC::a1N,aC::a2s,aC::a4e,aD::a24,aD::a1N,aD::a2s,aD::a2S,qM::a4f,l7::a4f,l7::c8::a0A,l7::a5c,l7::a5d,t6::a5e,d3::lK::R5,d3::l3::T6,[d3,c8,l4,c9,jR,b6],d3::c8::l4::B0,d3::c8::i5::0xf5f5f5f500000000::vL,d3::c8::lR::G6,d3::c8::rU::xU,d3::c8::rX::A6,d3::c8::0xddddffff33330000::xU,d3::c8::g7::E4,d3::c8::bZ::yI,d3::c8::c9::j9::wV,d3::c8::c9::sZ::vL,d3::c8::c9::tA::vL,d3::c8::c9::tB::vL,[d3,c8,c9,b0,uJ,b6],[d3,c8,c9,b0,uK,b6],[d3,c8,c9,b0,jZ,g3],d3::c8::c9::tY::wA,d3::c8::c9::fU::vO,d3::c8::bL::yH,d3::c8::sS::A6,d3::c8::eP::yO,d3::c8::z2::aE::wD,d3::c8::z2::zO,d3::c8::z2::G8,[d3,c8,z2,b0,i7,g3],d3::c8::cO::xY,d3::c8::0xfafaf0f0f0f00000::xT,[d3,c8,aE,b0,b6,vH],d3::c8::aE::G9,[d3,c8,k1,b0,f3,g3],d3::c8::0xfefe0a0afcfc0000::xT,d3::c8::0xfefe0e0efcfc0c0c::xT,d3::c8::mC::xY,d3::l4::Q5,d3::l4::gU::G4,d3::a4d,d3::e7::rZ::xU,d3::e7::T6,d3::e7::c9::eQ::vL,a9p,[d3,e7,c9,b0,j8,l5],[d3,e7,c9,b0,0xffaaffffff00ff00,b6],[d3,e7,c9,b0,eT,b6],d3::e7::c9::j8::vT,d3::e7::L9,s3::a2J,r2::a2J,[d2,c8,k1,b0,y7,g3],d2::e7::k4::E8,d2::i5::a0B,d2::lS::Y7,rA::a2T,bW::a1G,bW::a3j,0xaafaaaaaf0f0f0f0::a1G,bJ::a1S,bJ::a1r,c8::k6::c9::E4,c8::k6::Y6,l4::k6::N2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b3U:LevelN true b3w 5 b4Q:=levelStep_fast (nl:=13) (nx:=b8W) (decHints b3A 61 [0xf0c60fbb7e0df74f,0xb7b74f7e0df84fb5,0xfd5f87fc5f16b8d4,0x3f74f89cb5fd5f87,0xaca3f97f493f89bb,0xd5fac0dfa3f9c4ac,0xe0df9b74f80af87f,0x94f94fa3f84fc5f7,0xdf93fbbbbac0eb3f,0xfb3f4b93f97f0d0,0xa4f1]) b3z b8G b8J rfl (by decide+kernel)
def b3W:=toC16 b4Q
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b3V:241=b4Q.length:=by decide+kernel
def b40:=[kE::gJ::a1n,kE::a9q,l1::a9r,l1::d2::c8::k1::E8,l1::a9s,cT::oU::a1n,[cT,d2,c8,c9,iX,b0,b6],[cT,d2,c8,c9,b0,jN,b6],dL::hW::a1n,[dL,d2,c8,c9,fP,b0,b6],w2::a17,0xffffffff00::a1n,w8::d3::a2U,0x3333ffffcccc::a1n,cU::i2::a5a,cU::i2::a11,cU::a9t,eX::fF::a14,eX::e3::a48,eX::a8z,i8::d6::a25,i8::d6::d3::c8::zV,i8::a8A,i8::e4::o2::Y8,i8::e4::a26,i8::kL::a1F,i8::e2::d3::c8::yQ,i8::aK::a2T,i8::dB::a1F,i8::kY::a1F,i8::i2::a2T,i8::w9::a26,i8::w9::a2T,i8::d3::lL::I3,i8::d3::c8::bA::yF,i8::a64,i8::a6L,i8::d3::c8::lY::xT,i8::d3::c8::jE::xT,i8::a9u,i8::a7Y,i8::d3::c8::Y9,i8::d3::c8::mD::xT,i8::r2::c8::mA::xT,i8::d2::a5e,i8::c8::k6::J8,kF::a26,aN::a9v,[aN,d3,c8,c9,h0,b0,g3],aN::a26,[aN,d2,c8,c9,gZ,b0,d0],bO::u5::a1F,bO::a8B,d6::bE::a1q,d6::v2::a1q,d6::nR::a1q,d6::y0::u5::I2,d6::y0::i2::I2,d6::y0::d3::X9,d6::y0::a4g,d6::y1::d3::c8::G4,d6::y1::a1q,d6::y1::T4,d6::a8A,d6::i6::e2::M8,d6::i6::a25,d6::i6::a2R,d6::i6::a3l,d6::i6::d3::c8::zZ,d6::i6::d3::c8::zV,d6::i6::a3I,d6::i6::a17,d6::i6::a27,d6::hP::a1q,d6::gA::a1q,d6::oB::a1q,d6::aV::a1q,d6::e4::e2::L8,d6::e4::e3::L8,[d6,e4,e3,d2,c9,b0,j2],d6::e4::a25,d6::e4::a2R,d6::e4::a3l,d6::e4::a5b,d6::e4::d3::X8,d6::e4::a17,d6::e4::a27,d6::oF::a1q,d6::l6::a1q,d6::z0::a1q,d6::s5::a1q,d6::kL::a1q,d6::o6::e2::M8,d6::o6::i4::M8,d6::o6::i2::I2,[d6,o6,d3,c8,g7,b0,b6],d6::o6::a3I,d6::o6::a4g,d6::hV::a1q,d6::fC::a1q,d6::gC::a1q,d6::e2::g8::M8,d6::e2::a25,d6::e2::aL::M8,d6::e2::a23,d6::e2::a2R,[d6,e2,d3,c8,i9,b0,b6],d6::e2::a3l,d6::e2::a47,d6::e2::a4c,d6::e2::a17,d6::e2::a27,d6::e2::d2::c8::G7,d6::y2::a1q,d6::s7::a1q,d6::s7::a3l,d6::s7::M8,d6::s7::d3::c8::wF,d6::l8::a1q,d6::l2::a1q,d6::g8::i4::M8,[d6,g8,d3,c8,g7,b0,b6],d6::g8::a3I,[d6,g8,d2,c8,k4,b0,d0],d6::a9w,d6::gG::a1q,d6::aK::a3H,d6::aK::a2I,d6::aK::P8,d6::pD::I2,d6::dM::a17,d6::i4::a25,d6::i4::a3l,d6::i4::a4c,d6::i4::a17,d6::dN::a1q,d6::dA::a1q,d6::dB::a1q,d6::gK::a1q,d6::iA::a1q,d6::w0::i1::P3,d6::w0::a1q,d6::e3::a25,d6::e3::d3::Q6,d6::h2::Y4,d6::a9q,d6::pZ::a27,d6::u5::a2R,d6::u5::a4c,d6::u5::d3::c8::zU,d6::u5::a17,d6::u5::a2I,d6::dP::M8,d6::0x5050fffff0f0f0f0::a1q,d6::kY::a1q,d6::qA::a1q,d6::qB::a27,d6::i2::a3F,d6::i2::gN::L8,d6::i2::bH::d3::wB,d6::i2::bH::T4,d6::i2::d3::l3::vP,d6::i2::a2R,d6::i2::d3::c8::E7,[d6,i2,d3,c8,aR,c9,b0],[d6,i2,d3,c8,g7,c9,b0],[d6,i2,d3,c8,u6,c9,b0],[d6,i2,d3,c8,c9,k7,b0],[d6,i2,d3,c8,c9,dD,b0],[d6,i2,d3,c8,c9,h0,b0],[d6,i2,d3,c8,c9,b0,j8],d6::i2::d3::a0o,d6::i2::d3::a0n,d6::i2::a5b,d6::i2::d3::X8,d6::i2::a47,d6::i2::Y3,d6::i2::a3G,d6::i2::a0z,d6::i2::a17,d6::i2::a3H,d6::i2::a2I,d6::i2::P8,d6::gM::a1q,d6::qC::a1q,d6::iE::a1q,d6::a3F,d6::a9x,d6::dQ::L8,d6::dQ::a1q,d6::aL::a3I,d6::aL::a2I,d6::aC::I2,d6::l7::a18,d6::a9r,d6::w9::a3H,d6::w9::a2I,d6::w9::P8,d6::fJ::I2,d6::d3::bW::I2,d6::d3::bJ::I2,d6::d3::rE::I2,d6::d3::lJ::I2,d6::d3::lL::I2,d6::d3::iI::I2,d6::d3::l3::R9,d6::d3::l3::W1,d6::d3::l3::P9,d6::d3::l3::P6,d6::d3::l3::M4,d6::d3::l3::N2,d6::d3::l3::L5,d6::d3::l3::zP,d6::d3::c8::lO::xU,d6::d3::c8::bY::xU,d6::d3::c8::a0j,d6::d3::c8::iP::xU,d6::d3::c8::k4::vP,d6::d3::c8::k4::xU,d6::d3::a5h,d6::d3::c8::Q5,d6::d3::c8::n9::xU,d6::d3::c8::lU::xU,d6::d3::c8::bA::vP,d6::d3::c8::bA::xU,d6::d3::c8::aR::xU,d6::d3::c8::iT::xU,d6::d3::c8::gU::G4,d6::d3::c8::iV::xU,d6::d3::c8::rZ::xU,d6::d3::c8::gW::xU,d6::d3::c8::g7::zP,d6::d3::c8::g7::yH,d6::d3::c8::u6::zP,d6::d3::c8::u6::yH,d6::d3::c8::p4::xU,d6::d3::c8::bZ::zP,d6::d3::c8::bZ::vL,d6::d3::c8::bZ::wF,d6::d3::c8::i9::yO,[d6,d3,c8,c9,cA,b0,b6],[d6,d3,c8,c9,fQ,b0,b6],d6::a9y,b3c,[d6,d3,c8,c9,k7,b0,l5],[d6,d3,c8,c9,lY,b0,b6],[d6,d3,c8,c9,u7,b0,b6],[d6,d3,c8,c9,jE,b0,b6],[d6,d3,c8,c9,gX,b0],[d6,d3,c8,c9,gX,b0,b6],[d6,d3,c8,c9,dD,b0,b6],[d6,d3,c8,c9,z2,b0,b6],[d6,d3,c8,c9,sU,b0,b6],[d6,d3,c8,c9,gY,b0,b6],[d6,d3,c8,c9,aE,b0,b6],[d6,d3,c8,c9,k1,b0,b6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7b:LevelN true b3w 6 b40:=levelStep_fast (nl:=241) (nx:=b3W) (decHints b3A 663 [0x2df5b3babbb7bb8f,0xf004095f04b0e07d,0xdf782dfbd682df6c,0xf0a72dfa6f89c8d1,0xbb5f8d22df0b5f74,0xfa3fbb18f0c0c0b6,0xebbcbc5f60fbb88,0x3f6bb5f8701df8bf,0xf0bbbb60f7cf74f9,0x60f00b6b0ed2dfc5,0x3f0fd2df84f060f0,0x9c2dfbb84f29fec9,0xdfd6fcb7a2df60f0,0x1e46b4b6b4044701,0xf00bb0e487f409c,0x3afd3fe7f50fcaf6,0xd3f822df3b3b74ec,0x79e0df4b9e0dfd5f,0xb9e0df0af3b3b6b7,0x5f8d6b3bd32df1e6,0xd7f08006b0432dff,0xdfac80632df056f,0xf0c50f6b017eafae,0xff3f00c0770d0da4,0x7622df1232dfd42d,0xca7f4b87b44828f4,0xf38f84e5f041df4e,0xe4b187be5f4d22d,0x7f6b0434c78041df,0xf852df3d45af88db,0xa8fac44c4bff5ff0,0x762df7662dffc0df,0x804c4cf5f3d4c83f,0xe844b52dfc3f06f0,0x46b444b4b06f3e40,0x6b4c3f3e4a4f444b,0x16f4b0c444b46b4b,0x2df16f1c4f4b341c,0xdf862df33444bf76,0x2e03bce0df6b7722,0xf4e4f10e00e4b06b,0xf122df46bb12dfba,0xe4fac1baf40e4f7a,0x172df56af4ac310,0x41681df4b01c7f6b,0x775af2b2af1e43b,0x11e0212df0acec2e,0xf47bff4f7332dfec,0xdf012df812df912d,0xf6b812df882df202,0xc6b6b0c6b412df4a,0x7bf06bd3f9bf0c0,0xf412df612df0444f,0x4bde12dfabf44f44,0x9af4bbbf44fb82df,0xafe82dfe5f6b0cbf,0x6f26ff82df382dfa,0xf6b912df2af44f73,0x9af6b6b612df712d,0x92df0c6b6baaf6b,0xdf44f0dbff4f06b7,0xdf4af712df040382,0x92df495f132df292,0x7492dfb5fae0df43,0x44000e6b4b446b4,0xe06b04d5f0d3f404,0x82df0e0dbfb82df0,0xf44302df112df33e,0x402dfac3abf292d,0x2df4b8ec1e0ec043,0xf1e0ec4e0a12dfa9,0xa2df03bf5facacd7,0xdf3bac8d7ffb83b5,0xe00e41e04b1e0212,0xb047b444b4b1e044,0xb0880806b076b6b7,0x9c9c1cf6b417b046,0x4b0e03b6cfce0df,0xe0df444b4b4004b0,0x8d222dffc0dfbaf9,0xc4ba7fac6b6b4b4b,0x2df4b4b18dac7afa,0xec0e0ac16fac3dc,0xecc02df8af004b0e,0x4f6b04b7c22df4b0,0x5cface22df4b13b9,0xdf06f4bac46f04b1,0x4ac0e47bc3f1ccb2,0x6b4b6b3e4ac46b1e,0x3441cf39f4b4c3f4,0x6b7b0ec00ec1e083,0x2df046b07b7b06b0,0x19c6b]) b3z b3U b3V rfl (by decide+kernel)
def b41:=[[d6,d3,c8,c9,eQ,b0,b6],[d6,d3,c8,c9,o7,b0,b6],[d6,d3,c8,c9,mB,b0,b6],[d6,d3,c8,c9,aF,b0,b6],[d6,d3,c8,c9,h0,b0,l5],[d6,d3,c8,c9,bM,b0,b6],[d6,d3,c8,c9,mD,b0,b6],[d6,d3,c8,c9,b0,fT,b6],[d6,d3,c8,c9,b0,eS,b6],[d6,d3,c8,c9,b0,dG,b6],[d6,d3,c8,c9,b0,x9,b6],[d6,d3,c8,c9,b0,j8,l5],[d6,d3,c8,c9,b0,hA,b6],[d6,d3,c8,c9,b0,aS,b6],[d6,d3,c8,c9,b0,t8,b6],[d6,d3,c8,c9,b0,u8,b6],[d6,d3,c8,c9,b0,mN,b6],[d6,d3,c8,c9,b0,bQ,b6],[d6,d3,c8,c9,b0,tW,b6],[d6,d3,c8,c9,b0,hC],[d6,d3,c8,c9,b0,hC,b6],[d6,d3,c8,c9,b0,n8,b6],[d6,d3,c8,c9,b0,mR,b6],[d6,d3,c8,c9,b0,mS,b6],[d6,d3,c8,c9,b0,0xffaa0000ff00ff00,b6],[d6,d3,c8,c9,b0,mU,b6],[d6,d3,c8,c9,b0,h4,l5],[d6,d3,c8,c9,b0,dI,b6],[d6,d3,c8,c9,b0,uE,b6],d6::d3::a40,[d6,d3,c8,c9,b0,hD,b6],[d6,d3,c8,c9,b0,aI,b6],[d6,d3,c8,c9,b0,nB,b6],[d6,d3,c8,c9,b0,y8,b6],[d6,d3,c8,c9,b0,f3,l5],[d6,d3,c8,c9,b0,nE,b6],[d6,d3,c8,c9,b0,uL,b6],[d6,d3,c8,c9,b0,cQ,b6],[d6,d3,c8,c9,b0,uT],[d6,d3,c8,c9,b0,uV],[d6,d3,c8,c9,b0,p3],[d6,d3,c8,c9,b0,nG],[d6,d3,c8,c9,b0,eW],[d6,d3,c8,c9,b0,uY],[d6,d3,c8,c9,b0,bN],[d6,d3,c8,c9,dG,b6],[d6,d3,c8,c9,j8,f3,b6],d6::a3G,d6::a6L,d6::d3::c8::k7::yH,d6::d3::c8::aE::vL,d6::d3::c8::l0::yH,d6::d3::c8::l0::zU,d6::d3::c8::h0::yH,d6::d3::y9::xU,d6::d3::dC::xU,d6::d3::lN::xU,d6::d3::e7::Q6,d6::d3::e7::sC::xU,d6::d3::e7::R9,d6::d3::e7::W1,d6::d3::e7::P9,d6::d3::e7::P6,d6::d3::e7::M3,[d6,d3,e7,c9,bM,b0,b6],d6::a9p,d6::d3::e7::N2,d6::d3::e7::K8,[d6,d3,e7,c9,b0,dI,b6],d6::d3::e7::L5,d6::a17,d6::d3::e7::zP,d6::d3::k6::K8,d6::s3::O5,d6::s3::a28,d6::s3::a10,d6::s3::a2U,d6::s3::a1X,d6::s3::a1M,d6::s3::K9,d6::r2::a4i,d6::r2::a5i,d6::r2::a28,[d6,r2,c8,c9,mA,b0,b6],d6::r2::a2U,[d6,r2,c8,c9,b0,uA,b6],d6::r2::a1M,d6::r2::K9,d6::d2::c8::k4::E8,d6::d2::c8::rV::yF,[d6,d2,c8,c9,b0,mK,b6],[d6,d2,c8,c9,b0,dJ,b6],d6::d2::c8::h0::G7,d6::d2::a4d,d6::bW::I2,d6::bJ::I2,d6::a7Z,d6::c8::k6::P6,d6::c8::k6::N2,d6::c8::k6::zP,z6::i6::e2::Y8,z6::e2::d2::c8::E8,z6::e2::a4j,z6::a7x,[z6,d2,c8,c9,b0,aS,d0],cW::d2::a5h,bT::d2::O5,bT::a9z,[bT,d2,c8,c9,0xf0f0fffffffff0f0,b0,b6],bT::a6T,bT::a8C,[bT,d2,c8,c9,b0,0xff00ffffffffff00,b6],bT::a6C,bT::a6K,bT::a4k,bE::a6o,bE::a6j,fY::a6h,fY::a6x,0xf000cffffcccc::a6g,bU::a7y,bU::a8D,bU::a70,kG::a9A,[kG,q4,d2,c8,g7,b6,d0],eB::d3::a40,eB::d3::a1M,eB::a1q,eB::a6M,0xfffff000ccccc::a6g,nP::a6g,0x30333300300030::a6g,v2::fD::a1s,v2::a7g,v2::a6D,v2::a71,v2::a6o,v2::a6j,v2::a7J,cL::a7h,y0::e3::a12,y0::u5::a1K,y0::i2::a1K,y0::i2::Z0,y0::iE::J2,[y0,d3,c8,c9,b6,e9,g3],y0::a8E,hM::d2::i5::Y7,eZ::d2::c8::c9::A0,eZ::d2::c8::c9::B9,eZ::d2::n9::Y7,0xcf00cf00cf00cc::a7g,y1::e2::a2D,y1::g8::a2D,y1::e3::d3::Z1,y1::d3::c8::g7::yE,y1::d3::c8::i9::yE,y1::d3::c8::c9::xZ,y1::d3::c8::c9::yD,a8A,y1::d3::c8::c9::vO,y1::w5::J2,0xee00ee00cc00ee::s3::J2,0xee00ee00ee00cc::w6::J2,nW::a64,hO::a9B,hO::a6h,0xf000c0ffffcccc::a6g,nY::a9A,i6::a9A,i6::e2::a3K,i6::e2::a4l,i6::dN::a1s,i6::i1::a5k,i6::a6D,i6::a8F,i6::a9u,i6::a8G,i6::a9C,i6::a65,i6::d2::l3::J5,i6::d2::a4f,i6::d2::c8::a0A,b2o,i6::d2::e7::J5,i6::d2::a5c,i6::d2::a5d,hP::a6j,hQ::a1q,hQ::a6M,0xf0ffff00c0cccc::a6g,gA::a6U,gA::a6j,aV::a6o,aV::a6j,0xfc00ff00fc00fc::a6j,oC::a2D,e4::e2::a4j,e4::a9D,e4::l2::d2::r4::yE,e4::fD::e3::Y8,e4::o2::e3::Y8,[e4,o2,d2,c8,g7,b0,d0],e4::o2::d2::c8::zO,e4::o2::d2::c8::yK,e4::gE::d2::c8::yK,e4::s2::a1q,e4::aB::a14,e4::i4::d2::c8::zO,[e4,e3,d3,c8,l4,c9,b0],[e4,e3,d3,c8,c9,b0,bC],e4::e3::a26,e4::e3::d3::K2,[e4,e3,d2,l4,c9,b0,j2],e4::e3::a4j,e4::e3::a48,[e4,e3,d2,c9,b0,j3,j2],[e4,e3,d2,c9,b0,jP,d0],[e4,e3,d2,c9,b0,dH,d0],e4::iB::a14,e4::fG::a5l,e4::bG::a5l,e4::kW::a14,e4::eI::a1m,e4::bI::a3o,e4::a6D,e4::a9t,e4::d3::a3J,e4::a9E,e4::a7z,e4::d3::a3o,e4::a9F,e4::a65,e4::d2::c8::g7::zO,e4::d2::c8::dU::yF,e4::d2::c8::cN::yK,e4::d2::c8::lV::yK,[e4,d2,c8,c9,dE,b0,d0],e4::a8H,b3d,[e4,d2,c8,c9,b0,uW,d0],[e4,d2,c8,c9,b0,vA,d0],[e4,d2,c8,c9,b0,vB,d0],[e4,d2,c8,c9,b0,vC,d0],[e4,d2,c8,c9,b0,nH,d0],[e4,d2,c8,c9,b0,hG,d0],e4::d2::c8::h0::zO,e4::a9G,e4::d2::cF::K2,b2q,e4::d2::e7::K2,e4::d2::e7::a0G,e4::d2::0xcfcccfcfcccccccc::I1,e4::a7K,0xff000300ff0000::a8H,oE::a6V]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7c:LevelN true b3w 6 b41:=levelStep_fast (nl:=241) (nx:=b3W) (decHints b3A 426 [0x2df0c97f7109c49f,0xc0c000c1e08d082d,0xc0c822dfd3fec0,0x1af182cf94f0c3b,0x33e00e41e04b333e,0x1e0444b4b43e04b3,0x3300444b4b42e033,0xe0331e06b4334400,0xb1e0331e0444b4b1,0x4b4b1e044e0444b4,0xf132df6b6b069f44,0x6fc7f26f1e6be12d,0xbcb6d2df0c0cb7f3,0x2e01080800ec3e06,0x4b5cf0044e044e04,0x5f4b5cf3b0af95f0,0xfdc1df83f39fb3f9,0xf871df0d0049f049,0xe069fbd0bd0871d,0xd2df4b2e01006cf1,0x1000c0e4004b0e02,0x2df107d2df110110,0xdf108d2df1c1007d,0xdf9c7af79f1008d2,0x4baf1b1bd7f00222,0xdf6b6b432df56f1e,0xb1ae0df16b0cb2e2,0xe6b4b0c004b6b4b4,0x2cf3e166f98066f5,0xafdb03300371b033,0xfcb3b00b22bdbd7c,0x1df3b9b281dff72d,0xcbcb0c0b0c0b0c18,0x6b6b2e0b0c0c0b9b,0xd0df6b0c19f6bd5f,0xaf6b0b6b0b30bcb0,0xff7f6bc32df0b3bd,0xf1e6b94f6b3b0b94,0x6c6b6b0b3b0b6b94,0x9b0b2c00e2df6b0b,0x342df0803306b0ec,0x96f852dfac1bffaf,0xfd8f01e2df972df,0x32df3bc92df0c9b6,0x2e2dff32dfb6ff,0xdf9b9d2df0cf1fbf,0xa2df5a2df002cf32,0x48c97f6b88033006,0xf070c211a4f0c78f,0x1b54b8c54551e1ea,0x70c09f40eaf707,0xced2df450d016c]) b3z b3U b3V rfl (by decide+kernel)
def b42:=[fA::a6V,fA::a7g,fA::a6v,l6::e2::a5o,l6::l8::a5o,l6::l2::a1O,l6::gD::a1O,l6::a7g,l6::gE::a1s,l6::a6o,l6::d2::c8::g7::xX,l6::d2::c8::y6::xX,l6::a8J,l6::d2::c8::lV::xT,[l6,d2,c8,c9,jD,b6,d0],l6::d2::c8::c9::zH,l6::a6j,0xff00ccf0fff0fc::a6g,0xff00cf00cc00cc::a1O,kI::g8::a1O,kI::d2::c8::n9::yE,kI::a1O,0xff00ee00ff00cc::a2D,z0::a7y,z0::a6o,z0::a7i,z0::a70,z0::a6j,kJ::d2::c8::y6::xT,i0::e2::qO::I3,i0::e2::a3p,i0::e2::d2::c8::yS,i0::e2::d2::c8::yY,i0::l2::d2::r4::yE,i0::cY::a1O,i0::a9H,[i0,e3,d2,c9,e9,j2],i0::cE::a4n,i0::a9q,i0::d3::c8::K9,i0::a17,i0::d2::r4::w1::yE,[i0,d2,r4,c9,b6,aM],i0::d2::c8::eO::yE,i0::d2::c8::g7::yS,i0::d2::c8::p4::B8,i0::d2::c8::dV::yE,[i0,d2,c8,c9,j9,t8,b6],[i0,d2,c8,c9,j9,b6,e9],[i0,d2,c8,c9,iZ,b0,b6],[i0,d2,c8,c9,eR,b6,d0],[i0,d2,c8,c9,cC,b0,b6],[i0,d2,c8,c9,t8,b6,bR],[i0,d2,c8,c9,b6,kD],i0::d2::cF::K7,q4::e2::d2::a0x,q4::e2::a5o,q4::l2::a1O,q4::l7::J2,q4::qN::J2,q4::t6::J2,q4::d2::c8::g7::xX,[q4,d2,c8,c9,0xf0f0f0fff0f0f0fc,b6,d0],q4::a7j,q4::d2::a0x,[q4,d2,c8,c9,0xf0fff0f0f0fcf0f0,b6,d0],[q4,d2,c8,c9,u7,b6,d0],q4::d2::c8::c9::vW,q4::d2::c8::c9::C0,[q4,d2,c8,c9,0xff0f0000ff3f0000,b6,d0],q4::d2::c8::c9::A1,[q4,d2,c8,c9,0xfff00000fff30000,b6,d0],q4::d2::y9::yE,0xff00ff00cf00cc::d2::c8::i5::yE,[0xff00ff00fc00cc,d2,c8,c9,o7,b6,d0],hS::l8::a1O,hS::d2::c8::y6::yE,0xff0f0f00ff0000::a6g,s5::pF::I3,s5::a6l,s5::a23,s5::a3p,s5::a6D,s5::a7L,s5::a71,s5::a6o,s5::a8K,[s5,d2,c8,b0,uB,b6,d0],s5::a9I,s5::a6j,kK::a6h,hT::a6h,0x303030000000000::a6l,cX::a9J,cX::a7A,cX::a9K,b3e,cX::d2::a4p,oJ::a6l,oJ::a6g,0x3030300ffffff00::a6g,eD::a6l,0x303330003033300::a6l,0x303333303003300::a6g,0x303333303030000::a6g,0x303f0f00303f0f0::a1s,[fB,d3,c8,c9,k1,b0,b6],fB::d3::a10,fB::a1q,0x303ffff0300ff00::a6g,hU::d2::a5q,hU::a6g,0x333030300330000::a6g,0x3ff030300ff0000::a6g,[0x505ffff00000000,d3,c8,c9,z2,b0,b6],o6::e2::a4b,o6::e2::a3K,o6::e2::c8::k6::xT,o6::gG::a1m,o6::i4::a4b,o6::i4::a3K,o6::e3::a12,o6::i2::a5a,o6::i2::a1C,o6::i2::a1x,o6::i2::a11,o6::i2::a1A,o6::gM::a1m,o6::d3::a24,o6::a8F,o6::d3::c8::g7::xY,o6::a8G,o6::d3::a2S,o6::a9C,o6::a8E,o6::c8::k6::J4,o6::c8::a5r,[oN,d3,c8,c9,gX,b0,b6],oN::a1q,0xb0b0a0a03030000::a1F,hV::a7y,hV::a6o,fC::a6U,fC::d2::c8::u6::xT,fC::a6j,0xf030f00ff33ff00::a6g,0xf03ff330f00ff00::a6g,gC::a72,gC::a7y,gC::a6o,0xf0c0f0f0f0c0f0c::a6j,cM::a6l,e2::a9J,e2::g8::d2::a0y,e2::g8::a4l,e2::bF::a1F,e2::a9w,e2::0xf0fffff0f0fcccc::a14,e2::cZ::a1s,e2::e3::a26,e2::a7A,e2::a9K,e2::i1::a23,e2::eI::I3,e2::a46,e2::aL::a3K,e2::aC::I3,e2::a5s,e2::l7::a1N,e2::l7::a3O,e2::l7::a2K,e2::l7::c8::Z2,e2::l7::c8::K4,e2::l7::c8::J7,e2::eK::I3,e2::fJ::I3,e2::a4q,e2::t6::a1N,e2::t6::a3O,e2::t6::a3q,e2::a6D,e2::d3::c8::i9::yQ,e2::a9y,e2::a64,e2::a9F,e2::a6L,e2::d3::a3N,e2::d3::a4r,e2::d3::a4o,e2::d3::c8::T9,e2::a65,e2::d2::c8::sG::xT,[e2,d2,c8,c9,p9,f1,d0],[e2,d2,c8,j9,b0,b6,cR],[e2,d2,c8,b0,tH,b6,d0],e2::d2::c8::Z3,[e2,d2,c8,b0,tU,b6,d0],[e2,d2,c8,b0,uH,b6,d0],e2::d2::c8::a0J,[e2,d2,c8,b0,uI,b6,d0],[e2,d2,c8,b0,f3,fV,d0],e2::d2::c8::a0K,e2::d2::c8::a0L,e2::d2::c8::x9::zC,e2::d2::c8::S1,e2::d2::c8::t8::yY,e2::d2::c8::a0B,e2::a66,e2::d2::e7::L2,b2r,e2::d2::e7::K5,e2::a9L,0xf0f0000cccccccc::a7j,y2::e3::a3k,y2::a6l,y2::a7z,y2::a9M,y2::d2::c8::W2,[y2,d2,c8,c9,b0,w4,d0],y2::a6j,y2::a4j,0xf0f000a0f0f0000::a1F,0xf0f00ff0f0f0000::a6g,s7::aK::I3,s7::a9N,s7::a72,s7::a4b,s7::w9::I3,s7::d3::c8::lR::xT,s7::a7y,s7::a9E,s7::a7L,s7::d3::c8::G6,s7::d3::c8::fR::F0,s7::d3::c8::fR::xT,s7::d3::a3q,a9D,s7::d3::c8::C1,s7::a67,s7::c8::k6::xT,0xf0f0a0a0f0f0808::r2::I3,0xf0f0a0a0f0f0a00::w5::I3,0xf0f0a0affff0000::a6h,l8::oT::a1s,l8::a6l,l8::l7::a2K,l8::a23,l8::a3p,l8::qS::I3,l8::a7L,l8::a6o,l8::a6N,[l8,d2,c8,b0,jM,b6,d0],l8::a8K,l8::a9I,l8::d2::c8::jM::vK]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7d:LevelN true b3w 6 b42:=levelStep_fast (nl:=241) (nx:=b3W) (decHints b3A 517 [0xe50e40b1e40b95a5,0x7119b44142df1e41,0x44b4b0e04104b0e0,0xb0b40bab110e6ab4,0x2b229c1ab4ab4aba,0xcb433772515381df,0x53db44142df4ab44,0xbfaf62f3b3b10f0b,0x342df62fabab10f0,0x1df341df444b4b44,0x4bbb1b5b1b5b4434,0xb81b8e3fbb5b87c8,0x9c3ea2df4cf4bbb1,0x3036b2df9c4b2df,0x772df6cc14772df5,0x32e0ea0df9c384b5,0x322f3f2008f20e03,0x38f952df489b406b,0xfb4f09b9bbc1df6b,0x1df8c1dfa62df835,0x1df8bf45f10f6bde,0xb792df010fe5f8f3,0x4b86f89bad1df9b6,0x9fbbca2dfa7f7b4b,0xdf28f7e0df1b2df2,0x17b48f86ffd4b8c2,0xfdd6fb4f48feb2df,0xe0310f3e2dff31df,0xb886bbbbb6b88330,0x8f41a7819c2df4b6,0xf672df4fc0df1438,0x47b4b4b452df972d,0xe3f592df4b440e7b,0xdf452df58fbb2e7b,0xbd8fbbbb0bfac8a2,0x1bf7b7b1ebb7b7bb,0xb8860f88f92dff5f,0xbbbbbfbbb887b0eb,0xf5bfaf9b7bbb58f7,0xa881b7bbb1bfbc66,0xbb447bbb4bbbbb44,0xfbb844a881b0e47b,0xb343408d14cf7a2d,0x2df6b0b6b9c08d70,0x83f01cb2df7b7f3b,0x2df9a77a1bfbc9bb,0xbb4b881e0300aabd,0xb6b6b1ebb2448844,0x68f487b0e4bbb4bb,0xc4886b4841e6b4b,0x6bbb4bbb4bbbb1e4,0x47bbbda2df0e42c4,0xb3c3f847b406f2bf,0x2df7b8488da2df86,0xf7b4468fbb88bbe5,0x844bb6b880c48468,0xd448844bb6b48448,0x4b0c6bbbe52df6bf,0x4b6b886b4b1e6b0e,0xbb0e48844bb6bbb4,0x987c9030e844bb6b,0x3e49981b3bfbb9]) b3z b3U b3V rfl (by decide+kernel)
def b43:=[l8::a6j,0xf0f0c0ccccccccc::a6g,kN::a6h,0xf0f0e0e0f0f0c0c::a1F,kO::a6l,kO::a7M,l2::a9J,l2::g8::d2::r4::xT,l2::oS::a1s,l2::a7A,l2::a9K,l2::kV::a1t,l2::a3p,l2::iH::I3,l2::d3::a2W,l2::a7L,l2::a6o,l2::d2::r4::L2,l2::a6N,l2::a9O,l2::a66,l2::a6j,cY::a73,cY::a6l,cY::a6h,cY::a7M,cY::a6x,cY::d2::c8::Y7,0xf0f0f0a0f0f0f00::a1F,gD::a6l,0xf0f0f0cffffffcc::a6g,g8::dM::a4l,g8::gI::a2V,g8::i4::a2V,g8::i4::a5s,g8::i4::a4q,g8::i4::d2::a0y,g8::i4::a4l,g8::i4::d2::S2,[g8,eG,d2,c8,k4,b0,b6],g8::dA::a1s,g8::dB::a1F,g8::e3::a5k,g8::e3::d2::J9,g8::a7A,g8::h2::d2::J4,g8::h2::d2::a0N,g8::h2::d2::I7,g8::pT::a1t,g8::i1::a5k,g8::aD::a1C,g8::bI::a1C,g8::d3::a24,g8::a8F,g8::a6L,g8::a9u,g8::a8G,g8::d3::a2S,g8::d2::r4::a0N,[g8,d2,c8,k4,p4,b0,d0],g8::d2::c8::k4::D6,[g8,d2,c8,k4,b0,b6,nL],g8::d2::c8::k4::zO,g8::d2::c8::eO::xT,g8::d2::c8::g7::yI,[g8,d2,c8,c9,j3,b6,e9],g8::d2::c8::W4,g8::d2::c8::Z4,g8::d2::c8::h0::yI,g8::d2::e7::J4,g8::d2::a5c,g8::d2::a5d,g8::d2::a5e,g8::d2::n9::J9,oQ::d2::c8::bK::xT,fD::aW::a1s,fD::e3::d2::T5,oR::a6l,oR::a2V,fE::a6l,fE::a68,eF::a8D,eF::a70,o2::0xfff0f0f0fff0000::a1s,o2::e3::d2::T5,o2::a6l,o2::a2V,o2::qM::I3,o2::a23,o2::a4q,o2::a3p,o2::d2::c8::q7::xT,o2::a8D,o2::d2::c8::g7::yN,o2::d2::c8::0xf0f0c0c0f0f0cccc::xT,o2::d2::c8::0xf0f0f000f0f0ff00::xT,o2::a70,o2::a8K,o2::d2::c8::U0,[o2,d2,c8,b0,0xffcfffcfffcfffcc,b6,d0],o2::d2::c8::Q9,o2::d2::cH::I8,gE::d2::c8::y6::xT,gF::a6l,gF::a2V,gF::d2::c8::a0N,oS::a1s,hW::a6l,hW::a7M,0xf0f0fff0f0f0f00::a6g,0xf0f33330f0f0000::a6g,oT::a1s,0xf0f3f3f0f0f0c0c::a6g,0xf0f5f5f00000000::d3::c8::bZ::F0,0xf0fcccc0000cccc::a6g,0xf0fcccc0c0ccccc::a6g,0xf0fcccccccccccc::a6g,bF::a1F,bF::a7i,bF::d2::c8::0xcfcffcfccfcffcfc::xT,bF::d2::c8::sG::xT,bF::a9P,bF::d2::c8::N9,[bF,d2,c8,b0,tU,b6,d0],bF::a8L,0xf0ff0f0f0f0f0f0::a1s,0xf0ffff00f0ffff0::a1s,s2::e3::a1q,s2::a9Q,s2::a6l,s2::i2::a1q,s2::d3::c8::dT::xU,s2::d3::a4g,s2::d3::c8::p4::xU,[s2,d3,c8,c9,b0,mM,b6],s2::d3::a2I,s2::d3::a1X,s2::d3::c8::c9::F0,s2::d3::a2C,s2::d3::a2q,s2::s3::I2,s2::a27,s2::d2::c8::aQ::xU,[s2,d2,c8,c9,b0,b6,w4],oV::a69,oW::a6A,aB::a6A,a9w,aB::a6U,aB::a6W,aB::a6E,aB::a6j,0xf3f0f0f00330000::a6g,oX::a7i,oY::a8M,cZ::a6O,cZ::a6h,cZ::a6v,b1V,cZ::a6B,0xfff0f0f0cff0c0c::a6g,0xfff0fcf00ff00cc::a6g,gG::a6D,0x1313000033330000::a6h,pA::d3::c8::bA::yE,pB::a71,aK::a7K,aK::a9R,aK::a9S,aK::a8N,pC::a6h,pC::a7K,0x2222f2f20000f0f0::a6h,pE::d3::c8::bA::xU,0x2a2a0a0a2a2a2a2a::a1r,0x2a2a2a0a2a2a2a0a::h2::I1,aW::a6D,aW::a71,aW::qW::a1m,aW::a6j,dM::a65,b2t,dM::a9L,fF::a6h,fF::a6W,kP::a6D,kP::a6j,hY::a6h,hY::a6W,0x3030101030303030::a9T,gI::a7A,0x3030300030303030::a66,pG::a6l,pG::a6g,0x30303000ffffff00::a6g,i4::pS::a1t,i4::a7A,i4::a5s,i4::eK::I3,i4::lF::a1m,i4::a4q,i4::a64,i4::a6L,i4::d3::a5x,i4::d3::c8::Z5,i4::a7Y,i4::d3::a4r,i4::d3::c8::T9,i4::a9T,i4::a65,i4::d3::a3n,i4::d2::c8::a0P,i4::d2::aQ::I6,i4::a66,i4::a9L,i4::d2::a3r,0x303030ff30303030::a6g,0x3030323230303030::a6h,0x3030330030303300::a6l,gJ::a8O,0x3030333330003300::a6g,0x3030333330300000::a6g,dN::a6h,dN::a7k,dN::a6j,0x3030baba30303030::a6h,eG::d3::c8::k4::xU,eG::a1q,eG::d2::c8::n9::xU,eG::a8O,0x3030ffff3000ff00::a6g,dA::a6h,dA::a6E,dA::a6j,dA::d2::a29,0x3030ffff3030ff30::a6g,0x3032303230303030::a6h,kQ::a6h,kQ::a6X,pH::a6Y,pJ::a6h,0x3131000033330000::a6h,0x3131303033333030::a6h,0x3232000030300000::a6h,0x3232222230300000::a6h,pK::a6h,pK::a7Y,dB::a7L,dB::a6o,dB::a8P,dB::d3::a1o,0x3232323230303232::a7a,0x3232323232303230::a7l,0x3300330033333300::d2::c9::mV::vK,pL::a69,0x3300333330003030::a6g]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7e:LevelN true b3w 6 b43:=levelStep_fast (nl:=241) (nx:=b3W) (decHints b3A 285 [0x9981b169c5544883,0x81df1744991b1b44,0x4fc4f4488440b6b8,0xb30c2df16f12512c,0x11b1b1331a9c34b6,0xf882a2df44214421,0xfbb998fbf10fbb60,0x449981b44aa81b10,0x23c9c1e428bb29c1,0x40088f440e844244,0xf00ecd4f0f1df018,0x3f7ffb0dffb0df98,0x2bf7b0303bcb1df0,0x4c4881e3d4fea0df,0x662df9c9c28f8d33,0x8f4bf1eafa8f448d,0x63762df1662df9ca,0xb03bdaa2df0b2df,0xfdb2dfc02df3b73b,0xb03444b0b2dffa2d,0xb1e1b003b962df04,0xc0df4b2df1e1b4b0,0x1dc2df11dea2dff,0x829c039c0379f1d1,0xbe92df63f35fab0e,0xb884b4b1b1b887b7,0x2df40070b7b7b1b1,0x510279f21b4f81dc,0x331e0acac3101d2,0x2101de4f1d105010,0x1e180030300329b8,434]) b3z b3U b3V rfl (by decide+kernel)
def b44:=[gK::a69,gK::a6j,kS::a69,kS::a9U,pM::a7N,pN::a69,0x3303ffff00000000::a1n,iA::e3::a13,iA::a6o,pO::a6h,0x3330000033303330::a6j,kU::a69,kU::a9V,pP::a69,w0::aX::a1t,w0::e3::a13,w0::i1::a13,w0::i1::d2::I9,w0::bG::a1t,w0::a6o,w0::d2::eM::I1,w0::a9W,w0::d2::a2u,w0::a6j,pQ::a13,aX::a9s,e3::dP::a1F,e3::gM::a13,e3::aZ::a1m,e3::dQ::a3k,e3::lE::a1m,e3::a9B,e3::a9X,e3::l7::a1H,e3::w9::a26,e3::d3::c8::lT::xU,e3::d3::c8::rX::xT,e3::d3::c8::bA::yF,e3::a7z,[e3,d3,c8,c9,fS,b0,b6],e3::a64,[e3,d3,c8,c9,b0,dY,b6],[e3,d3,c8,c9,jR,b6,d0],e3::a6L,e3::d3::c8::sS::xT,e3::a7Y,e3::d3::l4::Q6,e3::d3::lO::I1,e3::d3::a2Y,e3::d3::a1P,e3::d3::iP::I1,e3::d3::a1z,e3::d3::a1J,e3::d3::a3n,e3::d3::iT::I1,e3::d3::gU::Z1,e3::d3::gW::I1,e3::d3::k6::S0,e3::d3::a5r,e3::d3::a1Y,e3::d3::a2n,e3::d2::rP::I1,e3::d2::q7::B8,e3::d2::cG::B8,e3::d2::eN::Y5,e3::d2::i5::K5,e3::d2::a4v,e3::d2::n9::K5,e3::d2::cH::I1,e3::d2::lT::K7,e3::d2::a3Q,e3::d2::a3R,e3::d2::a5y,e3::d2::a5z,e3::d2::c9::o7::yN,e3::d2::c9::aF::yN,e3::d2::c9::fS::yL,e3::d2::a2Z,e3::d2::a5A,e3::d2::a5B,e3::d2::a4w,[e3,d2,c9,b0,mK,b6,d0],[e3,d2,c9,b0,dY,b6,j2],e3::d2::a3r,[e3,d2,c9,b0,eT,b6,j2],e3::d2::a3S,e3::d2::a5C,e3::d2::c9::a0J,e3::d2::a5D,[e3,d2,c9,b0,kD,d0],e3::d2::a5E,e3::a7Z,e3::k6::a1V,e3::k6::a1Q,0x3333000033333330::a9Y,iB::a7J,cE::a9Z,cE::d2::a3s,0x3333330033303300::a1t,h2::u5::a13,h2::i2::a13,h2::t6::I1,h2::iH::I1,h2::d3::a1u,h2::d3::a2v,h2::d3::a1W,h2::d3::a1V,h2::d3::a1B,h2::d3::I9,h2::lH::I1,h2::s3::I1,h2::eL::I1,h2::0xaaaaaaaa22222200::I1,h2::r2::I1,h2::0xaaaaaaaa888888aa::I1,h2::dR::I1,h2::w6::I1,h2::lI::I1,h2::a9U,h2::a7h,h2::d2::a4p,h2::d2::a5F,h2::d2::a3T,h2::a7J,h2::d2::0xcfcfcfff00000000::I1,h2::d2::a2b,h2::d2::a3t,h2::d2::a3a,h2::d2::a3u,h2::d2::sK::I1,h2::d2::a3b,h2::d2::0xf0f0f0f030303000::xT,h2::d2::T8,h2::d2::sL::xT,h2::d2::c9::0xf0f0f0f0f3f3f3f0::xT,h2::d2::c9::Z7,h2::d2::c9::lW::xT,h2::d2::a5G,h2::d2::a2L,h2::d2::a2F,h2::d2::a1L,h2::d2::a2w,h2::a90,h2::d2::a5H,h2::d2::c9::sY::xT,h2::d2::a3U,h2::a91,h2::d2::c9::0xfcfcfcff00000000::xT,h2::d2::c9::0xfcfcfcfff0f0f0f0::xT,h2::d2::c9::mF::vK,h2::d2::M5,0x3333330033333330::a1t,pT::a1t,0x3333332233333300::a13,0x3333333033333300::a1t,iC::a13,i1::eI::I2,i1::aZ::I2,i1::l7::a1x,i1::a6L,i1::d3::a1z,[i1,d2,c8,c9,lX,b0,b6],i1::d2::a4h,i1::a9s,i1::d2::rO::I1,i1::d2::fO::Q5,i1::d2::a4x,i1::d2::i5::L0,i1::d2::i5::U4,i1::d2::i5::U3,i1::d2::i5::I9,i1::d2::a4v,i1::a7Z,pU::a74,pV::a7h,fG::a68,fG::a74,dO::a7j,dO::a9U,dO::a7h,bG::a7x,bG::d2::a2Y,bG::a74,bG::a7h,bG::a90,kV::d2::a2v,0x333333f0333333f0::a1t,u5::a6D,u5::a64,u5::d3::a3V,u5::d3::c8::a0X,u5::a65,dP::d3::a2K,dP::a3K,dP::c8::M0,kX::a1m,i2::fH::a1m,i2::a3F,i2::a9x,i2::qI::a1m,i2::a6D,i2::a7z,i2::d3::a5q,[i2,d3,c8,c9,b0,j3],i2::a64,i2::a65,i2::c8::a5I,[i2,c8,c9,b0,mH,b6,d0],i2::c8::c9::a0Z,i2::c8::a5J,fH::a1m,0x5555ccccffffcccc::a6h,eI::a6q,eI::a18,eI::a1A,qF::a6p,qF::a1m,a9x,aZ::a7m,aZ::a6i,aZ::a18,aZ::a1A,qG::a1m,dQ::lD::a1q,dQ::a6o,dQ::a9M,dQ::a6F,0x5f5f0f0fffff0000::a6h,0x5f5f4c4cffffcccc::a6h,iF::a1q,qK::a6h,aL::a8F,aL::a8G,aL::a9C,aL::a8N,gN::bH::a2D,gN::a6L,lD::a1q,lE::a6i,0xa8a8fcfc0000fcfc::a6h,bH::d3::c8::aR::yE,aC::c8::c9::Z3,aC::a8Q,aC::a6i,[aC,c8,c9,b0,b6,nJ,d0],aC::a1x,aC::a1A,aD::a6y,aD::a8R,aD::a1C,aD::a6P,aD::a6Q,aD::a6i,aD::a1A,l7::a75,l7::a6Z]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7f:LevelN true b3w 6 b44:=levelStep_fast (nl:=241) (nx:=b3W) (decHints b3A 567 [0x360341e06ab621b3,0x6bf2560b236bf826,0x7b0dc0df1af6b882,0x10fbb7b00c8fe3f,0x372df13bc8f0863f,0xb030fa2df03172df,0x4b0b4b0170b0301c,0xf8f6baa2df6b4b03,0xf0f90df0db2dfc7f,0xb0581df04b372d,0x3004cf3004b34cb,0xd0403cbcc2df9b0,0x4b5520340d4b40f4,0xf5c1eab3b4b1e53b,0xfbfb01f1df2472d,0x1101b4b104b1414,0x4b2f0d1b4554b4b1,0xdf6b44142df4ab3e,0x9b0218cfce1df1e2,0x1b2af43b43b0b442,0xf4aa441b1baa441b,0x1250ffe4572df4d4,0x125672df3e49c225,0x44882e40b5e4025,0xfd0e01e4b1e040e,0x223fd452df0efd1e,0xe23892313e2872df,0x2df00bbaa441b1b0,0x2dfdc0df8dec8d8a,0xbbb0b006c6cece7,0xb212dfe72df3e0bb,0xb0b0bac0df9b0e08,0xb9bf72df00ac0dfb,0x2df782df3af0c6b6,0xb6b0076fb21df468,0xb6b882df6b6bbbf6,0x2df43942dfc72df6,0x1df792df6b09bf09,0xf0ec0bdf8f0ec49d,0xc086f9c009b3b2d,0xec70b00b00c0c0b0,0xe010d6d2df00b0c0,0xdf87cf9b89b4bd80,0x44006c40842dfb72,0xe400444b4b40edc0,0x1e4b7b7bbb0e7b1,0x6c344044044b4b1e,0x3036ba42dfd72df3,0x6bec492dfec392df,0xbf172dff82df6b44,0xfdfd3bf7b08074fc,0xffd00c8f0efdcbcb,0x7bbb0e7b10f10f58,0xfcb9b00e3f0efd7b,0xa12df10f009bec0d,0xb330334a92df0e03,0x92df6b6b08580df6,0x4b8b12df0bf8d8d8,0x992df892df992df8,0x833006b6b9b6b10f,0xb692df0b70a92df0,0xb6cbb7b0b9bfd3b7,0xf10fecec0cec0bb7,0x10f8d1bf8d8db6,0xfbbc92df1e7b1ebb,0xf7b7b69bab8d7fb6,0x89b660f880e63feb,0xb7bbb863f860f6c0,0x81d5a2df5b8e8f8a,9]) b3z b3U b3V rfl (by decide+kernel)
def b45:=[l7::a1N,l7::a76,l7::a6G,l7::a2a,l7::a3c,l7::a2s,l7::a92,l7::c8::a5K,l7::a1r,0xaa0aaa0aaaaaaa0a::a2a,qP::a77,0xaa8aaa8a88888888::a8Q,0xaa8aaa8aaa88aa88::a6y,0xaaa0fff00000fff0::a6h,w9::a9t,w9::a9F,w9::a7K,w9::iI::a1m,w9::a9R,w9::a9S,w9::a8N,eK::a1C,eK::a1A,lF::a6m,fJ::a1x,fJ::a1A,bI::a6y,bI::a1C,bI::a6P,bI::a1A,t6::a1N,t6::a2a,t6::a3c,t6::a2s,t6::a1r,iG::a2k,iG::a3c,iG::a1r,0xaaaa8a8aaaaa8888::a6y,iH::a2W,d3::rA::a1m,d3::lJ::a1x,d3::lK::I3,d3::0xbaba000030300000::a1m,d3::0xbaba303030303030::a1m,d3::iI::a2E,d3::a93,d3::a8S,d3::r4::a2v,d3::c8::l4::R9,d3::c8::l4::P6,[d3,c8,l4,c9,jJ,b0,b6],d3::c8::l4::N2,[d3,c8,l4,c9,b0,eT,b6],d3::c8::l4::L5,d3::c8::a2J,d3::c8::bY::I9,d3::c8::q7::I9,d3::c8::rR::I1,d3::c8::iO::I1,d3::c8::iP::I9,d3::a94,d3::c8::k4::W7,[d3,c8,k4,c9,b0,b6,nL],d3::c8::k4::I9,d3::c8::k4::I6,d3::c8::rS::I1,d3::c8::iR::I1,d3::a95,d3::c8::i5::L0,d3::c8::i5::U4,d3::c8::i5::I9,d3::c8::a4v,d3::a96,d3::c8::lR::I1,d3::c8::a4p,d3::c8::a5F,d3::a97,d3::c8::0xdcdc0000fcfc0000::I1,d3::c8::lU::I9,d3::c8::bA::g7::yF,d3::c8::bA::I9,[d3,c8,bA,c9,fU,b6,d0],d3::c8::aR::I9,d3::c8::aR::L9,d3::c8::0xddddddddffff0000::xU,d3::c8::0xdfdfccccffffcccc::I1,d3::c8::iT::I9,d3::c8::iV::I9,d3::c8::gW::I9,d3::c8::k6::L0,d3::c8::0xefefcccccfcfcccc::I1,d3::c8::bK::K1,d3::c8::bK::U1,d3::c8::g7::K1,[d3,c8,g7,c9,b0,nG,d0],[d3,c8,g7,c9,b0,e9,g3],d3::c8::g7::L9,d3::c8::g7::O0,d3::c8::g7::Z5,d3::c8::g7::P7,d3::c8::g7::a0Z,d3::a8R,d3::c8::g7::N5,d3::c8::g7::T9,d3::a8T,d3::c8::bZ::I8,d3::c8::0xf0f0a0a0ffff0000::I1,d3::c8::0xf0f0aaaaf0f00000::I1,d3::a8U,d3::a8V,d3::c8::i9::L9,d3::c8::i9::T7,d3::c8::i9::L1,d3::c8::c9::iY::xY,[d3,c8,c9,j9,cC,b0,b6],d3::c8::c9::j9::yP,[d3,c8,c9,j9,b0,jY,b6],a7z,d3::c8::c9::j9::F0,d3::c8::c9::j9::zS,d3::c8::c9::j9::zG,a9y,d3::c8::c9::0xf0f50000f0ff0000::xT,d3::c8::c9::0xf0fa0000f0f00000::xT,d3::c8::c9::jB::xT,d3::c8::c9::u7::yI,d3::c8::c9::u7::C2,d3::c8::c9::u7::xY,d3::c8::c9::0xf1f10000f3f30000::xT,d3::c8::c9::0xf2f20000f0f00000::xT,d3::c8::c9::0xf2f22222f0f00000::xT,d3::c8::c9::jE::xY,d3::c8::c9::gX::xY,d3::c8::c9::0xf5f5c4c4ffffcccc::xT,d3::c8::c9::0xf5f5f0f0ffff0000::xT,d3::c8::c9::dD::xY,d3::c8::c9::dD::yV,d3::c8::c9::E4,d3::c8::c9::0xfa00fafaf000f0f0::xT,b3f,[d3,c8,c9,z2,b0,b6,vH],d3::c8::c9::z2::xY,d3::c8::c9::z2::wD,d3::c8::c9::sU::xT,d3::c8::c9::0xfafac8c8f0f0c0c0::xT,d3::c8::c9::aE::xY,d3::c8::c9::0xfafafa00f0f0f000::xT,d3::c8::c9::l0::yI,d3::a98,d3::c8::c9::sX::xT,[d3,c8,c9,k1,h0,b0,g3],[d3,c8,c9,k1,b0,b6,vI],d3::c8::c9::k1::xY,[d3,c8,c9,k1,b0,l5,d0],d3::c8::c9::E1,d3::a99,d3::b0a,d3::a5P,d3::c8::c9::0xfcfca8a8fcfc0000::xT,d3::c8::c9::o7::xY,d3::a8W,d3::c8::a5H,d3::c8::c9::h0::yI,d3::c8::c9::h0::yV,d3::c8::c9::fS::vL,d3::a8X,d3::c8::c9::0xfdfdccccffffcccc::xT,d3::c8::c9::0xfefe0000fcfc0000::xT,d3::c8::c9::0xfefeccccfcfccccc::xT,[d3,c8,c9,b0,mH,b6,g3],[d3,c8,c9,b0,x9,b6,g3],[d3,c8,c9,b0,j3,dH,b6],[d3,c8,c9,b0,j3,jX,b6],[d3,c8,c9,b0,j3,b6,l5],[d3,c8,c9,b0,j3,b6,f1],[d3,c8,c9,b0,j3,b6,i7],[d3,c8,c9,b0,j3,l5],[d3,c8,c9,b0,hA,b6,g3],[d3,c8,c9,b0,aS,b6,g3],[d3,c8,c9,b0,t8,b6,g3],[d3,c8,c9,b0,mN,b6,g3],[d3,c8,c9,b0,tV,b6,d0],[d3,c8,c9,b0,bQ,b6,g3],[d3,c8,c9,b0,tY,b6],[d3,c8,c9,b0,mR,b6,g3],[d3,c8,c9,b0,mS,b6,g3],[d3,c8,c9,b0,mU,b6,g3],[d3,c8,c9,b0,dY,b6],d3::b0b,[d3,c8,c9,b0,mW,b6,d0],d3::a8Q,[d3,c8,c9,b0,0xffddccccffffcccc,b6,d0],[d3,c8,c9,b0,uF,b6,d0],[d3,c8,c9,b0,y5,b6,vJ],[d3,c8,c9,b0,y5,b6,g3],d3::b0c,d3::b0d,[d3,c8,c9,b0,0xfff0aaa0fff00000,b6,d0],d3::c8::a5C,[d3,c8,c9,b0,aI,b6,g3],[d3,c8,c9,b0,jW,b6],[d3,c8,c9,b0,0xfffa0000fff00000,b6,d0],[d3,c8,c9,b0,jZ,b6,d0],[d3,c8,c9,b0,uM,b6,d0],d3::c8::a5D,[d3,c8,c9,b0,cQ,b6,g3],d3::a3L,d3::c8::c9::j3::wA,d3::c8::c9::tO::vK,d3::c8::c9::jR::vK,d3::c8::c9::hC::xV,d3::c8::c9::n8::xZ,d3::c8::c9::n8::xW,d3::c8::c9::n8::yD,a6L,d3::c8::c9::n8::vO,d3::c8::c9::fU::vK,d3::c8::z2::P7,d3::c8::z2::I6,d3::c8::z2::J1,d3::c8::cO::J8,d3::a49,d3::c8::gY::J1,d3::c8::aE::I4,d3::c8::aE::xY,d3::c8::l0::L7,d3::c8::l0::U6,d3::c8::l0::a0X,d3::c8::k1::I6,d3::c8::a5E,d3::c8::h0::N5,d3::c8::h0::T9,d3::c8::mC::xT,d3::a2t,d3::a3M,d3::fN::a1u,d3::fN::I9,d3::cF::a12,d3::l4::K9,d3::l4::Q6,d3::e7::a12,d3::e7::sC::I1,d3::a78,d3::a79,d3::a8a,d3::e7::a1V,d3::b0e,d3::a8b,a9p,d3::a8c,d3::e7::a1Q,d3::b0f,d3::a8d,d3::a8e,d3::iO::I1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7g:LevelN true b3w 6 b45:=levelStep_fast (nl:=241) (nx:=b3W) (decHints b3A 718 [0xf88592dfd8fbbbb,0x972dff0f5b5bf0ff,0xab10f0b896e0df99,0x2df9996f81e00e5b,0xcf880e5bfb99fdc9,0x8fb0cf7bbbb6f5b0,0x852df1d1d6a2df00,0x7b00b0e5bab10f0b,0xf6b0c77469b0b9b8,0x82df6c2df7e0dfcb,0x7b7b6b2c7bfd2dff,0x2dfe72df4392df8d,0x1b4bbba81b1b4449,0x1e44b4b40eec81b8,0x4bbb4b1e7bbbbb00,0xb8aa81b1b441b84b,0xb4bbb1b81b81b7bb,0x994b1e1b7a2df884,0xb991b800445b4b44,0x1b881b1b994b4b81,0xb0e01baa1b1b005b,0x991b1b00aa041b1,0xba60b0b1baa1b1b0,0x1b41ba1b61b1b440,0xb9bacec07cf464aa,0x305af8a2df8bb88b,0x5b2df09c0cb06b0,0x116bf159f3b8cf8,0xc330316af0370b18,0x87af3bacac1ac01a,0x70b100118122df03,0xb007c6f10060f03,0xb9af8af962dfc6f7,0xac2df1044b4b3316,0xf70bdaf9b862df8d,0x98f6ba8f9c007b2d,0x2df7b7b0f90df18f,0xf4c2df0340349c66,0xac330049c16b1c2d,0xac672dfeb0df0308,0xccb2df41c7b7b38f,0x3730c03000e344a,0x2dfaaf0330e03030,0xf10fec336b6bec3e,0xdf6bfcfa62dfeb2d,0xf6b03004952df1b2,0x4f2c2dfec6b05c2d,0xffb2df1e6bd42df8,0xbc42df6b6b0c0c84,0x1403106b93f6b006,0x2df9c08f3f4b19c0,0x2df4b9c6c6c48f99,0x9c08f9c9cf32df7c,0x3409c009c039c010,0xb0380033001109c0,0x30478f09f0c0b76,0xc03acec0e0c00cb4,0xc0d0df73376b0ce,0xb0b1e0e7f04719f7,0xcaf00333b000e34,0xf036b00e30e03403,0xb40b4040043cf33c,0xb622df6b8877444,0x2df3b9b722df6b6b,0xb6b0b36f26fd3f82,0xe0b6bd3f1e6bd3f6,0xdfc6fcbcb0b0b6c0,0xcfb2df05c2dfc22,0xfd6f07b02c2df18f,0xf082df60f7beb60,0x2df29f7beb888bf6,0xc6c6c2df60f60fd2,0xfb2df372df6c2df6,0xe0f90dff90df93f,0x2df1c2df0eb0c2df,0x17c2dfec2c2df04c,0x22dfac2df887c2df,0xe4ec04040e0400e,0x59f12e0481df0e0,0xfcc2df0e08cf1001,0xd01d32df0d00c32d,0x83f0e0110e32df0,0xd2dfbd3d2df00101,0x5f69f10e4b382df2,0x100d10e04144009,0xba3f89b1e86b1010,0x232df6b86]) b3z b3U b3V rfl (by decide+kernel)
def b46:=[d3::b0g,d3::b0h,lH::a8f,qT::a8g,s3::a1S,s3::a6u,s3::a7b,s3::a1U,s3::a6H,s3::a1G,qU::b0i,qV::a6u,0xaaaaaaaa20202222::a6u,r2::a7b,r2::c8::0xf0f0a0a0f0f08080::xT,r2::a1U,r2::c8::c9::0xfafa0000f8f80000::xT,r2::a1G,r2::a7n,r2::c8::c9::tX::vK,qX::a1S,0xaaaaaaaa8a8a0000::a7o,0xaaaaaaaa8a8a8888::a6u,dR::a1G,0xaaaaaaaaa8a80000::a7p,0xaaaaaaaaa8a88888::a6H,w5::a7o,w5::a6u,w5::c8::0xddddccccddffcccc::I1,w5::c8::0xf0f0a0a0f0f0a000::xT,w5::a1U,w5::c8::c9::0xfafa0000faf00000::xT,w5::a7p,w5::a6H,w5::a11,qY::a1G,0xaaaaaaaaaaa00000::a7n,w6::a7o,w6::a6u,w6::a7b,w6::a7p,w6::a6H,w6::a7n,qZ::a8g,lI::a8f,d2::0xc3c3f0f0c3c3f0f0::I3,d2::l3::a2L,d2::l3::a3W,b2u,d2::l3::Q7,d2::l3::a03,d2::l3::a5R,d2::eM::c8::g7::E8,d2::0xcccc00ffcccccccc::I1,d2::0xcccc0f0fcccccccc::I1,d2::r4::a3t,d2::r4::a3u,d2::r4::a5G,d2::r4::a2L,d2::r4::c9::zI,d2::rL::a2L,d2::c8::aQ::L0,d2::c8::aQ::K1,d2::c8::0xccccffff33330000::xU,d2::c8::0xccccffffffff0000::xU,d2::c8::0xcccfccccffffcccc::I1,d2::c8::0xcccfffffcccccccc::I1,d2::c8::0xccfcccccffffcccc::I1,d2::c8::0xccfcffffcccccccc::I1,d2::c8::q7::T8,d2::c8::0xccffccccfcfffcfc::I1,d2::c8::cG::L0,d2::c8::0xcf00cfcfcc00cccc::I1,d2::c8::0xcf00cfcfcf00cf00::I1,d2::c8::eN::Q7,[d2,c8,eN,c9,b0,hG,d0],d2::c8::0xcfcf0000cccccccc::I1,d2::c8::k4::0xcfcf0f0fcfcf0000::xT,d2::c8::k4::L4,d2::c8::k4::N5,[d2,c8,k4,b0,f3,i3,d0],d2::c8::k4::mX::xX,d2::c8::0xcfcf00cfcfcf0000::I1,d2::c8::fO::U4,[d2,c8,fO,c9,b0,b6,vG],d2::c8::0xcfcfcccc0000cccc::I1,d2::c8::0xcfcfcccccf00cc00::I1,d2::c8::i5::M5,d2::c8::i5::N1,d2::c8::i5::Q3,d2::c8::i5::L4,d2::c8::i5::N5,d2::c8::i5::N8,d2::c8::lS::I1,d2::c8::0xcfcfcf00cf00cf00::I1,d2::c8::gT::L2,d2::c8::0xcfcfcfccffffffcc::I1,d2::c8::n9::K1,d2::c8::rT::I6,d2::c8::cH::Z9,d2::c8::rU::I1,d2::c8::0xcfcfffffcfccffcc::I1,d2::c8::rW::I1,d2::c8::0xcfffcfcf00ff0000::I1,d2::c8::0xcfffcfcfccffcccc::I1,[d2,c8,bK,b0,jX,b6,d0],d2::c8::0xf00ff0f0f00ff0f0::xT,d2::c8::0xf030f000ff33ff00::I1,d2::c8::0xf030ff33f000ff00::I1,[d2,c8,g7,c9,b0,uS,d0],d2::c8::g7::a0P,d2::c8::g7::W9,[d2,c8,g7,b0,tT,b6,d0],d2::c8::g7::Z9,[d2,c8,g7,b0,f3,cI,d0],d2::c8::g7::a0K,d2::c8::g7::a0L,d2::c8::g7::S1,d2::c8::u6::W9,d2::c8::u6::S1,d2::c8::sE::K5,[d2,c8,p4,c9,sQ,b0,d0],[d2,c8,p4,c9,b0,j8,d0],[d2,c8,p4,c9,b0,aH,d0],b2v,[d2,c8,p4,c9,h4,e9,d0],d2::c8::0xf0f000fff0f00000::I1,d2::c8::0xf0f00f0ff0f00000::xT,d2::c8::sH::J5,d2::c8::sH::xT,d2::c8::0xf0f03333f0f00000::I1,d2::c8::0xf0f03333f0f0f0f0::I1,d2::c8::y6::sM::xT,d2::c8::y6::jC::xT,d2::c8::0xf0f0c0c0f0ffc0cc::I1,b2w,d2::c8::dU::K5,d2::c8::0xf0f0ccccffffcccc::I1,d2::c8::w1::lW::xT,d2::c8::0xf0f0f000f3f3f300::I1,b2x,d2::c8::0xf0f0f0c0ffffffcc::I1,d2::c8::c9::fP::yL,d2::c8::c9::0xf0f0f0ffc0c0c0cc::xT,d2::c8::c9::0xf0f0f0fff0f00000::xT,d2::c8::c9::0xf0f0f0fff0f0f000::xT,d2::c8::c9::cA::yM,d2::c8::c9::iX::zW,d2::c8::c9::0xf0f0f3f3f000f300::xT,d2::c8::c9::0xf0f0f3f3f0f00000::xT,d2::c8::c9::0xf0f0f3f3f0f0c0c0::xT,d2::c8::c9::0xf0f0ff00ffffff00::xT,[d2,c8,c9,j9,sQ,b0,b6],[d2,c8,c9,j9,b0,p9,b6],[d2,c8,c9,j9,b0,hB,b6],[d2,c8,c9,j9,b0,b6,w4],[d2,c8,c9,j9,b0,b6,aH],[d2,c8,c9,j9,p9,b6],d2::c8::c9::0xf0ffc0ccf0f0c0c0::xT,d2::c8::c9::jB::yK,d2::c8::c9::0xf0fff0fc00ff00cc::xT,d2::c8::c9::0xf300f3f3f000f0f0::xT,d2::c8::c9::lZ::yI,[d2,c8,c9,k1,b0,eU,d0],[d2,c8,c9,cB,o7,b0,d0],[d2,c8,c9,cB,aF,b0,d0],[d2,c8,c9,cB,b0,0xfffcff00ffffff00,d0],d2::c8::c9::cB::yN,d2::c8::c9::o7::yT,d2::c8::c9::0xfcfcccccfcffcccc::xT,b2y,d2::c8::c9::dE::yN,d2::c8::c9::0xfcfcfc00ffffff00::xT,d2::c8::c9::0xfcfcfcccffffffcc::xT,d2::c8::c9::aF::D4,d2::c8::c9::0xfcfcfcffcccccccc::xT,d2::c8::c9::fS::zW,d2::c8::c9::sZ::xT,b2z,d2::c8::c9::cC::zW,d2::c8::c9::tA::xT,d2::c8::c9::0xfcfcfffffc00ff00::xT,d2::c8::c9::0xfcfcfffffcccffcc::xT,d2::c8::c9::tB::xT,d2::c8::c9::tC::xT,d2::c8::c9::0xfcffccccfcfccccc::xT,d2::c8::c9::0xfcfffcfc00ff0000::xT,d2::c8::c9::0xfcfffcfccccccccc::xT,d2::c8::c9::0xfcfffcfcccffcccc::xT,[d2,c8,c9,b0,0xff00ff33f000f030,b6,d0],[d2,c8,c9,b0,j3,tI,b6],[d2,c8,c9,b0,j3,0xff00ffffffff0000,b6],[d2,c8,c9,b0,j3,b6,w4],[d2,c8,c9,b0,tI,b6],[d2,c8,c9,b0,j8,p3,d0],[d2,c8,c9,b0,tM,b6,g3],[d2,c8,c9,b0,0xff03ffff00000000,b6],[d2,c8,c9,b0,tQ,b6,g3],[d2,c8,c9,b0,mL,b6,aJ],[d2,c8,c9,b0,0xff0fffff000f0000,b6,d0],[d2,c8,c9,b0,0xff30ffff30303030,b6,d0],[d2,c8,c9,b0,0xffccffcfcccccccc,b6,d0],[d2,c8,c9,b0,dY,b6,bD],[d2,c8,c9,b0,0xffccfffff0c0f0f0,b6,d0],[d2,c8,c9,b0,0xffccfffffcccfcfc,b6,d0],[d2,c8,c9,b0,0xffcfcccccccccccc,b6,d0],[d2,c8,c9,b0,0xffcfccccffcccccc,b6,d0],[d2,c8,c9,b0,0xffcfffcccccccccc,b6,d0],[d2,c8,c9,b0,dJ,b6,g3],[d2,c8,c9,b0,0xffcfffcfffcfcccc,b6,d0],[d2,c8,c9,b0,y5,cI,d0],[d2,c8,c9,b0,0xfff0ccc0ffffcccc,b6,d0],[d2,c8,c9,b0,jW,b6,j2],[d2,c8,c9,b0,0xfff0ffff00f00000,b6,d0],[d2,c8,c9,b0,0xfff0ffffccc0cccc,b6,d0],[d2,c8,c9,b0,uJ,b6,d0],[d2,c8,c9,b0,uK,b6,d0],[d2,c8,c9,b0,jZ,d0,g3],[d2,c8,c9,b0,0xfffcccccffffcccc,b6,d0],[d2,c8,c9,b0,0xfffcffffcccccccc,b6,d0],d2::c8::c9::p9::vW,d2::c8::c9::j3::zC,d2::c8::c9::j3::A7,d2::c8::c9::j3::zT,d2::c8::c9::mJ::zH,d2::c8::c9::y7::H4,d2::c8::dW::J9,d2::c8::bL::I6,d2::c8::k7::a04,d2::c8::k7::N1,d2::c8::k7::N8,d2::c8::k7::C7,d2::c8::k7::S1,d2::c8::jB::I7,d2::c8::u7::J9,d2::c8::k1::Q3,d2::c8::k1::L4,[d2,c8,k1,b0,f3,d0,g3],d2::c8::k1::zO,d2::c8::o7::L4,d2::c8::h0::Z3,d2::aQ::a1z,d2::0xccccccf0ccccccf0::I1,d2::0xccccccffcccccc00::I1,d2::y9::a1u,d2::y9::a2f,d2::y9::a2v,d2::y9::sJ::I1,d2::y9::a2L,d2::y9::a1L,d2::y9::a1B,d2::y9::c9::0xfcfcfcfffcfcfcfc::xT,a66,d2::0xccccccffccccccfc::I1,d2::dC::a1E,d2::dC::a1w]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7h:LevelN true b3w 6 b46:=levelStep_fast (nl:=241) (nx:=b3W) (decHints b3A 241 [0x31e43372b1e30e07,0x6b0b00e3746b0303,0x117413300332df6b,0xf4b4b116b0b14403,0x41b1b1e0a001b11c,0xaa041b1b0e01baa0,0xb0b1b9caa1b1b2e0,0xba1b61b1b440ba60,0xa6f521c64aa1b41,0xd8f1b3b8f2e92df1,0xcd2df1bd2dff92df,0x12a2df61351472df,0xf60f6c0b622ea2df,0x8492b9c9c09a60,0xf9c5bf9c26c5b1e3,0x4b2df02219b2772d,0x336b2df35b2df3,0xc3203100b807b00b,0x7b2df330b603280e,0xf1e0b3223cf32cf3,0xf00991b1b00acb2d,0xdfe8f9d2df1bc92d,0x6febf2284b81b7c2,0xb440b1b2fb9d2dfb,0x641b0e460baa1b1,0x2440e]) b3z b3U b3V rfl (by decide+kernel)
def b47:=[[d2,dC,c9,b0,0xffccffcfffccffcc,b6,d0],d2::0xccccf0f0cccccccc::I1,d2::lN::a1E,d2::cF::a1P,d2::cF::a3s,d2::0xccccffcfcccccccc::I1,d2::0xccccfffccccccccc::I1,d2::l4::a1z,d2::e7::a2Y,d2::e7::0xccfcffffccfcccfc::I1,d2::e7::a1P,d2::e7::a2m,d2::a4d,d2::e7::a1z,d2::e7::a1J,d2::e7::a3Q,d2::e7::rW::I1,b2A,d2::e7::a2G,d2::e7::sD::I1,b2B,d2::e7::u6::I6,d2::e7::a2b,d2::e7::a3a,d2::e7::sI::I1,d2::e7::a3b,d2::e7::i9::P1,d2::e7::a2L,d2::e7::a4C,d2::e7::a3W,b2C,d2::e7::c9::sP::xT,d2::e7::c9::0xf0fcf0fff0fcf0fc::xT,d2::e7::a20,d2::e7::a2w,d2::e7::a4z,d2::e7::a1Y,d2::e7::c9::mB::xT,d2::e7::a2n,d2::e7::a2Z,d2::e7::a5S,d2::e7::c9::tC::xT,b2D,d2::e7::a5T,d2::e7::a3X,d2::e7::c9::a04,d2::e7::a3f,[d2,e7,c9,b0,j8,i3,b6],b2E,d2::e7::a4w,d2::e7::a5U,[d2,e7,c9,b0,0xff0cff0fff0cff0c,b6,d0],d2::e7::a3y,d2::e7::a2N,d2::e7::a2x,[d2,e7,c9,b0,0xff30ff00ff30ff30,b6,d0],d2::e7::a3Y,[d2,e7,c9,b0,0xffc0fff0ffc0ffc0,b6,d0],d2::e7::a4D,b2F,d2::e7::a2M,d2::e7::a4A,d2::e7::a3g,[d2,e7,c9,b0,nB,b6,d0],d2::e7::a3z,b2G,[d2,e7,c9,b0,nE,b6,d0],d2::e7::a3Z,[d2,e7,c9,b0,0xfffcfffffffcfffc,b6,d0],[d2,e7,c9,b0,uN,b6],d2::e7::c9::b0::xS,d2::e7::a07,d2::e7::a03,d2::e7::a5V,d2::e7::a5R,d2::e7::a30,d2::e7::bM::I6,d2::q7::c9::sW::xT,d2::q7::a3r,d2::k4::a2Z,d2::iR::a1w,d2::i5::i9::I8,d2::i5::a2Z,d2::i5::a2g,d2::i5::a4E,d2::i5::a5W,d2::i5::a2y,d2::i5::a31,d2::n9::a3x,d2::n9::a2g,d2::n9::a2y,d2::cH::a1w,d2::dT::a2w,d2::dT::a1w,bW::a6q,bW::a1x,0xaaaafafa8888f8f8::a1m,0xaaaafafaaa00faf0::a1m,rB::a6p,rB::a1m,bJ::a6n,bJ::a6i,bJ::a1x,0xaafaaafa00f0aafa::a1m,rD::a1m,0xaafaaafaaafa00f0::a1m,c8::bA::a1V,c8::bA::a1Q,c8::aR::a1V,c8::aR::a1Q,c8::iV::a1V,c8::gW::a1V,c8::k6::a5I,c8::k6::a5J]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7i:LevelN true b3w 6 b47:=levelStep_fast (nl:=241) (nx:=b3W) (decHints b3A 130 [0xe0200aa1b1b0e01b,0x2df1d1b1b1204cf2,0xe1b582dfdc2df35,0x21d2c4f1d1d79f1d,0x49f1139f1b1b11d1,0xc08d2df6cf102210,0xaa1b1b0044059f2,0x21b10069faa1b1b0,0x222b0e2bd2df21d2,0x3e46b024f21cd2df,0x6b6b004400440c,0x6bac1e6bac440b4,0x632df6b005b5b0,0x3b3bc5fce0df9b4b,0x9b7b]) b3z b3U b3V rfl (by decide+kernel)
def b4R:L LN:=(((b40++b41)++(b42++b43))++((b44++b45)++(b46++b47)))
theorem b3I:LevelN true b3w 6 b4R:=LevelN_append (LevelN_append (LevelN_append b7b b7c) (LevelN_append b7d b7e)) (LevelN_append (LevelN_append b7f b7g) (LevelN_append b7h b7i))
def b3K:=toC16 b4R
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b3J:1906=b4R.length:=by decide+kernel
def b48:=[0xff0000::a68,0x33330000::b0j,0x33333300::a6l,kE::b08,cK::b1c,cK::b1d,cK::a6l,cK::b03,[l1,aN,d2,c8,c9,h0,b0,d0],l1::aN::a14,l1::d6::d2::O5,l1::d6::a9z,l1::d6::a6T,l1::d6::a8C,l1::d6::a6C,l1::d6::a6K,l1::d6::a4k,l1::b2H,l1::b2I,l1::b1c,l1::b1d,l1::b3g,l1::b2J,l1::b1e,l1::b1J,l1::s2::a1n,l1::b2K,l1::b2L,l1::a6l,l1::a7x,l1::a7B,l1::b0j,l1::b2M,l1::b03,l1::b08,l1::b3h,l1::b1K,l1::a7j,[l1,d2,c8,c9,k1,h0,b0,d0],l1::d2::a5q,l1::b1k,l1::b1L,l1::a68,l1::b1v,l1::b2N,l1::b1M,l1::b2O,l1::b2P,cT::w8::a1n,cT::b1c,cT::b1d,cT::b1e,cT::b2Q,dL::w2::a1n,dL::i0::a44,dL::b1J,dL::a6l,dL::b2R,0x3300000000::a6g,hI::l2::a1s,hI::a6l,hI::a7M,0xfc000000fc::a6g,w2::a7Q,w2::b0S,w2::b1J,w2::b1f,w2::a6l,w2::a6A,w2::a6h,w2::a6U,w2::a7M,w2::d2::rL::I1,w2::b0Q,w2::b2S,w2::b2R,w2::d2::c8::sJ::I1,w2::b2T,w2::b09,w2::b0W,[w2,d2,c8,c9,b0,b6,aM],w2::a6M,w2::a9O,w2::a66,w2::a6j,0xff000000cc::a7q,0xff000000cc::a6g,0xff000000f0::a6g,bS::a7Q,bS::b0V,bS::a6O,bS::a6h,bS::a6U,bS::a6v,bS::d2::c8::u6::xT,bS::b01,bS::b0Z,bS::a6j,hJ::b1c,hJ::b1d,hJ::b0l,0x333000003330::a6g,w8::a7Q,w8::b1N,w8::b0V,w8::b1c,w8::b1d,w8::b0S,w8::b1e,w8::a6h,w8::b0Q,w8::b2S,w8::b2Q,w8::d2::c8::sI::I1,w8::b2U,w8::b09,w8::b1W,w8::b01,w8::b0X,[w8,d2,c8,c9,b0,b6,aT],w8::a6j,0x333300003030::a6g,0x333300003300::a6g,cU::b1w,cU::a72,cU::b02,cU::a6o,cU::a67,0xccfc0000ccfc::a6g,0xccff0000cccc::a6g,0xcfcf00000000::a6g,eX::b04,eX::b1g,eX::a6g,0xeeee0000cccc::a6h,eY::a7Q,eY::a6U,eY::b01,eY::a84,eY::a6j,i8::a7Q,i8::b3i,i8::b3j,i8::b2V,i8::b1c,i8::e4::a85,i8::e4::a6B,i8::b1d,i8::b2W,i8::b3k,i8::b3l,i8::b3m,i8::i0::a6B,i8::b3n,i8::a7q,i8::b3o,i8::s5::a1s,i8::b0n,i8::b3p,i8::b3q,i8::e2::d2::c8::N9,i8::e2::a8L,i8::b0l,i8::l2::a1s,i8::a7g,i8::b3r,i8::a6l,i8::b05,i8::b1X,i8::b1O,i8::b1x,i8::b1l,i8::a6o,i8::a8B,i8::a8h,i8::a7a,i8::a7D,i8::a7l,i8::a7r,i8::d2::eM::L6,i8::b03,i8::b2X,i8::a7i,i8::b1P,i8::b06,i8::b01,[i8,d2,c8,c9,b0,cI,d0],i8::a6N,i8::a84,i8::b0p,i8::a6j,nO::cM::a1s,0xf0f0fffff0f0::a6g,0xf0ff0000f0f0::a6g,0xf3f30000f0f0::a6g,kF::b1m,kF::a6h,0xfcfc00000000::a6g,0xfcfc0000cccc::a6g,aN::b0V,aN::b1a,aN::b1y,aN::a6h,aN::d2::c8::c9::h0::zX,aN::a85,0xfcfcfcfcfcfc::a6g,0xff0f00000000::a6g,0xff0f0000ff00::a6g,0xff300000ff30::a6g,0xff330000ff00::a6g,0xffaa0000ff00::a6h,0xfff000000000::a6g,0xfff00000ff00::a6g,bO::a6V,bO::a6O,bO::eK::a1m,bO::b1z,bO::a6h,bO::a6v,bO::a6B,0xfff0fff0fff0::a6g,0xfffc0000fffc::a6g,d6::bT::a1n,d6::b3s,d6::b3t,d6::y0::a1q,d6::b3u,d6::i6::a6A,d6::i6::a1q,d6::i6::a6h,d6::i6::a6U,d6::i6::a6M,d6::i6::a84,d6::b2H,d6::b2o,d6::hP::a6g,d6::gA::a6g,d6::b2I,d6::e4::e2::a14,d6::e4::a73,d6::e4::a6A,d6::e4::a1q,d6::b2V,d6::e4::a6U,d6::e4::a6M,d6::b1c,d6::e4::d2::c8::a0G,d6::b2q,d6::b1d,d6::z0::a6g,d6::i0::a1q,d6::b2Y,d6::o6::a1q,d6::fC::a6g,d6::b1Y,d6::e2::a6A]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7j:LevelN true b3w 7 b48:=levelStep_fast (nl:=1906) (nx:=b3K) (decHints b3A 4119 [0xe65b6ab818df0660,0xb8df3b8df61d8df0,0xe1908df01102b66,0x311b2b0e1438df1b,0xdf0b443b3b444b43,0xf6454d4b76df4766,0x110e45545546a86d,0x8df844ab1e41b44,0xbb5f374f5c205c21,0xdf36e3df8e3dfcb3,0xb41b4560b3b63604,0x466df0b443b3b444,0x44d4e4aa456654d4,0xe28ab3b38df3cb3b,0x42244b40e80e42b0,0x10f53dfa14400aa4,0x4e1a001e1e33df01,0xf263dff33df063df,0x3f143df363df043d,0x663df243df563dfa,0x440763dfa4343df,0x3f11000e41b443df,0x84f5ab9b899b11aa,0xb3b5560b8639b35b,0xf7c560b3b6353abc,0xdfbb89c3e0df5b4d,0x37c27ab4df29beb4,0xd29b0f4df7c2bb82,0x9b705df2d2bb8232,0x185df02b2b03d2b7,0xfdb0e2b992b385df,0x9c5dfcb800330075,0xcb8db3ab3db25ab5,0x444b5545ab5a06df,0xdf4366df0b443b3b,0x46b86df6454d4c76,0xb5b04aa0e4aa4455,0xb3f6df3b8b05b0e7,0xf6df65b3b98893b5,0xf3d5b003b3b5b68,0x5b5b00e5b84f10f1,0x44b48b0487b7b400,0x4417df0b4498891b,0x2c44aa00ba0df9b4,0xf01100aa0445b4b4,0x11538df1b0e19f7d,0xb39b39b7b3311b00,0x5abab353cb3b5aba,0x7c35c6e8dfaf7df8,0xccc48df7c2a48df3,0xbf7df89cdb89f12f,0x2b2b0db2db868df,0x2b222b238dfcf7df,0x98dfe88df2bd88df,0xb41e28331e02b2b2,0x2b222b2b9c2b0e82,0x6c5b9c0e2b00e22b,0xc5b5b93f2b2b6c9c,0xdfdf7df7b02b2b09,0x8dffb2f98df397d8,0x363db60b7b2b3cd9,0x338dfef7df0770db,0xdf7761d8df6775b7,0x9b60b83372b004b8,0xdb363560b7b9b363,0x60b8db263db60b7b,0x25abbb842b3c2235,0xa11202dfa193f13c,0xb03530dcb3b115d1,0xb8237c2d5f3560b3,0x38f7df7b87f37c2b,0x5f39978df02c78df,0x2e67671b7797f67c,0xb4330e677ab7767a,0xbb8232d26766ab40,0xb5540af3705df2d2,0x266df0b443b3b444,0x86df6454d4d76df4,0xf0d1b4664554546b,0xdf7baa4660e40d1d,0xf78df02188df37f7,0x99f1b2e094f35b9,0xdf4df61e0a060922,0x6205df0b0e6f55df,0x1b644991b1b46a2e,0xf0b663b0b66fa6df,0xb4646a0e64d6b56d,0xb663b0b66aa441b1,0xb67e8df1b6c17df0,0x1b4116a6038df66f,0xb61b1b440ba60b0b,0x1068064aa1b41ba1,0xa0e692261166996,0xba1b6440ba60b033,0x100b23df4b5e0641,0x70e0f0ac08cf040f,0x7072e0b3f4b0e07,0xf295c4c4df3d4df0,0x5df26cc905df265d,0x1ac5df90dc5df080,0x6df60b60b611b629,0xe41b46a0e64d6f7,0xe07070ab012e0100,0xb0801100fd7df4b3,0x3e0770073e070707,0xfb0328df0a28df1b,0x1b1b0e01b00a0ab0,0x8e8df1b60b60b604,0xb46a0e6fb6f28df6,0x61b1b440ba60b0b1,0xb2e0646a1b41ba1b,0x60fb0138df099f1,0xdf041b1b0e01b00a,0xe8df29378dffb9e8,0xdffbbe8df009bfba,0xf002fbce8df66688,0x88df920138dfde8d,0x8dfdb20b1fee8df7,0xa060e0fb220291fe,0x740e741144104200,0x788df1e07700440e,0x11b3e041e0a02600,0xa060ce8df0de8df0,0x19df051b3e041e0,0xb3f1e0a061f01d0,0x10b60b0e60a0e040,0x4df61166d34dfab6,0x677673367662f633,0x680ab4770b47671e,0x9226116099f1b610,0x6770ba670330a0e6,0x1b610680676a1ba7,0xe6922611662f8df,0xf4b5e0770ba0330a,0x8e2df040f100c23d,0xd13df4070cf2df0,0xf444b4b1e040ac4e,0xbc215f5ce3df244d,0x5b21b22ab110e282,0xdf4b3e084b1b1b22,0x40700b08011000e7,0x1b3e0480844b83e0,0x50ab0528df0b28df,0x1b2e01b00628dfa0,0x8dfbc0e282aa041b,0x1b8442a22468df47,0xdf678dfbc2e0221b,0xf221b1b1e0a00b68,0xf7b8dfdb00ab3f8d,0xdf1b2e0526214f8d,0x29df0319df06f8,0xf00aa1b1b1e0a08c,0x9b5abde3dfcb3b43,0x65df8e4dfa560b3b,0xfa1bade4df2c0ea4,0xe42ea4f4df1f4d,0xe2a91ba8b0aa88a,0x40330aa5a696a59a,0xb33df4b4e0ab0ea4,0xdf2df0ac06e2df0,0xe0100a4f12e01107,0xf02c92ca3df609b0,0x7fe3df50fee3df50,0xf25f365df65504df,0xd12e02a5f4df565d,0x2e010700b07b0805,0xc778df609df01011,0x9df9c878df909df9,0xd09df9ca9b88dfc0,0x9df920119df9c002,0x29df500129dffb31,0x205692639dfa4f55,0x212e0200101b0db2,0x9df0d09df0119df0,0x91a0a82e0108c012,0x110330115665922,0x11506592291a0a8,0x6d5df0abaa0e1033,0xdf4b7b15c5df7b0,0x8b7c6df9b6df8bde,0x8b4c6df8b3c6df8b,0xf402df4b4b48b48b,0x490f014f40e0302d,0x1f1e7df04400b44b,0x4e5f046c44167dff,0x411442e7df4b41ec,0x74f97df78d4767df,0xec46b444b4b3b1e4,0x1000e4e5f4b414f4,0xb569dfcb8b118b8b,0xb004b8b6b8b8bcb8,0xb4bcbcb004b4b0b0,0x699a10a804b4b004,0x330aa166192291a,0xa10a80a1baa442ca,0x166192291a099f1b,0xa1baa772ca0330aa,0x6012201100e23e0,0xa10e2112043e0a05,0x80a7faf5f2b12b7f,0x66512211a0e2a10a,0x10a1baa440330aa5,0x7b8841408b8b4101,0x2c6b4033044740b7,0xe090f2e00e44b0e4,0x100d23df4b00c6f0,0x3dfef2df00ac040f,0x123df40e0f70022,0x44b4b1e040e0ac2e,0xb0817df0e03b0e04,0x8dfab00fb06f8df1,0xb0e01b00a0550072,0x8df0bbd00aa041b1,0x917df1e09b76ab7f,0xdf0678df578df0e0,0xb1e0a0e0cd8df9d8,0xdf0e0b0f0e0991b1,0x1d0b28df1b0a17,0x1f8c00d39df229df,0xa1b1b1e0c39dfa06,0x53dfcb2df400330a,0x7ac4144b1c6f0443,0xf3e487b4474ff2df,0xac444b4b06f4acc3,0xc05ba03b0950f04,0xfa5f7ba12df00c04,0xdf40b2f3df9b201d,0x5de3dfcb3b1af812,0xb9bc02df1af15f0c,0x3df9560b3b699b1c,0xb03b314df814df4f,0x24dfcb3b00c07701,0xb3b6976cbab9db1b,0x43b3b44677656650,0x4c4144b1134df0b4,0x2f444b4b0e4330e4,0x4df21b0b0c697046,0x44df644df81b88e5,0xb2b21b24b1b221bb,0xe4a65df094df484,0x4884fa4df4a4dfbb,0x47b4b4bc7f612df4,0x4dfb65df44882af4,0xdf97a4dfe65df26a,0xf65df2af6b4df4b4,0x5df99b4df0c4df9b,0xea2a122df8a4df17,0xa2f4dfa1bce4df80,0x5df2a849221b4a22,0xa2266105df80ea37,0xaa88aa2a849221b4,0x55dfa1a1b1f45df8,0x849221b433a227a6,0x41a5df0c02dfaa1b,0xf47bb12df0b95df0,0x5a1b5012dfdc712d,0xaa56df0baa3b3baa,0x1b1b4a40ea56654d,0xf7b8b6bbba4daa44,0xf7b4d90df912dfc7,0x507dfd17df06f3a,0xb412df4af2c7b5af,0xfcb46b413e7df8b6,0x6fd90df7b6af222d,0xdf9b40b470b8b6b1,0x3b40b40b359dfec0,0x7dfec44459df6b44,0xa7df74c4144b1d0,0xf8de12df4330e474,0x40e4b4121df4412d,0xbeb0441af1e48d0e,0x3d7df2d7dfeb8b0e,0x2df222df00880b0b,0x701df701df7b7b01,0x112df6af883af4af,0xbbc3fe12dfc7fd7f,0xf4b11e07dfbb4b4b,0xf6af4b4b884bcbf1,0x401e4b7b7b88212d,0xb144b18b044d1f6b,0x6c033044740b72b2,0x42b5b42b5b4b845b,0x18b044559df6b404,0x3044740b74c4144b,0x4b4b840a0df7af03,0x659df6b400e4bb44,0x6674c4144b18b044,0xb444b4b840330447,0xa1b18b0aa86ba04b,0x40330aa7a0ba4ca1,0x4b1e5babbaa1b1b8,0x4b4b5b5b002b2b5b,0x445b4b5b1b5b5b22,0xb599b158f8dfcb3b,0xb4ab97919f8dfcb3,0xdf1e1b317dfdc0e1,0xbdc1b4b1b221bd48,0x2b2b1b122df224b4,0x6976670b0c994b1b,0x12df0703700e1f76,0xaa9b369760bbd5b8,0xb44002a2209caa1b,0x4472f6b44a22a1b1,0x2b2b144b1417df0b,0x5b4b0e4330e47667,0x517df0aa02b5b42b,0x22aad8df478df2a,0xdf6c0e1b291b2840,0x4b1b221b3c0e2617,0x1b222b1b994b4b88,0x17df0aab0f2ca02b,0x329dfa1da1b11ba7,0xa1b1b440110aa8ca,0x1e040275df04a1da,0xb040e842e02b004b,0x2356650229144b18,0xb45b5b4b44022032,0xa1b10a80aa5b42b2,0x8a03302296691e21,0x1e21e10a807a2277,0x2212110330225665,0xe86b187df0eb8b6b,0x44b1044eb6b406b0,0x33088740b77b0841,0xf441e846b444b4b0,0x2201100993e0448a,0xa81e041e0a050609,0x566592291a099a10,0xa1baa442ca0330aa,0xdfa650a709b4afba,0xaaf0e8f1f14b722,0xb77b114144b1046b,0x4889af4033088740,0x29c44622df44884b,0xc2a2200aa00e2aaf,0x1b4a8aa44622df42,0x910880a42a22a1ba,0x2032235665022909,0xaf8df1b3e03e402,0xa052209902200110,0x1b10a80aa1b1b1e0,0x66522599a22a91a,0x6aa1b1b442c2c033,0xa1b18b0aa88a0446,0x65a696a59a0e2a91,0xa1b1b442c2c03306,0x92291e10a8044a66,0xe12c2c0330115065,0x44b1040e74011661,0x33044708b77b8841,0x2c46b449b9b4b4b0,0x8b0e080e01e40b44,0x2001100bf8df1b00,0x1e0a05009600900e,0x18b0aa88a0aa1b1b,0x96a59a0e2a91a1b,0x1b442c2c0330665a,0x75df2a44a660ea1e,0x4a22993a4df80ea3,0x51bbc0dfa84a221b,0x911bb5dfdc1e1b0e,0xbdb1b1b224b1b229,0xa1ba88aab1b4b4b1,0xdfdbaaba0df8aa1b,0x40a40aa9ba0baa07,0x59df0baa8aa1b1b4,0x6b400e803feb70b7,0x4144b18b044859df,0x3088740b77b40e74,0x4b4b88822dfd3f03,0xdf2c0ea440b44884,0x1b0e4a22990e2a07,0x7df81b88dba221b,0x4b1b229921b2211b,0x840ab1b21b21b84b,0x50229144b18b040e,0xb4b4402203223066,0x51e21a1b10a80444,0x1ba848a033022566,0xa12ca2ca334a6622,0xaf53df1aa763df1b,0x7a363dfa5ba063df,0xf773df1e341b0033,0x5e6f50f26fab963d,0xb0e03b003b0e036f,0x10ac2df0e074e03,0xf400e0f0ac0ae2df,0x803df903df00b13d,0xe070e0d22df00baf,0x6f9e0dfe0fe22df0,0xfcc0a3df3da9e0f4,0xf00dc01556fa8f78,0xfc32df87bac0f32d,0xb2dfac077ace7f66,0x5b2df0acac453dfd,0xace0fac771ac4cf1,0xfcafacf7f203df44,0xc7acac7acdaf632d,0xb8a3df0b09b056fa,0x703300553df7b9b3,0xdfca3dfab04b3df0,0xdc566f0102cfb9a3,0xd32dff43df36b2df,0xf0099a3dfda3df00,0xdffb25ea3df1b9e7,0xb3df0daf153df7b2,0x402c1dda3df51d05,0xb3df609b0c32df0,0x3df6e32df039b6ab,0xb0f32df034b3df5b,0x142df0357b3df609,0xcffaf7ab3df4c3df,0xe757e3f342df15c,0xf077f3fa42df3b3b,0xcc2df10c22dfeb2d,0x44ac26f9cfac136f,0x2df842df08f76f77,0xf74747faf942df34,0xdf50f703303bdd3d,0xdfe3f18f57f3fee3,0xb0f3df842df55fe3,0x42df0d50d942df75,0x2df655504df6070a,0x5b2ab014df6070d4,0xfc14df3e070e028f,0x1072e03372e0d14d,0x1e07007700337070,0x1b5cf6f464df7411,0x7b00f74df0e0b4f2,0xc2df0e0ec4e080e0,0x70103df0c9f010d,0xdfee2df00c13df40,0x41df0ac1e00bfde2,0xf48f58f352df0e00,0x584df207238f452d,0x2df03484df2384df,0xa334ff84df924c85,0x1682df2b785df2bf]) b3z b3I b3J rfl (by decide+kernel)
def b49:=[d6::e2::a1q,d6::b1Z,d6::e2::a6U,d6::b2Z,d6::e2::a6M,d6::e2::a6W,d6::b2J,d6::b2r,d6::b20,d6::y2::a14,d6::b1e,d6::b1J,d6::b10,d6::g8::a1q,d6::b11,d6::b12,d6::b21,d6::aK::a1q,d6::b2t,d6::i4::a1q,d6::b1w,d6::b2K,d6::i4::a6j,d6::dN::a6g,d6::dA::a6g,d6::gK::a6g,d6::b2L,d6::aX::a1n,d6::aX::a4k,d6::e3::a1q,d6::a9Q,d6::a6l,d6::i1::a1q,d6::i1::d2::a4i,d6::i1::d2::a5i,d6::i1::a9z,d6::i1::a8C,d6::i1::a6K,d6::i1::a4k,d6::u5::a1q,d6::b1Q,d6::a25,d6::i2::a1q,d6::b05,d6::a9v,d6::aL::a1q,d6::a7x,d6::w9::a1q,d6::a7B,d6::iG::a1m,d6::a2R,d6::d3::a2k,d6::d3::c8::K9,d6::d3::a4g,d6::b1O,d6::d3::a4i,d6::b02,d6::d3::a5i,d6::d3::a82,d6::d3::c8::i9::xU,b3c,d6::d3::a6S,d6::d3::a3H,d6::b1m,d6::d3::a10,d6::b1y,d6::d3::a2U,d6::d3::a6z,d6::d3::a2I,d6::b1x,d6::d3::a1X,d6::b1l,d6::d3::a1M,d6::b1z,d6::d3::a4G,d6::d3::c8::c9::F0,d6::d3::a2C,d6::d3::a22,d6::d3::a2q,d6::a3l,[d6,d3,c8,c9,b0,l5,d0],d6::a17,d6::a65,d6::s3::I2,d6::a27,d6::d2::l3::a1u,d6::d2::a93,d6::b2u,d6::d2::l3::a1E,d6::d2::l3::a1y,d6::d2::l3::S5,d6::d2::eM::I2,d6::d2::c8::aQ::xU,d6::b2M,d6::b03,d6::b13,d6::d2::a5h,d6::b08,d6::b1g,d6::d2::c8::g7::K7,d6::b1K,d6::d2::c8::u6::K7,d6::d2::c8::u6::I6,d6::b1n,d6::a8z,d6::b14,d6::b2T,d6::b2U,d6::b22,d6::d2::c8::c9::k7::A2,b3v,d6::d2::c8::c9::k7::yL,d6::b15,d6::b16,d6::d2::a99,d6::b1k,d6::d2::c8::c9::mB::xT,d6::b1A,d6::d2::c8::c9::h0::A2,d6::d2::c8::a29,d6::d2::c8::a5T,d6::b1W,d6::d2::c8::c9::a04,d6::b1L,[d6,d2,c8,c9,b0,j8,i3,b6],d6::d2::c8::a4w,d6::b17,d6::b1v,d6::d2::c8::c9::G7,d6::b1R,d6::b2N,[d6,d2,c8,c9,b0,h4,i3,b6],d6::d2::c8::a3e,d6::b18,d6::d2::b0c,d6::b1M,[d6,d2,c8,c9,b0,nB,b6,d0],d6::b19,[d6,d2,c8,c9,b0,f3,i3,b6],[d6,d2,c8,c9,b0,f3,b6,j2],[d6,d2,c8,c9,b0,nE,b6,d0],d6::b2O,[d6,d2,c8,c9,b0,fV,b6],[d6,d2,c8,c9,b0,uN,b6],[d6,d2,c8,c9,b0,b6,cR],[d6,d2,c8,c9,b0,b6,aT],[d6,d2,c8,c9,b0,b6,w4],[d6,d2,c8,c9,b0,b6,cJ],[d6,d2,c8,c9,b0,b6,aM],d6::a8I,[d6,d2,c8,c9,b0,eW,d0],d6::d2::c8::a07,d6::d2::c8::a03,d6::d2::c8::a5V,d6::d2::c8::a5R,d6::b2P,d6::a66,d6::a9G,d6::d2::lN::I1,d6::b2A,d6::b2B,d6::b2C,d6::d2::b0e,d6::b2D,d6::b2E,d6::d2::b0f,d6::b2F,d6::b2G,d6::d2::e7::S5,d6::a6j,d6::d2::e7::K7,z6::b1N,z6::b0V,z6::b0S,z6::e2::a14,z6::a69,z6::b0Q,z6::d2::c8::sD::I1,z6::d2::c8::c9::sP::xT,z6::d2::c8::a5U,z6::b0X,z6::d2::c8::a0G,z6::a6j,hK::b0V,[hK,d2,c8,c9,b0,tK,b6,d0],hK::b0Z,cW::b0S,cW::b1f,cW::a6A,cW::b0Q,cW::d2::c8::0xf0f00000f0f000f0::I1,cW::d2::c8::c9::0xf0f0fffff0f0fff0::xT,cW::b0W,bT::b0r,bT::a1n,bE::b0R,bE::a6h,bE::d2::c8::bK::xT,bE::b06,bE::b0M,bE::b2a,bE::b1h,bE::b0T,0xf000000ff0000::a6g,fY::b23,fY::b0X,fY::a6g,0xf000c000f000c::b0M,bU::b2W,bU::i0::a6v,bU::a6O,bU::b0O,bU::a6h,bU::a6v,bU::b0M,kG::a7q,0xf00ff00000000::a6g,eB::b18,eB::b0X,eB::a6g,0x33000000000000::a6g,v2::b04,v2::b00,v2::b0s,v2::b1o,v2::b0t,v2::a6h,v2::b1b,v2::b06,v2::b2b,[v2,d2,c8,c9,b0,b6,d0,0xffffffff00330000],v2::b2a,v2::b2c,v2::b1S,v2::b0T,v2::b0u,v2::a6w,v2::a74,0x33003000330030::a6g,cL::b0S,cL::a6h,cL::b0Q,cL::b0Y,cL::a6w,0x33003300300030::a6g,0x33003300330000::a6g,nR::a6h,y0::b1w,y0::b00,y0::u5::a1m,y0::a72,y0::b02,y0::b0U,y0::a6o,y0::b0v,y0::a67]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7k:LevelN true b3w 7 b49:=levelStep_fast (nl:=1906) (nx:=b3K) (decHints b3A 4298 [0x8885df194df172df,0x1c1c44e52df98f8,0xb4f6cf1086f0c2df,0xcac726f303df7441,0xfb52dfc4f38f68fa,0xc56fd4ffc0dffc0d,0x4df4cfaf88f4ac4a,0xbf3bf03308452f3b,0x2dfaa25f985df1c2,0xbf2954f5c4df4ce5,0x5df2b4bf5c4c5ba3,0xf22f88f9b7c4dfa8,0x1c4dfcc8c4dfb85d,0xa5cc85dfd4fa2a9b,0x7f0d4df4c98f83fa,0xc4df03d00662df35,0xe0330090e01d4dfe,0xf2a5c5f4df204c21,0x2acca05df204c296,0x15df92b8f9b805df,0xa6f6bf1b1a15df9d,0xf2e0337b7e0eb0e0,0x70403df033102d2d,0xe2df00d13df400,0x922bfe4fa6f5bf1e,0x4ce4fa1cd2fa35df,0xb3735df21b35df92,0xa985dfc85df25bf1,0x3b0e0172df332ba,0xdf040f0e015e03b0,0x70503df0ac0ce2,0xe059f69f00e13df4,0xb00472df0372df10,0xbfbed5df00572df4,0xf0772df253dfa1b1,0xfb72df87bac0d72d,0xac1c2df0114b4b40,0xac603df71140fac0,0x9fac4f13df4acac7,0xdf972df48fac5cf3,0xaca72dfac1ac1872,0x5df7b0cd5df04b4b,0xc033049f44b7b16c,0xbc5df9dd5df1a6fa,0x72dfd43df21b5ab5,0x1b1b11d0ed5df0a,0x90bc0b72df253dfa,0xdfbc121bb1f5d5df,0x1b1bb1fed5df9c72,0xdf5070d72dfbc310,0xdb0ab0f72dfab6f5,0x1007bff4f5c06df,0x1b0fc001040e010e,0x1b040e01b00e06df,0x4b0114b4b3b3b0e1,0x74bb4f4bac440c8f,0xf4b4b8bf11736f4b,0xb4141681df4b382d,0x14546df0e1342df4,0x51e4e3f1e4011441,0xfa0ba3ba55aa11b1,0xb40ea56654da186d,0x40ea44582df42c41,0x1e0330cb15e010e0,0x11001010101033,0xb1f5b796df2b1e01,0x7bf1ab500896dfab,0x100896df10e0fc00,0x82df01b0e0304300,0x82dfb82df87bac0e,0x2df1c9fac6b6b008,0x7ac703df7001ac3d,0xfac0ac0fb2df44ac,0xac9bf6b6bd22dfbb,0x4b6df7b0bb0acabf,0xf6b0e0330e09c0df,0xe0ab6dffa2df292d,0xf44f07a2df892df2,0xf0d8f0c92df0692d,0x11dff8f6b0c0f92d,0xf6b44f6b992df6b0,0x2df0c6b392df6bb6,0xb06b0492df0c6b5a,0x44f6b06b06b06b06,0xf0c872df44fe92df,0x32dfebf0c0c44fe8,0x6dfbb6df0b2df0c6,0x2df8a2df6b46b4ec,0x8f6d2df1446b6b79,0xf7ac86ffe2dfac1c,0xdf423dfa03df6a2d,0xcf00e0f7592dfc22,0xe22dfaa2df352df1,0xa2df44f40f8f46b0,0xbfa92df382df44f2,0xc0cf0cb52df06ff,0x2f2c6df48ba9f08f,0x2c0403307523df9,0x40e00b3e06b06b6b,0x6b036b336b06b6b0,0x6b6b006b6b1e06b0,0x2e6df1e06b6b00,0x107d2df0e0ec5e08,0xdf40070b03df0ac0,0xac01b2df09f00023,0xc3b2df0e04b2df00,0xdf4f6df3e068faca,0xf6df8003b3b00df6,0x3e03d03b06099009,0xdfbc7b2df005b2df,0xe05b0078fbc06b2,0xbd2df0e0ec4e03b,0xc00723df3f2df001,0x14f070e03df0cbfa,0x19f4003cf02cf14f,0xdf1b00717df1b5e0,0x9900517df8007a0,0xb00c6f3e0a09b00b,0xf1b4e0a00aa041b1,0xb00817df1b00a17d,0x9b00b09900917dfb,0x41b1b00c6f1e0a0,0x4b03b03b0e0a00aa,0xf04c2df040fb33df,0xf00e1bd06c2df029,0x5c2df0140f040f40,0xbd07c2df0882df0,0x92df792df09c2df4,0x140f40f140f40f16,0xc2dfbd4b141bd1bd,0x2df442c2dfbd66f8,0x5d12e0f3f44bde5,0xb0cb0327df0427df,0x110112e0100103,0xb0f0110100110011,0x7df1140f14b0104b,0x4b0e23df0114bc2,0x892df4b4b0990df,0xbb72df4b433df4b0,0xb444b95f4b833df4,0x5f7ac4baf2df4b4,0x3b4b3b4b4b33174b,0xf0990df040fe23df,0xf653df0e10101179,0xdf4b6bbaf753df0b,0xfd33df006b4b853,0xbfbf2dfac8bf40f4,0x13dfe0f78d2dfac1,0x332df232df132df1,0xf3b8bc8f449d2df7,0xdc6bcb03b016e7d,0xf87b10330432df70,0xac7e2df2c2df033d,0xf2df04c4c44f67df,0xcd2df452dfacac02,0x44ac16f2df1a92df,0xcf02fac7ac413df7,0x1f8e7dfac44acac7,0x4ce4fac0330441cf,0xe2df29f133df7b7b,0x9f04c4cac0ac0ac8,0xf1d8fed2df00ac0c,0xc513df700ac17f2d,0xacfd2df02f33ac7a,0xe08327df9e7df44,0xb67df4e04c0e033,0x18f2df6e0330081e,0x70613df033acd6f0,0xc662df00123df400,0x4c2df233df883bfa,0xf0e01c1c0eac0ac0,0x2df9e2df9b0df0c9,0xc72df1af2df1c9,0x813df744e7f623df,0x7df02f33ac7e32df,0x330e07b00427dfae,0x33df2cf0e8c9f1c0,0x2df0c9f0e05c2df3,0x372df653df6b6b1f,0xdfae0df0eac0ac0,0x2df11cf6b6b2cfae,0xf823df00e72df1bf,0x913df7c3f923dff7,0xb886f440f2df7eaf,0xdf080e053fbe7df8,0xf886b0330e06b587,0xf2df04b4b40f433d,0x8f3b2df115f2df0a,0x2dff82df0bf2df05,0x10eac1ac1e92df9f,0xdf74b4bdafa23df1,0x444f2df7142dfa13,0xf08084b1ce7dfb4f,0xf103305bfd6f197d,0xc27df633dfbdab0d,0x706c2dfa4fee7df,0xdfbd07b0df0e02e7,0x2df105f1f92df003,0x13dface0f323dff7,0xf3374400852dfac8,0x30e0700cbfe7dfe0,0xf3cf0e3b7b0df703,0x7b0df07c2df733d,0x72df753df77d03df,0xf0e7070bbf4b2df4,0x13df1aa2df6b6b3c,0xac913dfac082df11,0xdf44c03df00952df,0xb03b0f7df8b3bc22,0xb3b70330e06b9b00,0x1bd005f0bd833df3,0xd0113df0bdd33df1,0xc0e7171e8ff03dfb,0x4b4b11bdaca13dfa,0xb011f7df36f44bd,0xfa33df88103303b0,0xdffd2df623df8c2d,0x3df0813df0e0f323,0x3df09bf823df7731,0xebf713df092df091,0xa13df1a72dfa23df,0xf7cf0e7ac7acf4f1,0x26f44213dfacacd4,0x8070beb83b3f7df,0x2e31e0703309b7df,0x33074004400144e0,0x84034303e481f6b4,0xf8f46b019f404b4b,0xf4b1414b444b414f,0xe2df4acc4f44cd2d,0xc962df4762df442,0xb00c42df74776f44,0x2a2df43030110e43,0xc44b4141ca2df040,0xf747842df496f44a,0xf30303e48811d42d,0xdf040fbf4abf923d,0x4ac4b14140e4bda2,0xf747942df4402f0e,0xf3030772e43b4428,0xa2df0400cf446fe0,0xb1440f414b44b4be,0xf44ac88f4582df44,0xdf00774e0f4747b8,0xc33df4b019f00011,0xf09e2df09c2df4b0,0x3400c0003df0ed2d,0x72df0853df6b0340,0xb6b06b06b06b06b5,0x4b9f2df4bf8f14f6,0xc4bf03df4b972df,0xcaf713df0c4b444b,0xdf443e2df1e2df0c,0xe00c440ca62df862,0x6b0038b33000b3,0x4400440440440e04,0xf0b0f0e03433400,0x233df040f40f4b0b,0xe7df633df0133df0,0xdf05d5d495fb3f0e,0x2df0333df04b0f23,0xdf4095f0733df0b8,0x4b7a2df8a2df0c33,0xdf4b772df4b533df,0x5f4b444b95f4b933,0xdf95fc32dfa33df9,0x2df4495f98f44033,0xdf0ae7df0112e0a4,0xe0100d0fe7df09e7,0xd040044004400444,0xdf10443df4b3e045,0x3df05b0f33df0e33,0x6c0106c00e37014,0x3df12b040706c05b,0x14171243df15b104,0xb442b75b343df72b,0xc43df4b2e02b7472,0x43df0743df040f10,0x40f00e370943df06,0xf0782df0843df010,0x40f1dbf04070a43d,0xf74b14171bd140f1,0x4543df7d32dfb43d,0xf609df18f7474bf4,0x9df2c2df9caa428d,0xdf29f9c00528df90,0x29df4c2dffb00319,0xdf639df6c2df5005,0xdf3c0ab05ab3c828,0xe01b101001b08c2,0x538df11b10041b1b,0x33672df10100e11b,0xc13311b11b110011,0x8df012b15b13300d,0xdf034cfab09b05df,0x9dfcc2df50705ff8,0xb1b139f1b93d5c00,0x109df22f253df2b1,0x91b3de43df22f22f,0xdf401dfbc2b2b91b,0xdf401df5cf49f401,0xf33bc1b22f22f401,0x209df6bfbcbcd43d,0xcf21b5c0b58df05c,0xf01309dfbc682df6,0xb302d2df148df020,0xf3c709df543df1cf,0x7cf2adba68df8d8d,0xf23ca09df643dffb,0x9dffd2df00dbc68d,0x3e030e2df1c31fb0,0x8df22e68df031f9c,0x2291e09df334e0f6,0x28df019df1bd6ffb,0xcf9b788df9220203,0xf922020b1f119df8,0xaa428df219df6e2d,0x319df2337e2df2b2,0xb1f8e2df920528df,0x5b243f619df743df,0xfb719df309cf7220,0x14f2df9cca8df21b,0xdf9c21b1bfb819df,0x1b9fb919df105f2,0x9df6f2dffb0da8df,0xf2dffb0201b9fba1,0xfb27a8df01b19df7,0x1bb1f17f2308f2df,0x2ab029dfaf2dffb2,0xcf2df5060e0b68df,0x2df5060e0ab129df,0x99d8dfab229dfdf,0x9dfef2df5260db06,0x260db69ad8dfab32,0x29df6429dfff2df7,0xc929df943df47ab6,0xba29df30203df3dc,0x30303df9b0609b6a,0xf0070e090e0692e0,0x3dfbc153df005b2d,0x9df2b0e0a8fbc005,0x2c09b06080f2abb2,0x60565d29df0403df,0xf5ab61f1603dfdb0,0xdfdc8df3c139df05,0x313df23c239df213,0xfdb060db6ab339df,0x20db6ab439df413d,0xfab539df513dfdb0,0x13dfdb260769bd8d,0xb739dfb43dfab526,0x205839df813dfdba,0x4002e344a13df3c2,0xf1b4332b42b4042b,0x40044001e344a39d,0x30203a092e0334,0x303aa041b1b00c6f,0x4003020310e01b00,0xb2b0033114403030,0xe23a00222e033002,0x303aa041b1b0030,0x40030203a0e061e,0xf0220e9f1b3e0303,0xa0e02233207b8d,0xaa041b1b00d13df,0xe9aab39df1ba3a3,0xe4f13df42c4a3933,0xc39df1b03a3a1b0,0x123df1e02933092e,0xe03a30aa041b1b00,0x28df1b00d39df1b3,0x609900cd8dfbc007,0xb00223df1e0a0db0,0xe39df0a00aa041b1,0xf005c68dfdd8dfab,0x9828dff39df0323d,0xf0623df209bdd8df,0xdf21b5ab3c25049d,0x11b00fc1b3e01a23,0xc060ae8df0ee8df0,0xe0400b23df1e0a08,0x2011b00fc1b4e0a0,0xe0a09b03f8df01d2,0x4e0a0e0400c23df1,0xf090bc011b00fc1b,0x23df1e0a0db07f8d,0x219dffb0a0e0400d,0x319dffb033dfaa,0xf83f1d00b1f133df,0xdf017f01b1b1233d,0x1b1bb1f0433df819,0x8c00ab533df819df,0x1f01633df429df0d,0xdf8cab0833df8c06,0xdfa09dff39df5933,0x9df0739df061fe39,0x429df1b0a33df23,0x12e0a00400a0fc0e,0xdf0909df0319df01,0xb33df1e0108c0529,0x629df0e10a0e0400,0x43df40a39df44114,0xf6a9b61e4004140c,0xdfac53df2c92ca3d,0x65ee3df7953dfd53,0xdf4caa22f2925f4c,0xb9a9a22fb53df294,0x1df33aa22f22f6b6,0xa53df1c1c471df47,0xe1550e11c1c953df,0x1c291c609df11443,0x19dfa1c3a92809df,0x56a729df1c3a92a4,0x53dfdb22a92639df,0x46ba393399aa9aaa,0x33a1ca1baa1b1b4,0x9dfa419dfa110a2c,0x110118ca729dfa80,0x53dfaa1b11442ca0,0x9294c566556a711b,0x1e53dfa299a0e5df,0x1bdcdc111e30ab1e,0x2a2992aa92291cab,0x41002b442b3e3fb2,0x332b7472b442b2b1,0xf4144b1b21df42c4,0x374463df75b4163d,0x21df2c5b1dc2c11e,0xaa2b7b21df2c75bb,0x63df15b1263df12b,0x5b663df72b1a1715,0x2122baa72baa2b7,0xcb1080b0031996df,0xe38003f80b0e818,0x6f863df88eb7df08,0xb0e6f58df5b66ab2,0xcb8df2d8df6c0b2,0xb0bac8df363c0b6,0xbbc8df2329c8df38,0xb863dfdc8df69b80,0x2316ab1068025b80,0xb6c0b23322b0e632,0x5600dba75d8df2ba,0xf10880db2bdb7223,0x662b3322312b638d,0xca63df233200332b,0xdb005b2b2bb63df6,0x4df92764f414df79,0xab212829d277db12,0xbe63df9d22db221b,0x9d1236df2b21b28c,0xf040707010cb2e02,0x8d63dfcb83e0ab7d,0xdb22a80f29d28207,0xe29df63df8d63df,0xb1e6729d8c8df2a,0x4df6467616ab10b6,0xabab0e70e67336c3,0xab2e0073df173df,0xab1e020a26092201,0x56922b0273df3600,0x2e0db0373dfdb220,0x25060922010738df,0x3df00473df1e0233,0xb2e02b0db05b0057,0x2b61e02b0609220a,0xf75acf0326d85df2,0x3b0be16df13b626d,0x2b554bb73dfc73df,0xb2b155336df52b3b,0xb53b4b0e52b2b1b4,0x46df1746df1554b1,0x66560b65654be6f8,0x54b0e0b6551b4b65,0xb880b3b0b00b0b06,0xb0e30b03b0e0b7,0xb0e0b3b0e0b1b7df,0xfb73df736fd73df3,0xb6034b0b6014be6,0xb0b8c363b0b0b036,0x5b3b0bc73df8c3b0,0xdf226fb8df3973df,0xbd73df8c3b0b0c8,0x66560b6a73df5b3b,0xb650e63b0b4b6562,0xb2b0b4b616656560,0x50e62566566553b0,0x6ab6068050e63b0b,0xf0b03305690e6922,0xf2050f21b0e65a0d,0xb08013e01561083d,0xb113e050f040107,0x2b268df9050f0017,0xb0e6560b65b22056,0x553b0e0b56161162,0x9226160680656161,0x662e103302b6a611,0xa61192261606807,0x10b0b7662e103305,0xf0b0b7b880b10bcb,0xb0e30b09b0bcc7d,0xc0c22df6b6b0b3b0,0x70b0c03bcb7b7b00,0x3b1426df0c04b0cb,0xf9f183df0770b0c0,0xb80808b6dfbb8bcb,0xc77000cbb0c8b6b8,0xb0b281df9b00bb0,0x9b283df00201dfbb,0xc0c8bd22df0c6b6b,0xc8b8b0406b8b8b0,0xc7201df0c0c783df,0xc3b00c0c0e0770c0,0x3df383df0b181df0,0x2df0c06b6b0b0c48,0x2f60f7b7b00c00e2,0xc0400770b60f0c01,0xc1770b7cb0c03b0,0xec76b0cec0cec1ec,0xec0cda7df70c0c44,0x70c0cec776b70cec,0xe7683df770d0df7,0xb8c7df1e0bcb7700,0xcb3b3b0bcc7df1e0,0x3df0e0b283df0b0b,0x583df1e0b483df38,0xbf9f0b3bcbcb3b0b,0x7746f683df770b0,0xb3b8b8b0c3b8b101,0xb3b0b3b003b8b8b4,0xccb00183df3bf9f0,0xcb000ccb7cb773b0,0xbaf0c3b6b3b]) b3z b3I b3J rfl (by decide+kernel)
def b5a:=[0xcc00fc00cc00fc::a6g,0xcc00ff00000000::a6g,nT::a6g,nT::a6j,0xcf000000cf0000::a6g,hM::b0S,hM::b08,hM::a6g,0xcf00cf00000000::a6g,eZ::b04,eZ::b1g,eZ::a6g,y1::d3::c8::Z1,y1::a6h,a8A,hN::b06,hN::b2a,hN::d2::a5x,nV::b04,nV::a6g,nW::b06,hO::b24,hO::a6g,nX::b2W,0xf000f0000000f0::a6N,nY::a7q,i6::a7q,i6::s5::a1s,i6::e2::i1::a1s,i6::b0n,i6::b3p,i6::b3q,i6::e2::a7S,i6::e2::d2::c8::Z2,i6::e2::d2::c8::K4,i6::e2::d2::c8::J7,i6::l8::a7S,i6::b0l,i6::a7g,i6::b00,i6::b1o,i6::b2d,i6::b2e,i6::b2f,i6::b05,i6::b1p,i6::b1q,i6::b0U,i6::a6o,i6::a8B,i6::a8h,i6::a7a,i6::a7D,i6::a7r,i6::b2g,i6::b1b,i6::b1i,i6::a7i,i6::b2h,i6::b1B,i6::b07,i6::a6N,i6::a84,i6::b0p,i6::d2::a92,i6::d2::c8::a5K,b2o,0xf000f000ff00f0::a6g,0xf000f0ffff00f0::a6g,nZ::b0S,nZ::a6g,hP::a6g,hQ::b17,hQ::a6g,gA::a6g,0xf300f000f300f0::a6g,0xf300f300f000f0::a6g,oB::a6h,0xfc000000fc0000::a6g,0xfc00cc00fc00cc::a6g,0xfc00fc00000000::a6g,0xfc00fc00cc00cc::a6g,[aV,i0,d2,c8,c9,h0,b6,d0],aV::i0::a1O,aV::a6h,aV::b0P,aV::b0T,bP::a6h,bP::b0W,bP::a68,bP::b07,bP::b0M,bP::a8M,bP::a6N,bP::b0w,bP::a6w,0xff0000000f0000::a6g,oD::a7q,oD::a6g,0xff000000f00000::a6g,e4::a7q,e4::eD::a6g,e4::0xf000f0f00000000::a6g,e4::b1Y,e4::b1Z,e4::b3g,e4::b1e,e4::l8::a6x,e4::l2::a6w,e4::b10,e4::g8::a73,e4::g8::a6h,e4::b11,e4::g8::a8z,e4::g8::a68,e4::g8::a8M,e4::g8::a8I,e4::g8::a6x,e4::g8::a6w,e4::b12,e4::oQ::a6g,e4::fE::a6g,e4::o2::a6g,e4::a7g,e4::s2::a6g,e4::oY::a6g,e4::b1V,e4::b1w,e4::kR::a6g,e4::b00,e4::e3::a3k,e4::e3::d2::c8::l4::yF,[e4,e3,d2,c8,c9,b0,j3,d0],[e4,e3,d2,c8,c9,b0,d0,aJ],[e4,e3,d2,c8,c9,b0,d0,bC],[e4,e3,d2,c8,c9,b0,d0,bD],e4::e3::a85,[e4,e3,d2,c8,c9,aG,d0],e4::b0s,e4::e3::d2::q7::yF,e4::b1o,e4::e3::a5l,[e4,e3,d2,c9,b0,d0,j2],e4::b0t,e4::b2d,e4::i1::a68,e4::i1::a8M,e4::b2e,e4::pU::a6g,e4::fG::a6g,e4::b2f,e4::0x33ff333300ff0000::a6g,e4::b1Q,e4::b05,e4::a9v,e4::qP::a1m,e4::a7B,e4::d3::b0i,e4::b02,e4::b2i,e4::d3::a7R,e4::b1m,e4::b1y,e4::a64,e4::d3::a6I,e4::b1p,e4::b1q,e4::b0U,e4::b2j,e4::d3::a3P,e4::a6o,[e4,d3,c8,c9,b0,l5,d0],e4::a9M,e4::b0v,e4::a7a,e4::qU::a1m,e4::b0x,e4::a7D,e4::b0y,e4::qY::a1m,e4::a7r,e4::d2::r4::J6,e4::d2::c8::rM::I1,e4::b2g,e4::b25,e4::b1b,e4::b1i,e4::b08,e4::b26,e4::b1g,e4::d2::c8::bK::K2,e4::d2::c8::bK::I7,e4::d2::c8::g7::K2,e4::d2::c8::g7::X3,e4::a8z,e4::d2::c8::y6::K2,e4::d2::c8::i9::K2,e4::b14,e4::a8J,e4::b1C,e4::b09,e4::d2::c8::c9::u7::yK,e4::d2::c8::c9::lZ::xT,e4::d2::a98,e4::d2::c8::c9::sW::xT,e4::b1k,e4::b27,e4::b1A,e4::d2::c8::c9::h0::xV,e4::d2::c8::c9::tD::xT,e4::d2::c8::a5A,[e4,d2,c8,c9,b0,j3,b6,bD],[e4,d2,c8,c9,b0,j3,f1,d0],e4::d2::c8::a5B,[e4,d2,c8,c9,b0,tJ,b6,d0],[e4,d2,c8,c9,b0,mL,b6],[e4,d2,c8,c9,b0,mL,b6,d0],e4::b2b,e4::d2::b0b,[e4,d2,c8,c9,b0,jW,b6,d0],[e4,d2,c8,c9,b0,jX,b6,d0],[e4,d2,c8,c9,b0,i3,f1,d0],[e4,d2,c8,c9,b0,kA,d0],e4::d2::a9d,e4::b1D,e4::b2h,e4::b1B,e4::b07,e4::b2k,[e4,d2,c8,c9,b0,b6,0xffffffff00f00000],[e4,d2,c8,c9,b0,kB,d0],b3d,[e4,d2,c8,c9,b0,aT,f1,d0],[e4,d2,c8,c9,b0,f1,i7,d0],[e4,d2,c8,c9,b0,f1,dZ,d0],[e4,d2,c8,c9,b0,f1,d0,aJ],[e4,d2,c8,c9,b0,f1,d0,bD],[e4,d2,c8,c9,b0,f1,d0,g3],[e4,d2,c8,c9,b0,f1,d0,fW],e4::a6N,e4::d2::c8::c9::j3::xV,e4::b0z,e4::d2::c8::c9::A7,e4::b0u,e4::d2::c8::c9::zT,e4::d2::c8::c9::yY,e4::b0w,e4::b0A,e4::d2::c8::u7::I7,e4::b28,b2q,0xff000000ff00f0::a6g,0xff0000f0fff0f0::a6g,oE::a6g,fA::b04,fA::b1D]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7l:LevelN true b3w 7 b5a:=levelStep_fast (nl:=1906) (nx:=b3K) (decHints b3A 3790 [0x6922616699610680,0x4b0b60b033016a16,0x99f1b3e064b61b66,0x1e010a0609220100,0x6061f1b61068001b,0xb033016a16692261,0x4b61b61b664b0b60,0x519df0e1b01b2c06,0x101baa161f1b1d1b,0x8c0e1b4b4bdcdc01,0x122106804b4b1b1b,0x3302b0e61162261,0xcc6215c22bab6c0b,0x680cc6883df525c,0x2b110e612211221,0xccab6f0f0b60b033,0xa06012201222e06,0xf61221120ab1e02b,0x80d0f6b83df521d0,0xb6a0e61221122106,0xab6f2f0b60b03302,0x3bcb6d0f6d0f6d0f,0xb0b3b0b73b3b0b0b,0xb3b3bcb6bcb6b0e3,0xcb6b6bf83dfcb0b0,0xe6bcb6bcb6bcb6b,0x10110132df6b3b3b,0x440e0b7b880b108b,0xb3b3b2e0b03300c,0xb3b3b0b0b3b3b0b,0xdf0c0b3b0b3b0b3b,0xc0b3b0bcb2e0b232,0xb0b0c0b0c0b0c0b0,0xb0b3b0b6b0b3b0b6,0xe3b6b0b6b0b6b0b6,0x3bf9f3bf9f3bf9f1,0x93dff9f3b6b3bf9f,0xdfd83df16f393df0,0x93dfe83df6b6b193,0xf432df6b593df6b2,0x8df4d8df0e1f332d,0xdf3ff6df6b0b07ac,0x667b0b0bcb8dfbb8,0x2b0e6f58df5b66ab,0x308395df6c0b66,0x22616ab18b066886,0xc0b90633602b0e69,0xe0993df0720e1f6,0x93df07a76d8df07b,0x8b02b0e82b1e06ca,0x2b3922912b838df1,0x2b332b0e0332b66,0xf202b2b06cb93df9,0xb66779b514df214d,0xab1ef6df0b6672f0,0xe73362b640e67616,0x1e65b5b67665bab0,0xab1034df0b663b0b,0x7336a34df6467616,0x3df62fabab776676,0x63b0b0e6232326d9,0x46561651f24df0b6,0x7762267336934df6,0xb8825be93df62f55,0xb5b1b1b22544df85,0x94df89b5b2527c29,0x9b9bbb9b9b2a3df7,0xe9beb4488b94dfbb,0x9b7b7b779b4a3df0,0x85df56ff93df889b,0x9b9e94df22d94dfe,0x9b0a4dffbf94df0e,0x9b9b91a4df80e9b9,0xf953df5be93df9b8,0xdfbc9b98b4df2a4d,0x9b9aaae4df89bf93,0x27c9bbe4df89b882,0x9b925227c9b7caa2,0xb1d45df89b2e8278,0x73379baa3d2213d9,0x4b0b7792522aa3df,0xdf416df056df9b0b,0x3b3a3df79b7b1526,0xca3df646df1616df,0xf5df101a6df01105,0xfdc9b116396dfdc9,0x9b0b291aa6df9a6d,0x770b9b7b8b6b6b0b,0x959df632df0c7b,0xb9b440b8b6bac044,0x6dfa59df87caf9b7,0x8dec9b7b9b440b8e,0x6dfec8d6bb59df6b,0x78d7718dd27df1ae,0xc0c73378a7df448d,0xd78d7a3df7c51df0,0x7ac77f93df8d778,0xb9b889b0b8b00b0b,0xc0e0b7b0b0bcb000,0x9b5a3df77cb9b880,0x6dfbb9b9bbbf7f0c,0xcb4b4b883b3b11be,0xa3df777b7b880e9b,0xb0b0daf7a3df9b6,0xb9b18b00b0bc59df,0x3302b442b70b7710,0x770b75b9b770b0b0,0x59df0b0b05b75b5b,0x7710b3b18b00b0bd,0xb0b03309b440b70b,0xa0df770b73b3b770,0xdf0b0b0d32df79b0,0x10b9b18b00b0be59,0x703309baa0b70b77,0xf9b77f770b7cb9b7,0x5b169b13f6df3b0d,0xf3a3df01069b00dc,0xdf14f6dfdc92ca3d,0xa3df1b69b611ddf8,0xf6dff0f0e7c921de,0x8df7c1b1b221e9b5,0x22f0f4a3df9b9be4,0x52a3dfcc5b5bcccc,0xf9b1166f6df2c995,0x5f06400e1f296e0d,0xf0b669b6467f6df6,0x16ab18f6df0b6672,0x362b646232662376,0x5b5b62265bab0e73,0xa0e29b9f6df09b80,0x29251a3df289b00a,0xb55b5af6dffd0e5b,0xdf5b5b1b1b5b2251,0x5bfb99fd6a3df0e8,0xf5bba3df2255b5b5,0xe8dfcf6df94bbf6d,0xa3df89b7a3df9b95,0x1d2cb0f2c1d02fbb,0xb1def8df1bdf6df0,0xdfaa1d61f1d8c8c1,0xd1df8a3df0110929,0x8c1d1d8c1dfa3dfd,0x8b06688600a3df1d,0x3302b6963e216ab1,0xe85b025b225b2770,0x922915b9b18b05b0,0x3300692b337225b3,0xb75b5b75b5b9b770,0x922010ab2e02975,0x106800ab1e090a06,0xb033096a63e216ab,0x8df2e02b09b32280,0x9330506092201093,0x2b3df001b3df1e0,0x1873df9b108802b0,0x330933652209229,0xab106809b9b45f9b,0x80b033056963e216,0x106801b625b225b2,0x1103302b6a63e21e,0xeb0b0b04b6220e12,0x8708710b9b100b0b,0xb0bcb03309b440b8,0xc0bac0df1e0b9b0,0x6b0b9b0b880b9b88,0x918b0668860eaf0c,0x602b0e6960e26616,0xb2b0b9b8df060e3,0x26169106802bab6c,0x60b03302b110e692,0x2e063cfb6ab6fd0b,0xe02b0a0609220109,0x9226109106800ab1,0xb60b03302b6a0e6,0x1e25263cfb6ab6fd,0x50b6633664112323,0xb0b0553b0b56226,0x40b88711710b3b10,0xb0b880b0b03309b4,0x42df6b3df0b3b883,0x9b3368b8df306401,0x2e0652fb80b6b3df,0xf0070707b08010cb,0xfb2209207741e0e0,0x6702006005b0ab00,0xb0b6450f5b8df52b,0x76b8df7671e65b6a,0x65b616ab10b60b67,0xb0b1d8df7670e65b,0xab0070e62bab772,0x6ab0b6761e026070,0x62b0e42b44636676,0x922016ab10680676,0xb0e67677022070e6,0x6634df616ab10b60,0x34df760e3667662f,0xabab770b0b66768,0x70e6922610ab1068,0xbab772b0b060e360,0x922616ab10680762,0x72b0b060e36070e6,0xb60b0e60e366767,0x5662f6734df61651,0xb66a6834df763366,0x126664df255770b0,0x3df395df2b3e3df0,0xf1c2394df515f51f,0xf1ceb870b787e84d,0xfafad3df770bca4d,0x3df257c226525ab5,0xdf915df12095dfcb,0xcc3df2b3d3df15c3,0xd3df0300b195df05,0xdf4c2295df8d3dfb,0x15f00e2ed3df535,0x22b0662b63635df6,0xf2fd3dfae3df2b02,0xdf12495df2ba635d,0x6395df2be3df5935,0x5df22b15ff35df22,0xb5e3df545df32659,0xf15f3d223d263d22,0xd845df2c02dffb3d,0xdf055df1bb88bb23,0xc3df7330e7aa1a73,0xc3df770c0cfb3df0,0x67277a7a7eb3df1,0x395df03c3df2b04c,0x67f2715f0f85df23,0xc5df7b0b5e5df0b5,0xb4b170beb5df17b0,0xd16df11626df7110,0xdf4bbcf6d3df770b,0xcb170e17342df8c3,0x3bbcf1ecb3b4b13b,0x6c3df7c3df73b4b7,0x6c3df13b0d2e3bcb,0xdfcb4b7ac3df5ccf,0x3bcbcb1dc3df5fc3,0xd3bcb7c3df150d0d,0x3bcb1db3df5b50d0,0x5b0d0d3bcb8c3df1,0x2b1b0e52b55eb3df,0xe54b1b53b4b0e52b,0x1e5336df52b3b2b2,0x3b4b0e5a2b1b4b2b,0x5336df52b2e541b5,0xf1ab0d553bcb52b5,0x4ee3df446df1346d,0x2b0e5a150de3f0d5,0x110d0d553bbcf0e5,0x3df0d0ddc3df0d54,0xdac3df0d54b0dec,0xd3e53b0d3b0dccf,0x1b46566560b65655,0x3011065440ba655,0xf01168c016634b60,0x6df4f5df11612a6d,0xc116dcf4a6df315a,0xb02d3df51ba6df8,0xb6df6b7bbb7b0bbb,0xc6df6b8b6b7070b1,0xf0c0b0b0c3b770b1,0xb00b0b07078b708,0xb0c0c6df00b0b00b,0xb0e0c70c0b7cbcb0,0xab6ab6060b06c1e0,0xff6df02b0e6965b6,0xe62bab6c0b2b0b06,0x1b0bcb0b080b02b0,0xb04405b0baa9889,0xe5bcb5bcb4d3df0e,0x57df0b0b8a0ba0b0,0x757df7870b157df2,0x3df770b357df4c7b,0xb277df07d3df3c,0xf477df7b80b70b03,0xf880beb88b6b377d,0xeb80c987df6b087d,0x897df1a87df880b,0xf0bcb0bcb0b00b0b,0xf0b0b157df0b377d,0xbcb1e0b773775c7d,0x7034e0f7e0f70b7c,0xf49be0f740303307,0xbb3df9d3df0c3a7d,0xa7df13b3b776f0c4,0xf842dfcd3df4bcf4,0xb942df5a7df4d90d,0x477df0b10bcb11e0,0xf70b0e74257df0b,0xf0e747cbcb70e0be,0xe27df1ec6b6bece0,0x3df577df8d1d73df,0xce0f7e0f0e748d86,0x8c3dfcd3df76c0c0,0xf7740e71af7d3df,0xb0b09b0b44007e,0xc0b0c0b0bcb6a7df,0x10c0c770c0ccbcb0,0xf0e3b1ecb3b3b441,0x31e70b4b0b0b77bc,0x40b0b45c7df40b44,0x102b0b04477444b4,0x72b5b2b5b2b12bcb,0xbef7df02b0e3700e,0xb0e72b72bcb772b0,0xb0b10bcb100b0b02,0x3300e74ff7df0bb,0xb07747cbcb770b0b,0x74988910bcb100b0,0x5bcb770b0b03300e,0x10b3b100b0b07747,0xe740a0df0bbb0b,0xb0b608df00b0e37,0x8018f0e7473b3b77,0x747b220b10bcb108,0xbc08df00b0e3700e,0x7740e7cbcb770b0,0x65b65b616ab1060b,0xb818df060e36070e,0xb070e62bab772b0,0xf0bbb0b10bcb100b,0x770b0b033077aa77,0x656650b6a7a7cbcb,0xe54460b0ba554616,0xf16465cb3df65562,0x512b8e3df16b38d,0xb8f8df52b338df31,0x6705de3df1b69b11,0x8df15ee3df6d3df0,0xffe3df16711e6fff,0x7c256562b2b565cc,0x3df0106c58df052b,0xf6d58df6acf12b9e,0x5cc3df658df1d38d,0xf7ab56622bae3df6,0xfb3df4c3df7d3d,0xe2f2b2250e259c2b,0xdf6c5b2b3b02b2b0,0xb2b52b2e3df6c8d3,0xd8df5abab498df52,0x12e1df7b7b5bab9e,0xaa95b5b915ba38df,0xb5b0e3df0e7330e7,0x3df2b00670a7a775,0xf2265b57226bc2ad,0x249df2798df1698d,0x2569fd8dffb621fb,0x8df606fa8df052b5,0xb6634fb25bfb61b,0x4cb40b66346dc3df,0x6060b02465ec3df3,0x8df066965b6ab6ab,0xb2b0b6c0b2b606bb,0x8df006322b0e62ba,0x304b6c0b3b0b06bb,0x14b8c349df0b6006,0x60063065fc3df763,0x15417226e58df20b,0xb3b3350e3572b991,0x52b5772b7e3df772,0x9b15f3b0b0403407,0x3108ca7ed3df3b0b,0x2b5b8df153165010,0xb616ab10b60b63c5,0x72b0b733670e6965,0x7aa991170e62bab7,0x5b8e3df773b3b337,0x9b9baa221b1b0055,0xe71df3b3b5d3df00,0xfbe3dfe71dfbd3df,0xdf0d3dfae3df5c3d,0x3c55b0e50c3dfed3,0xdcf53bcb3bcbcb5b,0xdf2d3df3bcbcd3df,0xd3bcb8c51c3df0e3,0x2c3df1e3df2d3df0,0xb616ab10b60b6ab5,0x336676231e635b65,0xbab772b0b1d8df76,0x66ab0b60b6050e62,0xd8df62b622662622,0xe62bab6c0b2b0b2,0x65691e691e650b65,0xe6553b0e0b3d8df,0xb4b65623e6560b6a,0x650e655663b0b2b0,0x62b621e691e6ab0b,0xbab6c0b2b0b4d8df,0xe60966ab0050e62,0xab0c1df0e0b00769,0xab00a0e60e5bab5b,0x42b4066020e60766,0x43e53b3b65662b0e,0x626955a5a5443ba4,0xbe6f0d102c2c053c,0xa1d963df619df1d1,0x3dfbdbd01108c8ca,0xccf0d1b1b3e1dfdd,0xa8ca8cab3df0f3df,0x22616ab106800d0d,0x6767703305330e69,0x2915bb38df10880a,0xe702205335366302,0x922010ab2e0745b0,0x9d60eab1e0722060,0x32667f200464f3df,0x71df0b5267f67f60,0xa6a6f3df7f3dff]) b3z b3I b3J rfl (by decide+kernel)
def b5b:=[fA::a6g,0xff003000ff0030::a6g,0xff003300ff0000::a6g,oF::a6h,oH::b0M,oH::a6g,kH::b0P,kH::b07,kH::a6g,l6::i0::d2::c8::c9::xW,l6::i0::a1O,l6::b0S,l6::b1e,l6::b04,l6::b1T,l6::b0U,l6::a6h,l6::d2::c8::0xf000f030f000f030::I1,l6::b0Q,l6::b2Q,l6::b1j,l6::d2::c8::c9::jC::xT,[l6,d2,c8,c9,b0,jN,b6,d0],l6::b0P,l6::b1B,l6::b0Y,l6::b2k,[l6,d2,c8,c9,b0,b6,d0,0xffffffff00ff00cc],l6::b1S,l6::b0T,l6::d2::c8::a53,l6::d2::c8::c9::R1,l6::d2::c8::c9::xX,l6::a6w,l6::d2::c8::c9::zR,l6::b0A,0xff00f000000000::a6g,0xff00f000f000f0::a6g,0xff00f000ff0000::a6g,z0::a6V,z0::a6O,z0::b0R,z0::a6h,z0::a6v,z0::b0M,z0::b1h,z0::b0T,z0::a6w,z0::a6B,kJ::b0M,kJ::a6g,i0::b2Y,i0::b1Y,i0::e2::a6A,i0::b1Z,i0::b2Z,i0::e2::a7j,i0::e2::d2::a54,i0::e2::a6M,i0::e2::b0z,i0::e2::a6w,i0::e2::a8p,i0::b20,i0::b1e,i0::l2::a6w,i0::b10,i0::b11,i0::g8::a6w,i0::b12,i0::b1w,i0::i4::a6w,i0::i4::a8p,i0::b00,i0::b0s,i0::b1T,i0::a9Q,i0::cE::a6g,i0::b0t,i0::i1::a1q,i0::i1::d2::a4i,i0::i1::a8y,i0::i1::a44,i0::qO::a1m,i0::a7B,i0::b02,i0::b1y,i0::b0U,i0::b2j,i0::d3::c8::c9::yW,i0::b0v,i0::d2::r4::J6,i0::b25,i0::b1i,i0::b13,i0::b08,i0::b1g,i0::d2::c8::g7::K7,i0::d2::c8::g7::J6,i0::d2::b0B,i0::b1n,i0::d2::c8::w1::J6,i0::d2::c8::i9::J6,i0::b14,i0::b2T,i0::a7j,i0::b09,i0::d2::c8::c9::0xf0fff0f0f0f0f0f0::xT,i0::b29,i0::b16,i0::b1k,i0::b1A,i0::d2::c8::c9::h0::xV,[i0,d2,c8,c9,b0,0xff0f0000ffff0000,b6,d0],i0::d2::b0d,[i0,d2,c8,c9,b0,b6,uR,d0],[i0,d2,c8,c9,b0,b6,0xffff00f0ffff0000,d0],i0::b1D,i0::d2::b0C,i0::b07,i0::d2::b0D,i0::d2::b0E,[i0,d2,c8,c9,b0,b6,i7,j2],i0::b2k,i0::a9O,i0::b0z,i0::d2::c8::c9::yS,i0::d2::c8::c9::A7,i0::b0u,i0::d2::c8::c9::zT,i0::d2::c8::c9::yY,[i0,d2,c8,c9,b6,aM,e9],i0::b0w,[i0,d2,c8,c9,b6,e9,j2],i0::b0A,i0::b28,i0::a66,i0::a6j,0xff00ff000f0000::b0S,0xff00ff00330000::b0O,q4::b0S,q4::e2::a1O,q4::b0Q,q4::d2::c8::g7::yE,q4::b0Y,q4::d2::c8::c9::xX,q4::d2::c8::c9::yD,q4::a6w,hR::b0O,hR::b0M,hR::a6w,cD::b0S,cD::b1f,cD::b0O,cD::a6A,cD::b0Q,cD::b0W,cD::b0M,cD::b0Y,cD::a6w,hS::b0M,hS::d2::c8::c9::xW,s5::g8::a8q,s5::b00,s5::b1E,s5::b3a,s5::b1o,s5::a6h,s5::d2::rH::I3,s5::b1b,s5::a7k,s5::b1k,s5::b1r,s5::b0N,s5::b2c,s5::b1s,s5::b0T,kK::b1A,kK::a6g,hT::b27,hT::b0W,hT::a6g,cX::b1F,cX::b1t,b3e,cX::b0N,eD::a6h,eD::b1A,eD::b0N,oK::b1k,oK::a6g,fB::b16,fB::b0W,fB::a6g,kL::a6h,o6::b0n,o6::a9N,o6::b00,o6::a72,o6::a7y,o6::b0U,o6::a6o,o6::a8h,o6::a67,0xc0c0f0f0c0c0c0c::a6j,hV::a6h,fC::b01,kM::b0O,kM::b1r,gC::a6h,cM::a6h,cM::b0Z,cM::b07,cM::b0M,cM::b1G,cM::b0N,e2::g8::a8q,e2::g8::i1::a1s,e2::g8::a1F,e2::g8::a8L,e2::g8::d2::c8::J0,e2::g8::a7S,e2::g8::a8r,e2::a9H,e2::b21,e2::oX::a1s,e2::0xfff00ff0f0f0000::a6g,e2::gJ::a6g,e2::b00,e2::b1E,e2::e3::a85,e2::b3a,e2::b1o,e2::b1F,e2::b1t,e2::a6l,e2::b2d,e2::i1::a7k,e2::i1::a7j,e2::i1::d2::a54,e2::i1::a8O,e2::b2e,e2::i1::a6E,e2::i1::a7h,e2::pV::a6g,e2::dO::a6g,e2::b2f,e2::0x3f3f33330f0f0000::a6g,e2::b05,e2::aL::a1F,e2::a23,e2::a3p,e2::d3::a6u,e2::b1O,e2::a7L,e2::a7z,e2::d3::a7s]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7m:LevelN true b3w 7 b5b:=levelStep_fast (nl:=1906) (nx:=b3K) (decHints b3A 3605 [0xe6922616ab10680,0xabf71df0b0330522,0x65f3df7f3df61bab,0x922616ab1068046a,0xa0df0b03305690e6,0x261e10680a65bab5,0x63e1033050a61192,0x80b10bcb100b0b0a,0xe30b0708b7447b8,0xc0b0c1e0bcb3b00b,0x7c42df0c1e40b4b0,0x1060922010ab2e04,0x460110460ab1e070,0x922610ab10680465,0xf0b60b03307110e6,0x16c2f46c2f6ab6b2,0x63361e160e366a51,0xb566a6304df650b6,0x8f3df562652553b0,0xf29f3df567c22652,0x13ba65156526695d,0x10b3b100b0b00e47,0x3307117447b880b,0x443b0b3b0b3b0e0b,0x62d42dfef3df0b3b,0x6ff3df569656650e,0x4df569a78df925,0x5669265606598df0,0x310560110665603,0x656db565b2265601,0xb8df2266563b0b03,0xf3df8c336653b0b2,0x5cf3df104df3b0be,0xf3df204df3b0b8c6,0x69f3df004df5a65d,0x3b0b60b91e690e6a,0x8f3dfff3df655655,0x51e650b66404dfa6,0x554460b0ba4621e6,0xe6465af3df66566,0x65bf3df6654460b2,0x443ba443e53b3b64,0x22010ab2e055a5a5,0xe5bab1e07090609,0x963e216ab1068046,0x5b225b280b033076,0x922616ab10680462,0xc1df0b03305090e6,0x822a60e5bab5bab1,0xe2e04df9b5b99228,0x11cb0e5baa89b5b1,0xe5b228c5df5b9922,0x1101b1b5a0dfcb1,0x788710b9b100b0b0,0x880b0b0330744788,0xf449bc04df88cb9b,0x5b5b60f5b28fd04d,0xc04df368df5b9922,0x220e5bf04df4c1df,0x9b336a25b56a65aa,0xd04df9b33669b80b,0x651e61b0b625b80b,0xa1b1b440ba462622,0x11886a6226aa661b,0xb25b89b9bab991e2,0x14df56a6a51b1b25,0xe216ab10680a6a21,0xb680b68033056a63,0x625b207269ba622a,0xb07414df39227035,0x70705ab1b14df019,0x4df329270370b8eb,0xe285f424df31e251,0xf35abab707924df0,0xf924df51e29b624d,0xf524df7a0f2b424d,0x20567072325b4e0d,0x4df705df0327c207,0x24df9792ab979261,0x21324df6224df431,0xbcb7b7070ab3729,0x707025b1024df617,0x72b4b0d10370b10d,0x5436df5ab3b3b2b7,0xb0e543b3b55ab2b5,0x914df45ab11513b4,0x1b1b5430daabab55,0xd0d01154b554411,0xe0d3e5914df453b,0xf4b561b656df7070,0xe640e60b6ab6a14d,0xab1655ab56b86df1,0xe010041e65440b44,0x110e0330e073314,0x1b5ab07fb74b112e,0xab11ab5733775755,0xe055ab1151553b3b,0xf06090bb0ab0ab2,0xd0ab60eab1e05b01,0x3e060010f6214df9,0x5b0a04090801b0cb,0x9d0cb0b4bcbcb3e0,0x707000b0044314df,0x8cb0370bd63df7b,0x30b7470700b7707,0x6b0037332e07070,0x440711006b0706b0,0xe740b770b073730,0x70b0b40b47737334,0x440e74b7411414b4,0x1616641e650b6373,0x40b660b0b40e5616,0xdf66e14df5562e54,0x6161f14df4665614,0x4df4b70701b9f8df,0x4df5050100d065b2,0xf9707036500d11c1,0x83df5c03561e63d,0x14df4e0df27c7070,0x7365015051e0365b,0xcd101df2bdb5abab,0x56007070814df25b,0xf613e14df5b224df,0x922020ab7229714d,0xe20220c38df00,0x85f0824df002b01c,0x5f524df50e0381df,0x2092202007220208,0x2b898df707025b72,0x657070f63df9561,0x26724df113650525,0x560070a06560070a,0xe056673b070a0e06,0xb070a0e0566772a0,0x50505670a056433,0xf156372a07220365,0x7006572209ba14d,0x3307113e0a026330,0x2330e26ab0b63630,0x119e1df0b9b62b62,0x220e0363656abab,0x1abab0060e022332,0x46414df124df071,0x63633696650b6363,0x364655113b0b565b,0xb636330e6560b636,0x6565561613b0b562,0x36336966ab0b6363,0xb115c1df0bdb62b6,0x91e0700363656aba,0x11abab1e07026330,0x6363046514df9d07,0xdf6abab4ab40b43e,0x71e0700676766f14,0x305607111e026330,0xe5773b455337736,0x7455754151914df4,0x774553b3b77a24df,0x415145443b4550e4,0x2e012ab445115155,0xa0600d00d01b0ab,0x600460ab6ab1e00d,0x100d00d01b00d3e0,0xb00d14df1e00d0a0,0x8c00440d000d4b4,0xd5076762920720d0,0x52926721b0d17610,0xdfd24df434df3566,0x73dfd93df7676e93,0xf4e0df10b3b3b0b0,0x1c1c4c62f4414e0d,0xf534df1cc24df0e3,0x62f1c1c371df371d,0x52996761c1c462f4,0xf767662f234df566,0xf3b0b3b0b173df62,0x1df14c4c9c1df62,0x334c1c62f4462f11,0x264c4c62f4462f4c,0x363636691e656572,0x65516155770b660b,0x6b34dfd24df234df,0x3b440b7676633764,0xe462f4b1414b4b44,0x71e65764331e41c0,0x660b0b4563636366,0x62f651616155770b,0x676633765e24df66,0x67476a6ab17610d7,0xb4562622671e6776,0x72261161ab477860,0x9967676292672336,0xd176510d5676762,0x1b1e13307331e11b,0x7722629762996767,0x776722667a50a656,0x770ba562633651e6,0x6366a1b7611611ba,0xab6a67aba50a6a53,0x1a2e16baa0b76a6a,0xe1044dfaa144dfa,0x21bd2ff15df91133,0xc16df1f1f826df7b,0x6df744df944df4b8,0x36df95cdb0df3c63,0x146df170f1b23c57,0xb0db0dff6f246df1,0xf8780b78852f8086,0xbba97df080e380f1,0xdf8844df4b89b1e8,0xb228df1b2bb4fa44,0xf1bbb1b1b2b2b1b2,0x21bc44df4b4b344d,0xf958dfcf8df4b1b2,0x27c20221bf6f744d,0xf8844df88235b25b,0x1b7c221b1b5bd44d,0xb2db0dfdb849df21,0xf9c1b2444df5c3c1,0x325b8bb944df6a8d,0x8bbaa8df2325a8df,0xba44dfca8df9c25b,0x880fb2ba7c25b8b,0x2b2b566532237c2b,0xa6cf44df6c5b2332,0x880fb2b12231200,0x5665322332b7c3,0x9006c054df002332,0xbcc486df1b2e66df,0xb0b3b3b0b4d4d1b1,0xdf55db0df56651b1,0xd886df44154df286,0x354dfcbcb4d1b1b4,0x4df1b1babab1d1df,0xb207fccfb254df45,0xf400700b01012e01,0x397df297df004c7d,0xf3a8df3120f011e0,0xdf262c98dfa2a98d,0xf9c320fa54df11a8,0x22020f2e0fb0998d,0xf3e0220010250609,0x4df29c321bfb159d,0x120f2b2b05b24ff5,0xfb064df2fb22029,0x9220110020f3e0fb,0xdf3e022033025060,0x3c05b0024f00164,0xdf037df816b802b0,0x7df0b878811884f7,0xe380187df877886c,0xc7f89b1e86b3b080,0x81e4df8886f6b86b,0x90df0e84889bbb0e,0x674df886b8290df2,0xbbbbba64df88eb88,0xf964df88864dfbb9,0xcbcb117b7bebcb38,0x886b7b6b1e7b4b4b,0xc64df2ecb574dfeb,0xdf04b048fd64df88,0xf0ee0df1726df6e5,0xe64df0fcf8ebb64d,0x5c6df6b8bcb6df8b,0x74dfaa1df8b8b48b,0x9b7b6b7b6bb64dfb,0x21df9bf64df274df,0x80b51df174df0e07,0xf074dfc64df374df,0xdf174df00b0b864d,0x7dfeb60f7b7b0352,0xe7b4460fa57df3d,0x7b6b6b7b60fc74df,0x74df60ff31df60f,0xfebeb88eb974df88,0x77df040452df774d,0xc8eb474df03f0dfb,0x6b6b1ec137df1ece,0x7df44ec7ec7a7df7,0x74dff77dffcfeca7,0x10fec8d6b6bececd,0x74dffcfec174dfec,0x964df774dfd64dfa,0x11881bb800fcffcf,0x6b0df884b89b1188,0xbb86b88bbcb6b0df,0xdf8cb88374dfbb9b,0x8b1158fa74df8874,0x8b8b4b8bcb6b8bcb,0xcbcb00741df741df,0xb7b00e64dfcb0b0b,0xcb721df9bcb7b6b6,0xc74df00b64dfcb9b,0x2c00bfd74dfa64df,0x29df1b17f0e1b01b,0x4b01101baa18c1b8,0x1101b1b1d0e1b4b,0xf848780b788108b1,0xcb0e86b80330677d,0x71bf284df8184df,0xf91b22b592526269,0x5f1080e78062db0d,0x7df848708b788183,0x86b88bb35f033007,0x5f0e8884dfbb9bbb,0xfa84df8984df0b83,0x8010837df2e0952d,0xb67df004c0700b0,0x5262561549df01c0,0x78dfe78df098dffb,0xc88df89f198dfdb0,0x5df921c84df5e0df,0x383625df21321bf1,0x8eb88a25df86b80e,0xeb0e84889bbb8833,0x233d35df12bf1c88,0x2aaa0dfad2f14293,0xf2828292d84df34f,0xdf2f65df21b2b65d,0xf88e65df24292141,0x4b4df5b1e25b9b4d,0x194df229a38094df,0x2889229b2e85df92,0x18129089b9b5b992,0x8b16df11826df7b1,0xf5494df9a4df1c4b,0xdf22f15ca2f5636d,0x5736df925b83f494,0xfe36df1d36df11b2,0xdf5db25283fa2f25,0x460df925444dfc66,0xfc5df55444dfaa5c,0x4d5665aa0b3b3b0b,0x1b086df44c84df4d,0x94dfc31dfc31df1b,0xda4da2fa2fc31df5,0x110d84df694dfa4,0x3b96df21031596df,0x342fc96df22bd1df,0xd5df101d96df0e2,0x96df696df31e96df,0x12250a6df796df1f,0x2122c96dfd96df4b,0xf1d5df21213a6df0,0xdf2126a6df318a6d,0x8b89c01ca6df2d5,0xeb8eb6df6b8b6b7b,0xf864df81c9bea4df,0xb6bf17dfbbbbb52d,0xbbbb7b7bbbcd6df6,0x8bb9b0e844bb9b88,0x8bb87b868fa94df8,0x544df85f6dfd94df,0x4df80e99b89b8f0f,0x7bbb7bbbe94df80a,0x7bbb7b7b5b887bbb,0xf7bbb7bb94dfbb7b,0x5b9bf0ff0f9b994d,0x4dff0f5bf0ff94df,0x21df5b794dff0f1a,0xdf9b921df9b5b9b9,0x878f5b2a4df5b921,0x317df6a4df8bb87b,0xe99b89b81b644df8,0xbbb7b1b7a4df8480,0xbb8aa5b7bbb7bbb7,0x1b894df7b444a4df,0xb1baa1b9b1b8a4df,0xf449b5baa5b4b441,0x7df4b188a4a4314d,0xb86b88b6ba37dfb3,0xb8eba64dff47df1c,0xf937df6b6bd83df9,0xf0e31c7b7b44844d,0xeb1b4df0e8bbaa4d,0xf808bb03bf1c8844,0x31c0e8eb0df8a37d,0xdf0e8bbac89b89b8,0xf1c2af0e89b88aa4,0x8aa4df8eb81c0302]) b3z b3I b3J rfl (by decide+kernel)
def b5c:=[e2::b1l,e2::b1p,e2::b1q,e2::b0U,e2::b1u,e2::d3::a54,e2::a6o,e2::b0F,e2::a8P,e2::a7a,e2::qV::a1m,e2::a7D,e2::a7l,e2::a7r,e2::b2l,e2::b2g,e2::b1b,e2::b1i,e2::b03,e2::b2X,e2::d2::c8::fO::I1,e2::d2::a95,e2::d2::c8::0xf0f0ccccf0f0cccc::I1,e2::d2::c8::i9::M9,e2::d2::c8::i9::N9,e2::d2::c8::i9::I8,e2::d2::c8::i9::I4,e2::d2::c8::i9::I5,e2::d2::c8::c9::0xf0f0ff00f0f0ff00::xT,e2::d2::c8::a5y,e2::d2::c8::c9::j9::zW,e2::d2::c8::a5z,e2::d2::c8::c9::lX::xT,e2::b22,e2::b2z,e2::b1P,e2::b06,e2::b01,e2::b1r,e2::d2::c8::a4E,e2::d2::c8::a59,e2::d2::c8::c9::a1g,[e2,d2,c8,c9,b0,i3,e9,d0],[e2,d2,c8,c9,b0,fV,d0],e2::b3b,e2::b2h,e2::b1B,e2::b07,e2::b2m,e2::b1G,e2::b1H,e2::b1U,[e2,d2,c8,c9,b0,f1,d0,g3],e2::a6N,e2::d2::c8::a5W,e2::b2n,e2::a8K,e2::d2::c8::Q3,e2::b0H,e2::d2::c8::a31,e2::d2::a4r,e2::a9I,e2::d2::c8::a3B,e2::d2::c8::a3i,e2::d2::c8::a4P,e2::d2::c8::a35,e2::d2::c8::a0g,e2::d2::c8::U8,e2::a9g,e2::d2::c8::S8,[e2,d2,c8,b0,b6,0xfffff0f00f0f0000,d0],e2::d2::c8::U6,b2r,e2::d2::b0g,y2::a73,y2::b0R,y2::a6h,y2::d2::a96,y2::b1C,[y2,d2,c8,c9,b0,mJ,b6,d0],y2::b0Z,y2::d2::c8::W7,y2::b0M,y2::b0N,y2::a6x,0xf0f000f0f0f0000::a1s,s7::b1q,s7::a6h,s7::d3::c8::M7,a9D,0xf0f0c0c00000000::b0M,oO::b0P,oO::b07,l8::g8::a7S,l8::b1T,l8::b0U,l8::a6h,l8::d2::c8::i9::I4,l8::a7k,l8::b0P,l8::b1B,l8::b0N,l8::b1H,l8::b1s,l8::b0T,l8::d2::c8::a53,l8::b1U,l8::d2::c8::a3i,kN::b0M,kN::a6g,kO::b0N,oP::b0P,oP::b1G,l2::g8::a8r,l2::b0O,l2::b1E,l2::b1F,l2::b1t,l2::a6l,l2::b0R,l2::b1u,l2::a6h,l2::b2l,l2::a7M,l2::d2::c8::i9::I5,l2::a7k,l2::b0P,l2::b0M,l2::b2m,l2::b1H,l2::b1h,l2::b0T,l2::d2::c8::a6b,l2::b1U,l2::b2n,cY::b0N,cY::a6g,gD::b0M,gD::b0N,gD::b1H,g8::b1V,g8::aW::a8q,g8::fF::a6g,g8::a9N,g8::i4::d2::c8::p4::xT,g8::i4::b0H,g8::i4::d2::c8::J0,g8::i4::a9g,g8::i4::a8r,g8::b00,g8::e3::a6v,g8::b1E,g8::e3::a7J,g8::b1T,g8::iB::a6g,g8::b1F,g8::b1t,g8::a6l,g8::i1::a6v,g8::kW::a6g,g8::u5::a1F,g8::b05,g8::a9X,g8::bI::a6Q,g8::bI::a1m,g8::d3::a6y,g8::b1O,g8::a7y,g8::d3::a6P,g8::b1l,g8::d3::a6Q,g8::b1q,g8::b0U,g8::b1u,g8::a8B,g8::a8h,g8::b2l,g8::b1i,g8::b03,g8::d2::a94,g8::a8D,g8::a7i,g8::d2::c8::n9::J4,g8::d2::c8::g7::p4::xT,g8::d2::a8R,g8::d2::c8::g7::I8,g8::d2::c8::g7::J0,g8::d2::c8::g7::L7,g8::d2::c8::g7::I4,g8::d2::c8::g7::I5,g8::b2v,g8::d2::c8::y6::I4,g8::b2w,g8::d2::c8::w1::I5,g8::b2x,g8::b2y,g8::a68,g8::b01,g8::b1r,g8::d2::c8::a6c,g8::d2::c8::a6d,g8::b07,g8::d2::c8::a6e,g8::b1G,[g8,d2,c8,c9,b0,b6,vF,d0],g8::b1H,[g8,d2,c8,c9,b0,p3,e9,d0],g8::b1U,g8::b2n,g8::b0p,g8::a70,g8::d2::a92,g8::d2::c8::a36,[g8,d2,c8,b0,b6,0xffff0f0ff0f00000,d0],g8::a6j,g8::d2::b0h,fD::b0O,fD::a8q,fE::a6v,fE::b0N,eF::a6O,eF::b0O,eF::a6v,eF::b0M,o2::a6O,o2::b0O,o2::a8q,o2::d2::a4f,o2::a6v,o2::b0Z,o2::b0M,o2::b0N,o2::d2::c8::Z9,o2::a8L,o2::a9g,o2::a7S,o2::a8r,gE::b0M,gE::a7S,gF::b0N,gF::a8r,hW::b0N,oU::b0M,bF::a8p,a9H,s2::b0O,s2::a6A,s2::a1q,s2::a6h,s2::d2::a97,s2::b1n,[s2,d2,c8,c9,b0,mM,b6,d0],s2::b0Z,s2::b0r,s2::b0M,s2::b0N]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7n:LevelN true b3w 7 b5c:=levelStep_fast (nl:=1906) (nx:=b3K) (decHints b3A 3347 [0x13b80b870b15f7df,0x2f48030330967df,0x4f8ebc67df4167df,0x4dfd67df1f1f81cc,0xdf52fe67df703fda,0xf1bb86b888f48594,0x4c8789b78818b37d,0x89b1e8bbb67df1c8,0xb6bec02f1c81c40e,0x41a44dfc37df1ec6,0xc8d7863df9a7df74,0x4dff67df1cba4df4,0xda4df6c6c964dfa9,0xdf93df2b4df494df,0xbb1c02f1c1c48d48,0x7788778878d37df8,0x41e89b0e8bb88eb8,0xbbd4f2b4df80b4df,0x1e8bb883884884b8,0xf102b6b080e4849b,0x72b0b742b12baf7d,0x7df02b0e32b02b2b,0x2b2b5bbb88bb5bcf,0x86b02b2bbb5b2b5b,0x780b78818008df10,0xe89b1e8bb03304c8,0xb52f106b6b081c40,0xb04cbb70b0b7441b,0xbbbb408df0bb0e3b,0xbb1c4bb4bb9bbb88,0x18df106b6b04bf1c,0xb04cbb7667441bb0,0xbbbb318df0bb0e3b,0xbb1c4bb4bb9bbb88,0xa1bbb18df106b6b0,0xb03304cbb70b0b7a,0xcabbabb9bbb88bbb,0x16e8dfaaa2f3cbb1,0xcf8df238df3127c2,0x2925f9a4df023d21,0x8df21f6f209df12b,0x521c2922f22f12b5,0xf15abab2725abab2,0x8df025c21c29c38d,0x342a14b222b5c084,0xdf942c4df22aa4df,0x54fdbafb3c4df649,0xb2232926a9a694df,0x32bb2232bc24df2b,0x9ba4df3a2931c929,0x91c23242f749df22,0xdf3726276671c2b2,0xd8df925beb4dfe88,0x29ca4df70023d272,0x1c4df726276e84df,0xa2fdb2625849df29,0x168df2121949df92,0x1c23285f65f88df1,0xdf2b6b3e0df7729,0x332b90e3942b2b3e,0xbdb4df6c1c6c5b2b,0xf2b2b1c5b2b92b95,0x778df9c298bb378d,0xdf1fb2125c010212,0x262920702722b098,0xba2f3c92198df7db,0x6b2b5c7cda4df9c9,0x42b12bc48df10b2b,0xf1c2b0e31e2b7667,0xb4df6c1c6c5b298d,0x5b2b2b5bfb4df2b5,0xba49df1c2b1c5b2b,0xf2b3c5b49df0e25a,0xdf0c4dfb44dfd48d,0xb99bc0df9b4dfbc0,0xb1bfd1dffa4dfbbb,0xdf7b4df2244aa991,0x9b990e9be48df4f3,0xb9bbbb94df9bbb9b,0xdf99aa9b9b2245f9,0xf1e2f48dfa8f8b4,0xb88c94df9b0e8228,0xf99aa414df9b2289,0x8db3e2058df1c49d,0xa64f64f9980b4df8,0x4dfd44df158df22a,0xdf64f9964f464f2c,0x81df1b4dfbbbb081,0xf5b5b9964f3c4df0,0xc542722aa514df64,0xdf9b8bb58f3df9b3,0xdfdb4df2bb4dfd24,0xbb2b4df8d8dfaa53,0x5b2e91b1b2cb4df8,0x4b4ba499225ba44a,0xbb6b4df44b4df499,0x224f3df2e44a4df4,0x478dfa2a221b99aa,0xf3dfa84aa5a4dfa8,0x81e24224b99a4225,0x4b2822aa995b4848,0x995b484884292922,0xa44a5b31e91b1b22,0x2c2c022a4995ba1b,0x8caa1bf6f509df10,0x1d1d8c963dfa29df,0xdfe31dfe31df0110,0xf22f1b1be31df3b4,0x1d0a3df8c4dfb53d,0xdff84df5c4dfa1da,0xf183f83fab3df7c4,0x190e2cca49dfc49d,0xc2b2bab12b2b100e,0x6cac4df6c5b00997,0x1283f83f881df57f,0x37df106b6b1e0301,0xb0b738831f44dfe,0xf0cc4df0e31c0e07,0x4dfdc4df7b7bb67d,0xb0662df1c07b7bac,0x4df2b2307c2b12b2,0x9566556562b0e0cc,0xfc4df2e0332b0323,0x57fdb2bfb0e090e0,0xcfbfbabab11bc4df,0x671dfdc4df671df7,0x1e802fe200992b2b,0x1baa1b7e78aa81e7,0xdf47ba7a3e7aa2e7,0xf48bd4df6d4df591,0x1086b085f0df862d,0xb8780b78818f37df,0x4df7b080e3807b08,0xd4dfbb6b88bbbb3e,0xb89b5d4df884b886,0x8cd4df848ad4df89,0xd4df762df5f0df84,0x6b4b6bed4df4eb4b,0x4b46b7d4df46b0e4,0x3e40c449b0c44b44,0x8445f0df0e4a62df,0x4b89d4df8bb86b0e,0x48ad4df8489b89b8,0xdd4dffd4df82e4df,0x4d4dfbb4e4df6bbb,0xd4dfbb6bbb6bbb6b,0xf4b0e87d4df6b448,0x4b4b444b9b4b0e4d,0x49bbb3df449b4b44,0x62df445f0df440c4,0x1429420212c78df9,0x2f1086b0487b22a9,0x7b118780b788185,0x489b852f1e8bb033,0xa996ffe4df8ee4df,0xf8823924227c020e,0xc3f4df7c54f8ee4d,0x10212420210e2aa7,0x9e4df5cdb2625420,0x88df3a29e4dfdba2,0x227c8bb988df2328,0xc8bbfe4dfa88df23,0xf9b27c8bbb88df27,0x3df9b959b22f044d,0xc108805b017ca29f,0x1195665322302b7,0x7f4df771df7c2332,0xf55b5b7c57f771df,0xf4dfaf4df188df89,0xf26a966294202729,0xb259252bf4dfcf4d,0xe66df59252cca2f1,0x7f66cc4d1b2507f,0x65660b3b3b0b4d55,0x449f4df4d55a2f56,0x4df0b0b1b1be76df,0xff4dfaa662d1dfef,0x5df7b030212bf4df,0xf1086b048ef4df30,0x778780b78818147d,0xf480b1e80b03307b,0xffbb8f505df8405d,0xb3b3b0bcb3df66a2,0x55c5665661cccc10,0xce28df11af4dffb5,0x5dff0fcc0b0bccc,0x5dfaa665eccf0f3,0xfcccb3dfcccf4df6,0x6ff4df605df9614d,0x82392422458df026,0x270e2aa668405df8,0xaf3df9bfb2525420,0x3dfa2ffb42070272,0x488df232388df3af,0x32ae24df9b22d8bb,0x2d8bb505df588df2,0x5dfcc8bb688df2,0xfe05df0cccc9b22d,0x558df108805bc05d,0x59066932231854df,0xdfc21df2d233205,0x21dfd05dfc21df9a,0xf05df9a0df015dfc,0xdf9a0df5b5bb05df,0xbf3df9ba29252714,0xdf962215dfcc9262,0xb1b036bf3df62215,0x11291b34f025df21,0x7b4b4bcbcb117bcb,0x33925dfeb186b6b1,0x35df1921ba6f118,0x9b18715df21b15df,0x35df2135df944b29,0xf921b1b8815df193,0xdf04b0615df1435d,0x1b038eb1926dfca5,0xfda5df1b025df292,0x221221cb0df5836d,0x6df2b21b22c36dfa,0x6b5df21b0e291b45,0xdf295a54df076df5,0xdf376dfa615df425,0x325df1576df669f4,0xdf1b1b154dfbf4df,0x665440b3b3b0b5b5,0xd4d276dfaac84df5,0x931df254df515df4,0xf931df125df931df,0x144d44dd84df225d,0x6b029802b39c9c1,0xb080e02b6df00b1e,0xe06b37b30bb6b6bb,0xb8b6b08d6df006b0,0xe06b037b25df86b6,0x9b06080ab0ce6df3,0x81e0fe6df00f6df0,0xe08008725df715df,0xe08825df88117df0,0xb00b0801b0f07df2,0x5df83e0117df0a09,0x810e08008825df81,0xb86bcb03b03b8b13,0x7df447bebe83df76,0xb6b7b7b44d63dfb5,0xe3eb88ebe25df886,0x33eb004e4f4ceb0,0x3b00b016f7df08,0x303eb8b51df08d4c,0x308eb067df0400,0xe57df48eb267df04,0xeb125df1367df040,0x7d7df00b38332e08,0x6b06b08006b0e0,0x38308c25dfe15df8,0xb31330e181bb806b,0xdf81186b81884b89,0x8dfa5bf131388d25,0xdfd28df66af4dfc2,0xdf0cf4dff25dfcb0,0x35df1b220f210309,0xb2d58df292a15dfb,0x3122bf38df1212a,0x248df1531df531df,0xdfe63df348df11b1,0x99035df1b1b335,0xf34f22531df925df,0xc15df33235df9934,0x8df1e2826bf135df,0x5df00887c221b2f4,0x34f34fd35df228a2,0x399625df34ff15df,0xf0e2a494e35df4b3,0xf224c3324298725d,0xd2f2aa34f228825d,0xaa231f22a9b225df,0x25dff25df66a29a2,0x2a231fd49df29623,0x8df00229b15df31f,0xf2b2e090e0670065,0x5df0900915df935d,0xb1df635dfe84df53,0x8df7b8dfdb262005,0x68df2625e49df0f6,0x2e2f680529cb0df0,0xdf92fb24229e2f26,0xdf4804df72980c78,0x180188dfdb262078,0xf288df26229525df,0x22e9f2289f29cb0d,0xf1b5f49df1d78dfa,0xdf224b0e2821278d,0xb0e23e8df1b221e8,0x2fd2f998d25df005,0xdfe21df9c9c3322d,0xfd2f4d2fe35dfe21,0x991b1bf63df4e8d,0xd2f99e21dfe25df0,0x424b290e322025df,0x35df425df121b1b5,0x4092924224b2828,0xdf2e033224b48480,0xc0b29df0101b0409,0x35df3e0b09df0a08,0xf84dfa35df415dfc,0x6df921b1e2105d00,0x21b21b22045df193,0xb88bb1145df045df,0x30e17973df1b7141,0x3df1b1e1410d1e13,0x922a2568df4282db,0xa332220fd2f84c88,0xdf1088df262d68df,0xb10e28212220f445,0x80f6622881221b2a,0xf2b21b21133645df,0x8922a280f4282280,0x226680f745df84c8,0x12280fb78df2a233,0x21e81221b2ab1282,0xdfaa3d73d755df72,0xdf921b20e1331155,0x3d21b21b223d1936,0xb71a1b88bb1945df,0xd1e1330e17a73df1,0x282eb3df1b1e1a10,0x1221b2858df1210e,0xf11a55df22112e81,0x83df855df711945d,0x213313daa155df7c,0x890e2a22668dfa28,0x9c3d1555df184c3e,0x34c2273d955df79c,0xc4cfb3df255df4c3,0x3d23d52621059df4,0xb262a2a23dfb2a22,0x23da255dfa45df1d,0xdf27271e2858df2a,0x2e8c45df9b887668,0xb77229b1855df177,0x21a55df73373daa9,0x18bb8bb50f2855df,0xfaa50f71b117172e,0xa2a1e21b1331a73d,0x848a8aae45dfa8a8,0xa70c3dfa1b1a1a1b,0xa2a334a4226f3dfa,0x1a2e18aa2c355df2,0x1cf3dfaa71c3dfaa,0xdf2a2255dfa1330e,0x778aa2c2ca2c7455,0xdfa1b1a1a11ba71b,0x7a7aa77a70ea7b45,0x22a2b55df92a2a33,0xa2e18aa2cb55df2a,0xdf3dfaa72c3dfaa1,0xc55df192621330e1,0xe55df262262e55df,0xba76778660b0ba67,0xa6d55df61b161611,0x289fa63376a671e6,0x65df165df188df03,0xc78df03294f075f0,0x228291e21b1bc5f0,0x95b225b1b221b848,0x1b8e0df885b24242,0x75df5b1b5bc65df,0xf445b9922141df5b,0x88e0df8dc81bd65d,0x8e0df8aa2b88e0df,0xf1b8e0df848a65df,0xbaa2b141df1b175d,0x1df2baa2b4b441b2,0x2a2ba2b814df4414,0x5df2b01b36df2b01,0xab12e0100575df47,0xe0db0904c0e0330,0x875df00803b1e02b,0x5df07b0eb0ea0df0,0xdf3034c0fb0df0b7,0xea0df0975df0a75,0xb0df0c75df07b0eb,0xb7b775df0e75df0f,0xfd75dfea0df7bebe,0xdfea0dffb0dfea0d,0xb7b475dfea0dff75,0xdfeb7beb7beb7be,0xc3dffb0df085dffb,0x7b33010247df2e03,0xc4c2e04c330700b0,0xc004c4c007beb004,0x4c0875df10e04c4,0x50e02b0a75df023,0x259dfdb00b75df7b,0x2303c0d75df50601,0xe0485df2e033003,0x5df4c0302b0db009,0x5df4c03089f4c0f7,0x4c075f675df24f08]) b3z b3I b3J rfl (by decide+kernel)
def b5d:=[s2::a6M,oV::a6g,oW::a6g,b21,b1V,gG::b00,gG::a6h,pB::b00,aK::b02,aK::a6o,aK::a60,aK::a6F,aK::a63,pD::a1m,pF::e3::a1m,0x3000303030003030::b03,aW::b00,aW::b1E,aW::b3a,aW::b1o,aW::b1b,aW::b1r,aW::b2c,aW::d2::c8::V0,dM::b1i,b2t,fF::b1g,fF::a6g,kP::b1b,hY::b26,hY::a6g,gI::b1F,gI::b1t,gI::a6l,i4::b1t,i4::a6l,i4::dO::a1t,i4::b05,i4::b1X,i4::b1x,i4::b1p,i4::b1q,i4::b1u,i4::a6o,i4::b0F,i4::a8P,i4::a7a,i4::a7l,i4::a7r,i4::b1P,i4::b06,i4::b01,i4::b3b,i4::b2m,i4::b1G,i4::a6N,i4::d2::c8::Z7,i4::d2::a5x,i4::b0H,i4::d2::a4r,i4::d2::c8::a3B,i4::d2::c8::a35,i4::a9g,i4::d2::c8::S8,i4::d2::c8::S7,i4::d2::c8::S9,i4::a9W,i4::a6j,0x3030303033333030::a6g,0x30303030ffff3030::a6g,gJ::b08,gJ::a6g,dN::a6g,eG::b13,eG::a6g,dA::a6g,kQ::a6g,pH::a6g,pJ::a6g,dB::b1m,dB::a6h,pL::a6g,kR::b03,kR::a6g,gK::a6g,0x3303000033030000::a6g,kS::a6g,pM::a6g,pN::a6g,iA::a6h,pO::a6g,kU::a6g,0x3330333000000000::a6g,pP::a6g,w0::e3::a9Y,w0::a69,w0::i1::a9Y,w0::a9V,w0::a6h,w0::b0P,w0::b0T,aX::a6h,aX::b0j,aX::b0X,aX::d2::a3m,aX::a7N,aX::a6j,aX::b0I,0x3333000003030000::a6g,0x3333000030300000::a6g,0x3333000033000000::a6g,e3::dO::a1t,e3::b1Q,e3::b05,e3::aL::a6h,e3::a7x,e3::b1X,e3::a7B,e3::a6D,e3::b02,e3::b2i,e3::b1m,e3::b1x,e3::b1z,e3::a71,e3::a6o,e3::d3::a2l,e3::a9Z,e3::d3::a1o,e3::a7a,e3::b0x,e3::qW::a1m,e3::qX::a1m,e3::b0y,e3::a7l,e3::a7r,e3::d2::c8::lT::I1,e3::b3h,e3::b1K,e3::d2::c8::w1::K5,e3::d2::c8::i9::K5,e3::d2::c8::0xf0f0f0f030300000::xT,e3::a8J,e3::b1C,e3::b09,e3::d2::c8::c9::jD::xT,e3::d2::c8::c9::fS::xT,e3::d2::c8::a5S,[e3,d2,c8,c9,b0,mF,b6,d0],[e3,d2,c8,c9,b0,jL,b6,d0],e3::b1P,e3::b1L,e3::b06,e3::b01,[e3,d2,c8,c9,b0,tL,b6,d0],e3::b1v,e3::b24,e3::b1R,[e3,d2,c8,c9,b0,0xff30ff00ff30ff00,b6,d0],[e3,d2,c8,c9,b0,uB,b6,d0],e3::b2b,e3::d2::c8::a4D,e3::b1M,e3::b23,e3::b19,e3::d2::c8::a07,[e3,d2,c8,c9,mF,b6,d0],e3::a6N,e3::a9W,e3::d2::l4::K7,e3::a6j,e3::d2::a2Y,e3::a74,e3::d2::a3s,e3::a7h,e3::a7J,e3::d2::g7::a1H,e3::a90,e3::a91,e3::d2::b0J,e3::d2::c9::a4P,e3::b0I,e3::d2::a2o,[e3,d2,c9,b0,e9,d0,j2],0x3333000033333030::a6g,0x33330000f3f3f0f0::a6g,0x3333003033330030::a6g,0x3333003333330000::a6g,0x3333030300000000::a6g,iB::a6g,0x3333222233330000::a6h,0x3333303000000000::a6g,0x3333303030303030::a6g,0x3333303033330000::a6g,cE::a6h,cE::a6Y,cE::a6X,pR::a6l,pR::a6g,pS::a6g,h2::a9V,h2::a6h,h2::d3::a1p,a7A,h2::d2::0xc0c0c0f0c0c0c0f0::I1,h2::b0Q,h2::b2R,h2::b1j,h2::d2::rN::I1,h2::d2::a9h,h2::d2::a1u,h2::d2::a9i,h2::d2::a2v,h2::d2::a9j,h2::d2::a1W,h2::d2::c9::0xf3f3f3f0f3f3f3f0::xT,h2::d2::b0K,h2::d2::a1B,h2::d2::a1v,h2::a6Y,h2::d2::a1D,h2::d2::a2P,h2::d2::a2h,h2::d2::a4Q,[h2,d2,c9,b0,b6,d0,0xffffffff33333300],h2::a6X,h2::d2::a3h,h2::d2::a1I,h2::d2::a6b,h2::d2::a2o,h2::d2::a2y,iC::a6g,iC::a7c,iC::a1t,i1::b1Q,i1::b05,i1::a7x,i1::a7B,i1::b02,i1::b1m,i1::b1x,i1::b1z,i1::a9Z,i1::d2::c8::0xcfcf0000ffff0000::I1,i1::d2::c8::g7::U3,i1::d2::c8::g7::I9,i1::b1K,i1::b1n,i1::b2U,i1::a7j,i1::b09,i1::b15,i1::d2::b0a,i1::d2::a5P,i1::b1W,i1::b1L]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7o:LevelN true b3w 7 b5d:=levelStep_fast (nl:=1906) (nx:=b3K) (decHints b3A 5286 [0xc0e0fbfb33abab11,0x75df24f4c0285df4,0x4cdb75f4cdb99005,0x291020f108802b2b,0xf03302332566592,0x5df24f4c4cac1df2,0x8df1088020f20f58,0x906992291c54dfa5,0xe61df80f03302332,0x85df0e4ce61df75f,0x4cdb4cdb80f75f6,0xa1d54dfb58df1088,0x233256659224c20,0xc071df071df3d022,0x4c9c9c4c4c885df4,0x4caa3db85df785df,0x2b2b4c3dfa85df4c,0x1564dfd58df10880,0x330522526629226,0xf495df7e1df195df,0xf0394df295df095d,0x3b1cb3bf16dfa26d,0xf0e6b795df6b4b6b,0x7df0b6b77b887b92,0x36b0cb6b776b0b7c,0x6bb64df6b3b06b0e,0x6bcbcb6b6b4b6b0c,0xf126dfd26df6bc8f,0xdf04bdca16df916d,0x7df7b0877df00a95,0xf0c95dffd547df45,0x977dfec16b110160,0x4ec7ecaa7df78dec,0xb1a47df1ec647df4,0xce95dfecd95df116,0x6b8b000e1ec4b4be,0xdf8b9b8bbb8b7b8b,0xb0011ce0df8bf59,0xb0b0b00012dfbb0b,0xb372dfd95df004bb,0xf8b0b8b779b8b3b8,0xe0bb0b113b8b069d,0x72dfe95df004b0b1,0xb8b4b8b4b8b6b8b4,0x4d4df4bbbbb4b114,0x72df04b4b0e01e0b,0xb08b0101004b4b05,0x102b08b08b08b08,0xb0b0b5b0110ae10e,0xb2b01102b5b5b2bb,0xdf00e1001102b4b0,0xb4b1bdc7b07b0672,0x4df5b1b1b990e1b4,0x1b00e1b0b0b5b934,0x1e1b3f1df0e1b05b,0xab2249df5b1e1b4b,0xdf152f036df8ab95,0xa5df6a5df7b4b816,0x2fbca0dfccf36df5,0xdf15c1b1bccf46df,0xdf8a5dfb36df1a36,0x5a5df22f6a8dfca0,0xdca0df9b1b98a5df,0xdf6a5df958df91b4,0xb1b2b045df97b7a5,0x1b5b2b2b228df1b2,0xdf1b5b995b1b4b4b,0x2c2c01b922f12a19,0x29df8c1b1b17f1d0,0xf1d15da1d1d8c1dc,0xf1d0110109df009d,0x1bd71df9a5dfd71d,0xb1b1dba5df1d1b1d,0x1fad49df415df1d1,0x931f2b0880a7f2b3,0xb03302b2b5665922,0xdf9c2b6cca5df6c5,0xfa5dfea5df22bda5,0x32b31f30880e0a00,0x2e0330e056659229,0xf2b5b9c2b6c0b5df,0x1b586df2002b1b5d,0x7f4d1b1bfbd66df9,0x6651b1b0b3b3b0b0,0xdf444db66df554d5,0xfcbcb1b4d4d1b176,0xb1bababfc1df3b5d,0x6df664d6515df4d1,0xf2621b24d1b1b1d6,0x5660e50b3b3b0b07,0x6df444db66dfaa4d,0xb5df3b3b1b221bf6,0x615df4d1b1b553b9,0x1df66110b0b23232,0xb3b1221337a6dfa2,0x6df7b114b4b55113,0x17c5df8b6b6b7bbd,0xb13bfb5df7b1c5df,0x27df0872dfc64df7,0xb2c5df0607df07b1,0xb7b6b8bcb090df7,0x4035f7b9b1cb9b0b,0x7bac7b4b337df404,0xdf5d4df7b737df44,0xf1047df447b81972,0xec6b6bec7b4b9b5d,0x8d78dca7df70e18d,0x4df8d1331537df44,0x5df118d11ff0dfd6,0xbcb1ac114b4b8d4c,0x637dfeb3b3b7788c,0x4b4b7b7b1188cbcb,0x72df4c5dfcb3c5df,0xeb4b4b88eb227dfa,0x7bcb4b11884bcb4b,0xe15b05b6b01e4b7b,0x3302b442b70b0b70,0x5bcb115b0e1cb5b0,0x1bb06b6b05b0e10e,0xf08df4463f76670e,0xb11bb0e1cbcb0330,0xb06b6b0114b4b3b3,0xfaa77f70b0b70e1b,0xb0e1cbcb0330a18d,0x667111b1bcbcb11b,0x3d8df925bab76697,0xeb5df0709db8df07,0x976915df291cc5df,0xdf9a929abe38df66,0x20940298cb5df748,0x28b5df1358df6699,0x670e15b0b5b6b0b9,0xcb5b13312b442b76,0x8110e5bab115b0e1,0xe128332b2b21228,0x6625b0e21925b1e2,0xb22180c5df282b2b,0xf1180fab0e25b925,0xfabcbabcb348df80,0xab1f2fcbababab5d,0x991b1babd0f22ab1,0xb0edb448dfdb5522,0x9db1db113f3c5dfc,0x548df221b1babab9,0xcb4c5df758df94b2,0x1b1b3d1b1b0e2db8,0x5df1bdc1bdc11b11,0x111b1b4b4b1b1bdb,0xb4b22ab1b5c3df1b,0xb884b4b4e5b22991,0x8221b1b995bab114,0x4b280025b2b2b228,0xb1b0e25b925b2218,0x5b2212184b282cc1,0x23b71df5b24b21b2,0x1df5b332b2b11232,0xe5b9c5df2120e1b7,0x7f2002c2c05b0e10,0xd29df8c1121b21d1,0xdab39dfa1d1d8c1d,0xd0110109df009df1,0xc71df6c5dfc71df1,0xb1b1dbc5df21b21b,0x53e20880a15df1d1,0x12803302b992b566,0x5122132230880221,0xdf5b03300992b566,0xb5f03749df1e11e1,0x105060122042f2e0,0x2088000d5df3e090,0x280330911956653e,0xb21a3df0e283d5df,0x935c449df24d5df1,0xf2b0bc7d5dfbc91b,0x110042f3e02bc15d,0xf3e0933050601220,0x5df0bc042f008d5d,0xfd5df008802b00ad,0x121b211bc11b1f22,0xdfbc033093395665,0x1dfcd5df301df301,0x1fb1fbcbc301df30,0xdfbc1b1bbcdd5dfb,0x9596693e20880d15,0x2282e5df88033059,0x43f3e5df5b5b9b9b,0x2b91193e208805b2,0x7722778803302baa,0x8027727750f4e5df,0x9596691221122108,0x5a0df5e5df033059,0x6b17b8b5bab5b43f,0x10818807b6b0cb88,0x7df448e5df70b0b7,0xe8cbcb6b6b0330f2,0xb6b53ffe5df9b9b1,0xf112dfee5dfcbcb6,0xdfde5dfe15dfce5d,0xab19229660880e72,0xcb03305aa511b696,0x3f5dfab61b61ba5f,0x2e0ab03349df1b1b,0xe05010106092208c,0x296608800ab4b4b1,0xcb03305115106192,0x1b1b5f5dfab66bd,0xb522592297c2b088,0x2bab6c9b03302b2,0x52b1221922966088,0x9babf0f9b03302b5,0x20f2e07f5dfab66,0xb1e02b0a01220922,0x2966088009f5df0a,0x3302baa2b122192,0x5dfab669bab45f9b,0x7b887b0b0b0770af,0xb0330cb449b108b1,0x5df3b0b0b9b1e3b6,0x880082dfdf5dfcf,0x2b2b566592293c2b,0x2bab6cef5df0330,0x52b1661922966088,0x12fcb0b0b03302b5,0xfab006dfab66abdb,0x6012203c2e0106d,0x8800ab1e02b0a01,0x2baa2b1061122166,0xb6613fcb0b0b0330,0x2a21b1e212206dfa,0x220b0b11abaaab15,0xdfb06df306df5566,0x23230e212553b406,0xdf66220b0bab33ab,0xb506df55906df306,0x6b6b07bf606df553,0x5df10b0b11771880,0xe80b0b0330cb44ef,0xdf3b406df3b0b0b1,0x50440f4f806df506,0x806dfab33db306df,0xdb706df5606df8cb,0x700b07b08012e02,0x1b1e013e040f001,0xdf14b22001001020,0xf12b0e12b4b2b306,0xe12b4b2b02e1438d,0xe01e100538df12b0,0x104b04b04b04b014,0x1001b04b01b3e01,0x12b0881e02b1e021,0xe102201156659220,0x922912b08802b4b5,0xb0d0e10330115665,0x5922912b08802e12,0x2bab1e1033011506,0x4ba21df0b0ba0e31,0x552e1a0e15331166,0xdf6b7bbb7bbbbb7b,0xdf6b8b6b1016b0b6,0x3b026df1a26dfdb6,0x5df4b0382df4b3b1,0x6df0580dfbb7b089,0x7c0df216df4b1b2,0x5b8995b3b5b07b7b,0xe3b663b9544df8,0x116df416df05b10f,0xb616df3b3b5b2e3b,0x4b06b103b3b5b5b3,0x226df1d26df0a9f0,0x87b0716dfdcf06df,0x644df81b8991baa0,0xc04400e1b0b0b5b9,0x2f1df0e1b4b4b1b2,0xb05b0e1b44a1ba1b,0xdf3114b4b0795df4,0x4bbd4b744df4b5a5,0x4b326df114bb73df,0x4b1581df0e4b3b3b,0x17b6c3df4b4b14b1,0x6df627df4c7b4b18,0x44df4b0475df1103,0x136df03844df7b0f,0xfeb86b8bac4df4b1,0xf727df6b4b888e5d,0x4b0b0b9b6b8b156d,0xf5df1256df927df7,0xdf74b88ef5df8ebc,0x6ba95df406df1b27,0x4df4b6a5df144b6b,0xb117c73df4b74b94,0xd116c1e26df40f14,0x4b17c3df4b3e1410,0xdf4b8d144b6b6bec,0x117d73df4b74ba44,0x16df1f26df40f14b,0x4b1e1410d116c4b7,0x4b8c3df4b11494df,0xb3b74b73b44cb4b1,0xe3bcb3b3bcb4b4b3,0xb444b113b1cc0df3,0xb4004b4b04b3b4b3,0x26df0110b0b8b8b4,0xdf115e7df0326dfe,0x3df256dfe64df156,0xbc26df3b3b4b4b18,0x4cb3bf83dfcc0df3,0xbff26dfcbcb114cb,0x3b016df44b431e18,0xb011441143bbcf44,0x75b2b5b2b12b02b6,0xf02b0e3101172b0b,0xb1e12b10d0e19f7d,0x891407b7b02b12b4,0xdf03301170b0b798,0xb4b1e1410d1e1a81,0x1b7a5df1406b1b05,0x3301170b0b71bbb,0xcb1b1e1410d1e1dc,0xb2b5b2b12b02b6b0,0x2b0e3101172b0b75,0xe12b10d0e1908df0,0x7b1408802b12b4b1,0x3301170b0b77b22,0xb0cb4b3e1410d0e1,0x74bbbbb63f1406b6,0x413b0e1033011766,0xf1a06b1b03b3b1e1,0x1170b0b71bbb1b77,0x1e1a10d1e12c0330,0x16df2b002b32cb1b,0x6df5a36df1b36df8,0xdf1b229fb460dff3,0x5046dffb460dff46,0xb5bb05df1b18a0df,0x1b795b1b9141b7b7,0xd115b0e1330e175b,0x5b5b1b5b1b1e1410,0xb795b1b91a1b7b7b,0x115b0e1330e175b1,0x5b1b5b1b1e1a10d,0x46dfb16df2b002b1,0x12291b22bd36df12,0xb303b316df1b222b,0x1246dfc16df2b002,0x766712291b2146df,0xb52bab0d10d15067,0x667ab0d117667762,0x52bab0d10d150677,0x1b1b6651b6b44df9,0x51074b51b3f5df1,0x6df1846dfd16df70,0xf5df116157654b34,0x662b62b51b546df5,0xb52bdb0df1db0df5,0x5df1a2f5662b62b2,0x702b1b09b952b7f,0x80f1a46df3b416df,0xf13b516df1b662b2,0xa0df5262b62baf5d,0x4df92b52bca0df1c,0x5df11b1b6251b6c4,0xf2b005304b4b1b3f,0xb746df1846dfe16d,0xdf5f5df116351b64,0xdf5262b62b1b946,0xb02db52b006df146,0xf92b1b1d46df02b1,0xa0df1b662b67d44d,0xbaa2b1b5b206df18,0xb4b4b001b1b91b91,0x1b44a1a1fe1df0e1,0xb12b0b2b6b2b5b0e,0x330e176675b2b5b2,0xb2bab1e12b10d1e1,0x2b5b2b12b0b2b6b2,0x4b2b1330e176675b,0xb2b5b1e12b10d0e1,0x2b231534b2b112ba,0x15150e12b330e15b,0xb1b01e12b12b4b1e,0x4b1b411b946df4b4,0x1b01b0e4bac3df1b,0xbf6f1b8a5df1102c,0x110111be6f1b8c1,0xf1b11a1b11554b4b,0x6df55661e91ba6cc,0x5511aaba5b513b52,0x26df0e5662b25156,0x6df2b50e11e513b6,0x64b99fab1ba05533,0xb50d113b0d001156,0x5436df4b511aabaa,0x2b222b22152bb2b5,0x5bcf8df1e2b849df,0x5c52b556c826df6c,0x5b2b2b5b736df0e1,0xa2002b636dff15df,0x11acfe49df1e21b,0x926df431df431df0,0xf5fa536df55431df,0x9dfcc3df836df11a,0xdf585df1575df160,0x2b2915992b2b9460,0x6df6c036df6c5b2b,0x5025df5b2b2b5bf4,0x2bf36df0e1fb52b5,0xdf5b0011991ba099,0xb55971df136df971,0x525b046df11afba5,0x46df5639dfab46df,0x402b2b0211500e1c,0x12b2b1152b552b0e,0x5a0e5443b2e52b51,0x4554b54a510e545a,0xe5451e43b51ba1b,0x46df2e40e5914df4,0x592291a08805544e,0x2c0330110e311566,0x1b1e1a10d115b0e1,0x650229311308805b,0xb1b3e10220133156,0x156659229aa08805,0xa9b1b4b4b0330169,0x229aa08805b1b44a,0x1e7033010a151159,0x60922042e01e7aa,0x8001b3e0100e2005,0x21b156659229aa08,0xf1b4b4b033011b0e,0xdf1b44a1ba1b4f1d,0xb887b4406b6b00d3,0x34b0108b170b0b77,0xb4bdc6b6b3b04b0e,0xe04b4bcb4b1e40c4,0xe010905060122042,0x156653e2088001b3,0x4b2284b880330199,0x21aa088025b1e49b,0x4b03301091566512,0x6b044aaee1df1b4b,0x170b0b718818806b,0xe84b556df0330144,0x1ba54b4b1e49b4b1,0xbaa22a448a212251,0x2001b401141ea9b5,0x4df42284880e4242,0x4aa2e4961df49ba1,0xdf4b4d0b3b3b0b2e,0xb4b554b56654b154,0xbabab4b4b1b440e1,0x1060922042e01b1,0x88001b0ab3e0105,0x3015511061922966,0xb5dfab4b4b0b0b03,0x4331b4b444bab668,0xb3b3b0b1b331b63,0xb56654ba54df4b4d,0xb1b553b4b554baa4,0x17b887b4406b6b01,0xb0b0330177110b0b,0xdf3b066df1e3b0bc,0xb443b3b0b0b3b9b5,0x3b44b0b1e4b443b4,0xb0b440b0b40b0b14,0xbef4df44d56df40,0xbcb4b0b8e40b0e4,0x3b4b354df4b3b5df,0x444b3b444b3b0b0b,0x856df0bf56df0b4b,0xb1e3b956df442e0b,0x94df44c56df3b0b0,0x43b125df44e56df5,0x166df440b443b0b4,0xb0b4d2e1b582df44,0x1b4a5df1b0b3b1b3,0x5aa556654d1b4b4b,0x219b591b1b4b441b,0x1b12594d5386df59,0x4df1b04d5586df59,0xdf4d5786df529085,0xb0b41b41b444d776,0x986df1b4b4b1b0b3,0x4b1b5aa556654d1b,0x5b54df54daaa2ffb,0xdf4d3b0b3b0b1b1b,0x5aaf61dfc56dff61,0x75df444da2f4d566,0x4d4daa4d4d460df6,0xf54d66a2ffb225df,0xb3b0b3b0b1b1b507,0x566ec1dfd56df0b0,0xdf444da2f554d566,0xd1325df4daa66065,0xdff4df4dc05df664,0x54df4d1b754df1b4,0xd61df4d3b0b3b0b4,0x566544d61dfe56df,0xcb0df4dbc4dfaa4d,0xd1b4d444d694df4d,0xb4b3b0b1b0b1e1b4,0x5aa556650e1b07f4,0x86df1b1b161b444b,0x694d91b1b907f664,0xb3b0b3b3b991b07f,0xb1b1e53b066df3b0,0xf5665425df776df1,0x686df444dfaa286d,0x440b5454ba54df44,0x565c84df444d443b,0x65510e5a440ea446,0xaa4d443baa0b2155,0xa455a6562e59e4df,0xbaa0b1b5a51b1ba4,0x6565aa2f0ea4d443,0xb1b45454ba4a4aa,0x59f4df444d443b44,0x26566aa54540e656,0xf66676df440b660b,0xe1b64646566215d,0xaa440b660b7e8df6,0x1b1164646a0e6a2f,0x566df40b0e41b0e4,0x4876df44d3b43b44,0x6565345df4245df4,0x4b01b401144a5a5,0x6df40b4499f41b46,0x5df444d3b43b4466,0x55a4a1e46562e544,0x866df40b441b444b,0xb0df0e44d3b43b44,0x541b44a4a465654c,0xb44166df42c1b5a,0xa4d3ba3baa966dfa,0x5dfaa45dfaa976df,0x41ba41ea4a6565b4,0x60b4460b8e8df61b,0xf64d3b60b66a66df,0x55df6c55df66a76d,0xb4e51b5646a0e64d,0xe545a5a0e5443ba3,0x3b0e0b6560e50e63,0x88065656651e656,0x803301aa116613e2,0x1bab661b1e284b1e,0xa1b61b4b441b1baa,0xba60b161b66561b,0xe6a62624d448660b,0xb1e21e864646a641,0xb444b1baa1b1b66a,0x6df88aa886681e21,0x69b6a69b9e21e809,0x1010fd1010a4a464,0x90803b4e037496df,0xe05b06f6df03b060,0xf03b003b3b296df3,0x396df03b794df21,0xa04b00b0908043e,0x4b4b196df3e05b,0xc101001b00e4b01b,0x8b6b101088b039c9,0x100303b6b10103b,0x131332e0506df11,0xe06b06b06b10e010,0x12010131306b6b0,0xdf2b685df3003001,0x10928df768df785,0xe0122020032b9c1,0xf88df00e20221c,0x1220330ab011e02b,0x32b09c0101012200,0x9c05b2209c3e09c0,0xc09c5e09b09c02b0,0x4b60301011e09c09,0xab1010]) b3z b3I b3J rfl (by decide+kernel)
def b5e:=[i1::a68,i1::a8C,i1::b01,[i1,d2,c8,c9,b0,tN,b6,d0],i1::b17,i1::b1v,i1::b1R,[i1,d2,c8,c9,b0,0xff30ff30ff00ff00,b6,d0],i1::b18,i1::b1M,i1::b19,i1::d2::c8::c9::T9,[i1,d2,c8,c9,b0,b6,eU],i1::a8H,i1::a6j,i1::a7h,i1::a7J,i1::a91,i1::b0I,fG::a6Y,dO::b0Q,bG::b0Q,bG::b0X,bG::a6Y,kV::a7c,0x33f300f033f300f0::a6g,kW::a6g,0x505050505050f0f0::a7r,0x5050505050f050f0::a7l,pZ::a7D,0x50505050f0f05050::a7a,u5::b1l,u5::b1p,u5::b0U,u5::b1u,u5::a6o,u5::b0F,u5::a8P,u5::a6F,dP::a1F,kY::a6h,qA::a6h,0x5555000055ff0000::a7l,qB::a7D,i2::gN::a6h,i2::bH::a2D,i2::d3::a8E,i2::b02,i2::b2i,i2::d3::c8::c9::Z5,i2::b1y,i2::b1l,i2::b1z,i2::b1p,i2::d3::c8::W7,i2::b0U,i2::b2j,i2::b1u,i2::a6o,i2::d3::a2l,i2::a6L,i2::a60,i2::a6F,i2::a63,gM::b0U,gM::a6h,qC::a6h,iE::a6h,eI::a1m,aZ::a1m,dQ::a6h,aL::b0U,aL::a6o,aL::a8h,aL::a6F,lE::a1m,aC::a8n,a9B,aD::a7m,a9X,l7::a6n,l7::a6i,l7::a61,l7::a6t,a9r,w9::b02,w9::b0U,w9::a6o,w9::a60,w9::a6F,w9::a63,eK::a6p,eK::a1m,lF::a1m,fJ::a9d,fJ::a1m,0xaaaa0a0a0a0a0a0a::a6n,bI::a6Q,bI::a1m,t6::a6q,t6::a6n,t6::a6i,t6::a6k,t6::a61,t6::a7u,t6::a6t,t6::a1A,0xaaaa888800000000::b0U,qS::a6i,iH::a6k,d3::a7K,d3::a7Z,d3::rE::a1m,d3::lJ::a1m,d3::lL::a1m,d3::iI::a1m,d3::0xbbbbaaaa33330000::a1m,d3::a8s,d3::c8::a4t,d3::a9a,a6D,d3::a62,d3::a6Z,d3::c8::lO::I1,d3::a8Y,d3::a6R,d3::c8::iP::I1,d3::a7o,d3::a6u,d3::a9b,d3::a6y,d3::c8::lU::I1,d3::c8::bA::I1,d3::a8E,d3::c8::iT::I1,d3::c8::gU::Z1,d3::c8::iV::I1,d3::c8::gW::I1,d3::c8::k6::a1u,d3::c8::k6::a1W,d3::c8::k6::a1v,d3::c8::k6::a1D,d3::c8::a5r,d3::c8::g7::a1Q,d3::c8::g7::a1w,d3::c8::g7::a1v,d3::c8::g7::a2c,d3::c8::g7::a1o,d3::c8::a9h,d3::c8::g7::I9,d3::a7b,d3::b0B,d3::a6P,d3::c8::bZ::a2c,d3::c8::bZ::M7,a9E,d3::c8::y6::a1o,d3::c8::a9i,d3::c8::i9::a1Q,d3::c8::i9::a1w,d3::c8::i9::a2c,d3::c8::i9::a1o,d3::c8::a9j,d3::c8::i9::J8,d3::a8j,d3::c8::a5I,a7z,d3::a7s,d3::a6S,d3::c8::c9::lY::xT,d3::a7R,d3::c8::c9::jE::xT,d3::a9f,d3::c8::c9::gX::xT,d3::c8::c9::Z5,d3::c8::c9::z2::J8,b3f,d3::a9R,d3::c8::c9::P7,d3::c8::c9::l0::I8,d3::c8::c9::l0::J0,d3::c8::c9::l0::I4,d3::c8::c9::l0::I5,d3::a9S,d3::c8::c9::k1::I7,d3::a7p,d3::a6H,d3::c8::c9::dF::I7,d3::a9c,d3::a7E,d3::c8::c9::a3w,d3::c8::c9::h0::M7,d3::c8::b0K,d3::c8::c9::V9,d3::c8::c9::mD::xT,[d3,c8,c9,b0,mH,b6,d0],d3::a7O,a64,d3::a6I,d3::a6z,d3::c8::c9::a0Z,d3::a8k,d3::a7C,d3::a8n,d3::a7m,[d3,c8,c9,b0,mN,b6,d0],d3::a8Z,d3::a7t,[d3,c8,c9,b0,tW,b6,d0],[d3,c8,c9,b0,hC,b6,d0],d3::c8::c9::b0::yV,[d3,c8,c9,b0,mR,b6,d0],[d3,c8,c9,b0,mS,b6,d0],[d3,c8,c9,b0,mU,b6,d0],d3::c8::c9::b0::q2::xZ,d3::c8::c9::b0::q2::xW,d3::a8N,d3::c8::c9::b0::h4::xZ,d3::c8::c9::b0::h4::yZ,d3::c8::c9::a31,[d3,c8,c9,b0,h4,b6,g3],[d3,c8,c9,b0,uE,b6,d0],d3::c8::c9::b0::y5::xX,d3::a7n,d3::a7P,d3::c8::c9::b0::z5::xX,d3::a87,d3::a8l,d3::c8::c9::a3B,d3::c8::c9::b0::f3::yZ,d3::c8::b0J,d3::c8::c9::T9,[d3,c8,c9,b0,uL,b6,d0],d3::a80,[d3,c8,c9,b0,i3,l5,d0],[d3,c8,c9,b0,b6,uT,d0],d3::c8::c9::a0g,[d3,c8,c9,b0,b6,uV,d0],d3::a9d,d3::a6Q,[d3,c8,c9,b0,b6,nG,d0],d3::b0C,[d3,c8,c9,b0,b6,0xffff5050fffff0f0,d0],[d3,c8,c9,b0,b6,uY,d0],d3::a7F,d3::a6G,[d3,c8,c9,b0,b6,f1,g3],[d3,c8,c9,b0,b6,0xffffeeeeffffcccc,d0],d3::b0L,d3::b0D,d3::b0E,d3::c8::c9::a0X,[d3,c8,c9,b0,b6,0xfffffafafffff0f0,d0],d3::a8o,d3::a8t,d3::a7G]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7p:LevelN true b3w 7 b5e:=levelStep_fast (nl:=1906) (nx:=b3K) (decHints b3A 7336 [0x10e060798df70e0,0x34b4b0ab01002b0e,0xb008cab110011773,0xe07bdcb1010331b1,0x310100301010e030,0x101003ab101069b0,0x100301210e0303b0,0x106db032b7c8df10,0x211e03ab106df110,0x1177606df13013f1,0x22044e0331e71177,0x3e04b0a04b04b04b,0x130133e01b04b01b,0x1100100101010102,0x32bbbb01013132e0,0x2b083df949df1e23,0x331df331df5c5c2b,0x3a96df331df596df,0x4b2a3df0a6df374f,0x96df625dfb96df4b,0x682dff96dfb14dfe,0x100102202233200,0x133011e01013134e,0x11e01013134e0102,0x313001011e021330,0x2118821222b0e12b,0xf19331177dcf4112,0x4df19a21df11c54d,0x2db291da6df9c1d5,0x13350e15706df112,0x13a11a72d3dfa112,0x716161561ba1b673,0xa6df770b660b0ba6,0xa671e6a6005df66e,0x1b11ba1088063376,0x16915225921b299,0x1b5b2e1b4b4b033,0x91b21ba20881b88b,0x30122156659221b2,0xb3d3df4e1b4b4b03,0xb0b70016bbb18b6,0xb06b003302caa6b7,0xbb18b6b7b8b8b6b8,0xbb446b76670016b,0xb8b8b6b8b06b0033,0xb70016bbb18b6b7,0x6b00330bb446b70b,0xb0b0b7b8b8b6b8b0,0xb782df6b000a0dfb,0xb0b70015bbb18b5,0xb05b003302b442b7,0xb5b0b0b7b8b8b6b8,0x3b0b0b7b5b5b005,0xbbb447bac7bbb044,0xdf283dfbb447b70,0x16b6b0b0b856df9c,0xb0c7ec6b16b447df,0xb336be17df446b76,0xc0c6b6b0c6b8d1e6,0x6bac6b6b8d3b6df0,0xbbeb0bbb77cbbb88,0xdf0e0b0e80800b0b,0xebbb889bf0c00822,0xbb9bf17df0ebbeb,0x3b6df7b7b0b0b880,0x6b78b8b6b9b00abf,0x3b9b6b776b80e76b,0xdf9b6b886b0b0b3b,0xb6b6b8b8b6b6bec0,0xb08beb8b0bbf6b87,0xb0b0b7bbb7bbb7b8,0x7bbb0bb7bbb7bb,0x8b07b6df8b08b08b,0xb9b7b8b08b08b08b,0xdfcb5b6dfcb9b0b0,0xb9b0cbdc0df0f06,0xdc0df009b0b00b9b,0x88cbf0dc0df6b6df,0x6b0e16b8b07bbb1,0x330bb446b70b0b7,0x88bb6b86b86bbb6b,0xf0e6b212dfbb9bbb,0x778b16b0b188f82d,0x3300b446b00b0b70,0x92df6b880b0b880,0xbb6b16b118df18b4,0xb6718df66b763f6b,0x3b06b0e36b0e0776,0xb8b8b0408b6b8b6b,0x6b92f18b4000b0b6,0xb6b70a0df6bbb6b1,0xb0e0776b0b808df0,0xb6b8b6b3b06b0e36,0x6b0b0b6b8b8b0408,0x6df1e6df6b7b8dbf,0x92df6b8b6b7b8d0e,0x3b6b6bcc7df0c6b3,0xf6b9b6b3b6b5e6df,0xb0e76b3b9b6b0e6d,0x4df6b2e0c6b3b3b6,0xf1e6b302df0e6bf6,0xb6b4b492df6b592d,0x47df5e6df947df16,0x88b7b992dfcf0df8,0x3f657df7b857df0,0xf6b074df8b6b7b4c,0xbc77df0a92df775d,0x6b037467df6b7b06,0xbe77df7b86b06b8b,0x8b6f8b46b8d77df9,0x997df4e6df886beb,0xaffb6df374df813b,0xb0b0b3b70be92df9,0xb70b8ebe8f0b3b13,0x8b6b0c87207df886,0xb40303079c7dfebf,0xb6b6b0406b14f048,0x6b06b0336b00e38,0xbac7df14f0e00b4e,0xf8eb2a2df43b1cb3,0x6df84d17df9bbc7d,0x3b79b70bfbf8b46c,0x6df92f8b0e4383df,0x47df1440cf0c0b95,0x78d6bd77df6b16b8,0xb776b6bdc7df0c6b,0x174df6b3b6b6bec6,0xc1e6b46b46b0c6b,0xcbcb4414f6b14f0c,0xb0e0c0b9b770c0b7,0xc0b4040483df2e0,0x6b000b0c1e0bcb0b,0x7df6bcb6b947df0e,0xb70c6b1e6df6be7,0xf0e6bdc7df0e6b0b,0xb0b0c6b274df6b72,0xb0b6b6b402df0b6,0x5a2df6b6a2df6b6b,0xb7b6b6b7b6b169df,0xdf9b0e6beb6b6b47,0x8b886b6b88b8bac0,0x6b3af6c6df0c0c8b,0xc6b6b46b46b0c0e,0x269df6b1cf6b6b0c,0x776b6b7ec0df6b6b,0xb6b6b3b8b8b776b4,0xb8b8b884df6b3b3,0xdf1e6b46b40e6b0b,0x31e8b0e6b4b6baa2,0x46d4df4481f46b44,0x48b8b0c40c47d4df,0x16df4401e4f8f1e,0x77b887b06b92f144,0x6b03300118b70b0b,0x440c6b474df6b92f,0xcbcb016df92f6b6b,0xb16bbb188ca2df6b,0x448b70b0b70888,0xf6b8844bb6b88033,0x887b16b0b144da2d,0xb0bcc7df0b0b70b,0x2e0b6b03300778b0,0xb0b6b6b0b44583df,0x7b07b07b0ea2df6,0xb0407b7b07b7b07b,0xbbc6df7b7b8b8b07,0x81df4b9c6df4b0e7,0x4ac6df404b444b7,0x4df7b443e7b196df,0x3df44781df044089,0x7b07b0044004404d,0x7b7b07b7b07b07b0,0xf7b7b8b8b07b07b0,0xffd13ffd0e7b2d6d,0x116dffd0d6dffd10,0x96df0fd1d6df10f0,0x7b7b0994df6e7b2,0xc61df10fc61df10f,0x10f10f0010f10f0,0x95dfb47df108b8b0,0xe070b0b77b887b18,0xf04d6df0e35d6df0,0x8b7d6df8beb2e6d,0xb216df6d6df7b8b0,0x9f5d6df00b0b7b7,0xf0406d6df41b2df0,0xcecbb7b1c0df9d6d,0xf76b6b1ecc47df1e,0x5d6df44ec7ecea7d,0x8d6bad6df580dfec,0xdfececfd6df6bec,0xa94df8d8ded6df58,0xbbb118800580df8d,0x6b6b0e8bb4bbb9bb,0xbdd6df7b7b88bb9b,0xb8bcb3b2dfed6dfb,0x8b3d6df0b8b776b8,0xcb9b491df8b7d6df,0xd6df3e09bec0df88,0x701e280804b2dff,0xe71e270e07080807,0x316dfcb3e6dfcb1,0x7701e71e206e2077,0xeb9b7b0082e07700,0xb07bbb00cb7e6df0,0xb09b0b07b09be,0x6df00a93df09e6df,0xb08b8b08b08b006e,0x8b08b08b08b08b8,0xbbbbe6dfbb7b7b8b,0x6dfcb9b0b0b9beb7,0xcb10f0416dfcb8e,0x7bbbeb7bbb0b0b7b,0xb9b07bbb0b94dfbb,0xf10f009b0b00b9b0,0x8005b2df010fae6d,0xb660eabfc6df0b86,0x9bde6df8669b86a,0x8b009b6069b69b1e,0x8b080608b0808b0,0x6df8ab7b0e08b08b,0xb66abab5df63f82f,0x516dfab1f6dfaba,0xdf63f8669b0ab10f,0xf80c94df863f8ee6,0xf009b6069b69b010,0x5bbf6df6e010f10,0x5b5b098003b7f6df,0xb1e05b005b003b60,0x3b0d6df8e6df7b07,0x9f94df7c5b3b5b2e,0xbe4dfae4df89897c,0x10f03b3b63b60e3b,0xdf10ffdfd10f010f,0xf7b07b8b10f01d6,0xb03b616df0e3b7b1,0x89891a4df20f0e03,0xf24df10f63b62e3b,0xf5b10f5b6b2df10f,0x6df10fec3b3bc53d,0x7b8b10f010fecae,0xf3dcf6df7b10f7b,0x6df3b10f3b396df1,0x89893d92a4df3d9a,0x5b63b63bd45df10f,0x3b7b3b5b5b0e05b0,0xbb887b3b7b883b7b,0xb7bbe6dfbb7bbb7b,0x8ae3b0e92d6df7bb,0xdf8fb8af6dffb83b,0x6df5e3b8fb8fb544,0x7b2df84fcf6dfbf,0xf7b957df7b0187df,0xa9f60f0707df970d,0x5b6df5d7df307df0,0xf144407df2c8c6df,0x787dfecec1ece47d,0x6b6df8decec6d7df,0xfec6b6b7ec0b7df7,0xdfec807dfec6dfa9,0xf6c6c6b446bec907,0xdf307df716df407d,0x469df00a9fa9f412,0x9b8bbb8beb7b1e8b,0xb0b0b00c9f8b6b8b,0xdf00440b0b004afb,0xdf9b1e8bcb2cf807,0xf8b6b8b0b8b777b6,0xf00441e0bb0b7b0d,0x8b41e8b4b3cf907d,0xdf4bb0e48b7c6df4,0x19f0440e00b48d4,0x8cc6df0b0b080044,0xdb1e80b8db881bdb,0x8b004808aadb80b8,0xa08b08b08b0808b0,0x81bdc6df0e08b080,0xb1bbb5dfdb8b07df,0xb04401baa1b9b0b0,0xf8aaa07dfdb80b89,0x400baa9b04803a4d,0x8b08b08b004a004,0xe0708b0a070708b,0xb1e7cb5df1bbb1b7,0x7df1e707701baa1,0x7707aa70770bbaac,0x4b4b7b0082e07a00,0x440400440440440,0x8b08b08b1e040440,0x8b08b08b08b8b08b,0x7dfbb7b7b8b08b0,0xb9b0b0b4beb7bbbe,0xb0b0b7b04404b444,0x404a4dfbb44eb7bb,0xdf4004400b449b04,0x5b4b9e0c6f04d07,0x400440440940044,0xba0e1b448a82e040,0x7dfa77fa8aa1baa1,0xd3dfae45dfa8aa01,0x8b004a2e00baa9b5,0xa08b08b08b0808b0,0x7df81b7b0e08b080,0xb0b1bdb5df77f821,0x89b04401baa1b9b0,0xdf8aa017df77f80b,0x4400baa9b04805a4,0x6df0b0b00b004a00,0xb9b0e0b1bcbcb9c,0xb0e0b8a4df3c8989,0xb4b8e04400baa5b1,0x44044098004405,0xe1b447b0a1e0a004,0xa89a9a90ea1b0ea0,0xaa0baa9bcbace4df,0xb0a00ba0b0b04a0,0xa1b1ba1b0b1b1b44,0xaa56dfa1baa7a0df,0xa0b105dfa89a9a9a,0xc4404a0aa44a0b0e,0x47b048b40ac6df4d,0x40e0401b444b4b7b,0xba0df49bcb489894,0xa4a0e4134df40b44,0xb40b048b40440044,0x444b441b4b44b4b7,0x4a4a40e0400b8989,0xa8ba044d07df42c4,0xa1b1b41b1b7ba7b0,0x45dfa89a9a9aa1ba,0xba40e0a0a0baa9bf,0xbbb7b88bb7bbb7b1,0x7dfbb887bbb7bbb7,0xe9bc6df7bbb7be0,0x1b4b2e1b9b1bcb1b,0x8617dffb89b89b4b,0x9b84b8fb644df81b,0x4bcb4b4b9bcb1b1b,0xb0a0042c6b1b4b1b,0x9a9a9a1b0ea1b447,0xbaa9bcbade4dfabb,0x600ba60b04a0aa0,0x1b1ba1b61b1b440b,0xb56df61b66c17df6,0x6205df6bb66969aa,0x4b4404606a641e6a,0xbeb6b7b6bb95df6b,0x44507df6b0c6b0c7,0xb1f95df6b17b7b6b,0x8b48070b0b77b087,0xb0e0bcb2df6b0330,0xe0b7b0b6b0b6b0b6,0xb6b17b0b6b0b6b2,0x6b440b70b8070871,0xb0b0bdb2df6b0330,0x16b0b6b1e0b6b0b6,0x70b407b880b10b6b,0xb800b0e30b0708b7,0xb1ebb806b0eb2df6,0x57df17b7b6b6bbb9,0x78b8bbb88bb01bb0,0xb0e3bb07b7b70b0b,0xb7bbb7b9bbb90f0b,0x8fb2dfe17dfbbebe,0xbbb6b86b86bbb6b8,0xb806b1bb6b1886bb,0xb70b0b78b1e4df86,0xb8080e36b07b08bb,0xdf0e6b612dfbb9bb,0x7b6b53f6b7b7b0c2,0xb6b607df6b0c7b6b,0x6b8116b153f807b7,0xb44027df70b0b710,0xeb227dfcbcb03306,0xb4b0e6b1c2df0e6b,0xeb7b6b14b400e6b4,0xb0b77b084df86b8,0x806b0e36b0108b17,0xb40e0b3b4b6bcb4b,0xb3b3b40b0b440b0,0xdf3b423f43b3b43b,0xb0e40b305df44527,0x108b08b04115e40,0x5dfbbbb4b004b8b1,0x4b444b9b0b0b4b5c,0x70b0b77b887b0440,0xe7df4b4b03301441,0xb447b7b6b06b04b3,0x17b1e4481df4b7b7,0x330148170b0b77b1,0x105e7df40f04b4b0,0x727df08003b0040f,0xbd0927df00b6df0,0x4e7df4b0db6df04b,0x1bd140f140f105d1,0xf0827df04b14b1bd,0x310bd0a27df0ea5d,0x3a3dfb27dfbd4b30,0x9a4df4b4b627dfbd,0x135e06d3df4b4bbd,0x8005d01010e035d0,0x10e01330700b07b0,0x6e7df00110011001,0xdf1001dc3b03b010,0x11f7df16c5df1ce7,0xb05d0e1014b1410d,0xb133170b0b77b887,0x1c14df1031340f04,0x3b003b8b1010e04b,0xb00426df3b0b3b0b,0x9f0bcb0b13b7b887,0x3bcb03300c44cb1f,0xb7b6b06b0ac2df0c,0xf3b0b0b7b7b0b0b7,0x4cb10b817117526d,0x4cfd27df03309b4,0xf3b1e0b3b3b6b06b,0x710b417b887b626d,0xe27df3b4b0330711,0x800881010e0cc2df,0x8100726dfcb0b0b8,0xe5df44cb70b0b718,0xdc2df137df03306,0x7b7b574dfeb6b06b,0x84b152f52f8152f1,0x7b7b70b0b711eb8,0xdf07d5df0e3437df,0x7b4b7beb637df8d5,0xdf337df925dfeb4b,0xbbbb5cf49f39f537,0x674dfcd6df6b06b0,0xdf52f52f5f7df3e8,0x71881596df52f826,0xf03307b11eb70b0b,0x7df4b4b4a3dfd37d,0x6cfc37dfa25df93,0xb013300103133e,0xe0110e00b5df0407,0xf7df1800183b03b1,0xb7133100926df116,0xca5df44237df70b0,0x806b6b2d2df10330,0xb3e7bbb9b1ebb6b0,0x4347df70b0b70118,0xbebbb9bbb0330bb4,0xb8b3d2df447dfbbe,0x59df8b18b04b8b08,0x8b04b08b069df8bf,0x2f92f6b192f16c8b,0xf0b747df77b887b9,0xe077995df0bec7d,0x3b02a5df0e3647df,0xf00b0b712df547df,0x6b6b59f069f647d,0xdfb74df169df6b04,0xb0df4b4b783df269,0x5df92f6b6b3b0df3,0x7b887ba26df92f7c,0xb03300118b70b0b7,0xe06d2df847dfcbc,0x7b8b8bcb8beb101,0xb26dfcb0b0b7b7b0,0xcb70b0b77b117b00,0xc47df0330895df44,0xb2e3b6b3b3b7d2df,0xf3b6b2e3bcb6bcb6,0x93df6b3b6b3bc26d,0xbcb6b9b6bcb3e3b4,0x2df6b3b773b6bcb6,0x369df14b01cb108d,0x6c6c6b4b4b6b0ecb,0xdf8cb7bcbcb018b1,0x70b0b7eb7bcb8ed7,0x90f0cb0e3cb06b6b,0x1010e09d2dfd47df,0xb8b4b8bcb8b469df,0x26dfcb0b0b0065f8,0xb70b0b77b887b00d,0xdfe47df03306b11c,0x6b7bc74df8b6bbd2,0xdf03f184df7b7bcb,0xd6b8b3b975df1093,0x93df77b6b0cb3b0f,0x293df7006b8b3b1,0x18b6b669df40f044,0xb393df9beb8556df,0xdf6b0e16b116b88c,0xb116b4b6b0c6bd74,0x6b8d11f26df110c6,0xc6b6b776b6b284df,0x6b44d47df7593df0,0xdf6b8b140f0e1331,0x75df79b0b0b7bec0,0xb0b7b70b984df7bc,0x4030330d75df13b0,0xf7be75df4bb4cac4,0x152f84ccd2dfad4d,0x79bc56dff1ff75df,0x6bec557df44085df,0x307df774df8d6bec,0x8d1597df16c6ce5f,0xd78ddb7df7449c9c,0x57df885df4c8d1c8,0x7df4c4c8d448d8dd,0xfeb0c4cac7d3df55,0x77ebbd7df8860f60,0xb7bebeb88d90dfeb,0x7dfd63dfc57df447,0x460feb4d7df7cfd5,0xa65df4eb884b4b88,0x6b03e4c04df4eb4,0x5df1697df188006b,0xb0b74337b9c9cca,0xb0a75df0e34c0e07,0x4c08d3dfe57df88e,0xf44691df4800e2df,0xb6b7b8d1e2dfbd4d,0x444b46b46b0e46b4,0xdf41e4df4bd4df4b,0xf3e40c440c0c4665,0xb0e49f0df0e43e2d,0xeb6b7b6b60f6b4b7,0xb4460f6b0c6b0c7b,0x7df4b7b4beb1e7b6,0x444b4b444b0c4bf5,0xeb447beb7beb7b4b,0xdf440cebeb4eb47b,0x9f0df440c440c9d3,0xf527df4482e2df44,0xb06b3b8b448d56d,0xf0403b00b070b9b0,0xf4030cd4df7b7e4d,0xdf7b7f4df040dc4d,0x5df040e56df1ee4,0x7b3e06b405df7bd,0xb0ce5df6b006b06b,0x67df0e08d7df00b6,0xb6b8bb06b03386b5,0xb4bcbcb117b1e186,0x133844df667df184,0xb080e08b569dfd6f,0x5df181883c6df8b8,0x70b8700480b800ec,0xdf767df03308487b,0xeb0df0f47df0fd0,0xb09b08003b00bb08,0x8aceb6df0c67df09,0xb0eb0df867df0ac8,0xdf9beb0df967df9,0x16dfeb0dfd67dfeb,0xc8ac89b89b01c80b,0x31c09b0a67df08a,0xf9be67df9bcc4df3,0xc001b97df4e0ad3d,0xb001c80038301c1,0x9b1c0e0eb33070,0x181887b081e01c1c,0x808489b8003d5df,0x67df088337b70b87,0x8b0cfd0df1c0383b,0x9b8b88b087808080,0x1e5df181880c8b,0x70b8700a12df80b8,0xdf0c0330848177df,0xdf0e86b080bb8ae2,0xb0e82e5df1810c5,0x748770b878757df,0x80e09cf577df033,0x53f18153f0e88b,0x70b8700b12df80b8,0x77df0330848777df,0xe86b080bb8ce2df9,0xb8784b884b1814b0,0xb04b4b0330148170,0xf1c97df188008b08,0x70e8487bcbcb6e5d,0xe3a77df0e070b0b,0xb0bf74df0e74df,0xde2df0ee2dfa77df,0x1c5df0e86b0806b8,0x8857df887e5df181,0xdf03300488b70b87,0xb86b7b8bfe2dfd77,0xf6b88c9f6b4860fe,0x86b6b7b06b060f60,0x87b8e5df1e97df18,0xd7df0d7f48bfc7df,0x8d7f1d7df85a3df0,0x70b0b7c25df567df,0x764df0e3287df088,0x487df6b387df90f0,0x6bc95df6b0f2df6b,0x7df6b0c0e7b6b7b,0x9e5df16b17b7b6b7,0xfeb0c6b048eb6b7b,0x70b0b76b6beb4d7d,0xb0e36b0808b187df,0x8b0802f2df6b807,0x12c5df88cb888b08,0xf80b89b00ae5df18,0xf90df8085af8957d,0x30848187df70b870,0x8b0c3f2df787df03,0xeb86b88b80b83b6b,0xe5df16b8bc9f0480,0xcac0df848687dff,0x70b8f56df53f6b8b,0x95df6b848887df0b,0x7df6b0c1e6b8d6bd,0xcde5df16b10e6b80,0x12df9d7df0c0c6be,0x7df6b70c6b76b6be,0x6b8af46b4487df38,0x484b16bc9f6b336b,0x6dfc87df88064df1,0x7df6b06b0874dfdd,0xf7b1eb188fb6dff8,0x14b41f1f17bf1ff1,0x84b4b86a3dfad7df,0x70b0b7d25df667df,0xf54df0e3d87df088,0x7df9ce87df164df0,0x974dfeb4f2df9c09,0x6dff1f3e7b6b06b0,0x4bebbd7df1417b03,0xf70b0b7e25dfeb4b,0xdf597df0330811f1,0x103134e0138116f2,0xf040700b00103130,0x7b3b03b00100054d,0x1300136df1007b11,0xf44b87df70b0b713,0xb88f2df10330f44d,0xf87df8eb40f04804,0x819f2df848497df4,0x48797df4b8066df1,0xc6beca74dfed6df8,0x8d18d1e1ed0df6be,0x4b4b7a3dfdd7df11,0xdf76b3df3c7df711,0xaf4097dfe87dfc87,0x1331a44df622df4a,0x853f0e86b86b140f,0x8877886b6af89b1e,0x848d97df79b3df0b,0x8bcbbf2df6b0330,0x8b4c6df0e8b7070e,0xb87bbb0b9b10b1bd,0x330744700440080,0xb01e0bab0dff97df,0xb4bcbcb7b0b0b00,0x70b77b0b7bcb10b1,0x3074873e4fa4dfeb,0xcb0ff2df0a7df03,0xb01b6df0987df0cb,0x3a7df08003b00700,0xc6df1c6df06a7df,0xb7eb5dfcb897dfcb,0xfcb0cb1a7df070b0,0xb0b7d16dfcb4a7d,0x7df0993df2a7df07,0xa4df812df5a7df35,0xf75c7df0b7070b0c,0xf6e0e0f303700be0,0x7b800770012b7d,0x3300770740373077,0x1e0b00b1e0770e07,0x87b70bcb7cb10b17,0xb73370707740080b,0xbcbe0f70373e0f00,0x8b8b00b08b09b1e8,0x9b885c6df8b0b707,0xdf8787889b10b1cb,0x300b449b1e09ba57,0x6b0103df7a7df03,0x79b13b7df17b7b6b,0x1e0b870b77b7b878,0xdf1b3df09b0e39b0,0xb00b0b203df8a7,0x889b10b19b0b880b,0x9b0b9b0b9b0e8787,0x3df9a7df03300b77,0xb9b0081e08b1e030,0xbeb3730014b7df0e,0x93df040070373709,0x8b0b0e00b0b0700b,0x1cb9b783b0b0b00b,0xb57df3737789b10b,0x703300b449b1e09b,0xb7070e08b8b403df,0x87b3b10b13b0b3b8,0x3300b449b1e080b,0xb00b0b503dfaa7df,0xb1813b0b7b0b0b00,0xb3b0b0b71710b7b3,0x300b44ba7df0b3b0,0x1e0b603dfca7df03,0x3b0b0b3b0b0b00b0,0x7b23f0b3b140b10b,0xb3b0b3b0b0b80b8,0xb0b4b4b03301771,0xb10b9b7b0b0b080,0xe0b7078b0b7bcb1,0x3300b440c6b0b9b,0xb008b08b0703df0c,0xb87b0c15b7df16c8,0xb0c7cc7df0c0b787,0xc0e00b0c8c7df0b0,0x3df0c03b00c0e30,0xb0401e0b803df09,0x10b1cb0b0bcb0c0b,0x80b87b0c0b0b0ccb,0xb0c0b0c0b0c0b0b,0xf0c03300778b0b6b,0x8b7070e08b8ba03d,0x9b10b19b0bcb9b7b,0x9beb70b77b0b7b,0x3300b449b000b9b,0x6b7070b03dfea7df,0x87b9b135f16c9b6b,0x39b01e0b078b787b,0x3dffa7df90f09b0e,0xbb2f0e8b7070e0c0,0x80b87b9b10b19b0,0x3300b779b000b9b0,0xb3b8be03df0b7df0,0x449b6b8be0f04406,0x6bfd6dfe95df6b0b,0x6b6b907df0e76b77,0x6b6b8ddf5df16b17,0xa7df776b0e7a84df,0x70b7e0f73376b44f,0x4dff57df0cbd0440,0x1f03df0b443b0b0e,0xc6bec10c0b883b3b,0x8d7171e12d0df6be,0x74b1e150f8d3c7df,0xbd1331d73df4450f,0xb87b0b3b3b0e0b1,0xb4435f493df0b0b8,0x87eb113df6b03300,0x86b06b088373df74,0x77bef5df11c7df18,0xf0880e0b70b78874,0x3df0273df0e37b7d,0xb0b213df8b7df47,0xb1cb0b7b0b0b00b0,0xb0b7477b0b7bcb10,0x7703f0b03f0b03f0,0x3413dfdb7df03308,0xf03c5dfcd7df6e07,0xfc57df0373012c7d,0xf040070373070b4d,0xb0e00b0b0700a63d,0xb170bcbcb70b0b00,0x4dfeb73730b7cb10,0x446b7df000b7001b,0x480613df703300b,0xdf848bb7df8ebe0f,0xcb7df0b78eb87713,0xf6bec6bec0c0c848,0x14c5dfdd7df7021d,0x78d77806df13c7df,0xd0e72b4dfd57df0e,0x337863df448b7df8,0x80e0b880b6b7e0f7,0xdf8cb18181886b0b,0x848fb7df80b88d06,0xb080913df6b0330,0x80c7df80b0e83b88,0xa13df3c7df033084,0x4000e40043e06b,0x8b08b4b0334011df,0x148b48b08b78b040,0x4df4848eb47b4b14,0x440e00b7470b42d,0x9b3b040e340b13df,0x414b4b47b6b0409b,0x448787470e47b4b1,0x4b03301e40b7870b,0xb00e8b0408b00e8b,0x844b14140e4b8848,0xb41e4df484847b48,0x13df0440e00b7470,0x8b1e07b040e340c,0x4401404b4b0081e,0xe040343074040343,0xb40e02b6df7d7df0,0x40e4b88d1f46b048,0x434347b48844b141,0xb747bd3df448d3,0x40e340d13df0440e,0x414b448b8b08b1e0,0xb48487b4457df4b1,0x13df0440e00b7470,0xb6b0403b040e340e,0x18147b4b1814b447,0x30f13df3e40b7478,0x14147b6b0806b403,0x40b7478088b47b4b,0x8b0e08b8b03301e,0xb1414b44b4b48b8b,0x44848eb47b0e47b4,0x3df0440e00b7470b,0x3133e08040e34002,0x1031307400480010,0x1e041165f3b041e0,0x4113130b7478487b,0x6b44ec4407df0330,0xdf4114141e1ef0df,0xf411fe4df448dda4,0x1411ef3df747cd3d,0xb44b0e46b46b1331,0xcb48f4df4848eb47,0x1e4b04df40b74747,0x4401404b4b6e0330,0x403430740080383,0x14b0e87b080bb80e,0x830b7871e0844b18,0xeb8d7df03300e43,0x414b44b4b47b6b04,0x448383430e47b4b1,0x3df0440e00b747eb,0xdf9d7df040e34012,0xb4ba1df6b44ec3b6,0xe48d4b1414b44b4,0x2e4d04df7470e41c,0x810e86b44bb6b433,0x40b7871e4df884b1,0x4b886b0800330448,0x33044840b7870e8,0x307037304800147e,0xb0b0400b42e07037,0x78487b4b14170b70,0x3304773731e04]) b3z b3I b3J rfl (by decide+kernel)
def b5f:=[[d3,c8,c9,b0,b6,e9,g3],[d3,c8,c9,b0,b6,0xffffffaaffffff00,d0],d3::a7H,d3::c8::a4Q,[d3,c8,c9,b0,l5,e9,d0],d3::a7T,a6L,d3::a8u,a7Y,d3::c8::l0::I6,d3::c8::a5J,d3::a81,d3::a9e,a9T,a65,d3::k6::a1w,lH::a6k,0xaaaaaaaa00000a0a::a6s,qT::a6i,s3::c8::0xeeeeeeeecccceeee::I1,s3::a6m,s3::c8::c9::0xfafafafaf0f0fafa::xT,s3::a6r,[s3,c8,c9,b0,0xffaaffaaff00ffaa,b6,d0],s3::a6q,s3::a6p,s3::a6i,s3::a6s,s3::a6k,0xaaaaaaaa000a000a::a6p,0xaaaaaaaa02020202::a6r,eL::a6q,eL::a6i,eL::a6k,r2::a6m,r2::c8::c9::mA::xT,[r2,c8,c9,b0,uA,b6,d0],r2::a6p,[r2,c8,c9,b0,b6,0xffffaaaaffff8888,d0],r2::a6s,r2::a6k,dR::a6q,dR::a6i,dR::a6k,w5::c8::0xeeeeeeeeeecceecc::I1,w5::a6m,w5::c8::c9::0xfafafafafaf0faf0::xT,w5::a6r,[w5,c8,c9,b0,b6,0xffffaaaaffffaa00,d0],w5::a6i,w5::a6s,w6::c8::0xeeeeeeeeeeeecccc::I1,w6::a6m,w6::c8::c9::0xfafafafafafaf0f0::xT,w6::a6r,[w6,c8,c9,b0,0xffaaffaaffaaff00,b6,d0],w6::a6q,w6::a6p,w6::a6i,w6::a6s,w6::a6k,qZ::a6i,lI::a6k,d2::0xc0c0f0f0c0c0c0c0::a1r,d2::rK::a1m,d2::a93,b2u,d2::l3::a1E,d2::eM::c8::g7::yF,d2::eM::a6p,d2::r4::a9h,d2::r4::a9i,d2::r4::a2v,d2::r4::a9j,d2::r4::a2P,d2::r4::a4Q,d2::c8::aQ::a1u,d2::c8::aQ::a1y,d2::c8::rN::I1,d2::c8::a2t,d2::c8::0xcccccfcf00000000::I1,d2::c8::a3M,d2::c8::0xccccfcfc00000000::I1,d2::c8::0xccccfffcccccfffc::I1,d2::c8::l4::a1u,d2::c8::l4::a5S,d2::c8::l4::a4D,d2::c8::l4::a1y,d2::c8::l4::S5,d2::c8::0xccccffffc0c0f0f0::I1,d2::c8::0xccccffffcc00ff00::I1,d2::c8::a78,d2::c8::a79,d2::c8::e7::a1W,d2::c8::a8a,d2::c8::a8b,d2::c8::a8c,d2::c8::a8d,d2::c8::a8e,d2::c8::0xccccffffccccfcfc::I1,d2::c8::0xccccffffccccffcc::I1,d2::c8::0xcccf0000cccf0000::I1,d2::c8::rO::I1,d2::c8::0xcccfcccf00000000::I1,d2::c8::rP::I1,d2::c8::0xccfc0000ccfc0000::I1,d2::c8::0xccfcccfc00000000::I1,d2::c8::bY::a1v,d2::c8::bY::a1I,d2::c8::0xccff0000cccc0000::I1,d2::c8::0xccffcccc00000000::I1,d2::c8::rQ::a1v,d2::c8::rQ::I1,d2::c8::q7::a4B,d2::c8::q7::a1u,d2::c8::q7::a1W,d2::c8::q7::a20,d2::c8::q7::c9::tD::xT,d2::c8::q7::a16,d2::c8::q7::a1v,d2::c8::q7::a1D,d2::c8::q7::a3d,[d2,c8,q7,c9,b0,b6,d0,0xffffffffccffcccc],d2::c8::q7::a3h,d2::c8::q7::a1I,d2::c8::q7::J6,d2::c8::0xccffccfcccffccfc::I1,d2::c8::cG::a1u,d2::c8::cG::a1D,d2::c8::cG::J6,d2::c8::0xcfcf000000000000::I1,d2::c8::eN::a1J,d2::a94,[d2,c8,k4,c9,b0,mX,b6,d0],d2::c8::k4::W7,d2::c8::k4::a1p,[d2,c8,k4,c9,b0,b6,d0,nL],d2::c8::k4::a2z,d2::c8::k4::a1I,d2::c8::k4::I6,d2::c8::k4::J1,d2::c8::0xcfcfc0c0cfcfc0c0::J1,d2::c8::fO::a1z,d2::c8::fO::I1,d2::c8::iR::a1v,d2::c8::iR::I1,d2::a95,d2::c8::i5::a2F,d2::c8::i5::a2N,d2::c8::i5::a59,d2::c8::i5::a1v,d2::c8::i5::a1p,d2::c8::i5::c9::Z2,[d2,c8,i5,c9,b0,b6,d0,vG],d2::c8::i5::a2z,d2::c8::i5::a1I,d2::c8::a4v,d2::c8::i5::J1,d2::a96,d2::c8::eO::a1p,d2::c8::a4p,d2::c8::gT::a1p,d2::c8::a5F,[d2,c8,dS,c9,b0,uD,b6,d0],[d2,c8,dS,c9,b0,b6,nH,d0],d2::c8::dS::a1p,d2::c8::n9::a2b,d2::c8::n9::a2x,d2::c8::n9::a6c,d2::c8::n9::a1v,d2::c8::n9::a2e,d2::c8::n9::a6e,d2::c8::n9::a1p,d2::c8::0xcfcfcfcfcf00cf00::I1,d2::c8::0xcfcfcfcfcfcccfcc::I1,d2::c8::rT::I1,d2::c8::cH::I1,d2::a97,d2::c8::0xf000f0f0f000f000::a1E,d2::c8::bK::a16,d2::c8::bK::a3d,d2::c8::0xf030f000f030f000::a2g,d2::c8::iW::a1R,d2::c8::iW::a2A,d2::c8::iW::S7,d2::c8::g7::a3A,d2::c8::g7::a16,d2::c8::g7::a1E,d2::c8::g7::a2g,d2::c8::g7::a4E,d2::c8::g7::a4O,d2::c8::g7::a3v,d2::c8::g7::a2O,d2::c8::g7::a1R,d2::c8::g7::a2P,d2::c8::g7::a2A,d2::c8::g7::a2h,[d2,c8,g7,c9,b0,cI,d0],d2::c8::g7::a2o,[d2,c8,g7,c9,b0,e9,d0,g3],d2::c8::g7::M5,d2::c8::g7::a2y,d2::c8::g7::Z7,d2::c8::g7::O0,d2::c8::g7::V0,d2::a8R,d2::c8::g7::a31,d2::c8::g7::N5,d2::c8::g7::a3B,d2::c8::g7::a3i,d2::c8::g7::a4P,d2::c8::g7::a35,d2::c8::g7::L7,d2::c8::g7::S8,d2::c8::g7::S7,d2::c8::g7::S9,d2::c8::u6::a1E,d2::c8::0xf0f00000f0ff0000::I1,d2::c8::sE::I1,d2::c8::p4::a3x,d2::c8::p4::a2x,d2::c8::p4::a1w,d2::c8::p4::a6d,d2::c8::p4::W7,d2::c8::p4::a2e,d2::c8::p4::a1o,d2::c8::p4::a1p,b1n,b2v,d2::c8::0xf0f0c0c0c0c0c0c0::a1R,d2::c8::y6::a2O,d2::c8::y6::a2h,d2::c8::y6::a53,d2::c8::y6::a2o,d2::c8::y6::a3i,d2::c8::y6::U9,d2::c8::dU::a1o,b2w,d2::c8::0xf0f0f000f000f000::a2A,d2::c8::w1::a2P,d2::c8::w1::a2h,d2::c8::w1::a6b,d2::c8::w1::a2o,d2::c8::w1::a2y,d2::c8::w1::S9,d2::c8::dV::a1p,b2x,d2::c8::sK::a2h,d2::c8::i9::a1E,d2::c8::i9::a2g,d2::c8::i9::a1R,d2::c8::i9::a2A,d2::c8::i9::a2h,d2::c8::i9::a2o,d2::c8::i9::a2y,d2::c8::i9::J5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7q:LevelN true b3w 7 b5f:=levelStep_fast (nl:=1906) (nx:=b3K) (decHints b3A 4977 [0xf6b44ec0c4683df7,0x141414b474b7f11d,0x8d4557df166df44b,0x1e74742e7505df44,0xb440e0b6b733774,0x86df44b1414140b4,0xb115df4848eb47be,0x40b0b04003304e40,0x2e40b8487b23f43b,0xb0e80b0800b80330,0x84096df84b181814,0xb4b0330448480b0e,0x44b0b40b404041e0,0x8b0e40b47471e44b,0xbcb4cb3b00447077,0xb4747414140e3b43,0xb0b6b0b711710e43,0xb6b2e0b6b0b6b0b6,0x7dfcb72f72f6b6b0,0xb0b0bcbfb5dfcb99,0xb026dfcbac7dfcbc,0xb0b0c496df6b6bc,0x12dfbc7df657df0c,0xf6b6b467dfea4df9,0xb0c0b0c0b0cb25d,0xdc7df6b9c7df0b6b,0x4e0b423df523df6b,0xb0b10b13b3b773b,0xb3b0b110b10b0b3b,0x808b08b04b4b770,0x808b08b08b08b08b,0xb0b9bbe5df88cb8,0x226dfcb5d7dfcb9b,0xf80b89b0cbf90df0,0xf90df8085af8fc7d,0x9b0b00b9b0b9b0,0xf90df6d7dff90df,0xb0b80b0bcb723df,0x878cb0e80c0b8080,0x880b80d7df707787,0x69df823df0c00d3f,0xc6dfbb9bbb8bbbb6,0x7df8ee5df1e80806,0xf8eb0b8808b1e81d,0xbbbb800923df9d7d,0x717878818183b0e8,0xf4b883b8ad7df711,0x8a23dfdd7df8cd7d,0xb8818184b0e8bbbb,0x4b84b9b881181884,0x8b08b08b08b080e,0xf8b08b08b08b08b,0xb4b2b5dfbbbb4bb,0x9b04404b444b9b0b,0xbb441e7dfbb0b0b,0xf4004400b449b044,0x7e7df0b0f042e7d,0xf04b6df0be7df04b,0x2c6df0400d00f7d,0xdf4bde7df4b5db0f,0x110d4b2f7df4b9a5,0xd05d114e7df04b4,0xe7df0d8a3df3f7df,0x440d01103b4df448,0xd14df015d10dd3df,0xe0b0c11b0f015d10,0xb3b0b0b0c0b00b00,0xb0b1170778b70b73,0xb7d33df0c000b3b3,0xb470b770b0400b40,0xdf266df44b141414,0x2e74740e7bb447f7,0x2e85b0805b803304,0xb7871e8485b1815b,0xe16b040033044840,0xcb4bb448f7df4142,0x10033040e10b747,0x18b6b8b6b8b6b0e1,0xb776b5bbb6b5b001,0xb442b7793df0b6b0,0x5b2b06b06c103302,0x2b2b1df7df187b6c,0xe32b02b2b72b0b74,0x5bbf7df185df02b0,0x6b2b2b4c5b0e2b5b,0x6b8b5b8b5b08b08b,0xf5df16b1885b8b,0xb0b7006cbb0b0b0,0xb6c6b03302b442b7,0xb15b2e16b06b0bbb,0xb7114bbb9bbb115,0xdf103302b442b70b,0xe70706b8b8b6b043,0xb5b9b10b1776b8b0,0x3302b442b00bb0b0,0x7172e10b00b06c70,0x42b70b11bb0b0b5b,0xb0b243df103302b4,0xb1cbbb770b00b00,0xbbf7df0e70b77cb1,0xf703302b442b0b7b,0xb12b2e16b040343d,0x10b747cb4bb445b2,0x5b0405bbb033040e,0x42b5b5b1415bbb88,0x3301e40b7470e2b,0x70b770b0400b40b7,0x366df44b141414b4,0xe72b72b0e7bb445b,0x770b0800b8033042,0xdb0e7877db181db8,0x8bb0330848db878,0x89b8118182e16b08,0x30848fb70b87114b,0x172e10b00b010b03,0xb445b70b1189897,0x94142e17b0400330,0x330110b747cb4898,0xb770b0400b40b70,0x66df44b141414b47,0x301e74740e789894,0x7b60f60f6b06b003,0xb0b744f1f1f1f18,0xa0df0e34c0bbbb7,0xa0df208df285df0,0xb543df0e4cbb44bb,0xb8b6b8b6b08b08b6,0x53f16b1886b8b6,0xb0b7007afbb0b0b,0x6b03306b44508df7,0x706b8b8b3b843df,0xb3b10b1776b8b0e7,0xb449b00bb0b0b9,0xb00b0ba43df7033,0x73b10b13b3b770b0,0xb7bb208df0e70b7,0xdf703300b44708df,0xb48b408b08b6bb43,0x8df40a0df4b14148,0x70b45e4df4bb4430,0xbbbb033044000b74,0x4b1414bbb886b040,0x1e40b7474bb0e4bb,0x70b0400b40b70330,0xf43b141413b470b7,0xe7bb440a0df666d,0x18080033042e7474,0xb1e120b27b7172e,0x808003300b4435f7,0xcb4112427b4142e1,0xb40b70330110b747,0x1414b470b7780800,0x72427b866df44b14,0x101003301e74742e,0x118b6b8b3b8b6b0e,0xb6773b6bbb6bcb00,0x306b44cb7693df66,0x7b60f60f6b06b003,0x6674463f1618df18,0xb03f03f0330bbbb7,0x8b08b6b4c4cbb44b,0x1886b8b886b8b6b0,0xdf7667001f5df16b,0xbbbb03306b44418,0xb11bb1bb2e16b06b,0x8df7667114bbb3b3,0xb08b6b0330bb4451,0x3f4b14148b48b408,0xe4df4bb44218df46,0x400332e067670b46,0xbb4463f4142e16b0,0x4003301167673b4,0x4bb4b1414bbb886b,0x3304467674bb0e,0xb1b8b6b8b6b0e101,0x6bbb6bcb2c100118,0x7893df0b6b0b776b,0x6b06b003306baa2c,0x1e18df187b60f60f,0xbbbb70b0b7aa77f,0xbaabb77fc18df033,0xb6b08b08b6b4c4cb,0xdc16b11e86b8b6b8,0x306baa2c70b0b700,0xb2e16b06b0bbbb03,0x111b1b9bbb11bb1b,0xbbaad18df70b0b7,0xe70706b8b8b6b033,0xb9b9b10b1776b8b0,0x300baa2c1e0bb0b0,0x5f7172e10b00b003,0xa35f70b11bb0b0b3,0xb770b00b003300ba,0xe70b77cb10b1cbb,0xaf18df0b7bbc18df,0xa2e16b0a003300ba,0xbaa7cbabbaa77fa1,0x1b886b0a00330110,0x7abb0eabb1b1a11b,0xba0b70330aa0baa,0x1a11ba70b770b0a0,0xbaa77f966dfa1b1a,0x330aa77a70ea7b,0xa028dfa1a2e16b0a,0x330110baa7cbabba,0xa76770b0600ba670,0xfa66df61b161611b,0xa671e6a6bb66128d,0x1b0b0f1b2c003306,0xd0e1b4b4b1b3a5df,0xbaa18c1be29df1b1,0xb801e1b1d1b01101,0xa1b24b4b88b1b081,0x21566591b0e21b92,0xfbfbab2e1b033012,0x1fd327df003b03b0,0xb5abab5002efb1fb,0xaafb3c01105c11f,0x3b0e0b1fb1f9c9c0,0x1df427df831df3b0,0x1f1b1fb1f831df83,0xdf828df000eb1f1b,0x1fb5abab500aa9a3,0x3b0e0abab01105c1,0xb1ab11eabbdcb3b0,0x384dfababfb8c1ea,0x2b0110511500aa00,0xe22b6c9c6c5b2b,0x9c9c2b9c2e2b222b,0xb928df02b2b05b2b,0x5db221560b89c5b5,0xd4b2b928df906df1,0xbfbfb66cc4daacc4,0xefd3c0b0b3b0b3b0,0x6efb1fb1fd527df0,0x11fb5c55fb566566,0xf25dffbaa66165df,0x5df66fb4de14df3c,0xc2f4b4b605dffbe0,0xb443b440bb2f4b2f,0xfb4b44b1414b41e4,0x461614144af4df44,0x6aa5151f14df4664,0x440b660b60b0b1b6,0x6df61b1ba1b61b1b,0x640e6a6ccaa1b4fa,0x1f98df12b161146a,0xf19c5df385df32b0,0x1b33e0db221a06d,0x609221e01b00399f,0x801b02c0e010a010,0xbfe8df1b004b4b80,0xaa1bab661bac5df1,0xa11661922904401b,0xb20320236e03301a,0x10a050601221e01,0xb3e284b80808080e,0x1baa1b9b1b4f8df1,0x1aa156651e20440,0xe01b00390934e033,0x80e010a050609221,0x44aadb1baa4b4b80,0x330122156659229,0xf0609df627dfab1b,0x9df827df29909a8d,0xf29dfa27df920d1,0x6df1639dfb27df50,0x1b1e0db2205692b0,0x8010033003231e0,0x290e140d11212118,0x8003301221566592,0x292e131311dcdc80,0x1b03301331506592,0xdf11d1919df0e1ab,0x1d1a19df12991da8,0xf01b19df01b99121,0x201b7a8df01de09d,0x5df117f1ec4df1b9,0x1b5d5df922121b5d,0xf5df161f1c27df92,0x16167896df629df6,0x49df561b6f5df75,0x6df1839df1bc5df,0x8080dc1db221b92c,0x290e1a0d11d1a0e1,0x8003301221566592,0x2290e1a8c1a0e180,0xb1b0330133156659,0xbab21216ccb8080a,0xb662b0e12b222b12,0x808803302b2b112,0xfab2b2b661e28cb8,0xb112b16611e2996d,0x200ab23234e03302,0x82e02b0a0106012,0x236dfab661e28cb8,0x2baa2b16611e200,0x6c88b2b082b80033,0xb92bab61916ccb2b,0x112b662b192b0e22,0x5df02b0e32b02b2b,0x92200ab03933e0bf,0xf0440e02b0a01060,0xf3aa6df57b9bd27d,0x809b99b33ab9f5d,0x2bab01ab1772b6c8,0x7077117662b19229,0x3ab33e072b02b0e3,0x7010106092200ab0,0x4bab0110e04bab00,0xb2b6600b2fcb8080,0x711716619229002,0x5215249df4bab033,0x8df05ab9ab59ab99,0x2525b5b55ab0ab1b,0x5349dfcb92ab5b92,0x5b55ab0110700530,0xa6df53bcbcb5b225,0xa6df3bcb03353ab2,0x6df53bcbab503ab2,0xe27df4f5df22ab5a,0xf8c335ba6df53bcb,0xb1b0b0b055dfa38d,0x36df2b0e5663b4b3,0x80554bab3e51b53,0x2295b5b1e645f9b8,0xb1b03305aa512219,0xdf15ab4c299ab791,0x3b3b70b7225b4656,0x51436df4b0e56677,0x577ab1e72b75ab11,0x11022002126e01e,0xa536df21002b0506,0x2b048df9d5df112,0x216c237df6c5b808,0x2b222b12b5e0df21,0xe32b02b2b566511,0x562bab8f5df5c02b,0x37df6c5b91b648df,0xe390e2b3e0df6c3,0xb95b548df2b332b9,0xcbc2b135df5b2b92,0x37df91bdb5b66df5,0x5df032b17ba08df4,0x8dfbc92b155df923,0x5df317a6df5c7bf0,0x45df9bd5df332bad,0x8df537dfe53df2b6,0xfbc155df9bc17ba1,0xc22f0f637dff0ff0,0xc1b55cc648df5ccc,0xdf1bdb1bdb1e955c,0x3df548dfe63df448,0x2b1b224b4b1b5bd4,0x5b1b2b995b1b11e9,0x20e91b0e284b281b,0xa96df25c25b295b2,0xdf23236e0948df3,0x2b0105060122005e,0x8080e04b20112e0,0xf549df1e28837df2,0x6651e2002b2b5e0d,0xdf54f03302b112b5,0x37dfd31df7c00d31,0x49df7c7c22d31df9,0xb96df54f5b5b54f6,0x1b7c158df33997c4,0x5c749dfa37df221b,0x27c1c001c30c96df,0x5169b60e9ba49df2,0x102b2b56cc9b7c22,0x36dfb49df4b22b01,0x2db165c5c66df5c6,0x6df8008dfb37df1b,0xc3848df3a6df5cd9,0xdf8b08df27c20335,0xfcc27c03948df3a6,0xf8018df22f7ce34d,0xd5df38a6df5ce96d,0x27c1d5df33b48df0,0xf96df8b18dfc37df,0x2d5df335cca6df5c,0xc228d37df20e827c,0xdfcc736dfcc22ccc,0xf1b227c9922550a6,0xdf2284b20e82058d,0x94b1b222b2b1bc49,0xf24b21be04df0e29,0x1df7c8080d21df57,0x1e2bd21dfe37dfd2,0x330011956651221,0x5b1b1b95d66dfcc6,0x7dff0fcccbcb8080,0x54df2121cc1f0f04,0x11cc221b12ecc2d6,0xabab033095599669,0xc5b5b435df2d1b1b,0x6cce66dfcc024dfc,0x147df2880801b291,0x330955996695e28,0x7b02458df1b2ab2,0x66df1192b007b050,0xf7b5df0601b5dfaf,0xf2b2b1a131f1d49d,0x67ab9b128ce6dfb7,0x6d0f9b8107df5161,0x8f07df4b20440e05,0x38df1b456df1e9f2,0x9f8b17df22b1a1af,0xf2ba048df456dfe,0xff49df904dfd0f22,0xda5dfa076df1836d,0x80806b5df66258df,0x232311f2fd0fcbcb,0x2baa2b90691220e1,0x28808011abab0330,0x2baa2b96695e211,0x71df3d8080ab2033,0x3e123230e1a71dfa,0x33090a9566512212,0x82e11b1b3d758df0,0xdf0e212211288080,0x3e20e1936df11059,0x3df203309aa95665,0xf008080e0211b2aa,0xf20f006c1df247d,0x36df24f24f259df2,0xb332b5665922900b,0x157df0e627603302,0x57df9e58df072370,0x20f85df37bff7df2,0x624df35df9395df3,0x485df965dffc4df6,0x5df402b004b3e09b,0x68df706976670027,0x74d8df357df925b8,0x35df290709cc8df0,0x29a68df7669762b5,0x84df119929b1694d,0xdf293d4df8c07df7,0x5df319010310a365,0x92070370485df186,0xdfcc4d929b369db,0xdfaa1e9c0e1df6e,0x6e0df768df009c6e,0xf9c557dffb9c9c22,0xb6b2bdb255dfa85d,0x98df16c4c6c5b2b0,0x30e2b766742b2b1d,0xe2b5b5b968df4c3,0xf84c20e82bcc4c5b,0x5b2330e22b2b7d8d,0xd8df8757df282992,0xb925b0e26622b2bf,0xdf22b2b1b84b2825,0xdf25b925b0e2e54,0xfde6df60ff21dfaa,0x57dff21df60fee6d,0xe80f4e8dff21dfb,0x24dfaa0df1e280f4,0xf60fdb175df99aa1,0x20edb3c4d1dfc57d,0x2dbaa0edb99dbdb2,0x8dfff3dfdbcc40e,0x57df2db234dfdb82,0xc2dbb85df8c18dfd,0x1b44aa017dfa2ca2,0x3dfaed3dfa2e2a0e,0xb4b0e45b99a4227f,0xaa995b45b45b4225,0x2b222b4b8420e822,0x1b842824925b2002,0x25b375df22d1e21b,0x9c68df762976242a,0xf184c288080484df,0x2296691e22b1e98d,0xc288080225b20330,0x1e29c2b2b131f184,0x68df220330225665,0xf8fe6df9c211e2bd,0x5569b2b276657680,0xbeb1df2b278df566,0x329c4e02e2f2b562,0x78df20020332b232,0x2b2e2a8117df0e00,0xb276df31f9c765df,0xf184c002080802b9,0x651e29c2b2b1f98d,0x2b89f2203302256,0xf601df601df3b3b0,0xdfe57df00601dfe2,0x8dfda5df0a8df601,0xc31fc28df9ce2f27,0x2b229b9b55376df9,0x94200224dfe2f2b,0x9a9b476df9401231,0x5df9565df7b028df,0xdfdb2fb144dfdbb5,0xa7ca1b44a2caa004,0xfa4aa114dfa465df,0x31df80809c2c36d,0x2031df267df031df,0x1f9c31f31f2b231f,0x56659229c36df9c3,0x3dfd78df03302112,0xc4d94072370662fd,0xfea6dffb7b128dfc,0xb5bfbe55df9265d,0xdf62d22661b1b446,0xdfd28df646a66f55,0x1df808025e2f576,0xdf501dfe2f501df5,0xf12a8df1501df367,0x2552266262296b5d,0x76df324dfe2f0330,0x604d9b06070e626,0x40fc4df429684df,0x604d9b060926f4df,0x61f05dfa29315df0,0x5df20020e01015df,0x29220a0bd8df204d,50]) b3z b3I b3J rfl (by decide+kernel)
def b5g:=[d2::c8::i9::L1,d2::c8::i9::a3w,d2::c8::i9::a36,d2::c8::i9::S7,d2::c8::cN::I8,d2::c8::cN::I4,d2::c8::cN::I5,d2::c8::lV::I4,d2::c8::sL::I5,d2::c8::c9::dW::I8,d2::c8::c9::dW::I4,d2::c8::c9::dW::I5,d2::c8::c9::sM::I4,d2::c8::c9::lW::I5,d2::c8::c9::fP::I5,d2::c8::a5G,d2::c8::c9::cA::I5,d2::c8::c9::iX::I4,d2::c8::c9::iX::xT,d2::c8::c9::fQ::I4,d2::c8::c9::j9::Q0,d2::c8::c9::j9::N9,d2::c8::c9::j9::I8,d2::c8::c9::j9::a1g,d2::c8::c9::j9::A2,d2::c8::c9::j9::I4,d2::c8::c9::j9::I5,b1C,d2::c8::a5y,d2::c8::c9::j9::zW,d2::c8::a5z,d2::c8::c9::lX::xT,b22,d2::c8::c9::k7::K0,d2::c8::c9::k7::I8,d2::c8::c9::k7::J0,d2::c8::c9::k7::I4,d2::c8::c9::k7::I5,d2::c8::c9::0xf0ff0000f0f00000::xT,d2::c8::c9::0xf0fff0f000000000::xT,d2::c8::c9::jB::xT,d2::c8::c9::u7::M6,d2::c8::c9::u7::I4,d2::c8::c9::u7::R0,d2::c8::c9::u7::K4,d2::c8::c9::u7::J7,d2::c8::c9::jC::I4,d2::c8::c9::jD::I4,d2::c8::c9::0xf3f30000f0f00000::xT,d2::c8::c9::0xf3f3f0f000000000::xT,d2::c8::c9::0xf3f3f0f033330000::xT,d2::a98,d2::c8::c9::0xfcfc000000000000::xT,d2::c8::c9::sX::xT,d2::c8::c9::k1::h0::zX,d2::c8::c9::k1::I5,[d2,c8,c9,k1,b0,b6,d0,vI],d2::c8::c9::k1::N6,d2::c8::c9::k1::J7,d2::c8::c9::a0A,d2::a99,d2::b0a,d2::a5P,d2::c8::c9::0xfcfccccc00000000::xT,d2::c8::c9::0xfcfccccccccccccc::J0,d2::c8::c9::o7::J0,d2::c8::c9::o7::I5,[d2,c8,c9,o7,b0,b6,d0,0xfffffffffcfccccc],d2::c8::c9::o7::N6,d2::c8::c9::o7::J7,b2y,d2::c8::c9::eR::I5,d2::c8::a5H,d2::c8::c9::sY::I5,d2::c8::c9::dF::a1l,d2::c8::c9::dF::I5,d2::c8::c9::0xfcfcfcfc0000fcfc::xT,d2::c8::c9::aF::J0,[d2,c8,c9,aF,b0,b6,vE,d0],d2::c8::c9::aF::I5,d2::c8::c9::0xfcfcfcfcfc00fc00::xT,d2::c8::c9::0xfcfcfcfcfcfc0000::xT,d2::c8::c9::h0::gZ::xT,d2::c8::c9::h0::S4,d2::c8::c9::h0::M6,d2::c8::c9::h0::K0,d2::c8::c9::h0::b0::I0,[d2,c8,c9,h0,b0,0xffff000003030000,b6,d0],[d2,c8,c9,h0,b0,uP,b6,d0],[d2,c8,c9,h0,b0,b6,0xffff0000fffffcfc,d0],d2::c8::c9::h0::X4,[d2,c8,c9,h0,b0,b6,uU,d0],d2::c8::c9::h0::a1l,d2::c8::c9::h0::P4,d2::c8::c9::h0::O7,d2::c8::c9::h0::yT,d2::c8::c9::fS::xT,b2z,d2::c8::c9::gZ::I4,d2::c8::c9::gZ::xV,d2::c8::c9::0xff00cc00ffffcccc::I4,d2::c8::c9::b0::jL::xW,d2::c8::c9::b0::p9::xW,d2::c8::c9::b0::p9::yD,d2::c8::c9::b0::0xff00ff00ffffffcc::xW,d2::c8::c9::b0::0xff00ff00fffffff0::yD,d2::c8::c9::a0P,d2::c8::a5T,d2::c8::c9::b0::jM::xW,d2::c8::c9::b0::jN::xW,[d2,c8,c9,b0,jN,b6,d0],d2::c8::c9::b0::eS::xW,b1W,[d2,c8,c9,b0,tH,b6,d0],d2::c8::c9::b0::x9::xZ,d2::c8::c9::b0::x9::xW,d2::c8::c9::b0::x9::yJ,d2::c8::c9::b0::x9::yG,d2::c8::c9::b0::0xff00fff0fff0fff0::xZ,[d2,c8,c9,b0,0xff00fffcff00fffc,b6,d0],d2::c8::c9::b0::j3::C3,[d2,c8,c9,b0,j3,jX,b6,d0],[d2,c8,c9,b0,j3,i3,b6],d2::c8::c9::b0::j3::xW,d2::c8::c9::b0::j3::yD,d2::c8::a5A,[d2,c8,c9,b0,j3,b6,bD],d2::c8::a5B,[d2,c8,c9,b0,tJ,b6,d0],d2::c8::c9::b0::j8::xZ,d2::c8::c9::b0::j8::xW,d2::c8::c9::b0::j8::yD,d2::c8::a4w,d2::c8::a5U,[d2,c8,c9,b0,tK,b6,d0],[d2,c8,c9,b0,0xff030000ff030000,b6,d0],[d2,c8,c9,b0,tL,b6,d0],[d2,c8,c9,b0,tM,b6,d0],[d2,c8,c9,b0,tN,b6,d0],[d2,c8,c9,b0,0xff0f000000000000,b6,d0],[d2,c8,c9,b0,0xff0f0000ff000000,b6,d0],[d2,c8,c9,b0,aS,mW,b6,d0],d2::c8::c9::b0::aS::xW,d2::c8::c9::b0::aS::yJ,[d2,c8,c9,b0,aS,b6,d0,0xffffffffff0f0000],d2::c8::c9::b0::aS::yG,d2::c8::c9::b0::tP::xW,[d2,c8,c9,b0,tP,b6,d0],[d2,c8,c9,b0,tQ,b6,d0],d2::c8::c9::b0::tR::xZ,[d2,c8,c9,b0,tR,b6,d0],d2::c8::c9::b0::t8::xZ,d2::c8::c9::b0::t8::xW,d2::c8::c9::b0::t8::E9,d2::c8::c9::b0::t8::yJ,d2::c8::c9::b0::t8::yG,[d2,c8,c9,b0,mJ,b6,d0],d2::c8::c9::b0::tS::xW,[d2,c8,c9,b0,tS,b6,d0],d2::c8::c9::b0::y7::B9,d2::c8::c9::b0::y7::xW,[d2,c8,c9,b0,y7,b6,nJ,d0],d2::c8::c9::Z3,[d2,c8,c9,b0,mK,b6,d0],d2::c8::c9::b0::u8::xZ,d2::c8::c9::b0::u8::yU,d2::c8::c9::b0::u8::xW,[d2,c8,c9,b0,tT,b6,d0],[d2,c8,c9,b0,0xff0fff0fff0f0000,b6,d0],d2::c8::c9::Z9,[d2,c8,c9,b0,mM,b6,d0],[d2,c8,c9,b0,tV,b6,d0],[d2,c8,c9,b0,0xff30ff3000000000,b6,d0],d2::c8::c9::b0::bQ::xZ,d2::c8::c9::b0::bQ::yG,[d2,c8,c9,b0,0xff330000ff000000,b6,d0],[d2,c8,c9,b0,0xff33ff0000000000,b6,d0],[d2,c8,c9,b0,0xff33ff00ff00ff00,b6,d0],[d2,c8,c9,b0,0xff33ff30ff33ff30,b6,d0],[d2,c8,c9,b0,0xffcc0000ffff0000,b6,d0],[d2,c8,c9,b0,0xffccccccffffcccc,b6,d0],[d2,c8,c9,b0,mV,b6,d0],d2::c8::c9::b0::h4::I0,[d2,c8,c9,b0,h4,kA,b6,d0],[d2,c8,c9,b0,h4,uO,b6,d0],[d2,c8,c9,b0,h4,b6,kB,d0],d2::c8::c9::b0::h4::C8,d2::c8::c9::b0::h4::yU,d2::c8::c9::b0::h4::B3,d2::c8::c9::b0::h4::A8,d2::c8::c9::b0::h4::C5,[d2,c8,c9,b0,0xffccffccfffcfffc,b6,d0],[d2,c8,c9,b0,uC,b6,d0],[d2,c8,c9,b0,0xffccfffcffccfffc,b6,d0],b2b,d2::b0b,d2::c8::a4D,d2::c8::a3e,[d2,c8,c9,b0,mW,b6,d0],[d2,c8,c9,b0,mX,b6,d0],d2::c8::a59,d2::a8Q,[d2,c8,c9,b0,uD,b6,d0],d2::c8::a6c,[d2,c8,c9,b0,0xfff0000000000000,b6,d0],[d2,c8,c9,b0,uF,b6,d0],d2::c8::c9::b0::y5::xW,d2::c8::c9::b0::y5::yJ,[d2,c8,c9,b0,y5,b6,d0,vJ],d2::c8::c9::b0::y5::yG,d2::b0c,d2::b0d,d2::c8::c9::b0::hE::xW,d2::c8::a5C,[d2,c8,c9,b0,0xfff0ff0000000000,b6,d0],d2::c8::c9::b0::0xfff0ff00ff00ff00::xZ,d2::c8::c9::b0::aI::xZ,d2::c8::c9::b0::aI::xW,d2::c8::c9::b0::aI::yJ,d2::c8::c9::b0::aI::yG,d2::c8::a6d,d2::c8::c9::b0::0xfff0ffc0fff0ffc0::xW,d2::c8::c9::b0::z5::xW,[d2,c8,c9,b0,z5,b6,nK,d0],[d2,c8,c9,b0,uH,b6,d0],d2::c8::c9::a0J,d2::c8::c9::b0::y8::xZ,d2::c8::c9::b0::y8::xW,[d2,c8,c9,b0,uI,b6,d0],d2::c8::c9::b0::f3::I0,[d2,c8,c9,b0,f3,0xffff0000000f0000,b6,d0],[d2,c8,c9,b0,f3,fV,b6,d0],[d2,c8,c9,b0,f3,b6,0xffff0000fffffff0,d0],[d2,c8,c9,b0,f3,b6,uQ,d0],d2::c8::c9::b0::f3::C4,d2::c8::c9::b0::f3::A3,d2::c8::c9::b0::f3::yX,[d2,c8,c9,b0,f3,b6,nK,d0],[d2,c8,c9,b0,jW,b6,d0],d2::c8::c9::a1g,[d2,c8,c9,b0,jZ,b6,d0],[d2,c8,c9,b0,uM,b6,d0],[d2,c8,c9,b0,0xfffcff00fffcff00,b6,d0],[d2,c8,c9,b0,0xfffcffccfffcffcc,b6,d0],[d2,c8,c9,b0,0xfffcfffc00000000,b6,d0],d2::c8::a5D,[d2,c8,c9,b0,0xfffcfffcff00ff00,b6,d0],[d2,c8,c9,b0,0xfffcfffcffccffcc,b6,d0],d2::c8::c9::b0::cQ::xZ,d2::c8::c9::b0::cQ::yG,[d2,c8,c9,b0,i3,p3,d0],[d2,c8,c9,b0,i3,eW,d0],[d2,c8,c9,b0,i3,bN,d0],[d2,c8,c9,b0,kA,e9,d0],[d2,c8,c9,b0,fV,i7,d0],[d2,c8,c9,b0,b6,uQ,d0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7r:LevelN true b3w 7 b5g:=levelStep_fast (nl:=1906) (nx:=b3K) (decHints b3A 4433 [0xb99fd667df00fd5b,0x5b5b3c11b15b15bf,0xc5b335b1e25b1b1b,0xb776df1424b925b9,0xb204b0020e02fb91,0x7b3c32230e202b05,0x73c7172e17bfb1df,0xbaa5b71b113c93c9,0x1a2e17baa2c13315,0x70e3dfa7c9a97caa,0x2c71330e1104dfaa,0xa11ba71b777baa2c,0x2d9a9976dfa1b1a1,0x2ca337aa77a70ea7,0xa7c9a9a1a2e17baa,0xe1204dfaa71e3df,0x770b660b0ba67133,0x6df61b161611ba76,0x6a671e6a62d669a7,0x2925b25b26256337,0x625b89f25bc76df1,0x1292c78df2978df2,0xfa89f2f78dfd76df,0x76dfe28df262188d,0xf4e0200af02d030e,0x3e20388df014a8d,0xdff28df2290a0906,0xc0307c1262962f76,0xf042f23e02087f07,0x2901050603e20142,0x7df2129a20888df2,0x309b69b21c10e086,0x967df9b0424df9b0,0x500a67df01c5060,0x20020098df1e021c,0x198df033023232,0xc01c0307cd67df2b,0x30086df42fe67df1,0x3e0201c0524df1c0,0xc017a8df0e0b67df,0xc22933050603e201,0x408df1c0e02b001,0x2200d36df42f111c,0xf0e1c9c4df33abab,0x2b2b534df1c434d,0xa8df1c0318df1c2e,0x5226a6df1c0d5df8,0x571df2b2b009b9b5,0x2f21c1c8080571df,0x31c1ce36df42f024,0xc233293395665232,0xb31dfb31df624df1,0x1c1cb31df85f8080,0xdf1c1d5df1ba8df1,0x6285f85f2323696,0xfbc1c1c233293392,0xf1c271df8080271d,0xf1da8df11c1cf67d,0x231c3796df1c2d5d,0x1c1caabc8d8dfa23,0x2b2b233223325665,0x252627672bcdd8df,0x1f212fb023204226,0x80262dba2186dfb,0xe22b1ea8df1770e8,0x330229669272272,0x10b8df05b25e077,0x709090600e25b1e2,0xdf277df808005b22,0x1b8df15bed8df2c1,0x5b23235b498df5b1,0xdf2332509596601e,0xb5b17027205b2377,0xb8bb477df2925525,0xdf18bb2325b35b25,0xf734df9b2325b3e5,0x5b35b725b8bb577d,0x25a52a78df5b1232,0xf4e5df13b3e6df29,0x80304df72a2398d,0x225665213e23e18,0xb1e201405b26e033,0x1b22109050600e25,0x1a01b1b4b4b80800,0x6650e1b23231b31b,0xdfd8080233210915,0xfbfb9191fda87dff,0x52252662abab2629,0x20920200197e0330,0x806c5b1e02b05060,0x1916cb87df2b6c80,0x5b22b922b292bfb0,0xe32b02b2b56652b,0x22a2c87df2b9c02b,0x7df9b1b25286dffb,0x2b25b5b18d08dfd8,0x5b18518df29c2b03,0xfe87df264df332b2,0x464df25b1b18d18d,0x97df9c0e131df2b,0xe8df1b3e9c880e9c,0x29c220e9cba3df2,0xfdfb2b2b9c364df0,0x1fbfbfd197df8080,0x2fb290efb9091fb,0x5dffb1b1bfb3c21b,0x9c02202332566573,0x97df80808080209c,0x9c31f2b2b131f182,0xb03302256655e22b,0x2b9c02b9bc98df2,0x8080801e2028080,0x2b1e280e0397df08,0x9b9c31f9b2b9c31f,0xb98df2b9e209c9c0,0x9b9c002b9c09b2b,0x6029200fb03936e,0x211094b1e02b0105,0xdffbf36df211094b,0x8df9b16fb591b386,0xc03fbd2f921f7be0,0xdf97b618dff34df3,0x97dfc54df33fb745,0x9da6dffb7be18df5,0xd54df33fb9c555df,0xdf8080a31dfa31df,0x2b2b5b5ba31df697,0x566529292b9c2b9c,0xdf0330219c12231f,0x486dffb62e3df0a8,0x3c8080cbfb21b1b5,0x1fbfbfd797df0efd,0x62fb292efb9191fb,0x5dffb1b1babab21b,0x3c03302552266283,0xb91b586dffb724df,0x686df12b0021216f,0x8080fdfb954df060,0x665232313135b0e1,0x94b0023322b2205,0xdf2bafb54f15b244,0x4df66fb786df1046,0xe1fd3c8080cbfb85,0xbab23230e1313fb0,0x123322baa2b2062a,0x13131e18080fdfb1,0xb1bfb3c12323130e,0x2233220a25665111,0xab1722df2b2fb279,0x97df2627766792ab,0xb072fb20935df298,0x92263df262fb29a,0x5b12422b9242b242,0xf298bb202fbafb92,0x2420922a2fba898d,0x20922321afb21240,0xb0bcbcb262fb9224,0xb115b15b2e16b0b6,0x42b7667114b4baba,0x97df3e02013312b4,0x3e2042f0342f300a,0x5a8df222b3305060,0xfb97df8080e02b00,0x6df42f001d1dae1d,0x332b566523230024,0x824df8a8df23322b,0x42b474b770b74ab1,0xd1e75500f47664,0x56767ab46a676744,0x7674622767676567,0x5df9b4e022767056,0xdf292001eb8df08c,0xa0064423239b368,0x161ab280b8062e05,0xa60e2468df3e2ab,0xa1f4df903306a650,0x5146a255a6a6dbab,0x18c4e0d5f05030,0x501006440363292,0x8060e0613551a6a0,0x98c6ab161ab6bd0b,0x330611500a600262,0x13c04b4bdb3c4e0,0x630db7b4dfdb2920,0x50a1e064400390,0x6dba2f4df9046046,0x3db6db47b0b6a255,0x55df97b0b0a7df63,0x60042046632dba66,0xb16161ba5f0e0b80,0x6225a0e626290ea,0x714b70e01a7df033,0xdf0e0790202a7df0,0x2b2b0e0605b05b8,0x44a7df7003300323,0x72205a7df7050305,0xf8c1170608df7070,0x7477545df700346d,0x2b7ab33834df7667,0x4a6df770c08df707,0x8072b75b66740099,0xe8c018c1770c0c80,0x6363732929446df0,0x80033053350e744,0xdf11c8df1770c0c8,0x22574626226294f5,0x355a003307603305,0x1177ab76225ba661,0x4477ab7ab546dfab,0x70b0b806077330e7,0xa0e626290eab1617,0xb0b806003306335,0x5a0e62629ab16177,0x16c9b80800330622,0x1e6252529292b17c,0xab680b8060680330,0x2b69b62b5e2ab161,0x200120f5e0330656,0xf002b0a006232329,0xab680b8061e08b8d,0x6a62b005e2ab161,0x2920012c8df5e033,0x808002b002b02520,0x9292b13c8df16c9b,0x2b2b03301e625252,0xf3934df9b7b9bab1,0xf2b3b3df332b2b3d,0x32b9b97b9b9bd53d,0x32b9b97b9b8a7df0,0x9bf0f9b808065bbc,0x9b9b5b5b2b17c17c,0x6119abab25252929,0x920014c8df5e0330,0xdf002b0500623232,0xb8061e0561e0ab8,0x62b5e2ab161ab68,0x76062b03306562b0,0xb9b6569b569bab0,0x39b39b69b924df28,0x39bab369bab80b03,0x69b22d80b9a7df63,0x6060b6339b3ab8df,0xb161ab63c1df0b80,0xf62b6626292d60ea,0x69b0330056969a0d,0x1ab280b80606569b,0xf033065695e2ab16,0x3df7007b0f2f7e6d,0xa09b93b8e6df198,0x97b02c9e6dfc93df,0xf6e6dfec0702b007,0x8df77ed1dfecae6d,0x3d9f5df5c8df3d5e,0x2b2b66799798b4df,0x89b8088b9b0e075b,0xd0f0120f120f9b77,0xb20f292979b646df,0xbaa2b779b2323739,0x606c0f43df703302,0x7280f80b80f6df04,0xf3b1f6df6567a9b6,0x68068b606a69b280,0xdf3e2ab161ab2778,0x3306a62b0e2568,0x3d9b7789b8088b9b,0x29279779b16c8df1,0x3060a923239b3d27,0x277868068b606703,0xf2e261e26ab161ab,0x3306a69670e2668d,0x1df0b868068b61e0,0x62980f60eab1617c,0x39066332b0606002,0xc16cba7df8080036,0x302e656529292b13,0x3632120013c5e03,0xf046065002b0a006,0x65755df97b0bca7d,0x29293e18080633db,0x145e033011660565,0x105006036329200,0xab64b0b8061e01b0,0x62b002629ab161,0xb806060b03301561,0x1262126161b664b0,0x1a6164b61b66212,0x71716c50f8080033,0xb155b2b29292b50f,0x30e062b2b612b512,0xb775b5b778081e03,0x774b7151529292b2,0xb660b03300112b,0x50f665b1169e1806,0xb1e164b62b112629,0xb56563df03300562,0x1b65655642b65654,0xb05603b0b6565a5b,0x6565adb1df1b13b0,0x5655616225056056,0x611202962e180606,0xe1806002206a62b7,0x562b7611262962,0xe61ba5f0b8060033,0x2251b0e626296ab0,0xc3001b7df4e03306,0xfb8df292008c038,0xe05330064b4b0363,0xb7df80808ce1f2b0,0x8c8ccc5df8cbd2,0x8c3292900846df8c,0x5335abab0e4b6363,0x363bd0b8061e0330,0x1b60026298c60eab,0xb80600330633500,0x1b0e626296ab66bd,0xb7df808003306335,0x656529291e2bf0f3,0x60b03306119abab,0x16161ab6f0f0b806,0x662629cc6abab6ab,0x60033065696cc62b,0x6626296abf0f0b80,0x8b007df003306569,0xf2f4b7df8f2f808,0x3292900a46dfd0f0,0xababa83df6363d0f,0xf5c8df03302baa2b,0xb868068b60e0053d,0x980f60eab363f2f0,0x3306a62b1e0262,0x6abf2f0b868068b6,0xe03306a62b662629,0x2b005602920013c5,0x3c16c6b7df8080e0,0x301e6056529292b1,0x34dfdb8708dfab03,0x673df332b573df3b,0x2b25b8918df7b7df,0x25b8f18df8b7df03,0xdf9b7df8080773df,0x652029db13c17d1,0xf008080022023326,0x2b2b1fc8df18ab7d,0x330220e65653e2ab,0x7df80802b46df0e0,0xc2b23c2db3c12fcb,0xab65652929b46df3,0x13c5e03302112ab,0x2b0500603632920,0xdbab276062b2562e,0x6dbab7b0b656db56,0xb0bdb7df633dbab3,0xb633db6db955df97,0xab68e1df0b806060,0x2b66262965bab161,0x6db033025626e2f6,0xfa404df72db256db,0x27dbc63df0a0b63d,0xc1db3c7780802b00,0x4dfdb23235b7db13,0x22b2205b636373ab,0x3c2db3c778080233,0x23db0e7c46df3c02,0xb636373bb4dfdb23,0xe023322baa2b77d,0xaba67ab3f4df9246,0x1db3c7780806a6db,0xdb723237377db13c,0x33220a26363cb4df,0x4df42b2420663df2,0x29356df552422bdb,0x42080b202dbadb65,0xa7c8df29768df402,0x242db652420212db,0xdf3e02327adb29db,0x8df010d8df0e0eb7,0xb3300603633e209c,0xdf0b8060e02b0222,0xe023230eab161be1,0xe808023326332b1,0x2b3c2b13c180c7df,0xf0330220e65653e2,0xf1c7df80802bec8d,0x6529291e2b5b5b12,0xb03302112abab65,0x1ab612f0e0b80606,0x2965babab6ab1616,0x30256263c62b6626,0x296ab12f0b806003,0xc34e033025626626,0x603633e203c033,0xf2c7df8080222b0a,0xd46df3c00dbdb13,0xab3c63633c323230,0x60e023322baa2bab,0x230eab36313f0b80,0x6023326a62b1e023,0x6623236ab13f0b80,0x7df242023326a62b,0x3caec8df23c80b3c,0x2404b4b0040e0232,0x5b0e433004000e42,0x45b4b0033aa4499,0xcd1df73300404490,0x411414b474b773b4,0x31e72b72b5757799,0xb995b45b4b445b43,0x81e08b00331e42b2,0x29204401404b4b00,0xe0a23230560]) b3z b3I b3J rfl (by decide+kernel)
def b5h:=[[d2,c8,c9,b0,b6,uR,d0],[d2,c8,c9,b0,b6,uS,d0],[d2,c8,c9,b0,b6,0xffff00f000000000,d0],[d2,c8,c9,b0,b6,0xffff00f000f000f0,d0],[d2,c8,c9,b0,b6,0xffff00fcffff00fc,d0],[d2,c8,c9,b0,b6,uU,d0],[d2,c8,c9,b0,b6,eV,d0],[d2,c8,c9,b0,b6,cR,g3],[d2,c8,c9,b0,b6,0xffff0f0fcccc0c0c,d0],[d2,c8,c9,b0,b6,0xffff0f0fff000f00,d0],b1D,[d2,c8,c9,b0,b6,uW,d0],[d2,c8,c9,b0,b6,0xffff0f0fffff0f00,d0],[d2,c8,c9,b0,b6,0xffff303000000000,d0],[d2,c8,c9,b0,b6,0xffff303030303030,d0],[d2,c8,c9,b0,b6,0xffff3330ffff3330,d0],[d2,c8,c9,b0,b6,aT,g3],[d2,c8,c9,b0,b6,aT,fW],[d2,c8,c9,b0,b6,vA,d0],[d2,c8,c9,b0,b6,w4,g3],[d2,c8,c9,b0,b6,vB,d0],[d2,c8,c9,b0,b6,0xffffccccf0f0c0c0,d0],[d2,c8,c9,b0,b6,0xffffccccfcfccccc,d0],[d2,c8,c9,b0,b6,0xffffccccff00cc00,d0],[d2,c8,c9,b0,b6,0xffffccccffcccccc,d0],[d2,c8,c9,b0,b6,vC,d0],[d2,c8,c9,b0,b6,0xffffccfcffffccfc,d0],[d2,c8,c9,b0,b6,0xffffcfcfcccccccc,d0],[d2,c8,c9,b0,b6,nH,d0],d2::c8::a6e,d2::b0L,[d2,c8,c9,b0,b6,cJ,g3],[d2,c8,c9,b0,b6,0xfffff0f00000f0f0,d0],[d2,c8,c9,b0,b6,0xfffff0f0ccccc0c0,d0],[d2,c8,c9,b0,b6,0xfffff0f0ff00f000,d0],[d2,c8,c9,b0,b6,0xfffffcfc00000000,d0],[d2,c8,c9,b0,b6,0xfffffcfccccccccc,d0],d2::c8::c9::a1l,[d2,c8,c9,b0,b6,vE,d0],[d2,c8,c9,b0,b6,aM,g3],[d2,c8,c9,b0,b6,aM,hH],[d2,c8,c9,b0,b6,0xffffff000f0f0f00,d0],[d2,c8,c9,b0,b6,kD,d0],[d2,c8,c9,b0,b6,0xffffff00f0f0f000,d0],[d2,c8,c9,b0,b6,0xffffff00ff0fff00,d0],[d2,c8,c9,b0,b6,0xffffff00ffccff00,d0],[d2,c8,c9,b0,b6,0xffffff00fff0ff00,d0],[d2,c8,c9,b0,b6,0xffffff00fffffff0,d0],[d2,c8,c9,b0,b6,0xffffff0fff00ff00,d0],[d2,c8,c9,b0,b6,nJ,d0],[d2,c8,c9,b0,b6,vF,d0],[d2,c8,c9,b0,b6,0xffffff30ffffff30,d0],[d2,c8,c9,b0,b6,0xffffffcc00000000,d0],[d2,c8,c9,b0,b6,0xffffffcccccccccc,d0],[d2,c8,c9,b0,b6,0xffffffccff00ff00,d0],[d2,c8,c9,b0,b6,0xffffffccffccffcc,d0],[d2,c8,c9,b0,b6,0xfffffff000000000,d0],[d2,c8,c9,b0,b6,0xfffffff0ff00ff00,d0],[d2,c8,c9,b0,b6,nK,d0],[d2,c8,c9,b0,b6,0xfffffff0ffffff00,d0],[d2,c8,c9,b0,kB,e9,d0],a8H,[d2,c8,c9,b0,p3,e9,d0],[d2,c8,c9,b0,f1,bN,d0],d2::c8::c9::jL::xV,d2::c8::c9::p9::yA,[d2,c8,c9,p9,uC,b6,d0],d2::c8::c9::a0K,d2::c8::c9::a0L,d2::c8::c9::p9::xW,d2::c8::c9::p9::yD,d2::c8::c9::p9::xV,d2::c8::c9::jM::xW,d2::c8::c9::x9::xV,d2::c8::c9::x9::zQ,d2::c8::c9::j3::xV,d2::c8::a5V,d2::c8::c9::j8::xV,d2::c8::a5W,d2::c8::c9::mV::vK,d2::c8::c9::h4::zT,d2::c8::c9::a0B,d2::c8::c9::h4::zF,d2::c8::k1::I6,d2::c8::k1::J1,d2::c8::a5E,d2::c8::o7::J1,d2::c8::h0::N1,d2::c8::h0::Q3,d2::c8::h0::L4,d2::c8::h0::N5,d2::c8::h0::N8,d2::c8::h0::a3B,d2::c8::h0::a35,d2::c8::h0::a0g,d2::c8::h0::U8,d2::c8::h0::L7,d2::c8::h0::S8,d2::c8::h0::U6,d2::0xccccccfcccccccfc::a1p,d2::y9::a1p,a66,a9G,d2::cF::a1o,d2::cF::a1H,d2::l4::a1r,b2A,b2B,d2::e7::a1W,b2C,d2::b0e,b2D,b2E,d2::b0f,b2F,b2G,d2::e7::a1v,d2::e7::a1o,d2::e7::a1D,d2::e7::a1p,a6j,d2::b0g,d2::b0h,a7K,a7Z,c8::k6::a1V,c8::k6::a1Q,c8::k6::a2c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7s:LevelN true b3w 7 b5h:=levelStep_fast (nl:=1906) (nx:=b3K) (decHints b3A 3877 [0x1b2848a80a8ba0e0,0x2e2a1e2a1b1a1a1b,0xa00330e022656566,0x268df71a11ba4480,0x332e01515662929a,0x9204401405b4b4e0,0x8081e0a039305602,0x929445b1415b4b44,0xc033044639325202,0x1a11b1b4480a02c2,0x4252566a2929a91b,0x29200145e0330664,0xa3e0a20320230560,0xa11baa1b8480a080,0x53e3dfaa9b5e21b1,0xc0e033004a022656,0x41b1baa44d07df42,0xa40033a99a9aa1b,0x414b4b44848088b4,0x65652929420f4401,0x88b400330442323,0x444b1414b4b44848,0x330232309692929,0xb1b2848a80a8ba1e,0xa2e2a1e2a1b1a1a1,0x330e022656515f,0xa1b1b2848a80a8ba,0xdfa2e2a1e2a1b1a1,0xba003302265655e3,0x1b1a11b2848a80a8,0x302269692e2a1e2a,0x3056021200145e03,0x2120448081e0a039,0x3093936565442121,0x2a1a1baa4480a003,0x30aa616121212a21,0x1400335e142c0e03,0x18080202df141a6e,0x3df411292013131e,0xdc0220131365656e,0x31e12b12b0e14dc4,0xb12b2e180800e143,0x57e3df4112929112,0x8003301131313656,0x6511292912121180,0xe180800330121265,0x65651129292b12b0,0x80b2fc2f03301212,0x29290e131340e180,0x3301313110565ab4,0x9292b12b0e180800,0x33013136565ab42,0x3dfa2029a2e180a0,0x80a002201165658e,0xbaa2929a9a1baa44,0x88b400330aa2525a,0x4529291e01e48480,0x44a3a3704df46565,0x2c8a80a8ba1e0330,0xda1b41b3a3a1b0e4,0x659e3dfa2a292a93,0xa80a8ba00332e065,0x292a9a1b0ea1b448,0xfa6565a5ae3dfa2a,0x5b26e0330aaa04d,0xa039305604e24014,0xb41b1ba8aa45b220,0x80a400332a220ea1,0xb2b5b1415b4b4480,0x2aa2323656523232,0x2425b4b448080233,0x4939365652323440,0x15b4b44808023324,0x9302622323445b14,0x20403435e0233293,0x80220a03a305603e,0x656523231e01e480,0x4480a0233244a3a3,0x5a2323a31b41b3a3,0x4480a023321e0656,0x6565a2323a3a1baa,0xaa1b4aa42c2332aa,0x61b470e6a4003366,0x177808097f646a3e,0x5363637729204b14,0x800c4b2f7022053,0xe46df44b4474b778,0x3472929774014141,0x53a24df1e7463637,0x800c4040e3704753,0x27726294b1417780,0x606703305252626,0x672629ab16176778,0xb46703305363670e,0x6161ab4767780600,0x63670e6726296ab1,0x780600b467033053,0x756df6ab16161767,0x305262670e672629,0x61b1616177806003,0x2206a662029c86df,0xbab44868068b61e0,0x31e0262944ab161a,0x8a80a8ba00330a36,0x2a9aa1b1a11b1b44,0xb0332e063632a29,0x1b1b44868068b606,0x9aad86df61b16161,0x3306a6466262626,0x11ba1b644806060b,0x40e6a21212621216,0x403434e03306a6,0xe0a0353060363292,0x4329291e01e48081,0x30445353ab446363,0xb4ab363448061e03,0x33053631e02629a,0x36626296ab448060,0x1404b286e0330536,0xa03a30603634e240,0x6abab448060e0220,0x64232344ab161ab,0x4480a02332a3631e,0xeadb1b1a11ba1b1b,0x21e06363a2323a30,0x1b1b44806060b233,0xdf61b161611ba1b6,0xe6a6232363aaf86,0x773ba2c723326a64,0x5a599a11a11ba71b,0x8080335335377a7a,0xc7df080a080801e2,0xb1be9f1b1e280e04,0x9b9e204401baa1b9,0xc04a004403f3dfaa,0x1e1b4400a3baa2c2,0x5a222eae9fa1b1ba,0x5225244a67fa5a,0xea9a9a1a1a0e1b44,0x70b4670e01191ab1,0x6766961161ab4767,0x660b336765633636,0x350f665b6162e10b,0x3316462b56113131,0x65b6162e10b660b1,0x3316462b761150f6,0x161abab770b660b1,0x4df868df670e69ab,0x376462b6636363eb,0x61abab770b660b63,0xdf968df670e67ab1,0xcb63376462b66fb4,0x42b12b2e16b440b4,0xb40f4df445b5b4df,0xb440b1332e16767a,0xb5b1415b45b4b445,0x32e467670e2b42b5,0x6770b660b0b46743,0x86df6ab16161ab47,0x51e676705df665bb,0xb447baa0b6337676,0xfa7c9a9a9a1b0ea1,0xa4aa6a6dbaba4f4d,0xb61b1b440ba60ba4,0xaa66661df61b1ba1,0x66a646621e651e69,0x1bab4abab6644004,0xa606966060669446,0xc7df40bbd40b0b64,0x44b0e44b44b4b445,0x2b2b77661e5635df,0x91eab6d1df0b0044,0x61c4dfa68df670e6,0xba60b00a66096,0xdf61b4661ba1b644,0x66a646021e656805,0xb6161f0f0b60b060,0xcc62b5612210e26a,0x660b5b0b6c0b1e16,0x5dfce12b0b4b2b0b,0x5b2b50f665b7e12f,0x5e164b62b1e12b5b,0x961616ab12f0b60b,0x5663c62b611616,0x9616167abab13f0b,0x65b011613c4df3c6,0x161674b0b001b600,0xf28560e0116162b6,0x2553c3c22998ad7d,0xf23c1b225b0e23c2,0x9984b20e893f2e8d,0xb2e54df22b222b1b,0xd7df12f3c25b22b5,0x46df3cdbdb9912fb,0xb9922dbdb5fb5fbf,0x4b1bdcf63df3c1b1,0x1b221b1b2b2b994b,0xbbb1b4b99f04df0e,0xfb111b1b99a5fcba,0xb99b44df3cabfbab,0xbbbab3c224bab1b1,0x945f9b9bbbbe6df9,0x220e9b0e8df55119,0xf5e8df991b1babab,0x882f6dfab0e8153d,0x21e8df22112ab89b,0xdf88991b1bab9b0e,0x923c1e2112db8cd7,0xbabcb221b1babab9,0x11abab9913fcbabb,0xc99d44df3c11abfb,0xb21221b1bab3cab3,0xc2e8df18bbdd7df4,0x1994b4b1bbb23c23,0x1b1b551b50e1b9b1,0xdf4bbb1b4b9922ab,0xb4b11990e4bbbe07,0xb22abab4bfb4bfb4,0x8217df1b0e8991b1,0x1b2111b1b21b84b8,0xdf1b221b0e23e8df,0x8991b4b22ab1bbe3,0xe25b1125b0e84b8,0x1bbb221b1b99abab,0x1bfb111b1b994b4b,0xb99ab1b1b111b10e,0xb660b0ba60b221b4,0xb66161b1ba1b6440,0xa641e6a62d669561,0xb0600ba60b64646,0x1b66161b1ba1b644,0xa6905df66be8df56,0xb02c004606a641e6,0xc0a00b0602c02c01,0xb3d1df0e0fd7df02,0x61b4b5df1b0f8df1,0x68c04401baa1bab6,0x4c4dfaa9e8df8c6,0x4a004606a68c044,0x80a080801e28080,0xdf1b1e280e00e7df,0x4401baa1b9b1b5f8,0x440ce3dfaa9b9e20,0x95a11b44a2c04a00,0xdbde3dfaa9a95921,0x110e4cc1df0e41ea,0x4df499099490401b,0x4aa1e4a61df4dbb2,0xdf010e04e7df3e04,0xf29df0fa5df0d19,0x1b1e01b001b0108c,0x7df171df1d2c02c0,0xd1be19df1171df8e,0x1d339df8caa1b1b1,0x709df011025f1d8c,0xa35df1d1daa1d1d,0xe1df9e7df002c02c,0xc001b1b1d1b17f16,0x5f1a1d8c1d439df8,0xe0aa1da09df01102,0x1df09df01bc19df8,0xdfa008c0539df010,0x1d4df0d4df00c39,0x5d0e05d5c4df1d0,0xe1dfae7df2c02c1e,0x9df001d117f0e1b4,0x9df8c00aada3dff3,0x25fa11d8c0b3df73,0xf231df83f83f0110,0xfce7df2c02c0231d,0x7f991b91b91b231d,0xa3df049df1191d01,0xcb35dfe09df1b1be,0x9df8c7b3df839df8,0x731df0110f6faa71,0xde7df2c02c0731df,0xb0e1d1b1d1b731df,0xb1bfa3df149df1b1,0x9df8cc35dff09df1,0xa1719df8c8b3df93,0xdf2c02c1e0110f6f,0x1dfee7dffe7df631,0xc161f0e1b631df63,0xe39dfe06df629df8,0x84df1d739df1d61f,0x1061fa18c00aa005,0xc00da3f0d429df01,0x1b51bbd1f7df2c02,0xdf8c58c061f551b5,0xa8c1b1b118c1d839,0xdf2c02c00110e6fa,0x8c1b8c1b5e1df2f7,0xb84df1d939df1d0e,0x110e6fa18c1e1b,0xf5d1df3f7df2c02c,0x939df1bba5df149d,0xe8c1d8c1dff5df1b,0xf1d1d8c4df709df0,0xe0110963dfaa139d,0x404400440400415,0x11442c0a1e0a0010,0xdfaa1d51b012115a,0x4dfaa8cfe3dfa5f4,0xc0a005d1a10a1150,0x1d1ba11ba0e1b442,0xa8c0f3dfaa25f0ea,0x2c011040ea014dfa,0x1b1b442c0a02ca2c,0xdfa551ba1551b1ba,0xea8ca05dfaa1d7c4,0x11040ea44a61f0,0xc02c02c02c01b02c,0x1b5d0e05d02c0a02,0x39df1baa5df1b17f,0x8c01101ba118c1b0,0x9df8cca3df639df,0xdfaa8c011025faa6,0xff0f01100110ee3,0x5ccf0f5f7dfbbbbf,0x2cccc522525883df,0x649df122dfc49df2,0xccb49df5c5cd35df,0x2ff2f083dfcc2b2b,0xf5d0ff2f6f7df00f,0xdf1122522525b83d,0x4b00acfd0fd0ff49,0xbeb6b7b6b0a5df6b,0x44507df6b0c6b0c7,0xbeb7b87b443b6b6b,0x4b0c4b359df4b7b4,0x7beb7b4b444b4b44,0xceb447beb447beb,0xf440c440c2f3df44,0xb6b0b353df44459d,0xb2e0b7b0b6b0b6b0,0x87b0b6b3b0b6b0b6,0x9b0b0b9b7b9b9b7b,0xcb056dfcba59dfcb,0xb0b0b7b1a6df6b6b,0xb7b6b7b9b7b9b7b9,0xb6b0b9b0b9b0b9b9,0xf6bb59df6b959df0,0x6b18b8b453df553d,0xb156df53f0c0c6b1,0x7b116b17b6b7b0e6,0x9df6b6bac0df9b6b,0xdfcbcb8b8b886b36,0x6bcb0e6b222df669,0xb8b653df6b3b3b4b,0x6df3b6b13b10b0b8,0x76b73b6bcb6b3b25,0xf6b3b3b6bcb71171,0x3b4b6b6b3b8b8b35,0xb0c8b8b753df6b3b,0xb6b4b3e6b16b10e4,0xb3e4df2e6b116b16,0x8bcb6bcb4b4e4df6,0xb853df6b4b6b6b8b,0x3b6b6b3]) b3z b3I b3J rfl (by decide+kernel)
def b4S:L LN:=(((b48++b49)++(b5a++(b5b++b5c)))++((b5d++b5e)++(b5f++(b5g++b5h))))
theorem b6t:LevelN true b3w 7 b4S:=LevelN_append (LevelN_append (LevelN_append b7j b7k) (LevelN_append b7l (LevelN_append b7m b7n))) (LevelN_append (LevelN_append b7o b7p) (LevelN_append b7q (LevelN_append b7r b7s)))
def b6v:=toC16 b4S
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b6u:2432=b4S.length:=by decide+kernel
def b5i:=[0xff0000::b0V,0x33330000::b0O,cK::b0V,cK::b0O,cK::b0Z,cK::b0M,cK::b0N,0xfcfcfcfc::b0W,0xfff0fff0::b0X,l1::i8::a6g,l1::d6::a1n,l1::b1N,l1::b0V,l1::b0S,l1::b1f,l1::b0O,l1::b0Q,l1::b0W,l1::b0Z,l1::b0X,l1::b0M,l1::b0Y,l1::b0N,cT::b0M,0xfffff0f0::b0Y,dL::b0N,hI::b0N,w2::b1I,w2::b1a,w2::b0N,w2::a6g,bS::b1I,bS::a6g,hJ::b0M,w8::b1I,w8::b0R,w8::b0M,w8::a6g,cU::a6h,eY::b1I,i8::b1I,i8::b0V,i8::b1a,i8::a6V,i8::b0O,i8::b0R,i8::a6h,i8::b0Z,i8::b0P,i8::b0M,i8::b0N,i8::b1h,i8::b1s,i8::b0T,i8::a6B,nO::b0P,aN::b0W,aN::a6g,bO::b0X,bO::a6g,d6::b1N,d6::b0V,d6::b1a,d6::b0S,d6::b04,d6::b1f,d6::b0O,d6::a6A,d6::b0R,a7Q,d6::a6h,d6::a6U,d6::b1i,d6::b0Q,d6::b2S,d6::b1j,b3v,d6::b0W,d6::b01,d6::b0Z,d6::b0X,d6::b0r,d6::b0P,d6::b0M,d6::b0Y,d6::b0N,d6::a6M,d6::a6j,z6::a6g,hK::a6g,cW::a6g,bE::b0V,b3s,bU::b1a,bU::a6g,v2::b0V,v2::b0O,b3t,cL::b1a,cL::b0R,b3i,b3j,hN::b0V,nX::b1a,b3u,i6::b0O,i6::b0R,i6::a6h,i6::b0P,i6::b0M,i6::b1h,i6::b0T,b2H,aV::b0W,b2I,bP::b0V,bP::b1a,bP::b0P,bP::a6g,e4::b0S,e4::b04,e4::b1f,e4::b0O,e4::a73,e4::b0R,b2V,e4::b03,e4::d2::b0i,e4::b0Q,e4::b1j,e4::b15,e4::b0W,e4::b06,e4::b0P,e4::b0M,e4::b0Y,e4::b2a,e4::b1h,e4::b1S,e4::b0T,b1c,e4::a6w,l6::b0M,b1d,z0::b0Y,z0::a6g,i0::b0S,i0::b04,i0::b1f,i0::b0O,b3k,i0::b0R,b3l,i0::b0Q,i0::b1j,i0::b0W,i0::b0P,i0::b0M,i0::b0Y,b3m,i0::a6w,b3n,a7q,hR::a6g,b3o,s5::b0O,b2Y,eD::b0R,eD::a6g,o6::a6h,cM::b0P,cM::a6g,b1Y,e2::b0O,e2::b0R,b1Z,e2::b08,b2Z,e2::b1C,e2::b1v,e2::b0Z,e2::b0P,e2::b0M,e2::b0N,e2::d2::c8::c9::Z2,e2::b1h,e2::b1s,e2::b0T,b2J,e2::a8p,b20,l8::b0M,b1e,l2::b0N,b1J,b10,g8::b0O,g8::b0R,g8::a6h,g8::b1g,b11,g8::b1n,g8::b1R,g8::b0Z,g8::b0P,g8::b1D,g8::b0M,g8::b0N,b12,fE::a6g,eF::a6g,o2::a6g,a7g,s2::a6g,b3r,aW::b0O,0x3030303000000000::b0R,b1w,i4::b0P,i4::b0N,i4::b1s,i4::b0T,b2K,i4::a8p,w0::b0X,b2L,aX::b0O,aX::b0R,aX::b0P,aX::a6g,b00,e3::d2::rH::a1m,e3::b1b,e3::b0Q,e3::b1j,e3::b29,e3::b1r,e3::b0X,e3::b0P,e3::b0Y,e3::b0N,e3::b2c,e3::b1S,e3::b1s,e3::b0T,b1E,b1T,b1o,cE::b0Y,cE::a6g,h2::b0N,b1F,b1t,a6l,b2d,i1::b0Q]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7t:LevelN true b3w 8 b5i:=levelStep_fast (nl:=2432) (nx:=b6v) (decHints b3A 19030 [0xf0b663b0b6600f66,0x65b65b656ab68a4d,0xb67600f2b64e4df6,0x65b65b616ab10b60,0x2b0bb5f76336670e,0x1ad2b170e62bab77,0x11977df6c113b3b1,0x7df115b15b1d97df,0xad2b15511b97df98,0xb2b12b4b2b6b2b11,0x331e172b4b75b2b5,0xe12b10d0e174f12b,0xdf5b73632b12b4b1,0xb3b7707f673731f4,0xba4df55a4df0b773,0x4df5b7756655b757,0x85b773d4df2b77bd,0x22915bd5f1da1df8,0x3f775b0c7331e749,0x1313774775b775ba,0x7df2b1313ea7df1b,0xfca1df113b3b1116,0x1a87df15b2e1777d,0x44b885b112b11b15,0x330e175b4b792291,0xb4b15b3e1410d1e1,0x419df0b113b3b115,0xdf6131351613c2e1,0x1eaadf15513134ba,0x8241df83c11caadf,0xe13c1129297172e1,0xe13315b445b74b0,0x519dfd51df113b3b,0x1a151a5adf17c2e1,0x41313e0bdfa13134,0x1848d51df1170bdf,0xf417c1129294142e,0x771330e1c5f747a3,0x4b5619df0b773b3b,0x57653bdf6752d757,0xfadf47a13bdfa775,0x4736342bdf673732,0xc4e51df0e7e1bdf,0x4b474b77848e51df,0x7292987f44b14141,0x17332e74741e72d7,0xe21e1319df811881,0xf1513c1a1f219212,0x282822c4adf1e4ad,0xb0e211210e20e182,0x2fb2fb271e214b2f,0x9df87788773e2124,0x2756651e2573c521,0x2bdadf7ddadf732f,0x2db221db27782282,0x2db66270e2db1e27,0x8445b2df443e2724,0x44b40cf121df487b,0x2dfca2df4492291b,0xb44aa44c1fdb440b,0xb13af121df44d1f6,0x474e12df72b2b144,0x5b5b4b0e45b4330e,0x34aa45b42b5b42b4,0x4f4e37b3df3d2df3,0xce3153df33843df1,0x5f1b12ca2cadd0df,0xdfa5ba97fab3f1ae,0x5b1dc2c10e37a202,0x2b714f2c75b14f2c,0x2df15b1a4f12baa,0x5b402df72b1a1713,0x73632baa72baa2b7,0x877967373934df5b,0x24df5824df0b777b,0x6234df675922957b,0x1f6b5b5b775b7557,0x1212dfc51df5b5bd,0xb442b75b7715b4af,0x75b75ba7f0e73372,0x55736375b775b5b7,0x773b3b7700f67353,0x757ca4df53a4df0b,0x5764e4df6755b75b,0xf16c2b6b2b772b75,0xb5b2b5b2b12b612d,0xb6c6af72b0e32e72,0x72b75b2b2bb7f772,0xb393992b22372b1e,0xdfbb2b0e82b2b222,0xb95c2b406df2bef5,0x16df2b2b992b0e22,0x2bcd9b2b2ba26df8,0x2df16c2b6b2b1c0e,0xb72b7af742b12b71,0xba12df1c2b0e31e2,0xb16f2bc3f6c1c6c5,0xe2b1c5b2b5b2b2b5,0x13a37df5b13131c0,0xff0df117b8119913,0xe1737df0e1327df,0xf119912d27df2115,0x5b15511c27df627d,0x15bff0df5b6b5b11,0xb442b75b122df70e,0xb0e1ff0df5b13312,0x15b1e10e5b2af115,0x11ad2b1313551313,0xe1677df6c113b3b,0x15b15b150e1d97df,0x15511c97dfb87df1,0xb12b4b2b6b2b112b,0x1e172b4b75b2b5b2,0x14b2b412df12b0e3,0x4b2b5b1e12b10d0e,0xb87b82b2b12b112b,0xb149df2b909df6c2,0x38d9df2b2b393fb2,0x2fb9df22b0e92b22,0x9dfea9df2b2b992b,0xc0e2ba0fdb2b2bdb,0xc2b6c5b2b6c6b2b4,0x9c2b2b15af16c4c6,0x1e2b72b222df742b,0xb912dfc7f4c2b0e3,0x812df4c5b0e2b5b5,0xdfbb1188114c1e2b,0x13139910e23e1b09,0xf1114adffb122322,0xad1551145adf84ad,0xed0df6b0eed0df11,0xf9af115b15b2e16b,0x7f5f8af7114b4ba7,0xf494f4d7f2bb12df,0xe1a4f0e13312b0a,0x2e1d09df0b113b3b,0x63bdf6113c1ef9df,0x135badf613135511,0xdf6b50f11ad15513,0x8af5b7172e16b2d0,0x2b442b74b1150f5b,0x88771302df0e1331,0x7249df5e09df0b77,0x57683bdf67592295,0xadfdb72232273735,0xf6b021df7700f75d,0xf12af9af776b021d,0xf0e75b77012df18a,0x2b442b5b716f912d,0x3b117402df0e7337,0xe1f09dfef0df113b,0xb5adf117c1ff9df2,0x1ad41415511a3bdf,0x6b44ef0df4ef0df1,0x445bc3f42b12b2e1,0x106f747b7f4c02df,0xbb40e84413311a1e,0x492291b44b4019df,0xf9b44b3bdfc5adf4,0x445baa51bdf1e471,0x5b1415b45b4b445b,0xe45b7470e2b42b5b,0x773b3b7743344aa0,0xadf7574b5119df0b,0x576c3bdf6752d700,0xf11df7aa00f47475,0x4b776b44f11df0c4,0x12df44b141414b47,0xe71af445b4812df1,0x73377aa2e72b72b0,0x9dfb41df113b3b11,0xdf17c110adf2e170,0xf11ad41415151d5a,0x5d4142e16b44b41d,0x2df4822df44d3f11,0x11a0e1722df74762,0x9df842e8aaf1a33,0xe5adf41e21b44b46,0x2231bdf2449949b4,0x5b2215b20e848228,0x24aa245b2273e242,0x9df0b773b3b773e,0x52d720adf7574b55,0x745575576c3bdf67,0xf0c4051df76600f4,0x4b474b776b44051d,0x2dfd22df44b14141,0x74740e7c22df44e2,0x763367aa7736f766,0x8df0b663b0b6626f,0x6556685bdf1b6626,0x6671fa6e3bdf662d,0xb660b0ba60b46762,0x61b1ba1b61b1b440,0xa132df61b66232df,0x1e6a6baf62d6969a,0x1b3e050064646a64,0xf53df0fc100193df,0x983df007a06d0bc0,0xaf1b00942df1b3e0,0x600f32df0342df0d,0x32df1e0a06d7076f,0xe000f0e0a0e04004,0x5df05100c75dfab3,0x70075df609d0c5,0x6070707072e000f,0x7607671e07707a0,0xbdf1b660b60b6060,0x62d650adf6556695,0xb463667a624bdf6,0xba1b6440b0600ba6,0xaf61b66c32df61b1,0xa6632df66eaf1b4c,0xf76608f066a641e6,0x1b108b080808b026,0xa5bdf449df842df,0xaf9051d32df1b46f,0x6d76f69142df202f,0x1b02c000f08f077a,0x2c0a070602c02c0,0xe3f1bc91df0e0f7f,0x1baa1b766766f1b,0x2df7667e7f07f3f7,0x6a67077056faae3,0xf1b3e090e07a0076,0x363df0fc100293d,0xa83dfa070d63df,0xb000bf1b3e0883df,0x352dfbc0220038f1,0xdf1e0a09b0452df0,0xa00aa041b1b00d42,0x49df1e280e280e20,0xdf3e2511e2b5bdf6,0x22ffadf2250e206a,0x80801e2808031bdf,0xf2e280e086f080a0,0xbaa1b9b1b58f1bb4,0x9b5e248f2e204401,0xbaa04a0044028faa,0xf1ba168df2caa3b3,0xdf16adfa57cac5bd,0xa2aa01faa55aad3b,0xea1b447baa2c411,0xa952dfa7ca9a9a1b,0xa4aa852dfaadb1bf,0xe93df1b2e0100a4,0x70e63df0bc0063df,0xf1b3e0683df00110,0x4bf0862df0fc10a6,0xdf1e0108c0a62df0,0xad0e0a0e0400b52,0xf0de7df0308df12e,0xad0010503f7df021,0x11001010101012e0,0xa3ba0101013e0110,0x80adfaa6bdf1ba2c,0xa32e15a46adf57ca,0xfa1ba1a1442c0a04,0xa8ce52dfa88faaa8,0xaf1a1b8f0a113bfa,0xa6f1b8b080808b0a,0x2762df90d6bdffc,0xdf962df509662df2,0x8f00e158c46f056a,0xc02c02c0102c0adb,0xe0d4f02c0a02c02,0xc18c1fc1fc1191df,0xf96f8c01101b1a18,0x110c4faa98f8c68,0x110011078faa8c,0xfb68df8b8b108b8b,0x8b030f10e8b0209d,0x70eb8b8b0a98df8b,0xb8b78b8b08b8df8b,0x8b041f41f8b081f8,0x8b08b08b8b0472df,0x172df2e8b08b08b0,0xb6bfbbbb4b90f8b0,0x4404b444b9b0b0b4,0xbb44c8fbb0b0b9b0,0x4004400b449b0440,0xe020090f04372df,0xf1b00623df0e090f,0xdf00bc0fc100393d,0xfa06d700d83dff63,0x1b3e0583df00c83d,0xc0d72df1b00082df,0xe72df09900f72dfb,0xb00c72df1e0a0db0,0x3a9090a00aa041b1,0xaa90f2ca02023393,0xfabca1a1b1523df0,0xf0a0e3a0aa7a073d,0x2df1baa2ca8a583d,0xb2df2a982f1baa3b,0xeadbaea2dfa99a21,0xb1b447bf42c2ca40,0x5b5b41eabcaa1b41,0xf0b5b0e3b5b0b71f,0xb2b55bda4df5194d,0x4d4df770e5b56652,0x5b1cf1b461df885b,0xdf440e5baa92291b,0x461df8bf5ba5fda2,0x2b5b582df5b782df,0x82dfadba5b2b5b5b,0x9d979779d9095b6,0xf09d0e3b9d02f4df,0xd9d19d055df1845d,0xdf033071f9d56659,0xa2df1b421df88421,0xaa5b4492291bf4fa,0x421dfb82dfdbdb5b,0xdabfbbf4b4b9dcbf,0x994db4db449bf0e9,0xdf4e99e6df3d5df,0x9d26df3e9fe5df2e,0x282836df2e90e20e,0x1bdbf2f8f392df28,0x20e9bc0df2592df2,0xdf8dc81b492df24,0xdf8aa2b82e0df8bc,0x2e0df848292df2e0,0x2bbc0df1b692df1b,0x2baa2b4b441b2baa,0xa2ba2b9bf44bc0df,0xb3b3b1b1b01f1b1b,0x11b1b1a67dfdc1b1,0xe1b51bc87df52b2b,0x92baa1b885b4b110,0xb5b1b5b9dbf22b29,0xe1b4b4b1b445b0e1,0x2b44a1ba1b7b1df0,0x14b9095b1b2b5b1b,0xb4b01b7df04b1191,0x4b4b12e7df04b0e3,0xb54b4f7df570f4b1,0x4b881b1df03304b4,0xb4bf4f4bdb922944,0xdf5b4bafa2dfa4b5,0x1b41b1e4b1b1b8a2,0xbabf4b4b21f4b4b4,0xf368dfebeb8b41b1,0x458df8b0eeb407bd,0xb14beb4c68df4b14,0xb49b8dfeb74ebeb7,0x434eb404feb47ebe,0xdfe92df4b3e8df43,0xeb2a2dfeb7b4ba92,0xdff92dfd90dfeb7b,0x2df44b6fd90df382,0xb7b4bfbfeb1e7bc9,0x44bd90df4be8f4be,0xb7beb7b4b444b4b4,0xb292df0eeb4eb7be,0xf8bf44d90dfeb447,0xebf44b82df44d90d,0xb3c0e3b3c0b7bf44,0x3c3c13c3c1858df0,0x96badf63c9595665,0xf113c01f3c553c96,0x5fe8f8a5f83cfaad,0x90edb1bdb1b3c3ca,0x1e1b692df0e3c292,0xc40f4f443c5baa5b,0x44b1958df04441f6,0xf447476adf72b2b1,0x48485b03304451bd,0x295b441b5b4b445b,0x45b445b2b5b42b29,0xcaa3b3b0ea440ea4,0xac5bdf1ba1a58df2,0xaa5a86adf57ca51a,0x411a55a9a92a2119,0x1b0ea0e1b448aa2c,0x2dfa2929a9a7c0ea,0x82dfaadb582dfa79,0xbaa3b3b0ea4a4aa8,0xa52da5a1b5b58df0,0x2959aa55a6e3bdf6,0x2c2c4a7a55a96926,0xba1e1b448aa2c2ca,0xad8fa1baa82fa1b1,0x892dfa2929a9a2da,0xa440ea44a5b0eadb,0xf841df443b3b44a4,0x144d5bdf4b41c58d,0x30e45496adf54c41,0xadf4433933494943,0x85a2df4841df44df,0xe41b444b4b7b484,0xbf42929420f0e44b,0xf4e82df44c1f4dbb,0xb3b1e4a4a0e4f82d,0x4144b1d58df0b443,0xe45546f3bdf6454c,0xf443393349494330,0xdf44d41dfc1fefad,0xb7b48486a2df4d41,0xf444b441b4b44b4,0xa449d0e4db292948,0xf2caa81f6baa44a4,0xadfa4ca1a1b1e58d,0xfadf4a0e31ea7aa6,0xfadfaa3392329a9c,0xfa2c44ebf42ca2cf,0x4a0e1b7ba8aa7a2d,0x9a9a3daa1baa1b1b,0xb682dfa992dfa292,0x9a41ea4a092dfaad,0xe919f58df321df4e,0xe9c4bdf9970f9910,0xc81b45bdf2e90e20,0x8dc8a5f83c82288d,0xf84b8fbf321df81b,0xb3c1b3c1b0e9321d,0xb2fb2fb4b1b4b2e1,0x4b2fbdbf21b209ff,0x4b3c782df1b1b3c2,0xc401b4b1b4bcbf4b,0x44b1558df04441f6,0x4324474b6adf7001,0x7b445b5b6c033034,0x49095b445b5b4b44,0x5b002b2b4b2df05b,0x1b19911e85e45b44,0xfb3c570f2fb2e292,0x282805adf11fb225,0xb0e21b8eb2df0e82,0x1b0e2fb0e2fbfb2f,0xb3e2fb2fb2fb2fb2,0x88ba94f0c2df242f,0x1b9a91b1a8b2c8a8,0xadf3c5a9fb1e29a1,0xfa0e253c332dfac6,0xc81bafadf43a3419,0xa2c8a5f83c82288d,0x48fb2dfc41df88a8,0x3c1bfb221bc41df8,0x82f1ba82fa1b3c1b,0x22fb2fb2fb4b441b,0xb2dfaa3c242fb22a,0xc2dfa4db2df443cc,0x58df8db2e8a0af41,0x6592db2e25db3c50,0xdf77db22a0f2db56,0xdb28dc2df8228eda,0xe2db1e2db2db221b,0x242db3e2db662db1,0x2c8a3b8811df88ba,0x1b1a158df8bcc2df,0xf29a11b2bfa849df,0xdb5a939fdb2252c1,0x48c2dfa0e25db9a9,0x88dc81b4fadf43a3,0xf8aa2c8c1f8db822,0xb811df8485cf811d,0xb3c1b4cfdb249f21,0xb4b441b1baa1bdb1,0xf22a2239fdb2db2d,0xac1fadb242dbac2d,0x4a4c1f44dbc1fc1f,0xf34df9b1e2df960a,0xb880b96bc29f9b0,0x734dfd24dffd2df5,0xf27cf955bd2df68f,0xb77566599bc2334d,0xbc2c90f2cbc05b5,0x771bc253df1323df,0xbc0373dfaabc6dbc,0x6c0df573df0bc0e3,0xdf6c0df9d2df79f,0xdfcd2dfbced2df6c,0x7d2dfbc7bcbc78d2,0xb3b3b0b1e75b75b,0xfe4dffa4dfce2df5,0xb4df5b558e2df78f,0x2b2b7756655b28fd,0x169f353df102c2c0,0x77aabc59f563dfbc,0x2dfa90dfbdbd0330,0x90dfa90df6e2df7e,0xcf9e2dfd6fae2dfa,0x72ba7a73e2df9cf8,0xf005005006d0072b,0xd75df155df3e000,0xf6009d0e55df0510,0x72e030335500075d,0x77007a0033707010,0x31133fe2df3030,0x503df0e300e30743,0xbb88bb8f6df4d5df,0x36df606dfcf2df5c,0x99a5c5c7f2dfc4fd,0xb56fa16df9b922a2,0x102c2c02b2b1c1c9,0xdf7aa10f2df653df,0xf0330bcbc759f473,0x2f5f2df6f2df0e02,0xf9f2df22f22f02f0,0xbc7d2dfbf2df4f2d,0xdf3f2df8f2dfabca,0x1c2b1c2b3e2dfaf2,0xf3e0220900900220,0x7d100bc6df6a6d,0x3370ab6df09900e2,0xf03310753df2e030,0xa83dfa0070673d,0x30e030d53dfc53df,0x3df403df33203df,0xe303f2df303df031,0xcd03df9900e30300,0xbc772dfbc0047dfb,0xf1090df88090df99,0x1fcfc837dffcb03d,0xdf59b4f21b2991b5,0x2c05b5b11566f827,0xc773df711fcbc02c,0xfbcab83dfabcbc7b,0xfbc0330553df453d,0xdf903df090df090d,0xbc1090df090df803,0x1b1bbca03df0efc1,0xb1e15b15b103dfbc,0x97df1b1b1dc1b3b1,0x1b587df1b511b1bf,0xb2b1151be87df55b,0x2df1bbcaa02c1b02,0x2b11769f1b71b0f,0x3df4bdc0332b305f,0x1a16b1df1b4b4b21,0x6f1b1b4313df41ba,0x1051fc0012b12bd,0x10b13df1b12e005f,0x713df0813df01fc,0x8ce7f06f7df913df,0x11df0e0a11df00e3,0x5f0101010100e3a,0x10dc0053df11011,0xc01b0dc0dc0dc0dc,0x1b18c18c1fc1fc1d,0xc8d2dfa13df8c1b1,0xc4f2df1b1b613df8,0x100fc008cf1b1b8,0x308df13e0ad0010,0xdf021f0fe7df0110,0x10331e03033507f7,0x3011001100101010,0xa11df3033513df30,0x2e30033003302e30,0xdf3b90fc0f90f90f,0x643df923df40f423,0x2df723df40fb52df,0x23dfd42df133dfc7,0xf432df733dfe0fe,0x3dfa23df40f0e3e,0xdf333df223df40f6,0x933dfe0fc13df1f2,0x3df423dfe0f6d2df,0xff13df90f443df04,0xf40f533df40fe13d,0xf40fb33df40f803d,0x3df40f143df40fe0,0xf9d2dfd33dfe0f21,0xf7bf243dfc23dfe0,0xfe0f343dfe0f5f2d,0xb03b0c0f08b06e2d,0xff68df743df4b108,0xf1823df1d4f0309d,0xd98df233dfeb030,0x33df70ebf23df86f,0xf1e377f7f0cb8df8,0xdf010b23df03f33d,0xa33df0d13df0433,0xdf023df0543df407,0xf1633df1390f3123,0xb14171c33df1903d,0xdf7513df2e340f34,0xdf44d23df779fe33,0x3df2e3033df36f2,0x2e3e0f37e2df7472,0xf04e3f33df3fe2df,0xe0df03b03b00e0d,0xf0d6bdffce93df1b,0xf0739dfc43dfd72d,0xdf50639dfb43df38,0x158cdaf0839dfd43,0xfc2c0adf43df00e,0x2c02c02c02c01fc,0xf823df0e0df02c0a,0xe0df00e0df00723d,0xc18c1fcfc1fcfc10,0x8cfc01fc101b1a18,0x43df8cbd2dfe43df,0xaa8c01107f2dfaaa,0x1f43df001108e2df,0x10dc1bdc1b1b3f0e,0xe1fc11ba6f1b0fc,0x1b159df1b359df1b,0x4b1b118c1b559df,0xf4bdc1b02c01b02c,0x93df1b004b4b923d,0xba93df1bb03df1b7,0xdf41b01baa1b61f1,0xdf1bb13df01b4f93,0x71b973df7bc1bc63,0x5f01b0e31b01b331,0xdf88970df11b11b0,0xf059df493dffb970,0xffba43df98ff5bd,0x99a51adfbc163df7,0xdf0b9dfdb948f2a2,0x2c02b2b4c4cdbe32,0x23df1e970dfbc2c0,0x970df970dfc23dfd,0xdf853dfbc1863df1,0xbc7bcc73df7aa613,0xbcbc953df033002f,0xb4c2b303dfbcbcaa,0xe0df7b7b1e0df4c2,0xbdf159df593dffb1,0x39dffbb43df4bf06,0xc0bc9902bc363df6,0x2dfdc9dfdb352dfb,0x2c05b5b4c4cdbf3,0xdff23df1e0df002c,0xdf11e0df1e0dfe23,0x713dfa53dfbc1963,0xf33bc7bcd73df700,0xaabcb53df033002,0x59df3e04c5b4c5b0,0x900a1f10016bdf2,0xf20090022001adf0,0x70de9df099024f9d,0x33033df34e03033,0x3bce53df01a63df,0xc83dfa0070e6f033,0xbc30ef2dfdf2df00,0xb0e300300e38f2df,0x9df693dfb1fbb88b,0x43df862df26bdf35,0x72dfbc0739dfb1fc,0x61adf9b90ebc220f,0x263df1c1c9b342df,0xdf2c02c0e081adf,0xd0df133df233dffd,0x3df1c63df1fd0dff,0xdf00813df463dfc0,0x183df700aa7cff83,0x33002f33bc70e2df,0x8bb1c97f1c263df0,0x36bdffc793df1bb8,0x9221b2991b51fcfc,0x22022c63df19ffb0,0xadf513adffb763df,0xfadb63df115e3fa4,0xf2c02c06a0df6a0d,0xdf533df633df6a0d,0xfcbc1fc16a0df6a0,0x2df093df11fcfcbc,0x403dfe53df1b1bed,0x63df72e2df283df7,0x63df03300f2dfaa6,0xab0bbdbd0b1a4f1b,0xf56bdf559df993df,0x839dfabd43dfa62d,0xf452df61adfe72df,0xe776f606d70dc9d,0xe067adf173df775,0xf833dfab0df2c02c,0xf1ab0dfab0df733d,0xf273dfe03df1973d,0x3dfbc6de83df913d,0x700aa002f2dfbc18,0xdf7173df03306d33,0x3df10b3b3b0b7202,0xc518c8c66bdf8ca9,0x56653c58f71adf3,0xf60abadf6973df55,0xad873df11558c46,0x33dfc33dfbd2c02c,0xf0e8c0e7171bdbdb,0x8c1b1b118cbc283d,0xf1873df033069faa,0x93df50b880b1302d,0xdf96f86bdf759dfc,0xdf0e2f83df955e43,0x4bdf6e83df599b53,0xdf8c2dfdb0556d61,0xfdbb73df22022183,0x2c000facf777cad,0x33dfe33df5c0df2c,0x93df5c0df5c0dfd,0x3df1283df1a03df,0xbc7bca13df083dff,0xcbcbf2df953df0e7,0xf033059faaa73dfb,0xdf1b2e07402df7ac,0x63df0f43df1b0d93,0x821df0173df05b02,0x5b02c01b02c04e3,0xdf00dd0df02c02c,0xbb63df1b2b0a00dd,0x21df1b873df1b5b1,0xa2b05f04783df408,0x821df5bacf5b2ba,0xa2b04402baa2b044,0x96bdf4b3e00e32ba,0xf05b081adf0ad100,0x3df32e00e37067ad,0x140dd0df3033f3,0x74003300440033,0x1ba12ca3ba6e3033,0xa91adfa51aaa6bdf,0x3110115a77adf57c,0x2c0a04a353fca031,0x1ba1a144143df42c,0xdfaff2dfaabc1b4a,0xa1a11de2dfaa7ae2,0xa8a033a3683df0a1,0xf1baab6bdf1baa2c,0x87adfa99a0e2a901,0x93220223990aa9ba,0x243df42c2c0a04a3,0xc1b41b1a1a0e1b44,0xfaa79cfaa02f0eab,0x3883df0a42eaee2d,0xdf1ba50ba3ba033a,0x2daa1adfa55aac6b,0x50aa55a624bdf6a5,0xc2c4a3536d603635,0x43df42c2c0a02ca2,0x1afca11ba1b1b443,0xf2dfa1b4413dfa1b,0x6d0ea7003dfaabca,0xa3983df0a72ea44a,0x3df1b11dc4dc4033,0xf4463df451fc14f9,0x497adf273df7a53d,0xdc13483df1e37f3f,0xc990dfdc990df1dc,0xdf3dc44dc7bddc7d,0x1fc12e3943df3990,0xdf1b14fc1718c1fc,0x2df083df73fc3313,0x39f2df44853df7cd,0x3df4e39e2df7471e,0xf0b0f0b0f01e338,0x2df05fcfc1bb0f0b,0xbf026bdf693df08,0xdf61f006bdf593df,0x1f942df056bdf993,0xfd93df05d5da61f6,0x2c02c01b02c096bd,0xfb0f02c0a02c02c0,0xf0b0f00643df743d,0x703df1b893df1bb0,0xaa1b61f1bb93df1b,0x113df04f93df401b,0x61ffd2dfc93df61f,0x440cf2dfaa493df,0xf00440ce2dfaa61f,0x8ba5de5f45dad93d,0x3df1b118b2c8a82c,0x1fc1fcad6bdffcba,0x96a3df2a27a3df9a,0x18faa7adf8a3df5a,0x941df1dc2c18e357,0xc7bd2c72c941df2c,0x1fc13e3bd2cabda2,0x1b1fcafc1718c1fc,0x9a3df71e34a3dffc,0xa3dfa5a3df70a3df,0x71e33a3df2a3dfaa,0xa888ba7e31a3dfaa,0xfa859df1b118b2c8,0xdf5a9bc1e29a11e4,0x57c42dfab7adfda3,0x782281dc815e30e2,0xe388a8a2c70a1df8,0xa171ea3df1bc2213,0xa22bc2bc271e31b1,0xe3ca3dfaa7232322,0xb118b2c8a82c8ba7,0xdf9a115bfa959df1,0x6d5a93b3df2a24b3,0x1dc2c18e3576da6d,0xd72c311df2c311df,0xcaa2c7311df6d2c6,0xb3df15b3df13e32,0x3df2e31b1a1718c1,0xfaa2b3df76d6d71b,0x6d6da6da71e3fa3d,0x6ab60b60b69669e3,0xf2b66e4df665b65,0xb60b6860d4df676a,0xab3df5b62266ab6a,0xb3df6db3df62b0e6,0xe62bab6c0b2b0bb,0x9df0e280e280e22b,0xa0f22cd2e210e2b5,0x21e83eadf0e230e2,0x1e89b3df3e86681e,0xcb3df2bab66ab1e2,0x3dfabeb3dfab2bab,0x9b69b69b62b9e28b,0x90059f2bfb3df2b6,0x275df607010ab2e0,0x2f00665df0765df0,0x6077022007072e03,0xf0767abab1e07070,0x20600765c3df6c3d,0x2d59df0e280e280e,0xfadf0e251f2e210e,0x8032f228cadf0e25,0xcf0808070601e280,0x6677c3df2e280e0b,0x7708c3dfabccfab7,0x67675e2ac3df2e20,0xb60b616607700760,0x8e4df665b65b6560,0xb60b6ec4df676556,0x65b65562e3df5660,0xd3df6561e3df665b,0x63b0b2b0b9d3df6c,0xb2b3b2b1e50e6556,0xb2b5b2b1a7df52b3,0xb597df112b1e52b5,0x2b5b2b52b0b2b3b2,0x2b2e50e3df62b55b,0xd3df8d3df2bdd3df,0x55d3df552b0e53b3,0x80b8b6554d3df2b5,0xb9652e3df58b0b86,0x1e50e3df695b2625,0xd3df363bd3dfdcf6,0xb0b3b0b1e57badfa,0xf0b2b0b3b2b56653,0x63e53b3b0b3b7d3d,0xb2b5b5b2b5668e56,0xf652d3df5bed3df5,0x3df2b65656551e3d,0xf052e010069f2bfd,0x50f050f01109d050,0x7070510753e0500,0x5605111e070701,0xf050f0712e050e06,0xe050050f04b01050,0x101101100101012,0x10154b0100111e01,0x905758b080808b00,0xcf00e1950f20250f,0x50f46f06fadf50fd,0x3b010505508aadf,0x3df03b03b050603b,0x1161151513b0e05e,0x3df5665011051515,0x11015ff4f7e3df6e,0x1106558e3df650,0x78df8b10770011,0xe98df8b8b018b8b,0x8b091f8b8beb8b8b,0xc8df8b8b00e8df8b,0x4f3df8b03b3b8b06,0x3df8b08b8b08b8b0,0xb8b078b78b8b70ee,0x3b3b8b0fe3df8b08,0xb0b91f7ce3df3bbb,0xdf3b1f3df3b7f9f0,0x3df70b0b70770de3,0x70770bb382dfbb0f,0xf700b91f73f3df0b,0x2f3df70091f7981d,0x3b0b662666d2df07,0xb656ab6094df0b66,0x766cd2b69e4df665,0xc4dfdc4df66ad4df,0x5b6ab6ab60b60b6c,0xf62b0e69966604df,0xb2b0b404df6504d,0xe02002b0e62bab6c,0x10ab0745df0e03b0,0x865df0675df6070,0x7072e051f00565df,0x1e07070609900770,0x6c04df9d0767abab,0xf4e95d5df9906007,0x90e21e9ee5df361d,0x82e26df5e9736df9,0xdf2e24df314df282,0xe959b29b52cc014,0xb89b414df2614df2,0x9b89b85b89b89b89,0x9b361df89b8214df,0xbcc514df5b9bcccc,0xb114dfcc714dfcc5,0xbcd9bcd9b5b9bcd5,0x2b67d2df5b814df5,0x5b91b6e08df1b5b9,0xf3b5b2e3ba47df2b,0x1550a7df55b1867d,0x5b2b1b1b2b55b0e5,0x55b0b880b197df11,0x659014df25b2995b,0x4dfc24df775b0e56,0xd14df555b2e53bc1,0xb906555b5b555b55,0xb0c47df09b116119,0x15511e7df021f1e3,0x7df4b4b21f521f55,0x29570b880b03309f,0x68ff24df5b566592,0x570e53be14df555b,0x5114df21f5521f0e,0xb8b0b8d2dff14df5,0xb0b17bdf468dfeb0,0xb10b248df8beb0be,0xb0e713beb0b89f9,0x1e8df9beb0b91feb,0x7eb0beb8df9beb0b,0xbcb0b0c8df9b373,0xb7b0b624df9b0b3b,0xb324df0b70b0b7e,0x724df9b1e7b124df,0xdf3b70b0b7eb7b3b,0xdf773bc14df3b424,0xb7b7eb7eb0b77e14,0x777b214df9b7b9be,0x224df1e70b70b79b,0x9d2df79f7524df7,0x48df05b5b41f6c5b,0xf5b7715b069df15,0xb9468fadf45b9060,0x3302b442b08adf05,0x81df224df80b80b0,0xb5134df55b534dfc,0x55b5b292975b5b75,0xb5b775bbc5b77656,0x1551648df3b7c2e3,0xc638adfaa7c57c55,0xf9b9a6f0bdfa9b97,0xadf117c88adf78ad,0x53b424df80b80b59,0xdf7c557c55b55b2e,0xf914df29297c9514,0x34df556560e5a14d,0xf3b20f2e3b68f770,0xf520f551551748d,0x7976733748adf442,0xb7789adf79b33633,0xe57b7877924df70,0x520f57570e5d14df,0x2e52929714df20f5,0xbcd2df7f04df7656,0x6b3d3d550a3df775,0x48dfe41df3d6b81f,0xd73d7713d169df18,0x73d0e37768adfaa3,0x9b33633797679adf,0x24df7e41dfd9adf7,0xb7877a24df70b775,0x75f14df73d634df7,0x4df3d773d7024df5,0x65b14df729297981,0xb4e90e7bc0e75b65,0x259910e919948df3,0x4bdf5e935bdf990e,0x3b83b1e582281e5d,0xe93b83b8724df3b8,0x2434dffb5252be50,0xe52fb2fb014df2fb,0xdfa7f634df534df5,0x2e292519911e8ed2,0x1fb9bfb9bfb22525,0x2589b858228289b1,0xfbfb2252e255250e,0xfb2fb2fb2fb3e252,0xb86888b6744df52,0x51e296159695168b,0xfadf9b344df60e29,0xf6c7adf9b332df69,0xe7adf9b3639b544d,0xb53b665582281e5,0xb80b8944df0b80b8,0x26228e5656552253,0x5652fb2fb2fb2fb2,0xa44df844df656556,0x3662e2dff5fb44df,0xb65b656ab60b60b6,0xb06d6776be4df665,0x65b65b6ab6ab6060,0x6154df7676454df6,0xbab6c0b2b0bf6f06,0xab2e06d002b0e62,0x75df609d0f55df01,0x707072e06d00708,0x7671e07700770607,0x10469df3e0600760,0x770500405b05b0,0xabf44df4e0f6adf,0x7354df06005b5b0,0x1e02b00702b2b00f,0x9dfab108b080808b,0x2025b901abdcf056,0xe700f354df695b,0xb06c0ab06c06df6f,0x44df02b06c070605,0xd44df5bfa1df0e0c,0xb054df2b76675bab,0xb5b2b766707702ba,0xf7454df6707702b5,0x9522607700760600,0xf2bbb882b2259969,0x2b0e22b95c2b706d,0xdf2b1c0e2bcd2b99,0xb4df50b2b3b2b916,0xe4df62b55b2b52b0,0xb4df770e2b552b66,0x6cd54df2b6c6c5bc,0xb2b2b5bcd2be54df,0x9b2b2bc54df5b2b5,0x74df2263e2df2b2b,0x4df69f6df186df3,0x88022b54df804df7,0x22912d3df7a6df10,0x64df07751fb64df9,0xb9b6df0764df0e38,0x4df2b4df50b3b3b0,0x964df2b5665775a5,0x4df28fcd4df5d4df,0x1df5b5b7b4df2b66,0x4df45f45f221df22,0x64dfc64df221df46,0x564df364dfa64df2,0x64df775b75bc54df,0x47df5b5b99651f7b,0x83b995b9f3df5b63,0xe27df25b915513b8,0xdf115b0e55b995b2,0x1e55b0b3b3b0b727,0x5b2b0e567e4df65b,0xe3b1b4df775b2b5b,0x5b3e55b53b474df1,0x2e56555b5264df0e,0xb13b2b3b2b0e5116,0xb5b2b51551a7df52,0x87df112b0e52b5b2,0x5b2b52b0b2b3b2bd,0xe568e4df62b55b2b,0x3b3b2bea4df772b2,0xdf2b1e53b674df2b,0xb5b2b5184df55284,0x2b55f74df2b552b5,0x5513e5d6f2bd74df,0x84df5153b2b3b2b,0x4df55b2b5b2b10e5,0x74df2ba74df2b5f7,0xdf53b3b2b3b3b2b9,0xf0e55b2b5b2b5284,0x2bb74df2b1e5e74d,0xb1e51e3b1e5874df,0x4df9e51e3b774df3,0xdf5bc74df5b4e538,0xc84dfdcf061e5364,0x847df0574df11611,0x7df21f155103b3b0,0xe54b21f8b3df0f,0xdf0684df0e3784df,0xf5b570b3b3b0b5f7,0xb56655ba54dffb4d,0xb3b552b78f6d4df2,0xb0e570e53b584df3,0x8b0b8cf884df1e54,0xbbe3df0b568df0b,0xdf0b278dfcb10b8b,0xf594dfeb0b13b7d3,0x294df9b3df0bf98d,0xb0e791f2a4df0beb,0x3733e94df7c44df0,0xfbb8df894df994df,0xdf0b3b0bcb0bab8d,0x70b0b7d84df0b694,0xdf0b0a4dfb94df0b,0x94df1e3bf84dfe84,0x3b70b0b7474df3b7,0x74df3b1a4dfc94df,0x7584df773b774df6,0xfd94df394df70b0b,0xdf77494dfd54df8b,0x1f772a4df0b77464,0x7f94df7a94df1e79,0x561e3b6e2df7e2df,0xdfab10e52e3df565,0x9df5ab669dfab969,0x9dfabe69dfab5527,0x3bcb0e3b0b3b0bb6,0xf5b084df2b0e51e6,0x77ab6e56655bab25,0x7b7b5b55ab5574df,0xfb5b669df5b261df,0x3df5b65b99625b5b,0xb9a9df0e5b2d5bab,0x5f3b0b3b0b8a9df5,0xdf5261df294df5ba,0x4df5b4b4df5b51c4,0x55b5b55665665b3b,0xb2b2b66274df775b,0xf2b6c882b5bdb5b5,0x652b5996fb2b769d,0xb20c9df22b0e9522,0xf2b4c0e2b2d2b992,0x6c5b2b0b3b2bfa9d,0xc4df56c394df2b6c,0x55b2b2b5b4df2b52,0xe2b552b69e4df62b,0xb5b5ba0f174df770,0xdb2b2b564df5b0e2,0xdf108802b6b4df2b,0xadf5b5b90615b869,0x29905b0c3df5b6d1,0x3b0b0330772d5b92,0x5b13f061df5b3b0b,0x4c4df5061df494df,0xb9b4df5bab4df5b5,0x55b6ae4df65b5775,0x5b51f5b2b5b5b2b5,0x885b5b75b75b770e,0xb643f5b969df5bbb,0x5b90e5b226604df5,0xdf5b02adf0e5b71f,0x5b45f3b0b3b0be1a,0xbde4df0b1df594df,0x65beb4df5b525f55,0x55b5b556652b2b1e,0xb9b5b5bb54df775b,0xe4df915513b883b5,0xdffb6994b4df0e2d,0xc4df2262225f344,0xf0e55c4df82adffb,0xb3b3b94adf11d44d,0x3b794df0e3b0b3b0,0xee4df3e55b55b0e5,0x5c64dfab4df782df,0xbcb2df9d4df2b566,0xdf5a54df773c4df2,0xf8c0e1fe1f0555c4,0x404df8c9d3dfb69d,0xf8a9dfbb3dfe1adf,0x7737704bdf6d5e4d,0xb3b0bb5f767f6f06,0xdf994df0bbdbd3b0,0xfc4df5001df0b894,0x974df9c4df574df5,0xd4df5b684df7c4df,0x4df8c4dfb54df5b1,0x66d75e4df7656576,0xb6c02b2b6656d756,0xb5b2b12bc69df102,0x3633500f0642b5b2,0xf02b0e32b0775053,0x2b6c2b0b3b2bf6ad,0x2b58d4df56ca94df,0xb2b5b5b2b2b2d4df,0x52b5be4df2b652b5,0x72b6d2b772b72b76,0xadf7c15511e3b2b7,0x4df3e5a7ccb3dff1,0xb0b1e3b07adf1105,0xb1e53bc94df3b0b3,0xdf5b4df2b5284df2,0xf5be54df582dfed4,0xdfa55f54df5b9d4d,0x2d4df556560e5ce4,0x4dfae2dfb7f2e4df,0xf1bbb885b78f777d,0x5baa92291b5bd69d,0x5f17adf445bc1f1e,0xd94df3b0b3b0b5b4,0xd4df5bee4dfe91df,0x2b5b5b59d4df55be,0x6565a9ba5b0e2b5b,0xdf28f775b9cf0e5b,0x9df1161df6b6b161,0xadf504df1cd3dfe6,0xe749a9dfdb3df02,0x6d76d7336154df76,0xb77e94df70b0c0c,0x4df3b73b774a4df7,0x575784df7a74df0e,0xf775b864df7984df,0x2b6565667747d64d,0x15511e3b666d5757,0x20feb3df12adf20f,0xf77c4df0e3770e54,0x36337754df7627ad,0x3b3b47adf7ac4df3,0xb73b776a4df70b77,0xe5384df184df0e53,0x545e64df775b7570,0xe2df7954df76564e,0x88bb551a3df772b9,0x291ed3df079df1bb,0xf78c4df0e32e7492,0x26227854df7637ad,0xc0c57adf7bc4df2,0xb73b777a4df70b77,0xdf575c74df1e4df3,0x7747751f0e75ba84,0xf77ca3df772b6565,0xdf1211df6b6b211d,0x22adf3d1fd3df179,0xd7330e7aa3dfb3df,0xdf7211df0c0c6d76,0xb779a4df70b77f94,0xf7d74df2e4df3b73,0xb4dfb84df575884d,0x77bb4df75b682df6,0x5a7a7074df7f64df,0xe3b0e76d0e72b656,0xabeb4dfab10e5151,0xab1e5ce4df53b4df,0xb1e59c4dfab0e4df,0xb1a4df4e3b1e51e3,0xdf5e5284df7e51e3,0x64df1bffd4df8b4,0x4dfa3f1e4df9b4df,0xf3e4dfdd4df7e5a6,0xb611df6e52df622d,0x79dfab6611df0b60,0xe55b65b651e3df62,0x4df64454df635560,0xb0b50b3b504bdf5e,0xb3b2ba3ba2b3b0b3,0x3b442a4df0b0b660,0xa55b55c4df5611df,0xdf5f74df2b5ce4df,0xb545484df1b66aa4,0x164df665b2baa2b4,0xba2b0e5b64df445b,0x7c15511e3b6464a2,0x3e5a7c4c3df32adf,0x6adf119f4df1e511,0x5df3b0b3b0b3b52,0x5df5305df2e53b4,0x5df805df5415df3,0x5dfa5105df852dff,0xf1e5715dfa60e581,0x315dfd05df55ef4d,0x8680b8b63bf722df,0xdf96155655168b0b,0x5df69605df262a05,0xf4df655160e56571,0xdfb05df363015dfa,0x553b0b3b0b1e536a,0xf0b3b0b3b0b53b66,0x62e53b3b0b3b505d,0xdf556515df68e565,0x5df882dfe05df705,0xfc5f115df905df00,0x55655615df65205d,0x5dfc05dfff4df656,0xb1b1e8de2df06f21,0x5b5b995b3e21b5b9,0x289b82289b445b52,0x1e25b0e25b225b5b,0xb25b3e25baac15df,0x8b0b86888b625b25,0xb3e3df6379dfab16,0xb560e295b1e2961a,0x39b915df655b9695,0x880b80bf5adf9b36,0xb80b80b8660b822,0x5b3a1df80b8f15df,0xabd15df5b2525df2,0xb5bab125df5bab66,0x25be15dfab225dfa,0xf25b2025df5b2262,0x5df65b25b25bc15d,0x5b69b69b671f9b42,0x7220ee2df5b325df,0x34dfa34df076d5df,0x6df5cbb88bb227b,0xdf299c04df5c15f8,0x26df2b1c1c9225c3,0x3b3b09b9b2b56f1,0x35df1825df355df1,0x175df6035df571f2,0x3e25df09d9d55cd6,0x1dfd55df0d25df0e,0x11dfb25df911df91,0x5dff25df4e0dfcd9,0xf9d235df9dcdcda2,0x35df925dfc25df9b,0x2201c9b1c9bcd1,0x2001072e02209009,0x2e0307070339900e,0x75df6003310455df,0x55df0965df055002,0xdf935df0e30e0308,0x25df735df0311635,0xe307835df0e309,0x97df3df9d079d799,0x299ab15513b883b9,0x7df5b1197c3df2ab,0xd03b3b0555b66f92,0xe56375df69d51159,0x255df9da65df9d0,0xd13ba35df3b3b033,0xd9dc35df1e511519,0x15155b35df635df9,0x3df1b071b7dcf2b0,0xdf50d11e3b72b76f,0xdf687df5b51552a7,0x52b1b1b2b115b8c3,0xf9d5f35df03b3b05,0xf64b59d825df065d,0xdf0330110e56475d,0x5df15111f513bd35,0xb0e5045df0d551f3,0x15001510e5e35df4,0x15107512e050105,0x7f0108df700e3707,0x115010100e31e07e,0x3b0105010105110,0x51513b03b050503b,0x45df2e5151511511,0x55a25dfabf545df4,0x1005000e5645df,0x701100713e05001,0x10331e0307070337,0x3010101100110010,0x113b3033345df30,0x302e3054b03302e3,0x7710703b0708b003,0xcf077eb0115e3df0,0xf077c44df00e377b,0xc010cb037377f7,0xc0770d45df700c,0x5df1a45df133b30c,0xf1b45df1711711a3,0xf1e7345df2e3d35d,0xdfb82dfc45df945d,0xe7e45df771e3b25,0x8bf0dffe2df7e373,0x3df479dffbbf0df8,0xdf9d079d7990fb6e,0x6c3df2999d997dc3,0x9df2b4c4c9ac3df2,0x3b0dbdb2be32df3b,0xf945dfbf0df9d3b0,0xa0f9d1265df1bf0d,0xd445df555df101df,0x59d6575df69d59d9,0x9d9da0f0330cd9d5,0xdf735df0e9d755df,0xe04cdb4cdba0f655,0x9002205009001072,0x3070703399027200,0xf01365df030333e0,0xf6003303119db55d,0xf0d65df05500675d,0xe3c25df9d30335d,0x883b01e307a55df0,0x922ab299ab15513b,0xb7220227544dffb0,0x3ff4adfd44df117f,0x3b03b3b5574adfe,0xd59d1513ba45df3b,0xbfb75df551155119,0xf60e5935dfb55dfc,0x165df5844df6744d,0x825dfdb2dff65df,0x2e015155465df033,0xf00337070107,0x770077005006d005,0x1b65df011331e030,0xf06009dc65df0030,0x302e30740505875d,0xadf7c15511e3b01e,0xaa054df117cccf42,0xaf4df9f4df075adf,0x5795adf746fa07a7,0xe13bb45df3b03b05,0x55f35df5f35df150,0x45435df9df65df9d,0xef4df6562e5a75df,0xb03300e1515ff4df,0xe3df579df1bbb88b,0x5baa5b4492291b7,0x5b7220227915df5b,0xc45df3b03b09b9b7,0xbc35dfb75dfd91df,0xf145df1f65df14b4,0x755df9d545dfe65d,0x44235dfcd235df9d,0x309d9d49b49b6565,0xe31e71155111e703,0xb15513537f3f1e70,0x1513e31e3b1e51e3,0x45df515515115115,0x65df555df1e53530,0xdf551e3f25dfbbfe,0xdf66e353530e5975,0x9df76511df767511,0xdf6767658e3df667,0xdf685adf77677454,0xe53c3bdf36636454,0xb3b0b3b0b50b3b1,0xb0b660b3b3b43b4,0xf5511df3b77e45df,0x75df45b35df5465d,0xf45df15e35df4b5a,0x5245dfab166e80df,0xdf645df4b5975df7,0x6955df135df44655,0x5df77a55df535df6,0x6775df447740e583,0x7786778b66336f73,0x9726279611565511,0x718f677754df60e3,0x3b0b3b0b15515e37,0xb3b0b553b63b655,0x511561151513e33b,0x585df6551e351515,0x5df285df55f04df6,0x51e3085dfe82df48,0x3954df655785df65,0xdf7173b74d0df9e,0xf7cc3df7e04df1e8,0xb11e37a42df7654d,0x4d0df3b4d0df13b3,0x3b4d0df3b4d0df3b,0x1e80df1e80df13e3,0xdf1e3e80df1e80df,0x5dff82df685df385,0x117786778b65e318,0x71e296119e3df677,0x2df677854df60e29,0x822810b815e377c4,0x13e380b80b776867,0x985df17116119d22,0xd2262271e3885df1,0xa85df67232329d29,0x17786778b67e3677,0x6279611ae3df6771,0x3576d677560e3972,0xc0b0c0b10bcb15e,0x13e30c0b0c0b7667,0x11611c85df1095df,0x2e3d85df1195df17,0xdff85df7667e85df,0x1e3b85df092df295,0xb2b7e3677395df67,0xdf5c2b6c2b3b2b92,0x52bf87df51b2b3a7,0x787df112b70f2b2b,0x222b2b5c2bbb882b,0xa5df2bc95df5b2b,0xf2b2a5df0e2b9b2b,0xc6c795df6c5bd95d,0xdf2b5c2b2bdb0df5,0x2b2b5b995df5ca95,0xe22b895df695df5b,0xadf3e25c2280e280,0x230e270f2250e2d7,0x81e2821e855adf0e,0xc9b1e21e8b95df6e,0xe5c2b5c5c2b9b5c5,0x2dbf2e2014df1e21,0x1a5df2b1e2e95df2,0x5df9b3a5df9b2b9b,0xf2df2b4a5df2b82,0xf010508df12e0900,0x208df4b00508f7d,0xa1f002f7df1f7df0,0x1010110220012e0,0x80e20101015e0101,0xf7adf3e27d2280e2,0x3bdfbfadf1e250e2,0x2233adf23adf1e22,0x80801e2021080a1f,0xe280e0ea5df08080,0x1107d17d19b17d11,0x4df9b0b5df9b9e20,0x8b8b001100110a5,0xb818b8b0378df8b1,0xdb8df8b700b0df8,0x2e8df8b8b078b8b,0xfb9f8b02a8df8b8b,0x8b8b0fb5df8b0b9,0xb08b8b0eb0e8b88b,0xdf8b08b8b0721df8,0xb8eb5df8cb880ab5,0xcb9b0b0b9b8b5dfe,0xfcf09b5dfcbcb5df,0xbb5dfeb80b89b0cb,0x9b0eb807b5df8eb8,0xfcf009b0b00b9b0b,0xe01f2df0fcfdb5df,0xa8adf04010589df2,0xf004d9df2b090070,0xe0df8c5df6e0d0ad,0xf04b2df05b202005,0xe02b002b009bac5d,0x89df0e280e280e20,0xe2b8adf3e210e26,0x1adf228d9df225,0x808080801e202808,0xf9b1e280e06c5df0,0x5df2b9b5e0df7c5d,0x201c1c02b5e0df9c,0x1c02b9bbc5df2b9e,0x6e231e202b1c009b,0x30e296e2aa6df220,0xf3e2f26df3e286e2,0xec5dfae893e2936d,0xf9b34ffc5df9b1e8,0xfcc5df34f1d5df34,0x5df9bdc5df1c1c34,0xf9b1c9bc54df9b2d,0x2df1c1c0d5df925d,0x92b921295922b23f,0x7df5c2b16c2b3b2b,0x7df51b2b512b2b3a,0x487df110e2b52b09,0xe22b95c2bbb882b,0xb9b2bb16df2b992b,0x6c5b506df2b1c0e2,0x2b2ba2f5c6c8d5df,0xbd5df5ccd5df2b5c,0xc5df5b2b5b2b2b5b,0x22bad5df2b9d5dfc,0xd5df21211be5df20,0xdf103b3b0c37df07,0x115c5c408df5c7e5,0x58b3dfaf7df54b4b,0xf0e33e5df070f21f,0xbb88bbee7df02e5d,0xfc16df9b92291c1c,0x2bc4f226df2b9b15,0xdfb11dfb11df5c5c,0x1c5c1c5cb11df0e5,0xf4b21f114df6e5df,0xdfdc5df1e5df4b21,0x2df5e5dfa25df4e5,0x5df8768dfbb8b84f,0x8df0f5df188bbb6b,0x5df8152fb95df857,0xf8fb8df9b7804fdf,0xc5df80eeb79b9b3d,0xf5df3833af5df1c6,0xb98dfc98df3f5df4,0xdfbb52fbb1f5dfbb,0x9bbbbb7b5df88de5,0x5dfbb7f5dfbb9bbb,0x5df9beb88eb0e8ce,0xf8f5df52f9b52f5f,0xdf1c1c52f8d5df52,0x4df9bcf5df89b0e5,0xbebdf5df8ebeb821,0xeb82f5dfeb292dfe,0xf9b9f5df9bec5df8,0xfb25df9b1c9bd54d,0x2df1cbf5df1c6f5d,0x5c3e282825f2df6f,0x89df2299df2215c2,0xdf2d89df27c2cc29,0x1e280f5df24e8889,0x5df5c2b2b5ce36df,0xf3dfd16df9b1e27e,0x1c906df95c5c99ba,0xe2314df27d5df1c,0x828022a06df392df,0x5df2789dfa06df20,0x6df29b36df954fe9,0xf3231c20e964f2d0,0xe98290df854fc06d,0x290df864f9290df1,0xf290df8290df85b8,0x1e9290df81c82f5d,0x5b64f54fe06df54f,0xc1c54f5b54ff06df,0x2e9236df991e5df1,0x6df5b0e20e9c36df,0xdf1c1c64f5b64f01,0x828f2df5b1c5bc25,0xc0e242f2889df202,0x2bc285f2a0adf231,0xf5df2e8280e21c0e,0xc716df5c883f5df4,0x2e5df216df7d5df5,0x2414df3e29c06df2,0xb1e2c06df492df0e,0x1c99ba34dfe16df9,0xd25df316df22902f,0xb2989df282822b2b,0xdf22d259b29b5e2a,0x9b3e828a0adf2e8a,0xcd16df9b9bb26df8,0xe299b3e29b0e29b5,0x2b0e2d06df592df1,0xb99bcd9035df9b2b,0x3b3b0ba34df9b1c9,0xce6bdf5ce36df10b,0xdf501f036df515c5,0x5255cc634bdf6b26,0xc262dbadf6d16df2,0xdf117c5df3c3c55c,0xf8bb8bbf0ff0fb0a,0xe9b5c9b5cf0f5f5d,0x36df3c2929cccc0,0xc5dfe06df692df3c,0xdf2bccc26df5c5cf,0x15f1c1ccc2bcc726,0xb12bb89df102b6c0,0x3920272bc8adf742,0xe32b02b2b9092323,0x82b6c5bd0adf02b0,0x26df2b6c6f5df8bb,0x36df3e0df2b2b5c4,0xb2b292b922b295b3,0xdf2b0d5df5b2b5b2,0x1e2bf16df2b9b626,0x7d0df2b2b1c2b02f,0xa15c5c17d0df3b3b,0xc7c5cb3dfd8adf5a,0xc5df70f70fb06df7,0xdf7d0dfe0adf119,0xdf8f5df8bb8bb7d,0x36df0e2b5c2b5c7d,0x2929a7ca7c514df4,0xf826df1d5dff06df,0x5df9b726df9be54d,0xdfc3f926df5c5c00,0x3b3b0bc4f1c1c326,0xaa51a5dfc89df50b,0xa0f116df2d2d5665,0xff0adf77bc5dfa0f,0x8f0dfcd8f0df8f0d,0xf5df8bb8bbf0ff0f,0x6dfcdc26df8f0df9,0x5c306df5c9d5df82,0xd5dfdd5df5c726df,0xa2da2dcdcdfd5dfe,0x5df016df29a92a29,0xdfcd0e2b9b2b9b2d,0xf2dff16df9b9b135,0x28256f1c1c526dfa,0x8adf0e212d89df28,0xdf1c21c3e24c272e,0xe8af5df1c82801a,0xe5df1c2e8ff5df1c,0x4df28e5df1c1c5c3,0xe291c2e21c40e261,0xdf9b1c9be25df1c2,0x2202f91c92b2be75,0xc11f0df3b3b1f0df,0xb3dff8adf54415c5,0xdf0e31c1c4c20f5e,0x1c21c211adf1c216,0x1adf1c416df23233,0xb1c1c1f0df1f0df3,0xc81c8bb8006df1cb,0x1c5c0e1c5ccd5df5,0xf420f714df536df,0x21c29291c91c1c42,0xb1ccd1c9bf25df1c,0xf1c185df1c085df9,0xb1c026df1c2b9f2d,0xc1c3a3df1c2a3df2,0xff89df10b3b3b0b1,0x4c80f56654413a5d,0xdf1c316df0e31c1c,0xdf232331c21c221a,0xfe01df41adf1c516,0xb1c1ce01dfcde01d,0xc81c8bb8106df1cb,0xe5df1c1c5c4e5df1,0xc1c480f480fcdcd9,0xb1c9b21c29291c91,0x3df2b1c2b1ccd1c9,0xf6b6bbd0df9b9bfa,0x14a5df099df1bd0d,0x3d7fb3df09adf7aa,0xf1c616df1c331c4c,0x5df1c0ebd0df51ad,0x8206df1cbb1c1cbf,0xad5df926df81c8bb,0x5df1c1c5c5e5df1c,0xda3d814df636dfae,0x21c29291c91c1ca3,0xb1c2bb85df9b1c9b,0xf3e22b2b1c02f1c2,0x292255e257e2199d,0x5df2e81e2825e81e,0x1e29bcccc9b1e8cf,0xccbd5dfcc436dfcc,0xb2926e5dfcc536df,0x2cd9bcd9bcd9bcd9,0xe2136df22ac2df3e,0xdf16f636df336df1,0x296e2299df3e2bf2,0xe2828aa6e81e230e,0x36df1b1e8df5df81,0x1b1e22baa2b9b1b0,0x5df2e22baa2b4b44,0x2b292235df449bc1,0xb2b1e2a36df2a2ba,0xdf12b8b6c82b87b8,0xf6a5df2b399df246,0xdf52b39292939157,0xf0c3df2b19adf446,0x2b31c22b0e959a0d,0x7b57f01adf346df3,0x95b0df1e97b5b0df,0x2b7b5b0df7b9a0df,0x146df5b0df2b6c7b,0x7f1e95b0df7b1c7b,0x2b9a0df57f546df5,0xf2b57f946df746df,0x46df1c1c57ff36d,0xb9a0df846df2bbe9,0xb335df1c1c9a0df2,0xfdf2df2b1c646df2,0xdf3b3b8d0dfef2d,0x29adf5aa15c5c18d,0xf90e7c155c54c3df,0x8d0df60adf11f46d,0x456df8bb8bb8d0df,0x5c356df2e5c8d0df,0xa914df066df356df,0xdf952dfa7c2a27ca,0x4dff56df256df656,0x105df9bb56df9b06,0xdfe56df956df5c5c,0xe280e280e288f822,0x239adf3e210e25c0,0x230e290e250e250e,0x81e2821e870adf0e,0xb5c2e21e8556df6e,0xdf1e25e5c9b5c5c9,0x6df22792df2e2a14,0xdf9ba56df9b1e275,0x35df9bc56df9bf54,0xc02dfd56df856df4,0xdf50b3b3b0bff2df,0xd5665665da5df699,0xf77366df90e2d55c,0xf151dfcd0b0b30ad,0xd66df8bb8bbf0ff0,0x76dfcdb76df151df,0x6dff66dfcc866dfa,0xdf966dfcc676df07,0x622daa66b66dfa66,0x66df176dfbaf62d2,0xdfcd164df9bcd9b6,0xdf9b9b535dfcd164,0x2dfc22df976df576,0x9df0e280e280e263,0x290e2cd3e210e279,0xdf0e230e290e250e,0xdf6e81e2821e840a,0xbcccc9b1e21e8e66,0xc766dfcc476dfcc9,0x1e2c66dfcc776dfc,0x76df22892df2e2cd,0xcd9bcd9bcd9b1e22,0xaf876df376dfcd9b,0x88c0df20e1003df1,0xf21127d128c0df82,0xf7c3df2f27df686d,0x4f2337df886df2d0,0xe200e901e9586dfb,0x19313199a6df6e90,0xc0df8f2f8d0f17d8,0x6df8c0df88c0df88,0x7d17d18c0df81148,0x86dfd0f1e17d17d1,0xdf11d0f264dfd0f9,0x2103df11786df635,0x2f08df1b496df22b,0xf017df2b386df21b,0xdf17c0df3b3b7c0d,0x517d7d4a7df7dd86,0x2b58c3df297df511,0xdf08805b5b2b1b1b,0x5df299286df7de86,0x2d3dfbb6df792269,0xc0df7c0df0330117,0xf0e7d7c0dfa86df7,0xd5d7d1e86df1cb0d,0x5b15bcc5dfb86df5,0x202364dfc86df1,0x508df13e09002021,0xb050bf7df0331100,0x331e030ce7df04,0x30101010101100e2,0xf396df0e30113300,0xf08b00301e30dc5d,0xfa96df108b03b0c0,0xe311ea5df0778d,0xf077bcf01c8df9b7,0xf04e8dff96df6c5d,0x3eb3d88dfd96df86,0x3a6df8010b96df0,0x6df0709b0596dfbb,0x6df81383696df00a,0xe96df1486dfeb14a,0xe3a86df11a6df171,0xeb8c96dfeb79b871,0x6df72e3eb3ec5df8,0x203df6e3464df72a,0xdf0e211213e28282,0xdf2f99df2d0f2c99,0xf208080e020f2b99,0xdcc6df7d3e28a96d,0x27d2e200d86df7d7,0x6df7ef3dfcb6df79,0x86df872dffb6df8a,0xf211e2ba6df03303,0x6df2190df828190d,0xdf29ac6df9d2f2ba,0xdfac3df22c9dfda6,0xf29c9df0b6df2aa0,0xdf8d2f0e9ca6df48,0x8190df9099098190,0x90df8190df8190df,0x84c8c96df190df81,0xf0e97c6df99190df,0xfaa0dfd2fea6dfd2,0xfb86dfd2f1b6dfd2,0xe21e9396df4c4cd2,0xb6dfaa0df9393990,0xaa0df564dfaa0df2,0x4cfa6df735df4c4c,0x99df28282303df4c,0xffadf5d9df231f2b,0xf0e2e2f21d9df0e2,0x2080805b1e25d9d,0xdf18b6df18d96df0,0xf31f31f586df2386,0xfdb6df72e292ca6d,0xca6df0330227704d,0x664df3b6df4c4e2,0xe2ab2c99df282820,0xd9df2a9adf257275,0x96df9b0e02080f21,0x1686df289b0e8087,0xda6df3e29b1cb6df,0xb1c6df9b002271e2,0x3b3b0b0330704df9,0xdf6bdf7dcc6df10b,0xdf252566511517d7,0x5d0f2620cadf6cb6,0xdf58f0badf7c5df5,0x80f2ff2f3c3c2d9,0x1717d7df2fe96df8,0xc5dfea6df29290e7,0xf5c6df0e13c13cf,0xd3dfd0f2c6dfd0fd,0x3310e99df3e03302,0x29002027099adf0,0x2b00feadf4009002,0xc6df333e0304d9df,0x2001eb6df0786df8,0xd5dffa6df290920,0x3033070c6df00e30,0x1b2f99df2828201e,0xf3e267f2a9adf0e2,0x28d9df5d9df25d9d,0x96df896df0e0203d,0x6df28f96df0e8089,0xf1fb6df1e9fe9f88,0xb6df2e20b6dff86d,0x964df3c6df45e290,0xe0223f4df71c6df7,0xdf3b3b1c0df0330,0xb9adf50e17d7d11c,0x6d9dfaa9c5df5ccf,0xbdfafb6df2f46df2,0xf1e9df5b6df2a221,0xdf1c0df7c7c2e9d,0x1c0df1a6df80801c,0xf7de86df17d17d7d,0xf91d5df1b6dfe86d,0x7c2256df29294b6d,0xf7a64df4c6df17c1,0x33011205df72c6d,0xdf1a9df50b3b3b0b,0xfbc5df56657750b5,0x3b6dfa33bdfa3c6d,0x366df29d9df7d9df,0xf26272bdf61c6df2,0x2dbe9dfae9df7b6d,0xf51f7f0df7f0df2d,0xdf808045f45f7f0d,0x6df9c6df7f0df2a6,0xf4c6df51f5c6df98,0xc6df7d5a6df1c86d,0x96df196df096df12,0xb6df92d5df2b6df2,0x2d72d2666df29296,0xdf51fb64df751f77,0x33077835df51fb64,0xf2235e214e282e20,0x92e255bdf2e2e4bd,0xa6df6e81e2021881,0xd19b17d129288114,0x26c6df2e21e17d17,0x4df9b9c6df9b237e,0x8c6df935df119bc6,0x280e280e2403df11,0xc9adf3e210e27d0e,0xf0e200bdf0e250e2,0x188130e230e2fc9d,0x23e31e878871e282,0x37d17d1717d17d2e,0x7235e2fc6df2e21e,0xe25e3e64df70d6df,0xe23a9df0e280e280,0xf0e290e251f3e210,0x30e2ec9df0e210bd,0x8871e282188130e2,0x11d6df2e23e31e87,0xd6df14d6df171d0f,0xd6df2251f1e21e32,0xe351f751f7235e23,0xa9df0e280e280e25,0xe2e9adf3e210e25,0xe290e2ffadf0e25,0x782e282188130e23,0xdf2e2123e31e8788,0xd6df171ad6df15d6,0xf0e2721e36d6df1b,0xf0e29d6df0e2b14d,0xf72230e230e2992d,0x2825e3f64df7cd6d,0x2dd6df2128d6df28,0x2329d6df2fd6df27,0x5f0df8715f0df813,0x3e385f0df85f0df7,0xf10e6df171ed6df1,0xdf71e6df71e37d6d,0x8b080808b05e3074,0x5df06a9dfee6df10,0x5099202990124f2b,0xdc3df0f9adf0f6df,0xfe6df3034c20575f,0x7b07b09908d9df,0x7b07b07b07b09009,0xce6dfde6dfa01df0,0x1e9a01df0a01df00,0x4f75f24f1f6df24f,0xc0ae6df24f3f6df2,0xe9be6df04c5f6df4,0x5f4f6df75f01e905,0x5f4c4c75f0174df7,0xc7f4c4c2f6df007,0xf8b8b030f8b8b110,0xf8b70eb8b8b00a8d,0xf8b8b078b8b02c8d,0xb0978df8b8b05e8d,0x18b18b8b103b3b8,0xf8b08b8b0ff6df8b,0x7df8b08b8b0007d,0xf1bb13b8b08b8b01,0x30f130f13b10b130,0xf6df3b0b0b3b0110,0x3b0110bba92dfbbd,0xf6df1001100b3b0b,0xb2b22b2b603df01e,0xb6a7df70f2b6c2b3,0x2b2b52b397df51b2,0xb7b2bd77df112b5c,0xc07df5b2b7c2b6c2,0xb2ba07df2b992b2b,0x7df2bb07df0e2bd,0xf70f6c507df6c5b9,0x7df2bfb2b2bca0d,0xb2b2b5b707df70f8,0x2002b607df286df5,0xf7df010608df12e0,0x7d008e7df04b050c,0x1010110011012e0,0x8b7b0101015e0101,0xb8bebeb7b868dfeb,0xdfeb77b0e130febe,0xebeb7b73beb7b3c8,0x478dfebeb7b6e8df,0x1678dfeb3131eb7b,0x5df0eeb7b130f30f,0xce3dfc17df3b7b8b,0xf6bfe17dfb17df3b,0x11ebeb110e7ba17d,0x30f130f13b13b1eb,0xeb7b127dfeb7b1e1,0xbeb7b227dfeb7b3b,0x3b486dfeb11eb7be,0x113b474df3bf17df,0x27df1d17dfa35df,0x5b6c0803df903df1,0x75b2aadf711ad5b0,0x5b94930bdf45b909,0xfadf45b2b779df0,0x5b0330b79df2b5b4,0xdf8de0df85bde0df,0xd15b15b1de0dfd17,0xf5b295b137df5b1a,0x6df0e5b295b9537d,0xc5b115b5b27df578,0xd0b3b3b0b5b115bf,0xc79dfaa2d5661e52,0xd96982bdf62d92d9,0xf772d599df499df2,0x3b81e3b53b3ba99d,0x513e52d53bf17df8,0x55817df717df510e,0x1b9637df1b291b1b,0xb55b0e5986df2d29,0x11a27df55b35df55,0xe180f0b3b3b0b66f,0x1e79df4480f56650,0x180f331331919133,0x3b113b53b3b2a9df,0x80f17b1811427df1,0x4b55917df1e153e1,0x1d6df1212919114b,0x10b3df115b150e15,0xe13d4f0df6b6b3d1,0xdfaa3d73d3aadf70,0x3313319191331f79,0xf4f0df3d4a9df13d,0xf0df11027df14f0d,0x3d17b1811527df14,0x111b1b3d237df5e1,0xf1155d6df1212919,0xe90e1fc0e15bc85d,0xdf2e959952e90e21,0x3b223b85e51e9089,0xb8127df3b83b83b8,0xe96e512212e53b83,0xcfdb637df2db5e50,0x3df2db2037dfdb24,0xf2af237df137df7c,0x9df6e90e21e9a03d,0xc81b1e9289df9918,0xb85b85a0df843f8d,0x8af0df22af0df881,0xdf84b8227dfaf0df,0xe1b01f1b01f1baf0,0xb4b1b4b1b1b12212,0x2637df25b5b1b1b5,0xdf4b4b43fd15df5b,0x5b1b5b1b5b0e9c35,0x21e8b4f25b2437df,0xdb12556652e29252,0x2885ab77dbabdbab,0x53e256651e28cb82,0x1e252557df5357df,0xdb2db2db2db252db,0x50e28b3b1e88b3b2,0xdb159590e5151e29,0xbfdb40bdfabf47df,0xb157dfdba59dfab2,0xb1e5c59dfab3db3a,0xb83b83b1e5822853,0x1e253b83b8757df3,0x657df2e5457df9e5,0x2db2db2db2db2525,0x2df957df857df5e5,0x2b3b2b311f03df01,0xb5b2baa7df4b2b4b,0x1b2b0e152b4b55b2,0x2b5b2b4b2b02b4b0,0xf12b114b2b4b2b5b,0xe4bb57df02b1d57d,0xe4b2b12b18b1df0,0x8df12e0fc000e2b,0x10504b04b04b07,0x101010105d12e0fc,0x101013e01100110,0x704b05b05b043e,0x4b4e0d49df001101,0xb5b0e0ad01067df0,0xb05f001004b4b005,0xf4b8b080808b1e02,0x95b2025b90ad067d,0x54bdcf06aadf4b50,0x106c0fcb57df00e1,0x4b06c06c05b06c0,0x9a1df0e0a57df02b,0x14b1ad1ad15b1ad1,0x57df5b05d15d102b,0x102b5b5b2bc2f5bc,0x1001102b4b4b2b01,0xbcf6df05f01e57df,0x6dfaf6df968df4b8,0x30f577df4b8b4bbf,0xdf1a8df4beb507df,0xb73beb4bb95df795,0x7d3df3d3df4c8df4,0xdf1a57df4b0e173b,0xdfb67df4b3133177,0x77df30f1d68dfe68,0x7df767df30f130f4,0xdf3b567df9b5dfe6,0xb967df3bde3dff67,0x30f10e3b667df4b4,0xdf3b13b30f130f1,0x30f11577df4b11cc,0xf077df3b15d15d11,0xf4b4bc67df3bc14d,0xa86df11d67df8d5d,0x674df3b377df4b3b,0x4bd35df113b774df,0x5b213df4b1277df1,0x92b1b1b20e1b7b7b,0x1b5bc95df5b2b1b9,0x1b1b5b1b5b0e1b5b,0xb307df1bdc3b1b3b,0x52b2b11b1b14b4b1,0x1b51b1b151b497df,0xe1bbb1df0e1b4b11,0x1b05b1b2b2b1b4b1,0xb907df3111b1b0dc,0xd3df1b8c1bd95df1,0x2b1b57df02b111b8,0x4bdc1bdc3b1b74f1,0xdf1b1b14b4bb67df,0xab1df1b1b51b1f97,0xbe97df4b1b1b11b1,0x7df55b1b887df0e1,0x1b2b2b51b1151b69,0xc2b6c880e2b874df,0x191222b52b5992b7,0x2b992b21c9df22b9,0xb4c0e2bdb2b1b9df,0x5b2b6c3b2b949df2,0xf2b70f16cc67df6c,0xdf70f2b52b16a7d,0xf5a7df2bfb2b2b46,0xb52b797df51b2b70,0xbf77dfae6df110e2,0xdfb86df5b0e2b5b5,0x2b7c5b08802be77,0xdf5b2b72adf5b1b9,0xf25b2995b901b6a5,0x1175bee9df79e95d,0xb3bee0df3b5b0330,0xee0dfd67dfee0df5,0xb55b17a7df5ba1f1,0xb18a0dfa1f5ba1f5,0x997df5115d5d5b15,0x1ba97df1b5b2b55b,0xe5b7d5bf36df2b5b,0x885b5b187df5b110,0x22bc07df5b2b0e1b,0xe1b5b1b5b90e1b2,0x3b1b1b5b1b5b1b5b,0x1b1b11b11b1b4b4b,0xe2b1b4b1e1b9b1df,0x15b11b1b555b1b51,0xb0b3b1b0b5b1b1b1,0x1b0a5df1ba07df51,0x4b3e50e3df62b0e5,0xb1b1b3b3b51b4b1b,0x10e5111f1e53b4b3,0x5b54b551b511f1b5,0xb0e52b53c5df1b1b,0x4b113e54b5e74df2,0x58a7df0b880b1b11,0x922995df299707df,0x21bf47dfdb2b5665,0x55539dfdb1b222b2,0x1e3bc49df77c57df,0x510e511e53b077df,0x8a7df5457df357df,0xf0e55b0e59a7df55,0x2b555b5bd5dff77d,0x3df11897df2b1b1b,0xb5b2b42b02b4b08c,0x35ad02b72b4b75b2,0xb0e32b00e1013313,0xb2b4b3b2bd49df02,0x7df2b4b12b1df0e4,0x442b12b12b52b1aa,0x4b2b54b52b5b5b2b,0x5b2b112b1b2b112b,0x9222b2992baa1b88,0x45b82f2e1b5b1b5b,0xb4b4b3b1b1b5b1b4,0xb1a1ba1b4b1df0e1,0xe2b1b2b5b441b11,0x5b0e1b5b51b55b1b,0x5a0b3b1b0b1b115b,0xb60e51b1a5df1b2d,0x1b774b3e51e3df62,0xb1b3b3b1b1b3b3b5,0xa5511f1e53b4b3b1,0xf1b510e5155ba7df,0x5df1b1be77df5411,0x2e5766df1b1b5b9d,0xb554b52b5f74df2b,0xbdc1b114b1b4b1b4,0xdf1bb07df141b6b1,0x117dd3df1b71b2a5,0xc11b1331d57df12b,0xdf1dc11177df1dcf,0x1410d13b13b11877,0x15b15115d2e15d1e,0x6df1dc6df11287df,0x75df115b74df1bec,0xb88bb111b11512bf,0x7ed3df4b7922914b,0x21267df12b1330e1,0xdf11e49df11b2212,0x3b13b11a77df1991,0x17d0e15b5e1410d1,0xb885df115c74df4b,0x40b3b3b0b111b112,0x6654b3a5df4b80f1,0x1367df12b1330e15,0x3b5f49df11b33133,0xb13b11b77df13b11,0xe151e15d1e141513,0x52d6df115b467df1,0xc111b112b150e10e,0x5df1b3d1a1b6b1bd,0xb117fd3df1b71b4a,0xc11b13313e57df12,0xc11277df1dc1bdcf,0xd13b13b11c77df1d,0x5115d2e15d1e1a10,0x387df15bad5df1b1,0xf1b7d6df16d6df11,0xe12bd85df115d74d,0x1b0e3b1b3b0e11b0,0xdf1b607df5ba7df5,0x2e54d3df2e51b895,0x51e3b1e51b4b1b4b,0xf3b3b1b1b3b53b1e,0x1511f9e51e3b377d,0x5ca7df5511f511e5,0x866df1b1b087df4e,0x55c86df4b4b187df,0xb4be35df2e5f74df,0xb2b1b2b1b2b1b4b1,0x2b34e52b1b51b2b1,0x3bc01df3b5b1b2b4,0xaa2c2baa2b53b3b5,0x3b44577dfc01df3b,0x2b55b8a7df5c01df,0x45b356dfaa5b2baa,0x2b5ba7dfa5e86df4,0x5305df55a55284df,0xa2ba2b0e5f35df54,0xb3b2f0dfa5d45da4,0xba95df4b807df4b3,0xd4b0e155d3df4b54,0x4b5de97df4b15d15,0xf5df97df4b15d15d,0x2f0df3b2f0dfd6bd,0xb442f0df53b3b53b,0xb110e5d3b115d5d3,0xf5d14df9a7df55d3,0xd115dcd5df445a7d,0xf5ca7df455d115d5,0xd15d15384df184d,0xd51111f5d55045df,0xd4313df415d145d0,0x5515d4a3df415d15,0x1b5b2e2921b221e8,0x5b121b1b991b1b5b,0x1e284b8220e81b44,0x2443e21baa9b1b1b,0x5b21b5b225b1e21b,0x28b1b1e88b5b25b2,0x1b55b11b1e295b0e,0xb51b3e3df5b7aadf,0x7df5b11b91b91b51,0xb549df1b35b31b4b,0xf843f8220e8dc881,0x451df81b85b85a0d,0x1b451df84b87b7df,0xf1b01f01f1b5b1e2,0x8b7df1b1b961df01,0x9b7df4b1b1b01f1b,0x25b25b25b4b01f1b,0xb1b1b5b25b25b21b,0xb5b145df4b4b43f5,0xd660b3b1b0b1b5b1,0x1b60e51bda5df1b2,0x1b774b18e51e3df6,0xb3b3b1b3b550b3b5,0x5dc7df53b4b3b1b1,0x556bd7df655717df,0xf1b55ad7dfa5511f,0x455653d7df61e511,0x66df1b1b3c7df4b5,0x4b55ab51b51b0e59,0x83b81b8b3b1b4b1b,0x417df53d7df58b1b,0x4e591b2aa5df21b9,0xb31bbb7df4b14e51,0xb53b0e5349df1b34,0x1b1b3b1e51e3b553,0xe51e3beb7df3b3b,0x8e5817df0e5ec7df,0xdf0e511f0e50d7df,0xdf1e5db7df0e56d7,0xc7dfdd5df1b1b2c7,0xb4b5e5096df4b4b4,0x7df0b3b1b0b1b4b1,0x611f51bba5df1b51,0x4e5a11f1b56d3df6,0xf53b0b3b0b1b444b,0x3ba3ba0b523f6611,0xb23f63b623f0b3b,0x23f3b44fb7df0b3b,0xed5dfaa6c7df5665,0x4d7df69c7df8c7df,0xb66dfa66df132df6,0x1f55196df44ac7df,0x4df11f6484df6551,0xe5245df65611f548,0xd7df62d7df4a4a40,0x3b23fcaf6d22df49,0xfcc7df617df23f3b,0x11f11f51c7dfca5d,0xdfab7df5511f11f5,0x3b23f5c7df84f5d7,0x3b23f53b3b53b23f,0xf3b0c7df23f3b23f,0xf511f11f523f3b23,0xd5dfd8f1d7df7c7d,0xdf87f7d7dfbc7dff,0x511f511f511f5296,0x2df8d7dffc7df11f,0x3b0108b0413df11,0x1ea5df011eb00e31,0xdf0115e3df011701,0x1031311d4f011a57,0xf04e7df01107e7df,0x4b0705e7df0fd7d,0xe3139e133b30e7df,0x7df7e14df6e7df72,0xb71e30e5df4b4b3e,0x3345df2e3584df74,0xdf88fe0df513df2e,0x121f19904c4cfe0,0xb92291912b5df21f,0xc2bdb6e3df2b9dfd,0x9c98fab9df4b9df9,0xb03b0fbfb939df2b,0xdf3e7dffe0df21f3,0xb4cfb70f170f1fe0,0x21fef7df54b4b4cf,0x21f0e321f05c21f5,0x1f21fbe7dfbe6df0,0x396df21f21f4b4b2,0xfae7df445df9e7df,0x613d]) b3z b6t b6u rfl (by decide+kernel)
def b5j:=[i1::b1j,i1::b0X,i1::b0P,i1::b0Y,i1::b0N,i1::a8O,b2e,fG::a6g,dO::a6g,b2f,b1Q,b05,aL::a6h,a7x,b1X,a7B,b1O,b02,b2i,b1m,b1y,b1x,b1l,b1z,b1p,b1q,b0U,b2j,b1u,a6o,a7a,b0x,a7D,b0y,a7l,a7r,d2::eM::a1m,b2l,d2::c8::rM::I1,b2g,b25,b1b,b1i,b2M,b03,b2X,b13,b08,b26,b1g,d2::c8::iW::a1v,d2::c8::g7::a1w,d2::c8::g7::a1v,d2::c8::g7::a1o,d2::c8::a9h,d2::c8::g7::a1H,d2::c8::g7::a2z,d2::c8::g7::a1I,b1K,d2::b0B,b1n,d2::c8::y6::a1o,d2::c8::a9i,d2::c8::i9::a1w,d2::c8::i9::a1v,d2::c8::i9::a1o,d2::c8::a9j,b14,a8J,d2::c8::c9::Z7,b1C,b09,b15,d2::c8::c9::jD::xT,b29,d2::c8::c9::lZ::xT,d2::c8::c9::k1::I7,b16,b1k,d2::c8::c9::dF::I7,b27,b1A,d2::c8::c9::a3w,d2::c8::b0K,d2::c8::c9::h0::N6,d2::c8::c9::a5K,d2::c8::c9::gZ::xT,[d2,c8,c9,b0,jL,b6,d0],b1P,b1L,b06,b01,b17,b1v,b24,b1R,b2N,b1r,d2::c8::a4E,d2::c8::c9::b0::h4::xZ,d2::c8::c9::a31,d2::c8::c9::b0::h4::B2,d2::c8::c9::b0::h4::yG,d2::c8::c9::b0::y5::xX,b18,b1M,d2::c8::c9::b0::z5::xX,b23,b19,d2::c8::c9::a3B,d2::c8::b0J,d2::c8::c9::a4P,d2::c8::c9::a35,b2O,d2::c8::c9::b0::i3::yX,d2::c8::c9::b0::i3::xW,d2::c8::c9::b0::i3::A8,d2::c8::c9::b0::i3::yD,d2::c8::c9::b0::i3::zF,d2::c8::c9::b0::i3::xV,d2::c8::c9::b0::I0,[d2,c8,c9,b0,kA,b6,d0],[d2,c8,c9,b0,fV,b6,d0],[d2,c8,c9,b0,uO,b6,d0],[d2,c8,c9,b0,uP,b6,d0],[d2,c8,c9,b0,b6,kB,d0],d2::c8::c9::a0g,b3b,d2::a9d,b1D,d2::b0C,b2h,[d2,c8,c9,b0,b6,aT,f1,d0],b1B,b07,[d2,c8,c9,b0,b6,f1,i7,d0],[d2,c8,c9,b0,b6,f1,dZ,d0],d2::c8::c9::b0::b6::zK,[d2,c8,c9,b0,b6,f1,aU,d0],[d2,c8,c9,b0,b6,f1,d0,bD],[d2,c8,c9,b0,b6,f1,d0,w3],[d2,c8,c9,b0,b6,f1,d0,g3],[d2,c8,c9,b0,b6,f1,d0,fW],[d2,c8,c9,b0,b6,cJ,i7,d0],d2::b0L,d2::b0D,d2::b0E,[d2,c8,c9,b0,b6,i7,e9,d0],[d2,c8,c9,b0,b6,i7,d0,j2],[d2,c8,c9,b0,b6,i7,d0,w3],[d2,c8,c9,b0,b6,i7,d0,g3],b2k,[d2,c8,c9,b0,b6,aM,e9,d0],b2m,b1G,[d2,c8,c9,b0,b6,e9,aU,d0],[d2,c8,c9,b0,b6,e9,eA,d0],[d2,c8,c9,b0,b6,e9,d0,j2],[d2,c8,c9,b0,b6,e9,d0,bD],[d2,c8,c9,b0,b6,e9,d0,g3],[d2,c8,c9,b0,b6,e9,d0,hH],b1H,d2::c8::a4Q,b1U,a6N,b2n,b2P,b28,a6j]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7u:LevelN true b3w 8 b5j:=levelStep_fast (nl:=2432) (nx:=b6v) (decHints b3A 13579 [0x220100900331e0,0x101010110212001,0xd81df30333e0301,0xe30110101608df01,0x6df04b050ff7df02,0xe31e5df21f3004,0x9229570b880b0303,0x221157dfdb05665,0xfdadfc57df1db122,0x3b03b055a39df96f,0xf515151553b6e7df,0x1f1e575657df557d,0xf56e5dfbe7df0e52,0x3df4b4bdf7df5521,0xa13df008df03308b,0xd0010101010331e0,0x1100100fc00100a,0x8df010331e030110,0x4b4b00e30010170,0xe3fc303303054b0,0xb9b922944bb88bb0,0xb05baa5b4b7e3df4,0x15b12202214b7df5,0xb11e4b3b03b01b1b,0xe4b21f41b41b4b14,0x4be15df54b54b5c0,0x3301b1b4b4b545df,0xf4b2d570b3b3b0b0,0x3df64b60e54b0b5d,0xb7df4b04baa4b58e,0xe514b146f60161b,0xe53b4b3b03b00e3b,0x75db7df4b5151511,0xe5c66df4b4b21f55,0x645df4b0e54b54b0,0xf01b0e31b01b1b55,0x35e152e10e31e1e7,0xb53b1e51e3b1e131,0xe51e3139e13e31e3,0x34e5df4b4b9e7df1,0x11b3df3e3531e51e,0xdf6e10e31e1111df,0x11df1e13131e1e57,0xdfdc7dc111dfdc1,0xe13e3dc1b1bdc71d,0x14df008df71e3139,0x5e5df1b1bae7df7f,0xf2e3884df71b73e3,0x180e18b13fc3e85d,0xe150e11e2910e21,0xe1267df0e19e3df,0x280e18115e311e4f,0x8f91df7801df8782,0x1173e11e213e384b,0x21f273e30e1808df,0xb732323324b221f2,0xe18b15e3a84df74,0x50e12121910e3118,0xf0e1367df0e150e1,0xe3b13b1e15e3115b,0xdf2e13e31e3b1e51,0xe3467df5e1511917,0x5df4b4b908df1e53,0xe18b15e31e51e39e,0xe12121910e31180,0xe150e1ae3df0e15,0xc251df1e15e311fc,0x1d0dfdc7dc251dfd,0x76e13e3dc1b1bdc7,0xdf73e30e1c08df11,0x1ba08df7024dfb08,0xdf71b71e3ae5df1b,0xb0b0dfeb6b5e3b84,0x1bbeb7b878dfbb17,0x7b5c8dfbb77b0e8b,0x7e8dfbbeb7b7bbeb,0xb3b7b668dfbbeb7b,0x8b6b8bc0f6b37b36,0xeb8b8beb6b8b8b6b,0xee3df8bb18df6b8b,0xbb1e7b6b8b6b8b6b,0x9c0df418df9b7bbb,0xc0df618df9c0df9b,0xf6b6b9c0df567df9,0xb7b918dfbb7bfd7d,0xeb7ba18dfbb7bbbe,0x96dfbb7b6beb7bbb,0xbd84df9b718df9b5,0xdf6b518df0c6b6b9,0xbc13dfd13df6b818,0x28df16b81f438df6,0x92fbf6df6ba78df3,0xb3a8df628dfeb6b1,0x76beb128df6b5df6,0xf8df7c8df138df0c,0x7228df0cbe3df6bb,0x8df6b3b6b0e8b91f,0xfc0fd1f6b36b33f2,0xdf6b8b6b8b6b8bc0,0x6b8b6bab5df8b238,0x8b6bfe3df8b338df,0x2df8b8b438df6b8b,0x8df92fd1fd1f6b17,0x28df0ca17df92f72,0x2fc28df92f0c92f8,0x7df6b6b92f667df9,0xc124df928df0c0e,0xfc92dfd28df428df,0x6df6b6b528dfce5d,0xc038dfe28df0c69,0x6b6b0cf84dfe84df,0xdf6bb28dfa28df0c,0xff13df023df6bf28,0x108b8b0e13df123d,0xb8b18b8b0b78df8b,0xb8b08c8df8b70eb8,0xb8b08e8df8b8b078,0x73f73f8b0b38df8,0xb00e8b0eb0e8b08b,0xb08b08b8b0f38df8,0xbe38dfbb7b7b8b08,0xfcb9b0b0b9beb7bb,0x80df0767dfcbc38d,0xeb7bbb0b0b7b0cb5,0x7bbb0de5dfbb7bbb,0x9b0b00b9b0b9b0,0x580dfd38df580df,0x1e97b8b7b8b223df,0x7b8b7b8b7b8b7b8b,0x8df7b8b7b248df8b,0x2e3b0e9948df99a3,0xdf3b867df3b648df,0x5df6e91e7df3b748,0xdf3bbe0df3b1e9ee,0xe0df3bbe0df3bbe0,0x212df848df548dfb,0xdf8b108b8b0323df,0xdf0e8b018b8b0e78,0xfeb0e8b0df8df7a8,0x8b0ac8df8b70c18d,0x90f8b0d1f8b8b78b,0x48df8b08b08b090f,0xb0e48df8b08b8b0d,0x8b00e8b0f48df1e8,0x9bb17dfbbbbcb41f,0xfcbb48dfcb9b0b0b,0xb0b9b0cba9f0967d,0xbbb6fbba48dfbb0,0xb00b9b0b9b0a9fbb,0xa9fc48dfa9f009b0,0xe97b8b7b8b423df0,0xb8b7b8b7b8b7b8b1,0xdf7b8b7b458df8b7,0xdf0e9f58df99938,0xa0df7a0df858df7a,0x7a0dfa58df7a0dfb,0xfc58df7a0dfa67df,0xe5df6e92e7df7a0d,0xdfb58dfba0df1e9f,0x8dfba0df194dfba0,0x58df845dfba0dfd5,0xb1523df3afe58df9,0xbdf6b8b2e18b8b18,0xf6b8b6bfb5df8b27,0xb8b3b4f3df8b37bd,0xb6b472df8b47bdf6,0x130f130f10e8b0e3,0xf13b30f1409df3b,0xf1477df30f130f3,0xf6bebcb7e7df0e13,0xbeb6b1c5dfcb7b8d,0xd8df6b91f7c78df3,0x4df204df104dfcb2,0xdf6bd78dfcb73b30,0xf6df6bb72dfcbce8,0xcb0e3b3131c0f6bb,0xdf288dff78df3bcb,0xf11088df1f5dfe92,0x113bcb3bcb3bb96d,0xdf1388df1188dfcb,0xf78dff1fa23dfb23,0xdfeb8b7bf1fdf6df,0xeeb7beb7b8beb6a8,0x488df03f7bbb5df0,0x8dfa48df03f0f3df,0xb11e7b428dfc8f78,0xb7beb7b1ebfa8dfe,0xf1f588dff1f7bebe,0xdff1f888dff1f03f,0xb3e7df4c4cf1fc67,0xb5d8dfeb77bebeb7,0xb7b33febeb7ebeb7,0xe6dfebeb37b330ee,0xbb88dfeb7bce6dfd,0xeeb7bc88df1eeb7,0xfc96dfeb7bebeb7b,0xf394df03f988df03,0x688df945df4c4c03,0xdfd23df4ca88df4c,0xf08b010088df0c23,0x898dfeb03b08b0c0,0xdf070398df0eb7b0,0xb1037b3528df0598,0xdfeb1eb0112b8dfe,0x71498df1eb7b1998,0x4e3d67df1698df1,0xeb077eb08d8dfeb7,0x46dfebeb0fe8dfeb,0xbeb7b77beb73eb31,0x7eb3e32f5dfeb7be,0xdf6e3494df7798df,0xdf8b27bdf6b8b033,0x6b8b8eb8b8b6bff6,0xbac0df8bebeb6beb,0x48df8bac0df6b8b6,0xb0e8238df6b8b6bd,0x87b8df8153feb88e,0x8df9b547df447df1,0xfaa8df53f9b53f8a,0xdf6b6b53fe67df53,0xef8df89b8b8b84e7,0xff8df8eb8624df9b,0x8898dfeb82a2dfeb,0xd8df879b3a6df86b,0xf4a8df78244df9bd,0xf83cf2cf99f85a8d,0xb836b38c0f6b6b5d,0xb694df9bba8df9b3,0xdf6b9a8df0c6b6b9,0x1333df433df6bca8,0xf88e38dfbb1bb30f,0x7b8df88bbbbbeb5d,0xbb9b3bd18dfbb8b8,0x728dfbb4b8dfbb3b,0x3b12eeb11eb110e8,0x3b4e130f130f13b1,0xeb8724df9b009df8,0xdfeb8fbfeb109df8,0xf873b4a6df811998,0x8df78944df9bed8d,0x2df2f8df8ea8dfda,0x8dfb95df8fb2dfeb,0xa5df831311b8df0b,0xb794df3b5b8df3be,0xdf13b8dfa45df113,0x8b533df633df16b8,0x3b007df8b37bdf6b,0x8df6b8b6bf38df8b,0xf8b2e78b8b78b7b1,0xb338df6b8b6be48d,0xb0b7c17df3b9b1e3,0xb10b2d8df0b13b70,0xf3bcc8df3be47df9,0xb75e7df773bf67d,0xbdd8df0beb9b70b,0x9b488df5c5df9beb,0x9b77398df9bf92df,0xe791f70b70b70e8b,0xf0b9c8df9bd45df0,0x3df0b7c2df9b6f8d,0xf3b0b3737c0f6bbe,0xa33df7dc8df7bc8d,0x10b409df3b1933df,0x418df0b8a8df0b3b,0xd8df0b8b0b70b0b7,0xfc8df0b3b0b8b0b2,0xb13b10e3b828df0b,0x13b13b12e7117113,0xdf0b3b3b70b0b71e,0x588df3b3beb0bed8,0x8df5f5dfe8f0d8df,0xf0b70e1e96df1149,0xb3b71170b3b7cf8d,0xdf0b3b3b7f8df0b3,0x3df0b31313b3b7d3,0xdf11d8df1ec8df5e,0x3b0bcb0bb33dfc33,0x918dfbb8ef8df80b,0xdd8df88b0b70b0b7,0xd8df0be18df0b8b8,0xdf83b0e8928df0ba,0xb0b7127dfeb8009,0xdfcb18ed8df813b7,0x77df3bbd8df3b757,0xb7eb76e7df773b0,0x8eb8b88dfeb2e7eb,0xebeb0b877ebcf5df,0xdf3d8df1e70b70b7,0xcfdc2df8f8df84d8,0xd8df6d8df9b3df85,0xf79d8dfbcf837377,0xd33dfe33df7cd8d,0xdf09a8df010188df,0xf08b070bc8df0518,0xfd8df403b08b0c0,0x1341f3b28dfa28df,0xc8df1d17df13b8df,0xdf011ae8df41071e,0xd8df71e34b141a57,0xee8df4eb07224df9,0x44688df6c5df0eb4,0x4f8df4701e36f5df,0xa94df747c44df077,0xf3e390f3f33df5e3,0xf8b47bdf6b8bf33d,0x8b6b8b6b8b6b107d,0xbf48df8b8b6b8b6b,0xfd1f6b438df6b8b8,0xdf4b81f81f6b438d,0xc8df4be17df4b4b8,0xf414b4b444b0c4bf,0x44b3b7df4b14ce8d,0xc324dfad8df0c4b4,0x8df7f5df44788df0,0xf4098dff88dfebe8,0xfc46dfb46dfeb499,0x44598dfe46dfd46d,0xdf49f8df40c0a6df,0xf8df470c0a4dfb94,0xc440c8f4df0c746,0x4481f4fd8df40e8b,0x4443df543df043df,0xb81f4343381f4c0f,0xc38df130f30f13b3,0xb618dfcb5dfaa8df,0x8df3b1f3dfcc8df3,0x8b068dfc28df44b4,0xdf538df8b4ce8df4,0x130f130f10e3b638,0xdf4b1130f113b13b,0x1e1577df30f4b577,0xdf3b424dfbd8df3b,0xb198df8f5df44888,0xf456dfeb42f8df4e,0x1a6df11698df556d,0xdfc94df4af8df43b,0xdf747f8df473b1a4,0x45df113b505df405,0x3df41be8df140e1b,0xd4f431319e8df414,0xdf8bb4bbb288dfbb,0xb9bbba18dfbb8ff8,0x8bbbd28df44bb9bb,0xe8738dfbb8b899f8,0x27dfeb8109df84b0,0x444b9b4b0d8df4b2,0xf4b182f8df814b4b,0x89b89b4b444b7b7d,0x5df8eb4c88dfebeb,0x848ebdf5df33f8df,0x8df879bd94df449b,0xf449bf15df9b788f,0xf8df44ebeb4c45d,0x438de8df4243df44,0xf0b3b0bcb0b86f83,0xb91f7718df0bba8d,0xf8df40b73f3df0b0,0x8b0b038dfe28df49,0x838df0b8b46f8df4,0xf17df3b5b8df1e3b,0x3b91f70bcf8df0b7,0x3b377df4b4af8df4,0x47f8df430fa68df1,0x7dffb7dfeb7df4b1,0xdf70b0b74b773b0c,0xb298df9f5df44988,0xfd66dfeb48f8df4e,0x2a6df77798dfe66d,0xb2a4df0b7791f77,0xf0e791f72a4df91f,0x475f8df740e7e45d,0x437373f8df4343df,0xf1ef6df388df1f7f,0xdfdb5dfca8dfd38d,0xf72f3dfdc8df7818,0x28df372df81fc48d,0x7df16b8df13d1f3f,0xbe8df1711d8df102,0xfcd8df71e3277df1,0xf0f8dfa88df7524d,0x5f8df73e3bf5dfeb,0xdf1390f2e3f94df7,0xf8ba09df8b18b809,0xf8b78bc09df7318d,0xb09df13e3d1f8bd1,0xf171d09df1327df1,0xdf71e3677df1f09d,0xdf909df7824dfe09,0xf71e3ef5df0cf019,0x3df6e33a4df7119d,0x8b7b71e918b7b184,0x91913e37b8b7b8b7,0xf1519df171419df1,0xdf71e35e91e3777d,0x30f15e35a4df7619,0x18df8b819df8b18b,0x19df8b78b919df72,0x130f13e3028df8bb,0x30f130f1713b130f,0xf7924dfa19df71e3,0xdf5a2dfc19df719d,0x4df7d19df71e3006,0x818b81943df6e36a,0xe388b88b78b87822,0xf171e19df1eb2213,0x2eb271e3a77df117,0x9df73232332eb2eb,0x29df15e37a4df702,0x8df8b329df8b18b1,0x529df8b78b91f711,0x429df13e3f18df8b,0x29df1713b1427df1,0x1f91f71e3b77df16,0xa2df729df229df79,0x1f791f71e3106df6,0xf8b18b829df15e39,0x29df7018df8ba29d,0xe381f8b81f8b78bc,0xdf1527df1b29df13,0x77df1f29df171d29,0x7a24dfe29df71e3c,0xf7a2df039df929df,0xdf7139df71e3206d,0x8b13b180e15e39a4,0x1df6c5b3e1207df1,0x6c2d0df6c50f5b8a,0xe13136e12b4b4b2b,0xdfaaadf1e1912122,0x31e1ad11551e144b,0x9df5b02fe150e131,0x5b939df2b50f5ba3,0x4b2b1e12b8a2df5b,0x3e51053df7e12b4b,0xb53b66553b0b3b0b,0x3b63b0b3b3ba3ba0,0x44a68df0b3b0b3b6,0x11f7e56564e53b3b,0xaab39df5664e511f,0x6d39dfc39df306df,0xf66df232df6049df,0xa6df44e39df076df,0xa4df56aa4df62e55,0xa40e5f45df65655a,0x2df61416f39df4a4,0xb181e1551df1e1c3,0xf7241df7b71e9118,0x2e16e37b4b7b551d,0x1912120e13e35e19,0xdf0e150e14badf0e,0x320e3167df0e1e0b,0xa4df74b73e35e91e,0x81e1cf0df1e15e3b,0xf3b0dfcf0df118b1,0xf3b0df73b0dfcf0d,0xdf4b4bcf0df72d0d,0xe1737df2e16e33b0,0x12120e13e3d97df6,0xe150e15badf0e19,0xf249df75e3ad0e15,0xdf4b4b149df7b24d,0x3ca4df74b71e3406,0xdc7b82f1b153df6e,0xdc87b8b1b7bc11df,0xba5f7b3c1e987b8b,0xdfc11df7b1b7bdc7,0xe9c11df7b4b7bc68,0x61df3c1b3c82f1b6,0xb82f1bc5bdf1b1ba,0xb82f1bd5bdf4b1b1,0xdf3c51b992920e94,0x11b53c5f3df1b6ba,0x9df1b51b82f1b21b,0x91b7df4b31b34b74,0xb3cda4df1b1b3c9e,0x1b4b1b4b055df4b4,0x808b0808b010dc0,0xc01b0dc0dc0dc0dc,0x68dfe68dfd11df0d,0x30d11df0d11df00d,0x31d6bdfe5bdffc1b,0xc18c1fc1fc1fc0fc,0xfc15dfc101b11b18,0x7df202a49df90fc0,0x9badfb49df50911,0x1b30311058c6f3df,0xc49df8cadb57df05,0x1b1b949df8cc24df,0xf1b1b8c0110506df,0x11d49df00110ea4d,0xdcb0fdcfc10412df,0xbdc8dc8b1bfc1b0f,0x8cdcb0fdcb0f81b8,0xfdc1b1bdcdcbddc,0xc1bb0fdc11f68dfb,0xc136bdffcfc1a6ff,0xbdf8cfc1837dffcf,0xf1bfc161f8cfc166,0xc1f97df1bfc1a6bd,0x91b308df1fc15d1f,0xb9d07df21b2459df,0xdf1babadf659df51,0x51b31b30e158c7f3,0xdf8cad4b3131fc1b,0xb059df8cd24df759,0xf11259df606df1b1,0xcfa4df1b1b8c6a6d,0xe51b114b155df118,0x987b8b3b87b8b3b1,0xf3b7b3b7b3b1e51e,0x8e56e93b7b3b7b89,0x992920e91e50a7df,0x9be59dfab1e52515,0xdf9b572dfabf0bdf,0x3ab39bf59dfaba47,0x9df5e59e9c47df9b,0x5253df4af169df06,0x83b8b3b83b8b3b1e,0x278df2e3b1e51e3b,0xdfce52e3df551e3b,0xb2a69df9ab1e51a7,0x5518e5159407df2a,0x3ab3f69df369dfab,0x9df1e5847df747df,0xf706df1cfd69df76,0xa6dfd5f079df869d,0xc69df4e5279df557,0x1353df612df179df,0xe51e3b82e78b7155,0x517557711771e3b1,0xf515515511551151,0x27279770e1512a7d,0x9df755337531e197,0x315577672df0e726,0xf579df479df3e531,0xf557117806dfaa2d,0x5c71175111e5679d,0xb6c87b8b2b7b5c7b,0xbcc9df0df1e982b8,0xdf2b6c7b2b7bf0f7,0xbdf0df7b478dfdf0,0x2b10e5c12bdf0df7,0x2b0e5c2b1e5c1e92,0x9292189df9192e5c,0xbcbadfa79df52b1e,0xdf2b0e95cc9f3df2,0x37df32b3d79df779,0x3e9089df99f37dfe,0xf2b9a6df6e9189df,0xce79dfcc2bccc79d,0x9dfb79df2b255dfc,0x5c553df453df2bf7,0x888bd9f8d9f5c85c,0xd9f22d9f0e88bd9f,0x8d9f8d9f8f0f8cc8,0xd9f8d9f8578dfd9f,0x6bdf0e5c1e25c0e2,0xdf2e5c3a7df5e5ce,0xf5cc95c1e215c408,0xdfbf3dfdbadfa89d,0xc15c55c95c5cccf3,0x89df489df389df97,0xc37dfb37df393f3e,0x2e24df7c199df27c,0x7c2f8f7c299df27c,0xccaa6df27c2789df,0xdfcc0b4dfccc89df,0xfb89df355dfccf89,0xb0653df712df099d,0x900808b0808b0107,0x7b07b07b07b0900,0x11df00678dfe11df,0x317d7d30e11df0e,0xd17d17d17d191912,0x92021107d017d107,0xdf0fbadf899df509,0x9df779df05d0fdf3,0x7df772df011bdf99,0x911907e90317df21,0xb4dfd0fa99dfd0f0,0xf7d87d1011001101,0xdf888bb90df1b90d,0xf22b90df0e88bb90,0xdf8f2f8d0f8b90d,0xdfb90df8b90df8b9,0x210e2b90df811778,0xd7d1f6bdf7d17d1e,0xd14a7df7d17d7d17,0x7d1e211508df0e17,0xf0cadfd99df5d0f9,0x9df5d0f004dfff3d,0x1bdf0a9df979df87,0xf07dfa72df972df2,0x920f313197d017df,0x220f220f220f220f,0xf1a9dfd0f21220f,0x455df11d0f2b4dfd,0xfae0753df11e99df,0xfbba9df00153ad,0xf2b020070ccadf04,0xdf05b2f6df00646d,0xdbca9df00909da9,0xb3b0b0e02b002b0,0xdf812f83c12f3c3b,0xdbfb3c13c112f588,0xdf63c53c3c0edbfb,0xdf63c959553c654b,0x3c5c3c553c9698ea,0xc29293c3c1f6df11,0xbea6df0e3c3c9df3,0xb9df2b3ceb9dffbf,0x6e3df3c4c3c2b3c9,0x86c82b6c5b2b06c0,0x3adf16c688df2b6c,0xb2bfb6b9df2b2b16,0x2b90972bdcadf742,0x32b02b2b20233933,0xb5c9df2f6df02b0e,0xb292b9bc9df2b295,0xdf2bfa6df5b0e2b5,0xb4c2bbc1e2bdb8b9,0x7c3b5d0df3b7c2b2,0x5d0df85d0df5d0df,0x170f15d0df888df8,0xf5aa0e2bfb2bfb7c,0xc5c7c5c7c57cecad,0xc6c9df3f6df117c5,0x6df7c29297caa7c7,0xdfdb5b4dfbb9df1b,0xdffbfb705dfdb9b9,0xb3b0b98f4c4c5b9,0xd0dfa0fcd0df2d3b,0xdf8cd0df12f12fc,0xdf5cd0df988df8cd,0xdfa0feb9df2d573a,0xfb39dffbe77dfbb9,0xdf2c7dffb9b9df70,0x2d5665aa7c7df6c7,0xf6df772dcdcd2dcd,0xfa292daa2d2da0f4,0xb2b6df2d29a9cc9d,0x55dfa0f0e2bdb2bd,0xf812dfcb9dfdbdb6,0x20fe32df4c4c7b9d,0x1df20f3bb01df3b,0x19df4cb01df4c4cb,0xf170f17b4c84c87,0xcfb4cfb5a7df70f7,0xffcadf5444c70f4,0xf0e34c4c1c20f52,0x334c94c95f6df4c2,0x9df6f6df4c20f339,0xc4c20f4420f20f7c,0xcfc6df4c29294c94,0xb4ca0f4cdb555df4,0xf4c385df4c285dfd,0xb5a3df2b4c2b853d,0xdf80f3b0b3b0bfbf,0xf4c4cd01dfa0fd01,0xc84c8229df4cd01d,0xf4c80f193adf17b4,0x4908dffb4cfb9e7d,0x4c334c1c80f56654,0x4c80f339334c94c9,0x4480fa0fa0f7f6df,0x4c29294c94c4c80f,0xc9d4cdb4cdb3d6df,0xdbdb2b3df2b4c2b4,0xdf3d6b3c0df6b3d,0xf4c4ca88df4c1e3c,0xc84c8929df4c3c0d,0x9c9c3d1a3adf17b4,0x8dffb4cfbae7df4c,0xc3d73d0dadf7aaa0,0x8f6df4c3d4c334c1,0xc4c3daa3d3d8c9df,0xf9d6df4c29294c94,0xfdb4cdb6b4dfcb9d,0x4cbc4c2b4c2bf85d,0xdb1e9812f83c2b2b,0xdf228b0df88a0f8,0xf88b0df88b0df88b,0x88b0df8b88df8b0d,0xb0e9a4bdf998b0df,0xf3cdb22dbdb3c3cd,0x9df3cf77df3c6c9d,0xf9952e9be7df3c7c,0xfdba0fdb4e90e2c1,0xf2dba0fdba0fdba0,0xc9dfdb239fdbcc9d,0xf5c9dfac3df2db24,0x1b953df912df8c9d,0xdf84c0df1e98dc8,0x224c0df88aa2b84c,0xc88df4c0df84c0df,0x9b4bdf994c0df848,0x861df1b3c9df1b0e,0x441b1b221b2baa2b,0xf8e6df990e21e94b,0x25b2baa2b1e99e6d,0x1df025df5b2cc9df,0xba2b0e9755df4486,0x1f48f242ac9df4a2,0x6c888b2b8390df83,0x90df22390df0e88b,0xdf2b8390df8e2f83,0x90df8390df6c8390,0xb390df84c8d88df3,0x131fb3adf0d9df12,0x31f5b225b017df2b,0x31f2be2f31f2d9df,0x31f2b31f31f6d9df,0xb1e292bce7df4c4c,0xb1dadf3d9df52b95,0x92b0e25e2f804df2,0xb25b9fe6df32b34c,0x25b25b225b222b25,0xbe2f9d9df7d9df2b,0x5df4c4ce2f7b4df2,0x3df2b4c4d9df2b85,0x6d0df3b7cd53dfc5,0x7b6d0df6d0df7c3b,0xd0df198df7b6d0df,0xbfb7c70f7c170f16,0xc2dadf5aa0e5bfb5,0x17c25c7c5c157c57,0xcaa7cfd9df7e6df1,0xdf7c7c9a90e9dfa7,0xfdb8b4dfed9df4b6,0xffbfb805dfdbcd9d,0xba8fd3fdd9dfbd9d,0xdfa0f0b0b3b0b3b0,0x7b6f0df12f12f6f0,0xf0df298df7b6f0df,0xf8e9df2d5e3adf56,0xdffb087df7e9dfa0,0xffb5e9dfd39dfc39,0x669c7df8c7df3c7d,0xd2cd2dcd552d5665,0xf62daa666e6df772,0x6b6df2d2d9699e9d,0x5dfa0f0e5bdb5bdb,0x6e9df4e9dfdbdb95,0x3b0b3b0beafe22df,0x3f498df808013f3c,0x10e71710e3c13c11,0x553c664bdf63c51,0x53c960ceadf63c95,0xc546df3c3badf3c5,0x3ce06df3c29297d3,0xf5b3c3f9df113c11,0x338e03305b3c1f9d,0xb6f9df0124adf030,0xdadf03301fe9df05,0x90031bdf00900707,0xf2b001fadf400202,0x98f9df02030646d,0xf9df000e35b5b29,0xdf3b7c01e303307,0xf80803f0df7c3b3f,0x7c1a1f13f0df698d,0x5110e5b15b17ca1f,0xbdfa7c7c57c8dadf,0x946df746df7ca43,0x7c9a0b1bdfa7c97c,0x7c7d7c266df166df,0x56df29297c9f06df,0xf9df7c117c756df6,0x5df71f9df79b4df2,0x3b0b3b0b03301190,0xf411df32f411df2d,0xdf798df808013f13,0xf9df2d544adf5411,0x2f9df32f3f9df2d7,0xdfa1fe39df1187df,0xdfac7df4c7df11f9,0x6dfaa2d566577bc7,0x6003bdf62d92d084,0xf2dd76dfc76df2d9,0x29292d9016df2d51,0x2d772d276df176df,0xa55df32f0e5b75b7,0xdf1e91fd81033077,0x13f83c80220896b0,0xdf86b0df86b0df8,0x16b0df811998df6b,0x1f13c13c11e91191,0x905bdf994e1a1f1a,0x2fb0e20e975bdf2e,0xdf2fb25f9dffb2fb,0xf9df3c23132fbe95,0x55df113cab4df3c7,0x7b1e53df116f9dfb,0xf0df7b71e919f0df,0x7b9f0df7b9f0df79,0x1719f9df191913e3,0xe91e3387df1af9df,0xbb4df7bf9df71e35,0x2e282e28218815e3,0xdf2e23e31e878878,0xdf1937df2e212d27,0xe35b1ff9df171ef9,0x52235e2fb9df5e21,0x8d9df0e2834df0e2,0xf72230e230e290e2,0x80805e35b700ad,0x80808b0808b08022,0x98df621df0808080,0xdf0621df00b98dfc,0x90adf10bc22bc621,0xfc37df0142f65adf,0x42f85f42fb0adf42,0x1c0487df42fe0adf,0x230ee7df01c11adf,0xc2bc2bc2bc2231c2,0xc0adf50221c2202b,0x585fb34df04eadf,0xf0e29346df3031c9,0xcb4df85ff0adf85,0xd55df01c21adf1c,0x80a12df1c1cd0adf,0xdf7e82e282e2821e,0x7df2e212e21e8d98,0x1f9bb1f71adf9bd3,0x1f587dfb1f91adfb,0x4df4e2fe7df1c1cb,0xf9df221b2df2e233,0xe2c34df0e252e24,0xe201adf0e230e29,0xb4df9ba1adf9b223,0x1adfe55df9b1c9bd,0x2e21e8fd0df1c1c8,0x21e8f98df7e82e28,0x47df2e212e27df2e,0xadf5b9b71f71f9b1,0xf12adf43f5b43ff1,0xf2271f4e20f7df43,0xe271f0e296e20c9d,0xe2c1adf0e290e250,0xf9b5b9b71f5b2230,0x5b22adf5b71f9b71,0x8df282e21e8563df,0x71e81e73b282e204,0xe7247df2e212e23e,0x87df50f42adf50f1,0x92e273e274e21e76,0xf0e2b1adf0e230e2,0xe72230e250e26b2d,0xdf7e82e282e21e89,0xe21201f2e21e81a8,0xe1b9b1b01f1b01f2,0x21c9df5e24b1b4b2,0x250e2044df0e256e,0x230e262adf0e290e,0xf4b4b9b5b1b1b5b2,0x21e11b5b1b5b065d,0x12e23e16e82e282e,0x2e219e29e132e212,0x2adf0e2144df0e25,0xe210e27b2df0e25,0xe1fb4df4b4b9b223,0xda8df0e8222e8285,0xbfb25b91910e2fb8,0xb0e2fb1e29fb2e2f,0xfb3c582f2fb2fb2f,0xb2fb4b5df11fb225,0xf2fb2fb0e2fb1e2f,0x88fd8fbb12dfb2ad,0xb2b89d0df229d0df,0x812f83c888b6c888,0x8df9d0df886c882b,0x5b9d0df89d0df8ea,0x92b1fb9fb12b5b22,0x70f70f2b3cfb3cfb,0xffb70ffb70f2bfb,0x9f95b570f2292b7,0x34df5b84bdf25b22,0x9f5b94bdf222b24,0x6df25b25f9df5b22,0xdf2b7eadf3c52b6c,0x92adf2b0e253c344,0xdf3b5df32b3d2adf,0x3c2b3cc2adf2b5b5,0xdf2b165df3ce2adf,0x3dfd7f2b03adff2a,0xdf1e97bfd7bfb66,0x7b8bfd87b8bfb90c,0xb0c0df7b12f7b3c8,0x8df0c0df7b0c0df7,0xc0df7b0c0df7bfa,0x70ffb3cfb3cfb6e9,0xffb6a7df70ffb70f,0x920e920e970ffb70,0xe9b4bdf2e9a4bdf9,0x8eadf3c5fb7c6df5,0xf70ffb53c444dffb,0xdffb2f95df1fb570,0xb5df3fb383adf43a,0xf3c73adf3c2b5df1,0x5df3c93adf3c2c4d,0xf5afa3adf63adf26,0x8df82201e828863d,0xfb2fb91910e2180b,0xfbfb2fb5e29fb2fb,0xdffb5fb3c53211e2,0xb2fb228a5dffb15a,0x800e211e2fb2fb2f,0x8b0808b080220010,0x1b8df08080808080,0xb30fb221291df0e0,0xa1f13c13c190319f,0x30a1f01a1f10a1f1,0xb2fb2fb2fb223122,0xeadf3c502212202f,0x92adf053c544df0b,0xdf19f0a1bdff3adf,0xadf3c0e29a5df7a5,0x11001103c4df3c04,0x93d0df1e91fd7b10,0x3c87b8bfd87b8bfb,0xdf7b3d0df7b13f7b,0x12b8df3d0df7b3d0,0x12e919913d0df7b1,0xa1f1a1fa1f13c13c,0x8df0e1a1f17a7df,0xb9116e9213129396,0x644dffbceadf3c5f,0xf34adfa2adffb53c,0xdf5a5dfc6ffbb1bd,0xa5df3131a1ffb6a5,0x4c4df3c44adf3c2f,0x1124adf365df113c,0x901df901dfa63df,0x3b8df8bb8bb6c06c,0xad10e5b15b1901df,0x9534df15bdf11ad1,0x9df4b4b294b924b2,0x4dfdeadf78c6df6f,0xfb24292adf0fb7a4,0x2b442b2022c2df4,0x1d44df535adf5033,0xf11b4adffcb63df1,0x3b0b3b0b3b3bb63d,0x3b5b8df83b81e3b5,0x10e511e52d52d0e5,0x1b1e5ec7dfdc7df5,0xf9df291b921b291b,0xac2adf56659c6df7,0xadfc3adffb1a5dfa,0xdf2332df6fb262d3,0xb5df7704adf2da5,0xf55c4df55c4df0e5,0xe3f1125adf55465d,0x13b53b0b3b0b3b3b,0xe181811429df13b1,0xb4b555e180f180f0,0xf566521212919114,0xb13313a5df44e2ad,0x21233123254adf1f,0x3df11d4adf150e15,0xdf6b0ead0df115b,0x16b8df1ad0df6bad,0xe181811b29df1bb1,0xdf25bdf5e13d13d0,0x1212919111b1b634,0xadf7b44dfeeadf72,0x2dfa03adff2adfb2,0x3314a5df1c2dfa0c,0x233123264adf1fb1,0x1b4adf095df11521,0xd0df6c50f0e1fc0e,0xe75bea1df6c5b6c2,0x2b6c6c2b3e78b780,0x75b50f74adf5b3e7,0xdf2b3e7179aadf71,0x972792e72b50f75a,0x2e72b5b5b2b1e727,0x700f775773733775,0x785adf0e75737375,0xe76671e910b7b1be,0x7b0b7b0b778b6860,0x61171161191913e3,0x1a5adf177114badf,0x61e966991e3a87df,0xbdf674e31e929962,0x42bdf6773e367753,0xcb15e320e307f677,0x2f6770c0b0c0b10b,0xb778b6861e772f67,0x84adf13e30c0b0c0,0x1163bdf611627df1,0xf177115badf61177,0x6771e3b87df1b5ad,0x690e7234df683bdf,0xfc5adfea9df27962,0xf6774e3816dfca2d,0x75e34e4df677c3bd,0x7b0b9e300f657567,0xb0b0b660b1e97b0b,0xb0b7b0b80b8b6868,0xdf7b0b7b9b8df0b7,0xfab0e9c4bdf997a1,0xf61abab661df66c1,0xfab647dfab166bad,0xadfabc87dfab86ad,0x1e966994f7dfab96,0xe9d26df2e9299626,0x1fdbe3bdf6db9961,0x6c1fdbf3bdf6db6c,0xdfdb56c1fdb265db,0xdf2f4df63db3666a,0x3dfe12dfa6adf76a,0x1f0e1f08c0e1f007,0x808b0808b0706d0e,0xdf001df0e1f0e1f0,0x1df00ab8dfbb8,0xdf8c94adf8c001df,0xd6adf1078c8c7727,0x8c847df018c8badf,0xdf70d87df8c07adf,0x76d6d75f7df0727a,0x209904df2e6adf90,0xfda2df17adffa9df,0x6df0737adf70916d,0x6d76d0376d6d309b,0x76d706d6d704bdf,0xff6f056d3037506d,0xb06af77f6adf000,0xd7bd0bbd0bab0bcb,0x6868b0b7ab0df666,0xf0bbd0bbd0b80b8b,0xfabab0dfbd77cb8d,0xb7667827dfaba4ad,0x47dfab16abadf61a,0xbe87dfab77adfab9,0x7df7f7df797adf7a,0x9df6d7614bdf676f,0x9df22c5df962697a,0x16dfea2df87adf0b,0x6d6ab6df77de9dfa,0xd766d724bdf6776f,0x36d3657075df6766,0xdf00f637366d6d56,0x97b9b7b9b6d7767a,0x7b8b2b7b9b7b9b1e,0x2b9b7b2b82b8b9b8,0x1df7b9b7beb8df9b,0x12b9bcccc9b1e96a,0xf2b1ccbbadf28adf,0xc2bcc38adf2ba47d,0x4e99f7dfcc48adfc,0xbcd9b52b7e920e92,0xd2b9bcdcd2b22b59,0xdf2b0e9cd9bcd9bc,0x34df32b358adf08a,0xf2b68adf2be34dfd,0xb822880b80b373d,0x868b0b8561df66cd,0x8df0b80b80b888b6,0xd22ab561df80b8fb,0xabcdab634bdf6ab2,0xb47dfab16dbadf61,0xab097dfabd8adfab,0x229baf7dfabf8adf,0xd22d22962299b226,0xb6cd9b1e22d22d22,0xf69b6cd9b6e4df69,0x9b9659b5699b175d,0xb34df639b3698adf,0x3df7af09adfc8adf,0x7b090907b07b047,0x80248df148df8b07,0x7b03b751df808b0,0x751df0e00c8df07b,0xfd0f70e9d4bdf99,0xfebadf49adf107d,0x59adfd0fc47df01d,0x1e90770197dfd0f,0xe26df2e92099299,0x7203751f9b3001e9,0x1f0751f7051f751f,0x2bdf69adf08adf05,0xb04dfa04df29f06,0x573df0779adf7099,0x6651f7822880b80b,0xf348df8b0b7521df,0x521df888b686448d,0x71c8df0b80b80b3b,0x2e4bdf2ab521df87,0x61ab7667f27df80f,0xabd47dfab160cadf,0x77ab297dfabb9adf,0x62297226227bf7df,0x280f22c9df80f229,0x7671e27280ff26df,0xf9b275df67651f76,0xc2df9b72bdf618ad,0x96373699b804df64,0x91e5673df7799adf,0x6868b0b53b66551e,0xf0b7b0b7b0b80b8b,0x51e93b7b0b7b3c8d,0x997e5162610e5656,0x965e92916261e966,0x656557e4df656559,0xbdf60aadfdb375df,0xb9f3df65c2dfdb82,0xf3df63db361aadfd,0x122df3aadf2aadfd,0x3b0b3b0b1e5773df,0x8b6868b0b53b6655,0x8df0b3b0b1b0b80b,0x6563e53b3b0b3b4c,0x1f11f551656511e5,0x6269aa9df5666e51,0x1b1b1b9df24c5df9,0xdf4b4bee9dfb16df,0xf656550e3df56bb6,0x55475df656558e4d,0xb365aadf4b160e56,0x1b4b1b4b6f3df634,0xb66553b0b3b0b1e1,0xb0b3b0b82e18b153,0x655e130e1301fe13,0xb2b9df20e1219156,0x565152e1c16df4b4,0xc2df0e14aadf4e16,0x6c06c03e13132e16,0xb2fec8df3b0b3b0b,0xdf5bad1ad10e7171,0xc2badf3cc2f5bdea,0x4bdf4b65117c5df3,0xf465054b4b654b57,0x442bdcf06545c2bd,0xf8c873df1103302b,0xbb8bb873df11baad,0xdf0d8df3b0b3b0b8,0xb1b9b1b01f01f5a0,0xc292901f101f10e9,0xf5c036df3c3c9df3,0xaa5b65651e1b036d,0xf5b622522655b55b,0x3c7e3df4443f3e3d,0xb8bb58f111badf3c,0x3b11e19df10b118b,0x29291e17170e13b1,0x11574b0e17d0e13c,0x51331ed3df4450f6,0xf9e3df1622122151,0x50f11ea3df11daad,0xf11d0df6b1d0df6b,0x11d29df10b111d8d,0x3d3e17170e13b13b,0x9df13c50f3deeadf,0x1ed6df1ad6df119f,0x3dfaa50f611571b1,0x63313315151331fd,0x8c0e1baadfae3df1,0x283d8df8222e80e1,0xb2db22dbdb53c5db,0x51e2db4e29db0e2d,0x22c1f2db6625b656,0xe2db0e2fc3df77db,0x28812f83c2db2db0,0xc888b2b8a0f8db82,0x711df86c82b888b6,0x11df8711df84d8df,0xbdb3c3cdb5b225b7,0xdf2b13c6eadf3c12,0x3c2b3c3cadf2bf47,0xb25bdf7df3c4cadf,0x222b2295b2292b25,0x9db52b25b25b225b,0xdba0fa0f2b92b5db,0x2a0fdba0fdba0f2b,0xb35cadf1cadf2b0e,0xdf2b0d3dfec3df32,0xb7b0ba73df2b6ca,0x41df66a0f0b1e97b,0xb80b8b6868b0b0b6,0x7b5d8df0b7b0b7b0,0xf6ab1e9641df7b0b,0xdf61aba0fab654bd,0xdfab057dfab168ea,0xcadfab797dfabeca,0x61e96699ef7dfabf,0xa0fdb9965e929962,0xb6a0fdb9e4df6db6,0xdb56a0fdb575df6d,0x63db36bcadfdb265,0xf0dadfdcadfdc3df,0x82201e8c73df222d,0xbdb53c5db286d8df,0x50e2db5e272db22d,0xadfdb327662db656,0xdb2db222c3dfdb2e,0x822080800e271e2,0x80808b0808b0708,0xb1a1df0e07d8df08,0x7037dfdb2f4bdf2d,0x3caeadf3c1073c3c,0x3c3dadf3c157df01,0x302db270770897df,0xdb24c9dfdb223722,0xdb30227220136df2,0xf7032f732f790379,0xadf1cadf032f0732,0x3df8c2df0f2bdf4d,0xb07700e23c3df1c,0xf6632f71e97b0b7b,0xb8b6868b0b7541d,0x8d8df0b7b0b7b0b8,0x5bdf99541df7b77,0xb32f7664bdf670e9,0x57dfab16ceadf61a,0xb997dfab8dadfab2,0x30e96699ff7df77a,0xe9236df2e9293626,0xae4df67632f79961,0xdfdb675df67632f7,0x9c2dfdb03bdf62ca,0x6373632fdb0c3df6,0xc06c0e6f777dadf2,0x81df9d8df80b80b6,0xeadf1137df15bdfb,0xdf51eadf5857df1d,0xf29290e75b75bc57,0x5655b5b336df5c9d,0xf4db2421cadf0db6,0x703302b442b2026c,0xacf77adadf6dacf7,0xbbd8df80b80b1e3b,0xf58a7df1e5151553,0x6c9df0e57c558a7d,0xf2929fd9df9436df,0xdf6562e57c52066d,0xfaa3cadf515df415,0xacadf9cadfdbcb3d,0x24c3df22bfadb2a2,0xeadf55ccf113dadf,0xf70b771e3b96f770,0x551515587877a19d,0x20f557570e59a7df,0x929536df7c9df0e5,0x85df76562e520f52,0x337eb3df444cadf5,0x23372326dadf7db7,0xf77cdadf083df727,0x1df6bf01df559a3d,0x7cd8df7f01df6bf0,0xdf87877e29df70b7,0xf1eeadf1237df25b,0x8df575008df7957d,0xdf8c9df0e73d77b0,0x653d727292979636,0x37fb3dfaa6cadf65,0x3372329dadf7db73,0xe76d0e7adadf272,0x82e28256651e21e5,0x6651e21e8ed8df3e,0x656525de25e52525,0x2df0e25eadf26565,0x2230e29eadf0e22d,0x3df8afeeadfdeadf,0xc04065f444b0df28,0x67df04b1ad01446,0xdf44ba9df1e02b2b,0x4c2f056df445b8c5,0xe1bf4df747f44df4,0x41141343783df442,0x403b44091df0330,0xe2b12b14b141446c,0xdf445b9c5df447c0,0xd4df4054df545856,0x11aa2e1c05df7472,0x485b5b6c0330a11a,0x445b5b4b445b0408,0x4da9df05b5b1415b,0x5b445b1e02b2b202,0xe43434491e45b747,0x45b0408485b03302,0x4145b5b441b5b4b4,0xe2b42b5b29295b1,0xe45b7475b45b445b,0x30a44a44aa5b2df1,0x6c040b2f440b0e03,0xb1414b44ab4b4b44,0x45bac5df44ca9df4,0xdf06700f07466df4,0x4451e71e02b2b354,0xf00f033047747343,0x40b2f43b440bb91d,0xb44b5454b4b446c0,0xdfc7df44b14ad414,0x5bf16df4bc5df442,0x2b65652b5376df44,0x7440e2b72b7454df,0xc10330a77a77aa2e,0x75b2c0df2c5b1dc2,0x42c0df2b72c0df2c,0xa2c0df2b2b2c0df4,0x4adf13e32b2c0dfa,0xdf4171baadf15b1b,0x2b1a1e57df2b180b,0x442b75badadf71e3,0x2b7473e32baa2b2b,0xdf36b3df5e32baa7,0x1df7b13dd0df37b3,0xb7651df7b71e9165,0xb442b82b8b4848b2,0x71caadf191913e32,0x67df2b1190bdf411,0x924e91e32b114111,0x2bdf4573e33e920e,0x72fadf4707f2b571,0xc15e329e33d4df2b,0x75be81df6c5b1ad6,0xb8b4848b2b7b2f6c,0xe365f2b465f42b82,0xd41171ad15b1ad13,0xad2b1ad41ad2b11a,0x492b75bcdadf71e3,0xb43fadf42b22b942,0x2bdf4571e3026df2,0x32b747754df2b572,0x1383df5e3383dfde,0x1df8782281351df8,0x2b888b4888b2b735,0xdf15b2213e388488,0xb11b0bdf41171daa,0x271e32b141267df2,0x222b22942292b25b,0x2bdf457323233224,0x32b747854df2b573,0xb1b2f6c1be30e21e,0xf6c75ba91df6c5,0x42b82b8b4848b2b7,0x15b1d4adf13e32b4,0xb11d0bdf4117100f,0xf71e32b141367df2,0xb22b942492b75b00,0x5700f4571e32b442,0xf2b700f4700f2b,0xb71e91dc7b103fe3,0xb5b7baa5b74a1df7,0x91913e387b8ba8a8,0x11b11a1171eaadf1,0xda7df1b11e0bdfa1,0xa71e320e92ae91e3,0xa57bd4df5ba13bdf,0xe30f4df5b5a42bdf,0x1e97b9b7b1b1e32d,0x5b7baa5b7b9b7b9b,0xe8df9b87b8ba8a8b,0x5bdf995a1df7b441,0xa1b9b1b71f1b0e93,0x1b1af0bdfa11b1ba,0xdf8e94b441bfa7df,0x736df20e922e9736,0xb71f5ba71fa5b1e9,0xf449b71f5b5a2a55,0xa7fadf4a4a40e971,0xf1bdc2c1b29fa343,0x1e72cf51df2cf51d,0xa258df78b72caa2c,0xadf1b3e73b7877a7,0xaa1b1e7927df1bf4,0xe70b7df71a7a171b,0xaa3b9df1e7108df2,0x7279a2a9797126df,0xa50e7a7a2e7a46df,0x7a0e76da1e7375a3,0x7b07b05a373a577a,0x7b0407b07b09090,0xb080458df358df8b,0x3e8df03b851df808,0x945bdf99851df0e0,0xb61df4bfaadf4b0e,0x1401bdf4104b444b,0x6df6e904401b7df0,0xf01e902099299083,0xdf4504d4df44b61d,0x4402f4df05452b,0xadf402034ffadf43,0xc81b990583df04cf,0x8bb0df867f82288d,0xc8bb0dfaabb0df2c,0xa8a758df658df8b2,0xbb0df3bbb0df888b,0x21bbb0df8484e8df,0xf1b337df3d255bdf,0xaae9f1b67f1b0bad,0x1a21bdfa11b1be9f,0x23d4b441b2b7df1b,0xf22a229c9df3d23d,0x9a229c9df93d936d,0x67f2423d3fd6df22,0xd4df5d4dfa33bdfa,0x4df5a72bdfa567fc,0x65df4467f5f4df4f,0x3dfa4afeadf40e29,0xdc7b1b9a343a94a8,0xb5a0df7b43f1e97b,0x8ba8a8b5b7baa5b7,0xb446e8dfa51df87b,0x1b01f1b1e9a51df7,0xb01f1ba01fa1b01f,0xb441b01f1b1a2a11,0xaa5b1e929192ae94,0xf5b5a82bdfa55b5b,0xe9a65df4443f6f4d,0x4b83dfa4a0fadf40,0x1772dfa343a20bdf,0x2c951df2c951df1e,0xaa2c2c1d0df2c50f,0x1305fe182e18b12c,0xdffdadf50f1e130e,0xab9df4b9df50ff24,0x2191226dffa2dfaa,0xd4dfaa50f1e120e1,0xfc2e17f4df2e1516,0xb44a41df113137e1,0x141414144e1f0403,0x46df447c4b444b4b,0xdf4956df44bd9dff,0x44c2f9f4df545dd4,0xa311aa1e154d05df,0xd0b8f0a160bdf10e,0xe1f0e1f0e1f010a,0xb0808b0e1f040e1f,0x41df0e09e8df0808,0x141ad1ad1ad1ad1a,0xad10ad031ad4304b,0x34df0eadfc2fad01,0x326df445b9dfc2f0,0x4c2f011020942490,0x54b2bdf4507d4df4,0x3154300110af4df0,0x683df0150bdf1010,0xb0df1adad1fcb8f0,0xfc2f65f4b0df65f4,0xf444b0dfc2fb2f65,0x5f8b4848b4b0df65,0x5f11ae8df4b0df86,0x1ad1ad1ad14b0df6,0x4baa7df4b14ad1ad,0x8df0e1ad1067dfad,0xf134df1eadfc2f70,0xdf426df446b9dfc2,0xdf2156df94249ad9,0xf44c2feb6df11fe9,0x54c2bdf45c2f8d4d,0xf11c2fdf4dfcf4df,0xdf1411315434b65d,0x131ad4783df4180b,0x43baa2c8aa2cfc43,0x1a5a1a1b0ea0e1b4,0x9a90ea7c8b7dfa1b,0x9bed4dfaa5c2a292,0xa125df5a5e05dfaa,0x499a22122a99542e,0xaa2c8aa2ca114a4a,0xfa1ba1b0ea1b443b,0x2a2a0e9dfa7c8b7d,0x5dfaa9bfd4dfaa5c,0x82f1ea625df5a5f0,0x3b3b5a114a4a49aa,0x3baa3b3baa0b3baa,0xe51a5ba7dfa3e544,0xaabb9df0d7dfa510,0x7ca56dfaa2d826df,0xce4dfa2e5476dfaa,0x45a5615dfa6560e5,0x5161561e5a4a41e5,0x3baa0ba114a7a40e,0xa5a5a0e5443baa3b,0x56dfaacd9df0d7df,0xfa63e5e76dfaa7cb,0x114a4a45e5a5715d,0x7f1791df11848bba,0x114140e13b13b111,0x17c2929808df1e15,0xdf7471e4df417d0e,0x11411985df115115,0x1221a0bdf141331a,0x440b3b511e4f1a22,0x3b11629df13b113b,0x480f3e14140e13b1,0x54d6df117cc56df4,0x1140e150e156560e,0x1331c0bdf141331a,0xaa2ca2c115bf1a33,0xf12c11be8df12c6b,0x1a0e13b13b11f29d,0xdfac08df1e151e1a,0xf17cd56dfaa3d926,0xe6df1bd6df11af9d,0x5215dfaa72e4dfa0,0xa1a0e1a11195df11,0x315151331350bdf1,0x6baa2c11fc1a3313,0xb13b11239df12c11,0xc08df115da1a0e13,0xf17ce56dfaadd9df,0xe6df12e6df11cf9d,0x5315dfaa73e4dfa3,0x1595df1495df1151,0x133160bdf1afc1a1,0xe8482201e811fc1a,0x5b225b5b441b5b20,0x445b22a36df5e242,0xaa2494945b225b5b,0x2080800e242e2324,0x808b08080808082,0xf80080de8df0808b,0xf5b265bdf25b2a1d,0x1df4b1badf4b437d,0x91bdf4105b445b3b,0xb25b04404b7df014,0x36df242ac9df5b25,0xb22422022342230a,0x54e2bdf4505b445,0x3494300440915df,0x2883df0441bdf409,0x2e2826e82e21e80e,0x7df2e21e8ee8df88,0x45b9b4b2badf4b53,0x44b5b7df2e2125b4,0xdf5e2bc9df2e24b4,0xe2525b445b1e28f9,0x2c65df449ba15df2,0xe231bdf21e492e23,0xf1e97bdc7b1b2230,0xa5b7b0f0df7b0f0d,0xf87b8ba8a8b5b7ba,0xdf7b44fe8df0f0d,0xdf1b0e975bdf990f,0xbdfa1b761df1b3ba,0xdfa11ba97df1ba43,0x441b6b7df1b1ab1b,0x293939c36df8e94b,0xaa5b1e9c36df2939,0xf5b5a03bdfa55b5b,0xd65df44761dfb15d,0x83dfa4a1fadf40e9,0xc2c2a343a31bdf4c,0x48aa2c3baa0b2ca2,0xa1b1b5a51ba1e1b4,0xa2d1d7dfa1baa01f,0xa9b2a2929a9acd0e,0x5b425dfa6565a50e,0x69262959a41ea44a,0x81dfa4a4a7a42529,0x8c19df4bb443b44f,0xb14141444b4b8484,0xf44b0e41b9b7df44,0xf545292941c0e420,0x71f49be65df4225d,0x3e4685df4485df44,0x34aa3df4a4a3fadf,0x233423261bdf0e43,0x440b391df71f4424,0x4848729df4bb443b,0x41b4b44b1414b4b8,0x292941c0e480f4b4,0xa1e471f0e49b6565,0x23271bdf0e4334a4,0x2c6baa2c44242334,0x39dfa2c440f8df4,0xb1a11ba1b1b8a8aa,0xc0ea3d1baa1b1b41,0x5dfaa72a2929a9a1,0xa40ea295dfaa9b32,0x9a9a33a341bdf42e,0xe21e8a42a2339232,0xdf882e2828aa2e81,0x1b01f1b1e21e82f8,0x41b201f21baa1b9b,0x29d4dfaa9bce24b4,0x5df449b725df2e25,0x1bdf2a4a4282f2f6,0x4f41df00f2230e28,0x4e1f0403b440bb2f,0x44b4b5454b44b4b4,0xd2d7df44b44f39df,0xf444e9df366df442,0xf46565454747576d,0x75df4664400f454d,0x70e6377aa7757547,0xe1f008f067d1bdf,0x7000f0e1f0e1f04b,0x808b0808b0e1f040,0x4bf41df0e03f8df0,0xf7a27df4b25adf,0x2bdf4104b444b74b,0xf70770bb7df014a,0x26df447b9df700f0,0x7470770209424905,0xf03700f43000f,0x37543000f0700f7,0x983df07c1bdf705,0xf0bab0bcb0b6d08f,0x1df6600f7b2f0bb2,0x868b0bb2f440b744,0xf774f8df0b80b8b6,0xab35adfab441dfb2,0xf7674bdf67b27df,0xc2bdf61ab4b44ab0,0x74b77abcb7dfab16,0xf626df448b9df766,0xf2566df962693e9d,0x600f70c6df770f9d,0x354df00f6be4df67,0x5634875df67600f7,0x373600f447745736,0xb0b660b0ba656d6,0xf656561e56440b66,0x665e9df11f653d7d,0x56f76df662d676df,0x65656565615df3e6,0xba60b6764646416,0xb1b440b660b8660b,0x6049df61b1ba1b61,0x1b665654d7df61b6,0x9e9df62daadd7df6,0x25df3e6a66cd2626,0x464966c1f6a6a644,0xb443b3b43b567646,0x73b77d19df70b773,0x15151ca7df42e53b,0x20f7570e56d7df45,0xd6df772d776df44,0x5975df70e54540e5,0x44755785df76560e,0xf74f3f740e377a7a,0x518f76337336f1bd,0x7848bb0c4891df75,0x3b73b77029df70b7,0xdf44b141414b474b,0xe72d29294b5757d7,0x6575774741e751f0,0x37a7a477a85df765,0x622722602bdf7473,0x2c2ca2c0e7c42df7,0xb775f8df72c6baa,0x71b3ba3baa139dfa,0x8d7dfa1b1a1a11ba,0x3dacb9df1b5a51b7,0xabf9dfa2d876dfaa,0xea71e6dfacd6dfa,0x395dfa6565a577a7,0x3a3c1bdf72ea70ea,0x76da63353365a5a3,0xb770b660b0ba67a,0xa763b60b66339df6,0x79d7df61b161611b,0xfd08df61b665651b,0xdf62d976df666e9d,0x5e6df64e6df66df9,0x6a395df0e671e6a6,0xe6336d1bdf766d6a,0x3b0b3b0b1e5676d0,0x868b0b3baa0b5665,0xb447f8df0b80b8b6,0x3d7df4e5662e53b3,0xaa9b9df5662e511f,0xf96269ce9df726df,0xc6df441f9df2086d,0x6565715df5665652,0x43692bdf4a4a40e5,0x886681e21e846f63,0x88f8df882e2828aa,0xab661b637df2e21e,0x7df2e252121baa1b,0xe24b441bed7df2cd,0xf26a69b8e2cc9df2,0x4a42c1f26469b271,0x1e52230e2d2bdf2a,0xa3ba3b53b1e51e3b,0x4af8df3b3baa0e3b,0x515ba7df9e53b3b4,0xd9df5e5ad7df510e,0xfaa7e9dff56dfaae,0x4c6df442f9dfa76d,0x5ce4df55815df4e5,0x4a45513e5a75df2e,0x72f172f72f1a4a4a,0x31e72f772f72f71e,0xf1c27df145adf13e,0x7df1a3bdf17173bd,0xd04df93bdf71e3c9,0xb2dfb3bdfdb9df7,0xf7c3bdf71e3a26df,0xb3b0b1e55e3254d,0xb3b1b0b53b66553b,0x8df0b0b660b3b3b0,0x651be53b3b0b3bcf,0xdf5662e5bd7df516,0xe9dfc26df1b1beb9,0xb4b3f9dfb76df668,0x3df65560e55c6df4,0x51e3df61660e561e,0x1b4b0e58e3df6565,0x1e21e564b64b1b4b,0x9df2e81e2821e5,0xe53e2121e52921e8,0x84bdf3e255e25225,0x2249f1e25e5296e2,0xbdf15bdf1e2f4bdf,0x1e21e8093df9af25,0xe8109df81e2825e8,0xe1b9b1b01f1b2921,0xe24b1b4b1b3e2121,0xb9b6e255e294bdf3,0x525df2e2ee4df1b1,0x4b292b75df4b4b9b,0xf1e265bdf21b4b1b,0xb0f5d5d309dfeeb0,0x5df46bdf439dfb0f,0xf76bdf61fe07df0c,0xba3df5dfc61f8f3d,0xdffc5de5bdff97df,0x734df86bdf61ff57,0x2dfb6bdff5bdf61f,0x5d5d16bdfd36df3b,0x61fc6bdf61fbc6df,0x75df5d5d61ffe4df,0xb0f5d5d96bdfd]) b3z b6t b6u rfl (by decide+kernel)
def b4T:=b5i++b5j
theorem b8H:LevelN true b3w 8 b4T:=LevelN_append b7t b7u
def b8X:=toC16 b4T
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8K:425=b4T.length:=by decide+kernel
def b4U:=[cK::a6g,l1::a6g,i8::a6g,b1I,b1N,b0V,b1a,b0S,b04,b1f,b0O,b0R,a6h,b0Q,b1j,b0W,b0Z,b0X,b0P,b0M,b0Y,b0N,b1h,b1S,b1s,b0T]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b8I:LevelN true b3w 9 b4U:=levelStep_fast (nl:=425) (nx:=b8X) (decHints b3A 2371 [0x1b0df1e3c0f3b1e3,0xe3b13df0e3413df,0x50e3c43df0e39335,0xe63df0e3273df0e3,0x71e911b0df7b10e3,0xf7b1b0df71b0df7b,0x3f191913e37b1b0d,0xe91e393f1c5f171a,0xe384f787f7392e35,0x13dfd1f1e3c0f3b9,0xe350e3c13df0e33,0x43df1e390e3a33df,0x1f33dd51e3993dfd,0xed1f1d1fd1f10e34,0xe31ed1f7d1fd1f71,0x1f5f1302df1a7f13,0xf71e3402df106f17,0xf0afc3fe5f797fb7,0x3a4f716f71e3202d,0xe9c0f3b1e93b3f6e,0xdf0e9403df480df1,0x9e43df3e950e9d13,0xf93930e904f9950e,0x7b480df7b82f573d,0xf7b480df7bc1f1e9,0xdf7b480df7b480d,0xdf7b480df7b8af48,0xafc1f0e936f99480,0xf622df82fc1f82f9,0xf822df82f122df82,0x1e97af7e9222df82,0xe12dfc1f722dfc1f,0xfaaf6afc1fd3fc1f,0xf3b0e90f5af0af26,0x2df5fc90f90f3b90,0x93dff13dfc42dfd3,0x2dffca12df712dfd,0xdf142df9d7fed5c3,0xf32df4af412dfc33,0xdf053df342df56d9,0xf76f0e356d3af012,0xffc90f90ffc41ff3,0xf6d90f90f6d1e90,0xe90f33f7fdaf3e9,0x3ffc632dffcfaffc,0x6ffc842dffc6dfce,0x6dcafe7f318f3fc6,0xfe32df6d132df08f,0x3eaf432df5af942d,0x2df6da42df6d56f3,0x3f76f332df336d23,0xc0f3b1e93b3f0e3f,0xe9203df2b0df1e9,0xe9dd2e950e9023df,0xe9153df0e9373df0,0x53b7b5353df93930,0x7b2b0df5dddd51e9,0xbc4f2b0df7b2b0df,0xf992b0df7b2b0df7,0x52df5d4f2e50e9a8,0x2e953e93bf598f5e,0x5dd5dd5dd51e978f,0x132df97f4bf88fdd,0x47f47f1e3b47f47f,0x52df123df372df55,0x72df9b52df550bf4,0x72df38f86fd33df7,0x62df0e5ddf4fdd94,0xdf3b5f3d72df96f8,0x7f53b3b5f43df972,0x7f5dddd53b47f3b4,0xf47f3b3b47f3b3b4,0x2df547f3b47f3bc8,0xbfb72df2e5e4f587,0xf5e72df56bf5bf57,0xf572df5dddd5172d,0x72dfb8fe12dfc72d,0xdd55a6f84ff72df6,0x2dfdd5dd5dd55f4f,0xf232dfa4f082dfa7,0xf70e3b7690df690d,0xf1bf223df755690d,0xe33df7968f55952d,0x2df0e397352df48f,0x112df473df796f96,0x3b3b1e5b43df73af,0x53b690df3b690df5,0x90df3b690df5dddd,0xf3b33cbf690df3b6,0xd59bf5092df5690d,0x5292df55e80df55d,0xdfbbf3492df35abf,0xdfe82df5dddd5b82,0xf82df782df6af392,0x5592dfdd5882df33,0x33dbf350e355dddd,0x83b23b833f2332df,0x2423df5a2df5233f,0xf5204f09f255cd8f,0x5cd38f2253df8a2d,0xf323da2dfe8f20e9,0x833f85cb33df7a2d,0x33f8cd933f2233f9,0x80cf33f833f833f8,0x1cf5c922933f833f,0x2a2df5cf8f5ccd5c,0xdf29fbf5cea2df5c,0x9909f299278f91b2,0xdebf2926a2df97af,0x2dfcdb8fcdca2dfc,0xdfaa2df782dfcdfa,0x3f2432df202df0b2,0x2df5273f83b23b87,0x3257db6f2623dfcb,0xdf2453dffb2df523,0x2c2dfe8f2551f352,0xdfeb2df4af2673df,0x3f9873f87d0e9133,0xf873f851f973f227,0x833c6f73f873f873,0xd2cf925c2df2973f,0x29f7d51f7d0c2df7,0x292919f337d3cf7d,0x3299ebf292db2df9,0x6f51f4c2df51f393,0x1c2df882df3351fa,0xdf0e93b0e956f33,0xe9553df3e9ed994a,0x3df0e9773df0e950,0xd5523df93930e932,0x7b594a0df1e95ede,0xb4a0df7b4a0df53b,0x4a0df7b5cf4a0df7,0xd2e5952e94a0df7b,0xd2df99ed5ed5ed5e,0x9f52cf5e959f2e93,0x39f9bf56cf5e4f54,0xf632df302df2d2df,0xd37f37f1e3b37f37,0xe2df9cc2dfed9cfe,0xdfd8fa92dff33df0,0x653df1e2df559cd2,0x9f7d2df2e50bf58f,0xdf7cf374f36e2df7,0x7f3b37f5eded5e13,0x7f3b37f53b3b53b3,0x37f3bbd2df37f3b3,0xe5ed5ed5ed537f3b,0x5ed559cfed5511f0,0x2df5eded5ce2dfed,0xd6fed2df5e52df2e,0xffd2df2a2df122df,0xdf8cf53cf93f7e2d,0x8e2df56bf5bf5ae2,0xdf9e2df3e2dfabf5,0x790df790df66f402,0xdf0e3790df10e3b1,0xfc92df043df19dc2,0x52df753df15591b6,0x79f8d2df51952df8,0xa12df812df873df1,0xf1eded1551913df1,0x3b53b790df3b790d,0xb790df3b790df53b,0xf3b333f2df790df3,0xd15151ed1ed1790d,0xf2df5350e351ed1e,0xf8f2df4f2df53bf6,0x9f335f2dffbf222d,0xf35172df59f2df51,0x2dfb82dfbbf3af2d,0xfcafe7f3bf2df37f,0x3df30f4cf503df30,0xf2dfe92df803df10,0xf91f2bfa03df91ff,0xdfb12dfe03df303d,0x903df30f0ec0f003,0xfb03df30f5cf30f,0xf30ff03df30f91f3,0x1f3f2df3330fbd2d,0x3df91fc4fc03df9,0x3703df0cf8af05f6,0xf91f113df91fc6f3,0x3d03dfcbf3391fc8,0xb70ff7fdaf3213df,0x9ecf93b0e97becf7,0x7becf7ba0f9ecf3e,0x3dfecf7becf7becf,0xf0e9ecf7becf7b60,0x23df70f3e959343d,0xfa23df70fa0f70f8,0xfc23df70fed2df70,0x9e53df3e94f2df70,0xf93930e933f9950e,0xdf2e9f23df99ac2d,0xdfa0fdb2df6e9033,0xdfa0f572dfa0fb23,0x923dfe82dfa0fd23,0xa1fe32dfe5fe23df,0xb9f93b0e97bb9f7b,0xbb9f7b32f9b9f3e9,0xdfb9f7bb9f7bb9f7,0x3df0e9b9f7b33703,0xf0e9833df1e95964,0xa1f32fa1f433dfa1,0xa1ffd2dfa1f633df,0x3df0e90e35f2df33,0xe9783df0e950e916,0xdf6e973f993b2df0,0x3df32f990e3936a2,0xf3332f672df32f73,0x85eaf33533dff82d,0xd80df22d80df95ed,0xd80df23b2d80df89,0xdf8d80df53b853b8,0xf8903dfd80df8d80,0x952959d80df8d80d,0xed5ed5ed5ed2e52e,0x92a8f9b93df29552,0x33df9236f9c93df2,0x63df2555c2df2928,0x3df52762df662df6,0x2dfc83df2243df14,0x443dfd8f2e22dfd2,0x5b6f23d5f32543df,0x43df5872df5843df,0x43df743df092df59,0xe51e3b1e5fafa7fa,0x3df2e3b553b53b4,0x63df5909fe51e3bb,0xf953df823df55956,0xfa53df433df1cf9a,0x5a93df2e50c2dfa3,0xe50bf0e5693df7e,0xdf853df952df5353,0x2953b85e3ff5fb53,0x3b23a0df85dd8592,0xf83a0df3b83a0df2,0x8c03df3a0df83a0d,0x3df293a0df83a0df,0x3df23e53d2df92b9,0x3df56d2df69f5266,0xf5463df52e2df536,0xf955252995996f2d,0x29291b2df292f23d,0xfdd5dd5dd5dd50e9,0xf793df2d53dfc53d,0xdff53df38f2baf46,0xf352df2394f32063,0xd08fb7f563df263d,0xf1e41fad41f41fa,0xb0e41f00f41f41f0,0x3df2e41f3b0e41f3,0x43dfad41f41f33d0,0xfad853dfad39fad7,0xdb73df763df5ad00,0x63dfad79f9d2df5a,0xf2df33ad3e2dfad8,0xf00f88f263df00f7,0xf683df963df9723d,0x3dfe8ff92df9c22d,0xfaa2dfaafa63df92,0xf500f1c2df33533d,0x2df500ff83dfb63d,0xfc63df00f96fa6,0xe3dbf3300fa72df,0x3d63df390ff3f76f,0x7f5eded5f3f76f0e,0x7f53b3b53b27f3b2,0x3b27f27f3b27f3b2,0xf27f3b3b27f27f3b,0xd527f3b27f3bf03d,0x9cfed55ed3e5ed5e,0xdf5ed5ed59cfeded,0x73dfa23df5d4f363,0xf9233dff8f622dfc,0xf9612dfc83dfd73d,0xdf633df5b2df4b2d,0x3dfe6f529fc5f083,0xacf557bfb72df589,0x58bf382df55693df,0xdf0e5292df5183df,0x842df06f283df863,0x3383dfa73df973df,0xa12df912df3c02df,0x871f9229804f801f,0x4f8804f804f804f,0x5f04f3b804f23b2,0x2c93df2904f804f8,0xf01f953df01f59f9,0xd6f01fc73df01f71,0xe2df52c83df2501f,0x1f983df01fee2dfd,0x33df9929298f2df0,0x2909f33f209f2990,0x2df71f883df71f29,0xdf52793df2571fc7,0xa83df71f682df582,0xa63df0e9392df71f,0x3df942dfc3fb83df,0xaf231af32583df48,0xb55f3b55f53b3b54,0xb3b55f555f0edd53,0x3b55f55f3b3b55f3,0xf55f3b3b55f55f3b,0xf555f3b55f3b113d,0x5a93df5549f5843d,0x8cf5893dfe6f5dd5,0xdfeda13df55ae2df,0xffe2df55693df093,0xf52f2df1f2df0f2d,0x5dddd59f2df5293d,0xf722df883dfb23df,0xf193df9333dfca2d,0x2df6b2df92af793d,0xf87f393df733df7b,0xdf4fdd55dd554c2d,0xdfdd5dddd5f4fddd,0x493dfc63df0e5592,0x3dfd83dfa42df16f,0x12df3c7f3593dfe8,0xbfa0df1eded13af2,0xdf53b3b53bfa0df3,0xf4e33bfa0df3bfa0,0x33b2e3513df3fa0d,0xed15151ed1ed1c0f,0xd3e353ce2dfed1ed,0x23df598f463df53e,0xea2df822df983dfc,0x3df56c2df2e392e3,0x492df2e3e72df529,0xdf3692df2e3dd353,0x3f63df318f2e3792,0xb0df810e3d42df2e,0xdf70b0df87922910,0xdf4e380b0df80b0,0x33b33232613df30b,0x171a53df19221c0f,0x252e37e2df1083df,0x9292929cf2df3323,0xdf7373f2320e3932,0x23252e3f72df7393,0x2073df2e3892df33,0x13b3b10e328f3323,0xd53b2a0df3b2a0df,0x3b2a0df52a0df0ed,0x32a0df4e33b2a0df,0xf1c0f33b2e3713df,0x3df151516cf1943d,0xaf2df2e38e2df118,0x5dddd5df2df2e353,0x2dfd3fa83dfd23df,0xd57c2df2e392e3fa,0xdf3e3dd3e353dd5d,0x81f10e3b4f2e3173,0x81f81f71e81f181f,0x213df381f31e81f7,0xb2e3813df381f3e3,0xd2df1a43df1c0f33,0x1283df171b53df12,0x353bf2df2e39e2df,0x4bf563df7ef2df2e,0xdf26fb83dfe23df7,0x2e3933df392e30b2,0x93df79c2df38c2df,0xdf2e352e3082df74,0x390f3e3d63df3992,30]) b3z b8H b8K rfl (by decide+kernel)
def b8Y:=toC16 b4U
theorem b8L:26=b4U.length:=rfl
def b7B:=[a6g]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem b7C:LevelN true b3w 10 b7B:=levelStep_fast (nl:=26) (nx:=b8Y) (decHints b3A 55 [0xd1ec0fedc0fc0fed,0x4f2ec0fddc0fc0fd,0xfed402dfed1ec0fa,0xb7fedddede5fed0a,0xd97fed16fedb3fed,0x6f202dfdda3fa7fd,0x2df302dfd5f84f0,0x5fddc3fdd94fb5fc,0x7ff5f87fdd1afddc,0x93f74fc]) b3z b8I b8L rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem c4P:LowN true b3x b3w 11:=lowSearch b3y b7C (by decide+kernel)
def T_raw:=17279748776509033472
def wit:Circuit:=⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool, wit.eval (List.ofFn x)=fOf T_raw x:=witOK_sound wit_legal (by decide+kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13:=⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t):13 ≤ t:=by
  by_contra! hlt; exact tooSmall_two_not (T:=T_raw) (Tp:=b3w) (V:=13) (p0:=32) (p1:=33) (p2:=37) (p3:=53) (by decide+kernel) (by decide+kernel) b3y (by change LowN true b3x b3w 11; exact c4P) h hlt
end PEqualNP.Outside.V_meta_127207__k13

theorem PEqualNP.Outside.V_meta_127207__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17279748776509033472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17279748776509033472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127207__k13.upper, PEqualNP.Outside.V_meta_127207__k13.lower⟩
