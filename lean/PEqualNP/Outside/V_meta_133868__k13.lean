import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133868__k13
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
def g_bank:=gB [0xffcc0000ffcc0000ffffccccffffcccc0000ffcc0000ffccfff0fff0fff0fff000ff000000ff00003333000033330000ffffff00ffffff00ffccffccffccffcc,0xccffccccccffcccccccc0000cccc0000ffffaaaaffffaaaa5555000055550000ccccc0c0ccccc0c0ffccffc0ffccffc0fffff0f0fffff0f00c0c0c0c0c0c0c0c,0xff00cc00ff00cc3300330033003300ffccff00ffccff008888888888888888ffff0c0cffff0c0cbbbbaaaabbbbaaaa0000fff00000fff00000cccc0000cccc,0xffffffccffffffcc00330000003300003333cccc3333ccccffaaffaaffaaffaa0000ff000000ff0000cc00cc00cc00cc22222222222222224444444444444444,0xff00ffccff00ffccfcfcfcfcfcfcfcfc8888aaaa8888aaaaccccffccccccffcceeeeeeeeeeeeeeeeff000000ff000000aaaaeeeeaaaaeeeeaaaaffeeaaaaffee,0xf000f000f000f00ff55ff00ff55ff0000aa00aa00aa00aa3333330033333300ff33ff00ff33ff0000ff000c00ff000c0f0c0f0c0f0c0f0cff0cff0cff0cff0c,0xffc00000ffc0cc00cccccc00ccccffccccccffcccccc00ff00f000ff00f05544554455445544ccc0ccc0ccc0ccc0ff44ff44ff44ff44aabbaaaaaabbaaaa,0xf0fff0f0f0fff0f0fffffff0fffffff000ff00aa00ff00aa3333222233332222aaaa2222aaaa22227777000077770000aaaa0000aaaa0000ddccddccddccddcc,0xbbaabbaabbaabbaaffcc000cffcc000ccc00cc00cc00cc003300ffcc3300ffcc3333ffcc3333ffccffccf0c0ffccf0c077772222777722220000aaaa0000aaaa,0xffff00ccffff00ccddddccccddddcccc00000f0c00000f0cccccccc0ccccccc0aaaa0022aaaa0022bbbbeeeebbbbeeeeccff0000ccff0000ffeeffeeffeeffee,0xf3f3f0f0f3f3f0f000000c0c00000c0c0cff0c0c0cff0c0ccccc000ccccc000c3300ff003300ff0000f000f000f000f000ffff0000ffff00dddd0000dddd0000,0x5500550055005500ffffff0cffffff0caaffaaaaaaffaaaaffff00aaffff00aa5555444455554444f000f000f000f000fc00fc00fc00fc00ffff2222ffff2222,0xf0f0c0c0f0f0c0ccccc00cccccc00cc000000cc000000ccbbbb0000bbbb000033003f0033003f00ffffccc0ffffccc0aaaaffaaaaaaffaa7744774477447744,0xddcc0000ddccffff4444ffff4444c0ccc0c0c0ccc0c00033ffcc0033ffccff00ccccff00cccc33330c0c33330c0caa88ffccaa88ffcc88aa88aa88aa88aa,0xffff8888ffff8888ffff0f0cffff0f0c003300cc003300ccff22ff22ff22ff22cccccc00cccccc00ff550000ff550000ffffffaaffffffaacceecceecceeccee,0x8888cccc8888ccccaaff0000aaff0000aabb0000aabb0000aa00aa00aa00aa00ff330000ff330000cccc8888cccc8888aa88aa88aa88aa885555550055555500,0xffffcc00ffffcc00ffff0022ffff0022ffccaa88ffccaa88ff00ffaaff00ffaacccceeeecccceeee33330f0c33330f0c33cc33cc33cc33ccbbbbbbaabbbbbbaa,0xcfcccfcccfcccfccfcf0fcf0fcf0fcf033ff000033ff0000002200220022002288cc88cc88cc88cccc44cc44cc44cc4455ff000055ff0000ffff3300ffff3300,0xcccc4444cccc44444444cccc4444cccc44ff444444ff4444ffffffc0ffffffc0aa88aaaaaa88aaaa0000ffee0000ffeef3f0f3f0f3f0f3f0ff88ff88ff88ff88,0xc0f0c0c0c0f0c0cfcfcf0f0fcfcf0f0fffcf0f0fffcf0f0ccc0fff0ccc0fff0ff440000ff440000ff00ff0cff00ff0c8888ffee8888ffee0300030003000300,0xccccffc0ccccffc0aaaaffeaaaaaffeabbbbffeebbbbffeebbaaffeebbaaffee00bb00aa00bb00aa00cc000000cc00005555aaaa5555aaaa00ffcccc00ffcccc,0xbbaabfaabbaabfaa0033000c0033000c00fc00fc00fc00fc3330333033303330ccfcccfcccfcccfc0055000000550000cc33cccccc33ccccccccff00ccccff00,0xffcc00ccffcc00ccff0c0c0cff0c0c0cf3c0f3c0f3c0f3c00033002200330022ccffcceeccffcceeffff5500ffff5500ddccd0c0ddccd0c0ccccfffcccccfffc,0xffff000cffff000cddcc0000ddcc0000aaaa8888aaaa8888ffffaa00ffffaa00aa00aaaaaa00aaaabbbb2222bbbb2222888888aa888888aa3333332233333322,0x33bb00aa33bb00aa00ff004400ff004400bb000000bb0000ffffff44ffffff44ffff5544ffff554488bb888888bb8888cc00ff00cc00ff00ff00cc00ff00cc00,0xaa000000aaaaaa00aaaaaa00aaffaaff00ffaaff000000ff440000ff44aaaaaaeeaaaaaaeeffddffccffddffccff33ff22ff33ff22eeffcccceeffcccc,0xaa22aa22aa22aa22dd00dd00dd00dd00770077007700770030303030303030300a0a0a0a0a0a0a0af2f2f2f2f2f2f2f2000c000c000c000caaaaaa00aaaaaa00,0xff0c0000ff0c5544ffcc5544ffcc2233000022330000ffffff22ffffff228888ffcc8888ffcc88880022888800223330fff03330fff00033002a0033002a,0x7777444477774444ffee0000ffee0000888822228888222203030c0c03030c0c00cc00c000cc00c0aaaaaa22aaaaaa22ddddddccddddddccccffcc00ccffcc00,0xfcccfcccfcccfcccf8f8f8f8f8f8f8f8cc44cccccc44ccccff88ffaaff88ffaa33ff00cc33ff00ccffdd0000ffdd0000fff0ccc0fff0ccc00d0c0d0c0d0c0d0c,0x2222fff22222fff2eeeee0e0eeeee0e04444eeee4444eeee0030fff00030fff0ff000c0cff000c0caaaae2e2aaaae2e2330c330c330c330c7766776677667766,0xff33ffccff33ffcc0c0c0f0c0c0c0f0c5577000055770000ffcc0c0cffcc0c0cffffddccffffddccccffccc0ccffccc0ffbbff00ffbbff00aaaafffaaaaafffa,0x333300223333002222ff222222ff222200ff002200ff00220c000c0c0c000c0c2233222222332222333333cc333333ccccffffccccffffccccffc0c0ccffc0c0,0x88bbaaaa88bbaaaa00f300f000f300f0ff55ff44ff55ff445d5d0c0c5d5d0c0c5555040455550404000f000c000f000c0000ffaa0000ffaa3f3f0c0c3f3f0c0c,0xfffcfffcfffcfffcc0f0c0f0c0f0c0f0f300f300f300f300faf0faf0faf0faf0f500f500f500f50003f003f003f003f03300000033000000eeeecccceeeecccc,0x5544554055445540ffeeffeaffeeffea7777774477777744bbbb0022bbbb0022ddccd5c0ddccd5c0aa88ffc0aa88ffc0ffeeffe0ffeeffe08888ffc88888ffc8,0xffccccc0ffccccc0333300cc333300cc0c0cff0c0c0cff0cccc4ccc0ccc4ccc000dd00cc00dd00cc5577002255770022aabb0022aabb0022aaff88ccaaff88cc,0xffddff00ffddff0088ff888888ff88886666666666666666ccddccccccddcccc444444cc444444ccccccf0c0ccccf0c0bbbbaeaebbbbaeae33333f0033333f00,0xaaa0fff0aaa0fff0fff5fff0fff5fff0ff88ffccff88ffccffcc5544ffcc5544ffccffeeffccffeeffccff88ffccff883333aaaa3333aaaabbbbbb00bbbbbb00,0xbbaaffaabbaaffaaccffc0f0ccffc0f0f0f3f0f0f0f3f0f0ffeeaaaaffeeaaaa0033ff000033ff00cccccceeccccccee0033cccc0033ccccff000c00ff000c00,0xffaa0000ffaa00000000eeee0000eeee00ee00ee00ee00eebbbb8888bbbb8888f3f3f3f0f3f3f3f0ff00f0f0ff00f0f0ff0fff0cff0fff0c0f0c0c0c0f0c0c0c,0x22f222f222f222f2c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0505050505050505000aa000000aa000011110000111100000000330000003300ffffeeeeffffeeee,0xf0fcf0fcf0fcf0fccf00cf00cf00cf00ff0aff0aff0aff0addd0ddd0ddd0ddd03f0c3f0c3f0c3f0c888a888a888a888accf0ccf0ccf0ccf033f033f033f033f0,0xffea0000ffea8880ddd08880ddd08888a0a28888a0a2abaaabaaabaaabaaaafeaafeaafeaafec0ccc0ccc0ccc0cc0c000c000c000c000ff00ff00ff00ff0,0x33ffc00033ffc0ffff330cffff330caaaaf0e2aaaaf0e203030f0c03030f0c3333ffc03333ffc03300ffc03300ffc0ffddffc0ffddffc02222ffe22222ffe2,0x2222ffee2222ffeee0eee0e0e0eee0e077777722777777228888fff88888fff8ff77ff22ff77ff22ffcc8888ffcc8888bbbbe2e2bbbbe2e2ccffc0ccccffc0cc,0xccff0c0cccff0c0c00330c0c00330c0ccc00ccc0cc00ccc0ff55ff04ff55ff04ddd5ccc0ddd5ccc0c8ccc0c0c8ccc0c000000d0c00000d0cffcc0088ffcc0088,0x33fff00033fff000330f0c00330f0c222233322222333277775544777755440c3f0c0c0c3f0c0cfffff3c0fffff3c000cc000c00cc000caaaafbaaaaaafbaa,0x7777770077777700ff77ff00ff77ff000c330c0c0c330c0cf0fffff0f0fffff000cc0c0c00cc0c0c00ff0c0c00ff0c0caabbaaeeaabbaaeeccffccf0ccffccf0,0xaeff0c0caeff0c0cfafff0f0fafff0f0ff5d0c0cff5d0c0c55ff040c55ff040c5dff0c0c5dff0c0cff444444ff444444bbbb00aabbbb00aadddddd00dddddd00,0x3300aa003300aaccff88aaccff88aa0033aaaa0033aaaa5555ffcc5555ffcc5555ff005555ff00ff44ffccff44ffccaaffa0f0aaffa0f0aaff080caaff080c,0x33ff000c33ff000cffffaeaeffffaeae00f3000000f30000005d000c005d000cff5dff0cff5dff0cffccff44ffccff44cc00cc44cc00cc4400cc008800cc0088,0x888888cc888888cccccccc44cccccc44cccccc88cccccc883333ff003333ff00ffffaa88ffffaa88000033cc000033ccffccff0cffccff0c0000f3000000f300,0xff00c000ff00c0ff00ff22ff00ff22ffaaff88ffaaff88fcfff0f0fcfff0f055555544555555440f0f0f0c0f0f0f0c0022aaaa0022aaaa330033cc330033cc,0xffccc0c0ffccc0c0333f0000333f0000fff3fff0fff3fff0ffbbffaaffbbffaaccccf0f0ccccf0f00f000f0c0f000f0c0055004400550044aaaabbaaaaaabbaa,0xddffccccddffcccc44cc44cc44cc44cceecceecceecceecc00ff008800ff0088445544444455444444cc444444cc444488cc888888cc88880033003000330030,0xffeeffaaffeeffaaffcc3300ffcc330000ffaaaa00ffaaaa5555cccc5555cccc7733000077330000ffff88ccffff88ccff55cc44ff55cc44ffddccccffddcccc,0xd0d0d0d0d0d0d0d0cceecccccceecccc444455444444554400cccccc00cccccc2222000022220000ff003300ff0033000000222200002222fffcfff0fffcfff0,0x2a2a2a2a2a2a2a2aeaeaeaeaeaeaeaea3232323232323232c8c8c8c8c8c8c8c84c4c4c4c4c4c4c4cececececececececb0b0b0b0b0b0b0b0f4f4f4f4f4f4f4f4,0x700070007000700f800f800f800f800c3ccc3ccc3ccc3ccbb22bb22bb22bb22bbeebbeebbeebbeefafafafafafafafa5454545454545454a8a8a8a8a8a8a8a8,0x8f888f888f888f8888f888f888f888f87770777077707770f888f888f888f888bb88bb88bb88bb887474747474747474f7f0f7f0f7f0f7f00f080f080f080f08,0x30fc30fc30fc30fc33023302330233022f222f222f222f22f222f222f222f222fdf0fdf0fdf0fdf00f020f020f020f020d000d000d000d00f200f200f200f200,0xa8aaa8aaa8aaa8aac4ccc4ccc4ccc4cccecccecccecccecc88a888a888a888a8f0ccf0ccf0ccf0cc0fcc0fcc0fcc0fcccfc0cfc0cfc0cfc0fc0cfc0cfc0cfc0c,0x30f030f030f030f0ff30ff30ff30ff308a8a8a8a8a8a8a8a3f003f003f003f00ffc0ffc0ffc0ffc0f0faf0faf0faf0fa5f005f005f005f00ffa0ffa0ffa0ffa0,0xafaaafaaafaaafaabbbabbbabbbabbbaa0aaa0aaa0aaa0aa0a000a000a000a00cc0ccc0ccc0ccc0caa0aaa0aaa0aaa0aaaa0aaa0aaa0aaa0f0c0f0c0f0c0f0c0,0xbbbbbb22bbbbbb2233000f0033000f00bbbbafaebbbbafae0033ff0c0033ff0c22330d0c22330d0c2232fff22232fff2776677627766776288bb00ee88bb00ee,0x554c000c554c000caa88ffeeaa88ffeecc33cc66cc33cc66ffccaa80ffccaa804455ccee4455ccee55ff550c55ff550c2233ddcc2233ddcc00bbff4400bbff44,0xcffff0c0cffff0c3333c0c03333c0c0ccffcc0cccffcc0c00fff30c00fff30c00ffff0c00ffff0c33ff330c33ff330c3333ff0c3333ff0c55550f0c55550f0c,0xff0f0c00ff0f0cf0ccf0c0f0ccf0c0ffcc00aaffcc00aa0033ffaa0033ffaa33333f0c33333f0cffee000effee000eaaaabbeeaaaabbeec0f3c0c0c0f3c0c0,0x8888a2a28888a2a23330ccc03330ccc0ff03ff0cff03ff0c0b0b0e0e0b0b0e0ebbbbaaeebbbbaaee00030f0c00030f0caa880022aa880022aabbffeeaabbffee,0xc0ccffc0c0ccffc08888882288888822bbbbbbeebbbbbbeec0ccccc0c0ccccc0aaaa002aaaaa002affff5540ffff554000ccffc000ccffc0ff00000cff00000c,0xff77ff44ff77ff4477770404777704040077002200770022f7f7f2f2f7f7f2f27f7f0c0c7f7f0c0cffbbff88ffbbff8800770044007700440c030c0c0c030c0c,0xccff4444ccff4444dddd0c0cdddd0c0ceeeeeee0eeeeeee0444444ee444444eeffffeee0ffffeee04477444444774444bbbbbb88bbbbbb8800bb008800bb0088,0xff550c04ff550c040088ffcc0088ffccccffcc44ccffcc4433bb008833bb0088ffffae0cffffae0c4444fff44444fff4bbbb0808bbbb0808bfbf0c0cbfbf0c0c,0xff55ffaaff55ffaa1111222211112222ddddeeeeddddeeee005500cc005500ccccccc4c0ccccc4c0ffff5d0cffff5d0cffff080cffff080cffff0d0cffff0d0c,0xff00cc44ff00cc44ff33ffaaff33ffaaffccaaaaffccaaaa3300774433007744ff55ffccff55ffccaaaaffccaaaaffcc5544ffee5544ffee005500aa005500aa,0xff00ffa2ff00ffa200ff00ae00ff00ae55555504555555040a080f0c0a080f0cff88ccccff88ccccddddc0c0ddddc0c0ccccaa88ccccaa88ccccff88ccccff88,0x5d5d5d0c5d5d5d0cf300f3c0f300f3c03fff0c0c3fff0c0c0055000400550004aaffaaaeaaffaaaeaaaa08aaaaaa08aaff330c00ff330c00ff005d00ff005d00,0x3322ffee3322ffeeaabbaa88aabbaa885577554455775544556655665566556633cc000033cc0000ffcccc00ffcccc000c5d0c0c0c5d0c0c0455040404550404,0x333f000c333f000c5544504055445040ffeefaeaffeefaea03000f0c03000f0c88aa002288aa0022ffee0022ffee00220022ffee0022ffeeffeef0e0ffeef0e0,0xff00cc0cff00cc0c555577445555774455556666555566661111444411114444003300f0003300f0ccffccaaccffccaa88bb88aa88bb88aabbbb88aabbbb88aa,0xcc33ff00cc33ff00bb88aaaabb88aaaa9999aaaa9999aaaaff0000ccff0000ccff00f0c0ff00f0c0ff00f3c0ff00f3c000ff33cc00ff33cc0f000c0c0f000c0c,0x333333aa333333aa555555cc555555cc555555aa555555aacc0000cccc0000ccaaffffaaaaffffaa00fffff000fffff0ffff3f00ffff3f005555444055554440,0xff110000ff110000ffff00eeffff00eef7f7f0f0f7f7f0f00077000000770000ffffff88ffffff88aa33aaaaaa33aaaacc55cccccc55ccccaa55aaaaaa55aaaa,0xddddd0d0ddddd0d0fdfdf0f0fdfdf0f0fffff2f2fffff2f200dd000000dd0000ee00eeeeee00eeeeeee0eee0eee0eee0ff00ffeeff00ffeeffeeff00ffeeff00,0x3333220033332200bb330000bb330000ffff44ccffff44cc1133000011330000ffffeeccffffeecc4444ff444444ff44fbfbf0f0fbfbf0f0ff004400ff004400,0x3377000033770000ffffcc88ffffcc8855ff50f055ff50f0bb33aa00bb33aa0055ff44cc55ff44ccae0cae0cae0cae0cf5fff0f0f5fff0f0fffffaf0fffffaf0,0x3311000033110000ffffcceeffffcceeccccffeeccccffeeffeeccccffeecccccc88ffaacc88ffaaffaacc88ffaacc88ccdd0000ccdd0000ffff3322ffff3322,0x5d0c5d0c5d0c5d0c4400cccc4400ccccfffff5f0fffff5f03333110033331100080c080c080c080cfff5f0f0fff5f0f033bb000033bb0000ffffcc44ffffcc44,0xff33aa22ff33aa2233ff22aa33ff22aa5550fff05550fff0aeae0c0caeae0c0cffeeffccffeeffcc77335500773355005500ddcc5500ddccddcc5500ddcc5500,0xaaaa0808aaaa0808775533007755330055dd00cc55dd00ccdd55cc00dd55cc003311330033113300008800cc008800cc0d0d0c0c0d0d0c0cf3f3f2f2f3f3f2f2,0xaaaaaa88aaaaaa8833ff30f033ff30f0ff33cc00ff33cc00f3fff0f0f3fff0f0bbffaaaabbffaaaafffffcf0fffffcf0f3f3c0c0f3f3c0c00000a2a20000a2a2,0xff00dd00ff00dd005544550055445500eeffaaaaeeffaaaafffff3f0fffff3f0fff3f0f0fff3f0f0ffbbaaaaffbbaaaa0f0f000c0f0f000c5555004455550044,0x8800aa008800aa88aaaaaa88aaaaaabbaaaaaabbaaaaaa0000ccc00000ccc05500554455005544ffaaffeeffaaffee00aa008800aa0088aaaa88aaaaaa88aa,0xeecceeeeeecceeeecc88cccccc88cccc0c0c000c0c0c000ceeeeffeeeeeeffeeeeeeeecceeeeeecc5544444455444444cc00cc0ccc00cc0caaaa000aaaaa000a,0x3322332233223322cc88cc88cc88cc88eeee0000eeee000088aa888888aa8888]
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
def s0_d_2:=s0s 15 [0x6a48237661d8875e1d68d53269d2bab0ea43a70e94b7461d0873e0d2878ca19]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
def s0_x_2:=toC256 s0_d_2
def s0_d_3:=s0s 12 [0xd482026053a14c834e1da85361806423050f]
theorem s0_l_3:LevelN true s0_T 3 s0_d_3:=levelStep_fast (nx:=s0_x_2) (s0h 12 3 [0x340d00d]) s0_cfg s0_l_2 rfl (by decide+kernel)
def s0_x_3:=toC256 s0_d_3
def s0_d_4:=s0s 1 [63]
theorem s0_l_4:LevelN true s0_T 4 s0_d_4:=levelStep_fast (nx:=s0_x_3) (s0h 6 3 [0]) s0_cfg s0_l_3 rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 5:=lowSearch s0_B s0_l_4 (by decide+kernel)

def s1_T:Nat:=0x6666666666666666
def s1_R:List Nat:=[0,1]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[1,2],[0,3])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide+kernel)
def s1_PM:List Nat:=[2,4]
def s1_QM:List Nat:=[1,8]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 0 3 4 5 15 s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in2 g_bank 10
def s1h:=Packed.hints s1_code
def s1_d_2:=s1s 1 [31]
theorem s1_l_2:LevelN true s1_T 2 s1_d_2:=levelStep_fast (nx:=[]) (s1h 0 3 [0]) s1_cfg (LevelN_nil true s1_T 1) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 3:=lowSearch s1_B s1_l_2 (by decide+kernel)

def s2_T:Nat:=0x3e3e3e3e3e3e3e3e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s2_B s1_B s1_L (by decide+kernel)
def s2_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[1,2,3,4,5],[0,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,16,32]
def s2_QM:List Nat:=[1,64,0x80]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 7 8 0x1249 0x7fff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 10
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [63]
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nx:=[]) (s2h 0 4 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 4:=lowSearch s2_B s2_l_3 (by decide+kernel)

def s3_T:Nat:=0x8e8e8e8e8e8e8e8e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[1,2,3,7],[0,4,5,6])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide+kernel)
def s3_PM:List Nat:=[2,4,8,0x80]
def s3_QM:List Nat:=[1,16,32,64]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 0 15 16 0x1111 0xffff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in3 g_bank 10
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [63]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=[]) (s3h 0 3 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 4:=lowSearch s3_B s3_l_3 (by decide+kernel)

def s4_T:Nat:=0xacacacacacacacac
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
def s4_Z:List SliceD:=[]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[2,3,5,7],[0,1,4,6])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide+kernel)
def s4_PM:List Nat:=[4,8,32,0x80]
def s4_QM:List Nat:=[1,2,16,64]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 0 15 16 0x1111 0xffff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 10
def s4h:=Packed.hints s4_code
def s4_d_2:=s4s 1 [63]
theorem s4_l_2:LevelN true s4_T 2 s4_d_2:=levelStep_fast (nx:=[]) (s4h 0 3 [0]) s4_cfg (LevelN_nil true s4_T 1) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 3:=lowSearch s4_B s4_l_2 (by decide+kernel)

def s5_T:Nat:=0x2e2e2e2e2e2e2e2e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[1,2,3,5],[0,4,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[2,4,8,32]
def s5_QM:List Nat:=[1,16,64,0x80]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 15 16 0x1111 0xffff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 10
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 1 [63]
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nx:=[]) (s5h 0 3 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 3:=lowSearch s5_B s5_l_2 (by decide+kernel)

def s6_T:Nat:=0x8bf28bf28bf28bf2
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x1111111111111111,3,[2,3],false):=mkSlice (w:=0) s6_B s1_B s1_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f,4,[0,3,1],false):=mkSlice (w:=0) s6_B s3_B s3_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s6_B s2_B s2_L (by decide+kernel)
theorem s6_s_3:SliceProp true s6_R s6_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s6_B s4_B s4_L (by decide+kernel)
theorem s6_s_4:SliceProp true s6_R s6_T (0xff00ff00ff00ff00,3,[2,1,0],true):=mkSlice (w:=8) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_5:SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,5,[2,3,1],true):=mkSlice (w:=1) s6_B s0_B s0_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x1111111111111111,3,[2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,3,1],false),(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,3,[0,2,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true),(0xaaaaaaaaaaaaaaaa,5,[2,3,1],true)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
 · exact s6_s_3
 · exact s6_s_4
 · exact s6_s_5
def s6_C:=uC [0x10320a11c2028144088284084020510f08340a01a2088140384150288210510d08240a21a1068142304050288290508220a2024142008284090508320a20c414028040060080080018]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[1,4,5,6,7,8,9,11,15],[0,2,3,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def s6_QM:List Nat:=[1,4,8,0x400,0x1000,0x2000,0x4000]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 24 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (125,9) else (47,9)) else (bif bt v 8 then (46,9) else (45,9))) else (bif bt v 7 then (65543,8) else (104,8))) else (bif bt v 6 then (bif bt v 7 then (97,8) else (42,8)) else (65540,7))) else (bif bt v 5 then (bif bt v 6 then (65538,7) else (103,7)) else (bif bt v 6 then (94,7) else (40,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (12,7) else (11,7)) else (bif bt v 6 then (10,7) else (9,7))) else (bif bt v 5 then (65539,6) else (6,6)))) else (bif bt v 3 then (bif bt v 4 then (65536,5) else (8,5)) else (65544,4))) else (bif bt v 2 then (bif bt v 3 then (65542,4) else (65537,4)) else (bif bt v 3 then (7,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65541,3) else (1,3)) else (0,2)))
def s6s:=Packed.states g_in4 g_bank 10
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 22 [0x3bb1b11e40d1916a6bd92ee5621db9034c91f223a55d2623d53a645990841669d1285c42a56052b040d168aa345425314fa262059b23e130d68a53e02cd4242261ab3e3]
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nx:=[]) (s6h 0 27 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl (by decide+kernel)
def s6_x_3:=toC256 s6_d_3
abbrev s6L4:=LevelN true s6_T 4
theorem s6g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s6_T 3 24 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s6_PM s6_QM s6_C16 s6_x_3 Wp hs=true):s6L4 Wp:=levelStep_fast (nx:=s6_x_3) hs s6_cfg s6_l_3 rfl h
def s6d4_0:=s6s 32 [0x5a978e95896f4c3d11fbc82d4dcd2ac5b79e3e55d42dbcd1f505656de58f9df50b6f247c91a843c758826282ccb629582142ce63c54dde4109f30d5adbc30f047c90de4f77e1de8f8a54106e77563b]
set_option maxHeartbeats 0 in
theorem s6l4_0:s6L4 s6d4_0:=s6g4 (s6h 14 27 [0x4822d77831996759]) (by decide+kernel)
def s6d4_1:=s6s 32 [0x166c72b2a9991662059a3cad92c52b042c698d14c8a5608116b398f7d1bbc2958e55c7ca6ef122916a97bc82113a155de4f7ba6ded853e15487b23e48d059a6c52b044c647c98a5416a6b53deb8fcc35ab6f55f]
set_option maxHeartbeats 0 in
theorem s6l4_1:s6L4 s6d4_1:=s6g4 (s6h 26 29 [0xa03c863c58719c822181c7e2c61854]) (by decide+kernel)
def s6d4_2:=s6s 32 [0x816ac73be422e921031b262979052911d16a87c642156a5c8fa1592d88f20d954eb137790422b450bc9e48c0b31487c8e8b34b95b4167791e4c50598a5408298f850475098a5e615b53ce2059b7]
set_option maxHeartbeats 0 in
theorem s6l4_2:s6L4 s6d4_2:=s6g4 (s6h 20 37 [0x78a182da614d0cb38f3c1bd4df4e5]) (by decide+kernel)
def s6d4_3:=s6s 32 [0x3ebbc9b23e2950ac6f25cabbe94d91f3710a9575588083be8bc448c5aa5ef20a541082d5116a1231a2845a848c47a3a2d59623da36481a2af589bbc82d4f4d7ac597ce1f28faca4823e855c45adaa30a85f]
set_option maxHeartbeats 0 in
theorem s6l4_3:s6L4 s6d4_3:=s6g4 (s6h 35 32 [0x147804bb5070ba820208dfcfeff7f8dfe6fe7f00af62f8a28b]) (by decide+kernel)
def s6d4_4:=s6s 4 [0x15a9314dbefbc9d23eacd0fb6f3b]
set_option maxHeartbeats 0 in
theorem s6l4_4:s6L4 s6d4_4:=s6g4 (s6h 6 48 [0x31ad5ca19d]) (by decide+kernel)
def s6_d_4:=((s6d4_0++s6d4_1)++(s6d4_2++(s6d4_3++s6d4_4)))
theorem s6_l_4:s6L4 s6_d_4:=(LA (LA s6l4_0 s6l4_1) (LA s6l4_2 (LA s6l4_3 s6l4_4)))
def s6_x_4:=toC256 s6_d_4
abbrev s6L5:=LevelN true s6_T 5
theorem s6g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s6_T 4 24 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s6_PM s6_QM s6_C16 s6_x_4 Wp hs=true):s6L5 Wp:=levelStep_fast (nx:=s6_x_4) hs s6_cfg s6_l_4 rfl h
def s6d5_0:=s6s 32 [0x2f20b5b48fd42f20a541082d47ca2290bc820d3a2270aac3f30fc42f20a541082d57d624c64b66b40e906942f20a541082d57d624c50b66ac1210775f]
set_option maxHeartbeats 0 in
theorem s6l5_0:s6L5 s6d5_0:=s6g5 (s6h 217 27 [0x13deb80c95c322c82b8b2a371fe884383b89b9a03160ae26e03a518770104e671ce9f111d1fcab9f4838b051c5cb1650b6adf8542a22749d80b8a5304cb44f1f0c5ca1822ac14f92b26619dec4f57c594d51e8aea8b038c96a2ad212d54b1412923abea175330de19d3ca0a73883ca82ea25095933]) (by decide+kernel)
def s6d5_1:=s6s 32 [0x52a08416abe0045adac3effc3dc8e8f88352aeab43fd3efec76f2085f58416d158a02602621c9856d11786859a5e5f14a8fb885f5853045adbf90fddf]
set_option maxHeartbeats 0 in
theorem s6l5_1:s6L5 s6d5_1:=s6g5 (s6h 240 80 [0xa86f5455c1f9c827c40ee4170414716dfc21f994d5050dbe0650101e717b3670471727c53cb857a51701e9df05548aa311c2f1284928fd6f820da7af9fa88589e25a0e4fd48102217378759c45ad154ac5164d5af7e130a81c0555d05a3d79a3379210c37c13cdf9068f33e4f33330f360beb0d10655082c86a710a0c982a7bc,0x2bd538cd1a3a556]) (by decide+kernel)
def s6d5_2:=s6s 32 [0x7dc45e468aca6448067e205aabde077c2f20a541082d5116ac46891ac5f6868a08f589dbc82d57d6345b001579f35e75aa490052f20b53f00b13622ef3f]
set_option maxHeartbeats 0 in
theorem s6l5_2:s6L5 s6d5_2:=s6g5 (s6h 200 126 [0x27a929b565d0459a21632f354f4ade5e688d746ea7c933a837cd023efe41cae087ea233a2b01c9a218b579c197babf48ebf3c425f8385cbecbed2db3d266f5a74381d25ddc4229d6d1810e710e0b9bb93508573e3373a7c468b8278e6a2e18a6af1a433e5dde54511c9bf2a5e2105272725a70edd1080e2c4b02bcc501272504]) (by decide+kernel)
def s6d5_3:=s6s 13 [0xad4af1314688fa2b348169024fef0a557107e0387d9573f015d]
set_option maxHeartbeats 0 in
theorem s6l5_3:s6L5 s6d5_3:=s6g5 (s6h 96 50 [0x9ed833c09ed8e0326c092d813bbae04cec096d8815e201fb60386d4e243a204b6c1027360139b01b3603aec6b8b55c04bd809bb026f604d6d6009fb0063d8133b90253604c6e7108f296fb710affa24013b628344097d8296ea24ff8a9c483454]) (by decide+kernel)
def s6_d_5:=((s6d5_0++s6d5_1)++(s6d5_2++s6d5_3))
theorem s6_l_5:s6L5 s6_d_5:=(LA (LA s6l5_0 s6l5_1) (LA s6l5_2 s6l5_3))
def s6_x_5:=toC256 s6_d_5
def s6_d_6:=s6s 18 [0x5e02940802d42c0d000022c1a90404c0a745a03e41a70a6c320a1f]
set_option maxHeartbeats 0 in
theorem s6_l_6:LevelN true s6_T 6 s6_d_6:=levelStep_fast (nx:=s6_x_5) (s6h 280 27 [0x139a8f546b5d6da33a05497fb0f44bede9e9a6cc574d689471a9ee88148def474ce30476710e8bf44b7823e76a1526879b5b761cd0b52eb2a623162186b4b7a72a19b289a7076de4cd53333aa28a68079c538e7670db0a8586282999a3334280eb389b78bf4ae9ed3e18b2b38b05330de2c14d1f0c59f0c3331660a66738b305,0xfb7762dabe7acd73b1749bb436ae85bd593546ddd95f6998b5ccfc92ebed449274a9bc76eea8a18a85819f0e34c8c63a0ab6]) s6_cfg s6_l_5 rfl (by decide+kernel)
def s6_x_6:=toC256 s6_d_6
def s6_d_7:=s6s 1 [0x7f]
theorem s6_l_7:LevelN true s6_T 7 s6_d_7:=levelStep_fast (nx:=s6_x_6) (s6h 11 27 [0xa66666666b5]) s6_cfg s6_l_6 rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 8:=lowSearch s6_B s6_l_7 (by decide+kernel)

def s7_T:Nat:=0xbebebebebebebebe
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s7_B s1_B s1_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[1,2,3,4,5,7],[0,6])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,4,8,16,32,0x80]
def s7_QM:List Nat:=[1,64]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 3 4 0x555 0xfff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 10
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [63]
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 4:=lowSearch s7_B s7_l_3 (by decide+kernel)

def s8_T:Nat:=0x8bfe8bfe8bfe8bfe
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x1111111111111111,3,[2,3],false):=mkSlice (w:=0) s8_B s1_B s1_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0x505050505050505,3,[1,3],false):=mkSlice (w:=0) s8_B s1_B s1_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s8_B s7_B s7_L (by decide+kernel)
theorem s8_s_3:SliceProp true s8_R s8_T (0xff00ff00ff00ff00,3,[2,1,0],true):=mkSlice (w:=8) s8_B s5_B s5_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x1111111111111111,3,[2,3],false),(0x505050505050505,3,[1,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
 · exact s8_s_3
def s8_C:=uC [0x60080080004]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[1,2,3,4,5,6,7,8,9,11,15],[0,10,12,13,14])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[2,4,8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def s8_QM:List Nat:=[1,0x400,0x1000,0x2000,0x4000]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 4 31 32 0x4210842108421 0x7fffffffffffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (65538,6)) else (65539,5)) else (bif bt v 4 then (11,5) else (9,5))) else (bif bt v 3 then (65541,4) else (7,4))) else (bif bt v 2 then (65544,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s8s:=Packed.states g_in4 g_bank 10
def s8h:=Packed.hints s8_code
def s8_d_2:=s8s 1 [0x1315bac3e]
theorem s8_l_2:LevelN true s8_T 2 s8_d_2:=levelStep_fast (nx:=[]) (s8h 0 7 [0]) s8_cfg (LevelN_nil true s8_T 1) rfl (by decide+kernel)
def s8_x_2:=toC256 s8_d_2
def s8_d_3:=s8s 11 [0x1034755c94c56e9545e2cd072b6c166a39823d61f455c8ecc23e93102cd0f30acb3]
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nx:=s8_x_2) (s8h 2 7 [25]) s8_cfg s8_l_2 rfl (by decide+kernel)
def s8_x_3:=toC256 s8_d_3
def s8_d_4:=s8s 16 [0x11f05641233ed08f58bb487c98a15b445e82ccde62c532620598fde4106f3163b]
theorem s8_l_4:LevelN true s8_T 4 s8_d_4:=levelStep_fast (nx:=s8_x_3) (s8h 24 7 [0xe66e7256042cc8d9428d9b8]) s8_cfg s8_l_3 rfl (by decide+kernel)
def s8_x_4:=toC256 s8_d_4
def s8_d_5:=s8s 9 [0xbc04058001f3521ef300bf0e1f]
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nx:=s8_x_4) (s8h 58 7 [0xeb5c83e238cb05166ae563441bf0da071a1788408c9e6]) s8_cfg s8_l_4 rfl (by decide+kernel)
def s8_x_5:=toC256 s8_d_5
def s8_d_6:=s8s 1 [0x7f]
theorem s8_l_6:LevelN true s8_T 6 s8_d_6:=levelStep_fast (nx:=s8_x_5) (s8h 10 7 [0x14a10b4]) s8_cfg s8_l_5 rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 7:=lowSearch s8_B s8_l_6 (by decide+kernel)

def s9_T:Nat:=0x188018801880188
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f,5,[0,1,3],false):=mkSlice (w:=0) s9_B s0_B s0_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s9_s_0
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[8,0x80,0x100]
def s9_QM:List Nat:=[1,2,4,16,32,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 0x1fff 0x2000 0x4002001 0x7fffffffff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in4 g_bank 10
def s9h:=Packed.hints s9_code
def s9_d_5:=s9s 1 [0x7f]
theorem s9_l_5:LevelN true s9_T 5 s9_d_5:=levelStep_fast (nx:=[]) (s9h 0 4 [0]) s9_cfg (LevelN_nil true s9_T 4) rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 6:=lowSearch s9_B s9_l_5 (by decide+kernel)

def s10_T:Nat:=0x2c2c2c2c2c2c2c2c
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s10_B s1_B s1_L (by decide+kernel)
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
def s10s:=Packed.states g_in3 g_bank 10
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [63]
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nx:=[]) (s10h 0 4 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 4:=lowSearch s10_B s10_l_3 (by decide+kernel)

def s11_T:Nat:=0x1e1e1e1e1e1e1e1e
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s11_B s1_B s1_L (by decide+kernel)
def s11_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[1,2,3,4],[0,5,6,7])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,4,8,16]
def s11_QM:List Nat:=[1,32,64,0x80]
def s11_C16:=toC16 s11_t.cuts
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 15 16 0x1111 0xffff s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in3 g_bank 10
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [63]
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nx:=[]) (s11h 0 4 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl (by decide+kernel)
theorem s11_L:LowN true s11_R s11_T 4:=lowSearch s11_B s11_l_3 (by decide+kernel)

def s12_T:Nat:=0x3ec03ec03ec03ec
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0x505050505050505,3,[1,3],false):=mkSlice (w:=0) s12_B s1_B s1_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s12_B s10_B s10_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s12_B s11_B s11_L (by decide+kernel)
def s12_Z:List SliceD:=[(0x505050505050505,3,[1,3],false),(0x3333333333333333,4,[0,3,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,32,64,0x80,0x100,0x200]
def s12_QM:List Nat:=[1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 3 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (1,1) else (0,1))
def s12s:=Packed.states g_in4 g_bank 10
def s12h:=Packed.hints s12_code
def s12_d_5:=s12s 1 [0x7f]
theorem s12_l_5:LevelN true s12_T 5 s12_d_5:=levelStep_fast (nx:=[]) (s12h 6 6 [20]) s12_cfg (LevelN_nil true s12_T 4) rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 6:=lowSearch s12_B s12_l_5 (by decide+kernel)

def s13_T:Nat:=0xacfaacfaacfaacfa
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,1,9)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s13_B s10_B s10_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s13_B s7_B s7_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,3,[1,0,3],false):=mkSlice (w:=0) s13_B s4_B s4_L (by decide+kernel)
theorem s13_s_4:SliceProp true s13_R s13_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s13_B s4_B s4_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,3,[1,0,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
 · exact s13_s_3
 · exact s13_s_4
def s13_C:=uC [0x40060080080005]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[1,3,4,5,6,7,10,11,13,15],[0,2,8,9,12,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[2,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s13_QM:List Nat:=[1,4,0x100,0x200,0x1000,0x4000]
def s13_C16:=toC16 s13_t.cuts
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 5 63 64 0x41041041041041 0xfffffffffffffff s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (2,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s13s:=Packed.states g_in4 g_bank 10
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [0x103dd]
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nx:=[]) (s13h 0 8 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl (by decide+kernel)
def s13_x_3:=toC256 s13_d_3
def s13_d_4:=s13s 1 [0x179f]
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nx:=s13_x_3) (s13h 4 8 [0xc3]) s13_cfg s13_l_3 rfl (by decide+kernel)
def s13_x_4:=toC256 s13_d_4
def s13_d_5:=s13s 1 [0x7f]
theorem s13_l_5:LevelN true s13_T 5 s13_d_5:=levelStep_fast (nx:=s13_x_4) (s13h 7 8 [0x61d08]) s13_cfg s13_l_4 rfl (by decide+kernel)
theorem s13_L:LowN true s13_R s13_T 6:=lowSearch s13_B s13_l_5 (by decide+kernel)

def s14_T:Nat:=0x88bbffe288bbffe2
def s14_R:List Nat:=[0,1,2,3,4]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,0,16)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0x1010101010101010,3,[3,4],false):=mkSlice (w:=4) s14_B s1_B s1_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0xff000000ff,3,[2,0,1],false):=mkSlice (w:=0) s14_B s4_B s4_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0x50005000500050,3,[1,4],false):=mkSlice (w:=4) s14_B s1_B s1_L (by decide+kernel)
theorem s14_s_3:SliceProp true s14_R s14_T (0xcc00cc00cc00cc,3,[0,2,4],false):=mkSlice (w:=2) s14_B s4_B s4_L (by decide+kernel)
theorem s14_s_4:SliceProp true s14_R s14_T (0xf0f00000f0f00000,3,[3,1,0],true):=mkSlice (w:=20) s14_B s5_B s5_L (by decide+kernel)
theorem s14_s_5:SliceProp true s14_R s14_T (0xa0a0a0a0a0a0a0a,5,[3,4,1],true):=mkSlice (w:=1) s14_B s0_B s0_L (by decide+kernel)
theorem s14_s_6:SliceProp true s14_R s14_T (0x55005500550055,4,[2,4,1],false):=mkSlice (w:=0) s14_B s10_B s10_L (by decide+kernel)
theorem s14_s_7:SliceProp true s14_R s14_T (0xf000f000f000f0,4,[0,1,4],false):=mkSlice (w:=4) s14_B s7_B s7_L (by decide+kernel)
theorem s14_s_8:SliceProp true s14_R s14_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false):=mkSlice (w:=2) s14_B s4_B s4_L (by decide+kernel)
theorem s14_s_9:SliceProp true s14_R s14_T (0x101010101010101,3,[3,4],false):=mkSlice (w:=0) s14_B s1_B s1_L (by decide+kernel)
theorem s14_s_10:SliceProp true s14_R s14_T (0x303030303030303,4,[0,3,4],false):=mkSlice (w:=0) s14_B s2_B s2_L (by decide+kernel)
theorem s14_s_11:SliceProp true s14_R s14_T (0xff00ff00ff00ff,6,[0,2,4,1],false):=mkSlice (w:=0) s14_B s13_B s13_L (by decide+kernel)
theorem s14_s_12:SliceProp true s14_R s14_T (0xf000f000f000f,4,[0,4,1],false):=mkSlice (w:=0) s14_B s3_B s3_L (by decide+kernel)
theorem s14_s_13:SliceProp true s14_R s14_T (0x5555555555555555,6,[2,3,1,4],false):=mkSlice (w:=0) s14_B s12_B s12_L (by decide+kernel)
theorem s14_s_14:SliceProp true s14_R s14_T (0xf0f00000f0f0000,3,[3,1,0],true):=mkSlice (w:=16) s14_B s5_B s5_L (by decide+kernel)
theorem s14_s_15:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false):=mkSlice (w:=4) s14_B s8_B s8_L (by decide+kernel)
theorem s14_s_16:SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,6,[3,4,2,1],true):=mkSlice (w:=1) s14_B s9_B s9_L (by decide+kernel)
theorem s14_s_17:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f,8,[0,1,3,4],false):=mkSlice (w:=0) s14_B s6_B s6_L (by decide+kernel)
def s14_Z:List SliceD:=[(0x1010101010101010,3,[3,4],false),(0xff000000ff,3,[2,0,1],false),(0x50005000500050,3,[1,4],false),(0xcc00cc00cc00cc,3,[0,2,4],false),(0xf0f00000f0f00000,3,[3,1,0],true),(0xa0a0a0a0a0a0a0a,5,[3,4,1],true),(0x55005500550055,4,[2,4,1],false),(0xf000f000f000f0,4,[0,1,4],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0x101010101010101,3,[3,4],false),(0x303030303030303,4,[0,3,4],false),(0xff00ff00ff00ff,6,[0,2,4,1],false),(0xf000f000f000f,4,[0,4,1],false),(0x5555555555555555,6,[2,3,1,4],false),(0xf0f00000f0f0000,3,[3,1,0],true),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[3,4,2,1],true),(0xf0f0f0f0f0f0f0f,8,[0,1,3,4],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
 · exact s14_s_3
 · exact s14_s_4
 · exact s14_s_5
 · exact s14_s_6
 · exact s14_s_7
 · exact s14_s_8
 · exact s14_s_9
 · exact s14_s_10
 · exact s14_s_11
 · exact s14_s_12
 · exact s14_s_13
 · exact s14_s_14
 · exact s14_s_15
 · exact s14_s_16
 · exact s14_s_17
def s14_C:=uC [0x22430a844624415078088c3a0f08c10140a30e44460c878488c5a111822201004146444150888390519010542230a44461c878c391018b21e30a43c6248784091019018910562201a2088140784191008120a20a43c2088288210508320a31642c4188288290501c2024140680c0160280480800e01802804006008008002f,0x30a308844624201088c3882a1118b22232620a83c62c625088c888321118718542232430e20ac44414888c8882a0f01118b41612430284040c828888c3a1110518442212231683c408828888c321110d08340a01c20a8144008284011018710541e31220a844604878c191019010541e32420a84464c415088888c22111f,0x64a4c614612088498c5a1118818642231444441462d078488c521119108242232620484464c419088830c3a1102230e30c84404461d088c80c4882b0f18a10542230a316844a4c614611888c211110721e20c444618888c30c5a1118922202630e844248625088c884121019210541e22430a83c24062d088c48828403111e,0x41841d0280b8c3882b1108022202a32420ac3c208888c48c221118b10542220e31284464c201088c01111822221263148446444110888111109118842252230e30cc4444c6110884a8c5882b0f10508242232620e844644201088c888121110422252031220ac44434209028c984121118822212031284441c888c8883a111e,0x62c6290884688020508108042002a124316c3ca4c624621888888c3a0f111180422308314844248625078c90c4882b1111108242220c31684445c640415888c988021118818942220044485c62c615888c88c8082b0f28919010562211c202814418625088490c5a11013186422322200844414201088c98822111a,0x30e31684406464861c416078cb88884131119218710561e02e124316c4404062d089488c58c531101018942210431684404c6290894988284031129318910762202620e84462c444611888c50c2082b1109518a18462231230820ac4425462c6258890b8c2082b1108218942222030a844628444611888c40c2a1117,0x42e31030ac44444609088498490c5b1119218b10562231220484405481c625878c40888c231109701018b62230831684405c81c625888410c3a1109109018b62231610084460062d088828c984131118918042250e31220ac3c64c624415888c488284131118b01318662231030884462461d088cb8888c231117,0x264628444612088c488884031110519308062242e31420ac4425462c6298888884021118b102422102100814a2c614611888c58c121119710508062202631684426462c444612088c38888c331109501018b62221e10681485462c209889458c884131101519310561e22a326104c4464062c415889498c484131116,0x18b19110262262e122120317044650624414202088c49028c431118918710562232e222100c4462405c61c416089498c484031119410508062222a326100c44854628611888ca0c488284141101018542022a32620ec4462c04c61d888c48098c3b1119410508262250a310308c4406ca1c624416089420c4882b1114,0x9518b10662230e02630cc44a1c6242018884a8c58c231118a10519308282231402e30e20b04462441464c2020894c8c50c2082c1119308342030e322104c4462c6444198894c8c38098c341118a19310562250e322204c4404c611080c58c884031118b11108262242a316100c4405461c6198880a9488c38c341114,0x18a18710562231420a100c4462464c201888c40098c3311188187013186822316326100c4462c44461d888c40c38c331101518710561e31420a104c4485461c201888c58888c0311189188184622316326204c4445461c201888c48c988131118711108062210030e844a2c644201889438c4882b1114]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[1,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,23,27,31],[0,2,3,4,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s14_QM:List Nat:=[1,4,8,16,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s14_C16:=toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 292 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (110,11) else (95,11)) else (bif bt v 10 then (89,11) else (66,11))) else (bif bt v 9 then (bif bt v 10 then (52,11) else (44,11)) else (97,10))) else (bif bt v 8 then (bif bt v 9 then (83,10) else (81,10)) else (bif bt v 9 then (79,10) else (76,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (70,10) else (69,10)) else (bif bt v 9 then (68,10) else (64,10))) else (bif bt v 8 then (bif bt v 9 then (61,10) else (60,10)) else (bif bt v 9 then (57,10) else (51,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (49,10) else (47,10)) else (bif bt v 9 then (45,10) else (43,10))) else (bif bt v 8 then (bif bt v 9 then (41,10) else (40,10)) else (bif bt v 9 then (39,10) else (38,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (36,10) else (35,10)) else (bif bt v 9 then (34,10) else (33,10))) else (bif bt v 8 then (bif bt v 9 then (32,10) else (31,10)) else (bif bt v 9 then (26,10) else (24,10)))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (53,9) else (48,9)) else (bif bt v 8 then (46,9) else (37,9))) else (bif bt v 7 then (bif bt v 8 then (30,9) else (29,9)) else (bif bt v 8 then (27,9) else (25,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (23,9) else (22,9)) else (bif bt v 8 then (16,9) else (5,9))) else (bif bt v 7 then (28,8) else (21,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (20,8) else (19,8)) else (bif bt v 7 then (17,8) else (14,8))) else (bif bt v 6 then (bif bt v 7 then (10,8) else (9,8)) else (65540,7))) else (bif bt v 5 then (bif bt v 6 then (65538,7) else (18,7)) else (bif bt v 6 then (15,7) else (13,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (12,7) else (11,7)) else (bif bt v 6 then (4,7) else (3,7))) else (bif bt v 5 then (65544,6) else (65539,6))) else (bif bt v 4 then (bif bt v 5 then (8,6) else (6,6)) else (65542,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65541,5) else (7,5)) else (65543,4)) else (bif bt v 3 then (65537,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def s14s:=Packed.states g_in5 g_bank 10
def s14h:=Packed.hints s14_code
def s14_d_1:=s14s 2 [0x26657508c4d8a]
theorem s14_l_1:LevelN true s14_T 1 s14_d_1:=levelStep_fast (nx:=[]) (s14h 0 295 [0]) s14_cfg (LevelN_nil true s14_T 0) rfl (by decide+kernel)
def s14_x_1:=toC256 s14_d_1
def s14_d_2:=s14s 11 [0x2bb14c4008574f80c11426515d147c0482944998eb42446887406a0d8ee3e06918a9b945070833e]
theorem s14_l_2:LevelN true s14_T 2 s14_d_2:=levelStep_fast (nx:=s14_x_1) (s14h 4 295 [0x2f21d9]) s14_cfg s14_l_1 rfl (by decide+kernel)
def s14_x_2:=toC256 s14_d_2
abbrev s14L3:=LevelN true s14_T 3
theorem s14g3 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 2 292 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s14_PM s14_QM s14_C16 s14_x_2 Wp hs=true):s14L3 Wp:=levelStep_fast (nx:=s14_x_2) hs s14_cfg s14_l_2 rfl h
def s14d3_0:=s14s 32 [0x11bae48e0b8df44d608c6507db23e42b0520a863003ed11f86e70718682511ab23e2111a60028771f03466790615118a46a15fa8a413404888d507c001e1447c84468c14466c4d0ee68a0e507c46840c1149c04a11132114d081ce055e88362111d0929f40826244002667e1]
set_option maxHeartbeats 0 in
theorem s14l3_0:s14L3 s14d3_0:=s14g3 (s14h 11 295 [0x174fa3d0ec8f647a576f]) (by decide+kernel)
def s14d3_1:=s14s 32 [0x94b08b24f844da8eb60a58a7147c20041d67c12b1c528189708d040087dc7c04684147c0d6394623540372619441451f0266104d9f08ca1d628f8493310e8652105147c0a5841367c451c8874325920a3e117c234e1f010e892180806ccf9088d11288c014958a7c84c388d40283281d32a1867c15618e41b111f728a0ef07c3,0x1d664]
set_option maxHeartbeats 0 in
theorem s14l3_1:s14L3 s14d3_1:=s14g3 (s14h 15 298 [0x1f43a7d92ef219f4fb21d90ec876b]) (by decide+kernel)
def s14d3_2:=s14s 32 [0xa964829ad0acf41c76060a68453728a0e487c1569ba46279e13110f2b22b4c22315a262c57d71f108c29a914a58506585311002a701f2111a928015300fa159e13be1c2a4f80c628051601e3495668e40e575907583576c8364154895d14c0c9ab165aa0105087d1]
set_option maxHeartbeats 0 in
theorem s14l3_2:s14L3 s14d3_2:=s14g3 (s14h 7 301 [0x98e04c70f64130c09869]) (by decide+kernel)
def s14d3_3:=s14s 4 [0x29e5192731e384a60dc7c5]
set_option maxHeartbeats 0 in
theorem s14l3_3:s14L3 s14d3_3:=s14g3 (s14h 0 295 [0]) (by decide+kernel)
def s14_d_3:=((s14d3_0++s14d3_1)++(s14d3_2++s14d3_3))
theorem s14_l_3:s14L3 s14_d_3:=(LA (LA s14l3_0 s14l3_1) (LA s14l3_2 s14l3_3))
def s14_x_3:=toC256 s14_d_3
abbrev s14L4:=LevelN true s14_T 4
theorem s14g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 3 292 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s14_PM s14_QM s14_C16 s14_x_3 Wp hs=true):s14L4 Wp:=levelStep_fast (nx:=s14_x_3) hs s14_cfg s14_l_3 rfl h
def s14d4_0:=s14s 32 [0x2001e13e210429858044c0a63e10b18c15c8aca3089c8453610007284e8114964d08003053909658a2457a9a8a60e66413522003422907275316ab5c41b148814e0c92b1904e244091e87e8499a72098b106dd18c046e87d2412d54f]
set_option maxHeartbeats 0 in
theorem s14l4_0:s14L4 s14d4_0:=s14g4 (s14h 40 295 [0x24124fa4d63d579744fa1db7a743a49725074fa3db79766b2de6de1d1ec8f6b]) (by decide+kernel)
def s14d4_1:=s14s 32 [0x10007d9f8286226a114f07187411034d91f50a230400142293819b913c70e9307c6c1f1eadd43da793346619273c7ad1cbc66e612960e68d1e94507c84c28a436096db2911aa185b289810615851b98108ed83d2c8c112570912289a0850494fa841003c27e9]
set_option maxHeartbeats 0 in
theorem s14l4_1:s14L4 s14d4_1:=s14g4 (s14h 47 295 [0x5036609fe04fb009ee004bb2bc12dc0966b78257813cc68609de2c13ac2bc139c098e15e09c658315eb06098615e09be004db2bd026b8133d9fc82698135c094e9]) (by decide+kernel)
def s14d4_2:=s14s 32 [0x53329870983e627d5272cb9a311ae12725689173e7412731a892f0841f2c2d198b362449189104dcf80644c1c41e4c789124089b903e0f8aa22778cdcc252c1cb19447ea8446aa33e2c911fa1747bd130cb730216fa87a53180cc88fa847db2147d9]
set_option maxHeartbeats 0 in
theorem s14l4_2:s14L4 s14d4_2:=s14g4 (s14h 27 308 [0x162bc13fc2bc144d046af82304fb2bc143c009b6578279a3c74c3050b470141c0a069]) (by decide+kernel)
def s14d4_3:=s14s 32 [0xd2a907c2cb49162217910214b301e111f231483922a76138f4def85ca431e96725a8e4b0bf5c7c8c623741648299c25a88283f5272c464572a665946729c0b19f238468d9bb5c6c99634cfb1bb1be7c64fb9634cca109705c7c8c61634cf85448cc78a46c12e14f]
set_option maxHeartbeats 0 in
theorem s14l4_3:s14L4 s14d4_3:=s14g4 (s14h 4 325 [0x764b959]) (by decide+kernel)
def s14d4_4:=s14s 32 [0xb9d0596643469a3a52e24e65524a66215270059918ea4c1d24a806468c55a4e38828f72a22705a87f9f0b7c6504ea123a1952c810a598013a88fa385a3d20e34d730ac766c5214a4fb9468730fe8cef8ca784cf419cc99673]
set_option maxHeartbeats 0 in
theorem s14l4_4:s14L4 s14d4_4:=s14g4 (s14h 15 327 [0xe9718af90e971a1e981aacb8af]) (by decide+kernel)
def s14d4_5:=s14s 32 [0x1778ce0930933e0e23ea24abb5174ca871f03805d6d18a2a84ba61cd8f839f919c1261c7c0f50d1a60071b27035d3511382a0404f929bf2d41244cb421043ec6198dca8a4e7172c741d2666fd05eaa44fb9838c30e8d51619453a351bc3145cb18147c4c042f67]
set_option maxHeartbeats 0 in
theorem s14l4_5:s14L4 s14d4_5:=s14g4 (s14h 12 330 [0x9ad1beace8777aaf9]) (by decide+kernel)
def s14d4_6:=s14s 32 [0xab49e434630c834a92c9516d402876817a7050a8fca17b94e7e582f410e3e070054481f118a3022d6c3af51c8be0a89a9e5e699c3953af152c3753c8518c352d653a45ace33d41d61064931c1867c54aea5429d32a6c7c1e1ad467]
set_option maxHeartbeats 0 in
theorem s14l4_6:s14L4 s14d4_6:=s14g4 (s14h 6 331 [0x1ecebf5e1d9]) (by decide+kernel)
def s14d4_7:=s14s 32 [0x898b15518800e8552d252420893e32237322710be5518fb3004491871038f83a43221a3ed1d88a01024446a4e7ec92a3b10c881a5a43c0403e0dd981b12a6413315628d00a20a21f8a344e91d103e622aca116a08b69c3e0712a4171750f519e020d2af719d51e207e3]
set_option maxHeartbeats 0 in
theorem s14l4_7:s14L4 s14d4_7:=s14g4 (s14h 11 309 [0x40a7e40a76053b029ba38281814dd2d]) (by decide+kernel)
def s14d4_8:=s14s 32 [0x139947c214826dc8a39614b08c08752494cc9051485e009b52a5820a3e26214a70158b1f11a4136caa39148e8854d490a62a58f1009111f12f63021d08f8340165c7c8c75aacdaa14b10e8e4a8d26231dad9c188d646220350be3888fc0c408750531f003667c8c4288973]
set_option maxHeartbeats 0 in
theorem s14l4_8:s14L4 s14d4_8:=s14g4 (s14h 23 336 [0x21ec8f6496932a5e43a1f51747b5a7f7247]) (by decide+kernel)
def s14d4_9:=s14s 32 [0x1b5614b08a6475b053b166d5852c43a991d6298589b64c4bb20087087c329358b20a2924c65b89136e44100807e1221452899280e4446aa3dcd0625de4008e822043b44429c1ee646220043e908214e25118200330ca136e44dab09984625087147d9]
set_option maxHeartbeats 0 in
theorem s14l4_9:s14L4 s14d4_9:=s14g4 (s14h 50 343 [0x121d7bd0e8f673b3ddae8777bdd96d74b2955c8ca752954fb1d7a3d2e9f653ca728d53d79da0392815a8da0c99c32598c7b58f6b]) (by decide+kernel)
def s14d4_10:=s14s 32 [0x3e1c88f83881b289df1e960e0054b47b8a710394c901a549e938a30c50038f838a41c78d0b3527152192007911f2378018e23467042a591e480b8803ea89c16461c628e42e4d4231b10514c4e7332fa226d538025d8c8eb32c43845927d3]
set_option maxHeartbeats 0 in
theorem s14l4_10:s14L4 s14d4_10:=s14g4 (s14h 31 357 [0xe81d935d43a3dac3b225afd7af6badb3fd2632eb480ca0e6b6b6b]) (by decide+kernel)
def s14d4_11:=s14s 32 [0x614a4cb79663629ec8c53408734300945414c7c58639f230053d13822cc3afd45d531b3010ed1c7c0e2a54234b0b0bed1302a5e263018111f2579b91392900c388d29c548a64625f7240113021e31b9528801220272111a33be002a4f88c40e1b27c7]
set_option maxHeartbeats 0 in
theorem s14l4_11:s14L4 s14d4_11:=s14g4 (s14h 29 349 [0x2d6be3c740bb60176c0b9ed7cc705d702e98160c1a8a0bae05d3660bae05d32705cf5f4172d36f]) (by decide+kernel)
def s14d4_12:=s14s 32 [0x6e51414c5fe8283985fe61c52c01c304384c9f0394347f2c34182005cc527092853899b0a8fe002027c4a715438cba9a086ca0ff800e19f2389640a24a0f1c63923fc005c4f918852d4960147c5442c04d490d945cf16608428a3e07018198bc1494cb405c4044773]
set_option maxHeartbeats 0 in
theorem s14l4_12:s14L4 s14d4_12:=s14g4 (s14h 21 375 [0xeebe3ebc3b33c62bd5e2bc57abc3aaf3f143b2d]) (by decide+kernel)
def s14d4_13:=s14s 32 [0x27a255d1f1889958b1be60289c62c68c49a11133944125cc9461611e7cc4f1c746627cb063e2715d26a724d4a02cb46b80532a3644da17ea5d218a40974809d8aa978a691453aa91e4ec6ca2278a45e269e4ccb7a5a334b4809100fa244b9810e807cd]
set_option maxHeartbeats 0 in
theorem s14l4_13:s14L4 s14d4_13:=s14g4 (s14h 9 375 [0x1f8a1f8a8fc5eeff64fb5]) (by decide+kernel)
def s14d4_14:=s14s 32 [0x1835545a2c8c615f6c231d72632c57d388c1aac165cc0c18ed1a4f49f72860e51ca29c54ae466502263185921f3116e355117566c0d7316dd2663ad0ff9cb4724982191658725425467b62c0c5d74c18254539f149e27ec483fa98d5095747e9]
set_option maxHeartbeats 0 in
theorem s14l4_14:s14L4 s14d4_14:=s14g4 (s14h 11 377 [0x10050ec8764fe53f964fd56fb]) (by decide+kernel)
def s14d4_15:=s14s 32 [0x15e255448e8e49f319d185139e70880f84464c4ab123a15a7c6311934a6c4881b19c35504d5665d5d23905a9868644a546bc2087c64f286430543cf0907943ac484e444a8ad61e50886c35584d61043e6235c8b14142e2ce2f986aa86164a67f1]
set_option maxHeartbeats 0 in
theorem s14l4_15:s14L4 s14d4_15:=s14g4 (s14h 19 380 [0xf67fffff2da1d1ec8747bffdb59ffcffed]) (by decide+kernel)
def s14d4_16:=s14s 32 [0x3987d8198f8de9c338cf2cdf1c8538c352c634d453e051429ac94948e50e78b3468052790b196186d2a5149f51658ca15f4945496608f223e1b9838230e53d2b19df294418a5a9448a944a843927f1]
set_option maxHeartbeats 0 in
theorem s14l4_16:s14L4 s14d4_16:=s14g4 (s14h 20 384 [0xed541d4b41d57a0ea2bd21ec9d8a3d55abfdfff]) (by decide+kernel)
def s14d4_17:=s14s 32 [0x93c6705a84c9f23252673cc1d199490954f91aed1ccf166c7c8ca78644e08f34628d2705a922c31d23cd192778c75816578c38a964868e33ee63a29ab2ee512950e78c38fb48ca8afd0e6a9f0214d1d4a06dc7c7]
set_option maxHeartbeats 0 in
theorem s14l4_17:s14L4 s14d4_17:=s14g4 (s14h 37 311 [0xc568e0c568e5e283138188c0c4e57830f8183caf060f03118187c0c2640c361030b90abc182c0bce57830d8185c51283098a25060f028795f2af]) (by decide+kernel)
def s14d4_18:=s14s 23 [0x3630b4153412998db2d76604127c62506dac67985a238915327e84b2436d03a671bc3206d8a344e08f2c626480a6b1b5235a054e4e1909959a572e29cc6914686129f101a04c8a367]
set_option maxHeartbeats 0 in
theorem s14l4_18:s14L4 s14d4_18:=s14g4 (s14h 8 295 [0xb57c78e5abcbc7]) (by decide+kernel)
def s14_d_4:=((((s14d4_0++s14d4_1)++(s14d4_2++s14d4_3))++((s14d4_4++s14d4_5)++(s14d4_6++(s14d4_7++s14d4_8))))++(((s14d4_9++s14d4_10)++(s14d4_11++(s14d4_12++s14d4_13)))++((s14d4_14++s14d4_15)++(s14d4_16++(s14d4_17++s14d4_18)))))
theorem s14_l_4:s14L4 s14_d_4:=(LA (LA (LA (LA s14l4_0 s14l4_1) (LA s14l4_2 s14l4_3)) (LA (LA s14l4_4 s14l4_5) (LA s14l4_6 (LA s14l4_7 s14l4_8)))) (LA (LA (LA s14l4_9 s14l4_10) (LA s14l4_11 (LA s14l4_12 s14l4_13))) (LA (LA s14l4_14 s14l4_15) (LA s14l4_16 (LA s14l4_17 s14l4_18)))))
def s14_x_4:=toC256 s14_d_4
abbrev s14L5:=LevelN true s14_T 5
theorem s14g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 4 292 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s14_PM s14_QM s14_C16 s14_x_4 Wp hs=true):s14L5 Wp:=levelStep_fast (nx:=s14_x_4) hs s14_cfg s14_l_4 rfl h
def s14d5_0:=s14s 32 [0x8f220d1ab850b8f96b0f27a08046509ca432024b68f45336098b10d1891e8bc8036e9d8a47c100e87c79b71fa648ee9b866023763745e4030d45e48d32be0bd35d081f351de5966b547e389f043bc01f0f242894f1d47e486b2be398fc90ae6f]
set_option maxHeartbeats 0 in
theorem s14l5_0:s14L5 s14d5_0:=s14g5 (s14h 51 295 [0x7b1cdfb9e61d14246311757a59288c302e8bd2cac55d60870683a09c3b259cf741d9]) (by decide+kernel)
def s14d5_1:=s14s 32 [0x4761f821cc3c20a537594a172d600e7a76095e3060a769a3ea3705e956966c512b514e0e73209d48850d8400c1572298395d349941f350c8097a49042d4220c5eb447f2017a416b1ed16b8837d]
set_option maxHeartbeats 0 in
theorem s14l5_1:s14L5 s14d5_1:=s14g5 (s14h 97 304 [0x228c343afc3a91259222f79e1d6e88f63a7db79767a5749499591db701eca520bf6df1d9ee639af51287dc827549ee661ed564a2e487db755890dbc8e63ef39]) (by decide+kernel)
def s14d5_2:=s14s 32 [0xa82678c7b91f390c808f5af6428fc125d57c831f825b69e945091ad944b790223f8fc0185476a1e0a3e368ed1d8a70738b1c609d4a261e3829c7cd081ce8c92b3904ea44091507d8401e14e4523e4ec13562000c13e8cc2bf]
set_option maxHeartbeats 0 in
theorem s14l5_2:s14L5 s14d5_2:=s14g5 (s14h 111 315 [0x366668151c0abe055b02ab8154d20a9e053f00a96cfc14ed5f82a5814cc0a2e2a3863102a3890149c8144c02a18c8c14fd78616e0a769ee8287814dc5b941a0e20a66050b4718297a55b80a56052377488c14adfd051f0293805230406028d804051f03b04146c8145c0a1e90141c0a1640a2e402898143c0a16088591081cfc,0x2b1b3056]) (by decide+kernel)
def s14d5_3:=s14s 32 [0x58a645d0597a2c4c043e3ac105a345d4faf74588c94f470e941b9008bc33000e9307cb4dc8fac032da3a464a7ab743237fc79c63cd5c8b3b829129e8a34bc91e5660a3683e4e19011ed44661b9616cc330146447cbc870dc10e53e35477]
set_option maxHeartbeats 0 in
theorem s14l5_3:s14L5 s14d5_3:=s14g5 (s14h 43 345 [0x34769cb9efd973dfb0e8f4955897638765beda231c3a3d8f2d6ca8e7febdda]) (by decide+kernel)
def s14d5_4:=s14s 32 [0x52b904ea44666c2007db39043991f0f00c452f41a5e966c512b514e0e73209d48830d8400d367229838c33a34d3d4c6191f35608350985920ba8c94f5122e299b100163142291f4be012f7ae992468a14dcb2cd115c588e5f]
set_option maxHeartbeats 0 in
theorem s14l5_4:s14L5 s14d5_4:=s14g5 (s14h 87 350 [0x3df684720f4108ede739e4317eebcff48244344543e7875aac63d5a3b797570d2f1cd6581d05a3b795a3b79f570f31abc69df61d07b2122130a4740796096344b8d9]) (by decide+kernel)
def s14d5_5:=s14s 32 [0x1e1ef119963626ec7fc50224c448316c332c312a104dda7449b8660210d3d62c4b92f31684dcb704d38420d9a6c49b9428cf8b2447dab47bd126eb7c9d8a70734b043c5d4a26052c2000e649e3]
set_option maxHeartbeats 0 in
theorem s14l5_5:s14L5 s14d5_5:=s14g5 (s14h 88 354 [0x2f1840bb62094177c580be605ef02fb817cc02f18cc13305ef02f5817ac0f8b4179c0bbe0e0bcecc178c02ef8b8ec176c3b05db205d702e98173c0b9605c7482e1816ecd05b70205b302d58e231131c82d183e891c05bf46182dd816dc0b6693e82d78b705ab74182d389b70]) (by decide+kernel)
def s14d5_6:=s14s 32 [0x26926817a9b8259e8046667840b3904425569e60dc92bb48f433012bac107af22e589a7a892e293e992824911929b80379f320b76263d1bba1048c6a6e375122e20c6ade478fc4990dd1c8f9031a81bb413731666506249ba031995f]
set_option maxHeartbeats 0 in
theorem s14l5_6:s14L5 s14d5_6:=s14g5 (s14h 28 378 [0xed22197157e3bd7760c0611d83b060300bfe0682ff817ec0bf69]) (by decide+kernel)
def s14d5_7:=s14s 32 [0x604fdb330a5dfe5ccf177607ce7f12b46e7983564adb22f3cc16b044ad0c051a0131545e7982e64895a3705a15396160d9c952dc32252e7982e62095a3704898bac5ccac10e61e10529b3cc1b32564102ac776161b34c25b9cf20a21108d9d42dd330087f3]
set_option maxHeartbeats 0 in
theorem s14l5_7:s14L5 s14d5_7:=s14g5 (s14h 24 373 [0xcfc1a0bee05e700c0ecfc178c0c0e1a02ef9a0c1dfb89fa9]) (by decide+kernel)
def s14d5_8:=s14s 32 [0x10798c819a718a9ba1560cf6125cc9c61666621a708d597b6b4e2e5adc3a4ed521345e79a32b0439878044c3c5081cc9c531b100021f91905cc789aa26771c971f5ad3193bbd74c44d1a62e44d24b8dcbca657]
set_option maxHeartbeats 0 in
theorem s14l5_8:s14L5 s14d5_8:=s14g5 (s14h 24 386 [0x599fc9bca1d5229f76f1267053f2c4fc33a]) (by decide+kernel)
def s14d5_9:=s14s 32 [0xc7a3b42f69754d27d1b9814ce8d34f5318b47cd4728a4fc9d0fc10063d30e54698d8e55bae11f8e47c10051e485caaa6107a7a788aaee4d8fc8aae40c9328148f976988aa66293b0401ab4c598c6003e47098207cc4a09c06447e7]
set_option maxHeartbeats 0 in
theorem s14l5_9:s14L5 s14d5_9:=s14g5 (s14h 44 389 [0x4bb1ee65d04e20e9291ecb13872c407405d8f649114557ce2bc12]) (by decide+kernel)
def s14d5_10:=s14s 32 [0x4918e99144a722ca592528de51a2622e82c6425c1b33764dae36cfb0df67248fbb037d85f4e8b250f059b458cefc0b2665f4e8a6e106fa36b92b2431b354958df617d20c4dc1332fa413748bd1863d1d821ca3c25a147db]
set_option maxHeartbeats 0 in
theorem s14l5_10:s14L5 s14d5_10:=s14g5 (s14h 96 392 [0x25f997e5a1d6cb4b47d5e99b75497516660f4fa82a958cbeee73925f97cbb2ec97d34ee5f0fa0bbcc2ea699c824ee5f04d761d197eb0ce7b764be9a772f920bb4ee5f09]) (by decide+kernel)
def s14d5_11:=s14s 32 [0x72f07ce4d1bd4f492085a805e905acb1495e92b52559434f4cd9e57ca91f99b5c979e5dfa3e92df09c8264a979417ea746e1b925ca9cb0bf5cc63234124829bbc4c2fea1f4ee2664282c8987ea34c7d1728fd77]
set_option maxHeartbeats 0 in
theorem s14l5_11:s14L5 s14d5_11:=s14g5 (s14h 59 404 [0x13876b1ce66d599981e4b9ece789d7e9dd1660f5077fb23d6ccbf32fb4eebb52ec14939a40cb6273]) (by decide+kernel)
def s14d5_12:=s14s 32 [0x680643e66289b04d5926cc478646d98087ab572e51d8271649a99a1010fb1804c68ec528d0e1e67c7402454f4d0ab410b4dcd0e207c5d37a4541dcd260c7cbcb712d43291fb27378096681226f5059d3d348995327c905d7c2391697d]
set_option maxHeartbeats 0 in
theorem s14l5_12:s14L5 s14d5_12:=s14g5 (s14h 50 412 [0x834793683459a8380d0e116e19c1109a20d06067f0341819fc7b6a039989d23340cf61ea2e365f9]) (by decide+kernel)
def s14d5_13:=s14s 32 [0x32f1ffa2bdb2954449e696223e4e0996abe5d8fd95a3ea94f344ec71f2ecac7e29077a47c85a5e687363e1e5a50858de08729e6842a0b4a10b1dc90e4ae680163e6642cb71d492b9a44a10b64e296340071f872169b9a1c95c400f47e7]
set_option maxHeartbeats 0 in
theorem s14l5_13:s14L5 s14d5_13:=s14g5 (s14h 37 419 [0x4834b0fa20eebc07b5b517720edc138e5189dbf30e6dedcc41]) (by decide+kernel)
def s14d5_14:=s14s 32 [0x1e937341911f17c9e93718a6917d0b72cb344b7c9e1330caf2464d373c9207aaee6087e0a231fa87aa76d90126545e1342ae689ca6f5bd22f34e821f1bf05d9a9c10f9b97e3f1ae4f8c35a0f8b8f55c8efd3651f20e2b668a8a7e5e8fd532f6f]
set_option maxHeartbeats 0 in
theorem s14l5_14:s14L5 s14d5_14:=s14g5 (s14h 49 422 [0x1a2cc41a5d1f68ac41f47ad39efd068b6a96087af3cd389ff8f313b59ca0]) (by decide+kernel)
def s14d5_15:=s14s 32 [0x246553754804d5926cc40013a7c463840a9e0934a5e34c40a7a894f591715e2084983e4a79172760803569897a66cd51338de0803569883a6699d3d007c9073040f98b332d282cecc512261a7659c6f046b51f0f2459d05bd26ef9cd1477]
set_option maxHeartbeats 0 in
theorem s14l5_15:s14L5 s14d5_15:=s14g5 (s14h 66 425 [0x3d836b8b9ec06d32472a80d9e042806c703658b1a588b820d06cb03639344f706c3036193908a88f297a035f81aec0d6e06b349715fa460d5e57922]) (by decide+kernel)
def s14d5_16:=s14s 32 [0x1913788818f9c571725e9b4caa3700298e8731e4994989b4034e291f100180cc0041a74d711a66e77b94127909d8288c7ea1febb98e1fb6602003fcf95b64049ad2fd093156e58e6275120924777]
set_option maxHeartbeats 0 in
theorem s14l5_16:s14L5 s14d5_16:=s14g5 (s14h 54 438 [0x2f7317f591376de5db7c9599c82b724ad7b5523b42bb2a14e1d6c999609faa5d3ed64be7d90fa5]) (by decide+kernel)
def s14d5_17:=s14s 32 [0xa6840e307d1c026f44e2053170191998a60e232c10d0060f8e9241093252926e2002ce34c8ca7a2acb714c1c61971a641151370cc04999717a9b82a060f93864048651c432ce5373c9a95fa14e58ae24977]
set_option maxHeartbeats 0 in
theorem s14l5_17:s14L5 s14d5_17:=s14g5 (s14h 69 446 [0x12b5b631b7dc18a2c071f04743d071b3819e1dbebfc233e31380e26afc1c5c2bde6176e5d1a15b8389b345d767d76bfaa7e93a39d03b7629e8381839d41c3c0385a73]) (by decide+kernel)
def s14d5_18:=s14s 32 [0x1871b37cea93708d1a313f412717a5b8660268c21f4127906dd1d82d4c7be728b77ae314c22e70de42066c6ba3fa1571859b33a66103137a37136cbc866c4b98675948a47c42a6e4853170059998a60ea4a5c018447e7]
set_option maxHeartbeats 0 in
theorem s14l5_18:s14L5 s14d5_18:=s14g5 (s14h 88 435 [0x1a0e961074720743039f9025c142025825c1429d037381cec0e6e2e4f180e66072f00dc615e8500e5637545783879036f833887ab4cc1c6c5a0723039391ed57e59ed0383a41c8c039181c5c0dae10703076abb06ff3b9e39]) (by decide+kernel)
def s14d5_19:=s14s 32 [0xd33f24c46d15105ea1742e95bcd1499e674d3350cf4eef9ea24cb217a193719a91b3b65860e760f1302a018f939bf2dc10465653a44d42206ce72de11d682e49cdfa0bd4ddb30150387e7]
set_option maxHeartbeats 0 in
theorem s14l5_19:s14L5 s14d5_19:=s14g5 (s14h 72 467 [0xb127e83a94a12e35a9a9da7e90a7e5a68a50afe9a83a7d13a87aa5d8cb443a9d6cb5d8975a29d77293a98c7914c57f]) (by decide+kernel)
def s14d5_20:=s14s 32 [0x272dfb2422d6a29327165ea16e198d9809910e32e29c9f3a6549bd420258d3bd7126b7222971a249847a6b50b708d1b39a683dd6e289eba61c9bbe7a89bb660239d300387f3]
set_option maxHeartbeats 0 in
theorem s14l5_20:s14L5 s14d5_20:=s14g5 (s14h 97 474 [0x16caac1a4068ba87f422233e8ee50ec526863d7e8feee4c8e50d767d05587507653b4089768767d06c9f5da7647f3eaf5add13f127a0f7e5dd6a639f6b17f6d71fa]) (by decide+kernel)
def s14d5_21:=s14s 32 [0x290716e08b5b4ebd477005ace1f339b646d0bad1e21e45e6936526b9dea34149e6a9265e29ad46c938cd490b333a49861a6af9c1204a88acb794890b5a8a4c9c597a89b8664455d304407d3]
set_option maxHeartbeats 0 in
theorem s14l5_21:s14L5 s14d5_21:=s14g5 (s14h 104 492 [0xea74d0d11bb51ea68badf795afe367bf239618fbe606fd52ec3a4bb47069fb4faec7b29120bb683d765d948905da9119b57a87627e582d4ec3a87a29044bb44aad03b]) (by decide+kernel)
def s14d5_22:=s14s 32 [0x1078c68680cc6cc8841a7686a91b9c120c0bd5890220d3aef1268156d11b8080ad551069cfc8e46e29419571cd9454c78c9c00a71f1ddce39c3d87073907462f4026704398b8a526082386ce0238d8c0089207f3]
set_option maxHeartbeats 0 in
theorem s14l5_22:s14L5 s14d5_22:=s14g5 (s14h 80 507 [0xbb5b71b81c75feb3a38f5d63d0eaacd0cc8d191b80abb2ebce8c3bef0bb1e5debdda01c7d7ebc5e35fcd7c9f75e98f4ff9d7a67fa019f19f50a70a2fe2b472bfbb3ff5e09b43a908e3ca62fe3b]) (by decide+kernel)
def s14d5_23:=s14s 32 [0x537d039c85e8f14dc51935105022da85659c330124207c4a4488453515685b45ba440ec5d182105ce74dd46e19911758411b11ae5b9e20d98ab2de41c6cca896e30c836a92d1b8288e1f5106ccb68ee71731d1073]
set_option maxHeartbeats 0 in
theorem s14l5_23:s14L5 s14d5_23:=s14g5 (s14h 97 522 [0x25c9608c53f4ea75f1da7d4ecb1d8edc8c0477c443d6888baefdc3beea5da7144396caf71b8c4eed7aed3750fe87e82ec2231c8c7631d42397c9e8bbd78763a923a9eb91fbe992d7239]) (by decide+kernel)
def s14d5_24:=s14s 32 [0x1052b63cc92a4e91e8a4f8913f69eb471c87c008b807cb5a2a4e741483881a1a2a4e54bc51887801c7c1fb1e333c0195a9e20514f99ce30c89c29b10a2a1554176776c2adb2828c32878831e06738ab1dc1101207f5]
set_option maxHeartbeats 0 in
theorem s14l5_24:s14L5 s14d5_24:=s14g5 (s14h 46 472 [0x431930dda0863261842b8216ca7a9ec217cecf610b6760842b8213c10a6085309aabb081f04279da081b0fe8e0da8212c8212c108e49a84abb9]) (by decide+kernel)
def s14d5_25:=s14s 32 [0xa49b88003ecf938e17cc388007c4e08731e3ec8ca3d4be018f144f823aaa1b900c7e64e8e47c10053c86e65ecf513cc3f24ac39a0120424471f0f9e20102147712200b1f3339b491b89144a12561cd0090812238f93809de8122225773b44eb0fc10e1e67cf]
set_option maxHeartbeats 0 in
theorem s14l5_25:s14L5 s14d5_25:=s14g5 (s14h 88 328 [0xec21fd9c72c059b0843b821ec821dd9820af6d79fe10de067305d16f0057b27690439abf40af6f657e5a760339821bd5fbb2bfb799c81ffaf1081d8c8435a384338cd3923a1b78eb30d7dbc]) (by decide+kernel)
def s14d5_26:=s14s 32 [0x2844b001c2927ce5d2a5ac013d1127d98871f9514bce2e5ac03a4ec12bc226ca48894f4523e548bc04065a087343e1e5bd2f04398f10a9b802cd98ed4dc02261e2840e64e0322b314cdd2366233043ec6017ca330894ec7d8a5f]
set_option maxHeartbeats 0 in
theorem s14l5_26:s14L5 s14d5_26:=s14g5 (s14h 76 359 [0x89337e1116088f0df973d844780e1edb53966603f7ae8c1681cb88f604458088b1ecba15e0737d533ff5e8124fc5210fe087b11c221cb3fb7843b811604418220ca6bf]) (by decide+kernel)
def s14d5_27:=s14s 32 [0x1529e309d8e3e5d3987e08731e2147718392b925cc9c6166cce990600447c9c20a43600e403ee5a10e9d96f38c2a28ac11c147e2da4a5621599b6701527463b5b344c0a71f08387e1b328c135649949b310d1cf95cc04f71127f9]
set_option maxHeartbeats 0 in
theorem s14l5_27:s14L5 s14d5_27:=s14g5 (s14h 102 548 [0xb333ff5e3fad7874d76cc7e08f52b5badf848b53d6d4ebd03d0752450f04420a3aed0f645b4c731fa12ea7ea95f5423f4e99f52faaa50794f23dad11d0a477208bd29647ac0e7b]) (by decide+kernel)
def s14d5_28:=s14s 32 [0x4045c60124a3e39136cb89764008ce887148f8854dc90a52e597308894009ca4e390f2402b1f27149e820128f96bdd14bd1c8e826b4936a200243e25043901f0f788393d047680ec10f9cbc41c9eb66023b4042087ce472735f]
set_option maxHeartbeats 0 in
theorem s14l5_28:s14L5 s14d5_28:=s14g5 (s14h 104 564 [0x4af47a5d6cb53af527afe5ad4e57e21d0f57ad0eb77de63f1a87add7e8e7050c925d1ee285435140cbb14e6bf763d2e8cd0856562332c13ff5e1d1e8719f0e8794e20cc3a1e41b6f]) (by decide+kernel)
def s14d5_29:=s14s 32 [0xcb71626dc98977200473221c529b12ec80ce410a6960042b337a2401a14a4c1527113237e18a6c6207343004e5518860af0894c537209a91001908a5322023610159948414c6c056947c56298c880010fd0c81e5204147db]
set_option maxHeartbeats 0 in
theorem s14l5_29:s14L5 s14d5_29:=s14g5 (s14h 152 577 [0xba9a2592ea75a1596a77eb53c76b6a77ea71074bb5d6a5aa99e5bec8763f45c4d967164136a61a5e888e4f444a5ca418a2669655635b2aa93a76b463010ce08fd0ce26971340e97447b48941912e2a8aa5129a1bf527b2eeb25048212ce0962744ecbbac904246a2219]) (by decide+kernel)
def s14d5_30:=s14s 32 [0x11ab7152998880ad511a714d001ce1e71a7d819a76107831f51be3a22ce00534dc0873471161518a5001cd98a41c5b86602c8d38c5008de733626d937d912ecdbecc014a084e84384147db]
set_option maxHeartbeats 0 in
theorem s14l5_30:s14L5 s14d5_30:=s14g5 (s14h 156 605 [0xfa4768757a11e3656eb7e23d6ca69d45a2518e1c38ca56dfc533f176fe288d71cad3a71cb2d899fe5db7a67febe3826472c194d38246ea3d02ea1f78832329afeb5db3df91c76d3ea51aa1a757a40735b4b89d18d40cfbdd6bb69f413a41a91d63ddeb5aee6b25dd6342b13d6d26d85867069da6067472eeb]) (by decide+kernel)
def s14d5_31:=s14s 32 [0xa47ae38b76cc043b58e846a269dd0a963f196161f163c44c9c4604ca0113021e29b953c874625c534ec2200a3ea57c6008993be3be10c003d2a081c90a60ec8c18a400f1a9c46b7]
set_option maxHeartbeats 0 in
theorem s14l5_31:s14L5 s14d5_31:=s14g5 (s14h 191 386 [0xd318e8414564e129e0a3b21b70a3705198281c2093b04598f950a0337f6e9c252c7ca85178281c11660a2b050d9045792e50a2705118286c28e850e141e0287c14263b54b78ebc286c76a850b80a1323a14283c84282c0140e09fb04f9905018427dc13de09ff0213fe09fb04fb88e13e6109ef013d61209df04eb826d4f7c79,0x66853781dfcec299c14d61fc299c14c60a674708bb014c65fc290c144e0255c116e8e14be08870433898d90e3852f8296c14a60a3f05118283c47104052f8384745814b68e14ae283109e320a4f7c18529bde149e1025a2a95356e12860a43051f88e051b92e513852580a33050b8254c7429a6b1c28ec145e0a470521828fc9,0xf0]) (by decide+kernel)
def s14d5_32:=s14s 32 [0x3c00298e9f307303366d98fc609730031da3788291f20e4ddb301002c7c9f023c01019aaa1cc9c52832ae39b30a98f1938014e3e3bd9c7387b0d001ced8c10ea47d7]
set_option maxHeartbeats 0 in
theorem s14l5_32:s14L5 s14d5_32:=s14g5 (s14h 117 664 [0x2a6d706053fa465349502342a9cd0a8b082a8c6fed7f1429eddfb738c2a7cd0a8720a9b0b5df1c77854b82a4c151e2d054582a1c1506efd35053f829ed1d3daa21fcbf39f706d919404e7bf8bdf853990c0ca829dc14e64bfa7dd5d8b6df384575f20777af7731f5faf0c955fcd7ebd32714ffd7a67fcaffaf174d5d9ffaf]) (by decide+kernel)
def s14d5_33:=s14s 32 [0x7c1c6a9cb8b1a5a801e6aca0ee0800993e676052373f527d9085788dc900c07cd44296ef05257240201f3510a3bbe2438f8b8a47da10214770c292b920078f99b610ad942400b79f0e842a670029a7a240071f8710a3b82d099c016787f3]
set_option maxHeartbeats 0 in
theorem s14l5_33:s14L5 s14d5_33:=s14g5 (s14h 101 682 [0x2be43a2951aab64654d49a5884f92f31a743a48753aeabd13b2dad81b50f5bb23d989157b5c63ff7faf985d5a233d6ff2129af0eb76463058e3bc126ea1ff5e90775eff2cc74b11ffdd3ff5f3d68bbc6a43d6ee1c79]) (by decide+kernel)
def s14d5_34:=s14s 32 [0x49e471f1e9dc1793b00d1c70a63dd144ce00534ddf073877e313299c10a717f2c323045cd94fcb0a9cb9a801014da08728fb032d559c550032ecb5f0e60f1ce29658075826a28bfe0f154ed3d400e1b2b1c67d87b4d5004eaaac71821c7cf]
set_option maxHeartbeats 0 in
theorem s14l5_34:s14L5 s14d5_34:=s14g5 (s14h 122 690 [0x43ff5e9c67febcaf5c7f092ed74efd02bd0fe77e83a5d5fe3bf477c9f5fb1cb9207fa748b942233fe62d591e8956bdefd4a752fe81e974b2b1f852e0c8971cf5522fb2c870e8a173549573ff5e1d1e8fa2cd67febe205420eaf483a5cac2b]) (by decide+kernel)
def s14d5_35:=s14s 32 [0xe0e5f1b23f12e9013d54a7be27638f809b65c4bb201ba185257fc79398080d8f9696f1bc52800e19a7cacf25e49d403032d54c3c4db8790e2c4bb402038d78298789750080b68224ee8793b61f51810e6a67cf]
set_option maxHeartbeats 0 in
theorem s14l5_35:s14L5 s14d5_35:=s14g5 (s14h 75 668 [0x985a59d85a382d0c167e7616762a3b7856d9d855b8b8d16661646f6163e57b4d8c2cfd03a859da0750a9b059b9bf4166688542cbd09a85958505978f616564e389c450ff0aaf054580b27059182c7c164e0adb059195e163e84d620c1012c47fc9ffaf]) (by decide+kernel)
def s14d5_36:=s14s 32 [0x330132e11a2e65fc7ba6e9ed6a79729ecef8093a7a4d4526f397a26d6afe642f44d9de00974f702746ca7c93a602f5e0a1367c2e0240cb3e56efa25c52baefaf0531d196d689b5d4048807ce5abb554dd56a4bc9da794dc7605d]
set_option maxHeartbeats 0 in
theorem s14l5_36:s14L5 s14d5_36:=s14g5 (s14h 107 650 [0x7791fa142d3632c416d63369e19f1cb1816d6e79ec2d9cd6fc1b0b28353a01fb42342768a042d8cec530b5757f5f85af9d885a982d3c2761b0aec2afc9e7511dcb985b182d7c154e0b5b084e77285ab82d4c14661a6c2e75f85a7980d5f00aa6230abb402a1546f6164e6a7903a1]) (by decide+kernel)
def s14d5_37:=s14s 32 [0x50996925ca9cb2c6cd3e8ee316223e4e59376b2cb8263c90c55c49c24f488965bd011e964d4220665725a48636aa847a2dfc79804265824799982d0c9c318b345cc11c74ddfca43ae8eff0665f426e4832ae27cb2cd268ee7fb473]
set_option maxHeartbeats 0 in
theorem s14l5_37:s14L5 s14d5_37:=s14g5 (s14h 71 731 [0xdfa764bf6a7463a2fe6387c70ed91174ce41163b0e8cbf2481dd76bbe3ca6c70e9bfebb5de333aa16a18f1c3a6ff2d2e7b91]) (by decide+kernel)
def s14d5_38:=s14s 32 [0x31d3569053a302b683a9c75abdf59e57beb90af186add04a9129c758fd72bde0c74d5a42549fd2d27ae91989958c602338232ecb7e3e587c9c150543e41c670517822cc28b10093ea062a4e2122c3e9681bd]
set_option maxHeartbeats 0 in
theorem s14l5_38:s14L5 s14d5_38:=s14g5 (s14h 75 736 [0xf2588e055785a15ea60a50e15829497f5450543895fd514ce355796733504a8673dc9ec739ee50763bbc43d447ad4777c726b2e4a2e470ce21]) (by decide+kernel)
def s14d5_39:=s14s 32 [0x709fae67939a3b907f58502d982d4a3d0aa8e0cf5c7c12410b31d687fd767256672d7342576fe44aa2e5d8cf4cce598629d3061c12a7ce45baec75a1ff4fbc182559d0c809d27cff8fc4a9f5d0a76b]
set_option maxHeartbeats 0 in
theorem s14l5_39:s14L5 s14d5_39:=s14g5 (s14h 92 747 [0xdee7e77417683d3a703b157a592bd2e9ee5a072e8dd6c81cb2b3d9fffffd75fff3d81c0e893d1ea7b9ffe3d5efff6e9ffcba7b94ec339ecf6edd96660702fff3d87b24]) (by decide+kernel)
def s14d5_40:=s14s 32 [0x442cc6c355b37e318eb9bf18c28b9965c81aab77ce50ee3054a66b8b70c898ba494ce4b04566486243e6b395fd89717a321063e3aa0d371859b33a63b8b70833cf99ae43026f43633d376ba2dd5b434fe858f5adae6f]
set_option maxHeartbeats 0 in
theorem s14l5_40:s14L5 s14d5_40:=s14g5 (s14h 69 759 [0x15921b6b1eb766bcc35ed79067d2fdb223ff7f1fcbf47a3fcf7f1fc996a7d2fc1fc47f1efe6b2e974c0c7f93bf45c61d6b65290ecbf2073394e0b41]) (by decide+kernel)
def s14d5_41:=s14s 32 [0x14141ae2f62427322542203e1d3a64e08ce4332236a1056b624d6126a7150cbaf4bfae436342a9bb615cada262fa22435ff26f215630d725a35c67a6ea0d724e3287a3412e6be81ae448a0a6ee9730c0986160c7f3]
set_option maxHeartbeats 0 in
theorem s14l5_41:s14L5 s14d5_41:=s14g5 (s14h 75 780 [0x3369987653abdffe5cf67ff039ffda952d6d2ed6492d3ecd6d90399b490cb1345a39cecad16a19d953c7dfdb5028747b59acf73ab92b12ad1fcbf69777f9]) (by decide+kernel)
def s14d5_42:=s14s 32 [0x9a845033222064e2c999e4b0bd44b5add905d4220a0a0d717b13b3992ea1101f0e9d327046e4b76463f8336a797afe642584f414463752f74203289446224085d4330104676b427d]
set_option maxHeartbeats 0 in
theorem s14l5_42:s14L5 s14d5_42:=s14g5 (s14h 76 792 [0x6f7657f5bdd4d03a719f041e1350381df8584d43a5cf67ff0f29d66660da9541a9da199637e1d6c6cb266d33d7dacf0ea038d987c6ff3]) (by decide+kernel)
def s14d5_43:=s14s 32 [0x2523f9489dc466c4ab1220672254231eea4749ed1957d174d083b56ef9d126ed95b31011a3acaf487d9ce93b2822b50c150206b8ad41e726f11c9a40880fd8ba7410569f0d86aa04820ad5ce751577]
set_option maxHeartbeats 0 in
theorem s14l5_43:s14L5 s14d5_43:=s14g5 (s14h 108 796 [0x27b3ff8cc4aa7ff2e9f7ffd753b12ad77ff9ec3d822ab12a9ec16a6ca120d15bd76876b5123282666d03981c717763971b43a2fe9118f64fa4465d76bd2496af4a8d7faa5dd82ad9241ef74afd49eed7cad9]) (by decide+kernel)
def s14d5_44:=s14s 32 [0x224c882c118d9d09ca6a60ca3b5a7973474bdac90a39f5ad21f5ea1d40af28eda939489b9834ac51d5e87c7e910ea057ade514741d948946c7bf8a0a3705a9878644a5c61b3235d9b4481499c96cce5b04a846e457ba73]
set_option maxHeartbeats 0 in
theorem s14l5_44:s14L5 s14d5_44:=s14g5 (s14h 52 806 [0xb0f351ce2933012578f30110a12ce59ca7757f413480c3381d45d77552fbdecfff0ea2a959]) (by decide+kernel)
def s14d5_45:=s14s 32 [0x1b0332eeee7982ec3223e2e2a5370c8923821078fa768faa6e0b2063e4ed7d032521218adb5377ce51062844df419eb16436b6d2b7a3e2f15f8135ac875274484e56a87c7d94ed3b3592fd8833573a10b2475]
set_option maxHeartbeats 0 in
theorem s14l5_45:s14L5 s14d5_45:=s14g5 (s14h 80 810 [0x3d2e554875476978a2bfa0ea92e4faa17aa476ad5b3eab49f55ad8f452d6d0647e323ff7e998c7a9d371f8d07f0ea2e9f4b0f051b2088437d4b0e551ce33187a2959cf]) (by decide+kernel)
def s14d5_46:=s14s 32 [0xa46d395f69433010c759cb15f4d5e26e425283911fa23d53bc4dc84a5072ddf3865bb6488a747e88f53778cdcc252c1cc0cc6cc04c885945063a4ebed120548677]
set_option maxHeartbeats 0 in
theorem s14l5_46:s14L5 s14d5_46:=s14g5 (s14h 252 817 [0xdf2b59a9f1d1189118c02b42a0af7715f952e3baa5637ea2be4912e2bdf6569d1c765a3d2094b8a5bafa5d75ed1e908a58a5b24fa5547bf6923fcd62be38d98b23bcab142b094db4d64252578211f53b3732df69258e9d16f643bdfaf63ca5ed741a91641fe49147649851efddf35f292253cb1d331d0195ea9725138a5c284a,0x6cbd58faf572dccaab8e38a462bc5498e8bc58eef560666a060a5454eacebccb01afbf3bdfd2ea5865c7256af9941657a261d81c74c3ab50af12bfebdfaf7df5da922506547256af90edf8a0ff46acebc3a4a2f7e31d7f057bbaafd28f475f23fc]) (by decide+kernel)
def s14d5_47:=s14s 32 [0x285d884028a14b72479b1f277e7212aa376e2ad071d2047944851a4edbd37044b51f13ec0cc7e6eee7832e6589008ee19b34efce416468a7adc61a6a08334f61128a6e0a234efcf5236f2dc499618e7e7]
set_option maxHeartbeats 0 in
theorem s14l5_47:s14L5 s14d5_47:=s14g5 (s14h 124 738 [0xc833fc841344135f150d7b020d77019e65af035cc1a2e2fc360c1af637f686b797a1a260d0706718361c3f868787f0d0b06bd917f1c337cd7c54360d1c35fc1aee0686818336c833fc835fc210196e6be1c51a1f8c32dc9a6619f60cd72681af67c5538da73e10c334c77e73c35dc1ae66ebc0d7320ccf20cf32193940d6f479,0x6c98bf41b1e8e1b060686818362]) (by decide+kernel)
def s14d5_48:=s14s 32 [0x50e772025cd3d1336137f87520232d07150cbd84f5f9be132b77ed028fc4c8f147c3869ba751e29e8e31328f85c56f4bc52d1f9a12e294ac071a574f584a9e94a2034a4e28d080cde0a92a3e0a342209953e1816a5027c9c330777]
set_option maxHeartbeats 0 in
theorem s14l5_48:s14L5 s14d5_48:=s14g5 (s14h 103 867 [0x54a950a34370c5ca514370c154b0f94a2c0eb9a781d5a199bfb6c55fc3efff0ec55efc6a70dbf06dd9a9cb3357886db8a394a39436dc572a0db3257a0db3164a1cb81d386d7a07505386d7a075036ac80da70c718e1b4e0da30344581b3e406d18367c1b2e686cda386cd8365c1fe4a]) (by decide+kernel)
def s14d5_49:=s14s 32 [0x3c4fca29f66e1e7b2a63f3cdd53b1b65551f92ca06d8bb47e5bec40e83cdcd774d45333fa623d176b93c7b3b62ed1e8db0ca1e6cafca7d887905d8a34bcbf8cd40ed908cc6d86609fb3f33e1e503281141327c9d4390175]
set_option maxHeartbeats 0 in
theorem s14l5_49:s14L5 s14d5_49:=s14g5 (s14h 80 699 [0x174e0ddb20ddf37ca1bb66f94a856f94cd5e1bae200520050dd72bc374c20dd30707814cc0382cf05e05038bc0b1c373c1b968e20dcb031c63a0c9505d8274e19868254371c340dc7412a15fe1efddf322aa1]) (by decide+kernel)
def s14d5_50:=s14s 12 [0xa34fb032e636cb7412f1b32a7b13bfcb57f3b3027addc9fa6efcdbdcf0db0c7f3]
set_option maxHeartbeats 0 in
theorem s14l5_50:s14L5 s14d5_50:=s14g5 (s14h 33 834 [0x106f3a875a5564bf1fcbf0def06f9837ac1bee0df348eaaa150def20deb4d2a982cd2b50ae73dac974379c1bc61fe47f9]) (by decide+kernel)
def s14_d_5:=(((((s14d5_0++(s14d5_1++s14d5_2))++(s14d5_3++(s14d5_4++s14d5_5)))++((s14d5_6++(s14d5_7++s14d5_8))++(s14d5_9++(s14d5_10++s14d5_11))))++(((s14d5_12++(s14d5_13++s14d5_14))++(s14d5_15++(s14d5_16++s14d5_17)))++((s14d5_18++(s14d5_19++s14d5_20))++((s14d5_21++s14d5_22)++(s14d5_23++s14d5_24)))))++((((s14d5_25++(s14d5_26++s14d5_27))++(s14d5_28++(s14d5_29++s14d5_30)))++((s14d5_31++(s14d5_32++s14d5_33))++((s14d5_34++s14d5_35)++(s14d5_36++s14d5_37))))++(((s14d5_38++(s14d5_39++s14d5_40))++(s14d5_41++(s14d5_42++s14d5_43)))++((s14d5_44++(s14d5_45++s14d5_46))++((s14d5_47++s14d5_48)++(s14d5_49++s14d5_50))))))
theorem s14_l_5:s14L5 s14_d_5:=(LA (LA (LA (LA (LA s14l5_0 (LA s14l5_1 s14l5_2)) (LA s14l5_3 (LA s14l5_4 s14l5_5))) (LA (LA s14l5_6 (LA s14l5_7 s14l5_8)) (LA s14l5_9 (LA s14l5_10 s14l5_11)))) (LA (LA (LA s14l5_12 (LA s14l5_13 s14l5_14)) (LA s14l5_15 (LA s14l5_16 s14l5_17))) (LA (LA s14l5_18 (LA s14l5_19 s14l5_20)) (LA (LA s14l5_21 s14l5_22) (LA s14l5_23 s14l5_24))))) (LA (LA (LA (LA s14l5_25 (LA s14l5_26 s14l5_27)) (LA s14l5_28 (LA s14l5_29 s14l5_30))) (LA (LA s14l5_31 (LA s14l5_32 s14l5_33)) (LA (LA s14l5_34 s14l5_35) (LA s14l5_36 s14l5_37)))) (LA (LA (LA s14l5_38 (LA s14l5_39 s14l5_40)) (LA s14l5_41 (LA s14l5_42 s14l5_43))) (LA (LA s14l5_44 (LA s14l5_45 s14l5_46)) (LA (LA s14l5_47 s14l5_48) (LA s14l5_49 s14l5_50))))))
def s14_x_5:=toC256 s14_d_5
abbrev s14L6:=LevelN true s14_T 6
theorem s14g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 5 292 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s14_PM s14_QM s14_C16 s14_x_5 Wp hs=true):s14L6 Wp:=levelStep_fast (nx:=s14_x_5) hs s14_cfg s14_l_5 rfl h
def s14d6_0:=s14s 32 [0xc8093ef5c92085bb447f6017e416ee123745eb0d1fd3b5b8c5f9ae8bd69bcafdef865f824fbd7248216e11001fc77905bd3914dc7e095e214e11061217f]
set_option maxHeartbeats 0 in
theorem s14l6_0:s14L6 s14d6_0:=s14g6 (s14h 250 295 [0x9cee8203ae70ba088f59cac412cac392cad209b722365119ee97b28457aecb91d2e4764437c971160a2cf745659c92cf7b6582813523d1a2ce241c738bdc39648292d4fb8203631a81135093560d3560c43867108fa29d354b509cb1dc65b581cb10d48426431042222c422909d165b2c1426e3087281365060c8c85bca72207,0x1f1aaebe7050f5ba1c182be9609ec3ba1]) (by decide+kernel)
def s14d6_1:=s14s 32 [0x21a3122a179003053b788291f20e4fc135e118300283eedc003053f4cb7f480cc04de9251a10daf840460c6f5a31fe401fa694103ed4418023063860330137a023283ee52dbd]
set_option maxHeartbeats 0 in
theorem s14l6_1:s14L6 s14d6_1:=s14g6 (s14h 316 321 [0x70647a48724109a2828688822127956a2588777d1120946d40744ad82cc55f447391cc4edf444825f73148c903e897dcc11621291a419827be74b1dc4267bef445d44eea48a2124d56489724bedb8a522b124d093ede7a94aa10abb9a3192ab25495848d6a553eb19cfdc41dc5227bf74bb9839823d9ee9754871ce7741ac433,0x135d61c2a6065d6237eca5225c7612bc6480aac936585aac911882c48750ce4ba446ac6292b9cf1ab46b3190ea09fbc6446b37031b8e50bfa4235437034ec8743216eaf20]) (by decide+kernel)
def s14d6_2:=s14s 32 [0x10065e19809b70841b34c940b70cc051b91f0f58f4f17e2ed4063ef5a4ba5f820cd7d84fc7182507deb0f1f9659a25bd62fd228087deb4a24221717e314043eedc1873d1fbc60a63e60e6ec100507eb]
set_option maxHeartbeats 0 in
theorem s14l6_2:s14L6 s14d6_2:=s14g6 (s14h 262 361 [0xa0c410888b017ec1fd078340ba602030dab6247803011a0bee08ed31acc208c843f72e3b82017cd0468338ef3c68b1de7a986a20c0e431887772cae967b90c60bde015ec40179c45a82e7a3a16e0bd605e702ef8172c446ac720965bae1c750705c7082f1a4176caeb98c05c3101ab71082ef8176c5c5fc175c44602dd950d4a,0xc46177952a940cb650ce3b2e0a27e69d830d8c152cf7483382ed142a080c3e9ce3b04b1dc5d80c368ce265825b83098330617003e0c1e0613030784331cd3060b67e39a2c060706a1a0440303b50d2680303ad8c3306031ddcd02eb817fc05a4e33]) (by decide+kernel)
def s14d6_3:=s14s 32 [0xfd19b7a8e5fec0cc74797b0cd9af909d866bfe36e6857d0511afd080cc044a31f0f68224066021118f95146e192228d4a862a0806404a2d29f8a7a1f8258d7893422282907467f]
set_option maxHeartbeats 0 in
theorem s14l6_3:s14L6 s14d6_3:=s14g6 (s14h 226 392 [0xf107aee46dbd78e27d762346d91c4280a5829a9e4aea7464b90ffb11fadb6f5e39daa87a0906719e0b5cbbaf99c8482423dceb1ce47a5d8ce480fcebc76796084808ebc7ce63a743aecf14e232f1d7c05a19c679ecb1662b5e380966682db4639ecb88426580fa51c431cb121cfcb823af1f34d4e9d7e22c13390ce08fbf5f6f,0x6419e1dd767821c4083d15e822088f3]) (by decide+kernel)
def s14d6_4:=s14s 32 [0x9208142b74be3fa9ab7088f7c62fda23fb00bf20b713a2851a4168197f52d092085bf85fbdf08bf189f00bf20b73042c582f6a483723f0c8015e60874b07d]
set_option maxHeartbeats 0 in
theorem s14l6_4:s14L6 s14d6_4:=s14g6 (s14h 289 408 [0x39944b95899c9ecb11624eb7534d0540890682a7453a8e29fda10e9637d82192c691c25096351b6cbebd8cfa2c413ca7d2c104939f7d8cfa2c4c738d45b199e8bb1380a633e916214672d522ba065a9c67e63a25cf75d608471a82811162332c1134287a2706a7508b11757a3427144654fb1ce0f411364b922aea2c8aab3da9,0x5ecb925c4470ce0f42d960a04d1f436552f6d9c459ec339ec339221b2c3a56501e226d89ecd8796d488224f]) (by decide+kernel)
def s14d6_5:=s14s 32 [0x18882dda41a3f865bc10f1647deb111f9664b3a9e0c9122a90dc530737609ab10b180ccdc8a41c9f8200d7a64dc330137a49821b508c18deb463fc805f4c1066a1980983064b27d]
set_option maxHeartbeats 0 in
theorem s14l6_5:s14L6 s14d6_5:=s14g6 (s14h 315 434 [0x49215876e93ae941a71495c49bcf0e884f3516fa836346d9f1483d7fbe4d93cff55794635fdde5cbe8083b0cc2832a30d0da920f70f39334e8b770d1287d80a1a3b879c81f440534770f33dcb0c8f78ddccc6f01fb2ce2361d5564a2e4921b476eab12190b7343d63114d360c91ccd8f90f306739303e232e072432633432039,0x96c958488b84467461eea8112681eea853b7317e8da43b65c20313f140441211189c68f609fa121887c76c5031027c91c6d71c1263d5e901bf4e8c3c12cb791eaba379417a4076e08dd65c42167ba9d2c10dd4929c8a62e74ba5c61bca64a2e]) (by decide+kernel)
def s14d6_6:=s14s 32 [0xc5fda21922057ad18d4aa2819222fc92085b84458800fe37482ddcc462d1cc46651a313891a26e8197ed91f7825f925bbe710b70883100627f]
set_option maxHeartbeats 0 in
theorem s14l6_6:s14L6 s14d6_6:=s14g6 (s14h 249 471 [0xcfd7e5fafd6d2b6acda5998c8329c33b62bb64cc2412e36426306796089964bc0e8d761f0fa665d2c14810ae90d07e5a7dae89609992f0411361f0468765f7d4e8212c101098f5f529d07efb2674187c933b600f88f8d5a96201f4ae15db90941d137dec3e8b1a2210fc773435029aebad0d55a10af41ba3190ced8d39133330,0x58849dc4f39259c4b3047a7d7eb3edcbda01c4a5e2d1a]) (by decide+kernel)
def s14d6_7:=s14s 32 [0x1cf0885c3fb008bd8c5128fc135e31637624d088a3c4148f90727ed98096f00119d866026dc2106cd32504dc33010816109406602b4c172c13d248216e00fe32482dcf98fea98c977]
set_option maxHeartbeats 0 in
theorem s14l6_7:s14L6 s14d6_7:=s14g6 (s14h 262 500 [0x606d123312cc49150e870b7acd251825229115cb266e073582b39689b0d7add042d6e304f792eb76b2e876410ce3b921bd68998e4acb88b72fa6062cc9fa371d73491f0efe1e64fb0419958751fcd247c7a23f587b98ec962108b883324111cb11710664a333695c147d4256e2221a7530ce67586f94209029aae1f120ce20cc,0x475167b8753f4ec6b3f259440e088b25933f2c9409f9facd20c46307304d0cfccc8f51ed7e]) (by decide+kernel)
def s14d6_8:=s14s 32 [0xaba2ad8ab22ab8fdbd84477f9b7d8198fedbfcf3765dd8063ef5a2563f866cd7bfb90c12aa87e19aff809b7b05f826067cfbd4c21f8288d7ea608c547fa10198089311203301086deb307f]
set_option maxHeartbeats 0 in
theorem s14l6_8:s14L6 s14d6_8:=s14g6 (s14h 267 472 [0x86962096751419c107d1f422043f8087b0109e08670c3e34078b0419833ea3f6923e0fee08074818105e087c10a6281891f087726ea04399662840873166be8219c08107cb033c16be10de330086b010ce1cc680f0e085b04278b01f01fac807c33511c41e0d26610c61a10be085b33d4810ae33008530109e1cc6922cc2e8c9,0x5a2c4b30140768219c2d162332c147b682f9c08930cf0088b5b0e67e8d150221c10fe086f042b8226c10160803081079b044bb3f14107ecfc7a0c21fc044990447b3f3da088f660441821ec10d60853041d99e0ffe2dcbda01c4a5e210f66784458221c0441821dc0b3a8c3282]) (by decide+kernel)
def s14d6_9:=s14s 32 [0xa47c8393f04d78869c22801c67611830831326e33929c12d5ed6b37ad22b38fd30f94aca0496e111ef8c5f904ac644d6ed37f2269fd614245e56f57c7e110617cbc904ddbe847b]
set_option maxHeartbeats 0 in
theorem s14l6_9:s14L6 s14d6_9:=s14g6 (s14h 200 551 [0x4ed7e5884ccb89f99dbc11077d87d0953596207a83396e0ab2d1ee211dcb2443dcb38ab11671dd0a944be99ff68422c420483da0b45896620ce23d822ac4e81d1e8bd6a04ea04a3c6713f616bd972b55894704588f6582031d3b08e11c3385a2c466d9c4268209056d499c]) (by decide+kernel)
def s14d6_10:=s14s 32 [0x21c36f5dc222b17e2bd77712821f3d51e5f8440bdb89c8aea43147a7ef063bd727e605af19ec24c10db843ec6382f67cf50997e30e376fbd5384ae62b88ade2b687e19af08d1bb1ee827c9c3c7f]
set_option maxHeartbeats 0 in
theorem s14l6_10:s14L6 s14d6_10:=s14g6 (s14h 196 566 [0xbb80e6d023bc59982eecf8bbb40907047d823cc93afd0f1542090f27e0a6121608fb27e11ee49f847f902cc50a7ea3a88a8113c242daeee665c09070848181dd472c08ff0e611f61047b8477023ac84f7023cc11de08eb2bd07b1ce7b2e5b10879e022420422e7a624e5c67d171070ce27411ce14fd08b30ce2ba7e599c86733,0x3ec710744cd160fb99fb01107babfb8fb330e6ed]) (by decide+kernel)
def s14d6_11:=s14s 32 [0x6907a04400bf2077172613d0c8097e31001ec8a9059d831604032021c295fc57d1f8c400bb20731c2617b5ec57903c9f820cd7d85f964449b880cb3b8c89ba134fc938087f7]
set_option maxHeartbeats 0 in
theorem s14l6_11:s14L6 s14d6_11:=s14g6 (s14h 301 580 [0x4ba581e42b00e8422e4a2c2d162332c9789391c9e2ecb05d960a18e298f462450ce168b11996089ec4cb8d481d86704fb2a7d9e70ba0883e9283da693586721e512e78286a2cf72c14cf8243b881145d2c4fcfe867e833998214741224473c116074b080c049e807c23c80f4f3840722cf05258a4339042af74e08b9e3ec5233,0x116215554e968b11982274ede19603e580f92d952089a01f48b890d40ca9135380a91490c28713e88247e]) (by decide+kernel)
def s14d6_12:=s14s 32 [0x18e0d0f10523e41c9f826bc22f603337a993724c10da8c6005f4c10b47cd432024fbd7249615042dc60e5469c0a003f8e5209bfa5fbdf0cbf049f7ae4885c8877]
set_option maxHeartbeats 0 in
theorem s14l6_12:s14L6 s14d6_12:=s14g6 (s14h 216 599 [0x2f60ea3f7d099f080266c660804cb8261c20264c012ee6a9ee7447b2c1e967111cb3998dde84c784104c59096fdd408130e278d3fa668053f52ce0962104bd850557b41ecb9ec111cb39ec76585a3d808673d804c18097f2b612f657b73d97025dc12e6096f2685a1b76869aad2a15694114e19c40ca4e0ad0d20eb51648d45c,0x2f619ccc267c131e0983363b7d59ab89361f505984f44268c22500f884d189f6e1]) (by decide+kernel)
def s14d6_13:=s14s 32 [0x37d0fba17d5d9d15992e0b73761ce037d0fb868beafce8adc2220418870f6fcf8104dcf17e2eed37be8bf0419afb0bf44b7ac9fa40968fbd68c78442e4fc22f6305bda3ef5c1bf]
set_option maxHeartbeats 0 in
theorem s14l6_13:s14L6 s14d6_13:=s14g6 (s14h 335 617 [0xf89086b3e9a26bd97cb459982586c16823b8890284c8ea473d30ea5ec45a9b779e08692588476b31480825893421ee588b6bda607824be08233e6e4d7091023b8a1f60c888125f253accd0d24b108ec7305a8717a81518e68b21f2d342d117a88216867238e733cc03a1ec7a9d0424661d5ec7b2284fcb0ccc424f60a2ccd07b,0x646456cfa298782997c4659f03e7a59ae29047711307a82ba835d12fae7929d666b39523529047d116082276907b821e898283c112]) (by decide+kernel)
def s14d6_14:=s14s 32 [0x595164c7eb92f24305f9f6e9047ea85fabec88fd30bf4b1e0496e81062fc8231d3b8fdb1a8d1911fa9fd8b4245956f6247e594826e4966e1d1c2aeec3acc220c3d91720b370e1c28fc91cf81bb7b]
set_option maxHeartbeats 0 in
theorem s14l6_14:s14L6 s14d6_14:=s14g6 (s14h 305 637 [0xd48282d021ce3b882f608065c5ecb0b4562ac9e80f5a5f507c6ed20127a082734093a20e5b11dc73d797dd821352675a248e810f441cb623b8e64a0b4020811dc45de4332c9168b311648b4402089da41ee089a125a66b34585a119867101c10964a0b42330ce2038212c945c41cb382203b412e67249f5292e082276843dc,0xa1009624d20f73d81e5b4268f658cf8876d8d44313f0197e4ac3ad1]) (by decide+kernel)
def s14d6_15:=s14s 32 [0x392e470638940a47c9f826bc4880e47deb800dea7e9b925991bfa4f4928d086d7c2001fa6b9103ed4a18f432bc62fc019b4bc32025f845d9a25abd64a019012214b2e3f442113b2c2fd191b7]
set_option maxHeartbeats 0 in
theorem s14l6_15:s14L6 s14d6_15:=s14g6 (s14h 307 657 [0x199e0a15460a9f3519815360a8b054b840150e0486a10a930a0a8f0344151602a1d98541829fc83d853d829dc8057752c0a7300537930a6b23ddb370f6835dd150e14ce19f48438859f148296c274f9c0a6320f6052f9083c159f2c68814b600e8b9af1dd960bb4350c7068db48f629b38a4cc295c0ddee8746014a610ca2382,0x318d30a6b7bfbf9ed4b0a14de1011160814de0ac709ec67c7d8b40f6cafd3b4b46615861cc0abf3b6893c2aecbfbbc3302adc15662e8b02a5c0a1a27b415663d8156610ecb40d42bfc774223d209f9853186854f82abc0841526cc02aac2420a8f665886854d80297c054f82a9c]) (by decide+kernel)
def s14d6_16:=s14s 32 [0xf000a53df6ff34399ff49fb66026bc93292eefce68436fe107aa0230e1f66800f33ef6ce8fdef91b5f90f348ffa41a0ccf0408c00418988d504dcf72464e3fe4892cdb7]
set_option maxHeartbeats 0 in
theorem s14l6_16:s14L6 s14d6_16:=s14g6 (s14h 314 682 [0xb0b09db710202d0b0705818038057f81a15f60af7057984d415de4202bac15ce10a615c6b75ed05a2c117b2d7b13a2e34b02b4c0398220acb20adf2458a0101766621ee662702b6cd0ad726819ad42b4c6b856782b2c2ec435dd575049e29a9348b2dd1bf6292a8f75d97ecf81118a00abb16701f1042222c91ce22c5fe223a,0x2615ae15bd5650b7305b182d5cade168ecc10d0b3b016564ede15ce54542dbc16d602c7d98960816ce0b6302160e416be0b5b05ab82c4c16060afb2a4a16a60b4f05a59a168e105a182c3c82bdd9a02cfcd0b3b2636e3ec2cdc9302ccc165e0b2b01616415e604b2dd53510b27342c8c82c7d6e9a0b1b19a0b17342c4c0161e0,0x2dbc82c5c26a1755554b1a9a9c2cbc9d7e15d65414b785bf82dac16c60b7b05bb80b23]) (by decide+kernel)
def s14d6_17:=s14s 32 [0x1a9410f9efa4fcd4467fc176110337388d2e47a4fc333e48d32fe0860f54efd27ed946a21c3e7d318fc53a3ef545f825bcd08587d3b2d03424d1e97fe10682343eeecf81a1ee85a4380085a0d3c7f]
set_option maxHeartbeats 0 in
theorem s14l6_17:s14L6 s14d6_17:=s14g6 (s14h 227 736 [0xda3d0ce73d0e726652ec82bb4ceb6a67d013333244a415213c68671dc10ce3bb4b064cd3b403a3773102f54b7556bdb7a011ab46585d9473fd884a55e8bb1d0f65c915be55eab0f603d5222c448350aa65cad950fb04289f6e025c419c453aa0a4c7394ea9993d37a0b91822422e5b8827ed757742e34a876e4476e5064dbc33,0x7b336a2ccc4114ea4c13a67]) (by decide+kernel)
def s14d6_18:=s14s 32 [0xbd22c17e08d443e3dc586a3f9ad08f4224198588d2247a1080ca3591370c8097e4904785b9931fda1f09b8646c809220f544ca1e8bf0cc04cfbeb9260808dbd61fcd0af087f7]
set_option maxHeartbeats 0 in
theorem s14l6_18:s14L6 s14d6_18:=s14g6 (s14h 300 755 [0x232e0c07dab546636468f47c32c1cc114b461f52269d4f464b4b2c7504e82cf428126be1c3e224ac71d0ab1af4609ed2d19f506725c91e0c412382419822af2a6b9504531d8ca2ec033a0cc167acd4893a1a749d5229330ee62e469cb107d914ebe392a0aac0385d0732c4371e754b7196cf689ed3dda3eccdc0e4cd12b32cf7,0x3314ed483399967090c3a9384cea9a2d7c2d1540885dd5b7ca13243cd0d51d11519d19719e90d1e97166dc722d7d1213dfa86b8185673daa50e96c7a9ba24837]) (by decide+kernel)
def s14d6_19:=s14s 32 [0x5f4c101027cd412bc429c220c3f909309e86404bf18800f64bc82cd9a80640441d1338fc62005d9039907309eb332f45a51a2ce5e998a3ffc197734793ff4d92f19a4fecd484fc17a6f]
set_option maxHeartbeats 0 in
theorem s14l6_19:s14L6 s14d6_19:=s14g6 (s14h 289 780 [0x4900e8422e4a1a2487447278bb2c110a10e89c7a3ee59982a523d8670ba08842639c6b54fb3ce1741107d2502091b58673dc3a0ca6d06596a36c285d14e88ad960859ea631dc8a5c1331043aa6dc473027a132230cfd2219603e84da5969aa13a2e21396a21aa6142b7544f0368532236a21aa6142b754a1f123ed7a80b46a39,0x19926777bf0629a21ee9f4798e71033d49c123aaa5174516da8d5e7d92f019279ec9788a48e88b3c10f2095a8743d0687d9127683]) (by decide+kernel)
def s14d6_20:=s14s 32 [0x7faed35806404bf248204eadd23832a3fb46b7088711a2003d89d209b9e1028716191617e896f58bf48205bd4c6110b91e20e4fc135e117b0198409f7ae004d29fa64dc9304181027f5]
set_option maxHeartbeats 0 in
theorem s14l6_20:s14L6 s14d6_20:=s14g6 (s14h 253 675 [0xc2204b7148b05d998a4cb9ee25ec325c867fd96704b1064980323c1916484b2dc522c17666266144a5b28063585375f4168e7a0421123863d846e6581746031dc1cf1434e78e618e60c6712f10cc2dcc190ef622de17060321c8320c18ae0c6306299a20aef1982156e3310320ded1ec1090d418be0c4f08f659c94ce0637824,0x832fc19763ce2b706a0cb7065980386bb3c0f0ccd8d18e0649b30caf118a865580c9f064d80ca716064780ca3088e5819161010c9f0812da04261526e511a168326]) (by decide+kernel)
def s14d6_21:=s14s 32 [0x69a7e46d087984fda90fc3301302306300106264a06110c8dc3244579244da8216e81065c4b4e16950caafd62bda2fdf7803fdc209b8646c809221fc7f847b]
set_option maxHeartbeats 0 in
theorem s14l6_21:s14L6 s14d6_21:=s14g6 (s14h 329 816 [0xe6121b3c24978bd1935f2d7b09052908c9ea4211982949d2ba9198670548097d4487041126b20398a722ee0850ac0d44ed20c6140e5b1b701cdfa618a36f25c369604a25b98baa2396c06dc073ac64dcad4960a3edba91408ade4905026a6baccd13d9e846690a75bbae0f92660fca87516d3a39837453c9290a475f4841ee5c,0x135b3ea58856f79c58ea970f8d7b3d335235babd7ea9e9ee21276ee59ee3bac44f90533834b1551dc976b169e0ace284f34349dbbc9225c323036327a1276f5a0ce1b48442ffaca8dd8]) (by decide+kernel)
def s14d6_22:=s14s 32 [0x1208c5db32233e110337391727e198099f19edbbeb9250c10db8a7454578830b0fa7b5a027cc25ab1fbdf7bf00299f7cbf74399f6cc04d7926526ddf9c41ee00c1193ef469bf]
set_option maxHeartbeats 0 in
theorem s14l6_22:s14L6 s14d6_22:=s14g6 (s14h 287 857 [0xda306cb8360d6f67d4e0c6d91c560c4ad50ddb68155d7f77ad1b7181b660daf23606d584cd7b0d7b351a4746e061b4e0da3089f25ba67469663b0d9f06cd8365c900971a050d93022531b8cb70d8f5b48362c806dd5e3a0d77165b9f18086c38360c581db7035fd9b7ca87a942a1af6035dc29d7433dd5a35434b8835cc29b7,0x1672bf1026f304aa50f2e30e9fa6607efefe0b32c0dd70df63b106e98b11671de5f0dcf0b7d86e58686e3817b3ce2f60d8639c447bce638a2084445886fb419c47b04363c9d3e15a35403130dc3590a836fc06ddabf0db7590a1b5eb69da5a332b14369d64286cd8361d5fb3ca686257e39855abb68bd2e348a813634276f2bf,0xace06ed90d7e58606eb9]) (by decide+kernel)
def s14d6_23:=s14s 32 [0x822d10ba5b1467a49ad7a2833b437e1a17a8196ed91f3824088810621c5bbe76877a022d273cbf19a8fee427e0a231fa97fa10b2224c861137b7]
set_option maxHeartbeats 0 in
theorem s14l6_23:s14L6 s14d6_23:=s14g6 (s14h 492 868 [0xf3f4cc8dd97e79c5ec7381b7eb65e0a5987a91c101bee11057e906edad978282c3d5d8c56a0c4620806f98a0541580ac8622d86f98b33136ad8686ec598c506e98b19e8d8c172304083d8841b9e0dab006f7837ac5c695504f3831d8c45e2a73c41b3e2c69944278307cb0ba1bce0de30e710278606ef8ca544371c4a332ce47,0xe5b00872b8391c8387c658a072980a0dab02bbca963e0d0e4f07278413401bfecb15072580391c01c760383c9ac2a1b0457dd80721913d01c7eb716871d8421d8071b841c66361fbb02d07178d74d41c362dc438ac1c4e0e23070f8386c58226232351070b8384c0ec0e0f00705848381c1c060dff16211704420dfb1842a37e,0xe97237807499a83a3c1d161069fea3b42bfcd70e8724eddd1710a32d568741839fc21be88c439ec6b873b844ee26bb11635205fe80397c08163e2ec1101c96687158c7c12039cd4f87378399c2258220e270703901cd6026368afabb408a7d0d1da0e6707278b254380c0733b1f41c9e04493687118c7c0e6308397c01cbe120,0xd91cb9940ebb343adc1d660eaf075580ea707518d82f874f843bbb45821d360]) (by decide+kernel)
def s14d6_24:=s14s 32 [0xf11e0014c7c8d8730336ed98fce09b708c38d9e620a005ad046d0879046aa2341417a89c503236404911022ddeba05bbd7388b0933477]
set_option maxHeartbeats 0 in
theorem s14l6_24:s14L6 s14d6_24:=s14g6 (s14h 492 943 [0xb1bc182eddc1a8da813429f123e74a8c4ed53ef860837fba5c6422a4abaed1d8ef25888e8b8d68d063ed2512eeb463e53f5ad776867f090cc0d40ddc3f0da34b29f18f1d26313b4a48eb4f0dc8511af24a25dddcb64fa47cd6125c68abaddc9cfcb71d7596342a3e7c764aac9092c41be2857cac968eeb52c061d935e4b25a3b,0x3ac75debf882d9426f5d3b8eefecd65a9caf7117113d1647eedb589c82fc69d2ce95407a75ac936894817c2476744a28b8f4621be4141bdb88694f7bbfd080cb0fdf3e34e35c36a36c323152d55455af576165951a7f1f8838a39ac9ad01d07c31f8c5b5df7fba5c62dc6f464f5315aa5d7a7c1d8ee489063e837a75dd6914fb,0x4fd1fc4bde986ccc37dd89f480c4ca459a33c754811ae1b3323b7a758ebb2a3e9d7de0964bb1304cd0f48ad761f53b1d9ef744e92260851aa88a198cc1cd19bdacfbc5f1b1d4c104c63bf7d7af1f8c510ef2c772b3aa60e3824ef12e207b5d75d66cfabd27c9107b]) (by decide+kernel)
def s14d6_25:=s14s 32 [0xfea90831088440332236e110367396fd9212d5710336e11b316e41432d9a0198d9809911b71871b314e8f9d526e09634e24d088adc68a08f4d4330136e11a3663dd04f9077]
set_option maxHeartbeats 0 in
theorem s14l6_25:s14L6 s14d6_25:=s14g6 (s14h 323 898 [0x813b1a5102309880f8b8d09335500ef308406c201e0fd707f583bbc202e4c41013080783f5c20160eeb02f8803ab04400c1ff6107ff80ee34734b541ff603fec0a6210edf076d837c3fdc47428b0da6215f0ed7348e803b4c902683b3c668fa220ff32ba144040ba9d2c369bbef15419c0ec748e70441d7e46f010412b7c4d91,0xbe104f080f8418dae26882f80f1b47105b071b803c5c8415cd1053082783c4c1c666881192acbbfa0e2f277ef826b99880fc06cb5104b0ec533dc458d765cf736873f52e35d9ee2220260f0365ea8411c28410c987d38403c1dfe918e207e103b081b840cc205e687d19303f5c8389c1df6919fc40bc02056100b267bc3bdc0,0x8338f710823be2620e677ee58ee9d2fea20765820ee408399dc43c9c220de0415d97a88b530f232106b082581053638a9083380f1f0071d93822]) (by decide+kernel)
def s14d6_26:=s14s 32 [0x6c50678c6c798515855582ec8063e342ac770cd9a719a8fce42dccea0c320b54961bbf3820cc6d61839d83c48305e8ee0a234fa88216d00660208cacb7752823121075]
set_option maxHeartbeats 0 in
theorem s14l6_26:s14L6 s14d6_26:=s14g6 (s14h 337 911 [0xfae4212e0e570cfed109307299084d80f4b07a38399c233fbb109707ff83edc21266a108f067040bc21161a210e23a0daf788458040ac2ee380a23c421c083584409c08420c4f107f664a19c76907d5840ec1fa627883d93b94e3ae210641bcd079faef557c25377a6a8079d9008acc13b010770883f841ec5c4c4079ba5df33,0x3b4216e10a72a7c399c6f8215610a308538432cec431c218610bf24e26217610b734423c2166401eb60e632426d103f07ab88e8146d0d040fc2ec8e2803d4c909b440dc1e9e33484da206631f0427043f4c215e10ab34429c07339a1c9e421466b0aa875d30d99979a898afbb6887df8d87e989e213ebcd5d872d93b43eec981,0x19228886f8110cb07e98437c0feec3f7c2106110db1be215e0d9ae208e4ccc36c1285f8981fbbc01442bc810d717eec435c2218e42026d7c0144cc430d6068434c66842fc842ec215610a3020de104307f9872336946114154fe3e90210cf]) (by decide+kernel)
def s14d6_27:=s14s 32 [0x39a010290727e09af2401948b710738910070f9dbc4148f90727e096f0011bb1223cd3d3f68d1c02fede9bdbb1f88b48bd3ae1f8a5001c22cf8e0020697924b72b71896dc8da7f6d5091dc87806f]
set_option maxHeartbeats 0 in
theorem s14l6_27:s14L6 s14d6_27:=s14g6 (s14h 255 1080 [0xef5fd5cab5a933434904d96e5c177ec5492a417c5208215d16e5836f281cad05bc9758e55eb442596ebd8c87418e5426e85b92a7d8a57b02e92336cf66e55edc15872bb044b7244e0907b4070ce08877c00ef20ce203a11fa7dfb1476bd976fd3e8bdf7a25393dca9480e5c0ea40a2c4470ce251cb03825984708e5caeb2e070,0x2634b67d57f6a3b9df44d4e9d7f22133192e8fbf5e15db7cd62]) (by decide+kernel)
def s14d6_28:=s14s 32 [0x29839af08d1ab13e012f148393f0cc0401a1f2f788291f20e4fdb30135e48031b526ddf9c436e1187333763ed0c38040a41c9f8200d7e62329ebdf3aabf7be434801257f]
set_option maxHeartbeats 0 in
theorem s14l6_28:s14L6 s14d6_28:=s14g6 (s14h 330 367 [0x231e130d8708bf93b424ec212dc457c23162c0d835b8888b78458c0cf6d7fbc4462c4f06b7033b845ec22d65fdde126e011872117308b38411135b88bf86d8230648f628045fc21a9888bd841adc5cf658d116f21177247b2ce06bf8117308845b0445bc0cee1116b03b1396081afe11672422b66822764f311174db1a2121b7,0xd7f11bf0867e66224611b357e0e36119f343c42599a7eb31127088e98b046ed6f2d08c98cc108eb8474c81c5c26e239e42396334235e3608119b36dc111c72131f6238611bf08dd84235615cb80e260465c231e41b96e08846dc815b8211b308d7846ac811a7023464233eb62336111971603eb9d8908c3b3070f088223266e6,0x146d40e0823be4ec0ba4fdeec7389047e0880e19c14da9c0e21395108ed83824c3d7bf5e1d2415410476cecb829bb]) (by decide+kernel)
def s14d6_29:=s14s 32 [0xf7c60e4fd720135e4977182001f277800531b3e6edb30135649949b37e3107173004e844b7629d8a96b004f5b3148f93f6cc04d78466c600387ddb4224fefbc02a7f]
set_option maxHeartbeats 0 in
theorem s14l6_29:s14L6 s14d6_29:=s14g6 (s14h 345 1144 [0x2480083a4ac4010711fc9f52010717111c40f116c9456a4100df0c10f9f7155615d2e823da5904530f2efb2a7d3dca107b60791c439c420e2ac421071488b62930f7ea76a1104e79b0e853ca6fd76db64b2fa0a1f1d486ed92cbe8aa65d5fdde23e896db2581c91521c44db042680e0799c884c2497ce52d16f589b8070ce070,0x124bb92de3298747dfaf2ebb06bb3ea5189f9a0a960ab66f29debf808be4889b2a54849220de88fc0641214db6bd6a7cea61e0a0ea4b92d11b19b0ed4f7d9117bf4a81e29092c904b0fbf42cc7445c904009d9474436b137e8]) (by decide+kernel)
def s14d6_30:=s14s 32 [0x7e31001b3908f8bb306cacd58af08d9b67f994bdbfc8048ddbdf14bf1c4f826bc936e20234f595f2880244f5e20e4fdb3012de002203eeda71a9397fd880424f460a5f]
set_option maxHeartbeats 0 in
theorem s14l6_30:s14L6 s14d6_30:=s14g6 (s14h 396 1180 [0x5d602d0e72a25ce2da12e3090239c4cb04022f096f84b6c096b844b4c909679df012cb2429db87167c7f76258612b3094984b1c1cb629fbf5e257e12af26297daa9095584b1c29dff7a8257612a736da6071aa3f76256e12a31f196072e072c0e3b012c3344afc095d8038256e109599a255e12ab0953803895186fe53afcb8d,0x8133321132f7b0131709958738264e1d8264611098b8131f098d8055c262e458a8024628c5ce14412df57e2626762344c3c2616113073b12ff16c4ed12e7096d8b47b9c188104bbc9825aeb781b0b25e894e8c57f77897184b4c098184bfd6e3f12fb1b0e85a84bac259e12f708013b16223f012f31704b2c0825deb61b88762,0x4d9c8136309af93135b2004ec36de05190d1b135747e1b8a04d0c267601327098d84d4c263b2c19a548e5c48b0048c5886389d8209918055c00918b102219c4d47e8b1067048fc40899b84cbc09a7833888fc1081da4026964c44d1c22c022f09a19099f8b8902676050931099b8022f24098b]) (by decide+kernel)
def s14d6_31:=s14s 32 [0x39819b76cc7e7054983b56e890f18298f9420733219c02243c47800531f2361cdb8660210b3bf30191377b6ef6fb629bb1ccdb66026ac918004a47f3]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14l6_31:s14L6 s14d6_31:=s14g6 (s14h 625 1131 [0xbc2756689d384e8c273e402461377167049ac9a84dbc0091813630a528c1139b0272e762726138f089c58b6989bf9d89b984e26be689a58463f76270e138309338048c19c135b0ecb1162b89a8fc125701b137f11f9609b5b7156b54497c1b8268e45c137b09bb84dcca3f011ae50107024026de6a626d62445c44f113b23f01,0x8c0909eb8140f0281668a0397ceb6c44f2c33d5fe7501ab0a140326827fe13fb2627ee2dc400e309f984fbc281303627d613e7213e33bc038c27be40981bb6ef13c7165ba13db089eb8108e85ab4ea48a13d309e784f2c278e0151c42786d7485e226a620558e1412134f0267e1333099584c7c2277e04eec024613b709d984e,0x6210956916508c2dea65bf5450bc98a1588e284e005cc28461a8503c27e613ef08b608b01f146ca13d0a0f8506c00c18141711d3b23751044988ccb884d4c2684f4c1fbfd0a5048e22c40788cda9bbfc502c27d64c4f6c1ea3a2e214131df8af834760998a8e5827ce043629a13cf079ef4d2a8b323854fde2fc701530a0384f,0x3b851cc47146f0a358145f203f4ad8ff25f6bef03f013fb0814675b88a318145f214332dfe26c6135f2123f2142f07a10ad1ad4cb7e2a602a60060c28b6f78a198123f1b8a2b814530a27adc512c3bfd20511c0a1f850ec857c13df02476efcb701bf54510c0a19850fc2876422fa6030614370eff143309ad813de285615d02,0x32c298e8e035610ef2c7629860493c0a47843bc4b8814bb0a5f852ec296e14b30a57852ac294e14a3089b58492c4f2115de291600e3082d149f2137ae9d8ef00e309608293668a4b8524c63298ea0a478522c20be248e0976851ac28c614470a2184d9c25ee127709218484ab46b2807532df6a8521c29060183028fe147b00a,0xd14ab2606ddebf7ffbc5]) (by decide+kernel)
def s14d6_32:=s14s 32 [0xe3500342d7bc00298d8733e19aff809b7b040073aedc002150f003c63c00298e9f0053624399a1019b76cc7e70449777e600b21e23c00298f9075277]
set_option maxHeartbeats 0 in
theorem s14l6_32:s14L6 s14d6_32:=s14g6 (s14h 465 1316 [0x45c2a26150f0a858541c2a0614ff0a7d91a06020e053dc90bdbc59594b4535550a79853bc29d614e70a718537da0643a890be20bd0a5d87f47bd30d829b6b715f7622996963136f564dfe90235c40a6badda6ff14b73b4e02a6f7960829a6dfe265ba10fda20a638530c296614af0a4f814c30299e2c4c6f565750b75587bc5f,0x4c29d6336887e8558cd155f10cbdf82a1e483f42a5e04f78a73910aa08a955433f78bf6c557cedbef152b20542c0aad8555c8152320443b040aa98553c2035615074742d1de2a968e2a8e0550c0a81814e30963bc54fc0800e36bafe090a9d90a9b854cc2a5e152b02114ff3bc537c93b4582a4e6a15233bd0a7d8151f0a8d85,0x902107101e0abb85f15530aa3854ec2a4e2d1986422968485edd2ca4a2afe157b1710abb855bc2ac617c550c2a6e4481924a85e19c2cd4d45421fc53cc2f85f88cc055dc2ad6b63f8a8f85f6ec18aa5855cc2ab6154f0a8d853bd2479c6dda8814811ae23368ab7855acd01530a998545d28685f4588559ddf967be2aae0454,0x3282c62aaf159f0acd8565c2b26ec9449ebfbbcb88560c2683c09dc93d7e21353409dcb469878902e1884c2c5449daebedf5faddea26d2c54675eb860ad80d59271a061e778ac7a382b162c6a152300d590ac3815830e7178c76]) (by decide+kernel)
def s14d6_33:=s14s 32 [0x9c8f8bffc19b775b0329b003c18f9dbc40014c6c39b30b79bc00cd4ade0054c74f16f7cf0029af79eddef9e39aff8d3bf5d860cb63e6bdfac73b0789810033e7ef]
set_option maxHeartbeats 0 in
theorem s14l6_33:s14L6 s14d6_33:=s14g6 (s14h 367 1384 [0x3fa4c629813b87addb03b4325326baf43d52154bd53c5ee14176d6e488d3f7b81d71ebdde2fe432843aebcbbe447f0415656ef91ea3e9df825dd2a34fdacb280c113c01f589449f5310a089e115fddf35879369a7781d78acd813b84f95977affdf96482591c6075e910916c580503af4afeef19e8957f77d64ac4565359516b,0x54a7201c46bd22e0a3ca2d0a80eb815e1b4794fb6d5f5e0e7180eb9de268940c3c8d7c8fdb63fe71818796bddec875af6490f28c2e34430f67d578ca0bbe37d7ff6409dc7dacd68aacd74054c04ee8232b94f753629de056e46f5d657642632e335d6465543a3403ad6bf745f0d7fd505974839188d3538551bb26baf98d6af5,0x7ebc72715a1c3f5e3a4edb2200a5806acadb53bdd874441c3c09c510e089c0c248c9d54ec4467e24f2a703772582546276f5c0afcaf204ee0e80a987a9368d409ac582baf2c4f48c09adae3af3de5d910073e9232e200a248d4]) (by decide+kernel)
def s14d6_34:=s14s 32 [0x202fdefbc2fc65b5e26db79029bb7425c529b008028f9eae57b555bd85db574b7e7f7c291f54af276b7d48d4d13cafde23df7c8293f54d793b0038f9bbdf7bf00298f000e0c7df]
set_option maxHeartbeats 0 in
theorem s14l6_34:s14L6 s14d6_34:=s14g6 (s14h 353 1281 [0x7d6f05a6c2d2e05a1c0b41850fc3b2de22d264c571c452fbf5e2abe76d143b022c1e22553b450cc9317bf5e0b4785a2d6c5a1daf22555c533c04a6f7870b62d0642fb4584def40a8580f4294688b3993afc167f01a3843c59ec2cee100d1c2a9e56d3b75e3abcbc4532c068e9009dc2085281ad8b35e26ade1e298e035b49af1,0x8535c29a6144f0a098443ce322d5bf3095075b716bb0b1f9a9c512c7c62d1616b70b3585acd6f9c62d5e0689f80822d56439b44560c5884257e9f8b55b311f69e62b064ebf069af48b2e0c116a7084281299448a0af5af42c4e046e8fde29ce12895416a3266c588c22d4ef7ebdda0587ded2b7dbd0b0d95e2d46121238d305a,0x66f12a20b6fabf16cf3b42d8616bb0b4d845b6c2c76762ad6145f24ed16d70b6990feec16c70b5f85a4c7060716cb08b5b932254054c85b3cd164b1d1fbcb09e85acc0ab78054c2a2e768591cd4e28ae422d964ec42d5e16c7345a3c0b1b83d8846216c30b219a9c514c7862d1e11ed0db8b5f9a2d16166b0b1988b500db0ab3,0x181a49ebf42dce01d302dc]) (by decide+kernel)
def s14d6_35:=s14s 32 [0x93f70d092085b8cd40887176b0de27ee0a3f0cc04db8468d98f7413e68d05fd6f91a267595e9ed6e7976ff493afdfee0789f927201813d9cbf136b77f7217eff44bafe00a7d]
set_option maxHeartbeats 0 in
theorem s14l6_35:s14L6 s14d6_35:=s14g6 (s14h 365 1464 [0xc48348f6280babd090d25185d1906a0502a429dba13b4ca5040703c5bdc68665a9eab24aa408d710b79a492516fb721fd1b77f878802461313c92a0782472d8816ef00ab9a5d26d4e2057616a16eb1a1865a9eaa494a9d0823d822b99875a662c94a57e9c47dabb43a666c619aa7b2a55f89c6fc5bdc2de62ce78b7785bac12d,0x8cd00e09ec1400d581305c6d1ca840eb1c338937791c28b8ba3a58e5c447e5c171346ca02e3e112170f0095804104203366c6ea303ac70a2e3617170b8985c4c6b8b87805c3c341784703f95084b0519bb10170b0b818b102982e0ecfcb0402e702eccc5bfc7b10b7f8cc090c5198b859d8b838405bfc5bc5c0d9f82dfe13a36,0x104e2104b04f6d110172f1ef885cacd172717111da084b82203b412e09710805c]) (by decide+kernel)
def s14d6_36:=s14s 32 [0x1b1e68ddae1fc335ff0136f6177a1019808936e59a2cce38224dc93043057846cdb4a63fca468a08475d7691a27a190127c925c7410b7b8a3dd0197e1065a76f7c4f867f]
set_option maxHeartbeats 0 in
theorem s14l6_36:s14L6 s14d6_36:=s14g6 (s14h 197 1482 [0xaef12142e96104474292c42e8e8e22e9ed7014b0751ef812585d2dae2e862e0b9f85aef17470ba1847a0bd0b9fb5c014b02f8e2b6d42f1ce47101d73888e58947ed9cf60817b2ce242e7611737022e76173701cb3820299c11df0043c582219c421cb81c111c739ec039b4f5e3abcbc47385d130f6821185cccdd70423488787,0x896174f09724a2267e208961757027af1dbefefeae9274d8e2e96d7175300b9f805]) (by decide+kernel)
def s14d6_37:=s14s 32 [0x913d04d78440cdc25eae4026bc92ee30434ea9625e496e095ed656e111ef8c4408792e58934fee4a125b844184451f24b50883068a7a496a111020c43823d1efe6df606687fb]
set_option maxHeartbeats 0 in
theorem s14l6_37:s14L6 s14d6_37:=s14g6 (s14h 312 1484 [0x1787085f884588100f05dfcec5e0c298bbfb5e3bb177b078700e5b14a38a17772d78e9b61bb2fcb33411cb05dcc02d51c4582ee6016a2c11ce2b8d10c7045c5ecb82ede2c47b2c1cd0bb5842ebe10bb38b82089da10f73d820bb3ad8981e225f420cf9b1763160885d7c5b1dc5162045d6c2204e7c71175729d7014b237f0e84,0x2f462e0801fe1df760bcf8002ac2b61e88e85e6ca82960bb38338a8a885e6c8b0450bbb9a839637e00559d8bcbbba51a0bb193f02c63b6182efe2388bcb85e4c85e3c17e2177b345d7c88e0bc58338221ce20e5c175b1628e5c117870bbd842fc4205dfce7281e386c3128e02f061]) (by decide+kernel)
def s14d6_38:=s14s 32 [0x1897351c7a0646c9115e491c8addf3885b8c471e9f8c38d58425429d178c38d98a747cea89ea6f38e23bf8d38cb63e60e358c382378224d3965889f46e89322040469eb2c6f]
set_option maxHeartbeats 0 in
theorem s14l6_38:s14L6 s14d6_38:=s14g6 (s14h 284 1512 [0xa631fa5033b2c65415e907e5c91ce20e1290748120e12592c028a6581cb9ecb120f597120e5c92c1048448397247392d03890071080e21072c8e0a412e9223bc0e2991d4904a1e31e4b231ea91e92f6a8165ab8c910201d0ba23bc25fa88f229ef7410bcb080d491d09ba5881fa383aa05e28e482338e088e5c904a3f0458804,0x2962545356d4b03ae717b0e494b9e3aabd07b2c7f54b101619172b42bd26fe298daa02a322e562255e245c1]) (by decide+kernel)
def s14d6_39:=s14s 32 [0x68238890d98ddd2e6ec67b0928608387d9b8309d3a30c382dcfbb7063a47d727e1980861c3e7dc18e91fa467460456ce244f4929ddbc61c6ac20de29dda713fa7af15e491c8aa67]
set_option maxHeartbeats 0 in
theorem s14l6_39:s14L6 s14d6_39:=s14g6 (s14h 289 1531 [0xc1d933d8c1b8501cb13b118330beabe6a07164cbbefefe83a07a2305e760a7690c158460bc30564c108425f95f45005ec0f4609c8438b4cc608c07376d36a72d0ee588cc11ce0c0b97a221df39f1c4072c141c607c30360ce20e5c181717048e08a04104cdd2e205ba2204e78faa880bec80601c30061030265781c603c12907,0x206404101238102d6a22387411673e0b729723aefd5a310e038b0d188301c58616c0718830c2b87389d2012700c3f9a19c187b34430fe1187b035780a818770c3990c37805ec30d618670c318617c30b62d8c2b8017b08c2181136a718530c278607c7d427e88017b0c258d874c606c9d4ed3d8c238610c8183f0]) (by decide+kernel)
def s14d6_40:=s14s 32 [0x9cbfec432127ab9149a3e4302bf6c33d8498217716e117b1886d3f16ee4d3db9e431aea5ea4467a6eb91f27e302376a44bda7a31ada7efecf2fdfdc83885447e7061af5a487e0a231efef51c7f]
set_option maxHeartbeats 0 in
theorem s14l6_40:s14L6 s14d6_40:=s14g6 (s14h 291 1449 [0x715ec4629dec4d0628c999e698c4f84f60c4d810fc300e18972cfcd8330a087e4c600cecbf41544c18932045ffc80aec8113aafd41015706c4cd2815d817fb3b16890844944a959b503d32101560286626338a805fdc835d09ce78228a08812c4988cc0622ccf282358d78d405260623c076e03cb103116360b3ea076e0f25da,0x2c118d70781c76031a64ae2074e0d18cf0df8c65840712706a7e98c5b83399a0055c66314eafc7314803cb16862cc66031762c48462bc5c7718c70c5d93f72f8c619a0c5f8462ec26862dc316618af6619c68c55930628cee0a3db412c113d8997062ac0d1160a5eda3b62a189f207]) (by decide+kernel)
def s14d6_41:=s14s 32 [0x3e10cf0cc506433421b2e618160651288bbbf318591a3a643112170840650cc89bae2ec67b093043057b66ff329bb7f948dd9208dbca218913d5c9f8657c604407db]
set_option maxHeartbeats 0 in
theorem s14l6_41:s14L6 s14d6_41:=s14g6 (s14h 282 1586 [0xe74aebfe96598adeb57ff525045d77ebf6d0d9f539f90050d584f889a2c6755164ab48e81b9d11e8174b69591b3ca0fa44fa0df23677f6fbe2fe944088b331d78f2d0f378239f42d0de3fd28215d1163444d0143163401270670b40ecb0403a074b10ee21d24063c3640e1d11ecb04d8ef8a414ddcd8719dfc0e2d5a176125c1,0x263ba18ed18f23b3312935cb139e18a1e9f4a342d8833edb5d89645fffbf223e9dd1d036b57ba509076fe8df92c6897e67bffbed3ea4ffcd78ed7ffbfa76ffaf40a7d203667ff29d156822d657cfc]) (by decide+kernel)
def s14d6_42:=s14s 32 [0x12410b50880cc88de8440dcb9549c7d842b535196bf42ab76c6974cfeb949a5f744863614f5f18157b83086ba7e33f063e6eb9b25e335242ecce90c1869ebef04b93fb043073aeca08fc67ae77]
set_option maxHeartbeats 0 in
theorem s14l6_42:s14L6 s14d6_42:=s14g6 (s14h 319 1616 [0x960881a3b8a0656c3403cb0b4b12f444655c36c03d47ea04b6b7176350cc24096c9d9ae34096c32a6d737c654cecb8d194f032964fc4140768258329e135c8ed2c10055c28147b68208652c210440d1dc509a4e9f8ae589b5385d2a7efefe9cb60d18e0259c2215a340d4cbd1081116662d60341216dffdf91d826b8ee23df01,0xd180416a563e54d2a8ccf9bf4273dc3a3e3197f33d0ccd93a19930ccb865edafa433262e7b0663cd19830cbb8662c330e25ed6fcb81e5e37ed00e3306197f3465ec32eea35465cc01218d87383dffdf196f0cb586b018487846b8cb190832ce1e9bfa7ef8cb1b314831f6a87ff2a79827194f032be4fc656c20a3db412c195f0,0x663376066dcd19b30cd78466acd6ff319a70c]) (by decide+kernel)
def s14d6_43:=s14s 32 [0xd91f7825f9246cab77ce216efec225d74baa3fce08aec332236e1103673856a09aadcb204cc32025e92410b50880cc88de8440dcce3ef615a9a8646c80922427d]
set_option maxHeartbeats 0 in
theorem s14l6_43:s14L6 s14d6_43:=s14g6 (s14h 351 1044 [0x95b8c1150258619ff2b8713ce6a33f6424fd5165e33ee4e8467bc33e627de4adfa19ef171033d668cef8c114679c33c6057680719df050188ced8cc10336e19ab0cd38632d29bf6b3c19d70712b30ce989796212ab086fc45c19cf0ce5921a0f92f19c326fd084338e10cd185e6c254e6c3e0ce19a4bc066cc91637e337e275f,0xcc0f0396660b4b0688d9c28cef8660c349e1197f0d25a60c685c348e8ed1a3b0d218465ed346347e1a1347068ec0d1b81a230cbb81a330d17a70da34361a2b0d13835da34469e3238d0f8f5d4683cd1a1b04f96847aea219730d0b9a342609f1a0f0ced845893754504b0c34161162039621a0724257613a0e8676c340640868,0x215c4e34ee2e34b03c40821bb53821e1c44ed0391d0d3984869bc34683c5cd768d2f81a6b07aea34ce428066879eba8d2d8698c6c2c7d751403343c3879aa277e1034bece14696c092a8988d88882fb38504609c1e34ae0e34a62c]) (by decide+kernel)
def s14d6_44:=s14s 32 [0x30d7afeec27e0a231fa906baff4203289446224080c80f9764376cc88cd9260860af6ce531fe522050426ce9bb48819d7440cc04119facbf6c91037ae8221f4e7f]
set_option maxHeartbeats 0 in
theorem s14l6_44:s14L6 s14d6_44:=s14g6 (s14h 333 1589 [0xb81a9f00d4d81a970d4984351e2e083516688693c3466007dc33ce198b170663c24350e4c68bc03ee19e30cc38b834fe14204350641cb834fe05d82334e5437680f0668cac69870158311a5701438ff8cff8667c208b2d822634a61df25f01a2c0cfa1321c50403277c67edee34f642643aa03ee4857b871a34f6b6a4d871db4,0xd9affa19b70c979b7fc684c203661933219b30d5d86abc80e0a8e8699c34c61a030cd78b1a35760e2474d54466ac31c27ccc1ab701198040123340233035661a3b023f867bc332606a3c2039670b0c1aaf1e70696c05c659c1a9f26706a6c00466044c1a370201867ac331e1a970350e02330d49b4351306aac0d5386a8c00f,0x86adc26081e092f96d21acfa2e336a9b6da9c38b3e04f676340e19c736aa19c4357e49c3c10670c052668d5f8d874d203b724337e68871ab303486025b033e6199736d8213e034de10cdd8bfe21a170]) (by decide+kernel)
def s14d6_45:=s14s 32 [0x364049117a49042093042ea10a3b0c1a3c4ac888d7ad857b6a4982122ee10a3a0c1a3c4ac888d7ee857846ddd4a08a48e5d1efe0cdb9e4080c45057efee4207f]
set_option maxHeartbeats 0 in
theorem s14l6_45:s14L6 s14d6_45:=s14g6 (s14h 331 1650 [0x8ef81b2d8d75bdd3be080a337627bfb06bd46b9c035c61adf0d6986b3d9960880ab86b8c87399dbc59f89996206b7c83306b6c660d6b900d69922ce7b86619c7a36c1500d678b5ee0d6583dbd1808877c1ac77bdff523586361c2fdd834169d78ed03530d618438d2580d4c33eede9627bf540f048e5b11202ae6a106a74ed29,0x3e287ddf120531c1595d61f05277c13d7c11b2309df1b1f163f1a7094cc6c6c36d0a043be362e446ab86a6602023626057b8d879df7e30116b1440d8584efa106c1c35f6cc6bac359e009ab165b334ef8b5aa98d83904d5b307016da33769df11b030886bfc5b042ef89316635f62cb68cdda77d08d7b86bcc5b1046bbc83389,0xb42877d0d939ad54c07cf00]) (by decide+kernel)
def s14d6_46:=s14s 32 [0xc0113d0c9115e491b5a085bddf46d27fac88d2fd4bbbba976cfa110ea1e25615e9b86404bd24821049821b53b2118f12b2f5b0af94da9d90887895a527e2bd6f294aa12067d]
set_option maxHeartbeats 0 in
theorem s14l6_46:s14L6 s14d6_46:=s14g6 (s14h 322 1728 [0x6223bb10368ef72d829008da1876987ba2c2d01e181408ad960a04d3deb0428077e5ec10d9f81f054588f6096679c7c941b3b1712cc0d8ab7ee23666f7dd0b68f6ec427d1b3707b420909f354d2f706ccc7b045c5ec1277c0d88ade62365ef7dd0f7ae83eaa2f74b306cbc0bd824ef9717b2e7f4b2a15067a77c06cac24a64bc,0x2e2046d1ced20f70a814120c2044ed50a41cb836ae002870da990b540ca19a3fe903686028708369e2c56c3fe9867ec466365e53dcc6d3c5c1b4b09704b106717b2c46639c13dcd776907b8210da1840af6fa266ec11]) (by decide+kernel)
def s14d6_47:=s14s 32 [0x17850f89ddeba226c0cc6c794205d863e6ef5d10ee0832ce22c2032022c8db51a18b9137d8833576675061af5ccaef421646ce88932044689c844dcc1bc4bcf2ec93847d]
set_option maxHeartbeats 0 in
theorem s14l6_47:s14L6 s14d6_47:=s14g6 (s14h 434 1728 [0x58738839706c9c39c5ecb80f9e0263010449a10f72ce0f96a21b5704fa27a06c8ccf04100a581044ac04a08db186d7c98451b536b93e112a16f8d8f86c4c5c408050c0361ef615183cea406a868367e40d8d81f0ce21b5b16f8913e0362e05026408a5c42f314b238f5a97041b3b036167e97046d2c58814c9cfc338bd962330,0xe1c472e38aa5890244fe86e2cd1b8702d1b7733c27f06e0c3b17255208e5893119836ee73946dbc1be6b848b90dbb84c1b7f471b7b001de1b770dbb90266dcf5481a4ff1c4003bc086d9c011b851c427c6d9c21be36e627f01b6f2436b601b5b0835d536eae82836d60d1d7485ef55a4709131706d9c36ce35d63804062ce0d9,0x49a85fe19c8e03e2d2a88a11ba3216803a181f2e470216c0c5e486e1c37361b93008dc788e86e1c48643ab7aa2eed4247c16c6e5c203e0dcfa3a1b9b382baf1d380a1c408dcb8bf06e0cec42111c105c250246d98042b846e4c31dae1a9be5f8dc1806e3ccf40370e421c451b6d084f031588e86]) (by decide+kernel)
def s14d6_48:=s14s 32 [0x341c7428526c0cc6c794485d863e6fa0819b34e3351f9c85b99d22430d357cfa0770419a7b09b8288b392d480c8d9012443bbe72c31d6ef3b777ce50b2342a50b0a277]
set_option maxHeartbeats 0 in
theorem s14l6_48:s14L6 s14d6_48:=s14g6 (s14h 453 396 [0x7d69fc6f9c37c61bdf0ded86f5c2c16158b0de981b5f0c798b40bd7902f037ac183e1bcf0de58295c012462e21bc70de186efc3776190702f1b630ad28dd3853cc76aa0aa29ce1bb70dd986ebc37561903160bc1b5f2b4a0dd390dcf86e2d1c63bc28fe141711e0be3451ec8e7d096297238f3e8468a3b851cc801f086349647,0x814eb1b68bd985d0c29fe14fb0a6f870cc82a8e0785cfc2c16158b0dd78b39e870bc53e3426191b1621c2b0e1388e37a61bab0242f8e1190c87844141c1f0e0d8453dc0bc6e9c382e1c130e078190b029ee44706e9c08bc384154b885e5838164380e1c030dff86fec36c618f702f5e1786f78308c37ee1bf303a3bba37de8e3,0xe1d80f45071ec07728e1b80e903446621c7725054070bcd438de4ec17d0e39840e37870ac0e13921c530e1d81a170c8f85d1c2a0e1c13274a37be1bdb0ddb89f8f8e1d871ac29e61c670e318717ca38a7991351c5b0e2b8e78e2980540c0a719a37ae1bb318f80e278712c0388e1c4300e1f903876a7c70ec385e11c37160a89,0x160e4fa387a280e4d8724c875f071ac31c726c82fcdf1c8f0e3d844d44725c90bdf6838ce2fc718c2e9e154b20cc21bc0c8e438ae1c5f0e49871ec1afa2c6898fa01c53474391e1c7711d0471c8b21a93b03a1c87081c4f21c4b0d4a3a0cc70fc869687382d086703218b141510e41871fc8408aab8174b0a91918f8242e7e68,0x38fe4213d5b4e950bc1]) (by decide+kernel)
def s14d6_49:=s14s 32 [0x2c0cb4fce290232e9efc3bbfb7c39d3ff8b71968f878a1a79023868b0bf1e267d3d69a4093aa7ff071a6e5c48134b45821c639d0f97e38cd0a7a95c815e75fb428d2ff9116704af50277d57957f78c3437177]
set_option maxHeartbeats 0 in
theorem s14l6_49:s14L6 s14d6_49:=s14g6 (s14h 340 1824 [0x2a71017b640e639b657a07d839ae76d1039a6138e679a399603821ccb0a414b613a7686a18e23e822fd514d087703259202df0e6381cc30e5f8439760028b0e5783389272c68396e8e3966072bc039561a8729c84e23d78cc28e5397a39465c4627f297f281f7ba450c2f20daf78e5180fd51771c052cc50837a904050048e42,0xe227f72d4dfc73fc0e7dada4c17bf87da5c1cf734361eda4e39e6aa15db4b0473bcd9a8287c0b6c8439d6101d00e639aeafd3f27e693b6a2db68a39973f4514f98e75868c71b554e23e39b6053880739c399e483a6dd41a062d9da148315c29d0b70a8739c39c6a1ce30e6f926e94b21f40e6f9addac3e39a6120b5f474662de,0x358ad4e1d0e85809ecec741c3a061cf3162039621d0724d6a89d12f4dfa108740c24bd5ae56c3]) (by decide+kernel)
def s14d6_50:=s14s 32 [0x7e69f6066363cc176d9828c325e336f5a66f9767f566e6d2f4aecfe9de439b47ff9a7d8198e8f30bbb05d866bf621e4ffe0659c109942875bbfd2e6bf7fa4057ff2c26e5cc811014f6c0cb7b]
set_option maxHeartbeats 0 in
theorem s14l6_50:s14L6 s14d6_50:=s14g6 (s14h 303 1853 [0x30749c09a025e2c1d2b03a4ea7c749c54623a260524894a55a55c057715c151d1300e39354a55b95bb576d4748c5d5ea01466ec40747c3a362c100cbc0bb331d171ec43a2e3301401fe1d1f3b101d17198e8d81d17067009ec3a2670d47154071c21a20743d0f96cb050269c457194032f201d0f081d0b2638eb8b2c3e19c94d,0x56611039b0ea981d470ea18c4d400b7c0ea781d4b0ea3843a862c1d3f74ea91d8a3ae4706802ae1484da8da8e9d88e80074c00ab81434b1762346d91c400ab8b05028da1a236a2ec8e28100e98521d3721a0e979a078159931d2b08460e998314502b3010fe0657340acc3a5e107872d8963463a617e0566be32c68c71dc5bc,0xeab90ea98753c6b81cd84752c07363830108870]) (by decide+kernel)
def s14d6_51:=s14s 32 [0x6ee97c53f27e198ebf066df61fdfd9e28a86ea97bc321e21e2ee9ffe5bec43cbf2ee5553dbda8965103a3730c9fbafc19b7d88f10f10bb28a83cbf176a5d3d7f676d7efedce867f]
set_option maxHeartbeats 0 in
theorem s14l6_51:s14L6 s14d6_51:=s14g6 (s14h 275 1878 [0xfd702e70bb2c1f64bdfa99e2088f4bc2445280b8c841d104fcc383749f986979d97e582cf10fd46bb3c410a667aecf9425817f6133c7a5d10433c5668fa2412a41067a073011912e0215873b7a10e690939073f57a90dfb0a733b2fe4ba213d9e3d3e932f1021019b91621e928279ae066e09486502101b981408809e06e62c1,0x9130cfc7d99f8c73a341f4bf765467866f8a42dfda91be328ae72c97f2819e1126065b00dba4d8dd81b034b22fc0c9c12064e5916b59f8e5ca064e58d5d97f21d07452]) (by decide+kernel)
def s14d6_52:=s14s 9 [0xdb420936c0cafcb77f7b1e27e49d30064f4f13f77]
set_option maxHeartbeats 0 in
theorem s14l6_52:s14L6 s14d6_52:=s14g6 (s14h 104 550 [0xeab874dc08def86f6c3b9627e3e3a6e0771c3b861da70ed18767c3b867514761c3afe1dc7471dbf05f88658771cdcaa0bf07f1dc30ea285f881db733c076fcaa28ecb876ec0ed991c50437c0feaa28ec7876bc81096d5050220436c03b6e678ed9876bc0b839325e0e998135c626c23b560dc85fbb0df1]) (by decide+kernel)
def s14_d_6:=(((((s14d6_0++(s14d6_1++s14d6_2))++(s14d6_3++(s14d6_4++s14d6_5)))++((s14d6_6++(s14d6_7++s14d6_8))++((s14d6_9++s14d6_10)++(s14d6_11++s14d6_12))))++(((s14d6_13++(s14d6_14++s14d6_15))++(s14d6_16++(s14d6_17++s14d6_18)))++((s14d6_19++(s14d6_20++s14d6_21))++((s14d6_22++s14d6_23)++(s14d6_24++s14d6_25)))))++((((s14d6_26++(s14d6_27++s14d6_28))++(s14d6_29++(s14d6_30++s14d6_31)))++((s14d6_32++(s14d6_33++s14d6_34))++((s14d6_35++s14d6_36)++(s14d6_37++s14d6_38))))++(((s14d6_39++(s14d6_40++s14d6_41))++((s14d6_42++s14d6_43)++(s14d6_44++s14d6_45)))++((s14d6_46++(s14d6_47++s14d6_48))++((s14d6_49++s14d6_50)++(s14d6_51++s14d6_52))))))
theorem s14_l_6:s14L6 s14_d_6:=(LA (LA (LA (LA (LA s14l6_0 (LA s14l6_1 s14l6_2)) (LA s14l6_3 (LA s14l6_4 s14l6_5))) (LA (LA s14l6_6 (LA s14l6_7 s14l6_8)) (LA (LA s14l6_9 s14l6_10) (LA s14l6_11 s14l6_12)))) (LA (LA (LA s14l6_13 (LA s14l6_14 s14l6_15)) (LA s14l6_16 (LA s14l6_17 s14l6_18))) (LA (LA s14l6_19 (LA s14l6_20 s14l6_21)) (LA (LA s14l6_22 s14l6_23) (LA s14l6_24 s14l6_25))))) (LA (LA (LA (LA s14l6_26 (LA s14l6_27 s14l6_28)) (LA s14l6_29 (LA s14l6_30 s14l6_31))) (LA (LA s14l6_32 (LA s14l6_33 s14l6_34)) (LA (LA s14l6_35 s14l6_36) (LA s14l6_37 s14l6_38)))) (LA (LA (LA s14l6_39 (LA s14l6_40 s14l6_41)) (LA (LA s14l6_42 s14l6_43) (LA s14l6_44 s14l6_45))) (LA (LA s14l6_46 (LA s14l6_47 s14l6_48)) (LA (LA s14l6_49 s14l6_50) (LA s14l6_51 s14l6_52))))))
def s14_x_6:=toC256 s14_d_6
abbrev s14L7:=LevelN true s14_T 7
theorem s14g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 6 292 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s14_PM s14_QM s14_C16 s14_x_6 Wp hs=true):s14L7 Wp:=levelStep_fast (nx:=s14_x_6) hs s14_cfg s14_l_6 rfl h
def s14d7_0:=s14s 32 [0x1d20191b202488bf2482232dd468be61458044188b1002fc81de3724f432025f92410b7088317ed11fd805f905b9a47091942f7a01de090bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14l7_0:s14L7 s14d7_0:=s14g7 (s14h 697 295 [0xb190da0c4181cd0d50c3701339aeb1161b0b254729072abac94588acb106728ef56621418746b875a0ce81c1ad184a24ad4d6ab091ad5625074f1332c4568b9bd335588e7339becd6ab192dc7419ac92e545ecd3e44fecdb572d948f92d0dbe26f9269f595d09ada565c2c93edf0ea0de48d06492d1553d4d60c95820dc4411a,0xc17c12c57056e2f475a1ce2909e67587c2d6279cce53a582946cc6371db90392319e274b550d0e44ce678c52a403b258892c3364066064fe6727c6b464a250d0c076c843686f2c643eb3243c30603623843863521bd03c31311c3186f2868b17a5465e1a01a7196441db9634101cab874e99cd64ef55cb03876480d668d8d10e,0x46d0d2dff48e63e4fe81312432e332387d0a4e8d1fa63524bc44f5af80cf4b620d8288e216152c1432564f23e53399caad5c111f219cce5b239c115e48f2cced9710af26647d6ae19cac44799bb0ce09cf96f8a3a17408408f704424210ee39c109f0de589963ba9406cb825824713102567b422e215e555a93ce2422dcb820b,0x9acb10d523d162602672218b5a5ebf567480c98cb65c6094f86fa118261ab835747dfacf27d922095a724be4046ab64f2388b15c491f116204b14a6201f40765f25d57094ec7521]) (by decide+kernel)
def s14d7_1:=s14s 32 [0x6fa1bd80646c809222fc92085b844188b1002fc82dc40930b4bd19206e8c4019012fc92085b84418bf688fec02fc82dcc23064bd142058bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14l7_1:s14L7 s14d7_1:=s14g7 (s14h 740 429 [0x423ba8cc43b88d8ce0c5636a61bc27cf7fd3a30529d60962beb39d93230dd56a44811ce26584f15a59eacd312e3483116e1bab1ab8ad282f2cae8606946122675a952158af35925883634233e0f3a7d6219c9919f1ff1822b4181c8ae88f952158cd64a90a9099c94facde923511f5a9ab24fce50cf84d6d15e4951940ed74f,0x436f89be41ecbd1ce68acde8af58cd79dbe1d41bc91b5939d75d75d75922561588370e84a2732e22e9609219c196d68c3776304a7c6785d4c15029c8c52a403b2582813371ddea4e1739fe9919286a34adb44d94c7c87d6648775491e606a06a413a6f5181a81c91e91621125de968b119a0d0eda91aa1888929cfa108cc447b,0x2daf19648f9a88a92b45999e1ac189f0e55625ccce0d50d1ba7837a32c3eff490cb04b158c5f0d4f6442e9ee5cac931d572e0764ba19c772c964383682e864a0d92087d9516d28cb2b039621f450c251575d658a4419cb7de9d183018ab244599df4d8c4b875d62599d3392456b40a3a0c99a95209d019250101c8af6f323e4b,0x107092e561b91e66bd8561b91e67228ee75151981aa1af1b21f8196e08c288c12ba3f9d67921e508e6b530c62997c8481e197055b692460923e22e5622c907d160765f29d57098e97d92c3080cc8ce0c3728068c7a464a1e0d2b6d46e421c31c3e028fc92f2c458326be20d82]) (by decide+kernel)
def s14d7_2:=s14s 32 [0x216e11062005f905b98b4bd1ca05c822a0708426147806404bf248216e111020c270712fb8bea0d1002fc81ddc724f492dc220c3f8f920b72260bcbf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14l7_2:s14L7 s14d7_2:=s14g7 (s14h 676 584 [0x1312e56223cb334665cad1648892e211656845c4448a0918ad758e71128b93588419cb7408ad0e724cd160a06516672b31491e9ddea1ce2f7fa25be73e4865c65a2c46658547208f619c9028312757a775a986f09f06eff42448f94488a6dd6092253c11bb6ea88f95ec2faab29e6e47cb7aa32909287ea536e5a1b92dc2aa7a,0x499a2c1e82f4120cb383d678a072865e79c0ec9622538c4148d43e5c47d171129d283419ccd496290fa4c6a4130cb335284952bd2034988d8d20d30cb05272a6c945b3a39112efbd19f71a49724b0477481048897c119f12d0a46aaeb2839049f58c877de4ba8412c315e4b8c4ddd285956cb06488cf74810ab108339cf1028b,0x1d9339ce89d62f18131b4774e3603aeb243d92097a290dff4d8cccd7556e2908d50c17a121fd3634846a86a464b720a4915c4171826199d3d562119db5591f22a424343b758324c8caa9e8ce500f84d62ab1915677491a2bc9315281d924d69f5a00f35d6099d683dd62b888f33aeb29e227ad3c30ce21499a2e66479fd26311,0x12048606c69c68b057bdd2d93d957f69d33912819ee3519592dd572cf6]) (by decide+kernel)
def s14d7_3:=s14s 32 [0x588d100208b3f9a209b86404bf248216e11062005f905b9ae4bd33609684423f24b7088810621c3f8bf20b71fa0b29fbf645cfdfbe0019012fc95a77]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14l7_3:s14L7 s14d7_3:=s14g7 (s14h 809 680 [0x1b91e6605d1905cf82e6c172e0b931b8171ecd202e2c280b8705c182dfc16f602ddc16e63723a23c2dbd985b580b67016c64c2d7c8dd016b60b576620b470256c9d502d1ce428162e0b530882d3c05718aeba44684266169640168e0b4716202d0c161e36160e1769502271566291f4056f912dae911a3300af70056d82b5d5a,0x2dec202fbcd10de13e05d982d8c3b896204301c273c12c5ec02d7c08418062c409817d60bcb0175e10b5b05ab82ffc664785fd9202fdc802fcc17de405f584dc144785f39005f182e1c05ef82f6c221be6024785ebb30bd30282f3c80b7b23636d9b81796cd0178e1200bc305df83702eed9a40176e0bb3082ebc0805d582e9c,0x86278106158312c418a8311c1886401c30fc0861da88ccc378ae186e23ccca78619830bcae1ec770de0861588f330c270b34184604303c8307c4785fb82f4c05e380ba305c58b40ad896f9cf8176e0b6b2420893483dc02e1c18361026d5b405f99abd805b38124c0f35c97c5719f2c0c17079b0c13166b88303c5b2e060580,0x84668328c018ce04cc327c47a3ce096f9cf861f8309c5a2c42045998064d8322c8b3d96d660da030c970649877130c4f06f09f0c8f0645840c8707b45b0418be330c8306cb70c7f063d80c2b261b86258417c1796200c5b08cc031dc24786398431bc086358319c18c614868862f9062d8315c19861da9f986e18a62c83148f4,0xee0cf30677833ac2619ce406718337c022196e0c5f14f0cdb5bab8aaea968b10866b84206698333c06659aae4e2a4eaa08331c80330c8432fc20197668832dc062d852bca0659a7550caf099a0420962db0dc314c3caa53e188e0c33088338195642116665c148b86c322c2190e05665c4b54329c23cea63e18860c2f2100635,0x1a9e0352c22680da9b54b81a8ea095200d433444eaa5b94f28254069f8443d81a7641a6e15c15b5034cd3b2a401a5e696e4eaa4d2a21a561069380d23068f8346c1a2e686898343c1a160d07210d03067f840cfb4eaa19]) (by decide+kernel)
def s14d7_4:=s14s 32 [0x34400822cfe6082dee01fe04e806404bf248216e11062005f905b98102bd212097820e3d00646c809222fc911a10b7f007a8044408308d1c7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14l7_4:s14L7 s14d7_4:=s14g7 (s14h 861 852 [0x8079c48b5a95204861918271bb1891877479c42a6c54f7056df0563915d323e61f5cebacb0a0db0cccb7ca78a548575929a1ba0d46c6c06e865b50aa9b4239573305529e9f3ef207ca79092e21a78cf834579329525f29e33e843b94f915e44e4c994529cf791392c1114f06bbc10aa4b75821a806489ee4abd6231c52ce794f,0x8ee8cb6a355576b3f56527dc51c92f90ce21330316239432c11a7881a03e6a6a48d653c07d08844beb0dc07a95d1a728a4379d2633036238a36c3ea9e091f8b54969289796234b5426890cf0d50c195af868ea84122a7324693f47594ddcc090c98d00da13df8d68cb8c79c4ea24e8aa4a094ae9dcc088da686b22718bd1be19,0xa702d025988770683fd26334396c921ec91374ce44b7ac24315bd28313aa4b335bd28352320d1924b109d22308f5ce9e6e672292b2c9e88b35658f555ab8079acb7ccc535ab87b2df0457923ccebaca7980afdbee742432c3120d68d98dc0e18e88cc23ee318e555e9e72a9b980a4c71cd6a734176a8b0577490ca0cd0d00d7,0x3509e44624832b2c9cd7fa2c3729f232a48f919535924872235d64e6abacb2b2ccca786f15e48f2cceb4e7324dfb37aa7c0aa562ba23e5496495a64e60821b6d32a6daea476512f3033c368394588ccb14a362fd49f304d22a1108f834372232e33a34237a8cd49bd1330dc88d161b1afd2d89d957f6273393dc080ed8eb4ae2,0x11bb622e452a8574e35ec1d8d780b6e4b717f9d9294f2c9ef966bac66b44aff91ad5b01375d84329f296ac36b0e28af58986986e5c66060be0bc3e342b1a76e15db10bfcb114f045ec11d42c9656560a470349161]) (by decide+kernel)
def s14d7_5:=s14s 32 [0x1e69f925b84418bf0022d5e46c10f1f8646c809222044408310e22c4688010459044c280dc32364049117e49042dc22204188708c2c7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14l7_5:s14L7 s14d7_5:=s14g7 (s14h 912 1015 [0x96b1ba88912ff0160308a3ce40ba1b128cb91b296cb7ce7c7c336481a6217f88ee9022ca79ee5608dcdb2e203d68d7b04cfbb96e45fe4be53c37159f19feaad7fcd6a42d89b1aa78353f58b1436269861bc27d24ddcb95db10bfcb114f39e2f60f062239e53cb2da90d9dc280f9aa09c6a380a0e980822ff2796ea9e1e6a8488,0x87346267a17f9ee553c044086e4bcb2fa288619c07c8e088c34c2d80f8bfc937594f01f472281d42bfcb0d9c1f74403583453cb8a3b54af6c9fe1f58f8c41ca1a3e48966be2ff23b6c3726be204b04590c47a2a53d11c110c62233945c14bfe43edbceef404e8d611a98b1c29c3282c4611c79ca59ab7bd064fe82746786601a,0x191e7d8b2813037583588c7f7a91c011f2ac935d08da0da8eb05e7d6b5d75d758480c9706e0d0d514a334cb0d93c98cf2564fc5417c5e5cac088d20f5c8f3d258f9aca8ebaeb0ecd66faebaebae18fb8cf4540d52155895c3572560c593169e5b196baebac8faeb2cafcb596a33995fe5a4150446bc65c8f9506edc621be53f1,0x78c372dd46c68469c6cc6d0629466047ab65a5bb15521cc01d51d6193fe3ea4a7ccea66460cbf191f2475593d3fa0846b86114a9e28a0b59556e751120e4d70dfdd55a139ceb16e39832df0df3cfcb6b6836a39230de0cd600b58da9032335c9681db7e46e82294661e86d137ed46df908430de4fcd7598196f93af5a61a71bb,0x30de13f29c807063b582f14325a047a86a0c429d6dab0aaca8237ffd48f92d0dbe26f942ce4dc48f902034a46e8b7c506f421a6c64de78c080c228cd2289455456a9e9019119a1a31aa1ae1bb1c61948aab2cdeb80a95474fea186fac7c80c88e5f8e6b1927392ba7d4a4da946f473078464731f2557591f280ed3e3dad7aab1,0x575921ec904b129298ab2dcb8a3962923dfb9d45c111cf8032e483964925880e0a46eb5]) (by decide+kernel)
def s14d7_6:=s14s 32 [0x1961a13ed10a28fda1a35bb801e238005234f8023439032fdb23ef04bf249496ef9c42ddfd844408317efece2fdf7b44cc8465048807f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14l7_6:s14L7 s14d7_6:=s14g7 (s14h 1285 357 [0x372e260bc17c425f612f7097984bbc25d612e7025c612df096d9096b84b4c096784b2c02221d60eb30256602bfc03b19312c70961801e7c95c51bab7044afc25764256e48f659c0fa3025664d095784aac254e12a316e0d4e5705f05e14a6129f094d84a5c0949804a3c6c4128b0bc17c12870094184093f901906b71263048a,0x89c390a2ea265e2dd277018e89c184dfc26f6137709b984dbc8d89b584d9c26c6135f248a22ea2666426b6135709a98dc134f09a584449144d1c019be12cb093f8413062c42686133f2133b099b8b10266604cbc5b10ef02262656132706e2646131f092282f131b26262e00e26260dc4c3c582f130b098384c0c25fe2d01c12,0xd4500cec13ff027f613f7027e613ef204fac27ce04f8c227be484f6dcf809eb84276e04ccd6c4c4c0879811753dc0218c3f4d8207e2be586e27a648ba8a17809e7902796b7113c7344f0c277e13bb00713b701e26276613af0ae275605e5892289d384e8c6c3f10af88139f344e6c272e139306e989c78d8bc17c138b13e1bdd,0xcf3096b84a0c0ece9146b028ce14630a2f8516c228ae145308f288a278512c6e22fa0505c0989af8178288e8e288603621f4e0cef084b4c8cd30dc0262c5c4287e143b0a1b850cc281e050bc285614270826264015314230a0f8506c282e41d6e0ce30259e424ce0b0304c385175149144ccc26e2826140f22c140b0a0384445,0x9c614df0a6d8535c29a614cf0a6590a638530c297e14bb2052dc2f14b30a1184f6c2716136b17107d9833ec025c633128b1710a57852ac294e14a30a4f8526c292e14930a478522c0283e0426ce2e20faf067b84b7c25b604a1c99709e8521c588fa8bc520c28fe147b0a3b851cc23ea0a0d84f5c270e136302f146f06e1f560,0x4f7c2776138f09b784cdc6e21f615230a8f8546c2a2e0fb7075d833fc190e12e7095b84a3c24d64bd4219c0ed60757030da5fa83fb62236af8a69a2898f815130a879a2a16b62a0e15030a8184bfc20bc53fc0a5db1f148b0289612e5114fb212629ee0ddb12ff1b887b92e50b72c47c0b0704c78dd0be29e614ef0a758539c2,0x4540c70a8bc15932158f02b161587262b062dc55fc2af6055dc2ae614c30a4990a1584efc84dcc2676043fc83a87dd8340c0975913c21ac26ae97a8ab790bc055ac8dd1b8aaf8556c22a66152f26aa2ace13230ab18557c2ab615570aa9854bc2a9e154b0aa38550c0bc54fc297e148f2153b0a9b854cc2a5e152b215270a138,0x8567c2ae615470aa18541c262e13071b3715730991856dc263e5714cf0a4f8526c0bc56cc2f8a398514def142f0857105349d411317089218441c2f87df8342c25de12bb0949849bc16e0ede915af0ad58569c2b2e15a308acf8540c260640a63a9f14970289e4ad89818dc440c70a84bd5d29513ab0acd83f4af8acb8ddb4bd,0xaef9a2b8615bf09c9854bc22f014d70a51857c14770ec53ec26ee2dc04bcc24e6190fc571c2b4615770aa78552c2a160d82aee40aed9365050a6988f15d70a2b844f8c2786139b09cb84813c31b8ae984130700885843f0c1d7e0d13068784815cf662b96416160993217c21bc0eb6061f474571d6c56ec2b8615bf269a28add,0x45f214370a19909bf84c6c1e248e111326ca1f960d17097b84afc252e127703b9a5317c56ec1b160f09d58dc55ec0bc582c9aaa50a09bf8dc581c2c06057fc2bf6b715f70aef935542be6f7c159708c78af78536c228b640af59135140f0d137b099f93110f2be8579c8cc115e307e39a19160b0f04cb857c21cc31d49aa87e0,0x7856ac2a2648538c8518c0287e143b09f584f9c273e427061343026161088b907e983f3c1a3610c8f05898266c29b2843b81d7c0c468eabe2bbe426d258a2c6e0f4478b199365484e0c268611b8b17858ac869e8589c2c461662c3e161b0d16170b09815df3415bb0ad3855ec2aae15530a8784c6c261614df0a558529c28f61,0x78b3b859cc0b378d7166b0b338178b318414c209e165f090a8abf8557c814eb0a33909e38480446c83b0c1a3e10b1704cf80fc21ec31d17c571d6d295165b091e2cae0fc0df1653274f42c9e164b0b316470b2180585c2c260571c22ab6429ce14af01f828fe4eed897d849ec48be2be27a641f8a1782b0e058fc8163b5b88ad,0x5aacd0f00e2d4e121512d523c453cccdfbe215f15c16a30b4f85a6cd51e2d2e16930b47921505a1d6f8837a37168b02d0e2c168302cfe130f26088f921510b3d919807ed9a084d18407420ca5c490550130f262cce1215b60220aa272a232a4]) (by decide+kernel)
def s14d7_7:=s14s 32 [0x38117ee3ef3829d7ef7b7f7dea97e4f4ee710276095e496e214e111020c438b104982227e34408f1e86404bf248216efec220c5f9c5dac68af687bb47f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14l7_7:s14L7 s14d7_7:=s14g7 (s14h 858 1434 [0x5c2da6016a702d0e42027635d5480cb816cf0b65850670d654a8a85a12e0b638338273e00cb842144407400cb8b8832971309f0df6c038032e10b418010706e1cb10b3f80173085a9b9b16c30b5fad81f883fe2b88b5d88f16b700cd85acc5895be20de098a9280cd8149ea24662d5e0cc5441d08b10032e0ce2004ac9c80336,0x4bd5c091c285aacbdf1713080b8785c3c8362e16024b0b7d845c1c8130376cdcdd54a92812580036cae7fed88855f1406c5afc8169b353b601c63754c7e4092c23e838b81816ff0b7d816f70b7581016f30b5d85a4c0bc5bbc21ba116e72748e2d66168f08012b02f42dd601970b738b72728b3151057422dc6016df0b6d805b,0xe2eb61526aa42662eaedf5418ac848f175300df85d3c1b8802b6142be8d8ba58174734374a7a80df84519a42ddf94189c81743205cfc2e760dc54140b1ca9e81737217330b9785cac2e4e371515cd0b87842dfe2d9baa2a4a8cc955cdc5c3c04de05c8c1c171f0b8d845c5c006d8d8b61816ab0b5185a7c9db373754a7e409bc,0xb9f8d82e66f703f1002b61085e5c1c40bc9ad8845d7cd41cb82e5e109960888e08bc7834d43cd8bc58045e1dae4705e0c2efe1d96c00ab0b7c50df10af8ae2ece176302e8e6a378a27c05cec8172b3b88671085dec247044210020e0b1505c9c02ee640bbb902ee614478bb790bb585d7c2ece176306e94e501e707e8175f1b,0xc2fa633b601c018f0028617cf19aba005cc2f9617b7205f1c2f86362f2e17870a6a810b805efc3252ef6a0c5e42f761773001c637447005cc2f6e42f66045e0c085ebc02eee174f02f17430b9b90bd5817a30bbf8117a734ab25a9b1005cc0bcdd0bd1842f26b61b10bcf848e6bbb115c179b005585dac2e96b60ae7c4013b26,0x9c30168834e318230c0f817e70c0d85dec6aa8a5a80659a459214605c30260fcb0dc17c603c30168831807028600c478bff85fec2fee110bf9848373594177b23554d6514c500cb02925448cc5fbc538a658b96a88217eb196a2fce0dc5f8c006585f5c2101c1201070196a2045f8c800cb0be9ad80717df198a73e0bed845f5,0x72e0c238b8306617e7088e7c018f168400a180610c0307e060cc0c1d94a501f3346b23aa0dd0306e1833003e617db2043994a006585f8c305e1170ca52e0bf18401f31ae2108010720032c0c158060]) (by decide+kernel)
def s14d7_8:=s14s 32 [0x350902f5a5c8a4d1f218140c8d9012445f8cf4248216efec22fdefa0416e8e4d14890c2f680c8d9012445f92410b77f6f7c61fce045f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14l7_8:s14L7 s14d7_8:=s14g7 (s14h 923 1554 [0xd45521b9a0a8087c8c7c4e837cf40a3e4a1042658358e8a81818128c10d82f8846b80366567286f9e8100eb01e415ea96a596f85868e8d28e55b0ebd53154d52df923d1ba4a34c31ad4356aac6515d6024e9eef500c401432319290d3a754c0f1dad4a8ea3589620fa16d49570145589d4f3a58600a1827d28ca80438f4b2df9,0xbaeb521df79403178141e80ee4a0a36d0779401cb04113d88b920a4ee0d8e6d6986f09fa814da4c9f0df2096ca888773e89a256ae59ec3b2482ef553bb4193431d85033306eb46229f2ffa15e5e01998b06b101f86e08e789aa4a2c0aebaa0560d013f91ae2756aa8ae0fa027f22e4d62279e0f521ce1b53155b52a353d45755,0xf5d8fd8d79511e1a33097965f5bf95bac2fc8a6c9ac9f520a0a8ae4b44de29db7d3a9b8c27e4ec35d14446468cc25a5683efaf74063c4a6a8aa55a902c30f0c6f10bee288a0143401a0049d2eebac3673e0c89d68e876c7c1404f70089300b76368049c289f0944bb8a6072e86f903e52680e0a70063c12d13909f2c014356a6,0xeb35a6d7fe4f9284c775220135c8e09307d2012b0ae2be1b6a378a27cac944bb8886c57c43ffac372d8986f09f31f27f4f226a4376e98c87561552777428f8334ab40f1b23ff35c27a80a7c4f86cb6007593107736a424d7244203e7c80c8631251a618b861332b44fec545921bc9f10de0a95589529af5b6b27e48edbffd8ef,0xf103f0df2c44e632c061d3f5412433df303483ae36c38833fe5571a3ff413e2f7c1dc4912cd723960b61a5757ca756a378a27c9e92897715763d51f4a1d4c9f0de4062be6757351a3b83518c2181e2bca1f7d3ff69ae054680a9c4f86cb6d462ba7fe283bad1dff2c55105b60d4e9f2032c30f0d68eddf1c32affc25eaf3aae2,0x2baeb25f8ca0566d48957396c80797839accca7972b9d2232430d8d28c503683b43cc326d5995220527c5b3171d5d5d7795ecd427cc13d63df089700b7e146e404ac8dcb8557d005123e7d]) (by decide+kernel)
def s14d7_9:=s14s 32 [0x222fc92085b983208f11aac888d7e2bc22dda7fb28822955fb4ff5210472e80c8d9012445f92410b77f6f7c22395408d4e3fa015ab76bb207d]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14l7_9:s14L7 s14d7_9:=s14g7 (s14h 1014 1675 [0x8031e4374b21e1c4f589835d39f0063c6069064a2c97fda90203896c4d001f60f111c49c66ea0aeff46955f950166b15247c8d615d71954a20ddb3505b3523d500fb536b9e28499c81e13febfe0b4b14d4181e7d003ec53af74d8e5b584f8337d3039a966b5ac00fb56a5484ca18aed32918281218a7cb6414c718af58048633,0x80d0ec68fb512d2ff827500d98054f44ed8ca97d406cd5eaebaa1b67c4e60c3e449c603661190dc8c03acf869492d95035e802d62c3788d0d58db8e465a1e1d3a1bc8f946e8c8cd0d48da8eb5232566a6a8ad0280c900c7a4246b4024ed636a425498cb8c343018f251b11928b35865aa130fa0724aacd69809906d2db7cb252,0xaeb524bb904aabf703a39c5ecb92038584473fe1a802be47b960ade84067c6422db9a5507b6ff921dda5919f36ffc8254815645453ec077fc5b0c76380397c71ac43acb17744c4eca89ec3503c0e5cac364b3e1f1879ae472d8ae3c183e0788dfed2cbfe5d03c0e2559609719bcaeaaa4ecfa421b15f046e27867c663e4fe5b1,0xd180c58f0cb0d93aaf7a9670ca050584bdc64ad5fd934a3d11a19b19ee0894248086ed88273e654a980316f72baeb018b37192ea68a9f6a982bdeb272cf4b9a2b4ac6c06d8648a866a8952bc6a2a7951cb14521ee02e58ce53316dd759580c588e5229539e80afabb24a31912a244aedace2a08325820e44a5b0b3716260b960,0xfdabfaa21bf7115d6850e8dd3fe3fd2834435632cb6291239ae285744356348d6da2df76b9f5299224fb81f96c419e7c218c2a1414157e544b2df2df24a20a0f1b2b35d5be4f94ca33dae9dd0e8d30cf0d38eb55a2a1414f15f458014a294057ca9e854a907830a1504ed5f3512895015f16f8b5149b2b15cac057c50a938a99,0xa1b1baf9f07c163a2b86f2dd532a32e3424e3cd48d90c81d4b60ae7c4019740aa280dfb8874b2382987fc4ac6d065832b92a03ffea0c0ce8d58da0e105b68b7ddae7d4a64893ee20d961b803369b722daa1fa923eb3ff546ad80ad842be1b46560c5129653ffa62f30b6d22739416760a1307fc227c20b9e47ff9f0ddb0065c,0x2df4ef9f06c0c6498c437ef6c33a081f803362c8e24c1160c03ac5bf2219ac32ed4c25055160658614c2143a35e9144287c805dd3cf883a6b5d35c4de5d2982a60668684a879ac1b51c8db1b7d55185d2a065246aa92c0ab032c2caadf44a2]) (by decide+kernel)
def s14d7_10:=s14s 32 [0x483f33a0618f5f7865ffc04b76ac20cb47c091a1ce83c50cfa0e343427f05115ee646a3fd00191b202225110b04401901084c8370c8d901047f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14l7_10:s14L7 s14d7_10:=s14g7 (s14h 1048 1765 [0x2baea38c65831c5f0e2d8fe50076c88fb7d76d52385139d0c9ed40bddbd286e382e114f8ffc1bdf2b932f00bdcb9f01c5720708c9a1f71021b81f8b063b8a0b0ea591cd7115c907ed96fae7d0e299e154c1c4f20712dee5da880bfdcf8278a1b78944dc8ddc517b967a502ff06fdf7952e558e50dd017f8563e84e0ded84947c,0xe05d3478035e1ca70e518727cb0639361c97471c930e47a9f46e0e398146f8ac6482dba7c471ad1dd4511db149e0145608a7032d95c5009ba9f0dc71cc0391673941c870e418508b31c7f00a0471ec38ee1071cc38e63753f88e3790e8aa363471f1c67477554dc1146690b4228c0cae438d61c670386624543f9454153acae6,0x7c13e952956e15b9504519a42d08af03339471cd70026e29f1cc30a4644aa01cd321ccf0e658731c39861c3f521914a45a9f6a952b74adda8387e01770e5f872ec95a8e5b872cc395e1cab11f6eaed2befa851981e0c0bae1c930e47871ec38ee1c372a191ca6129faa962b8eae6adbcb992ed4bdfa859f828bc045581dec0cb,0xaa4eadaadb8bb32845b819bc804dd1e3a461d1f256a3a364026e439fe0737c20733c2a064428942b6ca0ed0a1166066b201cb0e8ba9f131f1cdf00e899ad50743c3a161422cc741c023a061cff0e6590db6dba8035e2cc7c1cfb039ee1cf30e77873ac8b044d719fd0e6fa9f0739c39c6c7c737c0e6bb5c736c86c544d8398ec,0x82ef8148b86c752c9a25041d470240ceecc402db18f8ea1874fc81d3b0e9b8012f21d3308e6b845c48312f941d2f1b93c2813182da51d8d5a11860673241c0711c0803360de1b91e661fa369466f4c5f5cd474bc8734c478e9584dc1bf725185fa980a093ca80fdadb5d95443a4e466045f8140e818739c39c61c43271908a60,0x1ff0daa52df0dc570032c00e388f487386c762c3b0e675533cb3aa880ad837639500e3918f89c11d4f2051f2c1d8300ebf875ec33eb3b283ad6040f1646ed93fc3eb1f11d770eb991f2e23d9621d6f2369a05138eb5810465923e15566e86a3ace1d63216c0bb0a92f4ae0eaf80756c3aae1d530ea78f856855b0f83a8e048f,0x56c0afadaa9d3d0edd876dc2cc76cc3b5e2e0ed5843b3e1d9b2daa26cca8cd2ce8a23ade1d5306d9050dd00ad8563e84e0ed3841da323e27aa0781c48767c3b362c47b2b36a271d7f236afa82b0870c663e4fe5b0765c81d9323ed46da35f63f836095278f93f8af8ec784b6b6a898ec58761c7bab38a93a3e08ebd9a3a96b6,0x54f97071cc09eab04a922b4ea339288a5e168e0a3b020097963e0ee78772c851f27f1c7b0e3b80739c239c643b8ea7c771c0e99b5c1dc363e3b5640ec790883d552556615a850760c81d5f242d08d3033d922c1cdb0e379221a31fd1824cad4aa2735598aec4a216860a37002b608cf260bc636586f6c4103f0ff8ae2478edf8,0x1cf300d38dcb7d6ff57555f46cba53714478ef7853c6a7c6807e069972a5d29b9362cdaa034e8f6caebea21deb2330238c11be01a0c281cef20713de461b93728169953d039d643896423f432f14dc9bd73420ee390e6f8b889c551635208d703c7819fc0bce370779c025e1de3320a3bbe1ddb0eeb8774c1ba]) (by decide+kernel)
def s14d7_11:=s14s 15 [0x1f832ddad8419e234790a2a17742aa82ed14b9fc33657bf6334fe43b]
set_option maxHeartbeats 0 in
theorem s14l7_11:s14L7 s14d7_11:=s14g7 (s14h 468 1916 [0x72f2c243403298fa8f1451005a58249b6169e05f3248f9e1b3e49cebad4bc1ea1008a408f724815c610c53005c629faeb125e28e304612a22d1047381a1c89029b4c4ab58af2804bccc726e10868d8377948994dc902071b7afeaa5a0d6343d48954df0350081c5be009583723c02071086a7b57d1655053724069db72fe8b5a,0x19560b53051f84df528cc2423fc11f6068f082fb908d70d3c43121155ff7fef02c7ea8a7e41de590d720537ed84bd5c23dc0d164d60d88d68cdf92fe5d87406dd306288747a2f63a48650663ca002962e561b2237b959b5114f8036e4af2f03f148c10811e62d83589c606fe1ad1f42ea5e632a125648215fbc5b61becf54f8d,0x1f623c01b7291b6187ea184628f3ac98b9428abfeffe045921514fc80dbad848181a4c12f570f7436a301b7290e3d2e97d4afa6f9319c1993a92aa8048e247fac85553de9a1c82a52282a9f41be48932f2e231b01b5199064329be0a366e28a3774555cf7c57c3688f909e536d57655dd5e059155644aa1250ff955fb9438cc,0x2918d860a004dc1c6a9eabceb25a934f81c6e0907034d89e63ed468df07a5d2fb9d422830e0ce8c006dcec61e01c99592d4370de078]) (by decide+kernel)
def s14_d_7:=(((s14d7_0++(s14d7_1++s14d7_2))++(s14d7_3++(s14d7_4++s14d7_5)))++((s14d7_6++(s14d7_7++s14d7_8))++(s14d7_9++(s14d7_10++s14d7_11))))
theorem s14_l_7:s14L7 s14_d_7:=(LA (LA (LA s14l7_0 (LA s14l7_1 s14l7_2)) (LA s14l7_3 (LA s14l7_4 s14l7_5))) (LA (LA s14l7_6 (LA s14l7_7 s14l7_8)) (LA s14l7_9 (LA s14l7_10 s14l7_11))))
def s14_x_7:=toC256 s14_d_7
def s14_d_8:=s14s 27 [0x306c010887e48083708100180e0581a0000459f90373004083439017e2d07007c8601908c143f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s14_l_8:LevelN true s14_T 8 s14_d_8:=levelStep_fast (nx:=s14_x_7) (s14h 862 295 [0xac57937224ab1e119986f2228a47d74f24aeb24b2b37129523ebaf355a9521581b9191521ba81d6661feb5d3eb55aa7d75d75959586f9c11a25159b528b2b370cf523eba7d75d65758cd7ddac37929f9d6a548562bcd66e557586f28bd544799d3e6baebac3723c3614aeb5253e73b9d6a548562bcd66e54d7586f2138a674f,0xebaeb7e89418a41b01c51ce1924e734f9c43ec33767948a526149952b14b652dd49456a56f56b51ac4478c2286c6f060253cccdebaebaebac80cd8d88dc8e18e88f28f50fc8c88526d4a65ac5b563e6baebaebaebbec11f8194f0de457548faf3ad4a90ac57937224dd19986f2266b5d3e9f21bcd75d75d75d75c77a8f3ad4a9,0xa6329bcd353854f553fd6baeb0fa9ddecd6446746e86ec64f18ab7e6b2b3e32bacdc7054b23e4b1c359a83ea322d4a95108cca7c9248abaf3a23e1b4ab387bc64f2e54db557ac4478e62934f2733755a95215d649d19e1a190c610f18c372614ba53616baeb16ed4b8cc0c8f96994371166653ebaebaebac6bacd2df648f9aca,0x852e54c6533d4de53b54f85482aa26a93aa62b032bc1bd1ce11cd66f247cdbe6f4a34c392baf3ae9f35d75935961971af1b41dd19c862412946a5ca9aea8de5865c64c51959ba23e5ee51eb5563254964e7253fbaf52ff66b8839379aeb8f9ac0edbe3daebaedf73a746a471874476c6892739a7ce71f61910a4a293ca562978,0x2450a374111e2fea31b91c81d6825d60152954c45129e666e892a62aa0f5aebae3a706cc7047487787e06442c7940a58297ea6729b0a7329eaa80aa1aa8daa58a9cacaad40cadd3436237e39278ed8fb0fb8c2754ad52f14cb58f38d4f253742951854a55365aebaca0ca8cb0d58d60de0de8e50eb0eb8f90f98ff8c8852614a,0x3114d6538d4f4543151b51262aa0aaa0aafa9bc7aa4864c647cc8eb5922b35918b2579cd3eb0c0d211b51cb1da1922a2156a172a6c282932a8aaaf18aa879448faeb269e4e66e80ec6ca3daefa88f92032a32bf03920166b2634e37a3983bc3d4320d484512754492739a7c94ea5c298ca6b29dca7ea9bc3ca8a2a46a99aa82b,0x5f490c98c463523160e00eb0f28c84527142d94]) s14_cfg s14_l_7 rfl (by decide+kernel)
def s14_x_8:=toC256 s14_d_8
def s14_d_9:=s14s 1 [0xff]
theorem s14_l_9:LevelN true s14_T 9 s14_d_9:=levelStep_fast (nx:=s14_x_8) (s14h 15 295 [0x9aebaebaebaebaebacc65aeb]) s14_cfg s14_l_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L:LowN true s14_R s14_T 10:=lowSearch s14_B s14_l_9 (by decide+kernel)

def stop_T:Nat:=0xf5ff55ffefcf4aca
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,7,15),(4,0,16),(5,0,32)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,10,[4,2,1,5,0],false):=mkSlice (w:=8) stop_B s14_B s14_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xff00ff00ff00ff00,10,[4,2,1,5,0],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact stop_s_0
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[1,3,6,7,9,11,14,16,17,18,19,22,23,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,42,44,46,48,49,50,51,52,53,54,55,56,58,60,61,62,63],[0,2,4,5,8,10,12,13,15,20,21,28,41,43,45,47,57,59])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,8,64,0x80,0x200,0x800,0x4000,0x10000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x100000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000,0x2000,0x8000,0x100000,0x200000,0x10000000,0x20000000000,0x80000000000,0x200000000000,0x800000000000,0x200000000000000,0x800000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 1 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001,0x40001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffffff]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def stops:=Packed.states g_in6 g_bank 10
def stoph:=Packed.hints stop_code
def stop_d_10:=stops 1 [0x1ff]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=[]) (stoph 0 4 [0]) stop_cfg (LevelN_nil true stop_T 9) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 17725981216081922762
def wit : Circuit := ⟨[⟨.or,[2,5]⟩,⟨.and,[0,3]⟩,⟨.and,[7,4]⟩,⟨.or,[5,1]⟩,⟨.and,[8,2]⟩,⟨.not,[7]⟩,⟨.or,[0,4]⟩,⟨.and,[11,6]⟩,⟨.and,[13,9]⟩,⟨.not,[6]⟩,⟨.or,[15,10]⟩,⟨.and,[16,12]⟩,⟨.or,[17,14]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 5) (p2 := 7) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133868__k13

theorem PEqualNP.Outside.V_meta_133868__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17725981216081922762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17725981216081922762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133868__k13.upper, PEqualNP.Outside.V_meta_133868__k13.lower⟩
