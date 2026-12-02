import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128920__k13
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
def w0:=0xcccccccccccccccc
def w1:=0xff00ff00ff00ff00
def w2:=0xffff0000ffff0000
def w3:=0xffffffff00000000
def w4:=0xaaaaaaaaaaaaaaaa
def w5:=0xf0f0f0f0f0f0f0f0
def w6:=0xfcfcfcfcfcfcfcfc
def w7:=0x3030303030303030
def w8:=0xaaaa0000aaaa
def w9:=0xffffaaaaffffaaaa
def w10:=0xaaaaaaaa00000000
def w11:=0xffff00000000
def w12:=0xfc00fc00fc00fc00
def w13:=0xeeeeeeeecccccccc
def w14:=0x3333333300000000
def w15:=0xfcfcfcfc00000000
def w16:=0xf0f0f0f00000000
def w17:=0xffffccccffffcccc
def w18:=0xffffffffcccccccc
def w19:=0xa0a0a0a0a0a0a0a
def w20:=0xffaaffaaffaaffaa
def w21:=0x2222222222222222
def w22:=0xcc00cc00cc00cc
def w23:=0xa0a0a0a0a0a0a0a0
def w24:=0xaa00aa00aa00aa00
def w25:=0xcfcfcfcf00000000
def w26:=0xcfcfcfcfcccccccc
def w27:=0xf0f0f0f000000000
def w28:=0xffffffffffff0000
def w29:=0xffffaaaaffff0000
def w30:=0xfcfc0000fcfc
def w31:=0xfffff0f0fffff0f0
def w32:=0xf0f00000f0f0
def w33:=0xffff0000cccc
def w34:=0xaa00aa00aa00aa
def w35:=0xaaaaaaaa88888888
def w36:=0xf000f000f000f000
def w37:=0xfff0fff0fff0fff0
def w38:=0xff00ff0000000000
def w39:=0xffccffccffccffcc
def w40:=0xf000f000f000f00
def w41:=0xa8a8a8a8a8a8a8a8
def w42:=0xf0fff0ff00000000
def w43:=0xfcfcfcfccccccccc
def w44:=0xffff333300000000
def w45:=0xfc00fc00fc00fc
def w46:=0x8a8a8a8a8a8a8a8a
def w47:=0xcccccccc00000000
def w48:=0xecececececececec
def w49:=0xbabababa30303030
def w50:=0xc0c0c0c0c0c0c0c0
def w51:=0xcccc0000cccc
def w52:=0xf000f000f000f0
def w53:=0xffaa0000ffaa0000
def w54:=0xffff3030ffff3030
def w55:=0xffffff00ffffff00
def w56:=0xff00ff00000000
def w57:=0xfff0fff00000000
def w58:=0x8888888888888888
def w59:=0xaaaaaaaa00aa00aa
def w60:=0xffffcc00ffffcc00
def w61:=0xaaaaaaaa
def w62:=0xc0c0c0c0c0c0c0c
def w63:=0xffff0000ffffaaaa
def w64:=0xfffff000fffff000
def w65:=0xaaaa00000000
def w66:=0xff000000ff00
def w67:=0xee00ee00cc00cc
def w68:=0xf0a0f0a0f0a0f0a
def w69:=0x3300330033003300
def w70:=0x33ff33ff00000000
def w71:=0x54545454fcfcfcfc
def w72:=0x5f5f5f5f00000000
def w73:=0xfff00000fff00000
def w74:=0xffffcfcfffff0000
def w75:=0xeeee0000cccc
def w76:=0xcfcccfcccfcccfcc
def w77:=0xfcccfcccfcccfccc
def w78:=0xffff0f00ffff0f00
def w79:=0xffffa0a0ffffa0a0
def w80:=0x3ff03ff00000000
def w81:=0x30ff30ff00000000
def w82:=0xcc00cc00cc00cc00
def w83:=0xcccceeeecccccccc
def w84:=0xee00ee00cc00cc00
def w85:=0xffff0f0f00000000
def w86:=0xffff0f0fffff0000
def w87:=0xffffa8a8ffffa8a8
def w88:=0xfffffc00fffffc00
def w89:=0xcccccccc
def w90:=0xff00ff00
def w91:=0xcfcf00000000
def w92:=0x22aa22aa22aa22aa
def w93:=0x3330333033303330
def w94:=0x3333303033333030
def w95:=0x44444444cccccccc
def w96:=0xccccfcfcccccfcfc
def w97:=0xcf00cf00cf00cf00
def w98:=0xfcfcfcfcf0f0f0f0
def w99:=0xffff030300000000
def w100:=0xffff222200000000
def w101:=0x3ff00000000
def w102:=0xfff00000000
def w103:=0xecec0000ecec
def w104:=0xec00ec00ec00ec
def w105:=0xaaa0aaa0aaa0aaa
def w106:=0x2222222200000000
def w107:=0x30303030f0f0f0f0
def w108:=0x3030baba30303030
def w109:=0x5757575700000000
def w110:=0xaaaaaaaaaaaa0000
def w111:=0xcececececececece
def w112:=0xcfffcfffcccccccc
def w113:=0xec00ec00ec00ec00
def w114:=0xeeeeeeeecceeccee
def w115:=0xf030f030f030f030
def w116:=0xf0fcf0fcf0fcf0fc
def w117:=0xf5f5f5f500000000
def w118:=0xfafafafaf0f0f0f0
def w119:=0xfafafafafafafafa
def w120:=0xff00ff00cc00cc00
def w121:=0xffff0000ffffff00
def w122:=0xffffaa00ffffaa00
def w123:=0xfffff00000000000
def w124:=0xfffff0f000000000
def w125:=0xfffffc0000000000
def w126:=0xfffffffff0f0f0f0
def w127:=0xffffffffff00ff00
def w128:=0xf0f0f0f0
def w129:=0xfcfcfcfc
def w130:=0x303000003030
def w131:=0xa8a80000a8a8
def w132:=0xaa000000aa00
def w133:=0xff00ff00cc00cc
def w134:=0x2aa02aa02aa02aa
def w135:=0x3ff03ff00cc00cc
def w136:=0x30f030f030f030f0
def w137:=0x50505050f0f0f0f0
def w138:=0x5555000055550000
def w139:=0xa0aaa0aaa0aaa0aa
def w140:=0xaa88aa88aa88aa88
def w141:=0xbabababab8b8b8b8
def w142:=0xdfdfdfdfcccccccc
def w143:=0xecececec00000000
def w144:=0xf0a0f0a0f0a0f0a0
def w145:=0xf0f0fcfcf0f0fcfc
def w146:=0xf8f8f8f8f8f8f8f8
def w147:=0xfcf0fcf0fcf0fcf0
def w148:=0xfcfffcffcccccccc
def w149:=0xffff0a0affff0a0a
def w150:=0xffff2222ffff2222
def w151:=0xffff303000000000
def w152:=0xffffcf00ffffcf00
def w153:=0xffffcfcfcccccccc
def w154:=0xffffff0000000000
def w155:=0xffffffff0000cccc
def w156:=0xecececec
def w157:=0xa0a00000a0a
def w158:=0x222200002222
def w159:=0x22aa000022aa
def w160:=0x8a8a00008a8a
def w161:=0xa0a00000a0a0
def w162:=0xcfcf0000cccc
def w163:=0xf0ff00000000
def w164:=0xfcfc00000000
def w165:=0xfcfc0000cccc
def w166:=0xcc00ee00cc00cc
def w167:=0xcc00fc00cc00fc
def w168:=0xfc00fc00cc00cc
def w169:=0x303030300000000
def w170:=0xa0a0a0aaaaaaaaa
def w171:=0xf0f00000f0f0000
def w172:=0x20202020aaaaaaaa
def w173:=0x3030303000000000
def w174:=0x30303030babababa
def w175:=0x3232323230303030
def w176:=0x4444444444444444
def w177:=0x55555f5f00000000
def w178:=0x7070707070707070
def w179:=0x8888a8a88888a8a8
def w180:=0x8a8a8a8a00000000
def w181:=0xa0a0a0a0aaaaaaaa
def w182:=0xa2a2a2a2a2a2a2a2
def w183:=0xa8a8a8a800000000
def w184:=0xa8a8a8a888888888
def w185:=0xaa0aaa0aaa0aaa0a
def w186:=0xaaaa0a0aaaaa0a0a
def w187:=0xaaaaa0a0aaaaa0a0
def w188:=0xaaaaaaaa0a0a0a0a
def w189:=0xaaaaaaaaa0a0a0a0
def w190:=0xcc0ccc0ccc0ccc0c
def w191:=0xccccccccffccffcc
def w192:=0xcccccfcf00000000
def w193:=0xccccececccccecec
def w194:=0xccfcccfcccfcccfc
def w195:=0xcfcfcfcfcfcf0000
def w196:=0xeaeaeaeac0c0c0c0
def w197:=0xeeeeeeeeeeeeeeee
def w198:=0xf0f03030f0f03030
def w199:=0xf5f5f0f0f5f5f0f0
def w200:=0xfcfcfcfc00fc00fc
def w201:=0xfcfcfcfc54545454
def w202:=0xfcfcfcfcfcfc0000
def w203:=0xff300000ff300000
def w204:=0xff30ff30ff30ff30
def w205:=0xffff00aaffff00aa
def w206:=0xffff03ffffff0000
def w207:=0xffff0f0000000000
def w208:=0xffff0fffffff0000
def w209:=0xffff575700000000
def w210:=0xffff5f5f00000000
def w211:=0xffff5f5fffff0000
def w212:=0xffff8888ffff8888
def w213:=0xffffa0a000000000
def w214:=0xffffa0a0ffffaaaa
def w215:=0xffffccccffff0000
def w216:=0xfffff0f0ffff0000
def w217:=0xfffff0ffffff0000
def w218:=0xfffffcfccccccccc
def w219:=0xfffffcfcffff0000
def w220:=0xfffffcfcfffffcfc
def w221:=0xfffffffffc00fc00
def w222:=0xaa000000aa
def w223:=0x30ff00000000
def w224:=0x333300000000
def w225:=0x54540000fcfc
def w226:=0x5f5f00000000
def w227:=0x888800008888
def w228:=0xbaba00003030
def w229:=0xcece0000cece
def w230:=0xcfcc0000cfcc
def w231:=0xd0d0f0f0f0f0
def w232:=0xfc000000fc00
def w233:=0xfccc0000fccc
def w234:=0xffcc0000ffcc
def w235:=0xfff00000fff0
def w236:=0xaa00aaaaaaaaaa
def w237:=0xaaf0fa00aaf0fa
def w238:=0xcc00ec00cc00ec
def w239:=0xccf0fc00ccf0fc
def w240:=0xfa00fa00fa00fa
def w241:=0xff000000ff0000
def w242:=0xfff0ff0000f0f0
def w243:=0x2020202aaaaaaaa
def w244:=0x30f030f00000000
def w245:=0x333033300000000
def w246:=0x3ff03ff03ff0000
def w247:=0xf0c0f0cffccffcc
def w248:=0xf0f030300000000
def w249:=0xf0f0f00ffffff00
def w250:=0xf0fcfcf0000cccc
def w251:=0xfaf0faf00aa00aa
def w252:=0xfcf0fcf00cc00cc
def w253:=0xfff0fff0ccc0ccc
def w254:=0xfff0fff0fff0000
def w255:=0x1313131300000000
def w256:=0x20aa20aa20aa20aa
def w257:=0x22222222aaaaaaaa
def w258:=0x22222222cccccccc
def w259:=0x2a2a2a2a2a2a2a2a
def w260:=0x3033303300000000
def w261:=0x3232323232323232
def w262:=0x3333020233330202
def w263:=0x3333030033330300
def w264:=0x3333030300000000
def w265:=0x3333030333330000
def w266:=0x3333202033332020
def w267:=0x3333222233330000
def w268:=0x3333300033333000
def w269:=0x3333303000000000
def w270:=0x3333303033330000
def w271:=0x33333030fffff0f0
def w272:=0x3333333330303030
def w273:=0x3333333333330000
def w274:=0x33ff22aa33ff22aa
def w275:=0x33ff30f033ff30f0
def w276:=0x3f3f3f3f00000000
def w277:=0x44445454ccccfcfc
def w278:=0x5050505050505050
def w279:=0x5050505070707070
def w280:=0x55445544ffccffcc
def w281:=0x55555050fffff0f0
def w282:=0x55555500ffffff00
def w283:=0x5555dfdf00000000
def w284:=0x55ff55ff00000000
def w285:=0x5f4c5f4c5f4c5f4c
def w286:=0x5f555f5500000000
def w287:=0x5f5f5f005f5f5f00
def w288:=0x5f5f5f5f4c4c4c4c
def w289:=0x5f5f5f5f5f005f00
def w290:=0x5f5f5f5f5f5f0000
def w291:=0x7777707077777070
def w292:=0x7777777700000000
def w293:=0x80808080cccccccc
def w294:=0x88888888aaaaaaaa
def w295:=0x8888f8f88888f8f8
def w296:=0x8a8a8a8a88888888
def w297:=0x8f8f8f8f88888888
def w298:=0xa0a0a0a0ecececec
def w299:=0xa0a0ececa0a0ecec
def w300:=0xa0eca0eca0eca0ec
def w301:=0xa0ffa0ffa0a0a0a0
def w302:=0xaa00aa00aaaaaaaa
def w303:=0xaa22aa22aa22aa22
def w304:=0xaaa0aaa0aaa0aaa0
def w305:=0xaaaa0000aaaa0000
def w306:=0xaaaa00aaaaaa00aa
def w307:=0xaaaa0202aaaa0202
def w308:=0xaaaa2020aaaa2020
def w309:=0xaaaa222200000000
def w310:=0xaaaa2222aaaa2222
def w311:=0xaaaa8888aaaa8888
def w312:=0xaaaaaa00aaaaaa00
def w313:=0xaaaaaaaa02020202
def w314:=0xaaaaaaaa20202020
def w315:=0xaaaaaaaa22222222
def w316:=0xaaaaaaaaaa00aa00
def w317:=0xaaaaeeee0000cccc
def w318:=0xaaaafafa0000f0f0
def w319:=0xaaeeaaee00cc00cc
def w320:=0xaafaaafa00f000f0
def w321:=0xaeaeaeae0c0c0c0c
def w322:=0xb0b0b0b030303030
def w323:=0xb0b0b0b0b0b0b0b0
def w324:=0xbabababababa3030
def w325:=0xbabababababababa
def w326:=0xbb00bb00bb00bb00
def w327:=0xbbbbbaba33333030
def w328:=0xc4c4c4c4c4c4c4c4
def w329:=0xcc00fc00cc00fc00
def w330:=0xcccccccceeeeeeee
def w331:=0xccccccccfcfcfcfc
def w332:=0xcccccececccccece
def w333:=0xccccfcfc00000000
def w334:=0xccccfcfc0000f0f0
def w335:=0xccccffccccccffcc
def w336:=0xcececece00000000
def w337:=0xceeeceeeceeeceee
def w338:=0xcf0fcf0fcc00cc00
def w339:=0xcfcccfcc00000000
def w340:=0xcfcecfcecfcecfce
def w341:=0xcfcf0000cfcf0000
def w342:=0xcfcf8a8acfcf0000
def w343:=0xcfcfcccccfcfcccc
def w344:=0xdddddddd00000000
def w345:=0xeaeaeaeaeaeaeaea
def w346:=0xececececa0a0a0a0
def w347:=0xececececcccccccc
def w348:=0xececececeeeeeeee
def w349:=0xeceeeceeeceeecee
def w350:=0xeecceecc00000000
def w351:=0xeecceecceecceecc
def w352:=0xeeeeececeeeeecec
def w353:=0xeeeeeeeeecececec
def w354:=0xeeeeeeeeeeeecccc
def w355:=0xf000fc00ff00ff00
def w356:=0xf0c0f0c0ffccffcc
def w357:=0xf0f00000f0f00000
def w358:=0xf0f0303000000000
def w359:=0xf0f07070f0f07070
def w360:=0xf0f0f000ffffff00
def w361:=0xf0f0f0f030303030
def w362:=0xf0f0f0f0fcfcfcfc
def w363:=0xf0f0f8f8f0f0f8f8
def w364:=0xf0f0fcfc0000cccc
def w365:=0xf0faf0fa00aa00aa
def w366:=0xf0fcf0fc00cc00cc
def w367:=0xf0fff0ffc0ccc0cc
def w368:=0xf0fff0fff0ff0000
def w369:=0xf3f3f3f300000000
def w370:=0xf4f4f4f4fcfcfcfc
def w371:=0xf8f8f8f888888888
def w372:=0xfafafafaf0faf0fa
def w373:=0xfafafafaf8f8f8f8
def w374:=0xfc00fc0000000000
def w375:=0xfc00fc00cc00cc00
def w376:=0xfc00fc00ff00ff00
def w377:=0xfc10fc10fc30fc30
def w378:=0xfcccfccc00000000
def w379:=0xfcfca8a8fcfc0000
def w380:=0xfdfdfdfdcccccccc
def w381:=0xff00f000fffff0f0
def w382:=0xff00fc00ff00fc00
def w383:=0xff0fff0f00000000
def w384:=0xff33f030ff33f030
def w385:=0xff33ff3300000000
def w386:=0xff50ff50ff50ff50
def w387:=0xff55f050ff55f050
def w388:=0xff55ff5500000000
def w389:=0xffcc0f0cffcc0f0c
def w390:=0xffccf0c0ffccf0c0
def w391:=0xffccffcc00000000
def w392:=0xffccffcccccccccc
def w393:=0xfff0fff000000000
def w394:=0xffff00ccffff00cc
def w395:=0xffff00f0ffff00f0
def w396:=0xffff00ff00000000
def w397:=0xffff00ffffff0000
def w398:=0xffff0a0a00000000
def w399:=0xffff0c0cffff0c0c
def w400:=0xffff2020ffffaaaa
def w401:=0xffff2222ffff0000
def w402:=0xffff22aaffff22aa
def w403:=0xffff30ffffff0000
def w404:=0xffff3333ffff0000
def w405:=0xffff5757ffff0000
def w406:=0xffff777700000000
def w407:=0xffff8a8affff0000
def w408:=0xffffa0aaffffa0aa
def w409:=0xffffa8a800000000
def w410:=0xffffa8a8ffff0000
def w411:=0xffffaa0000000000
def w412:=0xffffbabaffff3030
def w413:=0xffffc0c0ffffc0c0
def w414:=0xffffcccc00000000
def w415:=0xffffcf0000000000
def w416:=0xffffcfccffffcfcc
def w417:=0xffffcfcfffffcccc
def w418:=0xffffdfdfcccccccc
def w419:=0xffffececcccccccc
def w420:=0xffffececffffecec
def w421:=0xffffeeaaffffeeaa
def w422:=0xffffeeeecccccccc
def w423:=0xffffeeeeffffcccc
def w424:=0xfffff2f2f0f0f0f0
def w425:=0xfffff5f500000000
def w426:=0xfffff5f5ffff0000
def w427:=0xfffffcccfffffccc
def w428:=0xfffffcf0fffffcf0
def w429:=0xfffffcfcffffcccc
def w430:=0xffffff00ffff0000
def w431:=0xffffffff30303030
def w432:=0xffffffffcc00cc00

def s0_T : Nat := 434041037028460038
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8,16,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w19,w62],[w119,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w19,w0,w5],[w62,w4,w5],[w4,w5,w6],[w0,w5,w119]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 4 [0x1100]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w4,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x1203]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2:=[[w4,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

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
def s2_d_1:=[[w182,w0],[w4,w328]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2:=[[w19,w4,w0],[w62,w4,w0],[w23,w4,w0],[w4,w50,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3:=[[w4,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x1302]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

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
def s3_d_1:=[[w4,w323],[w345,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2:=[[w7,w4,w5],[w176,w4,w5],[w4,w50,w5],[w4,w197,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3:=[[w4,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [531]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 7668058320836127338
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,64]
def s4_QM : List Nat := [1,4,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_1:=[[w4,w50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2:=[[w62,w4,w0],[w7,w4,w5],[w4,w50],[w4,w50,w0],[w4,w50,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := rfl
def s4_d_3:=[[w4,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 5 [0x10243]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2:=[[w4,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 552262331160725418
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,128,256,512,1024]
def s6_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x5e0]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 777445748555516618
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,64,128,512,2048]
def s7_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 623758066183571624
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32,128,2048]
def s8_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 503847896420845310
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s9_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4]]
def s9_d_4:=[[w4,w0,w197,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [2]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := rfl
def s9_d_5:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 1) (nx := s9_x_4) (decHints s9_P 14 [0x1e13e01e13e03242,480]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 17220338886723170042
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s10_QM : List Nat := [1,4,256,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 12 4 16 18764998447377 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9851774511022115000
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,128,2048,32768]
def s11_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 166072770328658510
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[1,0,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,64,512]
def s12_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_3:=[[w22,w4,w0,w5],[w19,w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 4 [0x2130]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 1688875630460934
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4]
def s13_QM : List Nat := [1,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 16383 2 14 16384 16385 268435455 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0xae0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 480203637594392234
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,7,9,10],[0,2,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,128,512,1024]
def s14_QM : List Nat := [1,4,16,64,256,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2]]
def s14_d_5:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 17 [0x20011e01e21e11e0,0x22e11e0]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 776882790012029640
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,512,2048]
def s15_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3]]
def s15_d_3:=[[w22,w4,w5,w1],[w19,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 4 [0x2130]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 17213583384201326306
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s16_QM : List Nat := [1,4,8,16,256,4096]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 1080317444951510782
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s17_QM : List Nat := [1,256,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 16918593107414149834
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s18_QM : List Nat := [1,4,16,32,256,1024,4096]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 30962719891783790
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,64]
def s19_QM : List Nat := [1,16,128,256,512,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x7e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 12163282290579646668
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s20_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 7318461065330714
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,16]
def s21_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 8191 3 13 8192 67117057 549755813887 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x7e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 16918030148870662856
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s22_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 481329554681366190
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[3,2,0],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,5,7,9,10],[0,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,32,128,512,1024]
def s23_QM : List Nat := [1,16,64,256,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s23_d_3:=[[w4,w326,w0,w5],[w4,w0,w146,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := rfl
def s23_d_4:=[[w176,w4,w0,w5,w1],[w58,w4,w0,w5,w1],[w24,w4,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 8 [0x33110541]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 3 = s23_d_4.length := rfl
def s23_d_5:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 3) (nx := s23_x_4) (decHints s23_P 16 [0x13e01e1611e04225,0x1e01e]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 200976200024851146
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s24_B s1_B s1_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,64,128,512]
def s24_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,3]]
def s24_d_3:=[[w22,w4,w0,w5],[w19,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 2 = s24_d_3.length := rfl
def s24_d_4:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 2) (nx := s24_x_3) (decHints s24_P 4 [0x2130]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 12316407014408104684
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s25_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 786453085251308266
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,32,64,128,512,2048]
def s26_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 29836802804809834
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,32,64]
def s27_QM : List Nat := [1,4,16,128,256,512,1024,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 4095 4 12 4096 68736258049 281474976710655 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x8e0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 7704087667619293930
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s28_B s2_B s2_L (by decide +kernel)
def s28_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384]
def s28_QM : List Nat := [1,4,16,256,1024,4096,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x8e0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 12948046500200494
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,32]
def s29_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 4095 4 12 4096 68736258049 281474976710655 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := []
def s29_d_3:=[[w4,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 16918030320669354736
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,4,[3,1,2,4],false) := mkSlice (w := 1) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (71777214294589695,4,[1,2,0,4],false) := mkSlice (w := 0) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (281470681808895,4,[2,0,3,1],false) := mkSlice (w := 0) s30_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s30_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (3472328296227680304,3,[4,3,0],true) := mkSlice (w := 4) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s30_B s1_B s1_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,4,[3,1,2,4],false),(3689348814741910323,4,[0,3,2,4],false),(17361641481138401520,4,[4,3,0,1],true),(71777214294589695,4,[1,2,0,4],false),(281470681808895,4,[2,0,3,1],false),(18446462603027742720,4,[0,1,2,3],false),(3472328296227680304,3,[4,3,0],true),(47851476196393130,3,[1,2,4],false)]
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
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(5,[]),(1,[]),(2,[]),(4,[]),(7,[]),(6,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,5,6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,8,10,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,32,64,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s30_QM : List Nat := [1,2,4,8,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 8 8 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[2,1,0,3,4,5,8,10,6,9,7,11,12,13]]
def s30_d_3:=[[w140,w0,w5,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
def s30_d_4:=[[w185,w0,w5,w1,w2],[w140,w0,w5,w1,w2],[w4,w0,w5,w39,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 2 [102]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 3 = s30_d_4.length := rfl
def s30_d_5:=[[w52,w4,w0,w5,w1,w2],[w241,w4,w0,w5,w1],[w21,w4,w0,w5,w1,w2],[w23,w4,w0,w5,w1,w2],[w4,w0,w5,w1,w39,w2],[w4,w0,w5,w1,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 3) (nx := s30_x_4) (decHints s30_P 17 [0x1001700817291062,0]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 6 = s30_d_5.length := rfl
def s30_d_6:=[[w4,w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 6) (nx := s30_x_5) (decHints s30_P 42 [0x2528212420b2723,0x415003131b1a3432,0x9512b01400516]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 30061652932742378
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s31_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s31_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s31_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s31_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (281470681808895,4,[1,0,2,3],false) := mkSlice (w := 0) s31_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s31_B s4_B s4_L (by decide +kernel)
def s31_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(17361641481138401520,6,[1,0,3,4],false),(71777214294589695,5,[0,1,2,4],false),(6148914691236517205,4,[1,2,3,4],false),(12297829382473034410,4,[4,3,2,1],true),(1085102592571150095,4,[0,1,3,4],false),(281470681808895,4,[1,0,2,3],false),(57421771435671756,4,[0,2,4],false),(67555025218437360,4,[0,1,4],false),(14757170082422194176,4,[0,2,3],false),(71776119077928960,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(7,[]),(0,[]),(4,[]),(3,[]),(10,[]),(1,[]),(8,[]),(5,[]),(6,[]),(9,[]),(7,[(0,0,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,6,7,10,11,14,15,17,19,21,22],[0,2,4,8,9,12,13,16,18,20,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,32,64,128,1024,2048,16384,32768,131072,524288,2097152,4194304]
def s31_QM : List Nat := [1,4,16,256,512,4096,8192,65536,262144,1048576,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 12 12 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[1,0,5,3,4,6,7,2,11,10,12,9,8,13,14,15],[16,17,18]]
def s31_d_5:=[[w34,w0,w5,w20,w2],[w4,w0,w5,w1,w53],[w0,w5,w1,w53,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 22 [0x80b882320e33e011,0x3230e21e822]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 3 = s31_d_5.length := rfl
def s31_d_6:=[[w34,w4,w0,w5,w1,w2],[w34,w0,w5,w1,w2],[w52,w4,w0,w1,w2],[w138,w4,w0,w5,w1,w2],[w305,w4,w0,w5,w1,w2],[w4,w0,w5,w1,w20,w2],[w0,w5,w1,w20,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 3) (nx := s31_x_5) (decHints s31_P 196 [0x24241364541e011,0x242411a13164641e,0x164641e0110e0100,0xe0101e13e024241a,0x3e01e61e11e23e13,0x11e23e11e01e2151,0x539000e31e13e01e,0x920e3234313211b3,0xb4549000e40e20b9,0xb993423423314211,0xa131136361e02e20,0x5336115e032320e1,0xe13e0322332b2331,0x111e263363e17e01,0x32233b21e1a]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 7 = s31_d_6.length := rfl
def s31_d_7:=[[w4,w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 7) (nx := s31_x_6) (decHints s31_P 45 [0x12ba7b6b11e57007,0x10010770774b225b,0x22513b0e51077077,0x21215]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 49254461623696556
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s32_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s32_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (1085102592571150095,4,[1,0,4,3],false) := mkSlice (w := 0) s32_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s32_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (281470681808895,4,[1,2,0,3],false) := mkSlice (w := 0) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (4919131752989213764,3,[4,2,3],true) := mkSlice (w := 2) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (93823560602965,3,[3,1,2],false) := mkSlice (w := 0) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s32_B s1_B s1_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,5,[1,3,2,4],false),(3689348814741910323,5,[0,2,3,4],false),(12297829382473034410,4,[1,2,4,3],false),(1085102592571150095,4,[1,0,4,3],false),(71777214294589695,4,[0,1,4,2],false),(281470681808895,4,[1,2,0,3],false),(3472328296227680304,3,[0,3,4],false),(4919131752989213764,3,[4,2,3],true),(723401728380766730,3,[1,4,3],false),(93823560602965,3,[3,1,2],false),(1095216660735,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(4,[]),(6,[]),(2,[]),(5,[]),(8,[]),(7,[]),(9,[]),(10,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,5,7,10,11,12,13,14,15,17,18,19,21,23],[0,1,4,6,8,9,16,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,32,128,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,8388608]
def s32_QM : List Nat := [1,2,16,64,256,512,65536,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 11 11 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,2,4,3,7,5,6,8,9,10,11,12]]
def s32_d_5:=[[w4,w5,w6,w1,w2],[w0,w5,w1,w20,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 16 [0x6694005523118523]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 2 = s32_d_5.length := rfl
def s32_d_6:=[[w4,w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 2) (nx := s32_x_5) (decHints s32_P 22 [0x28e10b114e01b7e0,0x74a43232423]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 48128553126657194
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s33_B s7_B s7_L (by decide +kernel)
def s33_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,5,7,10,11,12,13,14,15,17,19,21,23],[0,2,4,6,8,9,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,32,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608]
def s33_QM : List Nat := [1,4,16,64,256,512,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4:=[[w4,w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 7344394077870
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s34_B s23_B s23_L (by decide +kernel)
def s34_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5,7,9,10],[0,4,6,8,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,8,32,128,512,1024]
def s34_QM : List Nat := [1,16,64,256,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_6:=[[w4,w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x22fe0]) s34_cfg (LevelN_nil true s34_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T : Nat := 2868256470347946
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s35_B s24_B s24_L (by decide +kernel)
def s35_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,3,5,7,12,13,17,19],[0,2,4,6,8,9,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,8,32,128,4096,8192,131072,524288]
def s35_QM : List Nat := [1,4,16,64,256,512,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_5:=[[w4,w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x7e0]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 7387867736850234
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s36_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s36_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (6148914691236517205,5,[2,3,1,4],false) := mkSlice (w := 0) s36_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (12297829382473034410,4,[2,4,3,1],true) := mkSlice (w := 1) s36_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (14757395258967641292,4,[0,3,4,2],false) := mkSlice (w := 2) s36_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (281470681808895,4,[0,3,2,1],false) := mkSlice (w := 0) s36_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s36_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s36_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_8 : SliceProp true s36_R s36_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s36_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_9 : SliceProp true s36_R s36_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s36_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_10 : SliceProp true s36_R s36_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s36_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_11 : SliceProp true s36_R s36_T (93823560602965,3,[3,2,1],false) := mkSlice (w := 0) s36_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_12 : SliceProp true s36_R s36_T (1095216660735,3,[0,2,1],false) := mkSlice (w := 0) s36_B s5_B s5_L (by decide +kernel)
def s36_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(71777214294589695,5,[0,4,1,2],false),(6148914691236517205,5,[2,3,1,4],false),(12297829382473034410,4,[2,4,3,1],true),(14757395258967641292,4,[0,3,4,2],false),(281470681808895,4,[0,3,2,1],false),(14355442858917939,4,[0,2,4],false),(3689292520605548544,4,[0,2,3],false),(71776119077928960,4,[0,1,2],false),(217020518514230019,3,[0,3,4],false),(1229782938247303441,3,[2,3,4],false),(93823560602965,3,[3,2,1],false),(1095216660735,3,[0,2,1],false)]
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
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(6,[]),(2,[]),(3,[]),(0,[]),(8,[]),(4,[]),(5,[]),(9,[]),(7,[]),(2,[(2,0,2)]),(11,[]),(6,[(0,1,2)]),(6,[(0,0,2)]),(8,[(3,1,2)]),(12,[]),(10,[]),(0,[(1,0,1)]),(2,[(2,1,3)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,4,5,8,9,10,11,12,13,17,19,20],[0,2,6,7,14,15,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,8,16,32,256,512,1024,2048,4096,8192,131072,524288,1048576]
def s36_QM : List Nat := [1,4,64,128,16384,32768,65536,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 19 19 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[1,0,5,2,3,8,6,7,9,10,19,11,20,22,23,4],[12,21,13,14,24,27,29,30,25,26,28,31,32,33,34,35],[36,37,38,40,44,15,16,17,18,39,41,42,43]]
def s36_d_3:=[[w68,w7,w1,w53],[w68,w0,w53,w37],[w7,w5,w203,w20],[w7,w5,w20,w73],[w93,w5,w20,w73]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3 := toC16 s36_d_3
theorem s36_n_3 : 5 = s36_d_3.length := rfl
def s36_d_4:=[[w68,w7,w4,w1,w2],[w68,w7,w1,w20,w2],[w68,w0,w5,w1,w53],[w68,w0,w20,w37,w2],[w7,w4,w5,w1,w203],[w7,w4,w5,w1,w53],[w7,w4,w5,w1,w73],[w7,w4,w199,w1,w2],[w7,w144,w1,w20,w2],[w7,w5,w1,w53,w20],[w7,w5,w204,w20,w2],[w7,w5,w20,w37,w2],[w93,w4,w5,w1,w73],[w93,w5,w20,w37,w2],[w4,w0,w5,w53,w37],[w0,w144,w20,w37,w2],[w0,w5,w53,w20,w37],[w0,w5,w20,w73],[w0,w5,w20,w73,w37],[w340,w5,w1,w20,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 5) (nx := s36_x_3) (decHints s36_P 29 [0x6b0a2b6b1b01baa,0xb1b7b7b3b03b2b0,0x3b5b5bdc0b222b5b]) s36_cfg s36_l_3 s36_n_3 rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 20 = s36_d_4.length := rfl
def s36_d_5:=[[w34,w7,w5,w1,w2],[w240,w4,w0,w5,w1,w2],[w68,w4,w0,w5,w1,w2],[w68,w0,w5,w1,w20,w2],[w171,w7,w4,w5,w1,w2],[w7,w138,w4,w5,w1,w2],[w7,w4,w325,w5,w1,w2],[w7,w4,w341,w5,w1,w2],[w7,w4,w5,w119,w1,w2],[w7,w4,w5,w1,w204,w2],[w7,w4,w5,w1,w20,w2],[w7,w4,w5,w1,w37,w2],[w7,w5,w1,w20,w2],[w261,w4,w5,w1,w2],[w93,w4,w5,w1,w37,w2],[w93,w4,w5,w1,w2],[w4,w0,w5,w199,w1,w2],[w4,w0,w5,w1,w386,w2],[w4,w0,w5,w1,w53],[w4,w0,w5,w1,w73],[w4,w0,w5,w1,w73,w37],[w4,w0,w5,w20,w37,w2],[w4,w343,w5,w1,w2],[w0,w144,w5,w1,w20,w2],[w0,w5,w1,w53,w20],[w0,w5,w20,w37,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 20) (nx := s36_x_4) (decHints s36_P 137 [0xb3107ca061410e09,0x3bbb0bc5eb86b2b1,0x8dbcb0089ba598,0xb8b0901bab0cb0bb,0x8b0c1c0094008bf,0xb24240b41460eb3e,0xb225c20b22c779b7,0x320c5b5b6c22db5,0xc13ab000b8b0b2c3,0x26b424c7bacfb7b3,0x3c1c0cb1e042420b,0x5c26c24c3322112b,34]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 26 = s36_d_5.length := rfl
def s36_d_6:=[[w34,w0,w5,w1,w2],[w52,w4,w0,w5,w1,w2],[w171,w4,w0,w5,w1,w2],[w7,w4,w5,w1,w2],[w278,w4,w0,w5,w1,w2],[w138,w4,w0,w5,w1,w2],[w4,w0,w357,w5,w1,w2],[w4,w0,w5,w119,w1,w2],[w4,w0,w5,w1,w20,w2],[w4,w0,w5,w1,w37,w2],[w0,w5,w1,w20,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 26) (nx := s36_x_5) (decHints s36_P 319 [0xa2e01e31311e31e0,0x31e11e21e11e01e1,0x111e215111e0344,0x670344322115151e,0xe271221220076fc,0xe096db60e27723b8,0x59ab5eb68606fb1,0x5cb09b8890a90cbb,0x460348b0803b5850,0x33437424145c1330,0x1544c40460345534,0x9b83343343433142,0x2122556060224343,0x4341e342271e2712,0xc4604040abcc4334,0x31e0424711b41331,0x43430e131311434,0x1316b44518c1e0bb,0x19c18c422446c242,0xc3e010cb1e043431,0xc2151220e15113c2,0x1e10c2e02e27c2e,0x22b440d0e19c115e,0x42241d222e13111e]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 11 = s36_d_6.length := rfl
def s36_d_7:=[[w4,w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 11) (nx := s36_x_6) (decHints s36_P 44 [0xbbab13b3eb3034b0,0x4b04b4b09b3231a3,0xbfb14b04b010012b,0x21216b22db11]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def s37_T : Nat := 2305297926860968
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s37_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (281470681808895,5,[0,2,3,1],false) := mkSlice (w := 0) s37_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (17361641481138401520,4,[0,3,1,4],false) := mkSlice (w := 4) s37_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s37_B s8_B s8_L (by decide +kernel)
def s37_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false),(281470681808895,5,[0,2,3,1],false),(17361641481138401520,4,[0,3,1,4],false),(71777214294589695,4,[0,1,2,4],false)]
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
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,1,3)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(1,[(2,1,3)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[3,5,7,12,13,19],[0,1,2,4,6,8,9,10,11,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [8,32,128,4096,8192,524288]
def s37_QM : List Nat := [1,2,4,16,64,256,512,1024,2048,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 8 8 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,1,2,3,8,9,10,11,12,4,5,13,14,6,7]]
def s37_d_3:=[[w32,w34,w52,w0],[w32,w4,w190,w1],[w34,w194,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 3 = s37_d_3.length := rfl
def s37_d_4:=[[w32,w34,w0,w5,w1],[w32,w52,w4,w0,w1],[w32,w4,w50,w0,w1],[w34,w52,w0,w5,w2],[w34,w0,w5,w39,w2],[w4,w190,w5,w1,w2],[w4,w194,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 3) (nx := s37_x_3) (decHints s37_P 7 [0x6546454]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 7 = s37_d_4.length := rfl
def s37_d_5:=[[w32,w4,w0,w5,w1],[w34,w0,w5,w1,w2],[w22,w4,w0,w5,w1,w2],[w52,w4,w0,w5,w1,w2],[w7,w4,w0,w5,w1,w2],[w4,w50,w0,w5,w1,w2],[w4,w0,w5,w1,w39,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 7) (nx := s37_x_4) (decHints s37_P 28 [0x7338005226492911,0x863b570b1b2b3a4a]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 7 = s37_d_5.length := rfl
def s37_d_6:=[[w4,w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 7) (nx := s37_x_5) (decHints s37_P 24 [0x61b38220b2e059e0,0x2e141e127231e13]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def stop_T : Nat := 20590895050936
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,2,18),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,8,[2,0,5,1,3],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,8,[2,4,5,1,3],false) := mkSlice (w := 1) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,2,1,3,4],false) := mkSlice (w := 32) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,7,[0,2,1,4,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,7,[5,3,1,4,0],true) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,5,1,4,3],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914691236517205,6,[2,3,4,1,5],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3674993371882992384,6,[2,0,4,5],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (187647121205930,6,[2,5,1,3],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (281470681743360,6,[0,2,1,3],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4294967295,5,[2,0,4,1,3],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (2459565876494606882,5,[2,3,4,5],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (12249977906276641280,5,[2,4,5,1],false) := mkSlice (w := 9) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (56294136361779,5,[2,0,5,3],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (280375465148160,5,[2,0,5,1],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3689348813882916864,5,[0,2,3,4],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (18374966855136706560,5,[0,2,1,4],false) := mkSlice (w := 40) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (723401728380766730,5,[1,5,3,4],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (23925738098196565,5,[2,4,1,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (4222189076152335,5,[0,1,4,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (868082074056920076,4,[0,4,5,3],false) := mkSlice (w := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (6148820867675914240,4,[2,1,3,5],false) := mkSlice (w := 16) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (5787213827046133840,4,[1,5,4,3],true) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (11574427654092267680,4,[3,5,4,1],true) := mkSlice (w := 5) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (13889313184910721216,4,[0,4,5,3],false) := mkSlice (w := 6) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14355442858917939,4,[2,0,5,4],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (67555025218437360,4,[5,4,1,0],true) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (12297641735351828480,4,[2,1,3,5],false) := mkSlice (w := 17) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (16557098929935,4,[0,5,1,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (1431655765,4,[2,4,1,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (16711935,4,[2,1,0,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (65535,4,[2,0,1,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (2449995581255328256,4,[2,4,5],false) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (37529424241186,4,[2,5,3],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (186916976765440,4,[2,5,1],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (56075093029632,4,[2,0,5],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (3674993371027341312,4,[0,2,4],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (56294136348672,4,[0,2,3],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (280375465082880,4,[0,2,1],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (3377751260921868,3,[0,4,5],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (43690,3,[2,1,3],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (1431633920,3,[2,1,3],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (9570295239278626,3,[2,5,4],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (2814792717434890,3,[1,5,4],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (22518341739479120,3,[5,1,4],true) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (54044020174749888,3,[0,4,5],false) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (11038065953290,3,[5,1,3],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (5570645,3,[4,2,1],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (264913582817280,3,[3,1,0],true) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (255,3,[0,2,1],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,8,[2,0,5,1,3],false),(12297829382473034410,8,[2,4,5,1,3],false),(18446744069414584320,7,[0,2,1,3,4],false),(71777214294589695,7,[0,2,1,4,5],false),(17361641481138401520,7,[5,3,1,4,0],true),(1085102592571150095,7,[0,5,1,4,3],false),(6148914691236517205,6,[2,3,4,1,5],false),(3674993371882992384,6,[2,0,4,5],false),(187647121205930,6,[2,5,1,3],false),(281470681743360,6,[0,2,1,3],false),(4294967295,5,[2,0,4,1,3],false),(2459565876494606882,5,[2,3,4,5],false),(12249977906276641280,5,[2,4,5,1],false),(56294136361779,5,[2,0,5,3],false),(280375465148160,5,[2,0,5,1],false),(3689348813882916864,5,[0,2,3,4],false),(18374966855136706560,5,[0,2,1,4],false),(723401728380766730,5,[1,5,3,4],false),(23925738098196565,5,[2,4,1,5],false),(4222189076152335,5,[0,1,4,5],false),(868082074056920076,4,[0,4,5,3],false),(6148820867675914240,4,[2,1,3,5],false),(5787213827046133840,4,[1,5,4,3],true),(11574427654092267680,4,[3,5,4,1],true),(13889313184910721216,4,[0,4,5,3],false),(14355442858917939,4,[2,0,5,4],false),(67555025218437360,4,[5,4,1,0],true),(12297641735351828480,4,[2,1,3,5],false),(16557098929935,4,[0,5,1,3],false),(1431655765,4,[2,4,1,3],false),(16711935,4,[2,1,0,4],false),(65535,4,[2,0,1,3],false),(2449995581255328256,4,[2,4,5],false),(37529424241186,4,[2,5,3],false),(186916976765440,4,[2,5,1],false),(56075093029632,4,[2,0,5],false),(3674993371027341312,4,[0,2,4],false),(56294136348672,4,[0,2,3],false),(280375465082880,4,[0,2,1],false),(3377751260921868,3,[0,4,5],false),(43690,3,[2,1,3],false),(1431633920,3,[2,1,3],false),(9570295239278626,3,[2,5,4],false),(2814792717434890,3,[1,5,4],false),(22518341739479120,3,[5,1,4],true),(54044020174749888,3,[0,4,5],false),(11038065953290,3,[5,1,3],false),(5570645,3,[4,2,1],false),(264913582817280,3,[3,1,0],true),(255,3,[0,2,1],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(11,[]),(6,[]),(7,[]),(15,[]),(4,[]),(13,[]),(9,[]),(5,[]),(3,[]),(20,[]),(8,[]),(17,[]),(22,[]),(18,[]),(0,[]),(10,[]),(1,[]),(37,[]),(12,[]),(19,[]),(21,[]),(33,[]),(14,[]),(32,[]),(16,[]),(35,[]),(29,[]),(36,[]),(23,[]),(24,[]),(38,[]),(48,[]),(31,[]),(6,[(2,0,3)]),(30,[]),(28,[]),(4,[(3,3,4)]),(34,[]),(26,[]),(44,[]),(25,[]),(0,[(1,0,3)]),(41,[]),(42,[]),(3,[(1,1,2)]),(0,[(2,0,3)]),(1,[(1,0,3)]),(47,[]),(39,[]),(18,[(2,0,2)]),(27,[]),(5,[(2,0,3)]),(40,[]),(4,[(1,3,4)]),(17,[(2,1,3)]),(49,[]),(1,[(2,0,3)]),(3,[(1,0,3)]),(46,[]),(1,[(1,3,0),(0,5,4)]),(0,[(1,3,0),(0,5,4)]),(1,[(3,0,2)]),(43,[]),(5,[(2,1,3)]),(1,[(2,2,3)]),(1,[(3,1,2),(1,0,3)]),(0,[(3,0,4)]),(1,[(3,1,2)]),(32,[(3,1,2)]),(1,[(1,2,3)]),(1,[(3,0,4)]),(5,[(1,1,3)]),(33,[(0,0,2)]),(1,[(1,3,0),(0,5,2)]),(1,[(3,0,2),(1,5,3)]),(1,[(1,2,3),(1,0,3)]),(45,[]),(0,[(0,0,4)]),(2,[(0,0,1)]),(9,[(0,0,1)]),(37,[(0,1,2)]),(4,[(0,0,2)]),(19,[(2,0,2)]),(1,[(3,1,2),(2,0,3)]),(0,[(2,2,3)]),(1,[(0,2,4)]),(33,[(0,1,2)]),(0,[(1,0,3),(2,0,3)]),(4,[(1,1,3)]),(4,[(2,0,1)]),(4,[(2,2,3)]),(5,[(0,1,2)]),(1,[(1,3,0),(0,5,4),(3,1,2)]),(1,[(1,0,2)]),(1,[(3,2,4)]),(5,[(2,2,3)]),(5,[(3,1,2)]),(33,[(2,0,2)]),(1,[(1,3,2),(3,1,5)]),(1,[(1,3,0),(0,5,2),(3,1,2)]),(5,[(2,2,4)]),(32,[(1,0,1)]),(33,[(2,1,2)]),(35,[(0,1,2)]),(4,[(2,2,3),(3,5,0)]),(9,[(0,0,1),(1,4,2)]),(8,[(1,0,1)]),(9,[(3,0,1)]),(17,[(2,0,2)]),(1,[(1,3,0),(3,2,5)]),(1,[(1,3,2),(0,4,5)]),(1,[(2,4,2),(1,5,1)]),(5,[(2,0,3),(2,2,4)]),(5,[(2,2,3),(3,5,1)]),(2,[(0,0,3)]),(19,[(2,1,3)]),(34,[(1,0,2)]),(34,[(2,0,2)]),(36,[(1,0,2)]),(36,[(2,1,2)]),(1,[(3,1,2),(3,0,4)]),(4,[(1,1,3),(0,5,0)]),(5,[(1,1,3),(2,0,3)]),(5,[(2,2,3),(2,2,4)]),(5,[(2,2,4),(0,1,2)]),(1,[(1,2,3),(0,5,4),(2,5,1)]),(1,[(1,2,3),(1,3,0),(0,5,4)]),(1,[(1,2,3),(1,3,0),(0,6,2)]),(1,[(1,2,3),(1,3,0),(0,6,4)]),(1,[(1,2,3),(1,3,0),(2,5,1)]),(1,[(1,3,0),(3,2,5),(0,5,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,4,5,7,12,13,18,19,20,22,23,28,29,33,35,36,37,39,41,44],[1,2,6,8,9,15,16,17,25,26,30,31,32,38,40,43,45,46,49,50,51,52,53,54,55,57,60])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,16,32,128,4096,8192,262144,524288,1048576,4194304,8388608,268435456,536870912,8589934592,34359738368,68719476736,137438953472,549755813888,2199023255552,17592186044416]
def stop_QM : List Nat := [2,4,64,256,512,32768,65536,131072,33554432,67108864,1073741824,2147483648,4294967296,274877906944,1099511627776,8796093022208,35184372088832,70368744177664,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,144115188075855872,1152921504606846976]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 131 131 134217727 20 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,3,1,5,6,17,9,4,12,11,13,7,10,8,19],[23,21,20,25,18,15,27,31,22,24,30,26,33,28,36,29],[39,42,37,44,41,43,14,45,46,53,32,34,49,48,35,16],[51,47,55,54,59,56,60,61,65,57,63,64,73,58,67,131],[38,69,71,68,74,62,66,70,75,133,137,52,76,77,132,135],[136,138,139,156,78,79,80,134,140,142,143,149,157,176,179,200],[81,145,155,158,161,166,175,181,190,265,266,278,319,40,72,82],[83,141,154,159,160,162,167,168,169,172,174,177,182,194,207,209],[216,223,238,252,264,270,273,281,288,329,84,86,87,147,152,163],[165,171,173,187,189,192,193,196,202,204,206,210,211,212,219,220],[224,225,226,227,247,249,250,261,263,268,269,272,275,277,279,280],[282,289,292,293,322,331,334,381,451,454,456,89,98,144,146,151],[153,164,170,178,180,184,185,186,188,191,195,197,199,201,203,208],[213,214,215,221,222,229,231,232,237,240,244,254,258,259,267,271],[276,283,284,285,286,287,290,297,300,302,304,305,308,311,312,317],[320,323,330,335,338,377,378,394,409,413,428,449,450,85,88,90],[91,92,148,150,183,198,205,217,218,228,230]]
def stop_d_4:=[[w75,w84,w6,w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 1 = stop_d_4.length := rfl
def stop_d_5:=[[w101,w0,w12,w6,w9,w3],[w101,w0,w6,w1,w9,w3],[w102,w0,w6,w1,w9,w3],[w8,w166,w83,w6,w2,w3],[w8,w67,w13,w6,w2,w3],[w75,w4,w84,w6,w2,w3],[w11,w7,w81,w0,w1,w9],[w11,w7,w0,w42,w1,w9],[w135,w7,w4,w2,w3],[w4,w13,w377,w2,w3],[w4,w13,w6,w1,w2,w99],[w0,w12,w6,w9,w125,w3],[w0,w6,w1,w9,w123,w3],[w0,w6,w1,w9,w125,w3],[w13,w6,w1,w2,w87,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 18 [0x77cbcb05f40f1d1d,0x6bb760df1d5b2d5b,0x6b5b8b]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 15 = stop_d_5.length := rfl
def stop_d_6:=[[w89,w4,w113,w48,w5,w2,w3],[w156,w4,w0,w113,w5,w2,w3],[w129,w4,w13,w6,w1,w2],[w101,w4,w0,w12,w6,w2,w3],[w101,w4,w0,w6,w1,w2,w3],[w102,w4,w0,w6,w1,w2,w3],[w102,w0,w5,w1,w9,w3],[w130,w8,w30,w0,w6,w1,w3],[w223,w7,w4,w0,w1,w2,w3],[w225,w4,w0,w6,w1,w2,w3],[w8,w165,w0,w5,w1,w3],[w8,w30,w7,w0,w1,w3],[w8,w238,w0,w193,w5,w2,w3],[w8,w166,w0,w83,w5,w2,w3],[w8,w104,w0,w48,w5,w2,w3],[w8,w67,w0,w13,w5,w2,w3],[w8,w80,w0,w12,w6,w2,w3],[w8,w80,w0,w6,w1,w2,w3],[w8,w57,w0,w6,w1,w2,w3],[w8,w7,w108,w0,w1,w2,w3],[w8,w7,w81,w0,w1,w2,w3],[w8,w7,w4,w0,w1,w86,w3],[w8,w7,w4,w0,w1,w74,w3],[w8,w7,w49,w0,w1,w2,w3],[w8,w7,w0,w25,w1,w74,w3],[w8,w7,w0,w5,w1,w29,w3],[w8,w7,w0,w42,w1,w2,w3],[w8,w7,w0,w12,w2,w3],[w8,w7,w0,w1,w78,w3],[w8,w7,w0,w1,w86,w3],[w8,w7,w0,w1,w29,w3],[w8,w7,w0,w1,w152,w3],[w8,w7,w0,w1,w74,w3],[w8,w108,w0,w5,w1,w2,w3],[w8,w109,w0,w6,w1,w2,w3],[w8,w72,w0,w6,w1,w2,w3],[w8,w49,w0,w5,w1,w2,w3],[w8,w0,w112,w5,w1,w2,w3],[w8,w0,w142,w5,w1,w2,w3],[w8,w0,w5,w1,w2,w418,w3],[w8,w0,w5,w1,w74,w3],[w8,w0,w12,w77,w6,w2,w3],[w8,w0,w6,w1,w2,w209,w3],[w8,w0,w6,w1,w2,w210,w3],[w8,w0,w6,w1,w79,w3],[w8,w0,w6,w1,w87,w3],[w8,w0,w6,w1,w29,w3],[w8,w83,w6,w1,w2,w3],[w8,w13,w6,w1,w2,w3],[w228,w7,w4,w0,w1,w2,w3],[w51,w4,w84,w13,w5,w2,w3],[w91,w7,w4,w0,w1,w74,w3],[w231,w4,w0,w5,w1,w2,w100],[w103,w104,w4,w0,w5,w2,w3],[w103,w4,w0,w113,w5,w2,w3],[w75,w67,w4,w0,w5,w2,w3],[w75,w4,w0,w84,w5,w2,w3],[w75,w4,w13,w6,w1,w2,w3],[w32,w71,w4,w0,w1,w2,w3],[w163,w7,w4,w0,w1,w2,w3],[w30,w71,w4,w0,w1,w2,w3],[w30,w4,w13,w6,w1,w2,w3],[w11,w45,w0,w6,w9,w3],[w11,w40,w7,w0,w1,w9,w3],[w11,w7,w81,w4,w0,w1,w2],[w11,w7,w4,w0,w42,w1,w2],[w11,w7,w4,w0,w1,w78,w3],[w11,w7,w4,w0,w1,w152,w3],[w11,w7,w0,w97,w1,w9,w3],[w11,w7,w6,w1,w9,w3],[w11,w4,w0,w12,w6,w88,w3],[w11,w4,w0,w6,w1,w79,w3],[w11,w4,w0,w6,w1,w87,w3],[w11,w4,w0,w6,w1,w64,w3],[w11,w4,w0,w6,w1,w88,w3],[w11,w0,w76,w5,w1,w9,w3],[w11,w0,w36,w6,w1,w9,w3],[w11,w0,w5,w42,w1,w9],[w11,w0,w5,w12,w9,w3],[w11,w0,w5,w77,w1,w9,w3],[w11,w0,w5,w15,w1,w9],[w11,w0,w12,w6,w1,w9,w3],[w11,w0,w12,w6,w9,w3],[w11,w0,w15,w6,w1,w9],[w33,w7,w46,w4,w0,w1,w3],[w33,w7,w4,w6,w1,w3],[w33,w41,w4,w0,w6,w1,w3],[w33,w4,w0,w5,w42,w1],[w33,w4,w0,w5,w12,w3],[w33,w4,w0,w5,w15,w1],[w33,w4,w0,w12,w6,w3],[w33,w4,w0,w15,w6,w1],[w22,w0,w5,w9,w64,w3],[w167,w179,w4,w0,w5,w2,w3],[w104,w4,w0,w143,w5,w2,w3],[w67,w10,w4,w13,w6,w2,w3],[w67,w4,w13,w6,w2,w3],[w168,w184,w4,w0,w5,w2,w3],[w45,w4,w0,w6,w2,w29,w3],[w45,w4,w13,w6,w2,w3],[w134,w4,w0,w6,w2,w3,w221],[w80,w0,w12,w6,w2,w9,w3],[w80,w0,w6,w1,w2,w9,w3],[w135,w4,w0,w5,w2,w3],[w135,w4,w0,w6,w2,w3],[w246,w4,w0,w12,w6,w2,w3],[w16,w4,w49,w0,w1,w2,w3],[w57,w0,w6,w1,w2,w9,w3],[w258,w4,w13,w5,w1,w2,w3],[w92,w26,w5,w1,w2,w3],[w7,w108,w4,w0,w1,w2,w3],[w7,w81,w4,w148,w1,w2,w3],[w7,w81,w0,w1,w2,w9,w3],[w7,w71,w4,w0,w1,w2,w3],[w7,w177,w4,w0,w1,w2,w3],[w7,w283,w4,w0,w1,w2,w3],[w7,w109,w4,w0,w1,w2,w3],[w7,w46,w0,w1,w2,w29,w3],[w7,w41,w4,w1,w2,w3,w18],[w7,w10,w4,w0,w15,w1,w2],[w7,w35,w141,w0,w1,w2,w3],[w7,w35,w6,w1,w2,w3],[w7,w4,w141,w0,w1,w2,w3],[w7,w4,w324,w0,w1,w2,w3],[w7,w4,w0,w342,w1,w2,w3],[w7,w4,w0,w1,w2,w207,w3],[w7,w4,w0,w1,w2,w400,w3],[w7,w4,w0,w1,w2,w403,w3],[w7,w4,w0,w1,w2,w407,w3],[w7,w4,w0,w1,w2,w214,w3],[w7,w4,w0,w1,w2,w412,w3],[w7,w4,w0,w1,w2,w415,w3],[w7,w4,w0,w1,w2,w217,w3],[w7,w4,w12,w2,w3,w18],[w7,w4,w6,w1,w2,w29,w3],[w7,w4,w6,w1,w63,w3],[w7,w4,w148,w1,w2,w3],[w7,w4,w1,w2,w218,w3],[w7,w0,w42,w1,w2,w9,w3],[w7,w0,w12,w2,w9,w3],[w108,w4,w0,w5,w1,w2,w3],[w175,w95,w4,w5,w1,w2,w3],[w70,w4,w26,w5,w1,w2],[w277,w4,w0,w5,w1,w2,w3],[w71,w4,w0,w27,w1,w2,w3],[w71,w4,w0,w12,w2,w3],[w71,w4,w0,w15,w1,w2,w3],[w41,w0,w6,w1,w2,w29,w3],[w41,w13,w6,w1,w2,w3],[w10,w4,w0,w6,w1,w2,w99],[w10,w4,w0,w6,w1,w2,w85],[w10,w0,w6,w1,w2,w87,w3],[w59,w114,w6,w1,w2,w3],[w35,w141,w0,w5,w1,w2,w3],[w35,w0,w5,w15,w1,w2],[w35,w0,w12,w6,w2,w3],[w35,w0,w15,w6,w1,w2],[w35,w13,w6,w1,w2,w3],[w4,w49,w0,w25,w1,w2,w3],[w4,w49,w0,w6,w1,w2,w3],[w4,w49,w0,w1,w2,w54,w3],[w4,w49,w0,w1,w2,w31,w3],[w4,w49,w6,w1,w2,w3],[w4,w327,w0,w5,w1,w2,w3],[w4,w0,w26,w5,w1,w2,w151],[w4,w0,w355,w5,w2,w44],[w4,w0,w5,w15,w1,w63],[w4,w0,w5,w1,w2,w100,w424],[w4,w0,w12,w6,w2,w206,w3],[w4,w0,w12,w6,w2,w29,w3],[w4,w0,w12,w6,w2,w125,w3],[w4,w0,w12,w6,w63,w3],[w4,w0,w379,w6,w1,w2,w3],[w4,w0,w15,w6,w1,w2,w29],[w4,w0,w15,w6,w1,w63],[w4,w0,w6,w38,w1,w2,w99],[w4,w0,w6,w1,w2,w206,w3],[w4,w0,w6,w1,w2,w208,w3],[w4,w0,w6,w1,w2,w209,w3],[w4,w0,w6,w1,w2,w405,w3],[w4,w0,w6,w1,w2,w211,w3],[w4,w0,w6,w1,w2,w213,w3],[w4,w0,w6,w1,w2,w409,w3],[w4,w0,w6,w1,w2,w410,w3],[w4,w0,w6,w1,w2,w123,w3],[w4,w0,w6,w1,w2,w125,w3],[w4,w83,w6,w1,w2,w3],[w4,w337,w12,w6,w2,w3],[w4,w26,w5,w1,w2,w44],[w4,w26,w5,w1,w60,w3],[w4,w347,w15,w6,w1,w2,w3],[w4,w84,w13,w6,w2,w3],[w4,w13,w5,w1,w2,w44],[w4,w13,w145,w1,w2,w3],[w4,w13,w12,w6,w2,w3],[w4,w13,w15,w6,w1,w2],[w4,w13,w15,w6,w1,w2,w3],[w4,w13,w98,w1,w2,w3],[w4,w13,w6,w1,w2,w29,w3],[w4,w114,w6,w1,w2,w3],[w4,w5,w43,w1,w2,w44],[w4,w5,w1,w2,w100,w422],[w4,w5,w1,w2,w419,w3],[w4,w6,w1,w2,w153,w3],[w0,w112,w5,w1,w2,w9,w3],[w0,w5,w1,w9,w123,w3],[w0,w12,w6,w9,w88,w3],[w0,w6,w1,w9,w64,w3],[w0,w6,w1,w9,w88,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 15) (nx := stop_x_5) (decHints stop_P 1051 [0x77226272370df5b7,0x31f840f62e7969bb,0x6d8de0f0c7b33e0f,0x7b009007441e7bfb,0xe40e6b001e67b1e6,0xf0b4648b66494cb0,0xf0bc1f0b0b5b070d,0xb9941f0b0b5b070d,0x95b5b0cb94692e0c,0x9008bcb8b1d5b8b9,0x6b996b6005599009,0xe6a70df008b5c006,0xb457b55905c5b900,0x2b5c0e5b1d1e6007,0xb900990099aa002b,0x99002c2c000e96b6,0x6996b996966b4e96,0x69663e9c1f5ca0e9,0x41f5ca0e90096b99,0x1005f0d4c8d663e9,0xdf80f10b5bb70df,0x5f51fd70df5b0b66,0x6b51f180df6b0090,0x96b6963f20994074,0xb8b80f8bcb0e8bcb,0xf0f461f6cb80f0ec,0xb1e469f0f62261f8,0xb60e8d6cbcb8dcbc,0xf64cb228b429424,0xb0c61fcb0b944dbe,0x8b8b0b96dcbfb6cc,0x6d6cf6d8bcbb1fcb,0xc2e694466cb48dcb,0xfcb8b31f66c6ccb0,0x8bcbb1f8b8bcb940,0xb6cfcbcb6cf6cf8b,0x60df66cb6696644c,0x6360df360df0ecb3,0xb44fbfb20e722426,0x7bb778bbbcbcbbbb,0xbbbcbcb1e24470e6,0x726744660e78b778,0x8b7c0edb0b0b7722,0xdf10efb7c0b7c8b,0xe5b11d17c70df7c6,0xf5b1e7d1f75b0e70,0xdf17bb660df1e741,0x75b775b95b5b9c60,0xbbb160df1e795b2e,0xcbcb31f42c40f8b5,0x1f77cbcb1171f1e7,0x91e296e0f401c777,0xa4b101b0f0f0cb0,0x79600799706b5b0e,0x1c001c140272620e,0xcbcb8877140e01c0,0x8b71f72d772dbb77,0x922962200911778b,0x877cbcb77112620e,0x2c61f0cb1e766778,0xac5bcb0e5bac0e5b,0xbb1f8b5b8b5b5b8b,0x79002266228905b5,0x609280df95c1179,0x6b3e7962f95b0077,0x92c62f5076063f6b,0xe9695b990e26b5b6,0xe2967990799bb5c0,0xe75b779cb9797551,0x62272969727bbcb0,0x24e79695b7700776,0x20f41d0081c01c26,0xf901e9009aa920f4,0xababbbbb0cfc860d,0xbe1f5b5b9551e296,0x9bb9bbbb99cbbb88,0x6229296990bbcb0e,0x9807080704b11996,0x6b1e71828f18f1f0,0xac77665e71b1b969,0x2200226675b11779,0xe75b77bb5c1e266,0x5b5c0e75b5ce70df,0x205f05f7751f0e7,0x902005b0d20607b0,0x95c77265b4c90900,0xe75b3e79080df77,0xdf9bb772733f33f,0x90022776622779f7,0xe206b092ab5b4c90,0x61e71b1b9695b770,0x6b05b0e0bbcb1e26,0x6c6b5b0d00cab0,0x7661e7fc0d770cfc,0xd3df1f7b451e7447,0xb6c0cfb0e0cfbfb6,0xb7b7bfb0c6c0e0cf,0xacac8b8ba0fac8b8,0xfacac9accbcb8b8b,0xa8bac8b8baa40fe1,0xb8ba0f8be0ff1f3e,0xb8b8bac8bac8bac8,0x31f28facac9acc]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 209 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w61,w7,w4,w6,w1,w2,w3],[w61,w4,w0,w5,w15,w1,w2],[w61,w4,w0,w12,w6,w2,w3],[w61,w4,w0,w15,w6,w1,w2],[w89,w4,w48,w5,w1,w2,w3],[w156,w4,w0,w48,w5,w1,w2,w3],[w129,w10,w4,w0,w6,w1,w2],[w157,w8,w7,w0,w1,w2,w3],[w102,w4,w0,w5,w1,w2,w3],[w159,w0,w5,w1,w2,w3],[w159,w0,w5,w1,w60,w3],[w130,w30,w4,w0,w6,w1,w2,w3],[w226,w4,w0,w5,w1,w2,w3],[w160,w8,w7,w0,w1,w2,w3],[w160,w7,w4,w0,w1,w2,w3],[w161,w8,w0,w6,w1,w2,w3],[w131,w8,w0,w6,w1,w2,w3],[w131,w30,w4,w0,w6,w1,w2,w3],[w131,w4,w0,w6,w1,w2,w3],[w132,w8,w7,w0,w1,w2,w3],[w132,w8,w0,w6,w1,w2,w3],[w65,w8,w7,w0,w5,w1,w2,w3],[w65,w8,w7,w0,w1,w2,w3],[w65,w8,w0,w6,w1,w2,w3],[w65,w7,w4,w0,w5,w1,w2,w3],[w65,w7,w4,w0,w1,w2,w3],[w65,w4,w0,w6,w1,w2,w3],[w8,w30,w4,w0,w5,w1,w3],[w8,w30,w4,w0,w6,w1,w3],[w8,w30,w0,w5,w1,w3],[w8,w30,w0,w6,w1,w3],[w8,w22,w0,w36,w5,w2,w3],[w8,w45,w4,w0,w6,w2,w3],[w8,w45,w0,w5,w2,w3],[w8,w45,w0,w6,w2,w3],[w8,w19,w7,w0,w1,w2,w3],[w8,w40,w7,w0,w1,w2,w3],[w8,w16,w7,w4,w0,w1,w2,w3],[w8,w16,w7,w0,w1,w2,w3],[w8,w57,w0,w5,w1,w2,w3],[w8,w7,w46,w0,w1,w2,w3],[w8,w7,w24,w0,w1,w2,w3],[w8,w7,w10,w0,w5,w1,w2,w3],[w8,w7,w10,w0,w1,w2,w3],[w8,w7,w4,w0,w25,w1,w2,w3],[w8,w7,w4,w6,w1,w2,w3],[w8,w7,w0,w97,w1,w2,w3],[w8,w7,w0,w25,w1,w2,w3],[w8,w7,w0,w6,w1,w2,w3],[w8,w7,w0,w38,w1,w2,w3],[w8,w7,w6,w1,w2,w3],[w8,w107,w0,w1,w2,w3],[w8,w136,w0,w1,w2,w3],[w8,w70,w0,w5,w1,w2],[w8,w72,w0,w5,w1,w2,w3],[w8,w178,w0,w1,w2,w3],[w8,w23,w0,w6,w1,w2,w3],[w8,w41,w0,w6,w1,w2,w3],[w8,w24,w0,w6,w1,w2,w3],[w8,w10,w0,w6,w1,w2,w3],[w8,w4,w0,w26,w5,w1,w2,w3],[w8,w4,w0,w27,w6,w1,w2,w3],[w8,w4,w0,w5,w43,w1,w2,w3],[w8,w4,w0,w5,w1,w86,w3],[w8,w4,w0,w12,w6,w2,w3],[w8,w4,w0,w15,w6,w1,w2,w3],[w8,w0,w332,w5,w1,w2,w3],[w8,w0,w193,w5,w1,w2,w3],[w8,w0,w83,w5,w1,w2,w3],[w8,w0,w111,w5,w1,w2,w3],[w8,w0,w76,w5,w1,w2,w3],[w8,w0,w25,w5,w1,w2,w3],[w8,w0,w26,w5,w1,w2,w3],[w8,w0,w48,w5,w1,w2,w3],[w8,w0,w13,w5,w1,w2,w3],[w8,w0,w36,w6,w1,w2,w3],[w8,w0,w115,w1,w2,w3],[w8,w0,w359,w1,w2,w3],[w8,w0,w27,w6,w1,w2,w3],[w8,w0,w5,w42,w1,w2,w3],[w8,w0,w5,w117,w1,w2,w3],[w8,w0,w5,w12,w2,w3],[w8,w0,w5,w77,w1,w2,w3],[w8,w0,w5,w15,w1,w2,w3],[w8,w0,w5,w43,w1,w2,w3],[w8,w0,w5,w1,w2,w210,w3],[w8,w0,w5,w1,w2,w406],[w8,w0,w5,w1,w2,w425,w3],[w8,w0,w5,w1,w205,w3],[w8,w0,w5,w1,w149,w3],[w8,w0,w5,w1,w78,w3],[w8,w0,w5,w1,w86,w3],[w8,w0,w5,w1,w150,w3],[w8,w0,w5,w1,w212,w3],[w8,w0,w5,w1,w79,w3],[w8,w0,w5,w1,w122,w3],[w8,w0,w5,w1,w29,w3],[w8,w0,w5,w1,w60,w3],[w8,w0,w5,w1,w215,w3],[w8,w0,w363,w1,w2,w3],[w8,w0,w116,w1,w2,w3],[w8,w0,w146,w1,w2,w3],[w8,w0,w12,w6,w1,w2,w3],[w8,w0,w12,w6,w2,w3],[w8,w0,w147,w1,w2,w3],[w8,w0,w15,w6,w1,w2,w3],[w8,w0,w98,w1,w2,w3],[w8,w0,w6,w38,w1,w2,w3],[w51,w4,w26,w5,w1,w2,w3],[w51,w4,w13,w5,w1,w2,w3],[w51,w4,w5,w43,w1,w2,w3],[w229,w4,w0,w5,w1,w2,w3],[w230,w4,w0,w5,w1,w2,w3],[w91,w7,w4,w0,w25,w1,w2,w3],[w91,w7,w4,w0,w1,w2,w54,w3],[w91,w7,w4,w0,w1,w2,w3],[w91,w4,w0,w5,w1,w2,w3],[w162,w4,w0,w26,w5,w1,w2,w3],[w162,w4,w0,w5,w1,w2,w3],[w103,w4,w0,w48,w5,w1,w2,w3],[w103,w4,w0,w5,w1,w2,w3],[w75,w4,w0,w13,w5,w1,w2,w3],[w75,w4,w0,w5,w1,w2,w3],[w32,w10,w4,w0,w6,w1,w2,w3],[w163,w4,w0,w5,w1,w2,w3],[w232,w30,w4,w0,w6,w1,w2,w3],[w233,w4,w0,w5,w1,w2,w3],[w164,w4,w0,w5,w1,w2,w3],[w164,w4,w0,w6,w1,w2,w3],[w165,w4,w0,w5,w1,w2,w3],[w30,w11,w4,w0,w5,w1,w3],[w30,w11,w4,w0,w6,w1,w3],[w30,w7,w4,w0,w1,w2,w3],[w30,w24,w4,w0,w6,w1,w2,w3],[w30,w10,w4,w0,w6,w1,w2,w3],[w30,w4,w0,w5,w1,w17,w3],[w30,w4,w0,w6,w38,w1,w2,w3],[w30,w4,w0,w6,w1,w17,w3],[w66,w4,w0,w15,w6,w1,w2,w3],[w11,w45,w4,w0,w6,w2,w3],[w11,w19,w7,w4,w0,w1,w2,w3],[w11,w40,w7,w4,w0,w1,w2,w3],[w11,w40,w0,w5,w1,w9,w3],[w11,w7,w46,w4,w0,w1,w2,w3],[w11,w7,w24,w4,w0,w1,w2,w3],[w11,w7,w4,w0,w97,w1,w2,w3],[w11,w7,w4,w0,w1,w54,w3],[w11,w7,w4,w6,w1,w2,w3],[w11,w7,w0,w5,w1,w9,w3],[w11,w7,w0,w1,w9,w3],[w11,w69,w0,w5,w1,w9,w3],[w11,w23,w4,w0,w6,w1,w2,w3],[w11,w41,w4,w0,w6,w1,w2,w3],[w11,w24,w4,w0,w6,w1,w2,w3],[w11,w4,w0,w111,w5,w1,w2,w3],[w11,w4,w0,w76,w5,w1,w2,w3],[w11,w4,w0,w48,w5,w1,w2,w3],[w11,w4,w0,w36,w6,w1,w2,w3],[w11,w4,w0,w5,w42,w1,w2],[w11,w4,w0,w5,w12,w2,w3],[w11,w4,w0,w5,w77,w1,w2,w3],[w11,w4,w0,w5,w15,w1,w2],[w11,w4,w0,w5,w1,w149,w3],[w11,w4,w0,w5,w1,w78,w3],[w11,w4,w0,w5,w1,w150,w3],[w11,w4,w0,w5,w1,w54,w3],[w11,w4,w0,w5,w1,w79,w3],[w11,w4,w0,w5,w1,w122,w3],[w11,w4,w0,w5,w1,w64,w3],[w11,w4,w0,w12,w6,w1,w2,w3],[w11,w4,w0,w12,w6,w2,w3],[w11,w4,w0,w15,w6,w1,w2],[w11,w0,w36,w5,w1,w9,w3],[w11,w0,w5,w6,w1,w9,w3],[w11,w0,w6,w1,w9,w3],[w33,w19,w4,w0,w5,w1,w3],[w33,w40,w4,w0,w5,w1,w3],[w33,w21,w4,w0,w5,w1,w3],[w33,w7,w4,w0,w5,w1,w3],[w33,w7,w4,w0,w1,w3],[w33,w23,w4,w0,w5,w1,w3],[w33,w24,w4,w0,w5,w1,w3],[w33,w4,w0,w36,w5,w1,w3],[w33,w4,w0,w5,w6,w1,w3],[w33,w4,w0,w6,w1,w3],[w237,w4,w0,w5,w1,w2,w3],[w22,w105,w4,w0,w5,w2,w3],[w22,w57,w4,w0,w5,w2,w3],[w22,w72,w4,w0,w5,w1,w2,w3],[w22,w4,w0,w5,w117,w1,w2,w3],[w22,w4,w0,w5,w2,w64,w3],[w22,w0,w36,w5,w2,w9,w3],[w167,w4,w0,w96,w5,w2,w3],[w239,w4,w0,w5,w1,w2,w3],[w104,w4,w0,w48,w5,w2,w3],[w67,w10,w4,w0,w13,w5,w2,w3],[w67,w10,w4,w0,w5,w2,w3],[w67,w4,w0,w13,w5,w2,w3],[w168,w4,w0,w5,w43,w2,w3],[w45,w10,w4,w0,w5,w2,w3],[w45,w10,w4,w0,w6,w2,w3],[w45,w0,w5,w2,w9,w3],[w45,w0,w6,w2,w9,w3],[w133,w19,w4,w0,w5,w2,w3],[w133,w23,w4,w0,w5,w2,w3],[w242,w4,w0,w5,w1,w2,w3],[w243,w4,w0,w6,w1,w2,w3],[w134,w4,w0,w12,w6,w2,w3],[w134,w4,w0,w6,w1,w2,w3],[w169,w7,w4,w0,w25,w1,w2,w3],[w244,w70,w4,w0,w5,w1,w2],[w245,w4,w0,w5,w1,w2,w3],[w80,w4,w0,w12,w6,w2,w3],[w80,w4,w0,w6,w1,w2,w3],[w19,w7,w4,w0,w1,w2,w3,w28],[w19,w4,w0,w5,w1,w2,w44],[w19,w4,w0,w5,w1,w2,w155],[w170,w4,w0,w6,w1,w2,w3],[w105,w4,w0,w5,w1,w2,w3,w18],[w105,w4,w0,w6,w1,w2,w3],[w62,w4,w13,w5,w1,w2,w3],[w40,w7,w0,w1,w2,w9,w3],[w247,w4,w0,w5,w1,w2,w3],[w248,w4,w0,w5,w1,w2,w44],[w249,w4,w0,w5,w1,w2,w3],[w16,w92,w0,w5,w1,w2,w3],[w16,w7,w10,w4,w0,w1,w2,w3],[w16,w7,w0,w1,w2,w9,w3],[w16,w70,w4,w0,w5,w1,w2],[w16,w4,w0,w5,w1,w2,w44],[w16,w4,w0,w5,w1,w2,w154],[w16,w4,w0,w5,w1,w60,w3],[w250,w4,w0,w5,w1,w2,w3],[w251,w4,w0,w5,w1,w2,w3],[w252,w4,w0,w5,w1,w2,w3],[w57,w14,w4,w0,w5,w1,w2],[w57,w4,w0,w112,w5,w1,w2,w3],[w57,w4,w0,w5,w1,w2,w18],[w57,w4,w0,w6,w1,w2,w3],[w57,w0,w5,w1,w2,w9,w3],[w253,w4,w0,w5,w1,w2,w3],[w254,w4,w0,w5,w1,w2,w3],[w255,w4,w0,w5,w1,w2,w3],[w172,w7,w4,w0,w25,w1,w2,w3],[w172,w7,w4,w0,w1,w2,w3],[w256,w7,w4,w0,w1,w2,w3],[w106,w7,w4,w0,w1,w2,w3],[w106,w4,w0,w6,w1,w2,w3],[w21,w7,w46,w0,w1,w2,w3],[w21,w7,w4,w0,w25,w1,w2,w3],[w21,w7,w4,w6,w1,w2,w3],[w21,w7,w4,w1,w2,w3,w18],[w21,w94,w4,w5,w1,w2,w3],[w21,w41,w0,w6,w1,w2,w3],[w21,w4,w0,w12,w6,w2,w3],[w21,w4,w0,w15,w6,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 209) (nx := stop_x_6) (decHints stop_P 7784 [0x4b1129282a21b2a2,0xa1e015f422f2f622,0x822922620e920029,0x2960022caf620c22,0x4b95c9177199551e,0xd8b99eafcb0e9889,0x5b9bbbb1e9cb5b9b,0x282c0e292bbcb0e9,0x622929600220bf62,0x1b1b0e00c0e0996,0x5b40f006b0e0700b,0xf1b0ab30abab6b6b,0x29272eb31f27060d,0x22e0f29226292020,0xe92969bb99229688,0x1c06b6b06b6baa61,0x20f661c0ea1d5b5b,0x770300399aa2b2b,0xabab7bab81181881,0xfd51f7b7bf0f7b7b,0xe30e05e30330fb0d,0x404040404404401,0x96961e490b90b404,0xb04401e41e0b1e4,0x4404401e0b0e05e,0x41e0b40404040404,0x1e41e0b1e41e61e,0x3003761f441b4cf4,0xab3b113b08800770,0x7bfd2c7b7babab7b,0x1c06b6b06b6baafc,0x20f661c0ea1d5b5b,0xaa6b1c6b6ba6b6ba,0x880a1ca6b996b1c,0xa20f221caa4b114b,0x9a1c6baa1c6ba90e,0xb95c95b0e9096b09,0xea2b2bf3f969b2f6,0xc95b0e9096b03e91,0x96b75f96922f6b95,0xc6b02e96b6b96b3e,0x10e901b1b01e96b2,0x6b531df2296b94b1,0x5b0e96b6b996b0e9,0xb06b6b0a1c43fa6b,0xdf661c5b6b5b6b6,0xe6b5b6b6b1c6b57,0x991d8b1e6b1d8b99,0x95b6b96b2e9096b0,0xb6b0e96b9470df96,0xc8b6b6b1e96b6b96,0x81fa1c3caa368f35,0xa1c8cfa6698d32b,0x2f61c1d5b5b1c066,0x6b1c6b661c6b66b9,0x9966996b0e653f6,0xc95b2e9409988f69,0x996b99696904f695,0xaf3664e969969dd6,0x98d32b1b881b1b34,0x770661b1c1f0df1b,0xc6b66b61c4b114b0,0x653f66b1c6b66991,0x8900974bf790993e,0xb996969694b11998,0x664e969699dd6996,0x6b99889774408080,0x496b4499007b07b9,0x6b96b9696b96b2e9,0x9988977440808069,0x6b0e49006b06b96b,0xb6b9696b96b2e949,0xb407b92b7b961e96,0xb96b96b996b99496,0xc97b47bcb46b9696,0x667bcb7b8b7b0e43,0x48b4e1f3c43c94cb,0x69cb98b93c64648b,0xb96b6b98b665c90e,0x96b996b99496b406,0x61fcb46b9696b96b,0xb66cbcb8b8b5c1e4,0x648b48b43ce1f3cc,0x69cb93c8b93c3c64,0xb9b0e0b8b665c90e,0xbdb93c9db0bdb0b0,0xb0bdb9b0b8b8b0b8,0x89177199195b1fb0,0xb9160df9bb95b998,0x3e95b95b995b95b5,0x95b5b95b95b95b5b,0x1e95b98b99b9db1e,0x9bdb9bfb9fb90e9b,0xdb9bdbdb9db99bdb,0xb95bdb9bdb9bdb9b,0x5b8b5b1edb8b8b98,0xdb9fb9fb9db9db8b,0xe95b98b95b98b91e,0x5b160df9cb90e5b1,0x8b5b8b5b3c8b8b1e,0x8b5b3c0e8b5b8b5b,0xb90e8b5b8b5b8b5b,0x6b1e8b9cb9cb93c8,0xa2e02b2b41ba41b4,0xa6b0ea4a5ba1c06b,0x6b1c6b1c9aa6a1c4,0xc4aa08b8b05b5baa,0x663c448b8b83f8b3,0xc81c6b89b9b9912f,0x1c6b1ca435f1c001,0x5b5b3c066066aa6b,0x9aa446693f63c41d,0xcc3f0aa2b32b3559,0x7b7b40b559a55a00,0xcfbfb0b5d02faa4,0x46b1ba6b1b0b0baa,0xc004b4b7741ba41b,0xba1c06ba09a006b1,0xba6a1c4a6b0ea4a5,0x116b416b1146b1c6,0x1d5b991ca5ba006b,0xb5b6b5b40e06b6b0,0xb6b005b661c446b6,0xa3ab3f3232b1d5b6,0x2461c6b981fa1c3c,0xb226005b6b004262,0x1c0660991ca73fa6,0x46692f61c41d5b5b,0xc01c6b1c6b1c6600,0x9441baa1b458fa01,0xa6b229004b119988,0xaa04a9a9a9a9001e,0xb1c6b1c1e9a9a940,0xa5b5b8b5caa8b1d6,0x4aa0e8b08b05ba5b,0x61d448b8ba3f8b1d,0x6b1c8b1d8b8b48f6,0x6a6a0e65daa6b1c,0x2f41d5b5b1d0e606,0xb96b9aa446645f67,0x5b8b001e6b496b46,0x8b48b41e61e48b5b,0xb5b82f8b3c6462e4,0xe1f43c1e48b8b5b8,0xc65b6b1c6b1c1e64,0x601d8b1da43fa65,0xba5b1e65b46642e6,0x690ea6b96b2e9a96,0xa3d45ca8ba0e46b9,0x93c8b93c3c5da6a4,0xb4969cb43ccb93c4,0xba64648b665c48b8,0x60e01e6b0440a6b6,0x1e48ba5ba01e401e,0x4040404040406a6a,0x40a0b0ba1e41e62e,0xe401e0b0e01e0b04,0x6a6a1e40ba0ba01,0xe0b2e40404040404,0x5e0b04401e0b1e41,0x1e41e0b1e60441e0,0xb40404040440440,0xcd3f0a2e35e41e,0x347b7b41e0b2b550,0x303301e3aa5da2f3,0xa9a01e401e30e01e,0x404040409a9a1e49,0x8491e41e0b2e4040,0xe096b0e02b2b4898,0x99b2f6b945c95b90,0x98842e9aaa2f9694,0x6b06b90098897748,0x2f6b945c95b90e09,0x43e96b55f9694992,0x96b0e0911941911,0x944995b6b94001e9,0x6b6b1e90096b5b96,0xb990042922495c5b,0x9932f69092290096,0x4f6945c95b2e940,0x37372664e9600499,0xb1b0990f0303992b,0x2b37327a09091b96,0x7b49b0b0aa0303aa,0x30df95508000e855,0x7b095c9fb2e9692,0x1995535f91e57b09,0x5b998894b95c9177,0x5c98b99d933f9bb9,0xcb98b99d9d3e95c9,0x6b96b1e95b91d9d9,0x302e39910f090929,0x7b6b93c96b336b0e,0xe0b446b2b2b6b07b,0x2e30c550c47ba01,0xb5da6b6ba33a0e3,0xb2b6b960df7b7b0b,0xbf1f1e0b2b6b0446,0xc550c47b7b00bdb0,0x36330b602e360e30,0x1e60b0b6988f961e,0xbdb0b28f1e0ba99a,0x3e3662b042b46600,0x2b0e0aa3ca6b3300,0xc47ba4a0ba0b44a,0x95b0b2b32b399a55,0xe8b0b0b8b93c98b9,0x40b448b995b06d0,0xb0b0c550c47b7b4a,0x1e69060aa2b32b30,0x40b9b9b0b4465560,0x6a60ea446665f60c,0x9699690f2b32b399,0x4655601e65c6693c,0x4646640b9b9b0b4,0xa6b6ba33003e366a,0xb2b6b960df0b0b5d,0xb0b62f1e0b0e0446,0x30c550c47b7b40bd,0x61e30030b63e3030,0x99a1e60b0b6932f9,0x640bdb0b38f1e0ba,0xa6b96b9660042b46,0xb5b8b8baa8b08b0a,0x2f665c48b8b4995,0x403c8bdb9b8b9b3c,0x6b9b9b6ba6b6ba04,0x40404404401e60e0,0xe4dba9ba40404040,0x301e41e61e46a6a1,0x404401e30e05e303,0xa9a4040404040404,0x41e0b1e49a9a1e49,0xaa6060aa6b96b91e,0x994664cb5b5b5c66,0xb2b32b355cb6cbcb,0xc0cb012fcb99fb0,0x40b55a0e95950cfb,0x30cfb0b0b9947b7b,0x52b5a0cb0acba2e,0x9334a7b40ba0b0ea,0xc0e0b90b2e90b90b,0xf3c93c98b0b90b9e,0x6d8bcb2e8b1e0b82,0xcb9cb98b90e0b90b,0xcb8bcb8b5e0b9cb9,0x5da8b8b0ea2b32b3,0xa48b4a0b8b0b0baa,0xb7b4908b42e0b05b,0xc2b32b30c550c47,0x5464566a06066996,0x640b9b9b0b966906,0x2b32b3601f669946,0x6451e6aa5da660ea,0xcb9b0b0bcb660654,0x63f6cb64460bdb9b,0x5df3f3e3a390464,0x2b52b0ca1f0c078f,0x30e7b47b43e0baa5,0x401e30e05e303303,0x4040404040404404,0x1e496961e490b90b,0xfcb3e3cb31e41e0b,0x52b50ccb0c0cb020,0xb7ba47b41e0b992b,0xb96b2b5e3000fe37,0x6b0b6b1e0b8b8b98,0xb8b6b8b6bdb7b7b,0x9fb90c97b9db90b9,0xdb0e0bdb0b0b3e2b,0xcaa4e30de37bdb7b,0xbcb6b1ea1e0b0ea3,0xe0b5ea1e2b1ea0c6,0x90b2e90b90b91ea1,0xb90b92b0b900b90b,0x1e0b83f3c93c98b0,0x6c8bfb8bcb7b7b8b,0xb9cb97b9db90b90b,0xf97bfb7bcb5e0b9f,0x7b95c9fb2e96901,0xf3c93c961e52b7b9,0xe5cb67b65c6fb693,0x7b7bcb7e59fb93c1,0xe05e30e03005e5fb,0x90b90b00fe02e32,0xe01e0b1e09690c1e,0x2b5e30e06e300e34,0x4040404040440440,0x496961e490b90b40,0x4e30de31e41e0b1e,0xb6b1e0b5da9b2f9a,0x9a0c6ba1f6b3d7b7,0xc5e0b9a9a1e2b9a,0x96b4e30de37b3d7b,0xb0b9b1e0b5b5b95b,0xb90b5b6b5b6b1e9,0xe2b9fb90c99b99b9,0x31e9b0e0b9b0b0b3,0xf81f904f966e30be,0xb1e5fc67b61e0b92,0xb1e597b9fc90b90,0xb04401e52b2e51e,0x4401e0b1e41e05e,0xb40404040404044,0x41e0b1e41e61e41e,0x7b6b7b6b7b04401e,0x1e50e40e06b7b6b,0x5404040404044044,0xe51e48b5b5b8b440,0xe303301e41e51e41,0x404404401e30e05,0x490b90b404040404,0x1e41e0b1e496961e,0x90e06b99b2e90440,0x404040440440696,0x49db9b93cdb40404,0x41e61e4969643c1e,0x1e30e05e303301e,0x404040404044044,0xe496961e490b90b4,0xb96b96b91e41e0b1,0x8b8b08b05b5b5c98,0xb8b4995b5b1e8b3c,0x5b8b5b97cf665c48,0xb8b5c1e8b3c8b98b,0x5c95c98b933f98bc,0x33f9cb9ec9d9d1e9,0x3c82f3c5c8be3f8b,0xd1e8bb1f8bcb2e8b,0x8b25fcbcb5c8b5cb,0x8b9cb9cb93ccb93c,0x90b2e90440cb8bcb,0x404400b90b90e00b,0xb0b4040404040404,0xe496961e498b0b90,0xf6b96b91e41e0b1,0x5c1e6cb660609961,0xcbcb994664cb5b5b,0x2e90440669669cb6,0x44069690e06b96b,0x8b40404040404044,0xe61e496961e495b9,0x5c665b6b96b91e41,0x8b5c95c95c0e6060,0x5b1e65b4664665c6,0x272bb0e2882cb292,0x1e20044226613f1e,0xb0e0441df90fc2e0,0x7b0026bf20e0700,0x226b2600445bc2f6,0x1e272cb21b1b1e2a,0x44bbcb1e266a7f,0xa887b00330300322,0xab22ab773b113b00,0x37b6b1e7a6b7ba,0x3b007b887b008803,0x7b7bab22ab773b00,0xf63d467b8b778b8b,0x1c0e63d270f6614,0x14f4b114b08801c0,0x88030032e6fd63d6,0x3b113b00ab88ab00,0x82abab1e6abab6ab,0x76674cf721df2284,0x68860088030037,0x7b0e06ab773b113b,0xf1b041e61e71e6ab,0x377a8fb8f6bf50d,0xb7b0e07b1b033030,0xbab22ab773b113b1,0xb6b6b6c776b6b7b7,0x8f18f666b0430037,0x3366b77c8f85f7d,0x13b1b881b0330306,0x62b7b0e062b773b1,0xe71e618f67b7b6b6,0xf291bcb1b666b661,0x7703003595f847c4,0xb7bab1b111b51150,0xf8b1d2fcb7b7baba,0xb1b030035c4b8b3c,0x3b1b7b0e07b1b01,0xb7b7bab22ab773b0,0x1b030037b8b771e8,0x113b5ab0e0ab501b,0xabab1e6abab6ab3b,0x114b6601b1b09009,0x660ecb1e6cb6cb4b,0x60e06501b1b03003,0xb0e06ab773b113b5,0xb776663f67b66ab7,0x6222b2b80e282e67,0x8677997b2267bdb4,0x6b6b80e281e64468,0x799cb2268b8b4422,0x41e61ecb64468867,0x4cb06b006b440e04,0x226884b114b0441b,0xb446644f50df4886,0xb964462e48be1f46,0x99d1fcb994b195b5,0x994e8f84a5f47f20,0x880114404706b6,0xb74764884471e474,0x85c231df24bbbbb4,0x88011440470770df,0x8477474474747400,0xb18b4b8b4b746748,0x77195b5b918b8b14,0xbcb1e8bbbcb88cb1,0xb0e8bb5f8b80f8b8,0xbbb8bbbcbcb0e8bc,0x2f688d48d8aa88b8,0x57b24fc5f2409f8d,0xcbf5f4dbdb0b957b,0xf2b2bcbfbcbdbdb4,0xf0ccb0e5fb0c870d,0xddbfbdbcb24fcb49,0xd01c6aa1cfb6dfb6,0x80f4b165b64b8d48,0x71f64b6b80f80f24,0xbf8f24acf19f14b6,0x21b221b771b661bb,0xb226b6b66446fd44,0x91bfd61b2623d8b8,0x4226114b688cb900,0xcb6642f68d6fd224,0x624246bb6cbcb6cb,0x446cb4468d1e6565,0x8d2b2b8d6ddbdb6d,0x8d66442fcb646556,0xd6b6b8d24f8b8b8d,0x646642e60e8d1e68,0x642f60e41e653f2e,0xd6b6b8d19f8b8b8d,0x53f6466464641e68,0x8b6b6b53f80f6464,0xb5652e653f2e653f,0x8bcb8b6d6db440b0,0xe65568b2b2b6d44,0xc61b66d8b6d64db4,0x992c69dd4d5f1b2,0xf4b195b69dd439f,0xd575ab6bdd80f248,0x5f575ab717b42cb8,0x575ab077b42bbcbf,0xf61b7b4db0d2fddd,0xc99db4e5f34f1b51,0xab3b3b40e8488ab4,0xfcb0c0c49ffb0ceb,0xebeb4abab4bbbbc5,0x3b7887177195b5b9,0x6d8b8bbbbb3b0dcb,0xbbbbb1f0ecb44fcb,0xbb8bbb8bcb0d8bcb,0x7b4cb2fd06f575ab,0x240e84ab88ab7799,0x42ab221e616f60c2,0x322388336bb4abab,0x47b52b52b7b2b2b3,0x27b27bdb7b228dcb,0x82283b3b887b4c99,0x2209fcb2b2bdb7b2,0x3223773327b27b45,0x664452b57b2b1e43,0x61b772627bdb7b22,0x2b2b4421b221b1b6,0x627bdb7b66462266,0x332237b7c1b1b332,0xd5f47b52b57b0e2b,0x3327b27bdb7b22fd,0x233b7b7b3b997bfb,0x47b52b57b0e2b332,0x452b226b6b80f80f,0x77aa27b27b0c0c2b,0xb21b221b3b3b1b1b,0xfb0dfde5f2b2bdb7,0x41f64b27b27b4522,0x8b4bcf26f4b114b6,0x4b177195b5b9bbbb,0xbbbcb88cb4bc1fcb,0xbcb59fcb6cf8b8bb,0x9f8b8bbbbbcbb1fc,0x799bb8bbb8b2ecb2,0x60df22688640e847,0xcb41e2cb0e669f63,0xb57b6bbcb6cbcb46,0xdb0b0b5f0f6d7b5f,0x6d8d34f6d406f4db,0x2b2b6dfbcbdbdbfb,0xcbdbdbfb0c550c8d,0x695652e6fb6dfb6d,0x44cb642fcb6460e4,0xb6b6bddcb8b8b34f,0xbcbdb44f6dcb1e6c,0x6cbcb2b2bddcbfbd,0x66460edd6556516f,0x2f660e41e6dd6e64,0x26f6464646464644,0x6bddcbb5f8b8b59f,0xbdddd1e669f6cb6b,0xb1e6dd2e6dd8b6b6,0xb2772771e7b57b57,0xb227b2d7beb7b6b7,0x7b57b4c4c77b7b7c,0xb6b6b7b8bebfbfb5,0x2ebeb77ebeb27727,0xeb7bbbbdcfeb4c0e,0x7272242665657eb7,0xb6b2272e26b76b2e,0x7427667665657227,0x2bb7eb70e277b76b,0x2254f72274c6b71e,0x3e676671e2bb78b7,0x9f76b742e21e61e2,0xb5e2bb78b7254f27,0xb57b57de26b8b6bb,0x7eb0e727727b71e7,0xb57b2e77b6c2272d,0x77b4c727725e7b57,0xfeb7b0e27b7b6b7b,0x6bbbbb7b7beb7b80,0xb57b57fbfbebeb6b,0xb5e727277b6b78be,0x6676677eb7eb227e,0x77b74c6b74257567,0xb7227254f71e26b7,0xb7736fbb71e2bb78,0x23e62e246f277ebe,0xf1e242e22e67761e,0xe26b8b6bbb6b77cc,0xb8b789fbb5e254f3,0x77030035e299f27b,0xb38831b001b43340,0x9bafba8b7baab22a,0x3b9b9b3b3b0b9b0b,0xe7ac0b0b7c11773b,0xbeb5b5b9b0b0b9b1,0x1770b0b1eeb3b3be,0xbbbfbfb3b3bfbfb1,0xb11b2cab02d01e7b,0xb3b3b13ba0cb0a83,0xbdbdb64fdb7c3ed,0xb3b3b113e78b8b0b,0xc9bac9b0b0b0efbd,0xc9b9b1e5b1e9bec2,0xfb9b9bdbdb64fdba,0x4b9b9bfbdb0b0bfb,0xb8b9b7756f78b3b7,0xe1778b7460df3e78,0xb77eb7cb18b71770,0xe0440440300374c8,0x8801b11db11b7440,0x771e46b4bab22ab0,0x5b3b70b0b7446644,0x2f5b75b1710b70b7,0xe1775b7460df3e76,0xeb766f7a8f7db770,0x76f9b0b0b170b0b7,0x9b0b0b9b0b0b19b1,0x70b4c717710b0b9b,0x9b0b9b0bdb0bfb0b,0x5b5b0b0b9b0b0b9b,0x3b70b0b75b5bebfb,0x171eb70b0e70b75b,0xb0e786f1e738f5b7,0x19b7c8f7db2e75b5,0xb74b7bbbb660df71,0x7cbcb9b77ecfbb73,0x77bbbb0e7460df1e,0xb7cb7db7bb177171,0x99b99b9919b1711b,0x9db9fb9788717719,0x5b0e99b999b9b99b,0xe95b5b9915b1ebfb,0x998891197fcf7910,0x5b995b95b98b9a9f,0x160df0e95b995b99,0x1edb3e5b06fe9bbb,0x1e9b1edb1e5b1e9b,0xdb9bdb9b2cfb2cfb,0x5bec3e5b3e9bfb2e,0x1e5b1e8b9e5becde,0x8b5b8b5b2ccb2ccb,0x79b19b13e5bb5f2e,0xc54ccb59b9b17717,0xbcb9b79b9b7cb224,0x717719b7719b15b5,0xe79b91f227577c57,0x407703003777c9b0,0x23b18811b111b411,0xb8b8b4b8bdbdb3b2,0x11920020770994b4,0x9cb99800849cb44b,0xe31df7912e91ccb9,0xb9ac918815b91197,0x994b1e9acac9bb98,0x95b94b5b5bac99ac,0xa790995cb9f33f5c,0x4889009810010097,0x4b3e95bac22949ac,0xc995b5b94b5b995b,0x5cf4bbb025c5b5b5,0xab00b000b2ab7282,0xe1ab3b220022b4f2,0xe2ab4ab643b3bab0,0x8122177300322660,0xfcab7477b4887117,0xb177195b5b91e70c,0x1fb21df8b1881bbb,0xbbb25fc9f4b4b8bc,0xb4bbbbb2d2d4b4bb,0x900908f08fbb4bb,0x888c11bb81221077,0xdf4b4b441f331df4,0x8c1ebb4b4b7cf9e0,0x8bb4bbb4bbb08fbb,0xb45b117b4e07ba22,0xb1e07bab22ab47b7,0xb117b4e07b00c007,0x7bcb227b47b7b45,0xb1b7b6b0e07b7b1e,0x9a4a119200207701,0x91b1ba99aa980084,0xb7b7c9b3ba3a3239,0x8100100a7a7a01b1,0x9a977a22949a4800,0x995b5b1b1ba99aa,0x2200770d0f7070e,0xa5b26771b1b9090,0xa48b8b4aa05b5b,0x2ea9b5baf6f66aca,0xb03003aa24f8ba8b,0x741b001b211203b3,0xab77fbfb811847b,0x22002213f2ab07b0,0x821dfbbab0e1abab,0x2ab1e2662ab4ab64,0x1b2112077030030e,0xfb811843b3b41b11,0x3003ebeb0e4bbbfb,0x193b220022e9f290,0x2962949643b3b90e,0xd9f1c01b0080e292,0xac5b5bac0660a61b,0x1ea5561ea00a4664,0xb21b0e022aa66a6,0x20022b4f2ab00b00,0xab643bab0e1ab3b2,0x7b00ab22660e21b4,0x11ab2202213f2ab0,0x5521b0e0224554bb,0xabbb7bab0e21b1e2,0xb0e11b55ab11ab55,0xb1bab1b66bbbb551,0x5bf20d00b000b55a,0xb4b0e1bb3b220022,0x4b226624b46643b3,0x1e20022030030e2,0xe02286783b113b0,0x30032e26c226626c,0x97b4800832230770,0xeb99fb9bb1b331b4,0x203003eb9ebbbbb9,0x46648118001e2002,0x2eb0e266eb2d2002,0xab701b0e01b22662,0xb773b1b1b7744110,0xb3b707ab1e70cfc3,0xfb723f4411001b7e,0x73b1b1b77bb4e7fb,0x1077090090e73b3b,0xb451f1bf48118122,0xbbb1b1b02f74f1b1,0x4b4bbb08fbb8c77b,0xb550ba55a0fc8bf0,0xa4f0f7b0c7b440c0,0xcfbfb7da74f0ea00,0x3aa0c0ca0e0b1eaf,0x1718712210770300,0xbfb1b001b47b7481,0x1221077030033e7f,0x1b221b4ab7b48118,0x30030eeb0ebbfbfb,0xb3b70e173b022077,0xe70c2cab7477b43,0x770a1c0220a1c0ab,0x41c101df44b114b0,0xa1c1ca90ea1b001b,0xb001b0770a4b0110,0xeaac221c41cac41,0x81ba1c1caa4b5ba9,0x47644b11707021b8,0x207605b1e0770e0,0x71b881bd0f070226,0x90071e047644b11,0x1b3e01b2621e709,0x70070e0770070e,0x707080770076ba11,0x8001b1e080e01b70,0xe0207070401010e0,0x41e179011e070071,0x20e0270010070224,0xe026010727272e0,0xe0226b24241e1211,0x700777b884408080,0x80e0794497b96b47,0x111e0700770082e0,0xb75b717110e7096b,0xb75b75b75b778874,0x17195b7795b11715,0x270701b1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w21,w4,w26,w5,w1,w2,w3],[w92,w0,w5,w1,w2,w31,w3],[w173,w4,w0,w15,w6,w1,w2,w3],[w7,w174,w4,w0,w1,w2,w3],[w7,w81,w4,w0,w1,w2,w3],[w7,w14,w46,w4,w0,w1,w2,w3],[w7,w14,w4,w0,w25,w1,w2],[w7,w14,w4,w6,w1,w2,w3],[w7,w180,w4,w0,w25,w1,w2,w3],[w7,w180,w4,w0,w1,w2,w3],[w7,w46,w10,w0,w1,w2,w3],[w7,w46,w4,w0,w1,w2,w3,w18],[w7,w46,w4,w0,w1,w2,w3,w28],[w7,w181,w4,w0,w1,w2,w3],[w7,w139,w4,w0,w1,w2,w3],[w7,w41,w4,w0,w1,w2,w3],[w7,w308,w4,w0,w1,w2,w3],[w7,w187,w4,w0,w1,w2,w3],[w7,w10,w4,w49,w0,w1,w2,w3],[w7,w10,w4,w0,w25,w1,w2,w3],[w7,w10,w4,w0,w13,w1,w2,w3],[w7,w10,w4,w0,w118,w1,w2,w3],[w7,w10,w4,w0,w6,w1,w2,w3],[w7,w10,w4,w0,w1,w2,w54,w3],[w7,w10,w4,w0,w1,w2,w29,w3],[w7,w10,w4,w0,w1,w2,w31,w3],[w7,w10,w4,w6,w1,w2,w3],[w7,w59,w4,w0,w1,w2,w3],[w7,w59,w0,w1,w2,w3],[w7,w314,w4,w0,w1,w2,w3],[w7,w35,w4,w0,w5,w1,w2,w3],[w7,w35,w4,w0,w1,w2,w3],[w7,w35,w0,w5,w1,w2,w3],[w7,w35,w0,w1,w2,w3],[w7,w189,w4,w0,w1,w2,w3],[w7,w110,w4,w0,w5,w1,w2,w3],[w7,w110,w4,w0,w1,w2,w3],[w7,w4,w49,w0,w1,w2,w3],[w7,w4,w0,w25,w26,w1,w2,w3],[w7,w4,w0,w25,w1,w2,w74,w3],[w7,w4,w0,w25,w1,w2,w18],[w7,w4,w0,w26,w1,w2,w3],[w7,w4,w0,w195,w1,w2,w3],[w7,w4,w0,w13,w1,w2,w3],[w7,w4,w0,w5,w1,w2,w29,w3],[w7,w4,w0,w5,w1,w63,w3],[w7,w4,w0,w42,w1,w2,w3],[w7,w4,w0,w12,w2,w3],[w7,w4,w0,w15,w1,w2,w3],[w7,w4,w0,w120,w2,w3],[w7,w4,w0,w1,w2,w78,w3],[w7,w4,w0,w1,w2,w86,w3],[w7,w4,w0,w1,w2,w151,w3],[w7,w4,w0,w1,w2,w54,w220,w3],[w7,w4,w0,w1,w2,w29,w3],[w7,w4,w0,w1,w2,w152,w3],[w7,w4,w0,w1,w2,w74,w3],[w7,w4,w0,w1,w2,w124,w3],[w7,w4,w0,w1,w63,w3],[w7,w4,w0,w1,w121,w3],[w7,w4,w0,w1,w54,w17,w3],[w7,w4,w191,w1,w2,w3],[w7,w4,w6,w1,w2,w17,w3],[w7,w4,w6,w1,w2,w3,w18],[w7,w4,w6,w1,w2,w3,w28],[w7,w0,w97,w1,w2,w9,w3],[w7,w0,w25,w1,w2,w9,w3],[w7,w0,w6,w1,w2,w9,w3],[w7,w0,w38,w1,w2,w9,w3],[w7,w6,w1,w2,w9,w3],[w174,w4,w0,w5,w1,w2,w3],[w107,w10,w4,w0,w1,w2,w3],[w107,w0,w1,w2,w9,w3],[w260,w4,w0,w5,w1,w2,w3],[w136,w0,w1,w2,w9,w3],[w175,w10,w4,w0,w5,w1,w2,w3],[w69,w4,w26,w5,w1,w2,w3],[w262,w4,w0,w5,w1,w2,w3],[w263,w4,w0,w5,w1,w2,w3],[w264,w4,w0,w5,w1,w2,w3],[w265,w4,w0,w5,w1,w2,w3],[w266,w4,w0,w5,w1,w2,w3],[w267,w4,w0,w5,w1,w2,w3],[w268,w4,w0,w5,w1,w2,w3],[w269,w4,w0,w5,w1,w2,w3],[w270,w4,w0,w5,w1,w2,w3],[w94,w58,w4,w5,w1,w2,w3],[w94,w10,w4,w0,w5,w1,w2,w3],[w94,w4,w0,w192,w5,w1,w2,w3],[w271,w4,w0,w5,w1,w2,w3],[w14,w41,w4,w0,w6,w1,w2,w3],[w14,w4,w0,w25,w5,w1,w2],[w14,w4,w0,w5,w42,w1,w2],[w14,w4,w0,w5,w12,w2,w3],[w14,w4,w0,w5,w376,w2,w3],[w14,w4,w0,w5,w15,w1,w2],[w14,w4,w0,w5,w1,w2,w85],[w14,w4,w0,w5,w1,w2,w124],[w14,w4,w0,w12,w6,w2,w3],[w14,w4,w0,w15,w6,w1,w2],[w14,w4,w76,w5,w1,w2,w3],[w14,w4,w26,w5,w1,w2,w3],[w14,w4,w13,w5,w1,w2,w3],[w14,w4,w5,w43,w1,w2,w3],[w274,w0,w5,w1,w2,w3],[w275,w4,w0,w5,w1,w2,w3],[w70,w4,w0,w5,w1,w2,w31],[w70,w0,w5,w1,w2,w9],[w95,w137,w4,w0,w5,w1,w2,w3],[w95,w10,w4,w6,w1,w2,w3],[w95,w4,w0,w5,w118,w1,w2,w3],[w279,w35,w0,w5,w1,w2,w3],[w137,w4,w0,w5,w1,w2,w29,w3],[w71,w4,w0,w5,w1,w2,w3],[w71,w4,w0,w6,w1,w2,w3],[w280,w4,w0,w5,w1,w2,w3],[w281,w4,w0,w5,w1,w2,w3],[w282,w4,w0,w5,w1,w2,w3],[w177,w4,w0,w5,w1,w2,w3],[w109,w4,w0,w5,w1,w2,w3],[w109,w4,w0,w6,w1,w2,w3],[w285,w4,w0,w5,w1,w2,w3],[w286,w4,w0,w5,w1,w2,w3],[w287,w4,w0,w5,w1,w2,w3],[w72,w293,w4,w0,w5,w1,w2,w3],[w72,w4,w0,w142,w5,w1,w2,w3],[w72,w4,w0,w5,w1,w39,w2,w3],[w72,w4,w0,w6,w1,w2,w3],[w288,w4,w0,w5,w1,w2,w3],[w289,w4,w0,w5,w1,w2,w3],[w290,w4,w0,w5,w1,w2,w3],[w291,w4,w0,w5,w1,w2,w3],[w58,w4,w26,w5,w1,w2,w3],[w179,w4,w0,w96,w5,w1,w2,w3],[w295,w4,w0,w5,w1,w2,w3],[w296,w4,w0,w26,w5,w1,w2,w3],[w46,w4,w0,w5,w1,w2,w3,w18],[w46,w4,w0,w6,w1,w2,w3],[w297,w4,w0,w5,w1,w2,w3],[w23,w4,w0,w5,w1,w2,w44],[w23,w4,w0,w5,w1,w2,w155],[w23,w4,w0,w6,w1,w2,w3,w28],[w298,w4,w0,w5,w1,w2,w3],[w299,w4,w0,w5,w1,w2,w3],[w139,w4,w0,w5,w1,w2,w3,w18],[w300,w4,w0,w5,w1,w2,w3],[w301,w4,w0,w5,w1,w2,w3],[w183,w4,w0,w15,w6,w1,w2,w3],[w183,w4,w0,w6,w1,w2,w3],[w184,w4,w0,w5,w43,w1,w2,w3],[w41,w10,w0,w6,w1,w2,w3],[w41,w4,w0,w5,w1,w2,w3,w18],[w41,w4,w0,w6,w1,w2,w3,w18],[w41,w4,w0,w6,w1,w2,w3,w28],[w24,w4,w0,w15,w6,w1,w2,w3],[w307,w4,w0,w6,w1,w2,w3],[w186,w4,w0,w6,w1,w2,w3],[w309,w4,w0,w5,w1,w2,w44],[w10,w4,w322,w0,w1,w2,w3],[w10,w4,w49,w0,w5,w1,w2,w3],[w10,w4,w0,w96,w5,w1,w2,w3],[w10,w4,w0,w26,w5,w1,w2,w3],[w10,w4,w0,w196,w5,w1,w2,w3],[w10,w4,w0,w13,w6,w1,w2,w3],[w10,w4,w0,w115,w1,w2,w3],[w10,w4,w0,w198,w1,w2,w3],[w10,w4,w0,w27,w6,w1,w2,w3],[w10,w4,w0,w5,w15,w1,w2],[w10,w4,w0,w5,w43,w1,w2,w3],[w10,w4,w0,w5,w1,w2,w85],[w10,w4,w0,w5,w1,w2,w44],[w10,w4,w0,w5,w1,w2,w124],[w10,w4,w0,w5,w1,w2,w154],[w10,w4,w0,w145,w1,w2,w3],[w10,w4,w0,w116,w1,w2,w3],[w10,w4,w0,w370,w1,w2,w3],[w10,w4,w0,w12,w6,w2,w3],[w10,w4,w0,w15,w6,w1,w2],[w10,w4,w0,w15,w6,w1,w2,w3],[w10,w4,w0,w98,w1,w2,w3],[w10,w4,w0,w6,w1,w2,w29,w3],[w10,w4,w13,w6,w1,w2,w3],[w59,w4,w0,w6,w1,w2,w3],[w59,w0,w114,w5,w1,w2,w3],[w59,w0,w5,w372,w1,w2,w3],[w59,w0,w5,w6,w1,w2,w3],[w59,w0,w6,w1,w2,w3],[w313,w4,w0,w6,w1,w2,w3],[w188,w4,w0,w6,w1,w2,w3],[w35,w4,w0,w6,w1,w2,w3],[w35,w0,w13,w5,w1,w2,w3],[w35,w0,w5,w373,w1,w2,w3],[w35,w0,w5,w6,w1,w2,w3],[w35,w0,w6,w1,w2,w3],[w110,w4,w0,w6,w1,w2,w3],[w4,w317,w0,w5,w1,w2,w3],[w4,w318,w0,w5,w1,w2,w3],[w4,w319,w0,w5,w1,w2,w3],[w4,w320,w0,w5,w1,w2,w3],[w4,w321,w0,w5,w1,w2,w3],[w4,w49,w0,w5,w1,w2,w3],[w4,w82,w26,w5,w1,w2,w3],[w4,w329,w0,w96,w5,w2,w3],[w4,w47,w26,w5,w1,w2,w3],[w4,w47,w13,w5,w1,w2,w3],[w4,w47,w5,w43,w1,w2,w3],[w4,w0,w192,w5,w1,w2,w3],[w4,w0,w83,w5,w1,w2,w3],[w4,w0,w333,w5,w1,w2,w3],[w4,w0,w334,w5,w1,w2,w3],[w4,w0,w336,w5,w1,w2,w3],[w4,w0,w111,w5,w1,w2,w3,w28],[w4,w0,w338,w5,w1,w2,w3],[w4,w0,w339,w5,w1,w2,w3],[w4,w0,w25,w26,w5,w1,w2,w3],[w4,w0,w25,w5,w1,w2,w18],[w4,w0,w25,w6,w1,w2,w3],[w4,w0,w195,w5,w1,w2,w3],[w4,w0,w112,w5,w1,w2,w3],[w4,w0,w142,w5,w1,w2,w3],[w4,w0,w196,w5,w1,w2,w3],[w4,w0,w113,w48,w5,w2,w3],[w4,w0,w143,w48,w5,w1,w2,w3],[w4,w0,w143,w5,w1,w2,w3],[w4,w0,w346,w5,w1,w2,w3],[w4,w0,w48,w5,w1,w2,w3,w28],[w4,w0,w348,w5,w1,w2,w3],[w4,w0,w349,w5,w1,w2,w3],[w4,w0,w84,w13,w5,w2,w3],[w4,w0,w350,w5,w1,w2,w3],[w4,w0,w352,w5,w1,w2,w3],[w4,w0,w13,w5,w1,w2,w29,w3],[w4,w0,w13,w6,w1,w2,w3],[w4,w0,w114,w5,w1,w2,w3],[w4,w0,w353,w5,w1,w2,w3],[w4,w0,w354,w5,w1,w2,w3],[w4,w0,w356,w5,w1,w2,w3],[w4,w0,w358,w5,w1,w2,w44],[w4,w0,w360,w5,w1,w2,w3],[w4,w0,w27,w5,w1,w2,w44],[w4,w0,w5,w364,w1,w2,w3],[w4,w0,w5,w365,w1,w2,w3],[w4,w0,w5,w366,w1,w2,w3],[w4,w0,w5,w42,w1,w2,w18],[w4,w0,w5,w42,w1,w2,w28],[w4,w0,w5,w367,w1,w2,w3],[w4,w0,w5,w368,w1,w2,w3],[w4,w0,w5,w117,w1,w39,w2,w3],[w4,w0,w5,w371,w1,w2,w3],[w4,w0,w5,w118,w1,w2,w29,w3],[w4,w0,w5,w375,w43,w2,w3],[w4,w0,w5,w12,w2,w17,w3],[w4,w0,w5,w12,w2,w3,w18],[w4,w0,w5,w12,w2,w3,w28],[w4,w0,w5,w378,w1,w2,w3],[w4,w0,w5,w15,w1,w2,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 209) (nx := stop_x_6) (decHints stop_P 7061 [0x776c0d7880800822,0x227296c9bb7007ab,0x490e404044030344,0x41913b13b93b690e,0xe2721b52f2092269,0xb0220a00a0e20ea0,0x26a200246644b114,0x1c4b4bbb4b1210e,0xbb73af72f0df01c0,0x471f1af41b111b00,0xbb1d48f3f0df4b4b,0x72728f8fbb4b4b0e,0x1b0202e270e21b0,0xe21b441127207066,0x221b200770e20082,0x7660027241e10e28,0xa067f24110e271e1,0xb0880a1c9a1ca1ca,0xc0ea41c2af44b114,0xe21b9aa1b1c1b001,0x7a22a1ca5ba001b0,0x6b001c8f0df4b4b7,0xb4b01c7a221c706b,0x2001ca221c79f6b5,0xb114b07701e8aa20,0x1b001b41c401df44,0x1e8aa1010a1c1ca,0xc41cac41b001b077,0x1c1caa4b5baac221,0xe01b0a00808a7e0a,0x21c46b6b44b114b0,0x5b01c6b2e096f2,0x1c90ea40400a6f6b,0x1b1b04b114b0770a,0x406ba6f0df221c0,0x4b114b07701e8aa4,0xa5f0df221c01b1b0,0xb67f201b91c1ca6b,0x2207091c001b0a1,0x1bbaf1b1b0e35b1d,0x22f9f881c0770909,0x321df2b6f5b1d01c,0x6b1c03d1cc6f1c1b,0x6b201c41c66220f,0x220f3d881c1b77f2,0xea1ba1b87f9a1b,0xe2f44b1199889220,0xe902209a9aa90049,0x92e4b1b4b1b6b6b1,0x6644b004b02200e2,0x21e61e4b1e201104,0xe61e4b24b21e4b1e,0xe6de23e61e4b5e21,0x2200e21ea0a05e21,0x2022046644b114b0,0x331b2c3226abba2,0x1b904c071b881b30,0x91c0071c1bdf0df,0xe046644b114b2e02,0x60202060605b05b5,0xb75b70027377af32,0x6674c4c71e257650,0x67bb75b72084f720,0x1c7bf0df7261e267,0x26767bb75b7284f2,0xe6bb5b5bbb02201e,0x2020202020e0223,0xea0a01e262e21e62,0x44b114b02200e280,0x226abba220220466,0x881b32b31b230df3,0x1c6b1c1b0af1b91b,0x604b114b02200e29,0x2266bb6b22022006,0xda87fbafa1c0ea26,0xa020267faa321df1,0x6f44b114b088073f,0x80e252f0220498fc,0x27414f672f61b207,0x7020226671e21b0e,0x2060df44110e2772,0x660701c72e28282e,0x6747114b0e277282,0xc22660e270f20024,0xb114b20206601c01,0xbd0f07703e246644,0x5b2e0222e081b81,0x714b4b7200770706,0xb32b261e04674711,0x1be2f081ffc1b7b1,0xb0e2932b2b3081b8,0x1c1e256650bebeb0,0x2f2f91e2666b1c6b,0x288261e21e61ebb2,0xf6f01c01c4b4b121,0xb03afcb70bb1d12f,0x6f41b111bbbbb70b,0xc5fbb4b4b884d2fd,0xb74b74e1814b74b7,0x8b1e4b1e14b74b74,0x5b1d5b82f1da4f5b,0xe194f6e14b115bbb,0x28b1f8bbb8b5e4b0,0x1c5cf0e20220202,0x1bcb202b6f6601c,0x6644b114b2e2bb22,0x714b14b74b762284,0xb1e11e267674b74b,0x11e69e11e23e61e4,0xb14144b4b881e23e,0x1c01c83f8b1d8b8,0xb11b4b4b70708b8b,0x22001df09f8b8811,0x6552424670f88d2f,0x7001c01c93f635f6,0x221b668814b14b70,0xd0e6462464263d1b,0xd70620f01c01c663,0x14b14b667060e6f3,0x8474463d661b21b2,0xf0df6b0f50df8b4b,0xf0df1bc6f1b6e2f8,0xf66b66760df6b66f,0xb707066062060292,0x2006b1e61c614b14,0xb14144b4b8b4b026,0x1c01ca3f8b1d8b8,0xb11b4b4b70708b8b,0x601dfacf8b4b4b11,0x424670f670f71f22,0x1c01c45f658f1e62,0x614f614b14b70700,0x4524542881b221b6,0x20f01c01c663d556,0x4b667060e6fcb706,0x1c88661b21b214b1,0x61ebb2f2f21c6b6b,0x3e66bbb6bbb5e21e,0xb1e262e21e600fe2,0xe21e61e4b24b21e4,0xe21e6de23e61e4b5,0x7040477641b2e475,0xb77401b004114744,0x7671e10e28224b74,0x1e11e23e61e15e26,0x47411001e2be11e2,0x700e4228481b81e,0x2481b81e47441e17,0x2761e07224003e12,0x67a6f8280e21b272,0x94f17a202084f296,0x8221b21b0e276711,0x5f24242e14b20e12,0x221b220054f26221,0x2cbbbcb02096670f,0x260e241214b822cb,0x5b0aa5ba5ba5ba0e,0xa48b8b41ea0e5b0,0xa8b5b3f0df66aca0,0xea19f8ba8b5baca,0xc66aa6060aa6a6a6,0xea00a4664ac5b5ba,0x1e45ba5b0ea66a62,0x405b05b06a6a1e0,0x5ba4f5bec6062e04,0x404001e61e01e42e,0x5bacaa0fa6a0f006,0x4664665b1e6060ac,0xe65b5b65b5b005b,0x1ea0e065b665b65b,0x5becec2ea00a4aa4,0xaa4cb2c42cec5b,0xaa48b5b42c66cbaa,0x4a3ca5b66a0faa00,0x30aa0aa42f64615f,0x3b03230020220300,0x60ea200246643b11,0xb2e0200a1ba1b3e2,0x5b2e04ab644b11a,0xe41ea3e02ab02006,0x3e01e4de01ea1e01,0x33e062e40401e6,0x7b41b111b2112773,0xea3e0770cfcab747,0x1e4de01ea1e01e41,0x62e404060b60b3e0,0x8707f703001ba4e0,0x77bb228818118979,0x73221717725c7dab,0xe173b400477370e0,0xaab22703303b3b70,0x47730037b7a1e76b,0x803b3b70e173b411,0x7b0e78b8bab22708,0x73b4472274773003,0x6ab728823b3b70e1,0x42247730037ab776,0x708803b3b70e173b,0xe0737660e766ab22,0x3b113b088077370,0xb0e76b6bab227033,0x1b77370e0736b2d7,0x2003303b113b1b88,0xe60e7662d6b7702,0xe173b1881773003,0x8bab22701b1b03b7,0x8727730037b2e78b,0x21b1b23b113b270e,0x7730037ab7766ab7,0x1b1b03b113b2882,0x42c7660e766ab227,0x4692e40e8470e400,0x7803037621df3694,0x300374852f776299,0xb113b08480040880,0xb665e4ab22704403,0x1b01b02022072721,0x944112e2070660e2,0x3b3b0808088ebab9,0xab0bbbb0cfcabbb,0x88717975b74411ab,0x118b7bb73b7bb3b7,0xb0dbb1e170e16d7d,0x3b7880e7970c78b8,0xfcab7bb7bb73b7bb,0x7bbababbbab2e70c,0x22667208020282e2,0x1b556744110e2070,0x501b01b055671b77,0x99221155ab070775,0x50808055ab88ab55,0x7221155ab0ab0665,0x78874b7bb717975b,0x71b1fb1f118b7bb7,0x78b8b772dbb1e171,0x66722822080200e2,0x90e7441122722070,0x7d117bb118828228,0x78b8b1e12727116d,0x27227280e2020182,0xabab0e2021722662,0x7227720e01332232,0x10e7660cbb2200,0x11b1e21b722abab2,0x10e71e2662272020,0xe0302fe02abab202,0x40b5b9b9bed0b09f,0x660b660b3e41e61e,0x80040880300362e4,0x44b40043b113b084,0x4b3e46b4bab22ab0,0x442ab2ab1e644664,0x4b0e40404400b00b,0x61e04b413b13b0e4,0xfe0461e40b660b1e,0x1e01e40b5b5b0b06,0x1b91b090044e01e4,0xe90290e0d0f90909,0x90090049645b112,0x80a82620e902009,0x973307703707f09a,0xdf33739220579597,0x60df977990e73b60,0xba351b8459b60dfb,0x9301b1b03003a91,0x47b943b113b390e,0xcf9f99d60df99022,0x92002917f95f995,0x9114b9901b1b91b0,0x60df9902204d1f94,0xf0e95af5c99f9f9d,0x3b3b03003927fe8,0x47b7b430031b881b,0x5b5b0b9b0b0b0110,0x3883077030030b0b,0x22031b1b33b113b,0x330b009b33d997b,0x3b331131b881b077,0xb0b9b0b0b011033b,0x77030037beb5b5,0x30ab7b03b113b088,0x35f0df2c0e32c3,0xe1ab3b022007703,0x2c334ab7b43b3b0b,0x770800896f2c0e3,0xc4b2c0e12c4b0220,0x5f2c9942c631df48,0xb030032e2c96f995,0x7b743003011003b3,0xb770b9b0e722ab4,0xb3b0880077030037,0x334ab7b43b0b0e0a,0x7703003ac2c0e32c,0xb33b3b3311301100,0xb7c4b5b0b9bab22a,0xba307ab1b2cab077,0x800891fab23f11a,0xbf44b114b0220077,0xb99a2f2c1b1b42c2,0x7030070371e2c1b1,0x7b743b113b022007,0x377a1f2c7730034,0xb431130110077030,0xb9b0b0b322347b7,0x220077030034b5b,0x32233ab7b33b113b,0x37b0c70f2c7b7b,0x113b084800408803,0x693e4922ab04403b,0xe26bb0e28822c272,0x9a371b403e296000,0x440440300356f0b,0xab08803b113b440e,0x7728082a63e4ab22,0xb5b0b03a32301c93,0x1197e080a001b7b6,0xe091e0a22949a4a,0x3003991b0099009,0x43b113b001e20022,0x7b3e2960e2002496,0xb47b7b45b117b4e0,0xc007b007b00ab22a,0x7b45b117b4e07b00,0xb007b006c227b47b,0x2c221b7b6b0e07b7,0x347b7b43b113bce0,0xb113bee06b0e0322,0xb0e0ab22ab37b733,0xc323077b6b06c007,0x37ce07b7c9b3ba32,0x22ab47b7b43119b1,0x3770b0e00b2e0ab,0xb431130110077030,0x9b0b0b3b333b47b7,0x27f02141df4b5b0b,0x90e1b900e9cb2c,0x949a31df44b110e9,0xb221b0e91c910f2c,0xe28ecf0b9a37701,0x99229957f95b1e08,0x903f90e899737f7,0xc323076b6b2e91c0,0x77b6b5b0ba6f0372,0x5b5ca6f0972c2290,0x95b9092c229ccf6b,0x940040770994b15b,0xb99cb22908804b11,0x407701b1b0e96b96,0x9a2290880a119400,0xf0ab002991b1b9aa,0xdfab860dfab1e06b,0xe04ab645b11ab170,0x2ab020e0200607b2,0xb114b1e01baa1b02,0x605b0e0a0e046644,0x1ca1b260e0a0200,0xb4c211df37347903,0x80303729b0b0a031,0xc00e20070e090327,0x19b1baa1b2e025b5,0x609b0a2e046649b1,0xaa1b2e02260e0200,0xa2e046644b114b1b,0xb27260e0200607b0,0x7790e29017f80801,0x229fc0808098899,0x29b6f99fc9bb09ab,0xa03203031b4c2755,0xbaab1b775599b0b0,0xa601b01b0554bab1,0xe5ac4f0aba0557ba,0xab0e06bf0ab00220,0x11ab170dfab860df,0x200507b7e045545b,0xe8994c5525020e0,0x559fb6908080559,0x5b5520e520f909ab,0x5ab11abab970dfab,0xb0559b9b66010105,0x220e5665b5b0aba,0x998891e0441df090,0x90091e049645b11,0x8892e02260e02009,0x91e049649b1199,0x22620e90e0200909,0x49645b11998892e0,0x90e02009090091e0,0x197541df79199262,0xaf990e8994b95c91,0x5cbb95b98b9daf95,0x5b91d99bb999d0e9,0x1df792233f33f0e9,0xfaf9889080809764,0x10f9bb9909cb0229,0x741df9966229b6f9,0x1e29027f808092,0x1998891e0841df09,0x2009092e049645b1,0x4996e4f62ab290e0,0x97790e00e206b209,0x290069e4f95c95b9,0xca902209d0f9bb99,0x290226b6b1e976f5,0x4b009988900227bf,0x5b2e91e201104964,0xe30e92e269694b9,0x26af920e3630b232,0xb0b3b3b0b4b994b2,0xe31e256653beb0bb,0x3ac2924b93cb9390,0x57b953b0b93b4b93,0x9693931e9299220c,0x94b94b22924b91e2,0x9b993b3b91e29696,0xe26af3e256953beb,0x26696694b95b2e90,0xbb5b98c4b9e24b3e,0x907e21e61e296969,0x44b11990090022a2,0x969bb99220220496,0x22a2a0220e90e2,0x22049a4a119a009,0x2991b0e29a9aa922,0x19a8890e0d0f0900,0x9070927e049644b1,0x21e9002020909090,0x20e3630b0e030326,0xb2e70e2770e2d4f7,0x2256757eb0b770b0,0x4c93cb7370e32600,0xb90c7b990b337070,0xb0220c57b9590b90,0x969373799727cbc,0x79797007284f7202,0xb5b770b0b71e2979,0x262e28af2756757e,0x95b99779202d4f20,0x4f220022669669bb,0xfbb2020202020208,0xaaf276767bb5b79a,0x2203e262e21e61e2,0x2009604b11998890,0xe90e29696b992202,0xe0607b4e03202621,0x6733b113b1b881b3,0xba0303226b266e03,0x33b113b433407707,0x6e0320acb0220388,0x1b881b1e00b0eb0b,0x4e046643119b130b,0xa0b030326220b60b,0x1b331b07700ba0ba,0x5b011047b7b43113,0x209094e0ebfb0baa,0x9743b113b38831e0,0xb3f0ea0303263e04,0x113b031c300a0880,0xabaf022047b7b43b,0xd9faa77f1d0ea87f,0x2d266bb0de9f2922,0xf3e25bf6270e2882,0x2266220e711722b4,0x4b174bcbcbac770b,0xe7cb74b3e74b4b7,0xcb7cb7cb78b0e78c,0x82cb2669274c8b77,0x22002e26bb0e28,0xf90fe0df0605b002,0xb0d20060b0e0841d,0xb1b0e2662a2ab005,0x300bbcb4e26cb21,0x8ab0776680806603,0xab603b113b00ab8,0xe370e3ab7ab0e7,0x74bf770e3630b703,0x71b881b7ab6770b7,0x2b06703b11713b3b,0xb01b066030366700,0x3b5ab0e0ab577661,0x3abab770ab603b11,0x440e04e404044030,0x4722ab08803b113b,0x2f30300ca0303664,0x113b00a88ab077a5,0xfc2cb1e74ab7b43b,0x2066bb4b0303722,0x43b113b001e200e2,0xe24b24b0e022466,0x80800cfc03032266,0xb00ab88ab077bbbb,0xf82774ab7b43b003,0x20022661b2e20752,0xe21b2060df44113e,0xe20852f206609094,0x114b001e201e21b0,0x2fbb52f21b46644b,0xe20206603030e25,0xab643b113b001e20,0x8bf03031e2661e24,0x712217abbb4e7c3f,0x1b47b743b11713b,0xd3f90f07030731b0,0x113b02207ab6c2e7,0x5b4e0300347b743b,0x3b1b331b00a2e060,0x70b261e046643b11,0xb0b2c70b0b770e0b,0xb170b40f74b4e70,0x77d0e78c0e70b0b7,0x5cf03731f70d7b8f,0x37766f0d10f1b027,0x3ab03ab300cfc030,0xab1b7abab75cf10f,0x7b43b113b1bab0e0,0xc3e06b4e0774ab,0xab47b7b43b113b5e,0x722fcdb7d270f733,0x1f0e70e32c0300e3,0x3b11713b3b702200,0x300e3700ab47b74,0xb701105b0e70e35b,0xab47b743b00703b3,0x70b70e0b0e70b722,0x2e70b0be60df70b7,0x170b70dc2f0e797f,0xd785f77d1e70b0b,0x9b030305f05f75b7,0x779b0e5b30300c0e,0xb7b43b003b1b881b,0x70e36b0300e3774a,0x1713b3b708806b0e,0xb33722ab07b703b1,0x7b5fb0b70e4f032,0xe022023e0206b407,0x70707070605b0071,0xb71b881b20207070,0x71e04674711718c4,0x20300e320e32620e,0x1b227bf720e3630b,0x43b00703b3b71b88,0x300e320e30110467,0x88070e20e3630b20,0x46743b11713b3b70,0xb20300e320e30220,0xb71b881b220e3630,0x22006703b11713b3,0xb03b0fbfb0303260,0x812210eeb0ebb3,0xab1b111b47b7b48,0x2020a7fab206607b,0x2ab4ab64bb11ab4e,0x7070fbfb0303ab1e,0xb881181221eb0ebb,0xabebeb1b111b83b3,0xe20a7fab205507b0,0xe0224554bb11ab5,0x202266030381e28,0x13bcb0e202202022,0xe2cb0e02246743b1,0x70abbaeb0ca03030,0x41b001baeb323270,0xb4b0303833847b7b,0x220201e20202266e,0x41b11eb11b722770,0x9fbfb22662002466,0xb4c00bbbbeb90beb,0xbebcb441188ababb,0xfebfb0eeb3b3beb3,0xbbebbbbb99fbfbdc,0xabab3b3bebcb4488,0x7070bbbbfbfb0303,0xb0e71212ebebbb4c,0x847b7b41b11eb11,0x70bbbbfbfb030380,0x1b111bebcb121270,0xa3ebeb82288ab7b8,0x6a03032acb11a3b1,0x22022020220201e2,0xa3200246643b113b,0xba0f7a81b857b58a,0xe74b1e7cbcbac770,0xe78c1e74b7cbcb0,0xcb7cb4b4b174b7bb,0x5b7798b8b7bb7cb7,0x2d87870e177172e1,0x8b78b118b3b73b8b,0x75b770b79cbcb177,0x7171e1794f70e19d,0x73b73b2dbb878711,0xd70e8bae0df72d3b,0x9cbcb1136f7cb77b,0xbbb7171bbbb5b95b,0xb8b7d3bbb3b87878,0x3038b8bbbcbbb8bb,0xb1b01b0bbbb0cfc0,0xab1b0ab01b77bbb,0x66774ab7b43b003b,0x1184e2001e28af29,0x46f262e2cb44]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:=[[w4,w0,w5,w15,w1,w2,w28],[w4,w0,w5,w200,w1,w2,w3],[w4,w0,w5,w201,w1,w2,w3],[w4,w0,w5,w202,w1,w2,w3],[w4,w0,w5,w6,w120,w2,w3],[w4,w0,w5,w6,w1,w2,w29,w3],[w4,w0,w5,w6,w1,w63,w3],[w4,w0,w5,w6,w1,w121,w3],[w4,w0,w5,w148,w1,w2,w3],[w4,w0,w5,w380,w1,w2,w3],[w4,w0,w5,w381,w1,w2,w3],[w4,w0,w5,w382,w2,w17,w3],[w4,w0,w5,w1,w384,w2,w3],[w4,w0,w5,w1,w387,w2,w3],[w4,w0,w5,w1,w389,w2,w3],[w4,w0,w5,w1,w390,w2,w3],[w4,w0,w5,w1,w2,w99,w3],[w4,w0,w5,w1,w2,w398,w3],[w4,w0,w5,w1,w2,w207,w3],[w4,w0,w5,w1,w2,w85,w153,w3],[w4,w0,w5,w1,w2,w208,w3],[w4,w0,w5,w1,w2,w100],[w4,w0,w5,w1,w2,w100,w3],[w4,w0,w5,w1,w2,w401,w3],[w4,w0,w5,w1,w2,w151,w3],[w4,w0,w5,w1,w2,w211,w3],[w4,w0,w5,w1,w2,w213,w3],[w4,w0,w5,w1,w2,w214,w3],[w4,w0,w5,w1,w2,w408,w3],[w4,w0,w5,w1,w2,w87,w3],[w4,w0,w5,w1,w2,w411,w3],[w4,w0,w5,w1,w2,w416,w3],[w4,w0,w5,w1,w2,w153,w3],[w4,w0,w5,w1,w2,w74,w3],[w4,w0,w5,w1,w2,w417,w3],[w4,w0,w5,w1,w2,w420,w3],[w4,w0,w5,w1,w2,w423,w3],[w4,w0,w5,w1,w2,w123,w3],[w4,w0,w5,w1,w2,w217,w3],[w4,w0,w5,w1,w2,w426,w3],[w4,w0,w5,w1,w2,w427,w3],[w4,w0,w5,w1,w2,w218,w3],[w4,w0,w5,w1,w2,w219,w3],[w4,w0,w5,w1,w2,w429,w3],[w4,w0,w5,w1,w78,w17,w3],[w4,w0,w5,w1,w54,w17,w3],[w4,w0,w5,w1,w79,w55,w3],[w4,w0,w5,w1,w122,w31,w3],[w4,w0,w5,w1,w60,w31,w3],[w4,w0,w5,w1,w60,w428,w3],[w4,w0,w5,w1,w17,w64,w3],[w4,w0,w374,w15,w6,w1,w2,w3],[w4,w0,w12,w77,w6,w2,w3],[w4,w0,w12,w6,w2,w17,w3],[w4,w0,w12,w6,w2,w88,w3],[w4,w0,w12,w6,w2,w3,w18],[w4,w0,w12,w6,w2,w3,w221],[w4,w0,w12,w6,w2,w3,w28],[w4,w0,w15,w6,w1,w2,w18],[w4,w0,w15,w6,w1,w2,w28],[w4,w0,w200,w6,w1,w2,w3],[w4,w0,w201,w6,w1,w2,w3],[w4,w0,w43,w6,w1,w2,w3],[w4,w0,w202,w6,w1,w2,w3],[w4,w0,w6,w120,w2,w3],[w4,w0,w6,w1,w2,w99,w3],[w4,w0,w6,w1,w2,w85,w3],[w4,w0,w6,w1,w2,w54,w3],[w4,w0,w6,w1,w2,w79,w3],[w4,w0,w6,w1,w2,w87,w3],[w4,w0,w6,w1,w2,w29,w3],[w4,w0,w6,w1,w2,w64,w3],[w4,w0,w6,w1,w2,w216,w3],[w4,w0,w6,w1,w2,w88,w3],[w4,w0,w6,w1,w2,w219,w3],[w4,w0,w6,w1,w63,w3],[w4,w0,w6,w1,w121,w3],[w4,w76,w5,w1,w2,w17,w3],[w4,w26,w5,w1,w2,w17,w3],[w4,w48,w5,w1,w2,w3,w18],[w4,w13,w5,w6,w1,w2,w3],[w4,w13,w5,w1,w2,w17,w3],[w4,w13,w6,w1,w2,w3],[w4,w5,w43,w1,w2,w17,w3],[w0,w76,w5,w1,w2,w9,w3],[w0,w25,w5,w1,w2,w9,w3],[w0,w26,w5,w1,w2,w9,w3],[w0,w36,w6,w1,w2,w9,w3],[w0,w115,w1,w2,w9,w3],[w0,w27,w6,w1,w2,w9,w3],[w0,w5,w42,w1,w2,w9,w3],[w0,w5,w12,w2,w9,w3],[w0,w5,w77,w1,w2,w9,w3],[w0,w5,w15,w1,w2,w9,w3],[w0,w5,w43,w1,w2,w9,w3],[w0,w5,w6,w38,w1,w2,w9,w3],[w0,w5,w1,w2,w402,w3],[w0,w5,w1,w9,w60,w3],[w0,w5,w1,w9,w64,w3],[w0,w5,w1,w60,w421,w3],[w0,w116,w1,w2,w9,w3],[w0,w12,w6,w1,w2,w9,w3],[w0,w12,w6,w2,w9,w3],[w0,w147,w1,w2,w9,w3],[w0,w15,w6,w1,w2,w9,w3],[w0,w98,w1,w2,w9,w3],[w0,w6,w38,w1,w2,w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 209) (nx := stop_x_6) (decHints stop_P 3825 [0x32ab2cb4485e2966,0x4b4b0e266bb4b030,0x24b4b02202022020,0x46643b11bb13b4b2,0x9603039922662112,0x22023020320201e2,0x3200246943b113b,0x2202022020226603,0x8ab683b113b22660,0xb770b74c5b7173e2,0x70e17714b71e1665,0xb3b71e267674b74b,0x1e256753beb4b773,0x81b81be2f092b311,0xe905fc87b8fcfb0b,0xf2f93e2962b32b31,0xe296969bb9bb2292,0x6959ebeb990b0b91,0xbcb4b262e2caf295,0x1e2667c0bcb0b4bc,0x1e61e4b224b24b4b,0xb4bbb4b3b3b4b1e2,0x303bb71e256653be,0xbb0e73af1e7cbcb0,0x11713b3b712127ab,0x73a7800847b743b,0xcb0e7a1e7cba0703,0x11713b3b702027ab,0xb0303300347b743b,0xbdb8b70708b8bdbd,0x1b1b1811881818b8,0x7b7797b7b3b223b1,0x7b87878b2e77b0e7,0xb78b77b8b3b73b8b,0x801e403036b6b78,0x1818660e48080408,0x3ab22ab04406644,0x7070db8b8b997b03,0x1b1b30808fb98383,0x77dbdb0303922ab3,0x1b01b14143b03b0,0xbdb0303722ab1881,0x1813b03b0db0e8bd,0xb22ab11b1b108088,0xab700e6ab030366a,0x4ab4ab24ab670ab0,0x3b1ab13bab6abab2,0xeab682826ab13bab,0xcbaa0ab30a030ca0,0x4a4ab84abcb7070a,0x232cbab13b13baa8,0xb03030cfbaaab7b3,0xfb7070001dfcb7ba,0xab13b84ab4ab84ab,0xeab7b82821ab3b1,0x506c51b57677abcb,0x70f1bf03037b7b1b,0x3b21b21b7070fb7d,0xe01b221b1eab13b1,0xfee062e06b2e05bb,0x7b7b61e5b0e0c41d,0x7b6ab9cfa21dfab6,0x67babab5b5bab67b,0xe0ab2e0605b0e0ab,0x66ab81b81b5e0ab6,0x32ab66ab13b13bab,0x330b6300ab66ab32,0x7077660330601e36,0x3313b13b81b81b70,0x660262007bab6ab6,0xab0ab700e6ab0303,0xb68ab28ab82ab670,0x61b21b213b13b0ea,0xf2bf03037b7b0eab,0xb13b21b21b707070,0x30cfc32231eab13,0x3d3bf7bab0ab30ab,0x1f70ab0d41dfab70,0x2c8ab1b8ab81baba,0x323213b13bfc0dab,0x37b332c32c0eab7b,0xdf2c2c303307b01e,0xb80807b2c7070401,0xb7b0c3313b13b0b0,0x32c32cab007b0ab7,0x3307b01e37b30b3,0xb80807070ac2c2c3,0x3307b03b00b3b0b0,0x36b36bab22ab7b0c,0x6b303307b01e37b3,0x3b0b0b808070700e,0xb6b3317b13b13b0b,0xb030c0e9bab22ab7,0x9b0e5b9bab0ab30a,0xfb81b81bab5b7070,0xb9b1ab3b1ab13bab,0xb7b0eab7b32320ea,0xb11b14141e703037,0x36676722ab77b11,0xb77677677b7f7703,0x3b13b7624747247a,0x661b001b76272721,0x707066030365f67b,0x1eab13b13b662424,0x41e70303661b221b,0x21b7613b13b76242,0x6b2e703037b7b1b2,0x3b13b73b6b7b8080,0xb6b0e722ab77b171,0xb81b2e7030373667,0x6761713b13b73b81,0x51dffb0c02720076,0x1df7bab03030c0c0,0xabfb7070fb0d3db3,0xbabfb8ab1b8ab81b,0x1b21b21ab3b1ab13,0xcb03037b7b0eab7b,0x3b13b82827070d6f,0x3037ba82281eab1,0x13b8282aa7070acb,0xb7b3223ababaa13b,0x187881813e703037,0x30e67722ab77b718,0x7ab7767e6f1e7030,0xb13b73b768728782,0x6800876272721713,0x6828270706603036,0x682281eab13b13b6,0x3b7682821e703036,0x98228761713b13b7,0xc7bdb7b07b08b8b9,0x80083b3b11888b4,0x2e47447040447b8b,0xb7401b004117641b,0x4b560df330b2b0b2,0xb3b1b1b2d7b6b0b,0x33b30b7c2b2b7b3b,0x2b92b7b0c7b0d3b3,0xb1b2d96b4b4b9339,0xb2b2b4b92b2b91b4,0x1b331b34b7c93b93,0x404400b00b4490c,0x3b4b3b660e41b0e4,0x61b40404017b13b1,0x404400b00b44622,0x3b4b3b660e44b0e4,0xa762264b417b13b1,0xb1b1b8b7707b03e7,0x8b1b001b01173b73,0x5b7794bbb08fbb17,0x14b717170e1e3fac,0x7bb723f723f78b5e,0xe171715b7798b8b,0xb774b8b2d0e17717,0xc78b78b118780e78,0x95b9acbd151dfbda,0x712d2d4b4b8b8b5b,0xe8b4b8b4b8b8b71,0xb4b81813cfbdcbcb,0xfbbbbd21df29fbd4,0xb779af79cbcb17c1,0x7171e1794f719d75,0x72d778c74b2dbb11,0x70e8b8780e7be0df,0x9f8c1189f7cb77bd,0xb4b4b5b95b9cbcbb,0xbcbcbbbbb7171bbb,0x1bbcbbb8cbb4bbb4,0xb4b4bcb8bbb8b818,0x171cbbb5b95b9cbc,0xce0df4bbb4b8b8b7,0x8bbb8b8bb8cbbbcb,0x2966278b8bbbcbbb,0x12e2772702022aaf,0x61e280e2772cb441,0x441e2cb2296699f2,0xf09092682bbcb2cb,0x24b4b2202066bb50,0x46644b11bb14bcb2,0x224bbb8c4bcb2112,0x2022969909092266,0x246949114b229220,0x2660709272299200,0x8c4b72e271b1b21b,0x2772002467471171,0x22cb220206609092,0xbcb1e286684b114b,0xe1e70df111e266b,0xe64bbb5b4b5b775c,0xb4e163e14b111e23,0x1e276767bbbb78c4,0xf0909661e23e11e6,0x60b7fcb70cb6647,0xcb2464624cbcb667,0x18ccb4b1cb14b0e6,0xe6cb6682826231df,0xb701b1b6c4f09090,0x24cbcb0e7060b7fc,0x14b14b565cb24545,0x9441b1b66828264b,0x8401e44b41b4090,0x4cf448b4cf4683d8,0x14b14b6648080404,0xf6b96b96226641b4,0x1b1b02c806b08b2,0xf80802c6b2c2c707,0x1b1b14b14b6b560d,0xe6b2c223bfd5f6b,0x6b0822f6b96b92c,0x702c6b6b57f02c8,0xdf80802c6b2c2c7,0x2c14b18c2c4b6b56,0xc22931df39f6b991,0x9760df6b6b03f662,0xe6062060204f696,0x1dfa9fdaf7070e2f,0x4b14b6faf8d1f8f2,0xba0262006b1e6991,0xb1b1b0909a8b9bf8,0xf8b8b8c7070778b8,0x1b18184b4b81813c,0x1f22b31dfe5f8b1b,0xb70701b1b0909665,0xb14b558282cb6cbc,0x8bac8228661b1b14,0xb4b09098b8b351df,0xf8b8b8c70701e8b4,0xc88b4b8b4b81813c,0xb4b4bcb8b8b18188,0x6641f22c31dfbcf8,0x6cbcb7070cb60909,0xb614b14b668282cb,0x96b2e91e2822866c,0xe2f2f5e26696696b,0x96969bbbb9eafbb9,0xe262e21e61e20bf2,0xb8b8b4b5ccbcb5c5,0x8c4b9e24b3e23e64,0xe61e21e64bbb8b8b,0x474711798b8b5e21,0x8b3e188112248848,0x4884847477279667,0x7ab22766bb228801,0x77373960dfd0f00,0xb7337377ab76c0e7,0x6b770b70b5b5b1b1,0x337309072700776b,0x1b0e71b79d0f9bb7,0x79700771b331b31b,0xe70b0b7922797979,0x6b276b6b77ab77b0,0x3434741e7373667b,0x660070b67b770143,0x92020d4f9776bab7,0xbb9bb09d0f07037f,0x70209032f9d0f090,0xf5b797f5c1b0e71b,0xc002d0f7d8f76786,0xf767fcf5b7541df5,0xf22641df741df7a5,0x65b22bb65c5b67e0,0xb1b27a70e66b226b,0x41b441b4740e7221,0x5b0b0b7ab226bb01,0x5b8b0b0b5b5bec2c,0xa005b9b9b5b07d1e,0xc5b005b47b7b4a00,0xf8b0b0b1e5bfc55f,0x6066a660605b5bf5,0x6640b9b9b0b00a55,0xa66a61ea61ea00a4,0xe67d0e6ec2c62c6a,0xb0b00655606690f0,0xf0090f46640b9b9,0xf690f90f66a00a9,0x5b0ea05b0690f669,0xa9bf8ba45ba5ba5b,0xbac74fa6aa00a44a,0x4f8ba8baa9b9b5b9,0xe01e41ea04fe0aa3,0x401e63e01e41ea1,0x5ba61ea064e062e4,0xbcb6aa00a4a64cba,0xf6fcbaa66a6aa55c,0x9b59b5fcfbfc0cb0,0xfc47b7b4a55a2c2c,0x1e0bfb6c0b0bcb00,0xbfbfc49f0cfbfb0c,0xac0ba4fec5bec2c5,0x2e5b8b5b8b5b0b5b,0x5b5bec2c0b7d5bcb,0x5b5b2c8bcb2c8b0b,0xed7d0b2ccb2ccb2c,0xac0b5bed0bed8b0b,0x8b0e0b7d0bcb0b9d,0xb9d7d44fcb8bcbbd,0xb5b2ea5ba5b9dcb5,0xa5b0aa05b0a0b5b0,0xb7b40b05b0ec0bac,0xbaafc55fca00a47,0x66a0a066aa06f8ba,0x9b0b2c0e60650605,0x2ccb00fc46640b9b,0xfc16f1e60c66c6c6,0x60566aa662ea6a6,0xbcb9bed0bcba60a5,0x6a00a46640b9b9,0xa2caa0faa66a6aa6,0xe09b0b0bfb2c0b2c,0xe01e40b5b5b0b04f,0x60b60b3e01e41e61,0xdb0b0afe062e4030,0x3e01e61e41e00bdb,0x4e043e060b60b1e4,0xed0b0ea9bfaa62e4,0x7b8b1ea0b64fdbdb,0x4fea6c8bfb8b3d7b,0xb0bdb0bdb0b7b0b0,0xb051df3d4ea31ead,0xb0b04fe0f0f7bfb7,0xe41e61e01e40b5b5,0x2e404060b60b3e01,0xe41e9bec9b0afe06,0x1e63e01e41e61e01,0x5ba05b4e062e4040,0xf8bac45b2c3e5bec,0x5b005b448b8b351d,0xb2c2e5b9e0df66ac,0xbcb5bac2e5b8b5b8,0xac0e5b26f8b5b8b5,0xb8b5beca4fecac5b,0x5bb1f5bcb2e5b8b5,0xd8bac151dfbd8b0e,0xbac9dac5b5b9dacb,0x2c8bcb2c8bc9fcbc,0x9d2ccb2ccb2c5b5b,0x9fcb8bcbbd8b9d3c,0xfe05b9dcb5b9d9d5,0x1e40b0e5bec0b04,0xb60b3e01e41e61e,0xb6a064e062e40406,0x4664cb5b5bac1e6c,0xe6cbcb62ccb0010f,0x1e610f610f10f2c0,0x1e5b04fe0610f69f,0x63e01e41e61e01e4,0xa0f63e062e40401e,0xc670df2cac0e6060,0xb005b4664665bac2,0x5b65b0e65b5b65b5,0x65b66]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 619 = stop_d_7.length := by decide +kernel
def stop_d_8_0:=[[w61,w7,w4,w0,w5,w1,w2,w3],[w61,w7,w4,w0,w1,w2,w3],[w61,w4,w0,w5,w6,w1,w2,w3],[w61,w4,w0,w6,w1,w2,w3],[w89,w19,w4,w0,w5,w1,w2,w3],[w89,w23,w4,w0,w5,w1,w2,w3],[w128,w21,w4,w0,w5,w1,w2,w3],[w128,w4,w0,w6,w1,w2,w3],[w129,w4,w0,w6,w1,w2,w3],[w90,w34,w4,w0,w5,w2,w3],[w90,w7,w4,w0,w1,w2,w3],[w90,w4,w0,w5,w6,w1,w2,w3],[w90,w4,w0,w6,w1,w2,w3],[w222,w8,w0,w5,w1,w2,w3],[w157,w8,w0,w5,w1,w2,w3],[w158,w8,w0,w5,w1,w2,w3],[w158,w4,w0,w5,w1,w2,w3],[w130,w4,w0,w5,w1,w2,w17,w3],[w224,w4,w0,w5,w1,w2,w3],[w227,w8,w0,w5,w1,w2,w3],[w161,w8,w0,w5,w1,w2,w3],[w132,w8,w0,w5,w1,w2,w3],[w65,w8,w0,w5,w1,w2,w3],[w65,w4,w0,w5,w1,w2,w3],[w8,w34,w0,w5,w1,w2,w3],[w8,w22,w0,w5,w1,w2,w3],[w8,w52,w0,w5,w1,w2,w3],[w8,w56,w0,w5,w1,w2,w3],[w8,w19,w0,w5,w1,w2,w3],[w8,w62,w0,w5,w1,w2,w3],[w8,w40,w0,w5,w1,w2,w3],[w8,w16,w4,w0,w5,w1,w2,w3],[w8,w16,w0,w5,w1,w2,w3],[w8,w21,w0,w5,w1,w2,w3],[w8,w7,w4,w0,w5,w1,w2,w3],[w8,w7,w4,w0,w1,w2,w3],[w8,w7,w0,w5,w1,w2,w3],[w8,w7,w0,w1,w2,w3],[w8,w69,w0,w5,w1,w2,w3],[w8,w14,w4,w0,w5,w1,w2,w3],[w8,w14,w0,w5,w1,w2,w3],[w8,w58,w0,w5,w1,w2,w3],[w8,w23,w0,w5,w1,w2,w3],[w8,w24,w0,w5,w1,w2,w3],[w8,w10,w0,w5,w1,w2,w3],[w8,w4,w0,w27,w5,w1,w2,w3],[w8,w4,w0,w5,w6,w1,w2,w3],[w8,w4,w0,w6,w1,w2,w3],[w8,w50,w0,w5,w1,w2,w3],[w8,w82,w0,w5,w1,w2,w3],[w8,w47,w0,w5,w1,w2,w3],[w8,w0,w36,w5,w1,w2,w3],[w8,w0,w27,w5,w1,w2,w3],[w8,w0,w5,w6,w1,w2,w3],[w8,w0,w5,w38,w1,w2,w3],[w8,w0,w5,w1,w39,w2,w3],[w8,w0,w5,w1,w37,w2,w3],[w8,w0,w6,w1,w2,w3],[w51,w11,w4,w0,w5,w1,w3],[w51,w19,w4,w0,w5,w1,w2,w3],[w51,w16,w4,w0,w5,w1,w2,w3],[w51,w23,w4,w0,w5,w1,w2,w3],[w51,w10,w4,w0,w5,w1,w2,w3],[w51,w4,w0,w27,w5,w1,w2,w3],[w32,w34,w4,w0,w5,w1,w2,w3],[w32,w22,w4,w0,w5,w1,w2,w3],[w32,w56,w4,w0,w5,w1,w2,w3],[w32,w21,w4,w0,w5,w1,w2,w3],[w32,w14,w4,w0,w5,w1,w2,w3],[w32,w58,w4,w0,w5,w1,w2,w3],[w32,w10,w4,w0,w5,w1,w2,w3],[w32,w4,w47,w0,w5,w1,w2,w3],[w32,w4,w0,w5,w1,w39,w2,w3],[w32,w4,w0,w6,w1,w2,w3],[w30,w4,w0,w5,w1,w2,w3],[w30,w4,w0,w6,w1,w2,w3],[w66,w22,w4,w0,w5,w2,w3],[w66,w16,w4,w0,w5,w1,w2,w3],[w66,w7,w4,w0,w1,w2,w3],[w66,w14,w4,w0,w5,w1,w2,w3],[w66,w4,w0,w5,w6,w1,w2,w3],[w66,w4,w0,w6,w1,w2,w3],[w234,w4,w0,w5,w1,w2,w3],[w235,w4,w0,w5,w1,w2,w3],[w11,w19,w4,w0,w5,w1,w2,w3],[w11,w40,w4,w0,w5,w1,w2,w3],[w11,w21,w4,w0,w5,w1,w2,w3],[w11,w7,w4,w0,w5,w1,w2,w3],[w11,w7,w4,w0,w1,w2,w3],[w11,w69,w4,w0,w5,w1,w2,w3],[w11,w23,w4,w0,w5,w1,w2,w3],[w11,w24,w4,w0,w5,w1,w2,w3],[w11,w4,w0,w36,w5,w1,w2,w3],[w11,w4,w0,w5,w6,w1,w2,w3],[w11,w4,w0,w5,w1,w55,w3],[w11,w4,w0,w6,w1,w2,w3],[w11,w0,w5,w1,w9,w3],[w33,w4,w0,w5,w1,w3],[w34,w16,w4,w0,w5,w1,w2,w3],[w34,w10,w0,w5,w1,w2,w3],[w34,w4,w0,w27,w5,w1,w2,w3],[w34,w4,w0,w5,w1,w2,w31,w3],[w236,w4,w0,w5,w1,w2,w3],[w22,w19,w4,w0,w5,w1,w2,w3],[w22,w16,w4,w0,w5,w1,w2,w3],[w22,w23,w4,w0,w5,w1,w2,w3],[w22,w24,w4,w0,w5,w2,w3],[w22,w10,w4,w0,w5,w1,w2,w3],[w22,w4,w0,w36,w5,w2,w3],[w22,w4,w0,w27,w5,w1,w2,w3],[w22,w4,w0,w5,w38,w2,w3],[w22,w4,w0,w5,w1,w2,w31,w3],[w22,w0,w5,w1,w2,w9,w3],[w52,w10,w4,w0,w5,w1,w2,w3],[w52,w0,w5,w1,w2,w9,w3],[w45,w4,w0,w5,w2,w3],[w45,w4,w0,w6,w2,w3],[w56,w19,w4,w0,w5,w1,w2,w3],[w56,w16,w4,w0,w5,w1,w2,w3],[w56,w23,w4,w0,w5,w1,w2,w3],[w56,w10,w4,w0,w5,w1,w2,w3],[w56,w4,w0,w27,w5,w1,w2,w3],[w56,w4,w0,w5,w1,w2,w31,w3],[w56,w0,w5,w1,w2,w9,w3],[w133,w4,w0,w5,w2,w3],[w169,w14,w4,w0,w5,w1,w2,w3],[w19,w7,w4,w0,w1,w2,w3],[w19,w14,w4,w0,w5,w1,w2,w3],[w19,w4,w47,w0,w5,w1,w2,w3],[w19,w4,w0,w5,w1,w39,w2,w3],[w19,w4,w0,w5,w1,w2,w17,w3],[w19,w4,w0,w5,w1,w2,w55,w3],[w19,w4,w0,w5,w1,w2,w3,w18],[w19,w4,w0,w5,w1,w2,w3,w127],[w19,w4,w0,w5,w1,w2,w3,w28],[w170,w4,w0,w5,w1,w2,w3],[w105,w4,w0,w5,w1,w2,w3],[w62,w10,w4,w0,w5,w1,w2,w3],[w62,w0,w5,w1,w2,w9,w3],[w40,w7,w4,w0,w1,w2,w3],[w40,w14,w4,w0,w5,w1,w2,w3],[w40,w4,w0,w5,w1,w2,w17,w3],[w40,w4,w0,w5,w1,w2,w3,w18],[w40,w4,w0,w5,w1,w2,w3,w28],[w40,w0,w5,w1,w2,w9,w3],[w16,w21,w4,w0,w5,w1,w2,w3],[w16,w7,w4,w0,w1,w2,w3],[w16,w69,w4,w0,w5,w1,w2,w3],[w16,w14,w4,w0,w5,w1,w2,w3],[w16,w58,w4,w0,w5,w1,w2,w3],[w16,w24,w4,w0,w5,w1,w2,w3],[w16,w10,w4,w0,w5,w1,w2,w3],[w16,w4,w82,w0,w5,w1,w2,w3],[w16,w4,w47,w0,w5,w1,w2,w3],[w16,w4,w0,w5,w38,w1,w2,w3],[w16,w4,w0,w5,w1,w39,w2,w3],[w16,w4,w0,w5,w1,w2,w17,w3],[w16,w4,w0,w5,w1,w2,w55,w3],[w16,w0,w5,w1,w2,w9,w3],[w57,w4,w0,w5,w1,w2,w3],[w106,w14,w4,w0,w5,w1,w2,w3],[w106,w4,w0,w5,w1,w2,w3],[w21,w7,w4,w0,w5,w1,w2,w3],[w21,w7,w4,w0,w1,w2,w3],[w21,w14,w4,w0,w5,w1,w2,w3],[w21,w4,w0,w27,w5,w1,w2,w3],[w21,w4,w0,w5,w6,w1,w2,w3],[w21,w4,w0,w5,w1,w2,w31,w3],[w21,w4,w0,w5,w1,w2,w3,w18],[w21,w4,w0,w5,w1,w2,w3,w126],[w21,w4,w0,w5,w1,w2,w3,w28],[w21,w4,w0,w6,w1,w2,w3],[w257,w4,w0,w5,w1,w2,w3],[w92,w4,w0,w5,w1,w2,w3],[w92,w0,w5,w1,w2,w3],[w259,w4,w0,w5,w1,w2,w3],[w173,w14,w4,w0,w5,w1,w2,w3],[w7,w14,w4,w0,w5,w1,w2,w3],[w7,w14,w4,w0,w1,w2,w3],[w7,w46,w4,w0,w1,w2,w3],[w7,w24,w4,w0,w1,w2,w3],[w7,w10,w4,w0,w5,w1,w2,w3],[w7,w10,w4,w0,w1,w2,w3],[w7,w4,w0,w97,w1,w2,w3],[w7,w4,w0,w25,w1,w2,w3],[w7,w4,w0,w5,w1,w2,w17,w3],[w7,w4,w0,w5,w1,w2,w3,w18],[w7,w4,w0,w5,w1,w2,w3,w28],[w7,w4,w0,w6,w1,w2,w3],[w7,w4,w0,w38,w1,w2,w3],[w7,w4,w0,w1,w2,w54,w3],[w7,w4,w0,w1,w2,w17,w3],[w7,w4,w0,w1,w2,w31,w3],[w7,w4,w0,w1,w2,w3],[w7,w4,w0,w1,w2,w3,w431],[w7,w4,w0,w1,w2,w3,w18],[w7,w4,w0,w1,w2,w3,w126],[w7,w4,w0,w1,w2,w3,w28],[w7,w4,w6,w1,w2,w3],[w7,w0,w5,w1,w2,w9,w3],[w7,w0,w1,w2,w9,w3],[w107,w4,w0,w1,w2,w3],[w136,w4,w0,w1,w2,w3],[w69,w4,w0,w5,w1,w2,w31,w3],[w69,w0,w5,w1,w2,w9,w3],[w94,w4,w0,w5,w1,w2,w3],[w14,w23,w4,w0,w5,w1,w2,w3],[w14,w24,w4,w0,w5,w1,w2,w3],[w14,w10,w4,w0,w5,w1,w2,w3],[w14,w4,w0,w36,w5,w1,w2,w3],[w14,w4,w0,w27,w5,w1,w2,w3],[w14,w4,w0,w5,w6,w1,w2,w3],[w14,w4,w0,w5,w1,w2,w31,w3],[w14,w4,w0,w5,w1,w2,w3],[w14,w4,w0,w6,w1,w2,w3],[w14,w0,w5,w1,w2,w9,w3],[w272,w4,w0,w5,w1,w2,w3],[w273,w4,w0,w5,w1,w2,w3],[w70,w4,w0,w5,w1,w2],[w70,w4,w0,w5,w1,w2,w3],[w276,w4,w0,w5,w1,w2,w3],[w95,w10,w4,w0,w5,w1,w2,w3],[w137,w10,w4,w0,w5,w1,w2,w3],[w284,w4,w0,w5,w1,w2,w3],[w72,w4,w0,w5,w1,w2,w3],[w178,w4,w0,w1,w2,w3],[w292,w4,w0,w5,w1,w2,w3],[w58,w10,w0,w5,w1,w2,w3],[w58,w4,w0,w27,w5,w1,w2,w3],[w58,w4,w0,w5,w1,w2,w31,w3],[w294,w4,w0,w5,w1,w2,w3],[w46,w4,w0,w5,w1,w2,w3],[w23,w4,w47,w0,w5,w1,w2,w3],[w23,w4,w0,w5,w1,w39,w2,w3],[w23,w4,w0,w5,w1,w2,w17,w3],[w23,w4,w0,w5,w1,w2,w55,w3],[w23,w4,w0,w5,w1,w2,w3,w18],[w23,w4,w0,w5,w1,w2,w3,w127],[w23,w4,w0,w5,w1,w2,w3,w28],[w23,w4,w0,w6,w1,w2,w3],[w181,w4,w0,w5,w1,w2,w3],[w139,w4,w0,w5,w1,w2,w3],[w182,w4,w0,w5,w1,w2,w3],[w41,w4,w0,w5,w1,w2,w3],[w41,w4,w0,w6,w1,w2,w3],[w24,w4,w0,w5,w6,w1,w2,w3],[w24,w4,w0,w5,w1,w2,w17,w3],[w24,w4,w0,w5,w1,w2,w31,w3],[w24,w4,w0,w5,w1,w2,w3,w18],[w24,w4,w0,w5,w1,w2,w3,w126],[w24,w4,w0,w5,w1,w2,w3,w28],[w24,w4,w0,w5,w2,w3,w127],[w24,w4,w0,w6,w1,w2,w3],[w302,w4,w0,w5,w1,w2,w3],[w185,w4,w0,w5,w1,w2,w3],[w303,w4,w0,w5,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 619) (nx := stop_x_7) (decHints stop_P 18604 [0x1b23239c1dfa2323,0x1e2881e20220a21b,0xb1df6224b1121b1b,0x2a300300cc4220,0xa0a1e25a650ba9ba,0xa2040fa2020026a0,0x1e261e26a6abba5b,0xad221b0e2681df,0xe24b21210e2001e2,0xe0cc41e2db1df61,0xabba5ba240f2a00a,0x605b05b1e01e26a6,0x202021e02200e60,0xe262e21e62020202,0x1b1e2881e2022092,0x2df923238823231b,0x2982df6224b11258,0x9603030909009c42,0xa240fa20202002,0xb91e2969695b9bb,0xf2956959eb9b990b,0x1e200dc0e262e231,0xe20c2df0e280e200,0xec2df61e2bb21210,0x90909094e09c41e2,0xf0e21e0220696090,0xbb20202020202040,0x1f296969bb5b9e0f,0xe01e262e21e61e2c,0xb00885e0331e0aa1,0x2b07b00b09b01b1,0x6b45b115b4e0cb4c,0x6b1e0cbcb22cb46b,0xdf2c1e00c1e06b00,0xb00885e0331e0112,0x2b07b00b09b01b1,0xe041f0060df00cb7,0x91f46b6b45b115b3,0xb006b00cb0091f22,0x20020023320c1e06,0xb1127202203000e3,0x1b881b271e242620,0x2272e257654b7eb7,0x1e272276226abba,0x2202e202f32df202,0xe260e2bb21210e28,0xa6abba4b1e84e240,0x867e89e283e2a0e6,0x2df20208e21e63e2,0x210e282202e202e3,0x84e240e260e2bb21,0x3e2f0f23e61ebb1e,0xe6282e2867e8be28,0x2b00e3b13b166e21,0xe3b00e1013b3b03b,0x1fb7e13b2e12b2b8,0xe0bfb3e0b3e1eb5e,0x4bdb4bfb4bbe1eb5,0xe2ebdbebdbeb4beb,0x2ad01e21b0e24b0,0x2101f91dfe91df22,0xe2121101e10c1df1,0xe1cc41e2eb1df61,0x1e21e62e14b11e4b,0xe11e23e61e14b2e1,0x20dc03e22e12116d,0x2881e20110c32df9,0xcb1e2881e21b1b1e,0x2a82df62212482df,0xb4bcb5b4b119c42,0x4b1e16614b9b0b9b,0x4b1e21e63e14b14b,0x2611e256652e13b1,0x2df2202dc01e20e1,0xe202e101d32df93,0x61e2121fb2df0e28,0x5c4e19c41e2fc2df,0x23e61e18c15bcb5b,0xe61e18cae14b111e,0xe22e121161e11e21,0x33c0e340e38b3e31,0x336f2b332b335d0e,0xbae32b33fb0e350e,0x98b96b2b2e32b332,0x1e2b0b6b1e0b8b8b,0x2b90b90b8b6b8b6b,0xb0b3e2b9fb90c1e,0x9f3e31e2b0e0bdb,0xe30b0e32b3340e3,0xe350e346f2b330b,0x1e32b3e32b7e3dcf,0xb1e0b61f3c93c96b,0xb90b0c6bcb6b1e2,0xb1e2b9cb90c1e2b9,0xb0e32b2e31e2b1e0,0xb0e30b0e36b0e36,0x6b0e350e364f2b33,0xe32b2e32b3e343e3,0xb40b46b6b46b941,0xb2b490b90b6462e4,0xe0b42b2b49690c42,0x80e32b2e32b42b41,0xe03b0e310e31b0e3,0x40e0306b0e320e30,0x32b030332b030303,0x706b706b70030303,0xb497977070404070,0xe0b42b2b49797472,0x9c477b0072b42b41,0x470b2df478b11744,0xe476e4770e462278,0x1e477447b760e473,0xb70e536070637747,0x617163b71b787871,0xb6b727720e40e23b,0x541e546b7b6b7b77,0x4227272672672522,0x44c78b7252522422,0x25545bb545225455,0x304300e354224452,0x49f5d0e30fcf3c0e,0x56f4330b3300b330,0x33ccf60e30550e30,0x2b2e30e06e30334,0x404040404044044,0xe496961e490b90b4,0xe3acf3e31e41e0b1,0xb0e30b0e32b3340,0x4f0e350e366f2b33,0x9a1e32b7e32b3e35,0xb1e2b1e0b5da938f,0x1e2b9a9a0c6ba1f6,0x1e2b1e0b1e2b9a9a,0xe33c0e340e37c3e3,0xe376f2b332b337c0,0xb3e32b7e37c0e350,0xcf43f948f96b1e32,0xb6b1e2b0b6b1e0b8,0xc1e2b90b90b0c6bf,0xb7c0b0b3e2b9fb90,0xe319f3e31e2b0e0,0xb0e35d0e33c0e34,0xe353386f5330b0e3,0x330f52e32b3e32b2,0x8f35f973f961e353,0xe590b90b5e51e0b5,0xe3252df301e304f,0xe310e31b0e380e30,0xe32b2e35335333b0,0xe353e330f53e32b3,0xe0b81f72f912f960,0x304fe590b90b5e51,0xb333bbe32b4e352e,0x340e38b0e32b2e32,0x1e32b335d0e33c0e,0xe350e341e336f2b,0x1e0b8b8b98b96bfb,0x8b6b8b6b1e2b0b6b,0x9fb90c1e2b90b90b,0x2b0e0bdb0b0b3e2b,0xb044040342b4301e,0xb0b0b6b0b6b0b6b0,0x44060b60b0e00b6,0x4f5d0e40b9f3c0e4,0x4400e400e40db443,0xb2e4044044064405,0x9ba3f0b404040400,0xb3e41e61e40bdb9b,0x2bdb3a1e4660b660,0xca5b0b8b0b2ba30b,0xbfb0b0ea1e0ba0b3,0xa4dbdba8bdb4afb0,0xdbdb4adbdb9b0b0b,0xdb5a5dbdba4dbdba,0x8b0b8ba5b8b8bafb,0x8b5b1edb0bdb9b9b,0xb3c0bdb9b0ba8b5b,0xb0bfbafbadbadba0,0xedb9b0b9b0b9b0b9,0xb2b9b30b2bdb30b1,0xb7c0b7c0b60b8b0,0x9b8bdb462e59b51e,0xdb9b3cdbdb9b46db,0x50b542e541e55ddb,0x69b60b8b8b68b8b6,0xb9b9b0b8b6e50b6,0xbde352e36e50bae5,0x40e342f4e32b3e31,0xe30b0e30b0e32b33,0xe350e341e346f2b1,0xe0ba2fa93c9a16f0,0xa9a0c6bcb6b1e2b1,0xe0b1e2b9a9a1e2b9,0x4040342b4301e2b1,0x9690e06b96b2e904,0x40db4409c3c1e406,0x54400e400e400b4,0x4040403c2e40644,0x961e495b98b40404,0x2b9391e41e61e496,0xb2e90b90b92b939,0xb490b90b9ec0e0b9,0xbdb0b940b0b929f0,0x989fb0f0b0b490e0,0xb5950b0b9540e0b,0xbb3f3c93c98b06f,0x8bfb8bdb8b8bdb1e,0xb0b3c0b0b90b0b6d,0xb5e0b9fb9cb9cb9d,0x32b92b383fbdbfbd,0x81b294c255882b39,0x952255a4b9eb91b8,0x8f03392b092b0933,0x4f5940b99b95509e,0x2e96901f95a54552,0x3f93e5cd5a55c9fb,0x92b9392b9390e5ac,0xcd55c9fb2e96901f,0x5463c939f3c492e5,0xb3cdb9dbfb0b90e,0xc5541e599f53c545,0x6fb6d3f3c93c9653,0x3c2e59fb93c5e55c,0x33030103033ee5,0xe00e313e30300e3,0xb0336b0332b301e3,0xb00330b0330b0336,0x3350334003364f2,0xb00b06b6b06b906b,0x490b90b606040400,0x42b2b49690c42b2b,0x2b31b32b42b41e0b,0x70441b1b2b3a32ba,0xa886b886b1b1ba07,0x272f004b114b1b1b,0x3a2b0a2b0a33a6b2,0x4a7b40ba9ba009a3,0xa05daa46ba40c55a,0xba43f6ba0a2faa6b,0xb0a6a75f40aa04a8,0x6b41da5baa022fa6,0xf0e6b1bac3fa6a4a,0x1e6b000e41ba62,0xe04b6b16b16b4b6b,0xda6b6b262681f6b0,0x22f6b65fa6b06b05,0xa6a4a6b41da5ba6b,0xf6b406b06b040b2f,0x446b08b6b6b0e3,0xe60f3f6b400ad6b,0x6040406b06b06b0,0x4645b661d46b6b46,0x6b42ba35d2b6b3a6,0xa61f3c6b6b5da46b,0x5f0ea6b8b6b43f6b,0xb0ba0e40e3c6b663,0xcc3d440b5ddbadb8,0x5f5d5a565da44cca,0xc44c2f3c32f3c44d,0x5da6462e48b48b43,0x3d44b3f3c8ba8b8b,0x3c6a665da44ccacc,0x8b6643f48b8b4d3f,0x6b46b28f6b5d6464,0xad6b6b8b6b8cf46b,0xcc2f32f6b6658fcc,0x4cccc404f8b8b5d9,0x2e48b48b488f665d,0x8b6698f48b8b4646,0xb30b2b0b30b6464,0xb5b7e0b40b0b42b,0x8b0e0b8b0e0bdb3e,0xe0b440b0b8b0b2e4,0xb48b8b48b0b50b50,0x2e40b440b0b448b8,0x66d48b8b41e0b646,0x4641e0b40b0b45c6,0x2b72b323222b3736,0x110c70c6b7077044,0x366b56b0e255006b,0x9a553362b062b063,0x40045540b9b60ba9,0xb6b0c6b0c6b0c466,0x661e54000f5046b8,0x362b636445b55050,0xc6b0c6b0c46642b6,0x6b3e500f56b8b6b0,0xb0e63c0e65d60e5,0x3e41e5440b6db0e6,0x44553e4646466466,0x1e545546d8b8b6d5,0x5445448b2e54554,0x334330300e351e3,0x304302b2e30e06e3,0xc8f5d0e30c9f3c0e,0xf40e300b3300b330,0x6330533040e3056,0x404040404044044,0xe496961e490b90b4,0x89e382e31e41e0b1,0x340e3e5f4e32b7e3,0x1e30b0e30b0e32b3,0xe350e341e366f2b,0x1e0b5da985f9ab8f,0xa9a0c6ba1f6b1e2b,0xe0b1e2b9a9a1e2b9,0x3e31de312e31e2b1,0x3c0e340e37c4e32b,0x6f2b1e32b337c0e3,0xb7c0e350e3541e37,0x1e0be3f43f995f96,0xc6bfb6b1e2b0b6b,0x9fb90c1e2b90b90b,0x2b0e0b7c0b0b3e2b,0x32b3e327e352e31e,0xe3bcf4e320e352e,0xb0e35d0e33c0e34,0x41e386f51e30b0e3,0xbf3f75f9d2f96533,0x6fe590b90b5e51e0,0xa32ba2b31b327720,0xbeb4b1b880e1b2b3,0xa3a0ca652255a4be,0xc1ea2ba03a32ba03,0xb5f03e5a5a5a0ca0,0x540ba9ba55aa5fa0,0x1b9077044a1e5a45,0x3931b1b98898891b,0xb1192b92b383882b,0xf99496b46b229004,0x936b903c996b9085,0x96b92b903932b903,0x6b96940dc6b046b,0xb95c00aa22fa6b0a,0xb9969a5f46b9495,0x7b9954997c9b990b,0x6b000e49550c482f,0x9898902f9006b96b,0xe06b6b1916b8c96b,0x406b6b292612f90,0xc96b0d8f9406b06b,0xb08b96b095f96b03,0xd2f9400dc6b00446,0x6b022f0e6b06960,0x9f8f5c606040406b,0x483f6b96b4945f5b,0x665c46b6b4969c5f,0x40342b43064645b,0xe01e6ba6b6ba044,0xdb440cccc1e401e6,0x4400e400e400b440,0x400e403c4464405,0x48ba5ba404040404,0x1e41e61e46a6a1e,0x40d1f4342b42b43,0x401e0b0e07e0b044,0xe40be0df3c0e404,0xecf1e400b449cf5d,0x60e40550e4051e40,0xe400b1e40440a8f,0xb8b1e0b40404040,0xe462e0b3e41e61e4,0x6b044040342b4301,0xc0e404401e50e05e,0x44014f5d0e40d9f3,0x40a9f1e400b440db,0x404044044054451e,0xb5b8b0e4050e4040,0x41e51e41e51e48b5,0xa30b2b0b3a1e0b1e,0xb0ea1e0ba0b0ba2b,0xba40b59f0b4a1e0,0xf1e0b5da8bf5f3ca,0xfb8bdb8b8bdb0ba3,0xb4a0e0bdb0ba6d8b,0x50b0ba40b0ba21f0,0xba0b3c0b78f0b5a,0xb3cafbadba3da0e,0xc01f6fbdbfbdb5e,0xcba2ba30c2b0c3a6,0x2e5a56d0cfb0ca0c,0xfcba5da4679fcb4a,0xa8e56d6fb65da644,0x5450bcbdbadbfb0b,0x7e5cbafba53c542e,0xb938f9496b49e53c,0xb9392b9396b93c96,0x9699cdc6b6b96b92,0xf3c32f3c443c446b,0xe48b48b43ccc3cc2,0xe8b9f5f3c0e46462,0xb449ccb3c9443c90,0xf0b0e3c90e6944fc,0xb968fdb3c8bdb926,0xf9c3ccb3c9543c40,0x3c9565969fcb4493,0x64648b665c48b8b4,0x2b0b30b2b0b36e0b,0x74f5c62e50b51e0b,0xbfb0b40b98f43f6,0xb0e0b5e50b63e0b4,0x2e549e53e0bfb0bf,0xb6b41e50b8e50b54,0xb32e0b6b0b6b0b40,0xb0e9b2b6b30b2b9,0x48b8b48b8b46b0b6,0xb6462e42e0b440b4,0xbdb9b5ddb0b9b9b0,0x6fb4dbdb43cdbdb9,0xb60b40b9b1e4fb6,0xfbdb440edb9b449b,0x98b96464db9b5656,0x92b9390b90b2e95b,0x5bfb9fb90e9b2b93,0xb9b9b0b8b8b98b9,0x1edb8bdb49db94db,0x9b0b3c0b8b5b8b5b,0x9db9db0b0b90b9db,0x9b0bdbdb9b9fb9fb,0x94db9b0b9b0b9b0b,0x95db59fbdb490edb,0xc6b25f46b6b42edb,0xdc6b6b8b6b48f6b3,0x2fcc32f6b6673f9c,0xdf6462e48b48b4c,0x3c55f8b8bae0df9e,0xce0df492f9c3c9c4,0xb6674f48b8b43c66,0x22b3e2550e264648,0x2e25221e58e2ebbe,0x2b7b2b7b2e2425e5,0xbbb02fe22b7b2b7b,0x1e0aa1e05e2bb8b8,0x9b01b1b00885e033,0xb51dfcb002b00b0,0x17b4e07ba51df0c0,0xb6c227b42b2b45b1,0x2b0cb2b2e02b1e07,0x20b61df6c20207b,0x1b22881e292a2882,0xe250e2524b2eb21b,0x26c07b007b861df0,0xb11bb220022fe0df,0x2252e25526c4554b,0x212df7b1e02e26c,0x1b1b00885e0331e,0xf02df6c00700b09b,0x7b4e07be02df0c00,0x6c227b42b2b45b11,0x6c2b2e02b007b00,0xe0642df7b1e07b2b,0xdf92e020e0300331,0xb09b0822dfa00032,0x2d22df2005200500,0x4cf7b1e0e9f07b00,0x5545b117bf50df7b,0x253e0200507b2e04,0x20220c2a0e22b250,0xb1b2020372dfcb20,0xb2eb21b1b2288221,0xb272df0e250e2524,0x1f0dfcb205507b07,0xbb11bb1e253e2020,0x31b226c1e26c4554,0x3a1ba1bc31df7ba3,0x3b2b2b0a8b03000e,0xaeba2ba3b3ba0e1a,0xe87b1b47742b4b0c,0x42b2b42b2b1b1ba0,0x2e2b4b7b2bfb557b,0x2ba2b6b4ba8b2b7b,0x44bdb2b2bafb2b,0x41b41b441df44b,0xb3b74404400b000b,0xb4622644b3b11713,0x41b1b40e81e47b42,0x4b4e46b4b6452e47,0x11b664466444b477,0x1b4b1b051dfdb4b1,0xb8b10b9b9b0b114b,0x22554b3b113b5514,0xb1b47747b2b2b7b5,0x4554551b1b4b0e8d,0xb58b5664b8b0e54b,0x7331b0e54b1e54,0x407703000e37001b,0x440c2272b70b1174,0xb44b76b71b881b77,0xb2b42b746b557472,0x71b764774772b2b7,0x2d1df77221b2271b,0xd1174407700c007,0xb73e1df570e20e57,0x1b1b70e871b55672,0x5477550e45546767,0xe48b0e5457454,0x30041b41b902df4a,0x4a0b11a440440300,0xb1b40e81e474622a,0x42b6452e44b4db41,0x31ba644a0e42b62e,0x3a1ba1b742df7ba3,0xa550a322df03000e,0xdf5a2520e5a0ba9b,0xe87b1b477455c22,0x5544b7bdb4b1b1ba,0x2b2e57b2b2b652b4,0x46b006b3e5a5a0af,0x41b41b452df4cb00,0x6c8b118b440440e0,0xe84e47b2b452254,0x452e44b4db41b1b4,0xb00755446c0e450e,0x71b3b113b4407700,0x192df77111b1171b,0xdb2b777bfb227db7,0x1b81b0e744b477db,0xfb47b70e47647748,0x2df1b01b00e1b755,0x48041b1b9c1b04f1,0xe88c1b11b10e1b8,0x45c2df1b21b20e1b,0x9ca4a8ba4b1e8477,0x481b8a6a0af49c6b,0x5e844e87472e4747,0x648b664b44b8b485,0x437b07b07b37b64,0x8111e8041b7b1bcb,0xcb17b18b3b7b8480,0xcb26261af7b0e83b,0x7b1e847b6b4392df,0xf7b9c7b9c46b7b6b,0xe86b667b493f9c82,0x4f2f448b48b4d6f2,0x867e842e864649c4,0x69c48b666c47b7b4,0x6b06b02f7cfc6f64,0x1f9ccb04e12dfcb0,0xb8c001df848041be,0xafcb0e88ccb18b18,0xb6b44c2dfcb26262,0xc46b8b6b94f1e846,0x492f9c83f6b9c6b9,0x48b48d6f86b66e2f,0x864649c44e6f448b,0xaf48b8b4866e844e,0x601df6469c48b663,0xe3b3e16b2e3b13b1,0xfe162e3b0e1db2,0x49b0b9b0b4e15114,0xe61e4be160b60b3e,0x3bdbfb4b883b1e41,0xb4c29aa9884b3b4b,0x22554b551b881b24,0x510d2d10b2b2b0b5,0x543b3b4b0e1fb3b5,0x4b664b50f0e54b45,0x2e4b1b4b1e54b1e5,0x18b4b04b00e4b1b,0x6264b4b1e14102e1,0xb3e14b11e4b8b4b2,0x5e14b664b44b4b44,0x6b661d48b6b8b6b4,0x73b6464166e14ce1,0xcdb7db223b2263b,0x1474c8b701108b00,0x2b0b8b58b0e2550e,0x62e160d64b150b2b,0x152e1551145543b1,0x110900944153e141,0xb884b884b1b1b4b0,0xb884b3b4b3b1b1b4,0x24b0e14db8b4b883,0x2b0b4b50f6b4b8b2,0x14b4b1e18b8b2b0b,0xf664b44b8b45e14b,0x47b7b42e13b14b50,0xb8c4b61e140d550d,0xb02e1018b8b04b06,0x1418b8b84b88b8c4,0xe18b8b26268c4b1e,0x6b41e16b50f6b5c1,0xb116b665c48b6b8b,0xf48b8b41e18cce14,0x64166e14150f66f6,0x137b09b09b37b64,0xdb87b8db1b7b02e1,0x626fb7b2e102e11b,0x9b7b9b7b1e1dbdb2,0x67b4db7bdb9b41e1,0xfb47b7b408fe19b6,0xbfb646db47e1fb66,0x2e10134b09b09b34,0xb24b20e4b8e15e80,0x9b7b1e11e81e1db4,0x9b7b9b7b9bdb7bdb,0xb7bdb7e17e804fe1,0x35aaab5a533ab7bd,0xb881b07b4c03000e,0xb0e2b7b0b9b9b0b1,0x7b2b2b27b8af22b7,0x2b87f2b7b40d7bdb,0x2e2b7bab22ab542b,0x7b2b4afcb2b2b30f,0x88ab2b2b7b2b2b7b,0x885ff0dfcbab5fb5,0x1b881b14c4c19aa9,0x7bdbdbebeb3b113b,0xbdb2cb9af27b2b2b,0xb621df7bcb4fbcbd,0xabcb252fbab54fb7,0xcbfbfbb4ffb6d67f,0xbdbfbdbcbbbbb07f,0x533abebdbebdbebe,0x7703000e3500ab00,0x244220b110b79970,0xb7b6b7b6b7b2b2b2,0xb721df2b7b46b7b6,0xbab7b2526ab542b2,0xf2b2b7b2b22b2b26,0x242b7b22662b2b30,0xffdab5651b1bab24,0x77060072f51b596,0x1b1b68868861b1b6,0xb2b2b7b44226114b,0xd40ddbdb0d226cb7,0xb22ab5466821df6f,0x37f68d6b4af6bfda,0xbfd226203fcb6266,0xbb6226466407f8b8,0x6f0df0e61b624246,0x60266060681f61b6,0xe26616164b6021e,0xf6211df6b6bfd0e4,0x7f645af8b8bfd603,0xb17f266262266462,0x6647f653f646b8b6,0x4224226262622664,0x446226646bb641e2,0xab1153b3bab240e2,0x7700b000b53b511,0xb44223b113b74c67,0xcb8b0d6db7b2b2b7,0xab5466bb68b4228b,0xdb21e6c4f66dab22,0x533ab24246eb2262,0xe35f1f7bab57b,0xb9b0b1b881b07703,0xaf22b7b0e2b7b0b9,0xd7bdb7b2b2b27ba,0xab542b2bcaf2b7b4,0xf0e2b7b2b2bab22,0x7b7b2bfd57f2b2b3,0xb533ab2b2b7b2b2b,0x3000e359b9bab59,0xe17b3ba99a07bfb,0x2b7b0e2b7b3b3b7b,0x2b7c7bcb7b27b7c2,0x2b2ba21df2b7b42b,0xb7cab7b2527bab54,0x2b2b30f0e2b7b2b2,0x2b7b2b6b6b17f7af,0x2b7b2b0c0c0e2b7b,0x1bab17710baa0b2b,0x1b571f0dab5fb51b,0xbeb3b113b1b881b5,0xb6d2b7b2b7bdbdbe,0x321df2fbfbf21dff,0xbbbbfb0dfdd4f0d2,0x1df7b0d4fbcbdbdb,0xfbab22ab54fb7bb2,0xdbebdbebebcbdbdb,0x61b1b607709009eb,0xafcbab1b1b688688,0x6114b56588ab8851,0xb7b6bcb6b57f4422,0x26266faf6dd2b7b2,0xbd4f1e2cb603fcb6,0xdcb62264664cb8b8,0x46cbfbdbcbdbbaf0,0x77fabcb4c6f6cb65,0x5e524246bbab5262,0xe5253b4e53b3e5bb,0x2b7b2b7b2b7b2b65,0x7b2b2b7b2b7b2b7b,0xbbb6bbbb61e52b2b,0xb267b26eb66db66b,0x7bebebdbdbeb1e5e,0x6525525ebbe5eb7b,0x21e60266060612f,0x6168c0e686862af6,0x6af26620e40e2661,0x46b8b6b7af6bcb6b,0xe622664660bf6dd6,0xe2422422626203f0,0xa4f8b8bd21dfdaf1,0xeaf64601df0e64cb,0x46226646bb646622,0x64e530fae5240e24,0xfb647f37f60bffaf,0xf1e530f2b2b6c4f6,0x2b30fb4ffbfbf21d,0x2b30f30f1e530f2b,0x7e530f2e530ffb2b,0x18f2552526e52552,0xf231df18f2bf21bf,0x522518febeb3bf18,0x31df2b31dfa31df2,0xf1e2bb2eb2631df5,0x225331dfebeb931d,0x3c61df9938352255,0x881b29bb29988939,0x3ab22959fb5aa1b,0x90e193b9909bb030,0x9bbaa2b97b2b3b3b,0xbbbb9eb99fb4baa9,0x1e30eebfbeba9aeb,0xe3fb332b3e326e35,0xfb333bbe3bb3e323,0xbbbbb9bb95b2b2e3,0xb2b7b7b2b0beb1e0,0x92b90b90beb5beb5,0xb2b2b9eb9eb2b7b,0xe0beb0b0b2b2b0b,0x2a4b7b2b2b7b2b2b,0x3472dfaeb31b3277,0xfb5aa1b880e1ba3a,0x3030caab22ab5eb,0xba0bb0aeb0c1ea4b,0xba0e1a3baaeb4bab,0xaeba9a2ba7b2b3b3,0x98b42b94bebeb4ba,0x2b2b1b1b90e891b4,0x938388939342b2b4,0xb992bfb559092df9,0xb6b8b92b903032e2,0x90e2ba2b2b8b0906,0x913b13b93b2b2bfb,0xe39eb90ca2bfbdb1,0xe380e300e3bb301,0x3fb0e350e300e31b,0x3bb3310e300e340e,0x94beb5e3fb333b9e,0xb3beb1e3bbb4b9bb,0xbeb5beb5bbb7b7b5,0xb94b94b94b94b1e3,0xbeb7beb0e3beb3e3,0x885e0331e0aa1e07,0x2b07b00b01b1b00,0xe10b3b4e00b0c0cb,0x20b40b6b43b3b0b0,0xb2e00b3e00b5bf2,0x20209b0b0b9b9b0b,0xa2882020d61df11f,0xeb21b1b22881e292,0x2200b000b1e25262,0xb3b11f0e1eb3b220,0x266eb11f24b46643,0x660e24beb11f4b2e,0x31e0412df0b1e022,0xb0701b1b00885e03,0x74e00b0c02d02b07,0x40b6b43b11713b3b,0xb1e00b0013f220b,0x9b0b0b9b770b2e0,0x70df002b02fe03b0,0x3b9b2e3b4e011e02,0x6b9e09b5e3b9b3b,0xeb4b6b4b6b4b01fe,0xdf0b1e01e6b11f4b,0x20e0300331e0842,0x722dfa00132df92e,0xb2e02202050600b0,0xb13b3b0b4b0b11f0,0xb0b4e040b643b110,0x9b0b0b3e02000b0e,0x80e13b6e126220b6,0x9b73b4bf1e3bde18,0xba3f0b97f9b0b70b,0x3b05fe19b0b9b0b9,0xe31df5e3b141df3b,0xdb11f7eb7db711f7,0x20220c2a2fbdbeb,0x1b1b2020572df4b2,0x5262721b1b228822,0x66eb4b00b00b1e2,0x713b3b7224b3e202,0xe27724b46643b11,0x123e13bce122664b,0xeb1e3b9b0b9b0b4e,0xfe11e2660b660b3b,0x1e21e63beb1e3b02,0x41e20e10e3b63b3b,0x41b1b40e81e4942b,0xd40808840401e4db,0x446b6b6454f82df3,0xf40404b2e400b00b,0xb44660e44b44db11,0x4661db13b13b11f3,0x7e2dfec4e062264b,0xe09b00bd2dfa1e0,0x9e060e058e040e04,0xe41e9b97f9b9e09b,0x3e63e03e41e61e01,0xba3313e062e4040,0x3000e3a1a1942df,0x22a5a7b590ea0a5b,0xb1b881b1771a0bab,0xbaadb0bfb0b3b113,0xa5ba0baa0ba0baa0,0xa0aebfb0b0ea9b0b,0xdba4a9b2ea00ea5b,0x5a52ea0a00ea40ea,0x9b5b9b0ea5baafba,0x3ea1e5b1ea1edb1e,0x1e9b3ea1e9b9ea9b,0xfe13eafb2edbadba,0x7cc41df9bdb1e808,0xe19beb9b7bf9b68f,0x87e1fbdbebdb5e8b,0xfd41df5b8b1e89e1,0x5bbb5ba7f5b55f45,0xf8bbb8b5e85e1811,0xe30b1a1aa9b331a4,0x1b881b09b5b03000,0x1e0b2b9b7b2b0b9b,0xe10b3b9b0b10b5b1,0x20b50b7c53b3b0b0,0xb5b0b9b9b0e0bab2,0xb0b9b0b5b5b9b0b5,0x3b11b11b1b3b1810,0xab1b2abbb29aa988,0xab1e5221b1bab0e8,0x21abbb10bab9b0b5,0xe53b3bab0e1ab3b2,0xbab522bbbb0e5ab1,0xb9b331252ab252a,0xe30b10b1512df,0xb0b9b1b881b07703,0xb5b11e0b2b9b7b2,0xb7c53b113b9b0b1,0xb0b0b9b0bab220b5,0xb5b5b9b0b4b5b0b9,0x3b2b3b3310b0b9b0,0xb02b0ab0e33b001,0xe522a99a0ab5b033,0x8f0b10b5b12250b1,0x3b0b0e10b3b4b0b0,0xe50b0b2250b1e53b,0xabab5225b5b0b220,0x720caaab552520b5,0xb3b181883b11b127,0x221b1bab0e8ab0e1,0x55ab0b9b0b5ab1e5,0x5224bbbab1bb15ab,0xb3bab0e1ab3b22ab,0x52abab2255ab1e53,0xb4db8b492b2b9552,0x54551b1bdb0e8db1,0xddb18188db1db145,0xb9b0b0e54bd82df3,0x58b18b1668b8b9b0,0x13b6c3b2e54b558b,0x2254b1e54b1db13b,0xa9b069b9b5b9b065,0x2e541e5a0e9bec9b,0x9b59b9b09b00e9b4,0x69b665b5b65b5b65,0xb2e59b69b61e59b6,0xb5e51e9b1e51e9b5,0x9b4e59b4e59b53e9,0xb7f9b8bf06fe11e5,0x222e5be15224e59b,0x270c0071b2752255,0xfbb70e177228e1df,0x72e1df2747641e1d,0x72727273e270e272,0xe02abab6e2660e2,0x10e80088a8001b88,0x20e840e8a0e8a818,0x1b0e81b1e01ba828,0xa2faa0a0a0a1e09e,0xb06b04b05b00a0a0,0xb6b4b5b4b4c04c06,0x6b951df6b5b4b5b4,0x7a7a32322a3734af,0x6c40d110c0e07707,0xc0c3003ab22ab40c,0xb0b9b9b0b1b881b4,0xc6c7007002b7b7b2,0xb5b5b0c00c04c4c0,0xe0303a0a1e00c6b6,0x2ab46b6b45b115b6,0x1e06b1e00c1e0ab2,0xb00b09b01b1b0088,0x77000c0e00c02b07,0x30b33b113b0e0770,0x40b7c4a9ba31311a,0xb37007a72df220b,0x5b5b0b9b2b9b0303,0x81b81b0e0b00b0,0x9bcb9b0c2b7b9b2b,0xb42d117b0e077077,0x44a373a7a34342b2,0x32b2b70076c227b,0x4c0e2b02b06b6b03,0x9b0b2b7b81b81b6b,0xb7b6b7b6b009b0b,0xb3b2b2b10b5b12b,0x342b2b43b3b0b0e1,0x50ba9ba31311a30b,0xb5b03032e2b0b6c5,0xb5b09b02b7b9b0b5,0xb0e2b0b2b2b81b81,0xb9b0c7b2b0b2b0b9,0xd114c0e0770779bc,0x4c3cb224c44ccb42,0xb7007a4ca32322a3,0x4c2b4c03034c3cbc,0xb81b0e0c00c0cb0e,0xb9b0b4c0b5b5b81,0xb4c2b6b6bb7f4c9b,0x231df4c7b2b7b2,0x3b9b0b10b5b10b0b,0xcb220b50bcb53b11,0xba9ba31311a30b3,0x3030b9b0b0b9b0e,0x81b81b5b09b01e5b,0x9b2b9b0b9b1e0b9b,0x2df22b7b0b0b7b2b,0xd7bdb7b2b2b27b65,0x7b3cb227b42b2b47,0xe2b7ba7ba32322a3,0x7b0951dfcb03032,0x9b0b9b0b81b81b4c,0xe32b2b7b2b7b0e2b,0x50e300e300e3a301,0xe3a0e33b0e310e3,0xe31b6e380e300e34,0xbc51df1b1ba5e3a3,0xccb7b7bcb1e0b0e1,0xc5e0b9e1b0ccbcb0,0xe3a301e37bcb7b0,0xe300e310e300e30,0xe320e340e3a0e38,0x333b2e31b5e3a33a,0x1be51df1b1ba5e3a,0xb7b5b3b4bf1e3b0e,0x1b0c5bd51df5b7c7,0xe07b7c7b0c5e3b9e,0x94e0331e0a42df91,0x202050600b09b0dc,0x81b1e0f51df09002,0x92e049644b1191b8,0x9c2e026a1e020090,0x40e05b0e09b0e09c,0xa3e060e058e040e0,0xa1e01e45ba5bade0,0x40401e63e01e46a6,0x80800e80e13e062e,0xe818102e101191df,0x2820e840e85b1df0,0xb4e1811e1b1b1df8,0x1d061dfa8b5e15e1,0xb02fe1abba1dab3f,0x822bb87807f8bbb8,0xc000ccc1df74c22,0x70e10117e1df14c0,0x4c0e2bbab44c6c41,0x1b1eb9aa9fd1dfab,0x1db4cbbdb1e11b88,0x2e1711eb0e16d7d1,0xdf14c07b007b8b8b,0x7b4c4170e10110d2,0x4c848448b7bfa2df,0x24c448b8782a2df7,0xdb2e1a9a98b8b6c2,0x81b81b0e1714cdb1,0xf004c4cebeb8b5e1,0xcfb417110110312d,0x2dfeb4c0e2ebeb44,0xb4c22822eb8eb867,0xa0beb9fbfb872dfe,0xeb1e14c11c0feba9,0xe181b81b0e17eb1,0xfebdbeb8b2e13beb,0x1331dfebfbdbebb0,0xb2bbbb27b2b2b7b1,0xbeb47b7b4ebcbdbd,0xeb8772dfebcb0e2e,0x72dfebcb22822eb8,0xeb1bbbba9a9fbfb9,0x1b81bdbebdbcbbb1,0xbebdbebdb13b13b8,0xd2dfac00bdbdbebf,0xb0ea0e9b05bec0b7,0xb4dbec0bb0fcb40,0xbec0bc0f2c0a0aec,0xc2cadd2dfcb50b5f,0xb9b9b0b061dfa5be,0xb5baa5bdb5b8bdb0,0xbaa9b9baa7d5bfb5,0xb2ca2c2eadba2ca9,0xf9baaed0b9b0b9b0,0xdb0e0b9b0b9b0bc0,0xf7db4ffbdbfbb0f,0x8009338ac0ffbac,0xf7903390e090e390,0x40b119220097381d,0x1b881baa2277497b,0xab229596c54b9eb9,0x7274c996c9bb2aa2,0x2091df80800e81e2,0x81810e80288fbf80,0x8840e86b1df0e84b,0x1b1e26e1b0e82e1b,0x1dfa6abba4b24ca2,0x22561dfad3fc3f66,0xb61e262624b2bb2a,0xb86226bb224b64bb,0xb3b3b4b11811bb83,0xb7fc1df74c00b000,0x4c7d43b113b2210b,0xb881beb4b9aa9774,0xdab22ab54bbb5221,0x7274b24b24bbb5c7,0xb1b21b0021128282,0x228e1df2ab00c00a,0x274554bb11ab2210,0xb0e280e21b0e2a29,0x3e2550e25252ab2a,0x2df2900225ab1e27,0xf2903003002828d0,0x40b119220022702d,0x1b22881e2922a496,0xa1e252624b2eb21b,0x93380e2a1e2960e2,0x2d03000e398989b9,0xb3b3b90e193b9909,0xb294c299aa2b97b2,0xb229596c5aa1b881,0x1f4b4b996ca94baa,0x384b0c6c4b4ba9a1,0x90e31b0081b2b1b3,0x209422df033902b0,0xc0e25a1e50b99b92,0xb91b1b90e891b294,0xe59eb225a1e54b9e,0x55252a561df9a220,0x52df20d0020b000b,0xc42df20d0e028287,0xb4b0e1bb3b220022,0x9cd2a224b46643b3,0x1e266bb4b2461df2,0xdf6224b21b1b2288,0xdf0e250e25522a61,0xe20e4b224b0e2761,0x1b0020c00ab22660,0x2df2ab0e028281b2,0x54bb11ab220022e4,0x881e25529a22ab45,0x52524b2eb21b1b22,0xbab9b0b0e2ab5e2,0x111b83b8221abbb1,0xe1ab3b1b3b1b118,0xa9a95ab1e53b3bab,0x1b22ab2eb24bbb55,0x252ab81bab1b8ab8,0xb55ab2255ab1e50e,0xb113b2207700b000,0xeb4c11811eb8eb83,0x9a97744cfb4f62df,0xe4b24b2bbbbfbfba,0xeb50e272781b81b0,0x7b007bab22ab5fb,0x4c2210671d2df74c,0xdf74c84845542d11,0x9a90e574468785a2,0x781b81b2e525266a,0x252264beb65bb252,0x1bbbb10b2b2b0b52,0x43b3b6c0e1eb3b55,0x6c11811eb8eb8455,0xa9a90e54b172dfeb,0xbbb2eb25bb66bbbb,0xb3e54b2e54b81b81,0x55252961df5eb554,0x506ec2c9d2dfec06,0xec9b2c9bfbec2c0e,0xa0aec2c42e545ed,0xdfa6ec2ca5a5cd2c,0xdaa61e57d6fb6661,0x1ea1e52ca2ca1e5c,0x5cdfbaacd7d6e5a5,0xa30b1e5cd4e5cd3e,0xdff61df0ab30b0a0,0x11b0bb651dfabd52,0xb13b83b11b81b21b,0xb792dffc4ab83b13,0xba0b0e1b4fb71fa,0x71dfa0b1e3b1e1ba,0xb1ba0ba0ba78f0b2,0xdf1e3b0e1b171df1,0xbabfbbb6cbb3be31,0xbe61dfabeb071dfe,0xabebebab7e3bbe1,0x112e79e1df27220e,0x33202020e04764bb,0x27272727272722,0xb2202022660cbb22,0xe380e360f2e32aba,0xf0e33b0e310e31b0,0x20e031e040e3a92d,0xf030330b030303,0xbf70bbf700303033,0x797202070707070a,0xb222e0b922797979,0x31b0ab6b226bab0,0x881e01b1b5e0381e,0xe0207070401010e0,0x477b41e10e073073,0xf7006b016e00c227,0x6b41e107700100c7,0xe080e01b04c22747,0x6b0e040e010e016,0x71df4e020e0abf0e,0x27476b41e10c7f0b,0x6b2e018e0c71df2,0xe71df006b5e014e,0x21e032062245e10e,0x704010107074e03,0x727023025e020e02,0xe06014e027241e12,0x31b3770e24110020,0x1b881b01b0373070,0xab227576c54b7eb7,0x700ca0ca03032a72,0x477b40b117220e70,0x1e01b1b2e0722797,0xe0381e031b1e088,0x377e020707040101,0x70c7f71e09013e0,0xb17922747941e10,0xb447220c47b742e1,0x44b96b91b881b2b2,0x9038308039342b2b,0xb92b42b2b46b5590,0x7070906b903032b2,0xb690e4747f71df9,0x7071e09220c77191,0xe020e02070401010,0x206015e0321e0321,0x21e07e71df75e03,0x242e10b20e172272,0xa22001bf26222b24,0x9654b9eb91b881b2,0x203230203231e25,0x220303969bb22a2,0x1210b290e2769202,0x7b6b7b22b1e26224,0x42b2b46b7b6b7b6b,0x230203236b27b2e2,0xb2b7b2b222b20203,0xb922720202203032,0x4e00e22b0e241210,0xe010e010e080e01b,0xe0bbf0e06b0e040,0x2e015e0081df7e02,0x81df19e0c7f4e06b,0x22281df46b741e11,0x30e039e062245e17,0x30e030e030e030e0,0x35e036e030e030e0,0x41e104fe030032e0,0x62245e19220c47b9,0x30e030e030e039e0,0x30e030e030e030e0,0x30e030e030e038e0,0x30e030e030e030e0,0x24b44b941e102fe0,0x3031e062245e192,0xd1f33e2df030303,0x1010101101100303,0x4b481df42e101010,0x2245e1461df224b4,0xe030e030e039e06,0xe030e030e030e03,0xfe032e035e036e03,0xb221b41b1b41e105,0xc00782762245e11,0x64bb11722ae1df27,0x73e2727ed1df2747,0x2660e272727270e2,0x83e21b21b2abab6e,0x641e100170c00782,0x2007ed1df272e247,0x10e2881e21b1b212,0x6604c070027241e,0x42e10200e10cbf71,0x2e21b224111e2476,0x2e1cbf1881df0078,0xabf2981df2e24764,0x60e2426e121221e0,0x200e60401014e022,0x1001010110110020,0x1b0e01e2428e1002,0x2df1b1b01b0e01b,0x4ba0080ea00ce1bc,0x4a62f0ea40ea1a1a,0xa00aa2a2ac81dfa,0xa0aa0a04ba0b71df,0xa0a0d81dfa065fa,0x81df06b06b04b05b,0xb6b4b5b4b881df0e,0x6bf81df6b5b4b5b4,0xb1ba4b4b1ba211df,0xe14b14ba04b0a4b4,0x14ba4ba4ba4ba4b3,0xb4b44b2e01e1000e,0x4b24b20e4b40e4b5,0xb5b06b000e13e05b,0x10e05b05b0e3f6,0xb5e14b1101010101,0xa331b17f6bbb6b14,0xa1ba1bb42df222df,0xa009a33a02b0a0e3,0x2ab22a5a7b50ba9b,0x8891df1b1ba07702,0x4b114b1b1ba881c8,0xa2200472ffa1df4,0xbf0022075fabba0a,0xdfa1da5baa0ebfad,0xb6b561df22a6ac91,0xba8a1df591df1ba6,0xdfa0ad0ac81df1c1,0xda5badcebfdbfd81,0x91df22a6aa91dfa1,0xea1df791df000e26,0x5b15b4b1c00abf1c,0xb1dfb91df464b1d1,0x20e021e04681f1c9,0x6bad060bb5bbb05b,0xb05b0e00e20e0f3f,0xb61d5b6202060605,0xe1b66b226b65b22b,0x5e1b2e11b2e11b11,0x871df4b0a4b4b1e1,0x4c1dfa8b1e14b10a,0xe101abba1da04f1d,0x1df4b44b11bee100,0xb24b20e4b40e4bab,0x14b114b1e1781df4,0xf3e1b5af8bbb8b1e,0x1b0e27e1b0e2b52d,0xdfb81df2c71dfa22,0xa771df671df0ac81,0x2f5c1dfa6abba4b0,0xf02a22691dfa88fb,0x28451df02fbf9a1d,0xba1df2262624b2bb,0xbb1bb4b4b981df22,0xb1dfaa1df464b4b1,0x60e1b466f0dff9fb,0x76226bb224b64bbb,0xdf4741e100177b00,0x481b41b8484e40b2,0x700e406b0762278,0x4140100e100cf710,0x81b41b8484e42e17,0x77224003e1622784,0x641e10017b02df00,0xb21ba52df272e247,0x6604c07718283e21,0xa20203a1df21a1df,0x2010171e101cf710,0xb21b1e247641e121,0x2e14b20e18283e21,0x531df2622cc2424,0xbb0e2cb7b2b2b7b0,0x21b1e24664bbdbdb,0xfc52df270f3e21b,0xa1df666b951df6b7,0x2022d7fcb220206,0x1e24664bb8b8bbb2,0x1214b8283e21b21b,0xb1e01b1b0e260e24,0x2df1b445e1c02df1,0xb1e21b1b441b1b6c,0x10c7f0a010b52df1,0x101008800291df8,0x20dbf032f6be7f04,0xcf1100e100e100,0xbf1101cf11015f11,0xe8485e12b1df181c,0x81e23b1df0e8d6f0,0x14b11e4b62245e18,0xe14b4b1b0e4b1b4b,0x14b224b64b4b64b2,0xe104bbb4b00e4b1e,0xb698f1d7c1df5b61,0x12ee100e1015b22b,0x28e1464b4bbb4b46,0xb6c2df3e1b622611,0x1b2e41b1b41b41e1,0xba4b46ba40e1b61b,0x1df3d4cc6bcca4a8,0x91df0a62f20f0a39,0xb1df444b48b4a6aa,0xd0488b1df04cc44f,0xb4b44b8b46464cc3,0xb664b18b4b4b18b4,0x3d27f646cc40e1b8,0xdf5f0df26267b1df,0x42e10cf16b0076f0,0x7441b483e4fb1df4,0xe40401011e0622,0x1100206006b40044,0x6104114100100110,0x20e42240e002fe10,0x41e1b0e81e1b641e,0xb51b1b848441b1b4,0x4a8ba4b46ba41b51,0x8491df84cc6bcca,0x48b4a6ac91df00e8,0x64cc800e8081e44b,0xe8184b844b8b464,0x8646481b88b664b1,0xb001b882828cb1df,0x221b41b1b42e1811,0xc6bcc0401011e01b,0x10101010020ad0c,0x1b21e1b62246e101,0x3e21b20e1b63e1b2,0xe6a6abba4b2e21b,0x200e2020a1df2e2a,0xb2e21e62200e20ce,0x262e242e210e2124,0xe11cf1e81df0070e,0x1b2ba1df2e247642,0xe71df0010fbf2e2,0xf2020200e6040101,0x22004a1df22a1d,0x110610110110ad2,0x1df29e1211210010,0xe2cc242e2425e14b,0x21e1b0e0631df262,0x1b4e20e1b63e1b28,0x2a0e6a6abba4b2e2,0xae200e2025a1df2e,0x24b2e21e62200e20,0xe262e242e210e21,0xd7f2f81df6b6b70f,0x2e24664bb8b8bbb2,0xbbb1e2da1df2e21b,0x1df2e241e646b8b6,0xe20ae200e2027a,0xe2124b2e2466422,0xe11e1b1e263e2421,0x114b1e86e1b111b0,0xfac2f22ff7fa15fa,0x4b7e81188a40faeb,0xd7f15f14b14b14b1,0xea0e09caa03f15f,0x44aacca44ed0ea9b,0xd2dfa5a52ea1e0aa,0xb0a00f7fae7fa008,0x60a0e0a040405b05,0x4061df0ea5b0ea60,0x2ea1e0aa44aacca4,0xa48b5b4661df0ea6,0xacca5b66a0faa00a,0xf0aa0aa37f646cc4,0x4c1dfa5ba9cf7fe7,0xc1dfa6aa00a4acc4,0xe0ad040405b05b05,0xd5b48b5b46060ad0,0x5b667c1dfad5b00a,0xd47f646cc4adcc6b,0x101b001b0ad60ada,0x221b41b1b41e101e,0xbc1df0401011e01b,0x10020ac1df014f6b,0x62246e1010101010,0xb41e101e101b001b,0x1011e01b221b41b1,0xb09cf0bdc1df040,0xe101010101010020,0xbdb4b92b2b962246,0xb3b44b7b0e41b881,0x4b18b1883b1813b4,0x4b8b00b00b0e8b55,0xe474770704b44b4,0x4c220d7713b13b66,0xbec0b5b5ba0b0e9b,0x48b0b5b5b440e0a5,0xed0b5b5b1e05b0b4,0xb05b5b05b5b50b56,0x409b009b9b005b5,0x40b9b9b0b6062e04,0xd667d5b005b48b8b,0xb9b005b0b40b9b47,0x68b40e0b9b0b60b5,0x3705b605b5bc4f64,0x11cc1e8320f0706b,0x3b2d1718b3b703e8,0xd1df7041b71b3d14,0x4152dfbd1df27267,0x1e84f71df779d1df,0xc6bcc6b46b8b6b2d,0xcc5e86b66ad1df4c,0x74744cc4cc447474,0xd48b8b4865e842e8,0x727233764648b662,0xb773000e32571df7,0xb77b70b79b71b881,0xd1170e07700c7002,0xc0770ab227476c40,0x6b5b5b0c070770c6,0x329b9b729b23376b,0xc2e1a99a1eb3000e,0x11002b7b7b2b3b10,0xc5b40070c5b70110,0x5bab5b0e25bab40,0x10eb0e0110c5b011,0x13326b6b10c1e16b,0xa22332020233e012,0x20025252ab20b292,0xc710229e1df2ab02,0x4554bb11ab7ab4,0x2022022055ebeb22,0xb7170b7a725ab220,0x1b2651df772721b1,0xb73b172e11b881b2,0x6d7d00c0711db7b,0x476c4171e173e101,0xe1e61dfab70e277,0xb1b1e27278b8b117,0x80e21b0208821211,0xc070e252527270e2,0x2120ae1df7205500,0x71e274554bb1176e,0x1b1b212200725ab2,0x81e21b1b1e2881e2,0xc070027241e10e28,0xbf71010660700c04,0x47641e100102071c,0x6742e10e1df171e2,0x924112e22e1df274,0x1b60e861b5592b2b,0xf4c745546db64b1b,0x5442628872827d1d,0x45470706600c00c5,0x514c10d550e47455,0x524e1df54c44758b,0x1b2121321e032522,0x250e2425e12280e2,0x504010100c074e02,0x10110110020200e,0x542e100210010101,0xbbf2e2427e11e245,0x280e21b2121221e0,0xf4e02260e2425e12,0xe6040101070dd1d,0x101010cbf1102020,0x15e1df1100210010,0x11e26e1df246741e,0xc0e6a60e51e2427e,0x544669b0e6ed6a6e,0x1e0661e000f6441e,0x3e04040606066066,0x5547d5b5b7d50055,0x45541e500f0000f4,0xb2e500f5b0000f5b,0x5445f4f54400f555,0x2020232055000f0e,0x23b20281e2112e23,0x210e250e240e2121,0xbebebbb1e81e202e,0xe2eb3e2884e23e5b,0x36e21e53e2855e8a,0x280e21b1e2320202,0x50e210e212123b0e,0x4c6b71e202e21202,0xe241e546beb6bbb7,0x24554bb7eb76e25d,0xb1e242e245541e,0x12551df24b011020,0x100b00b1e026241e,0xa8f0bee1df04010,0x2e10101010110110,0xe0321e144bde1df4,0xe21b2001e100321,0xe02260e2425e1228,0xb604010100b00b4,0x10110e022000b206,0x1001100101010101,0x61df2e24b246643e,0x21e03262e2429e17,0x280e21b2001e1003,0xb4e02260e2425e12,0x200e604010101b01,0x101010110110020,0x241b1b42e1001001,0xf301e2427e11e21b,0x2df92e020e030060,0xb00b0122dfa0023,0x33032e0320205060,0xb313fe1df31f1df,0x3030e031e04363,0x60b0e00f1df9003,0x30a90300383a2620,0xe32b2205a959a9a3,0xb1e3a0e3fe1df370,0x3a33d33f1df30b30,0x99aa933a33a3a33a,0xab09b3320f20f9aa,0x9b9bab5b9b0ab330,0xb1b9b8ab89b1bab0,0xab1e3b13b19b3b03,0xb1e349b9bab7c9b4,0x33b3b39b39b39b39,0x339b7c39b9b33b3b,0x5b4b0e5b4bab339b,0x5bab1e5b3b9b1e3b,0x4b7c4b1e3b5bab0e,0x9b4e3bab4bebabfb,0x7cabeb7cebab1e3b,0x2df0ab330a0a33,0xf1df571dfabe52df,0xb1b1b81b21b01b0f,0x4ab3b0b1ab10d3b0,0x34fcf1fabc92dffc,0x3a3a31b31b3a3a1e,0x1ba33a33ab8f3cda,0x2df0b0e1b202df1b,0xbfc6c6cfc0b13f10,0xc0bbe1bab91f91fa,0xcabab0b0d0bfc0b6,0xe101e103003abfcf,0x1e01b221b41b1b41,0x3030c8f3ad030303,0x46e1010101010100,0x1e100331e033622,0x2425e12280e21b20,0x30303034e02260e,0x110033033063603,0x1001001010101011,0xe2427e11e246642e,0x3302300e3050e301,0x3306303300b30330,0x303323300e302330,0x20220221e00e368e,0x90b90b2020202020,0xb0b0b2b1e22b692b,0x20202272e22b2e22,0x221b1b2020b72dfa,0x624b2eb21b1b2288,0x26a03030e2a1e252,0x4a640b11a2e20202,0xb40e81e42b4a1e2a,0x40401e44b4db41b1,0x6454602df9408088,0x40442b903032e42b,0xe4a449d1df94040,0xe39226a41910b69,0xb0e380e300332300,0xe360e33b0e310e31,0x303020010e31e040,0x330336030303030,0x202020220220203,0x2969690b90b20202,0xe31e262e21e0b1e,0xe3111e34e0338300,0x340e3a0e33b0e310,0x33030a00a0e320e,0x3a03a030331b0030,0xc02df1b0a0303303,0xb07b00b00b01b1b0,0xb9e1b0c0b02df06,0xc1e00c7b6b7b6b5e,0x15b6e0303362df00,0xab22ab46b6b45b1,0x6b000c0e03002b0e,0xb09b01b1b00881e0,0xc0e0702b07b00,0x33b113b0e07700b7,0x4cf1df7731311737,0x770102df227477c,0xe700b0770b9b0303,0xc77b72b0081b81b0,0x70e07702b7791f70,0xdf77343472b42d11,0x706c2274473736a2,0x2b07703032b2b07,0xb2b7b81b81b6b1e7,0xb0b76b76b009b770,0xb113b2b2b10b5b12,0x42b2b1b2df2b0b43,0x9b0b313110b30b35,0xb2b2b6c550bef1df,0xb0b4b5b03030e2b0,0xb81b81b70702b7b9,0xb2b0b9b0e2b0b2b2,0x4c79b6c9b0c7b2b0,0x170010772d2df770,0x391f22747a1f42d1,0x302df7732322737,0x7030373a1f60f077,0x1b0e700c06c0e72b,0xb770b70b5b5b81b8,0x772b72b6b6b8bf79,0xb5b10b0b002bf77b,0xb7c53b113b9b0b10,0x110b30b30d220b50,0x9b0b402df9b0b313,0x4b5b03030b9b1e0b,0x9b81b81b70705b5b,0x2b9b2b9b0b9b1e0b,0x462df22b7b0b0b7b,0x47d7bdb7b2b2b27b,0xb37b3fc227b42b2b,0xb502df7b7b323227,0x2df03030e2b7b2b2,0xb81b81b707070f01,0xb2b7b0e2b9b0b9b0,0x1bdc1b000e82b2b7,0xc1b11b10e1b2e01b,0x40e1b7c2df1b41b8,0x202df1b21b20e1b,0xdc0909090080081e,0x7081b80909085f9,0x5b4bbe8707070707,0xdf6b5b4b5b4b6b4b,0x2df301e357f6b012,0xe300e380e300e356,0x3e92df0e33b0e310,0xcd331b0e300e340e,0xe8cd5e3cd6e382e3,0xb7b01f1e0b091df2,0xe80c91f91f0c01f7,0x1e37b6c7b0c5e0b9,0x310e300e3662df30,0xf0e31b0e300e300e,0xf0e320e340e3f92d,0x5e382e3c0f33df1d,0x2e8c0f5e3c0f333b,0xc7b7b5b1e3b191df,0xb9e80c5b312df5b7,0x39e07b7c7b0c5e3,0x30e030e030e030e,0x39e030e030e030e,0x1fe032e032e032e,0x62245e18222e81e1,0x11e300331b3000e3,0xe33b0e310e32e01,0xe320e340e30a2df,0x8003030dc00af1df,0x3033dc0303030033,0x291df80880dc0303,0x2df06b07b00b00b0,0x7b6b5e0b9e80c0a1,0x1b9dc2c000e87b6b,0x98c2c1915b8c92e0,0x946b02f98c2df2c4,0xf1df2c2922c712df,0xe80e0081df0dc00b,0xd8f9dc090909000,0x91df8dc090912df9,0xf06b06b05b05b082,0xb6bbe8dd1df0b12d,0xf6b5b5c5b5c6b5c5,0x90110116af6bc12d,0x31b1b98898891b1b,0xb4009b9938388939,0x30309095b229495,0xa14ba101095b0110,0xb94b94b94b1e11e0,0x2b7b92b2e13b1994,0x10114b114b9eb90c,0xb2b7b40077b5b701,0x39b79b343442b2b5,0x1105b227b449b37,0xb010e01103032b2b,0x2e12b9a9a1fb2b12,0xb7b6b006c3e13b7b,0xb881b494c42b97b6,0x2b2b2df2b942b2b1,0xb99383889393542b,0x30e2b92b2b7c5599,0xb2d0906b4b4b9030,0xb2b2b4b90e2ba2b2,0x2b4b7c1913b13b93,0x5b70110119eb90ca,0x25beb4fb5b40074c,0x23229b3eb30e5b0e,0x3fb5b01109b5b9b3,0xfb00112b5b0303eb,0x16b9a9aeb1eb0101,0xb6b2e13beb11eb1e,0xfeb7b2b7b2beb2b6,0xb881b29bb299003b,0x393eb22959fb5aa1,0xba94ba9b99323229,0x90eb4b4b903039f,0xeb4b0e9a4ba4b9bb,0xb2b92b13b13b4beb,0xb7b27bbb22b7baa7,0xb42b2b42b2b7c7bc,0x37b37ceb7b0e27b7,0xb2b9b7b9b323229b,0xbbbbb03030e2b7b2,0xb2b9a9abb07b06b6,0xb13b13b7b3bebeb2,0x2b2b7b2b7b0e2b17,0x19b5e3b9b3e3b4e1,0xb0b9b0b9b0b2e13b,0xb0b9b0b9b7c0b9b9,0xb10110ee10110119,0x10c4beb4bdb4b7c4,0x2e12b10cdbebdb1e,0x98c9001e1001e13b,0x95b5b490e05b9898,0xb5b2925b8c946b8c,0x9000e10e09091e05,0x4b110909095f95b0,0xc110101010100100,0xd12df994f96b1e18,0xb6b18c5e16b19bb9,0xe31301e37af6bb,0xe310e31b0e380e3,0xe300e340e39b0e30,0xb5e39b2e317e33b0,0xb90c97b9db06fe19,0x7bdb7bdb10b5e19e,0xe300e300e31301e3,0x3a0e300e310e31b0,0x312e3a0e320e340e,0xe14e3a2e31331b2e,0xdb7bdb5e15e1b06f,0xe030e030e039e07b,0xe030e030e030e030,0x105fe032e03de030,0x45e19220c47b941e,0x622]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=[[w140,w4,w0,w5,w1,w2,w3],[w304,w4,w0,w5,w1,w2,w3],[w306,w4,w0,w5,w1,w2,w3],[w186,w4,w0,w5,w1,w2,w3],[w310,w4,w0,w5,w1,w2,w3],[w311,w4,w0,w5,w1,w2,w3],[w187,w4,w0,w5,w1,w2,w3],[w312,w4,w0,w5,w1,w2,w3],[w10,w4,w50,w0,w5,w1,w2,w3],[w10,w4,w47,w0,w5,w1,w2,w3],[w10,w4,w0,w13,w5,w1,w2,w3],[w10,w4,w0,w27,w5,w1,w2,w3],[w10,w4,w0,w5,w118,w1,w2,w3],[w10,w4,w0,w5,w6,w1,w2,w3],[w10,w4,w0,w5,w1,w39,w2,w3],[w10,w4,w0,w5,w1,w37,w2,w3],[w10,w4,w0,w5,w1,w2,w29,w3],[w10,w4,w0,w5,w1,w2,w17,w3],[w10,w4,w0,w5,w1,w2,w31,w3],[w10,w4,w0,w5,w1,w2,w55,w3],[w10,w4,w0,w6,w1,w2,w3],[w59,w4,w0,w5,w1,w2,w3],[w59,w0,w5,w1,w2,w3],[w188,w4,w0,w5,w1,w2,w3],[w315,w4,w0,w5,w1,w2,w3],[w35,w4,w0,w5,w1,w2,w3],[w35,w0,w5,w1,w2,w3],[w189,w4,w0,w5,w1,w2,w3],[w316,w4,w0,w5,w1,w2,w3],[w110,w4,w0,w5,w1,w2,w3],[w4,w82,w0,w5,w1,w2,w31,w3],[w4,w47,w0,w27,w5,w1,w2,w3],[w4,w47,w0,w5,w1,w2,w31,w3],[w4,w0,w330,w5,w1,w2,w3],[w4,w0,w331,w5,w1,w2,w3],[w4,w0,w191,w5,w1,w2,w3],[w4,w0,w96,w5,w1,w2,w3],[w4,w0,w335,w5,w1,w2,w3],[w4,w0,w111,w5,w1,w2,w3],[w4,w0,w76,w5,w1,w2,w3],[w4,w0,w25,w5,w1,w2,w3],[w4,w0,w26,w5,w1,w2,w3],[w4,w0,w344,w5,w1,w2,w3],[w4,w0,w48,w5,w1,w2,w3],[w4,w0,w351,w5,w1,w2,w3],[w4,w0,w13,w5,w1,w2,w3],[w4,w0,w36,w5,w1,w2,w17,w3],[w4,w0,w36,w5,w1,w2,w3,w18],[w4,w0,w36,w5,w1,w2,w3,w28],[w4,w0,w36,w6,w1,w2,w3],[w4,w0,w115,w1,w2,w3],[w4,w0,w198,w1,w2,w3],[w4,w0,w27,w5,w1,w39,w2,w3],[w4,w0,w27,w5,w1,w2,w17,w3],[w4,w0,w27,w5,w1,w2,w55,w3],[w4,w0,w27,w6,w1,w2,w3],[w4,w0,w361,w1,w2,w3],[w4,w0,w5,w42,w1,w2,w3],[w4,w0,w5,w369,w1,w2,w3],[w4,w0,w5,w117,w1,w2,w3],[w4,w0,w5,w12,w2,w3],[w4,w0,w5,w77,w1,w2,w3],[w4,w0,w5,w15,w1,w2,w3],[w4,w0,w5,w43,w1,w2,w3],[w4,w0,w5,w6,w38,w1,w2,w3],[w4,w0,w5,w6,w1,w2,w17,w3],[w4,w0,w5,w6,w1,w2,w3,w18],[w4,w0,w5,w6,w1,w2,w3,w28],[w4,w0,w5,w38,w1,w2,w17,w3],[w4,w0,w5,w38,w1,w2,w31,w3],[w4,w0,w5,w120,w2,w3],[w4,w0,w5,w1,w383,w2,w3],[w4,w0,w5,w1,w385,w2,w3],[w4,w0,w5,w1,w388,w2,w3],[w4,w0,w5,w1,w391,w2,w3],[w4,w0,w5,w1,w392,w2,w3],[w4,w0,w5,w1,w39,w2,w31,w3],[w4,w0,w5,w1,w393,w2,w3],[w4,w0,w5,w1,w2,w205,w3],[w4,w0,w5,w1,w2,w394,w3],[w4,w0,w5,w1,w2,w395,w3],[w4,w0,w5,w1,w2,w396,w3],[w4,w0,w5,w1,w2,w397,w3],[w4,w0,w5,w1,w2,w149,w3],[w4,w0,w5,w1,w2,w399,w3],[w4,w0,w5,w1,w2,w78,w3],[w4,w0,w5,w1,w2,w85,w3],[w4,w0,w5,w1,w2,w86,w3],[w4,w0,w5,w1,w2,w150,w3],[w4,w0,w5,w1,w2,w54,w3],[w4,w0,w5,w1,w2,w44],[w4,w0,w5,w1,w2,w44,w3],[w4,w0,w5,w1,w2,w404,w3],[w4,w0,w5,w1,w2,w212,w3],[w4,w0,w5,w1,w2,w79,w3],[w4,w0,w5,w1,w2,w122,w3],[w4,w0,w5,w1,w2,w29,w3],[w4,w0,w5,w1,w2,w413,w3],[w4,w0,w5,w1,w2,w60,w3],[w4,w0,w5,w1,w2,w414,w3],[w4,w0,w5,w1,w2,w215,w3],[w4,w0,w5,w1,w2,w17,w220,w3],[w4,w0,w5,w1,w2,w64,w3],[w4,w0,w5,w1,w2,w124,w3],[w4,w0,w5,w1,w2,w216,w3],[w4,w0,w5,w1,w2,w154,w3],[w4,w0,w5,w1,w2,w430,w3],[w4,w0,w5,w1,w2,w155],[w4,w0,w5,w1,w2,w432],[w4,w0,w5,w1,w63,w3],[w4,w0,w5,w1,w121,w3],[w4,w0,w5,w1,w60,w3],[w4,w0,w362,w1,w2,w3],[w4,w0,w145,w1,w2,w3],[w4,w0,w116,w1,w2,w3],[w4,w0,w146,w1,w2,w3],[w4,w0,w12,w6,w1,w2,w3],[w4,w0,w12,w6,w2,w3],[w4,w0,w147,w1,w2,w3],[w4,w0,w15,w6,w1,w2,w3],[w4,w0,w98,w1,w2,w3],[w4,w0,w6,w38,w1,w2,w3],[w4,w0,w6,w1,w2,w17,w3],[w4,w0,w6,w1,w2,w3],[w4,w0,w6,w1,w2,w3,w18],[w4,w0,w6,w1,w2,w3,w28],[w50,w0,w5,w1,w2,w9,w3],[w82,w0,w5,w1,w2,w9,w3],[w47,w0,w5,w1,w2,w9,w3],[w0,w36,w5,w1,w2,w9,w3],[w0,w27,w5,w1,w2,w9,w3],[w0,w5,w6,w1,w2,w9,w3],[w0,w5,w38,w1,w2,w9,w3],[w0,w5,w1,w39,w2,w9,w3],[w0,w5,w1,w37,w2,w9,w3],[w0,w6,w1,w2,w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 619) (nx := stop_x_7) (decHints stop_P 10185 [0x380e3003313000e3,0x9b0e31e010e31b0e,0x1009b0e320e340e3,0x331030339b03030,0x109b030330339b03,0x1010101001001101,0x9eb90c97b96b2e10,0x301e37b6b7b6b5e1,0xe300e380e300e31,0xe340e39b0e300e31,0x312e383e39b0e320,0x15e804fe14e39b2e,0xb301e37bdb7bdb5e,0xe31b0e380e300e38,0xe300e310e350e300,0x3b9e32b33fb0e320,0xb98b94b2b5e32b33,0xb1e2b3b6b1e3b8b4,0xb1e2b1e3b8b6b8b6,0xb3b3b2b2e3b94b94,0x3a301e31e2b0e3bd,0x310e350e300e300e,0x20e300e380e33b0e,0xe32b3e31b6e3a0e3,0xb0e1bf12df1b1b4,0x1b0c6bcb6b1e2b1e,0xe01e2b1e0b1e2b9e,0xe030e030e030e039,0xe030e030e030e030,0xb41e105fe032e03d,0xb2245e19220c42b2,0x80e3003343000e32,0xe33b0e310e31b0e3,0x40060e320e31e010,0x3340303030303030,0x404404402b030330,0x90b90b4040404040,0xe41e0b1e496961e4,0x300e3962df301e31,0x3b0e310e300e380e,0xe320e300e31b0e3,0xe32b6e383e39f1df,0xe2b1e0b491df2e84,0xe2b9e80c6ba1f6b1,0x31301e31e2b1e0b1,0x10e31b0e380e300e,0xe300e33b0e300e3,0x32b2e317e39b0e32,0xeb90c1e2b06fe14e,0x21e2b10b5e12b19,0x303f52df0522df1e,0x44b114b1b881b4e0,0x1e0200605b6e0466,0x2050600b09b0ada,0x2b02b1e022600a02,0xe0f42df0ab1e0303,0xb11ab5cfab52fab1,0x1e03002b2e045545,0x632df92e0200505b,0x500b09b0ac1dfa00,0x3252ab0020e02050,0xb3734c31e01e300e,0xe30063a62df30b30,0x60f30b220300e321,0x2df9622df3303203,0x7b7b0b0b791df983,0x41df1e0ba99aabab,0x57b7b50b741df0b6,0x32770e26b6b0022b,0x1b01b0383882b31b,0xabebab1b1ba0e8ab,0xa32ba03225a1e54b,0x22df0a220e5eba03,0xba225aba922dfa0b,0xab5a2255a1e50ba9,0x3e31f1df34c0e355,0x72df30b30b31ba3a,0xe3d50df3a3cb3c,0x33cb33d50df30b03,0x33ec1df090891df9,0x590b90b9ab7b990b,0xdfa60df0222b57b9,0x973d2df79022a60,0xb1b98898891b1b91,0xf1df993838893931,0x49882df44b1194,0xb2b9030393090922,0xadbf0a002209dc9b,0xf9695b95c00aaebf,0xb0b9922922df90a,0xab957b9597bf9b99,0x226b6b95292a22df,0x3b113b70b4c70770,0xf9b0b313110b30b3,0xb220040bfb46f1d,0xb9b2b9b03030b30b,0xe0b00b05b5b02200,0x2ab57b9b5009a9a0,0x1b195b1996b6bab2,0x1193933b113b1b88,0x9aadb9fb94b99313,0x99ba99b030390b9b,0xe9a0ba5b0905b9a,0xebfb922ab57b95aa,0x72df363a62df3533,0x3e30b30b33f1df3c,0xe35332b2b3534535,0x32df335300e35501,0x9a9afc07b0b91df7,0xb52b552b55331e0b,0xd2df77b022052522,0xd117b77b4c710674,0x7a2df77b34345542,0x557b2b2200446373,0x6602202b2b030363,0xb0b57b9a9a2e5050,0x52526b56550060b9,0x1b90e891b494c41e,0x939345544b9db91b,0x952b7f1df9938388,0x2b0e503035592b2b,0x55ad1df090c91df9,0x5955a59b990b2e5a,0xb5b11e5252e22df,0xe10b3b4b0b3cf0b1,0xb30b345543b3b0b0,0xb8f1df9b0b313110,0x2b03550b2b2b0b52,0x5b5b2b0e5030b32b,0x9a9a5b09b057b60b,0xb552b550b3e50b55,0xe255252f22df59,0xb62df832df622df0,0xf1df0bbf95d2df,0xf1df98989712df91,0xf498c5c1915b8c95,0x4612f99c2df732d,0x90912df920e021e,0xf9dc090bb9bb09dc,0xfaddbf000e20e0d2,0x202060605b05b0eb,0x969a7f5b9332df5c,0x22432df532df9e2f,0x5b22bb65c5b69f0f,0x2df301e366b226b6,0x31b0e380e300e3c6,0x40e350e33b0e300e,0xe50df0e300e310e3,0xb0e3e50df0e320e3,0x350e33b0e33b0e34,0x2df9250e320e350e,0x3b23b2e91df4b293,0x222e51e3b1e25252,0xa32df352255223e5,0xb33b34b3b32df323,0x32df253235535533,0xb2f91df4b2d32dfc,0x51e3b1e252523b23,0xe352255223e5222e,0xb0e300e300e3a301,0xe350e33b0e310e31,0xe322e300e320e340,0xe322e352e3a331b2,0xb21b1b2f32df1b20,0x51e1b1e252520b20,0xe052255223e5222e,0xe030e030e030e039,0xe030e030e030e030,0x101fe032e032e03d,0x2245e1522545541e,0xe3003360f3000e35,0x3b0e310e31b0e380,0x32e010e340e350e3,0x3360f033203060f0,0x330b0330b03360f0,0x9050332033503350,0x2a1df1a1df0042df,0xb202050500b00b0,0xe5223e5222e590b9,0xdf323142df355220,0x30b30b32f1df3242,0xf342df2532355355,0x24a1df3a1df2442d,0xeb0b1e252520b2eb,0xe5223e5222e50beb,0x3d62df301e355220,0x310e300e380e300e,0x20e340e350e33b0e,0xb2e383322e300e3,0x828820e322e352e3,0x252520b20b25a1df,0x255222e58226e81e,0x80e300e31301e352,0xe300e310e31b0e3,0x2e300e320e340e35,0xe322e352e313e31,0x255e15222e504fe1,0xe3e62df301e352,0xe310e31b0e380e3,0xe320e300e350e33b,0x352e32b3e322e300,0xdf2542df920e322e,0x520b20b27a1df6a1,0x222e590b90b1e252,0x42b455220e5223e5,0x446b4b4481df492b,0xb1b40e81e400b00b,0x50e43b2df0e44b41,0xe1df3d4080884040,0xe4de1df6445544c,0x4b444b4b4040444b,0x3b13b4b3b44660e4,0xca262264b46618b1,0xe2ab5500c0ab20,0x8221b1b202088202,0x2524b2eb21b1b228,0x2020052dfab20225,0xe2ab4554bb11ab6e,0xb06b0e492b452ab1,0xdb41b1b40e81e406,0x40808840401e44b4,0x440404454cd1df3d,0x8b18b550e46c1e45,0x3303003052256c41,0x303030303003300,0x202200e303030535,0x2e20220202020202,0x23b21210e21b0e28,0xb710e21e040e250e,0x2e21e51e21e50b75,0xb1e1b02320236e25,0x21b1bbe23e5aeba4,0x10e21b22021100fe,0x20240e250e23b212,0x1e53e23e51e1b12e,0xb7023202321e15e2,0x2111e23e51e170b5,0xe129e10c1df4b4e1,0x1102e11b0e280e20,0x1e57e10140e250e2,0x2df47741e27e11e2,0xa4b1e1b0a3707380,0x22df49c6b9ca4a8b,0x49c1b1b40e1ba6a3,0x49c49c4474741e1b,0x404119c1b51b7474,0xb173b3bd42df4b0e,0x8cb87043b7116bf8,0xdf72627352dfcb14,0xb441b1b441e1b2d1,0x4b44b8b40e1b61b1,0x730b1e164648b66,0xb41e170b6b706b37,0x16b0b60b4db0bdb6,0x871b74e1dbde13b1,0xe101e1513b11b787,0xdb72627fbdb3e100,0x7e14c76747db41e1,0x3300330300306464,0x3a03030300300300,0x1e800e30303042f,0x707070707070a88,0x71a173ba11a0e82e,0xfa472f0dfaa74a3b,0xb0b9e8a72a27552d,0xf6b5b0b5b0b6b0b5,0xb10b1e18af6b652d,0xb1e11e805b370730,0xb5b29f0b7d2df5b0,0x1880e18115b0b5b0,0x17e1df5e10d2df9e,0x2a2df748b110be10,0x2df23f473f0df23f,0x3e1cc1df72bb2785,0x29af8bbb8b5e15e8,0x1b0a30c0a3ab20ca,0xc8d2dfa6a0ca4b1e,0x52df02a22abad5f0,0x2b52df1b28ab0289,0x2262624b2bb21b1b,0xe202ed1df22a52df,0xbb3bab111b1b81b0,0x2dffc4ab3b4b1ab1,0xe2ae1b4696fab4a,0xb22ab64bbb61b21b,0xf77702df2ab22aba,0xf37073a02df2381d,0xf62dbbbb2d1e8090,0xdf639fe8f9d2df90,0x21e820e890f22422,0xdf727c42df2fbf88,0xfe0df21d2df72fc1,0x28e1df0e2e42df27,0x3b2d11fbf0e80e20,0x5a2df7463b71bb17,0xb952df47a6f8f0df,0x681e26e81b702121,0x6226bb22bb62dbb,0x14fe06b2e05b04fe,0x3b0e010e01b0e08,0xb5b0b30040e06b0e,0xbab22ab66b6b60b5,0xb2abab220b60b6b0,0x330300306bab26,0x303030030030033,0xb00e303030e5f3dc,0x7070b01e1b0dc1b1,0x1f02d2df7070700b,0xf0b2e011dc0e1b74,0x41df5b173b3b062d,0xf6a2df746b3b7115,0xdf162df47bf0dfb6,0xb571df7251f27262,0xb5b0b6b0b5b0b9e1,0xaaf6b462df6b5b0,0x3030033003303003,0x307c39b030131030,0x11001101100e3030,0x71b7101010101100,0xe0113b13b11b7878,0xf9b477c9b9b749b2,0x71e19b729b27862d,0x6b5e14c7bb76b74c,0x33203002307c6bbb,0x30320033005142df,0xf360f030bb3bb030,0x62df700e303030bc,0x51df05d2df3d2dfb,0xb7070b0ea1df7f,0x42df07e9f04d2df7,0x87871b79e1df202f,0x173b3b762df0b1b7,0xf7463b711841df5b,0xf47df0df84f7a2d,0xc70b75b71e0122b6,0xb60b5b0b4c227674,0xb0766b226b65b220,0xe1010a770b8b8b07,0xdf7b74170e177175,0x2df77441b44775b2,0x16c2274471b71bba,0x13b70e181b81b70e,0xd51df077eb78b4e,0x10a7a770b70bfbfb,0x417117171e172e10,0x71dfeb70e27747fb,0xf77221b2271b71b0,0xe181b81b70e1371d,0x1f7dbeb8b2e13b70,0xb7b11931df7fb772,0x2a0ba0bfbfb2b7b2,0xbdb7171eb1ebb2bb,0xb22eb47b7b4ebcbd,0xd221b22eb1beb1be,0xcbdbdbeb471dfeb7,0x13b13beb3b81b81b,0xbebfbebdbebdb1eb,0x1df1b00e1b1e1dbd,0xdfa8b1e11e801be5,0x1abba5caf5f5cad2,0x1800fe181e100e10,0xb40e1bac2df1b41b,0x81171df1b21b20e1,0xf8bbb8b5e15e84e1,0x4010101b01b1e0d4,0x22df034f6bbd2df0,0x1010101101100207,0x1b41b1b42e101010,0x1b1e062245e11b22,0xcc6bcc04010101b0,0x110110020822df0,0x1b42e10101010101,0x62245e11b221b41b,0x70fbfba770c00b07,0x73b220e724b20e70,0x1171b71b3b3b70e1,0x47fb4161df77111b,0x522722781b81beb7,0x5507b07722ab5fb7,0x71706d2df770a776,0x42d117222e52520e,0x1bea2df77441b455,0x2581b81b574471b7,0xb52252267765bb72,0x1aeba0c552b0b2b0,0x725bb664bbb4b1bb,0xb3b4b0e14b3b5572,0xb114b1b4b1b45543,0xb54b361dfeb4b111,0xe54b554b0e581b81,0xe1b27725220e54b3,0xb1e801bc51df1b00,0xfa5fcd2dfa6abba4,0xf1b02a22922dfa44,0x7281b81b1b021c2d,0x1b10e1b4e2727272,0xbbc2df1b41b8c1b1,0x4bbb681e2be840e1,0x1b1e06226bb224b6,0x500e504010101b0,0x1010101011011002,0xe1522545542e1010,0xe8bb0b01f0b52245,0xe3b0ab30b00c30b1,0xb06f0bdd2df6c0b1,0x2e8ab0b0beb0b0bf,0xbb82dfcb0ab1b1df,0xcbb1e3bcc1dfab0b,0xeb672dfebabfbbb6,0x8182810e8fd1dfab,0x1b3b13b13b1b3bbe,0xf0dfab9a2dfcb4ab,0xfebab7e3b0e84fbf,0x81e067fabeb772d,0x401010032003208,0x110110020200e6,0x10101010110011,0x1e81e182e2821001,0x2260e2425e182e2,0x83a3a31e2427e10e,0xa3a3a30a330a3383,0xa2e8a33a33a16f3a,0xdf0baa0ac82dfa0a,0xcb6c6ccb0b5bfa72,0xe80822e8abcbcbab,0xdfa4a3ba1a1a3bab,0xb6c0b0e340eaaa2,0xcbcbabab0bcb0bcb,0xb1e3b1e810b9d1ab,0xb9d26f0bed2df9d0,0xb1df818819d0b9d0,0xbd1e72df13b13b12,0x10e80e1df1f72df1,0x82dfbd5e3b5e80e,0x730b1e1b1e1bafbd,0xfd2dfa0b1e10a370,0xb4e1a0ba0ba59f0b,0x3e1008fe11b111b1,0xb1101e1813b15e1b,0x101df23fba2df748,0x72bb27182df23f47,0xdf8bbb8b5e1651df,0x3ab1e820c01f2321,0xd0cbb0c0ab30c00c,0xb669f0c0e2df6c60,0x882ab31f22a22dfa,0xb021bcb023b1df82,0xf226262bb2bb21ba,0x810e82e1df22282d,0xb880e2826e801e21,0x4ab3bcb1ab1bb3ba,0xe8461afabda2dfcb,0x2abab22ab60dbb60,0x27a7277fab2382df,0xa37073812df1e1ba,0x5f1e2dfa6abba4b0,0x1b2a22b22dfa79fb,0x72724e1b21c2df1b,0xf271f0df26d2df72,0xb51bae1df0e2052d,0x6e1b01e211c2df11,0x3b3bd72df4b1b1e2,0xf7463b711e4fbb17,0x8cb47401dfcbea2d,0x224b64bbb6870212,0xb4b50f5b4b6226bb,0x2e2df09099b0b9b0,0x10104b14b4b1e15c,0x4b1b84b81b4b1b2e,0x64b50f61e184b81b,0x84b83b3b4bbb224b,0x13b14b83b8eb4bbb,0x2ab22ab56c50f52e,0x6b07121e144bbb41,0x10100700e40707b0,0x1741401011710cf7,0x1b41b8484e41e100,0xe1e72df176227848,0xb8481e4f2f471e42,0x3e172268481b41,0xa12df04c07177224,0x2020342df2966070,0x17711cf710110dc,0xe247641e10021201,0xdf178283e21b21b1,0x82df2746742e1f72,0x18283e21b21b2e22,0xc24242e1782df20e,0x12df00a31df26229,0x62b7b2b7b6bcb6b0,0xcb2d7fcb1e202096,0x64bb8b8bbb0e2020,0x8283e21b21b1e246,0xbdbbbdb082dfbbcb,0x2382df2cb4664bbe,0x8283e2682df2cb2e,0x7b0e260e241214b,0x101160b9b0b5507b,0xbb7155155e10fbbb,0x5bb41264b50f64c7,0xbeb7eb443b4455bb,0x4e13b62e14463b73,0x552b92b952250e12,0x4c44b50f9b0b9b0b,0xb81b2d150f1664b4,0x4e54b5581b4b1b84,0x3b884b3b4b3b4554,0xb4b3b54bebfb4b88,0x4b54b0e51fb13b13,0xf0b10be60df15225,0x24e51e3b4b0be60d,0x4b13c2df782df152,0x151513b13b14b1df,0x23e5222e51e3b212,0x11e1b1e152250e15,0xbadb0a3eb0a3ab1e,0xae1aebaabafb0cf,0xe1b20e1bbe100e1,0xbeb4ab00fe17e1b8,0xbdbab0e14dbfbabe,0xc00c1e0abdbdbe,0xe604003200320101,0x1010110110020200,0x100101011001100,0x2466482e21b22e10,0x2260e24200fe11e,0xb39b313131e2420e,0x30ab3309b3313139,0xb339b339bfb3fb9b,0x1babbe100e10ae1a,0xfbfbdb8ab1beb8eb,0x1eb5e1abebebabdb,0xbebeb4ab11eb6e10,0xbdbebab0e34dbfba,0xb1e19b0c9b0c1e1a,0xfb9b60ab3eb09b3a,0x10ae1ab22ab6fb0c,0xbeb8eb1babde100e,0xab22ab6fbfb68ab1,0xabebeb4ab7e104e1,0x1e1ab22ab0e146fb,0x370730b1e170b5b7,0xb6fb0bfb5b0b05b,0x5e1fb113bde15b22,0x7871b7871b71e1eb,0xe153b11eb227674c,0x47fbebeb7468e102,0x2b92b962261102e1,0xb48b8b00b00bdbdb,0x81b81b70700e4b44,0x13b13b44660e4747,0x1292df4cdb47b7b4,0xdb55fb1db188db18,0xe11e81e14c22fb77,0xbdb0ab34b09b3ab1,0xbeb9bab9bfb0cfb9,0x22e8be100e108e1a,0xbeb4b4ab00fe19e8,0xbdbebab0e144b4ba,0x1132b32b3113113a,0x36f2b332b2b33113,0x2bdb3352b02b332b,0x10ee12b2b32bfb30,0x7b1bdb1e2b7e100e,0xfbebebfb8db1b7b8,0x1fb7e1012b5e12b1,0x27bdbdbfb2e2b0e3,0x7b07b1e0fb7b2db,0x34003400e4040101,0x1010110110020600,0x1011001100100100,0x226841b484e42e10,0x20e42240e000fe16,0x7b1e11e1b1e1641e,0x37b0a37badb7bdba,0xe10ee1a7ba7b0a,0xe1b80e1b86e1b7e1,0xdb7bdb7bdb03fe11,0x8b0bfb7b2db27bdb,0x51e3b4b0b7c0b60b,0xb50ab30b0db30b3e,0x3b8b4b68b8b61e50,0x68bdb0ab1e53b61e,0xe51e3b8b2e5dbab0,0x58ab1b4b8db1bab1,0xb513e51541e53b3e,0x3b4e515251544e53,0x51e19b7b9b7b1e15,0xe509b37b09b37b3e,0xb1e57e100e10ee11,0x1e58db1b7b87b1bd,0x52526e51e1500fe1,0x2b38838832b32b35,0x46f2b332b2b332b3,0x2ba3352b02b332b,0x6b7c0ba2e82b32b3,0x1dfa00ea0a1e2b0b,0xe80ae86c6bcb6b0d,0xb1a3ba1a3ba1e2b5,0x7f2e2b0e37c0bcb0,0x1e0aa2a2a492dfa8,0x3400e40401010808,0x1101100206003400,0x11001001001010,0xe1822ce82e101011,0x41e20e42240e000f,0x1e3b1e88b0b7c0b6,0xb0f0b0bb0f7b0b0b,0x7b30b07b30b7b89f,0xb1df2e87c0bfb0b0,0x7bfa2df7bdb1e3b5,0xb2a2df7b08bb0fdb,0xc8bfb8b1d1dfcb07,0x4e3b1e810e81ae86,0x1e3b13b1b3b13b1b,0xdf7bdb7bb0fdb0e8,0x2fb27b592dfcb621,0x1e1ba0ca6ff0df7b,0xc0a3ab3e5a0ca4b,0x1b1b1e5c22df50a3,0x54b6fb60e1b5c2df,0x63a2df692df0ab1e,0x3e1df2e52d1dfab0,0xb583e52542e51e1b,0xb3b4b1fb3bab7e51,0x585258542e54b51a,0xe867b230df651b4e,0xf2e5230df7bfb7b1,0x37b07b37b599f524,0xb66b1df2e81e507b,0x5a2df7b061e57d6f,0x2ae81e53d1dfcb06,0xb17b3bcb1e5855e8,0x26e50e81e51fb3b7,0x4f2b4e05bbe05525,0x5b5b0b13fe053e06,0xc82e01b042b2b40b,0xe03b042b2b46c666,0xb2b40305b0b60b12,0x992df00721df2b42,0x7ba400521e0892df,0xbcca4a7ba4b1e1b4,0x7b0a37b0a37b4cc7,0x1b1b46c2df1b4a6a,0xc440b2df444b48b4,0xb646483d0487b04c,0x11b440e1b41b41e1,0x61b1b4840481b11b,0x7b3b4b44b7b40e1b,0x1b8b664b18b3b4b1,0xf3d821df646cc40e,0x1e096f7b2626b92d,0x1010a51df0e02df,0x22df0f4f6bf4f04,0x101010110110020,0x4f4ff4f43e105101,0x45e1261df22072df,0x10100c00c1e0622,0xf20032003200e504,0x110110e02200d22d,0x1002110010101010,0x5544e1005211001e,0xe2272df282e21b24,0x2e24202fe1861df2,0xb7b1e20e052e2425,0xe546b7b6b7b6b7b6,0x3fe20232023241,0x4bb8b8bbb5e200e2,0x5541e282e21b2455,0x2252e210e2123b24,0x1010e03e2115e24,0xf433403303030303,0x6300433540033056,0x10101101102b030,0x101100110010010,0x6226841b484e42e1,0x446422440e000fe1,0x1b1b32b32b3641e2,0xb2b332b32b31b1b3,0xb02b332b66f2b332,0xb2b32b302bec3352,0x7c0b0e1b7c2df1b1,0x2df7b06b1e2b0b6b,0x1f6b4d1df3d07b6a,0x81b01b8ae1b6c6ba,0xe2b1b2df2b2b1e1b,0xb13d3b0b17b3b0b0,0xaf2e2b0e37c0b7c0,0x7b23d27bd92df3dc,0x32b32b32b32b3f1f,0x32b2b333b3b33b3b,0x52b02b332b76f2b3,0xb4b2b32b302b9b33,0xb9b1e3b5b4b6b5b5,0x9b09b0e2b5b2b2b3,0xb5b6b5b6b5b9b00e,0xe2b2b2df2b2b1e3,0x4b89b1b9b89b1b9b,0x2e3b2b4e3b6c4bfb,0xb9b3b3b2b13b03b1,0xba21df2e2b0e30e3,0x9b9b29b29b1a2df9,0x32b32b32b2b32b63,0x53355332bfb32b2b,0x305533550533586f,0x9c2df882df655355,0x6fb0b9b1dffa1df6,0x67a2df7b061e50b,0xfbfb0b1e55d1dffc,0x1b7b87b1bfc1e50b,0xb0b17b3b0b5e58fc,0x52b6e50e31e51fb3,0x1b01b2e05255252b,0x4003400e40401010,0x101101100206003,0x110011001001001,0xb481e41b1e42e101,0xe000fe11b221b841,0xb1e0641e20e42240,0xdf40044010100b00,0x3400ecf40b44e2,0x200b00d1f4342b4,0x11001010110110,0x2e10101100110011,0x482e44b43b2df0e4,0xe002fe16226841b,0x42641e244641e244,0x4340434e45e6b24,0x24244244255226b5,0x40250e4024224224,0xe41e8b424254220e,0x5225841b41b48484,0x225143b413e48b44,0x1e4242400e210e45,0x44010107b07b1e05,0x3400340a9f46b440,0x1010110110020500,0x1011001100100100,0x25841b484e43e105,0x5422440e000fe152,0x7b4770e4541e244,0x84873e47cc76e407,0xdf78b477447b7644,0x4f2f70e417171e82,0xba0b722674741b7,0x21faa0b1e3b1e1ba,0xa30baa21f0b5e2df,0x1b1ba0ba0b0a30b0,0x1df1e3b0e1bac2df,0xb7b5b2df7bdb3b14,0x7bba2df7b08b21fd,0x6c8bfb8b6d1df3d0,0x1b81b11b81b18e1b,0x13b83b13b84e3b1e,0xb7b21fdb0e1b1e3b,0xb8a2df3db21df7bd,0xc01f671f7b2fb27,0xb3e50d0cfb0c1e86,0x22df50ab30c00c3a,0x6fb6cb1df2e81e5e,0x6ca2dfcb0ab1e50d,0x4e1df2e57d1dfab0,0xab1e58854e852ce8,0x42e51ab3bcb1fb3b,0xba7ba60e85e520e5,0xa37b3e5a7ba4b1e1,0x2df1b1b1e50a37b0,0x61e54b6fb60e1bbc,0xd1dffc06ea2df7b0,0x1e51b1e51e1b1e58,0xb17b3b4b7e585258,0x584e51b3e51fb3b4,0x9b0c9b0c1e185252,0xb3eb09b3ab3e51e1,0x10ee11e5f22df50a,0x8eb1bab1e59e100e,0x1961df2e58ab1beb,0x520e5451154e159e,0x7c0b60bbb0b0e15e,0x7b30b3e51e3b4b0b,0x6bbbb61e507b30b0,0x5bb553b61e3bbb4b,0xe5bbeb06eb7b060e,0xb87b1b4b1e51e3b1,0x511e53b5e58eb1b4,0x252514e53b5e5152,0xb51df0f02df1e015,0x205500e50401010,0x101010101101105,0x5e1522545542e101,0x100b00b1e0552254,0x20500e50401103b,0x1010101010110110,0x51e1522545542e10,0x3232b352241e1511,0x535532b32b32b32b,0x2df982df25532535,0xeb2db1df0b1df2ec,0xebeb0b1e252520b2,0x20e5223e5222e50b,0xdf0b20bf60df2552,0x224e51e3b4b0bf60,0xf4b2fc2dfa82df25,0xe252523b23b2eb1d,0x5223e5222e51e3b1,0x10100b00b1e05225,0xb063f0b6e2df040,0x101010110110020,0x44b4b2df42e10101,0x62245e1a61df224b,0xe504010108081e0,0x101011011002050,0x18222e82e1010101,0x10108081e052245e,0x32df09c6b9c040,0x1010101011011002,0x45e18222e82e1010,0x4010108081e0622,0x132df0b9f6b7e2df,0x101010110110020,0x8222e81e18110101,0x303031e062245e1,0x3030c9f3dc0303,0x101010101011011,0x62245e18222e82e1,0x51df5c05b8c4b1e1,0xb8c2e18c11e804b3,0xb9e0df5c8e2df5b8,0x100e1015bbb5b5c5,0xf8c44b1802fe181e,0xb8c4b48b8c4bcc2d,0x85e1851df8c24b2b,0x18c0e18c0e18c16e,0x1daf8bbb8b118c0e,0xc9bf9d8c1181df9d,0xf8f9e2df9dbd1e88,0xf9d332df9dae0df,0x1df88c17b2df19de,0x2df1bd18b2df182b,0x2df8c0e15e1df1ab,0xf8cbb2df8cbd8c9b,0xbdcb2dfbd5e8751d,0x10108081e0d21df,0xb0be0df0bae2df04,0x1010101101100200,0x222e81e181101010,0x81df10f262245e18,0xb0cb712df612df22,0x2df1e8010f151dfc,0x2df10f610fbbbbd1,0x532df6ce0dfc5fbe,0xb0210fc1f22432df,0x81b581df021c2dfc,0x6262bb2bb283b1df,0xe26e1df22db2df22,0xcb1bb1bb8c6b2df0,0x2afcbdc2dfcb468c,0xfbb6880e282ae846,0xeb2df26bb22bb6f6,0x10108081e0eaf62,0x2df0d9f6bce2df04,0x101011011002063,0x18222e82e1010101,0x50f5b5c1e162245e,0x4bbbbb05b8c4b5b,0x74f5cde2df5b61e1,0xe1014b115b22bb6,0xbbbbb8bb8c4bde10,0x63af50f61e18c184,0xbbbbb46121bb22bb,0x62261128e1468c4,0xe40401010706b1e,0x110206006b400440,0x41001001101100cf,0x18b2df0e10610411,0x41b481e4e6f1e41e,0x2240e000fe172268,0x108081e0641e20e4,0x20dc09c6b9c04010,0x1010101010108110,0x245e18222e81e181,0xb12df100d0f0062,0x20200e604010107,0x2200442df2042df2,0x1010101cf11dc200,0xf121121001001106,0xb2df246741e1ab2d,0x9e182e21c2df2e2d,0x242e2425e13c2df2,0x20e0b31df262e29c,0xbbb6bcb6bc12df1e,0x2df2e241e646b8b6,0xae2d7f2200e20254,0x8bcb2dfbb2200e20,0xeb2df24664bbbb8b,0x466482e22c2df2e2,0x3e24210e212bb2e2,0x9b0e0cca2e01e26,0x58e040e040e05b0e,0x41ea04fe0a0060e0,0xe63e01e41ea1e01e,0x2dfecae062e40401,0x5b00dc1dfa1e0ae,0x2e0541e04e2df41e,0x551e0be1df2e02b,0xde09b5e0ee1df61e,0x1e40b5b9b9bed0b,0xb660b3e03e41e61e,0xfecae062e4040660,0xe0bc1dfa1e0ce2d,0x40e040e05b0e09b,0x1e5b1e0502fe057e,0x53e01e41e51e01e4,0xfa0a3e052e40401e,0xeaad2df1ea0afd2d,0xdb0b97f9b9bed0b0,0xd5bfb5b1eadb5b8b,0x2df21faa4aec2ea7,0x2ea0a00ea541ea5e,0xdea9baa271dfa5a5,0xb9b0b3ea9b0b9b0b,0xdbfb21fdba0ba9b0,0xe2dfa04eaf21dffb,0xb60eacd2df1ea0a1,0xea4e51ea1e57d6f,0xea42e545ed0ea9b,0xea1e51ea5a5aa0a0,0x5a3e53ea1e5a3e51,0xae7fa00a001e5a4e,0x40405b05b00eaf7f,0xbad2dfa0e06062e0,0x9c2c44ec2c5ba5b5,0xfadca1e0dca449ca,0xed0eec2c6a66cd2d,0xf9bec5b9b5bed2df,0xcb9c2c44ec2cc41d,0xbdc2c1e0dc2c449c,0xb4ec2c56560e2dfc,0xdfdc5b00dc5b48b5,0x9c4dc3c6b5b662e2,0x60dc60dcdcfaf646,0xdfa0f6de2df2e2df,0xed0b06fbfb00b7c1,0x69b61e50b669b60b,0xc0ba0efba0b1e55b,0xba0f1e50b9b9b0be,0xb42e545e5a0f9b9,0x59b5fbfb00b09bed,0xe5fb9b0b9bed0b2e,0x1e52cf4e50b559b3,0x9b005b5b05b5b0,0x62e040409b5b0e9b,0xec9ba0e9ba2e9b60,0x66fb9b009b4dbdb4,0x9b9b49b9b40e0fb,0xb0e9b449b660e9b0,0xfb0e9b1e09b9b44d,0x6db49bdb0e9b5656,0x5ba09b609b9bfb64,0xb00e9b02e9b5ba0e,0xe5b9baa9b1edb5b9,0xa9bec0e9baa9baa1,0xea2ca2c2eadbadb,0xb0e9b44e9baa3e9b,0xe9b0a0a9b9b49bd,0x9bdb0e9b59b59bfb,0xa9b9ba9b9bfb2edb,0x405b05b0f7fcce7f,0x2df8e2df6062e040,0x9c4ecd41df5b5b9e,0x66be2dfdc00dc49c,0x5b00dc5b48b5b4ec,0xc9c6b5b66de2dfdc,0x60dcdc0bf6469c4d,220]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 392 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w61,w4,w0,w5,w1,w2,w3],[w89,w4,w0,w5,w1,w2,w3],[w128,w4,w0,w5,w1,w2,w3],[w90,w4,w0,w5,w1,w2,w3],[w8,w4,w0,w5,w1,w2,w3],[w8,w0,w5,w1,w2,w3],[w51,w4,w0,w5,w1,w2,w3],[w32,w4,w0,w5,w1,w2,w3],[w66,w4,w0,w5,w1,w2,w3],[w11,w4,w0,w5,w1,w2,w3],[w34,w4,w0,w5,w1,w2,w3],[w22,w4,w0,w5,w1,w2,w3],[w52,w4,w0,w5,w1,w2,w3],[w56,w4,w0,w5,w1,w2,w3],[w19,w4,w0,w5,w1,w2,w3],[w62,w4,w0,w5,w1,w2,w3],[w40,w4,w0,w5,w1,w2,w3],[w16,w4,w0,w5,w1,w2,w3],[w21,w4,w0,w5,w1,w2,w3],[w7,w4,w0,w5,w1,w2,w3],[w7,w4,w0,w1,w2,w3],[w69,w4,w0,w5,w1,w2,w3],[w14,w4,w0,w5,w1,w2,w3],[w58,w4,w0,w5,w1,w2,w3],[w23,w4,w0,w5,w1,w2,w3],[w24,w4,w0,w5,w1,w2,w3],[w10,w4,w0,w5,w1,w2,w3],[w4,w50,w0,w5,w1,w2,w3],[w4,w82,w0,w5,w1,w2,w3],[w4,w47,w0,w5,w1,w2,w3],[w4,w0,w36,w5,w1,w2,w3],[w4,w0,w27,w5,w1,w2,w3],[w4,w0,w5,w6,w1,w2,w3],[w4,w0,w5,w38,w1,w2,w3],[w4,w0,w5,w1,w39,w2,w3],[w4,w0,w5,w1,w37,w2,w3],[w4,w0,w5,w1,w2,w17,w3],[w4,w0,w5,w1,w2,w31,w3],[w4,w0,w5,w1,w2,w55,w3],[w4,w0,w5,w1,w2,w3,w18],[w4,w0,w5,w1,w2,w3,w126],[w4,w0,w5,w1,w2,w3,w127],[w4,w0,w5,w1,w2,w3,w28],[w4,w0,w6,w1,w2,w3],[w0,w5,w1,w2,w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 392) (nx := stop_x_8) (decHints stop_P 3870 [0x12534a1df2134d53,0x51315531b5838553,0xc1e530f1df1e533b,0x32b32b3232b3552b,0x552535535532b32b,0x1f40f2c1fe0f252b,0xb1e252520b2eb23,0x223e5222e50bebeb,0xf0102b01055220e5,0xf1df80e10110b91d,0xe10bb1df1b0e103,0x511511051100e10,0x40101041f051f1e,0x10110110020500e5,0x1e152e1011051010,0x252245e152254554,0xf212a91df5522b55,0x15521b5512525a1d,0x8820e520e523b512,0xba4b1b881b2f0fa2,0x1b261f825224e5ae,0xb1e252524b2eb21b,0xe825580e58581b81,0xb0e5252255223e50,0x1dbf891df0e524d2,0x2855211526a1df21,0xf1df1e523b551b58,0xbe50df1e1bc1e521,0xb3b4b0be50df0b10,0xf15224e53bd1f113,0x152e163f4b1f1fe1,0x222e53b113b21215,0x22551e15510e5155,0x2b25f32b2b135535,0x3b31b2b8382b1b31,0x3f30e2b3b2b1312b,0xb2be3f32b2b53557,0xb2b75f32b2b68f32,0xb2bf3f32b2b83f32,0xd0e2b532b2b72f32,0xb2b5355b2f352b54,0x2f55f6b88f04f6b2,0xb52b2b50b6b7c0ba,0xb50b7c7c0b78f556,0xb2b5a3f5522f52b2,0x2b8cf1e57c550b52,0xf2b62f2b48f2b38f,0xfbc4d2b2b28f2b35,0xfd8fa8f32f2b5558,0x1fc8f98fc3fb3f93,0xf55c2f5bcbc5d3f8,0xc592f12f85f14f65,0xcbc545f559cf5bcb,0x101e582f55b8f5b,0xe10110781df0102b,0x1df1b0e104f1df80,0xe10bc2e100e106b,0xfed1df0e10ee1df5,0x10d2f0a5f1e0dd1d,0xb5f0bc2bbc04010,0x2e10101011011002,0x4f4bcbc43e105105,0xf522bc45e1e8f222,0x81df0e1b2b0e1b95,0x10e1b7a1df1b11b6,0x83b1b11b10e1b0e5,0x9d1df1b1e51b1b0e,0x1b881b2bacf2b42f,0x2bbc2b52bf8f2b4b,0xe5f81b2b5529f5bc,0x54bc5f39f4b1b1b8,0x81b19f55d5f5bcbc,0x80e581b51e85581b,0x1e509f554b5bcbc5,0x1581df0e3b2b0e3b,0x3b113b3b8a1df3b1,0x10e51b3b83b83b1b,0x4d1df3b1e53b3b0e,0x3b2b0b2b0b10b2b1,0xb5bc2bbc2b53b11,0x4f4b126f16f12b55,0x151bc1134f113b14,0xbcbc53b113b06f15,0x3b51e15549f554b5,0x2b0e573f2e510e51,0x51b51502f0e510e5,0x65e515153b0e5858,0xb79f2b89f2bccf2b,0x530f552bfb2b99f2,0xcf676f56f65e586f,0x5f1e546f6fb636fd,0xe554ffbfb64f2e59,0x30e133b13be566f7,0x30e11b11381130e1,0x3511351131d1df11,0x2b3113113cc1df11,0x34d2b312b1e132b3,0x4d2b32bfcf32b72f,0xf2bf8fc9f2b06fe1,0xf5e12b1a9febebb9,0x2b010fb2beb2b1d1,0x80e10110281df010,0x5b1df1b0e105f1df,0x51102d1df1100e1,0xdf1e0bc1df110511,0x10d9f10ae0df0ce0,0xf081f6b3f0df0401,0x3e1011011002074,0x1e1fe0df11010101,0xf22e9f4c5f2f0df4,0xf0df1134f1e1be0d,0xe12b0e162241e11,0x1df3e11b7e1181df,0x1df0e150e150e13d,0xdb1e11b881b1e1ac,0xaf9fa12f7c5f0dfa,0x81b81b1807fe1aeb,0xbdbebdb5e181b81b,0xe1081df0e12b0e1f,0x15d1df3e11b0e188,0xf9bb6f1e13b1150e,0xc0af9b51e19b8f0d,0xe19b55bf0df582f7,0x84f509fdf0df508f,0x31b832e57e1a6f55,0x830e818839a1df81,0x36d1df8833b81318,0x3eb1df8835883588,0x32b382b1e832b32b,0x2b32b83f34d2b32b,0x1df0b101df2e82b3,0x2fc6f2b0bae0df40,0x81af41fd6f2af2bd,0xf0b2b0b601df2b9e,0x2be2f2b8f0df0b94,0x571df0102b01079f,0x100e10ef1df81e10,0x1051107d1df1100e,0x8081e0db1df11051,0x93f6bf6f0401010,0x101082e10020e6f,0x18222e82e1010101,0xdf0e82b0e862245e,0x2e188aa1df811471,0x50e88d1df0e81b88,0xc0f1cb1df0e850e8,0xf0b3b113b1e810b,0xf0bb0f92f0b17fc,0xe1a4f81881c0f0bc,0x4af1b4f1b0f107f2,0x13b13b5e8180e188,0xf211dfb0f13b13b,0x71df0e82b0e854fb,0x813e810e8fbf8183,0x50e8ad1df0e83b81,0xe8cd5afcd47f1b88,0x7fcd5cda9fcdc4f1,0x8cd5557f545fa3f6,0xbe0df9af6af27f2e,0x557af5e8faaf503f,0xf549fd4f55be837f,0x2b01101e5a6f558a,0x3b31b083801b32b,0xf3bd1df0533b0131,0x1df0535077f35025,0x3030312b02b010da,0x3068f34d0301310,0x1df87f0eafcaf003,0x1df02b06b0101062,0x2b0b110b721df0b2,0xf821df2bacfa21df,0xb10b12b5aff0fda,0xccf2bd21df2b10b1,0x8a61df0e1b2b0e1b,0x3b1b1e11b1b0e10e,0xb50e1bcd1df1b51b,0xa1ba1df1b51b50e1,0x1df8ad81b1b187f,0x7bfacca114b1b1b1,0x1a40fa3bfab3f55f,0xf2e1811e4f813f81,0xb1bf14bf1cc1c31d,0xf81b1ba4f81e11b1,0xdf81b1bcc81b1b6b,0x4b14b27f81b1b741,0xcce31dfcc14b14b1,0x3f631df1bad1bdcf,0x1df111bef1dfe4f1,0xf1bcc1b141df1ba3,0xdfad1b31df1b541d,0xfadccad112bf1621,0xd931dfccc3fa2fa7,0x1cc197f2e1ad31fa,0x4f1cc531df1641df,0x41dfcc163f15bf14,0xe13b0e13b136fcc8,0x3b0e153e180e11b3,0x5b0b3e150e13b0e1,0xb8bf5b0b1e14b0b,0xfe15b0b5b0b5bd3f,0xbbb4b8b4bb7f4b07,0x46f8bbb8b5e103f4,0x2b00f2b277f321df,0x1b331df552961df2,0x13bbb1b28001df82,0x2f6fd1df2553b21e,0xf1721df00f1e1520,0x9bf00f1af00f151d,0x8fa51df00f500f11,0x100f22351df565f7,0xdf1bf1951df651df,0x51152115162e1531,0x751df54af11451df,0x1537f22551df519f,0x2f4f511211bb106f,0xe101104d105f4f2,0x61df1b0e106f1df8,0xe1df1100e100e104,0x61df110511051100,0x3030303101012b05,0x661df30e3f34d030,0x10101101104d030,0xf861df42e1010101,0x5e147f22761df442,0xea1df1b138836224,0x11b1b30e1b11b1b3,0x31e1df1b533b1b13,0xf1b5351b1b351b1b,0x8382b82b32b3361d,0x34d2b32b32b31b1b,0xdf81b2b32b32b75f,0xfc61df0b1b1b8271,0xa5fd61df2b0bce0d,0xf51ff61dfb61df2b,0x81b81b81b81b151d,0xb0be61df2b81b81b,0xf2bb6f0b071df0b2,0x3b1311389f2b171d,0x83b1b3113b3fa1df,0xdf3b530e3b1b3b83,0x353b3b353b3b32e1,0x2b3132b3261df3b5,0x2b33b3b1312b12b3,0xf12b32b32bf3f34d,0x12bf4b1f71df871d,0x12b1abf11d9f113b,0xb3b113b9bf1b71df,0xbc71df4b2b4bbbf2,0x3b2b13b13b3bc4f4,0xc7f2b13b3be71df1,0xfd81df1355399f2b,0xb31061df77f30b1d,0x1b161df838f81df1,0xdf533b0b1310b3b3,0x2b5573f33e1df391,0x34d2b32b661df30e,0x2bfcf34d2b32b32b,0x5352b55b2f34d2b3,0xdf091dfb81df2b2b,0xb931df3bfe6f791,0x491df50b74f191df,0x351df55c81df5b5f,0x1df50bf9f291df0b,0x57f55e81df529f59,0xdf550b50b691df5,0x2b01052b552b5bf,0x10801b1e010231df,0x32f6b102df04010,0xdf1b1e10020b81df,0xdf1100e100e10441,0xdf110511051104e1,0x1010100e10811f51,0x21b81b842e101010,0xd12b01062245e182,0xb1e0100bf1faf04,0x2df0401103b100b0,0x1100200b098f0b20,0x1b0e109f1df80e10,0xe1df0e100e1d41df,0xe10bc50e102f1df5,0xe51df0e10fe1df50,0xe102e10110d51df,0xf41e13b110101010,0xe16af224b44b1a1d,0x1062241e13b113b1,0xdf1e010f21df02b0,0xdf04010102af0b61,0x20c81df0c2f6b302,0x10bf1df80e101100,0xe100e10c41df1b0e,0xf1151107e1df1100,0x101010110110851d,0xf3a1df44e1050e10,0x5e17af222a1df4d5,0xb2b0e1b10ba15224,0x113b1b880e1b3af1,0xa14f0b402dfa0b3b,0x10c1df1b11a0ba0b,0xb1b14b1df811b1b1,0x1df11fe0df113b11,0x1df12b1df121f11b,0x1df1b51b0e80e145,0xb51b50e1b50e1b9e,0x1b81b880e181baf1,0x13b13b13b81b81b8,0x4f21f3b1df21f13b,0xe1ba821dfa761df6,0x1b880e1bf2f1b2b0,0x2f502dfa5ab9fa4b,0x11ba55e81df59cf2,0x1df80e1b11b1cf1b,0x9f7b1df4b1b1b8ab,0x1df524f8b1df54be,0xe1b0e5551df552a,0xe1df1b553b1b11b1,0x81b81b0e8551b1bb,0x1df5880e50e81b85,0x11e584f554b54b9b,0xc2e8271df81cafdc,0x71df2b2e8671df8d,0x4f602dfdc9cdc118,0xe0fdc091df9ca8f0,0x8e4f813f811811dc,0xf19c14c1df2e181b,0xdf80e1651df15c1d,0x5f0e89c0e81e14b1,0x861f0e8ab1df0e8e,0xdf180e1fb1df3b1e,0xe8bcf0e850e86f0,0x116f19c8850e80cf,0xf9ce7f9c1e1f1d7f,0xb2cf0b10b2cf156,0xb9e0df3b2b0e3b4b,0x702df2cf53b110e3,0x7f12cf550b5b8f0b,0x3b115bf4b1cf1dfd,0x113b13b3b11ec1df,0x51517c1df111f0df,0x3b1b3b83b1b3bbb1,0x4b54bf7f53b113b8,0xbde1df3b2e58af55,0x50e13b150e1553b3,0xbc61df1e11e5110e,0x381df2e19b401df9,0x7c802df9bdb2b2e1,0x9beb9b191df9bc8f,0x1dfdb82e11b0bfe1,0xebeb7b1dfdb39ffc,0xe159f0e159e19af,0xbebdb1150e1dc1df,0x81df2e11e81e1fbd,0xc902df9bdb2b2e14,0xbeb9b291df9b85f7,0x15e8183e1809fe19,0xd1df0e169f0e159e,0x1fbdbebdb1150e10,0xbc6f2bd61df16b2b,0xc2bbc2b42b11abf2,0x5f6b2b2b881df44b,0xdf12b55491df2b42,0x7fc31df1df1df4c1,0x1551554541153e19,0xcbc407f111b1df65,0x1b7cf88e1df1b44b,0xc114aaf558b1df84,0xdf113b8b113b411b,0x1df454541e1517c1,0xb861df02f654556e,0x2bbbf1e82ba21df2,0x85bc2bbc2b52bc9f,0x5591df2b2e8981df,0xdf1a1df6bf2e82b5,0xbcbc5b7f2f0dffc1,0x1df051df810e8185,0x8e853e8751df553a,0xe8183b85bcbc585,0x581b8df0df55f7f1,0xe18850e8ae1df81e,0x12b601df2be61df1,0xcbf15bc2bbc2b51e,0xe12b55691df2b2e1,0x82e11b15bcbc510f,0x8e1511d4f559b1df,0x166f0e5bc513b115,0xf60f0e150e1ce1df,0xd6f60ff61df1b21d,0x4e560f11b71df60f,0x252ebf5c91df5522,0x1df5c1df14d52b55,0x552e1641df4bf1ff,0x851df25211511551,0x222e5b4f112b1df5,0x1515158552821b55,0x2119c1df53b51121,0x2e52255ff0df5115,0xf20e1ecf1e5252bc,0xc71df1e82dafd50d,0x85224e5d50dfebeb,0x28822b88282e91df,0x5252bb2eb2741df8,0xe8b51df2128212e2,0x5222e53e8250e855,0x25852251882123b8,0x71df1e185258828,0x1e1e71df19b94f9b,0xb2e1f91df15224e5,0x11b15222e50efe12,0x254e150e151e182e,0xdf2b215152e15152,0x2be2f2b171df2d21,0x55224e52beb2bc7f,0xe7f22b552520a1df,0x841dfe31df2002df,0x5212e25252bb2eb2,0xbeb3b1dfc51df212,0x21b55222e5211dfe,0x123b55222e585528,0xc15523e520e51552,0xdfdc88771df1eafd,0xa02dfdc9cdc11f71,0xfdc791df9cd8f88f,0x1e4f441df13fdcc1,0xff1df19c1df1df2e,0x8f1df7f1df951df1,0x1df8f5f89c896f11,0xdf126f19c871f8af,0xc002df9c1f1f1cf1,0xdf602df102df76f9,0x2dfa7f7bff6fa02,0xc58bf3f0df802df2,0x2df4d2b2b4d5bcb,0x2df402dfa51df553,0x5bcbc517f5f0df90,0xf55502df4d2b2b4d,0x2b2b4d4d5bcbc567,0x2b0af55702df4d4d,0xd4d86f0e5bc54dbc,0x2b4d554]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 45 = stop_d_9.length := rfl
def stop_d_10:=[[w4,w0,w5,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 45) (nx := stop_x_9) (decHints stop_P 64 [0xf4d72f4d02f4d73f,0xbc4d63f4d81f4d62,0x12fbc51f41fb2f4d,0xf3f45f82f4d40f4d,0xf55f83f48f8cf38f,0xfbcf0fb3fbc35fe1,0x2f92f58f31f78f93,0xc61fc3fbc25ff1fa,0xfbc7cfe0f65fa3fb,0xc1fe3f68fbc71fd3,0xd1fbc75fbc28f]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18446723482814500679
def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [7]⟩, ⟨.not, [11]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 36) (p2 := 38) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128920__k13

theorem PEqualNP.Outside.V_meta_128920__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446723482814500679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446723482814500679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128920__k13.upper, PEqualNP.Outside.V_meta_128920__k13.lower⟩
