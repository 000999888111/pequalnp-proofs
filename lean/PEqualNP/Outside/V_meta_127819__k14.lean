import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127819__k14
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

namespace Packed
def bt (v i:Nat):Bool:=Nat.testBit v i
abbrev BS:=Nat×Nat×List Nat
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+72,ws)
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
 | 0,st,a=>(a.reverse,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→BS→List (List Nat)
 | 0,_=>[]
 | n+1,st=>let s:=rf st;let p:=rSt ws w ((s.1>>>nw)&&&15) (adv s (nw+4)) [];gW (mW rs s.1) p.1::rSs rs ws w nw n p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n (0,0,d)
end Packed
open Packed
def g_bank:List (List Nat):=toC16 [0xffffff00ffffff00,0x8888888888888888,0xcccccc00cccccc00,0xff000000ff0000,0xcc00cc00cc00cc,0xfff0fff0fff0fff0,0xffffff00,0xcccc0000cccc0000,0xffaaffaaffaaffaa,0xff88ff88ff88ff88,0xffffff0000000000,0xcccc0000cccc,0xffffffff88888888,0xfafafafafafafafa,0xf000f000f000f00,0xaaaa0000aaaa,0xffccff00ffccff00,0xaa00aa00aa00aa,0xf000f000f000f0,0xffff8888ffff8888,0xcc000000cc,0xffff0f00ffff0f00,0xffccffccffccffcc,0xaaaaaa00aaaaaa00,0x4444444444444444,0xcccc8888cccc8888,0xaa000000aa,0xffffaaaaffffaaaa,0xff00ffaaff00ffaa,0xf0faf0faf0faf0fa,0x7777770077777700,0x2222222222222222,0xf0f0f000f0f0f000,0xffffffaaffffffaa,0xf0f0f000f0f0f00,0x3333330033333300,0xf0f00000f0f0,0xffffff88ffffff88,0x5555550055555500,0xa0a0a0a0a0a0a0a,0xfffff0f0fffff0f0,0xc0c0c0c0c0c0c0c,0x7777777700000000,0xfafa0000fafa,0x5050505050505050,0xffffccccffffcccc,0x888888aa888888aa,0xf8f8f8f8f8f8f8f8,0xff00ffccff00ffcc,0xf050f050f050f050,0x3333000033330000,0xf000f0f0f000f0f0,0xfcfcfcfcfcfcfcfc,0xf0fff0f0f0fff0f0,0x7272727272727272,0xaaaa0000aaaa0000,0xffffff8888888888,0xcccccc88cccccc88,0xc0c0c0c0c0c0c0c0,0xffccff88ffccff88,0xcc88cc88cc88cc88,0x7777000077770000,0xf000f000f000f000,0xff0cff0cff0cff0c,0x8888aaaa8888aaaa,0xfa00fa00fa00fa,0xff000000ff00,0xaaaa8888aaaa8888,0x7070707070707070,0xff00ff88ff00ff88,0xf0f0f0faf0f0f0fa,0xeeeeeeeeeeeeeeee,0xff00aa00ff00aa,0xff00fff0ff00fff0,0xffaa0000ffaa,0xf3f3f300f3f3f300,0x88008800880088,0x888888cc888888cc,0x222222aa222222aa,0xffffffff00aa00aa,0xf0fa0000f0fa,0x303030f0303030f0,0xcc00cccccc00cccc,0xfffff000fffff000,0xff00cc00ff00cc,0xff55ff5500000000,0xffffcc00ffffcc00,0xf0000000f0,0xaa88aa88aa88aa88,0xffccff0088888800,0xffffff0088888800,0xffccff00,0xff33ff00ff33ff00,0xff880000ff88,0xcccc0c0ccccc0c0c,0xf0fcf0fcf0fcf0fc,0xfffffff0fffffff0,0x8888880088888800,0x8c8c8c8c8c8c8c8c,0xffffffccffffffcc,0xa0a0a0a0a0a0a0a0,0x888800008888,0xaaaaaa22aaaaaa22,0x8888f8f88888f8f8,0x444444cc444444cc,0xf0f00000f0f0000,0x3030303030303030,0x5555000055550000,0xc8c8c8c8c8c8c8c8,0xffff00aaffff00aa,0xffeeffaaffeeffaa,0xcfcc0f00cfcc0f00,0xff30fff0ff30fff0,0xf080f080f080f08,0xaa00aaaaaa00aaaa,0xa8a8a8a8a8a8a8a8,0x333333cc333333cc,0xcccc0c00cccc0c00,0xff22ff22ff22ff22,0xcccccc44cccccc44,0xfafafa00fafafa00,0xffaaff00ffaaff00,0xcccc4444cccc4444,0xaaaa2222aaaa2222,0xf0f0f050f0f0f050,0xf0f00000f0f00000,0xffff7700ffff7700,0xfcfcfcf0fcfcfcf0,0xffff0f00,0xcc00cc00cc00cc00,0xfff8fff8fff8fff8,0x727200007272,0x88cc88cc88cc88cc,0xffff5500ffff5500,0xc0c0ccc0c0c0ccc,0xccc0ccc0ccc0ccc,0xffff00ccffff00cc,0x3333222233332222,0x8a8a8a8a8a8a8a8a,0xaa22aa22aa22aa22,0xff0aff0aff0aff0a,0xff88ffaaff88ffaa,0xfa000000fa,0xdcdcdc50dcdcdc50,0xffffffff000000cc,0xf0f0fafaf0f0fafa,0xffccff0cffccff0c,0x4444cccc4444cccc,0x8888cccc8888cccc,0xffff0c0cffff0c0c,0xffcc0000ffcc,0xff00fffaff00fffa,0xffccffcc000000cc,0xf8f80000f8f8,0x8f888f888f888f88,0xeeeeeeaaeeeeeeaa,0xff77ff00ff77ff00,0x7700770077007700,0xff00f000ff00f0,0x2222aaaa2222aaaa,0xffffaa00ffffaa00,0xff30ff30ff30ff30,0x5500550055005500,0x7770777077707770,0x323232fa323232fa,0x8f8f8f888f8f8f88,0xcc00cc88cc00cc88,0xaaaaaa88aaaaaa88,0xf888f888f888f888,0x88ff888888ff8888,0xffff0f0000000000,0xcccccc0ccccccc0c,0xdddddd00dddddd00,0xffff5050ffff5050,0xafafaf00afafaf00,0x3f3f3f003f3f3f00,0xcfcfcf00cfcfcf00,0x4c4c4c4c4c4c4c4c,0xf500f500f500f500,0xa000a000a000a,0xff00ff72ff00ff72,0xf080f080f080f080,0xf0a0f0a0f0a0f0a,0xffffffaa00aa00aa,0x3333770033337700,0xcc008800cc0088,0x555555aa555555aa,0xf0f0ff00f0f0ff0,0x8888ff888888ff88,0xfa00fafafa00fafa,0xccccc0c0ccccc0c0,0x88aa88aa88aa88aa,0xbabababababababa,0xbbbbaaaabbbbaaaa,0xcc000000cc0000,0xfcf0fcf0fcf0fcf0,0xf030f030f030f030,0xffff2222ffff2222,0xcc44cc44cc44cc44,0xa2a2a2a2a2a2a2a2,0x3300330033003300,0x2a2a2a2a2a2a2a2a,0x8880888088808880,0xccffccccccffcccc,0xffffffff888888aa,0xffff7070ffff7070,0xf7f0f7f0f7f0f7f0,0xff008800ff0088,0x3200fa003200fa,0xccccff00ccccff00,0xf8f8f888f8f8f888,0x3232fafa3232fafa,0x8888a8aa8888a8aa,0xffff0a0affff0a0a,0xf0f0fff0f0f0fff0,0x2200aa002200aa,0xfffcfff0fffcfff0,0xccccccc0ccccccc0,0xbbbbbb00bbbbbb00,0xcc88cc00cc88cc00,0xfffff050fffff050,0xffff3300ffff3300,0xfcfcfc00fcfcfc00,0xffffff0cffffff0c,0xaaaa0a00aaaa0a00,0xc0ccccc0c0ccccc,0xc0c0ccccc0c0cccc,0xffffffff000000aa,0xffffff5500000000,0xc0c0c0ccc0c0c0cc,0xf0f0f0fcf0f0f0fc,0xffc0ffc0ffc0ffc0,0xcccc00cccccc00cc,0xffff4444ffff4444,0xff55ff00ff55ff00,0x5454545454545454,0xaa00aa00aa00aa00,0xff70ff70ff70ff70,0xff550000ff550000,0xff000000ff000000,0xff007200ff0072,0x72007200720072,0x7777772277777722,0xffff7272ffff7272,0x8f8f8f008f8f8f00,0xff22ffaaff22ffaa,0x88888888ffffff88,0xcccc8800cccc8800,0xff880000ff880000,0x77000000770000,0xaaffaaaaaaffaaaa,0xf0fff0faf0fff0fa,0x3333030033330300,0xeeeeee00eeeeee00,0x2222f2f22222f2f2,0xf0c0f0c0f0c0f0c,0x4400cc004400cc,0x88cc888888cc8888,0xffff88aaffff88aa,0x333333f0333333f0,0xbbbbbbaabbbbbbaa,0xf0f0f030f0f0f030,0xee00ee00ee00ee,0xeeee0000eeee,0xff44ff44ff44ff44,0xaaa0aaa0aaa0aaa,0xc4c4c4c4c4c4c4c4,0xaaaa0a0aaaaa0a0a,0xfc00fc00fc00fc,0x8000800080008,0xaaa0aaa0aaa0aaa0,0xfff0fff08880888,0xcfcc0f00,0xf2f2f222f2f2f222,0xffffffa0a0a0a0a0,0x7373735073737350,0xffffff0000aa0000,0xf008f880f008f88,0x330033cc330033cc,0xffffffcc000000cc,0x70007000700070,0xff0fff00ff0fff00,0xcccc4400cccc4400,0x7777707077777070,0x3322ffaa3322ffaa,0x8800888888008888,0xffcc0f0cffcc0f0c,0xf0c0f000f0c0f00,0x3333ff003333ff00,0x8800000088,0xa0aa0000a0aa,0xff004400ff0044,0xff8cff8cff8cff8c,0x7373730073737300,0xffffcc88ffffcc88,0xffaaff88ffaaff88,0xffaaff22ffaaff22,0x8800cc008800cc,0xf0fc0000f0fc,0xaaaa00aaaaaa00aa,0xcff0c0c0cff0c0c,0xffffaa88ffffaa88,0xaa88aa00aa88aa00,0xc0cc0000c0cc,0x3333332233333322,0xaaaaaaeeaaaaaaee,0xffffff3300000000,0x33ff000033ff0000,0xaaeeaaeeaaeeaaee,0xfff00000fff0,0xc0ccc0ccc0ccc0cc,0xf0ff0000f0ff0000,0xfff0ff00fff0ff00,0xffffff22ffffff22,0x5f5f5f005f5f5f00,0xff50ff50ff50ff50,0xfaf0faf0faf0faf0,0xfcfc0000fcfc,0x88cc000088cc,0xf0f05050f0f05050,0xffffc0c0ffffc0c0,0x44004400440044,0xc000c000c000c,0xfaaafaaafaaafaaa,0x444400004444,0xccc00000ccc,0xfffcfffcfffcfffc,0x30003000300030,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xfefefefefefefefe,0x8080808080808080,0x808080808080808,0xeeeecccceeeecccc,0xcfcc0f0088880800,0x7766772277667722,0x3c3c3cf03c3c3cf0,0xff00fff8ff00fff8,0xf8f8f800f8f8f800,0xfff80000fff8,0xffff0070ffff0070,0xffcc7700ffcc7700,0x7744770077447700,0xfff0fff8fff0fff8,0xf0007000f00070,0x8888fafa8888fafa,0xff72ff72ff72ff72,0xcccc88aacccc88aa,0xcccceeaacccceeaa,0xf0f2f0faf0f2f0fa,0x2022a0aa2022a0aa,0x3333ffaa3333ffaa,0xcccc00aacccc00aa,0xeeeeffaaeeeeffaa,0xccccffaaccccffaa,0xeeeeaeaaeeeeaeaa,0x777777aa777777aa,0xccccccaaccccccaa,0xffffffaa000000aa,0xff008800880088,0xaf00af8caf00af8c,0xf300f3a2f300f3a2,0xfffffff0303030f0,0x303030c0303030c0,0xc0c0c030c0c0c030,0xc0c0cc00c0c0cc0,0xc0c0c00cc0c0c00c,0xf800f800f800f8,0xffff0088ffff0088,0xffffff0affffff0a,0x7722772277227722,0xf3a2f3a2f3a2f3a2,0xf0a0ffaaf0a0ffaa,0xaaf0fa00aaf0fa,0xff33aa22ff33aa22,0xf000faaaf000faaa,0xf00afaa0f00afaa,0xccf0fc00ccf0fc,0xffbbffaaffbbffaa,0x3f330f003f330f00,0xaaa00000aaa,0x7777777077777770,0x7777070077770700,0xffffafaaffffafaa,0xf8f88888f8f88888,0xffccffc0ffccffc0,0x8f8f88888f8f8888,0x7777770000000000,0x77777700,0xf888f8f8f888f8f8,0xfaaafafafaaafafa,0xdddd0d00dddd0d00,0xa0a0a0a0ffffffa0,0xfafafa32fafafa32,0xcccc0404cccc0404,0xcccc0808cccc0808,0xff000a00ff000a,0xaf8caf8caf8caf8c,0x505050dc505050dc,0xafaf8c8cafaf8c8c,0xcc880000cc88,0xffaacc88ffaacc88,0xcc88ffaacc88ffaa,0xcccc0044cccc0044,0x88aa888888aa8888,0x3032f0fa3032f0fa,0xf000f0faf000f0fa,0xcccc0088cccc0088,0xaa00aaffffffaa,0xfffafff0fffafff0,0xaeae0c0caeae0c0c,0xffccaa88ffccaa88,0xffccff8800000000,0xffccff88,0xcfcc8f88cfcc8f88,0xccccff88ccccff88,0xf000f050f000f050,0xcc004400cc0044,0xc0caeae0c0caeae,0xaaaaff00aaaaff00,0xff000c00ff000c,0xcfcfcf00,0x30303030ffffff30,0xfabafabafabafaba,0xffffffff88aa88aa,0x5544550055445500,0x7777550077775500,0xbbbbabaabbbbabaa,0xcccc8c88cccc8c88,0x2222a2aa2222a2aa,0xffccff0c00000000,0xf0f0fcc0f0f0fcc,0x7070705070707050,0xf0fffffff0,0xfffffff0000000f0,0x4444440044444400,0xc0c0c000c0c0c000,0xc0c0c000c0c0c00,0xf0fcf0f0f0fcf0f0,0xf030f0f0f030f0f0,0xf0f8f0f8f0f8f0f8,0xf0f0a0a0f0f0a0a,0xfcfcf0f0fcfcf0f0,0xfff00000fff0000,0xffff00f0ffff00f0,0xcccccc00cccccc,0xfff0f0f0fff0f0f0,0xee000000ee,0xffa0ffa0ffa0ffa0,0xffffffa0ffffffa0,0xffffa0a0ffffa0a0,0xf5f5f500f5f5f500,0xffffff50ffffff50,0x44cc000044cc,0xc0c8c0c8c0c8c0c8,0xffff88ccffff88cc,0xf5f0f5f0f5f0f5f0,0xfcfcf8f8fcfcf8f8,0x3300770033007700,0xff005500ff005500,0xffffffc0ffffffc0,0xfc000000fc,0xffffff30ffffff30,0xffff3030ffff3030,0xc000c000c000c0,0xff330000ff330000,0xf0f0c0c0f0f0c0c,0xffff0cccffff0ccc,0x5555050055550500,0xa0aaaaa0a0aaaaa,0xaaaaa0a0aaaaa0a0,0xa0a0aaaaa0a0aaaa,0xa0a0aaa0a0a0aaa,0xaaaaaaa0aaaaaaa0,0xaaaaaa0aaaaaaa0a,0xa0a0a0aaa0a0a0aa,0xaaa0a0a0aaa0a0a,0xccc0c0c0ccc0c0c,0xc0c00000c0c,0xffeeffeeffeeffee,0x22002200220022,0x5544554455445544,0x3330333033303330,0xccfcccfcccfcccfc,0xecececececececec,0x3232323232323232,0xeaeaeaeaeaeaeaea,0xfd00fd00fd00fd00,0xab00ab00ab00ab00,0x202020202020202,0xff08ff08ff08ff08,0x7778777877787778,0x3322332233223322,0xffcc0000ffcc0000,0xffffff00ffff8800,0xff3cfff0ff3cfff0,0xff30ffc0ff30ffc0,0x7070fff87070fff8,0xfafa0072fafa0072,0xf780f780f780f78,0xf7f0f080f7f0f08,0x70fff80070fff8,0x77ff880077ff88,0xffffff8800880088,0xffff8f8888888888,0x88888888ffff8f88,0xff00ff0088008800,0xffffffff003200fa,0xffffaf8cffffaf8c,0xff08ffaaff08ffaa,0x556655aa556655aa,0xffffffff8888a8aa,0x666666aa666666aa,0xf0f0f0c0000000c0,0xf8f8f8aaf8f8f8aa,0x3030f8f83030f8f8,0x3300ff883300ff88,0xfffff080fffff080,0xffff0f08ffff0f08,0xfff8ff88fff8ff88,0xf08ff880f08ff88,0xff88fff8ff88fff8,0xff880f08ff880f08,0xff8fff88ff8fff88,0xf080ff88f080ff88,0xf0f7f0f0f0f7f0f0,0xf080f0f0f080f0f0,0x88f0f80088f0f8,0xffff770000000000,0xf000f888f000f888,0x8888ffaa8888ffaa,0xffff0f0f88880808,0xffff7722ffff7722,0xfffffffff888f888,0x777077700000000,0x8888fff88888fff8,0x8888080088880800,0x8800f8008800f8,0xffffffff8888f8f8,0x7777070700000000,0x888888f8888888f8,0xeeee0e00eeee0e00,0xff22fff2ff22fff2,0x2222fff22222fff2,0x2200f2002200f2,0xeeeeee22eeeeee22,0x222222f2222222f2,0xbbbb0b00bbbb0b00,0xcccccc80cccccc80,0x808080cc808080cc,0xff00ffc8ff00ffc8,0xc8c8c800c8c8c800,0xfac8fa00fac8fa00,0xfa00fac8fa00fac8,0xffccff04ffccff04,0x40404cc040404cc,0xcccccc04cccccc04,0xffccff08ffccff08,0xcccccc08cccccc08,0x80808cc080808cc,0xff8c0000ff8c,0xff00ff8cff00ff8c,0x8c8c8c008c8c8c00,0xffffff8cffffff8c,0xaf8c0000af8c,0xffafff8cffafff8c,0xcccccc40cccccc40,0x404040cc404040cc,0xafafaf8cafafaf8c,0x3377330033773300,0x550055aa550055aa,0xcc88ccaacc88ccaa,0xffffffff0000f0fa,0xffff0f0500000000,0xf0aaf0faf0aaf0fa,0xffaeff0cffaeff0c,0xf3a2f300f3a2f300,0x5054f0fc5054f0fc,0x888800cc888800cc,0xaaaa00ccaaaa00cc,0xffff8800ffff8800,0xf0fcf0f8f0fcf0f8,0x555500aa555500aa,0x8888cc008888cc00,0x444400cc444400cc,0x555500cc555500cc,0xfcfcfc30fcfcfc30,0x80808aa080808aa,0xf3000000f30000,0xaeaeae0caeaeae0c,0xc0c0cae0c0c0cae,0xaa88faf8aa88faf8,0x5577550055775500,0xffcc0f0c,0xaa88aaccaa88aacc,0xaa66aa66aa66aa66,0xaa22faf2aa22faf2,0x55dd550055dd5500,0xf03cf03cf03cf03c,0xf030f0fcf030f0fc,0x3030f0fc3030f0fc,0xff3300ccff3300cc,0xdddd5500dddd5500,0x3333fff03333fff0,0xfaaaf888faaaf888,0xafaa8f88afaa8f88,0xaaaaff88aaaaff88,0xaaaa88ccaaaa88cc,0x333300cc333300cc,0xf0f0ccc0f0f0ccc,0xfaaaf222faaaf222,0xafaa2f22afaa2f22,0xaaaaa888aaaaa888,0xaaaaa222aaaaa222,0x4444c4cc4444c4cc,0x3333232233332322,0xcccc4c44cccc4c44,0x8888c8cc8888c8cc,0xaaaa8a88aaaa8a88,0xaaaa2a22aaaa2a22,0x333330f0333330f0,0xffccff0c,0x3333f3f03333f3f0,0xfffffff00000f0f0,0xf0f0fffffff0,0xf0f00cc0f0f00cc,0xaaaaaaccaaaaaacc,0xaaffffffaa,0xff88ffccff88ffcc,0xffffffff888888cc,0x7777773300000000,0xff0cff00ff0cff00,0xff0cffccff0cffcc,0xfffff8f8fffff8f8,0xffff0808ffff0808,0x88ff000088ff0000,0xf7f7f0f0f7f7f0f0,0x88f888f888f888f8,0xff888888ff888888,0xffff00eeffff00ee,0xe0eee0eee0eee0ee,0xeeee00eeeeee00ee,0xf2f20000f2f2,0xff220000ff22,0x22ee22ee22ee22ee,0xf222f222f222f222,0x2f222f222f222f22,0x2222ff222222ff22,0xff440000ff44,0xffffff44ffffff44,0x44ff444444ff4444,0x4c004c004c004c,0x4c4c00004c4c,0xa0eca0eca0eca0ec,0xffc8ffc8ffc8ffc8,0xc800c800c800c8,0xffffc8c8ffffc8c8,0xc8c80000c8c8,0xfac8fac8fac8fac8,0xfa32fa32fa32fa32,0xfafac8c8fafac8c8,0xc8c8fafac8c8fafa,0xffff000affff000a,0xaff0a0a0aff0a0a,0x8c008c008c008c,0xffff8c8cffff8c8c,0x8c8c00008c8c,0x50dc50dc50dc50dc,0xeeccaa00eeccaa00,0xfca8fca8fca8fca8,0xfcf8fcf8fcf8fcf8,0xcc440000cc44,0xf0fa0000f0fa0000,0xc0eac0eac0eac0ea,0xcae0cae0cae0cae,0xccee00aaccee00aa,0xf0fa00aaf0fa00aa,0xfaf00aa0faf00aa,0x88cc000088cc0000,0x7733000077330000,0xffffddccffffddcc,0x3333110033331100,0xddcc5500ddcc5500,0xaaff88ccaaff88cc,0x7733550077335500,0xf0a0f000f0a0f00,0xeeaacc00eeaacc00,0xaaee00ccaaee00cc,0xafaa0f00afaa0f00,0x5555ff005555ff00,0xfcfca8a8fcfca8a8,0xf3f3a2a2f3f3a2a2,0x33ff22aa33ff22aa,0xccff88aaccff88aa,0xc0c08080c0c0808,0xcc008800cc008800,0xf0ffa0aaf0ffa0aa,0xcc00cc44cc00cc44,0xf000fa00f000fa,0xc0c0c8c8c0c0c8c8,0xfff0ff50fff0ff50,0xc0c0eaeac0c0eaea,0xcc00eeaacc00eeaa,0xccaaee00ccaaee,0xffaaaa00ffaaaa,0xcc44cc00cc44cc00,0xff55ff00,0x5d5d0c0c5d5d0c0c,0xdd55cc00dd55cc00,0x55dd00cc55dd00cc,0x5f550f005f550f00,0xffa8ffa8ffa8ffa8,0xffffa8a8ffffa8a8,0xffa2ffa2ffa2ffa2,0xffffa2a2ffffa2a2,0xffff000cffff000c,0xffff22aaffff22aa,0xaaaa8800aaaa8800,0xffffeeaaffffeeaa,0x22aa000022aa,0x5555440055554400,0xffff0f0cffff0f0c,0xf070f070f070f070,0xffffaa22ffffaa22,0xa8a0a8a0a8a0a8a,0xfffff030fffff030,0xf0fc00ccf0fc00cc,0xc00cc000c00cc,0xcc000c00cc000c,0xfcf00cc0fcf00cc,0xc000cc00c000cc,0xffffbbaaffffbbaa,0xfff0ccc0fff0ccc,0xf0ffc0ccf0ffc0cc,0xf0f0f8f8f0f0f8f8,0xff00ffc0ff00ffc0,0xff00ff0cff00ff0c,0xf0f0fcf0f0f0fcf0,0xf8f8fafaf8f8fafa,0x7700550077005500,0x888088808880888,0xa222a222a222a222,0xfffffcccfffffccc,0xffffaaa0ffffaaa0,0xffffccc0ffffccc0,0xcccc000ccccc000c,0xffffcc0cffffcc0c,0xffffa0aaffffa0aa,0xffffc0ccffffc0cc,0xffffcfccffffcfcc,0xffaaffa0ffaaffa0,0xffa0ffaaffa0ffaa,0xfafafaf0fafafaf0,0x505050f0505050f0,0x2233222222332222,0x44cc444444cc4444,0xfffffffff000f0f0,0xe0e0e0e0e0e0e0e,0xa0a00000a0a,0x44cc44cc44cc44cc,0x55ff000055ff0000,0xddccddccddccddcc,0xaaff0000aaff0000,0xfafaf0f0fafaf0f0,0xf5f5f0f0f5f5f0f0,0xaeaeaeaeaeaeaeae,0xf3f30000f3f30000,0x22aa22aa22aa22aa,0xbbaabbaabbaabbaa,0xf3f0f3f0f3f0f3f0,0xccff0000ccff0000,0xc0c00000c0c0,0xf0f0fcfcf0f0fcfc,0xcc000000cc00,0xf3f3f0f0f3f3f0f0,0xfcccfcccfcccfccc,0xccc0ccc0ccc0ccc0,0xaa0aaa0aaa0aaa0a,0xcc0ccc0ccc0ccc0c,0xa0aaa0aaa0aaa0aa,0xaaaaaa00aaaaaa]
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
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (_:Nat):Nat×Nat:=(65536,65536)
def s0s:=Packed.states g_in2 g_bank 10
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [3]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x3e3e3e3e3e3e3e3e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,16,32]
def s1_QM:List Nat:=[1,64,0x80]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 0x1249 0x7fff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s1s:=Packed.states g_in3 g_bank 10
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 2 1 [1]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0xacacacacacacacac
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[4,8,32,0x80]
def s2_QM:List Nat:=[1,2,16,64]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 0x1111 0xffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (_:Nat):Nat×Nat:=(65536,65536)
def s2s:=Packed.states g_in3 g_bank 10
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 0 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T:Nat:=0x2e2e2e2e2e2e2e2e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide+kernel)
def s3_PM:List Nat:=[2,4,8,32]
def s3_QM:List Nat:=[1,16,64,0x80]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 0x1111 0xffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (_:Nat):Nat×Nat:=(65536,65536)
def s3s:=Packed.states g_in3 g_bank 10
def s3h:=Packed.hints s3_code
def s3_d_2:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_2:LevelN true s3_T 2 s3_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 0 [0]) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T:Nat:=0x7f207f207f207f2
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s4_B s0_B s0_L (by decide+kernel)
theorem s4_s_1:SliceProp true s4_R s4_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s4_B s1_B s1_L (by decide+kernel)
theorem s4_s_2:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s4_B s3_B s3_L (by decide+kernel)
theorem s4_s_3:SliceProp true s4_R s4_T (0xaaaaaaaaaaaaaaaa,3,[3,1,2],true):=mkSlice (w:=1) s4_B s2_B s2_L (by decide+kernel)
def s4_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false),(0xaaaaaaaaaaaaaaaa,3,[3,1,2],true)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s4_s_0
 · exact s4_s_1
 · exact s4_s_2
 · exact s4_s_3
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,16,32,64,0x80,0x100,0x200,0x400]
def s4_QM:List Nat:=[1,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 4 4 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65538,3)) else (bif bt v 2 then (65537,3) else (3,3))) else (bif bt v 1 then (2,2) else (0,2)))
def s4s:=Packed.states g_in4 g_bank 10
def s4h:=Packed.hints s4_code
def s4_d_4:=s4s 3 [0x707c50f9a1e]
set_option maxHeartbeats 0 in
theorem s4_l_4:LevelN true s4_T 4 s4_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s4h 6 4 [0x9a]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide+kernel)
def s4_x_4:=toC16 s4_d_4
set_option maxHeartbeats 0 in
theorem s4_n_4:3=s4_d_4.length:=rfl
def s4_d_5:=s4s 1 [15]
set_option maxHeartbeats 0 in
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nl:=3) (nx:=s4_x_4) (s4h 11 4 [0x16b0b3ecca6c]) s4_cfg s4_l_4 s4_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T:Nat:=0x8bb88bb88bb88bb8
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s5_B s0_B s0_L (by decide+kernel)
theorem s5_s_1:SliceProp true s5_R s5_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s5_B s2_B s2_L (by decide+kernel)
theorem s5_s_2:SliceProp true s5_R s5_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s5_B s3_B s3_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s5_s_0
 · exact s5_s_1
 · exact s5_s_2
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,7,8,9,11,15],[0,1,2,6,10,12,13,14])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[8,16,32,0x80,0x100,0x200,0x800,0x8000]
def s5_QM:List Nat:=[1,2,4,64,0x400,0x1000,0x2000,0x4000]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 3 3 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65538,2)) else (bif bt v 1 then (2,2) else (1,2)))
def s5s:=Packed.states g_in4 g_bank 10
def s5h:=Packed.hints s5_code
def s5_d_5:=s5s 1 [15]
set_option maxHeartbeats 0 in
theorem s5_l_5:LevelN true s5_T 5 s5_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s5h 7 3 [0x2209f4b]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T:Nat:=0x1a1a1a1a1a1a1a1a
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s6_B s0_B s0_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,8,16]
def s6_QM:List Nat:=[1,4,32,64,0x80]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 1 31 3 5 32 0x421 0x7fff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s6s:=Packed.states g_in3 g_bank 10
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [7]
set_option maxHeartbeats 0 in
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s6h 2 1 [1]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T:Nat:=0xbf80bf80bf80bf8
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s7_B s0_B s0_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s7_B s6_B s6_L (by decide+kernel)
theorem s7_s_2:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s7_B s2_B s2_L (by decide+kernel)
theorem s7_s_3:SliceProp true s7_R s7_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s7_B s3_B s3_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0x5555555555555555,4,[2,1,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
 · exact s7_s_2
 · exact s7_s_3
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[8,16,32,64,0x80,0x100,0x200,0x800]
def s7_QM:List Nat:=[1,2,4,0x400,0x1000,0x2000,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 4 4 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65538,3)) else (bif bt v 2 then (65537,3) else (3,3))) else (bif bt v 1 then (2,2) else (0,2)))
def s7s:=Packed.states g_in4 g_bank 10
def s7h:=Packed.hints s7_code
def s7_d_4:=s7s 3 [0x707c50fe81d]
set_option maxHeartbeats 0 in
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s7h 6 4 [0x9a]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide+kernel)
def s7_x_4:=toC16 s7_d_4
set_option maxHeartbeats 0 in
theorem s7_n_4:3=s7_d_4.length:=rfl
def s7_d_5:=s7s 1 [15]
set_option maxHeartbeats 0 in
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nl:=3) (nx:=s7_x_4) (s7h 13 4 [0x16b13280b2eac]) s7_cfg s7_l_4 s7_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T:Nat:=0x9898989898989898
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s8_B s0_B s0_L (by decide+kernel)
def s8_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s8_s_0
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[8,16,0x80]
def s8_QM:List Nat:=[1,2,4,32,64]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 1 31 3 5 32 0x421 0x7fff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s8s:=Packed.states g_in3 g_bank 10
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [7]
set_option maxHeartbeats 0 in
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s8h 2 1 [1]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T:Nat:=0x99b899b899b899b8
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xf000f000f000f000,3,[0,1],true):=mkSlice (w:=12) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0x3333333333333333,3,[2,3,0],false):=mkSlice (w:=0) s9_B s3_B s3_L (by decide+kernel)
theorem s9_s_2:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s9_B s8_B s8_L (by decide+kernel)
theorem s9_s_3:SliceProp true s9_R s9_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s9_B s2_B s2_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xf000f000f000f000,3,[0,1],true),(0x3333333333333333,3,[2,3,0],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
 · exact s9_s_2
 · exact s9_s_3
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[8,16,32,0x80,0x100,0x800,0x1000,0x8000]
def s9_QM:List Nat:=[1,2,4,64,0x200,0x400,0x2000,0x4000]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 4 4 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (65539,4)) else (65541,3)) else (bif bt v 2 then (65538,3) else (65537,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s9s:=Packed.states g_in4 g_bank 10
def s9h:=Packed.hints s9_code
def s9_d_4:=s9s 3 [0x6445df0f88f1f]
set_option maxHeartbeats 0 in
theorem s9_l_4:LevelN true s9_T 4 s9_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s9h 5 4 [0x140dc]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide+kernel)
def s9_x_4:=toC16 s9_d_4
set_option maxHeartbeats 0 in
theorem s9_n_4:3=s9_d_4.length:=rfl
def s9_d_5:=s9s 1 [15]
set_option maxHeartbeats 0 in
theorem s9_l_5:LevelN true s9_T 5 s9_d_5:=levelStep_fast (nl:=3) (nx:=s9_x_4) (s9h 11 4 [0x342143714be]) s9_cfg s9_l_4 s9_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T:Nat:=0xbfa0bfa0bfa0bfa
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s10_B s1_B s1_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,8,16,32,64,0x80,0x100,0x200,0x800]
def s10_QM:List Nat:=[1,4,0x400,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s10s:=Packed.states g_in4 g_bank 10
def s10h:=Packed.hints s10_code
def s10_d_4:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s10h 2 1 [0xc1]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T:Nat:=0x606060606060606
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s11_B s0_B s0_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[1,2],[0,3,4,5,6,7])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,4]
def s11_QM:List Nat:=[1,8,16,32,64,0x80]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 63 2 6 64 65 0xfff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s11s:=Packed.states g_in3 g_bank 10
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [7]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 2 1 [1]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0x9bff98009bff98
def s12_R:List Nat:=[0,1,2,3,4]
def s12_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xf0000000f00000,3,[0,1],true):=mkSlice (w:=20) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0x101010101010101,3,[3,4],false):=mkSlice (w:=0) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0x202020202020202,3,[3,4],false):=mkSlice (w:=1) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_3:SliceProp true s12_R s12_T (0xff000000ff,4,[0,1,2],false):=mkSlice (w:=0) s12_B s8_B s8_L (by decide+kernel)
theorem s12_s_4:SliceProp true s12_R s12_T (0x1111111111111111,4,[2,3,4],false):=mkSlice (w:=0) s12_B s1_B s1_L (by decide+kernel)
theorem s12_s_5:SliceProp true s12_R s12_T (0xf0000000f0,3,[0,1],true):=mkSlice (w:=4) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_6:SliceProp true s12_R s12_T (0x2222222222222222,4,[3,2,4],false):=mkSlice (w:=1) s12_B s6_B s6_L (by decide+kernel)
theorem s12_s_7:SliceProp true s12_R s12_T (0xff00ff00ff00ff,6,[0,1,4,2],false):=mkSlice (w:=0) s12_B s9_B s9_L (by decide+kernel)
theorem s12_s_8:SliceProp true s12_R s12_T (0x3333333333333333,6,[2,0,3,4],false):=mkSlice (w:=0) s12_B s4_B s4_L (by decide+kernel)
theorem s12_s_9:SliceProp true s12_R s12_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false):=mkSlice (w:=2) s12_B s3_B s3_L (by decide+kernel)
theorem s12_s_10:SliceProp true s12_R s12_T (0x33003300330033,3,[4,2,0],false):=mkSlice (w:=0) s12_B s3_B s3_L (by decide+kernel)
theorem s12_s_11:SliceProp true s12_R s12_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false):=mkSlice (w:=1) s12_B s1_B s1_L (by decide+kernel)
theorem s12_s_12:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false):=mkSlice (w:=0) s12_B s7_B s7_L (by decide+kernel)
theorem s12_s_13:SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false):=mkSlice (w:=1) s12_B s10_B s10_L (by decide+kernel)
theorem s12_s_14:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,6,[4,3,0,1],true):=mkSlice (w:=4) s12_B s5_B s5_L (by decide+kernel)
theorem s12_s_15:SliceProp true s12_R s12_T (0xf0f00000f0f0,4,[0,1,3],true):=mkSlice (w:=4) s12_B s11_B s11_L (by decide+kernel)
theorem s12_s_16:SliceProp true s12_R s12_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],false):=mkSlice (w:=6) s12_B s3_B s3_L (by decide+kernel)
theorem s12_s_17:SliceProp true s12_R s12_T (0x3030303030303030,3,[4,0,3],true):=mkSlice (w:=4) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_18:SliceProp true s12_R s12_T (0x505050505050505,4,[3,1,4],false):=mkSlice (w:=0) s12_B s6_B s6_L (by decide+kernel)
theorem s12_s_19:SliceProp true s12_R s12_T (0xf000f000f000f,3,[0,4,1],false):=mkSlice (w:=0) s12_B s2_B s2_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xf0000000f00000,3,[0,1],true),(0x101010101010101,3,[3,4],false),(0x202020202020202,3,[3,4],false),(0xff000000ff,4,[0,1,2],false),(0x1111111111111111,4,[2,3,4],false),(0xf0000000f0,3,[0,1],true),(0x2222222222222222,4,[3,2,4],false),(0xff00ff00ff00ff,6,[0,1,4,2],false),(0x3333333333333333,6,[2,0,3,4],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0x33003300330033,3,[4,2,0],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[4,3,0,1],true),(0xf0f00000f0f0,4,[0,1,3],true),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false),(0x3030303030303030,3,[4,0,3],true),(0x505050505050505,4,[3,1,4],false),(0xf000f000f000f,3,[0,4,1],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
 · exact s12_s_3
 · exact s12_s_4
 · exact s12_s_5
 · exact s12_s_6
 · exact s12_s_7
 · exact s12_s_8
 · exact s12_s_9
 · exact s12_s_10
 · exact s12_s_11
 · exact s12_s_12
 · exact s12_s_13
 · exact s12_s_14
 · exact s12_s_15
 · exact s12_s_16
 · exact s12_s_17
 · exact s12_s_18
 · exact s12_s_19
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(7,[(3,1,3)]),(10,[]),(11,[]),(12,[]),(12,[(1,1,2)]),(13,[]),(8,[(1,0,2)]),(14,[]),(7,[(1,0,1)]),(15,[]),(16,[]),(7,[(2,0,1)]),(17,[]),(18,[]),(8,[(1,2,3)]),(8,[(3,2,3)]),(19,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,23],[0,1,2,5,6,18,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[8,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x800000]
def s12_QM:List Nat:=[1,2,4,32,64,0x40000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 27 27 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (28,9) else (27,9)) else (bif bt v 8 then (25,9) else (24,9))) else (bif bt v 7 then (65542,8) else (35,8))) else (bif bt v 6 then (bif bt v 7 then (23,8) else (19,8)) else (65544,7))) else (bif bt v 5 then (bif bt v 6 then (65541,7) else (22,7)) else (bif bt v 6 then (21,7) else (20,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (18,7) else (17,7)) else (bif bt v 6 then (16,7) else (15,7))) else (bif bt v 5 then (14,6) else (13,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (12,6) else (11,6)) else (bif bt v 5 then (10,6) else (8,6))) else (bif bt v 4 then (65540,5) else (65537,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (9,5) else (7,5)) else (bif bt v 4 then (6,5) else (5,5))) else (bif bt v 3 then (bif bt v 4 then (2,5) else (1,5)) else (65539,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (4,4) else (3,4)) else (0,3)) else (65538,2)))
def s12s:=Packed.states g_in5 g_bank 10
def s12h:=Packed.hints s12_code
def s12_d_5:=s12s 2 [0x1614328ac43251]
set_option maxHeartbeats 0 in
theorem s12_l_5:LevelN true s12_T 5 s12_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s12h 28 27 [0xf7ade57af0df340799,0x1d48a548b5d62548ad]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide+kernel)
def s12_x_5:=toC16 s12_d_5
set_option maxHeartbeats 0 in
theorem s12_n_5:2=s12_d_5.length:=rfl
def s12_d_6:=s12s 29 [0x4797c508f2dac11e5d,0xe2dac7c5d11e18be00,0x44567c18be01f17c53,0x88b4406a9688682d10,0xc8ed6682c8d5445ad0,0x354b6b06a964a18ed0,0x96d46ac2d8d50c5b00,0xbc3585d582c4bab147,0xab0b2b1e397563c52e,0xcb1dbc91dac51e5951,3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s12_l_6:LevelN true s12_T 6 s12_d_6:=levelStep_fast (nl:=2) (nx:=s12_x_5) (s12h 451 27 [0x3d03b8f77ee2767c35,0xfdc52467b87a3c7a5c,0x992e1ed2698f1ee29e,0x3301d9cfad4c4a2e5f,0x3c04f70f478f9f56a9,0x992e9f4678994801e3,0x6665c4f12cca72ad7,0x999d6064c5d6253334,0x44e247b00bdc85675a,0x44ceb413da9c3e29a4,0x421b0abdef58a7d3ac,0x20933242b3262e2156,0xf6bd7ef815809713fd,0x5744571d75ebe7296f,0x9fff5913af48028f66,0x9d52eaf7bc25664e88,0xff32a532a4017a9005,0xf777defefaf5fd9884,0x9a6fbd9b7deb7621bf,0xf5fa4223202ac0e8d7,0xa42df529b6a248c8aa,0x7deb244373a529009e,0xfdeb51ef77ee837cdb,0x92e9d484b24c4709de,0x480cf70f478f1e9f3d,0x437c2d8e59221b9f39,0x27f8aaee26fbd6c44,0x813ccbffac49cc53ce,0xa40167948adf7ad895,0xd7a5d02b14bd7e73de,0xeb815e7292f815cd2b,0x7c4c264ccd4]) s12_cfg s12_l_5 s12_n_5 rfl (by decide+kernel)
def s12_x_6:=toC16 s12_d_6
set_option maxHeartbeats 0 in
theorem s12_n_6:29=s12_d_6.length:=rfl
def s12_d_7:=s12s 21 [0xf203e203f7c3f11e3f,0xc3f6c3fdc3f443e443,0x83f1aa3bd03b1ae3f3,0xbc83fb43f103d583d5,0xc3f003f483b143]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s12_l_7:LevelN true s12_T 7 s12_d_7:=levelStep_fast (nl:=29) (nx:=s12_x_6) (s12h 545 27 [0x5cbf7172fa24787695,0xc7dc8ec63df7172fdc,0x756bdd5af756b8247d,0x8e791be3432393acaf,0x959a2186de6b74c8e7,0x9a11bba0ee6d93336a,0x95202a23479c8f3966,0x592018fdad14077368,0xb4fdbe259850f353e2,0x14da2266d3399850f0,0x4a4694b25cd3f69893,0xc3e24c5368952e11a3,0xb8f8c3ca2ff00ca718,0xcf1219412951170a70,0x172094e610e026f625,0xb0c381db7b323e21e1,0x70f8c35117f88670b,0x3948a51dfc7bea806e,0xe821cdb9058cb2c71f,0x2efec0e20718e39620,0x59058cbad7bbeecf7f,0x4965f6fe7f8963ac7,0x75aa5d5af756bdc034,0x8c6165be7996bbd09,0xc79cb71a59ccdb32cd,0x1b3a53b34d08c3c221,0x1ce353cda25498f9f1,0x910b6b85b240309602,0x1209314da254b80680,0x84280580842c7202e5,0x2a09e0a2bb86a2d278,0xbfffd7b18b2d0612e4,0xdc06b324d36e236b95,0xc620e621c729526180,0x6b324c03404883b401,0xfe5afcd5f9fc064980,0xf0b35035ef10b35814,0xff42664999266485a0,0x3c55bf857f2b7e66fe,3]) s12_cfg s12_l_6 s12_n_6 rfl (by decide+kernel)
def s12_x_7:=toC16 s12_d_7
set_option maxHeartbeats 0 in
theorem s12_n_7:21=s12_d_7.length:=rfl
def s12_d_8:=s12s 1 [31]
set_option maxHeartbeats 0 in
theorem s12_l_8:LevelN true s12_T 8 s12_d_8:=levelStep_fast (nl:=21) (nx:=s12_x_7) (s12h 42 27 [0xed3e7da3b76e3967cb,0xa32cfb4639636e59f3,0xdb8ed18e36ed19632d,0xda36b71]) s12_cfg s12_l_7 s12_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 9 := lowSearch s12_B s12_l_8 (by decide +kernel)

def s13_T:Nat:=0x1818181818181818
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
def s13_Z:List SliceD:=[]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=fun _ h=>by cases h
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[3,4],[0,1,2,5,6,7])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide+kernel)
def s13_PM:List Nat:=[8,16]
def s13_QM:List Nat:=[1,2,4,32,64,0x80]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 0 0 63 2 6 64 65 0xfff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s13s:=Packed.states g_in3 g_bank 10
def s13h:=Packed.hints s13_code
def s13_d_2:=s13s 15 [0x516a4c5a911623c114,0x91a58c6bcd1aa5c5a9,0x8e7a23ac4e24f3c68d,0xd5a444eb8e1ce38c9]
set_option maxHeartbeats 0 in
theorem s13_l_2:LevelN true s13_T 2 s13_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 0 [0]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide+kernel)
def s13_x_2:=toC16 s13_d_2
set_option maxHeartbeats 0 in
theorem s13_n_2:15=s13_d_2.length:=rfl
def s13_d_3:=s13s 12 [0x48f603df0f11e3c10f,0x3fa0fb03e70f343c6,0x1aa3e90fd]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=15) (nx:=s13_x_2) (s13h 12 0 [0x340d00d]) s13_cfg s13_l_2 s13_n_2 rfl (by decide+kernel)
def s13_x_3:=toC16 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3:12=s13_d_3.length:=rfl
def s13_d_4:=s13s 1 [7]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=12) (nx:=s13_x_3) (s13h 6 0 [0]) s13_cfg s13_l_3 s13_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T:Nat:=0x9a809a809a809a8
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xf000f000f000f00,3,[0,1],true):=mkSlice (w:=8) s14_B s0_B s0_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s14_B s3_B s3_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0x3333333333333333,5,[0,2,3],false):=mkSlice (w:=0) s14_B s13_B s13_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xf000f000f000f00,3,[0,1],true),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0x3333333333333333,5,[0,2,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(2,[(2,0,1)]),(2,[(0,0,2)]),(2,[(1,0,1)]),(2,[(3,0,2)]),(2,[(2,0,1),(3,3,2)])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[3,5,7,8,11],[0,1,2,4,6,9,10,12,13,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[8,32,0x80,0x100,0x800]
def s14_QM:List Nat:=[1,2,4,16,64,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 8 8 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (9,6) else (8,6)) else (65541,5)) else (bif bt v 4 then (10,5) else (5,5))) else (bif bt v 3 then (bif bt v 4 then (4,5) else (3,5)) else (65544,4))) else (bif bt v 2 then (bif bt v 3 then (65540,4) else (65539,4)) else (bif bt v 3 then (65538,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def s14s:=Packed.states g_in4 g_bank 10
def s14h:=Packed.hints s14_code
def s14_d_2:=s14s 2 [0x41653ae61a0b28e730,3]
set_option maxHeartbeats 0 in
theorem s14_l_2:LevelN true s14_T 2 s14_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s14h 1 8 [0]) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide+kernel)
def s14_x_2:=toC16 s14_d_2
set_option maxHeartbeats 0 in
theorem s14_n_2:2=s14_d_2.length:=rfl
def s14_d_3:=s14s 7 [0x71c682ca43a0b2ce31,0x1ce59a0ebce38d039e,0x687aa4af4f412a99]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=2) (nx:=s14_x_2) (s14h 6 8 [0xfdf30]) s14_cfg s14_l_2 s14_n_2 rfl (by decide+kernel)
def s14_x_3:=toC16 s14_d_3
set_option maxHeartbeats 0 in
theorem s14_n_3:7=s14_d_3.length:=rfl
def s14_d_4:=s14s 7 [0x6e89c525945cb2ce27,0xa1eb96a99d05ba0739,0x683ae5b]
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=7) (nx:=s14_x_3) (s14h 32 8 [0xe2a1fe3e023a605e18,0x6fc0383ac1fa]) s14_cfg s14_l_3 s14_n_3 rfl (by decide+kernel)
def s14_x_4:=toC16 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4:7=s14_d_4.length:=rfl
def s14_d_5:=s14s 5 [0xd28a3e7647e70f9a1f,0x681]
set_option maxHeartbeats 0 in
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nl:=7) (nx:=s14_x_4) (s14h 66 8 [0x8244b5632234ea04a0,0x881569bb1930b51231,0x99749150b4547aa0da,0x2c82321]) s14_cfg s14_l_4 s14_n_4 rfl (by decide+kernel)
def s14_x_5:=toC16 s14_d_5
set_option maxHeartbeats 0 in
theorem s14_n_5:5=s14_d_5.length:=rfl
def s14_d_6:=s14s 1 [15]
set_option maxHeartbeats 0 in
theorem s14_l_6:LevelN true s14_T 6 s14_d_6:=levelStep_fast (nl:=5) (nx:=s14_x_5) (s14h 16 8 [0x68523847060cd1]) s14_cfg s14_l_5 s14_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T:Nat:=0x782078207820782
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xaa00aa00aa00aa,3,[1,2],true):=mkSlice (w:=1) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0xcccccccccccccccc,5,[0,2,3],false):=mkSlice (w:=2) s15_B s13_B s13_L (by decide+kernel)
theorem s15_s_2:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s15_B s3_B s3_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xaa00aa00aa00aa,3,[1,2],true),(0xcccccccccccccccc,5,[0,2,3],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s15_s_0
 · exact s15_s_1
 · exact s15_s_2
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(1,[(2,0,1)]),(1,[(1,1,2)]),(1,[(0,0,1)]),(1,[(2,1,2)]),(1,[(2,0,1),(1,3,2)])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[1,7,8,9,10],[0,2,3,4,5,6,11,12,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,0x80,0x100,0x200,0x400]
def s15_QM:List Nat:=[1,4,8,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 8 8 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (12,6) else (9,6)) else (bif bt v 5 then (8,6) else (5,6))) else (bif bt v 4 then (65544,5) else (3,5))) else (bif bt v 3 then (65541,4) else (65540,4))) else (bif bt v 2 then (bif bt v 3 then (65539,4) else (1,4)) else (65538,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (2,3)) else (0,2)))
def s15s:=Packed.states g_in4 g_bank 10
def s15h:=Packed.hints s15_code
def s15_d_2:=s15s 2 [0x8c8211260466f0230]
set_option maxHeartbeats 0 in
theorem s15_l_2:LevelN true s15_T 2 s15_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s15h 1 8 [0]) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide+kernel)
def s15_x_2:=toC16 s15_d_2
set_option maxHeartbeats 0 in
theorem s15_n_2:2=s15_d_2.length:=rfl
def s15_d_3:=s15s 7 [0x4112de0538e2f29b29,0x40422671c1db044af6,0x119044846414e3]
set_option maxHeartbeats 0 in
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nl:=2) (nx:=s15_x_2) (s15h 6 8 [0x3f797]) s15_cfg s15_l_2 s15_n_2 rfl (by decide+kernel)
def s15_x_3:=toC16 s15_d_3
set_option maxHeartbeats 0 in
theorem s15_n_3:7=s15_d_3.length:=rfl
def s15_d_4:=s15s 7 [0x129d2dbc08b4129b2d,0x33389c14e2c04224b4,0x119172]
set_option maxHeartbeats 0 in
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nl:=7) (nx:=s15_x_3) (s15h 33 8 [0xc6055c650c7a9afc7,0xc0b7b06f4fdf]) s15_cfg s15_l_3 s15_n_3 rfl (by decide+kernel)
def s15_x_4:=toC16 s15_d_4
set_option maxHeartbeats 0 in
theorem s15_n_4:7=s15_d_4.length:=rfl
def s15_d_5:=s15s 5 [0x1f143f387c648f821d,36]
set_option maxHeartbeats 0 in
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nl:=7) (nx:=s15_x_4) (s15h 55 8 [0x35290cf1313192f7d5,0x576441f9c098da19d2,0x4849a8e2cc462003]) s15_cfg s15_l_4 s15_n_4 rfl (by decide+kernel)
def s15_x_5:=toC16 s15_d_5
set_option maxHeartbeats 0 in
theorem s15_n_5:5=s15_d_5.length:=rfl
def s15_d_6:=s15s 1 [15]
set_option maxHeartbeats 0 in
theorem s15_l_6:LevelN true s15_T 6 s15_d_6:=levelStep_fast (nl:=5) (nx:=s15_x_5) (s15h 14 8 [0x2e19502631ae5]) s15_cfg s15_l_5 s15_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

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
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[2,3,4,5,7],[0,1,6])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[4,8,16,32,0x80]
def s16_QM:List Nat:=[1,2,64]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 1 7 5 3 8 0x1249 0x7fff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s16s:=Packed.states g_in3 g_bank 10
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [7]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 2 1 [1]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T:Nat:=0x1e1e1e1e1e1e1e1e
def s17_R:List Nat:=[0,1,2]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s17_B s0_B s0_L (by decide+kernel)
def s17_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,4,8,16]
def s17_QM:List Nat:=[1,32,64,0x80]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 15 4 4 16 0x1111 0xffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s17s:=Packed.states g_in3 g_bank 10
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [7]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 2 1 [1]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:Nat:=0x8bfc8bfc8bfc8bfc
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_1:SliceProp true s18_R s18_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s18_B s17_B s17_L (by decide+kernel)
theorem s18_s_2:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s18_B s16_B s16_L (by decide+kernel)
def s18_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s18_s_0
 · exact s18_s_1
 · exact s18_s_2
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,5,6,7,8,9,11,15],[0,1,10,12,13,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[4,8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def s18_QM:List Nat:=[1,2,0x400,0x1000,0x2000,0x4000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65540,2)) else (bif bt v 1 then (65538,2) else (0,2)))
def s18s:=Packed.states g_in4 g_bank 10
def s18h:=Packed.hints s18_code
def s18_d_5:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_5:LevelN true s18_T 5 s18_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s18h 8 3 [0x43684768]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T:Nat:=0x8282828282828282
def s19_R:List Nat:=[0,1,2]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,3,[1,2],true):=mkSlice (w:=1) s19_B s0_B s0_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],true)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s19_s_0
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[1,7],[0,2,3,4,5,6])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[2,0x80]
def s19_QM:List Nat:=[1,4,8,16,32,64]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 1 1 63 2 6 64 65 0xfff s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s19s:=Packed.states g_in3 g_bank 10
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 1 [7]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 2 1 [1]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T:Nat:=0x8782878287828782
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xaa00aa00aa00aa00,3,[1,2],true):=mkSlice (w:=9) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s20_B s8_B s8_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s20_B s19_B s19_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xaa00aa00aa00aa00,3,[1,2],true),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[1,7,8,9,10,15],[0,2,3,4,5,6,11,12,13,14])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,0x80,0x100,0x200,0x400,0x8000]
def s20_QM:List Nat:=[1,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (0,2)) else (65538,1))
def s20s:=Packed.states g_in4 g_bank 10
def s20h:=Packed.hints s20_code
def s20_d_5:=s20s 1 [15]
set_option maxHeartbeats 0 in
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s20h 7 3 [0x604c3d9]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T:Nat:=0xbebebebebebebebe
def s21_R:List Nat:=[0,1,2]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s21_B s0_B s0_L (by decide+kernel)
def s21_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,7],[0,6])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,4,8,16,32,0x80]
def s21_QM:List Nat:=[1,64]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 1 3 6 2 4 0x555 0xfff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s21s:=Packed.states g_in3 g_bank 10
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 1 [7]
set_option maxHeartbeats 0 in
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s21h 2 1 [1]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T:Nat:=0x87888200878882
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xaa000000aa0000,3,[1,2],true):=mkSlice (w:=17) s22_B s0_B s0_L (by decide+kernel)
theorem s22_s_1:SliceProp true s22_R s22_T (0xcc000000cc0000,3,[0,2],true):=mkSlice (w:=18) s22_B s0_B s0_L (by decide+kernel)
theorem s22_s_2:SliceProp true s22_R s22_T (0xa0a00000a0a,3,[1,3],true):=mkSlice (w:=1) s22_B s0_B s0_L (by decide+kernel)
theorem s22_s_3:SliceProp true s22_R s22_T (0xff000000ff,4,[0,1,2],false):=mkSlice (w:=0) s22_B s19_B s19_L (by decide+kernel)
theorem s22_s_4:SliceProp true s22_R s22_T (0xaa000000aa,3,[1,2],true):=mkSlice (w:=1) s22_B s0_B s0_L (by decide+kernel)
theorem s22_s_5:SliceProp true s22_R s22_T (0xf0f00000f0f,4,[0,1,3],false):=mkSlice (w:=0) s22_B s19_B s19_L (by decide+kernel)
theorem s22_s_6:SliceProp true s22_R s22_T (0xcccccccccccccccc,7,[0,2,3,4],false):=mkSlice (w:=2) s22_B s14_B s14_L (by decide+kernel)
theorem s22_s_7:SliceProp true s22_R s22_T (0xcc00cc00cc00cc,4,[0,2,4],false):=mkSlice (w:=2) s22_B s8_B s8_L (by decide+kernel)
theorem s22_s_8:SliceProp true s22_R s22_T (0xaaaa0000aaaa,4,[2,3,1],true):=mkSlice (w:=1) s22_B s17_B s17_L (by decide+kernel)
theorem s22_s_9:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false):=mkSlice (w:=0) s22_B s15_B s15_L (by decide+kernel)
theorem s22_s_10:SliceProp true s22_R s22_T (0x8888888888888888,3,[2,3,4],false):=mkSlice (w:=3) s22_B s3_B s3_L (by decide+kernel)
theorem s22_s_11:SliceProp true s22_R s22_T (0xcccc0000cccc0000,4,[3,0,2],true):=mkSlice (w:=18) s22_B s21_B s21_L (by decide+kernel)
theorem s22_s_12:SliceProp true s22_R s22_T (0xaaaaaaaaaaaaaaaa,6,[4,3,2,1],true):=mkSlice (w:=1) s22_B s18_B s18_L (by decide+kernel)
theorem s22_s_13:SliceProp true s22_R s22_T (0xff00ff00ff00ff,6,[0,1,2,4],false):=mkSlice (w:=0) s22_B s20_B s20_L (by decide+kernel)
theorem s22_s_14:SliceProp true s22_R s22_T (0xa0a0a0a0a0a0a0a,4,[4,1,3],true):=mkSlice (w:=1) s22_B s16_B s16_L (by decide+kernel)
theorem s22_s_15:SliceProp true s22_R s22_T (0xf000f000f000f,3,[4,0,1],false):=mkSlice (w:=0) s22_B s3_B s3_L (by decide+kernel)
theorem s22_s_16:SliceProp true s22_R s22_T (0xc0c0c0c0c0c0c0c,5,[0,3,4],false):=mkSlice (w:=2) s22_B s13_B s13_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xaa000000aa0000,3,[1,2],true),(0xcc000000cc0000,3,[0,2],true),(0xa0a00000a0a,3,[1,3],true),(0xff000000ff,4,[0,1,2],false),(0xaa000000aa,3,[1,2],true),(0xf0f00000f0f,4,[0,1,3],false),(0xcccccccccccccccc,7,[0,2,3,4],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0xaaaa0000aaaa,4,[2,3,1],true),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false),(0x8888888888888888,3,[2,3,4],false),(0xcccc0000cccc0000,4,[3,0,2],true),(0xaaaaaaaaaaaaaaaa,6,[4,3,2,1],true),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xa0a0a0a0a0a0a0a,4,[4,1,3],true),(0xf000f000f000f,3,[4,0,1],false),(0xc0c0c0c0c0c0c0c,5,[0,3,4],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s22_s_0
 · exact s22_s_1
 · exact s22_s_2
 · exact s22_s_3
 · exact s22_s_4
 · exact s22_s_5
 · exact s22_s_6
 · exact s22_s_7
 · exact s22_s_8
 · exact s22_s_9
 · exact s22_s_10
 · exact s22_s_11
 · exact s22_s_12
 · exact s22_s_13
 · exact s22_s_14
 · exact s22_s_15
 · exact s22_s_16
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(2,0,2)]),(7,[]),(8,[]),(6,[(1,1,2)]),(6,[]),(9,[]),(9,[(0,0,1)]),(6,[(1,1,2),(2,0,2)]),(10,[]),(11,[]),(12,[]),(13,[]),(9,[(2,0,2)]),(14,[]),(15,[]),(6,[(1,1,2),(3,4,0)]),(9,[(0,0,1),(2,4,2)]),(9,[(0,0,1),(2,0,2)]),(16,[]),(6,[(1,1,2),(0,4,0)]),(9,[(0,0,1),(1,4,2)]),(9,[(0,0,1),(2,0,2),(1,5,3)]),(6,[(2,0,2),(3,4,3),(1,1,2)]),(6,[(2,0,2),(1,1,2),(0,0,5)]),(9,[(0,0,1),(1,4,2),(2,0,2)])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,7,11,15,16,17,18,23],[0,2,3,4,5,6,8,9,10,12,13,14,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,0x80,0x800,0x8000,0x10000,0x20000,0x40000,0x800000]
def s22_QM:List Nat:=[1,4,8,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 31 31 0xffffff 8 24 0x1000000 (ofL [0x1000001000001,0x1000001000,0x1000001000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (34,7) else (31,7)) else (bif bt v 6 then (24,7) else (21,7))) else (bif bt v 5 then (bif bt v 6 then (20,7) else (5,7)) else (65544,6))) else (bif bt v 4 then (bif bt v 5 then (17,6) else (16,6)) else (bif bt v 5 then (14,6) else (11,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (7,6) else (4,6)) else (bif bt v 5 then (3,6) else (1,6))) else (bif bt v 4 then (65539,5) else (2,5)))) else (bif bt v 2 then (bif bt v 3 then (65542,4) else (65541,4)) else (bif bt v 3 then (65540,4) else (65537,4)))) else (bif bt v 1 then (65538,2) else (0,2)))
def s22s:=Packed.states g_in5 g_bank 10
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 2 [0x1ed8e4829954470]
set_option maxHeartbeats 0 in
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 31 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide+kernel)
def s22_x_3:=toC16 s22_d_3
set_option maxHeartbeats 0 in
theorem s22_n_3:2=s22_d_3.length:=rfl
def s22_d_4:=s22s 11 [0x451c4c9c4519513271,0x2a89202810992ce901,0xb48105140912405023,0x228114744901409121,0x6482822ce7820a654b,0x228e59cf051d0d9]
set_option maxHeartbeats 0 in
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nl:=2) (nx:=s22_x_3) (s22h 18 31 [0xc465960cbefc46308b,0xc60af]) s22_cfg s22_l_3 s22_n_3 rfl (by decide+kernel)
def s22_x_4:=toC16 s22_d_4
set_option maxHeartbeats 0 in
theorem s22_n_4:11=s22_d_4.length:=rfl
def s22_d_5:=s22s 11 [0x4c14084c9c49024474,0x4654f228122380db04,0x486cf24145023c8a0,0xa0459cf02811473c8a,0x1487511c851dd218]
set_option maxHeartbeats 0 in
theorem s22_l_5:LevelN true s22_T 5 s22_d_5:=levelStep_fast (nl:=11) (nx:=s22_x_4) (s22h 83 31 [0x7dcdb2630bb0050558,0x383cf3ef896501987f,0x77b04d417f8bf25a1f,0xa30bf7c45119abca4,0x56db9022dbdf626a0b,0xc5589d59fc0c305258,0x18c5]) s22_cfg s22_l_4 s22_n_4 rfl (by decide+kernel)
def s22_x_5:=toC16 s22_d_5
set_option maxHeartbeats 0 in
theorem s22_n_5:11=s22_d_5.length:=rfl
def s22_d_6:=s22s 11 [0x9117010992e92045d,0x78db178a04590478b8,0xb6290e96c522299dd1,0xa0c531459c]
set_option maxHeartbeats 0 in
theorem s22_l_6:LevelN true s22_T 6 s22_d_6:=levelStep_fast (nl:=11) (nx:=s22_x_5) (s22h 195 31 [0x8045840c88a014e4e7,0x6113cf32a17724e4aa,0xa024ac92b24f3cfb9b,0x9a5904a2565420235,0x70e4935b30252a43f,0x5993dc830d26d22461,0xac4c690211fda0f3c2,0xef017c36be2f2194c6,0x802b44cae846f6e045,0xa6f90e39ab0231fcde,0x21b3de00a9050e4921,0x4fcb720c393fbf78c3,0x17f13586433f26f909,0x9d6d]) s22_cfg s22_l_5 s22_n_5 rfl (by decide+kernel)
def s22_x_6:=toC16 s22_d_6
set_option maxHeartbeats 0 in
theorem s22_n_6:11=s22_d_6.length:=rfl
def s22_d_7:=s22s 7 [0x3b3c3fdc3f443f043d,0xc3f003f14]
set_option maxHeartbeats 0 in
theorem s22_l_7:LevelN true s22_T 7 s22_d_7:=levelStep_fast (nl:=11) (nx:=s22_x_6) (s22h 140 31 [0x29b31836d9e4c96cdf,0xa2fa25b40425c6579,0xd0108138388e94774e,0xc09327af1fd9fc229f,0xd6f8597cc997d18f6c,0xf030ce2fa30557d12b,0x9dd29b9f8b9fc7f2fa,0x1fd18104059de4ee9a,0xe2d2f8ac2b10b798f1,0x78c5b48766ae4aeb9b,0x54028bee2caf849]) s22_cfg s22_l_6 s22_n_6 rfl (by decide+kernel)
def s22_x_7:=toC16 s22_d_7
set_option maxHeartbeats 0 in
theorem s22_n_7:7=s22_d_7.length:=rfl
def s22_d_8:=s22s 1 [31]
set_option maxHeartbeats 0 in
theorem s22_l_8:LevelN true s22_T 8 s22_d_8:=levelStep_fast (nl:=7) (nx:=s22_x_7) (s22h 25 31 [0x5c5715f791e4ae894d,0xee3b94388e3bc63571,0]) s22_cfg s22_l_7 s22_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T:Nat:=0x9890989098909890
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xf000f000f000f0,3,[0,1],true):=mkSlice (w:=4) s23_B s0_B s0_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s23_B s8_B s8_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xf000f000f000f0,3,[0,1],true),(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[16,0x80,0x800,0x1000,0x8000]
def s23_QM:List Nat:=[1,2,4,8,32,64,0x100,0x200,0x400,0x2000,0x4000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (bif bt v 2 then (65538,3) else (65537,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s23s:=Packed.states g_in4 g_bank 10
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 3 [0x52e36a4c6c47822c]
set_option maxHeartbeats 0 in
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 2 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide+kernel)
def s23_x_3:=toC16 s23_d_3
set_option maxHeartbeats 0 in
theorem s23_n_3:3=s23_d_3.length:=rfl
def s23_d_4:=s23s 4 [0x603ef87c478f821f]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=3) (nx:=s23_x_3) (s23h 14 2 [0x221120198]) s23_cfg s23_l_3 s23_n_3 rfl (by decide+kernel)
def s23_x_4:=toC16 s23_d_4
set_option maxHeartbeats 0 in
theorem s23_n_4:4=s23_d_4.length:=rfl
def s23_d_5:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_5:LevelN true s23_T 5 s23_d_5:=levelStep_fast (nl:=4) (nx:=s23_x_4) (s23h 11 2 [0x563a51d3f]) s23_cfg s23_l_4 s23_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T:Nat:=0x35a035a035a035a
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xcc00cc00cc00cc,3,[0,2],false):=mkSlice (w:=2) s24_B s0_B s0_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s24_B s6_B s6_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s24_B s17_B s17_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xcc00cc00cc00cc,3,[0,2],false),(0x5555555555555555,4,[2,1,3],false),(0x3333333333333333,4,[0,3,2],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,8,16,64,0x100,0x200]
def s24_QM:List Nat:=[1,4,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (0,2)) else (65538,1))
def s24s:=Packed.states g_in4 g_bank 10
def s24h:=Packed.hints s24_code
def s24_d_5:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s24h 8 3 [0x240cca87]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T:Nat:=0xa8d8a8d8a8d8a8d8
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0x3030303030303030,3,[0,3],true):=mkSlice (w:=4) s25_B s0_B s0_L (by decide+kernel)
theorem s25_s_1:SliceProp true s25_R s25_T (0x3333333333333333,4,[2,0,3],false):=mkSlice (w:=0) s25_B s19_B s19_L (by decide+kernel)
theorem s25_s_2:SliceProp true s25_R s25_T (0xff00ff00ff00ff,3,[1,2,0],false):=mkSlice (w:=0) s25_B s2_B s2_L (by decide+kernel)
theorem s25_s_3:SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true):=mkSlice (w:=4) s25_B s6_B s6_L (by decide+kernel)
def s25_Z:List SliceD:=[(0x3030303030303030,3,[0,3],true),(0x3333333333333333,4,[2,0,3],false),(0xff00ff00ff00ff,3,[1,2,0],false),(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s25_s_0
 · exact s25_s_1
 · exact s25_s_2
 · exact s25_s_3
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[3,4,6,7,11,13,15],[0,1,2,5,8,9,10,12,14])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[8,16,64,0x80,0x800,0x2000,0x8000]
def s25_QM:List Nat:=[1,2,4,32,0x100,0x200,0x400,0x1000,0x4000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 4 4 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (65541,4)) else (65540,3)) else (bif bt v 2 then (65538,3) else (2,3))) else (bif bt v 1 then (bif bt v 2 then (1,3) else (0,3)) else (65537,2)))
def s25s:=Packed.states g_in4 g_bank 10
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 2 [0x310dbdd1d]
set_option maxHeartbeats 0 in
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 4 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide+kernel)
def s25_x_3:=toC16 s25_d_3
set_option maxHeartbeats 0 in
theorem s25_n_3:2=s25_d_3.length:=rfl
def s25_d_4:=s25s 3 [0x887c80fbe1d]
set_option maxHeartbeats 0 in
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nl:=2) (nx:=s25_x_3) (s25h 6 4 [0xb99a]) s25_cfg s25_l_3 s25_n_3 rfl (by decide+kernel)
def s25_x_4:=toC16 s25_d_4
set_option maxHeartbeats 0 in
theorem s25_n_4:3=s25_d_4.length:=rfl
def s25_d_5:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_5:LevelN true s25_T 5 s25_d_5:=levelStep_fast (nl:=3) (nx:=s25_x_4) (s25h 10 4 [0x26a3e42a1e]) s25_cfg s25_l_4 s25_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T:Nat:=0x8882888288828882
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,4,[2,3,1],true):=mkSlice (w:=1) s26_B s17_B s17_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[2,3,1],true)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[1,7,11,15],[0,2,3,4,5,6,8,9,10,12,13,14])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[2,0x80,0x800,0x8000]
def s26_QM:List Nat:=[1,4,8,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s26s:=Packed.states g_in4 g_bank 10
def s26h:=Packed.hints s26_code
def s26_d_4:=s26s 1 [15]
set_option maxHeartbeats 0 in
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s26h 2 1 [0x181]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T:Nat:=0xebeaebeaebeaebea
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s27_B s11_B s11_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[1,2,0],true)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s27_s_0
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,6,7,8,9,11,13,14,15],[0,2,4,10,12])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,8,32,64,0x80,0x100,0x200,0x800,0x2000,0x4000,0x8000]
def s27_QM:List Nat:=[1,4,16,0x400,0x1000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s27s:=Packed.states g_in4 g_bank 10
def s27h:=Packed.hints s27_code
def s27_d_4:=s27s 1 [15]
set_option maxHeartbeats 0 in
theorem s27_l_4:LevelN true s27_T 4 s27_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s27h 2 1 [0x141]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T:Nat:=0xeac8e5c0eac8e5c0
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f,6,[0,4,3,1],false):=mkSlice (w:=0) s28_B s23_B s23_L (by decide+kernel)
theorem s28_s_1:SliceProp true s28_R s28_T (0xff00ff00ff00ff00,6,[4,1,0,2],true):=mkSlice (w:=8) s28_B s24_B s24_L (by decide+kernel)
theorem s28_s_2:SliceProp true s28_R s28_T (0xffff0000ffff,6,[2,1,3,0],false):=mkSlice (w:=0) s28_B s25_B s25_L (by decide+kernel)
theorem s28_s_3:SliceProp true s28_R s28_T (0x3333333333333333,5,[3,0,2,4],false):=mkSlice (w:=0) s28_B s26_B s26_L (by decide+kernel)
theorem s28_s_4:SliceProp true s28_R s28_T (0xcccccccccccccccc,5,[2,0,4,3],false):=mkSlice (w:=2) s28_B s27_B s27_L (by decide+kernel)
def s28_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,6,[0,4,3,1],false),(0xff00ff00ff00ff00,6,[4,1,0,2],true),(0xffff0000ffff,6,[2,1,3,0],false),(0x3333333333333333,5,[3,0,2,4],false),(0xcccccccccccccccc,5,[2,0,4,3],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s28_s_0
 · exact s28_s_1
 · exact s28_s_2
 · exact s28_s_3
 · exact s28_s_4
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[6,7,8,10,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,9,11,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[64,0x80,0x100,0x400,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s28_QM:List Nat:=[1,2,4,8,16,32,0x200,0x800,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 5 5 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65538,3) else (4,3)) else (bif bt v 2 then (3,3) else (2,3))) else (bif bt v 1 then (bif bt v 2 then (1,3) else (0,3)) else (65540,2)))
def s28s:=Packed.states g_in5 g_bank 10
def s28h:=Packed.hints s28_code
def s28_d_7:=s28s 1 [31]
set_option maxHeartbeats 0 in
theorem s28_l_7:LevelN true s28_T 7 s28_d_7:=levelStep_fast (nl:=0) (nx:=[]) (s28h 20 5 [0x65e826104c2add]) s28_cfg (LevelN_nil true s28_T 6) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T:Nat:=0x6a6a6a6a6a6a6a6a
def s29_R:List Nat:=[0,1,2]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s29_B s0_B s0_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s29_s_0
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,8,32,64]
def s29_QM:List Nat:=[1,4,16,0x80]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 1 1 15 4 4 16 0x1111 0xffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s29s:=Packed.states g_in3 g_bank 10
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 1 [7]
set_option maxHeartbeats 0 in
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s29h 2 1 [1]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T:Nat:=0x2c2c2c2c2c2c2c2c
def s30_R:List Nat:=[0,1,2]
def s30_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s30_B s0_B s0_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[4,8,32]
def s30_QM:List Nat:=[1,2,16,64,0x80]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 1 31 3 5 32 0x421 0x7fff s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s30s:=Packed.states g_in3 g_bank 10
def s30h:=Packed.hints s30_code
def s30_d_3:=s30s 1 [7]
set_option maxHeartbeats 0 in
theorem s30_l_3:LevelN true s30_T 3 s30_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s30h 2 1 [1]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T:Nat:=0x1af01af01af01af0
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s31_B s6_B s6_L (by decide+kernel)
theorem s31_s_1:SliceProp true s31_R s31_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s31_B s0_B s0_L (by decide+kernel)
theorem s31_s_2:SliceProp true s31_R s31_T (0x3333333333333333,4,[2,0,3],false):=mkSlice (w:=0) s31_B s29_B s29_L (by decide+kernel)
theorem s31_s_3:SliceProp true s31_R s31_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s31_B s30_B s30_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0x8888888888888888,3,[2,3],false),(0x3333333333333333,4,[2,0,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s31_s_0
 · exact s31_s_1
 · exact s31_s_2
 · exact s31_s_3
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[16,32,64,0x80,0x200,0x800,0x1000]
def s31_QM:List Nat:=[1,2,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 4 4 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65538,2)) else (bif bt v 1 then (3,2) else (0,2)))
def s31s:=Packed.states g_in4 g_bank 10
def s31h:=Packed.hints s31_code
def s31_d_5:=s31s 1 [15]
set_option maxHeartbeats 0 in
theorem s31_l_5:LevelN true s31_T 5 s31_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s31h 10 4 [0x44a0470464b]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T:Nat:=0xaad8aad8aad8aad8
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true):=mkSlice (w:=4) s32_B s6_B s6_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def s32_QM:List Nat:=[1,2,4,32,0x100,0x400,0x1000,0x4000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s32s:=Packed.states g_in4 g_bank 10
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 1 [15]
set_option maxHeartbeats 0 in
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s32h 2 1 [0xc1]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T:Nat:=0x88f088f088f088f0
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s33_B s2_B s2_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s33_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (_:Nat):Nat×Nat:=(65541,65541)
def s33s:=Packed.states g_in4 g_bank 10
def s33h:=Packed.hints s33_code
def s33_d_3:=s33s 1 [15]
set_option maxHeartbeats 0 in
theorem s33_l_3:LevelN true s33_T 3 s33_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s33h 1 1 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T:Nat:=0x9999b3809999b380
def s34_R:List Nat:=[0,1,2,3,4]
def s34_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xf0000000f0000000,3,[0,1],true):=mkSlice (w:=28) s34_B s0_B s0_L (by decide+kernel)
theorem s34_s_1:SliceProp true s34_R s34_T (0xa0a0a0a0a0a0a0a,4,[1,4,3],false):=mkSlice (w:=1) s34_B s8_B s8_L (by decide+kernel)
theorem s34_s_2:SliceProp true s34_R s34_T (0xf0000000f000000,3,[0,1],true):=mkSlice (w:=24) s34_B s0_B s0_L (by decide+kernel)
theorem s34_s_3:SliceProp true s34_R s34_T (0xaaaa0000aaaa,3,[2,3,1],false):=mkSlice (w:=1) s34_B s2_B s2_L (by decide+kernel)
theorem s34_s_4:SliceProp true s34_R s34_T (0xffff0000ffff,4,[0,2,3,1],false):=mkSlice (w:=0) s34_B s33_B s33_L (by decide+kernel)
theorem s34_s_5:SliceProp true s34_R s34_T (0x3030303030303030,3,[3,4,0],false):=mkSlice (w:=4) s34_B s3_B s3_L (by decide+kernel)
theorem s34_s_6:SliceProp true s34_R s34_T (0xff00ff00ff00ff00,6,[4,2,1,0],true):=mkSlice (w:=8) s34_B s31_B s31_L (by decide+kernel)
theorem s34_s_7:SliceProp true s34_R s34_T (0xf0000000f00000,3,[0,1],true):=mkSlice (w:=20) s34_B s0_B s0_L (by decide+kernel)
theorem s34_s_8:SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s34_B s9_B s9_L (by decide+kernel)
theorem s34_s_9:SliceProp true s34_R s34_T (0xaa00aa00aa00aa00,4,[4,2,1],true):=mkSlice (w:=9) s34_B s6_B s6_L (by decide+kernel)
theorem s34_s_10:SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f,6,[4,0,1,3],false):=mkSlice (w:=0) s34_B s20_B s20_L (by decide+kernel)
theorem s34_s_11:SliceProp true s34_R s34_T (0xff00ff00ff00ff,6,[0,1,4,2],false):=mkSlice (w:=0) s34_B s23_B s23_L (by decide+kernel)
theorem s34_s_12:SliceProp true s34_R s34_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false):=mkSlice (w:=1) s34_B s32_B s32_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xf0000000f0000000,3,[0,1],true),(0xa0a0a0a0a0a0a0a,4,[1,4,3],false),(0xf0000000f000000,3,[0,1],true),(0xaaaa0000aaaa,3,[2,3,1],false),(0xffff0000ffff,4,[0,2,3,1],false),(0x3030303030303030,3,[3,4,0],false),(0xff00ff00ff00ff00,6,[4,2,1,0],true),(0xf0000000f00000,3,[0,1],true),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xaa00aa00aa00aa00,4,[4,2,1],true),(0xf0f0f0f0f0f0f0f,6,[4,0,1,3],false),(0xff00ff00ff00ff,6,[0,1,4,2],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s34_s_0
 · exact s34_s_1
 · exact s34_s_2
 · exact s34_s_3
 · exact s34_s_4
 · exact s34_s_5
 · exact s34_s_6
 · exact s34_s_7
 · exact s34_s_8
 · exact s34_s_9
 · exact s34_s_10
 · exact s34_s_11
 · exact s34_s_12
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(8,[(2,0,1)]),(11,[]),(11,[(0,0,1)]),(12,[]),(11,[(2,0,1)]),(8,[(3,1,3)])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[7,8,9,12,13,15,16,19,20,23,24,27,28,31],[0,1,2,3,4,5,6,10,11,14,17,18,21,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[0x80,0x100,0x200,0x1000,0x2000,0x8000,0x10000,0x80000,0x100000,0x800000,0x1000000,0x8000000,0x10000000,0x80000000]
def s34_QM:List Nat:=[1,2,4,8,16,32,64,0x400,0x800,0x4000,0x20000,0x40000,0x200000,0x400000,0x2000000,0x4000000,0x20000000,0x40000000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 17 17 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65541,6) else (17,6)) else (bif bt v 5 then (14,6) else (13,6))) else (bif bt v 4 then (bif bt v 5 then (12,6) else (11,6)) else (65540,5))) else (bif bt v 3 then (bif bt v 4 then (10,5) else (9,5)) else (bif bt v 4 then (8,5) else (7,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (6,5) else (3,5)) else (65539,4)) else (bif bt v 3 then (65537,4) else (5,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (2,4) else (1,4)) else (65538,3)) else (bif bt v 2 then (4,3) else (0,3))))
def s34s:=Packed.states g_in5 g_bank 10
def s34h:=Packed.hints s34_code
def s34_d_4:=s34s 1 [0x29f045c]
set_option maxHeartbeats 0 in
theorem s34_l_4:LevelN true s34_T 4 s34_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s34h 0 17 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide+kernel)
def s34_x_4:=toC16 s34_d_4
set_option maxHeartbeats 0 in
theorem s34_n_4:1=s34_d_4.length:=rfl
def s34_d_5:=s34s 2 [0x29f1fee045e]
set_option maxHeartbeats 0 in
theorem s34_l_5:LevelN true s34_T 5 s34_d_5:=levelStep_fast (nl:=1) (nx:=s34_x_4) (s34h 10 17 [0x6e0773eb9ee]) s34_cfg s34_l_4 s34_n_4 rfl (by decide+kernel)
def s34_x_5:=toC16 s34_d_5
set_option maxHeartbeats 0 in
theorem s34_n_5:2=s34_d_5.length:=rfl
def s34_d_6:=s34s 5 [0x3f1c3fdc3f7c3f043f,0xc8]
set_option maxHeartbeats 0 in
theorem s34_l_6:LevelN true s34_T 6 s34_d_6:=levelStep_fast (nl:=2) (nx:=s34_x_5) (s34h 118 17 [0x6b408a7af544089261,0x56113d6c71669bef51,0xfad714c300875ab1d7,0x9ae04064ab4bf5b2e5,0xac18c0614de567e451,0x864519ae140936455,0x1c29aa335c28026928,0x3c2fce2418]) s34_cfg s34_l_5 s34_n_5 rfl (by decide+kernel)
def s34_x_6:=toC16 s34_d_6
set_option maxHeartbeats 0 in
theorem s34_n_6:5=s34_d_6.length:=rfl
def s34_d_7:=s34s 1 [31]
set_option maxHeartbeats 0 in
theorem s34_l_7:LevelN true s34_T 7 s34_d_7:=levelStep_fast (nl:=5) (nx:=s34_x_6) (s34h 35 17 [0x6cc049fb39aed9a6f9,0x77b3539027705d9cd7,0xdf73f]) s34_cfg s34_l_6 s34_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T:Nat:=0xabccabccabccabcc
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s35_B s16_B s16_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[4,8,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def s35_QM:List Nat:=[1,2,16,32,0x400,0x1000,0x4000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s35s:=Packed.states g_in4 g_bank 10
def s35h:=Packed.hints s35_code
def s35_d_4:=s35s 1 [15]
set_option maxHeartbeats 0 in
theorem s35_l_4:LevelN true s35_T 4 s35_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s35h 2 1 [0xc1]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T:Nat:=0xaea0aea0aea0aea
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
def s36_Z:List SliceD:=[]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=fun _ h=>by cases h
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide)) (by decide+kernel)
def s36_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s36_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s36_C16:=toC16 s36_t.cuts
def s36_K16:=toC16 (s36_t.kws.map mkKwM)
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s36_PM s36_QM s36_C16 s36_K16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (_:Nat):Nat×Nat:=(65536,65536)
def s36s:=Packed.states g_in4 g_bank 10
def s36h:=Packed.hints s36_code
def s36_d_3:=s36s 1 [15]
set_option maxHeartbeats 0 in
theorem s36_l_3:LevelN true s36_T 3 s36_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s36h 0 0 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T:Nat:=0xacfcacfcacfcacfc
def s37_R:List Nat:=[0,1,2,3]
def s37_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s37_B:baseOK s37_T s37_R s37_E=true:=by decide+kernel
theorem s37_s_0:SliceProp true s37_R s37_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s37_B s3_B s3_L (by decide+kernel)
def s37_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s37_Z_ok:∀ s ∈ s37_Z,SliceProp true s37_R s37_T s:=by
 intro s hs;simp only [s37_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s37_s_0
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide+kernel)) (by decide+kernel)
def s37_PM:List Nat:=[4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s37_QM:List Nat:=[1,2,0x100,0x200,0x1000,0x4000]
def s37_C16:=toC16 s37_t.cuts
def s37_K16:=toC16 (s37_t.kws.map mkKwM)
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s37_PM s37_QM s37_C16 s37_K16:=mkDagCfg s37_B s37_tp (by decide+kernel)
def s37_code (_:Nat):Nat×Nat:=(65541,65541)
def s37s:=Packed.states g_in4 g_bank 10
def s37h:=Packed.hints s37_code
def s37_d_3:=s37s 1 [15]
set_option maxHeartbeats 0 in
theorem s37_l_3:LevelN true s37_T 3 s37_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s37h 1 1 [0]) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 4 := lowSearch s37_B s37_l_3 (by decide +kernel)

def s38_T:Nat:=0x88bbbf8c88bbbf8c
def s38_R:List Nat:=[0,1,2,3,4]
def s38_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s38_B:baseOK s38_T s38_R s38_E=true:=by decide+kernel
theorem s38_s_0:SliceProp true s38_R s38_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s38_B s0_B s0_L (by decide+kernel)
theorem s38_s_1:SliceProp true s38_R s38_T (0x202020202020202,3,[3,4],false):=mkSlice (w:=1) s38_B s0_B s0_L (by decide+kernel)
theorem s38_s_2:SliceProp true s38_R s38_T (0x101010101010101,3,[3,4],false):=mkSlice (w:=0) s38_B s0_B s0_L (by decide+kernel)
theorem s38_s_3:SliceProp true s38_R s38_T (0xff00ff00ff00ff,5,[0,4,2,1],false):=mkSlice (w:=0) s38_B s35_B s35_L (by decide+kernel)
theorem s38_s_4:SliceProp true s38_R s38_T (0x55005500550055,4,[4,2,1],false):=mkSlice (w:=0) s38_B s6_B s6_L (by decide+kernel)
theorem s38_s_5:SliceProp true s38_R s38_T (0x5555555555555555,6,[3,2,4,1],false):=mkSlice (w:=0) s38_B s24_B s24_L (by decide+kernel)
theorem s38_s_6:SliceProp true s38_R s38_T (0xff00ff00ff00ff00,4,[4,2,1,0],true):=mkSlice (w:=8) s38_B s36_B s36_L (by decide+kernel)
theorem s38_s_7:SliceProp true s38_R s38_T (0xf000f000f000f,4,[0,1,4],false):=mkSlice (w:=0) s38_B s16_B s16_L (by decide+kernel)
theorem s38_s_8:SliceProp true s38_R s38_T (0xf0f00000f0f00000,3,[3,1,0],true):=mkSlice (w:=20) s38_B s3_B s3_L (by decide+kernel)
theorem s38_s_9:SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s38_B s5_B s5_L (by decide+kernel)
theorem s38_s_10:SliceProp true s38_R s38_T (0xffff0000ffff,4,[0,3,1,2],false):=mkSlice (w:=0) s38_B s37_B s37_L (by decide+kernel)
theorem s38_s_11:SliceProp true s38_R s38_T (0xf000f000f000f000,3,[4,1,0],true):=mkSlice (w:=12) s38_B s3_B s3_L (by decide+kernel)
theorem s38_s_12:SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false):=mkSlice (w:=0) s38_B s18_B s18_L (by decide+kernel)
theorem s38_s_13:SliceProp true s38_R s38_T (0x555500005555,3,[3,1,2],false):=mkSlice (w:=0) s38_B s3_B s3_L (by decide+kernel)
theorem s38_s_14:SliceProp true s38_R s38_T (0xf0f00000f0f0000,3,[3,1,0],true):=mkSlice (w:=16) s38_B s3_B s3_L (by decide+kernel)
theorem s38_s_15:SliceProp true s38_R s38_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false):=mkSlice (w:=5) s38_B s21_B s21_L (by decide+kernel)
def s38_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0x202020202020202,3,[3,4],false),(0x101010101010101,3,[3,4],false),(0xff00ff00ff00ff,5,[0,4,2,1],false),(0x55005500550055,4,[4,2,1],false),(0x5555555555555555,6,[3,2,4,1],false),(0xff00ff00ff00ff00,4,[4,2,1,0],true),(0xf000f000f000f,4,[0,1,4],false),(0xf0f00000f0f00000,3,[3,1,0],true),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xffff0000ffff,4,[0,3,1,2],false),(0xf000f000f000f000,3,[4,1,0],true),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0x555500005555,3,[3,1,2],false),(0xf0f00000f0f0000,3,[3,1,0],true),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z,SliceProp true s38_R s38_T s:=by
 intro s hs;simp only [s38_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s38_s_0
 · exact s38_s_1
 · exact s38_s_2
 · exact s38_s_3
 · exact s38_s_4
 · exact s38_s_5
 · exact s38_s_6
 · exact s38_s_7
 · exact s38_s_8
 · exact s38_s_9
 · exact s38_s_10
 · exact s38_s_11
 · exact s38_s_12
 · exact s38_s_13
 · exact s38_s_14
 · exact s38_s_15
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[],[[]],[2,3,7,8,9,10,11,12,13,15,16,17,19,20,21,23,27,31],[0,1,4,5,6,14,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide+kernel)) (by decide+kernel)
def s38_PM:List Nat:=[4,8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s38_QM:List Nat:=[1,2,16,32,64,0x4000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s38_C16:=toC16 s38_t.cuts
def s38_K16:=toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 16 16 0x3fff 18 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s38_PM s38_QM s38_C16 s38_K16:=mkDagCfg s38_B s38_tp (by decide+kernel)
def s38_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65544,7) else (16,7)) else (65541,6)) else (bif bt v 5 then (65540,6) else (15,6))) else (bif bt v 4 then (bif bt v 5 then (12,6) else (9,6)) else (10,5))) else (bif bt v 3 then (bif bt v 4 then (8,5) else (7,5)) else (bif bt v 4 then (5,5) else (2,5)))) else (bif bt v 2 then (bif bt v 3 then (65539,4) else (65537,4)) else (bif bt v 3 then (11,4) else (6,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (4,4) else (0,4)) else (65538,3)) else (bif bt v 2 then (3,3) else (1,3))))
def s38s:=Packed.states g_in5 g_bank 10
def s38h:=Packed.hints s38_code
def s38_d_4:=s38s 1 [0x197605c]
set_option maxHeartbeats 0 in
theorem s38_l_4:LevelN true s38_T 4 s38_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s38h 0 16 [0]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide+kernel)
def s38_x_4:=toC16 s38_d_4
set_option maxHeartbeats 0 in
theorem s38_n_4:1=s38_d_4.length:=rfl
def s38_d_5:=s38s 6 [0xb1ef95d8062f00605e,0x32e3f8c3f584b4ae]
set_option maxHeartbeats 0 in
theorem s38_l_5:LevelN true s38_T 5 s38_d_5:=levelStep_fast (nl:=1) (nx:=s38_x_4) (s38h 23 16 [0x37e201f31320448665,0x33011]) s38_cfg s38_l_4 s38_n_4 rfl (by decide+kernel)
def s38_x_5:=toC16 s38_d_5
set_option maxHeartbeats 0 in
theorem s38_n_5:6=s38_d_5.length:=rfl
def s38_d_6:=s38s 8 [0xf322375837583f603e,0xc3f003fc83fb43]
set_option maxHeartbeats 0 in
theorem s38_l_6:LevelN true s38_T 6 s38_d_6:=levelStep_fast (nl:=6) (nx:=s38_x_5) (s38h 138 16 [0x6684a1af2f000bd7a6,0x18863bd9c60cd1ad29,0x531a82a2a002644242,0x6d3a20e8600af4cab8,0xd57f46480ef7198d0d,0xff00098f084119a2f6,0x68ec15b511126562b9,0xa3ab3cf99005413bf2,0x92f3c995f723fdd]) s38_cfg s38_l_5 s38_n_5 rfl (by decide+kernel)
def s38_x_6:=toC16 s38_d_6
set_option maxHeartbeats 0 in
theorem s38_n_6:8=s38_d_6.length:=rfl
def s38_d_7:=s38s 1 [31]
set_option maxHeartbeats 0 in
theorem s38_l_7:LevelN true s38_T 7 s38_d_7:=levelStep_fast (nl:=8) (nx:=s38_x_6) (s38h 26 16 [0x583f85d7bf79535053,0xb166fb9a5d428]) s38_cfg s38_l_6 s38_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def s39_T:Nat:=0x8faa80008faa80
def s39_R:List Nat:=[0,1,2,3,4]
def s39_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B:baseOK s39_T s39_R s39_E=true:=by decide+kernel
theorem s39_s_0:SliceProp true s39_R s39_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s39_B s7_B s7_L (by decide+kernel)
def s39_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false)]
theorem s39_Z_ok:∀ s ∈ s39_Z,SliceProp true s39_R s39_T s:=by
 intro s hs;simp only [s39_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s39_s_0
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[],[[]],[7,9,11,13,15,16,17,18,19,23],[0,1,2,3,4,5,6,8,10,12,14,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s39_tp:TabsP true s39_R s39_T s39_t:=mkTabsP (cutsGood s39_Z_ok (by decide+kernel)) (by decide+kernel)
def s39_PM:List Nat:=[0x80,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x800000]
def s39_QM:List Nat:=[1,2,4,8,16,32,64,0x100,0x400,0x1000,0x4000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s39_C16:=toC16 s39_t.cuts
def s39_K16:=toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg:DagCfg true s39_R s39_T s39_E s39_t 1 1 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s39_PM s39_QM s39_C16 s39_K16:=mkDagCfg s39_B s39_tp (by decide+kernel)
def s39_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s39s:=Packed.states g_in5 g_bank 10
def s39h:=Packed.hints s39_code
def s39_d_6:=s39s 1 [31]
set_option maxHeartbeats 0 in
theorem s39_l_6:LevelN true s39_T 6 s39_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s39h 4 1 [0x57bc1]) s39_cfg (LevelN_nil true s39_T 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 7 := lowSearch s39_B s39_l_6 (by decide +kernel)

def s40_T:Nat:=0x8a808a808a808a8
def s40_R:List Nat:=[0,1,2,3]
def s40_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s40_B:baseOK s40_T s40_R s40_E=true:=by decide+kernel
def s40_Z:List SliceD:=[]
theorem s40_Z_ok:∀ s ∈ s40_Z,SliceProp true s40_R s40_T s:=fun _ h=>by cases h
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s40_t:Tabs:=(s40_C.map (mkCut true s40_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s40_tp:TabsP true s40_R s40_T s40_t:=mkTabsP (cutsGood s40_Z_ok (by decide)) (by decide+kernel)
def s40_PM:List Nat:=[8,32,0x80,0x800]
def s40_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s40_C16:=toC16 s40_t.cuts
def s40_K16:=toC16 (s40_t.kws.map mkKwM)
theorem s40_cfg:DagCfg true s40_R s40_T s40_E s40_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s40_PM s40_QM s40_C16 s40_K16:=mkDagCfg s40_B s40_tp (by decide+kernel)
def s40_code (_:Nat):Nat×Nat:=(65536,65536)
def s40s:=Packed.states g_in4 g_bank 10
def s40h:=Packed.hints s40_code
def s40_d_3:=s40s 1 [15]
set_option maxHeartbeats 0 in
theorem s40_l_3:LevelN true s40_T 3 s40_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s40h 0 0 [0]) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 4 := lowSearch s40_B s40_l_3 (by decide +kernel)

def s41_T:Nat:=0xa8eca800a8eca8
def s41_R:List Nat:=[0,1,2,3,4]
def s41_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s41_B:baseOK s41_T s41_R s41_E=true:=by decide+kernel
theorem s41_s_0:SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s41_B s36_B s36_L (by decide+kernel)
theorem s41_s_1:SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f,4,[1,0,3,4],false):=mkSlice (w:=0) s41_B s40_B s40_L (by decide+kernel)
def s41_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f,4,[1,0,3,4],false)]
theorem s41_Z_ok:∀ s ∈ s41_Z,SliceProp true s41_R s41_T s:=by
 intro s hs;simp only [s41_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s41_s_0
 · exact s41_s_1
def s41_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s41_t:Tabs:=(s41_C.map (mkCut true s41_Z),[],[[]],[3,5,7,10,11,13,14,15,19,21,23],[0,1,2,4,6,8,9,12,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s41_tp:TabsP true s41_R s41_T s41_t:=mkTabsP (cutsGood s41_Z_ok (by decide+kernel)) (by decide+kernel)
def s41_PM:List Nat:=[8,32,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000]
def s41_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x1000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s41_C16:=toC16 s41_t.cuts
def s41_K16:=toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg:DagCfg true s41_R s41_T s41_E s41_t 2 2 0x1fffff 11 21 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s41_PM s41_QM s41_C16 s41_K16:=mkDagCfg s41_B s41_tp (by decide+kernel)
def s41_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (1,2)) else (0,1))
def s41s:=Packed.states g_in5 g_bank 10
def s41h:=Packed.hints s41_code
def s41_d_4:=s41s 2 [0x10a2f3be2f]
set_option maxHeartbeats 0 in
theorem s41_l_4:LevelN true s41_T 4 s41_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s41h 0 2 [0]) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide+kernel)
def s41_x_4:=toC16 s41_d_4
set_option maxHeartbeats 0 in
theorem s41_n_4:2=s41_d_4.length:=rfl
def s41_d_5:=s41s 1 [31]
set_option maxHeartbeats 0 in
theorem s41_l_5:LevelN true s41_T 5 s41_d_5:=levelStep_fast (nl:=2) (nx:=s41_x_4) (s41h 5 2 [0xd1]) s41_cfg s41_l_4 s41_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 6 := lowSearch s41_B s41_l_5 (by decide +kernel)

def s42_T:Nat:=0x3c803c803c803c8
def s42_R:List Nat:=[0,1,2,3]
def s42_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
theorem s42_B:baseOK s42_T s42_R s42_E=true:=by decide+kernel
theorem s42_s_0:SliceProp true s42_R s42_T (0x5555555555555555,5,[1,2,3],false):=mkSlice (w:=0) s42_B s13_B s13_L (by decide+kernel)
def s42_Z:List SliceD:=[(0x5555555555555555,5,[1,2,3],false)]
theorem s42_Z_ok:∀ s ∈ s42_Z,SliceProp true s42_R s42_T s:=by
 intro s hs;simp only [s42_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s42_s_0
def s42_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s42_t:Tabs:=(s42_C.map (mkCut true s42_Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
theorem s42_tp:TabsP true s42_R s42_T s42_t:=mkTabsP (cutsGood s42_Z_ok (by decide+kernel)) (by decide+kernel)
def s42_PM:List Nat:=[8,64,0x80,0x100,0x200]
def s42_QM:List Nat:=[1,2,4,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s42_C16:=toC16 s42_t.cuts
def s42_K16:=toC16 (s42_t.kws.map mkKwM)
theorem s42_cfg:DagCfg true s42_R s42_T s42_E s42_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s42_PM s42_QM s42_C16 s42_K16:=mkDagCfg s42_B s42_tp (by decide+kernel)
def s42_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s42s:=Packed.states g_in4 g_bank 10
def s42h:=Packed.hints s42_code
def s42_d_5:=s42s 1 [15]
set_option maxHeartbeats 0 in
theorem s42_l_5:LevelN true s42_T 5 s42_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s42h 3 1 [0x33c1]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 6 := lowSearch s42_B s42_l_5 (by decide +kernel)

def s43_T:Nat:=0xab80ab80ab80ab8
def s43_R:List Nat:=[0,1,2,3]
def s43_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s43_B:baseOK s43_T s43_R s43_E=true:=by decide+kernel
theorem s43_s_0:SliceProp true s43_R s43_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s43_B s0_B s0_L (by decide+kernel)
theorem s43_s_1:SliceProp true s43_R s43_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s43_B s30_B s30_L (by decide+kernel)
theorem s43_s_2:SliceProp true s43_R s43_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s43_B s2_B s2_L (by decide+kernel)
def s43_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s43_Z_ok:∀ s ∈ s43_Z,SliceProp true s43_R s43_T s:=by
 intro s hs;simp only [s43_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s43_s_0
 · exact s43_s_1
 · exact s43_s_2
def s43_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s43_t:Tabs:=(s43_C.map (mkCut true s43_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
theorem s43_tp:TabsP true s43_R s43_T s43_t:=mkTabsP (cutsGood s43_Z_ok (by decide+kernel)) (by decide+kernel)
def s43_PM:List Nat:=[8,16,32,0x80,0x200,0x800]
def s43_QM:List Nat:=[1,2,4,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s43_C16:=toC16 s43_t.cuts
def s43_K16:=toC16 (s43_t.kws.map mkKwM)
theorem s43_cfg:DagCfg true s43_R s43_T s43_E s43_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s43_PM s43_QM s43_C16 s43_K16:=mkDagCfg s43_B s43_tp (by decide+kernel)
def s43_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (65541,4)) else (bif bt v 3 then (65539,4) else (65538,4))) else (bif bt v 2 then (65537,3) else (2,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s43s:=Packed.states g_in4 g_bank 10
def s43h:=Packed.hints s43_code
def s43_d_3:=s43s 2 [0x58909560b12c]
set_option maxHeartbeats 0 in
theorem s43_l_3:LevelN true s43_T 3 s43_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s43h 0 3 [0]) s43_cfg (LevelN_nil true s43_T 2) rfl rfl (by decide+kernel)
def s43_x_3:=toC16 s43_d_3
set_option maxHeartbeats 0 in
theorem s43_n_3:2=s43_d_3.length:=rfl
def s43_d_4:=s43s 3 [0x907c50fac1d]
set_option maxHeartbeats 0 in
theorem s43_l_4:LevelN true s43_T 4 s43_d_4:=levelStep_fast (nl:=2) (nx:=s43_x_3) (s43h 9 3 [0x3d5250]) s43_cfg s43_l_3 s43_n_3 rfl (by decide+kernel)
def s43_x_4:=toC16 s43_d_4
set_option maxHeartbeats 0 in
theorem s43_n_4:3=s43_d_4.length:=rfl
def s43_d_5:=s43s 1 [15]
set_option maxHeartbeats 0 in
theorem s43_l_5:LevelN true s43_T 5 s43_d_5:=levelStep_fast (nl:=3) (nx:=s43_x_4) (s43h 8 3 [0x7cdd74c]) s43_cfg s43_l_4 s43_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 6 := lowSearch s43_B s43_l_5 (by decide +kernel)

def s44_T:Nat:=0x3ce03ce03ce03ce
def s44_R:List Nat:=[0,1,2,3]
def s44_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s44_B:baseOK s44_T s44_R s44_E=true:=by decide+kernel
theorem s44_s_0:SliceProp true s44_R s44_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s44_B s1_B s1_L (by decide+kernel)
def s44_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s44_Z_ok:∀ s ∈ s44_Z,SliceProp true s44_R s44_T s:=by
 intro s hs;simp only [s44_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s44_s_0
def s44_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s44_t:Tabs:=(s44_C.map (mkCut true s44_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
theorem s44_tp:TabsP true s44_R s44_T s44_t:=mkTabsP (cutsGood s44_Z_ok (by decide+kernel)) (by decide+kernel)
def s44_PM:List Nat:=[2,4,8,64,0x80,0x100,0x200]
def s44_QM:List Nat:=[1,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s44_C16:=toC16 s44_t.cuts
def s44_K16:=toC16 (s44_t.kws.map mkKwM)
theorem s44_cfg:DagCfg true s44_R s44_T s44_E s44_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s44_PM s44_QM s44_C16 s44_K16:=mkDagCfg s44_B s44_tp (by decide+kernel)
def s44_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s44s:=Packed.states g_in4 g_bank 10
def s44h:=Packed.hints s44_code
def s44_d_4:=s44s 1 [15]
set_option maxHeartbeats 0 in
theorem s44_l_4:LevelN true s44_T 4 s44_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s44h 2 1 [0xc1]) s44_cfg (LevelN_nil true s44_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 5 := lowSearch s44_B s44_l_4 (by decide +kernel)

def s45_T:Nat:=0x388038803880388
def s45_R:List Nat:=[0,1,2,3]
def s45_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s45_B:baseOK s45_T s45_R s45_E=true:=by decide+kernel
theorem s45_s_0:SliceProp true s45_R s45_T (0xf0f0f0f0f0f0f0f,4,[0,3,1],false):=mkSlice (w:=0) s45_B s30_B s30_L (by decide+kernel)
def s45_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,3,1],false)]
theorem s45_Z_ok:∀ s ∈ s45_Z,SliceProp true s45_R s45_T s:=by
 intro s hs;simp only [s45_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s45_s_0
def s45_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s45_t:Tabs:=(s45_C.map (mkCut true s45_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
theorem s45_tp:TabsP true s45_R s45_T s45_t:=mkTabsP (cutsGood s45_Z_ok (by decide+kernel)) (by decide+kernel)
def s45_PM:List Nat:=[8,0x80,0x100,0x200]
def s45_QM:List Nat:=[1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s45_C16:=toC16 s45_t.cuts
def s45_K16:=toC16 (s45_t.kws.map mkKwM)
theorem s45_cfg:DagCfg true s45_R s45_T s45_E s45_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s45_PM s45_QM s45_C16 s45_K16:=mkDagCfg s45_B s45_tp (by decide+kernel)
def s45_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s45s:=Packed.states g_in4 g_bank 10
def s45h:=Packed.hints s45_code
def s45_d_4:=s45s 1 [15]
set_option maxHeartbeats 0 in
theorem s45_l_4:LevelN true s45_T 4 s45_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s45h 2 1 [0xc1]) s45_cfg (LevelN_nil true s45_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 5 := lowSearch s45_B s45_l_4 (by decide +kernel)

def s46_T:Nat:=0xafc0afc0afc0afc
def s46_R:List Nat:=[0,1,2,3]
def s46_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s46_B:baseOK s46_T s46_R s46_E=true:=by decide+kernel
theorem s46_s_0:SliceProp true s46_R s46_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s46_B s30_B s30_L (by decide+kernel)
def s46_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s46_Z_ok:∀ s ∈ s46_Z,SliceProp true s46_R s46_T s:=by
 intro s hs;simp only [s46_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s46_s_0
def s46_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s46_t:Tabs:=(s46_C.map (mkCut true s46_Z),[],[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
theorem s46_tp:TabsP true s46_R s46_T s46_t:=mkTabsP (cutsGood s46_Z_ok (by decide+kernel)) (by decide+kernel)
def s46_PM:List Nat:=[4,8,16,32,64,0x80,0x200,0x800]
def s46_QM:List Nat:=[1,2,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s46_C16:=toC16 s46_t.cuts
def s46_K16:=toC16 (s46_t.kws.map mkKwM)
theorem s46_cfg:DagCfg true s46_R s46_T s46_E s46_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s46_PM s46_QM s46_C16 s46_K16:=mkDagCfg s46_B s46_tp (by decide+kernel)
def s46_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s46s:=Packed.states g_in4 g_bank 10
def s46h:=Packed.hints s46_code
def s46_d_4:=s46s 1 [15]
set_option maxHeartbeats 0 in
theorem s46_l_4:LevelN true s46_T 4 s46_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s46h 2 1 [0xc1]) s46_cfg (LevelN_nil true s46_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 5 := lowSearch s46_B s46_l_4 (by decide +kernel)

def s47_T:Nat:=0x88b888b888b888b8
def s47_R:List Nat:=[0,1,2,3]
def s47_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s47_B:baseOK s47_T s47_R s47_E=true:=by decide+kernel
theorem s47_s_0:SliceProp true s47_R s47_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s47_B s3_B s3_L (by decide+kernel)
def s47_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s47_Z_ok:∀ s ∈ s47_Z,SliceProp true s47_R s47_T s:=by
 intro s hs;simp only [s47_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s47_s_0
def s47_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s47_t:Tabs:=(s47_C.map (mkCut true s47_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
theorem s47_tp:TabsP true s47_R s47_T s47_t:=mkTabsP (cutsGood s47_Z_ok (by decide+kernel)) (by decide+kernel)
def s47_PM:List Nat:=[8,16,32,0x80,0x800,0x8000]
def s47_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s47_C16:=toC16 s47_t.cuts
def s47_K16:=toC16 (s47_t.kws.map mkKwM)
theorem s47_cfg:DagCfg true s47_R s47_T s47_E s47_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s47_PM s47_QM s47_C16 s47_K16:=mkDagCfg s47_B s47_tp (by decide+kernel)
def s47_code (_:Nat):Nat×Nat:=(65541,65541)
def s47s:=Packed.states g_in4 g_bank 10
def s47h:=Packed.hints s47_code
def s47_d_3:=s47s 1 [15]
set_option maxHeartbeats 0 in
theorem s47_l_3:LevelN true s47_T 3 s47_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s47h 1 1 [0]) s47_cfg (LevelN_nil true s47_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 4 := lowSearch s47_B s47_l_3 (by decide +kernel)

def stop_T:Nat:=0xfcc0f7208880872
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,1,9),(4,1,17),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xa000a000000000,3,[1,4],true):=mkSlice (w:=37) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0xc000c000c000c0,4,[0,5,4],true):=mkSlice (w:=6) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0xc000c0,3,[0,4],true):=mkSlice (w:=6) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x444400004444,4,[5,2,3],false):=mkSlice (w:=2) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xa000a00000000,3,[1,4],true):=mkSlice (w:=33) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0x4444444444444444,6,[5,4,2,3],false):=mkSlice (w:=2) stop_B s43_B s43_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xcccc,5,[0,3,2],false):=mkSlice (w:=2) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xf000f000f000f0,6,[0,5,4,1],true):=mkSlice (w:=4) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[1,5,0,3,2],false):=mkSlice (w:=16) stop_B s41_B s41_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0x111100001111,4,[5,2,3],false):=mkSlice (w:=0) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0x444400000000,3,[2,3],false):=mkSlice (w:=34) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xcccc0000cccc,6,[5,3,0,2],false):=mkSlice (w:=2) stop_B s42_B s42_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0x111100000000,3,[2,3],false):=mkSlice (w:=32) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xf000f000f000f,6,[1,4,0,5],false):=mkSlice (w:=0) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0x333300003333,5,[5,0,2,3],false):=mkSlice (w:=0) stop_B s46_B s46_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xa000a0,3,[1,4],true):=mkSlice (w:=5) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0x333300000000,4,[0,2,3],false):=mkSlice (w:=32) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xf0f00000f0f,6,[3,5,0,1],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0x1111111111111111,5,[5,3,4,2],false):=mkSlice (w:=0) stop_B s45_B s45_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xa0a,3,[1,3],true):=mkSlice (w:=1) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xa0a00000a0a,4,[1,5,3],true):=mkSlice (w:=1) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xff00000000,3,[2,0,1],false):=mkSlice (w:=32) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0x5555000055550000,4,[5,1,3,2],false):=mkSlice (w:=16) stop_B s40_B s40_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,6,[4,5,1,3],true):=mkSlice (w:=1) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xcccccccc,7,[0,4,3,2],false):=mkSlice (w:=2) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xffff,7,[0,1,3,2],false):=mkSlice (w:=0) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[2,3,5,4,1],true):=mkSlice (w:=1) stop_B s38_B s38_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xaaaa,4,[2,1,3],true):=mkSlice (w:=1) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xcc00cc,4,[0,4,2],false):=mkSlice (w:=2) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xaaaa0000aaaa,5,[2,1,5,3],true):=mkSlice (w:=1) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0x5555555500000000,6,[1,4,3,2],false):=mkSlice (w:=32) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0x5555000000000000,3,[1,3,2],false):=mkSlice (w:=48) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xaaaa000000000000,3,[1,3,2],false):=mkSlice (w:=49) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0x44004400440044,3,[5,2,4],false):=mkSlice (w:=2) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xa000a,3,[1,4],true):=mkSlice (w:=1) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[1,4,5,2,0],false):=mkSlice (w:=0) stop_B s34_B s34_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0x202020202020202,3,[4,3,5],true):=mkSlice (w:=1) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,4,[1,5,3,2],false):=mkSlice (w:=17) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0x55005500550055,4,[1,5,2,4],false):=mkSlice (w:=0) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0x88888888,3,[4,3,2],false):=mkSlice (w:=3) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0xff00ff00000000,6,[1,4,2,0],false):=mkSlice (w:=32) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0x30300000303,3,[5,0,3],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0x1111111100000000,4,[3,4,2],false):=mkSlice (w:=32) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xf000f,4,[0,1,4],false):=mkSlice (w:=0) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,8,[1,5,3,0,4],false):=mkSlice (w:=0) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0x3333333300000000,5,[0,3,4,2],false):=mkSlice (w:=32) stop_B s44_B s44_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0x55005500000000,3,[1,2,4],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0x303030303030303,4,[5,3,0,4],false):=mkSlice (w:=0) stop_B s47_B s47_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0xf0f,4,[0,1,3],false):=mkSlice (w:=0) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0xff00ff,6,[0,1,4,2],false):=mkSlice (w:=0) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[2,3,1,4],true):=mkSlice (w:=33) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xffff00000000,6,[0,1,3,2],false):=mkSlice (w:=32) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0x5555555555555555,7,[5,1,4,3,2],false):=mkSlice (w:=0) stop_B s39_B s39_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0xaaaaaaaa,6,[2,3,4,1],true):=mkSlice (w:=1) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0xff,3,[2,0,1],false):=mkSlice (w:=0) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0x2222222222222222,4,[2,4,3,5],true):=mkSlice (w:=1) stop_B s37_B s37_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0xffffffff00000000,9,[1,4,0,3,2],false):=mkSlice (w:=32) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0x2222222200000000,3,[2,4,3],true):=mkSlice (w:=33) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58:SliceProp true stop_R stop_T (0xffffffff,9,[0,1,4,3,2],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xa000a000000000,3,[1,4],true),(0xc000c000c000c0,4,[0,5,4],true),(0xc000c0,3,[0,4],true),(0x444400004444,4,[5,2,3],false),(0xa000a00000000,3,[1,4],true),(0x4444444444444444,6,[5,4,2,3],false),(0xcccc,5,[0,3,2],false),(0xf000f000f000f0,6,[0,5,4,1],true),(0xffff0000ffff0000,6,[1,5,0,3,2],false),(0x111100001111,4,[5,2,3],false),(0x444400000000,3,[2,3],false),(0xcccc0000cccc,6,[5,3,0,2],false),(0x111100000000,3,[2,3],false),(0xf000f000f000f,6,[1,4,0,5],false),(0x333300003333,5,[5,0,2,3],false),(0xa000a0,3,[1,4],true),(0x333300000000,4,[0,2,3],false),(0xf0f00000f0f,6,[3,5,0,1],false),(0x1111111111111111,5,[5,3,4,2],false),(0xa0a,3,[1,3],true),(0xa0a00000a0a,4,[1,5,3],true),(0xff00000000,3,[2,0,1],false),(0x5555000055550000,4,[5,1,3,2],false),(0xa0a0a0a0a0a0a0a,6,[4,5,1,3],true),(0xcccccccc,7,[0,4,3,2],false),(0xffff,7,[0,1,3,2],false),(0xaaaaaaaaaaaaaaaa,8,[2,3,5,4,1],true),(0xaaaa,4,[2,1,3],true),(0xcc00cc,4,[0,4,2],false),(0xaaaa0000aaaa,5,[2,1,5,3],true),(0x5555555500000000,6,[1,4,3,2],false),(0x5555000000000000,3,[1,3,2],false),(0xaaaa000000000000,3,[1,3,2],false),(0x44004400440044,3,[5,2,4],false),(0xa000a,3,[1,4],true),(0xff00ff00ff00ff,8,[1,4,5,2,0],false),(0x202020202020202,3,[4,3,5],true),(0xaaaa0000aaaa0000,4,[1,5,3,2],false),(0x55005500550055,4,[1,5,2,4],false),(0x88888888,3,[4,3,2],false),(0xff00ff00000000,6,[1,4,2,0],false),(0x30300000303,3,[5,0,3],false),(0x1111111100000000,4,[3,4,2],false),(0xf000f,4,[0,1,4],false),(0xf0f0f0f0f0f0f0f,8,[1,5,3,0,4],false),(0x3333333300000000,5,[0,3,4,2],false),(0x55005500000000,3,[1,2,4],false),(0x303030303030303,4,[5,3,0,4],false),(0xf0f,4,[0,1,3],false),(0xff00ff,6,[0,1,4,2],false),(0xaaaaaaaa00000000,6,[2,3,1,4],true),(0xffff00000000,6,[0,1,3,2],false),(0x5555555555555555,7,[5,1,4,3,2],false),(0xaaaaaaaa,6,[2,3,4,1],true),(0xff,3,[2,0,1],false),(0x2222222222222222,4,[2,4,3,5],true),(0xffffffff00000000,9,[1,4,0,3,2],false),(0x2222222200000000,3,[2,4,3],true),(0xffffffff,9,[0,1,4,3,2],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact stop_s_49
 · exact stop_s_50
 · exact stop_s_51
 · exact stop_s_52
 · exact stop_s_53
 · exact stop_s_54
 · exact stop_s_55
 · exact stop_s_56
 · exact stop_s_57
 · exact stop_s_58
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(5,[(1,1,3)]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[(1,1,2)]),(25,[]),(26,[(1,1,3)]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(24,[]),(32,[]),(33,[]),(30,[(1,1,2)]),(34,[]),(35,[]),(36,[]),(37,[]),(26,[]),(35,[(0,0,4)]),(38,[]),(39,[]),(13,[(2,0,1)]),(40,[]),(41,[]),(42,[]),(35,[(2,0,1)]),(13,[(0,0,1)]),(43,[]),(35,[(0,0,1)]),(44,[]),(25,[(0,0,1)]),(35,[(3,1,4)]),(25,[(2,2,3)]),(45,[]),(25,[(2,0,2)]),(25,[(1,2,3)]),(26,[(1,1,4)]),(26,[(3,1,3)]),(5,[(1,2,3)]),(26,[(3,3,4)]),(26,[(3,1,4)]),(11,[(1,1,3)]),(46,[]),(47,[]),(48,[]),(49,[]),(35,[(0,1,4)]),(26,[(1,3,4)]),(26,[(1,1,3),(0,5,4)]),(50,[]),(51,[]),(11,[(2,1,3)]),(52,[(1,3,4)]),(53,[]),(54,[]),(13,[(1,0,1)]),(17,[(2,0,1)]),(25,[(0,0,2)]),(26,[(3,0,1)]),(5,[(2,2,3)]),(55,[]),(5,[(1,1,3),(0,4,0)]),(24,[(1,0,2)]),(26,[(1,1,3),(2,5,4)]),(56,[(1,1,3)]),(24,[(1,1,2),(1,4,0)]),(6,[(1,0,1)]),(35,[(0,0,4),(0,0,1)]),(13,[(3,0,1)]),(35,[(0,0,4),(1,5,1)]),(56,[(1,1,3),(0,5,0)]),(11,[(3,1,3)]),(13,[(3,0,1),(3,4,2)]),(40,[(2,0,1)]),(57,[]),(11,[(0,1,3)]),(56,[(1,1,3),(3,5,0)]),(8,[(2,3,4)]),(40,[(3,1,3)]),(52,[(3,3,4)]),(56,[]),(24,[(1,1,2),(3,4,0)]),(25,[(2,0,2),(1,4,3)]),(58,[(1,2,3)]),(6,[(0,1,2)]),(6,[(2,0,1)]),(56,[(2,0,1),(1,1,3)]),(25,[(0,0,1),(3,4,2)]),(58,[(1,2,3),(0,5,0)]),(56,[(1,1,3),(2,5,0)]),(58,[(1,2,3),(3,5,0)]),(56,[(1,3,4)]),(5,[(2,2,3),(1,1,3)]),(56,[(2,0,3)]),(56,[(1,0,1),(1,1,3)]),(58,[]),(56,[(2,1,3)]),(24,[(1,1,2),(0,4,0)]),(25,[(2,0,2),(0,0,1)]),(56,[(2,0,1)]),(56,[(1,1,3),(1,5,0)]),(26,[(3,0,1),(3,3,4)]),(35,[(0,4,0),(1,5,1),(0,0,1)]),(56,[(1,1,3),(3,5,2)]),(58,[(2,0,3)]),(56,[(1,1,4)]),(13,[(2,0,1),(3,4,2)]),(58,[(1,3,4)]),(56,[(2,2,3)]),(56,[(3,3,4)]),(56,[(2,0,4)]),(56,[(1,1,3),(1,5,2)]),(56,[(2,0,1),(1,3,4)]),(25,[(0,0,1),(1,4,2)]),(58,[(3,3,4)]),(51,[(1,0,2)]),(56,[(0,0,4)]),(56,[(3,1,4)]),(56,[(3,1,2),(1,3,4)]),(58,[(2,0,3),(1,5,4)]),(58,[(2,0,4)]),(25,[(0,0,1),(0,4,2)]),(56,[(3,1,2)]),(56,[(3,1,2),(1,1,3)]),(56,[(2,0,1),(3,3,4)]),(51,[(1,2,3)]),(56,[(1,2,3)]),(56,[(1,1,2),(1,1,3)]),(56,[(2,0,1),(1,2,3)]),(56,[(1,1,2)]),(58,[(2,0,3),(3,5,4)]),(58,[(0,0,4)]),(58,[(0,0,1),(1,2,3)]),(8,[(0,3,4)]),(56,[(1,0,3)]),(24,[(2,0,2)]),(26,[(3,0,1),(1,3,4)]),(56,[(2,2,3),(1,5,1)]),(17,[(2,0,3),(3,4,2)]),(56,[(1,0,1)]),(56,[(3,1,2),(1,5,3)]),(58,[(0,0,1)]),(56,[(2,2,1),(1,5,3),(1,3,1)]),(58,[(3,3,4),(1,2,3)]),(56,[(1,2,3),(2,5,1)]),(56,[(3,1,2),(3,3,4)]),(58,[(2,0,3),(1,2,3)]),(56,[(1,1,2),(2,5,3)]),(56,[(1,2,1),(1,3,1),(3,3,5)]),(58,[(2,0,3),(3,5,4),(1,3,2)]),(56,[(3,0,4)]),(56,[(1,0,4)]),(56,[(3,1,2),(2,0,3)]),(56,[(2,0,3),(1,1,2)]),(56,[(1,0,3),(1,1,2)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[1,4,5,6,11,19,23,27,33,36,37,38,40,41,42,43,50,51,54,55,56,57,58,59],[0,2,3,7,8,9,10,12,13,14,15,16,17,18,20,21,22,24,25,26,28,29,30,31,32,34,35,39,44,45,46,47,48,49,52,53,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,16,32,64,0x800,0x80000,0x800000,0x8000000,0x200000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000]
def stop_QM:List Nat:=[1,4,8,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x800000000,0x8000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 179 179 0xffffffffff 24 40 0x10000000000 (ofL [0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (102,12) else (97,12)) else (bif bt v 11 then (95,12) else (82,12))) else (bif bt v 10 then (104,11) else (101,11))) else (bif bt v 9 then (bif bt v 10 then (93,11) else (92,11)) else (bif bt v 10 then (90,11) else (89,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (88,11) else (87,11)) else (bif bt v 10 then (85,11) else (84,11))) else (bif bt v 9 then (bif bt v 10 then (83,11) else (81,11)) else (bif bt v 10 then (80,11) else (79,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (75,11) else (71,11)) else (bif bt v 10 then (59,11) else (56,11))) else (bif bt v 9 then (91,10) else (78,10))) else (bif bt v 8 then (bif bt v 9 then (77,10) else (76,10)) else (bif bt v 9 then (74,10) else (72,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (70,10) else (68,10)) else (bif bt v 9 then (66,10) else (65,10))) else (bif bt v 8 then (bif bt v 9 then (64,10) else (63,10)) else (bif bt v 9 then (62,10) else (61,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (60,10) else (58,10)) else (bif bt v 9 then (55,10) else (48,10))) else (bif bt v 8 then (65544,9) else (73,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (69,9) else (67,9)) else (bif bt v 8 then (57,9) else (54,9))) else (bif bt v 7 then (bif bt v 8 then (53,9) else (52,9)) else (bif bt v 8 then (51,9) else (50,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (49,9) else (47,9)) else (bif bt v 8 then (41,9) else (39,9))) else (bif bt v 7 then (bif bt v 8 then (37,9) else (34,9)) else (46,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (45,8) else (44,8)) else (bif bt v 7 then (43,8) else (42,8))) else (bif bt v 6 then (bif bt v 7 then (38,8) else (36,8)) else (bif bt v 7 then (35,8) else (33,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (32,8) else (31,8)) else (bif bt v 7 then (29,8) else (28,8))) else (bif bt v 6 then (bif bt v 7 then (27,8) else (20,8)) else (bif bt v 7 then (19,8) else (12,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65542,7) else (65541,7)) else (bif bt v 6 then (40,7) else (30,7))) else (bif bt v 5 then (bif bt v 6 then (26,7) else (25,7)) else (bif bt v 6 then (24,7) else (21,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (17,7) else (16,7)) else (bif bt v 6 then (10,7) else (9,7))) else (bif bt v 5 then (65543,6) else (65537,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (23,6) else (22,6)) else (bif bt v 5 then (18,6) else (15,6))) else (bif bt v 4 then (bif bt v 5 then (14,6) else (13,6)) else (bif bt v 5 then (6,6) else (5,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (4,6) else (2,6)) else (65540,5)) else (bif bt v 4 then (65536,5) else (11,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (8,5) else (7,5)) else (bif bt v 4 then (3,5) else (1,5))) else (bif bt v 3 then (65539,4) else (0,4))) else (65538,2)))
def stops:=Packed.states g_in6 g_bank 10
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 3 [0xc202d2622616620cc4,0x59907230]
set_option maxHeartbeats 0 in
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 179 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide+kernel)
def stop_x_3:=toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3:3=stop_d_3.length:=rfl
def stop_d_4:=stops 14 [0x10107330c264020d04,0xe3841d084c2ccd1986,0x2cc819860b48e330c0,0x654246a61ba2cccc4c,0x60e1e1349016904722,0xc16608419a82cf6138,0x1c003810820b30558c]
set_option maxHeartbeats 0 in
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nl:=3) (nx:=stop_x_3) (stoph 12 179 [0xb1762ec1d93b0d9f1f,0x40ec9d903]) stop_cfg stop_l_3 stop_n_3 rfl (by decide+kernel)
def stop_x_4:=toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:14=stop_d_4.length:=rfl
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 179 179 14 0xffffffffff 0x10000000000 (ofL [0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=14) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 52 [0x71e3370c121c20d14,0xa92108298243ab2186,0x479442482cc913a005,0x80d219c00121082802,0xd0c3098d0e38a4184c,0x14607107330c261c20,0x38c1c20e6d184c72b2,0x821860b493c61312f3,0x9a6130dd4086184c80,0x7ccd4c2cc8d4c80599,0x9d89900210692184c3,0xb07023841d28400883,0xda4c81519d85a47023,0xd86e183c24f183ce70,0xdb10c303b61c460c20,0x5aec27b621f268c001,0x16bb0ce300026c430,0xab218610021068a0,0x8e56520599a046e184,0x883345990046e181c0,0x2cc11b9d85993b285a,0x1044ebe116608cd1ba,0x11e6c3b011c3c2792a,0x616e86200420c5ba28,0x42144e0004898c8015,0xe0c6e001c19c00a380,0x7000]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 122 179 [0xd1f77d7fa74ddddfd2,0xefd0ede9bbf7d0c50e,0x90bb27777176cfaa66,0xfa74c1d876b076f41d,0xa9a8f64f8bb27d1dd7,0xbb0ddd87cd47be75fe,0xfa0ec3b03b476aec5b,0xecf497aeec367b3e1d,0x874ecabd2267b3c899,0x5dd3b22761b3c89e9d,0x7655ff9bbb229760ec,0x8eccddabb25ded77b6,0xc9c1dd7f0c047800f4,0x223c9]) (by decide+kernel)
def stopd5_1:=stops 8 [0x43443380010790c,0x98844882ca1c210e5e,0x4a719990046c420800,0x9ca00708e939403e35,0xf9474]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 6 192 [0x11d2076cc3]) (by decide+kernel)
def stop_d_5:=(stopd5_0 ++ stopd5_1)
theorem stop_l_5:stopL5 stop_d_5:=(LevelN_append stopl5_0 stopl5_1)
def stop_x_5:=toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:60=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 179 179 60 0xffffffffff 0x10000000000 (ofL [0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=60) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 52 [0x69af0e3894a64178ed,0xed54fe8aff470999d,0xb1c65dca55257cabc1,0xa4af4c7a4af7ce3f99,0x1a108a4a08224ed947,0x1066b1824687238609,0x60956378c1e3278c12,0x8121c8e1820484228,0xc20246e980048420a6,0x989438cd300090e434,0x9e6001208868b5244f,0xd001209510d002d491,0xe0478cfc243810834,0x4afa4117c48702ac96,0x40090210b20024f042,0x4821da00a120421458,0x123ca771208f0ed94,0x26942831cfc001233c,0xa28458639c5121ca19,0xacbb7d63d802411224,0x32edf78fefb47f2d6a,0x21ba48498e33cd568e,0x760876802598e32848,0x208310d00509044340,1]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 149 179 [0x91321dcc27fdf59ecf,0xf7d271dc9da49dc38f,0xfa0ec9fa6153b8bb22,0x6bb8a44c9d5b914fd,0xb1069e6444c89804a8,0x77f5dcd35556d60d5a,0xccabd4f3a7734d56bd,0xbb2f5554993e7ed3a7,0xefdf491d9a6f3f7990,0xdbe8f30b22276eeee6,0xd3fa2eebd343090664,0xfb994b2917ad941dd3,0xdcfdc813fc4e6c689c,0x7b]) (by decide+kernel)
def stopd6_1:=stops 52 [0x47bf11bc0128c310d,0xfd23d319d1c76bf30,0xc68721837557823f38,0x8419bc6131a388d184,0x1820e4f184d58ce309,0x3098b69bc613101c86,0x34c264066984c254ce,0xcc261c710d309850e4,0x684c80d024b05aa623,0x1c0841a5898d0e0471,0x8e564a870220e7626,0x12f0477023841cfa4c,0x4c808024b0b4822f93,0x86ea004962640ac4ed,0xd4c37caf4c37c11da9,0x39c00a33e73a61410e,0xe79428459ce00508b,0x39c02b311673801169,0x2a56e08e1f40045ab5,0x7278c2b927817a3959,0x3b61b863608370c1e,0x78c6c386d18f9b0da3,0x18ce3003619c6006c3,0x8e2b06101a048e18d8,0x30381083470c1a1c0]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 310 186 [0x6691f533dfbea5934d,0x7d3d3808fa7a74a3c4,0x770dde4530ed6676a4,0x8f913b16cee1a5dc3a,0x4544ede87efa46eebd,0x3f7daa74ee4ed9f4ee,0x276cf4bba3ba276af4,0x28a4f27914c3aa748f,0x77601dccb7493eacee,0x4e6a80cfab07607768,0x4e293dbede1dbc3a54,0xfa8fe7cedd9be9a18a,0x5f9a3d1e9e74c0e747,0xfa1ebb16d1f178ed5d,0xebba770ed5e93bd77e,0x6ecb1d8bb162c9dfbe,0xda1dfa0ee5d953b177,0x10b4f95ddad0ec3029,0xdefa44ee9203964bfd,0xfdb523c367d23d24e,0xf8054cf22483a59f7d,0xa6190f7ed17f33ee8b,0x59e92b064f93e1bbc0,0x2f6aee420d02a67912,0xea8bb4fa92649d911,0x954322f7da20ec5c8b,0x676c111620c8ac9203,0xb876428768fbbcd7b2,0xe7b4becbdf527b0ce7,0x6ec]) (by decide+kernel)
def stopd6_2:=stops 52 [0x68702530c0e05590c,0x8e56468d0243e6d180,0x9a046f1825e08de300,0x4871800682025305a,0xa61840401238005a9a,0xb52008de300080e04,0x520090e300080404a6,0x4210d312800843400b,0x123863b2037400b50,0x227500b3046e981ba8,0x7c11ba607135374598,0xca16a47989410cd303,0x40202a8a60b57847,0xf8f382387d4a0950cd,0xe2708016c3f011e12,0x61dc00702d8960e05b,0x6c4a800405b12c00f3,0x427e200420cf401001,0x85ba38801563b10023,0xe9d83811cac9420340,0xcc00d0e04314c1c088,0x496040558ec004bc11,0x961a0809e25928d040,0x1a801012d000202292,0x808629810111d3b00,0x314c404010b747001a,0x10059062980080e04,0]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 294 189 [0xefdf4adefb44e1a7d,0x81b1167d53035a35cf,0x93c42f5dc0d08973f3,0xd9e44cf679101a3127,0x36221817f12267d133,0x8f034a3e9381811770,0x6a47d4781a712f51e,0x6cc6c06144adea3d1e,0x695137528fa77691e0,0x6a34f0ec8a9c0da89a,0x4a55480db895589d03,0x81b71940dc8dac061c,0xd7fa74c0dc881891b7,0xbed6fbb7dbddd93e4f,0x35e36fb7818b14f35,0x7faa6b7d93e06cc49f,0x18d127777e606ec79d,0x5af51fea3cd340de88,0xea3ebfd7ff7d139d59,0x6223c0da8d7f039d1f,0xfc40cc8a6defb23a9e,0x88fa06fc40cd884206,0x9f10326348e067440c,0x7044bdf40d08bbbb81,0x449372069c40e08fa0,0x4651d1c0d589b031e2,0x113748e637666070c4,0x47035a24421a8d819,0xa3b3038a2927318598,0x4598c4e071440e18a3,0xe80c81b112230c064c,0x7d22f44644f68598d5,0xfa0184f685a79cd9bf,0x603d03823efa8f1194,0x44e4fe88c89e9bdf4c,0]) (by decide+kernel)
def stopd6_3:=stops 52 [0x4402024b0a1008091c,0x41e283b880404f12c9,0x10c53001420101298,0xe004014618a600201,0x9d9c001033b8002009,0x4294207408f81c0850,0x940074381250e87021,0xce2de00119c01d0404,0x23b003c12273700088,0x6700280848a0c015d8,0x92600e01084938006c,0xe00e02024b000a700,0x24801c3c3980147009,0xc01c0288930070101,0x281083cb20028e012,0x70f1f400a0210794c0,0x3c670057a08ec19e,0x501f9e1cf2807e39f8,0x84010024b002c78912,0x10b743400dd40092c,0x88233402004310d008,0x1092801430c424a009,0x7400a0421a2c80053c,0x6c2002e41259c00083,0x47944258005c82188,0x4210d005010868a600,0x9519f9c00083378000,0x400]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 273 227 [0x823d2cc047814e548f,0xc2584644f4c6ab57a,0x7a4f93e2335631ad60,0x4c648544644f4c6ab5,0x4e9e710abd319215af,0x9d2cc464ab47b4f381,0x9964f3d3a69e7029eb,0xfbed58da6defb54d2e,0x11f52a59a9ce1b3229,0x388aa88f9650760330,0xffffffdbf6fba01349,0x2eebf8746cadf0c889,0x8569df4993574ba926,0xc9eabfbaefbe813fc,0x24c3276449e7493a7d,0xefd66cd35ffdf6ac6d,0x51d28f0772988f1764,0xc462a7a72a7a34447a,0xd768934c0959daccea,0x99cb2915bf6f953009,0x907660ed9a652a3118,0xc8ddb2caff61294aac,0x666f37a69d7fba7a70,0x3bee8b9d3ca0320ec8,0x2727]) (by decide+kernel)
def stopd6_4:=stops 52 [0x5f823e06ea0042dd1c,0x4884dd1be09609f881,0x2823b0002586760df0,0x4960011a381250016,0xe700b2411d801639a3,0x243b650a08768a7818,0x447aa5963ac1259282,0x9e59a3f2a7ee47bf55,0x7e0109d0852cbde0d0,0x8768059a570029618e,0x21db2820a33b650ff0,0x670059e08ec9480,0xa101250b4400233a17,0x1a19d0020268960011,0x13704960041c8ede00,0x4b001426e101298010,0xe1080925007ac202,0x10a59da00d2843b4,0xb40043da66f00010cd,0xc7007b6319a00d2c63,0x31f8005a667f000fe4,0xe801da10621bc002d3,0x38423e4946fbe4426,0x1c3018830044610ed0,0x7f66849f44a00219e0,0x34e30cf]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 254 233 [0xac0184b13eef7bbdb3,0x2a3989f27c466ac635,0x857d4eef602b5ea12f,0x3efb56a56ddbaf4c64,0xd2294047d3d3a51e23,0xfefb4c814d2ea7d203,0xd63d20f4e9cb2a51e4,0x747b2cf3e7e5757a7e,0x1e8f951e8f4f3a940e,0x61ffcd50fdb623a9f5,0xd9fbed58da49f31ff5,0xcd9d23e99d0ff111ec,0x5fc8ab9eabf888f676,0xe98c90ad3a69e72aff,0x9bb477efb4c815fcd5,0x4a3c5dd7faff2ca947,0xb11393888fa74f1f8f,0xfa8ff781d8b368f676,0x8f965379bc0e747b2c,0xd73129d734a3e5951e,0xc4668f47814e94788c,0x74d1f8fa674f4e455c,0xf3e6cd04788cca873a,0x32cdb0707011f2]) (by decide+kernel)
def stopd6_5:=stops 52 [0x9a116e4fa01062dcd7,0xe0201493ad05616e67,0x14083150d00524619,0xfab54af0031630c434,0xeb2847c9f23f10bb7,0xc33c01423e678023f1,0xe10d0089c619e008f8,0x8cb01e230c43401409,0x442c0229c46580452e,0xb8ce2deb89e005310,0x95c3b0b780086796f0,0xec5c4ed01d8f79da01,0x45b23d401712e67680,0x648acbd116c8e1ea28,0xc02d729c032b85c52c,0x807130424c01c09739,0x28a69ce00a381083,0x5385c930028534cf,0x807026ce600e04d9dc,0x98a435c03ff12e73,0x22418a280088b5224a,0x1084e8026290c700b0,0x877884940131086693,0xc51400a13a2125002,0x3b800b9e4768014104,0x420170425800ba88]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 119 225 [0xde470c9c9d96483a27,0x893cf5febf97bde84b,0xfafea153a65023814e,0xed5a95f5d7691e8157,0x8cc09720fbd6555f7b,0xff3ff503923e26e710,0x275757e7e74ba4d529,0x52c81d519657384e7a,0x4d3a679640ea8a4a59,0xea8ba957cf9a69a5d,0x3b2d88363534c]) (by decide+kernel)
def stopd6_6:=stops 52 [0x4e884340141de210d,0x8430011bb82124005,0x1f805c10310c33202e,0x224a02d0e10892c01,0x224a00560188380158,0x24a03024188380c011,0x30041469280c03fc2,0x7210276001c210b24a,0x1052a4aa8409013380,0x20e0050a518838014,0xc4840604883921002b,0xa352404ce806a8d499,0xf4ba862b80093b8732,0xdb2f56c8427c748a32,0x5adc2796e8e92f474a,0xb1709772ecbbadf2ec,0x295d307495a0395c3,0x2274e700384619ce02,0x29560070845092801c,0x8838c700384224a015,0x801c210620e00a0e10,0xb6400433c00e914676,0x1d2b6ced8010a79da,0xc040733c02dd1d2768,0x6b70ce332008d99c8b,0xbadf3ac0409b877001,0xb84bb9d600b]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 134 235 [0xca9643b7edf75d30de,0x29741da6dfb5adfa74,0xcdbf6fd4a45be03a03,0xb44f6cbcfde0baecb4,0xfbe996fa5df7a54d3f,0x40f688b8fdf534e273,0xa4273baecbcca5e697,0x8740f6ad4ad3befa03,0x75d07610c0743b59e4,0xd3769a795d743b76e5,0xa27b5d7da8ed599669,0xeb492ed73d3]) (by decide+kernel)
def stop_d_6:=((stopd6_0 ++ (stopd6_1 ++ stopd6_2)) ++ ((stopd6_3 ++ stopd6_4) ++ (stopd6_5 ++ stopd6_6)))
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append (LevelN_append stopl6_0 (LevelN_append stopl6_1 stopl6_2)) (LevelN_append (LevelN_append stopl6_3 stopl6_4) (LevelN_append stopl6_5 stopl6_6)))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:364=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 179 179 364 0xffffffffff 0x10000000000 (ofL [0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=364) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 52 [0x2dc95e1c7e92bc20f5,0xf0bb2fc91332fc92e3,0xef4d78e1f69af0e3b6,0xa387d939bc5f804d78,0xe02f7a3bfd1332bef7,0x4a9fd509993e609993,0x2389ca0bc08fdbc08,0x1c092d20a3811fb787,0x9c117e08e1333ec05e,0x680bcf0ef9402f1dea,0x80bd00125602f04049,0xb65bc0b1fc02a90477,0xf99b245fa63b65f923,0x32eccd82387d983364,0x49c3ec448bb2fc448e,0xd208bf0098449de984,0x1e904778211310fb3,0xf0449df2800893bc,0x844c44ac004042252d,0x804c48ef4c38cbf000,0xc65f922725b922725f,0xbd0bb2bc012f477fa1,0x304091bc6091a37]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 459 179 [0xa03ba59e23b8a2b84f,0x254ef49304f7716428,0xddc2e9edfb7f9e7dcf,0xe1d580176b9de739dd,0x903b49a23bd33c3119,0xd5552cf0fbc934a8ff,0x499b337d75df7dd5d2,0x6786681e876f2cc6af,0xae773c98c2ec58bf48,0xa2a4750a027bbdde2f,0x977719d08e07360ad6,0xec85159a59f4637644,0xd9ffa97467723188c4,0xcd9903bf6a1e42cc85,0x9f06ee790c3e9a6842,0x3dcee79318999aef7b,0x4da30bb2f5d5757c7e,0xd0776fb934deb3e793,0x29b798cc04ff59b375,0xa79b74f32fcbe07283,0x770ed37de34df0b162,0x584f6b94b3edf7ad77,0xc7f24569ffaf39239d,0xdb7c1fab907707258f,0x41f83ef042547fcd37,0x1f8f75d076ef10a01a,0xba1bbc46b3a2a17df7,0xc32f7ad0775ee3f1ee,0xdf7d77beda4ccd2162,0x765e995d5e5f2f319,0x9a5c915bef399d127d,0xbf4f4e935554037de4,0x5dcd353e996309bbd5,0x1adfeaabc98c1f7d0a,0xef6f6e21b4afbed1a4,0x82239a770d24188cfa,0x7a3d2428a19069770c,0x54ee18aa106997224,0x2dc47747a3c8b7d229]) (by decide+kernel)
def stopd7_1:=stops 52 [0x354c12106e986c48de,0x48df304871ba60908,0x6090633cc002467980,0xaa1be605d93e62513e,0x9540c67802550cf004,0x84d2a0bb27e55427c,0x33d891a1c093c24681,0xab1fc08f197c48108,0x902109a1a042ecfe24,0x120497102438127840,0x210928a2408426a01b,0x438cfd404811fa0090,0x3811da0090e04968e0,0x812449c51204192794,0x93047b821c720fb004,0x49e1df280123bc90,0x482024b610024092e,0x67d3c1fc01424090f0,0xd9fc48f89a3f891a2d,0x21073ca2538fe24685,0x1c77c0d1fd0122fc01,0xe009163be50e2bc012,0x45f8a2418e7144831e,0x4a1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 668 195 [0x421502144b00493685,0x9e742a12e65349194c,0xd5ba049274420a1804,0x55da1e13f673031626,0x9cc9dddede0260ec01,0x3607691431454769b7,0x63c48e74469a06345,0x917a9e606444d77ae6,0xb56355031e244c995b,0x2a2125520326201bef,0x2a2410604b95bdbd15,0xb8a48d015e8d409503,0xab08445adedc83480c,0xed3b91ce42a34497a2,0x22346a6c5ed2a07aef,0x273f4bdf79a7730d03,0x4b91622af40e7280ee,0xaadd1e4734dbf3c915,0x6ad6fb7d3a6df039d5,0x814e83357229c037df,0xedc43695a34c640cc8,0x3983fcd719419a1ced,0xe53f526fa5efbcfb60,0x13cdf7d4dbf3c917a,0x9d9134bb804f7774ef,0xe206744c066c4c2c89,0x76eeee210867777033,0x30c964077033629775,0x28eddddd25efa67777,0xe4cddd3b90c819d14b,0x22777734b033e3cff3,0x93f0191eee06844d9b,0x4885d9924d24f2764f,0x5c84ac622349dddc51,0x68c4d4952a41a298d,0x51b7b7318d341df3e6,0x32e6069c53cc88981a,0x8a6defb7bed54d8dd8,0x637e86ee691883ef3c,0xc07734d774d8d348ad,0xfa69aad7aefebba4d0,0x4fa6b2c9173cfbe9a6,0xfcf228acca9dd9b322,0x1b7b734c406a46a1f1,0x6eeababd384222a54e,0x5a36f6e06ac5d03463,0x4d34ad631101a51203,0xcc8819510356206a4,0xc4bdf68d22264ebff4,0x6cc0d38d3d3fb4e06b,0xf08eebab9d681613d6,0xed1b564ba9e6259f7e,0x6277ab723900c44bba,0x4d4a9be025c8264ced,0x20de74e994064d49ba,0xbdb6b9c84b953d3855,0x36dc88d36dedd8e605,0x69aeeee69aa89ed58d,0xf29b117adef1a690ee,0x901b312203623cf29f,0xc9109c901b5103623c,0xd88ba5cb22b6d4dbf3,0x266cfdeb40]) (by decide+kernel)
def stopd7_2:=stops 52 [0x873802490f7142ecbf,0xd20bb2fe5242fc0124,0xb3ec8296b2ee07922f,0x4f897f28b597f40916,0xe495597e4145d97e41,0xd97e38d18976ab4917,0x38e41f7044917e8c45,0xf1c67ccbf9438cbf24,0xdc90bd2f60a8ff04c7,0xb78323fc171fc90932,0x3f60e8ff06c7f248cc,0x4a31fa48217a00904,0xc0123e677802418e70,0xef004861be00a1237,0x9283bc012087680241,0x802848cf004a31da00,0x662ec96a2ec0121867,0x95f28315f289063bc9,0xa18ee247d431dc185d,0xb3063ac96a0c75921c,0x128f895e22c315e4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 500 219 [0x40736da546dae7793f,0xb92ae4c18046915734,0x66ced22f7ad266977c,0xc90b70fbd56f6b9de2,0x864eeef6910692ab70,0x9d879e7d6864ce9df9,0xb7de0bbbb876bbbbb8,0xe8bb0390762728ecb9,0x644eeefef55b9a631b,0x37658fc7915b6bbbb8,0x4ce7cf2681ca96e4c6,0x5df4691cdbdbb9cece,0xe41d81c9a073ef73ca,0xe7df5dece7dee79144,0x597de0e9c80efef079,0xda0932910ac1802ae6,0xf8d14894e7a119cc88,0x9dd7f5fa90e635bc34,0xf942d4e9d3eb1a6d7b,0x6badb404d2655500d0,0xf7de4c62e73fd8e745,0x5cea7ffbd53fc5da4d,0x88a8d039fbd54edf4f,0xa54310998d4698d46d,0xa3e6d7887b49b2eebf,0x8351b4e4aab56afedc,0xd3fbd5631932f46afc,0x9ffe98c93b029d8661,0x320a9920a5f7a5aa7a,0x4af5cc820762ee8b9f,0x6b1c99cc88d70c814b,0x56ea734766f26b1c80,0x4276f6fe22c54e9b1b,0x3fcd35def5bbffddfa,0x4e76dae7790b793cd3,0x573a2a34824d880b79,0xdfe7665888d36adc0b,0x7370c8124d234a8d02,0x1ac729351df26951a0,0xd76e593ea340e68720,0xb56e23b916fdaeb7b7,0x3bbb86ee69]) (by decide+kernel)
def stopd7_3:=stops 52 [0x4bb2507cbb3e62ecaf,0xdb08c7f5ca28bf2508,0x5f8028264cf00104c9,0x8e047e99df45fa633a,0xd87e823b87efa2bcce,0xee1faf0af1fa3811da,0x3c7ea350476c21fa08,0x74c389d9da3f612823,0x68de55e08bd2724ecb,0x130e334c26206f184c,0x7984c70df309851be6,0xe1be9855437cc004c6,0xe0496004d50cf4d50,0x1067f263408e27498d,0x88397c981563b9302,0x880e0496004c68125c,0x2620092e4c08b69fc9,0x4c8011da9810953b80,0xc3811c4b530a1c092d,0x877a61438ef4c80af4,0x70b1de985163bd30e3,0xd332387ea614c8fd4c,0xcbf4c2831de0130a3b,0x1467]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 696 232 [0xa8640acefeb160cdb7,0x9348e40358e4ce6446,0x734f3459def5a673e7,0xa4df7924cdf7d131e8,0xbea79a4d46fbdefb5f,0x9e9e9fdac7d3312bff,0xe69e74b34fa9a70f9f,0x88a8c8a8ddef73c869,0xc680a89e98c0ecbd73,0x77a37df40b28eebab9,0xf6d650a954fb4cc880,0x8d23dafebf37de4d80,0xa7afebff7dafebf31a,0xbab9da80a91ed7bf69,0x5d76954ba02bd390ee,0x3ed332201de95a77df,0xcdf7924d3ed58c2a55,0x6bfafcc6a348f6bfaf,0xffbe9a6a69ebfaffdf,0x3d4d386eeee63302b,0xebdaa7aff5fc466977,0x36fb17746bb852ef5c,0xdf746d6df6eeee0531,0x8cb27d629a8e9bb7de,0xfb4d7e25832afebf31,0x126c1d13a16df6f03e,0x3c37777a6786cf0299,0x5229bbd91e1a5dc34a,0x777b0643b926c1804c,0x3d1f567777b591f567,0x15dd996611e54ee1a,0x1bbc377b9cc3e2c4ec,0x49fa7eeec735fed4e6,0xd34515dcdf7de79176,0x881d95bcbb37df4d37,0x11e927d47fa8f34de4,0xb46fbea69986951b6b,0xef3cfbe86a23d4e7ef,0x73f2446fbe9a6fa6fb,0x7df6d620d379bd0a66,0x6b7623ba7d30df7da3,0x70d2ee19b0c58160d3,0x9f4320cc44ef9d8b67,0x774fa1a7d311bbf76,0xb67d13cb9744eadeec,0x9f43084477aa7e9113,0xf4bba3ba2756f774ee,0x6b57b0e6247dbd276c,0xb02c18a2f3b21de89f,0x42f9dfbed59dc51458,0x8b5e932662478aeeef,0x1b00ee9b7d774eec4b,0x4f30cd20e334d9dec2,0xeac1d85dda5d9a6ebb,0x7716de6fa5526aa033,0x629b2163216314debb,0x6816a77aee87b37d08,0xa4d54067914e8d0852,0xaeeee69a184db7cb4a,0x69be37de34df3bc171,0xef78d8f91ff3fe6fbc,0x73adb5cef78d5fec9c,0x3bb6d]) (by decide+kernel)
def stopd7_4:=stops 52 [0x856804c90ef4c28bf,0x5f8033e538033e57a6,0x8b485f8a1165b8a116,0x5fab31165f88b385b8,0x11653801165788b56a,0x2cef84e3fca1165780,0xcb3bc5061967780143,0x4e4d023f9158fe0120,0x3a56e08be204e411fc,0xdc0bd0833f8d02f471,0x2f801a05e92e05eab1,0x54ee004017a4ba1482,0xd02108e18d84f02f42,0x7c048d183438123860,0x1066f183408e23460d,0x68123c60156378c02,0x8321c6001a0487180,0x8123860802108e1834,0x2478c022da6f18203,0x6438c0020090e30008,0x4871804254de304010,0x6e980008421a600360,0x11d3028702474c2004,0x3000702434c0e047]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 819 262 [0x13a67917bd6bbdee79,0x29cc888dde1bbc9f9e,0xfef5b69b4e52c873af,0xfeff6786cff780e9df,0x2ca784fdc1bef01cf7,0xd77b0eadc0f01cd3e0,0xd36f6dbda987b6da4f,0x28e93ff797fb0eda4f,0xe9f812ee0eadca28ca,0x73fe7feded02debd56,0x3ab74fd3f75a1bbc0b,0x7b72768eedfdeb15b4,0xff115e7fcff4dbdaeb,0xa7981e53c57dea574c,0x9fe62ba7d6e0ec5ddb,0x6dcddfbc61303c957a,0xdd41603bc017ef006a,0xb7211c8adfb7c44712,0xd597ba7ae5cef23bb7,0x22776b9dea7e7973b5,0xf780b7b6d739097a7a,0xededcff9ffab7ea5b7,0x9dbdf48858b149555d,0xb7ea9e8d8a564ba4cd,0xf522ccb3bdb6a5dedf,0xc5b7a18b4bb9ba276a,0x30da7d0c5db83b2162,0x5d0398efed33e8da7d,0xefec3c3fbe9b360ec,0x8ee41c641c69e7a30,0xefbe9b3663000f56a3,0x5be00b13d00dc3c3ba,0xf629deddc32fe460a2,0xc81442ba33feddc32f,0xe8832019c01431450,0x98ce1d8a3e403380cf,0x856765fcbfa4aac843,0xe56b1113208c07b3ec,0x84eabdd5ac7b57692f,0x938745bc61bbc8a618,0x54cf22976213ed1f4,0x842a84cfa20d82a678,0x3b02df5fec8a5d95b9,0x4cff77dbb8041904ca,0x7fb22bdec9dd25ea48,0xae1328ee88b78cb78d,0x75ca7d0e89d596fb4f,0xd1dd13029aff75eddf,0xd53e7e7a678bb67a79,0xa45c8b0ea9bb4a3e9d,0x3d1e454ec950083b57,0x456b7a2111caa188ca,0x2319b76560090b106,0x96f7fd9004f001c417,0xf7b1452b5899040038,0xcc270d24ec3dd925fe,0xe6ac18a293cc18cc18,0xfb1f75c884ff7d519a,0x8f47dbd720123a3816,0xb5a1d5076ea3d1eeba,0x6fba8f47d5bb041a7d,0xc41a55ec412a1a65d3,0x8499712df209362242,0x9b55b91112e4e475e8,0x7129b3f7e816fcf244,0xf4aa48ce750adedc00,0x36955080f44a60101c,0x36f8bddbdba480b7d5,0x75ce889d125974d0d,0xafb49a419a6e3f76b1,0x4d83b59ddd897b4dbd,0xde1dbc3a544e6a80cf,0x97f2fe18a4edfd95be,0x26c5bdb8f646fa6862,0xecca79fdd7ba3d9a69,0xe75ce69aad7b6efd27,0x1efa9]) (by decide+kernel)
def stopd7_5:=stops 52 [0x4f9814e08cf305449f,0x2a04679826a4f8243e,0x27cc0cf27cc23727cc,0xc5a8227cc3c27e1582,0x90e3001e19e6250033,0xcf3000202434c42000,0xac6f182f24f8016a08,0x5511e200aa08470154,0x190e00401544380100,0xa21c0aa095378802a8,0x13e001541086806c0a,0xb509f14e0aa19e546a,0xf8cfa84faa0550cf26,0xa3c33e500a867d4784,0x2a886c2000aa21c02,0xcae4117c5e6a13e002,0xb0fc05b041f879c117,0xb61c3ebe02d87d0e05,0x70005b0ee000b61fc0,0xb1f8b01563f016c0c7,0xe0558ee0469cbe0422,0x343811c4e101a047e0,0x702ac760e0420cfc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 981 285 [0x99e2100cf4db91204f,0xd02791553d108cf40a,0x22af4427b366073a6d,0x91080b7ea9c02340e7,0x9f56e0106213d2cf23,0xa6b8403b8055cd133d,0x3b825d1ab74928efef,0x4bb36627390404b915,0x242c67a681cf56e015,0x873b3940ad60094e69,0xd72813d0e6d6ae6b1e,0xcd34c427a71fcf2473,0xf3c91724588abdae53,0x7564ba073952e9108e,0xb53df3c91014c4740e,0x5cf1fd7a97dfbebaef,0x2c7d048229a72d73cb,0xafcf9f9d3ce981ce09,0xed2a07a8ff51eaaaae,0x541308fa6825114aa5,0x697bef2aeae954bda,0x15d5a51e098c44478,0x521de7922e48548abd,0x23b5ceebb4aa5d015e,0x7d22339d42f7d04ca2,0xa6924999ce9b0054aa,0x431301c1308d7b4fd9,0x44e75656bd049a3e82,0xefb4bdf3c91015ffdf,0x98c6bd96b9d5f3f3ba,0xa0914535fc1328d7a0,0x9c1298d7f039c1278f,0x2729a84458024f313,0x4e74a3816a2039eadc,0x710521998c93d134d9,0x67a722643302dd2490,0xd249f6d68727277767,0x25cbf2fc8655d5e9e9,0xcc8b7bed592c826711,0x5d2ccc972199155366,0xf48970f87c0e7a4712,0xb52a59fa9b279d256a,0xdf54ea33af536019d7,0xfd36f4556fd53d11bc,0x453900ee6d33260332,0x219f6f6e823a6dcc66,0x6624ba4adede99e9b7,0xd7b6f6f5e804f111c8,0x92ab77777f7d37c666,0x6e033a9703d41989ce,0x9b008fc63c0e66d7b5,0xb01e80ae92ba3031e,0xbfa7a710bfe7922e4,0x57574f397e5fd1b563,0xa541348fa698ae00ff,0x9f9c834bdf794aacfd,0xe7922e40540f445797,0xa5f97f4aa4bf5740bf,0xf59b3af55544e74951,0x4d666a1ce25a99d2a9,0x65910982691af68fb3,0x7c669b1bcdf5e82671,0x4679d9204fab7a6693,0xfa633bbba49e0325fc,0x67a69884eadaecca7e,0xfa09b47db7a10826b1,0x71d910cf319ab110fe,0xfbf68bfcff6413c46,0x3826f1145b764e43bd,0x67886b0273104e2222,0x358f864a3896f4ec88,0x7114dbcbb2a973fec1,0x1398c3b77153e80c82,0xbe9866766c6962c398,0x59776aeae09d455497,0x9b18c09e4406413b8a,0xc659d900cf40c4595d,0xd9b60c9b248d8064d8,0x26018027464b24e964,0x902798ca80e6cd98c9,0xb4bbd18047318c77d1,0x378e8ca8cf31899349,0xcc423abb3693d91181,0xa4d827d13027b100c2,0x811119a366355813f8,0x604e2244930a219982,0x311703348e8ec5a3f6,0x8514c6366e7fba3028,0x2f66a1ec881428fa21,0x23209ec4c4e4e6ecda,0x20d8285170da1f6937,0xec9d967d9defd205cb,0x82831911c13f8a04e4,0x18c]) (by decide+kernel)
def stopd7_6:=stops 52 [0x40ab163b801a1c092c,0xa5f023958faf80ab1f,0x2ac7712f045f0223,0x34101278083563b8,0x6006a0024e8d04047e,0x6810c47801a04192,0x6813c4ba50034092e,0x6a0024a801a08092c0,0xd0218870004474ee00,0xacc0832545ec117c00,0xd5823b8bd820c771,0x800e05392c400a71f8,0x80a7258b9c0023b,0x2f87025d27e42d045f,0x4a9f8b010953f17582,0x24725f202008fe0420,0x404011f80080e04970,0x401164b80101c092c,0x802c8961017208fc0,0xe5da08be14084a9fc0,0x23f001008093c20f0b,0xc9300200a32784020,0x91e00084a9dc00802,0xcee004010c47801420,0x1280100497002030]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 779 313 [0xa3344e77dbbbb98322,0x2871a27050a3e88616,0x8c6f40b08c9b4d8030,0x19f46005b3d9e03205,0xfdacf66348c8b17465,0xed5fb79ec89430b16e,0xd7a6320a0c45a5937,0x9f4abda37bed0befa1,0xedde8db8c82851f68c,0x366cc6360326bd9b75,0xc82891f4defa20b119,0x8289137a45e8435e98,0x11905163ed193e911e,0x4da8dfbeb35cf46f7d,0xa66d600c6cda6c648b,0x9275e98cefa300c816,0x7dc19121cc6497f27d,0xf5ed19de2c598c0a2c,0x320133580e48b728e8,0xc82871674d9f4c6160,0x51a28fa75e9172c93e,0xdfc99dabd2e5bfb7f0,0x1917a0a3c550c99fb4,0x964d7b051e20a3468c,0x3e88605262a320a445,0x21910297164993052a,0xa9301cd320a4c6994f,0x68defa10d7bcb22c5f,0x68c9f480f414489bdf,0x9ae7a37be88c82951f,0xb890cab818f215fdf5,0x326d4e9fa92e406414,0x64ca66cdd1899312c6,0x739019e9e6d5c902e4,0x326d4ca4d806366d36,0x45a8c00b4b24c9a6c6,0xb01ea6c47207384026,0x58c6005b96175648ba,0xca9ed188b13e4f88cd,0xd12ca329f4c42b5e90,0x8c80a98c27b46209a7,0x9027fb03261342d5e8,0x2a3184f329d2298c05,0x9749aadc024a3912e9,0xe9a604bffffff914c8,0x9fe92756e4424bdac4,0x7a76adffffffc4b7c0,0xa7b7b7a375fd7e1878,0xb72c632c63429a04f2,0x326d6e4ebb6f6e927a,0x5804733ecdbbf6446,0x27afe8ddac9375fd7e,0xdbbbb98c454e0a6440,0x4d80640375fd7e4e63,0x8f774d8d829b127f7d,0x13a4c613a65c83192e,0x5554d3d7e6311092e0,0x4da8814e8d3fa93746,0x4bb984058847225c42,0x6dd2efbebbd3a423a1,0x93e0a7c53e9314d9bf,0xfbe80c905fcd9b30bf,0x9d3eda1e8dfbed7f5f,0x9d375d31842554374e,0xa00baa64c9a49c3c3e,0xd555b7b722125e993f,0xf56fffffff5ce99713,0x24e4eeba8ff7db593c,0xbb4e449f67fcff053e,0xed3a64f829d105362e,0x4b722a76add2eb76d3,0xfb7f054228f76dc074,0x2a7f7db59b]) (by decide+kernel)
def stopd7_7:=stops 52 [0xc0083c3b801004f12e,0x8040496002010125,0x8028c96002009425c,0x8021887002840121c0,0xe21a811f440a997c00,0xb881530c77020c254e,0x510d4083254411d863,0xfc700831dc433020c9,0xa12f9d02907d3a1c08,0x743811f0e81083e010,0xa803a047d3a04284fa,0x8ee740831d401d023,0x1224f1002447e001b6,0xef2f800e04892c1438,0x3b9e222f867a22f812,0x487000809125801e22,0x5e006cb0125800a024,0x11dc01b0210962f104,0x6c30cee6cf0be6ca8,0xd82024b003678770,0x10913b803605192c,0x146c090e0008489cc,0xa6c5e4be00d810c438,0x7e1230520fa3ee08b,0x1c021]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 809 337 [0x7a197eed2bd3d3d37f,0xefa1d3a49752ad3a21,0x76631125511d5554bb,0x1fd7f5f9ff6b3d8bb2,0x41fc7fdf524d2cd2b4,0x424ba3c9dd3ababdad,0xdab51955534f5f98c4,0x70e9c3a7a71083a7f7,0xa5947754e03375da7a,0x6621255c893ce4ecd9,0x22766ee5009dab7c8,0xe8980ee914817efb4c,0x18c211b37bff7fa6c6,0x97a3764080a663349,0xc05bf5ffe99732d42c,0x896fa02f7fa6c6cda6,0xc8936fa5d52e65ab7f,0x66924980164440b02d,0x526005f3c902c8464c,0xd5548b09cd53331e9e,0x4b3225ffffffea9806,0x163183f4ce23b8cf96,0xe05a994d3219009a,0x312d5ea4c21302c630,0x6721c467df44641dd1,0x4c383cb11e32c780f5,0x2cc530c8a61a6c9339,0x44c8b5329a64320134,0xe89c16119f7d119177,0x741902d63201310c0e,0x33603c643a329e2a95,0xe324796119d2caeae6,0x4073d2a03322ae702d,0x8dd58dd9aac07a9b00,0x74a814ebfafc01725a,0x2ecc45a8c4f93f4714,0xc51d53dace2a6cdd7a,0xe2593ed1084c0b7a01,0x8f13922c473455c800,0x74c4752e12d4e91e91,0xb9c22b4e91ebaed13a,0x766209a5da274e928e,0xa203d59c543f0febd0,0x7a180cd96699994fef,0xd3a7d0f9f9cbdf5240,0x6119a49d02c9a69e74,0x88ad33379bc245a8ad,0x7454689e78c91e1a52,0xa0cd24e804d26f3132,0x6644273d1332644203,0x3d01dd3ea8462327da,0xd5e80e804e9d34ba10,0xc0f44b27da748a9d02,0x27efaeba49740552df,0x66f37b9ea5d0fd75da,0x3d109fa4c9d73d2a92,0x8e734d0d36379bed60,0x8c44112c07a25bdb58,0x54d24c4b249d32c211,0x698bbc3cb133029805,0x19fbef24538099691a,0x4b34fa1a79c8934c31,0x89ce9945d80cebd025,0xae9d34927da6621279,0xf442529d7a9a60157a,0x5a1e32c5330c4784fd,0x1cc1524e6308cfa200,0x864eadc885ffffff70,0x289d5b]) (by decide+kernel)
def stopd7_8:=stops 52 [0x3b8038047f0a7008fe,0x8e600e011ec01c02,0x841e4f1c0210a7b007,0x9822f800210792c140,0xc29c11e3b8a89e2f97,0x281063c97001408f25,0x7025ea5f000490f25c,0x3aa008e1e4e95023c7,0xe3f8679e2f811c9079,0x510f1fcf0f17c24c11,0x2023c96007878ee0,0x1443c97008008f25c,0x1793c5f002808f21c0,0xdf280743bcd6823c7f,0x47780fc08e701d1e1,0xf291df280523bc0097,0x12449402c04913500,0xd47a08bd5833cbd00b,0xc3b610058093c58f0b,0x476c200b012580163,0x20ef00b010c434020,0x1084b803c1077ca0,0x810849400a04213584,0x19e20bd04bdcbd002]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 714 356 [0x7366c9da9d220ca5f2,0x5dd61567274fb6a978,0x2e2eedc457fffffd5d,0xb115b8b17756faa181,0xdc75ce4595c3b10ae9,0xc0b4f380a884e6dc66,0xc54c18d2ae1d8a91ce,0xf401602b80a86aaa6d,0x5ba55c3109c8570fd,0xd1104ffffffe9a6aaa,0x52a270eededc884261,0xfffff9f37403526f11,0x86f98752dbdb83b37f,0xedc847225ebffc4678,0x16e00b4cbdbdb806ed,0xa674b3c047b7b70258,0x467a6de8c44bd0bab7,0x8a1dda1039eadebffd,0x25cf88c85d18a8c2ee,0xfffa6df00ddbdbd0b1,0x8defb6f6e213d5bfff,0xb9d32e9f536e4424b9,0x7efa1039eadffffffe,0x2f90862c598a8590b1,0x4b3edeb3b381ce2592,0xb343cd1ab9fb2e583b,0x990e81675d4fa1f458,0xd2f4c614dd3bed1b4e,0xb1fa5d49a27acedd03,0x98c69a1a4980efbed3,0xf4ca6f37b9eb3b977e,0x1ecfe459bd2b7df52c,0x67e992baeabb31bde7,0xd7fafe873a3b877eb3,0xcd28e9e7377289e872,0x7bd695184e692f7de7,0x4c99b33189932968d3,0x2108c80419a19a4100,0x5fee26614b26d11326,0xa37df59b375d36daff,0xe2968d5ffef3b7f8bb,0xa595d077eb7f6ffefa,0x6191d1cc63f6322084,0x2019490747ec693042,0x254cd33162cb9a3fa3,0x6ac79a6dab9b271ee7,0x77e790254f29b09c91,0xe9a6dac9748c7700c9,0xdedd98526ed6a76ad4,0xa5d24ba9544353a4ce,0x75da569d55d076eaaa,0xb0c0b2a23300957695,0x62b44cd2ab3007f911,0xd5176aaa1957f5f98c,0xc424d30d5ab0e95a02,0xf2a74c4276a998c86a,0x4ad1bcc5dd7322b7ed,0x44d556d6294d34269b,0xda9520868d54a5a343,0x9061661821c76442c5,0xd34ab90c466928ff3c,0xb52e072a03992e54cc,0x572cf67a71ec7201]) (by decide+kernel)
def stopd7_9:=stops 52 [0x47610004213c7820bd,0x768017208ed0050108,0x2d94001084b400c310,0x25801e083b40027821,0x1a0010868964200084,0xe00108188680280842,0xd4bf1ba8011fdd9017,0xaa1c08ef1be08bf1c4,0x1fb0800e04970e7857,0x47e2004ac4fdec801,0x11fa8011af3f06ea0,0x247e7e9b14008fd148,0x8a39fa8010b737500,0x9a823f400a1c092d1c,0xd543811da37c117a38,0x590800e04960e04f0e,0xb400248276801c09a2,0xc00e04310d00381444,0xc823f1e162bc9a962f,0x470f5142e411eabe45,0x502c876825f65e8b90,0x2000b225800d1823b5,0xbca893e001641886c,0x14e097e9dc5461893f,0x14f0bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 764 379 [0x8e88675d264dd768d,0x9d3a149b75d264d2e9,0x375d0c0272676f6e4c,0x4bcba4c62b40ecfddb,0xc69a1a06f00ca86631,0x755d80e9110ed38455,0x322757dbaaaa69b6c8,0x1953d132369bf953d1,0xa6313265fba6bae959,0x697494752675da26aa,0xbb36aaa4443a8edd2,0x106eba455c64462311,0x9d133264c8924c4660,0x11bf756f46264cc610,0xfb7edf748b7d5b08a9,0xe81ededd1d93fffff,0x180c9bcde05398cedf,0xaed3d3874e1d3d3959,0xd388487301993b219b,0xf0194774e9f3e64153,0x9348de7456f804ea6d,0xb0f0f4edbe87f93366,0xbb9a6db90499b3ab52,0x2a7a775df9ecbc42bb,0xebbbbdbef5a49a7f7d,0x3a03b98c9743efa54e,0x6a6d2e03aaab4ea6c2,0x55499b3ab1bb157f64,0x17ff656f9695376f95,0xf66fffb361d133676b,0xceead46f9da6c423d7,0x9bab066ab004e1804f,0x90a8e954d95005a964,0xe02398c9473189f27e,0xdf48e60d7f5fdac6ed,0xc7b27e27b309f96502,0xfdd808e9a62ec9f27d,0x8c4eeee1373e7eed3c,0x9118c97709badec859,0xfd22c3a47abec59011,0xf5fd2386023d7e00ba,0xd7f5e882c4f6bd5ed7,0x9a5178c4f691d34f5f,0xd35555dfd7700d7702,0x11c3366fd366c9fb33,0x75e866f434d93e8161,0xbfbea45d73dac82a93,0x1bfdf526239d26224c,0xb229d798e737bd37ed,0xde7cc9fbaf5e7bf637,0x6d623d77770917a597,0x6525eb9dac03bd044f,0xc27a24cba49cc6ab30,0x25d32906a16218497c,0xb1752f46225d328860,0xd4a2188932e630ba30,0x6224cb98c2c5a4c24b,0x353da7a7af526239d2,0xa06ff7dafebf31bdf4,0xc3366fd366f9ddbb7e,0x26999ce9f40b50b239,0xefb659af79f3e77e91,0xcf4db91204f965af5,0x153d380cf40a99e210,0xba08e253984f224bb9,0xbb7b7a67a6dc867dbd,0xbffcc67a6de8c44bd0,0x9c95c695c76039eade,0x32a97b]) (by decide+kernel)
def stopd7_10:=stops 52 [0xe005020c938a0808fd,0x77ca0028ef0028619d,0xa25c0053c3bc00a486,0x97e005040496801409,0x618ef1454c31de28a9,0xf8fe2872820c970a47,0x34877bc485fc331fd7,0x91219df280243bc00c,0x1246897007890ef00,0xaf6023f800809225a0,0x5408ee54c04af550d4,0x75823bd50248a77303,0x47e4ed543ac11daa8,0x8110133d51550467aa,0xcf0470fb048dce1f6a,0x45e8060a578cf385d8,0x13d39c017d0476b070,0x7e1c8cf27e1b8fe001,0x862bc00cf2bc67c3b2,0x5e823b492822f467,0x7ea0520eb0024c11ce,0x1864fc21865f006125,0x3c685f42785f14]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 650 262 [0x2bbdeae77be8b31832,0xd3f3cb9c6869920632,0x35deddcf20c6c41788,0x973bc1dae266cfdeb4,0x7cbdce2a232a23a7e7,0x2c9131818c882f3129,0x4598c0c6c4817a8d10,0xdaeac3dd0bd7573b9e,0xb4fcf2e76baaef7ab9,0x266cc4e7e0d44bfdd,0x4f2a73d9c885efa018,0x3915aeb5c124b3efa1,0x2c5831d177bd69291d,0xa8daeb5cef153b3dc,0x1277ddfa37be869c81,0xec8c625232169302e5,0x5de1e1c4f45831d15b,0x9d952efbc23baeae72,0x25ddf7da77df4074a,0x4769dd7488c775d5ce,0xd7573b9e7d6ed984f5,0xda77df4074a9da721d,0x93ed3322139c8a9df7,0xbd18497318cf4c2311,0x7ffffffae74cba7d4d,0x775df17bd5ed80e7ab,0xdafebf2af57a6f7d2a,0xcc6f7d063e29f7def7,0xa6a69ebfaffdf6bfaf,0x4c6039d26224cbfbe9,0xea334fb4f4f5ea4c9f,0x4f4e07a9a706423cfc,0x73953d3d7a9a7f4c67,0x4e07a8127d4081918d,0xf3cb34957b56f8854f,0x6d8a71fcb9d2738fc7,0x367ef388e6d636ce41,0x8881641a8d00dc892b,0x2af4c474908622011c,0x119e9f5816548e9e72,0x609e873a48464884e7,0xe48c79111cfcd3bdce,0x34d0e69d3ae65139ec,0x7b39131f5e808f463d,0xa69be81cfa263c888e,0xe4487431f5e7281bef,0xb7dbeb1e10f3c884c4,0x79f40e68d03d239493,0xf2473a1c81e8429e7e,0x79f9e7d039f7d031fc,0x5c202c9e541607b5ca,0x40297cbfde34cf0849,0x13ae8325110bf92653,0x7922029d7a9b57b4e9,0xaefec3c3c077de11de,0xea7da7492e8447771d,0x3a259daf4192891eba,0x29df689d3a62]) (by decide+kernel)
def stopd7_11:=stops 52 [0x184f94784f807818e7,0xa4fbc6164fdc785f3c,0x7e3c0c57807857bc61,0x8325d081463f210404,0x11f5080020c9342000,0x4687f4004d0fe00234,0x80a21fa5013437814,0x3f40040476940808dd,0xa597e00d297f00146,0xaf2963f800510324e0,0x6047580d408eb0054c,0x3b801ed27f80027c06,0x8ed00506199f0800c3,0x6ca0856ca0857ca080,0xe1dd0803c3b8202787,0x61a678078c2ccf0171,0xe11e15e01e343b803c,0x830cf0051e19ef1415,0x2024b80023ca77007,0x1464b210008092c840,0xc43a10028090e8400,0x68960011a08ea84001,0x202]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 1052 396 [0x68e46073b9d6a1671d,0x3da77d34daf40a68e4,0x8fde11de792201de51,0xdf69d4f3a5d4f3111c,0xb9ce8e468e46273a77,0x11df784779e48b9029,0x2b8cc621ddd76b9d53,0x80af2a5d3184752b8d,0xaa3bd7375da260592e,0xf4e23b2f97b36603bc,0x8e46efbed3befa23b4,0x779e48b92299140ef4,0x13d75dae754c474884,0x15e521dd7573ad015,0x9d4efbed1aebb4aa5d,0xc4375d5ceb50b53ae5,0xeba19a059d029a51c8,0x49fa6ae7b5924e8d99,0x21dc9934da8ddad5ea,0x4edbf246cdd7a9b7a6,0x4d9b202c4cd36264ed,0x81ea031a03181cf565,0x31bba270584f4c6029,0x3255d0640b58c804c4,0xa47197a634bf45f262,0x61f4f393fbed322534,0x63d20f54c1938a3c0a,0x4bf97f0652348947ed,0xd2aa32f7920e6f7bdf,0xcb2203832b1ae7f7ab,0x24ea5115d4a073bdf6,0x413f7bdf6bfafcdf79,0x24a6f37fbed7f5f98c,0xe2c598c2bb8aee5efa,0x51d1ddef39def05ddd,0x981948dbef5b6fbc1e,0x9b35c0cb45c4cc1968,0xfde0d84cb2ebbeb5de,0x6b9c69a937896a211d,0x7f814eadc0dff46d7b,0x80b739522c201a45b,0x24a922fcbf3fe7fcd2,0x96531934d00c4c9884,0x9a9e4a98f9353c8162,0x4953c97e5f9df19df1,0xe6a5a342134db584e4,0xd55ed3ea3d2cf29948,0x1938fbee7e9f4efbf7,0x8fa22ba3791f72d23c,0xf71f2fbed1bc094195,0x787a88f025f7d66cfd,0xbdf6a9e80f2cae73a4,0xed2a4273f7d22f7de4,0x5bdf69d2275d065e35,0x1e23bcf244057f4fa4,0x4d58c82723b489c61e,0xe743a334b88cd33e33,0xc6f669b63dd73b9ec0,0x984fdf40b2b5ebcf7e,0x4f9535535535536aca,0xb7edb009fbc69a20ff,0x6268331135047fb6fd,0x8d3cd2a9a0cd44d066,0xf9f31fe9f2211c7d0e,0x787f8ffe7cc7fd1a3f,0xc669a9f68daf7defa0,0x6aaabdf7ec7f601a5c,0xf69daf69d24ba02a44,0x198ced2b4dfc4f57fb,0x52e80af290ea5d1a5d,0x74bb4afefb44dd7405,0x9e3f1f2cace503d575,0xefb4efbea0ecbe5ecd,0xfa5722af6e7b51d952,0x7d41de7922e79751e8,0x76bd065e3efb5ce9df,0xf69d574ba9269f53fb,0x55a7524c874455077d,0x7da091ed8d340f69d5,0xb76e513dae6aaaf3da,0xd3b280ef3c9163f1fe,0x2ba5df69df7d11d4ab,0x5cf3eb76d5b9cf2fa2,0x31eb9d3befa83bcf24,0x40f4b88eb9af521222,0x554bbefb6b279c87b5,0xcd5ce02a6cdfb33db2,0x5f555497bb76d3e904,0x24fa458c47383371f5,0x3ea5989e83391e7e72,0x15d6fb66cfda6743fd,0x9127d22067635ce926,0x194f15129d12b2953e,0xaeae633603c6419e8d,0xaf419e89bd066e2926,0x2cd9d59553d4ded4fb,0xf7db5bd067e]) (by decide+kernel)
def stopd7_12:=stops 52 [0xa2344b804004d12e,0x39043b401404d10e0,0x213a960026e101258,0x4696801fe10125a002,0x96804010125a002021,0x680080a225a0200404,0x800808621a00a04048,0x518621a020028c96,0xbc01a52bc01a504778,0xe95e00d9823b402ff2,0x9608ef0055c11da021,0xf80004678029657802,0x3023ac01ed23f80023,0x61f9831d6c3c315fab,0xd543f2bd88e604192a,0xfe3b45e97a00fd8c33,0xb4217a0076843f6208,0x1da10ed003b461be3,0xf4fe882f400ed18678,0x621a00ac883b4ac882,0xe2f503e16e6e807c20,0xcf8621aa873e3b46fb,0x8995ec4c7f8863f801,0x7c404cf543adf1daa9,42]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 667 415 [0x6decc6e71e1f22cc46,0xf7da644afe94da375d,0x3a5993be7e76bedcfb,0x7a79d0fbafe27a1f3f,0xcd0f9e4890269a78fc,0xa36bc69a5ec75cd23f,0xfcc6a1fe69a1a84fde,0xcc6493e619a6fbe930,0xb1d97bea79d59543d0,0xbc762d5f3543f43f31,0x4c3f54dddbbf1831a3,0x7e87fe343f73574126,0x7a6f7bd0fcd0dddddf,0xfbc9f43ae730a32af5,0xe7abed967df55dfbe,0x2af31ce1a79a6549bc,0xfdbdec007f7abd30e3,0xffe86405367eebdabe,0xd224d3139c34f39bd6,0xb35e9891fbed735def,0xe3f1fcf32cb5ed6f6c,0x67ef38ce45dabb7390,0x66273f06e71e2d3cb3,0x7a5efa92f7d00c0133,0xc8bd00a8d03d008435,0xf22239ece7df4d352a,0x927efa2c5fa073e898,0x57cf3e81cd1a07a472,0xef5b6153245efa69a9,0x332becc6476014be5f,0xd48f1f8f66ceb1f529,0xafb659f52ac4e7a7f4,0x79e5953ceafdab039e,0xfb53dd33a659b3115a,0x5d23eddfbeee91f37d,0x3e30159bb56ad57b71,0x47e3d9fbe998f43e34,0x7c7d1e8f0e9ea5668f,0x362bca9f15d1e8f0f4,0xfbeabbe65ce9f3c917,0x7816ae65efa0726ee9,0x422157220b125308c6,0x8e4c344b29ca0689c8,0x72967896539405d63d,0x4c7a79b01ca02eb1ee,0xc88f213c64c2639b58,0x4ff7926509f2b84403,0x2a7c10a8cfa6311cb0,0x54a4fcbef18ce4393f,0xaea500c22b4fa04bef,0x20ec4a700934e41074,0x3c4339c8869695caa3,0x807586524c43114e41,0x4eba0153d3d4a03320,0x4caac047209f115cb4,0x643129c036930b352b,0xab6473fa853d5baf40,0x2ff2336732cbecb2ab,0xb69f44f1913d13c654,0xea8cb1cfea14e9f4c6,0x55ed109]) (by decide+kernel)
def stopd7_13:=stops 52 [0xfe95f1147f3fa70bb,0x7002f5f1da495f17a0,0x65f959184f80126f8e,0x3843b4015918678044,0x7c96800828df25a022,0x6578008f8621a02004,0x1577c7680892578044,0x2f8024729c02472bc0,0x981f4e980a13e980a1,0xd300c750074c0ea00e,0xee00e181cc01c303b9,0x21c00a303c872a6078,0x8a772a896578060786,0xda93ea875b03bd5304,0x460d0de0023581f450,0xda8c33c01436a679,0x1460d10e0023581d4,0xf44a009f00c1a0c438,0x13caf01134af00c549,0x28023c014083250f01,0x427cd62368031523d1,0x6c97b1447f1566b11b,0x114caf00386c9da80]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 576 433 [0xf2ffcf29321c986739,0xfb2336728324447397,0x9f3c90ca90fed4be,0x58e743913d2194fb46,0x53a3e2981ed729e7ae,0x162d2efbc23bcf2449,0x80ae4e7e51d1d0317f,0xda0a90ef3c91732cae,0xe5e70876ed843ef06,0x4aac0f4dddb439cc6,0xe1cb22f4641da9c98c,0xd18027efa2c5fbec8c,0xbe84916813af48653e,0xe784d9b3c0df288e24,0x816b76c0242def388e,0x440592cd8252c0101c,0x52483302cc171620ac,0x4159622319da42b3c5,0x9c42225d2e98ae9e32,0x50580aa4db8a953340,0xa9c812f6c303c47315,0x19808e99499b3011fe,0x4b2623c8047b76ea54,0xb80554f9f32081d95b,0xeddb4cbc049974ba44,0xcd9808fa97139a2025,0x9cbcb94bcbfbefbc44,0xf4669a603a96605b01,0x920cc0b305c5806754,0x19a79c02a47a660534,0xd7f819915fc46605b6,0x1016c8984791251ebf,0x678adba2e7cd02229d,0xb74cc0afe44633b485,0x947b76d3ce011393db,0x2b76e8aa9888fa6644,0xf7d811ea98383d103b,0x84bc877dc267df41d9,0x2029b048535094e524,0x790bde34df78c24fb0,0xe957a69befb4cc888e,0xd099f7d07707852865,0x89e173e724464be9df,0x3c24f82d350a9fbe83,0x7803290e5e7849f05e,0x1a63102d087a36e320,0xca4d4980376fb788cd,0x6c6524c00ff99393a0,0xa7]) (by decide+kernel)
def stopd7_14:=stops 52 [0x800d918678008364ed,0xb3423fb171fc58d62f,0x20cb70069caf34e70b,0xb15e80d097f1547f40,0xe3958eb40685b9be82,0x8878f11c578e23a578,0xf0562be2b8fe00d0e1,0x8ebf958b1d60301a39,0xf12c5792f2c579cac5,0xc64af8b23f97b2c578,0x8af0958af004bca700,0xce5247f00524bf14b5,0x309f283c49f003c431,0x1493bc01a0c31071e2,0x3500225600a495e002,0x878423a578f1085780,0x415e018b95e00d0418,0x507899e022d95e3c5,0x7801e230cf283c48f0,0x14a579423a47808ba5,0xc6caf8be3f97b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 538 437 [0x41934d498d3526003f,0xcfbdcf4266417364d,0x6329b08612dcd96798,0xd04740c9369f19409e,0x94da41a85886419a20,0xd8860c9c9cc6b40f1,0x42cc649bf3ecc6cc63,0x46ec478c806d986433,0xcb26cc2c5f9f72dbcd,0x37e7d98d886a361086,0xd24e6355a6b6d10c9,0x6e923a3cb6ff3ed9b3,0x26227076eba2ec9d27,0x3342fc7b350b00d42d,0xdf7f66a37ef50b00c0,0xbdbdd8cbae806d0668,0xcf194dbcecbccdd914,0x2d54d26b58c612cc18,0x9b5bb69b5bb69b55b0,0x8ba0c91603260b711e,0x6cdd0c882c430b2194,0x51b219505d8ca4dfbc,0x9b7a8c882dc874980b,0xf05f5f7ed7ac65026,0xa4def184ec3a8474f9,0x19109fd3da49a4c4c9,0x30c632613cc6cd9863,0xef8cb90e4fb24cc4f,0x76e44775db76cd00da,0xbb7c84213f9e32e33b,0x2209c447f056dd76dd,0xf8fba3196c4a744053,0xec364998c191e3290f,0x465d7400ffc6176ee5,0x3ff78def24de318476,0xf0f6a33ef18dc7d9a8,0x5b49bceabe60ec8b9,0x36c03096f066ddb00c,0xa09a93104c86691ecb,0x32e33b76cd36ddb819,0xf3c650f1991139399e,0xb75db76f9984cc4759,0xcf4f51ba32813b7015,0xc166309633cf192266,0xce5a8d42cc6264c864,0x8d819b394dbd464d00,0xf7a]) (by decide+kernel)
def stopd7_15:=stops 52 [0x8caf01184af00c74a7,0xff19c7f493194bf011,0x629be0062c63f5258,0xb00314ef011a4af005,0x24b2bc00c549677c6,0x31631da0020c53b4,0xc00c518678028314cf,0x2fcad8bf2ecad9ff2e,0xaf8de3fb211fd8fc6d,0xaa3f80b02a4e700c8c,0x4f942ba4f80c160e75,0x58887d8023e5f95d18,0x72fc8f8fe5025837c2,0x23895e02e583f8022,0xcf0050ae99e023995e,0x2bc011f0877802ba30,0x610f0012c444ac011f,0x4af0012c0c43c01409,0x19b60ee00c84af011d,0x3c05cb0770044e5780,0xbe1ce254be016230c4,0xc94bf49a28bf162254,20]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 517 444 [0x73ef398f53cb09cf16,0x5066acc73ef51b0336,0xddc3efa69befa4329e,0xcebc69a0788f7521dd,0xa6a0ec0bfc02623b91,0xfbd2f364d4f8da36eb,0xf9f36799393bbef3ae,0x634d74d35c74817904,0x4b7fa34c4c9978999a,0xb46a0ea8bfeddb085d,0xebc68bc5e69a007eeb,0xddbe619a6a59105f44,0x368def08c9a2192dfe,0x8bb719bbef3ba330d9,0x77dee7213320ab9b2c,0x1082150b9f3077ccc2,0x4fbc04f77770b84213,0xe86439dbb74189988f,0xcf20c413b76edb5447,0x3ddcb016c993511f4,0x611e85aadfbfba14c3,0x597998cc4b76b5bb76,0xf965b7b84078cc1c1e,0x342f22a8ff6e4227c9,0xbb27c3261bbe97f84,0x2f321cb9cbcc81dd1,0xb4bfe85e10a45e003c,0xf5d77df434d9b197f9,0x5e8136766c647a377d,0x1a6fbc2f17d7396550,0xed9a6a08f33dc827ef,0x3e9dc19db96574c676,0xebb6d020707965e6e2,0xf6ed881ff85e2fa8fe,0x93261d0be522965805,0x93bb95d21765693b8f,0xdaca23f437357cc81d,0x64c9a08f33dd22f22d,0xb80b6a0c6a0c744c0b,0x6b76ed6b74a0c76ed,0x18cbfd064bf2fe97ff,0x97fefa42c918860d9b,0xcd8c64ac91d2a0325f,0xdf3bb955c8a50764ae,0x430041f0f894d24219,0xddef73cdbdb914eadc,0x1ab9de4f]) (by decide+kernel)
def stopd7_16:=stops 52 [0xf05e801de0ed41e0bd,0x3c463f4078c8768b9,0xef006dcaf0053c1be,0x783b40788ee77ca01e,0x29e0cf01e231da002,0xe8080b737c07818678,0x77002038621e011c95,0x9ce4043863b801010e,0x180f700c9caf004054,0x80813b8010c0738a2,0x2190621e019495e0,0xf284171bc0082e0c93,0x829c010b87f142010d,0xcacaf004030c41c03,0x2e8f2770020344ee0,0x105c310e005082e438,0x8310f005080443c0,0x12795e00814f3b801,0xee00944af0040669dc,0x61887808f657802170,0x3cc619e010095e0084,0x9b9745d9065a18ee00,0x24f89f1424fe21425d,0xab14]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 611 453 [0xfd1b5fd7e00b49a20b,0xf78d344176fb7804f5,0x82f9d13a69ebfafe8d,0x6cdd733180e6419228,0x1b46f9a08f5f892e44,0x753ffde979cff9fe9f,0x41329ff3ff99393d3a,0xa634d09a6d0eebab9c,0x1fd1adfdbfaaa91539,0xb5e36bfafcdf7a8980,0x6ffcc334d4d3d7f5f9,0x1d39a6fbc6326892e9,0x9c5da69e5f7a503c66,0x97dee7a1539055ce9e,0xd77d7ba7e7cc1df322,0xa816f42d0972129dbd,0x9f76f884f2f2e05bf4,0x85047886979dbe452f,0x3220b301602da6dead,0x134a3c4339de525ecc,0x7a06b76d43288f00c0,0x781631ad687874fd84,0x57c6b76fdeddb4d804,0x5640c974c3388f4d95,0x55c325d80cae213d2b,0xedf22b7edf2b7cc27a,0xb76e9d55542d2f3f1e,0xb0334bb6edbac23ed6,0xa765e654ea7ff7f663,0x8fc2acf4e05bdf6d6,0x47fbc61381e80598ad,0x3ab60153a645e509d4,0xea9748b409894c024d,0xc47d5ba6dd2be209d3,0x8e992e22a9b74db4d8,0x643a823d46623b6ed9,0x3f6eba05b49196fdbb,0xf2f6ebb28bbafe452f,0x6c2823c432be74c8b9,0x1addb415a3016d36f5,0x888b7739555447d1a0,0xd3651235123b76cd36,0xe9b7b76edb76dc5536,0x38c912babbae986611,0x976032ba69e59695ab,0x5bf4f6129e5969570c,0x941df1f76f915bf6f9,0x7dba95c47d4bb9c413,0x16125493aedbb7ce44,0x94ec6324425be20b31,0x66c1416c084b51245c,0x16a2f7d00bd211ed6a,0x54580203912d48ec15,0x40729b20ca6980]) (by decide+kernel)
def stopd7_17:=stops 52 [0x4f80746d89f74284db,0x13ee8319627c03a32c,0xab746d8ab74284db,0x156e831960055ba32c,0x997976385095ecbc7f,0xeb7438509d681d176e,0x63add0a12c75807438,0x84db8fae8509b601d1,0x3a36c03a0c71c7f742,0x7410eb00e861b600a,0x9600a3a32c03a50758,0xcc43156cc47b00e861,0x13e6e711b627cdc93e,0xc4f80c46589f0188db,0xb002af11b627f10632,0xac55e20c658015788c,0x30db005311b6031163,0x31283ac062087580c4,0x780c430cb005311960,0x237802294467806665,0x4f809819124c5172,0x7004a6578066a4f96f,0xf0026d11dc00a2e448,0x1408890]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 711 455 [0xf7d2212d4ae46c1296,0x5c8c8e7229b05c5842,0x9241905690b8f15009,0x9804a59c253cb085a5,0xf29885efa449b20ca6,0x57c64aa9c8aec6c153,0x2cae9257635763d0bc,0x6524fa0cd1663cf19b,0xdfed36f7a85906b590,0x419493e832a58c6536,0x5903496ddeed631ad6,0x50b49924fa8cd58c6b,0x4b18ca6db7da6ccd33,0xabb1abb1e8c816d9ec,0x63513219f7d12c01a9,0x13b19ab24c413a357a,0x84a74cc42529d7a935,0x59a51e9903d10bdf48,0x8cfdf52ca59b2cd12,0x9576331d279666cecb,0x5763f19519b2cd3a6,0x2029b05c5366273a49,0x18993e19009ebf6213,0x1573816a3104c1d9b5,0xd8cfc66bd49a8980c9,0x2015d99784aec6078c,0x3cb53108067df41cbc,0x5331d4aec605351c9f,0xa69761e53759ce92c2,0xcb01cd59047015d8c0,0x6af0aac01559047708,0x3c24747239c8a6c121,0x16964906415a42315a,0x391df808cb508e879e,0x9277ddff092af9e155,0x64fb904d8f3c2b2cae,0x4e89db6a79c4553ef5,0xfbe83b3efb023fbe81,0x4266673a49877dc66c,0x2f17884c80a6c1214d,0xaaa45f40f4c902fa26,0xe89d2a455e8386203a,0xf767cfce455ce05abd,0x7878cfdf520fed13f7,0xd3e13bfc33659f7d07,0x854d42a7efa0e4784c,0x32bffbc9e7ef1849f5,0x8067e8a89c5dd113b2,0x2407a4157fafe967e8,0x30d3cf4cc0f699814d,0x83b27b4403331da24d,0xf2081dfaa17a43befa,0x9f70a9fdf41e9fdf59,0x9138ae402871908f21,0xb04013b04653a27729,0xb4cc8097df6a549112,0x663b455fc8f43a6607,0x4efbed380268153a96,0x97a55ea41d3cf4cd25,0x3da743276cfbe]) (by decide+kernel)
def stopd7_18:=stops 52 [0x88ec00cd48f2de008f,0x91025e4810c55a030c,0x78a4025f90b1025710,0x73b551272bc00a24e7,0x30cf0049e21de00212,0xf9063f8f3fc5b8024e,0x6dcbf143cc41ef2147,0x700ce4af146dcbf66e,0xc954af90e3f80fdb8e,0xb710133c00adc2127d,0x15a024595e024495ea,0x8c8ed00d8589dc2b59,0x19d95e01b2c0896805,0x2d00c841da00b995e0,0x22b5917f2f00368c21,0x1ce1fcd850873f8ddb,0xd32387eda14c8fd6c2,0xef6470b1fa299163f6,0x80ec5780ec5f80ecc8,0x67a4ff61765ff60c57,0x3f8fd6457f667e4ff6,0x54c8af682]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 481 349 [0xd07323a103971c0832,0x24d68c02a67f42a7f7,0x92aea1255c893e2b9,0x964f844ea153f7d074,0x53cb085a59c232cc13,0x78a91e320790f21a42,0x9fd19fd1cbcb91e338,0x2e9b44970b9c69be6f,0x974056d9bf37f023d3,0x7cd8479a10b84744b6,0xe5948b6456e5e7922e,0xb601190e0150442121,0xd1ebad5be1212f215b,0xd5b809c575d68df71f,0x6df85013c998642209,0x56e9e9d0e7b6d22a32,0x954befb529111ce878,0xfaa5f79896db5ce409,0xb41039c0b11e161e43,0x2ed11aa101ea6c0157,0x9266cea5f78df41209,0x4d32781249d5bdb14a,0xcb849969e9fdeb58c2,0x8aa99b5640a95091b5,0x611bcdfe486c2675ce,0x9d5899d4b4403a69a,0xc2c3cb11e119683c20,0x6fbc698d6366fd4623,0x9178df37cdf78d37c,0xccd3488d0fabdff83e,0x9994a01bef558d3492,0x690543ffcfb10a9560,0x16200d266924b34ab4,0xff1a6a492ccdc0926c,0x99dbd46623bb8cf9cf,0x92eea14a977a9ff5ce,0xf3849f6849e6456f50,0xce9dfde099e1788669,0xf10cd3e7093e03c266]) (by decide+kernel)
def stopd7_19:=stops 52 [0xb4004647680645c4ef,0x30cf0051919e019463,0xfd91ac8ad6863f8064,0x63b4076647680ecc8,0x7ac8ddecc85d9fbd99,0x47b22e7b3267e6ef66,0x7a3f5915a0191733b6,0x2cfd14c8659fa22d91,0xaa6456b41645eb2383,0x3b40323de76b22e25e,0x30cd0051919a019171,0xb43645eb24ae5e0064,0x3b801131866aa22656,0x4ee00ba489dc01b0d1,0xc3b802e12273005c24,0xdc489c6015d95e01b5,0x122638068a244e3007,0x1a395e00488c31c014,0xf543d4af00287a9de0,0x3c0141ea67801eb10e,0xc5239d6b8fe007a8c3,0x749ae0af00e041ce01,0xa29a5f8070534e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 726 228 [0x6875e503fa353e5552,0x94de6fe792234daf1a,0x1cd8dac037ff780e69,0x329d1a6f37f3c91558,0x69f01e33f54b5eb595,0x127da179024f34f9c6,0x3399849e7814b2a7c6,0xf1a6bb9a4785879622,0xe74688d609994a01be,0x30fbc6fa3502073e20,0x8d49396200d266924b,0x7edddded60092ccd70,0xd33b780cc477719f3b,0x92eea14a977ab7eeb9,0x74f0b0f2c9e6456f00,0x69a611bcdfef048dae,0x4f099d730081d089a4,0x83a3192def31e334f9,0xaf1a689e29652c1d28,0x9e48b9e41d189be473,0x51965efcbc0e9c7ccf,0xefef06bc20f999103a,0xde63c669f51e133674,0x24de7922a77ab00dff,0x2242c6f8035dd4a69f,0x73a29e7e348de6fe79,0xa4406ffef51b5e34d0,0xf3c910bf781cd8fa0e,0x9f14cbca452d1a6f37,0x19fbc69b5e341d0883,0xbda17a8dfa334fa8f,0x3c3c2c3cb79424f80f,0x1e3363c31119ccc24f,0xf009fabc2e15e85ef5,0x2b580b75e816c4b208,0xaac9232c9202c974c,0xd3ec29b367479621d0,0x89dac455ce4580f00c,0xbdf6adefb62020e6c6,0xab02c11b5880a9ce65,0x18d637aeae75a47a9d,0x11396f54bef13025af,0x2271999660a4b0849b,0x9360088b1849b11396,0x7d03dc332291999680,0x334f8c6607a8660b0c,0x1494c8a8a6033f0bca,0xf43feac91641333c0,0x992f673858be642390,0xdb59de211d3ea97005,0xe9e9c9ebf808fe409c,0x807a940e7e025af249,0xf2cb5e75de74f9e488,0x3ab1175e1184f91012,0x103ab116420b209910,0x6ce95008807075a3ef,0xd556d6f112e4441326,0xe0e0ebc68982c71101,0x11a9524aaa4d32e440,0x472099a6816fc0383b,0x5264c4279ff3fc0550,0x5d532fdbe4e907162d,0xecc7]) (by decide+kernel)
def stopd7_20:=stops 52 [0xc770014e0e700534af,0xe021de01c4c3b80385,0x803818678028e0cf00,0xe700e261cc01c2e39,0xa3831c038887380701,0x2be78ef00e0618e00,0x3bc07e3c7380692578,0x97001420f24e004b9e,0x7002820f21e026083c,0x5c90f25c0052e3c9,0x3b402bd2bc009b3c77,0x4995ea89495e009488,0x25230cf0010949da02,0xc034b18678092a5780,0xb43bcaf8c27c04972b,0x220bd0057c619e00af,0x8037a30cf37a309f93,0x8e2bc07e1c73a0fc5b,0x53f1ae03f1639cdf,0x39c07e5c7380fc30d7,0xca0e701f821ce03f34,0x3f0c31c014fc6380f,0x1a694e4ad015e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 654 473 [0x79a67fa8aebab9c413,0xcc3ae76f6e1aa6d5ba,0x22262c9dd1060176f7,0x11eb948bae485d1279,0x6dc583b4cba5d41523,0xaed561d0ca9daf00ea,0x6b2aaf7f623a813884,0x9f6f6109326adacaab,0xe4ed9a3baff4cfde61,0x82f00ce027619ca4e4,0xedf07a6454ae812bf9,0x10aa99856fdbfce5b7,0xf002ec540572727b15,0x86c300d81e109c857a,0x457de43c474fa447f2,0x274ed13ebec993364c,0xd2a003d58d9be7922a,0xd047a2276b005ef249,0xcfdfa47a85a5da2e9e,0x9ec11d3e711c0f704f,0xe815d57b015fd5e2b8,0x474fa99393dbfc9173,0x9326e2bcd0b4f28780,0x244132109e89b046cd,0x99852544d823646d,0x7cbddb6b85b30913bb,0x3ec3d5d93d3d3f8d67,0xd0762ec0f458b276ee,0x4d54d8fe3fe7ce9d23,0x5dfec993f7d34dae73,0x7d6b2aaa4591e01d31,0x2ed040212520bc413a,0x981ce44a73d0499689,0x15a1dd757388264cd,0x9ea05073a8e89ea5d,0xf025dce209cb2fbe91,0x3056e5960e7b752b88,0xfaa5511e04bb9c813f,0xfe45da616233873603,0xf001e066b941de71f8,0xa5853029c0278864c7,0xa59480560110ef052c,0x21098c10986321e580,0x4fbcd90c8ca04ede23,0xcd2fd1a4c413af206,0x2e0c98cf9b34bf466b,0x4c03b31088672a59cb,0xc99a49e044132339a8,0x823644c9eba93a7184,0x19409933b2480274cd,0xbaea6d38c27cd910de,0x46d3245cf988cd6a69,0x944f19a3c67cd90a4d,0x4033cd9e60784ccbc2,0xe9668da3096990f2a0,0x278c739e1366cf836d,0]) (by decide+kernel)
def stopd7_21:=stops 52 [0x58ef12e38af24a80bf,0x970c738972c578012e,0x9c4b8c27ca09727c00,0xc9b3bcdf842bc02592,0x434ef0025da1de004b,0x97507789708578012e,0x4bc9d39c4ba82bc00,0x12e30cf00504b99e0,0x86f00942578093e578,0x61bc00c08c33801811,0x186b8022a30ce00454,0x4613e00a18c31c0143,0xe01a893e585a793e58,0x802c230cf00585a799,0x145f8ade456806a247,0x4af9463fa5b485fa5b,0x16276c2002c4ee0129,0x8311700b02244d4004,0x310700b022449402c4,0x43f51eca727c02c48,0x5826cfd00b391fb096,0x7c222d2f5604186e80,0x8ed84016044b401312,0x59c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 538 478 [0xe7004edf4cdbd9668d,0xb465ea34984748353a,0x97186c06a5ea3e6cd1,0x793c64c6623a639426,0x9b367c1bc173a76c0,0xd70c9f79f34ca63a4f,0x2745f91064bfddef24,0x367666cca1d92ff713,0x99a6d3b465ee35ee,0xf25ee3318e906a75ce,0xaf71a4c69bcd9a368b,0x69725d34d49926af71,0x728f464c6623a63942,0xa85cd2ef3ee68bc769,0x932742b56e02715339,0xce89aaaa4a89b846cd,0x1012b05653965111e4,0x44e795424abf08057c,0x15e9c9012b1cd94e59,0x65940e655394abf390,0xaf4e48c954e48940e,0x94d4572c1ca55d79c8,0x752a9e72a53015f1ca,0x4569e449480958e74a,0x9115a79515a91fcce4,0xbb39015f3e72a47f33,0xe591e161e43caa72a2,0x4ce7b3922f7ad77bd2,0x7401602a27a9e7dae,0x5a8a95439e954ba956,0xfdef7dafebf4934fa2,0xefa90fbed7f5f98d44,0xbddf77c8ab986cd3b,0xdce5ae35ae3084035,0xc64364020e9975d219,0xfe5c900c8bb10a5949,0xaaafb64cbe7352c7f8,0x6601bef1b56b7ca4c9,0xc99b310992a54e9332,0xdbe95dbd24213e1894,0x6a3a63780b26575db7,0x92951d8781283b778a,0x9192a14e83c8b92e4b,0x94276594ff8fd6b7ae,0xfbd0bdd1a4125d22b5,0x2669266ce87f]) (by decide+kernel)
def stopd7_22:=stops 52 [0xbc02c13676c20080ef,0xed00b09b844b404a92,0xde01604188680088b4,0x6780402dccf0037501,0xcab1f8013123c02018,0x5e57cad1fc01391077,0xfcb11ec00422e76809,0xded4d417d2d47f9663,0x22941be282283f65b8,0x840c45c00a08213524,0x43449c00a5c2127002,0xc41c00a0821250028,0x4106ec28c20fd00284,0x8c2061ba02e083f0a0,0x3e1001727780d420e3,0x7c200b8425c005c8c3,0xc20010425a00a2e108,0xd01c841db080461096,0xe026086897001de20e,0x4009b1076802821a21,0x804010424a004e883b,0x820621a00a041086,0x1a02e083b005c10768,0x35540a4f008c2062]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 611 371 [0xd9499d5820d0c5d743,0x68da2544669275d309,0xda2339f0266454cdd7,0x55a26aaa4ddf7db5ab,0xb41d0782203a62ba0a,0x80e917bed3a741e48a,0x3e6ad5a7983c317695,0xca4ceac106862eba1f,0x42b75d5727558624ae,0x586a6ba9407792a8fe,0xde4aa3f90add77d2f5,0xc80a66125586aea501,0xab07922ac8a057cf34,0xe4a9d3e79078a290f4,0xf21e95a65003c8b92,0xcd9c954b4e88123c67,0x569269744b58c98ad8,0x723c670f21c0e700c9,0xebdc46536f429e1fc8,0xd827a14e9b7994f013,0xe6ab60539113e4fa69,0xe522e792711e338790,0x60f9e659794c7f0869,0x1fcf2ed5c0f2c4c2cc,0x981e6883b30c0bd46b,0x3cf16442fc4645e2f4,0x998ffcd33cf2432010,0xcf99734c83cf1e7910,0x3025483f394993b5bd,0xc26a198740641e9d4f,0xa6873483a14e44b219,0x4964318c93e4f80ac8,0xc8f3e7c3293403704d,0x1335bb2d5820f44417,0x5d4cba33e953d382fb,0x637dea76ddbf6c0f4c,0x60f54436f73a726aba,0xa23ef1aaab413b2932,0x2675ce88074d350207,0xe5880ea4d4aa997115,0xe98f307ae35ce5e5c1,0xc6527a43e3260ebc41,0x2ff12076232f660f5,0x2a74d3402497eaaa41,0x6125c99d73a2269669,0x4681ededc1e6888e88,0xa4dcf9906309dbe0f6,0x83d9176057efa97695,0x241cc76b980c90e80c,0x880ed1241e95f3e7ef,0xdfb7dd4dbc06a741e7,0x7e5f9307aa24d0648a,0xdb113c35bf4f5288c9,0xe5f97e4c1ea893a303,0xdf1329ea5e1907ba34,0xf80ac4a74f4e63b283,0x6a14b4cf321907be36,0x919e4f0aca]) (by decide+kernel)
def stopd7_23:=stops 52 [0x5780144fcef007acaf,0xc27e770097257aa27e,0x752e97c009fc43bc04,0x9be83917a6c52e97e3,0xbcbe40afcbb1ba805b,0xe6bcbf3626bcbf6ae6,0x8a402dcdf4026cbd47,0x2870c43cd8a016e6f,0xf1be97cbf1beb04bf0,0x57aa1c404cf1be8849,0x2c52bc0721c7680586,0x384d9da00468e3ac0,0x780976578048230cf0,0x4e21caf97a3fa4f0c5,0x241f6a84395f2fc7f1,0x821ced12621cbf10e7,0x7cc11fc04010e77800,0xa93bed049876809865,0x28d2d0130549ce0260,0x21da0024c53b405a08,0x1527280082a4edb500,0x200a939c04c72bc004,0x15230c7002a4619e0,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 573 496 [0x80ae9b082c4569d415,0x5a44b9b73bd16ae213,0xafa223cbcb99ce05bd,0xfa403a5da375ed0cb8,0x4f866ead6bbd366dde,0x3b393ba59b00bfab00,0xebd3fda4d9fed01724,0xeebbb7db3ecd36f109,0x640d25b67bb58934ed,0x3b376493ea335631ad,0x2dc97695493a5dab0,0x1cad74b67272715990,0xe9b36eba6438bf51d,0xdf6f6603a69b4ea458,0xd3aefbbe4247fa769e,0xb698b9228ff1fcaa3f,0xa6333a3faebbafdd3b,0xb75daa7b7d5397e5fb,0x63e375d6726781ef57,0x98fe44eba847fa7a7a,0x980e811fd3e97a483a,0x9ebc04ba45fbc84ba6,0x27e109ea5f4fb9700,0xf78ce7e348d9fed22d,0x16e7016a76ada3d896,0x9fd896f10cfd7a99fa,0xd409fbc9275ed1902d,0x9e7efbe619af489df1,0x5bf4bbefba335e917a,0x198b51a8db7b700df5,0x311e9b7819f0180e64,0x8fd0c103c019047d06,0x53d381e00c823e8320,0xed910b6ed85508ed2f,0x8df7abdb69261f5ad6,0xdbef259e1081edb31a,0x3086886679bd4db36d,0x875d5ce4099a823cc,0x1d109fef1a681ea88f,0xaab6b3aea49baed130,0xc6b744d36c8276c026,0x7d34bf2ff9d183a39c,0xfbd4cfa7443084d2ea,0x693004c0300ed79827,0x80569f3c2643a619c2,0xb7dea19409fbc62b4f,0x6fdb61fc3f80cff7ad,0x7ef33d9e6335e019f5,0x33003d4a232803f90e,0xec01c057873f69cfc2,1]) (by decide+kernel)
def stopd7_24:=stops 52 [0xc459c2c7b8a11658f7,0xc91fc52512fd15962f,0xc00a1ee778a71ee57c,0xf72be658fe007ba43b,0x7b9de0020f73b550,0xac073801ef10ef01,0xed018261de0302439c,0x4c39c060186780c010,0xc100e7018021ca030,0xfa0300c31c06088738,0x43c00a08592d1410b1,0x3c00448592d0028b0c,0x76c05c58ef0090b0c4,0x2d003fc2164b66462c,0x33951832b800414659,0x4095e008d95e00c18c,0x8400409dc01ac95ea8,0x11b102770010330ee,0xc0040b593b950812b8,0x7aac8404cf00204619,0xe00d18c33c02c73467,0x90ed01cb21da016495,0x99e578a799a5780137,0x52e0c938a7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 558 498 [0xadede96f8c3e22091e,0xd4169b62c5805fed73,0x73816ea13c5988f02d,0xed8696f8dce0844b66,0x25edcc47816f213c36,0x829b6673a6df5d5ce2,0x66307c04b5edb493f7,0xe637b6ed86ddb0fa9b,0x9abde8df318300defe,0xf43119f7abdd26fd7b,0xbe6fd192ca4641addb,0x4cac6188cb291b2919,0x4c9aaaa6c188cfb98d,0xecc7689dbf6dfb56b6,0x7e429a5d42575d1766,0xc1d93b6523965f7aca,0xdd4b5e4f32965e5948,0x43ca53f7f731add5aa,0x866908f02d6fdb6013,0xdb7efbd64a9f512866,0x32965234f92ca4756f,0xddbf7deaf7af53171d,0xc067dfdebdf886264e,0xe53025d2981ea37bd6,0x8ed5db9ca793281ea7,0x27729178ddbb9e48bc,0x73aed588753ea6c622,0x963c295d74307768bb,0x92ac4f095abf0a8f1,0x5a0325d00c93621a55,0xb06439e432b884f4ad,0x7401602a47b4f4e873,0x7ed1301d0154ba9560,0x7f8ff4f381610580a8,0x10d83a00ba568da55c,0x7109e95ab406a740b7,0x1bf434f9e32673b865,0x23f4ba9560740174ad,0xefaea59715b8ae02bd,0x41dfb4f4463b2caebb,0xf9d7787b4d3fbef986,0x202b75df4abd135fbe,0xc577fb555235f3c917,0xaf533eaaa916478074,0x468bb366c8a8df8827,0xf79c07f1a4692f6917,0x3e4318ea7d21d22493,0xce05ba84f081e00c82,0x122fdf4d12d99]) (by decide+kernel)
def stopd7_25:=stops 52 [0x2820649c00a0cd127,0x50650938a0830df0,0x38014294e714a061be,0x8014b9a25c00506188,0xe0050ef3bc00a1a277,0x400a13a778014e1a24,0xa086152700282284b,0x14334ef002820c43c0,0x29421e00560509380,0x61be0052818879210,0x7246897245030df089,0x1de90ef0034521de01,0x112284b4009d487780,0x120c43c02008912700,0x2450938019a90ef001,0x18879210091421e030,0x7593e554e093e01228,0xea8d497ca9ad97c554,0xcf54554e099eaa6895,0xa56aa6ba57aa382404,0xaa9aa57aa9a656aa6b,0xbd52cb1d677aa9ae57,0x99ea9af95ea875b5f3,0x7aa1d6404cf5455475,0x6b6572a9b657aa9b25,42]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 461 507 [0x178bc331ab1e400b22,0x6d31b9e48a5178bdce,0x5cf2cb3efeecca8dfb,0x303b0840f731936ca4,0xedfdbf008302df9ada,0xfc884e4890e508fe0e,0xc68b759ce350fb7091,0xe542eb9243ecbfbb39,0x6e2def573b5d45e3f1,0xfe42f3185e2f176ea7,0x97a8dcef4afbe48b98,0xf25e643a37ebdcd4ee,0x7a9df2cb34fc91781d,0x522f5393be5c94bc91,0x31b131bad6b458be4a,0xc76bada626375ad6b1,0x294066832edcc4c6c4,0xfdf6ddb09cf651fcb9,0x69766f9becf46cf476,0x3be4a522f32c87efee,0xb5ecbbe4a522f53d38,0x4bd4b3111d3e33b72c,0xc0b31d03c669df7d2f,0xdd770f1953d4949e32,0xb08f025dceb4497f59,0x6e9e9ebdb76cd02dcb,0xd3d3b1cfe4b3a77c67,0x9a7ce127da125d90ad,0x6f798f19a7c8785e21,0x73ad325fdea3c66c78,0xc6fbc99722a74f8097,0x9c8bd3199111cf217b,0x7efbddfedd7499b303,0xebab9c44bfaefbedbb,0x7a9b7a765e5cce74db,0x543acf8cd3befa5e95,0xb5e21de7922e53e97a,0x53d381e00c823e4353,0xb99ce9b7d75738897f,0x2c785ef1a27b6edcbc,0x1151e3]) (by decide+kernel)
def stopd7_26:=stops 52 [0x4cf546a4ae546a4af,0xc33c00438676aa3f24,0xf4e7005f4619e00e18,0x3d39c0049ba77805c4,0xa30c700509e98e0021,0x52fc92b6117a6f8027,0xcdf27c92b6127cdf92,0x2f4619e00a0bd33c92,0x93087380126b8e700,0x24e21c60049c639c0,0x931863802824cc70,0x11e02e483b804e12bc,0x10e29da027291f38c0,0x9ce578038a30cf00,0xa24f8d1885fc21a25f,0x71752f8a1415c67941,0x2e3ae12e0c771751f9,0xd8570be019971d6035,0x20c7680edc8fde518b,0x400529de0390639407,0x8e3283bc9f1df10bf8,0x1f24d9411a4d8011a1,0x35343ae606687714]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 688 511 [0x5399cf43244473c86,0xd0d0f3c643139dc37a,0x7df30c83bf69e89477,0x68d487de493a740a7f,0xd4ac73281c88ed5a97,0x52caeba9e4bccb35c,0x64fa40b4c7f4fac2f0,0x10cf3184f58267b3cc,0x4cf719af59ecff4bdf,0x279064cf19a7c77ebd,0xb7a9ec0a48fe223f84,0x3269b6f97cbedf4f6f,0x3a66dee32863edec95,0x3e79b781cb84f88cd7,0xe2394f3f30cd798f4f,0x1abd965f793ca7d673,0xf4bd03d5cfbed9cdb3,0xbde65922a64c17a7d2,0x60fd35726301ea179,0xffea37bea59f1a97f9,0x4c6f69c04be0701ea5,0x84d44653e4ea623c0e,0x12ff512f4fa8f31e27,0x94f80f39f69cfaadfa,0x37bee8cd7a45e91e63,0xa18c0081efaa54bbea,0xd4aaeafcfcec320ee9,0xf0abd31a9a18c437be,0x25eefbbe41512f4f90,0x4f30c89e33e7ce7de2,0x31a6806f7924e3f8fc,0xda67dee6429402a740,0xfd52fbd43281396575,0xb628aeab69b5b319f8,0x72cbcf244403cbcbdb,0x1e8fe748faa6423c0a,0x2dd7a03301dc19914d,0x663bef08ef3c910160,0xc847d5a85915bf6d6b,0x11c0e50a64edcf2442,0xc2077e02dea1d0d3e3,0x2459d744169b604458,0x8efcf2227f23912d87,0xf7d5823b590276b111,0xf4ab8ff1ff4ee9b7a6,0xf24de7922a77a26037,0x37de34db1a6d7a4a69,0x41b67344a132664cc0,0x773c26cd9d86a4ac66,0x656336d6a56d6f79c4,0x63129f8d14d145773a,0x9393f3c91573666366,0xa6563a6663ae6a32b1,0x1913c63a4f2ccd9d96,0xf1df63cc7f1e33a339,0xbf22af03b2ab492fa,0x2109edb6d4e32c0533,0xfe7fc417649016a669,3]) (by decide+kernel)
def stopd7_27:=stops 52 [0xa5f09b8c5e80ccd0eb,0xe598775c985f4c13,0x9818620e0052cc3bc,0x87b9413a4f89d885f8,0x9be31c20a33f400e10,0x3a47d083a4bd281051,0xa53b5038fe110397e,0xcc10eb01a821d6002,0x8bc5f6c63fc029e5f8,0x41d6506693e336217e,0x9186f00cca0eb01a9,0xc02e3653fa05c2fc02,0xf0040b70ee0046ee1f,0xaf2fa05c2f8cc80b86,0xf188697a02e0c37ae0,0xc7b284349f0050869b,0x2ae4fb6917db38be5d,0x294619e02206188394,0x8066186580d430cb00,0xf0010689db0800d13b,0x3c00d188778080344e,0x344619e00a0d13]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 705 402 [0x5ab1e9e4427a2a7196,0x233e4729b57356e79b,0x5f914d074892efcf2,0x21dd2e81ce03a1fbe9,0x1d318475328d328cc6,0x546c0753ed1b00bf6,0x4f876d6f7d0aaa80e9,0xef7d2fe5fc207a0101,0x49632727e7922229da,0xf18db42fa4963f41e4,0x1c65e6630420fc441,0xdea0816e69d0812241,0x97de21d080e263104f,0x182058fb6edfa1f788,0xdbf6d98deb92840d13,0x5af292a4c04b5eab7e,0x7dd19af4885f78c642,0x68d487de49349bd46f,0x4a41902643a0fdc507,0xbd826eba033d2ed1b0,0xe902f34d0868db2548,0x72214c61536c5b6280,0xc3ca66af507ff19878,0xc5b76dc84b5e529a59,0x2cbcf244453ab7efb6,0xd5e989cf6edd53411f,0x948b9f3125a3104d5,0x92d7b904e8ff886a34,0x1befef6b54bcf3cf98,0xbcd3289ee7ac67ac60,0xd2214809582e29ca23,0x2333a2bb97e5ff3cba,0x846efbebaefbe87d3c,0x5bdf689d3acecd8c7,0x344ed622ae722ccf4e,0x2defb56f7db1010736,0x53221152f7da754e73,0x988efbebaefbeb80e4,0x2bb8a02b840f121d12,0x931328d065d3c2333a,0x79c04ca3a301ea5d81,0x954e750defb4cb3b3a,0xbefaebbefaa03994e5,0x3a758326c637d4ca23,0x9931fcf9a5d219a49a,0x8223e917a9679f391,0x6f59913331c104c4c6,0x700ca7c97188f008c,0xdf43c2f1913cf394f9,0x2cd23e0674c7a7c281,0xfc017a8b9cb2a4b075,0x8c752f3c91100f291c,0x5039cb2a5318e59529,0xba14a98c698c60fe46,0x75d3fe7fdd77981e14,0xeb996bce65af399602,0xecb072eba7ac67ac7c,0xda5d0154db22c623d2,0x76b3ad6ed31ad61d22,0x965e7922b6257fb5bb,0x11e9e6223ebfa88f22,0x12d915b979e48b9f38,0x39f34db57]) (by decide+kernel)
def stopd7_28:=stops 52 [0x77802ea57005c5d4ee,0x283bc04e92bc22e15e,0xb3caf8402e1dd017,0x33c076e47780e518ed,0xdc8ed01c8619e00a72,0xa723340722e67680e,0x804c230cd01c8619a0,0xde77ad10047809d647,0x7799e0077c43bc0401,0x1f275801de30cf0050,0x469d601c08d39c008d,0x11a658070234e300e0,0x21d6724008d32ce380,0x18658028234cb00234,0x7c9c601c0f93ac008d,0xf2659c7003e4cb00e0,0xc996007c843ace4801,0x7067801f230cb00507,0x1c18e72403833ce380,0xb68771c900e0c738e0,0xb44d9df002343bc009,0x9e267cef0026ccf013,0xe31da00209b3b4009b,0xb1867802826ccf0026,0x2609d3b8009]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 746 489 [0xdc0ef3c9100a816ebd,0x7898fef3c915bf5556,0x3af3ae86af3c917294,0xe080a3e495784c7913,0x249a7d02d98c078067,0xcfdeb59847843aeae7,0xb44c355522039c054c,0xb1bdf58a8c05420a8f,0x4c4552ae3fc7fa79c8,0xab9d691ea7689cff74,0x6f789803fd3eb58deb,0xde082a2aaa037ff7ad,0x5107fa4d277cf2442f,0xcd2234df78d352ada9,0xcd3e719a7c078cc92c,0x3e69f1849f685e4093,0x746a04aa0d1d11aa17,0x72e133492599bef49f,0x348d3502277ef1a46d,0xd3ea3c664ceb9d1553,0x5093e03c2f785ef68c,0xcd3e2bfabc2e15e85e,0x34f8c6607946695766,0x9f48407a029becbca3,0xac45681e4933ecfe84,0x818c4afe6d8db59c6d,0x4f5ff9e48b9f79818d,0x734a3c3affef10c0c6,0x9d779d3e7922401fcc,0x54f302bcf9fbdce9d7,0x154a3b0ad790e6c241,0xa4a0553eb11ebc00b4,0xbfb857d433ab18464b,0x18ae9f10b176f62a22,0x17a42e3c540f00afef,0x18d818e8f19f1503c0,0x20139bec427ef10cd8,0x66c67e335ea31327c3,0x7c5e100afef0bde03c,0x399c992e9e6057ca12,0x598ad08fc2be431e82,0x273878afbc62381e80,0x4bcc558f31e0780e7d,0x17a04fde225eefbbf2,0xfbd56af245e907b588,0xf79cfbda4bd3ea3cc7,0x5d2502be5394f80f39,0xa59c0afbd21558c232,0xb857c833409cc6664b,0x78c57af008f62a22bf,0x398ad08fc2a078057f,0xdfbb23df78c2703d02,0x57d5757e7e7a740f79,0x99ecc6f7db5ab9c993,0x3139ec2264e52234d2,0x4bdf53cd3ce45ed153,0xcd9fb4cc4f5066673a,0xc1d23d4ba02a69befa,0x3befa2048752dfeddb,0x4f52cd6f8f9f9e8666,0x2948e7efa967e80cc,0xfdf48bda213d4084f5,0x1d039c076a7bf7de7c,1]) (by decide+kernel)
def stopd7_29:=stops 52 [0xba64650768c70930ed,0xef004dc619dc02e4c3,0xc00c314677801fe30c,0x284dc221e0101373b,0x1b589d3b801eb08778,0x46274ef003fc4e9de0,0x4e9de00a0413a87801,0x13a678013b10ef0100,0x11425a0020cd3b4014,0x9da0020a35096801fe,0x87801fedb4eb001086,0x70010e59da007f8418,0xc00a36de75809e610e,0x7001051a5a00708439,0x8c621e00a04146878c,0x843ac0371087580082,0x3a4ed0010a79da01b9,0x3c00876801d2568008,0xe010395e0022073bc6,0x8f00d8caf0100a79d,0x4c67380c098cef45e0,0x669de00e68cd3bc060,0xa77a6500334cf0082c,0x699e0066c43bc04019,0x167380c0734e700506,0x3018e48406033c0604,0x2420]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 639 523 [0x7df69d4dbf7db76ebd,0xf44b03b76bc4c987e7,0x19d4abefb4efbea5da,0x9320bf91d6ae36ae33,0x9990b51da264497434,0xb75dd7ed9e4bf75d0c,0x5d22727a5499308767,0x4aba7dbaefbef757b7,0x9501d1764c984d56d6,0xffd17b9c2f17b8476,0x74e987e87f69ad31ad,0xc6220faefbedbb6d2c,0xc91115fed77ae161b4,0xda69634fa434b193f3,0xbdb69269a68bdd7ff7,0x1eddef26d5edbb744e,0xfbc926add7432feed3,0x1a23b5688ed1a109a6,0x6f7924f9e7ccc74335,0x1dc1940990eb9d4680,0x17baeea2181d8bcd1,0xfef5fb164ec59bba74,0x9e79a64817fbfb8bbb,0x4ee3f4ed0bcc4ec365,0xe87293b235d0e5768c,0xdc19409d3a4ecb9b34,0x7d3b46d92a45e81311,0xa27ef57b6d24c07401,0x7de087c184207b6cc6,0xebbeb7edbf7de4ba9f,0x6ddbf52ef98749d98c,0xb6637aa2b08433183f,0x4992af5dd7aadfb6fd,0xb4dbf788569952ad3e,0xbdf206a76bceba9313,0xc6977d46f7dd19af48,0xf536fdb76fbcdcc6dc,0xef5bf19264c8bd2766,0x6d9640a75e0fe1fe8d,0xa5581e415a08ff6dfb,0x8ac095947a3c34f92c,0x1322087d4d8bdf6d9,0x9ca76cc6493af6d6b6,0xb6fdb76dc2c5dbb627,0x5ecd9904edfa9b6635,0x73dbb744d047cb2cbe,0xeb7ea6d98d6fbc69a4,0x4888aff56fdb7edbb6,0x9eddbaafe823e5979e,0xe10d6cc6f6ddb4d323,0x194f93effdef7fefd3,0xa7c236d1d5bf6dfbe2,0x4c4f00d6c6cb2436d1,0x6fd9cf6dc472cbef59,0x88c4952694b2f2dc46,0x3e32503ca794fde31b,0x14940f014d]) (by decide+kernel)
def stopd7_30:=stops 20 [0xb8040b8778041230ce,0xce0046ee1dc02e3653,0xf3b8040b8771990170,0x434ed0170619c02e0a,0xd33c04f521a73808c,0x5dcab00434619e00a1,0x806ce478036630cf00,0x33c0142ae67b690047,0x8ed0072c619e00ab8c,0x764061]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 339 538 [0xd95424ab13c256af42,0x7d6fe5f97fcf2eb48a,0xfdf486e6310cdcc667,0x96e63015a3255cbf2f,0xeaee816e2195d9b18c,0xb4ad59832df625386a,0xe402a0ed4555d34f2c,0x2c80ae22ab3d98a88a,0x70c857ab255ddf7d75,0x41975bc8ccefa1fa95,0x1d180f447506486f23,0x6995757039cdfb4b79,0x8af5e98d4de4621bdf,0x56b7d98adc57015d7,0x983fcb2baefbeba964,0xa904c0758353731fbe,0xcc66a7501b08ebdf89,0x3611b18fe6d8476dad,0x6c72c91ca79baee8cd,0xbaea792f32ca79965e,0xccc7066307e917bcf9,0xf25c623c0231bd6644,0x85e2080f00cead4b29,0x278cf9f39ae60329f5,0x4f90f0a3fc7f13cc32,0xfde225eefbbe41512f,0x9cf88e53cfcc335e63,0x84cc82e7cfde4f29f5,0x1006f3e6ebb4cfbdcc,0x2ccd2080b2046a484b,0x249]) (by decide+kernel)
def stop_d_7:=((((stopd7_0 ++ (stopd7_1 ++ stopd7_2)) ++ ((stopd7_3 ++ stopd7_4) ++ (stopd7_5 ++ stopd7_6))) ++ (((stopd7_7 ++ stopd7_8) ++ (stopd7_9 ++ stopd7_10)) ++ ((stopd7_11 ++ stopd7_12) ++ (stopd7_13 ++ stopd7_14)))) ++ ((((stopd7_15 ++ stopd7_16) ++ (stopd7_17 ++ stopd7_18)) ++ ((stopd7_19 ++ stopd7_20) ++ (stopd7_21 ++ stopd7_22))) ++ (((stopd7_23 ++ stopd7_24) ++ (stopd7_25 ++ stopd7_26)) ++ ((stopd7_27 ++ stopd7_28) ++ (stopd7_29 ++ stopd7_30)))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_0 (LevelN_append stopl7_1 stopl7_2)) (LevelN_append (LevelN_append stopl7_3 stopl7_4) (LevelN_append stopl7_5 stopl7_6))) (LevelN_append (LevelN_append (LevelN_append stopl7_7 stopl7_8) (LevelN_append stopl7_9 stopl7_10)) (LevelN_append (LevelN_append stopl7_11 stopl7_12) (LevelN_append stopl7_13 stopl7_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_15 stopl7_16) (LevelN_append stopl7_17 stopl7_18)) (LevelN_append (LevelN_append stopl7_19 stopl7_20) (LevelN_append stopl7_21 stopl7_22))) (LevelN_append (LevelN_append (LevelN_append stopl7_23 stopl7_24) (LevelN_append stopl7_25 stopl7_26)) (LevelN_append (LevelN_append stopl7_27 stopl7_28) (LevelN_append stopl7_29 stopl7_30)))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:1580=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 179 179 1580 0xffffffffff 0x10000000000 (ofL [0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=1580) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 52 [0xbde8bf4d78bf2578bf,0xbc08febd509f31789f,0xb781083f5b5e047f10,0x87ddef808fbbc3811f,0x12e32fc82822fef023,0x23fc11332fe7b822fc,0x418ef017811de02f0,0x2c5fde1c5fdee85dde,0x6c117f3e47f2663fde,0x97e484497e66c117e7,0x504493e604493e9844,0x8211270fb0422441fb,0xe0010893bc0021127f,0xe8bf4c48bf0422431d,0x8fe25509f30489f25,0x89023f8812047f1234,0xe920420f5240841fad,0x21fe289023fc90e047,0x2408ff0438cbf2409,0xde009023fc902907fd,0x120418ef004811]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 1801 179 [0x480350a0124c914877,0x414bb73190c820c941,0x4681ca4a5d3b87446e,0xae3b86ee6910a2106,0x7d1a190cf249a1d1b2,0x3e8d777767bbb3dc96,0x33908fe777749be67b,0xa2588e6eeee69a1d,0x4d73926cb162dcea16,0x502d023b8d0dd2e5a,0x8d777767bbba188cf3,0x2a1e11a181cc367b3e,0x41d11b278400a44078,0xa479e32cfcf3c66078,0x28064f240a6330e999,0x43344f819224bb8aee,0xa844f2b51809601924,0x82660a4425322319e1,0x114ea588cf49594214,0x8077b00e8194214549,0xd4290cc888e745cec,0x24d888ce601259e920,0xa15c27cbba375d98ef,0x862c8e619161742d0b,0x125cd0cce75fbbc377,0x8067a6dc0e45b7b722,0x6812e9249850084668,0xf4542984ef60928e44,0xae50971688d368d0f0,0x44232014bbb7c769b7,0xe44198c93bab74918d,0x2ee9fbba7f5c90404b,0xa5f97c892630846489,0x7fd805efa161927601,0x24e67f972e880e5255,0xa488fb231de032033d,0x3f3fe7f10846688467,0x923a389e904058824b,0x9986d124c9f4421194,0x20b97efb4689cea126,0xb3f43220d32d2e5d7a,0x691f6813e5e7e74f34,0xc3bae74ecd37dea35c,0xb7781cd36209eeeeb9,0xcbb575dab6d1be910b,0x4ec525492c93b8aee2,0xf7d7787df4252c534c,0xaa1ab44072a2a4ccd2,0xaa480352a0108c8041,0x217be8601064321918,0x6101c986d1a834999a,0x5d78cd1006ab004232,0x6d00b67cf3c66887d2,0x5d8c86ef77806205a,0x2798c67300c03bd260,0xc413d466ac018d35c,0xe8abc6319cc0310cf4,0xc1e1e9f60e48b4d924,0x64390474b8c27cb2a7,0xf1da79e0a9f11e38ce,0x1f2ee9e4097dc6703c,0xd3f0edd754a7f44472,0x394fd3f031e9e5df77,0xf3ccbf2fcba4fe5cb2,0xbe89ca6581c808f52f,0xdd4d0d2cf02d5ccb2f,0xd3be937defa20bf7a8,0x2c4f65a59e22387cf9,0x7e892c3011d0353697,0x75ca82a4c423fbe8b1,0x669b9ba79108deb947,0x3392059399ff3ff927,0x1dc377b79e45143b7,0xa17bfc5abb1640a20b,0xb229a45f9dddc437de,0x8669a20b0c41641aa0,0x39705539239bbbb9a6,0x2d1c802b9c9b5cabb6,0x5d31f679c802f3cd8,0xb25ea0b079e23b12f7,0x2a4c033ab24d13910d,0x18f03911dea0381c88,0xd5bd0ac72cf67d7228,0x69b700c0726d4bc3c3,0x977ddfb717684bcb47,0xba51eade5a6dc0c7a7,0x1fbecb0fbe842635bd,0xfe5dc57716d545dd2a,0x72c53458b165abcfb2,0xdf40e54548333a3a38,0xa86ad729540e48570f,0x6b956b9a540c781c86,0xe71e69a181caa1f295,0xe458ce54b086e79a0d,0xab259e063cce4d3699,0x2f3e279677039b5ab9,0x1d1aeeee686eeee2d2,0xe937deb720d777749a,0xa00a25a0e75bffceee,0x34dcdcd363e6f3c911,0xb3b88ce6e6e937cee9,0xb700d0c51437777b78,0x80a188286a0a0730cd,0x202c7f01432050f076,0xf244272033802862d1,0x66947d26805c91a45c,0xe69a1db86ee69a2338,0xc4c7d79e0b4ca9e78c,0x371eccd66cf1f8f66c,0x76e1bb9a6866dbc7c0,0x8b449169de8d429a68,0x91cf86a33eed2ee2bb,0xdc030681a5db98c862,0xee1bbd8c61450cc60d,0xca7b67674984b74900,0x2e9dc301dc8e7c3125,0xeef6b26dc0168ceeef,0xd894e8a85495b88ef6,0x1e2916039f49a00a57,0x77b5831453189dddeb,0x8ac4bd1ba14d3cf996,0xedf6f00dc014884074,0xe20a4eeadcc61452be,0x256f6eef0edc4266e6,0x9eecf21ece619a05bf,0x7620a5bd996f370059,0xb77777b7809a3b005a,0xd22cbf628bcfa6de73,0x28b2ec4b15f6273aaf,0xf4686258d9bb005376,0x450c5bcf62cce7cff3,0x7e9f99cc335dcd3431,0xaed264fd9f3c9173ca,0x467777165d27e19572,0x4ec6cc8924ec69fa7f,0x726e6e920cab97798c,0x8426343c3914b97442,0xe21096fcb2fbe9055c,0x8fddba7f605bb2f656,0x8eeadd24635108c804,0xc9dc88571a69106232,0x442ca58a6911a937ac,0x70cd1457715dddc516,0x934d77b7edf7777b7b,0x9a2eeb9264e5fb8fe7,0x5771527bb751eeddc6,0x7a761c7f4bfb39eddc,0xb5635557668499377b,0x8af24402aceee01bef,0x5cefba570edc3b7490,0x37a5536e6325531ee9,0x74402b6ec0970d2637,0x9a9b7e4add9dd5bea8,0xbdbb06ab874af2cb4a,0xbe7cc0a710de488cb5,0x64db98c9b1af75ccff,0x76033ab24d22c6e6f5,0x116f8b2b7b78]) (by decide+kernel)
def stopd8_1:=stops 52 [0x468be042ecbf9408bf,0x548bf25d0bf2538be2,0x20b72420bf2440cb72,0x58bf2438bf25e0bf24,0xacbf2490bf1448bf24,0xf248c4bf20a48bf245,0x48bf243ecbf2438cb,0x48bf2434cbf2520bfa,0x18af2418bf0048af00,0x87f9448bf247c4bf24,0xf32fc5d8fe485d97f2,0xcb947f243fb751ec91,0x4c97e284c97e684c97,0x7e266417f404c97e90,0x84c95e004c95e004c9,0x15e3f4117e674117e1,0x989d97f3ec115e3f41,0xf56c089d9fde89d97e,0x7022767e8227620]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 1968 269 [0xaeeee6bb9aee6bb816,0xe67fdd730ebdf51aaa,0xda540f5dfd01dcd7ba,0x969a661b4ee8d02d2f,0x8d039cb4ee937d2f7d,0xb97efa9b7bdf4dfdf6,0x29a6df9e48bda34cb4,0x69b5e12ddcfb36b7b5,0x6c67dd733deeb9a9f6,0x35bdb81cead56e4fda,0xddc350c2d9e183f3c,0x35ace79e786a64477,0x4e526a87319ed6e1d9,0x164321cc02a351a619,0xcf3fcfa0444399ccc6,0x3cc02a3443284a0389,0xc87a338299cc885009,0x9cc9dddedccf0db5ab,0x501cc15c373fcfd43f,0xd4bd0c886e21a60b46,0x6b21c516bc87b39866,0x77777b05e4681b80b4,0xdddc8948721dfce667,0x981cf9a6d4ba1cd015,0x84148e625bbbbbcb03,0x7d2691a1f3c9121631,0xa2a4d229876e9379fe,0xd0c514d69ad2298068,0x9e48888733987e7734,0x8c653a36ad46dac6db,0xdcd34314535a6b6cb1,0xf80407321a02239d79,0xf1fb6b910ab98f8049,0x6e7f9f30b924f2efbb,0x2172468a2d73455cb8,0xfb48a3e4efa203950d,0x3ca4c6f56f44efbbf1,0x139225d242b12e47df,0xd9f9e67fcffb70cd22,0x69e43b7ae4ca8f9e59,0xae5df77edc34dbf3c8,0xec89dc822776ee1a02,0xc8d01dc3770eb922dd,0x7bae407716b9498020,0xddce67fcffe43368ac,0xede7977bbc3b723901,0x3379e442425c0770dd,0xdba4ac972199ff3fc8,0xab2483b70c0b70c89d,0xddd0e54354e45b5b9f,0xe40340e44e61dba4d0,0x68856ebb70d0119cf9,0x15b6db87de08846804,0x7eb9a2ac7d153beee2,0xcde685e79179e79fe,0x4f21bba7937ae43039,0xc7cf2cecfcf34cc3b7,0xd72e876c7269a8726e,0x485ab9965f783cf346,0xb749a1bba4d37a20d2,0x19cc8a8d70c8109cc3,0x5214adcadcc6757a63,0x698ffb321f6441a348,0xeb4efb3714314d163e,0x3734d2e4b92e4b975a,0xfbccbd8436e69a19a9,0x6fbcee108a1087ef5b,0x39a30e9c8934e45288,0x4980569d9d9c3239a3,0x6dcadd2600dd5a3722,0xe9200dd5fba374984e,0x949ee8dc0a70cc19a3,0xe9500b92e48b9e48ab,0xaf9cfbd605beeecdcd,0x883aa74953d3859daa,0x21a2dadcff3f56a70c,0xe7749a6e687c9a6864,0x5befcb18c27314549b,0x9a6e9379235d6bad37,0xfd6e1f83a34dcdedd,0x686401a1dac1dacc73,0xed9d9a69b92f66e1f2,0x8dc8926429876e69aa,0xda374993c814e01bda,0xcd1bb4f603203300dc,0xd24253d1a2173c9173,0x76f6fc957967dee9e9,0x619b6e273f316f6a9f,0x977e7ebc777beddcce,0xeeefca2f6eeeeafd8a,0xecdb7a361dc6f669a4,0x7b7b7a77027ffbd6e0,0xd816a767a773e23777,0x820795b76fdb7edbf6,0xed636c6d8db000e407,0x3cfc103d2fc681e71e,0xd681edfec3db4f7bfd,0xda7d3fe7ff3e6eee03,0xd2ca879df9f377a35d,0xbf3c91212fef0787a7,0xb925df7bab7e9dc205,0xf0cdb7f788b74bed4f,0xf1a6a6d44ebceaf26d,0xae6279268b5eb6bcea,0x3816f6fdb605a7fcff,0x6d3ddb99cc09736c60,0xff3ff9f39fe9f5bb0f,0xfcfd593e4dbeeed3e9,0xa1f269a190868b6b73,0xee273f3bbbf0f7c7d9,0xb7b34d49eddddedc2c,0xd8782a7993b36dc034,0x72e79e0a673e967af1,0xd26805c91a45cf2442,0x9d33ffd6fe7734d40d,0x6eff6786cfd3cf0551,0xe734f926d788e69f10,0x3c14c298c28b6daa0b,0x9fd734e125f67cf199,0xeefa7e0eedae4424f2,0xc02f7d3603298f493b,0xb9738827d720124eb8,0x6bfaf88ce8846793be,0xcf67d384b304033d83,0x3beeffbe80461a46da,0x89ce2100cf20c83349,0xbfaffbed0a9e43353c,0x91f3c89cc0e4034cb6,0xc91cf936b973882796,0xb4da709637df54c7f3,0x934214abef2553736d,0x7cc3c3f9f3a9526fbc,0xf7937df6ada1331a5e,0x65a4647391ce8dc8bd,0xbaaaebaa557394540e,0x80ae1e02beba57d4a9,0x7262a1d78ad184575,0x592ae190af46805efa,0x81ccdcd36db526b9da,0x96a329657436503987,0x722109cd38497dc2b7,0xc2108c8041a7e1a7e4,0x7be8606432125f4924,0xbc9568df5d5ce02c41,0x7bf526fbc9343352af,0x1936f7f3e61e1f5ce6,0x2d2fd1150ebd37373,0x9befa05300d1150e8d,0x73944e740dc8bdf65,0xd2bea544374f34482a,0x519057de02b8780ae1,0x34dcde8543f7d49bd1,0xdc42f7d039015c0543,0x6e9e68b0b255c3a740,0xa0b24dc0f250f03988,0x1ddc2339b9649bd151,0xdd2cf779762e8d0051,0x4534efff3bbb886d79,0xd249a1d1aa0aeeee,0xebb4699cccdfee7777,0xd00501dd36f3aed3f6,0x4dddbaea59eecbbb68,0x3a1baeebab9c6802c9,0x80eeebb46a1631d75,0xb9644059dd9a6151a1,0x1348a444537777529c,0x29ba7c34016aca10a6,0xb5fa7c07a3702e86f4,0x934336bf4da8dd7e28,0xddd9b5fa59f5fd3b16,0x632c4ed26d7f429394,0xd34f5fd7e05abfafcc,0x2bfaf]) (by decide+kernel)
def stopd8_2:=stops 52 [0x3408fe4d509f30989f,0xe987023b5310047f26,0x477a60470ff4c2811f,0xf53162bd30e2bc0260,0xfd30a2fd37c2fd3322,0xbc0262bd31c2fd3242,0x87f1163f99f1fd3062,0x97e286597ff06597e9,0x6595e706597e9065,0x117f3f4117e186595e,0x5e8fe340bd1fc4e4,0xde0bd1c3fc502f47f9,0x46f183408de000bd1,0x841ba61b02378c10,0x7cc7c046f981c08dd3,0x70df300921be605023,0x14837cc50046f9804,0xf980008cf300011be6,0x1bc6010633cc0210a6,0x2a86f100550de340aa,0xaa08375b0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 2092 355 [0x3e6882a960c0143305,0x3e0e61f30d0c037014,0x86673e4d220d0d9e1b,0xf3ca69f3991bebd886,0x20d0d9e1888f46fd3c,0x37c7b10d0d26a3a3b3,0x3b429bbbb80cf00da7,0x804f4efd360e89802c,0xf69dc3774b3c3678a2,0xbbbbdac1907e80efc3,0xaec8a6977145a77229,0x9dfa6c1d92ee4c9d0b,0x583ab3bbbd8377009e,0xf4077e1fb6f567777b,0x95f660a5ec6c588a66,0x1bb005976e5887b239,0xda9cc31618b50d0f8b,0x53f4fddc577158e7d7,0xecc49fa7eefeec97bb,0xdc5777714df7d34c42,0x2fe337df4d37d34515,0xddf3b23eedb7b728e3,0xe8c0b4b31881d98ade,0xeff34998cd28a334b,0xdd7321ed3cfeaf68da,0xae3a7d477ebbb4db5,0x69d1a22b8f46dad5e8,0xcb29ce61befb46fbea,0xc5862e8a641b2583d3,0x54f716639e5f6a730,0xbca730dde1bbf0f2c8,0xd0c5862e4f3cb21ce,0xfce69f24daf11cd3e2,0xb3d9ea0b1458b77f42,0x56ff30590cf359ecf0,0x69a917ef2458458baf,0x5bfc5ca8e8ececf48e,0x23d33c4dfe916e019f,0xa6f9bf6d27e6c5362d,0x85d90b3762d5d84d09,0xad75b5bfc5eff48bb4,0xfbc10dd9fdba3e2c5b,0x4d35def6bef38d3750,0xe9c8a9d3f4fe567679,0x6a45fbc60b0c467802,0xa45eff305a59ee239a,0x5a474b3dd9bdb3d9e1,0xc5deff34218787366c,0xfde4eff0877fd793bf,0xce48e5676794d353bf,0x172efdffbfb6adce48,0x2f7fa45da4aec85bbb,0xfdae3feeb4ff9ffdfe,0x9c8a9ededc4dfeeb4f,0x56ddbf6dfb6fdb605a,0x3426840074fad6081e,0x9bcde07b1fd8f6b1a1,0xed5deff4ca0783f1a6,0xcf9ca9f380f5bedfe2,0x34ca1f8313dbff7fcb,0x19e4abca679d5e979f,0xb168068de9f3cb7bcb,0xda1cc58b751bbfc5b3,0x9ae7796939effdff03,0x9f879e530d1b5eb6d4,0xefc2ed4e7bfd9eaed,0x76e1c7edf4f3c15ce6,0xfef1aeb7b437076db8,0xfbc1f83f1a233cff9f,0xecdaf07e0816fc2f66,0x1dfb1e796719c2187,0x69f106eff17aec5901,0xf092fe734f926d788e,0xef77a45fadedc3b7b7,0x888f454cf02de85b9c,0x35deef0892e28b16af,0xedf965162ebd56e20b,0x756e2e5b7edf6767b7,0x7faeae7012fdbdb8b1,0x929fb9c9fa7f0ee5da,0xfd3fe769febaa53f73,0xdbd0b325f66cd3fa24,0x7965f7831f162eadc5,0x529646e7252c8e5676,0xa24b3dcef976813edb,0x5876f023a7e23bcc47,0xdfd6f6e1dbdbfadedc,0xb7b7ad6de9c24bbade,0xe4556feffb7755bd3b,0xd7936e9fa12f4f6fdb,0xfdb8bb7a1605bf52db,0x7d6d79c82b6f6e7fcf,0xc057729e727cceddda,0xba6503ca78aeb015c3,0xba654aba7d6e2ecddd,0x8f746db46b9cb01e4a,0x796f57928781cdd46c,0xe9c258c96dc593b170,0x494888e692a1621082,0x44473a0906a4926108,0xa6d460582873d1008e,0xba69a5a465ac669b69,0x12223f526fbd49ad3d,0xcd1258fe3f4f3a552,0x4241aaaa65a5a7d0fd,0x24bed04bdf65a6537a,0x2bbf77e9b279912d2a,0x56276419b3663102d2,0x33744c4140b53ba88e,0xf8168fa4d866c31625,0xd98d657600b48aefdd,0xeebaa23866cdcb966c,0x98a2a251a251d3380e,0x628a2c077366d2ee4c,0x7d22a166239ec300d8,0xd1d0a8d3f4fddc577f,0xddcd37df422d3f4fd1,0xb316ff0fa68a29b15d,0xefbb6f6da71c72c858,0x71f1ebdf1a68bb7676,0xe1f79e488202b46fa5,0x5e466da69c319a6a9c,0x8fe3f4f38b5ed1ae9a,0xdb580f45dfa6ecd125,0x861f145e4c17d12500,0x288cef7d80297718a2,0x10646338028628a1c8,0x83003e1a01f019e1d,0x9e688414c670ec51f1,0xba143e28a54298718a,0x143305a6747a3a162f,0x2019c01431450f87c4,0x28fd5842e4ac1d07c4,0xcd1082a01f0cc0f876,0xb09d794ca853263153,0x14e83e0580e4067145,0x1c3c036ca741f02c19,0x98c5153cd1580f56e2,0xa43dc00e4914c88cc,0xc730d0e60730137760,0xdf641a6446a0a1f22c,0x1f1677600a43de04fc,0x3986a730dde1bbdce6,0x216dedc3b7b7144976,0x107c497a66033c8e4c,0xeef1532e0114f74429,0xda6787e9054cfa235d,0x25fae4020c899d9e88,0xd3fa7ed3fae4425390,0x29f87c82a97d2cd248,0x2fabba97f9e65f97c9,0x2ae6893c805efb473,0xd1259e072467f0f87c,0x91084fa66033e89027,0x549076f01259f9ff3f,0x97978787220f87c8a8,0x4d220fd108d9797145,0xb7a9eedc8e44222df3,0xd5b8045fd9265d2cdd,0x18690405ab920a5d9d,0x9f688067a5987efa01,0x2119f449a681a0583e,0x7da153c866a79139c8,0x44e607201a6583e1ff,0xc7e3c4e75ca04f0f9e,0xc6a79c0e40e69b084f,0x9a9548d34e3e792202,0x847ea4d8fe3f4ab5bd,0xbf4c7b4daa50fd49a6,0x40b07fd115e769f497,0xdf7d02980688acbba3,0x191ce673f7d22f7de4,0xa6a476e9e6890540e6,0xb315015874a874a952,0xee854301529ec054d7,0x7d039015c054355523,0x35249570c857a3402f,0xa34cb07c3e4542a483,0x66cc4e641214d55482,0x3c353cc4e7ab700a8d,0xa34d98cd4f34505954,0x58bfb02c77d9960252,0x64531933c67708ce74,0x2190ccf1927a674148,0xc416998a2d799f901f,0x28b9fe7e20a1b82a69,0xd928ecd67e23348a4e,0x407ec1a73f0ed6f1f4,0x816031e2d84d0f3ca6,0xb7a6d59f8160ead59f,0x84f8791ceada43fbd4,0x1699105a7305a664ff,0x51a1806818f409abba]) (by decide+kernel)
def stopd8_3:=stops 52 [0x37c502a86ffc0550df,0x550df0550e1be0aa24,0x15437c154906fd00,0x782a8214df000aa19e,0xd023f016c2f81540c6,0x1a1c08fe340841f8b0,0x1f8681163f8d0e047e,0x2387d1af808fa340b2,0x3f81562f810832f8d0,0x418fe006811dc00d02,0x88c822f8d020c771a0,0x71f80a7083f0d5822f,0x29c77000538fe1c0a,0xfc097497c0a7063b80,0x107f2c2008fc200a91,0x3811fc401083f0802,0xf08022c7f101c08fc2,0xb4be144011fc401643,0x21a67f502008fe045,0xe004011dc008023f88,0x52f88020c77100418f,0x1d022e9d022f8109]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 1870 463 [0x14897969e9d9d34e92,0x231e63316dedc3b7b7,0x1916dedf3f02dc447,0x9f56e6d3d38a9974b3,0x8f0199b4cf0fdab701,0xfd63c467063c865255,0x219d4be8e8e9fe7f69,0xf48e0332fcbecd9a59,0x758fa66663cdf7d531,0x7fa2011d8673fcfc06,0xfecd9804f111c86626,0xe1db994f4cc467e7fc,0xb7b7cff3fb7b7a1534,0xccda7a7145a7a78787,0xc897491a6dbdb87e88,0xd1d1edf47bb7231f4c,0xe96748f56e9674ca65,0xc06661a433529a4ab1,0x699a594fb4cd2cf011,0x7d11980cf66ce91cc3,0x2a71e19a9c7d4a073f,0x18f00d32d9fe7fefb4,0xc7996231e25b9e6b98,0x7ccdf7d4e3d2cfb580,0x72f97b3664537250fe,0xa95747b352ad39a71c,0x6c1fa934e08fd49b2c,0xffd1157769f6ddb2ca,0xed58034454df46816c,0x10df7d66cfdf5de6fb,0x69544574f8ac3e95fd,0x95a7a54e38edd38fa6,0x5c774ce994150e950e,0x3d2a86aab2ed854301,0xa70cd329e8d67efa06,0x3a34cb67f9ffbed0a9,0x6665886625924aaa43,0xfae6ad1e1a9f6adc0,0x34e78cd4e3e9999e53,0x6b16e7756a648b533a,0x70cbf984150a7a599a,0x7afdbb865fec638a37,0x2bbf7033d192288bcc,0x60cc0338028628a1b8,0x19c3b1a3e964067874,0xc183c3c35028861053,0x78180d7d0673f21937,0x80f463ba3a33bba193,0x6509fc321b1e330bd8,0x60f8c866cd98d013cc,0xe5dac6307610cc2388,0xb58c29e118a6e5d982,0x11c3a09e27b009fd7b,0x38641b0cc361b82c3f,0x3d466ac61858b12cc1,0x60fd20c80390298c21,0x80500c2b88e21a814c,0x1b9da92dc64c360786,0x1e322fc664fb2019e4,0x7747ff2185f0dc321f,0xcb353ddb9011db906e,0xe190ebc655dc8cc9f6,0x4390d830ac18f68d26,0x320636223a31f11806,0x3b91995ed966afb622,0xffefdafefdf53e78cb,0xdfb6a3245d58d9bf7d,0xc6967908e0322efd0c,0xafbf7d2063f7d37a7b,0x2194fbe7e795ef9f9e,0xeb3b374eed6c766d76,0x63768e8f4ca49d1dfb,0x1fa2322c59858b2774,0x97b48b6689c4643b7a,0x2bb8b5bdaa40c6ad18,0x1f10ceecd88ccbf6ee,0xfa2191dfae1a587633,0x7670d466d60ec0199d,0x86a9062dec0301cb36,0x1f8c87e3347db2c86a,0x2ccc33196764183d0c,0x3366c034b162d431b1,0x3744d0b51806790cd8,0xc2330eed46c776af19,0x334ecc18060d031b02,0x9afed064f7b00c9162,0xcf1916c1acf0593cf1,0x8b613b3c154665cb23,0xea58160ed6f2580ce2,0xf09a06d01eade43d94,0x99e796005d9623c658,0x1821f7d629864788e1,0x5a8c85a5fa2189dfac,0xb58c804c4303ba26c,0x5434f86d52aa55d064,0xcd80f190e8da2a41b0,0xe182131903cb2bab98,0x6629fe32e590650b11,0x1d1b4152630530c1c8,0xc322972d02525e1e32,0x3a0ca4a8c28b4e601,0x5498c168851499042,0x5803573e212450f0f5,0xe20ac1b8a6f42885c9,0x3f21b38cd8a0106073,0x3982b06035f41b38f,0x643c3c9f27d26009ea,0x2f46301e85035fa14c,0xad7c4148311af93275,0x8faa766ccdd13370e6,0x1926e87476f5ca4b1f,0x7dd3910787dff6203d,0xa26217244cd5af8850,0x4fa07119869d7d037,0xc27aff1aff1a49fa32,0x9b372e59b376f6f60c,0x9610bf8b0e2c3a88e1,0x148172c0b0628a4238,0xdc746d9d9bafc54463,0xe788e1a04f8bd804e4,0xc58b12c4fe13866ead,0xcc534abf6f6f0f6493,0xf8a2aef1aef1a49f10,0x80b560c514c6a2730b,0x2904e20b823cb20d86,0x2113f84e19bab702d2,0x8e018466472455c98c,0x4ac19124c6124c4100,0x5906972cde1932c02e,0xe8f6e504605bcba326,0xc892fc645c8ce7f648,0x4466921644298c2148,0x598c01251d260058,0x598485884749922d02,0x62334924ca2386452e,0x8edcc610ac01082c0a,0x7715dc5745edeedca0,0x7373799ee83f47b0dd,0xcd995d999d9b8761ac,0x66cc50c587163f0e6e,0x37f7d29652cb92e4c6,0x584c70fd031ed60ec9,0x38659fe7e1d391553d,0xd1926f5ca493cd3b3b,0x87f2f6aeaf1fb78fdb,0x31c03710d5bdd39107,0xcea9d9b30cc19a3e11,0xcdd55442e4b9356390,0x83119ab58e05bf6ecd,0x6ad46c5ab0756a70c8,0xc017f1ed2e85865561,0x787894d26511c5366,0x208e9b1bab1113276b,0x76005f3737f77637ab,0x6b1b361dac1dac0138,0xca7b370c58b0cad637,0x26f5ca48c470c017f1,0xf74e441e1fffd9269d,0xb3a7a7105f00dc4363,0xa6155806685f219d53,0x8bab1ba9737a48c7ef,0x9cfeac2dbdb9b37a64,0x63f40b797eadb1908e,0x8ff7be7e723e3f7d2e,0x2f17b270f87d868d86,0xed649ec9a5f752e4ed,0x59bf68e8f54e89eac6,0x7d5ddbd29efd411ede,0xe321d198f3c1524e9b,0xa782f0c87e321d1ad5,0x9ac9300ce00a18a286,0x319c3b1a3e2321]) (by decide+kernel)
def stopd8_4:=stops 52 [0x47e021088fc1b608be,0x9111fc281223f87024,0x8122907f500488fe04,0x8ee000911dc001223f,0x1083f1b2c047e020c8,0x360470fe6c2811fcd8,0x23f813772fa836047f,0x4214fe00d811dc01b0,0x810912f9b020c77360,0x41e3f1c022f891822f,0xa0478fef808f1fc08,0x1fc08e1e3f81243c7f,0x23c7f029078fea008f,0x4214f1fc0011e3b800,0x779cf045f820c78ee0,0x1523bff022fc07404,0x115e61c117e08417a0,0x14b011fa093395e2b4,0x3f682c047eac0490fd,0x808ed00b011fab0148,0xc5f822fd6020c76805,0x4d20841f8001083b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 1974 568 [0x145b09b82b2d189e53,0x2c1a14cc0580e4067,0x2b3b3102b9c87d29cb,0x9c07ab290eeb099b88,0xc0e52287984fb8c168,0xabb97785924cc37401,0x5b94c323cf2c6cd882,0x230cc530d4a75f8b0c,0xfd38097c8926108c6a,0xbb219139a4fd3ca7e9,0xcfe92498c2f7db40c8,0x4ccff4497523495188,0x27523752350bdf40e,0x24635118630928f4cc,0x22139ddefa6124c9f5,0xe730abda24d3309d33,0x4d0b07efa0583af44,0x5ab967a3e7912981c8,0x73efb4e02c073aecc4,0xa37b7be81ca79eb1e0,0x555dd7b8f5ec3b3116,0x54b3bdf69c65b1f1c4,0xddd13b583c3d5d5c3f,0xbecb2f7d029804c454,0x5d9f8c8e7229d1b917,0x71c4561d9a85403701,0x180ab8c568a4571fdf,0xa864cdcddc543d2ae,0x857ab005efa07202b8,0x96a766a2c152c9570c,0xa732d44859523cb1b8,0x94dc2301dcb07d53a7,0xd73e8580e522b1f1d7,0xf14eb9f02c1868d129,0x86e13a0b86d96cfd32,0x804c0e526b25199e03,0xc07ad7c0261900f5af,0x224e3d24937f922ae6,0x25efb872623110b161,0x77153f4fd25622972d,0x7e88469a541234d77,0x3efe59056224cbab11,0xb208c4622162e99a49,0xd72d6f6e011ff9ffd4,0x8e01a10896a6692b6,0x72e591e98556205910,0xc3480fe79640d2588a,0xfd10da0986b8c994c,0x909be8db5a3f8ff9f3,0x7df4094034009bcde,0x16f536f7d22f7d9663,0xa79a65ab63e3a1cea9,0x9b41235498f9e4893c,0x1b63192f1f3e61d7a1,0xc3cf2446fbf7291363,0x55e3840c7b591d9ace,0xc86752b366187df433,0x3b06063885efbc9ab1,0x3220c466a898f44994,0x8b1f1c82a350b069f4,0x552896a6645453972e,0xfc4f29e3e8102d5e80,0x53a17c42225509b968,0xc199360c16429d0be4,0x80ee59a58e4f29cb12,0x5729a3bb2bb42981cc,0xfa0c1a7c64dd1abcf0,0x2b5b1b5b191e0bc334,0xce00a6e853620a1b8,0xcc2c598ddbdb8b0c58,0xabdd83b78fc7d36311,0x9d57bb53cdd0be05be,0xd784d9d8029ac8731,0xcf0edd22b511b1e73a,0xd097a16c730d4e76e,0x6233d36e6350b1458b,0x2997afff319e2dbdb8,0x3f6adc847ab7365e5c,0xdbececf6fdbf2cb42c,0x3fb7b7162eade5cb6f,0x527f4ec88097cc64fd,0xc69fda427f44027e63,0x23a65f4772fcbf4e7,0x5f7d0c7e5cbab7976e,0x611f88cd42e5676796,0x3df88df88e85819fcc,0xfd36d1a59ec23a7ee3,0x6e2c3b74a3a59f9ff3,0xc24b98d56e2dbdb875,0xe6cbcb84244b926de8,0x7ea5b7b70fd4dba7f6,0xffffff6fdbf6892e9b,0xbdbc7ede5db808f56f,0x58c27a2c598d42cc0d,0x68fe3fe7ced4fa916a,0x62fd1058bb011d036d,0x88112d4faf4847f7d1,0xd42c189ed0b27ee85,0xea56767039edfd0fd0,0x69945d1b6b47f1f99c,0x4c634c0d4bea4593b9,0x5975ee3a7d21ec97bf,0x5a3f8ff9f30fd20d71,0xfbe81280688a9be8db,0x48e7103e8421fbecb0,0x622a6915d69553ce59,0xe191e2b8e42a47d93f,0xa86aabeedc55d68d2a,0xfa1dbd3bc776e02b80,0xea55c34aba654ab87e,0xeededc88d10225a9f5,0x17e87ed1a858323d2b,0x3d5bc7f1fb9cd5f7da,0xec0b1aace048b04227,0xe6e5a3fe39aa679683,0x9021cc96dc590f62cc,0x39119e79239d108653,0x273a97e8d10d44d263,0xa4c2720184548e6c72,0x4984c781c86686691c,0xc33efa272926072013,0xd4d508087e55852c9a,0x3966108c9111cc4e75,0xd4084e759fe8d00c41,0x1e884e71f1d24a730c,0x7d34de881d906a571f,0xa19b455a9b4e501c3f,0x9368924c4211580419,0x1e8364391af9330a5,0x461050f32dee305a2a,0xa61ba1cc0e5c2606bf,0x88e6472011a6a84f49,0x39992fa49261084648,0xd3cd1210e444732392,0xd151a89c561f07310d,0x3981cb9cd26f61349b,0xa0b24dc8f02934c374,0x89c943c0b7886e9e68,0x6708cb7b9649bd151a,0x89264918c89c992f88,0x2e4ab9a662c5e8697c,0x64e7fa3019fc8b9e40,0x7f2231910986792098,0x8622a662c59147d036,0x868803016319223298,0xa82cc89458ba0b864,0xb9fe7f9e40b076e790,0x534e99861e68227205,0x10435ca6c463d4e409,0x58430426f4cbcf3469,0xcdcc6b0787d3a61bae,0xe9b73e188ab8f6458d,0x734d2e4b90f2415766,0x9129bcde22a6f10293,0x402a9a644b4f4f4137,0x43c3e950c0552422b4,0x90a8682a01bd151845,0x4dc46792e40333b49b,0xade28c8561a55a655,0xcc4b5151657c0ca1a,0x1600de8a8c2583ea98,0x827801379129a6c0cb,0x74f20124dd5deef738,0x248c6a2129c884e699,0x44273a249a433d2493,0x10843722339d13bddf,0x51a62b0858363e3d13,0x66866a4cb6c72f2e93,0x4c3498d429c3c3eb98,0x7a94c64d31b4a88626,0x3c8603c8750d443f3a,0x11e3224]) (by decide+kernel)
def stopd8_5:=stops 52 [0x45f82107e9170420fc,0xfd140841fa6241083f,0x483f6802107e824820,0x420ed000841fa084,0x2fdbc822fc10610768,0xc08e1fe287023fd002,0x47ea0045e801c08ef1,0x3811da3811c3f450e0,0xc11c2c7f8a0458ff00,0x21fa2e4117a001163b,0x2c87682c870fd140b,0x1e5e9511fca8822fc0,0x78a704578a7045f822,0x472fe87c047d826f65,0x2811de005023fc11,0x2fc5020c778a0418ff,0x7f822fc126b2fc6082,0x243fdbe822fc5022fe,0x20c90ef000921de001,0xa08bd26a3f935045f8,0x8af5408af5408bf4d,0x4de]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 2236 254 [0xc984dc371e03d5a887,0x25df4e201d03184478,0x524932480668849749,0x9c9119ce89deefa2a3,0x892f4e00d22301d031,0x3d3cd18087d7d32f5c,0xb9a30bd3d399cd264b,0x4407218064a3a0630a,0x8104b3122498c66472,0xc017255c850910a0e2,0x53bdd4ef4a39204f20,0xbcc64067906d7f5f49,0x40330496788cc0277b,0x22139b8d3403251cc3,0xe2100cf49006a26233,0xbbc0342858d3be8ab1,0xd7f5fe79009850d177,0x4ce45f9e44e6072013,0x67898f03901de44a93,0x68482746fcf214f2cf,0x1926f10d37a4d379a,0xfcf9850f175435c69a,0x4891a266e6e631a1e1,0x7c2888d13096a24c98,0x726f2469b85071493d,0x35ce9e9c8e746e45c9,0x349006e07317170a26,0x34c6f3555483511899,0x2352aea9d9b30a2a26,0x8851713526e1dbd729,0xe7cc28e8851b13428c,0x81ce8d391078783651,0x4c28f891349bd15188,0x97346e14244820a422,0xa462ad5806f46805c,0x4ba137286d38525122,0xd3986d1204cdc0f39d,0x4937a2a3084c3eb9d3,0x734950b008d35427d8,0xa433d249308424a444,0x4464b4542c8847a249,0x4c682271178bcc602c,0x34693a9379f0a4e293,0x963f8fedf6f02505e6,0x614a46ac105c4c634c,0x84d342134213424139,0xa8580ac809a6d068d0,0x36f225a5521568252c,0x5ea22f3185b53f2b5,0x4883464fc99d5ef57b,0x9829588b2fcbe684de,0x84d3482968dac5fcbf,0xb4d6db90b1614bc4d0,0x34ba35b953bae82f71,0xbcc6a34214ab8e1115,0x2d1f1aeba6822b1178,0x7f1fd730a622e9a682,0x62631a1315c7b5932c,0x579e489360a6636083,0xd09a13426853cd34e1,0xd7becda0f3525f7d34,0xe7c29a89b5f9a19a2c,0x6f05da269a414dc4d,0x6079e22c5d1bc1b388,0x98d820e89bb1b080a3,0x3b1b05391366ec6c23,0x5853d1162cc37a4d85,0x854111614fc45d7e2c,0x784fd170de13f46437,0x2c85918c24a150c543,0x5de215144579ec516,0x584751311c1b48d0b,0x55fb88e14f46858a60,0x152445411c2a388b17,0x8bafead5fa458a2d7e,0x1f6bf48bafd22c2a58,0xb162c85918c623854d,0x1c1b58d0b05e222def,0xebf48bafe8583d1121,0x21afebf48bafc047af,0x6bbf66a4df8e6fc735,0xe3efb5f9a08144d16,0x6da3cf9854f1f7d04,0xe83d71162c0379006f,0xe3e841f137e9b080e3,0x5531f42a88fbe9b08e,0x55100de13f44dea238,0x175f8b0a8e22c43785,0xfa1564683785571f7d,0x31ad622345d1be449f,0xd09b4cf8f7682f91f7,0x156c45175efc8adedc,0x1b4c1f4d1452fe5fcc,0x490d2acb24fc7682fb,0x3c911b46f4ab414aa4,0xb98d46a8ad2634da0f,0xefbef57a6341178fbf,0x9292519251d730aba3,0x2549a1af4210898c68,0x142118d0b4673c17d1,0x263186f10596157c44,0x6437a4c158c4c60ac2,0x7e4378515190de1454,0x92fa88e158468c4499,0xa5f005a4d2fcbe2c58,0xb0aca346311c83002e,0xa21859797366c89748,0x880622a97411c2b38f,0x354b8b16997111c2b1,0x1c854c6169350ba97a,0x2b0ad2202a14545457,0x880a84251a568de2a8,0x780cfbe8b4988542b5,0x816ea4ba37a15b4583,0xf073e34ee0dbc48067,0x96033edede8d2e5a04,0x67a6dd2ef011ededc0,0xc04bb7b795ddde99c0,0xc25c8a65806e93592c,0xa7a47a678b1621bf92,0xf9dc58b30df49758fa,0x220f0f0ade24947f5b,0x2d28ea1bcb285711a7,0xe04b73b80749b906e9,0x6a4bf7816f0f839986,0x233ebd49aa1bb92dc2,0x882fdefbef7da1746e,0xc3f9f9d28fef7df7be,0x3e812cdcdd2cf011c3,0xa166e6e42fa24b0976,0x740ddc474b3d22d2cf,0xfbd162cc37625d18ce,0xc883c3c1b889251fde,0xe4b3265fbfde0e8469,0x86e84b0ae629966e6e,0xe263ea9e91e99e2c58,0x649ba1e053ce81b988,0x5b928781ccc37025c1,0x33d42319c2339c9662,0xa85884232924a3b9c4,0xb966104292211c0231,0xde597df48e5497c834,0xcf29774fddd3f33921,0xa3ccbf2fa79a77031f,0x8dbab9c6a79a770a8,0x3f046a29fda0c94418,0x4fc825e89532415d45,0x5982bb8982a3885071,0xb3f7d087df4215e44a,0x857b1ae44283931899,0x64020b02215fc42be8,0x48a4c160c489263084,0x4525ca0c8585149828,0x161c6d2119fbef215e,0x914b9642c5a7e49fda,0x818dbab9daea08c465,0x89533afdebf60c9c41,0x68792085791162c25f,0xb0b1a24162c6d0b123,0x8dc9173c85791e4858,0x111c82331204122411,0xc194f2931842326722,0x8f1f7d108513d40abd,0xda24993e8842320105,0x2953cee1052634c6f7,0x42a790b223ea79267a,0x683ec3c3fbecb97efb,0xe48e7439339cce68df,0xf3f3cfa073efa063f9,0x44233e89027d4b1394,0x231dc067d06972c467,0xc812f804967e7fcfe9,0x77d3f060e36d722129,0xf2f9124c6108ca49df,0xf402f7d539011c034b,0x8ca4928e21102d02a,0x28e93002e89264fa21,0x3efa1a35aeb44e7809,0xc246d7023910fbe84,0x98bbc11e8bbed06522,0x89331904c1166cc82c,0x48e8e52ccef162c276,0xb06c7c700ab9a24f2,0x47624082c482219f7d,0x42cc8859710b2a2920,0x60b3a22108c804166c,0xb92190b3e24413bc4c,0x80542e88c164ce91c8,0x8cd0546605d0c8be2f,0xba6df9e48ab900d010,0x1d18d3b837514bbdbb,0x972c893c806f4600dc,0xd5bbbd5ba8efefa9b7,0xcc610dedede9dc2a48,0xc36e21ba794927910d,0xe9d254f4e177f5bf9d,0x139b72b700926025e9,0xe50642ad8982958906,0x221e9c8a9d03710b92,0xf32dee20da200da37,0xd26f61349bd151a487,0xd7a934c3743981cb9c,0xfb6fbed1bebab9c2c5,0xbe8befb6fbefbdf7de,0xfae70b423efbef7df7,0x6e63118c5efe7e70f0,0xa13147df42458d7a6e,0xa5e26e6e42fbecb4f,0x685671f4defa15347d,0x4bdf6b1e1f43efa6fa,0xf5cf289ce81b917be8,0xf44374f292039a37ac,0x9c2d28fbef7de85a31,0xa34e441e1e0ddc4a9e,0x4546495188bdfef074,0x42d48fa169c7df526f,0xb5a216ac526e0184e,0x63ea9d9b30b5e26f7d,0x20b6234e81b885efa2,0x40d48ba242de85b312,0x16a3513928781cc037,0x2500dd02939e9649ba,3]) (by decide+kernel)
def stopd8_6:=stops 52 [0x1fc11c907dd00470fb,0xfb0477a71045fb05,0x23bcbe822f412372fc,0x44f4bfa00831de0280,0x4117a33c7f19e08bf0,0x1df40117e24c117e2f,0x6123f820d20ef000a4,0x3f800434cef46608bf,0xf70208bf04dfcbda02,0x4f0bf0030cbf0418a,0x840011fcf07f00f0bf,0x2f4004047e8004d0fe,0x10011fe001463f4202,0xc7782885f800510ff0,0x5011be0010639c0020,0x78018657800430df00,0x2432be5002be500047,0x1dc01e15e0013c3bc0,0x404778004d0ee84001,0x941de002023b400,0x518ed]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 2634 730 [0xcffda2118c1a208602,0x846402b6d0d256da7f,0xe5884223d124ddfda4,0x4e4ffcffc4971f4f32,0xf9ffb44e4c60868e48,0xb4f26031e9e5df77cf,0x796f25f3ca51f9e7c7,0xba8d6ba3a3709741a4,0xe3e4d53902cc4a1e92,0x9125e79239ebaa4d6b,0xcd060e54e665a5cb33,0x4d07669a112c24b46f,0xa9e4bf2ffde358e553,0x344b09cab6b63a6c24,0xccb289cb366272994d,0x7b9ce2fd232c61320d,0x888e90c6473235dc46,0x6fa6ec581cd3616967,0x2660b23c26a0b7110e,0xa055eb1cc353c470f4,0xc9111cf6fbe8856fbe,0x54981da4d5ea4c6108,0xcde85862157a01279d,0x54cff7d96e0b539cd,0x63084952494700926b,0xe8922d82011c436892,0x920d18d00d2e580542,0x9ea118c62384201042,0x9108e442c42119a211,0x26bba04fa96440efd4,0x25a1b1d7348e3239f,0xcce76f6febb9106996,0x772c0e69b104f95ddd,0xb5d1bbf3c81e4b37d5,0x528fef7de9a6f3c87e,0x4b9650ddf9e43c3c3e,0xb1a84bfdec0965346e,0xbbb025a14eefb375fb,0xf5cc0c7866fa1fa823,0x89e136d6334d625910,0x669ae4ba3987a13325,0xda3e5e08c8e4c66398,0xb917915b58f9772396,0x26031e9e5df77fdeb6,0x7240c72e58bccb9667,0xb039011c26f268790d,0xd4bcfbea790fd1394c,0x24947008c348202d5c,0x8e61b449327d108495,0x7ea79139c420059100,0xbefb8f8fefb4aa7947,0x83b0391766fb4afbea,0xbe795757ae4dd3e81c,0xf40c7f3c91ce8735ea,0xfa0729e7e79f40e7d,0xbab2459bb34417efa1,0xe647201a6585f17c58,0x2b9c816f68219392f3,0x48e8d162e8b8b31c89,0x9273cb51abca6ea35b,0xb4646a480b31286a4a,0x1cdce49adac646904d,0x2539a169661092911,0x20ecd4844968dc8096,0x3d832a458f8e454aa4,0x17e5ffbc6904653c7e,0x6511934db584212549,0x9109ca1e796a309629,0x8b081f25a0de0e62c5,0x2583d4e6e10da2e01f,0xdd0940e54b24de8a8c,0x24623884a720592130,0x40728734d926308495,0x4f345059543c099290,0x9b002fb928781cc437,0xae7016708ce6e5926e,0x7d0852afbcaaa03bae,0xecbcf98787d737763f,0xd02c1fa22a51c7efb4,0xea4d11df7d75df7d50,0x9cb975efbdf40e6190,0x9e9549bcf2452d3620,0xe6bb9aee6bba94e503,0x696c69e6ad1aaaaeee,0x5503d77f40774623ae,0xb6113d340e78bee8d5,0xbe840775d5ceb4df5b,0x1f4ecaeba22bef7df7,0xd20e3f7d2923f7d4ba,0xf5d77df52e87efa1a7,0xc477df5d77df5d77d,0xfa3bf6d6f43a74351d,0x74d353634d0843f69b,0x4343eb9db7d73aef6d,0x286ed2bef5ce65a3f4,0xa163a1630f0f0eb9cb,0x7e9bf1bbfaefebb816,0xc6aaa5747eaaeba5b4,0xcdf5eec6d8db080e46,0x1ce37b34db9eed6dbe,0x97fefaebaafdbaf6e8,0x63a1bae8745ff3e65f,0x1a79e5da7db7627a44,0xdf7bbdfbf7ecdf1cdf,0xd2707dfaafbecef7ed,0x1e1f43efa1fb6f7d0f,0xfbe918c5efb2cbdf6b,0xa2739c11a7d02c1fa1,0x840f43f5cf9ff3f38,0x7d296329e3af433096,0x757d77ec96ac730e3f,0xd2f744ed69f239f235,0xf7d0edefa05300988a,0x980ae191ce25bdb583,0xf1a6f926b8f19bef24,0xe9d11fa85c6a13f27d,0x7769f4948fdf4b58d3,0x8ad269bcd34de6f493,0xf4d343f7d779befa68,0x365910e0730c8e710d,0x23f21d7b8c835c88d4,0x87337f04ce98c08743,0x1cc3539d7eef8beddf,0x6f115379bc38f8e9b3,0x8af93eb911a65a34de,0xbc69f4e98cc612def0,0xd0c3efa05a5dfa22a5,0x9cb291ce207df4c6f7,0x9d77deb6d75a6876a6,0x47ca1d1fb8f2f75df7,0xf422edde2c5bbb964c,0xe6b837728e8e9f48bd,0x77deb6d773cfbedad8,0xbb22623265975df79d,0x99875e98caecd67db,0x3914b964542a483770,0x64100cd63e8dd8343c,0x93beeffbd6d156b174,0x39113d1a48c6a21194,0x954843352122f4024a,0x568346f56d6c7c7b5a,0x6d7390a61f21086541,0xfc935ce49ae7c66e93,0xf0fae64fdba935c28,0x258f08cded6318d125,0xec5a6540d42c2f90f6,0x29e664a42c859b8b9b,0x6fa8db68d7416550f0,0x71d59c963f0399af74,0xefa2c896c27eec0b22,0xcf1f8faf79f3325477,0xf6a50ff5cd8e5f2f66,0x4ca1f3f3a65f7befbd,0xf7df7befbdf4f7bf7d,0x69f4ef8d967da94d7b,0xfb9f89ce4ec7efa5ec,0x4c5746f206397dc77e,0xcfdf71f2fbe892d3bf,0x61d7367ae7525f7d66,0xcf2455cd4ac7387f3e,0xf5a55fde4ab97ae747,0xa699af7ea79fbc9e7a,0x572f634fa77c7ea291,0xa79dff75cc0a61ff44,0x7bef25efb54c4e757d,0xb6d2ae4152139fbe91,0xe02b96f6aaaea575d2,0xc054ee8d457580ae1,0x5ee7fbb74152063a15,0x68da572fcbff7d75d8,0x71fb22c602a9570c07,0xbaf44577ffb02c7ec6,0x55388e95d4c8e95cc7,0xfb4a81e9df1fa8ac69,0xfed2a1fa6903180ae3,0x390697bef2aeae02b8,0xdfb6fdb602a02bab4f,0x957203ca81e56ddbf6,0xe8d5dfea9351aa4f46,0x7b1fd8e2783f07e548,0xe2fba5ef7fa47ff820,0xeaeae3fdc07ad03dbf,0x263f3151fbce4c7e1f,0xf6bd6c787fababeff6,0xbaa7ce728afbc1e1e9,0xf0f23cc0c6c147ef6,0xedd3cc0f29e2bac057,0xbd1a9574fade27ba3e,0x4ae3e3d7bef7d03c02,0xa4df79e48b9015a6ff,0xfd91e3555315d5f3f3,0x7af69577d81e3f6358,0xe34aa9d474aea74695,0x4838d5540f4f18fd45,0xfaaabefa69a9e70fd3,0x56fedfd5ab0fda6fe1,0xedbeb9d77b6bb8fea5,0x7d7ac3740542eebf5c,0xfadfc0565f43c3c3a5,0xba6b47e9eb1b7ff5bf,0x963039c3555377eaae,0x56326a355d54a18d52,0xfcbf0fdf4375d22232,0x5d97eec7b2fcbf75d2,0xb2fcbf75d2fcbff7d7,0xe7d0dd74301d53ed17,0xde77e97b0847cf2449,0x6ac46aeaf8e1fb0eeb,0x8b9512366454a474a4,0x22323266327a3579e4,0x9abc70898e1abefb1f,0x563d17be898fa1fecd,0x9a71924f62fa5f6923,0x619106ce95491a51e3,0x543350aab4aa063b36,0xb03c56b1cca8ccc8c4,0x552463715a8a34abdb,0xa9ef0fbb7015c05435,0x3015eac9570fdf43b7,0x6a43f4ab8e688aa55c,0xc6bae9af3c62f1798c,0xb1e3ae7cedd34d2def,0x1aacc571e89d2bb1e3,0x3c91249cbb26824663,0xa6aa6aa6aa9e604aaf,0x6d2be6ac211159a6d2,0x8cd0fc3ff1b8e1e39a,0x5e78e1b8cd92a3365c,0x6f7e31efdf6bf74a33,0xf358a3e7ccafbf7c69,0xf0fc3f432264d4e8f9,0x43f48e3f52e8c3ff43,0xdf6bf3a23f5068c3ff,0xd0cd0cd039d9dfb6ef,0xd9d731159bcd2b630c,0xc3f7d0ebfb9ef4fbaf,0xab57cf9aba355f3e6a,0x69b8e69b4afa1f3e61,0xd9a6d2b8f8fefa957c,0xababf3e624bc911abb,0x8d7be3f7f731a8d015,0x2e3ae65fdfbefbd5e9,0x7a8646631a22bb2e3b,0x8e42befa10d2b49aad,0x5415aef602a52c6a2b,0xa568cc2be0157ba311,0x434988548fb01542e3,0x3d0c856994067df]) (by decide+kernel)
def stopd8_7:=stops 52 [0xbc60800477808008ef,0x8cf000a21de0010af3,0xc822fc002186780280,0x45f9d1045e9791fcb,0x63f80045780045f9ad,0x8bbd408bbd408bf2a,0xee47618af2a618afcc,0x3bc72820c771f50418,0x418efd40831d7a8106,0x3fd031ff3020c75e60,0xf00834af00834bf706,0x83cbf1483cbf0c834a,0x797f4147f0083caf38,0xe00fd97ea84795ea84,0xfd95e00478c37cfd8f,0x23c619e01c195e00,0xc76c82fe848ff41c7f,0x862bc00ed2bc00ed2f,0x3fa731fd398ed2fc76,0x31628bf317f0bfa16]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 1766 818 [0x69e55e4d0f90c0e4c6,0x4bf2ffde748e69d344,0xe55e79c74f26031e9e,0x5c9a13487b0394e23a,0xefa272cd9a1c9bb777,0xa89ea055ef38f17cf3,0x4fa2108c8041fbe884,0x95498331bdf68926,0x12b139eafb22f68abd,0xfbed2a9e43f53c92bd,0x19bed2befaafbee3e3,0xbe795757039e7fb4f2,0xf40c7f3c91ce8735ea,0x5fa0729e7e79f40e7d,0x1c8a954947d25efa2c,0x40338fc7b06548b1f,0x5f97fef3b455acb919,0x9115f69231a8846524,0xe9564cda7b2f4c671d,0xafbc716c69c7a59a71,0x88ac3561ab4d3bc91f,0x4568bdfbef7deaef7e,0x3ea3f5168e99d334cc,0xe5bdfa73dfbea55d33,0xbd7662b2aa3215e3f1,0x315ea5019fbea18f4a,0x80e52ac0f15c3e95c3,0xa95ca95df98d5d3ca4,0x9fc692a56448bdd2bf,0xd2b9cf602ba2d180ae,0x1551f32f6357cf245c,0xbe81cdbb57efbaef99,0x4dbf3c9151a01ab997,0x803758e3ae6bb46273,0xdb98d453e79224f265,0x249886f6f6e073ab5b,0xf4d344374f2924f29b,0x602d4f4e924cfff7be,0xe4ce8fd3b63f7d0092,0x3710bdf40e4ce64184,0x86d124da37221d3cd0,0x937a2a3490e1ea7370,0x6e873039739a4dec26,0xeb48e4424393192698,0x924c2108ca49df77fd,0xf44e4024a388633634,0x4ab46faeae701620bd,0x7ea4df7926842957de,0xdc7c71250f0fae717c,0x3536ac7015031cdcdf,0x2c3efa04a01a22a6fa,0xe5948e700346e45efb,0x7d4a886e9e6890553c,0x818ee2b0f015e3fba5,0xcd37379154e3a4dd2a,0xd32805efa072a2b77e,0x5c01a21bd8b2bab90a,0xaf29901751bea36da3,0xb20346f00db7964563,0xc4ad7da92eff17e7d8,0xe692a1621082c0232c,0x924992493248494888,0x53f69160111ce82c1a,0x2c5d121622211e82a1,0x4b1fc1cdd46bf11d1a,0xc00e84d148e8a8d44e,0x5a7b225a7ed214949c,0xa8d7de3a3409685989,0x936cb312dc963f839b,0xc4acfd84364b939842,0x37d166bed00806f72c,0x1afac746db46b80344,0xd8b10da2c8947a5375,0xb2a6f86992eff17e3,0x73751af7c746db46ba,0x86d16446312ca4a1e0,0x3a7cb192db8befec58,0x2162d1f91cdf38ecb6,0x19ce4b0be2fa6c917c,0xbe51986c81544f2ce1,0x2c8746058d25a3f239,0x1664b6e2fb7b16673a,0x1082c0210da350b0e0,0x99249324849502a162,0xeebc097854150da24,0x3a3458ba282cd7d842,0x89c963fae74ce8d7ca,0x339801709a231d151a,0x18b32dcd041dc02dc2,0xb1ca4d733d9e00b49a,0x6c9fc6612c2fa45892,0xd4bcf9c1c906a435ca,0x82cd7d8422eebc099c,0xd63e8d7ce336b9a343,0x138c0b07567258feb9,0x6b989c99cc2149ac59,0xf203f9e159e784c09,0x21dc943cc07005d171,0x2684b5e1254f84e70f,0x3c27c4bef248211090,0xe83c1a02429c896420,0x53d4a8786d09c3140a,0x9904e07c233c26446,0x6321c8855cb86b0a8f,0x12459855cd0bd0c472,0xc423d790324b86482f,0x7bc804cc74f281a8a8,0x98fe2b10abc0053cd1,0xf21fdea254f84e740e,0xa8c6785403c849f3c,0xa1eda4bde495b6f065,0x37042184293c67ef24,0x784c8b0f19fa883b3c,0x32a94f4ac40ebab9c6,0x1d484476ddb75db76d,0x9a24f9e790e9079652,0xbc84227304b4ad00a7,0x42780f2a88f6255644,0xf4540e92f7925af598,0x8f15c1e639012c8540,0x22b42556ad3ca4b9e4,0x190ad32805cdbb6272,0x12f3cd1578c56663ca,0x3a2bd31dc561e1fef2,0xf0bde215a654927c27,0xec2a15d0422b256ac8,0x87f3cf21e570bd440e,0xa49d15788f0a89642,0x1e388f2531d24ac3a4,0x4e432793c21209e9f1,0x196767e790194f2199,0x89443572e311cb84f1,0x290a1b720d1bfbed18,0x4d4ad0944f0d1f6024,0x590d2b3b386853f12a,0xc2736e56e44aaae499,0x4e99545752d9e183d0,0x358c350149ac0ca1a9,0x785fd9f3cf19b59c9,0x6053a12d1800e86376,0xd493c40cacf73c773c,0x5203c2d7a836edfb6f,0x903d681e4988089ef2,0x3c3fc04a4794953e11,0x351281e1a89d79c078,0x5abe013c8f1903c94c,0x99ae68ee68dc278a2c,0x3c4b9a3af10662e68c,0x6cecf4f4f52a4de279,0x53d0b31924f00d56ec,0xf4feda4fcd98c298ce,0x40cfbc93106ff06a0d]) (by decide+kernel)
def stopd8_8:=stops 52 [0x2caf31670bf31690bf,0xbe1120fda1a20bd006,0x1da01f083b403e107e,0xa1cf8fd40f8bd7c184,0xfe0073e3b473e387e8,0xc53be2fdf10f2f6878,0x111fdf26b2fc53be2b,0x7c57aa7c5fa6d7c5ed,0xfcbebe2f5f1c907daa,0x8937c5f8bd7c5e9fd1,0x91fc01592fc03e9077,0x3fc23e2f40047c7e95,0x600af00f861be0203e,0x78008f8ed00564af4e,0x19e01f0af3bc0407c7,0xe745f17b44c7f00f86,0x4315e010895e010897,0xc2fce98a2fe8a8fe84,0xce9862bc01d32bce99,0x84e3b80309c7f2471f,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 1424 842 [0x9a17462059be6fb04f,0x7366c5c19605a04f31,0x26f78c27bfaf206878,0xfededab7b323119a95,0xda7fd26f7fefc4331e,0xdbf6dfb6cc6f440c0c,0x5d792a7d6b053e086d,0x7c14fa829310103cad,0xfde62523d44a9f192a,0x24c0339e79e1286a21,0x1948390ca84c32793d,0x484027467391254931,0x194070dd90c6a92886,0x5031106483a14e44b2,0xc89c8c87818dd8a708,0x84e50cca7a96431044,0xf9e3344c8a713c949f,0xac6ec916078137842c,0x8598598ce23d8d9bb1,0x86a4aadc955c929859,0x11cc6105986f8b3092,0xc316648b00c6239066,0x3df8b3188e1fa21922,0x26f084c616c3220b1,0x339cde9bf522e8241f,0xa2d264cb54e0055881,0xd24b10de86c4a033ef,0x7abcf19164193e4b20,0x803806c21fca7a47a3,0x406af48f1953c07b0d,0x223a4def7d005a4def,0x162c430b1746425d7a,0x1e8de60ce4b31a4f19,0x878c8b20d5e4b629e9,0xf68207b42a790fd4f3,0x279e8cc73b1cc8cd13,0x321a378cf0c29a8903,0x43d79e322736e56f5e,0xcb00e0193e4389e326,0x9adb526f7a0357a478,0xf7fefc8e70fd49bde4,0x8cc3fa218ddfb4623d,0xaf0c6e637acfcfcf27,0x8319ce818a0a70e8de,0x6390cc9e7d0f0f190d,0x1903df91cd7bf8392,0xf09a86321cc64a3a79,0x603c96e322788e01b0,0x2f4944307e93f65fcc,0x928bb025a01e7690f9,0x4cb7b0f3cb10ec4a1a,0x943085c97403875e78,0xf5d5262fef9349c998,0x37e1f94990e4064037,0x798190fd1394cb339a,0xfb4103da553c9bb0a,0x5d5f9e58641d81c8bb,0x729e7a331cec72995,0xe75a405d7400d1e98c,0xf7d4caa53d2b103aea,0x65948752111df7d75d,0x1fdac1f87e25bd0dd7,0xb4175df4bffa92787e,0xd49ad758092f72f92a,0xab52549a09695b01b7,0xbc22bf24263da49b12,0xf0fbe912a49801909f,0x65239c40fbe98defa4,0x1af3c265fdb90e9079,0x1858955a92a4cc0390,0x5bbef3aefbd6daeb42,0x9cfca3a3d7a4189e2c,0x97a5fdf3c91269cb2b,0x5f7932ebd6957ef255,0x22bd7740f053177ea6,0xe917bef25efb52800e,0xb7edb31bd1159092fb,0x40ac80f2a0795b76fd,0xd03c9310ac4f00ac0f,0x2b4f945664a03207a,0x550fc3f115f783c3fc,0xf43ff43f31bd0fc3f5,0xbdd8ac0e757df5575d,0x254abb7d49ad758564,0xb4ca033efaea4c22b4,0xc1ab577bdab57e8642,0x9132642bf00acc7b10,0xcde87fe87e637a44c9,0x92acc9695866313339,0xd0c856994067df4349,0x38c6ab5260f9309c9b,0x1c80c97e5ffbc62397,0x75ca0c91cd324ec032,0x81ed2a9e43f40e591,0xaeae073d3b4f219bda,0x394f3d198e76394b2,0x55d2bd2b43c57af4c6,0xa95952b3bee9d3cd12,0x62b715d588aeeee95f,0x7d0394ab376ad599f6,0x2513c3249d151aa52f,0x86321c8f1903c94c2e,0xb704478cd92f1e03b,0x98f4ad152a44653f0a,0x679e130cc3e8a50299,0x5a55ac740ac6785a2a,0x6496962211987805af,0x3c02948f0a4b31e161,0x23c223cf29e0585888,0xbc0424be20be39f25f,0xa4bd2f2e20baf00484,0x4f3c55c2305912f423,0xf06278424f9c0784e7,0x19e49259a18f449943,0xe69b702e0f3cb7bcb,0xcf01cc17ed6205f04e,0x2ce73077e17720b73,0xb78660842742c02339,0xc25156396154920cc0,0x22219a3a3d78633]) (by decide+kernel)
def stopd8_9:=stops 52 [0x605d3a605f309c18ee,0xb8030447f0db605f3a,0xc0be601911dc018223,0xf0a6078fe70c0be246,0xf1dc0181e3f981c3c7,0x63c773010a78fe00c0,0xbd82672bc56b02bd80,0x3981de81817e018083,0xd81c2c7f8a6058ff00,0x9815ea9817e018163b,0x1fc00da97e9bd815ea,0xc73806018ef00c1a,0xc061be00a3037c03,0xd0ee006d4afa2e00af,0x18283bc00460778060,0xd806030cf0051819e0,0xb00c775190c57ea605,0xccc031d7a98063ac72,0xcb1882f68e8ff46c7f,0x862bc01632bc01632f,0x3871fdc2962fcb1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 1316 873 [0x782d79e338139cd796,0xf041f052e59131cf9e,0x7628f8841959256782,0x2a2d6785679e530198,0x38080b098e02a8113b,0xc9c5524833229b0505,0x8aa8402b0150ab042e,0x40ecb4b1128ced211,0x9e782f1e101620acb5,0x782b8461b109416a14,0x3619bab702f4144166,0x45884072937c0f09c3,0x423b1ca65f4a3812fa,0x265d4e688497148016,0xca48047b7411c3b601,0xaaab9600936005a435,0x2908f102480b829806,0x1764ed2ad130aa79cb,0xe380aa71ec540c7215,0xcd328056ed81cd8ae3,0xc00b22c01b943220d2,0x609131cd5548220d42,0xdc293ce6ad796305c9,0x2af21e42af01ec2421,0x58cf0926c04078123c,0xac2160c6108ad79e15,0x9aa9a932a411b9a698,0x4464d00caaa01180ea,0x6b1b60059bd362a7a9,0x69b192aa05a8dab51b,0x54855405c16a3756a1,0x15f792a8014dbc8969,0xcd36aceba6d80166f0,0x48b4d8dda8598a9214,0xfcbf2f9733254d3855,0xd31aa5f318d0911b46,0xc514daf7f2f2e44684,0x5f1a69a5e5c36c5366,0xf3c911a0048aad4111,0xfb98d46a8ad2634da0,0xd98cc53f7aadd8db7b,0xf79c2f68ad892a6dda,0x2085b692f79256da92,0x58b16d8844eed90546,0x4478cc36ed9a6b76c,0x7611a420e8bdc11ba,0x4c8abc668336ed8701,0x48796905d5b82b05a0,0x15c7c74d80b6063d78,0x38e03baeae7196ac70,0xdb76dd76ddb729a8cd,0x83202c0530c8753611,0x5bb70539098846cdd5,0x211e25addb22b76c59,0xdac41242aaa90814c3,0x6ac40b34d539a2102a,0x205a94e8dab51b56a3,0x647814958cd8b51016,0xd299a6dac60b709b36,0x7ed5be7cdc47d2c60b,0xcfde4b31254b3f79c6,0xbb948674cd5b2776d2,0xccc949c9c1ddb319b,0x982ae752b88f49212b,0x129d1553496bd692f7,0xe6c1394c426776d02,0x407ad4f80e74f3c548,0xf18cc87bf11f7eab00,0x4cc7f783c3d3ed7ac8,0x8b4571f1c0571f1e85,0xb1e92119d2b8f8e9e6,0x19d5802b76c0e7056,0xd7622a1938adb0c883,0x7c70154e3e0aa59e3b,0x675600addb039b15c,0xb41fd2a207f6c3220c,0xd355178bcc637e7b4a,0xfc3f201d554d369575,0x449261f930fcc62150,0x6aaa9a6a55812abcf2,0xb6469a22be34de6ad2,0xcf98928b22a369522a,0x8d57dfdcc6a3405645,0x276cc6301e95f7aad9,0xcd580ceddb086954db,0xf19ca2334774cfc678,0x9e14ba334ab8198bba,0x8846ee8bdc152ba55b,0x84aeddbe68103bb095,0x79690abca761204f9a,0x305a7c26aa7cb21e15,0xbcb385a5bc27a17ed6,0xb70b4b182ec07d2cad,0x3c2ab19e124d5093e0,0xab19e729354e53e0be,0x81fc0760a487e7cf39,0x4e82921c8f08c140f0,0x1ead0121a91e111e79,0x54ab0441343cf3c2a2,0x6c84653a36ad46d2b4,0xa138aa4906605ac120,0x118a81e784aaa44aab,0xc35a080f2d22319db2,0x23deac9f7221f4f3c2,0x63de0b57b994ea1d36,0x80a6078427c784453,0x1ef078052ca67b0f]) (by decide+kernel)
def stopd8_10:=stops 52 [0x24b1df47c7f00e24af,0x9be9d47f009d4bf003,0x578019230df005064,0x419277804ea57b870,0x506499e0064a83bc0,0xd1a31a5f0019230cf0,0x1bc27cd22378d62447,0xc88fe1b288be156691,0x3fd211fcd222c7f1a1,0xd92f6938ff4947fa46,0xf470d92f46c882f560,0xd92bc00d92fc6ce42,0x1fcd0b12f86c862bc0,0x3f9a25a5facac5fd29,0xc7f1158bf34a0bfa56,0xbf3438e1f680d17e69,0x3438ef1d58af1c20c,0x68bfa5a3f9a10e5f0,0xfcd1c2c7d9af858fbc,0xd163beb162bc41962,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 1321 894 [0xb87849f053eb6df3c2,0x3c85c43fbce33a354d,0x7d0fbed5a4785879e0,0x54fbdadefa25a42bef,0xc787c627389eec5311,0xed5a89d5becbcfcf87,0xa294893e6a6842017b,0x75df7d75df7db5820f,0x5264ead4120cc0b582,0x94e8f083c029688cf3,0x9d4bcc672cb5ea1e11,0x6997cb4cc3019d4be9,0x41d9f7d77ec6752fa6,0xe44190483bee3367df,0x55cd121c914d9a1ce1,0x4d82429c855cd15734,0x43c2081e0c0f79e101,0x83c02d7ac8f192f02d,0x5ae8b8d432a5582f7,0x45f97fefaed1e1078,0x8d4aa44c45488c676f,0x7072fcbff78417804c,0x209ab0707c8e3c8e30,0xc5f40f4c902fa2742f,0x97bed2a0e1a49aaa8b,0x7a274a917bea55f7be,0x4d9f3f391573816af,0xf3e3d1e3d189ce27b9,0xfbedaded13af7f55f3,0x97eb01987a33a644c7,0xf45df1e3397cbd9b3a,0x1f441984efa8cd067d,0xc05cf244072cd9d784,0x9fbe83a1e173c9173c,0xf3c66bcf0922d350a,0xc4214522145309416,0x280513cf084f050c02,0x9e784278280cea10bb,0x48f3cf19d081d94028,0xe32c03c9e33443bbc1,0xb1b362f17db6a0291,0xc910ea3245a1e1f864,0x52c6cdfbfbdb68acf8,0x6081e79e190f39f519,0xf01c4300ea21e467d4,0xefd0f3c269f3c674,0xeb5a8d243c9cccf3c3,0x502de1f56f119af075,0x7d0e75e539a4dc784e,0xf219360f3c66bc164e,0x2e4f80f21a0d7d0673,0x7490fe1b53cf19521d,0x39864788e1882c8f0d,0xe1327f09cde1a5a456,0x10986709918e478ca1,0x619a368d46a4def24c,0x1900db1900d10c0ecd,0x78198c773abcc74f34,0x19340f190d3e33ea30,0x2ff82f88c91e1acc33,0x4830a6340289e79e32,0x2f9cff0c86078693c1,0xb01e33ea3060f3c348,0x2326ec6c4b7ade4b9c,0x19239f0769b3551dac,0x3d33eab5b6a4c63adb,0xd6eda4c60b4cc3f4c9,0xb5864dba15c66ac21b,0x8180d7e0310cfaddba,0x794e1a37b4f3c3200e,0xc987b49e4f739027d,0xe03244023ed60eddb0,0x26433eb76e89d86209,0x31a9c613519a09886a,0xd546403fa89db6d1ad,0xb98169b79037a32926,0x4c0782daa8f8270e8d,0x198db04e1a9687023a,0x49a5d98c9366405b55,0xcaf4980b4c6b6d70c1,0x36aec3498374c60e8,0x9ab4c6309c3366edb4,0xc2906162e8ccc88351,0xd698016d7466005a4,0xed498017232cec58b1,0x154343b3693106cc60,0xdaf8cca1387e3182c5,0x4016e32cecc6c43006,0x4701b07681b0c06c06,0x1cdd996fb836d746d9,0x3006cc645da6d41981,0x80632db76cc80b6b63,0x2182937bb7197766cd,0xcc27177e318374435a,0x6786369f0520c2c060,0x1e1abcf09f8eff867d,0xd2c6357b816719c399,0xab24c2583b286b6d46,0x9f0321d8d61190fc6,0xd44fa350b1458b819a,0x19b6d4e4318860ed90,0x5643188614c6ac863c,0x4378de31833fea1ad3,0x92afc0cd0b4abe1304,0x867de3182100c28a41,0xb52afa7c42bec3346c,0xd5e009ccf1bbaf24c9,0xb15f6d23f48f0667aa,0x602d98c8bba313b819,0xaddb0dbb621bd6ed80,0xed806ab746f6c64dd9,0x7d56c3b601addb10d6,0x156c46]) (by decide+kernel)
def stopd8_11:=stops 52 [0xe3f9a1025f1a0c58ef,0x87bf958bb3484cbaa5,0xb191fc8e8fe72b176e,0xf0d58af0158af25e3f,0xa807d9a085f803410f,0xc738f11fc00f12fc01,0x6861be00a1a37c01a0,0xc01a5077803410ef00,0xe95e007895e00d403a,0x3430cf0050d19e008,0xa18ef2f63f9a14a5f8,0xbd862bcd660c759a14,0x62bc02152bc02152fc,0x3fd311fc8c962fd0a8,0xf35618af006acaf636,0x2138b1fde2717cc747,0x2c77801d38ef4138bf,0x270639c038b2fc04e,0x57809c30df005271be,0x71657ae700]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 1400 930 [0x6b0cd5803249d5a813,0x360ca4d816b76c3311,0xce04e9f0da782886e0,0xc23a0603c1743316b8,0xf5e39c153e4b4f9e33,0x25b6b1802c07782d2c,0x4f8e211d1da6d4b98f,0x88e4b3d78ee3c14447,0xc94741c2cc63fe21ff,0xa97687feda467feef1,0xd0708c9bb3fe7feddd,0xdf51abc663b3a4766c,0x2a7c1e1e47922fc838,0x9df8c75798ed9c7ecb,0xe9f3366278e0194fa,0x2e8f39ba8d0cc17879,0xea3c16da466d8e61c8,0x447476936100d9a6d2,0xe1c1f9d46f8704dd39,0xc385dfa8d5e331e427,0xfd66ce8abd6381dbbc,0x194f83f18eaf31db48,0xfc9664e4e6380f08e0,0x302d3635c3607b3fcf,0xc827f55a6383e09c87,0x35b48e0720cf82db58,0xc1313d36c268060dce,0x890e4fb24cdef3aefb,0x1e1c027a61d027b691,0x9930f832197f2fe01a,0x377e351310c013d260,0x3edb76eda396d23219,0x78477bc8390e4d6ed9,0x740b69e50c781680ef,0xbb6edbaedbb66916dd,0x74341d63c73aedbb6e,0xa63b9de63db0e9d0d4,0xfb36218db6631aea5c,0xb3af3c700cdbbb76c9,0xd674eb36683a99a499,0x9e0b6da349b66cc0f2,0x16994eddb26101c69,0x966d87213fa9c4ec47,0x2ca433031ecf8ce8cd,0x792cc9ddb319fbc967,0x68d9a88f49204e433f,0xb36ed93f729173c09b,0xb5eb209ce6a9dbb64f,0x417bc921776d25ef24,0xe33001f91139383bb6,0x26b76cd41fd1a83f6c,0xdb8c8660c4323f6635,0x8860c035b4995a4c93,0x2d86c931190fc6306e,0xdb10deb76f5d6d8860,0x3244023cbfb35b0ed,0xed886b76c0355ba37a,0x9ab6233eab61db00d6,0x336edabbf3ce5ba8f,0x463d047f41cb366c72,0xdba97298ee7798fcf2,0xddb576e8860ed98caf,0x669266ce4f1c0322ee,0x3220d986033c76e733,0x90707ea3578cc766cc,0x3e0f0f23c57dbbce77,0xf18eaf31dbe8fdd7ad,0xf8c701e11c0329f43b,0x63c66432078367e019,0x99bb477c334e3e4f19,0x93353c22731983bf25,0xa495804bfda9e137d1,0x44ed42839659b76e1d,0x13d30f013f9da4bd4,0x184b33e335600d0f0e,0xf63b10c94f66cdd5a4,0x3006cda05b9d5e1b6,0xf0f1c45a62399f69b4,0x8d686692c21398e509,0x5803249d5a92693685,0xcb7b189cdbe5a478cd,0x60d81e79c84071a879,0xdbc8c8277086cc703b,0xa83201b35016e75786,0x3572a1b0e5c27e1ca5,0x50f19a36ad46d1ab9a,0x6373ce86e3ce506403,0x3c90ca3a3d79e33cf2,0x27c1e78cd9e720786f,0x45360c2794c4162198,0x92dc6703cf1da79e0a,0x5e7e73751a1d1b5e7,0x8fd6398669ae4b70d0,0x729f040f03bf3ce5bd,0x2fde731f23928e1e1e,0xf3973cf2c9755a9748,0x79e5361c24b01de5b0,0x82e1e4b739077ec1ca,0x4f23c6580700d2438,0xd184b523b8c804fa33,0x5858ba30b4988b18c2,0x102dbd8ecc23d5a85d,0xa927d466ad3190b60b,0x11fde60c10a4dcda22,0x747b194d8816de4765,0xb4857defa1f7da3534,0x19ce2184b50cd5926a,0xdf70e7df6ad44e8c9b,0x8e75df7d75df7d162f,0x796a79431e91683ac7,0x4773858b4bacb33660,0xb4e9b88e65a016c594,0xf4cc8c7d33ac7c0cd7,0x8cc8cd2ce3f1f4ceb1,0x502229b3739d24823f,0x53e79a2ae68ab9a2ae,0xdc7e9014d82429b040,0xc720c81e0c0f71e72d,0xaf591e3198bbe79f7b,0x83f435e79cfbc1e073,0x753993c700cfbeba21,0x73c918f474]) (by decide+kernel)
def stopd8_12:=stops 52 [0x33c04e5077800938ef,0x618af0138619e00a4e,0xa4918a5fe69c18eba6,0x1fe9b8ff4d47f4923f,0xf8c5105eac18a5ed39,0x50c578018a578018a5,0x3fa772c5fda4ee5f8c,0xb2b620bf2b6b0bf71a,0xc7c7f0056caf2b670b,0xd8ff609697f60ff976,0xe2fec1762fec083ee9,0xd918ff61417e446c17,0x4bf016ac1df6ac1c3e,0xd83858fbc160bfb02a,0xd1fc015d2fc0582c77,0x3fc2582fc004b07f95,0x110bb016221f602c46,0xbc058186f802960dfb,0x2583bc015d2bdc6802,0xb0a0ef18e02c1de00,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 1530 517 [0xff7983726a4dc93115,0x344e8c0130d0072fcb,0xdf79f7da303b292783,0x48ab9c0b51a8990afb,0x3a324999ce21842696,0x7e3ccf19119d7a6351,0xcb1e33519c7e3d9b3c,0x73c804cd9b9e123d78,0x4abf3c9173c9141c91,0x174c42019f7d0723c2,0x87245ac5a4e6ad4bb0,0xa16439b7cb60f3982d,0x344d4887a3ce60b69c,0x4d4bb810e63280e92a,0xcce7aea681aa7989aa,0x43534cd6ce7c4d4ce7,0xee69a86a69b5e6a673,0x669266ccd37c1e147c,0xd780fa9a66b443d73a,0x784d26d79a81e4399a,0x926d7abcb526996a1e,0x7871af016c90fe734f,0x73af496b1e780eeaf0,0x66b4ce884e686ae0a8,0x20a69a86a69be6b20a,0xc10e86a9e600b9fe7e,0x3ee49a46be038a2eba,0x4d26d79a990e66ae1,0xb56f8d37c69b5691a9,0xd101c3c48ba937de49,0x110db526d5b5a984ea,0xd9b302d635ae62878b,0x18e073cff3f0f1a35c,0x8df079110f1e26d9ab,0xb34933661e5443c98f,0x7135cd4cc7135531d9,0xd7366cc3cc898d3079,0x220f362033b50d4497,0x1ae84f523cb59879d1,0x109cc8d502666b603c,0x1fc0b5035b44bf6dae,0xc9a687f00c90ff56c8,0xc247b896a55f019b52,0xf4c915335efef7f07d,0xbdd3698d684d09a22b,0x3cb6fb7cb5689ee9b6,0x133081e340f19ab1e6,0x32727735f6be6acd99,0x6f783c3d3e96503c43,0xd43cf8d8cd54a75ac1,0x4fde4dadb40b09ad88,0x184ea9a5987ea99381,0x27ef104eac9d43d089,0x35101c8067b00f44e9,0x53a81e1ff99e6a907b,0x63996e9ab36644cccb,0x44cd3e0a7d5699ab1e,0xda3502d835f79ab366,0x19ab1e0b673e67a8aa,0x99b3b5bc1e8c7cef6b,0x1e1269d79a982a8ca4,0x42999e1079f130922c,0xe67bb16f5b4dabde02,0xfbd0aa23c0f7005411,0x1ebc67d460f06935f4,0x5a84bd43a4abcf1940,0x84dcea8710bf980e63,0x107a1130930e6138c8,0x6407f10c8784603e9e,0xf70ca13a3180e21842,0xb6a61c3d28db4c3888,0xdce01de2c3c391543d,0xd993e4f91008fb5abd,0xfd7ba5dea23d3ee813,0xd4687a71a358f05b1d,0xfec730f52325b479cd,0x86b409712d499097a0,0xddb00ca07f10c0336a,0x3fd5b315611e1ea46,0x8fa0ff44c3d589062,0xf4e509db6d13a3249a,0xfe218807a0ff46a0f,0xb24c1eac6da86301c8,0x2987ad1b7b81633dc4,0x6f78787758cf792c64,0xccf7aa6cd99960f5e3,0xecc8a994fbdb6a5888,0x4c6ab7dfdcc07b8b5e,0xdf5bb61b76eadf7f7b,0xf5e3ef6ed816816ea,0x2610888f66cc0b69f7,0xded8b6eddaa23c0f7a,0x5264c21364b76db6eb,0x5db76dd76ddb01daf3,0x34e87b1121d02d6357,0xe86d9aeb1e63db0f66,0x52f493366679a9b6c2,0xb74d489791334da46b,0x5df78d3426da1ed440,0x7177a6d98d42f77de7,0xc3881f93e1ee44987b,0xc2177bbe8d48bc3dd8,0x982f509f203802f021,0xd10d0bc0678bc5e203,0x78be97f87bf122087b,0xbbef3aefbc10f16211,0x556b054d9b197fa6d,0x36dbb76b85ef085ef0,0x6605b4e31addb0f6e,0xde849b7c232d53cf09,0x4b3f794661e346596a,0x87b11b6967ef10cea5,0x66ddb0f722cdbb7423,0xcd447a49027119b92f,0x7ad25ef18540f2cb44,0xf7083d98db497bc92d,0x9cd3b76c9f8ff6edc7,0x78cd58f31c808fe213,0xacd99133081e0f8220,0x63302d135f21afbce6,0x31fde0f0f4fb5eb23c,0x636c2e86d878f1758f,0x235a97a499b3e350f8,0x9a912f222fcbfb76dd,0xb0f8e2441f1440676a,0xa45e1f2c43e48881fd,0x1345f4ac5e2f0f1e26,0x9f32fcbff788178797,0x2a64c17dbb66403f97,0x4685e6b76cc2f17b32,0xc1f4443e7893261f3,0xd8060fe1fc0b6407f1,0x9aad88a908f0fa636e,0x62635ace3081feddb4,0xb75ee62a659888f0f5,0x2ab75efeb76c3ea8db,0xd6c5e2fb61f5c6ddb2,0x1008f0f5e3ef6ebde9,0xf7a2610d5b668f479,0x9dbaf7b66b76cca23c,0x5bb64c]) (by decide+kernel)
def stopd8_13:=stops 52 [0x33c058887580b118ef,0x36c7f0160619e00a58,0xc962fd3c8e2fdc78fe,0x1fca0962bca08e2bd3,0x4171e579413de579ef,0x4fc7f2039cbea7a3f9,0x58ffa04a97e413d97f,0x2fa90952fc95902fd7,0xd60952fd6782f480b1,0x902fc81172f8812d2f,0x52ffc082f48282fc88,0x3fa4d1fea0f82fc409,0xbff190bd1de0bd64a,0xaf01e0bfa1e0bf15e,0x47f4040bff018af01e,0xf2021cbe004071de8e,0x92fed100c7780b440e,0xc7f90c05fb271fc80a,0x8163bcb6962fc5102,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 1422 1004 [0xd55486fe9306bfd26,0xbfd0fb32ff61917b06,0x8601bfd325f97fef10,0xbcbc20d9b18d4bfed8,0x9b76e1d99e17b4297c,0x6ce991199118cead01,0x4f19e3ba67eaf19a1f,0x390ce497b2cdbb6eef,0x41ee895804cd9a9e11,0xbb6ceccf0addd17a42,0xbcf3ca71fe898e41dd,0xcf4fbd1a487919fcf0,0xce7a1cc0f763cf2989,0x817806205a6d00b4f8,0xb910e63114c817d94c,0xe25843394c8f710c27,0x22fa361e58c622991e,0xaf429802f53ca622bd,0x5339e9f7a3490e9b18,0x9cf42981eea79e5340,0x3915e917d1b0f2c9f1,0x4d315e873005f21bc5,0xf14c457a45f46c3cb2,0xe9b18af429802f809,0xee79e53139e9f7a349,0xf3cf2c9f19cf42981e,0x802f629c8af48be8d6,0x20fc09c969b18af429,0x3e792d020ecf090178,0x1e17a882a78460a239,0x4c5310bd6edd3a0278,0xc02f5bb756009c27b8,0x3650a85885e248b425,0xb5a8590424bb08e0ed,0x112ebc2d25bcf1985e,0xf0bd44153c2301c47,0xd09426410b6d02264c,0x9f8922ec2f7924413,0xc1402b01c42264f826,0x10abc1546749841688,0xfa06f5610b92b1ab9f,0xbe0aa73f4ce2330d3c,0xf35189cc88016b9491,0x6a06f4688cf2469864,0x12e87351e7e473519a,0xce89896f012faeae72,0x19cf83b4d9e78c0a74,0x4d32e56b73c912e56b,0x573b5305b07ea99389,0x29804d36f5bb75cfd7,0x6edfb882808fa14c63,0x4dfc3188fe7f3c514d,0x4b399afa06b59cf3c6,0x86109992fc19447886,0x8278b0f0e4550f0038,0x93e44023c51530e458,0xec71d1c3c3804f664f,0xdc87311fcfe7fbea49,0x1510f46f01c530dad7,0xc3743981ca96f0986d,0xced5827e979712c934,0x80f52e44e03a65f5d5,0x5e5c932f44203bcd1a,0x7322939d127949612e,0x77ec79e13223398842,0xa7c41bbfc5862c8340,0xd243f9cd3e49b5e239,0xb63cf01d3616bd6d79,0xf05a1cebca73b71618,0x64788e1b1e1b2cd360,0xf3c470e0365a456398,0x84f396398720b90d47,0x65df77d1dabbb6b910,0x8c34cf0b92539011d0,0xb22011cc348884700,0xd5ce709918e2238840,0xbe34df1a684d368df5,0xdcdd3cc4b7bc934269,0x8a188683b49a4ecd34,0xda37229652cde4ab9,0xc0e79fe7e1d73a7a70,0x1ba794973cd98e6d31,0x92a7a7086aabe8f9a2,0x9b30cc69833526e632,0x53d1a01724263ea9d,0x6f09e3a1e1b4e19106,0x37939886e9e68a8274,0x5be31be919b7084e69,0x9ba87209c574036600,0xfe7abd5e1361366f1d,0x1a36af5781650598dc,0x884e957984e25926c2,0xd858169b790374e441,0xb91e23be91d04e05a8,0xe91806d8270ebc474c,0xddb4ba9366005be51b,0x3646cd84d9ba57802e,0xd9b44f54e0ecd9b09b,0x648b14509b09b37aec,0x4168c60a1884fef053,0xfa4c60a6e815467498,0xc3b183b69b188e601d,0x12d886409fd4efc0b7,0x355b20c947926d8bb,0xed8860eddbb583225d,0x4bcb916511ee511e56,0xe83104e4ec4974988b,0x2188a89b04e258d225,0x299749940771326c0b,0xc77ea038bbb72f2f43,0xcc58b751a9329e784c,0x5ac679cc1d9a6802c1,0x3d2c649b0b6b1aac63,0xbdcdeeeb5b5e786e59,0x9a6c28b560edcf4c39,0xdedc2ed8a6cd981610,0x3185327ddced4df222,0x4f519609f46105d1ad,0xc6b693104f211c0320,0x77cfb6bab9c2c5816c,0xd6ed86ddbf5bb75cf0,0xc4748f66cc4b61b76f,0xed9a623f9fcf35bb6f,0x4d8d6eddb6c5b76c36,0x288f]) (by decide+kernel)
def stopd8_14:=stops 52 [0x25f901025f100c58ef,0xf802190ef6523f9017,0x5da3f9038a5f8a12a5,0x87f905c5f0020b8fe,0xe008463fc8042fc010,0x40df00254af004031c,0x82e3b8010186f8028,0x8c70040ef004021de0,0x95e008463bc0105077,0x50819e01a15e0079,0xa5f901ca5f002030cf,0x54af703f90d45d9014,0x970c77901ca18ee0c2,0x1a831d64052863bc81,0x63fb80c5790cc18eb2,0x697e634417b50c7f65,0x6634315e00c695e00c,0xadd13e27dd13eeb117,0x17636dd176885097e2,0x2add13627dd136775d,0x7488509f6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 1495 1033 [0x29806d24d3cfa16813,0x5a6c013dad42c4b5b9,0x744748a00b305129a4,0x33c270cdd585f82fc1,0x53a454cb8867e23145,0x82a49d32fe18a7b370,0x814d9b505909e9c633,0xa80b205709d22802c,0x1b609c3905b82f88e4,0x3693114861766cd915,0x8867e233004eaf303b,0x5670c53dcbcbd3a04b,0xb318cfb4906213d2b,0x129cbf11a1c8844720,0x1261f02409e423b9c9,0xef19184e61104dca60,0xcc2c11d030046c9e13,0x45b11db76dd709cf11,0xdbaedbb6ebb6edbb44,0x8603bebaedbb6ebb6e,0x198ed584c7f7938f4e,0x1f1c41688c16db3d3a,0x423a1cf82a0ce9c717,0x699c867e4e3a9efa6c,0x31a95f622a75f78dd7,0x7c3009fbc4c9a6d84d,0x3df78e1c40fc587872,0x95e92799d6470f0e01,0xe203a55e9b001fa61e,0x249e92612fe243abd5,0x13220864603abd5f6b,0xcc631edd75f78d2af3,0xf0dd3a702def5ad56,0x47740b7de349b4b30d,0x29dbb64c201b36c47,0xdb0dc27ab24d843a0b,0x93cd15783af06bc663,0x2af218e453e4ee9ff7,0x8e07a0c77e23f59b3a,0x669f012e442c5fff89,0x60792ccc47af098f22,0x9af60335776ec66fbc,0xddb4774f6ed93cb6ed,0x67ef259ca213e8ce9e,0x11e44a33f792ce594c,0x5cc0267b7213ed1b37,0xddb27ddddbb643dca4,0x5dbb64e4e2eede854e,0x880a692d7ad25ef24b,0xf3ca4adc3a55f58edc,0xd13aea71c3ac7553ef,0xe5fdbb6ea12e458fc7,0x7d55442b76d4c79117,0x3219f938e03b0efdff,0x6207efcc6edbdb0c88,0xfd5eaf3507efa46fac,0x2bf5d5ced6ddb4ba90,0x15380a881f9df76e6d,0xe1f9af61f9aaf57d39,0xfc5e6b76ccac3f087,0xbcf9cb2fbcea49983f,0x229c936c332d8868fc,0x312d94f6635598355b,0xc554ecd44795bb6218,0xe76aafb61dbb64556c,0x6c36edd2a4fdf3edea,0x1e8f22011e1dbb7eb7,0x23f9fcf35bb6fcc6cd,0xdbf7b66b76c36ed9a6,0x1aaa80dfd447a499ad,0x4eaf3072f2e037f90c,0xf4e812e219fa8d5553,0xa56ac01ad98643ed32,0x2e456c1e63869a7965,0xddb74210ed8429bd89,0xddbb48adb4884e4096,0x7ce750aca191e6b00a,0x8a323c47dd3fef6baa,0x9d15031fc56baf8c0e,0xef11d7c6967d255e03,0xdc0cf1d99e337f2367,0x336edd3b029c0668f,0xf533d6633272713c66,0x65e13f7193353c24b3,0xddb976ac0245ee02b7,0x5ea2076443d97844ee,0xd05e11c0a7c01660a4,0xb16d6d09d0a7ead80b,0x61d3cf611ed6009e01,0xccb73f9e013a1600da,0x7e632309f9fcfb5922,0x4f8784853008df3c2,0xb0bf05f82988f0782f,0x19c3a1391f7ea7e9fa,0x9c8a7d8169b1ae1b7,0x65ebc477e2300df88f,0x6fb4701ba7e837623a,0xf11cd025ec47aa7dc1,0xc8b4bcbb16509ed647,0xc806e89f0c812e60b0,0xb7de312dcf62c013b8,0x34f3d847b5a85dac01,0x129a45804cca601b49,0x36cf09f68dc364540b,0xdf3cd02ccf0906402,0x40a601b36cf397d637,0x8cc364bdd3fa1b93ce,0x29806cd025e0f11df4,0xc178790ee13dad80b0,0x643dc82e8f39868d14,0x1e111e794e82921d8e,0xc2a21ed620d48ae439,0x568a95608d348f3cf3,0x36094348a746d5a8da,0x555d095578f0906647,0x28ccd908c570255522,0xf3c249b6784478691,0x48782e8506a639415,0xa07841d3adc0ad441b,0xda173c9131c99e79e0,0xc658e50f0503c20e8a,0x7456d0b9e48b9e48f3,0x60a4b2493610aad610,0xd150b276454e12c033,0x650ad6077442ed255e,0x5e785e79e530080e6d,0x674f9e169e782c8cf,0xb147c420cac92e3c16,0x630ac14c67b05319c3,0x15592ce1d8a3e21065,0xc058066c12164926c2,0x44eed255e957a454ed,0x42f7d73ad650ad6377,0]) (by decide+kernel)
def stopd8_15:=stops 52 [0x3ac03a4475807488fb,0xfdc88feeba176e8322,0xdd0fb2edd162fdd0e2,0xba7225d8a11fdd482e,0xba2c5dba1c5dba105d,0x745dba1425dbaa8a5d,0xc55ba0c5d80745580,0x5f8abc44f89fc44fba,0x9fc44d8dbc45d9b944,0xecdce2447d8abc44d8,0x88eb018911d6031223,0x5de22c5de2105de20c,0x4fe20c5580c45580c4,0x663f8db1564f89f1b6,0x47b1b618af0036caf6,0xa15e91a17e29a17e23,0xf0088cf13e0111be19,0x55a237c4f86446789,0xab0c88cf002ad119e0,0x15247fa8e3f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 1378 1064 [0xb5152b454ad16ba916,0xd610b2344180556a2a,0x9914d872164901660a,0x48955525aeb02a9241,0x118a885b1008310955,0x128ced238c56824aae,0xba20106616badbcb1,0x3c87af3c222c216961,0xcf21c8f3973c07739b,0x4140f3c674e6818816,0x936d458b00d659fb8c,0xd264dbc6442f89ac01,0x3290e43221847c6b11,0x796719ab006a874d80,0x433ef1aac018ca6935,0x739329d9cb8ed3cf2c,0xe59c0e587004eacc4b,0x94d0f397ea3f79b8c0,0x36493a2af579c84871,0x3c3d3e61d6b20e264d,0x1831d59f98fd9654f8,0xe10c23e21c272078c7,0x7ccd9d8e03c2380653,0x3cf19c01d4359e43a,0x2782bf11e80e81a487,0x8cf2cfbc6c0a479e32,0x9ab08651ab08631b51,0x4c4338a6c9309e5311,0xd5a8d243b14c434891,0x9a8f3ca70f0f6b43c3,0xa621b448a621ac5364,0x331c65371d5e79e598,0x36493495ac25331c85,0xb3886f1266cd87004d,0xcdc7cdc621c4599133,0x7be98e3023ab3ed1fb,0xf7d10ce3631c017be9,0x66cf87584708c886b1,0x38bf8eacfac7eb3ae7,0x6b115ac44aaa44aaa6,0xb47d3184348d8c7085,0xca324c9dac4c998c21,0x319a7c08c4398d8cf1,0x7371f37188751a6692,0x48d566cd9d9c43b8d1,0xc012a4a98e2fa3a55f,0x4720c887b130879131,0xfe24421f4406621cc5,0x584408bac03bcb3310,0x4398dbc759e794d2eb,0xb84418a5c858ca6438,0xec7567ce3029b84398,0x4b19102b84078cb845,0x36a2110a2c129e7829,0x246440b6785cf245c7,0x9c98eff048782d7845,0x2205bbb232c6130efd,0x47110a2015592440ba,0x5708cb01aa6d215ac9,0x6467af3c2b05c3c230,0x221c40273c14a58c41,0x8d8844588889100ac4,0x70672923105319c446,0x88888f14925df40ac1,0xec88b259c4498d8844,0xe2015592440ba2a16e,0xac0126d215ac947110,0x54ad152b44e711670a,0xe34422244024d80174,0xc12164901660ad6111,0xaa49ce8154920cc8a6,0x440211162212aa912a,0x2315a092ab8462a224,0x1309ceb79622519da4,0x2c216961126201088d,0xc074d84d6487af3c22,0x8787405321dc14cd6b,0x5aa1c0b6487493af35,0x25ae7964dba538787b,0x4aad43502cc53112a3,0x23520ad622b5adb555,0xb13276da22546d56ad,0xd40b5cf3512993276,0x23112e34cd2403377c,0x9b3b388991a2e423e4,0x91a884a92a86a02acd,0x332266a889d15444d8,0x8efb1efb181ada86a2,0x4f5b2d66228448844f,0x82b849a646a0121aa1,0xca7633f9e1582f1e11,0x458796145a3cf0bcf3,0x320df29868de7cd4f3,0xc98e6228c50e607305,0xe114634109eaf09f28,0x804967f1e8f093e081,0x94c8b4b7bcc3333c10,0x67af1dc782e1e159e7,0x94a7e60bae69c64be9,0x31cd4bf5c992fd3343,0xcff42c024f871805ef,0x9acfe663c82005d38c,0xce769650939fc84703,0x6319f0faa6013db6a6,0x113b232ce171e53f59,0x5a8a95a2a56884448d,0x480b3056b4a92ab515,0x804cf91ce4536090b2,0x5549088b10085d950a,0x955c2315d692555225,0x908a5120ad2118ad04,0x42111a20103b24f964,0xbcf088b0858599f67c,0x49088f1a210b22465a,0x67d24033f4ad12550f,0x7e0242c4405a02b580,0x40210b62542a554e46,0x44aaa454a878842244,0x3fe12558092ae8442a,0x42174493e595d24cfb,0x2c216960f108449880,0xf01d0263cf05af3c22,0x3e03a05c0ac388f0a4,0x478460a4729f09]) (by decide+kernel)
def stopd8_16:=stops 52 [0x43911fe81117f52c7f,0xfc5222c7f801c88ef1,0x347f0088b1de911163,0x2e447f54f1fd778ff5,0xf001911ce026223f80,0x52bc022186f802888d,0x13111dc017223b801d,0x3c0225077800888ef0,0x88bb0088619e00a223,0x8ee12218afcc88bbd4,0x23ac728644771f50c8,0xee4c7fcc1911d7a832,0xd1092f471092f53e8f,0x12f484e42f484962f6,0xa7d2f5c99092f484d5,0xdca962fc84d532f484,0x962bed10b2bc858e2b,0xa57a351fc85e42bc85,0x4fa57d552165790b46,0x7fab23f90baae5790b,0x2ae8ff56c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 1408 1074 [0x23c2a29c849f3cf09f,0xc33e61bb6db5833196,0xc76b533f1fc7e4f93e,0x9f2744b1ad6a35acfc,0x14d5eafab3b5750b50,0xd4fcad493e233e9578,0x50bdf88d9e7630059a,0x612c10a552b08aeae7,0x3a67d26edb6d610d22,0x7de302c967e3f8fe9d,0xd7573aac03b6b51ad6,0x449fd367d0a754f4af,0x47698d6da6b39dea7e,0xbdf2e32277fbfbb3d5,0xd33cf4769ad31ad673,0x3a8990afbdf43efb4a,0x2672988aa79f56d757,0x3dbb622546df7d10da,0x6b4bcfcfe247e24647,0x4fdf44a62739bdf68d,0xa747301388a9f9e79,0xa8832138824d8d2f0b,0x8784fb46528041e417,0x810a21796e098d4ca6,0xfe72638cb11e127ca6,0xf78457defaeba07b58,0xaefbea16a241da7196,0x88a7121d12988efbeb,0xbed1563885ef30402b,0xbefaebbefaed2bb0ef,0x99b371d11523eb04eb,0xa6c21cc5de5b1c0b24,0x9f8fe9d3419f00ddb6,0x48996a7394e99e1641,0x3a67c467efbae94c45,0x99887514b3965af69d,0xcfde4b3965a66225c6,0x4067d2cc867c455888,0xfacf80cc4538fb233f,0x9867dc674fefa0f4fe,0x2129a7df00788ad120,0x8a95e8844c8d108771,0x74c8a95e8a95e8a95e,0x29b0485322015d82a,0xf5d08445789044f3c2,0x35879169ac4f08097d,0xac7f7fdfb1503df221,0xd8a80ae033315a2d15,0x8b11215eac017be81c,0x8b3160b1f1ebc24ab8,0x117e5ffbebb212b610,0x522622a44a33115238,0x26ae89dbd1932646a5,0xc44d88bc99310f226a,0x60e0e5f97fef043f0f,0x13115560e0fea47ea4,0x4993a31326f9464c99,0x7aa7a57ebab9d44c07,0x88b51101d5555eafa0,0xefa957defa5efb4a83,0x55ce05b573a89d2a45,0xfa21ec4c61367cfce4,0x3a3239eddb113a3efe,0xf68c4c9abe7e7f3a3f,0x2cfdf520eaaa2739bd,0x19887d1219a69edd8d,0xc4f788b71319889f10,0xc66f8c74cfd4cd9f67,0xfbe88b51b1988b1103,0x788b913099f719a0c,0x884aeae454ae9f7a1e,0x57574908a1100843f8,0x24abd0495722575722,0x1d45a9a854fdf41d0,0x58467e3f629806ed22,0xffad1643c232ca7846,0x932c233f1fc14d0967,0x3e3dbcb31e726594f3,0x9e5370ad009ce03cb6,0x105c5a3f0084f2ce14,0xa99f72cc79e108bb1b,0xcb2bc5a3faa64e4f65,0x3e59c2c29b36665a89,0xe768cfc7e615a44039,0x3aa7cb579e111610ac,0xd7467e3f239235117a,0x784c0f3ce48b09cdb5,0x8793999e78601dfa1e,0x6f0f33989cf4fbd1a4,0x3d0e607b93f3c27281,0xa55fe784dcc43a7c67,0x934c5789e2380afe05,0x939f9e1ac152693c26,0x1c4e7a7de8d24399cf,0x439a7dd0474f3ebcf0,0x2fc40165984d2699cf,0x3d782d26af3c07d0c2,0xf9e0380af305c90ee5,0xc26934c57d782d2af4,0x90f273f3c3584d2683,0x2de1e673139e9f7a34,0x9f7411d3cf53c27ef0,0x1b9661349a673d0e6,0x69303f9e03e86117e2,0x648f710d00b729ebc1,0xc623b0cd13c03082c8,0x42380af605fa0f0d98,0x49b315e9f11ed6015f,0xc43bf23cf0c47b8f15,0x3ee93002cc57c8a733,0xe9ebd18ebc133c673d,0x324e4e113c61bc57e9,0x1b9601b4f90e7a08e4,0xa86b3c473786118220,0xaf305e1e43b94fe23,0xc36934c57c82dcf39c,0x1c43508e02bd817e83,0xc27b8f1549b315e9f1,0x1662be45391e23cf0,0xf078791e139e9f7498,0x9cc078c378affbfde9,0x369f21cf411c8649c,0x788e6f0c230440372c,0x57c9e1b729f84750d6,0xf11cc6015e40b8787a,0xefd26cc5789e23c0af,0x9a5dfa7c353bf809f8,0x718c80aa1b23c664f3,0xe2381e0a6784ee7786,0x394f]) (by decide+kernel)
def stopd8_17:=stops 52 [0x78af1478bf102514be,0xe17e289397e8047f00,0xe3ce917e009395e49c,0xb8fe3ccdb97e3cc417,0xfc50f32fc79a012fcd,0x91fc79d5f2fd9b8f32,0x1fc06ea477fedc5fb3,0xf8addc57987dc5fd61,0xadc20ff17fb8bfac63,0xfe0056e3bc06e10778,0xbc05672bd56e2beb28,0xb8ef01b941de0026e3,0x70c33c06e88778c101,0x8ffa1917ad87397c03,0x6c57b2a45ed6b1feb4,0x4be6440cbdada3f8ad,0x806cb0ef58c8bd6c2c,0x2f5788fe5cc7f6763f,0xd8bf97c01b083bd908,0xd8dd95e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 1348 1119 [0x3619ba0c198c00a41b,0x2f91e320782d78c840,0xf4f284be8722129c91,0xf279a2915211d8e6a5,0x2ba18e453f43dd3fe,0x46baf01ce8a818f62b,0x3c17c96da35d243fbd,0x8960fb525977786efd,0xbe6f83b37dc9b4497d,0x4dbf20df73926feba9,0xedb6a5ead30df125f,0xcbcb89efdd2f2e85bf,0x1bf0ed974da64bc3c3,0x99730dfa65d36892e6,0x6d71597974db2e05a,0xf504a830fdd05d4175,0xed27769810d8f15625,0x8887943a250eddbb65,0xdd26876d26fbf441a4,0x5412222d4868b8070e,0x6b02e92812e44443a8,0xaba5e5c34ca936a5d2,0x2a21c4953ef812892f,0x992fbfef9a6901e792,0x84875de1dbd1a10d4b,0x6ba8f21c89797b75d0,0xea1b2f92b8d3580db4,0xd8979fb42575d77876,0xf086887725a9722221,0x667bb76e8224bdbb6e,0x469add981d93b80889,0xd8e68b48936804c724,0xe4469addb176e1116f,0xa10969101680405b52,0xdff7dd750b5097311e,0x6da748b52584b906ff,0xd46a3ba344f3c1542b,0x92221d894392d83c95,0x4249aaec8d2099d91a,0x5d8524a730cd408c36,0xfbf440ed254688aa48,0xda0e04a0397e5ffbc6,0x7be9e68b8f3c872968,0x3a4267be84a072c4b2,0xa9ca06ff1c88427244,0xe27be9e68a48722239,0xc8772543981cb1e780,0x64391e32e792c86af3,0xcbcb804937567b3e9c,0xc8f7ecf67d1286e841,0x797b7dd9ad208367b3,0x6bab3b37cdfbffbff9,0x7d9a698d36821d72e7,0x109a12d4b9151a42b4,0xd1100ecd9a65f5d5ce,0xade69965e5c1da5da0,0x1dd9c884c73eecc6b4,0x7c806605a923392234,0xe56da41012e45eb69f,0xfc5a6db4fbf36dc837,0x986fd32e9b5837e07b,0xab4d56d793699efc96,0xe21bf01981efb16f3b,0xd5a273efa5efa41012,0x96d1bf2fcbff79d4cb,0xf420ca82c178330dfe,0xd721012fbceb1e121a,0x7412352156ac454890,0x3a2f1798c1f7610ab5,0xe9d0858779e489426a,0x5b48882619a6baed33,0x184269963f8ff9f312,0x259e10b08f0dbf7f73,0x5024e3d42b66357bef,0xd28f12da2af5107de3,0x39d6d497a3f22b7f6f,0x635be11d208d084021,0xf01dd0b5d6db402f76,0xf3bad6ad2af5ac8f23,0xd255ae9fbd69e68ab5,0xef3aef3979e48b9d15,0x794e595d77de4f2ebb,0xa5acf0800b969083e6,0x584a5e131cc42d3c96,0xa4784c584243cf25b8,0xc5842725e9e03b8584,0x3c05e4b70b0a64784,0x780e478461a4103f9e,0xc5e784613564130d3e,0x3ca610f841b2dc03b9,0x365c9e4391e1284d8f,0x2a2de6f00d077e708c,0x400b1e794c8f08c340,0x3e0583229d73e0580e,0x4a9212d450796b29d7,0x4a1868d4252002272a,0x1ac76b0810f812e7fa,0x1d89620ad63085da6d,0x302c92ab3055286004,0x99b3a97ded741108,0xd36209d1e0a4233015,0xc14f9e4884e60940e7,0xe751633c941da6d5cf,0x53e794f9f34db6d49a,0xb31cc343981cb14c83,0x79e321d0d27968de3a,0x79e688436cd7f0a70,0x72a5bdc61b45c780e0,0x932610a84c730d0e60,0x7d7afc10989931085d,0xc9904221104e378c00,0x8c0790832664930764,0x107d4f29900ce5e5c8,0x29c8cfe784e04322d2,0x384a0be784e04333cf]) (by decide+kernel)
def stopd8_18:=stops 52 [0x84397cc8c897b5bc7f,0xffb4d851ff69917ad,0xb0a2c7fb22c5eda6c7,0x17ee5d917ed8e163fd,0x22fd93992ffb0ffd99,0x22fe8322fd91c2fc53,0x2bd90852fc0322bc03,0x595712f5cbb22f5906,0x1732f7b322f595732f,0x2f590cb2f593992f59,0x2f68322f591c2f4532,0xb590852f40322b4032,0x899c2f451132f59062,0x32b401132f681132f4,0x89862b4898852f4011,0xb65c5f5751fdb2a2bc,0x5c77001225b801225f,0xda31de01b043bc036,0x8cf00244a700244af0,0x28d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 1522 1149 [0xd05013a032c4f29e01,0x960c0165802d1e1202,0x196e3c2378010fce10,0x8b0c580183cf2991e1,0xd653af55abc45343c1,0x34f883431618b63cf2,0xd91bbf39a7c936bc47,0xbfe337de264fdeb185,0x66fbc4c9fbd6b788c6,0x96231b7fda6303b227,0x43ef04221a42be10a,0x5862e4f3ca7ef043ef,0x8bc6f9be84b5e5250c,0xb7bd630bb314bf2f84,0xad6f18a5e5ebdff83e,0xd101cf96b4c60776f7,0x9884a7349392c02639,0x49006bbbb915162233,0xee69b6b1a6dac44873,0x69a4eeef2d8a6473f4,0xf39f02df2bbbb80686,0xf2234db11bcf292358,0x7922231f44273a2339,0x334a3e93402e48d22e,0x50e87ff83f3b9a6a48,0xe5d1093fc3c3c3a296,0xa8d02c92e7ddddead2,0x1a4139cc82e2987e30,0x3b6b91084f3922429d,0x8bae442a3997e5fc26,0xf017bd2728e8f2eedd,0x34d490429234d4906e,0xfda473e154a441f842,0xe8f4ef1d8b70a5e5f7,0x11c0f186d7855c9848,0x2c88c4703c61a926,0x6c3bd7573b8b088e21,0x539a07926d044f505c,0x9e37d04d0f3c91279d,0x961f78c940f24da378,0xe644acd9881f788bde,0xb9769e525cf36798e9,0x9834f95e69114f66bb,0x63d853ca4938f494b2,0x6cc30a7c19a4453d9a,0xa59a6500bde231e926,0x337c25a5cba2f06441,0x63e39054688100d4f8,0xf03e224252090e75e1,0x6e3b353cd171e5b1d0,0xa69b414f344873a674,0x98055ca4a0f25b8484,0x282c0785ea20a7c263,0xcb11e1186905e794dc,0x525bcde01a1f9c2a3,0x9491ac79cf91e11868,0x31f44273008d348de7,0xe93402e48d22e79222,0x8f83f3b9a6a48334a3,0xf87c3a2cff3f0e8089,0xb9693432a2c2011310,0x106d153f3ca7cf9a6c,0x98e61a1cc0e54b79,0x83f505cf9120f6014b,0xc233991ba7846f37a4,0xaf075e975e2af10123,0x862f4f2c61bc3e6732,0x25e79ca1cebca730c5,0x3ce51d1c5de4718be5,0x9423688303c2e7922d,0x8b039b3c2379bd241f,0xc2f399091d1c9de491,0xa41744a23a7c40bc3,0xbbe7922360f31e447c,0x303c69a6f4fa8de46e,0x80f0b1640784e53cc,0xe1ff406fa66e1bd3e2,0xdebbe7922e7cc7f783,0xf784c791330fde0c9d,0x805e0c8834b349bc02,0xf1e0236bc1d78300a5,0x1c4f0dfa119cf0f0b1,0x99a4bdf3c9139ca14f,0x31e79cf9e19c2ae6cd,0x5241fa8260d0173c91,0x71e1bce40f0b4f1908,0xf4781911f0290581e1,0x80f0b16103c2728798,0xf0ffa096a9dc953e20,0x2f780e6cc7af15fbc1,0x6af4260de0c8569940,0x1576050948f0b8f195,0xc223d214cf189e1578,0xbbf180f4bbf1ef607a,0xca64149e77bc079e10,0xc21b3950843ff13cf3,0x414c0e68f3ca6e1614,0x6915394b594ebd56af,0xbca6278467c4f04345,0x164920cd0a7c131600,0x389e58467e0b33ecfe,0xcfa0cd3e24f84f2c06,0x922f43ab4cb1fbef28,0xe3e89d7538e1fa9de7,0x9a687ad6276e7922c7,0xa7f0fc181e00abc872,0x103f9a63264f0f25d4,0x7922a274e904e678cd,0xe02a2795e4c9875ebe,0xe5692683dd1371ed20,0x3e309fbd44fde264d3,0x15043b5806ffef241d,0xc3b580f2425af5f3c9,0xd869d22d3446253264,0xdef5bde30287ddacdb,0x7b40bc04a9f196f7aa,0xc2100b5009c410689c,0xda11bbd0a678d02031,0x9fd080a7ef1322264e,0x67c3220c90b1128ce9,0xed0c79a23029a71d9f,0x89d88b9e40ac8998e8,0x83220c467ef72053f7,0xda0cc4f27c6734c7ef,0x7c9955fa503deefc93,0x9ef7d7a8d62ed8f19a,0x111]) (by decide+kernel)
def stopd8_19:=stops 52 [0xa5bb64ae5f006c30cf,0x3ee244bbaee3f89110,0x5a15ed14489767dc7b,0x52fc7a962f5a38fe24,0xc00f52fc7a9c2fc50f,0x62bc7a8852fc00f52b,0xe4f17e48ce1e3ec7a8,0x17f5ec7f0048cf1df5,0x5f4f17e48e417648cb,0x804fe78ef4fe70f1f7,0x17e01c1e39c0383c77,0xfee0a697ee0417ee29,0x2fc5382fdc162fca68,0x29c0382dc0382bc038,0x1cd9e39dc0852dc038,0x1e3bce79e2febf8fe0,0xe3bff1e2fda48fe03a,0xbcc39e2fec08fe0291,0x8bf3c5fd831fc569e2,0x9041e3fc5083c7f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 1301 590 [0x9c50213d81065e43c2,0x9591f2b03c25447c24,0xe1e05312da247849f0,0x3c212a62279e5323c1,0xcf3ca78f8fc138ce9f,0x1ba10443702a3c87a3,0xf29baac04bd2c47846,0x1b384259c6d8153f3c,0xf1c65331de1ff84a1,0x3e53b6d009c5a5934c,0xe109691b70465a0f09,0x4203cb0be2fd164b3e,0x3d58817243b852794c,0x598e625bc6417279e0,0x84b5e905e9e79648ae,0x5cbf2f8b97c016e4be,0x97c847a17d0ba97e8,0x82389711162ea5d22c,0x7a16e9797165e5c816,0x7c11c4b98fa5d22c09,0xcba45cbb08f52e00bb,0x513c1ab1b648bc09cb,0x9016207ce5303d46a5,0xadb478aa79992f840f,0xafa544b78d2aea55d4,0xb888bd154abcb4aa7c,0x988e25d47de172e2c4,0x5e479f312ee32cbcf9,0x105906896109806fc2,0x5d896a5d22e00757de,0x8c178784d523c0fa5e,0xdba49c47a7e5334db5,0x7af517a82ae4c97f5b,0x6c024bcf1910b308c9,0xa19fe42a3692033f80,0x1b0396156080cfee23,0x497bc4422b44c2b215,0x87390d4790fe209d3e,0xc9f282c8f1940d40d,0x4f006f006b2ce33560,0x946224b019e82c464,0x7f09c47204e9701e1b,0xfd26c8e68da79225f2,0x27352fa79425f339a4,0xfd6f6e9e48271394da,0x681c992f5eb39a2325,0x9b4f9369110adbdbdb,0xbc07202a9e58564e4d,0x89e48b215f513f88e6,0x27715015d34fd1094f,0xc61398ae9b102d097a,0x47915515d4f202e457,0x1fde309c0f402cc568,0x80e25ec459002d0222,0x25f44590a01245a24f,0xa03a82812e44443c04,0xa61c097a2709f094a2,0x897f126997d5dcf342,0x2640b42f827d0074cb,0x44d26d32e61389811a,0x730d898313756e917,0xa86982db46ba8f21c0,0x6261445b868a2c96f0,0x9416c73130e2a73b71,0xb53ca601baf5adeb7,0xd04129c40a641b13c2,0x450e6162c4c28cbf2f,0x39131222ca85804c72,0x90d84a91211e8e4420,0x26cd9b6276264138be,0xef582c5f7a1cdfbc6c,0x389e129f49284e453f,0xdbf99d9fc413b36661,0xfd3e0106dd1a542558,0x1b722555129f555374,0xff91098d122f11098b,0xbab4fd3fcf2442c5d7,0xaaa261c6dd5544bf8c,0x5f784c78aaa896f136,0x7c58b13122548e44cd,0x7bc2c8b9e48b9e69fa,0xfd7924e957009ebc01,0x9109911a669266cd34,0x3d5e1b095a3ef84c98,0xc34788e9f1b4fb0471,0xc55f79827f798369a7,0x2a2a982c36f8d2a12b,0xa232727132e26fde13,0x260c45897d15458ba6,0x572757de13322a9b36,0x9f4a3899b1f7844757,0xb899d1009c26fdea7e,0x6cda9e10df84cf8aba,0x2384b11009c4108fbc,0x554f0821190d91e79e,0xde309fd20b315a11f8,0x1e32e780e818cf3c17,0x43a4591cd0b4f24439,0x8ec72043d72e0399cd,0xf2013b6d4aa6308a90,0x734aa79009e9cd0b4,0x5e4447001c4d08fbc,0x7f4278787366ea1c0f,0x21d8271346320bf3c2,0x5a039849873646d422,0x8c492aa80e269449a0,0xe890b49104dce4aa26,0x3f44269468a95e084b,0xe95009007134e3ef15,0x53e20b23cf09f26744,0xca7e4160784f84c368,0x1e0e442139221d26c,0xa79a2921c88807639d,0xe073279e03b8cf194f,0x1e43710e9f194fa00,0xeb0f4e321c8f19c3cf,0x80ea11b979700930fa,0xf905ef15130089d157,0xe7f9797d5ce14598c9,0x523cf212cc65f97f3f,0xff3cb9cef7798cef13,0x679b52f52]) (by decide+kernel)
def stopd8_20:=stops 52 [0x3fc5163c7f801078ef,0xc879e2f5798fe70b1e,0xf1de0051e3fc539e2b,0x243c778a0c78ef0028,0xc3c7daa3c57af51fc0,0xe24cf17e7241e3ee81,0x878ee00b8f1dd10f17,0x201e3bc0043c77809,0x67802878cf0110f1de,0x29e2bcd69e2fc01e18,0x525f929105ea531fec,0xf8025257929385f8a2,0xaa94cbfb0e3f9d5105,0x68ff62c7f3ab6249f3,0x77d8f1fc568d72bec,0xaa1ae57d911fc00d71,0x3bc0041ae778069657,0xcbf0035c619e006ba8,0x32618af0064caf0064,0x3cb17e73c416e4ac7f,0x1ce8fe7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 1485 1207 [0xab9c4130cd4aa63255,0x69f2025c4bf8cbcbeb,0x203aaa84352e44c03a,0xd173e626ac40272ec6,0x2cbcb89a912555274a,0x6f50b3193f07135a35,0x1adfc1091793f162cc,0xeffc1f5a6a17e37e23,0x9dc972e466cff87d5,0xc11d32e9b4201b348f,0xda653e0788e84b429f,0x679e03914f882e4874,0x62fde48b4da653f25b,0x96853e20b7082fde1,0x8e99763c4796a3411d,0xe5cef0b169f194fd78,0x11fdeb6d2972d3fb44,0x42c020cc6c963b6d21,0xa5a8e4e44213913122,0x9113135222109af100,0x48b2119fbdaed4919c,0x88e2111c802cc6c963,0x72446732cc756f3cb,0x598d924605a2155b,0x17bc100821e39a16e,0x203a44021362252c46,0x3503649472203901d2,0x1384c36853ec0b0d1b,0xf11d32e8788f2bc68,0xc1d78d5eab526cca7c,0xce33ca53faebef5127,0x98ea5e578fd66ce8ab,0x58bafff22f109e3094,0x5e131e44cd3e025c88,0x58b3fe7fc4f214f805,0x55ac10b318ffdb6a48,0x56a02e568eada3fe81,0xa79a169273a85db698,0xff9ffc9c8b318ffdb6,0x4795630879e44b53c9,0x16637adb6b93fe7fcc,0xf29c75c98cd22c8e40,0xca6d139f5a13426b08,0x22d3e139611eb9af09,0xa10d0556b9c9166379,0x90479463111ebc611,0x444c58d1e7255b7de0,0xbd8a88afeb15b3c265,0x55ebceba26c444d78d,0x8d163d8e4792ea53fa,0xc4d98818f6784cb889,0xbcf245cf34ae45e531,0x263c899d79d744d58a,0x44988a81e4b3311ebc,0x4fd44ebcaf57a7c26d,0x991131e3e178bcc626,0x4aa203abc0f18def09,0x9d3a01393e3264f1cd,0x6ad03a65d7af9e48a8,0x6df78212793c3ef132,0x2c5d5a9f24a8598deb,0x817274727342d3cb9c,0x91c93c9e1261039f78,0x9cfbc223fbc272cd9,0xaf8020cc6f5b6b9c9f,0xc822610f04266c4bd5,0xe40bdea293a3a2c7e3,0xaf07ea96bd52fbd6db,0x267444c88fbc9c7d33,0x747efbd4f09ae99a7c,0x13c9d6a3352a3aaff2,0xd68cb8fc7b3678ff33,0xf90d69f298f4f80944,0x5783af2baf275a1e2b,0xf84cf889931f793cd1,0x2ba95180ae1e078424,0x729f103d3e7922e7d4,0xc20b31bd6dbaf5a7c0,0x2235847936383900ab,0xcf09c364048a447039,0x4bcf345243b84e794d,0x1cc1e43a9287dbedf2,0x96087302c4b97da128,0x73a1362530da2221e4,0xc42c39625136e284a0,0xdfe7937cdf608837,0x543901efd2445bf839,0xe26e46d108d34a8201,0xeffdf80461bf908c37,0x4adb58c7ae52403be5,0x8226ec68397dd053ca,0x1089b71303863d12fa,0x9402f7d039525137a2,0xc055e4aa17a26fc58,0xf3125a71012d0401a9,0x4365f2573b02c3c874,0x40921919a498970f09,0xf093cc8972fbf7d025,0x424bcf9ca079e156b2,0xf2581ac3c3c80d6478,0x23c230292f3c076080,0x95cec0983524279e13,0x21e780f41484c8f0a0,0x33079e03c86e0991e1,0x165f669a634da091e,0x2136e21098c926c4b,0xee1265a24bb4160a5d,0x791386fdcef08d2af7,0x8d5a683c230dfd1e10,0xffde778f0bdfd084dc,0x8fac798e44a78ccbf2,0xa4adb44e08db4844dd,0x2fbce812e456e1ad3c,0x9c31635805ef01c81,0x226ec4d4855ab103ff,0x2f318226f442156ae8,0xb0ef3c91284d4745e,0xd2220989c5134d11da,0xcc6109a6522e7cc496,0x23c2f092b1ce1f7dfd,0x31d084df8d12b4956b,0x950275df7b991e109c,0x50bab57346ae583116,0x3205ac1b0b086139ab,0xa726373cd869154f28,0x24328e8f2180f15c0c,0x7e79e78ca1c81e5bcf,0x9f0ce4a079e3acf3c2,0xf7221ccf3c660f21c2,0xa4d30c613e01be2194,0x40f084dc311cebce7b,0x332ca6793e79e184e,0x7bc1e]) (by decide+kernel)
def stopd8_21:=stops 52 [0xd0bb00a04af50258af,0x802be5f80e858ef17f,0x4186f8029d0df2be3f,0x1d1a1de03a2e3bc07,0xd0ef0057caf73a00af,0xa7433c07450778009,0xa8ff64c7f01d0619e0,0x2bc00e72fc73882f6c,0x4283f473862bc00e7,0xbd2fc027b2bdcf8ffa,0x2bc068186f9bd1fc01,0x340c33c039f2bc01bd,0x8f105ed991fecb8fe0,0xc578031e578031e5f9,0x5ffe1c5ffe105b98f0,0x3f80fc5380fc5bfe2c,0x15e4ac715f66c7f37e,0x4ac315e009595e4acb,0x917e6269083e5a68fe,0x3a91de82]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 1316 1232 [0x603cf3c6580c0690d,0xbe79e18c47da9f5b6c,0xc19cf21fde719a354d,0xd10de10991e5381e1a,0xee413919a0a7dd2612,0xc8bde69968d619af11,0xbae87c80eb1ad06264,0x75d41902de0ceba4c5,0x8f0c92742e8ce89c71,0x8f23cf19411fc648d4,0x790cd4be99a9798cd1,0x47284a478cd4be99a9,0x5eb4f3ef21cd00f2cb,0xff289c71753cfbc9e7,0x6308a901cd8e4ce698,0x9009f3e72013b6d4aa,0x7d93ca41cbf2ffde13,0xe109db6a553184579c,0x9009918f4f2223d734,0x1c4e48fbc0734aa7,0x40f2a079c3738fb279,0x91e325e05ac79e184e,0xa9ab9a37bc1e033af5,0x4e48f2ee8cd4bc8f0c,0xd139626336c9e184e4,0x354350be8c2f17b84d,0x2fa724d11934d318d,0xe21bc213e6ad26d0c9,0xcf3e624b5ef4e49b5e,0x35866bc47b904e95f3,0x67c660f31fcd584c6a,0x978f1997cbd9665f2f,0xa4e484f3997cbdcf39,0x57cd0e55ab139635cf,0xa816bcf0b989c80cf3,0x96479e5a42f51068f0,0xe10e90f233f9e1301,0x8b11e1082f841fa139,0xad4556a2a568a95308,0xa88055020250f0f00a,0x2a9241980161ca134d,0x561e212aa912aac852,0x2cb238c55ce915b09c,0xf4252c8111e0488867,0x27345c27a7cf09c943,0x84a7309a0c9101ce82,0x789ea0a0e3036b5157,0xabc97de484c7292878,0x392151cc06888f01e3,0x8eaf254fad631ce4b4,0xaeaa4ebbe97bef212d,0xcf1c405d752175db13,0xcf175d96521d485075,0x48442b58885409f289,0x96bcf1ca05ce97c955,0x68a0a72ca812426394,0x97bc92d7ae823252a9,0x809482f7924273c5d4,0xaa212aa912aad38054,0x728adceb15804aaa4a,0x513a2242b4ca62b93c,0xf192a0e315aaad157a,0x5a7caaa6394561e1fe,0x8f0bde215cb2d8eaf1,0x59108ac42565e100ac,0xb2a4bd44274478201,0x17a883478540ba7846,0x919fcf080174f3ca72,0x590f3cf09c87b5ac87,0x6a2ab5152b454a9844,0xc8584202c411a68855,0xaac8522a9241981661,0x92aa0442aa12aa912,0x80f2c44633b48e315c,0x862f3c222d5e129640,0xa08733cf19a3c2614f,0x6eba9a4184e9898d49,0x984ea89a818d36c652,0x3483110e67313ae3e4,0x1a02683346a6ffd26a,0x4c8e75e4984ec89a8,0x2134a24c8b17b34870,0x613aa2698e00899132,0x4d34c69a6309d9134c,0x49066131c1099e3906,0x1b313ba244276c699a,0x2784484ef8a04634bd,0x3227944c278c4c7004,0xd2244279c4066181c8,0x101e10990e009b313,0x1903d681e13ae3e31c,0x4fa5940f18cfc478e4,0xf3c759e784fde0f0f,0x344f58896b9e43b9cc,0x163989d7134d72d43c,0xd8784d00a9e0840f38,0xf887004d0e75e539a4,0x103daf8c7188f203ca,0x3da3e33c718ca7c69a,0xd004cf24a596472651,0xa878e53cf09a5d4101,0x761d5e084d4bbc2664,0x9ce627b47d838cf3c0,0xc443a1e53990f879e1,0x4f78a4d57d184e98a4,0x944f58d1a2f17a4dd4,0xb44368346806421cc,0x4c6109a6dea3341319,0xf4613aa201936a4da8,0xf1174d344eb8f8d355,0x370675d6db69d20389,0x39ca9]) (by decide+kernel)
def stopd8_22:=stops 52 [0xe3f8012e5f80a458ef,0xc014a46f80a418e712,0xb95e6fc015e0290c37,0xa4d0ef00ba91de004,0x9e029283bc004a4778,0xb23f80a430cf005291,0x5f66a418eb4b218af4,0x810c57003025700302,0xc578022a578022a5f9,0x22a570022a5f1150,0x8653802865b9150c57,0x4bf00e8caf7423f802,0x35461be5847f0058,0x30cf00584af74200af,0xfe4447fb3a3f801aa,0x2bcc3962fcc38e2fd4,0x57841fc56962bc568e,0x4657da115a578adb3e,0xad08578adb4a578adb,0x63fa02065b8ad50578,75]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 1445 1260 [0xd36834e309816a4346,0xf3e8c1a4c213a19084,0x1913ea227cc4daf1a6,0xfb275df4bde69968d5,0x1325db7ceba4c9d74c,0x49b439d74d33ae89f3,0x27e454744fb8a0ed0e,0x4c9d38026cc4fd8d3a,0x634da7200e21132644,0xa689f11352e498d34c,0x99b3af3c701cc4fa89,0x13fa201a9e683a99a4,0xc69de4bac26cd9d781,0xcd3298e402c780e27d,0x259fbe9986232033e7,0xea59fbc96624a967ef,0x4121281e32e3313f22,0xf2483e88349100f2cb,0xec5d497bc92d7ad25e,0x901cd82439d1300e27,0xc7004079503c8118de,0x390640f6a0784ff8f8,0xb23c63313da3e77bde,0x31a7b8fde0f0f4fb5e,0x3a212a280448957402,0xc65febfd2e00850189,0x140e2ea5c936a28144,0x53c700c8a0b1141226,0x9ccd9a48866108a0d1,0x44488507880cc4fb8b,0xa95490a131b6926628,0x7e88349513a571f1c8,0x4f02501cbf2ffde2f,0x95450a892552676490,0x7d913d75274e309b9c,0xa9fa20e8a95319904c,0x274a8048038a031f78,0x22f49b534c6109933a,0x27fc7c69aafa306019,0xa9b4e901c5038ba69a,0xfa9a6d1b9ab49b8335,0xc4975d4da7184e8d5e,0xf460d26109a5922e7c,0x8a0b1141226d78d379,0xca8cf9ab098d46a8c,0xf1a67e619fbc0661a,0xcdcf0a5a3c64cf198a,0x7a883c020cc2e50266,0xabe6412b2f085088d1,0xf87101f09f31080679,0x4fe887072814bb0f01,0xc4fe8ba8203ac35c94,0x29741e0398e2020784,0x780e86b81375be5b63,0x3c0c1e63c1a80ca5d0,0x85c6096a9d895cf354,0x4d6c57e63cb287c3e2,0x7ad819450c890ae596,0xa54ce48b27c65ce50a,0x9cd5a85d5ab9a56b9,0xd5ab9a56b9a54ce40b,0x7801635302423d5a85,0xbcf2aab27322a9e50c,0xbcf2aab272a2aa72aa,0x48572cb26a62b872aa,0x5abce54b21ca1e079e,0xaf34123502c479e72a,0xc091cdac2c5dac10aa,0x6c6096a9d895cf3533,0xcaa46a02b2cacece28,0x242b965935a1589cab,0x19739429eb6065143a,0xc10aaaf34123502c9f,0x2b9e6ba050d44e6c2e,0x50159450f8a92d53e1,0x1a98ad0d44e55e5523,0x3502d28a211215cb2e,0xc79a89e044e40f0962,0xb7bc1e1fe02523c44a,0x8f02623c29f5048d40,0x7bef31291e92573cd4,0x2ebb616ebaaf2ebbe9,0xb287baea65735a2d60,0x8c5d7659487400b1ac,0xc954e6d6162c4b4a28,0x1e1e28944894cf35a3,0xc8a271ae521d35325e,0xd72285c493289c87f3,0xfae450f8a79a9450d8,0xfbc9975eb4f3ef2790,0x63fc7f6298a2317532,0x788d405480958e4c9,0x281e6a278ac4e40f2a,0xde0f0ff00ad3e51589,0x9579754e55579e4457,0x91115a12d1a91e2b03,0xae5954d4c9787878a2,0x5c8a2d103994515890,0x2072286448057e721f,0x391442227202b143a,0xf9f39145635cfab90f,0xd3cf29caa72956072a,0x359e784e467f3c2005,0x21f7f7a3490f273f3c,0xd1e43912a4064891cd,0x9ba13d3e339e84a07b,0x20bc077d8c902f00c6,0x3dc031a6b84f3188e6,0x88e627b90cf31ac072,0xcc457a45f46c3c8731,0x3490ee4a873005ea79,0x9abf1589cf0029f7a,0xd8790ee4a87303df0f,0x17c86f12c8af48be8,0x4f345243a4262bd094,0x33c269f7c1fc0713df,0xf3c0749a67be873039,0x381e784ac82628bc48,0xf01c4a7d3cd1490f20,0x134f8ca7d007039b3c,0x1e113f09a85c03d052,0x85622bd22fa361e439,0x749a62bd0e600be037,0xb0fab7a12fbfbd1a48,0x8ce7a1cc0f7b3c26a2,0x9e4a01a206d83c874f,0x4aaf57a12baebbcce8,0xdfec065a1e79612de2,0xd3e22dbfc51988a311,0x1e534f936af114]) (by decide+kernel)
def stopd8_23:=stops 52 [0xc4bf16290bf142c4bf,0xf002c4bf16320bfa02,0x4b4bf16218af002c4a,0xc02c4873805890f714,0xff905dda71fd212d2f,0xb0ff47a3fac17a5e9,0x16043f402c987fc20,0x61be009695eb0217a,0x2c9877c200b0ef00b,0x415e01015e016043b4,0xb6ea20bb00b0619e01,0x64bf4d2264beb5220b,0x264ef312264bf17e2,0x8506779175065f001,0x2e5f917905fdab1fc0,0xd9170c578022e57802,0x5f8bf30a5f8bf74a5,0x2552fc5f88907d8bf5,0x2ec5f962fc5f8e2fc4,0x98950a5da551fc5fc8,0x353105f189505f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 1643 1304 [0xf4fc3b6b900929fc86,0x4097c8926a241977dd,0x8055cd127900bdf58e,0x876f0cfbe858373fcf,0x33c49065df77c0678,0xbeeffbe80465a43084,0xabda202c9301ea0cb,0xdf6854f21fa9e44e73,0x894c0e402665b9fe7f,0x7d039081ca9299ca12,0xbc9568df5d5ce22c1f,0x9689d36f79360852af,0x4454a48ebd37373180,0x7bef21f7da0c84f9ff,0xa957965239c00d1b91,0x1d2bea544374f34522,0x43f7d49bd15188a456,0x99402f7d0393150ec5,0xa2d2ca91e055d5c856,0x649bd151aca621ba79,0xcc7b806f9127ee159,0x37bfb98c2a5900df1,0x4206ae72864b2937f,0x1d2257ff7ff53c697,0xf46ad40718c8601802,0xd065df4b36da63017f,0x6aa2310c9d5ce4f860,0x40c27203a4480748b8,0x1219b44327573b4643,0xf710d5ef4e1a0c814f,0xd8b23205ff9100cf1a,0x10e02ce329bff40d6e,0x81e78e23c08040784b,0xd6a924dbde0f0ff312,0x4a97212f0e13541c90,0xe458787b592131d5e,0x7cd54950d74961e1d,0xd6335486a88f0099ad,0xe3cd60f25e79b5b9e6,0x2f6a78c4943c3c3a25,0x78d9bf78dd583b0656,0x9cbcb9330fbc4f476f,0x4baaafa1090610f949,0x8d9bf78dd9d76c4a95,0x8c3efb6b13322727f7,0x1d739db13b75d54ad,0xd745e60bbba740352b,0x56ac40d3b4175d1799,0x5d96521da0d1a207de,0xc68787161e1ed69437,0x31ae4b0f0f4af178bc,0x4c3212a558600685e9,0xbc10d7b00a8afa3509,0x139e0053ef46f7940f,0x1f5cff7f731bd57e2b,0x25af01ee2040f20131,0x4e59400f0e5303fdea,0xf025276ea128787951,0xc9725c94a52cbccbb0,0xef255eb125487f3e65,0xaaa9101cd32ebd6957,0xa812aa8858ed2ad571,0xcab0440ff0c955434a,0xfc4229232555f78302,0xc7fd133b5924cd9803,0x5c20d52a08041e443f,0x568955682b58354805,0xd557de76d654824ba9,0x2aeaaa86aaa4cd254c,0x4ab23ed5a578bc5e63,0xd26769597e5faaaedd,0x5ea2b0d5d052af178b,0xd5e2322f33a01bdda5,0x46aca1b8afc62b4caa,0x5a578bc5e635a95759,0x5faacedd2755548355,0x6350bed4abdcf1597e,0xd7e6b019b4d698d6da,0xb5e2af4a189ac3c3c3,0x45097dfde8d5e57ef2,0xcff7f731bd21590032,0x80f7115a7c82b311f5,0x8781fef10ad32a55d7,0xab3092aeb58d2ac356,0x95a4b9e699532015ab,0xda43d2ad1d90ac3c3e,0xf659e4b92015d724f,0xead5fa958bb5752ab,0x21d0f3c67cf01d0349,0xd705335af01d361359,0xd43a4daf3534d40530,0x4ff3cf19d21ccc0a1,0x139d4bd73abbddee71,0xddf44843a4c9221922,0x72018849722339d13b,0xfaf898fe79139d4bd,0x4e67350d4688efa301,0xca49d157346027e34f,0x41128cbcbeba9a9373,0x129c3c3eb9866d6b18,0xa618407555b58c3255,0xd17750fce9eb988c9,0x24e95f3cf19821ed64,0x60c614b9aa855108dd,0x88c9b462080a7b76cd,0xb24c00ba79e58a9eb9,0xf94d3e4dabc4534f88,0x643201362c9e43f53c,0x5a8c472a538394b29a,0xdbde4d82149bde60c4,0x3914e43684c8a7a274,0x321d1bd61a4552ae85,0xaba94f6af0c1e0a81e,0xe79e32e588a703cb2b,0x74f9e439060dcc4399,0xdfabbddee7204f23ca,0xeefa3690e4539a1bbd,0xbbc03210e25391efdd,0x74b244073f7fefed77,0xa6319ce8cef77d1a88,0x5427a5d46d3bc02626,0x1ae7042a32803d7bfb,0x79914e41a93184c435,0xd1b46f7fefd827d53a,0xdee7604f419409e053,0x5386ef7780649babbd,0x4a723dfbbddf4649ba,0x19af7e01926806421c,0x94e47bf77bbe8d8136,0xe26a8392689ad16ba8,0x90e33990e401d2e309,0x3526493a2af279e8e0,0x9f2ca9f0787a7dc38d,0x87000e9f1991f92e30,0x766621d3ef1c832078,0xe794ea4398690980e2,0xc714993ee2ecc2789,0xe4f4d3f3c81cc06388,0xe67390d46d18c870c9,0x311afb86af7a34b4f4,0x78c81afe0c83ba35a9,0x494e66bfa]) (by decide+kernel)
def stopd8_24:=stops 52 [0x20bdb5e20bfb5a20be,0xf6e620bb6e220bb14a,0x22614af4020b74020b,0x791150578010614ef2,0x222579112c579111c5,0x5784105e9110c5780,0xc2282f40085077ba75,0xa827d05a82fce6a82f,0x2fc5282fd32a827c90,0xe007083bc3282bd228,0x73801420f70020b1d,0xbdb663fdb11fc00a1,0xfebdc7f4e220b73862,0x3fdb71fc5e882f6da8,0x4c107fc20020ffb72,0xe7011841fa002083f4,0xc37c014106f800c20,0xb841de005c95e004,0x3bc0086877c20020ef,0x820ed001041de02608,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 1416 1342 [0x879e335e780e81a487,0x8d46a4def51a018826,0x261b078c884c4a7a36,0xa61b4693c2690906a4,0x487484ce7a1281ef04,0xc90e879e33e780e81a,0xd64948d53e43f1289a,0x2d1900886221d2103c,0x1c19115f46a4ca4399,0xae1a9b7a94e84b4ac2,0x7c12a068432784dc0d,0x225bc8955a9299de67,0x358f3cf190cd34c6a0,0xac3aea100dcf109f8d,0x264dc9403104c4a756,0x92c06f34ca43346886,0x1a4f21c8f0c079e438,0x63d6054f3ca75669a0,0x4079580c079e78ca01,0x9955d1e184f686311e,0x6d03ef314e2792100c,0xd0a90f878cb9e784cc,0x2bcc368d6784c2150,0xe0698af439802f32de,0x1e184f3c8707669a10,0xf9f31254995e213a09,0x8a748403104ea9c3c3,0x9d3d4a43346886264c,0x3750f3c26113c1421f,0x721d0e75e439baebbc,0x3a5922039fbff7e9f7,0xf318ce74677bbe8d44,0xe79039fba7c9f77184,0x7239a7df027cbedf6f,0xea5e6bc52439b5ef7f,0xffeef0ddfc790f289c,0x5fea66487439d794e6,0x4a9678f21c3c0e6996,0xc2ed3f224fd096bca,0xd7b886af737cdfaf71,0xf97f31bda66881dd53,0xb886af7019f783418b,0xfbffbffaf7739027d7,0x967fbfbb04fa66892c,0xf9892fbfbd1b027032,0x9b8cd1e13f01e4a1fc,0xc61382560d4ad2af10,0xf9a65219a36c6695a4,0x3a29e8293104e82873,0xcd1a21899372500c41,0x698346b6d10dcd3290,0x19abd8e8c6f9be935b,0xd5c64330d45b3d919f,0x60d466b5a727573b5,0xd5f4681ad36a0193ad,0xeb2321c861390c8370,0x79e13a70d8653a88e4,0x4d6487729e0f2580d8,0x35486bcd60f21ebc94,0x948d4887825d7540d4,0xa9d5c3521af35b21e8,0x2079ad1291aa7c2784,0x7f518267864f24c9a4,0x5e78ca00ee1ac18d8a,0x6b679e03ea699ad10f,0x3aea934cd548749b5e,0x552dee49a46b2784e8,0x369e03c86e09a4daf3,0x3a06921dca732523c,0x78d9bf78d89e78ce9e,0xfe5fc9d7d187d6b1bf,0xf9499cbcb932613432,0xdfbc6cdfbc6cd86d60,0x49932e5ec93ef9a684,0xd75d34df7924c99937,0xa7484fdea37c69be34,0xd745e675d67644141d,0x398643a27311d7799,0xc193703ef0064d8c6,0x149dbaeaa66c614f36,0x6ca1baea14e44b219d,0xba8f25d75a7704d580,0xa61b4e03c07aa71021,0xbf79f3a94467576a44,0x7c4bef269e595466dd,0xb307a97afb672cb614,0x625e19376ea92a5983,0xce597922201e59700f,0x5f3e7ee7cfdcf9ebe7,0x59689407d7ad3cc497,0x725c87cbb176ea9cca,0xc662039d0791725c9,0xcbf54374c65552a0d6,0xa5650d3e6bf3cf192f,0xa2642a96c64c998993,0xb0a3301d556d6a9722,0x66997d757389933513,0x3a9274a8752e003b3,0x555081c3a079797b76,0x6108d58c8d377ef1b5,0xbba2b023b363008c4,0x31048832363e4aaa81,0x153d133264c8924d02,0x64dc66a553192a907d,0x49d389930c99331802,0xe0e0f4cc948e5e5f5d,0xaa5c888274e0e0e1e1,0xe1804ec38c407555b5,0x721ec95549d2b440e0,0x8c8da56881c3a07979,0x45f97fef1b555808fe,0x89db044d020cd2a310,0x2132a664e880755568,0x9982662b484c308ac2,0xa541934d215e0cd2b4,0x79df744c15489bce9e,0xc6d2b355ab20de3405,0x264c3264ecb8cd129f,0xfc9bbb274af178bcc6,0xabc37685e93241cbf2,0x2bc9fba648d2e69a74,0x5ab015f4680c8bcced,0xa70f9f30d]) (by decide+kernel)
def stopd8_25:=stops 52 [0x33c0141067808c20ed,0xf984177a841760040c,0xed32e1841da2a4315,0x83af50610758a50c2,0x790297f2f9028ff983,0xb1fedd9bb2bdaa97f2,0x5793f385f8a27e5f9e,0xf802c578a2c5f8027e,0x35e5f8dd405fa04ba5,0x5fa0085fa06ae5fa0,0x5f9b1405f8a405fa05,0xa1c77a016e4fa047e,0xe5c77aa1c578df1fc0,0x39a1df0800e3bc00,0xc778048257801d30ef,0x71de007283bc0041,0xe1867801d10ef182,0x10e5ffc10e5fa4f1fc,0x5f887385f887485f8a,0x10e5f887905fd010e,0x10e578]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 1814 1371 [0x2afb0d1f815e065526,0xa5e192fcbf56ddbb23,0xca5982ab1a7943329e,0x3bd19b323015d4a278,0xc651df0ce3f1f0ed9f,0x9d24afce9e4f03e523,0xbd7ce95f3ca480e55e,0x3d971f321ee9fdcd5a,0x5cf20e40e814211d3d,0x4fce9cddf324abae52,0xccb92e683cbfb22077,0xf1e33e780e81a4275,0x9f1289ac84dc9497b,0xe1a9091e6b24a46a9f,0x86f9e78ca7c26ad59b,0x358f19e09894fe4a6f,0x603c27cff2520d486c,0x6c66bc26e3244a61b4,0xc640f0992f6e0b9ce0,0x43aeb5e4a26b5e1353,0x3cb49aa9291a81e13d,0x8cfe784c065f90f251,0x270c645a420d0f29c,0x8a2a43d416467f3c27,0xf0050f0f305119c1d,0xc8f3ca7007885c9590,0x63c164a7e784e04e08,0x70cdd585f82fc14c47,0x8b4fc5baad225f33c2,0x12fa88f49fd0ba4fc5,0xc3b6dab7ab532fd239,0x516dedc416eb7b7411,0x92ea23876dba6d325c,0x47025c84702deada70,0x6d2ae915b7b74db6e9,0x70e95f52aea549dd2b,0x4dddb62a26b0e45605,0x7eaeaf46b0fdf6db7b,0x64037c4331ef46f912,0xc7b906f97f2fe630a9,0x6f7800fbc10d788b7e,0xad57e2b139e0053ef4,0xf201311f5cff7f731,0xc45bdea25af01ee204,0xd5f6b1b3603a2f1798,0x4b06ed9d76d6213fab,0x9fe95b5887458742e,0xda37654769466d24f9,0x33669439543984e2ed,0xb4d9c16aaa1361366c,0x1884f44dbda6d46db7,0xc658dc7f44f2904e44,0xfe3f129906edb6d60c,0xf86e916b323b5a99f8,0x553656ac18b0e85a84,0x669ba0a4da49f219fa,0x55eaf366ed601d0058,0x4e9bb7526dd74827a5,0x66e9d405d2b0e50f0f,0x10ecc9d744272275d3,0x68d5254abd80da634,0xaf084875de6a77906d,0x206d3188874dbc8952,0x21ea58fe3fb7dbd34e,0x9a9de04a9342149a11,0xdbcc9695a42ae82677,0xf31ac49f927e6b3e34,0x16806205f6db0185e2,0x342df9106a3345a630,0xc6cc6b11bb28766b3e,0xc602d00c9b4c6b6d90,0xecb285bf220d4644b4,0x50b4c343c39b376347,0x98d67c641bf57abdd7,0xda355ac19d74dd93b6,0x7ecc9d75466db69d22,0x2cb67476f4c7e9d7a4,0x3f93eecc64f93f10c7,0xe4eed9dd749f5be376,0xdbe5b7ca00393a4f93,0xdf2cb6f75db7dbe5b7,0x2ee3fc7fad6ad32dbe,0xfc7f2077cbaec7f8fe,0xdefb335bdf6a6b2763,0xacc8edf765681ac3c3,0x1922fab4c35a6cc6b1,0xc064cb5d77c6685e2,0xba2e218cc6b2e3b6a3,0x311d2af1058a18b162,0x5037e6b6d50de0d2af,0xdf0f0f0d437e02bf0b,0x497bb488b4c57c96a5,0xb88e331acd8edc8edb,0x8b6bc023fbcea55e00,0x8ce98610df814e02bd,0x115f0661bf92d519f1,0x2f1798c058214ab8f6,0x25db3ae88ae3daca3a,0xba91628a83bcf2456b,0xebd46ecc8edb8c036e,0xdf8d91b93ec017e009,0x83ef07e36d6493866c,0x7f44f2cb5e02c20b0f,0x7b6df78330960d36f4,0xc0b259f8fe3fa74c42,0x95e7922ab53a05acf8,0xd8526fde48b129d4bd,0x826cdd2a46cd96f66c,0xcd91b36a3a00b0cdf6,0xd005d7ad4ea4d96f66,0x1e195a31519d753641,0xbff79d70d67c664359,0xf384fc1a1aecf192fc,0xce9e9c0745e2f31829,0x90e9a6b128bc5e6309,0xfcf9912da6351ae109,0x5fbfb98c6134cb1fc7,0xe42575d34d4ca05385,0x37bc6fdeb7bedbe95b,0xbc25b46af40c87eb54,0x6b1b376f47ecb356fe,0xf6423ac182149b5b52,0xdb4435b698d6847697,0x4eb23c8fc076c675d6,0x3965b3e3e7af5abeb2,0x8dd8ff4de18e9d38aa,0x655aebcefbcebb4d79,0xbd7acab5c8f75af9ad,0xcaebbce5e72f39798b,0xf79d763fdbb76597d2,0xc879e0b4610596575d,0xddb34c6b6d98d6dba4,0xbe19a65863b6934066,0x6519d33ffd6fd6c205,0x42cc30b6f6e1dbdba0,0x28b16efd36e623816f,0x20b34c6080cfab700c,0x767a7a7965a161fa8c,0x929fd861601a5a7a76,0x659b34fffb8eb9b601,0x25f3fe3360193f4fd0,0x8c916033ef050350b0,0x623a4c667fa350b42e,0x3b641881601904790c,0x7b777eefedede85498,0x466a53183f2068787b,0x659b3b7dfe9b7ad6de,0xc1a4d42edd008eadd0,0xe03d00c62381e30db0,0x8f10c00b31a85a04d3,0xddffbed0a9f11a9f08,0xa79a59f07e00d32cef,0xadd194479b6c067a12,0x5ce22c1f2458bb1645,0x3682079556ad9b6f5d,0xdb3180959b3f7d03c9,0xd55522c9f27d4f93e,0x3ef18def0b0fbd410,0xdba348aa79cb2908f1,0x7b5ea55d4aad11d2b6,0xaaff1d2b465559159,0x9f783498c543915af0,0x5757215a6501]) (by decide+kernel)
def stopd8_26:=stops 52 [0xcbe10e18af10e214bf,0x14f68afb443cbdb4a1,0xeedf8ff69515f6f47f,0x4997f685e97b68e483,0x7a2a6417eea6417768,0x5496e005497f6821,0x7780b410ed016a61de,0xa929c00a92bc05a80,0x6f68e897a02d0c33c0,0x4b17e2a5415e2a4429,0x1458659fe22cb17f70,0xc5165127f9c2c32cff,0xf72fd288fe70b2893f,0xfc7ba42fc50f72ffe0,0xe962f400f72bc7b9c2,0x2f6e2962fee1962fc5,0xc5602fee3962fce896,0x406029c0602bf0242f,0xb283fce6962fc2162f,0x62f943962f9458fe28,0x1099]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 1335 1413 [0x7eeffdf6854f83353e,0x292e0cd2b20d469967,0xc5d1b4b2a878113c93,0xa8d253aa7a365dd1a2,0xd6db219c678b3031d5,0x84e0a7b78358eff8f0,0xf3bb80d273f3c341e7,0x5a279e184f386511c0,0xb543596b04d8a703c0,0xce19ca7b2d93cf01c0,0x3c311e929c80f2bb03,0x1e784c8a793cef788f,0x94f8730848321ce037,0x3f81411028221fc3fb,0x669a207f084c652d00,0x3fe7fc4309efc8c647,0x31035ef2d43cf09a59,0xdf2f78dd9b14d8b67,0xee1abca07f4da207f5,0x80640b7e69ae03c90f,0xc479e03f0e83c8134d,0xe643201a90984c0327,0x39881a0ff4e509d4a9,0x49a0f3c26103c007f6,0x4ece6206bc24a27921,0x88f09d9289e0844320,0x21a0d4f3429d094de1,0x53e303e784d496034,0xada56adfbca4a8329f,0xfa278abd0843f87f31,0x7ef07ea550f484787e,0x7915130fc1d788bde1,0x6edfb6fdb663004d44,0x5d0cc6001c9da1e677,0x515a7c1f8c318ac3f2,0xfb6ed73c82b4ca1f83,0x4f89df88317bd4eead,0x80ff2321fad03c607f,0xaf8066bd41fe99e1f8,0xc8350ad214f862a32a,0x9e1dfbc4cc6264d8b8,0xf83529ea533c31bbd2,0xf233189b0ae8346409,0x662b37682b877ef136,0xed1f074ac467de17,0xbf6dfb6d967d01591e,0xc89e815a7c40795edd,0xfc2ec4f101e203dc80,0xf3c264783c3c0e60e,0x3c0756af83392c9e19,0x64df0da960352143cf,0x5600c9f006421d0f3c,0x673a33bddf46d2ca33,0xbd6b7bd6b7ac44398c,0xd8f81e53af55abd6b7,0x8b239a7c69a278d69a,0x417c8fb98defee2ec5,0x83e0f859be6fb20444,0x5f62617769859bc1f8,0x87c2ebdff83ea77ff0,0xbe6fcbf631bc89469f,0x2e88c76f5bd6e122f1,0x6fa79e0a1f57bff07d,0x5bdb6dd6edb7b72787,0x71325ccf255ea38257,0x6a40638862c063880c,0x36440b7a16e713c9f5,0xe220b1458b57e85a00,0x10fd56e20b87169018,0x1b22cecf6fdbe000d9,0x44bf6f6e2c5d5b8ba0,0xce4a7ee4fc9debab9c,0xc97e9c8926fd7294fd,0xe2edc5986fabe04144,0x2b3b3ca01be18b1756,0xbf42d4cfe916eb6917,0xcf127b9427908e6f9,0xb0ede85897fe423910,0xf7eeb7b70ededebdf8,0xf4fbf0fc9b74fd097a,0xfd36f5adbd3809722d,0x76f6e9f7f52e9b7d3e,0xba456dedfdffbfb71,0xd7a82ea0b011d06da,0xd1ddb9810c4f159252,0x3ababd1287ef076e6e,0xd25ac79e1340265aa4,0xf4fbd788f7221d096b,0xaf7af21efc0398ca4d,0xfd26af106221c8e75e,0xea357903780e07ba6f,0x2a1e1035cf521c8e75,0xce7a1281ee4fcf09a9,0x23dc0327c0190874f8,0x233188e627bd1abc07,0xfdcc6b11be6fa7e666,0x9bf4637c0301ef61bd,0x937c065037c4301ee1,0x17ff5eea1bdcd64b2,0xfdff80cf14b29bffa3,0xefa309efcf40c927df,0xefee630168190effcc,0x50f3f9f6b3331f3f9f,0xa04313c943f7ac4005,0xbfbf3f9e4ecc6eeb9e,0xe896bc033ef7bb800f,0x3b40f1816f06e4a073,0x37021c1287ef016736,0x521fc1b92b80943f78,0xf0dd73cf09842a7821,0x6421d096bc84aebae,0xd1b026a329f700c9f0,0x6981db84648f7eef77,0x1be6fb204444d46fdb,0xe673c0b6487304c6f,0xf62d4f8ce7c96c1e78,0xc4652ffe05399cf315,0xd539393d1aada3005f,0x6c90e9b54e7b8afd96,0xce7c96c9e794cce781,0x9b4]) (by decide+kernel)
def stopd8_27:=stops 52 [0x58ff14e58af21e58bd,0x83163bc00a2c778014,0xb15e97c7f0090b1de2,0x9c9058fba070b1f6a8,0xe2c77c42c5f8932c5f,0x10b1de026163bc02,0x3bc0462c76800858ed,0x858cf0110b1de02016,0x8d6962fc0161867802,0x832b8c19c2f851832f,0x85f8a1025f91b1fc01,0xc91025f00102578813,0xf081b965f11b1025f5,0x10257081385f0a1025,0xb8a1725baf91725f80,0xf5590af5f63f8b9385,0xc877c20190ef0068ca,0xf5d58fe0320c33c04c,0xf2f6e790f2f487dcd2,0xafd2bc87a8b2f5d590,0x53a8b2bee88a72bc53,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 1588 1432 [0xe780e673c0b588762d,0xfd42ebc9b4ce7c96c1,0xa7ffaf04cf29cf62d0,0x883208e9e7984fa7a7,0xd3e339ea5a6336da27,0xa3698c90fee778df37,0xc816fbd6da635a616a,0x9355a1910325102222,0x9f710c27b8b41131be,0xb57100defee637aa32,0x22233ef06d49bdd030,0x7bd1be440c9c4c616b,0xdf7f7b6d219af710cc,0x44355b433efee635aa,0xaffdc25a19103291ab,0x8281addbb68645a189,0x7cc6b4830b5b1219f7,0xe9f7a3490e2d7459a7,0x8f21e502de1e673139,0x1af111e339e87303df,0x3c673d3ee930168b39,0x6cc6f69e9e9ffebc13,0x30c623eb9fefee635b,0x90e780ca7c633e089e,0xffa4deffdf9ff3fe27,0xec6ada3ffc335efc88,0xfdb69864fbf01f6203,0xfc88ffa7dfdffbf10f,0xd8fbfbd1bfa653ef5e,0xfbfb89681ee03ec407,0xbe45ef7f7b6da3ff56,0x62d5bf31949bec7bd1,0xe9b44f730dff5a6c53,0xbdfa7c85bfaf7af09e,0xb374335efc8bce757a,0xeddb10dfd798343c39,0x4f83ea7d6fbc0193ef,0x65fdeab73c91513115,0x47843efee63314d2aa,0x27ad6f0b5f1b588f4c,0xf2442c581e9127caaa,0x788bde169622d147dc,0xdcc6b4d084447b3660,0x8fac47b6c8e7087df,0xde4840f084fdeb585b,0x3315806f7a822f1798,0xa13426a92fbfb98cc1,0x9d889e42534d484d09,0xa688b47163cad5d785,0xfedbf6dfb6c0276785,0x745b289a2d8c4d411,0xeba2d6c45ab8a5da94,0x2103c9740979f396bc,0x63014fd6068f3014f9,0x945b08d7aadfb6fdb6,0x2cf448abd44a9f24c9,0xa78fbf88f74fa8c05a,0x76b32297cbc0f27dc5,0xf04d0dbe16be356fdb,0xef2f3e6cb207bd78de,0x79ce4f82613d56fbd5,0xb51137926ab459f891,0x80cf94313276edd0c8,0xf4b281eb6df106f7ad,0x7aa5af54b4cfbc04be,0x7edb659f40950f292d,0x281e8254f932d23fdb,0x7803747c84a9f18ccb,0x35e2af56b57af127c4,0xffe9f0b531169229f7,0x6dfb6fdb60530f33d4,0xd2f3979cbce5e605bf,0xe2d7445ac8bfffa513,0x47bd1be45e96503cff,0xfe5fcc6144648f710c,0xe79c88ca1680620df2,0xb683305c5bf23cf0d5,0x9cf0683c290df8b671,0xac02b480e6c575e63f,0x600a20b305945b48b1,0xb0bf05f82d08e40a93,0xa7f218cf09c5b589ba,0x1c03253f70cc238064,0xb7b7005a4c623c8661,0x40d0f0f6f6e00b4985,0xb7ab503288e2db46d,0x4c623816f56a06211c,0xac695b6da348a98d6a,0xb16de34afa95752a2d,0x55918e95b6da352b62,0x58b731a545b88d2a6a,0xbb1ac067df6d4980f1,0xd3e1b4f0530db82aba,0x44748a20b305719c09,0xe2dd44dd585f82fc17,0x64ee33180148366784,0x16bc270806d3a8cdd0,0x511c030b0188f1913c,0xa6a1746e2dfe1e786,0xf6a0690df8b771b743,0x5729ccb48f0c623816,0x22a99516ea26b4c601,0x9ad49bc562de45516e,0x18a2ca2dec58d60336,0x19a58cc97309d035d7,0x427a2326c92731aade,0x91e786411ec35d519a,0x30dfa7c3516fd03196,0x18c47025ed40d74c66,0x614d42e8ce53996a9e,0x70d7446680dfb9c878,0x16ce249b40f3c65047,0x5e6f0c2ddc45b68a6d,0x223fbceb86b9e3429d,0xdcd1abe16fa2079e32,0xd27555485bf8aaaa55,0xe5ffbced2bc5e2f31a,0x1ad22f49adb54f1597,0x17022c6b019f78017e,0x5d2a2dc44d9b22a37e,0xe0c4d9bf1b2373bda4,0x2603a02b72c6a804e2,0x5e02c20b015170a3ea,0xf1f52afa3f2727a1ff,0x989b364546c892a8b6,0x137d11551d48ba545b,0x4ab4ed1b41d0058b87,0x62da4480d64791fa5d,0xf9ad6422b16f62ae9d,0x8b811d7acab5cdf75a,0xa78fecb34d2aee48f9,0x59915bbef3aed363e3,0xd43cf09cb2baefbcea,0xb73948793981e78632,0x7f7816f0f839986e24,0x25b84cc97203a4de08,0x6c01c03590e9354377,0x9cf3c26478ca9e03d8,0xe673c0b6487939f9e1,0x9169b4ce7c96b9e780,0x3e25ae105fbc2c5fbc,0x4cba9e23dc31b88e65,0x440f3864f8ca7ebc47,0x78613c81844703c2e2,0x163ea175e229c8f11e,0xe9e9ffc4f19cf62d17,0x81e20c823a79e613e9,0x4f8ce7a9698cdb6]) (by decide+kernel)
def stopd8_28:=stops 52 [0x52e3feea8ff74c7f,0x10ff0029a1fe29717e,0xc00a507f8a085f8014,0xdf005051be0050639,0x5343bc00a5c7780143,0x8014a0ef002821de00,0x97e0050c33c0141467,0x39431de285297e2872,0x7f3663f8a14a18ef14,0x7e017243feec8ff75c,0x890ff0091a1feb921,0x37c024507f84485f80,0xc90ef009061be00a24,0x2243bc0246877805,0x67802890cf009141de,0xbfbba3fddb1fc02418,0x43acbf54eb4bf54704,0xaa93ea8fc97e3ac7f5,0x5ea8e095ea88093ea8,0x9d695ea92295ec0d51,0xa87595ea]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 1605 1239 [0x784dc203cf35b3cf05,0x3973bd73981e79ad9e,0xbdeb0b8d175d4fc832,0x42539225f266cfdeb5,0xb802f798e4497ebce4,0xe25cf29fb34f3ea176,0x5c4cd9fbd6b7bd6171,0x898541898c917b9c1b,0x22e445d7453f8985ab,0x9f8b931659f7821f78,0xc4bf98d634391927e4,0x8c982f10d42f40c29f,0xdae019f782c185aa8c,0xc29fc599507f73bc6f,0x3ef043ef045ca89bdc,0xe168b99142d172e2cb,0xb5d44231a1b8d3681a,0xa2722e3c485c689b4b,0xc8b95130b9110a5c26,0xcd8b96fd0b48721a88,0x7e633025e078cd8cc5,0x311df72dfd4bd2cc8b,0x2e45428c04cd9b0443,0x931645ac8b22b84652,0xc7f30ace59172e2c8b,0x55cd12798ff1fc5cd8,0x90b9d122023fd15734,0xe442639173e2634351,0xc9113150e2442e7470,0x12119fbdc8b8d14919,0x21742263431190b9d,0x2215724fd90ba31ae4,0x842e7440285a3a66a7,0xe3c524672444c54488,0xe944a1a8c8467ef722,0xba711798c4cd0ac642,0xc43245f6da2ea45030,0x174e22185458a8cd0b,0xcfbce8b911a33ae906,0x22eb448a188c5d5888,0x8985d78d7b886174e,0x762354f5ee21abdc5a,0xe201bdfdcc6f699a21,0xef7172a2937ba06174,0x4f19e3c662ecc4467d,0xcd9a12fab7ea334cbe,0x30784cccf0a99cbe5e,0x8b22eac7949279151a,0xc8b9b110a4e59645d9,0xc884a7244be5cf2455,0xe532f888e214bf2fc9,0x663588df37d3f211d8,0x37d865037c4329ee91,0xa02d4b7e2e646d40c9,0x8e4016634251816f3c,0x839225398463239108,0xfc251a6d17322640df,0x88653dd22cc6b11be6,0x61ce4361e43d78cd7b,0x835c3c8723c6443643,0x59e784d26d79ad1e73,0xdeb5addb0b9cc0f3c7,0xeba033c48320bdeb5b,0x2a67fa174491648e8e,0x1002ebc2233f908e07,0x63f1f442c5bad73bc0,0xc858b019e25ef5adef,0xde087de086d70491d1,0x30b5b130a3d110d687,0x109e2ed4596799deef,0x64067a86a17d185e2f,0xbd4601dfc3356c84fa,0xf782cc8c6bffb5c173,0x1659e67799de1f7821,0xbe99d4bcc640c78bb7,0x5c6752fa6752f219d4,0xb3a09877c46604bf86,0x2ae68ab910a5940e59,0xfe428fc542ae68ab9a,0xb71645da8b22d74598,0x12792023f885272c8b,0x5ef5802b5898855cd,0xbbb131a0e8c85dc88,0x4074880e91217723a1,0xd72215724ce91c880e,0x10bbd131a0c8c85dc8,0x15ac663d24223d720,0x42ee44a0a8c02f7ac,0x48e4407203a4407488,0xd1a85e6307e1f93267,0x4a0e8c067de0a86a17,0x10c2f044d04c642efc,0x52614822c33568bc31,0x1a659ecf75d00c2f04,0x8a0c8ebdc4357b8bc5,0x48d7b886178222f1c4,0x442f2c6a9c5a18985e,0x2433ef05035bb7ed33,0xd1a659e637b9061782,0xd9b397cbfc658c78bc,0x9a65e078ca9e3397cb,0x92253966cdcf09df41,0x629f0b9e48b9e4c2e7,0x59179a2c8bc51a2148,0x3c2f3cf29c7fa26396,0x273f3c359e784e467f,0x73dfd7573adb66357b,0xe75d4fabd13c23a433,0xf79d77de75df79d77d,0x31a8bccf4e8bcf1c1d,0xc10befb6fbe81e70bd,0x7de75df785fbc217bc,0x7df4bd2f524278cdd7,0xae75be75df79d77de7,0x18c2784748a7715fae,0x47077de75df79d740f,0xbe8d8790feb7d3a2f4,0x17b0680afc39c8af48,0xe98918c934c57a1cc0,0xae81e90c2f547d3185,0xdf79df7d4d39aebb6b,0xe33ef08613c977de75,0xfd0674f4fefa9bae91,0x81e179e3e20dfa7d46,0xe029d3ea37e4338fc7,0xf4fa8df80c81e17a23,0x81ec79ef49bf03c41b,0xcdefc817a5efbfde87,0xf3c9173c81e67f101e,0xfc2df440f0ae91f507,0x1ee79203c2734c0f5b,0xd35b81e3f6bd807d10,0xbe9e525cf22f5c6d9b,0xe01012ecd9a4806627,0xce812e444735e224fb,0xc42f784c79117e5ffb,0xf0bdb12217b22cd0f7,0x7440f58427a4281632,0x2f847c603c2f7c7c2f,0x83c02f7fbd4f01e784,0x93e17c635e357bdf4f,0x1e1e478ca7f5d53e73,0x91d4bc091fbeff7a7c,0xcf35ffe45e203c612c,0xaf098f22669f012e45,0xe51a230842790a7c02,0xde75c2f21e17bfa10b,0xc0f1ba44a78ccbf2ff,0xc9d17d622fa4485f38,0x58e360e331a028e038,0xffde7695e2f1798c2f,0xa4c2f17d7a9dd74bf2,0xc649d2740a7115e917,0x8cfbcea8cd78c64abc,0x7de2eba2fb469d0578,0x1e1]) (by decide+kernel)
def stopd8_29:=stops 52 [0xe4af5497cafbbea8af,0xf544048f545548f547,0x6b8ef0070caf00ebca,0xd843bc00fb6877801f,0xf630cf003ed41de007,0xc7f00ec4afbc23f801,0x17f41717e00be95ec1,0xa010ef014171df402,0x33c013d29c05080758,0x85cbf0140619e00a50,0xbf42e18af0085caf00,0x5e97e4947f24a2f4,0x996e2f4315e005e95e,0x7eba417e004994e004,0xba41df1241761241,0x3ac0469077800920ef,0x30cf0052419e02248,0xccafbc63fea9055809,0x5c34cef00714af00e,0x20d33bc00d368778,0x1a630cf0034d41de]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 1553 1528 [0x613d253901e0c0f386,0x83c0a7f7fbd4f11e78,0xef46af2bfde0ebc407,0x7fbd3e0f0f23c273d3,0xae7fbfb98dedb31bdf,0x29f18cf8c078c3188f,0x3e930649309e439e03,0xd70d92c6853abcde1a,0x6c78cfb8a72fcbff79,0xda7dec33a7a7c963f0,0x7de776c338fc7fbc47,0xf01e47bc467ef4bd06,0xe21ed02a9e32c923f7,0xfbccee83f9e48b9e7d,0xe645400f22f780e41d,0xa55339515539a568a4,0xaa1e79435c9a98ad1c,0xc14993aa42a6a2053c,0x854d48e6dcd8cd6497,0x609969434259353021,0xc072adad8f872213ad,0xb9e529feb901d13942,0x7a79109eb9a77bc465,0xcb3662722593ca16ac,0x338d343613f792cf89,0xd3a2ec215684a60bc4,0x3a7685e03a20be8da0,0xcbcf3cf9892a7dcc61,0xbdea565903debce134,0xee556679cca479cd7a,0xce40283997dee6a720,0x222da3c2a05af3c294,0xa5e7855eb6d90a455c,0x6c8633488c6745a62,0x1689e79e1944700c2c,0xa4d5688c8780ccb4c9,0xc617bc4dc364119b6,0x2199654f9e335eb6dc,0xb188e079369088b783,0xd013111e21002e8a0,0x1977ddf67b3c0f24d9,0x5a67886019e6310cf2,0x13d6fbe9856c21af6a,0xc015bde27efac1098f,0xd511feffbf42c310ab,0xdef07fef13f7d2f4b,0x6f48cdb68627adb4d3,0x3e57abe99e1886af08,0x8fb40f21c98def8065,0x354b84d4464cf19a98,0x38c07716a9e73502d6,0xe9c223fbc4ec0231b2,0x106cc0701680cfbc0e,0xcc8f31e33e78cfc19,0x43c233defaf51ac5da,0x9824f9581e5772785e,0x8f0787811fc1da0447,0x7aac9e40f52a672458,0x52c078054ce6ac4720,0x4e64553ca18f02d635,0x78ab1ca8ab1cd79556,0x3cb79e48c7a3a3c9ad,0xb3ce54b579ca964392,0xb5aa1cd26a344d6087,0x26eba9a06a69a26a01,0x198d90466816f9650d,0xcc3c3f3cc3c3a1cd59,0x35339a1a9a46a803f3,0x180cf8334d43534daf,0x75ce990f0f0eadf2ca,0x7926d044f5048d702,0x4d1029f506b54f34b2,0x5353cc89596400b1aa,0x84391466f3caa4f9e5,0xd935539f789a1cd5d1,0xaa6a997a794b29f2bc,0xe434b32caa6a8329f1,0xc1ae1e13d48f03e0f9,0xe4df37fdb19235839,0x7d5699a988fb53eab5,0x5b06bec3532dfa7d6a,0x7ce471fbca5bf425ec,0x646a273ef0687357c,0xd4d65f2fe799787ef,0xf9e434cbedfdbf435,0x4fe25303972c9f085e,0x5cfbc0729b579c916a,0x273005e61a9f518827,0xef51a44a60be827d4a,0xef3bde0fbc917bbddf,0x7a01bf778e23d06b45,0x31ca1bf4b8c4780463,0xa276b27da553e1093e,0xabd73efa7c072aeeb9,0x736c21af40708f3cab,0x563ed6f01c9327efba,0x5eaf4f843130fc3faf,0xf8017a3ba17d1a10f9,0x7aad5fa805e8fbcaf4,0xa5305fef1327efa5e9,0x3e005e14f85e2f948a,0x37f6ff4aa7c1844f04,0x38c7cc328ee97f881b,0x65f3060fd0d7204b40,0xc078c6017ff8037bea,0x5f63b4f23b435a2f79,0x25c623c0231bda74be,0x8c781e4b349bf4b29f,0x6a4bcdd992f977ea95,0x7a7d8798ff7a9e1358,0x21f5c86073e435fb09,0xcce69dd79599ca7de7,0x94f80f390f13c8728e,0xcb2353582dd7afde83,0x174f08c140f1980821,0x5ae642915e09e8f0a8,0x18ad049550221550a9,0x670c4005509121ae47,0x6cf8cfa83ae0630ac5,0xce3e3a4a50d096bc30,0x744202ca9163e3d109,0xab975da174ee042584,0x18cd24213db6fa9c65,0x75e108ca78fc78849b,0xd045e2f4855ab08442,0x4c2623a4185d842ad5,0x98669aebb4cfa7706,0x184d329173e624b462,0x7591e157926239f843,0x81e173010bba256612,0x94c2019f7b9]) (by decide+kernel)
def stopd8_30:=stops 52 [0x5f00282b8ef00344bf,0xf8c15c5fc05c5fc25c,0x2e0c77ae885fae15e5,0xf005171be0170639c0,0x5c5f805c30df28b89,0x2085fae0c57805c578,0xe45e80e45fc28c5fc,0x39e1000c77804c25e8,0x46976007797f08006,0xa17f31a17c007c9760,0xe70019a1df11a17f01,0x1365f94684f800cd0,0x505f8c7985f84985f8,0x39c04c0c77cc8c5fcc,0x830df005261be02606,0xff087f8013a5f809,0x2b421de0020a33fc,0x210bf8010bf18e10bd,0x8ef0910bf082bcbf18,0xa0437c0040c7380081,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 2119 1197 [0x92a86ac10ebab9c413,0x6b6653a36ad46a55f7,0xab484c6198db1150d3,0xd3461a8dbb6ef36ddb,0x60398c371211e21b6c,0x7807406603baeae711,0x477de75df79cb018e2,0x51fa02b8c39121d4d8,0x3bcf245e8c331ab38,0xa30f47c30ec71f1ebc,0xb13b73c9163f1f44eb,0xe29f388e0729a62780,0x2dde633b4792556187,0xf3e734e75d109cebb4,0x8b87168591c8a2c5e3,0x4598ed7be6722d7c45,0x49c7d056cc6af53ca,0x3fa51ea10bef4389e9,0x1cc38a281ed1799e89,0x1abd4ffcf2cece9478,0x48ce7d42ebce5deef3,0x8722c7c7a2105e3e3a,0xbe21daf7cc28714587,0xbe156b6c02186a2633,0x1f1eac2109efd3a423,0x1e6d61882242595b5b,0x4e827fb5ce6298c43,0x30fc7c058a18dd0299,0xd164eba2c5c688b72c,0x2ca91e5934d3fa7f21,0x17a5abd653111eaced,0xd7b4e9909fcbf2ffde,0x501d97cbd9b3f6dcb2,0x23c4f53b4cc84fe27a,0x3aefbcebbef3aea7c0,0xe9d313f88efbcebbef,0x1b6901e62e0c7ed799,0x53fa71e9678fc78c37,0x9ffdfef18723e493a,0xb76bdfa5046033029c,0x78fc7b3678f613fb3a,0x3fde131e94fe05307a,0xf71d813f80e11213fe,0xe575701de7922229a7,0x294d3eaf44f53a2101,0x116f26988efbcebbef,0x278474866e7bfaeae7,0x8477de75df79cb018e,0x148aa55d3fa7f21d4d,0x4fbf62b80cc4f7d3cd,0x9fc02f780e53e2a9c7,0xcb09efabab90038452,0x4e227f4f345a59513,0x19326e159603dfc298,0x3145b68c9881fb85,0x8380aa7d6b1b36927b,0x787c413f7a898a4714,0xe003cb40314524fc92,0xe7922ab0c451b5806f,0x8ee4c9d593e264cd9b,0xbf936151e283bb6b18,0xf1bde5fe0586238bbb,0xdc134d31fe3fe9dd36,0x89e09a6dac9fdebab9,0xc91279a47f81e49b4a,0xf0aed134d2345248f3,0x7c681e49a2e144d344,0x117bd2cdf780e6311c,0xe7f9ffab9b36621bef,0x12479e488d83cc7039,0xa2e1440f0aed1f11a3,0xf09ca798c47103c69,0x86258a7c4101e162c8,0xfa7c92319a49c6268f,0xe8f03ef07c3e9f67f9,0x1e162c20784e50f31,0xe1ff412d53b92a7c41,0x402189e2aaa01bf783,0xf084da4692a7cd9bae,0x6dbde2644ec810c3f1,0x2569083e0fbc312c7c,0x61bf07d14a21259d59,0xdb38c0364ec66cdfbd,0x1347c681e711c4f286,0x6553c8fe2387c103c3,0xaeae7604fde8fc0279,0x607a8d4aa27835636d,0xe6fbc9344b27c934ca,0x7e10df1a68c511f79d,0x651fa07318a63cfc9e,0x5880f2aa98e4da3ab3,0x1e15e23e31c0101eb,0xa8f8cf1c8320789933,0xcd3e4918cd20354462,0xa816f799d9d3e18ae2,0xd44e40f5ad6a7d5691,0x40a6078993b53eab48,0x2f4f93ca12f02d73cd,0xd1c74f99d9d3e18b23,0x31e1c0c743c6dcf0c3,0x853276e7922e79a57b,0xe51d18b629f188e072,0x239005d3bdea27798d,0xc2c5c38ae72d8c758f,0x9e685d72223d784e6b,0xe008628898de75da16,0xa1c514c66410b176db,0xde709b08e8ab1f5e30,0x74c827b6df538cb24b,0xc3174490b259f0f0fa,0x6316c7d45318be3cda,0xbde174f8b171e22d4a,0xa8ba8b63d5934cc67c,0xcfc7f1f91eb6d4f862,0x18cfa7da53f796f578,0x8a63ea01a635e4fe9f,0x2c8cbd3e18ae2cd3e1,0xdaf8fd0fb3e07a89c6,0x1e433e078c669ac754,0x1b620f4f1f8f66cf,0x3619faf08cfa7c263d,0xe34da55c10ebab9c41,0x11fa9344b04d37c69b,0xf6b1e5e7cc3c3eb9f4,0xd13131c4d989b8f8e9,0xe1c5268af31a345258,0x9befb5cc6308fa21a2,0x3f239c437df48bdf65,0xd17f12c10881f81cf,0xeaf5788e804fa261,0x2692fe318c4987e1fa,0xc499331d2211d493cc,0x83f87f3188774ba2c3,0xd2e0b00ef0e9f53e4d,0x2a776694793276f17b,0x7a3c88047d9427a6de,0x9908f4f924d827b34,0x6fe413e823f53627e2,0x8ef3c915586328dac9,0xa31845dddc4b10e910,0x4ca66308eaff5fe633,0x4eba2d846d6a76ac97,0xb36612aafbfef9b374,0x40218d22aaa6c63389,0x2742c10982cd0854e,0x49d8862d8f842b3ec9,0x1e1b4950cdd749d9d7,0xd94164c9d59036cd99,0x8e053f789982fd5e13,0xe33f6596adf86358b8,0x219a7f01d965f7d03c,0xfbcebbef3bef18cfde,0x899b8ea49027619bae,0xbc4108ae079c2f6596,0xebbef3aefbcefbc217,0xab9c4592e8c6b1f304,0xb042957de4aa1f4deb,0x318c7da29d4a9b7bc9,0x68fbe93edefaa13aa6,0xc637891ce25bdb5863,0xde616c6221ad34d015,0xd9343ef043ef3aebbd,0xfbc10fbc108c71175b,0x88b15131a85f45fbae,0xa89aebbdde31cc45b2,0xac0775d5cec09dbc63,0xebbef24d015a7d46a0,0x134f321589288efbc,0x38435eab7edbf6d98c,0x6bc204639898c6992c,0xa300e8c791f0c77108,0x2534d086bc24a27921,0x3a9de2182ebb6e84fc,0x77bbc2ef7790eb82f7,0xd01de2c6459ecfa74d,0xbd75d4b3cc755eaf11,0xd06f78bffbd6f7d2f4,0xa8378c6463e8f863d8,0x7798427fadf4ccb2d7,0x27cb2faadf5e178bc8,0x3e178bd99153260be8,0x358bf97fb002f77bbd,0x1a630426351a930429,0xe8c86368910ed2bcc3,0x35aba01bde34a3319a,0x43255e213a74c23ba3,0x2608463f8842ad5d04,0x7f01c64188bc211902,0xda36829340f25b5ce0,0x521d1799d759e2e445,0xd761e135647814f396,0x2fcbff79d20de25b68,0xa5f7db7edbf79f3225,0xbd9b377cebbef25df7,0x44f3aeb1289e12597c,0x1df79d77de965f7889,0x5be9d3251]) (by decide+kernel)
def stopd8_31:=stops 52 [0x184f800830df28109f,0x5f841465f8ff085f84,0x5f840c578008578008,0xc7184f8c7805f8029e,0x505fc6505e8019a5f8,0x39c0065077c4505fc0,0xca0613e51413e00328,0x2e17c02e17e010497,0x861bf185797f02317e,0xbf00ed4bf8c309f011,0x2900df18300bb00434,0x27c040186f94804f80,0xc01b32fc03b72fe00c,0x13e304a13e30400639,0xab97e01dc97e3046,0x613e505793f1057976,0xe00e597e01dd97e2bc,0x84f802910df011031c,0xfe20c27c044186f948,0x1ca579cb1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 1805 748 [0xacf98c6f107660e1f3,0xf722cb20e9943008c,0x7ef292bae83881d1a7,0x2b625978c7514b32fe,0x92a59a25152232f92d,0x9e48b00795c760955a,0xcc4f53a22b13dac077,0x3bef3aefbdcf981ee7,0x56f223cf3c27fc9e62,0xb1cc3eb9892ebab7f3,0xbb5117262eb1cc5268,0xfa43d73a3a3039bae8,0xc67300c03bc0f19005,0xe67348bc877b842798,0x305e69b4ef621e595d,0xc09d0bc0678bc5e673,0x53e49ac4ae2bf5d5ce,0x2111df79d77de49a00,0x43f0fd5553ce594875,0x9a5586031343f0fd55,0xcbff789d2bc5e2f318,0x48bd26178bfde4ab2f,0x8cf92ad5eafe1588af,0xd1d190ad3280cfbcea,0xf09ab0f817206d1d1,0xb38c90691e4a917d1b,0x1e555ab66dbd757388,0x12b367efa07936a08,0xb04d3e4fa9f27db663,0xf78c6f78642887dea0,0xc5b62a55e594847881,0x8c0fe618bde190a356,0x807f319190e3e0fe01,0x13ca7ee69997814046,0xb903c966bcf298c891,0x88b57b9f396503c407,0x7d03caab56c21d7573,0x625366cfdf40f26c1f,0x598269f27d4f93edbb,0x7ad619163ef13edef5,0x1f78057191a2423c4b,0x26782113c281e18f22,0xf55bf6dfb6cc6f40f0,0xc27a12d7949526025a,0x2f97fab94fbdc07798,0x2dbedf4cd780f7c09f,0xc87137bdfde99f5ef,0xbff7e933ae8c8b122f,0xc1a1e1eddb4b3449f7,0x9bde20d6c067dfdebc,0x787f3e644b6b9c4134,0x3ee108c8f13204d328,0x72a3cf0841fc071922,0xa9e664a6f7bdf9ecf1,0xf8fc8f5b5e7484d5d1,0x2a7c0058f09fabc963,0xd2fbc32346bccc0f19,0x91232a7c9965fea66b,0x908ff6dfb6d9640071,0x84fd12d794952cd792,0x8b8e4f01ea5e6bc587,0x9a1ea2e3176e22e5c6,0xf3c9109ca1e068f31f,0xa4109842c5910b1610,0x43e1f1926304b54f04,0x4aaef4debab9c45a59,0x1fa9b7bc9b042957de,0x898de9128787d2bbbf,0xc42954de881f1f43df,0xc31147d4d8214aa258,0x3efaa1302518ca3ea6,0x9c40fbe98defa32544,0x325c4c602c95796523,0x326c42175df464c8fa,0xdb586228fb6b042aaa,0x31625193a32ca17947,0xc27109a829307c08a9,0x32847d31864f8ba108,0x31825aa78253042632,0xa26a96634b2b3b38ca,0xab526738430c9f1192,0x60c0a223ae2ff738c6,0x5d4997faff33a2bb8a,0x4de4bbc335e10c3294,0x5ff46264ddddfc31f4,0xa11f4d52c066a9d780,0xdefb4cd51b1d79c30c,0x6324c4aa571d10de00,0x603bcf245528ca31aa,0xbac53ae7ae5940f2b5,0x79d77de97de12513ce,0x530fe9e53f26511df,0x89cf5d4bcd4a424ace,0xca128a95173ca61f52,0x51090d4cb54aac4952,0xa7902c2729b0055ca5,0xac6a65804702d5c80a,0x131a75209a79431e05,0x6886ab7c69a2193ad5,0x6da936adad60077392,0x365902d735194a2e88,0x7a07319523cc6538d7,0xc99e23513943c87263,0x784739a8cab1f39a88,0xefbceba329c65c31ee,0xea5981e425eebbef3a,0x1d03c99781e4cbd980,0x8cbe5d3cc7a7931df1,0xbfde84be477d464654,0x3b24be077c897d0eff,0xebbef3aef3968e65ee,0xf2791080f21cbaefbc,0x3ce7c98fe23a078880,0x72a47f539b7f32a7cf,0x279223f91c9041e1e8,0x80f5592407a953088b,0x61ca580f00a9054630,0xf04261b02692419816,0x4437bd63207a8d4984,0x5b2d4f341900d61c93,0x3d603c0118dea6d03,0x6a59081e340f538447,0x47f1ff80b7ea790709,0x3675ec3cf19e3c67ef,0x78432bc44f086568b,0x16f784f0a503d6f03d,0xc81eab27903d4a99c9,0x8d54b01e015339ab11,0x5a46b8134f2863c0b5,0xa9e69640f24dab44f5,0x63534d03d46a7d46d6,0xcc6588f3f57365902d,0x29ad17bc32ac5def01,0xe311e0118de81e388f,0x99631e9f20e0194f92,0xcaf14bbe64bc6588fa,0xd726792f81df83cc78,0x339b7d7a593ce46568,0xaf196839423f81e73e,0x24d8017449540e482,0x2480b1855694883c3c,0x3504d2483302cc390b,0x1b46a3526f7926084c,0x3cd06403643006c0cd,0x3a85b9c9759b303cb5,0xbfa77c071aeaf7f4eb,0xf3b6d3a88c60c16221,0x688e019f79da7088fe,0x819019f86598a4df81,0x7a865c6752f20df81e,0x669230df80efbc633f,0x83c6701bff7fbfc658,0x804cdc76466a1bff19,0xf3aa109c81e50b9cb2,0xbef0842792efbcebbe,0x14a079e125d1966203,0x748f080e43c3e82b7d,0xd4790e417942a67de,0xa79a29154f9e338739,0x7e888a7c4108d3e6cd,0x71215029f315815c4a,0xc02f7d039b151358c6,0x2babc1a]) (by decide+kernel)
def stopd8_32:=stops 52 [0x198ab01a8ab00294af,0xb80061863800c30cf0,0x571de006895e017343,0x35c77805d79cef0179,0x1171df0802e3b800f,0xbc0405c77805ca0ef0,0xef00b8579de30402e3,0xc33c0145c67805d10,0x20118ef840021de017,0x4c25680e45680e457c,0xf0800c33e100286780,0xeb00235a1de007795,0x968778011a558011ad,0x7c956007cb43ac00f,0x78070d0e700e1a1de0,0xdc72403433ce380686,0x68778008d0ef0131a1,0x51a19e022343bc040,0x778013657806830cf0,0x41de31c04c3bc00498,0x149867809918ef0131,0x10619de0260c33c0,0x26e10ef]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 2139 1575 [0xe7fbfb98c058800aa1,0xba4d69928c691b076a,0xe1281cf4844e78014f,0xdbf66328118fe21ae7,0x196a304a03369adae7,0x8ba24eed020871f8e5,0x423204426e46638021,0x196e286bc1c232323c,0xbe3cb3b4390871e8e5,0x846418d6a103513918,0x65c8b1afcd40946488,0x6b57d74406b63c0f94,0xcb7124eb196a35ad5d,0xc3d2405319723ca758,0x8a9d30f0fa74e168c3,0x3943c3f9e48ab9a74c,0x5979f3965e7ce5979f,0xe43c3e3fc7fb5ee83e,0x87e1af48fc8b9e48b9,0x58fbd4e3fd39ea3029,0xa3fcbef73979cbcc63,0x1ac51b9e4e38cb31f7,0x6f62a22bfac550f2bb,0xab255ebcebb2fdd9f7,0xba95752b6b8a81e01d,0xe5a57d4a952b03c74a,0x465d880ac291c8aa55,0xbdd8f72e62a32f46c5,0x6233046ddb197e32f2,0xf9cbd1a03cc79f301e,0x7cc661880f3101e63c,0x15e080e5c56d8cc51e,0xd15bb76b188fa201d3,0x95b76c85504781ca8a,0xadbb76b25db76e8e6,0x548b7cc6602b6ed911,0xedbb69974ba956b1d5,0x1a571b8fd01d013f80,0x71ac74bbcf245e8cbb,0x8fc7d13ae8cc91f0cc,0xcd0f3ae9b31abcf245,0xfde877e4911e131e44,0x588ad1e492ef1f9788,0x26ad5d130fc3f4aaad,0xa3a2f1798c4c65e893,0x269749bae88ae39326,0x9634eaaab0ef3c9113,0x91104c6668fbea5d19,0x8a3d1eaeaf48f02dc,0x11e1b7efee63104c07,0x4fad6f0ccf155523d3,0x109cebb5c8cbf1319d,0x91cabcf38f6734e75d,0x1d239199e2eba4ed4e,0x2b66357bcf38f21d22,0xa2b7bc4c4f4824e3d4,0x708888f4dec8bd455e,0x79276b01ed1795e880,0xe11e795757011e6fda,0x32c7df74e6d98d5e80,0x92f7ab1e2c5f80e7c3,0x12a458f8f442738f8e,0x60898cef847482276b,0xe908ed055adb0086,0x8636d203cc71a8fdaf,0xff5db4e3d2cf1f8f19,0x7fa66200e114b34fe9,0xd3373e3f6128c06605,0xcd9d63ebccd9a40708,0x8003cc4d88ebfe3f1e,0x23b8ff790c7baefbce,0x15c0708b9e2ba7f4fe,0x9e68a95c6628d2bab1,0x231a8ae92a5781a3b6,0x83d3e7922ae6bc02bc,0x4dd77de4f2ebbef3ae,0x3c2e3103fc6e377da7,0x910bf792ed7a83fc2a,0x36644cc454d9f91f3c,0x6031f8d553e35e33fa,0xaf104cdef0bd5f83ef,0xff805e880bd1f795ab,0xcf2454a8cd1155501b,0xe334c7caf952366dc7,0xaa03a02b84c6aaa91f,0x2a33547cafbd4a9ad1,0xfa87fd788b1bde5fe0,0x9e6cf31fc038c40718,0xb19ad046335c53ca4b,0xc7a4923fd3e5669135,0x46ac669fb1aa9e5249,0x6cc66a8aa9f60319a4,0x80ce8d00bde231e926,0xb9f31fc336c48866c8,0x63219be2337479e48,0xef098f226633547dec,0xce110198bb17c9d805,0xe6cc7af15f86718910,0xc3394485699402f780,0x3d23313de33c223f7,0x57e940f0ce11f0cd91,0x9d12e51b367ef11e33,0xa448bdef0abc339c69,0x81e5084f48583c6433,0xa3e560786718f866d8,0x2b5e5c6322f7b4219c,0xb8474aba95752b6d1e,0x2a957480d314f95d2a,0xafee5c057c02a6a46a,0x46768fbc33ac65e4fb,0x397a340698f3e6034c,0x98cef101a62034c79f,0x919e62502be19e23cf,0x140ad3320867a897ab,0x5e0093e3093e4928ad,0x88cf71f7b519e6302b,0xf4405719f62447867c,0x27c92b15115fde2a33,0x4ae0d1aa0780675649,0xe263802f79531d5647,0x3318aa2a39067de19f,0x2215f0d031221a0220,0x4f2023a7c33cc493e2,0x35e0394154f302b58f,0x86798c0ad780e6bc87,0x1e48f0d0711a0a3ef3,0xafef151a16202b8d09,0x57ab279af01cd8a88,0x6a273ef2a46a02a078,0x25fcf32f57de1a1a24,0x1e791a1e204bed4351,0x1211558a3b7b7f0d11,0xaba598d05117ef0cf7,0xd02a3454695c6898ab,0x95bdb8badecc97ab7f,0xc957ab08af44f6f6fc,0x9119ea2e2aaec74afb,0x47934f8d071169f0cf,0xe2a346440571a2e2ae,0x6315ebc00bb15115fd,0x7c33ec4a8540f004f5,0xa2e2344c7de1a123ca,0xfde2a03944072881e1,0x2bd59255e039b15115,0x2f4f867e8b3a1503c0,0xe1a32234547de1a163,0x15fde2a03fc407f881,0x8a59f4b3af018fb151,0x373c332471d3e20072,0x1a362063a1e5723586,0xf3c9173cd2b91794c7,0x131e44cebceba69c6a,0x81e019f862d8f9255e,0x9a89fa89d786698a49,0x47e1a1a22ff7867f8,0xc1c1e805e8a7cadc6b,0x4f058c993c72622aa,0x9074d95e7922a274e8,0xad6f0d1d1b7bc4c9aa,0xf7a88675898de75df7,0x824758f4f2223d734e,0xd1d1b13b01cfbc473,0xee79f784e59b3039af,0x98de75dae7dec7e3fd,0x95a8cbdaebe0086768,0x8b1f8f2089dac63320,0x440f17902f7a8b038e,0xc33bc7d4034c6bc038,0xd0f197a7c340459a7,0x40728fbcacc6afc7ef,0x71d57fc0a3f6bc33a4,0x7f9981e480e51519d5,0x989a51d7fc7e3d9b3c,0xcfa59a7ca63d3e0006,0x2af5ef15c673888af4,0x86818927c33c46bcad,0xb11abd1fbc3444794f,0x173e915eaa8c057af2,0x4d3e0394f881e9f3c9,0x347c53ca4b9e58c7a7,0xa3f7c6a55227423342,0x6441e1e3484499b3cc,0x3b9d1c98faf58d2316,0x8d5e79221391a36206,0xefa34944d2346334fb,0xf44c7d7366cc6938ab,0xc488694880ce8d00bd,0xeba22aad5881ffa34a,0xf1798ce8d25137da56,0x487e34b45d487ea3a2,0x2ac3bcf2442ebc4e9d,0x635ba56ad88e8d2f1f,0x8f199a207a1087f0fe,0xf0b4aa34bc7caa1e80,0x888f27a3f13f1dac5e,0x645e753ea55f1523d9,0x8f22011e414642c7e1,0xfee635b3421ab6cd1e,0x623e548f4047a49fbe,0xab9947ea55f789931a,0x48a951a662aaa437f4,0x3a349c55f44554779e,0x5a769bfa0eaff5fe63,0x44669746988f95a769,0x1c22478cc6948d339,0x66ebbef3ae33f11e33,0x344ac0266cdcf089f0,0xe985ee095d5f421a56,0xd249318d62813aefbc,0x3a2f1798c68cbd134,0xcc05e880bd1ae78846,0x1d1151a6a24c9abe7,0x571d1a72268d37134d,0xa007e34d4499311d55,0x10b5524e9d009e0119,0x800e91fe6c69d8f3c9,0xdb264cf98d5a49e031,0xba4c3f178bcc6264ed,0x71a7a2003cb2fbce]) (by decide+kernel)
def stopd8_33:=stops 52 [0x778013a578008274ef,0x41da002283bc0046d6,0xf08778008db4ef0011,0x519de00236f3bc00f,0x430a77804010ef001,0x10021de31c0043b40,0xc00415e778c10010ef,0xcf0050219e002443b,0x8080778029e5780083,0x98d41de31c00c33c63,0x8019a578019aa0ef00,0xe0105a83bc01cd5077,0x6780c0a0e7018141d,0x41da99402833c90805,0x4450778080a0ef0119,0xe00a0619e00a2833c0,0x170ae0170af00824a,0x3c04615e77808118ef,0x8695e01da95e0230c3,0x2900cf1820201d600,0x2bc03b72bc04018678,0x619e30401433c01b3,0x55caf00ee4af1820]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 2173 1695 [0x31326ae89f89932493,0xd5abf78c62618bc5e6,0x13de23264c33695001,0xe9b2aa864c3a274ed,0x22a0e1d5bdf4993552,0x4aba955123a56da55d,0x457d7722b02baba57d,0x8cd18edd0554c8cc54,0x57ab255c3f7d0edcc4,0xa53d9a6aa9269570c0,0x1f900ea80e8bc5e631,0x4469a97683f676687e,0xbcc600990e9ac3bcf2,0x580bd1017a3cf99128,0xf312557efee63204e9,0x78216159aacd566ab4,0x79018d048c4f255864,0x411fedbf6dfb6c0268,0xd68d2ed2b01d0cd0cd,0xcbfe7cd5d79d74c98c,0x69ae70981e01d34d2f,0x982f0cc273a6481786,0x28ca9d910f643a698e,0x76634c6ec3f31899b8,0xa74031bbe1948bd260,0xd10986c9a233ef3b46,0x1baeabe8c18060cd36,0x1d9190cc6b9d203b57,0xa3421f518987e1f931,0xd5abf795aba178742f,0x594f6ad58be805e88b,0xfbbbbd3e3e1a317cec,0xf3cd329178bb31a917,0x974d0ec330bc5e69ac,0xf888dd54b7b763e69a,0xed31ad56eba4c3f26a,0xd4ab56e374456c4b4a,0x1d1799d34a3a7695f9,0x9d3a02f45d752ad210,0xf08433043d3d842e10,0x8bcc6701e9e9d2e862,0xd21d3863a768db2517,0x5bf6dfb6cc6f6dfb6f,0xecc674c561f8f7baf5,0xfa8c03a1f83a5603aa,0x71f92c8fd414ab33c1,0x1b1915f64ec9e015a5,0x5f84c6e930fc9eaf1f,0x219cebb42ff795fb74,0x6ab74243a40be9ceba,0x417d3a0efc6a77ddba,0x89fbe97a5e90e98874,0xe3190fc1a86f783ff7,0x3c5c46637a8d5e30d,0x1f87fef00bd1a655ab,0xe2ba348bcd087d4626,0xd2f4bd56afd402f453,0xb322a64c17d7ab7bf7,0x99ecff002f327c2f17,0x2656ad26261f87e6f7,0x6e76632b5746178bd,0xb198dc74645bd908e9,0x611d819ad5d00def5a,0xfb31ed99df7d74623a,0x7398d2af8d8d5b374a,0x9e618ea48e9ed48d96,0x32f76bcefbce80ae9e,0x4782b1254ab97cbb4b,0x288efbcea8cf9856b1,0x20757e6adcf005e8cb,0x2356af8c8f99735707,0xddb4e307c2230707d6,0xe79d79df79d741ea38,0x22374b9f30ecb997bb,0xaf9abe6af980af5f36,0x5abaf52b5863e6c5c6,0xd77de75d366339a375,0x863a56db746915e7cd,0xaab22b2f6bd4aba95a,0x722b5e015a8a3a568c,0x6994067de0d2631557,0xf03bab7edbf55d5c85,0xff101fd26377e00c5e,0xd8cc6f101fcc643f07,0xf91f734ccbe5e0792,0x9640a61f807c8fbda0,0x2b203cae25bf6dfb6d,0x407b903c9655ab13ca,0x5543c9647e4b63f54a,0x3c88047c7fc2c8a89a,0xc9269f6ddb009b347a,0x69be26c23fd0fbfb98,0xc67d934f92a97befbc,0xf47ababd23c0b07e0f,0x23c36fdfdcc6209868,0x78d355540f6ddba268,0x4ad4f1d2b6d2ae915f,0xc4622b02b97b5ea55d,0xe456bc02b54476f6f6,0xb738233b63b731539e,0x570c057ab255c3f783,0x6f27dc4f1bcaec8bc9,0x1ad98dedb4b3449f06,0x9f00ca7c9378837bc2,0x4f93ef4617f95d8b16,0x6dfb2f97fab94f83f7,0xc6f78df7f73426d5bf,0x7bfbcbcf9cb5e03deb,0x2c61f5bd2eebc69bef,0xea650e5f265f731bc9,0x43ef181b610fb6fdb7,0x43efcf39633ca3e78,0x8c3ef5abd2ed3ed253,0x1e4f3c5dd789dd7923,0x8f02d6fdb7ea928729,0xa7c04a9f2814f90090,0x17a3ef2bd7880f292,0x42b0762efdee6bc55e,0xd411fedbf6dfb6c026,0xf9581e566ab3559aac,0xf3ff9cb19e51bffa79,0x9e000648d1a9019229,0xfa99af2bf79ddd7999,0x6cb2013480c9122597,0x4569f20ad047fb6fdb,0x69f10ad32a55a7c964,0x60784944f2a07897b5,0xbf6dfb6cc6f532fac5,0x2ad3e4992ad97baf55,0x19d759d91578856995,0xfd5ca7c91c7efe4fbd,0x9bec7eeadfb6fd97cb,0xe6cb207bd78def04d0,0xecc9f7bfbfbd5ef2f3,0x1466f24cebaaec8bda,0xa18993b76d2cd127c9,0x989e378837bd6c067c,0x97fa99af2bf791dd79,0xd967d215e3b57ef265,0x815a7c95748ff6dfb6,0x352a69d3e31956ad3e,0x127da00c914aba0192,0xcd78abc02f47de57af,0x6c007af2431a4d1fbd,0x5f357cc0b7edbf6dfb,0xc6fffe560795f357cd,0x31f9f303cffe724678,0x2b4ca0172407362baf,0x5a3a56d568d22b2864,0x57f5a3a57d4aba954,0x95b7a3568d4ac8ac3c,0xdd2b8fdd2a6a56ae8e,0xf43499055708ec56cb,0x80555d5c856994067d,0xb8d5cded532a198331,0x6415ae71b0ac356afb,0x4a190ad3280c8660d2,0x339c2189db3b357263,0xa311d217fb9c6355a9,0x32ff5fe676cdfec6e8,0x9bc23b2335e10c1ba9,0xa57fa4d66fedffc63d,0xab9019a01c629f18b1,0x8037bea59f306277e9,0xd0f00718d78c6017ff,0x84562ed5d2ae1d900a,0xb5654ad868e95f34ac,0x59a6957d146ac05e8a,0xef3aed3ad23a7b9636,0x3a967c42b5da3315bb,0x552546b42b2caebbef,0x8ad1ca55339715539a,0x55379e48c7a3a3c9a9,0x4984d4210e4d55269e,0x9b2ca7965973a51f8d,0xcd53523927c9323500,0x36a9a98c8bb31a655e,0xf21c98deb21f3c8603,0xb531c2326788d44e50,0xcc7b1e325e05a26a1f,0xf77de764649dcbe5d3,0xcc97d79c97d3397f92,0xef956a79ccbdcf3977,0x9cd141cbbef3aa722,0x5e55590a4563fa79af,0x33b48eaf159092ac85,0xe1ba28cd200ca9a446,0x8f194f95e0630bde26,0xa7cf19f83319378378,0x46cd9fbc63313c078c,0x917bda15783a67446a,0x184ac0f13b03d07841,0x456bc6ac645ef2484f,0xb1ca8ab1cd795564e6,0x79e48c7a3a3c9ad78a,0xdd1c66f3caa4f9e553,0x35539f789a1cee9198,0x9aa65e9e52ca7cacd9,0xc860336a9aa0ca7c6a,0x3c1f3]) (by decide+kernel)
def stopd8_34:=stops 19 [0xc01415e6780882bceb,0x95e01dd95e00578c33,0x8830cf0052219e00e5,0x56a030c56a030c5780,0x2d0c57deb0c57de90c,0xc57bbd0c57eacc55b,0xde863ad88e60c75bbf,0xdcc18cbccefc31d799,94]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 428 1751 [0xf191199ad17bc1bbde,0xc0231bda74be5f6390,0xf00cead4b29f25c623,0xc4978db71f532c63c0,0x3cc7d786da8d4bcc78,0x81cfbc24bfd64bd3ec,0x1af2b3394fb4e46d98,0x80f39af18d189c8db9,0xea158ff1ffde7394f,0x5d601078854ad72c10,0x9da4718ad049554241,0x2644dc3100654d2231,0xabdb3e33ea35b818c2,0x65c6636ec4c64daf0c,0x467eaf19c3c672f23c,0x1a256a13366e7846fc,0x4cfbce91e173010dbb,0x4b63a1e07f7b22f285,0x53a6746c9f19a9e68b,0x36829e6890262f8bfe,0x22429e3d86f709094d,0x2fa69b36668dbd1e79,0xabc0abb03814f5190,0xb6b182f426a91e040f,0x1711f4b1b374fca669,0x71d1a2c5d1b4b2a878,0xad67250fae754f46ab,0x1b8c886d16ad63ab51,0x4c648b50e501610f35,0x8b21c91e5a63acd40b,0xa4781b3ce69f94e8d5,0xb1923593c07a35e09e,0x66a9e73cbc62729f2d,0x64394f9681e79c8403,0xea9f2dd3ce58b69ca1,0xd52123583c07435c09,0x9e646ae72853d60b64,0x47e25a]) (by decide+kernel)
def stop_d_8:=(((((stopd8_0 ++ stopd8_1) ++ (stopd8_2 ++ stopd8_3)) ++ ((stopd8_4 ++ stopd8_5) ++ (stopd8_6 ++ stopd8_7))) ++ (((stopd8_8 ++ stopd8_9) ++ (stopd8_10 ++ stopd8_11)) ++ ((stopd8_12 ++ stopd8_13) ++ (stopd8_14 ++ (stopd8_15 ++ stopd8_16))))) ++ ((((stopd8_17 ++ stopd8_18) ++ (stopd8_19 ++ stopd8_20)) ++ ((stopd8_21 ++ stopd8_22) ++ (stopd8_23 ++ (stopd8_24 ++ stopd8_25)))) ++ (((stopd8_26 ++ stopd8_27) ++ (stopd8_28 ++ stopd8_29)) ++ ((stopd8_30 ++ stopd8_31) ++ (stopd8_32 ++ (stopd8_33 ++ stopd8_34))))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_0 stopl8_1) (LevelN_append stopl8_2 stopl8_3)) (LevelN_append (LevelN_append stopl8_4 stopl8_5) (LevelN_append stopl8_6 stopl8_7))) (LevelN_append (LevelN_append (LevelN_append stopl8_8 stopl8_9) (LevelN_append stopl8_10 stopl8_11)) (LevelN_append (LevelN_append stopl8_12 stopl8_13) (LevelN_append stopl8_14 (LevelN_append stopl8_15 stopl8_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_17 stopl8_18) (LevelN_append stopl8_19 stopl8_20)) (LevelN_append (LevelN_append stopl8_21 stopl8_22) (LevelN_append stopl8_23 (LevelN_append stopl8_24 stopl8_25)))) (LevelN_append (LevelN_append (LevelN_append stopl8_26 stopl8_27) (LevelN_append stopl8_28 stopl8_29)) (LevelN_append (LevelN_append stopl8_30 stopl8_31) (LevelN_append stopl8_32 (LevelN_append stopl8_33 stopl8_34))))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:1787=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 179 179 1787 0xffffffffff 0x10000000000 (ofL [0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000,0x10000000001,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=1787) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 39 [0x2fd4e8ff787fbc08bf,0x23f921fc9022fc1089,0x87f4c08bf044ecbf13,0xc0227c17a2fc658fe9,0x14e2f8d022f815427c,0xb022f81222f88022f8,0x1522ffa022fc11e2f9,0x82fd6022f481822fc,0x22f47022fc1082f41,0x22fc1642f41162fc7,0x1c2fc1242fc5022ffe,0x82fe8022fc7d822fc1,0xef822fc10d32fc14]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 2831 179 [0xe85750a1d0a04ba05,0x65050c0670c0670e85,0x50c0143305a798c14c,0x32319c01431450c4f0,0x20c832374900cf0e88,0x98ce69a1bbc3234d37,0x280e105319c334a3e6,0x3837004290a23ad01c,0x8c86286238203a9e0,0x8e4b3cb4e0e9c113c7,0x70d38371c60acc899b,0x54b9417580cf7fc06,0x5972d2cf5e38c15ceb,0xf52c3a9780b4f025b8,0xa64b819c352c3a966,0xcf48f428742eb42862,0x2d22a65a8286033874,0x458a28760b2e5a4597,0xe63e8238604b019c01,0xee8543ed014c670cd,0x3387428742806e80b,0x28620a1a028603386,0x163f80a1982d3c1da,0xb7019c0143a179fe7d,0xf2ddd17b77976f6f1f,0xb6f1f34867363e6876,0xcd343b70ddc205be19,0x5179f0c50f9f005719,0x45e7f9f14537145e7c,0x86967e7c5e7c537371,0x2d3c3163e2866e2862,0x4e4618a18a2f3fcf8a,0x1da1b83b43378f9b80,0x29a3676729a38fc7dc,0x36767378f9bc7cde85,0x32c230871f8f8432aa,0x846cecf458469672c2,0x628bafd7a450dca0a5,0x33dff019c34287428,0xa6f1f3773c143105d6,0x9c334de3e6a59cd8f9,0xa7d3d26f2ec5373731,0xba370e8de9f4f37a05,0x45819c30a4de3e41bc,0xe1d0a1882886f5cd12,0x22d19017de0338780c,0x514337c050c414dcdd,0xdc42e480e40670050c,0xcdf742e6f680a96740,0x722540547742c5f742,0x830050d0143019c3a6,0x34300dd05a79a20aa5,0x86cf0d9e033a02d3cc,0x621a199ce59b87d906,0x577e00bcfce66e6bbf,0xbef0a2bbf15df8aefc,0x1483812bbf77e29a68,0xc3f78de1842684d09a,0xfbbf0869e1d3cd379b,0xa6fbc18fc7ea549bdd,0xb2b3b3cae36df3bd69,0x5de51efce3430f83f4,0x967125a16567679433,0xa143a16da15c80b2ca,0xbac067bfe0338628ae,0xbef063f1f30537a9e0,0x698ce187c1f834cf2c,0x81526f205a78166774,0xa66f410e832e821d04,0xa1707ba16da14818fc,0xd0ae4b1f98ce404ffb,0xd1bc0364154b0600a1,0x2b1286a4a18b0c5a12,0xe4f742edf74290b1a0,0x2f1fd0a83dd0a1f42,0x740a18028600a19828,0x9b1f8f80ce00a18a28,0x8670cd0e3e6a59cd8f,0xe8524e348a678cf7fd,0xf742fbe85e5ee85f7e,0xa18028660b2cb42ae,0xe3e914de28a1b02860,0x9619a1c7cd363e6c7,0x2023169e1d3e5cb318,0xf62bcf629a7fb1787b,0x86e76cece77db3b3a2,0x62c7c50cc198c1aa78,0xcd42e7f4ce7f9f8628,0x3a7d3c86659a587460,0xc0663e68f88c86053c,0x145a7c828ba45659d9,0x5ffec516dc050c0143,0x26019c01431450c5f0,0xcc670ec68f88ccb359,0x466e6f2dc2b8b68d32,0x1f62d3c3a79b9b8a4a,0x66cc6cbdb3b3b7f62d,0xc5968fdb387c3e6cc,0x63e1229e2871f14dc5,0xcfe9218f3fcfc31431,0x72c3961814f37961cb,0x9bc7cde85cfd9d9e58,0xcfc34d3f3f6767378f,0x8fd02eba45cfd9d9c4,0xe50574828628b4f105,0x28628a1b829ff198ce,0xcf68fd8de3e6e03380,0xc6996633876378fd92,0x21e9ec52c631658a69,0x38cf38e77b67025a34,0x342684d7fee50f87cf,0x94f37d04de10866861,0x979fd4b9fe7e2f4f08,0x5869a7dad2c30872c3,0x814f0c21c7e5959d9e,0x5a45329d0b2b3b3ca1,0x782d3c01430050e417,0x8421b82a0f1d33cb2d,0x963e18fc7c06700537,0x298ce18438f8699e5,0xcdf8dc2992c4169e6a,0x47073750a5cc742892,0xcc9740b4f025882e8c,0x4bd399bd1a1a65e04,0xac730cd35c9727348a,0x169e043992e9e69a00,0x3c0737a343a3429348,0xa5dc742ebf5e915ce2,0x8d42b82e90c7073750,0x92939802f04dbfba16,0x105a79a80ac730d4e6,0xdc66e28a9e688415ce,0xf021c4170f839886e5,0xd0e026937a168d40b4,0x1806866906f2e8d0e8,0x6986e873039a39d82e,0x343a35057182b80152,0x577ec01697b10543a,0x85229bc7cdc814ffb8,0x378f8457769179658f,0x1743a3205cde00b861,0xe40a9d7f5cd340150,0x32e8d0c0348169f0f,0x98d1a45d45a327c070,0xa7f1c1cf5f5d2298b1,0xb61385ee85a350b40b,0x6a39882d1a28a69a28,0x7d3f5cd358e61a9cd2,0xd7c387873737d7f5fa,0x1a6f36850cd0cd0c5a,0xfe31522f56f171737d,0x3376337373a6370ae3,0xd7b139b8a08cdc5372,0x75fb170f15448d448f,0x5f175f9fec5bdef5f1,0x57ec993376bec58def,0x3e69bc7cdc0073fec5,0x9a6f1f345edf6f1736,0x5016b98b8bdbede2e1,0xd0a7d4600b41105a78,0xd8c0355f4299f1d0b6,0xfb590963fb7dbd0949,0x3d802e4f742842e0b4,0xcde821d065d043e2d3,0x9a109a684269a10c9c,0x35250c5862d0174026,0xa4df4f37d3cd485894,0xb8c539e31458a85462,0xde42c641bca68cd34a,0x7b1747b162c037cb00,0xd1b81ec5a1ecd8a6ed,0xde18b0c5b86f0e437,0x8165cb00200ac1bc35,0x269a10d1b46f105484,0x1474fca669a109a684,0x379f429af1d0b6d0a8,0x553a3b7dbd094a58c0,0xde5a9fb005d7ee8572,0x1286a4a1bbc377d1ce,0xf00ae1bc3505a7902b,0x5adec01777b10510d,0xbc350de18b0c5986f0,0x658b2c3961992e8cc1,0xcc37125b9c8b4644b1,0x28e51c76e5646cf162,0xc838e9c883c3c918c9,0x16a5d3c89664cbf7fb,0xb4cb3737325f2f624b,0x961cb34c2cb0992dbf,0xd53d23d33c58b10dc4,0x8614cb8f806e996cd9,0xf2e58b8ba65b3b3a65,0x251d437225872e5806,0x72467c469e52404ba3,0x33196ba8b5c9991a7e,0xfeba87cb9c9fa7ee72,0x654469f96319711da9,0x6b2c64b464cd9da4fc,0x563556322236644b2c,0xf6583dd15192546225,0xc9fa7f4f34b9629152,0xe7b4fe4fb24fe5cb14,0xd318f7b32bf60184e5,0xecafb97e5f34a5f97c,0xb3a659b3a766e76623,0x14b29601bcb966f2d9,0xc820731f28f94b962,0x67293393394a4120f9,0x4b145125b83125b322,0x669567fa962812e9e0,0xb67a961a961d4b0c09,0xdb1a03191312e8d2d4,0x731b3c58b223563779,0xe464f4649472c23779,0x355e324236644ae46a,0x604bb5edc9664cb55e,0x926f6667ecc6425c4f,0x12d9b3a6691e99e2c5,0x47019862ca3e8239b8,0x3d26e28a21bc7c437a,0x4dc51526e28a937a7d,0x6f1f20dddd9b9b866a,0x4ba34b46ecf46e1852,0xd5198e59139c96c640,0xdcc18cc98edb730df5,0x9a32a7a7b4b08cb88e,0xbdfef2623a7220f0f2,0xf98c44c663ff495188,0xddbdaf656e21b9ff9f,0x8bda6f693700c27333,0x6754ecd99bf663fecc,0x841cb0ca59bcb49bb3,0xd342142d4e454e81b8,0x469e91d1ae4b168d0c,0x6ad4f12ce4b1fc1cdd,0x821a65d9cd0f2ce4b1,0x82c4a1b12892d894de,0x58d0d8c8a5cb49012e,0xbf1be34212238a334f,0x71a6b9c97c656da2d0,0x7c655c652cb6da1fae,0x45af593b1ca44b7c6b,0xbd1ecbb7ba2a324a82,0xe6972ead47dfb7fdd0,0xec03008f2e58a6b5a9,0xd162e822c2169ecd83,0x9b314584269a10862c,0x2e5b3ba235ed9b3a95,0x20c241fa92125972c3,0x5a96920c8dc8b7b237,0x2892e3e24b9654f312,0x1454cb140974f0258a,0x72cdea58624b0cd4cb,0x45c5d32d9d9d32c39,0x8cd3fa345a3e79625d,0xf2997c6f8d0879e4eb,0xc72f3cad91ad919671,0x5f0f6e4b0a65ebd652,0xecd93ec26a12ecfb02,0x3f1f52d1be822c2179,0x3f53ccb2892f5da65e,0x866881a940c7861f4,0xed408a05a9e0585144,0x972e8bca66f410e826,0x258fe0e6ea35018e8d,0x4e76f2c41474546a27,0x90b3128644b2c00a4a,0x86e2d1a19a6a4342e8,0x4f12d46a27250f839b,0xdc3a08bc58c3716ad,0xa3752510de5843a253,0x4129ba12861]) (by decide+kernel)
def stopd9_1:=stops 41 [0x4214bf0008af0008bf,0x7bc7f0418af0418bf0,0x8a11e5fa0f1fd068ff,0x1e5fd011e5f88f385f,0x88f10a5f8011e57801,0xfea447f043f88f0c57,0xc5ebe105e98b1fc768,0x85f8a7c5ffc7c5f8e7,0x5fd07c5fbe385fbe4,0xa5f807c57807c5fbe9,0x47f52a3fbe0c57be10,0x222f984e2f8e98fe84,0xb02fd8522fd81e2f98,0x7302fd8082fc81]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 2210 194 [0xd28b8d70769b58f41,0x1340fd881c913737b4,0x289baf5aaa9b9b821f,0x41338f955412a8f812,0x28407134dd7ac13b88,0x2f8d341038f80e78fa,0x65081a2102c42048fa,0x943cdeffdfc1478f39,0x1f1e838f8faf582ab1,0xdc705b23e82c91c7f7,0x5571c18a8fa0be471f,0x1555065220c9c71f1d,0x7c7b5b1f1c1a288343,0x38a10446d6a7840f1c,0x8363109a1342003e3e,0x4c4de0e2c42106fa26,0x44deaaa0e6442aaa0e,0x10841510826269a0e8,0x94de6f1420b884269a,0x9b83c51076626e6fa,0x20fd47d07ca3e83df1,0x7763ecb083220ff44,0xf3e72841d1083632fd,0x21083e21373709bcb2,0xad5d1bcbcf9a650842,0xd731717084634ad2ae,0xb58f4ae5959d9c2128,0x3737d40d38b95707aa,0x9b82211540fe881cb1,0x4215884291084e2a9b,0xb5610c442178842d15,0xac3d5effdfc1488aba,0x2bc7c7b1eec7b055a2,0xb6c55059638eae3e3d,0x831715417d8e3ab8e0,0x8e10d455086638eae3,0x37541a88aa0d3452af,0x2a837f106d620d9455,0x45508762a84391086e,0xdd3fba569fda7f610f,0x8843f137078e20ed44,0xbabab088a2110c4220,0x584211080a2107c55a,0x8abab8447156ad5d5d,0x113442258886eac224,0xa4de9f4f49b8a2886e,0x22789a93714549b8a2,0xc40379746e114468dc,0xc812d73a3708aa2114,0xe37c684221ba794901,0xe329107878293124cb,0xf4546495048b5eb055,0xe41a38fa0cac7df526,0x68df41379bd26e0184,0xcb2806e217be898fa9,0xa20422b89a206a54d3,0xa4201bc502d4f02c28,0x8422d8845910026f37,0xf298453108422e8cb4,0x2ea340ff8d1b6d1ae,0x2504d23468257134d0,0x6059a3567258ff9f32,0x2356065a265817e881,0x6f1026f37806c96069,0x7ce34137160edc4590,0x110841f142507ee210,0x22f89a10c129b9b842,0x582318dac11844d084,0x421378426f3784651b,0x6d108d62108d22119c,0x2508aa21084420f884,0x81a9171ae0ed3685f2,0x62682011039a26e6f6,0xec14a8f39653737044,0xbd60ac4650f3667b99,0x88bf617c5fa08be2fe,0xf88bf617c16e8d8167,0x9a1001cdc18c8d817,0x7cb283811341b3884d,0xe0f2441dc89b9bea53,0xd0972f3e72cbcf9ca6,0xb82f52b9d2e5b0e505,0xb994f4cb5e3ac17f25,0x12084096e2714b9660,0x7902e9942388c3846f,0xa5901ce82fa53c417a,0x23b884823a88473110,0x505d41b500994f305c,0xf40e94fe2508e23417,0x2cb48423d8cb08f232,0x67842188989423e891,0xb4096e7092f523cf0c,0x73c9109e79c84791a2,0x47f122425b8c301e1,0x821490483109022a1,0x7b1a2b6cf0c5e10865,0x633c210245e725e104,0x392b9c206d50581e78,0x2071f1e447c0a41661,0x7505d41b5cf02e798e,0xd1f08af580108e6341,0x204243884851115847,0x3cf244272e4a11c47c,0x29042610b16442c584,0x50f87c2448c12d53c1,0xf5e15f18e22bc7c796,0xd2b08ea34add4add4a,0x72a2b091a34ac2458,0xa5091e242b4ca01724,0x808248891201718660,0x896cf0dc10815095ab,0x22f801560781425d0a,0x2ea0ba836d01a05f10,0x857202b84a4a11dc68,0x74685750a0844685b6,0x3dc17bff4cf52d0a09,0x2d3e9e9169f4f48a05,0x465a82e6f0841a98c8,0xcb2cb07e62137960f0,0x884dc22a8845310d0b,0xd01c280e145905c202,0xc4ae7682e010a414ba,0x42498d38283801761c,0x8c2882e99547082e99,0xaf8a630a2ebe28baf9,0x65175f0ebfaf8a2ebf,0x71ad338d680653c179,0x2125c68223212544c1,0xd10814e126c4260932,0x2e99425089824f8849,0x155f155f155f1440a8,0x7928a2cb48454855f,0x94e2129442518802f,0x2ac4c96df388084a91,0x134be4aef049f11021,0x2110d5afc3c38b84ad,0xb8c606a6220bd4b44d,0x5f175f3185505dc60b,0x64257898293180e617,0x12d44260966212c444,0x2e832d3e04de10982e,0x9284b710c88e29b152,0x8a9284bb11612e445b,0x5f898c84b31989425e,0x60c24b718c44b0d182,0x7912d8a7a47a304a31,0x8d1826327c962d4ba,0x62884c31f191701826,0x6940a767029c214982,0xc303c1131a4a7125b0,0x28d1b5a3068cea306b,0x6018550c50336d1825,0x425c8e861394fc93f9,0x2e4642638d1829f3c6,0xcb70cc4b084496e309,0xc583392d8665cb31a5,0x835792d86691e8c129,0xc132468c1a379e322c,0x4030a552e8c1a33a8,0x67884cd150c132c403,0x6718637529c214982,0x2829eda304a9160da8,0x50c2736e405b9ff886,0x1e1909a22cf8c84bb1,0x102e7301af0c0fcc42,0x9960184b2062825b6d,0x84c349284d313101a1,0xa21125b92cb96a7860,0x86580172584224b09a,0x23352c26c8892c26b8,0xa341725992b3b3cb96,0xa435e4b97c95d41092,0x92c2688812e0942578,0x453108589426d89128,0x50424b8d06da0b8408,0x1d7ac45612ac7c22b7,0xbe21374440849f1f08,0xe3fb8e637a1c782509,0x3e3dac10aaae3d04de,0x52109622e4b8f8f6b6,0x509c621384545612f4,0x442109b62135052692,0x4c1098ccbf4c696139,0xacece139c6096a9e09,0xd2b708ac22a8ab572c,0xa4695ba9584991a57a,0xaabc781584eb1a5613,0xe3ab8ea995c736398c,0x2b09da2ad584b31715,0x40642788982778a4ca,0x131800ca13cc485699,0x13a34ba3242ea304f5,0x556ae0304f7131880d,0xac95031692d7863752,0x5591e0509743312d1,0xb1a0db417081080a22,0xf98d608bf04aea0849,0x96a2c4b4f4f617ec2,0x7c769e0b5e4b719225,0x3f2e5b9d2e5b9d2e5a,0x273cf05529e9a6e3a8,0x52e58852cace005b40,0x104fd1b104fb109f22,0x45d7ad2284ff1a1420,0x4f3c16a9d67f7feffa,0x6802c2818cb0a0232f,0xc43e0a0a3e011dc00b,0x3e728509100570a141,0x409700a90f812819ff,0x24b145225a82cb9691,0x20a1a2142c49c96e0b,0x111705aa60330a1e36,0xa2a228b2c414289885,0x60b4fa7a02914fb050,0xa322145c442964073,0xd1605aa60330a36362,0x3fcfc01428f8802851,0xec169f4f0054d3e817,0x51411c2918cb0a4232,0x14ac4214a442938852,0xe4b305025812b3b3ca,0xa4a854f80ee124d48a,0x41390f215780ea10a2,0x182cb34415d078460a,0x2cbf01c5152428ae1,0x3429689ae1390f215,0xaf91e1306d82e14bc4,0xe68803522b9af98281,0xb46a341a98f80e0079,0x301e03d0b46d0b46d0,0xcb02e41b45213035fa,0x29816398531143981,0x69a28ac0b37902cb08,0x1740b2ed6b2514512c,0xc94a8214cc4c17a58c,0x6250a6a320b63]) (by decide+kernel)
def stopd9_2:=stops 42 [0x6070bf14c0bf6058bf,0xec0bf6034cbfa0c0bf,0x14bf00c0af00c0bf3b,0x87f6018af6018bf602,0xf7123fb851fcb18ff3,0x324bf19258bf19220b,0xbe19218af00324af00,0x17eb0d17e3647f3488,0x17f68d17e68717e684,0x1766be1766b217e68b,0x345fd61fc418fe68e,0xa0c579a0c5f8034578,0xfcb38fe4647f42a3f9,0x2138bebe23f9ab1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 2126 667 [0x9a6901715f305015f,0x8a669a109a684269a1,0x514d34514d34514d37,0xabe60b24a28a258d34,0xc316e79657d5f48aaf,0x117b1804c4a1a92862,0x77dd16ba892dcea97c,0x8842954bc08d215b44,0x88c93b30b0a4ace75d,0x522025c05cf245279c,0x46d10688522825ba88,0xfbe08de020c2928fa8,0xddc0421ff9a42b688f,0x79ca84253a3b30b80b,0x6e754b305f0453c601,0x54b205d84190adb449,0x5d1288e92205c8429,0x12c408a2881911f029,0x94ec2d01d825022913,0x2409b8580baf2d2157,0xb0490cba34534d084c,0x4f2ce10b452d02af29,0x31e0954217c5faf0a,0x4f758f6d63bab1fbfb,0x5898e7bdf84c77563a,0xac7143131c5f098faf,0x39ed38e1131e5ac70f,0xc7e77eed0c72dec0c7,0x8426879e4888e450d4,0x84d355555d855561d,0x8b22e792213912534d,0x184309104c2162c885,0x10b8b874cd246334ca,0x3fcf6063cb287c3e1d,0xeac753eeb1f5ac7756,0x758e1f58e1d638758e,0xec0c745ed38eac4c7d,0xed5e79221390c0c739,0x5c901c80ac3543223,0x30c883019bbb17e1d8,0xb00a5d13a885a27513,0x1f1e0234da0d10a014,0x20b8552d17b823780b,0x82965d08c960233eec,0x116d6605f10228a204,0x7e03e38432c0161938,0xbf61a17d3634db58c1,0x7c8b182ccb312882fa,0x1b77c0b23cb19f61a1,0x17c210e85f82522a76,0x3bf7618b16190010c8,0x42f96118be2f912e3f,0xea17da7ba17eda17dd,0x5f0882fcb42f87d0be,0x9109ca5f600beafda4,0x5b8e805708094d0f3c,0xf05725b8cf2e5b9d2e,0xaea46bdc152cf5e388,0x6796850e850d0a1d0b,0x69140d7c02a75ea0a9,0x661da51fb5cd7a028,0xa5d2d3a8a86a00b5cc,0x8a2abb20a9a89c8a42,0xf4f3566cc8998a18b6,0x66456ca54cf5a86b50,0xa28b2d368a9b482005,0x6da25898a556808f6d,0x4303cb534c5159df83,0x9d4b5256dbaea2ec4b,0x5dd43870f0e00b2fa9,0x145ebc074d98d6016,0x804fc8f1a80f26aeec,0xe80a643b82a1a9828b,0x60dac00a9275e6b0f0,0xe1ed6a8752d8058775,0x4f9f429bb4da2794e1,0xc05a20b2804fc831c1,0xa1ab69cc530e4b5cf2,0xd7ac4d49dfb0d5ddd5,0xf7f4db1f12d377e12d,0x86b8f8e9b6bd69b7bf,0xcdac456b5b6aaa955a,0x93b6d2776ab5691a91,0x5ae79a894c993b589,0x896389630e99a49066,0x55d6b4e66cd9d9c3a2,0x7f4ea1d6a1c9ad3bad,0x74ab2c472c469d7bff,0x432351395495435c7c,0x33b50d449791335435,0xe12dd40f2d66191060,0xc727c746beeead0d5a,0x3517c5f4db5eb4db27,0x6f6315c24d32350394,0xa975aebf5e188e0e85,0x31c180e0c883a21485,0xcd8707b1e384643143,0xb96e53c9dd794f6644,0xd7383343339c28a974,0x87f3fcfc2686686684,0x83343a3538c6cff3f4,0x3fab7e7f9f8746866b,0x90cd747c4665b8d4bb,0x673ec0abfc742d7301,0x2a0aeed0359cf8600a,0x9720286291e3a5b1e3,0x321d0b681e321d382,0x4e314c61190f80ce7e,0xed7746966338e335f7,0x7d8643a35a93066320,0xe135f11c46bec2466d,0xe322e41add986401dc,0x2350d81e321d382079,0x5f60d93f7c0b60e361,0x5a1d5a19b12d73a4b5,0x84037aecd9ac2388cd,0x1b57a02c3c11c4304d,0x1b84e19b369b40361d,0xefc340531dfb82b04e,0x37a8c123cf0d6e82b8,0x957c8f194bbf4050c0,0x1e1edb52602d315f81,0x3182af85057cb7b57e,0x2c9439588669dc3876,0xfdb0afda22bec5c62b,0xb526080af9a93288e6,0xe8c1da213e4e4e916d,0xa55f0e95fe798c470,0x7d24fcb4af87e4abe1,0x89c0643b4c1dbb55f5,0x5cea16430600b2c016,0xb64a31582750c19841,0x1a047d0537ecd60bc0,0x1b12d918e5b8ce04fa,0x30ecd6a5da4b738c96,0x290e4a3d0e0ccf1c23,0x7fec9c67ff038371c,0xcbb311f697387fee73,0x29ecc899d0e0d8708c,0x5070bb21c1a725f6e3,0x8e9ee7243f2d383a70,0x69d9897b31d5e53d94,0x53d99167f9f91e3846,0x5b6866c3e09b49efc6,0x80e277e0cdb9d6da97,0x58e9f9fe7e90fe7f9f,0xece7b75ae75b5e53d9,0xc9c9eddfbc4fddae31,0xb69bba72bb47470f87,0x7076f83f008eeb6d75,0x68f1f3fa27acfc3e1f,0xde63b9c26388e131d9,0x629eed4b820391fb01,0xefbb66347cc6c776cc,0x76bd75e3a587a38864,0xd2efc23a3e2391df84,0x9a49c3b50707d3a501,0xf0e8b3fcfc3a669231,0x384c76763c766cc3e1,0xe55ec07198ee7098e2,0x8341c23219834b9580,0x9707d3b5d383a70783,0x8cc1b6619106033776,0xd90e12d976da8383b6,0x5b4b1a04e975b6866c,0x56a5c101c6e02dced0,0x3aad4f8e911ce7bb4d,0xb776b942701c47dda0,0x86038331803661390e,0x17d24eee76e0c075b6,0x2e7082f88e105f69e3,0xf1c832101cd7da5c07,0xb905af2588e0fa74ae,0x28b2e58a2cb9628aa4,0x9620b4cf2e58a2cb96,0xc866ba3ee725b82cb,0x2c8751e4b6a6316b98,0x2e5e1e388643145853,0x28f2e5d33b9d2e5b9d,0x670d38311c7bdba015,0xd78ee3c17580cf7fc0,0x1315d4792daa8c54b3,0xe75792d34c204b0c4b,0x4e4f21812dce0edf07,0xd87402cb96967940a7,0x1c967af1d2782c0cf2,0x961cb51c84b21c04b0,0x4751c2d8e4190c5169,28]) (by decide+kernel)
def stopd9_3:=stops 41 [0x1d38bf9c20bf9c88be,0x138af0138bf9c58bf,0xe3147f9c18af9c18bf,0x5facb05f95b1fd3b8f,0x5dd82c5fdab05fd810,0x5780b05780b05fd838,0x3c8ff7cc7f443fd80c,0x7f7d46f282379411fd,0x43417e764b17e38ec9,0x40417eb0817e42917e,0xfed102fc80e2ffc0fe,0xfc5102fc8642fc8162,0xf901a65fd0205f96d1,0x205]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 2258 362 [0x9e87682a65e02eba45,0xb31807259ebc7582a5,0xf81a5c3c3b02cba34,0xd80f419ce48ae703f8,0x523cf1970521cc0a1,0x8a2c5a8284220b2ed4,0x586299e238a28b162,0x3119ab431a8996d96b,0x2b14c31b8c9689e5,0xad46021e0165d5836b,0xaf89e538787b5a1e1e,0xd43ca7cfa143128d0a,0xa534998f2c18cc4516,0xc69c1a755ac530c722,0xaf588e0c563ec1c187,0xe9d2c31d888e97e11d,0x1c142c6ac1fb2d383,0x56b112aa912aa90ec7,0x6306371b48711cdac4,0x993b5899331831c8fa,0x69470c7a3699e39464,0x466e4618fc699a48c6,0xd59b367670c823446e,0x218c8e0c4234e574ea,0xaeba707d383228d383,0x54876380e0a1a34a86,0xc92260c8e24384e552,0x25880cc31e8a8e4190,0xb65cb12d6619344883,0xd6db2edb4077967384,0x47062d1b68753f29a5,0x6df1d079621de53084,0xa193c69c65321c18f4,0xd17065114b90b39d6d,0x31a7069d6da0537063,0xe3560ed2d383e47062,0x9f1903921c2f80e0a1,0x5443298eba99af629e,0x9136db75d432b89a19,0xfcff3fb6d0cb626865,0xa7ebf5ea53f3fcfd21,0x97c4d0cba229a26bdc,0xab7e7f9fdb46db68a1,0xa198c43308dae6bf3f,0xcff3fb7dbf50cca36e,0xa1635f29e9d4ca7d73,0x34886671b75d432b8e,0x5235ea6acd99133b43,0xd07eb50d6a19ac44f3,0x4754dac794f664559f,0x5b1f048b750cde219b,0xdaefbbe1f0f93db686,0xc44b43398f96867114,0x67e1f0feb6dbaea19a,0x148e7f3fcfe83e25a0,0x2ea40b86a197445d40,0xb50d6a19b46b50cea2,0x89a89e0ae73ecb354e,0x4d433b88b46a631482,0x48a19e4685b4553515,0xd53a661f0fa45cff3f,0xb8eb0f0e19ec75301a,0xfc5c19f444d5cd7c32,0x8681135b0e28a46a19,0xd334933676983418c3,0xa865f1353a8b8b89af,0xb344fd6a1ad43378c9,0xd4299aa00e06ae6bec,0xbf483a7cd4c6a2101d,0x5a6ab43338d5a60a23,0x354ead0d0a22da40b2,0xd505b6d73c15477ecb,0xfab43448e968687102,0xb6d4b21a2c40143f87,0x36840b4514a85109c5,0xb16b8af865b1b61e1c,0xdc3418c3868d1b7bfb,0xf44e50e562727a17df,0xb43348d5a043d0a02b,0x6a8afcb6d13ec5bcfa,0x5b6db5a1c501dee2bf,0x6868f102da27c9c9e8,0x2727c9f27ab43488a9,0x444d483ffe3514cd40,0xd0e36a754f87fe19c,0xb50d59b322676868f1,0x1a86611ab42263b322,0x7c25baf589a86731f6,0x6869510d26225a19ac,0xbe6381aa98f2d5a1f5,0xb686911b43448d5a66,0x636c5b61a64434b8d,0xcd59b322662869b10d,0x605ac6a1a7c434e8a7,0x59fe7e1a84699a4906,0xc4c766cc3e1f0d4634,0x6a1a9464d43318d6aa,0xa98faeb50fad43538d,0x6ab10d52266a66381a,0x59b322661abc435688,0xb31019da26a1ac454d,0x5ba81e5acc35a89106,0x3e4d43328d5a148be2,0xc8d40e40d5417e5ab4,0x5e917502c1ab36644c,0xd6e342d4bd7ebd228,0x168ee8c83aa3a67e85,0xb80d74150a7902d38c,0x52eb5c152ce86b885a,0x4286b91a142289ae9d,0xad5ce0a9d7905487cb,0xd7119d5c68060f705,0x91aa5daea0384153cd,0x76206a9709a89c8a42,0xe719e6a2321af4450d,0x44cdc7507ebab9daea,0x1c516b5f5d5ce00566,0x171f1c5171f1c5171f,0x6ad7d7573920f49fc5,0x61450d823e1450d7e3,0x31450d723e1450d863,0xced7573b5d5ce1354d,0xfe6bd383c3f573b5d5,0xf7a43d3ef487fbfdfa,0xb8e2d6bebab9c00bef,0x51ad7d7573b54b3e38,0x78787fbc50d8e2286c,0x7383c3f576ae4ebeff,0x3af26bf78787fbd0d7,0xa75d6bebab9c00a995,0x1ac0d532d6bebab9d6,0xc0a1088286c91b2029,0x86bf1ab082e850d762,0x17d1a4b00afc05c13f,0x7a14c017b1e53115e9,0x6b91ab06d60054d8c5,0x4c4e7a7de8c043c028,0x1f11cfb6850d7a2279,0xe580e7e84f840b06c1,0x182a6c673d0a607b99,0x416a5f04a4b0d96241,0x90961b3464f0ac1689,0xa2081e106cf1a71b4b,0x4bb1cc4b01d2106d11,0xf4e0daa34e0da62444,0x2972ecf08170890548,0x688347846038402348,0x439f05c6342c841b5c,0xb673e1b6445139f305,0x6c79f005d7d7a15c20,0x1cf89aa311f88c461b,0xa1442d5d67002ea630,0x5cdec5e7f9f535c5d7,0x9fe1b746b9f0a79f40,0x1186df1a14d908c469,0x1188c3e02311e7e023,0x4b80d437088a6435f1,0xc38bebe6035f605d75,0x66cc1b9461c371898d,0xb9475fd7d9b349336,0xebebd6bee435f05ce2,0x77245ad69d4c87c9af,0xd7c206be1b9c75f878,0x5c06bfa88ce8840717,0x5f264d0d7a26216aed,0xea9d21f2d6be1ba46b,0x2e5d94f0c623a53e81,0xecdcde5cb71ae0dd63,0xa1bb44d09a91737bfd,0xfa43f9fe7e13437789,0x436d88a68a68a6e7f9,0x31a3437889a286e713,0xea32f3fab7e7f9f86f,0xf966cb0dee269bcb0d,0x70df621be44dcfedf6,0x7f9fdbede6e1bf44d3,0x160bac41748a86eb9e,0x86ff1605abfc13abe0,0x361a372e8d868dba8d,0xe2c38b0f42387011a,0x8a136100d86f11370f,0xc270e0626eacc788e2,0x5115477e40b4630533,0x6933029bf0571df870,0x965c00a20b300efed1,0x143848d8c1c1c6da6c,0x9dfdac9a70e16200ae,0xbbf4050e1a22a5dffa,0xc57e0462357cc46234,0xb9fcf162dd0eeb002c,0x3f3f9e1b9461c3878d,0xabe1415f0dde2afc3c,0x229393a4d68c046230,0x9f4af86331315f05da,0xe2c38a213cd68e857f,0x4e4e914ddac02bf0f0,0xed17cf161c4445d13e,0x51b69b188e1c4c4057,0xc9f27c9c38b8dad871,0x7fa49f4cfff52bf53f,0xc41438c8802cb00512,0xcb9620aea1438d8982,0x5de22c04e1c744d882,0xe626c41744748b00b0,0x71f1375623c479050d,0xaea9f081788919e138,0xba98c0106f5160a897,0xcd446438889858a976,0xa2b532cc76bae0543a,0x25c05aeae741c87211,0x72d47012dce972dce4,0xcc6a5d07dce972dce9,0x21c4c4c2d2e23c960b,0xea2494751c24b31c43,0xb08041bdc50f3c205,0x2805a8eb524a23a5c4,0xabc474cb41d6a82cbc,0x888978383918d38560,0x7cf0817b8b84e1c944,0xf8278080f05a14c023,0xd7d7ac77198e0be471,0x3dcc70e5221c9c6cc7,0xbe471eb5f5d5ce162c,0xe0e36c38189b0818e1,0x72b10e3e26c38a8db0,0x5e21b946d8b6c39688,0xab80c7b446644cc50e,0xaeae76bab9daeae76b,0x3873113646be3eb905,0x63e131f5ebc7c7a249,0x8e2f84c7d7ac4c70e6,0x6a34cd2447bd21f281,0x1f0f87371a2cff3f0e,0x3366]) (by decide+kernel)
def stopd9_4:=stops 42 [0x2018af2018bf0040af,0xedd222fcc68fe2547f,0x488bf743dba1fdd222,0x36d117f887bc488bbc,0xf9dd445fb41fc6d8fe,0x4445f8ab444f89f444,0xe445f88445fd2445ff,0x4445f8a445fa22c5f8,0x905fd0445f8fb445fa,0x45780445f8d3445fa2,0xe3e86445786445f804,0xb951fc848fa4247fbe,0x2fefc8de42c6f2163f,0x2d1452fc7145]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 2334 381 [0x18fafaf58ee331c3c7,0xd5cee790f331c39c89,0xc55818e1bec71eb5f5,0xc3a08873f10e7a21ce,0x2d5dab80c7d446644c,0x1d241cc475f5f1f5c4,0xebac70e8a358e1d0c7,0x87491220e8e35ef487,0x168d874b1366d017d9,0x2c3a78802c3a68d1b,0x9b405f0d1bd7366e58,0x5f5dc161b84e1d444d,0xb580364c9a75c0f11f,0x788e1c5c6c1c244d9b,0x6c8d70e6226eb5eace,0x7005f0ea626c417c34,0x87571361d544017e82,0x162c3ad88b161d644d,0x7c26f5c3988eb875d1,0xc17c317d24e1d7c401,0xb161ea0bfafaf42fb8,0x7c37e88bf5afaeae70,0x9c00bf688cc8998401,0xf7fbd21e27bc5fd700,0x1361f04d86ef1f194f,0x3f2e5bbce372e58761,0xe9fa7c5f07511374fd,0xa7874fcff3f487c0cf,0x6b886d11972cd88ebc,0xd3e1ba4436e8d3f2c3,0x451d1c3e1f2727f78d,0xe0e663e411e9f961c8,0x2804e1f0f938753137,0xd42ba85b78142c88d8,0x4287631a14342cba15,0x1ca02876515054b3cb,0x9a41da443b38885c90,0xa2e17c16b980cc3b58,0xe2210a29150a44b0ed,0x4221ca0a1dc44020ed,0xb9cc728782f3e72238,0x40f083b98d3ada173c,0x51a168fff5e1db4601,0x1de440670eee342877,0x7102d38c143bd880ce,0x841df45d64bac15467,0xc3c18d9c1e0443bf88,0x1c28a14446850c5319,0x485a76ba80e1453ff0,0xf0e2e1407078511391,0x3c588a1e2452e080e0,0xf1e34e0f1a2c38464,0x88d382c392ce79474e,0xb32266e392cf2d383c,0xe3ff73850a26342862,0x9673ff14ffc570a7fe,0xb83ca88ae15ce0f262,0xce79c6287991143cb8,0xe0f3a2e0f362970ace,0x8443cf8b9ccece79c6,0xcecee0f4a21e8c5c1e,0xa79c6cece79c679c6,0x85882876d17082b9d0,0x5220107a711085168a,0x142c98b9415ce5050f,0x5107ab16090f05909c,0x68c02a7c2d7522e39b,0xa1eb4685a9617a443b,0xb11019c3d7880cf6d0,0x5467d50142c9898287,0xed4402b107b3100ac1,0x14c670f723620f6e21,0xda2cb1751658a06bc0,0xb68a1eec45d53af4b3,0xbc567673a23143de88,0x636ea1f0443df8dae6,0x9ce88ce88d9d9f50f8,0x8041dd44a814e88d9d,0x51a2219f2050083d68,0x5f3c23050f8e20107c,0x151a14316467f3c2b0,0xcbf0a442fbc28a6105,0xe48b9e5271474cf8a2,0xc7c28a1f2444b13179,0x6917bc0729a628a1d8,0xbc1f2c7c0138adf3bd,0xf277a5f99f67c3e68d,0xcfb3e967119fa15254,0x175faf48a1f3c5d40a,0xc0670d6e228a1d4445,0xd82a59ebc17580cf7f,0xf7ad4f87d310fa234f,0xdbc1d147d6a6767d9f,0x1077712a05319c3ea8,0xcc67219f0d6e2215a0,0x500a9f3c2305119f8f,0xe443b78d02c0ce5e78,0xd07c3d7887a7148a1d,0xa940e38fe850f8a342,0xc154670f4050b2a260,0xfb221f5c442e480e6,0x1dc46814c670fb6362,0xe1ec443d48a450ef62,0xd0a1f1c68549ff1d67,0x9fdfef4050b2e260b2,0x87dd110b92439b0541,0x202a59c3f08d883ef8,0x517382db688287e313,0x5c0e4f78e007425878,0x3548a9f39905a7812c,0x10523ce4c150d68076,0x80738280e1050fca2e,0x17008fd8dc07496bc8,0x40fe03b8e121d2e205,0xb88291e1290e20a478,0x28b982ebfaf8828b8,0x548a1e545c9143b288,0x3e8747003d6be1eec7,0x38087205a7810e2e01,0x2d388143c01c0b6bad,0xc3a02910f4e709f710,0x202a4999ae80381ac3,0xf122e0a1088287e71b,0x629806edb522879710,0x59b12050cc15067e3f,0x356d6aceb09f57a028,0x7eb116c794dd560fd2,0x562987ed1529abc58,0x43c0287631ab06d60,0xc3dad0f0f6b43c3dac,0x450f3221e2c4cf29c3,0xa151c14e95f0f7a36a,0xcf4050b3a260b2804f,0x787f110fde3cf53ca7,0xf5ed24c530fe62a53e,0x6a0394969d52e20926,0x9128c820fa2345695,0x9d442d75f083240a30,0x1fbc4c1fac454bb9f3,0x1ac05aeae749e6a232,0x2e20926f5ec84d4c70,0x8c820fa63442c5892d,0x9c92738023f2300901,0xbab9daea83ab3febab,0x643f88985d9e106a16,0x3fa8dadaeb2598f084,0x84b0f1a3cf246a2d58,0xb56a7b16119f8fe0a6,0x2390a6c6a9f2c879c8,0xc4124debda49ce58a6,0x70a017a8801769125,0x4196b009068c02b489,0xb18e02980e10981e78,0x7f71213560ab1ec78e,0x5140974f0258a289a8,0x2cf5cd33535009d5ab,0x721ae7d7b4f2844607,0xe7d5c8b1684b0f1e24,0xd9e721fbac0e4fb8c8,0x100ec3967d9f735329,0x4039cb10e16883fc89,0x8b20cfc7ec5300dda4,0x5351c6594f0b0a6c3a,0x120fa12f5efda73844,0x79f17077f176ba8767,0x58e1efc6d0f6a24e70,0x2aa87cb1f116bd6aab,0x9c74b3faf59107451f,0xc4bdfefd7ac885f5ac,0x3ee890787f7fefe1f5,0x4e220a2e3560fdd7ac,0xc44aaa44aaae4e3d6b,0xff448ad622143fd8da,0x7d7573b9e683c8a9e1,0xa1fcc7d5550fda36ad,0x13512993276b1326aa,0xb5d5ced7573b5d5ce,0x7e88067c3ff8d80d73,0x42a3100234cd240336,0xcd9b3b388031a242a3,0xda4495aaacbd7b569c,0x9c1e845c1e045daea1,0x6ad6387c11d43db893,0xf100a241d1455c7c7d,0x787f7fefe1f644bdfe,0x43551f8d1f8c3ef890,0x7271eb5a71105191a5,0x3c88404892a4201c55,0x880b1ad7d7573b9e68,0x6ae131e44cd5101a2a,0xe18c0d70ffe3afae01,0xb31022244203c4e18c,0x1648be2d5a9f6b00cf,0xb3e9376da9b07a3175,0x33e1f546ac1f346d64,0xb53e9ea33f1fd3a64,0xa8ea9b08131739614,0x9b88b53aca69d7b584,0xdae853d757384d68f2,0x267d9f32991ae1ffc6,0xa70be2f87d51b08171,0xaea1dac4836097af76,0xc8939c1e945c1e0c5d,0x97bfdf42f87c31b43d,0x483c3d138d138c3ed8,0x6d6103236b6bd61f84,0xf8eae103a2e02c206c,0x560c0a7ae1ffc75c40,0xfbd22fd6b4e220a363,0x9d6bebab9dcf290ff7,0xbab80d6c17f29ee126,0xaeac53d32a9af42f2c,0x10422684d135d3aa5d,0x7a43fdfef09a208c4d,0x2ed5007d7d7b29feff,0x9c45104a2689ae9d5,0xeff7882b11441489a2,0x1ae233ab93ad7bd21f,0x35afaeae76a9a7a79a,0x20cc44188882f1105a,0x3f5f5cca7fbc3c3fde,0xee70787eaed5c06a65,0x73abc97ef0f0ff7a1a,0x6441a898581aa5d44b,0xe76bab9daeaa3b0d44,0x60f29e94771d41faea,0x3e106e26eb5f5d5ced,0x6c41e89b10763e1072,0xbc26c4118f83e107e2,0x6bab9c06beff78787f,0xb808ee76bab9daeae7,0xa43d3ef487fbfdf5e6,0xad7d7573b5f29feff7,0x8e221144421888411,0xdab93afbfde1e1fef1,0x1e1fef435dce0f0fd5,0xeb532a75d4d7e53fde,0x6c8d606a996b5f5d5c,0x84222bc42489ba5788,0xa82c41289a93610a4d,0xf09c201b106e26c057,0x8e02bd817cf50dabe0,0xbf49b315e9f11c4350,0x47d418413898c00a43,0x318814477e10a4c20e,0xe18da1e0acf8c884b1,0x829f9ee79]) (by decide+kernel)
def stopd9_5:=stops 40 [0x787f28b90bf28a58bf,0xbf1e63fdfb1fc938fe,0xfdc20bf207b8bfdd48,0xf01b8afdc70bf15b8b,0x6c40cbf6d48bf6da0b,0xc644bf6c20bf6cb0bf,0xac87f6c58bfb4d8bf6,0x85fb6145f9131f590f,0xd8bf6ee3fd06c5fb63,0x8af6c214bf00d8af00,0x9e2fc7a8fe2447f6c1,0xc5fa7f3c5f9231fc91,0x78bf73678bf703fb83,0xe8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 1998 1041 [0xbe1f3e1e1c3cf081cf,0xa7139e9f7498016e2,0x79e1088afd13a7b08c,0x5cf106a35cf105226a,0xc214f3c41d8f88e7db,0x47e7c8afcb4f44fd73,0xc8649c9d229b364190,0x9a26105493a1cf411,0x9e200b2c015ce1051,0x82b1318016c2737861,0xf09c201b107a26e830,0x57482b94fc23a7c140,0x3819fba85d3ee85b68,0x88511b6c148d740ac3,0x70563588531535d3f6,0x89442a8d05d417506d,0xc8da215c6d23c96817,0x1c20ac4a216c549442,0xe12d411d2eb52eb6d0,0x588e72d21cc4a97052,0x516d171c0153698ec3,0xc5171f1c5171c5171c,0x5d10da46bc7d7af1f1,0x443088442f887df088,0x4a215444328842218c,0x1a46db7dfb44338daa,0xc3dc9adc21ac6db5c2,0xd00386bd7d7e1edcd7,0x42936015d46886d134,0x6b1e03fbf46886f1a3,0x1b3c07119d0442e899,0x158944388c96a8680,0xcd1301738408873135,0x68875153cf01c4f7d3,0x6d79288771091efdb4,0x4d350099efa1281cb0,0x403601442a8d1a21e4,0x17382cbe4b6d1a21ec,0xc780eea0885f1a0eb4,0xb3c43e8cbb12986843,0x446db589443f8a92cb,0xe2c5a215c6ad355a21,0x512d7380b79e6ad10c,0xcb96298404bec5bfd7,0x6f926d42dfa65a7e9f,0xf348df37cde7910fa2,0x8c16a7df12d4dbf10d,0x418da27be6796fc440,0xf8a552ebdf0844f7c4,0xc8b7dff7cd97af7f5e,0xaada7ec37e22146df7,0xfea05ae02d10b23569,0xb4ffcffc09760df99e,0x30dfa65d36a06fc42a,0x3af5a6d33df92d03df,0x6b10b635ad5d6b10a6,0xadd5af87bad7ad6b75,0xb55c701533588871d7,0xc7c7571f1d5c7571d5,0xfc43ef84438886d4eb,0xa04a222c4222244221,0x36888d1b7dfb44408d,0xc601651122346b111e,0x62210221594e496224,0x7152ce78500444a891,0x809c94f02825425889,0x7113224484b7184dc2,0x13113624132084f3c0,0x385e79e0381e7842e4,0x4ba27516b009889d1f,0x9805203889f1a2751,0x1c0f3c21720988a112,0x3e228c6c16848e8590,0xa229464b1504b4a6a7,0x94d3cf916200227324,0x534f3e258453886898,0x812eb125439f115236,0x260079e68a4278530f,0x4568932686be22ac50,0x413a273c07a0e3601c,0x101c5c82622bc48264,0x22c448074ebe213039,0x165802f80e9d7c426,0x445a8f9c210222cc4,0x88b7121032e5881d60,0x4e0445c8916253cf29,0xefc45d899e5a4a7e78,0x22fc6da0222f47cb38,0xe9f249a7c4584608da,0x1d3e4934f936af100,0xafd12a5dfa01b8e3d,0x21f7821f7821f7880a,0x29e1280af802916f78,0x44628dae044618a7cf,0xdabc4534f88b08c71b,0x2465cbb3ca7f94d3e4,0x2232c5c6cb96e35c23,0x42e119e222ac4d119a,0x59521f96548b71c668,0x96226c4d112a21972e,0xbc4d114a21114226cb,0x8bd109bcde22e44222,0x7f9fa43e93788c3108,0xd51088d3196234465e,0x8d71965b7dbe596588,0xca237442236c446c88,0x446f8cbf29e04b6fb7,0x9c4472888e31962384,0x11d6376466f11d2223,0x11da32f3f0f87cde6f,0xf37cb11e232c4778cb,0xf5111e626f3787c3e6,0x1fcfc47c89bc47b888,0x632eca7d782e01bc3e,0xb2c47f88447e8cb11f,0x511206224044342f2c,0x54146460b890710890,0x45f8da14901e736d78,0x23b448468895a23144,0x9159e79c88fb123004,0x44502711212f54973c,0x91f2844e882078421,0xb122425ba8b5eb4909,0x697856d8540c681090,0x211a625688c7111823,0x5d0423f448c0108ef1,0x8e42a7c0f0843ff22,0x81e5098976da2782e8,0xf8f820784788f846a8,0xdea2da2511d3eab447,0x4b7380976dae7a8f09,0x12dce972dce425d040,0x7dce972dce972d470,0x329a5c4792e7f8ea5d,0xf3f47ea69a8e12598e,0xe63890d1f198e9f498,0xf58424c3cf2456ebd6,0x84798f846b8fb5a7da,0x1281e264c4808f8207,0xeb6d701eb4880f09c8,0x3dafe77ab5a7c4101,0xa63e43589111f090f1,0x7c263ebd784d603310,0xc7f783e1ff49ac0c71,0x51a18e244c70c79f63,0x2c444538f3c9173cef,0x6388f51c711b238e42,0x1f7848a889031c7560,0x97018fa88cc8b58917,0x1c712322263b842f7b,0x3ebebe3e3d1275891b,0x5ad3bd47aeb1f7fb4e,0x52c02f091f122123a3,0x7808993a0d78490880,0x475e757a5d79d5ec7c,0x7ac213d214f91a045b,0x3e081e11ee3e11b620,0x6241388bde63c2120a,0xc7735882fc0426b124,0x7c0bf3dc605317f5eb,0x6e8dac4c3cf2456ebd,0xc45f0802f88f9117c4,0x4e005fb4024ca241,0xb1b194f735b3b005f7,0x94b96249448360908a,0x495893884948b84938,0x465af5b3bb54bd7ebc,0xf487d2cf8a24b46c5b,0x668c0f29f3d476cff3,0x72853276e7922972f,0x11112322243c442964,0x66ceec248c4848d889,0xba85750b6d1e0b54c0,0xa6597428685125e342,0xcc45802893119054b3,0x1126e2823893511624,0x679449e88449d88939,0x5366e8502df0502567,0xebc15c4753c1602714,0x11a374fb02c49f8802,0x631582712863e13894,0x70a038515838e859e,0x1c251452e411d2eb4,0x2e384644a388b6a5c1,0x3cb4ea7baa5c8e1292,0x2916bad805493b8e4b,0x4ea782c04e28a6cd88,0x9fab44a58d5a0782a8,0x4a78b96894d147f11e,0xe053e40a40b905609c,0xf82fc170f11e06748b,0x1389531f09511f5585,0x59e2315c67d601b970,0x3628a6c51522d828e8,0x362f8be28a2f8be29b,0xb6c6cece2f9b362f9b,0xc45a7c512aa228b175,0x628a256c44ac88a255,0x3895d114d8a2892f13,0xe2c4af8a3a3b3b3939,0x988ee1769b71bb45d3,0x259444b18896113742,0xf17b3625a469f12ce2,0x4f3742f849c9d9d9c9,0x4da59e527d7af17b37,0x229fd3ecc1720a9279,0xf01644753c15427005,0xfac0374fa7814fd782,0xa02b84e25ac7d4fa84,0x20b605b6d10512da36,0x80e8fe238a28b1628a,0xa03d3f56896f14dae7,0x184712e2325ae0a05b]) (by decide+kernel)
def stopd9_6:=stops 41 [0x78bf20678bfa478bf,0x478bff878bf2c78bf1,0x78bf3878bf4878bf1,0x78af0078bf9078bfa,0xa47f0c78af10a78bf0,0xd7a45f9d51fefe8fe4,0x5f8d7105f9031ae5f8,0x1ae578d7385f8a1ae,0x1fce78ff487f3263f8,0x85ff42c5ff4105fa81,0xe3ff40c5780e85780e,0x3d8fe8647fd020bd1c,0x4062bc0682bc0682fd,0xc7d22feffd22ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 2154 1209 [0xda2905738414387105,0x1e09f119d0beee85b6,0x2b1e780f4fd438750e,0x5601c3501d24a4380,0xa79a26057384143874,0x3f6d4387279e03894f,0x29f909fd60130fc45,0xa994ca7d007039305,0xae90551ecd1050cc2,0x313c07750a53dd0bad,0x80f9347803801b6a1c,0xcbc3c3a02990e28a87,0x4044158070d407978f,0xf75e57ec515c0d2be,0xb29f3ebc57dd7adaf2,0x7821f7821021c41421,0x1da1dbe79e53f7821f,0x8d22d096bc24bef242,0x862c5db6802cd42f96,0x94f896b858b22d1685,0x16a5d3d09795c6e239,0x96876c3da2da143c47,0x605a1f80a7e0474cb8,0x14fdb6eb011d9c047d,0x7cc469f916994fb968,0xe5256dabfd8b327e61,0xafab938234fccfb169,0xb16e727e9fb9c2c5eb,0x6469fb36692019eba8,0x7f2e58a814711d4bf9,0x3a36fedfa4ada169fa,0x97772ff3c914b96902,0xd97e5f87297e5f87e7,0xb4fd239123a3a3b97e,0x390ed28fb88e053f6d,0x1d20474528fee7c410,0x5916ba85b858b02d11,0x51d0b7302cd42f9a8c,0x302d87b6b3f81e239c,0xfc94f11f2e8f04728e,0x11c352da7e44729779,0x169ff5b874f9b029f6,0xd6e617cdc76f56a69f,0x9139cbbd95b6b3f62c,0x692019994febaa7f76,0xf0d53e2954ba7e9fa6,0x88a7ca58e9fa7e1ea9,0xa9f67aa7f5eb4d3e1f,0xf228f63a97cc23b796,0xf37e92b40b73ff223f,0x5ed025c8a5cb4fff9b,0xf6d53f48e448e8f2ee,0xa3a14f8841da1db6d3,0xbc25ae205d07de48b4,0xb5d5e025902fde162e,0xbb6daf05e631a08e9,0x4faad0024c24a23da2,0x3a7c9b6bd65a2ed447,0x788b5d5ea7fbc05be2,0x58baf096acf640ba0d,0xa0d785025d3f047f78,0x6ce623d3f5e0ebc013,0x9309353c47cc63f44d,0x7a0b45da08fef55a10,0x579b7bf506bd41635d,0xba7c7fda1f69f5b5e7,0xf0b5e4e3a69f4e3ebe,0x8fe3ab6611fa66bd7a,0xd58e9d66cdfa6fd48b,0xa26ba7f8d81e17c2fb,0x9f6bd610930930930d,0xfb61dda04a078993d6,0x358607adb75a7d5ae9,0x33b3fa4d7ef39afde3,0x555f95abcfc7ead7ef,0x557edde731f7af9b7b,0xfb43ed4fb55ee9fa7f,0x8f54f9df74fa611f8f,0x75ebd7d7a7f9308fd5,0x3a57308d5d7ad2049c,0x5c7571d5c7571d58fe,0x8abab878f8fec7c70d,0x3ea99f6a9cf7ae8093,0x5d5f5abef06a91f6ad,0x1fbc1d3f2eeddd3fad,0x1ebd6aeae06b5757d6,0xaf53fde029ff06aeae,0xf3cf7ea0d7a829a7c5,0x253e97dd3fef279a2a,0xa2a7d4fa7a7c06b13c,0x936d783af132741af0,0x1d5b378fd3359631d7,0x4b915a66b03c6148d,0xec86baa7d4d607264a,0xb5efbb243d3c764eb0,0x19ba7e9fb6d759c6ed,0xbea6ba7e9f3c63b259,0xad9bc60532ca3835d0,0xa75d13d8dd922e468e,0x43dda04a4c24c24c36,0xba836dac53ccd74fda,0x925829e9f250e82ea0,0x6250d4943b43b60943,0x590e6254b829769e4b,0x1e53d3698ec35a0e63,0xc30843220c3cf2456c,0x5b8adb5c56804a4aee,0x7afae70c726b386393,0x69a004496ffdff0dcd,0x46780f01592dd4686,0xb4183c23024171e03d,0x79e03d04c05ce10219,0x48f09836bc9430b846,0xd735fc77468669a00,0x8b884e5f25e79a21,0x505ddd075a0ba836ec,0x503962520da2e3c077,0xe0addd5a6109894342,0x784c5bfd7512d73aad,0x79c806fa498e40b7e4,0xc96ea20c880b70b7fc,0xc37e1daa11a55efe89,0xd40b5c05b8eead324a,0xbf308037fe1206fd42,0xddd6b56263f9cb0461,0x5ace98eb5eb5add5ae,0x915b5e6399ac3d7add,0x7204a184309bb0f3c,0x892e41650d8d6015a4,0xe58a2cb9628b2e58a2,0x3c15896e33cb9628b2,0xa718ce1da68fdae4b2,0x52d38381c9d78a2d4b,0xce105d2e401cc7282f,0xe4c6d3a34cb5e38c95,0xcf72edd7514d2f5d54,0xcd6a5c14ea1a1a89cb,0x1f5a86b50f4f351190,0x66ab4026cf3cdb2d6a,0x1edb45f4bb6d105939,0x495de0a6d0d3690601,0x6dbaea4ec4b4303cb4,0x5d588796ad0f52d4b3,0x4848d4300cc3b5cd37,0xd700caecc3390f3c07,0xdb6b10ea79e33a73,0x3421a340b52152d738,0xead4769b64f21dc94d,0xe4b74374949d816f3,0x9db6d3bb71ead625,0x993b6d85eede6ad235,0xbf61ad384e4993162c,0x25a8efc25baf589a93,0xaad435a96ad0fab63e,0x3269a109a6db693b09,0x74ad3ca0c81699e6aa,0x464408c8875c8b8b8,0xb11ebaebb363d6b2ca,0x35a701c87c86872636,0x6b4aeb50fad43ad439,0x43019b54d506433068,0xa2f916ea0796ab0f9e,0x9ad398e40276da53dd,0x7482d8ca1ad4b5687c,0xa1d0aea143a165cba,0xd38515c17bff4cf52d,0x8740a5fc600ad1c742,0x185d1f10a5b8297202,0x4875d44718c442982e,0x2904c723b01c053866,0x1532a8e171743c7084,0xe9c171c40bd3a5d385,0x2e010a4131ca0ba650,0x80cba08a2a6503c768,0x85c250774175052eb5,0xc945485c2b4f1bad73,0x59894342570429727,0x552a0a5d8e0055da5c,0x2382110ad622b58215,0xdaf5e1e383e05ce102,0x9bbf0818f88e077e11,0x7c43825aa7625a7592,0xeed2e01596502be205,0x95ab00952552ec701c,0x7069f1c82b73845623,0x3c0ca190ad32a8ac3a,0xc217c00cbb4b90a6e0,0x97870017384088e084,0xf01dc7010e00a8398,0xe4381fc07909487e08,0x91407102a6591e1190,0xf849f01e4233c0761c,0x8f094871054]) (by decide+kernel)
def stopd9_7:=stops 45 [0x45fa851fff0fe63c7f,0x917ef047f2563f92ba,0x17b48417eb2917b806,0x17f48b17e3a917f484,0x15f48317e02915e029,0x2a3f1151fcc08fd483,0xd52fdd18fe50c7f2,0x31fc6a862bc00d52bc,0xbc568fe61c7f103fe0,0xbf1c40cbf4ce378ad1,0x7e29617e2c47f20658,0x2fe82c2fcff8feb121,0x2bc02c2bc02c2fd648,0x5f881325f92d1fd606,0x85065fa6910]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 2137 1302 [0x15d428742cb974e905,0xa19e9d42c0ce1a143a,0xf8852dd64b90143305,0x94231b748cc670ece8,0xb0fb23923738574b73,0x90cc1a750a5c198e00,0x9c1a706c3a3e478e21,0xa74ba73322672d383e,0x4e0fa7069c1a0ead45,0x8ce643900721c043cb,0x80e44ba3a0269e75e3,0x3981e78ed0d21c0fe7,0x4dc4db88dd6b9c0137,0xe7000f2cd17d2fc280,0xbcd343f783084d0b82,0xdb5d6da972654da10e,0xce773e76b9d6da90ba,0xcd7395df9ce0c3e0f,0x1e687f84969d2f3e6e,0xf703aad169d2e9d2ca,0x721c043cb4e0fa734,0xe809a65af1c64a4390,0x3c074b926c0e69ec34,0x98e52563c7506c01f,0xe48b88ed4c724501c9,0xea385ec72042900298,0xea21ccd75cd3407482,0xb11c6780e0075e6300,0x9841713cf01f5c075b,0x7ebb9c478cd1cc0174,0x17738301c043a5dafd,0xe0fc1c43da5c87317,0xd0858874f3af1c603b,0xbba342132d751baf34,0x790f84aaec0355f46d,0x119a08741d7816b9d4,0xd6250e4b603400b96f,0xd1b41a21c4b440ba8,0xa1821dc94d342134da,0xd2567601bcfa371dd1,0xa1a92a4d01a006bc87,0xcc755a4bdd3b1e9cc4,0xac4733bf08ed701d8e,0xfa747c4753bf08ed7,0x3223d63090e009cb4e,0x844c991132645cbd9,0x62761318dd84870407,0x2678e51934d084d34c,0x5c5c3a6692319a650c,0x3a5940868810d10e88,0xc43d98ead4b7ba763d,0xa707d383a7074ed701,0xc010641a04637151eb,0xed4720c8660c872b01,0x86e102cc3220c0670,0x43afb6d01de137384,0x11c4fd868703f80e97,0x61f1ce048711e13925,0x4dce0843a719290eb7,0xfb9c07376bb7069720,0x969c1f23aad41ee9c2,0x53ec64870407304013,0x2e18758f85cd7d82fe,0xc5165cb145125c8298,0x417a945165cb145972,0x2cb9628b2e58a2a12e,0xc975e0bd4a28b2e58a,0x6a5802982e18758f85,0x7f02f2ca2cb0ea2cb1,0xa802982e18758f85cd,0x5139165875d45165a9,0xa86c6b1f43cd7c1723,0xc5962d5a00aa0bd4b5,0x3cb60f251459610882,0x4865f25d7517620430,0x4d400b3b97690e3bc7,0x26a0efc26bae06a6ec,0x963e2045df840ebd6,0x79a091a816d604bdfc,0x48e6d6162ed608555,0x6a9d895cf35f0206a0,0xd65940ae8815d10e09,0x40570eedda75e778e9,0x1d6a1d6bae06aaec4d,0xa02a035c4057dfc056,0x2b03501589cabcaa46,0x81e0650c8572cb26a6,0xa77aed2121ec5f303a,0x4a03c440788c1a801,0x16c640d400b9c816d6,0x86850e85135d3ad3a4,0x82a8cee105a750b033,0xd710b5701a982ebeb9,0x80d45153af8a2a59d0,0x5d32866866801d754b,0xafaeae70a917ea2320,0x5c06b40bd6a97200f5,0x118dd3c69950d7119d,0x291922f181aa5daea2,0x32354bb5d69d5a89c9,0x9daeae719e6a232198,0x136644cdc7507ebab,0x2c7e46230d6bebab9c,0xd2fc29bb3d84958fc8,0x35afaeae7000f2cd17,0xc10866ab561f95ab0c,0xae76bab9c26a24aaef,0xa70787eae76bab9dae,0x21e95690f56af5fcd7,0x3b5b02356afab8e595,0x61e1eae3f1fad7d757,0x1586ac3ad7d7573b55,0xd77383c3f576ae0350,0x9953af26b561e1ead0,0xebab9d6d8b1843d846,0x32d6bebab9d6a75d6b,0x61a57d79e4391ac0d5,0xdb46d3b00da088af67,0x42917d1bc961d84857,0x5f21bc4a22bc3578,0x3cfe7b10e9098af425,0x53ef4634d3038ecd00,0xd1b4ec8f3c07039e00,0xf790daf25877e239f6,0x6857482a42673d0940,0x850e85750a0844685b,0x8c016848c515c17a96,0x8f9ba7c150d8c015f2,0x1378f8685e5963e137,0x667701bb88cc60b86,0x9ccbe46fea976ba910,0x388d7c64221b5d7430,0x746b4d5a98ed75c0d4,0x8c039c4064083880c8,0x573ab5819d7573b5d6,0xa5c9d50724ce7086d7,0x46a33aeae76bad393a,0x9fcaffc80333b80ddc,0x1f499c711ad9e32273,0x19022a20321d1ad40d,0x5c5a74ba708c810b10,0x6039417a969c1b0e60,0xa3b417008520a5d17c,0xa7701bbc8c29968706,0xa1e78cf3e0384b1001,0x3adb500c1e182151d6,0x329081031025d624a8,0xa18754022d6bcfd6b0,0x7a3aea032187520386,0x6a90f7b1912813d102,0x9289ab92cb0036ec26,0x683a89289a93b0d9ad,0x9010236204bad894cd,0x61ad7d7573ac90f791,0x2155546a3a0e3801a7,0xb8c979f0ed6e7c3b58,0x69d79258fd81d7d7a0,0x421d757505c006b5a7,0x6b801d7219d7573b5d,0xaf588ac3f08af5b92d,0xdfc0975912a1f7e103,0x27a204f44382523df,0x5d5ced52afc18d5965,0xd50d5c7015fbb56b5f,0xb0c857afaf4adc62b0,0x76ae015d6bced3aea2,0x4ac34ab4caaf5c4675,0x15f7f01580d7101587,0x487c68e00ebe819431,0xe004a7b0d6bebab9d6,0x26ae4bafaf4171928b,0x1025d664bae04ae002,0x6d6032e8228a1080f1,0x18b84aa3dd05d41750,0x79e2c1518b1ec62d39,0x4979e43d93f7cf23c9,0x571e31054ebec4aeed,0x3ba228a1ea9143724,0x5c0b780eb183981df1,0x583a34300d2050ea1c,0xd40530dc05a35780e0,0x6eea1d8e61a9cd2634,0x26307f01e8350a46be,0x3f061700daec43d06f,0xc8c48748a879e3380,0x7c1fc0748ba9b46a36,0x5e79a210d0e1e1f5fd,0x441b45443d180f01e8,0x6398687303952de]) (by decide+kernel)
def stopd9_8:=stops 42 [0x1d297e45c7f22e20bf,0x852fc5f8fe2fc417e2,0xfc41852fcc4882fc42,0xf88505f9111fc88882,0xbf1c20bf74e20bf503,0xbf4820bf1420bf1058,0xf1120bfa020bf1f620,0x20af0020bf1a620b,0xf8147e0c20af0c20bf,0xc7fc0e3f97f1f8bf8f,0x27e3fe091bcdd8de6e,0x1c5fa01fdbc8fe587f,0xe3f801c578e385f8a,0xb428bfb5f0bf1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 2174 1408 [0xc07a0c1c3c3902a75f,0xc76039bc30b802b81f,0xe90523cf19705a0de4,0x51a15d428bd0b6d0a,0x58423205819c3428b,0x1222322c1c4d6498cf,0x8c67161a3630b0b116,0x4f01c8c8c43398874b,0xcf9e03d188d45878b9,0xb0f130c923766a1e78,0x4c68c2c44526ad4870,0x1e428d037911b14e2c,0x8c7200e04bebe03a1e,0xc8e162a2e78c88e49,0xc6f32303ca7162e34e,0x2e96038574831d3a88,0xc43c6e008c08c9438d,0x30b191a76ba80ed701,0x91c2c745c708c8b1b1,0x1c1f4e969c2c7c69c1,0xc476ac43a75a722a77,0x8590898d4e73c07c9e,0x24ecd43cf19f3c0749,0x4c2c844c623571864f,0x378f1b14e2c8c68d6a,0x4e268787164a26d7c8,0xd7a325ca0381a90616,0xd185948c1e3363da06,0x5430b814e03ac40a70,0x562c43aff746a69ecd,0xcbc754845968b92116,0x2780e2ccc459888422,0xcd44d3521b68d16222,0xa094c34214f90f44a2,0x86909b128b37152549,0x732516723468b3510a,0x9c9ce0f3cf19e3c0,0x9989c1f19a408cc6,0x906001e59a2fa5f85,0x1d734d167a3ef0b3b1,0x5a69bef05261257782,0xf0b3f1f00cb8db7cef,0x269c5cd77921168221,0xf343fc24a2ce457fbf,0xd468b431621d219650,0x16f01d626734875368,0x2c8c68d162632438b8,0xc5a28d1a2ce468d002,0x9cb7f3d0379fb83c27,0x8717cc73168e2a7349,0x55ec5a489a2c3cbf4b,0x6d169a2ef385a58dbe,0xc6df2cac3d8b391f50,0x32440648dffbfe2d3,0xea18c087d7ac5a88ca,0x3f3e1e0e8e1e3f8e1,0x2b0855d04d09a13428,0x783cf16aa22d4c79e0,0xfa1dfa596df6f965f,0x6909812dbedf28b571,0x38b45134d202c3db0,0x10f04b279e78c83f9e,0x215ebfdd1bae69a10b,0x134d1036d1a2c6468d,0xea1a349e43e128b3b,0xbafae908b331166229,0x5ac8a92a4d24a61b44,0xc00b9c2057fba35894,0xc12d1b41a368346821,0x9a6881b68d16363243,0x9868429f21e89459e8,0x2662516b62a4a93492,0x500c9d52e50c92042e,0x916a6346b4d5a98ed7,0x51ea976bac06f1a361,0x21b5d68309c97f1928,0x1a8b5f116ba3478cea,0xab531c06b033aeae73,0xa32754b94324810c89,0x573b5d58645aa8d1ad,0x73b5d4c724ce7086d7,0xa3267b86f163519d75,0x684321383cf191392f,0x2c1a8b631a345b089a,0x8d45b28d045e8f09f1,0x4bae06a2d9c44d6c95,0x21b1352133562511cc,0xd46003698c97286490,0xc48d066d319075a01b,0x81e78cebe038426e1b,0xa44c26ae33aeac78e0,0xd75fad45b589a26a2d,0x6d1353a8b8bebad13a,0xeb101d63aeb4cc1a8b,0x93c821d1345c5d3a80,0xc745c2c5444d458389,0xa794cbe37c6a4246a2,0xa1ce531843e1c66cb2,0x98d5c892ba8266a803,0x269a00532c1acb2b1a,0x6909a422dc468d16de,0x3c664f01d8749e03a0,0x371cc087c4d7192257,0x875d52e035161226c7,0x8b3f1f18daf58b3714,0x81d7acc6877e168e26,0xe5975eb3197fbf1a69,0xe511843e1466cb2a43,0x350630d6bebab9c4c9,0xc992f184bd8c9a5119,0xf8b751264f5f16e624,0xac885c90d6a97000fa,0xdc4d34c616b6213185,0x791084d3421168622d,0xb8b5d1a3507cb28b8b,0xe76bab9daeae76bad6,0x128b7b1081ae633aea,0x7d1aa7487814f2d6b8,0x3ac45bf8d078b8b8b,0x39811088bb96501d62,0xbaa5c06a2c2c4d8e1e,0x2d1c55abd62cdc695e,0xd5a43d5ab170226976,0x31e51198de147e646a,0x445c18d6bebab9dadd,0x787d38b891170e22e1,0x117162e4abad69d4c8,0xd38b8f130b47130b8d,0x5dad6b8b5f1a3507d3,0x5606b8b7b1d7d7019d,0x34e2e4c43c3c5c88ab,0x84d2161ee8d1734d00,0x345a089a6981d75a74,0x880117509d128b571a,0x71d521172a2e484595,0x6d3b0f01d3ae108b9,0x3ae84baeae709ad129,0xc89a1099291ae2dec4,0x811189a108b571345c,0x5c06a2c344c2f9a2f9,0xd8804ea5487812ebaa,0x1173e2e08b9d10845c,0xe7ae2dec75c5d08ea,0x5738993c9e3087c18c,0xef486b54b8007ad7d7,0x35b05fca7c0ca43fdf,0x54caa6bd0bcb2eae0,0x28ba31a144d74eb4e9,0xd3a85905effd33d4b4,0xea5a15288e85135d3a,0x216ae035305d7d7905,0xad7d7573801532a1ae,0xe2e9c43e5945174a21,0x5975701a992ebebb02,0x9709a802a65535e85e,0x2573b017139148206a,0xd4baeae76baa8ea356,0xfaeae7002a6551c20b,0x4596004515278e835a,0x7001d757384d68f251,0x738016c97cd7425d75,0x5e5945175221ad7d75,0xaa6bd0bcb2eae035e0,0xd6bebab9c2d6b0054c,0x1ac0d532a75c4d7e0b,0xa2eac685b68574829,0xd1b6c148d7c0b66b75,0xb17622a6b175e368ba,0xba8368814abe28ac6,0xb4557c5c2561ee82ea,0x5d98da6792f3c557c5,0x23625176a2a4bcfb4,0x11d2eb52eb6d10821f,0x6254b82975b6d3aad4,0x69b4c761ac4739690e,0xdd11e4d1843ddc7dfc,0x380a357db33c74fc76,0x962ee445176e2af636,0x6d335cb177a228bbb1,0x22cc44293dabc363d8,0x110855fb177e211666,0x8db691ad5a42c3d8bc,0xb85e28db6abedb45e1,0x735d3b935b85e38db6,0xeff8bc91735ebebd3b,0xb6d175a36955a24b7f,0x2f258cc6eea3efa3,0x4c2c58a2f17b1918b3,0x862c5a2ecc6db54471,0x44b5ce02d178bead17,0xa637cdf3503316ff5d,0x5a957896a16fcd46f9,0xd0ba5799e5bf179630,0x222bc5e68da22bc557,0x2d57abcd357bfa5784,0xe369606fc5e78daaf2,0x8cc6ee63ef63b6d175,0x37e957d5b4f4742f24,0x7e62bf502d7016f3d4,0x5f25a02bd037ea1983,0xeb17623af1eb5a6d31,0xe3c8e3087b88fbc8f5,0x46afb6668e9b8edb9,0x117a622f4455ec5c70,0xac5da889ac5eb88bd5,0xd6ead74eeb5eb5add5,0xe1afec3699ac5ec8eb,0xd10845ed8845ac8855,0x36abed1796368928bd,0x2f8c68d62f846d17be,0xa2f94685b6857482ca,0x82f52d0a0974685750,0x802bff1802d3518a2b,0x88be7130537d82a491,0x7de2117da22fac45f4,0x8bf310d0bcb28bf111,0x82e2fe4422fdc45fa8,0x5b45b45fd8daefc831,0x30be71355a04bda418,0xc30bfd1a30526111c0,0xb4205a2ffc7de1adb5,0x8814e30044d12d0844,0xdc0d65ac1a5029c0a3,0x1476bbf00c2c06829e,0xf19200c2fa44d6cbe9,0x500dea304de79e1ada,0xbb3141975183460d1b,0x40c8]) (by decide+kernel)
def stopd9_9:=stops 46 [0xa168bfb470bfb490bf,0xe02d17eea47fb520bf,0x68315f684297e02d15,0x2892fcb0cb2fc548ff,0x1a3f96c165f8f71fcb,0x7f2d83cbf2cf04bfc,0x8b17ff0b17e59417f8,0xb17e70b17e90b17e2,0xb15e00b17f20b17f4,0x18fc18b15e214b17e0,0xf8447f1023f0811fcc,0xbf21c2fc5642fc5c8f,0xc7e4263fa871f80642,0x21e3e90f1ff098fa84,0x37b1bc538de29c7f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 2360 1525 [0x5a10c16d86b6d31aad,0x88e0183326df1971a2,0x340cdb279e1adb5030,0x4c300c7da185a33bfa,0x51a3068c1a33a8c10a,0xecac604bd651e0c8c0,0xaf0d6c94e4018335b2,0x9c3414fcf83c30c071,0x5b53eb6d162c0f0607,0x677a8b4c3301ab40f2,0xde4ae7001b6d73d478,0x2443e20344ebcefeb,0x896a4d5e1816225a3,0x8e2051c53e4123f788,0xc1896fdb7ea6d52502,0xa301c40b43e0444703,0xce086bc25a30347d85,0xc5a74ba77128c0f103,0x505ea5a720b1b0e605,0xc30344c7602e80398e,0xb7edbf6d3180b265a1,0xb5b1c0f0610a7c10db,0x8c111f08afc95df81e,0xb80f5a10a7d41499c0,0xd7f39214f88640f5b6,0xed49460a8f8609881e,0x8fc2075f5cc940a73f,0xbc051c40a38fb894a8,0x656768cd5ac66300af,0x6305c7de571c0561aa,0x15ea0190563064705,0xd1115b8467de18362e,0xfae02b4ca307c558c1,0x7c308464564146957a,0x611898c40689d79dfa,0xa8fde402eaf2b57018,0x623c9480f0607bc64a,0x5184a2419c637bc478,0xe3b5a635ac055e81e2,0x1b8945f002184d69d,0x4ac3d8017012b800da,0xd305c51659b2cc28ae,0xeb61ed21b4ce35c6b4,0xa55c6309c4d2b23375,0xde316b78cc6154174c,0x7898293702e8039859,0x151183a2304c446460,0xec3d8461289860f88c,0x48d79648c4152af982,0x73ebc30ac6bd6d7861,0xc4a03dc40b782491af,0xbc10fbc10d7a8de20a,0x85a2ef83cf29fbc10f,0x8a84b5e525185e2ef1,0xad6f7ad6af33718964,0x201809f1536f7ad6f7,0x7ef043ef043ef043ef,0x61988b186222e0f3ca,0xdb417482a12d79494,0x4aa0b5e4aea08c351a,0x11876230e4461b891e,0x757989461f8a928c3d,0x5e1886225a31045887,0xa03dc40b7a0b1d7b9f,0xef0435e02da0b90e44,0x2c84b5e92db3c2764b,0x3acf254ba5801152e0,0x4da9098ec2531c44aa,0x3ebc31146bd41b5887,0x7de2029f09f3623af7,0x292a4d6784ec97de08,0x238b10e55c75e425af,0x7e039f6d786248d786,0x7039e4068d5e13e53c,0x9f19cf42503ddcf3c0,0xa758ed5b476c4e302c,0x1e7e1e4b2c008a1e7d,0x5c006d0f3c62688c4b,0x288846278d04ab8d09,0x62c43a79ee4baf4946,0xbc90db5e18aa35e18a,0x4391280f7102df7bdf,0x1e95a01af043ef0430,0x979eef18ae2ef23cf0,0x7a45825f177a12d794,0x1b7d686d09968c3712,0x97ff029cce7b968c59,0x5b1b55fb6d009f4f4e,0xe251a6d18ba368b68c,0xda1b436da823a79f56,0xd1aad4984b462f8da6,0xc23e039e9b52cbbeef,0x7b880f714da102d18,0xcf72d039f6db2ca9b4,0x48df04c2230b453699,0x4980b461c89be430c4,0x3f6315c462589be9f7,0xf19ce37cdfd75f57bd,0x44440675d4df37dce,0xd6ec3198c0e5459652,0xfbfbc0b1ce91fbfb98,0xb351daaffb8a657cc2,0x1111022236fedfa711,0xb68df34c6f9be6a8c8,0xedb79f6a59b7f6fd26,0xa2318c6ad4b205a073,0x8d6da9646338da618c,0x25bf4811114dbff7bf,0x2ef4dae77ad738205a,0x662d187624f48b04c6,0x219a5edde31346ffcc,0x6ad57edb69df481291,0xd47ec0b4db6affead1,0xc598c27cb6d0129162,0xf77e8d56906511e048,0xa31a454b79e05a965d,0xe7879e1039f5680cd5,0x446178a79e31ac79fe,0xf47df90c3312f7e099,0x5389cf4fba4c05a30,0xd73d5fe7f3ea9d2ffe,0x7ef9fcf34d5efeb9e2,0x78429e78c6d1f11cf4,0x46630397196b9f6fae,0xe7d6b1da6c46335bb0,0xfe6fcdfa6f1b331da9,0x6fcdfa4d6da832ffef,0x6378db6f3ed4f3d34e,0x926fd0e788c8c711b4,0x1af016d06bc20685d7,0x6c95ce00356881f782,0xb6a7d6da25bf6dfa9b,0x68c6f102d60356cbe4,0x2996892da9f26daf59,0xa17ef0017380081681,0x7de086bc05b41af081,0x43e20344ebcafd79c9,0x7b9f5e18e6225a3104,0xf536a9280f7101ee24,0x16a7c97dea0dbb7edb,0x21af212d7a0b463888,0xaf043ef043ef001f78,0x8fc2053cf56006bd41,0x6fdb7edbedbb6c94ab,0x2557c0f5ac14f821b7,0x6d702314c7c2075eba,0xeb6d0a7d41e7da318c,0x7de725f78c9463a881,0x9c6bc03dc407b8fa49,0xab58c3f10e3fb1c209,0x10879fcfd42ef383af,0x9e109091f862888c4f,0xebd7d7084848fd4aeb,0x1083991d7ad2037475,0x47704787479fc7afc6,0x3b8f3e038e728f9f5a,0xdd101ba328c791f786,0x61e784d18c28147280,0x3e08463e88c7b10cff,0x22319479e99463f884,0xa320c7de19023cf18d,0x1ba204a0374406e8c,0x2037446428cb280dd1,0xf80081cff0c87101ba,0xf001f7821f78009571,0xbcc4a073c00a7de8de,0x188e21f101a275e57e,0xa2f75e4db5e191235e,0xcf25ae7fbfb98d6b92,0x48a4284b5cf52503dc,0xd417506d1022fd0413,0xd0a68bda1e4b47dd05,0xb25e7da718ed6db0d8,0xd794f325e7da319c6d,0x358c8d1b46458db60b,0xb6d0ae9056358c8f15,0x8d816cd6ea146488d0,0x58e859c23a16da170c,0x546d192636d82d9add,0x440158d6325c54d632,0xc9d11464d88b68a326,0x42368c9f1b6c173358,0x5a00ac6b19462a6b19,0x1c8782e823a5d6a5c2,0x22a6d31d86b41cc6b2,0x37c62da630a9170736,0x2cc28b2c65288a630b,0x630ca713190f05ccd7,0x6b71adb5c6b6d19522,0x1af5f5de7b935bcf72,0x88c9314da322c4936e,0x12d7006194e361864f,0x39d13316ff5d44b5ce,0xb7e6f0ca2380616030,0xac4c602de2dfc1e180,0xc29a85d1936ba8c32,0xa32344b437e32b46dd,0xb5c61865088c9514d,0x306fdc0186548806d4,0x6311c097b503039f13,0x9d6e53996b0600dfc0,0x5188c9714eb191e38e,0xade7bad7ad6b708ac6,0x3a114158caf1d7add5,0xa6566d8cd698d6a558,0x26af158cb31546588a,0xf28cb5163580cda6b5,0xa316c43b53ae9a7a75,0xbb94fb35fef0f0ff7d,0xb91afa05f78787daa6,0xa33cb9628b2e5d0a66,0xd0a46b892f0b8dc80a,0x9760a433cb9628b2e5,0xbf0b8dc00a967535dc,0x4ebd2cf68b2c54ebd6,0x787fbc518ba22da9d7,0xf0fb54d7635feff78,0xb28b2c35ae00a997ef,0xa65535dc17735e40bc,0xb699aec6bc532658a6,0xdf6da31644d196e26d,0x583a7137dfef487fbf,0xd0074eb892f9d8cd2e,0x8be26866db699ae46b,0x1afaf7a43fdfefb6d1,0xec65cb197229e6a6bb,0x7e232f46d4eba75e32,0x9d74cbf78787fbed19,0xb961e1fefb5378e5da,0x48fbc3c3ed535d8d7c,0x756a75c097cec72c1d,0x3db68be9605a9b47e9,0x18c23e0ead4ebd5a02,0xc3fdf6da31647c102d,0x3eadf35c8f2df7fbc3,0xc1d58fbfde90f4fbe8,0xc11976a75c097cec72,0xaf5af972c3c3fdf68c,0x1fefb466288cc31b53,0xc3ed535d8d7fbfde1e,0x83ad14ca9d7b35fbc3,0x3ae9d7a75a75c09610,0x4eb335e995]) (by decide+kernel)
def stopd9_10:=stops 50 [0xff0a8fe8747fa1f0bb,0xbc5062fc00a2bc00a2,0xc7f4d63f8c11fc5062,0xf6fa3f8a1ff0c8ff85,0xf0c90af0090af0090b,0x5437aa1fd368ff86c7,0xe72417740e1769bc6f,0xcaf4e23f9c31fdd78f,0x2fcbe8feec47f003e,0xd1fe8062bc0502bc05,0xc498fe2f47f42e3f93,0x5780905780905fd01f,0x98fe7147f7663f8690,0xfe3fe1d1fc00d32bd1,0xfc02e2fc30dee047f6,0x2e1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 2418 471 [0xada709698ea23183,0x78ed7ad0700c996a0e,0x685198e366b20aa5a4,0xb3d79a81e0aa6b2338,0xc8d4087d7514d2eb54,0x50d6a332478d5ce401,0xd79a99cdcd65ad43eb,0x4bb5d5423181d98a79,0x65444c989108811b75,0x678910ccd119962442,0xa8b5d121c4721f4446,0xc6313185e58da14b93,0x866988cd1131863288,0x3cd48645a988cd5131,0xe4354dbf19ae36d8e3,0xeb512d4b93aa5c9d52,0x2319b234cd2447be83,0x1ac918cdb1a2552355,0x75508c6076a2cd9ac9,0x4e466f890cdd1d52ed,0x708ea9727516be2438,0xe2a3a4d44646718986,0xfd7573b5d5ce23519a,0x98ce712219ca35efa0,0x6da355a33a46da2ab5,0x531c26b6a7541c33ac,0x75508c6076e265bf13,0x2265c6d2b6d162d2ed,0xd35b69be6fa5ca6a47,0xcd71b50f1c432319c6,0x8915ba5bf4ea9741a8,0xd7501c33bc4c6b4676,0xe4536ff54b93a8cd71,0xa073aa5daeaa118c0e,0x9d41e9f350190a5ca6,0x148bdeb5023181dd8b,0x1131bdeb4c724a580e,0xfd7583c700c84070cf,0xcebff7fd2ed7adc05b,0xf31ad435a8b5acbad5,0xef465ad43eb5769a8c,0x44e7deb50e42638f20,0xf2fe79b7f6ffdeb48d,0xe5d8e9054dbf13cd65,0x8f05625b8cf2e5b9d2,0x3b9c2ba5d392cf5e38,0xf5161ca6bd00721c04,0x7371d2d383e9c1a70c,0xa846303c114f3af1c6,0x513910a2256ea976ba,0x6a2322ecc4d6852e53,0x545923ab7faeae749e,0x8f6a5c45a8118c0f0c,0xcf1c03214b88b48700,0xb5ceab5d6dae7216a7,0x4ea83adb5ceb6d73ad,0xa726d4b936a5c9d52e,0x8118c0f145cea0fb6d,0x8cf71b6d133236955a,0x390fa6233ec48867c8,0x91b4d56d38567880e2,0x98c33fc467e8db68c6,0x701e6a4322d5446808,0xa6692019bbe0380b60,0x828d129b1a9b18d031,0x73ab566cd528d528c6,0xa98ed7573b5d5ced75,0xe7507ebab9daeae76b,0x4890d071408c6078e2,0x1634e15a220384e468,0x690e6351191a1a261a,0x910d0f14c234c2301d,0xae75b6b9cc5acc6888,0x3a83edb4c75b6b9d6d,0x2726303c914daeb2d7,0xa450bd22ea0591ce33,0xe1a146898d0a9d7025,0x5a7202eb019eff80c,0x710b5701ad82a8cee2,0xcb34534b30a6a59d0d,0xd0f0e132c4c6079e26,0xd52e4ea803d6bebab9,0xd6268d151342689ae9,0x6f7fbd21feff784d18,0x350789cd3af5ad38c,0x7a229e686b88ceae34,0x75a14f442668848110,0x848f84428db5afaeae,0x68b889d71b44ce8f84,0x3fdf2c68c88be97e14,0xe36d6bebab9d6fbc3c,0x46d18da3e18063e179,0xc7c1f0d1d11a36232b,0xfbc3c3fde11a3e231a,0xceb6d73b5d5ce035f7,0xfe6bd383c3ed73adb5,0xb1a4235ef487fbfdfa,0xf7dffbfe348c683f5e,0xc426788483107a63ef,0x1a4a35afaeae76a14f,0x3fde34ac469488d271,0x968d6bebab9dafbc3c,0xf78d3311a62234bc46,0x7eaed5c9d7dfef0f0f,0x878d351f7a1aee7078,0x110841ea8fbc69b887,0x75a75eb5db6b9d6854,0xb035535a75c00b9d6a,0x588eab74719ad3ae06,0x3e2568046303d714bb,0x89ada70047ff4ea213,0x38037faeba39464637,0x7ac0f35751a9ff81ad,0x3909a232c1ec8a75d,0x71b6b5139134232ed,0xf2fe7937e6fc63888c,0x8a2892e41526fd0d65,0x4b605a35cb9628b2e5,0x3af5b92ec148d640a0,0xd78814cb142c6b1a72,0x32ebc945b18d075d48,0x94521035e84bada5d9,0x251a76210b9af6022d,0x7597aeaa721083dd16,0xa7516ce266a66bd751,0x435d1e6aa4a2d8c750,0x790841ef8e1af5f5f5,0x7a2a6a34e475c7d75e,0x2157aea27234fc791a,0x8d43108d4115351a76,0x450d766a66b741a812,0xa146a38996c82ca351,0xa9b441536b0cec5ae,0xead319ead1a92325be,0x310841f189b6da2db2,0x6d390478716e00584d,0xd5a1ec5aeab46a58b1,0x68a9698c896a4c25b2,0xd40821f6ad019ab46a,0xf0d4f1f5a9f26d4faa,0x4f936a7d5690e111c0,0x9690e11903c35447c1,0xa6d11c45b038cb4470,0x89aa5c25a66b035135,0xf28fbcab46ab47ea35,0x31c701c35245423181,0x1c3534507005ef0d5,0xab8a8e119f786aa8ab,0xbeb80e4eb1ab23c386,0x635ac3e9daf5d6a976,0xdbafb2df0d5d1221ab,0xb5420841f38896b9d6,0xa975b698e011ed4bad,0x5b6b9d5691ac8f1c04,0x51dac475b6b9d6dae7,0x7d22eb6d7394b75eb,0xe0194da439047408c6,0x2e4153698e1ab236f8,0x8a2cb9628b2e58a289,0x15896e33cb9628b2e5,0x357c6d725d782cb969,0x9a6338d631b751ac22,0x7de26cb962c3cb962,0xfac3cbd4096135c421,0xace2359475d54d7a00,0x3ce26843aea2dac4d1,0xf2ca1e687dbd32b8d1,0x8b6d13456c884d135,0xcd78128c41108c091a,0xd6d10ea35ac46b4885,0x232c1f88812dbedfa8,0x6eba8bacbd7553909b,0xac750a9a89c89a3197,0x7e31cc46058dbaea2d,0x235ea6b2f97f3cdbfb,0xab9cd46b888d6f1c35,0x6205bfad43eb5d7ad3,0x47b52e22d4082107e,0xa4b4c7012a5c45a438,0x5f1af63d780d685b83,0xde266a35a47d41af0d,0xf6beb896b8ed70351a,0xd439087d135f7fefe9,0xa2720786b98fad4faa,0x40f0d751f5a9f55a46,0xd8d46bb8f98b64d409,0x4a8d4a8fd06ba97b1a,0x75a8d611ad71eb5f79,0x351ae2266a35ac6b55,0xbdffbfa75d7d74eae4,0x63c83f515b235b234e,0x6a273ef0d79143909b,0xe79d635f47de1af624,0xbd626a35fc5cd65f2f,0xf0d831e791b022997e,0x683568d631ab45f12d,0x5abf1abf1d1a8d6d1b,0xee29b7512d1b0a2ec3,0xb26a9948d64e42107,0xdd428d871a16db69d2,0xd60a46b505a7182d9a,0x8a16358d891535a5,0x5d60e462eb5ce02d2c,0x516e234175052eb5c9,0xa362c54952ea02eaf2,0x5d2dce5082107f62c4,0x1170447044719adce1,0x5f5dcc6ba3c72928b7,0x74e1b1234ec7a761af,0xf44cd7ac0e1b1634e5,0xd8f121b1a2810420f,0xc8d93108d91131c01,0x4e905946ca8a1adc72,0x105a7182d9ac4d74eb,0xa66ba1ac0d6c15cd6e,0x9d52eb440cba08a14c,0x73ad4842008e1289ae,0x1ad92d6ae725ad7d75,0x20842018a4266ba128,0x2e53503902d4badb54,0x75ecf3581e3a4d5095,0x7573ad17c21080a299,0x5ad7d7573ad4ebad7d,0xd82038fb5e23581aa6,0xdebaddbe8d971b07d0,0xa7f4ffaedfbfefdb6d,0xae36647daf5aaae3e3,0x7db4fe9fccc74fbfaf,0x6dfb6c0b27f4fe1fe8,0xb6ed87fb1f43938dbf,0xa71f2aa89131f63e3a,0x8e2fad61b363e4e389,0x36b13b13b13b000f8f,0x9355518ee3e55517a2,0x119962e894c993b589,0x86a98f869e8bae8cf7,0xd9d1746c68d86bc8f,0x1b462e8da11f0d9f1f,0xffbf6f7cbf2fdd74bf,0xa94fe369c6c36946de,0x95759e359e3f7fdf4b,0xc6d58a7f1b5234b3c6,0x2a7f4fecece36b4695,0xa45750bae85b685748,0x3948d8cf49fd22ebeb,0x9a3ef81e0a24344414,0xe62353c6def8cf9119,0x446d78da99d3fa7f1a,0x6338db31b7be36c]) (by decide+kernel)
def stopd9_11:=stops 49 [0x130bf00d0bf8400bf,0xe31c017e107f0010bf,0xe02017e02317e01417,0x2217e005797e304017,0xc00629c0062be20fe0,0xc02e2bc00c27c01427,0xc04c2bc0342be1002b,0x282bc63802bc0042b,0x802bc0402bc0462bc,0x423c0442bc00af2bc6,0xa23fa571fc00c23c01,0xa3f801bc00fe6b47f3,0x3dea1ef50fe2947f1c,0xaf1ca18af3ea18afcc,0xd418af14a18af32e18,0xcc18abcc18afd418ab]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 3377 519 [0x3831c6cd8fabcc70fd,0x622b7479e48858b602,0x8658881e17a63e216e,0xb723e1b6e20786da8f,0x31b7a3e081e1b763e1,0x880f0b1640788c7913,0x1f0dbf14f842701eb4,0x4888f84878fa8d8dc1,0xf2499b30e6635e208,0xf83e1f4fb3fcffde14,0xaf14fbbff7f4fb5eb4,0x51727c370c6bc1af0d,0x9611f786e38da9f0dc,0x9f271c3e58d784b288,0x1ab07eebd69f77fefe,0xddbf6dfb6fdb7e8545,0x47c9c717d6b6381e56,0xec0e0f4c4c6aeae372,0xa0785ea8dac4ec4ec4,0x46678d3e05303c4c9a,0x3c40f0d3f1f53e33ec,0xcf8dcd103c372c7c36,0xb9e29f53ecfb3eaeae,0xccfababa59f1ba23e1,0xdd3167d3e4abb2d1a7,0x6b1c2263fbccece9f0,0xebac7b6b1dd58e3754,0x5eb131f5f5c4c77563,0x6387d638a36bc71f1f,0x523e431c3fe8b98f2d,0xe4880e46e48f94c713,0xbd7175d16ea22b7c79,0x2cc4d8c791f0c171f0,0xed8f86ec8f86eb8ba3,0x244463c8998ddd1746,0x8d9842c5910b1645cf,0xa49c6f089b1bbe26c8,0x67f9f8de31a6692319,0xbb359b30f87c6f28d1,0x43371cd1bce24f1c9a,0x8930bee24c984e1108,0x448bae930e5624c34b,0xed8844d58f848a8f84,0x71749931b6a3e264c4,0xb86f48da6fbc0038dd,0x75baaf57da37ac5c6,0xf5c6f68fb5eb17b620,0x365952d5c6a2b4abf5,0x8b77134570884d09a1,0xf860c8f95ab17b6210,0xf78f92ac63e8f863d8,0xd11744945a48f8d346,0x547c35045d7467e88c,0x88ba36444235ec7c35,0x71746fa8f86f98f86f,0xbd5e157cb2f3e728df,0x975328dfb108df910a,0xa34ad2d5c6ad5abd5e,0x78e011ae637fc651bf,0x61e5c38a6cb28e031b,0x1e1c271884219b2cd1,0x72d1870d3230e17e46,0x154622d24500757c38,0xb47038b8d70e051b4d,0x6e26881d62efc55eaf,0xb59180ad5eafd7d715,0xd15c621342684d9654,0xa62118222ae822d0c4,0xf19fe2334c55e22b18,0xf6f9651aea2354442a,0x42af1c16238246596d,0xc602c04b6fb7ca3834,0xb053e086ddbf6dfb6c,0xc0f0e0f1f0dd9103d6,0xa4d0046f78fabc971,0xad3180f0e111f053ea,0xf86098901f78c95c07,0x42515ca35e229c60a8,0x8e13197c44a2a8c7de,0x35ec703ddfc0975812,0xdaf3abc38247de1c2a,0xdffde125167e35e486,0xb6fdb6013d7ad3eeff,0xdd103c222c6ddbf6df,0x420038ddb103c4c989,0xac0f0bdd1084d09a13,0x8e171f2422d247c69a,0xfb9e3404466a8f3d32,0x1c323e1b2620786a18,0x73e5979f39470d881e,0xf9a651c3e3e1c3a29f,0x232a7c969a3569f4bc,0xd21f787118dbd3e1c4,0x38a447138a42389471,0x8add41d741b682e102,0xe0910875eb115ebeb8,0x626359210d09455688,0xb8842ebb60e5e360d3,0x586db8fad608555448,0x82b16f22e4a37745db,0x3191c2e3e50231fc7c,0x38ac5d0846be8f8d41,0x94c1098c8e2d1f18c,0x47188ca38bc6096a9e,0x7b6d162c27288b0e59,0x91a85fb14da38cc6dc,0xb3a2edb689ad1f7356,0x86db48e46e58f858b1,0x7c306c6ad5351c6a36,0x88f86f88bb6da3204,0x79978e2b17470c8f87,0xd5ae3b5f5ecd65f2fe,0x19a8d571f29acb5687,0x9e5097816e1a8e371f,0xd7238ec65e38e46a5e,0x37b2f978e3f1e471e8,0xcf8f880f088d1f2046,0x496381e1c822440786,0xdf31f180f0bdf1f18e,0xc840f0e4313180f0,0xa39147de3871b8fa87,0xad03c9266ceb531c45,0xf0e49124f87238b3f7,0xb1c0f77fefe9f6bd69,0x51c9a35e0d787258d7,0xbbff7f4f8c70d6f113,0x9f55a873edbf75eb4f,0xb48d44e40f0da11f5a,0x716881e1bea3eb53ea,0xf1f6be6b2f97f3ccbc,0xa7c9e5097816b1a8e4,0xf787298f29f0e51197,0x1a7069c395469d8f4e,0x7d39cd75f5f070e57,0xb834e8d3a88c60e5a7,0xa4426bc7c44223c6d4,0x8e1086e68f8886d18b,0x3186418f8c617c2369,0x18c8e1b1f18c37dc5d,0xc393c7ca386bf8f9c7,0xa48c66937e39646d61,0xf8d10e5d166396c699,0xa74ba7336639844872,0xbebd0e1cc634e0d385,0x5118c1cb4e0fa701ae,0x84d2895a97069f1a7,0x151c43231d44d698e0,0xad78f5ad26fe870d77,0x58e671ad6aeb58e651,0xb1cd63aa758e691727,0xd7573ad0a8e2108666,0xf5c3ff8eb87311d7d7,0x2f8dbf11b662369475,0xb17c6ef887d511b9e2,0x63ae1d7d7d7573ad4e,0x4211c1a237e442116f,0xd71ad712516ae23874,0xd6dae75b6ebebdb68c,0xb2f1b2f18e6d1e35b9,0xa488421a65d7b35cb2,0xda71b431e886011b42,0x4eb1bc22374446e088,0xf8846fd88452e886d,0xb1cb2368e451b40947,0x854b19650e51cde266,0x6a110c7e2180c42c08,0x6b5fbc400887351f78,0x36a44cd626c47c2474,0xf188dd31f67fe1b562,0xbe514be3289fb1cfc6,0x47caf5eb96516fa32f,0x651bfe237f444d6321,0x119b23ef9651c423e9,0xc08f86ad8d6bf78d03,0x1c7c38ec471c889ac6,0x8e5d11cb6239447c39,0x63ceffefd7e6bf7a75,0x53442738848910f5eb,0x8c43208860510b0621,0x7587880310e6e21e1a,0xd626cc7c247c7c2244,0xcfe0ff99c6d6889df1,0x88a25113fa21f1bca2,0x7f115ce21e2a5c4530,0x7c30847c2f8c75878b,0xc470088cb51d6321c,0xc5e2388c7c384c7c38,0xe3414466d8878e3111,0x831f0d5d1f0d451d61,0xe3f11c7a23654758d,0x4472f88e531f0e491f,0x368eb0f0fd61e1e398,0xe22ad07d6b1cde3ac7,0xaaad556a86a874511c,0xe2e55c39d475547398,0xe86239e47dff7f51ce,0xabb471b471818fad50,0x8e02ad1c6d1c61ea87,0x201c550e7238eae3ab,0x8f8e39c4551cf6358e,0xdf545338aa27fc52af,0x9fc551cfa2a8b83157,0x6e8fbeaababb471aa3,0x3a0c47408fbe341c46,0xababb4718e8711d0a2,0x1b4e236cc46d28b471,0xa245a38da38d5d5fdf,0x31c768e31d162aeae3,0x8c8d8c71cf63263843,0x170a22ba479e48b9e5,0x911c71d1e3ef0e8d12,0xa8e3ab031c7498e38e,0xc7d48bde131e44cc74,0x21b8222f8dbf149380,0x451f24848d8e389191,0x31d322443a5c59e387,0xbfa71da88da88f1d9b,0x36c447388ab8f8fdff,0xe9b1555f95aa10b47c,0xd422e1d3e23a7475f0,0xa9c751d4a23a8c5de1,0x9c44b188eab11d5223,0x5a2aed0c6d0c758e25,0x55d948d948fbff7f1d,0x21a8aad446d4463abc,0x8eae3ab8ea85531a54,0x1d6229c71ce22ae3ab,0x2a8a011c7a65235757,0x98aa2e1c55a7d514d2,0x9f555d5da18d5f7875,0xc3ad469f1a122337c6,0xa18d5d5da18c75b8fb,0xf4f8dd110faa2373c5,0x571d722d0c6d0c6aea,0xa358eac4c7f0ebb157,0x28d63eb58eeac71d7,0xeb1c6d88e3e3bab1c4,0x231c4048b98faeb1c3,0x45758f3c9101c8eb11,0x6188ec111d7e242e24,0x5c9098f22663b1447,0x710198de1117c6ef88,0x3b1d962cc7648910ec,0x11da223b3c71c76688,0xb5610e4421b8e38ed3,0x710b122155442768a,0x1cec55e1aa44323886,0x88e8d11cfa2af10162,0x6d636d63563afc4759,0x9115e223b5c476a8ab,0xe2e1dba2e1db63a8ed,0x57788ee1157abf51db,0x6ad2dac642bd63b8c4,0x56af5629ac558a0715,0x1a562e3445c588aed1,0xbc4563b5c476a88ee5,0x23b9c55e342c46708a,0xac6ac77688eeb11dd2,0xc470688df9156dac6d,0xc55ab6d636d635637e,0xab1de22dac6dac63bb,0x950e7a260d5626300a,0x158ef31547608fbca9,0x8a4cc2b1dca322bc70,0x52adc02bd4c6f7877a,0x4056307c558c1d1350,0x4469563bdc40562bc4,0x8842d1f2b57dfc056d,0x3bf4477d8e3fb1c77c,0x3af870588ed711daa2,0xf031d47808bbce1dfe,0x2b18a22313c478288,0xaf8fbff7f1e0e2d7c6,0xa236a231e122adaf8d,0x58b10aae2ad5843b16,0x3cf0d5a21924430488,0xef0e7f1e7880d10e7e,0x455b5f1b5f1ab1d863,0x1c55f3d58a6d156282,0xc52ac76b88ed51562d,0x1a1a2338c79e9563c2,0xe3563c3c7de1e1a3cf,0x22d5c470e8ab6be36b,0x2ad5b5f1b5f1ab1c3e,0xf0f1316be36be31e22,0x478b8a558f151c74ab,0x8d2bd695b84563c64,0x4158e0b156add4ac5c,0x98357898caa55843d1,0xc51547478aa6543a08,0x8f0b12158b8f17158e,0x9406478e89878d898c,0x1e421f8ca3c7c48569,0x1e423ae3ebaf3c84ef,0x8f23a0448d43058a75,0x47918eaaf5d44e475a,0x88f0d11dea23b9c54d,0x5ce6b2f97f3ccbc78d,0x351e4a266baeb50fad,0xf291e791e4e204bed5,0x87418a046304411978,0xc724b1c070f2b122f7,0x80e1e5a2637bc3ba44,0x228c0e1e4a24380655,0xf167aea0386ac8d387,0xd446e66cc7988910f2,0xf5ab9ddffbfa5cd446,0x6a35aabad47998d6b8,0xfbfa75a70d7111351e,0x844316a236a234ebdf,0x73ef0e85143909e23c,0x5e3c747de1dd6246a2,0x9a8f37163597cbf9e6,0x79d8f3c8f391025f68,0xe574e1e7a34ec7a778,0x5d383e9dac0e1e7e34,0x706b11a75118c11147,0x131c010eb7121d0e29,0xdc54710c8f0f130eed,0xf4110198e59111c3c,0x455ab088e2cc7a1891,0x43258861110b1a2156,0xef101e21d1c7de1acc,0x474b88e89101a88fdf,0xbc558a0b11d8e23ae4,0xf10158b91157ef5629,0x19ca3ef563c44558ee,0xe4e34d447eff78d0f1,0x7de3d04479c88f2f11,0x1245a88fbff9dfeb5a,0x3c42ad884f31091e21,0x3c35a8864d10c26216,0x88e8b10f102221d244,0x8a0d11d9223aec474c,0x310f153a229c445158,0xdee23bc443c5c988af,0x2339c43c78f88f1311,0xec479888f2910f1a22,0x78b3718e6d11e8623c,0xc685135d3ad3a41473,0x69d42b0cf4cfd0a1ad,0xb05419c49088a2b841,0x14d4b3a1ae216ae035,0x842113c4d9668a6966,0x7ad7d7573a1e1c27b8,0x3421135d3aa5c9d500,0x5487a651546268aa11,0x2310853af5ad38c696,0xc100d41f528c47108c,0xc608a229950d7119d5,0x9b512b40d52ed75108,0x89135a06a9709a89c8,0xbfd7573b0d5c708c8c,0x842298a6dfb8e487d5,0x63d6bad7d7573adc70,0xf1c51b5e3af588531f,0xaeae75a9d78f8e2fb1,0x3af58bb51f2bad75af,0xa2a8c7c108aad11c12,0x9d6dae76bab9c26a24,0xf7b1aeb5ccd6e75b6b,0x3ab56115440eff06ba,0x71c6d88d6bebab9dae,0xfaeae76a9eff8e1d14,0xa80ac5788ab1c1635a,0x43511a75a7bfbb5701,0x4685b6857482f7fefe,0x5935d0bf54fd0a1d4,0x46db05235a82874b17,0x8d6399454d74fda33a,0xb6c185440b4b002285,0x5d41b5c979f60e9a36,0x81435b811546341750,0xcfb46758db00459589,0x10845916251cce2a4b,0x74bad4b936a5d6da44,0x54b829726d4badb504,0x4729ac6c28896a8e62,0x6c53698e23591681ad,0xe2eb5ceb42ae884211,0x82e75a66b7081310e9,0xa29d6972128b9510b,0x8ba2c6b1cd2246b1b,0xcd7a8815197a812c21,0x66bd0945cb88754ebc,0x58be2fe1ac7358ebd7,0xe118c6c44b8ee6b17f,0x17f5eb005f10322e0b,0x10a45f1e8e23d1445f,0xea17dd42fdb42f8f49,0x15a46ba17c40b8d0be,0xb5d0bee1012930f3c9,0xd88947328c9ac5f17e,0x1bb6d1e96364842308,0xebe26e9fa7edb5d67,0x946c66b17c5f0faa36,0xaa26ec91615846ac11,0x986d4eba271036360e,0xf68ced1b4094984984,0x1e9a28055d781335d3,0xb07571b5a635a2f801,0x41b4408b9b1925a7a7,0x71952517323417505d,0x108c220047338d781,0xac8dadb0619102c2f8,0x5d417506d325e7d83,0x6d0022e7474945ab8d,0xf4f1b2d325e7da33bc,0xd220842338a6d70168,0x5d569856a5c9b52eb6,0x1c46b61c83214b936a,0xcd23af58f4f1d7e6b4,0xd6856310842348a651,0x9d6e103a21d6c5d6b9,0x970128b9f10b82e75a,0x36ea05a3d3c6cb4cd6,0x68bf6da2c584211ac5,0x65117061b102d1ea23,0xa3d4c6d0db681c89a8,0xcd48944d453b8b8205,0xe35b1a89ad9b8d9b8d,0x68a651cd63af58f4f1,0x711eaa368565108423,0x5ea207c43ae8eba8f5,0x2e8443aea3d64436a7,0x2358f5b1d606a04a]) (by decide+kernel)
def stop_d_9:=(((stopd9_0 ++ (stopd9_1 ++ stopd9_2)) ++ (stopd9_3 ++ (stopd9_4 ++ stopd9_5))) ++ ((stopd9_6 ++ (stopd9_7 ++ stopd9_8)) ++ (stopd9_9 ++ (stopd9_10 ++ stopd9_11))))
theorem stop_l_9:stopL9 stop_d_9:=(LevelN_append (LevelN_append (LevelN_append stopl9_0 (LevelN_append stopl9_1 stopl9_2)) (LevelN_append stopl9_3 (LevelN_append stopl9_4 stopl9_5))) (LevelN_append (LevelN_append stopl9_6 (LevelN_append stopl9_7 stopl9_8)) (LevelN_append stopl9_9 (LevelN_append stopl9_10 stopl9_11))))
def stop_x_9:=toC16 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:518=stop_d_9.length:=by decide+kernel
def stop_d_10:=stops 42 [0x603fbe1fc478fe087f,0xb03fce1fcd0fe3247f,0x8a3fa21fc80fe7647f,0xae3f9e1fdb0ffb87f2,0xaa3fd21ff40ffd07f1,0x23f881fd60fe40c7f1,0x83f961fed0fe387f32,0x383fa41fc50fff07fc,0xa63fc81fe80fe3ec7f,0xa3f801bc00fe77c7f1,0x30de187f10]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=518) (nx:=stop_x_9) (stoph 2973 179 [0xaf8f8b1fd78b54fa17,0xb1fd62ebc7c58feb8b,0xdffbfe1b38b8beb8f8,0x7d3e4fb93ec317bfe2,0x7862874f169f4fa17a,0x2874f169e18a1d3c5a,0x3e286286286967a786,0xbf6afd862862c7c50e,0x2f1f8fc7e3eafdd0ba,0x767178fc7e3e2ecece,0x5e9f4f17676717176,0xa170e85f5fc0bf14f1,0xb8742fae85c3a17d7,0x42f2cb2c30872c396a,0xc4170d4170c21c7c3,0xd0bebd0b8742fafa17,0x69e28bd3e017d742e1,0xb28b4f0d3c5a78b4f1,0xc7e3ea0b861086c0bc,0x70c21c7c342f2cb1f0,0xfaa78754ff76053cc1,0x4f0ea9faf54f0ea9fa,0x894fd754fbff54fd75,0xe1814f0c0a7869a78b,0x2862862862862cb029,0x1cb0e5872c39600b86,0xe2f1f8fc7c5c3e1f96,0xbf5e2e1f0f8b8b87c3,0xc3135e1d6bc5eb5e1e,0x4ebf5d6bc3ad7ebd6b,0x526a326a34ebeffdff,0x8ba8b2c5035f4fa7a4,0xa2862ea9d7a59ed165,0x735e2b3b3f8f62862d,0x7efdb3b3ea1dbac7ed,0x4fabee9fefdb3b3fbf,0x6e74b429e1b14fd789,0xe3ee8fb85c0a7874f9,0x4f21edd9f87c3f9fc7,0xf87e5ba5ba5874e0dd,0xa9faea9e1d53f5dce0,0xa9f4fbff54fd754f0e,0xf9fe7e1f0fba3ee8fb,0xb8bc7dbab5f9f87c3,0xdc1bb5dd54f0c5177,0x71eb961b8397addaee,0x4dc77fdd7fe5937193,0xf5ebfdd0ba7d8a4dc6,0x8ae0c50e5bb5e9a7eb,0xc570ae74b4b3cb165,0x70acece5046286286e,0x47dce676796e96e969,0x9ca48ca48d9d9dd1f7,0xf0ea9e2e253ca48d9d,0xea9e1d53f5ea9e189a,0xaf529faea9f7fea9fa,0xb63f6eb1fd53af729f,0xcd78606bf3f0f87f3f,0xf9f87c3fa876eb1fb4,0xf5ae1ebebe7e1f0fe7,0x35f5f5ae1d6b875ae2,0xb5effd6b87ad3af1f2,0x4f140d7aa7b9c00bae,0x75afaeae76a967a78b,0x75f7fbc3c3fde28628,0xde86bb9c1e1fabb572,0xd994f2123a7fbc3c3f,0xb9658c7453f5ea9e6f,0xa7874fd78febcb8fc,0x2f3f0f87f3f8fc7c5c,0xe586053f5f2f5e587,0x94f74fcfc3e1f961cb,0xf0f87f5e3faf1fd7a7,0x1c7aea9e1d53f5d3f3,0x5f3f0f87f3fa7d3d26,0x50c517145c5282316b,0x1ebe3ed7d8b1f8febc,0xe58f5c7c58feb16a9e,0xce28effdff0d9ce58c,0x8c53c233c230d9ce28,0x62d0f74f1757ba14a3,0x4f175d34fd7d7a7baf,0x14367a38e36767a78b,0xc8c50c50c50c5d7143,0xc7e3faf1fd7159d9ce,0xd78feb9e51b3b39e51,0xce7b467b46cecfaf1f,0xfa75c317229e7b46ce,0x5e3e46bebeb5c3ad78,0x53f5d6bdffad70f5a7,0xfad7d7573b5329faf2,0xe4ebeff78787fbe3f1,0x7fbd0d77383c3f576a,0xeb58bd6b0f5ebf7878,0xf5ac3ad7afad61d6b0,0x169e2da2d3c0158d7a,0x4a18430861b50d754f,0xe9ec6b0d4d61da1da8,0x59e51b14fd7253cc68,0x3f5c7f5c7e3f2e3f2e,0xfac3a78b814f0e9e1d,0xb961cb0e5872f587c3,0xd61f0fcb0c0a7ebe5e,0x1814fd7a787ac38feb,0xd74f3bee9fac3e1fd6,0x714e28c5035a5068c4,0xbfb163faf143145c51,0x5c383ec58feb8baf0f,0xc5d7ad28a47af5d53f,0x69e2d3c52a23a14e08,0xf5eb4d3f5eba78b4f1,0x50c50c50c50f5a5148,0x7e3e2b3b3ebd618bac,0x8febd6cecfaf5c7f5c,0xc4a781ad9d9f587ac3,0xd6bd7d6b0eb5875ac5,0xda06bd29ec6bd7ad61,0xb0ed0ed4250c218430,0xd7872e9f5af63586a6,0xdcbd40962e2e7c47af,0x4ce317b4c7b976eb5f,0xf0c4d787afd7cb4ce3,0x75afd75af0eb5faf5a,0xea18bea06bd22f49b4,0xbac7ed735e00b862f6,0x718b8ba771a771ea1d,0x3175ee70028ba771a7,0x9ec2e14808dd4f005c,0x2e1b02faf005e59457,0xbcb2ebdc14b85e5da8,0x8742fae85c3a17d748,0x98dc60b861747c2a0b,0xd42f5af8fd3dd4f0d1,0xba3faddaee0dc1bb5d,0x317174aa318b8beb8f,0xd7b9daf3623171743e,0xb95ee8fb76ef64746e,0x1754635463173ded7f,0xe0e3e2eed7a45f5faf,0xed7bb5e97002e18b86,0x3ee8fb9cab46ab462e,0xab518b8bab51ab51ba,0x5e3e9170e9e00bab51,0x5c3a17d7a170d3af00,0x55ba3005eff802fae8,0x5945961d45962d4b00,0x58f85cd7b82faf405e,0xf5c3d7a7d6b982e187,0x5ced4e98c5c5d208f5,0xfb81eedfbc5eeb5f5d,0xad70f5f5c5c3c3c5d7,0xf5a75e3e46bebeb5c3,0x85dced75d6bdffad70,0xab80d40170c5c3035e,0xf0f17435dce0f0fd5d,0xa6bc62a45d268c5170,0xb862eb8a5346297118,0x640bcb28b8bd869e00,0xf5e3faf80bebd0b99f,0x22f2cb1f08600bebc5,0xb005c30ebc7c22f8ed,0xfe00bb071802e1d0be,0xe9e1d3c350a30c417b,0xe1b0f61c7f5e1d6bc7,0xc5f5871f8feb0e85f5,0x7d1a7f18b8ba5958c5,0x19f11a131a3b18b8ba,0x197f1eb9a319b919e1,0xfde0f7ebd9051eb941,0xbc7f62ecac6cac62f3,0xfafae2ec3db1f707d8,0xe9978e85c3170f5d22,0xcec62f1f8febc7f5c5,0x1ebc7f5e3fae2ecec6,0x431b4318b8bb431b43,0x82f1f4eb874f4eb8bb,0xad3af1f235f5f5ae18,0x8c35afaeae70ae0b87,0xd4c975e017965148c,0x5ad32a9af42f2cbab8,0x2a846a8c7af587ae9f,0x7c681c76a391a61184,0x41196719a319b11da7,0xeb5ebeb5875ac35359,0xec31bd86d635ebd6b0,0xed0ed435d0b96f6165,0xc5422300563586a6b0,0x5184a58c535a314ea8,0x5c82f4f005c3142292,0xf5e2e18f863f1f605f,0xc5c30871f0a45c3005,0x3805c97b005c3005f5,0x75ac30d3c3a785758c,0x1d70f5e1c3ee3e1d78,0x4b7f1802fae163ee3e,0x49e34de30856b8f5eb,0xe33ce33fe342a34763,0x7c653c612ea333a33a,0x3dbdcadfc6dfc72ca4,0xeb08577b0caf61bdec,0x58f863f1fa975eb48b,0x871f9657163716396,0xf4eb02572637263943,0xd7d6b0c4178fa75874,0xaf318ac6bd7ad61d6b,0x53e6316d152b8c548b,0x43b40d720b99acc88c,0xc72d7b8d8d61a9ac3b,0x72c3d7a7ebebcb96ae,0x9d7ad7a611a75e1eb8,0xb961e1fefb4a38e5da,0xe1eb87ae1eb8bebebc,0xdf697f6b3dda9d7135,0xaf1f035c0d7fbc3c3f,0x1a75effdff4eb87ad3,0xdb681afafd7bbd1bbd,0x47ef0f0fb54d7235e1,0xe76aa946b346ba46c2,0xf707aea74c682c7aea,0x604667474fd52e8dd4,0x46f246ea464dc65546,0xde5f7aeae76aea46f2,0xbea42c6e17707aeb2b,0x7563e7673db1f6dbd8,0x5f5faf756379637963,0x58f576aed40d7d7ebf,0xee8fbb5faf739e58de,0xd7abb31bd31bd31ba3,0x1bb71bb71eb707a86e,0x37ae37ae3a76e34bd7,0x5eb5e1d6be9f5af76e,0xb5e1d6bc3035e1d6bc,0xd88dd88e9dd8eb5fae,0x8e5b8096b8c72d8f8d,0x8dd88ed2d23976b8f4,0xdfedd5af972ddd8ddd,0xb11da97dbaf76baa7b,0x5c4d7bb11bbb1bbb1b,0x6f046e0ed747dc66bf,0x46f046edc6edc6f04,0xad70eb5e9f5aeedc6f,0xf91aecef5f5c3ad717,0xd75af7feb5c3d69d78,0xb559635e2361e365a3,0xc11a75d2e8f572951b,0xf0ff795b197719a519,0xdc7f75afaeae76bef0,0xfbc3c3fde7fdacf707,0x707a86ed75f5e9d7f7,0x8787fbd0d77383c3f5,0xd3f5eb972c2165e3f7,0x1af53fa397a89af0e5,0x96ffb0ea26bc308bb,0xc4d7b1af5eb58626bd,0xd8d8c8d9a8d8d61b1a,0x468ec6eb5ceb56a8d7,0x83b6d302335e3b5c80,0xbe11eba7daa346ea7b,0x7dfcf6eb5ceb75be11,0xbb83b6d65ee3fbb5d8,0x8c6f8c7ac5ed272370,0x7afd7bbba71cf6ed6f,0x73e31be3189af5fafd,0x7718f6ed77076ba3ee,0xad7eb7d637d63706ed,0xe9f5afd7ad2fac626b,0x135e1d6bc5eb5e1d6b,0xfe9d787afd7ebd6bc3,0x1c701c701c69d7dffb,0x5098e5ea04b61a396d,0xb1bdb1ebd664c72edd,0x74fb2123d6b5f2e5bd,0x37b63d7add7b9feedd,0x5eb135fcec0d7eb7b6,0xdf08f50edd63f6d6bf,0x17ad61d6ba799adf08,0xeb5875ad5debd61d6b,0x75abcc610b511b1af5,0xb4cd6e43a34b2375ae,0xd697212eef61705ce,0x610b511b1ac3235ebc,0xeba7ebd76dae75abcc,0xd7ac2173ad33589ae1,0x5f5ee0d8d626b86117,0x5eba1ac3d75aea6b13,0x5f23642368236ae383,0xd75223552358a35c63,0x519f51ebd744a34c23,0x78f59a519a719d319d,0x5d3c349630e9e1c7cc,0xb197d198b1ebeffdff,0x7afdfd9271eb949195,0x47b93eee7bbbef37bd,0x321630c5c38fbef7ae,0xb6def5f5f7feffac5c,0xd9bf673d9ff7af5d67,0x9ec3d787cef593f653,0xebd7dffbfeb8febc36,0xf4eb0f587af5f5f5eb,0xf15c715c75afafbff7,0xc411c41187515c69ef,0x6f63d7aeffdff0ebbf,0x2360e363a368a36ca3,0x2350a3d756a359a35d,0xeffdfe318e3f1fd749,0x632fa333e335a38c63,0x3f1fd722232923d72d,0x7bd78d63effdfe358e,0xdfe398e3f1fd779ee3,0xd7e767fdfbb8e63eff,0xf7f0e398e398fbff7f,0x875af4fad78ee30fbf,0x7d6b875ae1d6b8bd6b,0x7aeb5effd6bc7c0d7d,0x76ad046da46e246e7c,0xb3de343a3d75afaeae,0x5afaeae76bac3c3f5e,0xbc3c3f5ebd1efe7bd7,0x6b0f0fd7af57275f7f,0xae9e26b4fbf5eb4ebd,0xb8fa75875ac5eb5875,0x9c6c6b677af587af4e,0xabec6c5c76b491842e,0x28eb5eba771ab31ebd,0x268c61b44d67dc7ad1,0x9011ebd6109371875c,0xd7af6d5f7689af67b0,0xd66fda1ad9fbb5dfba,0x7ac3d61c9af5f5cd7b,0x5ed1fb8feb8feb0f58,0x811ba11bb51a75ebb4,0x1b091b251b451b571b,0x8f5eba851ac11ebaf3,0x46754678c7ae408e40,0xae51465fc7ae68466c,0x773debeb90239023d7,0xd7ae408e408f5ebd3f,0x6b90239023]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
def stop_x_10:=toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:42=stop_d_10.length:=rfl
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=42) (nx:=stop_x_10) (stoph 41 179 [0x8fc7e3f1f8fc7e3f1f,0xf8fc7e5fbbff7fe5fb,0xbbff7febfb8fc7e3f1,0xdffbfee3f1f8fc7ebf,0xff97dc7e3f1fbfeeff,0xf77feffe5f797ddffb,0x65]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 1138301788261714034
def wit : Circuit := ⟨[⟨.and,[0,1]⟩,⟨.or,[3,6]⟩,⟨.or,[4,7]⟩,⟨.not,[8]⟩,⟨.and,[1,4]⟩,⟨.or,[2,0]⟩,⟨.or,[3,10]⟩,⟨.and,[9,11]⟩,⟨.or,[6,5]⟩,⟨.and,[14,12]⟩,⟨.and,[2,3]⟩,⟨.or,[13,15]⟩,⟨.not,[16]⟩,⟨.and,[18,17]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 1) (p1 := 3) (p2 := 11) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127819__k14

theorem PEqualNP.Outside.V_meta_127819__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1138301788261714034 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1138301788261714034 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127819__k14.upper, PEqualNP.Outside.V_meta_127819__k14.lower⟩
