import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127815__k14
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
def rdK (tab:L LN):Nat->LN->LN->LN×LN
 | 0,bs,a=>(a.reverse,bs) | _+1,[],a=>(a.reverse,[])
 | n+1,b::bs,a=>
  if Nat.blt b 9 then rdK tab n bs (ad8 tab b::a)
  else if Nat.blt b 13 then match bs with | x::r=>rdK tab n r (ad8 tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x))::a) | []=>(a.reverse,[])
  else if Nat.blt b 15 then match bs with | x::y::r=>rdK tab n r (ad8 tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y)))::a) | _=>(a.reverse,[])
  else match bs with | x::y::z::r=>rdK tab n r (ad8 tab (Nat.add 585 (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z))::a) | _=>(a.reverse,[])
def goS (tab:L LN):Nat->LN->L LN->L LN | 0,_,a=>a.reverse | _+1,[],a=>a.reverse | n+1,m::bs,a=>match rdK tab m bs [] with | (st,r)=>goS tab n r (st::a)
def decS (tab:L LN) (n:Nat) (ws:LN):L LN:=goS tab n (ad9 ws) []
end
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [258]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 434041037028460038
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (15,3,[0,1],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(15,3,[0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 15 2 4 16 17 255 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := decS s1_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1736164148113840152
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16]
def s2_QM : List Nat := [1,2,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xc0c0c0c0c0c0c0c,0x3030303030303030,0x8888888888888888,0xeeeeeeeeeeeeeeee,0x2a2a2a2a2a2a2a2a,0x3232323232323232,0x4c4c4c4c4c4c4c4c,0x5454545454545454,0xa8a8a8a8a8a8a8a8,0xb0b0b0b0b0b0b0b0,0xc8c8c8c8c8c8c8c8],[0xd0d0d0d0d0d0d0d0,0xf2f2f2f2f2f2f2f2,0xf4f4f4f4f4f4f4f4,0xecececececececec,0xeaeaeaeaeaeaeaea,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc]]
def s2_P : List (List Nat) := [[0,1,6,11,10,8,4,2,9,3,7,5,12,13,14]]
def s2_d_2 : List (List Nat) := decS s2_W 15 [0x1932009316530433,0x2873203932129321,0x3269130591320493,0x1399013890137901,730870441]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 15 = s2_d_2.length := by decide +kernel
def s2_d_3 : List (List Nat) := decS s2_W 12 [0x201c942015420134,0x20144201d9420164,0xf914201e9420174,0x20140a2014280142,26]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 15) (nx := s2_x_2) (decHints s2_P 18 [0x73b62b2051b14310,764290]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 12 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decS s2_W 1 [8211]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 12) (nx := s2_x_3) (decHints s2_P 12 [0x91350b04a6782]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (170,3,[1,2],false) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(170,3,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,32]
def s3_QM : List Nat := [1,2,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 31 2 5 32 33 1023 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := decS s3_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [480]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 3 4 16 273 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := decS s4_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (85,3,[1,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(85,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32]
def s5_QM : List Nat := [1,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := decS s5_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [480]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 7957419012188434030
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (240,3,[0,1],false) := mkSlice (w := 4) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(240,3,[0,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64]
def s6_QM : List Nat := [1,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := decS s6_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [480]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 9114861777597660798
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32,64]
def s7_QM : List Nat := [1,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 6 2 4 1365 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0x8a8a8a8a8a8a8a8a,0x8c8c8c8c8c8c8c8c,0xa2a2a2a2a2a2a2a2,0xb0b0b0b0b0b0b0b0,0xc4c4c4c4c4c4c4c4,0xd0d0d0d0d0d0d0d0,0xf2f2f2f2f2f2f2f2],[0xf4f4f4f4f4f4f4f4,0xcececececececece,0xdcdcdcdcdcdcdcdc,0xaeaeaeaeaeaeaeae,0xbabababababababa,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0x2222222222222222,0x3030303030303030,0x4444444444444444,0x5050505050505050]]
def s7_P : List (List Nat) := [[0,3,6,11,7,4,9,8,1,10,5,2,13,14,12]]
def s7_d_2 : List (List Nat) := decS s7_W 15 [0x5302193010930433,0x8723139230129361,0x3691235912304923,0x9309923089237912,28913690]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 15 = s7_d_2.length := by decide +kernel
def s7_d_3 : List (List Nat) := decS s7_W 12 [0x2e94012d94012c94,0xa40120a4012f9401,0x2401254012340121,0x1246012404124017,128]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 15) (nx := s7_x_2) (decHints s7_P 18 [0xb3ba982b7651b43,2163216]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 12 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := decS s7_W 1 [291]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 12) (nx := s7_x_3) (decHints s7_P 12 [0x1837a09450b62]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 9693583160302274182
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (170,3,[1,2],true) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (204,3,[0,2],true) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (15,3,[0,1],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(170,3,[1,2],true),(204,3,[0,2],true),(15,3,[0,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,128]
def s8_QM : List Nat := [1,8,32,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 15 3 4 16 273 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0x8888888888888888,0x808080808080808,0xa2a2a2a2a2a2a2a2,0xc4c4c4c4c4c4c4c4,0xf8f8f8f8f8f8f8f8]]
def s8_P : List (List Nat) := [[0,1,2,3,5,4,6,8,7,9]]
def s8_d_2 : List (List Nat) := decS s8_W 1 [21555]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 3 [16]) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 1 = s8_d_2.length := by decide +kernel
def s8_d_3 : List (List Nat) := decS s8_W 7 [0x4215341043421064,0x421804210742054,2337]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 12 [0x320032113010]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 7 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decS s8_W 3 [0x210542104421034]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 7) (nx := s8_x_3) (decHints s8_P 43 [0x521e020400711302,0x2e1252160e128003,0x6140010e023920e0]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 3 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := decS s8_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 12 [0x151203020104]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 10272304543006887566
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,7],[0,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,128]
def s9_QM : List Nat := [1,32,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := decS s9_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 10995706271387654296
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (240,3,[0,1],true) := mkSlice (w := 4) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(240,3,[0,1],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,128]
def s10_QM : List Nat := [1,2,4,32,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := decS s10_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [480]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 11140386617063807642
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (51,3,[0,2],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(51,3,[0,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,16,128]
def s11_QM : List Nat := [1,4,32,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 3 4 16 273 4095 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := decS s11_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [736]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12442509728149187756
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5],[0,1,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32]
def s12_QM : List Nat := [1,2,64]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 3 3 8 73 511 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s12_P : List (List Nat) := []
def s12_d_2 : List (List Nat) := decS s12_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 13599952493558414524
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (85,3,[1,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(85,3,[1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,128]
def s13_QM : List Nat := [1,2,64]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 7 5 3 8 4681 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := decS s13_W 1 [8451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [480]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12948046500200494
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,5],[0,4,6,7,8,9,10,11,13])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,32]
def s14_QM : List Nat := [1,16,64,128,256,512,1024,2048,8192]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 511 3 9 512 262657 134217727 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := decS s14_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 170013480133067356
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (13107,5,[0,3,2],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (2570,3,[1,3],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (255,3,[1,2,0],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(13107,5,[0,3,2],false),(2570,3,[1,3],false),(255,3,[1,2,0],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(1,1,2)]),(0,[(2,0,1)]),(0,[(2,1,2)]),(0,[(1,1,2),(0,0,3)]),(0,[(0,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,16,64,512]
def s15_QM : List Nat := [1,2,32,128,256,1024,2048,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 8 8 1023 5 10 1024 1100586419201 1125899906842623 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xaaa0aaa0aaa0aaa0,0xfff0fff0fff0fff0,0xfc00fc00fc00fc,0xfc00fc00fc00fc00,0x300030003000300,0x2aa02aa02aa02aa,0xaaa8aaa8aaa8aaa8,0xfffcfffcfffcfffc,0xaa00aa00aa00aa,0xf000f000f000f00,0xaa00aa00aa00aa00]]
def s15_P : List (List Nat) := [[0,1,2,8,9,3,11,12,14,10,4,13,5,6,7]]
def s15_d_2 : List (List Nat) := decS s15_W 2 [676537715]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_2 : 2 = s15_d_2.length := by decide +kernel
def s15_d_3 : List (List Nat) := decS s15_W 7 [0x2119462374130974,0x212946025402530,403508]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 2) (nx := s15_x_2) (decHints s15_P 7 [67321859]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 7 = s15_d_3.length := by decide +kernel
def s15_d_4 : List (List Nat) := decS s15_W 7 [0x4540213095021375,0x3502813560145501,0x6023439021]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 7) (nx := s15_x_3) (decHints s15_P 34 [0x70e0602b00353410,0x670e01b00b80190,70784]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 7 = s15_d_4.length := by decide +kernel
def s15_d_5 : List (List Nat) := decS s15_W 5 [0x9501435950143495,0x213460143501436]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 7) (nx := s15_x_4) (decHints s15_P 66 [0x6e0200a4e01aa102,0xb1020025e02121b1,0x52e0965e027e0123,0xe02020e051510080,0x430b70e08000e1d]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 5 = s15_d_5.length := by decide +kernel
def s15_d_6 : List (List Nat) := decS s15_W 1 [5172]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 5) (nx := s15_x_5) (decHints s15_P 17 [0x4e171103091e01e1,16480]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 265153473982366638
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (21845,4,[1,3,2],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(21845,4,[1,3,2],false),(3855,4,[0,1,3],false),(13107,3,[0,3,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(2,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,128,256,512]
def s16_QM : List Nat := [1,16,64,1024,2048,4096,8192,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 4 4 255 7 8 256 282578800148737 72057594037927935 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xf0c0f0c0f0c0f0c,0xbbaabbaabbaabbaa,0x3300330033003300,0xffccffccffccffcc,0xffaaffaaffaaffaa]]
def s16_P : List (List Nat) := [[0,1,5,4,2,3,6]]
def s16_d_3 : List (List Nat) := decS s16_W 2 [0x1205410344]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 2 = s16_d_3.length := by decide +kernel
def s16_d_4 : List (List Nat) := decS s16_W 3 [0x1204712035120365,8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (decHints s16_P 8 [4468994]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 3 = s16_d_4.length := by decide +kernel
def s16_d_5 : List (List Nat) := decS s16_W 1 [73780]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 3) (nx := s16_x_4) (decHints s16_P 13 [0xe135253e10e067e0,1]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 481329554681366190
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (52428,3,[3,2,0],true) := mkSlice (w := 2) s17_B s12_B s12_L (by decide +kernel)
def s17_Z : List SliceD := [(3855,4,[0,1,3],false),(65280,4,[0,1,2],false),(52428,3,[3,2,0],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(2,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,7,9],[0,4,6,8,11,13])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,128,512]
def s17_QM : List Nat := [1,16,64,256,2048,8192]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 63 6 6 64 1090785345 68719476735 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xbb00bb00bb00bb00,0xf8f8f8f8f8f8f8f8,0x4444444444444444,0x8888888888888888,0xaa00aa00aa00aa00]]
def s17_P : List (List Nat) := [[0,1,4,5,2,3,6]]
def s17_d_3 : List (List Nat) := decS s17_W 2 [0x3510421404]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_3 : 2 = s17_d_3.length := by decide +kernel
def s17_d_4 : List (List Nat) := decS s17_W 3 [0x1084321075321065,2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 8 [0x44110321]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 3 = s17_d_4.length := by decide +kernel
def s17_d_5 : List (List Nat) := decS s17_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 3) (nx := s17_x_4) (decHints s17_P 16 [0x13e01e1611e02553,122910]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 786453085251308266
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,6,9],[0,2,4,8,12,13,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,64,512]
def s18_QM : List Nat := [1,4,16,256,4096,8192,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 127 5 7 128 270549121 34359738367 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := decS s18_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 792082670686178046
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,4,9,11],[0,8,10,12,13,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,16,512,2048]
def s19_QM : List Nat := [1,256,1024,4096,8192,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 63 5 6 64 17043521 1073741823 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := decS s19_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 1079191527864536826
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5,9,10],[0,2,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,16,32,512,1024]
def s20_QM : List Nat := [1,4,256,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 5 6 64 17043521 1073741823 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := decS s20_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1504]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 2301937484318253042
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (43690,4,[2,3,1],true) := mkSlice (w := 1) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (17476,3,[2,3],false) := mkSlice (w := 2) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (34952,3,[2,3],false) := mkSlice (w := 3) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(13107,5,[0,2,3],false),(43690,4,[2,3,1],true),(17476,3,[2,3],false),(34952,3,[2,3],false)]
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
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(0,1,2),(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(3,[]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2),(2,0,3)]),(0,[(2,1,2),(1,0,3)]),(0,[(3,1,2),(2,0,3)]),(0,[(3,1,2),(1,0,3)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,4,5,6,7,8,9,10,11,12],[0,2,3,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,16,32,64,128,256,512,1024,2048,4096]
def s21_QM : List Nat := [1,4,8,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 13 13 63 10 6 64 18300341342965825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xf000f000f000f0,0xf000f000f000f00,0xf000f000f000f000,0xfff0fff0fff0fff0,0xff00ff00ff00ff0,0xaa0aaa0aaa0aaa0a,0xccfcccfcccfcccfc,0xaafaaafaaafaaafa,0xa0aaa0aaa0aaa0aa,0xcfcccfcccfcccfcc,0xafaaafaaafaaafaa]]
def s21_P : List (List Nat) := [[0,1,2,3,16,14,4,5,15,6,13,7,17,8,22,21],[25,26,27,9,10,11,12,19,18,24,20,23]]
def s21_d_3 : List (List Nat) := decS s21_W 4 [0x4301842018460184,28696]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_3 : 4 = s21_d_3.length := by decide +kernel
def s21_d_4 : List (List Nat) := decS s21_W 15 [0x945301545201545,0x5720145360145320,0x9553202945321914,0x7301552601553203,0x1532059553249155,0x760147360157260]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 4) (nx := s21_x_3) (decHints s21_P 34 [0xb9010913318b0285,0xbb901091331ab029,4862853]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_4 : 15 = s21_d_4.length := by decide +kernel
def s21_d_5 : List (List Nat) := decS s21_W 4 [0x6015320155320145,0x73201532]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 15) (nx := s21_x_4) (decHints s21_P 86 [0x60e0db10080e2cb0,0x5a1b4662b1b0b411,0xe00c100fb0e2eb0,0xb4b770b4b2b3b117,0x4010120200b0b5a3,0xb2b4b47b6b5b74b6,0xb7b6b5b010120202,0x1b63b73b1]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 4 = s21_d_5.length := by decide +kernel
def s21_d_6 : List (List Nat) := decS s21_W 1 [204820]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 4) (nx := s21_x_5) (decHints s21_P 16 [0x485e1202020203e1,90]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 3164389972940303338
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(21845,5,[1,2,3],false),(65280,4,[1,2,0],true),(52428,3,[0,2,3],false),(61680,3,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(0,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,1,2)]),(0,[(0,0,1),(1,0,1)]),(0,[(2,0,1)]),(0,[(3,1,2)]),(0,[(3,0,1)]),(0,[(3,0,2)]),(0,[(3,0,1),(2,2,3)]),(0,[(2,0,1),(2,2,3)]),(0,[(1,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,5,6,7,8,9,11,13],[0,2,4,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,32,64,128,256,512,2048,8192]
def s22_QM : List Nat := [1,4,16,1024,4096,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 15 15 127 9 7 128 72624976668147841 9223372036854775807 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xc0c0c0c0c0c0c0c0,0xeaeaeaeaeaeaeaea,0xcc00cc00cc00cc00,0xf000f000f000f000,0xf000f000f000f00,0x3300330033003300,0xfcfcfcfcfcfcfcfc,0xfc00fc00fc00fc00,0xc0c0c0c0c0c0c0c,0x3030303030303030,0xcf00cf00cf00cf00,0xf300f300f300f300],[0xc300c300c300c300,0x3c3c3c3c3c3c3c3c,0xeaaaeaaaeaaaeaaa,0xccc0ccc0ccc0ccc,0x30f030f030f030f0,0x3f003f003f003f00,0xc000c000c000c000,0xc0ccc0ccc0ccc0cc,0xc0f0c0f0c0f0c0f0]]
def s22_P : List (List Nat) := [[0,1,2,3,15,4,16,17,18,22,24,21,5,6,19,20],[23,7,8,9,10,11,27,25,26,12,13,33,32,28,31,30],[29,35,36,14,34]]
def s22_d_2 : List (List Nat) := decS s22_W 3 [0x79413750935683]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_2 : 3 = s22_d_2.length := by decide +kernel
def s22_d_3 : List (List Nat) := decS s22_W 10 [0x7410940528464184,0x9414041894035094,0x9240356401954402,122830905]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 3) (nx := s22_x_2) (decHints s22_P 7 [105342532]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_3 : 10 = s22_d_3.length := by decide +kernel
def s22_d_4 : List (List Nat) := decS s22_W 22 [0x850321a950721395,0x3614953261850241,0x503410950321b950,0x9150321c95372109,0x72415036415032d,0x915032e915019414,0x359215359214032f,0x1506932156932140,0x352403524502932]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 10) (nx := s22_x_3) (decHints s22_P 47 [0x5b72780014046221,0x6b06b0b701a42193,0x22fb200eb004b03b,0x6a890b34b]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_4 : 22 = s22_d_4.length := by decide +kernel
def s22_d_5 : List (List Nat) := decS s22_W 8 [0x4950321850321395,0x3241503210950321,0x2150372150326150,403]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 22) (nx := s22_x_4) (decHints s22_P 170 [0xc20e1220052327b3,0x28b32420027b21c0,0x8278b212112c0023,0x50e0309b30e121,0xb20e09b04c3c00e1,0x105c0201130ab303,0x6c53190e1000bab0,0xb11a00222e53537c,0xb37db0bcb02bb205,0x4b22a111b10e1b31,0x32b38100e13bcb10,0x914db060a2b10e2b,0xbb208c30321e1211,0x119c021e0]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 8 = s22_d_5.length := by decide +kernel
def s22_d_6 : List (List Nat) := decS s22_W 1 [12820]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 8) (nx := s22_x_5) (decHints s22_P 14 [0x10b8114b7493b9e3,97]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 3385632680530685692
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s23_B s7_B s7_L (by decide +kernel)
def s23_Z : List SliceD := [(43690,5,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,9,10,13],[0,1,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,512,1024,8192]
def s23_QM : List Nat := [1,2,256,4096,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 8 6 64 4467856773185 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s23_P : List (List Nat) := [[0]]
def s23_d_5 : List (List Nat) := decS s23_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [45024]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 7776146361185627114
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (65280,6,[1,2,0],true) := mkSlice (w := 8) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (21760,3,[1,2],true) := mkSlice (w := 8) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (52224,3,[0,2],false) := mkSlice (w := 10) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (61440,3,[0,1],false) := mkSlice (w := 12) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(65280,6,[1,2,0],true),(21760,3,[1,2],true),(52224,3,[0,2],false),(61440,3,[0,1],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(0,[(0,0,1),(3,2,3)]),(0,[(2,0,2)]),(0,[(2,1,2)]),(0,[(0,0,1),(2,1,2)]),(0,[(0,0,1),(2,0,2)]),(0,[(0,0,1),(1,2,3)]),(0,[(0,0,1)]),(0,[(2,1,2),(2,0,3)]),(0,[(2,0,2),(2,1,3)]),(0,[(2,0,2),(0,1,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,8,9,11,13,14],[0,2,4,10,12,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,32,64,128,256,512,2048,8192,16384]
def s24_QM : List Nat := [1,4,16,1024,4096,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 14 14 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xc0c0c0c0c0c0c0c0,0x4444444444444444,0x5050505050505050,0xbb00bb00bb00bb00,0xaf00af00af00af00,0xeaeaeaeaeaeaeaea,0x4040404040404040,0x8c8c8c8c8c8c8c8c,0xb0b0b0b0b0b0b0b0,0x2a2a2a2a2a2a2a2a,0xc0c0c0c0c0c0c0c,0x3030303030303030],[0xeeeeeeeeeeeeeeee,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xbf00bf00bf00bf00,0xab00ab00ab00ab00,0x5454545454545454,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0x4c4c4c4c4c4c4c4c,0xcf00cf00cf00cf00,0x7070707070707070,0xf300f300f300f300,0xdcdcdcdcdcdcdcdc,0xf4f4f4f4f4f4f4f4,0x8f008f008f008f00,0xb300b300b300b300],[0x8080808080808080,0xe0e0e0e0e0e0e0e0,0xc8c8c8c8c8c8c8c8,0x404040404040404,0x1010101010101010,0xaeaeaeaeaeaeaeae,0xbabababababababa,0xb000b000b000b00,0x2300230023002300,0x3c3c3c3c3c3c3c3c,0xc300c300c300c300,0x8c008c008c008c00,0xb000b000b000b000,0xd500d500d500d500,0xc4c4c4c4c4c4c4c4,0xd0d0d0d0d0d0d0d0],[0x8300830083008300,0xeb00eb00eb00eb00,0x1414141414141414,0x8b008b008b008b00,0xa300a300a300a300,0x6a6a6a6a6a6a6a6a,0x7c7c7c7c7c7c7c7c,0x9c9c9c9c9c9c9c9c,0xe0c0e0c0e0c0e0c0,0xb4b4b4b4b4b4b4b4,0xc8c0c8c0c8c0c8c0,0xbcbcbcbcbcbcbcbc,0xbebebebebebebebe,0xc500c500c500c500,0xd100d100d100d100,0xd4d4d4d4d4d4d4d4],[0x2e2e2e2e2e2e2e2e,0x3a3a3a3a3a3a3a3a,0x40cc40cc40cc40cc,0x40f040f040f040f0,0x7474747474747474,0xfb00fb00fb00fb00,0x5c5c5c5c5c5c5c5c,0xef00ef00ef00ef00,0xefccefccefccefcc,0xfbf0fbf0fbf0fbf0,0xdd00dd00dd00dd00,0xf500f500f500f500,0xf2f2f2f2f2f2f2f2,0xcececececececece,0xa0a0a0a0a0a0a0a,0x2222222222222222]]
def s24_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,37,11,12,17,16],[14,15,63,65,27,39,44,21,20,26,22,25,50,45,48,52],[31,19,18,24,62,55,28,46,42,61,40,30,38,34,32,60],[57,23,56,66,53,49,36,41,33,59,58,54,64,47,29,35],[43,51,69,78,75,80,92,106,67,68,73,84,118,77,88,87],[74,96,95,70,105,111,109,110,107,112,91,101,100,72,99,79],[93,102,82,86,85,89,97,117,119,120,13,76,116,71,114,115],[108,81,98,83,94,90,103,104,113]]
def s24_d_2 : List (List Nat) := decS s24_W 4 [0x8b403407b34b9493,609171]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [1]) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_2 : 4 = s24_d_2.length := by decide +kernel
def s24_d_3_0 : List (List Nat) := decS s24_W 32 [0x9b4105a594470ea4,0x34c9494480fa4340,0x9494247494148494,0xb400b426a069421a,0xf944805420ab541,0x944706410bb6420a,0x1cb43094c944b90c,0x4340db42a101a432,0x2944802b4399097a,0x1405a43209294480,0xa48044b903320eb4,0x804fb18047948043,0x473b048a1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3_0 : LevelN true s24_T 3 s24_d_3_0 := levelStep_fast (nl := 4) (nx := s24_x_2) (decHints s24_P 13 [0xb116b3b115b124b1,1459]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_d_3_1 : List (List Nat) := decS s24_W 21 [0xc04246a04473904,0x48947044a470431,0x342c0429a70421c7,0x403994a904343c04,0x425c40414c4041b,0x91484994b40436c4,0x7430913942091840,0x91a942091742094,2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3_1 : LevelN true s24_T 3 s24_d_3_1 := levelStep_fast (nl := 4) (nx := s24_x_2) (decHints s24_P 0 []) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_d_3 : List (List Nat) := (s24_d_3_0 ++ s24_d_3_1)
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := (LevelN_append s24_l_3_0 s24_l_3_1)
def s24_x_3 := toC16 s24_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_3 : 53 = s24_d_3.length := by decide +kernel
def s24_d_4_0 : List (List Nat) := decS s24_W 32 [0x52170aa531390aa5,0x59518065952170ea,0x905951805943101a,0x29ba52170595313,0x2180fa52180ba532,0x5324549532119495,0xc539940495314649,0x9695270569532407,0x69532029695320f,0x31408c5270694218,0x95320291953400b4,0x1953139019521801,0x19521a901952170,0x19534a101953994,0x32091195323a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_0 : LevelN true s24_T 4 s24_d_4_0 := levelStep_fast (nl := 53) (nx := s24_x_3) (decHints s24_P 73 [0xd9b5b01f2f14c43c,0x2bb4ab80470e26b3,0xed16cdbcb5c3b020,0x4fbeb8cfd17c4d1,0x1e14b00f5d180e17,0x8b37b19c0b37d16d,0x30bab3cac19d38d2,36219]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_1 : List (List Nat) := decS s24_W 32 [0x552170ac521809c5,0x2955320bc553406,0x5343905521805532,0x405521a905524705,0x29a055389405534a,0x4cc210552a210553,0x9455321ca5520a05,0x6a0f953209155320,0x310dc653240f9521,0x651480653402965,0x1a90652170653139,0x5379406533a40652,0x6538a106520a106,0x2a10642ec1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_1 : LevelN true s24_T 4 s24_d_4_1 := levelStep_fast (nl := 53) (nx := s24_x_3) (decHints s24_P 74 [0x20c1138c10c0bc01,0x1c10ad203ccad0cc,0x3118c0e103004c23,0xb220f1338b7b310f,0x3bc123bdcd0bd19,0x203bb3100dc10cd1,2267918]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_2 : List (List Nat) := decS s24_W 32 [0x653091465321da65,0xc9421b90c9532091,0x401a52105a1a5340,0x917a5399407a531,0x1cad952a210d9532,0x1802b532091d9532,0x5324029521802952,0xe952105a43279029,0xe95321dae9520a10,0x1480421b90432091,0x80523a1805214805,0x73b052fc18052791,0x3143905217390521,0x5216a0438913905,8519]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_2 : LevelN true s24_T 4 s24_d_4_2 := levelStep_fast (nl := 53) (nx := s24_x_3) (decHints s24_P 82 [0xed1130f39c30bec3,0x117c0dfc130f114b,0x3d22d5c2ddd1d133,0x6b1d000b13bd240f,0xc6cec11fc20e1eb1,0xd2209c223b40f0cd,0xc12c050f2bbdc20c,0x108bfb20f00137bc,1]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_3 : List (List Nat) := decS s24_W 11 [0x17054a2170524704,0x4a90500d21705892,0x524b140521a90421,0x5389794053990940,0x3898a10532799a0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_3 : LevelN true s24_T 4 s24_d_4_3 := levelStep_fast (nl := 53) (nx := s24_x_3) (decHints s24_P 26 [0xd115b2cbc1cdb10f,0xcb8d060f14c1c10a,0x104b10d2d4dac]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4 : List (List Nat) := (((s24_d_4_0 ++ s24_d_4_1) ++ s24_d_4_2) ++ s24_d_4_3)
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := (LevelN_append (LevelN_append (LevelN_append s24_l_4_0 s24_l_4_1) s24_l_4_2) s24_l_4_3)
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_4 : 107 = s24_d_4.length := by decide +kernel
def s24_d_5_0 : List (List Nat) := decS s24_W 32 [0x3210559632105aa6,0x3210d95963106595,0x3214049632106ba6,0x6321066963205695,0x321051963210e969,0x3214019632106196,0x5632106563210195,0x4056217055321390,0x4a21056324055321,0x3210f95389210563,0x6621806532102966,0xa106631406532140,0x10c9532791066323,0x21407a632101a532,0x321029532140d963]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_0 : LevelN true s24_T 5 s24_d_5_0 := levelStep_fast (nl := 107) (nx := s24_x_4) (decHints s24_P 431 [0x26b25b2ed05dec4,0x2cb1db2fd080ec40,0x112221f1e272008d,0x31f021b06c23b22,0x90f80f417c241f0,0xf1122196d1fb103f,0xad1bc9beb0c013,0x10d1122114d1e181,0x151f07080f40012d,0xf0061f012b0dd13d,0xf00f01c7b225c171,0xf070fa0f1fc4ab50,0xc0fb0f01d40bbb23,0xb0b92cdc0c2c33f1,0x43f4cd0e3442bab1,0xc181f070f21212e4,0x1f2b5bab23c60f01,0x1ffc00300114c109,0xd9d50101091f6ba,0x107bb1f1c0f20204,0x884c0e2ac020202e,0x3c7deb09c0c1f89d,0xca1f22b250f1e811,0xde1f01214d1f210a,0xe3002b1143e015d7,0x5c8b1e053f010f0,0xd0f20f1f1bfb0b10,0xf1f6d02f1d30022,0x1043be0f602020e,0x2e20a0f12f1b0f1,0xf77d0f0e122f0101,0xf0f9b042f032f7e0,0x2f11b1bb1e7223c,0x2f0211452f12022f,0x20011011290ff0f6,0x1173f163f0e31102,0x141e01172f20e122,0x93f083f0e31e01b1,0x1f8b4007c01f1e0,0x1f28402092f082f,0x11040b022010a2f,0x3db0f1c52f1b331b,6939]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_1 : List (List Nat) := decS s24_W 24 [0x4321ca0532140e96,0x1da0532139052180,0x5320914062170432,0x4043279405389140,0x325b043215b05399,0x10520a1043219a05,0x10d10436b104326b,0x63209105328a1052,0x42a210438927910,0xd04330d10420d21,804]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_1 : LevelN true s24_T 5 s24_d_5_1 := levelStep_fast (nl := 107) (nx := s24_x_4) (decHints s24_P 315 [0xf0e20b2f78b14010,0x201104001b22ec31,0xf062f020602e233,0xcc8cb3fa3f60206,0xdd6c2232f12f620,0x4ab011070fd1f101,0x12b2bdbc0f2b332b,0x2b011080f61f1e,0x501010502e13314,0x3fc3f510081f0e1f,0x1cb1c1fb1f20f4bd,0xf21042f9c2c82f2d,0xf0e277d11f0012c2,0x8001e2121210e240,0xe125e130ff0f11f1,0x2f2e1dcbcc2f92f2,0x12219e08e1bd2e17,0x1e200fe01e20330,0x1001225dd2f4096e,0x1f1e14d2e14e2332,0x5e17e0be151f227,0x8fe01e101fe0330e,0x90fe2f4092e01e10,0xba2f0e1334e10101,0x20299a0fb2f2c47,0x1f000e9339100199,0x41f12192e2f1d2f1,0x1213e221f2e2fd11,0x1e2be0112212122,0x1e102fe01e102fe,94]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5 : List (List Nat) := (s24_d_5_0 ++ s24_d_5_1)
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := (LevelN_append s24_l_5_0 s24_l_5_1)
def s24_x_5 := toC16 s24_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_5 : 56 = s24_d_5.length := by decide +kernel
def s24_d_6 : List (List Nat) := decS s24_W 12 [0x53210595321050d5,0x553210695321060d,0x210d953210653210,0x53214053210e953,0x2105389210532791,921]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 56) (nx := s24_x_5) (decHints s24_P 447 [0x5d7d1e070f14e0,0xe0d0f0e030331e02,0xf2025e01e21e027,0x321220e1a2200e22,0xe26b113b8d0e2313,0x1e121e10e21124b2,0xf21e012e0221122,0x30331e0ec4d1e0e,0xe01e15e013e09c0e,0xe1a2e100e11c1015,0xbdb2e1ed0e131331,0xd0e0ae127e1cb22f,0x55adbc25b23deb6,0x10060f530f530335,0xc0d1e09b0dd01001,0x5510051db16b15,0xf17c1abeb8c0e25,0xd6303360660e02c4,0x22009b0fc03c6b,0x6cb4b221d0b1e02,0x20e052e062006260,0x11e03030e0dc0e0,0xd0e01be013b1bb9e,0xe025e03030e06002,0x4c050f5e0fb22cc5,0xf1bbeb0c06c10f,0xa1d0b29d2cc5c0d1,0xa3131aa0e10e2a11,0xa0e1a0e122ac211a,0x150e100100a211a2,0x3e100f14e0fc08b0,0x301e120e17b0e100,0xdd08b01000e130,0xe29d21e0260e2002,0xe0200210e212fd2,0x1e12230301e20022,0x23e1cd100e1011e2,0x113135e129e1ac]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_6 : 12 = s24_d_6.length := by decide +kernel
def s24_d_7 : List (List Nat) := decS s24_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 12) (nx := s24_x_6) (decHints s24_P 16 [0x6c5b8ccb7c4b6ddb,0x5e33b6b0cfb1e3]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 11070579757671422370
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3855,6,[0,3,1],false) := mkSlice (w := 0) s25_B s8_B s8_L (by decide +kernel)
def s25_Z : List SliceD := [(3855,6,[0,3,1],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,7,8,11,12],[0,3,4,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,128,256,2048,4096]
def s25_QM : List Nat := [1,8,16,64,512,1024,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 255 5 8 256 4311810305 1099511627775 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := decS s25_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [53216]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 11076772301649779128
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3840,3,[0,1],true) := mkSlice (w := 8) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (61440,3,[0,1],true) := mkSlice (w := 12) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (13107,3,[2,3,0],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
def s26_Z : List SliceD := [(3840,3,[0,1],true),(61440,3,[0,1],true),(13107,3,[2,3,0],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,5,7,8,11],[0,1,2,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,16,32,128,256,2048]
def s26_QM : List Nat := [1,2,4,64,512,1024,8192,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 3 3 255 6 8 256 1103823438081 281474976710655 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0x2222222222222222,0x3300330033003300,0xeeeeeeeeeeeeeeee]]
def s26_P : List (List Nat) := [[0,1,2,5,3,4]]
def s26_d_4 : List (List Nat) := decS s26_W 3 [0x2610521054321045,3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 6 [65792]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_n_4 : 3 = s26_d_4.length := by decide +kernel
def s26_d_5 : List (List Nat) := decS s26_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 3) (nx := s26_x_4) (decHints s26_P 12 [0x3e055e017e02432]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 11158401290455390938
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (51,3,[0,2],false) := mkSlice (w := 0) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(61680,4,[3,0,1],true),(65280,4,[0,1,2],false),(51,3,[0,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,6,7,9,12,15],[0,2,5,8,10,13,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,64,128,512,4096,32768]
def s27_QM : List Nat := [1,4,32,256,1024,8192,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 127 6 7 128 34630287489 4398046511103 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P : List (List Nat) := [[0,1,2]]
def s27_d_5 : List (List Nat) := decS s27_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 17 [0x23e010e2111e01e1,65019425]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 12609708415564820222
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,4,10,13],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,16,1024,8192]
def s28_QM : List Nat := [1,256,4096,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 15 5 4 16 69905 1048575 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := decS s28_W 1 [205060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 13158654516576186
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1431655765,7,[1,3,2,4],false) := mkSlice (w := 0) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (16711935,7,[0,1,4,2],false) := mkSlice (w := 0) s29_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (3435973836,6,[0,3,2,4],false) := mkSlice (w := 2) s29_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (15728880,4,[1,4,0],true) := mkSlice (w := 4) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s29_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (67372036,3,[3,4],false) := mkSlice (w := 2) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (21845,3,[3,2,1],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
def s29_Z : List SliceD := [(1431655765,7,[1,3,2,4],false),(16711935,7,[0,1,4,2],false),(3435973836,6,[0,3,2,4],false),(252645135,5,[0,1,3,4],false),(84215045,4,[1,3,4],false),(202116108,4,[0,3,4],false),(15728880,4,[1,4,0],true),(858993459,4,[0,2,3,4],false),(4294901760,4,[0,1,2,3],false),(67372036,3,[3,4],false),(21845,3,[3,2,1],false),(50529027,3,[0,3,4],false)]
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
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(5,[]),(6,[]),(4,[]),(2,[]),(7,[]),(9,[]),(1,[]),(0,[]),(10,[]),(8,[]),(1,[(2,1,2)]),(4,[(0,0,2)]),(1,[(0,1,2),(1,0,4)]),(1,[(0,1,2)]),(0,[(2,0,3)]),(0,[(0,0,3)]),(1,[(0,1,3)]),(1,[(3,2,3)]),(11,[]),(1,[(0,1,3),(1,2,4)]),(1,[(0,1,2),(0,1,3)]),(0,[(1,2,3),(0,0,4)]),(0,[(3,2,3)]),(1,[(0,2,3)]),(0,[(1,2,3)]),(3,[(3,1,3)]),(1,[(0,1,3),(0,1,2),(1,0,5)]),(5,[(1,0,2)]),(1,[(0,1,2),(2,1,2)]),(1,[(0,1,3),(2,2,4)]),(2,[(1,0,3)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4,7,8,9,10,12,15,17,18,19,21],[0,2,6,14,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,16,128,256,512,1024,4096,32768,131072,262144,524288,2097152]
def s29_QM : List Nat := [1,4,64,16384,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 32 32 65535 13 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,268435455]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xffff0000ffff0000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xfffff0f0fffff0f0,0xc0c0c0c0c0c0c0c0,0xeeeeaaaaeeeeaaaa,0xffc0ffc0ffc0ffc0,0xcccc0000cccc0000,0xcccc0000cccc,0xf0f00000f0f0000,0xfefefafafefefafa,0xf0f00000f0f0,0xccccc0c0ccccc0c0,0xf0f00000f0f00000],[0xffeaaaaaffeaaaaa,0xffc00000ffc0,0x3f0000003f0000,0xf0ff0f00f0ff0f0,0xffc00000ffc00000,0xffffffc0ffffffc0,0x3f3f00003f3f0000,0xc0c0ccccc0c0cccc,0xffffc0c0ffffc0c0,0xff00fff0ff00fff0,0xc0c0c0c0c0c0c0c]]
def s29_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,33,11,12,13,14],[34,32,15,16,39,35,17,38,18,36,37,19,41,20,21,22],[40,23,24,42,25,26,27,28,29,30,31,44,45,43,46,47]]
def s29_d_4 : List (List Nat) := decS s29_W 3 [0x3155027650239765,1944]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_4 : 3 = s29_d_4.length := by decide +kernel
def s29_d_5 : List (List Nat) := decS s29_W 10 [0x831499608314896,0x6502096460214a95,0x5c908314608b9314,0x9371602376550814,0x5023716023]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 3) (nx := s29_x_4) (decHints s29_P 34 [0x312025235bac0b02,0xc2b6b552b500121e,0xc50b2b56b2b0b2bb,12]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_5 : 10 = s29_d_5.length := by decide +kernel
def s29_d_6 : List (List Nat) := decS s29_W 16 [0x941960231429197,0x4d96021429496023,0x1646023096460231,0x109470231e946502,0x5945023159465023,0x2314650269146023,0x8314500a3145f90,0x2371502371096]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 10) (nx := s29_x_5) (decHints s29_P 349 [0x115dc551e1711591,0x300221121e035b20,0x79ec72e0901e11e,0x12b0090113300e30,0x4e125112b559b52b,0xb13c1153c0e1511a,0x90e0cb20101e31a,0x6300221e121ab212,0x7227011012125153,0x31c121520e10110,0x125115536315ab12,0x122e100172270110,0x221564c512151512,0x1e212214caa61e21,0x2e2121221220e1a5,0x5b202002121033,0x2a0e1a12c1383833,0x3002c7a74e02c1e1,0x5e1011e05e31e01e,0xe03003e3dba225e0,0xcb3e05e11e05e30,0x5860e50b6bfbeb0e,0xc559653b53b5650c,0xc6569b56560e5950,0xb9695c665656565f,0xc63b63b0e6993b93,0x93b3b9961]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_6 : 16 = s29_d_6.length := by decide +kernel
def s29_d_7 : List (List Nat) := decS s29_W 8 [0x231449602314196,0x2314296023141a6,0x6023109460231646,0x50231460236914]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 16) (nx := s29_x_6) (decHints s29_P 481 [0x140b4867b57b7b85,0xb51b1b75012520c0,0xb67b616614e471b1,0x40b441b5e47baa67,0xa1b6b1a11b11b12e,0x40e080e030801ba,0x1e00ddb0071e0104,0xe05e31e01e320077,0x25b6e0db005e1011,0xe4048320e183db2a,0x120e1217120e1711,0x6323231032301e41,0x210110210ae40463,0x283226c2831e2110,0x72e271e2cb241412,0x236c0323063130e0,0x1912120110939323,0x25b002200202016b,0x32e4008030801e,0x701e4045e30e03,0xe02d0e0771e01dbb,0xeb44bb3e401e4ab0,0x20e0fb2e0bb001e4,0x864d3d8b985bb2bb,0x616618b2e48b588b,0xc0140b496968b68b,0xb4b54b4b75012520,0xb1440b9e4eb1e474,0x394b4b9919b14b14,0x30e031e08030801e,0x5e11e0401040e05e,0xe020070e07c071e0,0x6313927c21e08c3,0x22839c3a32323033,0x12120211fb09c283,0x122411c25c21a19b,0x2008c00220220424,0xe02270e277e]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_x_7 := toC16 s29_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_7 : 8 = s29_d_7.length := by decide +kernel
def s29_d_8 : List (List Nat) := decS s29_W 1 [143685]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 8) (nx := s29_x_7) (decHints s29_P 20 [0xb4fb1e745b4ebde8,0x1e7ab0b9bcb1e746]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T : Nat := 552534778116243316
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (252645135,8,[3,0,4,1],false) := mkSlice (w := 0) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (2863311530,7,[2,1,3,4],false) := mkSlice (w := 1) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (3435973836,7,[4,3,2,0],true) := mkSlice (w := 2) s30_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (16711935,6,[0,4,2,1],false) := mkSlice (w := 0) s30_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (572662306,5,[2,3,4],false) := mkSlice (w := 1) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (168430090,4,[3,4,1],false) := mkSlice (w := 1) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (3233857728,4,[4,3,0],true) := mkSlice (w := 6) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (252641280,4,[0,3,1],false) := mkSlice (w := 16) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (1431655765,4,[3,1,2,4],false) := mkSlice (w := 0) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (65535,4,[3,2,1,0],false) := mkSlice (w := 0) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (2155905152,3,[3,4],false) := mkSlice (w := 7) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (12583104,3,[0,4],true) := mkSlice (w := 6) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (202113024,3,[0,3],false) := mkSlice (w := 18) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (286331153,3,[3,2,4],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_14 : SliceProp true s30_R s30_T (255,3,[2,1,0],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
def s30_Z : List SliceD := [(252645135,8,[3,0,4,1],false),(2863311530,7,[2,1,3,4],false),(3435973836,7,[4,3,2,0],true),(16711935,6,[0,4,2,1],false),(572662306,5,[2,3,4],false),(168430090,4,[3,4,1],false),(3233857728,4,[4,3,0],true),(252641280,4,[0,3,1],false),(1431655765,4,[3,1,2,4],false),(65535,4,[3,2,1,0],false),(2155905152,3,[3,4],false),(12583104,3,[0,4],true),(202113024,3,[0,3],false),(286331153,3,[3,2,4],false),(255,3,[2,1,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_14
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(7,[]),(3,[]),(11,[]),(9,[]),(8,[]),(1,[]),(6,[]),(2,[]),(12,[]),(10,[]),(14,[]),(1,[(3,2,3)]),(0,[]),(13,[]),(4,[(3,1,2)]),(1,[(1,2,3)]),(1,[(0,2,3)]),(5,[]),(2,[(2,0,1)]),(0,[(3,0,2)]),(0,[(3,0,2),(2,3,4)]),(1,[(2,2,3)]),(4,[(3,1,2),(1,0,3)]),(3,[(2,0,1)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(0,[(0,1,2)]),(0,[(3,0,1)]),(0,[(3,0,1),(0,2,4)]),(0,[(3,0,2),(2,1,4)]),(2,[(0,0,3)]),(0,[(3,0,1),(2,2,4)]),(1,[(3,2,3),(1,1,4)]),(0,[(3,0,1),(0,1,2)]),(1,[(3,2,3),(1,0,4)]),(2,[(3,1,3)]),(2,[(0,0,3),(1,1,4)]),(0,[(0,1,2),(1,0,4)]),(1,[(0,2,3),(1,2,3)]),(2,[(3,1,3),(2,0,4)]),(2,[(2,0,1),(0,3,4)]),(3,[(3,1,3)]),(0,[(0,0,2)]),(0,[(0,1,3)]),(0,[(1,0,2)]),(2,[(2,0,1),(2,3,4)]),(0,[(3,0,1),(0,2,4),(2,3,5)]),(0,[(3,0,1),(1,2,4)]),(4,[(2,1,2)]),(1,[(1,2,3),(3,2,3)]),(0,[(3,0,1),(0,1,3)]),(3,[(1,0,1)]),(0,[(3,0,3)]),(0,[(2,1,2)]),(0,[(0,0,1)]),(1,[(0,2,3),(3,2,3)]),(4,[(0,0,2)]),(0,[(3,0,1),(3,2,4)]),(0,[(0,0,2),(2,1,4)]),(0,[(2,1,2),(1,0,4)]),(0,[(3,2,3)]),(0,[(0,0,3)]),(0,[(0,2,3)]),(4,[(3,1,2),(2,0,3)]),(0,[(3,0,1),(2,2,4),(3,2,4)]),(2,[(2,0,1),(3,1,3)]),(0,[(3,0,1),(3,0,2),(2,1,5)]),(0,[(3,0,1),(0,1,2),(1,2,4)]),(1,[(0,2,3),(1,2,3),(3,4,5)]),(0,[(3,0,1),(3,0,2)]),(2,[(0,0,3),(3,1,3)]),(0,[(3,0,2),(1,3,4)]),(0,[(0,0,1),(2,2,4)]),(0,[(1,0,2),(0,1,4)]),(2,[(1,2,3)]),(6,[(3,1,2)]),(0,[(2,1,2),(3,0,2),(2,3,5)]),(0,[(0,1,3),(3,0,1),(0,2,5)]),(1,[(1,2,3),(2,2,3)]),(0,[(3,0,2),(3,1,4)]),(0,[(3,0,1),(3,0,2),(2,3,5)]),(0,[(3,0,1),(3,0,2),(1,3,5)]),(0,[(3,0,1),(0,1,2),(2,2,4)]),(0,[(3,0,1),(0,1,2),(1,0,5)]),(0,[(3,0,1),(1,0,2),(0,1,5)]),(0,[(3,0,2),(0,1,3),(1,4,5)]),(0,[(3,0,2),(2,1,4),(2,3,4)]),(0,[(3,0,2),(2,1,4),(1,3,4)]),(0,[(3,0,2),(2,3,4),(1,0,5)]),(0,[(3,0,2),(0,1,4),(2,3,5)]),(0,[(0,1,3),(1,0,4)]),(0,[(0,0,1),(2,2,4),(2,3,5)]),(0,[(1,0,2),(3,0,1),(2,2,5)]),(1,[(2,2,3),(3,2,3)]),(0,[(3,0,2),(0,1,4)]),(0,[(0,1,2),(3,0,4)]),(0,[(3,0,1),(1,0,2)]),(0,[(3,0,2),(0,3,4)]),(0,[(3,0,2),(3,0,3)]),(0,[(3,0,2),(0,1,3)]),(0,[(3,0,2),(0,1,2)]),(0,[(0,1,2),(2,0,4)]),(0,[(0,0,1),(0,2,4)]),(0,[(2,0,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,4,5,6,8,9,11,12,13,14,15,17,19,21,23,24,25,26],[0,1,3,7,16,18,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,16,32,64,256,512,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,16777216,33554432,67108864]
def s30_QM : List Nat := [1,2,8,128,65536,262144,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 105 105 8191 18 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,2199291723780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xffff0000ffff0000,0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff000000ff0000,0xf0fff0f0f0fff0f0,0xaa00aa00aa00aa,0xaaaa0000aaaa0000,0x8888888888888888,0xffffff00ffffff00,0xcc00cccccc00cccc,0xaa00aaaaaa00aaaa,0xaa000000aa0000,0xffff00aaffff00aa,0xff550000ff550000],[0xffaaff00ffaaff00,0xaaaa0000aaaa,0xff000000ff000000,0xccffccccccffcccc,0xff000000ff00,0xf8f8f8f8f8f8f8f8,0xffff0000ffff00,0xf0faf0f0f0faf0f0,0xaaaa00aaaaaa00aa,0xaaaaaa00aaaaaa00,0xff88ff88ff88ff88,0xcccc0000cccc,0xf0fcf0fcf0fcf0fc,0xcc44cccccc44cccc,0xff5500aaff5500aa,0xaa000000aa],[0x5500ff005500ff00,0xcccc0000cccc0000,0xa0aaa0a0a0aaa0a0,0xff00ffccff00ffcc,0xaaaaaa00aaaaaa,0x55ff000055ff0000,0xff00ffaaff00ffaa,0xcc00cc00cc00cc,0xaa0000aaaa0000aa,0xf0fffff0f0fffff0,0x88ff888888ff8888,0xf800f8f8f800f8f8,0xffaaaa00ffaaaa,0x7777000077770000,0xcc000000cc0000,0xf0f0fcfcf0f0fcfc],[0xaa000000aa000000,0xf0f0fff0f0f0fff0,0x555500aa555500aa,0x7077707070777070,0xcc0000cccc0000cc,0x5500ff885500ff88,0x55aaff0055aaff00,0xf0fc0000f0fc,0xf8f80000f8f8,0xcceecccccceecccc,0xf0fcf0f0f0fcf0f0,0xff008800ff0088,0x4444cc444444cc44,0x8800cccc8800cccc,0xddffccccddffcccc,0x8888008888880088],[0xaaaa0088aaaa0088,0xff77ff00ff77ff00,0xff880000ff880000,0xf0fc0000f0fc0000,0xf8f80000f8f80000,0xff005500ff005500,0x33ff000033ff0000,0xcccc00cccccc00cc,0xff330000ff330000,0xffccff00ffccff00,0xffff00ccffff00cc,0xffff8888ffff8888,0xffffaa00ffffaa00,0xffffcc00ffffcc00,0xaa00aa00aa00aa00,0xcc00cc00cc00cc00]]
def s30_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],[32,106,33,34,35,136,36,37,38,105,39,108,120,137,40,126],[117,41,107,113,131,138,42,118,111,110,119,112,114,115,123,43],[44,45,144,145,130,147,132,109,116,133,135,46,143,122,124,139],[47,141,146,142,134,140,121,150,204,48,127,49,50,51,52,148],[125,128,129,177,174,216,152,157,158,53,161,166,171,54,55,56],[57,58,208,160,199,176,154,155,151,59,156,162,175,168,165,167],[201,169,172,212,224,182,192,60,61,62,63,64,65,66,67,68],[69,159,178,186,194,205,153,173,70,196,71,149,217,181,223,163],[183,203,200,202,207,211,213,170,214,184,227,164,72,188,73,209],[193,197,226,220,195,198,215,74,75,76,77,78,79,80,81,82],[83,84,85,86,87,88,89,90,91,92,93,94,179,95,206,96],[221,97,180,98,99,100,101,102,190,189,218,103,191,187,219,210],[185,222,225,104]]
def s30_d_4 : List (List Nat) := decS s30_W 2 [0x5916293500b23fa5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_4 : 2 = s30_d_4.length := by decide +kernel
def s30_d_5_0 : List (List Nat) := decS s30_W 32 [0x2339b96016293896,0x1b49601620949606,0x976591429b760142,0x76014a9397601623,0x7619062376016293,0x5901c92760691c92,0x914209560123ab56,0x4293560794209566,0xb235659162356591,0xfad96016233b6012,0xd95042339d960423,0xd9504293d9504bb3,0x8cb600b23d950623,0x420960423db50142,0x6196914209607999,0x162939a60162399a,0x6233960162933960,400]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 2) (nx := s30_x_4) (decHints s30_P 42 [0xe7f0e46c474707b7,0x5f36c6ccb77bcb0,0xb30e0b30b0b33ec7,0xb30b0b3ec0b0b30,1803]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := decS s30_W 12 [0xa1420a6016a93396,0x16293601e9293501,0x64a3501e94a350aa,0x142355a691423601,0xa1423605a142365a,0xb2355901e9236595,18]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 2) (nx := s30_x_4) (decHints s30_P 5 [99803989]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := (s30_d_5_0 ++ s30_d_5_1)
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append s30_l_5_0 s30_l_5_1)
def s30_x_5 := toC16 s30_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_5 : 44 = s30_d_5.length := by decide +kernel
def s30_d_6_0 : List (List Nat) := decS s30_W 32 [0x14236a76914236a6,0x8970142935897069,0xa701623896016235,0x6016232a60162352,0x1c923fb6013a23eb,0x35b960423395b970,0x549706235b960429,0x604237a496014209,0x1423949601420949,0x4a34960142934960,0x3497691423496014,0x6591423496590142,0x1e92349607942349,0x40c3496016234960,0x9577014a9349601,0x5770142395770142,0x7691423577014293,0x9042357759142357,1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 44) (nx := s30_x_5) (decHints s30_P 387 [0x5fc70f11f543f0e5,0xeb50b80f15f15f0e,0x47beca21ff7fec7c,0xe1319c3a77aa77a4,0x1a11cb79b331a1a1,0xa7731319b713e71a,0x770a00a2e71730e7,0x7971aa7a771e3790,0x1e37907b7050050e,0x330e797397373a77,0x43444e94d496c31f,0x1446c45e1f1f411e,0x4b6d50d5dcd36141,0xb44e590f0b508f7d,0xe588550e850b0b50,0xd4b6d551b56b55b1,0xb2e52b554b6d4b6,0xf344a4b44b44b545,0x4b4b440b4ab94441,0x5561f51f5584b0e5,0xe54b5450b551f51f,0x2f943f52b45fc0b4,0x18f5e50b80f1a0f0,0xb0b4e50b570f71f5,0x50e71e512f5fc452,0x5450b52b2c561fcb,0x81fcb40e7443c49c,0x49c7d440b47b28f4,0x59950e75504b0e54,0x4404b47c47c5450b,0x57c6d440b49940e7,0x5f3322fa0a0a5d36,0x435fed3bdd641452,0x38f00fa3b04fd090,0x68d4411541565155]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := decS s30_W 32 [0x14a9357701623577,0x1424b7604287a760,0x2097706914209770,0x6190142097759014,0x7691428760142397,0x5914287659014287,0x142f97707942876,0x14237701420a7659,0x7619591423771969,0x275016237601e923,0xba6014209ba601c9,0xb57016235b601428,0x570423d956014233,0x162309570142809,0x6239a57014231b57,0x3957014293395701,0x7016233957190423,346633109]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 44) (nx := s30_x_5) (decHints s30_P 436 [0x7b00faeda41d41a4,0x48fa0dda4949a48d,0x3aa3b0b50b1e50b5,0x60a600a32f0b5535,0xbaa00a00a0022aa6,0x6b90aa20b10f5eb0,0x65b0f20aa032f20f,0x51b5652b560aa023,0x35f2265565a0040e,0x6550b50b53b0e5db,0x59115b0b110b58f6,0x5fc0f0e50b5bb511,0x68f3b0e5665545f4,0x6650b15aa0b50b55,0x51150b53b5612b1,0xfc0b78f0e65565a0,0xa770e565150b0e51,0x5aa545a0f5a5a775,0x77aa77aa30ea5a1e,0xb0ea31ea41140ea,0xe035a51e038d2ea,0x32e033e010f520f5,0x1e3a3a3aa3aa30e0,0x356b566588520e82,0x623b2e3452255335,0x33b556656600262b,0xab34cb4a44525525,0x1121feb964434934,0x4934431f455f40e2,0x9221e1f1f1414d94,0x9a0a650a1e210b0b,0x7bcb7a7dcb4a4cd1,0x388fa4baa0d0d0f3,0xc91f7e0fa14a4134,0xa5ac98ff0f7c4402,0x3b44aac3cf0f2d44,692013]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_2 : List (List Nat) := decS s30_W 32 [0x1429357016229357,0x93561904293560aa,0x23560144a3560162,0x35601a1423576914,0x3560794235659142,0x35601e92356016b2,0x356013a2356011c2,0x35601c9235619062,0xd95014232c6016a9,0x7a70142f93c60423,0x1434cca60142809,0x42f96c60145c3ca6,0x8097019942809701,0x60142f9096079142,0x6914209601420a09,0x4237b60791420960,0x9339601428396079,322]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_2 : LevelN true s30_T 6 s30_d_6_2 := levelStep_fast (nl := 44) (nx := s30_x_5) (decHints s30_P 611 [0xb439b8fa1f394347,0xf4cb494092e4948,0x31e40b4abab4734f,0x44004484b4050054,0xb451f51f4481fc8f,0xb2e4544540b1e40,0xa424243f5d252b42,0xd9551430410d8fa0,0x522990e1db0e11df,0xd442b0b2251e4544,0x3b003b20b2412fc,0x2e10e731004b0e73,0x454a50e131134b13,0x310e74441f340e74,0x403b004431e4342b,0x42b310e7440040e7,0xe7303b003b431e43,0xe391310e733004b0,0x41144ac4339334b0,0xb0e7305005117141,0x942f3b1f0e733004,0x2d4a43390e34b5e3,0x344334434934ab34,0xa2b04b0e8a056654,0xe12002112b2b10e7,0x30f0b55f0b1e1aa1,0xe162f1152f93939,0x553302fe193391e2,0x3535911923321331,0x483430a5b0a1e0,0xb44040b0e8f4343b,0xc4a4343b40b0b4b4,0xe344a43437740347,0x55335130e5347c41,0xe055359115253211,0xc0a9d5610a192e31,0x8282850a5fbcc0ac,0x5253211553351355,0x1892e31e65885911,0x5885115ad5595818,0x6b6b993b0e96655b,0xd8eb3deb3daaebeb,0x5db0f66eb3d8eb83,0xfbccaafbfb5b5b55,0x55fbcc8fbcc8fbcc,0x4590f0b0e566cd9d,0x56651100562b60e5,0x39033b00e40e50b5,0xb3b3b4004094b093,279476]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_3 : List (List Nat) := decS s30_W 27 [0x6233961901423397,0x2f986014a9339601,0x92386018b2386014,0xa14286016238601e,0x1427c501a142860d,0x142936016229360,0x1628a36016293519,0x9142370799942360,0x2361969142365906,0x23709c1423608c14,0x3601e92351901a14,0x19013a236013aac2,0x1c9bc23619016236,0x16a9351901c92360,0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_3 : LevelN true s30_T 6 s30_d_6_3 := levelStep_fast (nl := 44) (nx := s30_x_5) (decHints s30_P 530 [0xcb77cb440b521661,0xf4114a19ca9b771,0xb446cac44ed9c9ce,0xaa4a99a97797c884,0x351144dd7c7c01f4,0x660015250b21e195,0xb21771a77a1150e1,0x5a0e10b0ea1a20b0,0x45350b5a775a770e,0x74a7741155455aa5,0x1a0b0ea44340b4a7,0x10010b660b0ba441,0x660e0a0072fa661e,0xe035351e11e01100,0xcbacbacb9e18e013,0x747137377144cb33,0x90903b4cb345e347,0xe434339390b0309,0xcb3cb3391f1ecb33,0xab33ab4eccb4300f,0x41e34cb343cba1f3,0xe714aa4430b44ab3,0xd0e717730e734342,0x20b440b44fc55fc9,0xcfcb0f5650b0b142,0xe42420bf8f550bf,0xb72b808065650b0b,0x80656502201e472,0xe40b020272b72b8,0xa55e7401010b30ad,0xa433402fe745a5a5,0x53f00e70aa0a0a7,0x797730e71e3790e7,0x737370700903b3fb,0xa110b8d0e39390e3,0x140e137173117173,0x53f00e703a05050e,0x1e37953f730e77b0,0x305051e3797730e7,0x370e37090737090e,0x41ea7e7339390e37,0x433402fe74aa]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := (((s30_d_6_0 ++ s30_d_6_1) ++ s30_d_6_2) ++ s30_d_6_3)
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append (LevelN_append (LevelN_append s30_l_6_0 s30_l_6_1) s30_l_6_2) s30_l_6_3)
def s30_x_6 := toC16 s30_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_6 : 123 = s30_d_6.length := by decide +kernel
def s30_d_7_0 : List (List Nat) := decS s30_W 32 [0x14236a60142376a7,0x4288960142358970,0x3897019942389701,0xda142389701cc42,0x94232a70142352a7,0x9b9704235b96019,0x97014238b9701423,0x142354970142374,0x1423496014238497,0x1420976014235770,0x6914237701428760,0x1423775901423770,0x355b701423ba6190,0xea7014235ea70142,0x142309571901423,0x1423857014233957,0x4293560142293570,0x1428a35701]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 123) (nx := s30_x_6) (decHints s30_P 1842 [0xa7b05a0c1f551b55,0x590e5bb51b1b57b5,0x511555b51563f13b,0xb55b1e55b3b5ec6c,0x181015b1163f63f5,0xb112b171712b1018,0xb55b51e195950e11,0x16b65fee11e97e15,0x511211b21e191314,0xd7b007da9a90566,0xe1db0e17b11c0f1,0x2b0e60e1db0e11b,0xe60e173f3e100110,0xe60b50b51e105900,0x4be1010909010100,0x21db21bdb2e19131,0xba0a016b11656511,0xb1db1e1db0e17b17,0xb2211bdb2e191310,0x16b115565652e1d,0x1e1661e17b17ba0a,0xb1db7e1919173f1b,0x11b116560e5112d,0x311663e17b17ba0a,0x175f0e1414b11b13,0xb003b11218b29b0e,0xdd7ed1004b0e8903,0x1190b1194b132e17,0x141eb16b1e130e13,0x1328b3140f0e130e,0x401103b033eb112,0x1717113113384808,0xe285f83f2231e131,0x493410f409f4102f,0x90e20e1d0f1120f9,0xa2aa320202fe1933,0x3095f530e6350032,0xf7b37a737b0030e8,0x91e313bb3390e350,0x3bb0e39119233211,0x5b0b190e392e3993,0x14ca10d1f510e611,0xc7b11a5f117b001,0xb0b21e193391e141,0xb0e10b0b9910b20,0xa5070f5515510b11,0xb55b5fa57b0055bc,0x3b0e56b55b5b51c7,0x31f51b52c52c53b5,0xe51b3b530f45552f,0x1b46442c2c0b50b1,0xf341c5f4b448b344,0xf4482f0b49b14419,0x6d441d5441b1b492,0xf29f44b1f3b4490f,0xb5d440b42c2c4462,0x5093f5525540b441,0x5539fa57b00554ca,0x3b0e56b450b50c7b,0x4d0b552c549f53b5,0x54550b3b545cd0b5,0x58872f3b051b1d0e,0xf1f2c2b50021f3b8,0xb2b2b2c2c7559f7,0x53bfd56b30f45b4d,0xb51b51b51b51b3b,0xd3b2c3b2c3b451b5,0xc2c0b43b6d40b3b6,0x540b0b442c2c40b2,0xb2264611561b61b4,0xf0f421b13314b334,0x61b592f491f1a3f1,0xabcaad070f5b0f0e,0x5fab3fa2d7b00e0f,0x331b9d0e2ac1c7bd,0xd5f225f0b0b221b2,0x20808820022ac22,0xe622f5a500808bc0,0xe6e5f61f581ffd50,0x22e022e0c3f30e00,0xbc2e0bc00a1f2e02,0x2faa3aa30e0bc2e0,0x2559d311f3a22fa2,0x50053b0025152d1f,0x1a0f71f50e68c58c,0xc50053b0080f0b15,0xb542f0b258c3538,0x5f08c08c00e6241f,0xe8c0b0b0f5f00b0f,0xb4e0b8c8c0b8c0b0,0xb6b6b1e5ceb3d3de,0x6c5a2f30f451a2fb,0xb6b0b5c6b6b61fec,0xb560b62620b20b6,0x7b5c5ca0a00b580f,0x5591fd3f6262a7ba,0x1f102f9902fbb32f,0x52f31f5bbbb1e1fe,0x81f6ba2f6ba2f115,0xf50ebb32fe1fbbbb,0x626206f2bb5a0f71,0xa7be1fe1fa0a06bb,0x2556262f0fb2fa7b,0xb25b1331fb33fb2,0xb516f0bd3f0e1b2f,0x11f60b61156161b0,0xb50b0b225b2335b,0x69fa0a060b656c1f,0x2ac2ac0e2a7ba7b2,0x732b503b8583052e,0x5226260e22be3f75,0x3f3f56b6b6566b1b,0x53e26b353356b3b5,0x1e21e36b6b56bc2f,0xe3f3e3f1e233b33b,0x8b44b41b48441e23,0x9949b14479f341ab,0x448b343b004344,0xe49489f944d2f344,0xb848010838040431,0x13326f3312231b34,0x3b34313134239b,0x73733004b0e8303b,0xe34b0e29e2f399f,0x3fb22922330b2232,0x3113336f3312235b,0x8180900e30e1392,0x2330903b3fb83801,0x3738380809039223,0xa46f004229290e27,0x1b6fd55d004baa4a,0xf7b004b0e88b0566,0x39950f7ba9f7a704,0x4b356f34b11b1b1e,0x1b411424b14f29b1,0xb8b1bf2f9d1b1b33,0xb1b93934b8b4b8b4,0xf3b1b1b41b1d5461,0x3b34f01f66f01f24,0xe3c86f3c44f3c76f,0x34b44dbdb54f03f1,0x2112211b213314b3,0xfdb03fdb44b0f1b,0x452526646621b541,0x444ca4093f540e6,0x110c7b4496fa47b0,0xb4214314b4341144,0xb1bf2f44224482f0,0xb14b9f44111b0b0,0x38b0048333b003b1,0xb3a6f364f98b348b,0x1b4b1b4b3399ab9a,0xb21331444b8b8b4b,0xb8b4b8b4b2112218,0x39344b8b40b4b8b0,0x76f34f0404bb1f49,0xfab74fabab480e8b,0x484f13f0b2eab4b6,0x4bab4bab1e4bbdbd,0xb47d4b40be0f4b0b,0xb4bc6f0bab4bab4,0xb40babab0b44b8b4,0xbd0b13f0bbd44aba,0x848820043b00420f,0xf7410040e8402028,0xe14990e4119147d6,0xb944224499421430,0x13149441130]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := decS s30_W 32 [0x9042356190142357,0x14a935601623561,0x142387a701423dc6,0x14234b601423ca60,0x9423097014280960,0x7b71901423097019,0x8701423396014238,0x791423870199423,0x1423f96190142387,0x14230a60142f950,0x14293519014230a7,0x4ec350199428a370,0x1423619099423601,0x142360aa142360da,0x14236069142360fc,0x142360791423601a,0x59014236000d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 123) (nx := s30_x_6) (decHints s30_P 1697 [0xb3939954f0b5b0b,0xe21e194f10b184f9,0x9920b110b2ac12f1,0x46e21e1211231192,0x113f9499403f412f,0x11e92b3e20e1a4f1,0xa4a9c62f40e20efe,0xf7e6f3d2f486f44f,0xb6fa6f74f64f74f6,0x3494fa4f0b2b0e9b,0x39c3307f9c3304f3,0x345e340d9c432d9c,0xf0b3449b341e34ed,0xa4a7c90f4d0f33a4,0x39408bab8b66f24f,0x7f917f974f6f7e6f,0xb8b338b8b3340e91,0x349943ad7c393398,0x93449341e349345e,0x88b2e06060e09339,0x22b974732b41e080,0xe01e25e00e282e28,0x41e21e08b0e03e25,0x60b15b0b0b3e2493,0xba4ca0b0d1f50b0e,0xb6116557baa7b000,0x9f330b02f330bbb0,0xf0b0bcd0b50b225c,0xbbb41f0b50b5bb27,0xb1b6461b1b0e40e0,0xe9f4b8488d9f3041,0x622b37f74732b400,0x31b1b331b0e262e2,0x21e341e1b43e21b3,0x437f341e244b341e,0x8a060806060803e2,0x2ba747a2b4660080,0xa1fce02aa4f9fa24,0xa41ea1e0a3e0aae0,0x80e084c80049944a,0x3e013e047f5e00e6,0xf57f595a5008084c,0x4c000e627ffd567,0xa9a90e04c2e04c2e,0x6b33f2f99b4fa9a9,0x3a22040f1eb1e313,0x341142330e2a030a,0x336f3f3563656b0e,0x380308380336bb4f,0x31b0e377b77beb0e,0x9377f3fb195b1e39,0x9091192fb87f211,0x5b5b339a9a01011a,0x96965697f959911f,0x7b8090898099fb0e,0xb553391b939377b7,0x7b5a7b05a0c2f551,0x353b530e51b450b5,0x452255a7f0b50af5,0x51b1d0e54550b3b5,0x573c2b503b8583b0,0x61b151b1b652b3c7,0x3b53b521b6561b25,0xb70f51b1b51b51b5,0x3c3b1b1b51b93f51,0xf3bdb3b01f3b3c3b,0xcdb3c3cdb01f3b01,0x34111bdb54fdb1e3,0xb456462251431eb4,0x42244b7f0b426261,0x6c2f4564656bb4f4,0xa7b40a04116b0b0b,0x5b0b4110b441147b,0xdc0bdc0bfb0bcc0b,0x20e0b4d0b5a7f0b5,0xf0b50b55b57f0b0b,0xb5b610b160b6542,0x4455a7ba7ba0a00e,0xb21e19339116116,0xb0b99bb10b10b20b,0x1060e161650b0e10,0x40e10b17b17b11a0,0x103b8583050e20e1,0x26260e22b175732b,0x53395f56bb1e1652,0x5e211353311bb3b3,0x21331bbbb1e1d1f5,0xf1e21e11e231191e,0x1f1e213312af331a,0x31191e21331bb11d,0x89050e11e21e11e2,0xb1757c7f2b103b85,0x16560b1b55b0b652,0x5b3b5997f560b212,0xbc1f55b5b5155b1,0x93b93b19910b1e15,0xb1e10b1c7f19119,0xb21e19339110b11,0xb0b99610b122120b,0x10b1e191190b5e10,0xabbd0afe00e10b0e,0xbbd84fbd1eabbdab,0x1430e103b044994a,0x9342828040848220,0xe380408480442244,0x4113441171714110,0x21e01e25e01e25e0,0x21e193391e21e11e,0x5e11e25e1fc2e11e,0x285f1221225e11e2,0x1b11b1b11b991b0e,0xb1173f1b60e1b66e,0x4b94b9db19911b1,0x1c4f191198904b89,0x7c4f2b17c4f2b1db,0x1612db1b1e1db4e1,0xe060e0601fe021b6,0x80e082e08b7e08b3,0x732b131318b2e08b,0xb1e130e01e1732b1,0xe06ce028b8181238,0x33e08020802ae060,0x4334742b3732b41e,0xe0340e3484238324,0x6b6b0b5e6be5f6b0,0xe6b46426b66b240b,0xeb3d0b5ceb5ceb41,0xb3d4840eb83d040b,0x75c2b40b5c5c0b4e,0xb2445c5c4742b5c,0xf40b16f0b46420b6,0x80608ce01b30f492,0x8067e0a3e047f060,0xba7a2b2ea1e08060,0x4f387f30e01ea7a2,0x67f5baa1a1a3afa1,0x5b0b0b1e5b0b5e5b,0xb5b5b0b60b15b65b,0xbfbcc0bdcfbdcfb0,0xc0b80b0fb8cc00b0,0xb0b0bdcdc0b0bfbc,0xcdc0b70b2bdc7dc2,0xbb7f0b4d1b0b0bd,0xb20b20b60b82f0e,0xe08ee060e06ce06,0x32b9732b91e31e08,0x80e939930e039397,0x1ebb1e11e9832329,0x16121612124e1bb1,0x181018102e11e92e,0x3f2e1712b1712b6e,0xe161216121a]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_2 : List (List Nat) := decS s30_W 9 [0xd01423610d014236,0x1423630d01423620,0x8b235016b23540d0,0x5016235013a23501,117027]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_2 : LevelN true s30_T 7 s30_d_7_2 := levelStep_fast (nl := 123) (nx := s30_x_6) (decHints s30_P 303 [0x60e0604af102fe0,0x202014e035e01006,0x2b1712b7e1802080,0xe08121812132e171,0xe06080608183e01e,0xb6e18060806be010,0x20e122e1712b1712,0xe21e193390e05af1,0x160e1615b2e15b11,0x281018102e11e21e,0xe2712b1712b2e11e,0x1e25e02e260e264,0x6e01e21e060e064e,0x1712b2e11e280e08,0x2e280e284e2712b,0xf113717171710cfe,0xa5f1e21771a77a75,0x1e271791e21e7a11,0x73730cfe01e27171,0x26f336f3700f76af,0x6fab3fa3a77aa77a,0xd6f73731e7ac0fa9,0xf379b79b73737dd7,0x7f8e0c3f9e09b394,0xaf73730e0d7f2e0d,0x56f377f378d77]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := ((s30_d_7_0 ++ s30_d_7_1) ++ s30_d_7_2)
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append (LevelN_append s30_l_7_0 s30_l_7_1) s30_l_7_2)
def s30_x_7 := toC16 s30_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_7 : 73 = s30_d_7.length := by decide +kernel
def s30_d_8 : List (List Nat) := decS s30_W 13 [0x14232a601423896,0x6014237601423b96,0x96014235601423ea,0x60142350d6014230,0x6014260d36014238,0x60199423601428a3,26219555]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 73) (nx := s30_x_7) (decHints s30_P 751 [0x12b10081890060d6,0x2fdd212b123f123f,0x2e60dde62ed6c1f,0x123f190109090109,0xe07d11c0f1e123f,0xd4f002b080800606,0x4f0202b2b1e0c5f,0xe89e01e801e820e0,0xd4f12e802e808801,0xe200f118d1e1d4f1,0x1e2b3fb5f2262661,0xf222b265f0228288,0xf2e22b2b1e292f8a,0x1e21331bb3320f60,0x191e21331bb11d0f,0x2610f3e21e11e231,0xc2b1c008bc8bc006,0xf52f1d5d0e62b2e1,0x21f607f31f6cec24,0xe630f3e62661c5e6,0xbc020bc21c01c01,0x24d22e1c20e1c2bc,0xb0828006060e0b1f,0x2b2b1e014fe2f002,0x846f0e064f0e00e8,0xe81e020021e01e80,0x23321e803e828801,0x72f290f23e2f3e2f,0x6fb0f61b61b1dcd,0x1f88b88a1f8b062f,0x1f9b2b9bc2f0f0f9,0x2d2b2b1e9ba3f9b4,0x1b8b1b9d0e260fad,0x1be0f2b1f1b21e9b,0xc272f8b21e9b1b7d,0x9b29b9b28b00f8ba,0x68610f22ad2d221e,0x1e082f50f002b01e,0xe020e034f0202b2b,0xe681e670f0e0c6f0,0x1e81e680f6621f7,0x50fa50f802e802e8,0xfa0f71fa50fa50fa,0x2028280e26269d20,0xe20e62b0e233f22b,0xe629e611f0e213f0,0x3f2230301e230303,0x61e2333f333f0e23,0xb0c0084c84c0060d,0x3fd3f242f2b2e0c2,0x680f1e6281f1dfd0,0xc0660d2e630f9e,0xc4c04c04c04c00c,0xe2e0fd0fb2fc1f5e,0x1e21e01e8620260,0xb0e2e4f22b28281e,0x61f0e274f0e20e82,0x3e4f1e2803e825e8,0x860e060e01e23e4f,0xf4f02b08089e01e,0xe820e044f0202b0e,0xf4f9f4f98802e808,0xb3371fac99d2f1e9,0x1f260e240f3340f6,0x6bc0f6bc1f1e262f,0x2f1e2820280e21e3,0x22b240f22b238d3d,0x29b2e2340f340f3e,0xf15b99a0f1e283f2,0x1b2f24d5b2160f60,0x5b6c161c3ff3f5b1,0x99119290f9219916,0x2e12160f28901810,0xf2260f12b160f12b,0xe2ad9b2dad2d2283,0]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_x_8 := toC16 s30_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_8 : 13 = s30_d_8.length := by decide +kernel
def s30_d_9 : List (List Nat) := decS s30_W 1 [82485]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_9 : LevelN true s30_T 9 s30_d_9 := levelStep_fast (nl := 13) (nx := s30_x_8) (decHints s30_P 30 [0x60d600f1e2b686dd,0xf810f1e2b6ec68d,0xd0f5e2b86c820f8c,15564125]) s30_cfg s30_l_8 s30_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 10 := lowSearch s30_B s30_l_9 (by decide +kernel)

def s31_T : Nat := 11070654558821866922
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,19,23),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (252641280,6,[0,3,1],false) := mkSlice (w := 16) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s31_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s31_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (3855,4,[1,0,3],false) := mkSlice (w := 0) s31_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (168427520,3,[1,3],true) := mkSlice (w := 17) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (771,3,[0,3],false) := mkSlice (w := 0) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (12336,3,[0,3],false) := mkSlice (w := 4) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (251658240,3,[0,1],true) := mkSlice (w := 24) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (4026531840,3,[0,1],true) := mkSlice (w := 28) s31_B s0_B s0_L (by decide +kernel)
def s31_Z : List SliceD := [(252641280,6,[0,3,1],false),(4042322160,6,[0,1,3,4],false),(202116108,4,[0,3,4],false),(3855,4,[1,0,3],false),(168427520,3,[1,3],true),(771,3,[0,3],false),(12336,3,[0,3],false),(251658240,3,[0,1],true),(4026531840,3,[0,1],true)]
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
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(5,[]),(0,[]),(3,[]),(7,[]),(6,[]),(8,[]),(1,[]),(0,[(0,0,1)]),(0,[(0,0,1),(1,2,3)]),(0,[(2,0,2)]),(0,[(2,1,2)]),(0,[(0,0,1),(0,2,3)]),(0,[(2,1,2),(2,0,3)]),(0,[(2,0,2),(2,1,3)]),(0,[(0,0,1),(3,2,3)]),(0,[(0,0,1),(2,2,3)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,7,8,10,11,12,14,15,17,21,23,24,27,28,31],[0,2,4,6,9,13,16,18,19,20,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,32,128,256,1024,2048,4096,16384,32768,131072,2097152,8388608,16777216,134217728,268435456,2147483648]
def s31_QM : List Nat := [1,4,16,64,512,8192,65536,262144,524288,1048576,4194304,33554432,67108864,536870912,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 18 18 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xcccc0000cccc0000,0xffff0000ffff0000,0xaa00aa00aa00aa00,0x88aa88aa88aa88aa,0x5500550055005500,0x3300330033003300,0xfff0fff0fff0fff0,0x2222222222222222,0xdd00dd00dd00dd00,0xeeccaa00eeccaa00,0xc0c00000c0c0000,0xa0a0a0a0a0a0a0a],[0xaaa0aaa0aaa0aaa0,0x3300ff003300ff00,0xaa00aa00aa00aa,0xc0c0c0c0c0c0c0c,0x55ff000055ff0000,0xcc00cc00cc00cc00,0xeeeeaaaaeeeeaaaa,0xccc0ccc0ccc0ccc0,0x2200220022002200,0x8888888888888888,0xa2a2aaaaa2a2aaaa,0xfaf0faf0faf0faf0,0x7700770077007700,0x22aa22aa22aa22aa,0xeecceecceecceecc,0xff0cff00ff0cff00],[0xffccff00ffccff00,0xc8c0c8c0c8c0c8c0,0x2222aaaa2222aaaa,0x8800880088008800,0x88aa00aa88aa00aa,0xdd005500dd005500,0xdddd0000dddd0000,0xccff0000ccff0000,0xa2a2a2a2a2a2a2a2,0xee00ee00ee00ee00,0x80a080a080a080a,0xee00aa00ee00aa00,0x44cc000044cc0000,0x2220222022202220,0x222a222a222a222a,0xae0cae0cae0cae0c],[0x5d5d00005d5d0000,0x8800cccc8800cccc,0xfdf0fdf0fdf0fdf0,0xddd0ddd0ddd0ddd0,0x44cc44cc44cc44cc,0x3322ffaa3322ffaa,0x555f0000555f0000,0xff0aff0aff0aff0a,0xffaaffaaffaaffaa,0xeeeeeeeeeeeeeeee,0x66cc220066cc2200,0xe0c0a000e0c0a00,0x5d0c55005d0c5500,0x66cc66cc66cc66cc,0xaa08aa00aa08aa00,0xeeecaaa0eeecaaa0],[0xae0caa00ae0caa00,0x50f0000050f0000,0x2200aa002200aa00,0x77ff000077ff0000,0xddff0000ddff0000,0xeecc0000eecc0000,0xaa08aa08aa08aa08,0xaa88aa00aa88aa00,0xeeeceeeceeeceeec,0xcc08cc08cc08cc08,0xccee00aaccee00aa,0xddcc5500ddcc5500,0xfef0fef0fef0fef0,0xeee0eee0eee0eee0,0xff0a0000ff0a0000,0xff0c0000ff0c0000],[0x3322332233223322,0xaa22aa22aa22aa22,0xaa88aa88aa88aa88,0xbb00bb00bb00bb00,0xc4c4c4c4c4c4c4c4,0xcc88cc88cc88cc88,0xeeee0000eeee0000,0xffaa0000ffaa0000,0xffcc0000ffcc0000,0xff0cff0cff0cff0c,0xcc00cc00cc00cc,0x4444444444444444,0xffccffccffccffcc]]
def s31_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,21,18,19,22,27],[26,20,30,24,23,25,28,29,33,11,64,72,38,45,60,35],[34,40,80,48,44,52,53,47,61,70,39,57,54,68,71,31],[59,41,42,43,58,32,46,50,56,36,51,37,78,81,49,65],[67,66,55,62,63,76,69,77,83,73,79,12,84,82,75,74],[88,102,86,96,100,13,118,91,92,103,120,122,101,89,90,14],[99,98,127,97,109,112,129,15,125,113,93,119,94,104,16,123],[114,87,17,115,85,106,117,126,105,95,110,116,108,121,124,128],[111,130,107,131]]
def s31_d_3 : List (List Nat) := decS s31_W 13 [0x41d9759439089594,0x1c4194784261a89,0x4141a743394ba413,0x349743ca47414797,0x4149e9041498a041,6961472]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 4 [9233]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_3 : 13 = s31_d_3.length := by decide +kernel
def s31_d_4_0 : List (List Nat) := decS s31_W 32 [0x339409953403a995,0x95140769514071b5,0x9514920695139406,0x1d90095951089295,0x5140759520689595,0x512b205951394059,0x514920a951492059,0x51303bf95149202c,0x513490f9512a40f9,0x5134ba295140794b,0x56a1402951407929,0xb413479a51349029,0x464a513484a51405,0x1a0951940809513,0xa400951407909514,0x134900953c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_0 : LevelN true s31_T 4 s31_d_4_0 := levelStep_fast (nl := 13) (nx := s31_x_3) (decHints s31_P 58 [0x2146b452b11b2106,0x6332a1b7b12b58b5,0x7b229b366234b23b,0x2508b50b3e25b301,0x34b35b502ab2]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_1 : List (List Nat) := decS s31_W 32 [0x339408951201a895,0xa855192785134785,0xb0b9514e90851241,0x2067b512403c5126,0x534063a551304c51,0x5135a08b513490aa,0x975134675134900a,0xd947519140755127,0x148a06512461a513,0x656a2406514e9065,0x79512405c533940,0xa8a051247c0516c2,0x394051349c905515,0x3940519b394057a3,0x1ab404191]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_1 : LevelN true s31_T 4 s31_d_4_1 := levelStep_fast (nl := 13) (nx := s31_x_3) (decHints s31_P 50 [0x40b0b1b9b26b2511,0x4b3b3b6214533202,0xb6b2442bab0b22ab,0x622023141242cb2b,6]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_2 : List (List Nat) := decS s31_W 3 [0x1914920512a49205,0x6a1d9205]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_2 : LevelN true s31_T 4 s31_d_4_2 := levelStep_fast (nl := 13) (nx := s31_x_3) (decHints s31_P 8 [0xa122cb3bb1]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4 : List (List Nat) := ((s31_d_4_0 ++ s31_d_4_1) ++ s31_d_4_2)
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := (LevelN_append (LevelN_append s31_l_4_0 s31_l_4_1) s31_l_4_2)
def s31_x_4 := toC16 s31_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_4 : 67 = s31_d_4.length := by decide +kernel
def s31_d_5_0 : List (List Nat) := decS s31_W 32 [0x4089996134029996,0xa99653203a99632,0x9965339209961340,0x61206b98c613da20,0x514029695512071b,0x1206b96961400969,0x1240669651207696,0x4029595513920696,0x2089595140095951,0x2406596124085961,0x2408a961d9205951,0x406a961206b9a961,0xb9f965130bbf9612,0xf9613406f961320,0x4b6132409c6512a2,0x6134089296512079,0x5120792961340629]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_0 : LevelN true s31_T 5 s31_d_5_0 := levelStep_fast (nl := 67) (nx := s31_x_4) (decHints s31_P 237 [0x201b676242b6002,0x6b031160202b11b6,0xe03b0101061121e0,0x316420600b065221,0x3b210249b1630b30,0x10202fc00eb2101,0x500bd25028b211bb,0x454722ab20204b02,0x43732110e45424cd,0x1d40d71e275b8b24,0x7b3d12d431f20141,0x1411f1414145b024,0x1cbab21331344112,0xd0244d2032dd2020,0xc0cfb2db46a1fdb5,0x3603a5c61205cdb4,0xf1fd10ed0e6162,0x20626c0c20628b06,29500946]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_1 : List (List Nat) := decS s31_W 32 [0xa134029651e90295,0x40099a6191402957,0x205b51320899a613,0x3264a6513284a651,0x340809613404a551,0x4060965192080961,0x4009651207909613,0x68961914009513d9,0xcb513240cb63240,0x32786132063b6132,0x2e9086134c908651,0xea20861912408651,0x120db412079db513,0x1206b9612a206b96,0x207b4135a20b9619,0x13403a5532063a61]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_1 : LevelN true s31_T 5 s31_d_5_1 := levelStep_fast (nl := 67) (nx := s31_x_4) (decHints s31_P 260 [0x1010f1e21e052020,0xf60e07c01020606,0xc50650e0220e61c2,0x4111e262215616d8,0x29c2238d227d1e24,0x28d9c60e20062112,0x5bc22c06ac02261e,0xf12106230ffb202c,0xb5050fcc52026140,0xc5220206060f060a,0xb6241400220e6cc2,0x5e17313171136035,0xbcac46db2a10e57,0x2070f1202058d062,0x21e611062070f2c9,0x1e426e4551449266,0xf13411e215191212,0x430e0301e4641480,0x31e0201719d1e01e,0x3c61e2622003c262,0x22662e21b]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_2 : List (List Nat) := decS s31_W 32 [0x13406aa613206ac6,0x32068b65135a0aa6,0x3240ba6134060a61,0x7613407551326761,0xa551206fa6519120,0x6612401a551c90f,0x665128a0665126b,0x66512e9066134c9,0x6612a240667a324,0x6613ea206619124,0x6613da206653392,0x6613cc206613bc2,0xec65120dc513492,0x2079612407951324,0x4e9045100d0451fc,0x1310d24061]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_2 : LevelN true s31_T 5 s31_d_5_2 := levelStep_fast (nl := 67) (nx := s31_x_4) (decHints s31_P 242 [0xd262dc3c19c04643,0xf3c0246280f3125,0xfb300f631010629,0xb06d50f226b0550,0xbc122060f4b0acfb,0x201219d50260f40f,0x34134400221e0502,0xe20e414553eb3313,0xbd2cd4141d2d2eb0,0x2b0f272a0f31dd72,0x25201059c062c0f0,0xb0f35c6621f624ec,0xc30641ec1024d0f,0xdc064a0206430645,0x544221e01a21f44c,0x41f40e6301a0e00e,0x1c0e6332ed226446,0x2ae1662cc0e61155,0xc2e27d1e25e1211e,0x73e2003e270f55e,1587]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_3 : List (List Nat) := decS s31_W 18 [0x320d240613ca2406,0x3492406132b24061,0x56a12405eb124051,0x6519b39206133940,0x651ab20551913920,0x910b2065130d0b20,0x2a5a206134920551,0x3d92065140d20551,0xd120450d12047a1,6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_3 : LevelN true s31_T 5 s31_d_5_3 := levelStep_fast (nl := 67) (nx := s31_x_4) (decHints s31_P 170 [0x602cba6330368c20,0x411331e163037ba3,0x11f1611212561441,0xe4245e0f53dfc24,0x45332351e2533435,0xfbb0112b0c3b0224,0xf0f07c0e0f0ffd10,0x30020f60e02207c3,0x3a39ba6c90f03443,0xfada30fc0f4da4c3,0xe011011621a0fad0,0xe45e166a12244331,0xe51e02e411e41e21,0xe4030032e0201e41,1]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5 : List (List Nat) := (((s31_d_5_0 ++ s31_d_5_1) ++ s31_d_5_2) ++ s31_d_5_3)
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := (LevelN_append (LevelN_append (LevelN_append s31_l_5_0 s31_l_5_1) s31_l_5_2) s31_l_5_3)
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_5 : 114 = s31_d_5.length := by decide +kernel
def s31_d_6_0 : List (List Nat) := decS s31_W 32 [0xa9975132029997,0x9696132409965132,0x9651200969651202,0x5951240695512066,0x8a9651009a951240,0xa9551206a965120,0x6f971240a9551c9,0x2965132062975132,0x2961340295513c90,0xa6132409a6519120,0x6513208097513204,0x1320609751300a09,0x1912009613400955,0x13070d5132408965,0x2c9087513206bb75,0x9120861324086513,0x13206b9651]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_0 : LevelN true s31_T 6 s31_d_6_0 := levelStep_fast (nl := 114) (nx := s31_x_5) (decHints s31_P 957 [0x9b13b51760200220,0x6b571602020021b1,0xe05245e2f4950b1,0xb0b1136656335225,0x752b575115115751,0x11e0320130301e5,0x4d050e01011611,0x5b100601006400e3,0x7060e06061010e0,0x20e0cb01022650,0x4b6061e066400e3,0x51e1711365131310,0xe314112002150e1,0x440e317b151164bb,0x6b1f162100224461,0x17b15b0062461416,0x4b0206264640e317,0xe403f444e3f2f2e4,0xed2ad00220e400f2,0x20225c2e40e34c77,0xe070055e071e0db0,0x552255275573e027,0xe1551e1021201012,0x7750e14334712002,0x1f70272013f0211c,0x411200255775511c,0x6c77155124fc0e37,0x2232302d1f020227,0x2020220022500230,0x5e20e01e275572e,0x4224021e06e31e02,0x240e31c776c1e020,0x61f1751f21e02024,0xd7d33f09c6d023f1,0xe1f161f51720208,0x60020208c21062,0x220e026011221e05,0xf1f8e01002002006,0x1b18c05b1e01eb12,0xc00cc2fd20ad1e01,0x60002f050e021e0a,0x6400e30043f6006,0xe0cd6006630f010,0x3314144221e0ac6,0x52c33446463300eb,0x642eb0e2441453f5,0xe246bc2241d0e414,0x110362623322000,0xd3e2dd0d60e24334,0x7b0f110200e26229,0x3c5d570620e0f11,0x21e0220e021e012,0x120102006600e257,0x725062012f11751f,0x225e050022f2e0dc,0x55dc04b1e02bc90f,0x1f2520db1e05d,0x2020e032f011e0fb,0xf3c5066400e3002,0xfb60560e060e068,0x24563f112c22661e,0x344646330001f033,0x2b40f64cc21d0e43,0xf2e21e4545c1e424,0xe10106fe04466401,0x12d7102e15e05005,0x6202001273f266d2,0x83f411ec7175dd10,0x1161132210e01141,0x1c14c0e154e19133,0x51512001e10c5dec,0x3d3c51150e143349,0x58b993f2d34e10c5,0x90e6a0f427d10f25,0xffc91551bb91144,156]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_1 : List (List Nat) := decS s31_W 32 [0x7513203a61320b95,0x132060a7513206aa,0x5513207613400a55,0x65132c90675120fa,0x65135a2067132406,0x651912066512a206,0x132090d65132080d,0x132a0d0651207955,0x134c905512b0d055,0x6512e905513c0d05,0x6fb13240613d9240,0x519124057a13240,0x2055133920613ea2,0xd2055130b20613da,0x20551910c20613d0,0xf0d13205e0d13]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_1 : LevelN true s31_T 6 s31_d_6_1 := levelStep_fast (nl := 114) (nx := s31_x_5) (decHints s31_P 1007 [0x461e412127e426e4,0x46441e2421e41519,0x226263100101100e,0xe26b7c6243342233,0x70d03e2660e220f3,0xa1f26211f21f17c1,0x6207c5710202d0f2,0x1313220e071f1210,0xe21220f2e201e20,0x2010b171f0611201,0x34e02206201e201e,0x43342112360ab03,0x42f0e0b0f51fcb0e,0x20042f0032f0022f,0xf0f47e050030e030,0xd1f02e171c1f3e0,0x250620100221127e,0xa3f45581f71750d1,0x2d0f442d2cc3fb3f,0x390e652f32008d02,0xe15517b98c71f113,0x81f6c940f62fed90,0xa072f2011f991fdc,0xc72f6551d3f7110f,0x6a0f171761131169,0x5752f7e3f1551596,0xe3542e1200255771,0x582f59155164c0f0,0x632000e25511591f,0x20e3541001332262,0x262250e25560e244,0x122136070334e00e,0xe05005570e04334,0x926bdf3f21e65005,0xf441f61914613135,0x2e10e519130f1631,0x16691192f680f656,0x16320023e1010161,0x14420e3141133116,0xe1310302e1611e2,0xe141e151129e100,0xe21e101102102024,0x581f060e202e29d1,0x200e20232322ec5,0x12206203e201e21e,0x163e1211e21204fe,0x2cd000e270f1e2ae,0x4203036e23d5582f,0xa2f0e202250240e2,0x1122141442e20220,0x2f00f1e4141410e4,0x90f224010303134b,0x4615104f36414334,0x60f4141474e152e1,0x1010212557150f1,0x4b2f156113131315,0x415114f562f64fd2,0x32352e245452e42,0x6434343446640503,0x1f2ac00624660e46,0x40e31e692f60c559,0x206264464466466,0xe360220a2f622fb,0x12f061e01e41e020,0x404ce030030e0f55,0xf4d012120e06001e,0x300f1fc2f6e03b61,0xf43340033006024f,0x1e01e41e0c2f0002,0xe03003019b1e1f06,0xe06001e4045e025,0x34f37e00e101e101,0xd2f433400330060,0x1011e01e41e01010,0x1e404ce0300301e,0x3e011010e010e060,0x660044f60050d2f,0x1e43e10e03303640,0x1e41e2425e41e141,0x1e5065e0ae460e41,0xe030032e024e01e4,776331360]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_2 : List (List Nat) := decS s31_W 2 [0x501d12055eb1205]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_2 : LevelN true s31_T 6 s31_d_6_2 := levelStep_fast (nl := 114) (nx := s31_x_5) (decHints s31_P 66 [0x2156562e131138e1,0xe162e1b1f3e154f1,0x1e51e041e164f44,0x3e050025521e074f,0x2552026e0300303,772296512]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6 : List (List Nat) := ((s31_d_6_0 ++ s31_d_6_1) ++ s31_d_6_2)
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := (LevelN_append (LevelN_append s31_l_6_0 s31_l_6_1) s31_l_6_2)
def s31_x_6 := toC16 s31_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_6 : 66 = s31_d_6.length := by decide +kernel
def s31_d_7 : List (List Nat) := decS s31_W 16 [0x132011d651320996,0x65120a9551206955,0x6513200965132029,0x651320865132021d,0x65132066513200a,0xc2061324055132c9,0x32065fb132065130,0x5191205531d1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 66) (nx := s31_x_6) (decHints s31_P 919 [0x5335125050525955,0x3131450e13186556,0x5517115111b12b45,0xb2e5170e52e151e1,0xe15155155155116,0x280f21210e251155,0xe03088228233200e,0xe202002423232420,0x20200201e21e5060,0x2062002202251e02,0xf2e80e33e202202,0xb163e30e821f886,0xb33b6761e31719b1,0xf880e3dd2e85e38,0xb77bb20023e30e8d,0x37b35b020cb21e34,0x80880031e02005e,0x1e031f0e050e0330,0xe012e0a0f4003033,0xb4e02e11b1ad00b2,0x5e04c4e05ceb3e0d,0x70f0e010e02112eb,0x330080880031e0,0xc041f40030331e02,0x5521c556c03b5e0f,0xd01f0054e05b4e02,0x255201f5e07d4e06,0x10818811302110e0,0x314140f0e150e133,0x1e10010e0114131,0x2102020200105e1,0x9e10110110610011,0x3118188113121010,0x5de1413131419113,0x1cc11c55bd14b5e1,0x3200e10e0ae18c3e,0xe250e2308822823,0x10e01042313142fd,0x2e12b1bc0611201,0xd0e2fc0202202002,0x120220620202101,0xd05d2ac0e5211221,0x9187883c73122c04,0xf9313391490e133,0x9b11911ad1bccd43,0xd1bb7794e10e50e1,0xdc5199119d96c550,0xe2511590e191591,0x202db00221200f21,0x2304e2bd550d060e,0x32420e0332082882,0xe0cb22020204232,0x2022050f0e200225,0xec43e20220220620,0x8b1e325c001d24ed,0x43ab4e3cc6b3d9d3,0x50f237b1e38d40c,0xe0100e3e0f336d02,0x303fe05e1012e013,0xe0c0f0308800803,0xe033003010f41e05,0x17ce15ee15e0f0f1,0xc100e1012d1211e5,0x813131e153e13d19,0x7c44e154e1818131,0x1e5075e041331131,0x55e0255212e090f0,0x8030803031e05ce0,0x400255202052e080,0xcf0f60033003020f,0xe31e8fb88c55dc64,0xf31e8b0f87d6561,60990]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_x_7 := toC16 s31_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_7 : 16 = s31_d_7.length := by decide +kernel
def s31_d_8 : List (List Nat) := decS s31_W 1 [5321221]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelN true s31_T 8 s31_d_8 := levelStep_fast (nl := 16) (nx := s31_x_7) (decHints s31_P 27 [0x4b36b1e38b3b7b5b,0xadbb30b5e3ab1b4d,0xae3db3e3cb39b2b]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 9 := lowSearch s31_B s31_l_8 (by decide +kernel)

def stop_T : Nat := 868340920734249506
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,4,12),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18374966859414961920,10,[1,0,5,2,4],false) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,9,[4,2,5,1,3],true) := mkSlice (w := 1) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,9,[3,1,0,5,4],false) := mkSlice (w := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4278255360,8,[2,1,4,0],false) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (14699973487531969536,7,[5,0,2,4],false) := mkSlice (w := 10) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (67555025218437360,7,[1,5,0,4],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4042322160,7,[3,1,4,0],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (2852170240,6,[1,4,2],true) := mkSlice (w := 9) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6124988953138320640,6,[1,2,5,4],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12297829379609722880,6,[4,2,1,3],true) := mkSlice (w := 33) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (13889313184910721216,6,[3,5,0,4],false) := mkSlice (w := 6) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (57421771435671756,6,[4,5,0,2],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4222189076152335,6,[1,4,5,0],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1080880403494997760,6,[1,4,5,0],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4899991162510656512,5,[2,4,5],false) := mkSlice (w := 10) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (15728880,5,[1,4,0],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (19140590478557252,4,[4,5,2],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (2694881440,4,[1,4,3],true) := mkSlice (w := 5) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (47851476185251840,4,[2,1,4],true) := mkSlice (w := 33) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14699973484109365248,4,[2,4,0],true) := mkSlice (w := 42) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4222189075169280,4,[0,4,1],true) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1080880403243335680,4,[0,4,1],true) := mkSlice (w := 40) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (6148820867675914240,4,[1,3,2,5],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3472328296227680304,4,[3,0,5,4],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (3674993371882992384,4,[2,0,5,4],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (17361376567555522560,4,[3,1,0,5],false) := mkSlice (w := 20) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (18014673391583296,3,[4,5],false) := mkSlice (w := 6) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (2281736192,3,[2,4],false) := mkSlice (w := 11) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (9799982322739576832,3,[2,4],false) := mkSlice (w := 43) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (655370,3,[1,4],true) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (2814792716779520,3,[1,4],true) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (2852126720,3,[1,2],false) := mkSlice (w := 25) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (1157442765409226768,3,[3,5,4],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (1407396358717445,3,[1,5,4],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (64424509455,3,[5,0,1],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (1030792151280,3,[5,0,1],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (4042260480,3,[3,1,0],false) := mkSlice (w := 20) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(18374966859414961920,10,[1,0,5,2,4],false),(12297829382473034410,9,[4,2,5,1,3],true),(17361641481138401520,9,[3,1,0,5,4],false),(4278255360,8,[2,1,4,0],false),(14699973487531969536,7,[5,0,2,4],false),(67555025218437360,7,[1,5,0,4],false),(4042322160,7,[3,1,4,0],false),(2852170240,6,[1,4,2],true),(6124988953138320640,6,[1,2,5,4],false),(12297829379609722880,6,[4,2,1,3],true),(13889313184910721216,6,[3,5,0,4],false),(57421771435671756,6,[4,5,0,2],false),(4222189076152335,6,[1,4,5,0],false),(1080880403494997760,6,[1,4,5,0],false),(4899991162510656512,5,[2,4,5],false),(15728880,5,[1,4,0],false),(19140590478557252,4,[4,5,2],false),(2694881440,4,[1,4,3],true),(47851476185251840,4,[2,1,4],true),(14699973484109365248,4,[2,4,0],true),(4222189075169280,4,[0,4,1],true),(1080880403243335680,4,[0,4,1],true),(6148820867675914240,4,[1,3,2,5],false),(3472328296227680304,4,[3,0,5,4],false),(3674993371882992384,4,[2,0,5,4],false),(17361376567555522560,4,[3,1,0,5],false),(18014673391583296,3,[4,5],false),(2281736192,3,[2,4],false),(9799982322739576832,3,[2,4],false),(655370,3,[1,4],true),(2814792716779520,3,[1,4],true),(2852126720,3,[1,2],false),(1157442765409226768,3,[3,5,4],false),(1407396358717445,3,[1,5,4],false),(64424509455,3,[5,0,1],false),(1030792151280,3,[5,0,1],false),(4042260480,3,[3,1,0],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(14,[]),(10,[]),(8,[]),(4,[]),(7,[]),(19,[]),(9,[]),(20,[]),(26,[]),(12,[]),(23,[]),(6,[]),(18,[]),(11,[]),(16,[]),(31,[]),(5,[]),(15,[]),(22,[]),(27,[]),(25,[]),(3,[]),(34,[]),(29,[]),(2,[]),(17,[]),(1,[]),(28,[]),(0,[]),(32,[]),(13,[]),(30,[]),(3,[(0,1,2)]),(7,[(0,0,1)]),(6,[(0,1,2)]),(1,[(0,0,3)]),(11,[(0,0,3)]),(24,[]),(5,[(2,0,3)]),(7,[(0,0,1),(1,2,3)]),(36,[]),(15,[(0,0,1)]),(2,[(0,1,4)]),(33,[]),(2,[(2,1,4)]),(5,[(0,0,3)]),(6,[(2,1,2)]),(10,[(1,0,3)]),(6,[(0,1,2),(1,0,4)]),(35,[]),(3,[(2,1,2)]),(21,[]),(6,[(3,1,2)]),(10,[(1,1,3)]),(4,[(0,2,3)]),(1,[(0,0,3),(2,4,5)]),(4,[(1,2,3)]),(3,[(0,1,2),(1,0,4)]),(3,[(3,1,2)]),(2,[(2,2,4)]),(4,[(3,2,3)]),(1,[(0,0,1)]),(2,[(0,1,4),(1,0,5)]),(15,[(2,0,1)]),(1,[(0,0,3),(0,1,4),(1,5,6)]),(2,[(0,1,4),(2,1,4)]),(3,[(3,1,2),(2,3,4)]),(2,[(0,1,2),(0,1,4)]),(1,[(0,0,3),(0,1,4)]),(12,[(2,0,1)]),(6,[(3,1,2),(2,3,4)]),(1,[(2,0,3)]),(2,[(0,1,2)]),(1,[(3,0,3)]),(3,[(1,1,2)]),(1,[(0,0,1),(0,1,4)]),(1,[(3,0,1),(2,3,5)]),(2,[(0,2,4)]),(1,[(0,1,4)]),(8,[(0,2,3)]),(1,[(3,0,3),(0,1,4)]),(0,[(0,0,4)]),(1,[(0,1,4),(2,0,5)]),(1,[(2,0,3),(0,1,4)]),(1,[(0,0,1),(0,0,3)]),(12,[(3,1,3)]),(14,[(1,1,2)]),(1,[(0,1,4),(1,0,5)]),(0,[(2,0,4)]),(2,[(0,1,2),(0,1,4),(1,0,6)]),(1,[(0,0,1),(0,0,3),(0,1,4)]),(1,[(0,0,1),(2,3,5)]),(0,[(0,0,4),(2,0,4)]),(6,[(0,1,3)]),(0,[(0,0,1),(0,0,4)]),(1,[(2,0,2)]),(1,[(1,0,3)]),(1,[(3,0,1)]),(1,[(0,1,4),(0,0,1),(2,3,6)]),(6,[(1,1,2)]),(1,[(0,0,1),(2,0,3)]),(11,[(1,0,1)]),(1,[(0,0,3),(1,2,3)]),(0,[(0,0,4),(1,3,5)]),(1,[(0,0,1),(2,0,3),(0,1,4)]),(11,[(3,0,1)]),(2,[(0,1,2),(1,3,5)]),(10,[(3,1,3)]),(1,[(0,1,4),(0,0,3),(1,5,6)]),(0,[(0,0,1),(0,0,4),(1,3,6)]),(1,[(0,1,3),(0,1,4)]),(6,[(3,2,3)]),(2,[(2,2,4),(1,3,5)]),(1,[(0,1,3)]),(8,[(0,0,3),(1,1,4)]),(2,[(0,1,2),(1,3,5),(3,4,6)]),(14,[(1,0,1)]),(2,[(0,1,2),(1,4,5)]),(1,[(0,1,4),(1,0,5),(1,3,5)]),(1,[(2,0,2),(0,1,4)]),(0,[(2,1,4),(1,2,5)]),(0,[(0,0,1),(1,2,5)]),(2,[(0,1,2),(2,4,5)]),(1,[(1,2,3)]),(20,[(2,0,1)]),(1,[(0,1,4),(3,0,3),(1,5,6)]),(1,[(0,0,3),(0,1,4),(1,3,6)]),(2,[(0,1,2),(1,3,5),(0,4,6)]),(3,[(0,1,2),(1,1,2)]),(1,[(2,0,1)]),(1,[(0,0,3),(1,2,5)]),(1,[(1,0,3),(0,1,4)]),(0,[(0,0,1),(2,4,5)]),(1,[(0,1,4),(1,3,5)]),(6,[(0,2,3)]),(14,[(0,1,2)]),(1,[(0,0,3),(0,1,4),(0,1,5)]),(1,[(2,0,2),(0,0,3)]),(5,[(1,1,2)]),(1,[(0,1,4),(1,2,3)]),(8,[(3,1,3),(2,2,4)]),(1,[(2,0,2),(0,0,3),(0,1,4)]),(1,[(0,1,4),(0,0,3),(3,5,6)]),(1,[(0,1,4),(1,0,5),(0,3,6)]),(1,[(0,1,4),(1,3,5),(0,0,6)]),(1,[(0,0,3),(2,1,2)]),(6,[(3,1,3)]),(0,[(0,0,1),(1,4,5)]),(1,[(0,1,3),(2,0,5)]),(1,[(0,1,4),(2,3,5)]),(1,[(2,1,3),(2,0,5)]),(0,[(0,1,4)]),(0,[(0,0,1)]),(1,[(2,1,3)]),(0,[(2,1,4)]),(1,[(2,0,2),(0,0,3),(2,4,6)]),(5,[(1,2,3)]),(15,[(1,0,1)]),(6,[(0,1,2),(0,1,3)]),(2,[(1,2,4)]),(1,[(0,1,4),(2,0,5),(2,3,6)]),(1,[(0,0,3),(2,1,5)]),(1,[(0,0,3),(0,1,5)]),(20,[(1,0,1)]),(1,[(0,1,4),(0,1,3),(2,0,6)]),(0,[(0,0,4),(0,3,4),(2,0,6)]),(1,[(0,0,3),(0,1,4),(3,5,6)]),(3,[(0,1,2),(1,1,2),(3,4,5)]),(1,[(0,0,3),(1,2,3),(2,4,5)]),(1,[(0,0,3),(0,1,5),(2,4,6)]),(1,[(0,0,3),(0,1,3),(0,1,4)]),(1,[(0,0,3),(2,4,5),(2,1,6)]),(1,[(0,0,3),(0,1,4),(1,2,3)]),(6,[(0,1,2),(1,1,2)]),(1,[(3,0,3),(1,2,3)]),(0,[(3,3,4)]),(4,[(2,2,3)]),(0,[(1,3,4)]),(1,[(0,0,3),(0,1,3)]),(0,[(0,0,4),(0,3,5)]),(14,[(3,1,2)]),(1,[(2,0,1),(0,1,4)]),(1,[(1,2,3),(0,0,5),(2,4,6)]),(5,[(1,1,2),(3,3,4)]),(1,[(0,0,3),(0,1,4),(2,3,6)]),(2,[(2,1,4),(3,2,4)]),(7,[(2,1,2)]),(1,[(0,0,3),(1,2,5),(2,4,5)]),(1,[(0,0,3),(0,1,4),(1,2,5)]),(1,[(0,1,4),(1,2,3),(0,1,6)]),(1,[(0,1,4),(1,2,3),(0,0,6)]),(10,[(2,1,3)]),(5,[(1,2,3),(0,0,4)]),(0,[(0,3,4),(0,0,4),(1,3,6)]),(5,[(1,1,2),(0,3,4)]),(1,[(3,0,3),(2,1,2)]),(1,[(3,0,3),(0,1,3),(0,1,4)]),(1,[(1,2,3),(0,1,5)]),(1,[(1,2,3),(0,0,5)]),(1,[(2,1,2)]),(1,[(1,0,1)]),(1,[(3,0,3),(0,1,3)]),(2,[(3,2,4)]),(2,[(1,2,4),(0,1,4),(1,0,6)]),(2,[(0,1,2),(1,3,5),(2,4,6)]),(6,[(0,1,2),(1,1,2),(3,4,5)]),(1,[(0,1,4),(1,0,5),(3,2,5)]),(6,[(0,1,2),(2,0,4)]),(11,[(0,0,1)]),(1,[(0,0,3),(2,1,2),(2,4,5)]),(1,[(2,0,1),(0,0,3)]),(2,[(0,1,4),(1,2,4)]),(1,[(1,2,3),(0,1,5),(2,0,6)]),(1,[(0,1,4),(1,0,3),(3,5,6)]),(1,[(0,0,3),(3,1,5)]),(15,[(3,0,1)]),(8,[(0,1,3)]),(6,[(0,1,3),(2,2,4)]),(1,[(0,0,3),(1,2,3),(0,1,6)]),(1,[(0,0,3),(1,2,5),(0,1,6)]),(1,[(3,1,3),(0,1,4),(1,2,3)]),(1,[(2,1,2),(0,1,3)]),(6,[(0,1,2),(3,1,3)]),(6,[(0,1,2),(2,3,4)]),(14,[(2,1,2)]),(0,[(2,0,3),(3,4,5)]),(1,[(2,0,3),(0,0,1),(2,3,6)]),(1,[(2,0,1),(2,3,5)]),(0,[(0,0,1),(0,0,4),(0,3,4)]),(1,[(2,0,2),(2,1,5)]),(1,[(3,1,3),(1,2,3)]),(5,[(3,2,3)]),(0,[(0,0,1),(1,2,5),(0,4,6)]),(0,[(0,0,4),(2,3,5)]),(0,[(0,0,4),(0,3,4)]),(20,[(0,0,2)]),(1,[(2,0,1),(0,0,3),(0,1,4)]),(1,[(2,0,1),(0,1,4),(1,2,3)]),(18,[(3,0,1)]),(4,[(0,2,3),(1,2,3)]),(1,[(0,0,3),(0,1,4),(3,1,5)]),(6,[(0,1,2),(0,1,3),(3,2,3)]),(8,[(3,2,3)]),(2,[(3,0,2),(1,4,5)]),(1,[(2,0,1),(2,0,2),(0,1,4)]),(1,[(2,0,1),(1,2,3)]),(1,[(3,0,3),(0,1,4),(1,2,3)]),(1,[(0,0,3),(2,4,5),(3,2,6)]),(0,[(0,0,1),(1,3,4),(0,0,6)]),(1,[(0,1,4),(2,0,2),(1,3,6)]),(0,[(2,0,3),(1,3,4),(0,0,6)]),(15,[(0,0,1),(1,0,1)]),(3,[(0,1,2),(1,0,4),(1,1,2)]),(3,[(1,0,2),(0,1,4)]),(12,[(1,0,1)]),(0,[(1,3,4),(0,0,1),(1,3,6)]),(6,[(0,1,3),(3,2,3)]),(6,[(0,1,2),(3,2,3)]),(6,[(3,2,3),(2,1,4)]),(11,[(2,0,1)]),(2,[(2,2,4),(3,2,4)]),(1,[(2,0,1),(2,0,2)]),(0,[(0,0,1),(1,2,5),(3,4,6)]),(1,[(0,0,3),(0,0,1),(2,3,6)]),(0,[(1,3,4),(3,3,4)]),(0,[(0,0,4),(3,3,5)]),(2,[(3,2,4),(2,1,5)]),(0,[(0,0,1),(2,3,4),(2,0,6)]),(0,[(0,0,1),(1,3,4)]),(1,[(2,0,2),(1,3,5)]),(2,[(1,2,4),(0,1,5)]),(0,[(1,3,4),(0,0,5)]),(1,[(0,1,4),(3,2,5)]),(3,[(1,0,2)]),(0,[(2,1,4),(0,3,4)]),(0,[(2,0,4),(0,3,4)]),(0,[(2,0,4),(2,3,5)]),(0,[(0,0,4),(2,3,4)]),(0,[(0,3,4),(2,0,5)]),(0,[(0,0,3),(2,4,5)]),(1,[(3,1,3)]),(2,[(2,1,2)]),(0,[(0,0,1),(0,3,4)]),(0,[(0,1,4),(0,3,4)]),(0,[(2,3,4),(2,0,5)]),(0,[(0,0,3)]),(0,[(0,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,5,9,12,13,14,15,18,19,22,26,27,28,29,30,32,33,34,36,37,38,40,41,42,44,45,46,47,50,51,58],[0,2,3,4,6,7,8,10,11,16,17,20,21,23,24,25,31,35,39,43,48,49,52,53,54,55,56,57,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,32,512,4096,8192,16384,32768,262144,524288,4194304,67108864,134217728,268435456,536870912,1073741824,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,140737488355328,1125899906842624,2251799813685248,288230376151711744]
def stop_QM : List Nat := [1,4,8,16,64,128,256,1024,2048,65536,131072,1048576,2097152,8388608,16777216,33554432,2147483648,34359738368,549755813888,8796093022208,281474976710656,562949953421312,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 287 287 4294967295 31 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4294967295]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf000f000f000f000,0xcccc0000cccc0000,0xf0f00000f0f00000,0x8888888888888888,0xfcccf000fcccf000,0xcccc0000cccc,0xffffffff88888888,0x3300ff003300ff00,0xaaaa0000aaaa,0xffffffffffff0000],[0xfffff000fffff000,0xc0ccccc0c0ccccc,0xffff0000,0xffffffffcccc0000,0xc0c0c0c0c0c0c0c0,0xffff8888ffff8888,0xfff00000fff0000,0xc0c00000c0c00000,0xf0f00000f0f0,0xffffffff0000aaaa,0x8888aaaa8888aaaa,0x2222222222222222,0xfffffffff000f000,0xaaaa0000aaaa0000,0xcccccccc,0x7777000077770000],[0xf0f0f0f0,0x2222aaaa2222aaaa,0xaaaaaaaa,0x3333000033330000,0xffffffff0aaa0aaa,0xf0f0f0f0f0f00000,0xffff000033330000,0xcccc0c0ccccc0c0c,0xfcccfcccfcccfccc,0x3333cccc3333cccc,0xcccccccccccc0000,0xf0f0f0f080808080,0xffff000088880000,0xffffccccffffcccc,0xccc0ccc0ccc0ccc,0x3030f0f03030f0f0],[0xaaa0aaa0aaa0aaa,0xf0f03030f0f03030,0xccccc000ccccc000,0xffff0000ffffcccc,0xffffffff8888aaaa,0x8888000088880000,0xffff00008888,0x7777777700000000,0xffffffffaaaaaaaa,0xcccccccc0000cccc,0xa0a0a0a0a0a0a0a0,0xcccc0000,0xccc00000ccc0000,0xf000fcccf000fccc,0xccc00000ccc,0xf0f00007f7f0000],[0xf0f0f0f0c0c00000,0xcccc4444cccc4444,0xffff0000aaaa,0xa0aaaaa0a0aaaaa,0xfffffffffcccf000,0xfffffffff0f00000,0xffff2222ffff2222,0xdddd0000dddd0000,0xf888f888f888f888,0xffff0000cccc0000,0xc000ccccc000cccc,0xffffffff0a0aaaaa,0xf0f05050f0f05050,0xffffffff0000cccc,0x8fff88888fff8888,0xfffff000f888f000],[0x3000f0003000f000,0x3f3f00003f3f0000,0xfccc0000fccc0000,0xffffffff88880000,0x888800008888,0xaaaa2222aaaa2222,0xff007700ff00,0xc0f000f0c0f000f0,0x5f5f00005f5f0000,0xfcccf000,0xffff00000aaa,0xffffffffc0c00000,0xffff00000aaa0000,0xaaaa8888aaaa,0x3333ffff33330000,0xffffffffaaaa0000],[0xf2f22222f2f22222,0x3f00ff003f00ff00,0xffffffff0fff0000,0xf0f08080f0f08080,0xffffffff2222aaaa,0xc0c0c0c0c0ccccc,0xa2a22222a2a22222,0x4444cccc4444cccc,0xf0f0f0f00000f0f0,0x7070707070707070,0x2220aaa02220aaa,0x3333ffff00008888,0xffff0aaaffff0aaa,0xa000aaaaa000aaaa,0xffffffffcccccccc,0xaaaa8888aaaa8888],[0xffffffff02220aaa,0xf0f0f0f08080a0a0,0xfff08880fff0888,0xfeeefaaafeeefaaa,0xffffaaaaffffaaaa,0x888088808880888,0x3333333333330000,0xf888f000f888f000,0xfffffffffffff000,0xcccc,0xffff555500000000,0xff00ff003300ff00,0xffff0000cccc,0xffffffffa0a0a0a0,0xcfcf0000cfcf0000,0xf0f0f0f030303030],[0xaaaa2222aaaa,0xfaaafaaafaaafaaa,0xfcccf888fcccf888,0xfaaaf000faaaf000,0xfff0fff0fff0000,0xf8f88888f8f88888,0x7777555500000000,0xfffff000fcccf000,0xfff0000,0x8080cccc8080cccc,0xaaa00000aaa,0xffff00003f3f0000,0x3300f3003300f300,0xaaaaa000aaaaa000,0xffffa0a0ffffa0a0,0x7777777722222222],[0xf0fffff0808aaaa,0x3333cccc,0x7777777777770000,0xffff333388880000,0xc0c03030c0c03030,0xc0c8c8c0c0c8c8c,0x3f3fcccc3f3fcccc,0xffffffff3333cccc,0xccccaaaaccccaaaa,0x888888888888aaaa,0xa888a888a888a888,0xa8a88888a8a88888,0xf000faaaf000faaa,0xfffff000,0x7700ff007700ff00,0xaaaaaaaaaaaa2222],[0xffffffff00008888,0xfccc0000fccc,0x808888808088888,0xaaa00000aaa0000,0xc0c0c0ccccc0c0c,0x2222a2a22222a2a2,0x4c4c00004c4c0000,0xececa0a0ececa0a0,0xfcfcccccfcfccccc,0xcccccccc00008888,0x5050f0f05050f0f0,0xc0c00000c0c0,0xffffffff0000f0f0,0x3f3fffff3f3f0000,0xf0c00000f0c00000,0xfff0000cfffcccc],[0xcccc0888cccc0888,0xccccccccccccc000,0xd0d05050d0d05050,0xf0f00000c0c00000,0xffffffff0ccc0000,0x8080aaaa8080aaaa,0x5f5f5f5f5f5f0000,0x8888f8f88888f8f8,0xf0f0000cfcf0000,0xf000f000fffff000,0x2222f2f22222f2f2,0xeeee2222eeee2222,0x8080f0f08080f0f0,0xcccc8080cccc8080,0xc0c0c0c0,0xf0f00000],[0x4c4c4c4c4c4c4c4c,0xaaaa0a0aaaaa0a0a,0x3030303030303030,0xf0fffff0a0aaaaa,0xf2f20aaaf2f20aaa,0xaaaaa000aaaa,0xfffff000faaaf000,0xa0a0aaaa8080aaaa,0xf3f33333a2a22222,0xeeeeaaaaeeeeaaaa,0xfafaaaaafafaaaaa,0xfcccfaaafcccfaaa,0xf0f0fcfc8080cccc,0xcccc4444cccc,0xcccc000088880000,0xc0c0c0ccccc4c4c],[0xaaaaaaaaa2a22222,0xffffffff08088888,0xc0cfccc0c0cfccc,0xfff0fff0ccc0000,0x3000fccc3000fccc,0x3333ffff02220aaa,0x3f3f30003f3f3000,0xfcfcf0f0cccc8080,0xa888a000a888a000,0xc0c0c000c0c0c000,0xe2e22222e2e22222,0xffff0888ffff0888,0xffff33330aaa0222,0xf2f2f2f2f2f22222,0xffffffffccccc000,0xfffffffffccc0000],[0xfcccfcccfccc0000,0xfcccfcccfcccf000,0xc0ccccc,0xf000fccc,0xfcccfccc,0xffff0000a0a00000,0xf0f0c0c0f0f0,0xaaaacccceeee,0x3030c0c03030c0c0,0xf0f07070f0f07070,0xf0f0f0f0f0f03030,0xf5550000f5550000,0xfffffffff000fccc,0xffff00002222,0xf0f00000f0f03030,0xffffffff0c0ccccc],[0xffffffffcfcf0000,0xf0fffff0c0ccccc,0xcccccccc0ccc0000,0xccccccccc000cccc,0xffffffff0aaa0000,0xfff00000fff0ccc,0x22222222ffff2222,0xffffffff88aa00aa,0xf0f0f0f00000a0a0,0x88888888ffff8888,0xf0f0f0f0a0a00000,0xaaaa0000eeeecccc,0xc0c0c0c0c0c00000,0xcccccccc0c0ccccc,0xf000f000fcccf000,0xffff0000ffffc0c0],[0xcccccccc08880888,0xcccccccc88880000,0xd0d00000d0d00000,0xffffffffdddd0000,0xdddddddddddd0000,0xf0f00000f0f0c0c0,0xf0f02020f0f02020,0xffff000022220000,0xffff000077770000,0xffff0000ffff8888,0xffffffff00000aaa,0xf000f000fcccfccc,0xffffaaaabbbbaaaa,0xaaaa,0xf0f0,0x88888888],[0xaaaa0000,0xfffff0f0ffff3030,0xccccccccffffcccc,0xffffcccc,0xa0a0ececa0a0ecec,0x8888080888880808,0xccccfcfcccccfcfc,0xaaaaaaaa0000aaaa,0xaaaaaaaa22222222,0xaaaaaaaa88888888,0xaaaaaaaaaaaa0000,0xc0c0f0f0c0c0f0f0,0xd0d0d0d0d0d0d0d0,0xf0f0c0c0f0f0c0c0,0xf0f0f0f0c0c0c0c0,0xffffffff22222222],[0xffffffff33330000,0xf0f0aaaaf0f0aaaa,0xf2f2aaaaf2f2aaaa,0xaaa02220aaa,0xc0c0c0c0c0c0c0c,0xf0f000008080000,0xf0f00000f0f0000,0x3f3fffff2a2aaaaa,0xc888c888c888c888,0xc8c88888c8c88888,0xcccc8888cccc8888,0xf0f0f000f0f0f000,0xccccc888ccccc888,0xcccccccc88888888,0xfffff333f888f000,0xcc007700ff00],[0x3330fff03330000,0xaeaeeeeeaeaeeeee,0x3c0cfccc3c0cfccc,0x4444444444444444,0x7444700074447000,0xffff0f0f88880a0a,0xfeeef222feeef222,0xfcccf000fcccfccc,0xffffffff00000ccc,0xffffffffa888a000,0xaaaa8080aaaa,0xf000f000f000fccc,0xcccc4c4ccccc,0xf0f00030f0f00030,0xcccc0000cccc4444,0x777000007770000],[0x888cccc0888cccc,0xc0c0ccc0c0c0ccc,0xccc0ccc00000ccc,0xccc0ccc0ccc0000,0xfff000003330000,0x3333c0c03333c0c0,0x3333f3f333330000,0x3333ffff2020a0a0,0x5777000057770000,0x5f5faaaa5f5faaaa,0x5f5f5f5f4c4c0000,0x7777aaaa7777aaaa,0x7777700077777000,0xffffffff8080cccc,0xffffffffc000cccc,0xffffcccc3333cccc],[0xcccc0000cccc4c4c,0xffffffff88880808,0xffffffffcccc8080,0xcccccccc00000ccc,0xf7770000f7770000,0xf777f000f777f000,0xfcccfccc0000fccc,0xfcccfcccf000fccc,0xffff000003330000,0xffff0000f3330000,0xffff0000ffff0ccc,0xffff0000fffffccc,0xffffa888ffffa888,0xfffff00033333000,0xfffff000f333f000,0xfffff000fffffccc],[0xfffff888fffff888,0xffffffff08880888,0xf0f000f0c0f000f0,0xf0f0fafa3030baba,0xf2f2f2f22222f2f2,0xfffff0f0ffff8080,0xaaa0aaa,0xccc0ccc,0x3030f0f0,0xc0c00000,0xcccc0c0c,0xcfcf0000,0xdddd0000,0xf0f03030,0x4c4c00004c4c,0xfffffffff0f03030],[0x8888a8a88888a8a8,0xf0f03030f0f0,0xf0f0ccccfcfc,0xff003300ff00,0xffff00003030,0xffff0000a0a0,0xffff0000c0c0,0xf555f55500000000,0x2020f0f02020f0f0,0x3000ff003000ff00,0x30303030ffff3030,0x88aa00aa88aa00aa,0xffffffff3300ff00,0x7070505070705050,0x7070f0f07070f0f0,0x7575000075750000],[0x7f7f00007f7f0000,0x8c8c0c0c8c8c0c0c,0x8f8f00008f8f0000,0xa0a0a0a0ecececec,0xa0a0a0a0ffffa0a0,0xc444c444c444c444,0xf0f0f0f03030f0f0,0xffffffff3030f0f0,0xffffffffcccc0c0c,0xcccccccc0000c0c0,0xcccccccc80808080,0xccccccccc0c00000,0xcccccccccccc0c0c,0xcfcfcfcfcfcf0000,0xd5d50000d5d50000,0xf0f00000fcfccccc],[0xffff000030300000,0xffff00005f5f0000,0xffff0000c0c00000,0xffff0000ffffa0a0,0xffff0f0fcccc0c0c,0xffff2a2affff2a2a,0xffff7070ffff7070,0xffff8080ffff8080,0xffff8a8affff8a8a,0xffffffff0000a0a0,0xffffffff80808080,0xffffffff8a8a8a8a,0xa0a0a0a0,0xa0a00000a0a0,0x2a2a2a2a2a2a2a2a,0x8080808080808080],[0x8a8a8a8a8a8a8a8a,0xa0a00000a0a00000,0xffff3030ffff3030,0xffffc0c0ffffc0c0,0xffffffff30303030,0xffffffffc0c0c0c0]]
def stop_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],[64,65,66,67,289,68,69,287,291,70,71,72,73,299,323,375],[74,75,76,298,301,380,77,78,302,360,79,80,81,296,290,344],[363,381,82,297,294,391,358,337,310,83,431,84,300,306,356,309],[311,313,324,326,327,377,340,350,352,353,355,373,374,441,85,452],[86,87,88,305,293,295,307,388,346,389,312,322,89,372,378,359],[349,90,432,438,474,91,92,288,303,292,386,361,362,318,370,371],[325,329,331,336,342,390,334,393,382,521,436,654,93,94,95,96],[97,304,345,308,366,376,316,320,333,343,338,392,351,397,367,394],[98,99,100,522,413,424,429,433,473,472,487,530,101,102,103,104],[396,387,319,379,332,335,347,341,354,330,383,384,314,416,572,444],[453,520,523,513,539,105,407,415,417,446,423,450,454,467,471,475],[476,505,490,531,574,106,385,328,317,398,368,357,321,107,524,570],[108,408,109,536,406,537,410,411,582,425,426]]
def stop_d_3 : List (List Nat) := decS stop_W 2 [0x92b64d4192b099c4,1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 2 = stop_d_3.length := by decide +kernel
def stop_d_4 : List (List Nat) := decS stop_W 20 [0x99c5193099c01d5,0x9c52198099c52b67,0x9193099c50a19309,0x9a7d506464d6c53,0x4d502b6764d52019,0xa01980953901936,0x19809572d0198095,0x95ba019809520d0,0xb0192b09520198dd,0x7d095fb0197c095f,0x520199dd0952019b,0x9c9198152198150d,3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 6 [0xc0f0ec5fc0fc0feb]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 20 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := decS stop_W 32 [0x9c01d620198099a6,0xb03412d01d619341,0x996fb01930901d6f,0xd034add6fb019309,0x9602b64db5963960,0x19809596390646c5,0x3d63960d03459620,0x34c7d63960d0347,0x623670911d6bad7d,0x16cdb6ba3670911d,0xc6082d641a9c6064,0x94b919c62194e919,0x419c62198419c621,0x201980912d60a193,0x8097b62019809ac6,0x3960d041bdd62019,0x9189621d20191896,0x6286150d3c6a9201,0x1ddd63960d041cdd,0xb064096c63960d04,0x7d6c6bb0641a6c6f,3737166]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 20) (nx := stop_x_4) (decHints stop_P 30 [0xc80df23bc0f3bc0f,0xe222f13fc80dfcb,0x32f90fcbc80df74b,0x4fcb21f81f82fd5f,0xc80dfe5fc80df228,819423]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := decS stop_W 32 [0x1a74d620641a74d6,0x6201941a7d6bb064,0x67192d62198109d9,0x12a620197c12a628,0x20198098a62019ca,0xd61aa62c987170d6,0xd602b64122d620f7,0x194146d6201941ed,0x9eb621981096a620,0x1956d1096019810,0x8109639019810962,0x627919810962c919,0x2b10962019a1d109,0x6390192b10962019,0x9ca109620197c109,0x6201983de9096201,0xd08670960a086709,0x67096ba086709620,0x6fb07c67096fb02b,0x8d096ba31d36709,131480]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 20) (nx := stop_x_4) (decHints stop_P 19 [0x3f23feb67f84f94f,0x81f22fd1f91f91f2,0xcbc5f91f92feb21f,36127]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := decS stop_W 32 [0xd8096201983d8096,0xa2d198096201918,0x80962b2d01980962,0x28d193096fb2019,0x96390a2d1930962,0xd0193096232d0193,0x960a2019309639b2,0x19309672d201930,0x95b1d20193096ba2,0x2d01930950a01930,0x193096ba01930957,0xa9fb0193096fb390,0x150d6bb60d0341a6,0xd627984150d62867,0x198fdd1620193150,0x6716201980ed1620,0x1620f7d671639c98,0x2c9198716279fc87,0x81ed16201971d716,0x16279fc89b162019,0x20fc2ed9b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 20) (nx := stop_x_4) (decHints stop_P 39 [0xecc270df90f94f88,0xc822f8270df3b3b0,0x2f8270df3b3b32fc,0x821f8270df3b3b88,0x2d1fd0f91fa4f8cc,0x8723f84f84f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := decS stop_W 18 [0x84ed16201983ed16,0x1639038d64162019,0x2d01984160a01984,0x9841620d01984167,0x416390198416ba01,0x62c91984162ab198,0x197c416390192b41,0x416395ed03416fb0,0x93d193162019b7d,0x934639c901931639,0xb2d019346390a2d1,57]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 20) (nx := stop_x_4) (decHints stop_P 14 [0xd1fa21f81f82f22f,0x4423f3bcb3bd5f4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ stop_d_5_1) ++ stop_d_5_2) ++ stop_d_5_3)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) stop_l_5_2) stop_l_5_3)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 114 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := decS stop_W 32 [0x84d720310b4984d7,0x867099a7203610b,0x419a720193099a62,0x720198415a720198,0x2d01d7203415c01d,0x19312a01d7203411,0xd72019310901d720,0x12a997fb01934101,0x2019310999720193,0x715c7fb019341997,0x720198415c7bc203,0x19315c7bc203415c,0x903b34d0d597a920,0xb597390364db5973,0x5346c5970532b4d,0x5972036494d59739,0x193095962086709,0x6459620198415972,0x973902b645963908,0xd0d73d73903b3645,0x3b36473d73903b34,0x2086441d6390]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 140 [0xbbb83b4b3b4b3b4b,0xcc3b3bc0f4beb3b4,0xcc3b3bcc3b3bcc3b,0x77abba2fc0f8c0f8,0x2f3b32f3bcc90fcc,0xbd0f3bccc5f790f3,0xb3b7bb884b74d0f3,0xfc70df843a0dfbb4,0xe0df92f8cb94f894,0xba4f42fce0df49fb,0x1f3bcc3b3b33f1e3,0x8270df3e3bc61dfe,0xf5fbc0dfcccc8a4f,0xdfc70df0e8a4f5d,0xdf1e8443e8cb8de,0x43e8cb2e8c70dfc7,0xdf8892fc70df884,0xf3b22f3a0df94fc7,0xdf3b82f42cb8c70d,0x1e8224e8c70]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 32 [0xed7ba031d364c7d7,0x11d29739a4d03416,0x6b4d10b297ba3641,0x1297286416a29720,0xba086412972da864,0x6412973908641297,0x231d36412973902b,0x1297ba31d3641297,0x9201931297201984,0xd7390341d0d48d7a,0x1ad0d703b341dbd0,0x458d1d0d7bb03b34,0x7203640911d73903,0x111d7ba03640911d,0xba3647111d723647,0xcdb7031d364111d7,0x2b64109db7053416,0x641db702b641db60,0x7bb03641a9c703b3,0x912d605382d41a9c,0x1984112d7201930,0x7ed7bc2034112d72,33657665]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 103 [0x3b3bcb48cb3b81f4,0xbbbb88a7bbf0e84b,0xa0df3b3a0df24b3b,0x482c3b21f23bcb43,0x7744b13f21f4b13f,0xeb8b8bacbebcb91f,0x2e7eb87370df77eb,0x491f0e71e1b94f1b,0xf1b8d1f1b0d81b27,0xf3b3bb2fcc2e3bd1,0x270df3e3bd61df06,0xf5d69fbb59f8b4f8,0x8b3bbba25d7b4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := decS stop_W 32 [0x71c2d7208671c2d7,0x72086709ac73a203,0x67097b72019841ac,0xb63a2037097b7208,0x198417b720193097,0x1d62061d2dc1d620,0x530968d62061b1c,0xd89620671c4d60a,0x68ed1aa89720717,0xd896fb2061aa8972,0x206416a8972061d4,0xe91896206478d896,0x72083d6718972019,0x671897fb2067189,0x97a92067189721d2,0x19718963a206718,0x9b18962068c18962,0x18972061b1896206,0x60a064189620da64,0x64189688d064189,525]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 202 [0x4f87f77f4b1b4bcb,0x3b3b43fd4f87f5dc,0x16f3b3bb2f43bcc4,0x43f8270df3e3b97f,0xdf1e743f5de4feb8,0x8b4b44a0e5755ee0,0xb0ea3b3b770e5885,0x2cbbaa77abb770e3,0x7cbf9b778aacbabb,0xa9b81e70e9bbd89b,0xea779ba779ba5577,0x7faa53fbbabba2c2,0xf4f7a7753f9bbb7a,0x4fbbabba2c2ea577,0xe79ba8dca8770eaf,0x7bbdc779b6eabba1,0x9ba8cb779baa7557,0x79b9b889beb5577a,0x51e79ba779ba551e,0x779b9b88779beb5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := decS stop_W 32 [0x641896ba0641896,0x1896201984189739,0x9620da6189620194,0x67198d62000d618,0x93c7286109d93c72,0x36150d3c7208610,0x15b73a20180d5b62,0x19e915b63a207e9,0x715b73a208715b72,0xa92019315b7bc203,0x1096c720641096c7,0xbb05341a6c739064,0x16c6390534e7d6c7,0x205341a74d739064,0x9d97bb05341a74d7,0x7984109d97286710,0xdd9720193109d972,0x84142dd972864150,0x72798410d1d97279,0xd841d962c98641d9,0x219841d962a3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 209 [0xe782c88778eb5577,0x784c77a8778eb551,0xeabbbbabb8778a7,0xbba2ca30fbb0eabb,0xbdc75afe0dfbb0ea,0xbb8cb8333e7bb4cb,0x9b9b338e7bb4c788,0xfcbbb9b779b8bbbb,0xf25f3b15feb63f05,0x50e7cb770e878763,0x78a80ea77aacb787,0x7eb1bbb5371b750e,0x28bb7fcbaebb7fcb,0xeb26f4c26f84dbf8,0x7787cc0df7eb1e7a,0x2791f3e7cb792f4c,0x5fcb36fc7f8b279f,0xbcc25fcb78bb46f0,0xcb8cb46f63f05fa3,0xbbb88bb9b9b778cb,0x9bbb9c05f78bb7ab,2203]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := decS stop_W 32 [0x166d739790341d97,0x20367192d7279034,0x4192d720864192d7,0x19341a8d720a1d6,0x12a72019341b3d72,0x20ca6712a7207c67,0x9812a620198712a7,0xa7a92019312a7201,0x19312a7bc2019312,0xa620867098a76920,0x198418a720193098,0xd7208710970d720,0x1931b8d62c903717,0x16b72c958716b720,0x20310b49720571d7,0x97a920310b497e4d,0x1eb49639034122d4,0x70a203709497c937,0x9496b1d20370949,0x203f4d094960a037,0x3714972c93871497,132893]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 106 [0xb31f7a331f3b1e74,0x5dba5dba9bdb39b9,0x15f9c8889f56f73f,0x873f3b89c0e80e9c,0xf856fcc3b8ddcc3b,0xc3b3b2b2b83f0f0d,0xdf2e3b52f3bcc3bc,0xbbc0df9ca83fa270,0x3b93fcb15f2c83fb,0x93f2ebb6d3b3b93f,0xb8ba3ba3b3b8b39c,0xe3b83b53b0e6c0e3,0xb8b3b83bb90df6c5,0x9c93f3b3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := decS stop_W 32 [0x7149720c3d371497,0x6206e910b639c903,0xe0d10b6206b4d10b,0x610b6208610b6203,0x7e4d203610b7208b,0x19310b6a9203610b,0x2d7390364122d720,0x3641c8d70532b412,0x1d7ba03641c8d720,0x934151d72064e915,0x81d7206719ed6201,0x7904180d72c90371,0x63a279041d8d73a2,0x647146d720671d4d,0xed72019841aed720,0x41eb6a720193109b,0x6a728671096a7086,0x86416a720193109,0x9eb708641ad3d639,0x193109eb6086710,0xc93671eb6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 159 [0xb0e30ebb9b9b3b3b,0x8bb33bbbb9b9b88b,0x9b334b9bbb9b2b2b,0xbb9b9b33bb0e9bbb,0x33bb3bb6d3b3b39b,0xb66feb66f7eb0ebb,0xbba59b0bcc4eb24d,0x1ebbcbcb3a3bb775,0xcb5cb53bbbbb7788,0xbb881ebba833bd9b,0x15f776fa7dbdc0df,0x99f9b88b3b2bcc88,0xe0f88cb99f3b2bcc,0x4beb1e8222e8e0f8,0xbcc0e3bcc3bccd7f,0x3b8bad7facc3bcc3,0x8ba0e3baa3ba3b8b,10]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := decS stop_W 32 [0x7109720196e91097,0x72c9867109739086,0xd671097279867109,0x97202b67109720a1,0xc6710973902b6710,0x9720ca671097207,0x869b10972019871,0x1097279869b10972,0x198410973a2039b,0x1097260d03410972,0x56d610973960d034,0x2090d8610972090d,0x9810962019861097,0x962790fa81097201,0x90d31097279fa810,0x279090d310972019,0x10972093d1931097,0x9019310972c90193,0x973920193109727,0x1931097a9201931,0x97bc2019310973a2,0x692019310]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 159 [0xfa9f41fcbdde7fcb,0x2f9ba3f9b86f4b41,0x351dfb9febf7f9bc,0xdf1bebb3fb9f1beb,0x5fa1f96febc9fc51,0x15f9beb8a83fc3f3,0xfbb08fc2f9b62f9b,0x4cc3cc1b8a9c5da6,0xd43f18f15f38b6f3,0x9f86f9c9c05fc2fd,0xe3f87fd3fd7fa9f9,0xfc0ff3fa4fd9fb4f,0x8cb7bb88c2faa8b6,0x78bb0e8778815f0e,0x2e8cb8cb0e8cb80e,0x2b33ab6f3bcc8c2f,0xbfadd8b2bcc3b28f,0xccaf7f86f2bcc3be,0xc3b38fccaddc2f3b,0x3bccfbfa351df2bc,0xcadd3bcc3bccac9f,177664956]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := decS stop_W 32 [0xd310973901931096,0x32d03670973905e8,0x670970a203670972,0xb1d20367097ba203,0x3670960a0367096,0x70970a05387097ba,0xa053ea09620d0538,0x8640960a08640960,0x97ba086409620d0,0xa6405d6ba031d364,0x1a7bb208641a720c,0x9208641a7cc20864,0xd641a6bb08641a66,0x6bb082d641a62082,0x3b3641a720ca641a,0x7bbced05341a7bb0,0x64150d720367150d,0xd7279034150d7208,0x341f8d7208671d1,0x5d720867115d7bc2,34105106]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 217 [0x3b3bebf3b28f3b3b,0xb38f3b45f3b0cfcc,0xbab3faa9fa270df3,0x16f6c6ce1f3bb2fe,0x2c1e3b446c52f21f,0x3b82c3b3bc61df3b,0x44d80df6c842f50e,0xc3b3b97f3b2c1e3b,0x5f86c8d4f50e3b82,0x4b884477f42f13f5,0xe844842f7e83b3b8,0xe8cbcb1e822877f9,0xf20c441e8448d4f5,0x1b0c1b844ec0df55,0x79f0de0f8833551b,0xe0f884c80d1e8e0f,0xb88c7f0d1e8221e8,0xb0d85335585851b1,0x1b1b881b1b8b585b,0x8dbf0d8522558558,0x833550d50c5d1f55,0x80d3b171df1b21b8,0x6f7a2eb36f25f3b2,0x9b29b8b46f46f8b3,155]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := decS stop_W 32 [0x67e91720fc67e917,0x172c9067e9172dc0,0xe2d4e9162c9064e9,0x17201983d4e91720,0x94e91720a2d194e9,0xb20194e9172b2d01,0x91721d20194e917f,0x194e917a920194e,0x17bc20194e9173a2,0x9b09d176920194e9,0x62c9067b9173a204,0xd194b9172c967b91,0x2b2d0194b91720a2,0x4b917fb20194b917,0xc20194b917a92019,0xd176920194b917b,0x9037e0d172dc037e,0x647170a08647172c,0x17ba086471720d08,0x2ab8647173908647,0x2b647172c9864717,912]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 117 [0x820e88b1e83cb88b,0x9ca88a9c8e7f83ea,0xfbb9cae9fa89ca88,0xdff4ffc0df53fd5,0xc76f6bececa85dfc,0xa80ea3b8b3b88b5d,0x8a2ba8a2ba8a0e3b,0xb8a8a58a67fbb2ba,0xf9beb77f5f42f3b2,0x4fd4f9beb77c4f77,0x77a6f8cb2c6b76be,0x6f81ba08faa2faeb,0x66f1beb71bc]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := decS stop_W 32 [0x364717fb07c64717,0x1720619d716ba31d,0x72c98671620fc867,0x9d3671639c903671,0x387172071d671622,0x17279fa871639c95,0x90fc37172019fc37,0x7172093d19371727,0xc019371720ded193,0x6d162c901937172d,0xca648c172093d37,0x49b173a20849b172,0x7279fa89b16bc203,0xc61b172790fc39b1,0x72790fa31b172034,0x6d4162790fa386d1,0x2019808d41720199,0x3641739c9086417,0x7ba39d036417239d,0x9d641639a4d03641,516]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 164 [0x5f1b48fc51df0d1b,0xa3f8b33882c2c3b5,0xb9b893f35f4b4b9b,0x41f3bebf3baa31f9,0x4ba0e3baa3ba3b4b,0xb339b89c89fa9b3b,0x77889cbb778841f3,0xba3f2b8b3b889cbb,0x3b32b4b2b8b3b3b8,0x1ea1b1b3b3b35f8b,0x1bacbaacbcba3b3b,0x884b5dc6b6beb71b,0x889cbb77889cbb77,0xb82e3b5757d6f62f,0x82c9ca1fc3f8bb8b,0xdb40b0bacb41fcb8,0xb81df246b444b242,0xdbdb331e5eb73b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := decS stop_W 32 [0x84c416279835d416,0x162e3d0a6d416279,0x790fc841720e2d84,0x3d8417279fc84162,0x201918d841720198,0x9841720a2d198417,0xfb201984172b2d01,0x198417a920198417,0x17cc201984173a20,0x20198417bc201984,0x841627919841669,0x41620198b4162e3d,0x20197c416201930d,0xca416a920197c417,0x7692019ca4172019,0x2d3417390538d341,0x6920e2d3417a920e,0x9341720eed193417,0x28d1934172093d1,0x934172ab01934172,2305281]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 161 [0xb6b6b0e8cb1e9b88,0xb6b6b9b9b6b6b9b9,0x6b87878879c779b9,0x8cb8bb88a3f881ea,0xf18fbb1e862f6b6b,0xe3f9c14fd3f89c04,0x9ca1fd9f8bb9cf9f,0xbb1cfbb9c0aff3f8,0xec0b6becbbf4f84f,0x86b6b9cc2fececbb,0xa8787889c72e8bb8,0xb1e3babbabb1ea2c,0x5d48f73fc9fabb8b,0x6f96fa8bb82ebbaa,0xa0dbbfaabb8bbaa5,0x3fabb8baabb8ba0d,0xba2f5abb8b2ba2b3,0xabb22ba2bb2fab]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := decS stop_W 32 [0x1934172c90193417,0x70a20193417fed20,0x19341740d2019341,0x7ba2019341772d20,0x193417b6d2019341,0xb1d2019341791d20,0x93417a0d20193417,0xfd2019341739201,0x9341761d20193417,0x9d2019341759d201,0x3416f2d201934176,0x672d01934160a019,0xd0193416ba019341,0x93417390193416a0,0x79079d3417a9fb01,0x3417279089d34172,0xd031d34173905e8d,0x3960d03b3417bad7,0x416fbe3d000d3417,0x3960d03416260d03,0x19317a920fa19317,11084976]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 183 [0xccc4e1f5abb08f2a,0xfa5a5a416f206f5c,0xb4a3babb2cc22b52,0xabb5bbabb4abb2ab,0x61df3b3babb5abb5,0x5f844470df41e3bc,0xd61df3b3b23fcc8f,0x69f822470df21e3b,0xdf41e3b97f3b3b8,0x3b3b8cc8e4f84447,0xb2a3ba1e3bbb3bbb,0xdf3b3babbabba22b,0xba1e3b091df3bf81,0x6fa44470df43baa3,0xb48fbb5fbfac6faa,0x781f1b2b577573bb,0x3b51af782f1b454b,0xb3373bb76d76b03b,0x7d2f7e5f1b22f1bb,0x1b1b1af4474b31df,45857717]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := decS stop_W 1 [0x39790fa316]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 114) (nx := stop_x_5) (decHints stop_P 19 [0x7081e70e3b1b3b1b,0x1b1b3e3b1b1b800]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((((((((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4) ++ stop_d_6_5) ++ stop_d_6_6) ++ stop_d_6_7) ++ stop_d_6_8) ++ stop_d_6_9) ++ stop_d_6_10) ++ stop_d_6_11) ++ stop_d_6_12)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6) stop_l_6_7) stop_l_6_8) stop_l_6_9) stop_l_6_10) stop_l_6_11) stop_l_6_12)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 385 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := decS stop_W 32 [0x99d72034c64103d8,0x64129f3d82064189,0x2036410d1f3d8203,0xb84d82790341f3d7,0x5310b84d72053710,0x99a720864599a720,0x3709499a7206418,0x99a820367099a72,0x53ea099a7205387,0x719a820864099a72,0x720193419a720864,0x310b2c72c903649a,0x5a720193412c7205,0x641295a82036441d,0x5a620641895a7208,0x90341d95a8206189,0x15a720864715a827,0x790fa315a7201934,0x9d820364129a9d82,0x9597a82034c641a,0x371492a7a820537,0x20537098a7a82]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 646 [0xf86b552df3bd70df,0x87758fcb77a75ab0,0xb79b79779cba7fbf,0x9ba7a779ba551e79,0xb56b8b76b0d0df77,0x76b1b0b1e6b992b2,0xb1e6b570e6b76b6b,0x508b5c0f538b8b04,0x2bbb59b500554b8b,0xe533558b9b532b33,0xb80b5c5f0c554b1,0x8cbebeb8cb0e80b8,0x80b880b2eeb1e8cb,0x87a7cb7ebeb88448,0x77cb79b79779a787,0xb77880b0b0077cb8,0x2c0337782c78778c,0x2c083b006c006c00,0x2c4333e04b0e01b,0x4042c46c006c03b4,0x32f3b2c1e04b003b,0x8b890f1e082c3b3b,0xcb48890f4b08beb0,0xe84bfbfbcb88cb48,0xb80b80b880084b0,0xb88cb8cb88eb88eb,0x80b84b8cb88ebebc,0xeb8844890f1e80b8,0xf90f8ebeb7eb7eb,0x2b2b0e3b2c0b76bd,0xbb3bcc3b83ba3b3b,0x3b3b5d3bbb3bcc3b,0xe3bcc3bcc3b3b32f,0x844470df43b3bec1,0x4b0e08b2448d0f,0xb84b3b3b220448b4,0x58b08b50b0b2288,0xb2b50e352bbb59b5,0xa2c3b0e5bb558b52,0xa5dabba6bbb4ea3b,0xa55bb5abbabbaa2c,0x1b1e3b01b2002abb,0xb2e08b1b8b1b81b8,0xb70b784c2e01b003,0x997bda0b7873f9b0,0x79b79779a787cb7a,0xbaa70b0b331e789f,0x1e7bdadca1e7a4cc,0xe769fbe79790e7a,0xadca7373774cacba,0x4ccb4c1e73d2e7dc,0xe71b3bb2afde7cb,0x76be5fbb3af0b70b,0x2ba3ba2c3ba0b70b,0x72dfabbaa72df2ea,0x2ba1e2ba2b2bbbad,0xae5fa33dd30e2baa,0x1bbb1b2b6b993b3b,0x736b6b776b1e2bbb,0xb2b2b1b3e2b6b33,0xb740f4b1b2b9b8ba,0xb540f4b4b80b40f1,0x6c58b1f0df4b40f1,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 32 [0xb7a72037109497a8,0x1934101d7205310,0x99982790341b9d72,0xb912999820364095,0x3a03641299982064,0x15b9972064189997,0x371492a9983a034,0xa9982036712a9982,0x7098a99820341498,0x82036418a9982053,0xd99720371094999,0x534c6d997206418,0x99820534104d9982,0x3641a99720367109,0x982036410d199820,0xc641998203648c19,0x9820193419972034,0x3419972790fa3419,0x90fa34145d83a790,0xd73a79034145d727,0x864114d720864114,0xc73a2034114d7279,33777429]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 573 [0x8b0dc5dc51d0df1b,0xb59b52b332b8b505,0xb559b0e5bb0c0e54,0xba2b2ba3bbbcc3b9,0xdbbbb2b2b1ebbaab,0xd82f92fbba4f22f5,0xb55bb594fbb6dbb5,0xbbbec0ebb1b1b0eb,0xbbb1bbb1b992b2bb,0x6b76b3e2b6b1b2b2,0x6b1b2b2b6b33736b,0xb8b1b1b51b246b1b,0xb4b6b2b68f52cf70,0x10e787cb717dc170,0x551e7cb79779a117,0x9b3e7bbbb4c70b0b,0xb6b990e1b2b2b1b7,0xb456b6b1b1b2b2b6,0xb51b1b0b0b4b4b46,0x6b76b6b5bb6b6b76,0x1b8b381f34b34b0e,0x8bb90df6b1bbb00,0xb1b70bbb241b435,0xdf1b06c04bd80df,0xcf11787cb71991b9,0xbbb4c77cb797792,0xcfbb774c7bb2e70b,0x14c24ccb27bb1e72,0xb3b223bcb11cb2c1,0x4c4c2f0df0e4ccbc,0xeb01b8b2cbbb4ccb,0x21fd80df406c04b0,0x2b5bb2b5335258b2,0xbb50c0e58b50d115,0x8b2b5bb550ebb2e5,0xdfa04341b50b2b6b,0x6b8b2b2b4b0b7d80,0x2ba3bbbcc3b40b2b,0xb2b2bbbbbaabba2b,0x5d13f81f21f5d1eb,0xbec5ebb44bb46dbb,0x99bb5776b2b1b2b1,0xb6b71b1b2b2b2e6b,0x6b44746b6b76b4bb,0x772b1b2b1b0b0b2e,0xb1b2b2b1e6b99bb5,0x70e6b76b4bbb6b71,0x89b8119b89b5e6b5,0xb0b9b9b3f0df9b9b,0x1e9b880b0b9b0e79,0xcb89b229b88cb9b8,0xf89b89b89b80e9b8,0xb9bc90df9b9bf52d,0x886b6b9b0e79b6b9,0xe9b1e8cb9b81e9b,0xb1b3b443b3b41e3b,0xb0b3b3b0b0b3b3b0,0xe3b1b1b3b1b0e3b0,0xb3b1bcb221b88cb0,0x2baa2ba5b2b2b003,0x2b4ba0e2baa2ba2b,2715]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 32 [0x9b15c720193715c7,0x5c72086415c72036,0x8b6415c72798641,0x415c72034c415c72,0x73a203415c720193,0x71b0d72037149b0d,0xd7208641b0d72036,0x34f9597208b641b0,0x7390534db5973905,0x41d9598206418959,0x9728641d95972086,0x4d6d597203709495,0x97203646a5972053,0x67095972053494d5,0x9820538709598203,0xa09597a920537095,0x20531b095972053e,0x4095982086409597,0x534e6d597692036,0x91597208644a5972,0x20864715982064e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 766 [0x2ca1e2baa0e2b2ca,0x4bbbaa67f1e2b1ea,0x2b3b3bbb91fabbaa,0x2ba2b2baa2badb2b,0x9ba9b2b4ba0e2baa,0xb9bbc9bbb9b8ebeb,0xbc4d0b770b9b9b89,0xc9b4b9b9b89b9baa,0x9b89bcb9baa4b4bb,0x89b9b062dfbc9bbb,0x9bbc4d6b776b9b9b,0x8acba0e9bbc9b89b,0xb77a9ba5baabc0ea,0xb4b4ba4baa9b4eac,0xb10f1eadb0e2baa9,0xb4b4ba4baa2ba3e2,0xd0ea2ba3ba2c3ba9,0x82dfa2e2bdd0ea2,0x2ba2b2ba2b2baeca,0xfaa4bddaa2b2ba0e,0xb4b3b3b94fd5fad1,0x4b0b2b2b444b4b42,0x2b0b0b4b4b0b0b4b,0x4bdc0e4b0e2b4b2b,0x4b01ba0e02b2b1e,0xe03b4a3e04ba3b1e,0x1e0aa3ba04b009b1,0x5b9b85b89b89ba9b,0xb0b9b9b570df9b9b,0xbaa84b0b0b9b0e79,0x89aa80ea89b229b9,0xba0e7aa9baebaa9a,0xa9b229b0ea84bcbc,0xc8000e8cb0e84242,0x1b1b4c883b443b84,0xb1b42420e84c884c,0xb4c884c2c440e4b1,0xdff1f4b1b1b3b443,0x4b6b4f4b23f4b4b0,0x9bebaeb0e19ba0e6,0xb89a7fa9b0e19ba8,0xdcb9b7a1f71e9b99,0x9b889beb0080e9b3,0xb4c89b9b8dc9b89b,0xb8eb46b7cbc90dfc,0xb885b3e8cb80e9bc,0xb6b6b80e786bcb85,0xcbcb0e8eb0e9bebe,0x6c04af2c0339b9b8,0x83b1e0bb1df24f0,0xbeb0e6eb9b6c6c5e,0x60eeb6622fbfb4ce,0x8b1e23ba0fbb26eb,0x3b01b1b22884422,0x6550e8b4b8bb221e,0x8b22cb8bfbfb8b3e,0x3368b68b8b43f0e6,0xdf06c1e03be2f2c0,0xc1e04400502df202,0x1e082c3b3b53f3b2,0x2d0df78f6c6c8d2f,0x6c0558bd2f702df,0xf4c8cb2e82c8118b,0x84b3e8fbfb88e6,0x4b3e64b0e58b5588,0xc000c0e68b8bfbfb,0x1e811880e18660c2,0x88f4c8cb85b0df0d,0x63f4c8bb0e8cb2e8,0x41b51e8448d2f3e8,0xb1e80d02c43f21b4,0xb88662288fbfb888,0x9b5b0df0e9b8db89,0xb884c9b89b9b881e,0xfcb0e89b9b89b449,0x8cb89889a11a4a0d,0xb2e8cb8cbcb80e78,0x2e80e4cb9b9b8cbc,0x832df3d0df19b49f,0xbeb88f4fd2fcb87c,9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 32 [0x4159713d08641597,0x727986415970a086,0xa641597208b64159,0x9720da364159820c,0x2036459720193415,0x59661d2036459739,0x3905384597390364,0x34597390532b4597,0x3903b534597203b5,0x473d720c9d534597,0x3b53473d7203b53,0xd72024d5341fd739,0xd9d41d720534f941,0x20da36441d720534,0x38441d72036441d6,0x298203641e9d7205,0x3417b2982086417b,0x7208641d92983a20,0x41d929828641d929,0x3641b3d298208b6,0xd2982037170d2972,0x205310bf9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 816 [0x6b9b86b89b89b89b,0xb0e9b887cb9b2eeb,0x89b449b88cb9bebe,0x89b89b89bebeb8cb,0x9b4f0df9b9b79b87,0xc9b81e9b880bcb0e,0xb80e9b89b449b884,0xbf52df89b5b89b89,0xe9beb5b9b9b5b9b9,0x6b9b0e79b6b5b5b0,0xcb9bebeb0e9b886b,0x9b89a11a81e9b1e8,0x1e9b119baebaeb19,0x81e9b88cbcb9b0e7,0x9beb9b449b88cb9b,0x1b1b9052df559b1b,0xb0b0b9b9b0eeb0b9,0xd0b0b9b1e1b0bebe,0xe1bebeb9b1b9b1b0,0x1b76deb9b449bcb0,0x3b2b2b0e3b248b1b,0xb272df83b3b2da0e,0x3bcc3b2b3bc72df2,0x3b3bf82df182df3b,0x80e3b53f3b3b5dec,0xe3b50fbb0e3bbb3b,0xcc8f4f844470df40,0x224220e40e23bcc,0xc43b3b3e4004003b,0x1b34f1b841b1b484,0x3b241bbb41b1b41b,0x40040e00e42440e2,0x34f1b81b484c3b0e,0x23b4e20e41b41b1b,0xae03b1e03e20e46e,0xaf2e863f85e3b2e4,0x1b1bb31df881b1b1,0xe8cb85f0df4c823f,0xc883b443b84c0800,0x84c1e863f884c664,0x66484880e60e8282,0x887f4c4b4c3b443b,0xf680e61b81af1b86,0xbbb4bbb0e4b3e6b4,0xb0e20e6bb4bcbcb4,0xb42cf1f3e64b0e64,0x31df780df780df44,0xf1f43b84c84cf1fb,0x1e64b6643b84f3b4,0xb2ccbcb0e60b664b,0xfb1e622661ecb4bb,0xc4cbbbb4b2c6c0e6,0xe6bb0e20e6bbbb4,0x2c02cf1f0e6466bb,0x23b84c84cf1fdbf0,0x7b6623bb7f3b2f1f,0x2ce0f6fb667b1e6,0xb7bcbbbbb2c2c02c,0x25e623b23bcbcb8c,0x23b87b8000e7b626,0xb7b888b660e7b3b2,0x8b002e8b62627b87,0x7b67b7b63b223b0e,0x1b1bbb4c8b4c8b66,0xb08b00e8bbb0e8b4,0x4c88b8b3bbb3b1e8,0xb8b008b1b1bbbbb8,0xce03b1e004fe21b1,0x1b2e826f85e3b0e2,0xe82828b1b1b8b81b,0x883b223b7b7b0801,0x7b0e826f888b668b,0xb330b241b422087b,0xb9dbdb95b3b3b5b0,0xb0b03300b1b441,0x3e03b001b1b01b0e,0x6f88cb89bcb9b84c,0x41b95b3b41b3b4b5,0x80e9bbbbb130e84b,0xcbc5bbbbb8cbcb0e,0xb9b116b776b885bb,0xbbc1385b89b9b119,0x136b1b76b2b1b2b0,0xaa5b2b2b3b3b2b2b,0xbb2b2b0ea2ba2e2b,0x31bb13131a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 32 [0x9298203ea134d297,0x34149298a9203714,0x9720861aa297a920,0xd10b298208b61aa2,0x203610b2972053b4,0x5d2972037181d297,0x253716a297203715,0x6a2972036416a298,0x2538416a29823641,0x5d29720864109298,0x2067e91297203646,0xb912972064e91297,0xd2064b912982067,0x297692064b912984,0x864712982037e0d1,0x2972034c67129820,0x208b671297208671,0x71298a9203671298,0x20193712973a2036,0x712972023d371297,0x1d2053712982da53,0xa0d053712972]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 433 [0xaa92b95b92b8aa6d,0x1b2baa2b0ea4b8a9,0x4f19ba31b36b6c1b,0xb9b9b7e19bbb89b4,0x19b4b9b11bb9b334,0x33a6e19bbb89b5af,0x2b09b4b03305f0e1,0xb9b335af19b2e11e,0xb19b3e305f14b9b4,0xb332b2b5b2b2b3b3,0x2b5b2b2b002b2ba2,0x7b3e02b2b02b332b,0xb33bb800aa00a330,0xbaa0a2200a31fa08,0x31f08b12e03b3308,0x9b180f8cb8ebcb9b,0x3b0a20024b83f31f,0xb1ba0077aa8aa71e,0x12caa9b2e0a004b1,0xe1a0e3a1e1abb3e,0xdb118acba11aabba,0x1acb77a119a9c91a,0x1000e1aa1e1a0e3a,0xe1a332b2bdb33a1e,0x3d330e2ba1e1a330,0xb0b570b2cf0b5a7,0x2b2b8a3a51aad353,0x2baa2b2b332b2b5b,0x11aa0e1bce9f112b,0xb114b9b31bb6da2b,0xe1abbbb2e19bbbd,0xbb0e14ba11bb9b33,0xb19b330e10ea1e1a,0x2ca4b5b1bbdc76f1,0x2ca2b2ba2baa0e2b,0x33bb3a76f1e2b1ea,0x2b5b2b2b3b3babba,0xb1e58baa0e2b332b,0x21e061ea33aa8b8,0xa00a007b0a0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 32 [0x8c12973905371297,0x9720369b12972036,0xfd64129820361b12,0x82084c6412982032,0x41298208b4c64129,0x27986412973a2086,0x12973a208b641298,0xad6412972030d64,0x129720ca64129720,0xad3641298201ad64,0x9720da3641298202,0x36412982da36412,0x891d203641298ba2,0x6412983920364129,0xad203641298a9203,0x129775d036412973,0xd036412980a0364,0x297ba036412973a4,0xab36412973903641,0x412982c936412972,0x90538412982da538,0x390532b412983]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 592 [0x7b0a6c7b0041e0,0xb32db2320a20a00a,0x30030e04b00aa3b3,0x2bdb2b33b3ba9b00,0xa2ba2b2baa0e2ba3,0x9b2b4ba2b32b2b3a,0x52df31bdb1b34baa,0x530ea1b1ba550ea5,0xb2b1ba1ba9b5535,0xbbb3140f1b740f5b,0xbc1319b9b885b9b9,0x784b5b31a889aabb,0x89bcb9b56b776b0b,0xb062dfbc9b5bbb9b,0x9b15b9b9b5b5b9b9,0xc4d6b776b5b5b19b,0x4b90e9bbc9b119bb,0xb20025cb77acb75b,0x19b19b1993b3b909,0xe09b00eb77eb0019,0x3b3b90a200211330,0xb77a00191adba199,0xbeb9b11330e0a00c,0xb99bb0f9bb9b4be,0xb0b550b0b19b19b1,0x1339b559baa0b1b1,0x9ab0f9aa4b1b1ba1,0x1b1ba55191adba19,0xcb811339b550eacb,0xa73fa36d04b576d0,0x33aa8b8b1b1b552e,0x1b1ba41b1b476b55,0x76b9bcbf18bb52df,0xb18b2b1b2b0b6b1b,0xf6c44a41b1b47eb2,0x31b30b7c1b77c1b0,0xb740f4b1b1b0fadc,0xa8aa71e3b0a20026,0xa004b1b1ba0077a,0x1e3b09b2442a9b2e,0x9b00779beb8eb9b7,0x9b9b2e09b1e04b44,0x1ba0b73d4b1b9b4b,0xb3b3b6b02c24422b,0xb2c00772c0e6b876,0x2e02c1e0c52df1b1,0x4421cf66f84b856f,0x7aeb8eba71e3b0a2,0xdf03bd52df44a007,0x83f2e0a003b006f0,0xadb1b331b2ea93fa,0xa9b559b331ea1b1b,0x8bdb2332aa0a20a2,0x3f15a9b0e033a0e0,0xeb772df783f08b87,9697799]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 32 [0x3412982019341297,0x24d53412972024d5,0x2983903b53412982,0x4148d839a4d05341,0x53413fd73903b53,0xf9820371492af982,0xad3df97203710949,0xa053409f9705341,0x41af98205841af97,0xb05341af97bb2053,0x85d739053471f98b,0x20864185d7203671,0xd0d8204fd64185d7,0x109d0d8203b34109,0x3b341d0d73903b34,0xd63903b341d0d720,0x364111d7390341d0,0xad7ba0364111d720,0x364109db82036414,0xb8390364109db820,0x471db80532b4109d,0x5345fd1db839053,0x203641db739]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 631 [0xa2d0ea2ba3ba2c3b,0x82dfa3e2b172df0e,0xba2b2ba2b2baeca2,0xe9fa33dd3a1e2ba2,0xc6655995aa308b5a,0x780df08b45a332c0,0x43b008b57b46c3b0,0x2fbfb299f55a2c8b,0x365b335b9dbdb95a,0x5a5a2c0c0b660b63,0xb28b7b4b7b4bcb88,0x223b87b8007b27b7,0xb0e84b7b4b7b7b3b,0x7b7b27b7b27b87b7,0x443b87be6f87b0e0,0xe7b87b4c440e7b3b,0x87b3117b87b7b881,0x7b8b557b117b7b11,0x7b27b7b24b6d55,0x550e7b3b223b87b8,0x884b0e7b87b712df,0x74b7bcb87b87b7b,0xbbb339b12b2b0e30,0x9b19b2b2b1e31bb2,0x5b19b0e5b118ebeb,0x10b770b2e15b9bbc,0x9b11bc9b330e19b1,0x9bbc919b2e189bcb,0xb11cb779b11db119,0xb3b311bc9b330e19,0xb1b6c1b8b8b6b3b8,0xb3b8b3b43b6b0df3,0x1b6b0df3b1b6c0e8,0xb3b6b1b6b3b351b7,0xb2bbb1b1bbb1b6bb,0xb6b1b1b5b95b92b4,0xbbb0e1b6bbb0e3b1,0x7f3b0e1b3b451b71,0x9f1b1b84f1b1b3bb,0xf1b1b1e73b99f3ba,0x3b7ae3bd7f1e1bd7,0x3b3b6b2e3b1b00fe,0xb25e1b1e79e3b6b,0x45b1b1b5ba33a20b,0xb0b1b1b4470edb9b,0x9b71b86f0b9b0e21,0x9b1b79b751b9bf7f,0xb42c002c24420e1b,0x470e6b7b0df441b1,0x71bc2f1bb3f1b1b4,0x51b1cf351df7b0df,0xf1b1b4b1b77b0df7,0x330b20b0b20e1bb3,0xedb9b95b1b1b5b0b,0xb0e31b0b1b1b9970,0x1b9b8b9b71b8b0b9,0xb420e1b9b1b79b75,0x1b8b9b2cb1a32420,0xb8b4caa42424424b,0xb78ba6eb8b96f4b8,0x7b607b496f8b8b78,0x7b657b451b54b0df,0x1b1b5ba33a20b0b2,0x1b1b9970edb9b95b,0x1b9b70b9b0e21b0b,0xe1b9b1b79b71b1b5,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := decS stop_W 32 [0xb41db73903641db7,0xc703b5341db70532,0x64133d7bb05341a9,0x7205ad64133d7208,0x416fd7201934112d,0x7206418995d72036,0x671c2d720864195d,0x2d7208641c2d7203,0x36417fd73a20341c,0x9ac82064189ac720,0x86409ac72053870,0x71ac8208644aac72,0x28641d9a5d720864,0x1897b7208641a5d7,0xb7203646a7b72064,0x864097b720367097,0x7b73a2034097b720,0x20344a7b7208644a,0x17b820864717b83a,0x193417b73a20347,0x3903647b62]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 990 [0x3b1b1b3ba44a2442,0x1b0e7eb8eb370df7,0x1b1b23f1e1b42f1b,0xdf71b1b51b370df7,0x42f1b1be7f1b7370,0x7eb87370df660e1b,0xb4f0e67ebeb370df,0xb7e7f1b7c9f0e766,0x42f7b67b0e641e61,0x7b220e6d7f4b774b,0xd7b87b5005267b6,0x67b6657b553b223b,0xd4f577f0e57b7b0e,0xb18ebeb9b0e57b5,0x770b2e15b775b10b,0x771177331e19b80b,0x1197791e189bcb9b,0x7331e19b81e711db,0xe3b2b2b0e3b77117,0xbcc3bdd83b3b2da0,0xdf3b3b2b3be72df2,0x5dec3b3b092df382,0xe3b80e3bb9f3b3b,0xdf20e3b50fbb3bbb,0xf55f8c51df822470,0xb4334333b448b392,0xb0b3b3b3dbdb33b8,0xbb3bbb80e3b0b1b1,0x9b19a89cbaa80ea8,0x8a3dcba762f7aa1a,0xba8dccba9ba001ea,0x5b9b85b89b89ba89,0x9b0bdb9b9bdb9b9b,0xa8cb89b0b0b9b0e7,0x9bcbaa89b229b9ba,0x9b02b0e01ba02b2b,0xba08b0df1e0542df,0x18f2bd3f00e2baa2,0xb9b9b899b9b93e8a,0xa8cb0b0b80e780bb,0x2baa8cb8822818fa,0x3b0b3b4b442b3b2b,0x1b0b0b3b3b0b0b3b,0xb88cb2bd3f2b2b3b,0xb24422b2b1bcb221,0x9dbdb95b3b3b5b01,0xa000b1b1b0b2332,0x99aeb0e19baacb0e,0xb11e9cba9b0e19ba,0xb9b7d6f79b9b19b9,0xeb1e99bebeb9b3dc,0x9b779b9b88ebeb9b,0xe19e3f6af8b779b,0xfcb88cbcb1e81189,0xe78bb898891e87a,0xcbcb1e8228e3f2e8,0xb9886e9b899bdb89,0x89b229b8779b8989,0xb19bcbdb9bcb9b9b,0xfe3fcb87c932df19,0x8f5e8cb89beb99d9,0x6b80e786b95b5b99,0xe8cb0e8bb0e8cb6b,0xbcb89dbdb90e8111,0x8221e80b0b80e780,0xa80e18a99a8cba1e,0x9f788cb9b9b898cb,0xb5b1e98cb3dcb87f,0x782c77cb89989885,0xe2bb3b0e2bb29cb7,0x1b1b22995b5b440,0x338bb3b0c221e03b,0x2df008af2b0e02c0,0xe02b04400602df30,0xb82c2b2b0cf2b2c1,0x15b8f3f2b33f00e2,0xcb8cb0e81185b15b,0x5b885b1e83cfcb88,0x8f3f2e80e78bb899,0xb2b5b5b0e8cb8844,0xc3b992e43b3b1b3,0xb6b3b3b6b441b43b,0xe41b48cb2b33f2b2,0x85b9b5b85b2b41b0,0x85b2e89b9b89b9b8,0x88448877cb8995b8,0xb5b3b5b3b5b0e8cb,0x993b3b0e40e3b1b3,0xb3b3b6b3b3b6b1e4,0xcb83b41b0e41b48c,0xfcb87c4cf118fcb8,0x3b1b2c5b95bb2ff3,0x1b5b933f43b7cd3f,0xc43b83ba3b3e2b6b,0x3be72df3b4bb43bc,0x192df482df3b3bbb,0xb0cf2b3b5dec3b3b,0xbb3bbb443b83b2b2,0x4470df42b2b3b5cf,0x2e41e21b1b8b2f84,0xae03b1e06e21b1e2,0x2e70e3b1b3e3b2e4,516536]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := decS stop_W 32 [0xc1d720531d2dc1d7,0x20641c1d620531b1,0xab5d76920641c1d7,0x53109b5d7205312,0x8fd70a0534168d72,0x5371c4d72064189,0x1d989720641c4d62,0x97205716b8972064,0x861aa89720371498,0x1d8972061aa89620,0x531d4d897203718,0x98982053416a8982,0x641098972086410,0x897208641d1d8982,0x6414a89820641d1d,0x897206414a897208,0x67e918972053478d,0x1897208647189820,0x9620867189720647,0xd205371898206718,0xa920537189821]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 934 [0x579955667b7b0057,0x96fb697b7b1e545f,0x1f579559a6657b7b,0x3932e92ca0ca1e5e,0xcb55adb9ba9bdba9,0xc0c9b9b2c1e9a55a,0xe92e5a5a1e90c550,0x50b0b0e579b55cb5,0xc0b0b9b55db0ba9b,0x45f1e5e1f550c550,0xcb0e59b0e59b7959,0x99a58b8bcb5fbfb5,0x90efb90e5cb54b55,0x5599558b1eafbfba,0x255aa554b0c0ea0c,0xb3b443b600657244,0x6f58566eb8beb7b4,0x90e57554b1e57550,0x1a9b19a0e98acba9,0x33a1e90a8b0cb77a,0xa9a8b55a9b33a0e9,0x97bfba9009dc779b,0x7700a09aa9a7b7ba,0xa93932e93e016f0a,0x1e0877adb9ba9bdb,0x5e016f01e95e01e9,0xdb5b19b77cb5e907,0xbbc85b1e935bbd18,0x99ba11a8cbcb85b5,0x77bb88bbcb77cb0e,0xa11a191cbcb999b9,0x77110eacbaa52fbb,0xbbabba33a90e3900,0x78a9aa9acbaa52fa,0x99ae19bbb89b19b7,0xb9b8bb9b9b8179b1,0xbbb9bbb11bb9bbb9,0x89bc61df9b197f19,0xdc9b1e1839b3bd9b,0xe171160f9e1dc9b,0x8d61df8bb9b9b2e8,0xbdc89c8bb9b9b8dc,0x5b2b93b3b9bbb9bb,0xbb0eabba2b2ba92b,0x78a9aa9acbaa52fa,0xfb1197fbd1777e17,0x9eb99b38fa110810,0xa858fcb79a9b98cb,0x91a1e13310ea9a9a,0xaf7aa38fa9ba9a8,0x858f88a0e13dcba7,0x9b9beba11aa1858f,0xa8a8cbcb9b9b9119,0x19aacbcb88008cb8,0x789b0df118988991,0x2cdc89b9b88aacb7,0x9b9119814bdb4c88,0xeb008cb812c1cb9b,0xcb89889a11a9b9b8,0x82c89b9b0e8cb778,0x23b7000e726624c8,0xba0e76679b00a3b2,0xa3e12ca77fbf1e79,0xbaa2c2c0ea11abba,0xa5a0dfbbaa11a2cc,0xdca25fa0e152fbba,0xa1199aa171dfbba9,0x1e19bbf1e1dbcb77,0x2e1331a1e1db3e1a,0xf9ca91aa11aa8cba,0xa1acb77a1199aaf5,0x9af9b1a1a0e1a1e1,0x9b1e19bbb99bdb11,0xb99a0ebb9b9b2c9b,0x9bbb9b9bbb772e19,0xa2ca9bbb9bbb11bb,0xbb3a3bda9aa0e12c,0xadcadca60f9ba0e1,0x2cbb2c36f2ca2c2c,0xadc2c46f2cbb9b9b,0xfa0e152fbba41fbb,0xbbb9b9bbbdc7a704,0x9bbb9bbbdcbb14fb,0xdc625f71793c9dc6,83327191]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := decS stop_W 32 [0x1b189720538c1897,0x9727906418972053,0x6418976ad206418,0x897cc206418973a2,0xda53418986920641,0x18970a0534189720,0xd0534189788d0534,0x1896390534189720,0x20da53189752d206,0x198d62000d531897,0x2036109d93c82064,0x1093c728641d93c7,0x7203610d13c72036,0x86413c72064e913c,0xc8b6d2036413c820,0x6413c891d2036413,0x692036413c8a9203,0x419fd720193413c7,0xb6203641afd72036,0x3616a5b7206180d5,0x20861095b720]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 910 [0x98dc00121c212aa2,0x7b7baaa7f8a77119,0x1199a66755161c61,0xb0e99b997735f1e7,0xa15b5ba5b5b9b9b5,0xb94dcb9b9b85b5b1,0xb1a1a3f9ba9b89b9,0xe9dc9b99b0e97719,0xc55779b77cb9bcb0,0x7784c77cb0e7adcd,0x7917191e7adcdccb,0x171dc9b779797719,0xcb75b5b59dc1e977,0x9c9cb778cb9cb77a,0x1e9dc171a779c14f,0xb3e99b77cb7cb797,0xb1710ba0b9b70e0,0xb7a779b9bcb7780b,0x9b17179b1e97171c,0xba9b70b0b557799,0x9bcb7780b0b1710b,0x791717135f7a779b,0x15db0e79b0e79b79,0x244289fa1a8cb58b,0xeb3b443b7000e7,0xe79b9b778876679b,0x7000e7266277a1f1,0xe76679b00a3b223b,0x26627762f1e79ba0,0xeb3b223b7000e7,0xe79b9b778876679b,0x7000e7244277d6f1,0x87447800eb3b443b,0x70af1e78a1e784ca,0x1e17373778cbcb87,0xcb8cb81e71cb11e7,0xe71e15e71e14c2e7,0x4cbbdc172e1c4f11,0x71177997769f77bb,0xe1c4f714c7881e17,0x9bcb9b1e71178d72,0x1db1939399193e18,0x1e91e1cb779bdb0e,0xf2e1cb778cb9b9b8,0x9b77cb7e9175e1e4,0xdf3b08f2b6cf1b3,0xcb0e8a6fa10f3be8,0xe91dfbbbbbcbb8cb,0x88bb6b776b95b5b9,0x4abbbb9ca6fa1ebb,0xa7cf2ba3b44a3b0e,0xdf2b2b3b3b1e2ba,0x2fa2b3be80df3be8,0xb2baa2ba1c2b2baa,0xcbaabba2baa3b3b2,0xb0ea9db1a11c9a8a,0xea2cacb77a8a30fb,0xbbaabb80ea10fbb0,0xbbbbbcbb8ebeb8aa,0x89dbdbadb1c9a30f,0x88aa9ca2f0b770b8,0xbaec5582dfaa1ebb,0x6b6b5682dfabb0b1,0xbb6b7c55dabb8b1b,0x2c3babbaaf0b45da,0x2b2ba2d2ea2ba3ba,0xaeca582dfa2b2b1c,0x2abbaa10fbba0e2b,0xdbdb1c1b51b1b244,0x1b1b0b0b2b2b0b1c,0xb50e1b4baa71b50b,0x1b51b1b2442a71b1,0x2b1cdbdbadb1c1c5,0x1b0b1b1b0b2b0b0b,0x1a71b1b50e1ba71b,0xe18772e80e11e81e,0xe98772e81e91e199,0xb2bcb77cb0e9c6f3,0xb5b333bbb33b0e02,0xbb03b3b1b1b00995,0xb85b8bb3b0c003b0,0xf33118ebeb85beb5,0x8995b5b885b118a2,0xb8cb8cb0e80e78bb,0x118cb88338c]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := decS stop_W 32 [0x915b73a2031095b7,0x73a20b915b62067e,0x36715b82086715b,0xb7692036715b8a92,0x203715b720193715,0x15b720361b15b73a,0x20da3615b73a2084,0x41096c83903615b6,0x3905341096c82053,0x41f6d739053416c7,0x7206418ad67ad053,0x166dd98203641bfd,0x2064180dd9720364,0x9d9820367109d98,0x2864109d97208641,0xdd98279034109d98,0x4142dd9820364150,0x82864142dd972086,0xad97279034142dd9,0x86410d1d98286414,0xd98286410d1d9720,0x27903410d1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 799 [0x992b2b333e2b5b5b,0x6b3b3b1b1b3b0c3b,0x3b1b3b1b6b6b3b3b,0x1bcb331b88cb3b1b,0x9a9a3a3a32ca2b2b,0x1a8cb0eabba119aa,0x1dfbba90e1a0e3a1,0x48fcb77a1199aab8,0xb39e2b1e5b1e2bbb,0xb0c3b0c3b1e932b2,0x19913e9c6f2e95e6,0x18f0e5b2e6b71e6b,0xb3115b9b5bbb5b9c,0xb5b0e89b9b839b39,0xb33771e199a5bbbb,0xbebf1b11bb59fbbb,0x6b1bb2b28f1bec71,0xe2ba1e2ba1bbaaf7,0xb3b2ba2b2b3a2b30,0xbf1e2baab81dfaa3,0xbb28fabba33bb3ae,0xb5b4b5b2b5b2bd3f,0xf3b3b330e2b4b1e2,0xb1b1b2b2b92d9948,0xbbb2d59f6bec28f6,0xb1b1b2b2bbbbb33b,0x9ba51b55b1b5b1b5,0x975b1b55b001b1ba,0xa71b1b50e1b339a9,0xb4b595995b5bcbcb,0xb0b110b0b6b70b4,0xb9c59f99c0e9cbcb,0x76b995b5b6b110e6,0x2b2b6d71b8b5b5b,0x1b5b5b71b3bbb01b,0xb1b331b1bbb7991b,0x3b08e3b4e03b3b01,0x3b03b03b03b3b03b,0xe03b03b03b3b01b,0x1b82e70e3b1b3e3b,0x43eb2fb28b8bdb7e,0x8b2f81df4d0dfcb7,0x4d0dfcba0eb2428b,0x291df0e44c2091df,0x43b6ebeb6a00eb22,0x7cc0df667eb773b4,0x391df77cb787f4c8,0x78d66aa667c9f3e7,0x73773e15e7db7a0e,0x1e11e7db0e1db173,0x9e11e7cb9b9b81e7,0x30b228b0e41b2be7,0xb1cdbdb1c1b8b0b3,0xb70b8b0e31b0b1b1,0x2af1bbb71bbb71b8,0xe911975b9d90df7,0xcb0e9bb8112e811c,0xe94b985b5b88cb77,0xb06c08cf99bb9883,0xacf89cf6cf1b1332,0x1df8131a2f8cb8bb,0xf89cf8cb6b7bb8c9,0xb8bb991df88baf10,0xb1e8118baf8a6f8c,0xe786b98cb95b885,0xe8cb8cb3e86b6b8,0xcaf32bbba12df8cb,0xdf3b08f210fbaf6b,0x991df5b91b88ba12,0x5b5bc90df82cb8eb,0xbcfab0dfcb85b8cb,0xb6e8bcf8cb0e8cb8,0x776b5b8cb5b5b885,0x5b28cb8cbcb2e86b,0xb5b85b8ab0dfbcf9,0x884b8ebebcb5bebc,0x5b8898f885b3e8eb,0x886b776b95b5b95b,0x8a10fbbbb18cb8cb,0x10fbbbb5bbc85b5b,0xccf8bb8bb88bcccf,0xbbbbbcb8cb8abcbc,0x6b5bbc85b5bbcbc5,0xb2bbcb0fbcbc6b77,0x10fccf95b2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := decS stop_W 32 [0x71d9727904b91d97,0x8203640c1d982864,0xd1d98203649ad1d9,0x3641b1d9820364aa,0xd982ab03641d9820,0x3641d972c903641,0xd97bad03641d970a,0x307d41d973903641,0x1d962790841d9720,0x20a3d341d9727984,0x341d982019341d97,0x3641cad891d2790,0x6d7203641cad72ab,0x364192d82036416,0x8d820364192d72c9,0x6471b3d82036471a,0xa82790341b3d7203,0x134d2a72058716b2,0x203871492a8203ea,0x92a8a920371492a8,0x67e912a769203714,0x2037e0d12a720]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 664 [0xb1e5b2b2b4b94b99,0xb5bbb9bb95b5b77d,0x11bb5b185b15bbb5,0xc9cfcb8cb8110ebb,0xe91dfbbbb5bbcbb9,0x6b95b5b95b5bbbbb,0x2b6b2b0b3ebb6b77,0xa50b36b2b74b1ba5,0x55a2b6b30b75b9a5,0xa56b36b2b740f1ba,0x25b971b9b575b9a5,0x5b9c91df3b1b3b9b,0x473b9b3b003b2442,0xb1b43b3b48eb8eb4,0x73b3b9b3b72e3b41,0x3b1b3b1b21b1b81e,0x273bbb3b003b223b,0x3b1e1b3b3b287872,0xb81e73b3bbb3b70e,0x3b223b0e41b21b1,0xeb8eb4473bcaf3b0,0x1b3b3b1e1b3b3b48,0xe73b3bcaf3b73e3b,0x6b5b5b6b551e1b81,0x6b70e6b1b2e6b71c,0x6b776b5b6b5b6b99,0x4b77db5e5bbb4d6b,0xb9b9bbb9b9cb9b9b,0xbcbbb6b776b5e5bb,0xcf4dbb4d9cbbbcfc,0xcbbaf6b776b4e5bc,0xbcb9b9b4b1e9cb9c,0xbb9b9bbb1e96b776,0x76b1e90e5b6b776b,0x2824b0023b4b26b7,0x1b1b3b3b1c25b5b2,0x3b8898f4b8993b3b,0x2b3bbbcc3b5b3b5b,0x2dabbabbbb2bbb2e,0x1c2b5b2b2b5b2bbb,0xfecbb682dfbb2b2b,0xf0ebb99bb90e2b6c,0x5b2b5b2bbbbbe91d,0x5b9b55b9771b6b6b,0x6b2442d90df71b9b,0xfdb1c1c71b9b6b33,0x1b1b5b1cdbdbd90d,0x1baaf70b2b2b0b5b,0xb2442d90df71b9b7,0x9975b1b1b5b0b330,0xb1b1b5b9dbdb8bdb,0x1b8b71b1b0b330b5,0xb9b2d90df71b2af7,0xa1df3b9b3b5d0df5,0x3b9b3b333b244283,0xb1cdbdb8db1c1c8b,0xb3b0b1b1b0b5b225,0xb3bdaf0e3b5d0df3,0x82a1df3b0c3b9b83,0xb4a1df135b0b1b2b,0xdf135b8b6b2bec71,0xb91b2b2b6b76b5a1,0x6b6b5b5b6b6b5b96,0xb776b6b76b6b1c5b,0xb6b6b1b4e6b770e6,0x8aa3c3c9c3f6f6b1,0xb1b884b1e84b99cb,0xc06c09c3eaf2b2b1,0x2c1142df2c1a18b6,0xc11cbcb1022df19c,0xc2c9c2c0e12c0e32,0xb632df2c2ba2b112,0x2b2c82b2b331b1b2,43]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := decS stop_W 32 [0x36712a82086712a7,0x8692036712a8a920,0xa712a820537c712a,0x720193712a72053c,0xa6412a720361b12a,0xdad72019312a620c,0x53ea09c5d7203641,0x8a8203709498a720,0x41498a8a92034149,0x820367098a769203,0x7098a8205387098a,0x2064e918a7a92053,0x6418a720864718a8,0xa8a92036418a8208,0x93418a7692036418,0xd720584117d7201,0x7e9170d720371097,0xd820847170d7204,0x47170d8a92034717,0x7203671b8d769203,0x10b6b7205310bf9d,8275]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 648 [0xdcf9b119c4b180f1,0xcf9ca8febeb19b11,0x119c9c331e19c9ce,0xc016a1dfadfcf6c0,0xdf8b1faf8bca1df6,0xb2b2c2ba2bfaf6a1,0xb2bd42df2bc42df2,0xc4d82c80e2c3b2c3,0xd3cc2cfcf2c1e2b2,0x52e1b52ca8f2c33d,0x50e1b4451b1b59b5,0xbeb1b52c4c51b335,0xe52df9b5991b1b9e,0x1b1b0bbb59b59955,0xfaf550e1bebeb50b,0xfe2b7cf2b2b11335,0xcc3bcc3b83b83b00,0xcc3bcc3bcc3bcc3b,0x8ecf4d4d8dd8dddd,0xc1e2b84d84d4d84d,0x1dfcccca4fba1dfc,0xb331b2442cc81fca,0xb9dbdb95b1b1b5b1,0x551b531b1b30b330,0xba7b114b4c51b54b,0x3aa00aa2e7b4c7b7,0x3b0e0ab1df06ca03,0xdf6c01b06c1b5e0a,0x36c06c01b06c0bb0,0x402df06c0e03ba03,0xa3b3bea1df3ba4e0,0x8f06d0dfab8f1e0a,0x9a11aeb2c8aa055b,0x1eacb77818cb1988,0xe22c82c8880dfbb8,0x813d0df19beb2e80,0xb882c0e8f2fb8fbb,0xebeb815b885b8119,0xb770b19beb0e189b,0x22e865fbb80d0e80,0xc240b7c1b77c1e82,0x270b80d6c2cb0df7,0x2b1e3b80d6c26c44,0xb3b2da0e3b2b2b3b,0xb2b3bcc2b852df83,0x3b782df3b2b3bcc2,0x80e3bea1df3b3bec,0xc1e3b50fbb3bbb3b,0x2f822470df22c3b2,0x11dbdb5b5bdbdb8f,0xb2b2ba2b7cfa2e2b,0xa2e3bc8f0e3b1ba3,0x6a0df3b6a0df3b3b,0x2cbba75f2b2baa3b,0xcbaabb30fabb3abb,0x8a52faa5baa2caa8,0xbaabbacb77a80ea8,0xcb8cb83ebb30f1eb,0xba5b99abcbb9c75f,0xabba6b776b8895b5,0x75daa8bbbb852fbb,0xf6b75dabb6b1baec,0x2ba2b2b3300abbaa,0x2b2b1df2bbb33bb1,0xe1bb2bbb1e31bb2b,0x2b332b1bb08b8b00,0x1bb0e18b558b3113,0xbb1bb08b8b01330e,0xb31132b33bb32b2b,0x1bb11bb18b558]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := decS stop_W 32 [0x96b820534151d6b8,0x47e0d16b72058710,0x6b82dc053716b820,0x53416b82c905371,0x7203ea10934d72c9,0xb49724b03ea134d,0x9820310b49620371,0x51d49720347151d4,0x2034151d49820341,0x49720371e1d49769,0x1096a49820341d5d,0x72371096a4972037,0x416a497234716a49,0x98037109eb497203,0x1cb498a920341cb4,0x387109498692034,0x4982c90371094982,0x7109498392037109,0x92037109498a9203,0x9497390371094976,0x371c0d4972c93710,0x4972037162d49720,33754225]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 509 [0x75f3915aafdb0b19,0xa5baa2b2b3b1dfcb,0x7a81ea9892caa8cb,0xc8f1132baabbacb7,0x23b7b3b1df87b00,0x81ea8a819aa19db9,0x1b0ea4b991b0e91b,0xb82b2b8cb8cb1baa,0x8bb2b2b883c3c884,0x3e300bb2b0e3aa99,0x4b33bb88bb4b04b0,0xe37a0dfbb4bbb85f,0xe2b1e33c1df6e2b1,0x1e3bb88bb04b4b01,0x80804bc0f5b1df4b,0xb8bb4b04b04b04b0,0x36b51e4b8bb84b84,0x7d0dfaaf35b35b4b,0xb5b96b336b01b1b0,0x8b6b336b36b6b395,0xb36bbb8bbb8b4b0e,0x33000e30e0a3b00b,0x3b21e0aa04b00a00,0x5b90a5b5b0e0a5ba,0xb006b1b1b6b0095b,0xb8b3036c4b0a0e0b,0x8b08ba3b0e08b08,0xb0e08b0a0e0a0033,0xa0a33000e3008ba3,0x83b0303aa0a1e0,0xb5b90330330e08b3,0x8b06b1b1b6b0095,0x6ca3b003b6caa1e,0x1df4b0e0cba1e06c,0xb8b0e06c00a0e08b,0xb75f8b6b1b48b5c1,0xb06cdb1df0fb1dfc,0x6c08b4b0c1df8b08,0xb36c08a0df6c1b03,0x8b06c1b06cbb0df1,0xdf0e01ba0e0a3b00,0xa0df00a06c0e00c1,0x3b003b1e08a0df08,0xf8b0e08b0a00a00a,0x3b2e08b08b0a8b1d,0x4b004b04b1e3008,0x4b04b04b3382b330,0xa558b8b3304b04b0,0xb1ba5531b31b300a,5453217]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := decS stop_W 32 [0x4714982da3471497,0x2c9034714982ab03,0x714980a203471498,0x20347149840d2034,0x8a0d203471498b1d,0x4714983920347149,0xd203471498ead203,0x9861d20347149843,0x47149821d2034714,0x70a03471497cc203,0x471497a0d0347149,0x7ead034714973903,0x34714972ab347149,0x9720327d714972c9,0x903714972dc03714,0x97a924b03714982c,0x40c14972034f4d14,0x97203e5d41497203,0xb034149720da3414,0x14962c903414972a,0x6a0d03414960a034,956514633]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 587 [0xb31b3aa0e8b0ea55,0xb553a8b3a1b1ba31,0xbcb24f43a0a023a8,0xc3acb1b1b6bcb1b1,0x2a31b36b4b1b56c6,0xc1b1b6b6c1bab1df,0x1b1ba01b26c8b3a6,0x1ba01b46b1b1ba6c,0x1b2a04b1b1ba8b1b,0x8b1b1ba6b1b1b6b0,0x4cb1b1ba6b1b01b4,0xbb8b1b1bacb1b01b,0xba3c6b5b1ba1ba3c,0xdf3e083b4008b5b6,0xcb00788704b00bb1,0x6c04b04b004b1b1b,0x1ba00a3b200b90df,0xba007aa70a0bb3e0,0xa3b40e0a006c1b1,0x70a08a0df3e01ba0,0x7b1df1b1ba007aa,0xb2c0083b20e0a0a0,0x6b702c07f0df3e01,0xc006c1b1b2c0076b,0xb1b55aa8b0ea5502,0x3b03b008ba3a8b31,0xa0a00aa0a08b1e0a,0x331e02c2b330a033,0x31e0632df2b3e388,0x3b0732dfc8f004e,0xbdb1df2e04b4b330,0xb8b3bb85f8b8b004,0x3030383b35b35b03,0xb8b080e04af008b0,0x5b5b903031b08b08,0x4b06b1b1b6b30039,0xe1b01b071e1b31b3,0x1b36b336b95b5b90,0xb35b35b1b1b5a31b,0x303005b05b0083,0xb6b399395b5b902c,0xe1b31b371b6b1b1,0x6b36b1b08b00e1b0,0x36b1b1b5b95b9aa3,0xb35b1b1b70e1b6b3,0x36b36baa1b01b035,0x6b336b1e1b5b95b9,0x35b35b0083b3b0,0xb8b0e04b008b0303,0xb005b95b9aa03031,0x72e3b5e06b1b1b6,0x1b1e70cfe01e3b1e,0xe3b1e072e3b5e05e,0x1b1e701fe01b7e01,0xe3b1e072e3b5e05e,0x1b1e701fe01b7e01,94]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := decS stop_W 32 [0xc1aa72086109aa7,0x8cc208641aa82036,0x641aa769208641aa,0xd72c90361aa720ca,0xea1cfd720ca641d2,0xb72053e910b72053,0x36710b72053b4d10,0xb8e4d2053710b820,0x3610b6a92053710,0x8b10b72053810b72,0x7e4d205310b72053,0xea1dfd8a9205310b,0x53710922d820534,0xd73905347122d839,0x471efd8390534122,0x20534e9151d82053,0x981d7203647151d8,0x20347181d8203710,0x8a920347181d821d,0x180d76920347181d,0xa2064180d7279064,0x692064180d73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 655 [0x80f1e1811cbeb181,0xf849f1e81e9b8811,0x4e5118833849f849,0x4b55334b5001b1ba,0xb0b190b012dfcb4b,0xc70b112dfcb9bcbd,0x5eb1beb559d9b9b7,0x5995bb955512df0c,0x1b1b0bbb59950e0b,0x1339b2e5bb550c0b,0x8b330049b09b2e01,0xb1b001e9b3b3b0e0,0xbe02df1b5eb1beb1,0x50e0b5991b1b91b1,0xb1b1b0bbb0b0b599,0xb9b545f70e51e1b0,0x3c1e17b7b11331b1,0xe1bb4b117b7b113c,0xe3bb2b1bb8b08b03,0x18b558b112b2bbb0,0xe1bb1e11c1dfbb,0x312b332b1bb8b08b,0x110bfbb18b558b13,0xb01e3bb12b2b3300,0xb8c1df2bbb2b4b04,0x332e11c1df1bb1e2,0x1bb334bbb7c1df4b,0x4b55b1df57a0dfbb,0xb54b85f538b3538b,0x1e2b04b4b08b3bb8,0x5f1bf4b1e30bf2e1,0x4b09b01e11e2b4bc,0x4f15e2b0e34b04b0,0x13139b4b9b4b5e14,0x32b17b4b9b8b09b0,0x4f4b19b558b112b3,0xb01bb131317b1e14,0x3312b332b17b8b09,0xe15af4b19b558b1,0xf8b05058b0e54b7b,0x8b32b32b151bb51b,0xc53538b4b0e5353,0xbb54b57c1df8b050,0x530e54b32b32b151,0x8b078d0b0e57b353,0xf8b07b44b4b8b08b,0x442a5a7b1df54b0d,0xb443b7ebeb754452,0x558b54b8b5a46643,0x654b5ac1df59c1df,0xdc1dfaaf59b0bcb5,0xaafec1df9b3bb1ab,0x2b2ba2b339ddc1df,0x3b0d1df0e3b1ba3b,0xdf3b9a0df3b3ba2e,0xa1ba93c2b2b3b9a0,0xab6b1ba1b56b5b1b,0xb98995b5b88aaf6b,0x810e80e92e831e94,0xe91d1dfbb9bb0e91,0xe985b5b88cb77cb0,0xf989987788981712,0x1e91d1df1710e8c6,0x4c99cb77cb7cb797,0x78cb7cb1e70b0bad,0x79791710ead77cb7,0xe7cb0e7bb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := decS stop_W 32 [0x1d4d72790641d8d7,0x205347146d820537,0x41e1d7203671e1d7,0xa9205341d5d82086,0xef0d7203641ffd7,0x5341b1f0d8205340,0x6d8205347110e820,0x347155d82053471d,0x6920347155d8a920,0x1eb6a803641eb6a7,0x2053420e6a705384,0x96a7203671096a8,0x253871096a823671,0x1a6a7208641096a8,0x72064b916a720364,0x86416a72364716a,0x416a839036416a72,0x20fa3616a7390538,0x1ad3d703641ad3d6,0x720364130e705384,0x7109eb80367109eb,1336]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 726 [0x31e94b98995b5b88,0x9bb0e918180e92e8,0xcb77cb0e92d1dfbb,0xbb0e131313313100,0xdfbb112bfbb0e10e,0x78d79d115abdbdc0,0x3b0231c32004d1df,0xba04b03b02a20330,0xe8119ba4b1e0aa3,0xb811eb91195b885b,0xaa84b84b1e80b770,0x6a1b57caa882284b,0x5b4334332448b3cb,0xab224dbdb45b3b3b,0x228b223bab1b1b,0xe21eeb1e0228bb22,0xaebeb2eb1e21eeb3,0x2b32ab707b57b350,0x7b62eb701b8d54f6,0x6bab6b1ba1b51b8d,0x2448b2ab1b8bab8b,0xb86b3b3b6b40040e,0xb8b3b8b28b2280b0,0xe03b0228b223b208,0xb20b0b0e83bf221,0xb8b1e0223bf28b7b,0xb7b8b7b8b3e27b87,0x436c9b2bb001e207,0xae8fd8f08b08b8b3,0xe03b0a003308b08b,0xaa3ba08b03b0a0,0xcb9be8f08b08b19b,0xe8f83bf95f881eb1,0x82b3b3b2b033028b,0xb223b8b558b22811,0x38bb221e03b01e28,0xb03309119330e08b,0xb0b550b005b3b3b5,0xb08bb2208008b003,0xa330231c3208b003,0xaa3ba0a03b0e02a2,0x1bbebebbb11e03b0,0x95bbbbb5bcb11eb1,0xebb0b770b889dbdb,0x1fbb38f1ebb8bb81,0x20e48b288bbbb223,0x7ebeb71e3b40040e,0x228b223b41b1b422,0xb88b895f221e03b0,0x8b77b2eb278cb8b8,0xb8b5b3308b395f82,0x3b1b1b1e0995b3,0xbb003bbb03b1e08b,0xf3b3b1e0270f2008,0x8b70f8b1e80e3b70,0xe28e03b1e0de270f,0x8e0f1e84bf81e3b0,0xd0df0d80d8be0f8b,0x3b7b7b0808828288,0xb7b0e84bf1e83b22,0xb4334333b448b387,0x5b22dbdb25b3b3b5,0xb3b3bab1b1bab25b,0xc06c06c8bb83e3b8,0x4b003b404a4003b6,0x6c03b40a400ed1df,0xaa3b3bdd1df3ba0,0x8b4b08beba5bf1e,1471]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := decS stop_W 32 [0x9eb7053ea109eb7,0xb7c95371eb608641,0x364194d7c903641e,0x4d76920534c6d720,0x534104d82053710,0x7205341a37d740e2,0x8641cb72064e91cb,0xcb8a9203641cb820,0x19341cb769203641,0x10972067e9109720,0x2067b910972064e9,0x710982037e0d1097,0x9820867109720864,0x3671098201936710,0x8279036710982c90,0x6710983920367109,0x3a203671098a9203,0x7109769203671098,0x82c9367109739036,0x8710983905387109,0x53a1d710982c953,2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 777 [0x47b7b8cb7bcb7bcb,0xba40e7b8a7b47b4a,0x78cbaa00aa7b7b47,0x886bebeb0e8cb8cb,0xb3bf84b8cb8cb86b,0xa0e8cb8cb88eb88e,0xb00ebeb884485bfa,0x8baa8ba8b8ba0e08,0xde08b7b7b8b8b2e0,0xdf1e08b1df2e01ea,0x1e0a7b7b8b1e0ed1,0xb1bab8b8b3b8b28b,0xdf4b0e04240e28ba,0xb22004048b400ed1,0xbcb8b884b3b6b3b6,0x8b441b3220b80b80,0xb95b1b1b5b433433,0xabab8b2abab29dbd,0x43f0e1b51bab0e1b,0xdf4c51b8b8b1e1b,0xb27b7b1b8b1b8b9d,0xcb1e4c17b12c7b27,0x7bcb7b23b23b17b1,0x30031c30117b4c1e,0x6eb0a00a007b0a03,0x87b8337b27b7b2ab,0x8b557b21122b332b,0x91198a7b7b883e7b,0xba99aa322df8a9aa,0xb88aacbcba0e7aab,0x1e8a88aa0e20ea8b,0x95b5b88262df885b,0xb80e780bbb89dbdb,0x2aa0e8bb80d880b0,0x5c1b1b872dfaa882,0xbab1b6b972dfa0d4,0xbb3ba3ba2e3ba0d8,0xf882df3b3bbb3b1b,0x3b3bedec3b3b292d,0xb2a3ba1e3bbb3bbb,0xaacb1ea11abba22b,0xb3ea122dfaaf12df,0x880df2c880df0eac,0xa0e3a112c880df2c,0xa91e1aafd1dfa0e1,0xba222dfa9a891a9a,0xe1aacbcba0e7aab,0xa0e3a1a8cb8cb88a,0xcba011331aa0e1,0xf22dfe22df02b2b,0xa0df2b2b00a0111e,0x1a330e1a0aa0df0a,0xbaa2b2b330e2ba1e,0xa1b1ea732dfa1bac,0x38ba0df8ba0df1ba,0x9bcb82b2baa2b2b3,0x7cb32dfbbd32dfeb,0xe1aa118ce1df18cb,0x42dfeb9bcb65fcb0,0xf9b1e1df9b9b18f2,0xbf0e1dfe8f9b342d,0x3f65febb8f65feb5,0x65fd2f65fe3f65ff,0x1df1f1df8e1df90f,0xdf330e1a75fa2f2f,0x942df5cf119cf2e1,0xc50f3b5cf0e70dfa,0x38fd1df2ba2b06c2,0x8b4b442df8b09b1,0xfa1e1df08f1df36c,0xc09ba42df1b13e1d,0xc4132e1df2b6bf06,0xfaf1df36c0ca0df6,0xf06ccb0df1b14e1d,0x416e1dfe90dfbf1d,0xc4cf1df06c33fd3f,0x4001f8f8bef1df06,0xe0442df003b404a,0xf0ca0df03b40a46c,0xb3bff1df3ba0ca0d,0xe1dfa0e1df1e0aa3,0xe08b0a03b00a00a5,0x8b03b0aed1df8b0,0xcba8b1e0aa3ba08b,0xe1df08b742df08b,0x1df08b4b742df8b0,0x3e1df018b9b9b1e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := decS stop_W 32 [0x7109820532b71098,0x537c71098390532b,0x972053ca7109820,0x23d3710972019371,0x973903b537109820,0x69b109839053ea10,0x720369b109727903,0x864109820361b109,0x7279086410982c90,0x8641097390864109,0x97208b641097279,0x2b64109720a1d641,0x973902b64109720,0x3b364109820ca641,0x973903b364109820,0x9034109820193410,0x9720fa8610973a27,0x93610972090d3610,0x1097201931096201,0x53f4d70972790fa3,0x70970a2053709720,186458195]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 953 [0xdf0ebebad0df18b6,0x2dfad0df08b64e1,0xd0df08b65e1dfeb0,0xbf8f08b66e1df8bb,0xdfaa3b50faa3b2b2,0xc3b1eae42dfaab42,0xfaea1dfa3b50fa2,0x2ea2c50f2c50f2c5,0xcabf1dfa1e2ba15f,0x2ba8e1dfa337cf3c,0x1e3b0c3b63b6a62b,0x2b333b53b0c63ba6,0x80df08b8b08b6a0e,0x7474747b7b3b06c7,0x47ba4cb0e7b8d8d7,0x1baa00aa7b4c7b7b,0x3bf80df3b9b452df,0xb2ba8f0df7bf36bf,0xb9b0e2b3b43b4a42,0x80df2b2b43ba40e3,0x7cf2ba3bf80df3bf,0xbe1dfa2b33aa2b2b,0xb41b41b5a9e1df2b,0xb4a0e1ba9b1b1b41,0x3aa1e1b2c0e1b451,0x52dfbb9b8a4c51b3,0xa1cb1e1df1cb84ba,0xb8bb9b9b85b362df,0xdf8cb8cb6b7bb9b9,0xf19e1df82e1df3f1,0xf8784c778872e8ba,0x3e80bcb895f8a52d,0x1dfaa0e84c84c84c,0x1e84c4caa884480e,0x95b5b88462df885b,0x786bbb9b9b899b9b,0x8cb8cb3e86b6b80e,0x87bf884f1df0e8cb,0xa99a891a1188baf8,0xcba0e7aabba9ba9a,0xa18cb8cb88a0e1cb,0x998891e811331a11,0xe7888b9b9b899b9b,0xb88b88b3e8cb8b80,0x13383e1dfeba0e88,0xb991b1b9ebeb1b51,0x1e1beb8b88b89eb8,0xe1beb51bebcbeb8,0xe1bdb0df1b1b81b8,0xb3384e1df0eeb8a1,0xb1ba1bf81dfcb1b1,0xb88b8788b74e1b58,0x81e1b51b1bcb1b88,0x1e1bdb0df1b1b81b,0x85e1dfcd0df4ca8a,0x1ba091df4c1b1b44,0xb1b9ebeb1b596f1b,0xc9b9b0d99b9b991,0x1beb0b0b0c1e1b0b,0xe1b0d1bcb0e1beb5,0xb24211330cf8faa1,0xeb0df246c1b8b8ba,0xb424221cb2bde1df,0xe1dfeb0df246c8b8,0x3b2b3b2b2ba4c3be,0xbbb3bb72df3ba3ba,0xdf3b3bbb3bf72df3,0xedec3b3b392df982,0x3b50f3b50f3b2e2b,0x15fa2b2ba2b3b50f,0xba2ba2ba2ba2ba2b,0xace1dfa33dd32ba2,0xdf3b6b1b6b1b3b3b,0x818995b5b1144be1,0xb0e18cb0e80e78bb,0x818383cb38cb8cbe,0xf1e1884f1df3f1df,0xf42b2b3e03310f1d,0x90df0090df40090d,0x2b7cf5f1df2b3300,0xfe1df2b2b6f1df0e,0xb3b0e2b3310f1df1,0x50f2b3b2b1e3b2b3,0x43b5cf42b0cf2b3b,0xa2b82b3b5cf3b5cf,0xf1df2b6cf2b6bf2b,0x381f1df87cfcc2bc,0x1df3ba3ba3b0e2b3,0x8f1df3b6d1df3b7f,0xf1dfaf1df3bd8f3b,0x83ba3bdd1dfcc3bf,0x3bccb9f3b50fcc3b,0xcc3bcc53f3b50fcc,0x7cf7cfcc32f3b50f,0xa2f1df15f15fadda,0xdfa15facc15fa15f,0xf1dfcc2b2b6bf5f1,0x21fef1dfcccc22fd,0xbb3b2b3b992b2bcc,0xb3bf92df1b3bbb3b,0x70df3b670df2b2b3,0xf82b2b3b670df3b6,0x33dd3884f1df3f1d,0xf6bf0e2b6f1df2b8,0x2c3e08b2e01e2b7c,0xb004af02c2e02c88,0x48b8b02c551e01e8,0x54b554b0024f6e04,0x1e08554b0202df4b,0xc57b0e57b556c54b,0x500ab1df4e066008,0x56c0402df8c56c,0x8c57b0e56c]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := decS stop_W 32 [0x3640970a0537096,0x970a20364097232d,0xa0364096ba203640,0x384097ba03640960,0x720d053840970a05,0x405d70a053fad409,0x53ca405d7692036,0x411a72036410bd72,0x41a7208641a62086,0x69203641a7bb2036,0x53841a8bb03641a6,0x8cc2053841a8bb20,0x3841a7692053841a,0x72053f1d41a7bb05,0x2d41a7205382d41a,0x2053ca41a7bb0538,0x5341a7203b5341a7,0x720364150d7bb03b,0x871d1d820864142d,0xd7208641d1d72053,0x2019341f8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 1088 [0xc882c02fe0400400,0x554b0e0bb1df2e02,0x702df1e0502df04b,0xc4b5e08554b87b7b,0x80e202980df7b556,0x221b1b21b0e2bb2,0x2230331b08af003b,0xb1b8cb3b1b443b3b,0x224220e41b1b221,0x3340040202df003b,0x484c3b3b43b3b0e4,0xe421e41b1b441b1b,0x302df003b0224220,0xe43b3b0e43340040,0x1b1b1e41b1b48cb0,0xfe20e42486f1b4,0x5e0502df5e03b1e0,0x1b2e888f85e3b0e4,0x20e4770df1b4481b,0x2df5e03b1e000fe,0xb3b441e3b0e45e06,0xf881b0e41e83cf83,0x28288c2f1b1bd02d,0x7b7b8702df0801e8,0x8f884664883b443b,0xe82820e87b7b0e88,0x223b7b7b86af0801,0x87af88cb66cb883b,0x58682826687b7b0e,0xb6654b006f4c5050,0x6586847b7b43b443,0x8b21b20c1b4b680e,0x2b51b31b30e51b1b,0x4c1b4cad4c1b2b1b,0xf11b11b1e02df1b,0xb28b20e1b8b0e1b7,0x2b332b6635350c68,0x2df1b4c1e617b7b1,0x43443667b7b1b5e0,0xdbdb95b1b1b5b433,0xb8b0e1babab22ab9,0x1b1b9f0df1b1baba,0xc1b1b51b8b4b8b8b,0x5b885b3e18b1b4b4,0x80bbb9beb899beb9,0xd2e81e10b0b80e7,0xf849f8bb849f80d8,0x2e83e188331181e0,0x2df8bb849f80d80d,0xc1e14bfe0f809ff0,0xcbb830d830d8ce19,0xd0e19c89c89cbb89,0x2dfbbe0f0d012df0,0xe21b23b02e0fbb11,0x3034e03b05270f52,0xdf3b2b3b2b1e3b22,0x1518bf5885588f02,0x2e2f55bb8b558b15,0xe519f58b2520c52,0x2df19f2b52b55353,0x1512df50d5bbad11,0xe20e58b0e5bb1515,0xf2e21b6e23b2202,0x5e3b0e2ce03b1e07,0x8855412df2e809f8,0xe0f28b77f55612df,0xf491df550d8b558b,0x8b012df8b50df02d,0xd8288112dffb0df5,0x8e0f884c82828b0,0xd883b223b7b7b08,0xb0e809f88591df55,0x5350c58b28b287b7,0x18b118b2b332b553,0x24b0e54b4b50d155,0xb55353585660e828,0x251bb7b7b0d2b332,0x8b582e58bf58180e,0x50558660e828266,0xdf7b7b0d3b223b55,0x82e5412df5858191,0x5350c58b28b2d4f5,0x117b7b12b332b553,0xb7b55512df50d155,0x668b8b62668b2557,0xd5bb5535358b58b,0x32bbb2b3532b10d1,0x2667b1e57b0e21e5,0x8b0e68b8b262668b,0xd5612df55050558b,0xbb6f3b2523b80d80,0xb34437b1e57b5523,0x5b3b3b5b433b3448,0x225b2dbdb8db228b,0x8b3b3bab1b1bab5b,0x12df83b3b8cf2e3b,0xb85b8111e8acf3ba,0xe5b89bebeb85b5b9,0xb770b5b5b89beb80,0xe8cbcb0e8cb2e80,0xb9b9af09b311e822,0xe1895b885b91199,0x2e80b770beb11898,0xaf88cb89b9b89b9b,0xb0e3bcbcb1e82289,0xbbb3b83ba3b3b2b2,0x3ba82df3bbb2b2b3,0x3bbb3b3bbb0e3bec,0xc12df8bb822bb20e,187]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := decS stop_W 32 [0x4115d720367115d7,0x7205387125d82086,0x4e914a720864125d,0x4a727986414a7206,0x1bd6414a7208b641,0x14a720ca6414a720,0x32d03644a7201934,0x1c0d72036412bd72,0x7208641c0d720367,0x7162d7208b641c0d,0xd720864162d72036,0x864144d720864144,0xd63a2034144d7279,0x36710d172036465,0x10d182086410d172,0x36410d1891d20364,0x92036410d1850e20,0x91821d20647e9186,0x647e918a920647e,0x176920647e9183a2,0xfa67e917201947e9,32]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 826 [0xb02c09b2b2b02c33,0xc0e70df0e70df2b2,0xe1d12df1e312c2b2,0xb9b95b885b15b5b1,0x10b770bbb9b9b899,0xdf118cb8cb8cb881,0xb9b09b1188331d12,0x5b885b3e1e12df09,0x70beb9b9b899b9b9,0x118cb1e9b88110b7,0x19881188331e12df,0x778cb89889a11a91,0xcb8cb88cb1e8cbcb,0x85b1e89b9b2e80e4,0x776bcb895b5b95b8,0xeb9b9beb9b9b886b,0x9a11a9b9b884b0e8,0x8cb778cb89119988,0xb8eb8440e89b9b0e,0xb991b1b9855834f1,0x1beb1b1b0eeb9ebc,0xbcb4488eb81beb1b,0x1b1b94b550d1b9be,0xb1b0bebeb90b0b99,0xbeb9b1beb1b1b0b1,0x2b2b0e3beb8442cc,0xbb2b2b3b83ba3b3b,0xbec3bb82df3bbb3b,0x41e3bbb3b3bbb3b3,0xb202ccbb8bb844bb,0xb0021b64f1b21b29,0x9b3b1b443b3b2201,0x33ab2440e21b1b9b,0x9dbdb95b3b3b5bab,0xc3e0ab33ab41b1b4,0x3b04b3303b330084,0xe082c3b2c4b009b0,0x885b81189b9b84b1,0xb770beb11891195b,0x84b884b81e9b1e80,0x99889a110ea1e822,0x8aacb778cb118911,0x284b884b89b9baa8,0xb09b2b2b04b33882,0x2b2c04b09b2b2b04,0x3e18b8b14b1e312c,0xb9b899b9b95b885b,0xe9b88110b770beb9,0xb11883314b1184b1,0x5b95b885b81189b9,0x770beb80e5b8895b,0xe89b9b89b9b880b,0x1e89b9b0e8cb8822,0xbcb895b5b95b885b,0x9b9b89b9b886b776,0xb5b441e3b884b1e8,0x8cb0e3b1b44abab5,0xfe23b3b1bcb221b8,0xe75e3b0e200fe002,0x2b31c32b005e1b82,0xa0e2ba2b332baa0e,0xbeb8eb8abba0e2ba,0xe185b5b9bbc5bbbb,0x5bbc1185b35b10f0,0xbbaabcbc0b770b5b,0xaabcbc10f10fbb88,0xba2b1b3ab6b1b56b,0xbab1ba540fab0f2,0xcab0f2ba2b1b36b5,0x17a9822dfad525f7,0xdf7cad504f7ccb17,0xf8514f5bcb7a7922,0xb0b48fcb77a9a22d,0xf7c22df4d1dfad59,0xdaa2caa2c2cadc1d,0x4dbba2dbba41faa2,0x22dfa4dbba9bb0ea,0x8cb8aabbaabb5da9,0xbbbb0e3bb0e12ccb,0x991ebb90e1fc1df1,0xbbb1acb77cb0e1bb,47899]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := decS stop_W 32 [0x37e91824b067e917,0x2c90537e9182dc05,0x34e918201964e917,0x1720194e9162c905,0x1b3bd1720649b09d,0x8a920647b9182064,0x47b9176920647b91,0x72c90537b9182019,0x40cb9172c9537b91,0x91720641bb917206,0xab064b91720da64b,0x4b9162c9064b9172,0x916ba064b9160a06,0x720194b91639064b,0x7e0d183a27904b91,0x20347e0d18a92034,0xd1824b037e0d1769,0x60c7173903b53458,0x172023d30c717203,0x530c7172da530c7,0x20534bd717a9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 826 [0xb0e1bb0e3bb0e12c,0xdf1bb111ebb2bf1b,0x3da0dfbb1abb11c1,0xd1df0022df1e12b,0xc9cfd1df122df0e8,0xcb8cb8bb2c422df2,0xbbbbaddbbbba9cbb,0xdfbbabb4da885b88,0xb81bba1bb1abbb81,0xba22df2ebbaa8bbb,0x3b2cb77cb19915db,0x2caa2c2ca222dfa8,0x2cbb2c522df2ca2c,0x722df2cbb2c622df,0xdbbf5f171dfa5d2c,0x22dfa4d4dbb5b2d2,0xa4d4dabba4da5da8,0xdf2ebb4da4da4dbb,0xbbc22dfbb5dbbb22,0xaadbaa2caa08b05d,0xaa80eaddbbaaf0df,0x5a3990e3aaddbba3,0xd22dfabbaabba8b5,0x1f57db575aa55abb,0x5a5a975955ad755e,0xdf1aad7c755a573e,0xf1aad0b70b5a7332,0xaa3b2c3b8b6b532d,0xa2ba2d1ea30faa2b,0x5b0e2ba4dbb0eabb,0xa2b5da332dfa2b2b,0xdf0187b7b2ba2b2b,0x1a1e07ba08b00e22,0x22df0a00a0aa8a81,0x9db9eb0eb08ba00f,0x755b552cf70e57db,0x5a7535530b330b5b,0x9db9595aeb0eb00e,0x5b55ad70e57db5db,0x75355330b0b35b75,0xb08b0cb8beb055a5,0x7bb710b10b578b7e,0x575b75baa30b30b7,0x7eb0eb0550b330b5,0x10b70bfb0df7579b,0x30b30baa7718b10b,0xb330b1e575b75b,0x2df2209b08b03030,0x3b01819198b9822,0xb8b0e0f22dfe22df,0xb003b5b3b5b0303c,0x40e0705fe00b550,0x3b1e0755782e704,0xb05fe075575e3b6e,0x554782e704040e06,0x6b3b6b6e03b1e047,0xe075573b6b3b6b3b,0x40e075e04c2e03b7,0x1e077557782e7040,0x83b75575e3b6e03b,0x3b032df3b1e2ba3b,0xf3bbb3b132df3bbb,0xda2b2d2b5d3b232d,0xa4d8a830fa2d8a8d,0xbb432dfbbde2b8a8,0xb3b5dbb532dfbb5d,0xdf1e91d1df95b5b3,0x76b5b5b1e2b992d1,0x6b0b70b6b6b76b6b,0x7ec555b5b0b70b0b,0xd0df76bab6b6b1ba,0xb2bbb82b2b332b87,0xfbb2ba3c1df2bbb2,0x41b52c8bf1f6bf0d,0x1c1b300a9f5a54b5,0xbba1b1ba551ea31b,0x2b3b3ba4b0e5335a,0xa660e5a0e52b65b6,0x658b8b5a5a52b2b5,0x5a55a6655665a5a6,0x5a0e5a55a5665a,0xa660e5a599361c63,5919541]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := decS stop_W 32 [0x86471820696d4717,0x183a20864718a920,0x20864718cc208647,0x6471727986471769,0x172030d64717208b,0x207c64718207c647,0x6471820ca64717a9,0x82da3647176920ca,0x3647182ab036471,0x182c90364718232d,0x203647180a203647,0x718ba2036471840d,0x20364718b6d20364,0x18b1d2036471891d,0x364718a0d203647,0x1861d20364718392,0x20364718bc203647,0x47170a0364717f2d,0x7a0d0364717ba036,0xab36471739036471,2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 725 [0xb81819102c0e0202,0x3b3b852df3b2c99d,0x6f80e0cb77cb0099,0x2df113302c003b01,0xc104f0b7bb7c77a6,0xb776b5b95bb62df7,0xb99c62df514f59f6,0xbe62df9bcbdb0b10,0xcb8cb87c9b9d0b76,0xbbb5b9b9b9c2e1df,0xb95b5bbbbbf62dfb,0xbb4d6b776b8895b5,0x9b19b9bbbbb842df,0x1aa8cba88bbbb19b,0x199aa172dfbba91a,0xe1a1cb77a0e1db3e,0x20211331a1160fa0,0x272df3b2c909b0e0,0xdbeb19b191993b3b,0xb0e03b0eb77eb009,0xb0d113309b0016f9,0xf6a1df6e1df1b0d1,0xbbbb9b0fbb7cf32d,0xbb19199bbbb372df,0xcb1b1bcb559dbbb1,0x11335bbbb5aabbbb,0xcb1bbb7c71b472df,0xbfaff8feb0deb0d1,0xbbb572dfbbbb99b9,0x559db0b10b19199b,0xb5aabbbb0b1b1b0b,0x76b672df113359b9,0x1b33ea0e8ba19d0b,0xea8ba1b1ba31b1c,0xb71bd72df553a8b3,0x1b21bba3af3a9b59,0x9bcb3be72df2b8af,0xdf3bf72df1bb3a00,0xa0a9be22df09b222,0xf202df1bbad32df3,0xb41b1b4eb73b182d,0x82df6c6c3a41b1ba,0x1babab4b1bdc71b2,0xb76b482df302dfa3,0xc1df1b1ba41b1b46,0x582dff7fbb18b3ab,0xab5b1b2b1baec71b,0xb6b6b76b682df18b,0xdf2b18b8b5b6b2b1,0x6c1b873b782df402,0x21b6c8b3a6c1b4ab,0x6c1b1ba873b882df,0x982df241bbab41ba,0x4b44a41b1b4eb73b,0xb73bb82df241bba0,0xedbb1bb8b44a41be,0xb07f1328f6bec71b,0xf00424213aaf6b76,0xf3b2c3b09b00502d,0xb8eb772c1e3bf82d,0xe03b041b1b40078e,0xc8832df0e04b09b1,0x2df004242d80df6,0x92df3b2c6b02c006,0x86b772c6b6b3b3b1,0x1df1b1b2c0076b6b,0xe02c02c1e03b0cc,0x51df042df86c84cf,0xb03b0e02021ba023,0x3b292df3ba3b0a0b,0xb1ba00780ea77a1e,0xabb0e0a1e03b06c1,0x3b0042024a42abb,0x2df3ba3b0a0ca0df,0x78ebaeb77a1e3b39,0x1e03b09c1df44a00,0xa9bfab32df0e0a0a,0xea8b1b1b553ea8ba,0xa8b558ba3a9b30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := decS stop_W 32 [0x5bd47172c9364717,0x7180a05384718203,0x538471820d05384,0x47182ab538471839,0x82019847172c9538,0xd34717390532b471,0x8a920193471820e2,0x9347183a20193471,0x69201934718bc201,0x347172da23d34717,0x8224d534717a9da5,0x5347173903b53471,0x73a27903471826bd,0x627d717205319d71,0x67172034c6717203,0x720f5d8671720fa8,0xfc3671724b08671,0x6718a920fa367182,0x2dc0367176920fa3,0xb0367182c9036717,43300]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 580 [0xaa3ba0a08b0022,0x33a00f22dfa003b,0xca1b2c1baa8b0e0a,0x1b2ba2bbb2b1baa2,0x1ba5575d0ea77a5b,0x335abb50eabbec1b,0x79b0eb07702dfabb,0x76af832df9b078d,0x32df9b078d79b0eb,0x8d780eb0708b8cb9,0xa03afa55b32dfa07,0xf2f952dfbbd32df0,0xae9fbba8f8e1dfbb,0xebb2dbbabb30fbb,0xba62dfbb4dbbbb5b,0xbbbb41fbbabba5db,0xf786bbbbaa2ebb4d,0x1df61b5787eb792d,0xfaa0a0e02029bfac,0xb3b2b3ba80ea322d,0x72dfa005b3b2b3b2,0xb330a003b0e0cca8,0xaa1b5d922df76fab,0xa5b2da22dfabb5ec,0x5db22dfa54becaed,0xc22dfabb591fec1b,0xb5aabb5ec1df6b5d,0x2b65b62ba1e5a8b8,0xa8ba5a2ba52ba665,0xaa55a66a55a8b8b5,0xc63a5995a2c0c5a5,0x1f65a3a53a665361,0x44651b5780df08bf,0x957b57b3b05a04b6,0xb95a37b536655a59,0xbbbb54b6b1b2b5,0xdfbd133110e2c133,0x2c2b2c331e011142,0x14b1e314b2b2b331,0xe2bbbbb332bbb00,0xb334b6d2b9b4b2ba,0xbbb5b1d12df88bbb,0x3770e1bb2e15b5bb,0x2dfbbbb1bb3bb3bb,0xe1e4f19b11bbbb84,0xe1bbbb1e12df19b1,0xb9bbb133770e1bb1,0xb9b19b1e160f19bb,0x4f1bb1e1bbbb14b4,0xf19b11bb1bb9b334,0xdf3302b9b4b19b60,0x12df2b942df3be70,0x2b00e2b3be70df8f,0x9b8242df2ba42df0,0xbb1bad71bd92df3b,0x42df1e01bb8b76b1,0x2b2b4e31022df2bd,0x4b4b33003319b19b,0x9b122dfc8fe42df,0xf9b9bdaf9b3b3b4e,0xdf9b8b001e9b342d,0x3bb1bb7c1dfdce92,155]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := decS stop_W 32 [0x71d37172c9538717,0x717205c3d3717205,0x4b019371720fa193,0x537172790fa37172,0x7260e05371739c90,0x6476d172053470e1,0xea17203676d16203,0xe0534ea170a0534,0x48c17390534ea178,0x869203648c182086,0x447d182053ca48c1,0x208649b1790e2053,0x649b182798649b17,0x9203649b1859d203,0xb17f2d203649b186,0x790349b182019349,0xb173a20349b173a2,0x364a0e172790fa39,0x6d172036406d1720,0x208640c170a03640,0x203647bd17]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 872 [0xb3b1df9b004b4b00,0xb3b7b7b9b8db1df4,0x342df4b9b9b8baa3,0xafbd33f6f1009b9b,0x8b1e311dcfbd0e1e,0xe9b8fb1df8b008b,0x2b1ebb2b2c3b3b00,0xb2b2b1df2bbb5b2b,0xbbb33bb3bbd92df2,0x3bbb1e2babbbb2b2,0xbb1e2b1ebb2b2c3b,0xb3bbe92df8c1df2b,0x2babb0e2b0ebb33b,0xbb9bb3b3bcf0dfbb,0xb2b2b1b1b3e2bbb9,0x3bb3bbbb842dfbbb,0xb008becbb3e2bbb3,0xc1df008b007b1e07,0xb742df0442df2e00,0xbb007b8b7b8b1e07,0x4b5535330e5bb5bb,0xfb2fb20e53355bb5,0x1c5b9dbdb957b57b,0xb5ab66ab36635b1c,0x1b01b1e042425a7,0xdb99a5b5b0e3ba5b,0x1b1bab32239dbdba,0xfa00cba003b03bab,0xe01b01b0a0a00c0d,0xb01b01b0acb3b1b0,0x1b01b01b01b03b03,0xdf1b3b1b1b01b1b0,0xdfaacba1b3b1bf42,0xe01e1b009baa0c0,0x3b1b1b3b1b3b1b3b,0xc0dfa9bacb9b1b1b,0xbe6f87b42425e1b0,0x70e48d3b7000e787,0xe766eb0eb7b03b3b,0x7b7b62621e77b7b2,0xe28d3b7000e784c,0xe766707b7b03b3b7,0xc7b7b4242777b7b2,0x70e48d3b7000e784,0x2e74470eb7b03b3b,0x65f8818181e77b7b,0x9b11a5b885b9b9b8,0x770b1eb9b11ebeba,0xb9ba7f9ba9ba880b,0xdf044a0b7aa88229,0xeb052df9eb09a052,0x9c9e1dfeb8eb8ab6,0xbbb30fbbbb5b9b9b,0xb115b5ba5b11a5bb,0xb4d0b770b180e5bb,0xb9b8a3f9ba9ba0eb,0xb152dfbbbb4bbb89,0x9b9c7bfcb8cb8aab,0xbbbf62dfbbbb5b9b,0x76b8895b5b95b5bb,0xbbbb352dfbb4d6b7,0x88bbbb89b9b89b9b,0x2dfab1baec5c82df,0x6b2b0b5edabb2b25,0xb8b6b507fabb8b5b,0xa2ba2baa3b2c3bab,0xdfa3e2ba2d0eadda,0xa2b2ba1e2becac82,0xb252dfabbaaddbba,0xddf0df4b6b1b5b9b,0x2bbe1df3b3b0ebb2,0x5b92d99d22df2b4b,0xbec252df6babab5b,0x152df2b2b4b0e2b6,0x2b2bbbbb4b0ebb2d,0x2e2bbb9bb9bb3b3b,0x52dfbbbb2b2b1b1b,0x23e2bbbbbdd1ebb3,0xbab1b1bab1b1b424,0xbab2b2bababdbdba,0x50e1b5a55ab1b1ba,0xb3b5b01bab2ab2a7,0xbaba5ab9dbdb95b3,0x1b0e0a00ab00e20a,0x3b01b004242a70e0,0x1e049b545ebeb71e,0x8eb8870e01b0e04b,0xb110b5b775b77eb,0x4ba70b770b0b110b,0xab2ab2a0e755774b,0xabab5ab3b3bab01b,0xab5a5aabdbdb5db,0xe01b0e0a00ab00e2,2672]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := decS stop_W 32 [0x9ad17ba03647bd17,0x7203648bd1720364,0x8641b1720364aad1,0x1b1820ca641b1720,0xfa361b172790364,0x86d1824b0361b172,0x36486d172790364,0xc417206ec9bd4172,0xbd2036ec4182086e,0xd417692036ec418a,0x2053e5d4182036bb,0x641720835d6417a9,0x8208b4c64172084c,0xc641840d2034c641,0x2034c64183ad2034,0x172090d56d641769,0xd864172000da6d64,0x41720fc864172071,0xa3d8641720c3d86,0x864172090d864172,0x20da864172019]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 961 [0x543b3b401b004242,0x52c52c46b6b56b44,0xb870e01b0e02c1e0,0xb1bab1e1b42421b1,0xbdbdb5dbabab5ab1,0xb1b1bab2babab2ba,0xab2ab2a750e1b55a,0xb3b3b5b01b01b03b,0xbaba9dbdb5db9955,0xe03b0ab00e20ab5a,0x1b1b4242a70e01b1,0x336b3dbdb331b1b3,0x551b1bab1b1bab6b,0xceb8eb8a750e1b5a,0xb1175b775b774c4,0x770b10b0b110b0ba,0x779b9b35f7a1e70b,0x1beb1beb1ba0e755,0xb50b99591b1b91e,0x1b1b0b50b0bbb9db,0x9b5e1f70e51b1b0b,0x5b95b692dfa71e1b,0x7a5652df2bab6b2b,0x59955b5b1b1b00a5,0xf51b50e1b331b1b9,0x1b9b5ad7551b652d,0x19f2e53531e50c1b,0xdf1b1b0e5a559b9b,0xf3ab6b2b5b95b692,0xe1b4242a57a5752d,0xbdb5db33531b1b31,0xab1b1bab36b6b33d,0x8a750e1ba0e51b1b,0xb1e1bb4e188cb8cb,0xcb119bbbb90e133d,0xb2e188eb8eb8cb77,0xb0e15bbbbb5b1e1b,0x30b770b0e1dbdb1d,0xab1bbbad711bbbb3,0xb42421bb8b0b71bb,0xb1b5b551b1b31b31,0xb39dbdb5db9955b1,0xc51bab1b1bab3aba,0x6068b1b6c1b4cad4,0xe8cb85b85b2e8ab2,0xb9b881811e8cbcb0,0xf52df9b829b29b29,0x1c5b29b2eb25b89b,0x770b5b5b89beb85b,0xbc9cbceb8eb0e80b,0xbb88bbbc9c5bbb5b,0x4b9b10f9b10f9b9b,0x85bbc9b062df9bbc,0xbc1185b1c5b4b0e1,0x8cb0e80b770b5b5b,0x88bbbc9c1a10eacb,0x9b4ba10fa10faabb,0x1191c94b1db1899b,0x4b4b2b8bccb77cb9,0xb4bab5b1b2b1b4b5,0x52dfab1b40f540f4,0xf2b1b36bab0b2b5,0xe1cb8cb81fe1df8b,0xdfbbbb93bb3bb35,0xe1db112ebb9bb91c,0x788cb8cb8cb77cb2,0x733e1c4f70e1714c,0x7979162dfbb79373,0xb8113e72e1db110e,0x19b5e199b98cb9b9,0xbcb5b9b5bcb9b9b8,0xdb9bcb9bcb1e1cb9,0x15b1880b770bdb11,0x2df5beb5b3e8cb5b,0x62df0e8282cb2824,0xe89b99b988462df3,0x9b80b770bbb9b9b0,0x1eb1cb9b0ecb9191,0x9bcb5b9b5b8b0e9b,0xbdb9b9bdb1e9bcb,0x4e85b9b5b0e80b77,0x98f4b2e8cb228181,0xe5b1e85b95b98cb,0x810f1df0b770beb8,0x3115b15b0e1eb8eb,0xb30fbbbb5b3bb3bb,0xdb1db1db0e13ebb5,0x9c1f1df0b770b1e1,0x8eb8bbb2f562dfbb,0xbb9cbbbb9c4dbbeb,0xbbdd0ebb885b9b5b,0xe91df0ebbf62df5e,0xb1bb15dbbb62dfbb,0xe5bbb1885b85b15,0x8cb4ceb80b770b18,0x9f789f1e7eb26fbb,0x5b5773fbb10b10b6,0x7bb7db9db90e75b7,0x770b110b7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := decS stop_W 32 [0x864172000d86417,0x64172dc0864172ab,0x4160a0864162c908,0x16ba08641620d086,0xab0cbd6417390864,0x64162dc0dbd64172,0xa030d641613d030d,0x64162c90a1d64170,0x724b0ca64173902b,0xe3641720b0e3641,0x69d2090d3641820c,0x6418692090d36418,0x201936418a920193,0x41769201936418bc,0xe0e3641720d0e36,0x364172079d364172,0x720f0e364172089d,0x1d364172031d3641,0x1720ebd36417ba03,0x3b3641720fbd364,2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 1041 [0xe1714c788eb8eb8,0x5b33110b10b1c4f7,0xe75b75b072dfbb7,0xb1e1db1db1db0e1,0x9b7eb9beb8770b77,0xb775710b10b9b3af,0x1e73d9b79b775b75,0x9beb89b8110b110b,0x332e19b2e19b11eb,0xb4e19c5b9b5b9c9b,0x4beb1eb19b80b770,0x9bd32df9b222df4b,0x1cb9bcb9b9b342df,0x5bc91df9b229b1eb,0x9b81e9b2a1df5b9b,0xc0e888f80b770b9b,0x1f9e7cb9b9b85e74,0x43e789b9b832df7a,0xe87af85e789e7477,0x9e7cb9b9b85e7cb0,0xe789b9b932df7d6f,0x3cf87e789e727723,0xb81e76b776bcb0e8,0xe76b770e6b77cb8c,0x1e7856f84cf7f9f1,0x776b776b476b476b,0x40e7470e6b76b76b,0xf84ccb89e71e81e7,0xb32df70afbe7cb63,0x89e747743e7883f8,0x8b9b78b9b9b8b7e7,0x7979578b9b9b8b9b,0x9b8115e7db9b79b7,0x9b1e19b11cb9b9b8,0xdb1e19c99b9332e1,0x2cb00fe29b77cb11,0xbab22ab2200fe00e,0xb9b0b9b0e3bcb3e3,0x9bebeb89beb0bebe,0xfe0de202e2ebcb,0xe782e75e3b422422,0xb9b1e8b9b9b89b85,0x89b9bcb9b8b0e9b8,0xe9b3a1df99b9229b,0xe1b9b778b9b9bdb1,0xdf7577ae1b1af00f,0x3e1b593f59bf5cd0,0x1df2e77e1b41b1b4,0xeb0ce7f3e1b71b39,0x959331e59b0e5eb5,0xb0b50b50b11ef0df,0x20b1b1b0b59b3d59,0xb22003030e022424,0xbdb9db90e3b5b3b5,0x2ab1b1bab2288aab,0x3b83b33b32e3b424,0x1cdb1c3b0cbb3b8b,0xb1bab25b5b28bbdb,0x1bbad71bd82dfab1,0xab1bb0b7edab1bbb,0x2b1bebfd92df8b1b,0xb8bb7c54a1df2bed,0x4a1dfab5b1b2b1bb,0x7f2bab1bbb8bbec5,0xb8bb0bab5a1df2b0,0xb42428b5b6b2b1ba,0x31b1b31b31b551b1,0x1b5b1b5b50e1b54b,0xb33ab4b7db9db90e,0x2424b1bab1b1baba,0xb5bb31b31b0e51b4,0xcdb1c1b4b51b50e1,0xbab6b336b40f7db1,0xb5542421b1bab1b1,0x5b1b5b50e1b31b31,0xb9db9591b592df1b,0xbab3abab3ad7db5d,0x51b42421e1bab1b1,0x51b50e1b31b31b0e,0xdb1c51c0e1b692df,0x36b6b3ec7db5db1c,0x8b241b42ab1b1bab,0xb3ab3ab8b71b1b42,0x1bab8b1bab51b8b8,0xabdbab0e1bbb1bab,0xe31bab1b1bbb7db,0xb1bab28b0e1bab8b,0xa3a6d71b1babbb2a,0xb4b1bab51bcbfbb3,0xdbab7ab0e1bab1ba,0xb1b1bbb7dbbbdbab,0xcb0e1babcb0e21ba,0x79f241b421bd02df,0xc02c2c0df71b1b42,0x1b451b66f042df02,0x1b41b4ec0df892df,0xb2c0df6b46b4740e,0x1bb3f1e1b2c0df76,0x28b2ab1bab2b3f1e,0xb3ab3ab8b71b1bab,0xb91b5b1b5b51b8b8,0xb33ab1b1bbb7db9d,0x40e21b4223b1b1ba,0x3434003b0221b2,0xdb9db93b5b3b5b22,0x1e1bab1b1bab2287,0xbb1babbb2ab1bab2,0x51babaaba6d71e1b,0xb1b5bb92dfbb1b5b,0xbbbdb9db9792e1b5,0xb0e21bab1b1bbb7d,0xbb0e1babb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := decS stop_W 32 [0xe364173903b36417,0x17211e0364172001,0x1e03641720cd0364,0x6417229d03641722,0x231e03641739c903,0x36417241e036417,0x71cd79036417251e,0x90364170a7903641,0x417261e036417397,0x1cd036416271e036,0xe03641675d036416,0x36416bad03641681,0x6416bb036416a0d0,0x172035bd4162071d,0x307d417279032cd4,0x72790335d41720fa,0x538418279034c41,0x84172019841639c9,0x7279fa84162790fa,0x3a2790841]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 1106 [0xb42dbf241b421b1b,0xf70df71e1bb31df1,0x992df1b3b51b4a4a,0x72e1b3b1b3bc92df,0xdf78f70dfeb7eb0e,0x2f1e1b42f1e1bf70,0xaa36b36b6d742424,0xdb90e1b5b1b5b51b,0x2b2bab1b1bbb7db9,0xbaa9b742421b1bab,0x1b5b1b1b51b36b36,0xbdb9db9799b71b5b,0x2ab2b2bab1e1bdb9,0x5b2234341e04240e,0xb9db9799b73b5b3b,0xb1bab1b1b22db9bd,0xab9b8b9b74242ab1,0x71bab1bab51b3ab3,0xb9bdbabdbab7ab9b,0x240e2ab33ab1e1bd,0xe0542df9b0e024b4,0xb3b3b2203031b9b0,0xbaa9b3b4b3b5b3b5,0x2db9bdb9db99b989,0xb223b20ab1b1bab2,0xb028b42248b41e28,0x48b400442df0e03,0x78a52df1e3b22004,0xb2288b88eb7eb78b,0xb43432241b1b48b8,0x2034349b409b0028,0x9b49b9b3b5b3b5b2,0x1bab22db9bdb4db4,0x1b428b241b42ab1b,0x5b71b3ab3ab8b71b,0xb9db9bb70e1b5b1b,0x2ab33ab5b1b5b1bd,0x36b36b6d71b8b424,0x71b1b8b1bbb1b71b,0x1b5b1bdb1cdb1cbb,0xb23b3bab2b2bab5b,0xe3b73b03b03e3b23,0x9b1e73b1b9b3b9b0,0xe1b3b3b89b727272,0x3b02e3b42423b3b1,0x1b9b3b9b0e3b73b0,0xbeb4eb4749b1e73b,0x3b1b440e1b3b3b89,0x423b241b423b1b3b,0x3b02e3bf92df3b3b,0xcaf3bcaf0e3b73b0,0xeb4eb47481e73b1b,0x423e1b3b3b1b1b88,0x1b71b3ab3ab9b742,0xdb1c71c9b71b1b9b,0x33ab1b1bdb9bdb1c,0x3b9b0e3b8b4343ab,0xb3b9b3b3b34349b4,0xbdb1cdb1c9b1c0e9,0x2ab1b1bab3b3bdb9,0x3b0e200fe0de202e,0x2fe25e1b82e75e,0xb82e75e3b0e200fe,0xe200fe002fe25e1,0x2fe27e1b82e75e3b,0x2e75e3b0e200fe00,0x21b6e23b3e27e1b8,0xe3b0e2ce03b1e04e,0xb2202e27e1b82e75,0x3b1e01b5e21b6e23,0x1b82e75e3b0e2ce0,0xb8cb9b9b2e83e17e,0xcf8e1cb8cb8cb9b9,0x9b830d9b39b85e1d,0xe1db1cb8cb89c9b,0x4c9bcb9b4c9bcbdb,0xa55d757706fe1b9b,0xb1c0e1b1c2e1b5a5,0x5b5b5e1b5d2e75e1,0x1e1bbb0e1b991e2b,0x770e6b776b2b2bbb,0x1e1b6b6b2b2b6b6b,0x6b5bb1e6b76b51b5,0x56b5b5b51e1b336b,0xb6b6b5bb6b76b6b7,0xb9b23b29b3b9b0e3,0x3b3b91e3b2b2b3b4,0xb21c5b25b3b5b3b9,0x9bf52df9b9b3b1b5,0xb5b3b3b9b229b29b,0xb2b9b2b2b9b2b2b5,0xb5b2b5b2b94b9b92,0xb9b1b1b5b2b1c5b2,0xb9b10f1e9b062df9,0x742dfcb828b2b2b9,0x1dfce1dfa52dfacb,0xbb5d1dfecf4d4d2f,0x62dfbbbbd9f662df,0xf862dfbbbbc51df7,0x5dd0f962df5dbbf4,0xbbbf5fbbf4d30fbb,0x9f4d4dbbbbd1f4db,0xbb4de5f4d5d4dbbe,0xd2dbb2d0ebb1c0df,0xbbbb5dbbc62dfbb2,0x2dfbb4dbbbbf62df,0xdbbe62dfbb5dbbd6,0x99cb8cb84d3f1df5,0x842dfbb4d5b5b94d,0xbb4dbb4d4dbb84d8,0x8bb4d2e5b4d1e977,0x4d30fbb4d4dbb84d,0xf86b776b5b5b77bb,0xb2e81e984d884f1d,0xe5b3e96b776bcb8c,0x6b4d84d8352df4d0,0xe90e5b4d2e96b1e7,0x6b4d84d8f62df4d1,0xc9cbcb6b776b6b77,0xb6b74b152df9c4bd,0xb70e6b5b5b1e92e5,0xb6b0b70b6b6b70e6,0x5b5b0b70b0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := decS stop_W 24 [0x34172000d391e417,0x205b1e3417205a1e,0x2d341620549d3417,0x4172790fc341720e,0x990d34173a20a3d3,0x17279090d3417201,0x2019341727901934,0x34173a20193417a9,0x6920193417bc2019,0x3418692790fa3418,0xd053417f2d2790fa,0x739c1e05341739a4,0x34162e3d000d341,0x791d279034172e3d,0xfa361620dafa361,0x23cd0da364739]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 385) (nx := stop_x_6) (decHints stop_P 781 [0x2b873b3b1b3b1b3b,0x5b95b1c39335b95e,0x1b6b2b2b5b9795b8,0xfb2fb2aa1b1b6b1b,0xaadb6db6dbadb0ea,0xdb9fbfb95b1c1c5b,0xfb9fb9fb2fb2db66,0xb554bcb5cbdb6db6,0xb8bdbdb8b5b1c1c5,0xfb9fb2fb255db66d,0x52df59bdb6db6fb9,0x7bdb5b1c1c5b1e5e,0x2fe2db66dbdb7b,0x2df821c221c200fe,0xbb5e3ba8a88a8a26,0x670df22ccbb972df,0xba42df5b5b2b2b3b,0xf8992b2b452df2b2,0xf0df288462df362d,0xb223b2bb0e3b822f,0xb223b3b2b2b3b1bb,0x21b88cbabab001e3,0xab2ab3bab3b5b5b2,0xb3b1bcb1bcbab2ab,0xbb3bcc3b2b5f1df3,0xbba1c0dfbbbb5e2b,0x2b0ebb33bb32dbba,0xe2becbbd82dfbb1e,0x2b5b5b0e2b6f1df1,0x33bb32ebb99bb92b,0xbf2b2b1b1b2e2bbb,0xb2b2bbb3bcc3b2b6,0xebb99bb91e2b5b5,0xbabbadd1ebbf62df,0xb2b2b1b1b3e2b2db,0xfcfbf1dfecbb07fb,0xfcc3bcc3bed492df,0xdf67fd92df5d332d,0xd52ba2b0ea76fe92,0xebb5da62df5d55e,0x5dabba372df472df,0xbbec2bed2bbbbb2d,0xf1dfaaec2bed2bbb,0xe2bec3bcc0e3b2bc,0xb62df2dababedab5,0xbb5b5babba0ebb2d,0xcaedababbbabbbab,0x2becbb07f0ebbabe,0x12dfba1dfdf1df2b,0x32dfcc3bcc3b55fc,0xba2bad5f252df5d4,0xb5dd62df5d55ed52,0xb2d5dabbadded0eb,0xbbb0eecbbecbb1b1,0xdfbbbbec2b07f2bb,0xcc3bcc3bca1dfef1,0xdab2ba2ba5d532df,0xbb5de62df5dababe,0xabba572df672df0e,0xf2b07f2bbbbb2d5d,0xbbbb0eecbbecbbc3,0xbed5b95772b652df,0x72b752df2b592df1,0xb692df1b07f5b957,0x248b42780df8b6b2,0x54556c8b542780df,0xbeb7eb75d52df554,0x464643bc7f3b4543,0xa42427b7b57b7b5,0xb43beb6eb61e70eb,0xb3b1b3beb662e743,0x5e2beda92df3b3b1,0xb4dbb878162dfbb7,0x5b1e2bbb33bb3bbb,0x1b1b2b2bec1b1bbb,0x1b3b1b3b1b3b1e2b,0x1b3b1b3b1b3b1b3b,0x72df700fe2b1b3b,0x1c781cdd1c74d878,0xbbb1e2b71b1b74d8,0xb1bec1b1bbbec1b1,0xb76b2b2b1b6b6b76,0xe6b91b91e6b570e6,0xb5b5b1b6b5b5b1b1,0xb1b51b08b01b01b6,0x8b71bbb1b5b8b5b8,0xb1b8b8b6b6bbb799,0x1bae03b001b1b331,0xbf92df3b3b03b8e0,0xe03e1b82e73e04e3,0xe8b48b48b8b3e1b5,0xbeb8b1e1b8b0e1b0,0x21b8b1e1bbb4cebc,0x1b1b41b1b4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((((((((((((((((((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8) ++ stop_d_7_9) ++ stop_d_7_10) ++ stop_d_7_11) ++ stop_d_7_12) ++ stop_d_7_13) ++ stop_d_7_14) ++ stop_d_7_15) ++ stop_d_7_16) ++ stop_d_7_17) ++ stop_d_7_18) ++ stop_d_7_19) ++ stop_d_7_20) ++ stop_d_7_21) ++ stop_d_7_22) ++ stop_d_7_23) ++ stop_d_7_24) ++ stop_d_7_25) ++ stop_d_7_26) ++ stop_d_7_27) ++ stop_d_7_28)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15) stop_l_7_16) stop_l_7_17) stop_l_7_18) stop_l_7_19) stop_l_7_20) stop_l_7_21) stop_l_7_22) stop_l_7_23) stop_l_7_24) stop_l_7_25) stop_l_7_26) stop_l_7_27) stop_l_7_28)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 920 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := decS stop_W 32 [0x2903d82036414cd7,0x5347103d8203641,0x15cd820364103d72,0x203641d1e7205347,0xe1e72053418999d8,0x3641d9f3d8203641,0xf1e8203641f3d720,0x36416cd72053471,0x599a72036417cd72,0x205384599a820364,0xf99a8203641299a8,0x3647b9a72053409,0x99a8205341899a82,0x3471499a8203641d,0x99a720341499a720,0x20364099a7205370,0x919a7205384099a8,0x920364719a82064b,0xea19a8205384719a,0xa82086419a720534,0x5349a7279036419,713]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 1905 [0xb25b2023230e2424,0xdb2dbdb1e25b0e23,0x24870df421e49922,0x41e3b4e4be002fe4,0xbaa5e48eb7eb771e,0xaab8f0aa02f4ba0a,0x1aa2ba3c1df2b0bf,0xa95f9bacc1dfaa0e,0xc0f1baa4b1b1ba4b,0xaa5577aa3daa71ba,0x9b550ea7d4ba1b1b,0x500558c8b50a9b55,0x52b332ba110e5aba,0xb57b67b67b558b8b,0x1b1ba1e51b7aa757,0xb5a0e57b0e5660e5,0x21b1b41b441b1b21,0xb5b1b5c1b1b3b3df,0xdbdb1b1b91b5b2e1,0x1f1b1b991b1bdb1b,0x5a53d757709fe1b5,0x3d2e75e1b53e1b5a,0x359dbb5058b05e1b,0x554b52b332bbb553,0xb0b957b57b67b67b,0xb5599bb0e3c5990,0x24245bb57b550b66,0x4db41c1e4023230e,0x4cb0e2cb0e21c4db,0xe002fe424a80df42,0x6b76b1e41e6b4e4b,0xa5fcb77aba75e41e,0x9119cba7732df877,0x66a77179b193c3c9,0x5a1b551b7550e74c,0x9ba773d7a66779b5,0x1b41b23b77c5f1e7,0x2b1b2b2b6b2b23b4,0x1c6bdb6bdb6b1c6b,0x4df0e1b184df0e1b,0x3b1b3b1e6b8e2b08,0x2b6b02fe2b1e6b1b,0xb1b3babbe6b76b5e,0x1b382df2b2b1b3b1,0xe6b95b5b9a82df6b,0x32f55bb1e1b6b1b0,0xb5e6b56b7d0f6bbb,0xbb1e6b70e6b1b6b1,0x41b21b6b6b770e6b,0x1b31b30e1b21b41b,0xb1c6b6b1b6b244df,0xb1e6b1c6bdb6bdb6,0xb1e1b5e6b1e1b6b1,0xb590f5bb1e6b76e6,0x9e6b75e6bd0f6e6,0xbb553350bbb5058b,0x60c55354b32b332b,0xbbb95bb0c550c60c,0x60e599bb0e3c599b,0x21e4245bb5bb2e56,0x2db0e25b0e23b25b,0xf0e2284df0e292db,0x25e4970df424d74d,0x48e03b1e02e426e4,0xeb7eb771e41e3b4e,0xb2023230e2426e48,0xb2db0e25b0e23b25,0x426e426e421e492d,0x71e41e3b4e4be04e,0x4ab4ab7e48eb7eb7,0xe422e426e424ab42,0xb1e46e23b2202e26,0x3b4e4be0ab0e424a,0x48eb8eb92f81e41e,0x4282880b80b80b5e,0xb8cbebeb0e84cb42,0x8080b880b2eeb88c,0x4ebeb3b443b7b7b0,0x7b7beb8892f88466,0x4a420244b4202eb,0x81102b03b2b0330e,0x44b42204b04b09b0,0xb876b3b3b6b04b24,0xb1b1bab00774b0e0,0xb004b1e04b03b00a,0xb10b424284b2e04,0x2cb0e7beb11eb0b1,0xf87b0e07b7b27b7b,0x4ebeb3b443b87b21,0xb7b0b7b7bebeb466,0xbebeb7b887b7b0b7,0x4ab45b4ab5bab447,0x2e4245b2e45b2e42,0x21b224e402e24e42,0x4be0ab0e424ab40e,0x1e6b76b3e41e6b4e,0x4a42724cb42725e4,0x93c3c99119a11787,0xbcbfb22877cb79b7,0xab6b70b0b0e72fbf,0xab66ab0b000b6bab,0xe782c0e78778cb88,0xb24cb423b277a4f1,0x2b2b3b6b6b4cb423,0x95b5b95b6b6b5b3b,0x41b26b3bcb3bcb3b,0x6b4b3b003b223b0e,0xbab0b0b6b0babab7,0xb3b3bab6b6bab6b6,0xb6b6b3b6b3b1b6b6,0xb6b770e6b4b1e6b3,0xcb2c3e02b03b2b6,0x6c080a00330cba1e,0xc0083bab005c0bb0,0x1e06c0022f3e01b2,0xb6b0076b6b704b5c,0x6b05b004b006b1b1,0x90e03033e05b0e0,0xb0e0cb0e0905b05b,0xb1e03e6b5e06b00c,0x9e06b6e01b9e01e6,0x6c40e0303009e6b,0xb008c2e06c7e040e,0x4b8e0fb0e0fb8cf,0xe022f2e02c882c7e,0x1f1e082f08b558b0,0x8b5e08558b87b7b8,0xab434ab3ab447b55,0xe426e423e43430e4,0xb40e2d5f6e23b224,0x5e03b1e0ab0e424a,0x1e41e3b4e41e082f,0x10b5e48eb8eb13f8,0x4cb42eb11eb0b10b,0x82ebebcb88cb4282,0xb880b84b82828bcb,0x43b7b7b881f08080,0x13f884664ebeb3b4,0x900e0beb7b7beb88,0xb0e03030e0901010,0xe0cb0e05b0e03b05,0x2e03b9e00b00bcb0,0x3e0b00e0b0e0cb,0xe01e0b82e70ab0ab,0x6b3b6b1e0b2e03b1,0x242c4202005e0b3b,0x2b03b2b03304a420,0xc425c0bb06c08110,0x3b0082f00420242,0x3b2c6b04b5c1e06c,0xb772c6b6b3b3bd1f,0xb1b1bab0070b0b80,0x891f0e04b1e03b0a,0xf8eb8b08b0eb7eb7,0x8d70b00b0b708b81,0xcb42728791f2c06b,0x99119a1174a42724,0xfb277cb7cb793c3c,0x78cb87b21f87bfb2,0xab8d6b70b0b1e787,0x6ab00b0b06b6b70e,0xe0b777b7b1e7ab6,0xb5b6bcbeb171eb77,0xb0e7eb975b6b0e7e,0xbcbeb77cbeb779e,0x6bcbeb8eb13f80b7,0x8eb0e7eb76b0e7eb,0xb70e0beb92f8cbeb,0x7a4f1e76b776b0e0,0xab76b1e0b84b891f,0xe0b776b776bab76b,0xb5b3b2b2b3b6b6bc,0xb9b3b95b5b95b6b6,0x423b249b423b2cb3,0xb6b6b3b3b6b3b4cb,0xb6b423b241b423b1,0x3b6b3b6b3b6b6b3,0xe6b4b6b4b2e6b03b,0xab0bab7ab6b6b770,0x6b6bab6b6b0b6b0b,0x8b22422400fe2ab,0x8bfb3e04b001e21e,0x1e2d5f23e0fb00fb,0x8b87b7b8b87b7b4b,0xb7b8b7b8bce288b8,0xab7b8b7bab8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 32 [0x957d8205347102e8,0x5347157d82053412,0x2c8205371292c820,0x3712a2c820534129,0xc82053418a2c8205,0x41492c7203471492,0xc8205341cb2c8203,0xc712c8205371092,0xc820364712c82053,0x4712c82023d34712,0xa90534712c82da53,0x412c724b053712c8,0x20534ea112e82036,0x1d5a7203641595a8,0x5371295a8205344,0x95a9203641295a82,0x341295a820538412,0x53471f95a940d05,0x95a7205341895a82,0x203615b5a7205318,0x95a8205341f6d5a8,0x3471495a8203641d,32]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 1777 [0xed3df550ba5058b0,0xbb52b2b50e352ba5,0x5a5a60c6a55f04df,0x1e599a0e3c599aa9,0x6565a5a55cb5a0e6,0xb00b7b0b6560ba0b,0xb552b332b1515058,0x11e1df0e1df554b7,0x3c910b0b11a866a1,0xe1a110b660b1193c,0x560ba0b656058b02,0x2b332b15150ba0b6,0x4dfbb55114df4b55,0xb0b11a1a686a11f0,0x50b1199a0e3c5910,0xaa0e1a110b0ba0e6,0xa2ba110ea0a4b05c,0xaf4babb1df2ba0e3,0x51ea556554ba4ba4,0x58b0aba5aa4b0ea5,0x2b50e352ba110e50,0x5a0c66a558b8b52b,0x5660e51b551b7aa7,0x58b04b0e5a2e5aa5,0x50e352b2c1158b50,0x4b5a0e58b8b52b2b,0xc1e52c52c2c6654b,0xa8b22a48b8b52c52,0xc3b2c880e0c28c8b,0xc8b8b3b3b0c0e20,0x551b7aa7a660ea0c,0x2caa8b668b56651b,0xcbba0c2c0e0c2c0c,0xd2dfaa6baa0a2c05,0xe55cafd2dfbb2eae,0x7aa2ca1b2c1b0ea0,0x5c5ca1b1baa557aa,0x1b01bab0e1b5abb5,0xb91b7f2df1b1b02e,0xdf1b1b91b5b1b5b1,0x5706fe1b7de1b9f2,0xe1b1e71e1b5a5a57,0xab2afba68caa2265,0xa3b3ea22aa8c8ba2,0xca0ca8ba3b3ba0e2,0x1ba0e5a1b7aa7aa0,0xc5c8ba0e6aa8ba1b,0xa0e0aa8caa0aa2c0,0x2ba110ea00aa8c8b,0xb8ba463df2ba0e3a,0xea0ca6a6a6550ca8,0x551ea552c0c6aa61,0x5a50c50c5aa8b0ea,0xdf0e54b0e5a5a535,0x3df55cd3df4b5bd3,0x75a660e5a60c6add,0x1e51b1ba1e51b7aa,0xa2c05a5a554b5a66,0xba2bad3dfaaabaa0,0xa11a2b2baa004dfb,0x2c1ba5cabe3dfbba,0xa84fbba1baa2ca1b,0x5577c0ea77a1b1ba,0xeabb5c5ca1b1baa,0xb50c3babb0e5abb5,0xa5a5bd3df556ba53,0xc6a55d04dfbb5355,0xa1e51b7aa75a5a60,0xa555c5a661e51b1b,0x3df55a58b58b55a5,0xdf0e58b0e5a5a5cd,0x6ae04df5538b5d04,0xb7aa75a8b8b5a68b,0x1e566551b1ba1e51,0x550c5a5a558b5a66,0xb0e5a5dd3df555ca,0x5a60c6a355e04dfb,0x1b1ba1e51b7aa75a,0x58b05a5a555c5a55,0x50e352bbb1158b50,0x624df558b8b52b2b,0xbb55bb5bbbb50c55,0xe5a5bb54b5567f5,0x1b1b21b41b41b21b,0xb594df0e1b5b1b7d,0x1bdb1b91b5b5b1e1,0xbfe1bfd1b1b91bdb,0x3e1b5a5a57c75770,0xb75e1b7c2e75e1b5,0x99119cba7aba787c,0xa776d1179970e3c7,0xd1b7550e74ca64c6,0x775a4b51b1b70e58,0x2077a4b1e77c7a66,0x2201b01b9cf01b2,0x8ebeb1b1e3b4e424,0x3304040c4f1b9b1b,0x700e0b002b03b2b0,0xabab441b40ab447,0xe404003b02e40404,0x606620e6062684c1,0x62620e68b0e680e,0x9e00e68b0e68b0e6,0x23f0602e6ae06e6,0xe61e01e684c84c1e,0xa4b07baa5caa7b5,0x1e3a110ea7b4b0ea,0x334af4ba7b4b7baa,0x3118b0ea33ab3300,0xb1ba1b3a8b0ea33a,0xb0abaab1ba1babaa,0x9baa1e11e2b3a0a4,0x3fc1dfec1dfaa95f,0xe0b111e2b3a04403,0xaba0e1baab3371a0,0xa0e3a3d10e32b3ab,0x9b50b70b71b4f2e3,0xf1a30b715bf9b8b5,0xe50c4b7b565656b4,0xc66a35330e54b7b1,0xa551b551b7aa75a0,0xb55a5331e5aa5ab5,0xd1bb4b0b70b78b58,0x96ab9ab6760b76b8,0x92e1787cb7abaab6,0x4011dcf79b793c3c,0x2babab2b13311704,0xbaba0e67ab0b330b,0x1a1a17171e1a11aa,0xb9ab771187f73e17,0xe7971192e7ab797a,0x74cacba0e1c42df6,0x1e7ab7dca112e711,0x4ccb4c2e7117ab3d,0x7177177143f4e7cb,0x5bab2b2b9e717171,0x1b3b3bab2b5b2bab,0x2b1b2b5b2b3b3b1b,0x2e1b96b1196b5b0e,0x13e31e2b0e3962df,0x1e2bab2e2bab4e2b,0x6b1b3b1b3b6b116b,0xb0e2b6b3e2b0e31e,0x6b16b16b6b16b176,0xa0b6760ba0b6761e,0xc99779a78b78b7db,0x8b8b778b8b7793c3,0x60b0b6a33a044077,0xb772b2b70eab8d2b,0x2e7a77ababa0e67a,0x1b292df172df1e1b,0xb1b1b3b072dfbb1e,0x5b95b2b2b5b2b6b3,0x2bbb1b582df1b95b,0xbd2f2b332b04402b,0xab0b0b6b0babab72,0x6b6b1b6b1bab2b2b,0x6b1e2b6b1e2babab,0xb6b776b2b2bd2f2b,0xb1ba1b0a2c01e2b6,0x3a6ba6b1ba1b6ba6,0xbaa0f2df0e2df3ea,0xb0a2bab1e3fd2dfb,0x3376b6b73a3a1b01,0x3a336b6ba0e1ba6b,3642]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 32 [0xf0d5a820341495a7,0x5371095a8205341,0xa5a8203641095a82,0x64b915a72036414,0x715a920364715a82,0x90534715a8205384,0x15a720534ea15a8a,0x20da36415a820864,0x415a82ab036415a8,0x4d053415a8279036,0xa728cd053415a825,0x3d4122e820fa3615,0x53ec4132e820535,0x7d82053412967d82,0x412942e820534716,0x205341b0d7a82053,0x97a82053409597a8,0xb91597a8205344a5,0x2053471597a92054,0x97a820531aa297a8,0x471297a92054b912,0x8205371297a82053,0x6905341297a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 1824 [0x1e1b005b2e2b5b2b,0xb6b5b6b96b36b300,0xe1baf2df0e1b96b5,0x1e31e2b0e39f2df0,0x1e31e2b1e36b2e2b,0x6b01b01b06b06b0,0xb69e6b2e36b6e36b,0x20eeb6eb68beb76e,0xbeb90eb2200eb0eb,0xb00bb77b792299e,0xb403300b0b044eb,0x6ab002babab2b40b,0xeb0e0eb00eb0ab6,0x2e0a1e08c0a0ebeb,0xa1e3a11aa47b4a4a,0x41e38b8ba7b8b7ba,0x40a48b2e08b0404a,0xa4aa433a3110508b,0xb4ab0e4ab4ab0e43,0x1e11e2b342402e4a,0xe2b341e38b1b8b1b,0xab8b08b010b0b11,0x2b440e3abab441b4,0x3a17f10e32b34404,0x3df01b22014c2e34,0x2402e42201b01baa,0xb1b8ebeb1b1e3b44,0xb2b03304040bb1b4,0x44ab4470b0b02b03,0x404003b0404404ab,0xb0075cb70084c1e,0x30b30b0bdb0bdb0e,0x3df7755b2e2b5b2b,0x1e10e3ec3df775fc,0xe0b8b08b01e2b1e3,0x1713ab3ab0e30b31,0x2b1e30e0b10b0b1e,0x5e0b1e2b2e30b3e3,0xbabaab1ba1b0a2c0,0x11e2b3aabaab1ba1,0xaaef3dfce3dfaa1e,0xa3a404033be3dfbb,0x71a1e2bf4f2ba2b3,0xe1baab3310b0b10b,0x3a3a1e32b3ababa0,0x58b50b70b7153f2e,0xb30b31bb404df8b,0x50c53fa30b76b8d7,0xe5a0e55ca565656,0xc6a35335e04dfbb,0xba1e51b7aa75a5a6,0x3355a55ab5a551b1,0xab9ab67687cb75a5,0xc3c92e17abaab696,0x1a4040116d74b793,0xb70eab8d2b133117,0xa0e67ab30b0b32b2,0xe72e17a170e1abab,0x5b6b0e0b4c0e7cb0,0xe792e7975b6b1e7,0x10be54df0e7064df,0xe76b776bcb114c0b,0x16b1e0bcb4ccb4c1,0x43f787f7717710e7,0xb10e0b1b4f153f1,0x776bab76bab76b0e,0x1b8b2e1bce0b776b,0xe1b51f8b1b71b72e,0xf8b041b402e1b8b0,0x3ab3ab8b71b1b423,0xb2b51b1b8b1b1baa,0x1b9d70b70b71b2b1,0x1b8b4e1bab33ab1b,0x8b1b8b3e1b71b72e,0xb71b1b40401b1bfd,0xb8b1b1b3ab3abaa8,0x68f71b2b1b2b51b1,0x1e1b0b8b0b70b0e7,0x6b3b1b1b3bab33ab,0xb2b694df2b1b5b2b,0xb9b1b95b5b95b5b2,0x1bc84df9b1e1bbb1,0x402b2b784dfbb1e,0x32b32e2b63f2b2b4,0xbd2f0e2b6b1e2b6b,0x6b6b776b2b6bd2f2,0xb0b6b0bab0bab7ab,0xb2002ab6b6bab2b2,0x77b792299ebeb90e,0xb76eb60eeb6eb64b,0x303040b40b1e08be,0x40b4ebeb0eb0e0eb,0x66ab00ab2bab2b0b,0xc99779a77b78b7ab,0x8b8b778b7b7793c3,0xba0b676db7b0b676,0xe7a773a3a4040770,0x7ab2bab2b0b60b62,0xb001b1b00ab66ab7,0x36b33e15b0e2b5b2,0x1e2b0e34b4df2e1b,0x6b01b01b01e31e1,0xb63f2b2b32b1e36b,0xab2e35e1713e34e2,0x35058b01e6bab0e3,0xe352b9119aba553,0xc6a558b8b52b2b5,0xb1b71e51b1e73e56,0xb277577c5a661e51,0xb115ab8b55335258,0xc558b8b52b332bb,0xb75565650c0c60c6,0xb661e51b551b7bbb,0x8b068f4b55bb6c57,0x52b332b4b5533505,0xb954b0c660c554b,0xb660b5593c3c990b,0x9b55dc0e54b0c50,0xb336330b656058b,0x5ed3df550e3550ba,0x60c55bb52b332b4b,0xb0b954b0c550c60c,0xb5599bb0e3c5990,0xb54b550b0bbb0e65,0x5058b00b4b5bb55b,0xb3352b332b4b5533,0xbdc954b0c660c554,0xc55660e593c3c994,0x269b55dc0e54b550,0x820b20b6860b80b2,0xc3b223b88ba00a28,0xbdb91e8aa4b7b7b0,0x8ab8b85babab5b9d,0x3c0df0c8abab80e6,0xb9b8aa8b0e84b1e8,0x60620e6822626829,0x846001df67b63e48,0x1e464644811880e1,0x8b7f88446460c2e8,0x8226268246446448,0xb67b63e4860620e6,0x441e84644db0e464,0x946446440e844646,0x4040c80b9890b80b,0x91e83b3beb00eb40,0xb5b3c3c5b8118911,0xe80b0b80e580bebe,0x8dd0df0c80cebeb2,0x7c0cb0c4884ebeb8,0x1df4beb6eb64b005,0xfb7f485c514b8b10,0xb54b56c461b4190d,0x332b15058b031137,0xc7f14b114b57b52b,0x15110c5114b4e188,0xb9590b3d0b99b50e,0x112b2b533150e310,0xb1bb1dbdb18ebeb8,0x50b550b115b3c3c5,0xd50e1bb0e151e10c,0x1a33aa5dc5a57c53,0xb7b11dcbb4b51bc5,0xbbbba04b4b07b4b4,0xb7b4b2b332b4b4ba,0xb11db114b4b114b7,0xb4bbb4bbb11bb0e4,0xb9b0b69b9b4b114,0x1159b0e59b50b656,0xb0b759b0c449b15,0xb66ab556babab6b7,0x1559b2e59b550c5a,367441]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 32 [0x8a7a92053712a7a8,0x53418a7a82053471,0x7a8203471497a820,0x41cb7a8205341e1d,0x7205371097a82053,0x914a7a8205341a7a,0x5341c0d7a82054b,0x17a720547b917a82,0x534717a869054b9,0x7a8690534717a8a9,0x348c17a824b05371,0xa82053ec417a8205,0x641b9d72dc053417,0x8205340959998203,0x59998205341c5999,0x34b9129999203641,0x9820364129998205,0x189998205341b5d9,0x2036415b99820534,0x2a998203641d9998,0x36412a998205371,0x99820534718a9992,542327178]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 1902 [0x5ed0df5058b03113,0xdf57b52b332b152c,0x14b114b10c0e1ed0,0x6c511dbf50c5440e,0xb0057c06c50e1511,0x14b42c0cfd0df0cb,0xc190df26f0c85c5,0x6860b80b2266c0c8,0x828c80c82280b20b,0x7b0c3b223b88b800,0xdb98442e8fd0df7b,0xb14415babab5b9db,0x80c2e8abab80e68a,0xc0e88b3e8190df0c,0xbb6c02bbbbb2b6c0,0x6b9bb96bbb6b9a90,0xb55aa3ebba33a6ba,0xbf79f1b81b8bbbba,0xb5b9bcbb5c1d0dfd,0x6bbb0e1bbb6b5595,0xaabb5bbbb52dbb6b,0x60b00b6a6bbbb5c,0x8ba00a28820ba0b6,0xa4b0c4b0c3b223b8,0xb5b9dbdb90e8448a,0x8ab66ab41145baba,0x8aa8b0e84b2e80c8,0xb6860b80b2264b0c,0xb88ba00a28820b20,0x8aabb7b7b0c3b223,0x80eab85b9dbdb91e,0xab80e68ab8b85b5b,0xbb0c8aa8b4e80cab,0xdfa08b8b008b8b0,0xc2b332b8b8ba0ce9,0xc41e1e90df7b7b0,0xc0c8b4b0c8b44b4,0xf50cb7f0c426f0c4,0xc1179f0c0c5190d,0xc0c8b118b0c80f6c,0x3130e120e58b5256,0x52b535352b5150e1,0xe58e1e0f0e5e0f0e,0xbfe10c2e58b88b81,0xb90b970fae52e150,0x3b3beb00eb404040,0xc3c5b811891191e8,0xb80e580bebeb5b3,0x4ebeb88eb80ceb0b,0x60b80b226cb0c488,0x2884b80c20b20b68,0xc3b223b88b80082,0xbdb98442e84b7b7b,0xab41145babab5b9d,0x1e80c88abab80e68,0x8b0e84b883c0df0c,0xb0b950e314b0c0e8,0x2b2b53310b9590bb,0xb10c510ceb8eb811,0x5b1bb0e151e1db1d,0x50b115b5bbb0e3c5,0xbb51bb110b0bbb1e,0xfe0bab0b0bab3e0b,0x1e51e7db0b0bdb00,0xb0c2e51e0c6b556b,0x10e51e76b556b0e0,0x56b5e56b556b5155,0x50c0e0b56b56b56b,0xb5bb0e57ca565656,0x550c60c60c15115b,0x1e51b7bbbb75bb0c,0x1e5ab5bb551b1bbb,0xb6bb551155bb5bb,0x15115bb0e54b50b6,0x759b0c550c40c40c,0x6bbb0eab56b70b0b,0xb59b1e5fd5bb556b,0xb5058b05bb51155b,0x7b552b332b15bb5b,0xe1331da0df4b554b,0xf1bb11bb50c510c0,0x514b0e151e14b5c7,0x6a62882080df59b5,0xa0ba0b6060b00b,0xc4b0c3b223b88ba,0xc0e84848aa201df,0x5b9dbdb91e8190df,0xab66ab14415babab,0x6c0c8aa8b884b0e8,0x7b0b6561331258b2,0x32b150bbb0b6560b,0x8484811bb57b52b3,0x1dbdb2e141410c58,0xe65ab115babab5b,0x2bb50e1511ababbb,0x2b332b151331258b,0x60b7b0b6564b57b5,0x840e81e10b4b0b65,0x4144b1e14b110c54,0x5b0e15db1db0e141,0xe65ab9b511ab5bab,0x41b41b20abab9b0,0xe2bab2bab2e3ab32,0xbab1db1db1ab1ab2,0x74df0e1b384df0e1,0xb01b01e11e2b4e39,0x7fe36b6b01b6b01,0x5e1716e2b05f2b2b,0x2260e40e6b1b6b6b,0x4b6860c60620e68b,0x550c4b0e50c463e4,0x4b0c4c1e4646444b,0xf0c4b446460c8b8b,0xe6eb2262e464431,0x63e4cb6eb64b6062,0xc0b0b4b4c0e0b4b4,0x4c440e0df4c46444,0x6444c446464bebeb,0x4b001b2e4241b2e4,0xcbebeb1b3b1b1b3b,0xbb3f554b44b41b44,0x4c0e0b4b76b1b1b6,0xbab441b41bab4477,0xdf2e44b44c431fa,0xb4c41b44dc4c4477,0xb0b7a1158b441b44,0x4b73f52cf4b70b70,0xba33a04b4b051f4b,0xe4b11dc2b90f4b2,0x6bbb4b4b444b9b9b,0x4b0e0b4b76b4bc9f,0x4b4bab1b1bab5577,0x56f554b554bdc73f,0xb0b6564b9b9b1e4b,0xc50c5dba0b3560b4,0x995794b0e54b0e50,0xc440c55cb593c3c,0x70eab56b60b0b657,0x66ab8b0b0b4b6b6b,0x574b1e570c550cab,0xb8bdc7db10b54b2e,0x10e787cb71170b70,0xb793c3c99119a117,0xb0b0e74c444c77c,0xb0b550b6babab6b7,0xe7bbbb774c7ab66a,0x2b1e1b79b1e783f1,0xa52dfa1b2b2b1b2b,0xa331b30e1b01b1b0,0x6b95b5b95b6b6b5b,0x6b6b1b441b6b1b6b,0xb0b6b0babab56b5,0x6b6babbb4b4bbbab,0x76b6b56b6b0e1bab,0xf3e6bbbbb6b6b76b,0xe6b1b6b6b76b6b93,0xbab5b5b6bab5bab2,0xb2b1b3b1b1b3bab6,0x82df6b1b5b182df2,0xb95b5b95b5b6b6ba,0x5bb1b441b6b1b6b6,0xbabab76b4b351df5,0xbab6b6bab0b0b6b0,0xb1babab6b6b1b6b1,0x6b772e6b4b1e6b76,0x3554b5536b6b1b0e,0x4b1158b335058b03,0xb50c0e58b52b332b,0x5cbf50c5440e54b4,0x31b57b0e566f4b0e,0x4331e1b8a2df51b3,0xb2b1b1b2b5331b1e,0x6b0e4541b44cb111,0x57750e0b556b1b1b,0xab441b41babbb54b,0x566f551b1b2e45ab,0x41b4290df4c41b44,0x8b000cbb0058b34,0x76f0cbb4b554b44b,0x264b0ce9f0c980df,0x220c42460c648b43,0xc0c000c28c8b0c8b,0xb8b8b3b223b4b880,0xb70c440c0cbb7b7,0xb54456babab6b70b,0xc0cabab4b0e60ca,0xc980df0e0c4b0cbb,0x8b7b7b8b0c99f0c0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 32 [0x4999720347149998,0x203641aa99820341,0xd99820534180d998,0x41f0d99820534177,0x8205341cb9982053,0x1099982053710999,0x8205341a99720364,0xb919972036414a99,0x9820364719982064,0x3471998a90534719,0x820534ea19986905,0xc1998205348c199,0x369cd4199820364,0x998205353d419982,0x86419972053ec41,0x199820fa36419982,0x90364199824b0364,0x19973a0364199727,0x203641acd7690364,0x45d72790364145d8,0x90364114d8203641,0x20364114d727]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2197 [0xba1b0bb6c03bbbb3,0xba6ba6b331b336b1,0xaabbed2dfa4b0e34,0x1b0ebbab555c1ebb,0xb90dfcbfd7f1be9f,0x6b5576b6b74b4b5c,0xb4b56b6bbb0e1bbb,0x32e6b36b5c0ebb54,0x31b30e1b02e1b01b,0x6b5b6b96b7f2df1b,0x5fe6b1b1e6b96b5b,0xb6b1e1b1e6b1e1b0,0xe6b54b5bb4e6b1b6,0xab5ab331b0e6b1bc,0x5058b0ab3ab1b51b,0x5bb2b003df550e35,0xe41e58b5bb1152b,0x56b5bb6b55f7f0c5,0x1b5abbb57750e0b5,0xbb50c550cabab50e,0xbb550ebb0e54b2e5,0xb1ab696ab9ab6165,0x91192cf11787cb7a,0x44c4c77cb793c3c9,0x50b550ba9f4cbb0e,0xb776babab6b50b0b,0xbb4c7ababbb0e67a,0xb67bb3e7b6f772cf,0xeeb20eeb6060076e,0x92299119a1172271,0x7eb0b440beb7ebeb,0xeb6babab6b40b0b4,0xeebab66abbbeb4b,0xb6ebeb74eeb0e0df,0xabebab226ab2ab6e,0xeb94b0072271eeb2,0xbeb7ebeb92299eb,0xfeb5eb0b0beb44eb,0x6babab6b40b0b486,0xababeb0e6ebab7eb,0x6ebeb74eeb4b0eeb,0xb2ab68b6ab4bab22,0xa220c8b8c8b0c2a,0x8b3b223b4baa0ca0,0xb70c4b0cbb7b7b8b,0x6bbb0eab0c6b70b0,0xb4b0e60cab8b8b6b,0xb0cbb0c0c4b0caba,0x8b4b8b0c08b7b7b8,0xc8b8c8b0c0e00c,0xb332b4b110ca33a0,0xb40c4557b7b8b8b2,0xc40c0c8b4b0c8b44,0x80df50c4b0c476f0,0xf4b0c55d7f0c0c59,0x221b8b7b7b8b0cc2,0x4221e1ba83df8b1b,0xb1b2ba331b241b2e,0x4541b44cb111b2b1,0x70b0b76b1b1b6b0e,0x41b41bab0c4b0cbb,0x31f41b44544abab4,0xc0c1b1b44770df44,0x17f4c41b440cc2f0,0xe520e58b525441b4,0x493df51512e53530,0xe58b552b535352b5,0x8b0c1e58b0c8b0c4,0x5f7fee50c2e58b0c,0x70fee5bb4b4bbb1e,0xb4ab0e4ab4ab0e45,0x3b4b001b241b2e4a,0x44cbebeb1b3b1b1b,0x1b6b4b55bb44b41b,0x1bab4470b0b76b1b,0x4b441b4abab441b4,0x4b4c41b446d4c0e4,0x950775cb705441b4,0x3df5353575971517,0xb5b6b75775b6bcc,0x6b0c550c1e70b71e,0xb0b0c4c0c4c6b77,0x76bab5ab76b3e0b7,0xb0e756b1e0bb6f2e,0xb76b1e0b573f5bb6,0xe0b73e0b70b0b76,0xab3ab1ba1b0bb6c0,0xb0e34baabaab331b,0xb2bbbbb2bad3dfa4,0x499f4bb5c1ebb11b,0xb4b5cd80df66fc2f,0x6bbbbb96fbbbb6b4,0x570b0bbb0b77bb6b,0xbababbb0e1bbbab5,0xebb0e54b4b56d0eb,0x55ca56565650c5c4,0x1e5bb5bb5dd3df1e,0x54b0c550c60c60c3,0xb1bbb1e51b7bbbb7,0x5bb54b55ab54b551,0x4b0e5ab6ab654b0e,0x557b47b47b3554b5,0xab56b70b0b757b0c,0x5fd5bb551b6bbb0e,0x687cb754b5bb57b5,0x70ba0b3160b10b67,0xc3c991194ba70e17,0xc4c44c44c77cb793,0x8d6b70b0b0e74c74,0xb50b0b56b6b70eab,0xb1e74b4b1e7ab66a,0x64046a628b8b274,0xc4ba0c0e00ca4a43,0xc8b8b3b223b4baa0,0x980df1e0c40c40e0,0x6b70b0b70c4b0c0c,0xab66ab54456babab,0xb4b0c8b0cb3f4b0c,0x5e1b50e1b352e1b8,0x41b40e1b4b1b71b7,0xb0b76b1b1b6b1e1b,0xb1b1babab4b5ab50,0x71b1b50e1b54b55a,0x1b1b01b4b1b1b4b,0x1b2b7d51b5331e1b,0xe1b8b1b7111b2b1b,0x1b54b551e1b41b40,0x50b7756b1b1b6b1b,0x1babab4b5ab50b0b,0x1b4b71b1b51bab1b,0x65335058b01b4b1b,0x9abaab336ab3ab65,0xc558b52b332b911,0x7550b50b50c540c4,0xb6b70eab56b70b0b,0x7ababbb0e65ab556,0x335258b25bb55775,0x8bab336ab3ab6565,0x8b52b332b4b115ab,0x50c50c0c40c40c55,0xbab6b70b0b755454,0xbab7b0e65ab556ba,0xe7cb0e757b0e5bba,0xbd34df71710e74c0,0xdb0e0b5b6b1e75b6,0xccb4c0b73e0bdb0b,0xcb4c1e76b776bcb4,0x76b0e0b70b0bcb4c,0x4b4bbb783f1e76b7,0xab76bab76b1e0bbb,0xe0b70b0b776b776b,0x1b1b00e0b73e0b75,0xb1b5b5331b30e1b0,0xb95b5b6b6b794df6,0x1b331b331e1b95b5,0x1b6b1b6b6b574df5,0x56b50e6b1b41b40e,0xf52e6b5bb1e6b76b,0xbab0bab5ab0e6be7,0xab54b5bb6b70b6b0,0xb06b6b1b6bab6b6b,0x152b54b2b5335058,0x540c557d558b54b1,0xb56b3e54b0e50c54,0xb7570e4b5301df6,0xab59b0e54b0b50b5,0x1b3b1b1b3bab1b1b,0x1b6b5b5b6b4b2b2b,0xe6b95b5b95bd0f6b,0xf6b1b41b41b6b1b2,0xe6b54b5bb6b76be7,0x6b42f6b6b4b6b4b2,0xb0bab7ab6b6b770e,0xb6b1b0e6b0b6b0ba,0xbab6b6b1b6b1bab6,0xb6b5b6b2e1b441ba,0xb0eab3e0b5b0e6b1,0xb5b5b0e6b1b6b5b6,0xb41b6b46b6b41b41,0x46b446b41b41b1e0,0xe0b70b6b93f1e6b4,0xeab1e6b556f5bb1,0xb0eab0e6b42f6b6b,0x1b0e6b1eab1e0b70,0x1b6b2e1b441b1e6b,0x1b1c3eab3e0b6b1b,0x1b1e0b41b46b41b4,0x1b6b441b441b41b4,0x9b5bb1e0b70b6b1b,0xb6b1b6b0eab1e1b5,0x70b1b1b6b1b1b6b1,0x200eab1e0b1b2e0b,0xab2e3ab32041b41b,0x1db0e15b2e2b5b2b,0xe1b51f1bab1b11db,0x1b01e11e2b4e3ab0,0xfe31b1b01b1b01b0,0xf2e1b5e1717e2b05,0x2b2b1b3b1b1b3b51,0xf6b1b6b5b5b6b4b,0xb5b5b6b95b5b95bd,0xf6b2e1b6b1bab0e6,0xe6b54b5bb6b76b77,0x6bd4f6b6b4b6b4b2,0x1b4e6b770e6b770e,0x1b0e6b1b6b1b6b6b,0xb30e1b21b41b41b2,0xe6bab6ba34df1b31,0xbdb6bdb6bab6bab2,0xb5b6b5b6bab6bab6,0xe6b1e1b6b1b6bab6,0x75e6b1b6b6b1e1b5,0xfe6b54b5bb1e6b,0xb0e3b0e6b1b7e6b7,0xb3b9894df0e3b2b2,0xb3b1b1b3b993b0e5,0xb3b984df1b3b6b41,0x29b3b9b0e3b6b6b3,0x3b4b64f9b3b3b23b,0x9b0e3b9b3b03b03e,0x51df9b9b3b4b9b3b,0x9b9b29b29b29b9bc,0x3e29b1b1bcb3b3b8,0xdb221c23b2202323,0x21b221c1c22db2db,0xab1e2e84df1b22ab,0x64f2e286e202e2ab,0xe200fe00e264f22,0xb9f9b0e3b55f3e3b,0x1bcb9b1b1b880e9b,39707]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 32 [0x415c8203641295c8,0x72036415c7279036,0x129b0d820534152e,0x7205371b0d720364,0x841b0d8203641b0d,0x20538b41b0d82053,0xf959820364129598,0x5341895982053409,0x598203641d959820,0x471495982053416b,0x5972034149597203,0x34f0d5972053416d,0x972053402d597205,0x53709597205346a5,0x9598203640959720,0x534095982053840,0x769205341c598692,0x844a598203644a59,0x720534e915982053,0x64715982064b9159,0x9920538471599203,0xa920534715]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 1879 [0xdf2ba0a4b05b2b2b,0x2b33a0e1a32ba1c1,0xa3ba4b3b4ba4ba0e,0xe2b33f2ba2bc3f2b,0x2b2bf3f0eabc0ea0,0xa1e2ba1e2b4ba4ba,0xb3b1b1b3ba9b2b4b,0xb9b9994df2b9b2b9,0x1b6b32e2b999b0e5,0x1e2b4b3b9b3b6b1b,0xb2e2bd3f9b2b2b9b,0xb2b4b9b2b9b0e2b9,0xa1e0df1e9bd9f9b9,0xb9b4b2b2bbc9ba9b,0x2b23b4a44b23b9b4,0xa1ca2b33f2b2bd3f,0xc1e0dfadbadbdbbc,0xba1b4baba0e2b1c1,0xb83ba3b5e2bab4b1,0xb4b3b4b3b4b3b9b3,0x3e2b4b7e2bc3fae2,0xa9bae3f9b0e2bb2f,0x9b4b9b4badca4bbc,0xeb0db0fb0fb0db0,0xfbebdbebdbebfbeb,0xb0e05b01c01c05b0,0xfe0abeb6eb6ebabe,0xeb5e05eeb1e0eb13,0xb2b0c1df1e04a01e,0xac1dfa00e1002b03,0x5d1df4b004bf9b0,0xa220002f0a7d4b0,0x6f0ea80ea1e3be1f,0xa0e04b4ba4ba001,0xb7e0fb8c2e0a9b2e,0xe01ea0e04b06fe04,0x1f04ba4ba0e045f2,0x4ba4ba7b7b9b1e0e,0x2e27b4b7b4b5e0a,0xdb1e25b0e23b25b2,0x390df229922db2db,0xb1e2f84df1b22ab2,0xe00e202f00fe2aba,0x9b5e3b0e25e0e1f8,0x9b4ba8a88a9ba06f,0xdf9b9b89b89b9b4b,0xb3c3c5b9dbdb9570,0xb9b0e79b0b9b9b5,0x9b0a0a84b829b20b,0x8baa3b223b7b7b9b,0x9b9b06f89b9b0c9b,0x119eb1ea8aa7b7ba,0xa0e7aa9ba93c3c99,0xa0a0a84b82a2cbcb,0x9b3b223b7b7b9b0e,0xaa16f8aa0ca8ba00,0x4a43323342027b7b,0xb2b0c1df000e31e0,0xc1df9b00e1002b03,0xb006d1df4b009b09,0xb09b2200e49b27d4,0x9b9beb8eb9b9b1e3,0x9b0e041b1b400f5f,0xb2e09b0e04b9b0e0,0x17bfb2fb29b4b9b9,0xdf4c3e7b117b7b0e,0xb89f7b7b27b7b9e1,0xf87b0e07b7b227b7,0x47b7b3b443b87b41,0xf4c2e7b87b87b466,0x27b87b7b881e7b52,0x9bebaeb312119b2a,0x9f32dfa9b0e19ba8,0xdf71e9b93c3c9911,0xefb9b23dcb9b7742,0x3b9b007b89b229b0,0x8846649b00eb3b44,0xc81e9b8dc9b81e9b,0xb3b9b9bd61df89b4,0xb5b3b2b2b0e3b1b1,0x993b0e5b3b95b3b3,0xb782df1b3b6b1b3b,0xb003b24426b6b3b3,0x48eb8eb444b3b9b3,0xb80e3b41b1b43b3b,0xb3b81e3b72fbb0e3,0xcb8838f97f83b3b9,0x8998db12118292cb,0x3c0e980e189a11a8,0xcbcb80e788cb893c,0xb8007b2280efbcb2,0xb03b44cb43b3b88c,0x8cbcb4e8466407be,0x2c0e02b332b8cb2e,0x330345f006f2df,0x2df2e2df006c080a,0x3b40e03b5c5c00ce,0xe0fbf00cd2c3e08,0x1e804b0cdbb0e08,0x6c04b00cb1b1bcb0,0x33e05b030305b06c,0x905b05b090e030,0xb1e0cf2df1b1e01b,0x82e3b4e03b006b6,0xcd3e088e01e3b1e,0xcb81b1b2e8ce0cd0,0xe2fb22fb22cb1b1b,0xbfb84e23e03e2cbd,0x21e0868688fb89b9,0x9b4b9b1e2825e01e,0x9bcb5e29b89b880e,0xe220f623df229b4c,0xeebfbeb3e03e2ebb,0xeb6eb6ebeb4e2fb0,0x2401df25e01e21e0,0xeb34f7beb34f9b1e,0xfe2eb4b7beb5e22e,0x2fb0e0fb03e28b02,0x3e086863e834f84e,0xe25e81e2825e01e2,0xe23df228b0c0c8b5,0xe0fb03e28bbe28c,0x234f7b87b34f8bfb,0x21e07b68b67b8b4e,0x7bbb1e236f27e01e,0x7b8b5e280c88b87b,0x73df0e0303007b0c,0x73df0e08c7e0f0fc,0xfb00fb3e0f73dfd,0xfbf2e02c882c02fe,0x25f04b2c14f4b0e0,0x7f84b87b7b04f1e0,0xc7b4b7b6c4b5e08b,0xe23232e232330e26,0x183df221e46e23b1,0x86e20e42422383df,0x208fa6f22436f4e2,0xe025f5e03b1e0242,0x3b3b41e3b1e40041,0x35f448841e8a3f84,0xd8811880e18431f,0x583df4c8cb8180df,0xe834fcb8282821e8,0xf0800e8c6f4c8bb2,0x4883b443b7b7b804,0x87b7b0e8a3f88466,0x6447b557b7b0e57b,0x4fb0e4fb4fb0e464,0x62446461e7b0c7b4,0x60c7b7b46f67b262,0xd64435f06066a7f,0xe0b7b61e463e4866,0x446447b0b0b7b7b0,0xeb7b4454f7bfb4fb,0xdf6eb26262447beb,0x69b6449b0662c171,0x1c0e461e463e4eb6,0x240e21e46e23b3e2,0x22a2f21e486e203e,0xb41e3b1e4004be04,0xb480e9ba1f9b43b3,0x9bdb89b44b9b4489,0x9b2881e9b180df9b,0xb89b9bfb9bfb2fb2,0x7b09b0884c9b84b9,0x46649b9b3b443b7b,0x9b7b7b0e9ba1f89b,0x19a11a490dfcb0e8,0xe788cb893c3c991,0xbcbfb2fb282cbcb8,0x8cb9b9b8cbcb4e8f,0x64883b3b80e4cb3b,0x10091e08862f8846,0xe03030e09900101,0xb0cb005b0e03b05b,0xb0b1e01d3df7000,0xdf00e60dfde082e0,0xf804040e081e0e60,0xe3b6e03b1e05e862,0x2f2c0e0cb4c4ccb5,0x3b2b03303e1f00e,0xc06e3df800e1002b,0xc00af3dffe3df006,0x5f0042c4242025c5,0x9b0a0fbb0e080e02,0x2c1e3be4f3b2c3b0,0x1b40088eb8eb62f8,0x6f0e09b1e03b041b,0xd0df19b78f6c6c8d,0xb004fcb87c104df2,0x9b084bcb9b0eb084,0x5c0505c554b8bd6f,0xc4b0280df14f654f,0x8b06c464b1b0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 32 [0xb159820534ea1598,0x7208641597205341,0x6415972030d64159,0x2790364159813d03,0x415980a203641598,0x92036415983a2036,0x415980a036415976,0x5384159813d0538,0x59820538b415980a,0xca41598205363d41,0x720da53415982053,0x534597392053459,0x661d2053459743d2,0xa53441d739053459,0xe9d72053441d620d,0x53410926d8205341,0x298205347126d820,0x641d92982036417b,0x982053718a298203,0x416b2982053716b2,0x7203471492982053,0x203714929]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2092 [0x182828b2c8db1288,0xe189a117b14ba7b1,0x788cb893c3c0e980,0xfb2827ccb87a24df,0x87b41f87bfb4bfb2,0xb80087b7b84b4b3e,0xeb7b03b3b80e44b3,0x4b887b7b1e846640,0xca4b454558baba46,0x7aa7a557b54ba7b8,0xc25c64b4e61b551b,0xa7f0c6fb6fb2fb20,0xebebcb4e64b62c66,0x466404403b443b0c,0xa1f8660c2c667b7b,0xdf819b1806f9bb1f,0xf9b054df85b9bd24,0x90df5b0df9b5b8b9,0xb9bcbcb9bf90dff,0xcb79b364df70af4c,0x1f0e8a3f80b0bf9f,0x34fcb9b9b34f2e86,0xcb861f0ecb9ba1f8,0x2fcb1e8cb92f861f,0x9bd6f8d61df9b9b6,0xb9b49b884c8cb89b,0x38f97f9bbbf9b84c,0xcb9bcb889bcb8cb8,0xe203e29b4c9bcb9b,0xdb82290e23b0e200,0x1e2a64df71e2cb22,0x286e202e2964dfcb,0xfe00e261f2261f3e,0xf9b5e3b42242200,0x9bcb9b89b880e9b0,0x200e200e24249b4c,0xb0b1e26b0e23b0e,0x421e4964df8220b2,0x422e426e424870df,0xb3e41e3b4e4be08e,0x3b5e48eb9bebf9f9,0xdf3b3b5b3b2b2b0e,0x5b3b95b5b3b3b894,0x45b5b21b3b993b0e,0x3b6b5b5b423b241b,0xb6b6b3b3ba84df1b,0x423b29b0e3b9b0e3,0xb03b03e3b4b49b42,0xb4b9b3b9b0e3b9b3,0x49b49b9bbbf9b9b3,0x9bcb3b3b89beb4eb,0x23b202024241b1b4,0x47722f60dfeb223b,0x424242ab2e42422e,0x4223e4244770df3e,0x3b3b0e41e0400400,0xb841b1b484c1e3b4,0x3b23e41b1b4eb1be,0xb5b5b3b3b2b2b3b4,0xb0e5b3b95b55f0e3,0xab441b43bab44993,0x23b21b1b3b26b2ab,0x3b43b0e43b6b6b3b,0xb4b4403b02e3b6e4,0xe41b48cb0e43b443,0x9b3b49b1b1bcb1b2,0x1b1b6be24df559b4,0xb44779b0e0b9b76b,0xbab4abab441b41ba,0xb49b435fabab4e4a,0x2c9b4c2e421b3e49,0x9b1b3b1b3b4401b0,0x1beb69f1b9b1b49b,0xe21b1e41b4481beb,0x3b0e23b0e200e203,0x4df71e2070df81e2,0x242042422ab3e4a6,0x70df1e4228424224,0xfe0422770df427,0xe9b0af9b5e3b0e4,0x9b9b1b449b1b1b88,0xb0b9b0eeb89b89b8,0x9bebeb6b9b86b9b0,0xb49b42429b2887cb,0x9b088cb9bebeb0e9,0x4ebeb3b443b7b7b0,0xeb9b9bf9f89b469b,0x89b8cbcb9beb7b7b,0x7501df9b9b89b89b,0xb0e9b78d8d779b9b,0xb49b42429b2880bc,0x7b09b0884c9b81e9,0x46649b9b3b443b7b,0x9b7b7b0e9b0af89b,0x2ebaeb312a11a89b,0x93c3c99119119b2a,0x288cbcb9b0e71e9b,0x1e9bfb9bfb2fb29b,0x7b9b809b088cb9b8,0x64eb009b3b443b7b,0x7b7b9b9bf5f89b46,0xa4dfa8292a11a68,0xc3c990b0b0e982a2,0x680b0b81e60b6693,0xe6868fb282fb6fb2,0xb3b443b668804042,0xb668846642c7b7b8,0xab0b4f24df559b69,0xb90b0b9b49b40eeb,0xe60b6693c3c990b0,0xfb29b260d0b0b9b1,0xcb2e69b69bfb6fb2,0x449b3b443b6609b0,0xb9b69f1b9b4664eb,0x8b558b64b667b7b1,0xb7e61b551b74b6d7,0xfb6fb26bb68b8b68,0xb04042e64bfb28b2,0xebcbeb8b8bc4f8b8,0xe26646646643b43b,0x41e03e2442427e45,0xfb0e46460e41e01e,0xc84c1e4a6f44fb44,0xe634f6446460e484,0x81df64464601fe41,0xe426e46e2441e6b,0x46441e01e41e03e2,0x1e4f60df41e6060e,0xfb4461e4ebcbebcb,0x628f64601fe4fb44,0xfb2e426e46e2441e,0x6441e01e41e0fb44,0xc1e4a2f41e6060e4,0xe634f6461e484c84,0x4fb44fb44600fe41,0xe03e20e42447e20e,0x408f24462e024421,0x6648f852f8c6f224,0xdf6659f424242428,0x8b66fb0e69e8bc61,0xe8b0ae8b68b60e,0xb391df8b8b664e8b,0xbb88b291df8b84e8,0xb28b3b8b8b668b1e,0xe68b662e8b28b3b8,0xb1e60e8b1e68b8b0,0x62e01e21e004fe28,0x591df1e2491df206,0xb5e28668b8191df8,0xfb66fb622068b668,0x898bab03030ab026,0xc01c05b098bdb8db,0xb0e6fb6fb0e65b01,0xe606abab0636366a,0x2e69e07e606e602,0x1e684c84c1e09cf0,0x9fbfb7b2295e61e0,0xb0efb7b0e27bfbfb,0x332b17b71f17b227,0x92e17b114664112b,0xcb7b0e73e7b93c3c,0x17b7bcb0e7b0e1cb,0xb1a1adb110a8b00e,0xb7b8b55a0e12b332,0x3ca92e17b17ba7bc,0xb1e1cb77a1199a0e,0x1b0a1b02c2200e17,0x2b2c2200e42c0e20,0x2c0e5b895b2b2b5b,0xe2b41b1b42b2b99,0xf09b031132b02b33,0xe8f0d1df00dc1d,0x802b2b00e2b7d4b,0xe2b2c2b2b002f02f,0xb0e2b8baf2b6cf01,0xb2b5b2bbb3b1b1b3,0xb99ccf0e5bbc95b2,0x4b4b06b1b1b6b2b2,0x1334b2b9b2b332b0,0x1d1df4b2b2b311bc,0xb1e2bbb2b2b4b90f,0x991dfbc2b2b9b2b4,0xe040f40fbcbcbcf,0x2e022e07b03037b3,0x7b32b332b2c1104b,0x4b0a0e04b04b030,0x37b02c002c004b7b,0x4ba011aa0e12ca31,0xb33a398f2b0ea110,0x1a1aabba4b37b132,0x13130e1abbaa11aa,0x3e1a8acbadb13db1,0xcb77a1193c3c991a,0xa1a4b1a331108ba0,0x8b31132b33a32b2b,0xe31b0f2e1a1e1a55,0x2dfa0e31ea0a2c01,0x2b2b332b0e35ca3e,0xa0e32ea33aa04b0a,0x3a3a4e3a3a4badaf,0x4ba4b45fa33b5f2b,0xba0e31ea1e3cd2df,0xb0e32c2b4b2b4ba4,0x333b1dfbb2ba98f2,0xc4baac2bac2bbb2b,0xe31ea6e4baa2ca2,0xa4ba4babb4ba2afa,31767227]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 32 [0x1aa2972034149297,0x8205381aa2982036,0xb29720538b1aa29,0x5341f0d29820531,0x29820534102d2982,0x3416a2972053416a,0x298205371cb29825,0x6410929820537109,0x8205384109299203,0xbcd2982053711c29,0x36414a298205341,0x297203641c0d2982,0x37e912982053465d,0x9820534e91298205,0x4b9129720537b912,0x92058b4b91298206,0x29940d20534b9129,0x4712986920534b91,0x9205384712992036,0x71297a9205347129,0x9820538712982036,0x537129820538b712,43296]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 1584 [0xf3001ba1b4b005e3,0xe39a5ba5ba9a3b5,0x2b6b4b1ba1b4b6ba,0x2b1e3bc3e2b2e31e,0x4b04b080a01e31e,0xbc6e3b5f2e34b04b,0xf31e4babca4ba4ba,0x9b4b00c03df35a1d,0xe33a1df2e13e2b00,0x5f00fe34b9b4b9b0,0xb09b01e11e2b1e3b,0xf15e2b0e34b04b04,0xb9b4b9b4b5e12a1d,0x3134e189bd03df19,0xb4b9b8b09b09b1e1,0x9b558b112b332b17,0x9b17b1e12a1df4b1,0xb1189be03df19b4b,0xb09b0a1e13134e17,0x8b13312b332b17b8,0xb0e13a1df4b19b55,0x4b7b4b7b000e37,0xe3e03df9b1e14b7b,0x4b00e4b7b0e4b7b8,0x34a1df11e91df04b,0xb01e34b1101e4b8e,0x5a1df34b04b07b07,0x314b14b17b19b1e3,0x20e07b4b7b4b5e,0x92299ebeb907b2,0x30110e07b1eb77eb,0x2b332b7b118b03,0xe07b007b07b558b,0xfb97b7bb0f09b0df,0x1a200299a8a7b8aa,0x13eb77eb1192292e,0x8b2b332b10133131,0x108b10a558ba7b7b,0xb07b20020e02e1a1,0x8b7b0e0220bb7b87,0x307b330e07b38b7b,0x2b332b7b118b0330,0x8b7b1e07b558b00,0xdf0ecf0e0a8f7b2e,0xb7b8b1e0a7b7bba1,0xa8f020e021e07b8,0xb7b8b7b1e0a7ba7b,0x7b8b03032e08b008,0xe07b8b7b8b1e07ba,0xa8ba8b1e0fcf0bf,0xa2e021e08c07b1e,0xfaf2b00e302ba11,0x4b00eaf4b00a8f7b,0xe0a00a007b00a04b,0x2e07b1e07b8c07b1,0xc7b3e3a117bfb33,0x10a004ba00338b7b,0xf7b004b7b001e3a1,0xb4b00fb1df4b00a8,0xa33a304b07b00a04,0x4a0e2044a44a2203,0xe11e2b27f3a2200e,0x41b1b433e63df1a2,0xf9b001e11e2b3033,0xd1df00fcfecf004b,0x2b00e37d4b00d8f2,0xa332b3002f002f2b,0x8ebcb9b1ca1df2e3,0xf9b8b09b0103f8cb,0xdf08b4bdd1dfba1d,0x1fb110e07b7b0ca1,0x2b332b4b0a02c01e,0x4b4b04b07b07b0,0xe02c112c007b011,0x2cebeb7b07b1e02,0x301001eb7b4beb3e,0x302b332b8b117b03,0xe07b07b8b557b03,0xb2442380df04b02c,0x84beb8eb881e3b04,0xe041b1b4005a3df,0xb081102b03b2b033,0x1e09b003b4b04b04,0x20400e4b84b2e04b,0xbba3df04b02f0a02,0xda3df84b2e81e3,0xb03b2b0330e01e4b,0x4b04b04b33081102,0x4b004b009b03b00,0x4b02060602084b2e,0x20e07a87b8a77b0,0x4b4b65654b7b2e02,0x1e0b8f7e04b0bfe0,0xb5e0a554ba7b7b9b,0xa04b05e12ca7b554,0x1df2ba0e3a2baa11,0x1a4badb1dfa0e16a,0xeaea1dfaca110ea1,0x3c92e1adb118acb0,0xaa08b0cb77a1193c,0xe12b2ba0e3a2b1a1,0x2fac1e1a118b55a0,0x1db33a2e17b0011f,0x17b0e1aa11033a0e,0xa1a0e17b0e1a3e31,0x13375f3133a3a1e1,0x1e100cbacb2c00bb,0x5f391f2f1db1dbdb,0xa0e35b2e2b5b2b37,0x31e10b3d7a7c8f0b,0xdf04c0df01e2b1e,0x4e3133d04c0df04c,0x5f332b1e38e1f2f1,0xf2b1df3d5e2b6e37,0x2e1917b8acba3d73,0x7a1193c3c9db0e1a,0xb1e1a37b31311cb7,0x552b2b0e1a3a1317,0xf4b0b5a73d74b3d7,0xb0b751c8f151a2c,0xad7b3530b0b570b7,0x2c052b1df3a5151a,0x5e3df1a2e11e2b0a,0x4b05ca0f3dfa0e3,0xbfd1df2ba2ba33aa,0xfa0e32e1f2f1a1e2,0x75f1332b32b4ba2b,0xf0e3a3a4e360f133,0xbc4bb0f13131e1f6,0x3a5c55f6f113a3a1,0xea558b5a5daf535,0x3df4ba4be1fa37b3,0xdf5b1df2b1c0e3ba,0xa160f1a2bc3fa514,0xba4ba4ba0e37b1df,0x112c2b2c4b2ba2c4,0xbb2b2e4b9b9b4b4b,0xa1dfa98f2baab1df,0x8b1dfa0e3a60f11e,0x2bbb2b9b2b0e34ba,0x19b185f9b4b2b24f,0xb4b9b4b1bb14b60f,0x9b02e1db114b9b9,0x11bb4bbb9b313a4b,0x9b4b112b332b7b7b,0x19b9b85f4b9b9b4b,0x7b17b2e14ba17b7b,0x11ea313a4b0a00e1,0x1339b2b332b7b7b1,0xaa7b1df4baa4ba4b,0xb4b556554b4b7b7b,0xb04b04b4b37b37b4,0xa4ba552af4bdcdc4,0xbbb4b4b8b1df0e4b,0x34b4b32b32b1bb1b,178762619]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 32 [0xa129720534ea1298,0x820538c12972053e,0x1b1297205341b129,0x72034c6412982053,0x8b64129720864129,0x2982790364129820,0x364129840d203641,0x8692036412983a20,0x41298205330d4129,0x363d4129820530ad,0x982053ca41298205,0x34129820531ad412,0x82da534129720da5,0x3412983920534129,0x920534129843d205,0x1298cc205341298a,0x534129762e20534,0x2970a0534129775d,0xab53412973905341,0x2af982c953412972,0x53ea12af98205371,0x2058412af9820]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2197 [0xa3130e1db118acba,0x7a1193c3c991a3e1,0x17ba117ba08b0cb7,0x32b2ba0e3a2b1331,0xa1a1e18b55a332e1,0xb4b7b0e1a1a3e1a1,0x3a97b1c13114b0e7,0xcac7b94ba14b197b,0x7b4b7b0e1ac3c7b3,0xb4b117ba7b4b7b4b,0xb7b4b2e7b4b7bac7,0xcafaca4bacaa11a4,0x4ba4ba30e14b7b3a,0x7b19b14bac160f4b,0xbac7b7b4b14b14b1,0x7b4b7b4bac4bac4,0x201c230020e04b02,0xb4b7b4e0a7ba7b30,0xe039e04b00fe04b7,0xb9b1e00c1df2e032,0xb4b5e0a4ba4ba7b7,0x5ab57b0c66a7b4b7,0xb551b7aa75a35366,0xba0505c5a0e61e51,0x2b332b511a55a557,0xa5a3550e357b0e53,0xe7b4b7b5a7e5a2e5,0x7b3a651c6357b4b0,0x57b0e5ac557ba7ba,0x7ba557b4b4b6564b,0x52e7b0c557b0c7ba,0x57b553a2e5a5a0c5,0xba4b550bf4b1e535,0x7b54ba554ba7b7b9,0xd70df3b7b554b2e5,0xdf2b5b1df3bd70df,0xe2b33f2ba0e2b514,0xbc5af8bc8bcbc5b0,0x54df40f2b2b254df,0xe2b4b04b040fc0f3,0x2b5b1df2b2b32b30,0xe1bc32b9b4b2ba1e,0x1df4b2b332b334b0,0x6f9bbc44f4b1af4d,0xca3df4bcb9bcb4b0,0xf44f5b9bfc85ff6f,0x4e15bbce3f9b154d,0xdf0b4b79b74b0b9b,0x4bbaf4bbc4b11ca1,0xb9b9b4b4b9b9bb0f,0x1f2fb0f19c1bc2e4,0xdf1e185ff6f11d9b,0xb39bbc1b4f14b2a1,0xf9b7c1df9bbc34b9,0x4bbc1bf4bbcf991d,0xb9b4b9bdc9b4b0e1,0x4bcbacb4b16fa9b4,0x5e3df7b1dfada3df,0xbcf3fa254df5af9a,0xa74bcba0e1db0e19,0xb2c4b2ca11acb4b7,0xe4b9b9b4b4baa2c4,0xfa11da1f2fa1a1a2,0x1a1a3a1df1e17b1d,0xcf9b9bbc34ba3abc,0x1d9b4bbc8c1df4bc,0x4b9b4badca4b0e1a,0x5b2b9b3b1b1b3b9b,0xb5b2b2b994df2b9b,0xe2b999b0e5b9b95,0x35b30e2b32b35b5b,0x2b4b09b06b1b1b6b,0x31c1df9b1e2b9b1e,0x9b0e2b9b2b32b32b,0xc1df9b9b2b4b9b2b,0xb19b13139b39b9b7,0xb9b4b9b4b9b4b2b2,0x1b0f3df4b4b1b1b4,0x3ddc4b71b4b354df,0x1ba7d4ba55774b4b,0x4b04b4bab0e4b1b,0xea4b554bdcc8f4b,0xd1df2b4b3bf553a3,0xb9b9b1dc11e4b2b4,0x24f3b443baa34b34,0x2f2b4b2b5b5b2b2b,0x98c1df0e5bbc95bb,0x7d0e1b3bfab2b2b9,0x1b4d1df6b6baabab,0x2b6b6b40f1b1ba1b,0x24f1e2b4b04b06cf,0xe2b4b52b32b31e2b,0xbc7dbc1bf4b2b4b1,0xf9b40f56f7d1313,0xc9b4b449b2b2b9b9,0xb9b76b9b554df6b5,0xe1b9bab55779b0e0,0x31b3ababaabab9b0,0x4b09b0abab31b1ba,0x9ba9b559b9b2b1df,0xb9b2b5539b3a30bf,0x1bc1df3e9bc91df2,0x4b1e9b4b9b19b19b,0xb1fb97b09b20029b,0xeb997b19189b7b19,0x77eb00922998eb7b,0x9b003030e01010eb,0xb17b7b12b332b2e0,0xb009c1df09b9b558,0xa1fb97b0a20027b7,0x7ba997b1918a7bdb,0x10cb77a00922998a,0x2b2e0a003030e010,0xaa558b17b7b12b33,0x866a7b7b00ac1df0,0xba7b7caaab0b7b1a,0xc3c910b0b10b0ba4,0x18b0a00b660b1193,0x150e1a1e134ba113,0x331a7b7b8b2b332b,0x7bbb9b4b669b51e1,0xb14b9b7b19b1ab0b,0x593c3c990b0b90b0,0xa3a8b09b00b660b5,0x12b332b559b559b3,0x1df4b9b155117b7b,0xb66a557b7b9b9bbc,0xba7bdba1ab97baa4,0x994ba7ba997b1914,0xb0a0cb66a5593c3c,0x2b559b550ea3a3a8,0xba155117b7b12b33,0x8b557b7baacc1df4,0x1b74b6d78b4b8b66,0x8b08b668b2e51b55,0xba6d3e8b08b04b8b,0xb554af4ba38b3a38,0xb0f18b8bec1df0e8,0x8b32b32ba4ba5bf1,0x558b7b338b0e58b5,0xea8b4afa8ba8ba8b,0xa8b6565a0e5ac552,0xe8b558b8baa8ba55,0x5a35a2e5a5a8b555,0xa8b55fc1df8b1e53,0x8b58ba558ba8ba8b,0x4b24428b558b2e5,0x447b0e04407ebeb7,0x54b57b448b665665,0x2e08b6c54bfb4544,0xd1df3035e04b0303,0x1e0151b0fa558b02,0x554b7b558b32b32b,0xb0b904b2442007b,0xb4b0e650b0094499,0x4b665665cb57b0b0,0xe04b01010e00ccb5,0x1514b54b03d3033,0x7b554b54b32b32b0,0x4b7c754b0c660c00,0x54b0e61e51b551b7,0x53665ab63ab57b5c,0xe54bdc58b0500c53,0xf54b52bf53534b6,0x35354b32b32b151b,0xb959b0c669b557b,0xe650b5593c3c990b,0x661ab0b7b0b0b9b0,0x59b8b0500b0b1665,0x1519b59b59b3531e,0x557b15159b32b32b,0x3c3c99aa95a0c66a,0xab57bcb5a0e61e59,0x58b050151665db61,0x151a5a5a3531e5a5,0x20557b15132b32b,0x7b8a77b04b020606,0x4b7b2e02020e07a8,0x4b0bfe04b4b6565,0x7b7b9b1e05d1df7e,0x7b554b5e0a554ba,0x9b77b04b02040402,0x2e04040e079b87b8,0xdfe04b4b45454b7b,0x9b1e06d1df7e04b0,0xb5e09b554b9b7b7b,0x4040204b7b554b4,0x87b8a77b0fb1df02,0xdf7b2e04040e07a,0xfa4df3e1df4545ea,0xfb1dfde0ea0dfbe0,0x7bdd1df1e0d8f7e0,0xdf5e0a55ed1dfa7b,0x7b8b4ba2e7b552e1,0x7b3565ac557ba7ba,0x8b6564b57b1c637b,0x7b8b7ba7ba557b8b,0x5a5a8b552e7b8b55,0x1e58b357b358ba2e,0x7b7b9ba8b5595f8b,0x8b2e57b58ba558ba,0x4b020e08b0207b55,0x3003022e0a7ba7b0,0xfe08b7b8b7b1c2,0xf3e0300308b9e08b,0xba8ba7b7b9b1e04b,0x1137b8b7b8b5e0a8,0x32b17b0e107b7b03,0xb17b18b557b112b3,0x16e1df4bebeb17b4,0x11e7b19194e17b1e,0x7b1187bcb7b17b31,0x3c11cb17b1cb7bcb,0xb1e1cb4bebeb17b1,0x19196b2df17b1e17,0x17b0e187bfb117b1,0x7b15b13c5b919b0e,0x7b17b110b170b7b1,225]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 32 [0x9820534ea1c5df99,0x18af99205341c5df,0x53418af98205347,0xf9820534117df982,0x109aaf9820347149,0x8205841aaf982053,0x9ebf982053416af9,0x5341cbf98053410,0xf99205341ccdf982,0x7109f98205347109,0x534ea109f992053,0xf982053ea109f982,0x34109f9820584109,0x53dcd109f983905,0xf9820534172ef982,0x5341af972053411a,0x98205341e6df9820,0x53471f992058471f,0x8205348c1f98a920,0xc41f98205341b1f9,0x20da5341f982053e,0x1f972000d5341f98,0x3905341f970a0534]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 1581 [0x19eb7b7b086d1919,0x17b122984b7bcb7b,0x71f7b7b2321fb7b9,0x3b87b8007b227b7b,0x7bcb7bcb0e7b3b22,0x3c5b9dbdb991197b,0xb770b17beb15b3c,0x8b107b87b7b0e87b,0x7b4b7b17beb806d1,0x1fb7b917b122984b,0xb227b7b8c7b7b0e2,0xe7b3b223b87b8007,0xb98110e7b8b7b0c0,0xbeb15b3c3c5b9dbd,0x7b87b87b0b770b17,0x17b87b7b887b4b7b,0xb2df17b1e11e7b31,0x7bcb7b1187bcb7b6,0x1dbdb2e17b997bcb,0xb1dbdb15b3c3c5b,0xb332b0e17b110b77,0xbba33a0e80bb6d02,0x4b4b6dbb6dbbaabb,0xff8fcb8cb8bbbb3c,0x8895b5b94b4b6e1d,0xaabb84b4b86b776b,0xb007b7b080f17bbb,0xb112b332b17b07b7,0xe1cbeb17b18b557,0x7b117b4b3e7b117b,0x1e188311fc14b0e1,0xdb0e17bf7b11cbcb,0x70b4b15b13c5b9db,0x117b0e19b117b0b1,0xd007b27b7b287b7b,0xc0e7b3b223bbb7b6,0x117bebeb7b18b7b0,0x3c5b9dbdb97b11eb,0x7b0b770b7b7b5b3c,0xb87b7b4bbb7bbb1e,0x227b47bcb4a70df7,0xe27b8b7b7b8b7b7b,0xdfa7b0e07b7b2440,0xebeb3b443b87bf33,0x7b7b8cb7bcb77bcb,0x7b86b80b0b7bebeb,0xe7beb7b8eb1e7b6b,0xdf0e7bebeb7b881,0x87ba007b27b7b2a7,0x8b7b0c0e7b3b223b,0xc7b5b9dbdb980e7b,0xb0b7b7b5b5b7b0e3,0x887b7b0b0b7b0e77,0x7b7b28b0e7ba7b7b,0xb3b223b87ba007b2,0xb980e7bcb7bcb0e7,0x5b7b0e3c7b5b9dbd,0xe77b0b7bdbdb7b5b,0xb7b887b7b0b0b7b0,0xa337b108b8b07ba7,0xe1dfbb4beb7bcb7b,0xb7b0184b17bcb4bd,0x3f7b0e107b7b007,0x8b7b0c7b112b332b,0x7b7beb7bcb4b7b11,0x7beb7b4beb1e7b4b,0x80f11f8f4b7b4b7b,0x7b3a96d97b117b4b,0x17bcbcb7eb997b11,0xe7b97b97b97b984b,0x187bac7bcb7b3112,0xe97b11cb7bcb7b1,0xcbeb1e7b3c3c99eb,0xcb4b7bcb7b7beb7b,0x7b97b117bcbcb17b,0xb1e187bfb110e7b9,0xb3c3c5b97b9b9cb7,0xb7b0e77b0b1e7b5,0xcb0e7bcb7b117b0b,0x78b7b7b227110e7b,0x7b7b2440e27b77b,0x43b87b663dfa7b0e,0x80e7b4c660e7b3b4,0xb2e7b78d8d777b87,0xe7b4c1e7b87b0bc,0xb97b9097ba7b7b88,0xb71f17b07b7b0097,0x8b557b112b332b17,0x11e7b3c3c0e17b11,0xb0e17b7bcb7b7beb,0x7b98b7b7b2290e17,0xb7b8b7b7b0e27bfb,0x2b332b17b1331227,0x1dbdb4e18b557b11,0x7b7beb7b5b3c3c5b,0x1e10b0b7b0e77b0b,0x90e17b117bcb7b7b,0x27bfb7b98b7b7b22,0xb7b7b8b7b7b227b2,0x332b17b1331227b8,0xbdb4e18b557b112b,0x7beb7b5b3c3c5b1d,0x10b0b7b0e77b0b7b,0x7b4b2e7b87b87b5e,0x8b7b27b0e17b114b,0xe13130e127b8b7b,0xb837b34b2b7b17bf,0x4b57b54b8b7b0e12,0xf2e7b87b87b5e18b,0x1df4b7bce1dfbe1d,0x7b86e17bf05fe18e,0x4b7b4b4b84b84b7b,0x7b6d7b82e7b20e7b,0xb0c0e7b87b8b7bcb,0xdb9eb117b19918b7,0xbdb7b5b3c3c5b9db,0xbcb7b7b0b770b7bd,0x4b4b32e17b87b7bc,0xb91e7bcb7bcb7b11,0x5bbb0e3c4b5b1dbd,0xb19b9b0b770b115b,0x1518b6d5ad0e17b7,0xfba928820b74b78d,0x84ba00a1a1909101,0x8b0c0c8baa3b223b,0xb7b84b7b7b17b17b,0x15b3c3c5b9dbdb97,0x87b7b0b770b1eb7b,0xab70b4c6678aa4b8,0x7a5571a10b50b151,0xb7b7667a71b551b7,0xdbdb9777b7beb7be,0xb10b0b15b3c3c5b9,0xb24b4e77b7b0b770,0x32b17b1e133127b7,0xbeb7b8b557b112b3,0xb1dbdb4e17b7beb7,0x10b770b115b3c3c5,0x6d5574c6670e17b1,0x4b77cbb71b551b77,0xbb7bcb4ceb7b7667,0xbbb10b10beb191df,0x5b4b0e7db9db9774,0x770b110b773c5b3c,0x2b332b1713310660,0x8eb7beb7b76672e1,0x1db2e10b10b14c78,0x5b3c8d3c5b0e17db,0xe70b770b113c5b7,0xdf70700e72747472,0x73b747473b1e7a24,0xe1df7b774740e787,0xe71e7b5e74c87b89,0xee74bde787b7b4b9,0xdf70700e72747472,0x73b747473b1e7c24,0x87b87b776760e787,0x7b52f7b4c7b7b5e7,0xde787b7bde1df9e7,14580415]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 32 [0x9d82000d534182e8,0x34192e720da5341d,0x2e720364185d7205,0x3414ad72000d341a,0xdb8205341b2e7205,0x34109db820534109,0xdb7205341db73905,0x5341c2e73905341,0x133d7205341d2e72,0x205384133d820364,0x5d820535ad4133d8,0x84195d8205341899,0xc8203641c2d72053,0x8409ac820534189a,0x92053844aac82053,0x641ac720538471ac,0x7203641d9a5d8208,0x64097b7203641a5d,0x7b7203644a7b7203,0x364717b82064b91,0x6417b72086417b72,58083]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2136 [0x32b2b71713310660,0x6673113db112b337,0x78e14c788cb8cb87,0x9793c8d3c9171e19,0x8b5578b664e7113c,0x4b6db8b71b551b77,0x8b8bcb0e8b766767,0x77979774e8b291df,0x6e73c93c9bb78b8b,0x3737ab727fb7fb72,0x5b797db7db797ab7,0xb7db7675b71c71c7,0xe8bab73737ab767d,0x71e8b9e71e8b5e71,0xe32049b44b200cfe,0xb2e2b5b2b3ee1df6,0xf1df1db1dbdb1e15,0x9b1b4bab9b0e3910,0x1e11e2b1e3ab4b1b,0xf8e34b04b04b09b0,0xe1df17e2bae3ee1d,0x1e2b9b4b9b4b5e1f,0xc0e3f94df2e2b1e3,0xb01b01e31e2b1e31,0xb001b1b001b1b001,0x1b06b0df1b01b001,0xb8975b89704fe35c,0xbb0e371b1b787875,0x1e1bbb6b5c1e1b6b,0xab7b26fb6fb6265c,0x7bdb9b97ab8b3535,0x1b1c51c55b1b97db,0x8b6363366ab1e65b,0xb59b5702fe68b6ab,0x658b7b58b8b1b551,0x71b8b558f1df1b1e,0x1b51b1e68b69b77b,0xfb6fb624e68b2e65,0x97ab8b3535ab7b26,0xc55b1b97db7bdb9b,0x636ab1e65b1b1c51,0x1b59b5702fe6ab63,0xb1b1e657b58b1b55,0x8b69b77b71b8b55c,0x227b7e651b51b1e6,0xb60e27bab47b447b,0x7b0e37b7b227b0ef,0x62b332bcb117b8ca,0x9b70e6547b0e2646,0xb8b0e7b1b551b77b,0x5664b67b2e68b0e7,0xb8b6bf7b7b667b66,0xb447b227b0e67b68,0x227b0e460e27b447,0xa7b29fa7b0e47b7b,0x567b663b443b4c7b,0xb1b551b77b8b70e6,0x4b67b8b0e7b8b0e7,0x1df7b7b667b66566,0x21e67b6bf1df8baf,0x5ab54b7b26fb6fb6,0xdb7bdb9b978c4bab,0x5b1b1c51c55b1b97,0xab4b6262266ab1e6,0x1b551b59b5702fe6,0xef1df1b1e657b54b,0x64b69b77b71b4b55,0x4e64b2e651b51b1e,0x45ea0df7b2646462,0x70df7729fdf1df45,0xb45453b1b7787b83,0x61dfee68af1e63b1,0x551b5370df572e6c,0x1b1e657b5cf1df1b,0xb71b601df55ff1df,0x1e6002df6370df77,0x23e68af2e651b51b,0x3535cb7b26fb6fb6,0xbebdbeb97724dfcb,0xb1b1c51c55b1b97d,0xbcb6262266ab1e65,0x551b5ebeb702fe6a,0xbcb1b1e657b54b1b,0x6cb6eb7eb7ebcb5e,0x4e6cb2e651b51b1e,0xb1ab0e126fb6fb62,0x55b1b11db1db2e1a,0xe6ab1e65b1b1c51c,0xe11e69e102fe6ab2,0x7e651b51b1e6167,0xb3ab0e32041b41b2,0x1e15b2e2b5b2b33a,0x391402df1db1dbdb,0xe3ab4b1e1bab9b0e,0x1b001b001e11e2b1,0x17e2b05fe31b01b0,0x9b1e1b4b5e1302df,0xb2e10b0b18ebeb9b,0xb115b3c3c5b1dbd,0x131319b860600b77,0x17667112b332b171,0xb9b77171e1302df7,0x91e1917db3e189bc,0xb860601e71193c3c,0x2b332b171e131319,0x1402df7176671331,0x9cbaa8afbaa0e70e,0xaa1a9b193c3c9911,0x5f8a3dcba7842df7,0x223ba007baa22aaa,0x8dccba4ca9b00a3b,0xa702dfacaa89b0ea,0xdb98b9b9b89b89ba,0xb9bdb5b3c3c5b9db,0xb0b9b0e79b0bdb9,0x9b9b0a0a8cb829b2,0x9bcbaa3b223b7b7b,0xba9b9b6af89b9bcb,0x1c22b222b2e2a7b7,0x84df0e21c2db2db2,0x1b22ab2e64df0e24,0xfe2abab1e2094df,0xe6f8e2b0e2590df0,0x2b7af3e2b0e25e2b,0xa1b1b88a8a88f80e,0x2119b2a2cb1b1bcb,0xb0e19ba99fbaeb31,0x19b9b12e9119cba9,0xdcb9b7942df79b9b,0xe9229bebcbeb9b23,0xeb77eb9b00eb9224,0x9b9b99779b9b9988,0x90e10e9d02df9977,0xfcb88cbfbcb88118,0x1e98282921e8683d,0x2df080880e78bb8,0xcb883b223b7b7b8e,0x7b7b0e8f02df881e,0x9bfb9b9b99bdb898,0x9b0e9829b292883e,0xb7b09b08779b8998,0xb9bcb9b9b3b223b7,0xb0e9b012df89b9bc,0xb19b19bcbdb9b7b7,0xe02dfcb87c204df8,0xb093c99b9eb09bb0,0x186af9b0e9112df9,0xb95b2e95b9cb819b,0xb00f9bcb9bdb9b9c,0x464df7cb70b9bdb9,0xf02df80b0bcbcb77,0xdf80e9cb4e9cb0e8,0xb1e78cbcb9b9b012,0xb112df9d02df5e9c,0x9299299877cb89b9,0x3b9b77cbcb2e989e,0xf0e3b2b2b0e3b41b,0x1b1b3b95b5b9d82d,0xb3b3b882df1b3b6b,0x223b3b72f3bbb6b6,0xe822bb3bbb3b003b,0x3bcb1b1bcb3b3b21,0x9fbb83b3bbb3b80e,0x23b22023233e2880,0x21b221c2db2db21c,0xab1e2194df1b22ab,0xb0e200fe002fe2ab,0xb81b1b2e88bf85e3,0x232335b22cb1b1bc,0x1e22e4223230e25b,0x283df2240e2083df,0x25b20e42422483df,0x512df2e292e25b2e,0x2b2422e12df1b224,0x2b2b41e2b612dfae,0xb2b8cf2b41e2b1e4,0x1b1b41e8712df842,0xe25b25b2241b1b44,0xa3df2e22e41e25b0,0x5b203e240e241e29,0x21b21e492e25b2e2,0x41e3b1e4004be042,0xacf843b3ba12df3b,0xb41b1b441b1b41e8,0x30e2b391919390e5,0xb0e05b05b2b2b32b,0xd3df7000b0cb0e0c,0xb3e2b3e90b0b1e02,0x700cb2e00e5b00e5,0x5b1e982e96e5b0e0,0xe5bcb3e5b5e2b3e,0x2c02022b2b6b776b,0x3e6f2b01ba02021b,0xdf031132b02b332b,0x3df1f3df00bb0de3,0x2c4242025c5c00bf,0x2b00e2b612df2b04,0xb2b2c0a0fbb0802b,0x5b2b2bd12df2b2c5,0x2b95b5b85b992c5b,0x2b2c3e2b41b1b42b,0x5b89af2bc12df02b,0xb5bcb8181888f80e,0xf8cbcb8bf85e95bc,0xdf7cb70b6bcbcbb9,0xdf80b0bcb6b77564,0x5bcb0e5bcb0e8712,0xcbcb8cbacf83e90e,0xdf1e91e5b6b1e76b,0x776b8baf89af9412,0xb1e93e5bcbbe5b6b,0xe200e24246b776,0x24ab40b40b4ab1e4,0x1b0e21b0e2a80df4,0xe428e423e422e424,0xe6b6e41e01e47e01,0x1e41e6bcb6b1e41]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 32 [0x3417b7ba036417b7,0xd8205341c1d73a20,0x41b5d769205341c1,0x98205341c4d72053,0x31aa897205381aa8,0x8205384109899205,0xd1d8992053410989,0x341d1d8982053841,0x820538414a899205,0xe918982053414a89,0x2053847189920537,0x8718982053471898,0x8972053718972053,0x9820641896208641,0x3418986ad2053418,0x69205341898cc205,0xd93c852d20531897,0x20364713c8203641,0x61095b72036413c7,0x15b7206b915b6203,0x2086415b720367]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2033 [0x1b0e24e400e203e2,0x2ab0e41b0e21b0e2,0x24226b1e42204242,0x221b421b424221b4,0xb6b3b6b0e400fe04,0x76bcb73b3b6b0e43,0x5b2e1b6b1b0e486b,0xb1b3b2b2b7af3b0e,0xb1b1b3bab0e5bab5,0xb0e41b4ab41b55f3,0x48cf4abab2e4ab4a,0xb8e4a12df43e5b1e,0x12df1e5bcb5b3e46,0xb2b6b1e42b6cf2bc,0x1b1e4de5bcb5b2b6,0xafb0c2a0e5b1e6b4,0x9db9db961e922cfb,0xdba5b91c91c95b96,0x65dbadb9b4ba8b9b,0xb2c5e9a55adbcb65,0x5a7e90c550c0c9b9,0x58e9122df0e92e5a,0x77b447b9b55cb8e9,0xb6babab6b60b0b65,0xb9b0e65ab0b7b7b0,0x9b665365db0baaba,0xdf0e570c550c0b0b,0x2df57f12df1e5022,0x93c979591e575522,0xc2a0e59b0e59b3c,0x9db961e922cfbafb,0xc91c1c3c95b969db,0xbadb4b5ca5b5b991,0xdbcb6565dba8b6dd,0xe9a322df55422dfa,0x90c550c0c4b0c4b5,0x59e92e54ba4b5a9e,0xb0fb020cb55cb8e9,0x929db9db921e920f,0x9bdba5b91c91c95b,0x86767abadb9b8a8b,0xf07e95e05e91e0ab,0x22df0e9075e0722d,0xb19b9b77cb03fe98,0xb191e1999e131189,0x9b819bbb9b9b8179,0xb19bbb9bbb119bbb,0x2df119b1e1c22dfb,0x1089b2e0df09b1f2,0xb13131189bbd9b1e,0x160f00fe1dc9bdc9,0xf8bb9b9b2e84e171,0xd22dfbd11dc82e0d,0xdc8bd8bb9b9b8ae1,0xcb9eb99b9bbb9bbb,0x1a8a5fcb79a9b938,0xfbafbfb922a132df,0x1a22a0efba0e29fb,0x6413312b332b1331,0xba93c3c92e1a1146,0x7a42df7aa032dfa9,0xa5f8a5fa0e13dcba,0x32dfac1a11aa0e18,0x91911909b9beb112,0xb8cb332df8cb9b9b,0x7b8cba5f8a822af,0x4ccb80083b223b80,0xc991199119aacb4c,0xb7789b0df11893c3,0x882c88dc89b9baac,0x14bdb88432df884c,0xf8cb9b9b91911908,0x1818b82cdb21532d,0x7b8cb2fbfb0e28,0x4664800eb3b443b8,0xc3c99119a11a9b9b,0x89b9b8cb778cb893,0x8632df884c882c0e,0xea11aa1e13112ca8,0xaa11a2ccbaa2c2c0,0xaa5a0dfacaaa22df,0xd32dfa0e1e22dfac,0x3ca0e9a160f1adca,0xfacacb77a1199a0e,0xc94e1311dbaa832d,0xa8b0932df1e1a93,0x13311a0e1331db11,0x5a0e10e3112b332b,0x3e1aa11aa8cba8b5,0x7a1199a0e3ca991a,0xe1a1e1a1a1e1cb7,0xdf9b114cfac11a1a,0xb1131199bdb11c93,0x9b99abb9b9b2c9b9,0x11bbbb99bb9b91e1,0x119bacacbb9b9b77,0x32dfbb9b9bbb9bbb,0xa2c0a19b9b19b9bb,0x11a9a3a1c30e102c,0xf9b3a30e1acaacaa,0x2ca2c2cadcadca60,0x9b2cbbacac2c2c11,0xadc2c701df2cbb9b,0xaca9a22dfa160f19,0xe1b22dfaca5a0df,0xdf60fbbdc7a79bfa,0x60f160fac13af5a0,0xacbb1bb1bb19b19b,0x9bbbacbbacbbac9b,0xb9bcbcb6af9b9bbb,0x5b1e9d93df332dfc,0x1d9b11db1e15b2e9,0xf0bcb1e70b9bdb9b,0xf958f4e9cb11132d,0xb9b9b532df99d02d,0xe11e91919cb77cbc,0x19b1b32df932df91,0xfe910e71cbc22df,0xd0e9442df0e90e10,0xf58f702df9b77cb3,0x2df3bd1e9432df58,0x3ddb1d1d1db19362,0x1232df3dc5f242df,0xdf9412df58f958f1,0x3d58fd61df58f632,0x4cf19c193da4f58f,0xf13dd22df11d13af,0x42df9143f87fb42d,0x3d9342df9922df91,0x664c3d83f542df3d,0xdc1b551b7550e74c,0xb7cb76673d7adc55,0xadcdc77cb7784c7a,0x2df77197917191e7,0xb73c93c919197724,0xe9cb669b77171dc9,0xb0b550b2e90b0b0,0x1ab0ba0b0b9b0e67,0x9cb7780b0b166736,0x17171cb7a779b9b9,0x911e99b99442df99,0x7b999b17179b1e91,0xab6b70b0b0e77b44,0xe67ab0b550b6bab,0x673610b0baabab9b,0xb9b77cb7780b0b16,0x717171042df7a779,0x3c919191e7542df7,0xcb80e79b0e79b3c9,0x7ab71e11e71e18cb,0xcb81e72e1cb1ab0e,0x42df73e14c2e7cb8,0x11e71e15e701fe1b,0xb32b2b172e1d42df,0xf2bbb2bbb3b1b1b3,0xb95b5bbb5b99bb07,0xdf3b6b1b1b6b0e2,0xdf2bbb1e2b3bbbe8,0xba10fbbbb2bbb252,0x52dfbb2b2bbb2dab,0xbb1e2bf42dfecbb6,0x52dfbbbb2b2bbb2b,0x5b2b2b0a2c0bbbb0,0x3a39f2ba4b3df2ba,0x2f3dfa0e2b311a13,0x2ba2baa3b2c3b5ca,0xaa0e2b952df2ba2b,0xa2b2ba2d0ea352df,0xb2ba3e2beca752df,0x23b4a42c23babba2,0x952df2b2b252df2b,0xdba1c1c10fa39f2b,0xba0e2b1cadbdb2da,0xbabec1ba1b552dfa,0x83ba3b5e2b152df2,0xdf3bbb3be80df3b,0xb10f02fe2bec3be8,0x2dabba452dfbb5e2,0xcbb852dfbbabbabb,0xb2b42b5b45b2b2be,0x3e32b2b42b40e2b5,0xe35e2b152df0e2b1,0xb5b0e2b3b2b5b2b0,0x3b03b3b093b11905,0x62df1b3b3b0d52df,0x3b1103e2b0e3b0a,0xf3b03b3b0590df3b,0x3e2b0e33b3b0590d,0x1e52df80e2bf52df,0xcb1b1bcb11b18818,0xe35bdb5bdb331e2b,0xb3b1e5b91195e2b0,0x5b5b6b3b76bcb3bc,0x19c52df191990e31,0xb0e5b162df3e5b19,0x5b3e2be6f2b6b776,0x3e35b2bc3f2b5b2b,0x3b3b3e2bc3f4e2b1,0x8113b1e2ba3b3b2c,0xdf3bbb3b8b0df3b,0x62df2b5b2bec3b8b,0x199062dfa5b0e2b5,0x1b362dfa0e39a2d1,0x62df3e2b0e3ec1ba,0x1bb1262dfbb0e2b6,0xb462dfbb1bb1bb2d,0x9c8cb8cb888f8ecb,0x30e91c9395b11e5b,0x9c9c8452df9c9939,0xb6b1e70b6b9c8e3f,0x1e5b89c11e52df80,0xb6b776bcb8cb81e9,0x19c911e90e5b10e5,0x6b9c19c1262df9c9,0xb35b5b35b5b10e71,0xb1e93e5b862df5e5,440182]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 32 [0x415b7692036415b8,0x7205341f6d73a203,0x4109d982053418ad,0x20364142dd982036,0xd1d982036414ad98,0x64b91d972036410,0x41d972036471d982,0x1d9828641d962086,0x3641d9891d20364,0x3d72790341d97692,0x3ec41f2e8203641b,0xa72053716b2a8205,0x37e912a820371492,0x12a82036712a7205,0x92053712a8205387,0x12a7692053712a8a,0x20531b12a72053ea,0x36412a82086412a7,0x2053f1d412a86920,0x1dad72053ca412a8,0x534ea1c5d820534,2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2130 [0xab56b56b6b1b441b,0x52dfab0b0b6b0bab,0xab6b6bab19f9b9b8,0x1b2b1b2bb52df1ba,0x1b01b1b2b1b2b0e,0xb6b76b76b6b56b1b,0x1ba6b6b19f462df6,0x1e6b31b31b3762df,0x1b90e6b76b5b6b5b,0x1b6b6b5b6b5b95b9,0xb1e2b7af2b1b1e6b,0xe2bab1e5bab2b1e5,0xab2e2bab2b2bb2f1,0xabab32b2b32bab2b,0xb1e5b1e2bf52df2b,0xb2b5b5e6b1b3b1b3,0x62df2b2e5b162df5,0x32b6b2b2b6b5e2b6,0x5b862df5b2b32b2b,0x3f1e6b5b35b5b38e,0xafb8b2a0e5b2e6b9,0xbadbadba5ca22cfb,0xc95b969db9db9694,0xe95b5b991c91c1c3,0xc8b676e62df7dba0,0x2c5e9a8b8badbdb7,0xa5e98b778b8b2c8b,0xb06fe98b77a8ba8b,0x127fb7fb7278b778,0x1db1db2e1ab1ab0e,0xdb15b71c71c75b71,0xb76767ab7db13131,0xe7cb9b9b81e75e1a,0x7ae1f62df700fe11,0x3df3b772df223b9e,0xe23b602df3bbba9,0xbf42df223b0e472f,0x2df2b332b3152df2,0x2b311813310f2b67,0x2b3b2b2b41b1b42b,0x3b95b5b95b2b2b5b,0xf1b3b6bbb3b682df,0xe2b6b6b3b3b982d,0x3b72f3b72f2b2b3b,0x2b82b2b372df1e2b,0xf472df82b2b672df,0xb223b43b1b88572d,0xdf3b003b72f3bbb3,0x21e822ab0df3ba72,0xe3bcb1b1bcb3b3b,0xb95b3b3b5b3b2b2b,0xb3b1b5b993b0e5b3,0x3b82e3b6b3b1b6b5,0x72df3b81e3b72fbb,0x972df872df83b3ba,0xb441b5b45b223b88,0x3b223b0e4bb25b25,0xb8eb444b3b4b3b00,0xe3b41b1b43b3b48e,0x2df3b3b5b3b2b2b0,0x95b5b95b5b3b3bd8,0xe3b6b3b1b6b1b3b,0x83b3b4b3b82e3bbb,0xf3bcbcb88b72dfbb,0x32b2b3b0a0df0a0d,0x2df1e2b252df2bbb,0xcbcabca0e10f2be7,0x32f6b3df40f2b2bb,0xb2bbb1b3b1b3b40f,0xf0e5bbc95b2b2b5,0xb1b6b5b2b2b5b991,0x10f2b2bbb1e2b6b1,0x2dfbc2b2be72df2b,0xcb03bbcbcd72dfc7,0xdf9191c39903b1e,0x2b32b30e2b3911fa,0xb6b1e5bf72df5b2b,0xb1e2b1e90b6b1e70,0x3b76bcb3bcb3b1e5,0xe9272df2e96e5b6b,0x2df0e5b5e2b3e5b1,0xb6c06b776b4e5bf7,0x5b332b335b0e2b0b,0xf2bbb0e32b2b5b2b,0x1bb133bb2bbb4b3d,0xcbb3f3dfbb2b2b31,0x2b372df1b3b1b3b5,0xb2b07f2bbb5b2bbb,0xb5bbb5b99bb5b5b2,0x2b6b1b1b6b2b2b95,0x2bbb2bbb2b2bbb3e,0xc0ebb082dfbbbb2b,0xf872df1ecb8bfbbe,0xbb19c452dfbbb93d,0x2df5b5b3dfc72df1,0xdbdb5b5b1c1e5bb8,0xf0b6b1e70b6b2e5b,0xe91e5bcb9ccb472d,0xf97fcbcbb72dfbb1,0x1e5b6b776bcbcb38,0x82dfbb9922df1e9,0x9cbbbcf991df9c9c,0xfa0df90e5b6b776b,0x5bc82dfb82df5e5b,0x6b6b1e76b6b1e98e,0x52df972dfcbcb09f,0x82df5bd72df9c9c0,0x76b5bdb5bdb0e5bc,0x5bcb9ccb572df6b7,0x91e5b6b776b1e91e,0xe5b95b5b6b776b1e,0xf55652df1e1b1e94,0x3b4df6bf82df6b3d,0x6b1b6b1b7e6b56b7,0x1b3b1b3b6b1bab0e,0x1b2b282df1b6b6b7,0xb1e6bf82df0e6b2b,0x91e6b776b6b5b6b5,0x1b6b5b6b5b95b91b,0x441b1b6b6b5b6b5b,0x9b8b3df55852df1b,0xb0b0b6b0babab76b,0xe6bab6b6bab6b6ba,0x82df6b71b3b1b3b0,0xb6b9b0e6b2b1b2b4,0xe6b776b6b5b6b5b6,0x6b5b6b5b95b91b91,0x4b4bbb1b1e6b1b6b,0xe72df1e2bbba72df,0x82df6b1c9e5b4b5b,0x2df6bd0fbb3b4dff,0x9b4b1e5b4b2b2b67,0x4b6b4b9b9b4b4b9b,0xb1e5bf72df5b6b4b,0xb2b9b2bbb2b9b2bb,0x82df5b5b2bd2f2b6,0xf801df4e5bc82dfb,0x6b4b9b6b9e5bfa0d,0x1b41b21b6b4b9b6b,0x1b31bb52df1b21b4,0xc1b6b6b1b6b1b1b3,0xbdbdb6b6bdb6b1c1,0xbab6bab6b5b6b1c6,0xe1bab2e6bab6b5b6,0x6b76e6b1e1b5e6b1,0xfc91df19f692df1e,0x77e6b792df6e6b19,0x3127b7b26b1bbe6b,0x32b332b17bdb0e13,0x3e13e7b8b557b311,0xb1193c3c91e1917b,0xa1131317b117b77c,0x8b8b012c2df112c1,0x32c32b2b2c12c110,0xbcb8b558b31132b3,0x2df1e12c2c0e12cc,0x2f2df3327f3e3189,0x31e2b4e33f2df3e3,0x2b1e3e92df2e2b0e,0x80801b2c01b2c01e,0x882c6c06c06c06c0,0x6c2cb92df2c0e32c,0xf86c86e1df8a92df,0x16ccbfc92df6c8db,0xc3df2c1314df2c1a,0x2c11cbcb8b08b010,0xe12b2b2c0e32c2b1,0xe10e2c0e18b558b0,0x327f3311d92dfbd0,0x4df8e32b33414df3,0xe2b42c042c04e3c1,0x6c06c06c06c01e11,0x7a2df2b4a2df2b2b,0xe31e1d92df11e2b,0x2b0e36c2c0a2df2c,0x2df6c5e1f92df15e,0x134b103f16c66f1a,0x19b0e1313024df9b,0xf131318b08b0ebeb,0x17b11a92dfbd892d,0xd18b558b112b332b,0x50c517b1e1f92dfb,0xc56653530e54b4b,0xf5adad8c58b05050,0xdf58b0e52c55b92d,0xb1512a2df56c50a2,0xe57b35356c32b32,0x5044535357b4b57b,0x55c92df58c57b050,0xdf54b51a2df8b58b,0xe57b32b32b1513a2,0x1cb1171f110e57b0,0xcb7b4e14b2e13c5e,0x7b87b1e1fbcb7bfb,0xb81e1cb7bcb2e7b8,0x31992df84b0b0df4,0x8be1cb4c4ccb30e1,0x7bcbcb8cb84b7b7b,0x551b1e51e6567b4c,0xfb654e60e54b551b,0x1b551b1e5ee6fb66,0x5a2df1b1e630e535,0x1e62c7b7b4c1b0e5,0xe101f115e651b51b,0xdf1e15b0e19c15b1,0xe1991e1494df854,0xb1b44df0e1164df,0x2e81cb2e10b0e171,0xb8cb8cb8cb8cb8cb,0xe1f92df5e19c1e1c,0xc89c9c83cb83cb85,0x2ecb0e1cb8cb89c9,0x1b1b6b0e45cb4c4c,0xf59b57750e0b556b,0x1b31b3ab44abd44d,0x45e44df1b531b30e,0xdf551b1b2e421b1e,0x31b35a2df1b551a2,0xf4c1b2b1b2b4431b,0x6a2df1bcb1b4290d,0x1b1e41b4411b11b1,0x31a4dfcb53930e65,0x3c3c990b0b0e9535,0xb0b51e60b4b54b59,0x53566fb2fb20e650,0xb6654b3322dfcb53,0x5cb466441142b332,0x3930e65cb0e64bcb,0x50e953532a4df9b5,0x9b593c3c0e950e0b,0xfb20e650b660bbb5,0xb6653a2df3535fb2,0xbcb466414412b332,0xe67b7b1b56a2df1,0xb6fb0e626fb6fb62,0xb1b95db5db59566f,0x35ab55b1b1c51c55,0x656ab2e6ab6ab535,0x4b51b551b1e502fe,0xe58a2df1b1e61e5,0x51b1e64b4c4b4c1b,0x97bfbcb8aa5e651b,0x3c3c991199117b19,0x882a2cb778184b19,0xba7b9a2dfa7b71fa,0xb80e22c3b80087b7,0xb4c4ccb07b7b03b3,0x887b7b1e8c]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 32 [0x498a82053416b8a8,0x20341498a7203471,0xe918a820537098a7,0x920364718a820534,0x4718a9205384718a,0x20534718a9a92053,0x418a82036418a769,0xa92053418a820538,0x117d7692053418a8,0x34716b70d820534,0x103e720347170d72,0x534113e720353d4,0xb6b8203471496b82,0x5371096b8205341c,0x6b8205341096b820,0x47e916b82053414a,0xb820547b916b8205,0x534716b920584716,0x6920534716b9a920,0x134d724b053716b8,0x3471cb4982034ea,0x20341cb4972]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 1780 [0xeafb98db12118292,0xc3c0e980e189a110,0xc8a2cb77818cb193,0x3b882c8007b22a88,0xb07b7b03b222c23b,0xdfbb0e8aa8b0c0c8,0x2b332b80d2e81a0,0x330345f001b2c0e,0x4e2df0306c380a0,0xda2e083b20e03b5c,0xdbb080e0aa2df00c,0xa2df2c001e802c0c,0x305b002c006c2cb,0xb090e03033e05b03,0x30e01b030905b05,0x4e03b006b0e01b0e,0x88e01e3b1e082e3b,0xc5e8ce0cd00cd2e0,0x303006ce9fca2df6,0x3df2e08c7e08c0e0,0x2df2e01ea0bfe0e7,0xf06cafa2dfa0e0aa,0x7b7bea2df1e0da2d,0xf7b6c5e0a26fa6ca,0x9a11aeb2c8aa7b76,0x7818cb193c3c9911,0xe8aa8ca8282a2cb7,0xb82c82c82a0dfbb0,0xc8b883b3b80e22c3,0xe0880b2df888b0c0,0x2b03303e1f0042c0,0xd3df800e1002b03b,0x25c04f3df0306c3f,0xda2df00a0fa0020,0xc3b02c0a0fbb080e,0xf82c1e3b5b2df3b2,0x3b2df2c002e80b2d,0xf0e02c1e03b06c2c,0x6d0df319beb81b2d,0x808bb0ea2dfbb810,0x2df2c088d0df0d80,0x4f8c0505c554b61b,0x8c0280dffa2df0c5,0x7b48b0c2cba2df0c,0xc8c07b0c7b8c0505,0x23233e28bca2df0,0xdb1e25b0e23b25b2,0x24242329922db2db,0x2e2ab0e21b2ab23,0x2a0f22a0f2e286e2,0xe3b0e2ce03b1e00e,0xb2df6c5e82b2df85,0x3128119b886c99f4,0xbdb911829b2ebeb8,0x19beb15b3c3c5b9d,0xd828282880b770b,0xb0808803fbb0e88c,0xc0c8b883b223b7b7,0xb7b0e82b2df888b0,0x7c70c660c0c54f87,0xc8b56651b551b77c,0xbab8b25c8b6c0e60,0xc0c8c0c8c262fb68,0xdf0e0c54f0c54f0,0xc8b28b20c20c0c28,0x3b2df07b00e0c8c0,0xb23b80c80d0c6c0c,0xc0c7b07b00c6c23,0x6b70b0b70c440e7b,0xab66ab54456babab,0x7b7b442fb47b27b2,0xc7b7b0c7b0c7b8c,0xc8c7b7b27b27b27b,0xc4b0c4b2df07b00,0xb7b23b23b87b7b0d,0xfb7b27b7b0c1e7b8,0x1fb1fb0e127bfb7b,0xc4b5b7b11db1db2e,0xdb1db1315b81c7b1,0xabcb67b64cab7b31,0xbcb2e7b87b87b5e1,0x5e16b2df05fe1cb7,0xbcbcb8cb84b7b7b8,0xabb2cbb3abb7b4c7,0x3b1c2dfabbabb30f,0xea2b2ba5baa3b2ca,0xabb2bbba2b8b2df0,0x990ea2caa8cbaabb,0xb0eacb77a8a2d0ea,0x39f39f5e2babbaab,0x2c3b3b5e2b2d5e2b,0x7b2df2b1ba3b3b1b,0xa0df3b83ba3b1e2b,0xec3b6a0df3bbb3b6,0xa998b2dfa2b98f2b,0xa0e2b9a5b5b2da5b,0x6bec1ba1bab2df6b,0x2dfbb3e2b98f7e2b,0xbbabbabb2dabba9b,0x4e31e2becbbbb2df,0xe31e2b1e392e2b1c,0x1e91ba001bcb001,0x904fe3cb070cb0cb,0x76ba0e3995b95b0e,0x77cb7e96bcb1b71b,0xb56525fb5fb525cb,0x95db5db59565db5d,0x5ab55b51c51c55b5,0xab56565ab5ab5353,0xb0c8b0c1e51e71e5,0xde51e71e5703fe58,0x2ca02b33a32b2ba,0xb3bba30ea33a5baa,0xfaacaa3cabbabbab,0x90ea2caa8cba1c2d,0xeacb77a8a2d0ea9,0xb28a2eb0eabbaabb,0x3b22a23b3b1ea007,0xaa8aa0ca8b07b7b0,0xbba99a0e3ca99119,0x1ea8bbcbcba0e7aa,0xea1108ba00aa0a0d,0x132b33a37b2df2b0,0xacbaa11a0ca8b37b,0xf0eacb1ea3c2df0e,0xa1a2c1a0df2c1a0d,0x229a0c2dfaa11aa1,0xfbfb0e2a9a9ebeba,0xb2ba1a71f1a33112,0x1466431132b33a32,0xc2dfa93c3c92e1a1,0xe1cbcba0e7aabba4,0xb0e1a1e18cb8cba0,0xe2a181ebeba3211c,0xb88cb8007b2fbfb0,0x7beb03b44cb43b3,0xc99119a11a884664,0x8cb8cb778cb893c3,0xdfaca0e13118cb3e,0xe12caa2ccb0ea8b2,0x9aa0e1aaa22dfaa0,0x1cb77a1199a0e3ca,0x331db11a0e311abb,0xa8cba552ba2b2baa,0xa91a1e1a4e19a11a,0x11cb77a1199a0e3c,0xbbbba4b311db0e1a,0xda4b11bbbb9b2df,0x892df0c2dfcb0dcb,0xbb91e1bb99ab0fbb,0xcb77cb1199bb0e3c,0xbbbb1a22dfbbabba,0x18ba55ab2df7c0e1,0xb1bbcb7a78d7c715,0xd7c71518b5bb2df0,0x8b8b01bbfb2df78,0x33bb32b2bbb1bb11,0x8b558b133131132b,0xbb11bbbb0e1bb12c,0xb1a0e1bb11eb2df1,0xfe91c3c3e9da0dfb,0xa1ba3b81bcb3ba02,0x1e9a992df885c2df,0x5b3e9cb778cb8cb8,0x85ba5b6d2ba995b9,0x96bcb1b71b76ba2b,0x7a8cafa6c2df8a3e,0x6c03bcb77cb5e987,0xdf001ba0e0a3b200,0xd2dfbb0a0a0cc2,0xc5c00de2df5e2df0,0x1ea0a0bb3e0cda05,0xa006ca3d2dfa00,0xb1e082e3b5e0403b,0x905b05b094e01e3,0xdf2df1b1e01d2df0,0x1fe0cd7e06b6b1e0,0x4d2dfbba8a8a8a80,27835]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 32 [0x949720347109498,0x8203410949720371,0x1c49820347123e49,0x34714a498203471,0x91498203414a4972,0x347b9149820347e,0x7149820384714982,0x20347149833e2034,0x49769203471498a9,0x92034149724b0371,0x9aa76920341497a,0x20538109aa820361,0x641aa720530c1aa7,0xa969203641aa8208,0x841aa9cc2053841a,0x53f1d41aa8692053,0xaa72053ca41aa820,0x3641d2d82c90531,0x72053ca41d2d8692,0x205310b62053710b,0x151d9205347151d8,0x69205347]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 1908 [0xa2b2b332b0e31e2b,0x301ba1e0cda1e033,0x1f2df1e2df00a0a0,0x6e2df000d2dfbb00,0xcda005c5c00ee2df,0xa3a0cd0cd02e31e0,0xe3a3a8b1b1ba331e,0x2b3b2b3a3a0e3a0,0xb2df2b0e302b3b2b,0xc2b33053dfac2ba7,0xcda00e3ac2bac2ba,0xdf0a0a01ba45f00e,0x5f04f2dfbd2df6d2,0xd2df0fc2dfec2df4,0xc02d2df6c0ad2df7,0xa01baaa2df0cd1b2,0x6c06cfbf0cd6c080,0xfa0e31ea6c22f0cd,0xf8fa5d2df6ca8d2d,0xf9d2df6ca79fa6ca,0x2b5b0e2b5b2b6cd7,0xe2b1e383e2b2e33e,0x905b05b090301e31,0x1d2df0e0bf2df0e0,0xb6b1e0ef2df1b1e0,0xe0cd2e0cd4e03e36,0xb8a8a85e327f2e30,0xb02b8b1b1b8ba1b1,0x2bacac2b200e2b02,0x2b1ba0330331e00e,0xf00bb33080a02b33,0x5c5c00fe2df7e2d,0xc0cd082b2e01bac0,0xb6b2b2b95b5b92ba,0xb2b2bac2b2b6b1b1,0x9090083b40e02b3,0xc2dfa09098f2df2c,0xdf0bb0bb0800330d,0xa4e0cb2c005c08e2,0x95b5b902c0bb00,0x3b302c006b1b1b6b,0x330333e083b40e03,0xcc2df000e3001ba0,0x5c09e2df0bb080a0,0x4b00bb4e0cd2c00,0xb00cb1b1bcb001e8,0x7e0303b0306cbb04,0x33e01e3b1e082e3b,0x905b05b090e030,0xd7e06b0e01b0e01b,0xcb81b1b2e802fe0c,0xac901dfaaccb1b1b,0x2c0aa8b2dfaac3ca,0xaa5baa2caa8cbaa0,0xae2dfa880eab22df,0x7a8a99aa2d1ea5ca,0xb0e31e2baabbacb7,0xa93aa080a080a1e2,0x3a5ba5b9a95ba5b9,0x3a8a8a88aa88aa0e,0xb776b3399a0e5ba9,0x3c0ebba3a0e3a336,0xb9b2dfbbbbac3ac3,0xdf5d2dfcb8cb8bbb,0x99abcbbbb06c0a92,0xbbb93935b5ba35b3,0xa6b776b8899bb0e5,0xbb83b22dfbba3bb3,0xbe2dfbbaabbbb8bb,0x2bac2babbbba5cbb,0xbac1e2b5ac0e2b55,0x2bac1b3b1b3bac2,0xb95b5b92bac6c0ac,0xb6bac0e1bac6b2b2,0x31b1ba31b36b6ba6,0x2b32b2bac2b2b36b,0xb2b3ac3bbaacabb3,0xac6d3dfab2df0e52,0xf1b3d2df32b32bac,0xb92df8d2df1bba2d,0x2af6c06c05cbb0df,0x5c5ca557ecec7daf,0xf2df56b0e5c1b1ba,0xa0ebb3a30ea52af5,0x5aa5c35c3bbbbabb,0x32b7d3dfbb2dfab5,0xbca2df1b4d2df32b,0xc06c0c92df9d2df1,0xb6b5576b6b74b4b6,0xfbc2df9c2df6b1b1,0xbb3a3a54b4b5ac2d,0xe5cbb5cbbabba0e,0xf2e2b0e31e2bbbbb,0xb04b01e2b5e38d3d,0xd2df34b04b080804,0xbb88bb4b04b01e3d,0x4b8c2df37c2df1e3,0x384b8bb4bbb5f2df,0xf4b3b5f38bb84b1e,0x1e3080df0e4b080d,0x1b31b5b8e1b7ae1b,0xe1b001fe1b31b5b,0x5daf55c57571b1b0,0xe1b31b5c2e1b5c1b,0xb1b92e1b71b1e730,0x2e1b5c1b5b1b91b5,0xe1b6b1b31b6b1b3,0xb5b6b36b5b05fe6b,0x6b1e1b1e6b1e1b36,0x6b1b1b00e1b01b1e,0x5c1b1e6b54b55c1e,0xb6b98e6b30e1b31b,0x6b1b1e6b5b6b96b5,0xb3e3440e30331b4e,0xe13e2b4e327f8e32,0x13e2b6e0403df001,0xe0e2f2e0e2f001e,0x5e1ff2df15e2b0e3,0x1cbeb1818b0c0c8b,0x9b801103f1e13131,0xf80889b9b809b08b,0x878f878f80808b78,0xb558b112b332b17b,0xe517b1e1ff2df818,0x55055656554b01f,0x8b0c1e58b0c8b0c5,0x3df3e5353be58b0c,0xb1e1de51e4b1e500,0x83dfb83df1e161fc,0xe15b0e19c15b1e1c,0xfc119911db1dbdb1,0xff2df10b0e1710b1,0x49f8bb849f2e81e1,0x19c1e19d849f8bb8,0xf4e1d22dfc22df4e,0x83bb83bb81e12a1d,0x19d89c89cbb89cbb,0xfbb9dbb103dfbb0e,0xc50e4559dbb203d,0x56b519f6b55e83df,0xb1bab5c57750e0b5,0x58b05050c5c55ab1,0x2b5535359b2e519f,0x5bb9d203df19f2b5,0x5bb15151303df5bb,0xb9193dfcb0e58b0e,0xb5cbdb0b190b90b0,0x3dfcb103df8b5bb9,0x9b57c70b70b0b529,0xe655203df9d58b9b,0xab0b355493df0c50,0xb90b0b53537c4b5,0x650b4b593c3c990b,0x8b08b050c0b0b50e,0x2b554b0e535350c5,0xbb15518b118b2b33,0x50e6554b0e54b4b5,0xb0b539355793df0c,0x50e0b50e95db0b30,0xb660bbb593c3c0e9,0xe535358b08b050c0,0x8b8b12b332b559b0,0xb55303df5bb15511,0xfb8b004bde0554b4,0xe08b0e0300301fe0,0xb7b7b9b1e0403df1,0xb8b9b8b9b7b7b9b9,0x7b8b7b8b7b8bce09,0xdf1b50e41b1b7b8b,0x56b1b1b6b1b1b883,0xb5cabab57750e0b5,0x1b1b5c1b5ab1b1ba,0xb1b9b0e50e1b01b0,0xb1b2b51e1b31b351,0x3df1b71b79d71b2,0x8b0e1bfd11b11b15,0x66983df652e60e1b,0xe95db0b30b0b5393,0x593c3c0e950e0b50,0x53e60b660bbb0b0b,0xe69b53f12df75353,0x71e6178b12b332b1,0x6674b1b5503df1b,0xbb11bb0e3004b4b0,0x4be5fa03df4b8e3,0x4b1104b4b004b4b0,0xb4b04b04b04b01e3,0xeb2dfbb1e1703dfb,0xe38c2df37c2df6e3,0xb013dfb03df4b4b0,0xe3903df34b4b67fb,0x5e31bb14b14b1bb1,0x7a0df0e4b7a0df4b,0x3df11db2df04b4b0,0xb94ff03df4b5e380,0x4b04b01e34b1104,0xdf1e3c03df34b04b,0xe31c7f14b14b1d03,0xaab5508b8b01e4b5,0x52b332bbb118ba33,0x4b3e8ba330e8b533,0x2df9d9d613df4b8b,0xb9c2df58b58b8bfb,0xb58b558b55ac2df8,0xbbb8b8b713df54b8,0xc2df57b558bbb8b8,12290907]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 32 [0x81d720347e9181d8,0x82064180d6203471,0x1e1d76920534180d,0x8203641e1d720537,0x71d5d82053841e1d,0x8205341d5d720534,0x116d86920534177d,0x34104df0d8205347,0xd82053471f0d8205,0x41d6d769205341f0,0x7205341a43e72053,0x902d805341eb02d,0x5347102d8205371,0x53e8390534102d72,0x534163e72053471,0xeb6a720347155d72,0x534137d6a805341,0x96a7205371096a82,0x3641096a8253710,0x6a72053841096a92,0x534b916a8205341a,0x20534716a820]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2054 [0xc3c9a93ca3c93aac,0xa3b2c3baa8b2dfaa,0xdfaa5baa2caa8cba,0xca913dfa880eae22,0xb77a8a99aa2d1eae,0x2b2b5b2e2baabbac,0xb2d8e2b335b2b1c3,0xa3b3b1b2c3b3b5e2,0xa3b1e2b813df2b1b,0x3bbb3b9a0df3b83b,0x6a1df2bec3b9a0df,0xe2b9a5ba5ba9a2b,0xbec1ba1ba13df6ba,0xbb3e2b6a1df5e2b6,0x13dfbbabbabbabba,0x1db0e1db4e1ecbbb,0x8895e192e11b0df1,0xdf84a0df84a0df89,0xe1c52df1e19d84a0,0xdf9272df9c13df98,0xb6fe13df9d9d9d13,0x3df7bad0e44c7b9d,0x6b50b0b50b550b44,0xcbab66ab776babab,0x71710eadcb778cb7,0x3c919193e7e13df7,0x5e00e7cb0e7bb3c9,0xe03038e020301c32,0xa4e04b9e0204b024,0x4ba0e0cc2df2e01e,0xba4b1e0223df04ba,0x21e4b5e0a4ba4ba4,0x3b0e05b02e230302,0x4090db0db0905b0,0xab01b0e0ab040303,0x2020023b02022022,0xf9e020200202f020,0xf85e3b0e25e0223d,0x1e4ba8a88a8a323d,0x1a110fb9a0e8119b,0x3c3c5b9dbdb0e901,0x2880b770b811eb5b,0xa0a84b82824b4b8,0x8baa3b223b84b84b,0xa88323df888b0c0c,0xa200110e0a1a4b8,0xa0e302ba11a543df,0xba008b55a0e02b2b,0xaebeba0a0bb3e0e,0x3dfeb00dc2df0a2e,0xb0db00a0a00eba42,0xeb0dbdb00fb0fbe,0xfbebdbebdbebfbeb,0xbeb01c01c1c005b0,0x6eb6ebabeb0e05b5,0xeb06fe0ebde0abeb,0xb1eeb5e05eeb1e0,0xb6b40b0b47eb0b44,0xab54feb7beb6baba,0x66eb6600eebab66,0xeeb2eb254f0eeb07,0x92919191eeb171a0,0x9011071eeb7ebeb2,0x3308a8119118fba,0x58b8118b2b332b0e,0x4b2e0202cb4b0285,0x80e2099ebeb904b0,0x804b00eb77eb0099,0x3e0df0eb030084b0,0x1eeb1e0eb0eb1e0,0xeb90eb20021eeb3e,0x1eeb200292299eb,0xb1ebeb0eb07b00eb,0x23303320e0110e0b,0xb543df07b0e30020,0x58b002b332bbb118,0xb1e0202ebbb028b5,0xe2099ebeb907b00b,0xb00eb77eb0099bb0,0xb44eb0bbbbb0bb07,0xb0b47beb5eb0b0be,0x6ab7eb6babab6b40,0xb27b0eebcb7ebab6,0x3eeb070723dfeb2e,0xb7ebeb2929eb9eb9,0xdb6fb6fb6db671ee,0xb6fb67eb3eb30eeb,0xb1ceb5bebfb6db6d,0xebabeb2eb5beb1ce,0xde6ab2e6ab62ebab,0x771b1eeb2e6171df,0x1e60c7b7b923df1b,0x71b71b1e6eb67eeb,0x130e12121e6eb2e6,0xe88b8223233e2113,0xe28858588b0e88b0,0x1e23e16e28b6e214,0x8b5e25e11e2125e1,0xe2abeb688aabeb1e,0xb00b040220b20b0,0xa8b822ab2ab3e240,0x1e00e28b228a8b88,0xb82e28bebeb8ebeb,0x28bce20228beb8be,0x1e2821e01e23e00e,0xa3013111e2eb8eb8,0x7b7b8b2b332b001e,0xe08ba011a8ba8ba,0xb1e0a2e08b8b0101,0x931130a11a008b08,0x33118aa9a98aafba,0xba8b2b332b108c1a,0x2028ba02a558ba8,0xe2092e1a08b1010,0x1a3e1eb77eb1199a,0x42e040224240e20e,0x80e780e7224243e2,0x4e28bde247676747,0xe71e2725e01e23e0,0xafba901101e75e27,0xa0e03308aa119db1,0xba118b2b33032b2b,0xb2e0202cba02a558,0xe209980ea99a0a0b,0xa1e0cb77a0099a0,0x2fb2fb8b232abb0a,0x98bfb03030fb0332,0x1c25b297bfb8fb7b,0x67bab8b0e25b21c2,0x5e28bce2ab7b68b,0xcb1e2cb25e01e21e,0x8b5e288b88b87b7b,0x322b5b2e2b7b8b7b,0x6e2b22b335b2b1c,0xb02b0020e0205e2b,0xa9a2bfaf2b9e01e2,0xdf6ba0e2b9a5ba5b,0x5e2b6b6c1ba1ba23,0xabbabbabb3e2bfaf,0x8b6cbbb23dfbbabb,0xe2ab7b68b8b7bab,0x8b42e0401e24248b,0xe2cb7b0b80b7b8b,0x1e00e28b4e2ab2ab,0xb7b8b8b2e28b888b,0x28bbe20228b8b7b8,0x23df23e01e21e01e,0xe287b7bd23df1e2c,0xe7bcb0e7bdb7b7b1,0x97b7b87b8b743df0,0x7b93c3c98b87b7b9,0x7b27b7b27b778b7b,0xb23b223b8b7b8b00,0x1e7b8b7b8b7b27b7,0x34b00e7b8bbb7b8b,0x330fb0033008c07b,0xb002b332b7b118b0,0xe08b8b0e07b8b7b8,0xb7b1e08b3e08b7b1,0xf00ec2df008b1e08,0xa7b7b133df0f23d,0xe08b07b8b7b8b1e,0x7ba7b8b03032e08b,0x8b2e07b8b7b8b1e0,0xa0e08bae08b01fe0,0x8ba8bafc2df2e01e,0xa8ba8b1e0033df0,0xe48b3390df28b1e,0x3b2b43303448b332,0x41b1b42281182b3b,0xe282823b23b200e2,0xb22733df8b2e28b0,0x8b223b2202c23df8,0x23df0e03b028b0e2,0x8233df2200033dff,0x27b121281eb1cb9b,0x23df833df888b28b,0x2233df133df828bd,0xb8b8b003030e028b,0x230e2743df7b1817,0x7b58b57b8b8b2e23,0x1e21e06e28bce28b,0x7bbb1e2333df27e0,0x7b8b5e288b88b87b,0xb98b330e08b37b8b,0x330997b118117bf,0xb005b335b9dbdb9,0xe08008b002020b55,0x8b88b87b7bbb0221,0x433df080e08008,0xfb00330e08b38b8,0xb8c07b0e30020233,0x58b002b332bbb118,0xb2e02028b8b028b5,0xbb88bb07b1e08b8,0x8b001d2df0bb0e20,0xbb0bb0a8f7b1e01e,0x1e8b1e0abba]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 32 [0x36416a72534716a7,0x16a720538416a820,0x5341ad3d6390534,0x109eb70537109eb7,0x705384109eb80364,0x34194d7c905341eb,0x6d620534173e7205,0x20534104d720534c,0x1cb82053410937d8,0x36471cb820534e9,0xcb9a92053471cb92,0x3641cb7692053471,0x1cb82053841cb820,0x205341cb8a920534,0x9820534ea1ccd869,0x4e9109820537e910,0x720537b910982053,0x64710982064b9109,0x9720538471099203,0x538710982036710,0x2c9053710982]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2066 [0x20301c322e08b00,0xe08baa8b8b03030e,0x3fe0208b0201e8b1,0xd2df2e01ea0a8f0,0xe0533dfae08ba8ba,0x2f8b321e0a8ba8b1,0x48b33333df248b4e,0x4dfbb5b3b48b3030,0x98b5b3b602df8bf6,0xab8b0e29bbdb8db8,0x202ab8b1b8b1b8b,0x823b512df2e2f3b2,0x8b36f22e2f8b2282,0x3b933df03b8b28b2,0xdf80433df80d52df,0xfecf0533dfbb0a70,0xbb3b0e208b08b0fc,0xdfbb8b3b0c3bbb3b,0xc88ba70df8bb8633,0xbebbb18b0c0c8b80,0x2998bcb11eb11bbe,0xb7b9292dbdb8dbdb,0x85b3c3c5b997b0ed,0xb28bbb8b20b770b8,0x2df0bbbb8bb88b2b,0x3b7b7bba1dfbb003,0xbb8b0c0c8b883b22,0x7b7b8bbbb633dfbb,0x401e242448b0e28,0xe277b0e87b78b42e,0x68b67b48b2e24240,0xe21e05e28bce247b,0x3df1e2733df27e01,0x5e288b88b87b7b83,0x70f28b7b8b7b8b8b,0xf2e270f888b1e02,0xe0de270f8b70f8b7,0x1e2a33df21e01e21,0x1e288e1df8b33df,0xa8b6ca0e06c0e06c,0xb7b8b6c2e06caa8b,0xe040e046c42e04b7,0xe06c43e0143df4b8,0x2e01ea0e06c7e040,0x1e0d33df1e02d2df,0x2441e0a7b7be33df,0xe21e4207fe4970df,0xb20b0e26b0e23b0,0x3df0e2243df0e282,0x426e423e421e4c2,0x41e0d33df5e03b1e,0xb8eb043df81e3b0e,0x8cb4cb48cb78cb8e,0xb8282ebeb0e8cbcb,0xb0b88bcb82828bc,0xd23df84b86b886b8,0xb42824cb42eb88eb,0x7b7b8e33df0a0a8c,0x43df88ebeb3b443b,0x28b22eb7b7beb880,0x8b2e28b888b1e00e,0x7bab0e8b7b8b7b8b,0x2403fe28b8bab7b6,0x3df4b001e21e040e,0xe040e048b43e014,0x87b7b4b1e2243df2,0x20b88b7b0b7bcb8b,0x66360e2ab0e2ab4e,0x636fb6338b6fb6fb,0xbdb8bdb7b98bfb63,0x5b1b1c51c55b1b97,0xb627bab7bab7b27b,0xe651e6ab3e6abab8,0x51b58b58b4e646fa,0xdf1b1e657b58b1b5,0xf7b7b4c1b8b55343,0x51b51b1e68b69d0d,0x490df0e21e68b2e6,0x3030e01e2fb2fb,0x1c25b299db9db0e9,0x767abcb0e25b21c2,0x5e2490dfce2ab7b6,0xe91e2927e01e21e9,0x104fe27b77cb7e27,0x5e11e2125e11e21e,0xfa9f443dfe0f5e2,0xb0eb020fb0fb020e,0x5b09adbebdbeb97,0x203030205b01c01c,0xbeb67b6643dfabeb,0x43dfde03e0dfbe0a,0xbb0f1e0a01df6e05,0x6f7beb5e02eeb7be,0x97b98b7b7b229eb8,0x37b7b2fbfb2db27b,0xb332b87bebeb7b0e,0xb980e7b466421122,0x93c3c0e97b7b8b87,0x87bcb8b7b0e73e7b,0x7b7b880e7b8b1e7b,0xfb9adb1211a2928a,0xe3ca0e9a0e1a9aa,0xcbcba0e7aabba99a,0xb1ea8bba2a28ca82,0xa0ca8a3b3ba0e2a3,0xa0e0aa843dfaca8b,0x4df3b02b223df004,0xfbb0a1102b2b0080,0xcf3df5f3df00533d,0xe0202a0fa05c5c00,0xdf3ba3b0a0bb03b0,0xea843dfaa1e3bc43,0xb06caa43dfa00a80,0xf54b6abb0e0a1e03,0x54f0c8b5c58ba23d,0xf54b48baa3d2df0c,0xc7b0c8b4b58bb23d,0x25b202e28b4d2df0,0x25b5b1e23a4df3b2,0x480df2292db2db0e,0xb1e2294df1b22ab2,0xe2a0f6e23b3e2aba,0x5e3b0e2ce03b1e04,0xbba8a88a8a943df8,0x82921e86cbbb43df,0xdb80e98dbdb2dbdb,0xb5b80e3c85b9980e,0x20b0b80e780bbb85,0xa0a8bb82828c0d8,0xc8baa3b223b7b7b,0x7ba88943df888b0c,0xc7c70c4b0c54fa7b,0x1b1b54f0e50c1b77,0xb5c8b6c0e60c0e8b,0x8b20c0c54f0c48b8,0xca43df07b00ea8b2,0x3b23ba0ca0d0cbb0,0xe7baa7b07b00cbb2,0xeab7b6b70b0b70c0,0x67bab7b7b6b6b7b0,0x7b8b7b7babab7b0e,0x3df07b0a7b27b27b,0xba7b7b0d0c4b0cb4,0xb0c1e7b8b7b23b23,0x99119cbaafbaa8a7,0x7aa6d11a99a0e3ca,0x71fa87ccba7b24df,0xa7b7b86d7b7ba2a2,0xb03b3ba0e2a3ba00,0xbaacaacba4ca07b7,0xa0a08caa011aa7b7,0x1ea1c3df0eacb0e,0xdf0eacba0a08ca8b,0xaa112c2a0df2c2a0,0xe1813df2ba0e3a2b,0xa110ea11a8ba0ca0,0xfb29211aad43dfac,0x92e1afb9fb2a2fba,0xaabba3c3dfa93c3c,0xa2fbafb2cbcba0e7,0xa1a8cb8cba0e1fb2,0x64112b2ba0e3a2b1,0x11e43dfac11a1146,0xe100cba002e1033,0x12e0bc3dfac3df00,0xdf02b0df00a002e,0x1a3e3117b0e1a02b,0x3a3a1e1a1a0e17b1,0xe30c133f43df313,0xb2b30311db1db0e1,0xd3df0e05b2e2b5,0x3df7000b0433df0e,0x3e33e10b0b1e03d,0xdf2e0e60df003e2b,0x43df14e3130e0e60,0xf43df332b1e35e1e,0x38b0c0c8b5e2b5e3,0xb304a42024a42023,0x3dfee3df001e11e2,0x3df00533dfbb00ff,0xa425c5c00df3df6f,0xa0f2b2b02e342024,0x73df2ba2b3a0a0f0,0x32e1e43df1a1e2b5,0xf1332b32b41b1b43,0xe3a0e380f133f43d,0xcb81153df0e3a3a0,0xb504df8b08b0eb9b,0x108b18cb7c304dfb,0xdf13a3a8bdcb1313,0x1f04a0f4a00e3153,0xe6f0914df3b2b4ae,0x53df453df0a1102b,0xff23dfe1f0d14dfb,0xa53df653df0033d,0xf0a0f42c0d33df6c,0xdf0a0f3b2b4ada2d,0xa0f6c081102b612,0xc82f0a0f6c06c25f,0x3df363df353df2b6,0xf2b152dfaa73df97,0xa80f11d43dfa7b2d,0xb0e36ca753dfa0e3,0xf2b372df2b553df2,0x253df80f6c2b853d,0xc180f16c80f180f1,0xfcb116cc2f953df6,0x4df9b8b0eb9bcb03,0xf9bd53df8b09b012,0xc53df133df9bf14d,0xbea2df03febe33df,0xe02df08c03f8b0e,0x3a81f03f04f03f8b,0xf4e0df0c2df80f31,0x2b332b7b7b115d2d,0xdf80f8b0c0c8b11,0x7b180f80f253df4e,0xb08b008b8b1e017b,0x7b08b7b7e08b09,0x8b04b8b00524df8b,0x8c7b031e08b7b1e0,0x2e06d2df008b0303,0xa7b7bd53df0453df,0xb32b1e017b1e53df,0x7b8b7b8b7b8b0032,31627]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 32 [0x7109839205371098,0x9205371098a92053,0x7109739053710976,0x20534ea10982c953,0x1b10972053ea1097,0x982086410972053,0x36410982c903641,0x9839203641098279,0x36410983a2036410,0x9939036410976920,0x8410982c90538410,0x20538b4109839053,0x10982053a1d41098,0x32b410982053f1d4,0x8390532b41098205,0x3410982053ca4109,0x903b5341098203b5,0x3409720fa3610973,0xd70a05340960a205,0x3410bd7692053405,0x11a82036411a7205,2118532]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2434 [0x8b3e08b04048b400,0x50e08b408b48b06c,0x3038c5031e029f,0x8ba8ba0ca007d2df,0xfa0ca8b0653df4ba,0x2b32b1e018b1f53d,0xb8b7b6c7b0c7b8b3,0xc8b64b60c655007,0xc68b08b00c0c8b4b,0xf50c14f0c6fa2df0,0x508c58b00c5280d,0xdf0ce90dfe90df8b,0x3df0e8ba8ba558d2,0xc1163df0c6c0c75,0xb37b30c6c32b32b1,0x3e7b47b40c455aa7,0x7b7b47b0c47b07b0,0xf0c7b0508c57b055,0x53df8b7b8b559d2d,0x17b1263df0c4b0c9,0xc1e7b8b7b32b32b,0xe040e0429f42e07b,0x9f4006c3e0524df8,0x9f2e029f7e040e02,0xad2df2e01ea0e02,0x53df0213dfa8ba0e,0xdfa7b7bc53df1e0a,0xb563df5e0a8ba063,0x8b5e08b2e07b8b7,0x143df8b4e08b5e,0xa0e08b2e08bae08b,0x8ba0e0bd2df2e01e,0x7b8b1e0b53df08ba,0x7b8b5e0a8ba8ba7b,0x92fb9fb2a2117b8b,0x93c3c92e1afbafb2,0xa7c24df7aa6da4ba,0x1fb2a2fbafb27ccb,0x3117b871f871fa2e,0x1132b2ba0e3a2b13,0x7b1a1a1a1e146643,0xbfb9fba7b3e1a1a1,0xac7b9a1197bfba97,0x7b4b7b7bac3c7b3c,0xb7b663df4c7b7b4b,0xb71ffbcb7bf33dfc,0x7b8117bfba9a2df7,0x1f7b71f7b7b87bac,0xb21f7b71fcb7b7b4,0xacab01dfacaa11ac,0xa4ca3117b3a5c2df,0x1cb180fac180f8cb,0xac7b7b81cb1cb17b,0x567b4c7bcbac8ac8,0xa7bfb0e6fb6fb0e6,0xb0c7b7b1b551ba7b,0x66fb660c4e67b4b7,0xa5a4e6a7f9e6fb65,0xe6357b53a1b551b5,0x4c1b0c55963df1b1,0xe651b51b1e6a7b7b,0x4df85b8cbcb80e15,0x4df0d985b888f895,0xf943df89cb6af8a5,0x3df06f8264dfa63d,0x63df4c0b8633df23,0x43dfcb78664df7c,0xf88cb80e1cb10b0b,0x861fcb88712df861,0x3f861fcb8cbf02df,0x8cb13f861fcb8cba,0xfcb1e52df8773df1,0x1232df132df1e43d,0xca1df1253df153df,0x3cb814c1cbff2df1,0x8d63dfb63df83cb8,0xcb8cb8572df472df,0xe2cb4c4c2ecb0e1,0xb3e2829b23b23b20,0x4df8b22480df8b28,0xb2202243df8b2258,0x32348b430e28b223,0xf453df0e03b028b4,0x23034348b400b53d,0x88a63df3b2b3b2b2,0xb42218181f63df8b,0x3b5b2b3b2b2b41b1,0x95b5b2b2b4a4df2b,0x3b2bb3b9b3b95b5b,0x3b23b2d84df9b3b2,0x4df1b3b6bc33dfbb,0x3b0e2b6b6b3b3bb8,0x2464f423b64f2b2b,0x3df2b2b3b64f423b,0xf2b2b553df1e2bb7,0x32b32b3863df763d,0xdf2b672df0e2b82b,0xb63df82b673df672,0x313c01df388d63df,0xe4241b1b42b2b181,0x28b272eb23b23b20,0x244ab2e42420e48b,0x244b80df0e424244,0xdf003b043230e434,0xb0e4343440040653,0x484c3b2b3b2b43b3,0x1b1073df1b841b1b,0xb373df41b1b411b1,0xb2b0e42b246bf1b1,0xb95b7af2b3b2b5b5,0x3bab0c3b0c3b95b5,0xb3b26b2abab441b4,0xb446b6b3b23b21b1,0xb4e43b48cf2b1e42,0x2b2bf52df1e2b423,0xf4432b32b2b853df,0x8cb0e42b442b673d,0x1b1bcb1b443431b4,0xb1b1b6b0e452b4cb,0x9b9bb43df70b0b76,0x2abab441b41bab0c,0xf1b8b21b20e1b21b,0x435f41b44544343d,0xdf0c0c1b1b421b4e,0x1b3963df1ba0c953,0x4c1b2b1b2b4431b3,0x1273df1bcb1b417f,0x21b1e41b4411b11b,0x23b0e23b0e20e40e,0x2584df0e270e280e,0x2044ab0e4733df0e,0x4242424223b42442,0x2b80df42422b80df,0xa53df5e03b1e042,0xac63df85e3b2e43e,0xf8a1b1b173df88a8,0x9b2af1df1b1b473d,0xb4ba94dfbb9b88b2,0xfa1cbd53df1cb828,0x28b4c82721e8a63d,0x878d8d77880e7828,0xbcb8833df8a94df,0xc84c428244c421e8,0x7b7b8c53df0a0a84,0x884c664caa3b443b,0xa11a7b7ba88c63df,0x199a2a2ebaeb2921,0xaabba9ba93c3c91e,0x2fb2a0e1cbcba0e7,0x1a1131318cb8cbfb,0x66413312b332b17b,0x1e87b0e1e63df814,0xe98db9b28b9b8292,0x3c3c0e989b8b9b80,0x8b80e7888b9b9b89,0xb282fb8bfb21e8cb,0xdf3eb3a88b88b88f,0x212b332b7b7b8e53,0xb88f63df88466412,0xc8b2920e658b87b7,0xb0b0e98b2cb28b0,0xb0c4b0c4b93c3c99,0xb265660b0b0c1e60,0x665e0df664b6fb2f,0x4b3422dfcba30c3a,0x6441142b332b660c,0x5cb0e64bcb0ccb46,0x4dbeb248b42920e6,0xc0e98eb8beb89ab9,0xb682e68b88b893c3,0xfb282fb6fb26566c,0xb383a665c0df6686,0x332b668f53df30ee,0x264b62df7b7bcb2b,0x61b8073df1b84a0e,0x8b42720e658b6a0e,0x77888b8874742824,0xcb688b88b81b551b,0x6686428246426566,0xdf4ca484a665c0df,0x443b668063df46e0,0x86ac62df7b7b4c3b,0xf6a0e61b8173df1b,0xb9b8b2920e65bf1d,0x990b0b0e98b29b28,0x60b0c9b9b0d93c3c,0x6fb265660b0b0c1e,0xa3a660d6fb2cb2fb,0x2b332b660c263df3,0x73df1bcb46641441,0x70e65667b7b1b0c2,0x42bb21b551b76d8b,0x8bbbab8b424b248b,0x6c68b2e60e8b4b0e,0xb2f1f2fb6fb26566,0x3a666c0df66f1f6f,0x1cb8b373df8b6c3a,0x1f1df2b38b32b1cb,0xe647b0e2646632b,0x51b7f1f8b70e657b,0xf1f248b42f1f21b5,0xbf1f0e8bf1f48b42,0xf2464265666c61e8,0x66c0df66f1f642f1,0x73df8b563df4a4a6,0xb48b43ba4ca4c8b4,0x1e67b6643b2f1df3,0x15b0e2b5b2b0e37b,0xe0933df2e03033e,0xe13e2b1e05b4df1b,0xf2e0580df0044e31,0xb2b32b1e30e0580d,0xdf13e34e2bb73df2,0xb5e3873df35e1773,0x1e41e20e48b1b1b8,0xe03e2442420e41e2,0xe41e0d73df01e41,0x83df436636644646,0x6460e484c84c1e41,0x1e464601fe41e644,0x42e20e4244fb44fb,0x73df024421e08e24,0x244383df20662e0f,0x3df89e1df8583df2,0x60e4242424286678,0x1b8b7b8b7b1e637f,0x6260c2e61e7b1b55,0x51b551b1e58b620e,0xdf1b30e63652e61e,0xad7b7b4c1b0e5883,0x12e6983df2e670f6,0xe6362b2e651b51b,0xb632e68b3e670f63,0xfb63636fb636fb6f,0x1b98bdb8bdb8b98b,0xab8b5b1b1c51c55b,0x3e6ab6ab8b28b28b,0xd01df02fe6abab8b,0xb1b551b58b58b1e6,0xdf1b1e68b58b54b8,0xb4c4b4c1b8b55a83,0x38b6e651b51b1e64,0xe25b0e22b25b28e,0xdf24240e212db2db,0x2394df1b22ab2480,0xe22b0e25e3abab1e,0x2f0e210e210e22b0,0xe2e2f0e2e2f0e2e,0xe2b00fe32b1e3e2f,0xc0c8b5e1b83df15,0x9b2ebeb82923e18b,0x3c3c5b1dbdb19982,0x80e780bbb9beb85b,0x28b0d82821e10b0b,0x78f2e81e18b0d828,0xb313178f878f8bb8,0x8b558b112b332b17,0x17b1e1b83df81]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := decS stop_W 32 [0x53841a7203641a6,0x341a7bb205341a72,0xd7bb05341a669205,0x534183e7205341e6,0x42d720534193e720,0x20534711c9203641,0xc86920534711c9a9,0x41b11c8205340c11,0x820da53411c82053,0x41a3e72ab053411c,0xd7205341b3e72053,0x3841d1d8205341bc,0x5d820364115d7205,0x34e914a820538412,0x4a82064b914a7205,0x534714a92036471,0xa820534ea14a8a92,0x86414a7205341b14,0x4a8279036414a820,0x36414a861d203641,0x692036414a83a20]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 1996 [0x2f212122b22b21e3,0x3dfd83df2333df2e,0x2b1e3a33df70f2f8,0x1c83df15e2b00fe3,0x70ff7fe83df70f5e,0x18b0d288b0d281e1,0x93df8bb878f2e81e,0x1b33dfe0f8393df0,0xb817bfee130e130e,0xb0d0e12b830d30d2,0x18be0f50d5193df8,0xe17bf6e1c83dfbd1,0xfbbbd8bd8bb8bb83,0x7e262e2e0fbb293d,0xe21e052270f57e26,0x2d83df230e03ce01,0xb58be1df8093df1e,0xe515593df582e58,0xb2e58b530e23ce21,0xe2f0f2e5893df58,0x7b1e58b7b8b7b1e5,0x8b520e5250c2e51e,0xe83df530e5301fe5,0xf5ad7b7b293df1e5,0x10e515793df2e570,0x70f5352b5352b6e5,0x67e262e21e58b3e5,0x25e01e21e070f2e2,0xdf8393df1e2f83df,0xf5e2855693df8ce1,0x7b37b202df55993d,0xb38fb7b37bfb7bfb,0xdb7bdb897bfb8b37,0x81c7b1c8b5b7b98b,0x27bdb7bdb7b27b5b,0x7bab8b67b68bab7b,0x87b87b87b87b87b8,0xb7b7b89f7b8b7b7b,0xb87b7b8b5e88b7b8,0x88b88a70df888b88,0x7b888b88b87b7bcb,0x8b7b8b8b88b88b7b,0x21e920fb0fb0207b,0x1c3c95b929db9db9,0xdb88a5b5b991c91c,0xab86767aba8b8dba,0xe94e071f005e91e0,0xacb77cb04fe95e09,0xa8a288fbafbfb882,0x9db9db9298adbadb,0x991c91c1c3c95b92,0x676687aba0e95b5b,0xf885e9a88aabab88,0xa8a5e98771e8690d,0x8b778b06fe9877a8,0xe23b25b2023233e2,0x22db2dbdb22425b0,0x2ab25b242425b244,0x23b2202e2ab0e21b,0xe272f2272f2e285e,0xdf85e3b0e200fe00,0xb1bcb81b1b2e8b93,0x5423df7f44df7cb1,0x8d54f6823df0505c,0x50eb7eb70b62c1b,0x2678b6b47b4923df,0x7ebaeb252eb5eb27,0xb74b71b551b66a55,0xb66766fb2fb21e64,0xb5b445b9dbdb9664,0x60c4b0b660b0b110,0x252eb5eb27260e76,0xb551b66a557ebaeb,0xfb21e6723df74b71,0xdb9662c6671e6fb2,0xb10b0b15b445b9db,0x760e7667b7b0b660,0xb2721b551b668b55,0xb7eb8beb272eb8be,0x2fb6fb2673e6bb74,0x8b10b10bbb6fb28b,0x45b45bdb9db9778b,0xb55767660b660b66,0x27b77b71b551b668,0xb7beb272eb7beb27,0x2fb6fb27b6673e6e,0x710b10b7b8bfb27b,0x1e645b45bdb9db97,0x6fb6fb6db60b660b,0x6fb6ab03030ab0db,0xc01c05b0fb6db6db,0xebeb70eeb7eb5b01,0x2fe6ab63636ab6,0x1eeb1e0eb002e69e,0xb6fb6db6e61e01e6,0xbeb3eb3eb7ebdb6f,0xbebfb6db6db6fb6e,0xbeb5beb1ceb1ceb5,0xe6ab6abeb2eb2eba,0x771b1eeb02fe6ab2,0xeeb1e60c4b0c4b1b,0xdb05e671b71b1e67,0x3030e0db0fb0fb0,0xbebdbebdbebfbeb0,0x205b01c01c05b0f,0xb6eb6ebabeb20303,0xeb06fe0ebbe0abe,0xb9b1eeb5e05eeb1e,0x9831211829291199,0xc3c5b9980edb89fb,0x880b770beb1185b3,0x9b9b829b2a5f9b82,0xb7b8c93df0808cb8,0xf881ecb883b223b7,0x28e387b7b0e8d93d,0x2db2425b0e22b25b,0xf0e2684df0e242db,0x3ab0e21b2ab2523d,0xe2580df6e22b223e,0x93df8e30e2580df2,0xe10a3df15e2b8e3f,0x82923e18b1b1b8b5,0xbdb1fb9829b28b9b,0xb9b9b85b3c3c5b1d,0x28b9b82110b770be,0xf31318cb9b9b829b,0x112b332b17b11a3d,0x1e12a3df818b558b,0x212fb1fb2928817b,0x3c99119a11afb9fb,0xcbfb2cb778cb893c,0xb8cb88cb8fb282fb,0x883b3b80e4cb3b8c,0x1e0883a3df884664,0xe03030e09010109,0xb0cb005b0e03b05b,0x2e03b7e00b0e0700,0x4040e086e0e60df,0xe03b1e05e83a3df8,0x200cb4c4ccb5e3b6,0xe3004a433233420,0x102b03b2b223df00,0x425c07f3df0bb081,0xbb003b00420242c,0xb8a3df3b2c3b04b0,0xeb8eb3a3df82c1e3,0x1e03b041b1b40088,0x560c6cbb8bb0e04b,0x54f68b3505c54b56,0x2888b0bb464b1b0c,0x18aebaeb3121182a,0x93c3c991194ba80e,0x7bfb2fb2cb778cb8,0xb80087b7b884b87b,0xeb7b03b3b80e44b3,0x4b887b7b1e846640,0xca4a43524542a26,0x551b7aa74ba4b0e5,0x4b1e6fb2fb23e61b,0xb443b0cebebcb0e6,0xc667b7b466404403,0x3df800fa1f8660c2,0x85b8323df8181894,0x4b985b88bf8b54df,0xc0b80ecb9cbdb8db,0xf861f3e80bcb7874,0xb012df861fcb88ac,0xb8cbcba1f861f0ec,0xf83a3dfcb1e8cb8c,0x84b8bb8632df532d,0xb84cb84cb884c8cb,0xb8b72dfbb84a3df4,0xb4c4c2ecb0e8cb8c,0xb3b5b3b2b2b0e3bc,0xb3b1b3b95b5b95b3,0xb0e3b6b3b1b6b1b1,0xb423b249b423b3b9,0x4b0e3b83b03b02e3,0x4a3df4b83b4b4b3b,0xb3b88eb4eb44b488,0xa2f4241b1b4cbcb3,0x472eb23b23b20202,0x424424ab0e42422e,0x2e3b0e41e040e04e,0xeb6a3df1b81b484c,0x3b22e41b481beb1b,0xf3b3b5b3b2b2b3b4,0xb5b95b5b3b3b5a4d,0x3b26b2ab44ab4495,0xe46b6b3b23b21b1b,0xb2e43b44a12df3b0,0xb443b4b4403b02e3,0xb1b2e41b48cb0e43,0x3df49b3b4cb1b1bc,0xb76b1b1b6b4b55b4,0xb1e4ab44ab4470b0,0xc680df4c2e49b441,0xc1b3b1b3b4401b02,0xb7a3df1bcb1b44b4,0xb1e41b4481beb1be,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := decS stop_W 32 [0x414a820538b414a8,0x31bd414a8205363d,0xa82053ca414a8205,0x3412bd720da53414,0x720534ea187d8205,0x641c0d7205371c0d,0xd82053841c0d8203,0x7162d720538b41c0,0xd820364162d72053,0x64144d8205384162,0x720364144d727903,0x641fcd7203641ecd,0xdd72036410dd7203,0x2053465d62036411,0x47e9172036410d17,0x21d205347e919206,0xe919a9205347e919,0x537e91869205347,0x3bd182064e91624b,0x20647b917205341b,0xb919a9205347b919,0x69205347]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 1822 [0x12118292a11a9b9b,0x3c0e980e180e98db,0xb2fb2cb778cb893c,0xb7b88080889b9b8f,0x4664eb0083b443b7,0xa687b7b885a3df88,0xe982a24ba8292a11,0xb6693c3c990b0b0,0x46866fb2fb20b66,0x7b8b3b443b668804,0x4f68668846642c7b,0xbeb24cb429285583,0xe98eb4beb89ab94d,0x6fb2fb23e693c3c0,0xb3b443b660808686,0xa3df1b84224eb44c,0x24b550d69b661b86,0x9494db0b20b0b429,0x93c3c0e9cb0e0b4b,0x66fb2fb20b660b66,0xb443b6602c0cb69b,0xdf1bcb4664eb4483,0x64b667b7b1bcb7a3,0x551b7bb4b78b558b,0x6fb262fb6fb2621b,0xb28b2fb6fb23e6fb,0xbb8b8b040464b66f,0x43b43bebcbeb8b8b,0xfb6fb620e6466466,0x898bab03030ab026,0xc01c05b098bdb8db,0x6ab6fb2e6fb65b01,0xe69e002fe6ab6363,0x4c84c1e0aa3df002,0x82a2995e61e01e68,0x80e18afbaeb31211,0x78cb1182e9119cba,0xbeb282cbcbeb2cb7,0xe23c4e98cb1e97b7,0xeb77eb0eb7b00e90,0x3032e0997b7b1e9,0x4bae04b4e03038e,0x2df2e02c882c4b5e,0xba3df01e4b0e0cd,0x84b84b87b7b4b1e,0x3233e27b4b7b4b5e,0xe25b0e23b25b202,0x24232324292db2db,0x2202e2ab0e21b2ab,0xe002f5e202f6e23b,0x5e3b0e25e0ba3df8,0xb9b1e4b5e8ca3df8,0x9821211829281189,0xc3c5b9980edb89fb,0x880b770beb1185b3,0x89b9b829b24b9b82,0x23b7b7b84b08084b,0xf888b0c0c8b883b2,0x10ea87b7b0e8ca3d,0xfb98db12118292a1,0x1893c3c0e980e189,0x24ba82aacb778cb1,0x8808084b89b9b82a,0x83b223b7b7b84b,0xda3df888b0c0c8b8,0x1e04b000e37b7b88,0x4b6e04b001e3011,0xb2e04b001e30111e,0x2df2e32c112c0e04,0xdf38b0c0c8b0e3dd,0xc18b17b14b1e3ea3,0xb7b0c7b8b8b5e310,0x25b0e22b25b28e38,0x90df24212db2db0e,0xab0e21b2ab240e23,0x2380df6e22b223e3,0x3df8e30e2380df2e,0x1fa3df15e2b8e3ea,0x2923e18b0c0c8b5e,0xdb1fb9829b28b9b8,0x9b9b85b3c3c5b1db,0x8b9b82110b770beb,0x313184b9b9b829b2,0x8b112b332b17b14b,0x7b1e1fa3df818b55,0xb3b5b3b2b2b0e3b1,0xb5b5b3b95b5b95b3,0x3b6b3b1b6b41b3b1,0x3b264f9b3b3b9b3b,0xe3b83b03b03e3b2,0x3df4b83b4b4b3b4b,0xb3b0e82824b2881b,0x23233e2cb1b1bcb3,0xb2425b0e23b25b20,0x425b25b24242db2d,0x3b3e2ab0e21b2ab2,0xe200fe04e264f6e2,0xf80e3b2b3df3e3b0,0x1bcb81b1b2e80b3d,0x2023230e2424cb1b,0x2db0e25b0e23b25b,0x4ab4ab2e4ab492db,0xe424ab1e4870df42,0xb4e4be09e422e426,0x48eb7eb4c71e41e3,0xb2ab43434ab4426e,0xb2db0e25b0e23b25,0xab41b0e21b0e292d,0x2e426e424ab43434,0xb4e48e03b1e07e42,0x48eb7eb4c71e41e3,0x25b233ab3ab3e35e,0x2db2db0e25b0e22b,0x24ab41b0e21b0e21,0xe43e3ab1e4970df4,0xe32b1e36e426e421,0x1e14c11e41e2b00f,0x5b2023230e2426e4,0xdb2db0e25b0e23b2,0x4ab0e4ab4ab0e492,0x26e422e421e4ab2e,0x1e41e3b4e4be04e4,0x2fe25e48eb7eb4c7,0xdf21e61e01e21e00,0x5e21e687871e23b3,0x2b4a23b42c23b1e6,0xb0a0df3b83ba3b5e,0xf3b0a0df3b0a0df3,0x2b32b2b252df2b40,0xadbadbdbbca3a32e,0xb32b32b5b2b3310f,0x1ba1b7b3dfaba5b2,0x2b4b3dfae2bab40f,0x5b3dfbc5e2b10f7e,0xf40fabcabcbcabca,0xc2ca40f351df8b3d,0xdf2ccb2c843dfaa2,0xdf11d43dfacba0b2,0xcbb2c880df2cad92,0x80df2cbb2c880df2,0x832dfadb0e17c2c8,0x333b0dfbba3af4cf,0x3dfa1e18b2dfbb3a,0x9af2fea1dfa7ca9b,0xc3df2c3dfdb3dfbb,0x998b2dfbb352dfa4,0x7c7a7ab3dfcba0e1,0x1062dfaeb3df1acb,0xa11ea1dfafb3df0e,0x7cbbbb3df2ebb1a1,0x2df7c7cbbcb3dfbb,0x7c8b5aad913df5d3,0x9b3dfcb1717a93c9,0xc5aada13df59bf7c,0xab3dfcb7a78d77c7,0x23dfadb13df59b0b,0xb3df613df78d77c1,0xb1bb0e12c8b08b0c,0xb0e12b2bbb0e3bb2,0xe18b558b023df1b,0xb1703df1bb110ebb,0xa0dfbb1a11fb3dfb,0x1e9cb11e43df1e9d,0x77cbcb62fcb3a3df,0x1c91c1c0e91d99cb,0x1fc10e912e90e199,0x77cb5e9171cb1f2f,0xb575aa55a60c67cb,0x1b551b55022df57d,0xe9573e5665ad74b7,0x755a3e5a5a93c3c0,0x2c001e11e56c3df5,0x1e3f43df3cba00cb,0xdf0bb0aa0df01e2b,0xe1db19fc117c0aa0,0xe1fc14e313db1db0,0xc3df2b5b2b375f38,0x5b5b1e2b4d3df2b9,0x7c7a77c3df0ba0e3,0x3e375f2e32b1e30b,0x77cbb8c3dfbb5e2b,0xc151a5aadad7c77c,0x5157c3df0b5a7577,0xb151aad4b0b70b7,0x58c3df8b6b57]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := decS stop_W 32 [0xbb918205340cb918,0x279064b917205341,0x64b9173a2064b917,0x820da534b9186920,0x34b9182ab0534b91,0x70a0534b9172c905,0xfa6b916390534b91,0xe0d1720642dd1620,0x820364c3e1720347,0x40c71820534f4d71,0x71820530c7172053,0x3e5d4718205396d4,0x6471820864717205,0x8279036471820193,0x364718a92036471,0x71969203647183a2,0x5384719a9205384,0x1869205384719cc2,0x330d471820538b47,0x182053f1d4718205,0x205363d47]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2169 [0xdb959eb0eb060c67,0xb0e57db5db669db6,0x56652cf74b71b551,0xb335b9950edb590e,0xa575535530b330b5,0xc671e5cc3df570e5,0x6db9595aeb0eb060,0x1b0e57db5db669db,0xe5665ad74b71b55,0x35b335b9950edb59,0x5a55755355330b0b,0x2b1e91e5dc3df575,0x3bcb3bcb3b1e5b1e,0xb76bcbcb03bcbcb0,0xb1b0df5b92e5b6b3,0x93939c13df2e91e5,0x5b1e91f13df19391,0xe2b34e2b2e5b2b5b,0xbf72df3e5b1e2b30,0xd3df5b5bf72df5b5,0x70b6b6b776b3e5b5,0xe5b1e2b1e90b6b1e,0xe0b0c3b0c3b5bcb1,0x5b6b6b06b76b06b1,0xdf2e95bab95bab3e,0xb193919391e0bd13,0x2b5b162df5b2b2e5,0x30e2b30e2b1e0b1e,0xb0b6e5b5d3df5b5b,0xb70e6b0b72e0b5b5,0x50c1e70e5b6b6b76,0xc4c0c4c6b776b0c5,0xbcb70575071e0b0,0xf2e76bab5ab76b0e,0x951597971e0be13d,0xc3df6b0e756b1717,0x3df51e0b52b1df58,0xb76b76b357535dc,0xb775b6b755b6b1e,0xeb068b6774e0b71e,0xb558b7eb08b0cb8b,0xb18b1ab70b1b551,0x667bb74b718b10b7,0xf77aa30b30b57757,0x5b55db9db977ec3d,0x67550b330b5535b3,0x1b559b7eb0eb067b,0x70bfb0df77b71b55,0x718b1ab70b17b10b,0x730b30baa5775766,0x55db9db977fc3df7,0x20b330b1e535b35b,0xe09b08b03030e020,0xb987b7b3c3df0221,0x8b181fb7b917b198,0xfac3df009b0088b8,0x80303cb8b0e0bc3d,0xb8db9db9000d3df0,0xb550b0035b35b8,0x4e0705fe04020402,0x57780e780e700404,0xdf07ce071e077656,0x5e071e52e72e01d3,0xcbe0402040207557,0xe7004044e075e04,0x1e07745457780e78,0xe72e03d3df07ce07,0xb1e175575e071e52,0xb070cb0cb01e31e5,0x35b35e19135b2e36,0x1e16b776b5e35e5b,0x70cb0cb01e2b1e3,0xc31c33db0e3db3cb,0xb6e32b1e35e19131,0xaac88accb77cb5e2,0x53dfacba88cb2c8,0xf88aa8ae92df2b2b,0xec8ba0df8bb8ba0d,0xba1c39ac335bac9a,0xac8ac0e2ba2b2ba5,0xabc3b1dfa8ac8ac8,0xc2dfa5ba5b5b2da9,0x76d3df6ba0e2b991,0xdf0e2ba2ba6bec7a,0x2ba2b2b3b1dfa8d3,0xbabbabbabbabb2ba,0x32b5b2ecbb7d3dfb,0xb22b222b2232b5b2,0x1b02020202022b22,0xb42b42b32b0e2002,0x1b030db0db03032,0xb01b0e0ab0e01b0e,0x1b3e2b0e202fe2ba,0x5e1b8a8acb80e2b,0x8b0303038b8b3e,0xb8b0e08b0e0c73df,0xc882c4b04bfb0e08,0x8b006f2df02c2e02,0x8b112c033038c02e,0xb558b331e02b332b,0xc6a8b8b02c04b008,0x65ab5aa55aa05060,0xa1e51b7aa75a3536,0xb5a0e61e57f2df1b,0x35a2b332b511a554,0xa5e5a5a35530e50e,0x550aa4b0ca5a4e5,0xc4b0c550c0caa4ba,0xc635a0c550c0c4b0,0xdfac54b52ea3a651,0x656dd3df5a0e5ed2,0x3a355a2e5a5a4b4b,0xba4b55ad3df4b3e5,0x54b54ba554ba4ba4,0x11e02024b554b2e,0xdb810e819102c001,0x200e92c1e89fb98b,0x30cb77cb009980e,0xe02c003722df803,0x8558b18b812b332b,0x2c01015e0fd3df08,0xc2e02cebeb2c20e0,0xf44dfeb008f2df02,0x12c02c003030eb2c,0x58b30032b332b8b1,0x65f943dfbb02c8b5,0xcbbb2b2df1b2dfcb,0x92df11253df153df,0xbbbb9af65fbb65ff,0xf65fbbbb112df65f,0x6f7c91f65f7cbbd6,0x4dfbb5bbb1d85ff,0x2dfbbb94dfd54df6,0xcbb5b5b9b2dfbb45,0x2e1dbdb11dbbb99f,0xb7c7bb70e3df0bbb,0x262df9c614df1bb0,0x932df714df1fcbb1,0xdf0e13afb32df4cf,0x3f17c1185ff6f814,0xbbbb3bbbb3bbbb15,0xbb082dfbbbb4e3df,0xdfbb0e17cbb1e3df,0xbb3e3dfbb7cbb2e3,0x353dfbb3b5cf3b7c,0xb06c02b2c50f2b2b,0xb952df2ba1e2bbbb,0x8bb82c3dfbbbb0e2,0xbb2b2b5b2b2bbb2d,0x4df0e2becbb274df,0x31e2b562df2b2b22,0xb2b2b3c3fbb2b32b,0x2bbb2ba2bbb2b2bb,0xbb3ed2ba04df2bbb,0x2b2b3bbbb1bb1313,0x1b3b5cbb8f3dfbb3,0xb06c02b553df1b3b,0x8a4df2bbb5b2b9bb,0xbb5b99bb5b5b2b2b,0xb1b1b6b2e2b95b5b,0x9b3e2b424df2b2b6,0x3c3f9b2b32b32b2b,0xdfbb2bbb0e2b4b2b,0xbb4e3dfbbbb2b214,0x2b2b1bb1313bb3bb,0xf5cbb9f3dfbbecbb,0x3df1b3b2df1ba43d,0xc05ccb0df0a2df75,0xdf1b2bf8b1df6c06,0x2df9a4df274df904,0xab3df1b1bab2df75,0xba5c5ca5571e7c77,0xdfa14dfab0e5c1b1,0xe14df57c7c3df362,0x2b553a30ea58b1df,0xe3df592df2b8f3df,0xe3df8e3df0ebb7c0,0x35c3bbbb17c1bb17,0xb853df43b43baa5c,0x4f6c06c0c12df2b2,0xa4df2ba04df5b2b2,0x99bb3df5b5b2b2ba,0xbab2b2b95b5b2d5b,0xb8f3df6b6baab1b1,0x2b6b6bec1b1ba1b1,0x2b24f1e2b662df1e,0x2b214df52b32b32b,0xb2d1e3df5c2b5c1e,0x9f3df0ebb1313bbb,0xdf4b43df2b2becbb,0xc01a2df953df44b2,0xfc04df6b9b9b6c06,0xdf852dfca4df474d,0xb77cb3df6b6bbb2,0xb1b1bab5570b0b7c,0xfb14dffdfd713dfa,0x9b9b57c8c3df462d,0x2b9f3df2b553a3a5,0xebb7c3e3df692df,0x7c1bb19e3dfae3df,0x7bbbb0e5cbb5cbb1,0x50b7bb78d77c57c5,0xe3df7c3515bb9bf,0xb0b193c90b90b0b9,0x2e3df8b5bb9b5cbd,0x59d6b8d70b50b0b7,0x8cba3e3df7c54b9b,0x13131e1a8b0a01aa,0xca991a2e1db13db1,0x131cb77a1199a0e3,0x32b1a1a3e1360fa1,0xfbb1a558b13312b3,0x11e02024b0e15e3d,0xb189b819109b0010,0x2ceb8eb80e98bdbe,0x77eb009980e200e9,0x3722df9b03030eb,0xb812b332b0e09b1e,0x6e3df088558b18,0x8b04b4b64b64b4b8,0x14b1ab0ba1e4b8b0,0x90b0b90b0b15c4ba,0xb0b5599bb0e3c4b9,0xb53a3a0b0b4b0e6b,0x118b2b332b0e54b4,0x4b550e4bbb15514b,0xa1a8b0a01a686a4b,0xb0ba5caa3daaab0b,0x99a0e3ca910b0b10,0x1310b0ba0e6a0b11,0x8b2b332b151a1e13,0x51e1331a8ba]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := decS stop_W 32 [0xc47182053d3e4718,0x920537c471920537,0xa47192053ca4718a,0x201934717692053c,0x5347182023d34717,0x7182da53471720da,0xc905347182ab0534,0x4718254d05347182,0xd205347180a2053,0x471836d205347184,0xe20534718b1d2053,0x718a0d20534718e3,0xd205347183920534,0x71861d2053471843,0x2053471821d20534,0x347170a0534717cc,0x17390534717a0d05,0x2c95347172ab5347,0xa36717205327d717,0x871824b03671720f,33945043]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2295 [0xa2c8b0a02ca62c6a,0x1915caadba1ab91e,0xa0e3ca997c0ea99a,0x3acbcba0e6aa5599,0x2b2ba0e5abb5aa3a,0xa1551a118b2b33a3,0x63df60d60d55abba,0xd0df8b08b02a2df1,0xcbbbb191b0fbb7cb,0xbbbb9ab98bdbbb15,0xb0e3cbb0e9bbbb7c,0x53a3acb66cb5599b,0x4b12b332b0e5bbbb,0x7e3dfbbbb155118b,0x577c77c5c755bbbb,0x8e3df15bbcb6bb1b,0xdf263df60d60d0e5,0x1919b9b8b08b03a2,0xe98bdb0b10b0bbb,0xe3cbb0e9bb0e0bbb,0xa3a0b660b5599bb0,0x12b332b0e59b9b53,0x3dfbbbb155118b4b,0xb0b7554b4bbbbb9e,0xdf154b9d6b570b70,0xf2cc43dfa0e5ae3,0x3dfa50fa5b2df2c5,0xaa2ca4a2df2b2b36,0x50f2cbb2c50f2c2c,0xdfaed2c50f2cbb2c,0xfdb3dfafd1dfab1,0xf2d30fa2da4c3df3,0xe2b5b0e2b30fa30,0x4fa9a4df904dfeda,0xfa2b9c3dfaeded8,0xb18fa224df2ba2b3,0x2bab1dfa324df0e2,0xa339f3bb2ba2ba2b,0xba604dfbb30fa3bb,0xbbbbbabbabb30fab,0xbbedbbb04dfbb2b2,0x60c3b3bedbbc04df,0xe2b463df2b6a3b3b,0xb0c3b1e2b83ba3b1,0xb1df2b0c3b53b0c3,0xb2b9a5ba5ba9a2bb,0x35b30e2b1c2b32b5,0xb6b5c65656ba0e2b,0x2b2d7e2bbb1df9e2,0xb5e2ba55bbabbabb,0x8b8b68b68b5c55b,0x4b2e8b08b08c8b8b,0x58b58b1b7bbbb78b,0x65ab8ba9f2df1bbb,0xe8b0e6bb8b553536,0xb8b535c8ba38b3a0,0xb18b8bbb54af4ba8,0x8b32b32babbabb1b,0x558b8b338b0e58b5,0xa8b558baa8b8ba8b,0x555e8b558b8baa8b,0xc58b52ea8b4afa8b,0x5651c638bafd2dfa,0xa8b8b656e04df5a3,0x5358ba8b35a2e5a5,0x8ba8b55be3df8b1e,0xe58b58ba558ba8ba,0xb7b67b67b8b558b2,0x77b7b8b08b01e8b7,0x2df58b58b1b79b9b,0x668b2e5af2df1b0e,0xb3a54b7ba8b7b58b,0xbce3df8b8b37ba37,0x18b1bba4ba404df8,0x8b5532b32b58b58b,0x6e02028b338b8b55,0xb3c3df07b08b0303,0x2df0e2004c2df9b9,0xf1e8b2e0bf2df01e,0xe04b7b5e09b0ac3d,0x8b037b03038c8b1,0xba504df0ee3df08b,0x2b32b1e018b1bba4,0xe02028b552e8b003,0x99ebeb907b01012,0xeb77eb2e099bb0e2,0x4bbb0bb303007b00,0x8b0032b32b18b1bb,0xd73df0042428b55,0xe4007ebeb704b7e,0x65444b001b02e2df,0x5665ab4a444b6656,0x4b53e04b00444b66,0x8554b0fe3df30303,0x4b32b32b1e01514b,0x54b0e58b54b556c5,0xc550c60c60c008c,0x1b7dcdc754b8b050,0x61e51b1b3e2df1e5,0x5ab63ab5a4b54b0e,0x534b4e54b5535366,0x32b1514b50f3df53,0x60c553538b4b532b,0x4b8b0500c550c60c,0x96d0e3c5990b0b95,0xa0b0b4b0e650b559,0x50b0b1665661ab0b,0x4b54b56d353554b5,0x8b4b532b32b55151,0xe73df00626255151,0xf0e200788704b5e0,0x6c0e655001b04e2d,0x8c665fb65ab5a6c5,0x3034b51e04b008c5,0x151bb56c04f3df30,0x8b58b56c32b32b00,0x5a60c6a008c54b55,0xe3c599aa95a8b050,0x5acb5a0e61e599a0,0xa1e5151665db61ab,0x52b151a5a5a35355,0x2551518b3532b32b,0xb6e00c00620260c6,0x5e2df0e200788704,0xc6656656c5a001b0,0xbfb656658c5a6c56,0xdf3033e04b00ab58,0xe0151bba55bb05f3,0x5bb6c55bb32b32b1,0x420248b42008b5,0xbeb704b03032e08b,0x1b06e2df0e4007e,0x5a448b66566544a0,0x4b54bfb454458c,0xf03038c53e05004b,0x151bba558b06f3d,0xbb8b558b32b32b1e,0x420240c42004b55,0xb904b01010e00c0,0x998e2df0e40990b,0xb5a0b0b7c0e650b0,0xcb5513df665665c,0xb5bb07c3031e04b0,0xb5bb32b32b00151b,0x420240c42004b55b,0x7ebeb704b4e00c00,0x4001b09e2df0e400,0x54458c5a444b0e65,0x31e04b008b58bfb4,0x151bb54b07f3df30,0x54b0e54b32b32b00,0xc60c60c0058b558c,0x5db1df8b0500c550,0xe2df0e3c5997c7c9,0x5156656cb5a5599a,0xf55ab58bdb616651,0x5bb57c3531e5db1d,0x515bb32b32b151bb,0x5050c60c60c558b1,0x3c5990b0b959b8b0,0xb660b5599be2df0e,0x8bdb0b10b0b51510,0xb57c353559b558b5,0x5bb32b32b151bb5b,0x40204020558b151,0xc04b04fe0f73df0e,0x40441e072c1e872,0x4b0e0cf2df0ce2df,0xe04b9e044b65654,0x4df1e0af3df2e04b,0x4b5e08554b84b810,0xf6020980df4b556c,0xdfde06020206280d,0x8a8a7a0eaf5e0280,0xde2df020221e07a,0x65280dfa0e0df2df,0xf4e0eaf9e06c6c65,0x5bbabbabb1e0cf3d,0xf40206c55bb5e0a5,0x29fde0402020429,0x7a8a8a7a0fb1df5e,0xdf0ee2df040441e0,0xdf454529fa0e0ef2,0xfb1df9e0413df313,0xe0df3df2e029f0e0,0x4dfade1dfa304df1,0xf55014df5e0a5570,0xb558baa8b8bacf1d,0x3e8b558b8baa8ba8,0x58b52ea8b4ba8b55,0xb6565a0e50f2dfac,0x58ba8b35a2e5a5a8,0xef3df8b8b0e58b53,0xa558ba8ba8ba8b55,0x208b558b2e58b58b,0x4b1e08b03fe0200,0xba0e01f2df2e01ea,0x8b8e0bc3df08ba8,0xff3df2e08b003003,0xa8ba8ba8ba8b1e0,0x4b004b001e8b5e,0xb01e34b1104b004b,0x12c0e34b04b04b04,0x4b0e32f2df2e32c1,0xdf31e4b7e34b112e,0xb14b14b14b1e3414,0xe70df001e4b5e314,0x93df31e11e2bbb00,0xdf0bb0e70df01e3f,0x24df2b5b2bec0e70,0x1eb3df15b5b0e2b2,0xfbb1e3cb2df32e19,0xb1e3ec1bbb1ba14d,0x34e2b424df2b2b32,0xdf1e35e1614df13e,0xcbbb14dfbb2e3ee1,0xb01e11e2b4b04b0e,0x4b01e3ea3df34b09,0xe2b324df2b2b4b0,0x3df1e31e1fb3df1,0xbbe14df4bc03df39,0x2e2b2e31e2b0e34b,0x31e13e31e1814df1,0xb4b9b080df4b3b5f,0xf8b09b01e3080df9,0xbb11313131e11a3d,0x19b7711bbbb1bb91,0x8b112b332b60f19b,0xb1e1714dfbb19b55,26938905]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := decS stop_W 32 [0x5371724b0538718,0x37182c90537172dc,0x20534ea18a924b05,0x8f3e20534ea1836d,0x53ea176920534ea1,0xc18203648c1724b0,0x205348c182053848,0x7254d053447d1869,0x3649b182053447d1,0xd17203649b172790,0x53406d172053406,0xc172053404e170a,0x72053840c1820364,0x3414e17205344bd1,0xe17205348bd17205,0x203641b172053424,0x41b1869203641b18,0x2053ca41b1820538,0x434e1724b0531b17,0xad205353d4182053,0x69205353d4187]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2102 [0x13114b4b9b8b09b0,0x3df1bb11bb4bbb13,0x19b112b332b17bd0,0x14df4b19b558b60f,0xb09b4b19b17b1e18,0x7b001e34b1104b04,0x4b07b007b007b00,0xe32c2df110c3df4b,0x31e4bfb3e33f2df2,0x9b17b19b1e3c14df,0xb4bce314b14b17b1,0x8b07b4b7b4b7b4b7,0x7b3e08b09b08b0,0x4b8b07b307b307b,0x2df9b9b1c3df8b4b,0x4f2df4b04b04b3c,0x14df4b8b0c0c8b4e,0x7bf14df9b9b4b00d,0x8b9b7b7b9b9b4b7b,0x4b7b04b4b9b0c9b,0x8b1e08b08b07b08b,0x8b7b8b8b7b0c7b8b,0xcdc8b0500c550c7b,0xf5b03df555f2df5d,0x14df58b0e54b013d,0x32b32b151bb54b5e,0x35355080df54b54b,0xb553530e58b57b35,0xb778cb7cbcb6cb6c,0x93c93c990b0b0e9c,0xcb0e670b50b0b51e,0x1667361ab0ba0b0b,0x1cb7a4b4b1e90b0b,0x91910e94b0e91717,0xc64c99171cbcb73e,0xe7cb7784c74c4c64,0x1b1b70e58d1b7550,0xcb76677c7a54b4b5,0x19197a4b4b1e7ab7,0xb1713c93c9191977,0x7787b7b47b47b774,0xab8d6b70b0b0e7cb,0x6ab50b0b56b6b70e,0xdb0b10b0b7171ab6,0xa7b7b1e78b7113df,0x3c93c919191e7171,0x7b4b7b0e7cb0e74b,0x11e7b87b87b1e14b,0x1e14b7b4b7b1e14b,0xe1316c2df80e4b8,0x2fe11e4b1603df13,0x4b83c2e14b7b7b80,0x17b4b7b4b14b14b8,0x22022302230221e,0xf02020202020202,0x3b0e05b00e2002a,0xdbdb00db099005b,0xb0e0ab0304040309,0xc1df8e03b1e0ab01,0x24df85e3b0e22e00,0xe24df6ca8a88a8ad,0xf82828818186cb3f,0xba09b011a9b9b803,0x3c5b9dbdb9310ebe,0xb770b1eb9b15b3c,0x9b0f32df9ba09b0a,0xc8baa3b223b84b9b,0x8a88d24df888b0c0,0xc0c7b7b47b47ba4b,0xb0b77b7b8b28b20,0x6ab54456babab6b7,0xfb4a4408c0caab6,0xe24df0a0a7b7b08b,0xba0caf24df0c4b0c,0xc0e8b0c8b4b23b23,0xbeb90eb6e02020c0,0xeeb30e022092299e,0xb0ebeb1e07b0eb01,0x201eeb3e03eeb0e,0xa0eb05fe0fb020fb,0xc05b09adbebdbeb9,0xb302020305b01c01,0xabeb6a6034dfabe,0x1df3e04b6e0eb1e,0xe02eeb4bebbb1e0e,0xb3b1b3beb4b4beb5,0xbf80df3b2b763df1,0x4df2bbb5b2b9bbb3,0x5b99bb5b5b2b2b8a,0xe2b5b5b2b95b5bbb,0xdf2b2b6b1b1b6b30,0xf9b1e2b9b2e2b934,0x2bbb0e2b4b2b2bd3,0x4dfbbbb2b734dfbb,0xbabbaf01df1ebb23,0xbb534dfbb2b2b2db,0xf2b4a23b42c23bec,0x3b83ba3b5e2b863d,0xf80df3bbb3bf80df,0x2b32b2bd3f2bec3b,0xa31e2b39f2b634df,0xbdb2dadba335c3df,0x2b5b2b5b2b32b3ad,0xec1ba1b334dfaba3,0xe2b1c1df00fe2bab,0xe2b834df3e2bdd4,0xabb2dabba134dfbb,0x26ecbb434dfbbabb,0x59505fe6fb626fb6,0x1c01c05b095db5db,0xb6ab54b0e5ab55b0,0x4b6e0ab06262266a,0x1e0b34df004e61e0,0x4626e61e01e6a7a7,0xe57505fe6064626,0xe545004040e0558,0x61e04b6e0606454b,0x87871e0c34df003e,0x626fb626e61e01e6,0x5db5db59505fe6fb,0x55b1b1c51c55b1b9,0xb2e6ab6ab51515ab,0x3e61e51b551b1e5a,0x1e6a7a71b0e5cb1b,0x2541b2a5e651b51b,0xba1b72e1b51ba41b,0xdf55b6e1b4b1b4b1,0x5975b1ba52dfa674,0xb53a35aba95dbadb,0xba51bab51e1bab5a,0x3dfa53da5cc3df71,0x51e1b5003df5a5ad,0xe1b182df1b4b1b1e,0xb1b73da7ad34df71,0xeb8eb84b1b1b4b71,0xa115ab0b0e764c67,0xc5b9dbdb90b0b511,0xb770b0b110b5b3c3,0x551b1e74b4b5a570,0x7d34df0e7667a71b,0xfb626fb626774b0e,0xe9db9db0e905fe6,0x350b55b91c91c95b,0x7e9ab2e6ab60b535,0x67e93e61e5ed3df5,0xb626fb626e61e91e,0xebdbeb955e60de6f,0x5b01c01c05b095db,0x266ab655cb0e5cb5,0xb004e69e0ab06262,0x1e01e6eb7eb71e0c,0xde6fb626fb626e6,0x5b095db5db5955e6,0x5ab58c55b01c01c0,0xb06262266ab655ab,0xe0144df004e69e0a,0x626e61e01e6a7a71,0xb59505fe6fb626fb,0x1c51c55b1b95db5d,0xb615ab5ab5155b1b,0x51b551b1e5ab2e6a,0xa71b0e5cb1b3e61e,0x2a5e651b51b1e6a7,0x1b963dfa41b2541b,0x1ba1b72e1b5a2df5,0x4df55b6e1b2c1b2c,0x3df75b1bb52dfa87,0x95dbdb7cadb5996c,0xe1bab535abaab53a,0x2dfa644df51bab51,0xa57ca5dc3df71b76,0x1e1b550bfa744df5,0x82df1b544df1b1e5,0x7ca7a344df71e1b4,0x1b5c1b1b5c71b1b7,0x6b1b1b6b5e1b41b4,0xbab5c50b0b50b775,0x1b31b5ab1b1bab5a,0xb51b55e1b9b0e51b,0x44df1b71b77c71e1,0xe1b5c7c1b71b1b4,0x4c4ceb8eb80e1b5c,0xa0b0b5110e764c67,0xc5b9dbdb93150b0b,0xb770b10b0b15b3c3,0xb9b5042df7a57570,0x7667a71b551b1e79,0xe6774b0e7344df0e,0x95db0b50b0b59959,0x93c3c0e950e0b593,0x2e50b660b50b0bbb,0x51b1e69b55022df7,0xdf1b71e6a74b71b5,0x7b1e56674b1b5444,0xc51e7b1e58b7b9b,0x4df5e531e5300fe5,0xfe59b7b7b9b1e574,0xfb62656566e54b03,0x9db0e907fe6fb626,0x5b91c91c95b0e9db,0x2e6ab6350b50b535,0xe93e654b1e59e9ab,0x60c60c5e61e91e67,0xe73536e58b0500c5,0xc5a551b1b71e51b1,0x50e757ab58b56657,0x3535bb32b32b1919,0x58b05047b47b558b,0xb0b73530e50b50b,0xb556b6b70eab56b7,0x50e7578b58bab66a,0xb0e5bb32b32b1919,3672]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := decS stop_W 32 [0x9bd418205344e417,0x72063dd4162053ec,0x36ec417205354e41,0xc41820538ec41820,0x53ec418abd2053e,0x4172053bbd417692,0x32cd64172053e5d,0xd641720307d64172,0x172034c641720335,0xf5d8641720fa864,0x8641724b0864172,0x41752d2086417279,0x7cc20864173a2086,0x2798641669208641,0x30d6416208b6416,0xdd6416204dd64162,0xa641720ca6416205,0x7202ad364176920c,0xa3d3641720fc3641,32]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2136 [0x51e7fb525fb522e5,0xb562e58b0c8b0c1e,0xdb5db59ee5db565d,0x355b51c51c55b595,0x56565ab535ab5ab5,0x2de5751e71e575ab,0x13188cb8cb88b28b,0x12b332b17bdb5e13,0x9917b1e18b558b0e,0xbb1cb77cb1193c3c,0xb212121e311a44df,0x3cb272cb2cb22b22,0x1c8e32b2e3db33db,0x7cb5e2b5e19131c3,0xfe2fb0e2fb4e2cb7,0x21e1fb0e1fb0e100,0x25b211fb1fb8e11e,0xbabcb0e25b21c21c,0xe11e212ab7b6cb67,0x21e37bcb7bcb5e25,0x22b22b24bb2246c2,0xc26c2bb226c22121,0xe2b5b2bee32b9e36,0x11db191a44df15b2,0x4dfabbb0e311dbdb,0xb0e3ab6c1bbb1bc4,0xdfbb5e1b44df15e2,0x8b2eb8eb86cbbd44,0xb32e13132e1888b2,0xedb11313dbdb1dbd,0xb115b3c3c5b917b0,0x112b332b17b0b770,0xe1b44dfbb18b558b,0xb57b7b67b67b17b1,0x3530e565657b2527,0x7b551b551b7ad7b7,0x44dfab57b56656c5,0x32b32b151bb5bb5c,0x47b47b557b35357b,0xe545457b2527b7b,0xbabab6b70b0b7353,0xdf8b57bab66ab556,0xb32b151bb54b5d44,0x22e60e57b0e57b32,0x6fb01fe6fb626fb6,0x1e51b551b1e5fb0e,0xb1b95db5db5951e6,0xab5355b1b1c51c55,0xf1bab2e6ab635ab5,0xd7b7b4c1b0e5e44d,0x2e651b51b1e66c6a,0xdb0fb0db4e01e66c,0xde030e0301fe0fb0,0xfbebdbebdbebfbeb,0x20305b01c01c05b0,0xeb6eb6ebabeb3020,0xb5e05eeb1e0eb0ab,0x23b41b23b5e2b1ee,0xb1b3b1b3b1e6b41b,0xab2b32bab4e2b1e6,0xb6b2b2b1bde2b32b,0x2b6b2e2b694df2b2,0x6bdb6bdb6b1c6b0e,0xf0e1bc84df0e1b1c,0x2b32b32bab2b072d,0xe6b1e1b9e6b76bab,0xe6b41b21b41b21b1,0x6b794df3e6b1e1b1,0x1ba52df1b30e1b0e,0xbb4b4bbb1e6b76b3,0xba82df5e6b1b3e6b,0xc6bdb6bdb6b1c4e6,0xb6b5b6b5b6bab6b1,0x6b76bab2e6bab6ba,0x223b223b0203b29e,0xb25b3b225b3b223b,0xf3b23b3b283b23b3,0x3b01e3b272f3b272,0xb303b3b303b3b03b,0xb03b03b03b3b03b3,0x94df3b3b3e203b03,0x2dbdb3b3b1c5e3b8,0xb43b5b3b1c1c22db,0x3b1b3bab3b5b3b43,0xb1b2e8054df8ab0e,0x3b5e2bcb1b1bcb81,0x4d70df23b4d70df2,0xf3bd70df3b83b83b,0x40f3bd70df3bd70d,0xdf4e2b30e2b36e2b,0xf2b2b33f7e2b514,0xbc4e2b994df2b2b1,0xf10fdb8dbdbbc81c,0x32b32b5b2b1c1c10,0x1b454dfab40f5b2b,0xdfbcab40f1bb31df,0xf8bc8bcbc8bc8154,0xdf140fc9f554df40,0xdf11e91e5b1e1773,0x6bcb8cb8cb2e10a3,0x9115b5b11e5b6b77,0xe1614df10e5b2e19,0xb30e5b3935b5b175,0x4dfc94df0e5b15b5,0xf192e191915e5bd9,0x54df11e90e5be42d,0xe10b0e1fe1df0e1c,0xe91e16b776b0b170,0xb9b8cb2e12a3df15,0xf5e193e1cb778cb9,0x1399399175e1714d,0x1d1918e915b0e15b,0xb11d0e1db11e90e1,0xb77cb0b170e10b1d,0x9b84b9b9b2e81e19,0x8cb2e1fa3df14b9b,0x8e1814df9e14b84b,0x9b9c9b834b9b39b8,0x89c15b0e15b19c9c,0xb4b1d11d1e14b89c,0xb4b9b4b11d19bdc9,0xb63df0b170e10b19,0xf4b1e91e5bcb9ccb,0xbcbbbf9bcb9b4a3d,0x9f9bcb9b0b3df4bc,0xf5b5b6b776bcbcbb,0x142df1e90e5bc94d,0xdf9b9c9b4e3dfbb9,0x9b134dfbb9cbb7c1,0xb6b776b1bbe3f9b1,0x2dfb82df4e5b94e5,0xf5b5bb82df5b5bc8,0xb0e5b1e97e5be94d,0xb1e70b0e6b1e76b6,0x81e76b776b1e10b6,0xc10e0b70b0bcb8cb,0xdf74e171e1cb2e14,0xb2e0b11e0b2e1b42,0x76b776bab76bab76,0xb715b0e15b11e0b7,0x62df172e191914e0,0xdf2e1f54df11e0bf,0x1e5b1ecb10b0b302,0xb1e0b1ecb1e95bcb,0xf1e5b6b6b76b70e6,0xf9342df1e95b862d,0xb1e0b9c1bf9c1e3d,0xab5b5b16b76b10e6,0x4df0e5bab0e5bab9,0x5b0b5b5b0b7e5be9,0x1e0b5e90b91e0b0e,0xb6b6b76b70e6b0b7,0x9b9bcb5e91ecb0e5,0xe9cb2e7cb71e0bcb,0x9b9b2e3df9442df5,0xe717cb71e0b103df,0xb0e95b91e0b9e910,0xb0b76e0b94e0b995,0x4c91e0bdb0e0bdb0,0xc1e76b776bcb4ccb,0xe74c71e0bcb9b9b4,0x42df1e76b776bcb2,0x203df9b9b3e3df75,0x10e717344df71e0b,0x6b776bab76bab76b,0x5b6b775b6b1e0b77,0x4e0b76e0b74e0b77,0x1e5bcb9ccbd63df7,0xbc51dfcb1b3df1e9,0xd94df5b5b6b776bc,0x9f9c234df1e90e5b,0x2df3e5b6b776b9cd,0xf6b776b1e94e5bc8,0x5a3df5e9cb11e63d,0x919cb77cbcbf5fcb,0x1d15e3df11d91991,0xe91c991c99171cb1,0xb77cb1e9db119db6,0xcb2929292920202c,0x822df5e9cb272cb2,0xcb09c1df06e3df9,0x9db6e91c221c9907,0x1e3cb77cb1e9db0e,0x70cb0cb01e11e2b,0x1c8e3db33db2e3cb,0xdb0e1db15e2b1c33,0x1e2b1e3cb77cb1e1,0xdf0b0b1b01b01e1,0x3db332b1e30e0bdb,0x1e2b1c331c8e3db3,0x3df5e0b1e1911e0b,0xdf5e91b6a2df1b27,0xe91e0b1b69f1b7a3,0x64df9e3df9122df5,0x91e0b303dfbc1dfd,0xdb2e0b1e91c991c9,0x6b1e1b5e0bdb0e0b,0x1b1e0b5e1b6b1b1b,0xdf75776b1b1b6b5e,0xe0b59b5ae3df5222,0x3df2e1b444df1b1,0xb6bab1b6bab1b6b5,0x1b1b96b1e0b1b6b1,0xe0b1b7e0b1b1b96b,0x21b4e0b1b1e0bdb1,0x21b21b23b23b2020,0x21b2241b5b241b5b,0x803b03b1b21b21b2,0x301b1b07e0df80cb,0xdc1df0bb303cf1b,0x41b5b3b0e201b01b,0xb3b1b1b3b41b5b3b,0x1b91b1b3b1b3b1b1,0xcb8cbcbdb1b91bdb,0xb1b0e21e1b7e0df8,0xb22b21e1bab2e1ba,0x23b23b22b222b222,0xb23b25b2b325b2b3,0x2b3b3b2580df3b23,0xdf2b32b42b32b4ae,0xdf2b2b3e25e2b914,0x2db3b1c3b4e2b4a4,0x1b2e8954df8db21c,0xe3bd84df0e3b81b,0xe3b1b3bab3b602df,0x202028b1b1b8bab0,0xb223b23b23b223b2,0x23b23b25b3b225b3,0xb3b003b003b3b23b,0xb3b303b3b03b3b03,0x203b03b03b03b303,0xf3b3bd82df2e3b3e,0xc2db3b1c1e3b5a4d,0xb1b2e8b54df8db21,0x43b5b3b5b3b43b81,0xcbab0e3b1b3bab3b,13310747]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := decS stop_W 32 [0x9364172090d36417,0x176920fa36418201,0xd3641720da364,0x364172ab0364172,0x4172dc036417232d,0x924b0364182c9036,0x6418692790364186,0xa2036417f2d27903,0x3641740d20364170,0x1791d2036417ba20,0xd20364176dd20364,0x364173920364177d,0x17a9203641761d20,0xa036416f2d20364,0x39036416ba036416,0x4182000d53a6d418,0xc3d3841820571d38,0x41820da538418205,0xb05384182000d538,0x2dc05384182a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2466 [0x1e11e2b1e3873df3,0xdf04bb204090df20,0x3ec0090df0bb0090,0xa4df2b2b5b2b0dfe,0xa4df3e2b5b2b39f6,0xdb19654df115e2b7,0xe1c54df1db1db0e1,0xb1b074dfabbb0e35,0xbb174dfbbabec1bb,0x50f4e2b973df2bec,0x3b83b2b2bd12df2b,0x3b4bb23b45cf23b8,0xec3b5cf3bbb3b5cf,0xdd7e2b30e2b3ee2b,0x4df0e2b952df2b2b,0x4df0e2b07f0e2b8a,0xc39f1cbbed0e2baa,0xbdb2ddb81cbbdb81,0xb8bb2d8bb8d54dfb,0x32b5b2b5b2b32b8b,0xc1bbb1b374dfabbb,0x1becbb474dfbbabe,0x6b6b1b01b041b40e,0xb14df1e6b76b56b5,0x1b3644df1b56b6b5,0x6bda4df50e6b31b3,0xb0bab5ab6b5b6b5b,0x91b90e6b70b6b0ba,0xb5174df5b6b5b95b,0x1b6b1b6babab6b59,0x1b31b3774df1b5ab,0x1e6b1b6b6b31b30e,0xc1b72e1b8b1b8b1b,0xb46b4df41b28b1b4,0xb41b491df391df28,0xb4df8b3e1bc4f1bb,0xdf71b962df0d0df4,0x8bab8b79d6d8bec3,0xbbe3dfbb38bab8b3,0xb8b8bfc1dfec1df8,0xbb5b1b8b8b78b1b1,0x72df8b5b1b884df,0xbb971e1bbb1bbb1b,0xbbe54df7db8b97db,0xb0e1b71b1b79dbb7,0xb8bab8b31b31bab8,0x1e11e2b1e38b1e1,0xb001b0041b2041b2,0xe35c1b0eb0df1b01,0xae3ab0e3ab7e32b1,0x4df1b4df2b2b5b2b,0x119e2b5b2b5b2b2b,0xb1db0e1db19754df,0xbbb0e35e1f54df1d,0xc1e1bbbab5c1e1ba,0x9b1b72e1b8b1b8b5,0x41b28b1b9b1b4b1b,0xbaaf8b2e1b41b29b,0xf768f9b9bfc3df71,0x95f9b9bef3dfce3d,0x38bab9b39bab8b8b,0xb1b8b8b78b1b1b8b,0xdf9b5b1b582df1b9,0x92df092df5b1bc84,0x9b79b064df71e1b1,0x7db9b9764df9768f,0x71b1b7db68fdb9b9,0xab8b9b1e1b8b0e1b,0x83df2ab9b31b31b,0x1bcb23b23b21b020,0x221b9a3df221b1b2,0xb241b5b1b5b21b1b,0x1b1b21b1b21b41b5,0x90df9b0cb803b03b,0x4df1b09b0de3df0c,0x1b1b30924df1b82,0xb3b0e201b01b31b3,0x41b5b3b1b1b3b1b1,0xb3b1b1b3b41b5b3b,0xc90df0e9bcb9b1b1,0xb1b91bdb1b91b91b,0x2e1b0e21e1bdb1bd,0xb22b23e3ab2e1bab,0xb224b229b2212122,0x8e34b24b244b2249,0xce3c14df5e3c14df,0x3e2b5b0e2b5b2e2b,0x19864df3e1164df1,0xe31e1db1db0e1db,0x1b9bab4b9b4b9b4b,0x23b20202ab9b1b4b,0x28b229b22829b23b,0x80df8b248b3249b3,0xdf803b03b8bd5f23,0xe3df0570df9b00d3,0xbf9b0d14dfff3dfe,0x4380df48b403df04,0xb08b403df3049b30,0x682df3b9b3b0e208,0xf5b3bd84df9b5b3b,0xb3b0c3b492df392d,0x70df0e9b264df9b8,0x9bdb9b9b64df99b5,0x9b8bdb570dfdb9b9,0xb9b0c9b8b0e29b0c,0xcab9b1b8b1b9bab8,0xe59b0e58b0504540,0x56b5535353744df3,0xb9b19f2b52b19f6b,0xb59b0b50b50b7579,0xb59b15151d64df59,0xb51babab559b0e59,0xb531b3abab5ab1b1,0x41b41b55abab31b1,0x76bda4df1b3b1b3b,0x544df59b5434df6b,0x9b6b9b2e6b2b1b2b,0x6b5b6b5b6b5b6b6b,0xb6b6b776b792df1b,0x6b0b6b0bab0bab7a,0xb5b6b5b95b91b96b,0xb6babab1e6b1b1e6,0xe6babab5bab1b6b1,0xb6babab6b5b6b5b0,0xea4df1b3b1b3b2e1,0xdf59b5534df6b76b,0xb9b2e6b2b1b2b844,0x6b792df1b0e6b9b6,0x91b94e6b770e6b77,0xb1b0e6b5b6b5b95b,0xbab0e6b1b6b1b3e6,0xab09fe4183df41b6,0xeb07703b03bab0e4,0x404b0fe3df0f60df,0xb34df1b441b400e,0x3b1b3b0e4301b1b3,0x5b3b443b41b0e41b,0xeb771b1b5b3b1b1b,0x1b41b0e4f60dfeb7,0xdbeb91bdbeb91b44,0xe4ab0e41b41b0e4,0x41b205fe1b21e4ab,0x3d75771e1b41b21b,0x1b7d1b54b50f3df5,0x1bab0e1bab1b7d2e,0xb5b0e1b5b8e1b51b,0xb1b92e1b3d2e71b1,0x1b7d2e1bdb1b91bd,0xe1b31bab1b31bab,0xab45b07fe4283df4,0x76b06b06bab45b4,0xd1df01f3df06b6b,0x34df1b441b400e40,0x1e6b0e4301b1b30e,0xe4ab0e46b46b0e4,0x6b0e41e6b76b44ab,0xb4db4ab4ab0e46b4,0x41b41b0e4db4db4a,0xf1df2e1ba74df1b4,0x1e1b5e6b1e1b2446,0x41b21b0e6b1b6b6b,0xf1e6b72e6b41b21b,0xb1e6b51d1df53f3d,0xe1b31b044df1b6b1,0xb7e6b3b4df2e6b30,0x8e6b70e6bab0e6ba,0x6bab6bdb6bab1bab,0x6b6b1b1e6bdb6bdb,0x6bab6b5b6bab6b5b,0xe4ab03fe43e31b6b,0x3ab00fe32b1e3ab0,0x2b1e41e2b2e3ab0e,0x12b2b5b0e2b5b2b4,0xe1db0e1411e41e17,0xc74df1b41b1e4db0,0x1e2b4e38f1df2e1b,0x1b01b01b01b01e1,0xe32b1e341b2041b2,0xe2b2e3ab0e3ab00f,0x1712b2b5b0e2b5b8,0xe1bfd1bdb0e1dbae,0xe3ab0e1bab1bfd2,0x437e4a6f6e41b5e4,0x1b3b1b03bab434ab,0x6f3df017feb0770,0x2e41b400e402d1df,0x3b1b3b0e4ab0e4ab,0x5b3b443b41b0e41b,0xeb771b1b5b3b1b1b,0x441b41b0e417feb7,0xbeb91bdbeb91b91b,0xb441b41b0e4db1bd,0x4ef1df2e1be74df1,0x7e4a2f6e41b5e424,0x7703b03bab0e4ab,0x4b07f3df0680dfeb,0x30144df1b0e40440,0xb3b1b3b0e4301b1b,0xb1b1b5b3b43b1e41,0xdfeb7eb771b1b5b3,0xb91b91b41b1e4680,0xe4db1bdbeb91bdbe,0x244ab0e4ab1e41b1,0x41b21b41b205fe1b,0xbf55c57c75773e1b,0xab1b5c2e1b5c1b52,0xb6e1b51b1bab0e1b,0x7c2e71b1b5b0e1b5,0xbdb1b91b92e1b71b,0x1b5c1bdb1bdb1b91,0x1bab1b31bab1b32e,0x1b1e6b1e1b5e6b4e,0xb72e6b41b21b41b2,0x1e6b59b59f3df1e6,0xb30e1b31b944df1b,0x1b1c8e6b76b1bae6,0x6bdb6b1c6bdb6b1c,0xf21b3e6b1b1e6bdb,0x4242770df424383d,0xb03b424242424242,0x70df801d3df703,0x34df06d1df0af3df,0xba84df3b0e401b0c,0xf71b3b1b3b782df3,0xb1b7070df878364d,0x83df2770df1b4471,0x2424242011df4244,0x703b06b424242424,0xdf0a80df6b02d3df,0x1b0f34df0e8f0bf3,0xdf6ba80df6b0e40,0x6b564df71b6b44a8,0xf6b1b0e4a80df6b7,0x1df1b1bb74dfa80d,0xdf2b80df4242427f,0x2b80df4242424e12,0x5b4df03b4242408f,0x803d3df70a62df3b,0xdf0d8f0df3df0abf,0x3bb84df3b2e40b80,0xdf71b3b1b3b982df,0xbc64df7abf878664,0x1b1bf74dfabf71b1,0x8cb8cb86060ff1df,0x3d42df7131314c78,0x2b2b70e372b173e1,0x4df7176670e1db11,0x93c8d3c91973e175,0x9b9b8113e7113c97,0x19b19b5e199b98cb,0x9bcb119bcb9b830e,0xdb99b1db1db19bcb,0x5b19b1e1854dfcb1,0x770bdb11db5b3c3c,0xecb91918b9b9b80b,0x3e9b1eb1cb89b9b0,0xc9b8b0e9b8b9b82,0x54dfcb9bdb9db99b,0xbdb5b3c3c5b3e9ba,0x64c670b770bdb9b9,0xb591dfbb8cb4ceb8,0x5c42df7dcf8b757e,0x51b775bfbb10b10b,0xdb669db6db9791b5,0x4df0e7667bb7db8b,0xdb979dbbbdb977e5,0xb773c5b3c5b774b7,0xb8eb86060770b110,0x42df7131314c788e,0x332b17110b10b13d,0x1db331db3db0e12b,0x1f54df71766711db,0x1711db971db1db0e,0x13c5b75b3c8d3c5b,0xb867b60e70b770b1,0xb404df59b57eb9be,0x71b551b7710b10b9,0x4df0e76673d9b79b,0xbdb9db9777b0e706,0xb110b1e73c5b3c5,0x9beb89b88b29b211,0x2e19b2e19b3131eb,0x558b2e12b332b17b,0x17b1e1164df4b19b,0x3c5bdb97b1db1db1,0xb770b113c5b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := decS stop_W 32 [0x5384172c90538418,0x41720d05384170a0,0xb053cbd418390538,0xd418205364e4172a,0x5330d4172dc053db,0x80a05330d41713d0,0xad4172c9053a1d41,0x9053f1d4170a053f,0xca418390532b4176,0x20571d341724b053,0x193416205c3d3417,0x34172790fa341720,0x2074e5341720ebd5,0xe534172024d53417,0x1720fbd534172084,0x903b53417203b534,0x5341720c9d534173,0x720cd0534172094e,0xd0534172a4e05341,0x4172b4e05341726b,46456915]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 2136 [0xbeb1eb19b88b29b2,0x4df09b03c3df4b4,0x9bcb9b9bf14df9b5,0x223b7b7b9b1eb1cb,0xb9b0c9b8b81e9b3b,0x7b7b0e9b264df4b9,0x3c5b3c5bdb9db99b,0x583df80b770b9b9b,0x5e7472747274c0e8,0x42df704e7cb9b9b8,0x89b9b104df5e7077,0x78773b747473b5e7,0x7364df0e74767674,0x8683df802fe74b4e,0x85e767276727cb0e,0x942df704e7cb9b9b,0x789b9b204df5e707,0xe78773b727273b5e,0xf4e7464df2e76760,0x47271e802fe7070d,0x4ccb85e747272747,0xa42df704e7cbc6f8,0xdd1df8304df5e707,0x8773b747473b5e78,0xe7664df2e76760e7,0xb8b67b603fe7abf4,0x8b9b8b59b578b9b9,0x671b551b778b9b9b,0xdf0e7667db9b79b6,0x9798b7b777b77764,0x271e8b5e73c93c97,0xb9b8b5e7fb727fb7,0x737ab737ab2e78b9,0xb792e78b9b9b8b5e,0x71c71c75b797db7d,0x7ab7db76767db75b,0x9b21108fe7ab7373,0x131cb9b9b89b88b2,0x2b17b2e19b1e19b3,0x558bdb0e13312b33,0x17b0e1864df4b19b,0xcb113c93c9197b1e,0xe20b0e20b4e29b77,0x25e01e2be00e2cbd,0x49b0b9b22ab2ab3e,0x6889babeb0beb4eb,0xb2e2964df282abeb,0xbeb80eebcb9b8eb9,0xebcb9beb285e2ebc,0xfe240e240e202e2,0x4243e25e01e2be00,0x676747874740e722,0x8772e2a64df27247,0xb8b29b21e75e26e7,0x1e8b9b9b89b88b9,0xbcb9b8b0e9b8b09b,0x3b223b7b7b9b89b9,0x8b9b8bdb0e9b229b,0xb9b9bb64df8b9b9b,0xb9b97b98b7b9b7b7,0x78b9b9b3c93c98b9,0x64622e6783df69b7,0x2df7057700fe6462,0x4b1b551b57570552,0xb45453b1b4e654b5,0xb67640e74b7473b1,0x1b73e61e71b75571,0x1e0b5e64b6e651b5,0xb556b1e0b5757be6,0xb0b60b1e659b54b6,0xbab0e0bab0b6b556,0xb74e0bab0e0bab0,0x1e656b56b1e0b62e,0xe646264622e60e0b,0xe0df745774e648f9,0x4df1b551b5757456,0x3b1b4e65ed1df570,0xb4df0e73b1b4545,0x1b71b676d62df0e7,0x61e71b1b755c64df,0x2df6e651b51b73e,0x35356560c8b09b00,0xb7b12b332b3e59b5,0xbab30b3350b50b17,0xd64df59b15513d59,0xc9550b90b97b7b55,0x7e10b660b59b3c93,0x2e8fbcb29bfb9b28,0xb4e1cb8cb8cb9b9b,0xe1024df2e1fb0e1f,0x94dfbd11db0e1db8,0xb1c0d1c9b5b8ae14,0xbcbdb13131db15b9,0x9b9b8ab9b64c69ba,0x9b4c9bcbcb8cb8bd,0x9bfb9b3889b9b2e8,0xb88b9b9b2e8fb8b3,0x8b89b9b88b8b88b8,0x8b1e838fb9b39bfb,0xb88b8b89b9b124df,0xdb9b99bdb9b99b88,0xb2e9b8b89b570df8,0x8b1c9b5b89b8b9b8,0x29b29bdb9b5b9b1c,0x9b68b69bab8bdb9b,0xb8b88b88b9b9b8ab,0x73df573df9b8b9b8,0x30f50f7a2df2b2ba,0xf50fe93df30f2d2d,0xf50f8a3df50f502d,0xdedd1f50fed50fe4,0xf2b30f2d2b4d3df4,0x2b39f2b0cf2b634d,0x2bf4f2bed2bfd1df,0x1cdd2d1c39f1c39f,0xf2db94df30f30f2d,0xd30f2d30f30f2d30,0xd2b2b8a4df6a4df2,0x4dfeded1cfba4dfe,0x2bb73df2bed96fca,0x70df3b1e2b1e5b1e,0xb670df3b670df3b6,0xb3b670df6b670df3,0x424df2b6e5b2b5b6,0x63f6e2b934df3e2b,0xe5b1b0df2b5b5b2b,0x33e5bd94dfc94df4,0x2b2b3e5b35b5b3dd,0x9f8a4df4e2b7a4df,0x6b0e5b2b05f6e2b3,0xa4df6b6be7fda4df,0xfb6fb62ae66b77fe,0x58b575e6fb628b26,0xab8b35ab8b1b551b,0xb1e658b8b58b8b35,0x8b971b8b55c74df1,0xe6bb74b7db8b97db,0xb1c55b1b1c55b1b1,0xb63636ab5e651b51,0xb26fb6fb6201fe6a,0x51b58b575e6fb628,0xb35ab8b35ab8b1b5,0x8b55cb1b1e658b58,0xb7db8b97db8b971b,0x1b1c55b1b1e6cb7c,0xab5e651b51b1c55b,0xfb6201fe6ab63636,0xe6fb62091df26fb6,0x350b9d350bbb5e95,0x1df0e1df5f04dfbb,0xdb0e9db6e91e651e,0x95b91c95b91e63e9,0x6ab2e6ab5e61e91c,0xb20b26fb20bae23e,0xe21e97e260e2fb20,0x21e61e030e030e01,0xe9db949db9491e29,0x1c25b21c25b21e63,0xe23e6ab2e6ab68e2,0x5e260e2fb2e26fbc,0xe0304030401e21e0,0xb971e2d74df21e63,0x1e6877b7db897db7,0x68e21c25b21c25b2,0xfb6201fe6ab2e6ab,0xdf1e6fb6ebf26fb6,0xb551b56d574e6b81,0xbab54b4bab58cbb1,0x5e74df1b1e654b5b,0xbbb97dbbb971b6c5,0xc55b1b1e6bb74b7d,0x5b3f1df5b1b1c6c1,0x66ab5e651b51b1c5,0xe66c4e6ab6c62622,0x462f81df2646462a,0xf70df574e659f1e6,0x529f9d3df1b551b5,0x4df45ea0df4e1df4,0xdf1b1e652e1df501,0xdf771b8e0df55f74,0xdf78f70df778f70,0x53b1b1e6f70df7f7,0x4f1df3b1b48e0df4,0x5e651b51b455f1df,0xfb62ae68af4e68af,0x28f1e6fb6cb26fb6,0xb1b551b5ebeb72e6,0xbb355e1dfcb35cbc,0xcb5ebcb1b1e654b5,0xb7dbeb97dbeb97eb,0x1b1c55b1b1e6eb7e,0xab5e651b51b1c55b,0xfb6201fe6ab62626,0xe1ab8e17e6fb626,0xe1db6e11e61e1ab,0xb1c55b1b1e61e1db,0x1b1c55bcb5b1b1cc,0xe6ab2e6ab5e651b5,0x1e2fb0e2fb03fe23,0x30403044e01e21e0,0x77b71e2284df21e6,0xe6db9b97db7b979b,0x21c25b21c25b2e21,0x1fe2ab2e6ab4e64e,0x91e2fb20b2fb20b0,0x1e630e034e01e21e,0xb949db944e91e292,0x25b21c25b2e21e6d,0x6ab2e6ab4e64e21c,0xe91e6fb626fb62ee,0x4b54b7b5114df4b5,0xce91e6350b7b350b,0x95b2e91e6db0e9db,0x2e6abbe61c95b91c,0x27cb8cb81e75e1ab,0xce14c2e7fb727fb7,0xb0e1dbee1ab0e1ab,0x71c71c75b2e71e1d,0xdb1311e71c75b75b,0xb76767ab2e7db131,0xe2fbae212e212e2a,0xb3e11e21e11e2fb0,0x21e1fb1fb0e1fb1c,0xe1fb0e1fb4e11e21,0x21c25b21c25b2e21,0x7babcb7bcb7bcb4e,0xab7b6cb6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := decS stop_W 14 [0x534172d4e053417,0x1739c90534172e4e,0xcd0534172f4e0534,0x5341675d05341628,0x41620d05341605e0,0x6a0d05341615e053,0x25e053416bb05341,0xda53473a27903417,146640]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 920) (nx := stop_x_7) (decHints stop_P 668 [0x7b22e7b5e9a7b87b,0xe98777bfb7b27bfb,0x87bdb7b8a87b7ba5,0x29db92ae9877adba,0xc95b91c95b6e9db9,0x767ab87b778b4e91,0xb0e2fb03fe2ab7b6,0xe036e01e21e91e2f,0x9db6e91e2921e030,0x21c25b4e21e9db0e,0xcb7b77cb4e21c25b,0xbe2022ab7b6767ab,0xb2241e248b45e28b,0x24df001e21e00e28,0x24e040e048b43e05,0xb7ba94df1e2584df,0x88b8877b87b78b87,0x8b4e240e244e288b,0x67b48b8b7b8b7b8b,0x238e28b6e247b68b,0xe00e28b22fb232fb,0x30fb8bfb2e01e21,0xb9b1e2cb22e030fb,0xb97bfb7b99b9b7b7,0x5b2e29b8b9b8bfb9,0x7b8b4e21c25b21c2,0x7b68b67bab8b7b8b,0x2e7b5e9a7b8b7bab,0x777bfb7b27bfb7b2,0xb5ca8b7b7ba5e98b,0x98b77adba4b7bdb7,0x5b6e9db969db96ae,0x778b4e91c95b91c9,0xe2db7b6767db8b7b,0x21e61e01e21e002f,0x21e687871e2f84df,0x1e21e902fe21e65e,0xe61e91e2921e61e0,0xe0de262e21e65e21,0x70df21e61e01e21,0x1e65e21e687871e2,0x1e01e21e94e26be2,0xe21e61e91e2921e6,0xe21e04e26be21e65,0x1e2294df21e61e01,0x2e21e65e21e68787,0x1e21e065e267e26,0x871e2394df21e61e,0x26be21e65e21e687,0xf21e61e01e21e04e,0x65e21e687871e2ab,0xe5b1b2b2b673df1e,0x2b3df4b1b4b1b4b1,0xf5b5e6b1b55f4b1b,0xb2b214df1e5b5d3d,0xb2b834df734df2b4,0x6b2b6b2b6b2bb2f4,0xdf5b5b2b2b6b2b2b,0xab111dfab3e5be94,0x2f1e6bee5bab5b5b,0x6bab1e6bd0f3e6b4,0xbab6b6bab6bd4f6b,0xe5bab6bd0f6b6ba,0xb48b1b8b8b1b1e8b,0x4df1b7e65e8b40e8,0x8beb0e8b1b0e8b6b,0xe6bb4c4b4ceb8bcb,0xb48b1b1b48b1b1b5,0x46268b9e68b1b8b1,199639782]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22) ++ stop_d_8_23) ++ stop_d_8_24) ++ stop_d_8_25) ++ stop_d_8_26)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22) stop_l_8_23) stop_l_8_24) stop_l_8_25) stop_l_8_26)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 846 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := decS stop_W 32 [0x2903d82053414cd7,0x20534103d7205341,0x416cd72053415cd7,0xd720534135e72053,0x534599a72053417c,0x9a8205341299a820,0x534099a7205341f9,0x9a820534b919a820,0x2036419a72053471,0x4157d720538419a8,0xc720534712c82053,0x5341595a82053412,0x5a8205341295a820,0x341095a8205341f9,0xa82053411c5a8205,0x4b915a82053414a5,0xa720534715a82053,0x538415a82036415,0x5a8205363d415a82,0x53415a820da5341,0x20534167d72ab]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 846) (nx := stop_x_8) (decHints stop_P 2943 [0xdb0e2023230e2424,0xb41c41c45b492db2,0x2fe42437f421e45,0x4c0f2e41e01e41e0,0xb4b4b7bde487871e,0xb4b511f4b4b7b05a,0x22df4b5012df04b7,0xdfa151a4b5322df2,0xb7b2b535352b5f22,0xb4b7b4b4b54cf4b4,0xb90f4ba4b7b67b67,0x51b7b7a4b7b3da77,0x4b54b7b0e51bac1e,0xa7ba557b7d0e4b66,0x552e7b0c557b0c7b,0x4b1e54ba2e5a5a0c,0xb9ba4b55c5f4b1e5,0xe57b54ba554ba7b7,0x6fbfb66267b554b2,0xe65c66393df266fb,0xc61c65b696db6db0,0x5705fe651f665b61,0x54b590f1b551b53d,0xb71b7d5532f1b1e6,0x6e651b51b1e63d74,0x63630e626fb6fb62,0x1c65b60b60bcf3df,0x1e60b61e0b5b61c6,0xf1e95e0b5e61e0b,0xb1e900fe0b54b5d,0x2db2db0e21e4245e,0xe25b41c41c45b49,0x424554df0e2a54df,0x41e02e42de4b70df,0x871e481f2e41e01e,0x23230e20e0bde487,0x41c41c45b40b40b0,0x4df0e2b54df0e25b,0xe41e0b1e40b20b45,0x1e44e0b40b0b425,0x45e0b1e400fe0b1e,0x2db0e2023230e242,0x5b41c41c45b492db,0xe41e04e42ee421e4,0x7871e421f2e41e01,0xab424ab4ab00fe48,0xefb3e426e422e424,0x40efb1e41e202e20,0x1e41e0ab0e424ab,0xb891f1e413f2e41e,0x2044b402020de484,0x2e03033e044b4020,0x2b030302b04b0101,0x4b004b0e04b0e0,0xb020fbfb4b0fb022,0x74b0b7b0b877b04,0x65ab7b2e0ab0ab0e,0x4b6e04bde0ab8b65,0x4b1e0d1f7e04b6e0,0x58b5e08558b87b7b,0x2727474eb29277b5,0x171eb770e0b494eb,0xbdb0bdb0e0bcbeb,0xb6b3c73ceb5b6b0b,0x70bcbeb77cbeb775,0xe727fbebfbeb270b,0xb0b70bb31df70700,0xe0b6b6bab7ab76b6,0xebd5f7bab2e0bab1,0xb7eb6b1e0bcbeb7b,0xe0beb4b7bcbeb7b6,0x7b4b6b776b4e0b70,0xb76b6e0b78e0b87b,0x434ab3ab445e0b76,0xefb42be43430e4ab,0x40e226f221e41e23,0x1e41e0ab0e424ab,0xf1e4d2f2e41e043f,0x200e0bde48d5f853,0xe049402120414029,0xdb0bdb0e0b003030,0xe05b030305b00b0b,0x200b00bcb0e0cb0,0xe01e0b3e0fb020fb,0x4e0b00e0b0e0cb3,0x80e700ab0ab0e00b,0xbab2e0bab0b80e7,0xe0bf4f03e0b6e03e,0x402021e05e0b1e0c,0x30e046c40202046c,0x302b06c01012e030,0x6c0e06c0e02b030,0x2020fb8cfb0208c0,0xe08cce043f0e0fb0,0xb80b872c04b08c6,0x4f0ab0abab1e072c,0x6565ab8b0e087f0b,0x63f4e04b9e0ab8b,0xe08558b84b81af1e,0x481f40eab8b558b5,0xb4e5f0e45b0e4343,0x40b0bdb0bdb0e0b5,0xab4ab44c0f0e421f,0x41e0b467f5e4d2f4,0xb0eab40eab413f1e,0x3f1e0bf4f0b03b06,0xbdbf6b4eab0d1f06,0xe0bb7f0b1eab23f6,0x171eb770e0b5eab1,0x727474eb2927cbeb,0xdb0bdb0e0b494eb2,0xb3c73ceb5b6b0b0b,0xbcbeb77cbeb775b6,0x7cbeb8eb53f80b70,0xfbeb2727fb7fbeb2,0xcbeb86b7eb6b1e0b,0x70e0b70e0beb91f8,0x76b1e0b0784f700e,0xb72e0b84b81af6b7,0xb6b6bab7ab76b6b0,0x70b0bab2e0bab1e0,0xb76b3e0b76e0bb7f,0x26fb6fb6265e0b76,0x1c61c65b60b61e0b,0xdf0e6c54df0e65b6,0x61e0b1e60b60b354,0x7f11cf19195e0b5e,0x55e0b1e900fe0b1c,0x5c5ca00c8c58c0c0,0xfa3dfea3dfe9f5ab,0xb5fb3dfa151a79f5,0xdf2b99f535335c52,0x3df6c3dfd7fbb5c3,0xc60ccbfa5cb6f57c,0xa73f5566fa6a56f2,0xc2c0c550c0caa2c,0x1f05fa0c550c0c2c,0xc51ba7a7ca7ca7a3,0x93f1b83fac555c55,0x1e5c66b6f55ca0e5,0x3e505faa9f4e5a5a,0xabbabba5c5576fbb,0x5bb2e5bb5bba55bb,0xd6626fb6fb6265c5,0x665b696db6db0e67,0xd665b5b661c61c1c,0xb551b57c5705fe6f,0x86f1b1e6531f55c1,0xb1e67c77c71b5c55,0x1df066227e651b51,0x44fb42464223e65f,0xdf0e680e62e4fbfb,0xdf0e64b0e65e4ce1,0x3030e0404464ee1,0xb4ab0e4700b00b2e,0xbab1e46464ab3e4a,0xe08e406e402e404a,0x7f1e460e41e01e41,0xb65de484c84c1e4f,0xa631f65ab7daba64,0x4b54b8b00ab4bab,0x2dfa1e1c7f534b30,0xf4b8b8b31f55e3d2,0xdf032df8b8b4b54c,0x3004a48b000e3132,0xe37a0b10b17a3b3f,0xe7f5aba2e3ab3ab0,0x1e3abab7d8b6566,0x508b08b01e38b11,0x3e3b3f3e33d1e38b,0xb196f1e3c9f3e34b,0x8b558b5e31518b14,0x6767162df0e76967,0xb4c0e7cb0e79977,0x5b6b0b0bdb0bdb3e,0x74b0e75b6b3c73c7,0x47070b10bb52df0e,0xbe1f73131770747,0xb6bab7ab72b6b0b7,0x14cab2e0bab1e0b2,0xb4c6b776b1e0bcb1,0x2f1716b5e0bcb4cc,0xb77e0b10e0b14b14,0x2e45e0b76b76b6e0,0x4ab4fbfb44fbfbab,0x2464fb4fbfb1e4ab,0x65e38b0e610e6343,0x344e38b0e68b0e,0xab3ab0e3700b10b1,0x4ab48b0e08b0e033,0x2e43e3abab1e4646,0x17f1e34e401e41e3,0xd9f3e342e3e3f3e3,0x45e31e414c14c1e3,0xe6e63df06622661e,0x464fb4fbfb1e4223,0x40b0bdb0bdb3e0b2,0x6d63df0e65b2e45b,0x1e0b60bc63df0e,0xab0e40b40b003131,0xe0d61df0e044ab4,0x1e4ab2e0bab0bd3f,0x1e45e0b406e43e0b,0x1e4ee0b60e0b1010,0x483df06622665e0b,0x4fb4fbfb1e4223e6,0x3df0e680e60e4246,0x3df0e64b0e65e408,0xe03030e040446438,0xab4ab0e4700b00b2,0xe40de4ab2e4ab3e4,0xe460e41e01e41e03,0xde484c84c1e4f3f1,0xbab2e0b0075cb700,0xbab0bdbdb0b0bdbd,0xbdbdb1e0b30b3ab0,0xf7755e390b70bdb0,0x10e34a3df7755a3d,0xe31e0b1e340e1410,0xe30b31e0b8b08b01,0x1170e17133ab3ab4,0xab1e0b60b10bab0b,0xb3e30b8e30b1e3ab,0xb5e37e0b2e333f30,0x65008c58c8b001e0,0x690f65ab5caba65c,0x11cf535c3ab5caba,0x8b5c55e3eb3dfa1e,0x90f59d3df8c3df8b,0xe37c3df6c3df8b8b,0xe3e3f34a0048b000,0x8b08b01e38b1101,0xb10b17a3b3f38b05,0x3f3ab3abab1e37a0,0x645f5aba0e318f3c,0x3f9e3abab5c8b656,0xf1e30cf3e35c0e3b,0xb5e31518b142f1b2,0xf1b1e481f1b8b558,0xdf1b5b2b0eab093d,0xe0b5b2b92f1b904,0xf86f1b0b0bdb0bdb,0xf16f32f1b424df52,0xb433d9fab3ab224d,0xf7f4f3f1e0b41b42,0xb9f2b38f32b1eab4,0x30cf30b0b333f0b3,0xf2b3eab30eab3c9f,0xf0b1eab55f2bc61d,0x7cb0e75eab1e0b06,0xf0e769670e0b4c0e,0xe0b99776767444d,0xc75b6b0b0bdb0bdb,0xd34df0e75b6b3c73,0x14c0b10bb34df0e7,0xb1e0b47074707cb1,0xe0bcb4ccb4c6b776,0x1d4f777f73731771,0x6f1b2f1716b1e0b3,0x6b0b71e0b10e0b19,0x1e0b2b6bab7ab72b,0x6f70b0bab2e0bab,0xb76b76b3e0b76e0b,0xb60bdb3e0b5e65e0,0x690e63c0e63e0b60,0xe60b60b8b0e68b0e,0xe0b5e61e0b40e644,0x70b30bab0b30bab2,0xe0b1a1a1516b1e0b,0xab52b6b0b61e0b60,0xe797f0e72b6bab5,0xb30b30bab0bc51df,0xe0b56b56bde0bab0,0x8b0e68b0e68b7e65,0x1f8b668b0e68b0e6,0x6646404fe68b2e65,0x8b575e646351df8b,0xb8b35ab8b1b551b5,0x2e658b8b58b8b35a,0x771b8b5516f1b68b,0x9d79d70b8b770b8b,0xb52b1bab52b1b1e6,0x3636ab5e651b51ba,0xe68b0e68bde6ab6,0xb6e68b0e68b0e68b,0xe6404fe6fd8b668,0xb1b551b58b571e64,0xb35ab8b58b8b58b8,0x52f1b68b2e635ab8,0xb7768f74b71b8b55,0xb51b1e60b8b770b8,0xab52b1bab52b1b51,0xb626ab63636abbe6,0x3df63630e626fb6f,0x1c61c65b60b60b3f,0xe0b1e60b61e0b5b6,0x1e94e0b60b0b5e61,0xe900fe0b536f546f,0xe0b63e0b1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 32 [0x297a8205341597a8,0x53412a7a8205341,0x97a8205341aa7a82,0x53414a7a82053410,0x17a82054b917a720,0x4b053417a8205347,0x5999869053417a72,0x534129998205341,0xa998205341f99982,0x34197d9982053412,0x98205341aa998205,0x411c998205341099,0x82053414a9982053,0x47199820534b9199,0x8205340c19982053,0x4199720539cd4199,0x9820538419982036,0x3419982053f1d419,0x7690534199724b05,0x129b0d8205341acd,0x7205341b0d720534,0x20534145e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 846) (nx := stop_x_8) (decHints stop_P 3343 [0xe60bf60df0b62266,0xb44fb424640b20b2,0x60df0e600e644fbf,0x60df0e64b0e68e4f,0x81804f8441f4464f,0x8dbebdbeb98ebf81,0x1e45b4ab4ab45b49,0x4f4abab1e46464ab,0x6e441f6e400f2e41,0xebeba7f81e47c0df,0xe484b8a3f1e4800f,0x4ebcbebcb1e400f2,0xc64b650e46ae460e,0xb4b625f650b3d0bd,0xc4b54b0c050b4b0,0xe4b3d53131c7f50,0x4b36f52b535352b5,0x4f4b0e13ddc4b54b,0xfa1f08f4b40c40c0,0x9dcdb1db194bfc62,0xe15b4bab5ab55b4b,0x10cab4b6565ab4b0,0xb0c550c0c111d0c1,0x53c0df50c0c4b0c4,0x51511d1189f17d0c,0x51535f1e162fa1f1,0x14b1dc11d511d1d1,0xe54b54b4b1e14b4b,0x33667d4b5d6f54b2,0xe4330b2e60b10b6,0x4163630e644fb4fb,0x6290df0e6443433e,0x11e414464290df0e,0x5b490e1db1dbdb1e,0x91df0e15b4ab4ab4,0x6464ab4f81df0e10,0xe105fe414abab1e4,0x412e41e1f9f11e43,0xe46ae460e41e11e,0xb161610b10b13361,0x30e100e58b505330,0xb535352b5150e131,0x444e19d0e59d0e52,0xdbdb4e1a6f0c1141,0xab1ab15b190e1db1,0x616611ab1fc115b1,0x81e55e10c1abab11,0x35fde10c2e58b88b,0x2266fdae52e15ce1,0x40b20b2e60b8b0b6,0x63630e644fb4fb0e,0x17f0e6443433e40c,0x981e41446417f0e6,0xb4ab45b498db1db1,0x4f80c8bc4f85b4a,0xab1e46464ab40c8b,0xf2e414fbe411e4ab,0x410c110c11e47c0d,0x2e40c10c1e4f0c1e,0x60e41cb1cb1e401f,0x4b0b622660e46ae4,0x4fb0e40b20b2e60b,0x680df0e600e644fb,0x680df0e64b0e68e4,0x1818c4f8441f4464,0x98dbebdbeb9869f8,0xb1e45b4ab4ab45b4,0xfde4abab1e46464a,0xb1febeba2f85e441,0xb1f2e484b8bb1e48,0x460e4ebcbebcb1e4,0xbab3ab3e0b0e46ae,0xb30b30e0bab0b30,0xb5b5b0b0b5b5b0b,0xc110c91190edb1e,0xca7f0ca2f5b995b,0xedb0e0bdd0df0b0b,0xbab0b19195b915b0,0x6f5b915bab0e0b10,0x95b95b1e0b189f1c,0xe0b48f0e0b5b0b5b,0xf6500c8c58c0c050,0x82f650b7c0bbb679,0x1311cf50b7c0bbb6,0x5352b5fc5cbb7c53,0xd0f57cbb46f52b53,0xf40cc4fbb0e17cbb,0xf11e4f0c40cbbf0a,0xc550c0c11bb0cf9,0x90df50c0ca3f0cbb,0xbb1d62fa1f5c0c51,0xc55bbb9bbdb1db19,0xb5bf5fbbab5abab5,0x66b81df5abbb0e15,0x11c6f1abab5c5c65,0xfa1f28f0e15151fc,0xfc51fcbb15151162,0xfc1e15cbb1bb1bb1,0xc559f5bb2e5bb5bb,0x30e100e58b5055c5,0xb535352b5150e131,0x616168f0e54b0e52,0x10b10b13361330b1,0x410c18b88b81e58e,0x128f9e10c2e540e1,0xdb1db0e1db1906fe,0xb1ab15b11e52e151,0x1f2e511d11e5ab15,0xb5e0bab16161ab15,0xbdb0b64e0b60b4ea,0xe0b4646db0bdb0b0,0xb44644646461eab1,0x559f1eab1e0b48f0,0xb1eab0bab1e65d6f,0xbdb0b0bdb0b62e0,0xb44fb42462e48eab,0xe64b0e600e644fbf,0x44b4469e44b0e680,0xcf2f4b50c50c4b4b,0xe474c0b4b0b4b74,0xe46464ab3e4ab4ab,0xdf2e4291df4abab1,0xe437f6e44b6e4391,0xc4b1e40cdc0c4c1,0xc1e4491df2e40c4b,0x4b0e46ce44b4c4b4,0xc4b54b0c0551f0e,0x36f54b5353531f50,0x35352b54b4b1514b,0xc40c1e4b50e4b2b5,0xb0b4b74b5c1e4b40,0xab5ab56b4b74b0b4,0xb6565ab4b0e56b4b,0xc4b0c4b0c550cab4,0xc0c4b0c4b0c550c0,0xc5591df4b0c54b50,0x1e54b1e54b4b2e5d,0xb4b554e4b559cf4b,0x1e4b54b4b2e54b54,0xe74c0e7cb0e71e0b,0xb0bdb0e0b4b71710,0xb3c73c75b6b0b0bd,0x4740e70b71e0b5b6,0xbea1df75750e74c7,0x6bab7ab76b6b0b70,0x4cab2e0bab1e0b6b,0x6b776b1e0bcb4ccb,0xe0b70b0bcb4ccb4c,0x78e0b1e4b6b776b4,0xb74e0b76b76b6e0b,0x6db2df56633660e0,0xe644fb4fb0e4333e,0x2df0e610e6563630,0x454463e43430e4bb,0xb0e4750b50b0e51e,0xdf0e54b0e544ab4a,0xbab1e46464ab43b1,0xf51e41e505fe454a,0x1e4c91df2e41e5cc,0x46ce4290df4c4b4c,0x650d2df0e533650e,0x500e58b505335565,0xb0bdb0e0b553530e,0xb6b35355b6b0b0bd,0xc54540e50b51e0b5,0x5ab56b6b0b51e0b0,0xdf0e54b0e56b6bab,0x1e5ab2e0bab0b2b1,0xc8b0c6b556b1e0b,0x2e0b51e0b50b0b8b,0xb00fe0b1e56b556b,0x650e0b54e0b56b56,0x3ab56565ab5ab533,0x331e500e58b505ab,0x1510e51f2df0e535,0x2b535352b56f2df5,0xf0c5545444e58b55,0x56b5750b50b3e5a8,0x5ab55c556b5ab5ab,0xe50c5abab5565665,0x8b0c1e58b0c8b0c1,0xe54bbe50c2e58b0c,0x5bb4b4bbb1e5daf2,0x3df8b6622665fdee,0xb4fbfb1e4223e6c5,0xe60c63630e62464f,0x3430e4253df0e610,0xb8b70c1e454463e4,0xab4ab0e478b0b0c0,0xb0c0c8b5a1df0c44,0xb1e46464ab40c8b4,0x4291dfbe451e4aba,0xe450c50c1e437f2e,0xe40c50c56a1df0c1,0x17f4c4b4c1e4faf2,0xfeb6622660e46ce4,0xfbfb1e4223e6f63d,0xdf0e610e62464fb4,0xb0bdb0bdb0e0ba63,0xb61e0b5b2e45b40,0x3a1dfeb575eb771e,0x744ab4ab0e40b40b,0xb4a1dfeb774beb7,0xabab1e0b60b60bab,0x4391df6e43e0b1e4,0xcbb1e44e0b40b0b,0xe0b1e400fe0b0c4b,0x4fbfbab2e40e0b64,0xfb1e4ab4ab4fbfb4,0xe600e62464fb4fb,0x469e44b0e680e64b,0xc50c5a1df4b44b4,0xb4b0b4b74c4b4b5,0xab3e4ab4ab0e474c,0x4bde4abab1e46464,0x4b1e40c6d0c4c5e4,0xc1e4ecf2e40c4b0c,0x50e46ce44b4c4b4,0x5117769650775cb7,0xdf53535759977616,0xb0bdb0bdb0e0bf93,0xe0b5b6b35355b6b0,0x50c474c740e70b71,0xc4c6b556b1e0b0c5,0xb54e0b70b0b0c4c0,0x76b6bab5ab56b6b0,0xab0b2a1df0e74b0e,0xb556b53e0bab2e0b,0xf73e0b5591df5bb6,0x4e0b56b56bce0bfc,0xc8c58c0c050e0b7,0x365ab3ab4b65c650,0x34b55c5ab5cab4b3,0xfa3dfea3df4b5353,0xdb3df4b1514b46f5,0x5c5c4b2b535352b5,0x40c5a1dfbb5cb8f5,0x1df0c40ce91df98f,0xc6d0cbb0cccf556a,0xc0c4b0c4b0c550c0,0xe4b5c0c5980df50,0xbb7bb0bbb0bbb7bb,0xafbbab5abab5c56b,0xdf5ab4b0e52af6bc,0xbabab5c4b6566ca1,0xbb3e50e4b4e56d5b,0xb4bbbbb5c55ba1df,0xe54b54b4b554bbb4,0x65c5c4bb8f55c4b2,0xe64b4e652e6357e,0xe64b6650e650e64b,0xb57507fe640e643,0xbab5ab56b1b550b5,0xb6ab54b0e5ab56b1,0x51b551b1e5ab2e6a,0xe575f1b3e61e54b,0x1b51b1e64b74b71b,0x5665633ce64b6e65,0x630e64b0e610e67d,0x40e647e68b662b63,0xb51b551b1e503fe6,0x50b50b5753e61e54,0x56b1bab5ab56b1b5,0x2e6ab6ab54b0e5ab,0x74b71b0e5c8f1bab,0x4b6e651b51b1e64b,0xf83df1b1e421f1b6,0xf75f31b3c8f86f1b,0xba04df1b5b6b1f3d,0xbdb0e0b5b6b22f1,0xfab24f1eab0b0bdb,0xb41b46b4c91df4fa,0xbab4491df4ecf1e0,0xb1df6b0eab770dfa,0xe0bfcf0b6b991df5,0xbdaf9cf85fba1df1,0xbbcf6b7b1df6b4ea,0x6f0b0eab8b1dfaba,0xeab24f4eab1e0bf,0x1710e74c0e7cb0e7,0xdbdbab2e0b2f3df7,0xab0bab0bdbdb0b0b,0xb70bdb0bdbdb1e0b,0x5b6b3c73c75b6b90,0x7cb4ccb4c0b71e0b,0x776b1e0b474c740e,0xb70b0bcb4ccb4c6b,0xe0b576cf750e70e0,0xbbb4b4bbb6b776b1,0xab7ab76b6b0b72e0,0x60b70bab1e0b6b6b,0xf6f70b0babab1e0b,0xb76b76b3e0b76e0b,0xe64b8e60e0b74e0,0xb60b60bdb0e0b4b,0x61e0b90e63c0e63e,0xb40e644e6a44df0b,0x70e0b60b0b5e61e0,0x56b1e0b55baf7557,0xb62e0b54b54b6b5,0xb6b6bab5ab56b6b,0x2e0bab0bab2e0bab,0x6b56b7e0b74e0bab,0x58b5050e0b64e0b5,0x51512e53530e500e,0x8b552b535352b54b,0x8b0c8b0c4e57d0e5,0x450c58b0c8b0c1e5,0xe54b7e50c2e540e5,0xb5751e4b1e585f9,0x6b5ab56b6e50b0e5,0xb554b3e54b2e5ab5,0xb4e6446ab56565a,0x461c7eaba44df60b,0x46461eab40b0b646,0x1eab50b0b7446446,0xb24fab1e654b5b8f,0xb0b60b60b70b71ea,0xab326fb6fb6268ea,0x396db6db0e6ab2e3,0x51f6ab6331c31c0e,0xe61e31e64e3ab0e6,0x171e3ab1df01fe37,0x51f2e65e31e617,0x10e0122df3e0fb4b,0x30302b0c22df010,0x4b1e0b32df4b002b,0x4b07d4b1e0732df,0xb44f04b0221e011f,0xe07c1dfa87b8a4b7,0xb7b0e4b7b2e02020,0x4b9e04b00fe00e4,0x7b7b9b1e03c1df7e,0x4b7b4b5e0a4ba4ba,0x92db2db0e202e27b,0x7f225b21c21c25b2,0xb1e2464df622ab24,0xe00e211f00fe2aba,0x25af25e044f01e21,0x804f84b84b81bf1e,0x2023233e21e4b5e2,0x225b21c21c25b292,0x564df622ab28c0df,0x21e902fe2abab1e2,0x5e25e91e2925e01e,13334475]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 32 [0xf959820534129598,0x2053409597205341,0x44a597205341c597,0x820534b915982053,0x3641597205347159,0x1598205384159820,0x5341597205330d4,0x980a20534159813d,0x5341597692053415,0x72053412926d80a0,0x41f929820534126d,0x9820531aa2972053,0x411c298205341092,0x82053414a2982053,0x91298205341c0d29,0x205347129820534b,0x3641297205371297,0x1298205384129820,0x20534129820538b4,0x986920534129840d,0x41aaf982053412af,8275]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 846) (nx := stop_x_8) (decHints stop_P 3475 [0xb03320fb3fb02020,0xf0e030334e0fb4bf,0xb22df01010e0122d,0xe04b002b030302b0,0x7d4b1e0832df4b1,0x2200fb0fbfb4b02,0xf9b87b89b4b7b04b,0x47b2e04040e0be1d,0xe04b8e044b67b64b,0xf7e04b9e04b004b7,0xb9b7b7b9b1e08c1d,0x7b4b4b5e09b4b9b4,0xbfb7b2927b4b7b4b,0xb9fb7bdbdb27bfbd,0x17b184b7b4b4b7bf,0xbdb4b9b97b852df8,0x85b7b994b9bdb7bd,0xbcbcb7b5b83c7b3c,0x77bd52df74b4c0b7,0xb4b7b27b0b0b4bcb,0xb7b224b7bfb7bfbf,0xb9bfd1df4b07b084,0xb847b4cb3b7b20f4,0xcb67b6cb47b887b3,0x7b4b87b89c1df7b4,0x87b87b4b87b9b00f,0x7b4bcb7bcb7b4b7b,0x89b9b8cb4b7b4bcb,0x884c8cb87b7b4b2e,0x7b4b9b9b4b89b00f,0xb89bcb9bcb4b89b8,0xc7bcbcb8cb84b7b7,0x3232e232330e27b4,0x3df2240efb2444e2,0x20efb2422a53df95,0x1df5e24421d1df2e,0x22f1dffe1df2242d,0xe02bf024421e0242,0xf22444d1df240041,0x14f8489c1df85d1d,0x91df6d1df3e42424,0xb6e2db2dbdb0e242,0x240efb2440e2db2d,0xe24420efb03e240e,0x4220f1df240d1df5,0xf240041e024421e0,0x84800f800f224400,0x1df3bf3e4242400f,0xb2446e21c0efb439,0xf2e203e240e240ef,0xdf240efb2442fc1d,0x1e024421e04221f1,0x8d8f2244e8f24004,0xb3e4242441f8484b,0x2011002921e044b4,0x90e03030e0990021,0x5b09900db0dbdb00,0xb0cb005b03030,0x200b0b1e07a3df7,0x88e0fb8fb020fb02,0x170df00170df7e0,0x895f8004044e081e,0xe048686840e84b0e,0x5e82e04bf08ce081,0xcb4c4ccb5e08a7f,0x44f0e0f0fda3df2e,0x3df01012e0330030,0x8c002b030302b0cb,0x1e06d3dfbc3df1e0,0xfb020fb020205c5c,0x8c7e02bf0e0fb8c,0x2c04b1e08c008c7e,0x1e0cc1df2c1e895f,0xec1df0dc1df04044,0xb62c6ed1df44b0e0,0x1e05bf4e04b9e044,0x8a3f84b84b8dd1df,0x8f26c0e4b6c4b5e0,0xf032305af2790dfe,0xf2b04df3b5b27e3d,0xdbdb00f8925b3bea,0x4714df92e1df8db2,0xdf8e1df5e1dfab1e,0x1df4c0f2534dfb24,0xf4244d1df2abab3e,0xc1f42400f24242c1,0x4c1f44c1f1e4e8f2,0x804bf803b03b413f,0x408c1df05bf000f,0xf3b4e1df3b1e4f7f,0xf43b6e1df4bc1d,0xf8400f800f81e1df,0x8f84491dff8f4400,0xf819b181bf9b20fd,0xf90df180df9b8e3d,0xdb9bdb9b99b180df,0xb83c9b3c85b9b99b,0x7bf4c0b9bcbcb9b5,0x9e1dfcb79b044df7,0x20f0e85d1df80b0b,0xbcb29bfb9b234f28,0xf89b9b00f8fb20ff,0xf0ecb9bd8f2e820,0xfcbcb91f820fcb82,0xb808ac1df9b09b95,0x89b9bdd1df2e89b9,0xb3b84b4b9b84c8cb,0x4cb889b3b9b4cb49,0x1df00f849b6cb69b,0xf9b00f89b1e1df21,0xcb89b4b9b4b89b00,0xcb84b9b9b89bcb9b,0x203e29b4c9bcbcb8,0xbbe282e2db82200e,0xfcb1e2744df71e2c,0xe2fb2e202e2644d,0x220f7e285e2fb8fb,0x5e01e2be00e220f2,0xb9b20f9b224243e2,0xb6869b4889bfb9bf,0xb9b2e22e1df28249,0xe29b89b89b4b9b89,0xe24249b4c9bcb5,0x4df20b20b0e200e2,0xf423e4ab4ab0e464,0x8e426e422e42437,0x3e1df2e41e01e41e,0x1fe484b89e1df1e4,0xdf0e200e200e2420,0x4e4242de470e2f60,0xf7e426e422e424ab,0x44fb4fb2e420e437,0xe41e01e41e0fb422,0x1df402e606446460,0x460e484c84c1e45e,0x605fe482e64b6446,0x4244fb0e4fb2e464,0xf4b57b50c4b7b44b,0xb0b7b0b9b77b9e3d,0x4ab3e4ab4ab0e479,0xabab44abab1e4646,0x4fbabfb2e4fb4fb4,0x4b6e43bf2e46d1df,0xfb4fb0e4fb426ae4,0xb7b4b1e40c9b9b4c,0x2e60e1df61e40c7,0x49b7b7b9b1e4f8f4,0xe482e6de1df6461e,0xe203e264e4602f,0x744df0e2070df0e2,0x2422ab3e4221e422,0x4221e437f4242204,0x1e042237f4237f1e,0x8e1df20662e02442,0x8664b84b87bf2244,0xe14b60e42424242,0x7b4b7b4b7b07bdb,0x4ba022dff12df4ba,0x2bac37b3ac2b7b1d,0xb0e4b7b0e4b7b1e1,0xa4b7bcb7bcb7b4b7,0xa111d14b17f1df4b,0xc3c7b3cac97b994b,0xb77b74bcb7b0e19a,0x7b4b117ba117bcb4,0x4b7b4b2e7b4b7bac,0xa4b1e14ba1a1a1e1,0x19b14bac11d4b1a1,0xc7b7b4b14b14b17b,0xb4b7b4bac4bac4ba,0x9fc9929fb9fb9297,0xe15b91c91c95b1e,0x16f1dfab96969ab9,0xb4bcb4b2e9119cb1,0xdf19191e1cb77cbc,0x9199171cb14b17f1,0x7cb5e91919191919,0xdbdb37b994b7bcb7,0x7b4b7b3131dbdb11,0x7bfc0e4b7bcb7bcb,0x94b9bdb1dbdb4b19,0xb4b3c7b3c4b5b7b9,0x4b77b74b0b7b0e15,0x7b4b7b4b7b07b0b,0xf4b4b31334b14b7b,0xb1d4b9b022dff12d,0xe12b4b37b34b2b7,0x117b0e4b7b0e4b7b,0x4b7b4b7b4b117b4b,0x14b1e14b7b4b2e7b,0xb14b4b1e14b4b14b,0x4b9b14b4b11d4b14,0xb7b4b14b14b4b1e1,0x2df37b4b7b3e4b7,0xb004b4b00cf2df33,0x31e4b4e3202df114,0x1e34b1101e3b5fde,0x2df34b04b04b04b0,0xf14b14b18af1e300,0xf022001e4b5e3135,0x200fbfb4b0fbfb11,0xfb0fbfb11f0202,0x6f1df7b8c3e6f322,0xc47b8e3053dfa1e1,0x100301e348b67b60,0x4b1e05e3502df01e,0x2df602df1e0b32df,0x932df232df1e070,0xe3011003e37d4b1e,0x30e011f2e011f001,0xaf1e388f7e3e6f6e,0x8b5e310c18b17b17,0xd02df022007b0c7b,0x2000bf04b0073df0,0x3cf020fb0fb0202,0x5b092cdb1db197b,0x64b0b7b0e15b0404,0x3131000e10b4b67b,0x2b030302b04b1e0,0xf0e0402df0e04b0e,0x10101104b0e0332d,0x101e14e011f5e00e,0xd0101001e13cf010,0x1d14b17b11d10011,0x4b07b4b7b4b5e01,0x4b020fb0fb02047f,0x73df4b87b884b7b0,0x64b47b2e04040e0f,0x12e03033e044b67b,0x2b030302b04b010,0xbe04b0e04b0e04b0,0xe02df7e04bee04b,0x84b84b87b7b4b1e,0xb04b7b4b7b4b4b5e,0x1f04b0e02200fb04,0x884b7b683df04b01,0x2020e0983df4b87b,0xe4b7b0e4b7b2e0,0xb04b01012e03033e,0xb03030e02b030302,0x4bde04b0e04b0e04,0x2df7e04b6e04b5e0,0xb84b87b7b4b1e0f0,0xc007b4b7b4b5e084,0xb11914b100cbacb2,0x39109f1dbdb11dbd,0xf1db1dbdb1e138bf,0x12df0ba8e391512d,0x34b2e1010b3d7a76,0xf09c0df01e31e11e,0x3133d09c0df09c0d,0x4b2e14b2e109f19e,0xf4e311e311c7f0e1,0x12e3412df317e38b,0x712df3d5e3189f5e,0x8ca8c4b003d591df,0xb3dfa1e17f1dfa00,0xfacc3df4b5ca9e3b,0xba004b4b005c4b90,0x34b1104b2e3e6f34,0xfa4b04b04b04b01e,0xdf6e3cf1dfa1e109,0xf4ba1e3ff1df3df1,0xb4b31fa432dfa12d,0x1fe360f0e38bf34,0xe38cf0e3b3f0e34b,0x31a1f14b14b1acf1,0x3df0e4b44f2e4b5e,0xdf4b60f4b1c0e368,0x1e4b0e34b334bd12,0xb3cf4baf1df4b6af,0xdf6e4b334b4b60f4,0x5fbf1df60f60f112,0xe3ef1dfb5f3b5f3b,0xb5f4b05fe12df4b0,0xc12dfb5fb5f339af,0xb62f60f4b60f4b4b,0xe4b34b34b34b34b4,0x2f402f5af3c1df1,0xaf8cf783dff02df4,0x4df422df5b2b12f9,0x5b2b1c1dffb1dfc0,0xf1ddb1dbdb1d191d,0xb7d0e3614df9622d,0x2fc5fc24df822dfa,0xf2b02f3388fab7d3,0xf1d111d2b8f1df02,0xd02f8c1df02fe02d,0x132b32b7dd1f02f7,0x9af8cf31d13412df,0xe3c9f37d002df1e3,0xf2b6bf2b722df2b1,0x1522df1d7d2b922d,0x2df7d11d11d1d11d,0xcb4b1bf9b7d9cfa2,0xdfacf883df4bcb9b,0xb1db199b1e1fcc12,0x3c9b3c4b5b9b99bd,0x9b74b0b9b0e15b4b,0xb0f4b117af0b4b7,0xb111d4b4b09b4b9b,0x9fb0f2e4b9b9b3e4,0xb1bd1e1311d9b310,0x8af1e1c12dfacf14,0xbbc4b4b9b196f14b,0x4b0e12b9b34b39b2,0x9b36fdc532df9b4b,0x522df311df1d1d4b,0x4b9b4b111d11d4b1,0x4b9b9b4b1dc14b11,0x4b7c1dfa9b4b9b3e,0x2dfa983df4bcbacb,0x94badb0e1bb3dfd1,0xa3c4b9a1d14b0e19,0x7a74bcba0e194b3c,0xa4ba02ca11acb4b,0x9b9b3e4b112c4b4b,0x1311da3109fa2e4b,0xfa1a1a11d11512df,0x1a1a202df1e1d12d,0xba34b3a2bbc4b4ba,0xa4b4b11313a1d9b2,0xd1d4ba25fdc632df,0x1d4b1622df411df1,0x14b14b9b4b19b1d1,0xb9b3e4b9b9b4b1dc,0xe4b60c60c4b4b9b4,0xe4b3d4b74bcc3df1,0xe51b4b1e51b4b70,0xb2e4b664b57d0e4b,0xc0c4b0c4b0c550ca,0x50c0c4b0c4b0c550,0xc054b500c4b0c54b,0x4b2e5dc5612df4b0,0x5e7f554b54b1e54b,0x2df4b3531f5354b5,0x150e4b554e4b5582,0xb3e54b54b14b25f5,0x4b54b54b352b5352,0xb4b4b534b4b5351e,0xc0e4b7b47b47b4b7,0xb79b0b7b0b9b77b5,0xe56b4bab5ab56b7,0xb4b4b65664b5ab7b,0x53635abab4b7baba,0xc557babab37b664b,0xb0c557b0c7b9b7b0,0xb054b507b0c552e7,0x4b2e59b5712df4b7,0xb222df2e54b1e54b,0x34b354b535322df4,0xb9b9b4b55a22df4b,0x9bd6f554b4b9b7b7,0xb19b4b515e22df9b,0x352b5352b3e57b54,0xb4b7b4b7b4b50e4b,0x342df133114b4b54,0x7b33119191cc2df1,0x31e127bfb7bfb7b2,0x17b2df1d32df1313,0xb837b3cb2b7b19bf,0x4cb67b6cb47b0e12,0xe1db1db3e157f11,0x14b0e15b0e13c15b,0xb0e1710b1a52df0e,0xb87b87b2e1cb2e10,0x13af6e1cb7bcb2e7,0x84b7b7b86e19bfce,0xfc17b4c7bcbcb8cb,0x1088b4b8b4b08fc1,0xb2b81dcf0e13130e,0xb8b4b0e12b834b34,0x7fcb1e18b4b54b54,0xe1452df352df1e15,0xe13c15b0e1db1db3,0xb0e1710b1fc115b0,0x84b2e85e1542df10,0x8e14bbe14b84b84b,0x84b84b84b86e1dcf,11851]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 32 [0x4af9820534109f98,0x534187df98205341,0x1f982053471f9820,0x3dcd41f9820534ea,0x1f98205841f97205,0x205341f9824b0534,0x852d205341f9836d,0x4133d769205341f9,0xc72053841ac82053,0x2036417b7205341a,0x3418972053841898,0x1d972036415b7205,0xa72053712a720364,0x538412a82036412,0x18a8692053412a82,0x72053418a7205347,0x34197d820534155e,0x720534716b869205,0x34714972053416b,0x3109aa7203414962,517]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 846) (nx := stop_x_8) (decHints stop_P 3201 [0xdf8b552df7b2297b,0xa42df7b98b97b463,0x27bfb7bfb7b27b22,0x133152df16f1df7b,0x443dfe42dfd42df3,0xb20ff42dfcb543df,0xb0e12b837b3cb2b7,0xb80e14cb67b6cb47,0x7b98db1db197bcbc,0xdf7b5b83c7b3c85b,0x2df7b4b7b4b7b942,0xdf7052df4c0b7b74,0xb0b842dfcb77be52,0xb8117bcb80e1cb10,0xdf7b57f7b7b87b87,0x5f7b57fcb7b7b9c1,0xfb42df18181e1cbd,0x1cb542df17b1c42d,0xfcb101f8101f814c,0x1cb1cb01f1e1f42d,0xbcbcb8cb84b7b7b8,0x8c0df4b4b7b7b4c7,0x7b27bfb7bfb7b27b,0xcb873df4b07b084b,0x847b4cb3b7b20f4b,0xb67b6cb47b887b3b,0x8942df7b4b4b7b4c,0xb7bdb897b4b817b1,0xb83c7b3c85b7b98d,0x7b74c0b7bcbcb7b5,0x7b87b87b87b0bcb7,0xb7b4bcb7b87b87b8,0x5e8cb7bcb7bcb7b4,0x1f884c8cb87b7b4b,0xb0e87b4bcb84b88b,0xb84b7b7b88cb8cb4,0xcb997b4c7bcbcb8c,0xe904e9cb92299fb,0x981e92923e9583df,0xdf7b0e9cb0e9cb0e,0xdb0e9cb817b18a42,0xb7b5b2e95b0e9db9,0xb7bcb7bdb7bdb7b4,0xe987b87b0bcb1e70,0x77b7b4b7bcb7b7b9,0x7cb87b7b4b5e9cb7,0x7b77cb9e94b9e987,0xe104b8c4b8c4b04b,0xfc6d31317f1df4b1,0x34b2b4bfc652dfbb,0x4b5c4b0e12b4b34b,0xbb5c4bd0f4bdc3df,0xdf142dfcb4b942df,0x42dfb42dfcb4b242,0xde4b11bb4b3af11c,0x5bbb9bbdb1db19bb,0xb3c4b3c3c511df4b,0xb4b0e15b5b442dfb,0xe10b4b7bb7752df0,0xb110e4b0e14b1bb1,0x1fc4b1fcbb142f14,0xb14bfc1e1652dfbb,0xf0e971f0e99e4b1b,0x190e11e930e1583d,0xe93e3df0e90e19e9,0xdfcbcba42df6d7c0,0x42dfcbcb042dff32,0x9cbd32df11e42dfd,0x7cbcb4bcb4b2e911,0xb0e9db1db12e9cb7,0x6d5b5b1e93c93c95,0x70bcb11db1db4bfc,0xe91990e1910bcb1e,0x9171cb10e4b16d10,0x1919fc1e19919919,0xe98b0e9cb77cb5e9,0xc190e13311919100,0xe12b939392b9191f,0x152df18b0e950e90,0x1e1cb2e1252df2e1,0xe1cb778cb8cb81e9,0x1db1db5e14b2e19a,0xb1fc15b190e15b0e,0xb170e10b0e1db1d,0xcb77cb5e96e194e1,0xb995b5b1c0edb5e9,0x2df0b990b0edb5b5,0x995b1e9cb9bfcbf4,0xb770bcb4bcb4b5b,0x4b652df5b995b1e9,0xb995b0b770bdcf4b,0x5b95b0b990b0edb5,0x7b0b770b0b5b95b9,0x31e107b8b7b8b7b0,0x14b16e3df14b1313,0x1e12b837b34b2b7b,0xdb13311db3db1919,0xb4b57b54b8b7bdb1,0xb11e7b87b87b5e18,0xe14b7b4b7bcb2e14,0xb195e14b00fe14b7,0xb7b81e1db1db0e1d,0xb83c15b0e15b14b7,0x7b4b7b4b14b14b84,0x6960e90b170e10b1,0xb3e3df0e950e9cb9,0xb60b95e0b5e90b90,0x1e91e0b1ecbab2e0,0xcb70e0b70b0b1ecb,0x1e4b1e91e0bcb2e7,0xe0b10e717cb71e0b,0xe9db0e0bdbbe0b94,0xe95b90e0b90b0b1,0xbdb3e0b70b0b995b,0x47470790b0bdb0e0,0xb0b70b113130e107,0xe0b2b6bab7ab72b6,0x3119191ab2e0bab1,0x1e1d54df17133113,0xcb8cb86b776b1e0b,0xb2e14c10e0b70b0b,0xe0b11e0b5e11e0bc,0x6bdb0e0bdb9e0b79,0x5b0e15b11e0b76b7,0x2e1c52df11e0b3c1,0x4c74740e710b0b4b,0xb70b5e3df75750e7,0xb6b6bab7ab76b6b0,0xb1e0b60b70bab1e0,0xbdb0babab0b0baba,0xb7bdbabdb2e0bdb0,0xb6b776b1e0bcb7bc,0xbcb2e74c71e0b1e7,0xb7b7b4b6b776b1e0,0xe717952df71e0b4,0xdb0b97ae0b74e0b1,0x76b76bdb0bdb0e0b,0x75b6b3c75b6b1e0b,0xb62074e0b71e0b3c,0x33ab3ab0e320fb6f,0x39e62dfdb1db194b,0xe6ab4b2e31c31c0e,0x1e361601e3ab4b1,0x62df01fe32e60060,0x64b14b1d62df1e3c,0xb0e94b1e64b5e316,0xb9cb819b18072df9,0xb0e9db9db0e9fb9c,0x9bcb9bdb9b5b2e95,0xf7cb70b9bdb9b20f,0xf80b0bcbcb77144d,0xcb92929cb0e8372d,0xbcb9b9b472df8be9,0x72df900e9cb1e78c,0xcb89b9b572df7e92,0xe981e92923e9877,0x9672df0e9cb0e9cb,0xe29b77cbde900f4e,0x92fb2fb0e2023233,0x2db25b21c21c25b2,0xdf622ab2db2fb2fb,0xe202e2abab1e2664,0xe220f2220f6e292,0xe200f25e01e29009,0x4ccb5e2898989891,0x2b172df20e5bcb4c,0x5b5b45bca3df0323,0xf21c5bdb5bdb5b1c,0xbeaf2524df1b872d,0xf72df1bab4c14df1,0xf4e5f2634dfd24df,0x24972df2ababe72d,0xdf26e5b40e5bc1f4,0xf4c1f44c1f424a72,0x1e5bb72df2e5b467,0xb42b8f1df2bc72df,0xe5b082df6e5b41b2,0x41b1b45e5bd72df1,0xfcb9bcbcb072df9b,0x30e10e9173df982d,0x2e95b0e9db1db199,0xbdb9b1d9b11db15b,0x1782df0bcb1e70b9,0x9272df9a5f0e9cb1,0x9b9bb82df2e9110e,0x991e11e9cb77cbcb,0x2df07f191990e191,0xe71cb582df19b109,0x592df0e90e18e910,0x991292df0e93d0e9,0xe9191911991d1191,0xa5f2f62df9b77cb5,0x2e92a82dffba5ffb,0xc1c3c5b0e9db1db1,0x1d31d31db15b91c3,0x694f6492dfab3ddb,0x19a5f11882dfab3d,0xa5fc82df93c3c991,0x84fa5f3da5fac1df,0x2df13c1990e1913d,0x682df11d1192dff8,0x91d4f77f792df13d,0x1d91392df611df1d,0xc93c9191919191d1,0xcf692df3d3c93c93,0x42b42b172df2b3d6,0x31c1c2e30e5b2b2b,0x2b1c5bdbdb5b5bdb,0x2b1c1df0e2ba92df,0xbab2b92f0e2bab0e,0x5e5b2b2b33b92df2,0x6b590df3b590df3b,0x1e35b5b6b3b590df,0x5b3c92df5b2b5b5b,0x32b3d92df2b5b35b,0xb1e3b9f2b2b32b2b,0x92df1e5b0a2df3e5,0x91dff92df6b5e5be,0x72f872df772df6b9,0xf763df4a2df472f4,0xf32b32ba92df892d,0xda2df5b493df6a2d,0xb5b1c1cfa0df5b5b,0xe5b1c5bdbdb5b5bd,0xfe24dfba2dfab6b0,0x2b3a2dfab6b22fa4,0x2f5a2df5e5b72f2b,0x3f72f6b72fbc1df7,0x1e5b7a2df2e5b6b2,0x2b6b2b6bf2b8a2df,0x5bda2df3e5b2b55f,0x6e5baa2df9a2df6e,0x8c336bbcfca2df6b,0x30e3df7e3bd3df33,0xc110fb8c0fb8c04e,0x8c08c08c08c01e38,0xf2e30b2df112b2df,0x3f5b2df6c0e31b2d,0xb2df1e33b2df36c7,0x5e31f9f16c13af14,0xdf336cccf6b2df6c,0x1e35b0e32b3e3890,0x3104df133db3dbdb,0x3304df0e3624df0e,0x2e3ab0e3f24df3ab,0x2e42424242424234,0x8e33b2df5e32b1e3,0x9b2df142b2b41e2b,0x1dfab2df441141e1,0x113131e120f114c9,0x113131d44df934df,0x90e1db1dbdb1e199,0xdf0e15b0e13c15b1,0x710b1404df0e1e34,0xbcb281cb2e10b0e1,0x8cb2e81e1fbcb28f,0x30e130e1cb8cb8cb,0x819bf6e14b2df6e1,0xcb0e12b83cb3cb2b,0xdfbd114cb6cb6cb4,0x8bd83e19bf6e19b2,0xcb4c4ccbcb8cb8bd,0x4750b50b0e51e454,0xe54b0e544ab4ab0e,0x36ab2e4ab4604df0,0x704df6563632e636,0xb0e4fb42605fe454,0x6b2df51e41e5fb4f,0x368b2df6561e41e5,0xc1e4ab2df43630e6,0x6461e4290df7b7b4,0xe438e412e6cb2df,0xfb8c2e064e461e43,0x12e033003044f0e0,0x30302b00b3df010,0xdf0e030e08c0302b,0xc1e020205c0e0ec3,0x8c7e02c2df0e08c8,0xf1df1e08c008c6e0,0xdf2c1e83c2df2c0a,0xc2df020221e0fb2,0x2df6c2c0e01c2df0,0x6c6c56f2cac2df6c,0x4c2df4e0af1df9e0,0xc8142df85c2df1e0,0x7c2df6c5e080af86,0x202fb2fb3e26c98f,0x21c25b292db2db0e,0x232fb2fb2325b21c,0x2e202e2ab0e262ab,0xe00e28c228c6e28c,0x1e28c2df25e01e21,0xf86c8242df89c2df,0x1dfbc2df6c5e28bb,0x2fb2fb2db1e26ce9,0x25b232fb2fb232db,0xe54df0e25b21c21c,0xe262ab2204df0e2,0x1e19e212e212e2ab,0xe25e11e2125e11e2,0x54540e5cb4c4ccb5,0xab56b6b0b51e0b0c,0xf0e54b0e56b6bab5,0x35ab2e0bab0bef3d,0x3df0e53635665535,0xc6b556b1e0b1e5ff,0xe5051e0b8b0c8b0,0xb556b2e0b50b8b50,0x30e530e51e0b1e56,0x6bdb0e0bdb01fe0b,0x6b355b6b1e0b56b5,0x2c54e0b51e0b355b,0xadb0e10a8c2c8ca0,0x2dfafca31317f1df,0x2df2bdc2dfbbfc6d,0x2ba339e0dfbb3aec,0xfa5cbb3afcbb1131,0x2dfa5ca82fbbfc3d,0xcbafb2df2ccb2c2d,0x2ca0b2df113d2dfa,0xcbb2c0b0df2c2c11,0xa0df2cbb2c1a0df2,0xcf1dfbf1dfa7c2c1,0xfc1fc0e1996d2dfa,0x3ca3c3c9e0dfbb9a,0xfcba0e1991d2dfbb,0xd2df1cb7c7a79d2d,0xd2df0e1a1a1fc117,0xcbb1a1a11bf1dfab,0xb18d2dfbb1fcbb1f,0xdf2ebb1bb1bbfc1b,0xd2dfbb0b0dfbb0b0,0x929fb9fb9297cbba,0xb5b2e9fc9db1db19,0x1315b91c1c991c95,0xb96969ab939db9db,0x2e9119cb114d2dfa,0xcbcbcc1dfcb5d2df,0xc19191fc1191cb77,0x199171cb1cf1df1f,0xe91919fc19199199,0x2df2bcd2bcb77cb5,0xf2b2b332b1c0e32e,0x3ba3df2d2b2dec2d,0xc2b9e2df2b12f2b3,0xfcdcded2dfdd2df5,0x2dfcdcd1c2df0c2d,0xcd1b2df330e2dffd,0x4e2dfcd2d2d3e2df,0xb4fcd5ccddc1dfcd,0xf1dfef1dfdf1df5c,0xf5b2d5b2d96e2dff,0xe2df6b5c0e391d2d,0x6b5c93f83fde2dfa,0xce2df0e32d37e2df,0xf35c33ef1dfdf1df,0xd442df2d8e2df3c3,0xe2df5c5cf5f2d5c2,0x4e5b332e5b5ccafb,0xbcd331e2df3e5b33,0xdec1dfcd5e2df1e5,0x35b35b6b87fcd6bc,0x18f36b3ff1df312f,0xb2afee2df6b5e5b3,0xe3fb3fbfb0e30336,0xf001e301104e38c9,0xf001e30117e08f2d,0xe2df30e0f0f2e0f0,0x1542df10f2df1e3f,0xb0c0c8b5e310c18b,8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 32 [0x3841aa8203641aa7,0xd869205341aa8205,0x4180d769205341d2,0xd7205341e1d72053,0x414a16d820534177,0xd820534116d72053,0x41f0d72053411cf0,0x2053410902d82053,0x1096a820534102d7,0xb72053416a720534,0x534165e70534109e,0x1cb72053471cb820,0x20534b9109820534,0x3710972053471098,0x1098203641097205,0xc905341098205384,0x1098392053410982,0x9053410976920534,0x5341a62053411a73,0x85e720534175e720,2118465]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 846) (nx := stop_x_8) (decHints stop_P 3073 [0xfd53df1e3c1f41e3,0xe35b0e32b3e3f53d,0xaa3df133db3dbdb1,0xe3034df3ab312f33,0x1e2b1e3fe2df3ab0,0xe2f0e2f0e2f01e1,0x3002dfae32b1e3fd,0xd5e12f2df15e2b4e,0xcb1e1fddaf3f2dff,0x63dfe53df1e120f,0xdb31dbdb113131e1,0xdb1dbdb1e19911db,0x15b0e13c15b190e1,0xdf10b0e1710b1fc1,0xb088b78f081e10f2,0x8bb878f2e81e18bb,0xdf113130e19d878f,0x8afbe131682df582,0x3bb3bb2b81dcf2e1,0x54f2df8bbb0e12b8,0x2f2dfbd118b9d5bb,0x8bb8bb83e1dcf6e1,0x9dbb5f2dfbbbd8bd,0x263df0c5545441e5,0xab56b5750b50b3e5,0x565ab55c556b5ab5,0xc1e50c55c0e5ab56,0xc8b0c1e58b0c8b0,0xbe58b500e502e58b,0x3f2df530e534e54b,0xd59d4b4b5f2df1e5,0x510e5157f2df2e5f,0xe5fd5352b5352b6e,0x65646441e61e58b3,0xb50b0e50e6b53df,0x6b1bab5ab56b1b75,0xe6ab65c5ab5ab0e5,0x1e50cfe65c656ab2,0x54e654b1e51b551b,0xe59f2df1b1e63636,0xf2e6fd69d74b71b0,0xe651b51b12e6af2d,0xb3e6fd630e6362b2,0x1fb1fbfb11211e68,0xb13131db1a23df21,0xc15b131db1db131d,0x161ab19115b11c11,0xdf893c3c95e1ab16,0x8490df8490df8490,0x3df711df02fe19d,0x3c93c93c93c9ce11,0x229d2a1df203df9d,0xb0db0902e2fb0fb0,0x5b01c21c25b090d,0x6060ab0fb03030fb,0x2e20202022022ab0,0x223e020200211f0,0x22403df6e0303df0,0x9f84b84b8503df00,0xb21e4b2020202086,0xfb90e2db2fb0fb1d,0x21c25b9fb9db1db1,0xbf0e0703df05b91c,0x122ab06060ab0e00,0x811df02e29212022,0x22990e1910202002,0x2911df9101010101,0x9292919191919102,0xb3a1df803dfeb292,0x22fb2fb0e2db282e,0xe8fb8224243e25e0,0xe248686848fb84b0,0xe200e200e2fc1df0,0xcb0e270e2cbbe282,0xe01e21e05e24bde2,0xb5e25e84b81e2825,0x2fb9fb922cb4c4cc,0xe2563df93930e92,0x9fb95b91c21c25b9,0x96969ab9fb9db9db,0xb2e29229220202ab,0xb272cbfc1df257fc,0x4b0903df9222e9c,0x9b1f4e92299070cb,0x2cb77cb29292922e,0xfbeb2db28c0df2eb,0x10e0dbdb22fb2fb,0x2fb9db9db9fb9001,0xbeb0e25b242425b,0xe203e20beb6eb6eb,0x2eb4e2ebae292200,0x6e2eb8e293e2eb0e,0xe91e2925e01e21e9,0xdfebdb21eeb5e27,0xdbac0df2fbebfb18,0x3df3030703dfebdb,0xebdbebfb9b23dfa0,0xb91c21c25b9fb9db,0xeb6eb6ebabeb0e25,0xeb3e292eb20202ab,0xb2eb0d1df22180df,0x3df92299eb09eb2e,0xd3f0eb0402df0b0,0xe9ac0df22ac0df9,0x2929eb9eb9eb99eb,0x4a1dfc03dfeb2929,0x2fb2fb232db212eb,0x233e2fb03131fb03,0xa488a8b88a8b8223,0xce212e202e24a686,0x213df71e28b0e28b,0xde2122f03df8b1e2,0x1011010e28b2e28b,0x100101013df01e2,0xe2181818181e2821,0x932fb9fb1321e8b5,0xb90e2fb9db1db1fb,0x4df0e95b91c21c25,0x969ab9663df0e9f5,0xe29221220212ab96,0x8b1d1df2990df8b2,0x229101f11918b272,0x18b1502df1113df1,0x1919191919229917,0xb28b778b29292929,0xb2fbfb8b23247f28,0x30fbfb8b03322f,0x7b1817b8b8bfb033,0x8b2e23230e2c23df,0xe202e247b68b67b4,0x5e28bae28b0e28b0,0x13df8b1e2223df8b,0xe28b4e28bce20226,0xdf813df001e21e00,0xf1e2a13df26e0913,0x288b88b87b7bb13d,0xf8b327b8b7b8b5e,0xb33c13df2fb8bfbf,0xdf98bfb8b3030fb8,0xb9713dfdb8bdba70,0xe25b8b1c21c25b8,0x2ab8b68b68bab8b,0xf0f8b3e28b28b202,0xf8b28b28b2d1df22,0xf02200a70df0d13d,0xf602df0f13dfe13d,0x480df08b08b0702d,0x80df480df22023df,0x742dfa70df123df4,0xdf8b0c0c8ba70df,0xb28b28b2480df248,0x4b70df2448b0c0c8,0xb20b0e21e4207fe,0x44ab4ab0e4f03df2,0x613df0e2723df0e2,0x1e41e042be421e4,0xe4523df41e0423df,0x1e48842df8623df1,0x1c21c25b292202e2,0xdf0e2064df0e25b2,0xe2764df622ab2923,0x4e2170dfbe2abab1,0x92101010101e21e1,0xcb5e2191919191e2,0xdf0e0fb8c2e0cb77,0x313df01010e0303,0x13df2b003033002b,0x1e0f13dfe13df005,0xc5c1e07d3df0d3df,0xfe020208c8c005,0xad23dfa06af5e08c,0x20221e02d2dfa8a8,0xa0e0ed2df0dd2df0,0xcbfa333dff23df6c,0x3df4e06af9e06c6c,0xbbabbabbabb1e0e2,0x26cbb033dfbb5e0a,0x5b292db2db0e202e,0x25b5b221c21c1c22,0x2864df622ab2f0f2,0xe04e28cbe2abab1e,0x1e2133df25e01e21,0xf86c8942df8233df,0x1df433df6c5e28c4,0xdbfb121210e36c5a,0x3fb1fb1dbdb21fb,0x39101db1dbdb1e13,0x3df0e06a3df0e05e,0x1e08a3df7000b0d1,0x2121fb1fb1210b0b,0xf001e31e103e3fb1,0x30e0170df2e0170d,0x1df0e1733df19e31,0x11e341616140e16f,0x3df316e3833df4e3,0x8b5e310c5e12e393,0xfb020200e38b0c0c,0x3fb8cfb02020fb8c,0x5e3113df01e10030,0x1e0ad3df9c3df1e0,0x3df1e0f13dfe13df,0x205c5c1e08d3df1d,0xe3fb02020fb8cfb0,0x2e08c001e3011005,0x733dfa3e6f30e08c,0xd2df6e34d2dfa1e1,0xa60c4a0e31e2df3f,0x80f0e3833df348b6,0x3f0e36c2e3e6fbe3,0x33df1e3a33df0e3e,0xe310c18b1b42df1b,0xb8c00e38b0c0c8b5,0xf0fb8c44f0fb8cf,0x33df00330013df08,0xf44f01e3df343dfe,0xff33df0913df813d,0xb8c0423df6c0243d,0x8c0fb8c2c2df08cf,0x2bf08c8c003308c0,0x3df8c43f08c8c08c,0x27f3d2df80f80f63,0xe30e2df27f327f3,0xf27f6c66f043df6c,0x33df27f27f33c33d,0xf6c80fc42df80fd,0x6c327f327f6ce4f8,0x6a1df143df6c36c3,0x4df3b5b20e40e36c,0xb1925b2b172df2d1,0x43df133df298db2d,0xfa13df5af2724df8,0x43dfa43dfab4023d,0x481f2734df134dfd,0x440e343abab523df,0x42424972df2c1f42,0x1f0e44d1df2c1f42,0x2b853df32b4d2f4c,0x1f13933df13b92df,0x88f3c33dfa33df30,0x2b1e3d9f34fe2df3,0x3df43a2df2b943df,0x1f1743df01f42bb4,0x43df4401f1401f10,0x928cbcb80e14fafc,0x8e44dfa34df8b0d2,0x198998bcb2072df2,0x3c83c85b898db1db,0xdfe43df233df85b8,0x23dfb13df1bf8f34,0x44df7f43df4c0b81,0xb10b0b623dfcb782,0x20ffbcb28cb80e1c,0x18fbcb2372df28fb,0xb5d1df820fcb3e81,0xfcbcb53f820fcb8c,0x882df782df31733d,0xdfb33df18181e131,0x1cb0f2df17af1d33,0x2b857ff42dfcb14c,0xb4cb0e12b83cb3cb,0x11df01f84cb6cb6c,0x101f101f81743dfa,0x1cb11f42dfcb01f1,0xbcb8cb8bd8bd81cb,0x8b0e202e2cb4c4cc,0xf8b228bee28b0e2,0x8b1e2164df8b1e2f,0x3e28bce2022723df,0x2fb23232fb8bfb23,0xdf001e21e00e28b2,0xb8bfb3e0343dfe33,0xdf21e03030fb030f,0x87b7be43df1e2843,0x188b7b17b153df8b,0xe230e234e288b88b,0xb67b48b7b8b7b8b4,0x28b0e21e42447b68,0x8b0e28b0e25e470e,0x421e4ab4e42422e4,0x420e4b70df3e42be,0xfb43234fb4fb430e,0x41e0f33df01e41e0,0x4fb434fb0e46460e,0x84c84c1e4a43df43,0xe6353df6446460e4,0x6460e430e43ce412,0x662df2e6653df644,0xb0b8b77b1e454244,0x44ab4ab0e478b0b7,0xb4b7b0c7b433df7b,0xbab1e46464ab40c7,0xf68b62622e62626a,0x6d1dfbe451e4823d,0xcfb42644fb4fb7e4,0x5143df0c1e450c50,0x43df60c61e40c57b,0x4c43df43630e6366,0x461e417f7b7b4c1e,0xe438e412e6553df6,0xe40e264e461e430,0x22213df0e2abf0e2,0xdf0e2164df2e21e4,0x24422044ab0e4223,0x2422b70df422e424,0x24421e0422b70df4,0x3df24462e0243df0,0x52df8f43df2244d4,0x424242866453df80,0xe3762df66753df42,0xdb2db0e2fb2e3fb1,0xb0e2331c31c0e392,0xdf622ab2f0f2fb2f,0xe25e3abab1e2964,0xf0f0e25e3f0f0e21,0xf0e2f0f0e2f0f0e2,0x3df1e3d53dfee3f0,0x310c18b1352df1e5,0x2121e38b0c0c8b5e,0x3df2f0f21e3e03df,0xf2363df163df2c1,0xe3f53dfee3323df7,0x70f1452df1063df1,0x263df70f5e31a6f1,0xb3db3fb1e370fa8f,0xe392fb2fb0e2fb3d,0x264df0e2331c31c0,0xdf622ab2413df0e2,0x2e23e3abab1e2a64,0xdf2e2990df223e39,0x91e301fee30e2990,0xc0c8b5e31919191,0x5b2922023233e28b,0x180df225b21c21c2,0x20fbe2ab0e262ab2,0xe2925e01e21e94e2,0xcb77cb5e25e91]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 32 [0x3411c820534711c8,0xd2053411c8254d05,0x4a8692053411c843,0x534714a820534b91,0x414a82036414a720,0x1d2053414a820538,0x87d7692053414a86,0x205341c0d7205341,0x41ecd720534162d7,0xd7205341fcd72053,0x53411dd72053410d,0xe917205347e91820,0x6205347b91820534,0x20534b9182064b91,0x4717205342dd1769,0x7182053847182036,0x920534718a920534,0x34ea1724b0537176,0xc17205348c17205,0x205341b1720534]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 846) (nx := stop_x_8) (decHints stop_P 3169 [0xdf1b3df0020200e1,0xdf603df002020804,0xb08c1e0313100703,0xac3df0e02b030302,0x2d3df0e0b03df0e0,0x20fb8cfb0205c0e0,0xe101001100fb020,0x192c03cf5e08c5e0,0x44005b092cdb1db,0x2c0e15b5b3e2df04,0x10b7c62c6863df0b,0x113cf000e10101e,0x1bb1bb1001fc0101,0x963dfbb5e01bb1bb,0x292200e203e27cbb,0xe2180dfeb22ebee,0xeb8e293e2eb0e2eb,0x2db2fbebfb2db3e2,0xe01e21e91e2fb2db,0xe91e2921e010e014,0x21e9db9fb9db9fb4,0xeb4e2425b2425b2e,0x1e0beb6eb6eb0b2e,0x5e40b40b00e200e2,0xb22e0beb0e2eb0e2,0x43e0b1e4ab2e0b20,0xbdb0b0b41e0b426e,0x41e0bfb0bdb0bfb0,0x60e0b60b0b1e01e,0xbdb0bfbee0b12e6,0xb41e0b1e4db0bfb,0xb61e0b445b0e45b4,0xb20b0bcb2e6cb60,0x803dfeb575eb770e,0x744ab4ab0e40b40b,0xbc03dfeb774beb7,0x22e62626ab2e0bab,0xb1e4d03df6eb626,0xe41e0b43bf6e43e,0xdf1e41e0bfb0e4fb,0xdf61e0b0c7b7b963,0xbdb01fe0b12e6b63,0x45b41e0b1e4db0e0,0x64e0b61e0b445b0e,0x212011002921e0,0xdb090e03030e099,0x5b030305b090db,0xb0200b0e0700b0cb,0xe0170dfbe0fb020f,0x473df8004044e086,0x48686840e84b0e8,0x2e0573df08ce081e,0x4c4ccb5e08a2f5e8,0x20fb3fb02021e0cb,0x30331e0fb8cfb033,0xf01010e0303df0e0,0x2b030302b0903d,0x5c0e03d3df0e08c,0xfb02020fb8cfb02,0x73df2c04b6e08cde,0x441e05d2df2c1e84,0xe05e2df04e2df040,0x44b62c6773df44b0,0x1e0673df4e04b9e0,0xb5e08bb84b84b8bb,0xdfe8f26c0e4b6c4,0x3df03230133df2a9,0x2df2e14df3b5b240,0x98db2db8925b3b87,0x2234dfc73dfab1e4,0x2c1f424242ab421f,0x2c1f0e42424a72df,0x3df803b03b3e4e8f,0xdf0673df0b1f8057,0xdf3b1e4f3f040e02,0xd73df45a2df3bb73,0x8b1f8a73dfb1f43b,0xfe73df44b1f84b1f,0x233df820fd8f84ec,0x4b2928503df81818,0xfbcbdbdb28fbdbfb,0x8db8dbdb4b898fb9,0x5b83c83c85b8994b,0xbcb7874c0b80ecb,0xf28fb20ffbcb22e8,0xcbcb5e8fbcb2472d,0xb8cb8cbcbd8f820f,0xfb82df08473dfcbc,0xb84b8bb5e808c82d,0xcb3b84b4bcb84c8c,0x6cb4cb0e83b84cb4,0xfb11dfb1f84cb6cb,0xb88b1f8b1f88a73d,0x4b88cb8cb884bcb4,0xb4c4ccbcb8cb84b8,0xe200e21f1df424c,0x242de470e24b0e20,0xe4fb8e42de4ab2e4,0x46441e01e41e0fb0,0xe4c73df402e6060e,0x3df6461e484c84c1,0xfb44604fe482e618,0xf7b44b421e4fb0e4,0x7b4b4b57b50c433d,0xb0e474c0b7b0b4b7,0xe4ab2e4ab3e4ab4a,0xcfb0e4fb6e44b02f,0xb4b1e40c680df0c4,0xe6973df61e40c7b7,0xb7b4c1e4e73df402,0xe6283df6461e44b7,0x33e264e4602fe482,0xb292fb2fb0e20232,0xdb2fb25b21c21c25,0xab0e262ab2fb2db2,0x94e257f5e296e2,0x891e2b1f25e01e29,0xb4c4ccb5e2898989,0xdb0e202fb2fb3e2c,0xb21c21c25b292db2,0x62ab2fb23232fb25,0x211f7e202e2ab0e2,0x83df01e21e011f5e,0x3df1e2783df25e06,0x5e2808f84b84b888,0xe2fb2e3fb1e31e4b,0x1c31c0e392db2db0,0xb2fb0e247f2fb233,0xe31e23e3ab0e262a,0x30e247f2e247f221,0x3b83df6e3a83df6e,0xc18b14b1c83df1e,0x24248b0c0c8b5e31,0x2db2db0e2623230e,0xab45b41c41c45b46,0xf424fb4ab4fb4fb4,0x6e422e424fb1e437,0x2e41e01e41e09e42,0xe484c84c1e4f83df,0x2ab4fb4fb4ab442e,0x41c45b462db2db0e,0xfb460e260e25b41c,0x6e422e424fb43434,0x2e41e01e41e07e42,0xe484c84c1e4093df,0x2fb3ab3ab3fb1e3d,0xc31c0e362db2db0e,0x24fb460e260e2331,0xe43e3fb1e4b70df4,0xdfee36e421e41e31,0x31e414c14c1e3193,0x2623230e2422e45e,0x41c45b462db2db0e,0xb4ab4ab4fb45b41c,0xae421e4fb2e4fb4f,0x2e41e01e41e04e42,0xe484c84c1e4293df,0xdfa8ca02c8c2c0ad,0xba3c2df2ccb2cd23,0xca2b2df11633dfac,0xf2cbbacac2c2c112,0xc2a0df2cbb2c2a0d,0xdfd82dfadb0e17c2,0xfc6d2dfa192dff82,0xac3a333b0dfac2ba,0xa1e1003df2bff2df,0x79fa4d3df693df5c,0xfc109f112dfa5c7c,0xc9a996d2dfa11fc1,0xfac3ca3c3c3b0dfa,0x93dfcba0e1996e2d,0xe1a1a1e1cb7c7a77,0x1a11112dfa993df0,0x593df3b0dffcbb1a,0xbb1bb1bbfc1fcac1,0xacbbacbbacbb1bb1,0x97cbb893dfbbacbb,0x11733dffb929fb92,0xfcb473df2e9119cb,0xe91d99cb77cbcb95,0x5b991c91c1c995b1,0x1ab96969ab90e15b,0x1cb109f1fc19191e,0x991991a93df0e917,0xcb77cb5e91919191,0xa00cb2c008c2e101,0xe31e11e3833df3cb,0x2b0df0bb02b0df01,0x11db1db19fc117c0,0xe313db1db197f1df,0xc2e17f1df2e1fc19,0xe138bf3111cf0e15,0x917d2df1db1dbdb1,0xba0e35b37e2df6e3,0x1e30b7c7a7d93df0,0x93df314e38bf7e31,0xbb5e31c6f5e12e3c,0x3df91197cbbe93df,0xe60df5be60df3393,0x60df573df5bb72df,0xe60df0be60df4bfe,0xc31c15b0edb0bf4f,0x103df191a93df931,0x2b9a3df35b0b910b,0x12df3c93df3c92df,0x1a3df5b333f30b34,0x5b2a3df5b7a2df5b,0xe70bfcf3a3df0b0b,0xe0b0c550c474c740,0xb0c4c0c4c6b556b1,0x1e0bcb70575071e0,0xb6bab5ab56b6b0b5,0xb203df0e74b0e76,0x66159797ab2e0bab,0x56b53e0b17176695,0xb5712df5e93df6b5,0xb3575350a3df51e0,0x48fde0b3a3df70b0,0xb56bdb0e0bdb1e0b,0x5b6b355b6b1e0b56,0xb12174e0b71e0b35,0x1e31e11e3fb121f,0x2e3db3cb070cb0cb,0xb191331c31c3e3db,0xab16161ab0e1db1d,0x12e3aa3df3101fe3,0xfcb77cb5e3195e19,0x2df4a0f133dfe23d,0xa33df4a0f8c2df4c,0xba0f3b2df33c33df,0xc11fc2bc72dfa0f2,0xca0f5bfa0f673dff,0xf9af8cf5c63fa0f5,0x4c3df3b3df5b2b74,0xf992dff44df024df,0xc5b5bec2df2ba92d,0x1db1a93df9593dff,0xab5c0e39fcdbdbfc,0x86f76f334df5b3df,0xdf2bcd3df32bab5c,0xe3fc13c93df13d92,0x5c339af8cfdd3df0,0x2b4b3df2b1e30cf3,0x5c2b6b3df2b8a2df,0x1fcfc1fc12b3dffc,0xcba1df7b3df5c1fc,0x2dfcb03f233dfbb5,0xb33dfcbbb9c2df5c,0xb03f4b2df11d33df,0xcbb0572df8c03f0b,0xbbbbdbdbbbb11bb8,0x3f7cbbdd1df03fb,0xb1dc12dfacf7c1af,0xdb11dbdb3bb99fcb,0xdbdbfc19bb3131db,0x5bbb998d2dfbbdb1,0xb3cbb3c3cae0dfbb,0xbbb0e15b5b8e2dfb,0xbb0b7c7bb78b3df0,0x2df07f3ed3df31fc,0xe131192df092dff8,0xcffd3df0e1bd1bb1,0xb1b2f17c11c12dfa,0xb3bb2bbbfc652dfb,0x3df5cbb0e12bbb3b,0x5c7c46fbb5d3df9b,0xb12b3dfae0dffcbb,0x52dfbbfc11fc1fcb,0xbbd2ebb1bb1bb116,0xdf7cbbab3dfbbbdb,0x6c2df60c333dff23,0x5043df0c60cac2df,0xc0c863df0c5b2df5,0xc773df0c550c0c7,0x5280df50c0ced1df,0x8c0c058c500c5c0c,0xf432dfe12dfa12df,0xc79d2df1e7c7793d,0x2df5c555c55c51b5,0x1e5c0e5de2df1bae,0x93dfab2e5c66b6f5,0x12df2e3df4e57c5d,0x45f555c0e5e12dfa,0xdf5c3590f5355c55,0x7c8b3df5c5c555b3,0x1df555c5c7c752df,0x150c3df1c3df5cb8,0xb3e55c55c17c82f5,0xdf555c5c352b5352,0xc5c355c535c5cca1,0x33df033dfb6f5c55,0xcbc2df7c2df40c4,0xc6b2df55143df0c4,0x550c0c7c0c963df0,0xc550c0c4b0c4b0c,0xe4b8c0c058c500c,0xdf0b7c0b7c7893df,0x5abab5c56b5c7ad2,0xee2df6bbe2df5cab,0xfab4b6565ab4b0e5,0x3dffdfddf2dfef2d,0xc4e50e4b4e57c5e9,0x7b3df5c3590f5355,0xc4b4bab3df5c5c55,0xc3df4b59f555c4b7,0xb17cd0f5152c3df3,0x352b5352b3e54b54,0x4b5c4bb8f55c5c4b,0x4b04b0b8f5c55c5c,0xf34b04b01e34b110,0x3df4b04b01e3a83d,0xe2df2e3bd2df1199,0xbcf2df3bf2df1e3c,0xd3df34ba9f2e3df4,0x1e314b1fd3df1e3d,0x4b3b5fae3128f14b,0xe3080df0e4b080df,0xb2dffb71f2533df1,0x43df443dffb71f2e,0x9911971f7b2df115,0x1df71f873df93c3c,0xcb31df71f7c71ffd,0xc5b0e9db1db12e97,0xf91c3c1c1cc11df3,0x1dbfc3fc5b5bcd2d,0x2f64e3dfab7c31db,0x3c1990e191ab7c6c,0xf12df6e3df1fc10e,0xfc91e1f17c1022df,0x3c9191919191fc91,0x5e3df7c3c93c93c9,0xb022fb0227cea1df,0x202e20202022022f,0xdb0900e20028c020,0xb01c21c25b090db0,0x60ab030fb0fb0305,0x2df2e0222e0ab060,0xdf00227e3df3e012,0xebf86c8852df88e3,0x9e3df6c202020208,0xfb625fb620c6cf2f,0xc63d6a63df6560c,0xb594b5e64b64b656,0x1c51c55b595db4bd,0x5ab534b35ab4b5b5,0x3d5f93dfab51e6ab,0x4b5fa3dfea3df2e5,0x3df7d51e651f2df5,0xb4b2f3df7d7d551f,0x554b54b4b664b3d4,0x5fb620c4b664b566,0x2df56643df0cfb62,0x560c67c6b63df68b,0xf5e60e1df6973df6,0xb595db7cdb59b93d,0xab535c5b51c51c55,0xfab51e6ab535ab5c,0x3df55c2e57c50a3d,0xe655322df222dfbf,0xf5c5c557f3df5c51,0x65c7c952df7c9f3d,0x65c566555c55c5c6,1478]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 32 [0x3d41769205341b18,0x720533dd41720535,0x720864162053ec41,0x4b03641720fa3641,0x364172790364172,0x4173a203641752d2,0x5f5d38418692036,0x3841824b05384182,0xcc2053841852d205,0x38b4176920538418,0x417205330d417205,0x53f1d41720534dd,0xdd417205363d4172,0x182053ca41720535,0xda53417692053ca4,0x34172000d5341720,0x172dc0534172ab05,0xc9053417295e0534,0x53417254d0534172,173536]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 846) (nx := stop_x_8) (decHints stop_P 2750 [0x5750ffe640e640e6,0xb5ab56b1b550b50b,0x55ab5ab55c56b1ba,0xb1e53656ab2e6ab6,0xb5ce654b1e51b551,0xc74b71b0e58f3df1,0xc2e6af3df2e65c67,0x652e652e651b51b7,0xf201e31e65c3e65c,0x9fb690df20fb690d,0xdf0690df01e3911,0xdb0e37c0690df069,0x1db19900fe3db0e3,0xf31c31c1c1e399db,0xdfab7c0e35b3fc2d,0x3fc3ab7c6fbf6df3,0xc5e319191991991e,0x1e37c2b1dfef3df7,0x122122fb122fb122,0xb3cb272cb2cb21e3,0xc06fe3fb3db3fb3d,0xb0e190e191331c31,0x104df313ab16161a,0x7cb5e3195e1912e3,0x8c22fb8c221e3cb7,0x228c221e38c212fb,0xe3fb0e38c28c28c,0xdb19004df00fe3fb,0xc31c0e39fa2dfdb1,0xdf6504dfab6c2e31,0xe3304df3ab6c6171,0x16c1a52df1404df1,0x604df6c5e31f81df,0xf61f743df6c3b1df,0x72df61f5b61f9b2d,0x3df9672df61f95bd,0xf0b61f1e1df61fa7,0xdfd04df5b0bb7f61,0xe04dfa93df95be92,0x2b3df9392df292df,0xb2f2df522dff04df,0x1c95b0b06f114df0,0x14df014df5b1c95b,0xf5baa2df9a2df5b5,0xdf0b0edb0b5b214d,0xf6f414df0b0b9314,0x35e5b1e3853df30b,0x580df042e3273df,0x336b0580df0580df,0xf6e39a3df5b3e35b,0x35b2e338f5e3cd3d,0x1c34e5b054df5b5b,0xbdb3db31c3db31c3,0xf14df35e5bd04df5,0xe3ab0e3262df0e3,0xf124df6bab3191df,0x1e11e2b1e36b5b1d,0x3df3380df0380df0,0x51f0380df042e3b8,0x31e2bbe3dd3df9e3,0x1f04df12e2b2e35b,0xe3db3814df3131e,0x51f374f31e1db3db,0xe3ab351f85f824df,0x2b943dfab3ab1df0,0x4fb73df5e5b64f2b,0xdfd83df64f4e1df6,0xfeafdb1df464fe83,0xb5b6bdbf64f6b464,0xb1a3df1e5b054df5,0xb722df2b4b3df1e5,0xdf32bde3dfce3df2,0xf2b6b32b1c1df0c1,0xbda2df6e5b2bc61d,0x64df5b5bda2df5b5,0xb514df014df2e5bb,0xdb5b1c1b0df1c3e5,0x4e5bdb5bdb5b1c5b,0x6b6b7b1df924df6b,0xb1df434dfa24dfab,0x2b42b1e3ab6b4afb,0xdfabab40401e0b4,0x42e3193df30eabb8,0xeab31eab8e32b1e3,0xb2e35b31eab1e2b5,0x1eab1e0b114df0b2,0xb0e3db3914df30b3,0xe3324df31eabdb3d,0xb43df3ababc62df2,0xe5b082df1e5b42b4,0xeab46e1df4d73df2,0x5b44e5f6b446b6b1,0x2a3df5b5b0a2df1e,0x922df2b6b3df1e5b,0xf6b32b6b6b1eab2b,0x4df5b5b0eab32b92,0x2eab5b1eab0e5bb6,0xb1eab1e5b214df5b,0xb1cabdbab1cabab5,0x6bab8b1df1eabdba,0x6b6b22f6b434df0e,0xb2df4c43df5babab,0x73df1e0b41b46b4a,0x93df1b1eab4f8f4e,0x24df6b44c0f1b442,0xb3a3df0b6bf92df1,0x2df824df7b3df1e0,0x8f3df1eab3f2dfa2,0x2df32f1b31b7f3df,0x6b924df6b0eab39f,0xf1b5b6b1eabca2df,0xbea2df1b5b6b434d,0xb1eab1e0b414df0,0xa14dfb14df0b0bab,0xabdb0bdb0e0bdb0b,0x91e124f4eab24f1e,0x373df2e199098b0e,0x8cb9b9b81e9cb2e1,0xe13130e19911cb77,0x91191175e1ed3dfb,0xe12b939392b91d1,0xe1db0e18b0e950e9,0x196e1e04df911db0,0xe1db15b190e15b4e,0xb170e10b1db11d0,0x9b081e19b77cb5e9,0xb2e81e18b4b09b8b,0xcb2e1c83df14b9b9,0xe130e130e14b84b8,0xb2b814b9e1fd3df7,0xd11d1e12b9b34b39,0x18b9b5dc59b8b4b1,0x2e14b6e1f04dfbd1,0xb9b9b81e1db0e1db,0x84b83c15b0e15b14,0xb19b4b9b4b11d14b,0x747071e10b170e10,0xcb86b776b1e0b470,0x14c10e0b70b0bcb8,0x2df7113130e1cb2e,0x11e0b5e11e0b3179,0xb7ab72b6b0b73e0b,0xb2e0bab1e0b2b6ba,0x171331133119191a,0xb114df70b0b2a2df,0xdb0e0bdb6e0b76e0,0xe15b11e0b76b76b,0x1c34df11e0b3c15b,0x1ecb10b0bd62df2e,0x1e91e0b69cb960e9,0x7cb71e0bcb9b9bcb,0x99592df950e9cb2e,0x9b9b9b3df1e91e0b,0xe717cb71e0b4f2df,0xb95e0b5e90b90b10,0x4df90b0bab2e0b60,0xe0bdb8e0b96e0b31,0xe95b91e0b1e9db0,0xbdb0b0b71e0b995b,0x4ccb4c91e0bdb0e0,0xb1e0b474c740e7cb,0xe0bcb9b9b4c6b776,0xdf750e7cb2e74c71,0xf6b776b1e0b57692,0xe0b5f2df9b9bab3d,0x70b10e7179f3df71,0x6b6bab7ab76b6b0b,0x60b70e0babab2e0b,0xb414df73e0bab0b,0xbdb0e0bdb8e0b76e,0x3c75b6b1e0b76b76,0x4e0b71e0b3c75b6b,0x9fb929cb11053df7,0xbf73df2e9119fb92,0x99cb77cbcbbe1dfc,0x11d1191db11d9db1,0x1cb11d1bb3df1919,0x5b91c91c95b1e917,0x969ab9db13139db9,0x1991614df0e9ab96,0xb5e919191991d199,0x22fb9220202cb77c,0xb2cb2e2922922fb9,0x482df930e9cb272c,0x3df9229900f1e939,0xe2070cb0b22df0cb,0xdb95b91c21c25b90,0x6969ab9db9fb9fb9,0x2e922714df0e9ab9,0x7cb29292925e900f,0xfb121fb1211e3cb7,0x70cb0cb01e392e1,0xc08fe3db0e3db3cb,0xdb190e1db1331c31,0x4df313ab16161ab1,0xe3192e191e12e381,0x2df6253dfcb77cb5,0xe0bfb629fb6296bb,0xf0b0b64b64b69691,0x2df930e90e0b5e0d,0xdb3df1e91e0b3938,0xb62e0b6f2df4b4b,0xab0b5b91c91c95b9,0xdb0bab0bdb0bdb0b,0x97e0b94e0bdb2e0b,0xb0e0ba44df3e0b1e,0xbfb629fb6296168,0xe1df6083df69691e,0xab0bdb0bab2e0b6c,0xf19191e0b90bdb0b,0x62e0b1d22df1eb3d,0xe95b91c91c95b90b,0xb1a2df0e9364df0,0xde0bdb0b30b30bdb,0x1fb6211e35e0b1e9,0xb60601e31e0bfb62,0x3db30e0b5c0df0b0,0x31c06fe3ab3db3ab,0xdb0b1190e191331c,0x3914df30b3db2e0b,0x3df1e0b5e37e0b2e,0x29fb6296cb2df655,0x283df69691e0bfb6,0x930e91e0b6de1df6,0xdf1e91e0b39182df,0x2dfe22dfc44df2c3,0x91c95b90b62e0b7f,0xb0bab0bdb0b5b91c,0xbdb2e0bdb0bdb0ba,0xb96e0ba14df90b0,0xe644e65e0b1e94e,0x75e61e0b5e61e0b4,0xb1e0b55282df7557,0xb59b53c3df6b556,0xaf2df2e6af3df61e,0xbab5ab56b6b0b60b,0xe0bab0bab0e0b6b6,0xb0b60b60e0babab1,0x4df1b0b0bdb0e0ba,0x4e0b65e0b76e0bb1,0x1e0b56b56b0b0b66,0x4e0b61e0b3c2e696,0x69d6c63df68b68b6,0x64dffb628b68b68b,0x4f1df3f1df28bfbc,0xe6ee1df6383dffb6,0xab3e8b9d8b4a3df2,0xf6c3df38bab8b38b,0x132df032df8b7c3d,0xb224dffd8b668b8b,0xdfdb9d98bfdfd8b8,0xf9db34dfdb8b9062,0x5b8b8b668b9db52d,0x8bfd1c8b5b8b1c8b,0xb8b0e68b668b8bfd,0x8b1e68bab8b3636a,0xfb6201e361601e3,0xc0df0e600600fb62,0x3ab0e3ab8e35c666,0x9834df1e3324df8e,0x34dfdb19f52dfdb1,0xe31665c1c52df1c,0xc35b362df331c31c,0xcab5c1e6ab5c8e31,0x63df68b68b5c1e65,0xb64b68b68b668f6d,0xe6fb628bfb628b64,0xf2e8b68f8b5a3df1,0x4cf4b8b9d3df8c3d,0x38bab8b38bab8b8b,0x8b424df51f8b668b,0xb4bd34df51f51f8b,0x8bdb8b9344df68f4,0x8b4b8b668bdb68f9,0x5b8b1c8b5b8b8b4b,0x68b0e68b668b1c8b,0xab8b3636ab8b8b1e,0x24b221e34b2123e3,0x2fb4b22fb4b224b2,0x5e30e3df6e34b24b,0xfb3fb0e3fb30e3df,0xe34df1e3624df2e3,0x94bdb19544df14b1,0xc4e31091df14bdb1,0xbab2e4b4e31c0e31,0x91191e3ab4b64b64,0xfb4b204b04b01e3,0xdbee34b04b0fb4b2,0x1991e31d2e3db0e3,0x919db199db199199,0x4b4e31c0e31c4e31,0x2ab4b64b64bab2e,0xb228b3e28b28b202,0x8b2fb8b32fb8b328,0xf06a3df8b26f247f,0xdf9c3df02200570d,0xb32df4b01e3dfad3,0xfb47ffb8b8f2df0,0xb08b8f2df30fb8b3,0xdf22724df390df08,0xb4bf34df390df390,0xdb8b9844df570df4,0xc0c8bdb570df98b,0xb1c25b8b24b24b8b,0x8b1e28b28b1c25b8,0x68b68bab8b8b0c0c,0x3e292eb20202ab8b,0xdb2fbebdb2eb22eb,0x99eb09eb2eb2fbeb,0xe3df04b0ac3df922,0xb300bfeb30be3dfa,0x22f90df90d61df0e,0xb9eb99eb0e9f90df,0x9eb9dbebfb9dbebf,0x25b91c25b92929eb,0xeb4b4beb1e29291c,0xe1abeb6eb6ebabeb,0x1214b84b893c3c95,0xce14b84b8fb121fb,0xdb13ee131db131db,0xb13c93c91e1db131,0x3c93c91c15b11c15,0xb16161ab11e4b191,10]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 15 [0x534176924b053418,0x1740d20534170a20,0xd205341736d20534,0x3417b5e20534176d,0x73920534177dd205,0x205341743d205341,0x417c5e205341761d,0x6cc2053417a92053,0x390534160a05341]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 846) (nx := stop_x_8) (decHints stop_P 1075 [0x7b1e58b7b9b7b1e5,0x502e540e5450c51e,0xdfbe54b7e58b500e,0x24df53530e535bf3,0xb5759b7b7b9b1e58,0x44df2e54b50b0e50,0x5ab56b2e510e515c,0x52b5352b2e5ab56b,0xe58b3e54b554b53,0xb55ab5665565abab,0xbab3566553635aba,0xb09fe4953df40e5a,0xe40f60df07fb0e4f,0x6460e404b0bc3df1,0xf430e636ee3df644,0xf60df74b71e4b24d,0xe6db696446460e4,0x1c45b41c45bae4db,0xb4fb4ab0e46460e4,0xfb6205fe6244fb4a,0x1b551b53d57fb626,0xd2e67d654b5cc3df,0xc24df1bab0e6ab67,0x92e63d74b71b7d55,0xe651b51bdb0e6db6,0xd2e61c65b61c65b2,0xb4e636ab636ab67,0x260e0b60b0b5e61e,0xc3c91e0bfb626fb6,0x61e0b54b5dc3df93,0x1fe0b30e6360f3df,0xb3c93c9db0e0bdb0,0xb61c65b60e0b60b0,0xbab1e0b60b0b1c65,0x60b0bdb0bab0bdb0,0xe4fbae41e31e43e3,0xab3fb3ab01fe3fb0,0x17171e3f24df3fb3,0x3db0e6db696461e4,0xf6461e41c0e31cae,0xb4e3462df2e6154d,0x6261e0b1e61e31e0,0xb3ab03fe3fb626fb,0xe0b1e30b3db3ab3d,0xe31c8e3db0e0bdba,0x2e6254df61e0b1c0,0xe61e31e64e3562df,0xb01fe3fb626fb626,0xe3034df0e3ab0e3a,0x6db692e6fd617171,0xd61c0e31cae3db0e,0xe3ab0e6ab6fd2e6f,0xfb437e4fe1dfde40,0xdf1e4017f07fb434,0x6460e40232df01d3,0xf4ab4fb4ab4fb0e4,0x417f717f71e4134d,0xb0e6db696446460e,0x41c45b41c45bae4d,0x2e6654df6446460e,0x41e0b1e4244862df,0xb0b41e0b40f1df5e,0xbfb0bdb0bfb0bdb0,0x32df02d3df1e41e0,0xf3df60e0b60b0b03,0xb0bfbee0b30e6364,0x1e0b1e4db0bfb0bd,0xb1c45b41c45b40b4,0xf2e6854df60b61e0,0xf1dfde420b0ba62d,0xdf07fb0e4fb7e41,0x404b03d3df1e4068,0xe6365f3df60e464,0xdf74b71e4234df43,0xe6db696461e4680,0x1c45b41c45b8e4db,0xb4fb4ab4fb4461e4,0xb5e61e0b1e6244a,0xb626fb6260e0b60b,0xb0b61e0b5e11e0bf,0xbab0bdb0bab0bdb0,0x9db0b30bdb0b3ee0,0x61c65b61e0b3c93c,0x6954df61e0b1c65b,0x6fe60b0bb62df2e,0x1b57c57fb626fb62,0x5c65432df55c1b55,0xf1bab0e6ab65c2e6,0x7c77c71b5c55334d,0xbdb0e6db692e65c6,0x5b61c65b2e651b51,0x636ab632e65c61c6,0x1e0b5e61e0b4e6ab,0xc91e0bfb626fb626,0x5532df55d3df93c3,0x30e6366f3df61e0b,0xc9db0e0bdb01fe0b,0xb61c65b61e0b3c93,0xbdb0b0b61e0b1c65,0x60b0bab0bdb0bab0,0x424237f424a53df2,0x7a3df424242422e,0x6d3df04400070df,0xdf066fe3df0832df,0xf870df44534df870,0xdf070df044df870d,0xf66944df070dfd52,0x4870df4870df070d,0x4237f60e464870df,0x2b70df422e424242,0x8a3df424242f1df,0xdf08d3df04400abf,0x70df446b70df0932,0xdf970df44734df9,0xfe52dfabf244df97,0x70dfabf66b44dfab,0x464970df4970df49,0x962df66754df]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 239 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := decS stop_W 20 [0x53415a72053419a7,0x419972053417a720,0x2972053415972053,0x7205341f97205341,0x534197d72053412a,0x41097205341aa720,0x4a72053411c72053,0x720534b917205341,0x1720364162053471,0x724b053417205384,0x205341752d205341,105]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 239) (nx := stop_x_9) (decHints stop_P 1532 [0xe43434d0f4fbabfb,0xab44db0bdb0be5f0,0x94f4abab1cab1c0e,0xb82f1efb44c0f0e4,0x2efbabfbfb92fdef,0x21f1eab00b0b81f,0xf1eab13f2eab0a4f,0xf6deab0b22f0b91,0xeabdc1df6fb4fb4d,0x1dfdb0bdb0bd1f60,0xcab1c0eab3f1dfb3,0x66bfdbf67f6abab1,0xab3ab7f1dfb7f90f,0xab40b0b43f43387f,0x3f1eab484f4d2f1e,0x23f3f4f1eab30b35,0xeab63f1eab30eab3,0xbdeab0bb4f0b1af1,0xe0bfb0bfb0be5f0,0xbdb0b0b30b30bd1f,0xbab1cab1c0eabdba,0xb0b32f0e0b26f0ba,0xedb41cf431f0edb0,0xbab479f473f1eab1,0xb56fdb0eab7c0dfa,0xc7f93f83f1eab1ed,0xedbab8edb1eab05f,0x94f60eabcbf7eab2,0x67f6cc1df6fb4fb4,0xf6dd1dfb3f363c9f,0x1df42fdb0bdb0b26,0x3eab1cab1c0eab2f,0x86f499f4a9fabd4f,0x66f4c2f1eab40b0b,0xbf7f0eab37fabab4,0xf351df1eabd7f0b0,0xb96f2eabb6fe9f77,0xeab0b76f0be7f1ea,0x2fbf3ffb0eabd4fc,0xfc3f25bf0323055f,0x20f1dfe1fdb2db00,0x40efb5b21c41c45b,0xf002dfc61df16fab,0xfbabab06f4c0f23c,0x3f6efbd9f2efbe3f,0xf033ffb92f6efbf,0x4018f00cf044000,0xdf44b2fa90df484f,0x3f00f45fa90dfa90,0x90df479f00f400fd,0x66f52f3e4a90df4a,0x1ffb11f55fc51df4,0x1f14fac1df25ffb1,0xdb1d97fd61df12f4,0xb74ffe1df35fdb1d,0xd0e35b74f1c31c35,0xd90fc5f8af89fab7,0x36f11f33171dfab7,0x74f3374f11f1d11f,0x1f7d11f18f11f46f,0x2e31d304f11fa4f1,0xf37dfbf1e341f14f,0x4f74f33a7f74f323,0xf1d7d1d38f1da3f7,0x374f374f374f1dc7,0xf97de9fa1f7d374f,0x1dfbbffb9fb57fc3,0xf69f393c4f97f99c,0x1c95b5bdbe4fdb4b,0xfab0b0edb5b5b1c9,0xfab0b32f9202dfa2,0xb1edb57f62f57ff9,0xd3f57f0af5b3c3c5,0xedb0b22f57f0b57f,0xfa6ff5f5b3c3c5b1,0xb0bb4f08f0bd6f38,0x5b3c5b6edbe4f4ed,0xfc6f0b0b5b3c5b3c,0xdb0e31efb3fb0b76,0xc31c0e31e1df3db3,0xe1df0e3af1df2e31,0xbab0e3302df3ab32,0x291df6e303fefb3f,0x491df1e3391df6e3,0xf45e341cf14162f1,0xfb3fb0e3499f591d,0xe3db31edbdb1df3,0xe3bf1df2e31c31c,0xe3402df3ab30e1df,0xdf01e31edb1e3ab0,0x990df0b990df0990,0xedb9e32edb3db0b0,0xbd7f991df0b5e3b,0xb1df33fb3fbfb1e3,0x1df3db3db3e34afb,0x12f1e31c31c0e35d,0xf3ab0e3502df3ab3,0x1e3f0f1101e3e91d,0xf0f0f0f0f0f0f0f0,0xf1e3caf2e3fbfbe3,0xe3105f1fd1d6f12a,0xfb3fbfdb6fdaffd5,0xcfdb2db01ff2f21e,0x21c31c35b2ba1dff,0xcf1df7b1dfc8f25b,0xfab4b8fca1df55f2,0xdf602dfab1df8b1d,0xbabea1df4d0f2d02,0xefbe3fbefb31efba,0x301f32b1dffb82f2,0x171df3f6f3b1df2e,0x90df387f34e91df3,0xdf890df335b1df8,0xf401ff9f01f85f89,0x90df3890df431f01,0xfb4a9f24f4343438,0x1df03230f2f2fbdb,0x1c41c45b5b0efb5a,0x1df0c1dfeaf25b5b,0xab0becfa8fc3f2df,0xbe5f2702df1c1df,0xbd9f7efbdb5efbab,0x1df5b445b1edb2ef,0xb0b43f00b036f0fb,0xb5b45b45b45bbed,0xbf3ffb0b86f0bf0b,0x24a1df03230c8f2f,0x6a1dfdb2dbb1feaf,0xb5b21c41c45b2faf,0xf26af7c1dfab40ef,0x3efbf3fdefbab494,0x4f04400b1f03c1df,0x90df4d2f04046f04,0x790df790df445af7,0xb1f4b1f0afb1f1bf,0x4790df4790df473f,0x1f2f94c2f8c1df3e,0x332b1dffb96cf1fb,0xf5b335b1edb170df,0x70df33f170df3c1d,0xedb0b81f170df0b1,0x5b1c31c35b5bdb31,0xf9ef1df11d1df95b,0xe6f1ab0b3a1df197,0xf2e33edbab0bd1f9,0x353f30b304f32d1d,0xaedb2bfd11dfdbdb,0x5b35b35b35bdb56f,0x75f0bf7f4d1df0b3,0xb8cbaf9cffb8cc8f,0x291df33f6f3b1dff,0x12f8cfc8cfb1df8c,0xc8c0cf8c44f12f33,0x4f41f14f8c21f8c5,0xcdbfc1d1df0d1df7,0xf35b12fccfbcfdbf,0x91df12f1c31c1c12,0xe8fab5c0e398f5bc,0x1dfab5c67fd5f88f,0x1f14f95f4e3fc32d,0x1df12f3f4f35c334,0xffc3bf12f12f336d,0x12ffc83ffc5cfcf5,0xf5c312f312f312f3,0x1f5b1df5c351dfd8,0x8fc1f5bc1f391dfc,0xb2fc1f5af1edb5b2,0xf5bab13fc1fabc1f,0x2bfdb5b091df4e1d,0x7f5e1df6d1df1edb,0x1cab63ff8fabcafa,0x191df5b6e1df5b0e,0x1dfdbab5b8e1dfab,0x96f9e1dfab5edb3e,0x20f491df20f85fab,0x9fb81dffb20feaf9,0x5b3c3c5b1edbfb95,0xf0b20f45f20f1bf,0x37bf1d1df90b91f2,0x5b1edb39f81dfebf,0x3fbe1df3bf5b3c3c,0xb1afce1df0b2afa,0xc91c95b5bdbe4fdb,0x1dfab0b0edb5b5b1,0xbdbab0b26f97afde,0xf6edb3e1dfe11dfd,0x5b3c5b3c5b3edbe4,0xe7fee1df0b0b5b3c,0xf01e347f1101e30b,0x3fb3bc1df347f047,0xf7e347f047f0fb0e,0x1df1e35e1df9e395,0xdb31f1df31a6f1be,0x4e3193f151fdb0e3,0x1f374f2e31c0e31c,0x3ab351f77fff1df5,0xb0b01e3ab3b9f0e,0xdfabab40401eab4,0x3fb3ec1df30eabb7,0xab1e31eab1e3fb0e,0xdf1eabf8f3eab31e,0xf31eab0b08f0bce1,0x8eabdb0e3db34f1d,0x1df31eab1c0eab1c,0x24f3abab48f2e38f,0xb40b0b0bf4591df4,0xeab452f48c1df1ea,0xb4c0f6fb4fc1df61,0xb991df0b0b4d1dff,0xafa1fff1dfd8f1ea,0x6ed1dffd1df1eabd,0x1dfab32a1df90f63,0xc6f0bee1df1eab9e,0x6f1dfabcbf1eab0b,0xb0b32f6db0b5f1df,0xeab1c0eab1c8eabd,0xd4f4eabd4f1]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 20 = stop_d_10.length := by decide +kernel
def stop_d_11 : List (List Nat) := decS stop_W 1 [33895446]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 20) (nx := stop_x_10) (decHints stop_P 50 [0xbfb81ffb92ffb82f,0xbd0ffb21f1e1cfbd,0xbdb13ffbc0ffbabf,0x5f67f91f1e1ca4fd,0x1cabc5f84fab22fe,0xb94fdbd5f1e1cd1f,0xab5e1cdb90fdbabd,0xab32f23f]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 868340920734249506
def wit : Circuit := ⟨[⟨.or, [0,5]⟩, ⟨.and, [0,1]⟩, ⟨.and, [2,4]⟩, ⟨.and, [1,4]⟩, ⟨.or, [5,7]⟩, ⟨.or, [4,7]⟩, ⟨.not, [11]⟩, ⟨.and, [8,10]⟩, ⟨.and, [6,12]⟩, ⟨.and, [2,3]⟩, ⟨.or, [9,15]⟩, ⟨.not, [13]⟩, ⟨.and, [16,17]⟩, ⟨.or, [14,18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 1) (p1 := 3) (p2 := 15) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127815__k14

theorem PEqualNP.Outside.V_meta_127815__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868340920734249506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868340920734249506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127815__k14.upper, PEqualNP.Outside.V_meta_127815__k14.lower⟩
