import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127851__k14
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
def g_bank:List (List Nat):=toC16 [0xa0a0a0a0a0a0a0a0,0xff000000ff000000,0x4444444444444444,0xbbaabbaabbaabbaa,0x3300330033003300,0x5500550055005500,0x5050505050505050,0xeeeeeeeeeeeeeeee,0xfffff0f0fffff0f0,0xaaaa0000aaaa,0xfcfcfcfcfcfcfcfc,0x4c4c4c4c4c4c4c4c,0xffffccccffffcccc,0xa0a0a0a0a0a0a0a,0xf0f00000f0f0,0xff000000ff00,0xc0c0c0c0c0c0c0c0,0x2222222222222222,0xf000f000f000f000,0xffffff00ffffff00,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c,0xf2f2f2f2f2f2f2f2,0xecececececececec,0xff000000ff0000,0x8888888888888888,0xaaaaa0a0aaaaa0a0,0xcc00cc00cc00cc,0x3030303030303030,0xf0f00000f0f00000,0xcccc0000cccc,0xb0b0b0b0b0b0b0b0,0xeeeeeeee,0xf000f000f000f00,0xaaaa0000aaaa0000,0xfcfcfcfc,0xaa00aa00aa00aa,0xffffaaaaffffaaaa,0xf0f0f000f0f0f0,0xb0a0b0a0b0a0b0a0,0xffff0c0cffff0c0c,0xffccffccffccffcc,0xf0f05050f0f05050,0xe0e0e0e0e0e0e0e,0xaaa0aaa0aaa0aaa,0xeaeaeaeaeaeaeaea,0xff44ff44ff44ff44,0x5a5a5a5a5a5a5a5a,0xf000f000f000f0,0xfff0f0f0fff0f0f0,0x44444c4c44444c4c,0x5555505055555050,0xf0f00000f0f0000,0xaa00aa00aa00aa00,0xffffffff0a0a0a0a,0x3333000033330000,0xf040f040f040f040,0xecececec,0xfff0fff0fff0fff0,0xff005500ff005500,0xffff0000ffff00,0xcccccc00cccccc,0x6666666666666666,0xbb00bb00bb00bb00,0xddccddccddccddcc,0xf0f0a0a0f0f0a0a0,0xf0f0c0c0f0f0c0c,0xfff00000fff0000,0xb3a0b3a0b3a0b3a0,0x5f005f005f005f00,0xaaaaaa00aaaaaa,0xf0000000f0000000,0xf050f050f050f050,0xbbaab0a0bbaab0a0,0xe0e0e0e0e0e0e0e0,0xbbbbb0b0bbbbb0b0,0xffaaffaaffaaffaa,0xffff5050ffff5050,0x5555444455554444,0xbabababababababa,0xffccccccffcccccc,0xf0f0fcfcf0f0fcfc,0xffffa0a0ffffa0a0,0xffff4444ffff4444,0xfc00fc00fc00fc00,0xff00f000ff00f000,0xf00ff000f00ff00,0xff003300ff003300,0x7070707070707070,0x8c8c8c8c8c8c8c8c,0xf0f0a0a0f0f0a0a,0xf000ff00f000ff00,0xf0f0fafaf0f0fafa,0xf0000000f000000,0xf0ff0000f0ff0000,0xf0f03030f0f03030,0xaeaeaeaeaeaeaeae,0xcc00cc00cc00cc00,0x3333303033333030,0xf4f4f4f4f4f4f4f4,0x8a8a8a8a8a8a8a8a,0xeeee0000eeee,0x3232323232323232,0xaaaa8888aaaa8888,0xb300b300b300b300,0xb0a0b0a0b0a0b0a,0x3c3c3c3c3c3c3c3c,0xffff00aaffff00aa,0xfcfc0000fcfc,0xf3f30000f3f30000,0xacacacacacacacac,0xbbaa0000bbaa,0xffff4c4cffff4c4c,0xcccceeeecccceeee,0xcececececececece,0xf300f300f300f300,0xf4f4f4f4,0x5f5f4c4c5f5f4c4c,0xccc0ccc0ccc0ccc,0xa8a8a8a8a8a8a8a8,0xffff8888ffff8888,0x1100110011001100,0xcceecceecceeccee,0x3333330033333300,0x3f003f003f003f00,0xcccc4444cccc4444,0x5f5f50505f5f5050,0x5454545454545454,0xffff3030ffff3030,0xa0a00000a0a,0xf0a0f0a0f0a0f0a,0xffffaa00ffffaa00,0xff000f00ff000f00,0xf000f0f0f000f0f0,0xf0f0c0c0f0f0c0c0,0xf8f8f8f8f8f8f8f8,0x2a2a2a2a2a2a2a2a,0xcccc0000cccc0000,0xff330000ff330000,0xfaaafaaafaaafaaa,0xffffffff0b0a0b0a,0x7777707077777070,0x4e4e4e4e4e4e4e4e,0x4040404040404040,0xa2a2a2a2a2a2a2a2,0xcc44cc44cc44cc44,0x2aa02aa02aa02aa,0x5500ff005500ff00,0xffaaff00ffaaff00,0xff00ffaaff00ffaa,0xfffff000fffff000,0xff550000ff550000,0x4050405040504050,0xffffc0c0ffffc0c0,0xaaaaeeeeaaaaeeee,0xc4c4c4c4c4c4c4c4,0xfafa0000fafa,0xffff2222ffff2222,0xf2f20000f2f20000,0xf200f200f200f200,0xfcccfcccfcccfccc,0xfcfcccccfcfccccc,0xff0f0000ff0f0000,0xaaaa0a0aaaaa0a0a,0x55ff000055ff0000,0xfcecfcecfcecfcec,0xffccfcccffccfccc,0x1300130013001300,0x7700770077007700,0xafaf8c8cafaf8c8c,0xccccc0c0ccccc0c0,0xcccc8888cccc8888,0xf3f0f3f0f3f0f3f0,0xaaaa00aaaaaa00aa,0xffaa0000ffaa,0xf0fff0f0f0fff0f0,0xff00cc00ff00cc00,0xf3f3f0f0f3f3f0f0,0xcc00ff00cc00ff00,0xaaaaaa00aaaaaa00,0x3300000033000000,0xf0f0f000f0f0f000,0xf0f08080f0f08080,0xbfaabfaabfaabfaa,0x4455405044554050,0xb8b8b8b8b8b8b8b8,0xdd00dd00dd00dd00,0xf0f0fff0f0f0fff0,0xffff0a0affff0a0a,0x3333222233332222,0xfff00000fff00000,0xccccffccccccffcc,0xaa00aaaaaa00aaaa,0xf2f2f200f2f2f200,0xff0c0c0cff0c0c0c,0xcc000000cc000000,0xccff0000ccff0000,0xf000faaaf000faaa,0x4444ff444444ff44,0xd0d0d0d0d0d0d0d0,0xf0f04040f0f04040,0xc0caeae0c0caeae,0xa0a0b0b0a0a0b0b0,0xaaaa2222aaaa2222,0xc8c8c8c8c8c8c8c8,0xdcdcdcdcdcdcdcdc,0xcfcccfcccfcccfcc,0xf0c0f0c0f0c0f0c,0xccffccccccffcccc,0x5555000055550000,0xff0f0f00ff0f0f0,0xf0f000f0f0f000f0,0x5544544455445444,0xb3b3b0b0b3b3b0b0,0xffffb0a0ffffb0a0,0xccffc0f0ccffc0f0,0xffaafaaaffaafaaa,0xf0f0b0b0f0f0b0b0,0x3b0a3b0a3b0a3b0a,0xfbaafbaafbaafbaa,0xffaabbaaffaabbaa,0xeeeeececeeeeecec,0xff22ff22ff22ff22,0xa0a0aaaaa0a0aaaa,0xfcfcfc00fcfcfc,0xfcfc0000fcfc0000,0xfff00000fff0,0x300030003000300,0x55005f0055005f00,0xf500f500f500f500,0xffaa0000ffaa0000,0xf0faf0faf0faf0fa,0xffcc0000ffcc0000,0xfffff000fffff00,0xf0ffff00f0ffff00,0xf2f20000f2f2,0xf200f200f200f2,0xffc0c0c0ffc0c0c0,0xf0fcfcfcf0fcfcfc,0xffff00ccffff00cc,0xff00ffccff00ffcc,0xea00ea00ea00ea,0xff00aaaaff00aaaa,0xf0505050f0505050,0xaaeeaaeeaaeeaaee,0xf030f030f030f030,0xffaaffaabbaabbaa,0x9988998899889988,0xb3a00000b3a0,0xbbaa8888bbaa8888,0xa0a0ececa0a0ecec,0xbbbb8888bbbb8888,0x4444404044444040,0xecec0000ecec,0xcccceeee,0x5d0c5d0c5d0c5d0c,0xc0c8c8c0c0c8c8c,0x3300bbaa3300bbaa,0x5050707050507070,0xbbbbbababbbbbaba,0x1010101010101010,0x444400004444,0x505000005050,0xc444c444c444c444,0xaaa0aaa0aaa0aaa0,0xee00ee00ee00ee,0xffaa00aaffaa00aa,0xffcc5544ffcc5544,0xff000300ff000300,0xaa000000aa00,0xffff5500ffff5500,0xfafaf0f0fafaf0f0,0xfc00fc00fc00fc,0xaa22aa00aa22aa,0x202020202020202,0xfffffcfcfffffcfc,0xffcc0000ffcc,0x3330333033303330,0xffaaaaaaffaaaaaa,0x50f050f050f050f0,0xee0e0e0eee0e0e0e,0xfcffccccfcffcccc,0xfcccffccfcccffcc,0xfafafa00fafafa00,0xff333300ff333300,0xf222f222f222f222,0xf2f22222f2f22222,0xccffcc00ccffcc,0xffcccc00ffcccc,0xfcf0f0f0fcf0f0f0,0x3f3f00003f3f0000,0xc0ccccc0c0ccccc,0xccccfcfcccccfcfc,0xccaaee00ccaaee,0xc0c04040c0c04040,0xf0000000f000,0xffff00f0ffff00f0,0xa0aaaaa0a0aaaaa,0x44cc44cc44cc44cc,0x4444cccc4444cccc,0xaaaaff00aaaaff00,0xcccc00cccccc00cc,0xa0a00000a0a0,0xfcecfcec,0xffffbbaaffffbbaa,0xecec,0x1b0a1b0a1b0a1b0a,0x8b8a8b8a8b8a8b8a,0x5b5a5b5a5b5a5b5a,0xfbfa0000fbfa,0xf0f0b0a0f0f0b0a0,0xf0f0b0a0f0f0b0a,0xafafa0a0afafa0a0,0xb0a00000b0a0,0xffffb0b0ffffb0b0,0xffffececffffecec,0x5c5c5c5c5c5c5c5c,0xfbfafbfafbfafbfa,0xaaffa0f0aaffa0f0,0xbbaab3a0bbaab3a0,0xafafaeaeafafaeae,0xa0a8a8a0a0a8a8a,0xe2e2e2e2e2e2e2e2,0xc0c00000c0c,0xffff1010ffff1010,0xcccc0c0ccccc0c0c,0xfffffafafffffafa,0xaaaafafaaaaafafa,0x22aa22aa22aa22aa,0xaa0aaa0aaa0aaa0a,0xa0aaa0aaa0aaa0aa,0x20a020a020a020a,0xeeee4444eeee4444,0xffccddccffccddcc,0x22aaaa0022aaaa,0x300ff000300ff00,0xfcfc00fcfcfc00fc,0xcceeeeeecceeeeee,0xfd00fd00fd00fd00,0xff00dd00ff00dd00,0x55aa55aa55aa55aa,0x3322332233223322,0xf5f0f5f0f5f0f5f0,0xf000f0a0f000f0a,0xfcfc5454fcfc5454,0x222200002222,0xaa000000aa,0xff00aa00ff00aa00,0xff00aa00ff00aa,0xff55ff00ff55ff00,0xaa00ff00aa00ff00,0xff00cc00ff00cc,0xffff0f00ffff0f00,0xf0000000f00,0xcfcfcccccfcfcccc,0xff0fff00ff0fff00,0xf0f0f000f0f0f00,0x30f030f030f030f0,0xaa22aa22aa22aa22,0xc0c0ccc0c0c0ccc,0xd00ff000d00ff00,0xdff00000dff0000,0xf2222222f2222222,0x22f2f2f222f2f2f2,0xcc0000cccc0000cc,0xf0ccffccf0ccffcc,0xf0ffccccf0ffcccc,0xfeccfeccfeccfecc,0xfefeccccfefecccc,0xf3000000f3000000,0xcff00000cff0000,0xc00ff000c00ff00,0x3f3f3f003f3f3f00,0xf3f3f300f3f3f300,0xf0c0c0c0f0c0c0c,0xccccccc0ccccccc,0xfafa3232fafa3232,0xa0acece0a0acece,0xfefefefefefefefe,0xaaaaaaa0aaaaaaa,0xaaaa0aaaaaaa0aaa,0xaea0aea0aea0aea,0xeaea00eaeaea00ea,0xfaeafaeafaeafaea,0xff440000ff440000,0xff440000ff44,0xa000a000a000a000,0xf040f040f040f04,0xa000f0f0a000f0f0,0xf0005000f0005000,0xf444f444f444f444,0xff444444ff444444,0xafaf0000afaf0000,0x5050f0f05050f0f0,0xaaee00ccaaee00cc,0xffc0ffc0ffc0ffc0,0xfff0ff00fff0ff00,0xff00fff0ff00fff0,0x55445c4c55445c4c,0xb1a0b1a0b1a0b1a0,0xf0f0f0f0f0f01010,0xbcbcbcbcbcbcbcbc,0xaabba0b0aabba0b0,0xffa0ffa0b3a0b3a0,0xa0a0a0a0a0a0ecec,0x4c4c4c4c,0xffff5a5affff5a5a,0x5a5a00005a5a,0xb8a8b8a8b8a8b8a8,0xffff4050ffff4050,0x4b5a4b5a4b5a4b5a,0xffeefcecffeefcec,0x8888808088888080,0xf0f08080f0f0808,0x6060606060606060,0xffffeeee,0xff00ff0011001100,0xeeee,0xe0e4e4e0e0e4e4e,0x4a4a4a4a4a4a4a4a,0xffff0404ffff0404,0xf0f04040f0f0404,0xf0f0f4f4f0f0f4f4,0xfafac8c8fafac8c8,0xfcfca8a8fcfca8a8,0xfcfcececfcfcecec,0xffffecec,0xff00ff0013001300,0x44444444,0x3333202033332020,0xffffffff00000a0a,0x3333101033331010,0xa8a8a8a8,0x54545454,0xaaaa8080aaaa8080,0x8282828282828282,0xffffffffaaaa0a0a,0xa0a0a2a2a0a0a2a2,0xa0a0a8a8a0a0a8a8,0xbb00b300bb00b300,0x88888c8c88888c8c,0x88888a8a88888a8a,0x8080808080808080,0xffff7070ffff7070,0xffffeeeeffffeeee,0xe4e4e4e4e4e4e4e4,0xffffffff10101010,0x404040404040404,0x4c4c00004c4c,0x5050404050504040,0xd5c0d5c0d5c0d5c0,0xc0c00000c0c0,0x5500ddcc5500ddcc,0xc0c0e0e0c0c0e0e0,0xc0c0eaeac0c0eaea,0x5555545455555454,0xfafababafafababa,0x5500500055005000,0x222a222a222a222a,0xccc0ccc0ccc0ccc0,0xcc0ccc0ccc0ccc0c,0xc0ccc0ccc0ccc0cc,0x5544554455445544,0x5550555055505550,0xfd44fd44fd44fd44,0xeeaaee00eeaaee,0xffaa55aaffaa55aa,0xfc00feaafc00feaa,0x3cc03cc03cc03cc,0x300fff00300fff0,0xff445544ff445544,0xff001100ff001100,0xeeeeee00eeeeee,0xeeee00eeeeee00ee,0xff02ff02ff02ff02,0xfdf0fdf0fdf0fdf0,0xff00ff22ff00ff22,0xff000500ff000500,0xff0a0000ff0a,0xccceccceccceccce,0xff00f500ff00f500,0xffaa5500ffaa5500,0xf0a00000f0a0000,0xf0a00000f0a,0xcccccceeccccccee,0xfc54fc54fc54fc54,0x33bb00aa33bb00aa,0xee00cc00ee00cc00,0x5000f0005000f00,0xddccffccddccffcc,0xf5f0fff0f5f0fff0,0x5454fcfc5454fcfc,0x5544ffcc5544ffcc,0x5550fff05550fff0,0xcc00ee00cc00ee00,0xf0005000f000500,0xfff0f5f0fff0f5f0,0xfff05550fff05550,0xfeaafeaafeaafeaa,0xff00fc00ff00fc00,0xfcfcfc00fcfcfc00,0xfc00fcfcfc00fcfc,0xffcc00ccffcc00cc,0xfff0ccc0fff0ccc0,0xf000c000f000c00,0xffaaeeaaffaaeeaa,0xfff0fcf0fff0fcf0,0xc000f000c000f00,0x22aa00aa22aa00aa,0xfcf0fff0fcf0fff0,0xccc0fff0ccc0fff0,0xeceeeceeeceeecee,0xa0aaaaaaa0aaaaaa,0xcc00cf00cc00cf00,0xaa0aaa00aa0aaa,0x5f0055005f005500,0xcf00cc00cf00cc00,0xfcfffcfcfcfffcfc,0xee00ee00ee00ee00,0x2200220022002200,0x22002200220022,0xfa00fa00fa00fa00,0xfa00fa00fa00fa,0xa000a000a000a00,0xff0aff0aff0aff0a,0xa000a000a000a,0xeecceecceecceecc,0xfaf0faf0faf0faf0,0xeeeecccceeeecccc,0xddddccccddddcccc,0xf5f5f0f0f5f5f0f0,0xfffcfffcfffcfffc,0xaa88aa88aa88aa88,0xffffffccffffffcc,0x88aa88aa88aa88aa,0xffff3300ffff3300,0x330000003300,0x8888aaaa8888aaaa,0xff33ff00ff33ff00,0xfffffff0fffffff0,0xff00f000ff00f0,0xc000c000c000c000,0x22f2f20022f2f200,0x3f3f00003f3f00,0xc0ffffc0c0ffffc0,0xf3f30000f3f300,0xcffff0c0cffff0c,0xcc0c0ccccc0c0ccc,0xf2000000f2000000,0xff0d0000ff0d0000,0xff000d00ff000d00,0xf2f2f200f2f2f2,0xf2f200f2f2f200f2,0xf200f2f2f200f2f2,0xfa323232fa323232,0xce0a0a0ace0a0a0a,0xacecece0acecece,0xfccffcc0fccffcc,0xfffcccc0fffcccc,0x33cccccc33cccccc,0xccf0f0f0ccf0f0f0,0x33ffff0033ffff00,0xf0ccccccf0cccccc,0xcccc0000cccc00,0xf0f00000f0f000,0xf0fffff0f0fffff0,0xf0f00000f0f00,0xf00000f0f00000f0,0xeee0eee0eee0eee,0xee0eee0eee0eee0e,0xe0eeeee0e0eeeee,0xeeee0e0eeeee0e0e,0xeeeeee00eeeeee00,0x22f222f222f222f2,0x2222f2f22222f2f2,0xdddddd00dddddd00,0x32fa32fa32fa32fa,0xfa32fa32fa32fa32,0x3232fafa3232fafa,0xce0ace0ace0ace0a,0xace0ace0ace0ace,0xcece0a0acece0a0a,0xf5f5f500f5f5f500,0x3f0000003f000000,0xc0ff0000c0ff0000,0xc000ff00c000ff00,0xc0c0ffc0c0c0ffc0,0xc0ffc0c0c0ffc0c0,0xfc000000fc000000,0xfcff0000fcff0000,0xfc00ff00fc00ff00,0xc0cff0c0c0cff0c,0xcff0c0c0cff0c0c,0xff303030ff303030,0xfcf00000fcf00000,0xf0f30000f0f30000,0xf0cffcc0f0cffcc,0xf0c0ffccf0c0ffcc,0xf0fc0000f0fc0000,0xf0300000f0300000,0xc0f0f000c0f0f0,0xf0fc00ccf0fc00cc,0xccf0fc00ccf0fc,0xf3f00000f3f00000,0xf3f03300f3f03300,0x3f0f33003f0f3300,0xfc00f000fc00f000,0xfff0ccc0fff0ccc,0xf0ffc0ccf0ffc0cc,0xf000f300f000f300,0xf000fc00f000fc00,0xf0003000f0003000,0xf0c0f000f0c0f0,0xf000fcccf000fccc,0xf0ccfc00f0ccfc,0xf300f000f300f000,0xf333f000f333f000,0x3f330f003f330f00,0xfeeefeeefeeefeee,0x222022202220222,0xfefeeeeefefeeeee,0x202222202022222,0xf3f0f0f0f3f0f0f0,0xfcccccccfccccccc,0x303000003030000,0xcf00cf00cf00cf00,0xcfcf0000cfcf0000,0xfcf0fcf0fcf0fcf0,0x33ff000033ff0000,0xf0fcf0fcf0fcf0fc,0xc0f0c0f0c0f0c0f0,0xfcfcf0f0fcfcf0f0,0x3300ff003300ff00,0xc0c0f0f0c0c0f0f0,0xccfcccfcccfcccfc,0xf0405040f0405040,0xf040faeaf040faea,0xb0b0b000b0b0b0,0xb0b000b0b0b000b0,0xf0400000f0400000,0xfffff040fffff040,0xf0400000f040,0xfbf00000fbf0000,0x44ff440044ff44,0xf4444444f4444444,0x4444f4444444f444,0xbbbb00b0bbbb00b0,0xff4f4444ff4f4444,0x4f44ff444f44ff44,0xff444f44ff444f44,0xf0404040f0404040,0x4040f0404040f040,0xf010f010f010f010,0xffc0ff40ffc0ff40,0xf0305010f0305010,0xeaeaea00eaeaea,0xcaeacaeacaeacaea,0xb000b000b000b0,0xf0f0a000f0f0a000,0xf0f050f0f0f050f0,0xfaf0aa00faf0aa00,0xaa00faf0aa00faf0,0x55ff550055ff5500,0xaaffaa00aaffaa00,0xaaffaa00aaffaa,0xc040c040c040c040,0xf0500000f0500000,0xf0500000f050,0xf050f0f0f050f0f0,0xf0f000a0f0f000a0,0xf0f0f050f0f0f050,0xa0f0f000a0f0f0,0xf0fa00aaf0fa00aa,0xaaf0fa00aaf0fa,0xf0a0f000f0a0f000,0x5555aaaa5555aaaa,0xfaaaf000faaaf000,0x5555ff005555ff00,0xffaaaa00ffaaaa,0xf0005000f00050,0xf000f0a0f000f0a0,0xffff0aaaffff0aaa,0xf5550000f5550000,0xfff0f000fff0f00,0xa000a000a000a0,0xa0a00000a0a00000,0xff50ff50ff50ff50,0xaf00af00af00af00,0xaa000000aa000000,0xaa000000aa0000,0xaaff0000aaff0000,0xc000c000c000c0,0xf0000000f00000,0xf0000000f0,0x5555550055555500,0xaaaaffaaaaaaffaa,0xaaffaaaaaaffaaaa,0x6666606066666060,0xffa0ffa0b1a0b1a0,0xa0a0a0a0a0a0eeee,0xbbaabaaabbaabaaa,0xffffffff12121212,0xffffffff1b0a1b0a,0xcccccccc44444444,0x5444544454445444,0xccccfcecccccfcec,0xb0a08080b0a08080,0x4f5f4c4c4f5f4c4c,0xffffffff00000b0a,0x4050707040507070,0xb0a0b3a2b0a0b3a2,0xffffffffbbaa0b0a,0x44ff40f044ff40f0,0xff44fc4cff44fc4c,0x8e8e8e8e8e8e8e8e,0x606060606060606,0x9900990099009900,0x666600006666,0x7700700077007000,0xb100b100b100b100,0x5f5f4e4e5f5f4e4e,0xe4e4e4e4,0x1c1c1c1c1c1c1c1c,0x1d0c1d0c1d0c1d0c,0x1100ddcc1100ddcc,0xfffffffff0f01010,0xf0f0f0f0b0b0b0b0,0xfffff0f0ffff1010,0x4f4f4c4c4f4f4c4c,0xa0a4e4e0a0a4e4e,0x4f4f4e4e4f4f4e4e,0xbbbbb8b8bbbbb8b8,0xbb00b000bb00b000,0x8888b8b88888b8b8,0x3300b3a03300b3a0,0xdededededededede,0x1212121212121212,0x4848484848484848,0x8484848484848484,0x5300530053005300,0xa0a5a5a0a0a5a5a,0xccffc8faccffc8fa,0x33003b0a33003b0a,0x9c9c9c9c9c9c9c9c,0xffffffff33331010,0xccff4050ccff4050,0xffffffff50501010,0xddccd0c0ddccd0c0,0xfcfcecec,0xf3005100f3005100,0xbebebebebebebebe,0xaaaaaaaaaaaafefe,0xaaaaaaaaaaaa0202,0x3020302030203020,0xffff0b0affff0b0a,0xb0a00000b0a,0xf0f0fbfaf0f0fbfa,0xf0f04050f0f04050,0xbbaa0b0abbaa0b0a,0xeeffeafaeeffeafa,0xbbaa3b0abbaa3b0a,0xf5f5f4f4,0xfffff8f8fffff8f8,0xf8f80000f8f8,0xffff0808ffff0808,0xffffffff08080808,0x707000007070,0xf0f07070f0f07070,0x7272727272727272,0xd8d8d8d8d8d8d8d8,0x7474747474747474,0x8888f8f88888f8f8,0x2e2e2e2e2e2e2e2e,0xeeee2222eeee2222,0x1f001f001f001f00,0xfefefefe,0xf0f0e0e0f0f0e0e0,0xf0f01010f0f01010,0xe0e0e0e0,0xf0f0f0f0fefefefe,0xe0e0e0e,0xf0f0f0f010101010,0xffff0000ffffeeee,0xeeeee0e0eeeee0e0,0xffffffff02020202,0xf0f02020f0f02020,0xf0f0d0d0f0f0d0d0,0xddddd0d0ddddd0d0,0xfffff4f4fffff4f4,0xf4f40000f4f4,0xb0b00000b0b0,0x4444eeee4444eeee,0x4444f4f44444f4f4,0xcccc8080cccc8080,0xccccececccccecec,0xcccc4c4ccccc4c4c,0xa0a08080a0a08080,0x3a3a3a3a3a3a3a3a,0xcacacacacacacaca,0xffffffffcececece,0xc4c4c4c4,0xffffffffffff0a0a,0xf5f5c4c4f5f5c4c4,0xffff4040ffff4040,0xffffdcdcffffdcdc,0xffff8c8cffff8c8c,0xff005000ff005000,0x5050dcdc5050dcdc,0x5050101050501010,0xd0c0d0c0d0c0d0c0,0xd0c0d0c0d0c0d0c,0xddcc0000ddcc,0x3f3f2a2a3f3f2a2a,0xf3f3a2a2f3f3a2a2,0xcfcf8a8acfcf8a8a,0x3030707030307070,0xc0c0d0d0c0c0d0d0,0xc0c4c4c0c0c4c4c,0x3030b0b03030b0b0,0xc0c0c8c8c0c0c8c8,0xfcfcdcdcfcfcdcdc,0x3030baba3030baba,0x1500150015001500,0x5555404055554040,0xaaaaeaeaaaaaeaea,0xffff5454ffff5454,0xaaaaa8a8aaaaa8a8,0xfffffcfc,0xfcfc,0x5100510051005100,0xaeae0000aeae,0xaaaaaeaeaaaaaeae,0xbaba0000baba,0x5555101055551010,0xaaaababaaaaababa,0xf5f5f4f4f5f5f4f4,0xfafaeaeafafaeaea,0xa0a0e0e0a0a0e0e0,0x5500110055001100,0x5050d0d05050d0d0,0x5050545450505454,0xeeeeeaeaeeeeeaea,0x4444545444445454,0xccccfcfc,0xeeeeaeaeeeeeaeae,0x808080808080808,0x888800008888,0x2020202020202020,0x303000003030]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x2e2e2e2e2e2e2e2e
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4,8,32]
def s0_QM:List Nat:=[1,16,64,0x80]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 0x1111 0xffff s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (_:Nat):Nat×Nat:=(65536,65536)
def s0s:=Packed.states g_in3 g_bank 10
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [7]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0xacacacacacacacac
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide+kernel)
def s1_PM:List Nat:=[4,8,32,0x80]
def s1_QM:List Nat:=[1,2,16,64]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 0x1111 0xffff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (_:Nat):Nat×Nat:=(65536,65536)
def s1s:=Packed.states g_in3 g_bank 10
def s1h:=Packed.hints s1_code
def s1_d_2:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_2:LevelN true s1_T 2 s1_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 0 [0]) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T:Nat:=0x6666666666666666
def s2_R:List Nat:=[0,1]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[2,4]
def s2_QM:List Nat:=[1,8]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 0 3 2 2 4 5 15 s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (_:Nat):Nat×Nat:=(65536,65536)
def s2s:=Packed.states g_in2 g_bank 10
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [3]
set_option maxHeartbeats 0 in
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 0 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T:Nat:=0x2ee42ee42ee42ee4
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f,3,[3,1,0],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_3:SliceProp true s3_R s3_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_4:SliceProp true s3_R s3_T (0xff00ff00ff00ff,3,[2,1,0],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
def s3_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xf0f0f0f0f0f0f0f,3,[3,1,0],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0xff00ff00ff00ff,3,[2,1,0],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
 · exact s3_s_3
 · exact s3_s_4
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[2,5,6,7,9,10,11,13],[0,1,3,4,8,12,14,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[4,32,64,0x80,0x200,0x400,0x800,0x2000]
def s3_QM:List Nat:=[1,2,8,16,0x100,0x1000,0x4000,0x8000]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 5 5 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (8,7) else (5,7)) else (65544,6)) else (65541,5)) else (bif bt v 4 then (65539,5) else (65538,5))) else (bif bt v 3 then (65540,4) else (4,4))) else (bif bt v 2 then (65537,3) else (3,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s3s:=Packed.states g_in4 g_bank 10
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 6 [0xf1d246a44b09b9112c,0xa8f2442247d07691a0,28]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 5 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
def s3_x_3:=toC16 s3_d_3
set_option maxHeartbeats 0 in
theorem s3_n_3:6=s3_d_3.length:=rfl
def s3_d_4:=s3s 21 [0x13a434564dc740422b,0x44479248272463bab0,0x275223cab015f44056,0x768fd81f84d89fa0c3,0xc7dcb8fa111fe8908c,0x1cd8fa951f7323ea4]
set_option maxHeartbeats 0 in
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nl:=6) (nx:=s3_x_3) (s3h 23 5 [0x5bfe55f303ccfc5454,0x280f]) s3_cfg s3_l_3 s3_n_3 rfl (by decide+kernel)
def s3_x_4:=toC16 s3_d_4
set_option maxHeartbeats 0 in
theorem s3_n_4:21=s3_d_4.length:=rfl
def s3_d_5:=s3s 12 [0x1f903fa87cd0f801f,0xfa41f6c3e30c7d50fa,0x843f807fa0]
set_option maxHeartbeats 0 in
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nl:=21) (nx:=s3_x_4) (s3h 212 5 [0x101cdae2f80c9c2712,0x664b584ab624064dd5,0x9b325a840e19d32e7,0xd80c9be480e5c070db,0x981ca8120326eb6b35,0x58cec3a67664b12072,0xa6779d3f6a6a409b32,0x952af50f12bb5295e,0xf1feafa86a17d689e5,0x979a7faea82a08df53,0x1ba]) s3_cfg s3_l_4 s3_n_4 rfl (by decide+kernel)
def s3_x_5:=toC16 s3_d_5
set_option maxHeartbeats 0 in
theorem s3_n_5:12=s3_d_5.length:=rfl
def s3_d_6:=s3s 1 [15]
set_option maxHeartbeats 0 in
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nl:=12) (nx:=s3_x_5) (s3h 20 5 [0x1f7ca5294a5296c]) s3_cfg s3_l_5 s3_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T:Nat:=0x8e8e8e8e8e8e8e8e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
def s4_Z:List SliceD:=[]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,7],[0,4,5,6])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide+kernel)
def s4_PM:List Nat:=[2,4,8,0x80]
def s4_QM:List Nat:=[1,16,32,64]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 0x1111 0xffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (_:Nat):Nat×Nat:=(65536,65536)
def s4s:=Packed.states g_in3 g_bank 10
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [7]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 0 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0x6a6a6a6a6a6a6a6a
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s5_B s2_B s2_L (by decide+kernel)
def s5_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[2,8,32,64]
def s5_QM:List Nat:=[1,4,16,0x80]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 15 4 4 16 0x1111 0xffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s5s:=Packed.states g_in3 g_bank 10
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 2 1 [1]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0x9898989898989898
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s6_B s2_B s2_L (by decide+kernel)
def s6_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[8,16,0x80]
def s6_QM:List Nat:=[1,2,4,32,64]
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

def s7_T:Nat:=0x6e6e6e6e6e6e6e6e
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s7_B s2_B s2_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,4,8,32,64]
def s7_QM:List Nat:=[1,16,0x80]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 1 7 5 3 8 0x1249 0x7fff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s7s:=Packed.states g_in3 g_bank 10
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [7]
set_option maxHeartbeats 0 in
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s7h 2 1 [1]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T:Nat:=0x3e3e3e3e3e3e3e3e
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s8_B s2_B s2_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s8_s_0
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[2,4,8,16,32]
def s8_QM:List Nat:=[1,64,0x80]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 1 7 5 3 8 0x1249 0x7fff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s8s:=Packed.states g_in3 g_bank 10
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [7]
set_option maxHeartbeats 0 in
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s8h 2 1 [1]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T:Nat:=0x3dd83dd83dd83dd8
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f0,4,[1,3,0],true):=mkSlice (w:=4) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_2:SliceProp true s9_R s9_T (0x5555555555555555,4,[2,3,1],false):=mkSlice (w:=0) s9_B s7_B s7_L (by decide+kernel)
theorem s9_s_3:SliceProp true s9_R s9_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s9_B s5_B s5_L (by decide+kernel)
theorem s9_s_4:SliceProp true s9_R s9_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s9_B s8_B s8_L (by decide+kernel)
theorem s9_s_5:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f,3,[1,3,0],false):=mkSlice (w:=0) s9_B s1_B s1_L (by decide+kernel)
theorem s9_s_6:SliceProp true s9_R s9_T (0xff00ff00ff00ff,3,[1,2,0],false):=mkSlice (w:=0) s9_B s1_B s1_L (by decide+kernel)
theorem s9_s_7:SliceProp true s9_R s9_T (0x3333333333333333,4,[2,3,0],false):=mkSlice (w:=0) s9_B s4_B s4_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[1,2,0],true),(0xf0f0f0f0f0f0f0f0,4,[1,3,0],true),(0x5555555555555555,4,[2,3,1],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,3,[1,3,0],false),(0xff00ff00ff00ff,3,[1,2,0],false),(0x3333333333333333,4,[2,3,0],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
 · exact s9_s_2
 · exact s9_s_3
 · exact s9_s_4
 · exact s9_s_5
 · exact s9_s_6
 · exact s9_s_7
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[3,4,6,7,8,10,11,12,13],[0,1,2,5,9,14,15])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[8,16,64,0x80,0x100,0x400,0x800,0x1000,0x2000]
def s9_QM:List Nat:=[1,2,4,32,0x200,0x4000,0x8000]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 8 8 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65540,5) else (65538,5)) else (bif bt v 4 then (65537,5) else (5,5))) else (bif bt v 3 then (7,4) else (6,4))) else (bif bt v 2 then (4,3) else (3,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s9s:=Packed.states g_in4 g_bank 10
def s9h:=Packed.hints s9_code
def s9_d_5:=s9s 1 [0x241f]
set_option maxHeartbeats 0 in
theorem s9_l_5:LevelN true s9_T 5 s9_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s9h 20 8 [0x79f3dd330e8e3c4ce,2]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide+kernel)
def s9_x_5:=toC16 s9_d_5
set_option maxHeartbeats 0 in
theorem s9_n_5:1=s9_d_5.length:=rfl
def s9_d_6:=s9s 1 [15]
set_option maxHeartbeats 0 in
theorem s9_l_6:LevelN true s9_T 6 s9_d_6:=levelStep_fast (nl:=1) (nx:=s9_x_5) (s9h 24 8 [0x105e85d4ac8629636e]) s9_cfg s9_l_5 s9_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T:Nat:=0x1e1e1e1e1e1e1e1e
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s10_B s2_B s2_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,4,8,16]
def s10_QM:List Nat:=[1,32,64,0x80]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 15 4 4 16 0x1111 0xffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s10s:=Packed.states g_in3 g_bank 10
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [7]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s10h 2 1 [1]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T:Nat:=0x1efa1efa1efa1efa
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s11_B s5_B s5_L (by decide+kernel)
theorem s11_s_1:SliceProp true s11_R s11_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s11_B s10_B s10_L (by decide+kernel)
theorem s11_s_2:SliceProp true s11_R s11_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s11_B s8_B s8_L (by decide+kernel)
def s11_Z:List SliceD:=[(0x5555555555555555,4,[2,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s11_s_0
 · exact s11_s_1
 · exact s11_s_2
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def s11_QM:List Nat:=[1,4,0x100,0x2000,0x4000,0x8000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s11s:=Packed.states g_in4 g_bank 10
def s11h:=Packed.hints s11_code
def s11_d_5:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_5:LevelN true s11_T 5 s11_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s11h 6 3 [0x10300645]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T:Nat:=0xeafceafceafceafc
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s12_B s4_B s4_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s12_B s1_B s1_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false):=mkSlice (w:=0) s12_B s1_B s1_L (by decide+kernel)
def s12_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,6,7,9,11,13,14,15],[0,1,8,10,12])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,16,32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s12_QM:List Nat:=[1,2,0x100,0x400,0x1000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65541,4) else (65538,4)) else (bif bt v 3 then (4,4) else (3,4))) else (bif bt v 2 then (65544,3) else (2,3))) else (bif bt v 1 then (bif bt v 2 then (1,3) else (0,3)) else (65537,2)))
def s12s:=Packed.states g_in4 g_bank 10
def s12h:=Packed.hints s12_code
def s12_d_2:=s12s 2 [0x33a2890ac8a22]
set_option maxHeartbeats 0 in
theorem s12_l_2:LevelN true s12_T 2 s12_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 3 [0]) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide+kernel)
def s12_x_2:=toC16 s12_d_2
set_option maxHeartbeats 0 in
theorem s12_n_2:2=s12_d_2.length:=rfl
def s12_d_3:=s12s 8 [0x9ba0a2614209a90a26,0xe7c78ac8db9d1e1508,0x33a3a]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=2) (nx:=s12_x_2) (s12h 3 3 [0x59d]) s12_cfg s12_l_2 s12_n_2 rfl (by decide+kernel)
def s12_x_3:=toC16 s12_d_3
set_option maxHeartbeats 0 in
theorem s12_n_3:8=s12_d_3.length:=rfl
def s12_d_4:=s12s 6 [0x41f103f487ca0f8a1e,0x210ff]
set_option maxHeartbeats 0 in
theorem s12_l_4:LevelN true s12_T 4 s12_d_4:=levelStep_fast (nl:=8) (nx:=s12_x_3) (s12h 15 3 [0x9faa3fb351eb52]) s12_cfg s12_l_3 s12_n_3 rfl (by decide+kernel)
def s12_x_4:=toC16 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4:6=s12_d_4.length:=rfl
def s12_d_5:=s12s 1 [15]
set_option maxHeartbeats 0 in
theorem s12_l_5:LevelN true s12_T 5 s12_d_5:=levelStep_fast (nl:=6) (nx:=s12_x_4) (s12h 15 3 [0x84c638c43a]) s12_cfg s12_l_4 s12_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T:Nat:=0x8898889888988898
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s13_B s6_B s6_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[8,16,0x80,0x800,0x8000]
def s13_QM:List Nat:=[1,2,4,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s13s:=Packed.states g_in4 g_bank 10
def s13h:=Packed.hints s13_code
def s13_d_4:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s13h 2 1 [0x201]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T:Nat:=0x3ee03ee03ee03ee
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s14_B s8_B s8_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,4,8,32,64,0x80,0x100,0x200]
def s14_QM:List Nat:=[1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s14s:=Packed.states g_in4 g_bank 10
def s14h:=Packed.hints s14_code
def s14_d_4:=s14s 1 [15]
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s14h 2 1 [0xc1]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T:Nat:=0xeee2eee2eee2eee2
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s15_B s1_B s1_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s15_QM:List Nat:=[1,4,8,16,0x100,0x1000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (_:Nat):Nat×Nat:=(65541,65541)
def s15s:=Packed.states g_in4 g_bank 10
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 1 [15]
set_option maxHeartbeats 0 in
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s15h 1 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T:Nat:=0xefe0efe0efe0efe
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s16_B s0_B s0_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def s16_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000,0x8000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (_:Nat):Nat×Nat:=(65541,65541)
def s16s:=Packed.states g_in4 g_bank 10
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 1 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T:Nat:=0x1a1a1a1a1a1a1a1a
def s17_R:List Nat:=[0,1,2]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s17_B s2_B s2_L (by decide+kernel)
def s17_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,8,16]
def s17_QM:List Nat:=[1,4,32,64,0x80]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 31 3 5 32 0x421 0x7fff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s17s:=Packed.states g_in3 g_bank 10
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [7]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 2 1 [1]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:Nat:=0x3eefde403eefde4
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0x2200220022002200,3,[2,4],false):=mkSlice (w:=9) s18_B s2_B s2_L (by decide+kernel)
theorem s18_s_1:SliceProp true s18_R s18_T (0x808080808080808,3,[3,4],false):=mkSlice (w:=3) s18_B s2_B s2_L (by decide+kernel)
theorem s18_s_2:SliceProp true s18_R s18_T (0xa000a000a000a00,3,[1,4],false):=mkSlice (w:=9) s18_B s2_B s2_L (by decide+kernel)
theorem s18_s_3:SliceProp true s18_R s18_T (0x505000005050000,3,[1,3],false):=mkSlice (w:=16) s18_B s2_B s2_L (by decide+kernel)
theorem s18_s_4:SliceProp true s18_R s18_T (0xf000f000f000f00,4,[1,4,0],true):=mkSlice (w:=8) s18_B s6_B s6_L (by decide+kernel)
theorem s18_s_5:SliceProp true s18_R s18_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s18_B s7_B s7_L (by decide+kernel)
theorem s18_s_6:SliceProp true s18_R s18_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s18_B s17_B s17_L (by decide+kernel)
theorem s18_s_7:SliceProp true s18_R s18_T (0xf0f00000f0f0000,4,[0,1,3],false):=mkSlice (w:=16) s18_B s8_B s8_L (by decide+kernel)
theorem s18_s_8:SliceProp true s18_R s18_T (0x3300330033003300,4,[2,4,0],true):=mkSlice (w:=8) s18_B s6_B s6_L (by decide+kernel)
theorem s18_s_9:SliceProp true s18_R s18_T (0xaa00aa00aa00aa00,4,[1,2,4],false):=mkSlice (w:=9) s18_B s10_B s10_L (by decide+kernel)
theorem s18_s_10:SliceProp true s18_R s18_T (0xc0c0c0c0c0c0c0c,4,[3,4,0],true):=mkSlice (w:=2) s18_B s6_B s6_L (by decide+kernel)
theorem s18_s_11:SliceProp true s18_R s18_T (0xffff0000ffff,6,[2,1,3,0],false):=mkSlice (w:=0) s18_B s12_B s12_L (by decide+kernel)
theorem s18_s_12:SliceProp true s18_R s18_T (0xf0f00000f0f,4,[1,3,0],false):=mkSlice (w:=0) s18_B s4_B s4_L (by decide+kernel)
theorem s18_s_13:SliceProp true s18_R s18_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s18_B s8_B s8_L (by decide+kernel)
theorem s18_s_14:SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,6,[2,1,4,3],false):=mkSlice (w:=1) s18_B s11_B s11_L (by decide+kernel)
theorem s18_s_15:SliceProp true s18_R s18_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s18_B s14_B s14_L (by decide+kernel)
theorem s18_s_16:SliceProp true s18_R s18_T (0xff000000ff,3,[2,1,0],false):=mkSlice (w:=0) s18_B s1_B s1_L (by decide+kernel)
theorem s18_s_17:SliceProp true s18_R s18_T (0xf000f000f000f,3,[4,1,0],false):=mkSlice (w:=0) s18_B s1_B s1_L (by decide+kernel)
theorem s18_s_18:SliceProp true s18_R s18_T (0xcccccccccccccccc,5,[3,4,0,2],true):=mkSlice (w:=2) s18_B s13_B s13_L (by decide+kernel)
theorem s18_s_19:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,7,[0,4,1,3],false):=mkSlice (w:=0) s18_B s9_B s9_L (by decide+kernel)
theorem s18_s_20:SliceProp true s18_R s18_T (0x3333333333333333,7,[0,3,2,4],false):=mkSlice (w:=0) s18_B s3_B s3_L (by decide+kernel)
theorem s18_s_21:SliceProp true s18_R s18_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_22:SliceProp true s18_R s18_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_23:SliceProp true s18_R s18_T (0x303030303030303,3,[4,3,0],false):=mkSlice (w:=0) s18_B s1_B s1_L (by decide+kernel)
theorem s18_s_24:SliceProp true s18_R s18_T (0xff00ff00ff00ff,4,[1,0,2,4],false):=mkSlice (w:=0) s18_B s15_B s15_L (by decide+kernel)
theorem s18_s_25:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s18_B s16_B s16_L (by decide+kernel)
theorem s18_s_26:SliceProp true s18_R s18_T (0x333300003333,3,[2,3,0],false):=mkSlice (w:=0) s18_B s1_B s1_L (by decide+kernel)
theorem s18_s_27:SliceProp true s18_R s18_T (0x3333000033330000,3,[0,3,2],false):=mkSlice (w:=16) s18_B s0_B s0_L (by decide+kernel)
def s18_Z:List SliceD:=[(0x2200220022002200,3,[2,4],false),(0x808080808080808,3,[3,4],false),(0xa000a000a000a00,3,[1,4],false),(0x505000005050000,3,[1,3],false),(0xf000f000f000f00,4,[1,4,0],true),(0x505050505050505,4,[1,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x3300330033003300,4,[2,4,0],true),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xc0c0c0c0c0c0c0c,4,[3,4,0],true),(0xffff0000ffff,6,[2,1,3,0],false),(0xf0f00000f0f,4,[1,3,0],false),(0x8888888888888888,4,[2,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[2,1,4,3],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xff000000ff,3,[2,1,0],false),(0xf000f000f000f,3,[4,1,0],false),(0xcccccccccccccccc,5,[3,4,0,2],true),(0xf0f0f0f0f0f0f0f,7,[0,4,1,3],false),(0x3333333333333333,7,[0,3,2,4],false),(0x3030303030303030,3,[0,3,4],false),(0x5050505050505050,3,[1,3,4],false),(0x303030303030303,3,[4,3,0],false),(0xff00ff00ff00ff,4,[1,0,2,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0x333300003333,3,[2,3,0],false),(0x3333000033330000,3,[0,3,2],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact s18_s_16
 · exact s18_s_17
 · exact s18_s_18
 · exact s18_s_19
 · exact s18_s_20
 · exact s18_s_21
 · exact s18_s_22
 · exact s18_s_23
 · exact s18_s_24
 · exact s18_s_25
 · exact s18_s_26
 · exact s18_s_27
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(20,[(2,1,3)]),(24,[]),(20,[(2,0,3)]),(20,[(0,1,3)]),(11,[(1,1,2)]),(25,[]),(26,[]),(20,[(1,2,3)]),(20,[(0,1,2)]),(19,[(0,2,3)]),(27,[]),(11,[(3,0,3)]),(11,[(1,2,3)]),(20,[(2,1,2)]),(20,[(0,1,3),(3,4,0)]),(11,[(1,1,3)]),(20,[(2,0,2)]),(11,[(3,2,3)]),(20,[(0,1,2),(3,4,0)]),(20,[(0,0,3)]),(11,[(1,2,3),(2,4,0)]),(20,[(2,0,3),(3,4,1)]),(20,[(1,2,3),(0,4,0)]),(20,[(3,2,3),(3,4,0)]),(20,[(3,2,3)]),(20,[(2,0,3),(3,4,1),(2,0,5)])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[2,5,6,7,8,10,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,1,3,4,9,16,20,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[4,32,64,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def s18_QM:List Nat:=[1,2,8,16,0x200,0x10000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 50 50 0x1fff 19 13 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (180,11) else (177,11)) else (bif bt v 10 then (103,11) else (102,11))) else (bif bt v 9 then (bif bt v 10 then (98,11) else (96,11)) else (bif bt v 10 then (95,11) else (94,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (93,11) else (86,11)) else (bif bt v 10 then (67,11) else (64,11))) else (bif bt v 9 then (bif bt v 10 then (62,11) else (61,11)) else (bif bt v 10 then (60,11) else (59,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (58,11) else (57,11)) else (bif bt v 10 then (56,11) else (55,11))) else (bif bt v 9 then (bif bt v 10 then (52,11) else (51,11)) else (bif bt v 10 then (45,11) else (44,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (43,11) else (32,11)) else (63,10)) else (bif bt v 9 then (50,10) else (41,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (40,10) else (39,10)) else (bif bt v 9 then (38,10) else (37,10))) else (bif bt v 8 then (bif bt v 9 then (35,10) else (33,10)) else (bif bt v 9 then (31,10) else (30,10)))) else (bif bt v 7 then (bif bt v 8 then (36,9) else (34,9)) else (bif bt v 8 then (29,9) else (27,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (26,9) else (24,9)) else (65544,8)) else (bif bt v 7 then (65543,8) else (28,8))) else (bif bt v 6 then (bif bt v 7 then (22,8) else (21,8)) else (25,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (23,7) else (20,7)) else (bif bt v 6 then (19,7) else (17,7))) else (bif bt v 5 then (65542,6) else (65541,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (18,6) else (16,6)) else (bif bt v 5 then (15,6) else (14,6))) else (bif bt v 4 then (bif bt v 5 then (13,6) else (12,6)) else (bif bt v 5 then (10,6) else (7,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65537,5) else (11,5)) else (bif bt v 4 then (9,5) else (8,5))) else (bif bt v 3 then (bif bt v 4 then (6,5) else (5,5)) else (bif bt v 4 then (4,5) else (3,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (1,5) else (0,5)) else (65540,4)) else (bif bt v 3 then (65539,4) else (2,4))) else (65538,2)))
def s18s:=Packed.states g_in5 g_bank 10
def s18h:=Packed.hints s18_code
def s18_d_4:=s18s 2 [0x2494e9485492552e90,0x3a115]
set_option maxHeartbeats 0 in
theorem s18_l_4:LevelN true s18_T 4 s18_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s18h 3 50 [0x3322]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide+kernel)
def s18_x_4:=toC16 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4:2=s18_d_4.length:=rfl
def s18_d_5:=s18s 29 [0xe5322091f0a0e20678,0x48cdd909923b3a3245,0x819ac549032d9bd04,0x9d28f8549a24a7a045,0x1a5a37e414b4854913,0x3d491b07a8b52c1051,0x227ba71fa9b11a5e04,0xa42a4e285d4e978e09,0x52ea4ab48549253a10,0xf9ac54b42d947565b1,0x5092c8219286b20514,0x88d2f0a924aa5cf441,0x54620469f1d6]
set_option maxHeartbeats 0 in
theorem s18_l_5:LevelN true s18_T 5 s18_d_5:=levelStep_fast (nl:=2) (nx:=s18_x_4) (s18h 84 50 [0xd788b3910bde30abc9,0x991679881ad48f2649,0x36dd5539cb1357cf67,0xbed67d2a880da7a7b1,0xf74c8806c8cdb6f301,0xf4b889ce64c212e5fb,0x563]) s18_cfg s18_l_4 s18_n_4 rfl (by decide+kernel)
def s18_x_5:=toC16 s18_d_5
set_option maxHeartbeats 0 in
theorem s18_n_5:29=s18_d_5.length:=rfl
abbrev s18L6:=LevelN true s18_T 6
theorem s18g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s18_T 5 50 50 29 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s18_PM s18_QM s18_C16 s18_K16 s18_t.perms s18_x_5 Wp hs=true):s18L6 Wp:=levelStep_fast (nl:=29) (nx:=s18_x_5) hs s18_cfg s18_l_5 s18_n_5 rfl h
def s18d6_0:=s18s 40 [0x68f45071a3c0e2065e,0xca6491786b8e2f0ed0,0x891f3b0e247e17238b,0xc84c9178708247c283,0x38f238f1237021c48d,0x78ff4562d8f51e9028,0xa5e1c6fcbc086593dd,0x8fc715b2f3b11f8e11,0x9528dd528fdda8ddd9,0x76e3f37a08ae6f4917,0xbaa71fbb91b822ea57,0x44414b48a11a3d2a71,0x891b910b52d222ba4e,0x927bbb1fa81ea5c048,0x113]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s18l6_0:s18L6 s18d6_0:=s18g6 (s18h 391 50 [0x22ca05d6f31252549f,0x209b37098f47e2141e,0x800a7a7d6a027d1019,0xa9f4a4ccd4231cc110,0x885594084f6685fad7,0xe94d12735ab7d53f5a,0x2cf3220869cc1679c7,0x22b5e4e79a04afca52,0x6268954a59c03b16bf,0xaef8059c8842f8bece,0x854e6c885902b9cd6,0x8c8a824551c7e4040f,0x804c16ad9181e04426,0x341cd96a90549e267,0x25aa227b06cece5829,0x84c910985fcd3be213,0x7d8a9ce100e12df6ca,0x581ac8264884c9f627,0xeacc04899b570f3d21,0x605b3646a264ce40c8,0x6402ad5adaaf73533c,0x402d1d5d5582d180e2,0xea885c8cd775921ce0,0x351d598096cdab879,0xcc211cd5d91a89733d,0x658b679eaad05a3033,0x4c7101f1def3cef1de,0x96a881b3cf36407ad6,0xd9d9cb390290311d4,6]) (by decide+kernel)
def s18d6_1:=s18s 40 [0x65e7823f77e3d77a2f,0x88196ca1032d89920,0x1704ce8347a0440c9f,0x549a2d943520f43d4d,0x94365eec3f0450d1ec,0x91f84c8b92f2a91f09,0xe1922f099ec5e133d8,0x370990448dcaac9179,0x20a5b20414b6264f12,0x6415e396c82bc52de8,0x9bf2f1053c5b04414b,0xf045749e264469784c,0x250f52e0f5245e42a3,0x7923d043d4ba3d4917,0xa417871c82f0b5905a,29]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s18l6_1:s18L6 s18d6_1:=s18g6 (s18h 454 50 [0x32589ab879e43c7699,0xf332b20878f2f654d1,0xe0258ab2c46792549c,0x9bf22a4d7badea2809,0x883b7e187afebf1f8f,0x27a7d06027d075ab25,0x64edf91269e58800b1,0x2d1ce834559a2aeb2,0x3224708f808918e30,0x21042d1a498426789e,0x6cddf819d11bf2211c,0x6922b7e9224d3acd82,0x9e720683992d54d376,0xc6460f1c657dfd402f,0xf39ad692c150492903,0x62379e66558c884ce6,0x4ce6b6b513cecf3751,0x5202466880736de72c,0xa0d2788e0ff5ce7f3f,0xbf033e08b1e023f51,0xcf8c7c21009f1fd820,0x7a04027c7fcfcfad40,0x8fc7c48b27919f18b2,0x27f17e238828c5bd41,0xd8a610bf17ed508487,0x99b6f56a0040217e2f,0x273cf396b4028fe67,0x6cfb653fd484a0ea1e,0xc4281941d9fcf884d9,0xf116287f13261538c0,0xc1e79ce6d3ab203ac0,0x29fb8101c1f02c673f,0x96a98110a9f919209b,0x4cf0b3f98e6ae1e7ab,0x3eaace60b9d4921c66,0x14088ef7e]) (by decide+kernel)
def s18d6_2:=s18s 40 [0xde68fde58fc148246e,0x11a5e43a089eab7416,0xf96de78fcad8a2f0a,0x4e5f7a23f43f08b651,0x8fca1272fbd51fbd32,0x87197ded8fdec8fdeb,0xf1fbdd1f821c648dfd,0xc76abc916c10b927bd,0x7fb08d2f760448deab,0x577c23f537d8bfd8a1,0x917d588ffb422bf4ec,0xd0b922f822848de2a4,0x52148a1e5f18fd0b8f,0x1d0a0a939d21525]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s18l6_2:s18L6 s18d6_2:=s18g6 (s18h 369 63 [0x7f0feabd76735a801,0x8582c09633e8b3967,0x409820679ca85e02c5,0x8e4b5400c06eaa4541,0xceb5102e77bf4d5009,0x1e312ce93d6fdbe3c0,0xfa4db6e38e8a94d278,0xe41181023f4414e3f1,0xf033ca3c7904227819,0x7efbefdd3d3fb50884,0xf019b6dd6a3dc4d47f,0xfed29cd9ce118e709c,0x266efbbf94fa7e9d49,0x884f4899e23908c01e,0xb275d126980120c340,0x60d388947119f5d75a,0x1f5ab65aa078ef0ab5,0x3207c71e3ddd1e948f,0xfdfb1ee4c7e5fcbfed,0xe2154bfa1e5ff3a8f1,0xb10b80ea2e4110d889,0x7830c42e8059c962ae,0x759b6dd6a3c00cb9f2,0x4887947a7a937fdfbf,0xdad7ad22b7f5b5d59a,0xa39c221cde4f4c755a,0x4408c30da3ec40f384,0xe8459fc05d53368a68,0x89de9d5d80df7d6888,0xa58e3a2]) (by decide+kernel)
def s18d6_3:=s18s 40 [0xbe8506c9efa143867b,0x50549eca342d9438a5,0x640a2213d901525b20,0xc9ac8143866b2071cb,0x50f1ac802286b20506,0x7df28a92f1424a5e20,0x4a3e152494bc2a4929,0xc942fbe71f9453e5f2,0x450b650469790c8fd0,0x942ee5b7d23f3823fc,0x6df58fca15f2daa11f,0xed3c5fa4234bc40cf9,0xbc7e204697a929d2f3,0x465e7e6584bcfc47ef,0x3f51fa231f1614]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s18l6_3:s18L6 s18d6_3:=s18g6 (s18h 461 71 [0x8a0eefdd9d5de36fa5,0x7ef7488c088e012c5a,0xfbf78e210f829fbc9a,0x1fde6db22efddb6d30,0x11b41e31c634af9bf0,0x14d30dba880da6036d,0x8b51f6b406ea3efde3,0xc7daef49ec7a223607,0xa1ee8749811fef1b71,0xb276fe9322a8ff7a4f,0x3688749d17ee02718,0x30e311025a0e93ef70,0x577033712195832e5c,0x1d01505b6c887842e7,0xbba7513662369cd9b8,0x7defdc9c266977e5c8,0x4ee393774f7ee3c7b6,0x8229c0f12636417111,0xdcc70ca50c3297b602,0x94bd895c91819033ef,0xd944cf71e3d3ab4874,0x398b3f3d44815a85cb,0x45b3e936dbad47a69b,0x54b46c2fd263c7b27b,0x4e8764db6eb543ba6b,0xe3164f302a36de393,0x5dc47d035d63c78056,0x38e8ac4587506d6d6b,0x4d8a9a6278e2809b16,0x122079a3f514d3a4f6,0xd6ac5e2108e22ed6a9,0x62f1080757abfd6a96,0x39c036417a7747b9c9,0x9e402427d040f3174f,0x78faceb39b6d90eacc,0xe04cb7c0f12c04417c,0x20311b63c]) (by decide+kernel)
def s18d6_4:=s18s 26 [0x2bf92fbf71f963845b,0x8e296dfe8fdfd8fcb,0x33a5b7fe3de8234bd,0xf08b78a116e00c22f1,0x8d64014235b4845b2e,0xfce48fe108d2f10847,0x48fe038fe028fa018,0xf0789fe05ea8c4697a,0x20595f2d95f3c4b]
set_option maxHeartbeats 0 in
theorem s18l6_4:s18L6 s18d6_4:=s18g6 (s18h 235 78 [0xb99ea8b47c44c44f,0xca2743e0f527f3ce93,0xe233eaa23681185b3,0xde68d9181e069340b8,0x81113c0cf1229a6236,0x7009ad00bd27a69d11,0x544cf103023f4518b1,0xa1789269804c1af515,0x4502f514d362e01326,0x43c90cf8d176210bd,0x802e777d9592c988d8,0x887f89efb21300ba1e,0x5ceefb2d258a84db6c,0x2500dc4f00206744a0,0x7881edbec96cd29a75,0xa8e83c231d596dbad4,0x1e135a044c718110b,0x2809b1638e8a24587]) (by decide+kernel)
def s18_d_6:=((s18d6_0 ++ s18d6_1) ++ (s18d6_2 ++ (s18d6_3 ++ s18d6_4)))
theorem s18_l_6:s18L6 s18_d_6:=(LevelN_append (LevelN_append s18l6_0 s18l6_1) (LevelN_append s18l6_2 (LevelN_append s18l6_3 s18l6_4)))
def s18_x_6:=toC16 s18_d_6
set_option maxHeartbeats 0 in
theorem s18_n_6:186=s18_d_6.length:=by decide+kernel
abbrev s18L7:=LevelN true s18_T 7
theorem s18g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s18_T 6 50 50 186 0x1fff 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s18_PM s18_QM s18_C16 s18_K16 s18_t.perms s18_x_6 Wp hs=true):s18L7 Wp:=levelStep_fast (nl:=186) (nx:=s18_x_6) hs s18_cfg s18_l_6 s18_n_6 rfl h
def s18d7_0:=s18s 40 [0xa3891787482f0e345e,0xd1fd61f8e105d2838b,0xc80e2f8cb1fa131fc0,0xf8e3c5f0438be3b417,0x9bd1fc0f1fa251fac1,0x31f93b1f9751fc111f,0x288bc88d1794222f2b,0x8917a5222f22905e13,0x4482f02445f4508be8,0x8fe0a8fe098fc668fd,0x5c7e3947e09417c9c,0x72c7f06c7f0647f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s18l7_0:s18L7 s18d7_0:=s18g7 (s18h 781 50 [0x2b2350ba67ba2169e,0xca118eec84dcc2b177,0x525f4b13df0165c231,0xce92c5f5aa94c7e9ea,0x6965f4c2d93fd33dfd,0x42af739ebbf410098b,0x2aee79df885066afd,0xed99b1376817442a8f,0x79e53c2f7ee138e323,0x8ba2161181e1305a61,0x855d55ac1379e39c2d,0x9b55ad889854fe074,0x7bd8c99150b0107ff,0xa9ef703417daeaac06,0x47f922132879abeb01,0x34c9b2c4646c59fc0f,0xfb47d08602a0984265,0x68b5fa1e20800804ce,0x1181008bf91042c400,0xc7f77c4af5df108871,0xebbed56b40211c459c,0x5739208c7aeb4ef995,0xab659ddce40abbeefb,0x29ff22128e003dae40,0x68f3c756a805ad6098,0x2dec9ed60f30111d02,0xe759e6cd91a89cf3f3,0xf1dd43c2332078ee32,0x4ceb56cb40af63e440,0x91cd5b2353c0c914fc,0x5669cc9a7740f3c737,0xf3cf1dd1ec167252d7,0xb7b27b5d3c9498ec03,0x3a4f357646a273ce0c,0xa99c3c47bee064f19e,0x8e93ca67a0791d1311,0xb26bdca85203d83cf1,0x90480e13345113215b,0x9e703238ccb8511203,0x24a8248f7a52c3bac7,0xf7d01a1c44962669c6,0x524cf08ea4b67a804c,0xe890700880a0480447,0x701d59a718167505b3,0x59a7565ce23303d3a8,0x7572ce302ce6ff901d,0xaf3c207c251ca785d6,0x685b3bc8d4707c088e,0x80b11e1cc04bc2c3c7,0x612e7566c2508d9e38,0x1ce24b2cc4905f5355,0x5c750542a7357da031,0x101c21a4c8ad06aae0,0x2300908d4f0934dab4,0x940abc226426cb4c28,0x5b11f79e79eb036161,0x5e98ead7b5b55ad822,0xc2323878e232845b80,0x89a55962b3cf17855e,1]) (by decide+kernel)
def s18d7_1:=s18s 40 [0xf099345e2063f2f23f,0x5b8468b650d16cd482,0x7faa417811a2fe834,0x7e41c7f07c7f0747f2,0x2f94d45f133a8bc86c,0x3f13248bc0b517f56e,0x1325f20a3b20a3f556,0x8be264117c4ce82f90,0xba2f2ba3f39a2f1327,0xe8f51f8f5905dd43f2,0x8fce78fc91c82e8f51,0x520bc2a41795a8fc6b,0x48245e9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s18l7_1:s18L7 s18d7_1:=s18g7 (s18h 889 92 [0x8b6033084f3da149e,0xcf5344224a9af1898,0x8893f49ea09ea098fc,0xf7094f357d22bea01f,0x4c11ea91aed123cf77,0x9009c4b785d8c84d76,0x17c780c891402447ac,0xf666afc0f0ff03c56f,0x3d7c0cfb989efb9980,0x80a7fb784580410f5b,0x2175044e730b5f00b3,0x4091afd9e04b60b178,0x7fc449e46507033afc,0x82acd15658b24064cd,0x559a220244bff39a4c,0xd7d936d7dd9a6980ec,0x678e62d34c02ad7c02,0xa9f98e322e1444a04,0xa2260231c46648b70,0x5a65608d4293c71917,0x1cc04bc283cf1d2136,0x449693d98933c293cf,0x251d40603984f60cf5,0xc0761133c75ff6af4c,0x201019b25bce10bbe,0x366c1620868a2108e8,0xe406c0c89e71d00407,0xcd6b2d5acd54c088ec,0x66901b40bb0e6c895a,0xeb5bfe94f7f4f52973,0xcbbb4588e6f317d2db,0x739ee7c80805b17bd9,0x85af3c016d6979fcff,0xc43a9e61ddf652f7d8,0xcf305a647cf315a3e1,0xd133cd1ed47a6440f3,0x1502d04e5975eec7a,0x26c88407abdaf732e6,0x8151e2c1a8b9eeff92,0x88994d388196b4889,0x16cfb47396f7421008,0x113c1208ace2780081,0x5398359fa888151e2c,0x9150b23e7d4af73e21,0x99f12a0663131da299,0xa80141d7ff39af6ba8,0x88162d0f95080776b9,0x6d858196b6aa20507a,0x9b1921a0469a015bcd,0x482f3f9faab0194b5,0x2b11dc0fde02b10b5e,0x623d6a0065cf303350,0x271cd162d79424b3b1,0x48b711c6644f1d8658,0xf19170a2260231c466,0xa85623aca8583dd63c,0xbbfd28e713cc5523ac,0xc79c80503dd4f73902,0x914fc475739ed05a31,0x88c8d8564c046388cc,0x11228044894bdb9e25,0xaa781913e72804c890,0xfeade07d81595ab00,0x22dc02f4c73540ac3f,0xc7169eaaa460f1d598,0x531d9c647075650213,0xb444b15eb85a38c0d9,0xa254771c4cf6c4f444,0x1b3d702039c096]) (by decide+kernel)
def s18d7_2:=s18s 40 [0xe0a417f7482f94905f,0x28be8747eab47e2047,0x8f17c10a2f8ad05f20,0x47e87c7f0847e487e2,0x2885f2910be49c7e4a,0x8908bfd2217e2082fd,0x1d8b51f97b1fc43c4f,0x1922fab91fab71f8b5,0x4ac917c5c8fc718fc7,0x45fec3fec48be4ac7e,0x48be20917e9122f942,0x8913c11227c2245fe8,7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s18l7_2:s18L7 s18d7_2:=s18g7 (s18h 1177 131 [0x60268ade6e52f7d80e,0x38892260d17b9f9e06,0x140ce939e62240241,0xbbed8bdcd8ac162842,0xaa207e279b94bdf603,0xc52d07f9e6d941c806,0xad8e1f8110fd15c701,0xf96a89910a9cdad640,0x9e383f0fdaa6044290,0xb9ddf6a3948d47011c,0x2e884879e63c267211,0xac0778170b62695058,0x9ff02bed81fbc05656,0xa64065880cb1e6a815,0x34982c1505888f1849,0x58a0088e27902ce58f,0x36664ff8f208871150,0x5e077478156d3603d,0xddce48ab65b56c80db,0xb309adb6a04c7105d9,0xb3fe9aab0903de2259,0xa80667be0096598920,0xb9f91180d23ccebae9,0x21b5db3ba846037bed,0x4a9ec44f50f12cd323,0xa68904fae27e224f4a,0x227856b48f2a10b8de,0x6aa534da80d02b4db2,0x974a5ceec7f7d73929,0xb5112ce11a426438fe,0xa9ace2e5ddd60b6da6,0x51e935cfebb64a0d00,0x1ca54f73f3c0cd92de,0x5b4d373ab9f819d811,0xa878bc29b0693cf3ad,0xbcbccaf6a5e0558bda,0xb3ae735a2f40807578,0x709988d81e31d59d39,0x9854ea4b399b51cdea,0x60847281ee7e781564,0x9b884b0e962a4b0693,0x4271e9258e32020167,0x1aac01a6f1901b033e,0xaafbec47579e626760,0x26179e67211d57478e,0x67900cc2b3c8159e40,0xb273805bd9e8b002c4,0xbad75ebfafd7580e00,0xac4ab56de09de78eb0,0x8f1c1f87f55b11e1d5,0xfae700967189ad6647,0x4fa01cd93eff7d244c,0xebeb579d6a9f003cf3,0xf781db7be8f149ebcc,0x1b7be9d5db3ba847ef,0x9f849bf4a5d5d6ef99,0x7e224f4a4a9ee44ac,0x9a752583ea01f5345e,0x992eb4931c7fea9aa8,0xd6d6bac0af6a424871,0x1e911aed1c3cf1c056,0x3d26b52cb6ab6ab5c1,0x6fc0aeb49ad404b92c,0x6e232be70125af9e93,0xc0adade9894fa7f376,0xa52be7ad444b39ab01,0xdb353a52c27aa6aade,0xc7b9ddf4a5cbbbac16,0x75d6e74bfad65fcbfe,0x8ba45038f4a7a5d2db,0x55b6dd6ad5b47901f4,0x91fe94b7abdf5db26b,0x66a394a9ee7e781980,0x73abde0664050cddfb,0xfa006d6e79d6bd0c3,0xaf44aa6a96a99e2f2f,0x1c278bea9ad4b41dd,0x311d59d6baeb56b502,0x965a0e6f5380cdb6eb,0xdefe9d5d6d711e4e79,0xb0f54a054ea4a0e6d9,0x8e60a8eee7e781564,0x9f3f3c0264801b5ac1,0x10a7fa52c458e3a490,0x1679ba925960130e49,0x1061d100122a493060,0xebf1c30dd5929eba69,0xfcc7f73b076ad6c4bf,0x89eb56696dab5a0137,0x9d4d4d3718e44927ab,0xf99aaf812c8ae8804d,0x4ce202de74329ff396,12]) (by decide+kernel)
def s18d7_3:=s18s 40 [0xa3f5763f84a3f8463f,0xa142dd2285d1de3f57,0x1523f282a4be40a16f,0xfa211f944425f84e3f,0x97d138fca1c32f9c71,0x85f0450be3647e506c,0xa47e51817ca1e2fa62,0x90a45f33e3fa420bb0,0xfa478bf48117e9682f,0xe92292fc2b1fd23a25,0x78fcac8fe168fd148f,0x2020be22117e188fe1,0x8d05f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s18l7_3:s18L7 s18d7_3:=s18g7 (s18h 934 167 [0xe7b00a8e523a1ca799,0xc1e0506984c9885a79,0x9e0582c1d0368897c2,0x4494c9eae666a35c73,0x22a79e6cf9e794cd67,0xa454eeb99df62047d9,0xadcadc82f782c48f1c,0xffef17a615a3ec7d00,0x61f400f83e033ea5fc,0xe497d8797e5f64c7f8,0xe861b5bd4fb1f636f4,0xd34fa187da4c497e93,0xd9eef7433a8ca98650,0xe3d1ca446233faec08,0xed30c34fbeeb5de078,0x9679f7dfb6fbefbf7a,0xcf34972f4a7657e99f,0xf9b799166c4de9e97d,0x253c4c67e22be078c4,0x7ec7657e8a62bf233f,0x6dadd63eb6da3ebba5,0x2ad6baab48ac1e79e6,0x61874557ebbd1508c8,0xbef5d811a1e26178f2,0x4f1cdaad6c478777df,0x66daeebaed5fb3c847,0x1bffa8e8b18886fa1e,0x271236e27713cf3375,0x7df4a54eb6ef03d264,0x56e79e79936efbf6df,0x2650c373d55d40efa0,0xd064a703bf1ee94a1b,0xd8cd76c1f7dfbaef43,0xb89e07b55d500d93ae,0xa6450071c6057df7ef,0xf534e69e69ae6b9b33,0x3fda7db2741f393a69,0x58fc69a7da4ca58c58,0x4fbf69f6027ffd34ca,0x7450d936dbad47d27d,0x22c500330a0468752,0x6832f65ec42f4bdd83,0x7da0e9df5d8810c329,0x29a7deec1f7db071d0,0x7861f8e186c5022590,0x1ec5470650036dbad4,0xe4e8bdeec5efb62c75,0x6511362a69d1448b0,0x723333478e432657cf,0x16991f3ca56cf3c037,0x9d4f111e891c3cf575,0x203b443a8991812fa0,0xc635d718b5a8468bea,0x44bccf011aeb68a69,0x4475163c1c43022c5e,0x5e05621871a2f2225e,0x2fa97b91a2981f60ba,0x97b44c7085e455deef,0x4bcc88855083e1fe97,0x582a9ee97895aeb6d5,0x9e798bc0abbdde5fa4,0x1ea2f6ab9eaeb32b87,0xc077b1912a5ea4482b,0x1a8ef13c09797d5580,0xf19950b2793f333ad0,0xc1e78e62d9e112839c,0x1c652c718852232911,0xbbee42c01b9e78e00b,0xdf6aec8dbc087fde7,0x8db44a67806c88b9e4,0xbffa8c333ccdb44c70,0xa3aeb68db5d6d4fc71,0x4dd46db604bec7934d,0x6db2b6dd47511f5a2f,0x8f00da9e21b8db63c5,0xb978e3a6c]) (by decide+kernel)
def s18d7_4:=s18s 40 [0x7c678fc41e2f82105f,0x25f10a3f3108be63a1,0x8fcc2bf2f9611f982c,0xe1a8fcb18fe198fd5f,0x3fdd08bfd3717cb28f,0x22ff4845b4563f422,0x6e3fe85f4bfd0f17fa,0xa951f9c51ff438a5f8,0x85d97e11c72f99d1f,0xb5863f84b0cbeb047f,0x7f08f17c1422f90845,0x3c4f20089e3147ed0,0xab1f9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s18l7_4:s18L7 s18d7_4:=s18g7 (s18h 876 203 [0xeef778f1ec1f10b88e,0x1e43ba3cc753745003,0xf41de3c7b1582e617b,0x3882f45aec780eec78,0x9f3c500bb0eaacc2e4,0x6cf089b3343359d392,0x1b1448cb19448f0736,0x65299e00a247d8cac,0xa0c8f4638891f631e2,0x1fcf51638c798196a3,0x33303d2363c0d6a30,0xd4532ba2c01c02fa19,0x36737e725f73cf3933,0x2f1c61ff03e007373b,0x40f881805d071f1c7d,0x7c417e4f16ab6db294,0x88f0e32ba17c88d870,0xf3d5acc8e1e39b5aad,0xcf38173343359d3929,0xf6a3aa09f6cf3cf336,0x9a47c0da23079e39c6,0x1c663bd9ace53c9ee7,0x791de23484c871fd2f,0x2c6015a3a2b1e41a01,0xea3113a6d938e381dd,0x884ca563c63b6dc5b6,0x9d3607846e351a0e67,0x3c6650f1dc06c271cc,0x6ef1ddf652f7d885af,0xe1095d87315a350a64,0xc2eef1dd4c4af682b1,0xc2e63993ad58b8950e,0x17f1d5510380bc8e4c,0xf08c9e78e64c0ad75e,0x88e246473542e63aba,0xab0196abed8c81530b,0x601683593b7814d3a,0xdbb27bd909ab0188e6,0x708900a0491119e22d,0xd3230460470f3d4040,0xe533d45223d5235d76,0x11b281123c036af8f1,0x44fee7e7b1305b6d42,0x804da242788541f4,0xe47b022502b83c24d3,0x549f404f00349d75c9,0xed8c861a0400642788,0xb7188f6f02980196ab,0xc5ffc7cc78819f406d,0xe3f18d2716db8c5938,0x30fa004020905ad8c7,0xe9a6186db718b653fc,0x188718d27d0c3ea749,0x8b5ad11f12b14629a7,0x5d1e21009c69b2036,0x74d08a8ec5e3196328,0x8e30034981160d46c8,0x8f8968806da283d065,0x8911b11c370800c08,0xd4d13092cebcb3afaf,0xf888b4afa4b59d8f03,0x5dd6bcf672a2683a09,0x80592cc89b1e78c4fb,0x213fff49aff64d8846,0x9d603507c132f1897,0xfc0d712ba4f40e93a8,0x198e8065e312f41ae9,0x25a75a4c02c966baa0,0xe9a654fb61310ba9e7,0x913adbc4db6e311]) (by decide+kernel)
def s18d7_5:=s18s 27 [0xe3f58a3f37e3f8723f,0xa2d1f683c4f16e3f58,0x21f8a11f88d1f08d1f,0x8fcb38fd302279e1fe,0x56c7e98f13d648fc7b,0xf2ee3f2fe3f2fe78be,0xa11f9811fb03c4f4c3,0x15f1d95f1f9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s18l7_5:s18L7 s18d7_5:=s18g7 (s18h 522 229 [0x1e3804ebd7722d6f8e,0xaf2d6bebc22534dc8e,0x6135fd4cf5344c24b5,0x6c01f888b6af803be7,0x3ad77d903f79e7b39a,0x6cd403d22c79e380f0,0xe311e20650fb53c0b0,0xc0c46e9e0683600db6,0x839bc0178c4be816b5,0x596635aacd00b00a9a,0x93fe9aab092d27b112,0x9df3b09b7e925157b1,0x7d3d4d0101ce06fcf4,0xd44e00664e9e13809b,0x9669c9edf3f3dbe9b7,0xdb07dcf3c635874f8e,0x87c3f5dd07f08c0681,0x9898435a4d02090586,0xf69a65cbc625e934f3,0xe3583ab89d8ec2658f,0xbc0f02d6a8180ef632,0x2878e6b5cab5b40663,0x6c271d55ed5adaeba2,0x2d79e509c708932b86,0x2a11d57078eaafbec4,0x154f03247ba895026,0x806c95811003122006,0xd55849693d88903cf0,0xa0704f224a2af532d4,0x4097801b154cd0101c,0xb2901b5b4ef1031e3e,0x8ddeef03b677e1e7a,0xd7597a91b56c5e03bd,0x61943ec40d2ce87812,0xea280763b81978c4b8,0x344ae48a9e78e50364,0x88681131c23d7b5ab,0x1a1c866c271ce785d4,0x42a9189e78e509c720,0x52a59dcf098a646035,0xc4cc8a89891297b022,0xe959a6133a3141a644,0x544721a0469a01625]) (by decide+kernel)
def s18_d_7:=((s18d7_0 ++ (s18d7_1 ++ s18d7_2)) ++ (s18d7_3 ++ (s18d7_4 ++ s18d7_5)))
theorem s18_l_7:s18L7 s18_d_7:=(LevelN_append (LevelN_append s18l7_0 (LevelN_append s18l7_1 s18l7_2)) (LevelN_append s18l7_3 (LevelN_append s18l7_4 s18l7_5)))
def s18_x_7:=toC16 s18_d_7
set_option maxHeartbeats 0 in
theorem s18_n_7:227=s18_d_7.length:=by decide+kernel
def s18_d_8:=s18s 25 [0x3f343f503f443f1c3f,0x83f143f903f1323fd4,0x283f3463f243f943f8,0x3fdc3f303f103fa43f,0x43fd03f203f843fe8,0x603f3c3f4c3f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s18_l_8:LevelN true s18_T 8 s18_d_8:=levelStep_fast (nl:=227) (nx:=s18_x_7) (s18h 1369 50 [0xb2fa017d00bea85b37,0xb96cdfa637ec7196dc,0xa2db45f68bed17da2e,0xd9bd7b56f2e804597d,0xaeea6ba7a9ea6ba4b2,0x4ddb9ea7b96a7aeea7,0x5f53da7753d4a5bd17,0x7ae724c6e07ba9ee72,0xd7af45b8ec5bb39eb0,0x77402db81e00bea85,0xda2fb532b975fde084,0xabd421e965f68b6d17,0x5fbfef97f4f4bdff7e,0xd4f72d4f4ba9e97534,0xd7ae444e74c7fef373,0x7ed70025f53d22af45,0xb57f7b39f7fc45efd5,0xb56e96fa9672de057e,0x5bfa7b5ae96f5473a7,0x4ce6d7a9ed5a9a2ebd,0x4bba004b2f7fd7a580,0x175ce7b4100bb9c80e,0x582cc7a2fc700b453b,0xbc5ccbd00b6e0140f7,0x7b1e97d00bae5d768f,0xf5a5975ed7a5f0f5ec,0x795bd7bbfea596dec5,0x7a9af56edfa5aff5eb,0x9ed7b96d68bae9493d,0xa57cf44d274abf739b,0x753dce7ac5effad7bf,0xda0811ee7201525e91,0x17da2dbd17d10bae73,0x42db45f68bf1cb2ebd,0xb17bcecc073798b81e,0xf4ded37ad6d7b56f2e,0xa2fb4ded36bd37b4d6,0x520368b496024b4969,0x7a966f79ff79fa79ff,0xa740b973b16de98dea,0xf3aeb01cde20b6d165,0xbae5d760c02e805b7c,0xd00bed6b5d6de97d00,0xf3a5bfdfefa697e397,0xba61ce9ea6ba7dfefa,0x5a68b6f453a5beffa6,0xa5b4e58092eb4e9d7e,0x7a7dfd4b58b6b4b433,0x7d4f52daeb6f7dfdf,0x6de8be885b7b5d7d6b,0xba6f68bed175e8bed1,0x7990d00a9a039bcdd0,0xefb9e63fdabd37f13e,0x9ac9f38b397997fecb,0xb76ae037f7ac7ccecf,0xaafd02bf6bd751bf5b,0xf7d6fedadfdf5bfb6f,0xbfd4baf40a99e6f6f6,0xdc8cf5e393d574e5d6,0xeb5c08b3701dbb7ea0,0xaf69bf63d8f635ebff,0x226bfb6d7adf56f6bd,0x5afdb7a1cbd297d965,0x7d2b7ba6f5ca567efa,0xe6f537262bf3cda5ef,0xfa3d3703ca67cddcec,0x17a56f8fb1f4a58c86,0xbfb2fbe819cf39e4cf,0x3ec7d8d9b2372f323a,0x75b7b1d7ececfdd700,0x69bb7d8fd919fb6f6d,0xbd37b4d6ed6f69a5d3,0xe7d676f10dfb4ded36,0x636eddad61bb373b93,0x5f52ebd4099c637b1f,0x7ae44f27ace9cba915,0x95bd7ffd5b805aaeca,0x1ebd7e895cc72f0e5e,0x6bd6fab7b5ed7a4570,0x26f9bfd89645c5bf93,0xad5e4789be6fb69dbe,0x11495e46fb63d6f8b7,0x452a72b938053feab9,0xf3739be8a78c4dfaae,0xb55fa057d1eab909cd,0x25780197f21ff31ec7,0x355f5975f40cec9f24,0xca797eabbffaf5cbc9,0x9eb6e9a75d6d4b3cbe,0x4ae83815fa9cbf2fbc,0x919ebea69f6bafa034,0x37b4d2e9b55fa9c0f5,0xbda6f69b5dad6f4ded,0xaff6ae6757863f869,0x57d57003d67091b5e1,0x15d9ab6733abdd4e67,0xbd3f87dbd66d7aed69,0x6993d5e55d7a61f2c6,0xbd7b5bd6f5bd696d6a,0xda9d9be27fd39215e4,0xe1feb5a9a61f8d3a69,0x90d63387df4e1f6b43,0xad233a67e74dadaede,0x3099c037acde80dd1d,0x9ca5d489afa975e819,0xf9eadcadaeb00b12ca,0xa09eb5d83023d2b7ab,0xf580ded6d31dbd8d7a,0x7f725d65e6ffd603a8,0xd7addeef7f3d6deef7,0xea0f5d36b86767afa1,0xafc9395e005df9cff9,0x338439a7aebf33b484,0xb6bc9ddf2677786efa,0xf38619b9c353386dae,0x9bd6a8f5b5a4270c32,0xadecd6f4ded37b4d2d,0xd3099d4d51dadaf5d9,0x8d0234d00b12d59cac,0x1a839]) s18_cfg s18_l_7 s18_n_7 rfl (by decide+kernel)
def s18_x_8:=toC16 s18_d_8
set_option maxHeartbeats 0 in
theorem s18_n_8:25=s18_d_8.length:=rfl
def s18_d_9:=s18s 1 [31]
set_option maxHeartbeats 0 in
theorem s18_l_9:LevelN true s18_T 9 s18_d_9:=levelStep_fast (nl:=25) (nx:=s18_x_8) (s18h 32 50 [0xf6f6f6faedf5dbb7b7,0xdfadfadfadebb7eb76,0x3adedf5fb5fb5fb5fa]) s18_cfg s18_l_8 s18_n_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 10 := lowSearch s18_B s18_l_9 (by decide +kernel)

def s19_T:Nat:=0x2c2c2c2c2c2c2c2c
def s19_R:List Nat:=[0,1,2]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s19_B s2_B s2_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s19_s_0
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[4,8,32]
def s19_QM:List Nat:=[1,2,16,64,0x80]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 1 1 31 3 5 32 0x421 0x7fff s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s19s:=Packed.states g_in3 g_bank 10
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 1 [7]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 2 1 [1]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T:Nat:=0x2828282828282828
def s20_R:List Nat:=[0,1,2]
def s20_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s20_B s2_B s2_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[8,32]
def s20_QM:List Nat:=[1,2,4,16,64,0x80]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 1 63 2 6 64 65 0xfff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s20s:=Packed.states g_in3 g_bank 10
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 1 [7]
set_option maxHeartbeats 0 in
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s20h 2 1 [1]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T:Nat:=0x2cc82cc82cc82cc8
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xaa00aa00aa00aa00,3,[1,2],false):=mkSlice (w:=9) s21_B s2_B s2_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s21_B s19_B s19_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s21_B s2_B s2_L (by decide+kernel)
theorem s21_s_3:SliceProp true s21_R s21_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s21_B s19_B s19_L (by decide+kernel)
theorem s21_s_4:SliceProp true s21_R s21_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s21_B s8_B s8_L (by decide+kernel)
theorem s21_s_5:SliceProp true s21_R s21_T (0xa0a0a0a0a0a0a0a0,3,[1,3],false):=mkSlice (w:=5) s21_B s2_B s2_L (by decide+kernel)
theorem s21_s_6:SliceProp true s21_R s21_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s21_B s20_B s20_L (by decide+kernel)
theorem s21_s_7:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s21_B s5_B s5_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xaa00aa00aa00aa00,3,[1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x4444444444444444,3,[2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
 · exact s21_s_3
 · exact s21_s_4
 · exact s21_s_5
 · exact s21_s_6
 · exact s21_s_7
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[3,6,7,10,11,13],[0,1,2,4,5,8,9,12,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[8,64,0x80,0x400,0x800,0x2000]
def s21_QM:List Nat:=[1,2,4,16,32,0x100,0x200,0x1000,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 8 8 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65540,5) else (8,5)) else (65541,4)) else (bif bt v 3 then (65539,4) else (5,4))) else (bif bt v 2 then (bif bt v 3 then (2,4) else (0,4)) else (65538,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (4,3)) else (bif bt v 2 then (3,3) else (1,3))))
def s21s:=Packed.states g_in4 g_bank 10
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 6 [0xb1f4880ac7c8fc3b1f,0x1da3e906193ac]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s21h 6 8 [0xb3b51707]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide+kernel)
def s21_x_4:=toC16 s21_d_4
set_option maxHeartbeats 0 in
theorem s21_n_4:6=s21_d_4.length:=rfl
def s21_d_5:=s21s 3 [0x907c618fa01f]
set_option maxHeartbeats 0 in
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nl:=6) (nx:=s21_x_4) (s21h 48 8 [0x5465634992000e813,0x27995994fac03e403a,0x8045c1706eb]) s21_cfg s21_l_4 s21_n_4 rfl (by decide+kernel)
def s21_x_5:=toC16 s21_d_5
set_option maxHeartbeats 0 in
theorem s21_n_5:3=s21_d_5.length:=rfl
def s21_d_6:=s21s 1 [15]
set_option maxHeartbeats 0 in
theorem s21_l_6:LevelN true s21_T 6 s21_d_6:=levelStep_fast (nl:=3) (nx:=s21_x_5) (s21h 18 8 [0x126526406fad981d]) s21_cfg s21_l_5 s21_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T:Nat:=0x2ee02ee02ee02ee0
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s22_B s2_B s2_L (by decide+kernel)
theorem s22_s_1:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s22_B s0_B s0_L (by decide+kernel)
theorem s22_s_2:SliceProp true s22_R s22_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s22_B s0_B s0_L (by decide+kernel)
def s22_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s22_s_0
 · exact s22_s_1
 · exact s22_s_2
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[32,64,0x80,0x200,0x400,0x800,0x2000]
def s22_QM:List Nat:=[1,2,4,8,16,0x100,0x1000,0x4000,0x8000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 3 3 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65539,3)) else (bif bt v 2 then (65538,3) else (65537,3))) else (bif bt v 1 then (2,2) else (1,2)))
def s22s:=Packed.states g_in4 g_bank 10
def s22h:=Packed.hints s22_code
def s22_d_4:=s22s 1 [0x241f]
set_option maxHeartbeats 0 in
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s22h 1 3 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide+kernel)
def s22_x_4:=toC16 s22_d_4
set_option maxHeartbeats 0 in
theorem s22_n_4:1=s22_d_4.length:=rfl
def s22_d_5:=s22s 1 [15]
set_option maxHeartbeats 0 in
theorem s22_l_5:LevelN true s22_T 5 s22_d_5:=levelStep_fast (nl:=1) (nx:=s22_x_4) (s22h 7 3 [0xa2fe97]) s22_cfg s22_l_4 s22_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T:Nat:=0x88e088e088e088e0
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s23_B s4_B s4_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_2:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s23_B s1_B s1_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,3,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
 · exact s23_s_2
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[5,6,7,11,15],[0,1,2,3,4,8,9,10,12,13,14])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[32,64,0x80,0x800,0x8000]
def s23_QM:List Nat:=[1,2,4,8,16,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 3 3 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65540,4) else (4,4)) else (65544,3)) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s23s:=Packed.states g_in4 g_bank 10
def s23h:=Packed.hints s23_code
def s23_d_2:=s23s 2 [0x59b808891e021]
set_option maxHeartbeats 0 in
theorem s23_l_2:LevelN true s23_T 2 s23_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 3 [0]) s23_cfg (LevelN_nil true s23_T 1) rfl rfl (by decide+kernel)
def s23_x_2:=toC16 s23_d_2
set_option maxHeartbeats 0 in
theorem s23_n_2:2=s23_d_2.length:=rfl
def s23_d_3:=s23s 8 [0x8232463bab011a2f1b,0x668f0c3c046b2c6f04,0xc0d88d]
set_option maxHeartbeats 0 in
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nl:=2) (nx:=s23_x_2) (s23h 4 3 [0xe429]) s23_cfg s23_l_2 s23_n_2 rfl (by decide+kernel)
def s23_x_3:=toC16 s23_d_3
set_option maxHeartbeats 0 in
theorem s23_n_3:8=s23_d_3.length:=rfl
def s23_d_4:=s23s 6 [0x1f1863f207f50fb21f,0x300db6]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=8) (nx:=s23_x_3) (s23h 15 3 [0x2954ae0f31a62]) s23_cfg s23_l_3 s23_n_3 rfl (by decide+kernel)
def s23_x_4:=toC16 s23_d_4
set_option maxHeartbeats 0 in
theorem s23_n_4:6=s23_d_4.length:=rfl
def s23_d_5:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_5:LevelN true s23_T 5 s23_d_5:=levelStep_fast (nl:=6) (nx:=s23_x_4) (s23h 20 3 [0x7c451f31c7cc91]) s23_cfg s23_l_4 s23_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T:Nat:=0xef20ef20ef20ef2
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s24_B s2_B s2_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s24_B s19_B s19_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s24_B s1_B s1_L (by decide+kernel)
theorem s24_s_3:SliceProp true s24_R s24_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s24_B s0_B s0_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false),(0x3333333333333333,3,[0,2,3],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
 · exact s24_s_3
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,16,32,64,0x80,0x200,0x400,0x800]
def s24_QM:List Nat:=[1,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 4 4 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65540,3)) else (bif bt v 2 then (65539,3) else (65538,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (0,3)) else (65537,2)))
def s24s:=Packed.states g_in4 g_bank 10
def s24h:=Packed.hints s24_code
def s24_d_4:=s24s 3 [0x1087fa0faa1d]
set_option maxHeartbeats 0 in
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s24h 4 4 [0xba87]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide+kernel)
def s24_x_4:=toC16 s24_d_4
set_option maxHeartbeats 0 in
theorem s24_n_4:3=s24_d_4.length:=rfl
def s24_d_5:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nl:=3) (nx:=s24_x_4) (s24h 13 4 [0x3180a1a125d4a]) s24_cfg s24_l_4 s24_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T:Nat:=0xaac8aac8aac8aac8
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
def s25_Z:List SliceD:=[]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=fun _ h=>by cases h
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide+kernel)
def s25_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000,0x8000]
def s25_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x4000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (_:Nat):Nat×Nat:=(65536,65536)
def s25s:=Packed.states g_in4 g_bank 10
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 0 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T:Nat:=0xef2f2c00ef2f2c0
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_1:SliceProp true s26_R s26_T (0x8800880088008800,3,[2,4],false):=mkSlice (w:=11) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_2:SliceProp true s26_R s26_T (0x8888000088880000,3,[2,3],false):=mkSlice (w:=19) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_3:SliceProp true s26_R s26_T (0x4400440044004400,3,[2,4],false):=mkSlice (w:=10) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_4:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f,6,[3,4,0,1],false):=mkSlice (w:=0) s26_B s23_B s23_L (by decide+kernel)
theorem s26_s_5:SliceProp true s26_R s26_T (0x3333333333333333,6,[0,2,3,4],false):=mkSlice (w:=0) s26_B s22_B s22_L (by decide+kernel)
theorem s26_s_6:SliceProp true s26_R s26_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s26_B s24_B s24_L (by decide+kernel)
theorem s26_s_7:SliceProp true s26_R s26_T (0x4444000044440000,3,[2,3],false):=mkSlice (w:=18) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_8:SliceProp true s26_R s26_T (0xa0a0a0a0a0a0a0a,4,[3,4,1],false):=mkSlice (w:=1) s26_B s4_B s4_L (by decide+kernel)
theorem s26_s_9:SliceProp true s26_R s26_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s26_B s24_B s24_L (by decide+kernel)
theorem s26_s_10:SliceProp true s26_R s26_T (0xf000f000f000f00,3,[4,0,1],false):=mkSlice (w:=8) s26_B s1_B s1_L (by decide+kernel)
theorem s26_s_11:SliceProp true s26_R s26_T (0x1010101010101010,3,[3,4],false):=mkSlice (w:=4) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_12:SliceProp true s26_R s26_T (0xffff0000ffff,4,[2,3,0,1],false):=mkSlice (w:=0) s26_B s25_B s25_L (by decide+kernel)
theorem s26_s_13:SliceProp true s26_R s26_T (0xff00ff00ff00ff,4,[2,4,0,1],false):=mkSlice (w:=0) s26_B s25_B s25_L (by decide+kernel)
theorem s26_s_14:SliceProp true s26_R s26_T (0xf0f00000f0f0000,3,[3,0,1],false):=mkSlice (w:=16) s26_B s1_B s1_L (by decide+kernel)
theorem s26_s_15:SliceProp true s26_R s26_T (0xaaaa0000aaaa,3,[2,3,1],false):=mkSlice (w:=1) s26_B s1_B s1_L (by decide+kernel)
theorem s26_s_16:SliceProp true s26_R s26_T (0x3300330033003300,3,[0,2,4],false):=mkSlice (w:=8) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_17:SliceProp true s26_R s26_T (0x5500550055005500,4,[1,2,4],false):=mkSlice (w:=8) s26_B s19_B s19_L (by decide+kernel)
theorem s26_s_18:SliceProp true s26_R s26_T (0xaa00aa00aa00aa,3,[2,4,1],false):=mkSlice (w:=1) s26_B s1_B s1_L (by decide+kernel)
theorem s26_s_19:SliceProp true s26_R s26_T (0x3333000033330000,3,[0,2,3],false):=mkSlice (w:=16) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_20:SliceProp true s26_R s26_T (0x5555555555555555,7,[1,2,3,4],false):=mkSlice (w:=0) s26_B s21_B s21_L (by decide+kernel)
theorem s26_s_21:SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false):=mkSlice (w:=1) s26_B s9_B s9_L (by decide+kernel)
theorem s26_s_22:SliceProp true s26_R s26_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s26_B s19_B s19_L (by decide+kernel)
theorem s26_s_23:SliceProp true s26_R s26_T (0x5050505050505050,4,[1,3,4],false):=mkSlice (w:=4) s26_B s8_B s8_L (by decide+kernel)
theorem s26_s_24:SliceProp true s26_R s26_T (0x1111111111111111,4,[2,3,4],false):=mkSlice (w:=0) s26_B s20_B s20_L (by decide+kernel)
def s26_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0x8800880088008800,3,[2,4],false),(0x8888000088880000,3,[2,3],false),(0x4400440044004400,3,[2,4],false),(0xf0f0f0f0f0f0f0f,6,[3,4,0,1],false),(0x3333333333333333,6,[0,2,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x4444000044440000,3,[2,3],false),(0xa0a0a0a0a0a0a0a,4,[3,4,1],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xf000f000f000f00,3,[4,0,1],false),(0x1010101010101010,3,[3,4],false),(0xffff0000ffff,4,[2,3,0,1],false),(0xff00ff00ff00ff,4,[2,4,0,1],false),(0xf0f00000f0f0000,3,[3,0,1],false),(0xaaaa0000aaaa,3,[2,3,1],false),(0x3300330033003300,3,[0,2,4],false),(0x5500550055005500,4,[1,2,4],false),(0xaa00aa00aa00aa,3,[2,4,1],false),(0x3333000033330000,3,[0,2,3],false),(0x5555555555555555,7,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0x5050505050505050,4,[1,3,4],false),(0x1111111111111111,4,[2,3,4],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s26_s_0
 · exact s26_s_1
 · exact s26_s_2
 · exact s26_s_3
 · exact s26_s_4
 · exact s26_s_5
 · exact s26_s_6
 · exact s26_s_7
 · exact s26_s_8
 · exact s26_s_9
 · exact s26_s_10
 · exact s26_s_11
 · exact s26_s_12
 · exact s26_s_13
 · exact s26_s_14
 · exact s26_s_15
 · exact s26_s_16
 · exact s26_s_17
 · exact s26_s_18
 · exact s26_s_19
 · exact s26_s_20
 · exact s26_s_21
 · exact s26_s_22
 · exact s26_s_23
 · exact s26_s_24
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(5,[(0,2,3)]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(4,[(0,0,1)]),(4,[(2,2,3)]),(18,[]),(19,[]),(20,[]),(21,[]),(20,[(0,2,3)]),(22,[]),(21,[(0,2,3)]),(9,[(3,2,3)]),(9,[(2,1,2)]),(23,[]),(6,[(3,2,3)]),(4,[(2,0,3)]),(4,[(2,1,3)]),(20,[(0,1,3)]),(20,[(0,1,2)]),(6,[(2,1,2)]),(24,[]),(9,[(1,2,3)]),(4,[(0,0,3)]),(4,[(0,1,3)]),(4,[(2,1,3),(3,4,0)]),(20,[(0,1,3),(3,4,2)]),(20,[(0,1,2),(3,4,3)]),(6,[(1,2,3)]),(4,[(2,0,3),(3,4,1)]),(20,[(0,2,3),(3,4,1)]),(20,[(0,1,2),(0,4,3)])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[6,7,9,12,13,14,15,17,20,21,22,23,25,26,27],[0,1,2,3,4,5,8,10,11,16,18,19,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[64,0x80,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def s26_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x800,0x10000,0x40000,0x80000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 48 48 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (193,12) else (178,12)) else (bif bt v 11 then (177,12) else (176,12))) else (bif bt v 10 then (bif bt v 11 then (173,12) else (161,12)) else (bif bt v 11 then (151,12) else (150,12)))) else (bif bt v 9 then (bif bt v 10 then (191,11) else (186,11)) else (bif bt v 10 then (182,11) else (181,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (180,11) else (179,11)) else (bif bt v 10 then (159,11) else (158,11))) else (bif bt v 9 then (bif bt v 10 then (152,11) else (148,11)) else (bif bt v 10 then (139,11) else (137,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (134,11) else (115,11)) else (bif bt v 10 then (112,11) else (111,11))) else (bif bt v 9 then (bif bt v 10 then (108,11) else (102,11)) else (bif bt v 10 then (100,11) else (99,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (95,11) else (93,11)) else (bif bt v 10 then (85,11) else (84,11))) else (bif bt v 9 then (bif bt v 10 then (82,11) else (79,11)) else (bif bt v 10 then (78,11) else (77,11)))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (76,11) else (75,11)) else (bif bt v 10 then (74,11) else (73,11))) else (bif bt v 9 then (bif bt v 10 then (72,11) else (71,11)) else (bif bt v 10 then (70,11) else (69,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (68,11) else (64,11)) else (bif bt v 10 then (61,11) else (60,11))) else (bif bt v 9 then (bif bt v 10 then (58,11) else (57,11)) else (bif bt v 10 then (56,11) else (55,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (53,11) else (52,11)) else (bif bt v 10 then (51,11) else (50,11))) else (bif bt v 9 then (bif bt v 10 then (49,11) else (48,11)) else (bif bt v 10 then (45,11) else (41,11)))) else (bif bt v 8 then (bif bt v 9 then (44,10) else (43,10)) else (bif bt v 9 then (42,10) else (40,10)))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (39,10) else (35,10)) else (38,9)) else (bif bt v 8 then (37,9) else (36,9))) else (bif bt v 7 then (bif bt v 8 then (34,9) else (33,9)) else (bif bt v 8 then (32,9) else (29,9)))) else (bif bt v 6 then (bif bt v 7 then (65543,8) else (31,8)) else (bif bt v 7 then (30,8) else (28,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (27,8) else (26,8)) else (bif bt v 7 then (25,8) else (22,8))) else (bif bt v 6 then (bif bt v 7 then (21,8) else (11,8)) else (65544,7))) else (bif bt v 5 then (bif bt v 6 then (65541,7) else (24,7)) else (bif bt v 6 then (23,7) else (20,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (19,7) else (18,7)) else (bif bt v 6 then (17,7) else (7,7))) else (bif bt v 5 then (65542,6) else (65536,6))) else (bif bt v 4 then (bif bt v 5 then (16,6) else (15,6)) else (bif bt v 5 then (14,6) else (13,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (10,6) else (9,6)) else (bif bt v 5 then (8,6) else (6,6))) else (bif bt v 4 then (bif bt v 5 then (5,6) else (3,6)) else (65537,5))) else (bif bt v 3 then (bif bt v 4 then (12,5) else (4,5)) else (65540,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65539,4) else (2,4)) else (65538,3)) else (bif bt v 2 then (1,3) else (0,3))))
def s26s:=Packed.states g_in5 g_bank 10
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 5 [0x25874cc49ab4cf480,0x2306b3cc80961d531,0x143d23]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 1 48 [4]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
def s26_x_3:=toC16 s26_d_3
set_option maxHeartbeats 0 in
theorem s26_n_3:5=s26_d_3.length:=rfl
abbrev s26L4:=LevelN true s26_T 4
theorem s26g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s26_T 3 48 48 5 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s26_PM s26_QM s26_C16 s26_K16 s26_t.perms s26_x_3 Wp hs=true):s26L4 Wp:=levelStep_fast (nl:=5) (nx:=s26_x_3) hs s26_cfg s26_l_3 s26_n_3 rfl h
def s26d4_0:=s26s 40 [0x81435a61e310a1ac78,0x4126055bd212b4cf47,0xcc9815698824d88156,0x3d21050a312e02ade0,0x21cd498123133261d3,0x1cd4b0439d7352c27a,0xb44e4b0439e3502582,0x2f4d48cd60bd3c2c48,0xe2b4e4b05e9e350258,0x2b4e4b0569d9392c27,0x4b4cd4b056b0390258,0x82dce48d560b73c2c7,0x7a4fcccb05bb039025,0x176824c09608f41022,0x8323025860ccc9812c,0x18359e5c04b3c19811,0x66644694b49812d533,0x44664c096b9981223a,0x733025b28bc21011d5,0x188123]
set_option maxHeartbeats 0 in
theorem s26l4_0:s26L4 s26d4_0:=s26g4 (s26h 23 48 [0xd9f90bd0bf41d04825,0x3d90cf974f]) (by decide+kernel)
def s26d4_1:=s26s 16 [0xca08ea9a331851ca5c,0x91c143f239db043dc,0x98288a470510c8e0a2,0x69496b6e614e91a52,0x8e98eecc31add984b3,0xccc239d3f44747223c,0x511fc1951]
set_option maxHeartbeats 0 in
theorem s26l4_1:s26L4 s26d4_1:=s26g4 (s26h 2 48 [0x19c]) (by decide+kernel)
def s26_d_4:=(s26d4_0 ++ s26d4_1)
theorem s26_l_4:s26L4 s26_d_4:=(LevelN_append s26l4_0 s26l4_1)
def s26_x_4:=toC16 s26_d_4
set_option maxHeartbeats 0 in
theorem s26_n_4:56=s26_d_4.length:=by decide+kernel
abbrev s26L5:=LevelN true s26_T 5
theorem s26g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s26_T 4 48 48 56 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s26_PM s26_QM s26_C16 s26_K16 s26_t.perms s26_x_4 Wp hs=true):s26L5 Wp:=levelStep_fast (nl:=56) (nx:=s26_x_4) hs s26_cfg s26_l_4 s26_n_4 rfl h
def s26d5_0:=s26s 40 [0x8f8286b1705082ac7c,0xad30f5881563d02ade,0x6214238f8981563302,0x420e99e8f828474c3e,0xbc9b1021c864c0877a,0xe0cc9810e9886048c4,0x4b043968a0ac2c021d,0xf4b121d73d2c27a90f,0x2f4b4b121e3d025890,0x85908f1e812c847a58,0xfdd1e960ad2d143585,0x4b1d1e963a3b27a584,0xf4b05b96963a607a0,0x84fcf8b34303d0259a,0xcb2249796fac2e2df5,0x3f3b13d27e5e58b4cb,0x5ac2f2c27ec0ec0961,34]
set_option maxHeartbeats 0 in
theorem s26l5_0:s26L5 s26d5_0:=s26g5 (s26h 191 48 [0xfa7c16d0a7cb815017,0x593cfb9f92cfa28533,0x96ca67edf34f9629f8,0xf73f338bf9c967e5b1,0x9929e7e2fa5f85b785,0x97b6d0065a6550f3e7,0x1e76b61665f96db18b,0xa10b2afcb4090af8b6,0x200f1afda0b8a01c38,0x685cb816dbe98d40ce,0x16c3cf2d62b1e76b6d,0x1cd085837e5a03375f,0xef8601db6fda0b880e,0x26fc12db60a6150090,0x2d805df6018b]) (by decide+kernel)
def s26d5_1:=s26s 40 [0x5c2b09e9f012c3b276,0x9e9b962d12f2e1585c,0x356179613d3c6e04b0,0x9608f3d025875cdd1,0x199644f2f02582ecf4,0xe1831f2c3065e4c096,0x8684b8b228979617f2,0xf178123b2f2c8a65e5,0x439e37024421cdc8ec,0x5ea23723317a88f888,0x8123d2f0bd4478dc08,0x3b02442b4ec8f5817,0x23b23516e88f88856b,0xd52f0b744c0ec085ba,0x8f4486c423d11e812,0x96b97936204890c981,0xc0914c432217730f40,0x98122176864]
set_option maxHeartbeats 0 in
theorem s26l5_1:s26L5 s26d5_1:=s26g5 (s26h 123 62 [0xf8042dbd0585401984,0x5ef95febe2092d805d,0xe6a7e7fcff7dafedfb,0x223f921fc07f27df7b,0x3f61802817203f96db,0xe4b40151985414c6a4,0x5a033428e8505abe57,0x77c74dbe16f8dfebf2,0x8f7e00a25e3f0144b8,0x8c7e4fc5b2d80a65db,0x7dfa7f09f]) (by decide+kernel)
def s26d5_2:=s26s 40 [0x4b839c66970122f066,0x5417810cd547c1b633,0x9b102508605154bc61,0x51f0128f066048dc8c,0xcd17810e5f47c04395,0x810e734765ca68bcb8,0xa2f021b668dcb9cd17,0x605164bc0a2b978c29,0x302176690c9b102348,0x1d31db0467046bc199,0x783382403dcca09749,0x12eb23a630a08ce090,0xf39828b65704abc19c,0xb987311e8fcaf8a908,0xf04b6caf311f95e90b,0x49e63108f35828ba4,0x6613cc0bb986b11e9,9]
set_option maxHeartbeats 0 in
theorem s26l5_2:s26L5 s26d5_2:=s26g5 (s26h 118 86 [0x426be79aa111f8c28c,0x3b5e4cfb5dbb3d7d73,0xd94cf3f433fbaa17d9,0xa85433c0184740576e,0xd03382b6585353d2aa,0x96d8e71f46d8bc6dab,0xbe96edaaaf42c77073,0x63b919f959fdbb72dd,0x33a7c2c0cf0bcfc3e1,20]) (by decide+kernel)
def s26d5_3:=s26s 33 [0x199c50a432e825ba4f,0x8678c23f8be3d4c092,0xdb30b60a3191d31879,0x1dd339dd985b8ca3f5,0xa67a33a611fe8ce981,0x9c10f7f465472088e9,0x296d3025de6505e3d1,0x8211e3dcce6947788d,0x67c4087b99c11d323,0x89867043de619f102f,0x21ee2ecce08ea91c17,0x825b3e0ce0bc467338,0x3828d7e0ce0bc46933,0x28dfe0ce0bc46d3]
set_option maxHeartbeats 0 in
theorem s26l5_3:s26L5 s26d5_3:=s26g5 (s26h 125 98 [0xa3015b771599cbbe85,0x60bf770aaab9e732aa,0x51557a45f28bf85999,0x45414f415b915fcbf0,0xe3fcede47d1b79aaaf,0xb55592fe5bcae78f9f,0xc8e7cfbe93af3e9ded,0xf9e5dc57fefaee4b79,0x564b725b1cc9b9f3a7,0xe7aef2aaac215bb915,14]) (by decide+kernel)
def s26_d_5:=((s26d5_0 ++ s26d5_1) ++ (s26d5_2 ++ s26d5_3))
theorem s26_l_5:s26L5 s26_d_5:=(LevelN_append (LevelN_append s26l5_0 s26l5_1) (LevelN_append s26l5_2 s26l5_3))
def s26_x_5:=toC16 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5:153=s26_d_5.length:=by decide+kernel
abbrev s26L6:=LevelN true s26_T 6
theorem s26g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s26_T 5 48 48 153 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s26_PM s26_QM s26_C16 s26_K16 s26_t.perms s26_x_5 Wp hs=true):s26L6 Wp:=levelStep_fast (nl:=153) (nx:=s26_x_5) hs s26_cfg s26_l_5 s26_n_5 rfl h
def s26d6_0:=s26s 40 [0xd4ab179c562d14ac5a,0x7b7562f18ac5e1158b,0x2f563c5e4d58bc0ab1,0xcbd1c47c5047172b30,0x2f4731f17d1c5e1c21,0x28638b82f47178a28e,0x558e2f0e15a5e8ea3e,0x6e38bc424717a3b8f8,0xf8284717050821c7c1,0xd30fd8810e3f021de8,0xb51e47c9810e33021,0x417a92c2f2c705a28b,0x242d2cdc5e30b0bcb0,0x58e8b4b211696]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l6_0:s26L6 s26d6_0:=s26g6 (s26h 508 48 [0x740652f42531a82bd0,0x43a1a02985004c084,0x504026e8047419a226,0x8b40a849814e1d1501,0xb4145b2730282f0496,0x6c8200518add1985a5,0xcf3ed04125b2d152d9,0xa6f76b401602db4330,0x29efd2d006016db1a3,0xb8faf4af69bd4756b3,0x5e404adb7dbe4135e6,0xe4094d7d71b51f47fb,0x6a32b61457f5e95cd4,0x4dea3ab416bc96f7a0,0xfb7c83366cc7d7a57b,0xcf31b61f87c48115b6,0x4cafebd2b8a61e8126,0xcc0b64b7bd014d0ad8,0x940c31d72e4b353f33,0xcc3b4c3ea69f1533cc,0x41d72805999fcf8316,0x16dcf3b3e0f3e7995a,0xd942e79b9f8be17c16,0x32bf97f3653cfb2897,0xa320315fd7a5785053,0x83d05509044c2a6206,0xa0cc080782424c8812,0x9c0543405990050530,0x403c0cd2226243a0b4,0x54440144401400544,0x8041ca1e070f23349c,0x891ef2820fc06083a0,0xe814100f2842c28282,0x8041ca1e070f0b0bd,0x6d78282f02820e6983,0x566286]) (by decide+kernel)
def s26d6_1:=s26s 40 [0xec979613f2f2cd05a,0xc2f2c3ae5e584f4bcb,0x605e5878bc99617812,0x43978a0a22e23b1f2c,0x89111e3f024888fc88,0x47b1f17d445e45688b,0x508fc2f51178a2a22f,0x8b88f47c8a11e3f024,0x9d223f2215a5e2868,0x117862a22e3a44c0fc,0x45e21288bd1f47c2ad,0x2d0c0fc091683f0b74,0xf620488fc0847a23f2,0x23302442ecfc0914c3,0x2fe88b91fc7c9812]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l6_1:s26L6 s26d6_1:=s26g6 (s26h 552 77 [0x171056628f40439710,0x24077c43de2a73de88,0xe1e2205c14400acc50,0x482eff0550acd3840,0xc35f143b5e8817110a,0x6e04fc02c98fd9846b,0xd502c8c183876440b8,0x6100c6280cdc1981da,0x37cfd60a2d01cb68ce,0x3d67a7e0a31fc3f7be,0x96b3428c56e8cdcfdb,0xc17ed0412161441207,0x3070edc1987314130,0x33f669be92b552dd8a,0x103879c241d0bd1a73,0xc275a3ffbeaa5bf428,0x45b587185851f5e830,0xe0f6edc8051fb4c8bd,0xcb8875958747c6d120,0xa35fb066b438aeb879,0xf15570b3da2d02d125,0xa9de80c1ebd00ce6e6,0xaa81c38a8201495e81,0xae842aa1d7c41a8283,0x1be6fdad6605c00f25,0xdfb7ec1c0803871038,0xa2df0fd0acc51f5e84,0x41cdcde4030fda645e,0xb887dbe1e1fb6d1200,0xd0efe092d0e3df879c,0xb73efc2cf68b40819a,0x29817a0307af4033db,0x1d53070f6da89b57a0,0xd742145007e680a634,0x887e39e5b202e00792,0x47e19e07018070f183,0x96d2ebf77e03862b85,0xc67b4bda217b40e781,0xea0bf050a39c1dacdf,0x214140ce39d33ae735,0x2a635ea2bf7507af4]) (by decide+kernel)
def s26d6_2:=s26s 40 [0x73978a0cd2e1a1445c,0x3e0cd545c5036cbca0,0x42a3f1850a8f94942a,0xe0819a5c186334b809,0x334bdb866970898cd2,0x831f2833e5a9023e04,0xa09c4554178efa8274,0x11f2810a5a90a3e22a,0xac2bd4178f0a82b2f,0x940bd2f17d505e15ea,0x8f47e502dcbc2ad417,0x93025066c40941f812,0x1caa8b850729711b8f,0xcd178739a2f021ca5e,0x6151a3e525468f836]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l6_2:s26L6 s26d6_2:=s26g6 (s26h 405 104 [0x217a00a02635ea14d4,0x40d40204b240622615,0x4116480b4d7cd9b35,0x2d906ecf5e4ccd034c,0x832fd00208b040081,0x929f7de9efa2021198,0x229f44d30c080b4809,0xf330042162de004a25,0x5e84098c201065e6da,0x6453812f5040282241,0x7a82c680b22f41530c,0xa5bdb9280986045387,0x45b013228338041968,0x5e80c1ebd08c0a330b,0xcf5e80cc4154c4060f,0xaf40677af415485e80,0x202987a0307af40587,0xe81a6a5e80cf5e80b6,0x17bde81a80bd016ef5,0x93f405312f43d1cc,0xe461cc580852e26982,0x7dffaeddcf53dfa73c,0x882c54021cb6533f,0x804396d1d302f402f5,0x63307fa5e80cf5e802,0x8cf7150011458281fc,0x885555423028cc2d16,0x8d2c08c2d9a3ff034a,0x47f068d88366d50540,0x5440d811e580047172,0x2af260da2026c17a1,0]) (by decide+kernel)
def s26d6_3:=s26s 40 [0xa448fa438f812a347e,0x5344e22a68bc77cd13,0xf09a2b2f31f48b1f11,0x345e15e68ac2bcd178,0xe0508d1f85e9a2f17d,0xe68bc2acd17a11a3c7,0xed06981f8168347e16,0x47e046bd1f81187347,0x23466042ecd1fb1023,0xe488fe478fe468f930,0x9263f1f2c0ae087c95,0xc117d229e278248a4f,0x91fa60480ce76c7e76,0x4b8fe4a8fd00f72eae,0x77ca136]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l6_3:s26L6 s26d6_3:=s26g6 (s26h 359 137 [0x34b771fc0120582cf7,0x552153615023cb7702,0x5e80bb1f5e80c1ebd0,0x5dfaf4153b65e80bbf,0xe80bb8faf40587af40,0x7f5e81a7785e80bbf5,0xdf402f7d034efbd017,0x1dec7be8f7d4d3f7ef,0x349fa029dc17a0efbd,0xc77b89a6134fdf7dfb,0xb542aaf1b0244b77e4,0xaaa9b360aec11b0248,0x9ffd8f534c0932d23d,0xfe81265fa0bd2b0d2a,0xb47d2aec0952c13b4f,0x3cfa31f7c182cc5de2,0x5e8dbef6d82cfdfb0f,0x61ebebf1bd1820fa33,0xb47efa0ad8fa21fbf,0xc8a626fc99b82d757a,0xd879e7d3b2083046f9,0x61994d3046e29887ef,0x7ec30e1a3fe68619be,0xcdc57b10fdfb8ee3bf,0xffcf405e825454e0cd,0x156e49ffb76c14cdb1,0x926b5055804c97267f,0xbdeb62f1b724ffb2aa,0x8d11b24d267f6869a8,0xfbc1e612a4a124c43,0xcf5e8]) (by decide+kernel)
def s26d6_4:=s26s 40 [0xbc9b17c991f9e12855,0x4704be08a7a3ec9d1,0xe575ca3f5c63f3823f,0x93d738fc73b02b821c,0x90254751b6789e086d,0x51f985045f300951b6,0x7142a8ba28412a3e98,0x764f8fd758fd302546,0xf342a8bb2847e5fd51,0x618872fca51fca3045,0xf2a47ee8cf96e538fc,0x9023bd20423cef2ac7,0x4810bb3bd20530ef8a,0x15744f95a3f048fcaf,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l6_4:s26L6 s26d6_4:=s26g6 (s26h 460 139 [0x6672695e9ca929ebd0,0x4060f5e8404c31a424,0x92a4a71b93b32507af,0x730c3888daa91c6024,0x2cf231a62443cc0599,0xf973b79e60adc006d8,0x178bcbae1871c727e4,0x3adf1b1c7c6f010c63,0x82d737adf2bd23eb62,0xc4f975c11bf653209b,0x639379bcb9861e7227,0x3c6e238dfa673d3808,0xc1b3073839c6fc6f9b,0xc3938366042f373736,0x66861ce37f5b665640,0x3b8ecb79c30e1a04d1,0x79c19b9bc664c4f060,0xd5458304a8a818791d,0x81345e675be5414007,0xe57a01365dbb60a66d,0x4e17d05e2feb7275b,0x60a6142f05ec849518,0x8438dd34804d96d058,0x9ba71baaaf1b823629,0x12bd383cda9cc0bd57,0x3eabcdd3adbb77d6c,0xd02406a2a0a9544060,0xd9c82f59066542347e,0xa6980f45802f411b54,0x60a605e83302f4930f,0xf6bf97f0f0274b0d55,0xbfe050161aaac7797f,0x34c1e05017e81445fa,0x45ffafe08dcd9b6e37,0x734017a884c8257442,0x339240d7a084c925]) (by decide+kernel)
def s26d6_5:=s26s 40 [0x893c8acaf27915384f,0x90b72d47f2cc7e4565,0x92f822b25f96e3f2b2,0xf746249e626117d218,0xf4417c40872f823124,0x211e8eb2ec7f2e47e2,0x1f821130ef881083b8,0x96e5f8fc898ad2fcbd,0x3cdf30c7f3047e9042,0x530de631023798042,0xf049049e6010bb3798,0xc57e02b8af485798a3,0x63f15f324ae2be6395,0xcf1f963745b99a3f99,0x11632fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l6_5:s26L6 s26d6_5:=s26g6 (s26h 377 163 [0x4c9257b4097a495c10,0xbd24ae08673c097a28,0xbfeff492baa1de9204,0x7a32069992baa16bdf,0xe4ca20cca84100a315,0xdb5559238d31961008,0xd27f9b2d9661d1e5ad,0x4af48c149fe60072cd,0xddb8cd27f3935015b0,0x46f9a3994fccb72392,0x9b04c00a97f7bd2f4,0xc189b660d981024d68,0x69a6ac8f1fc7e437cd,0xf6812014ce82a36884,0x24fa0a6ea0098ccc3,0x7005efa069a2012aca,0x9e1aaac349b2122a12,0xe970d5563bc73fa52e,0xdaaaceb66a079672a7,0x324ae481a68e73ce0a,0x8346495c90149a212,0x6495c10e8c126080a6,0x41a324af487276edf2,0x9257043a314e38f931,0x2b9a1c98a1c9dbb7c9,0x4149820e9307c1f4c9,0x8805913668129a95c1,0xe8cc13294e59091504,0x2673]) (by decide+kernel)
def s26d6_6:=s26s 40 [0x7417dd1652fa42ca57,0xa63f9a23f04594ae59,0xd1b45bee2fee15a5f9,0x5ba61bf102dc6f05bb,0x74a0cd72e4d52825c0,0xed3c5d043b4ba08a09,0xc1087278b71f8bd1f8,0x77485bc490b621cf13,0x89e085e93d198bd2f9,0x1cdb2e4d92865c17a7,0x5d0491cba08a1974a,0x62b5815c10ad2ba476,0xa8b72f95f745bc4e8b,0x65f16ec0ae085b95d1,0x61e617c509872e8248,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l6_6:s26L6 s26d6_6:=s26g6 (s26h 410 62 [0x9f9384ff47d384ff4,0x4720ce4de48e056641,0x4f89f137e8e8df48e,0x904dc94e4f95e89505,0xdccc86e6fd1d0b5055,0xe9c18ab20799187c72,0x56e7df559977bbd995,0xf7eed30fa850e6bd4e,0xd5071c60a2a615ecd4,0x1c622fe8fbd82d7f7e,0x2989bf0bc531d7046f,0xa4fd0e8c17be80bc5e,0xbf7aff3cfa67221f21,0x199049c71fbf7d187f,0x747c03e34d301b4bd7,0x727278a4f8499c88c4,0x93df4dfe7c3b20371,0x311d1c9dec80b223f4,0xea72b467bedbfed7f6,0xa9efdda61f516f8735,0xbf6a83ce41454c2bd9,0x5bcf1bfadb377b059f,0x320bdeb79e62bd1cc1,0xbf6eff3cf9d8e314f9,0x63320bdce7dfbeca7f,0xc0ecf04fcfbe80e85e,0x1d4bec9af782446638,0x81226980ec5e7c3a30,0x594d375d14f83f29,0x60a26980ee5f67c9e4,0x55173dfbec802a4b7,0x559706302a4b57b3e8,0x1bfe42bb40ac2d5e80]) (by decide+kernel)
def s26d6_7:=s26s 25 [0xbe2844797d30230e67,0x8bb2f8a1985fc4284,0x45d04774be097697c5,0xcf33d17c47fa2f969f,0x8b497c14dd2fa605e8,0xf2e829be5d2d330bf8,0x60423ccf884796c12e,0x985bc408be9b10233a,0x6042ecce9814c338bb,0xbc11c10f723a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l6_7:s26L6 s26d6_7:=s26g6 (s26h 387 170 [0xecfb92f5be56025414,0x6733bff91b72015c5c,0x20018f703e9580d556,0x579690be1c8186aab,0x99363890c3199ffe72,0xfe244dff8772015e58,0xaed559ba081419606f,0x81bf855599e719fffc,0xaab3d4d3bfffb5db68,0x6fffd6f95053bfc5f0,0xbd12fc83feddb253db,0xb97dfdbfcff0506d8a,0xac0583dfbec8555805,0x8a987d8a9efdc9f13e,0x3ef60b3f7ed5079c82,0x9d79e7205c179b76fa,0xc971c79cc678cbf8e5,0x3ce766cabcf395fe05,0x7205c179b733057aef,0x2fdce7bd02ecbf5bfe,0xfdfb1af2ffa39f40bc,0xf2dcb6ef77c771d99a,0x5deefecfb9f40bd2dd,0xdde9ce413bc0be2fdf,0xd7d79e7d1fbf6bff3e,0xddbbf7a7bee5b3c799,0xaeacaf8faefef6dc96,0x7efb9ef77ffbdfca3e,0xecbbf36e4059fa0601,0xbe0f4ff9aeaf3fff0f,0xffa503f39f7390308,0x5d9727f9a99fc92b0a,0x723b0308bdfe05e960,0x818a5818858c030cb7,0xe0a01905818e5818c5,0x315bb4b5c5555b5cab,0x5b973308d70a560b3,0xc81805817c5e72]) (by decide+kernel)
def s26_d_6:=(((s26d6_0 ++ s26d6_1) ++ (s26d6_2 ++ s26d6_3)) ++ ((s26d6_4 ++ s26d6_5) ++ (s26d6_6 ++ s26d6_7)))
theorem s26_l_6:s26L6 s26_d_6:=(LevelN_append (LevelN_append (LevelN_append s26l6_0 s26l6_1) (LevelN_append s26l6_2 s26l6_3)) (LevelN_append (LevelN_append s26l6_4 s26l6_5) (LevelN_append s26l6_6 s26l6_7)))
def s26_x_6:=toC16 s26_d_6
set_option maxHeartbeats 0 in
theorem s26_n_6:305=s26_d_6.length:=by decide+kernel
abbrev s26L7:=LevelN true s26_T 7
theorem s26g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s26_T 6 48 48 305 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s26_PM s26_QM s26_C16 s26_K16 s26_t.perms s26_x_6 Wp hs=true):s26L7 Wp:=levelStep_fast (nl:=305) (nx:=s26_x_6) hs s26_cfg s26_l_6 s26_n_6 rfl h
def s26d7_0:=s26s 40 [0xd4871787382f141c5e,0xf876e2f181c5e1c20b,0xc05ee838bc90717ab0,0x38bce871787422f0e,0x871787682f0e385e2,0x87302f0e3c5e4c38bc,0x45e7088bc51117960f,0x88bc6111784222f524,0xb017ba222f24445edc,0x8222f3a445e4508bc8,0x2445e45a0bc88e178,0xe44c0bc88f1793222f,0x142a2f14505]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l7_0:s26L7 s26d7_0:=s26g7 (s26h 1071 48 [0x423f44e2a151035290,0x56c705139a8c98d4ef,0x6b5653102da1298d41,0x7404c014b417a8594c,0x2a29a9854b67095213,0xa15d30a83a928a9a94,0xe12a014a0052d04c3e,0x1404d4a147d32a96c,0x8b45a2d09d3811c470,0x2cf833e34f80a7c5b6,0xe5c5a2d168b7cf873e,0x2add6d00b6ceb79ef2,0x1f5697ad4e0ad82018,0xf35c55bd002f5add68,0xa14942405445ebd09a,0xbd18602b4a0a27a51b,0x70b47a0306d9aade50,0xaf9af35c44b5e81783,0x830156eb6805b675bd,0x6c05ead2f5a9c15a09,0xd0cd9b3039855bc0bd,0xeb6020504c00a685eb,0x317ad82ad282b53c26,0x69784ef401377ab7bd,0x1c0fadf366cdbd7a1d,0xd230cd4a1865e40c38,0xdb9e2f72958fbc669c,0xd9b367af26b8ced282,0x5d40beabd4662b029c,0xfb48014b4130c4e4a1,0xa6f766b79837a63501,0x6889b5e4d744d17c17,0x44bf3d4f7052de8394,0x280501814cf366ce1,0xfd1ca0a0a0a13809c,0x14141701c143940705,0xfd13a288fc902e5c14,0xe0a32635250353bd08,0x64caa72042b4423f44,0xa2bd4fce8a1a049850,0xdd01300503828a98d6,0x98540f387298fe1484,0xce0a2a619aeaea0ea2,0x382618c9896a2bd4d,0x79c39427f0a014a005,0x41404c33585056aaa0,0xf4fc3a27bca1f9ef1b,0x283ea1c02879c1dd3d,0x400bc1db83f0182018,0x1494d717a10b0a283f,0xa4a3742928480a828,0xe0a17a30ce0eaa4705,0x1c7a03043c02bd410,0x44465e814ac902f06e,0xe8b5e50fdaf1b6161,0x50e0143ce0eeb5e5ab,0x81783ce0e69830141f,0x51ebd02b3140e6141f,0x10282600530a05243,0x5e6821d534704c534d,0xde8026541fd308734c,0xb52f40f56487072f09,0xf2b767f6f6fdee5662,0xe69186061c81870381,0xc92fc1439414396334,0xc560539973b35bf235,0xbd429291e543f5928c,0x31a839da400a0704c0,0xadd983f30e6d413169,0x6d7f21aac57a6e7e69,0x81fa0e9a8285851a22,0x9bf3aaf510560a5b82,0x4e3d0850b4830a919d,0x11c104ec8326e523f4,0x2c85a40a39b81474e,0x4662a2029005248141]) (by decide+kernel)
def s26d7_1:=s26s 40 [0xa9282f281865e19a3e,0x282265e5020bca1b17,0xe51b8bca1e178c282f,0xbc4141794422f74505,0x1793282f02505e51a0,0x345e1ca3e50c0bca0f,0x68bc30cd17951a2f14,0xcd17841a2f1a6c5ea4,0x1a2f1a785e3068bc44,0x345e8468bdd0d17b7,0x4c68bc08d17b41a2f1,0xfc7c8fcd302f1a3c5e,0x4c80be09017d228]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l7_1:s26L7 s26d7_1:=s26g7 (s26h 1013 129 [0x60a07302823c8e0727,0x8b01ffa01105c80421,0x1619838903c7fe6022,0x11a58289ed08cc046,0x3d07500882e54e6006,0x241476efbd40214b35,0x4dd1bd3011c5c00a26,0x16c4a011e58289ed08,0x3500248b0244b18048,0x134a92f97f0553d015,0x13da1a9862aaba81ff,0x451789ba70024cb04,0xaaf7a6f7e305bd074c,0x7a89fe005131209862,0xffc1004a960827d41d,0xf419b5024d9fe7fc40,0x7f84daa2bd5fc05416,0x3af401484c31555d34,0x23740264b25057a02a,0x57a004d17c1b8247a1,0x535af426bcd7540125,0xa1c980801365826f40,0x2557a049204e17c277,0xdfa010e5cf79b366a8,0xc004e9720cc08c2fb,0x82ffefdf5bc669cd23,0xf3cd9b3d7935c67efd,0xaaf519abfb029cdcbd,0x2d9400a245817aedd,0x1098d4afed2272500a,0x4ddddc17a6f754c9e6,0xbc289e819469c9b5e4,0xb5a99b302f5dbb9ea7,0x2c0a0144585ff03a3,0xc335a24b458144e138,0xe09dd05ff111980a32,0x3236695940d2bde847,0xbd00288b1423f04e08,0x4a58e37c00a42c72a0,0x8014e5820053168801,0x1525820a9b3605416c,0x4af1b0155617a11f80,0x540a62fd2b1d2a215f,0x846f9d8236013b4fa,0xb827708470400aa2c1,0xf437fc0ac2c401565b,0x84a565a545d8844aaa,0x51b44ad23629597cbf,0xcacaf423f002b8b041,0x97e958695136687a37,0x12a904ee2ad236053,0xd211c1002bcb24292a,0xe83236fff7fe20ffdd,0x84a565a545dcd07715,0x82362ada36a9557abf,0x93b24053b65ebd004a,0xefc123ebd077e0dfc,0xee7fbb1fe093a877fe,0xb9609dc014ef4bd7a0,0xf83bef5e8725d82005,0xee05c969d409240b82,0xb82b7028cb5555feee,0x5d96a81505abeed5bf,0x555362a802f0b55500,0x17a5fbf6a9b36af1b,0x8ff76efd802f8bf7ec,0x704ef9dc0b92ddddfd,0x2770d2aeddbbbbeff7,0x7705e950300b24ee3b,0x4ef7fbbbb76013b482,0xddddd3cee391b77773,0x3fddbb4fbd1b6646ed,0x9da79d8e4abbbb44ef,0xbbbbfa4bd2b0d2b6e0,0xb51b78c5557714ed7f,0x5db36336dfffc6c922,0x2415809514915a8184,0x85c8e01865c6a926b5,0xd2456a36f116fb7818,0xd40c52cde661bfffe4,0x4995a826b78b78a4a2,0x8ef206396cc0631795,0xe47fbf7c1db86efdc3,0x6496064160bdf0723,0x32e30f9d0c3fffc886,0xee018c5e43e3430c0c,0x60328b6e8cc3ecd07d,0xf5b032df27be825454,0xcb2eddb150023715e,0xf53efa06616300db90,0xcc300ca2da01]) (by decide+kernel)
def s26d7_2:=s26s 40 [0xbd4a1790302fa03c5f,0xa362ed2285d28894bc,0xf1523f28f0ba60a174,0x285f9c23f3863f38e3,0x2e8db1f8e71f941f82,0x45f04a8be61517692a,0x8c7ea9817d51e2fa65,0xf9ce3f04e0bf3947f3,0x32fa41865f9d23f103,0xf0430cbe30ce17dd0c,0x7e93a2f99f1f8c33c5,0x63f3a23fa408af4b41,0x3be2f9d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l7_2:s26L7 s26d7_2:=s26g7 (s26h 1185 205 [0x9306298b701629b9a6,0x9b8268e48f9b93046c,0xb6cd46828dd99b39b,0x77a095050315e8ce03,0x56e4c9a6e6b3dbb66a,0x6414f9a0aa4dae1062,0x11ff05b5f41f4c8a47,0x4632635250353d04fd,0x128a3a64829aeaafa5,0xc5317a056198832685,0x2de99209866baabe95,0x889a17a0c98b3d0d51,0x3aa267a91fa2724aaa,0x82c58219bef00a0051,0xf40a098d3414b4230a,0xa68fcc9c91bd4cea12,0x4c2407c0264ea64b7,0x51d77508a9860e7c8,0xb8aa4a1a00bd1b84c5,0x8141605453d8a96f27,0xa171879f30242430d9,0xd08fd13e21181414c4,0xac015ab2635250353b,0x78a91f1f2747b2ac54,0x5178bd16bc2f2423e4,0x25e040231804be5e4b,0xc65b66c66db2c6225e,0xed6b15eb0056a591c2,0xa8268f11e047c781d1,0x7abfb5379be16a6f35,0x7c80c0642bc2bc5805,0x25662e7814de661b9e,0x5600ea2fd490be1ad7,0x88bd20bd16451bd62c,0xad61bcd0bca2f10cde,0x1efc037ea6f37a2d61,0x7a4126244cd3028deb,0xef70c3e02f446f2823,0x3e4432e21ce0ededc3,0xc6861c678c3e7430eb,0x91ee6bb55861ae7c87,0xe2f041970c3f7c1c8f,0x98242430d339bf835c,0x1b829d6f951518add1,0x647f2bd0b6ed8a805,0x8244c4c1178b0ceb6,0x6e8f1629b8a61839da,0xf1b24c1b24048e628a,0xab39b9b8268e48e71b,0x731bcdfc6ecdc6e6f9,0x83a1454e8f185b631a,0xb62a75be54140fa240,0xf4eb6af4c9a6e7f3db,0x93bd7af4186dc82f17,0xd07d7af406221d3980,0xa5bc9efefd0595004d,0x69514c0a0c8c0505ef,0x27c423028cc3ecd4f6,0x29a808029c2d7a91fa,0xb4985497cbf87a86f4,0x5aaa899c39454cabd2,0x2d3533966cb2f4a8c2,0xfd393c3a4257351ef9,0xba305040a89a7d18fd,0x73435e05bc2383a159,0x9a686615f7889f7b25,0x47247cdefa084fbc0c,0xa1b9b8a57043effbc4,0x8023649a393bef1405,0x465bc9efd0013724c8,0x8e334dd38392391925,0x831fde23050433538d,0x1986011c60a1a68e31,0x7cac046c53747f780c,0xf427472345013748e4,0xe85fad5028e6e009de,0xef1b24c2e882875d65,0x57a2dde8ef75f5137b,0x71f53efa017df45324,0x984707b2029b8730e,0xc6825873421efa560,0x98b97b4c4abd46ed30,0x174dfaf46e132a74a8,0xe09f10b4e826009939,0x81412741075df5e847,0x9758cd5802b5174037,0xa345d65aa7ac013414,1]) (by decide+kernel)
def s26d7_3:=s26s 40 [0x2fba6c5f22a2f22a3f,0xbe5647e564417db1c,0x105f3123f2d23f9da2,0x1a0bee8417c4422fa4,0x21815c1082b82105f1,0x4cbfb87f3c47f3bc7e,0x7dd1132f913c05f484,0x98485f226c0be08899,0x7e60113c428fcc422f,0x2bc7e7846e28c7e584,0xfe0785f48f0be2bc6e,0xf3cf717cb18fcb1ee2,0x49b8be5947]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l7_3:s26L7 s26d7_3:=s26g7 (s26h 1141 145 [0x3b760a0158582802b5,0xb5241dbb91df33b772,0xb9790126e02722eebe,0xad793a001f05b0007,0x2d450771d829bfe0a0,0x2e803e8b007c962ea,0x401f65fa286bc0b6de,0x2400f72f238d25ef24,0x5bdf781af5109e9257,0x12330ab9202c07e160,0x73714c4871b14c4bde,0x505e2a01f51003e0b3,0xe80a61f4a8a6e832f1,0x54400fd2d10e178af5,0x80ff2c01603f8be033,0xa9a6052ddb05001519,0x4a8cdd113229d2f04,0x64bd312f4ab260513d,0x582618398732657a3,0x981022f2080972020,0xc48286b1aa82c08196,0x1002d34fa0cbc0fd2,0xba325358c674bf9525,0x46ba8891c7d01042d9,0x20a5b3471f0d40650,0x404b4f4fe894ce06a,0xc5cbd5348e3e1d010,0x16cc69bcc00a978b02,0x6b2f16e97f1b24c081,0x8660cdc2393a5fe8b,0x5f2f8e40e984020e5b,0xc94e61026c9302049a,0xe610c61a68cf700ff2,0xd6394af4040cb6634d,0x2618e48e39788fa0a6,0xa37298d34c69b29ba0,0x28b0424b8c9302105f,0x351b45e9a7a809a304,0xb14c485af4d1f827c4,0x3704b7095e9a70042c,0xf84a8a9849192f46f5,0x1a3057a36c995457ab,0xd92b9a0f7816f00501,0xf8124720140f88607,0xf03269b903a269820c,0x40635bb6295c1007c1,0x1004a829934d9381f1,0x573435e05a080db251,0x6f7d020ff372787342,0x9c880430b93209841a,0x6491b16b766f7e6c9b,0x26e77390539b8366cb,0x4373907c0e450609a0,0x2090580ce413229c6f,0xb678dc04ac82dd01f0,0xe5494cf4372c98146c,0xc019c9ce4f54d144d3,0x27d010d2d34c5448a4,0x29f21015010e2c534f,0x4e1d210043cb801410,0x88163a02f405404130,0x438b35e827f540d1a0,0xdf2f52aaa0a34d00,0xb044cb0448b0444bb5,0x888d0454be35140450,0xbe8d180144f7af4ab2,0xd3417af423f04f881,0xc015ab23784e008b16,0x81a0580268287fe07f,0xe27fc015a9a345d65a,0x77701dfa2aac9caf7f,0xc04db013192f5a8a67,0xf468008c1700045cb8,0x70aeaeffe33f802b51,0x234580464b95a8267,0x2d3141ef02db781a34,0x2e5c639d043922011b,0x814d1064c92b921202,0x5250402385c0424049,0x2808c176edf43439,0xd10e4e4e4f833482ae,0xad005055e2a1bc9414,0x871bd57af424161849,0xbc06023c582008e968,0x82800a8cc08f9600b6,0x45395e09514c4a1b9b,0x580a83a2792bea3a6,0x45b3024258c0480bc5,0x9216af9501232e024,0x901723aef414af18,0xa6335578ce57f2a4a0,0x120e9934dcce57]) (by decide+kernel)
def s26d7_4:=s26s 40 [0xfbb417dd6e2fee845f,0xff71e2782dc4f05b8b,0xe10fc768f4a08f4a08,0x3f4878be09217c438f,0x28a3f9ea3f2fa3f456,0xfac1845f1763f33a3f,0xbe0a117c5e8fc5ec22,0x8e3d2863d2863f8478,0x2f82745fd03f15a3f4,0x248fc558fc628fdd30,0xeb1f417d628fc848fd,0x2d05f16e3f16fa0b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l7_4:s26L7 s26d7_4:=s26g7 (s26h 1375 293 [0x3269a15eaf75041608,0xe553741120a00a7025,0xfefb9157c6719c8a1a,0x49b5c8b72bf8da264c,0x4c235d441a39e05932,0x4a722812ccb270d406,0xb9cf0e34905ce1e1f9,0xc318eba33dc8ce4a1,0x6b994a8264cf23aef4,0x4a67269b9cabc6726a,0xd2b2a3a6a3aed2869a,0xa72634d05325f24a17,0x1919fd32f829a9545e,0x28a92ca47e89c92a2a,0xb20a4b26452924d32,0x633145863a4f30a54b,0xde2de05e2fb78a4ead,0x48f405e51794926db6,0x7c5d049e5e814727f0,0x733131947d1f1b51f4,0xd47f9254c43c64d242,0x87a3e29eb45fa3e57e,0xadac3c3e2d62905987,0xaf92a69972a9394d3c,0xbf7bb7d7d7f7ed797f,0x91c6b9e30db3c7096,0x318c8fb34d1f632376,0x5ecb1fbf639f31f1a,0xc7189016bc718ba2a3,0xd34a638c4719e78e34,0x6b9a19faf3a34f2654,0x78cdda3829bbebebb7,0x674d3e346318ec71b6,0x2bf74caa7a0e8c7ce9,0xf957c54340130283e8,0xdd828dfc1399fc0cec,0x50779e6eddc8eddc8e,0xbf62ec8241201201d0,0x5313a07b03207bf607,0x95404994a8a91fa276,0xd9e2a1a49264509279,0xdc829d8a7ad3333e1e,0x6409c832305239c8ed,0xa0faf4313ba9322726,0x9c7a030d024c2a2a02,0xca7a7e47af4173809,0x9054aeb9fbd043df59,0x1efa077a9e9f0842f5,0x32f3c35f03a335e8fa,0x1f1e0747f7f04de7f0,0x99021450059fbec781,0x4e7213d3c0635fbe8,0x9e9c81e800bd013d3c,0xe4a9e9e5cf04fb329e,0x4f4c7188e39039016b,0xf5c73e63e3638c17be,0x46ec1016b8ffd73373,0x7a375de8d31a446132,0x5fa3c53d2914f8e317,0xdbbe8d298f84718907,0x74f8f8d18e4379075d,0xaec71c93ff5f5feb86,0x32b3fa1ef9e0a3bd1b,0x51525948fd13925454,0x16414964c8a5249a64,0xc6628b0c749e614a96,0xbcdf6f16f16f149d5a,0x3f0f94de6f2924db69,0x23d91cf4470fc3e36c,0x67db0fee7f453c46c9,0xc3e3ae29eb4dfc3e7d,0xc6b8fdf63e4db6a7a7,0xa9e9e58d524bd69e9e,0xd7a1c9ece383fbd02f,0xdf3cfdfb3b7f982347,0xc9e7c8699f30967dee,0x3edd7417bce4de60d9,0x5c8ec8e78f3cee7232,0x6059e78def4d1c82f6,0xa73999c90af3999c86,0x433f3cfbd4f7a5f7d4,0xf9b73307d779e73b33,0x4b3fbec9def1b9e64c,0xcf74caa7a191f78dce,0xebe00c3409312f40cf,0xe8f22b3c14d9fc1df8,0x68fd7d78f8f023e3c0,0xfb14c1983300cc2802,0x7d1a07b02303dfb03d,0x12652a2a47e89d943,0x861a4923514249e655,0xdddc53d69999ed37d9,0x2913475edb5dddedb5,0x24537acd1b30f59846,0x54542435ebd0946a7d,0xbe90af93b4061a0498,0x3d10e4c1653c4152bf,0x749fa09f04d30403c,0x88f8f0395ccbcf0b7c,0xa71e0b5c89cf052e78,0x2301e1e2848c085e09,0x1f00f0f1098cdd69a6,0x602604694dd8c3c3d3,0xd0e4059943d34cb18a,0xb9cf7be0f4e7233934,0xe7e666e7f6639e3cf3,0x291919c9bcc1816645,0x19e3783c4deca7]) (by decide+kernel)
def s26d7_5:=s26s 19 [0x84117c11872fe8605f,0x22d25f05e8be2847e2,0xf887f88117c108f2f8,0xd30223821765f0530b,0xb8fcbf8fd648fc7b8f,0xaf8fcd08fc10fcb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l7_5:s26L7 s26d7_5:=s26g7 (s26h 681 324 [0xc8661cfa3c43d2910f,0x9b6e4159f07a539e19,0xcccccfecca1f9041e6,0x7ecf3c1e69b9cb32ff,0x82cc89cfcf83b7cf3f,0x26832e460a6f792861,0x7a6df93392e6418ca3,0xbc24c6a167cccd5aa5,0x860b029c1b3164f65c,0xde95350ef92869bcd1,0x13005120a026653557,0x76f6e1f7b861926750,0x18c34d0c324dec32f0,0x2c73c30eef879bae86,0x2e4507eab8ac5492cf,0xa0a9ebcf071eb8f83,0xe4e0fdc29a8c56e8cc,0x133e552bd28579cb0a,0x666e67e70130c65f23,0x32e602cfbddbe79fbf,0xb8f35797cfd9f392e4,0xe4cd71c633efde731a,0xcfbef463ecb9f696bc,0x4e6797f37f3defe725,0xae71f9c4771d88f11e,0x6c2b8f5c0e0742bcf5,0xfc7f3918c647b1cf9f,0xf77bbcd86bbddfdef1,0x2f5e8434d75df8f971,0x58081a081aacd04d5b,0xefd8038fba1df8fe3e,0xcfdec3903b7b7f7def,0xc19ff7dd34d86c8680,0x576a5b9f6a5b9fefd9,0x5d1af456d9eb390aca,0x9e731c65c82f6c6b91,0xf21c80b3f532a7dea6,0x34d5e726ab8e3ef659,0x8d60b327f3f33873f,0xe7d8c8ce64d71e9af2,0xfe4ce4b90f0fe8c73,0x737fbbaff1554e1cf8,0xe7aae1299e09d91dc7,0xeb9db3979de999e16a,0x38291fa3a504e8e72c,0x99ec95a4cca27a0351,0x839cd808d1869b2a12,0xd1a09db4138211f802,0x3873c94546baef2f40,0x83a279994f35e25614,0xeb95ebd05468c246b2,0x2378087afac1a69a0a,0x1c0f55bfbfb8db8fbb,0x9c6f373a3030e40c38,0x68d17467dfb0b9fdfb,0x95850e0cf350d3493a,0x266507448a6353bd78,0xc3aee2f5e802809861,0xd0053d856093a081fa,5]) (by decide+kernel)
def s26_d_7:=((s26d7_0 ++ (s26d7_1 ++ s26d7_2)) ++ (s26d7_3 ++ (s26d7_4 ++ s26d7_5)))
theorem s26_l_7:s26L7 s26_d_7:=(LevelN_append (LevelN_append s26l7_0 (LevelN_append s26l7_1 s26l7_2)) (LevelN_append s26l7_3 (LevelN_append s26l7_4 s26l7_5)))
def s26_x_7:=toC16 s26_d_7
set_option maxHeartbeats 0 in
theorem s26_n_7:219=s26_d_7.length:=by decide+kernel
def s26_d_8:=s26s 28 [0x3f343e503e443e1c3e,0x863f703f543f283f40,0x2263f103f6c3fa43f1,0x3f483fdc3f783f303f,0x203f743f843fc03fe8,0x3f4c3f043fd03f383f,0x603f3c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26_l_8:LevelN true s26_T 8 s26_d_8:=levelStep_fast (nl:=219) (nx:=s26_x_7) (s26h 1471 48 [0xd4ba9752ea5d4baf47,0xcb972e5cba24e514e5,0x9752eaca3963c7e4e5,0x5cb972e5f52ea5d4ba,0x2e5cb97049d25d252e,0xcd272a4a92a4a9e8e5,0xa4d474e0a3963c72e5,0x25495254972e5cba4b,0x3eb1c27d53f6a52e5d,0xb78b78b78b78a49ad6,0xed4ded4bdaba291d40,0x42e5cd24d6a093aea5,0xf217ac2baf875f8a7e,0x2553c8e58f13953c8,0x316164049d754ebaf3,0x61606648913dac282f,0x6331786b1b0ac58ec7,0xb5282d63c71d53a71d,0xad4bda9bda97b577,0x88f11e23e3d2561c56,0xd4a0b52ebaa416a047,0x9d38a4b9709090909e,0xe4ba29319d298f1c52,0xe037e69f90bc937925,0x916189d41279812a29,0xf58f13ea9fb58cc534,0x62a0a6bf0feb00d6b1,0x7b52ebaa7b5282d645,0xa2428ad79d15a97b53,0x15566fc33fd0b0a0a0,0x2704ec71519d6ee357,0x29dd64215ea72b9a8b,0x662e09d4827459d6ce,0xd5d74de74a09d28ba5,0x7b528ad63c71d53a71,0xd5802b52e3a94d24ea,0xaa4af83b8ec1477589,0x23c17414145d1d5d45,0x287f85d339d8f13c4f,0xcb3f2158d86b1676a9,0x2c0a1bf56a5715556f,0xf21459dd79dd64d66a,0x13ea9fb52c66297662,0xaf6fc33f00d6b1f58e,0x6a9ed4a0b514d6f0ae,0x75e3556a5d752f6aef,0xf90a69a5069a50505d,0x49d5ab86b8aabb7e39,0xd7dfcd538236382341,0xa6aff146eba828bab,0xa08d29a5046a411a59,0x8f1c754e9c96ae8234,0x971d4ae8ea9ed4a2b5,0x2babd6ac73f0056bc6,0x2829b0b583580099dc,0x338d8f13c4f23c3468,0x63b1d87ab892c7f85d,0xbbab8aaa77e79f83a9,0xbaea0a6b3516051dfa,0x69a52e69a5e429baf1,0x36db77def0bf6bdf0a,0xcd263a5ef7bd3a53a5,0x29b6d7bed7bed75d7b,0xaebcac524a9d525495,0x499cff9cc5676b4f5b,0x45279d4a4bc9379250,0x7baf83df917e474ae9,0xee3b4e09d8e2a68ac,0x29d4a6080a09dd460a,0xd379d29a742425d4ce,0x92f263c714a74e2975,0x12fc85e49a2e824ebc,0x4db6bb809d8a7adfbf,0x452e8a4c2d5c4958ce,0xf051a88e1384e23817,0x17341a5c7279dd407,0x7f0ac1079fc01f8cbe,0x5bae8a11e23c3aec7c,0xba9e75292b58495867,0xcaccfb75ee95d28484,0xfd7a74a74a6db61feb,0xdd7dbafb75e6931d3a,0x24a9d52549529b6d34,0xab6b6ff02b915cdac5,0x254a4bc974524cd669,0x82be014d34a94f1a29,0x4788f8ff15817fc11f,0xea29830209c11b1c53,0x69e7146a5212125046,0x38a53a72497411a514,0x4bc9745275e497931e,0x714f5a5167b55f66e3,0x9a3d6c5fc52099ded7,0x2384e1388e011aa920,0xa52358e37511fc146a,0x52e782e33c0e497743,0x1e23c47c7ffac4bfe0,0x5669a3bf8a758a069b,0x4d34a6a78d4a424252,0xb7f7c7f6e5ce7fbdb9,0x7b7f72033edc93cff7,0x75db7f7f7b7b7f7f7b,0x6af657eabf734db7f7,0xaff3ab2ea52fa973fe,0xacd7f5cff1feed9add,0x95252e92a9ad5566ba,0xa695ace56eba9eb415,0x75d34d29a09de36f39,0xbb57f1554b0cf8d7e4,0x9d8eec70468284567,0x1a0a70ae1099e9dd4e,0x8275208d174a09dd41,0x3538234d3a59cd75d2,0x4f1a5e375e34bc6c7e,0xb27ec63e7b373a534d,0x5dd88ecf772873d8d9,0xe8ad93fb1119e099d7,0x5baeacad9d7c6f33ae,0xec7e753f3a6ba88d43,0xe09d4f3a5e775e74bc,0x59f15569fc3233e42c,0xcf869aec1423f3dd94,0x6effa75f3bd3ad7089,0x8a7495669a72b1761a,6]) s26_cfg s26_l_7 s26_n_7 rfl (by decide+kernel)
def s26_x_8:=toC16 s26_d_8
set_option maxHeartbeats 0 in
theorem s26_n_8:28=s26_d_8.length:=rfl
def s26_d_9:=s26s 1 [31]
set_option maxHeartbeats 0 in
theorem s26_l_9:LevelN true s26_T 9 s26_d_9:=levelStep_fast (nl:=28) (nx:=s26_x_8) (s26h 32 48 [0xe58e54f1d3963953c7,0xb974f1d3c74f1d3c74,0x2e5cb972e5cb972e5c]) s26_cfg s26_l_8 s26_n_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 10 := lowSearch s26_B s26_l_9 (by decide +kernel)

def s27_T:Nat:=0x2ac82ac82ac82ac8
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xa0a0a0a0a0a0a0a0,3,[1,3],false):=mkSlice (w:=5) s27_B s2_B s2_L (by decide+kernel)
theorem s27_s_1:SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s27_B s19_B s19_L (by decide+kernel)
theorem s27_s_2:SliceProp true s27_R s27_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s27_B s0_B s0_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s27_s_0
 · exact s27_s_1
 · exact s27_s_2
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000]
def s27_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65541,4) else (65538,4)) else (65540,3)) else (bif bt v 2 then (1,3) else (0,3))) else (bif bt v 1 then (65537,2) else (2,2)))
def s27s:=Packed.states g_in4 g_bank 10
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 2 [0x40d8a501112a]
set_option maxHeartbeats 0 in
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 3 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide+kernel)
def s27_x_3:=toC16 s27_d_3
set_option maxHeartbeats 0 in
theorem s27_n_3:2=s27_d_3.length:=rfl
def s27_d_4:=s27s 3 [0xd87c618fa01b]
set_option maxHeartbeats 0 in
theorem s27_l_4:LevelN true s27_T 4 s27_d_4:=levelStep_fast (nl:=2) (nx:=s27_x_3) (s27h 7 3 [0x7c331]) s27_cfg s27_l_3 s27_n_3 rfl (by decide+kernel)
def s27_x_4:=toC16 s27_d_4
set_option maxHeartbeats 0 in
theorem s27_n_4:3=s27_d_4.length:=rfl
def s27_d_5:=s27s 1 [15]
set_option maxHeartbeats 0 in
theorem s27_l_5:LevelN true s27_T 5 s27_d_5:=levelStep_fast (nl:=3) (nx:=s27_x_4) (s27h 11 3 [0xe913b439]) s27_cfg s27_l_4 s27_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T:Nat:=0x8a808a808a808a8
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
def s28_Z:List SliceD:=[]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=fun _ h=>by cases h
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide+kernel)
def s28_PM:List Nat:=[8,32,0x80,0x800]
def s28_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (_:Nat):Nat×Nat:=(65536,65536)
def s28s:=Packed.states g_in4 g_bank 10
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [15]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 0 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T:Nat:=0xaea0aea0aea0aea
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
def s29_Z:List SliceD:=[]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=fun _ h=>by cases h
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide)) (by decide+kernel)
def s29_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s29_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (_:Nat):Nat×Nat:=(65536,65536)
def s29s:=Packed.states g_in4 g_bank 10
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 1 [15]
set_option maxHeartbeats 0 in
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 0 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T:Nat:=0xaeafa400aeafa40
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s30_B s2_B s2_L (by decide+kernel)
theorem s30_s_1:SliceProp true s30_R s30_T (0xf000f000f000f0,3,[4,1,0],false):=mkSlice (w:=4) s30_B s1_B s1_L (by decide+kernel)
theorem s30_s_2:SliceProp true s30_R s30_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s30_B s0_B s0_L (by decide+kernel)
theorem s30_s_3:SliceProp true s30_R s30_T (0x2222222222222222,4,[3,4,2],false):=mkSlice (w:=1) s30_B s7_B s7_L (by decide+kernel)
theorem s30_s_4:SliceProp true s30_R s30_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s30_B s0_B s0_L (by decide+kernel)
theorem s30_s_5:SliceProp true s30_R s30_T (0x8080808080808080,3,[3,4],false):=mkSlice (w:=7) s30_B s2_B s2_L (by decide+kernel)
theorem s30_s_6:SliceProp true s30_R s30_T (0x5555555555555555,4,[2,1,3,4],false):=mkSlice (w:=0) s30_B s28_B s28_L (by decide+kernel)
theorem s30_s_7:SliceProp true s30_R s30_T (0x3300330033003300,3,[0,2,4],false):=mkSlice (w:=8) s30_B s0_B s0_L (by decide+kernel)
theorem s30_s_8:SliceProp true s30_R s30_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s30_B s29_B s29_L (by decide+kernel)
theorem s30_s_9:SliceProp true s30_R s30_T (0xffff0000ffff,4,[3,2,1,0],false):=mkSlice (w:=0) s30_B s25_B s25_L (by decide+kernel)
theorem s30_s_10:SliceProp true s30_R s30_T (0xcccc0000cccc0000,3,[0,2,3],false):=mkSlice (w:=18) s30_B s0_B s0_L (by decide+kernel)
theorem s30_s_11:SliceProp true s30_R s30_T (0xcc00cc00cc00cc,3,[4,2,0],false):=mkSlice (w:=2) s30_B s1_B s1_L (by decide+kernel)
theorem s30_s_12:SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f0,6,[1,0,3,4],false):=mkSlice (w:=4) s30_B s24_B s24_L (by decide+kernel)
theorem s30_s_13:SliceProp true s30_R s30_T (0x8888888888888888,4,[3,4,2],false):=mkSlice (w:=3) s30_B s7_B s7_L (by decide+kernel)
theorem s30_s_14:SliceProp true s30_R s30_T (0xcccc0000cccc,3,[3,2,0],false):=mkSlice (w:=2) s30_B s1_B s1_L (by decide+kernel)
theorem s30_s_15:SliceProp true s30_R s30_T (0xcccccccccccccccc,7,[0,2,3,4],false):=mkSlice (w:=2) s30_B s3_B s3_L (by decide+kernel)
theorem s30_s_16:SliceProp true s30_R s30_T (0xc0c0c0c0c0c0c0c0,4,[3,4,0],true):=mkSlice (w:=6) s30_B s6_B s6_L (by decide+kernel)
theorem s30_s_17:SliceProp true s30_R s30_T (0x3333333333333333,6,[0,3,2,4],false):=mkSlice (w:=0) s30_B s27_B s27_L (by decide+kernel)
def s30_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0xf000f000f000f0,3,[4,1,0],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0x2222222222222222,4,[3,4,2],false),(0x5050505050505050,3,[1,3,4],false),(0x8080808080808080,3,[3,4],false),(0x5555555555555555,4,[2,1,3,4],false),(0x3300330033003300,3,[0,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xffff0000ffff,4,[3,2,1,0],false),(0xcccc0000cccc0000,3,[0,2,3],false),(0xcc00cc00cc00cc,3,[4,2,0],false),(0xf0f0f0f0f0f0f0f0,6,[1,0,3,4],false),(0x8888888888888888,4,[3,4,2],false),(0xcccc0000cccc,3,[3,2,0],false),(0xcccccccccccccccc,7,[0,2,3,4],false),(0xc0c0c0c0c0c0c0c0,4,[3,4,0],true),(0x3333333333333333,6,[0,3,2,4],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s30_s_0
 · exact s30_s_1
 · exact s30_s_2
 · exact s30_s_3
 · exact s30_s_4
 · exact s30_s_5
 · exact s30_s_6
 · exact s30_s_7
 · exact s30_s_8
 · exact s30_s_9
 · exact s30_s_10
 · exact s30_s_11
 · exact s30_s_12
 · exact s30_s_13
 · exact s30_s_14
 · exact s30_s_15
 · exact s30_s_16
 · exact s30_s_17
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[(1,2,3)]),(13,[]),(12,[]),(14,[]),(15,[]),(16,[]),(12,[(3,2,3)]),(17,[(0,1,2)]),(17,[]),(17,[(0,1,3)]),(15,[(2,0,2)]),(12,[(2,1,2)]),(15,[(0,1,2),(3,4,0)]),(15,[(2,0,2),(3,4,1)]),(15,[(0,1,2)]),(15,[(0,0,2)]),(15,[(0,2,3)]),(17,[(2,1,3)]),(15,[(2,2,3)]),(15,[(1,2,3)]),(15,[(2,0,3),(3,4,1)]),(15,[(0,0,3)]),(15,[(2,0,3)]),(15,[(3,2,3)]),(15,[(2,1,2)]),(15,[(0,1,3)]),(15,[(2,2,3),(0,0,3)]),(15,[(2,1,3)]),(15,[(0,2,3),(2,0,3)]),(17,[(0,1,2),(3,4,0)]),(15,[(1,2,3),(0,4,1)]),(15,[(3,2,3),(3,4,1)]),(17,[(0,1,2),(2,1,3)]),(15,[(0,2,3),(3,4,1)]),(15,[(2,2,3),(3,4,1)]),(15,[(2,2,3),(3,4,0)]),(15,[(1,2,3),(0,1,2)]),(15,[(0,2,3),(3,4,0)]),(15,[(2,0,2),(3,4,1),(2,0,5)]),(15,[(0,1,3),(3,4,0)]),(15,[(0,1,3),(1,2,3)]),(15,[(2,1,3),(3,2,3)]),(15,[(0,2,3),(2,0,4),(3,5,1)]),(15,[(2,0,2),(0,2,3)]),(15,[(2,2,3),(2,1,2)]),(15,[(1,2,3),(0,4,0)]),(15,[(0,2,3),(1,2,3),(0,0,5)]),(15,[(0,2,3),(1,2,3)]),(15,[(3,2,3),(3,4,0)]),(15,[(3,2,3),(0,0,2)])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[6,9,11,12,13,14,15,17,19,21,22,23,25,27],[0,1,2,3,4,5,7,8,10,16,18,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[64,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def s30_QM:List Nat:=[1,2,4,8,16,32,0x80,0x100,0x400,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 62 62 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (353,11) else (352,11)) else (bif bt v 10 then (347,11) else (268,11))) else (bif bt v 9 then (bif bt v 10 then (267,11) else (210,11)) else (bif bt v 10 then (209,11) else (208,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (71,11) else (70,11)) else (308,10)) else (bif bt v 9 then (271,10) else (270,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (236,10) else (228,10)) else (bif bt v 9 then (225,10) else (219,10))) else (bif bt v 8 then (bif bt v 9 then (215,10) else (207,10)) else (bif bt v 9 then (164,10) else (163,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (162,10) else (161,10)) else (bif bt v 9 then (160,10) else (156,10))) else (bif bt v 8 then (bif bt v 9 then (154,10) else (153,10)) else (bif bt v 9 then (143,10) else (141,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (139,10) else (138,10)) else (bif bt v 9 then (137,10) else (135,10))) else (bif bt v 8 then (bif bt v 9 then (132,10) else (131,10)) else (bif bt v 9 then (130,10) else (126,10)))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (124,10) else (123,10)) else (bif bt v 9 then (119,10) else (114,10))) else (bif bt v 8 then (bif bt v 9 then (113,10) else (111,10)) else (bif bt v 9 then (106,10) else (104,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (100,10) else (97,10)) else (bif bt v 9 then (94,10) else (79,10))) else (bif bt v 8 then (bif bt v 9 then (75,10) else (74,10)) else (bif bt v 9 then (73,10) else (72,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (69,10) else (68,10)) else (bif bt v 9 then (67,10) else (66,10))) else (bif bt v 8 then (bif bt v 9 then (65,10) else (64,10)) else (bif bt v 9 then (62,10) else (50,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (49,10) else (48,10)) else (bif bt v 9 then (47,10) else (44,10))) else (bif bt v 8 then (bif bt v 9 then (35,10) else (34,10)) else (bif bt v 9 then (33,10) else (31,10))))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (30,10) else (28,10)) else (bif bt v 9 then (27,10) else (26,10))) else (bif bt v 8 then (41,9) else (40,9))) else (bif bt v 7 then (bif bt v 8 then (38,9) else (32,9)) else (bif bt v 8 then (25,9) else (24,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (23,9) else (22,9)) else (29,8)) else (bif bt v 7 then (21,8) else (20,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (19,8) else (14,8)) else (18,7)) else (bif bt v 6 then (17,7) else (16,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (15,7) else (13,7)) else (65544,6)) else (bif bt v 5 then (65543,6) else (65541,6))) else (bif bt v 4 then (bif bt v 5 then (12,6) else (11,6)) else (bif bt v 5 then (10,6) else (5,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65542,5) else (65540,5)) else (bif bt v 4 then (65536,5) else (9,5))) else (bif bt v 3 then (bif bt v 4 then (8,5) else (7,5)) else (bif bt v 4 then (6,5) else (4,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65539,4) else (65538,4)) else (bif bt v 3 then (65537,4) else (3,4))) else (bif bt v 2 then (bif bt v 3 then (2,4) else (1,4)) else (0,3))))
def s30s:=Packed.states g_in5 g_bank 10
def s30h:=Packed.hints s30_code
def s30_d_2:=s30s 1 [0xc5da3c60]
set_option maxHeartbeats 0 in
theorem s30_l_2:LevelN true s30_T 2 s30_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 62 [0]) s30_cfg (LevelN_nil true s30_T 1) rfl rfl (by decide+kernel)
def s30_x_2:=toC16 s30_d_2
set_option maxHeartbeats 0 in
theorem s30_n_2:1=s30_d_2.length:=rfl
def s30_d_3:=s30s 14 [0xc4f91ccf71cf024e51,0xbdcb0427814781472,0xe035d25a38705f258e,0x89200c5da2c245f720,0x78ce062d01e30a4b47,0x122fd28a4b0]
set_option maxHeartbeats 0 in
theorem s30_l_3:LevelN true s30_T 3 s30_d_3:=levelStep_fast (nl:=1) (nx:=s30_x_2) (s30h 3 62 [0x750]) s30_cfg s30_l_2 s30_n_2 rfl (by decide+kernel)
def s30_x_3:=toC16 s30_d_3
set_option maxHeartbeats 0 in
theorem s30_n_3:14=s30_d_3.length:=rfl
abbrev s30L4:=LevelN true s30_T 4
theorem s30g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s30_T 3 62 62 14 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s30_PM s30_QM s30_C16 s30_K16 s30_t.perms s30_x_3 Wp hs=true):s30L4 Wp:=levelStep_fast (nl:=14) (nx:=s30_x_3) hs s30_cfg s30_l_3 s30_n_3 rfl h
def s30d4_0:=s30s 40 [0x2ccfd1ebe98599f63d,0x65e110b3709395786a,0x9b9d8ab72a166e0288,0xb960b97011232f0245,0x1cab7047956e24b074,0x1678582e5c28a55b82,0x2e2ffe078e070b2eb8,0x8166e02e071b9c2c1e,0xc7060a59e0c0cb2c07,0x9e160b1c2c1657ff02,0x28196680f02cf09fe5,0x1e2c82e059e1414b3c,0x2e3a6065b809839c78,0x3865b8424ab70a397,0x1726156e3]
set_option maxHeartbeats 0 in
theorem s30l4_0:s30L4 s30d4_0:=s30g4 (s30h 31 62 [0x86c115dc4b6f324fca,0x33c50a461771771847,0x19fa7e0c]) (by decide+kernel)
def s30d4_1:=s30s 40 [0x848f6e10b2a82a0e55,0xb4347a90c6956858f6,0x3da223d31b80ab43c7,0x82a8231a55a2a3da26,0x80e263581568b8f427,0x246d16103092c90748,0xc448d192c891b0d8f0,0x20388d7b45c122d8f1,0x490923a4b520e035d2,0x52208879024a6611c9,0x4b4583cb5097512596,0x34b346ea164a2d425d,0x958ad23d4a3a596169,0x1b015a246c496891e0,0xf124098b4059b4789,0x488]
set_option maxHeartbeats 0 in
theorem s30l4_1:s30L4 s30d4_1:=s30g4 (s30h 24 69 [0xd471d00f9fc03e7d02,0x5f17d478fdfc2f2a0]) (by decide+kernel)
def s30d4_2:=s30s 24 [0xcf15521e32898b3c47,0xc522fb2ca4b560f078,0x8f8f525a3c714c92d1,0x1768b2bf47a5aed166,0x2e9102408ba010e782,0xd4160f09290d83c262,0x8a0f0554c910584812,0x62ca6b0d8e842d01e3,0x911db60f1e1b154f3b,0x3cfe8b29876d83a0]
set_option maxHeartbeats 0 in
theorem s30l4_2:s30L4 s30d4_2:=s30g4 (s30h 21 73 [0xbe8216fe025e0570a,0x4bc30f932fc]) (by decide+kernel)
def s30_d_4:=(s30d4_0 ++ (s30d4_1 ++ s30d4_2))
theorem s30_l_4:s30L4 s30_d_4:=(LevelN_append s30l4_0 (LevelN_append s30l4_1 s30l4_2))
def s30_x_4:=toC16 s30_d_4
set_option maxHeartbeats 0 in
theorem s30_n_4:104=s30_d_4.length:=by decide+kernel
abbrev s30L5:=LevelN true s30_T 5
theorem s30g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s30_T 4 62 62 104 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s30_PM s30_QM s30_C16 s30_K16 s30_t.perms s30_x_4 Wp hs=true):s30L5 Wp:=levelStep_fast (nl:=104) (nx:=s30_x_4) hs s30_cfg s30_l_4 s30_n_4 rfl h
def s30d5_0:=s30s 40 [0x7533e2e827c5da463d,0x2edcd45d7cc0baf8f1,0x855b890bb709176e44,0xc07b738176e602adc4,0xedc60e59e039b9c0b3,0x55b808bb70e176e3a2,0x4bb718156e1e2edc04,0x483842edc6065db8c0,0x7085d12210b2524217,0xda49c217497842e8d,0xa810b31021e3682881,0xc48da0821236f6085d,0xc1f1868f586a42e843,0x4b05c4812]
set_option maxHeartbeats 0 in
theorem s30l5_0:s30L5 s30d5_0:=s30g5 (s30h 224 62 [0xb8a81068570e7e7c22,0x4df1f95941b2a3f2b2,0x439db03338570e7c14,0xc3b3b9e2f2ccace184,0xc06c50a199cedc0615,0x5959594d1cfcfd37d3,0xce3bf8b3c6669e29b1,0x8d873f3f0caca6db1d,0xbe89f6b28a8afccbf2,0x976b2f0bdcf22cc57a,0x6113972f2edc57a52c,0xb93ee675ed7e64bf65,0xcc0f08e12ecbcbe4bc,0x11a52e79dccf2a3c21,0x720bfdb7f2e3c79e1e,0x47738dc6ed1dce371b,0xbda14d34beef771b93,8]) (by decide+kernel)
def s30d5_1:=s30s 40 [0x2797496842e88f085d,0xd532408750821cba11,0x2842ea51085d4810f1,0x75d0438790980f1d4a,0x23036a67410da10569,0x4a3842e1470870f8e8,0x1c36a60870da424217,0x85d61e3d61e08ba118,0x260410ea0821e3a849,0xa78ba5ac2174b3842e,0x1e3a9a7085d31a3d31,0x2780985b21610ba118,0x12290b6c44f13c4d82,0x1cb623c616d20cb07a,0x4830f1cd3241873182,0x54745b]
set_option maxHeartbeats 0 in
theorem s30l5_1:s30L5 s30d5_1:=s30g5 (s30h 103 104 [0x4149de8891544b2f2a,0x10280a028f76888f1,0x846165430b0238c9af,0x64fe293e88a5e5faf0,0x96873021cca2ab2d8f,0xec5cde44a7d116de5c,0x512d2d2059dea7956d,0x8f0148e8ddc013c4f0,0]) (by decide+kernel)
def s30d5_2:=s30s 40 [0xd6305696dd0c4a67a,0xd630b6e863035a6743,0xa974858c2d9a7185b2,0xa45e5b292954ba41d2,0x90ae41db17483a02eb,0xfc83ba27907c05720e,0xa4975848fe938ee928,0x1f149384f292d8ba80,0xa6d4d8ea9106a38aa9,0xf1fd2d1fd2b1fd291f,0xa8fc115d27d311fd2,0x65d12248cb2734f13d,0xce796c979232e8d724,0x8d71225b25e73cb635,0x2450164978912d]
set_option maxHeartbeats 0 in
theorem s30l5_2:s30L5 s30d5_2:=s30g5 (s30h 56 117 [0x88d0817514a6294808,0x8960c38399c3080b14,0x5825845858458d4e0,0x1b82c1a033]) (by decide+kernel)
def s30d5_3:=s30s 40 [0x6c168489c2dba1225b,0xd8916c591234ccb224,0x44b62469b96c48d352,0x2ed391d8913c5b042,0x71ae90ae35db1746ba,0x2ed3d1dd3b1f8d7c05,0xb94fc7e4bdb17497a0,0x7a641712209071b520,0x5431fd411fb69078ea,0xc6d24e95cbb11b123e,0x5290ae918996e22573,0x49c27929744fa8a3f2,0x110f351c7c4a4111c9,0xa08878da0904436a44,0x18a8f58ac42e]
set_option maxHeartbeats 0 in
theorem s30l5_3:s30L5 s30d5_3:=s30g5 (s30h 129 120 [0xa1bbc0a13c58318888,0x444456096332818371,0xe343f7b798d0816306,0x49085ef22bbc21e016,0x8016021fbf8747e081,0x9a0cb4e377b00c0187,0x4a534ca98c529f64ec,0xb83c2d171bed29c145,0x31a080b4a69da2531c,3]) (by decide+kernel)
def s30d5_4:=s30s 40 [0x23f88d8f1b41446c6d,0x9e9221e33c449e4fa9,0x5693e2603c674a310,0x4b1fc4984f213109f1,0x66213d2c9e27a591fd,0xfcd3c427a5b8878da9,0xcbb507d964f28fea68,0xc5c96c10fb246dec3e,0xc95d42d8217248d64a,0xa1235d46c48f3daa16,0x602dd4485ba880b20a,0x165ba8d8b35126966a,0xb60aa16ea54f2dd46,0xc2792b744faa23fa8c,0x1689170959]
set_option maxHeartbeats 0 in
theorem s30l5_4:s30L5 s30d5_4:=s30g5 (s30h 104 128 [0x960f8ae24d3f799b7,0x3c7193b11b42585296,0x830a0280a11811e722,0xc0a8e3110030d10061,0x1c4471d700d0a0f047,0x9294d311e3f1c604b1,0x6f85112528f843c022]) (by decide+kernel)
def s30d5_5:=s30s 40 [0x46d048091b52202479,0xda92c7a92c917501e2,0x62c7ed8f1236826c48,0x913d21e246711e489e,0xc569227e03c48ce514,0x5044f3ca489e424913,0x44f98489e0bd12369e,0xd17525a2c9e31e9a72,0x302eda3c5d4d68ba0a,0xc9174880f0c5d2166d,0x203ca44160f0910583,0x22038a44021cf24b52,0x2981203aa44078e299,0xd01650303c752d680b,0x2c9e9605d4c7a4ba42,0xf5e0]
set_option maxHeartbeats 0 in
theorem s30l5_5:s30L5 s30d5_5:=s30g5 (s30h 182 140 [0xe7c99fa774f8512847,0x9a67728f31a30b005f,0xc58c7c5f02cab80964,0xe15c2bb2b05863443e,0x9b025fce1429f053a9,0xfa2090a22f9344cf84,0xc1a3044a0848cb72f9,0x2f8474a68a4e0d4061,0xf86e1e177a0c211779,0xdb9a466fa52503275d,0x8f0840bd7d345a7b57,0x2711e810a2253a2725,0xd3505f3bd4423e4b4f,0x8059b25cba02c99305,0x4c561]) (by decide+kernel)
def s30d5_6:=s30s 40 [0x1b170f5b02ea63d65d,0x63a8876c5d25ad8bb6,0x9d3636ba6c70f29923,0xda99b1c36ba60d8da9,0x9b1d5b08d2eb06c70,0x174b5b62e9676c5d4c,0xc0b62eb06c78ea56db,0xe5e25a45cbc42db174,0x45cbc988ba43b11710,0x49107d83e117605e4c,0xc17876d82e0914960f,0x1324b07610f60bc4b6,0x5b05eaa760bc83ec17,0x3b4bb6181793582f55,0x920ed3a8871da5d25a,0xbe47cbdc7c9]
set_option maxHeartbeats 0 in
theorem s30l5_6:s30L5 s30d5_6:=s30g5 (s30h 78 120 [0x10adfce4b7e911a13c,0x9927d89fbe9bbe0261,0x37244d7d15f1849fbe,0x27770fc4f097ddeee,0x276b1f837d23f6a07e,0xc7f8896f88bda14d30,0x111a144160]) (by decide+kernel)
def s30d5_7:=s30s 15 [0x4697411e72da6aae57,0x3024f4d30ae79c77e8,0xdfc0bc116727f81f82,0x5d4c42cae59cf13fc0,0x2cf15cc09e27a5b2b6,4]
set_option maxHeartbeats 0 in
theorem s30l5_7:s30L5 s30d5_7:=s30g5 (s30h 34 165 [0x7f458298160275bba9,0x894e6bea53efc6577f,0xb4c932a531b9677c7d,24]) (by decide+kernel)
def s30_d_5:=(((s30d5_0 ++ s30d5_1) ++ (s30d5_2 ++ s30d5_3)) ++ ((s30d5_4 ++ s30d5_5) ++ (s30d5_6 ++ s30d5_7)))
theorem s30_l_5:s30L5 s30_d_5:=(LevelN_append (LevelN_append (LevelN_append s30l5_0 s30l5_1) (LevelN_append s30l5_2 s30l5_3)) (LevelN_append (LevelN_append s30l5_4 s30l5_5) (LevelN_append s30l5_6 s30l5_7)))
def s30_x_5:=toC16 s30_d_5
set_option maxHeartbeats 0 in
theorem s30_n_5:295=s30_d_5.length:=by decide+kernel
abbrev s30L6:=LevelN true s30_T 6
theorem s30g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s30_T 5 62 62 295 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s30_PM s30_QM s30_C16 s30_K16 s30_t.perms s30_x_5 Wp hs=true):s30L6 Wp:=levelStep_fast (nl:=295) (nx:=s30_x_5) hs s30_cfg s30_l_5 s30_n_5 rfl h
def s30d6_0:=s30s 40 [0x482eea085db83d7c3d,0x4085d0848bb1021742,0x870bae821742602ea,0xa10f1753042e82085d,0x63fab23f60a3f08c0b,0x3002f82005f4ba3fab,0xfaba3f00c0be00f17d,0x185b6223f1363fabe3,0xc30be08617dd0c2da4,0xaa41786302f8c3c5f4,0xfac23f45e3fd4954bb,0x2fa1b1f9071f907d45,0x35149]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s30l6_0:s30L6 s30d6_0:=s30g6 (s30h 686 62 [0xb08a9a1b6e1851b7b0,0xc5663654540cd7b3c8,0xf2b1b68a0d893f31b6,0x44c12b3da1af12cac6,0x60dee94f0e891546a2,0x30731a2a35c9a08400,0x29260939ed087c4b80,0x183e0f8b6d0f145a29,0x5e78b0a4a63410800c,0xdbf806dcedb437c3a2,0x80db602520c1b261df,0x49e0906127a52d0d84,0xa48094b405f80c293,0xed1494c96299820e9b,0x2523785be852306c2d,0xd34dbe0b78302bc585,0xd53d06976e5e5dc765,0x3e99e9de944a2d9751,0x3d39897beb92af4281,0xe99bc92494d2622c95,0x4abb53f7a42534e5ed,0xd0037c48a2d57a57a2,0xebfba7aba69a532ef7,0x52f793e96eb5e93bca,0x992fc9a013122064d2,0x9bbcef4a58752933d3,0xc83270060c6f18c3fc,0x6e10f0e0ed88260cb9,0x787076c413065ce7b2,0x21e1c1db108c1a6670,0x888cba609834cc8adc,0x8811288cc8a72800c3,0x62860d391022ae9947,0xe672516137087b3832,0x99831642e7288c219d,0x299a685b843d9e0c98,0x30699884c219d91604,0x33384deb873b451780,0xde81836df00c70742c,0xb02a9f1c1d0b0ce782,0x53e51cb85a10534e5d,0x121425f3e410e61624,0x9cbd2e38d5e8076ec2,0xcc84d9c465e2680084,0xa84551a89300640676,0xd4260e7251646866c1,0xfbf64c849a7c1db114,0xa307b1963122e344e0,0xe6b34db63a8e3a2ce7,0x21269f07168e672d4c,0xfbcb53831c7c948807,0x46305]) (by decide+kernel)
def s30d6_1:=s30s 40 [0x506a2e899d45e2923f,0xfeac05749a8afa9b17,0x5f4da8bfa8e17dd6a2,0xe264f17c4c822fea60,0x745e5747e7345e7347,0x82d9cf905b24720ba5,0xb18fc488ec488fc48c,0xead47e35c7e35e417e,0xe8a905e25e3f25f20b,0x574920beda41750482,0xbeea417f0482ba490,0xe8fe41e2f82905f907,0x98517eb28fd0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s30l6_1:s30L6 s30d6_1:=s30g6 (s30h 619 159 [0x7df26615000dee2451,0x51232516bdfba8c647,0xd2cb4461d1da116c6a,0x676057270688d2b7,0x535089df457d098227,0xc36a343afa130060a,0x3458305a80c1a91ff0,0x894dff2c1635111c18,0x728cba4e7bf911e39a,0x4e8b28b952e9966cea,0x9894c39df143079a57,0xbb69237b07d805e14a,0x1098233bc02f0aac1d,0x19de67245a30660d33,0x22c01bd8322f3320c1,0x6a35d941083076efa,0xdc21e1d1db10333813,0xed88306864c1a8d764,0x498351a883042f33a6,0x8775f875fae8c1ec4a,0x392b446205a6f4d0c9,0xdfe834dc50a1984f87,0xd0111119810d47ae10,0xd0686613e0d37a369b,0x10382599c1db1caca0,0x1e604399c1f7efb282,0x4737632c6385f1643b,0xce69b6c751c7459cf,0x704b3383b63d99ca66,0x31a1cce0c71f650420,0xefb8c7247a4fa57bef,0xdeebdfba894b128eb,0x1909b03f216c4244a0,0x17c927d084d8747685,0x14901a193068888b0c,0xb0874603044e2066b8,0x61c980c2888cbc92f,0x4a713afd7227f847ac,0x101a1a2c20c0183803,0xcd820c330022f8062c,0x58d4447261d9c1cc92,0x8947351ebc48212fd0,0xba47a92e98425fa047,0xa2ba65893a4bd65d88,0xce79198330645e610e,0x889c383e4cc8db022c,0x112f53]) (by decide+kernel)
def s30d6_2:=s30s 40 [0x112b9762122f0a605f,0xf2523f25310bec4c7f,0x765442f1271fc424e5,0x2fa4885f88d8ba8221,0x84f8870beea213e260,0x78be9a217c14427c43,0x9817e5022fc43c4f88,0x1f648baae47eadc7f2,0xeea0fea122d8b9245b,0x48be4ac7e4ac917ea0,0x122e9a3245eec3fec,0xe0245f4848bed89175,0xe8913dd122f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s30l6_2:s30L6 s30d6_2:=s30g6 (s30h 655 168 [0x53f8c21e29347c49ca,0x949304bd800cef2508,0x2d0cd84ff2b42d21fe,0x9c2942ff0cc1a66246,0x6674539b72949da462,0x5700d3ae1660716c49,0x7b00d6a81ab519806a,0xb722778499845d99f9,0x61c3f271228f147fa7,0x246337a996724c849a,0xc625c181b15216293,0x18422c4894a130e8ed,0x222fc0daaf00366a5c,0x3f22768c00dda81b95,0xdeaf04fda499880c1,0xf44881c15888e06fd4,0xa06cd49dc4900d3aaf,0xc757651c4881c55afc,0xa12600c16fd129c281,0x6a50500c1f15a10356,0xab5f94ad05080c3039,0x94060c1035aa2c1039,0x299def79fe7149a53b,0xf5281bd56fb036abc5,0x4d76e0745539b7281c,0xba81d552e55d327607,0x940edad7fdfedc880e,0x5fcbeedf327fedf392,0xdb7e071540dfaedf6e,0xc60c0efa9df2077549,0x25867399cb323b76d2,0x3b77d1ce5a11834ce7,0x78d529881e1508418,0xd8e40f2af08f8745a4,0x2440f3ac56e10f0e8e,0x6c7207a5418343e8b4,0x1eb58f003c2b1c7cb7,0x58c21cb63d181ed588,0xb43b61903e2a1081ef,0x684cc48c40b2dc0f9a,0xb8ce45f007dd401f55,0xa819cc4440306af065,0xd5068c0fda9b2dc0fc,0xa8ce45f081ff5081f,0xa81e754e02035ce410,0x4538477c93b48c40f5,0x102ae1660716c49667,0xcc83602095040ea330,0x3daa8078d53c22cc4,0x9128c9ea79c9dcba3c,0x44ac849a61d34f9228,0xb838c45b206c54bb38,0x4a01f35084d8747684,0xaa4d0c182082d5a489,0x26a408454107af0041,0xdea2c13f6902155204,0x22764c133100fda803,0x86d62239ffdfe0c13f,0xa93b8904207d551220,0xd40cc448cff91fc106,0x88d4110ac71904207d,0x50830060e422ff08e0,0x44aa3fe72034608207,0]) (by decide+kernel)
def s30d6_3:=s30s 40 [0xe08913c1122f9c244f,0x1fabb1fb0245f3c489,0x7a68cf17d31a32fabd,0x2405d4880b2c5c7b68,0x40c0ba80f1753202e8,0x2ea46c5d3d63d3d23d,0xc5d6c70bae9b177036,0xd8bad8f1753362e826,0x582f9171f117485e60,0x4bb607c92c17ac0fd2,0x42f88f1fa4c05b483b,0x4397d278fc968fc96a,0x21c7e90]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s30l6_3:s30L6 s30d6_3:=s30g6 (s30h 771 260 [0x275c8cf0739a360830,0x652bd42d25d300c182,0x570b21d25d3b94b927,0x44525677cc0456a08a,0xfcee08b54ee77041ea,0x676fd926e4117a8ffb,0xbe4118ab72459ce603,0x9fcffc71821156be33,0xcee65a74e16e82235,0x28c119dc739e2cb086,0x74a6fa52b433065ce6,0x6140c4efb0c36e4ece,0x7536008d5458023356,0x3047aa08ed411ca823,0x895a387368e08fd7d8,0x27738235501b1f1310,0xfa2024550486a09054,0xda7b81416743bea531,0x4754e06dce08fd49b9,0x3550125aa50124aa02,0x967482492e08dd5209,0xa5991b2f1d25e5d34e,0x9290a411caa2024f54,0x520d9824b54e6d4b70,0xe46a4127aa03660945,0x76a9264e57e8e88122,0x126ab5134e8bf5704,0x4f016484882094d419,0xc4a411eaa72412aaa7,0xd66204a6bc94e9d29e,0x54c12baa70c03d307b,0x2da9b08f1cdbd80259,0xc1825f5404baa80c01,0x3004c2a8d0d4dbce0,0x9d5a8099550131a832,0x3b012dab4343160809,0x3a304c03b113131a9c,0x5a85fc3533102fe6c2,0xc998817f36009b5413,0xe2a09bd782fe047061,0x352e4ff7e4e5e5d304,0x9d57309937faae9027,0x9b6025d5cc04aea880,0xb8099d4b3013bae63e,0x5133013ca826f504d6,0x52247dd34d11b809d5,0x9d6a6aeae9e132027b,0xab7013ea8321ff53d7,0xfea440d8097d73012c,0x504daa9d80a0540c04,0xa830060c13eaf60271,0x506bc8370d4060c120,0x80a1d7872340285540,0x16a80a25519bd85b06,0x68047af4c027f84705,0xe0ed88243501842405,0x30dcb9cc5a26e10930,0x444447041bae51d600,0x51ea9c0146aa61a1c,0x55134c148aa030dc21,0xa0295540526a8c8091,0xeb82995061ba029756,0x10536b1ebf5c0a1d06,0xc130ab46e2dd7053ab,0x50aa029f5426eb8b0d,0xa4551a1a8de7060c1,0x50152aa02a35064060,0x9ce0d4e7cc010153ab,0x4289455a6980c999c8,0x263f969f440552a912,0x2835e2a15590934c3f,0x10123a82a358c149a8,0xf32ce6250d71e79a15,0xce7905b36c6098d63c,0x1c3f260aad629c4d4c,0x9335f8df1c60c849a6,0x4abec14aa82855ecc5,0x706f71228f20249505,0x7d393f5f7be4f9856a,0x42953a704cabed3a76,5]) (by decide+kernel)
def s30d6_4:=s30s 40 [0xe90f15d3242ba6485f,0xfe0ace5d5263f48c0b,0x451fd6b1fa511fd691,0x494cbf80f15d3602b9,0x8cba2fba385b4a63f7,0xe2b47ee85697d8c8fd,0x3dd1e2fa6744f4ce8b,0x5f28e3f28e70bee981,0xfc849c2fb1b1fb1b38,0x85f4c709e08e17c848,0x4be8b4117d81c27b03,0xc1f82f45d11a3f0423,0x9813c11e2bc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s30l6_4:s30L6 s30d6_4:=s30g6 (s30h 627 324 [0x3a211eb1e94e029f5a,0xf98297512e6f63d131,0x67fb9a4153ab1e10f3,0x6e60ab553950a9999e,0x6cd69e62c803502144,0x7ba9c9cff8ba5c57c8,0x225380a856b3cca4c8,0x901817398b30e0ed8a,0xce88d1d1cc740060c1,0xd91228a601d88989d9,0x6b8cadc4a7dfbec4e0,0x19471b5091239c5d36,0x99836448a398ec81db,0x8944d8afdf62531c7d,0x5efd87f7ec191af4a5,0xca5eccfb018ad40ac8,0x832679e637308538dc,0x9af5a1b594ad4c0640,0xfbd802ff08e88d3adf,0x56e10930e0ed884b7a,0x2c112ad12ac1822664,0xfe38cab7c66c1a1c62,0x96645399e654e2e405,0x238ce418a2d98b6679,0x34c387e4e2451e2f66,0x5f4356b4c04ce4d909,0xaca5ca7151919f7076,0x6bcf3084b5af3dbd11,0x52b73e42a173921d44,0x8052b5384252e7988e,0x69d39695a73bfde652,0x4abe1d192715397cbf,0x66c133224c383b6213,0xce53391c1e731e068d,0x5938b6274e59914e27,0x4f29c0e8f13a7446e4,0x4f91976ff4a251342b,0x3394c4e10c849a61d3,0x7d9f27673ce5388e9d,0x39e7c5c79e61099f5c,0xa214a8992a653e79e7,0x215a74f77a215e72d0,0x4cee58cba64ef8ba5a,0xaf1fc53be102af5497,0x1081c1228f076c4158,0x4060948a284510566a,0xe4e5e5d3c2f8f084a5,0x322fe94a0ac54939f7,0x32315912211478a949,0xc7ccbad18ad3938b20,0xad550a51645ddbdd4,0xfcc93264af7f4642c8,0x232253d8452df]) (by decide+kernel)
def s30d6_5:=s30s 23 [0xe98115d30227a6045f,0xa6ada5f2ce3f4c59cb,0xe98f13cb58fd316b2f,0xad9e2fd6f3c5f4cc0a,0xe69c7e96cf174ad8fc,0x7d81e2bb03c4f6078b,0xf3023f302c0bf5c581,0x10b1f90b605]
set_option maxHeartbeats 0 in
theorem s30l6_5:s30L6 s30d6_5:=s30g6 (s30h 340 314 [0xb544a731015cad469c,0xae2321ff583269482b,0xb7b27d2e7ef8f3015e,0x880afd73c5c9415aa8,0x1228f076c5fff24938,0x25ed69e8967245980c,0x6ad0d20358439ce604,0x671133ccda98bff057,0x654d79944a20fa235f,0xe657223593ee60c88d,0xc99339ccf3ce793e79,0xfffcc1644a5ffa733c,0xe289d9f7ed29ccf3e2,0xab47a21676eaf1c64e,0x4783b639cedd5d3058,0xca0304b39242206091,0xc162a9120435478439,0xa3267bf578e3264efd,0x5556848912f2b43ebc,0xac80c87d648497b43a,0xa34e02b9544cb53390,0x58eb82c80af571312,0x4adc82bf52e7b129ec,0x51cc8caf61fef60b25,0x60914783b629cbff98,0x84252e646252244cc0,0xf3002c75bfe10d2055,0xa25147d14aca9d13ff,0xb2bd4e0c8a5655d69c,0xc9d133cd3a7ccae452,0xb257ff94b9]) (by decide+kernel)
def s30_d_6:=((s30d6_0 ++ (s30d6_1 ++ s30d6_2)) ++ (s30d6_3 ++ (s30d6_4 ++ s30d6_5)))
theorem s30_l_6:s30L6 s30_d_6:=(LevelN_append (LevelN_append s30l6_0 (LevelN_append s30l6_1 s30l6_2)) (LevelN_append s30l6_3 (LevelN_append s30l6_4 s30l6_5)))
def s30_x_6:=toC16 s30_d_6
set_option maxHeartbeats 0 in
theorem s30_n_6:223=s30_d_6.length:=by decide+kernel
def s30_d_7:=s30s 21 [0x3fd43f183f003f083d,0x43f883f143f903f132,0x6c3d403d3463f243f9,0x3f383f743fc03f483f,0x603f3c3f4c3f04]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s30_l_7:LevelN true s30_T 7 s30_d_7:=levelStep_fast (nl:=223) (nx:=s30_x_6) (s30h 940 62 [0x4130bd0b8bd030bf07,0x6d8a14285151515153,0xb8570a68170601cd83,0xc589b6e584b7b075c2,0xe2ae2ae2a3601c1885,0xdb68a06144c1dbd83a,0xfb11717a46bddaf516,0xd7bd371a6e3c548d04,0x144a24557c685829e0,0x852252035ef46d7bd1,0x83f60e0b9614948942,0xb289aedf602fc41c98,0x7bdeaf89136d26c8b2,0xcecf414f622e2f48cd,0xcd7a6e34dc78a9b080,0x8d34aaf087bae069e0,0x98d8335e8d9af44512,0xe0c41cd8b2b2850a15,0xb2ed8ab8ab8af75602,0xa0f43ea349492c2583,0x5f1a0b442ec45c5e91,0x4cfe83c189b7be2db,0x6d07d714bf1ae28903,0xb6ca56c51450a06f74,0xe699bd8630765db115,0x1f2fc490f2a062a2ac,0xb3d02be22e2f48c87c,0x9b07e2df5f1a6c2033,0xbf12890306cfe43c18,0x50a068e8d90fa2a694,0x8abbd8379cb62b396c,0xcb0560f4bf6283c8ab,0x43e437b470bd1115b2,0xf42e2e1c381e5928e9,0x2f444db66ccf4ce4c2,0x23e57bad0d17e0f46c,0x6d8a14285116e92fe9,0x6db601075a39e0c7bb,0x8771f137a7def33b43,0xb8bd0b1efc11f42be2,0x63df8b463dcaf59da7,0xfdacf4da5368d67a40,0x468252bc6d1b41667c,0xcf9fa1b17f58b8bd0a,0xf3c18c3ae92b292b1a,0x69d1af8c3dccf9d468,0x18759eeb4c3ac199c0,0x2579495888ccf9fa03,0xced0d804dd656fe0c6,0xa2874a09f1ffa4957c,0xb06672631abe0dbadf,0xa567a6706f687ad31a,0x503bf66676dbf2b653,0x6c67d6db415f9a2d36,0x364bb96cbfcb3f7ece,0xd046d6d1dff8d3ac18,0xcce044ee7377a6f8e5,0xf0667068d7f5a69d60,0x2f067ddbcd668199fb,0x1b2a6bd0a4ad10aeac,0xefbf8fa54a7c91ad09,0x5e9d9f77fd972c9eca,0x9022ae8b7b6dd167dc,0xfa2fef48905a15a812,0x178301e65950b4a6f0,0xf984d5656d79e65bd7,0x40fe16372fb9ce9e8b,0x6180f7dd3603e47525,0x33d35dcd1f7316756f,0xcf34fdccf36f3f2f39,0xcff87e565654b62dcb,0xbf76c90abaf41fff7c,0x752902042fd05c5e91,0x697837ee078ff97dc8,0xbe8cfede85c5688615,0xbd0eabd6edbee72efd,0xbea234ea03471ba6df,0x9b1ff243a899ca1ea2,0xdbfc36c3db2c2a7bf2,0x7bee5fa503e7fc6da9,0xe5fd69d39935e5e0d8,0xd4971743f291d5e62d,0xf995f837b4fcdb0faf,0xbf4a53dd3fd4ea3a54,0x14b62dcb9ff0]) s30_cfg s30_l_6 s30_n_6 rfl (by decide+kernel)
def s30_x_7:=toC16 s30_d_7
set_option maxHeartbeats 0 in
theorem s30_n_7:21=s30_d_7.length:=rfl
def s30_d_8:=s30s 1 [31]
set_option maxHeartbeats 0 in
theorem s30_l_8:LevelN true s30_T 8 s30_d_8:=levelStep_fast (nl:=21) (nx:=s30_x_7) (s30h 27 62 [0x2f4db6db6ceced8307,0x3d33d33d0307a360f4,0x36db3d3]) s30_cfg s30_l_7 s30_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T:Nat:=0xaf80af80af80af8
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s31_B s19_B s19_L (by decide+kernel)
def s31_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[8,16,32,64,0x80,0x200,0x800]
def s31_QM:List Nat:=[1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s31s:=Packed.states g_in4 g_bank 10
def s31h:=Packed.hints s31_code
def s31_d_4:=s31s 1 [15]
set_option maxHeartbeats 0 in
theorem s31_l_4:LevelN true s31_T 4 s31_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s31h 2 1 [0xc1]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T:Nat:=0x3a803a803a803a8
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s32_B s10_B s10_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[8,32,0x80,0x100,0x200]
def s32_QM:List Nat:=[1,2,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s32s:=Packed.states g_in4 g_bank 10
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 1 [15]
set_option maxHeartbeats 0 in
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s32h 2 1 [0x81]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T:Nat:=0x3a8eea003a8eea0
def s33_R:List Nat:=[0,1,2,3,4]
def s33_E:List (Nat×Nat×Nat):=[(0,4,5),(1,8,10),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0x2222000022220000,3,[2,3],false):=mkSlice (w:=17) s33_B s2_B s2_L (by decide+kernel)
theorem s33_s_1:SliceProp true s33_R s33_T (0x500050005000500,3,[1,4],false):=mkSlice (w:=8) s33_B s2_B s2_L (by decide+kernel)
theorem s33_s_2:SliceProp true s33_R s33_T (0x5500550055005500,4,[1,2,4],false):=mkSlice (w:=8) s33_B s17_B s17_L (by decide+kernel)
theorem s33_s_3:SliceProp true s33_R s33_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s33_B s8_B s8_L (by decide+kernel)
theorem s33_s_4:SliceProp true s33_R s33_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s33_B s19_B s19_L (by decide+kernel)
theorem s33_s_5:SliceProp true s33_R s33_T (0xf000f000f000f00,4,[0,1,4],false):=mkSlice (w:=8) s33_B s8_B s8_L (by decide+kernel)
theorem s33_s_6:SliceProp true s33_R s33_T (0xf0f00000f0f0000,4,[0,3,1],false):=mkSlice (w:=16) s33_B s19_B s19_L (by decide+kernel)
theorem s33_s_7:SliceProp true s33_R s33_T (0x3333000033330000,4,[0,3,2],false):=mkSlice (w:=16) s33_B s19_B s19_L (by decide+kernel)
theorem s33_s_8:SliceProp true s33_R s33_T (0xa0a00000a0a0000,3,[1,3],false):=mkSlice (w:=17) s33_B s2_B s2_L (by decide+kernel)
theorem s33_s_9:SliceProp true s33_R s33_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s33_B s10_B s10_L (by decide+kernel)
theorem s33_s_10:SliceProp true s33_R s33_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s33_B s32_B s32_L (by decide+kernel)
theorem s33_s_11:SliceProp true s33_R s33_T (0xcccccccccccccccc,5,[0,2,3,4],false):=mkSlice (w:=2) s33_B s31_B s31_L (by decide+kernel)
theorem s33_s_12:SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f,7,[0,3,1,4],false):=mkSlice (w:=0) s33_B s21_B s21_L (by decide+kernel)
theorem s33_s_13:SliceProp true s33_R s33_T (0x3333333333333333,6,[0,3,4,2],false):=mkSlice (w:=0) s33_B s27_B s27_L (by decide+kernel)
theorem s33_s_14:SliceProp true s33_R s33_T (0xaaaaaaaaaaaaaaaa,6,[2,1,3,4],false):=mkSlice (w:=1) s33_B s11_B s11_L (by decide+kernel)
theorem s33_s_15:SliceProp true s33_R s33_T (0x3300330033003300,3,[0,4,2],false):=mkSlice (w:=8) s33_B s0_B s0_L (by decide+kernel)
theorem s33_s_16:SliceProp true s33_R s33_T (0x2222222222222222,4,[2,3,4],false):=mkSlice (w:=1) s33_B s7_B s7_L (by decide+kernel)
def s33_Z:List SliceD:=[(0x2222000022220000,3,[2,3],false),(0x500050005000500,3,[1,4],false),(0x5500550055005500,4,[1,2,4],false),(0x8888888888888888,4,[2,3,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0xf000f000f000f00,4,[0,1,4],false),(0xf0f00000f0f0000,4,[0,3,1],false),(0x3333000033330000,4,[0,3,2],false),(0xa0a00000a0a0000,3,[1,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,7,[0,3,1,4],false),(0x3333333333333333,6,[0,3,4,2],false),(0xaaaaaaaaaaaaaaaa,6,[2,1,3,4],false),(0x3300330033003300,3,[0,4,2],false),(0x2222222222222222,4,[2,3,4],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s33_s_0
 · exact s33_s_1
 · exact s33_s_2
 · exact s33_s_3
 · exact s33_s_4
 · exact s33_s_5
 · exact s33_s_6
 · exact s33_s_7
 · exact s33_s_8
 · exact s33_s_9
 · exact s33_s_10
 · exact s33_s_11
 · exact s33_s_12
 · exact s33_s_13
 · exact s33_s_14
 · exact s33_s_15
 · exact s33_s_16
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[(0,1,3)]),(12,[]),(13,[]),(14,[]),(15,[]),(13,[(0,1,2)]),(16,[]),(13,[(0,1,2),(3,4,0)])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[5,7,9,10,11,13,14,15,19,21,23,24,25],[0,1,2,3,4,6,8,12,16,17,18,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[32,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x1000000,0x2000000]
def s33_QM:List Nat:=[1,2,4,8,16,64,0x100,0x1000,0x10000,0x20000,0x40000,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 20 20 0x7ffff 13 19 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65544,6) else (65542,6)) else (bif bt v 5 then (65541,6) else (18,6))) else (bif bt v 4 then (bif bt v 5 then (16,6) else (15,6)) else (bif bt v 5 then (8,6) else (5,6)))) else (bif bt v 3 then (bif bt v 4 then (65540,5) else (65539,5)) else (bif bt v 4 then (14,5) else (11,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (10,5) else (9,5)) else (bif bt v 4 then (6,5) else (4,5))) else (bif bt v 3 then (bif bt v 4 then (3,5) else (1,5)) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (7,4) else (0,4)) else (2,3)) else (65538,2)))
def s33s:=Packed.states g_in5 g_bank 10
def s33h:=Packed.hints s33_code
def s33_d_5:=s33s 3 [0x9785088d2f1614465e,0x5a446]
set_option maxHeartbeats 0 in
theorem s33_l_5:LevelN true s33_T 5 s33_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s33h 3 20 [0xf4d]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide+kernel)
def s33_x_5:=toC16 s33_d_5
set_option maxHeartbeats 0 in
theorem s33_n_5:3=s33_d_5.length:=rfl
def s33_d_6:=s33s 16 [0x23f1c63d25e3f2923f,0xf3123f4522f3a22f3a,0x7916822f1611f82105,0xf14208be2347c08469,0x1771d8f71e822d25]
set_option maxHeartbeats 0 in
theorem s33_l_6:LevelN true s33_T 6 s33_d_6:=levelStep_fast (nl:=3) (nx:=s33_x_5) (s33h 121 20 [0xf1320e836d6db224c6,0xc291e2545615456548,0x181becaa676b0f1b69,0x420377dc68fdc0edf7,0xad1129388d2554e027,0xa224ef3bc5859201a9,0xdf9713b603c4a6ed35,0xc30bf3bf726ed6f1f0,0xe550f19c1d0f33]) s33_cfg s33_l_5 s33_n_5 rfl (by decide+kernel)
def s33_x_6:=toC16 s33_d_6
set_option maxHeartbeats 0 in
theorem s33_n_6:16=s33_d_6.length:=rfl
def s33_d_7:=s33s 13 [0x3f883f903fd43f443f,0xdc3f303f103fa43f24,0x603f3c3f4c3f043f]
set_option maxHeartbeats 0 in
theorem s33_l_7:LevelN true s33_T 7 s33_d_7:=levelStep_fast (nl:=16) (nx:=s33_x_6) (s33h 251 20 [0xbca89c2d89f1ac4a19,0x4ed8cf12296d91279e,0x5c52db20e79ebc889c,0x9719c1f6ca2575e85b,0x44cc0e131a44c1e360,0xa2263ccc89838c5037,0x4164ca43ddafcc5bf0,0x1266157e6446be58e6,0x6be564e63c9d770a05,0x1863ee30b2657d400c,0x889db6f882d6a40dcf,0xf3aef444d6fe92e2d6,0x5e970c7b863dcb26fc,0x855fe20ff7a41f20fb,0x2474fcf1925f404bee,0x2a35f1bbd5a13ba0e,0x75515b3c62eff7a59f,0xe03c4977e01e6b4361,0x3b20fb]) s33_cfg s33_l_6 s33_n_6 rfl (by decide+kernel)
def s33_x_7:=toC16 s33_d_7
set_option maxHeartbeats 0 in
theorem s33_n_7:13=s33_d_7.length:=rfl
def s33_d_8:=s33s 1 [31]
set_option maxHeartbeats 0 in
theorem s33_l_8:LevelN true s33_T 8 s33_d_8:=levelStep_fast (nl:=13) (nx:=s33_x_7) (s33h 28 20 [0xe2b8ae2b8edef98af3,0xccfbc6633198cf777a,0x3ff]) s33_cfg s33_l_7 s33_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 9 := lowSearch s33_B s33_l_8 (by decide +kernel)

def s34_T:Nat:=0x3aacc8803aacc88
def s34_R:List Nat:=[0,1,2,3,4]
def s34_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,24,28),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false):=mkSlice (w:=0) s34_B s22_B s22_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[3,7,10,11,14,15,17,19,21,23,24,25],[0,1,2,4,5,6,8,9,12,13,16,18,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[8,0x80,0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000]
def s34_QM:List Nat:=[1,2,4,16,32,64,0x100,0x200,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 1 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s34s:=Packed.states g_in5 g_bank 10
def s34h:=Packed.hints s34_code
def s34_d_6:=s34s 1 [31]
set_option maxHeartbeats 0 in
theorem s34_l_6:LevelN true s34_T 6 s34_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s34h 4 1 [0x57bc1]) s34_cfg (LevelN_nil true s34_T 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T:Nat:=0xeeffe200eeffe2
def s35_R:List Nat:=[0,1,2,3,4]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false):=mkSlice (w:=0) s35_B s24_B s24_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[1,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23],[0,2,3,4,16,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[2,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000]
def s35_QM:List Nat:=[1,4,8,16,0x10000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 1 0x3fff 18 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s35s:=Packed.states g_in5 g_bank 10
def s35h:=Packed.hints s35_code
def s35_d_6:=s35s 1 [31]
set_option maxHeartbeats 0 in
theorem s35_l_6:LevelN true s35_T 6 s35_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s35h 4 1 [0x97bc1]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T:Nat:=0xfeee2000feee2
def s36_R:List Nat:=[0,1,2,3,4]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
theorem s36_s_0:SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f,6,[0,1,4,3],false):=mkSlice (w:=0) s36_B s24_B s24_L (by decide+kernel)
def s36_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,6,[0,1,4,3],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=by
 intro s hs;simp only [s36_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s36_s_0
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15,16,17,18,19],[0,2,3,4,8,12,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide+kernel)) (by decide+kernel)
def s36_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000]
def s36_QM:List Nat:=[1,4,8,16,0x100,0x1000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s36_C16:=toC16 s36_t.cuts
def s36_K16:=toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 1 1 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s36_PM s36_QM s36_C16 s36_K16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s36s:=Packed.states g_in5 g_bank 10
def s36h:=Packed.hints s36_code
def s36_d_6:=s36s 1 [31]
set_option maxHeartbeats 0 in
theorem s36_l_6:LevelN true s36_T 6 s36_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s36h 4 1 [0x87bc1]) s36_cfg (LevelN_nil true s36_T 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def s37_T:Nat:=0xeefaeefaeefaeefa
def s37_R:List Nat:=[0,1,2,3]
def s37_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s37_B:baseOK s37_T s37_R s37_E=true:=by decide+kernel
def s37_Z:List SliceD:=[]
theorem s37_Z_ok:∀ s ∈ s37_Z,SliceProp true s37_R s37_T s:=fun _ h=>by cases h
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide)) (by decide+kernel)
def s37_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s37_QM:List Nat:=[1,4,0x100,0x1000]
def s37_C16:=toC16 s37_t.cuts
def s37_K16:=toC16 (s37_t.kws.map mkKwM)
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s37_PM s37_QM s37_C16 s37_K16:=mkDagCfg s37_B s37_tp (by decide+kernel)
def s37_code (_:Nat):Nat×Nat:=(65536,65536)
def s37s:=Packed.states g_in4 g_bank 10
def s37h:=Packed.hints s37_code
def s37_d_3:=s37s 1 [15]
set_option maxHeartbeats 0 in
theorem s37_l_3:LevelN true s37_T 3 s37_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s37h 0 0 [0]) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 4 := lowSearch s37_B s37_l_3 (by decide +kernel)

def s38_T:Nat:=0xaac0aac0aac0aac0
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s38_B:baseOK s38_T s38_R s38_E=true:=by decide+kernel
theorem s38_s_0:SliceProp true s38_R s38_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s38_B s1_B s1_L (by decide+kernel)
def s38_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z,SliceProp true s38_R s38_T s:=by
 intro s hs;simp only [s38_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s38_s_0
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide+kernel)) (by decide+kernel)
def s38_PM:List Nat:=[64,0x80,0x200,0x800,0x2000,0x8000]
def s38_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def s38_C16:=toC16 s38_t.cuts
def s38_K16:=toC16 (s38_t.kws.map mkKwM)
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s38_PM s38_QM s38_C16 s38_K16:=mkDagCfg s38_B s38_tp (by decide+kernel)
def s38_code (_:Nat):Nat×Nat:=(65541,65541)
def s38s:=Packed.states g_in4 g_bank 10
def s38h:=Packed.hints s38_code
def s38_d_3:=s38s 1 [15]
set_option maxHeartbeats 0 in
theorem s38_l_3:LevelN true s38_T 3 s38_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s38h 1 1 [0]) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T:Nat:=0xeee2ece0eee2ece0
def s39_R:List Nat:=[0,1,2,3,4]
def s39_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s39_B:baseOK s39_T s39_R s39_E=true:=by decide+kernel
theorem s39_s_0:SliceProp true s39_R s39_T (0xf0f0f0f0f0f0f0f,4,[3,0,4,1],false):=mkSlice (w:=0) s39_B s38_B s38_L (by decide+kernel)
theorem s39_s_1:SliceProp true s39_R s39_T (0xaaaaaaaaaaaaaaaa,4,[2,3,4,1],false):=mkSlice (w:=1) s39_B s37_B s37_L (by decide+kernel)
theorem s39_s_2:SliceProp true s39_R s39_T (0xff00ff00ff00ff,4,[2,0,4,1],false):=mkSlice (w:=0) s39_B s25_B s25_L (by decide+kernel)
theorem s39_s_3:SliceProp true s39_R s39_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s39_B s15_B s15_L (by decide+kernel)
def s39_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[3,0,4,1],false),(0xaaaaaaaaaaaaaaaa,4,[2,3,4,1],false),(0xff00ff00ff00ff,4,[2,0,4,1],false),(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s39_Z_ok:∀ s ∈ s39_Z,SliceProp true s39_R s39_T s:=by
 intro s hs;simp only [s39_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s39_s_0
 · exact s39_s_1
 · exact s39_s_2
 · exact s39_s_3
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[],[[]],[5,6,7,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,12,16,18,19,20,24,28])
set_option maxHeartbeats 0 in
theorem s39_tp:TabsP true s39_R s39_T s39_t:=mkTabsP (cutsGood s39_Z_ok (by decide+kernel)) (by decide+kernel)
def s39_PM:List Nat:=[32,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s39_QM:List Nat:=[1,2,4,8,16,0x100,0x200,0x1000,0x10000,0x40000,0x80000,0x100000,0x1000000,0x10000000]
def s39_C16:=toC16 s39_t.cuts
def s39_K16:=toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg:DagCfg true s39_R s39_T s39_E s39_t 4 4 0x3fff 18 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s39_PM s39_QM s39_C16 s39_K16:=mkDagCfg s39_B s39_tp (by decide+kernel)
def s39_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65540,2)) else (bif bt v 1 then (65537,2) else (1,2)))
def s39s:=Packed.states g_in5 g_bank 10
def s39h:=Packed.hints s39_code
def s39_d_3:=s39s 1 [0x2c62b]
set_option maxHeartbeats 0 in
theorem s39_l_3:LevelN true s39_T 3 s39_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s39h 0 4 [0]) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide+kernel)
def s39_x_3:=toC16 s39_d_3
set_option maxHeartbeats 0 in
theorem s39_n_3:1=s39_d_3.length:=rfl
def s39_d_4:=s39s 3 [0xdc2f6c37443e]
set_option maxHeartbeats 0 in
theorem s39_l_4:LevelN true s39_T 4 s39_d_4:=levelStep_fast (nl:=1) (nx:=s39_x_3) (s39h 1 4 [2]) s39_cfg s39_l_3 s39_n_3 rfl (by decide+kernel)
def s39_x_4:=toC16 s39_d_4
set_option maxHeartbeats 0 in
theorem s39_n_4:3=s39_d_4.length:=rfl
def s39_d_5:=s39s 1 [31]
set_option maxHeartbeats 0 in
theorem s39_l_5:LevelN true s39_T 5 s39_d_5:=levelStep_fast (nl:=3) (nx:=s39_x_4) (s39h 10 4 [0x5b8b8b08]) s39_cfg s39_l_4 s39_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 6 := lowSearch s39_B s39_l_5 (by decide +kernel)

def s40_T:Nat:=0xac80ac80ac80ac8
def s40_R:List Nat:=[0,1,2,3]
def s40_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s40_B:baseOK s40_T s40_R s40_E=true:=by decide+kernel
theorem s40_s_0:SliceProp true s40_R s40_T (0xaaaaaaaaaaaaaaaa,3,[1,3,2],false):=mkSlice (w:=1) s40_B s0_B s0_L (by decide+kernel)
theorem s40_s_1:SliceProp true s40_R s40_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s40_B s0_B s0_L (by decide+kernel)
def s40_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,3,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s40_Z_ok:∀ s ∈ s40_Z,SliceProp true s40_R s40_T s:=by
 intro s hs;simp only [s40_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s40_s_0
 · exact s40_s_1
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s40_t:Tabs:=(s40_C.map (mkCut true s40_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
theorem s40_tp:TabsP true s40_R s40_T s40_t:=mkTabsP (cutsGood s40_Z_ok (by decide+kernel)) (by decide+kernel)
def s40_PM:List Nat:=[8,64,0x80,0x200,0x800]
def s40_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s40_C16:=toC16 s40_t.cuts
def s40_K16:=toC16 (s40_t.kws.map mkKwM)
theorem s40_cfg:DagCfg true s40_R s40_T s40_E s40_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s40_PM s40_QM s40_C16 s40_K16:=mkDagCfg s40_B s40_tp (by decide+kernel)
def s40_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s40s:=Packed.states g_in4 g_bank 10
def s40h:=Packed.hints s40_code
def s40_d_3:=s40s 2 [0x1b0e9a1e]
set_option maxHeartbeats 0 in
theorem s40_l_3:LevelN true s40_T 3 s40_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s40h 0 2 [0]) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide+kernel)
def s40_x_3:=toC16 s40_d_3
set_option maxHeartbeats 0 in
theorem s40_n_3:2=s40_d_3.length:=rfl
def s40_d_4:=s40s 1 [15]
set_option maxHeartbeats 0 in
theorem s40_l_4:LevelN true s40_T 4 s40_d_4:=levelStep_fast (nl:=2) (nx:=s40_x_3) (s40h 4 2 [0xc3]) s40_cfg s40_l_3 s40_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 5 := lowSearch s40_B s40_l_4 (by decide +kernel)

def s41_T:Nat:=0x1afa1afa1afa1afa
def s41_R:List Nat:=[0,1,2,3]
def s41_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s41_B:baseOK s41_T s41_R s41_E=true:=by decide+kernel
theorem s41_s_0:SliceProp true s41_R s41_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s41_B s17_B s17_L (by decide+kernel)
def s41_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s41_Z_ok:∀ s ∈ s41_Z,SliceProp true s41_R s41_T s:=by
 intro s hs;simp only [s41_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s41_s_0
def s41_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s41_t:Tabs:=(s41_C.map (mkCut true s41_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
theorem s41_tp:TabsP true s41_R s41_T s41_t:=mkTabsP (cutsGood s41_Z_ok (by decide+kernel)) (by decide+kernel)
def s41_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x1000]
def s41_QM:List Nat:=[1,4,0x100,0x400,0x2000,0x4000,0x8000]
def s41_C16:=toC16 s41_t.cuts
def s41_K16:=toC16 (s41_t.kws.map mkKwM)
theorem s41_cfg:DagCfg true s41_R s41_T s41_E s41_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s41_PM s41_QM s41_C16 s41_K16:=mkDagCfg s41_B s41_tp (by decide+kernel)
def s41_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s41s:=Packed.states g_in4 g_bank 10
def s41h:=Packed.hints s41_code
def s41_d_4:=s41s 1 [15]
set_option maxHeartbeats 0 in
theorem s41_l_4:LevelN true s41_T 4 s41_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s41h 2 1 [0xc1]) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 5 := lowSearch s41_B s41_l_4 (by decide +kernel)

def s42_T:Nat:=0x3aa03aa03aa03aa
def s42_R:List Nat:=[0,1,2,3]
def s42_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s42_B:baseOK s42_T s42_R s42_E=true:=by decide+kernel
theorem s42_s_0:SliceProp true s42_R s42_T (0x3333333333333333,3,[0,3,2],false):=mkSlice (w:=0) s42_B s0_B s0_L (by decide+kernel)
def s42_Z:List SliceD:=[(0x3333333333333333,3,[0,3,2],false)]
theorem s42_Z_ok:∀ s ∈ s42_Z,SliceProp true s42_R s42_T s:=by
 intro s hs;simp only [s42_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s42_s_0
def s42_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s42_t:Tabs:=(s42_C.map (mkCut true s42_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
theorem s42_tp:TabsP true s42_R s42_T s42_t:=mkTabsP (cutsGood s42_Z_ok (by decide+kernel)) (by decide+kernel)
def s42_PM:List Nat:=[2,8,32,0x80,0x100,0x200]
def s42_QM:List Nat:=[1,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s42_C16:=toC16 s42_t.cuts
def s42_K16:=toC16 (s42_t.kws.map mkKwM)
theorem s42_cfg:DagCfg true s42_R s42_T s42_E s42_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s42_PM s42_QM s42_C16 s42_K16:=mkDagCfg s42_B s42_tp (by decide+kernel)
def s42_code (_:Nat):Nat×Nat:=(65541,65541)
def s42s:=Packed.states g_in4 g_bank 10
def s42h:=Packed.hints s42_code
def s42_d_3:=s42s 1 [15]
set_option maxHeartbeats 0 in
theorem s42_l_3:LevelN true s42_T 3 s42_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s42h 1 1 [0]) s42_cfg (LevelN_nil true s42_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 4 := lowSearch s42_B s42_l_3 (by decide +kernel)

def stop_T:Nat:=0x5f4e5c4c5b4ab8a8
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,1,17),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xc0000000c0,3,[0,5],false):=mkSlice (w:=6) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x22002200220022,4,[4,5,2],false):=mkSlice (w:=1) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0x22002200,3,[2,4],false):=mkSlice (w:=9) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0xc000c000c000c000,4,[4,5,0],false):=mkSlice (w:=14) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0x5500550055005500,6,[5,2,4,1],false):=mkSlice (w:=8) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xc000c000,3,[0,4],false):=mkSlice (w:=14) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,6,[5,4,0,2],false):=mkSlice (w:=10) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xf0f00000f0f0,6,[3,1,0,5],false):=mkSlice (w:=4) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xcc000000,3,[0,2],false):=mkSlice (w:=26) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0xcc000000cc000000,4,[5,0,2],false):=mkSlice (w:=26) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0x3333333333333333,7,[3,4,5,0,2],false):=mkSlice (w:=0) stop_B s34_B s34_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,5,[1,4,5,2],false):=mkSlice (w:=1) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0x55555555,6,[2,4,3,1],false):=mkSlice (w:=0) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0x33333333,6,[3,0,2,4],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0x505000005050000,3,[5,3,1],false):=mkSlice (w:=16) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xffff0000,6,[3,1,0,2],false):=mkSlice (w:=16) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xaa00aa00,4,[1,2,4],false):=mkSlice (w:=9) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,6,[4,1,0,5,3],false):=mkSlice (w:=0) stop_B s39_B s39_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0xf0f0f0f0,6,[3,1,0,4],false):=mkSlice (w:=4) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xf0000000f0,4,[1,0,5],false):=mkSlice (w:=4) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xc000c0,3,[0,4],false):=mkSlice (w:=6) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xcc0000,3,[0,2],false):=mkSlice (w:=18) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xcc00cc00cc00cc,6,[5,4,0,2],false):=mkSlice (w:=2) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0x55550000,3,[2,3,1],false):=mkSlice (w:=16) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0x303000003030,3,[3,0,5],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0x3333000000000000,3,[3,0,2],false):=mkSlice (w:=48) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0x5050505050505050,4,[3,1,4,5],false):=mkSlice (w:=4) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xcc000000cc0000,4,[5,0,2],false):=mkSlice (w:=18) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0x50505050,3,[4,3,1],false):=mkSlice (w:=4) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xcc000000cc00,4,[0,5,2],false):=mkSlice (w:=10) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0x220022,3,[2,4],false):=mkSlice (w:=1) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0x3030303030303030,4,[3,4,5,0],false):=mkSlice (w:=4) stop_B s42_B s42_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0x3333333300000000,5,[3,4,0,2],false):=mkSlice (w:=32) stop_B s40_B s40_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0x505000005050,3,[5,3,1],false):=mkSlice (w:=4) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xf000f0,4,[1,0,4],false):=mkSlice (w:=4) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xc0000000c000,3,[0,5],false):=mkSlice (w:=14) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xffff0000ffff0000,7,[3,1,5,0,2],false):=mkSlice (w:=16) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xff0000,4,[1,0,2],false):=mkSlice (w:=16) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0x5555000055550000,4,[3,1,2,5],false):=mkSlice (w:=16) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0xaa000000aa00,3,[1,2,5],false):=mkSlice (w:=9) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0x505050505050505,4,[5,3,4,1],false):=mkSlice (w:=0) stop_B s38_B s38_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[0,5,3,1],false):=mkSlice (w:=16) stop_B s37_B s37_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0x500050005000500,3,[5,4,1],false):=mkSlice (w:=8) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,7,[3,1,4,5,0],false):=mkSlice (w:=4) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0xffff0000ffff,9,[1,3,2,0,5],false):=mkSlice (w:=0) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0xff000000ff0000,5,[1,5,0,2],false):=mkSlice (w:=16) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0xff00ff00ff00ff,9,[1,4,5,0,2],false):=mkSlice (w:=0) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0xf000f000f000f0,5,[1,4,5,0],false):=mkSlice (w:=4) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0x330033,4,[0,2,4],false):=mkSlice (w:=0) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0xff000000ff00,7,[1,2,0,5],false):=mkSlice (w:=8) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xff000000ff,6,[1,0,2,5],false):=mkSlice (w:=0) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0x30303030,3,[3,0,4],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0x555500005555,4,[5,2,3,1],false):=mkSlice (w:=0) stop_B s38_B s38_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0x333300003333,4,[2,3,0,5],false):=mkSlice (w:=0) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0x3300330033003300,5,[4,5,2,0],false):=mkSlice (w:=8) stop_B s41_B s41_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,10,[1,4,5,2,0],false):=mkSlice (w:=8) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0xaa000000aa,3,[1,2,5],false):=mkSlice (w:=1) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0xf0000000f000,4,[0,5,1],true):=mkSlice (w:=12) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58:SliceProp true stop_R stop_T (0xffffffff,10,[3,1,0,2,4],false):=mkSlice (w:=0) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59:SliceProp true stop_R stop_T (0x550000005500,3,[5,2,1],false):=mkSlice (w:=8) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60:SliceProp true stop_R stop_T (0x3300330000000000,3,[4,2,0],false):=mkSlice (w:=40) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61:SliceProp true stop_R stop_T (0xaa00aa,4,[1,2,4],false):=mkSlice (w:=1) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62:SliceProp true stop_R stop_T (0xff00ff,7,[1,0,2,4],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_63:SliceProp true stop_R stop_T (0xff00ff00000000,4,[1,4,0,2],false):=mkSlice (w:=32) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_64:SliceProp true stop_R stop_T (0xff000000000000,3,[1,0,2],false):=mkSlice (w:=48) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_65:SliceProp true stop_R stop_T (0xf000f000f000f00,4,[4,1,0,5],false):=mkSlice (w:=8) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_66:SliceProp true stop_R stop_T (0x55005500,4,[2,4,1],false):=mkSlice (w:=8) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_67:SliceProp true stop_R stop_T (0xf000f00,3,[0,4,1],false):=mkSlice (w:=8) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_68:SliceProp true stop_R stop_T (0xff00ff00,7,[1,0,2,4],false):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xc0000000c0,3,[0,5],false),(0x22002200220022,4,[4,5,2],false),(0x22002200,3,[2,4],false),(0xc000c000c000c000,4,[4,5,0],false),(0x5500550055005500,6,[5,2,4,1],false),(0xc000c000,3,[0,4],false),(0xcc00cc00cc00cc00,6,[5,4,0,2],false),(0xf0f00000f0f0,6,[3,1,0,5],false),(0xcc000000,3,[0,2],false),(0xcc000000cc000000,4,[5,0,2],false),(0x3333333333333333,7,[3,4,5,0,2],false),(0xaa00aa00aa00aa,5,[1,4,5,2],false),(0x55555555,6,[2,4,3,1],false),(0x33333333,6,[3,0,2,4],false),(0x505000005050000,3,[5,3,1],false),(0xffff0000,6,[3,1,0,2],false),(0xaa00aa00,4,[1,2,4],false),(0xf0f0f0f0f0f0f0f,6,[4,1,0,5,3],false),(0xf0f0f0f0,6,[3,1,0,4],false),(0xf0000000f0,4,[1,0,5],false),(0xc000c0,3,[0,4],false),(0xcc0000,3,[0,2],false),(0xcc00cc00cc00cc,6,[5,4,0,2],false),(0x55550000,3,[2,3,1],false),(0x303000003030,3,[3,0,5],false),(0x3333000000000000,3,[3,0,2],false),(0x5050505050505050,4,[3,1,4,5],false),(0xcc000000cc0000,4,[5,0,2],false),(0x50505050,3,[4,3,1],false),(0xcc000000cc00,4,[0,5,2],false),(0x220022,3,[2,4],false),(0x3030303030303030,4,[3,4,5,0],false),(0x3333333300000000,5,[3,4,0,2],false),(0x505000005050,3,[5,3,1],false),(0xf000f0,4,[1,0,4],false),(0xc0000000c000,3,[0,5],false),(0xffff0000ffff0000,7,[3,1,5,0,2],false),(0xff0000,4,[1,0,2],false),(0x5555000055550000,4,[3,1,2,5],false),(0xaa000000aa00,3,[1,2,5],false),(0x505050505050505,4,[5,3,4,1],false),(0xf0f00000f0f0000,4,[0,5,3,1],false),(0x500050005000500,3,[5,4,1],false),(0xf0f0f0f0f0f0f0f0,7,[3,1,4,5,0],false),(0xffff0000ffff,9,[1,3,2,0,5],false),(0xff000000ff0000,5,[1,5,0,2],false),(0xff00ff00ff00ff,9,[1,4,5,0,2],false),(0xf000f000f000f0,5,[1,4,5,0],false),(0x330033,4,[0,2,4],false),(0xff000000ff00,7,[1,2,0,5],false),(0xff000000ff,6,[1,0,2,5],false),(0x30303030,3,[3,0,4],false),(0x555500005555,4,[5,2,3,1],false),(0x333300003333,4,[2,3,0,5],false),(0x3300330033003300,5,[4,5,2,0],false),(0xff00ff00ff00ff00,10,[1,4,5,2,0],false),(0xaa000000aa,3,[1,2,5],false),(0xf0000000f000,4,[0,5,1],true),(0xffffffff,10,[3,1,0,2,4],false),(0x550000005500,3,[5,2,1],false),(0x3300330000000000,3,[4,2,0],false),(0xaa00aa,4,[1,2,4],false),(0xff00ff,7,[1,0,2,4],false),(0xff00ff00000000,4,[1,4,0,2],false),(0xff000000000000,3,[1,0,2],false),(0xf000f000f000f00,4,[4,1,0,5],false),(0x55005500,4,[2,4,1],false),(0xf000f00,3,[0,4,1],false),(0xff00ff00,7,[1,0,2,4],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact stop_s_59
 · exact stop_s_60
 · exact stop_s_61
 · exact stop_s_62
 · exact stop_s_63
 · exact stop_s_64
 · exact stop_s_65
 · exact stop_s_66
 · exact stop_s_67
 · exact stop_s_68
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(7,[(2,1,2)]),(35,[]),(36,[]),(12,[(2,2,3)]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(18,[(2,1,2)]),(4,[(1,1,2)]),(43,[(2,1,4)]),(44,[(2,0,3)]),(36,[(2,1,3)]),(4,[(1,2,3)]),(45,[]),(46,[(0,3,4),(3,5,0)]),(44,[(2,2,3)]),(44,[(0,2,3)]),(47,[]),(48,[]),(44,[(0,2,3),(3,5,0)]),(44,[(0,0,3)]),(49,[]),(50,[]),(51,[]),(52,[]),(44,[(1,0,3)]),(53,[]),(46,[]),(17,[(3,1,4),(1,5,2)]),(4,[(3,0,3)]),(17,[(3,1,4)]),(44,[(2,0,3),(3,5,2)]),(54,[]),(55,[(2,0,4),(3,5,3)]),(46,[(0,3,4)]),(44,[(3,0,1),(1,5,3),(0,6,2)]),(44,[(0,0,2)]),(55,[(0,3,4),(3,5,0)]),(56,[]),(44,[(3,0,1),(1,5,3)]),(44,[(0,2,3),(2,0,3)]),(44,[]),(44,[(2,0,3),(0,0,3)]),(55,[(1,1,3),(2,5,4)]),(46,[(1,1,4),(0,5,3)]),(44,[(3,0,2)]),(44,[(3,0,1),(0,2,3)]),(46,[(2,0,3),(3,5,4)]),(46,[(0,0,4)]),(46,[(2,3,4)]),(57,[]),(55,[(2,0,3),(1,5,4)]),(46,[(3,3,4)]),(44,[(0,3,2),(3,0,1),(1,6,3)]),(55,[(2,0,4),(1,5,1)]),(46,[(1,1,4)]),(46,[(0,3,4),(1,5,0)]),(44,[(3,0,1)]),(46,[(1,3,4)]),(55,[(0,0,3),(1,5,4)]),(44,[(2,1,3)]),(46,[(3,1,3)]),(44,[(0,0,3),(3,5,2)]),(46,[(3,1,3),(3,5,4)]),(55,[(2,3,4),(1,5,1)]),(44,[(3,0,3)]),(55,[(2,0,3),(1,5,1)]),(55,[(2,0,4),(1,5,3)]),(55,[(1,0,3),(2,0,4)]),(46,[(1,1,3)]),(44,[(2,2,3),(3,5,0)]),(55,[(2,3,4)]),(55,[(1,1,4),(0,5,3)]),(46,[(2,0,3)]),(44,[(3,0,1),(2,2,3)]),(4,[(1,1,3)]),(46,[(1,1,3),(0,5,4)]),(55,[(2,0,4)]),(46,[(3,1,4)]),(55,[(0,3,4),(1,5,0)]),(46,[(2,0,4)]),(44,[(2,1,3),(2,2,3)]),(46,[(2,3,4),(1,5,2)]),(46,[(2,0,4),(1,5,1)]),(55,[(1,1,3),(0,5,4)]),(46,[(0,0,3)]),(46,[(2,0,1)]),(13,[(0,2,3)]),(55,[(2,0,4),(1,0,1)]),(55,[(2,0,1),(1,5,4)]),(46,[(0,0,3),(3,5,4)]),(55,[(1,1,3),(2,0,4)]),(55,[(0,4,3),(2,0,3),(1,6,5)]),(55,[(3,0,4)]),(55,[(3,4,0),(1,3,1),(3,5,6)]),(55,[(1,1,4),(2,5,3)]),(58,[(1,1,2)]),(55,[(1,0,4)]),(55,[(1,3,4)]),(55,[(1,0,4),(0,5,3)]),(55,[(1,3,1),(0,4,5),(2,0,6)]),(55,[(1,1,3),(0,3,4)]),(55,[(1,1,3),(0,0,4)]),(55,[(0,0,3),(2,5,4)]),(59,[]),(44,[(0,2,3),(1,5,0)]),(55,[(1,1,3),(1,5,4)]),(55,[(0,0,4),(3,5,3)]),(55,[(0,4,3),(3,5,0),(1,3,1)]),(46,[(1,4,1),(0,3,5),(3,6,0)]),(55,[(0,0,4)]),(44,[(2,1,3),(2,0,3)]),(55,[(3,1,3),(2,0,4)]),(55,[(2,4,3),(3,4,3),(1,5,6)]),(55,[(1,0,1),(0,3,4)]),(58,[(3,1,3),(1,5,2)]),(60,[]),(44,[(2,1,3),(0,2,3)]),(55,[(0,3,4),(1,3,4)]),(55,[(2,3,4),(3,5,0)]),(55,[(3,3,4)]),(55,[(0,0,4),(1,5,3)]),(44,[(3,0,2),(1,5,3)]),(55,[(1,0,4),(2,0,3)]),(55,[(0,0,3)]),(55,[(3,4,0),(1,5,3),(2,6,2)]),(55,[(3,1,4),(3,5,3)]),(55,[(2,0,3)]),(55,[(0,3,4)]),(55,[(2,0,1),(1,5,3)]),(55,[(1,0,3),(2,5,4)]),(55,[(3,1,4),(1,5,3)]),(55,[(1,4,0),(2,0,3),(1,6,1)]),(55,[(3,3,4),(2,3,4)]),(58,[(0,2,3),(1,5,1)]),(55,[(0,3,4),(0,0,3)]),(55,[(1,1,3)]),(55,[(2,3,4),(1,3,4)]),(55,[(3,0,4),(1,5,3)]),(55,[(3,1,4)]),(55,[(0,0,4),(1,5,1)]),(55,[(1,0,3),(0,3,4)]),(55,[(2,0,1)]),(55,[(2,0,1),(2,5,4)]),(55,[(0,3,4),(1,5,1)]),(55,[(3,4,0),(2,0,3),(1,6,1)]),(55,[(1,1,3),(0,5,0)]),(55,[(3,1,3),(0,0,4)]),(55,[(2,3,4),(1,0,1)]),(55,[(2,3,4),(1,1,3)]),(55,[(3,1,3),(0,3,4)]),(55,[(3,1,3)]),(55,[(0,3,4),(2,0,1)]),(55,[(3,0,3),(1,5,4)]),(55,[(1,0,4),(2,5,1)]),(61,[]),(44,[(2,2,3),(0,2,3)]),(55,[(3,0,3)]),(58,[(0,2,3),(3,1,3)]),(55,[(1,0,3)]),(55,[(1,1,4)]),(58,[(2,3,4),(3,2,3)]),(58,[(3,2,3)]),(55,[(3,3,4),(3,5,0)]),(55,[(2,0,1),(3,5,3)]),(55,[(0,4,0),(1,3,1),(3,5,6)]),(55,[(1,0,1)]),(55,[(3,0,4),(3,5,3)]),(55,[(0,4,3),(1,4,3),(3,5,6)]),(55,[(1,3,4),(0,5,0)]),(58,[(3,1,0),(1,5,2),(1,3,4),(0,6,7)]),(55,[(3,0,3),(0,3,4)]),(55,[(3,0,3),(2,3,4)]),(55,[(3,1,4),(3,5,0)]),(12,[(0,1,3)]),(55,[(1,0,1),(2,5,4)]),(55,[(2,0,3),(2,5,4)]),(55,[(3,3,4),(1,5,2)]),(55,[]),(58,[(1,3,4),(2,1,2)]),(44,[(3,0,1),(0,0,3)]),(55,[(0,4,3),(3,5,0),(1,6,1)]),(55,[(0,3,4),(2,0,3)]),(44,[(2,0,3),(1,5,2)]),(55,[(0,0,3),(3,1,4)]),(55,[(3,4,0),(2,5,1),(3,6,3)]),(58,[(3,1,3)]),(58,[(1,1,3)]),(58,[(1,1,4)]),(55,[(0,4,3),(1,0,1),(3,5,6)]),(55,[(2,4,1),(2,0,3),(1,5,6)]),(55,[(3,4,0),(3,5,3),(1,6,0)]),(55,[(3,1,4),(2,0,3)]),(58,[(2,3,4),(2,1,2)]),(58,[(2,0,2),(2,3,4)]),(58,[(1,2,4)]),(58,[(3,1,0),(1,5,2),(2,3,4)]),(55,[(0,4,3),(1,0,3),(2,6,2)]),(55,[(0,4,3),(2,0,3),(1,6,1)]),(55,[(0,4,3),(2,0,1),(1,6,3)]),(55,[(1,0,4),(2,5,3)]),(55,[(1,0,4),(2,5,2)]),(55,[(0,0,3),(1,5,1)]),(55,[(0,4,0),(1,5,1),(0,3,6)]),(44,[(3,0,1),(2,0,3)]),(55,[(2,3,4),(1,0,3)]),(55,[(3,4,3),(1,0,1),(3,5,6)]),(55,[(0,0,3),(1,0,3)]),(58,[(1,1,4),(0,2,3)]),(58,[(3,1,0),(1,5,2),(1,3,4)]),(49,[(0,1,2)]),(58,[(1,3,4)]),(55,[(0,4,3),(3,5,0),(1,0,1)]),(58,[(1,3,4),(0,1,2)]),(58,[(2,1,2),(3,5,3)]),(55,[(3,0,4),(1,5,1)]),(55,[(1,0,1),(3,4,5),(3,6,3)]),(44,[(1,0,3),(2,5,4)]),(58,[(1,1,2),(0,5,3)]),(55,[(0,4,3),(2,0,1),(3,6,3)]),(55,[(1,0,1),(0,5,3)]),(58,[(3,2,3),(1,5,4)]),(58,[(1,1,4),(3,2,3)]),(44,[(2,0,3),(2,2,3)]),(55,[(0,0,3),(1,0,3),(3,5,6)]),(44,[(0,0,2),(2,5,3)]),(58,[(2,0,1),(1,5,2)]),(58,[(2,0,1),(2,2,3)]),(58,[(3,2,3),(3,1,3)]),(58,[(1,2,4),(0,5,3)]),(58,[(1,2,3)]),(58,[(2,0,1),(2,3,4)]),(58,[(2,1,2)]),(58,[(0,1,3)]),(58,[(0,2,3),(0,1,3)]),(58,[(0,2,3),(2,1,4)]),(58,[(2,3,4),(0,1,2)]),(58,[(2,2,3)]),(58,[(3,1,2)]),(58,[(2,0,1),(0,2,3)]),(58,[(0,2,3),(1,1,4),(3,5,6)]),(58,[(3,2,1),(1,3,4),(3,5,6)]),(58,[(2,0,2),(3,1,3)]),(58,[(2,0,1),(3,1,3)]),(58,[(2,0,2),(1,5,1)]),(58,[(0,2,3)]),(58,[(2,3,4)]),(55,[(3,1,3),(2,3,4)]),(58,[(3,1,0),(1,5,2),(2,6,3)]),(55,[(3,0,3),(1,5,1)]),(44,[(1,0,3),(0,0,3)]),(55,[(1,1,4),(0,5,0)]),(55,[(3,4,0),(3,5,3),(3,6,0)]),(44,[(3,0,1),(1,5,3),(0,6,2),(3,7,0)]),(58,[(1,2,4),(3,1,0),(0,3,5)]),(58,[(3,1,3),(3,5,2)]),(46,[(0,3,4),(2,5,1)]),(58,[(0,2,1),(1,3,4),(3,5,6)]),(55,[(1,0,3),(2,5,2)]),(44,[(0,0,2),(0,5,3)]),(58,[(3,2,3),(1,1,4),(3,5,6)]),(58,[(3,1,0),(1,5,2),(0,6,3)]),(58,[(2,2,4),(0,1,3)]),(58,[(2,0,2),(1,3,4)]),(58,[(3,2,0),(1,2,4),(0,3,6)]),(58,[(3,2,1),(3,5,3),(3,2,0)]),(55,[(2,0,4),(0,3,4)]),(58,[(2,0,1),(1,3,4)]),(58,[(2,0,2),(1,1,4)]),(55,[(3,4,3),(1,0,3),(2,6,2)]),(55,[(0,4,3),(3,0,3),(1,6,4)]),(58,[(2,1,4),(3,5,3)]),(58,[(2,3,4),(0,2,3)]),(44,[(3,3,2),(3,0,1),(1,6,3)]),(55,[(3,3,4),(1,5,1)]),(55,[(3,4,0),(0,4,3),(1,0,3)]),(55,[(2,0,1),(1,0,4)]),(55,[(2,0,4),(2,3,4)]),(55,[(2,0,3),(3,0,3)]),(58,[(0,1,2),(3,5,3)]),(55,[(0,4,3),(3,5,0),(2,3,1)]),(58,[(1,1,3),(2,5,2)]),(55,[(3,4,0),(1,0,3),(3,5,6)]),(58,[(2,0,1),(1,1,4)]),(44,[(0,2,3),(3,0,2)]),(55,[(3,1,3),(2,5,4)]),(55,[(3,4,0),(1,5,1),(0,3,6)]),(58,[(2,1,2),(1,1,4)]),(46,[(0,3,4),(1,5,1)]),(55,[(3,4,0),(1,0,1),(3,3,6)]),(58,[(2,0,2),(2,1,2)]),(58,[(2,1,3)]),(58,[(2,2,4)]),(58,[(3,1,0),(1,5,2),(2,6,4)]),(58,[(0,2,3),(3,1,0),(1,6,2)]),(58,[(2,0,2),(3,2,3)]),(58,[(2,2,4),(3,5,3)]),(58,[(2,2,4),(3,5,3),(3,1,0)]),(58,[(0,1,2)]),(58,[(2,1,3),(1,5,2)]),(55,[(0,4,3),(1,0,1),(3,4,6)]),(58,[(2,0,2),(1,1,3)]),(58,[(2,1,4)]),(58,[(2,0,1),(3,2,3)]),(58,[]),(58,[(2,0,1),(1,2,4)]),(58,[(2,0,1)]),(58,[(2,0,1),(3,1,2)]),(58,[(2,0,1),(2,2,4)]),(58,[(2,0,2),(2,1,4)]),(58,[(2,0,2),(0,1,3)]),(55,[(3,4,0),(1,0,1),(3,5,6)]),(58,[(2,0,2),(2,1,3)]),(55,[(0,4,3),(3,5,0),(3,0,3)]),(58,[(2,0,2)]),(44,[(3,0,1),(1,5,3),(3,6,2)]),(58,[(3,1,3),(3,1,0),(1,6,2)]),(58,[(1,3,4),(2,5,1)]),(58,[(2,0,1),(1,1,3)]),(55,[(1,0,3),(2,5,1)]),(55,[(3,4,0),(1,0,1),(2,3,1)]),(55,[(1,0,3),(0,5,4)]),(55,[(1,3,4),(2,5,1)]),(58,[(2,3,4),(1,5,2)]),(58,[(2,0,2),(1,2,4)]),(55,[(3,4,0),(1,0,3),(2,6,1)]),(4,[(1,1,3),(2,4,0)]),(55,[(3,1,3),(1,5,4)]),(55,[(3,4,0),(0,5,3),(1,0,3),(3,6,7)]),(62,[]),(55,[(2,0,3),(3,5,1)]),(58,[(2,2,4),(2,1,3)]),(55,[(2,0,3),(2,0,4)]),(58,[(1,1,2),(1,1,4)]),(58,[(1,1,2),(3,5,0)]),(58,[(2,0,2),(1,1,2)]),(55,[(2,0,1),(2,0,4)]),(58,[(3,2,0),(2,1,4),(3,6,3)]),(44,[(0,3,2),(3,5,0),(3,0,1)]),(55,[(0,4,3),(3,5,0),(1,0,3)]),(58,[(2,0,1),(1,1,2)]),(58,[(2,2,3),(3,1,0),(1,5,6)]),(58,[(1,1,4),(3,2,5),(3,6,3)]),(58,[(1,3,4),(2,5,2)]),(55,[(1,0,1),(2,5,3)]),(55,[(3,4,0),(0,4,3),(1,0,1)]),(58,[(3,1,0),(1,5,2),(1,1,4)]),(44,[(3,0,2),(3,5,3)]),(63,[]),(55,[(2,3,4),(0,0,4)]),(49,[(0,1,2),(3,4,0)]),(55,[(1,0,3),(2,5,2),(0,6,4)]),(44,[(3,0,1),(1,5,3),(2,6,2)]),(64,[]),(44,[(2,0,3),(3,5,1)]),(58,[(2,2,3),(1,5,1)]),(58,[(0,2,3),(3,5,1)]),(58,[(3,1,2),(3,5,3)]),(58,[(2,0,2),(1,2,3)]),(58,[(2,2,3),(2,1,4)]),(55,[(2,0,1),(0,5,3)]),(58,[(2,0,1),(1,2,3)]),(58,[(2,1,4),(1,5,2)]),(58,[(1,1,3),(3,1,0),(1,6,2)]),(58,[(0,2,3),(1,5,1),(3,1,0),(1,7,2)]),(58,[(2,1,2),(1,1,3)]),(58,[(1,1,4),(2,5,2)]),(58,[(1,1,4),(0,5,3)]),(55,[(1,0,3),(2,5,2),(2,6,4)]),(58,[(0,1,3),(1,5,2)]),(55,[(3,4,0),(0,5,3),(1,0,3)]),(44,[(0,3,2),(3,0,1),(1,6,5)]),(55,[(3,4,0),(3,5,3),(2,0,3)]),(55,[(3,4,3),(3,5,0),(3,0,3)]),(44,[(3,0,3),(2,0,3)]),(44,[(2,1,3),(0,0,3)]),(44,[(0,2,3),(3,5,1)]),(44,[(0,3,2),(3,5,0),(3,3,1)]),(55,[(3,1,3),(1,1,3)]),(55,[(2,0,1),(2,5,3)]),(55,[(3,1,3),(3,5,0)]),(58,[(2,3,4),(1,5,1)]),(58,[(2,1,3),(1,1,2)]),(65,[]),(55,[(0,4,3),(3,5,0),(1,3,1),(3,6,7)]),(55,[(1,4,1),(0,3,5),(2,0,6)]),(17,[(2,1,3)]),(44,[(0,3,2),(3,5,0),(3,5,1)]),(55,[(3,4,0),(1,3,1),(3,5,6),(3,7,0)]),(66,[]),(55,[(3,4,3),(1,3,1),(3,5,6)]),(55,[(3,4,0),(1,5,1),(0,4,3)]),(58,[(3,2,1),(3,2,0),(1,1,4)]),(55,[(1,4,0),(2,0,3),(1,6,1),(2,5,2)]),(55,[(2,4,3),(1,5,2),(3,4,3)]),(58,[(2,1,4),(1,1,2)]),(55,[(1,4,0),(2,0,3),(2,5,2)]),(44,[(0,3,2),(3,5,0),(3,6,1)]),(58,[(3,2,0),(2,1,4),(1,6,5)]),(58,[(3,2,1),(3,2,0),(1,6,1)]),(58,[(3,2,3),(3,1,0),(1,6,2)]),(58,[(1,2,3),(2,5,1)]),(50,[(0,1,2)]),(58,[(1,2,4),(2,5,1)]),(58,[(3,2,0),(0,1,3),(1,5,6)]),(55,[(1,4,0),(2,0,1),(2,5,2)]),(58,[(3,2,0),(2,1,3),(1,6,5)]),(58,[(2,2,4),(3,1,0),(1,5,6)]),(55,[(3,1,3),(1,0,1)]),(58,[(0,2,3),(3,1,0),(1,6,5)]),(58,[(2,2,4),(1,5,1)]),(46,[(3,1,3),(0,3,4)]),(58,[(3,1,0),(1,5,2),(0,6,3),(1,7,1)]),(55,[(0,4,3),(3,5,0),(1,0,3),(2,7,2)]),(58,[(3,2,3),(1,5,1)]),(58,[(1,1,2),(3,5,3)]),(44,[(2,1,3),(1,5,0)]),(44,[(0,3,2),(3,5,0),(3,6,1),(1,3,7)]),(44,[(0,3,0),(1,3,0),(3,5,6)]),(12,[(0,0,1)]),(44,[(0,3,0),(3,0,1),(1,6,3)]),(49,[(2,1,2)]),(55,[(3,4,0),(2,0,1),(1,6,3)]),(55,[(2,0,3),(0,0,3)]),(67,[]),(55,[(3,4,0),(2,5,1),(1,6,3)]),(58,[(0,2,3),(3,1,0),(1,6,2),(2,7,4)]),(55,[(3,4,0),(3,4,3),(1,0,3)]),(55,[(3,4,0),(2,5,3),(1,6,1)]),(44,[(0,0,3),(3,5,1)]),(55,[(2,4,1),(3,5,3),(2,0,6)]),(55,[(1,0,3),(2,0,1),(2,5,2)]),(55,[(2,0,3),(1,0,1)]),(55,[(2,0,1),(1,0,3)]),(58,[(2,1,3),(1,5,4)]),(58,[(1,1,2),(1,1,3)]),(55,[(3,4,0),(0,4,3),(2,0,3),(1,7,1)]),(44,[(3,3,0),(3,5,2),(3,0,1)]),(55,[(3,4,0),(0,4,3),(2,0,3),(1,7,6)]),(44,[(3,3,0),(3,3,1),(1,6,0)]),(55,[(3,4,0),(0,4,3),(2,0,3)]),(55,[(3,4,0),(0,4,3),(2,0,1)]),(44,[(3,3,0),(3,5,2),(3,3,1)]),(58,[(1,1,2),(1,5,0)]),(44,[(3,3,0),(3,5,2),(3,5,1)]),(55,[(3,4,0),(3,4,3),(1,0,1)]),(58,[(1,2,1),(2,1,3),(1,6,4)]),(55,[(0,4,3),(1,0,3),(3,4,6)]),(58,[(3,1,0),(1,5,2),(1,3,4),(0,6,7),(3,8,1)]),(44,[(3,3,0),(0,3,2),(3,5,2)]),(58,[(1,1,3),(0,3,4)]),(44,[(3,0,1),(1,5,3),(0,6,2),(1,7,0)]),(55,[(2,0,3),(1,5,4),(1,0,1)]),(55,[(3,4,0),(0,4,3),(2,0,1),(1,7,3)]),(17,[(2,0,1)]),(55,[(1,4,1),(0,3,5),(1,0,6)]),(68,[]),(44,[(3,0,1),(1,5,3),(0,6,2),(0,6,0)]),(44,[(3,3,0),(3,5,2),(3,6,0)]),(55,[(3,4,0),(3,5,3),(0,4,6)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[3,5,7,11,12,13,15,17,19,22,24,25,27,28,30,34,35,38,42,43,44,46,49,50,51,54,56,57,58,59,60,62],[0,1,2,4,6,8,9,10,14,16,18,20,21,23,26,29,31,32,33,36,37,39,40,41,45,47,48,52,53,55,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[8,32,0x80,0x800,0x1000,0x2000,0x8000,0x20000,0x80000,0x400000,0x1000000,0x2000000,0x8000000,0x10000000,0x40000000,0x400000000,0x800000000,0x4000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x4000,0x10000,0x40000,0x100000,0x200000,0x800000,0x4000000,0x20000000,0x80000000,0x100000000,0x200000000,0x1000000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x200000000000,0x800000000000,0x1000000000000,0x10000000000000,0x20000000000000,0x80000000000000,0x2000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 498 498 0xffffffff 32 32 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (102,12) else (81,12)) else (143,11)) else (bif bt v 10 then (113,11) else (109,11))) else (bif bt v 9 then (bif bt v 10 then (106,11) else (103,11)) else (bif bt v 10 then (100,11) else (98,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (97,11) else (95,11)) else (bif bt v 10 then (93,11) else (90,11))) else (bif bt v 9 then (bif bt v 10 then (87,11) else (84,11)) else (bif bt v 10 then (83,11) else (82,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (76,11) else (75,11)) else (bif bt v 10 then (74,11) else (67,11))) else (bif bt v 9 then (bif bt v 10 then (62,11) else (45,11)) else (91,10))) else (bif bt v 8 then (bif bt v 9 then (80,10) else (79,10)) else (bif bt v 9 then (78,10) else (77,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (73,10) else (72,10)) else (bif bt v 9 then (71,10) else (70,10))) else (bif bt v 8 then (bif bt v 9 then (69,10) else (68,10)) else (bif bt v 9 then (66,10) else (64,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (63,10) else (58,10)) else (bif bt v 9 then (57,10) else (56,10))) else (bif bt v 8 then (bif bt v 9 then (54,10) else (53,10)) else (bif bt v 9 then (52,10) else (51,10)))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (50,10) else (39,10)) else (65,9)) else (bif bt v 8 then (60,9) else (59,9))) else (bif bt v 7 then (bif bt v 8 then (55,9) else (49,9)) else (bif bt v 8 then (48,9) else (47,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (46,9) else (44,9)) else (bif bt v 8 then (43,9) else (38,9))) else (bif bt v 7 then (bif bt v 8 then (36,9) else (35,9)) else (bif bt v 8 then (34,9) else (33,9)))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (32,9) else (30,9)) else (bif bt v 8 then (28,9) else (27,9))) else (bif bt v 7 then (bif bt v 8 then (21,9) else (20,9)) else (65544,8))) else (bif bt v 6 then (bif bt v 7 then (42,8) else (41,8)) else (bif bt v 7 then (40,8) else (37,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (29,8) else (25,8)) else (bif bt v 7 then (24,8) else (23,8))) else (bif bt v 6 then (bif bt v 7 then (18,8) else (16,8)) else (bif bt v 7 then (15,8) else (8,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65541,7) else (31,7)) else (bif bt v 6 then (26,7) else (22,7))) else (bif bt v 5 then (bif bt v 6 then (19,7) else (14,7)) else (bif bt v 6 then (13,7) else (12,7)))) else (bif bt v 4 then (bif bt v 5 then (65542,6) else (65537,6)) else (bif bt v 5 then (17,6) else (11,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (10,6) else (9,6)) else (bif bt v 5 then (5,6) else (2,6))) else (bif bt v 4 then (65543,5) else (65536,5))) else (bif bt v 3 then (bif bt v 4 then (7,5) else (6,5)) else (bif bt v 4 then (4,5) else (0,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65540,4) else (65539,4)) else (bif bt v 3 then (3,4) else (1,4))) else (65538,2)))
def stops:=Packed.states g_in6 g_bank 10
def stoph:=Packed.hints stop_code
def stop_d_5:=stops 9 [0x180168c8a3463a10f4,0xfd2c7a1190c00b228,0x61a70dd4c049962d43,0x1ca52c34e1897d5029,0x3435390f412790e]
set_option maxHeartbeats 0 in
theorem stop_l_5:LevelN true stop_T 5 stop_d_5:=levelStep_fast (nl:=0) (nx:=[]) (stoph 4 498 [0x1349a]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide+kernel)
def stop_x_5:=toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:9=stop_d_5.length:=rfl
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 498 498 9 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=9) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x6cb7f95ccbd2da18b7,0x860100d6126c8b70c4,0x806b575804bb1f804b,0x404036ebbc027cf680,0x950d38f2a03831c8c8,0x45a897f85efc1d24e8,0x843d440841d26ab231,0xe10f53de10e1ea40f7,0xac87a89764a5b88112,0xbd792dca68972d44b8,0x9ad021e8535a043d44,0xb14fe46aae0c58f42,0x91ac227912eb830c3d,0xe46aae1127c4f50c03,0xd344c2b83004d17089,0x75c180724517060037,0x44f9ed01c8d664fc89,0x72355732b4c66eb29e,0xc9d7]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 139 498 [0xdf888ec465a94f5069,0xc784ce869085890b78,0x926cdf1a205884a702,0x6722d8d46a821e36a,0x9f829f5aeea8aa8ba8,0x76b58da40d3022459d,0x42da40d60b4be8508f,0x72d762c1a2793d4b4d,0x996f3bbc1a97c201bf,0xb049e4f82d0024fa27,0x1eaa3d537548f551ea,0x196cacd]) (by decide+kernel)
def stopd6_1:=stops 40 [0x994f2374f6ae01c914,0x60059345c18989e8b,0x10c00f60058446454a,0x5a322a603002c9a0e,0x31aa3843002c9a0d10,0x4ca7a5e2c20f41165a,0x7d340c00b0d34d0316,0xf520180164d03002c3,0x3d468de2c7a0fd2c20,0x535622cb1ea3447e96,0xc3d48062c7a8a2d18d,0xc00f635628b1ea18b1,0xc4c85286187b09b0,0xe930a51127c4e72018,0xf1361af16c2943001b,0xcbcf365b7841e75ee,0x44808c6b889bc5b5e1,0x1ec1804635c44c625c,0x7b060118d60ccc40,0x30dd2d830dd]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 116 499 [0x28dd57dd824f093fad,0xd4d8d4b5106b05a5f1,0x7743dd1b4927521ee8,0x546a656daa07a245cf,0xdf6a0f66fd4be9d042,0xc218d12651e36341ec,0x136b8d709daa0e95d5,0xf6c51a6d5086d1b55d,0x28c212a312aa34d3]) (by decide+kernel)
def stopd6_2:=stops 40 [0xdc3004ce7b500c00e6,0x35c448fd2dc448eb2,0x4c016e187596e46430,0x6009a4f6afa1801ac2,0x583004d673064d25b0,0x326661801ec4643003,0x49b43003c8806004c5,0x3003837d260c01379e,0xc7cc01ec1800eb3d8,0x85f8600790a30c00f2,0x1ec187e96c1800fd3d,0x9c6bec0c30d60c24c0,0x3231adb030df35f606,0x1ad0c30f612630b70c,0x201a70c4ca70c1a679,0x1a70c4c8a5869c3130,0x91a6791190c30d635a,0xd262321860d3448326,0xec19388c3d830c3837,0xc24c61]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 149 502 [0x6d5189a6814493084a,0x245a4f27894fb37d9a,0x621288090425115546,0xb37d9bb548e8e5ec4a,0x941860133b2febd6f,0x2098201354bfd44109,0xcd7e7d4a5aae3eea83,0x47aa47476a00d7d9af,0x3d7ae8d368036ffdff,0x1b549804fb326a60e8,0x1f23b5006c0ce0669b,0xa0e991e91ebb5b1506,0xa22e]) (by decide+kernel)
def stopd6_3:=stops 40 [0x48c86246bd7f1518d5,0xf3d830d52d4b78d52d,0x99cb70d3a31ae1a70e,0x161a67a9190d38d79c,0xd3877a681a725f35e7,0xa2a52c34eb029a14b0,0x4d6862c7a94b0d392f,0xf50d39a1ec18b2733d,0x6a3bce66a5bd830d38,0x8b70d61cb70d614b76,0x10a7990d0d38f33e73,0x430df35ec48625c34e,0x264c4b70cd0989ec46,0xb863e670e70d62cb71,0x663d8806c87a86b1a5,0xcd32268d0b896e19a,0x849e62dc3342e27b10,0xce24cb896e1849e63d,0xc24ce1]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 97 504 [0xd55ffbffd2fa95af8d,0x36a988da47aa623526,0x9a9d51174be4d2f9a9,0xdff0dab9cd5a9ab528,0xe2528aba5f22697eff,0xa67da4a8aa8d5a9ab5,0x511ab52890152fc141,0x145544a51513515]) (by decide+kernel)
def stopd6_4:=stops 19 [0x3093c87ab370c24cf5,0x6e24ce14e4049e43d4,0x216ecdc4996a24d9c9,0xb63c312e24f216a24f,0xa94d6990f535ed321e,0xa25ce4e43d5a591c87,0xb9b16990f4b26d321e,0x3525b343525bb463a5,0x3253525bb4]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 76 505 [0x4cd5a92cb5596a92aa,0x6af51ad5aa0f7ceb6b,0xaa6b54880a401c4b4d,0x88127993ccd6a87b35,0x1aa2aa4cba8aab95fa,0x551ec9a821ea0f64d5,0x1355b6f043d8945]) (by decide+kernel)
def stop_d_6:=((stopd6_0 ++ stopd6_1) ++ (stopd6_2 ++ (stopd6_3 ++ stopd6_4)))
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append (LevelN_append stopl6_0 stopl6_1) (LevelN_append stopl6_2 (LevelN_append stopl6_3 stopl6_4)))
def stop_x_6:=toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6:179=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 498 498 179 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=179) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0xcbb21e18b721e5b4bb,0x76547f163189f162ce,0x5a9762c6013e2c6b17,0x2c442976185896e2c4,0x6e46ca896e5b4a896e,0xb4416e3c4316e5b451,0xbd1c1991e9f0416a5,0xdf83ccb5f958bd12bf,0x8cf4bdf9009df832cb,0xcbdb33f0b5f965cbdf,0xb5f870bd21f0bdf966,0x3628b7f8cf4be1c7bc,0xdc332387b900cc8f72,0x9c2bc5591b2dc8d882,0xada323d88dd9d2dc8d,0xfa013efab1762]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 356 498 [0x2022440444a429c0d7,0x2dccc7816fa1fdafc,0x80d795d6c80b13ee5a,0x5f0b83e1ac4a63e834,0x1bceebbcf2101402c7,0xa80b7331e05b209a28,0x224d5102e3df207900,0xae3dee044c79977b02,0x9d753753e7de146223,0x4f3c271efc021ecc36,0x3c267589a8c2325f07,0xe86b55bb601188fc1b,0x160e8375c4b4056c1,0x311f82a79e13aec068,0xe786f0707ba52404c2,0x80680ad89037a8c0f9,0x168016250d6d762667,0x98afb9cc3783879e11,0xaa930d714bcbc0f764,0x8a5cc27039e1d538ac,0xd1e78422b0b00e403c,0x111690120d128c47e0,0xaa2aa32ef204ca1020,0x42eb05dd641a61c693,0x604cb7808fb4776250,0x33c86e2a00485bc00f,0xda8076051977e02053,0x60906b3b38816b666d,0x5026ac0d103cec447,14]) (by decide+kernel)
def stopd7_1:=stops 40 [0x3ccb72d009d2c32cbd,0xb3e474b723b009f23a,0xf0bd30474bd23a20b7,0x501c00ed1c374bd23a,0x97a0044035c706007b,0xc7cb71463801f23875,0x9fb423f801e700d71c,0x866fb410100d700cfc,0x28e2a65eda317c0406,0x452fc41c027e80e147,0xa3ed4804fb451fc41b,0x7a508047d01c20e5b4,0x99cb40738e39470654,0xb4e5ad01d00cda0387,0x65b86ac5b8950c5b8e,0x7069c7b06804b8619]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 429 502 [0xe786f0707bc62404c2,0x88ec05428f1344c0f9,0x1102206405ca90de0a,0xfde4782d161ee853c9,0x2b8c40a76ae0906a14,0x82663c5e2f6080ec32,0xada01eaebbf5016d8b,0x8a309cc34809068be9,0xd89f005c3782c1c589,0x4c507b00360da4d1d1,0xfd442b8c40970c8080,0x2158be9addb6901116,0x7c01a23c4f3080a60d,0x9e023b4cce93474762,0x19010090a1f61861ec,0x4a054358b543680984,0xb06c0530c9e2141680,0x54eab49d0b75317c49,0xb79cee7734de7fba75,0xf0adb5c0984e781d3c,0x87c8e63ac786b8173c,0x7101dd7542636fe1a1,0x49f178113cf0b07505,0x74dce4f3c35c0d1e78,0xcf0267841ec00b0585,0x3cf083db178123cf08,0xb0ae9b999e786b813,0xa0c302a344138163cf,0xe05920155306f0583e,0x18c6b8368d001ba05a,0x180ae006eba61216b0,0x1e1b5481304c360086,0x8c3ec4457058f09bdd,0xc126ae2a511f824071,0x11c80a7]) (by decide+kernel)
def stopd7_2:=stops 40 [0x25a8950c5b0e0cf0f4,0xfb562f8952de5b8eb5,0xb0097b5f008fb5b009,0xbd31e18b6643009f3d,0xdfdf0b57df0bd18ff0,0x387e90f810fd14ff0b,0x1111fa1110e9377e04,0xf568e3f869c88f612e,0xc3a49f6463e941447c,0x9f18e644bbfc3a4977,0x87a80083a4df14e3a4,0x9ba2820e935c638810,0x3a497143a497301074,0xbfe7c00f769228a710,0x597653f3e3d7f3e247,0x17c10f55cf821faf9a,0x51f0a089a88]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 431 509 [0xc0a88150780fde0582,0x3c213cf02949969814,0x125281a26ba04e058f,0x60c7eb816b816360,0xbbcec78691e040f3ee,0x793c3b89e5b61acaee,0xed60c00a9e127b53c4,0x5ec31618b12d00207d,0x3cf082102d6f0ef6da,0x4b002023b07420f813,0xf67f10bc5fc549db6b,0x52e5ab56d2c057406c,0x47115d8464be0c9e78,0x2e10d21d527541869c,0x1e3ee5b5a13b9dfb1f,0x212921bb761ec44730,0x2c445bc10c3128ba84,0x201196901211e4ab58,0xd30bed806a76c8d740,0x489602b0f6c4954467,0x5984956c57fd4fc495,0x1f60409600691e8b7a,0x570f9e055daabb56f2,0xcf1e27dc21e67229c0,0xd34216a960781f39f9,0x8ec1b0d08599e41504,0x7aa42de93b6d647002,0xd0f6c6981627c0ae5,0x206ddb0d00cea5bc11,0x7e9e055eaabd56f21e,0xb63cf0b8f02af55bc8,0xf8252fd310428e8ee6,0x472a94eb6767570851,0xb440f2b65bb05c3421,0xa22aae0d11575a02b6,0xc427f9dd779e42a62e,0x71533d1d1d5d5]) (by decide+kernel)
def stopd7_3:=stops 40 [0x4fbe08214f9b6210bd,0x8817c5bbe68e5dec7c,0x1eaf85163d4a3e147a,0x72f8bb7c2d4bb7c295,0x7ca3e107abe1048f71,0xf0852ed3a962f5f462,0x6a647f16e29ff003dd,0xe63f00089a94fc0022,0x125fc106c9ebf88e96,0x16ff820853d4c7e087,0x210f5fcd021ec25ff,0xa727c5380107b8a71,0x2ccc8882dcc88a2df6,0xd98a2dcd99a2eda68a,0xe085f5b31fcd98a2cc,0x1231be50004109ad,0x500010ed1ba10bd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 382 512 [0xda80762fa8ac017c4a,0x8fb81ae450be02b76e,0x8ecac8375d82a5a604,0xb04e33fa9c30f9d88,0xbb078906793ec172de,0x56c4f80aec26d7626b,0xe020029ebb113e4fab,0x881815881e76023b53,0xdd79d9d9d5f1026feb,0x5801a36cb582612948,0xec9df4722b31dd8102,0x881e56633c5dd3b764,0x9c2147b6d205fe56d6,0xfe6dc8570e9e60059d,0x8be6cda68c7a9126b6,0x667e0b06a14fe4481a,0xfbb01256acece94901,0x62cec0093556767ea6,0x973576ed29609170,0x108efa980af955badc,0xa7ea676700242dc809,0x15c21e2229d92013c4,0x11d95dd755dd5790d1,0xf102cecfcf4f30cdf1,0x8f7b81e748fbe8143e,0x6b63cf09c7bdc0f2bb,0xfdfee413b06a1ad2ee,0xc2b1ef63c20c867b23,0x94a1a407c35c7bd8f3,0x937d408869016a51d8,0x946cd3421aa2a31ea,0xa401ec933eb6014601,0xada04ec4c6f896c880,0x34bb26cf]) (by decide+kernel)
def stopd7_4:=stops 40 [0xf475842f4c00082135,0x17e28c0043e4fa842,0xd86021bad3c217a25c,0x10b512e30bf2a610bd,0x84387a9010210f53de,0x106c9ea5cc5043d440,0x680a0872d01410f514,0x981410e24a7dc5043d,0xe28c5043d450410a7a,0xf912e28b712e2821e,0x3087eb51085e941061,0x2081b27adb51fda988,0xa5cc7f97a5cc246374,0x125b6e10bd1de1231b,0x16e1040853d4c04107,0x870ed681041ec25c4,0xf897685fb43f25f9f7,0xab12e5b897cc5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 389 514 [0x17faa9e9ea882aa4df,0xe7915985dce2fa8ac0,0xcb66c6a0ac880a6976,0x59d076ed869dd5116c,0x7dd856033b528acc23,0xc3b76c0a17c856e13,0xaa311d5cdd5ccf3c2a,0x25a604ce7a7541d0fb,0x5d1f6403b0cf0dd086,0x19e19797619e010017,0xc265610f1dc99af5b0,0xf015a9e784c4fa0103,0xf27c407a0bb5402209,0xe0f6a27aa4e4e46049,0xb22e080bb555f06a81,0xf08202b4a55f04bdad,0x289821ee2d4c054427,0x16e40589350314c211,0xce904ebac4b75b8012,0xf405420f61cc407b85,0xdd59c40baeb73f5188,0x9cdb265cb52d60f3a4,0x7b1b4a16b2be4a8efa,0xd889119c4a607b2500,0x567a6fba816767329c,0x2e0c59da52253b5141,0x5b6d029fa8bfabbaa2,0x244edda9517645305,0x29ea888b3b380122d2,0xed4cece003c0a712d1,0x8337cdf085ab81ecec,0x2e755ceac1b99dccea,0x40bc0089444d417625,0xece60536a501c860aa,12]) (by decide+kernel)
def stopd7_5:=stops 40 [0xe4b712f90bd12e70af,0xb4087bb4cc10fe12f6,0x53421ea2ada043d855,0xf5006d4b6b7610bd20,0x63f570d12c7aae2c20,0x58bd5c58a79ea38571,0xae2dc8dd2c7ecbd4ee,0xc107aae1665e96e44e,0x37572792f467227d70,0xb801dab86e97ab8046,0xbae0c00f65c224b7a0,0x3d170892d4008e46,0x1d65eae0023922ab83,0x8d7003e570013a7e2e,0x700d549f0053f91ae2,0xd40724c66fb5701c8d,0x8bc5c3391bab8614f3,0x5d7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 623 518 [0x657994e83be0bae901,0x33817332201da76f3a,0xd50810820acecfd4e6,0x485b9012231da610,0xd50669b54177d4cece,0xeea82092869d874410,0x841450034ed0dbb500,0x761bb774eea99d9cc0,0x1051682092b3b387be,0x6360244677021d0754,0xf2d035b470a52222b,0x50d30364420b291345,0xa11afbdb6b1a80631,0xa8054898410594434c,0xd82410bb2feeb75bb1,0xd1fbcba6fbe5c5f237,0x8f740241011082ca44,0xa0830b6dac4f40318a,0x6797ccf004cfbc067e,0x22115b33c62ccf5f76,0x9588ce613904318801,0x16404ca6bf9896902f,0xb546fcdf914c2ea80,0xc0e86ffbcf3efc1083,0xd2884d4c1a4054a008,0x5a05106b0595f92820,0x5ffae37ec6f04437f2,0x32d8d80b9776022466,0xae26eaa0593d6e5d5b,0x5004d6d4b480a94c5b,0xe454340a00305dc80f,0x838b6dac680132d303,0x27f078820b2d1116a0,0x6d62780132d3028440,0x5041c527a96d041e5b,0x7eff727b14107949e0,0x8b531101a9a9a404d3,0x1a10814d09acd4d74,0x8c278010844bc4f302,0xd10834b18841658c5a,0x7eaa5f68a04fe768ba,0x3c4f0842650848a19,0x4b4c278010850bc4f3,0xf0850a4f028211293d,0xde4513cc093fef481b,0xbb6d50202b209e80f7,0x3f135b32d203d5c402,0x20e293c8b5ae67d4e1,0x830b44f62820f293e8,0xfde5d8b49e405eef70,0x45b54d2ea0593d4ffb,0x2152849ecf7fbfdc9f,0x8be0842c5093c9ec04,0xb7abf9d32675742172,0xdceeb6d56daf3fdd6e,0xc1657e4a0834a21739,0xf3e0886fe4b40a21ee,0x53cf2db03d5c2efe77]) (by decide+kernel)
def stopd7_6:=stops 40 [0x8035537570029fc915,0xae01c9155dc9959bab,0x3f4bd5c039263475ab,0x8b5a0b8ad5c304bd5c,0xaee4d64dd5c18b45c1,0x1be50016109aaecc5e,0xc7b0e11a200f7005a3,0x935283440164d43002,0x1c200b084d4c0d1005,0x4a08b2c7a8e10020f7,0xd14a5841ea6045963d,0x2c2134bc58be2cd6cb,0x374b17a00b46375400,0xc002c2135a000b1da,0xe100058426a180163d,0x63e4fa962f4009d2c7,0xf4b17e6ac017e28c01,0xd10059350058629fa3,0x29468963d4708]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 569 529 [0x850a4fa4c9e45ad973,0x5a4f3024f5f7441bf0,0x34ba8164f53fef52e6,0xceebbcecb742d405d5,0x62d637e10c140b4017,0x4325093c2127fdc24f,0x17c10868a12793d808,0xd39d27b54f6ae84365,0xb9df9fee10c156eb7a,0x14e5a65dccc7d81e73,0x85101465a407a9c5b9,0xa7b26a68b09a3cf36e,0x675012813f9f9d9d68,0x7f0644806baef39553,0xbce10e16a9b3af24c2,0x67fcf83227bfe7ceeb,0x1646dd0b585db68b16,0xae407902cb7070752d,0x2b1a90874b46f99688,0x14a5a85aa5ebea821e,0x3e5002cece109be10f,0xf294bf540101441084,0xd16f75122009fac821,0x904405297c821d2884,0xa6843a56237eb8d959,0x2028be10c68dfa0884,0xecee84445237e9e9c2,0x1f291bed4ecece2f8b,0x321346611016767742,0x2232ddeeec4f8018d8,0x4fa14f509b5f8042c,0xf891119cdf6767ae88,0xe4339335266acececa,0xd9f81e433981301ed2,0xeea803480b518efa99,0x161605384485aa6890,0x75dea82242d32bfd5d,0xb4ecc4b611094a5ab5,0xf1280f088ca52d4a5a,0x1ec4d172d985191091,0xf896d8ba81e0f00d00,0x10168df215a04ec4c6,0xd5b3ab7b8b53d54521,0x4445297c821d2804d9,0x645882252884f95990,0x227294acc82262943e,0x3e5672f8450597c034,0xa4b46904505a5fea61,0xb8244853d89a95f08,0x6a015a04ec481a62b3,0xe754e13b131be25b62,0x814ab3a0eddb0ebcf5,0x74114979fcf22aa2d7,0x37c29730d544addba7,0x11145f676717c5f672,0x7672322233c634f4e1,0xef677b36767657cdf6,0x219]) (by decide+kernel)
def stopd7_7:=stops 40 [0x440164d540d1005934,0x12c768e111658f5203,0x45963d44d962f4528e,0xd35600b1fb78b17840,0x707a941458f51fa58b,0xa5a313a605163d4516,0x5841ea18b16a404b17,0x4c163876961070f520,0x1ea4068963d4b0c52f,0x8768e11458f51a258e,0x8e1ea405163d470963,0x9b0020f735658bd145,0xc0064636c528c107b8,0xec8001821330c0061e,0x8b60c0061e40060c53,0x1165b8011718d71177,0x588b2de800116738dd,0x459e6004589d3d87,0x146]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 481 554 [0x4e998ad70532015fea,0xd82e29ea412be691fb,0xe456433b7de013e853,0xf50d10848ec2e676a7,0x439e56db9e9dbb655c,0x79debebb0bc0bba14f,0xf2b019e40b029cbdf4,0xf64356ab85991a15f,0x6c7df3e985f033895b,0xe412977109c8e79121,0xbbb13e0049f60c84da,0x9fe0b0cfb76c5a777,0x9f415a84dafc02ea0,0x3c3df6acc0b7c79f70,0x33c782410c8acc7762,0xa9ba1552f0ba287846,0xf51350fbe7f3cc350c,0x119cc0955459d9be6f,0xa455799c009100cfc1,0xa9bee6044a7087b22a,0x51108ec89ad88ad99d,0x9dd500b7a129d0678b,0xdfe093b2276ee343ef,0xce1019d009130ce604,0x50802aea410010f6ce,0xb7dc8a7814e013e82b,0xdbb655cf115f33cbcb,0x2ee82b439e56db9e9,0xb859ec4e82b0032e12,0x22ab4c2f329c05610c,0x398ce011552201d87b,0xcecee9b49866b3b3f5,0x14181add4d5f57c0d6,0x4fd618fb408d20c6a9,0xc43dc7892e7518d500,0x1ef91d5e5f4d5dc375,0x380710c34c43b74686,0x99e78b7b03e1b6458a,0xe4330db403ca454087,0xc007b91a04a3635501,0x14f609c0240201a043,0x9d008845540091f78,0x69393814fe0995cb73,0x309c02103c]) (by decide+kernel)
def stopd7_8:=stops 40 [0xf614a224b71fa22cb7,0x7a3b8a50c5b8a50c00,0xc20b7bce0bbbc28b6b,0x5ddbfbc5da80c00f6b,0xe65e5db2dbc5ddeb82,0xe107b18bc5dde1059d,0xdae2de2faf5c32f805,0xa31aea044803daf082,0x500028e71ba28b7002,0x3d8758a2dc4f80147b,0x8f31460051e6004e8a,0xd52ee506007b0bf002,0x822401ee803003d800,0x7b140c00f728224b72,0x41ee0044635ca0600,0xba20b71bb71cb71ba0,0x500020e71]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 518 564 [0xab91521f8040e789af,0xfd151be6fb1dd54c9a,0xeb209e4dd49ba874ca,0xa7c5fb44bdc62cec75,0x1d34bf4545af597e5f,0xb44fdc79d209e5f97e,0x7acbf2fdd2fc00805f,0xbd5d5cbf2fdd2ff9dd,0xbf1e05c7becf3c34c7,0x26406c1aa060d743c5,0xc30c0a40ded6606de5,0xa8b1095d0fed665bda,0xa96c8b91ccd72107b,0xb601a9dac048d7eb5c,0x10dbb649f3dc56415b,0x455446b884e073c3b6,0xd4f09367f2b209f99e,0x2e2b43c37587b1f7a,0x516a12265271ea12d9,0x4a6d7e87b6b657cb67,0x6a41d816c07645a405,0xf1290f2d73c0896901,0x4ca021f5421a1eeb95,0xc0425280fdf61b600,0x1001428087800f1084,0x80ac8080cf015b04e0,0x109ba80123ef08445b,0x568040fbf96e613a01,0x1e613f135b4291d1c0,0x3af5801009c4269743,0x7d061cbea176b62676,0x54a1a4048344a30842,0xba84264cbf2ff534bf,0x533698daa0a1680110,0x3e1ec681ae1e607bc3,0x8f5512240eb444d49c,0x4aa09500906625268e,0x35c3d80b20b54c890,0xda7b121f49b43c9e4f,0xb968736283d97b028f,0x4ba91d3a34d2359a6c,0x3c42636a5bea626a8c,0x84a708835322021e00,0x6293008034487f6b10,0x6bd65461bdac02]) (by decide+kernel)
def stopd7_9:=stops 40 [0xdc4f80107b0600a8f6,0x1c1ec180383dc44b82,0x9007b889007c4f70c0,0x4f896e4044803dcc08,0x6e404496e604496e22,0x7cf70c00699ee224e1,0x3003dcc06007b86003,0x600994f60c00e1ee40,0xd93d86007b004ca5b0,0xf60c00989ec1800d33,0x3d83001be7b2610c00,0xc00f60c01e1ec60300,0x75883dc300387b100,0x30027441ec3ac416e0,0xdc5f8010798a30020f,0xe15e007e883dcd7802,0x4600f3302fc01d63ac,0xc92ec578bf00798af1,0x41d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 595 576 [0x52d2fdb5a7dac8237a,0x690afa94afabedad42,0x861d715a2064350098,0x4c30e889a5f6a62aa8,0xed6d102c4d2fa16a01,0xdf679bb12feb1362c8,0xaa26fd523b52aabfec,0x361fa4db2ad51b1a4e,0xf1bec60d4b5ebe355f,0xc1ac6feb70d57d91fa,0xf9b3a87551aa12d603,0x92a7254dfaaf7fdf87,0x37d5f8861c4487b813,0x8816aead5d61e804df,0x115523a618749102af,0xad885aebd65f97e1d5,0x312aa0c35757749dd7,0x39d5075512322b49a5,0x8bf0d30eaa2533a573,0xf5ba67360861c55d5d,0x516a109e9c3e40cbfa,0x743fb5b96f6b60d267,0xa43cb40d6d1e2808d5,0xe26b309a9893a4d884,0x197e5f60c0474db597,0x1a7cc4a27b43d387b8,0xf2f8040543c4087d4c,0xcb3a97dab91f5869cb,0x75ee7af5cbe9915104,0x61cbe6117e5fb6b626,0x7e5f808e5fa61d061a,0x591e5faa97caa8bb59,0x1aacd9d7d9ebd6c40d,0x2fcbf0c32fcbf39986,0xcb312882a90554cbf2,0xb54cd4a9a954eaa244,0x4d122084884b640b1a,0xa1081635ad4d829d10,0xba4e93a479aecc4ad6,0xf5890f2fcc087549cf,0x5a3a010c3025f121fa,0xfdeb97f5812f90197f,0xfd13537ba2b9cbe805,0xa94e21c35228967d42,0xaeb1314c6db6814fd6,0x8b9ef008ca4f7c4c6b,0x8b9ef208c09fbe2637,0xc37b5806f571a45704,0xaa0e8bdd14ccda6368,0x42b029fa5c80abec33,0xea115904fc6812e05a,0x434097aa609cc34097,0x2762235fb8402b109d,14]) (by decide+kernel)
def stopd7_10:=stops 40 [0x45997b72c770c4e4b7,0xeed74412e5e4316e39,0xb060835f61b525ee68,0x897d827c9fd92841af,0x5e1430f6d82749fd81,0xe2f84dde2ec30c347b,0x30da96d786083d859d,0xe863437cf70d38d1ee,0x14e0f5166d7cbdb9e3,0xb318a5e8e31665e8b3,0xdee88c27c4d86187b0,0x50c8c6bdd31dc4d862,0x23d861fd27ca98a2dc,0x1118d7281861ec1861,0x186383d8648c107b0c,0x7b061870f7201861ee,0x34e18]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 418 602 [0x155185af598689adc2,0x354e03fb5dcd7279e,0x67bec0baeeb7759112,0xe4f3c350f2d03c0a11,0x621a879691e05c8b9a,0xa1edad8d12d035b06a,0xc024500cec0599d037,0xc910f6245aa316a32d,0x8088e155347d68f549,0xa0285ba04c27f6beb4,0x9ac82a4d987501a42b,0x21496f89a9034bda38,0xc9465a4054a22da88f,0x879681ae8f0d6d6caf,0xff7fc36a471f61b43e,0x6f749ba97e5fbb6fab,0x9dc47323ef3c2470f7,0xb9996bb3b3900f7299,0x299df5380fed74a4c2,0xa15d5e60133b3900f3,0x906888ecaf1a697c02,0x5e7c402dea98deb500,0x96aeaba84dac42615d,0x79e1a62397e5fa4b54,0x15206880f916ee3df2,0x5710dfb96a0b7401fa,0xacaf551e2ed75c6fc8,0xce8a89221061b17e81,0x3e9387c3d8d502c11b,0x1b4c681ad8343d9a84,0x2d40201357172be653,0xc3aa8aaccbf02ba5f4,0x8712fcbf49ea93d434,0xec1b43e0072feb7621,0x5236b2f914bf2fb143,0x74623eb97d3d62111b,0x1c8eaf2fa6ae012]) (by decide+kernel)
def stopd7_11:=stops 40 [0xc830c1a67b069c30f2,0xf60c306f9ec1860d33,0x1c3d8806187b180c30,0x9e3041ec54c416e186,0xf9533857a711820f71,0x204a7106204b7baa2,0x6a96a28c996f75c77a,0x8cd8cd71519b09ae28,0xb8db3fe53d03fe538a,0xac87aa7dcc5b995145,0x7c30b52dc41862dc80,0xd27c71a012f441dd92,0x5c862dc5ca032dea1f,0x6f5042013dea2032dc,0x6cc996fd8c996f5031,0xf70d3891ee20c996f7,0x5a2de5b061a648]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 423 608 [0x2abb104c45624c4f03,0x5730e90f0d5797c263,0x30684c85477032fcbe,0x287c8fdac820f741b5,0x5470358041ec30c265,0x4bfc422b81e78684cc,0x2ab920ae5fa06b2bd5,0x5ac0682a0091d1c267,0x65f97e1341696e7d42,0xf121ec048aa82692d2,0x80197f5a3a010c3025,0xfe1081099cbaf5812f,0x2894f18994c6a16a14,0xf080a1159010ea8268,0x6a80f0133b2178113c,0x9ab8193cf09c0d1e78,0x3fcd696f0361b807a0,0x49fb602ddade37eb64,0x56b596fd77301e1351,0xd7a1e81b55416e41bf,0x4e6bb3cf09ad37ea6f,0x84e0130602935e9e78,0xb76cc87d8112b5c00a,0xdbb655cf009c05b801,0x56273c073aadcfb79,0xf072fb06c5f80405dd,0xa00375de47e2fec2e0,0x3bae98485a06b50a31,0x7f6bf787774d00220,0x57eac1d415c407e764,0xa0eba2caed1eab01dc,0xf42bf47a1ee04457a,0xe4aaa405bdfbaeabd0,0x2bb3a49015d83cafd1,0x3dc85f6b005d7589e0,0x36c0806c8f710d7038,0x54a0aababb6bb7c6c,0xae36fab7bb7feff865,0x7848e8e135962aeaed,0x30f02c]) (by decide+kernel)
def stopd7_12:=stops 40 [0x44b62de444b6b418b6,0x405bcf52665bcb70c4,0x8f91aa5ab651f25b94,0xc7a8d5105a9330c5b,0xe8d52f5b38d52eca20,0xd830ef2d9b38d52f6e,0x9896e5034e3dc30ff2,0x13e1a312e186c96e19,0xdc6096d786313f77e3,0x7c186096c3046497c6,0x96c6dc9096c304679,0x6dc6d94f40db94e189,0x314f406495f40316e,0xd13e354bd0ce151eb4,0x98be13ed0be192354b,0x70c99cb720218b7193,0x69ce0f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 439 620 [0x9c0a1e785c78183c2,0xb5057a121e5a27815,0xdea4da842d7d7128,0xb79403de82b6222882,0x606c212ac87f79ac3d,0x2ac87b79e05331225a,0x28077d41eda8888a21,0xd703c4453b51869017,0x45848977202e500efa,0x10d75de72aa4ec8862,0xbe3c28e04613fb5b09,0xf5112430f64d4623f6,0xc422124c73291299a6,0xc38a52dad0379dd779,0xa095501d80861bb10,0xcd35d5ad73bce82540,0xcc44900ed0f41d5ac3,0x6baef392ccdaa619b2,0xe00baef39b541ef92c,0x474036a8c7a9077401,0x912d98eb5ddbee05dc,0xf2df31eebbc0f20eec,0xef3c28e0442dc8a33c,0x122d029c0b6623f6b,0xba2e1796b1e1094410,0x7842510461bdaf4f0,0xa1e42f503c2a31fe5b,0x5106b1accf09b5908e,0x799055405b936ee1a4,0x30ded6279e12dcc02e,0xbad803452848517baa,0x129c4d7128cbb901c2,0xcee901236e2510102d,0xc02ebadcee89ceebad,0x86f3baef3f148911ef,0xe41ef89a9893625999,0x224b4b]) (by decide+kernel)
def stopd7_13:=stops 40 [0x7bce1a65b869c34cf7,0x9ee52c34e3d4a5869c,0x9c7b869c58f50d3af1,0x72733dcd6862dcd686,0xee9ee716e193996e1a,0xc7b980d38f70d386f9,0x93596e1a71c3dc8069,0x96f794316e193594e1,0x189723218699ae1af3,0xa637cf726234cb7232,0x8062627bb330c5b861,0x669b4316e18989c3dc,0x937966193796e9b431,0x9cf7ac316f7a4316e1,0xc70e70c7ccb70c706f,0xb0610a5b90d0c5b980,0x30c5b8632e5b0626a5,10]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 689 625 [0xeb8a836a474c387e1f,0xa88e741d810c3aa687,0x541a7b26a87b6be24d,0xe25742b54c037a8892,0xe700aa8dc8e72f914b,0x15e0955171675e775d,0xa9362cea46548ca932,0x578aa9a5f2862adeca,0x287c42687c02862b0c,0x21aaad4dd53ab127be,0x95532a9a6f2ab526f6,0xefbbef97b7434cae69,0x762efbe6b34cebce91,0xbdf75df7fdf002ebb1,0xfdefbaefbfeff3adaf,0xb4beae49ebd663deca,0x675b5b2a95f7dd2f6e,0x7e5f501d5d5c9d7529,0x53a4d89a800cca11d9,0x5d5db5fbfefd57bea0,0x95d5dd27432eea5dd5,0x51bfbe19ba5299249a,0x3f7d5e9e741c7b419d,0xd697d5f5eb5757ef7c,0xcc344d6e16bd6ed2cd,0x1bdadc2647035c04da,0xde0bae901a3c35ae72,0xbad81f7fdf3eea7dd5,0xa8c69935403de7dd4f,0xa3b43d387a81f7fdf,0x5cde6740415587c3dc,0x748e2523a3b01239d3,0xa8d35aa1e2051fa8e6,0xd67b347aa6b9bccd1d,0xd7a2af4561e8e5f347,0x68fad1ea88e7cefd58,0x810fed7d690111e9aa,0x3c1bfb0ea1ef4d5e9a,0xf7cfda9fb5e2028380,0x1d1c3ddbdd2fd95fdf,0xae4128ae8135cf895d,0x188feffbe915522aba,0x2a925434c34da67efd,0x5ae5fd6eb6bf7fdf49,0x5d84d7397c40e32f80,0x42e47ef7f91fbdf70b,0xfdeff04def81e135cd,0x30d035a8518d001988,0x4cc00f91fb5d04d33a,0x757128cf3c340d6613,0x3c3a0222bd507caf15,0xafc197e5f575710244,0xdebabd75015d9d2490,0x2bd53ac1674375d67b,0x9b3cc407b7f3a186eb,0x911092639928975d3d,0x4bca913fb70d4eaa3d,0xb49409a6a65e5525e5,0x49141ed21a81490d4c,0xbfb0eaabdf507551e,0xc3a8c6983aa740b60,0x5283542d6d6448053,0x60287c3c80bfb506a,0x36109e05c2703a109e,0xbc28d3133ce8884a70,0x1d0fee7e7bf]) (by decide+kernel)
def stopd7_14:=stops 40 [0x87b100cd0f717e18b7,0x403663dc3342d88066,0x4cf70d98b6201b31ec,0x1265b861265b900c2,0x25b900c5c4f71263b9,0xb900c70e72e23b902e,0x5105ba05105b86bda5,0xd0f7bde3b9af685b99,0x64109a904fe5b904fe,0x4cc20f7219041ea41a,0x23b90cc5c4f74fe3bb,0xe40a214bb6d22097be,0x4be32a214bb50233cb,0x4d4b613b7cc9f6d627,0x5edb4b737265cb6372,0x715ea0cb737228cb71,0x3722fcb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 468 598 [0xc681cede12611088e7,0x5145aa0c2892d573de,0x6a828c2894145943f8,0x96a83fa3f547ea1451,0x452968b5090f702146,0xf0a10b5413c95c8868,0x8c27f6beb4c0f13f8b,0x250614716a828a2c6a,0x554147943f87f0a28a,0xdaf0f0a381090f6024,0xa24b41479583f988f,0x7f0a44aae14816a83,0x2295504d250964a657,0xbfc7ad5882932b2429,0xaf7d9d2ae1cf986ab7,0x7fdfe61abdef850a5a,0xfec35586aab85225f,0x48142942b5051c5aa6,0x6bdff7d409eb53d6a1,0xac39b5307f121e14a9,0xf7be12f16abbdba55a,0x56a0a5cb414b17986a,0xf850a56f7c29928530,0x4a07bfd6981e61abde,0x2fbf4a30d5f7fdf0a5,0xf0a40a25052050c28d,0x43d80915505165f7fd,0x6816f311fb5b1e7842,0x15889414a9682912b9,0x14d15bcac817480b26,0x94e647a8c0a3a3ebd6,0x986f05880a7a08427a,0xcbd4c6f8536522ad60,0xac28b2a9691ad8d0a2,0xe656a9cd6c79e175bd,0xdaa60fe145943fb51a,0x5a9eb537c00ffce654,0x428c2d3995121ee04f,0x979fcfaa2a0a6cae1d,0x2cecdf37e8870ea144,0xa3428b2d08ce604aaa,0x37b5d9e78697505145,0xd11aa0a2ca14716a8c,0x67dc0f02845cd7e786,0x282b12d015916dcd7,0x53d0a225c0b440f2b2,0xf79e1001431fa5b544,0x1a473f80ede784de03,0x3b7855404b90691cec,0x8424335239f8d60360,0x580e87]) (by decide+kernel)
def stopd7_15:=stops 23 [0xe8ab376d0f537798bd,0xeed320c53f4aab4c87,0x4836f699135156d321,0x512ed321fad321f93f,0xf455b4c87a9039390f,0x216a41b7e43d720c52,0xe81da17c81da17e2af,0x5a16e6c5a16c6c5a16,0xcdcf317cdc46297a53,0x496e534aa96a6c7316,0x40d]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 288 668 [0x454d6e4b4457203c81,0x541015c1b712a0dba1,0xeea08ac5826f9bf545,0xafea0d54608abb7644,0x255a826a9d3b764d45,0x8d52704d5dbb219954,0x6ed33ceb5446fd4155,0x3c3ddbb655cf8c1757,0x17741589cf020bab7,0xab42b532dc1954ddf5,0x15884e9d35b309da0c,0x9e2d44423b226b7770,0xda97cf9dd50684a741,0xbb020da913b7706d60,0xb88f13cf084673026f,0x7645043419a6d5184f,0xb6c56c8a002203881a,0xa02b601c0b6c03b6be,0x21e780edac0a0f6055,0x55007624cca624f645,0x4c074e93ea25eb44c,0xdb329c30d5eedddb6f,0xe5bde784433894006d,0x594aa1f578103cf1ef,0xbdd535956b2a9d54a5,0x4b58091507543ee8]) (by decide+kernel)
def stop_d_7:=((((stopd7_0 ++ stopd7_1) ++ (stopd7_2 ++ stopd7_3)) ++ ((stopd7_4 ++ stopd7_5) ++ (stopd7_6 ++ stopd7_7))) ++ (((stopd7_8 ++ stopd7_9) ++ (stopd7_10 ++ stopd7_11)) ++ ((stopd7_12 ++ stopd7_13) ++ (stopd7_14 ++ stopd7_15))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_0 stopl7_1) (LevelN_append stopl7_2 stopl7_3)) (LevelN_append (LevelN_append stopl7_4 stopl7_5) (LevelN_append stopl7_6 stopl7_7))) (LevelN_append (LevelN_append (LevelN_append stopl7_8 stopl7_9) (LevelN_append stopl7_10 stopl7_11)) (LevelN_append (LevelN_append stopl7_12 stopl7_13) (LevelN_append stopl7_14 stopl7_15))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:623=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 498 498 623 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=623) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0x10fd1e210bd21e10bd,0x83752fd904387e9064,0xfc879512dc878b12fc,0xf72fefab22fc7890f2,0xdc878a2dc878e2f595,0xbfbf62fdf91bc87882,0x22c4b7657f4bf6eec8,0xf502c4bf1e22c4bf2a,0xc4bf6ee2c4bf282c4b,0x7942c4bf16228b71c2,0x2c4bf302c4bf16220b,0x64544f71e2544b720,0x3c591c3bd9151387b9,0x717ac99d97e5b5917e,0xe3c4617e3c5417e3c4,0xb68fe3c4416e3c4516,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 962 498 [0x4b23c47c9e448f3d6a,0xafecfd8f22479eb3a6,0x87605292e88f4b1790,0x8622b0ddb9cf57a8ac,0x8c5a5d1f43381cf0dd,0xbc856033b3a433a8cf,0x6ae8c5e2f6b642b57a,0x3ca40a9779feedd901,0xe25a02b5226518ce07,0xa781523d2cc0a9ea9a,0x53e0ad897de781ef22,0x73f6562ec1cfd80a7c,0xd892c48f4b608b8bf0,0x67fbb764050a57abda,0x19c0e7939454873c8b,0x4f007a5da2ceb079d3,0x7609877431eaf5790,0xcf0247916f400f33c8,0xcf03de454f02445cf3,0x1518fb27949d5302fb,0x2ccd7c796f6b0c0a48,0x791325d99d3d03c8b1,0xce90edad992ecce9eb,0x80769fe23a24ff30ee,0x39e4ebae3b276873c,0x4ee03814ed2e004c67,0x8f6c8bbccf936ece99,0x64161083fae0fbb085,0x5644b015c9ec1e444f,0x24ff17176a7f440f40,0xd4f8e4a7b05893fd82,0x1a02b422a5092c48a7,0x2db0b015911809a22,0x222bbd92ee40482023,0x7602ba4edb5a59812,0xdb977e0f46c0f75d8c,0x4f8bba76ed75abb291,0x3b12a3a8d89ca02eed,0xa350240b80de08849d,0x4b002bbd6aa31ea4da,0x232362f15a2349db6b,0x107f5c1fb610805c12,0xc2c0095bb6444782c2,0xec5c1129f21102c057,0x74fa7b04c0bef9d3e9,0xa6a2f35e162453ea7c,0x8c48baa45eab1017aa,0x725842ed3baec2163d,0x82e7a41b128946aa31,0xa8e9f4f202c465192f,0x1515816b1d5a7d3c4,0xb4665092c40a7d51c,0xeeb605cbb9a5576ec8,0x4f0eea440b5a9f1ea5,0x9b03eca33ef0efde45,0x90b8565f92f5e003e,0xd801e7f3d8a7339e41,0xb012276473c85ba6ed,0xf4bb458eec130ee233,0x329da5c4512a06dc80,0x44748a7236ec107c1f,0xcf57abda5dbee653f4,0x7e67900ec163bbae90,0x1039feb80c055b5c8a,0xb3c0432b1b6bdfb6d7,0x5f85fe699802f8fb67,0xe5d980a98b7d54a713,0xe07adb47ab3fcffaa5,0xb76050bc5e25dd8244,0xa407ad91690102a7db,0xc6ed64f1d23c8b7b6d,0xf89e07056a780f443a,0x68b8bf167ecac5d839,0x3e9e2e2ed4f0224170,0x2b40dcff3fe21039fd,0x1dc88b06900f40ba28,0x7db067de1dfbc8a9e,0xa9910bf05ebc007d36,0xacef24b520863ec9e3,0xeb24b533c07ee76496,0xfbaeebcbf25d00ea6c,0x87d4467f058d7a8be2,0x7560ebc6bd4c872f6c,0x6e1ec043ead1bbd1b0,0x1e43891d90e221f583]) (by decide+kernel)
def stopd8_1:=stops 40 [0xe399083d7e0ff7fc7f,0x86597ecab17e255917,0x7e0fa3be17aca013ec,0xf51ccab1fa384ab23f,0x3747321967e8e643cc,0x470fd203991fa39940,0x89c97f8047ff83f0e6,0xa3dc4db22ff018fec,0x106c8bf6428e1ee419,0x86c97f8147f642d4bf,0xb22fcb98feca313ec,0x1ee419083dc3322dc8,0xd645f986470ef6420e,0x5f906725fb210a5f90,0x2363f902365fb2236]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 1114 513 [0x123b21cc8b9e7b0791,0xdf2482ea8c4f09bc87,0x9aa31ef0de779f9d8,0x4494c06b3ad1637c92,0x9491252c49a53d1112,0xed8f09320ac3782c1a,0x4be0d1e133ac4d4443,0xfafd51c7afae051846,0x529319f01a40404c7a,0x12d015b12530525220,0xac9eb6417567b2ead7,0x7eddbb6a40d002c481,0xe2a98132d986901013,0xd2950221c5520b9d10,0xba86b739877331f23d,0x135ec9a80f3c3540f4,0x303c784dceceb131b4,0x4a6c94ccf09d60aa42,0x4d92f737b9a694f448,0x3f0444a68e8fc2c047,0x50b34da2c49927c562,0xb8b99bc3cdbc8806a6,0xabdb17501afc2cc8f0,0x56c1a5245001a8afa,0x60cc4896dab8b5e4b4,0x2006203faa7d906801,0x29f7de167b60d36270,0x4623f068f099d626a2,0xf703dd2920242bb3bc,0xdcf0de0d0aeeba22b8,0x3038784cea04d444fe,0x7556edf520acbdd35b,0x1697309c0e787c0445,0xedd209d80f4bc62d2e,0x2c05d765e5dd744563,0xd75de736c962aa4f9,0x1c09807016fc14f891,0x4057e79e1a2ec410d1,0x40d502a133ac1e7683,0x3c2e0d86b04c3b998f,0x2d804e796b78113cf,0x73c420732f2e61dd9d,0x4344212da04a4ba86e,0x3dcf402673c821229,0x2456c8e790b74eddb0,0xed163bb04c3b897760,0xdc40cb98e81b7203d2,0x930800cbcb91b760f1,0xac51ebebe72dae2073,0x681afd9ea912315462,0xf2e01a06bf809b5fd0,0x81a006c2ea23ea5d52,0xfa1a4040a2f9bb76d4,0xcef3f398933db132f2,0x79be4816e497cfcf,0xfceb00e02dcc0f792c,0x5e413c01e9768b3adc,0xb900edce61dd0c7abd,0xda809694b1e7dc40b4,0xdceceb4b636824de72,0xd13c0f37c902dcb012,0x159b6488cff684981,0xcef3f398953d01224b,0x2dcc0d9eb25897cfcf,0x9ce61dd4c7b4bb00e0,0xe978912e403b7388e8,0xcc42312233f278de01,0x36dec4473622d9b11d,0x66f1b32f3c2423dee4,0x2050fb646aee8c3646,0xddbb1289ca7aa37fa9,0x8091507551a8bb22d4,0x10c368b3ac131d119d,0x380e8fb5f6ace003a0,0xf2048a7201d82eba85,0xbcbb050a57abda5dbe,0xcb55b5cca69722d97c,0x7afafd51c7afae0500,0xb70099ae45a40404c,0x1eb6d1ea69eaefaa5c,0xd8142f178977609138,0xf5b22d202024c66ed,0xb202852bd5ed6edb48,0xca40a1773b2a7655db,0x251d95bb64518ce073,0x9eca45487681391cf2,0xb55b9eced0272d9f3f,0x2054bbb73cc76c080e,0xea119d397970149aa7,0x7f93bea0ddf3f9e1db,0x314ba9b369879fcf12,0xd40b6eea903bea64ff,0xdb2975128c276f7ca5,0x88b71f6d3ff8286dcf,0xe3bea803]) (by decide+kernel)
def stopd8_2:=stops 40 [0x2f8832cc7f1068c8fe,0x2ad91ee4191c3bd966,0x8bd5838bdc0ec8bf20,0x8e0010fe1cf8bf2763,0x1965f84ac5f895085f,0x3a5f8e2c5e84804f84,0x7e941c00fd23a3f8e2,0x801fa380083dc70054,0x1e67b8e00f0fd303,0x37c00cb2fdbc802fc7,0x38cc97a02013e38040,0xbd8fea2013ea04a976,0xb32f4d4027f60e27d,0xb303861fa5070c3f47,0x832cbf1958bb12a30b,0x19009f1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 1028 535 [0x975b677d77ea629c0a,0x8b5b00263381cf4e40,0x37a8880a8ed57a98a7,0x3c359d409aa0f08c67,0x54a02ee930341a02b5,0x665016c8b4bdbb7660,0xbb762513b764054a6b,0x9025d6c3d816c8b4fd,0xa18f47b3b380e98ce9,0x99ecce013d01409c80,0xe79e107cf03e79e105,0x8ba84368c222b4f03d,0xb78220718bb12a318d,0x5bf6ff526d51f05894,0x534747696005c3ad5,0xdbb62316ed4046aa5f,0x18c400b16901211d,0x131c61f5346181461,0x294b06d4eddc06901,0xe0b0694b014a789291,0x402a203ea8c7a9d22d,0xfb76eda903400b06c2,0x16178055461a404048,0x91773901b3adcfcea0,0xc3b998f91ee94901e4,0xabd5e20795d435b9c,0x1b4121ec36a6f3c340,0xa1253de173f3b3ac1b,0x9d409a9c230221252,0x917448217b1475a0b9,0x9a6f4b00d4d891e50f,0xa14c444ab0de08849,0x53aa8c600a02dc348,0xd5707c469347476160,0x62f4e109b369a11f5d,0x5a985f554782c21177,0xb7e0a16a6498429b4,0xf50842fa6b7c2c888,0x818c44a42efd405dc8,0xa6004824eddb60db6a,0x97730d20241a2fa02d,0x6264d914c00c035409,0x884f70d60b7bf5f751,0x5f74d2f49db6b13e00,0x5004e9cbcbb8164f2b,0x36da80631302813f,0x20241adec90974e8c2,0x7b0c34e3420442730d,0xc1657cf7516242848a,0x34747627c01109ee1a,0x645a9cbcb90150d329,0x5e93647162e80c7e00,0x40812ec11797e0c65e,0x3c3e10c62c18c21ce4,0x82c9ea791cca5d92a1,0x4856013b045c5e5e5f,0xef742d890b45988e60,0xcdfc01105984404847,0xfb8b47617c12f7546f,0x829a3853637e25aa0b,0xdf80192ccb85a53c2f,0x73b0b75859b00dfa58,0x63db1bf129c16d421,0x54f090f3cf0307856,0x367842561e23b9e79e,0xd5746cf02479e458f0,0x2247814edb4016a04d,0xba3a5bc05c8b15df71,0x10f76da00b502db56a,0xe5a1edad6a2a05a478,0x507804d814982b8591,0x53c275026a609cf022,0x815ef1588fc103c0e3,0x1d5217740d3039efad,0xa6ad5c8120980c63d5,0xd4031880122d215a06,0xa38f00dd7034a642b6,0x3739711d08f837a3b0,0x58353cf0decc84e66c,0x40d8f78c480b059cf0,0x15908ec11717a7d3c,0xd837580c581e786981,0x18133c208540f9]) (by decide+kernel)
def stopd8_3:=stops 40 [0x87a8e14a8f51c204b5,0xc5562dc4a8a2dc70a7,0x1572f454025c50cb2d,0xe2fe54027e50952fc7,0xe395123f6a0e2fc418,0xf048fe4a013e254917,0xd92f4a0952f504027,0x8547ad01c57a851fc7,0x2f542aa2f554027c70,0x951da39c72a3d47285,0xcbda038ada038bda03,0x5545e8db1ca8ed1ca1,0x470f3547aa09545e89,0x8316c38316e3954037,0xb712a20b71c21e1ea3,0x1158]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 841 560 [0xe05bc1912c7914991,0x91e7849801a0a3c4c,0xe07cf0a00d051e233c,0x63ae0786e2c0593d,0xc0b1b316e02b0c0086,0x7886e206bd40b0b773,0xa4887b7818ebd836d,0xd4d6b7f16e003c353c,0xb78160d81f10dc4007,0xc0886b03ec7814a0f7,0xf2dcc358dcfccd9b33,0x771618422f436c9edb,0xf3cf01d830785004ee,0x9e41de31c03ced0ac4,0x30c00980ec1103cd3e,0xea1e108ec1e788e204,0x26774241d202006980,0xe4409bf079c90175de,0xe0d430d3baa775103c,0xed1e01cbdb23c3880e,0xcf3b1c6604ad90eb0a,0x575d8c79dcb0630039,0xe983838b16203b9d,0x8f7431e8f2eb6cef16,0x440f1080f009d7400c,0xd7d7e0c71ebeb801e7,0xf3b02b101d82063e3,0xc7785c1e03d1b78c60,0x46c075203a1ec5b04,0x58dd89c08cf1db059,0x9ef3cf0df03479e1ac,0x31b53460569e058da8,0x1dc3cf029a9680141,0xedfcf36ea63d5e2781,0x1637c983ca43cf0b00,0xa940785de984e796a0,0x319572b0074eab98ba,0x29db6f4b601dbdad57,0xf0937087d8019088f0,0xc6d4491e78699e04bc,0x1247849cd4008fb002,0xf84de530585710d50,0xc111e79e068f080f3c,0x5404479e058f093302,0x33c344087baae63ea2,0xf3bc1431ede91e781,0xb7a803f9e05bcf01c0,0xae867db31f562aa2d9,0xb3001d3663ea25006b,0x2c1300e02dd00a6d5,0xf0582f02c79e132355,0xd914879e060f0991a,0x7968016a626a68fca0,0x1e53109e537b6ad02e,0x8bd80160936af03011,0x70f0d33c0c9e127b60,0x8571155429bc21f6c0,0xfa8c66c1909759885,0xc494e84c270379de76,0x6c9b7b25364a641253,0xf05294c047342a023a,0xa93e4bbc04becd2623,0x267d88910d75de70e,0x260702de0c894c44a6,0x3de044f3c21f652064,0x80f12f555ca0f6ded9,0x2c942de08605060546,0x4227bf814a058b5cf0,0x94bec887b7818d306d,0x29adbcb7b586a7]) (by decide+kernel)
def stopd8_4:=stops 40 [0xc70ed1100971032cb7,0x5ebc804f8e10a5e981,0x8e787a8a31c5e8ec16,0xcf201ba3879bc3d457,0xbd12b009f12a3ccb71,0x254bb12b834b75c254,0xb16f83c5f12a70bb20,0xd17d448df5a013e3ce,0xf8f3804b8f31965bb7,0xfe32e013ecfc5fc223,0xe061527e035927f098,0xc027e061927f0bc027,0x7f0ec027da0c025f0d,0xce4027c84027e03432,0xc2ea5b8e5165ee1f1f,2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 827 575 [0xede0583674449bc0e7,0x9e044359d63c0a683d,0x800fd6986b26f66949,0x175de70ea8de7a2534,0xb75295e45acb543e78,0x2996ae018814279e78,0xd6d81c3cb400a942f4,0xef09837c9502679e1b,0xf3cf034785e73f10b5,0xa0050a8814673a6f48,0x582d39e0b582079e5,0x4122158acf02e7854,0xdef03a78412114a00b,0x8e7e216a07852070f0,0x52a5512824329fb4a7,0x4a16f043028302a35e,0x42f4f2d502c5ae7816,0xf2992a0592c1814181,0x547d4d181e058df254,0x2c6f9345a00404c68,0x282452d5681b7cf2d4,0x586d4d1f5471d95c97,0x28162d73c0b1b32d01,0x1cdf81e3cb4350305,0x1b763cc7a5303bc16f,0x6027b3c9f31d4f3c0c,0x36a6dead4666449993,0x43ca2f6443dbc0c698,0x83b3cb54d6de5bdac3,0x2c960f00b1bf122e9,0x6439b64b07551f274f,0x4b07551f25bc876f12,0x7e0a7c4886baef39b6,0x583674dedcec0380b,0x86b3aa7811f683dede,0xd30da59a6fe6933c08,0xd517ce8487b4a781fa,0x8faa38c0a802ebbce1,0x1c4f3cb400b25836a6,0x754573e4f90e8781a2,0xc07305f44f0b9b64b0,0xd0c7a86f93de0583b3,0x24718c3239e4f0221d,0x85c4f3c0f43801231e,0x1e044870918bf7139f,0x1848e50dad60c5a06a,0x3f386c0ec19b003480,0xbc1e109f7611fbeee2,0x22d64713ee02bb3b3a,0x9b02d4996939503ee9,0xe8796a9f712d6076fb,0xc054f3cb480b3b3856,0x4c8e27dd8f026f9e1a,0xe2796981360526ca17,0x786e969be1ae781a31,0xd40070920aec1681e,0xf8b81d2902d30d702a,0xdc2c6c2492b061094c,0xa96d8698170d9013b9,0xbbae89e5aa79e1ae03,0x515d60b0e8b7591c4f,0x4fb900e6c075203a12,0xd9d6470849e7a03b05,0x8123cf2d0141ab1e1d,0xa48a36079e04302858,0xc3cc7bae8432780ece,0x26dd0a0c0a89158781,0xfcf01cd81490f9e053,0x69e78165ab2060f081,0x302f8d6879e79e1]) (by decide+kernel)
def stopd8_5:=stops 40 [0x5820b75828b75810bd,0xc516e5d4c796f8845f,0xa4ecba96e63c416e63,0xc416e4ec516e4ec217,0xe445fe251ff118fe4e,0x23f7e042f4208447ab,0x888f57c1111fa31c22,0x2223f45384447efe0,0xaf10688bf0888e1fa4,0x7f0c88b60c88b7a088,0xe288f96e47cd17f89c,0x8f97e508f97a47c917,0x7e31ff16e31df17e40,0xf718e0021fe29c639,0x43f46384247f8c7141,0x18a4217e60638]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 895 587 [0xf3c2305c1e23f4f3c2,0xf3cf3c2605f1ac4f3c,0xe65bc4b791621fc6be,0x49e5aa060f3cf08c16,0x9f170b7502079e79e1,0xcf3c2e2d503e79e784,0xcbcf3c200591e04cf3,0x9e79e1282f0345e82b,0xb79e79e1002c8f0207,0x2a90550c8e700d23c0,0x3a9e78110d002c63c8,0xb54f3c0c1e448f0204,0x6ae26a62aaed7f21e8,0xbed5aab7edfe26a2,0xa02b4084b7b5f89cb4,0x14acc82b7f932d8285,0x2f82479e06c448b924,0x34c30d08a6c1a68119,0xf6085fc1a43d5834d8,0xd91588eae6eae6784a,0xd83e0817fc880a0097,0x6b4b002023b05c0db5,0xe2178bc825f64549db,0xd2c057a07afafd422b,0x1746024f6c52e5ab56,0xc88c97c113cf0350d9,0x576fbc4257abcc567e,0x8571b32f74e2380af8,0x54e2b4ea830b5773c9,0x979722697309c0e787,0xb32f6c03900f970869,0x804403cee77674c571,0xebc4daec4d1b3ac4ce,0x3c2501de1a912b7556,0xa6a6b053535109c070,0xc0f79e103f80eed540,0x29224a48844bb1510b,0x26a8c58929c0d4a489,0x4986f07bcf0d676316,0x95526e263d989762a9,0x3816f0584886baef3,0x80e9028d995de79e13,0xb06a1adae9bb77de7,0x232d20225186b7dc4,0xdbe611b60cc722a804,0x9343cf0dd6c183ec1,0x88cf019c00908e02b6,0xde18718f33e47ba3a3,0xbc08da888c56433dbe,0x2b1f7c5fd40b7a4698,0xb2be96617f583c57e0,0x5f33ebeedd9016a01d,0xbef518ce8fd41c8151,0x8143d00341d5461b57,0x2d608640785ede9969,0xf3df5a4edb5a58010,0xe2dfb58606be3af0d8,0x1e04b435b43d0d7e79,0x3c30865c30c4969c3e,0x14fa9d7cab7810c30e,0x2e10afb55f6a206588,0x61697c18e9e9c85f6a,0x21a8c30ea889620539,0x807cea98b6b75c1e34,0x2661bc1b7c2184c202,0xa3901e2376d898381,0x7b76c22d35badd91c0,0xe06aebb074af551575,0x94ed4453d5338b6b7a,0x35e0dbb61a4d54b90,0x85981a896a3d1e253,0x69db6b4be47a53d4af,0x5f76ec80b518eea809,0x29a4d546a216a119f,0x796233a7a83403caf4,0x15f766]) (by decide+kernel)
def stopd8_6:=stops 40 [0xf8c7083a4df098acbf,0x7145b8c7185d841d24,0x246f1d22f8c7105b8c,0xf17ff9f16e29bf96ed,0xe1410f77c0021fe29d,0x7e51f043f5f04247fb,0xf821fa131697e9d421,0x8bf7c68bf13ef8bf30,0x8b77c30bb50f8bb50f,0x8bf7c48bf94f8bf7c2,0x8bf7c58bd28f8bd28f,0xbf7c20b77ca8bd4eaf,0x714ff8b720f8bf30f8,0x23dff04347bfe0010f,0xfc10f529f821ebf821,24]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 1323 600 [0xa782186d1ff3a22f55,0x4ca7101cc0861888f4,0x790167446760987767,0xd992ea5cb52d002af5,0xc2a3b54b964040a4d9,0x802f69600691ea825,0x43dcb6a125d41e7df0,0x84b656969ebe5a0dad,0xea825c2d3fb025e5a5,0x2cece10978acdb5591,0xe05a584be5425b0bd8,0x7933279e1b9403cb04,0xffdff0e8f03cf854cc,0x435a9e2dc0078606be,0x2602810f162d0d6d0f,0x51a0f4f29f0ad509ac,0x5b43d0d6c796f6b481,0x892c2612c3e1e04b43,0xa036d5eccbaa97e63,0xcc84c2501b6a999098,0x64384c450087af678a,0xb60cc60ea64bb33a7a,0x6dbc0d6131144d6611,0x10c3884c65735f1e78,0x632f14095812ad6f80,0xa84c850c2186ec30c2,0xf42652b7a240952198,0x4961083f4e0fbb0854,0xf373d0994adec90256,0xf6c56a4bef9b07be7d,0x135f1717ea7e7e70c8,0x53f5f829c09626bec1,0xe9e1cb9613317a9f1f,0x296950c3aa125b23d3,0xdbb0c36342672a4263,0x812a05be57feffe8cd,0xb86855abe0c2010016,0x10098d84d258082682,0x5b104d25009f09dcee,0xceeddc428e8eaeaead,0xcf0c3c868eaeafafaf,0xdea25776ffdff0990a,0xca50facba579df0bdb,0xa575f5d88457e05384,0x97d4ecba544209a4ab,0x75d6a7872b0e55a9c8,0x7c4744d7cc3bb3a63b,0x8bb8bb4e776744676d,0x5f229f95e853b05dbb,0x2633a79d0ddf7bfd7f,0xbdf93aea53d4e94c58,0xb3b3b1b7674ca7601d,0x15a94fd44339dceece,0x84d4556ad29329d298,0x624b09aca22b6d7fa5,0x24a59db5307dae6534,0xaf2b019fd1a8680ad0,0xc30288bb5e36a7421c,0xdc40c095aab7edfaa0,0xf6bb46a54b6b426c2f,0x546c142de56433c017,0x53df3b105e2101ae8,0x7015988f80785e45a6,0x309b4bc42f53c264,0x881b788fafa1e1a02b,0xf851c6e23ebe5e17be,0xc55204ab5be4786d91,0x8b821871d7a204a84d,0x80680ac3d7d70f5f5f,0x71884e0526084de50,0x95542107f5c1f5610b,0x427129104de509118,0xaf9cd83e73f39f13e0,0x881e44a7b0562b512a,0xf53e3ea79854f00d60,0xed7e47d7d7111c2722,0x6b95510816e6bafaf1,0x6fdbeccf8db5c2732b,0xcbfbfdd91e04ab3d9f,0xfb0b98cf8c75f39915,0xcf6795b34d676716da,0xaf7a99d9e9f4f09d0a,0x7a2461a0eab5c9dbba,0x4ba5574a894a4b3024,0x2d60892c0a709d4b5,0xf85f413b16db5a5801,0x6f2f2e9502dc6c2fe8,0x423e48c4f795f80ac2,0x2313de4798ba56c57f,0x68cba3178bc9a3b3d1,0x531ee02b09c0a026f5,0x968f68c2772b46226f,0x96626f5125e9cd08cc,0xeebad184ee5e7762be,0x1afb4744395e0f46d4,0xb812aec36767d7d9d8,0x7a043956a7dbeee9db,0x62617f47de0bcbdc62,0x8c87b80ac2712b17f5,0x95b7c30fa5985fd7bc,0x5061c55f9204afb040,0xe850c21874186aff17,0xbb0854f42752d10684,0xe7a13a9589610bb4ee,0x8ad497fb360fecff66,0xf4f12a3a7d3cc091ed,0xf547d5af90162da7e9,0x802f915992c4b42782,0xb4745aa955dbb202d1,0xad4fb7faa04af5bdaf,0x8427928877e7f6a05,0x41a003ec68d581f657,0xe8ac0fb1a3563cf0ee,0x110032fc97af001f09,0x84f250c2632ebf5e18,0x131b8f1323984fd61,0x94d529a888e13b9de2,0x827c2904f656268904,0x4482647e884fa576ec,0xd429da2423b7dd00b,0x773bb4482e47802d14,0x75eb0da2623b2bbb76,0x773b80ae2118ce1321,0xdfbe84ca503d112cce,0x76ec27b2a53dbfccf4,0x3623dcee770f1b89b2,0x1b09f8bc6fa5f048ac,0x1a6fdf75a1e889e964,0x2109f0a94bb7576ea2,0xad06c07bf1b89b015c,0xa00ac6d8213f978d1,0x184b]) (by decide+kernel)
def stopd8_7:=stops 40 [0x3fff04387b90fc10f7,0xfd14e2821ee29c004,0x42fc538438778a7281,0xc53802fc234b2fcc88,0x8c2fc539a2fc53a82f,0xfc53882dc538a2dc53,0x98f66cc7f69a3d9911,0x2dcd20b2fc020b2fcd,0xd7042f5bd842fc520b,0x21fea00043f852842f,0x4547e940010fd2800,0xf001041ee002383fc0,0xc3f4c00087e980010f,0x870ff200021fe0023,0xfcc28087e8419a5e80,0xc842fc8e842fc21392,11]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 1198 641 [0xcce9bb762043729c0a,0x6ed3771085dbba802b,0x6c80a3f043e086ec37,0xdd83c77119d0093b76,0x426cd9810c38861b1,0x83e0fa14ece89b7e09,0xb302ceceebd95e6760,0xfbb90c39f66ad4809f,0xbeeba2f8be773b9be6,0xe811355a5da9cd5a8,0x12661bc11035610b10,0xf755eeab131dc88ef6,0x476573b9dd5ceeafc4,0x797229d9d029f9f9c4,0xe0a775da7a73b9ddd9,0x847680757abc047ab,0x994eebadf7129c99d0,0x773bb3a233b058eece,0x6ab2b814eaf5780ce,0xa7539b53881cfc5f02,0x17e7dabab809fd636,0x5f17c05760eb810354,0xd0354c57429fa06aa4,0x8ae187d59fe7fd4eba,0xb02d60861a012aa648,0xaa4040a3b9bb775403,0xbb3bd2f6dac05a8491,0x707feffbd9dea7fbec,0x4e247ec1123f171769,0xbcbb1266b563fa1580,0x984fc6bd40a7c7f1fc,0xab2b1760e7e2781a15,0x605a5f8471717e0d7d,0xf2e2e2ed2e0f842eba,0xf9fe7fc11717e0e7f2,0x209f80b8ae5b13a6c4,0x6a786d4f103a7d3c82,0xa05642388117170c3,0xa7877e8a6ae23894f4,0x86800fb3e15607c456,0x3e9b03ecf855bc3b8,0xec5550c37bfc7bf5e0,0x94ab3adefc212f7078,0x3acca55bc744340759,0xbeebbaf2fc97403a9b,0x2875119fcc055822f8,0x5560aaf3015321c7db,0xeb06dc3db28753030,0xaf678bc87123b21c45,0x325d99d3d321d300b8,0xf069c61b47c10da3e2,0x357593cf4c874d9aaa,0x3e243c8731abad90e6,0xd321d366aeac18fb0e,0xed9e2003e43f3595d3,0x13c3e18718b071d3e9,0x22215a04ec1a86b3aa,0xc79fb76eda8424ddbb,0xee413b06a1a813b040,0x663af522115b23fdf,0x1f65ef834f7af508db,0x74789c7bd0f3c281ef,0x2206a983ea80d20285,0x6dac2c00b0694c0102,0x634b9f546518f26bef,0x2f9f9f9de7e763682,0x3ce24792045aa31e4b,0x5bf0584abd04b1727a,0x8118f3966775d601c0,0x446768fc47448fcc3b,0xd3caf21d011e047e44,0xd5300edefe3f8fdd8f,0x32d202054663baa01d,0xfad722ad0318a75162,0x9aa9522a102c6a525a,0xd56aebebb5b2029316,0x7fefff2ad52212d94c,0x301ecab55cbb800f37,0x3d36b71891303eef77,0x7c4b6451b1753126a0,0x1ec59d4cbb800f6263,0x7ff8affdff0783c898,0xa888df37c21a22abff,0x8ba802586a007c6f44,0x92613f587bec357ea9,0xfb0da2a1bceebb1009,0xbe6fa525afc3544991,0xa275a7a7aa17d29891,0x5f6bf2d9a27502883d,0x74a489737f7fdec911,0x25d914af2b009d3979,0x49812ed1f9398ae310,0xf2158040044974eda0,0xa5d8b6af2b409d898d,0xe1a7749d507afaa8e9,0x71e438871fb5b0e34a,0xf563ae47ababc7f1f8,0x73bbace10cbeb8fab1,0x244626029707e3f1e7,0x42380af4f036a0c341,0x52bd839f801d15c0af,0xa133ac1e750352d49b,0x9877331e81ac0595e,0x440a002af5788170d6,0x47029cd66186d111db,0x8906814ec1a08ea448,0xc3bb44ca7aa129d836,0xc40a91119d8223a204,0x401cc47f3bc8f57ab]) (by decide+kernel)
def stopd8_8:=stops 40 [0x347b8c0868fed8109f,0x869e1fa6021a3f4208,0xfd13610bf33610bd0,0x6043fcc0c087e94181,0x510210b71810e1fe40,0x547a941410f510210b,0x411e1ea605043d4504,0xf4504387b901410f71,0xc217e10bd97b28a043,0x7f8bc217e105a97e20,0x81091fb50217e2e421,0xd4208247b845448fd2,0x2313e106c97e502083,0xd2e610bd285cc21fa1,0x87e941de10fd285ccb,0xd92f513842f4a0ff0,0x502463742]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 1264 620 [0x95fba114ddb509f76a,0xcb7dc2852b7ddf4abe,0xc150fbb0beabc8c1f7,0xe1644405b98143ee14,0xe051d1cca0a34a1b3b,0x1005e81a4040a8cc76,0x50119b9bb76c180680,0x4e0101100d6fba014b,0xb999d3d38016890699,0xcbabd5ed2e6ea99222,0xa60bd6a5a991f9fcb,0x78841815914ed52dad,0xb979914e2f1798ac04,0x86fdfee413b131be22,0x309292f3c28d82215a,0xb1e7201588fc150929,0x3bc1f3bcb3d58ee03,0x211db76c3515d43582,0xacf559eaeabab80af6,0x80a005ea23881c7f1f,0x2902b5b00b5f5e38d8,0xdd40b62f32eec0f008,0x9282b88ae057401ec4,0x26aad59068532556ad,0xea3028d315c6202b62,0x1a8feddb0a68b541eb,0x47e1871e438876ed87,0x9facc7a98f5084847b,0x3e354095e3f1eeb03e,0xe7e76758826e293531,0x2449491253c130980d,0x24c27f83c13e949125,0x869ec3ff61c429b293,0x503c898691f50c2832,0xf523ea14e9429c291f,0xeddb2d99009edfe616,0xee46c29e29b09bca7e,0x7102de86d2900d09dc,0x5e37d77e0886800fe3,0x5130a3c5db720d853e,0x3c20a84a1501588dc8,0xd5309fe0d9e104e250,0x9b11d7aab084804f3d,0x82bd0da5201a6c2a22,0x82151979d7af1bc6e2,0xbeaf13fcb70a90ac6d,0x1529642898403af540,0xc056e785ac0f08d804,0x19016560500f5d4827,0xdc2a72842a628810c2,0xc7821f0429c2843402,0xb2021843086218b06d,0xeec1e3b88b74024109,0x90426cdf0430e22058,0x5b5c0779d6a81b7e0,0x53a5085d036ec1e3bf,0xd8840854652032e108,0x2311e15415007c04ca,0xa62602501c84785525,0xe091e07c685782e342,0xb6430c48fc2130ac47,0xa186ba5574ab071c61,0xa9ec35a3f6170c37ea,0x4154141e01242aa2a5,0xa75d111fa3fe0f95fc,0xb81617a85d4155943e,0x4040a09c8aeddb5206,0x863da203a80585f01a,0xd5d529202a44c47202,0xb881e5720dfbb3b3b0,0x8376ec2732bb762532,0x17d480814e655dbb12,0xafc2ec0a7a8ba94889,0x57103957570d5d5e2c,0xf557570231c6aed957,0x3d3a915757e1602bc0,0xbdfc6ddb495b24db4d,0x5b039dd758580ae047,0x736eba94b3a023e22,0x6ddbe2901e7777b5cc,0x3e3161eec6f896c40c,0x1bc0fe2b6212bd5ec0,0xfea9d75a3c4073b060,0x4e85d7ac0202221ade,0x9f52966775d022a338,0xfa13a940f48f13bfd2,0xe4c5255414714cf53e,0xb0bc9e97c130d75de7,0x30d9d6e7e77a59090a,0xee0792af57b73861c4,0xcedce61dd92653880,0xa94a035406a604448,0xa60f3ef443380af0ab,0xc6d0484ec596d404b4,0x3ca94812f9f9d9d696,0xb05d779cdb258daa0a,0x4476c97032e5b09617,0x4a75d222bf029d8db2,0xfc9225f53f27bd3692,0x855a58beb17d5a5814,0xdbb8ebd1eb0bfdf484,0x5614f1592ca88cf4a5,0xaabf5d5eec067a12c0,0xc4b2ad2f9580cf022f,0x60242ae2a02f113d2c,0xf015889655457e02b3,0x6369ed7112e03c1e2b,0xfec2bf001ec6d9265b,0x8b16003f92003d296b,0x8a92b76c84855e56bb,0xbbb03c028816c020ab,0x737c901db25007b258,0x9736025057e1581406,0xc457d0923c57f14c40,0xd40a764e88f215ee23,0xbe674780af09f8bc80,0x11e613853e5e406a02,0xd2902f64f78afcc07d,0x8242af2a08f362242a,0xa788f36]) (by decide+kernel)
def stopd8_9:=stops 40 [0x210bfa010ada010bd,0xdc804107b980820f52,0x10bf3010e1de1041c3,0x83ee10fd08214bf21a,0xb4c0cf087e9f7085e9,0x4fd3043421fa6021c3,0x3085e8410a5e980821,0x5f897085f903f25f8a,0x106810ff12e3f9012e,0x43fda042f8834087f,0xfcc10be219821fc433,0x2fc80ab087b900870e,0x41a3d924842f71884,0x8617eb8b17ab8b17e0,0xbae00a8fd28b801fab,0x1fab80083d5700107,0x30b8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 1367 672 [0x3d3e7a2a02b43cf59d,0xf01eeaf57808fe57b2,0x6afbed12e07a6a0788,0x9e9ab10bc5ffef4f5f,0xecf55447babd5e8f4d,0x1da53d2cc7aabd2f91,0x9db9c4744e730eec93,0xd00bb76dcee842c911,0x4f1b402af5788957ab,0x3c4c4754a7d4a4467e,0xeabfdf7a9f7de743d2,0x25e6bebd2f931481ef,0xbbac258564564b5056,0xea8dfea4815105615a,0x8ce15995dbb1283729,0x808741d505685a8d50,0x3ac131d119d0095524,0x93aea53c10c38861b,0x701d82eaf4559c007e,0x5625102233b05d750a,0x94f54df7202a2bc408,0x44a019d9f676760b51,0xb42b12d527754eea60,0x18be2f814244954a54,0x24a9010131d3d3f547,0xa24a886d21d5452912,0xc3eaa7ddf53a05b807,0x48980f2785f10c3a0,0x4a9cddbbaa01d816b,0x178bf822240992a404,0xc2b22a52ad555aa809,0x4894ec9b6d744b4017,0x3a522f9b012633b1b6,0x4a12d92453992d9225,0x1ec96cffbdecfdcf44,0xc1ed2c0d7e9f289500,0x852a0f078bc5f1783,0xf856a5ecff945a992c,0xbe424496628b5e962,0x9242b609d8db248562,0xafcfdc57984ec9329f,0x53b532bfeececfeb8,0xeaf0ad4ace8f3e4f2a,0x814613a7c9e54057cc,0xe017d29b2d578bc057,0x22d64780afcfc00a8a,0x901015802f879580af,0x515902fa16e7e10fbe,0xce6edd896901011eaf,0x7b24c17fac23e260bd,0xbe8f3015cab8cc01,0xafc056980ae54857e,0xbb6479eb528afd447c,0x5a601b15e17c4017ff,0xd447c0afd91f22bf01,0xaaedd9016a31dd5192,0x875415b143d6b1d563,0x8c6747ea0d00f2bd00,0xce9330bb6886a63b02,0x4b376eda9dbb8bb898,0x644edda52ced3886b5,0xea5398ce044550c3e7,0x2b82d5056e50814cec,0x86edd98ef0401788ec,0x25aad7c80f2bf9da16,0x338574575d0222a857,0xbbaa77d497710adca2,0xed7d30222ae7baa219,0x5d95dd532bc9df3215,0xb0af0a10dd89afc621,0xa3190a99af9911d4d9,0xaf85665688ead4c2fa,0x5fd7c2ba281af99689,0x2ebeab990aa00e02df,0xd861a77415b96a82b6,0x8857c5b76c2bd2b069,0x9434efa999fa98a7aa,0xf2bd00b45568aa15e,0x6d16a319e3d415f950,0x891fa5cfa2eddb53b7,0x45a985f54de4529405,0x5bf04cb448fc2b42b,0xb0ae0b541ebc0a601c,0xe57857a50d3b8d06dd,0xeda999fa98a70291c3,0xcaf4031fc7e15e9682,0x812783319d1fa83403,0x30be8f0de68aa806d4,0x503623f04c2e68aa81,0xe8aedd9816a31df5a9,0x6452bd5e805a84670a,0xedd8941bb76405a8c7,0x682be285a84670ae4a,0xd0b00bd41d075415f9,0x5380e98ce9403caf21,0x9e0a52033901693ea6,0x3fdd99e5cb402423d2,0x84785825e4a016c7b3,0x2623e2033888f36024,0x788f6b59d9c0079b01,0xe2924442c22f5180f8,0x522879681ada385111,0xaa8c48a22321a4050a,0x5858016280de085865,0x4638faa38d88d7dedb,0xe858a5084d9b0b10a8,0xb51c7645ab81610ba4,0xf0c3f0f858c5222217,0x168fa0b20a10b1cb48,0x167b8594516164948,0x80a8e3e2e1644405b9,0x891cd1015c4165948,0x2d5463d4405011a0de,0xdac2c00b1586f042cc,0x9c5eb7ed35ba0b34b6,0x40b680d9772020505,0x16ddba0b3cad68b160,0x324d6aa311280b6168,0x84222eeffd82168958,0x5a458d528192ee407a,0x5865a6f22169962050,0x5a605a355013f82010,0x35a0b50b6dac4f0026,0x58b14249a85aa58f49,0x42c328117249ab910b,0x9fced175a21661631f,0x42d72f13cc0a916a90,0x164f53fda697309e00,0x9c2d82cbcb815df790,0xe6042d92d77de42b20,0x4b6c0b7d]) (by decide+kernel)
def stopd8_10:=stops 40 [0xfd70029e7bae00f0fd,0x7237c01fb2fd3b802,0x596ab8617a03913eb8,0x50b801f8295717ab84,0x53bae007eae0053cf5,0xfd5c0391bab801fb3f,0xae545eae405e905c00,0xbde42fae785eae105a,0xb594b8bd5c28b550b8,0x5dc89d5c7ecbd5c53c,0x58ff5c70bd20b8bd,0x840163fc68802c7b94,0x16e01c097e384017e3,0xb1fc294b17e22cb,0xdc016547e940058fd5,0x5841ea00b083]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 1270 730 [0x812ec1765f8319797,0xf3e54218c5831b053e,0x15904e407b1e01204,0x7a8c8bfb8d47b8d081,0x1aa809fc1008a67444,0x93b6d62780132d302d,0x5c80b27a9e533a9732,0x7f5df790ac827a7e5e,0x711ffd26d68beb740c,0x39c80168892ec12979,0x2542787c218c583184,0x797e0b27a9e5330cbb,0x6981015904ec117179,0xef42c9e7440beb45a9,0x8a005d5202c808942f,0x7e6fd80afbaa37e6fc,0x5fdc5f4615e08fbaa3,0x5f053b429b1bf12d70,0x398b16533fbf0b4a78,0x5bac2cd806fd201bf2,0xc6fc4a705b5082f9d8,0x47bdc6d4d1b5581af6,0xd91aaa05f3b46eb46c,0xe8053e17c14fa2c5d1,0x6e47436a4785911016,0xfd9e3b0791305f0643,0x3a780f4ceb3ff6759f,0x7cf3c0e91a75d1d546,0x16a0eb9ee341d683a8,0xf3798119283a911bf7,0x427f3b45d6897b8c61,0x13c00a7c4f302a45aa,0xb90164f53cde74d2e6,0xdd77de42b209ebdcbc,0x8ffe936b45f5ade067,0x19f7c1025d82ecbcb8,0x2813d0b50863160c6c,0xd765e5f82c9ea79bcc,0xbe8deaa04056413b05,0x4ed0a6c6fc4b501698,0xbd8b167333b98b17c1,0x16eb0b3601bf4806fd,0xb1bf129c16d420be76,0x80b57462fa6b76053d,0x22d8e390325dd3b76c,0xa8fa9a3309c0e7d135,0xf2d402c6f9345a0060,0x2c6f92c545a936aa3c,0x5880a282d7fe005300,0x893764e81d3cb400b2,0xc4fe775d89fceaa287,0xf3f3b3ac0e05bc1913,0x63ca00710df2700bae,0xc96b7ef68bc3cf36e8,0xaa17c9e0736c912d16,0x712405d7459b0127b3,0x3cf03247a302245181,0x6436e474364478b40f,0x1b79e03f73f91305f0,0x90f63ed936780f403b,0x13f9dd7639eeaa2278,0xcfceceb03816f0644f,0xeaf801c437c9c02ebb,0x5a768bc02de79b7431,0xea85f2781cdb244b78,0x1712405d7459b0139e,0xf79e5a981511030518,0x2168c1fc0749146f80,0x9b7431ec0381e0638c,0xdaa2d7d46449d03de7,0x2220053169dff8d898,0xcc27eb24c95fd7ebc3,0xd9e25d159994442637,0x5f24c9489849886859,0x23f7f7bbc6a81524c9,0x7c5f67237e5d766592,0x9797624fef6a767671,0xd9dea7b53ecef4bebf,0x129f171769707feffb,0x5fbef415904e253ec1,0xef9797a7e9f4fef8fe,0x2613f7de053da9f03,0x4518b1474fa7b64420,0x6c13b1286b3aa13c3e,0xd8321343e8465d8805,0xfb4787beb6207d8a38,0xab126c51b127de1590,0xce6312260be0982d4e,0x2e2ecce0f83ece0463,0xc1f1d82c4a7d82253e,0xece4233a7167023183,0x47c2d367676a7d8e6c,0xc775420b02210b3b3b,0x48d3a68fa8416405a9,0xf5002c0a74eaa31228,0x6e7ddff8e3b76e38ed,0x7afbbff7ff982a805d,0x7f5ff8d81f45dc00,0x96d38d885a6d77162c,0xa7d81e9b03e1f22689,0x4c6f896c8a3e26a00d,0x7a20f07912177001ec,0xfaa0080a023bec02e3,0xd1779d284fd653ec95,0x8866518a86859d9e25,0xefc48f1ac3d493257c,0xd5ee71b21f4e2843ec,0xf64af912cc02a2eb45,0xb463db449027b1152c,0xfa6afb915f6a13d88a,0x184f626aa]) (by decide+kernel)
def stopd8_11:=stops 40 [0x3f4c002c7e980058ff,0x58f52000b1fe00b3c,0x3813f470802c7e8d10,0x7a22cb16a30b17a00b,0x58fd5000b1f8294b1,0x5e942c5e8a2c5b900,0xc5f982c5e96105a967,0x5e8d12c5a96385f902,0xe8a2c5aa82c5e8e12c,0xf96385e902c5eca2c5,0xb005f801665f99b005,0xed400187d0a5185f89,0x30fb003041ee5000c3,0x6083cc4d80187d9000,0x14a22cb7300061f600,0xa001167ba80022cf6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 1225 767 [0xded4f55126a2d7e1aa,0x5fe7bfbfefead7e49f,0xf1efeffbda05a88afb,0xa7fbef719d7dff7892,0x22cbf7de42b009e9f,0x41753e613f7de253c3,0x8214456d1e20c0cb2e,0x42787c8a31628da9e1,0xd02762637c85621704,0x618296a8b5f551d00a,0xc04bcfb71860c50b54,0xde71894618396ddb20,0x57cb7d9111a86b50d5,0xe77ec13d4ca9061052,0x4cab443092b458ba1f,0xc8861451229c3ec13d,0x536aaf8616557dc87d,0x61056fbdd97779984f,0x6bd4fe47cbcbd3f4f8,0xd2b4b86185fbfef689,0x894fb9ce5e5c8a7c30,0x78604597efbd056013,0x181965d88c27efbc4a,0xa31628da9e18214856,0x90ac82765c842787c8,0x11d3c2015a04ec4c6f,0xf88c86a3d8830e2b12,0x32af60143e045c34c8,0xf22a0b55ea418614a,0xfa260b55eb1861e58c,0x9d9c30928118c1e0f8,0xea7dce72e053e18695,0xe3029f8fa9fe8c1e0b,0x76d520be23c2d1e8f8,0xe3110d029c30a2f450,0x581e23e3e4431028b,0xdbb64185979f6e36a3,0x5e7f3da6ea896c3112,0xd1d1770c48a24b861e,0x44c27039f0fdb202ee,0x81f62b7c98321343e8,0x65ef0ac87da361bad8,0xc418a95883142b1062,0xa1eb5182f8260b586a,0xbeffdff2005f27bd1,0xfc00786265661eac40,0x23c861eacafd047b0a,0x447862c557eafc096a,0x48e31b1347ec71992c,0xa3da30c5cad180d0d4,0x56686a233e4f7a3925,0xc686ac47cf70158628,0x67b443e18c14ba3d2c,0x325622a01b128944a3,0x4f5a8c96c45431a286,0x81aa02bef5d7afbee7,0xfeffbc8a204b862a5e,0xf1d5063656a7f8243d,0x35405ba3d1f1d23d1,0xdbb202d463beac25d1,0x4eea8067d7ddbb1289,0xd54dd59baa45155443,0x6385aa105e42043192,0x466338137548808168,0x8f8e360914489a360f,0x29d82033881e47b46c,0x67608b8bb3b3f059d3,0xc2ab8553038f670840,0xe47863656086345085,0x60a44e7b113d084467,0x1f11ef128944ba1f0c,0x36a18f1431d2a9b562,0xafbde47f1eba4464b5,0x3e52f2e18f97a25a80,0x521eff7fde448f47b5,0x8e9f4f0c80bd4fb44b,0x96bd2d1e8f8e5d1e8f,0x2fc08417e1e1612ec8,0x50f811e0d311e6150,0x520c7ca44854831328,0x6425586a4791005ac3,0x13cf08c16b0d432228,0x37c345e01094fb85d1,0xc74a04dd5105f5520b,0x62bf0c8ca00bc80670,0x5e253e1909409baa,0x6eac3e2f2c11ea2bf2,0x347a3da3715f808f72,0xf8e347a3e38d1e8f8e,0x38d91e02bf21c2a808,0x78a03855111e147a3e,0xfe676478640567670c,0x47984e191159c2a88c,0xa25084453338099578,0xd6031c6a55977202a1,0x1198425673c51b07a,0x7445dc007c3e4518b1,0x8e382ee003d89835ae,0xc38a51b3bd6c1e0fe2,0x1769707f9fcf677a30,0x83242f3c8acbbd1917,0x77bb991f57a3ab76d8,0x5d65661381cf87ed87,0x2e8c8b8bb53fa2c0f7,0x3e9f4f20c94b161580,0x908c41624408faa40,0x2bbcf0d422223891a,0x8595080344bbf03c02,0xdc864c5c7c76340c8,0x2428054a1064e50034,0xc4d33a8c68427eb0c3,0xff146261bae2192963,0xc60571befd5f0ca0aa,0x73920ca0bcfc09c407,0xc984e073c3c861949,0x661aa23c8427977108,0x6c0e1f87f020ca8a20,0x82efbfc5605386a1e4,0xf2287877522c1bdefc,0x8aac0fb2c553bf8776,0xe04888bf05ebd81f65,0xcf02e46195975e247d,0x1e0157b28e008126d6,0x78b1606b8d80c17700,0x58658568]) (by decide+kernel)
def stopd8_12:=stops 40 [0xcc001167b80116a8f7,0x72000459ee0045bc3d,0x65fe33005f8a50020f,0x8a5405f8a5145b806b,0xf8dc7dc6a3e8a5105b,0xa000a3daf0fe212e96,0x4bf33200bf5001c1f6,0xa8bc5da80020f70033,0x28007da80020f3bc3d,0x107b5e1f805e2f8c,0x7280051ee8000a3dd4,0xa3dc00a707b8014a8f,0x28f70029e1ee6000,0xf280083dc00a387b90,0x8017e00bd97e55c017,0x4cc017f68017d6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 1105 813 [0x641276edc3e4404a15,0x3c6810f642adad3ed,0xa5abc162ee003c026,0xf7fde653dbe652f004,0x7de02b209d39797003,0xf228c5884279029cbf,0x829ebc8268b13078a1,0xec138048040344278d,0x73e1fe081535421029,0xcbba6653d16618d828,0xaf654c27021f1c6605,0xd5e8a7101edaa717b2,0xff71799b3c59de8f3d,0xa8888ebd6013fb5891,0xa904f4fe9fc3a657e8,0xb3baff5f88175d1260,0x4406bf40d035fb1286,0xd035fc3e44d1001e,0xabb5fb47ab39ea9797,0xceb5fa9698122aace7,0xf54d522d202c9e07bb,0xede450f0ee446db400,0xd4cd581f6a66a77f0e,0xe63b02b17e0bd7b03e,0x7e02203b04077a320e,0x67af5c58f1d4dd7486,0x780fdad93fb3bc9fc8,0x8f7d33ac9fd9d64fe2,0xbc8f90e07896f22f7f,0x210aa603be43f474f5,0xfb46b18fa03a949111,0x640f01dc8d8e91181e,0xa981666648985d444e,0x63453f51268a95350d,0x4c08a606490c73329c,0x4c8902d0c89111efd9,0x7c75faf6899e0488f6,0x3afaec179e04c897bd,0x6d71f7afae4445b006,0x84a2ed7c76c896e442,0x7904d441a405437ab8,0x3f551881518981aae6,0x1804d4c5d5972d015c,0x202a1aa5ac040cf147,0x601b8ed932ded750d,0xb7b58fba88055e5262,0xd7d0fed725bdac00d8,0xc3405624402233d0fe,0x122372e8f08e6670f3,0x926498116f05e4df2d,0x91803a23c2c8880f7c,0x1ec4572786c911f61a,0xbb755aed425be06c56,0xcfa37f3a20580ad48d,0xb9c6204e55223619c6,0x3663f653022e639992,0xb3d3ad7b29d527d932,0x56cc7eca604eb5331f,0x1cacd4f293aaec993b,0x80f3cb7b58fba4f74c,0x42058880c3e4516202,0x135f8221a02b00b83c,0xccadb0122b5d05b901,0x5c3d80c177001e0132,0x8a3162169b43c58b03,0x5b5a7dac824eddb87c,0x78048044a021f56d,0x36d710adfd7702c5dc,0xd70026572dd00c5b5d,0x7002dae22dc856d732,0xf798ada6652ec048ad,0x80ac8274e5e5c00fdf,0xa3162109e40a72fdf7,0x7af209a2c4c1e287c8,0x700800a18f109d360a,0xc3fafd79141080ad82,0x5aa62b59986db050e7,0xc27121f5954c0b977b,0xadad59797eacaa233c,0x1fc4e805a5db5b46d6,0xf07c056af30cb80143,0x375cc0f6b804edac1,0x93f804cef44c24c00c,0xa0c357c8202221adaf,0xf5f88175d127aa884f,0xf60d035fb1286b3baf,0x5fc3e44d1001e4446b,0x8c26a62ea979700d03,0x202a1aa5a00482ce5a,0x7d762229820581530d,0x2ba370d2024239f35d,0x3f551881518e169010,0xaa8e3f7d32312d015c,0x7efb1915079e781b23,0x3d65e5c0ae8c80b574,0x4b7c0912e45b2]) (by decide+kernel)
def stopd8_13:=stops 40 [0x3ed000107b944000fb,0xd3c8fe013c97e41000,0x313e500083dc00ff2f,0x2fc6e8fe374017e02,0xe01c2a3ee8002bc608,0xbe13e00bf002151e,0x8010e0f720200bf13e,0xc00b71123b889005b,0x787b980020f70c00b6,0x20e1ee400083dc008,0xcbf003acbf318e4bf0,0x3033c01fc3ac7f303a,0x5f1800274fe00274bf,0x1c3bcc0078778013a,0x2fcfa8fe7d4017e60,0x28c03c3ec9a8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 1393 847 [0x29d60690170de8c8a,0xd2bd4980401ad932d0,0x6f0402eae2129884a9,0x94142d202cafb17510,0x520222baa415d54718,0x1311999ea791196c1d,0x3069055a8e3231db24,0x1b648b2c4c5dc007b1,0x74340cb04065428b05,0x2028cc7733a16782ce,0xc9b76c8c76c801b648,0xebd7fcc34007b06a1a,0xf558ed9e2607ad755a,0xb00bdf7367851b8146,0x9155449a8c6a816f6,0xf49b43c9e4f035c3d4,0x3aa4a486ad4bb6e798,0xab95f9e5fe72ece79b,0xad55b3326cda9cd09a,0x67fd8135557e6264c6,0xa38c4ab321ec09aaa6,0x5a75e8ec6651c642d6,0xb023c2ee003d46651b,0x7c3f0fdbeb4ea18605,0x32449da758e3031c00,0x52a264c6a912695225,0x490d5a00d001ffec0b,0x26cda685a951324469,0xb31fb29816ad64c733,0xf0ceaddb12bb265ad5,0x1117750d001ec1b06,0xa003e1f0c38c7836b6,0x6fce887ad113567281,0x991365402f7db59955,0x91198e666dfadbf555,0x4d956213263d48935a,0x94c09b2a663899219b,0xaaf755d9326dad98fd,0xb205c3617ac2f540a3,0xcfdd5595aa50d20241,0x6a7f6d61efb59043e,0x8a8c37b58050526012,0xad8350d64c71814daf,0x1cc30c089abd1b0680,0x56433e316d720d0159,0x8da91d1d5abe28f8de,0xc067f4623b8fc8d296,0x3a6044d5e8c0c76bca,0xd3d1cc89ea64645a05,0x164f47133771901470,0x7e7e8c5e5e5f82d190,0x10cd638d80b8ac027e,0x28c278f061f0863ec8,0x18d507b0ea842f55f3,0xf828dc0a4d5f02d403,0xb2be45ac1657fdf55,0xa9195e8c3f0f811b40,0xaf368b1aefddff4489,0xa9177ddf609ee2d5a2,0x5335c5a9aceff91339,0x5c7a9a99aaf9bdec43,0xdf309ee4555f4d5fe3,0xc4d89b1363c6a4d359,0xfb91537d9df11df906,0x99bedecdf219886a66,0xcca9bb955e35caa9be,0xd3d1cff9fc0898d355,0x2c3368b073732e8fbc,0xd1506ad187d427dbda,0x79becfa2af30c38d6a,0x811409e5fb44be6d17,0xa6621a9865f86986ef,0xe6e5ff1a5f92655ec8,0x5aa4cd639fcdcc2797,0x173d99fbcd31206a92,0x13cbf8b8ce25fe167,0x2fcdcbf4cdddf68f2a,0x93ccbe6773439f44b5,0xbf372ffa27a97e6e5f,0xd8144b32b9d51914d4,0x3c122f7ded9e147ef7,0x6a396a05a9d262546a,0x2a25b2053a0eaa3512,0x53a209a2c4c1e26a0,0x13017f601186b5a9b,0x6ccce755af8a8c3782,0x27d50f994dec8e6051,0xa606ba79e2cebd6645,0xeaa3533221f86570ca,0xc487ebd6243d3f9810,0xcae19557d5f013f81a,0xae1ea055f57db5b470,0x92cc0d65f357db5abf,0xcef2bf8b30abf005fd,0xfabedae1ececf0f6d6,0x53fd17c5f2295f302a,0xf335666acbcb90164f,0xe3f97972284b7c0b04,0x509c4fbfa9edafc0fb,0x5ea7d3f4fcbcb9495a,0xad8279b9fdff7b533,0x7c09727029edee99a8,0xe9f302e13b7df0044a,0xfbfef4cbf5096b01a7,0x1cbf5074ffbfef429f,0xd4b993354ca7cca66b,0x53350159d3517e956a,0xd7db5335128c27659f,0x6aa22dd3ea7ccb44a7,0x2bea529e850933d48a,0xecac020284b7c0c7ec,0x409d8350d64a84e27d,0x18715d62baf06cac02,0x53faa262b22309d966,0x129da84b400d94fd4a,0x49495a309f83a7a76a,0x9b9f4575e0fde65549,0x75f6d15d44ae27123f,0x9115d796e053c8b40a,0xea1a85b1e974d40f13,0x5ccb739b03d482b716,0xdcbcb9816aea7e3cea,0x97202c4c5a62b209c7,0x8a84e405b9fa9fef32,0xf84318843c59c8016,0x239f8a32fc1015b04f,0x73cb439cd81ce9d029,0x6801431e75548e7fbb,0xd0027957a5c0f3c080,0xf39102813a8690150,0xa5c02309e1f0c38c44,0xd3220291ac6c1125c9,0x20582700d609]) (by decide+kernel)
def stopd8_14:=stops 40 [0x5d8bf00f0fb14600bb,0xfd2fc5780787b8bf00,0x2fcaa802fc0662fc00,0x2861eca041a3cc00c5,0xba81025ba81820f650,0x2725ba8d145b999145,0x7b999245fa81065d8a,0xb7c7a3fe3b1fd40824,0x104e4b751a20b75018,0xf60e527d788fed3c7f,0x372dc72bc2f4728c2f,0x49b8a2df613727ce59,0x8a2df61cb25cc1372f,0x65bb5d17cbc882dcbc,0xf60c27f608346b8820,0x360a25]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 872 730 [0xc5efa18214a93a226a,0x22131c4c86625e7b6b,0x9edab10198b9911675,0x2567b6a25184e1a615,0x62ec98f6d6cc7ec86f,0x52201d9af644972697,0xd409c37e2cbcb8700,0x19111b644080acc273,0x8c03408f998ab91fbd,0x270d34a03b350230e3,0x8a1086f456766a204c,0xecd588c07bb33150df,0xaf308216260f171398,0x3b3c550e00ac10dfcb,0xf4b98690150d636a1,0x7edf43156b75444644,0x72d471d184e473e1f8,0x7a30c48a1831638c2e,0xb409c3322f3f9ec87d,0x280c7e8c37c2f3f222,0xc27239f0fc3fd6c820,0x4ec1b0685da5ab76e8,0x53155713f1184fc1a0,0x842a50d202a1bd5c42,0xbd4485bd987eaa3112,0x6795861b47ab5f0c14,0xc1caa5a2062d50ff57,0x3901128329286385a0,0x131d98ab01a0ca4a46,0x3cf0de233d567aad11,0x9bcd7079e10117038,0x5bcd62784d15d6a9cf,0x493098b780e9e785a4,0xa4f16f2064f3c236c,0x3f1ac0f3c2324aa9bf,0x7507bdbc0b06c03e42,0x3c233c0886b03ec781,0x811c0d7e0061c0964f,0x5c1e21025dae623a99,0x518981015e0f7431ec,0xf00403782433dbede4,0x4f7edae8366aafbff7,0x60bcb48f038171aa04,0x8016280202935de781,0xf3cb5009b02922796,0x3cf08bf9018674560a,0xc11583b7808fdae31e,0xe1070652293e1488e1,0xc0b06c3a443f8d6079,0xd6758f021c11507bdb,0x5248a879814678110,0xa606df3cf2d002d4c4,0x470378f02279e785c5,0x56aba3a5bc05c8895c,0x708522229cf2d40331,0xdec891392b4405710,0xcb1106c01205f10114,0xdba18f243c080ef0be,0x5355d152b8f0a8f3c,0x60ab3c8d9e07a385a8,0x33efde5a80662ad574,0x50f3c23229a6220781,0x881429205681c16f20,0x53791325b9e781f2d8,0xec991b31fb33155a22,0x2dcf3c0c91c3c0911,0xbd6cef1e043852bae8,0x1efef35b9e0387cee,0x9436e1c315a2253791,0x9148141c3940a305d1,0x1196043c3862fde808,0xa871050290f2d03c0a,0x1746ae8d7408911262,0xaed4879681ae35e521,0x4a0b332c47ef6fabef,0x4c7c891312aaf67a2d,0x64c8e98fd90e24a045,0xbe16606c8c9315488f,0x305f6]) (by decide+kernel)
def stopd8_15:=stops 40 [0xd8e09fd8809fd9289f,0xd8f09fd8609fd82097,0xb09fd99049fc7fb09f,0xf616668bfbc30bfc87,0x1a3dc638347d8a1868,0x13630d1f7786176304,0x2f8c0c347d8c1068f3,0x20d1ec2cc61a3faf0c,0xf957345fca1068f718,0x36a3b9b5345b89f345,0x274d17f9147f0c68b7,0xd0c2f85f9a2ed798fe,0x2fccd91f2f7238c2fe,0xda02f7248c2fc4d91f,0x2bd448c2fc4f8c2f8c,0x1448c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 926 906 [0xe033a6d1103d1ecf91,0x81e6785843f797087e,0x28501f7ea6fbb82e88,0xe5a80712a8151a2d00,0x3a5a27818b526d5279,0x54f13ae27563cf2d00,0xa3f7aa8b98a5620629,0xe60789fae25ee27eea,0x543feff7021fdafbe,0x6cb5302a22050a3d2a,0xeff7085beee5b879e0,0x99f702dc56a0063807,0x9e07cfb801431ff760,0xfb98133cf3cb58f05a,0xdf15a816c60b5817f7,0xcb581785bf7fbdb6b7,0xcb1e7de4f05b7dc8f3,0x3eed9ad40fb890f43c,0xc70158910084acf0b1,0xf6af65a261a02bb098,0xb015c0680ad30c302,0xaf75d6c8ba998a9753,0x3bea10d6fb8816260d,0x898132d98690102a26,0xe02b8c5cf035f30f71,0x914daf5b3ed743cf16,0xe0372a1aa05b5c8268,0xafb87b0168d5cc3a60,0x6d140ded718d949b06,0x9f04267a1fdaccb44d,0x8680acc28c6047cb06,0xbb80542b0f76eda1e7,0xe11a398664544790a0,0x878ae866ad5b79e786,0x1234c9a9a36a12d902,0x478aa88cc733205f55,0x5302faa918fcac067f,0xf76edf64cbeeb663f6,0xfa8cb48081484785b1,0xb8c5bcf2a7e63ec4a4,0xfa8168b0601a8796f6,0xdada2e1b3ed89e9fd3,0x2eba257f500d035984,0x8816250d75d76ed8b8,0x1a4054c7900f40d6fb,0x1c40b06c1a2472f2e2,0xc867f5105dae61b1ed,0x8d5a3d9ff5d8285bca,0x72224315bf70fef026,0x8819fd0f2d035c6bca,0xa346b120d435b5955e,0xfad20221b13621ecda,0xeefc62efb44c862bda,0x7b47bdb4789a2968bb,0x26a892a013dfd804fb,0xd61d5272453d9116a2,0x184fed7d690110d4c3,0xcf3cb400814902a2c5,0xe5d6bacbcbf16981b7,0x6c7b209d8360d8fe5,0xf145dd508accb580b,0xedcf2d0e736073a7bc,0x181e78100d003463fe,0x1331e1881972d0f02d,0x34469b080f3c080680,0xd4f1038e320a0f3cf0,0x42388117170c36a786,0x8d3109c47123309056,0x2711cc8ec2e8c0f0b0,0xb53d8307c30d9d68c0,0x40c48cc28e3911f821,0xdf2aadbb680482511c,0x5cf09437890a50a325,0x350926061f3cf02b0d,0xc8f42e8e428e350382,0xc18bd3e9e60482711c,0x8fcfcfc1e69f4f003,0x1c04e23f0607816159,0x1043a23f3b062e607d,0x823801991d9e]) (by decide+kernel)
def stopd8_16:=stops 40 [0xcbf166824bd6fa309f,0x6628b7c9630bf1362c,0xcbf166e0bd16648bf1,0xb1430f716670bf202c,0xc635f2fc4d8c107b89,0x7e26c516e26f268c3d,0xc617626c416e26d01,0x16e210696e290696e2,0x18e0f7282861ee2046,0xe4050c3dcc0a187b8a,0x30bf182d4bb1430e1e,0x8c2225f0c1048f71c6,0x107b8dd185f933185f,0x2fa80c2bc64627ca0c,0x4383dc808c2fc648c,0x41ee18616c18616e3,0x303]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 1045 918 [0x7447e760dd303e8e02,0x34d89c47323b3c208,0x47323c3c2e8c42c230,0xecce0f9133a05b209c,0x77132aab044caaa2e2,0x4a1a21096d3b6a169,0xc1132bab0b8054fa79,0x3e02890ad0344caea,0x60e9e11b624804c1a4,0x9373c375b103ec512,0x3981cdbb6c4613fc13,0x2dd8f7637c4b7c49b3,0x8b8bb3b3dbede44d10,0xf638c8981ec5ddb2da,0xbd189ed91b1471a855,0xb80ac7db3fd5119f27,0x9405be9663fd5623e7,0xbcff76ec4a276ec80a,0xe6ff511814fa8baacb,0x703c0f2268d83d198c,0xbb3b3f054c7f03c067,0xb608c0980fe67608b8,0xdcfab9f5b0ded7c1b2,0x24c40c047415804c03,0xac837b5881f7cd035c,0x3d421adefe34cafb85,0x9db6b8691194217567,0x441a80497d9125281a,0xb403a7d3c82b6d6035,0x4bb808e25b30acbbf6,0xcc3bc4807cde077674,0x10d001f6c96ac0f88a,0xb64b5607db25ab7877,0xc477027bfc7bf5ec0f,0x203b040778b9decb1d,0xea787530c350d6f02,0xceb7bfd7afd6663a99,0x5d56f1d10d01d6cbaa,0xbfc7be99d6cbaaceb6,0x818b8ba01896e55c27,0xa5e1388e64787859ce,0x9c7bd0f3c281efcb2,0x3de879e140f7e5952f,0x23c379d89d6289784e,0xa454c230de091e1291,0x2df06f6baf9f5b002,0xc63c1169c3e1ec6c01,0x4522dd00c75f5d82e0,0x10ad82002e1a42b7f6,0xa2caf835356ac0091,0x3f05a98ad40886b013,0x996e3daf0fb5ed404,0x82d75f5c4ca6a243dc,0x8b602186dae26bc16b,0xedac1f07c056c075f5,0x119fd8f87c335866ba,0xe1bd99098cd059c881,0x75702b89fd91114a79,0x1802045c3405712395,0xd6c1806d276dac3de3,0xd824d435bdfd547880,0x6083e8886f7bf4fe9f,0xe24024171e0748fbca,0x1215906cf35a7d3c0a,0x26b71b134625096f8,0x3d8883508f4bbb64,0x2a202bd909330b221a,0x1aa0482a40ded72f3a,0xea966b9e63d270f87b,0xa664c9c6b9fd9e65db,0x95f604e35033fb3cf1,0x5980acc87b0271a99,0x8406442d7ebfc340cb,0x6c8da889a8cc773247,0xa053a6d112a48f4624,0xc168c40f0b32264645,0x17a7d3c408b8bd3e9f,0x2b272767678f9f9fa3,0x1a7842d4f8f043b02c,0x21eca882eaf48ca16,0xac1657fd22829340d4,0xec1cfb60e25e101441,0x5f3e0fe67ff337c36d,0xbcf0d4f6c1cdf59bea,0x60cbf97f311d5cdd5f,0xbffb3206a490d244ef,0xb866e61b38d43df61b,0xfd957b10d4c39d6a19,0x35379debc6cef524c9,0x800e045ec4231faacf,0x4c24e8a90353a202b8,0x25ac0]) (by decide+kernel)
def stopd8_17:=stops 40 [0x2fc608387b901820f7,0xf953185fb831fcc383,0x19e30fe2a63f982a65,0x8c09d187f0cf185f18,0x78fe6061c3bc4e8c2f,0x8a5fa71185fe511ff2,0xb881405bca1025b8c1,0xca65b881785b881545,0x81cae5b881caa5b881,0x45b881385b901025b8,0x18a2de5083147b9571,0xe285a96f2850b53dc4,0x516e2e4516e3ec516,0xb8a5448f7402891ef5,0x5b428b770a3bb85405,0x133145ba014a8f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 831 935 [0x946f50625075e54c0a,0xd3fa7f0ecca06bff98,0xf602455516aff9f43,0x4feafabe066f503589,0x47602c1abeaf861a7f,0x7d40876054c4d6afeb,0xafc3d9d9e1edad9de5,0xfab4fa7a01208c0abe,0xa38084b680d86cfd59,0x991c9e7868150d4c0f,0xea7f153e9e01014e23,0x8340b6c5d6d4288177,0xc0225bc6d81715f5de,0x12f3522ea224db12d2,0x571efab4a816d0fa9,0xa5636faa36c8ba8034,0x4a89464fd5333ca995,0x9542d2ecf2a1d895ab,0x548ad2a22dc3b42f67,0x21a0afa88a7f5093f,0x9e246ddb6a226a12df,0x22d44444bb8b90bd3e,0xf22d029c3b22b444aa,0x114f22b85911e5b814,0xe1278312df031415f5,0xf09a980faa3a881c7e,0xf22dce6c0d08e053f0,0xb02d0ed0b4fa7994d4,0x879e1ade0782c99482,0x6a547439d320602f03,0x895e04cf3c29602387,0x25dc0a7f3f956b7551,0xfe7f2bd7355a9f55,0x59029e1d995fcab638,0xb95861d061f54ffb7d,0xef756d4b440c5a8302,0x7403d5ff3ec7403ff3,0xd8a03b079e13791c7c,0xe655e3c2e01e8020e,0x94c0ea559098f3cb5c,0x602de786bc550021db,0x70f0d7036f9088f2d,0x2d502479e7844780f4,0x3679e1ae04bc20f81a,0x5bcf3c3500b7841f0,0x1514026f0290ca8158,0xbc0a48a0ee0bc79690,0x381e05d7421675cb7,0xe3c073026f01d42eae,0x2e79e10905d5261281,0x77135ff784279e6dd8,0xc2ac8fdafdc7bdb5d0,0x7884f336a876c5226a,0xf5f5c3d7d7ed7d86d,0x4277e09104201a06bf,0x1b5327aa9986d5cdb8,0x9eaa26bf908c9eaa26,0xe63dee04407e86cf55,0x68887b7818ebd83635,0x9ad6fe2dc0d7e1a9e0,0x6ec143cf08c8a4988a,0xc8a9e0488f9b7e26f3,0xe6875222c0bef3c0c7,0xb50256c212d723c881,0xb1331a982cccc6a40,0x690ac82003c77031e6,0x3b9141b74158877898,0x206a1522e3b877252e,0x98ef18886900f6200,0x2203d436dfaf588772,0x3279e5a8078de1e104,0x8996901d4aba954cf2,0xe111dfe4231eeaf04c,0x170b7303678b7402d,0x9e05a83e060f3c2e37,0x8f789e78110d001f8f,3]) (by decide+kernel)
def stopd8_18:=stops 40 [0xe5b944028f514e1cb7,0xb8a8c4b8a1b25b8a1f,0x18228b73fe3b9ff545,0x1453d0145bd014a8e7,0x46d8a54738a50e5bd0,0x516e27c516e29c2a3d,0x3028e1ce274516e404,0xf0b714214b721a28b7,0x16e4d4516ee2477712,0x413e96e2fc516e28c5,0x851ee41a0a3dd3e8ee,0xe72aa28b7cc28b7219,0xb145ba8f145b901470,0x65de591fe5082473a8,0xc7f95189f6a23f9410,0x196]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 768 598 [0x79e1a0060236014402,0x5bc00f4ccf02c9703e,0xedaf6f0a4f021dd150,0x5847d7ad8eec1dffbf,0x7ed7e16b0c3d7a1e12,0xf8107c1fd7ad807cc4,0x5614f97bc36941ef0,0xf0eecbc6d0d6de6dd,0x7436c9edba0b70ef0b,0xcefac39f2ebf5e1a31,0x877a5135c05c6e009d,0x87c0e9e786877c5035,0x5ed7c4f98173c8a548,0xbdcf0887f6a6066135,0x41f60f5b07daf8f86e,0x50ef4a01188fdadbc3,0xd1e786dbfb5c0423bb,0x8d615016cf02ce87c0,0x3cf0221bc0ff6be07c,0xd43b72913359581ef6,0x8285425224d99150ee,0x88683e0feb2d7ebc34,0x267bc087f6be27c80,0xf0d776bdae02360144,0xc020ef8a0139acdf3c,0xd1e786bbb5ed7015b,0x4c816253c08774523c,0x8186925f3c2b21fe6b,0xc77d6c1f06dfb0d3b9,0xc9211c056a11b36e1b,0xf08581fb031e723c36,0x271ef6f02679b70f81,0x638350efca1b040f3c,0xc1ab8353030d2cb41a,0xeed4cf0242380af435,0x3c5b85465ef03463de,0x6e82b0c00c5cf02c9f,0xd8d7a81616e6054f1,0x221e66b776b6062daf,0xde2dd05615217bc369,0x786a0190b8df43ccd7,0x8f236fb7a91c026f9e,0xa60661455e0f13e605,0x1b60602086cf08875e,0xbaf0a94b27816a703c,0xc056181af881af0d30,0xc43ccd6243db5c1e2d,0xa695831d70ecf02dce,0x4037eb878110d3021,0x35f1803406bd037ea4,0x79e04dadfc5b878050,0xb730344520791721e0,0x103f914cf7810fed7c,0x3515878250db6089cf,0x121ee05aee603e62dc,0xf00bdaf6816a2509af,0x616e04b98b76e7c810,0x16a006240b5021e62b,0x1dfaf3f9edaf83c2e8,0x80af434877ebafd0d3,0x2e79e11b628984423,0xbd190f8e9af40e0b79,0xd70131af4f0bbcf3c5,0x7846d8a26139af836c,0xa9e064dbbbb5535c9e,0x1c088f3cf0db7dbf88,0x50501df03079e1a478,0xec5279b7675890c85,0x80eb990aa4a03ade78,0x7b1e79e03f19e3cdb,0x1d303ceb64ee77e740,0xe32279e784c3ac644f,0x3c35b2406542]) (by decide+kernel)
def stopd8_19:=stops 40 [0x5a97620dc1779747f,0xb79420c41ef28316ee,0x6a5bca102d4f710620,0x5716a5f8832ae5f881,0x847f1065ecbfcbe3f9,0xe20f3197ed4c4197f9,0x8bf1c6a891fb507197,0x1c6a8bd247f49f7164,0x5c8fb2fcfe8bee2c7f,0x22ffb0fb2dea0fb2fc,0x7328fe3ed5123f5269,0x922ffb0b92dca0fb2f,0x2e4416e2e44123df33,0x91ee804917fdaa16e,0x7a8804bfcd350bfa82,0x764048f7a820b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 961 846 [0xdf9d015f73b399501d,0xe10b149e03b39953b9,0x8b8b90eb1471b9e780,0xf1c746dd9d119e078e,0xcdba9e3ac46795c780,0xf3c20fc3f1034d42b3,0xf0ca0061e1143e0ffc,0x4ce9784c23b13c0470,0x188f7eb71ef6d7cec8,0xe5656a816e543c2286,0x861abfdaf93ff13796,0x8244eba21bc9fc30f5,0xcc8aaa627f701c2177,0x2aa81ae42322aa889f,0x6c518f7d01676c35a,0x7941e194887b7818d3,0x2c35fa9adbcb7b586a,0xb54477396078016740,0x3905003db952295ab2,0x643a05cef108e905e0,0xc1901c80d508eb5584,0xce88cf43c0763d4b47,0x8d9d6267482a3cf36e,0x4cec04803804c1626,0x83cf2dd03de785e039,0x42e86ebb920025255d,0xd586ab0d4074c0c718,0x787903ceb05807e201,0x4623a4123878856078,0xfb0b915b952201a7af,0xb9a7ac7191347c1ad4,0x22eba21bd4f885afc8,0x3b1c66043c52db01dd,0x5d8c79dcb0630039cf,0x70f18a0e0e643dd357,0x60a18f22eb6cef0700,0xd601e2e2e205b5c867,0x4025afae005d77b5f9,0xc2b219d82063e3d7d7,0x1e03f060dbc62405a2,0x3a1e3145b04c7785c,0xa33c76c1643a6c0752,0x5a0050a28285ec0c40,0xb400c141f5346e79e,0x3cf2d402c6f92a5725,0x2781cdb258b7ef68ba,0xa4fa9b0121d096a85f,0x93be7400d91303a27,0x1c8cc46a406a84744,0xe0079d8e375dc15c4f,0xdd3575d8c4475b2aea,0xc785e03db75d2b7003,0x110bc0749174487583,0x6f88cf01d0036780fd,0x9cdb98e80ae87b9be,0x8c0f7637c4b62059d2,0x347ceb00f1717201f1,0x467a1e03f7aa3a10b1,0x80e91e03d9ed1b7674,0x83a223d4dba0ec4447,0x9e78183c8992e8f11f,0x78800baef6bf10e07,0xdd47405783dd0c7b17,0xf122a043c72b3ac4e6,0x793dff4447bee9ab7b,0x102a2e7941e416aac0,0x887d1adcf2ded61815,0xa2604adbae96bc1e45,0x7123643891836f74d5,0x1e2959d30392e75bc8,0x3b98ed8f7637c4b7c4,0xb3a44c0f62eed7154c,0x75ebe75a3d74d43c92,0xd1effa263dfeffdfb4,0x1cbada8168e4b7403,0x7ad80ec605bebbc817,0x2e2ec0fba6b74d6db4,0xaf46ebad1c9776b8aa,0xf03d97aab461e5157a,0xa1e596e9add358c0bb,0xf7eebb1f2e9ac40ba6,0xe3af5c63d6f55b5fbf,0x1e515d7495fe2781ef,0x31ffa996f548075024,0x5d77b5cc7fea25bd5,0xd015a0f7e344679040,0x7141b731]) (by decide+kernel)
def stopd8_20:=stops 40 [0xa3fb8d245ff65448f7,0xba01f248f7b448bf71,0xff245fab11fd008247,0x263f993245f928c4f8,0x3f885448f718248bf3,0x740648b713e48bfcd6,0x6f69517a18916e80c7,0xf68416e52d17b687c9,0x896e3e48896f6b3696,0xe80b796e806497e208,0xbf28807c9ea4cc7c96,0xe4cc416f9bc7f40d94,0xa8d51fd00ef2ff388f,0x8d51ed04627ca20107,0x1aa3ea01aa5e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 941 972 [0x340b6c48079d4cb9d,0xbdbf5eb30ee23aa3dc,0xcec1731e45dae4058b,0x151a60b9b771d51590,0xd814913cb400a14010,0xb5d7d7103079e5a804,0xc6320505703dd0c7d8,0x100d647e576fb7861,0x9d20d229e41001e3b8,0xf3a0040348a0dba0ad,0x7442b9aaa1bc120800,0x1d733ce91080ea05d,0xe899c3c07e33c79b7,0xadc80ed9b1eec902d8,0x2c3b963c070c457675,0xa05b21d3603a901d03,0x1d032de3a26443bf3,0xefc687b75d6ba2a05b,0x2cea1776c987771d32,0x4d0ba2a6648b9d2233,0xdbfbb39a6899008d9b,0x72533eba6a05b10dfb,0xb74dae9a80100d6c96,0x4712df1019301e8ca1,0x368896c434807c8f76,0x973a21bd960edf6f0c,0xc37b5b128120de743d,0x436dfaf588e9057854,0x161dee7ecbaa205d75,0x36ece88cf43c07276c,0x46780e81cfe780e8f8,0x9e2131dc467c0f74a4,0xd22de1b33c84761751,0x7548c0f7afb68bfb61,0xaf440daeaa780ea46c,0xe34c7bcdf74df75afb,0x737dd00de0fcd89b1,0x52d122de64235e0fd0,0x9e0239fb68b7b68934,0x789159989167489d30,0xe4e80680ae9869a91b,0xba383ca309fc1fa00,0x88eff4527c181e781e,0x23e2d3036796a016f0,0x27c1c9e79e5a0068a0,0x2d402078496abf2ae5,0x494287db07c5a606cf,0x5716981b3cb500b78,0x14d03740b846c0aefe,0x240ac2aa0521e5bc78,0x8796d9e05340dd02e1,0xefa883480f06894046,0xa372d015b1b1124100,0x468f5ef087db11fb30,0x9a86dbd89362362784,0xf3c08fbaa20d015b84,0x9c96279e044340a4c4,0xd4b4cd604667943eea,0xbab888abebdaf27814,0x8c44a115f548f74298,0x86d521216802f8fbaa,0xb784243e81c10ec071,0x8681516f3c0a755e43,0x1531ea1392c4f3c08,0xe06c87360069703011,0x643793c425176bf79,0x2a0529e67905d441a4,0x1a626acb9680ad8da5,0x1155af79264b03cf03,0xad3adbe5a00592c405,0x29e2d33365a80534a7,0x47da96b9afd73ca4d,0xc0a1404beab3cfbc9e,0xb802991569e058df26,0x5f8920d75dc9b01244,0x102808fabdf4cf2ba,0x2d4029eeabad6ab968,0x2d8a918f0053a4e9cf,0x3b265b15b31fb29330]) (by decide+kernel)
def stopd8_21:=stops 40 [0xd0bf4033cbf4018b7,0xb71df189f1de3fcbf4,0xff189f1def0bf1de20,0xbd1fe20b7ce63fcbf1,0x10364b72818b72827c,0xf9d47e79189f111897,0x49fcee2fb8f1f9c78f,0x8d9e49f8cd8c9f8cd8,0x4afa0304af1ce304b7,0x9f4bf1839ecb71b630,0xf18220b7182e0bf183,0x84af1ce484b730304b,0x242e0bf1b6484afa04,0x9ca730484bf24220b7,0x36ea8b71b639ca7a03,0xa020b7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 1127 978 [0x220aa8107a85624cc2,0xc4933c2c26ac57e570,0x20f6caa1b6f620f64a,0xf93c425176b986f05c,0x490ac02ea91eec9329,0x8945dae85a00bec6cc,0x720265316bf5116beb,0x85ac1ead7d7ea6d7ec,0xfc44a1680ac3fd5462,0x404918ed9009b3c5d7,0x27ada5201a003d8983,0x754132798ec962607b,0xa909332c6d049994a4,0x3332254c9b31226523,0x3c487be58a09b7e3c9,0x9f9d9d689135345317,0x379c48b534792c13f,0x8b1373f1184fed6c24,0x601c03694a81626e76,0xf31d00b2795c9b770d,0x132224cc9893326264,0xdb241199912a64d989,0x4007b3b6ed906f6540,0x5703511c40c4c98486,0xd9d60e21b549e107c0,0xf6bf0b9c30eb4379f9,0xe02b36025417811986,0x3c1e2bfe56033e857,0xe6555fb3ff9eff612e,0x15218090f7ca98a57,0xf0944dfe41aebbce1f,0x779c4dfe1f11525541,0x7f6b22b121ed94835d,0x41af243e32b26de9e8,0xd1241a87c85906a902,0x541ef0f8175de7e761,0xf01ccd69357bc487c6,0xe85bf787fdf9286be,0xd9d57dcf4487c85480,0xe7e773cfbc0175de75,0x2863e5b06f938065cb,0xde240f23e73f3fb580,0xc8701241b03321790e,0xbc4d90ec6d0491940a,0x4c874a78db6402f21d,0xc04f6793e63f90ede2,0x3ef8e07dcccc893326,0x936a663c7f503ee90,0xc7cfdd81dbee6cdfdd,0xcbe7d26d40b6279f7e,0x381f7e07331e4fbf03,0x1dbee64795031d8fbe,0x7713efc6389f7cfdd8,0x4d6767bb96cfa3ca81,0xca513efc0e663c1f73,0xaae81971d0f98ace87,0x1d0c753ef403bd557a,0xc040658f0ee03bd950,0x6467bc343e72f079c,0x2dccb1e1a6648de6a0,0xab068192084cfac119,0xd402ca2a0111910b28,0x2325b99d0a4c7333ac,0x46f00a8c9be1a6660,0xe560f89bcc91e4bb78,0xff86ebdcf0bb79a87c,0xb78683ec1eb60fb5f0,0x764712df1119311fb5,0xe186ce896d88cbbc8f,0x41f414a80250d60783,0xb54e1b005dca95005d,0xc98b480b15c5efa01,0x84960f45aa0187d25e,0x7583e760faa3e1b4c7,0x226af442325f6b6f0d,0x4ca65694a8687d45a,0xad461a256cd5d9aa44,0xcfb01092f80bd157a2,0xf8699936016f35008c,0x96e670f0d0facbc59c,0x15008cc89ee515308c,0x59cf86999d66a0165,0xf602325b9943c340c9,0x333e1b6f008de01599,0xbeb805d5c4de660f0d,0xc6c1b0063afafc518e,0xded750d20294805d51,0x51092c4efc0296d932,0x8c589a9a3ec1e107d8,0xed6e1384f37c363122,0xaefbc80a14de91464b,0x84974050350fbdc340,0xa87da522ecb7accd48,0xe2325d996f25f65b59,0x96f25916f0fb8a45d9,0xaca0107ce50094b7d9,0xda5037aa917e558a0f,0x42550687dc5037aa87,0xcf1d0fbca44de796d8,0x8110de77b5f3a46bf6,0x825b1e7]) (by decide+kernel)
def stopd8_22:=stops 40 [0xf9fc7fa020a7a0e0af,0xe0bd10e151ea325517,0x9f545e89f70a8fd1aa,0x2fc32a2dc64b8547e8,0x89f2fc4f8c92fc67aa,0xc4f882dc4fe812fc80,0xc92fc4f9c2fc809f2f,0xc64bc2fc64882dc808,0x831fc649c2fc80c92f,0xce0b7d0a3f901105be,0xd38b7cce0bf68e0bf0,0x4b70c34cb74f618b70,0xc37cb74c218b70c4c,0x2018b70cf0b73018b7,0xa20b719e20b70c70b7,19]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 1331 1008 [0xa15ea9689e053a626a,0x378aa644079e068db,0x3156f5bba9139bc57d,0x7dad8f4435d7759551,0x6502321d40f39808c9,0xede1590e6c00d20064,0xec89a3d4fdd5df5790,0x23ed82c6d2922a2c53,0xb30d20341ac5b38558,0x94c487945f36a30265,0x364a625590f13cd69c,0xaa43cb400e9e5ade05,0xd80265bc1519f850fb,0xc2005fc1011b9e0bfa,0x9e523b0f75461ae23e,0x57ec0232ee40529a1,0x40277e016cf500a3d8,0x41a1f87fc47ed7df12,0x2f65e7844d54026f2b,0xf57115b7d461bdacc2,0xb1b4a48a8b157b2268,0xa6262dcfc21171760,0x15b1206c89301f43dd,0x580cf21d81aec900d0,0x95f380ac8c7a1dbd79,0xd5b9d9d1354af3b807,0xf226b880fc910df9db,0x4731d229c8d790d329,0x5e97844cd7cf0ba9c8,0x82a1252e1bcef3b07d,0x76043e569b2b228c37,0x80c1686edd895afbb7,0xd831c626b980e9ea0c,0x35e407011e9480168,0x9cc3bd18f402003d01,0x8892e677156e711d13,0xc792213f278df01e97,0x3eb478bbc49113136f,0x9811e4a84fe7e7675a,0xb9f88c27f05c4991a1,0x1b4a540b1373b4589,0x427380ae4dbb86b00e,0xb67fbb7605773c80d1,0x27039e6ec0a74473d0,0x3b01e9768b46c1e8cc,0x4240206bc1b7431ea0,0x73f0b91ce900336606,0x34a7bcf0224399e1a0,0xcfceced8137f381e25,0x271ef6f026780e1f3b,0x80faa34084879038d4,0xc922013e43b789a21d,0x23ed92402534b13263,0xd549baa093296adbd9,0xf24835d779e9665544,0x2fef9241aebbce5549,0xead7f5fa8ca5ebc131,0x2d80316d74f7afaed1,0xcb445706dd0af7dd75,0xdab5641754ff2eace4,0x99688ae407c16f004f,0x6e2a44443f1cb988ef,0xf2e6186efbbe1b4b52,0x8eab30fdf9f9d0cc30,0x53dffbfcdc8b3f9b80,0xcdfdff7d8339ea4992,0x7d6f91196c57dff7cd,0x7effbe1873eebda618,0x9ec8926621beffbe98,0xef9bfbfeff1bef9265,0xe4064dd54252ddafbf,0xdac3cff87849eec22f,0xfc88e6fc187e1f888f,0xcddf77c9ca9495333,0x95009349a2277ffd9,0xd0d5a1aa9d27ae84ad,0xa84bc2a9ddf54daeea,0xe830ca0a95150da889,0x835f661ebc59e3cc30,0xf5a7c193cca67dd2d4,0x68aaf5a004aa883530,0x58352f2ad1556d7455,0xdb7b069b06efc05d85,0x2b5854bd81e11455d0,0xd542311d5cdd5fc2ac,0x3c20fc3fb0adec0651,0x4c34c00d30d30f83f6,0x6f13b4ac08fda54047,0x57299ba449752e9101,0x12cea808e9abe7b753,0x432a2a59543674899d,0xd60fc35757d9986425,0xaeaf3ec3299f77b510,0xd749d00db7b061f87e,0xfadbd3e0fc007260fd,0xa2a2a59579cab0952c,0x520d01314f07fb332a,0xaa69e0fcaa8a662739,0xd4487e1f80900d139d,0xbc6f5a98094ea93e0f,0x46f0093009300a0a7a,0xad06b253624c423780,0x8ade279e115f5009e0,0xbd0d7aa11ab5186f07,0x7fcf3f79d515d52e6,0xc6a6e1a71a0e8de29f,0x675487303a7ac2f5ec,0x69a0ce83a3737e0fcb,0xa68a9344807b38a9b8,0xf87fd0f02de9f07fd6,0x1ba1eb8bb267350f61,0x53d61ba1eb5b9bb1d6,0xfe3ef83f2752ea5d27,0x375e761fab3a668f5a,0xd489aebd65e54c7af,0xe6eb0fd7b47af07e4,0x65f3e0fcf67af5a9cc,0xc0ec1f95cc40f68f5d,0x792668f560fc7db07f,0x3453103c49113136fc,0x48f2582799ac5538b5,0xf82c240344d62a4054,0x341aa61b501e784613,0xa0d741a9819775a0d3,0x30de0d85]) (by decide+kernel)
def stopd8_23:=stops 40 [0xa5b90d105b981070e7,0x997105b935105b8810,0x5e5b8bf105b8a3105b,0x5b906820f735e3b903,0xf3082dc866107bb410,0x416ea3c416e4041c39,0x33c4e97e610297e51c,0xfe33c4297e4346797e,0x8689d2fcc1952fd028,0xff4389d2fc4e8852fc,0x817e579951fcca89d2,0xdacbf30a04bfd123f9,0x8fe2bc9a96ea047f30,0x579972dc9ae8d2df45,0x785f8af1465be8f1fc,0xd223fb6d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 1045 1052 [0x56baf7949996faa781,0x21815173ca4d29f3cb,0xd8a502c5a6058f2d30,0x94c88799afdb0316a0,0xccd6079699ad6caf78,0xe1258337a01a7c1f43,0x2703c4bb030173f3d1,0x7d83c24c424b11bc0,0x949d501e04489be1bc,0xce18151028a8ad7b27,0x2599ce243db5c9e5bd,0x2ac18bb0ecf39d3226,0x204b639dcf259812a,0x342a1ac42e2a1484b2,0x3fbcd696f3cb4d0284,0x885e534d10d4a21ae4,0xaa4906baeeb36a8a7a,0xc087f6b31ef32d3029,0x70284372886c5aa67b,0xc148a10d0b5c1fc4a3,0x7510e8a66b10e4b421,0x5a21d14c74cb7d3afa,0x10ecb1e0fe243c8d64,0x4911703f9114e2807f,0x989fc38889ffdf7a29,0xf27f68b5462b8d6027,0x894613fb5f5a604427,0xd418946f42171443c2,0x99687f0fe21d16409b,0xc48791ae0b443a2bae,0x3c24f8310bca406960,0x715ad0d33b8ac436a9,0x43d3a6b30ded7a1a47,0xbd3c2ef3cf2d10c0a6,0xf4b86be0db35c04c6,0xc4f03d1935b114b6b1,0x1e8d8196013c43e2fd,0x74fa79016a7994078,0x5f5b7f56fead3e9e25,0x9688110fcbd51b8141,0x8703ef029c8cfc448,0x5694c0f76488ac8cfd,0x2a3c2f9098787329c8,0x263d7d7ea8e3d7d71,0x7c0262beaed722d202,0xdbb6d1eaef2b6fa848,0x5822e2f0062d6c4402,0xf2dbb6050bc5f17d4b,0xd00980f22d20202443,0xff62251b53466461e1,0x9c4322b444a83c1664,0xa742b8599132322d02,0x9712a32f2e4058bda7,0xafb81809f12ae25597,0x9309c4b44412f547d5,0x718be2f89418be2f88,0xd4cac4b4c0c6ad5f54,0xd54fcbf5090f804c57,0x2221155ab0c3656187,0xab128447810ec12280,0x50242b32d302220955,0xc19969818da5dc2687,0xf2381b3d640981c7f5,0x84a110cb6da8e8e213,0x1e2147e813881b2b20,0x7329c40fa9cc275099,0x8c638daba3aa60da34,0x8cab2a66be06555123,0x7d39819555a30e38f8,0xc4332b65556a2e8cc2,0xaaa25595135f22d029,0xa2aaa007d02b89ccc,0xf098a83cb640d9e2dd,0x8805515f08f878103c,0x6895de569f4f702810,0x329a9f972284b680b8,0x5712acbcb815df7901,0x22116bbef115804f89,0x919ef0b3960312df02,0x4663b9963c348ca01,0xea6ae0602539c4442e,0x202c1b47de781b21c8,0x8638d009b00298029,0x201a005b1ec1a818e3,0xbba9a8888560dbcf0,0x9c0f06d8180b9f9ecf,0x856439b008df007d80,0xa178123c2539c4452d,0x7fa073f81a3cf0dd03,0x2035e223140d79535d,0x8723cf16e473888e56,0xb4589b9f8b887c39cc,0x3888c5228c540b1373,0x3812e41a405c3592a1,0x47032c0710c0cd0427,0x1dcc91e1019203ce74,51]) (by decide+kernel)
def stopd8_24:=stops 37 [0xcbf506f0bf15e2fcb7,0x2fd4197ee447f7222f,0xbd206eda1fa6e5e16e,0x4c87e906990ff206ec,0x93dc8642f48642fc83,0x555a17ed3317e41a1c,0xd8fa2ada16ed06297e,0x12fc8663f27fe41f4d,0x86297e4333933dc837,0x96f99c996e2af316f9,0xc82072ff498fe2acaa,0x71fc629c2bc83732f,0x22f9029a5b903625ba,0x6991ff4b8bfa547f6d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 979 1096 [0x31026455829bb0c8e7,0x4097c73e9e4b239d,0x626e768b1373f1610f,0x86b254271f64518a81,0x8c0268e5cc2209c80b,0xf4a873c5dbb6f0a3,0x10363405621bc1e8c0,0xe800fd0fd63cf0a3,0xe7f11c8ea6ae2380ac,0x47c01e9480a18f2084,0xc01e97c081afd1b6bb,0xf62127b0097d804c4f,0x2b01c8e52a0107b622,0x50a57d35b73c0783c,0xf02d7740285a9dbb64,0x815110345184e073d3,0xe9228df01ef3cb47d,0xd94ad532b5d7f503f8,0xbb6993cf9fcec82d4e,0xb4eddb37e7bbea89bd,0xc84974f9fcf6f1ea65,0xedf3c057d77315e65d,0x405a8c77d461381cf4,0x795cf2aedd8941bb76,0xd48a2aa8869dd5733e,0x15e423a6b3aaf26be4,0x9c0f2aa44040b53aa1,0x19d303caa882faa31,0x3cba98afd9aa80af2,0x7a8afc8057894f9295,0x7e42bdcf32a9abcb04,0x44e7f07fe081ee5545,0x1f316e1a8ad3d86db0,0x682a25090f702d7730,0x421c8e787f0fe25baa,0x4702db15bb79eeaddb,0x15b335309c30f9fcf6,0x1aac80ace67cfc7c71,0x4c55efa989a0a89445,0x6dc0a682a25458db99,0x40050070ff55189144,0x8d51bd347ab5f67ebd,0xbabf7603c5a83f9951,0x1d0089b76a836e8527,0xeea8d9bdf7456dab1f,0x3f99ef54cc97b25f75,0x6acd56aa41adbb21f8,0xe0fe9d261fc3f89966,0xf19436ec1fd3129c87,0x16fc103c4e91112a63,0xd2f91ede45bcf58070,0x36edb475d7b574b323,0xa9405b470f95ed2d68,0xae69576ec4a276ec80,0xa88c0a7d45d4c5df34,0x24e575faf328c6737f,0x2dc097316e1feddb90,0x1f54ffb7d4043cc56c,0x1da833293b74c1d506,0xb5480e6047dd5bb01d,0xffc0cc858f8e4044db,0xd3e0f3950a08700351,0x3e7fff21dbc2321cc0,0x60e1f0db5f07841ed8,0x83e007afd0dd7ad81f,0xd552b0f08847015f06,0x71e05312bc074b5374,0xcf01cd814993c0e9e1,0x741d53fba8f610281f,0xdbb12b5f76ecc75c08,0x3d41a01e57f3b42d0d,0xdbb02bb9e4068a319d,0xbdd11cf12dce2b9c55,0xb4cf3263381cf37204,0x1f57b8785278b7e3c,0xb0bd434cefea0278d8,0x976d685588fc150984,0xe5a3ee830297dd37be,0x1d205379f5e00582e1,0x603a9a14cfd40a07f0,0x72d49143ef4b480a5f,0x6f220fe03a48a37f01,0xbb33c2fb28b368881,0xc89e1a06580c0cc846,0x7ee623b99313d9b080,0x4d809ecf27b305bf7b,0x3283a879e119991266,0x7f3c073600690032]) (by decide+kernel)
def stop_d_8:=((((stopd8_0 ++ (stopd8_1 ++ stopd8_2)) ++ (stopd8_3 ++ (stopd8_4 ++ stopd8_5))) ++ ((stopd8_6 ++ (stopd8_7 ++ stopd8_8)) ++ (stopd8_9 ++ (stopd8_10 ++ stopd8_11)))) ++ (((stopd8_12 ++ (stopd8_13 ++ stopd8_14)) ++ (stopd8_15 ++ (stopd8_16 ++ stopd8_17))) ++ ((stopd8_18 ++ (stopd8_19 ++ stopd8_20)) ++ ((stopd8_21 ++ stopd8_22) ++ (stopd8_23 ++ stopd8_24)))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_0 (LevelN_append stopl8_1 stopl8_2)) (LevelN_append stopl8_3 (LevelN_append stopl8_4 stopl8_5))) (LevelN_append (LevelN_append stopl8_6 (LevelN_append stopl8_7 stopl8_8)) (LevelN_append stopl8_9 (LevelN_append stopl8_10 stopl8_11)))) (LevelN_append (LevelN_append (LevelN_append stopl8_12 (LevelN_append stopl8_13 stopl8_14)) (LevelN_append stopl8_15 (LevelN_append stopl8_16 stopl8_17))) (LevelN_append (LevelN_append stopl8_18 (LevelN_append stopl8_19 stopl8_20)) (LevelN_append (LevelN_append stopl8_21 stopl8_22) (LevelN_append stopl8_23 stopl8_24)))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:997=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 498 498 997 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=997) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 33 [0xedd47f6410bd6488be,0xfe9b1fc878fe43d917,0x64544b71623fb21625,0xf4e8fe3c47f1e2c8bf,0xc7322f87322f47322f,0xd90a2dd90c2fd4322f,0xd9382fca322fe5322f,0xc8322fcc322fd9082d,0x87042fc7222f591c2f,0xd40e2fc7002fc7042f,0x70a2dc70c2fc71a2f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1683 498 [0x2dcc0f1e7ade24ded1,0x8f9ec7df4dedeb00e0,0xcfcdf3f53c8a6c4536,0xc5dfbbf023d2cc8f4b,0x768bbc089bc08ac958,0xd38fa3a7ac782f2d11,0x7e811e96647a599b58,0x62ab3543dc629a114f,0xd505e5a29b4538c505,0x440b4c0b9e7a879103,0xc979fd27ae9d67fae4,0x631af7ed2751e96644,0xeca602bb53fe066206,0x57aa9033e819f40c7,0x63a19215faf98fd94c,0x78196f408f64c57ea4,0xcde0653032ef0226f3,0x4f40f2248d40969812,0x586ab0d67dc4c97667,0xe9bb9ff3fcc8b1e991,0x37ec4f60173fe7fa7a,0xfb45368a718f2e3542,0x6033fcf7c881ea82e7,0xf8f29c63d2cc8b4be5,0x5a81ea634a7efb189f,0x3fc5e3174e7fcff317,0x9fb8c7d8a6819559ff,0x73fe29c530177ac718,0xc05e6b1fbea7bf7de1,0x71f2f75e973ffd4fd4,0xa15317caf1a159ff1a,0xa046464aaa47979af1,0x6f68a6d1af6d12b9f7,0xcddde6e7ae440f5417,0xf9b44ee7e811325bdc,0x44bdc6282bd5cf6d12,0x9ea1e440f5416067e8,0x974c5f17d3e67fa287,0xe23d2d317c8672e633,0xe29c50e7ec5376324b,0xb33ec2fccfa602c954,0x965ab3bebbef0bcb0b,0x6e9617667d85f99f4d,0xba6c2fccfb2cd503,0xf408e10ec2cf5421f2,0x8777811378114da39e,0x340bc87e8e9e81e458,0x3ac4c6d0493cc9a989,0x904d4d103d905f3f3b,0x9224a6c359d68b1be4,0xd4a48929624d29e888,0xa3aa53d12129b25330,0x7a5806a6c93faa7f55,0x89b811b0de08894cd3,0x3d23ea11ef6c453671,0xa3a69416a9b45929a5,0x53741ead10c34d85a3,0xea6903de1664785a13,0x2601c05bf040f3c4f9,0x9a3a8049b125cc9a90,0x381b9622d9b1397500,0x3f70d01589123cf0ba,0x12118093626f0d4d8b,0x55d6362ce06e7ec49b,0xf0dcb118cd88bf9120,0x1599e1091e2aea044d,0x91b3a9116aead1a0d0,0x52e6d1639b45bba811,0x2458da82eded12f9b4,0x9235e166c8d91b2365,0x26cd8b281182c93a9b,0xfb118cfb8b5008de01,0x24c057c785d133c357,0xfff7de4c82cdf0d4c0,0x4a69f7d599fad4dee,0x25097cfceceb7ac6d,0xf36c962013102dfa,0xe6240b480b17094258,0xa253969025f25364e7,0x1314b13253f529e96,0xea52a4bcfd929a0962,0xeceb7ac6d04c7eb501,0xdb24467fa025097cfc,0xb730347ac912580ac,0x2712beb7956f2ac038,0xf592e37b5880ded532,0x7a8336f56e6debacc4,0x1289440f4e6684bb7b,0x582a6eaf558f443625,0x9fad4decbfdf79264b,0x7cbfdf4c67d8da095d,0xcf9be480afd01284b9,0x9f33ee268f44340488,0x592ec480b74c04a754,0xbbea8f9bb97c9cddb5,0xfaff5fd76683635619,0xfce6267514f9fcf319,0xe8c51aa99bbbce79fc,0xf36b502dcdcddb519c,0xbe7f3caa29c4097259,0xdbf6cdc544aebb9b95,0xd3e67ccb534549a201,0xb9754c06e6a02dc0cf,0x914ba8fb67d9f71baa,0x78b9baee530863175d,0x32e52e52f1978c4211,0x755b3f27532e974a5e,0xb3a626b567cbdcb98c,0x563d7e0c72f2fa59b3,0x667dd3aba756f9a0c7,0x74c4d6a233e2e2edb3,0x8ea88cfa59b3b3a7b3,0x7db31d510261397cd9,0xcff040dbb33f9edd77,0x2e03f26b5667cbdb3e,0xa6c2534a5c1ab83502,0x380b7e081e2748a508,0xd8da094c36a60fa2c0,0xa4c364c12f9f9d9d60,0x379de7e7637c9203e,0x4a6c94c824a542e4c6,0x4d939fa5dea809b7c8,0x3f0444a68e8fd2c047,0x4f9eb935726a07b62,0x2df82078913d4a54f4,0xf18a65d14a488b00e0,0xd175a26c08a5a20066,0xa830dfdc62fee417ce,0x29b45a93a4ea85f82d,0x31d66b351896a64984,0x349853ac85df77d342,0x5b981162d3169902f,0x3228bc2129c2e16444,0xbbf81590293e029229,0x53ad50292d5eb525a,0xc0a6023e3e3a817faa,0x949f5463d4647847a3,0xdd401698b7026c0a49,0x5c889418951aa122e,0xb6802d40e7faae8d9e,0xeb06980493088f029d,0x6d182aac1a5834b07,0x7e1a1081e1bcec1bac,0x80d3cf069c68126c12,0x23a6c1e432fe0067fc,0x88fc11034c047682a0,0xd90f1d50369f1b64d,0xe21843136fbd443718,0x6d300da621b10d3b9d,0xda6c6edec6d3636988,0x22c5a67d54d807d578,0x187dd78]) (by decide+kernel)
def stopd9_1:=stops 33 [0x1c80bf1c48bf9438bf,0x1ca8bd1ca8bf2838bd,0x1cf0bf3038bd1c20b7,0x2547f1c254bf1cf0bd,0x3fd61fc7562fd7a8fe,0x97ede47f1c3ccb7412,0x17c74027c658fe3865,0x3e3f8e385f901c5fc0,0xfd128feb07f5888bfd,0x975445b98f1fcc7a22,0x2763f93b445f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 1575 625 [0xc8754275d608475bc2,0x9bc80f2c1a60124824,0xe7c5dd748e7e07a801,0xc04787647ee7fd60d4,0xa646cf01e800d361d4,0x229c582d197f3b18f3,0xb175d022e039b02290,0xee59d4f4753701ec8b,0x7e16c03c29575de890,0x4ebd7cf088f01d3070,0xc04cf2d402c6dc4a6d,0xdb4096a0623a809eff,0x9d527cd3bfd247814e,0x35e775de736c26292d,0x56f130354c4a694f14,0xf4253e4996f0404bb5,0x14c00b1b7129c85c0,0xed54489e177b61bcf8,0x4f3bd5f2d4029a53ce,0xe053b6d025a81826a9,0xf3c35e366f51628d11,0x99912d30a7499b8429,0x966413b9b3cf562aa6,0x82980f4d536a4e8034,0x87aea02dd00a7c73d7,0x4881eae24dd93c7454,0xea9ce7efa22796702,0xa6027fd88910d75de7,0xc94d936f64a6c94c44,0xaf05294d18aa40462b,0x2bb3aa7b9a65e93119,0x3c905444c53dcf9b01,0x9f913cff3e225b9f71,0xf3ee2405ba6c96a4fb,0x6f930057fc84a24554,0x2b755020785ded8688,0x70261a0240e76f694f,0xbd2d807866a94f2b75,0x6bfca2c51223c0a669,0x9b2bd56e723992610a,0xcafd58821859912d92,0x3657ea2078dee7d6e6,0xc755500a7c74d44e7d,0xc30c0a8895e334b80f,0x64a1680164b06254fc,0x636e272de0584bf55a,0xf4255113d494a96a01,0x29db680ce5540a694,0xbfd463a39a5240558f,0xadf38e9fe751fb1c6b,0xa85366af30b0cc0852,0xe7ed45354d29f6b99d,0x5e495ce91e69aa4a4a,0xad78d816f07bdb42b,0xa178c5eb31bbdde991,0x71a610890b54c67eb9,0xcf279a1a910c5445ba,0x8250c7ec9b112fcd40,0xc74caa99550c989a33,0xab5469836aeca894c0,0x58db89866b5482601,0x8312aae6227f6625ac,0x51207814a58b400b25,0xb71f1d40a694f3695,0x6cc5b325d5b2c7814c,0xdeefc80db548cfb4c9,0x335f34a486a818ec65,0xc7ecb6cc06daaf730,0x540c7ec93cd9b6ab25,0x1305d529331e4c80db,0x9bcdfc94c5dc4c3750,0x551f244386a99c15e4,0x364886baef39b64b07,0x34a5807016fc1e1273,0x84f43b5799b24c6667,0x7553b34c6f511240d6,0xc049bcc44886baef38,0x36f649fb64d7b1139e,0x94d33aa404cebc94d9,0xeaa7e7c93134af052,0x4f12043cbc01736c96,0x43b89421f20253005c,0x9dee7d294c0874eaa8,0xdf2600b73e4248e7d,0x531f73311242550071,0xeaaf814a7408868877,0x787872120739fb4a79,0x1cfb0bf73ec7814c00,0x3d954d85f2c2feb0b8,0xd29236ac43bbdde2e8,0x301ecac4cc21a59dec,0x3d95103d0fcf802ef7,0xc2e0040dba4017359b,0x503785d07b2a043f3e,0x2d53c0e6d9225ad135,0x92c1d551cd37731124,0x61283311244ebbce6d,0x6a4263db27fda52473,0x64b5b56b6a9ed29e6f,0xa9c4d589aa604448fb,0x3855373789ea9689e,0xd29252adad4ddb3aa6,0x5acbce967573b19e5c,0xd5e670736d6b13301c,0x36716ac9699a5d66da,0x38b5366cf6696d6a87,0x38f56deadbd4ddb5ab,0x54440a952f1288ead3,0x14bf36a490ef796860,0xd7f028de45640a2d9a,0x6a4b526050bbae91cf,0x3c097b02dc76b52d59,0xd0859d07f01d2451b3,0x59d17675301d488175,0x47d4c07a0396752cea,0x99b81b36ea63e5e23a,0x3a6f21dc8012f9b014,0x97b001e1d807912a0,0xbaa5321d643a81153c,0x648bb25de024de025e,0x380b7e0b78963c179,0x455ebaf5209e19884c,0x173cf3c3580a694a10,0x6314c8b8e645c5ae78,0xeca6041553fe066206,0x3682eac9033ed250c7,0x918e8648832be63f65,0xe6f032c9023d9320ca,0xea802d316e65de024d,0x408c16e65bc481e454,0x534a79f0a889ea0139,0x273cb740c1e79e1ac0,0x28d54627fca31cd440,0x253e886c4a29b3e356,0x367caac9aa4d5253ed,0x7ac908f9d78d816f05,0x16e604c4d6b9a1721,0x26fe4811e4d6a43e75,0xedec94d925ed92fed9,0x305f044f13a4444c82,0x3da53ce25600f8cc42,0x781d3cf3c3405fe824,0x86299178cc88017de,0x2ff617e5fe9b38b562,0x74d9c6a80100dcb0bb,0xcc080f74802ecbfc01,0xa21d8722a843e40174]) (by decide+kernel)
def stopd9_2:=stops 31 [0xc11117a11117eacc7f,0xe31117ea1117e11117,0xe81117f29117e29116,0xe89e17e21116e89517,0xfc8f8fe88e17e41117,0xbf6fe3f8c71fc63842,0x217ff8216ef87f7c10,0x85fa0b1fc538fe29c,0x85f84345fa8085f80,0x245fca085f8a085b8c,4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 1617 710 [0x809378094d939e4811,0x2f21dbc481e4588777,0xf88494912524115756,0xb435292264caf50136,0xe7e7675898da094c9a,0x58df24826a68a5320b,0x4f44449125301aceb4,0xde0b06a524494b1269,0x623fec0894f54e31b0,0x98114c34c34a4c8bfb,0x635e8b782d31a86986,0xa94f0b323c2d33a9ba,0x2dcc0f1e7ade24a5af,0xf5028a2aa9441300e0,0x8425486b019bea0548,0x1149562e2d73c081e7,0x7f008ff88518914624,0x3ac4845bc363122689,0x2b6f0b0166f86f3b1,0x299f1b0231dd5a341a,0x80bb7b473db44866d1,0xf82e1b7226e3c1b122,0x237885189146241182,0x23a6786b3ec3b32540,0x56780f4012603b8784,0xcf55013dfecaa7988,0x96a01636a240f3c358,0x1636a2602af9b549e7,0x82a30ac86aff002980,0x70f0d6032dd404cf15,0x896f5dec9324eaf9e0,0x7b277db248e6c92b98,0x6fd81e24dd9262f15b,0xbc161221aebb12aa8a,0x6f92a0642e7d88c5ea,0xaf50126f803cfc8688,0x7ea94f0387840fe03c,0x2d4961dafe051beca6,0x2054a6f705a9b525ab,0xa48a37c070f2d202a2,0xa2ecee59d4b3a0fe03,0xe078175d0859d4b3,0xc07982a03a6fb02cfa,0xdd03c79b7531ebec1f,0xff5091eb6f81ef7ff7,0xe3725e5bd176f5dee,0xd4c373ea9b491560d3,0xb1a71f4975c3d4fd10,0x9eb574b324caf4b74a,0xfea138d6df0f7efa9b,0x44b3825e5bd4dbd4f5,0x8d061c43d861d061a7,0x2f20d4c30a6d3a5783,0xa9ea727bbfc5e67ac,0x3bd449701d58301d40,0x2d530a7501d603a99,0xdd589f4e5a644b816b,0x31ca6067daaf7a5913,0x63f653027cac7b503,0xca604fb54819f40cfa,0xa6489faad8e865cc7e,0x31c4ca6063af155e2a,0x109540c81ed1f5f7d3,0x4b378194c0cbbddfe8,0xcb792fb298109d7b2e,0x90cfdf4a0afbe992ec,0x6ffa05be67a43333dc,0x1c53325ebedea6dea7,0x187bf5167deb145d86,0xd4c3a74dadfe0dd86,0x7ccb7d0f77feff4fd2,0x897afebe9d3a6ef5fd,0xfebfd6f91ea707a5ed,0x1f4b32df125ebed4fa,0xcabafa98e29cb754e3,0xc0b7d38cbd9bc7eaec,0x9bfbef3ff5d7cdf5f4,0x96fb7aefddfa7ea634,0xebfaf8bc62e9ebfaf9,0x4fdf4bd9fbf7d3203a,0xff4bd7fd4fd4c0b7e3,0x1ebafebf1a7afebfd6,0x7adf637d03d4cb7c48,0x6f536f4c66dea8cc4f,0xd2b5a56bd48d4c976f,0x6bf5434c34fd71981e,0x53f7d7298af7a41a98,0x2d83a9bb03523d4c0f,0xea7f36f57e627ace99,0x6067e87afec1ff50ab,0xc2ac1d3d3a7ebece09,0x97861812f0d5d5d36a,0x5e67aaf57b9ea624be,0x8be9f4bfab2aa9ecbe,0x698be7b3757e6ea62f,0xdfd75df7097656b5e9,0x17697802e9815cd4dc,0xabaab3bebbef43cbc0,0xdba585da5ec2fd2f4d,0x40174d85fa5ed5dd40,0x9ff7dc21d8af2a843e,0xfd4266a9bf7a9e48f7,0x55834c34f8988777bb,0x87e9a6ba7a643a6d34,0x1f44d4a865fd629c7c,0xcd08c6cb3c879859c6,0xefb279c7f1fbbeef9a,0xbd14d340b8fe3f3f61,0x8d6358c487c2a007ef,0x30226b558179fb4536,0x6e01b1f891e7caa645,0x3de3f4c8dc930226e4,0xb323c2e3f378fda20,0xac1b5cdb67c1e72a17,0x801d27560fd60d2c1f,0x83339b07665400ea4a,0x7bc4c2fef0abde06e5,0x11cc0c626126612641,0xd54e316f11d360f3f8,0x8dbed110808a4c89b,0xd3005e7ed14da360d4,0x6efaaee61b45aa5802,0x9c21cff9fd666845ee,0x2354c0b084ae619ece,0x429b45a985f5524533,0x2c8880b7e0a16a6498,0x60fd60e8eab07eb07c,0xdd5f671f07473ca849,0xcb0687360cbf861a0f,0xb069b01b47d0093b0d,0x86198fed57d9be1b9f,0x37576093609350a33a,0xc6facda9964d6c4757,0x9661d6cef679b30da2,0xafcea7ad4f5879cece,0xd2b53d6a7a9ecc34d9,0x1b2cfa9bc63d64d4c7,0x6c4388710e26e2c6e3,0x9b4c933646d324cd88,0x31fcad5f537ab6bc4f,0x8019bc00e566c1e502,0xd2c1a92f1717e0ed9a,0x49b852f9799e1a64b,0x7d2f309320bd62e97b,0x8476168fe23a600698,0x36890114991e7d38c5,0x47b72a046df0229b45,0xd99f4cc368bae902c0,0x56266846867733c879,0x9175d605992fba2b74,0x4da2cea649ba01b9fe,0x3f0be97b4407b892f,14]) (by decide+kernel)
def stopd9_3:=stops 33 [0x8a8bd2810bd2810bf,0x3010bf0820b708e0bf,0x2010bf08f0bd3010bd,0x5c00bf0068be0870bf,0x62fd70fab87f5c00bd,0xf2c3e961fc0162f401,0x22cb70030bb0030b,0xd2e8fe2947f14a00bf,0xd4002f94002ed4002f,0xd0002fe5002fc00a2d,0x2a2fca002f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 2044 764 [0x63553efa9fad407bc9,0x625f3f3b3adeb1b412,0xb10098a4aa83232889,0xd0489e906baef39b64,0xdf5296f434f2a53dbf,0x39f98902d302a4b4a7,0x512cb4812f921a8159,0x5e2f499fac9e96a243,0xd50a1a9943522a79ec,0xfa18717d0c20a06ff0,0x6725178bc3242f4b47,0xdfe1ab16294c435528,0xd30a1a2951e19f940,0xff91fdbfdbde5aaa8f,0x54786ae547a3f93ca,0x86b2565aaaafd5f86b,0x5dff7bcb5548dfe6cd,0xa1ad150f77ffbec58f,0x300291ecb9553d0d6c,0x8bab10bc5e192964f4,0x11ee1a69491e1a0159,0x4b318baf4be47b3175,0xd9314b1324caafa94f,0xbcfd921ae1504805bf,0xc6d04c7eb501ea52a4,0x4c54a6097cfceceb7a,0x906baef39b64b15506,0x7016e6044f52943de4,0x18734d7da3ab475580,0xc9728eafa051d5a2aa,0xcade860256f4b6627a,0x3952d73825dbdbd0c5,0x38a1c1750c33428619,0x6ba503d0d3ca910d0d,0x50d7ca1af160ba91e8,0x22fad407bc9325c17,0x3ecffbe992f6368243,0xb258aa83282889625b,0x29f7d10d01314f4bcd,0x1ae9529e9fea227df5,0x80ad2f00244b01267a,0x6e1b1140486c25aa0d,0xefd3b9fac9b25d8901,0xc65125e1849409feb5,0x143292f4b67c364286,0x27fa867450cd4a197,0xc529886ca5e9786825,0x662f4bfa7faf371597,0x5486ae5486ce5cfc3,0xdc9febcdc54369286d,0xdf62c7a04bd06e2bd2,0x3de7c4f65ec7a1b517,0xac419b14832a2f7b9c,0x7a80f7e9786845661e,0xaba598c3d7a5f4bd98,0xaefa9266ed9f426aed,0xfd7f0c28a84f950c0c,0x99d7a1b59437664beb,0xda50db0aef390eb393,0x484d5d99125436e286,0x50cecb541959697e6d,0x10dbcbd2f0d0ca04f9,0xb916341d06e250dc0b,0xae892a1ba143732861,0x9786bc569f2ad4c2fa,0xd579506ae557a68a84,0x819f86ea5e97996a6b,0xb47543762813e5405b,0x224a86ea597cbdc9f2,0xd7721bb9421f7d75d9,0xba1862efbe8422f7ed,0xe86f054a3d1e4ec421,0x9933d5b3ff7d47a3d2,0x67674c85ab2f0dd4ae,0x3d63a7e0c6cecfa115,0xd2fa26b44d430b2a13,0x3216a892f17170c3ca,0x8658575766cea11567,0xf0d10a04cf50cf0a10,0x9eaceb23c21e85abd2,0x2abc3602bae86be569,0xb2f97f040dbf4bc366,0xb45c07e85aad2f0dd4,0xad112a48e4c8f79937,0x608f64c8d98fd90de4,0xfa1bd16310deca1bd1,0x44dc62851150df0b18,0xe3e22d44782f9da2eb,0x84638c37e2d06fa5a8,0x69ffbff0e00b10dfca,0x5bff7fe1c11421c09,0xe0ca84638f359a8e33,0x21c2169ffbff77ddf0,0x70c5205bff7fe1c294,0x202dcc08b161c39458,0x63177e1bd9408f0b22,0x8871258c50a22a1c41,0x7165905bff68871456,0x118c37e286fa58f488,0x871c50e34affc38c28,0x8163e88b0e3cbc2dff,0x318f0b323c2dffc61c,0x2d547d013188640501,0x4817ceebb13602437c,0x22a4243922b243912a,0x564bff7fe1c99529ea,0x933a55244a35648728,0xf7feef4a7a88a909f5,0x51aa40946bc91764bf,0x5807016fc11121ca96,0x20b10e58b10c80a94c,0xe60b10e5ca051150e,0xc90e48a9bf9f0b7ff1,0x39a2a5ff873256a22a,0x88a9b361cd97a51aa4,0xd5ff873a50e70affda,0xbd163d28d4ca22bd28,0xcf1638d88d115a22a1,0xbbe1cf9508c71e4b21,0x9074250e80b4fd3eef,0x437a2e02e9fa7c3a22,0x32c6243bf621221bd9,0x74174fb443a42b443a,0xa62873c58e3d221d29,0x875054231c61d39483,0x5943aa2d3f4f875258,0xa260ba7e9f0eb0a41d,0x1664785d3f1875a58f,0x1f4688ad1150decb1e,0x75c50231874e50e98b,0x174f876050ebcb4f8,0x8876458c5077e1d895,0x3b42a82e9f68876656,0x3c2e9f8c3b52c6de44,0xd4b7bd16f52def0b32,0xbb7aef77fa83bfb7db,0x1f7d8c4adab12f2de8,0x362510ed8acefd8a25,0xfc3b82b7a1db97df44,0x77456f43b92c3fea0e,0xecb4ff3bf325d3ede8,0x9663bfe974f877850e,0x4fd0edcbec7d2b6b1e,0xffa1df17d0ef4a03bf,0xe1d89621df9405d2b4,0xa7e21e09621e014077,0x3c3287845a7f9dff0b,0xcf2e9531dff2e95a7c,0x6443c52b461e215a3e,0xe8e5817968c3c62b46,0x43b129744388286f85,0x43c72b44bf8113fe04,0x5a3d221e417320bcb4,0x9079450231c6441e49,0xe595a312223df34fa7,0xe3c2cc8982e3cab461,0xa81443c8286efbbe7f,0x448f3c171e5430f30,0x3de3ca9079c520f34a,0x323bea479dff0b2220,0x9143a32f4438929b22,0x7b443cf2b44bfc621d,0xf44b1b910f40b20bb,0xd4287a65582b187a45,0xac61ea963e16b0543,0x85e8871457488982d6,0x48a878e58c43b32874,0x9058194221e7963142,0xd628118f398c8f22d9,0xc2165c3d72ebfec7c3,0xc2c3d82ebf0e88b2e1,0xbce638c0c7e3ec7fa3,0x88642575d8c82f88f0,0xe1ec940922a1e39739,0xf68bc2fb2d8fb0bf63,0x5c3db2b4915677390,0x8fb4915036e9005fd0,0x455087cb0bb63ec2fd,0xbd10f70a9223843b12,0x44de0451f8c43dd2f,0xa2cee731b791621dde,0x888f90ed1436e1ef15,0x18b061df94ba21cb16,0xd3d58c5098aa1ef973,0xc8910c88a1b5302ccc,0xc058c5098aad187905,0x683e128192431ccc87,0xf2140887c650321f11,0x11331d0c911331fb21,0xf29588f64c8902d0c9,0x852443c82f910f98a1,0x86e483e82907ce5688,0x65a8f0b222047b5ec9,0xe41721da143a52d071,0x31543ea2e43e92e721,0x4098aae63f643d0281,0xc993155cf31fb21f59,0x6c88c8ef911982ad1e,0x8878050ed8bd10e5ca,0x82eded10f64ad13ff1,0x87da50fb0ae443e02c,0x87e0598ea1f7943ee2,0xf22cc75e1731d43f12,0x5d22260b98ea1f9943,0xda20061e094ba21cc1,0xc82fb2663f49d4089b,0x408d3f3900decc916c,0x4b50c3f529763e1fa1,0x4407b87ec520c70a19,0xc4785e731879c898fb,0x68e75ab47168da9c17,0xfbd1872254f47eb469,0xa8ad5158c0946a447e,0x198f7572d187b4568e,0xc71a8d07f05a0fdcad,0x587d850251a8118851,0xfc604a35223ce78d01,0xeeae5a30fe4ad1bbee,0x650251a81187f45a31,0x85ce7a51a88f7e087f,0xb573dd53251a91187f,0x873c5aa4a437d2d7b1,0xc87925c876e5f43a62,0xa849750ff8b90ff4b9,0xd6ad998e664d9b0f44,0x4944c864850c8cb455,0x2ea1ff940cdffbfe1e,0x7f45ec7001e1f69409,0x6440028125d638c4c8,0x532449756c7432e63f,0x331c4c88025031c58b,0x10ad9100ca2011739,0xbf90222a91968e2d91,0xc7c7c0c880a5032efb,0x5541c91521bf168898,0x2291115402f7d0e9ca,0x44663999a22b44543d,0x155884c864a5222aaa,0x18a663800f0fb8ad1,0x23dfb220394088ab91,0xcc7d32]) (by decide+kernel)
def stopd9_4:=stops 32 [0x3000bf0020b700e0bf,0x70bf2000bf00f0bf,0x5030be5030bf5068bb,0x5048bf94a0bf5028b7,0x664bf50e0bf5080bf,0x668fea06697e6647f5,0x43c2fcc282fd4082dc,0x1ca68bf2723fa8d1fd,0xc9b8fe4dcd17e3947f,0xf2063f9791fce59a2d,0x1b05fd8689]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 1552 1032 [0x47168d2d1dbed1a5a3,0x67151236cc63d19bf,0xf46d4668d5cb469b46,0x819cd488e967ef4694,0x99a3572d1bad19b371,0x39a811a9ce8e4ad56b,0xf6046da3540566f303,0xa04665bc14c0ce6b94,0xda3d4cceaa268f5b26,0xf888ef9ba0ef9bf3bf,0xa4857d8e7f25ab171d,0xf73679f34c7e66923e,0x4fe9fcffc2ce2e75b3,0x553fa7f639c5a66e73,0x35799d158b7558997d,0x1859c5cc96ac5266a3,0xdffb299f13d3fc4de7,0xffafcaa7f374fe9ee3,0xd7b2ed465fd54fe6e9,0x73f7467a73aa4a492a,0xc0cd0deea8fc5ce9f6,0x15a8a7f7fde663e6cd,0xa99bcba53f7fde9492,0xd53beb4e0d6a5ccc86,0x1bfd64e74f6a5f9d1d,0xdedfd6a29c40974f98,0xe0ea25713a66f2ff7f,0xec7ccb40ca7d8fdfb6,0x6a02df398eb398ea93,0x8a4c9ea3ef1fc7e8e1,0x8843efdcc88dc218c4,0xc64d989209524ca251,0x1b35538d30e729e53c,0x8a571f9f72eefbbe9a,0x21246a928ea1226c99,0x1cc8d9ea017bef9cc8,0x8cc52a663fd4d7a9ad,0xbc4d9223eea44e7548,0xdb3d440984ed336d9e,0x101eed8fcfb6c7ca66,0x1b571399b3d7b14a90,0x8cea889ad12b5a8beb,0xab9b59e71e7ab3e19f,0x7d34335febfd0cd0e6,0x6264fbad55b331d1f4,0x819131f69981cdd6de,0x5cc0e72bd9579818e9,0x8ed8fa98e98194c0c9,0x19739eabbf9139eab9,0xc898f8bb46663ee638,0x40cc71e731c6d968c0,0xd1b644bcea06391b6d,0x488f367b73e8c8cabb,0x2fd1f6b5ed6b181b6d,0xfda8432e65e751322e,0x1984edb3036dac6264,0x73de725b3036dae73d,0x4cdb6b1c7467af3ab6,0x1cb791f26be4d508f6,0x64c8d98fd94da22549,0x59e74340cb01c62a17,0x869994c30d0deebd9c,0x8b847332607065a367,0xcc7ec91be5739c79e7,0xbed5cf31fb2981be55,0x3cf36a99137495ec99,0xf0cbd8718cdce31e21,0xd869f0443621c4bd9f,0xb8c405bf04d928950c,0x7869eb4c3b7ebe87f6,0xb39503132206e5495b,0xbd00e0ca61b9923cf0,0x8b899378018b819379,0x48b08ec2c0f11c0c8b,0xa6a0451fcc50c91304,0x8e7360b011fd1a811e,0x22e8194fb201b97239,0x1686488c19205f6530,0x3ea2f084a90bb26448,0x96a01f52a057595029,0x546989ab8b4ccb79e7,0x51c62554cd4b780a68,0x85c5a6678f3cb40081,0xd521b3552653784255,0xb50f3c0b798e807d5a,0xb7aec57bd4d77f6f78,0xd965fdb6cd562aaa79,0xa86cd54d3640f4434f,0xca92f2de8bb7aef77f,0xa591b35405b981a3d6,0x68425406f01f54a70b,0x9564f1699e78103285,0x8bb09f52d9113164f3,0x4b3422a024c9fab964,0xf64435d7726d92c555,0x5530c3601c05bf6784,0xa59f179eb57aea81eb,0xff0ebd879eea5e73f3,0x9af7a8434fd87aebd9,0xb5e7bcfe05bc14d7b4,0xadbe93d69d5bf5f43f,0xf12a867485540a72a9,0x79e044340a88811291,0xa44ca6050b81937a9e,0x81909cb78207968194,0xa017655009322433e9,0x979e109990d02df6a,0x7ec0eaabd9e2e0dd3c,0x93f607555431d1f033,0xf913aaaf18e9033e81,0x8be72c2f443b9d555d,0x54c8b8be722e2f9c8b,0x17575d83aac4391695,0x43e4017af605a55eca,0xdbe40172f6d695440f,0x24caf7a9c8a90f8640,0xf22256554c5b993605,0x73fd5746cf02e444a,0x47d013101318b9e5a8,0x24817975d89b0129d5,0x9bc84f67d1129b09cf,0x2b4ab245d939cbbc04,0x114d011601c05b9812,0xb7329d501ba54ccf50,0xc14e444af232c01698,0xb1e07bcb500e7faae8,0x558aaa25113d8c52de,0x69b207a21b128a6dbb,0xf45dbd77bbfd4377aa,0x30247a9a1eb6549796,0xa26c48f4b2378a80b7,0x16e67a3af4750327ed,0x8952472a46d3a802d3,0xec7b2646cc7ece7f68,0xbf653030aaf6511aba,0x6175103c2f3c2f9cb0,0x99036e9e17ec802e9b,0xad14891a21d0c32a87,0x4cc8777811379bc8cf,0x74da2253791b5aa00b,0xeda37ec48982e8ca1b,0xaa653dc6206df5232f,0xd112a48e548e675cce,0x5e6ac7b2646cc7eca6,0xc530371aa79cc515ac,0x606eb54f394f85e629,0xf67b7aa8b3717937ca,0xbca79337aaf63]) (by decide+kernel)
def stopd9_5:=stops 30 [0x1868be1868bb1868bf,0x4068bf9468bf1468b7,0x3068bf1068b77068bf,0x630bf1847cbf34f0bf,0x617e310497e66c7f33,0x1fc4d8c2fc598fe2cc,0xb741a3f8c41a5f89b,0xbf1848bf9430bf143,0xbf18a8bf2830bf403,0xbf3030bf1820b718e,0x18f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 1657 1107 [0x109a25f3123d334e31,0xdfb16e64bfc6247515,0x32ea5faa1b57175005,0x4521a86d4c0b332c45,0x639994e3143a9ae722,0x888f7eca6045303248,0xcd38c7b26448168644,0xc1790d340b3903c8f2,0xb22203df249926045b,0xa7551f799e59a79cf0,0x81d954cc7ecf765568,0xab47b267675b31fb29,0xfd58c4f66d136247b8,0x6573005dbda26f368f,0xfb523267f22377d401,0x891305f6be16604c8c,0x9fcea044ded1109a2e,0x1c016533005e3f8fa9,0xda2004037b2e472a46,0xf708543a8610a65d94,0xf36a68dc17447bcc80,0x1dcc80ac502bbfd94a,0x98ba8151a9606395cf,0xe7f02a345a0044a242,0x9a3599b5681e3cb500,0x31ca678ee64d8149b2,0x9689e062d49b573950,0x2d432c79680112afdc,0x558899fd3cfe9b67f9,0x739d7b49a4d7b4ef9d,0x6773a3f9ebb7d00c05,0x5b3d6aa7336d6ab6fd,0x8819fd3cff9fc4d6aa,0x7475d629856aa2e67f,0xeb8afb8b7baf7bedd6,0x5466b75ed7d6981e27,0xa49948f302920563f,0x29489937819170326c,0x54381697cc0b53a13,0x544408955ec0a4c2a,0x42065cb70f3c0d96a6,0x54aab0625d9f58298,0xdcfe00620053087b2a,0xaf30038fe7225b7502,0x99fb2a004de607d002,0x4caa0044b6ea673fbb,0x3cf0201a0044c79019,0xd71ac60126c1a5831,0xe5834d832fe0067fc0,0xc1a6606247e8049c86,0x8f42e8ec28f447d96a,0xbd0092c43ec42711cc,0xa1e1bcec4eb0454548,0x9b05162ce051978410,0x9b5404d86f05c372c4,0x962aa2a6be2d404c52,0x784a6c910d75de736c,0x5922ec9cb09f593d0d,0xac1b00e02dcc091555,0xcddc0e09ac60126c1f,0x5540474c04747d1fe0,0x8374c0c48d3624985d,0x23d0ba3a0821d11f9d,0x20f6017a212589c473,0xc3406c2b126c115d52,0xc45fc890f5eb1b165b,0xe851f04633f0dcb126,0xd4b7a02c95bdb0de07,0xdfea1ec57e4ab7a913,0x84aaa4bcb7a2edebbd,0xa989ec550e645855bd,0xd64f53ef44353201b0,0x7a580d853701b0bded,0xdd2ef61b67a599eed,0x9ffe5a54aeac6dec9d,0x66ef51322e2e1808f9,0x1fff9439b64aeac7c4,0xf23e186023e1ab5698,0xe5c8fa607ffc79c806,0x1ee9ab917fbb64aea,0x398e3011f8f91f6fff,0x773ffcbfa627fff5df,0xa8d575d942b06f75e4,0x47c0174c4fffce4b8a,0xfd9dce53e8747c0176,0xba4017f585f91f4dbf,0x5d91f617e47dbffc0d,0x3b9ffeef1736843e58,0xd47d40d38d4233384,0x11f91f1717403e8cdf,0x6176cb88e64787859d,0xcccfeb8f8b8bfac2e9,0xa6d9fd583ce63e2621,0x6dd36d02acee724643,0xce61985ffc876d06a8,0xc8d866c9aea8603016,0xdcfb01dca03b95a3de,0xdea03b9407728fb0d7,0x31e2c0bfa644c7fccc,0x10d8871619c636b30e,0x772f1a03b949324c93,0x71808ccf6a03b94dc0,0x1cc47fb2a23e2e2ee0,0x9e5e7848fa3e6079d1,0xc474c3c801c7b0e302,0x9a29b448cb08ec2d1f,0x44ff81147d1f6cb44,0x9b5a879c902c0472fe,0xb311f622573274374,0x23af9c806e648e734,0x617d4fe6780f7e47d3,0x2c5e0558bd10b85991,0x848fd008fe6014589,0x126c493380dcb16fb3,0xe011ff3fe047a1042e,0x7a1011a86e5893622f,0xda9b7afb1c6d4e1a64,0x6b94f3931ab9f49298,0x65488cc7332673b523,0x19889931eb955ea451,0x900d001f5edb9dab10,0xbe63f653039dac7189,0x63f935f26aa648e7a,0x3301129562331c4ca6,0x194c0c97f008ff9ff0,0x59e2826a017b21a8f8,0xa16782d7ebfc340cb0,0xc0912b46968ccc7733,0x1e8d2661f47eb46968,0x469b46078551236ca7,0xef4694f46d467175cb,0xd1bad181e1d448cee7,0x4217f9811f119c5d72,0xe49b201a02bef7de1d,0xc4a991996f05303c3a,0xe217f3760bff719533,0xa180c05d9986e17f3f,0xef997533abe9243497,0x865f339980e0501c0a,0x19a1d4070280e05299,0x7073d998665d4ceaf1,0x886dfb0c0702bacdf6,0x5e34070292645ec9fd,0x3519a35407029b80e0,0x86b8f99b5a7fa5d5e9,0x494b0ce8dc88c47ccf,0xa9119ce55337a7a524,0xe6d469569eb3548a3b,0xde202b319f7cd50862,0xfaaa050069b9146888,0xf91f32d0325c8fdfb6,0xba80b7ce63ace63aa4,0x26c5eb141d0d78da3e,0xfc028c9b32126c5eb1,0xc7cdf0d47c88bf8047,0xc2087c34447c5c5dc2,0x28340a7985953]) (by decide+kernel)
def stopd9_6:=stops 34 [0xe204771870bf2030bf,0xe80516e28916f28516,0xe29c16e29516e50516,0xe40516e29e16e60516,0xf29017f28915e28e16,0xf29c17f29517f28a17,0xcab8ff28ab97f28416,0xa1065f97b1fe517b2f,0x2d47f942d4bf1063fc,0xd922fc718fe38c917e,0x723f8b9245f8fb1fc7,0xa848bf1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 1693 729 [0xcb2e44792dbea4e36a,0xc7c4a82a19321eae43,0xb2e433b2d55b331f1f,0x3224494087aa0643c,0x268a043d5331c30331,0xca98e254940c90191,0xdcc7032e43d52ff90f,0x2d1b65a3033168cc47,0x21bca8198e3ce638db,0xb1b05a36c8909540c7,0xb8bf460379512311e8,0xcf0a10eb9909544c8,0xac48a280de5739023,0x8936566f2a205a12a8,0xaf19e84aad91294b9c,0xe2867a54efcd313212,0x58885a58f4ad58c433,0xbfaa2758895458890a,0xaa44ac2a44ab2b3bf9,0x57179bfaa44ad2a513,0x25815289d522579522,0xb228962544ebcdfd52,0xa29131bcc6fea89d44,0xf8710e3c427937544a,0x443b91dc0340b7c787,0x34d9063c50cd862599,0xf28625a944b42f0ffe,0x25b944b62890650c42,0x8906f616faf0be5bea,0x8897256889705689b6,0x12280b9bab18897456,0xe25d97a36f92324ed5,0xf305f0ff436e25e14e,0x512f8a25e97a83ab77,0x4a254507512aca6507,0x10fb0bc47eca2425f9,0xa260144344bb290482,0x4521304a1b7931b98e,0x865366cc5f6b6f0898,0xf13fc1366c4c02909,0xcfcae786d9262fb5e,0xb89b1218bafd787da5,0xd5d6773beb1310a01,0xb98eb61b130ca6cdf3,0x262958ddbcdf43fb59,0x4c62b0d536030d5e36,0x16226395a63a88c354,0x484c929448498ea264,0x1ba0ea26014a241751,0x30a265944ca2ebb793,0xf1fe267175899a5213,0x4ac29135015317ba8f,0x8680522dd9915131d4,0x44bc296b2d7ebc3ee2,0xfe0899e5e362601443,0x4d02b06cc5eebdaf89,0x344ac6e83a806e2c6c,0xb786d9263835b7b1b1,0x4ee770890e50843ef2,0x986c4cf2886f9c1a8,0xd04ae786d9263835e,0x4df0ff1220a1087e05,0xf886f9a7a89a4500dc,0x21134cbc3fd4363fc7,0xff96e26a9403626a14,0x62b4bb591a7a9b1fe3,0x5289092ed44d72c44d,0x4526b7c4831e2909b0,0xa2844cd2909b250898,0xd29131bcc5faac6c4d,0x84522db991512ed44a,0x806f0ff20843f1286,0xbc1e27edec6c7f8ffe,0x57f12c4a10b1bcc5fa,0xaf43c4dc289b65affe,0x7ebc3f2286865084aa,0xebe226e9787f89125d,0x44df289bc58ebc42f2,0xd79bd789c05403cd65,0xe12f0ffe5b9b0899a5,0x9c251fe3ffa1e05bc4,0x2eb883e64cb591aca8,0x8a0fc758906507c4e2,0xe2719759b07cdeb130,0x3798f8d6bf89c25e1f,0x254d68996a25914216,0x8a2ebd61f994344284,0xc4d32881e7c6bc3fc4,0xfc4e12b0ffe7c6ac3f,0xfc89bcdfc44c7c6ac3,0xf71390ad16749d2021,0x2b7f6fc0f0bc8768a0,0xb7f37540237b131de8,0x72958bd621762f588c,0x146053d0f09b2a1a2,0x294076035fba9be1b4,0x3b9dd9d6203310321a,0x44f1d13221b9cf3ad9,0x39cba3b0644e62bae6,0x1e1e1c4c8b8b8991,0xe6f0330149e0389d05,0x4de0645c0ccdd5008d,0x78689d2521322e2e26,0xcc05e648f0b3616724,0x83ac403b175899d80d,0x713a8acea59d176753,0x75a3f9dcefce80adc0,0xb2bb1b9e3b9501f39e,0xd9e0389d857680744e,0xdd5378137544ed2861,0xf8622f9430fd0bc5e4,0x749d00d02de272179b,0xbcdff8d497a1a43f44,0x14310dca189de513b8,0xf982a89e2513c0a242,0x3c27182a89c856fedf,0x71511d2275d7084172,0xb99e03a58766ea9173,0xe279940213c8b23a20,0xdee8cfbd49733f6780,0x59b8ab108c0520fd4a,0xf42b7b9525f33e2599,0x598cfbbddfea0dc544,0xf33ecdc54027f99ff2,0x9d7489d75c2701fa5,0x1dd0841723c37d51d5,0x3d00427a950750874,0x62b27222629117fd9e,0x40498905405fec244f,0xf36c962aa0fd8a1a31,0x9895febfe04806f2f,0xabecf63fc4c0380b7e,0x4b42b4d7560d5ab0d5,0x489d7443739e17ec7c,0xee2b4d75e749d749d7,0x13d4a00b89e45005c4,0x643b65017126baa0f7,0x26baa10f9a05c49aea,0xd1cb3ef2e654568876,0x58f22189731f67b1f0,0xbd8f896a5026ba8904,0x89f05489ee5f63e73a,0x3acb1e44e62e634c7e,0xe757b1f13bca04d751,0x8e754cc7cc9aeac2fc,0x6baf39d5131f126ba9,0x2675b31cb06d9e8732,0x321f1fc7d4c892a548,0xc896c56952ac1819e2,0x952acef6403739e17e,0x801713cca00b89e056,0x43b12a55887d3223de,0x67d6ca5b316c9bdb34,0xa8a7a818ec640952a2,0x254a891650321a416,0x52a276150c7ec896e5,0x4a95031fb22789409,0xb05a3ef3ae44cc7932,0xb80e6c08a40889f258,0xecba3a27d15c0753c8,0xced575de890ee59d13,0x123c0713f0a0e0f443,0x230b551f52073e0263,0x7e979240bee7cd8091,0x244fe2809e7f9f6122,0x35339f7780937909cb,0xe088913fca8cd52423,0xe7408a5d022c0380b7,0x40d51404ad11400bd1,0xea791701c5022c628,0xd77a243b96745032a0,0xbcf01c5042f80f3b55,0xb144a251ef7a5e96f5,0xdca92fa5e25c15a06a,0xddeeff5081aa28295b,0xfa5ec7a2831549664b,0xb80fd2fa5ed0354027,0x31ce5088a0058b0448,0x21c5072c628461547f,0x32284140c810ec7916,0x1932e6dc5092b459d0,0x31886945aa8a1e4391,0x97250230a9ff033103,0xa046154819f50c7ec8,0x9118548cd18fd91428,0x4a247b264615231d0c,0x739023d91404ad113e,0xb10e2859631e8d6a64,0x6eba281975c08763c8,0x68b3b9cebbae8a185b,0x67d90e2460db8a1a5,0x87f21c]) (by decide+kernel)
def stopd9_7:=stops 33 [0x7e80917fd8916f507f,0x6ee0917ea8917e5091,0x12fed0ff69017e2091,0x5fa0545e9111fd011,0x5fa01f25ba0705da07,0x17ee1c7f2663f93340,0x16e51017a510176510,0x17e41017e61017e804,0x2fc778fe507797e80e,0x5e94545d8ff1fca0ff,0x14785f94105b9470]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 1566 629 [0x98c791fec869658a71,0xf23e25d140746b1c73,0xfa28795228717d8f85,0x1440a03a358f398d31,0x8f98e8d5a3c93d791f,0x7a888ff3a353127a98,0x5a26c48f4398e8d792,0x28595a228395a22811,0x1444a043f91621f8de,0xdbc25568b3a28915d,0x975fdf5d75b3e43b45,0xca51a75d1450b4289,0x7ecc7ae45c122f7d14,0xeb0fd45112a0cbd63d,0x28a94a242293500d87,0x32f5119fc416b94a24,0xce40372c4d6fc4bb2b,0x612a8a2c52197a8077,0x6cbae98a4d4cb7f095,0x80a1b7145caccbd79d,0x3a901d6cb80fca4d4,0xbaea198baea191418a,0x5b01cd80ea40745182,0x3a28c940cc40c8698,0x8ce0e899101f3910ee,0x991d1468a0038bd01e,0x8e5d7451c2e451b281,0x113f4a913e8ae91119,0x831f5333efa2821482,0x254035ffabff51448a,0x7ae7316c8a3a56c888,0x95612ae4063ea4659,0x644620953781917033,0xe17990a816c34d2912,0xae5dec806e589b225,0x980f4650db8a3c5019,0x96762ce8a3e56752ce,0x75203b1ebb65875b2,0xa03b16745202c80e6c,0x67b80e247f1781d662,0xca80f1fe3f88776744,0x9d45212b4275e3c07,0xbbec5ade242751488b,0xa284943de2c7d75314,0x1028a1a51118b11428,0xa988e560ba89c85745,0x6204275148cb09d613,0x6658869c575d8b909d,0xfe272159bf891a5888,0xe28f15d145cbc4f66,0x9ef101e988e579bfa0,0xfe6545a85242b84c52,0xd8f3cb5008a4a5aaee,0xfae796a01882b55ddf,0x7541fc143f72f7ac5e,0xa1844bf281dfc46928,0xaa4d7bea6bd10d1454,0xcaddfda85242d0a4c5,0x6a359a7b6a05bc1149,0xd642ef778a50543bfa,0x16e604c37eb9a1708b,0x795dfc42e37ea477f0,0xf1292d80c41502bbfd,0xa52502a225484c511e,0x3eb4522464f3cb5008,0xbc089bc08b53568e5a,0xc5023ec02f2d11768b,0xbc114a8ad112a48891,0x791ef0b22202df8265,0xa6bd96f45242917193,0x993dc892fb22601402,0x7b2295952c4c9325d9,0x962ea68c0f7a8c97c0,0x6a01636827244b002c,0xdfc44f16e01b3d64a9,0xaebbce6d92a1509eff,0x514b0a44e03b1e7a21,0x7220a89ef7fefe0441,0xa313d14a4b429295bd,0xe9bef44345162904aa,0xa5c5525dbdbd14b4ad,0x501ef537a64be0b9e8,0xaa9421a050a5e51028,0x2d03287a29696ab986,0xe4bed57b64bb7cf3cf,0x98250186a891e5aa0f,0x57438a605005e200b8,0xd85fadf8a625661aa2,0xb7ec2fd6fccb7b2d6f,0x70876186aa10f96176,0x2b1fc0f62de8a6456f,0xe63e2621ddeeff503a,0x3d321c4c22b1d1562c,0xf793def537b643981f,0x1229995240507f45a,0xd048a68582d002c962,0x94f303551304b402c6,0x66cb4ccf16a0114d4a,0xc290229b171f1c0968,0xe54f7a21aebb936824,0x98b5ef4bd3c4d9e8a6,0xa0303533216c17da14,0x14e0b494818fd9130c,0xd914b8a0303514e4b9,0x3a291764c606b2798f,0xab77f746be8110545,0x3d14a8b429395bd722,0x868a2e52095507f651,0x2edede8a6256f53de8,0x9bd325f05cf45352a9,0x8a765102857ac96f7a,0xa45bf637c952843404,0x9c97879e07bcb40cf7,0x7f850282d928144056,0xf45a4050a785102850,0x79e5b1fd80d7f028d,0xe63a01efe454415e02,0x2d1816ff831c79cb46,0x1c6c040cf040c896fd,0x8018f831c610c71e73,0xf63b3b3e3801231ed1,0x99170030154009bcc0,0xae260f3c0c71842d18,0x514f4a8677feff0d54,0x663999636825ceab9d,0x31229e968c86aa5312,0x68ce091329031c4c9b,0x48a7c5031c58b43262,0xfbd1806b00d488f654,0xef8c5043ea7fe2d968,0x6cf4592c0bcb445da2,0x5332f47224790fa811,0x402a7229f95a2c9ce4,0xc2cc8f0becf4785a45,0x864c4effdfe1ab1793,0x3326250faa1f514f4a,0x53d29190d58a624cc7,0x338244c88689937624,0x12e3e3809bd50c989a,0x712e4fa1b27b2a2454,0x931ceac43ff2f64ff8,0x4deb9c8b862e2a1173,0xab07d90ffca1b2488c,0x45192879c8988511ce,0xa1959ceab273900dce,0x1fb2ce75407ba49242,0xfbfd0f7937a98e757b,0x92fb26d04fac9d3ddf,0x8091510a94f4bd3c48,0x936024ccb8937a539c,0x91514a94b80f2798fd,0x912d5080050d3cb278,0xde7150ca02453f2a44,0x8914d4a94f2255e775,0x315936f4f43fb5fbed,0x472a2554808957922a,0x3efbcfcede8889545,0x40cfb003886d04c7fa,0xb81636ec9620122a01,0x41c1c096479e0789fa,0x49ce2a41]) (by decide+kernel)
def stopd9_8:=stops 36 [0x7ca4627c6c8fe89c7f,0x8bf1823f8c1545fc61,0x5e39d516e4847f242a,0x50e3fd01be80ff4151,0xa8bb70a8bf1b6a8af,0xa8bf10a8b770a8bd7,0x5c17e27c7f13ee0bf3,0x11fc80b82fc648fe32,0xf0bf10e0b7d423f90,0xe18777070bf20e0bf7,0xe40416e21e16e60416,0x606797e20e16]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 1677 855 [0x4a9881936027b29809,0x1c54b2a454a2809152,0xde425de94e994f8933,0x291530a063bd15b21c,0x245c5f391717ce585d,0xa948eac4390f9558cb,0xa501f3af6537f6936e,0x5462b3e75102643898,0x18e643e19036e9005c,0x7c50329809331de9ad,0xa40c9b0122a094048a,0x2a6958c9896330244c,0xa678acf15c71538b8e,0xb9153cb8f9e8c6a063,0x917391004b1ed29492,0x2741722631408c6a24,0x1ab273914d8b91468a,0x366c5482a722a395a3,0x3c487ad18d40cb4635,0x8aa05220300a81900a,0xf068aa450322a8940c,0x33227b5c54df0d133e,0x9925999b8ea4486015,0x10beb101e992dcce85,0xf226495b00ab07d910,0xfdf7a08ab238a3a50,0xfe1f66220217df5249,0xce5deef154ca860153,0x3208ae722e2aa145c3,0x2ab140c02a2aa97392,0xcb601501ef92155ca4,0x1562e822a66015ec7e,0x4028c40c89ef101ee0,0xad140c8ab250322ac1,0x2a0119913dae2b61a2,0x267db0d33371d402c0,0x4911325b99d0b2de1a,0x113fe4d968bbf77fd1,0x5e5a22ed177811378,0xab65ce4b016d98c7da,0xef921574a42ae14088,0xadef0b323c2fb2d101,0x55b207a2ac15bd1540,0xca06455e2819c02b80,0x291765bd35aaa4b157,0x93dca92fb2d71d4560,0x92b7a2a895bd325d99,0xc15f40bc6a0640f455,0xd356aa4b37b6455e2d,0x4bec8994502f1af65b,0x6a55df4c976664f72a,0x9132ca05e55eca7eba,0x5440f43e785fb3c2ed,0x85fb3c2ed91584ad79,0x887c2f2a91e640dba7,0x4a9fa44d4d4a9b95f7,0x6140bcea2499739101,0x739f7983ae45c5f226,0x8bfa2b1940bcea2b11,0x3af63f67af3af4bc8b,0xd8b7a2b215bde8732f,0xd977bbfd01baa81903,0xaaf65bd352aa4bbcea,0xbb33a7a643899a501b,0xe8ab456f45522b7a64,0x2dbfd41ebade75ec81,0xba9996f4d3aa92c55f,0xca9e819525899c501e,0xaaa56a14d0ad5d2dbc,0x819637c962855b2b50,0x4a96262d8fe0645622,0x18b5ef24c962781159,0x484a92c00b25880a10,0x365a8045662a53d0fd,0xef3d14dca9f7de2d33,0x4bf1241aebb9368789,0xa7bcc8a725159cb9cf,0x5a8a68d522b4945682,0x9e5021fa918e805bd1,0xf7dec990fd6cc7ec89,0xade8aac56f6b9ad735,0x1945612f7a903d1570,0x59488c96dfdbff7a2b,0x2a44e5cb5f40b96a2b,0x3c52d655420395bd37,0xdaccf4566281e8868a,0xa1574ad42ab95a8c97,0xd46f0322e0658df258,0x456c288142bd82db7e,0xe79e07985aa9421a02,0x2b6952915b4a825c97,0x56e2a090085442b262,0xe38d04996156bbab24,0x3213c680acd8098db5,0xcfcef3f39898e3ea8e,0xe8915a0a224cb0abcf,0x86c92264b00fcb7015,0x50c461286204944082,0xebba89a05029ca88de,0x3e7e87c988868a4050,0x9cafa1c44612e43b7f,0x8ade5170ebbad77532,0x2a48cb0ab5dd6bba8b,0xb8144a72a2b4948544,0xaeead4e5407ba49242,0xeb0ab5dd457228ae25,0xa2b69529eb0aa65395,0x14aca82456d2809b0a,0x91b55daab245732b09,0x763682638faa38d849,0xc44991b579f9f9de7e,0x36a80acd8098db5e38,0xcb7015e8915a8a225a,0xad1cb47d8b2448b00f,0x22ed17781137811b2a,0x4889285122c9505e5a,0x42b45922b295229596,0xa3c2d22ba952ed5457,0xddaa8aee515d8aed57,0x5648adc564f0b323c2,0x63dc07032227008ae6,0x407e7e779f9d9d0028,0x4ac80e824837679e05,0x44952e722051534a52,0xe2c2fd1fc4d12811ed,0xd1ed440f438af05005,0x74802ed1fc01715e4a,0x85da3fb0bb47fe081b,0x1dc8f6aef1736843e5,0xb7e0262c915e8ac9c2,0x360263aa8f92843a89,0x2b81584f90ede24c87,0x5792b27d0122ba1592,0x457b2a5264875b7b24,0xbce24b16a840b281e2,0x245662889e90ebceeb,0x79f9dbdec9921d7826,0x52c4c03886f93807df,0xe863fd501c4f022ba9,0x56a15c4ad5de781a36,0x1036f96dbf13c08aec,0x7cf2d15f4a050af85,0x8cc8fe0fe03a48a37c,0xe440c71e731c6067d6,0x8c572283f80e0679dc,0x7b80e2645f808aee56,0x92acef13cf0346dd0c,0x35226a4554cea99f54,0x8510d8a2079440e2dd,0xed287e24c14497288c,0xa9257a54a87e291944,0xb00515fca2bf140ba6,0xc58328b0450fc58128,0xca2a29453a2f4a950f,0xa51610a1f8af6515a,0xca2c3143fe952a1f8b,0x1610a94992a543f161,0xe24c96a84102a72789,0x5458928091620a9e6f,0xe6fea25bfb7f113d0e,0x630a02458b2d50b145,0xadef1be0872bd2fad1,0x63ca27a2c715bd1634,0x5291192d922c815bd1,0x5489cb86be8170d458,0x5f37f20844112b7a67,0xd7fafe64be0f7b6f92,0x44ba57f37815fc5862,0xa9d52495e878b24516,0xc9979bf89345aa1048,0x44462d086e5a1650a2,0xf500f45b51658a2ca9,0x165cbcdffad4d7b49a,0xa2cb95bfb7fe87816f,0xeb0f78ae99755648b6,0xa2cc97589085745982,0xcb979bffaea5d4bbeb,0x2dd55baaa64a35afe2,0x2ae5d5537817554587,0x9b2ebd620995375d49,0xc58a2881e94abcdfc4,0x9bf8b2e566ffc0ecdf,0xcbe5e1b295c4992955,0xa091668aafa84142cb,0x90f2f978b365405d8d,0xb2b1060b2e1b294c49,0xe2cd96817360244a12,0xb0bf33ea24417713d0,0xe250871674a02459c2,0x590e]) (by decide+kernel)
def stopd9_9:=stops 32 [0xc4e8fe604e97e33c7f,0xc10d2fcc1c2bcc3c2b,0x10a3f9810a5f90d1fc,0x5de17e4d47f26af0bf,0xa31fc51bc2fccb8fe6,0xef0b717e3f8bf785f8,0x43317ed07f20d0bf15,0xf9551fc81552ff30fe,0x72070af18a3f9018a5,0xfca38fea3c7f202acb,0x5163fa491]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 1499 1438 [0x5368e5a3ec63ccf911,0x4b02cc67dde044de04,0xf3e8f33e644fca9116,0xbe67cb66d164b2cd38,0xe4f0b323c2f99fe8f0,0x25397ea40aa494a12f,0x89321d9f67d3da02e6,0x127e5595b0b597979,0x882ee25c874f640b9b,0x421d30129b0bf4bd44,0x950e2424bd93643b89,0x4bcc0354a6f90f29a0,0x562ea1b2488c0650a6,0x354a805434faa1b13,0x95924900d125e69540,0x6a9407bf4bcde6c06a,0xcc0354bc0ca17a5ec0,0xc93259bd0174dcf7a1,0x64b00db258aa989afa,0xe0bb1bfd605ec87813,0xac46b5b55448701a0a,0x5402b54c4563fac8b5,0x7cf5128c8734aa07cf,0x7087c802e85ad9379b,0xa426a053235a8faa02,0x123cb57d8099f62050,0xbe96b64417eb7e478,0x12a94ed35721c8f02e,0x7551a1358e349d4639,0xca97adf9a55001022c,0x22b26a9355d9eb7fc0,0x22f1b02de09bcd810,0x7e204c0654a65bf101,0x36ae8720102280b7eb,0x6a37e73c2e07814da9,0x6fd88142a40ac16dbf,0xc8cb0bf781d2d7f602,0x662d94db2e43d81621,0xa064005f8a267da64b,0x52a9db2a06399901a0,0x2fc5ecc81591ea9c,0xb02fc564a18fd9352a,0x43d531d4cc98fd93b9,0x90e991700fe5b031e2,0x89e89cf890f217a614,0xc8701f0a45c03f9600,0x858aafac407a479e06,0xd139f34aac03f95830,0x4390d30fbea49b9f00,0xef77a6800fe5412a1e,0x1fca204c0640a673e,0x190290101efdce7f36,0x7bcfb17439803f978,0x1490e9805150247bc4,0x1f0a011be0089ef3e0,0x9e0448790bd30ac870,0xa6d1cb4445fe922247,0xb40b317fbbc089bc08,0x66d100201bcbfdc8f,0xc2cc8f0b20203dfb9d,0xb9c4f480fbef3f3b7b,0x8874f9f9d0029cb1ff,0x80ca60658eae7d039d,0x25f0163c96005b9d8,0x6afb58c56bde21f0e7,0xa72a606620658eae64,0xe819f40c7ec9b15000,0xc7eca2cc0029ca9033,0x8e8648029ca263b668,0xef3f3b7bd9300a7291,0xca281ef040f72473fb,0xd497bed85d3e7e7000,0xec855829bb26e7f5b9,0x2599e058f25801431,0x378c7ef3f3fb843b01,0xeae72c956343eb1c53,0x2f47f372a0019458d4,0xfdce7df7a3ff678135,0x1cf9f9d366c06515b9,0x647f300ca2912da3f9,0x26a5e8fe204c04d4a,0xdee7b6f7a1cc0328a2,0xfc6f4f6debfb13d9f6,0x410b2356f71da91310,0x87b3d321d807c2a6c,0xd275bcd6db5590e604,0xa6800f453326e6f549,0x331d1f47d34335febf,0x89993eb2856ab7dadb,0x98e1ee8c9c550007a2,0x60653032b330007a2a,0x803d153c87fc32a63a,0x31f4fde8a69223843b,0x1f77c62800f453ff11,0x7d08b663194eb00b33,0xc08c8cf39222a20bec,0x23c2fb3d1e17d8fb0c,0x329dbea96aa9b570b3,0xd0c98fff5febfa7af3,0x55c256d998f8fe3f1e,0xd3501ffc4cca95956b,0x596603ffe98f1ec8c9,0x4f21e19531d3032406,0x90d25e86d9c21dc7ff,0xf77a61c5a2a888ffa4,0x523017d2988f98ffee,0xf60fb2d1d656ab170d,0x21017d2888f9d7567f,0x7e47da6603ffcdcf39,0x1cc7ffec7ecb3ff80f,0x88182a5fa815c656ba,0xfd5701705f2d202abd,0x6c7816320796a5876b,0xec6936f7087700b82a,0xb2ac05c158aa9a4a89,0x5c1534d9525f5bf3,0xf5b2a4b32dfbbddfea,0x300e02dfb265bd6fd0,0xe9bc0aaff2526d49b5,0xbd815bec40dbe5bec0,0x9228df01a31c877cb5,0x2262c94d93263a643a,0xc049bc04bbd93ea5b2,0xaa69ebc9301632811f,0xf02c65e8fe6c04a4f5,0xe8fe6263fc7f6139e4,0x4cf02c65401c45b8fb,0xeccb75aae2ea2639bf,0xd015cc73bea003405,0x5554f31c7d81973980,0xfe9d7faffd996ab55c,0xa8cc78f6067fd8196a,0x639b032fec0cb57f4e,0xf130bc3f90ec6fc32a,0x1a264f0a800b6944c,0x5432402da563296cfa,0x9759b02da5102402d2,0x4891301692d1901efd,0x9977811379bdccfad1,0x91ca1105bca00b4c5b,0x85f65d66d1103d1ec9,0x262996ea024c17667,0x2781a32f64d809eca6,0x931266404e72a240cf,0xa653068ca9001a32a1,0x7b8f57bd8926de980f,0x497d93cea003445ecb,0x65deeff400688a865,0x3287b952599901a0a,0x325d19009f]) (by decide+kernel)
def stop_d_9:=(((stopd9_0 ++ stopd9_1) ++ (stopd9_2 ++ (stopd9_3 ++ stopd9_4))) ++ ((stopd9_5 ++ stopd9_6) ++ (stopd9_7 ++ (stopd9_8 ++ stopd9_9))))
theorem stop_l_9:stopL9 stop_d_9:=(LevelN_append (LevelN_append (LevelN_append stopl9_0 stopl9_1) (LevelN_append stopl9_2 (LevelN_append stopl9_3 stopl9_4))) (LevelN_append (LevelN_append stopl9_5 stopl9_6) (LevelN_append stopl9_7 (LevelN_append stopl9_8 stopl9_9))))
def stop_x_9:=toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9:327=stop_d_9.length:=by decide+kernel
def stop_d_10:=stops 20 [0xf083fa21fc70fec87f,0x77183f9a1fd40fe007,0x7f403f921fe50fe28,0x607f103bb81fd50fe5,0x383f901fde0fe]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=327) (nx:=stop_x_9) (stoph 1260 498 [0x4cde2c0553f56faa71,0x9f77bbd34165aa66f1,0x30adab3ecfa713767d,0xa9c538efbf7bdc5337,0x9fbc2d9f8a714c05ba,0xb67fd4fd4c05caa9fa,0xc5d559f3767f974af4,0xbddfbcf7c5d54c5dab,0xdcdc3db3551f699ba6,0x63abcf9bf3e980c554,0xac94cdd29cfb646a9e,0x32d54a66e9e7d36646,0xf4d066ea9a533749bf,0xcff3e99ba79fe7ddee,0x5568aa9b4354c8682b,0xcd2579f37e7f9a1ab4,0x96ab8ce3cd254c68eb,0x99ba53374b4953f9a5,0x75febfddeef4d06b6a,0x59c4c482abfd7fa693,0xdb5538a714cdd4e698,0x94d29f0b5ff14e2980,0x4aea94d2bfd366eaac,0xe4b6abfcdd7ff3795e,0xd5a66d73e4b6a637d5,0xfea66feb5b59d9fadd,0x5f2f77bbd341d4aa66,0x9fa627b597cbd3f4de,0x5332b996cdf66ff3b1,0x65e6f2f4c0772a6e6e,0x4c078ea6fe9bfbca25,0x5fcf3d7a5cbd3f4dfd,0x4ea98f4d794eacbcde,0xc4dcdf4e716fea9c79,0x341c1a9ff3737376d9,0xf8fa7137c7f1f77bbd,0x373f9c6ee713150ae3,0x980e455fdc7b239c53,0xe754dcdf85e3f14e2,0x3a35e572b8f9be3e98,0x98e9d795eae3e6f8ff,0xd667073d59f8cf95ea,0x3fe3ed337cdfbcf7be,0x2e75c9be5301f4a87b,0xefb3ce4cf299be729f,0x3cbe5726f94c07f6a6,0x5ec7ecf4015ef6f557,0xa9bf29e53c9bf26401,0x6e71e5faa64055317e,0x9bdece26e49d62f255,0xf77a683e1581aa533c,0x97ea9bf29c53c9be2e,0x483ac44602a9aff54d,0x55337339e5b6718b9c,0x79ca7c2f314e2980fc,0xaf3155c9be5301fcaa,0x315531ffaf63f679ff,0x9bdccd3856a873459f,0xfbfb5799bdccdffe69,0x547d1f373747d1f30f,0x633dd992d5296a63bf,0xcc9e6af3599c0ce0e7,0xa3e6e8fa601ff23992,0xba3e9807fcdcdf9e2a,0x3e6e8ff1ffe7a6a8f9,0xedd79eba987ff9ebaa,0xa2a9635a1de9bbddec,0xd9dcdbe7173c99facc,0x9b9bf2ad51fe6e3ff3,0xf9b8ffe572a3fcdc7f,0x20ea55d4baa98af547,0x2a5734d9c0ce767b73,0xad500de9f27f3ec07e,0x37e4fd301fda9b9bf3,0xf3bf537f798b945517,0x62f0731737e4ffa02a,0xf4fec81abcf1d4dd1e,0x99f58b1bdc78ebbed3,0xce26f97389b935589b,0x31777bbd34223a9bc1,0xeb1306b1318baa7e5b,0xe604495579c6b67120,0xdcdf85b27e5b364fcf,0x4d7990af27e9811454,0x439914d7990af27fd1,0xafa4e57d373739abef,0xe2e77b3db9fa5154c9,0x67b3b7e9f3023cab3c,0x6f1d553f79cfadbf8f,0xb7eef77a6847f5806a,0xc75ab6fedfa7e9bdbf,0x246abfb8f73efd4cdc,0xfd2457a5dbff53f530,0xa9925579ddadbf37b7,0xa4cd526b55273d79dd,0x3ea937819e73eb3262,0xe5c660457537302a93,0xcfbaf7d07d726735f9,0xda87b84aa94d29e63d,0xfae7a13aa534e53022,0x8bebd8fd9e8bea7ee4,0x42b537a53ca6937e4c,0x9d617ac2f54e16aa64,0x6be9ba035f7a17a991,0xd6fde65aa9dcfd372d,0x26ff5deef4d095eb0d,0xb9aa7e9fa794fd4cdf,0x6be98b53aaa75d7d31,0x9812ed6ae79c91f52b,0x7ef3735caace067993,0xa9813055337239e51e,0xf63f67a62af4bcfa9f,0x49b9b954f37d53262a,0x6af38aaa67349b9cf5,0x78ff1fcc922b34d556,0x8454c8bab1fe3fa693,0x7d33236a4d54b8aa52,0x3979c7fa998125d706,0xd2b735d9f45d58fed7,0xa6049759f75eefd9cc,0x7fe936bd185529a63f,0x954c93ebd19563f9bc,0x77c77501de9bbddfd1,0x54bca9ab53eaa8655c,0x7e6dff267e33236a4f,0xa0cd567cddd5bfb9ce,0xf9bdab7f376fe9ef7d,0xa943ea637f56fe6edf,0x854a1a97d52fea93f6,0x7f733024bae7cfde64,0x9a9b9cb549eb549bf2,0x6d27d5925334b1cfa3,0x857a3aa806f4f93f7f,0x69559a4dcde9f27fd2,0xf4fec956bd1fd4dc8e,0xe9ba495f648feabed3,0xfd37819fac6f37362b,0x1777bbd34275a9ba6c,0xeaa1f5f4c75aa9ff7b,0x28aa59d4d0afa75d50,0x4ff76604ed5f3991b5,0xdaa6b3f5b67ef3ad5e,0xd2d93fef6c9f95cc09,0xc9dabceb5793fe9dab,0xcfa9d55406a90d7a1c,0x6e604f95f19e725954,0x3726eb928eb937e4ff,0x280a9dcf39879f46b5,0xfcf2ef3c9bf27e6330,0xe9f27fd4257a39a9ba,0xd577a6250b5ec700d,0xa2f247751f69fa7ee5,0xe62e9e48ea8ba79326,0xdd58de9e54e62e9e68,0x9754c872a9fafbc993,0xe725fd4dca9ef543aa,0xe5793ff59813dd485a,0xcc09eea9b3ce6667d0,0xd0e5593f379a7e9fa1,0x1cab27ebed93fe9eeb,0x743993dd7a]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
def stop_x_10:=toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:20=stop_d_10.length:=rfl
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=20) (nx:=stop_x_10) (stoph 33 498 [0xe9fa60243537373737,0x809454dcdf8a6aa7e6,0xf2575e2b6a9f9ba7e9,0xa9896d78afaa7e6e9f,0x38af]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 6867527964805478568
def wit : Circuit := ⟨[⟨.and,[2,4]⟩,⟨.or,[5,6]⟩,⟨.and,[0,2]⟩,⟨.and,[7,8]⟩,⟨.or,[3,0]⟩,⟨.or,[2,4]⟩,⟨.and,[10,11]⟩,⟨.not,[9]⟩,⟨.not,[1]⟩,⟨.or,[7,14]⟩,⟨.or,[12,1]⟩,⟨.and,[13,16]⟩,⟨.or,[15,0]⟩,⟨.and,[18,17]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 12) (p1 := 14) (p2 := 15) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127851__k14

theorem PEqualNP.Outside.V_meta_127851__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867527964805478568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867527964805478568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127851__k14.upper, PEqualNP.Outside.V_meta_127851__k14.lower⟩
