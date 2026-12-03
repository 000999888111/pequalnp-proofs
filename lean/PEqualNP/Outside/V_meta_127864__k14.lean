import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127864__k14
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
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):LN->Option LN
 | c0::c1::c2::c3::rest=>
  if Nat.blt c0 c.2.2.1&&ab0 c pq a b z u v c0 then some (c0::c1::c2::c3::rest)
  else if Nat.blt c1 c.2.2.1&&ab0 c pq a b z u v c1 then some (c1::c0::c2::c3::rest)
  else if Nat.blt c2 c.2.2.1&&ab0 c pq a b z u v c2 then some (c2::c0::c1::c3::rest)
  else if Nat.blt c3 c.2.2.1&&ab0 c pq a b z u v c3 then some (c3::c0::c1::c2::rest)
  else match rest with | h::tl=>if ab0 c pq a b z u v h then some (if Nat.blt h c.2.2.1 then h::c0::c1::c2::tl else c0::c1::c2::c3::tl) else none | []=>none
 | _=>none
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else ab2s c (p++q) a b z u v hs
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
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | some (_::_::_::_::hs')=>some hs' | _=>none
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
theorem ab2s_ok {R T t k nx pq a b o u v hs hs'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v hs=some hs'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases hs with _ | ⟨c0,_ | ⟨c1,_ | ⟨c2,_ | ⟨c3,rest⟩⟩⟩⟩
 · cases h
 · cases h
 · cases h
 · cases h
 · unfold ab2s at h;dsimp only at h
   split at h
   · exact ad0 ht hn nk (ba.mp ‹_›).2
   · split at h
     · exact ad0 ht hn nk (ba.mp ‹_›).2
     · split at h
       · exact ad0 ht hn nk (ba.mp ‹_›).2
       · split at h
         · exact ad0 ht hn nk (ba.mp ‹_›).2
         · cases rest with | nil=>cases h | cons hi _=>dsimp only at h;split at h;exact ad0 ht hn nk ‹_›;cases h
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
    exact ab2s_ok ht hn nk br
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
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 (0::1::2::3::hs) ho' fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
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
def g_bank:List (List Nat):=toC16 [0xf000f000f000f000,0x3333333300000000,0xf0f00000f0f00000,0xaa00aa00aa00aa00,0x8888888888888888,0x5500550055005500,0x3030303030303030,0xf0f0f0f0,0x2222222222222222,0xffaaffaaffaaffaa,0xcc00cc00cc00cc00,0xfff0fff00000000,0xa000a000a000a000,0xa0a0a0a0a0a0a0a0,0xf0f0f0f000000000,0xcc00cc00ff00ff00,0x3300330033003300,0xf0f00000f0f0,0xaa00aa00aa00aa,0xaaa0aaa0aaa0aaa,0xf050f050f050f050,0xcccc0000cccc0000,0xc0c0c0c0f0f0f0f0,0xfcccfcccfcccfccc,0xcf00cf00cf00cf00,0xccccccccffffcccc,0x88888888aaaaaaaa,0xccc0ccc0ccc0ccc,0xff00ff0000000000,0xffff000000000000,0xffff0000,0x7700770077007700,0x3000300030003000,0xcccccccc00000000,0xf333f333f000f000,0xdd00dd00dd00dd00,0xc000c000c000c000,0x5fff5fff00000000,0x7070707070707070,0xf0a0f0a0f0a0f0a0,0x3030303000000000,0xfcfcccccfcfccccc,0x30f030f030f030f0,0xc0c0c0c0c0c0c0c0,0x22aa22aa22aa22aa,0xcfcfcfcf00000000,0x88aa88aa88aa88aa,0x5050505050505050,0xaaaaaaaa00000000,0xf000f000f000f0,0xf000f000f0f0f0f0,0x5faa5faa5faa5faa,0xcc00cc00cc00cc,0xf000f00000000000,0xf030f030f030f030,0xff00ff00,0xcc88cc88ffaaffaa,0x8a8a8a8a8a8a8a8a,0xfaaafaaafaaafaaa,0x7000700070007000,0xff000000ff0000,0x333033300000000,0xff000000ff000000,0xbbbbbbbbaaaaaaaa,0xffffffffcccccccc,0x3300330000000000,0xffccffccffccffcc,0x3333333330003000,0x5000500050005000,0xdcdcdcdcdcdcdcdc,0x3333333322222222,0x5555555500000000,0x8f008f008f008f00,0xfffffffff000f000,0xf0f0f0f0f0f0,0xfcccfccc00000000,0x33ff33ff00000000,0x3333000033330000,0xaaaa0000aaaa0000,0xaaaaaaaa,0xeeeeeeeeeeeeeeee,0xccccccccfcfcfcfc,0x55ff55ff00000000,0xffaaffaa00000000,0xdddddddd00000000,0x3322332233223322,0xcfffcfffcccccccc,0xff33ff33ff00ff00,0xf888f888f888f888,0x7777777700000000,0x50f050f050f050f0,0xff00ff00000000,0x30ba30ba30ba30ba,0x2aaa2aaa2aaa2aaa,0xf0000000ffff0000,0xa000a000aaaaaaaa,0x22aa22aa00aa00aa,0xccccccccffccffcc,0x4444444444444444,0xff22ff22ff22ff22,0xd0d0d0d0d0d0d0d0,0xffff0fffffff0000,0x20aa20aa20aa20aa,0xc000c000f000f000,0xd000d000d000d000,0xa222a222a222a222,0xcfffcfff00000000,0xfcccfccccccccccc,0x33bb33bb00aa00aa,0x7700770055005500,0x30303030f0f0f0f0,0xffffffffaaaaaaaa,0xaa00aaaaaaaaaa,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0,0x8800880088008800,0xffff0ffff0f00000,0xf00ff000f00ff00,0x3333333333003300,0x2200220022002200,0xaa00aa00ff00ff00,0xffccff00ffccff00,0xc0ccccc0c0ccccc,0x30300000ffff0000,0xffffffffa000a000,0x2222222200000000,0xc0c0c0c0c0c0c0c,0xa000a000f0f0f0f0,0xa888a888a888a888,0x8aaa8aaa8aaa8aaa,0x30f030f000f000f0,0xff00ff000000ff00,0xccffccff00000000,0x55005500ff00ff00,0x3300ff003300ff00,0xf0f0f000f0f0f000,0x8a008a008a008a00,0xd050d050d050d050,0xc080c080f0a0f0a0,0xfaf0faf00000000,0xf000f000,0xcc000000cc0000,0xbabababababababa,0xfcdcfcdcfcdcfcdc,0xc040c040c040c040,0xcc00cc00ff00cc00,0xff30ff30ff30ff30,0xa0000000ffff0000,0x7500750075007500,0xddddddddcccccccc,0x7070707050505050,0xaaaa0000ffff0000,0xa8a88888a8a88888,0xcf8acf8acf8acf8a,0x88008800aa00aa00,0x8c8c8c8c8c8c8c8c,0x3f3f3f3f00000000,0xaaaaaa00aaaaaa,0xa0aaaaa0a0aaaaa,0xf222f222f222f222,0xf0f0f0f00000f0f0,0x7733773355005500,0xff00ff00cc00cc00,0xffffffff30303030,0xff00ff0055005500,0xffffffffff00ff00,0xcccccccc,0xff330000ff330000,0x2020202020202020,0x5aaa5aaa5aaa5aaa,0xf000f000fffff000,0xfff0ffff000f000,0xffffffffaa00aa00,0xf333f33300000000,0xc8c0c8c0c8c0c8c,0x33330000ffff0000,0x5500ff005500ff00,0xffccffcccccccccc,0xaa00aa0000000000,0xfff00000fff00000,0xfff0ff00fff0ff00,0xaaaa0000aaaa,0xc0f0c0f0c0f0c0f0,0xf373f373f050f050,0x70f070f070f070f0,0xfcfcccccf0f00000,0xf3f3333300000000,0xaf00af00af00af00,0x7373737350505050,0xefaaefaaefaaefaa,0xff000000ffff0000,0xfc00cc00fc00cc00,0xa0a0a0a0f0f0f0f0,0x5555000055550000,0xddccddccddccddcc,0xf000f000f000f00,0xa0a0a0a0a0a0a0a,0xcfcf0000cfcf0000,0xf0c0f0c0f0c0f0c0,0x33333333f0f0f0f0,0xf888f888faaafaaa,0xcf00cf00ff00ff00,0xfcccccccfccccccc,0x3fff3fff00000000,0xc0c0c0c0f0f0c0c0,0xcccccccceeeeeeee,0xaaaaaaaa00aa00aa,0xaa00aa00aaaaaaaa,0x30303030,0xffffcccccccccccc,0xcccccccc0000cccc,0xff00ff00aa00aa00,0xeecceecceecceecc,0xeeeeeeeecccccccc,0xfcfc0000fcfc0000,0xcc000000cc000000,0xfff00000fff0000,0xf030f030f000f000,0xeeaaeeaaffaaffaa,0xccc0ccc0fff0ccc,0xbb33bb33aa00aa00,0x3020302030203020,0x3010301030103010,0x4500450045004500,0x7070707000000000,0x8f8f8f8f00000000,0xaa88aa88aa88aa88,0xff33ff3300000000,0x33003300ff00ff00,0xaaa0aaa0aaa0aaa0,0x5faa5faa00000000,0xcfaacfaacfaacfaa,0xaa000000ffff0000,0xfaa0faa0faa0faa,0xb333b333a000a000,0x3333333322002200,0x77ff77ff00000000,0xf0affaa0f0affaa,0xaaa0aaaaaaaaaaa,0xa000a000f000f000,0xba00ba00ba00ba00,0x7050705070507050,0xcc00cc00dd00dd00,0x30ff30ff00000000,0x30f030f000000000,0xf000f0f0f0f0f0,0xbbbbbbbb00000000,0xaa00aaaaaa00aaaa,0x70007000700070,0xfcccfcccf000f000,0xdcccdcccdcccdccc,0x3ccc3ccc3ccc3ccc,0x88888888aaaa8888,0xf0f0f0f050505050,0xf0000000f0000000,0xf0f0f0f000f000f0,0xccffccffcccccccc,0xb0b0b0b0b0b0b0b0,0xfcf0fcf00000000,0xba30ba30ba30ba30,0x8a8a8a8aaaaaaaaa,0xaaaaaaaa88888888,0xbb00bb00aa00aa00,0x22222222aaaaaaaa,0xee00ee00ee00ee00,0xdddd0000dddd0000,0x2a2a2a2a2a2a2a2a,0xf2f22222f2f22222,0xffff5ffff0f00000,0xff70ff70ff70ff70,0x88888888ff88ff88,0x20a020a020a020a0,0xdc00dc00dc00dc00,0xcf8acf8affaaffaa,0xb0b0b0b0a0a0a0a0,0x8a0a8a0a8a0a8a0a,0xcceecceecceeccee,0xf030f03000000000,0xf0f0f0f0a0a0a0a0,0x50505050f0f0f0f0,0xeeeeeeee00000000,0xffccffcc00000000,0xffaaffaaaaaaaaaa,0xcc88cc88cc88cc88,0x33ff000033ff0000,0xff550000ff550000,0x2222aaaa2222aaaa,0xcc00ff00cc00ff00,0xfc88fc88ffaaffaa,0x70ff000070ff0000,0xf0f0f0f0a000a000,0x5ccc5ccc5ccc5ccc,0xcc00cc00fc00fc00,0x22220000ffff0000,0xf0a00000f0a00000,0x7530753075307530,0x88888888ffff8888,0xf000f0000000f000,0xb000b000b000b000,0xfff0fff0ccc0ccc,0xa000a000a0a0a0a0,0xff00ff00ff00,0xa020a020a020a020,0xa8a0a8a0a8a0a8a,0xff55ff5500000000,0x5050f0f05050f0f0,0xbbaabbaabbaabbaa,0xcccccc00cccccc,0xa2a2a2a2a2a2a2a2,0xfcfcf0f0fcfcf0f0,0xffccccccffcccccc,0xaaa00000aaa00000,0xf020f020f020f020,0xccffccccccffcccc,0xffffaaaaffffaaaa,0xff0aff0aff0aff0a,0xccfcccfcccfcccfc,0x70ff70ff00000000,0x888888888aaa8aaa,0xcc00cc00cf00cf00,0xa000a000f0f0a000,0x3faa3faa3faa3faa,0xf333f333c000c000,0x33f333f300f000f0,0x80808080f0f0f0f0,0xdd00dd00ff00ff00,0x3333333320002000,0x30303030ffff3030,0xffffcfcfffff0000,0x3070307000500050,0xcfdfcfdf00000000,0x3333333330103010,0xf050f05000000000,0x30300000f0f00000,0x30ba30ba00aa00aa,0xc000c000f0f0f0f0,0xcf30cf30cf30cf30,0x30cc30cc30cc30cc,0x5fff5fff50005000,0x8ccc8ccc8ccc8ccc,0xc000c000f000c000,0xccccccccfcccfccc,0xf0000000f0f00000,0xf444f444f444f444,0x88aa88aaaaaaaaaa,0xf0f0f0f0c0c0c0c0,0x3030303000003030,0x3030000030300000,0xf000f000a000a000,0xdd00dd00cc00cc00,0x80808080a0a0a0a0,0xbb00bb00bb00bb00,0xafafafaf00000000,0xaaffaaff00000000,0xf8f8f8f8f8f8f8f8,0xcc00cccccc00cccc,0xddd0ddd0ddd0ddd0,0xf000f0f0f000f0f0,0xff000000ff00,0x8080808080808080,0x3030f0f03030f0f0,0x44cc44cc44cc44cc,0x8f708f708f708f70,0xffff8f00ffff8f00,0xa000a000ffffa000,0xf0f0a000f0f0a000,0x323032300000000,0xc333c333c000c000,0x20202020f0f0f0f0,0x33bb33bb22aa22aa,0xdc50dc50dc50dc50,0x3020302000000000,0xf0a0f0a000000000,0xfffffffff050f050,0xc000c000f0f0c000,0x2323232300000000,0x88888888a8a8a8a8,0x1050105010501050,0x3222322232223222,0x5444544454445444,0x30f030f000f030f0,0xffffffff70707070,0x70707070,0x300330003003300,0x3300330000003300,0xcc00cc00ffffcc00,0x8888888888aa88aa,0xf0000000f0f0,0xa0f0a0f0a0f0a0f0,0xf000f000faaafaaa,0xf555f555f000f000,0xaa20aa20aa20aa20,0xaa22aa22aa00aa00,0x30f030f0,0xf000f00ff00ff00,0x1111111100000000,0x4400440055005500,0xf555f55500000000,0x5000500050505050,0xfcfcfcfccccccccc,0xffffffff22222222,0xa0a0a0a000000000,0x5f5f5f5f00000000,0xaaaaaaaa0000aaaa,0xff22ffaaff22ffaa,0xf0faf0faf0faf0fa,0x8888000088880000,0xc0c00000c0c0000,0xf0ff0000f0ff0000,0xf0f00000f0f0000,0xa2a22222a2a22222,0x8f8f00008f8f0000,0xa0000000f0f00000,0xf3f30333f0f00000,0xc880c880faa0faa,0x50f0f0f00000f0f0,0xfcdcfcdc00000000,0x7333733350005000,0x7070707000700070,0x7070707000007070,0x80808080f0f08080,0xf777f777f000f000,0xf888f88888888888,0x8fff8fff88888888,0xb3b3b3b3a0a0a0a0,0x55ff55ff44cc44cc,0xaa00aa00ffffaa00,0xb030b030a000a000,0xf0500000ffff0000,0xf373f37300000000,0xcfefcfefcccccccc,0xf5f55555f0f00000,0x9a9a9a9a9a9a9a9a,0x30f030f0000030f0,0xa8aa88aaa8aa88aa,0xdd00dd0055005500,0x99999999aaaaaaaa,0x7000700050005000,0x8f008f00af00af00,0xc0c0c0c0c0f0c0f0,0x3232222232322222,0x5700770057007700,0x7700770000000000,0x88008800ff00ff00,0xf0f0f0f0f000f000,0xdcfcdcfcdcfcdcfc,0xf3f03300f3f03300,0xfcccfcccfcfcfcfc,0xd0f0d0f0d0f0d0f0,0xfabafabafabafaba,0xfffff000f000f000,0xdcdcdcdc00000000,0xfca8cc88fca8cc88,0xcc88cc88ffaacc88,0xfc54cc44fc54cc44,0xa000a00000000000,0xf333f333f222f222,0xff33ff33ff22ff22,0xfff0fff0aaa0aaa,0xdd55dd55cc00cc00,0x30003000300030,0xffffffffcf00cf00,0xbafabafabafabafa,0xfcf0cc00fcf0cc00,0xfaaa0000faaa0000,0xafffafffaaaaaaaa,0xfafaaaaafafaaaaa,0xeeeecccceeeecccc,0x33003300,0xff0fff0f00000000,0xcccccccccc00cc00,0xffaaffaa,0xddddccccddddcccc,0xcccccccc88888888,0xaa22aa22aa22aa22,0x33ccff0033ccff00,0xffcc0000ffcc0000,0xa0aaa0aaa0aaa0aa,0xfff0f0f0fff0f0f0,0x55ff000055ff0000,0xff33ff00ff33ff00,0xaaa0aa00aaa0aa00,0x2220222022202220,0x22ff222222ff2222,0xf5f50000f5f50000,0xff00fff0ff00fff0,0x3330333033303330,0xfcfc3030fcfc3030,0xcc0ccc0ccc0ccc0c,0xc880c88ffaaffaa,0x3c9c3c9c3c9c3c9c,0x70700000ffff0000,0x70007000ff00ff00,0x8f008f00ff00ff00,0x80808080f080f080,0x80f080f080f080f0,0xfcffccfff0f00000,0x88f888f888f888f8,0xfcfcfcccfcfcfccc,0xf222f222f000f000,0xdfffdfff00000000,0xfaa0faaffaaffaa,0xc888c888faaafaaa,0xdc50dc50ff50ff50,0xba30ba30aa00aa00,0xcfcfcfcf30303030,0x70f070f050f050f0,0xcf8acf8a00000000,0xfcfc0cccfcfc0ccc,0x3fbf3fbf00000000,0xcfefcfef00000000,0x30b030b000a000a0,0x7030703050005000,0x3030300030303000,0xddd0ddd0ccc0ccc,0x5ddd5ddd0ccc0ccc,0xcf00cf00ffffcf00,0xf373f373d050d050,0xf222f222faaafaaa,0xa222a222a000a000,0x88808880aaa0aaa,0xa888a888aaaaaaaa,0xa0a0a000a0a0a000,0x7700770055007700,0x7070000070700000,0x7000700070707070,0xdcdcdcdcfcfcfcfc,0xaa88aa88aaaaaaaa,0xf0c0f0c0f0f0f0f0,0x88ff88ff88888888,0xf8f88888f8f88888,0xa0aa00aaa0aa00aa,0xfc00fc00cc00cc00,0xe000e000e000e000,0xeee0eee0eee0eee,0xdf00df00df00df00,0x2f2f2f2f00000000,0xd0d0d0d0f0f0f0f0,0x22222222ffff2222,0x2000200020002000,0x222022202220222,0x202222202022222,0x8c008c00af00af00,0x88aa88aa00aa00aa,0x7300730050005000,0x8c8c8c8cafaf8c8c,0xcfcccfccffccffcc,0xf0f0c0c0c0c0c0c0,0xf050f050,0xc040c040f050f050,0xff55ff55cc44cc44,0xcc44cc44ff55cc44,0xf5f05500f5f05500,0xaaa0aaa00000000,0xf000f000aaaaaaaa,0xff00ff00aaaaaaaa,0x5050f0f00000f0f0,0x5555f5f50000f0f0,0xcf00cf0000000000,0xdd55dd5500000000,0xcf0fcf0f00000000,0x88008800aaaaaaaa,0xff33ff33cc00cc00,0xa080a080a080a080,0x5010501050105010,0xfffffffff030f030,0xf030f030,0x33000000ffff0000,0x30003000f000f000,0x88aa88aa88888888,0x3000300000000000,0xeccceccceccceccc,0xceeeceeeceeeceee,0xf5005500f5005500,0xcc88cc8888888888,0x7070707050507070,0x2222222200002222,0x33003300000000,0xff00ff000f000f00,0xe0e0e0e0e0e0e0e0,0x5f005f005f005f00,0x2300230023002300,0xf0f0f0f030303030,0xc0c0c0c000000000,0xffaa0000ffaa0000,0x3322332200000000,0x5000f0005000f000,0xaa00ff00aa00ff00,0xffaaffaaff00ff00,0x3300330022002200,0xf000f00050005000,0x1010101010101010,0xaaaaaaaaaa00aa00,0xffffffff33003300,0xf000f000c000c000,0xaaaaaaaa22222222,0xff00ff0033003300,0xcc00cc0000000000,0xf050f05050505050,0xffddff00ffddff00,0xff030000ff030000,0xee22ee22ee22ee22,0xff222222ff222222,0xeeccaa00eeccaa00,0xccee00aaccee00aa,0xfc00fc00fc00fc,0x33cc33cc33cc33cc,0xa2a2aaaaa2a2aaaa,0xff0cff00ff0cff00,0xffaaaaaaffaaaaaa,0xf0fafafaf0fafafa,0xf0505050f0505050,0xccff0000ccff0000,0xaa000000aa0000,0xaaa00000aaa0000,0xf5550000f5550000,0xaaa0a0a0aaa0a0a,0x22aa222222aa2222,0xd000d000d000d0,0xf0000000f00000,0x5f5f00005f5f0000,0xfaf00000faf0000,0xa000aaaaa000aaaa,0xaaaaa000aaaaa,0xf2f2f2f2f2f2f2f2,0xa000a000a000a0,0xa0a00000a0a00000,0xc0c0f0f0c0c0f0f0,0xfffff0f0fffff0f0,0x888a888a888a888a,0xcececececececece,0xc4c4c4c4c4c4c4c4,0x3c3c3c3c3c3c3c3c,0xccc0ccc0ccc0ccc0,0xccfc00f0ccfc00f0,0xecececececececec,0xf0f08000f0f08000,0x50f070f0000070f0,0xba308a00ffff8a00,0xfffa5faaf0f00000,0xf0a5faa0f0a5faa,0x8f008f00ffff8f00,0xecccccccffffcccc,0xcc88cc880f0a0f0a,0xa050a050f0f0f0f0,0x5faa5faa,0x5cfc4ccc5cfc4ccc,0x7333733370007000,0xffffffff8f008f00,0x8f8f8f8f70707070,0xf888f88800000000,0xfffffffff888f888,0xf888f888,0x777077700000000,0x88888888f888f888,0x7770770077707700,0x22aa22aa02aa02aa,0xf333f333d000d000,0xfdfdddddf0f00000,0xfd00dd00fd00dd00,0xecccecccfcfcfcfc,0xcfcfcfcf8a008a00,0xaa00aa00ba30ba30,0xa000a000b030b030,0xcf8fcf8f00000000,0xfcdcfcdcf050f050,0xfcdcfcdccccccccc,0xfaf0faff050f050,0xffff0fafffff0000,0xffff0faff0f00000,0xc8c0c8c0faf0c8c,0xfc0cfcccfc0cfccc,0xf333f333a222a222,0x65aa65aa65aa65aa,0xfc30fc30cc00cc00,0x7700770057005700,0x5a9a5a9a5a9a5a9a,0xfcf0fcff030f030,0xb000b000a000a000,0xbbb0bbb0aaa0aaa,0x7f007f005f005f00,0xbf00bf00af00af00,0x66aa66aa55aa55aa,0xfbbbfbbbfaaafaaa,0x5111511150005000,0x3aaa3aaa3aaa3aaa,0xcd00dd00cd00dd00,0x5d00dd005d00dd00,0xf000f030f000f030,0x8fff8fff00000000,0x5070507050705070,0x70ff707070ff7070,0x7000707070007070,0x7070707070007000,0x8f8f8f8f8f008f00,0x70707070ff70ff70,0x70ff70ff70707070,0x70707070ffff7070,0x7700770000007700,0x77ff77ff00aa00aa,0x3311331100000000,0x3300330003000300,0x3303330300000000,0xf8008800f8008800,0x3330330033303300,0xf0ff00fff0f00000,0xff88ff8888888888,0xccfcccfcfcfcfcfc,0x88008800ff008800,0x20f020f020f020f0,0xffffddddffff0000,0x22222222f2f2f2f2,0x22222222ff22ff22,0xccccfcfc0000f0f0,0x22f222f222f222f2,0xb000b000b0b0b0b0,0x4fff4fff44444444,0xff44ff4444444444,0xa000a000ff00ff00,0xffff5fffffff0000,0x5fff5fff4ccc4ccc,0x80a080a080a080a0,0xdc00dc00ff00ff00,0x7350735073507350,0x70f070f000000000,0x80008000f0f0f0f0,0x73f373f350f050f0,0x3030303020002000,0x8a008a00aa00aa00,0xbabababaaaaaaaaa,0x30303030ff30ff30,0x3030303000300030,0xa8008800a8008800,0xc0c0c0c0f0c0f0c0,0x88008800aa008800,0xc080c080ffaaffaa,0xc080c080c080c080,0xf0a00000f0a0,0xf0a0f0a0,0xffaaffaa0000ffaa,0xffaaffaa0f0a0f0a,0xfcecccccfceccccc,0xcc88cc88fca8fca8,0xfaf0faf0c8c0c8c,0xfcdcccccfcdccccc,0xf050f050fffff050,0x3fbf3fbf00aa00aa,0xaa00aaffff00aa,0xcc44cc44fc54fc54,0xddccddcc00000000,0xa8fc88cca8fc88cc,0x105030f0105030f0,0x5010f0305010f030,0xfabaf030fabaf030,0xddd0ccc0ddd0ccc,0x5fff0fff00000000,0xf050f050f0f0f0f0,0xcf00cf00df00df00,0x33ff33ff22aa22aa,0xf030f030a020a020,0xfcf0fcf0a8a0a8a,0xff33ff33aa22aa22,0xc000c000d000d000,0x30f030f020f020f0,0x33f333f322f222f2,0x30f030f010501050,0xf030f03050105010,0xcf00cf00efaaefaa,0xf030f030fabafaba,0xf0000000faaa,0xa020a020f030f030,0x55dd55dd00cc00cc,0xf575f575f030f030,0xd500d500d500d500,0x80aa80aa80aa80aa,0x8a8a8a8ababababa,0xff00ff00cf00cf00,0xcf00cf00ff30ff30,0x30ff30ff00cc00cc,0xff33ff33cf00cf00,0xcf00cf00,0x7500750055005500,0x20aa20aa00aa00aa,0xcf00cf00ff00cf00,0x2faf2faf00000000,0x30f0000030f00000,0xffffffff30f030f0,0xcc00cc00fcf0fcf0,0xf030f030fffff030,0xf030f0300000f030,0xb0a0b0a0b0a0b0a0,0xc0f0c0f0f0f0f0f0,0x30003000f0f0f0f0,0x33003300ffff3300,0x30300000f0f0,0xee00ee00ff00ff00,0x4040404050505050,0xcc33cc33ff00ff00,0xd050d050f050f050,0x3bbb3bbb0aaa0aaa,0x88a888a888a888a8,0xcfffcccccfffcccc,0x8ccc8ccc88888888,0xfff0fffff00ff00,0xf000f000f000,0xcfc0ccc0cfc0ccc,0xf3003300f3003300,0xfff0ccc0ccc0ccc,0xcc0ccc0cff0fcc0c,0x2aa22aa02aa22aa,0xf0c0f0c0c0c0c0c0,0x7070707070507050,0x8ccc8ccc8c8c8c8c,0x22aa22aa00aa22aa,0xe0eeeee0e0eeeee,0xdfdfdfdf00000000,0xddffddff00000000,0x22002200220022,0xdd00dd0000000000,0x22222222,0x2222222222002200,0xf4f44444f4f44444,0xdc00dc00dc00dc,0x1030103010301030,0xaa00aa00,0xddffddffcccccccc,0xfaf0aa00faf0aa00,0xa00aa000a00aa00,0xc0d0c0d0c0d0c0d0,0xccddccdd00000000,0xffeeffeecccccccc,0x500050f0f0f0f0,0xf0fa00aaf0fa00aa,0xfaaaf000faaaf000,0xa000f000a000f000,0xa0a0f0f0a0a0f0f0,0xf555f000f555f000,0x8888888800000000,0x44444444cccccccc,0x50005000f000f000,0xaa00aa00000000,0xfaaafaaaf000f000,0x3030303020202020,0xc0c0c0c0d0d0d0d0,0x2200220033003300,0x3f003f003f003f00,0x80808080aaaaaaaa,0xc000c000ff00ff00,0x7575757500000000,0x3030303030003000,0x3000300030303030,0xf0cffcc0f0cffcc,0xf0fc00ccf0fc00cc,0x1100110011001100,0x7755775500000000,0x3000f0003000f000,0xfcccf000fcccf000,0x8888aaaa8888aaaa,0xf000f00030003000,0xf000f000fcccfccc,0xaa0aaa0aaa0aaa0a,0xf0f0f000f0f0f0,0xaaaaaaaa0a0a0a0a,0xaaaaaaaaaaaa,0xceceeeeececeeeee,0x5454444454544444,0xfc00cc00fc00cc,0xcfccffcccfccffcc,0x5500550000000000,0xcc00cccccccccc,0x88888888aa88aa88,0xaaa0aaa0a0a0a0a,0x4444444455554444,0xcc00cc00ff00cc,0xfafafafafafafafa,0xff220000ff220000,0xdd000000dd0000,0x44cc000044cc0000,0xcc440000cc440000,0xfc30fc30fc30fc30,0xfc000000fc0000,0xfffcff00fffcff00,0xfcfcfc00fcfcfc,0xf8f8f0f0f8f8f0f0,0xff88ff00ff88ff00,0xfc00f000fc00f0,0x22aaaaaa22aaaaaa,0xfcf0f0f0fcf0f0f0,0xccc00000ccc00000,0x3330fff03330fff0,0xcfcc0f00cfcc0f00,0xc0cc0000c0cc0000,0xf0faf0f0f0faf0f0,0xfc00fc00fc00fc00,0x33000000330000,0xf0000000f0000,0xff0cff0cff0cff0c,0x22f2222222f22222,0xf2ff2222f2ff2222,0xffd0ffd0ffd0ffd0,0x2f222f222f222f22,0xffa00000ffa00000,0xff5f0000ff5f0000,0xfdfdccccfdfdcccc,0xf000faaaf000faaa,0xfff05550fff05550,0xaaa00000aaa0,0xaa0aaaaaaa0aaaaa,0xa00aaaa0a00aaaa,0x808888808088888,0xcc00ccc0cc00ccc0,0x8800888888008888,0xffa0ffa0ffa0ffa0,0xffff0a0affff0a0a,0xf0f05050f0f05050,0xff00ffaaff00ffaa,0xf3f0f3f0f3f0f3f0,0xf0f0c0c0f0f0c0c0,0xff00cc00ff00cc,0xfff00000fff0,0xff000f00ff000f00,0xa0a0aaaaa0a0aaaa,0xf0f0fff0f0f0fff0,0xf0f000f0f0f000f0,0xffffccccffffcccc,0xffffff00ffffff00,0xf000ff00f000ff00,0xcccc0000cccc,0xffffaa00ffffaa00,0xaa000000aa00,0x88cc88cc88cc88cc,0xf5f0f5f0f5f0f5f0,0xffff5500ffff5500,0x550000005500,0x3333222233332222,0xf0f0a0a0f0f0a0a0,0xff00aa00ff00aa00,0xff005500ff005500,0xaaaaffaaaaaaffaa,0xaaaa00aaaaaa00aa,0xdfdf0000dfdf0000,0xfdfd0000fdfd0000,0xecec0000ecec0000,0xcece0000cece0000,0xff30fff0ff30fff0,0xcc0c0000cc0c0000,0xcccf0000cccf0000,0xccfc0000ccfc0000,0xc0cccc00c0cccc,0x808080808080808,0x202020202020202,0x4c4c4c4c4c4c4c4c,0xa8a8a8a8a8a8a8a8,0xf0c0f0c0f0c0f0c,0xf0fcf0fcf0fcf0fc,0xc0c00000c0c00000,0xff0f0000ff0f0000,0x8333833380008000,0xa0500000f0f00000,0x5faaffaa0f0affaa,0x7770777f888f888,0x8ff08f008ff08f00,0xa0550000ffff0000,0x5faa5faa0f0a0f0a,0xc363c363c040c040,0xf3f30323f0f00000,0x599959995aaa5aaa,0x8fff8fff00700070,0x70000000ffff0000,0x70007000ffff7000,0x8f008f00ff70ff70,0x3333333303000300,0xf777f777f050f050,0xf8880000ffff0000,0xf888f888fffff888,0xf888f8880000f888,0x7070700070707000,0x88808880fff0888,0x7000700077777000,0xf888f8888888f888,0xd111d111d000d000,0xf202f222f202f222,0x4ccc4ccc5fff4ccc,0x8080808080a080a0,0x8a008a00ba30ba30,0x8a008a00cfcf8a00,0x4fcf4fcf00000000,0xaaa0aaa0a0a0aaa,0x70f070f050f070f0,0xc080c080f0f0f0f0,0xfcecccccf0a00000,0x33333333f0a0f0a0,0x50a050a050a050a0,0xffffcfdfffff0000,0xf3b3333300000000,0xfcfc0c8cfcfc0c8c,0xc0c0c0c0c0e0c0e0,0xfaf0c8c0c8c0c8c,0xc040c040f050c040,0xc040c040f0f0f0f0,0xccccccccfcfefcfe,0x30ba30ba000030ba,0x30b030b000a030b0,0x30ba30ba00aa30ba,0xfafa0aaaf0f00000,0x9a009a009a009a00,0x6500650065006500,0xefbaefbaefbaefba,0x4510451045104510,0x4530453045304530,0x75ff75ff45004500,0xcc88cc88efaaefaa,0xbaccbaccbaccbacc,0x30bb30bb20aa20aa,0x30ff30ffcf00cf00,0xc040c040d050d050,0x3333333310101010,0xd050d050ffffd050,0x30b030b020a020a0,0x9a5a9a5a9a5a9a5a,0x8a0a8a0abafabafa,0x3373337310501050,0xcf0fcf0f30f030f0,0xfc70fc70dc50dc50,0xffff0fcff0f00000,0x7373737370507050,0xc033c033c000c000,0x99009900aa00aa00,0x6600660055005500,0xf8880000faaa0000,0x5333533350005000,0xa333a333a000a000,0xf0f050f0f0f00000,0x1222122212221222,0x5aaa5aaa00000000,0x5ccc4ccc5ccc4ccc,0xb333b333b000b000,0x8880888faaafaaa,0x3bbb3bbb3aaa3aaa,0xc444c444f555c444,0x7fff7fff50005000,0xf3f3033300000000,0xf232a222f232a222,0xaaa0aaaa000a000,0xa000a0000aaa0aaa,0xccc0cccc000c000,0xc000c0000ccc0ccc,0x7700770075007500,0xf232f222f232f222,0xf8a8f888f8a8f888,0xf2a2f222f2a2f222,0xf888f888faaaf888,0x7000700050007000,0x8f008f00af008f00,0xd050d050f050d050,0xffffffff70007000,0x8f00ff008f00ff00,0x7000ff007000ff00,0xff00ff0070007000,0xff00ff008f008f00,0x5050707050507070,0xff70ff7070707070,0x70007070707070,0x7733773377007700,0x80008000f000f000,0x70f070f000f000f0,0x77f777f700f000f0,0xb888b888b888b888,0x88888888bb88bb88,0x88bb88bb88888888,0xf8880000f8880000,0x777000007770000,0x7444744474447444,0xf8888888f8888888,0x7777777770007000,0x8f888f88ff88ff88,0x88008800f800f800,0xf0808080f0808080,0xf080f08080808080,0xd000d000ff00ff00,0xdd22dd22dd22dd22,0xcc00cc00ff22ff22,0x22ff0000ffff0000,0xdd00dd000000dd00,0xdddddddd22222222,0xd000d000f000f000,0xef22ef22ef22ef22,0xdd11dd11dd00dd00,0x4fff4fff00000000,0xb000b000f0f0f0f0,0xbbb0bbb00000000,0xf444f44444444444,0xf040f04040404040,0xdf00df00cc00cc00,0xdf5fdf5fcc00cc00,0x5fdf5fdf00cc00cc,0xb300b300a000a000,0x80808080a0a08080,0x23230000ffff0000,0xdcdcdcdcdc00dc00,0x2323232323002300,0xdcdcdcdcffffdcdc,0xdcdcdcdc0000dcdc,0x7373737373007300,0x8c8c8c8cffff8c8c,0x73ff73ff00000000,0x23af23af00000000,0x73ff73ff50505050,0x7350735050505050,0xdc00dc0050005000,0xaf8c8c8caf8c8c8c,0xdcdcdcdcdc50dc50,0x7373737373507350,0x8c8c8c8caf8caf8c,0xafaf8c8c8c8c8c8c,0xdcdcdcdc5050dcdc,0x66cc66cc66cc66cc,0xf8f08800f8f08800,0x20002000f0f0f0f0,0x73f373f300000000,0x55ff55ffaa00aa00,0x2000200030303030,0xa0000000f0f0,0x75ff75ff30303030,0x55fff5ff0000f0f0,0xf5ff55fff0f00000,0xbf3fbf3faa00aa00,0xba30aa00ba30aa00,0x80008000a000a000,0x40c040c050f050f0,0x54cc54cc54cc54cc,0x88008800a800a800,0x3075307500000000,0xcc88cc88ffffcc88,0x33220000ffff0000,0x33223322ffff3322,0x3322332200003322,0x30203020f0a0f0a0,0x3f7f3f7f00000000,0xc4ccccc0c4ccccc,0xccccccccfcecfcec,0x33770000ffff0000,0xccddccccffffcccc,0xcc88cccc0000cccc,0xffaacc88cc88cc88,0x33223322ffaa3322,0xfcdcf050fcdcf050,0xf050f050c040c040,0xf050f050fcdcfcdc,0xc8ccccc0c8ccccc,0xccccccccc040c040,0xccccccccfcdcfcdc,0xfffff050f050f050,0xf050f0500000f050,0x30ba30ba00000000,0x30ba30ba,0x30ba00aa30ba00aa,0xaa00aa30ba30ba,0xfc54fc54cc44cc44,0xff55cc44cc44cc44,0x7530753055005500,0x80c080c0a0f0a0f0,0x5fff5fff55005500,0x88cc88cca8fca8fc,0x88cc88ccaaff88cc,0xef00cf00ef00cf00,0x10f030f010f030f0,0x4500cf004500cf00,0xefaacf00efaacf00,0xbafa30f0bafa30f0,0xd000c000d000c000,0xd050c000d050c000,0x66666666cccccccc,0xdc00dc00fc00fc00,0x55aa55aaff00ff00,0xefaaefaacf00cf00,0x1050105030f030f0,0xc000c000d500d500,0xcf00cf008a008a00,0x30ff30ff20aa20aa,0x30f030f020a020a0,0xcf0fcf0f8a0a8a0a,0xc000c000d050d050,0xf030f030f020f020,0xccc0ccc4ccc4ccc,0xccc0ccc08880888,0xcf00cf00ef00ef00,0x30f030f010f010f0,0xcf00cf0045004500,0x30f030f0bafabafa,0x33003300aaaaaaaa,0xd000d000c000c000,0xdf00df00cf00cf00,0x20f020f030f030f0,0xdd0ddd0dcc0ccc0c,0x4ccc4ccc0ccc0ccc,0x20a020a030f030f0,0x8a008a00cf00cf00,0xd500d500c000c000,0xdf55df55cf00cf00,0xd050d050c000c000,0x75f575f530f030f0,0x88808880ccc0ccc,0xbf00bf00aa00aa00,0xc000c000ff00c000,0xef20ef20ef20ef20,0x8a008a00ff00ff00,0x7575757544444444,0x8a8a8a8aff8aff8a,0x8a8a8a8affff8a8a,0xff30ff30cf00cf00,0x75ff000075ff0000,0x30ff0000ffff0000,0xcf00cf000000cf00,0xba00ba00aa00aa00,0xaa20aa20aa00aa00,0xfc30fc30ff30ff30,0x30ba30bababababa,0xffffffffd050d050,0x22aa0000ffff0000,0x22aa22aaffaaffaa,0x22aa22aaffff22aa,0x75f5000075f50000,0x30f00000ffff0000,0xc000c030f030f0,0x30f030f0ffff30f0,0x70f070f050505050,0xdd11dd11cc00cc00,0xf030f030c000c000,0x32fa22aa32fa22aa,0xa8a08800a8a08800,0x33cc33cc00cc00cc,0xfaba0000faba0000,0xf0300000ffff0000,0xf070f07050505050,0x99aa99aa99aa99aa,0x88aa88aabbaabbaa,0x88888888bbaabbaa,0x3333333300220022,0x7755775544444444,0x88aa88aaffaaffaa,0x88aa88aaffff88aa,0xccffccff33003300,0x7050705050505050,0x88bb88bb88aa88aa,0x7050f0507050f050,0xd050f050d050f050,0xd000d00050005000,0x70507050f050f050,0xf555f555c444c444,0xaaa0aaa08880888,0xa000a000a222a222,0xf050f050d050d050,0xf050f05070507050,0xfc30fc30ff00ff00,0x2aaa2aaa0aaa0aaa,0xaa2aaa2aaa0aaa0a,0x2222222233223322,0xaaa0aaafaaafaaa,0xa0afaaa0a0afaaa,0xfafa0aaafafa0aaa,0xa0a0aaa0a0a0aaa,0xaaa0aaaffaaffaa,0xaaa0aaaffff0aaa,0xc000c000ffffc000,0xc0cfccc0c0cfccc,0xccc0cccffff0ccc,0xa8888888a8888888,0xa0f0a0f0a0a0a0a0,0xf0f000f0f0f00000,0xfff0ffff0f0f0f0,0xafa0aaa0afa0aaa,0xf000c000f000c000,0xf000c000c000c000,0xa000a000aaaaa000,0xaaa0aaa00000aaa,0xc000c000ccccc000,0xccc0ccc00000ccc,0xccc0ccccccc0ccc,0xff0fcc0ccc0ccc0c,0xa0a0b0b0a0a0b0b0,0x8aa88aa08aa88aa,0x888a88aa888a88aa,0xfcdcdcdcfcdcdcdc,0x5070707050707070,0x7050707070507070,0x55aa55aaaaaaaaaa,0x33aa33aaaaaaaaaa,0x33cc33cccccccccc,0xdcdcdcdcdcfcdcfc,0x7070707050705070,0x7050705070707070,0xdcccdcccdcdcdcdc,0x5050707070707070,0xf030f030f030f0,0x5050f050f050f050,0xdcdcdcdcfcfcdcdc,0xdd00dd00ff00dd00,0x8a8a8a8aaaaa8a8a,0xf0c0f0c0f0f0f0c0,0xf030f030f000f030,0x88aa88aaaaaa88aa,0xf050f0505050f050,0x77007700,0x88ff88ff00000000,0xff77ff77ff00ff00,0xbb88bb88bb88bb88,0xbbbbbbbb88888888,0x88888888f8f8f8f8,0xff888888ff888888,0x88ff888888ff8888,0x7777777777007700,0xe0e0e0e000000000,0x10f010f010f010f0,0xee00ee0000000000,0x11ff11ff00000000,0x10101010f0f0f0f0,0x11001100ff00ff00,0xee0eee0eee0eee0e,0xeeeeeeee0e0e0e0e,0xeeeeee00eeeeee,0xee00eeeeee00eeee,0xee00eeeeeeeeee,0xeeeeeeeeee00ee00,0xeeeeeeee00ee00ee,0xee00ee00eeeeeeee,0xeeeeeeee0000eeee,0x2020202000000000,0x2f002f002f002f00,0xd0d0d0d000000000,0x2200220000000000,0xdd00dd00,0x22ff22ff00000000,0xff22ff00ff22ff00,0xdd00ff00dd00ff00,0xff00ff00ff22ff22,0xff00ff00dd00dd00,0x22002200ff00ff00,0xeeeeeeee22222222,0x2202220222022202,0x2222222202020202,0x22222200222222,0x2200222222002222,0xff22ff2222222222,0x22002222222222,0xdddddddddd00dd00,0x2222222200220022,0x22ff22ff22222222,0x2200220022222222,0xb0b0b0b000000000,0x40f040f040f040f0,0xbb00bb0000000000,0x44ff44ff00000000,0x40404040f0f0f0f0,0x44004400ff00ff00,0x44f444f444f444f4,0x44444444f4f4f4f4,0xff444444ff444444,0x44ff444444ff4444,0xbbbbbbbbbb00bb00,0x44444444ff44ff44,0x44ff44ff44444444,0x44444444ffff4444,0x7f7f7f7f00000000,0xec00ec00ec00ec00,0xecececec00000000,0xff5fff5f00000000,0xdfccdfccdfccdfcc,0xa0ffa0ff00000000,0xececececcccccccc,0x5f005f00ff00ff00,0xdfdfdfdfcccccccc,0x2020a0a02020a0a0,0x20202020a0a0a0a0,0xa0a0a0a080808080,0xa0a0a0a020202020,0xa0a0a000a0a0a0,0xa000a0a0a000a0a0,0xa000a0a0a0a0a0,0xa0a0a0a0a000a000,0xa0a0a0a000a000a0,0xa0a0a0a00000a0a0,0xffdcffdcffdcffdc,0xdcdc0000dcdc0000,0x2323000023230000,0xffffffffdcdcdcdc,0xdcdcdcdc,0x8c008c008c008c00,0xefccefccefccefcc,0xaf00af0000000000,0x50ff50ff00000000,0xefefefefcccccccc,0x50005000ff00ff00,0xaf8caf8caf8caf8c,0x50dc50dc50dc50dc,0xdcdc5050dcdc5050,0xdcdcdcdc50505050,0xafafafaf8c8c8c8c,0x50505050dcdcdcdc,0xff505050ff505050,0x50ff505050ff5050,0xff50ff5050505050,0xafafafafaf00af00,0x50505050ff50ff50,0x50ff50ff50505050,0x50505050ffff5050,0x77ff000077ff0000,0xffffffff88008800,0xe0c0e0c0e0c0e0c0,0xeecceecc00000000,0x1133113300000000,0xb030b030b030b030,0x8c0c8c0c8c0c8c0c,0x50f050f000000000,0xaf0faf0f00000000,0x50f0f0f050f0f0f0,0xeecceecccccccccc,0x50f050f0f0f0f0f0,0xcccccccc88008800,0xf0f0f0f050f050f0,0xffff55ffffff0000,0xeac0eac0eac0eac0,0x2a002a002a002a00,0x2200aa002200aa00,0xeecceeccaa00aa00,0x22002200aa00aa00,0xaa00aa0088008800,0xaa00aa00eecceecc,0xaa00aa0022002200,0xaa00aa00faf0faf0,0xaa00aa000a000a00,0xaa00aa000000aa00,0x3f2a3f2a3f2a3f2a,0x3322000033220000,0xccdd0000ccdd0000,0xffffffff33223322,0x33223322,0x3322ffaa3322ffaa,0x33223322ffaaffaa,0xffaaffaacc88cc88,0xffaaffaa33223322,0xffaa0f0affaa0f0a,0x50f0f00050f0f0,0xcc88cc8800000000,0x440044cccccccc,0xffaa000000000000,0x550000ffff0000,0xc0e0c0e0c0e0c0e0,0xcceeccee00000000,0xf0500000f0500000,0xffddffddcccccccc,0xa000a0f0f0f0f0,0xc0eac0eac0eac0ea,0xcceeccee00aa00aa,0xaa00aacceeccee,0xaa00aaf0faf0fa,0xd0c0d0c0d0c0d0c0,0x2030203020302030,0x2233223300000000,0xa0f0a0f000000000,0xeeffeeffcccccccc,0x50005000f0f0f0f0,0xd5c0d5c0d5c0d5c0,0xddcc5500ddcc5500,0xddccddcc55005500,0xaaffaaff88cc88cc,0x55005500ddccddcc,0x55005500f5f0f5f0,0x55005500ffff5500,0xe0e0c0c0e0e0c0c0,0x1010303010103030,0xee00cc00ee00cc00,0x1100330011003300,0xddccffccddccffcc,0xa0f000f0a0f000f0,0xeaeac0c0eaeac0c0,0xbaba3030baba3030,0xeeaacc00eeaacc00,0x5544ffcc5544ffcc,0xaaee00ccaaee00cc,0xbbaa3300bbaa3300,0xaafa00f0aafa00f0,0xd0d0c0c0d0d0c0c0,0x2020303020203030,0xdd00cc00dd00cc00,0x2200330022003300,0xeeccffcceeccffcc,0x50f000f050f000f0,0xd5d5c0c0d5d5c0c0,0x7575303075753030,0xdd55cc00dd55cc00,0xaa88ffccaa88ffcc,0x55dd00cc55dd00cc,0x7755330077553300,0x55f500f055f500f0,0xe0e0e0e0c0c0c0c0,0x1010101030303030,0xee00ee00cc00cc00,0x1100110033003300,0xaf00af000f000f00,0xcc88cc88cc00cc00,0x3322332233003300,0xddccddccffccffcc,0xa0f0a0f000f000f0,0xeaeaeaeac0c0c0c0,0x2a2a2a2a00000000,0xbabababa30303030,0x8a8a8a8a00000000,0xeeaaeeaacc00cc00,0x22aa22aa00000000,0xaa88aa8800000000,0x55445544ffccffcc,0xaaeeaaee00cc00cc,0xaa22aa2200000000,0xbbaabbaa33003300,0x88aa88aa00000000,0xaafaaafa00f000f0,0xaa0aaa0a00000000,0xaaaaaaaaff00ff00,0x3f3f3f3f2a2a2a2a,0xcfcfcfcf8a8a8a8a,0xffccffccaa88aa88,0xccffccff88aa88aa,0x33003300220022,0xff0fff0faa0aaa0a,0xcc00cc0088008800,0xffccffcceecceecc,0xf000f050f050f0,0xc0c0c0c0e0e0e0e0,0x3030303010101010,0xcc00cc00ee00ee00,0x3300330011001100,0xffccffccddccddcc,0xf000f0a0f0a0f0,0xc0c0c0c0eaeaeaea,0x30303030babababa,0xcc00cc00eeaaeeaa,0xffccffcc55445544,0xcc00ccaaeeaaee,0x33003300bbaabbaa,0xf000f0aafaaafa,0xd0d0d0d0c0c0c0c0,0x2020202030303030,0xdd00dd00cc00cc,0x88008800cc00cc00,0xeecceeccffccffcc,0x50f050f000f000f0,0xd5d5d5d5c0c0c0c0,0x7575757530303030,0xaa88aa88ffccffcc,0x7755775533003300,0x55f555f500f000f0,0xd5d5d5d500000000,0x3f003f0000000000,0xc0ffc0ff00000000,0xbfbfbfbfaaaaaaaa,0xff3fff3fff00ff00,0xffc0c0c0ffc0c0c0,0xc0ffc0c0c0ffc0c0,0xffc0ffc0c0c0c0c0,0x3f3f3f3f3f003f00,0xc0c0c0c0ffc0ffc0,0xc0ffc0ffc0c0c0c0,0xc0c0c0c0ffffc0c0,0xef00ef00ef00ef00,0xffffffff8a8a8a8a,0xbaaabaaabaaabaaa,0xaa8aaa8aaa8aaa8a,0xcf000000cf000000,0x30ff000030ff0000,0x8a8aaaaa8a8aaaaa,0xcf00ff00cf00ff00,0xff30ff30ff00ff00,0xaaaaaaaa8a8a8a8a,0x20202020aaaaaaaa,0x30003000ff00ff00,0xff303030ff303030,0x30303000303030,0x30ff303030ff3030,0x3000303030003030,0xff30ff3030303030,0x30003030303030,0xcfcfcfcfcf00cf00,0x30ff30ff30303030,0xffffffff22aa22aa,0xcf0f0000cf0f0000,0xbbffbbffaaaaaaaa,0x5577557700000000,0xa2a0a2a0a2a0a2a,0x5040504050405040,0xf0c0f0c000000000,0xf3f0f3f00000000,0xffccffcc0f0c0f0c,0x220022aaaaaaaa,0x300030f0f0f0f0,0xffccffcc0000ffcc,0x50d050d050d050d0,0x55dd55dd00000000,0xf0300000f0300000,0xfcf00000fcf0000,0x880088aaaaaaaa,0xc000c0f0f0f0f0,0xcc00ccf0fcf0fc,0xcc00ccffff00cc,0xffffffff88aa88aa,0x2a0a2a0a2a0a2a0a,0xc0f0c0f000000000,0x3f0f3f0f00000000,0xbbaabbaaaaaaaaaa,0xaaaaaaaabbaabbaa,0xaaaaaaaa88aa88aa,0x22002200aaaaaaaa,0xffffccffffff0000,0xffccffcc33003300,0x33003300f3f0f3f0,0xd0d05050d0d05050,0xdd005500dd005500,0x88aa00aa88aa00aa,0xc0f000f0c0f000f0,0x7070505070705050,0x7700550077005500,0x22aa00aa22aa00aa,0x30f000f030f000f0,0xf333f000f333f000,0xc000f000c000f000,0xd0d0d0d050505050,0x8a8a8a8a0a0a0a0a,0xcf00cf000f000f00,0xc0f0c0f000f000f0,0xc0c0f0f00000f0f0,0xccfcccfc00f000f0,0x5050505070707070,0x5500550077007700,0xff0fff0fcc0ccc0c,0xaa00aa22aa22aa,0xf000f030f030f0,0x50505050d0d0d0d0,0x55005500dd00dd00,0xaa00aa88aa88aa,0xf000f0c0f0c0f0,0xf000f0ccfcccfc,0x2a2a2a2a0a0a0a0a,0xc000c000f000f0,0x3f003f000f000f00,0xaabbaabbaaaaaaaa,0xfaaafaaa00000000,0xffffffff0aaa0aaa,0xafffafff00000000,0xaaaaaaa0aaaaaaa,0xccccccc0ccccccc,0xfaaafaaaaaaaaaaa,0xaaaaaaaaa000a000,0xccccccccc000c000,0xaaaaaaaa0aaa0aaa,0xeeceeeceeeceeece,0x55f555f500000000,0xccfcccfc00000000,0xa000a0aaaaaaaa,0xffcfffcfcccccccc,0xf000f0ffff00f0,0xfa00aa00fa00aa00,0xfff0ff0000f0f0,0xcecececeeeeeeeee,0xf500f50055005500,0xdcdcdcdccccccccc,0x8c8c8c8ccccccccc,0xaf00af00ff00ff00,0xa8a8a8a888888888,0xaa0aaa0aaaaaaaaa,0xa0aaa0aa00aa00aa,0xeeeeeeeecececece,0x55005500f500f500,0x4444444454545454,0xcc00cc00fc00fc,0xaa00aaa0aaa0aa,0xffccffcccfcccfcc,0xcceeeeeecceeeeee,0xaa888888aa888888,0xf0c0c0c0f0c0c0c0,0xeecceeeeeecceeee,0x50f0505050f05050,0x88aa888888aa8888,0xc0f0c0c0c0f0c0c0,0x3322332222222222,0xf0a0f0a0a0a0a0a0,0xcceecceeeeeeeeee,0x22aa22aaaaaaaaaa,0xaa88aa8888888888,0xaa0aaa0a0a0a0a0a,0xeeeeeeeeeecceecc,0x5050505050f050f0,0xbbbbbbbbbbaabbaa,0x1111111111001100,0xeeeeeeeecceeccee,0x50505050f050f050,0x4444444455445544,0xeecceecceeeeeeee,0x50f050f050505050,0xc0f0c0f0c0c0c0c0,0xfaaafaaafafafafa,0xc000c000c0c0c0c0,0xccc0ccc0c0c0c0c,0xf0f0f00000f0f0,0xcccceeeeeeeeeeee,0xf0f0505050505050,0xff00550055005500,0xaaaa888888888888,0xff00cc00cc00cc00,0xaaaa00aa00aa00aa,0xccccffccffccffcc,0xf0f000f000f000f0,0xeeeeeeeecccceeee,0x50505050f0f05050,0x55005500ff005500,0xeeeeeeeeffffeeee,0xffccffccffffffcc,0xaa00aaaaaa00aa,0xcc00cc000000cc00,0xffccffccccccffcc,0xf000f0f0f000f0,0x2222000022220000,0xa0a0a0a0,0xaa000000aa000000,0x3300000033000000,0xa0a0a0aaaaaaaaa,0x5050505000000000,0xf000f000000000]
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
def s0s:=Packed.states g_in2 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [3]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x6a6a6a6a6a6a6a6a
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,8,32,64]
def s1_QM:List Nat:=[1,4,16,0x80]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 15 4 4 16 0x1111 0xffff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (_:Nat):Nat×Nat:=(65536,65536)
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0x1a1a1a1a1a1a1a1a
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,8,16]
def s2_QM:List Nat:=[1,4,32,64,0x80]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 1 31 3 5 32 0x421 0x7fff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (_:Nat):Nat×Nat:=(65536,65536)
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:Nat:=0x2c2c2c2c2c2c2c2c
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s3_s_0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[4,8,32]
def s3_QM:List Nat:=[1,2,16,64,0x80]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 1 31 3 5 32 0x421 0x7fff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (_:Nat):Nat×Nat:=(65536,65536)
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0x1af01af01af01af0
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s4_B s2_B s2_L (by decide+kernel)
theorem s4_s_1:SliceProp true s4_R s4_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s4_B s0_B s0_L (by decide+kernel)
theorem s4_s_2:SliceProp true s4_R s4_T (0x3333333333333333,4,[2,0,3],false):=mkSlice (w:=0) s4_B s1_B s1_L (by decide+kernel)
theorem s4_s_3:SliceProp true s4_R s4_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s4_B s3_B s3_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0x8888888888888888,3,[2,3],false),(0x3333333333333333,4,[2,0,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s4_s_0
 · exact s4_s_1
 · exact s4_s_2
 · exact s4_s_3
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[16,32,64,0x80,0x200,0x800,0x1000]
def s4_QM:List Nat:=[1,2,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 4 4 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (_:Nat):Nat×Nat:=(65536,65536)
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_5:=s4s 1 [15]
set_option maxHeartbeats 0 in
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T:Nat:=0x6e6e6e6e6e6e6e6e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s5_B s0_B s0_L (by decide+kernel)
def s5_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[2,4,8,32,64]
def s5_QM:List Nat:=[1,16,0x80]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 8 0x1249 0x7fff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (_:Nat):Nat×Nat:=(65536,65536)
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0x9898989898989898
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s6_B s0_B s0_L (by decide+kernel)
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
def s6_code (_:Nat):Nat×Nat:=(65536,65536)
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [7]
set_option maxHeartbeats 0 in
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T:Nat:=0x3cdc3cdc3cdc3cdc
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s7_B s5_B s5_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,4,[1,3,0],true):=mkSlice (w:=4) s7_B s6_B s6_L (by decide+kernel)
theorem s7_s_2:SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s7_B s1_B s1_L (by decide+kernel)
theorem s7_s_3:SliceProp true s7_R s7_T (0x5500550055005500,3,[1,2],false):=mkSlice (w:=8) s7_B s0_B s0_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[1,3,0],true),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5500550055005500,3,[1,2],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
 · exact s7_s_2
 · exact s7_s_3
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,6,7,10,11,12,13],[0,1,5,8,9,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[4,8,16,64,0x80,0x400,0x800,0x1000,0x2000]
def s7_QM:List Nat:=[1,2,32,0x100,0x200,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (_:Nat):Nat×Nat:=(65536,65536)
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_5:=s7s 1 [15]
set_option maxHeartbeats 0 in
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T:Nat:=0x2e2e2e2e2e2e2e2e
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
def s8_Z:List SliceD:=[]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=fun _ h=>by cases h
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide+kernel)
def s8_PM:List Nat:=[2,4,8,32]
def s8_QM:List Nat:=[1,16,64,0x80]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 0x1111 0xffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (_:Nat):Nat×Nat:=(65536,65536)
def s8s:=Packed.states g_in3 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_2:=s8s 1 [7]
set_option maxHeartbeats 0 in
theorem s8_l_2:LevelN true s8_T 2 s8_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 0 [0]) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T:Nat:=0xadecadecadecadec
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0x3300330033003300,3,[0,2],true):=mkSlice (w:=8) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0xff00ff00ff00ff00,4,[2,1,0],true):=mkSlice (w:=8) s9_B s2_B s2_L (by decide+kernel)
theorem s9_s_2:SliceProp true s9_R s9_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_3:SliceProp true s9_R s9_T (0x5555555555555555,3,[1,3,2],false):=mkSlice (w:=0) s9_B s8_B s8_L (by decide+kernel)
def s9_Z:List SliceD:=[(0x3300330033003300,3,[0,2],true),(0xff00ff00ff00ff00,4,[2,1,0],true),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,3,[1,3,2],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
 · exact s9_s_2
 · exact s9_s_3
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,6,7,8,10,11,13,15],[0,1,4,9,12,14])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[4,8,32,64,0x80,0x100,0x400,0x800,0x2000,0x8000]
def s9_QM:List Nat:=[1,2,16,0x200,0x1000,0x4000]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s9s:=Packed.states g_in4 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 2 [0x30a289455e26]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 4 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
def s9_x_3:=toC16 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3:2=s9_d_3.length:=rfl
def s9_d_4:=s9s 3 [0x50bde1f6d51f]
set_option maxHeartbeats 0 in
theorem s9_l_4:LevelN true s9_T 4 s9_d_4:=levelStep_fast (nl:=2) (nx:=s9_x_3) (s9h 2 4 [14]) s9_cfg s9_l_3 s9_n_3 rfl (by decide+kernel)
def s9_x_4:=toC16 s9_d_4
set_option maxHeartbeats 0 in
theorem s9_n_4:3=s9_d_4.length:=rfl
def s9_d_5:=s9s 1 [15]
set_option maxHeartbeats 0 in
theorem s9_l_5:LevelN true s9_T 5 s9_d_5:=levelStep_fast (nl:=3) (nx:=s9_x_4) (s9h 2 4 [2]) s9_cfg s9_l_4 s9_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T:Nat:=0x2828282828282828
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s10_B s0_B s0_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[8,32]
def s10_QM:List Nat:=[1,2,4,16,64,0x80]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 63 2 6 64 65 0xfff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (_:Nat):Nat×Nat:=(65536,65536)
def s10s:=Packed.states g_in3 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [7]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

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
def s11_code (_:Nat):Nat×Nat:=(65536,65536)
def s11s:=Packed.states g_in3 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [7]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0x38daf00038daf00
def s12_R:List Nat:=[0,1,2,3,4]
def s12_E:List (Nat×Nat×Nat):=[(0,12,13),(1,17,19),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0x404040404040404,3,[3,4],false):=mkSlice (w:=2) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4],false):=mkSlice (w:=6) s12_B s10_B s10_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0xff000000ff0000,3,[2,0,1],true):=mkSlice (w:=16) s12_B s8_B s8_L (by decide+kernel)
theorem s12_s_3:SliceProp true s12_R s12_T (0x4444444444444444,4,[3,4,2],false):=mkSlice (w:=2) s12_B s11_B s11_L (by decide+kernel)
theorem s12_s_4:SliceProp true s12_R s12_T (0xa0a00000a0a0000,3,[1,3],false):=mkSlice (w:=17) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_5:SliceProp true s12_R s12_T (0x8080808080808080,3,[3,4],false):=mkSlice (w:=7) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_6:SliceProp true s12_R s12_T (0xf0f00000f0f0000,4,[1,3,0],true):=mkSlice (w:=16) s12_B s6_B s6_L (by decide+kernel)
theorem s12_s_7:SliceProp true s12_R s12_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_8:SliceProp true s12_R s12_T (0xffff0000ffff0000,6,[3,2,1,0],true):=mkSlice (w:=16) s12_B s9_B s9_L (by decide+kernel)
theorem s12_s_9:SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s12_B s4_B s4_L (by decide+kernel)
theorem s12_s_10:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,6,[0,3,4,1],false):=mkSlice (w:=0) s12_B s7_B s7_L (by decide+kernel)
theorem s12_s_11:SliceProp true s12_R s12_T (0xa0a0a0a0a0a0a0a,4,[3,1,4],false):=mkSlice (w:=1) s12_B s1_B s1_L (by decide+kernel)
def s12_Z:List SliceD:=[(0x404040404040404,3,[3,4],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4],false),(0xff000000ff0000,3,[2,0,1],true),(0x4444444444444444,4,[3,4,2],false),(0xa0a00000a0a0000,3,[1,3],false),(0x8080808080808080,3,[3,4],false),(0xf0f00000f0f0000,4,[1,3,0],true),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xffff0000ffff0000,6,[3,2,1,0],true),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,3,4,1],false),(0xa0a0a0a0a0a0a0a,4,[3,1,4],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(8,[(3,0,2)]),(8,[(1,0,2)]),(9,[]),(10,[]),(8,[(3,0,3)]),(11,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[8,9,10,11,13,15,16,18,19,23,24,25],[0,1,2,3,4,5,6,7,12,14,17,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[0x100,0x200,0x400,0x800,0x2000,0x8000,0x10000,0x40000,0x80000,0x800000,0x1000000,0x2000000]
def s12_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x1000,0x4000,0x20000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 15 15 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (65540,9) else (65536,9)) else (65539,8)) else (28,7)) else (bif bt v 6 then (25,7) else (23,7))) else (bif bt v 5 then (bif bt v 6 then (22,7) else (18,7)) else (bif bt v 6 then (12,7) else (11,7)))) else (bif bt v 4 then (bif bt v 5 then (10,6) else (8,6)) else (bif bt v 5 then (2,6) else (1,6)))) else (bif bt v 3 then (bif bt v 4 then (6,5) else (4,5)) else (9,4))) else (bif bt v 2 then (bif bt v 3 then (7,4) else (5,4)) else (65544,3))) else (bif bt v 1 then (bif bt v 2 then (65542,3) else (65537,3)) else (65541,2)))
def s12s:=Packed.states g_in5 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [0x76e13645]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 15 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide+kernel)
def s12_x_3:=toC16 s12_d_3
set_option maxHeartbeats 0 in
theorem s12_n_3:1=s12_d_3.length:=rfl
def s12_d_4:=s12s 14 [0x1c84c8e49a18e21a55,0xaa268a78d69352bfe1,0x14f23879aa23932a58,0x21a650f314f54650f3,0x6bc26cca76e3714f54,0xd2a84d88688d9943cc,0x5476e5532910]
set_option maxHeartbeats 0 in
theorem s12_l_4:LevelN true s12_T 4 s12_d_4:=levelStep_fast (nl:=1) (nx:=s12_x_3) (s12h 2 15 [0xffa]) s12_cfg s12_l_3 s12_n_3 rfl (by decide+kernel)
def s12_x_4:=toC16 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4:14=s12_d_4.length:=rfl
abbrev s12L5:=LevelN true s12_T 5
theorem s12g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s12_T 4 15 15 14 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s12_PM s12_QM s12_C16 s12_K16 s12_t.perms s12_x_4 Wp hs=true):s12L5 Wp:=levelStep_fast (nl:=14) (nx:=s12_x_4) hs s12_cfg s12_l_4 s12_n_4 rfl h
def s12d5_0:=s12s 40 [0xf05bf858a5b2c55459,0xd104725d1af105d2c5,0x7285d2c7105d1021a5,0x647edae3f0c7545d0c,0x1327a578fc84ca175b,0xe8d7902ea59942efc2,0x4b51f886902e91c902,0xb65d4b7545d2c7205d,0xbf86565b32b545954d,0xbf04f23b544d32bf05,0x5d54dba5d4b9545d23,0x38cba1c62365d6dfd0,0x798719746b7417453c,0x9623f6e11faa4bb2e8,0x9339746b7c13db8c7e,0x71]
set_option maxHeartbeats 0 in
theorem s12l5_0:s12L5 s12d5_0:=s12g5 (s12h 18 15 [0x97ad52344500eadd55,0]) (by decide+kernel)
def s12d5_1:=s12s 40 [0x9a4bca89a4b8dca3f,0x743f446cba4d3e0bdf,0xe5d0f30fd2e8a787e9,0x88e49aa88e49e1fa4c,0x8a1d43cca15d2f47aa,0x1e7a0ae773e09e1e6a,0x687988d95c53c46c9e,0x513453d513c53d5683,0xd2f7417453fc13c53d,0xea1e6ab41d4437415,0x6cda1e635e575421ba,0xae1e6a826cdaa86bc2,0xb5504d88d9b443446c,0x175b9d5165504d8869,0x10d2e8d7996975ba55,0x35e47a5d329545d32d,0xe8799359744348f4ba,0x26b11b2]
set_option maxHeartbeats 0 in
theorem s12l5_1:s12L5 s12d5_1:=s12g5 (s12h 23 20 [0x25fbfa64fef3ff4025,0x6aea5d7f4]) (by decide+kernel)
def s12d5_2:=s12s 25 [0x545d5497e5c54dd65d,0xbc46cba1e665e5d4c1,0x9d5bbd51655376970c,0x43cd508d9d43cd50d7,0x8688d9d453d508d9b,0x971537997553789755,0x537b975bd5517551dd,0x397859fc13ccc55135,0x513b3d7c4c52da6193,0x3b2f7c4c713b3d7c4c,0xf3e0b677a2765e2671,13]
set_option maxHeartbeats 0 in
theorem s12l5_2:s12L5 s12d5_2:=s12g5 (s12h 13 19 [0x34ff3eff7efbe9faa,0xc3fa8]) (by decide+kernel)
def s12_d_5:=(s12d5_0 ++ (s12d5_1 ++ s12d5_2))
theorem s12_l_5:s12L5 s12_d_5:=(LevelN_append s12l5_0 (LevelN_append s12l5_1 s12l5_2))
def s12_x_5:=toC16 s12_d_5
set_option maxHeartbeats 0 in
theorem s12_n_5:105=s12_d_5.length:=by decide+kernel
abbrev s12L6:=LevelN true s12_T 6
theorem s12g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s12_T 5 15 15 105 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s12_PM s12_QM s12_C16 s12_K16 s12_t.perms s12_x_5 Wp hs=true):s12L6 Wp:=levelStep_fast (nl:=105) (nx:=s12_x_5) hs s12_cfg s12_l_5 s12_n_5 rfl h
def s12d6_0:=s12s 40 [0xfaa105d2820ba58a3b,0xfc31c7e23c17fe082,0xa88174a102e9098fe3,0xd3bf1f90f05ff840be,0xba4763f32b1daa0c5,0x4177c242ffc485f549,0x1fb7d8fc38d517438f,0xbff038cbe35a3f4bb,0x743f741749a47c1c7e,0xf7c17fe07e97d507e9,0xfd03f29a0ba53417c3,0x7c214a1748e47e35e3,0x281365d5450baa8a1]
set_option maxHeartbeats 0 in
theorem s12l6_0:s12L6 s12d6_0:=s12g6 (s12h 109 15 [0x4abd76825ea82caa59,0x7d64cde6f95a3bd6d0,0x5b04ea5a26f99afc88,0xc844c4b248da1ab50c,0x20b456485282a88482,0xcd065fa68698950d21,0xe7a88344fe57873d1,0x1110b]) (by decide+kernel)
def s12d6_1:=s12s 40 [0xf05f085f85f085545d,0x46cbe507e7723f085,0xa78fc53f417c46c7fa,0x55a0baab417d0682e8,0xc682ffcd05f09bd05d,0x50d797d5202ea648ff,0x11b2f8798fc3cd517d,0x364d10d1faa10d2faa,0xd5447a5d5465a5d541,0x35e5d5465e5d26b545,0x5d542365d0f3545d54,0x430e5d0e5545d5421a,0x84d9748fc7e7823f5,0xf0e5f85f23f09b2e9e,0xe5f05]
set_option maxHeartbeats 0 in
theorem s12l6_1:s12L6 s12d6_1:=s12g6 (s12h 156 68 [0xd6a3401eeb73dcd773,0x781ada8c49f0358c4d,0xa0f39ea70c3b128872,0x8863ddd740e75dcc98,0x315c8b6adcce28114e,0xa941373649618fbe84,0x952b004310dc0d741d,0xdb439c982d2568ad15,0x18fb95c80424d2b925,0x5c849d4a0f635b81a0,0x959da94c068430fbe9,0x2ded4cc]) (by decide+kernel)
def s12d6_2:=s12s 17 [0x2f1988fceec7c2ce3f,0xc13b2f7c13b2fa61fc,0x4ce5f26df85f13b1f7,0xe09e77bf0be4ce3ff8,0x5ff02365ff09965ff9,0x1e1bfcbe58e3ff0dfa]
set_option maxHeartbeats 0 in
theorem s12l6_2:s12L6 s12d6_2:=s12g6 (s12h 41 112 [0x5d38e95a5a511505b5,0xd96b40571a063d1143,0xe1ceaec5b59e359b79,0xe6fb]) (by decide+kernel)
def s12_d_6:=(s12d6_0 ++ (s12d6_1 ++ s12d6_2))
theorem s12_l_6:s12L6 s12_d_6:=(LevelN_append s12l6_0 (LevelN_append s12l6_1 s12l6_2))
def s12_x_6:=toC16 s12_d_6
set_option maxHeartbeats 0 in
theorem s12_n_6:97=s12_d_6.length:=by decide+kernel
def s12_d_7:=s12s 21 [0xe187e3123f203f103f,0xfd1f8718fc2747e907,0x807fa07e10a3f283f0,0x4d8f426c7ea87aa87e,0xfcccc7e30e3f0e51f8,0x3c0ffe0]
set_option maxHeartbeats 0 in
theorem s12_l_7:LevelN true s12_T 7 s12_d_7:=levelStep_fast (nl:=97) (nx:=s12_x_6) (s12h 177 15 [0xa1eb57822751d4567a,0x648f3b44ea23d6cf53,0xc46228285724f9dcab,0x4715c771346cc14ee9,0x25f9b6d4c25e82490c,0xc6319c8b2adb3c225f,0x24b1cfd6b4aec59816,0xbbc2e702f9265c9817,0xd679f22da1ea76a7a8,0xe7da2e447a9d77f57e,0xac363a5d266191699c,0x6e65d443ecafcb500b,0xab36d0b47d3b4ebabb,0x28472e]) s12_cfg s12_l_6 s12_n_6 rfl (by decide+kernel)
def s12_x_7:=toC16 s12_d_7
set_option maxHeartbeats 0 in
theorem s12_n_7:21=s12_d_7.length:=rfl
def s12_d_8:=s12s 1 [31]
set_option maxHeartbeats 0 in
theorem s12_l_8:LevelN true s12_T 8 s12_d_8:=levelStep_fast (nl:=21) (nx:=s12_x_7) (s12h 15 15 [0x4492495c99e87a]) s12_cfg s12_l_7 s12_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 9 := lowSearch s12_B s12_l_8 (by decide +kernel)

def s13_T:Nat:=0x2ac82ac82ac82ac8
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xa0a0a0a0a0a0a0a0,3,[1,3],false):=mkSlice (w:=5) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s13_B s8_B s8_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000]
def s13_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 2 [0x15b414d62152a]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 3 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
def s13_x_3:=toC16 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3:2=s13_d_3.length:=rfl
def s13_d_4:=s13s 3 [0x1a07ca0fd61b]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=2) (nx:=s13_x_3) (s13h 2 3 [6]) s13_cfg s13_l_3 s13_n_3 rfl (by decide+kernel)
def s13_x_4:=toC16 s13_d_4
set_option maxHeartbeats 0 in
theorem s13_n_4:3=s13_d_4.length:=rfl
def s13_d_5:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_5:LevelN true s13_T 5 s13_d_5:=levelStep_fast (nl:=3) (nx:=s13_x_4) (s13h 2 3 [2]) s13_cfg s13_l_4 s13_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T:Nat:=0x8282828282828282
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,3,[1,2],true):=mkSlice (w:=1) s14_B s0_B s0_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],true)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,7],[0,2,3,4,5,6])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,0x80]
def s14_QM:List Nat:=[1,4,8,16,32,64]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 1 63 2 6 64 65 0xfff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (_:Nat):Nat×Nat:=(65536,65536)
def s14s:=Packed.states g_in3 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [7]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T:Nat:=0xbcbcbcbcbcbcbcbc
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s15_B s0_B s0_L (by decide+kernel)
def s15_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,5,7],[0,1,6])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[4,8,16,32,0x80]
def s15_QM:List Nat:=[1,2,64]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 7 5 3 8 0x1249 0x7fff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (_:Nat):Nat×Nat:=(65536,65536)
def s15s:=Packed.states g_in3 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 1 [7]
set_option maxHeartbeats 0 in
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T:Nat:=0x382038203820382
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xaaaaaaaaaaaaaaaa,4,[3,1,2],true):=mkSlice (w:=1) s16_B s15_B s15_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s16_B s14_B s14_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[3,1,2],true),(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,7,8,9],[0,2,3,4,5,6,10,11,12,13,14,15])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,0x80,0x100,0x200]
def s16_QM:List Nat:=[1,4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 2 2 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 5 [0xf3808b9348f071d629,0x4945f90]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 2 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
def s16_x_3:=toC16 s16_d_3
set_option maxHeartbeats 0 in
theorem s16_n_3:5=s16_d_3.length:=rfl
def s16_d_4:=s16s 4 [0x60f87e8f8718fd61f]
set_option maxHeartbeats 0 in
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nl:=5) (nx:=s16_x_3) (s16h 4 2 [13]) s16_cfg s16_l_3 s16_n_3 rfl (by decide+kernel)
def s16_x_4:=toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4:4=s16_d_4.length:=rfl
def s16_d_5:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_5:LevelN true s16_T 5 s16_d_5:=levelStep_fast (nl:=4) (nx:=s16_x_4) (s16h 2 2 [0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T:Nat:=0x808a808a808a808a
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
def s17_Z:List SliceD:=[]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=fun _ h=>by cases h
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide+kernel)
def s17_PM:List Nat:=[2,8,0x80,0x8000]
def s17_QM:List Nat:=[1,4,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (_:Nat):Nat×Nat:=(65536,65536)
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 0 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:Nat:=0x8afa8afa8afa8afa
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
def s18_Z:List SliceD:=[]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=fun _ h=>by cases h
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide+kernel)
def s18_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x8000]
def s18_QM:List Nat:=[1,4,0x100,0x400,0x1000,0x2000,0x4000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 0 0 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (_:Nat):Nat×Nat:=(65536,65536)
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 0 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T:Nat:=0x8a0ddd008a0ddd0
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,5,7),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x30003000300030,3,[0,4],true):=mkSlice (w:=4) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0x8888000088880000,3,[2,3],false):=mkSlice (w:=19) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xf000f000f000f0,4,[4,1,0],true):=mkSlice (w:=4) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s19_B s3_B s3_L (by decide+kernel)
theorem s19_s_4:SliceProp true s19_R s19_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s19_B s5_B s5_L (by decide+kernel)
theorem s19_s_5:SliceProp true s19_R s19_T (0xf000f000f000f00,3,[4,0,1],true):=mkSlice (w:=8) s19_B s8_B s8_L (by decide+kernel)
theorem s19_s_6:SliceProp true s19_R s19_T (0x3030303030303030,4,[3,0,4],true):=mkSlice (w:=4) s19_B s15_B s15_L (by decide+kernel)
theorem s19_s_7:SliceProp true s19_R s19_T (0xcccc0000cccc0000,4,[0,2,3],false):=mkSlice (w:=18) s19_B s10_B s10_L (by decide+kernel)
theorem s19_s_8:SliceProp true s19_R s19_T (0xa0a0a0a0a0a0a0a0,3,[1,4,3],false):=mkSlice (w:=5) s19_B s8_B s8_L (by decide+kernel)
theorem s19_s_9:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,6,[1,2,4,3],false):=mkSlice (w:=1) s19_B s13_B s13_L (by decide+kernel)
theorem s19_s_10:SliceProp true s19_R s19_T (0xff00ff00ff00ff00,4,[4,2,0,1],true):=mkSlice (w:=8) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_11:SliceProp true s19_R s19_T (0x3333333333333333,6,[2,0,4,3],false):=mkSlice (w:=0) s19_B s16_B s16_L (by decide+kernel)
theorem s19_s_12:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,4,[3,1,0,4],false):=mkSlice (w:=0) s19_B s17_B s17_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x30003000300030,3,[0,4],true),(0x8888000088880000,3,[2,3],false),(0xf000f000f000f0,4,[4,1,0],true),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0x8888888888888888,4,[2,3,4],false),(0xf000f000f000f00,3,[4,0,1],true),(0x3030303030303030,4,[3,0,4],true),(0xcccc0000cccc0000,4,[0,2,3],false),(0xa0a0a0a0a0a0a0a0,3,[1,4,3],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,4,3],false),(0xff00ff00ff00ff00,4,[4,2,0,1],true),(0x3333333333333333,6,[2,0,4,3],false),(0xf0f0f0f0f0f0f0f,4,[3,1,0,4],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
 · exact s19_s_2
 · exact s19_s_3
 · exact s19_s_4
 · exact s19_s_5
 · exact s19_s_6
 · exact s19_s_7
 · exact s19_s_8
 · exact s19_s_9
 · exact s19_s_10
 · exact s19_s_11
 · exact s19_s_12
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(9,[(0,1,2)]),(9,[(2,1,3)]),(9,[(0,1,3)]),(9,[(0,1,2),(3,4,0)]),(9,[(2,1,3),(0,1,2)]),(11,[(0,1,2)]),(11,[(2,1,2)])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[4,6,7,8,10,11,12,14,15,21,23,27],[0,1,2,3,5,9,13,16,17,18,19,20,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[16,64,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x200000,0x800000,0x8000000]
def s19_QM:List Nat:=[1,2,4,8,32,0x200,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 20 20 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65539,7) else (29,7)) else (bif bt v 6 then (28,7) else (23,7))) else (bif bt v 5 then (65536,6) else (39,6))) else (bif bt v 4 then (bif bt v 5 then (38,6) else (30,6)) else (bif bt v 5 then (21,6) else (15,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (14,6) else (13,6)) else (bif bt v 5 then (11,6) else (9,6))) else (bif bt v 4 then (12,5) else (10,5)))) else (bif bt v 2 then (bif bt v 3 then (8,4) else (5,4)) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (65544,2)))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_4:=s19s 21 [0x70c920690c91cb2078,0x104cd2e063904c7416,0x6c26f205c2c909d2e,0x92594cf205c16709d2,0x1ca42e592c9f055085,0x165c0c7a2ce4de40d8,0xe1e1902e3828f485f1,0xc0c91cb3c53c104d12,0x970cd44f4b84de78a5,0xf7a69]
set_option maxHeartbeats 0 in
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s19h 1 20 [13]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide+kernel)
def s19_x_4:=toC16 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4:21=s19_d_4.length:=rfl
abbrev s19L5:=LevelN true s19_T 5
theorem s19g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 4 20 20 21 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_4 Wp hs=true):s19L5 Wp:=levelStep_fast (nl:=21) (nx:=s19_x_4) hs s19_cfg s19_l_4 s19_n_4 rfl h
def s19d5_0:=s19s 40 [0x2079209aa5d707205d,0x3a86490c4790e50c9,0x40ba18e4311d431c01,0x9d207c0013a40f84e2,0x1873e04e90c47c0e50,0x48262e09f902e84e90,0x648f4b24817480d897,0xd43942103c8e5902e1,0x409a2ce40ba1ca43c1,0x842188f24135cba2ce,0xf83a998902eb84902e,0xe90b8f485c217480c3,0x3c71e9e3f82e8b4902,0xdc347ee163f2cb205d,0xb1fb879e4935367116,0x8ec61cae1ca476574d,0x2668fc]
set_option maxHeartbeats 0 in
theorem s19l5_0:s19L5 s19d5_0:=s19g5 (s19h 35 20 [0xfad4d383da7d723e80,0x48ea204d53ea65cff6,0x1f55072e]) (by decide+kernel)
def s19d5_1:=s19s 31 [0x4e93c27472cbc4de3f,0x3f4c2d65e7111f8b38,0x38b593c72c5acbce26,0xcf14b89ba3f4cf1f8b,0xcb7152f0e593797872,0xc3947bcae1ca27a5b1,0x9be4f16726f27a6f8f,0x8fc4f7116dc5c7e2ce,0xea27a5d1ef1872bb8c,0xfc219a9744f5c6cba1,0xe3de5d3cb71d2a9e18,0xd34fc1747bdc7cba58,0x2688f]
set_option maxHeartbeats 0 in
theorem s19l5_1:s19L5 s19d5_1:=s19g5 (s19h 17 25 [0x7effebbeee012de94,0xff00a2f008efbdfcf0,0x497]) (by decide+kernel)
def s19_d_5:=(s19d5_0 ++ s19d5_1)
theorem s19_l_5:s19L5 s19_d_5:=(LevelN_append s19l5_0 s19l5_1)
def s19_x_5:=toC16 s19_d_5
set_option maxHeartbeats 0 in
theorem s19_n_5:71=s19_d_5.length:=by decide+kernel
abbrev s19L6:=LevelN true s19_T 6
theorem s19g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 5 20 20 71 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_5 Wp hs=true):s19L6 Wp:=levelStep_fast (nl:=71) (nx:=s19_x_5) hs s19_cfg s19_l_5 s19_n_5 rfl h
def s19d6_0:=s19s 40 [0xf8648fc4782e84105d,0xc9205d4e1205d0c71,0xe902e46205d0c7205d,0x117439481740102e84,0x65d0840ba4061cba43,0x8fc8782efc205d2066,0x3647e9ca3f4e31fb90,0xc8c5e6b116c394d16d,0x7e77e3f3c9179e48fd,0xd8fc8ed217d32c7ea0,0x2f8c3a42b872a42b91,0xdc45f0e509d2f8009d,0x8fdc947e13a30e5f09,0x16b2fb93]
set_option maxHeartbeats 0 in
theorem s19l6_0:s19L6 s19d6_0:=s19g6 (s19h 93 20 [0x5f5a5e4b90ef904e80,0x26d0bad1f9027d7738,0xfb4a87adb75386d79f,0xa51d37d865d55b31ac,0x2a02b432e8e5598351,0xa359aeafe695957d]) (by decide+kernel)
def s19d6_1:=s19s 40 [0xcbf885acbe1ca2d65f,0x3f16d1db948ec61c5a,0xc11fa738fdcb47ee56,0x8f872c7e3623f4c3f3,0x570e5085b3cd1e8e5,0x78bc59c5e2ce3f0e5f,0x3bb1f84c45b4d71fb9,0x4f4be30fe0ae6623f,0xbb487b4821744f47e1,0x58fc20fc5a47e103d4,0xdccc7ee62373cb1b9e,0x6a3b10f1ff81f89d8f,0x1cdc76e]
set_option maxHeartbeats 0 in
theorem s19l6_1:s19L6 s19d6_1:=s19g6 (s19h 75 65 [0xa9c99211d4659a5e45,0x52a32b43d19099da90,0x6a46636ee5d8f5dd0f,0x9519d57c54d214a54d,0x9ab2b63534dcd214ba,0x283486212d34a]) (by decide+kernel)
def s19d6_2:=s19s 6 [0xe7e0ba3de3f1eff05f,0x658fcb1fc1749cc7a4,1]
set_option maxHeartbeats 0 in
theorem s19l6_2:s19L6 s19d6_2:=s19g6 (s19h 15 87 [0x34c50e1abeecb34343,5]) (by decide+kernel)
def s19_d_6:=(s19d6_0 ++ (s19d6_1 ++ s19d6_2))
theorem s19_l_6:s19L6 s19_d_6:=(LevelN_append s19l6_0 (LevelN_append s19l6_1 s19l6_2))
def s19_x_6:=toC16 s19_d_6
set_option maxHeartbeats 0 in
theorem s19_n_6:86=s19_d_6.length:=by decide+kernel
def s19_d_7:=s19s 27 [0x3f343f203d203f103d,0xfc2747e907e187e312,0x10a3f183f0e31f8b58,0x1f84d8fdce47e807e,0x7e30e3fc43f0e51f8,0x1f9998fd10fd3a47e1,0x1e07e59a3f73b1ffc]
set_option maxHeartbeats 0 in
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nl:=86) (nx:=s19_x_6) (s19h 122 20 [0x96b50a800b0aeb02eb,0xb05dc68b416a28298,0x61c814fc2b000be98f,0x579b4912c264e95d5,0x91ecc14a5815ba945,0xd917e5143a689e2c8a,0x53209dfab2ad0da87c,0x4c9ad033230721d978,0x589e314e233e629]) s19_cfg s19_l_6 s19_n_6 rfl (by decide+kernel)
def s19_x_7:=toC16 s19_d_7
set_option maxHeartbeats 0 in
theorem s19_n_7:27=s19_d_7.length:=rfl
def s19_d_8:=s19s 1 [31]
set_option maxHeartbeats 0 in
theorem s19_l_8:LevelN true s19_T 8 s19_d_8:=levelStep_fast (nl:=27) (nx:=s19_x_7) (s19h 16 20 [0x16ab]) s19_cfg s19_l_7 s19_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 9 := lowSearch s19_B s19_l_8 (by decide +kernel)

def s20_T:Nat:=0x8f808f808f808f8
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s20_B s8_B s8_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[8,16,32,64,0x80,0x800]
def s20_QM:List Nat:=[1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (_:Nat):Nat×Nat:=(65536,65536)
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 1 [15]
set_option maxHeartbeats 0 in
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T:Nat:=0xacecacecacecacec
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
def s21_Z:List SliceD:=[]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=fun _ h=>by cases h
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide+kernel)
def s21_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s21_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x4000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 0 0 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (_:Nat):Nat×Nat:=(65536,65536)
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 1 [15]
set_option maxHeartbeats 0 in
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 0 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T:Nat:=0x88a8f7a088a8f7a0
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xc000c000c000c00,3,[0,4],true):=mkSlice (w:=10) s22_B s0_B s0_L (by decide+kernel)
theorem s22_s_1:SliceProp true s22_R s22_T (0x2222222222222222,3,[2,3,4],false):=mkSlice (w:=1) s22_B s8_B s8_L (by decide+kernel)
theorem s22_s_2:SliceProp true s22_R s22_T (0xf000f000f000f00,4,[4,0,1],true):=mkSlice (w:=8) s22_B s1_B s1_L (by decide+kernel)
theorem s22_s_3:SliceProp true s22_R s22_T (0xaa00aa00aa00aa00,4,[4,2,1],true):=mkSlice (w:=9) s22_B s2_B s2_L (by decide+kernel)
theorem s22_s_4:SliceProp true s22_R s22_T (0xaaaaaaaaaaaaaaaa,6,[1,2,4,3],false):=mkSlice (w:=1) s22_B s9_B s9_L (by decide+kernel)
theorem s22_s_5:SliceProp true s22_R s22_T (0xa0a0a0a0a0a0a0a,4,[1,4,3],false):=mkSlice (w:=1) s22_B s6_B s6_L (by decide+kernel)
theorem s22_s_6:SliceProp true s22_R s22_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s22_B s8_B s8_L (by decide+kernel)
theorem s22_s_7:SliceProp true s22_R s22_T (0xffff0000ffff,4,[2,3,0,1],false):=mkSlice (w:=0) s22_B s21_B s21_L (by decide+kernel)
theorem s22_s_8:SliceProp true s22_R s22_T (0xa000a000a000a00,3,[1,4],true):=mkSlice (w:=9) s22_B s0_B s0_L (by decide+kernel)
theorem s22_s_9:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s22_B s18_B s18_L (by decide+kernel)
theorem s22_s_10:SliceProp true s22_R s22_T (0xcc00cc00cc00cc00,4,[4,2,0],true):=mkSlice (w:=10) s22_B s2_B s2_L (by decide+kernel)
theorem s22_s_11:SliceProp true s22_R s22_T (0x3333333333333333,4,[0,2,3,4],false):=mkSlice (w:=0) s22_B s20_B s20_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xc000c000c000c00,3,[0,4],true),(0x2222222222222222,3,[2,3,4],false),(0xf000f000f000f00,4,[4,0,1],true),(0xaa00aa00aa00aa00,4,[4,2,1],true),(0xaaaaaaaaaaaaaaaa,6,[1,2,4,3],false),(0xa0a0a0a0a0a0a0a,4,[1,4,3],false),(0x3030303030303030,3,[0,3,4],false),(0xffff0000ffff,4,[2,3,0,1],false),(0xa000a000a000a00,3,[1,4],true),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xcc00cc00cc00cc00,4,[4,2,0],true),(0x3333333333333333,4,[0,2,3,4],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[5,7,8,9,10,12,13,14,15,19,21,23,27,31],[0,1,2,3,4,6,11,16,17,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[32,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x80000000]
def s22_QM:List Nat:=[1,2,4,8,16,64,0x800,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 12 12 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65537,3) else (8,3)) else (bif bt v 2 then (7,3) else (5,3))) else (bif bt v 1 then (65544,2) else (65541,2)))
def s22s:=Packed.states g_in5 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_5:=s22s 4 [0x1db9e8dc4346e4d63b,0x3bd]
set_option maxHeartbeats 0 in
theorem s22_l_5:LevelN true s22_T 5 s22_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s22h 2 12 [27]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide+kernel)
def s22_x_5:=toC16 s22_d_5
set_option maxHeartbeats 0 in
theorem s22_n_5:4=s22_d_5.length:=rfl
def s22_d_6:=s22s 6 [0x98fd3a47ee7e3f543f,0x2cd1ffc1f99]
set_option maxHeartbeats 0 in
theorem s22_l_6:LevelN true s22_T 6 s22_d_6:=levelStep_fast (nl:=4) (nx:=s22_x_5) (s22h 9 12 [0xbef70a06]) s22_cfg s22_l_5 s22_n_5 rfl (by decide+kernel)
def s22_x_6:=toC16 s22_d_6
set_option maxHeartbeats 0 in
theorem s22_n_6:6=s22_d_6.length:=rfl
def s22_d_7:=s22s 1 [31]
set_option maxHeartbeats 0 in
theorem s22_l_7:LevelN true s22_T 7 s22_d_7:=levelStep_fast (nl:=6) (nx:=s22_x_6) (s22h 4 12 [0xa9c]) s22_cfg s22_l_6 s22_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T:Nat:=0xaad8aad8aad8aad8
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true):=mkSlice (w:=4) s23_B s2_B s2_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def s23_QM:List Nat:=[1,2,4,32,0x100,0x400,0x1000,0x4000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (_:Nat):Nat×Nat:=(65536,65536)
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 1 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T:Nat:=0x8ada8ada8ada8ada
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xff00ff00ff00ff,4,[1,0,2],false):=mkSlice (w:=0) s24_B s15_B s15_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xff00ff00ff00ff,4,[1,0,2],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,6,7,9,11,15],[0,2,5,8,10,12,13,14])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,8,16,64,0x80,0x200,0x800,0x8000]
def s24_QM:List Nat:=[1,4,32,0x100,0x400,0x1000,0x2000,0x4000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (_:Nat):Nat×Nat:=(65536,65536)
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_4:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T:Nat:=0x88a8d5a088a8d5a0
def s25_R:List Nat:=[0,1,2,3,4]
def s25_E:List (Nat×Nat×Nat):=[(0,4,5),(1,13,15),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0x303000003030,3,[0,3],false):=mkSlice (w:=4) s25_B s0_B s0_L (by decide+kernel)
theorem s25_s_1:SliceProp true s25_R s25_T (0xc000c000c000c00,3,[0,4],true):=mkSlice (w:=10) s25_B s0_B s0_L (by decide+kernel)
theorem s25_s_2:SliceProp true s25_R s25_T (0x3030303030303030,4,[0,4,3],false):=mkSlice (w:=4) s25_B s2_B s2_L (by decide+kernel)
theorem s25_s_3:SliceProp true s25_R s25_T (0xc0c0c0c0c0c0c0c,4,[0,4,3],false):=mkSlice (w:=2) s25_B s6_B s6_L (by decide+kernel)
theorem s25_s_4:SliceProp true s25_R s25_T (0xf000f000f000f00,4,[0,4,1],true):=mkSlice (w:=8) s25_B s5_B s5_L (by decide+kernel)
theorem s25_s_5:SliceProp true s25_R s25_T (0xf0f00000f0f0,4,[1,0,3],false):=mkSlice (w:=4) s25_B s15_B s15_L (by decide+kernel)
theorem s25_s_6:SliceProp true s25_R s25_T (0x333300003333,4,[2,3,0],false):=mkSlice (w:=0) s25_B s3_B s3_L (by decide+kernel)
theorem s25_s_7:SliceProp true s25_R s25_T (0xcc00cc00cc00cc00,4,[4,2,0],true):=mkSlice (w:=10) s25_B s2_B s2_L (by decide+kernel)
theorem s25_s_8:SliceProp true s25_R s25_T (0xcccccccccccccccc,5,[0,2,3,4],false):=mkSlice (w:=2) s25_B s23_B s23_L (by decide+kernel)
theorem s25_s_9:SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false):=mkSlice (w:=4) s25_B s24_B s24_L (by decide+kernel)
def s25_Z:List SliceD:=[(0x303000003030,3,[0,3],false),(0xc000c000c000c00,3,[0,4],true),(0x3030303030303030,4,[0,4,3],false),(0xc0c0c0c0c0c0c0c,4,[0,4,3],false),(0xf000f000f000f00,4,[0,4,1],true),(0xf0f00000f0f0,4,[1,0,3],false),(0x333300003333,4,[2,3,0],false),(0xcc00cc00cc00cc00,4,[4,2,0],true),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s25_s_0
 · exact s25_s_1
 · exact s25_s_2
 · exact s25_s_3
 · exact s25_s_4
 · exact s25_s_5
 · exact s25_s_6
 · exact s25_s_7
 · exact s25_s_8
 · exact s25_s_9
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[5,7,8,10,12,14,15,19,21,23,27,31],[0,1,2,3,4,6,9,11,13,16,17,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[32,0x80,0x100,0x400,0x1000,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x80000000]
def s25_QM:List Nat:=[1,2,4,8,16,64,0x200,0x800,0x2000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 10 10 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65542,5) else (27,5)) else (28,4)) else (bif bt v 3 then (22,4) else (20,4))) else (65544,2)) else (bif bt v 1 then (65541,2) else (65537,2)))
def s25s:=Packed.states g_in5 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_5:=s25s 26 [0x22051743082e9a1059,0x5acba4ea40ba40624b,0xb6685acb64ea68b640,0xc28ae28624b618624,0x4316695dd0c7ee823f,0xa48fdd1c516dd14517,0x34ba4ea2d64f74b1fb,0x7511f93aba796c9d5d,0xaa8fcb345ac9eea63f,0x7571fb]
set_option maxHeartbeats 0 in
theorem s25_l_5:LevelN true s25_T 5 s25_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 10 [0]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide+kernel)
def s25_x_5:=toC16 s25_d_5
set_option maxHeartbeats 0 in
theorem s25_n_5:26=s25_d_5.length:=rfl
def s25_d_6:=s25s 9 [0xe3123b343b203d103d,0x8b58fc9d47e287e187,0x2cd1f]
set_option maxHeartbeats 0 in
theorem s25_l_6:LevelN true s25_T 6 s25_d_6:=levelStep_fast (nl:=26) (nx:=s25_x_5) (s25h 38 10 [0x638be4c4d2b8549595,0x21e58ff11fb96ef5bb,43]) s25_cfg s25_l_5 s25_n_5 rfl (by decide+kernel)
def s25_x_6:=toC16 s25_d_6
set_option maxHeartbeats 0 in
theorem s25_n_6:9=s25_d_6.length:=rfl
def s25_d_7:=s25s 1 [31]
set_option maxHeartbeats 0 in
theorem s25_l_7:LevelN true s25_T 7 s25_d_7:=levelStep_fast (nl:=9) (nx:=s25_x_6) (s25h 5 10 [85]) s25_cfg s25_l_6 s25_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T:Nat:=0x828a828a828a828a
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s26_B s14_B s14_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[1,3,7,9,15],[0,2,4,5,6,8,10,11,12,13,14])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[2,8,0x80,0x200,0x8000]
def s26_QM:List Nat:=[1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (_:Nat):Nat×Nat:=(65536,65536)
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_4:=s26s 1 [15]
set_option maxHeartbeats 0 in
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 1 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T:Nat:=0xacacacacacacacac
def s27_R:List Nat:=[0,1,2]
def s27_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
def s27_Z:List SliceD:=[]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=fun _ h=>by cases h
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide+kernel)
def s27_PM:List Nat:=[4,8,32,0x80]
def s27_QM:List Nat:=[1,2,16,64]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 0 0 15 4 4 16 0x1111 0xffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (_:Nat):Nat×Nat:=(65536,65536)
def s27s:=Packed.states g_in3 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_2:=s27s 1 [7]
set_option maxHeartbeats 0 in
theorem s27_l_2:LevelN true s27_T 2 s27_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 0 [0]) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 3 := lowSearch s27_B s27_l_2 (by decide +kernel)

def s28_T:Nat:=0x3828f8a03828f8a
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0xaaaa0000aaaa0000,4,[3,1,2],true):=mkSlice (w:=17) s28_B s15_B s15_L (by decide+kernel)
theorem s28_s_1:SliceProp true s28_R s28_T (0xaa000000aa0000,3,[1,2],true):=mkSlice (w:=17) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_2:SliceProp true s28_R s28_T (0xff00ff00ff00ff00,4,[4,2,1,0],true):=mkSlice (w:=8) s28_B s21_B s21_L (by decide+kernel)
theorem s28_s_3:SliceProp true s28_R s28_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s28_B s14_B s14_L (by decide+kernel)
theorem s28_s_4:SliceProp true s28_R s28_T (0xaa00aa00aa00aa,4,[4,2,1],true):=mkSlice (w:=1) s28_B s3_B s3_L (by decide+kernel)
theorem s28_s_5:SliceProp true s28_R s28_T (0xff00ff00ff00ff,5,[0,1,2,4],false):=mkSlice (w:=0) s28_B s26_B s26_L (by decide+kernel)
theorem s28_s_6:SliceProp true s28_R s28_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s28_B s16_B s16_L (by decide+kernel)
theorem s28_s_7:SliceProp true s28_R s28_T (0xaa00aa00aa00aa00,3,[4,2,1],true):=mkSlice (w:=9) s28_B s27_B s27_L (by decide+kernel)
def s28_Z:List SliceD:=[(0xaaaa0000aaaa0000,4,[3,1,2],true),(0xaa000000aa0000,3,[1,2],true),(0xff00ff00ff00ff00,4,[4,2,1,0],true),(0xff000000ff0000,4,[0,1,2],false),(0xaa00aa00aa00aa,4,[4,2,1],true),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xaa00aa00aa00aa00,3,[4,2,1],true)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s28_s_0
 · exact s28_s_1
 · exact s28_s_2
 · exact s28_s_3
 · exact s28_s_4
 · exact s28_s_5
 · exact s28_s_6
 · exact s28_s_7
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(3,1,2)]),(6,[(3,1,2),(3,4,0)]),(6,[]),(6,[(0,1,2)]),(6,[(1,1,2)]),(7,[]),(6,[(2,1,2)]),(6,[(3,1,2),(1,4,3)]),(6,[(0,1,2),(1,1,2)])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,3,7,8,9,10,11,15,17,23,24,25],[0,2,4,5,6,12,13,14,16,18,19,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[2,8,0x80,0x100,0x200,0x400,0x800,0x8000,0x20000,0x800000,0x1000000,0x2000000]
def s28_QM:List Nat:=[1,4,16,32,64,0x1000,0x2000,0x4000,0x10000,0x40000,0x80000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 15 15 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65536,6) else (55,6)) else (bif bt v 5 then (54,6) else (48,6))) else (bif bt v 4 then (bif bt v 5 then (47,6) else (39,6)) else (bif bt v 5 then (37,6) else (25,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (17,6) else (12,6)) else (bif bt v 5 then (10,6) else (2,6))) else (bif bt v 4 then (16,5) else (15,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (9,5) else (6,5)) else (7,4)) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (65544,2)))
def s28s:=Packed.states g_in5 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 9 [0x9dd50832063aa1064,0x8c835bc898652a8419,0xf913182ae46412555c,0x2a4eb260929e7914f3]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 15 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
def s28_x_3:=toC16 s28_d_3
set_option maxHeartbeats 0 in
theorem s28_n_3:9=s28_d_3.length:=rfl
abbrev s28L4:=LevelN true s28_T 4
theorem s28g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s28_T 3 15 15 9 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s28_PM s28_QM s28_C16 s28_K16 s28_t.perms s28_x_3 Wp hs=true):s28L4 Wp:=levelStep_fast (nl:=9) (nx:=s28_x_3) hs s28_cfg s28_l_3 s28_n_3 rfl h
def s28d4_0:=s28s 40 [0x7935508206c0c71056,0x415954c2699b8bd516,0x5a209aa840c49b09dc,0x49aeb22f54208f4d83,0x1c3255135d6c5ea854,0x11c31d510328639099,0x9dcd1586b4813431d5,0x75f17a76aa26bae8bc,0x2a4d2775447549de4d,0x1ea788ed5561869544,0x35aaac691adac4d4f1,0x3438f91715562d1349,0x88e93b907e9706b461,0x4979159508e8c360c5,0x430d8317c89cc39158,0x157226aae]
set_option maxHeartbeats 0 in
theorem s28l4_0:s28L4 s28d4_0:=s28g4 (s28h 21 15 [0x28647a6a31aa9aa51a,0x7164a]) (by decide+kernel)
def s28d4_1:=s28s 20 [0x28c591d572262ae44e,0xc495511c49550c3289,0x184d60a8619462d811,0x75497e4e32954473cf,0x9e64d76154474c1544,0x8c5e9ea2f5479a4d54,0xeece2f76517a758f9d,0x1da45]
set_option maxHeartbeats 0 in
theorem s28l4_1:s28L4 s28d4_1:=s28g4 (s28h 8 19 [0x65da7c002dfa]) (by decide+kernel)
def s28_d_4:=(s28d4_0 ++ s28d4_1)
theorem s28_l_4:s28L4 s28_d_4:=(LevelN_append s28l4_0 s28l4_1)
def s28_x_4:=toC16 s28_d_4
set_option maxHeartbeats 0 in
theorem s28_n_4:60=s28_d_4.length:=by decide+kernel
abbrev s28L5:=LevelN true s28_T 5
theorem s28g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s28_T 4 15 15 60 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s28_PM s28_QM s28_C16 s28_K16 s28_t.perms s28_x_4 Wp hs=true):s28L5 Wp:=levelStep_fast (nl:=60) (nx:=s28_x_4) hs s28_cfg s28_l_4 s28_n_4 rfl h
def s28d5_0:=s28s 40 [0x7e58a3f2cf1f88205e,0x417440c497a60fddac,0x9aa8413c407e97438c,0x68fd3847e2a23f5420,0x8e370c720570c91fbb,0xc817484c5e426409e1,0x9aa8813c807e97438,0xc7e9ee3f343125e544,0x778fd3b47ea8d13ddb,0x249e4ee372771892ba,0x16eb07e9748547ea86,0xe1c758ba1c758b7586,0x5b7711faaac4d55589,0x1c61fa]
set_option maxHeartbeats 0 in
theorem s28l5_0:s28L5 s28d5_0:=s28g5 (s28h 52 15 [0x3060a591eee73428a8,0xa3f6164c3ce639164,0xd1410338e3c9310299,0x1aba6ed70]) (by decide+kernel)
def s28d5_1:=s28s 40 [0x5a4f0e3544f0e3185d,0xd2d9348fc6b45e1c63,0x2a0fd278c0fd2e8c0f,0xfb90ff90c2f08e8c2f,0xc2b8928dc494615f90,0xc278c58bc62c613d80,0x47e10aa89ea8613550,0xeea3f3b917bb98fc63,0xf5465a4f55a09fb07e,0xb544f54eee4f5447a4,0x4f545a24f5465e4f26,0xe5544f542364f0f354,0xe79a3f4f31faac44f0,0x1e88fc9e47]
set_option maxHeartbeats 0 in
theorem s28l5_1:s28L5 s28d5_1:=s28g5 (s28h 70 45 [0xaf52e6c1937e304334,0x2d9694ab79c8513090,0x6fb47269c79197142b,0xdd5eb4baf8d9875cb5,0xb14d5d4d285b5050e4,0x3c930780]) (by decide+kernel)
def s28d5_2:=s28s 1 [0xef22f]
set_option maxHeartbeats 0 in
theorem s28l5_2:s28L5 s28d5_2:=s28g5 (s28h 2 70 [0x95fa]) (by decide+kernel)
def s28_d_5:=(s28d5_0 ++ (s28d5_1 ++ s28d5_2))
theorem s28_l_5:s28L5 s28_d_5:=(LevelN_append s28l5_0 (LevelN_append s28l5_1 s28l5_2))
def s28_x_5:=toC16 s28_d_5
set_option maxHeartbeats 0 in
theorem s28_n_5:81=s28_d_5.length:=by decide+kernel
def s28_d_6:=s28s 13 [0xe3123f343f203f103f,0x8c1f87e8fc38c7f587,0x1ca3f542fd03f0851f,0x1887e]
set_option maxHeartbeats 0 in
theorem s28_l_6:LevelN true s28_T 6 s28_d_6:=levelStep_fast (nl:=81) (nx:=s28_x_5) (s28h 117 15 [0xd4e8753403001a01a0,0x6d4d93539828ec8b19,0x1e4c68a264f90fdce9,0x774a085b337b75a7da,0x745fb99294b65d77f,0x15af3e78d0b5d3eb7c,0x129545715e5d176500,0x6edf88134501485290,0x1720f04]) s28_cfg s28_l_5 s28_n_5 rfl (by decide+kernel)
def s28_x_6:=toC16 s28_d_6
set_option maxHeartbeats 0 in
theorem s28_n_6:13=s28_d_6.length:=rfl
def s28_d_7:=s28s 1 [31]
set_option maxHeartbeats 0 in
theorem s28_l_7:LevelN true s28_T 7 s28_d_7:=levelStep_fast (nl:=13) (nx:=s28_x_6) (s28h 8 15 [0x820400]) s28_cfg s28_l_6 s28_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T:Nat:=0x6ac86ac86ac86ac8
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xcc00cc00cc00cc00,3,[0,2],false):=mkSlice (w:=10) s29_B s0_B s0_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0xa0a0a0a0a0a0a0a0,3,[1,3],false):=mkSlice (w:=5) s29_B s0_B s0_L (by decide+kernel)
theorem s29_s_2:SliceProp true s29_R s29_T (0xf000f000f000f000,3,[0,1],false):=mkSlice (w:=12) s29_B s0_B s0_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xcc00cc00cc00cc00,3,[0,2],false),(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xf000f000f000f000,3,[0,1],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
 · exact s29_s_2
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000,0x4000]
def s29_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x8000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 3 3 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (7,3)) else (bif bt v 2 then (4,3) else (3,3))) else (bif bt v 1 then (65544,2) else (65537,2)))
def s29s:=Packed.states g_in4 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 5 [0x9c560c20c03082d334,0xa99560c5a66358410a,0x158310]
set_option maxHeartbeats 0 in
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 3 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide+kernel)
def s29_x_3:=toC16 s29_d_3
set_option maxHeartbeats 0 in
theorem s29_n_3:5=s29_d_3.length:=rfl
def s29_d_4:=s29s 7 [0x860e727ac20a430826,0x62cf2bac188c316993,0x2b10a95d]
set_option maxHeartbeats 0 in
theorem s29_l_4:LevelN true s29_T 4 s29_d_4:=levelStep_fast (nl:=5) (nx:=s29_x_3) (s29h 10 3 [0x197a070d2]) s29_cfg s29_l_3 s29_n_3 rfl (by decide+kernel)
def s29_x_4:=toC16 s29_d_4
set_option maxHeartbeats 0 in
theorem s29_n_4:7=s29_d_4.length:=rfl
def s29_d_5:=s29s 7 [0x61f482e185c30f881f,0x3f46eb0dd]
set_option maxHeartbeats 0 in
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nl:=7) (nx:=s29_x_4) (s29h 7 3 [0xe91a]) s29_cfg s29_l_4 s29_n_4 rfl (by decide+kernel)
def s29_x_5:=toC16 s29_d_5
set_option maxHeartbeats 0 in
theorem s29_n_5:7=s29_d_5.length:=rfl
def s29_d_6:=s29s 1 [15]
set_option maxHeartbeats 0 in
theorem s29_l_6:LevelN true s29_T 6 s29_d_6:=levelStep_fast (nl:=7) (nx:=s29_x_5) (s29h 4 3 [42]) s29_cfg s29_l_5 s29_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T:Nat:=0x6ee06ee06ee06ee
def s30_R:List Nat:=[0,1,2,3]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s30_B s11_B s11_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400]
def s30_QM:List Nat:=[1,16,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (_:Nat):Nat×Nat:=(65536,65536)
def s30s:=Packed.states g_in4 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_4:=s30s 1 [15]
set_option maxHeartbeats 0 in
theorem s30_l_4:LevelN true s30_T 4 s30_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T:Nat:=0xbb0fff00bb0fff0
def s31_R:List Nat:=[0,1,2,3,4]
def s31_E:List (Nat×Nat×Nat):=[(0,22,23),(1,20,22),(2,0,4),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0x5555555555555555,5,[2,3,1,4],false):=mkSlice (w:=0) s31_B s30_B s30_L (by decide+kernel)
def s31_Z:List SliceD:=[(0x5555555555555555,5,[2,3,1,4],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,20,21,23,24,25,27],[0,1,2,3,16,17,18,19,22,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x800000,0x1000000,0x2000000,0x8000000]
def s31_QM:List Nat:=[1,2,4,8,0x10000,0x20000,0x40000,0x80000,0x400000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 1 0x3fff 18 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (_:Nat):Nat×Nat:=(65536,65536)
def s31s:=Packed.states g_in5 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_5:=s31s 1 [31]
set_option maxHeartbeats 0 in
theorem s31_l_5:LevelN true s31_T 5 s31_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s31h 0 1 [0]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T:Nat:=0x808a8a8a808a8a8a
def s32_R:List Nat:=[0,1,2,3,4]
def s32_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,17,25),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true):=mkSlice (w:=1) s32_B s20_B s20_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[1,3,7,9,11,15,17,19,23,31],[0,2,4,5,6,8,10,12,13,14,16,18,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[2,8,0x80,0x200,0x800,0x8000,0x20000,0x80000,0x800000,0x80000000]
def s32_QM:List Nat:=[1,4,16,32,64,0x100,0x400,0x1000,0x2000,0x4000,0x10000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 1 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (_:Nat):Nat×Nat:=(65536,65536)
def s32s:=Packed.states g_in5 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 1 [31]
set_option maxHeartbeats 0 in
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s32h 0 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T:Nat:=0x28fc28fc28fc28fc
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,2,10)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s33_B s10_B s10_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[2,3,4,5,6,7,11,13],[0,1,8,9,10,12,14,15])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[4,8,16,32,64,0x80,0x800,0x2000]
def s33_QM:List Nat:=[1,2,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (_:Nat):Nat×Nat:=(65536,65536)
def s33s:=Packed.states g_in4 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_4:=s33s 1 [15]
set_option maxHeartbeats 0 in
theorem s33_l_4:LevelN true s33_T 4 s33_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s33h 0 1 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T:Nat:=0x388038803880388
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f,4,[0,3,1],false):=mkSlice (w:=0) s34_B s3_B s3_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,3,1],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[8,0x80,0x100,0x200]
def s34_QM:List Nat:=[1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (_:Nat):Nat×Nat:=(65536,65536)
def s34s:=Packed.states g_in4 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_4:=s34s 1 [15]
set_option maxHeartbeats 0 in
theorem s34_l_4:LevelN true s34_T 4 s34_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s34h 0 1 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T:Nat:=0x8380838083808380
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s35_B s5_B s5_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[1,2,0],true)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[0x80,0x100,0x200,0x8000]
def s35_QM:List Nat:=[1,2,4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x4000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (_:Nat):Nat×Nat:=(65536,65536)
def s35s:=Packed.states g_in4 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_4:=s35s 1 [15]
set_option maxHeartbeats 0 in
theorem s35_l_4:LevelN true s35_T 4 s35_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s35h 0 1 [0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T:Nat:=0x8af08af08af08af0
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,8,9),(1,13,15),(2,0,4),(3,1,9)]
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
theorem s36_s_0:SliceProp true s36_R s36_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s36_B s3_B s3_L (by decide+kernel)
def s36_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=by
 intro s hs;simp only [s36_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s36_s_0
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[4,5,6,7,9,11,15],[0,1,2,3,8,10,12,13,14])
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide+kernel)) (by decide+kernel)
def s36_PM:List Nat:=[16,32,64,0x80,0x200,0x800,0x8000]
def s36_QM:List Nat:=[1,2,4,8,0x100,0x400,0x1000,0x2000,0x4000]
def s36_C16:=toC16 s36_t.cuts
def s36_K16:=toC16 (s36_t.kws.map mkKwM)
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s36_PM s36_QM s36_C16 s36_K16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (_:Nat):Nat×Nat:=(65536,65536)
def s36s:=Packed.states g_in4 g_bank 11
def s36h:=Packed.hints s36_code
def s36_d_4:=s36s 1 [15]
set_option maxHeartbeats 0 in
theorem s36_l_4:LevelN true s36_T 4 s36_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s36h 0 1 [0]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T:Nat:=0xbb00bb00bb00bb0
def s37_R:List Nat:=[0,1,2,3]
def s37_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
theorem s37_B:baseOK s37_T s37_R s37_E=true:=by decide+kernel
theorem s37_s_0:SliceProp true s37_R s37_T (0x5555555555555555,4,[2,3,1],false):=mkSlice (w:=0) s37_B s11_B s11_L (by decide+kernel)
def s37_Z:List SliceD:=[(0x5555555555555555,4,[2,3,1],false)]
theorem s37_Z_ok:∀ s ∈ s37_Z,SliceProp true s37_R s37_T s:=by
 intro s hs;simp only [s37_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s37_s_0
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[],[[]],[4,5,7,8,9,11],[0,1,2,3,6,10,12,13,14,15])
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide+kernel)) (by decide+kernel)
def s37_PM:List Nat:=[16,32,0x80,0x100,0x200,0x800]
def s37_QM:List Nat:=[1,2,4,8,64,0x400,0x1000,0x2000,0x4000,0x8000]
def s37_C16:=toC16 s37_t.cuts
def s37_K16:=toC16 (s37_t.kws.map mkKwM)
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s37_PM s37_QM s37_C16 s37_K16:=mkDagCfg s37_B s37_tp (by decide+kernel)
def s37_code (_:Nat):Nat×Nat:=(65536,65536)
def s37s:=Packed.states g_in4 g_bank 11
def s37h:=Packed.hints s37_code
def s37_d_4:=s37s 1 [15]
set_option maxHeartbeats 0 in
theorem s37_l_4:LevelN true s37_T 4 s37_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s37h 0 1 [0]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T:Nat:=0x88a288a288a288a2
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,1,9)]
theorem s38_B:baseOK s38_T s38_R s38_E=true:=by decide+kernel
theorem s38_s_0:SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s38_B s14_B s14_L (by decide+kernel)
def s38_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z,SliceProp true s38_R s38_T s:=by
 intro s hs;simp only [s38_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s38_s_0
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[],[[]],[1,5,7,11,15],[0,2,3,4,6,8,9,10,12,13,14])
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide+kernel)) (by decide+kernel)
def s38_PM:List Nat:=[2,32,0x80,0x800,0x8000]
def s38_QM:List Nat:=[1,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s38_C16:=toC16 s38_t.cuts
def s38_K16:=toC16 (s38_t.kws.map mkKwM)
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s38_PM s38_QM s38_C16 s38_K16:=mkDagCfg s38_B s38_tp (by decide+kernel)
def s38_code (_:Nat):Nat×Nat:=(65536,65536)
def s38s:=Packed.states g_in4 g_bank 11
def s38h:=Packed.hints s38_code
def s38_d_4:=s38s 1 [15]
set_option maxHeartbeats 0 in
theorem s38_l_4:LevelN true s38_T 4 s38_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s38h 0 1 [0]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T:Nat:=0x6eee6eee6eee6eee
def s39_R:List Nat:=[0,1,2,3]
def s39_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
theorem s39_B:baseOK s39_T s39_R s39_E=true:=by decide+kernel
theorem s39_s_0:SliceProp true s39_R s39_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s39_B s5_B s5_L (by decide+kernel)
def s39_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s39_Z_ok:∀ s ∈ s39_Z,SliceProp true s39_R s39_T s:=by
 intro s hs;simp only [s39_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s39_s_0
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
theorem s39_tp:TabsP true s39_R s39_T s39_t:=mkTabsP (cutsGood s39_Z_ok (by decide+kernel)) (by decide+kernel)
def s39_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def s39_QM:List Nat:=[1,16,0x100,0x1000,0x8000]
def s39_C16:=toC16 s39_t.cuts
def s39_K16:=toC16 (s39_t.kws.map mkKwM)
theorem s39_cfg:DagCfg true s39_R s39_T s39_E s39_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s39_PM s39_QM s39_C16 s39_K16:=mkDagCfg s39_B s39_tp (by decide+kernel)
def s39_code (_:Nat):Nat×Nat:=(65536,65536)
def s39s:=Packed.states g_in4 g_bank 11
def s39h:=Packed.hints s39_code
def s39_d_4:=s39s 1 [15]
set_option maxHeartbeats 0 in
theorem s39_l_4:LevelN true s39_T 4 s39_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s39h 0 1 [0]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def stop_T:Nat:=0x5c887c880f0a7faa
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,13,15),(2,11,15),(3,0,8),(4,5,21),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xaa0000000000,3,[1,2],false):=mkSlice (w:=41) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0xc0c000000000,3,[0,3],false):=mkSlice (w:=38) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0xc0c0c0c0,4,[0,3,4],false):=mkSlice (w:=6) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x1100110011001100,4,[4,5,2],true):=mkSlice (w:=8) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0x1100000011000000,3,[2,5],true):=mkSlice (w:=24) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xaa00aa0000000000,4,[1,4,2],false):=mkSlice (w:=41) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0x1111111111111111,5,[3,2,5,4],false):=mkSlice (w:=0) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,6,[3,4,1,5],true):=mkSlice (w:=5) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,5,[5,4,0,3],false):=mkSlice (w:=6) stop_B s37_B s37_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0xa0a0a0a000000000,4,[1,4,3],false):=mkSlice (w:=37) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xa0a000000000,3,[1,3],false):=mkSlice (w:=37) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xc0c0,3,[0,3],false):=mkSlice (w:=6) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0x3300000033000000,4,[0,2,5],true):=mkSlice (w:=24) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0x5500000055000000,4,[2,1,5],true):=mkSlice (w:=24) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xcccccccc,5,[0,3,4,2],false):=mkSlice (w:=2) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0x5500550055005500,5,[4,2,1,5],true):=mkSlice (w:=8) stop_B s34_B s34_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xc0c00000c0c00000,4,[5,0,3],false):=mkSlice (w:=22) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xcccc000000000000,4,[0,3,2],false):=mkSlice (w:=50) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0xf0f0f0f000000000,6,[1,4,3,0],false):=mkSlice (w:=36) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xffff00000000,7,[1,3,2,0],false):=mkSlice (w:=32) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xa000a000a000a0,3,[4,5,1],true):=mkSlice (w:=5) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0x3333000033330000,6,[3,2,5,0],false):=mkSlice (w:=16) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[5,4,0,3,2],false):=mkSlice (w:=2) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xa0a00000a0a0,4,[1,3,5],true):=mkSlice (w:=5) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xf0f0,4,[0,3,1],false):=mkSlice (w:=4) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xf0f00000f0f0,6,[5,3,0,1],false):=mkSlice (w:=4) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0x1111000011110000,4,[3,2,5],false):=mkSlice (w:=16) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,5,[2,4,5,1],true):=mkSlice (w:=9) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0x3300330033003300,5,[4,0,5,2],true):=mkSlice (w:=8) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[2,4,5,1],true):=mkSlice (w:=1) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xf000f000f000f0,4,[0,1,5,4],false):=mkSlice (w:=4) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xff000000ff00,5,[0,1,2,5],true):=mkSlice (w:=8) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,8,[2,0,4,5,1],true):=mkSlice (w:=8) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0x3333333333333333,8,[3,2,5,0,4],false):=mkSlice (w:=0) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xc0c0000000000000,3,[0,3],false):=mkSlice (w:=54) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xff000000ff0000,4,[0,1,5,2],false):=mkSlice (w:=16) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[2,3,4,5,1],true):=mkSlice (w:=1) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xffff,5,[0,3,1,2],false):=mkSlice (w:=0) stop_B s39_B s39_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xcccc,4,[0,3,2],false):=mkSlice (w:=2) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0x5555000055550000,5,[3,5,1,2],false):=mkSlice (w:=16) stop_B s38_B s38_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0xaa000000aa0000,3,[2,5,1],true):=mkSlice (w:=17) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0xff00ff00ff00ff,5,[0,1,5,2,4],false):=mkSlice (w:=0) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xcccc0000cccc0000,5,[5,0,3,2],false):=mkSlice (w:=18) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xffff000000000000,6,[1,3,2,0],false):=mkSlice (w:=48) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[5,1,4,3,0],false):=mkSlice (w:=4) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0x2200220022002200,3,[4,5,2],true):=mkSlice (w:=9) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0x2222222222222222,4,[4,5,2,3],true):=mkSlice (w:=1) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0xf0f0000000000000,4,[1,3,0],false):=mkSlice (w:=52) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0xffff0000ffff0000,9,[5,1,3,0,2],false):=mkSlice (w:=16) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0xff00000000000000,3,[1,2,0],false):=mkSlice (w:=56) stop_B s8_B s8_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xaa0000000000,3,[1,2],false),(0xc0c000000000,3,[0,3],false),(0xc0c0c0c0,4,[0,3,4],false),(0x1100110011001100,4,[4,5,2],true),(0x1100000011000000,3,[2,5],true),(0xaa00aa0000000000,4,[1,4,2],false),(0x1111111111111111,5,[3,2,5,4],false),(0xa0a0a0a0a0a0a0a0,6,[3,4,1,5],true),(0xc0c0c0c0c0c0c0c0,5,[5,4,0,3],false),(0xa0a0a0a000000000,4,[1,4,3],false),(0xa0a000000000,3,[1,3],false),(0xc0c0,3,[0,3],false),(0x3300000033000000,4,[0,2,5],true),(0x5500000055000000,4,[2,1,5],true),(0xcccccccc,5,[0,3,4,2],false),(0x5500550055005500,5,[4,2,1,5],true),(0xc0c00000c0c00000,4,[5,0,3],false),(0xcccc000000000000,4,[0,3,2],false),(0xf0f0f0f000000000,6,[1,4,3,0],false),(0xffff00000000,7,[1,3,2,0],false),(0xa000a000a000a0,3,[4,5,1],true),(0x3333000033330000,6,[3,2,5,0],false),(0xcccccccccccccccc,6,[5,4,0,3,2],false),(0xa0a00000a0a0,4,[1,3,5],true),(0xf0f0,4,[0,3,1],false),(0xf0f00000f0f0,6,[5,3,0,1],false),(0x1111000011110000,4,[3,2,5],false),(0xaa00aa00aa00aa00,5,[2,4,5,1],true),(0x3300330033003300,5,[4,0,5,2],true),(0xaa00aa00aa00aa,4,[2,4,5,1],true),(0xf000f000f000f0,4,[0,1,5,4],false),(0xff000000ff00,5,[0,1,2,5],true),(0xff00ff00ff00ff00,8,[2,0,4,5,1],true),(0x3333333333333333,8,[3,2,5,0,4],false),(0xc0c0000000000000,3,[0,3],false),(0xff000000ff0000,4,[0,1,5,2],false),(0xaaaaaaaaaaaaaaaa,8,[2,3,4,5,1],true),(0xffff,5,[0,3,1,2],false),(0xcccc,4,[0,3,2],false),(0x5555000055550000,5,[3,5,1,2],false),(0xaa000000aa0000,3,[2,5,1],true),(0xff00ff00ff00ff,5,[0,1,5,2,4],false),(0xcccc0000cccc0000,5,[5,0,3,2],false),(0xffff000000000000,6,[1,3,2,0],false),(0xf0f0f0f0f0f0f0f0,9,[5,1,4,3,0],false),(0x2200220022002200,3,[4,5,2],true),(0x2222222222222222,4,[4,5,2,3],true),(0xf0f0000000000000,4,[1,3,0],false),(0xffff0000ffff0000,9,[5,1,3,0,2],false),(0xff00000000000000,3,[1,2,0],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(19,[(0,1,2)]),(28,[]),(29,[]),(30,[]),(19,[(0,0,1)]),(31,[]),(19,[(0,0,3)]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(33,[(0,0,1)]),(37,[]),(36,[(2,3,4)]),(38,[]),(39,[]),(40,[]),(32,[(2,3,4)]),(41,[]),(36,[(0,1,4)]),(42,[]),(33,[(0,1,4)]),(33,[(0,1,4),(0,0,1)]),(36,[(2,1,4)]),(32,[(0,0,2)]),(43,[]),(32,[(2,0,4)]),(33,[(0,1,2)]),(44,[(2,0,1)]),(33,[(2,0,2)]),(33,[(0,0,2)]),(44,[(0,3,4)]),(36,[(0,3,4)]),(45,[]),(33,[(2,1,3)]),(7,[(1,0,2)]),(33,[(2,1,2)]),(44,[(0,1,3)]),(44,[(3,3,4)]),(44,[(2,0,1),(3,5,3)]),(44,[(3,1,3)]),(46,[]),(44,[(3,1,4)]),(47,[]),(44,[(0,0,3)]),(44,[(3,1,4),(3,5,3)]),(44,[(0,1,4)]),(32,[(0,0,3)]),(44,[]),(32,[(2,0,2)]),(7,[(3,0,2)]),(44,[(2,1,3)]),(44,[(0,0,1)]),(44,[(0,1,4),(2,0,1)]),(33,[(2,2,3)]),(7,[(3,0,3)]),(44,[(2,0,1),(3,5,4)]),(44,[(1,1,3)]),(44,[(3,1,3),(3,5,4)]),(44,[(2,0,1),(0,1,3)]),(44,[(0,0,4)]),(48,[(0,2,4)]),(44,[(0,3,4),(2,0,1)]),(44,[(0,1,4),(3,5,3)]),(19,[(0,1,2),(3,4,0)]),(44,[(2,0,1),(3,3,4)]),(33,[(1,2,3)]),(44,[(0,1,3),(3,5,4)]),(44,[(2,0,3)]),(32,[(0,0,1)]),(44,[(0,3,4),(3,5,0)]),(44,[(0,0,3),(3,5,4)]),(32,[(0,0,3),(2,5,4)]),(32,[(2,3,4),(3,5,0)]),(19,[(0,1,2),(0,4,0)]),(48,[]),(48,[(0,2,3)]),(33,[(0,0,1),(1,5,2)]),(44,[(2,0,1),(1,5,3)]),(33,[(0,0,1),(3,5,2)]),(32,[(3,0,3)]),(33,[(2,0,1)]),(33,[(0,0,1),(0,5,2)]),(44,[(3,1,4),(1,5,3)]),(48,[(3,1,2)]),(48,[(3,1,3)]),(44,[(0,1,4),(0,5,3)]),(32,[(2,0,1)]),(48,[(3,2,3)]),(32,[(2,0,4),(2,3,4)]),(48,[(1,2,3)]),(48,[(1,1,3)]),(48,[(1,1,2)]),(32,[(1,0,4)]),(48,[(2,0,1)]),(33,[(0,0,1),(2,1,2)]),(48,[(1,2,3),(0,5,4)]),(19,[(0,0,1),(0,1,2)]),(36,[(0,1,4),(3,5,3)]),(44,[(2,1,3),(3,5,4)]),(44,[(0,1,3),(3,1,4)]),(32,[(2,0,4),(3,5,3)]),(44,[(3,3,4),(0,0,1)]),(44,[(2,0,3),(3,5,4)]),(48,[(2,2,3)]),(44,[(0,4,1),(3,5,3),(3,1,0)]),(44,[(0,3,4),(0,0,1)]),(21,[(0,1,2)]),(44,[(1,1,3),(0,5,4)]),(48,[(2,0,2),(3,5,4)]),(48,[(3,1,4)]),(43,[(0,1,2)]),(44,[(3,2,3)]),(48,[(1,2,3),(0,5,0)]),(48,[(2,0,1),(3,5,2)]),(44,[(1,1,2)]),(32,[(2,3,4),(0,0,3)]),(44,[(0,1,3),(2,4,5),(3,1,0)]),(44,[(0,3,4),(3,5,1)]),(48,[(1,2,3),(2,5,1)]),(48,[(0,3,4)]),(44,[(0,1,3),(1,1,3)]),(48,[(3,2,3),(3,5,4)]),(48,[(3,1,4),(3,5,2)]),(33,[(1,1,2)]),(48,[(3,3,4)]),(48,[(0,2,4),(3,5,0)]),(44,[(0,3,4),(1,1,3)]),(21,[(2,1,2)]),(44,[(3,2,4)]),(44,[(3,3,4),(0,3,4)]),(44,[(0,1,4),(1,1,2)]),(49,[]),(44,[(3,3,4),(3,5,1)]),(48,[(0,0,3)]),(44,[(0,1,4),(1,5,3)]),(33,[(2,2,3),(3,5,4)]),(48,[(0,0,2)]),(44,[(0,3,4),(1,5,0)]),(44,[(0,1,4),(3,1,3)]),(48,[(0,2,4),(1,5,1)]),(44,[(2,0,3),(0,3,4)]),(32,[(2,3,4),(1,5,0)]),(44,[(0,1,4),(1,1,3)]),(32,[(0,0,2),(1,0,4)]),(33,[(0,0,1),(2,5,2)]),(44,[(1,1,2),(0,5,3)]),(44,[(0,4,3),(3,1,0),(1,6,5)]),(33,[(1,1,3)]),(48,[(2,0,2)]),(48,[(2,0,3)]),(44,[(0,1,4),(0,0,3)]),(48,[(0,2,3),(3,5,0)]),(44,[(3,3,4),(2,5,1)]),(48,[(2,2,3),(0,2,4)]),(44,[(1,1,2),(0,5,4)]),(44,[(2,0,3),(3,3,4)]),(48,[(2,0,3),(3,5,2)]),(48,[(0,0,4)]),(44,[(0,0,1),(0,1,3)]),(44,[(0,1,4),(2,5,3)]),(33,[(3,1,2)]),(44,[(0,4,1),(0,5,3),(3,1,0)]),(48,[(3,2,4)]),(48,[(2,0,1),(1,2,3)]),(48,[(0,2,4),(3,5,1)]),(33,[(0,1,0),(2,2,5),(0,1,4)]),(32,[(0,0,3),(1,5,4)]),(44,[(0,1,4),(2,0,3)]),(48,[(3,3,4),(1,5,1)]),(44,[(2,1,3),(1,1,2)]),(44,[(3,3,4),(0,5,0)]),(44,[(2,1,2)]),(44,[(0,1,3),(1,1,3),(3,5,6)]),(48,[(0,2,4),(1,5,3)]),(44,[(1,1,2),(3,3,4)]),(44,[(1,2,3)]),(48,[(0,2,3),(0,0,4)]),(48,[(0,2,4),(1,2,3)]),(44,[(2,0,3),(1,5,2)]),(44,[(3,2,3),(3,5,4)]),(44,[(0,1,3),(3,1,0),(1,6,3)]),(44,[(0,3,4),(1,1,2)]),(48,[(3,2,3),(0,0,4)]),(44,[(0,1,4),(0,0,1)]),(44,[(2,1,3),(3,1,4)]),(44,[(0,0,1),(1,5,2)]),(33,[(0,1,0),(3,5,2),(3,6,4)]),(33,[(0,1,0),(0,1,4),(0,5,2)]),(44,[(0,4,1),(3,1,0),(1,6,3)]),(48,[(2,2,4)]),(48,[(0,0,1)]),(32,[(0,0,1),(0,0,2)]),(48,[(2,0,1),(0,2,3)]),(44,[(1,1,3),(3,3,4)]),(33,[(2,0,2),(3,5,1)]),(44,[(2,4,3),(3,5,1),(3,1,0)]),(44,[(0,1,4),(0,1,3)]),(48,[(0,2,3),(3,5,4)]),(44,[(0,4,3),(3,5,0),(3,6,2)]),(7,[(3,0,3),(1,4,1)]),(48,[(2,3,4)]),(43,[(0,1,3)]),(21,[(3,1,2)]),(32,[(3,0,3),(0,0,1)]),(44,[(2,1,3),(0,5,4)]),(33,[(0,1,0),(0,1,4),(3,6,0)]),(32,[(3,0,3),(2,5,4)]),(44,[(0,1,4),(3,1,4)]),(44,[(2,4,3),(3,1,0),(3,6,5)]),(44,[(2,1,2),(3,5,0)]),(44,[(0,1,3),(3,1,0),(3,6,4)]),(44,[(0,4,3),(3,1,0),(3,6,4)]),(33,[(2,0,2),(0,0,1)]),(33,[(0,1,2),(3,5,0)]),(48,[(0,0,2),(0,5,4)]),(44,[(2,1,3),(3,1,3)]),(48,[(3,1,4),(1,5,3)]),(48,[(2,0,1),(1,5,3)]),(32,[(3,0,3),(1,5,4)]),(44,[(3,3,4),(0,5,1)]),(48,[(3,2,3),(3,3,4)]),(48,[(2,0,1),(3,5,3)]),(48,[(2,0,1),(3,3,4)]),(32,[(1,0,4),(0,5,3)]),(44,[(0,4,1),(0,5,3),(3,6,4)]),(44,[(0,4,1),(3,5,3),(3,1,0),(1,7,3)]),(48,[(3,3,4),(3,5,2)]),(44,[(2,1,2),(3,3,4)]),(48,[(3,2,3),(2,0,1)]),(44,[(2,1,2),(0,3,4)]),(33,[(2,1,2),(0,1,2)]),(48,[(2,0,1),(0,2,4)]),(48,[(2,0,1),(2,2,3)]),(44,[(3,1,0),(3,5,4),(1,6,3)]),(48,[(1,3,2),(3,1,0),(3,6,5)]),(48,[(3,1,0),(0,4,2),(1,5,6)]),(48,[(3,1,3),(3,5,2)]),(32,[(3,0,3),(1,5,2)]),(44,[(0,1,3),(2,4,5),(3,1,0),(3,7,4)]),(44,[(0,4,3),(0,1,0),(1,6,2)]),(48,[(0,3,2),(3,5,0),(3,1,0)]),(48,[(2,3,2),(3,5,4),(3,6,0)]),(48,[(3,3,4),(3,1,0),(1,6,5)]),(48,[(2,0,1),(1,5,2)]),(33,[(2,0,2),(0,1,4)]),(48,[(2,0,1),(0,0,4)]),(33,[(0,0,1),(1,1,2)]),(44,[(2,4,3),(0,1,0),(1,6,2)]),(48,[(2,2,3),(0,5,4)]),(48,[(3,2,3),(3,5,0)]),(44,[(0,4,3),(2,1,2),(3,6,0)]),(32,[(2,0,4),(0,0,2)]),(44,[(2,4,3),(3,5,1),(0,1,0)]),(48,[(1,2,3),(2,5,4)]),(32,[(2,0,1),(1,0,4)]),(48,[(0,3,2),(3,5,0),(3,6,4)]),(48,[(2,0,1),(0,3,4)]),(48,[(1,3,2),(3,1,0),(0,4,5)]),(33,[(0,1,4),(0,5,0)]),(48,[(2,3,2),(3,1,0),(1,5,6)]),(48,[(3,2,4),(2,0,1)]),(33,[(2,1,3),(1,5,2)]),(33,[(2,0,1),(3,5,4)]),(48,[(0,3,2),(3,1,0),(0,4,0)]),(33,[(2,0,2),(1,5,3)]),(44,[(3,1,0),(1,5,3),(0,4,6)]),(33,[(2,0,1),(2,1,2)]),(33,[(3,2,0),(0,1,0),(0,1,4)]),(48,[(1,3,2),(3,1,0),(0,0,5)]),(33,[(3,1,2),(0,1,2)]),(44,[(0,4,1),(1,5,3),(0,5,3)]),(43,[(2,1,3),(0,1,2)]),(48,[(2,3,2),(3,5,4),(3,1,0)]),(44,[(2,4,3),(2,1,2),(3,6,0)]),(48,[(3,3,4),(0,0,1)]),(33,[(0,0,1),(2,0,1)]),(44,[(0,4,1),(3,3,0),(3,6,4)]),(48,[(2,3,2),(3,1,0),(0,4,0)]),(48,[(0,0,1),(0,2,4)]),(33,[(2,0,1),(0,1,4)]),(44,[(0,4,1),(3,5,3),(2,5,3),(1,6,7)]),(32,[(1,0,4),(2,5,1)]),(44,[(2,1,3),(0,1,3)]),(48,[(2,3,2),(3,5,4),(3,1,0),(1,7,6)]),(48,[(0,3,4),(3,5,0)]),(44,[(2,1,3),(3,3,4)]),(44,[(2,1,3),(0,3,4)]),(19,[(0,0,3),(0,0,1)]),(48,[(0,0,2),(1,5,3)]),(32,[(3,0,3),(3,5,1)]),(33,[(2,0,1),(1,5,3)]),(33,[(1,1,2),(2,1,2)]),(48,[(0,3,2),(3,5,0),(3,6,4),(3,1,0)]),(44,[(0,4,1),(3,5,3),(2,5,3)]),(48,[(2,0,3),(3,5,4)]),(48,[(0,3,2),(3,5,0),(0,6,4),(3,1,0)]),(36,[(1,2,4)]),(48,[(2,0,2),(1,5,4)]),(48,[(0,3,2),(3,5,0),(0,6,4)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,17,19,24,25,26,27,35,39,42,43,44,45,46,51,55,58,59,60,62],[0,2,4,6,15,16,18,20,21,22,23,28,29,30,31,32,33,34,36,37,38,40,41,47,48,49,50,52,53,54,56,57,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,8,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x20000,0x80000,0x1000000,0x2000000,0x4000000,0x8000000,0x800000000,0x8000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x8000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,4,16,64,0x8000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x2000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 329 329 0x3ffffffff 30 34 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (145,12)) else (65539,11)) else (bif bt v 10 then (2261,11) else (1172,11))) else (bif bt v 9 then (bif bt v 10 then (131,11) else (110,11)) else (bif bt v 10 then (109,11) else (107,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (96,11) else (70,11)) else (118,10)) else (bif bt v 9 then (111,10) else (103,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (102,10) else (99,10)) else (bif bt v 9 then (89,10) else (88,10))) else (bif bt v 8 then (bif bt v 9 then (87,10) else (85,10)) else (bif bt v 9 then (83,10) else (82,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (80,10) else (79,10)) else (bif bt v 9 then (76,10) else (73,10))) else (bif bt v 8 then (bif bt v 9 then (67,10) else (27,10)) else (108,9))) else (bif bt v 7 then (bif bt v 8 then (106,9) else (104,9)) else (bif bt v 8 then (101,9) else (94,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (93,9) else (91,9)) else (bif bt v 8 then (90,9) else (84,9))) else (bif bt v 7 then (bif bt v 8 then (78,9) else (77,9)) else (bif bt v 8 then (74,9) else (72,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (71,9) else (69,9)) else (bif bt v 8 then (68,9) else (66,9))) else (bif bt v 7 then (bif bt v 8 then (65,9) else (64,9)) else (bif bt v 8 then (63,9) else (60,9)))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (59,9) else (58,9)) else (bif bt v 8 then (57,9) else (54,9))) else (bif bt v 7 then (bif bt v 8 then (53,9) else (52,9)) else (bif bt v 8 then (51,9) else (50,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (48,9) else (43,9)) else (bif bt v 8 then (41,9) else (37,9))) else (bif bt v 7 then (bif bt v 8 then (33,9) else (22,9)) else (56,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (55,8) else (49,8)) else (bif bt v 7 then (46,8) else (45,8))) else (bif bt v 6 then (bif bt v 7 then (44,8) else (42,8)) else (bif bt v 7 then (40,8) else (39,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (34,8) else (32,8)) else (bif bt v 7 then (29,8) else (24,8))) else (bif bt v 6 then (bif bt v 7 then (23,8) else (17,8)) else (bif bt v 7 then (11,8) else (8,8)))) else (bif bt v 5 then (bif bt v 6 then (47,7) else (38,7)) else (bif bt v 6 then (36,7) else (31,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (28,7) else (26,7)) else (bif bt v 6 then (19,7) else (16,7))) else (bif bt v 5 then (bif bt v 6 then (15,7) else (14,7)) else (bif bt v 6 then (13,7) else (10,7)))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (6,7) else (5,7)) else (bif bt v 6 then (3,7) else (2,7))) else (bif bt v 5 then (bif bt v 6 then (1,7) else (0,7)) else (35,6))) else (bif bt v 4 then (bif bt v 5 then (30,6) else (25,6)) else (bif bt v 5 then (20,6) else (18,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (12,6) else (4,6)) else (65544,5)) else (bif bt v 4 then (65541,5) else (21,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (9,5) else (7,5)) else (65543,4)) else (bif bt v 3 then (65542,4) else (65537,4))) else (65536,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_4:=stops 20 [0x423bd9529f24f608c9,0x60e24fd0446a7d8223,0x1202413038d224108,0x120e06200e44027031,0xe2cc0a00e440266050,0x3399599022190198,0xfc06638886404acc81,0xcd40803bee61cd4093,0x1cd5014093fc0661,0x90198e2a4b82664802,0x3129dfd020e]
set_option maxHeartbeats 0 in
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 329 [0]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide+kernel)
def stop_x_4:=toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:20=stop_d_4.length:=rfl
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 329 329 20 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=20) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x6b93d82334b5490ca7,0xd540c113a9f24f6559,0x223102007c908b7be2,0xc355d447c6ac400f87,0x1c888400fbd24311f3,0x2100f8104aa2201f7a,0x874807c7184b8400f9,0x1d313b0e366204ec74,0xf0671bc08be676004,0x187223102008c90840,0x68f25052d99466c401,0x1300068cf4f224100,0x600073cd024c007035,0x45c411b2009fcd13ea,0x9f63787f8b88236491,0x99f823347445c4119a,0x3f46f111041ee66873,0xe7c2484a0410c365,0x6663c85cc00e99c610,0x904c16c0380c79a601,0]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 8 329 [0x12112688452112]) (by decide+kernel)
def stopd5_1:=stops 40 [0x4100703091703100f4,0x92084007180e060722,0x840067a71920801c69,0x1007090908033d1c69,0x70809080e1207222,0xe0a0e6980e10072221,0x1e8722448218f49100,0x2807a1233b0071923,0x6043912080330248b3,0x1ca812086014058006,0x840050609212460140,0xe7824840141821c88,0x99020039e087222100,0x91000ffcc7907c8401,0x900959872241004acc,0x49e566418007fcacc8,0x662c9104012b320400,0xcc9118cc58722410c,0xd4880284e63c8b6c20,0x1987347224100661c,0x87350600a139873512,0x401987350200f0b9]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 34 335 [0xc4a24ce211288c4e29,0x271088c524ca271088,0x591894308a59089446,0x1928631208a]) (by decide+kernel)
def stopd5_2:=stops 40 [0x200cc9104019942d02,0x2ecc38f25c1331c4b8,0x2459a00e3c82668071,0x44033161c89040198b,0x90401992208033280a,0x2480184880667873ca,0x4a1120060ce6528443,0xb08025284432480189,0x858092e0848e91122d,0x904b84309112a4b821,0xa60722448206a98488,0x91120d7086122241a,0x482056984883a49003,0x82c39422415a607224,0x441d248c1648832c91,0x40474d2224100286a,0x580952080040560080,0x34c74d2224b8200131,0xc911209a834d220800,0x482000d35809040d32,0x7a638d30800f4ce325,0x4d220e924002fd2200,0x1d20074ce308002fc7,0x1000988e9a44]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 24 346 [0x288cc5956ac9956cc3,0x625156f18894446251,0x1593564c]) (by decide+kernel)
def stopd5_3:=stops 34 [0x5128cb175080074d03,0x909d223e10f54e9219,0x3e841212dd3a4d0420,0xb90f7335e2d4156f12,0xa38c6442001491020,0xa804140a026580cec0,0x14082ed60140a0261c,0x600028105d8e540200,0x2810e5402001031409,0x454970414996000206,0x1417659220e9002932,0xc334cd129041ee6684,0x72d844c104a9b2083d,0x889428400792119117,0x42002df3a4a1401e1c,0xe8e978d1f8016f8e36,0x38d9083ab00e908177,0x53338d0c2ecbc1d580,0x970817674893ca1]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 4 337 [0x11ec0ad80ad09]) (by decide+kernel)
def stop_d_5:=((stopd5_0 ++ stopd5_1) ++ (stopd5_2 ++ stopd5_3))
theorem stop_l_5:stopL5 stop_d_5:=(LevelN_append (LevelN_append stopl5_0 stopl5_1) (LevelN_append stopl5_2 stopl5_3))
def stop_x_5:=toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:154=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 329 329 154 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=154) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x6e5ab30b721b5dd8f5,0x1ec08f52d51dcb57b1,0xc57851f62f5e3c7f09,0xbdbd17a12fd8bd3d7e,0xec5ef67912bfb04397,0x7f6047aacec08f950f,0xaebb02374f76047a85,0x9762f5e4c7fec09e1b,0x12dc86cf64b77951fd,0xd424490c7c4e72d509,0xa7b63e25b848821f13,0xdc1227ae5785184897,0x26020cd3f090e60669,0x5ae4f657848820cd3f,0x921823b4b5c24411da,0xe5cbd511091046e848,0x47c84893d82374245,0x786eba091046eac091,0x4882]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 24 329 [0x2ce112864a99e4d12a,0x17b396a188bd3ccbaf,0x6725b18a3a67]) (by decide+kernel)
def stopd6_1:=stops 40 [0x3984fb20912f540c7f,0xee6020c13f144c5f51,0x2f4d24d1cbb3dd3452,0x3df047abef45e84bbe,0xf811ea7033e048a9e,0xbe0d9047a8450f8e35,0x326f811ea71f02488a,0x58f8126219ef811ea,0x66f811ea7163e048c8,0x7c09340af38f8122a3,0x3d4f3e041829a0da9e,0x250879f02495f02105,0x53879f02454f3e0489,0x7479f02454f3e04391,0x3d623e2f4f3e04f115,0x8f8b58801f1eb11f02,0x1003e0490807de8f58,0x803e048a807c087222,0x287047a807c09e22ae,62]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 23 332 [0x42939ffb9f94bc4cb9,0x1148bfae462b14e7d3,0x1c48e2]) (by decide+kernel)
def stopd6_2:=stops 40 [0x1417c08dd7c08254dd,0xc01f0e4c570400f921,0xf821cf509700f8f55,0x7c59230017af8e70,0x400f92300f8b0e44c2,0x27c7a807c12a798878,0x32497c7a8aabe2dc03,0xa0a24bb64246f8f50a,0xeb7991fc24c01449b6,0x2934b0038db34b0800,0xad16f105e88f845021,0x296003cb042627c220,0x704020c14702080418,0xe10096110083047238,0x3d401e100872a21001,0xf10800f08484f1f182,0x1094c4ec5ee43c20,0xa1e5ec400207233102,0x6208786eba8820dd88,0x8f43919080047a4a,0]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 34 340 [0x73e11289c49927c932,0xf9663294424ce2471e,0x1378c466211a88c525,0x68bc496671]) (by decide+kernel)
def stopd6_3:=stops 40 [0x1d810e464200ec0929,0xa1625e801008255190,0x6217a5785884397a32,0x1e10eba41621002521,0x462d21621002461622,0x8ba8a93e162100075a,0x858bcd95ea36a324fa,0x79f1fde747f0b1645e,0x4621e13b1d617bd8af,0x2840021291690803b2,0x34d27c25c20010949f,0x212934d0800eb093,0x3a589f102ae4f86b84,0xd3c71b61001a79d6a,0xc874b13e1d20041d60,0xc20051f38c2007a13a,0xdb97a00d24bb7a31f,0x5213f1e9c7f7a51fc4,0x68a46a461a25e85188,0x18e1000]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 19 343 [0x402b47291265889862,0x65671ff40ad9cb382b,0x724d594495]) (by decide+kernel)
def stopd6_4:=stops 40 [0x8112599a109c4344eb,0xc091513f080232471,0x8a231c6a23023d4e46,0x2342484e460491150,0x1eb12317aa4718bd08,0xe4442008c092188023,0x485704011921011810,0x8c0466c39310802336,0xecf9c2003ac20028b3,0x41295250055a82e12,0x3092916f205e88f845,0x908b980207484001a,0x824a6206897a1001e2,0x9001a2087232100068,0x880080e46620400412,0x521001f499711ea4bd,0x8003d529a427e1002,0xd9295c10344e913f,0x71bd584007590b84,0x2f45d42002084a9384,0x1d528d]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 14 348 [0x88c65272844629959,0x25272c3]) (by decide+kernel)
def stopd6_5:=stops 40 [0x93ca33c3e4754a34dd,0x5ea8298127948696c8,0xa3c807034093264f5a,0xf499128800d2640381,0xc8900340a02e04801a,0x73cd1e44825c01a4,0x70069322400354d264,0xd349900347d679120d,0xcb2400d165889000a,0x345c608fcfc0887cfc,0x7da68fa3510560fc,0xe9a4c95003410e9938,0xe9c007af0873e4005,0x27f3410e9880344fa1,0x221685e1a1572c6d80,0xf85cad0bc2e56808fc,0x12f85e6c1782f20ac1,0xac2387ded0be1790c,0x5cbd159171046e9c0c,0x5c4bb2451712ec5c47,0x4a08dd1d11712bc3fc,0x2e21]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 30 350 [0x4a1945c316492112c7,0xeabd044a1cb0c2328c,0x66112892422ce4b75]) (by decide+kernel)
def stopd6_6:=stops 40 [0x22873823749147649f,0xfc39c11baa521ce5e9,0x21ce08cd0e733f2bc3,0xc3ae6e9c0d7012383a,0x82188ca9586046eda0,0xc434319f8233c307f,0x11046ebd88fe187441,0xd1f893e2221ee57da1,0xd0db4a5a4f9f98627e,0x49fb46a64f8604303d,0x861ba1811479bb686e,0xf281185dbd98fe6aa0,0xb527d61ab976a5f289,0xa04113eb0fd4bb3577,0x7a503289f2817b72f8,0x3046e899ac2ed93dc9,0x7046e899ac047cda13,0x8c2ec4cdeecbb1333f,0xb44464f88a]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 25 356 [0x4cc1680ed23a2675b2,0x2db305a005a0059caf,0x1982d202d202d402d2,0x18367474ffc16b]) (by decide+kernel)
def stopd6_7:=stops 40 [0xbb223585dceb540db,0x7ee4f91188a97622b4,0xa043119b5c061ba446,0xd73ad0236ed7027e75,0xf9e0b061f25233ad1,0x123e022a30f9115043,0x801cf847a921f3080,0x42e600e3241004280b,0x2edef671562e738ab2,0x82c36c0705879ac293,0xa9499767045411b673,0x1c012464802c309908,0xc793e038021c89840,0x7011536c0701153cf8,0xca625264fa98f027ce,0xe96e48200b701c0c1e,0x1c201ea038483d4019,0x7c0701c698401c0e30,0x705072]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 41 364 [0x64c93642245764183,0xb49294714a4225c903,0x8bc6629315114afe92,0x138ac5e3312189c795,0x223]) (by decide+kernel)
def stopd6_8:=stops 40 [0x64a2040091928900f5,0x8c918f47b128800722,0x8900f43913241007a4,0x112300a0268033023d,0x18043952241001804b,0x2012c200a0c11ea480,0xa92012010e54490401,0x41000280b0801cf047,0x3c1226480028039512,0x8db9c31e08db24006,0xe736c454b9cbb9c52a,0xdb115043767cce2952,0xc88a8dd9765d222a08,0x7bf046dce295043768,0x9416a8900cc16a794e,0x5663d83e4066358900,0x18cc58f6012b31ac02,0x3198726410018cc91,0xcc39a7b00ccf82790,0xcca166b00cc39a6b0,0x17662d9700cc7b0]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 102 374 [0xe4305f805f478a49c3,0xe05f8289305f43882f,0x34418201810180262,0xc417d1583080306030,0x6084882fc030603022,0x61420618061406100,0x18801870bd030c113,0xc2040c404c18308187,0x6280624f2b160f220,0x6349418c0583166dab,0x440640f031e031c2b0,0xc062c0624064866506,0x644063006280640063,0x6549419401ab064c0,0xcc17419721832c4be,0xb4783346b0664bb8fc,0xce00cd8ca]) (by decide+kernel)
def stopd6_9:=stops 40 [0xcc7900cc58f6cd00b6,0x19871e410066388200,0x984c83e49040061420,0x8904006252c448007f,0xf9894a912006250e54,0x12006049e528c48007,0x4006162241001894a1,0xc2444971239ec4970,0xc1ec497181c99125c1,0x24448354c1ec4825c,0x1ec48c401c99120862,0xb11209a8c2444835cc,0x182c395224100182c,0x460b24c482b4c1ec48,0xe4489043059220cb2,0x8916d840061622460b,0x5067192a41001858,0x32e91802831c7984,0xb2464800cb8e44c904,0x2b100903b671920920,0x808e99ec497040020,0x47264482001014880,0x24004]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 125 384 [0xc306780674562caeeb,0x684732c8340033e6d,0x6c0668066406600650,0xf852310344033a2b06,0xcf00ce00ca80d180c,0xde0c50c83124a0d004,0xbc18c0deac18b01a40,0x18e01a501834a031a1,0x780d38c834a034c1bc,0x1906a0560cd0efca0c,0x20d50ac1a9019b01a8,0x580356035424419c16,0x6b02067406ac65583,0x1ae01ad2506b420678,0xd800d780d00ac19f0,0x560d90f106bc06c486,0x11a20d806f166f0640,0x98ac1a70192019101b,0xae9e49ca0d480d100d,0x860da04d1e5764995c,0x4c1b41906d4]) (by decide+kernel)
def stopd6_10:=stops 40 [0x7aac24a92e080161,0xd8904b840091925c10,0x12d41a67b000d31d33,0x4001a691120d32c7b,0x1002464800698e4c89,0x5b9215b003913242b6,0x63d4904d4d923007a6,0x1232410b3648c9056b,0x5482006cb0923f9080,0x80073ce3003b6d8e32,0x800355230039e38f30,0x48c9000d51c89920,0x9c61001f59c64835c2,0x208002fcb2c40350ed,0xe99ec48005f961ca91,0x46482000bf488005f8,0x15a391324100056a,0xb246196480161ca192,0xe30e92400e30e92400,0x5208004c562005876c,0x100206482001314889,0x54eb1750938cb242ea,0x1f167126996f8738a]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 77 425 [0x4c89b24e506d806d42,0xdd0c8372720dc00db8,0xbb0ae0dc80dc00db80,0xc1b801bc01bb01bc01,0x326c8374132b837215,0x624544d1d3ea94aec9,0xde9295e5270d24d0a,0x4c1af01be21837c4a,0xf840d900de80d880d8,0x36c43564e52ba1ac0d,0xc5e4c1c119260e00c8,96]) (by decide+kernel)
def stopd6_11:=stops 40 [0x5024f28cf501ff28db,0xd84507f675845128cb,0xfa23e7aa5ea83fb1c6,0x84bd11f08242749ea8,0x484bd1212dd2f4d044,0x7232114090824a45bc,0x2bc484a5cbd5024208,0x521048445ceb359121,0x8a03d529a423e1142,0xb74eb34108a0eb11f,0xcd6c9f505ba38db08a,0xd40e36cd6c2283acba,0x2ba5e8429915d3acd6,0x22ba579ae8ae97a52e,0x2283ac208b8ae9d66b,0xe9d74822815d4a5f1c,0xea52a0ff471b61141f,0x4a45bc6f4bd08a210d,0x86f47232114021bd,0x374a6ceb53308a0eb5,0x5cd4156a0]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 22 450 [0xffc6243148459d9ca9,0x3338c4a2e2c728b3ca,0xe46293]) (by decide+kernel)
def stopd6_12:=stops 40 [0x16f5038db16f08a0eb,0x4fba16f27c5bca5cbd,0x54db5031e08db16f78,0xdc5f53508a0eb50082,0xe22e4fa87c92973e54,0xd7471b61141ae9d6a6,0xb9d6a72a045c7216a0,0x2a6da9da82ad4ed408,0xc7f17508a0cb5022e1,0x97aa0664bb53d1fdf2,0x43327cb253d2f593e6,0x28c2e4bd581725da86,0xb90f72bed020b9374,0x97d10b92f5f3c2e4bb,0xd74082e4dd58082e4f,0xb92f5f4c7f04172f0d,0xab0a74bb3f3484fb20,0x451e90dd04303dd221,0xb0ffcbb0]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 9 456 [0x16708924cc4fe948e6,1]) (by decide+kernel)
def stopd6_13:=stops 40 [0x237593eb97ac9f54bd,0x1313828158472d1278,0x470014f8a3cc00a055,0x491c41480f53970502,0x401085405847cc2001,0x3588025d8b98014718,0x400286092300b050cf,0x14338c00a1821c898,0x14096200b1a0a4c820,0xd8034140872a410034,0x20801a0a48864400a3,0x47105403d402c14993,0x71000a1c89c4080052,0x57a1c8984002bd24,0x5024cb10a05013268,0xda68005024c3952080,0x100481409610028105,0xc5024d0048140872a2,0x544200140a02c20040,0xa18f048980140a00e,0x64c393208033264880,0x2e080052658806]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 35 457 [0x5ba08c327fece3cf83,0xcba872a65514386653,0x54a6484462908caa18,0xb6a959488454a6588c,21]) (by decide+kernel)
def stopd6_14:=stops 40 [0xc2930e4c9704149922,0x130e4c820a8099225,0x872a41000a2c996215,0x52080052658800a2c9,0x29324421e1000a4cb1,0xed221417658f610f08,0xc00a0bb1c990400282,0x865c72261000a19748,0xa584248145923002,0xb8200141eab0d25c10,0x40029233e508005246,0xe44c56c200149184b8,0xa84d429b2462b60050,0x6105166c918568a6c7,0x14d9613f90800524,0x3932080040c5245482,0xc2000d514918010314,0x50eea440035450e44,0x149186b84002923080,0x6002b450e44c2000ad,0xa2c91865801458728,0xa48c3a400a38c3a40,0x317508005206a7e100,0x4002900d2]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 46 411 [0x40e58c94a4ac1d1099,0xe880d1040e9040e60,0x19941d339671cc3666,0xd101d301ce01d301cd,0xe800e78ccb0d9b2ac1,0xd917b3ce81d225e740,0x330]) (by decide+kernel)
def stopd6_15:=stops 40 [0x64a5504b13efb200ab,0x961002029d6100095b,0x75849a0393e1077cb1,0x5f1af806c75840080e,0x27a9b0bee97c6c2fb6,0x47ab01e1047ab0843c,0xe57da129046eb01290,0x11ebc8107b99a2521e,0xc25bbef95096e784a4,0x37e5b8bd95096e542f,0x20cd37583f196e542,0x83dccd0f70cd2bed,0x47e2a18fca8630be6,0xb2a32ddf947f17b111,0xf810669f8c1f9cbd17,0xbd1bf2a32dd83f496f,0x68bec036c11ea09fac,0x5024bb4bb605da5dbf,0x205d82f]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 11 468 [0xb2822411d74112f793,0x2c23]) (by decide+kernel)
def stopd6_16:=stops 40 [0x44ff023f044cbbcbd,0x5ea05822f444da023f,0x82375fbc117a816226,0xf12f444c13c375d089,0x9b22f444c254bb1137,0x23b413fa97afe63f88,0x83f0e17182374b8c12,0x11cfc0ac224b089415,0x4b04b41583f0e7e056,0x70e3405611c08d0158,0x4e2c056119680ac0e4,0x8095376c7a2f62582f,0x4bd82f450415837415,0xfdfdc7e0a32f1b07e0,0xa17a44e08bccfc7f91,0x7fd17c4a41543d5fee,0xcf0550f90db0550f5,0x3101543e401e055131,0x8802a1f]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 6 470 [0x164c2211672]) (by decide+kernel)
def stopd6_17:=stops 40 [0x2e8002a88c80a9e8f9,0x84b80a87c800551e23,0x800bda87580087a87c,0xbd2ed3632ec032a87c,0xd82495ffc117aa8ad0,0x15385036c122a10a06,0x102002894940db0439,0x5d44286ec400507233,0xc840053d25310a3c37,0x50104aa3200a7a1c8,0x2894ae0800a8d290,0xb72f43a40143ac25c2,0x524be0a328a8e7a941,0xc5fd8a964faa48fdb1,0x63c65ec00ec2ad52,0x1571000b69f312e17b,0x26836a79a204d0f840,0x40801025236a26a090,0xa240297b100201c8cc,0x2003653a]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 5 329 [0x4b9f77e193]) (by decide+kernel)
def stopd6_18:=stops 40 [0x40d0800eb0800d9ce3,0xb3698092f8da601cbe,0x252ed62a7976b1534b,0xdacbb5826e25a7cc42,0x2c0db3cd61b6976b0,0x1231913c5b8c8ac2ec,0xb70079a0e44c2003cd,0x13080036c12471036c,0x4001b671800db0439,0xe3221001d63221125f,0x3d15820a7c8c8c0595,0x7c94286797b10414bb,0x798058aa2799428058,0x57840019e918058aa6,0x872a215e1004804b08,0x836619e7585780900,0x4021c8c841b3900929,0x2003c91aaa822f86ce,0x803c7ac40078722710,0x39510800f4804b0942,0xf4804]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 8 471 [0x1118a61f461943]) (by decide+kernel)
def stopd6_19:=stops 40 [0xa603c7f80d1fd5547e,0x620090391988100484,0xc375d44906ec40bb2f,0x404a4016f97b1243,0x1032f6200803919881,0xf3e4b7c7d885be5ec4,0xf2fa20009536e20036,0x112f903c21cbd55740,0x27d2f421d044bd5594,0x218f47584008267544,0xdb089bd1d663d0e36c,0x23210048f494a6f438,0xe8e90bbf45e8091e87,0x3ab00bd33b00558491,0x75471b61000ea9d6,0x948a9822f8fb4c17c,0x5e980500723210c028,0x20280992955b04]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 36 474 [0x8c84b04509618a498b,0x5fa4659d0cdd60891b,0x228d310c4a28cb3af5,0x4463e497c9d5ea2118,0xa55ba08dca188]) (by decide+kernel)
def stopd6_20:=stops 40 [0xec83432f41404c3919,0xf8112082ecfc343805,0x20bb4a440c22411,0x82551900082ec72321,0x464200103049480900,0x3f0a95317c0040c10e,0x4a82f4c263b8c043a6,0x78c164c391a0860b26,0xcf0ff3058db0f91532,0x39bb2854cbe3024e58,0xb21617a62519e62504,0x48590c803075843128,0xd0c093ca4380183399,0x43200c4a42e50a993d,0x67328cb2db08025216,0x90128cb8110128cb00,0x494658878401290b21,0xb40c5a420094818878,0x62f970a997c1004a0e,0x4309504002a6750a99,0xa9c0997cbba0]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 37 460 [0x290c90774078007802,0x940cdeac19bfc4a4b1,0x6160f08ac1e115d035,0xb5675b2bc7534aa8eb,0x1974394ec1c33]) (by decide+kernel)
def stopd6_21:=stops 40 [0xc2002473ac54e054be,0xa4b82184a57042473a,0x81aa60eb0970860eb,0xc65605cbd0d53038db,0xc8190872f435c2183a,0x1d200c1d6609f421cf,0x15a6071b6102b4c1d6,0x93058eb0cb30587216,0x5b2589f3058254db0e,0x100080a541002869d6,0x56c94f4080034d2ae8,0x5ee992a81b1fc2002f,0x131d7497044c94ae08,0x871b61035531d612e1,0x4397a1ae1131d61aa9,0xf4c77074804c75c0e8,0x8d040bf2c992a0bd0b,0xc2056a63ac2fcb261c,0x965930e42c2b530e36,0x9304a9b61d25931d61,0x1940f97a5]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 31 424 [0x649341895b3972efab,0x717b1c1a5275b10325,0x94da6074466556efc3,0x748]) (by decide+kernel)
def stopd6_22:=stops 40 [0x2a72c7684003ead929,0x90cb2a52be0847f0cb,0xf425c2ecbd5c102ece,0x3ac2f42ecaf0870bb2,0x2b82001f74a4205d96,0x2007dc71f21000fb9d,0xc107dce90970802425,0xd70920e90970920e95,0x3206dcbd0e90120eb0,0x8004c529a4100080a5,0x41a675c11840065ae0,0xe86995e1a610e5e84d,0x1a694840d32c7585,0x27c2000d30eb48e904,0x4642000ad6c948abb6,0x61d201b1d6002b5b0e,0x800dc5b25304a1001d,0x996c7c8400806d9290,0x48ab93e2af04e4f801,0x168ab93e2af0564fc1,0x4fe4fa7ac]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 30 482 [0x9cb37f8ac422b12665,0xa655ada942284b2b64,0xe31177d4529a554cac,0x3fd2b564d]) (by decide+kernel)
def stopd6_23:=stops 27 [0x82f0873d464421cbd,0x2ae4f8027f087a8988,0x17e758658ab91e17e,0x574e38310800eb0e90,0x75d20800dcd230801,0x7584006e671c19840,0x6718400abe71c1a840,0xc97b06ec8bd0082a1d,0x1b72f40324173d5941,0x46dcbd00c8be4f91f9,0x36e7cb22a92f93e4aa,0xb64a448c6dcbd00332,0x173d5941d97b4822b0,0x83d645eb21234]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 12 445 [0x949b32ca40cecbd667,0x1367]) (by decide+kernel)
def stop_d_6:=((((stopd6_0 ++ (stopd6_1 ++ stopd6_2)) ++ (stopd6_3 ++ (stopd6_4 ++ stopd6_5))) ++ ((stopd6_6 ++ (stopd6_7 ++ stopd6_8)) ++ (stopd6_9 ++ (stopd6_10 ++ stopd6_11)))) ++ (((stopd6_12 ++ (stopd6_13 ++ stopd6_14)) ++ (stopd6_15 ++ (stopd6_16 ++ stopd6_17))) ++ ((stopd6_18 ++ (stopd6_19 ++ stopd6_20)) ++ (stopd6_21 ++ (stopd6_22 ++ stopd6_23)))))
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_0 (LevelN_append stopl6_1 stopl6_2)) (LevelN_append stopl6_3 (LevelN_append stopl6_4 stopl6_5))) (LevelN_append (LevelN_append stopl6_6 (LevelN_append stopl6_7 stopl6_8)) (LevelN_append stopl6_9 (LevelN_append stopl6_10 stopl6_11)))) (LevelN_append (LevelN_append (LevelN_append stopl6_12 (LevelN_append stopl6_13 stopl6_14)) (LevelN_append stopl6_15 (LevelN_append stopl6_16 stopl6_17))) (LevelN_append (LevelN_append stopl6_18 (LevelN_append stopl6_19 stopl6_20)) (LevelN_append stopl6_21 (LevelN_append stopl6_22 stopl6_23)))))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:947=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 329 329 947 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=947) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0x99d8fd3c40bd8c08bd,0xdccec7b848ccec7bae,0x7e123d8b721bec5b90,0x1ec5f99bf62fd067b1,0xffb17e97e5f7d8bf1c,0x762f6676047e8e1f62,0xbd563ec5fc1ff62fd7,0xbfecf0bf75d8bfec08,0x8fd21b1c32fc86c704,0x6e123307c4f721b980,0x97e3823e25f8488f89,0x25fcc043e27e8e18f8,0x825f99b84897e12283,0x5fa5f97d84897e1223,0x819a7f0e184897e122,0x24661df30334be0919,0x9857848921cc3bcb5c,0x919808fd243]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 119 329 [0x23752cc5231d65aeb2,0x590b2d78cd16f73af9,0xd69164e71bb97c5cfb,0x33d8e29e463acbe45f,0x4315b4ad9d4d71ba49,0x2b59e0dca4a28f92d6,0x17930d9d13a2bb5b45,0x7cf2317a761fdcf8a5,0xc5e4b117762f2bbaad,0xf3a28a5287ac95dd95,0x6310b475635b78e4f5,0x742115899a975f3b]) (by decide+kernel)
def stopd7_1:=stops 40 [0xf2d70912bc244334be,0xbf5110912fc24490ca,0x225f848822f42449ec,0xe106617e122f0bf741,0x4df3db985fcc8432f,0x27d97d8e093e5f7307,0x30e097e7b63f9a9838,0xbf845985f8e0a42fc,0xd27c70e617e9bf08f3,0x1eb95f30f64bf1c32f,0xbf3d91fcd0e1cc3ee6,0x6023e470d217e1870c,0xe1a6023f662b297e6a,0x497f301243f660f197,0x19b985ecc12d2fe642,0x3f564c047cb49808fd,0x11ba7a6023f42be602,0x7530]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 108 359 [0x6942d2b6c93d4b5e8a,0x5d923d62f28b557979,0xd22b98b5d5d2276251,0x14e2916758c3a1a78d,0xd96b218ada4af6ba31,0x6baf9dbc6ed7c9449d,0x5ebd66fc48fc4c6885,0x6db2d5a8308fa4d0c7,0xf8f37b78fe2149288c,0xa83ffbefa5ab33f7c4,0x945ab78ed134df5a27,0xda272825e3]) (by decide+kernel)
def stopd7_2:=stops 40 [0xc7f567985fcc04f0dd,0x17ead23fcc5692fd59,0x8ad65fcc84d2fe12e6,0xda3fab6cc2fd5ac7f9,0x3fab7cc2fe607697aa,0xbe3451fe61a297eade,0x8cc2fc30e617a33b30,0xb1fe620d97eae23fab,0x17e2fb30afc930bb41,0xf30d1cbf5731fd5ce6,0x107985fb2985e9a38f,0xc6f8bf5cf8bdb808bd,0xfa7be08bd7dd811faa,0x52dc30df17af8dd411,0x33e39c33e047abe0b,1]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 58 346 [0xbdc867fe79060b8041,0x79655ddf81763de2b1,0x73de2f58afafc57dbe,0xcba82e402b807dac17,0xc8105e4d60bc80bc0c,0xb8705e8bbf5d9d8c0b,0x82f633c716f7e4d465,12]) (by decide+kernel)
def stopd7_3:=stops 40 [0x487aa87c5b9c0cf8f7,0x8f921ee11f2439df02,0xb09e08bd7c0820cfd3,0x47aac7c08fd7c0a81f,0x23d4f3e047e857be0,0x7c08f500f811fa79f,0xda11f023b5f02c47a8,0x46e9c7c08fd7c0911,0x4f811baf810e374e3e,0xc75be2c5fbe04f0dd7,0x1f1eeb803e3d42007,0x400f8f300f8b1ee126,0xee01f0e3cc2007c718,0x7c5e807cf0f77401f1,0x5eaba8fef8254bf0a3,0x20ef8b71417c5fb27c,0xc5125fc288fe]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 152 379 [0x22519592e4a2994b52,0x92aa8c262f5df5dbdc,0x2b68b9259576f72118,0xf5dc396a4a52968a6e,0x39253748d21ac4a929,0xa3c852289307e28934,0x274569126bbf33449b,0x7fb2d334769106dbb1,0x41b89c4fb6449b222e,0xe2cf02b225c914797f,0x5124ab16ad6ab435ac,0xa2b730c9c93cdc4b3f,0x128ab2d8b466ecab26,0x3ac922f2231d8a4ccd,0x1d8abc7ac908647dba,0x49e3d6712e6550b5a7,0xac58b5bcec]) (by decide+kernel)
def stopd7_4:=stops 40 [0x31fc014497651290bf,0x7cddd115e10ddcaf85,0x7f5770b32fce060b33,0xb3486fa80b32fd5dc,0xcd2c017e3f61664f9c,0x9d6126002ccdf34b1f,0x8fe002cc71b6100059,0x20599366f21664fc2a,0xba6f620bd17d0b323f,0xe9c0c20123a2029411,0xfd0845220ed10af25,0x11fa23e20bd11f502,0xd9047e845020eb502,0xe0804911d101b25e88,0xcf5857405ea0e882f4,0x8ed082020ced3c2020,0x441db0b280bd101068,0x2c5017a1042]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 48 424 [0x5194a564ecec5978b5,0x4be71d736773e9c62e,0xc9d58d0bfdfd84558c,0x50c58d4a7c333655f5,0x8e529655f4e17e58]) (by decide+kernel)
def stopd7_5:=stops 40 [0x6882ff2f4200108129,0xe84105fe769be84107,0x8097a43a80bd10af65,0x812d047e928a02f441,0x262011fa71a08048e8,0xe9e5820fd3c2281fa3,0x201608049c86788047,0xbc008049a9c5820123,0x704024746cc4023f42,0x7c4023f216c117a15e,0x784024f10844023e50,0x4fc3c201060a7836a,0x9351008414fd10083,0x92d3c201624d401e10,0x1d3c201224b421e100,0xd3c2010e474e1e1009,0x3c2013c475d1e10091,0x3c20304fc1b53c20fc,0x3b4f08c47a803c20f5,0x3c2111da10f08]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 87 384 [0x1b00a66fa5ef332b99,0xf57895d03603be967c,0xbe952cb7cb2b52a58b,0x255297dd7e96be174f,0x252f036603643306c4,0xb601b501b43cc281b0,0xbb3f1041b401b1081,0x33206d406cc206c8f1,0x76a4e34b2eba299b39,0x906dc97e54a0db92a3,0x95]) (by decide+kernel)
def stopd7_6:=stops 40 [0x3d5c1e107a9c3c20fd,0x41fb104023f4f080b7,0x8011e8fd8820bd8800,0x24a4076047e88f45e,0x247400804391908004,0x3f400804f11d740040,0xfa5e882872f4414382,0x108c117a7c608bd10a,0xbb904023e467c4023f,0x7e2822011ba20104a9,0x17e1623625f8588fe9,0x464bf0930b12fc2c75,0x884007d858962fc2c4,0x8801c7d85884007585,0x58c2f97e1630ba5f85,0xa8b85897e162a2a5f8,0xf858a8d97e162a325f,0x5897e163b8bf701625,0x1d0]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 108 440 [0xe70b25ca28b3ea28a5,0x517ce46493554b68b3,0xb6ea78c7a717d2aeb6,0xa18cdee3d138c45280,0x45466d8945e25732e,0x9a0ac496569a0ac56d,0x29eb43ec655744d656,0xa693b6fb08aaa499ae,0x68f9fc9166e792fb26,0xcdcb947c3e519725fc,0x3f2d114ecdd24f2e52,0x1465ce3479045a25cb,0x5b9fd1e3]) (by decide+kernel)
def stopd7_7:=stops 40 [0x62fc24fb17e162f0bf,0x1d871f6100763afb1,0xc100084a5704002139,0x5c0083f57001039395,0xbf097105eae8612f42,0x17e32a0041fb0c600,0x50837c35c0083f4d34,0xd347f08035084ac24f,0xcfd010ca5f86b882f4,0xc41fa01474bf002021,0x8c9be3fe0041f600aa,0x5e883bc01a797e20b0,0x2c391b08004164ac00,0x5882db8df34f1fc008,0x7482001094a1284007,0x8400212310f0800425,0x1d2fc200101d6918b4,0x12a7d800c3107e802,0x4a25f801]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 145 462 [0xb9fd59ffb45f46b649,0x6490a9b9d57989cbac,0x4d5cdd9d591a55d960,0xd39a2d49268f65c54a,0xfc9e1c22e288469fca,0xbbd69e48d6bd7cdda9,0xc315a8032be4a24512,0x314a973eb73e4ed7d7,0x6f088c75ddeb277443,0x2317b5712d482324be,0xb4313af691a623b4cf,0xdc9e33794deb2fbca3,0x896a0f3519b97ae55c,0x9644b533717b45c93c,0x577d1e7ab16a95c4c9,0x69ed2dd5dfd6b4a2f7,0xb5ae1491ad67]) (by decide+kernel)
def stopd7_8:=stops 40 [0xbf155105f806420fd,0x217f107eabf8fe4a62,0x25aafe10af17f105ed,0xf17f0820eda42fe104,0x1dc1042c09da1147ca,0x883b8221195e1109c4,0x882bc2100883b420cf,0xac2a22bc2641075ac1,0xbd0c31088ed21d4457,0xfb0d23fc338fe85220,0x3f924882f428c92441,0xbf587105ec368ff0d6,0x4d14bf3dd1fc874f74,0x6fe20bd21d3752fc87,0xacdff2083e7220d976,0x7f2513492ff2156883,0x5624bf2513472fcd24,0x94]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 49 462 [0x7902703c62aae5441,0x13e49eb07949b17aaa,0x61b3364c1e009f257b,0xa42c0f30a6b5f7a7fe,0x8af33ceaffecd73b72,0xd78f6281e235d8af5]) (by decide+kernel)
def stopd7_9:=stops 40 [0x20fd2515752fd6247f,0x2159d624620bd64246,0x9f48be1002169d6100,0x3e49c4324bb42f045e,0x2fc3243023f4324d02,0x485f86482487e86431,0x4344117a1a308bd431,0x8fe1a2d8bd1f50d12f,0x3ac01c09770e23bc37,0xa27bc39902f42000ef,0xf863840041230c7001,0xba109c481d64e21a25,0x63de312595e1531811,0x4b7080231048c4fc04,0x8c18e78c1811eb182d,0x3d54462dce460c7b84,0xc90f7091921cf18124,0x46847a9c8]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 55 423 [0xf799665e5996bc62f5,0x825eac5841e735fb0f,0x3d2332f07a04dd81e,0x603d403d4320f489bb,0x83d833c7560f58c83d,0xb8951c307b4d41ec05,0xe25641ef1983da3d07,0x1f001ef01e]) (by decide+kernel)
def stopd7_10:=stops 40 [0x8fc1458c5b848d08ed,0x2823f6334047e46fc0,0x34411fb18f023f630f,0xa023023f412c597b18,0x476c60588f5011811e,0x1811bb181223b42460,0x5d46046ec60438dd39,0x62f6343a95f1813c37,0x5c0231ea100463ad74,0x38c2008c79808cd8f5,0x28cbd011871e610046,0x2f72462ce306197b18,0xbe20f18b78771fe332,0xac02199770f63fc3c8,0xa2caf005165ba19a22,0xf9c017e10a07d9da10,0x3e71fc]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 33 496 [0x4c22d1988bb318a529,0x23128b30c9d22d9256,0x5cae7108cd9397a462,0x8224c9]) (by decide+kernel)
def stopd7_11:=stops 40 [0x284092ced08003eceb,0x7e18b84bf044092ccd,0x92876970a42fd40549,0x1fa1525092ced58d0a,0x1da102a4a1da002a4a,0xa93ac0170976152511,0x604411d5251bc2000,0xa01103f447d4103f4e,0xd0d90440fd08a081d6,0x5f9c0441223a1b240b,0x50bd09921b8dd87d60,0xb1e5e840050825227e,0xf4a21a97a51644bd28,0x412913f405e981902,0x104a40068c23f42004,0x4c815a2e640ad08021,0xd61fc117a79a103f16,0x40ed3c4311ea00f103,0x43c]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 56 506 [0xb79297dc90afb18ab2,0xbe62142e112f721146,0x5666e22150f2fbaf9,0x28e577c45e51890a95,0x425f10894b36ccaf2b,0x44b54399984]) (by decide+kernel)
def stopd7_12:=stops 40 [0xe800d1047e9e2088ed,0x1104a62102f6200207,0x952f40022039190800,0xe090d49d287205e825,0x4ac2004373ac01f493,0x627e1001f627e10010,0x627e0071f627e1001d,0x800344825610021c9d,0x61000689d6b8344bd0,0xae080082520034471f,0x20d87272100106c94,0x4008767590b8400758,0x807aa534820020948,0x549c215e2fe40bd080,0x45d42103345fc2103b,0x40bd249205ea14902f,0x84aa5592ac4097e246,0x2ed65c7f0040658fb0,0x11063de4203]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 87 514 [0x912b459f491a289259,0x4898c4951c5a251274,0x769986572844597ab6,0xd34d93e654bbf0c9b2,0x4cab454cd3334cc8ac,0x9bbc4e9388e4423cca,0x59d26cb91ec95a08ab,0x62c92b226112945689,0xe7d3f8442315891365,0xe5d37]) (by decide+kernel)
def stopd7_13:=stops 40 [0x5655e1001d655e58bf,0x58bf2af8852fcabc21,0xc438fe10012a9d64aa,0xda22bd6647f00b325f,0xa33f22cb9771123fac,0x51a5e87cca27cd093c,0x9e51de1f260a34dd30,0x93ca33cc09395e604,0x447aceca27e56e27cc,0xfad08fe24f288f59f9,0x8c023f87547f1d5045,0x22e7db2305e96c8fff,0xe3fc468ff1163fa834,0x32e068bee06811fd11,0x224b801a4c89003409,0x240351a4c890035013,0x900345932]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 80 528 [0xdd37979279bcde5d79,0x640cbc8f1e1cdcdcd,0xa5ec9678e96b33dbc7,0x58d9938839b666cee1,0x14ea4cf8a6fd8e4cd9,0x5e9274ccea1f264a27,0xb7bc4e994e244e5294,0x2ceda83864f12ba9a]) (by decide+kernel)
def stopd7_14:=stops 40 [0xf868364be341b208fe,0xac1f80887cbd646921,0x34093c286a208fd340,0x59a3ece0f61a3e8a7e,0x1822f761a2053ef611,0xdd29b3acd5c047e2d,0x891045f80344ae7d9a,0x7e34093a006a208fb,0x803c68f30078d024cc,0x27400d7a3ee200347d,0x7400d02809cf400681,0x5d001a2c9d2ee800d2,0x1a2c993a0930069327,0x6a9a3ec25c01a3ec0,0x5c01a3ec65401a3e40,0x1a0873e401a0873ec3,0x1611936c01559a3ec0,0x569a3ec012c963ecd,0x68b25619600d164ac0,0x17a68eb0017a]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 80 545 [0xc8b259b1ec4b70f665,0xd65d7e6598c4a21166,0xe376471af0ce97d765,0x8afe5fddd4ae29bb13,0x3645296d4a1f881c3b,0x8dd31589b6d966a2d2,0xc9cdfe2f24493ef6b,0x479a3ed0ee2993282d,0x91060e193d]) (by decide+kernel)
def stopd7_15:=stops 40 [0x68b3c46dd0034591b,0x806468f93850068fb0,0xe42ad34758aa80347d,0xbd6424668fd651265e,0x5dc2f0a17797a70e50,0x886117a1162be5684,0x8bd08b3c5e845b42f,0xa70e4425ead28fe442,0x7a11712a5691097797,0xc4c8fb12e3e845ad29,0x1f45f422cadc81165c,0xdcbc89f1f62747d89b,0xa26e56e41372e46744,0xc9f177b05f4508fa2f,0x4047f0bbdc2f85de28,0x87a08bf177685f0bbb,0x5e0d9047f21e8fe]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 28 555 [0xcb3dbf33b60e183975,0xa8bf03e41837fe5e66,0x8c5ea9d30b17]) (by decide+kernel)
def stopd7_16:=stops 40 [0x52fcb94117b78364be,0x14e3fde0560fc2e58a,0xf0a0bc97a505e411fb,0x5e946978fc28d2f024,0xe047e42b978fc5a704,0x17a56378be8a91fee5,0x4558fed2f203f05e50,0x117e785e4bf43fbc5f,0xd1047f1794412fd104,0x13ee85e49f43d1792f,0xbc117e79a5e3f85e5e,0xbe3ef1fef020c13f8f,0x7d15e3ec568ff78304,0x783b4fc8b11f4c16f1,0xe4bc60e75c598fe60b,0x648865ea218ff16a3f]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 32 556 [0x9d6fa95f199b687a65,0xd8a2714fd8228630c5,0x31308eb17af596b4f,0x666c1cb28c42249]) (by decide+kernel)
def stopd7_17:=stops 40 [0x16b60be8b71f510c7d,0x7f040d60ee0c0ac1f8,0x2e25f865a92fce06b0,0x71047e8b885297e2b2,0x5647649f0cb565f861,0x1d95a937ce061d937c,0x42d49f0cb563b26f86,0xd8b91f42061d933c76,0x8738eb97a2b21ce08d,0x787f87397e48a1ce5f,0x439c29411ba3a21ce5,0xa2ec315e7030738247,0xc3b835c047e5c0b52f,0xc08fd381ae1fc1035,0x81077a3a1a2f4bf381,0x849e519e2b3289f381,0x4f8e8982bcc0eb97a1,0xad1fd6b4117f17e16a,5]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 88 562 [0xfa4745ad84592678fe,0x708ac5992a0c412169,0xa24cd1adb471d98b2c,0x45684462b6b1668d9d,0x2c3b63963fd25a8eb2,0x34c19a2112893248d6,0x4b9c7668cb186dec8b,0x23bb8f4e8222f8e116,0xcfc8fec02cadb33c7f,0x2c5ab6c]) (by decide+kernel)
def stopd7_18:=stops 40 [0xf4d02d4be6816a08fe,0xbeb8005a9f6002d531,0xb5e5f8acda0c6fc608,0x90c08623aa5618bf0c,0x50c08df0c3ae30fd15,0xad79fa18c1475cfc24,0xc32fc30eba23b430eb,0x3fe314ef5290c5f868,0x3fc11be183fc61f618,0x30e88c3bc319f95e18,0xf868c72fc30e88233c,0x305282188eda0c14a6,0x8dd001fe5d868c92bc,0x658de782949f2814a0,0x19a2725f852a2dc67c,0x6fc181279586e411fb,0x17ec081cbf207805fd,0x7187eda2072fc81e8,0x10382187ec22]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 40 576 [0x1884794e3a46c2d4e6,0xa2cc18c59fdf406cf1,0x96392c76c22d12c7e5,0xed9ed844a211688c59,0x1996b65]) (by decide+kernel)
def stopd7_19:=stops 40 [0x5f8a388897e22340bf,0xc3f6d08897e222342,0xd50c5f888822f44441,0xfd806047e860500fd0,0x230bf8cf185f861e72,0x470d40df581861f67e,0xbf3f1a05fda0d40df1,0x81fcb661a81fcb6340,0x4311d581a81f618826,0xc30fb52d185f8a3860,0x4311db418684df2b30,0x637c30c0f73bed060,0x6831df6830237c206d,0x4c617f68307b9de523,0x8dc82187e8dc8c2fcd,0xf8302189e09a82187e,0x302189c8668086279,0x10c788eba0c08623ab,0x32da97e18]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 51 581 [0x7d6767619885fd6767,0x66c43051b38c459639,0xff862314aff97e5c56,0x3d9211489244621128,0xd9d66398222c622f96,0x19d9a56d9afe8]) (by decide+kernel)
def stopd7_20:=stops 40 [0x7e1861861fa196dcbf,0x5185f862b52fc31479,0xd0c3d25fb20c30fd35,0x64df29f0c5f860550f,0x4d4e140c091d38182,0x3bce0604811d3c1812,0x79c0c1ba7d860dd29b,0xa9a22bd4bc7f1730c5,0x17eb06e4bf1b9a05f9,0x8237c6e41223bcd5c1,0xe37288af3571fce0dc,0x45fac1352fc4d6817,0x6a08df0826a08ef3f5,0xcfd47f1350438df382,0x40fe3826a5f841352b,0x81224b967e0c7f7e0d,0xa503f8e7e0c091efc1,0x5819a1fc19]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 48 590 [0xed0bb320944c709402,0xa4284ccd9b7cc4285c,0x67d82530a22d983f04,0x3ec12a02ecd6a3094c,0x2a82c25519f667d99b,0x3abcc745b3951b22e1,0xefe3fe76]) (by decide+kernel)
def stopd7_21:=stops 40 [0x819a0247820668092e,0x103343b833404391e3,0xce2c0c091b3819a1fc,0x18fb591a65fac8d12f,0xe2062fce2c0c7d8058,0x537c30c78237c37a2f,0x6046f9aa8227c30209,0x8b263f97740c7f0a08,0x2000c9584001932541,0xf84b862fd746a97eb8,0x8b1de15a18bf0d70c5,0xdc95f4822dc9de1961,0x61dd3f85d420633c22,0xc0c4127f1c5b12fce0,0xfc28e35cbf4450c5f9,0xa047f4470c5fadd862,0x8fd64b7a5e8cc862fc,0x6418ad4fd643321]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 71 597 [0xc51c792a0de668dc36,0x235b2fabc675d9feff,0x19e24cc2dc3378cb4b,0xdf4e996a62df5ce652,0x9947b74cad9736ed0d,0x324dad5969fd1f66a5,0x5859854b6462f86af3,0xe249d36d9793e66674,0x33668d9c99945]) (by decide+kernel)
def stopd7_22:=stops 40 [0xe4bb5bf1fd6fc4e4bf,0x9e158bde15811fb384,0xccbf133a05fceac08f,0x861fa2670861fb684,0x899822fc4ce117a266,0x2fc4ccfdcbf133045e,0x185f925830fb1338d9,0x70ca07d92b540df223,0x1fc88e817e496503ee,0x95a04311d9d40bb223,0xef256811bf3ad0c3ec,0x430f99d68bb2912568,0xe6702187df0185fce8,0x5ef00430fd24b010c4,0x58db1f6702187cf018,0xbc15f0ab2b48fc2acb,0x1450ab2d482c2ac]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 129 602 [0x5ee6efb9f5dfb9f73e,0x1d08faedd77edbe4bc,0x1933dd2f23bb18fb9f,0x3e3c9225e460f908f8,0x1f33926ac11189791b,0x9c463e46ceafb24225,0x8838f947c40ca3fe08,0xb7c845a3e672065514,0xc7c764c0b339354c5,0x251f73e9883e422f43,0xf33a7a3777118faeee,0xefc4d106bff8237631,0x3c3168835fe]) (by decide+kernel)
def stopd7_23:=stops 40 [0x847d8df1f42ae374ad,0xce0dd2ec9000dd3ce3,0x3dc29c57c8f9c2be55,0x2324021404d490f980,0x976127423ac9040109,0xc23ae7421bb3e67471,0x23045f921732be7126,0x85fce0540fbe140bf2,0x580933115045ff05,0x238b01237396023ec9,0x2c3cc4547f5822a5f9,0xdc114997f396176480,0x88ef09c011de038023,0x10e37ce70046ff004,0xff004f0df75c011bfc,0x498ffc0a4cbfe022a5,0x4e05780e05b9]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 119 622 [0xb249bbdbe41bd4dc83,0x19720caef730c4a528,0x4a2743c83064cf3ee4,0x2ae3e235ea6b499d8c,0xe9c99895df885547c4,0x28eefce28f8aa28fc4,0x7e22947126b9b0446,0xc7c0fbff07fc5df99a,0x8fb918f29c957691f2,0xc523e5d1b9e4624915,0xeba2f10378f9e25e4f,0x63cf920d376d14]) (by decide+kernel)
def stopd7_24:=stops 40 [0xe0389f39c09fe088af,0x8800f7e0f09f75c09f,0x400c024d8900f47b92,0x1404d49009009352,0x10e44c90400092324,0x7024475849c08eb240,0xfb9c0871b67270236e,0x11f738b9cbb9c08b9c,0x823e6708a97738454,0x1bb3e67021bb3ee72e,0x5c33ae7126823ae702,0x5c536e71748236e702,0xc09e1b6ea70236e702,0x4b8e089f2431e08df9,0x3198f62400c05aa6,0xd83e4900308b00cc5b,0x89003129162400c4a4,0xb125c60f624b80184d,0x918807]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 216 638 [0x18510032bb7b1bdc83,0x99e976607cf20c2870,0xd8283028b028a3c144,0x68379a828c390a0874,0x81162e0a30d6147014,0x29202910290028f02,0xa540a500a4c5fc284,0x5a0a400a140a240a58,0x1468145128530052e6,0x5c0a500a44e4286122,0xa380a2c0a64261f0a,0x14c014a81490143871,0x7b5aede3e641f20c3e,0xf05380536781853403,0xc14e0e0a74071f0a70,0xdff829c029f029e2ef,0x4005367b9bbe0a8007,0x4f015080d7fbbf5d85,0xded60a7cf320f9061,0x5157d81f20f9061510,0x8dee49853405323cac,0x2a305eba854805462a,0x1742a702a602a53cac,0xc2ab1c15501548154,0x2af02ae3c15681561,0x2b0a3c65c1589ac2b0,0x30ad40ad00acc70564,0x5856e782b625f054a0,0xf057205701bc2a636d,0x5485d0aec8615d06f,0x578efac4c15e12854e,0x6158015f08f0af4d61,0x28c02c102c002bf19d,0x15852005624a1611ac,0x2c402c3]) (by decide+kernel)
def stopd7_25:=stops 40 [0xc480182c9b12d460f6,0x889040061322460b1e,0xc90030393224100184,0x7b920032e7b802832d,0x933241004848c9482c,0xc497001014d8900903,0x925c1002664800809e,0x25c007266497040091,0x2001a67b12097007b9,0xc96a6c7b9215b007b9,0x9920801b24648b363d,0x3dc00e796e480361c9,0x33241004048c9000d5,0xdc906b803dc9008039,0x26c48200d491803eb2,0x724002fcf624002fcb,0x659200592724002b4f,0x587226482002c918,0x952080123003b65992,0xed9c6482000f548c,16]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 228 709 [0xed127594adb8640ca5,0xd13a4de8ab58327819,0x15a2f4669c9289964c,0xe2cf68aa2afa24288d,0xbd2d38bc7d115717b3,0xf679551e895a334928,0x377bf4f2eea528b462,0x8bfa28a46046e652e5,0x2fe8a2913b77df9130,0x9a3748f264eca61a3d,0x4e2d67ed932f231389,0xb1aa9b4713753abc4,0x934492e4bbe9e48226,0xa251cb3c5977cb9268,0xf19891328a45ad6295,0xb29a493d3af546734a,0x50c4e30f323e54f267,0x94d044a24eb57dae55,0xa948d06948d0651556,0x81d81c3208dc7918a9,0xc1a7e26ab2ba20649,0x8a3c9c5a2474d66595,0x62749a97532a953aa,0xd4ca8e3b29231194a4,0xbc94a47495944e4165,0x4f665693cbc60d27b4,0x1326fe323a296]) (by decide+kernel)
def stopd7_26:=stops 40 [0xe2ed72401660076ca3,0x2707a9d74824e3ae94,0x7dce8e52ee70519761,0x38a546ecfb9c3765ce,0xa75ae5ce2ee714a977,0x73893639ceb5cb9c49,0x645d8d1ce2ee747497,0x4bf9c34a5cce645cce,0x208262971c48ff48e2,0xc4843bc9041313b895,0x217508679c4842be91,0x44eae68fe146b9a5f9,0x8eb23c29c6949d0a76,0x78ef27429e3b49d0a7,0x63fb238b2fe3c47f0a,0xc7d38b1f591c597a71,0x28945f87ca827e3c]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 77 724 [0x17d01780570ba42713,0x3ef05fc73b7cedf3b6,0x6df2cebcde9bd34af7,0x6de81f217f929339af,0xf03f06006db3b7cf3b,0xed85f613e76f96707e,0x20f6f9e7685f80326c,0xf3a17f017e84e99d0f,0x39ffff033b3bf722]) (by decide+kernel)
def stopd7_27:=stops 40 [0xc1d66045cbf51289f,0xc525416ea0584b708a,0x1fa23e2425ea83fb2f,0xe5f97589097ea04841,0x71f61140909d624222,0x41d623e1141f6a0484,0x417e23ea071f623e11,0x35b505fa82dd2fcd05,0xf29915d2fc6f4574bd,0xbf15d4492fcbac574b,0x3ec22815d3ac45c574,0x7a7ea83fd2fd40ae8e,0x7a75a80437a7ea8843,0x505fa81bd1c7d84503,0xd406e976a66a0bf8f5,0x71fc2288475a815f2b,0x5fae78fea173cbf8f,0x2de08bf8f95]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 114 769 [0x1173337e393258e46f,0xc6294f29953dfcbe06,0x919e5a5669e522495f,0x939c6e3f7bf08a4623,0xa6232a3d9a26cb1b33,0x3cd4c51c8a7c532b33,0xad4933530446297b89,0xf29fb3731c4a565191,0x28b44a578f25383334,0x68e69bda54a53af2f1,0x1f2908a4498c4e3cac,0xfba83f344a518b365]) (by decide+kernel)
def stopd7_28:=stops 40 [0xb045f8b78fe2dea0bf,0x176a16023ed12c7f44,0x80438db08a011d6a16,0x7ea013c37dd28046fa,0x1f65eae8a82f574541,0x97594c93ea6aa0bf51,0xbf511fa5e845053275,0x8ff2fd414b97aa0a5c,0xd41ae97e22e8924fa8,0x6b222e77a9ca81173b,0x11408b9d6a0d64af50,0xe9408b9bea045c71b6,0xba41141d6a045de1be,0x17e346a0bf08a03d4e,0xa8645fa80952ee4054,0x6a0bf5034a5ea8645e,0x12063fae98feba]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 129 779 [0x5832a032926060c8c2,0xc0c19581187590d657,0xcb40cb0abc3ace934,0x329253be713cbf6606,0xca80cb80c902e43140,0x2f390cb00c9420c540,0xd41f32f2efb0432d03,0xcc097c1989a86607d,0x31a0becb3137831939,0xcfba866478221958b4,0x334031b09e50cc40cc,0x31c0b90cd827e43350,0x3803370314033439e4,0x3150335250c742943,0xf0a016e750ce4d4336,0x744b32333991a5e431,0x9c819780c33b350906,0x3e32ee0cf40cf0d421,0xda036f78340033f03,0x7b58]) (by decide+kernel)
def stopd7_29:=stops 40 [0x8fd5d51fd7544e4bf,0xb92fc2e4adcbfac1b2,0x385c97e17340bf18b0,0x6d05c97e1723425f8a,0xc105c8c3f6105c8c3f,0xf42e641cbf0b99052f,0xc97e1021725fc20b92,0x741725f820b92f4105,0xc2fe424617e172f0bf,0xe82437d60c487d94e8,0xca76817f6a82437c51,0xc488eaca090fb29d1f,0xc487d8c90b2fc51c10,0xc488eda483426f9598,0x921be303dd21df6810,0xb490efb40921be1036,0x9a30bfb41ee90ef291,0x36410c3f4364617e8]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 52 833 [0xca5ca63f13b13ffe65,0xb47d7f8b199d4b5218,0x532b2dc3fd58ccad32,0x128b397d2d462b69fa,0x512a88c423293c7d35,0x1dfd79a41823]) (by decide+kernel)
def stopd7_30:=stops 40 [0x408624475602189139,0x8c5d72fc10c48f11d7,0x21fa56a90bf28f485f,0x21f61ba53690ef6431,0x6a22bc5cd215e70375,0x7eb0364bf0d9a05fa2,0x23bc206c823bc11ff9,0xe37ce06c8237c36412,0xc37dd06c8237c36410,0x10364af3ff1fc36413,0xa5f9c0d92fc365115e,0x4b2fce2c04911b0453,0x3c12437ce2c487dac4,0x412437c12409537c6,0x21de71a3fd238d2fc5,0x8a44b8e34215f48e34,0x219e104c521dd48209,0x3853a5fc868fe2ea11]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 56 839 [0xa869e6baf2ce41a789,0xba1a8d199b34541a59,0x35035975b9071a32da,0xaecf2c50c2e10d4094,0xd40915834d2597996,0x7db058d5558c6eab06,0x34cce4f6c79655b0b3,0x1ea2ff8c]) (by decide+kernel)
def stopd7_31:=stops 40 [0x3c7f5d91fc28d764bf,0x7f6489e5fa23a42fe4,0x6489e5e8cca42fd13c,0x6456a90fd6433290fd,0x7a10614a1dabb650bd,0x63ec2001853ac614f1,0x49e5f927d02fc01849,0x49e08bd24f0430fdb4,0x1fa281403f4354517e,0x2861f62879cbf60281,0xe911a05fda1540df58,0x8eac1540fb2091540f,0x8efb42811bf6850218,0x13c1430430fd291b42,0xfc582810c4e5a0a043,0x583f820ab0770a0560,0x281543f450f497e705,0x2aa1e6]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 41 829 [0x875835113acb8f5965,0x2ff7d5b21a901a0011,0xd4c76dc30d4c7ffe57,0x18186a67bcad9bbe0,0x86aa06a80be435419a,0x1aa92]) (by decide+kernel)
def stopd7_32:=stops 40 [0xbe00504c9ee53e28bf,0x28281041a6a70504c9,0x850502474014140935,0x100141491941458f73,0x7f04b828eeb82811f8,0x1353c281204d4e5c14,0x23382812047400a048,0xdc00a0dd3cc2001481,0x301085404d47cc00a3,0x5f8b98a2bc20084292,0x4117eb050cbf143a0,0xa1823bc00a1823dd0,0xc10e37ce0a18237c2,0x195e0050cb74011fc5,0x8d051fcd05503f820a,0xd05024b80341409365,0x810e478e3414091e08,0x2341477006828f6682,0x2c14091b00b05024cc,14]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 68 854 [0x2f979288b8c45c22e2,0x22e5761eebdc22c973,0xc4958c594b20e6eac6,0x908f863e4f8220c2c8,0x2f044190387e08f862,0x8f9920641118a423e,0x130b247d11]) (by decide+kernel)
def stopd7_33:=stops 40 [0x8f300b051f6b244cbf,0xb8af45fc4145f80582,0x326c0057a3de200147,0x26a0240a049a801409,0x261000a049180140a0,0xf0a18f046f80140872,0x2b08005264a85164c7,0x45f84b8a2fd7040029,0x2b4517f22a58bf0d71,0xc033263d832c5163bc,0xd970a4c7b2e0029326,0x99001459326c2a0263,0x904002932441000a4c,0xe00505d9ec005261c9,0x239028b1ee0050cb9e,0x3012050e4cc2009029,0x5c1000a48d70400293,0x25c00a3dd700143933,0x1a85363dc56c00a3dc]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 174 860 [0x56e48e3cf86cc7bbf2,0x1b836903683c1b385f,0xc66b63d436b036a06e,0xf036e036d036c03661,0x916b306e206e03c436,0xd00dcc0db00d9cba1b,0xd940d880d800d780d,0xb801b68c86d406d02b,0x81b181af81ba81b981,0xba01b881b701b581b4,0xa1abc739b06ea586c1,0xfe7f568f666ead99fd,0x3761995583870f5e39,0xe56306f06b2b583770,0x956da86f406f232ad1,0xaa60df00dec161b60c,0x4a96861bf01be9b70c,0x206f04ac950c1bb0e6,0x70006da06fe06f606f,0xd053b06ee06fa07020,0xbcd61bf01b701be01b,0xe100e0c562c382390d,0xe0704721c301c28d10,0x952b321c184e5f2870,0x3841a21c381b801c2,0x6f01347ab643710386,0x970e240e2056c86f20,0x37a036a3c1c581c51,0xc071a07183838b036b,0x71]) (by decide+kernel)
def stopd7_34:=stops 40 [0x61000a6c918a2cd8f7,0x80103147b0014d8726,0x1000a8091800d5147b,0x143ba7b0015007266,0x6a149186b80147b8,0x28b266002b451ee1,0x51648c32c00a2c93e4,0x38c00a2c39130800,0xd523a41000a48d1442,0xc43c20014918400283,0x67845dd2be9045dd3b,0x97a14722e5f8ba8414,0x1fe4747f91b1fd948c,0x84b791f1fd7847f5df,0xec1612dc586a16ec05,0xa8bbe5fc918ff2423f,0xbc25faf18febc7b0bf,0x5e52fe4947fd8]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 96 911 [0x495bbe4d6248f64b92,0x4b29562d056ab128a4,0xecbdbec8f38cb9d32b,0xa6474f2993744c6c63,0x459520d151aa089473,0x2c94386998d459088c,0x2f625a9050aad2c68a,0x4ad1ea267e8a2ca8e2,0x4a96a2564c93a56cdc,0xc41859db22b4c9ea3f,0x1ef659b3f0]) (by decide+kernel)
def stopd7_35:=stops 40 [0x7e49c7f5e717d7947f,0x74a17b2523e805e72,0x910b2ce4b47792b1fd,0x9042cb3080042ce35e,0xe75d49312fe4bd817f,0x63f84008a675840071,0xc7f9351fd804697b26,0x3b1fe4e47f5eb1fe4d,0x37c265119e11b50bd9,0xc69c2649f22d09927c,0x3511dabda88af93d1f,0x811a5e8e2846978502,0xe25faf78ffb17bcbfd,0x57916ec2ed7c47fd8b,0xd47f08dd088ed5f344,0x5f71fd7]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 29 929 [0x89bff32755bb9b2cf5,0xb9656728b2bca57b65,0xbd6d99859eb6c2f57]) (by decide+kernel)
def stopd7_36:=stops 40 [0x22bc797116e00794b7,0xf4e447f391005f8f2a,0x234bd5f91fc0046b63,0x234f55f508d2f57ac,0xd4476c9f84697a7260,0x8d3d42357dcbd39308,0xed1e508dc47a801e50,0xe4400469fa3ca11a88,0xd7e4234bd39108d2f4,0x5f86f966c6faa0802f,0x1b1f672ad8bf2b96c,0xe4b13e01154b1be45a,0x8659633c8b401636ca,0xe34e589f4552c4f86f,0x7a72b2865f95cca097,0x28a3f8cdd42f580cd9,0xfafe8febf63fca38ff,0x4a48fe38e3f64]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 36 930 [0xd7adb3bfefd65c8db5,0xfdfab391b6b2eb6def,0xe7cdfffbc23ef22777,0xeac5149ebd627e72ab,0x7bfd]) (by decide+kernel)
def stopd7_37:=stops 40 [0xc2dc526a16e292c0b7,0xfd7fc7f5ff605f8a4e,0x807617f517ecbf94b1,0x19dfb17f4bf6011fd,0x2c9f30b6032bcc2c03,0x84193e8aee1119ee0c,0xae11549f7129a4fa2b,0xa2565111da104aca1d,0x45e8959e2f4aee117,0x4c7f9511fe53c7f2bb,0xfd2bb4457842bb2be5,0x28fe01014bf00256d8,0x7f2aa3f840025675a0,0x13e1263be4f8efcab9,0x72b23fb01812ec77e5,0x604bb6051fc606a17,27]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 22 931 [0xd719993b22fe70cae1,0xa4fe08ab18ea9d6c8b,0x12cdc]) (by decide+kernel)
def stopd7_38:=stops 40 [0x2600604db00302d8fb,0xc604b13600604b1b61,0x13e1e370be0f11d927,0x3c42649f95b1fc3c65,0x4af0f12c4f878b42f8,0x12f2bd167415e5116,0xbc4bc2648f12fa857b,0xed8ef12fb8576c12f2,0xe588f0025e58cf0025,0xc117b2be3fcae8fe25,0x15e10e5caf9611fce5,0x8d023cfc9631fce5d1,0x2bca22d95e6be50af2,0xd8247f609d85fb03a2,0xd8bf45bd057ec6052f,0xcb297e61a1001d661a,0x1df6c5f986]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 27 329 [0x92d2eb2cdcdcbcfdef,0xda04d372f33bafbe19,0x7336cee22e6d9cdc]) (by decide+kernel)
def stopd7_39:=stops 40 [0x7e1000ef9d63be589f,0x95849847b637c02039,0x479642c20008f6c,0x5eb05822f4d7c01561,0x823f659c4e4bf60d04,0x2fcd847e9691feb106,0xf711d30f187f4b5b0,0xc47460669fc24a3c23,0x711d0cd2f980f08c3d,0x1fac2108e9fac0784b,0xe1a05fb078fec04741,0xb0878461fb68784bf1,0x3dcd87917c3c20861f,0xe47f301292dd80948c,0x9f22fd872047e8bdb0,0xc51c4a4bf129a05f8c,0x84bf611e45fb07f22f,0x72046eda1292fc4a46,45]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 60 933 [0x1118a422df9de65227,0x5e67195bf3bef248f2,0x8bd65d5dfd69e75846,0x84462af5eb08afe314,0xbc6ed71ff0457fd652,0x15a58b1cb276d7ac5e,67]) (by decide+kernel)
def stopd7_40:=stops 40 [0x7a2520861fbc83dcaf,0xf65bc7f96d1fc4a411,0xf0dd75c811ba7b9023,0xfc30f917b2e23ff204,0x2f4a847765c8bd9731,0xd84c7f103045eae103,0x30fdb461e5f987d02f,0x1cc9ee542c0b730f04,0x5fb01bf3993dc5ed8,0xf40334bf60b0bb9756,0x4bf613605f8a386697,0x46eda0cd2fc33468,0xb111187f300f72bed3,0x669fa37e30334fe17,0x7b1112f984bb95e086,0xe6c444bf6022208fd1,0xa2f6c0f71111e72fc,1]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 64 583 [0xe03ad2e8b0ec00ebc2,0x83b10ed970583b103a,0x7660764330d9d967ef,0x1db01da01da81da1c8,0x6e36ad8f5971ea1da8,0xee40edc1887706387,0x7745dd61dc81dc011,0xeecd43b73ecabf8774,0xf43bc19c3ad03bc250,0x3be16d886c61de8b7]) (by decide+kernel)
def stopd7_41:=stops 40 [0x17b6008fd17b6108fd,0xd1bf0cd2f85ec79cbf,0xfce6c334bf6008334f,0xf9ee08334bd1e70cd2,0x3f58421bf3f421580d,0xcb71bf1e72fd80df82,0xf6151fd830a97ec0a8,0x8fd61f811fac2ec0b,0xc047cb0bb0047eb068,0x74c011bac0f023f582,0x49f612f257b004f0dd,0x7cbb1e761927ce6d17,0xb00c32f479f713ec0a,0x247f409605fb0645e,0xf98be20ec0b797b1fd,0xfc64c824bf97da05f9,0xf40bf193585db0dd02,0x12f]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 48 959 [0xe5ada8b48ea763e712,0x8bd259e5cc4b70fc7a,0xbf9606c5108a45625a,0x5b4b30896a4d9b3fa4,0xed71fd7eebcbf36a57,0x6bc7]) (by decide+kernel)
def stopd7_42:=stops 40 [0x7e08607b99b41874bf,0xc3f483410c3f6604f1,0x861fa1b60861fa79a0,0x4793a0860609fa6220,0x583f587c7f9831fc11,0x62265eb10d82fc44c1,0x9851132fc44c117a11,0x5fba1132fc44d884bf,0x1caf45f0560fd11378,0x8c117a5c60ac1fb626,0xd680ac1f9f81583f0b,0x83f5602b07e82a160f,0xac1fa781583f41041d,0x1584476840560ed000,0xdd380ac1ba701583f4,0x3c375d02b06e82b038,0x1d760b17ebac17a0ac,0x802c]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 116 944 [0x150359583b90b1eb1f,0xce1af2c4c1e21ebc5b,0x7926d4c8c9feea1e40,0x1e681e601e581e5128,0xf3cc798ae1e701e48,0xe6a1e488f50f440f40,0x1ea01e981e912ad879,0xf54672851b387a06a,0x8fc3d703d618e60f38,0x1ec81ec1f43ca18f6,0x7b807b6548c1e581ed,0xf38bc983de03dd198,0x863cc10f840f800f7c,0xec8b78f3330f58087b,0xf68278f30b87ae321,0x765b7297e60f7c0f74,0xf3c661ef18f363c5f1,0x250f40661f1810f880,0xcaca3e43e103e103e4,0x97]) (by decide+kernel)
def stopd7_43:=stops 40 [0x3b05ecc48fe14760bd,0x5ecc58ff60254bf0c,0xe7487cbe141b05fb2b,0x487cc4cbf1e921f2fc,0xd39d1e92fc15421f3f,0xfc89cbccbe39d0550f,0xbf0550bccfd1e92f32,0xb72273132fc89c7a4,0xc1543f6636a15e2535,0xa8c467d913822f489,0x2a0f49f6c4a3d24f8,0x80a86267da3098993e,0xfd0552644fda931e57,0x543e5a02a87efe0550,0x550f93c0aa1fab01,0xf20aa3c375d02a86e8,0x8fb0930150fb5c02a1,0x1d00a87d80a85]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 98 997 [0x49d63eb2b3296a4d8f,0x5a12893d495339569c,0x4bec3f546c72e394a5,0x8a2571897d172fa319,0xc74211288b217e3ca9,0x65b75f395b0acece56,0xe530bcbb75dd97e11d,0xf90448bf25ff2c62d4,0x16692718e2bfa44925,0x46ec591c4a50893663,0x2445e5ca]) (by decide+kernel)
def stopd7_44:=stops 40 [0xc7f0c3a85e80a8f0fb,0x17a6c63fd43632fe64,0xbb088c657cca8fecaa,0x71b610004c9d600a7c,0xa93e1328b719e00264,0x2d93e3fe1324f84c98,0x9411fa20e1324f84c9,0xe048e94fc09125a508,0x43173f265c117a70a7,0x28b1a1fa51a503f4a3,0x281b608f52825a08fd,0x851a0247421468092d,0x10a343b4a3404391d3,0x1db33208bd3851a1fa,0x17a8ca7011ba8ca091,0x823f464ca023f55141,0x91900516024e4a067,0x24d4a021053f4e1458,0x78a0]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 53 1015 [0x18b32b96b4c5716912,0xb3bd3722c8ca26efd9,0xfd33474828ed9abcb2,0x7e935db21a173d48a8,0x1db185d0d1452ccba2,0x90acfa4593f4114143,0x1bfb7c4f55f2ddf]) (by decide+kernel)
def stopd7_45:=stops 40 [0x878a02474f1404892d,0xf6200287ec42808fd3,0x53d17a00a7a3f62142,0xa021c8c8400501252,0xa02788eba0050123a0,0x25011ba50104a9ba00,0x800a252b801519fa28,0xa1fab80141c9cae0,0x84b942f5715197a12e,0xef005021cfd0d7285e,0x6c20028592b0017a50,0x1d673e00bb0050b0e4,0xb0800a075a4673e100,0x97e00a04a9f60189cb,0x54a17e019143f40181,0x84286e2768499b2bc5,0xed1632888ed0933a57,0x89fa88a50bd0c32888,0x3032ed2fc28ca17]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 88 1007 [0x642b3e1ff81ff059f2,0x68ac200820004f1e6c,0x7fc10a2f880608041,0xc0ffcb75a6fb9b0804,0x810800132ff736100,0x80811ad59899080208,0xa2028f657215b5b3d8,0x68804080c080a139bc,0x94854ffac406084033,0x18407040239c79939f,0xaae6e4c9c4033336de,0x8083c7b08080bd593d,0x92a1024d65e4995c40,92]) (by decide+kernel)
def stopd7_46:=stops 40 [0x7cb73033632fcbb47f,0x8d3a420c6a339d67a6,0xa7f0418d0f53a69041,0x2fce0c974be383d84b,0xd3ac974814bf22b25d,0x4be7f4d0ec2bc26c25,0x5f2fd1a497cbed88d2,0x25f3ac81497cbf22b2,0x564fa35ec22b37c26c,0x369be1361159d68d64,0x8caf20546d27f6102a,0x1471b61361029d7b26,0xb0254bba41361d3b08,0x291fd8a7617fb1917b,0x4a3fb158ffb18acbf6,0xb501d73523fcd38fd3,0xf575c2f66ad017a118,0x11fb85e861dc2]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 25 1016 [0x2058205011e458b5a6,0x377c40b040a19e3bbe,0x103010341030c3999b,0xf8830dc40e040d2cd6,0x94a]) (by decide+kernel)
def stopd7_47:=stops 40 [0x447c78cbdb83c608fd,0x17b0878cbd1371e32f,0x42b876dc9ad2f478c1,0x47e9eb808fd9af1fc2,0x911da12e023b405c0,0x6e021c6e9cb808ddb8,0xebb809e1baeae0237,0xe6c47f0a3b85e84017,0x2da08f96570bd9b31f,0xfe6d45f5c005b4f900,0x31797610ac4af9b71,0x12046f3342000833ac,0x7840021275806312ec,0x45e84010902527c23,0x23440769e6880f59b9,0xc09026a784d41204d4,0x9a9e0480305351b53,0xf18c824]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 40 1039 [0x5f5efd0b4394a75927,0x59f92e59d16176430e,0x8cc6c54f57294de56,0x8d9c234e312ba54f37,0x175ee]) (by decide+kernel)
def stopd7_48:=stops 40 [0x4094c4405ec40080fd,0x64e800480723210002,0x364a570400812904c6,0x3ac0206c393908010,0x51f82002ff3acdf420,0xfc21b295c10d94af36,0xcb79bf1fe6f47f9bb1,0x6802fc21b395e00d9,0x9d61001079d681a3fa,0x800dd6353ac006e94d,0x1121ba7df4001ba7d,0x92758443f2be7047f0,0x8500fd1f3e85f84003,0x822601fa3e61125ff4,0x2389d63e61001d70,0x173005584010a02521,0x62fcc12b97e01684bf,0x13863f92ba]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 66 1041 [0xc41706220b020a859f,0xb082a4dcb96d99b1e7,0xc04f99599bca20b1ca,0x4106407c8830435620,0x915883415f91068106,0x5fb8a6e76f9906cc41,0x332970cd1b333767e5,0x845a6f365bb342daab,0xfdee64cecb6668199,0]) (by decide+kernel)
def stopd7_49:=stops 40 [0xf9c72572fc95e714bf,0xc517f8be9cb1fe7247,0x894bb20da05f9b48f,0xfc0167e3ed610697eb,0x7c7883411eff810609,0xd045f9e20d2dff0609,0x44a08eb0044a08fb54,0xd0488ef2250438db08,0xf89f8bf3841a08df20,0xb42f98dda17c0953cb,0x61b740bf193685f9b4,0x2fd6096976b1a0969f,0x58d0fb0cf685fac0db,0x3c25a5f9e0db047b80,0x7e36a79a1fc7836cb7,0x9a1de00f343dda0829,0xf341c6f9c3cd0df087,0]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 75 1051 [0x2377c11d7c5ad3e3be,0xa92d463116af5949c8,0xd462e08e7c5d5b3e07,0x58c493adc97c7add1f,0xc61b0c7bf3896befcb,0xc7e235775178f5f670,0xc71c5a46ee96be171f,0x11f0]) (by decide+kernel)
def stopd7_50:=stops 40 [0xcdac117e26e25a08fd,0x77800db047b9b6822f,0x6f9c0db046f840db04,0x1045fc4685f86d821c,0x10e46c20068092b19,0xd36b2fc4dc4b4bd00d,0x7f36d12d2fcdac7f12,0x81b657800db2dcdb4,0x11fc644017e7036cbf,0x400d0eb00d0224fe19,0x97f39a78bf311a05f8,0x805879ac3112fe8060,0x6b0304bf1b3585d857,0x3ed60829767960829f,0x33cbf007961e600f2c,0x10829f619f2011fb10,0x60679f71002c3ec33c,0x5920127201]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 88 1056 [0x4842c428085e32165e,0x7af085228a16215021,0x83786c7ae7c42a1352,0x9091b39632c7186c42,0x7e64c4610a82311842,0xe546af5d72a357775d,0xc3610b010ac1621582,0xc42e042c3206e442d0,0x2b10b46442c3366470,0x4fd78f5effc6130856,0x18821819f9ddbc2179,0x8864778c2180eab3e2,95]) (by decide+kernel)
def stopd7_51:=stops 40 [0xd62a897eb0af44b4fb,0xf00b0af4fb0cf2bd2f,0x97e01631c9f6b154cb,0xa5dac0cf1053ed64e7,0x6183ed64e897e19e20,0x805898fbe80161f601,0x11bec763b80581127d,0x4d42bc00679ee70c44,0xaf0800124615e02402,0x619e5f857800439130,0x6cc11d63672011fa36,0x1cc117a3660871b610,0x8fe63b3c5ba109e2cd,0xcc6410609fc36a26a0,0x6f840418277b1e822f,0x5f820c11c6f9c04182,0x53f401e0420a99c43c,0x95800420a7d9e88210,0xb803c0872361001e04,0x22003c7]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 80 1057 [0x47bfc7ed7df88666b2,0xf7e1f88686b4888660,0xf7fe6a1bd8f510d048,0xf17c7e77f4ac5db789,0x1b821b0bfe9ec21a91,0xb6610d8a7886a76cc2,0x3917fcf887047c4373,0x610e410e0ed9843a04,0x43b36221d9ac43a3b6,0xf45e706c7fbbb363d4,0xfd3886069ed3734ded,0xdba368feb10c010bc8,0x10f410f0e8]) (by decide+kernel)
def stopd7_52:=stops 40 [0x800f0248c01e900935,0xb51352f801e0439130,0xf98c86097c7a74cbd1,0xc0c12fc206095ec7a3,0xb0020a5d803c20a799,0xe2cc2003c71840078e,0x24023f42004753af21,0x21c8dc4080012571,0x317fd2217f10c17f10,0xb100483f6204497f11,0x900bd880201fb12417,0xc40800eb880021cfd8,0x1beea20037e2001c6d,0x5e217f1103cbf8801e,0xbd88ab25fc44112fd5,0xd11e13eea213f1021c,0xc7a2fc020997]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 149 1086 [0x84d4632b489aa4d0a2,0x411f09a8b63899a18f,0x69facace546c8b08ca,0x6a7c80d453630d2abd,0x54f966e896c6186fc3,0x47d66f69963eb32ba5,0x9e3e5db3f8cb3fed32,0xb3e9a758cb3f8f3e74,0xa777626f59f493dd18,0xeb167ce76715b7c624,0x3b38ad0e4a6a55bdfb,0xceaa8d5c79f7ac6e27,0x999c46925a946f7fc8,0x8fc8ce6a8554523513,0x58cb3fa3b447dfef28,0x3b67ce93c7d3b67c62,0x3c1b67c8638f3e9c7d,0x49d2ed56ba34c30c4e,0xad97d593a2d31aa56c,0x972991]) (by decide+kernel)
def stopd7_53:=stops 40 [0x13e8bf4de8bfe9e8bf,0x8eb91e8bd0123d1fa1,0x4131f807a1c6d8401e,0x7821c8d840019e092b,0x1d52fc2000cf3ac006,0x6601403f7a18047f00,0xc021c8d840060125,0x1fbd24023f401f697e,0x98fd0890498fee80a0,0x87236100024c958280,0xd8fc7f63f045f80049,0x7ec8089047e803432f,0x7e94280047e8448280,0x321004804948004176,0xae8048048e80900872,0x80103047e809009e23,0x5007232100028094,0x412a6d8018f046d8,0x641045e8]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 186 1113 [0x4eb6cf57db192e5f27,0xa6b3e468beacc524be,0x338bdf11869e897d3,0x431489eace93346235,0x6745962f1a7dbf46bb,0xe195aaafd1ae51c4f4,0xb3bfc37be5fe1bf46f,0x1cab14ba8c9124a7ee,0xd1488c5d563be9bfc6,0xfa42638845d46f7d4d,0xf546cebf9d092deff1,0x5e9bc39527db044e38,0xf6df1fb58627e32d21,0x144a1c8629d6ce5089,0x1890a4f5ef5f4ee9e5,0x88d14a57537f7a4fe6,0xfcae7fb3b6c31614e6,0x37f9b7bc7fd6dbb361,0x6769822be9c513a554,0xd28a1fc7f2fb4a28fe,0x27f31c7ea6874944fe,0xedb54762a28bf9b8c5,0x1c8a7a2fff66089fec,0x6765b5e6e67f33b4d3,0x3751441d5ec8a8fd]) (by decide+kernel)
def stopd7_54:=stops 40 [0x5182c98fe0933098fe,0x8030987274100184c9,0x809416a6d84008ee75,0x803051a7e87c80946f,0x87cf4306f07c982c6f,0x308587c803051a8e,0x273bc007f983ec3e42,0x6251bfd0c4a3f80181,0x31292b3128b1be126,0x31291b006250e46c20,0x3780181279487800ff,0x46f8400625217d0c4a,0x4649f093944f849809,0x809438db080251d728,0xacf809467800ff946d,0x2c200946d801279467,0x183f800a997c1004a3,0x400612ae860b1fcbba,0x97e2a63f181532fba0,0x123]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 140 1139 [0xc845c31655b8930fc9,0xbaceddf6356e9b2b16,0xff33f7de247ec7fbe5,0x4acb1c19382de7099b,0xc9379c52250cbe9bfc,0x66f68b8cde18ab71db,0xe336390308b45c662c,0xbc99389244a5ba1156,0xb264ecde5fc3390d29,0x593b3a0e1e3f44c319,0xb54a4e9bd92891dab6,0x1455dd26fe512164ac,0x6c4a517a561170c65f,0xb5dd77d6d3889cb57]) (by decide+kernel)
def stopd7_55:=stops 40 [0xfae2472fd70400612b,0x3038fb5c10c1d648e3,0xd61aa60bf097305fae,0x305e988038fb086201,0x9a8c1d61ae60bf195,0x7e00c0439fa00a94bf,0x6021cbf2a51fcc1529,0x77955982fcc04397a,0x236100182c95800bd3,0x58fb0ad305f8030587,0x82c77865982c77e430,0x43058eb0bd305785e9,0xbee8c1637cc161c6d8,0x596d8400612b3059e1,0xf0800c25748200309,0x8400612310f0860eb1,0x982fc200301d6918b4,0x5b25f803012a7d9c2,0]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 165 1170 [0xa32b75599389d4792b,0x679bb2efa365df2d6e,0xed3aacfa89593a8c11,0x4ad65d3608b9d469fd,0xf008b2a75199c62cab,0xffad1b394ac69d3601,0x8ba6de034a4e9b236,0xf379bd3525af6bf26a,0x467e81a7a2cf923c79,0xab26af126a068dbfeb,0xd2e9b17dd464b5e56e,0x3c72751918be1f6ad0,0x228a28d1503f1d9550,0x5baac8abdeeb2aa565,0x751bca6863228a29e8,0xeadbe7c2fc748317eb,0xeed92b2737578eeab1,0xe33639badb67f17558,0xe576d99adb64d53357,0xc76f1ca20cc5770c4]) (by decide+kernel)
def stopd7_56:=stops 40 [0xc7f155305f806460fd,0xe3a19057f41972fd56,0x977408012be800404f,0x5ff41012f97741013f,0xd8fde80034cfe097e8,0x63bfa0400d92b005ea,0x2b65ff40d32f8e8403,0xfce85b15e5ead8bde8,0x85f84005ea75f40d52,0xa000bf3fa7547f0d7e,0xff40bf2fba05f963fb,0xcab0cbe858efe815a5,0x8d93e10023c9d60275,0x94c7f18d8400758499,0x94c95044964c7f2e08,0x4c958a9a62f820008,0x131d6b8bdd31fcb820,0x974c5fae4c38fb5c1]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 102 1127 [0xb994612951b277e67e,0xf2a3c4a4048f04a431,0xfb534fe8f47ed646e6,0x12941298d625298dcc,0xf8e75644a61dffddb9,0xf9599651844a71df00,0xa7f129827b3fbb2367,0xcfb7b7a1e370367e8d,0x3065cc8beafae34346,0xc24712c311cc123412,0xef6651fccb2c37790,0x90ee612a02737644a8,0x7fd89dadd112a8944a,0x9543a]) (by decide+kernel)
def stopd7_57:=stops 40 [0x8fb090131d61aa98bf,0xae98bf1954c5ec04c3,0x10e98fd09a931d61,0x62fc21d317a10e98bf,0x64c95800bd4c77955a,0x4c7f002c9872361001,0x4c5f85f964c7f1d196,0x5964c77e42c98fb0ad,0xbd4c5785e964c7786,0x37cb261c6d842c98eb,0x800eb2c99e1bee8b26,0x992b080276ceb9d90,0x1d621e100264ae9040,0x31690801324621e113,0xb3854c5f84001d6992,0x5f806498fd0098254f,0xbd9df1fe7747f1554c,0x7d5b1fa3eb20bd6498,0]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 127 1195 [0x2931618b24f9952b59,0xb1eacf32c3a4c18231,0xd44339a088b2fa8cac,0xb1ea0dd55aa2cfe3d7,0x2a64ce68a1edd10ce6,0xf869d4930c9d316715,0xeeb40ac75892d864e2,0x145232ff8df933fa07,0xe514523feb3fa94ae5,0xb99278e2fd4b5178c6,0x3e8a70d0f2f2f33717,0x6626ce54dda1e3ab2b,0xb6b49f98cacbb6e653,0xe5f6317f996611dbc7,0x9660]) (by decide+kernel)
def stopd7_58:=stops 40 [0xd21000fa9d63ead8bd,0x63f7515397a1000fa9,0x54e74953962f401539,0x8cb97e1121765f0400,0x892fd7040011295844,0x25f8400112d92b0970,0x125f88184497c2b611,0x1125f8448ee97c1aa1,0xad0892fca94b17e1ae,0x705d97a19611258ef0,0xd617658bf0930bb2fd,0x3e002ec71f610005d9,0x6d840032e758cb88c9,0x5eae003ee7e801971c,0xe4e5704012129003ee,0xcbd0970120fd5c0240,0x5704907c8fb8fab87d,0x82f425e417ab82483a,0xd7905e8cac]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 124 1209 [0xbfaf9967f08ab9b92b,0x3a803e1d37f17f5848,0x53fab4781383337217,0xad717abbfbfb725153,0xeb2fb3ff96ab2fceab,0x6ff8692ccaaca2112f,0xf95924f98b9c55f752,0x4a93d608d3a48a7cd2,0xf69b4f19f061fd96ff,0x9449ca93aae524ed9e,0x8b69a18eaa22677918,0xcb37cedff1b52d4226,0x233795927319bb3b2c,0x296508cc67f3ba688]) (by decide+kernel)
def stopd7_59:=stops 40 [0xe809010e7e84d520eb,0x641de55720bd9010e5,0x1c8d840120b256002f,0x4163ac2f6415e02416,0x1212310f0802425612,0xec200901d6918b4840,0x7e809e12fc0480953,0x202958aac82fc0329,0x8e3ec2001013ad7040,0x252b82002f74ac0080,0x53497040094ae08020,0x3e50800eb5c10007aa,0x970800eb080278ceb,0x5f84986997fa834cbf,0xd33ac34cb17e1a6232,0x8037c00698e3ec2000,0x1d61262b64f8498ad,0xb2522b60071b62b610,0x17a020361c9c840101,0xc20363d47de0]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 156 1224 [0xb31cf8fe69b67ca6e5,0xc30b6d73cfe0c6936,0x8ae6f5d4c7f16db4ac,0x3c93954267d9a22061,0xfb342f1fc9f3295c9b,0x8f666e3f8fe4693047,0xa3a8f864e6efab3236,0x377cdbcc96d7cd89a6,0x7a02589bcb2a3d1d33,0x2b9ba88cf9b1045153,0x6f8650d9f266498152,0x4e2af8626542602b46,0xf31d9a3115099f2647,0x878dbf937f27c1b1b7,0xd77c980e0324f93232,0xf9b388629127c99651,0x7c9a1cdcefdcffbf3e,0x7bf6e5fdf373765476,0x4852b9ba8ccf8b00f8,0xf36df127cdb01844a7,0x744d2]) (by decide+kernel)
def stopd7_60:=stops 40 [0x7a32ad8bd19500d8fd,0x637c0361eb3ed90db1,0x8eb08035364ac24f53,0x6c5e800876c7e84d4d,0xd8fb09370d8df087,0x5ad8fd2cd8464df1ff,0x2cd92b0017ad8ef001,0xad8bd0059b0e46c200,0xe10b363ac2f5b15e15,0x2b3f90800eb2cdb71b,0x482006c949d28400d9,0x400d92310f0801b257,0x648c2000eb6c958b48,0xeb80801b256100075b,0xf806c12a7d8d1806c7,0x6c5f8064d8fd013ca5,0x819d64a6d8bf155,0x180b69e60040c71f61,0x1aa758400c202460,0xd51c6d84]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 113 1236 [0xb68ff6cac99e59f7eb,0x75639ff7eb5199f069,0x63cffcc922dbde1157,0xa44b17c63ef030c2e4,0x7bde3ffb2b5219f26f,0xfef51d9f169b688186,0x3ced17a8ccf83324e6,0x767c5993a3fbc66e4d,0x95d92e424d5fbd5854,0x977caef1fbd89f2ac9,0x657f796bf7cd87dfad,0x521805c2567dfeffa7,0x9625d34a3b00b86aa,0xa02305199ef6615168,0x14567b997d44]) (by decide+kernel)
def stopd7_61:=stops 40 [0xee9d632a0279cfd,0xb0f59b61ae1001d61,0x2ae4f8401a8b2160,0x10e7e8ab8bfa855c9f,0x9ea00dbc21cf9004fa,0x8027f0873f42bc0043,0xff0058db004fe10e7a,0xe2ae589f002ae58df1,0x59611933c2fcb08c9b,0x9e92c7d806452c7e86,0x7e592b0017a17e7780,0x3ac005f961c8d84001,0x36c2000ad3ac2000bf,0x3ac32f2003ac00568e,0x619600b0e42e7ac016,0x42c3a401561d200b1d,0xdf013da58db7010016,0xa9b6599249f00c8e58,0x3a32bc94cb13e00b04,0x5e85f95ec8a58bd0cb,0]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 136 452 [0x3b0072e0acedb3c96b,0x39802ee21895a09320,0xd799d8b29d6c2640ac,0xc09ba09b82bd451350,0xaa6b0764e6289be09b,0x422a027099f1380f08,0x8a0126c1388089ce3,0x7ea1e4de089c113c,0xa8cc2718114879309c,0x9ca73139057cfcaf9,0x9389ca2b3789c80454,0x6f1398062581b7e87c,0xbc812c8f4a17882588,0xcc12748617a0dff990,0xd5d613540e640bd412,0x1cd017b025a024f0a,0x25a824f9367a33226b,0x1280e627301cd817b8,0x7007740e700be012d8,0x13860e740be412bc12,0xe72f39440704d704c9,0x12794ef98312dc1284,0x4be]) (by decide+kernel)
def stopd7_62:=stops 40 [0xcb2db8cf0bf2db8df,0x627cb12d93ec8e589f,0x3de7584006e2758839,0x27a71a3d8400718401,0x75d208004c52b001d6,0xe904013e2958400262,0x3259d74820064b4a,0x800eba42fe1002561,0x800eb0800cd4eb17f,0x800cb64d0800eb53f,0x4eb10f08010552b175,0xce3080100ceb080105,0xc9e5fcf98fe21e003a,0x6dcbf2a91fd93c7f00,0x4fd003325d8db8fe00,0x4bd00c8aa4fd00c87e,0xdb97a0190db9fac8aa,0x21233f40321993e590,0x567dcbf1559f52fc03,5]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 111 1255 [0xc499296ae293ab866f,0x45717b96b9926adccf,0xfde7e9ef62564cbdcc,0x3337649594bef655fb,0x666de69bcaa7b015a,0xd09e3ed8bcef35399f,0x4fe61901ba6db30c0d,0x61194994a539bd5666,0xc2d9257bd256bf7ebe,0x3fa7c9652cc9d78e66,0x2489459fbc86241166,0xbf1f19df8229118f99,0x31f18]) (by decide+kernel)
def stopd7_63:=stops 40 [0xf1559fb2fc5567e4bf,0x9447f9ff1fc94e7f4b,0xcef08aba57b26512f5,0x5e2fe104c4efa410dc,0x33be904a013ac21b99,0xac275846532be90465,0x1280caf08abe57d208,0x657846552ac250295e,0xa88ed0990964eb088e,0x86cbfc863a88eb708f,0xa35472fce30e97e71,0xd0a35212fc924bc4bf,0x1fa82c7fa091fe81c7,0x3eea47d2f683c7fa0d,0x697acae3fd098fb422,0x57d0b8ff42a3fb2b87,0x55a4b2]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 29 1256 [0x7162d3eff7edfa762f,0xf04acf1f6c4eb05c3c,0xeb381999b13b4e5589,0x13fe06d8f5]) (by decide+kernel)
def stopd7_64:=stops 34 [0x4d98e98395f91964bd,0x64b9c855a4b275e494,0x1d3073af232c973928,0x1fe86c7f15bc84de43,0xfc7fa211f687c7fa1d,0xac87e51fcfd2f91fd1,0xf27eb24172f5923f97,0x12f448c7e4bd642463,0xa4097b446c8bd1f930,0xac3ec8bd6544a5e891,0x12365b3f59091ade9f,0x848caa4fd64cb65eb2,0x22f92f5909197c9fac,0x97b452c8bda27645cb,0xa2d1fd9515]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 37 1264 [0x998b178b666f9666f9,0x84fa190889f2133f7,0x6cd9c4fa19bff644fa,0xa827a827b827d8cd96,0x1e13cc13d46627]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0 ++ stopd7_1) ++ (stopd7_2 ++ stopd7_3)) ++ ((stopd7_4 ++ stopd7_5) ++ (stopd7_6 ++ stopd7_7))) ++ (((stopd7_8 ++ stopd7_9) ++ (stopd7_10 ++ stopd7_11)) ++ ((stopd7_12 ++ stopd7_13) ++ (stopd7_14 ++ stopd7_15)))) ++ ((((stopd7_16 ++ stopd7_17) ++ (stopd7_18 ++ stopd7_19)) ++ ((stopd7_20 ++ stopd7_21) ++ (stopd7_22 ++ stopd7_23))) ++ (((stopd7_24 ++ stopd7_25) ++ (stopd7_26 ++ stopd7_27)) ++ ((stopd7_28 ++ stopd7_29) ++ (stopd7_30 ++ stopd7_31))))) ++ (((((stopd7_32 ++ stopd7_33) ++ (stopd7_34 ++ stopd7_35)) ++ ((stopd7_36 ++ stopd7_37) ++ (stopd7_38 ++ stopd7_39))) ++ (((stopd7_40 ++ stopd7_41) ++ (stopd7_42 ++ stopd7_43)) ++ ((stopd7_44 ++ stopd7_45) ++ (stopd7_46 ++ stopd7_47)))) ++ ((((stopd7_48 ++ stopd7_49) ++ (stopd7_50 ++ stopd7_51)) ++ ((stopd7_52 ++ stopd7_53) ++ (stopd7_54 ++ stopd7_55))) ++ (((stopd7_56 ++ stopd7_57) ++ (stopd7_58 ++ stopd7_59)) ++ ((stopd7_60 ++ stopd7_61) ++ (stopd7_62 ++ (stopd7_63 ++ stopd7_64)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_0 stopl7_1) (LevelN_append stopl7_2 stopl7_3)) (LevelN_append (LevelN_append stopl7_4 stopl7_5) (LevelN_append stopl7_6 stopl7_7))) (LevelN_append (LevelN_append (LevelN_append stopl7_8 stopl7_9) (LevelN_append stopl7_10 stopl7_11)) (LevelN_append (LevelN_append stopl7_12 stopl7_13) (LevelN_append stopl7_14 stopl7_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_16 stopl7_17) (LevelN_append stopl7_18 stopl7_19)) (LevelN_append (LevelN_append stopl7_20 stopl7_21) (LevelN_append stopl7_22 stopl7_23))) (LevelN_append (LevelN_append (LevelN_append stopl7_24 stopl7_25) (LevelN_append stopl7_26 stopl7_27)) (LevelN_append (LevelN_append stopl7_28 stopl7_29) (LevelN_append stopl7_30 stopl7_31))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_32 stopl7_33) (LevelN_append stopl7_34 stopl7_35)) (LevelN_append (LevelN_append stopl7_36 stopl7_37) (LevelN_append stopl7_38 stopl7_39))) (LevelN_append (LevelN_append (LevelN_append stopl7_40 stopl7_41) (LevelN_append stopl7_42 stopl7_43)) (LevelN_append (LevelN_append stopl7_44 stopl7_45) (LevelN_append stopl7_46 stopl7_47)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_48 stopl7_49) (LevelN_append stopl7_50 stopl7_51)) (LevelN_append (LevelN_append stopl7_52 stopl7_53) (LevelN_append stopl7_54 stopl7_55))) (LevelN_append (LevelN_append (LevelN_append stopl7_56 stopl7_57) (LevelN_append stopl7_58 stopl7_59)) (LevelN_append (LevelN_append stopl7_60 stopl7_61) (LevelN_append stopl7_62 (LevelN_append stopl7_63 stopl7_64)))))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2594=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 329 329 2594 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2594) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0x8fe1f63fc61fc3bc7f,0x25f82205ea0205e854,0x617fd87f99d8bf982a,0x91985fcc1f12fc86e,0x7985fcc4192fc2447f,0x85f8e08ff30704bf33,0x70e617f30bf4bf2fb9,0xd30bf3530bb1c31fc,0x2617e13b30bf9890bf,0xc2fe6022f6604f97f8,0xc2fdc4c2fe6782ffe4,0xf9816e5fccdc5f8a5c,0x17f707f98f0bf7530b,0x7c6ea5f9ef8fefbb]
set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 345 329 [0x756ea863f97a3872f2,0xfb13a1c3dd7688228f,0xca783639b09bcc50e4,0xf53e98a1c929e52514,0x1491abe72e74b444a1,0x7d92aca1f5867eb5d2,0x3a450b2793b9ba3f12,0xb94976c77dc96ed0fe,0xc52256b598a3c592f4,0x9096dc3a0a24a53c91,0xc8fd624058fc6bbe3a,0x46a92b09739787455a,0xac9076d61a04d74852,0x65d4d16309b0db64d2,0x8b193a5141db260ca5,0x47a94d0bcd963c78bf,0x4378bc5364e2494a33,0x1d0de3a915899a5d47,0x3d5f458c5f1e1fe327,0xd22a4f4c28c76f24d5,0xd5c9212c6e088c66cd,0x3d88e3ed8c37178950,0x8db388ef8e3b186e23,0x22f7a3cb8efb9767e4,0xfc99f071ed9eec44c9,0x6a0d0529f07ee86124,0xc6e3368693d33a714f,0x94f38f6d336106f1f4,0x214a76bb1cdeb4fdc2,0x72538f5cdbdd2ef125,0xc515dcd55a0ed90792,0x79f53db5458c25e4a4,0x55b6cfc96e8f9cfced,0x1c595d27aad4a62bbd,0x132f716afb123e6]) (by decide+kernel)
def stopd8_1:=stops 40 [0x4623fbea2f2fcdd47f,0xf8117af9216e19f16f,0xfb116e01f16e01f17e,0xf9115e11f15e11f17e,0xe1f17ef8717e71f17e,0xf9e17ee9f17efb717e,0xe5123fb41fda05997e,0xfe6ee1665fd1985997,0x182ccbf341665f9bb8,0xe4fe00b327c2cd217e,0xb32fc2cd017a16613,0x5e102ccaf0b3c45f80,0x31c4f9c0b327c2cd11,0xb30b727c52c2cc9f0b,0x2cde13ee82cc9f0]
set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 271 445 [0xceaa1e7ee2c96f36f7,0xc4994b9248b2c724ad,0x44a8ad25c249389284,0xc762f48572469466e5,0xaf4c94a424b549624c,0xbe3388594c4f56b3bc,0x4afec95771287d75f2,0x2c2313e58462350e49,0x85846164c6f9ff22d2,0x310a1b9ca414cf2b4e,0x53ac23323709c622c2,0x51761185c68f58bfc4,0x8b9ba3f4afe316ae4d,0x9dd6c23056eb7bb1e8,0xa5b8b38ec5856172c7,0x90b28e456f921985a4,0x141148a62e485904b5,0x8a6c93f47869fb2d12,0x2ce3acebdeaff6f74f,0xa64ed2b61caf7e6ae4,0xc288249c747f6b176d,0xceb24c9b328e5cc45d,0x4eee2ee8eb4b5f187e,0xef18493f6476761fcf,0x861e4796676511bec7,0x9de31706f1f5c71b8e,0x92ba12fb7bf231c7fd,0x9b5bc9d859d5f184b]) (by decide+kernel)
def stopd8_2:=stops 40 [0x4bf1a9105e9a1008fd,0x84023f4405297e202d,0xe9c0c20ff081841de1,0xc220bf5020bf229105,0xf841090ef100921fa4,0xc65f9d3882f4e08487,0x4411797e35620bd104,0xbd098041df804023f,0x1aa02f47ec417e3362,0x44200833f4420807ed,0x5e88407527e880832f,0x8407e801080fd10910,0x108111da104203b420,0x3f44201c7e9c1080fd,0x80fd108371fae0420,0xd1b822f4420787eba1,0x1a08047e88041f67e]
set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 186 396 [0x3fa63f9921b0fe5fbe,0x5c3283fc7dc306f870,0xcc1fe3ed6837e031c2,0xfb18b83803838e0ff8,0xe07fc07b80704c8,0x835d9fea6b37210081,0x101810100f88f79070,0x20002051cf5184084a,0x41b70200020702060,0x410720e180c8128408,0xe201028e08040e7fc8,0xf900e28f6e3ec62e0,0x4cedb3c983f7b61040,0x87d0c193020901fd9e,0xa2ece46e7c0f989ffd,0x10592b9ef751e69420,0xdfdc20d020c3ef75ee,0x20f3eeefbdd5b841c5,0x92bd273a684206aee4,0x10a010992f21090108,0x75a37083c083009c8c,0x1991b84e4608440cad,0x21511bd17f1d083439,0x217395b842c7deefdc,0xbbe478ffc16b843004,0x21a3ed1c219190650]) (by decide+kernel)
def stopd8_3:=stops 40 [0x3f5608047e880540fd,0x3f42bc4023f4402083,0x417a784023f4402483,0x880588fd002011fa78,0x1fa201223b42080476,0x21c6e9c1008dd38201,0x105b9fae04023f440,0xf8804f0dd742011ba2,0x40762fc2c47f0b1005,0x441feb8417ab80083f,0x841fe0040d89fe007f,0x930020ffd420bf01a,0xf801058ff0020464ff,0x83ac200107d882c5,0xb80020ff002071f610,0x1fee80083fc008dc7f,0x13c882f4f8c7f0021e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 444 539 [0x1ffaa50b9795d62fbe,0xbdc92f7ed4a221b1e4,0x9aebdd466b55f72b5a,0x1caefee5ca6cd56a22,0x632d446feff6120fc9,0x5bb556e88f67bf26ea,0x4a5aece437714a397d,0xff7534e9527433dd29,0xa24a5329256a5ef764,0xf712b47eb54341fa2,0x5d7bf45fceba51cec5,0x94a52b43fbb6bb3edf,0xd07ff7ea89d1da0fc2,0xb7cd07ff637254729e,0x8d1bae5e533f7d85e2,0xb90a0fcef99f1410fc,0x529a170fd7d7befbd0,0xfb8352a8193ed46a93,0xe36f45db06fb261fa3,0xf8fdda2b7ad63ccd07,0xe483f3a48ef4aefee1,0xd1bec26e9991a3bf61,0x8e517d84a22b41f7a2,0xd1f31fb5be3bf8a2d5,0xbcb925b0624a792d61,0xf39728f50e8f6cd853,0xab7b9a1f54a5229234,0xe1d29168290a6873a2,0x7dd264636adcb21cda,0xeb2aa4a6edb966bed4,0xaba25b47b3964c50ed,0x56b49ed2e4ed6b247c,0x9e95bf3f9dad6476b9,0x6f6cfe58dafaca7f4f,0x58a7ed132c4690d67e,0xf5ca64b5ace94fe4e2,0x93d17cb9774e25a4b6,0x5f4944e8a50341cc62,0xd2ffd85aefa8bf8dc4,0x5aaa648e9bc529d9e9,0x94d73e6ee3356f28d9,0x432258a362a1b6e46e,0x234ee424feb85119a7,0xc62998fd2da82192d1,0x6d51eb4d4f18347288,0xf5d174989c4b5ef9d0,0x4d415af165196deeb4,0x272dc2a3a2f29d92b6,0xc5e55b25ecaa8294ad,0xd17b42a47cc5ed1aa6,0x10e91bc6]) (by decide+kernel)
def stopd8_4:=stops 40 [0x2105ea128fe75620bf,0x9de84a10af101d65fd,0x20efa41041da10409e,0x20ef08203acef16908,0x84477841016e77b808,0xcc7c417a2116e3bdc0,0x8c417b4723f883152f,0xe8ff4763fa42882fc2,0xfe59620bf273105ed1,0x3d65fb8101067eac28,0x5f880ed2f68fc7f10,0xe8ce882f88747f3791,0x118fe3fe20bf0c3105,0x17e40220bd19f105f2,0xfc5f4415f904177904,0x104b65f880952]
set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 224 584 [0xd668c2d4305187d932,0x89fd8ddb5051c051a2,0x7f614781401f64db53,0x2046c6ed437d9367b,0x9365a50d8522052005,0xe26e0a0c0a4c0a480,0xa72f2821420d28214a,0x614c014b814b0e0852,0xa68e66ce8532306df,0xa7065de0a6ce5dd43,0x3829e15560614e82fe,0x8f9b0a7c95eeb6be3f,0x4007fe4bfde7ac787f,0xdf3b6cebed9d054205,0x60fdedfdf255b05447,0xa02a33eff7ceddbcab,0xee7c53b7d854874429,0xdfa7514edc948c37f6,0xee503054e054c054a7,0xa14655ebbf68c2a81,0x67be3f89f6fb0a6cfb,0xfbbdc6fc97fb22d89e,0x8196860a70bb0a18fb,0xe49a609e0651a5f0b2,0x166466cd852a049423,0xce7eee9b0a58e424b1,0x5520bc932c4d36d0a5,0xf9f2155014c9f6c1b0,0x558049805565d9b48,0xadb6d6f6e657df24c3,0xfd850e049a1dcd5976,0x15d972d]) (by decide+kernel)
def stopd8_5:=stops 40 [0xa0882fd9082f49447f,0x17e143c8be107105f8,0x11185fa438c2ec2858,0x852112dc284714be2,0x1405b850dc2f86a47f,0x8123127c28482cbe21,0x3c5f850b42f86ac7f0,0xc8c4113e42208bf0a1,0x804872ee9047f42b1f,0x7f48e3fd228ff4863f,0x14457842112bc01089,0x63fd248fe70844bf21,0x7842312bc011897f49,0x7713ee08c49f231445,0xf0085a5f8042b2fc8c,0x10b47]
set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 76 685 [0xa60f8cf6249f6c49fb,0x64fbecce63f582aa89,0x733d90068b182ae89d,0xfcccfde35359abd365,0x65ca689d6f19cc68b1,0x9dce3acd9470ad4cb7,0x6833ae66e0b950ba6c,0x714a77565cf4859d56,0x38eb3]) (by decide+kernel)
def stopd8_6:=stops 40 [0xd1fe9347f0800284eb,0x23fd278fe11974af65,0x7697b4aa3fd298ff4a,0x63fd2c8ff4ae3f8508,0x17d0a12bf20509774b,0x2205f52e8fe142c8bd,0xff90a897c1922a25df,0xc7fa5f1fd0bc7f4371,0xf042a25ec21512f597,0x7ec60c92fc31c324b,0x268bb0d1205f864942,0xd864a42fc324317e19,0x4117a19308bd0c9185,0xfc3447f0c90d12fc32,0xa631fe9847f0c94d52]
set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 81 693 [0x2c29ddff8ae7279f37,0x2a197a3872f48ae739,0x2d39b4bca5ec8443f7,0x93d29f1b1dd0f2e7c9,0x13d9fda197d478ee87,0x7a6228f922b1093ff7,0x93289c49c5ae397c3e,0xf75d2934c65f0f97cd,0x542ea11a5]) (by decide+kernel)
def stopd8_7:=stops 40 [0xd4902f6e102f90c47f,0xfa307796e18e1de5b8,0x8fe3521de5edc0ef2,0x1de5eb308ff4ca3f9c,0xbc007797e083bcbd84,0x2a4bf0ef4457840ef2,0x1103f431d0103d431c,0x8902fc31c0103dc31c,0x1c5205f06384207793,0x62fe333196e45240bd,0x64040f50a98c5f990c,0xde023103de302207ec,0x8c90b78c18b7091881,0x9016e10b18b78c30bf,0x22fc206317f1a117b1,0x460d12fe3022f630]
set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 119 707 [0x52f72ddc4e72c7cf12,0x41197b97c643985542,0xbeb731fc3661197e7e,0x8d4bca59629794aec4,0x778baeb822511bcbc8,0xa31bbd72868ca3f47d,0x9478e4e088dd929791,0x33baf29251e390b7a4,0xae5d764191a59314c7,0x98ec5ecb093d924377,0xa3624a5296bb391fa2,0x10e5e8deab1ba8f5e]) (by decide+kernel)
def stopd8_8:=stops 40 [0xcca3fc66652fd62c7f,0x118bfa691fe353397e,0x918bf8d88b70118b70,0x918bf8c88af0918af0,0x118b77118bf8c38bf3,0x317f182dcb78db8bf7,0x2dce9c817b19e17eea,0x6840bea6d205bd3590,0x4f99087d93e35640bd,0xfb2f5a07d97c1521f6,0xcbd28b1fd0cc7f1ab0,0xfb2fd007d97a503e,0x1fa1f688af081f6578,0x17c6420881ba642508,0x6f205b8cd902f482c8,10]
set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 131 736 [0x1ab85d4439791d872f,0x2f20bacd70d1ddebaa,0xf5705d82d178cebd57,0x364d594c42ee02ed06,0x5e1788178017792fdb,0x86e166185de132470e,0xeb4ecbc995446f6246,0x9332f86742f002ec25,0x1082f20ba24a85d6ce,0xd68617a01798d7142f,0x17b817b1ac2f516c9d,0x8e478fc2f81ffb8ae4,0x38617c817d817d017c,0xd6617f11f85fa05f82,0xe0be4d6180017f98c,0x5fa7d860205f81a17d,0xe185f6399860205fc0,0xebaefb8f]) (by decide+kernel)
def stopd8_9:=stops 40 [0x7e854b3393f4e240b7,0x5785482206e8549420,0xa4317e15268bf20496,0x9f0a9c04f854a42fc2,0x405e854942f42a427c,0x548227c2042a49f0a9,0xa15257d398fe5c23f8,0x1525f85492595eb1,0x22bc205495e15388bf,0x5a902fcd02207e854a,0xfe103103bc302207e8,0x2090fd5040bf381881,0xe708243fc210487782,0xc902f52cc817ac0817,0xa10a103f4014207e84,0x7e942088ed085081d,0x5080e3f4e142]
set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 177 760 [0xc303195951f8604432,0xdb038618181810aebe,0x18291fc30c107574d5,0x63fbb1fc30c187574c,0x818501848184018387,0x2ad38fdd4e3f5a185,0x307218618060c78304,0xc1c743093c1840154,0x8871f861a1dc6adbc3,0x33a15430d150c380c2,0x9d42b32fa83ff06164,0x1d1adca9e9ed052ea2,0xd8c5d353838e1878cd,0xf57fd830f12d3dae9b,0xc400c147b8e928d743,0xc3121cf5186224a970,0x3a774188818a018992,0x4cc3121c370c54672a,0xc54434f6ba6f631745,0x7966b982ce7760c580,0x6121a18c1ab5c3172,0xed0c6494ebd273b3bb,0x6c9861405fc431b849,0x191b856ceec18c9286,0x18d02e7430b]) (by decide+kernel)
def stopd8_10:=stops 40 [0x3f4a10dc7eb82840fd,0x40fc2841e1fae8a10,0x83205edc4040fc2654,0xed008081fa21240bd0,0x902f50104476844040,0x808440fd1c9205ed3a,0x17f088223b42422076,0xf81103f0f102fc5148,0x7eb40440fc680881fb,0x2f4f02207e8578220,0x44311fa001103f4f1,0x3741104476840440ed,0x440dd044071ba70110,0x804372fc110786eba0,0xbf13f205f89f80207f,0x8725f89f8fe27e00,0x68903fd0e47f]
set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 151 795 [0xb7ddd364120a45d162,0xb82237715d2d719ae9,0x6252286e4e915868a1,0x8a477bbdc9aebb2cc8,0x7b76d8992478f4ca3c,0x91bebeaf718dd8f4f7,0x8a94a3ba4fb6576a8d,0xad1d5c991526b55143,0x6657dba6336929f3db,0x4aa1765e32e82e38c4,0x8a09464d7d9baf21a7,0x922eca97933bc8a094,0xf77315dcb561b6bbb5,0x1a6c9edd46ddfbb9a5,0x1fa77ec7617924e3b1,0xc9ac867158ed364ccd,0x5775f0ab]) (by decide+kernel)
def stopd8_11:=stops 40 [0xbd5c0081fa00344bf,0x200207d8020d8fd5c4,0x7f004071f6100103ac,0xfe4f240bda771fd654,0x15f48817a8763f90b8,0x420768443b2bc85c2,0x98f902f42100f53b69,0xa3205ed3c8feb1e3f,0xfcf1c7fa7b1fd2d47f,0xfd3f8fe4e640bda7d1,0x17b5063fb348ff5023,0x2f6a147f5911fc3b48,0x5ed448ff50e3f86190,0x2fa40afc840bb20120,0x21a8fe]
set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 134 826 [0x22ceab2146abc513b5,0x3b891f767d38a3ae1d,0x99f533b7bad6cd2a74,0x9bb36fa14aea29da75,0xbdd2522d178cc6e391,0x502a8d55ae550f6fe2,0x4a554938a446dd3769,0x34a9e3919b265a9152,0xdce9794a3b0e5e5692,0x74897da4499382e715,0x4bce1748848991c5c3,0x73b92ad4ec7aea5a15,0xff6ad4e7baeabae145,0xcad3a15af568d70b0d,0x314b68aeb7]) (by decide+kernel)
def stopd8_12:=stops 40 [0x83902fd9102f52047f,0x4065dd458fe4aa3f8,0x2ec21019561080cbb0,0xc2dcbf704065f9018e,0xfea347f2bf2552fc80,0x7802bf2fea447fa8f1,0x5f97e57e88af0857e5,0xed2fea547fa931fce1,0xe3da88af083da57801,0xda4f8f68e27ce0f693,0xdd0f693e3dbb89f703,0xbc7f2af005f8f6bc27,0xffd418a5f802552fca,0x29d618a58bf0018a58,0x5ecd63fd4b8fe10006,0x19ac21]
set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 109 757 [0xc47af98772434a09c1,0x7877030d305ae870d2,0x5c370d300b82e0d342,0xb7030869e069c7b1ff,0xd3070ddca843501ceb,0xcdf0b8317f1d73210,0x42787d7c10f9c2fe06,0x435321dc74352250d4,0x39d155edea1aa08f5e,0xa1ab81ab01aa8f45c,0x81a681aa81a89c86b0,0x6ac06a606a44dc21ac,0x2e26e26e706980]) (by decide+kernel)
def stopd8_13:=stops 40 [0xb1fea647f7018a88ef,0xa7c7f59b1fea747fa9,0x52faa847f0c50ed2f6,0x9f0c52faa8c7f19d0c,0x2bf206297790314bf1,0x20c52f6a947f17d0c5,0xf3459e08fd3554e5fb,0xacbe68bfaab1feaa47,0x27cd05a9766810a89f,0xf1a944f9a945f87c9a,0xcc05a9768ee3f984c5,0xe4c13e1f260bf38f1f,0xca1fcc4a27cc4a2fc3,0xe60117e10260bf942f,0x63717ee0c17]
set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 105 858 [0x3fffe14625b7b62903,0x45dbe4b9c8ec79e76,0xc8d9b2e837df33efbf,0xe86e64a260fc3e070d,0xd7cce2866fba6f078f,0x626fc630fc96fe1ba1,0xbfaed922914c36feb9,0xe9bc8df0d50d5dc50d,0xbdc49f132dfa6ae58f,0xe12ce7aef462a5c2cb,0x3c45b85]) (by decide+kernel)
def stopd8_14:=stops 40 [0x5068bb30f0bf7460bf,0x5623fd578ff55a68bf,0x65db84892fd224117f,0xdd598fe688bcbb344c,0xb345dd5a8fe64645e5,0xc94bf59d1feadc7f1f,0x14b32527cc97417e50,0x7f1a0a52fcc942dc9f,0x4d17e4801a3c891a04,0x81243f8204d243f898,0xf9a48f0fe746921fc6,0x4d04c97e6ac17c43e3,0xd345da338fe50d023f,0x45d92e8fe46668bf18,0x2f968c7f1c7345fec3,0xd5c]
set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 122 876 [0xab87c4ccb1f6d1adb3,0x77bc11b67d0dc5ab2e,0xa8a386e277a18ae559,0x8c59bfaf61246cb9bf,0x653e078f8dbff43665,0x143dbd7ca3e652e1b2,0xe266edb6590fa7ce2f,0x7432c71b1c62470e1f,0x32b97e5146710a5ed9,0x7fb23878eb5ecc761b,0xe4779cfeeb92c963ad,0x23b9fe7]) (by decide+kernel)
def stopd8_15:=stops 40 [0x47f340901fa6820cbf,0x95e68374bbabb1feae,0x810068fbabd1fcd0af,0x45fd5f8fe28a68bf0,0x7f15e8fe57a08bf351,0x9a17c69a023fbf1a04,0x8fb3c68bf3c6811fe6,0x13c37dd1a046f80340,0x803498fae800d1f468,0x1f600d403ed700347d,0x1f600d0d89f6007f4d,0x64fb0930068fb01a8d,0x347d803458fb00684,0x7400d1f600d6e3edc0,0x9d97d5823f8034f0fb,0x8fe59668bbac31fcd0,0x562]
set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 192 899 [0x6bef43db664e070d2e,0x8a63764196efdf43f1,0x9da97ef93f3b0d3f0f,0x77bfaeca753ff14c6e,0x4ea5171c49974a4369,0x8418d91aa2a764a271,0xa2f59d49d38b32166c,0x51c719686927738b6c,0x29393dd2bc452649cf,0xcc376db46e9fadbce4,0xdb7dd2edb30c1e12c4,0xf3662707748fd6372,0x6e96377b386d537562,0x88515dc64e2da0cdfd,0xe3ce55b99b785d530c,0xfa03392b15155bb6c7,0x933b78b343d0189dc4,0x7c9c7daa5986515ba,0x682ca83860f6d5]) (by decide+kernel)
def stopd8_16:=stops 40 [0x7068384fe2357068fe,0x71fc58cd17e68384be,0xecd07697a75a68bdac,0x674d17d5923f9bc9a2,0xd1764b23f8619a2fc,0x5f8d19a2fc5f4d15f9,0xf591a2feb2c7f344b6,0x7345f8d29a2f591a2,0xe84284597a11650bd1,0xd517a11680bd08bd05,0x11708bd08b09b2f422,0xa11629a5e84084597a,0x47f08b2212fc22c117,0xfd22c7f08b66d2fc88,0x8b2212f4bbc7f3871,0x8b66d2f6b3422cbd]
set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 98 934 [0x5f43f43161b8ee82de,0xc859bf87e7bc317d0c,0xd83676c8ea3e70f436,0x37545e67c167e86ce,0x3b75cefe67cca44965,0xcb72964ed4cd767db9,0xcad72b75c96f6a375d,0xbc2271ebf5c928ee4d,0x5e3b9b75d6fd76bb3c,0xbed76797f5de248ea8,0x686dd75b2f4a]) (by decide+kernel)
def stopd8_17:=stops 40 [0xd08bacf2f422d22cbd,0xbd08b3872f422eb44b,0xcbd08bad52f6b4c22c,0xbf05efc08b2f422cbb,0x8a584597ae022cbd08,0x2f422c2dcbd08bdc5e,0x4dcbd08b785eba08b,0x5eb81372f44dfc17bf,0xb72f44df717a29626e,0x4dde17ae84dcbd1370,0xb2feb647f177ad72fc,0xbfadd1feb6c7f17748,0x1772fc5dd017e505dc,0x11feb7c7f177045fc2,0x7dc16093e50b04bfae,0x2f09f745824f960ee2,0x857921fc58]
set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 86 939 [0x203b42e56db9bae4b7,0x603b303b503ae11c3b,0xdc972b0770383b703b,0xf76fbedb21dd81dd01,0xcde0ef473dc1877806,0xc003b610efc0877c5c,0x1e1155b2dc58782783,0x2dd6f5c5dd0f0cd7ae,0x82c3c12ee6eca85bf7,0x10aadb2465ab7161e1,0xbaef0f1c0f180f140f,0xde70c41dd462bbd2e1,0x562d94379]) (by decide+kernel)
def stopd8_18:=stops 40 [0xac17c5ca3fde0490fe,0xfe52f023f6f04c97f7,0x7f2d38ff5ca3fd718,0xde0832fee5e2fae5e4,0x7ec2bc80fd109bc5f,0x2feba47fae71fef024,0xebac7fbc2be57de1c9,0xbc8fe2f208bfaed1f,0x23fda5e2f9a5e047f,0xf757811be7af17e7af,0x9d97d5de3fde04f0d,0xf17f5e23f936de2fef,0xff78384beaf31fc9ce,0x783b4bf3adbc5ed7a8,0xaf71fef07697b]
set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 156 968 [0x66b52fa943faff43e9,0xd6df7af8d36bb5b123,0x6c6287d443d7d5ee3e,0xc61e94b49d39a1e4b7,0x45b1c3dda4338bf58b,0x8d3d2df3f247ce7eed,0x73f4b275ee3e7e8fe3,0xc499251489c73c6fba,0x3743d756da61fcdb13,0xa24a7e8fd12d494770,0xda22364293faf18998,0x948e4a8f5123a53fb3,0xa368f0dea7e8ced636,0xed1045e2b53fa891af,0x4b657bb6a3d45a93dc,0x6eea60ac61e1d319a2,0x6c283c1b706ca9320f,0x18326749070f20]) (by decide+kernel)
def stopd8_19:=stops 40 [0x91fc30ef17e33b78be,0x15f92f17640378bfaf,0xf5f63f8d1de2fc5f6f,0x696f17acaf17acaf17,0xfa57861712fc3582f8,0xc30ec97f5fe189f0d5,0x97e3521ce5e861d927,0x297e2b21ce5f87385a,0xce77860e7047e87385,0x285e9c0c1ce7f840c1,0x3fd808fe35280bd1a9,0x497f60a3fd818fecde,0x1a94457841a92bc00d,0x4317e70218bf0d70be,0xd43bcbf2d30ef2f598,0x60ef3bc3020ef3f42,2]
set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 147 957 [0x5312c73960fb07b832,0xac43ee020c9621f69a,0xfc40fc05887de0550,0x3f403f31c0e1e1f91e,0xdcc7162c3f631c3f50,0x63b30fe80fe40fe00f,0xff4c70ff00fec707ee,0x643ff0587fc07f80b0,0xe6638804080208001d,0x3f804002dc68058587,0x8e202020188c3fc16c,0x440721880c0b101417,0xa02c4082ee14c1fc87,0x201970b400c1fd01f,0x280fd4c7102466204,0xf73c1fb02008ffb0b1,0x20481fe8b6f167f983,0x30462058e65509ae66,0x38b16f440e040d3910,0x407702c2079c0b2de,0x102cd31b1c40205c31,0x3b9840f040c0277b0b,0x585881a071c41119a3,59]) (by decide+kernel)
def stopd8_20:=stops 40 [0x7d60e18bf38183bcff,0xc34a2fc3e4313e1931,0x14a5f8ac982fc34a27,0x9bd85a97e6f618bf30,0x163fd8485a97e6f63f,0x80bf2816a5fd868ff6,0x85a822fe105a97e16a,0x797e184ecbe0016a5d,0xc1c25f061612dc358,0x4f8ac8b293e1842cb7,0x23f8b287097c2ca14a,0x8596f6263fd888fe1c,0xa5f8528fe2163f8b28,0x595115e10594af002c,0x56430237c56430c3fc,0xc3ae5fd8a862f4]
set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 107 1038 [0x8223d4edbd06f63217,0xe20918fb3b6dedbdb0,0x1048104c86df882437,0x6162c41521b7fe1050,0xd2a11058cad85f5e11,0x656dc3b734c2ce22cd,0x77883408320830082e,0x9841b01ff5de2a30fd,0xfb7ce373b588385de6,0x78dcce3763dd7656d8,0x9606eea99cec710740,0x20f820f10d99d83575,0x11dc7c211021082100,0xce107c662118cc421,0x662111efa97a8fa]) (by decide+kernel)
def stopd8_21:=stops 40 [0x7e2b21911de1875cbd,0x33a18be1651fc91431,0x24f8a4862dec5c317e,0xff2fd9cc317e14ace,0xc14a30ff0c3a25786,0xc14a88ef0c14a08df,0x64294af0ff1fd9cc7f,0xf802949f1d10a52bec,0x49f2814a5f85284f93,0x14a5f8528227c20429,0x7c295115e10294af00,0x98cbf0a5dc4fb80a52,0x47fb1b1fc7ec317e18,0xeb06047e861392fec7,0x3f9038c2fc81c30c3f,0x44617e1863379fe40e,0x1111fc4]
set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 164 1028 [0x82878cde109410902,0x75e6210983acc1884c,0x77b1feb8423041f3df,0x9884e3bc76c71074c7,0x38852084e08507d6fd,0x50842c042b042a1196,0x217821702169b6cc41,0x1988546c0c21802138,0x4217021582c431042d,0x6fd9886463b310c446,0x5443316b7e13b55dd7,0x61a621a0f6ce3bb536,0x86833053539b10d4c,0x9b2aa886c2b6f10cc7,0x99c21b8e10dc86e67a,0xe4462b2ef10e0f03db,0x7acbbcebbc3e10e810,0xf021e8cc43c043b1df,0xe8a76cfb69776eac21,0xd5b756110010fcdd5b,0x2102208c8bfbbab0bd,0x56bb3f2ac222022182,0xc55430f9561114e558,0x39561118fa8]) (by decide+kernel)
def stopd8_22:=stops 40 [0x187f86805f861900ff,0x30c2b73fd8062fd806,0xe186503fc62c30c3fc,0x9fe28e1861fe1a817,0x418bfb41861fe1860d,0x84086187fc20c30fdb,0x1fe1810c3f4302187f,0x6187f8619b8ff70186,0x7e1aa17e1863c3fdd0,0x31de503023f4304c9,0xc1065f9c2818ff085,0x3fc2064077860480fd,0x7f63e3fa5b8fe70320,0xfec8c7fb211fc31689,0xc08bf0c2be57860dd2,0xfce420c7f848418ef0,0xb251]
set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 274 1083 [0xbd7cfad2e5779e6fae,0x1120bbce8d6c5888e2,0x975daa3562f5bb590b,0x3844b198b11287a224,0x9c2260cecd5675bb4b,0x89e089c08821089a7,0xf08a608a408a208a0,0xdb3089e7397d6ef115,0xf1fabb38377a5c5e3f,0xf1154ed9844e04421d,0x160110c115cfa22b0e,0x3b761160113c111021,0xc7c03778c22d0cc459,0x8a8299c1f6ecb6afa3,0x8b808b676edde363e8,0x2278b445e31c45d358,0xcef47dc333e2edd9de,0x7045f3ea37788b6770,0x9a38460045c3ebbc45,0x4604450bebbfea3088,0x47a22a8cc449044804,0x190118c11881184116,0x7e8ed9c1afe2328ef1,0x588ce08cc3bd7ff88a,0xa3eb8469046839d1bb,0xcc2deb2d8e2e357c46,0x88dc08da08d808d608,0xeed11bc64588ce33e3,0xd1bd88e23846f04700,0xc470265645ec22390c,0x6550b8b9741662398c,0x462c4730472046f3df,0xd188e8089034a08ba7,0xa17dbb3a08b11d4669,0xcaeb623a96fddfb5b2,0xb3dcb3bd988ec0acf6,0x4b85decc4773b96462,0x1711e067dcb05de8c5,0x2f96ee4c23b8ef00f8,0x18e]) (by decide+kernel)
def stopd8_23:=stops 40 [0x637c2043223bcd4c7f,0x64e3f959862fc204e0,0x208bf48d0c5fd948ff,0x47f135045f8dc8fe37,0xcd011fdf83023f84d,0x47f860540ff0cd0be,0x3020833fd6062fd606,0x11fe78317e783023fc,0x24477840c08ef0018,0xf381811be703023fc3,0xc37dd06046f860438d,0xc98fee80031fc1813,0x2fd7062fd7000c7f80,0x618b17e003163ff506,0x6771fd9d47f080031d,0xcea10afa418bf]
set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 308 1145 [0xa0c5c22759832355e2,0xb1791d3bdd8fc2eeff,0xe544afa28d925c25e5,0x616485a5057a0c42a4,0x5bd4861a528a918a43,0x31254d52a4690b1388,0x7ab291f7a4bd3b25cf,0x5dd233d4b28fcd1a49,0x9ded1a893a354e6bdf,0x4e58cc49519a462f06,0x614f7ea3c7bdfaef83,0x3abb38377e3d38fbf2,0xa65d3bf9d7129dfdfe,0xa8d6defae9d1adfdf5,0xe71169d62f2d3da6af,0x2da954ff4e8be7a370,0x1b1bb377c46e24e8bd,0x77c4dd1ea66cce8aef,0xbde24abc7451b0b2ef,0x3b4f7c2a31728810e3,0x49b3ffb45df51e896a,0x983778af51916c362e,0x4a69dff5ffd8d6a758,0xe3ea25a9de4b77764f,0x99cd052cc9bd2d859,0x6e3409f252ba03a0ef,0xc8f0270d697aac8661,0x9c21cb580f45d2890e,0x4e003d08d6d957c80,0x62fe95bf8f5a8bd256,0xe7fac4e8beff595ad5,0x197f5e39644beffada,0xde369bffed3fc5ffd9,0xce26e6562af6ed1703,0x13f5999d995d]) (by decide+kernel)
def stopd8_24:=stops 40 [0x4efa41031de119dcaf,0xdc77b80c88ef08183d,0x7863fce0638f3fc322,0xe06a07f98f862fce24,0x1fc318a97e735063fc,0x5f851862fecb47fb2b,0x8c317e3fe18bf0c30c,0x78fe6aa3f860952fc6,0xc5eb20c5eb20c5fd9,0x5fd988fe28218bf1a5,0x5811fb582acbd24272,0x13e92358af9d58bb25,0xe3763fd63af27c29eb,0x1940ff1331fc4cc617,0x2fc95a187f92a05f92,0x558c2f495a]
set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 219 1194 [0x750c166cd3eb313093,0x71dc0c5b3af86e1559,0xd9b53bdbff175af0b6,0x357f1f85fe96f2df7,0x54604385693addff4b,0xd65f7dac0aa2df28f8,0x147a46f777e32c7855,0xfcc626726becacc9a7,0x5681a3027476df98c2,0x9e395affda3d799aa4,0xc5e25258a4d146af05,0xf7dfa9b1f808819fb4,0xae4361f329f38c54ca,0xe14e84bdc86ea7c286,0x5e2e76f9ddce1138f2,0xe9f172e70a76af3a5c,0x29f03e771791973b7c,0x694bc7cbc8d9c85caa,0x7c2b3d5e3e3642e910,0x6ce5b7ca3202f858fc,0x41048d2e05f00411e4,0x820529883e4b2eb60,0xe772dd5c]) (by decide+kernel)
def stopd8_25:=stops 40 [0x3f4902187f928430fd,0x244615f3861764810c,0xcbd1875e4f8538c27d,0x1ba22b4211b95a108d,0x97a46e38bd3846e5e9,0xecf23f91bbc2f5d11b,0x5505597acf63fa498f,0x97b082acbd09b0ab2f,0x597a15629a5e840855,0xab4457840ab2bc105,0xd6790ab2f42ac6ecbd,0xbdb350ab2f42aecccb,0x4bdb370ab2f42ad24c,0xacbd67b0ab2f42aece,0x855a22b4205595a102,0x597a15638bd381565e,0x55bc2f5d05]
set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 113 1217 [0xf23089aa230626185e,0xbb1358132013481310,0x1424baff77e4626b81,0xb409b209b009a00313,0x6f9dc8d9f68d89b609,0x6a02689e133c132ce7,0xf9c4db04d704d51c2,0x76e11bb83cf37cfce,0x43b7ec783b7c5fdaf7,0x54201e88f4eef09b80,0x8e1378025013740250,0x2edbba9c28e270026f,0x44df1c8f4e26e86f3f,0xe02501384025013803,0x6bf9701286dc09436e,0x9c609c4]) (by decide+kernel)
def stopd8_26:=stops 40 [0x53aa27e72a2eecec7f,0x93f3826cbb2447e5b8,0xcf47f241ba5f85384d,0x2fc900847b9215f2be,0xe482423be7422ee742,0x9c5d9220b2f829e113,0x4085393e48514b7081,0xc29a5dda08ff67e3f8,0xe481503fc29c5349f9,0x8bf24b0bf24b011f,0xc08bf240011efc07fe,0x477920808ef9c08bb9,0x871be48e0237c9024,0xf744811be14e089f24,0x83dc900307b1204f0d,0x24b801ee4804]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 370 1245 [0xf20d9549ffed930250,0x3d0e87689ca09c81d0,0xaec2aedf201e81540,0x3513a0f53139c544e6,0x37f89d203033ce44e4,0xa30603e9c89ca784ea,0x7d3913b0f09d65398,0x62770f44ed11c4e60,0xbd33a107b4e89de33e,0x8ab807a1d13ac13a82,0x791fc2832bb139c023,0x89e07bce72d4bbbc29,0x1b389e40b89e214ae8,0xc47e89e809e678a539,0x236713dc13d813d4c7,0x63627c827c052bbff,0x7b44fb04fa3bfc798a,0xf779a713ccf09e21d2,0x389f80d89e853adcc8,0x47bec353bc52523ddb,0x404140013fc13f813f,0x429d6d647140c14081,0x5c8a0c0a0a784f9050,0x102d141cf619a35147,0xa180a160a140a120a,0x4f53c28782871a8a1a,0x81760c50704fd04fa0,0x4c0f8a240a222d8c28,0x79027c827a1e145014,0xdd83a713ec13d82342,0x46cf4e9d6331454970,0x1460145c14581454a7,0xe28e028d9e14681464,0x147c1478f0a3a23f34,0x91029082900b7c16a7,0x3f8062928292029182,0x3274f91b1b87914201,0x81820314e8a2a0a260,0x3c7451602284827f9c,0x6c5dffc50a050004f7,0x98274dffc51705460c,0x8a18f142c14043be14,0x408476bd393a628c02,0xd1490068c20f914301,0x86828182939ee69ad9,0x298a29280c0c119c22,0x40a5200e80a50380c1,0xa5a0a580a567958a5,0x5103cc8a600a5e0a5c,0x323c2988ac09f00620,0xa6c0a6a0a683853305,0x829c0f7914dce79418,0xc53b053a09e29c8288,0x829e0b5b0a5e0a5c23,0xe0a7c01be13eb7629e,0x78f454139cb8a800a7,40]) (by decide+kernel)
def stopd8_27:=stops 40 [0x3dc900807b9200d8f7,0x800f32400b1ee4806a,0x4800e3cc9040071920,0x849c55849c5d9748fe,0xce1c5d9c9c5dce4455,0x6977386ecbb9cb825d,0x9cb8655ce24d2ae712,0xe2ee72e297738ba4bb,0xb1fc9522fe73c2edd4,0xf254821de14e109f1d,0x8de1076caf24103d4e,0xe14e108f0a708578ed,0x4e888f0a74457da18d,0x5f8539c27d11d791e1,0x8538e27d7247f24146,0x168a37]
set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 250 1346 [0x766aef93de407a09df,0x94cd13d27247ea9482,0xd56a91b6f582aedd36,0x893e2149ca224ea378,0xfa415a83033c29ff0a,0x2829205c9b1334ed31,0xa414e2d7c0cf09cb57,0xdbc4adb49b8fc4b51b,0x92511a948cc75f033c,0xda3afc6af893a3547e,0xb956dd2e01f4e4b6ce,0xfb5f1ebdcb807d0322,0xd1a9c51a81dbe4735d,0x7d1a8b9dbe7742a2e5,0x4db207cf0ea2575a72,0x803e916bbd6dd2e01f,0x2eaefdaf895ee5c03e,0xd725b70ebc50e81dbf,0x5c2cedc5a01f4f1261,0xb93a68d9d548dfc41a,0x94ed811c4d823617ad,0x8c565c9abc831b1b87,0xc24b76876d9a67524a,0x7093a6d72946a95064,0xeedb82361333408d9b,0x5797011c6de6dc628a,0xe3bebcef2e023807af,0x8d9cad271fe3bb7f5e,0x14f972ae334]) (by decide+kernel)
def stopd8_28:=stops 40 [0xe829c9f67f1fd9f47f,0x9f0a7b4727c29de13e,0xc9f0a7b4927d9f429c,0xfc9f0a72e927c29d24,0xd349f0a7b4b27c29d9,0x2464e5f0d1922fc29e,0x8694bd24c8bd24c8bf,0x8bd5c71fc908396e4,0x7fb4f1fc8a4117a453,0x92bd5e47fb511fc6f4,0xf5060bf22944578422,0x4f97ea3017ea0274b,0x7f11f505fa81212fd4,0x5037a5fa815d2fc47c,0x2117ea026cbf50a8bf,0x205417ea]
set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 195 1396 [0x40471579bf2408e1ce,0x76e6fc93bb7d1daf4e,0xa119d51b2340d2e16,0x34b879f0aa8bea68c8,0x4f85460608a8d93a48,0x116620608a8a5289a6,0xc2cc5e855cb8a52bc4,0x404704db25c3cf9517,0x6a7543cf4fe3b0beaf,0x938fb6cedf3fdf5b7e,0x13272949eeacb809f0,0xc8019ab71f2e468134,0x52e79d691ae0190d40,0xc7547cf8dc532654a7,0x9f680f47d2702d84ba,0x989e9739724816c35d,0x3e42d4b901e801e8e3,0xa9727a4e03d1aa5290,0x76f56724ca8d6d2f1f,0xd39012e725bff5266b,0x1e24eb4e4f77fa378]) (by decide+kernel)
def stopd8_29:=stops 40 [0xa997ea0117ea0534bf,0xf505325fa84db2fd45,0x8925f975a82fca647,0x505d88b8fea045cbf5,0x505fa81c5d84505584,0xc9f261c04fa8785fba,0xbed5c7fb551fc98427,0x690bf2614457930842,0xf885a42dc585216e4c,0xac8fe29290b71fb485,0x5fd60490fd139485fd,0x15ba43fc2e47f0b918,0x328243fc62c6243fc6,0x9fe28e3121ff41217e,0x90bfb43121fe3120d0,0x421890fdb4]
set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 301 1447 [0xca43e933449d56fb52,0x5357be87ddf4eb754d,0xdefd04b8a70f92a4b8,0x9cea494a5687eaecf4,0x5232d56812e724e04b,0x74be8eca54653fc9d1,0x7fc8f52f4ff48ea494,0x853fd6d1789352dadb,0xdf29b01903fad5204b,0x9147a821e2aa46de8,0xcdeb550d5e7fa52064,0xe03012e13b8ae6af3f,0x6f4ea9db7d7e15566d,0xe204b86292525452da,0x2f4a697538a7746ac7,0xd1ac755b22f5f48291,0x404b88c3e2d5294bb6,0xf46bf1e6e1baaf713d,0xca5b75c0c0fa36fe81,0x71e5d38180c8781e3c,0xfc8c3e12643e8f90fa,0xc0a21c494f252ebc87,0x8d53f40a2053b67579,0x7d21519739727e7028,0xc819810a24a53c8144,0x31f24fa3ff12e59fe3,0x1f2f3b1a3670f8bbbd,0xe8f87c0820e3ce5e3e,0x9c1f2dfe4041091295,0xe1178810416a27a5a8,0xc0be008700820b92df,0x808237fbb1a367dfe8,0x1badfe1fd89725974f,0x1fdffcf91f3bfcbd]) (by decide+kernel)
def stopd8_30:=stops 40 [0xe821890ff0811890ff,0xe1fee86243fc10c487,0xf968a42fd2e47f1891,0xafa42bc375217f6b63,0xfe721243fc24248778,0x14888ef20b485f2268,0x56690bf0813890df08,0x208bf48d485fdae8fe,0x3fc150487f86c8fe1b,0x80921deb1217eb0124,0x7ce02487f824888ef0,0x90df049071be701243,0xf6811fc124786fba04,0x1121ded0210afa490b,0x91e90ff081ea90efa4,0xf394121fe63e90bf38,0x2d7c7]
set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 288 1503 [0x85ee1c1f17c817d82,0x179817cc7be0f845f7,0x670fbbc5f80962bffd,0xbd872bffdf07c53b,0x217ec17e817e40f8be,0x17f417f017e802845b,0x8bf672ce42ff8e17f8,0xab7fe5f9bb07f59c9,0xfd02080fe5c60011f3,0xbfc3cb38343009777f,0x18040feff171808815,0x80c7f42fb1ef2d0350,0xcb86031983c7fb8c51,0xf7637f5e170ffd062f,0xe4605251810062f701,0xf7591b3b8a1b1818a7,0x82fc042a1b69a9ad06,0xc120c100c0e3dfa090,0x692d38c180c160c140,0x5acf6fbee372de9c30,0xc18385af45f721a69a,0x7c6040611251840183,0x30282f581f17ccf0bc,0xf8bd639b563dc577e,0x98efefc61205f93ebd,0x6346ced683f8f6f430,0xbcc739717acf77e1f7,0x41f1b8c1c0c0e0c280,0x1f0b3183c1820e7969,0xf87c5c610190ff8ef2,0xbbdffc6091ef861437,0xc3091f43e0c987d18b,0x8545a0998fff6737b6,0xf23058ceb1e30501f1,0x85ce461605fa19b2a0,0x2040bf633634118301,0x30c830c00661cedc98,0xd07680cc021db9366,0x40f230e830e030d83,0x4060103e30f1c9ca04,0x18c3e0bf80c43cb40d,0x7b7f8c280c4007dd8c]) (by decide+kernel)
def stopd8_31:=stops 40 [0x52fc68d217e14690bf,0xfcc9d217cbae3fa409,0x8d2a42f59242f59242,0x17a30a50bd141485f,0x185045e8c2c22f4615,0xfd76c7fb631fed847f,0x20c295e00614bfb651,0x4117f6ce3f8c2a22bc,0xf706125f803092ecc2,0xe00b0cbfb6b1feda47,0x864f961a22bc216195,0x5fdb68fe587b89f705,0xf185fd61408fd14272,0x17e286403fc93c7f24,0x6028bf602861fe2a0]
set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 121 1569 [0xb95205096a9987d38f,0xd5013a23701427d5bd,0xa08b8a2bdcd4acbf46,0x9a24f5e676e9216718,0xbb408105e2ab5ae512,0xafb8c0d42d57808839,0x393aeba1a49d01a82c,0xf868ea84a32f702922,0xd0d970465e51717bf2,0x1b8183f12b7792e167,0x6e2465e265cc87ccf8,0x58b4abd7ad1ee27238,0x164acb5bb]) (by decide+kernel)
def stopd8_32:=stops 40 [0x187f8aa05f8a1940ff,0xf0850c3f6d0a2fed0a,0x87f8a0430fd140861f,0xfc5542fc5582f9c0a1,0xa3dca0a047e8a0992,0xc2828ff085051de00a,0x32fee0a2f9c14147b9,0x5203dc502407e8a08,0xf9c1480ff082901de0,0xfb711fc8fc516f6de3,0xa3dc50af95e28374b,0xdedcc7f090851de021,0x50c117f6ea3f8a28a2,0x145f341408fe1431fc,0xeb05023fc502a07fb4,0x2810419feb0517]
set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 220 1592 [0xd2e7107ad3e4c44bce,0x3db6c91c7d718fbbc5,0x6b202080604388c0be,0x7c1788c6ef99f34619,0xbc92510731a8ddc8ec,0x59162ca1a7aeed6bfb,0x5244b24f61464e2892,0x117aba5e4c92c66210,0x432f16918dd48bd56d,0xd47df6e22e11c8a4a6,0xe2c597295b8bd65158,0xb74393293d451962fe,0x1708ac46e2c968b18e,0xb18ed462e3777ed691,0x31d65ebbb64c836555,0xc620c82ca41816e32,0x4a4fd0d923b25e2f0a,0xd23a5d92f1034a3c32,0x69855df03869474a53,0xaca9a3e2142eca9e24,0xc1bbf1f8cbc95958fb,0x9ebefad2e6b5b5aef]) (by decide+kernel)
def stopd8_33:=stops 40 [0x47f9e145f9e1408ff,0x40b11ee005023dc00a,0x7c5024477841408ef1,0x8df140871be705023,0x5263f8502786fba14,0x8bf5c0051fe29317c0,0xf801458ffd428bf5c2,0xa3dc20014758a2c5,0x809028f7002931ece0,0x1ee005363dd700147b,0xa2c7b80d428f7002a0,0x80051c61000a3cc00,0x8517e8a23f801438f3,0xdf4820a3bd144215f4,0xc7f702911de10507a9,0xe142765f0518a2fedd,0x28384b]
set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 302 1620 [0x674358b7ba7a27beb,0xaef7b0e3633902c675,0x199419805a4f13f5eb,0x9dc19d8d633683349e,0x67806ee8319cc19bc1,0xf867c067b067a06790,0xc66e066a066606612e,0x40590633d8c831bb20,0x778b8ce07d19acf0cc,0x63018cfa13c7ebff83,0xf20c2c8cf863c66c06,0xc4020c530b3b20ee,0xc3700c40cfe0cfc2b7,0xe1c68035dd027047c3,0xb3f8cea3d1a04675a3,0x1542bf7d1a08c62d18,0x7506840683067e13d0,0x15697d1eb8634280c6,0xb70cfe03d5f37514f1,0x862efb5149a2c8d002,0xd100d0e6be8696b386,0xc3450ac6781970d120,0x3a5e0c68d068c068b1,0xe8d1e3d57f117a8d1c,0x3c6920691069006792,0x1a4c57aee8d100d0e2,0x8cee0d2c2d1a541a50,0x698358d2e3d65df47,0xc02e1ac69b069a0699,0xc69d1eabba8f1a70d5,0xb1633d032d17468906,0x41a80f0ba8d3e0d3c2,0x183510ad68d305d1a8,0xc1a94346a43c33b835,0x641a401a281758302d,0x63458a8d4e0d4c3d1a,0x1aa057b80b7191a4c5,0x781a681a501a441a30,0x19ec196c1aa81aa41a,0x4d1a981a8802dc1aac,0xc1a6c1a541a481a341,0xbdb0b2e1a9c19f01a7,0xab41ab0db1b8d5013d,0x6c23571b61646a9191,0x3f631abcc7b20c6aa3,0x218]) (by decide+kernel)
def stopd8_34:=stops 40 [0xa2fc30c517e33a28be,0x17ac8517f6f23f8d18,0x8838a2dc694517ac85,0xff6fe3fdbe8ff6f63f,0xfd2547f0074e5fdc08,0xe0c7f263d05f942632,0xc2fee147f1614952fe,0x2c3a0b7282c25b8b08,0x45b801612dc00b097e,0x4bfb891fee1c7f161c,0xf09da85fdc58fec027,0xfb0274bfb8f1fee347,0x600bf09db85f5c88f,0x4c7f0092a5fb418fed,0x1d8942f6e]
set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 84 1712 [0x3f17990ededb3e7b83,0xccb9abcc2cc9ecbc28,0xb2552ffd56604d04f6,0x2af3daadddb5599337,0x2c2d17b38f3a4489ce,0x6a2490bc523cecc452,0xaf3e60658a93842d13,0xb3acaaaedd79aa0658,7]) (by decide+kernel)
def stopd8_35:=stops 40 [0x72e3fdca8fe76280bd,0x1d897f7363fdcc8ff,0xce8fe01a1cbb6851fc,0x972fd25c617f73e3fd,0x65fdd18ff7423f804,0x3f8c1d42fee947f603,0x7fd83065fdd48ff74e,0x689005fdc1832faeac,0x75a3f806852fda247f,0xbd1ab68b2f7010797d,0xbaf1fc6ac117a35708,0xfeed47fbb31feec47f,0x688af0835657801ab2,0xfb4687d97b81a17c35,0x83a3]
set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 61 1727 [0x661adc22f6cc32732e,0xb3e6cb8b9b3e6908eb,0xe193db3661c365966a,0xabcd567cd966ce1cac,0x20c566e265cab25af9,0x9082408fdb]) (by decide+kernel)
def stopd8_36:=stops 40 [0x508bcbfbb71fda3c7f,0x25f1c22f2ec0117976,0xce02f5264594b7c01c,0x4997180d7c17765edd,0x12dd7a701778067cbe,0xf47f718042cd710b69,0x117e21630bfbbf1fee,0x2165b8010b2fc42c,0x22bc208595e21788b7,0x2c2dcb7702165b885a,0xbc51fef0c7fbc11fc4,0x66e37d8602fef1c7f,0x82a17f7963fde48ff8,0x3f842980ef298011fb,0x7f233c04fde78ff79a,0x2f44]
set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 51 1734 [0x18d903abf3b74d2703,0xe863648364036486b8,0x31b2806b4edd7781b3,0x863658e6418d940308,0x2e1830b3ac6cc0eaa1,0x337c860b23668]) (by decide+kernel)
def stopd8_37:=stops 40 [0xe3e027f6602fef4c7f,0xe0b85f5eb8ff7aa3f8,0x600bf0071e5f9ec05f,0xc7f008a65fb498fed2,0xc200c0758068f2fd14,0x47f018371bee006037,0x19e757809fbdb1fef6,0x2dc67b8c088cf70130,0xe13788d5c6037b02,0x5db8c04fdeee027dc6,0xfeb04697b7be3fe4c0,0xa547f0df605f8d3d62,0xc617e11a30bdbe11fd,0x1be1324f86fd42fc69,0x888ef2811a5eaf68fe,0xdf2]
set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 101 1742 [0xdf9d838629d543c9ae,0x23aadbe181901be064,0xf39a6fe867550e3b8d,0x18a69a75958edc2231,0x6b81b20f5f0cedffb8,0x893a92ff017c713922,0xbe265714759c5c5173,0x92f7280be00fe3d900,0x5deca557dec9632f5c,0x562cca57b588d80be7,0x25088c]) (by decide+kernel)
def stopd8_38:=stops 40 [0x52f869ca17e45a50bf,0xe31fc214234bd0df1c,0xd05eaf98fe1bfb0bfb,0x5ba0bf0dfd088ef08d,0x35017b7ca3fa4d8fe4,0xbd007665e8d3a02fc2,0x6971fcecd115a76788,0xf1e508d2fce4c234bf,0x8dc45f8008d2fc7947,0xe846b4a97a11a88af0,0x5e846a4d97ad2e11a5,0xa5e846df397a72611a,0x6e22f4004697a3ca11,0xdf00d8ff08d445684,0x7e1be589f0df0058df,0xe54bf2b91fc015c9,0x1ca8fe]
set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 165 1749 [0x781b6816f636c85f65,0x6df005f1c36f0e1b,0x6e406e306e206e106e,0x6df3ae37283708ef7c,0x370837303728cc6e60,0xebadd6eafadfae3720,0xfff5c6e71c2b82ee6e,0xa47b1ba016363739ad,0x1bb41bb01bac1ba81b,0x17cd5c374868dce6b,0x5002f83779cd5f1bb8,0xe1b981b741bac65c37,0x91d7ebadc6f11c3780,0xf5c6de1c37a0379837,0xdec3d8dea4a3789abd,0x1be81be470df00dee0,0x7d9cc6f606f206f135,0x1be01bd071dc6f71c3,0xfc1bf81bf41bb81bf0,0x70109f9fbe3801ef1b,0x378e060a381037e88c,0x5a2ed7ba8e0a0e0873,0x51c08e637f1af31c18,0x811cd5f1c1cdbf75b8,0x3840e1bfcdbaf370a3,0x39abfcf5fa]) (by decide+kernel)
def stopd8_39:=stops 40 [0x91fc69c017e45a00bb,0x8d3df597e34e88afbe,0x725f8d3a4d97f7da3f,0xd19bac5edf78fe34e5,0xa02f466ca17a33630b,0xea3fdf98ff7e23f8cd,0x88af003365fdfb8ff7,0x8fde82fc7eca17e336,0xbf91fc524617e93a3f,0xd2fc527416e29250b7,0x8a4802fefec7f14949,0x115e29388b7149005b,0xf2feffc7fbfd1fc525,0x8023fb81813e6fb009,0x27cbec031fea04f97f,0x714]
set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 81 1792 [0x3830b5c2c7033996ae,0xda6a3b8b156d971ddc,0xe140e120ae1470635b,0xed91c301c2c15ec2c8,0xf31c3c1c381c3467cd,0x9bd8e240a388838802,0xc5e62b9ff8acc7131,0x1c505fe384838802b3,0x2e8e22738e206b1c54,0xa0e2e0e2c0b7b6470d,0x68e245de708e140e1]) (by decide+kernel)
def stopd8_40:=stops 40 [0x7cbfc051fc8cc27c9f,0xf80e3f8e384f93fb02,0x1274bf30b1fcc2c017,0x4fe048fee0004f9be0,0x13ee1104f99e75613e,0xe6fb808309f37d15dc,0x680bd12b285eb8d413,0xf895822f44ae117a25,0x2565765fe068ff8163,0xc8fe25781e5f95d8fe,0x5e25788bf002565fb4,0x3be3f895a22bc20959,0x5f941812fc6046176,0xe0c097600604bb181d,0x92ff04c7f0f1c112fc,0x151fc3c477cbf0f169,12]
set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 150 1806 [0xd088e340e320e30332,0x6de38d9ccdf0c87130,0xc7408e3873da6f1751,0x8b74d1c74d45e7b751,0xe3c0a38f838f10dff,0x3b1f8e423d8e3e0e40,0x23072209cbf55f00f8,0x9470e48635bf5dcb47,0xc39403938e1c98471c,0x2c727358e4c0e4875d,0x5c72b072a1aece3948,0x727358fc72c1dd75bf,0xcc08fc72f072e072d0,0x231c397839503910e1,0xc7310efdd6e6472b07,0x3307321e9db3abdb57,0xb8e683a6d5fd6e6fc7,0x828e6c066dec735256,0xe721dd79b8239c039b,0x80e760e740a4f36af8,0xf5c73e073d058370e7,0x1cac73f35]) (by decide+kernel)
def stopd8_41:=stops 40 [0x12fc3c4617f583c4bf,0x83c4bf0f1405f940f,0x257800f12fc3c4117f,0xe07897e1e288af081e,0xde1e216e5bb80f12dc,0x25e30afac25e57a2c8,0xaf08512f2bca09795e,0x12f2bc4bd015e25fa0,0x91ff05c7f12fc45780,0x85f9cb8fec023cbfc1,0x7823f423c2649f08fa,0x7a23bc21408f3bca04,0xf2fd81c7fc1b1fca04,0x83a3f847e84477ec08,0xbf08f20f2fae04797d,0x1e5fb408f2f823c724,0x3c1]
set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 146 1856 [0xd071216e6bb8b5dd9b,0x2e8705c5ad1b89ee05,0x7534b95738ef8eb2e0,0xe814a75ca2f64e0294,0x5c96e9120294949ec8,0xf357c8e814a6ae579f,0xfe25aba6fa24e02944,0x6a51fcc409809cdd13,0xd14a97acdafd739529,0xf9f63fd884f513e6cf,0x15897d8ff235727403,0x5991d7b2674138caf6,0xf7d25252828595a524,0xa8f5245994d92a0a3a,0x3dde30fecd5063f864,0x1d7b023c95bd]) (by decide+kernel)
def stopd8_42:=stops 40 [0x3be5f9868fe61a00bf,0x23cdf0011ed8ff00,0x3cb13e0023cb1be126,0x6fc1f1fc20008f3ac2,0x823c384be45b1bcd7c,0x8ff9023cbb19f08f2f,0x1fc110a97b8423fb05,0x8bdc251ff08c7f60d,0xa2725fe1389c97ed36,0x7f8522725fb4e8fed3,0x9c93ed3e3fb4f89c9,0xf6b7e047e89cbc27dd,0x1fa15f5811fb59a023,0x2786ebaac08dd3d581,0x2f1ff0b47fc2b1feb0,0x560ed2f70c47fc]
set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 142 1885 [0x5f23bf7571389eecb5,0x23bab7eadeb393ba6d,0xabdf38b45bd24592ea,0x5e6aebcceb5a4c572a,0xa923acdf8dbf146277,0x74aa8df8dbf23344ea,0xcc923119bb7a335574,0xa112344dce18944ecb,0xcbcb981141db890a72,0x73f64221542765e8e1,0x59084550b9ee59f9de,0xee9fa3869f832017cd,0x851d3defcd3f5f5dd5,0xc21f100be660de642c,0xbc9dd90b21f3d]) (by decide+kernel)
def stopd8_43:=stops 40 [0x86a3f861d62f70cc7f,0x371fc5f6b15f92b177,0x617e20f58bf6558bdc,0x544bf11d1512f90bc,0x9288e8c3fc476017ec,0xf6023a5fb011d187f8,0x8c2fed08e97e23b40b,0x82187ec211d187e8f0,0xfc927cbec39185f88e,0x90c3ff9402fd824f97,0x2ff915b97ec3917ec3,0x147e45ff2a05f8c5f2,0x4617f6b917fc8684bf,0xe40861fb0b90c3f44a,0xd425fe1df22fc4a47f,0x21722f5a847fe4]
set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 177 1900 [0x7659090ac9ae65eef7,0x9c9c04984e2d49d2ee,0xd19393b9c0e2252d4b,0x20a3e5a9791ca977d6,0x755f024cd607b00c08,0x88c55ad58bc663add,0x452eba29db3aa97fae,0xfad7f08ac43ff0318b,0xe81026ac81da7c49dc,0xdaf9c9dcf765d40ac2,0x38871235b64b9c0e21,0xcecd9028003d867e20,0xc51fd018b1fb6b3b2,0xba131630ffdb127168,0xb1c80d508082342627,0xa27168bc59b8e445b8,0xd46ef83ff10a8c05c0,0x238602e0115ff45628,0xf03540cd9321f80b81,3]) (by decide+kernel)
def stopd8_44:=stops 40 [0x8117bc8117e103c8bf,0xb917fcb717ee3917fc,0xc2ec40c617fc9e17ee,0x76100bf125805b8b68,0xe017f87b00bf6100b,0xb00bb5d00bd1031fc4,0xa017a1aa3fa3a8fe2d,0xa2fc496817e0a017b0,0x58430fd30f185f892d,0x87e30bf1250430fd12,0xe5fb03992dc6346177,0xec2817e316c0bf6056,0x605fb01a12fc51d817,0xdb0187fb0111187fda,0x1819a5fb01819a7f8b,0x6037e30ff]
set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 168 1933 [0x307e577e87fe0fc3f2,0x946c87e8fccecce3a4,0xcc9c58e715b864e286,0x812c6a5cfcb3d22186,0xee7e8e1e7e44f2f3dd,0x27a7f2e27025870c4b,0x157faa158d80823506,0x263eb132ffa7b17e11,0x1264de5f947e02082f,0xc50200088c5977d5d0,0x80563c112fd7f5fe48,0x756766b59f37754bc4,0xa817816bec5ed7d937,0xb60627bb035c48bfbb,0xed7b5b101301017817,0x2371e7535a96d67554,0x6cf7fe72bbabb9eeb8,0xf48ac5e31195b538a4,0x18b9c56475977]) (by decide+kernel)
def stopd8_45:=stops 40 [0x2fd802187eb08430fd,0x334bf17b605fb0111,0xc0b76037e5f8668fec,0x97ec1016ec1017e10a,0x840b02fd8422f5804d,0x18825fb0045eb0045f,0x1fd822e97ec310cbf6,0xd830c97e736c0bf45d,0xf1817e3ce3fb01e72f,0xe9817ec3717ee1817f,0x8c2ff114617ec1e17e,0xbf5830bb209185fe23,0xd5027c51e813e32630,0x47f209a05fad9d02fe,0x624d02fd6502ec82]
set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 255 1909 [0x2c3d30bf8f00117fe2,0xc0ac77e05eb1ea8f66,0xd69747ac35463d5804,0xa82800b1ebc1eb8563,0x8112fcf76efca3d61,0x7a4f747b207b107b00,0xda83da1aada3e71ecc,0x70fbfca3db83db04e3,0x1ab288bbba8f7077f4,0xf740f723be3da0ed5,0x41ec01ef07aac58f76,0x19957ff3aff1ef41ee,0xfa35b640bc07ba07b1,0xf82ff56bed02f02fd7,0x4017e3e017751efc1e,0x1f081f047bf57fdd8f,0xf1f145fc7c40bf1f0c,0x3da83d919830f5a2f,0xaecea0365ac3dd83dc,0x6067e751f1c1f182fd,0x4c0af50260672702,0x54357da4e3e49363e4,0x1f242ff9f51ed81eb8,0x77751f2846bfc9faa3,0xd983d78d7d63e59ceb,0xdd3dc3e503de03db83,0xdd591f304fda3f9634,0x608e9ebfc7cd355629,0xc7ce2eea3e30b78e3e,0x91ce3e883e803e78bf,0x8098191f1c5b7b8e3e,0x6ab9b2961e80bbedb,0x3bef3c7c781354f999,0x364ece63dbd9430fa6,0x19236b8fc9eb31cd56,0x1fc9587d531fa3e3ea,0xe8e1a7e9db646c3eb1,0x316d553644c3eb82a7,0xf0fb053e3e9d3]) (by decide+kernel)
def stopd8_46:=stops 40 [0x2186e8c98fe32740bf,0x56630bbc4b185f8a38,0x86eda1a127d844617e,0xf89a3f8c0f72bed021,0xc4f1fed0227c206d13,0xc2fed07b95e52368af,0xf20b185fdc185f8e28,0x78617ed0617e28a30b,0x7cb40430fdfc0861fa,0xc3f42bc10c3f560218,0x18f0dd740861ba7810,0x2765fe298ff8a23f82,0xe30bfc571ff1547f18,0x7097f8b63fe2c8fe3d,0x8c2ff1747f6a31fc60,0x250]
set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 142 2005 [0x7d93dc230fae47cb5,0xffab68c9e5763d40f3,0xbd2dee01aaf4fd6371,0x7de7d7429e76f6fcc2,0xbea6d3ccdedf58a3e7,0x3ed0cc33cad82b6f8c,0xfb43c8db7bdb2ea994,0x9602f875378dbdbd30,0xc313d365d9e26c0db7,0xddd82ab2ccf0b604db,0x6cf79df49fadcf0303,0x5283ff3dddadefdf1f,0xebefda7ebf8fb86e4c,0x587de17fdcd87dd3c4,0xb8d7eb6e0c469946dc,0xd53fc3ef85fafec9b3,0x3db9b2fe3ee8429ee3,0x8edb03dbdbe31a87e0,0xb4dedb98efd18b43f0,0x7647e239c09839649b,0x39c5e]) (by decide+kernel)
def stopd8_47:=stops 40 [0xb6e3fada8fe1da30bd,0xe3f8618c2f4674617e,0xbb19f185fb528ff8b,0x3f9478fe2fa30afc83,0xfd90c2f4c9c617e56a,0x44c7f113b05f8838c2,0xc7f45fb05fe30d82fc,0x82fc0582fc1582f517,0x82fec222bc2582bc25,0xe2fdc582fec0e2fce5,0xf2fec3c2fdd582fec6,0x50bccbf39da85fd421,0x900bf2271fc89ea17f,0x2ff18ea17f5188cbfa,0x541e9]
set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 295 1128 [0x38f953c1fccc5cf745,0xf9c1afe43e6828f240,0x547d105e79be7679e6,0xe3c43f183f082fe9e2,0x9e11b81f381479405f,0x3be8fa40fa26b862ff,0x7b0c7e43af0f6fe57f,0xfcc43f587dfe51f94,0x8c9f1f2e372f1f9c7,0x83f518fbf8fd20a3f4,0x1fb0971faef51ca3f5,0x783f70a86ae3f684e1,0x7e707e43da63c1823f,0xfe00fd83d6791b25c,0xfa03f99ed30fe40fe2,0x678a2818ef65a3fa83,0xff20ff00fee0fec0c8,0x70ffa0ff80ff60ff40,0xfe35ebeb3a2c3eff2f,0x4a3ff8f49c7f607,0xfdff1c9ca37efe4d99,0xc8877aefe375a771e5,0x98dc3dfc800168fee0,0x3171fe0efe74587dfd,0xfe31727b5ddfc5d51e,0xff40ff20c8a76aefea,0x98fc7af7f0add5e8,0x8ba8e51fecefe2e4,0x3fe0b63f50ce5200c2,0x603d7c64029a90084a,0xfe83f582b3201c9480,0x80a080919202087ca3,0x67ddb7d20209480b0,0x5b4a4069ddb4ded203,0xad87901c3b6cd861ff,0x92038fa2c810080f19,0x280481339c81208111,0x430ff9620541677690,0xd66948163eff2c8c55,0xeca19481702b49cacf,0x7840604049362f6e3f,0x40c840c02e408840]) (by decide+kernel)
def stopd8_48:=stops 40 [0x6265fb12d42fc7a47f,0x85ea308fe8c350bfa8,0x85ffca85f80a85d82a,0x85fbaa85fd4dc5fb8a,0x405e8848fe1063fd47,0x3184c97f8ca1325f82,0xc1325f94f8fe8c63fa,0x992bc004c97e787f3,0x3e702649f099445784,0x9dc4fb809927c26471,0xf4265e13ee82649f09,0x9fa53f023f4a020fb3,0xd0bd28d011fa50118b,0xd280a81fa8ca08bd28,0x7e94041067e945808f,0xf1404]
set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 285 1135 [0x620609464623e5374f,0x2ce8be3cbffb293fd6,0xd840d18f20487a4050,0x6e52070090344dca40,0xcd880b081d0bf543b6,0x120582054204020343,0x22fe410040f840f136,0x841105fed191c20904,0x5c27f3c3ca4120411,0xe7ba40d82903273972,0x564f20882094871920,0x20a420a0e7209c2098,0x20a8969e2e59b17c93,0x59050104615c38ef7,0x5c7d9482d082c082b,0x52104805ee38bbb09,0x17cc75cb53aa1fbd39,0xfc8830030c82f1ed90,0x5eef641894f9b1924e,0xdeeaf4fc9d9eef79bd,0x8a7baf7ec39d906253,0x98419176f676775192,0xec83206ef736418041,0x20d01b606434fe59b8,0x9363259f0b17e4c2ee,0x9b7de9c83331ef641a,0xed5c8361eff36abb3f,0x48341ee556d9eef675,0xc2d7fcdaae41b9f9b0,0xfe000be47eb48380e,0x1d040f041c83f7879b,0xbfd7b0907847e41d84,0xc13107c107a6d20f44,0x104a721001b0b241f9,0x421040f85130fe2232,0xeaa432858242204218,0x84703c13108c108a0,0x884b084a05c8490848,0xe41f83f911f20f8ed1,0x10980fe663defdeff1,0xfbd3bd909c109a1040,0x41083fa8f719301fd0,0xf74e428042784260b6,0x42904288]) (by decide+kernel)
def stopd8_49:=stops 40 [0x3b42140476802808fd,0x808dd385011fa50122,0xe0a023f4a021c6e9c2,0x7e9404f0dd745011ba,0xf5142fd7142f570028,0x7e00a163fc24c0143f,0x50eb0800a1f650b1,0xe00a6e3dc0141c7d84,0xe3f8028f0ff7400a1f,0xe942143bca07597e73,0x79cf842bc21413d3bc,0x3bdc04287784281d67,0xc54bf288b71dee0a22,0xbf0a3285eb138fe50,0xb1942f49b4a17a90a5,0x17e18650bd283d65f8,0x140952fc7fca]
set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 289 2131 [0xd43bc69ea25fdc4929,0x7e370f05353dd7bf70,0x295a5fb5f6dd95dad1,0xfc94377b2d46682fe1,0xf24e90d331b84e274b,0xb95a2fceb25fe3aa8,0x25f92a17314829ef15,0xff4317e8f0d4c5fff6,0x7b265f8bb5c9c1acff,0xb81323d932ff6bffa3,0x9947697f82b1e5e9e8,0x918bda3714cefd05ed,0xb5cd33c14127b66477,0xc9c50b87d5ede944ef,0xc750fb6e2493ab776a,0x407a3224cfb4809625,0xfc6b2cfbea9fca6c5d,0xc8d24befe8e92bf880,0xb4ffd34f4bef616b93,0x9a6a6f6f256ccdeb0c,0x9726793e196dbca18c,0x5593f9db92ab8b8a5b,0x93eec807c007e08e2b,0x9f4fd5224eb22e6b6,0xe42d6c95045f12807e,0x5a0cd8be3d6b2495f2,0xa4def978bde3261cb9,0xcc49ec98dc9b34849c,0x921599b8893dbf2f72,0xc7c1ad4a9fae0d153d,0xe5ecbfc65d6b1f517b,0x7b9b5d29ee71fbbda3,0x7809d16e0d53e5288b,0xf751374779d]) (by decide+kernel)
def stopd8_50:=stops 40 [0x2285e9818fe5096cbf,0x8fe20e50bf141285fb,0x2bc714117f8ce3fab2,0x714bf1c54457841c5,0x1024664f8428a296e7,0x6089f0853c5b8b18fe,0x7f8d23f8c6a3397e46,0xe378ff8da3f8c6e359,0x717610634ab0831a5d,0xdad4e3f842d22f4634,0xc214207a9da10b4821,0x88af2330857846a72b,0xa8ff8e63fe388fe466,0x91ff1dc7f085645ee3,0x457843b52bf1ec7fc7,0x3b54]
set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 90 2103 [0xf210f03d863a05990b,0xd0486e1ed4487a3690,0x404404378f5ee62cd8,0xe3d642e93657a8e361,0xaa1340891c47716cbd,0xec30224678e0448e0,0xfe387710f87de9c87b,0xfc10fa10f84dc2a867,0xf85487d1ca9bb74f90,0x8e1ee14ee2ebf6e121,0xcc20400375420401,0x1001d8604]) (by decide+kernel)
def stopd8_51:=stops 40 [0xc2ff612e97e70ed4bf,0xfc97c7fd84be5f9c1e,0x1fcbfd98fa5fec4692,0xbf22b1ff611597fb3,0xc2052ff623697e8d7b,0x13615613617640a3fe,0xb1e17eeb617fb07176,0x71c215f9063fe408ff,0x89f1c7384f8e3a22bc,0xe3bc27dd0e393e38e3,0xa4215f4b417ad523f8,0xa5fe428ff482683b5a,0x2fd9682f721c7fd012,0x6017e4ca1de5f0a0e8,0xc5a80bf2650832fc99,0]
set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 129 2175 [0x2004a4ec317020017,0x6302c40e0077ce2912,0x3a849d7accd03a809,0xd61902f4478e05e849,0x840c71df38a471c3c0,0x321d9266c3810a3110,0x3fd22eb4e8c4a3ef81,0x12887043c5eec48337,0xf446e15aa86af3fd23,0x95c638f28b476e1288,0xf5ecdd378e494853ef,0x617b031cdb933b0845,0x745b0bdbc40c702372,0xc42b17b188453ad102,0x17dcb3f202209b2b8]) (by decide+kernel)
def stopd8_52:=stops 40 [0x84ca80ef2650480fd,0x4197f72017f71aacbe,0xd1e3405fdc3a92fee0,0x32fc25c4077dc0480f,0xff226e17e3c63fdc1e,0xf0ae17ad5a3fdc6ad2,0xe022f6e022fc206e17,0x25c2bc25c2fc05c2fe,0xe0e2fce5c2fee222bc,0xd5c2fee6e2fdc5c2fe,0xc8b1fd7202f6e3c2fd,0x85b4bdc8f1ff2347f,0x5e8016d2ec5b4117b,0xe79017e2c680bd26d4,0x25184193e79016]
set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 164 439 [0x113411380df3f22742,0x489f16e44d9f722787,0xfb8cef24501ae7e379,0x114611447dcfe52284,0xf3ffb37ced525a1f57,0x5319f914a11481ddb0,0x10f4ce48a426def364,0x4fb08456e454045381,0x961229422840e0c22a,0x81807a807087d46f79,0x8ac08ab08aa368ca20,0x45804578b48ae08ad0,0xc13adf59d179cfe1dc,0xd991624a75e9154113,0xfda746eb439f937724,0x6114e7274652040d33,0xc0ee7fce7e45892915,0x208ad0653040e05c8a,0xc913e2dc8b308ae08b,0x6a335b9168724578b7,0x671c3913c116007691,0x33c8b6021c18f7542e,0xf786ee66d5916c116e,0x45c0f7d69def]) (by decide+kernel)
def stopd8_53:=stops 40 [0xfc910832fc42420c9f,0x20cbd2b11fcac420cb,0x6e7820cbf62f1fc58c,0x10657800832fcf0419,0x9460901ba10688af08,0x5ee4aa02fb24d017c,0x515016e28a80bf0c34,0x1090480dd1093a927c,0x2124fe4b8fe811bcaf,0xaf6311fc424113e102,0x4bf10946f2bf264424,0x84a22bc208495e0042,0x17a213b89f702124f8,0x42407ea020f2f726d0,0xd848111da121203b40,0x2f5a02407efe0480f,0x2bc1203d5a2]
set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 79 2233 [0xb907ac23865f7fbb2e,0x4f704166b4fa953e5f,0x3b8221060f6512d423,0x771daebadd90834a7e,0x65dcd3089247ee2e3a,0x6de1175d0aa5742ad3,0x44e642a8c552083c25,0xc320f602fb2e422135,83]) (by decide+kernel)
def stopd8_54:=stops 40 [0x3f4f02407a9e0480fd,0x88ed080901da00120,0x900e374e02406e824,0x7e8240f0dd740901ba,0x101f6010363f570040,0x201c7d840080eb080,0xbe842bcbfc7f37d1fc,0x7b1ff2747f085fe579,0x23fb198fe14680bd5,0xf1fc41d017ec9017a6,0xe3f8023d2ff2847fc9,0x8697f94a3fe518fed5,0x97ed623fb58802fc00,0x1ff29c7f4f51fc0357,0x6558fe01accbfca9]
set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 160 2217 [0x4e46192ab08e85d2a7,0x4e4640463846304629,0xd23282324c645b10e5,0x852330232c955a9ded,0x330c242919611880dc,0x60f652bb3ff88ea0b9,0xfa933b8488cd02446,0xbb5581ea6a467045b9,0x316fe5591a0119e0b3,0xd208d132f376797216,0x8f8108845f8b48bc08,0x233ce48ce25a6dbca1,0x3cae748cb08c136f37,0x3738e919811a000f83,0x109842604243d91a66,0x202141eeff91a8388d,0x6f629042a3db21548d,0x6a042e3d919a2a2adc,0xd50668326e5b8c2291,0x2b93db555e48d63995,0x61549ebcd55b549f3,0xaa46b80cd]) (by decide+kernel)
def stopd8_55:=stops 40 [0xf005f8023f2ff2b47f,0xe3fe598fe032c4bfca,0x78420f2bc010797e6c,0x5a8fee083cbf20f445,0xa53657e5b8fe8e23fe,0x1ba5d86eb1a95e1b,0x9723fa1f8fe70374bb,0x457841c92bc00e497f,0xc0e496ee0724bf1c94,0xf2bf2ec6f1c90b72dd,0xf6808bf15fc4578015,0x1127ff40108ff3c08b,0xfc7cc7f1f3005f8084,0x423ac042807e804712,0x6f279845ee5e8fe100,0x5cc]
set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 151 2264 [0x28e18449dcd9e6cb21,0x88dce2471371a475a5,0x281543b593aa861c30,0x3a3754add60623b01c,0xdfeb2423cc630e4cb3,0xde11dc0144873acd12,0x88dc6290f6847c95c0,0xd50d36556737f71590,0xff6af33b0fb6b6eabc,0x9c95d5a4fb5632979e,0xc392d56d1165e7a043,0x761ca8f613a0189c6e,0x20c27485148817816b,0x84ea190c84e8cdc8ed,0x55d0c6225cc6251a41,0x7809d5c0d7032206e7,0x111bd3a41aea6ff584,0x14eae]) (by decide+kernel)
def stopd8_56:=stops 40 [0x1845e8b1c22f564c6f,0xc11ff2fc7fc908bb20,0x3fc82d115e0082cbfc,0x2fc2040263fc204018,0xd2947f0094a5f840a6,0x14017e4ae3f802572f,0x28fe28a88afcc31fc5,0xa2a5297e28a1065fe6,0xf9963fe648ff98e3f8,0x6a3fa53a22bc025397,0xa4017f99e3fe668fed,0x7f6b7005fa54a22bd2,0x7f9a23f806b52fdadc,0x1f65ffe0fb2f8a2c11,0x59f8bffd40bf3c]
set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 127 803 [0xf3a65b95b3aab3b641,0xfccc183341dd141b8e,0x9ed5691dc6bfa47698,0x37a2cffaf9c4780477,0x7b5e8a373ffb1eb3ff,0xe1823bc7a4771cc5e,0x9047882f3daf46cbfe,0xd2f83f3d2ff314be47,0xe60a37e64ee28bcf6b,0xcd06e145d6f78e291,0x8b37e666f923d09b06,0xe9c8f505e7b759b179,0x9166a9ff88f508f611,0xc847c02461e8f91ee0,0x11f42bfaf7e47]) (by decide+kernel)
def stopd8_57:=stops 40 [0x8bf3df811fff820cbf,0xc834117e44a08bf3df,0x8ef09f811de03f023f,0x10e37ce7e046ffe048,0xfe04f0df75f811bff8,0xb97ed0c5cbe637045f,0x2fd6342fda502fcf18,0xf342fcf34047fb4083,0xf896822fda096823fc,0x477806808ff0db045,0x8d011bed01223bc234,0x7dd34046fb40438df3,0x2d1fda09697ed013c3,0x2342bc0342fc36c7f1,0xc342fce342fda222bc,0x193045f904822fd]
set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 311 2299 [0x9eeca5a925def4e5f7,0x4195a38fd4e52bdbde,0xc29168cc5d712498cc,0x9293332ed7451b38a5,0x3461fc1c481b597194,0x3d2b358fdad017c689,0xe2471e331b9388448d,0x7b891fb32d9ffca22,0x2a7203dc27f602f9f6,0x8f1e3632d99fb1892a,0x51f12082c7edb75ec0,0xfc48312663546c2478,0xff7233d8aa5612402e,0x90dbde9d2ff51c9ef4,0x7c40648239237ac953,0xc9fa5346937621b588,0xe38f23e4fc2193eec7,0x1a36d82190aecbe849,0x4636310b331b8f4459,0xfc951252f4da64f585,0x9eebc4bec3dc7191a4,0x890a7dec535c323ac6,0x67c31385ab96124468,0xe24302e10d1914ffc1,0x6ae18492021a162ff,0x76124c48890e7ddc4e,0xd8cff6cfdb21137dab,0xbe4fd3f3a8d9f27e07,0xd0d3ffa764d38d2e2f,0x9251c328f8ec34fc6f,0xba1a44d4fde3ad22de,0xc93f7b76c164fd1c8e,0x1bfb58c31224c74ffe,0xae993a999d82c7fd3f,0xd869fb3fbc708a7ff7,0xd2c0c49512224509f9,0x10d8ac353e3e9ab509,0x391827233dfa]) (by decide+kernel)
def stopd8_58:=stops 40 [0xd617e7a817e15f40bf,0x7d867822fcf2c2fc2b,0x5e97e7160236c02c04,0x97eb18e4bfcd31fd61,0xeb3354bf0cf1fd6067,0xf9c585d80585de6b8f,0x4196e2c608bd2b1045,0xf0008f7311045f8578,0x15e1011de36608bf0a,0x15e7011be15e0911de,0xe82bc11be15e0871be,0xff364117c15e09e1be,0x208bd41f045f20f822,0xf9e4832dd084117640,0xf8da9e047f9e135047,0x8ff041825f9e041827,0x3c19e08ff3c6320]
set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 258 2352 [0xbc2411ac7f978a9f1f,0xeda7f7e37eefc821c0,0xb54a69e10e85e120c4,0x1208787bf7bf1fe4b2,0xdc7bf48abaa1d1e2c4,0xed0613d4087cbab168,0x9ee092c04401e6c5c,0x4b8d68bc7935a0d973,0xfe6563d3ff1634f7e2,0xfd5225e125c257f52e,0x6c0ae35c7ae62428bb,0x4f2160571f769d2794,0xc7d3cbddfd3fbf3b27,0x916893d3c03e3195a,0x8c27d1df893225203e,0xfe3df9bf13b276db5b,0x6f09341d9301f0bbe5,0x49c3f454ff709d173a,0xf9335c1918a9709ca0,0x27d7422129f4e76887,0xbf422229d0553c87f9,0x62b17b4eda71b095d7,0x17f4442231ffc34f64,0x1e9c1111edec22917b,0xa7a727044a53844a05,0x74f7bbac6391208982,0x9c08eb4f26897625b9,0xbad3b3d5c9664bfd08,0x1d2364a9c96608a02b,0x9008a45152aca7b86b,0xb2472d3df59257e60f,0x9691667bf7e44c]) (by decide+kernel)
def stopd8_59:=stops 40 [0xfe08414bf3c08414ff,0xc47b803c08f7007811,0xc0911de10f023bcf02,0x7cf021c6f9c3c08df3,0xd4bf3c09e1bee8f023,0x9e0c12fc6d4f17e784,0x19e2fcf18c97e1823f,0xfe78414bf3c19e5f86,0x5b803c5b803c5f8828,0x5f9e4457843c579ec4,0x5bb83c5bb83c5f9c3c,0x11fe011d4bf3c16e,0x107f8800bf8808bf88,0x67823ffd0fe03d17f,0xfc018047f800cf2fc0,0x1d00023]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 429 2359 [0x58c24f43a18a3f4f4f,0x49e8125907bf63f4f2,0xe9608a88f953d1d4a,0xee4b294e42c9620965,0x4e92b5259c25983a59,0x30714045678a9e4b41,0x584b514e4b484b1875,0xe090a24a08b0bb4e4b,0x292d412cc3d845a12b,0x47474b04e9608b8f33,0x22f09603c24314f7ff,0x824388a8e86173a18,0x324b584b38f611804b,0xc232197bbd8462011e,0x7bbdab5142c08f1ed9,0x9825b0d59177496c35,0x496d12f4f76508cc04,0x6812dc4b2dd023c7b9,0x2e007cc23864b78c84,0xc3ca16f77b95e92e21,0x929fdfa3562f57b92d,0x491f96aecf4f167494,0xf8e525c8da764e9e4a,0x64f6d3c94900e006e3,0x69e4b991f3b2607007,0x4059dbba7564b994fd,0x611a80790ed407e097,0x69d27a787164a19303,0xb69c0f20e92e453e9f,0x951d3e9c975007e29f,0x3f69df34e193811b0e,0xdc044825c09448905d,0x1e2d3b4f7b0ca01b08,0x7b023c25d425d0a781,0x6e9e36194811c0e959,0xec2390971048a29e75,0x9b08ec25d87b08e8d5,0x49f03fc897735ff54f,0x25e4bb8725e025a0d6,0x2aca7844dd36a25e8,0x3049781efd08f02588,0x4be04bd8195811e874,0xc631fe1c604bf04be8,0x6c980097f33f62b0a1,0xc184bf83fc98209810,0xd02ac0424e5473b0a4,0xa13087bc0ab07f9de,0x3e33e4c384c3077c93,0x2624c64c403fc32c02,0xc055824d84c584c50e,0x4c019f1fe764f6d8e,0x8ff0424e347330a4c6,0xf931e637131c131a1d,0x3221320047e2b6f347,0x30a1e071a132613241,0x1d81cac4ca84ca162,0x4269330637132e132c,0x1ac6603b0127009005,0x392a2127e0b088ff39,0xc17a93341332112ca4,0x266cda2c0ae0eab25c,0xb264025ecd499c07f,0x26743a2f9e8dc39296,0x9340133e133c0a207d,0x34212984a4c884be1a,0x268c2688f071c133a1,0x1d27b56d3fd1b87]) (by decide+kernel)
def stopd8_60:=stops 40 [0x47f824c5f800498ff,0x1403f4048047e80089,0x800438db080011d600,0x17e0013c37dd00046f,0x2fd5f47f2871fca1c1,0x588df279045eb5c82,0xf8c78227c162786fba,0x117633e08bf041c25,0x7f0a08227c104a93f9,0x16a7d804772fc0184c,0x306f87c80307f8030,0x3128ff0f9004f87c8,0xa27c04a2fc018946f8,0xffd0c17dd00183f804,0x3100bf5c60bf5c00c1,0x82fcc0d897e3fa60bf,0x351]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 418 2429 [0x152932416be7b0f8f5,0x134a60ad749a43ee36,0xf093521350134e134c,0x2d73e89aa190fbd461,0x20f5df761d850b264c,0xe4d68b49ac09ab3c4d,0x2fe25132a132825a30,0x2688fa4d705e97540a,0x17e3783b0a225d26ac,0x783f97f37b6ecaeaf3,0x660a4d904d884d804d,0x68c2678497e6534393,0x614480e3c26b026942,0xa0c0426d426d05ff08,0x42658261098dc69d60,0x5b75f463373266c266,0x2d024226fb1e898a39,0xcc1d851309a6099f03,0x3996ec9537326d026b,0xa099709852237e89b6,0x48600f817a374ba899,0x30a28134e1340065c0,0x5b3252c4da84d8183,0x1b2cc2442de4c684c3,0x9936e6d4a18e849b10,0x6612284c704c39ce1f,0xa24ec126c827b7ccbd,0xf34f0918a7e7b5e820,0xf4f4f5b28660048e1d,0x6518aef4b85de12414,0x94c12203c869c9b805,0x82b6dac293024e804c,0xe469c24b0202f84db1,0x81893c049a7309306b,0x12714c9b71266db1,0x44c4958257dadbc25,0x9ba09b91588360b753,0x836389bd09bc09bb0,0x74e937e63f0a50137c,0xc1ad02a82704d64e01,0x860a56138437e4df8a,0x7317cf49c405938213,0xfcf138c2b271470154,0x9213900a5863271c26,0xa709bf09cb05939413,0xb2730164e484e41ac0,0xa139c137c1bee939a2,0xab6f3b10cc7139e0a5,0x13a213a01d9dd7cf71,0x2eea4ea0df93a613a4,0xc9d51bf93d89d109d0,0xf0cece9bc9d709d60e,0xb1c4ed1a93b213b037,0xc4ee9293b83d57749d,0xc709c21593be13bc39,0x41c11fac99d09ce09,0x26b14b8ba4ed8749e0,0xc93c613c401384393c,0xca13c82b027014bc46,0x7aaddac9901e93cc13,0x1751adab170e97279c,0x927a427a0164cf0298,0xd90458564f50eabdbd,0xab918aadebb1cffad5,0x550ac5fd27ac14c4c7,0x7a4f600]) (by decide+kernel)
def stopd8_61:=stops 40 [0x7e12660bf0930060ff,0xb17e00c163fcc08c9,0xd840060eb0800c1f66,0xe1fee80183fc0181c7,0xaee800ffe920bf0061,0x362ffa006c7faee85f,0x45f802f52ffa402ffa,0xafa162ffa002c7ff4d,0x802fce84015fd02003,0xc63600bf008f25fe6d,0x3fc225317c0022531f,0xf01317eb9317eb8026,0x4c5f8d8a62fc7f5317,0x934c5f849804c7fea,0x8bf005931fe98464bf,0x2004c75840098fb2c9,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 481 2512 [0xa3593dc5d2f44f685e,0x4f78511079f2f4b40a,0xcc6e27c827c4fa4f80,0x7d08640570745fd27c,0xd629906289dc0e8be2,0x15442a27dc27d827d4,0x3f613f46393f213f00,0x7837a8cbe05c862b59,0x8a6601d24c45235571,0x3593fa13f82d02a837,0x409d81d6f649ff09fe,0xcc2b4ccdf5f2f50c53,0x3e8e08ceb794002d0c,0x43144ee84ec847188f,0x2b2790278414d4037,0xa030a021a5140213d,0x50a0409fc09f509ec,0x220c07c0bd0866744a,0x944f484f2829b0628a,0x8c73a2fdb27f427d86,0x10140e389fe16eb281,0x9d8bf6f59414141214,0x60c94164ab49ff1ee3,0x3c9db369d283465450,0xe8ba370fa941c07202,0x22142023c9ed283c01,0x1e8274bc3dd894214,0x435aefb5d9f68ddd87,0x7031a3ca1321d1424,0x828542850d5df6ff74,0xf5901c077ca1739285,0xfaed3a50d050c850c0,0xee64bddca50d8f49d1,0x380b6d76727dbcec68,0x82bfa94321428389e0,0x50f08e7fba50e92943,0x8a50f807a157b7fc4e,0xcff02e4f072213b813,0x8288428801409b0ed6,0xf6a065851182c3a288,0x9dd05026cabcff465f,0xca1c26e50a850792b8,0x2c141a6ae2890e6ed7,0x1dd4a250de6a943414,0xda35289c71d2898277,0x3d5774a28009f31b89,0x3be145638a2a059452,0x7eac299027c76b0ee9,0xf90e5161a6b14505d4,0xa6338a2d00df11b206,0x2a7a5180517851704f,0xb4b628c47a4e5059ac,0x658c946614644abe,0x967fd6eb7b36f8651a,0x946c01727d28d4273b,0xa372ee3f07241bad5e,0xa2635079f374b40b90,0xf147214707dc6f5d8c,0xae25fa51d050f1aad,0x8a3b21bdc7af850674,0x1478694c1c9851486a,0xb90be05506a857147a,0x147c63175ab8bd6f80,0xb921514807d28fc7,0x22052198e5210b4a41,0x460a453566f09446a5,0x4b5bf5f64a480a470a,0x70144a4b370799a87a,0x687afb8a4a0a491686,0xc25185150668a27305,0x864a2e0a2c3486d559,0x149a14982ea292c28c,0x9e149c148a1478146c,20]) (by decide+kernel)
def stopd8_62:=stops 40 [0x3fdd004c7f804c38fb,0xcdd4c5fa3c8fe0133c,0x84c5f98d8fe63698bf,0x6785fba4c5fa6dc5fb,0x97a007d4bd003ea5fa,0x1125f80cdf2fc0153,0xeb8224bf5c00224ff9,0x2fc225b17e00225b1f,0x1258ffd41125f844c0,0x449d611258bf001,0x7e801972fc005d97e1,0xfec82fd7482f570090,0x20ffd520bf903625f8,0x8c97e12720bf09301,0x1f720b17e024163fe4,0x81c7d840120eb08024,4]
set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 338 2492 [0x8517997b0475f01f02,0x8e2f291828f42b4519,0x4a238a47352940db87,0xc71794a65d2948c7a9,0x5abe39dcb294906dc3,0x652a9aedadb394a542,0xa5735b83e295866ec,0x5b8a5a2ecbca590a58,0xbf364ca590a5802c13,0x52e1af974394b62d72,0x5d97ea52f852f052e8,0x8bba5300e3bb5594ae,0x81385d872345308f55,0x5d874794c46b28a047,0x16ab04705b6bb38138,0x74a5811e4f00a68a63,0x6fe5321addf6fe09e1,0x94b214ca3d65df278c,0xac5a3ca663587d6776,0x51adab170e97299c7a,0xb14a5c27f16428d46d,0xe8ac9ed2e94d214d00,0x9a8f145271ac055052,0x2c14d829a29ac27c02,0x52d02f8a5e0be8f582,0x7145403ca5f26e52d8,0xc3777f9794c814c42b,0x94da65cda94c06b3a2,0x710a702529bc29b8e8,0x9842830fa76c5b53ca,0x720eceeb96b0a705d2,0xa8cbb0bd4a740a730a,0xa77159dbb2653b053,0x4a53690ea28a790a78,0x3e04f694f614f4012c,0xeccdab4f453f053e85,0x5400ac5d59c9ca7f2d,0xaca8233ecb315024fe,0x18773ff7529b8cf8ff,0xe4015c15081da7ea54,0x9d6558a85391fd4514,0xd6dfba950e150c6b2f,0xf1e97ca880337aeed3,0xf64a8935cb185390a6,0x3294e04dca7c158ff6,0x7fcbdbd9f95b0a743,0x95146c4a7d0a770a73,0x42a181fca811593f90,0x8b601f02a302a2c2a2,0xb72a614ec29c4bb1fd,0xa8732253c053a1]) (by decide+kernel)
def stopd8_63:=stops 40 [0x3fc048787fba0120ff,0xee7f801012fd700101,0x2003ed700807eae005,0xae0038fb5c1001d6b8,0x8feb8404bf097005f,0x32fc25c7f5c5ee5f88,0x80d8fd15b005f800d,0x5f801fd6c7fc06c5e8,0xd8bf00362d8ff1fd6c,0xfd4d8bf01a9b1fe362,0x9fe126d8bf09300d8f,0x363fdb08c97e01b08c,0xb0801b1f659b17e00b,0x63fc0361c7d8400d8e,0xd8ff00db71fee003,0xd801032fc036787fba,0x30807b8016d807]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_63:stopL8 stopd8_63:=stopg8 (stoph 399 2088 [0xfca8d0595c9b1022f2,0x43feb2a402a3c2a381,0x8fbb0e3f9364066cae,0xc347c395225dac5080,0xbbb6ec6284428383a2,0xe08f872a4c2a480224,0x95286a51688f1bba04,0x33054a804b045b90fa,0x853e0ac9b2cd75b321,0x813393702a4cbf2054,0x16050784f204f0819e,0xa482a4426531051705,0x980ad38562a500ce02,0x429dc9b9d6559a96ba,0x8cf2a5c2a582a5429f,0x4c19726467042f854a,0xa54d13701582654c85,0xa2f09e502680e932c0,0x600a781946ba58a930,0x9a4265c14056007c08,0x298c28c0284827980,0x29f829e464dae860e5,0x46d03f47ae03f42184,0x47811232b68e1c3953,0x4d613826e01385d87,0xe010c6350c07e9c1b,0xec50b8509874586ef8,0xf054e854e054d8efdc,0xfb0e550054f8040054,0x649ae6675d29942860,0x5510550877b47f9d87,0x35c3ed2a902a8cbb7a,0x2ceed2704e0ba74a76,0x53d855390e55305528,0x5dbc935fe5541775fa,0x7dfc9552139b03d466,0x11efe5581841554136,0xaad0aac3595563206,0x5beb7f9b2a6c9fcaae,0x1fe55085579b5916b9,0x53867fde556855819f,0xb11bffd31587f95441,0x686b2accbbf7cab20a,0x54e8f40ae3eb7ff795,0x5f2ad8e7dfcf956a0a,0xa5f2ae02adc2ad03a,0xdd95727d6fe2cd953c,0x3320d72317caba03ef,0x308f7b255e055d896,0x157a00ac153e4dc9ab,0x532050a8c867c1546,0x9431198f6b8dbde55f,0x7be12b00233c2afc2a,0x821576156e155e155c,0xf0f795881586158415,0xfc2a90f7fbe5500e01,0x23402a98639ae260c,0x62055605591b7df2ae,0xfde55e1acab30efbe5,0x958c7be57bb2b1408b,0x2b282b242b202b1cf7,0x87f7cd818404ecafef,0xa66359d16180b83b3f,0xead93665d24d98d6d4,0x422dc7159815964394,0xe0aa80acd0096352b3,0xac]) (by decide+kernel)
def stopd8_64:=stops 40 [0xeb080201f600354bf,0xce12fc0401c7d84010,0x7a32a00bd195005f80,0x9ba5f806bb2ec06719,0xfc00ee97e0190cbf00,0x65d80d43d67d86b802,0x80d46f80d458df003d,0xebd4589f093d44f849,0x774bfce5d45f8401a8,0xf59761ae3f8ee8ffa8,0xf019d25e80ce72ff50,0x37c004397a0021cb,0x5565f80ceb2fc24dc,0xe00b08c9be3fe00bb0,0x3fc01d1963fcb08c93,0x5a5f800bf2fc005f96,0x640058fb001]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_64:stopL8 stopd8_64:=stopg8 (stoph 354 2535 [0x40e54299c28c4286c2,0x81042b6f4a5b4a6152,0xde4fb79395a0159e1d,0x2a542b2c943330afb6,0x3cace2de4f2f370158,0x28c829b959e0a77851,0xa549b9dd29854a09ed,0x2a69b26d28fd62a942,0x961466115a013cacc1,0x9b406e6945531a530a,0x5055483653f9af6d90,0x2d7af9f20549b72e55,0xb2b445439636ca3435,0x2eaf32aa82aa402a41,0x9bcd5675f0f9abb7af,0xc80bcede55584f0c1,0xca75ee94c5341ac3f0,0xa350a1d0826f0ad216,0x6bd29854c03970a690,0xa601884fe281881500,0x55607759be56a0295,0x2b543b14ad435e656a,0x81cceab2b5814aad35,0x2b602b5ce62edf6a13,0x971d609c43b149cdee,0xdf4a6153828d822b48,0xaf0aae0a813ad15a64,0x53795aa15aa0bce6ca,0xc8237b0c0640ed5e,0x10db530188094e04e6,0x387f2dbb8c50668a2b,0x27c47a13a84f1fe2f,0x8054185411e0e6028e,0xa68ad939b0ec558855,0xb0ada052a0c2a08c15,0x9f209ee0add0adc0ad,0x8d79f83990a390a370,0x4f9813b80dc7452ac,0xee9e5421afc1cd051d,0x9b41dbf8e509e0e6f6,0xad60adf052b78e6559,0x40eeaaf99d95bc23d4,0x9bcad80ae005e62cab,0xc13c85711cce95c21d,0x1bca3e09f6eb1439b3,0xb752b90140aa0e95c6,0xe1ce0f4502a82b9486,0x7082a7851f8510074d,0xe37f0c18a573857305,0x420f4e8aa01442143,0x58520051104fb85740,0x156a692c2a881ce853,0xba82ba403e0d629572,0x738148213f015d6732,0xd21a7f8]) (by decide+kernel)
def stopd8_65:=stops 40 [0x17a58ef0cb0058ef,0x8db0800b1d6002f4af,0xb6e37dc002c6f802c3,0x802cf0df7400b1be00,0xf8fe17e58bf3a32c5f,0xcb15f90b17615a3f85,0x4fb82c4f85e962bc32,0x5d96784fba2c4f96dc,0xf4eb3a50800eb0027a,0x1ea75d20800eb08004,0x400718878400758400,0x1d67184001d6758b48,0x6bd2edc0400758400,0x97e4da00bf002765f8,0x33a5f8b1802fc0070,0x2fc035f97e0030cbf0,0x385005f8d180]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_65:stopL8 stopd8_65:=stopg8 (stoph 357 2795 [0x863c9b9901a00bd927,0x4a0aa4073c7fa2a58c,0x82164c559d8216138d,0xf85531e6dcedf37114,0xb263c98f9609ec061c,0xacb5a2950e80db2a58,0xb1788d9e73a1d99d37,0x7c0d50a9e6abb2466e,0x530aa62cd8f363e982,0x4e2b3569ae2586a605,0x99e3512e646aa88669,0x68c7a31f6c13e89156,0x39ad5435382aa055b1,0x85189da3b1759ff44b,0xe7fb6a47cc9ca51dd4,0xb2d418742156c7a35b,0x1364df32149f5f323,0x2a79f83a20ad67a7b3,0xb83140aa0b1eae0420,0x5d6fe191d04fc466fa,0x278d0801f009500108,0x178114639c56811473,0x8d0a02160952730340,0x7fade616b944bf56ab,0x2f71d5cde42d5d69be,0x4d82ca13f831e674a,0x6813635c8537d5c8de,0xde5377f44e586af335,0x2db96ad6f0d049bb8a,0x4018342028126e44d9,0xd0d520aac068224b66,0xba66e9d956f2e712b6,0x21a189e76f4cde366c,0xc28226fad0d540aae3,0x1925fb180c84b214c4,0x9bcea0908c3559b731,0x4c283152b7f3db976a,0x79f442b3b6e613218c,0xac08d23e69bedf9aa5,0xc08d09bb6f52b4ea26,0x37c79982c85b05086d,0xe5469bcca56119b442,0xdfad906e3b35051bfc,0x3ad019015dcf3bbf7e,0xb7bebf050c0377be29,0xb2cc19bceefdfa7ed1,0xb99275e5f6865d0ded,0x2be3db543a30c36435,0xe797]) (by decide+kernel)
def stopd8_66:=stops 40 [0xb2fc004a97601924bf,0xd00c8bf0064e5f8025,0x54017e00694bd00c8b,0x98fe0094cbf1551fc5,0xf1ff3b47f107005f92,0x3cc7fcf11fd9047fce,0x7b8fe34788bfcf51ff,0x5c45eb2c45eb2c45fe,0x4c4bf47b1fdb047f1a,0xcbfa4d865f8988ff48,0xfa4d8a5f8bf8ff485f,0xe10dc4af6c71fd09c7,0x857846c12bf3e4215,0x41313bc3ac4f4af47b,0x41312be90]
set_option maxHeartbeats 0 in
theorem stopl8_66:stopL8 stopd8_66:=stopg8 (stoph 187 2803 [0x5408c39915f5b78bd5,0x6d66adb2898ec60a1c,0x34afc3595c93c6a199,0x1b0e5af32cc2892183,0x150b1435ed7b42b2ca,0xc1cdee314b170b160b,0xf13cc51306da1d6c58,0xb1b0b1a0b19050e90,0x87f7354b1e0b1d0b1c,0xc2874a142c75373155,0x3026c55eddabadb92b,0x4278b200b1f028a1ef,0xab5026ce7423164416,0x57d8f50a2ce642aaa,0xc222aa5919b7eeb03d,0x543977a57e82abcebc,0x64150e7e9eb23e73f,0xaaa59305928154b240,0x3f70c0b83ed9fb67b6,0xa38e5ed9661468cc,0x688f60578f78e50d1,0x76c2e2bf8a0d8b271c,0x9547d960213716000,0x5216040c380ada1650,0x2a2189566381707d96,0x2e06461d056e06fecb,0x2c0c0]) (by decide+kernel)
def stopd8_67:=stops 40 [0xa42fe10efa411b0cef,0x5f4823629de2fe10af,0x50847b26842bc219a9,0xbc22c095e10f0caf17,0x384af08d8e57844272,0x78419f2bc58c215e10,0xc2642ad60c6f084025,0xdc070a23bc8d5c223b,0x88af1634457870a22b,0x876a22bceb5115a942,0x115e33a88af0ed4456,0x5e33e88afcfb1bc30d,0xfcfd1ff2222ac80511,0x9a065e9cd012f73fc7,0x523fe838fe73414bf3,0x1c1932fce10497e8]
set_option maxHeartbeats 0 in
theorem stopl8_67:stopL8 stopd8_67:=stopg8 (stoph 150 2859 [0x4b471212a80a402fb,0xc84ab250d180a44048,0x510ddec92d015e65de,0xef29868e0dd2d10dd3,0x5c0c3c0ae209580bc0,0x8117a4a03bca611b8d,0xd1021499b72c72604a,0x403201704294009a00,0xdb9052e052c010805c,0x1c0340db9303400a60,0x30228dbcd905325305,0x190678e2fa6e191df,0xc22d82ce640640ec3,0x9836453bb30c50c366,0x655a7d80ccfb1c29c1,0x432761810833c7d783,0x43070c5d791d679811,0x83f6394348029d27ff,0x4af084ae19f68b3f8d,0x425700c]) (by decide+kernel)
def stopd8_68:=stops 40 [0x92fce0f597670774bf,0x8ffa163f9cc85d9cd0,0xe7067cbf381c25fa22,0x5197897fa1e3fe868f,0x25f851e8897e5e23f8,0x47a265f9248fe14649,0xe8c8ffa2e3fe8a8fe1,0xffa3a3fe8d8fe98e3f,0xa3fe918ffa423fe8f8,0x6a9565f91a8b297da4,0xd708fa5e91a84197e4,0x292fc8d7517ee349cb,0xb24384be7095a5fb8d,0xffa8384bf0830e12fd,0x2568fe95a1c25fe958]
set_option maxHeartbeats 0 in
theorem stopl8_68:stopL8 stopd8_68:=stopg8 (stoph 80 1197 [0x89607a18a03086f903,0x9627d83a790ec038f,0xfb869f967410ee1672,0xcb3a20d62cec12c4fb,0x2325e0c6ffdb5c7ade,0xc83dd3debdeda7cab,0xf6fee1967a03096780,0x2cfcfbe4b3e15b7ab0,0x7dfef7407f36f62d00,0xf01902d042cd471682,0x38317597c5a0059f86,0x1e80c81de]) (by decide+kernel)
def stopd8_69:=stops 40 [0x3f8b1a5597ae34b4bf,0xe106d965eb2a8ffa5e,0x623fb81dd2fdc15897,0xe9a8ffa663fac38ffa,0xdacd25e9b78fe60a3f,0x1dba725ee9b87697a1,0xa1dad465e98287697a,0x9e8ffa763f9b787697,0xe5fb668fe186d9a5fe,0xffa823fadd8fe187a7,0x25fea28fe8e63fea18,0xfe431d2fdb3c7fc84b,0x43072bf215695e6fe3,0x977a8f90bbc84b25de,0x9a925de431d2ef2367,12]
set_option maxHeartbeats 0 in
theorem stopl8_69:stopL8 stopd8_69:=stopg8 (stoph 91 2882 [0x93d854838224285c72,0xefde179f07d217d830,0xb865f60c5e7e43eb0b,0x210369e0fbf12c8fbf,0x88e8b0ca53dcc8f920,0x4294964eaa1c771a52,0x9b0e982885501e80aa,0x8471e6f6ea9dedf5e1,0x991d247ce1ebc3ed21,0x7981144301843408a3,0x927]) (by decide+kernel)
def stopd8_70:=stops 40 [0x52ef26a59766ff90bb,0x90c1cabc855a55e46a,0xfa9e3fea68df935177,0x3feaa8ffaa63fea88f,0xd8ffab23feab8fe88e,0xac23feaf8ffaba3fea,0x7e47f643f25feb18ff,0x9197e3323fb26d12fc,0x97ac9b4cbf1231fd90,0x49025eeb2b22f590fc,0x2f590cc97ac9b44bd6,0xcec8bd642465eb22b5,0x3fb23012f5936997ba,0xfada3f883eb597fad2,0x8398097]
set_option maxHeartbeats 0 in
theorem stopl8_70:stopL8 stopd8_70:=stopg8 (stoph 156 683 [0x10b7310b733b8c5992,0x9969814df396a01de7,0xcb4f0eb3ce226d7edf,0x5a89b677a6caa762eb,0x2c441890db12ccfb86,0xef65a902cb11359dd9,0x284b54052b9dcb530e,0x8fe2d54fb67ed983ba,0x2c50146273c25a8cc3,0x56832f6c8566332c5c,0xb02c6cb1435bd86940,0xe074e337b0c3acf65a,0xf65ac8c896c16b016a,0x96b816b616b4786d2f,0xd74fb3baad8b16307d,0x3c25b81d39efb2d782,0x600b5f0b1d0b1a0629,0x96c16c20c54784b80b,0xc16b616b416c616c40,0x6ca163416c8075016b,0x5b390eb163c3d96cc1,0xda466d8b681eceea8a,0x8b671c52da82d707b2,0x3d90702d3b]) (by decide+kernel)
def stopd8_71:=stops 2 [0xd6f1fc41c94cbf]
set_option maxHeartbeats 0 in
theorem stopl8_71:stopL8 stopd8_71:=stopg8 (stoph 5 2813 [0x5452e75]) (by decide+kernel)
def stop_d_8:=((((((stopd8_0 ++ stopd8_1) ++ (stopd8_2 ++ stopd8_3)) ++ ((stopd8_4 ++ stopd8_5) ++ (stopd8_6 ++ (stopd8_7 ++ stopd8_8)))) ++ (((stopd8_9 ++ stopd8_10) ++ (stopd8_11 ++ stopd8_12)) ++ ((stopd8_13 ++ stopd8_14) ++ (stopd8_15 ++ (stopd8_16 ++ stopd8_17))))) ++ ((((stopd8_18 ++ stopd8_19) ++ (stopd8_20 ++ stopd8_21)) ++ ((stopd8_22 ++ stopd8_23) ++ (stopd8_24 ++ (stopd8_25 ++ stopd8_26)))) ++ (((stopd8_27 ++ stopd8_28) ++ (stopd8_29 ++ stopd8_30)) ++ ((stopd8_31 ++ stopd8_32) ++ (stopd8_33 ++ (stopd8_34 ++ stopd8_35)))))) ++ (((((stopd8_36 ++ stopd8_37) ++ (stopd8_38 ++ stopd8_39)) ++ ((stopd8_40 ++ stopd8_41) ++ (stopd8_42 ++ (stopd8_43 ++ stopd8_44)))) ++ (((stopd8_45 ++ stopd8_46) ++ (stopd8_47 ++ stopd8_48)) ++ ((stopd8_49 ++ stopd8_50) ++ (stopd8_51 ++ (stopd8_52 ++ stopd8_53))))) ++ ((((stopd8_54 ++ stopd8_55) ++ (stopd8_56 ++ stopd8_57)) ++ ((stopd8_58 ++ stopd8_59) ++ (stopd8_60 ++ (stopd8_61 ++ stopd8_62)))) ++ (((stopd8_63 ++ stopd8_64) ++ (stopd8_65 ++ stopd8_66)) ++ ((stopd8_67 ++ stopd8_68) ++ (stopd8_69 ++ (stopd8_70 ++ stopd8_71)))))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_0 stopl8_1) (LevelN_append stopl8_2 stopl8_3)) (LevelN_append (LevelN_append stopl8_4 stopl8_5) (LevelN_append stopl8_6 (LevelN_append stopl8_7 stopl8_8)))) (LevelN_append (LevelN_append (LevelN_append stopl8_9 stopl8_10) (LevelN_append stopl8_11 stopl8_12)) (LevelN_append (LevelN_append stopl8_13 stopl8_14) (LevelN_append stopl8_15 (LevelN_append stopl8_16 stopl8_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_18 stopl8_19) (LevelN_append stopl8_20 stopl8_21)) (LevelN_append (LevelN_append stopl8_22 stopl8_23) (LevelN_append stopl8_24 (LevelN_append stopl8_25 stopl8_26)))) (LevelN_append (LevelN_append (LevelN_append stopl8_27 stopl8_28) (LevelN_append stopl8_29 stopl8_30)) (LevelN_append (LevelN_append stopl8_31 stopl8_32) (LevelN_append stopl8_33 (LevelN_append stopl8_34 stopl8_35)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_36 stopl8_37) (LevelN_append stopl8_38 stopl8_39)) (LevelN_append (LevelN_append stopl8_40 stopl8_41) (LevelN_append stopl8_42 (LevelN_append stopl8_43 stopl8_44)))) (LevelN_append (LevelN_append (LevelN_append stopl8_45 stopl8_46) (LevelN_append stopl8_47 stopl8_48)) (LevelN_append (LevelN_append stopl8_49 stopl8_50) (LevelN_append stopl8_51 (LevelN_append stopl8_52 stopl8_53))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_54 stopl8_55) (LevelN_append stopl8_56 stopl8_57)) (LevelN_append (LevelN_append stopl8_58 stopl8_59) (LevelN_append stopl8_60 (LevelN_append stopl8_61 stopl8_62)))) (LevelN_append (LevelN_append (LevelN_append stopl8_63 stopl8_64) (LevelN_append stopl8_65 stopl8_66)) (LevelN_append (LevelN_append stopl8_67 stopl8_68) (LevelN_append stopl8_69 (LevelN_append stopl8_70 stopl8_71)))))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:2842=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 329 329 2842 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=2842) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0x1663fbe1fe60fe407f,0x21217e18417e68417e,0x9f2ff0082fc274417e,0x5f88045e88405e880,0x5784105f88c45f801,0xc5f9c105f884457841,0x5f88f05ffc105f881,0xbf11b8bf14b105fb81,0xe21e17ee8417e202dc,0xbf0850a12fc284617,0x1425f85084d97e1428,0x7f4871fc284117e102,0x7e00284bf2311fc844,0x14257840a12fc28711,8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 646 329 [0xc854646c311a5cf74b,0x11b9e4b68e1a79e0f2,0x915290aa949a4996e4,0x9294a5294a26c4e964,0x5e491263b452c96e8e,0x532d2b745daea45485,0x52d28ede929e49214a,0x94720fda4d22944e57,0x535929fb4a4ec932d2,0xa146849df1f43755cf,0x64e097c5ee3a5a754e,0x4e2359505e925c0e5f,0xcbd3d5b46c2a717df2,0x4bee252a9f0bd24b81,0x123750e2d5caa61270,0x5138829ebec1a7ec9c,0xa0ec4b79658e0e82a5,0x256e85b25a3735253c,0x90fd28e99694f24909,0x1ac75e6a587ed29254,0xfda4a5548e1faea3bd,0x893cf8724a52949da0,0xaadbeed5ea358a6211,0x3cfd97c51d271ba350,0x623482494a594624a5,0x69ef0a359e62fbe59d,0x299f65489850533cd6,0x2c5cb6a20e3bbed3fc,0x56dda2654b9e37c8b4,0x143a9554289d72bef9,0xdc29214d33242969cd,0x3761a17bd6bda86e78,0x8c8c5174b50ca29e54,0xa856b95fc55bed5313,0xf510b83a155abd8dd8,0x65bd8b19bafb534aa9,0x63a42e4e2c7fdb5dac,0x4b2a0d66afbf94f5af,0x97dedfdaa412559931,0x5dbee14f930db64e20,0xa96cec67720188e622,0x9ea24b4c6a354fa2fb,0x95f7c932dcfdec79f8,0xc9eff6e2e483eba41d,0x433d27dbcb7f727241,0x3495369efedb0fdf64,0x9729701920e69049d6,0x7d4a4b78aa65231dfb,0x5f6772358a360fd9ba,0x3daa541db3b8eedbef,0x24b883f658c24ee54d,0x95f6772499e950de5b,0xe49e79397542aaf5ef,0xb3269a6c4b72349c5c,0x6b312390a4e2542467,0x3c2ea654e52cd462a6,0x75921482a9a4759d8f,0xa3b1f8b8de6c8841fc,0x22abe41548a2917ace,0x74e36e8841d2cc96b9,0x2f55235a24e88d47e2,0x4437cf877256a76938,0xe2bc6dea9bb1234923,0x5271a4b5cf66c9edab,0x144a93e78ddce1b139,0xe2b5c4616a3b72]) (by decide+kernel)
def stopd9_1:=stops 40 [0xe2fce05097e14288af,0x143e0bff81425f8508,0xbf14b0a12fdc05097e,0x425f85085b97e143b8,0xc80a897e142f0bf741,0x8648fe19240bf1511f,0x3902fc3bc7f201de5f,0x87f8c40bf20cc65f86,0x5f909902fc86b897f1,0x990902fc3ec7f201f6,0x48fe15240bf20cce5f,0x485f86205f9a205f85,0xcbfc040bf09d205f90,0x7e50817a30817e4027,0x10102f50102fc21481]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 502 557 [0x4666bc8eb3cf0b9b46,0xa3859bb7c8578bbc28,0x7e3956d9823e1ca847,0x24ba611a01200e5884,0xa81218e14570484048,0x61b660914091071a11,0x385961239b4eee5424,0xc24931b9b665568490,0xa06dcf1b0496049473,0xb3aa12686849873c24,0x280efa12782a309380,0x4943a1eb70f9e12881,0x950e7e3094c0948e78,0x8257025639f0f09540,0x88784b273e6c984b03,0x97409700928096c096,0xa130015425f025e0d0,0x988c66cd93e784c20,0x16099809940990098c,0x2681c12604e82670c,0x350284d20553918265,0x6136813601358b7fa1,0x486f991c309bc09b8c,0x2701ec33918d099009,0xe604e403cb09c46f98,0xb23db0c2750984e804,0xe684f01a13b813b072,0x3c90c2780265025325,0x27c027b25ee9613d01,0x9f809f45b470c2550,0x25e0e140013f92fae1,0x40a106428302820281,0x9740a200a1c0a180a1,0x124654e5609940a240,0x80a340a301428b028a,0x14892f0a400a3c0a3,0x48c14a814a01498149,0x405320530052e052c2,0x53a630a7008536053,0xbc6561859aade3053c,0x4405420540053e6315,0x4e3a21520553054605,0xaa1530684d2054a382,0x2a802a711ce260a880,0xf6470c2ab02aa02a90,0x3b0ce26142a102791c,0x57071b03cb0ab40ab0,0x5640a1588158015781,0x4054404f404e00b1f8,0x856805664b86f8b056,0xc4b7c5a3f0ad46f18e,0xae4abad8570056e056,0xc02bb23f3a0e10ae80,0x7e3826002be02bd02b,0x5822a16006ad851605,0x1871b0544530b084f8,0x858c058a6d0b103a16,0xc71c15b1e8612b01e7,0xc27f02571c6cb39582,0x1640e96131815b8f71,0x65816501648e0746b6,0xcc02770e56978cd7a1,0x42800d096077d470c2,0xf02ce02cd1c0e15c0f,0x382ade3430b78cf42c,0x5c94e1fd0d338da585,0xaf3e9c6d2c59615001,0x96496ee785740b0c2,0x40e7849263070a04e7,0x2541ad60b4496ccb0b,0x7605660558054e4334,0xb48385a5f5dad6705,0x816b010b540b500b4c,0xc0b680b648616c016b,0x739582820d0b700b6,0x1974d073958e1609d8,0x9c4c72cd0796131014,0xe9742bc02a8027b0d0,0xe002df25b82de16e16,0xe185c605c405c22dc2,8]) (by decide+kernel)
def stopd9_2:=stops 40 [0x4817f08817a13640bf,0x2fc1102f41102fc20,0x2bc2102fc8622fc01,0xe2fce102fc8222bc21,0x2fc8782ffe102fc80,0x5f90dc5f8a5902fdc1,0xf20f0bf7440bf2016e,0x2fc7b47f2bf1fc80c7,0x314bf0c5c45f800c5,0x5f862a22bc206295e1,0x6297e18a38bf3818a,0xbf7018a5f862f82ffe,0x6e5f862ee2fc52c314,0x62bc2fdd06297e18a1,0x13dc7f3459e5f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 505 740 [0x62518a5aa1659ba716,0x6efb53b0a1c15e688a,0xb8ea5a365374997629,0x34d2dd5630767595d0,0x54f1d53cb47a6cf313,0x2e983b32ca55630757,0x8eb7578afd447b132d,0x24f45c49476d4f68ef,0x4a52d7674749e94d4b,0x455b125292b589d0e9,0x2118d2398946e7948c,0xa14ed8ab793579573a,0xd48e98d4b24e3743be,0xd3b0c93cf27b7193a3,0xf3ceed87cf9774938c,0x92a84c573e353df546,0x36d117352c89d34dee,0x6e4d3142dcf4aae1bd,0x6e1bcaa172d7da245b,0x4be9e50dd2760d45a2,0xec76e3cf274fb1ea55,0xd5af8651373dc1e7d3,0x9a5d4ee9c19742e6af,0x2c58530d85cef3ced2,0xea5942a8d48ddf6adf,0xd100cf7ee592453b4e,0x965752aa5567a27e9e,0x158866349164962df7,0x2c7b61d3da978dcd72,0xfb6bcb2bae48a52c85,0xf9657526c8a864533d,0x46b048e634ab46865c,0x4cdc915854ca5b3baa,0xf55cb2a4833d094396,0x532c520aa694b733a9,0xaa4e8894b072f16da,0x27746583925c52c852,0xc94a527641548d7ad1,0x791a34dd2bced1261d,0xe96bcedabf0f71155b,0x29ca906ecd2712d725,0xd052bd521bb83b53e8,0xbdc138ad091a14bd6d,0x4628bbb9f110a14b56,0x7464285065aadf724a,0x648521ac78a4e7af11,0x7df6d520ad4faa41db,0x7922eb892aa67e8915,0x42f89c293dc1904857,0xcaba3a414dd91a4e2b,0xf10a41db334a9df6c3,0xfa1c04cee784d52a77,0x364520aa691d679ee4,0xf2]) (by decide+kernel)
def stopd9_3:=stops 40 [0xcc0fe68c17e68544bf,0x27297e9123f9a4e32f,0x997e6463f9a3232fcd,0x8be0c68bf3251fcd6b,0x8bf3490be3490bf246,0xcd04f97f80d17e13a6,0xad05f8429a2fca1a2f,0x1365faa345f9a405f9,0x97e10268bf8468bf34,0xfc01a2ecd022fcd0a6,0xfdc1a2fcd782ffe1a2,0x416e5f9adc5f8a59a2,0x22c7f34f0bf7468bf3,0x1771fc4dc7d08b1f4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 507 598 [0xd980d94f4327414c1,0x36805861b38ed7df46,0x601d7c36b036a03690,0xc071d5706da03ea21b,0x203712986e006de06d,0xa3381ff43740373037,0x6f006ee06ec06ea32f,0x861bd8e0786f406f20,0xaa0f086fa2bdc1be1e,0x80037f3ccbe8c1bf02,0xa0c3811cdc3382c0c3,0xec44383022c30e0870,0x543850d0db8afc3840,0xc3abf161d7e77eb83e,0x7c3880d0870e3a1870,0x66b8714230e24afe9a,0x3e8c0f0e300e2c151c,0xcbe8ce0e34f430d9c7,0xfaf8357871e3838e3c,0xee7d183903d0c37b01,0x88cebee077d1b5f5a0,0x72807263e8c1c901c,0xe862d7e0c3811ce0b,0xa3830c3862bf70a1c1,0x872c383891ed9eb872,0xd18399039803970527,0xe6c0e688018ebd86e7,0x873a7be1ce0e7d1850,0xf8ea887143d0e78161,0xbb450e84659e1d001c,0xc2e54187463950e883,0x5661ed10e907041b2c,0xe1d30e0b074a40ac74,0x23850e9c061ba8116e,0x543850ea40ea0bb872,0xb40eb0707567a22c87,0x9770ec00ebc0eb80e,0x86c433061d901d881d,0xfe5386ec23ac436625,0x1c2c70bd6fa764f686,0x22e87305dc392038e1,0xd643b32ee2a70c4c3a,0xb6399ae57876a07681,0x40ee00e3c7d183b703,0xb03ba03b303a8190ee,0x3bf03be03bd03bc03b,0x643c303c203c103c00,0xa1e28e06e0b0788395,0xdb8fb830f1c0f1872,0xd0ddcc6e461e418dde,0x7925d3b3bf9687003,0x1e6075f460f2c0f287,0x5870c187801be1d08,0x3cf03ce2eb83cd038b,0xe981e901e88e143d00,0xe8cf437836bdc19be1,0xf560f5073e8c1e08cb,0xbe6f87ac382d0c3d51,0x1db06cbeac1c608e9a,0x7190e4c067772a1bc8,0x8e143d803c203b403d,0xee81ee01ed81ed01ec,0x8382cabd0de8da1061,0x3f9e0e1e181da8c872,0x407c207c007be07bc4,0x1f281f201f18c8307c,0x1a1f481f401f381f30,0x287d8320ca87d607d4,0xfb8e783b5d9f9e1f68,0x60fc80fc40fc00fbc0,0x3f603f503f403f3190,0xb03fa03f903f803f70,0x3ff03fe03fd03fc03f,0x8100408800416c0f2c,0x1810141010100c100,0x12044081e2607101c1,0xc559950787d6081408,0x81c081a03c40c05102,0x20802078ab30]) (by decide+kernel)
def stopd9_4:=stops 40 [0xca5e2fef242f8b047f,0xe405fded05f842de2f,0x78bfbc1365faabc5fd,0xfef0a697e10378bf85,0xfef782ffe5e2fef022,0xdedc5f8a5de2fdc5e2,0xcf0bf7578bfbc16e5f,0x1fc6a4317e1839cbfb,0xc316997e183bcbf1a9,0x16a3f860b52fc3182f,0xa5f863bf2fc36ba97e,0xf8ac862fc5947f0c2c,0x528fe18294bf0cce25,0x7cbfc018bf09d0c5f8,0x158317e182]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 491 1041 [0x55235eb46bf4944107,0xfd1b252b6bf6b91d70,0xebca287f5d38eb6be0,0x7627943de2f6cf6377,0xf52d27a5eabc0b33fa,0xf2199f0f1b2ea59d2d,0xb5a2bb5bbfaf7dc50f,0xd970e96e9e21a1ecf4,0xcf4c3fb06db364cb55,0x7e5d82ac3e2d38955a,0x12a1e5f5371ac18949,0xf5d8850a76cccd5dfb,0xc7d96472578f627b0f,0xf215de9716968b7d32,0x8349478d50f710a8f0,0xe5d23c3f3664ec6ee9,0xee66853b268aa9eef2,0x4adbb8b9b3644ad43e,0x2ee6d9c4aedb4a0bca,0x157702b6c3c9c4ac3d,0xa6be89c6fb7afbbfa7,0x215ce2a0518a87926a,0xde352dc3d2e214930f,0xc6d0f27179ccb69f53,0xb8e0d5dc9a465d5b17,0xeeaedc0a0c8af958e8,0xca1e9710a52a1e4c28,0x7a694af62d12833296,0x4be46c7b6589c58131,0x688b7a94a7df60a52f,0xece35f56af99985f16,0x29756583a5236f8b61,0xc8c4e20adda9269148,0x4a35b21b27f589ee3b,0x335884bd6693985bd2,0x2e40581e031049c727,0x8c0fb89eaff5be939,0x907622f49083ffd672,0x9cd735b6c429722cab,0x4849e559203a00f43d,0xaab301a4552efa403,0xc8bb438c414e3927e9,0x28b1d277e93442a925,0xb2529f7d388b713b4e,0xdffd2171c854b893f5,0xe26695d238d4403484,0xfaaa83448c2e3493f4,0x4f92d07a62abee23ad,0x24ea2ac8f066e8a0a2,0xaa034896fc8ed296b9,0xfd36999ac75f4693be,0x9df4cd1a2e383adaa8,0x83ce83d21c7a88a5e8,0x97ac]) (by decide+kernel)
def stopd9_5:=stops 40 [0xc80bf2818bf0c30bf,0x8317e1826cbf5418bf,0x5f8614d2fc204317f0,0x57840c5f800c5f8604,0x5f9c0c5f864457840c,0x5fb80c5ffc0c5f861c,0x5f86785fba0c5f86dc,0x8fe46e3e92185f92ac,0xd97e49517e1563e855,0xf840922fc9422fc904,0x2400b72408bf2429a5,0x42bc9042fe70f7387f,0xe2fc91c2fc9222bc90,0x4911bc90]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 799 588 [0x12d812d412d012cc2,0xd025c8e12e012dc117,0xf86625e825e025d825,0x13081304130012fc12,0x5703d2e1e71310130c,0x9e7709380a24688d9d,0x3c4c804c704c604c51,0x89980996099409920,0x6c88ee13c459103607,0xf44cd1c22600e2528f,0x162688268026782670,0x84ba046201d6f2d036,0xf00dcb11687a2690cb,0x3541350134c351ad88,0x3be89ae09ac045bd1,0x26d026c8166155989b,0x44db1c564623c81358,0xf44c504dd04dc1e366,0x50dd40b8ac26f826f0,0xc63df44e104e004a60,0x84e404e304e204dd04,0x62738efa273027282b,0x8117813a413a009a46,0x813b40713b013ac13a,0x82780ef130013bc13b,0x7a0279826902790278,0x119c4bcb1158a7662,0x34711e87aef0dd809b,0x4e093a091c3d46b735,0xe25914e8e164857b09,0x699744cf04c804c71d,0x4f616bbc4f51eadcc2,0xb04fa04f904f804f70,0xda08be43e3344fc04f,0x51228b7aa23d8e0784,0x5827f00e27e9744a80,0x9746b140013fc71a23,0xa026b5a27a8f59078,0x5051508a080a060a04,0xf662838f1b03c5060,0x40230037115cdbbc6c,0x78a120a102a137023,0x165057309520a2458e,0x809a003c50b050a36e,0x2820f1b09ec09bc09a,0x82308cc38faf07bc6c,0xf0289240918381e137,0xb82710c83f5e255024,0xb88b05be2868286027,0xa1b708f18a1c08d20,0x235f98183c47511e3f,0x1f450f2dfc6165856b,0x4d101e26002888288,0x3e0138c137c5f984d5,0xa260a020a243d13e41,0x28b028a828a0283d68,0xcf1b3227d0771e0ffa,0xff86ee7dd911f00755,0x5dd3447f01c4ab1d4c,0x8a183850104d204c90,0x77d145c12543fe0e2,0x12b017c1bc0b6f7146,0xdd50de408a1a09945d,0x384fb051904cb36d99,0xa0a380a360af1b0a34,0x8a403851f3e8a3c0a3,0x61e66f1b2be0de85b0,0x223dc8a4205c27e026,0xaf149470a480a46045,0x3b852805149c3a2930,0x9db14ac14a814a44bf,0xa5e0a5c7852d052c3,0xa6272298097961e77,0xbceaf14d014cc14c8f,0x370514d846e0b0a6a2,0x453905380d960e0c5,0x814f414f014ec70a74,0xca9a29f8e14a40714f,0x29180e2a0828a80370,0x5431b861508345301c,0x805470546054505440,0x8a963854a01c549054,0xe0a9c0a9a370c2a606,0xaa60aa40aa20aa00a9,0xaae0aac0aaa0aa80,0x2a101062ac8e0ed8ab,0x55c0d6698ab62a2ad0,0x55e151574150c06154,0x722b001157cf41ed4c,0x5440229888e2b08eab,0xdb0a2b202b182b10f4,0x73c2b308c34fc2b28f,0x791f915144bcb0b856,0xad41de99a2b4828ad0,0x8c0418ad8385f0ad60,0x2b782b701a628ada0a,0x25e9c57105703c2968,0xc708fc8ae60ae40a80,0xe58453305323c29201,0x505741eb16dc8a8e25,0xe457716ddc6c576057,0x6a74e2bd02bc9e15e0,0x15f415f05a2bd88dd1,0x82c002bf81c782bf0e,0xf0ac42fadb62c102c0,0x858317d6dbd7cd15d0,0x382c302c28af70b087,0x5340525052902e062c,0x70aea785631cf6db34,0x858a05890d16204fd3,0x38316341630162c73d,0x3d855a0d163c70b1c0,0x815b415a0159015747,0x64c16481644164015d,0x2cb8e1658165416501,0xd56cb8aa41314e00f2,0x616241614166072a0d,0x360b346ddd4c5991d5,0x94154c152014e41b8b,0xa0b385355d5615dc15,0xcf0af16281618db8b3,0xd78b4039d56a62cf82,0xe0f722aa02a4829d01,0x45a205a115e2c58e15,0x1714b4bbf5bee168c1,0x880579018aaa2314ec,0x282d20c8b531630145,0x7453c31e2d30e17c2d,0x8a2c682c382bd02ab0,0x4d470a4c038b4e1de9,0x2d414cd1]) (by decide+kernel)
def stopd9_6:=stops 40 [0xfcebc5f0a717c29c7f,0x23f861fc93c2fdd122,0x3a90bf2611fd40fe45,0x42fd204f97f81217e1,0x42fd5242fc6242feb2,0xf081485fc2485f84da,0x11217e09217e90534b,0x71217e91115e11215e,0x91e17ee9217e90717e,0xf9618fe6123f8c28fe,0xf94145f8a185fd6145,0x141365faa145f8a405,0xa697e10228bf8428bf,0x5022fc50]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 644 1449 [0x74fea1d35f4d104d07,0x5a3313bc89390d2ea7,0x538856074811c2a69c,0x349a5404715692937b,0xb4e23181e9a48513a3,0x6b92bb5de83b6468df,0xd925d513bb95415b6e,0xe63a5bfb412148df15,0xc407715152d79f500e,0x381e0a49d030719a2f,0x683a64c2abe93b00d2,0x44606805a6f33d641e,0x389236682922dc16d3,0xc0d09b524cd21482a9,0x2e11b24b6be0f2bdd9,0x25c2375fd8a5212481,0x129d7c922a52aa5290,0xb394b693d81a208097,0x2ec89ad743441352ad,0x7d54075011715348ed,0xa66e391a4e54075105,0x85c7235e2869df5536,0x38f31151d25df4d591,0xf3a5eebe745e75f348,0xe5c9df51ebe107b0a4,0x4f2ee7d7fe925ea53c,0x5e49df58d1a414ebe9,0xadff128d20b3e58d05,0xea16ff7a1918bcb1,0xa6b4a0eff4bda8d39,0x71269f63efa0e53a31,0x5269f9755e277d3485,0x460810eea5d0a4c1a6,0x8ce56d3a43e6e89efd,0x748efbb4fcda1b7d06,0xa77a0811c95a2d41f4,0x5afaa5b70a43e494ad,0xa07edc07539201d47b,0x906d42bead7d521bd7,0x9713349d7d6e98ce06,0xd9a07ebf6e03a803a,0xf6fd44ad399b7a175f,0x830350d7e3523145c1,0x2b7f5f763d3581a511,0x97a37406a1afaca4fd,0x690baf81a82d7b71c8,0x1d072312b1e775ffa4,0xd9124b5b7cd1cc7756,0x38be9241cd21407509,0x9a559501d4955e0ad9,0x94a5c0e4a80751657b,0x8d2290550524960a50,0x88149507ac42e470d3,0x9231120838324f9901,0x705eb64d4c5c6d3313,0x7cc849c4f492764c9d,0x93e4b3b694dd2b4972,0x899bbce8c5541e14bb,0x4e24d410528eb8324f,0x4925dd5b90b24a5eb2,0x56f2d7d3d265c4e881,0x359542ebbb61270b4a,0x85192f35a09007a032,0x42bbc10697a5a91c80,0x34947f5d149c6923b2,0x4976525a893e474497,0xd304186559e50dcb8b,0x8f523a495e615769d1,0x95a948324820c325e]) (by decide+kernel)
def stopd9_7:=stops 40 [0x1588b70028b70028bf,0x1488af0828af0828bf,0xf828bf1438bf3828bf,0x7428bf15b8bf7028bf,0xf2631fce9c7f14f0bf,0x9d185fd609d2fc5847,0xf84284e97e50274bf0,0x4e97e13a80bf09dd05,0x8fe7623f84ee22fc00,0x2feb0c197e92e3fb43,0x460cbf283065f8c18c,0xf183405f8c1e82fc21,0x8b2fc60f117e0060cb,0x2fc6ac7f1abc05fe06,0xc0d1a5fe00fb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 446 1586 [0xa816e0c6e03d5f0e4e,0x8ba68cfa0cf80c760a,0x80caa0c8c6b19fc19f,0x8d006bdb19cc7ac8cb,0x1a0c5ae3468206811e,0xc0d0a2bdde1a1002dc,0xe6d8d120d100d0e0d0,0xb70d19d0f0cc8016,0x1a341a3070d167868a,0xd1e38233a8cb8d1a38,0x10a6db234800428a8,0x507aa348837270d18,0x560693069216edc63c,0x8506760665065d06,0xa0f0938085068d0683,0xd280cee799d78c7a0,0x4a2edbe0c1e48c5177,0x86800678065e065706,0xe4c79dba34b028d2a3,0x34b8e54085191a3819,0x8f8685a9b86383efb6,0x6019681940f5d1a601,0x5ace1a501a101a0019,0x5eeb7eba34d034c82b,0x4d9b6a9dddb6118fc1,0x69d051a7070cf4323,0x5b1a8037c34f97469e,0x96069819ec540853c1,0x6a129828c0d8407839,0x94c6a40d1a8c1a8854,0x510a85c04d003c0352,0xb41a72981341a35303,0x54035393e9886ad19d,0x3740851c05b804d03,0xc546a606aa06a406a9,0x35613a9b765aad31aa,0x883580357835703568,0x6b315546b202042835,0x46ac39c235a1f46a20,0x6a709ef635a81022c6,0xe1aa8d6c6d7b1ab434,0xc6b9151ae0080f20d6,0x5d0a8d5c1a3541efa7,0xa2b6f1aecba0e35203,0xc0d7c0d7a0d78438d4,0xd75d1ac01abc3798d4,0x8681805d346bf15b7e,0x298d820d8005c0e358,0xd8a1a36210c6c306c2,0xc1b0c0b807206c6298,0xe3640cd3025454d1b1,0x386c706c506c9038e0,0x53646cb1ccc1e98d94,0x873211b34700d20d98,0x71b2ce71b3c1b0c1b3,0x1b44dacc6c006d003d,0xda6046d20d732f69f,0x81b141b545bb31b507,0x21c6c61d2c6c1191b5,0x2bc6c706d906d806d7,0xda1db59e6366068d90,0x5190c6db014b19346,0xdb81d08db8031823a6,0x2c753e5581a803c8b0,0xdf06de06dd06f91605,0x8551b88346e106e006,0xd1b941b90263718283,0xc8b6f8d0c6e631856e,0x6e70211003739]) (by decide+kernel)
def stopd9_8:=stops 40 [0xf1ff011797f80c8cbf,0xfd267017f80594bf22,0x42c7fc02165fe06912,0xa602ff00c2feb602fc,0x405fe0d05f842e02fc,0xc05fe0045fc2c05fe0,0x445784c057e0c45f80,0xc04fb8c05f9cc05fe0,0x8bfc016e5fe0dc4fb8,0x6f942fc37c617e1bf5,0xfc37f417e1be10a5f8,0xe8468fe7663e86fa02,0x6fe22fc37c017e11a3,0xa71fc8b47f0df44578,0x1807f1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 475 900 [0x5f8b5f84452afdd0c5,0x46e902237003740743,0x89d76dabf70551ba83,0xe0d1bb41bb09b1bac2,0x6ef048706ef04a306e,0xe4031bc41bc0122034,0xde857e37987fe9838d,0xd346f50d1780a770b0,0x46f6018dea090e5375,0xba41b881bdcc61a6e1,0x570553fe243837c0e1,0x46f93c2f402401741c,0x81bf41bf01bec1be86,0x1011c041c001bfc1bf,0x70038209b332381838,0xbe4e715ae383038283,0x61c241c2008e0e3991,0x5075efaec8dd613cdd,0x1c1a38683860385838,0xe8e220e200698e1e0e,0x8db331c4ca6389077,0xc58ba0e38a8371038a,0x6dd2396070b26e34b1,0x1e5c72d4ee161b6c64,0x7816ae38b837318c1d,0x6535aed30df453cb1b,0xe301b6c37190e28e1,0x71c071b071a07190b5,0x2281bb0afc6e9071d0,0xd75bf98df80df61be1,0xe400e3e0e3c57f0ced,0x194ebfba3910390868,0x1b901b8b5f8dfa1a39,0x7f1b7f091657f4cda6,0xfb85870c29ad7659c3,0x940d3b858724071e2b,0xff35fe1230afcd961b,0x4c0a39295f9d159b86,0x39ff062f86ed1d5f8e,0x6683d3a63770380068,0x7271cf591bd81bc8c,0xc72507240ec71f0728,0xa6dd1ca870e52535b4,0xcd1c98a63900c8e0e0,0x5872b2bf3a37987fc1,0xc959c380868e5453b8,0x978ebb1cb81cb41cb0,0xccc1cc896398839803,0xec73436e4acf7d7e71,0x8251cdc57c73607351,0xe765d8e7413c739073,0xc64ac68e7a0e784b70,0x81d041d001cfc70e7,0xb1d101d0cebadfdf1d,0x7472583dd8e8c0e8a4,0x873001c749298e9038,0x3a6068e960e860e943,0xc3990e1cb407a63a68,0xe8a0e800e780e6e64a,0x101c750074f074e298,0xaa0ea80ea60ea43875,0x5907580757298eac0e,0xd5f1d68db92b6a2b87,0xb398eae0e9c0e8e3a1,0x75f075e075d075c075,0xac68ec42bc76107600,0x74f07482ec7630d764,0x811d041ce071dc7580,0xb5e3b203ac83a803a4,0x1d781d081ce41cc00b,0x7331c39700e3b094cd,0xe860ece0ecc047650,0x75e0768298e8c0e74,0x2c8c11476407620769,0xe989101b8cffd7f1cb,0xa639515fb2741]) (by decide+kernel)
def stopd9_9:=stops 40 [0xfc5247f1fb1fc66c7f,0x27cbf1813e5fd609f2,0xd013e5f84284f97e50,0xf2fc004f97e8027cbf,0xe027c9f4413e57e209,0x78788fe3023f8958fe,0x478c2feb04797e25e3,0xfc21423cbf2811e5f8,0x23cbf08f405f847e82,0xf8008f2fc23c117f08,0xd115e1023caf08fc45,0xf7011e5f9c08f2fc23,0xa6c7f2151fc23c2dcb,0xf958bfac08bd1391fd,0x9758bf7158bfade0bf,2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 558 428 [0x3b514f0d23a8a0abc2,0x3b703b683b603b5836,0x8a63b8868ee00ede0a,0x1c302d7fe21dcc1dc,0xe80ede0a1062f48257,0x71ffa668eec0eea0e,0x47770517a8125c121,0x6c8ef40ef20ee20ef0,0x81df41df01dd81deca,0x4781051e001dfc1df,0xed60ede0f040ac8ed4,0x3c1977eb877739e58,0x813c76c023c28f63c2,0xb31e18daf63bc868ee,0x49b6e838f100f0e1a2,0xeea7bff423c5028a3c,0xc78c051e2cda3bd068,0x6658eda0ee20f1a0ac,0x1e3c1e38871dc8afc5,0xbf03be86f31dd81e40,0xd1e481479105daeba3,0xdccafcee3c983bf974,0xa0cba1b31e00d78a11,0x15d74d1e541ca8a63c,0xc7910797191e581e10,0xe641e608fdc0e3ca14,0x81e741e701e6c1e681,0x547a107a00d1e7c1e7,0x203d183d118a85c341,0x81e740b9aece3d283d,0xea01e9cafd3f4cd1e9,0xd0f560f544d8f521d1,0x3d703d6811eb007174,0x47b01c3d303d783d08,0x21c3d880e244829ff5,0x1ed43cd87b407b307b,0xe81ee41ee01edc1ed8,0x38f7a531ef01eec1e,0x81f041f001efc70f7c,0x30e1f141f101f0c1f0,0xf7c066c7b12ec7e3e,0xb8f900f3a0f8e3a3f7,0xe244c3d91ce3d38af6,0x13c79807c923feb8f7,0xf8f803d847b32e8f50,0xe3e594dae771f283b1,0xb1f38663e6928f982b,0x31f044d187cf0d72d9,0x27be3e88e1f408fcea,0x3e98b71f481f0808f5,0x58f3235fae3ea03d08,0xad5b8f86278c3da176,0xa97479a23fc34b834d,0xe9d1f545c1a986ae3d,0x2a968f1fd33e987d61,0x3cb1e6cab8fb00fae6,0x3e608f4d326ab8f6c5,0xdb07da07d921c7a21c,0xe3db868f542bc7a607,0x81d8ff516bf1f1056d,0x31f7414ee4f36af8fb,0x3f00b55f70fbe0fbc5,0xd763d191f9d347e11c,0x88a6371e9070f8a1da,0x809b5a3e683dc1b71f,0xaf08f4a0fc638fa61f,0x1f483a3e702d7e3dc9,0xab8f745be3d595f8ae,0x87bb0ff9ae17d4cf26,0x471d1f9070e545341d,0x9f4c3f30747e50d122,0xcf97374cfb61ef0369,0x38184c2a8fce1a2581,0x59ddb0f9f2c7e8053a,0x63f50e12c03b0c7e92,0xf747ec051fac0aacf9,0x19b4ef2cf1fb496759,0xf2c7f007ef1c3f7038,0xfcc1fc8347f107eb2e,0x17b0148812c4bb8551,0x3fb03fa83fa1571904,0xe9258ff20ff00a3fb8,0x840bda0a4809645dc7,0xec2771fb4bbcb3b08c,0xa847fc15647fb07fa0,0x7fe3eecdd77dc23fe8,0x20001ffc143b47eb0]) (by decide+kernel)
def stopd9_10:=stops 40 [0xab17f582dcbfadb8bf,0xc2fc60a897f59e17ee,0xfe430bf1893e5f88e8,0x8c2fe00fe32017fc87,0x7f6030bf187325f892,0xf8c58c2fc615b97ec0,0x7e28e30bfa03f8ca05,0x5fda1fed0c2fc60d09,0x13630bf4030bf08518,0xc2fc204617f08617a,0x782ffe0c2fc10c2f41,0xc5f8a58c2fdc0c2fc6,0xbf7430bf1816e5f8cd,0x2a0ff607f18f0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 661 2049 [0x843482ccd93dc85bae,0x1234a9dcaec84b9201,0x4eec972412159b8af7,0x3ce12c80258ed893a5,0x88025831732412598d,0xb8bc407b1b6957d205,0xe7b5d9d20588d7e720,0x92cc6e257d3ce10b8e,0x258494b324dd2fa310,0x635d9f6973ddda59c0,0xe12589012c3ab6c809,0x838ea91bb5b3804b39,0xb024902153ea45247d,0xb04ee74a52965d0c04,0xf6c49e73349689e402,0x900ac125c41260f7b6,0xf8721482a93d62d167,0xa61daecefab73f02cc,0x27dc79fdf614d76767,0xd977397bf749e97397,0x5b6bb3abce90fbe756,0x9bd3aa2c6aff3a5ccf,0x97ff393d5d2ca5d4da,0x564a5204c04112344a,0xb04b73f2ac4f24b8b9,0xd6d9d2bff9c9ed767d,0x971736c4168010b0bf,0x6068da0f6e7e6d89e4,0xf63519286545988602,0x33d5d2ca24a57f9248,0xf3913c922a5204c0a9,0xe9d6d9738120138294,0xf9b6fb165408b14565,0x60cce0458aa7a0d2a9,0x4ac345ce970b3eb6df,0xa05b476ed192a699d5,0xed5dc854b8824e22a6,0xaee2e0288f10aa9349,0xd5d9e306a1db4d6ee9,0x588b1ab955767bb8b,0x75dc91d0cdeee58051,0x7ac42b4a7b7ebc5ce9,0x8b4a8142dfadd54537,0x91a3512da8b778c11c,0x72f8c05f0404584028,0xd9a8b6d4dbbe601442,0x350d234817c0b575b8,0xc0512ee52a9927c952,0x67c4a7133d7d73d5d6,0x99e4e5d4be8dbab7e7,0xaea66a8116332c362,0x8b86b3d76a0940655,0xc4601445b4e2a454da,0x4bbcb3b8f1a916d61b,0x5dda22acac14761014,0xddf9cb62e2a41bde1b,0x7273c69adaa7c348e2,0x9b6b6de334b2e73957,0xd55e6825105bbc7ed4,0x1dd753ba97542a5e2a,0xb5f6f29893774ec495,0xea4aaca4ed9e436a5d,0x5ddbe727255022c272,0x8c4e9b674e69382b75,0x71279f6a32d26b73fa,0xe7f15e6bcb4b92294b,0x3084e4f3b3cdedb3ba,0xb9cee357c9ae045840,0xd5cdb7efb1dd57f5f2,0x378b9e5a5c914bd2d,0x26f7c6c0458ac3a7a4,0x5244f7f0e54966eab,0x49a86c70aa0a500fd7,0x106cebf7f0e589691,0x2986490a71a6636113,0x44f6794b24b8839509,0xe26684f964915290aa,0x32ce1b3f8d0bb4f6dc,0x9294a06ca3b3]) (by decide+kernel)
def stopd9_11:=stops 40 [0x5f94045e84c8fe807f,0x5784285784285f8028,0x5f941c5f9c285f9444,0x5f94dc5fb8285ffc28,0x97e38a3f94785fba28,0x117e10210a5f84284d,0x5e10a10bf18d1fc214,0x5385f842a22bc21421,0xa5f9198fe10a38bf08,0xf9da8fe10af0bf7410,0x82bc2682fc71c7fd83,0xe2fce682ff4222bc26,0xf2ff43c2fdd682ff40,0x81aacbf265405fa00e,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 681 329 [0xff9b0c1679a0b68b72,0xacb3ee829a4b235816,0x8070916d9e46b86cb3,0x8c92591b411b2388d,0xf646e846e14f7fc8db,0x67020e01cb816912c2,0x60e6a3d86ae32994e2,0x8df0ee9c8de258f9,0x41ec8e308e208e108e,0x2a708e708e608e508e,0x2c8eb08ea08e908e80,0x1de11dc17e47684761,0x30116a4b0bd91e0539,0x32a14e267820e85f87,0x846712c7cc070b02f6,0xc87b2fe9c8f10ee46b,0x7b047a847a04798123,0x61d0e47c847c047b84,0xc38caa1bd7d42d308b,0x8de0556de4678cf27,0xbd64f23c4348fb08fa,0xf847f047e847e0af97,0x240824042400279a47,0x45b8124142410240c,0x693c90602f7d76616a,0xb920013c90739cba7f,0x484840f616a845c0e1,0xe180cac6dc4d009e48,0x1b7237c6792140f9a0,0x218120213c90b02479,0x49ecc2d608b91c3709,0x791c00acf1f381ce06,0xc2e487048684f23ccd,0x4febedfa8c2d708ba1,0x76b95f68cae5be2688,0x47088c52b93c8c9051,0x8fc11bd91ea11e85be,0x7d76b93cc16243cb7c,0x891205c911091031ef,0x21ef6ad2785b011763,0x406490209e47b0f48e,0xc3ee1244c7b553e123,0x77ee32c06f5c2d908b,0x8e311d33bdffa64688,0x22a13c8fc08f709140,0xf5dece921a72486069,0x48b84f245823747bbd,0x91b59942da08bd1e9a,0x80921c12061a472046,0xb91a61debb30b6c22f,0xe482047c19723947b3,0x17beb92325d8491809,0x91d091c09e48d848d0,0x91a86d6616e045f8f4,0x76920a11f23d23983b,0x180c1cc811086c0e33,0x491f051c340aa6923c,0xf100e761a13b010c9f,0x1692403d6644406030,0x2a1301892309220921,0xe53924c0a492869248,0x35c472480974eff924,0x70732125243d324a02,0x33439a0f3624ac24a8,0x80553484419e79b4d9,0x8497079b1a49682925,0x46dd59649884980497,0x843cd86e683125c126,0xe49a04c93306ddb724,0xb2d24d454d0667edc6,0x76e6830a49b0497879,0xf09d5b76bc9220f366,0x49182926e1e6c759fa,0x49c068bb4524b0b7dc,0x723870d039b3ee4980,0xbfe493068f120e1e12,0x49d0e24b024a02494,0x9d8773550aa49b849b,0x1cb3419524f0345964,0x88154d24f4325839c3,0x927e1b8e5927c0a38,0x4a112cc9625042500,0x6094509441c4a181ce,0xa8046b90d0e74f7c94,0x8fa20f160e7c0e240d,0x528252425205494725,0x94e094d094c05252c2,0x54825442540253cf7c,0xe1c440e78964a9812,0x712941a3c6038984aa,0x560255c092ac2d2554,0x92b612b43d54d25642,0xd029f253cf7d525700,0xf7d5257824fc70dc95,0x7cf7d692ac0bb72540,0x5fef9280386e15a125,0xb8fa40e8243255c17,0x52bfbe4a508c525047,0xdf175befbdc64ac08c,0xbe2e292c063fdf305a,0x2a772548092b212a27,0xc14962024b09ef92b4,0x8a9dc95309643df258,0xb28141822d1756e4ad,0x66016d16e4b2813304,0x96b70b747a4b39cb89,0x412d22da3e46c9680d,0xb58b7087418ac0892d,4]) (by decide+kernel)
def stopd9_12:=stops 40 [0x7e82017f707fb880bf,0x835dcbf16d1fc5b501,0x63fa00832fd325017e,0xfa03a92fd28d017e10,0x4da02fc4247f109405,0x80bf081405fc2405e8,0x80bf0080bf0480bd04,0x80bf4088af0880af08,0x80bff880bf4038bf38,0xf0bf7480bf41b8bf70,0x4347f2d11fc8f47f40,0x6b31fd5622fc02a2fc,0x26cbf23f1fd39c7f,0x20f1fc26f117e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 615 614 [0xb69ce7e4b604b584b7,0x5be496f06cd964b704,0x92e212e0084205bc23,0x2e467e1cf86851d608,0x2e80e2a07956592e61,0x48caafa4bb04ba829,0xb208c408442df3f0e8,0xfa80e2c0dac0d760c,0xf412f212f012ee1112,0x12fc12fa12f812f612,0x613041302130012fe,0x642614bab767930813,0x20e425b02598216821,0xe7c6790723b9cb7687,0x390d679d659e4c30e0,0x620149870236a86ec8,0xc584c504c484188cf2,0x55f562630643b4ef24,0x1c131a5d5b8afab2a1,0x40fb92da12ce131e13,0x92026929cb66264426,0x24c132a13281326389,0xa1330132e132c10741,0xab7dc8d6099102a91b,0xe269021181d0816f85,0x5393327deaece32d14,0x52640abb393361334,0x3a2deff9b2c99c08d6,0xa109a0099f099e2e93,0x1052d189a21ec96e09,0xfab13461b2c9a2099,0x9470e2a05c0166c4d2,0x9a6393428d9109026,0x74c5093503898709a7,0xf2644464d509f26a49,0xae09ad09ac3693565f,0x4d62a16557d589af09,0x989083c25936012ee0,0x9669d1094ba4d88284,0x26d026ccbb26c8235c,0x6dff26981424bc08f9,0x42134011ae2deead96,0x3092f223d3d3bfe693,0x4c784c706dd5b934e5,0x4b804b4813614cd96,0xce077964c5041e84bd,0x84db04da815404d184,0x4dd04dc84dc14e4db,0xece32d8269821301d1,0x9be09bd09bc09bb1a,0x63826d09c109c009bf,0xc96f5498b21d9e692f,0xa17085935d93560a4c,0x284e103632e06adf5b,0xbb09b20d87964e184c,0x82714271067cdf3b49,0x49c809c71525f0271,0x3eac4e20b49962cfab,0x725f425c4712d404dc,0xcd03767939413922bb,0xcf26171058313580a4,0x9b306e7465d36e26a0,0x749c519e577d589bc0,0x792fc3b909bc67beac,0xaf626b41499b02cfd,0xd09b435e13acf642e3,0x520e825fc72db3c9b,0x16f89aa232b985c987,0xa139813960a4df032f,0x7e15acf64c00f65939,0x6306550beacc938c13,0x5c35fef4eff93024b2,0xead964c69756e56313,0x933e5d5bdff9629bb4,0x55b135e0a693043d6b,0xadb25531dd50930632,0xadc9cf09ce052700cb,0x93083d2744964e80c,0x63964e08b4a967d595,0x3a61a26b84e90a8746,0x4633be8c4ea1b72e99,0xba6edb1a4ea92dca87,0x58709ae0bfe6d89b04,0x176993ae13aa33cb27,0x393a83957d5a9aa4ec,0x4ed84ed04ec9b6b6ec,0xc15bbe64ec06aa4ea8,0x4ef0693ba055bb349d,0x57d3655093be63dba6,0x833002ae0cc9e01c1,0x9df1caab972788a64f,0xc9e20d2790093c65bc,0xc855e76f546f6d6b3c,0xc1a26d04f28e0e9097,0xd1a61629646d82a93c,0x9b107d506db2296c72,0x4f510c9e909e809e70,0]) (by decide+kernel)
def stopd9_13:=stops 40 [0xfc57c6f1c91fc3747f,0x457c2c45f80845f821,0x45f9c845fc24457848,0x2fc82c7f8416e5fb88,0x288af081c45f84080,0x147f2b31fc204e13e1,0x4a91fd2347f4a71fc5,0xd2bf10a697e00534bf,0xffc08bf041f65fa214,0xfda0fed0117e08c5cb,0x65fac1fd6022fc1502,0x124197e15e08bf0410,0xf80045f9e1fcf022fc,0x4045782c45]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 919 932 [0x9ed0d27b0964f58e2,0x536bba7c9ef034c9ee,0x31030082af826d852f,0x93e213e06a8d2cec23,0x613d84b27c8709b41d,0x1a591ac0b7fc2a93e,0x3ea13e80fac08525d3,0x993f213f013ee13ec1,0x209b808542a52c9fa2,0x3f813f60cc60c040ac,0xeee2c44c4fe88f2db1,0xc34ba646e84ff14f7f,0x35c974d1e9c4dd2ef2,0x89ff2e980c4f38e872,0x664056235562800da5,0x18501050090e74564,0x4fa0693e06aac4f605,0x41e050217727ec56de,0xe76dd8b39313646aac,0xa070d28180940a733b,0xf85ccdaab1d179d558,0xec4f40e1b8baab5393,0x80c15941378d55a997,0xd984fa9b7282019941,0x4753b298a090250284,0x4e8aceaacccbe627a,0xa293685dc9f635faab,0xbbeaac3021e137c173,0x89b1716ef4eeb627c4,0xff9bf766eed2df727a,0x28a780355c9f809f72,0x556282c348d603f728,0x53b7a313f21b4ca0c3,0xe00a0d0a5b6619838c,0xf96625bed32838344,0x794d92228146060567,0x432a28448728400650,0xc3b8a0f052f1426142,0x50a850a1cf6bdbb8d,0x434509a50c050b850b,0x84e206c229de9f9286,0x50d1771b714200c0e7,0xc5c18c1009c6785f5e,0x82720e1463e17a62dd,0xa83643e9771706304,0x709c00a45fb7de99a5,0x98222c199c15a4286c,0x2134012485ff287024,0x80a1e0a150a1d29934,0x9cc143e0a52ca1a0a1,0x8882884f4ba6510068,0x3182cf09ce38508cb2,0x41c27314cd288c1658,0x51282944623a72ca2,0xa087288470a5138513,0x260d288c28a828a428,0xa2b05e7b45f3dbbcca,0x289cd78a5110e0dd34,0x8a2c29c6de09fd11d9,0x6c517083b6328b43b1,0xc4fe851688e4738cbd,0xc828c428c0f145e44c,0xbf647d2dab3628cc28,0x946853968c4ec03ae0,0xfec1dabb3d3946a0d,0x66c4da84741a5b111c,0xc851c051b84ca361ed,0xd8a3c0a3b2ae51d051,0xf2f628f4a71e6c4797,0x90a3f1e947c23b0cd4,0x807d947c20ed8d1c8e,0x290cba521052089f94,0x9140eb096f53332910,0x3948e53dd13a829182,0xc3af0bd62f99ea6abb,0x7f7066b04ed042f11,0xfbabd89b608ea088f,0x81496149414925d292,0xf641d8a4e0a4d11949,0x940293c4fc3ad29865,0xc1abdbeca510d13ac2,0x4fc3b010b6625a5c4e,0x98fb19b013b810c047,0x26dc23ac22301f5c1b,0xa814a614a413fa7db3,0xe52b88e294ac14aa14,0xe52005178442052c14,0xc7a58a5a0a5908772e,0x3b419b4183815bc13b,0x65dc87705290428c02,0x80f4323875814b814b,0x52e8337030782b8027,0x14bc11dc11205dc34e,0x829847075a14c014be,0x10057104f12ef8f298,0x4c610ee0a764c66f06,0x70aa53305328694c81,0x64ca680a6731e43817,0x84ff0535053488f4e7,0xcb85358521051884d3,0xe0ce009e43cec4cc04,0x594e52d99fb14b211d,0x78cf337246e84ff053,0x89107f811e9ca6c2e9,0xa77bcd32d4e5849b80,0xc429c029bc29b829b4,0x94e814e633a329c829,0x80a770a760a7511eff,0xa0a797b5394f25dca7,0x8b87958a7a29eebd24,0x290c28fc28cc28c82,0x852e14f29687ba7291,0xc7be36c53d04cc04cb,0x829f44729f013a829e,0xec42ed9e4629fc29f,0x576719c4a713cc10c4,0x52e85400f72c8f01ef,0x481fe43ace54105408,0xf1b626e826e423c022,0x860a8529ca840a831e,0x8a0a890a880a8719ca,0x8a8d04eb0a8c0a8b0a,0xe367b9520151e151c3,0x14f0ec82e98c066219,0x36cf633914e27a0219,0x4532a447b8fb00e2e6,0xc2a502a4ca794c8152,0x646e18db5ff2660265,0x84c7049394e44694f9,0xc152a13fc3de36c4c7,0x931b62a60a7952e152,0xa9d0a9c0a9b0a9a0a9,0xa52905240e28d84058,0x21540153e1074153c0,0x54a154815461544154,0x978bb94c8154c14ba1,0x30d29b4a72664299c2,0xadcca960a950a840a8,0x1a5154e172cf1343d4,0xcaab0aaa0aa911caa8,0xe60ae85389ea07665d,0x655610e764f68ce80c,0xdd847897720f42ab49,0xe777a73b274e2d4ac4,0x6215601d932abc2ab8,0x239568156615645395,0x314ec9dde5956c156a,0xb4a970a8529eef75ee,0x67529ee970c36f0b72,0x5b8b6ef4e2d10dcddc,0x29247146e200c55c05,0xb729bc2668bbd3294c,0xcb7678186e54c05431,0x760611057704f62ef4,0xaae09bc08f206]) (by decide+kernel)
def stopd9_14:=stops 40 [0x38089f3808bf0488af,0x82dcbf7008bf04389f,0xc17e09e13ee8113e0,0xd30fe01317fd0017e0,0xe005f80905f800892f,0xf0100bf00d8bf5c3fa,0x6a2fc00d897e007f4b,0x464bf093005fea1fc0,0x2002ecb0fe00b17e00,0xe002fc00e2ec2002ac,0xd002fc06e2fdc002ff,0xc9e47f6b91fc03c2fd,0xfc4f0bf7588bf3ab1f,0x4f47]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_14:stopL9 stopd9_14:=stopg9 (stoph 1168 683 [0x540a4a1c51c054e2f6,0x2a1cd794e013365dca,0x9ee05e81c0c12a64,0xd08f30e8cee0c240af,0xca6805eee52a9e149b,0x33c27c08cdf62a68b7,0x949614725323d01461,0x8a880a710a5f05eee2,0x80af209f2230bd4379,0xf505eee28498cf00c2,0x4c9ddd1d366189be08,0xe4149814745dc255c9,0xfa02f60dd6c7951214,0x8f606790615057a04,0xa7977fca560aaf09bf,0x8e6e335ca9c0a9b0d,0x9c8f72594d4535a55d,0x17729e02aec47bff2e,0x74a7baf69c60d4e55e,0xca4d0a3b299b6cd72a,0xda60c60c545053994,0x7c04fb043303b402f7,0x89307fa067a061605,0xbd0ab70ab009c008f8,0x527051e055f12e984a,0x80d960c60c545853a0,0x57d04fc043403b502f,0x9089407fb067b06170,0xabf0ab80ab109c108f,0x416e0be42b0087d7c,0xe305bd5aa23d80f2b,0x56285620295861584,0x5648eba56405638563,0xfc492c1b5855f85650,0x83cacd35959815960a,0xe2b2b38d655385088c,0x5a615a415a215a0159,0x15ae15ac15aa15a81,0x282b24715b415b215b,0xdc0adb3513f40ed82b,0xcae00adf0ade0add0a,0xd7caa809ff09cae121,0x695c815c615c43c0ce,0x57396f2b9854ae515e,0xfc15d04383cabf168a,0xa38d96fd55d7cd705,0xc2ba8706d6157e15d2,0x67c04fe03b735f2ba,0x864aee0aed0aec0685,0xaf009caef352aa4284,0x50af40af30af20af10,0xaf90af80af70af60af,0xf0083c36b0afb0afa0,0x71c038eabb5f0bfc2b,0xaffd2bfc2bf814afd0,0xaa8284c6467d1c2359,0xe2c0c2c082c042c002,0x701e58310e58285820,0xd615d4160e0aadbc63,0xc282c242c20d71bb15,0x15ad2c342c302c2c2,0x3c2c38655b6caab0a0,0xb121d0e5888e2c402c,0x1a1815fc2c202b6cd4,0x16260aadbc8cf09ecf,0x6b27dd9558162a1628,0xc642c602c5c57c962c,0x82c742c702c6c2c682,0xc882c842c802c7c2c7,0xacc0acb03020d56872,0x90aed0aec0add0adc0,0x2c8c0ee09558b0a0b0,0xc27f8592817f0e2c90,0x6c98d0e0cfc0b00462,0x8380b260b150b1421e,0x4e1047d05930cf9558,0x9c8c5a556db18b404c,0xca8809952ca42ca02c,0x6061a8d0fb4aa3052,0xd02ff1c596059592ab,0xd76719fc8c585000b2,0x1423ec8720e067caac,0x2cb880995955a02626,0x5562cbc743b5caa405,0x43040b300555e96f7e,0xe5860585856f856f17,0xee03ad0c8d100b027b,0x63d2c4e18599059883,0x66e166c166a1668166,0x816761674167216701,0x680167e167c167a167,0xa16881686168416821,0x8b260b461da85f2168,0xa404c58cf2d1c87955,0x4829d2a78b793549e5,0x15dc15c0159a6b0e5a,0x89058219e1dc92961a,0x420e02c9887da749c6,0x3e72ab428102cc82cc,0xd302d2c2d2867f3cd9,0x59c6b2d3472a69b2b2,0xb4e2dfb61dd05779a9,0xda58b1acb5021cb4f0,0x98b512df972cd02ccc,0xd4c2d4872b6fcbf387,0x56784fb4d26e76f872,0x4b17150eecdb2bc05a,0x6cbf3b7aa59b059a9b,0x56805aa0e1c60d4d1,0xf87784a58705788571,0x521c53a4e34502c186,0xb380b370b180a9e0b5,0x32d5c37cb56059bb7c,0xdbb2bb7e4a62d60b7f,0x2d6c2d602d682d64e6,0x1a506832b2d70b7cdf,0xcb5f0b5e1c5ae81b70,0xdbb55c6802df140437,0x8fc0e907416c02308a,0xdbb7314df2d849bb7c,0xf6abb6ec6fc94c5ad8,0x8af30af20ad20ad10c,0x191c5b103ee82877a7,0x7e859d059c9b4b1a0b,0x996ca16c816c60b0e4,0x852d989298b5a0b593,0x65b486fc396d016ce3,0x8af41e95a66bb4ce6e,0x3b3696366b062877c7,0x52dac2da8e6f4b3c0b,0x96dc16da38b6c071b0,0x6e0494c2954616de43,0x985b916f2dc43be669,0xd2c3a66b1be5ac05b,0xd42b902b8c2b542b50,0x24a62c402c3c2bd82b,0xa0416108f9850203bf,0x781d6c161063b1a2c1,0x7c167a1d2c742c701f,0x6b0420d371f311fc16,0xc94c5b585b50296b61,0xc2dd88418b750b7439,0xde81c702de42de02dd,0xa40b7d025be05bd8e2,0xfcabf314d2df89298a,0x18df2d6ca65c009f2d,0x7cc281925306982333,0x7c1d7016106ab8d044,0x39299af1f311fe1d1f,0x205c185c105c090837,0x95ee15ac060a196c5c,0x3c5bc68c05850b8539,0x12001694167e164e16,0x60c72a329b6ea9388,0x2215f015ca15ae069a,0x6dc5040b870b863996,0xc00e3c0d1a0d060b0c,0x169616801650163e0f,0xa138a120217121710,0xc15f6f4f9714155c14,0xa171817166dcb740b5,0xc9634b8f39971c171,0x8e05870af90ad80307,0xb4c0b410b290b2006,0x92dd414aaf09c60902,0xdbcadb7ed9a5c80e55,0x96a22bf9dbe1cb9115,0x804a58001bb9a990c6,0xa1034b921c24506f87,0x6841dfb8f220e3e2d1,0x29bf36693321726439,0x2e042dd8a65b307756,0xfcc52e385a5ab8f4df,0x57c3972a172838536d,0xde0d7698edccb690df,0x9000c50f04f16023d0,0xccd240c2d0cdaf7d63,0x856c86330a5c105bb9,0xa1e11b6581057d01bc,0x2d103a12c842e5872,0xcb956073872e5c241,0xe5c185bc05cc8772e6,0x17383852e6c34b9a15,0x1740173e43973c173a,0xe90379974617441742,0xec0de82b687bb4c562,0xc88b7abe0f0c2c0c2b,0x73b7bd24142d14da12,0x281c66970816f21562,0xc880abeab81e18485d,0x56a3d65c683cba6051,0x848e2e9c0c2830d969,0xab60a0719e6a3659e1,0x98d6795680a5d40154,0xe461752387220df30,0xae55a05d5014668f26,0xb9c97561dd5085537d,0x65d705d68697580a55,0xa55c0abd6c1da5d797,0x83106b06181760071a,0x6e2b7da6e2b17621a2,0x7158b8520d62]) (by decide+kernel)
def stopd9_15:=stops 40 [0xf3a508578758ff487f,0x7a95f48215e104f4a,0xaf081d6578b4842bc2,0xee1115e102dcaf7010,0xba22bd16e2bc52d115,0xb2ff5e47f386465f85,0xfcc7c7f3891e5f9cd7,0x9cd7d2fce6a2fce502,0xe05b97ee0e17e62a3f,0xf4851fc28c7f6bd1fc,0x1fdaec7f26d1fc4ec7,0x94bf2cb1fc9cc7f1ef,0xb80e12fc8d5c17ee05,0x4ab2fdc36497e1c23f,56]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_15:stopL9 stopd9_15:=stopg9 (stoph 598 491 [0x176617642b6c186841,0x4165c141c2ed00c307,0xe84988adb531a40186,0xd2ed82ed456d86e4a,0x38506298dc9c80bb7,0x6af313901772049977,0x483888b2becb49106a,0x8405dd037a6e4458ae,0x3576e5dd85c314cae4,0x1229cce0c3c2ef01b9,0x3381ee29977a6dd68a,0xdcb870bbe0ae4848a7,0x2efc571a9862003de0,0x28505e081878e2f00,0xb57186e349030d82cd,0xc2f082e20257c24cc1,0xa386e4e505e21b72f0,0x1ca65e31b748da9978,0x1870166c142c0c442f,0x1307c02e2424d01a4c,0xdf6e4e9bb6e5e408fb,0x227cb8b11f6d797920,0x282f2c1b932f2870a1,0xd07c4a6afb222db727,0xe342e30db9216177c2,0x817983848b0df07c82,0xc099a0bcd06e7698e4,0xdbedcb8e29a8ccb490,0xc5e814c6e5e785e70e,0xb16cb4e83e617a2316,0xa88741f429a8cdafdb,0x2f4c717a409181be1,0xa392834a1af14302f5,0x2434266c2f5408f280,0xae05c5eb0c8a7714df,0xda1c77d797b217b017,0xf2d83ea1be284bdb0b,0x2d921c0a3931af1434,0xe0bdd1d4cbdc35e9d3,0xe8ac9be5ef8c5b04bd,0xafc5062f86ed1c2ebc,0xcc3faa97c21a12f80,0x216f8f5657e5f185f1,0xe1d15d5fd34c5aae5f,0xa62c4f89771874f0a1,0xe0c4807d8173a2dde9,0xb831878144070a5f29,0xccfb42a9a5f309717b,0x6c5f416f94d004be73,0xe91c28c3e7851111b3,0xaae5f500edf144814b,0x2fb037cbeb3c2f362d,0xb470ab4537e9d5d316,0xeda0fb8a9be12fb82f,0xa2f1490f01dbe2899,0x3d572fa8b7cdf2fbc7,0x34c58bec0df62d8bf0,0x95f862817e20455a2d,0xb6bffb4cbf20dc628a,0x501f931e5c795f9da6,0xea062838bf40bf3031,0x58188416941458bb97,0x2fd827342444c7d31a,0xc1fa09cc0bf80d2fdc,0xc0bfa025fc8e145437,0x81c6ad337e6c91209c,0xd9c5fe01e2018b85fd,0x47c043603c53ed35d,0x2a5c814f9225c54697,0xc5c717fa086e32bbb,0xff05c884c604898ad3,0xb83c4150ae6c44b05,0x52d44669a58daf2258,0x3c603190bff038d,0x6d36489a1537ed334c,0x471802063403fa306c,0x8a98041b4d910e40c6,0x18db07f85eda99a44c,0xe44c81a66878e3950f,0x906180609560e003ad,0x30101c9c7180607920,0x604060386031f73014,0x7de99a24205e906048,0x5824181e514cd71814,0x181a18187d3a394060,0x8fa13fe24185e98c43,0xc0f18860f200c70303,0x4d0e3d30776314c100,0x34c023f821d81e58f,0x6489d1886fa3f20377,0x17a817982d2e482ae8,0x7c5351987bb0ff97de,0x10fb98221d302c70c,0x3355c9f809f72ffdd3,0x176f7f73048238ca6a]) (by decide+kernel)
def stopd9_16:=stops 31 [0xd965f8b18fe2c6e0bf,0x97ee3517ee020cbf70,0x1f52847f1eb1fdc0f5,0xe47f0ed1f43b47f3ad,0x1ff1fc30c7f19d1fcd,0xfe4023f8cf8fee07f,0xfb5f8fe2fa37e41ef2,0x8fe4b63f84a8fe3463,0xf8d28fac87d643f993,0x838fe2823]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_16:stopL9 stopd9_16:=stopg9 (stoph 525 3090 [0x18e0e20f30fb867d62,0x412d3f367cd4335fec,0x9bfa8f5bc31100cd4b,0x32f6c14fdeee63432e,0x8a891a08009a1aaebd,0xa8fc4a9f68c68161e5,0xe5b31be4b355c51e5c,0xe849c1e406f96cc2db,0xf9a154537cb86df588,0xfa309a6f0463a10086,0x99a41e6818e841c62a,0xe25c5a369b3bdb0bf6,0xc748954cd10f4143c,0x2032ee99a5bf30a4e,0x21f174357031f0241,0x925316a99bbe30a400,0x212a843f03cf299a42,0x699a1e80e143cd3c10,0x7a2064210718bc2b0,0x10318e9891003b8ff9,0xc824a822081e901ac8,0x81922d4d9e0585fa34,0xc8472432202071ef2e,0x68a7145c11080f4c20,0x6c499efc1b1004531a,0xa9f4c6661b86614a89,0x3d13c10413a8946d51,0x4dc33041dbe28c0e14,0xdffb980d4cdfdb6fe2,0xc13b4c72a04841c7fc,0x719b4cdf6b9baa3606,0xaa69010807a8064810,0xd810518c4890571ff0,0x80843e8fca0de61a1a,0x20eea755da5c199e0d,0x403241c41928105804,0x99c4da3442c6a36444,0xaf51bac30babb055e1,0x25c1ea041ae010613e,0x450766888a07aa00c2,0x3084021c53104e8a0,0xe9f20228a65366f10c,0xa5011462ae6680c21b,0xae81930122810691ea,0xf981cac0228e66a521,0x706031257f68bd9291,0x1eb01af01938123010,0x4b9462014369888c2a,0xac62bedfd234824775,0x19044703d70277a78c,0x711dc69b062205b505,0xea9dcd271130c56353,0xc311828d1b67420f15,0xc77a655b310d72365a,0x43d816ad84205320a5,0x718a77a656b65ec575,0x6468a38107b2065210,0x6cf3cc31282db02fda,0x23810901028c54af6a,0x4106523921b0019501,0xc4c0b6e0a3a089207b,0xcdba0614807298d3a0,0xa9e8d8a7e6badb136c,0x5203d852b16ad41b11,0x2dc028f02250287b62,0xc5f32529a634f03138,0x112c143dc2580f615c,0x531a7c18a016e4147c,0x64f042601b815ac5eb,0x5d8a8c520a403850f,0x81765f0db7406ec182,0x85002ec34b96679a9,0x7413851c050f740cac,0x61480800a6298d400b,0x47b686d48b25e84bae,0x5305f3117cc5]) (by decide+kernel)
def stop_d_9:=((((stopd9_0 ++ stopd9_1) ++ (stopd9_2 ++ stopd9_3)) ++ ((stopd9_4 ++ stopd9_5) ++ (stopd9_6 ++ stopd9_7))) ++ (((stopd9_8 ++ stopd9_9) ++ (stopd9_10 ++ stopd9_11)) ++ ((stopd9_12 ++ stopd9_13) ++ (stopd9_14 ++ (stopd9_15 ++ stopd9_16)))))
theorem stop_l_9:stopL9 stop_d_9:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl9_0 stopl9_1) (LevelN_append stopl9_2 stopl9_3)) (LevelN_append (LevelN_append stopl9_4 stopl9_5) (LevelN_append stopl9_6 stopl9_7))) (LevelN_append (LevelN_append (LevelN_append stopl9_8 stopl9_9) (LevelN_append stopl9_10 stopl9_11)) (LevelN_append (LevelN_append stopl9_12 stopl9_13) (LevelN_append stopl9_14 (LevelN_append stopl9_15 stopl9_16)))))
def stop_x_9:=toC16 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:671=stop_d_9.length:=by decide+kernel
abbrev stopL10:=LevelN true stop_T 10
theorem stopg10 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 9 329 329 671 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_9 Wp hs=true):stopL10 Wp:=levelStep_fast (nl:=671) (nx:=stop_x_9) hs stop_cfg stop_l_9 stop_n_9 rfl h
def stopd10_0:=stops 40 [0x147f203f8508fe207f,0x90fe187fbc3f9a1fc3,0x31fc2747f143fa41fc,0xe13e3f86f8ff807f18,0xca0fe307fac3f8478f,0xaa1fd00ffa07f0851f,0x47f0811fe10fe1363f,0xff887f003f821fc53,0x70fe707f4437841bc2,0xa58fee07ff03ffc1fc,0xdc3f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl10_0:stopL10 stopd10_0:=stopg10 (stoph 1075 329 [0x1039534f91a47f314b,0x4a5294a52948492813,0xf4a4ee624b8d54b072,0xa5294a5c93cda99a4a,0x34a4d24a79e9079694,0x49e7903cb24a528a35,0x5294a5294a5294a3ec,0xca9a7c8d257cb0724a,0x92bc9294a52124b881,0xc5a9924d483c4a4ba5,0x31252af07795f69294,0x83925294a5294a529d,0x95795353988d5794b4,0x126591a494a5294a52,0xce353207483dfd27fd,0x188d835f68be624a52,0x3925294a5294a52969,0x296cd929964e236c50,0x9294f9534b892af4a5,0x79315372d8b5f96934,0x8abd6bfceba5162c0e,0xb20724a5294a529735,0x4b88d2a6e8317a257c,0x9f4a5294a5294bacc9,0xf60748188d257cb2a6,0xf4a5295d58e952858d,0x94b8a991a4af9640e9,0x2c93f98932ca9a7c92,0xf6b124d22118935f98,0x4d5f980c7f327ec0e,0x4c1c9294a5294a66d1,0x6692bc9294cb24a5c5,0x40c0eb0b11a4af969a,0x94a529df45230a7132,0x8d1534f91a4af9640e,0xe5925294c28c494b88,0xf54463158c60b2bc81,0xbf13b4bea0555a0e0a,0x19294a429579534f91,0xd2934932d5e4907258,0xbd5b662d89294cbad4,0xbed12ec54b192c6f32,0x94a52b29d54cabb5ca,0x7a5acb53103cb24a52,0x48c62998d3b591462,0xa7d2eea4d5bad9440b,0xb4b4a5290a49e934a9,0x1a913570c9db2f0cd4,0xaaf7448352cc4db039,0xe89a7eab96972aac56,0x5ef903cb24d324a529,0x2c98b7bea531534f9a,0x62b3578a22589e6095,0x288d2483934ac94a53,0x89294d7ad4ca5a59f2,0x658199d66799cf6789,0xb118bf636d8d489947,0x4add5f288e627d8b46,0xd2c81e9a5294a5294c,0x7fb238c9932aecaae0,0xf4d3e4aa4d2579d6c,0x9b46799824692bd3e4,0x564899386575955d9,0xe5a53e5e9ed5ba3c59,0x995f6bfd97866d9881,0xe5834cf3641d92464e,0xdac349a69f23488862,0x3e6d2d294e08c53c31,0x5cca232d2c2b04ce03,0x975a281ca99fac88b2,0x207a6692bc92988a4a,0xd65c98562d88d257cb,0x78192941991a64dd94,0xa24ddc8362a649072,0x418d10b4bbe9892694,0xc6605aeecd33b0cecb,0xb18dd6455929651995,0x958eb957fa2018a162,0x84da2b624a5294bba7,0x79241c9be627419e26,0xd92465558d5ad9a965,0x6d31d8c81b5bd0e648,0x6629d9299645db196c,0x494b69ad3ca8353e88,0x39a494a5294a69914a,0x7b48ec54edc657cb48,0x34c92b274cf633fcd1,0xa9d1a4c7131e2c81b2,0x921929a9b53fa8f53a,0x95e40f4ded67fda306,0x5927d3c654d96d6615,0xe246e5a20988d6271a,0xd34def6805a326929b,0x4b27ecab32e0cc432b,0x688662458a0649b0c8,0xbd3e929494faea9f5a,0xc6b3ecd043472d28b2,0x1fac873288cadb2eac,0x444b128c51b1bac773,0x519296350aa5d52ad9,0xc579d89f9682da3c69,0x2996165ed993657a41,0x4596471b228d7b3535,0xa24989d62b195e64b2,0x44e69d554ab757cb75,0xbe5a41e9a55e93454f,0xd033430d24b4c2c46a,0x3166caa32d6cc2b33a,0xa6064f502be5132c52,0xc7655df6815a176921,0x864faa8c6b3ac40f4d,0xffb46968d2c8c6654e,0x2be5a41e9a7d55344a,0x8d053438d26b4cac69,0x464f994c763398cabc,0x37de36825a1b6931a6,0x6b4cc490726ed89cb6,0xa64a19296c85a9abac,0x32c8ce637cf063e190,0x5933114c6982c4db25,0x26a714937dfd14fae5,0xab44ed2c34e0c5e925,0x86072a66baec2bded0,0x3d357927a24cb3598f,0x45ed3034f0c957cb48,0xb1adb33bec2beed0eb,0xac6631bac7fb270cb6,0xaea0512]) (by decide+kernel)
def stopd10_1:=stops 3 [0x783fba1fc2dc7f]
set_option maxHeartbeats 0 in
theorem stopl10_1:stopL10 stopd10_1:=stopg10 (stoph 88 985 [0xcb12a69f4abe5a41cd,0x33f6d10b466d3234f8,0x6c86b278d95b3c6dbe,0xa5f4ceafd104c70b20,0xd3440d1934c6d3db24,0xb316cd0b374cf132af,0x8d163859036207a6b8,0x1ab054b22698ba6311,0xb2483d32353e4af835,0x8eda6c6a1188d25794,0xa99c367ad8580da296,0xc74b216c9f5e999466,0xdacf4513184c6631b2,0x2454]) (by decide+kernel)
def stop_d_10:=(stopd10_0 ++ stopd10_1)
theorem stop_l_10:stopL10 stop_d_10:=(LevelN_append stopl10_0 stopl10_1)
def stop_x_10:=toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:43=stop_d_10.length:=by decide+kernel
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=43) (nx:=stop_x_10) (stoph 24 329 [0x4a5294a7d294abc929,0x25294a5294a529]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 11779027901577789525
def wit : Circuit := ⟨[⟨.or,[1,4]⟩,⟨.and,[6,0]⟩,⟨.and,[2,3]⟩,⟨.and,[3,7]⟩,⟨.not,[5]⟩,⟨.or,[0,3]⟩,⟨.and,[10,4]⟩,⟨.or,[10,1]⟩,⟨.and,[13,11]⟩,⟨.or,[8,14]⟩,⟨.or,[9,12]⟩,⟨.not,[15]⟩,⟨.and,[2,16]⟩,⟨.or,[18,17]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 1) (p2 := 21) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127864__k14

theorem PEqualNP.Outside.V_meta_127864__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11779027901577789525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11779027901577789525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127864__k14.upper, PEqualNP.Outside.V_meta_127864__k14.lower⟩
