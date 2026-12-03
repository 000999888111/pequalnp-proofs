import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127457__k14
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
def g_bank:List (List Nat):=toC16 [0xf000f000f000f000,0xc0c0c0c0c0c0c0c0,0xcccc0000cccc0000,0xcccccccc00000000,0xffccffccffccffcc,0x5555000055550000,0xcc00cc00cc00cc00,0x2a2a2a2a2a2a2a2a,0xf0f00000f0f00000,0x8888888888888888,0x3f003f003f003f00,0xc000c000c000c000,0xfafafafafafafafa,0xf000f000f000f0,0xeaeaeaeaeaeaeaea,0xf000f000f000f00,0xc0c0c0c0c0c0c0c,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xa0a0a0a0a0a0a0a0,0x3030303030303030,0x5500550055005500,0xcfcfcfcf00000000,0xff000000ff0000,0xcccc0000cccc,0xccc0ccc0ccc0ccc,0xf0f00000f0f0000,0xfcfcfcfcfcfcfcfc,0x30f030f030f030f0,0xcc00cc00cc00cc,0x2aaa2aaa2aaa2aaa,0xaa00aa00aa00aa00,0x2222222222222222,0xf500f500f500f500,0xc0c0c0c000000000,0x30303030f0f0f0f0,0xf0f0f0f00000000,0x7070707070707070,0xc0ccc0ccc0ccc0cc,0xf0c0f0c0f0c0f0c0,0xf0f0f0f000000000,0x7700770077007700,0xff000000ff000000,0x22222222aaaaaaaa,0xfff0fff0fff0fff0,0xff0f0000ff0f0000,0x4444444444444444,0x3333333300000000,0xaaaaaaaa00000000,0xc0ff0000c0ff0000,0xd5d50000d5d50000,0xf0ff0000f0ff0000,0xf5f50000f5f50000,0xf000ff00f000ff00,0x3300ff003300ff00,0x88cc88cc88cc88cc,0xeaaaeaaaeaaaeaaa,0x3030f0f03030f0f0,0xffaaffaaffaaffaa,0xc0f0c0f0c0f0c0f0,0xcccccccc0c0c0c0c,0xaa00aa00aa00aa,0xffc0ffc0ffc0ffc0,0x7777000077770000,0xc8c8c8c8c8c8c8c8,0x3300330033003300,0xfff0ff00fff0ff00,0x8888888800000000,0xc000c000c000c00,0xff0fff00ff0fff00,0xd500d500d500d500,0x8c8c8c8c8c8c8c8c,0x5555555500000000,0xfcccfcccfcccfccc,0xf300f300f300f300,0xeeeeeeeeeeeeeeee,0xf050f050f050f050,0xaaa0aaa0aaa0aaa,0xd0d0d0d0d0d0d0d0,0xa000a000a000a000,0xcc0ccc0ccc0ccc0c,0xcccccccc,0xf0c0f0c0f0c0f0c,0xaaaa0000aaaa0000,0xdddddddd00000000,0xcf00cf00cf00cf00,0xf000f0f0f000f0f0,0xc000c000c000c0,0xaf00af00af00af00,0xdd00dd00dd00dd00,0xfaaafaaafaaafaaa,0xcfcc0f00cfcc0f00,0x30303030fcfcfcfc,0x55550000ffff0000,0xaa88aa88aa88aa88,0xfaeafaeafaeafaea,0xffcc0000ffcc0000,0x8888cccc8888cccc,0x3c3c3c3cfcfcfcfc,0xa2a0a2a0a2a0a2a,0xf00ff000f00ff00,0xff55ff00ff55ff00,0xaafaaafaaafaaafa,0xdddd0000dddd0000,0xa0f0a0f0a0f0a0f0,0xd8d8d8d8d8d8d8d8,0xcf0f0000cf0f0000,0x5000500050005000,0x22aa22aa22aa22aa,0xa8a8a8a8a8a8a8a8,0xf8f8f8f8f8f8f8f8,0x8080808080808080,0x44444444cccccccc,0x3000300030003000,0xff0aff0aff0aff0a,0xf5f5f0f0f5f5f0f0,0xc0c0ccccc0c0cccc,0xc0c00000c0c00000,0x2a0a2a0a2a0a2a0a,0x8800880088008800,0x3f3f00003f3f0000,0xfcfcf0f0fcfcf0f0,0x20202020aaaaaaaa,0xf0f0f000f0f0f0,0xa0aaaaa0a0aaaaa,0x5f5f00005f5f0000,0xf030f030f030f030,0xffccff00ffccff00,0x8a8a8a8a8a8a8a8a,0xbbbbbbbb00000000,0xe0e0e0e0e0e0e0e0,0xf0a0f0a0f0a0f0a,0xfafaaaaafafaaaaa,0xf5f0f5f0f5f0f5f0,0xf0c0f000f0c0f000,0xffff3f00ffff3f00,0x3c3c3c3c3c3c3c3c,0xcf000f00cf000f00,0xc0cc0000c0cc0000,0x7000700070007000,0xa0a0f0f0a0a0f0f0,0xafa0afa0afa0afa,0x2f002f002f002f00,0x8f008f008f008f00,0x80f080f080f080f0,0xfcf0fcf0fcf0fcf0,0xaa0aaa0aaa0aaa0a,0xff550000ff550000,0xf0000000f0000000,0xff3f0000ff3f0000,0xeeeeaaaaeeeeaaaa,0xf3f3f3f300000000,0xfcfcfcfcf0f0f0f0,0xffffffff30303030,0xf0a0f0a0f0a0f0a0,0xff00ff00ff00ff0,0x2aea2aea2aea2aea,0xf3ff0000f3ff0000,0xf0f0f0f0fcfcfcfc,0xf0f0f0f030303030,0x8a8a8a8a00000000,0xfffffffff0f0f0f0,0xf0faf0faf0faf0fa,0xfa00fa00fa00fa00,0xc4c4c4c4c4c4c4c4,0xf0cffcc0f0cffcc,0xff50ff50ff50ff50,0x3fc03fc03fc03fc0,0xffff0f00ffff0f00,0xcc00cccccc00cccc,0xc0c0c0c00000000,0xf0c00000f0c00000,0xf0000000f00000,0x3333000033330000,0x7f007f007f007f00,0xcfc0cfc0cfc0cfc0,0xd000d000d000d000,0x3c3c3c3cf0f0f0f0,0xe0e0e0e0e0e0e0e,0xfff00000fff0000,0xfcfc0000fcfc0000,0xccff0000ccff0000,0xaa00ff00aa00ff00,0x2afa2afa2afa2afa,0x70f070f070f070f0,0xffff2a2affff2a2a,0xeeaaeeaaeeaaeeaa,0x88aa88aa88aa88aa,0xfc00fc00fc00fc00,0x7777777700000000,0xffffffff22222222,0xffffffffcccccccc,0xf0f0f0f0,0xa888a888a888a888,0xf3f00000f3f0000,0xfa00fa00fa00fa,0xa0a00000a0a00000,0x5544554455445544,0xfff00000fff00000,0xcfcf0000cfcf0000,0xcacacacacacacaca,0xf0c0f000f0c0f00,0xeafaeafaeafaeafa,0x4400440044004400,0x3cf03cf03cf03cf0,0x4040404040404040,0x2a2a2a2aaaaaaaaa,0x8a8a8a8a0a0a0a0a,0xecececececececec,0x4c4c4c4c4c4c4c4c,0xee00ee00ee00ee00,0xfac8fac8fac8fac8,0xee00ee00ee00ee,0xfff5ff00fff5ff00,0x5050000050500000,0x808cccc0808cccc,0xd5c0d5c0d5c0d5c0,0x2222aaaa2222aaaa,0xccc0ccc0ccc0ccc0,0xcc000000cc000000,0xccccccccfcfcfcfc,0xaaaaaaaa,0xeeeeeeeeaaaaaaaa,0xa2a2a2a2a2a2a2a2,0xcfccffcccfccffcc,0xafaf0000afaf0000,0x50f050f050f050f0,0xcfcccfcccfcccfcc,0xccfc00f0ccfc00f0,0xe000e000e000e000,0x7050705070507050,0x5544550055445500,0xc000cc00c000cc00,0xc000c0c0c000c0c0,0xc0c0c0c0cccccccc,0x3f3f0000ffff0000,0xcccccccc44444444,0x33333333cccccccc,0x5550555055505550,0xbabababababababa,0xc0c0f0f0c0c0f0f0,0xf888f888f888f888,0xcfff0000cfff0000,0xc000ff00c000ff00,0xc8ccc8ccc8ccc8cc,0x7500750075007500,0x3700370037003700,0xc400c400c400c400,0xcc88cc88cc88cc88,0x80c080c080c080c0,0xcccc0c00cccc0c00,0xfc00f000fc00f000,0x74747474fcfcfcfc,0xeeeeeeee22222222,0x88888888aaaaaaaa,0xafafafaf00000000,0xa0a0a0a0aaaaaaaa,0xcccccccc88888888,0x5a5a5a5a5a5a5a5a,0xffaa0000ffaa0000,0xf0c0ffccf0c0ffcc,0xddcc5500ddcc5500,0x8cc08cc08cc08cc,0xea00ea00ea00ea00,0xe0e0a0a0e0e0a0a,0x3000f0003000f000,0xd050d050d050d050,0xcece0a0acece0a0a,0x8c008c008c008c00,0x8ccc8ccc8ccc8ccc,0x7070303070703030,0x33ff000033ff0000,0x2f2f2f2faaaaaaaa,0x8f8f8f8f00000000,0xddddccccddddcccc,0xdddd000055550000,0x5f5f5f5f00000000,0x50505050f0f0f0f0,0xffffffffaaaaaaaa,0x5f005f005f005f00,0xececccccececcccc,0xf0f50000f0f50000,0xaa88ffccaa88ffcc,0xfaeaaaaafaeaaaaa,0xaf8caf8caf8caf8c,0xeeee0000eeee0000,0xfcfcccccfcfccccc,0x5454545454545454,0xe0e0a0a0e0e0a0a0,0x5afa5afa5afa5afa,0xdd005500dd005500,0x3500350035003500,0xf5550000f5550000,0x3f00ff003f00ff00,0x20f020f020f020f0,0xfc0cfc0cfc0cfc0c,0xccccccc0ccccccc,0xffff0c00ffff0c00,0x3ccc3ccc3ccc3ccc,0xf800f800f800f800,0xc800c800c800c800,0xd0d05050d0d05050,0x3f2a3f2a3f2a3f2a,0xc040c040c040c040,0x7030703070307030,0x6666666666666666,0xd5d5c0c055550000,0x8888888808080808,0x33333333f0f0f0f0,0xf0f0f0f020202020,0x22222222a2a2a2a2,0xaaaaffff00000000,0x8c8c8c8c0c0c0c0c,0xfc00fc00ff00ff00,0xd0d0d0d050505050,0xcfcfcfcfcccccccc,0x4444444400000000,0xfc00fc00fc00fc,0xec00cc00ec00cc,0xff3fff00ff3fff00,0xfafa0000fafa0000,0xff0a0000ff0a0000,0xf050f000f050f000,0xafafaaaaafafaaaa,0xf2f2f2f2f2f2f2f2,0xafaaafaaafaaafaa,0xea2aea2aea2aea2a,0x2020f0f02020f0f0,0xc0cccc00c0cccc,0xffcc3f00ffcc3f00,0xf0ccfc00f0ccfc,0xd5550000d5550000,0x30f0f0f030f0f0f0,0xeaeaaaaaeaeaaaaa,0xcc0c0000cc0c0000,0xff88ff88ff88ff88,0x88f888f888f888f8,0x8f888f888f888f88,0xdd88dd88dd88dd88,0xdcdc5050dcdc5050,0x7300730073007300,0xc080c080c080c080,0x8080c0c08080c0c0,0x8800cc008800cc00,0xff2aff2aff2aff2a,0x3f303f303f303f30,0xcccccc00cccccc,0x2a2aaaaa2a2aaaaa,0x4ccc4ccc4ccc4ccc,0xf0ccf0ccf0ccf0cc,0x3f000f003f000f00,0xb0b0b0b0b0b0b0b0,0xeeeeeeeeaeaeaeae,0xc0c0c0ccccccccc,0x70707070f0f0f0f0,0xefefefefaaaaaaaa,0x33333333aaaaaaaa,0xaaaaaaaa22222222,0xeeeeeeeecccccccc,0x88888888cccccccc,0xffa0ffa0ffa0ffa0,0xaaa0aaa0aaa0aaa0,0x3232323232323232,0xff05ff00ff05ff00,0xf5000000f50000,0xffaf0000ffaf0000,0xeecceecceecceecc,0xf0affaa0f0affaa,0x5070507050705070,0xf0f30000f0f30000,0xf010f010f010f010,0xffd0ffd0ffd0ffd0,0xf5000000f5000000,0x50005000500050,0xfaf0faf0faf0faf0,0xf555f000f555f000,0xf0000000f0000,0xff0cff0cff0cff0c,0xc0f00000c0f00000,0x3f0f00003f0f0000,0xf0fff0f0f0fff0f0,0x888cccc0888cccc,0xaea0aea0aea0aea,0x3f00ffcc3f00ffcc,0xf00cfcc0f00cfcc,0xc00cccc0c00cccc,0xfcf0f0f0fcf0f0f0,0xee00aa00ee00aa00,0xc444c444c444c444,0xfccc0000fccc0000,0x8aaa8aaa8aaa8aaa,0xc4c4c0c0c4c4c0c0,0xd5d5c0c0d5d5c0c0,0xcf0fcc00cf0fcc00,0xfaa0faa0faa0faa,0xc0c4c0c4c0c4c0c4,0xc4c0c4c0c4c0c4c0,0x7700330077003300,0xa000f000a000f000,0xc0ffc0c0c0ffc0c0,0xbf00bf00bf00bf00,0xf0fcf0fcf0fcf0fc,0x2a002a002a002a00,0x80aa80aa80aa80aa,0xdd550000dd550000,0xf4f0f4f0f4f0f4f0,0xc0ccccc0c0ccccc,0x3f0033003f003300,0xfcccf000fcccf000,0xc888c888c888c888,0x88c888c888c888c8,0xc000f000c000f000,0xaeaeaeaeaeaeaeae,0xffff0a0affff0a0a,0x8888aaaa8888aaaa,0x8a8a8a8a02020202,0xd0d0d0d000000000,0xcececececececece,0xc4c4c4c400000000,0xf5f5f5f500000000,0xcececece0a0a0a0a,0xddddcccc00000000,0xffffffff55550000,0x30303030babababa,0xffff000055550000,0x7575000075750000,0x4545454500000000,0x77770000ffff0000,0x66666666aaaaaaaa,0x2e2e2e2eaaaaaaaa,0x4444444404040404,0xfcfcfcfc00000000,0x8c8c8c8c00000000,0xfafafafaf0f0f0f0,0xa000a000a000a0,0xe0eeeee0e0eeeee,0xfa50fa50fa50fa50,0xff050000ff050000,0xfa0afa0afa0afa0a,0xffa0ff00ffa0ff00,0xff500000ff500000,0xf0500000f0500000,0xfaf00000faf0000,0xa0f0f000a0f0f0,0xf0fa00aaf0fa00aa,0xea00ea00ea00ea,0xff0affaaff0affaa,0x30f0f00030f0f0,0xff50ff00ff50ff00,0xffccccccffcccccc,0x55000000550000,0xddccddccddccddcc,0xfafaf0f0fafaf0f0,0x5050f0f05050f0f0,0xfc000000fc000000,0x3f0f33003f0f3300,0x3030000030300000,0xf3f0f3f0f3f0f3f0,0xf3f3f0f0f3f3f0f0,0xaaffaaaaaaffaaaa,0x2700270027002700,0x3afa3afa3afa3afa,0xc404c404c404c404,0xa8cca8cca8cca8cc,0xdfd50f00dfd50f00,0x2a00ff002a00ff00,0xf100f500f100f500,0xacccacccacccaccc,0x5aaa5aaa5aaa5aaa,0xff70ff70ff70ff70,0xf7f0f7f0f7f0f7f0,0xd888d888d888d888,0x7770777077707770,0x8f8f88888f8f8888,0x2a222a222a222a22,0xa000aa00a000aa00,0xdc50dc50dc50dc50,0xce000a00ce000a00,0xc0eac0eac0eac0ea,0xf500f000f500f000,0xccccc0c0ccccc0c0,0xc0c0c000c0c0c0,0x8000800080008000,0xc0000000c0000000,0x3fff00003fff0000,0xb0f0b0f0b0f0b0f0,0xbfaabfaabfaabfaa,0x1500150015001500,0xcc0c0c0ccc0c0c0c,0xf0303030f0303030,0x2aaa2a2a2aaa2a2a,0xf8f0f8f0f8f0f8f0,0xc0cc0000c0cc,0x8a0a8a0a8a0a8a0a,0xaaeeaaeeaaeeaaee,0x3232fafa3232fafa,0xdcdcdcdcdcdcdcdc,0xc3c3c3c300000000,0x28282828a8a8a8a8,0x3f3f3f3ff0f0f0f0,0xa800a800aa00aa00,0xcccccccc44440000,0xddddcccc55550000,0x8888cccc00000000,0xbabababa30303030,0xaaaaaaaa20202020,0x75750000ffff0000,0xdfdf000055550000,0xffffffff88888888,0xbbbbbbbb88888888,0xccccccccc0c0c0c0,0x3333333330303030,0xa0a0a0a000000000,0xf0f0f0f0c0c0c0c,0xafafafafa0a0a0a0,0x3f3f3f3f00000000,0x3030303000000000,0xc0c0c0c0f0f0f0f0,0x3333333322222222,0xf0f0f0f0a0a0a0a,0xa0a0a0a0f0f0f0f0,0x5f4c5f4c5f4c5f4c,0xff30ff30ff30ff30,0xfa50fa00fa50fa00,0x5f55ff005f55ff00,0x5a5afafa5a5afafa,0x5a5aaaaa5a5aaaaa,0xeeeeee00eeeeee,0xffa00000ffa00000,0xfac8ffccfac8ffcc,0xf050f000f050f00,0xf0a00000f0a00000,0xf0fa0000f0fa0000,0xfaf00aa0faf00aa,0xf0a0f000f0a0f000,0x55f500f055f500f0,0xfaf8faf8faf8faf8,0x5577000055770000,0xa2aaaaa0a2aaaaa,0xaa0aaa00aa0aaa00,0xff00f000ff00f00,0xfc00cc00fc00cc,0xff0ff000ff0ff00,0xff110000ff110000,0xeee0eee0eee0eee,0xfffafffafffafffa,0x505000005050000,0xc8fac8fac8fac8fa,0xa00ff000a00ff00,0x5040504050405040,0x7350735073507350,0x55ff000055ff0000,0xaaff0000aaff0000,0xf5f05500f5f05500,0xffaaff00ffaaff00,0x5544000055440000,0x7755330077553300,0xfc000000fc0000,0xff030000ff030000,0xfffcff00fffcff00,0xf0c00000f0c0000,0xf3f03300f3f03300,0xccfcccfcccfcccfc,0xaaaaaaa0aaaaaaa,0xbbaabbaabbaabbaa,0xbbbbaaaabbbbaaaa,0xffaaaaaaffaaaaaa,0xfff0f0f0fff0f0f0,0xcaff0000caff0000,0x8c8cccc08c8cccc,0xf0d0f000f0d0f000,0xd5f500f0d5f500f0,0x7f0f77007f0f7700,0xff2f0000ff2f0000,0xddc8ddc8ddc8ddc8,0xcafacafacafacafa,0x8cccccc08cccccc,0xaca0aca0aca0aca,0xcaeacaeacaeacaea,0xff150000ff150000,0xea0aea0aea0aea0a,0xcfc00f00cfc00f00,0xffd5ff00ffd5ff00,0xd5d0d5d0d5d0d5d0,0x3fcc3fcc3fcc3fcc,0x3f0c3f003f0c3f00,0x30f0fcfc30f0fcfc,0xc0c0ccc0c0c0ccc,0xccff0c00ccff0c00,0xcffc0ff0cffc0ff0,0xf080f080f080f080,0x8080f0f08080f0f0,0x70007000700070,0x8800ff008800ff00,0x700070007000700,0x7000770070007700,0xd800d800d800d800,0x5454505054545050,0x2a2a22222a2a2222,0xd000d000d000d0,0xd0ff0000d0ff0000,0xd000dd00d000dd00,0x22f222f222f222f2,0x22ff222222ff2222,0x2f2f22222f2f2222,0x2f222f222f222f22,0x80cc80cc80cc80cc,0xca00ca00ca00ca00,0xc8ff0000c8ff0000,0xca0aca0aca0aca0a,0xc8cc0000c8cc0000,0xf5c0f5c0f5c0f5c0,0xaff00000aff0000,0x3100f5003100f500,0xaff0a0a0aff0a0a,0xce0ace0ace0ace0a,0x8c0c8c0c8c0c8c0c,0xe0a0e0a0e0a0e0a,0xccaaccaaccaaccaa,0xdd55cc00dd55cc00,0x6a6a6a6a6a6a6a6a,0x2aff2a2a2aff2a2a,0xf020f020f020f020,0xcfcfc0c0cfcfc0c0,0xffc0c0c0ffc0c0c0,0x4000400040004000,0xffff2aaaffff2aaa,0xaaeaaaeaaaeaaaea,0xcc0c0000cc0c,0x3ff03ff03ff03ff0,0x2828282828282828,0xf2faf2faf2faf2fa,0xccf0ccf0ccf0ccf0,0xcf00cf00cf00cf0,0xbafabafabafabafa,0xffff30f0ffff30f0,0x3000ff003000ff00,0xf3003300f3003300,0xcfff0f00cfff0f00,0xd0005000d0005000,0x2f00af002f00af00,0x20f0a0f020f0a0f0,0xf2f2fafaf2f2fafa,0x888c888c888c888c,0x8c888c888c888c88,0x7070505070705050,0x7700550077005500,0xc00cc00cc00cc00c,0x8808880888088808,0x8088808880888088,0xf700f700f700f700,0x88ff888888ff8888,0xf100f100f100f100,0xf400f400f400f400,0x404040404040404,0x500050005000500,0xc0c8c0c8c0c8c0c8,0xc8c0c8c0c8c0c8c,0x8a8a0a0a8a8a0a0a,0xbabafafababafafa,0xcc00ff00cc00ff00,0xa222a222a222a222,0x808080808080808,0xf4f4f4f4f4f4f4f4,0x3f3f3f3ffcfcfcfc,0xbf00aa00ff00aa00,0x75752020ffffaaaa,0x77772222ffffaaaa,0x77777777aaaaaaaa,0xfc000000ff000000,0x65656565aaaaaaaa,0xbfbfaaaaffffaaaa,0x66666666a6a6a6a6,0x8b8b8b8b00000000,0x7474747474747474,0x8f8f8f8f88888888,0x74747474f4f4f4f4,0xb3b3b3b300000000,0x20202020a0a0a0a0,0xcececece00000000,0xc4c4c0c000000000,0x3131303031313030,0x31313030f5f5f0f0,0xf5f5f0f000000000,0xc0c0c0c040404040,0x30303030b0b0b0b0,0xdfdfcfcf55550000,0x8a8acfcf00000000,0xa2a2a2a2aaaaaaaa,0xa0a0a0a0a8a8a8a8,0x5050505054545454,0xf0f0f0ff0f0f0f0,0x3f3f3f3faaaaaaaa,0x2e2e2e2eaeaeaeae,0xbabababa00000000,0xcececececccccccc,0x8888888822222222,0x77770000f7f70000,0xdddd00005d5d0000,0x22222222eeeeeeee,0xeeeeeeee00000000,0xdfdfdfdf00000000,0x4c4c4c4c00000000,0xffffffffa0a0a0a0,0xececececa0a0a0a0,0xc8c8c8c800000000,0xcdcdcdcd00000000,0x32323232fafafafa,0xdcdcdcdc50505050,0xcccccccceeeeeeee,0xf0f0f0f0fafafafa,0xf0f0f0f050505050,0x303030300000000,0xf0f0f0f0c0c0c0c0,0xf3f3f3f3f0f0f0f0,0xfcfcfcfccccccccc,0xafafafafaaaaaaaa,0xbbbbbbbbaaaaaaaa,0xddddddddcccccccc,0xf0f0f0f0a0a0a0a0,0xec00ec00ec00ec,0xa000a000a000a,0xa2afaea0a2afaea,0xff0e0e0eff0e0e0e,0xf0fe00eef0fe00ee,0xe0eeee00e0eeee,0xee0e0e0eee0e0e0e,0xeee0e0e0eee0e0e,0xfac80000fac80000,0x537000005370000,0xfa0afafafa0afafa,0xffcdffccffcdffcc,0x5555550055555500,0xf0f0f000f0f0f000,0xaf8cffccaf8cffcc,0xaf8c0000af8c0000,0x5073000050730000,0xfad8fad8fad8fad8,0xafa0af00afa0af00,0xf2a0f2a0f2a0f2a,0xf5c4f0c0f5c4f0c0,0xa080f0c0a080f0c0,0xf05ff000f05ff00,0x5070003050700030,0xf5d5f0c0f5d5f0c0,0xfaf80000faf80000,0x5070000050700000,0xaf8f0000af8f0000,0xa080f0f0a080f0f0,0x5570557055705570,0xfaf8aa88faf8aa88,0xaf8faa88af8faa88,0x5f4cffcc5f4cffcc,0xfac8aa88fac8aa88,0xaf8caa88af8caa88,0xa0ec00cca0ec00cc,0xfa0afaaafa0afaaa,0xaa5aaa5aaa5aaa5a,0xafa00f00afa00f00,0x3f300f003f300f00,0x5f50ff005f50ff00,0xafa0ff00afa0ff00,0xe000e000e000e0,0xe0e00000e0e00000,0xff0eff0eff0eff0e,0xf1f10000f1f10000,0xee000000ee0000,0xee0eee0eee0eee0e,0xf200f200f200f2,0xffddff00ffddff00,0xff5fff00ff5fff00,0x504050405040504,0xfeccfeccfeccfecc,0xfa000000fa0000,0xfafafa00fafafa,0xff0a0a0aff0a0a0a,0xaf000000af0000,0xefccefccefccefcc,0xff505050ff505050,0xfaf00000faf00000,0x50f0000050f00000,0xaf0f0000af0f0000,0xfaf0aa00faf0aa00,0xaf0faa00af0faa00,0xf5f00000f5f00000,0xa0f00000a0f00000,0xfa00f000fa00f0,0xff50fff0ff50fff0,0xf500f000f500f0,0xa000f000a000f0,0xeeccffcceeccffcc,0x300ff000300ff00,0xfcfcfc00fcfcfc,0xff300000ff300000,0xffcfff00ffcfff00,0xafaeafaeafaeafae,0xffeeaaaaffeeaaaa,0xfffcf0f0fffcf0f0,0xf3f00000f3f00000,0xf300f000f300f0,0xeaeafafaeaeafafa,0xffc0fff0ffc0fff0,0xf030f000f030f000,0xfffcccccfffccccc,0xffcfccccffcfcccc,0xa0aa0000a0aa0000,0x3033000030330000,0xfa00aa00fa00aa,0xff30ff00ff30ff00,0xfaaaaaaafaaaaaaa,0xfcccccccfccccccc,0xaaa0aa00aaa0aa00,0x5550550055505500,0xaf00aa00af00aa,0xfcccffccfcccffcc,0xaafafafaaafafafa,0xaa0a0a0aaa0a0a0a,0xccfcfcfcccfcfcfc,0xfaaafafafaaafafa,0xff22ff22ff22ff22,0xff33ff00ff33ff00,0x30003000300030,0xaa000000aa0000,0x33000000330000,0xd5f51500d5f51500,0x8f708f708f708f70,0x87f087f087f087f0,0xd8ff0000d8ff0000,0xda0ada0ada0ada0a,0x2fd02fd02fd02fd0,0xa500a500a500a500,0xcaff0a0acaff0a0a,0xcfee0faacfee0faa,0xffff2aeaffff2aea,0xd5150000d5150000,0xff3f2a2aff3f2a2a,0xc0ff002ac0ff002a,0xf0ff202af0ff202a,0xffd53f00ffd53f00,0xd5d51500d5d51500,0xff0f2a0aff0f2a0a,0xd5c4d500d5c4d500,0xffff2afaffff2afa,0xd5050000d5050000,0xff2f2a2aff2f2a2a,0xffff3fc0ffff3fc0,0xc03f0000c03f0000,0x6aaa6aaa6aaa6aaa,0xff3f3f00ff3f3f00,0x95aa95aa95aa95aa,0xd5ff1500d5ff1500,0xff0f3f00ff0f3f00,0xc3ff0000c3ff0000,0xd5c4d5c0d5c4d5c0,0xffff3cf0ffff3cf0,0xc30f0000c30f0000,0x3000fc003000fc00,0x2a0aeafa2a0aeafa,0xf3cc3300f3cc3300,0x3300f3cc3300f3cc,0x30ccf00030ccf000,0x4c4c4ccc4c4c4ccc,0x2a2a2aaa2a2a2aaa,0x2a2a2a222a2a2a22,0x2888288828882888,0x1444144414441444,0xcc0cccc0cc0cccc,0x80ff808080ff8080,0xff8f0000ff8f0000,0x70fc70fc70fc70fc,0x7f707f707f707f70,0x7f7f70707f7f7070,0x70ff707070ff7070,0x7000707070007070,0x8f0f88008f0f8800,0xf8ff0000f8ff0000,0x7f0c7f0c7f0c7f0c,0x77f077f077f077f0,0x77ff770077ff7700,0xd8d80000d8d80000,0x2727000027270000,0xd080d080d080d080,0x7474707074747070,0x7744770077447700,0x2722272227222722,0x8f0088008f008800,0x2727222227272222,0x8000880080008800,0x80f0808080f08080,0xe444e444e444e444,0xffff2f00ffff2f00,0xd0ffd0d0d0ffd0d0,0xd000d0d0d000d0d0,0xf2ff0000f2ff0000,0xdfdd0f00dfdd0f00,0xd0dd0000d0dd0000,0x2f0022002f002200,0xec00a000ec00a000,0xd8d85050d8d85050,0xcd000500cd000500,0xcdcc0500cdcc0500,0xc400c4c4c400c4c4,0xfdccf500fdccf500,0xc400ccccc400cccc,0xcaca0a0acaca0a0a,0xce000a00ce000a,0xf5c4f500f5c4f500,0x7f507f507f507f50,0xdc005000dc005000,0xef00af00ef00af00,0xac8cac8cac8cac8c,0xe0c0a000e0c0a000,0xc0d50000c0d50000,0xcfce0f0acfce0f0a,0x3faa3faa3faa3faa,0xcfaacfaacfaacfaa,0xc044c044c044c044,0xc0c40000c0c40000,0xc0a0c0a0c0a0c0a0,0xc0aac0aac0aac0aa,0xcaa0caa0caa0caa,0x3530353035303530,0xc4f0c4f0c4f0c4f0,0x75f075f075f075f0,0xd5f0d5f0d5f0d5f0,0xd0c05000d0c05000,0x7530f5f07530f5f0,0x8000c0008000c000,0x7f003f007f003f00,0x7000300070003000,0x8f00cf008f00cf00,0x70f030f070f030f0,0x80f0c0f080f0c0f0,0x3535303035353030,0xc400c000c400c000,0x3b003f003b003f00,0xc4f5c0f0c4f5c0f0,0x4ccc0ccc4ccc0ccc,0x80a0c0f080a0c0f0,0x2a003f002a003f00,0x8a00cf008a00cf00,0xd500c000d500c000,0xd555c000d555c000,0x7f553f007f553f00,0x7500300075003000,0xd050c000d050c000,0x75f530f075f530f0,0x7050300070503000,0xd5f5c0f0d5f5c0f0,0xc444c000c444c000,0x5ddd0ccc5ddd0ccc,0x7f407f407f407f40,0x8f808f808f808f80,0x2222eaea2222eaea,0xfa2afa2afa2afa2a,0x2f2a2f2a2f2a2f2a,0x2f2f2a2a2f2f2a2a,0xff2a2a2aff2a2a2a,0x3cfc3cfc3cfc3cfc,0xeaaaaaaaeaaaaaaa,0x2aaaaaaa2aaaaaaa,0xfc00fc00fc00fc0,0xd5ff0000d5ff0000,0xeaff0000eaff0000,0x3fff3f003fff3f00,0x3c003c003c003c00,0xc300c300c300c300,0x2e2e2a2a2e2e2a2a,0x3c0c3c0c3c0c3c0c,0xc0cf0000c0cf0000,0xeaaaeaeaeaaaeaea,0x3300ff0c3300ff0c,0xf3c0f300f3c0f300,0xac0cac0cac0cac0c,0xfc0c0c0cfc0c0c0c,0x8afa8afa8afa8afa,0x8aff8a8a8aff8a8a,0x66aa66aa66aa66aa,0x74f074f074f074f0,0x88f088f088f088f0,0x2eaa2eaa2eaa2eaa,0xeaa0eaa0eaa0eaa,0x2faa2faa2faa2faa,0x2faf22aa2faf22aa,0xceaaceaaceaaceaa,0x30cc30cc30cc30cc,0xa0cca0cca0cca0cc,0x8faa8faa8faa8faa,0x8faf88aa8faf88aa,0xeafaaaaaeafaaaaa,0xe000a000e000a000,0xeee0aaa0eee0aaa,0xf200fa00f200fa00,0xf222faaaf222faaa,0x2f22afaa2f22afaa,0x888888cc888888cc,0xfcc0f000fcc0f00,0xa080a000a080a000,0xa2a0aaa0a2a0aaa,0xc0c0c000c0c0c000,0xc0c0c0ccc0c0c0cc,0xceee0aaaceee0aaa,0x8a880a008a880a00,0xaaaceee0aaaceee,0x7000500070005000,0x8f00af008f00af00,0x80f0a0f080f0a0f0,0xcaaacaaacaaacaaa,0xcf0fc000cf0fc000,0x5700570057005700,0xa0e0a0e0a0e0a0e0,0xae00ae00ae00ae00,0xcff0cff0cff0cff0,0x3f0f30003f0f3000,0xcffccffccffccffc,0xf00f0000f00f0000,0xd5dd0000d5dd0000,0x4ccc44cc4ccc44cc,0x2aaa22aa2aaa22aa,0x8aaa88aa8aaa88aa,0x7070000070700000,0x8f8f00008f8f0000,0x7700000077000000,0x88ff000088ff0000,0x7272727272727272,0x7722772277227722,0xe4e4e4e4e4e4e4e4,0xf200f200f200f200,0xd0d00000d0d00000,0x2f2f00002f2f0000,0xd000d000d000d00,0xdd000000dd000000,0xf222f222f222f222,0xddd0ddd0ddd0ddd0,0xb000b000b000b000,0x4c004c004c004c00,0xececa0a0ececa0a0,0xc8c80000c8c80000,0x3737000037370000,0xcdcd0000cdcd0000,0x32fa32fa32fa32fa,0xfefefafafefefafa,0xc8c8fafac8c8fafa,0xace0ace0ace0ace,0xa0acece0a0acece,0xdcdc0000dcdc0000,0x8c8c00008c8c0000,0x7373000073730000,0x1010505010105050,0x7373505073735050,0xc8c0c8c0c8c0c8c0,0x55aa55aa55aa55aa,0xeac0eac0eac0eac0,0x40c040c040c040c0,0xeeccaa00eeccaa00,0xcf8acf8acf8acf8a,0x3070307030703070,0x88cccc0088cccc,0xcae0cae0cae0cae,0xccee00aaccee00aa,0xaaccee00aaccee,0xddcc0000ddcc0000,0x88cc000088cc0000,0x7733000077330000,0x7530753075307530,0x1100550011005500,0x7733550077335500,0xc8c8c0c0c8c8c0c0,0x8c8c0c0c8c8c0c0c,0x7575303075753030,0xaa2aaa2aaa2aaa2a,0x3f0000003f000000,0xcfc0cfc0cfc0cfc,0x3ff000003ff0000,0xfc00fcfcfc00fcfc,0xaa08aa08aa08aa08,0xff0c0000ff0c0000,0xa200a200a200a200,0xf3000000f3000000,0xcccc0c0ccccc0c0c,0xcff0c0c0cff0c0c,0x4500450045004500,0xcf000000cf000000,0x30ff303030ff3030,0xe0a0e0a0e0a0e0a0,0xf3fff0f0f3fff0f0,0xc000f0f0c000f0f0,0xc00cc000c00cc00,0xa020a020a020a020,0x4050405040504050,0x3000f0003000f00,0xaa88aa00aa88aa00,0xf300f000f300f000,0xf333f000f333f000,0x3f330f003f330f00,0x5444544454445444,0xaeeeaeeeaeeeaeee,0xf3330000f3330000,0xa000aaaaa000aaaa,0xc000ccccc000cccc,0x8880888088808880,0x2232223222322232,0xcfcc0000cfcc0000,0x3f3300003f330000,0xc8c88888c8c88888,0xf5005500f5005500,0x8c8c88888c8c8888,0x8080888880808888,0x3000330030003300,0xcc888888cc888888,0xf0505050f0505050,0xccc0c0c0ccc0c0c0,0x88cc888888cc8888,0x8800888888008888,0xc000c0c0c000c0c,0x30f0303030f03030,0xc0ccc0c0c0ccc0c0,0xa000a0a0a000a0a0,0xccc0c0c0ccc0c0c,0x3000303030003030,0xbb00bb00bb00bb00,0xa000a000a000a00,0x44cc44cc44cc44cc,0xcc44cc44cc44cc44,0x4444cccc4444cccc,0x5500ff005500ff00,0xaa22aa22aa22aa22,0xa0aaa0aaa0aaa0aa,0xa0a0aaaaa0a0aaaa,0xaaaaaa00aaaaaa,0xaa00aaaaaa00aaaa,0x2c2c2c2ca8a8a8a8,0x3c3c0000ffff0000,0xf0f0f0f060606060,0xdddd8888dddd8888,0xffffaaaa55550000,0x55550000ffffaaaa,0xdfdf8a8a55550000,0xdddd888855550000,0x75757575fcfcfcfc,0x8282828202020202,0x8e8e8e8e0c0c0c0c,0x828282820a0a0a0a,0x2f2f2f2fa2a2a2a2,0x30303030f8f8f8f8,0x70707070fcfcfcfc,0x3333333388888888,0xffffffff66666666,0x9999999900000000,0x6666666622222222,0xcfcfcfcf44444444,0xd0d0c0c000000000,0x8f8fcfcf00000000,0xcececfcf00000000,0xcfcfcfcf45450000,0xc0c0c0c040400000,0x30303030b0b0f0f0,0x8c8ccccc0c0c0c0c,0xd0d0c0c050500000,0x70703030f0f0f0f0,0x1515000055550000,0x73737373f0f0f0f0,0x30303030aaaaaaaa,0xc0c0c0c050505050,0x75757575f0f0f0f0,0x5400540055005500,0x74747474f0f0f0f0,0x77777777cccccccc,0x77777777f0f0f0f0,0xc0c0c0c0c8c8c8c8,0xd5d5000055550000,0x88888888c8c8c8c8,0x75750000f5f50000,0x2222222288888888,0x888888880a0a0a0a,0x5f5f000057570000,0x7777000057570000,0x7f7f7f7f00000000,0xf8f8f8f800000000,0xb8b8b8b8b8b8b8b8,0x7777777744444444,0x7777777770707070,0x88888888f8f8f8f8,0xeeeeeeee0e0e0e0e,0xfd00fd00fd00fd00,0xfdfdfdfd00000000,0x20202020f0f0f0f0,0x22222222f2f2f2f2,0x4f4f4f4f00000000,0xbbbbbbbbb0b0b0b0,0x44444444f4f4f4f4,0x4f4f4f4f44444444,0xecececec00000000,0x4c4c4c4ccccccccc,0x80808080cccccccc,0x5c5c5c5c5c5c5c5c,0xacacacacacacacac,0x8080808000000000,0x5f5f5f5f4c4c4c4c,0xa0a0a0a0ecececec,0xb3b3b3b3a0a0a0a0,0x5f5f5f5f50505050,0xc4c4c4c4cccccccc,0xf500f500ff00ff00,0xdcdcdcdc00000000,0x8c8c8c8c,0x7373737300000000,0x2323232300000000,0x40404040cccccccc,0xafafafaf8c8c8c8c,0x50505050dcdcdcdc,0x7373737350505050,0xd0d0c0c0d0d0c0c0,0xd0d0c0c0d0d0c0c,0xddddcccc,0xf8f8fcfcf8f8fcfc,0x7777333300000000,0xececfcfcececfcfc,0x4c4c0c0c4c4c0c0c,0x5f5f0f0f00000000,0x3333333311110000,0xf0f0f0f050500000,0xf0f0f0f05050000,0xeeeeffffcccccccc,0x44440000cccccccc,0xfafafffff0f0f0f0,0x50500000f0f0f0f0,0xc8c8c8c8c0c0c0c0,0x3232323230303030,0xdcdcdcdcfcfcfcfc,0x54545454fcfcfcfc,0xaeaeaeae0c0c0c0c,0xcfcfcfcf8a8a8a8a,0xc0c0c0c080808080,0x3030303070707070,0x4c4c4c4c0c0c0c0c,0xa8a8a8a8fcfcfcfc,0x5d5d5d5d0c0c0c0c,0x7575757530303030,0xd5d5d5d500000000,0x5757000057570000,0x5757575700000000,0xa8a8a8a8aaaaaaaa,0x5d5d00005d5d0000,0x5d5d5d5d00000000,0x7575757500000000,0xe0e0e0e0a0a0a0a0,0xf2f2f2f2fafafafa,0xb0b0b0b0f0f0f0f0,0xeaeaeaeaaaaaaaaa,0xa8a8a8a8a0a0a0a0,0xbabababafafafafa,0x7777000055550000,0xc4c4c4c444444444,0x444444444c4c4c4c,0x44444444c4c4c4c4,0x88888888a8a8a8a8,0x4444444454545454,0x5f5f000055550000,0x4c4c4c4c44444444,0x2020202020202020,0x202020202020202,0x2222222200000000,0xfafafafa00000000,0xa0a0a0a00000000,0xf5f5f5f5f0f0f0f0,0xaaaaaaaa88888888,0xa0a0a0aaaaaaaaa,0xaaaaaaaaa0a0a0a0,0xaaaaaaaa0a0a0a0a]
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

def s1_T:Nat:=0x2828282828282828
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[8,32]
def s1_QM:List Nat:=[1,2,4,16,64,0x80]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 63 2 6 64 65 0xfff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 2 1 [1]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0x2e2e2e2e2e2e2e2e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,32]
def s2_QM:List Nat:=[1,16,64,0x80]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 0x1111 0xffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (_:Nat):Nat×Nat:=(65536,65536)
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 0 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T:Nat:=0x28c828c828c828c8
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xa0a0a0a0a0a0a0a0,3,[1,3],false):=mkSlice (w:=5) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xaa00aa00aa00aa00,3,[1,2],false):=mkSlice (w:=9) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_3:SliceProp true s3_R s3_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s3_B s2_B s2_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaa00aa00aa00aa00,3,[1,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
 · exact s3_s_3
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[8,64,0x80,0x800,0x2000]
def s3_QM:List Nat:=[1,2,4,16,32,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 4 4 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (10,7) else (4,7)) else (65541,6)) else (bif bt v 5 then (65540,6) else (14,6))) else (bif bt v 4 then (bif bt v 5 then (8,6) else (6,6)) else (65544,5))) else (bif bt v 3 then (65539,4) else (2,4))) else (bif bt v 2 then (65538,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (3,3) else (1,3)) else (0,2)))
def s3s:=Packed.states g_in4 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_2:=s3s 1 [0x218330]
set_option maxHeartbeats 0 in
theorem s3_l_2:LevelN true s3_T 2 s3_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 4 [0]) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide+kernel)
def s3_x_2:=toC16 s3_d_2
set_option maxHeartbeats 0 in
theorem s3_n_2:1=s3_d_2.length:=rfl
def s3_d_3:=s3s 11 [0x4c00231783c0010e32,0xda3c01c118004c8c42,0xf09820d91280ec461,0x38d91280183260]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=1) (nx:=s3_x_2) (s3h 4 4 [0x1f84]) s3_cfg s3_l_2 s3_n_2 rfl (by decide+kernel)
def s3_x_3:=toC16 s3_d_3
set_option maxHeartbeats 0 in
theorem s3_n_3:11=s3_d_3.length:=rfl
def s3_d_4:=s3s 16 [0x5941f2c3e387810e2e,0xc0f8558f8004460011,0x7c004193f61f00309d,0xc89c24c013802c4ec8,0xe32700]
set_option maxHeartbeats 0 in
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nl:=11) (nx:=s3_x_3) (s3h 44 4 [0x6e10e9051fd9accd84,0xc884b877203e1fe042,0x7ff77]) s3_cfg s3_l_3 s3_n_3 rfl (by decide+kernel)
def s3_x_4:=toC16 s3_d_4
set_option maxHeartbeats 0 in
theorem s3_n_4:16=s3_d_4.length:=rfl
def s3_d_5:=s3s 9 [0xc1f503e087e00f921f,0x342e005c00f8418f8]
set_option maxHeartbeats 0 in
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nl:=16) (nx:=s3_x_4) (s3h 114 4 [0x953019819d98698d36,0x523b150e54331a6d79,0x9d3b2f014b18e87358,0xabcb10c34d1c95e20b,0x2891e91be6f8e5d688,0x5526a0a53e1cf5448]) s3_cfg s3_l_4 s3_n_4 rfl (by decide+kernel)
def s3_x_5:=toC16 s3_d_5
set_option maxHeartbeats 0 in
theorem s3_n_5:9=s3_d_5.length:=rfl
def s3_d_6:=s3s 1 [15]
set_option maxHeartbeats 0 in
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nl:=9) (nx:=s3_x_5) (s3h 19 4 [0xa44e91c0de61421]) s3_cfg s3_l_5 s3_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T:Nat:=0xe8e8e8e8e8e8e8e8
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
def s4_Z:List SliceD:=[]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[3,5,6,7],[0,1,2,4])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide+kernel)
def s4_PM:List Nat:=[8,32,64,0x80]
def s4_QM:List Nat:=[1,2,4,16]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 0x1111 0xffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (_:Nat):Nat×Nat:=(65536,65536)
def s4s:=Packed.states g_in3 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [7]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 0 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0xae80ae80ae80ae8
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s5_B s0_B s0_L (by decide+kernel)
theorem s5_s_1:SliceProp true s5_R s5_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s5_B s4_B s4_L (by decide+kernel)
theorem s5_s_2:SliceProp true s5_R s5_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s5_B s1_B s1_L (by decide+kernel)
theorem s5_s_3:SliceProp true s5_R s5_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s5_B s2_B s2_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s5_s_0
 · exact s5_s_1
 · exact s5_s_2
 · exact s5_s_3
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[3,5,6,7,9,11],[0,1,2,4,8,10,12,13,14,15])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[8,32,64,0x80,0x200,0x800]
def s5_QM:List Nat:=[1,2,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 4 4 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (14,7) else (11,7)) else (bif bt v 6 then (8,7) else (7,7))) else (bif bt v 5 then (65538,6) else (31,6))) else (bif bt v 4 then (bif bt v 5 then (13,6) else (10,6)) else (bif bt v 5 then (9,6) else (4,6)))) else (bif bt v 3 then (bif bt v 4 then (65544,5) else (65541,5)) else (bif bt v 4 then (65540,5) else (65539,5)))) else (bif bt v 2 then (65537,3) else (3,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (0,3)) else (1,2)))
def s5s:=Packed.states g_in4 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 2 [0x2031cd182099a21]
set_option maxHeartbeats 0 in
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 4 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide+kernel)
def s5_x_2:=toC16 s5_d_2
set_option maxHeartbeats 0 in
theorem s5_n_2:2=s5_d_2.length:=rfl
def s5_d_3:=s5s 12 [0x8a098ead08e8d0a22c,0x6bd19080e5251098d1,0x1e0a534462111a3144,0x80a534622271a310c7,0x4063960]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=2) (nx:=s5_x_2) (s5h 4 4 [0xba3d]) s5_cfg s5_l_2 s5_n_2 rfl (by decide+kernel)
def s5_x_3:=toC16 s5_d_3
set_option maxHeartbeats 0 in
theorem s5_n_3:12=s5_d_3.length:=rfl
def s5_d_4:=s5s 29 [0xe3423a34298b53222e,0x315884c5a6ca3e5a23,0x2d18f8728fa6345761,0x576111588445a8bd17,0xbd1384c8f8a28fa234,0xf88344e82a3e4f63e6,0x344a202f4b42947e70,0xd31f1014a5a2271688,0x4947ec1a272]
set_option maxHeartbeats 0 in
theorem s5_l_4:LevelN true s5_T 4 s5_d_4:=levelStep_fast (nl:=12) (nx:=s5_x_3) (s5h 70 4 [0x29f4b671c68c8eb0f4,0x760927423979c297ea,0xf156d73fb024ff04d5,0x18ff31d]) s5_cfg s5_l_3 s5_n_3 rfl (by decide+kernel)
def s5_x_4:=toC16 s5_d_4
set_option maxHeartbeats 0 in
theorem s5_n_4:29=s5_d_4.length:=rfl
def s5_d_5:=s5s 10 [0x81f6c3fe87d10fa61f,0xfd81f743a207440fa,13]
set_option maxHeartbeats 0 in
theorem s5_l_5:LevelN true s5_T 5 s5_d_5:=levelStep_fast (nl:=29) (nx:=s5_x_4) (s5h 164 4 [0xed51a1d2360deaaa95,0x6d54acd0e91b0af43,0xea8344d1fc6aef6fcd,0x46834c3334520f4ca5,0xb527732789c52f58e2,0xfd49a59889b3152d4f,0xe3816eaead798b7a22,0x6fc3c313aa57cf9940,0xf18ab2578b3d]) s5_cfg s5_l_4 s5_n_4 rfl (by decide+kernel)
def s5_x_5:=toC16 s5_d_5
set_option maxHeartbeats 0 in
theorem s5_n_5:10=s5_d_5.length:=rfl
def s5_d_6:=s5s 1 [15]
set_option maxHeartbeats 0 in
theorem s5_l_6:LevelN true s5_T 6 s5_d_6:=levelStep_fast (nl:=10) (nx:=s5_x_5) (s5h 22 4 [0x1b0bb65d52a85559a]) s5_cfg s5_l_5 s5_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T:Nat:=0x8e8e8e8e8e8e8e8e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
def s6_Z:List SliceD:=[]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=fun _ h=>by cases h
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,7],[0,4,5,6])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide+kernel)
def s6_PM:List Nat:=[2,4,8,0x80]
def s6_QM:List Nat:=[1,16,32,64]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 0x1111 0xffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (_:Nat):Nat×Nat:=(65536,65536)
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [7]
set_option maxHeartbeats 0 in
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 0 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T:Nat:=0xacacacacacacacac
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
def s7_Z:List SliceD:=[]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=fun _ h=>by cases h
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide+kernel)
def s7_PM:List Nat:=[4,8,32,0x80]
def s7_QM:List Nat:=[1,2,16,64]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 0x1111 0xffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (_:Nat):Nat×Nat:=(65536,65536)
def s7s:=Packed.states g_in3 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_2:=s7s 1 [7]
set_option maxHeartbeats 0 in
theorem s7_l_2:LevelN true s7_T 2 s7_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 0 [0]) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T:Nat:=0x8ac08ac08ac08ac
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0xcccccccccccccccc,4,[2,3,0],true):=mkSlice (w:=2) s8_B s6_B s6_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s8_B s2_B s2_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xff00ff00ff00ff,3,[0,1,2],false):=mkSlice (w:=0) s8_B s7_B s7_L (by decide+kernel)
def s8_Z:List SliceD:=[(0xcccccccccccccccc,4,[2,3,0],true),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7,11],[0,1,4,6,8,9,10,12,13,14,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[4,8,32,0x80,0x800]
def s8_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 3 3 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (65540,4)) else (bif bt v 3 then (65538,4) else (4,4))) else (bif bt v 2 then (65541,3) else (2,3))) else (bif bt v 1 then (bif bt v 2 then (1,3) else (0,3)) else (65537,2)))
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_2:=s8s 2 [0xb4d014072a021]
set_option maxHeartbeats 0 in
theorem s8_l_2:LevelN true s8_T 2 s8_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 3 [0]) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide+kernel)
def s8_x_2:=toC16 s8_d_2
set_option maxHeartbeats 0 in
theorem s8_n_2:2=s8_d_2.length:=rfl
def s8_d_3:=s8s 8 [0x8a43945d320291a31d,0xd31e4068a6c2029408,0xa11d2]
set_option maxHeartbeats 0 in
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nl:=2) (nx:=s8_x_2) (s8h 4 3 [0x1814]) s8_cfg s8_l_2 s8_n_2 rfl (by decide+kernel)
def s8_x_3:=toC16 s8_d_3
set_option maxHeartbeats 0 in
theorem s8_n_3:8=s8_d_3.length:=rfl
def s8_d_4:=s8s 6 [0x81f403be87d10fa61f,0xd0fd]
set_option maxHeartbeats 0 in
theorem s8_l_4:LevelN true s8_T 4 s8_d_4:=levelStep_fast (nl:=8) (nx:=s8_x_3) (s8h 17 3 [0xa88ae3c29a5827a]) s8_cfg s8_l_3 s8_n_3 rfl (by decide+kernel)
def s8_x_4:=toC16 s8_d_4
set_option maxHeartbeats 0 in
theorem s8_n_4:6=s8_d_4.length:=rfl
def s8_d_5:=s8s 1 [15]
set_option maxHeartbeats 0 in
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nl:=6) (nx:=s8_x_4) (s8h 18 3 [0xf90b43ac638c3a]) s8_cfg s8_l_4 s8_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T:Nat:=0xe8aae8aae8aae8aa
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s9_B s4_B s4_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s9_s_0
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,7,11,13,14,15],[0,2,4,6,8,9,10,12])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[2,8,32,0x80,0x800,0x2000,0x4000,0x8000]
def s9_QM:List Nat:=[1,4,16,64,0x100,0x200,0x400,0x1000]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65541,5) else (65540,5)) else (65538,4)) else (65537,3)) else (0,2)) else (65544,1))
def s9s:=Packed.states g_in4 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 15 [0xc4146e90bca1b0dd1b,0x8c74684746945c5946,0x5cb5474204748bc5c6,0xab17095176c08a451c,0]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
def s9_x_3:=toC16 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3:15=s9_d_3.length:=rfl
def s9_d_4:=s9s 12 [0x3f707e00f84b8f921f,0xf043e907d10f981f4c,0xa07d00fb61]
set_option maxHeartbeats 0 in
theorem s9_l_4:LevelN true s9_T 4 s9_d_4:=levelStep_fast (nl:=15) (nx:=s9_x_3) (s9h 16 1 [0x6b43ed122]) s9_cfg s9_l_3 s9_n_3 rfl (by decide+kernel)
def s9_x_4:=toC16 s9_d_4
set_option maxHeartbeats 0 in
theorem s9_n_4:12=s9_d_4.length:=rfl
def s9_d_5:=s9s 1 [15]
set_option maxHeartbeats 0 in
theorem s9_l_5:LevelN true s9_T 5 s9_d_5:=levelStep_fast (nl:=12) (nx:=s9_x_4) (s9h 10 1 [0x3ba3d0]) s9_cfg s9_l_4 s9_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T:Nat:=0x808e808e808e808e
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s10_B s6_B s6_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xcccccccccccccccc,3,[3,2,0],true):=mkSlice (w:=2) s10_B s2_B s2_L (by decide+kernel)
theorem s10_s_2:SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s10_B s2_B s2_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false),(0xcccccccccccccccc,3,[3,2,0],true),(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
 · exact s10_s_2
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,7,15],[0,4,5,6,8,9,10,11,12,13,14])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,4,8,0x80,0x8000]
def s10_QM:List Nat:=[1,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 3 3 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65540,5) else (65538,5)) else (65544,4)) else (bif bt v 3 then (65539,4) else (4,4))) else (bif bt v 2 then (65541,3) else (2,3))) else (bif bt v 1 then (bif bt v 2 then (1,3) else (0,3)) else (65537,2)))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_2:=s10s 2 [0x2c0df915814921]
set_option maxHeartbeats 0 in
theorem s10_l_2:LevelN true s10_T 2 s10_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 3 [0]) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide+kernel)
def s10_x_2:=toC16 s10_d_2
set_option maxHeartbeats 0 in
theorem s10_n_2:2=s10_d_2.length:=rfl
def s10_d_3:=s10s 8 [0x88c52476c26232d117,0x637e3d60111fc17b08,0x58404]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=2) (nx:=s10_x_2) (s10h 4 3 [0x1814]) s10_cfg s10_l_2 s10_n_2 rfl (by decide+kernel)
def s10_x_3:=toC16 s10_d_3
set_option maxHeartbeats 0 in
theorem s10_n_3:8=s10_d_3.length:=rfl
def s10_d_4:=s10s 6 [0x1f043e887d30f921f,0x2c0ba]
set_option maxHeartbeats 0 in
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nl:=8) (nx:=s10_x_3) (s10h 17 3 [0x120a5529b910f846]) s10_cfg s10_l_3 s10_n_3 rfl (by decide+kernel)
def s10_x_4:=toC16 s10_d_4
set_option maxHeartbeats 0 in
theorem s10_n_4:6=s10_d_4.length:=rfl
def s10_d_5:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nl:=6) (nx:=s10_x_4) (s10h 19 3 [0xb40bd631f4421d8]) s10_cfg s10_l_4 s10_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T:Nat:=0xeee2eee2eee2eee2
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s11_B s7_B s7_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s11_QM:List Nat:=[1,4,8,16,0x100,0x1000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (_:Nat):Nat×Nat:=(65541,65541)
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 1 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0xa8aca8aca8aca8ac
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,32,0x80,0x800,0x2000,0x8000]
def s12_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (_:Nat):Nat×Nat:=(65536,65536)
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [15]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 0 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T:Nat:=0x6a6a6a6a6a6a6a6a
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s13_B s0_B s0_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[2,8,32,64]
def s13_QM:List Nat:=[1,4,16,0x80]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 1 15 4 4 16 0x1111 0xffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s13s:=Packed.states g_in3 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [7]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 2 1 [1]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T:Nat:=0x3e3e3e3e3e3e3e3e
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s14_B s0_B s0_L (by decide+kernel)
def s14_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,4,8,16,32]
def s14_QM:List Nat:=[1,64,0x80]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 1 7 5 3 8 0x1249 0x7fff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s14s:=Packed.states g_in3 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [7]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 2 1 [1]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T:Nat:=0x2c2c2c2c2c2c2c2c
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s15_B s0_B s0_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[4,8,32]
def s15_QM:List Nat:=[1,2,16,64,0x80]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 31 3 5 32 0x421 0x7fff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s15s:=Packed.states g_in3 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 1 [7]
set_option maxHeartbeats 0 in
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s15h 2 1 [1]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T:Nat:=0xae8facc0ae8facc
def s16_R:List Nat:=[0,1,2,3,4]
def s16_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,8,12),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s16_B s0_B s0_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s16_B s4_B s4_L (by decide+kernel)
theorem s16_s_2:SliceProp true s16_R s16_T (0x2222000022220000,3,[2,3],false):=mkSlice (w:=17) s16_B s0_B s0_L (by decide+kernel)
theorem s16_s_3:SliceProp true s16_R s16_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false):=mkSlice (w:=5) s16_B s14_B s14_L (by decide+kernel)
theorem s16_s_4:SliceProp true s16_R s16_T (0x4444444444444444,4,[3,4,2],true):=mkSlice (w:=2) s16_B s6_B s6_L (by decide+kernel)
theorem s16_s_5:SliceProp true s16_R s16_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s16_B s2_B s2_L (by decide+kernel)
theorem s16_s_6:SliceProp true s16_R s16_T (0x3030303030303030,4,[0,3,4],false):=mkSlice (w:=4) s16_B s15_B s15_L (by decide+kernel)
theorem s16_s_7:SliceProp true s16_R s16_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s16_B s14_B s14_L (by decide+kernel)
theorem s16_s_8:SliceProp true s16_R s16_T (0xf0f00000f0f,3,[0,1,3],false):=mkSlice (w:=0) s16_B s7_B s7_L (by decide+kernel)
theorem s16_s_9:SliceProp true s16_R s16_T (0x555500005555,3,[2,1,3],false):=mkSlice (w:=0) s16_B s7_B s7_L (by decide+kernel)
theorem s16_s_10:SliceProp true s16_R s16_T (0xff00ff00ff00ff,6,[1,0,2,4],false):=mkSlice (w:=0) s16_B s9_B s9_L (by decide+kernel)
theorem s16_s_11:SliceProp true s16_R s16_T (0x2222222222222222,4,[3,2,4],false):=mkSlice (w:=1) s16_B s13_B s13_L (by decide+kernel)
theorem s16_s_12:SliceProp true s16_R s16_T (0x5555555555555555,6,[2,1,3,4],false):=mkSlice (w:=0) s16_B s8_B s8_L (by decide+kernel)
theorem s16_s_13:SliceProp true s16_R s16_T (0xcccccccccccccccc,6,[3,4,2,0],true):=mkSlice (w:=2) s16_B s10_B s10_L (by decide+kernel)
theorem s16_s_14:SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s16_B s12_B s12_L (by decide+kernel)
theorem s16_s_15:SliceProp true s16_R s16_T (0xffff0000ffff,4,[1,3,0,2],false):=mkSlice (w:=0) s16_B s11_B s11_L (by decide+kernel)
theorem s16_s_16:SliceProp true s16_R s16_T (0xffff0000ffff0000,7,[0,1,2,3],false):=mkSlice (w:=16) s16_B s5_B s5_L (by decide+kernel)
theorem s16_s_17:SliceProp true s16_R s16_T (0x3333333333333333,7,[0,3,2,4],false):=mkSlice (w:=0) s16_B s3_B s3_L (by decide+kernel)
theorem s16_s_18:SliceProp true s16_R s16_T (0xcccc0000cccc0000,3,[0,2,3],false):=mkSlice (w:=18) s16_B s2_B s2_L (by decide+kernel)
theorem s16_s_19:SliceProp true s16_R s16_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s16_B s2_B s2_L (by decide+kernel)
theorem s16_s_20:SliceProp true s16_R s16_T (0x3300330033003300,3,[0,2,4],false):=mkSlice (w:=8) s16_B s2_B s2_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0xff000000ff0000,4,[0,1,2],false),(0x2222000022220000,3,[2,3],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0x4444444444444444,4,[3,4,2],true),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0x3030303030303030,4,[0,3,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xf0f00000f0f,3,[0,1,3],false),(0x555500005555,3,[2,1,3],false),(0xff00ff00ff00ff,6,[1,0,2,4],false),(0x2222222222222222,4,[3,2,4],false),(0x5555555555555555,6,[2,1,3,4],false),(0xcccccccccccccccc,6,[3,4,2,0],true),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xffff0000ffff,4,[1,3,0,2],false),(0xffff0000ffff0000,7,[0,1,2,3],false),(0x3333333333333333,7,[0,3,2,4],false),(0xcccc0000cccc0000,3,[0,2,3],false),(0x5050505050505050,3,[1,3,4],false),(0x3300330033003300,3,[0,2,4],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
 · exact s16_s_2
 · exact s16_s_3
 · exact s16_s_4
 · exact s16_s_5
 · exact s16_s_6
 · exact s16_s_7
 · exact s16_s_8
 · exact s16_s_9
 · exact s16_s_10
 · exact s16_s_11
 · exact s16_s_12
 · exact s16_s_13
 · exact s16_s_14
 · exact s16_s_15
 · exact s16_s_16
 · exact s16_s_17
 · exact s16_s_18
 · exact s16_s_19
 · exact s16_s_20
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[(1,1,3)]),(16,[(2,2,3)]),(16,[]),(13,[(0,1,2)]),(16,[(1,2,3)]),(17,[]),(10,[(1,1,2)]),(18,[]),(17,[(0,2,3)]),(17,[(3,1,2)]),(16,[(2,0,2)]),(12,[(2,0,2)]),(19,[]),(10,[(3,1,2)]),(10,[(2,1,2)]),(13,[(1,2,3)]),(16,[(2,0,3)]),(20,[]),(13,[(0,0,2)]),(13,[(0,0,1)]),(12,[(2,1,2)]),(13,[(2,1,2)]),(16,[(1,1,3),(0,4,2)]),(16,[(0,0,2)]),(17,[(0,1,2)]),(10,[(0,1,2)]),(12,[(0,0,2)]),(10,[(2,1,2),(3,4,3)]),(16,[(1,1,2)]),(17,[(2,0,1)]),(10,[(1,0,2)]),(16,[(1,1,3),(2,2,3)]),(16,[(1,1,3),(2,4,2)]),(10,[(1,0,1)]),(17,[(3,1,3)]),(17,[(0,1,3)]),(16,[(3,1,2)]),(17,[(3,1,2),(3,4,3)]),(12,[(1,2,3)]),(16,[(0,0,2),(1,1,3)]),(16,[(2,1,3)]),(17,[(0,2,3),(3,4,1)]),(10,[(3,0,2)]),(17,[(0,2,3),(2,4,1)]),(16,[(1,1,3),(2,0,2)]),(10,[(3,0,1)]),(10,[(0,0,2)]),(17,[(0,2,3),(0,4,1)]),(17,[(0,1,2),(3,4,0)]),(16,[(0,0,2),(2,4,3)]),(16,[(2,0,3),(1,4,2)]),(16,[(2,0,2),(1,4,3)]),(17,[(3,1,3),(0,2,3)]),(12,[(2,2,3)]),(10,[(2,0,2)]),(16,[(2,0,2),(2,4,3)]),(16,[(2,0,3),(3,4,2)]),(16,[(1,1,3),(0,4,0)]),(10,[(3,1,2),(3,4,3)]),(17,[(0,1,2),(0,2,3)]),(16,[(1,1,2),(2,4,3)]),(13,[(0,1,2),(1,2,3)]),(10,[(0,0,2),(3,4,1)]),(17,[(0,1,3),(3,4,2)]),(10,[(1,0,1),(0,4,3)]),(16,[(1,1,3),(0,2,4),(2,0,5)]),(10,[(1,0,1),(2,4,2)]),(17,[(0,2,3),(1,4,1)]),(17,[(0,2,3),(0,1,3)]),(13,[(2,0,2)]),(17,[(0,0,1)]),(10,[(0,1,2),(1,1,2)]),(13,[(0,1,2),(1,4,3)]),(16,[(0,0,2),(1,2,3)]),(16,[(2,0,2),(1,4,3),(1,1,3)]),(10,[(0,0,1)]),(17,[(0,1,2),(3,4,3)]),(17,[(3,1,3),(3,4,2)]),(10,[(0,0,2),(1,4,1)]),(16,[(2,2,3),(2,0,2)]),(16,[(1,2,3),(2,0,2)]),(13,[(2,1,2),(1,2,3)]),(10,[(0,0,1),(3,4,2)]),(16,[(2,2,3),(3,4,0)]),(17,[(0,2,3),(3,4,1),(3,1,3)]),(17,[(0,2,3),(0,4,1),(2,0,5)]),(10,[(0,0,1),(1,4,2)]),(10,[(0,0,1),(3,4,3)]),(16,[(2,0,3),(2,0,2)]),(10,[(0,0,2),(3,4,3)]),(13,[(2,1,2),(3,4,0)]),(12,[(2,0,3)]),(10,[(2,0,1)]),(12,[(1,2,3),(0,4,0)]),(16,[(0,0,2),(1,4,1)]),(13,[(1,2,3),(2,0,2)])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[2,3,6,7,9,11,12,13,14,15,19,21,22,23,25,27],[0,1,4,5,8,10,16,17,18,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[4,8,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def s16_QM:List Nat:=[1,2,16,32,0x100,0x400,0x10000,0x20000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 112 112 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (365,12) else (344,12)) else (bif bt v 11 then (334,12) else (242,12))) else (bif bt v 10 then (bif bt v 11 then (238,12) else (237,12)) else (374,11))) else (bif bt v 9 then (bif bt v 10 then (345,11) else (339,11)) else (bif bt v 10 then (331,11) else (321,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (245,11) else (239,11)) else (bif bt v 10 then (235,11) else (204,11))) else (bif bt v 9 then (bif bt v 10 then (194,11) else (171,11)) else (bif bt v 10 then (154,11) else (153,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (136,11) else (127,11)) else (bif bt v 10 then (124,11) else (88,11))) else (bif bt v 9 then (bif bt v 10 then (83,11) else (81,11)) else (bif bt v 10 then (79,11) else (78,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (77,11) else (76,11)) else (bif bt v 10 then (75,11) else (74,11))) else (bif bt v 9 then (bif bt v 10 then (73,11) else (72,11)) else (bif bt v 10 then (71,11) else (70,11)))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (69,11) else (68,11)) else (bif bt v 10 then (67,11) else (66,11))) else (bif bt v 9 then (bif bt v 10 then (64,11) else (61,11)) else (bif bt v 10 then (58,11) else (56,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (54,11) else (45,11)) else (63,10)) else (bif bt v 9 then (62,10) else (60,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (59,10) else (57,10)) else (bif bt v 9 then (55,10) else (53,10))) else (bif bt v 8 then (bif bt v 9 then (52,10) else (51,10)) else (bif bt v 9 then (50,10) else (47,10)))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (46,10) else (44,10)) else (bif bt v 9 then (42,10) else (41,10))) else (bif bt v 8 then (bif bt v 9 then (39,10) else (32,10)) else (49,9))) else (bif bt v 7 then (bif bt v 8 then (48,9) else (43,9)) else (bif bt v 8 then (40,9) else (38,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (37,9) else (36,9)) else (bif bt v 8 then (35,9) else (34,9))) else (bif bt v 7 then (bif bt v 8 then (33,9) else (31,9)) else (bif bt v 8 then (30,9) else (29,9)))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (28,9) else (27,9)) else (bif bt v 8 then (26,9) else (25,9))) else (bif bt v 7 then (24,8) else (23,8))) else (bif bt v 6 then (bif bt v 7 then (22,8) else (21,8)) else (bif bt v 7 then (20,8) else (18,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (17,8) else (16,8)) else (65544,7)) else (bif bt v 6 then (19,7) else (15,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (13,7) else (12,7)) else (65543,6)) else (bif bt v 5 then (65542,6) else (65541,6))) else (bif bt v 4 then (bif bt v 5 then (14,6) else (11,6)) else (bif bt v 5 then (10,6) else (9,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65537,5) else (65536,5)) else (bif bt v 4 then (8,5) else (7,5))) else (bif bt v 3 then (bif bt v 4 then (6,5) else (2,5)) else (65540,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65539,4) else (5,4)) else (bif bt v 3 then (4,4) else (3,4))) else (bif bt v 2 then (bif bt v 3 then (1,4) else (0,4)) else (65538,3))))
def s16s:=Packed.states g_in5 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [0x301924fa70]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 112 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
def s16_x_3:=toC16 s16_d_3
set_option maxHeartbeats 0 in
theorem s16_n_3:1=s16_d_3.length:=rfl
def s16_d_4:=s16s 31 [0x939820881034e26a78,0x7206a1019660822040,0x9a840d39014880cb41,0xc1820382291060820c,0xf060813e9e041041b3,0x9116841ce2608c4324,0x208083ae40882339c6,0x5c10b4a5c21388d4d2,0x1017e406151017e296,0x14b3c0808b0bf9c90,0x1ce8202fc82e4405f9,0x101173831d20209fc3,0x4fe2ae651011618e74,0x7f21390246e2965c10,0x74b82022c84e40882,0x6493e9544249f4b821,0x45901c1328]
set_option maxHeartbeats 0 in
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nl:=1) (nx:=s16_x_3) (s16h 16 112 [0xa251298805a7705313,5]) s16_cfg s16_l_3 s16_n_3 rfl (by decide+kernel)
def s16_x_4:=toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4:31=s16_d_4.length:=rfl
abbrev s16L5:=LevelN true s16_T 5
theorem s16g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s16_T 4 112 112 31 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s16_PM s16_QM s16_C16 s16_K16 s16_t.perms s16_x_4 Wp hs=true):s16L5 Wp:=levelStep_fast (nl:=31) (nx:=s16_x_4) hs s16_cfg s16_l_4 s16_n_4 rfl h
def s16d5_0:=s16s 40 [0xf097441ee7a4483e5e,0x8b296c5943dcb6b4e3,0xdad48fc8001a939856,0x7eb5a3f5ab1f803672,0x410297042109756bc,0x40a6983e083041326,0xc10604d4f02069d21f,0xf04180993e08e834e7,0x1f0da461cbc20c1b49,0x4981273040d42049cc,0x1f041869e93020c10f,0xe5e0cb3040d42032cc,0x51f041820291019682,0x45042982029142069c,0x83040625306080a0c9,0x83041722440d3903c8,0x34ed0f220304c10448,0x5d10b625d106d65d10,0x10b66]
set_option maxHeartbeats 0 in
theorem s16l5_0:s16L5 s16d5_0:=s16g5 (s16h 97 112 [0x35499ca6b0b3929483,0x2fa9e2605f27d4a513,0x1689e740b22cc28690,0xf8ba45984186545f20,0x2773105f412c5080b4,0xc4e977b03295a605d7,0x314f200499694e7fde,0x725]) (by decide+kernel)
def s16d5_1:=s16s 40 [0x80c128136882815c6d,0x31e884232e882d72a8,0x14c003984998207942,0x313c2da8fcdb4816c2,0xe6081e8820d968c102,0x704f260624324f46d,0x20a0cbab6e5ae55304,0x1ca50675101ca40ea,0x1b4468206d283745d1,0x17413f42e746d11a17,0x1b7407b92c6ac813c2,0xd9368d588d06d11a0d,0x2e8da357a1d1b44682,0x766b1abd0b726ed05b,0x7c1abd084a6b1abd0b,0x25040e1a23e0814d44,0x1f04103a23e08e8897,0xba19650a88f42032d1,0x20dc4]
set_option maxHeartbeats 0 in
theorem s16l5_1:s16L5 s16d5_1:=s16g5 (s16h 74 120 [0xcf9ff3fef3fe24b19c,0xe4917f7fb86914ee69,0x3932c0b210f9f86522,0x1d5eafe2a914b5d9cc,0xf294d2bf22f8bf590e,0x27d85f729170b22d2b,2]) (by decide+kernel)
def s16d5_2:=s16s 40 [0x5a7c10b7a5d105b64d,0x5d1038617a7c1017a3,0xc33688203866d10b7e,0x2392e885c12e880c11,0x8e5a1e44102393cce,0xbd489810b8690f82,0x1f2981017a91a26041,0x444882091722441048,0x610a903e4f42030482,0xa552038290f241714b,0x4f8204d42f4f81165b,0xa3888e968ea2081c2f,0x9a9e4421397440839,0x4665d10404d4f2227,0xc889c20e79104664d1,0xba2041d71d44101073,0x20b90a20b7cba2171c,0x8396c40609039b4474,0x83ae358d591993ed0,8]
set_option maxHeartbeats 0 in
theorem s16l5_2:s16L5 s16d5_2:=s16g5 (s16h 69 119 [0xbe7f89a5346fd31644,0xd96c01e9b428233a56,0x4d9fa4a7396601e9ad,0x7b6d76407b6a27253,0xa6aab7f8d96fdb134c,0xf08a50c07a6a76fd39,0x16f]) (by decide+kernel)
def s16d5_3:=s16s 40 [0x2e8814520792df5c4f,0x83752e883732e88429,0x20265a1e44100993c8,0xe8f26eae8ba6e6e8ba,0x27206d106ee5d20132,0x49c83a36ba3772e881,0xba20427d1f041bc974,0x10b4ba6f2e8ba210ac,0xa0a7746d116829cda2,0x2039e71e440739a3cd,0x64f82172cba21724ba,0x2791023268f2202f44,0x59036882852e889c23,0xa14d619640018c406,0x349e196403e4dc1964,0xb388d4ba2173cba417,0x4100bd148c10408d4d,0x42e89744217974]
set_option maxHeartbeats 0 in
theorem s16l5_3:s16L5 s16d5_3:=s16g5 (s16h 64 113 [0x88cc9ccf731993c6ec,0x5fabfaa4d3c66cd253,0x40306bc48999dce4d1,0x5a9a75ecd53080256a,0x52200fad01f]) (by decide+kernel)
def s16d5_4:=s16s 40 [0x20283e5182084e1489,0x880e08a36904192788,0x8d768294b76270639e,0x1207914b5c4f2014ab,0x885d52e885d32e8843,0x1e44102e13c885d72e,0xccda21764ba20b85a,0x7a3ba7c10bb65d1041,0xc10bbe5d10bba5d101,0x11617a751050e17a7,0x462c52cba41217a5d1,0x4c581018e7cb022d1d,0x8113831d3160405fce,0x3440529e463444e3cd,0x880c136d8104172146,0x168294f222d4e3c8c6,0x8202fcd1f045a206d1,0xc4e0a534791018e68f,0x9c18e6930202fe71a4,8]
set_option maxHeartbeats 0 in
theorem s16l5_4:s16L5 s16d5_4:=s16g5 (s16h 40 125 [0xcd64e5d641645889da,0xcace6b2afd5f9baf10,0xe45fe70436732b8b4c,0xbf17e9]) (by decide+kernel)
def s16d5_5:=s16s 40 [0x80bf1573e08f817e7c,0xfc84e4c080bf1853e0,0x903e080bf9cd130202,0xed0f0202fc81e0405f,0x5c7c1017e6f67c1017,0x639f047c0c73e080bf,0x9f040ab8639f270528,0x10427063a6040c2863,0x80639f044e6818e98,0x80c75c7c10d031cf82,0x208de71f084e0a53c8,0x82055c614db3852cba,0xf8208dcb8208dc55cf,0xb455c52cba2055d0d4,0x89104ff38ea2055d71,0x413f8c29d44109c30a,0x1040614da2350c29d4,0x213852cf22084e6889,0x1011738ea2084e5c89,0x22e71c44045ce6891,0x44ed4d1222]
set_option maxHeartbeats 0 in
theorem s16l5_5:s16L5 s16d5_5:=s16g5 (s16h 88 126 [0x7f5da02d29ea2529d3,0xf9ff52213bcfd29447,0xffa9a402d3009009cf,0x3bfcaa3717e9d2a922,0x89685a73dfe727daee,0xe93a94b117925817d4,0x96805817942d31cb82,0x2367398a5c]) (by decide+kernel)
def s16d5_6:=s16s 40 [0x8052ae44882e35c6d,0x41784ba2022c294e22,0xa2178cba20424624f8,0x1035a1f27c106fa40e,0x8dc81f02144105c85,0x1202966d10410d4f82,0x4590368814b5c6d0c,0x40824da2022c81944,0x101164127510bca5d1,0x8209d4751011686e75,0x6091b9f042e37f368,0x8520bce5db441d1b44,0x9842a1c95c21482e74,0x39af4902d842884803,0x24a4e5eb1f04290439,0x46278f2417b4b65b6,0xba2124625c20bde5b2,0x849788c4324ba409f4,0xbe23f41d1f1b78]
set_option maxHeartbeats 0 in
theorem s16l5_6:s16L5 s16d5_6:=s16g5 (s16h 68 139 [0xf00b4cdff472d966cc,0x12f3d889989ebf7e6f,0x356b989a4cc1196019,0x2d3b3e9bf244933113,0x7e0594ad12bac52ba0,0x108bcf33]) (by decide+kernel)
def s16d5_7:=s16s 11 [0x6495c424704babe63f,0x235a5d3810f92f1be8,0x42a1e95c3250ecae38,0x6d08508b206743d1b8,0x45900c933901c168]
set_option maxHeartbeats 0 in
theorem s16l5_7:s16L5 s16d5_7:=s16g5 (s16h 9 142 [0x2fb994959a]) (by decide+kernel)
def s16_d_5:=(((s16d5_0 ++ s16d5_1) ++ (s16d5_2 ++ s16d5_3)) ++ ((s16d5_4 ++ s16d5_5) ++ (s16d5_6 ++ s16d5_7)))
theorem s16_l_5:s16L5 s16_d_5:=(LevelN_append (LevelN_append (LevelN_append s16l5_0 s16l5_1) (LevelN_append s16l5_2 s16l5_3)) (LevelN_append (LevelN_append s16l5_4 s16l5_5) (LevelN_append s16l5_6 s16l5_7)))
def s16_x_5:=toC16 s16_d_5
set_option maxHeartbeats 0 in
theorem s16_n_5:291=s16_d_5.length:=by decide+kernel
abbrev s16L6:=LevelN true s16_T 6
theorem s16g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s16_T 5 112 112 291 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s16_PM s16_QM s16_C16 s16_K16 s16_t.perms s16_x_5 Wp hs=true):s16L6 Wp:=levelStep_fast (nl:=291) (nx:=s16_x_5) hs s16_cfg s16_l_5 s16_n_5 rfl h
def s16d6_0:=s16s 40 [0x445e443525e303525e,0xd12e3f54097447e23b,0x20a5b5f71fafa8fc25,0xb296d7ec7ebf23f00,0x97c595717ea0b297c0,0xbebfa3f2e51f9728d4,0x1a92ba1f8fd0fc6a4,0xb27901a92f9a1a92b8,0x5f4411fd423b279023,0xe3f200025cf612e2ce,0x25c3e4fd6825cbebf,0xd71bcd9c7e40d9cbe4,0x84b87b97d07c7e4025,0xb9c7ec023f0ad0972f,0x3dcbe400403db018fc,0x100]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_0:s16L6 s16d6_0:=s16g6 (s16h 473 112 [0x23d1e0122099ecf4d3,0x441030c48433c41442,0x14454a0128c214a295,0x11801061f483ea69d,0x904e0c010b00ab3766,0x29175719b3931d13a3,0xd98a13d109e4fcf312,0x173711861229486acd,0x7e2aa84c7708d981c0,0x7eb3f5b30729163370,0xfd7c4f3f59faf8abc4,0x13617739ac2e914a20,0x713d3aa26644287ce9,0xa13f909e4f00999893,0x6015309ad5986bc5d9,0x7d3d99292946acdd56,0x4d3e9fc9a7f17aa29a,0x304c444f4e6405015e,0x94a5c6f2793f90de6f,0x5290b113311330842e,0x745a296b52cdbad824,0x852900ca259bda3a,0x4aa9ab1a94a8123f07,0x5357c1f8a01357c9ad,0xcc1713c0208dbe5ad4,0x2c220e6f378840f981,0xe60998c2172a45e773,0xd288b0387e907e6cc0,0xa473058cd8e10bc5c1,0xb3e0cc24a581ca4425,0xe88a5379be0b605cc8,0xd2ca2cab179c17d22c,0x94f6798826423179e7,0x4c7aff20a4c2086108,0x5269d1402084d04e6e,0x619]) (by decide+kernel)
def s16d6_1:=s16s 40 [0x1090ba29a3f0ad805f,0x58147e8423f105a25d,0xc263e1028f8407d97,0xfa608263d180098f42,0xcb8fa208263e884c68,0x610a98be9973a3e884,0x90f829a60bc983dcb,0xc604d4b423a183e083,0xe60bc60da4bc60264b,0xc61d7a3e0831e8f824,0xe8f46087a3f1835e8f,0x30fe8fc61a7a3d1821,0x20c0539f0c2ef47e30,0xa35083028f819660bc,0xd1060d1f469c7e6080,0x106081f44189c7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_1:s16L6 s16d6_1:=s16g6 (s16h 467 123 [0x1298210c60a934e93c,0x30829ea2091ae07804,0x26cce8063bc43084aa,0x5bbefe384a0fc80598,0x5902e6210c443d7f88,0x4115c842b199020875,0x2df8a54a5ad0cf4878,0x6ab3daa4b5a5af9069,0x8b935622bc5d9804ce,0xfb2059000f8842430f,0x779de194493569ab2c,0xd72253d4ff25203c1e,0x4b925788958d889405,0x77870f821f1767c779,0x9aa4c0b014a0a813a2,0xc009e884ecf529ce52,0xa534013549f534f053,0x293a3580b4104b509,0x94a013a29f548baa44,0x46b54013d297a25efb,0xccba42ebaa40b9852f,0x89a755989ea84baae4,0x314e672513a94259e2,0xd292241580aa243fb,0x2287c912c8b0c3005e,0xc43005efb8a07c5cc2,0xf33aa9e1217c5989ef,0x3559894d5263429ea0,0x78b338ba5709d4ea85,0x7528229322f0c2282f,0x4b80865e82209ee622,0x8082585d0fa195dc50,0xc8a6abb3d4012a93aa,0xad30149f243d3a5091,0xe45f4492]) (by decide+kernel)
def s16d6_2:=s16s 40 [0x5d1061a1e44182079,0x1872e883030e7d4431,0x440d39744181a73e88,0x229744140974430397,0x80c1307d106171f442,0xdd15461dd1744182e8,0xb1f849982ea238fc61,0x7cc10007b302ce5f11,0x981592f9b68fcdb4d1,0x5305f3040d1eed182f,0xe8c105c6f2030e5f08,0x7b0853040f66080c49,0x60ba6082e359820192,0x872fb058fc61c7ec12,0x7e502b89e6d63f36b1,0x16b8dcb5c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_2:s16L6 s16d6_2:=s16g6 (s16h 498 144 [0x42c53cff9fc96013da,0x61129cc27b999ca45f,0x129655b2afdf8a7b38,0x5929663099ce004f73,0x39e07ebeb8a789d0a4,0xe8f47a52413b9841b3,0x98847bbfeace7a9377,0x9685e405416228a56,0x8cc010027b99decb36,0xd94a718246850026b3,0x842253884d50978cd9,0x7294a7cf5673999cf5,0x7885a5345a733964e8,0x2607fc9b9bb1725d52,0x61091a1d74a790688,0xc258784148e4c25023,0xbafaf4413b1e013a12,0xfd9cca8eb8d67b9cd6,0x3ddee0103e607a083a,0x7078441875a916beb9,0x59e65d0f9205d6a196,0xe39ad61f0fcf34099c,0xe7987cc0e00ba00ba1,0xcb9e781c3e67075a2e,0x636148b2a835906512,0xebb643e6061b6be133,0x7280cfa9ceef5a8822,0xa25dccb9f249d65c1a,0x450fb0389596ac830c,0x785ab12c8b999e864,0x58651af2430f8a0100,0xbebd104cc0c3286927,0x86123ae3494e7294e,0x300a98494bd9e62099,0x158828a592cd85e62b,0x4e6405215109a0fc92,0x4f00553a5943871288,0x4cc16c66984663fb28,0x25c19ef78]) (by decide+kernel)
def s16d6_3:=s16s 40 [0x1a3f301ee5f383305d,0x4aa20394ba602b4bec,0x1ca40be1cae8ba2039,0xd91f9418fc394a0cbe,0xa0813f43a2e88d05d2,0x22497c6ac7e357a0bf,0x8d04dd0b89f53413f4,0xd0689fa0013f43a268,0xb24f1abd04fd05d24f,0xe14d445ed08924fd05,0x111f0424447c1c3445,0x881d117ba225c7e11d,0x347d102911f032d117,0x4225c7d104111f4422,0x800447b44b9d1f4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_3:s16L6 s16d6_3:=s16g6 (s16h 579 167 [0x1091a1d710d23429ea,0xbd0fd7d73090c3cf3,0x3141e745ae00bafaec,0xb87886cb343e1ecd0f,0xa1f629b33a01a65732,0xa22b33ab9d5f445659,0xed84ea161a69f5cfaf,0x94b856687c3d88b6cc,0x2ccb10daefddf12c3,0x4580062ddf7c457359,0x9e17d453755983b30d,0xe4456336645f17fb55,0xe1288646ba2f8beafc,0xfe42752957e738cd9d,0x7e900aabc3f405729,0x75f229783e070e452d,0xb10c3fea88687f0fc0,0xd0fc7aff43fe687e05,0xc43fdffbfdd7f35,0x2ad455f90f9a0f4219,0x8006015e21c843f6b5,0x99685f17839110ae6a,0xe55f917f29ff45600a,0xad19014af4eaf1159e,0x17780257a757a784a,0xfd52115e5788cd5739,0xe7285f110a984ad795,0x3d2250619000eb521a,0xd4bad4ab5157e43e68,0x165d31d7f95e1d5e21,0xdfbd587ee5d66b245a,0x70fcaf0eaf0e5d2295,0x4b0c3ebe42b9aa0018,0xa95eaf1fbeaf01532d,0x1c3f5f57d488b9cabf,0x2bc3abeb5e57fdffbe,0x9de0caa1030d0274c1,0x412c0500cdbf44287c,0xa757266004ce40b4aa,0x30f313b55d87a698d0,0xaea98402c4b388312c,0x27793308b30017065a,0x276756610410c4174c,0x4bcc64ad714114825f,0x9944a4ff985ab4a513,0x54d9932c95798c954d,0x148ab87eb235a53]) (by decide+kernel)
def s16d6_4:=s16s 40 [0x1e3f085445f11b345f,0x8be883dcb6883dcbec,0x29a5d1029a90fa15a8,0x5714d005714d745d10,0xa6e25f14d205f14d34,0x2db17b088fcdc47e29,0x23f613485d105d65d,0xc9e2070cba206b4ba7,0x748e47f5070c9e4070,0xe4ba208e521f442259,0x8b487c1017a90f8208,0x889c90fa2121a3e881,0x43c882090f2208243e,0x60a43e8848b8fa2123,0x42f849a42ea268fc40,0x8240f93d042a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_4:s16L6 s16d6_4:=s16g6 (s16h 445 174 [0xd77319b31b3089eef7,0x5c30f35987c3c40652,0xf3d70c30177c843f5f,0x1a21e0879f07afd5cc,0x61e1870f8786f6b02c,0xb0af134d857455ce2c,0xec0f664fb5d34c0b96,0xda0181e299de7783c1,0xcf88426c2206cc02f,0xccbf721fb8908cc412,0xdbc5eab14a1f333c66,0x2a613cc2501500902f,0x3407842f559baacc0,0xa94f610600825a0806,0xa441e02b9316440301,0x41602732044a402750,0xa7240c16d5278cc010,0x40c368174d009e4f3f,0x9aa0311b8cd95d4ff2,0xc6693f27fc90315bc,0x62b4394ae10a5201a4,0x7005ad4b327e4ff920,0x254240a2d6a609ff0,0x693c66e447a69f26a8,0x6cd8e2934e934ea942,0x321a063b7300c46f2,0x65b534c0ca68192da,0x28061b73f8b5523d1e,0x533720d269819ad2fe,0x9de7783c1e29a1414f,0x4fa7498190d1158d49,0x53d9c944a6930315a3,0x5fc0ce69048192d4e2,0x112068340cf6a45392,0x40335b980653530524,0x9b9ba6067b71b1b13e,0xd840341a0633700c46,0x422a20fea0089d5004,0x943cf3fbe61269d6b5,0x1a2de4819cd1288785,0xcbc18]) (by decide+kernel)
def s16d6_5:=s16s 40 [0xc8240c93d84290487b,0x690bac2a3f209171a,0xb65bad0ba40b74ba7,0xb1fb0c8fd85c7e5da4,0x4f1c5685b2038a5b61,0xb0e8fc83e146e2089e,0x817a7c08b7c5761f1f,0x1d0d1d447418b3e08e,0xc7d1020e5d1026a5d1,0x745c7511d081f44749,0x1f441c297441039744,0x35345be968be20307a,0x4d4b684e3f107345b1,0x1072d9198bc8cc7e40,0xfa100f93f083ae2f90,0x816f97]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_5:s16L6 s16d6_5:=s16g6 (s16h 562 210 [0x1253dcc22861897d2c,0x942c30c704a2106a1e,0x52151483c1e63ee186,0x7d52091ae07d6bc920,0x11046478f831d0069a,0xc73b829dcf00998803,0x39cc2001802ce41c10,0x119cc5099840308873,0xcd5000f308bb0387ec,0xcc666a8006381c388c,0x330006a308b3cc733c,0x8c10f007df308b311,0x820331821e608af60a,0x2b3591c10d06717063,0x2db8322318c1080763,0x6acea4422cc1018840,0xa01bd5601bade6b4d3,0x9a0091614015cc011b,0x20b0a779a85b32b992,0x68962b008277e006ea,0x44ccee6aa5e277f219,0xfaacc3e1fd4c13a9d6,0x73d52d80227cf66732,0xa9a72f44aa4fb0fecf,0xa69c16d89a4ccb72db,0x82d8d9cc89d32dcbce,0xc02ccbe6cc515a53cd,0xf274b1189eb4b36006,0x6a91fc4a4067225345,0x9141644a443104cef2,0x6ba5e0179373747d92,0x16e21612c0ff7c883f,0x767300b6208c442dd5,0x66210a5e0c01673a5b,0xa1ca259558013858a5,0xae6184d16299e600b8,0x3640cc97212a522661,0xcc1683c20729783e3,0xb20825cc12abc3f43b,0xf8cc4d85d29133765c,0x884a352202dcb0]) (by decide+kernel)
def s16d6_6:=s16s 40 [0x3ae27f420b8de5be3f,0x2d8a29a2d881452e90,0xd1455c5f4291f8a290,0x6e63f099745d101325,0x64d16ec04c96cdd47e,0x974265a16c804c96c2,0xc09397c49dd1744093,0x3ae2789390279bb8fe,0xa8869e8fa2087a3e89,0xfa2f1075e8fa69d7a3,0x45e3791f866fa2f0ee,0xba117e8ae8563f109f,0x108fc42c29cbc40e1c,0x3205f208a24f6231fb,0x20e24ba8a63f45]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_6:s16L6 s16d6_6:=s16g6 (s16h 538 226 [0xa5009d5041c3d56384,0xdb503a1a1fa51203a1,0xd473aa20bc8003039,0x46875f2074b7990266,0x5830f8986bb3980753,0x61133107d903a5a610,0x207535420677cb8efe,0x845cc1cef91614b883,0x62b0d602b0d7558187,0xf1603b1b995fc6841e,0xae4167f255204dff5f,0x78b5980f06e637f14a,0xb7faff59a1cf000680,0xa80061d1f870f845d9,0x81d8d1a914a35c7e3e,0xfdc430fdc9ff540f06,0xb754585efd5cc35fb,0x8078b57fea843019f1,0x47e44cc352cf3147e8,0x9c9bffd5e0d9aa0103,0x7ff9afe340306af579,0xce498acca118079b72,0x7a372dfc8259ecf209,0x4d9114b5ccc13dff20,0xcf8afc5600a26f0394,0xff3cc0144d917679aa,0xba800ebc513607a34f,0x3dfc0f36d516670776,0x1910d72b5aa0e1d985,0xb36b306a3835119cc2,0xf36e2ff81d2daff407,0x680f86e6e57407bb40,0x1b9330827bfc6dffce,0xfa03e5b489d8cc9a66,0x98c9a4fbfe01e2dcb7,0x9046100f2940277dd3,0xa07b36b3400366eae2,0xefe11061f1df03e5,0x999c807bb78bc18a06,0x999c807c348843b0,0x90845cc03ee1c39006,0x7005cc2018443829cc,0x380c409cc709033eff,0x8c10438a139845d81c,0x42761820184c32c20,0x4246b19b1293159e3]) (by decide+kernel)
def s16d6_7:=s16s 40 [0x441c597589c7ec4a3f,0x80a73ea168fc422a97,0x734e8fa2029cd1f6c0,0x5dcc14e4fb414e4f0a,0xec523f0e7345b101ce,0x464d16c408c9758ac7,0xba2032cba2032c51f4,0x9600ae196e8aa196e8,0xfc32ca14be19668ae1,0xb168a2e86590279428,0x35147d108ae5d2351f,0x405e8a3e082352e882,0xe881468fa2050c59f0,0x591f882028da2270a3,0x28d612628ba5de3f4,0x42f1f900]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_7:s16L6 s16d6_7:=s16g6 (s16h 583 250 [0xf710c23efd5e612c84,0x91ac66cea10910511,0x6caa318349aa1480a2,0xc016a8706b305b2cdd,0x902c426b3aecca5ebb,0x9ce68a566e29175dfc,0x4a6b31bb949a4a6934,0x1c3b3679b37677293a,0x383cc02c4b10f306a4,0xe729d0276706243921,0x45faace6abb8cd9c2f,0xd5c9161c3975453ce4,0xd98046305cc35909c5,0x719b050053ecc02acd,0xd3e89d13a2834fa557,0xbc99e7c59e6249a74f,0xafd5698e269a096442,0x99dcb375b199063346,0x4f3391430e0b660a7,0x813314784318c10860,0xd1152eaf20e0d78853,0x15e002161a88216005,0xa196c133312ef30049,0xf5645d2ad5986bc5d9,0x3e600432c53338b08b,0x411164465e176cd61c,0x84e6220d76004eae4c,0x8105234812a1105221,0xe4ea934e85005278cc,0x74c5726cd9dce64b1a,0xf9b9be3fc7fc9e3fed,0x8ffa29cc44aa16b2f3,0x4f5330a00a009d49a7,0x1b0b235d269b75314e,0xd0bac2c8d7e5a7d4f3,0x68965884a4ffc9daa4,0x10bcc44215b44ef221,0x200c7d5004f0412c71,0xc1150059828430412,0xcceaf2660d473a8821,0x51183500565e08a804,0xe432c8056c256a5d]) (by decide+kernel)
def s16d6_8:=s16s 40 [0xc21480a3790141f26e,0xf6d859cbe4050649b,0xed362f8b48027b6200,0x171bc813d97c5a4d13,0xfd1749ecbe8b63f6c4,0x4fa82d24f45f1fa2e8,0x5a49e2d271a4f1695c,0x962f278b4a2d93d17c,0xb4bec623f6c1ee5f16,0x4e2db1a8fd8cc7ed82,0x17c634417ec06097ec,0x5e0a5345b9c68b622d,0xf3831cbc17e3e0bf9c,0x16c84e2d8c28fc55c7,0x805296cb8c7f39a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_8:s16L6 s16d6_8:=s16g6 (s16h 565 264 [0x88b4ba258187c4003,0x907eab2b35daacbaa8,0xa4113690618224d2ea,0xc9c0f8441f3cd6af24,0x3c06789e012aa00b2b,0x5f57ebaacdd52215c9,0x4880310a984c0e1f31,0xb47cad55f57d29ccad,0xd5a88e7c0069c0e5f7,0x4fa7b3613edd5660ec,0xf13f4fa7f13f4f10f3,0x6266a6a00ccfd9f80a,0x31bebf6266c6ea8862,0xd1b1a7800c4dc801bf,0x76610e442a5a374fe2,0x5e6e0e4422a2c003e3,0x2bf4fe57c69e003c01,0x899a9a83b31b9b80af,0x1333dedd537d7e2189,0x1cf800d98dcdf98393,0x55c6f4454c02bcc351,0x59f370fc6f5224f33f,0x88ab2aafe79b1b9bf5,0x69fcc3f7f2be351fbe,0xe2132b8fce887efad4,0x9bd3e9ec334fa7f669,0x41b90cf364430a0b1b,0xc59b6831ed5408a350,0xcd67381cdc883e56bc,0xf93f81c3a68395739a,0xe721d981156d79b344,0xc8b00a8b75006aa664,0xfc5b881156806008d9,0x151401488f108011e0,0xae4c05c08e11fd5440,0xfdbfd9edfaecfb6f90,0x30cb83ea8228d1aa6d,0xfecd5f8f9e631d34e8,0xd479e0030e2f0e1f99,0x85fd52b1be7e799330,0xf3cfa3e79a257665cc,0xe5986a59e622fea7f1,0x8d7933cd9aa012a2fc,0x633620cc750999d9e7,0x276bcb30dc0107d791,0x1166ebc899bb31c4]) (by decide+kernel)
def s16d6_9:=s16s 40 [0x963f202965f0a55c5f,0x2b86090278820b8de2,0xf0c15c4f2091f8808b,0x20b84ba210c4ba6fe3,0x7db0202f4fa210ccba,0x1f44100bd3e880bd34,0x47d1017ab8fa202f5a,0x71f441018b3e8818b3,0x1068ea20774ba2062d,0xcd81138f36044e3ed8,0xc75b02081f6c080a53,0xa20fb6040609f6c085,0x105e25d18d105db031,0x3e880cd2e880cd347d,0x8d1f440ac97440929a,0xf22271a3e88b45d116,0x40529a3e889c68]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_9:s16L6 s16d6_9:=s16g6 (s16h 548 278 [0xd7ebe3c7e87ce626c2,0x3e023d11533f1d9fc2,0x870fccfc78e6e6ecfb,0xaf67d9f8f1d9f67c63,0x4bae0161def80cf75f,0x6cc36e3870f1e3880c,0xc8d72b518ecc019cc3,0x1916e07c71f9e67099,0xf39e78e7b9e6103875,0x8c16e0f3911780c88b,0xe600de88ab30054030,0x212bc6f2fc01be6739,0x5458b658b7c8348834,0x4115d9cce8d633667b,0x96cb96eabb99d1ac64,0x4a7b9c99634889ea8b,0xc365c3694e3fe98ac6,0xd8cd54c89daee73d45,0xfe8cbc62e8b82ebb48,0xa6fb5dacf7256b2ff9,0xcd54c94d9ae4bcf68c,0x29a4e93e4664eab2d8,0x7259b2ab3da44a6911,0x8801268b7549f03c82,0x75b05b312914e4b16c,0xbf37f39ea673663322,0x9b1ccbf2fd5271cb34,0x3673b2dd00d2f80635,0xb33d00c0fd985381ff,0x9929ec10d9cd9cf731,0xe728fb366106c02f31,0xe67252759cc66ece9b,0x49a47c467640611665,0x600607c1f2099ce017,0xe2894f3184a661cb37,0xd367326413546cb63a,0x1b31b31b083665269,0xb1583e0ff363978cd8,0x9c4639798d2b4e93ac,0x48fe083e4fe61007fa,0xfb63279793c9e21935,0xf64ea5a06e97eabad2,0xf97c588b97e5f697e5,0xcb1162324]) (by decide+kernel)
def s16d6_10:=s16s 40 [0xfa2081a3e880a53479,0x71f440609a3e886868,0x7f38f8202fcba202fe,0x89c18e7c1017e5c101,0xf444e44b3e880c72e0,0x2ae7d9c14a5d11f271,0x4e1853e881572e889c,0x79104271f440c29744,0xe68791139a1f44109c,0xd10c6e5d113971f444,0x7d108c25d105e614a7,0xa7d105c65d105c614a,0x29e44100a53c882014,0x127d1014ab8fa21a05,0x849744084903e88203,0x406b4fa20807c9f440,0x842882e84288207d10,0x2080ab9f44101593e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_10:s16L6 s16d6_10:=s16g6 (s16h 557 305 [0x6b303f07fd20d544f6,0x98dd1180fdb9198135,0xf991f3737ce636603f,0xae4e80200a4ea81f07,0x8cd89490ae480a4e93,0xa0270d351b01421235,0xba478274d4a413968,0x4f1a09db5391e09b36,0xa3d3a86a375428f440,0x13f6a25209f3413d68,0x82451e98280d4cd56c,0x1e8fa1478ff4a4d56c,0xda2ff6f8284d17e229,0x515aafd5f8288da050,0x8cd050dbd409bb60b0,0xc5fe8adbfb7c147682,0xafd5f8290d1a17fda2,0xd57eafc5ff6df0525a,0x86d27b2baa478d0294,0x73cd9ccbe5e0a13413,0xec8d0286d497cbc056,0x468272da0531b99ffd,0xeaffc5e0a6b4dcdc14,0x740a8b681506829ed4,0x7ff1c1526e3361b9ba,0x3cdcdd7f8bd5f57f9f,0xc14568274d97c1546f,0xbea934e815568beff,0x7e602aed64a41566e7,0x5b365b17bffc7bff1e,0x9eb79fcf331b331b36,0x35b4fff95c2f0521a0,0xe68276d4eff17cff05,0x2f4b58bea920a33413,0x302aade17c79ff9942,0x3fa7fcfdfe0ad3463b,0x571a6f1e382b6d17d,0x6e6f55bff20a4b525f,0xa815f6b02bcd60575a,0x3b413f68278d48fbfe,0xf66c6cece66739880a,0x56dad8bff1814a68f,0xfce4c246b19b105084,0x9cccf2b984ce79a5f2,0x3acc78f9ce0e63e79f,0x1c8c7c66cecf6bf929,0xcffce4de3c70581baf,0xbf31e7fe61b9ba539c,0x70585baf1c8b225576,0x853b5fcfce0a0ebe3c,0x6cecc7ce6abb20b135,0xa41616b02c0dc6c66c,0x52b740b23501636c74,0x7d59044a691290591a,0x2cadc66c144a4df9bf,0xb49ff301666e204d50,0xae9fa7d2579eb059d,0xc05a1a38d89059da9f,0x1b3398c60b6626cd59,0x682d2d07f318cb1182,0x549b1dffcdcdc16a]) (by decide+kernel)
def s16d6_11:=s16s 40 [0x368814b2e88202967d,0x90368820b8da20834,0x22da1f44143974406,0x5101165d10116d0ea2,0x5a1f446a6875101165,0x182b8da20824ba2082,0x1828ae7d639105d10,0x63b105d101822ae7d1,0xd101828c27d106fe5d,0xa2e8929a747d18d745,0xdb4e8bb68d3a3e8acb,0x8fa40625d1f481a747,0xa2e84290747d201f2e,0xb9d1b480acba3e842b,0xd47ec7a3f08b745d20,0x902f9016b2797b8fcb,0x71e3f4631fa31]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_11:s16L6 s16d6_11:=s16g6 (s16h 549 338 [0xb682b4d8fdccc73737,0x66c8f1cdcde934e816,0xc752d5d71c75f1c0bc,0xc9afd782d8dd7b3ecf,0xb7b7b20b737fff239,0x67b33d889d9dfe3888,0xcdf5906d980ddbdbf6,0x4b5e02d8dee602d0d1,0xa7bef7c161682b6dec,0x8c766cc4420db301ba,0x7c9b9be73016b6f47c,0xe730ff6cff6edede3c,0xa05c1b8cd829c95f58,0x41073fff333914009a,0x2dcd07f20b8b59b398,0x9b339c1c82badce220,0x7ffb320c66ec4d9ab1,0x302e4d141c161cece6,0xde07fb041f4665d5a3,0x7c1626e59815e682b8,0x7f3ccaec20f82dcd0,0x74b674b7d907f00218,0x20afb73d8899905cda,0x7b73905cda0b8b6b07,0xeb6b4e93aec8bc5e0b,0xe232d980b9b4dcdfb9,0x78bf391782dedce445,0xd1abff1b08308c6aa1,0x84009ea44cc6616705,0x737ac7f8fd853269e1,0xdcdf9fafd7d02ead3,0xb67399cf1bf64dcdc5,0x78bcde934e84de841b,0x97ec0dfb0dcdf39371,0xc5e2fc47c17469bcbf,0x1199218e133b26e6f1,0x3665269a8644664f39,0xd274209fce27d98067,0xc463310c3fe432bd69,0x2013489c905ddb8c7f,0x86ce02f0d1c6c44a6b,0x98c6318cdd89b35361,0x3d99ec4cc20f7f18ff,0x3e2c0301786e0a7b3,0x9cc50823072a3199c2,0x8f0018e3fb0387ec11,0xc1e7800c703870183,0x5473a3884e798e6799,0xc7a69e3f1f44a304,0x33931961246]) (by decide+kernel)
def s16d6_12:=s16s 40 [0x208f98fc7e11610657,0x6856c9ec8a3f6431fb,0x40b416a40bd9856c9f,0xc4026cbc16ad0b416a,0x6d0ba12640bad026cb,0x15c4dc6e4059c9e12,0x490007b2001a1ac214,0x7a4001ec8000f93d88,0x37d8b45f0852000e64,0xc634be31ab89f6082e,0xcd1592f8669b297991,0x65e2db344fb419a5f0,0xa68af69194be24a5d,0x7c214564af685649e1,0x7b4b89f68813d926d1,0x2038e5d137345]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_12:s16L6 s16d6_12:=s16g6 (s16h 444 157 [0x9099c8b660e41f6644,0x40511e11c23fabcc29,0x2793e42499bb310c29,0x59b939cf13f924f009,0x90627c9fe6cd9b834a,0x41c0e1c71c6400795a,0xc004430410e184e618,0x2814880620480c509c,0x49480340581841320b,0x80798439d51188999,0x9f529286a399e7d821,0x320323f5473a3f6689,0xcf31cee7904cc8f1f3,0xaf60a660d7339fcf44,0xae13b33cc06061e608,0x9d8f1cfb9803c25732,0x119c40300218c05e5b,0x205e9bc5ad4b3ccbb3,0xdab5496a5ae602f6d2,0x3c6b9982f4dcca7f4f,0x436b95a8e02f8d1cae,0x66025cd12c0e385809,0x9e0fd2e43044b80a8a,0xb10c35e2e605f5a4dd,0xc00b0387ccad5ee4ee,0xf10b08af100605f9a4,0x2fcd0c580202fad7b,0xc019e070f999cd3311,0x6cc66cf3e60c3c215c,0x1b13e4ff07cea80c1,0xd9bb3ce4ff8264d661,0xc00c1865dce39dcfc1,0x418c45542660d44308,0x66100c221199ce648]) (by decide+kernel)
def s16d6_13:=s16s 40 [0x64d27e664b27e6204f,0xf07c9ec80c49e3de6,0x3913c7b23d2078f64,0x92f1b7902f902312e9,0x324be10a3125f10918,0x90c92f84288497c624,0xe4bc6fa40bec9e3f10,0xf92f84287c97c6b43,0x10a35a5f381205f0c9,0xf91e89497c6b4324be,0x5c6f208765f23d0c92,0x10c92fb28902f91e90,0x5d208ce5e653205e39,0xd0de10a2525765520,0x82e33842905c6f0852,0x2b97c21481789bc214,0x22b2570856592f842b,0x40704ba19]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l6_13:s16L6 s16d6_13:=s16g6 (s16h 398 383 [0x9c1f656a233838e484,0xe10c800fb383121c40,0x275266d266fa381c38,0xca49206d206ca4452f,0x6f34a6830fbc1e53d1,0xb37671e3f463800ce1,0x9bae87459b1aa17d5e,0x581cb3cf19bb3cc738,0xabe0e25f4806665a66,0x85a2574bdc7b167c88,0x99b832f16419c8db3e,0x61059082191627d0c8,0xc391613367591d65e,0x11257c5e80400542c3,0x2968ba6cdd6c99b31b,0x244aa257abc4bcca2c,0xf81cb3cf19bb34a40b,0x7e89d42f3cccb4c9b0,0x67fb5fd07e7f9faa42,0x557d5f1e7d9fee659f,0x3902db9f8f1f9fe7eb,0x679e3376791f1f581f,0xc27305339ac7e7039,0x286e900799c4030487,0x73aa231286d286f329,0x9d51ce8f9e6803cccc,0x9f3cd007991e3e6663,0x45659859e72f2fd018,0xbccaf6200c8618ad,0xacd491b6cc58f62ad7,0xba72eb038e0d44bccc,0x8423fdaf0bd6ceb6d0,0xcc02c467446478f]) (by decide+kernel)
def s16d6_14:=s16s 10 [0xc8064ae3390681926f,0xb4372fb2d8fc22c813,0xecbe1ee5f65d685d08,0x1f33187b97d9843dcb,0x665]
set_option maxHeartbeats 0 in
theorem s16l6_14:s16L6 s16d6_14:=s16g6 (s16h 94 401 [0x83cad54677b33d9797,0x1ca4ad2d6413312e6f,0x2cce2c171702c8bcc,0x57cc0099b88016420,0xcfe7a266473b9e4109,0xb320f3ceb3cfb3b399,0xf2b9cf3ad5336d336f,0xc18808c6284]) (by decide+kernel)
def s16_d_6:=(((s16d6_0 ++ (s16d6_1 ++ s16d6_2)) ++ ((s16d6_3 ++ s16d6_4) ++ (s16d6_5 ++ s16d6_6))) ++ (((s16d6_7 ++ s16d6_8) ++ (s16d6_9 ++ s16d6_10)) ++ ((s16d6_11 ++ s16d6_12) ++ (s16d6_13 ++ s16d6_14))))
theorem s16_l_6:s16L6 s16_d_6:=(LevelN_append (LevelN_append (LevelN_append s16l6_0 (LevelN_append s16l6_1 s16l6_2)) (LevelN_append (LevelN_append s16l6_3 s16l6_4) (LevelN_append s16l6_5 s16l6_6))) (LevelN_append (LevelN_append (LevelN_append s16l6_7 s16l6_8) (LevelN_append s16l6_9 s16l6_10)) (LevelN_append (LevelN_append s16l6_11 s16l6_12) (LevelN_append s16l6_13 s16l6_14))))
def s16_x_6:=toC16 s16_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16_n_6:570=s16_d_6.length:=by decide+kernel
abbrev s16L7:=LevelN true s16_T 7
theorem s16g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s16_T 6 112 112 570 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s16_PM s16_QM s16_C16 s16_K16 s16_t.perms s16_x_6 Wp hs=true):s16L7 Wp:=levelStep_fast (nl:=570) (nx:=s16_x_6) hs s16_cfg s16_l_6 s16_n_6 rfl h
def s16d7_0:=s16s 40 [0xa3f097445e3012e5e,0xf23b1f8d48fc5947e2,0x12e5f097345f0012e5,0x3f0975c5fa812e5f20,0xcf1fb338fc2747e512,0xd17c0402f98805e0,0xe02e2fd4805f2100bf,0x4c5e0fb1f9688fd20f,0x98be99d1744262e98,0x51317c8262fa6345f0,0xba182f18485e4cb8bf,0x3028bc6029cbc63d17,0x61d1744182e88305f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l7_0:s16L7 s16d7_0:=s16g7 (s16h 1224 112 [0x17a8095f0223d1f813,0x76c25538f0980a408c,0xe115d0174a5eb82e91,0x12f78bbc58a13dfbd1,0xbde12a52d6a5305de2,0xf7ec8784e97178b38b,0x86bfd297a45305d219,0x49c49cb61f641afd50,0x5917bf62d7d3897adc,0xa0f64134454442b223,0x7914bd2eb374de41af,0xbf623c2495760ac253,0x15dff1738a25c5a04f,0xb0412f4017a52a9540,0xf12006fe4e27904a37,0xc6f22d2f8885600ba6,0x978decc5995252cde5,0x43553082e9bcde45d2,0x4bcc6f37f5984114ac,0x282f9a38c0133284e9,0xe6104b5d60845cd995,0x49c48b5798a47e4e8,0x7f145f8b25f168b2c2,0x27a522f1296446f663,0x9bcdfc9ea79849cac8,0x37f4de25cc294a565a,0x37f48de5ce2d165290,0xc6610577ecc612c251,0xf2d458f56613cdd226,0x8f099798a65894035b,0x427bc58213233efd8f,0x709efda8f0821db84e,0xd1e1102402184e727d,0x8e13543e123609f7b,0x2756727de09efd8f8f,0xa3d1f01320eec20a54,0x4e27f2713c02604c8c,0xf14ebbd42665456f88,0xd1032943e4e5bfc9c4,0x505ee2139ee9d5beb7,0xc6103295b900373dc,0xe8fc9d1c820b104cc0,0x417171486989e44804,0xd9830098e6105341b8,0x18a434861f201644b7,0x85bfd4fe4f53d290d2,0xa5cb7f9234f101a048,0x26a998426b98522b7f,0xc964b004f3748988,0x8bb810bcc90d983309,0xf0880ae13b4134173,0x7498ef63beaa8784ed,0x450ef38ba63c211671,0x7625d7083b7e04ea78,0xab82e802eb0cf58210,0x5675397d51fc0554a5,0x77e8a22ea90baea7d8,0xf3bc529fa7fa2293a8,0xcf67b04ad0835da7e9,0xe1392cf67a233d9e88,0xbf8baef209d4a4ef11,0xc480544ef22cf312eb,0x5c77884acc514b21bb,0xee20b9ef5af1de02bc,0x20802a5d98a73dc485,0xa196243522cf322cf3,0x9608298dbc826645d9,0x885f156660806de59,0xf8baa77e7decf908b3,0xf1dfc9a7d3c43dbf3c,0xc6a0032077d0619061,0x6a55a89de81e683a10,0xc830eb831dbc4efed,0xca02b9aa10ea830c83,0x2faa003c66ce4b3000,0xd228dc26dfb78d48b3,0xf84ea84f016867bc13,0x15dbb5051982c805e8,0x7c5d76efa61da3ea94,0x7ea14d753ed204e807,0x7e96bebf48a54e5d2d,0x403b309e94bae25d7d,0xa956a8c27ac122ecc1,0x9e910bf784905c2052,0xf2760b820ba5b09db0,0xae032291478d184147,0x911914f50e4695f234,0xbaa809115dace59b12,0xe89571fd3255a75472,0xbaae47d52785d27f4,0xf355dcf73afd445f25,0x5f5fa9f3afafdca529,0xb3dce2733d4f72349f,0xa13bde33494a74a75f,0x8e638c824864c24dd7,0x24253]) (by decide+kernel)
def s16d7_1:=s16s 40 [0xc1a2f98005f301065f,0x98685b3040b660817c,0x30e5f4431f981472f,0xfa228fca047e30e3f3,0x947e607e61717ea182,0x8bc91117b40bf40fc3,0xd1744222e8a445ee88,0x222fa2345f0088be89,0xd485f44b8bf51117c8,0xc5217cbac7e29a3f14,0x88485f1c31f8d68fc2,0x9020cbe91d1744242e,0x24345f0090be]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l7_1:s16L7 s16d7_1:=s16g7 (s16h 1352 204 [0x80646873daa7754013,0x8427542110240cf6e6,0x77ae410523ae94f66a,0xdd7ce6b5d7004aebe2,0xd1696b976ba8c81a0,0x6ebeb8901a4d297b5c,0x23b7799665475c80d3,0x220355a406a375f5d0,0x355a04035da5281acd,0x6c378b5fb3e58e6b5,0xc813bcf90b32a4cd84,0x274b80825335902aaa,0xd6681b2dd7bb95dc0,0x5120361a4069b44b5c,0xbc42e2e250369a59c4,0x2b7050371a61206db4,0x77509c2d4248d680a6,0x85e20379a181bad0cb,0x212209df82037db80b,0x17605c319b2e024bd7,0x53afae209debb04005,0x94ac33ae832070375c,0x4c41475d0140e1696b,0x281c2d31e339fc478,0x4813daf011dbb2d5c,0xbae5290cc966125ab3,0xd4d9cebeb893ddeee0,0x89adc5afae251b6734,0x5cc201c8d038da2503,0xe9f3982d806482588b,0x81b4d22622d7e4e3f1,0x962d3e3c2584bae452,0x148014aa5520051750,0x84c0e56a8281c4de2e,0xced0399a4095c067d9,0x5c1952c4784c718901,0xcc27b5ddeba02d7922,0xb5c30f5f5c52074375,0xea6eb897338a4074b4,0xddd75c4bae20a435c0,0x4d2b57f220359a812e,0xf275f5ca5c2e08281c,0xd0c34a162125eb005a,0x78acd85281bed281b6,0x1df84e2eb9738a072b,0x5bc5820b4325fe8264,0x1b5403243c3b905038,0xcd567355bff95ff03b,0x44c450fabbf77f3559,0xfddf6fe451b1143e1e,0xd03c1ad77eefc3c4ae,0xcb0f0ecffd86ef81e2,0x372079b6b3559cd508,0x9108bbd00bbe73407a,0x3703900bbf7f0e552a,0xf869ff8703dda07b,0x81f4d017703e5a1f8b,0xe40fb6d66b34033a1d,0x407eb4aee5dfe80fc6,0xb4100681fed203f9a,0x6a0f08bebe20409a08,0x20ad1190411a608103,0x19b4131c154a5ad0c8,0x41da52c3ea9078404,0x5b410c5df3810210d2,0x7c0808534425002042,0x97fc0ec68d17f01437,0x3cda34cecee2a38c6,0x419b54082b44501f6d,0xc8216dcc3c10a6c8a0,0xf878e45f17c10c688a,0xe02578c8d021ad17c5,0x468e46f8df1ce7677f,0x7a0420cf60807e340f,0x355b0f20808735298,0x807eb6a5d845d0fe2,0x6a1fc977dde4422ef2,0xe1e44194a1f1743c46,0x345a408834810f6c3,0xca50c8a1f0f3082f7,0x1fcda977391633204,0x250fc8216d27bbdc82,0x177c26fe400a4137d6,0x800350559f277f0c30,0x8222d0ca5ec8218d00,0xeee187c4087b48a1e1,0x24d0c3e87f269f4f10,0x686180bb9087906182,0xa0c32e0ea21dbac0f9,0xc861f90f341d707d0f,0xee30f0451a18226d20,0xc33ff0c3c0c32e0c6,0x441e6a830cb83a0c32,0x66ce4b3000ca50455a,0x43b5581f4d0c30177c,0x10e6821ade0c1076d4,0x44b5915deee187770c,0xc101166902205107b8,0xff7040da496b10860a,0x82636220783c8988be,0x65981186a608bb5850,0x660465a0f14d3269d3,0xd22a62277f7fb8234d,0x238d62941e24528236,0xff61011e6b09411d68,0x3c2023ed005170050,0x40fe3f712d040481a,0x1216a603ef00bf7fba,0x44dc08529703c4aa10,0xa08091b6c2302e7102,0x5ce28957848208df05,0xa9048248d6090479bc,0x50499a00a092b4a552,0x19b915d34c452b8a62,0xea609049db4980a14f,0x25699848a0a7aa423b,0x8bb4116683c1fd45fd,0x943530783c1206a60,0x48da98254d04a5a34,0x92569d50248d4e2789,0xa04adb49d274082b6a,0xd404b5a80f148258de,0x520983412f6a55025c,0x1326a520fe4c1316a2,0x60247ff09d252099b4,0x6902642484e72608c3,0x247faa1098d0268d4c,0x4e48d104f03d118244,0x19683c886ef12779a8,0xb99047798900a883c1,0xc0f015e2e0788404d5,0xde660b9ef1e79f156b,0x8d3590200a976628ed,0x3404b5a4422b1c6440,0xad4bb]) (by decide+kernel)
def s16d7_2:=s16s 40 [0xe91a16c8242d90485f,0x3f2dd1ea45c5fa890b,0xa2f2278fc7147e5da,0x8e85f7cd0be41f17df,0xe868bfd1d1744742e8,0xbfd0817c41c7e26a3f,0x28fce147e40e3fe8b8,0xba24e3fe83f0991f8a,0x17ec7a2fbaf45d11e8,0xa2fb4f45f21e8be6bd,0x1a23f10b1f9c38f577,0x29517829d51791447e,0x20a8be]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l7_2:s16L7 s16d7_2:=s16g7 (s16h 1348 283 [0x2ef16dfb7890b8ba84,0x6008125694a2e2fc5c,0x7300904bdac10415de,0x2ea89665d507e609b3,0xb741710145c5d416a5,0xc37340904c1b81209b,0x9d34017881396e609,0xe848262df09c805e04,0x2880789413b6d4a5ea,0x9ad78a09334a5cce,0x783c45781e2904f1b5,0x411e6d6b95af16a250,0x719ab5109ea9405582,0x504e9b5aa41326d481,0x8c7dc7198f761d94a3,0xde087013e6e6027ad1,0xda402331918e821077,0x10e0280d221180204f,0xfcd84688348861d8e1,0x23009a1d8284da8e0f,0xaa0a1b73011d6b9880,0xfd834949876380a237,0x8652693a1dc0c2ec1f,0xb11881316f6180a2b6,0x1466c8c008a338943,0x96f6f9809eb6388663,0x69660ffcc701476863,0x5c5c060286dcf3013f,0x9a1860308060a2b730,0x61108c44cca4e93051,0x9d4240a43704b3080,0x27cd41018e0292dc6,0x3048460288dfbfdd02,0x6908eeb93e62099c46,0x2ca10520295d31a57e,0xa4fe88c122295d5f92,0x50294da019431a656b,0x9ad440531a318a67ff,0xdb7fe8090353cfe982,0xc9f526602a0d4aa053,0x4aba634aec0a8b4047,0x6602a8d5fe98e02a4d,0x6798f091c7e123709d,0xfc4019dbb6004e12cf,0x102aadcc676cc20b9e,0x66891860531b1f2737,0x6a0b32acc0abb44815,0x40535a83c26fad014,0x56688212bfff157163,0xbef095296a25bfc881,0xb415a6890b8b896713,0x1576b0cdff90f080ad,0x2bad2961e240ae3488,0x5099c425760af34010,0x4ffe59e33620482a0d,0x8b30881606902bed10,0x4a1865c50571a25bfc,0xbb0017885c5f8a0b0b,0xa56501820b54384401,0x94b510c0a8b7002730,0x1378a2d980b0b415d6,0x784e14a4eb3050180b,0xbff94aa598120a9340,0x6802d002e610029002,0xe71302ade9e1388162,0x6d1f1e1073022ff909,0x40b2b4881646c8c82c,0x9df0599bc4eabe2c00,0xc3b059da77cefeb910,0xaa4470ef75681deeac,0xa02d0da4a44a44aa44,0x1e0f1a47e8fd281696,0x451f82d4dcc483ffdc,0x5fff982d8d2cc16b6d,0xd1fd416f6f5416e6e6,0x3c20c7213176e0aa8f,0x30c3bd958876e0b54a,0xa905c1b5949a4a8760,0x16faa4a6a929c05c5,0x2a82d4d0f9505c9b94,0x2de0ba34390705cdb5,0x36a0a05d5a016f2954,0xbb18547540b437a816,0x3515882b5d7540b836,0xe735f05ddb987fc686,0x4b59fc8219e61af8d0,0xf05c5acfece67f260b,0x71033f55688298dc35,0x26602f2dc05e1a318a,0x637eff7309df7ce4e6,0x26e6307f6610542c0b,0xc0bd344ab8807dc17,0x5b0bdcb30366128e31,0x9816469006e7b88275,0x5eda4cd5cce6fffcd,0x7be9ac3cce6c00c2f7,0x838da38d9817868061,0x305f1a187418798f1f,0x656906182d4d0c3a0c,0x300b79102dcdcc30c1,0xa0c305f5bc182e8d0c,0x275c98003cf5e8aca5,0x8458cdd8880bcb4ffd,0x7e6861f106b7972df9,0xbf7fb984e0f8a830c1,0x2fed62088032205bd,0x769000f3565c1c7191,0xb83e2a05bf38b31017,0xab430fb05aac0b3b45,0x580c2200d9c1e7060b,0x918cc200c0fb043c9,0x18068c63ee38c87b0,0x40605a51c7de0870b3,0x8c8b04804663231e8,0x847e10708870182691,0x83190f08380c1b48,0x1b6c784f656b824023,0x1846c0c109818240c,0x5db82b8c0605ac0aa3,0x8120cd042e25e30824,0x34020e002818612231,0x30cd0615a256fc80c0,0x1c22ce2ec060db9890,0x413b1010308dcc1717,0x198403088705398]) (by decide+kernel)
def s16d7_3:=s16s 40 [0x2ea2a8fce2c7e7123f,0xa72f853ba2e880a7,0xe2f8539a2fd80a72f8,0x28be2323f0e71f8539,0x17c5b4517c32c7e196,0x32f8a745d1028ba205,0x89e28d17c00a2f8a08,0x345f6c00be47e3f202,0x1691f93d8fdb102fb6,0xfb65c5fa8d8be2d22f,0x417c63c7e82a3f1df1,0x282f90505f5068be01,0x60417c62c7ea1717ea,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l7_3:s16L7 s16d7_3:=s16g7 (s16h 1380 391 [0x5ef16082d0cf53c784,0xb9c5ef169425d80f0,0x52ccb3209e884b877a,0x827ac1241d89503bd0,0x5aa0052005e9719b2,0x9d425f5117d4a588a9,0xcc5618a351baa67515,0x19f922ce3589f2859,0x27919ecf309af09014,0x19e612cf67a52cf67f,0xe4febbcc273a986124,0xc015cc1bbcb8377e49,0x488032b51bbcb85d5e,0x70184032b51c4e2759,0xe20abeff7c66c209df,0xd2e512a22cc122fdfe,0xe7bf4bf544b0421165,0xf9efc5a8bdcb5a96b5,0x9efdad407397553aa4,0x2ee7cc1ae3300ae59b,0x6550914a259d512c8b,0xa51ce24a2550a6717,0x70806090e104efbf73,0xdf8bb233d1f1e13b08,0xec2eeedd89778b0845,0x210dbf8bbc59410c6d,0x2c220dbc8bac13a83c,0x70275027b001617147,0x598447b646fb621041,0xa7d6108a16f11844c4,0x770534c9a74d9664e9,0xfeade4545b11272eb3,0x5c808b7e1485bf8856,0x1002a84ea78213ec00,0x988a5714f30826204e,0xb4980a14f198022ba6,0xc308a12ee934ea8827,0x2b4ff5a7d82930829e,0x725d179985a1b2da64,0xb6d31a4e35d4f317fa,0x576b3293cc4c9b6e8e,0xce955dcea60067aaef,0x8467f099867e4c59fa,0xe42098e314fcb215a7,0x842639d4cc6284609c,0x6ab93d828c122119ea,0x7820b304bb9012a842,0x38b3389de097547085,0x5af600af1760a772b3,0xd4c11aaeb5ed6a00bb,0x72b208239cbaa28edd,0xac719112ad888c57c4,0xfdc2717551cbce2cc1,0xd5b005d805e5c8277d,0x394a28c5c84d558023,0x22aaef0824859743f4,0x12c84aa60990ac09aa,0x7de833c4f4095f7802,0x12ea53df79dceff797,0x9845da90fde5dfbfef,0x53cd2f66266a663085,0xed40311331133284ea,0x804f663f7842e7e722,0x4b093c465897decdf7,0x542555d10f7dbdb917,0xe2fbfef10771f640ef,0xe8a99aa8c227167fd6,0x903b90f62774467ecf,0xde4cfd9fa1644c45f7,0x22aa22aa308ccfd9ff,0x751ec82007be929a2a,0x7bededcaa5514c8b,0x87e2c3732c3f4df039,0x94545454613a01efe,0x282ca8b27bc6dc87b1,0x3e94d15169f4f0d3a7,0x94fdff7f23e629e8fa,0xfbfbf78d3c7efe97de,0x64a79883dee587a790,0x899b0b66e91006a22a,0xfa52cc1d3f9b19899,0xc38067bf4b4a40343f,0x684215c113cc01ef72,0x8412c8cd5504d51155,0x7ea8478cc6c33dee47,0xf099ce767b969bed3,0xfa8cf56767bc33efdf,0xb2025e24f012f20838,0xf13c025662802a337f,0xad7a6f80af67a6f90c,0x9f66a9980274df4077,0x88ae79b3cc4106acdd,0xe00c98c7c826722d9c,0x8e433d1e0200c7f33c,0xfcf3ecf566fb3767d9,0x4fa7f57a9e194a1d71,0xf568805444df1a7e6b,0xdf1af4dfe47fa9e28f,0xcd966c66ae61c7e6fc,0x652d6acc3500d44554,0xacd0fc3e02a2d5af30,0x5115540471ef1fc7c6,0xb212a882642901584d,0x57ce6b395700c9e104,0x833d6ecc71b6666b39,0x6cced3308cabf346cc,0x3399d]) (by decide+kernel)
def s16d7_4:=s16s 40 [0x5f0a51fce1f88345f,0x47e21717c4342f882,0x17440c5974405e9743,0x52e889c5d1068bb604,0x8ba21a1744102e880a,0x745d103d101825d10b,0x8e8ba41d174d3a2ed8,0xe7263f4691fae745d6,0x17c804197c5ac7fd87,0x23f3951fa358fc20da,0xd97c00ad97d9a47e3c,0xc56cf17c56cd17ec0a,0x1363e0b51f05a8f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l7_4:s16L7 s16d7_4:=s16g7 (s16h 1586 460 [0x38ef4cd4cdc77a4d3a,0xf663bf731841dcc673,0x31dd8ee4ccf78f1f8,0x375b38e3e6cc1c79dc,0x9d1045366563e6eb13,0xd2525256735c8efb54,0xfefd889788f7c82f17,0xc8897f50897fbf6025,0x2f3a2f39f6a22fee79,0x12a2f17d7bd5ee796,0xa5dafe2ce2573191f7,0x5d2282d467dfb41e13,0x56f1e3dbf75faf07e2,0xf47eb7148f1c3e4d27,0x6de3c7b78f6f1e3f5b,0x1f3c66c20cf6f6e31c,0x1f3ccce7b1fa223b17,0x3f6799ccb8e51e3b17,0x39eae210033f43c7eb,0x1cc71e73d61cabe722,0x9fb38247cf79f901cf,0xb3f24c664be7e7305,0xcb76550e2babe6269d,0x1ecd8fcc10ce012399,0xf806c7b63cacc1e63f,0x2d9865b16cd5c62190,0x65271349014033b8d8,0x1f31ec59eb935494d5,0xa56bce47c87b00ce21,0xd0b0e41fb52ae961f2,0xd5d414258b3f23ea19,0x5daec7e22b3a95fabb,0x7b5d0a265baa2e1b01,0x1fe3fe8d314da7621b,0xbb8ff1fb18df322df7,0xfd59d490b7d4603662,0xa2f1b2159d516b114a,0xa4ea2f8dc1ae854ffa,0x506ba94afcd8a253d1,0xa5673fe691199cb18c,0xcb327cce8c69997ebe,0x404685c718e733bd9d,0x89db33b4caf9acabb7,0x631d74d86d93d37723,0xceb2bb53531dcef1e1,0x9ed9e2da7edab2da71,0x3ad98bd7d1960dc719,0x3f47e5f4752bccdd59,0x381fcce3bf733a9d99,0x137d4f549d3d536677,0x5db746e3754a637547,0xbfd586b178bc054bf4,0xfb97e5f97cbd5fb2fc,0xd68ab97d388bd3fbe,0xe9d0b11ee5f25593ad,0xbe8bc5f2ff4bd38bc5,0xf83f014a7b79ea550f,0xd97ec1f83f57cabf41,0x9292b39aa4e3afee7d,0xb555e41fa6bf5e0292,0x5e9c07be2fde4d566e,0xfbeebf5e0ffb3dcebf,0x36bfb68037daea7ae8,0x79b67a368bb6b1b6b2,0xb8f1ded7856b669b78,0xb2bea7019e6b00cee6,0x319face9c6399afb98,0xf1cc5666bcc535b9af,0xcfd6e058867e2fcb8,0xb2379ea56459facfd0,0x1c7dc775e53a701948,0x88cf45b3a71e79aaf3,0x785eb69881b688b9b6,0x19579cc1674e7f3e6d,0x72f5e79fcf415a1af3,0xfd958619fb2019e8b6,0xeae231f57d8eabec5f,0xb49db5a9b63dbcc20c,0xd6cd32bec38dbcc409,0x2d5b31fafb21562324,0x4dd0e74c643e2324bc,0x9bd5651c2de204dd2d,0x12bc1671144a37daae,0xeb4e6fd37555f71a57,0x9c023ea19fcb671f68,0xf54cece23d8b3b1601,0xec63e6701431c7fa2f,0xe12371930cfcae2ce3,0x239dc8e6636198e3a1,0xfe8a33d84ef1f83be7,0xd8c6289c73ad9c8c6c,0x773b3d1a66162de190,0x67f445bb3f8b71cce6,0x329b4c4a224519fd44,0x39905f5380c4e1bfc9,0xdfc801bfd8a5e733b,0xf39cecf7c233f8cf40,0x119a21f018a339412d,0xc667b28bec14b3f21f,0x1825c0c4a74da5a26c,0x3909211a784011d846,0x663231a78f0838e106,0x50e110e74884600804,0x7be4cca18d4255225,0x41dd47bed473b9988d,0x9344030457600a888c,0x760978621fa1ed0626,0x719e3c70c898677461,0xc5c066645885e6389c,0xe223f272693a22f305,0xee0e733203339119d6,0x3f9333239dc609d439,0xb39fcfe41c11967e7f,0x354455460a0784e767,0xefd8f8f08259095541,0xbe4f7827bc58213233,0xf76139c9ef2698784b,0xd80f1e139cf39984fb,0x27a9c66c4037d827b,0x9f779156426a80248,0x13eaf600ae6093d382,0x89f99d2f127e656527,0x4376798500664060d7,0x736728184225984668,0x992cc966a66e97eae6,0xb5e4f356a01a934ea9,0xa01b22c35e67b91376,0xce6a842750e2520306,0xd00b629dcc4a473b29,0xd839e805bccce473b3,0x417020c7de12423f09,0x31214808d02382908c,0xd876382518fa5989c6,0xc7599b7c4475b7eb6f,0x39dcce8]) (by decide+kernel)
def s16d7_5:=s16s 40 [0x15c59c7e687e1263d,0x342f90005b2000bf60,0x60d17c7747e01a16c0,0xec2e2fd8205fb068af,0xf2f11f8c68fec0c697,0x19a3f0cd345f346ca5,0x68be24a68be68bacbe,0x64bf607e699acbe8ca,0x687f68d17c5647e685,0xda1a2f90345f3c68af,0x1f8e38f4a2c7eb8d17,0x640f16c81e2fe617e6,0x203125f6878b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l7_5:s16L7 s16d7_5:=s16g7 (s16h 1291 208 [0x5b995d180a04d5b5da,0xbadcc0971a318fb06b,0xee24f77b8e0fb11184,0x98431ce4431983bbdd,0x5d18f38c620ee3ce31,0x95d99ec2ecac31cf9c,0xe9587efc38185d9cfd,0x8366da98ca86069343,0x66094604bcda195e95,0xb4a3228e064639091c,0xc2576e1618221812f,0x4db9e777967984b4dc,0x84b8dc8fc99821ed03,0xda373cf24fcf3b7cc,0x71c17171cce7333a7e,0x12f37305c5c73b3e7e,0xd6a63388702606e0e6,0x9fbaae3d74ff302616,0x84c4dcc702586e1732,0xe62301ae6a0ccc2636,0x72194fc86674fc2646,0x985a2302656e0c171,0xb704baa2339f10210c,0x17618c84badc20812d,0xc27604c2dad40600af,0xc2cc14c0985a6339f0,0x107fef09de3c604b2d,0xb1b0120bd3441684e7,0x666e637618412d0407,0xb208d0641ed6c6a102,0x7841a888d0216656b1,0x21c66ec21907c5b83c,0x4ced97cf32e97c12ce,0x119c421b089b8804b8,0x598acc1e61897e7e76,0x4cedcc66cc10c0f93,0xd5040302686e360b66,0x5ba5c8b0c1638c83e8,0xcb0c2716002ec66ad,0x6884012e4541915072,0xe73811e3720fab41cb,0x9832f9cd07ce682696,0x8972012e44225f32a5,0x784e209a1a025f9c38,0x6320fb37bc24b9173a,0x7ffe62dcf7e21c5058,0xcc030bdc26a6900af1,0x4135349988580559b3,0xa135b48b5f5c539ee2,0x9b0c256ac41026c694,0xc138b5d01f76966549,0xe16f16182b0905edb,0x139ee25a080fc36c24,0x7e7ea8234d660559a6,0x609b9a4c24136b6b5e,0x6930bdc010b08af100,0xdac32287c3d2a9026e,0x8e322ccb3763c3db5e,0xdad59b3cd9ab995266,0x44a879143c23d683f2,0xdf9beffbc734cdc77a,0xbf30e3d9b1e137b4dc,0xc89bb2d9e6cca806e3,0x48802bd90735b9f33d,0xd91601566ecf8ef5cd,0xa36051c723231b0f08,0xcd98019ee44dd8e25c,0x80183609adbd509c1a,0xccc582716d6bdcfcd9,0xa6a6e7f9fa0c9883a6,0xb43cb84e4d6ece7f9f,0x606b373c7b307ce138,0xd379b1ed98878cd998,0xb33b9f1f8f08f9ac0f,0x6a1d426c686639f319,0xec0999b5ec27ea137b,0xf5abdcaa3ce138b6b5,0xabcd96c847ed07edbc,0x38b58601b9f9c057b3,0x82aadca8606bb4327c,0xc8343907a0c83a0f81,0x98dca93e0db36a3ce0,0xe4fe0480d27c1fc683,0x1cf41c9f27e8273693,0x9c46542666e604aad0,0xa039c83a8e709d1a03,0x13b34b9c27168709d5,0x3c7841ae6204097da4,0x8c41cf98f1f2191660,0xee5984e8dad4073910,0x8402d6cb726606c349,0x9e613835873ce42416,0xc276579c6b802b1c7,0xa459e78cca100548bb,0xc4cc839f04bab90809,0x756d6a232b500c194a,0x56a633ab9821b08982,0x211a784011c82cc1ae,0x286330880a81063909,0x27768c63ec0462133,0x1680c20195861070b3,0x66486500c20803019,0x78680c20182f812b34,0xb302796984e1840302,0xd11184f4dcc01918c,0x64277690431196604f,0xe60b8b8e714bcb95bf,0xb3884667399a102786,0x4325d86148b338870b,0x104f8d209eda28382e,0x21813f37213eb51106,0x833410b8908c226199,0x63886e32426108c604,0x1b820b6f6f9e613fb,0x2d0618502dcc4b330a,0x21f6d25000c0dc6e65,0x6dcc2826f668812134,0x1f6f1a84f6dea850]) (by decide+kernel)
def s16d7_6:=s16s 29 [0x3e4be2123f109205f,0x4be47a40be406b4be4,0x10a40be404a4be40e4,0x6497c80ac97c2147e,0x50e3f20b89e41a13c8,0xa9a17c22c7e116d0be,0x3f46f1f9c18f51b47f,0x97ce5c7eb99b4be1ee,0x70ac97d733797d71c2,0xad1fae2f12f97c8fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16l7_6:s16L7 s16d7_6:=s16g7 (s16h 1015 641 [0x35a04001894c1773e4,0x5686142343a0c3009c,0x65c1f11fac84a00828,0x46f82065e21717128,0x3378b00784c15a7c25,0x6ee6131e3f0720a14,0xfbf86180bbe06143b7,0x9f061443783ae0df56,0x290d16c00691b6a537,0x512d0ca5447d5dfae9,0xebba967ab220a29a18,0x2dbc8b6fdbc8207772,0x73004ae3652e10516d,0xdcc026f566138a1443,0xb9e7c5d50a35b98518,0x291e387c9a4ab78e1c,0xcf780b78e39c78e36e,0xbf390a3dacc14737b3,0x1b1f33cf7a1676b2e7,0x45af7bde22de3c70a4,0x661493739236e0030a,0xf5bc7b7b718e803ece,0x1f1a997d50a4dacdd9,0x614ab430c2946f061f,0xb9e76f990a59b91d40,0xcf357d5fcccd5f0a39,0x76e7668eb1ce7cf3e7,0x14237b9998e7547029,0xa94db4ad8518d0a25a,0x6d8f6c79a2dcb90641,0x9aff5fc7cc7cbeaef5,0x1a3842b6cc2976e679,0xc012f999daf33970a6,0x14cb65f838530de97e,0xe4414db404b8534d0e,0xae2db52dbb6de3d9b1,0x6989a829c6e336298d,0xb5f363db1e32e414eb,0xa6d7fafe9b2ccf6b6b,0x25f30956cd88abc197,0x7225c857cec32fd86,0x8b0e1e5f311998f1c0,0xfe7de5772b6c7b200f,0x75429e6e6642b61cf9,0x3ed8f98191607e71ae,0xf61764bcbe5bdbe605,0x2856f68bcc1717cc1a,0x529b695b0a35a14534,0x936b3e147b59f345bc,0x29e6e662319f67f302,0x4702a068e663815034,0x2a26910017908150b,0x30dcc5c5c7366b71e1,0x4186248ab20a81b985,0xe1defbdf0f990c320e,0x20e595ae61078ecbc0,0x1bdf0df46c31717ec,0xde292dd43691b6a1b0,0xbad5ef8522d0f81a44,0x7bf62b2a1bcabdf329,0x81c29a68532d118f2b,0x13a0b32a72bec0a85b,0xad5d848546de2c3052,0x2a26f390e58412e04,0xbb001608cd4aead681,0x93a6f0c2773800f840,0x454c454152349046d9,0xd2ae9d65336c0323ce,0xe9b39a6ce59d78eebc,0x4d21ce2308988b3079,0x9cf8812473f10f3854,0x642a56e204cc1211,0x1761020184080651af,0x611a8f0831b84988d8,0x286351dba66dba305,0x3ec446619c7d8c7cce,0x6e25cc4703231c0f08,0xd2cc82a66d66625c44,0xb3a0aa1b2fe5fd054e,0x4dcbf31cec2397f2fe,0x669b76dbce5fbd8dbe,0x6f31e718f35bdb5c1b,0xce2231e7111e72fcbf,0x3872946a2dc1f16361,0x5ec1a806ce0fb10e6c,0xcb0883281660d472b,0x4826998700140c109d,0xbb04a90b652adeb78d,0xf9398351cad7b06a01,0x3291b0e1d291ab3000,0x266cc1a90c01501820,0xf161c3cbcbd6a2c003,0x99835419d5cc16001,0xc323c185d82090670f,0x87e7e7ad458007cecc,0xe60d6060060019bac3,0x7644cdbd6dbe2dc4cd,0xebfe798ef2b02a96e1,0x644cdc4cdd30ccd6e6,0x339dc66713365eb79e,0x81e]) (by decide+kernel)
def s16_d_7:=((s16d7_0 ++ (s16d7_1 ++ s16d7_2)) ++ ((s16d7_3 ++ s16d7_4) ++ (s16d7_5 ++ s16d7_6)))
theorem s16_l_7:s16L7 s16_d_7:=(LevelN_append (LevelN_append s16l7_0 (LevelN_append s16l7_1 s16l7_2)) (LevelN_append (LevelN_append s16l7_3 s16l7_4) (LevelN_append s16l7_5 s16l7_6)))
def s16_x_7:=toC16 s16_d_7
set_option maxHeartbeats 0 in
theorem s16_n_7:269=s16_d_7.length:=by decide+kernel
def s16_d_8:=s16s 27 [0xe607e987f007e12e3f,0x87fd07ef87e907e887,0xb0fc50fc29c7ea87fe,0xfdd0f440f440fd40fd,0xfb03f003f15b1f8418,0x83f683f203f3c3f343,0x5c3fa]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s16_l_8:LevelN true s16_T 8 s16_d_8:=levelStep_fast (nl:=269) (nx:=s16_x_7) (s16h 1426 112 [0x545d2e912bab8fb157,0xf7bdf4842ba8f62134,0xd8bf7bef7bef7b8fbd,0xefa52f48a5e974bbef,0x1f3bef3bef3be8fb00,0xbb77ec43bef3b17e77,0x7a9d4e885731ed83be,0x57e77ec43bea53d44a,0xb7f3b8f9df79df5dbb,0xa768023877d10efa5d,0xfb7f4ba5dadbf6f4ae,0x4cfd69a7ddbf6fe96d,0xcb2e93b77efdd913bf,0x3de2f4a5ebbe93b02e,0xf94f9f79572f64ae03,0xd3914a9cba5de76294,0xe42e5172e9632ea728,0xeddabf3bf621df4a54,0xec5c5c5dc7cefbcefa,0xf5dbbea076e2baa4e2,0xbddf35dcf68067a61d,0xbddfa577bbf4ba5dab,0xf65ed3572d2d1d65db,0x5e9469c93c65ced5d3,0xed4d64ec0274a2e42e,0xe9a714109764efcb76,0xa52a722953974ba294,0x7de8d5d5c63efb20ef,0x8d43bef462e223ef4,0x6223ae75d73afa01d8,0x621073b99d18eb339d,0x11bb771bb7649fc9d5,0xec95d38fa9a7140090,0x59748ba518a7da6ae5,0x2c7cec8a54e46ab263,0xb10efa42e5172e97a5,0xd76efbcefbced5f9df,0x771eb10efaef96fe77,0xfda8e9afd35f1771a0,0x1a78e96f5bdafc7d6b,0x38fab7adf1f56f5bfb,0x7a3575718fbec6382e,0x46613bd18b888fbd1f,0x4808c02778bd2c6ec0,0xf3bf621d8e16674631,0x8f9df79df79df79dab,0xa598775eb10ec5ddbb,0x35d4f69349a4bb102e,0xfb2f69ab930174e9c5,0x65d29d59749c564ae9,0x86b0082ee3e9fac93c,0xdf964ec9656eca4d65,0x5d14a74d3804002eed,0x407b76810c0bf45cba,0xec02ba23def7d15157,0xc9ef7bfa5d2ea05731,0x17171f69c7df7bdc7e,0xf7bef7bebdef7f7dfb,0xef71f7bef7b5701edd,0x3f8fd2525184ee7b1f,0xf442bfbf7cae03da26,0xb8fe3fdce3f8ff73dc,0x1d3aebc574ae3ef95f,0x6767ae80f6eea3a2ff,0x5fbdababfbf7cae62b,0xc7efdf33abab80f621,0x5facece9c07befb8d3,0xfbf62cfdf7d67678f9,0x35c76ebd35900d91ad,0x9d9ebff7dfbec6f2b9,0x7674fefdf634f1a1ad,0xed9d9d3b3b3c7cafd6,0xd645364bb62afd50af,0xdad71c6ae9d71e5af9,0xf1bfd8d3c6a6b1be37,0xfa3ef47d1be37e3e8d,0xe223ef47de8d8bef6e,0x63db5d124d80aef462,0x746300aea3db1af328,0xd11eddf7bef7b1cee6,0x34415e3ef7def7def7,0x2e015c87b109a4d269,0x68d97cdcbcc0ba74e2,0x38fb1bb8fb1f7a3979,0xb18fcd644361fcac6e,0x7cbfb1fbe8ded7992a,0x7d72f755cbe38d5e39,0x111f638dcbcc97888d,0x89f313808fb1f7a317,0xa06c9d9163aca33083,0x1ac424bcbd2afa4ec8,0x72f64af98cf5794f5b,0xf1a971f172f2f9f795,0x25d163fca5e5fa0234,0x4eed390cbf53cbcbc6,0xbefbe9dceeefa4ab7d,0xe7ea7c2c7ff46773bf,0x3b677349b371b3ba71,0xc846e3251b28db8fe6,0xacef62be7e76ff1f6a,0xceee6b875c726b3bd4,0xfc71a0af9f9cef1b0a,0x78fbcfcfd8fb191ac7,0xf7d8c6efa3ef47de7e,0x717211d171c6aeae31,0x42666bac633089c631,0xe372c0469ebccc808c,0xcdc6ce66edc73a5989,0xd66cab6faefa9ddf6d,0x6ca36cb26cc76cc86c,0xfcac856c916c996ca2,0xdbdbfbedbdbe7ac00b,0x9576f6abb7cb5dbfbe,0x2f6f6eeab835dbc8ae,0x7e8bc7d315f53c7d20,0x2fcb2d5a8ad756beb1,0x5d2765d002e058817e,0x7cfb2f795727646536,0x62f1f545649e32e175,0x2b79fc88d36c420ba9,0xaee5603222e448b645,0x35b2ac45e2572ebcd2,0xa01752c5c95646ab26,0xd9c4da3e76b67bb68f,0xbb8fbd195ad97cd998,0xf2d68fedad1f117111,0x623578d1f47fb1fbe8,0x19817111f63ef4622e,0x77851369f1df63202f,0xbec3f0ffbefbc87e1f,0x7e38c45fb8d2b4f8a2,0x76ced6e1f3e1b409b8,0x9c6ca96f0b86cc96cd,0xbcdf5c3fdeb87c45f0,0x57822f95ab87eed79e,0x2f180172158be25adc,0]) s16_cfg s16_l_7 s16_n_7 rfl (by decide+kernel)
def s16_x_8:=toC16 s16_d_8
set_option maxHeartbeats 0 in
theorem s16_n_8:27=s16_d_8.length:=rfl
def s16_d_9:=s16s 1 [31]
set_option maxHeartbeats 0 in
theorem s16_l_9:LevelN true s16_T 9 s16_d_9:=levelStep_fast (nl:=27) (nx:=s16_x_8) (s16h 31 112 [0x1717ea74e9d3aba757,0xeae9d5d3abf55faafd,0x2e2e9c5c5d3a74e2e2,58]) s16_cfg s16_l_8 s16_n_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def s17_T:Nat:=0x6e6e6e6e6e6e6e6e
def s17_R:List Nat:=[0,1,2]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s17_B s0_B s0_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,4,8,32,64]
def s17_QM:List Nat:=[1,16,0x80]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 7 5 3 8 0x1249 0x7fff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s17s:=Packed.states g_in3 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [7]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 2 1 [1]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:Nat:=0x28e828e828e828e8
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s18_B s17_B s17_L (by decide+kernel)
theorem s18_s_1:SliceProp true s18_R s18_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s18_B s4_B s4_L (by decide+kernel)
theorem s18_s_2:SliceProp true s18_R s18_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s18_B s1_B s1_L (by decide+kernel)
theorem s18_s_3:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s18_B s2_B s2_L (by decide+kernel)
theorem s18_s_4:SliceProp true s18_R s18_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s18_B s2_B s2_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s18_s_0
 · exact s18_s_1
 · exact s18_s_2
 · exact s18_s_3
 · exact s18_s_4
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[3,5,6,7,11,13],[0,1,2,4,8,9,10,12,14,15])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[8,32,64,0x80,0x800,0x2000]
def s18_QM:List Nat:=[1,2,4,16,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 5 5 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65541,4) else (65540,4)) else (bif bt v 3 then (65538,4) else (0,4))) else (bif bt v 2 then (65539,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (3,3) else (1,3)) else (2,2)))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [0xe1e]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 5 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
def s18_x_3:=toC16 s18_d_3
set_option maxHeartbeats 0 in
theorem s18_n_3:1=s18_d_3.length:=rfl
def s18_d_4:=s18s 1 [0x21f]
set_option maxHeartbeats 0 in
theorem s18_l_4:LevelN true s18_T 4 s18_d_4:=levelStep_fast (nl:=1) (nx:=s18_x_3) (s18h 5 5 [0x6113]) s18_cfg s18_l_3 s18_n_3 rfl (by decide+kernel)
def s18_x_4:=toC16 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4:1=s18_d_4.length:=rfl
def s18_d_5:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_5:LevelN true s18_T 5 s18_d_5:=levelStep_fast (nl:=1) (nx:=s18_x_4) (s18h 14 5 [0x554743fb17b3]) s18_cfg s18_l_4 s18_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T:Nat:=0x28c8e8cc28c8e8cc
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,9,13),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x4444444444444444,4,[3,4,2],true):=mkSlice (w:=2) s19_B s6_B s6_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false):=mkSlice (w:=5) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xa0a00000a0a00000,3,[1,3],false):=mkSlice (w:=21) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0xaa000000aa000000,3,[1,2],false):=mkSlice (w:=25) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_4:SliceProp true s19_R s19_T (0xf0f00000f0f00000,4,[0,1,3],false):=mkSlice (w:=20) s19_B s15_B s15_L (by decide+kernel)
theorem s19_s_5:SliceProp true s19_R s19_T (0xff000000ff00,4,[0,1,2],false):=mkSlice (w:=8) s19_B s4_B s4_L (by decide+kernel)
theorem s19_s_6:SliceProp true s19_R s19_T (0xaa00aa00aa00aa00,4,[1,2,4],false):=mkSlice (w:=9) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_7:SliceProp true s19_R s19_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_8:SliceProp true s19_R s19_T (0xf000f000f000f000,3,[0,1,4],false):=mkSlice (w:=12) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_9:SliceProp true s19_R s19_T (0xcccccccccccccccc,6,[3,4,2,0],true):=mkSlice (w:=2) s19_B s10_B s10_L (by decide+kernel)
theorem s19_s_10:SliceProp true s19_R s19_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_11:SliceProp true s19_R s19_T (0xcccc0000cccc0000,3,[0,2,3],false):=mkSlice (w:=18) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_12:SliceProp true s19_R s19_T (0xffff0000ffff,6,[1,0,2,3],false):=mkSlice (w:=0) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_13:SliceProp true s19_R s19_T (0xffff0000ffff0000,7,[0,1,2,3],false):=mkSlice (w:=16) s19_B s3_B s3_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x4444444444444444,4,[3,4,2],true),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xa0a00000a0a00000,3,[1,3],false),(0xaa000000aa000000,3,[1,2],false),(0xf0f00000f0f00000,4,[0,1,3],false),(0xff000000ff00,4,[0,1,2],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xf000f000f000f000,3,[0,1,4],false),(0xcccccccccccccccc,6,[3,4,2,0],true),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xcccc0000cccc0000,3,[0,2,3],false),(0xffff0000ffff,6,[1,0,2,3],false),(0xffff0000ffff0000,7,[0,1,2,3],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact s19_s_13
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(9,[(0,0,2)]),(10,[]),(10,[(0,1,2)]),(11,[]),(12,[]),(9,[(1,2,3)]),(9,[(2,0,2)]),(12,[(0,0,2)]),(10,[(0,1,2),(3,4,0)]),(13,[]),(13,[(0,2,3)]),(12,[(0,0,2),(3,4,1)]),(13,[(0,1,2)]),(13,[(0,1,2),(3,4,0)]),(13,[(0,1,3)]),(13,[(0,1,2),(3,4,3)]),(9,[(0,0,1)]),(12,[(0,0,1)]),(13,[(0,0,1)]),(12,[(2,0,2)]),(13,[(0,1,2),(0,4,3)]),(12,[(0,0,2),(3,4,3)]),(9,[(2,1,2)]),(12,[(3,0,2)]),(9,[(0,0,2),(1,2,3)]),(9,[(0,1,2)]),(9,[(2,0,2),(3,4,1)]),(12,[(1,1,2)]),(13,[(0,1,2),(0,2,3)]),(13,[(3,1,2)]),(12,[(3,0,1)]),(12,[(3,1,2)]),(12,[(2,1,2)]),(13,[(3,1,3)]),(12,[(0,0,1),(3,4,3)]),(9,[(2,1,2),(3,4,0)]),(13,[(0,1,3),(3,4,2)]),(13,[(0,1,3),(0,2,3)]),(12,[(0,0,2),(1,4,1)]),(12,[(2,1,2),(3,4,3)]),(12,[(0,0,1),(3,4,2)]),(9,[(0,0,2),(1,4,3)]),(13,[(0,2,3),(0,4,1)]),(13,[(0,2,3),(3,4,1)]),(12,[(0,1,2)]),(13,[(0,2,3),(2,4,1)]),(13,[(0,1,2),(0,4,3),(2,0,5)]),(13,[(3,1,2),(3,4,3)]),(13,[(3,1,3),(3,4,2)]),(13,[(2,0,1)]),(13,[(2,2,3)]),(9,[(2,0,2),(1,2,3)]),(13,[(3,1,3),(0,2,3)]),(13,[(0,1,3),(3,4,2),(0,2,3)]),(9,[(0,1,2),(1,4,3)]),(13,[(0,2,3),(0,1,4),(2,0,5)]),(13,[(3,1,3),(3,4,2),(2,0,5)]),(13,[(0,1,2),(2,0,4),(0,2,3)]),(12,[(2,0,1)]),(9,[(2,1,2),(1,2,3)]),(9,[(1,3,2),(3,2,0),(3,5,1)]),(13,[(0,2,3),(1,4,1)]),(12,[(0,0,1),(1,4,2)]),(13,[(3,1,3),(0,2,3),(2,1,5)]),(9,[(0,1,2),(1,2,3)]),(13,[(3,1,3),(3,4,2),(0,2,3)]),(12,[(0,1,2),(1,1,2)]),(13,[(0,1,2),(0,2,3),(2,1,5)]),(13,[(0,2,3),(2,1,4),(3,1,4)]),(13,[(0,1,2),(0,2,3),(1,1,5)]),(12,[(3,1,2),(3,4,3)]),(9,[(1,3,2),(3,2,1),(3,5,0)]),(13,[(0,2,3),(1,1,4),(0,0,5)])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[2,3,6,7,11,13,14,15,19,22,23,27,29],[0,1,4,5,8,9,10,12,16,17,18,20,21,24,25,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[4,8,64,0x80,0x800,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x8000000,0x20000000]
def s19_QM:List Nat:=[1,2,16,32,0x100,0x200,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000,0x80000000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 83 83 0x7ffff 13 19 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (1625,12) else (1245,12)) else (bif bt v 11 then (1204,12) else (1179,12))) else (bif bt v 10 then (bif bt v 11 then (1174,12) else (1107,12)) else (bif bt v 11 then (1096,12) else (1092,12)))) else (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (1091,12) else (1087,12)) else (bif bt v 11 then (1050,12) else (792,12))) else (bif bt v 10 then (bif bt v 11 then (408,12) else (405,12)) else (bif bt v 11 then (256,12) else (253,12))))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (213,12) else (169,12)) else (bif bt v 11 then (166,12) else (146,12))) else (bif bt v 10 then (bif bt v 11 then (144,12) else (143,12)) else (bif bt v 11 then (141,12) else (91,12)))) else (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (88,12) else (87,12)) else (bif bt v 11 then (86,12) else (85,12))) else (bif bt v 10 then (bif bt v 11 then (65,12) else (63,12)) else (bif bt v 11 then (62,12) else (61,12)))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (59,12) else (58,12)) else (1121,11)) else (bif bt v 10 then (1111,11) else (833,11))) else (bif bt v 9 then (bif bt v 10 then (789,11) else (83,11)) else (bif bt v 10 then (57,11) else (56,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (55,11) else (54,11)) else (bif bt v 10 then (53,11) else (52,11))) else (bif bt v 9 then (bif bt v 10 then (43,11) else (41,11)) else (bif bt v 10 then (40,11) else (39,11)))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (84,10) else (51,10)) else (bif bt v 9 then (50,10) else (49,10))) else (bif bt v 8 then (bif bt v 9 then (48,10) else (47,10)) else (bif bt v 9 then (46,10) else (45,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (44,10) else (42,10)) else (bif bt v 9 then (38,10) else (37,10))) else (bif bt v 8 then (bif bt v 9 then (36,10) else (35,10)) else (bif bt v 9 then (34,10) else (33,10)))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (32,10) else (28,10)) else (bif bt v 9 then (26,10) else (24,10))) else (bif bt v 8 then (31,9) else (30,9))) else (bif bt v 7 then (bif bt v 8 then (29,9) else (27,9)) else (bif bt v 8 then (25,9) else (23,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (22,9) else (20,9)) else (21,8)) else (bif bt v 7 then (19,8) else (18,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (17,8) else (16,8)) else (bif bt v 7 then (15,8) else (14,8))) else (bif bt v 6 then (65544,7) else (13,7))) else (bif bt v 5 then (bif bt v 6 then (11,7) else (9,7)) else (65541,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (12,6) else (10,6)) else (65543,5)) else (bif bt v 4 then (65542,5) else (65540,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65537,5) else (8,5)) else (bif bt v 4 then (7,5) else (6,5))) else (bif bt v 3 then (bif bt v 4 then (4,5) else (3,5)) else (65539,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65536,4) else (5,4)) else (bif bt v 3 then (2,4) else (1,4))) else (bif bt v 2 then (65538,3) else (0,3))))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 10 [0x108e23898a11cc462,0x4139473260004a8bed,0x8d0435e80f811a35e6,0x8d2323ae408d31000,0x19c45c2de8e64c477]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 2 83 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
def s19_x_3:=toC16 s19_d_3
set_option maxHeartbeats 0 in
theorem s19_n_3:10=s19_d_3.length:=rfl
abbrev s19L4:=LevelN true s19_T 4
theorem s19g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 3 83 83 10 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_3 Wp hs=true):s19L4 Wp:=levelStep_fast (nl:=10) (nx:=s19_x_3) hs s19_cfg s19_l_3 s19_n_3 rfl h
def s19d4_0:=s19s 40 [0x64c0d2ce637b42ba47,0x396a17129e617125ca,0x993032b3a8ec0069d2,0xc99dc34c9c011e4a74,0x43c60981a400699cc9,0x9ec6ecf23e3000474e,0x2b5a11d23a3d88e91d,0x6300166236720b311b,0x62863398931aad2628,0xaa410047d08139095a,0x118004161104002040,0x3000234e40022a11b4,0x8023faa39005473672,0x39d54723000795520,0x12084081351411b298,0x914220800c24339,0x67d2433900084866a3,0xb508118e1050823880,0x211c2c72]
set_option maxHeartbeats 0 in
theorem s19l4_0:s19L4 s19d4_0:=s19g4 (s19h 13 83 [0x2d646c359c8aa2]) (by decide+kernel)
def s19d4_1:=s19s 40 [0xc625708118e11c2872,0x491e10868431c2c408,0x88352108e1239ca10e,0x69c612388231c2380,0x44b50812409c411239,0x91c44bb451118c6c46,0x18ca24194ce62446a1,0xa048ecfe0896256511,0x5b8724000405b90201,0xedb8e20373838800,0x72019012a41641b127,0x24920012a410048554,0xa80545f6660008e7ce,0xe91c01c15d391639f2,0xf213801c08d390958a,0x6285fa53007321a883,0x4646c3829e56282725,0x831392708289c968e0,6]
set_option maxHeartbeats 0 in
theorem s19l4_1:s19L4 s19d4_1:=s19g4 (s19h 19 83 [0xa57f9f7cbb54afcbda,0x1421a4ffd1]) (by decide+kernel)
def s19d4_2:=s19s 40 [0x9c104e49cd0a2724e,0x46942b003850e4272c,0x25670a1983f4e14391,0x21e00e14411cc478d4,0x7041711a801cc45104,0xe007021441003988d4,0xe400e146082385fe4,0x4331729c2872383965,0x900930070a24121ce1,0x563850bf4e400e1464,0x70a1cad1c286648928,0x83ce72007092ce415a,0x8319240e05b8235003,0x46488007026c41003,0x990234cc742089600e,0x6821af366408d2866f,0x8934e4032046824104,0x9c9380021c41a90283,0x3448e273438e270b98]
set_option maxHeartbeats 0 in
theorem s19l4_2:s19L4 s19d4_2:=s19g4 (s19h 16 86 [0x3fd0ea8e729242755d,0x73f8eb]) (by decide+kernel)
def s19d4_3:=s19s 40 [0x36146e427345821c6a,0x579b3209c93be0e1af,0x8d7a21a34713870d78,0x50004386bd10087147,0xe449e0871e0e8410e3,0x930360a78e2b147038,0x1c5224e12b2838cc39,0x1c4e2931c4e68f284e,0xad141c66282de562ff,0x4d416e0871a922c716,0x6615115f1c6a0438c0,0xc811a7466648dc811a,0xb20469a3300c811a66,0xe353488e270b98b793,0x3c9d9072129a91d720,0xc8ee389d905bc9d912,0x838d4d26109c742389,0x16f27041c3266a10d0,4]
set_option maxHeartbeats 0 in
theorem s19l4_3:s19L4 s19d4_3:=s19g4 (s19h 14 87 [0xe23d71a1d4fa4f15da,0]) (by decide+kernel)
def s19d4_4:=s19s 40 [0x2a4e0b71c4e1c91c4e,0xd2a2de4e16f604e1c5,0x1c5a647139a5c5bc9c,0x1889dc053cac49e08a,0x13853de158a387872e,0x9b14f239464c0cb89e,0x8e1053c8ed3a29e476,0x9a7c7c526588e29ec0,0xaa4ee01191b3814b93,0x355e139e32606ce01,0x9e138a65e169e12897,0x22476a12847d4f0ad9,0x8853c8e21e29e47285,0x630053650e5884449b,0xad4a2f6a31f1498004,0x188734963d3889]
set_option maxHeartbeats 0 in
theorem s19l4_4:s19L4 s19d4_4:=s19g4 (s19h 4 91 [0x26b3d]) (by decide+kernel)
def s19d4_5:=s19s 40 [0x2872c41da4e195c44e,0xec6310f0ed2700195,0xa7284710f491238878,0x694295239430374656,0x271d28404636a91112,0xcc6002021cf4135584,0x72c800b70463001124,0xf591c0022fb34823a,0xd51973189d8b892ed,0x2d09dbc27701992d00,0xd19925982bc2d0ccbc,0x730664b2d5e3324b6a,0xc94c664964a612ae0c,0x800d50893189d8cc92,0x3547ac8e0035463240,0x420c49740a4ab5891c,0x4f30e692c61d395443,0xe70ed2b3598fb50e69,1]
set_option maxHeartbeats 0 in
theorem s19l4_5:s19L4 s19d4_5:=s19g4 (s19h 8 92 [0x8fe4fe12b35da]) (by decide+kernel)
def s19d4_6:=s19s 28 [0x984dd41da56cc1da4e,0xb98d6e4d6b5984d499,0x4701b0844c62264224,0xc60073c84ccc226d72,0x21a11aecd20084c64c,0xafc64cd421a11af4d4,0x8e0126c8e10ea49c11,0x4b803806a9a926c4dc,0x5785c001aaf0d5c095,0x826e560052e11a6625,0x2556c12e000d528637,0x384ddb148e4aad865c,0x455e138a75e1]
set_option maxHeartbeats 0 in
theorem s19l4_6:s19L4 s19d4_6:=s19g4 (s19h 3 83 [0x1916]) (by decide+kernel)
def s19_d_4:=((s19d4_0 ++ (s19d4_1 ++ s19d4_2)) ++ ((s19d4_3 ++ s19d4_4) ++ (s19d4_5 ++ s19d4_6)))
theorem s19_l_4:s19L4 s19_d_4:=(LevelN_append (LevelN_append s19l4_0 (LevelN_append s19l4_1 s19l4_2)) (LevelN_append (LevelN_append s19l4_3 s19l4_4) (LevelN_append s19l4_5 s19l4_6)))
def s19_x_4:=toC16 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4:268=s19_d_4.length:=by decide+kernel
abbrev s19L5:=LevelN true s19_T 5
theorem s19g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 4 83 83 268 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_4 Wp hs=true):s19L5 Wp:=levelStep_fast (nl:=268) (nx:=s19_x_4) hs s19_cfg s19_l_4 s19_n_4 rfl h
def s19d5_0:=s19s 40 [0xb623e3f1171f801c5e,0xae00574ae2423f0128,0xbab8af50574ae2ba68,0x9096db1c7f6837c9e2,0x5e915c3740523986e8,0x16c374a16c374b16c9,0xe30ae1ba0061cc95c1,0x257084f0dd0010d64a,0x8ae53e23e570d3945e,0xd945b29f0128e623f4,0x6c0529473121945b49,0xa9241a24a51e927e51,0x2946b984a51e401294,0xa2528e61d24a51e731,0x9d588b95c1047ca3ce,0xb624222e5b11f1172b,0x845c]
set_option maxHeartbeats 0 in
theorem s19l5_0:s19L5 s19d5_0:=s19g5 (s19h 29 83 [0x11057e1e1e3a007878,0x63a322828135b6390c,0]) (by decide+kernel)
def s19d5_1:=s19s 40 [0x74571822e57117405b,0xb117604f0822e4f117,0x9473117685b2022e5,0x1f4a12bb64ca279d58,0xd8211f2d8011f94731,0xfb0278411f2788fa02,0x2d88f9a2b8011f2b88,0x14a3d08fb42d9011f,0xaca2dca285b2d28b67,0x516db2c7e0064a3984,0x4946b0129d1cc3f6,0x16c04a606b0928f1ac,0x5b6cd945bb5289f299,0x6db3e516f34a25cc94,0xfd528a7aa516c3a651,0xda23]
set_option maxHeartbeats 0 in
theorem s19l5_1:s19L5 s19d5_1:=s19g5 (s19h 21 84 [0xffa2df116f8191dcd0,0x2adfb7eadfb7c9]) (by decide+kernel)
def s19d5_2:=s19s 40 [0x5c4b615b28b6da63f,0xb6405c4b62e278b60,0xf981de5d0148ae2e2d,0xa83bcaedaa3fcc1de4,0x48bc48e64bc94748af,0x5248920b12548ec1a7,0x337523ada2548ce009,0xe75a0291cceb445cb6,0x91cc485294b6daf489,0x76978334484bc00486,0x890ba2b8c1212b8908,0x212d890b0278412127,0x1ccb522b8909e2d801,0x612b48aedb23f000a9,0xf6915e9382b80a480e,0x25234670012919c3]
set_option maxHeartbeats 0 in
theorem s19l5_2:s19L5 s19d5_2:=s19g5 (s19h 40 86 [0xfa19fc4a9fc4874740,0x9060c010280fd4a79f,0xe7c0e7c0879480]) (by decide+kernel)
def s19d5_3:=s19s 40 [0x148e749915c0526067,0xedb748ae0293439900,0xcca45db5488e14348a,0x574a71fa3c8ff35227,0x8a9d22bb6ed22beaa4,0xa12f069fe2f056d22b,0x34c23cbd6931237262,0xf495248bc1a61121b8,0x2f069923c7a001a648,0x7cbc1a67325e0d34a9,0xd32f069b7097834db,0x2f0699e2d000d32d00,0x4241ae6e3af1f1d792,0x102c491b86058923b0,0x61248920016248ec,0x42490f228004249114,0x3e2a32f0]
set_option maxHeartbeats 0 in
theorem s19l5_3:s19L5 s19d5_3:=s19g5 (s19h 49 90 [0x2fe2491f3fdc80fdaa,0x714f3f949392e7c73e,0xa44874039470f91555,0x7e1f2005df07f07f24,0x7f8]) (by decide+kernel)
def s19d5_4:=s19s 40 [0x47cccf891ba63e247c,0x648bda9f123b074be2,0xd1247a0054a48ecdc,0x34491e82068923702,0x800224a92436248bc0,0x84951a43000849521,0x224c112001127491,0x615c115196c78c116c,0x821091b8615095c78c,0xe08dca4f3070848dc4,0xf37046e72784249566,0x4cd621a1091ac2121c,0x87624f1e3084f08486,0x7042a12784243ba6e0,0x193c724913c2066923,0x6e489e10a2c91b8215,0x368f1b027849848da1,0xf0bc49930]
set_option maxHeartbeats 0 in
theorem s19l5_4:s19L5 s19d5_4:=s19g5 (s19h 42 94 [0xad209443a126b49ad2,0xe7d855001da2287721,0x8393fd00e339609a]) (by decide+kernel)
def s19d5_5:=s19s 40 [0x665b0075e5e1e3205b,0x26e92f000e92479007,0x3045491b66123b53e1,0x2569f09376979bac7f,0x525395f537795c3a49,0xd979bc47fa8edc91db,0xb3d0010509b3d0e584,0x34a136761051cb09,0x1bccbc34a39613676,0x74f460474bc60584bc,0x1d1c5e1611c5e30002,0x27471e3d0009d1c7a1,0x11e847511785851178,0x8e95cb9c584ae00275,0x61785e0b51612f0b08,0xf613a4f2e70013a731,0xa5884e93c4752bcae8,0x6f511d278009d11d39]
set_option maxHeartbeats 0 in
theorem s19l5_5:s19L5 s19d5_5:=s19g5 (s19h 37 87 [0xf0f6b7a59c95535b45,0x27d00bfc02ff07ac20,0x83c3c00187a1f01838,0xfea4f018b8061e018b,0x1805]) (by decide+kernel)
def s19d5_6:=s19s 40 [0x8ae00474ae96223a4f,0x23ab8af50474ae23a6,0x27426cf416a00274f4,0xc8fdbdc7f682749e00,0x63049a5e0ad09d2db7,0x78c000b33918001667,0x68ec002cd11d893511,0x61664f0b3985d0b344,0xc26cec16a002ccecdf,0x3687320002cce6002c,0x574b31fe60b327800b,0x50046cbcdfa2fd4166,0xf00802367a3000584f,0xe88bd6a0223725aa22,0x4025c96c58426cbc96,0xb5bfd2ec9e003a601e,0x25995dc047f3045601,53]
set_option maxHeartbeats 0 in
theorem s19l5_6:s19L5 s19d5_6:=s19g5 (s19h 56 95 [0xf0787c3e39018fba39,0x70f80c9dd01e1ec031,0x4a4032714a1e501978,0x64e0faa185c66a949,0x43c3c8065e0f11c3c8,0x63f8fd669a8aefa]) (by decide+kernel)
def s19d5_7:=s19s 40 [0x4bd2e9218f825c646d,0x3d04205270c2052f0c,0xa63d184c50f460b26,0x226451800313248004,0x49991e531434733000,0x56812635850824c790,0x98d6713143d1c2c98f,0x2635a62815e7312b04,0xd0898d6e06109f881,0x704081486e1c94c4f1,0x3723e840978c153843,0xdc0020551c82040aa,0x924600045482304161,0x230015071a48c002ca,0xe3d1808d2f00542367,0xcce6c7e28e38bc6000,0x2365b14728573000a1,0x97e3f04]
set_option maxHeartbeats 0 in
theorem s19l5_7:s19L5 s19d5_7:=s19g5 (s19h 97 102 [0xb5a44666459c829420,0xc07e97a4403973da2c,0xcbb43b5590192047c7,0x609403b5accd69c211,0xf4bb5da11d98a500fd,0xd28ecc11bd6937b5d6,0xe7b54c2fc5fa0e8387,0x80722c]) (by decide+kernel)
def s19d5_8:=s19s 40 [0x2ace600644b648e3f,0x63cd628e15657300,0x9647b4ae28e31e4f30,0x27842592792c86c978,0x4f001023da734c1081,0x7b49e307b4ae9823da,0x30204e6007b4ae10,0x81026b12d081026e,0x4084f9e820409e358,0x81b2763000606ca480,0x69863f3042a5e1471,0xae28e10619cc000831,0x3998003027d243046c,0xdc6090421a800c11b,0x43718705086e304b61,0x8a300020d9a28c1228,0x20dc1c213cc041b33c,0x93c51c26c339800136,0x3000204fa28208d]
set_option maxHeartbeats 0 in
theorem s19l5_8:s19L5 s19d5_8:=s19g5 (s19h 72 115 [0x39148489a214049b39,0xfc3f5494c8e9ed0d2,0x61f87c88511024b5a5,0xd0948d08f54d22666f,0xfd51be6f976c94480f,0x2bb0]) (by decide+kernel)
def s19d5_9:=s19s 40 [0xd24f7091780082366b,0xcf473a3f083d24d083,0x7cf40090cb40027c90,0x1cd96cc00787a30582,0x9ac023f96cb08d96c0,0x3149e00e74b66000f2,0x90b12f0f4a629347a5,0xe007bcae2ea3de5e14,0x493c284524ba3de68a,0xa15e1162bb858fed0a,0x50811a39c20008e708,0x472da63822dc23808f,0xfc8408e70811639822,0x738408a1ce1020af39,0x51876840971cea4204,0xcf0b615e1382bc217,0xff841]
set_option maxHeartbeats 0 in
theorem s19l5_9:s19L5 s19d5_9:=s19g5 (s19h 87 108 [0xa700efc45961733d66,0x761f87c74901db8a03,0xc60665bb5c8072e2eb,0x85a529bf91040253d3,0x1eb8a403cf64078e00,0x1eb81082801ef8a50,0xec9407cec80f1c08ad,0xa106fe4a2901ef807d,0x6407ee6]) (by decide+kernel)
def s19d5_10:=s19s 40 [0x4678400219e104d867,0xf6a111e105095e1043,0x808e50891caf0854ca,0x698f0811ce11c29423,0x9c2041d673840891ce,0xe70811069c61020f13,0x3b420499273845d208,0x233c24cb2bc21751ef,0x9966770d8410cf0827,0xc270f2bc24812bc208,0x80008d7a0a13f41627,0x4476d000619f43827e,0x511782058a2370c0b1,0x104a8f454e1111b8ee,0x2c222370d882447a19,0x8508244792888d1cc8,0x50b632258b76812235,0x322]
set_option maxHeartbeats 0 in
theorem s19l5_10:s19L5 s19d5_10:=s19g5 (s19h 114 127 [0xc394ae3e4df06ff450,0x237f208dfaa28937f2,0xf2ae0e81d74a551c02,0x221d02e90fdce40b4a,0x3205740a40768821c0,0x46f80f9ca72c39bf4,0xa036720113550046f8,0x5d1f87cf49ce9800e3,0x3a000e]) (by decide+kernel)
def s19d5_11:=s19s 40 [0x6c6443c4b63221d65b,0x4447a385911e92fc11,0x98608b641e0911e8e1,0x7312b0488d60920cb6,0x8b78812235944415e,0xe0133cae09334b6e22,0xb9dd93ceec213ceec7,0xf0042e4f2177132790,0x237096ec446e217344,0x1111adc54213cc1c22,0x864aa4ae392889e21a,0xc210c93c004790c9cc,0x5493c615495c010c95,0x11e38f81010479b421,0xc08f39800411e7904,0x811e78d60020479ac0,0x2570b11c5e084364f0,0x2c16]
set_option maxHeartbeats 0 in
theorem s19l5_11:s19L5 s19d5_11:=s19g5 (s19h 49 122 [0xe8113c500088eae8e8,0x43f0115c044f0115c5,0x9702a8088ee8117c0,0xfd662e18df1b33e5c5,0x29a3051d662]) (by decide+kernel)
def s19d5_12:=s19s 40 [0x70b11012f000416273,0x15c63c2c49e1561625,0x2c4ce10605899c2c5c,0xe6e2e3f0b164570010,0x21cc0080a43d004850,0x72570031e90d6002ad,0x26d240020c4883007,0x922126006244880189,0xc211dc64213c00c48c,0x409b45000893620dc6,0x42a5b0061290f40022,0x1265921e4024787a00,0x6b0030690f401c74b6,0xa43d001cd2d9858048,0x344ba0079521ac0186,0x3827c7a04f830cf809,0x839c63e3b187be2f07,0x64757ce0f1ccc45f17,0x63e]
set_option maxHeartbeats 0 in
theorem s19l5_12:s19L5 s19d5_12:=s19g5 (s19h 33 116 [0x7a0a043f94a4239902,0x87c2001db98745cbb,0x18841598]) (by decide+kernel)
def s19d5_13:=s19s 40 [0x676cc31f19c64c7c75,0x49cc4ec63e338c7c9a,0x7c570d518f8cef9c04,0xf1137c571d17c57313,0xe27889847c6771f084,0x12e8e2f1558e2f05bb,0x9a821c7ae80010e49,0x9cc215593c10e1073d,0xe93dc849749e00112e,0x80906007c411cc212,0x841cd626a1011afa00,0x41f133800462a73080,0x3dc8c5e00218a99c00,0xe4a57e801e1d8218b9,0x5700e4e572c62a5700,0xee564f3171c5e00e52,0x993808f47097cbc62,0x4c8c2c73]
set_option maxHeartbeats 0 in
theorem s19l5_13:s19L5 s19d5_13:=s19g5 (s19h 58 140 [0x898b97c84a58655262,0x172942a93ea850c93e,0xe53d3f39185dbad68d,0x34140ce53ea93f352c]) (by decide+kernel)
def s19d5_14:=s19s 40 [0x9384be7a0991811273,0x9c3bd2f0939c046e09,0x2f2b8c72d2ba6a962b,0x1f32612d8c7312b8c7,0x278f98e2f00dc3e673,0xe2613c801f32d841f3,0xb4213093c113096c16,0x871f0002dc73080b71,0x71e77142e96dc5d05b,0x2af7174002dc71000b,0x6e3aee705d083371b4,0x80dc10675edb8ba006,0xe3a84dc68ce0026e33,0x21c7a01b838cea00b6,0x885962d827332d8858,0x17842c20235885942d,0x218c93cc647]
set_option maxHeartbeats 0 in
theorem s19l5_14:s19L5 s19d5_14:=s19g5 (s19h 58 141 [0x814a1886856a10327b,0x35a44da2e954bf976a,0x56bff55ffa34240391,0xb240ab5fd5fca84bfd,2]) (by decide+kernel)
def s19d5_15:=s19s 40 [0xe62161b25e006325b,0xe6a3f10bec5b10b003,0x62161391ac42c5ac9e,0xd820d11c7a10b0010d,0xd135868942d960d12,0x45dcbc0060689cc202,0x8b586893fb06896c34,0x60020689ac2068f235,0x208e636238bc1a2c8b,0x3625b1b1084f0036,0x18004a8724b202546e,0x25413692001012a4,0x12a649109300095244,0x47600a9c1cdcdc7e00,0x7654737391f801775,0xcee76109e005ad519c,0x368608e7a4f0041610,0xc2551d8004541]
set_option maxHeartbeats 0 in
theorem s19l5_15:s19L5 s19d5_15:=s19g5 (s19h 53 145 [0xe08bacd54c08a28202,0x7a12fe10737f2ed500,0x410d7f04afec4d6f45,0x315365a954d82]) (by decide+kernel)
def s19d5_16:=s19s 40 [0x3b0008d2b924805466,0x3e570932ca8ea0153c,0xc02a33801835476007,0xc3551d800f595cc2,0xc55a43a5b003caa8ce,0xcba08fdcfc7e55a38b,0x8a3f7431f820c321d3,0xcae00874b608874b6e,0x802af2bba38fcabcc6,0xc31c7c18636577491f,0x30d91740020c33c820,0xb609d2cb61ce0871e8,0xdd347e61e38bc77e08,0xdf8c2b873b82dba78f,0xea63f7511f873f62d9,0x30c74ae08c74b6]
set_option maxHeartbeats 0 in
theorem s19l5_16:s19L5 s19d5_16:=s19g5 (s19h 61 148 [0x6209e636025b9aba3a,0x101b7a04bf35a04bf0,0xc828aac8bf17e412cc,0xa522a6626b53d3c022,0x2020c32420]) (by decide+kernel)
def s19d5_17:=s19s 40 [0x1f88cb82d821191c7a,0x8bceae3fec2325b755,0x85b4e6585b4ae2da3,0x15c2ac5b4aeeb23f00,0xf3ad8fc5b5915c5b5c,0xb6ebe3f75d1f8468a2,0x2bbb18fdd847e5de08,0xf2ef18577651f804d7,0xd1fbb58fdda47eece3,0x871e8a0e2f161c5e76,0xce0ae97810e3c7a000,0xd398ae85795cb0ae95,0x26c8f8126c97800215,0xdf27bb78fc01c0df3d,0xc41be4f12b0]
set_option maxHeartbeats 0 in
theorem s19l5_17:s19L5 s19d5_17:=s19g5 (s19h 56 152 [0x900c08864559d59b30,0xb101a056f1c802fc5f,0xfa07488024fa28405c,0xd3c070f0f11ca51811,0xb7]) (by decide+kernel)
def s19d5_18:=s19s 40 [0x6978e64046e04ee25b,0xf441e38bc732138e04,0xb9cc44f1391f803838,0xbf4b600e1439907942,0xd021392f1c04c8f808,0x143b7c3858ec701383,0x78e322f1c2cc8f870b,0x9c8f8e09c978b09c9,0xc285e38e0bc70b383d,0x3d1c2cc0dc70216371,0x3c7a0070b1e8e08296,0xe162f7c00701248e16,0xf451a08bc7028411f0,0x3b0959c046e0fd3808,0x2892398811b8e140af,0xe14371c2878f400e02,0x43c]
set_option maxHeartbeats 0 in
theorem s19l5_18:s19L5 s19d5_18:=s19g5 (s19h 104 154 [0xba00f5f012ba41e280,0x87801e887294472d76,0x8ba12b1f2936b36c87,0xa50238e878e878801c,0xf0fed7afafd510e3,0x1c4721d87eebf55afd,0x2943edfc3e1fb7f0f5,0xe43d0fd287f4a5e940,0x5dab7fa2e39a7bbf88,0xeebf]) (by decide+kernel)
def s19d5_19:=s19s 40 [0x850ec731138e62286e,0x1c0850dc70a3a3b1c1,0x763820a50f470a3037,0x1d8e1437b3b1c20f28,0x70a1c801c287a0070a,0x6a870a1d8e14347600,0x965e380b91e8e145c7,0xc1e72f00381d67a384,0x3830124801c0f13d1,0xc3c1086e007013a490,0x405c9141e670202451,0x11e450038101228e0,0x9608f400e02608a381,0xce02371729c047a383,0x264980930070126121,0x9045e3808bf4f400e0,0xab47011b801c047a48,0x32f1c31f2f1c15f047,0x1c1d]
set_option maxHeartbeats 0 in
theorem s19l5_19:s19L5 s19d5_19:=s19g5 (s19h 126 170 [0x9ebfafd50159ddc73a,0x3815dc8a6056f649e4,0x50161c057f55248700,0x340597015bd54058f5,0xb8e50169c059f0165c,0x16bdd1ae8c207f02b,0x165c058f015fc05b7,0x5405cf5bf8171c05bf,0xe2940bbed7c850175d,0x8179c502f3ab14c0bb,0xa4679d500440115679,0x163c94817bc00afe4,0xa1e059f14a00b2e294,0xe87e1f02d7a1f02d38,0x2e38a0016fc5000b6,0xf5f202e78a1e2dfca5,0x50fd7]) (by decide+kernel)
def s19d5_20:=s19s 40 [0xe400e0c3b0569c047a,0x91b8e0477337003830,0x7021b8e04d86e3813,0x7a3810f1a801c086a0,0x34a15fe04695c01c64,0x4fc8589e0023411cc2,0x40478d60320235e428,0xe278958e279908e2f6,0xe278b78fc234d15f10,0x48ac4a0e3b26d8fed0,0x26e821c7a2b1000872,0xdf023471db20468237,0xd021c41a7c08d2838e,0x11a08724810e24d3,0x85cfe0e370b9961c6e,0x2e65071b85cc70579b,0x871e450b980043914,0x438a3cf42e6]
set_option maxHeartbeats 0 in
theorem s19l5_20:s19L5 s19d5_20:=s19g5 (s19h 112 186 [0x5f743e3a1940974a5,0x53546a600bfea28c3e,0xa461f0303a1f02ff8,0x181c05f7148224a5,0xdfcf4d9340500d0826,0x7878aa64d50183c320,0xba94cc140280c96c8,0xb80c5e031380c3e03,0x31f880c6e0061f003,0x31f8018bc82606370,0x32ba80c9ea03238240,0x4f4fa032f80a0]) (by decide+kernel)
def s19d5_21:=s19s 40 [0x311c838dd9010e408c,0xe6ef99071bb2161c6e,0x6bd1990a0e37641c15,0x722810e1af36640438,0xb2021c51e8a0e7c808,0xc80871e4500c808722,0x21c81301010e408c,0x47c003901e82547178,0x161c7604e071e810e6,0x5e28d1c5e2c5071dbe,0x399178b0e647c28d2c,0x871b9c0e2f167038f4,0x87248b0e606e085,0xdc36a38bdf060e3b7c,0x38edf0730377c0838,0xa10438f9f2a0e3b7c0,0x4ac10e3707e821c7a0,0x27238bc5070579d8]
set_option maxHeartbeats 0 in
theorem s19l5_21:s19L5 s19d5_21:=s19g5 (s19h 84 204 [0xa78bfa3aee6287ed50,0x206574693d3fb83d0e,0xa7ebe06ba43a0e068e,0xe8aae801c68eda623,0x7cc50e9f7f0be7d2f4,0x460a03a529f5efe3a1,0x721301c87753e87941,0x13ea8]) (by decide+kernel)
def s19d5_22:=s19s 40 [0x1c4e0fd1c5e0a11c5e,0x57b037041c15e6e12b,0x1141c92c40871b870,0x37087941c6e9838bc0,0x6141c76c4389d88a0e,0x1b82141c6e2839d1d8,0x38d1d80141c7628398,0xa283971daa141c7628,0x9638bdc871781721c7,0x758e3c7a001d638f44,0xe800788e3d0f38e2f0,0x5c0422238f81e238f1,0x38f4d810e34981111c,0x38f4006021c9212304,0x38f40010e749232304,0xe451e0841c6e0f304,0x228202e439141e6101,0x80871e450008087]
set_option maxHeartbeats 0 in
theorem s19l5_22:s19L5 s19d5_22:=s19g5 (s19h 67 201 [0x9878781b3c9e9fda4f,0xfd7d24e80d9e4f17a5,0xf549e06d752790cbb7,0x37393c0dbef7f149e9,0x44f1a037b80dde1a0,0x10cb0fa037f886587d,0x9f40148028035380d1,0x280e0e0129e]) (by decide+kernel)
def s19d5_23:=s19s 40 [0x10e3cc1140010e608a,0x871e495800087248,0x93000872627001c7a0,0xc56638bc0010e64980,0x8e2f5a0438dc085bcb,0x5f1c78f59810e370af,0x20871e450af821c7a1,0x37c717b3021c79142a,0xf6a0438ec1160871d9,0xf8e2f0e3c32f2708e2,0x8be410e3d0e98e2f18,0xe2b10038ec15a0871e,0x11a4ec811a5e4dd1c5,0x8d1c761c49a5ec8,0xc2e60071b823471a3b,0x65e1c51e5e1731c68d,0x28f37073e41c6e1c74,0x8e8cdc91b9071bb20e,0xc83]
set_option maxHeartbeats 0 in
theorem s19l5_23:s19L5 s19d5_23:=s19g5 (s19h 72 225 [0x87809f4089e595740a,0x889f580fd231c3ca83,0x52a2a787d6be549e40,0xe83ebd7005e2f18aa0,0xe9fda1d01c011fccd3,0x187a15d3c5e1474f09]) (by decide+kernel)
def s19d5_24:=s19s 40 [0x46eb19071b80641c6e,0xc1c76c838f1bb20e3,0x7800e74761838d1d80,0x21c6e0f30838ddb071,0x4d838dc1fe1071b827,0x37580838dc0020e370,0x73037041c78dc1071a,0xd3ba8e2f0e34c0dc00,0x8e2f001cd0f44000e3,0xc4e16f1f0b78e2f247,0x17b30e273bb8e2f5a1,0xda8717822c7159de47,0xc56a5e77b1c5ed438a,0xc5e4db1c5e1c1ee5e1,0x2c642570ad1c5e1531,0x6219b27800464273]
set_option maxHeartbeats 0 in
theorem s19l5_24:s19L5 s19d5_24:=s19g5 (s19h 88 229 [0x9e076f003b380ebe1d,0xf03bf827884f03bbba,0xe7c00f2e03c780f0e4,0x3d7bc709e07a72781,0xee81d7d41f5400f6ea,0xcb80f8e03df93e80ec,0xf4f03e783c3c0f6e03,0x3e93d3e93ea843f874,0xe441e1f49e9f41e1e1,0x787a7809f49e9f41e1,0x35f209e02]) (by decide+kernel)
def s19d5_25:=s19s 40 [0x3984a942b8019b2873,0x12048827080f200a20,0x481121017240890030,0x2406d04f101f00040,0x127822c80045102471,0x63b7004e0f5c01323e,0xb8162f702c50edf381,0x8023d700808ddc0a17,0xc09c3c3d0278c8f803,0xf0bc58a3c3b7c2cf0e,0xc2f075bc2f14785e2c,0x27878f40013c3d078b,0x3a8228c8ea09c323c8,0x202646d28c8ae58a32,0x1cc114707304c981b4,0xccb142b9470572c51c,0x8a1]
set_option maxHeartbeats 0 in
theorem s19l5_25:s19L5 s19d5_25:=s19g5 (s19h 63 166 [0x1640fae615c910f3da,0x84681f5cd0085a06a7,0x4a001f9d4080fbe22c,0xf20ff007f707f80ef9,0x61c47f90055407ff0b,0x22de1ffeff1fe06bf0,0x2dff]) (by decide+kernel)
def s19d5_26:=s19s 40 [0x9e372c29e570429e57,0x9ff0b3033fc0858ce2,0xb1433887962867c458,0xc58a3033842c50cf88,0x92cae58adcbc53658b,0xba58444ba09df4ba58,0xf14bc585c4b658ae4,0x917b816647ce0f0bdc,0x97b8382f702ce0f5c1,0x10b1bb81e497b81e3,0x589fc0213b816606ee,0xe52cf0dc9c6f0bc52e,0xc59e323e14b96786e4,0xe1e178b38787a78c8b,0xf0dc792f0bc78ef0bc,0x59e3037042c]
set_option maxHeartbeats 0 in
theorem s19l5_26:s19L5 s19d5_26:=s19g5 (s19h 57 159 [0x80f01fdc07df01addd,0x81f0209c081f0205c0,0x6c81ffc07e70209c0,0x70821050f28ff0082f,0x3d4408471020fd4083,0x41faa80042385f821,0xf8042b8020fd408370,0x437810cea042f85f87,0x10aeaa0]) (by decide+kernel)
def s19d5_27:=s19s 40 [0xcf1a17883c2f3c3c5e,0xc7965b2c4365da8f0b,0x792cc981b4216646d2,0x88a13c354b13cb3864,0xf025e77f2c5e0050af,0x572c5325b2c4a25d2c,0x5b619c3fc2163396d8,0xc00da8239e62c4f08,0x3f80013041fc001012,0x5c2024e7370004f067,0xc0da1028411b4284a1,0x82368508228750a104,0x2b850824e93685094e,0x8a19c3f41143987e94,0x8a449e256508e2560,0xe21e502bcce29e50ae,0x42815e67c4502bcc]
set_option maxHeartbeats 0 in
theorem s19l5_27:s19L5 s19d5_27:=s19g5 (s19h 68 270 [0xffaa8e1c711d0fe8bf,0xe6380408736f41d878,0x92211cb36fb7910e2d,0xf2e79e580b78052e52,0x6f2196542edfd6f377,0x6388f6fae03b389a7b,0x136f213b780e]) (by decide+kernel)
def s19d5_28:=s19s 40 [0xd60260239940af6067,0x621e0011441e20478,0x46b6d8811b40620451,0xa15b978a6ca1780620,0xe63ce50ae003aca1cc,0x3491282225d001e250,0x45106526089ed8114,0x451820c117f93c004,0x980045123380143980,0xd0228670008a324884,0xa1cc74ca15ca1e195e,0x4c94bcf0a509e15a08,0xe23252788799293cf3,0x94278f4942ee23cd27,0xc479e4f3273cf2f3c3,0xb788c9c9e21e64e4f,0x882249e276509e39a5,0xc5309f]
set_option maxHeartbeats 0 in
theorem s19l5_28:s19L5 s19d5_28:=s19g5 (s19h 80 273 [0x659e734f3ccb8d68fd,0x2bcd558fe3f8e608a7,0x453b2320115ecb502,0x7022dc9c1db4d392f3,0xa704f2d678678a608b,0xccc45dc9984b3096d4,0xe792f6cce762792b6d,0xecd0231c08bf4be5f5,0x46388117e97cbc119,0x8d70235cd9c7c119e,0x394cbe5e]) (by decide+kernel)
def s19d5_29:=s19s 40 [0xa93c64c2875115284f,0x85ec5d89f98a13e608,0x762873281da5e1952,0x10f28e8ce21e30a19c,0x338878028671f5284f,0x8a19ca18193c43ca1a,0x188a19f1147467198,0xa13d244a15f1143467,0x21434670010a19ca4c,0x670051819cbfca13c,0x1468732000a1cca1a6,0x50af68a11d3aca15c0,0x57281ee572856a57d4,0xad2857153285778928,0x22b73d0029b047a0,0xe622608b608adcf1e8,0x892c]
set_option maxHeartbeats 0 in
theorem s19l5_29:s19L5 s19d5_29:=s19g5 (s19h 70 283 [0xf5c47aaaf2f97e729,0xbe5fd11c729ee487e9,0x3b321f36f6c80eddcc,0xf79cf63fc729b7a539,0xbc9d597abb78e487b7,0x52e6df6feedf9c929d,0x6d132008e35f0e]) (by decide+kernel)
def s19d5_30:=s19s 40 [0x3e00043ce7348b045b,0x7010889a3c821114ed,0x25d11178b2e888a769,0x11cc00c04c922f1a22,0x5b0e63ee08b657600,0xc904202358478f2780,0xb1f70808d61011089a,0x3c2021cf3708984046,0x6b0ff0010120c22499,0x20c202193358868404,0x83b0002024180080b6,0xb800404c912002023c,0x89e392089e1010669,0xb7044b0b70478d616e,0x99304488a823c6b0,0x673046024b0452a4f0,0x11ac00213739800456,0x2b93c8015f0473cc00,0x2d4104f9e8002]
set_option maxHeartbeats 0 in
theorem s19l5_30:s19L5 s19d5_30:=s19g5 (s19h 105 223 [0x2080d00442f8be8e7d,0x48cb4ad6a19820493b,0x172e2a8125e1545c06,0xcb8d20127e2e340937,0x4128e6049f9209475b,0x4f3903c7a8b8007872,0xcf9201f98a04a7a990,0x253c094f640f4ea03,0xf5ea145d9b39ea29d,0x26a525495d1a048f98,0x3beef8]) (by decide+kernel)
def s19d5_31:=s19s 40 [0x35804852d8209f6479,0xcf200110d9e4924002,0x790009e44f21260835,0x780044a27909312904,0xb15115f046b7932b32,0x747d411e35e615f046,0x8e9978f4c116cf4411,0xb41b64e1d33d52f3ca,0x224f797404fb42f247,0x7095d857095785e405,0x84a84d8670ff095086,0x80d60362039889a02d,0x842788984406b1f708,0x880d61fe0022041bcc,0x2809e0026c408310d0,0xf401e6cb616e809639,0x9a02dbce802d807880,0x541eb2b8f59a2b9e]
set_option maxHeartbeats 0 in
theorem s19l5_31:s19L5 s19d5_31:=s19g5 (s19h 59 298 [0xd11c7402596925d65d,0xa7cb9722933c9bcb02,0xe4a57252a1e450948a,0xf96aa662e5db396a2a,0xe86b47912]) (by decide+kernel)
def s19d5_32:=s19s 40 [0x84049ef3e3f1eb5c57,0x5593f8055979e847f6,0x156d0e64000559cf30,0x5b3d1505dd41565700,0x892d9eb8018733d72c,0x7a31f00182e2731710,0x7793c4ec3bc9ef4a3f,0x577a91f8c7a72b86a8,0x8c39a7780187318f56,0x484493cca4b13c010a,0x9586c97801948c3399,0x5b13b0d927cc0d92e9,0xf983649ef5a3f2153c,0xcacb16f506c95debc7,0x30f2ce66560061cc,0xc0032ee0e61aa32e4f,0x380c647]
set_option maxHeartbeats 0 in
theorem s19l5_32:s19L5 s19d5_32:=s19g5 (s19h 41 300 [0x7203a023fa3fe7a52,0x648488ad585f8bfe7c,0x7e936436585f8bf6c8,0x95fc0]) (by decide+kernel)
def s19d5_33:=s19s 40 [0xdc247c0b1eb80c2876,0x224bc0380c3b700830,0x430a3c3b0c78c8f8f0,0x85e123785e1232cf0f,0xc787621f785e1b77,0x47513b2c4f18f0d1d8,0x32606d083191b46146,0x96c6647e24658a1cc6,0xb182962d8cc8ecb0cc,0x995d3c4b15c6161253,0x1930ea0062799cc627,0xc64c369298c986d095,0x41930db31c0449e44e,0xd1930454da32630368,0xce0064c3a8c987b26,0x627612a30ce4a612a3,0xa6e0224d612ae0224e,0x276e0224d64]
set_option maxHeartbeats 0 in
theorem s19l5_33:s19L5 s19d5_33:=s19g5 (s19h 45 303 [0x4b3e8e87f81d17e5d2,0xb5c4731db35a821c80,0x48e67a10989a0a43d6,0x1d11fa03917]) (by decide+kernel)
def s19d5_34:=s19s 40 [0x1867186064f13b704f,0x112730d50892789d80,0x21125b1990892d8070,0xaa30ce30494224ec53,0x76382b800d51863001,0xf0d54f5278018e1924,0x15c354f6c9e9ee7b64,0xc27c99dc27c95c7adc,0xe692a2f09b1c19c355,0x2e0f1af33827807078,0x1cf5382be67078d62a,0xa64e63ee30ae60a006,0x20c339838418670030,0x830c621a10619c7dc,0x92308e0020c648510d,0xc00c64c10a16e309e3,0x619c618093c614a91,0x1857275cc0]
set_option maxHeartbeats 0 in
theorem s19l5_34:s19L5 s19d5_34:=s19g5 (s19h 63 313 [0x8741c0747feb4be4d9,0x46d63d407ab27b611c,0x807eb65a03b746a03d,0x2cc8fed9647f095e8d,0x8c4b376a34808fec1b,0x59c]) (by decide+kernel)
def s19d5_35:=s19s 40 [0xc09f64750b51813e76,0xd492400c33807b12b8,0xa1263035cea00610d9,0x24c80018910031ecce,0xc2513a9000319244,0xa600c4cae0061969cc,0x186d00303a4e600c4c,0xc36e61c7186d1511c7,0xb1857cc3261b454464,0xc3a265e571865e574f,0x672bb0010ce1faf0b,0x7b52b95d962b95d806,0xb639a78b601e3a3b00,0x5edc7e39ad0b640734,0xdc8ff30bb93e60bb97,0x52f0ca962f6a1772bb,0xbd8f432a5ee5e1952f,0xcaf63c7a0032]
set_option maxHeartbeats 0 in
theorem s19l5_35:s19L5 s19d5_35:=s19g5 (s19h 52 318 [0xb11365800e1bd77ddf,0x51fdab521ab5a32a3f,0xa3a519e7e0672326c9,0x24989743c07211c8b]) (by decide+kernel)
def s19d5_36:=s19s 40 [0x4bc5ea1da5e2c1da5e,0x78f403b0769e8bdc3b,0xed3c5e001da5eec1da,0xa5e0ed685e201da5e0,0xbbddf62f70ec5ea81d,0xdd89e03b1e39f61e72,0xf9bb1e358a8f63c6bc,0x9e278016b3c67d5d8a,0x151981066d4fd17a7e,0xc11508336e6981066d,0xa4c9e27cc0833d936c,0x4047e9fe3f1d138f2b,0x2452ba818fc012d96d,0x993f6322b801132b80,0xc21127f22112589688,0xadef4213c0096ec33e,0x90421]
set_option maxHeartbeats 0 in
theorem s19l5_36:s19L5 s19d5_36:=s19g5 (s19h 73 322 [0xfe87f50059005d0fa2,0x8f9588e447cac87180,0xb9f8c2fcfd873f01c4,0x830287f6621cbd7cf5,0xe44be5ba7f2d888259,0xe12901d3d2ecc03971,0x29a7]) (by decide+kernel)
def s19d5_37:=s19s 40 [0x226b3a508473a5084f,0x400435847bf2780084,0x3d3fc213df04213d41,0x78d60096c21ac22809,0x45086708a064f25b08,0xa841b3373e18427802,0x70f311327847c52785,0x2264f0b71787980d86,0x44c219c3fc44c8e16e,0xff01c8ce39fc89c00,0x608f8e39e6ee43264b,0x87f8021333800839e6,0x60023e499c3fc23233,0x10d08f966b001064cc,0xd08f9e6b10d08f9a6b,0xe3264b10d0892e6b10,0x1b0ce11f4464cd616,0x215c9b426c6467331,0x16a1027cdc0]
set_option maxHeartbeats 0 in
theorem s19l5_37:s19L5 s19d5_37:=s19g5 (s19h 111 293 [0xb8c8c805278bb67a3a,0x9b39185c6d90582d98,0xd98be45814ae66185d,0xcbb30d3355172e2c25,0xd436052f9865330f25,0xc0a670297d91b5024f,0x505339869a7c253672,0x53b9253ad98b829bd,0xe5d98722c5cb827bd5,0xbe6e2db39053faa9f2,0xa873]) (by decide+kernel)
def s19d5_38:=s19s 40 [0x366e00fa64f086664f,0x1e1b8070086e081ae1,0xb708670016e4f001,0x4ce0024c33800b7238,0x723800826e6700106d,0x43352784507278413,0x385b9a23840cd33537,0xf309e114249e1261a3,0x803eb93c2ddf549e16,0xdf6c7efb23f00f181b,0x50d2bbee8fc028596,0x3c257a733372bd2b8,0x7c13e7525e0057a570,0xe3a71f99984f978ea4,0xd47949efbe3f0b5785,0x7924962798486b9782,0x2fb2]
set_option maxHeartbeats 0 in
theorem s19l5_38:s19L5 s19d5_38:=s19g5 (s19h 56 336 [0x2d94f31d0b489bbfda,0x2128230d659ab8e59b,0x722c804244c56725c7,0x8a4d44c15df77e88,0x13ccbc58a]) (by decide+kernel)
def s19d5_39:=s19s 40 [0xcbc1aef0bc4361c65d,0xd72f18586b93c60c35,0xe0e0f43ca1ae4f30d0,0x93e058f8038143b00,0x87c0051e1d8038787a,0xe1d8010abc3d049967,0x786e4e500f0dc00235,0x52f0bc01e1e3b00297,0x3d5800f0ecf059cbc2,0xa96358078d0f44003c,0x99628750051c1cc006,0x2c792551e962552e84,0x61372b804eb2b84990,0x1832e13d007e12d9,0x1291832f001837e33b,0x2bbf2b22d90003067a,0x2897400f29e33bf3b2,0x7e92b8719]
set_option maxHeartbeats 0 in
theorem s19l5_39:s19L5 s19d5_39:=s19g5 (s19h 51 339 [0xdc7fc7fe8ed5749dfa,0x7318ff8fe038e9d2b1,0x8f8fe1f8ff8ffdc7f9,0xae63a8e8fe03d7a63a,0xf9f846847f6631cb39,0x24356dcf]) (by decide+kernel)
def s19d5_40:=s19s 28 [0x4ce01facb61c626e57,0x26e5700a1e57013045,0x789b91d43c4dcaefda,0xd51127800e91d139bf,0x6729d2c4f0a1785e29,0x84f1c71f526cc11534,0x2aa264f1f5984d1f59,0x78454ed49efe3309e2,0xd44549e22a589f31e1,0x53f995c7d43acf1ac7,0x2bea7f52b8e89db95f,0x7aa5e1533d52f6a7f7,0x15a]
set_option maxHeartbeats 0 in
theorem s19l5_40:s19L5 s19d5_40:=s19g5 (s19h 51 348 [0x75872d9609944164d9,0xbc0748bfea79f66cb3,0x7fda1cdbe53232f9cd,0xf4c9b25554fb6407a1,0x9e0]) (by decide+kernel)
def s19_d_5:=(((((s19d5_0 ++ s19d5_1) ++ (s19d5_2 ++ (s19d5_3 ++ s19d5_4))) ++ ((s19d5_5 ++ s19d5_6) ++ (s19d5_7 ++ (s19d5_8 ++ s19d5_9)))) ++ (((s19d5_10 ++ s19d5_11) ++ (s19d5_12 ++ (s19d5_13 ++ s19d5_14))) ++ ((s19d5_15 ++ s19d5_16) ++ (s19d5_17 ++ (s19d5_18 ++ s19d5_19))))) ++ ((((s19d5_20 ++ s19d5_21) ++ (s19d5_22 ++ (s19d5_23 ++ s19d5_24))) ++ ((s19d5_25 ++ s19d5_26) ++ (s19d5_27 ++ (s19d5_28 ++ s19d5_29)))) ++ (((s19d5_30 ++ s19d5_31) ++ (s19d5_32 ++ (s19d5_33 ++ s19d5_34))) ++ ((s19d5_35 ++ (s19d5_36 ++ s19d5_37)) ++ (s19d5_38 ++ (s19d5_39 ++ s19d5_40))))))
theorem s19_l_5:s19L5 s19_d_5:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19l5_0 s19l5_1) (LevelN_append s19l5_2 (LevelN_append s19l5_3 s19l5_4))) (LevelN_append (LevelN_append s19l5_5 s19l5_6) (LevelN_append s19l5_7 (LevelN_append s19l5_8 s19l5_9)))) (LevelN_append (LevelN_append (LevelN_append s19l5_10 s19l5_11) (LevelN_append s19l5_12 (LevelN_append s19l5_13 s19l5_14))) (LevelN_append (LevelN_append s19l5_15 s19l5_16) (LevelN_append s19l5_17 (LevelN_append s19l5_18 s19l5_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19l5_20 s19l5_21) (LevelN_append s19l5_22 (LevelN_append s19l5_23 s19l5_24))) (LevelN_append (LevelN_append s19l5_25 s19l5_26) (LevelN_append s19l5_27 (LevelN_append s19l5_28 s19l5_29)))) (LevelN_append (LevelN_append (LevelN_append s19l5_30 s19l5_31) (LevelN_append s19l5_32 (LevelN_append s19l5_33 s19l5_34))) (LevelN_append (LevelN_append s19l5_35 (LevelN_append s19l5_36 s19l5_37)) (LevelN_append s19l5_38 (LevelN_append s19l5_39 s19l5_40))))))
def s19_x_5:=toC16 s19_d_5
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19_n_5:1628=s19_d_5.length:=by decide+kernel
abbrev s19L6:=LevelN true s19_T 6
theorem s19g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 5 83 83 1628 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_5 Wp hs=true):s19L6 Wp:=levelStep_fast (nl:=1628) (nx:=s19_x_5) hs s19_cfg s19_l_5 s19_n_5 rfl h
def s19d6_0:=s19s 40 [0x37cbe2ba3f943f1c3e,0xbf5037cbe1be68be00,0x2490bc1bb48be1beb8,0x2f12b922f86e80247b,0xf0811f86e822d86ebe,0xd005b0dd084f0dd185,0x28a8dd4547e4ae3f0d,0x48be4845cbe4a5243f,0x5fa528be53f28be23e,0x2528f64a52a3f7e94,0x3d902528f64a51e3d8,0xc23c7e11f28be4a534,0xd5ca2f88b8fe508b97,0xf1f88fca2fca4a12f9,0x94ff25f11]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_0:s19L6 s19d6_0:=s19g6 (s19h 402 83 [0xb00c5e1283c3fb13e0,0xef9c035d18195d297a,0xafebd7181b39603a45,0x567f1cfe5a7ff7ca50,0x4a53d3cc70f0fed020,0xbf878782f43648766,0x76e45ae20a45eff488,0xd3f810f94a01109448,0x1001dbefb5a08a0476,0x2161a6b56012024101,0xd01a00e6b802408e01,0x1b4e2460214e0196e5,0x2d7a91148871043488,0xce44ecc6864606860a,0xd10fc3f966ee7a7017,0xa6394ad61c49ad2208,0x71843cb5a3c8db911d,0xc193203b4870d69490,0x10690e879969f06cce,0x52fbe2394a01576b48,0x55c8872914bef95704,0x294ba5da95bfd2609,0x154455c400e0c761c,0x9e25617401957116fd,0xf48020442bc8e25008,0xaf5ebb672c4fe23b3f,0x6982f7c8749fcb43d7,0x8874800f8397a5ed1,0xed9cb7bfa38220500a,0x1a8f4f35ebd7a]) (by decide+kernel)
def s19d6_1:=s19s 40 [0x14a2d82945f7fb945f,0xca745f1928bf29016c,0xf94c09e12513c24a2f,0xb728d17c04a2d80945,0x17e5342d90945b9478,0x487e2e23f94b8bf525,0xbcbe1de78be003bcbf,0x7724a8bc1ded0be403,0x2a3f24e922f94f8024,0x7efd48be48484be4a9,0x23477004a91dc95248,0xc9525c77a84a91dc95,0xbf4845cbfb87fba917,0x4348bf49294be75b48,2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_1:s19L6 s19d6_1:=s19g6 (s19h 405 118 [0xd77560200610dbf4d9,0x5fc880023b8010dc03,0x48f102182dfb7f5fd,0x5ad480021f807be194,0x93e237f257f280f9c,0x95e280fbc04a71114,0xc5bf6fd0dbf9cb0e8,0x22399807ee1818bd5,0x25f8096e02dfb7ea80,0x13ccc03ff00b2804a0,0x5c5052fbf404c70c01,0x294082e02503291011,0xc099e57f220198085e,0x2202638096e02578df,0xaa7f05ef805aab7edf,0x90137c4045f1409ae,0x18502778754fe404e7,0x2338080e0128097e66,0xfab7eadf1ab7edf1a0,0x4ff09013dc56f8ead,0x8103d54050f0141c24,0x7f2c94b55bf436fcbf,0x52710147c5028b8a3b,0xd9cb13f917beb05be0,0x547014fd6fe052f0c0,0x8c0c480cfe45ef9c00,0xbf814bc5ef91014bbf,0x55f240aae00a089fc3,0xd9029f89b3916fe40,0x40a8e202b78a080ace,0x1da01100cc3688121d,0xa2876fbed6822877fb,0xc8e626088a50515a94,0x57f173e00aee2b0c4,0x2228165c058f0161c,0x40b3e100597081cbcc,0x70032884f3e9012929,0xe8414a44f12b09205a,0x16bc03cf016bd8390,0x99402fbe5005b733f9,0x79e202e3880b7e496,0xb9e280502e38]) (by decide+kernel)
def s19d6_2:=s19s 40 [0xff48bf49ff4be2423f,0x6522fd2405f0548bef,0x84a45fa4e8ae32915c,0x70148bf49813c25227,0xbf48f17e91a2b80a45,0x15ea522bd2685f2148,0xc4928cbe4927cbf497,0x8c7a4bf2a3f12fc90f,0x7e009891f891179789,0x25c7ea89891f931234,0x2487e0d31fc008fd31,0x69922f069a42f0699,0xd72f04792487e0d31f,0xc089243f058922f120,0xc2490f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_2:s19L6 s19d6_2:=s19g6 (s19h 414 186 [0x887bf0a640101d12e8,0x924e629af5ebb672c0,0x528f3222b4879f4b65,0x5e94a9f4a52e974bd0,0x5450f2a64a6b014018,0x5051839fe7fa8394a0,0xf3961a40b1e5cc627a,0x618ba5231cff3e91e7,0xe7f9f4a46287ce654c,0xb1f3997388905135c0,0x8a5b1c8117be9ea4a0,0xa06724a6445660480c,0x2944731d8791fb2394,0xfe5e940cbd2d7e7f9f,0x17df0092e39cae8d2e,0xcdb3962532ea5dffa0,0x5e974b9f61c79fce69,0x9f1481a79f81caacfa,0x7d3cfa53cff3e29e7f,0xe7fa5e897a51e7d29e,0x5cc22754c25279f484,0x110c090c3ca69f075,0x12ed021d22940da441,0x405280f12f06410d39,0x110589181e24e10dba,0x44064528d7562463a0,0xa3020f54174ca51da6,0xaaae52f40f96f5d84f,0x480b1c691d748a5ed7,0xc9e4cb5d221289015c,0x4f4bd2200a0a575328,0xe90f5adb8e80edc53d]) (by decide+kernel)
def s19d6_3:=s19s 40 [0x6e084921b8212487e,0x12487a004921f89246,0x7e2438a5e2490f1e80,0xe247e7c48f1f803e24,0x47f0063f7c49a1f883,0x54aa8bc54a4951f8a9,0x22f6e24a8fc54a48bc,0xc24a8fc0892a3f0689,0x370424a8dc1092a3f0,0x92a3b0024a8fc49530,0xf040822f925468ec00,0x96245f3848bc701123,0x2606d0449d1f49142f,0x81123c7b000891ec11,0x901ec254917cce4917,0x12705f175245e004]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_3:s19L6 s19d6_3:=s19g6 (s19h 411 222 [0x7c00cbdbdbf68b97b7,0x3c780f0e194076f01d,0x1d0d21055bdb8d01a0,0x4885a077702039b869,0x4cad68c281cfc07071,0x843a481e1c503bf96,0xc78880e8e038788929,0x8c044328c16f6e5a03,0xe00a00f2e22940da52,0xc34c52b5a07a7240f3,0x35a07b7140f5e00a44,0x924a8c9202201e25e1,0x68ca89015a90223891,0xc70d40f7e1951843a1,0x374c2154643406a07,0x3efa80fae203e78022,0xff1d01f3c080fce1a0,0x865eb5a1b172e25180,0xfb869094200fae03af,0x40e8201a01280ffe03,0xa07df02aa4a6a99aa8,0x6326b46101f1c4528d,0x5452d01fdc41fecdb6,0x5407ff0caa94b5410b,0x218a142610b2088020,0xfff664080ca7024484,0x4d5e34014a011c9f6a,0x1072a3fc06b48b5ffe,0x40792902850c14014a,0x14dcfbc93040b8a5a0,0x2040f8101e8ff003fc,0x2805284010adc80e80,0x2910333695ad136645,0x195121040c4db8e6d1,0x79d55f540110221812,1]) (by decide+kernel)
def s19d6_4:=s19s 40 [0x45e1848d1dc00c2477,0x1274770fd245f3dd2,0x5b0be4b917c4b49178,0x3cc2123789684246e2,0x787f84246f084b91bc,0x1237800848de1096c3,0x1091e37842468df602,0x22f803c52f8024c0de,0x7e0022e5f1e31f8f19,0x17c0120d73f0009f24,0x9343d900048f6499,0xee978ec47e48ec4be,0x8fca84917c6d4917c9,0xf850922f866922f150,0xe54648bf68913c0122,0xa2c9178a8c7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_4:s19L6 s19d6_4:=s19g6 (s19h 418 260 [0xacc11bf940b2217d22,0x12011232ad44817a0,0x90f665e336935a0882,0x63fca384da442da242,0x4a443291042e204842,0x20b971a69b20b971d1,0xabcbabc01d17034219,0xd574773905fa5fa10b,0xd3d1d66145d8b9700b,0x3a0bb172e0174a6bab,0x1cc459b789950b2416,0xe86e8e8ee72084cf4d,0xa3a33d0527266cafe8,0xcac74269900bcf42bf,0x9f4525226cd2402f24,0x7beeff3ff59fbfd498,0xc5a4d68686b5df77c8,0xa43e0ed2d30d6934c4,0x24576e61b39608de8d,0x202d5d34331d22946d,0x88e63d09b4835b4102,0x4a5d1a6ccf9b3649c5,0x10ab5aaa1362756d2f,0xb0c8607512d578e713,0x14156b4021096ab871,0xd5227df019fc65ad42,0xab514e8e533312c39,0xa610a29c1c02209123,0x2d3f97bed68a57d6b3,0x39309652d6a452877f,0x46266ccbae610a422f,0x11144abd5e258532d,0xe64b263af7c027f884,0x289019421742550e46,0xd50e5]) (by decide+kernel)
def s19d6_5:=s19s 40 [0xf98913e6122ecc245f,0xa1c9178ecc7e76648b,0x915c3a491743a4917c,0x45fd448afa8917c22c,0xbe72e48bca2e3f5172,0x414b415a48be2a648,0xa0147c60694ac707c6,0x511586951178415116,0x52d001052d8e58fc69,0x6a323f1051cb2d9c10,0x295d464594b600594b,0x23b278d28e595c00d,0x801cb2f8009709b3f0,0xd00e3f289005b4411f,0x13a38bc60274b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_5:s19L6 s19d6_5:=s19g6 (s19h 465 156 [0x8117ea57bbbb82e842,0x6970155caa6909ddde,0x43c4079f090241c440,0xd7494cca163f8f8d02,0x4b1f22034f9980abe1,0x8ba2100454af203d38,0x20477a822bfdfca504,0x794a241250247d4af1,0x782027f82114a44295,0x74a6670beffbe95e3f,0xf752bc80f5e1204938,0x2aac48c2ad695e2408,0xefecc0a52214abca51,0x801adccc056f0141c5,0x8125e2217c5f203db8,0x4050f1289842049b99,0x14b4af12049f885f19,0xce240a3e2204a38e14,0x22011232ad452af4ab,0xbc56a06c71428d2bc0,0x678a0527640a3e6b42,0x2dd3f1232f96e52803,0x161542fcb719f136ff,0x794b0642381e574f8,0x570142981e52c05082,0xb190ca094f0426db79,0x1095b6c2514e514ab1,0xb4a18598d89004ab8a,0x5f0426db4fc48cbe5b,0x8a728a558d8c865009,0xb624b3251b31b38412,0x51ad891cc9c6ca5146,0x2ce284db673271b294,0x6db448c298d910ca01,0x258d910c2804b78213,0x92c658d9c208923892,0x2ae0094f11025dc451,0x229094129e2204b381,0x3a1b4637528a146d84,0xac6c610f271a71b184,0x987025fc2165bbcc,0x8265d30102104098f0,0x269c9f549e099f0787,0x9af0]) (by decide+kernel)
def s19d6_6:=s19s 40 [0x47e13a2c25f09d445e,0x9d4af2f97384e97c58,0x497c4747e13a23a5f0,0x13a5f09d80b2f84ec0,0x5b09d345f0013a5b00,0x9d5c5fa813a5f09d3c,0x25f0b3445e301665e0,0x268fc2ce034be1662c,0x57001665f0b380f2f9,0xb33c5f0b3345700166,0xe4f0b3685f201665f0,0xcf544f0cf484f3019,0xa65e0cf3c4f0019e4f,0x300201e8c00807e301,0x47e010111f8c403c7a,0x225c7ea90111fa0223,32]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_6:s19L6 s19d6_6:=s19g6 (s19h 482 310 [0x3822ed7081215bdb88,0x90e8e906dbaf5ab0f2,0x3967721eb518db0fa3,0xb609dddfaee531c3db,0xc84fb555af43c3fb4d,0x8823b8221d11d87d1,0x73777766e8e7acdb8e,0x8b974f055eb8ddf072,0xf8e5a6095fd27a7e5a,0x2d326db2231cb5ab6d,0x83d6ad1b22e8e82273,0xfb436ca0874cd0394b,0x777226cab51851c3c3,0x9e9e367777122b3227,0x7f4ba5e95b283b3252,0x297a7a672df2cc3878,0x4d4de0284032f4bd18,0x5b6fa2b5777705ae07,0x4255b6c254544875ea,0x8a46550771eb566a8e,0xd8eaeeeedb6505ad4b,0x954771e072f4741136,0x2065ae34d48ab5268d,0x3909561ca50956c6a,0xb02d6a5ea5b6c5dd47,0xf2dd2f6b5221db2d9c,0x4f8c0d23289f27c031,0x148d0d1f881a189006,0xc04a1b081a4a42508,0x8cb1baa148a1542065,0xc6eb550bb8ca661a5,0x2bcb761a6677771d35,0xef359387d74c2c4805,0xfe26587fa30f917787,0x421945e9c87fc728c3,0x1fc53e2640fe24949,0xf0ea26aa60a557e441,0x74694f2f1c3fb43a43,60]) (by decide+kernel)
def s19d6_7:=s19s 40 [0x100fc00584bf0223f,0x801367e0b5805e0b5,0x1f8080d0f6400403d8,0x9e19b00bc96a3f813,0x804f9900ba9763fb50,0x805d4b91f884c02f66,0x2bea805f08b80570e9,0x27856c02fa5b8ff540,0x49ea363751b1f8419b,0x44970dc1065c9e1147,0x285f2d70be1155c370,0x877b8e0be0015c3ddc,0x9c8de25a12e1b800cb,0x800970de12e6c3784b,0x4fdc3f008152f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_7:s19L6 s19d6_7:=s19g6 (s19h 477 282 [0x7dd6ce58634e364d68,0x289d5a82bfc0b27027,0x70239c0a470277cef8,0xbe29613277c64500ab,0x293c0b270294070023,0x14ad9056399b20abf0,0x82b3c9482cdc40b2f5,0x523891956ab0ab5a6c,0xd59aa71236ea10b538,0x355224a104a82c3c5a,0xa5767351284a815ab,0x6a0b17096b5187e912,0x59f825362eef08624,0x427722777722777766,0x5a3864eeee0aa73b8,0x6b99b1f187ef2b1f1a,0x2c658fe3e32c7f1f05,0x294019b4b187e1126d,0xf0940adf14a0b4f3c2,0x7beffbc8beffbe1fc3,0xc3f295f7d43f12059,0x55a87e240b37543f19,0x88654655a8c3f48928,0xae7330be0adf330294,0xa05ab9985f1217db20,0x8be2f8c85f17c61fa4,0x7f0fd22414ce22a9c2,0x40a61fd6a0b1f16b58,0x8a09b20a6f6414ce6b,0xfc0b12229a3e3dadea,0x68f8f1a799a9f06cc8,0xa3e3c68a2460089119,0xea840d08aa08909429,0x448c0d080891d082e5,0x2040aa8523a105cb8,0x20240111acbaa0401,0x81280446b2eab52008,0x1a6a801a0074206802,0x32345cbd0194a6a80,0x4a4552522850a4b976,0x945a0977114a0b5f0a,34]) (by decide+kernel)
def s19d6_8:=s19s 40 [0x2427c21bc21fdc645f,0x8fc004f97cc04f9782,0x78c22f2f8222f2da5e,0xf440a3e2051d8422f2,0x6263f040a62f180498,0xe600263d180898dc60,0x1263da6285f2c98b,0x8f6701263d024c68f6,0x82bcf7f01263d822c9,0x83ad31ec126287b049,0xea024c7b04983c4f60,0x705f1902e5f049971e,0xf8c4c68ee006263ba6,0xdb0be0133a3b87ea62,0x1bc226e46f819084f4,0x1fe113]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_8:s19L6 s19d6_8:=s19g6 (s19h 355 363 [0x353e0d991f83a08802,0x425081a460147e34f3,0x4528d2b0117481084a,0x804423a328616135a4,0x39404430108177a,0xa50c04a1862e5c25,0x297bf086558127c2aa,0xd70048114025733dc8,0x120256f6e3024319c,0x41c10e7b9c8829488a,0x758d041c6862ba4438,0xcb0fc3f9e8c093ad2,0xe511c8876a0e245291,0x20838220406646dc80,0x44042025d31d9fe402,0x8a01231c8bb5d00817,0x11c1360862aab80240,0xefd2f68c7040881507,0x4a154084731ddfb4ee,0xfc8204401098282148,0x68c2890c50e0a01133,0xa3819201106b44a44d,0xe99ba3a285d9fd5003,0xa66034291fa3f67ecf,0x5759fd0]) (by decide+kernel)
def s19d6_9:=s19s 40 [0x46f001131bc226d86f,0xe14298be99917c2263,0x1884531534c5fb4989,0xf8fc6022437040a42f,0x6063e3b040be2f1804,0xa37040aa2f1808f8dc,0x10e3f1800a8e46022,0xc142f982c5f3038bc6,0x17cc00047b301011bc,0x7980ab2f8c88fc51c1,0xea0be600283d9818f2,0x381025e3010204de28,0xf697c9647e1024b25f,0xe1030365f1ed1f8408,0x97c604097c206074b,0x204093c204]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_9:s19L6 s19d6_9:=s19g6 (s19h 474 372 [0x543a06929660c5c550,0x4401101a67e0c070a1,0xecb3f22055a805db9a,0x6712355aa30bce4177,0x828967f40bc704a261,0x3ccdc0709a067f555a,0x3c31a25190db910db9,0x3c3494140c170c4830,0x7b718128c15291c830,0x414a2089986d08518b,0x259860a8c2a40251a4,0x307c4348c0cc51230,0xe2947436894610db89,0x186e2206178a128184,0x1d0309ccc34b1ca028,0xad0623be10c4830fc9,0x30fc128185e206279,0x4705bdbb4a062b825,0x31bc40c673c00c5f02,0x200c7720e082507878,0x21c0c7f18e4fe41102,0xfe29480319c4315d83,0x52b60c6f090323c018,0x860196e44d8321c50,0x9064f8a5064b860084,0x2e2008720ca7004207,0x9f02a0cb727fd48819,0xbf00327c60680ca27c,0x4e2c3f0fe59b3ff20c,0x714a08197eca7f9419,0x3c36f9ff9065b8a0c9,0x6ed1200edc880e4030,0x82185b71d0db94a56f,0x89419ae08548333c32,0x9066f8a24199ea80d,0x778520ccf1419ce089,0xee1890667811068506,0xe48341c25067f99819,0xe72c3acb0e810a41a1,0xd172520cff0428052,0xe032df396ce5879154,0x7b0309c0181e3801a3,0x68399819be181cc7c,0x1a5e0693929099]) (by decide+kernel)
def s19d6_10:=s19s 40 [0x25f081604d081604f,0xf0813c5b001025b001,0x92f18181b27e3103e4,0xfc612c97cc382f980d,0x80030ee6020c37c108,0x8be28e30ae6000c399,0xcbc605ac9e88e3f31d,0x604b421b8f7c7e606c,0x3cc04e46f30106ccdc,0x7c9e6021ef9be08c21,0x60004379809b0de10f,0x9e6021e35980010d6,0xf30109e1147c9e28e1,0x60004f9e846c7f04a3,0x6cc000e33d980058f6,0xf48fc008d9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_10:s19L6 s19d6_10:=s19g6 (s19h 581 370 [0x690943b7080a50299,0xcab729f28624791a46,0xd6c8bd204b123c844a,0x4a391b41a1e6b5b6da,0xc2834dc52c3e2587c,0x6b59819de128da0c2f,0x8791a41a4e1941a2e,0xe68907f1207f192529,0x3123289f27c01e41a5,0x28335c086240193e30,0x6900d4f0806a381a7e,0x2949fc8355c4065280,0x605521419fe29419ae,0x19be028e559aa712db,0xbd04c0d670357d5ce4,0xf2941a7e12835bc108,0xe73512910c2835dc21,0xd7f241abe28345cd6,0x8194882141a8e29452,0x5b8c167ce906b38044,0x940288389182851806,0x193e30512209f27c02,0xbca1a4a01a40e86240,0xaa48f232f5424f9c4,0x870d0347c069127ea8,0x3c00d25200a598740d,0xcd540d9f006cb8036,0xe9299fa00daf0369c3,0x3a6a034e7232e94972,0xbb0050ba3f47e4f93e,0x9c97a09494a06db998,0x27b4181b8e06df852d,0x1f87c1b4e48f20dcf5,0xb36720c3f1c48375c2,0xe48357c9069381b7e4,0x7929c8594291ca41bb,0x1a5e6618907f07f06d,0x1b8e4974a58e258224,0x529648359c129066f8,0xce59b3906f38b8e826,0xe4523906fb81bdec88,0x8c0327ca242027c9fc,0x4291071230512900c4,0xa332f1a0dff00d0d08,0x10323c4328c8b4c999,0xc3e5322906e78a0d6f,0xb8481c1e28381c450f,0xd7141aee2834dcd070,0x70b81c3e21891b520d,0x2f3418fe07138188e0,0x7eca7f838dd0fc3e0e,0x341c8e6b465062781c,0x315c30ad694995992,0x948377c506bf9a0e2f,0x2a4cb30393c32cc229,0xa641beec837bc3]) (by decide+kernel)
def s19d6_11:=s19s 40 [0x92a8bc29290bc3d23d,0x4d17c00a497c7bc7e2,0x5c525717ea0a497c52,0xe82399d87291c39611,0x38728423872822b872,0x4422799dc227872b02,0x408bfa2111ccee111f,0xf797e1202dc2045b8,0x8615e10c2f9068fe1,0xe10427c2085f84e8af,0xfc234578400af09813,0x709715ea422bc22e92,0x4e10229c204578490a,0x8834af087bcaf0901,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_11:s19L6 s19d6_11:=s19g6 (s19h 563 458 [0x19082218d99e844fc2,0x9460640110c042065d,0xb6b460e804400e9980,0x20afeb8c3672c05489,0x216e5984726db295b2,0x6621c83fb9e8f1c028,0x7f40282cb32529e9f9,0xe0218194608820ca7a,0x32b20799983627665,0x323ec012180213cca4,0xd8e038c05b20efb105,0x91f80793807e240cc8,0x5e02208048608820d9,0x843045103ccd4f8366,0x97afa652b609e66a01,0x47017a0ba5d26c5bd2,0x2ee73d481a22bd7ae4,0x868c3460879581e101,0x9ad181b406ce582c6,0x9168e529405d01ad28,0xe710d1837f3937ca0e,0xac528c051251a02173,0xf37f396cf4a537cbb5,0xf2ec5db39580dfce4d,0x7b9ea5396583a6ff4d,0xa4e670966560d94066,0x9197223b4c4c88cc35,0xde8050528421e4a519,0xa66644a632ea523918,0xf9a1ce50b73978921d,0xc4ca523326f9be949b,0x7f3438d146f4008516,0xe960f840e1645a393,0x933d6b4b4c02228021,0xae20264a4c8acc0680,0x1dce6b919f494c8b20,0xc1f081c2ee73d283a3,0x3224336b4e02e803ca,0xd310d1837f3937c027,0x2037f3928d0d184b34,0xd68c0da63b4]) (by decide+kernel)
def s19d6_12:=s19s 40 [0xf09811e10423c20857,0xf89d09324af08ba4a,0x8d78bf40227e8544ed,0x16288bda0013f40c27,0x8bc11222370c4888fc,0x15223f025488f438a8,0x2f8c8822f845488dc3,0xd800488f651117cb22,0x488f432208b60911a3,0x7b045911ece222d1c0,0x88f60910579efe0244,0xc511ec1075a23d8228,0x912e3dd40488f6083,0x3111f860f797d33c7e,0xdc00c44777088be2ea,0x1888d1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_12:s19L6 s19d6_12:=s19g6 (s19h 470 500 [0x7cdfce4a0eb5a6fdca,0x6fe73d01bf9c9be393,0x9273583a6ff4dfee72,0xca1e5201fca09324a7,0x919937cdfe837f2c39,0x46f4068e84df168f22,0x530645a3937f2e38d1,0x23550b04a1309e35c0,0xb37479004860084929,0x319280cc974791812e,0x748887163807918294,0xa0e24cc309ba18601b,0xd19928c03e588870d6,0xe97a44303099cc4b22,0x2497544397492584a,0xcb28ce487a18ae8e42,0xe8914a304430108412,0x6186a0110221045d18,0x680ae816aa10cc128,0xddb990220081550154,0xef94fbec02b1cdece7,0xca7d67f20850f2f653,0x7598b48150f4fb29f7,0xe316e0872673ee7a01,0x359f40af5c64a38096,0xd00648e6de61086dc4,0x25996a174404ae94b,0xcda638271381faf0bf,0x27dcd8e0ba40aea61b,0x7ed50713a1de4c74ae,0x3a1ea81289d8fd11d8,0xae6608ba29733aa4f,0x5b396181d489b69528,0x80e6732621a04c98af,0x9faa06e72fb89d48a5,0xcc0235357ca597301d,0x1132654ea35]) (by decide+kernel)
def s19d6_13:=s19s 40 [0x9fb1117c85c7f04e3f,0x5a1111b885c5e42e10,0xc3fc2223784e488de2,0xd1bc004446f09b111b,0x9e14288bf0522f0888,0x9e2a688be99a3fb488,0x325f0811e90df05690,0x84795497c8647e11e4,0xbcbe11f05a5f2a91f,0x41047974104797c23e,0x4797c604797c23d417,0x7c23d813c204793c20,0x3cf16c004796c00479,0xb12f840d72790d8fc2,0x78c0b12b858a82f820,0x40b12]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_13:s19L6 s19d6_13:=s19g6 (s19h 483 537 [0xcec0d68c07121634e0,0xe72cf8f270097297a3,0x2901064b89b17660cf,0x42ecf9767cbe72cf8f,0xf01766eb3ecf93e4f9,0xb9e97e97e97ce59f89,0x1d67ea802942198467,0xc682b9b31727ebb543,0xcf59fa1d660fa6cc5,0x651cc7a0fe6cc5cbb3,0xb3fd15a67541f4d929,0xa863a52c154fa6cca3,0x65a93ae49d6a079482,0x5a8d1c9e59f00992f6,0x2cf844bc9b5a50b4e7,0x4b3f93732947460aca,0x67d9fb99a5301a3294,0x9d6a0691cb3f9c1ca5,0xf1034cf804c97732d2,0xaa09484a10291a1a3,0x224470440616b896a8,0xfe07be90a6394bd4f4,0xa6cb0d27a5e84498ec,0x5d226d1670aba20820,0xea0e10a22a8042e802,0xc0d47c7b0c53672c3a,0x557063d50c20ecce38,0xefb5a069aa38979402,0x43b5a308c72c0f4fe5,0x949421d2447290ed13,0xa44b12b0a807189084,0x23403814c5cb94ae94,0x5e900ee51d2094a2ad,0x632f6ba527f29474ba,0xa014094095bcca5529,0x2952d6113d4a7a8394,0x424025362e5daa9c4d,0x7a901de85bd0b089ce,2]) (by decide+kernel)
def s19d6_14:=s19s 40 [0x71781241c7e0016257,0x2437a4285f2c90be90,0x880a42f000490f6101,0x283d8c7a427855a42f,0x17c610c97cee47e012,0x6243b841890de91c,0x7485e44d1f801890e6,0x71f8b5a427f6485f17,0x953842795384486f2a,0xb0de11272378483127,0x890d600224378449,0x5217a0cc7e1121e358,0xcf491917d204d978cf,0x121ec016487b009026,0x40e33d8048c8f61260,0x41a8fc02]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_14:s19L6 s19d6_14:=s19g6 (s19h 449 238 [0x194227e22195a25d22,0x233e08eb8232e14842,0x22be182228908e788,0x1d0463c1e1e4500ca0,0x8ef80208cbbb04080,0x115704011e723f1a77,0xa119f7600459cd90a0,0x8234e121db9008f384,0x7aa4ff5a91047bc00c,0x34347e206823ee208d,0xfd047fc1284046dccc,0xfd411f714a11ef1153,0x40654201e085ad4047,0x451c10a12070d212a4,0xad046fd547f9044010,0x70483c11c73044dd5,0x96b51289144044fc12,0x170cbd0891ce022de2,0x1e09138243e1d14a12,0xedc4a30b12f02424,0xc40a41040528c110ca,0x974a4425220690068f,0x2868fc691d172ef28b,0xf972f54d540c172521,0xe8fc7410170305d424,0xcc122f0147e10ba3f2,0x246e4a458686171a2e,0x4cfd9fa3f47e3a2e5c,0x35048fcc5d8bb53171,0x7258534948a08e7983,0x212470d3d089160117,0xd29292120f048fc11,0x5897806bacc117f53,0xc4129008862420a4a4,0x8a51829460a34402d9,0xc1e2b423ae695ad200,0x5090b84a51a124f341,0x7c5d90495c3a48491c,0x937880499c11e7049,0xf148243e09338824ee,0x2870489cd290db4127,0x4a5d411f704a3c441,0xa5006d38918430108]) (by decide+kernel)
def s19d6_15:=s19s 40 [0x8714be9a23f2ed084f,0x89e107149e30714ae0,0x8bcf830cbd06e3708a,0x1f0a3b027c28fc1cef,0x8fc0a0ecbf07208be3,0xf6f8a17cb3e2f9c04f,0xaf8be09f1e3d8004f8,0x1ddf382f807c80f612,0x31f1d863e3c770031f,0x8c63e3b8c2cf8ee2ea,0x8c7ce0ee31f0449dc4,0xe31f10f9dc60dbbe3b,0xc8be31f343b9018f8e,0x879847c6f83d084f7d,0xe378008f8de11f7237,0x4c7c5f7cc8be11f1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_15:s19L6 s19d6_15:=s19g6 (s19h 371 595 [0x60614624602f9cb1ca,0xa01001c60294475624,0xc480528294a01d40c,0x4212910348c0c5cbb3,0x9400b04a1818c94815,0xa328c96049f0b54290,0xa29600230c744a500d,0x1b04a08966e974ba30,0x6a52d30298e8397469,0xc102a5804b34488e05,0x102080a0a01428e010,0x460290052b50204401,0xa8020440090940c219,0x3d00a0bd05032812f5,0x82b374a54e14c712f5,0x24382828294118e0ad,0x48288f5ea416b5e975,0x57280560948d529609,0x84b8866c8e94102941,0x9cf460662ec32e1251,0xeb0484a42427390113,0x2521213494d5243317,0x8c1ca500a5034b7424,0xf4ccb9ac83bb78b282,88]) (by decide+kernel)
def s19d6_16:=s19s 40 [0x53e2b874be2fe67c4f,0xab2ff41c5ee80871fb,0xa3f044ba5f2ab1f822,0x9f40808de3e208be4b,0x41cb626a08b7d00023,0x1f8f895597e0fc7e08,0x71f1604f083e24f841,0x4213fa000867003e25,0x7e800b1dc208393c4d,0x71f803152bf4001c67,0x847e28a08b64be3f31,0x58a2a9096c514213d4,0x25f2f8a2b0258a2842,0x8b613208bea463f099,0x13230ae13280b61320,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_16:s19L6 s19d6_16:=s19g6 (s19h 532 171 [0x501e9cb2938fe3fd66,0x814a0a1825cea64a4a,0xc0ade164a4262e03d7,0x4a61203dbaa5245f17,0x471104cfc54cc13170,0x8784d7c135704d3c13,0xfc4087400c2282a807,0xb5120133f042a9104c,0xbe735a8a09b38743ee,0x100134704dbc134717,0xfbbed9826ee0943ede,0x14138755421021a09b,0xcb8271e09bf99826ce,0x9d94209a7848273e09,0xc788270e6b59826de0,0x4209ab84868274ea09,0x512efba09cb804a1aa,0x6defb209af82136243,0x606492a5064273ece4,0x7232a5538551204328,0xe426ce28c900cab354,0x35a84a609d7869095c,0x35ab0aa99aa8607511,0x9d788270e6b739a89,0x13af504e3c3639436a,0x504d9c31a2504edc2c,0x9df98650c61a09cb85,0xaa9b2518278e032360,0x3cf1330f2139f33645,0x4f9dd84f7cd09ebaa1,0xd68e4a3427de691350,0x9db88274e684f7c24,0x85df624027ee19146a,0x84f1c532cc13ff0fb1,0x3ec06b46020a03801c,0x121802177d8c3672c,0x8410042efb101323ec,0x86920efb105323ec03,0xf60090c0108e32c071,0x1c602d9077d882991,0x43c9c03f1206646c7,0x5a0367211a703461a3,0xa140f00d69404d68c3,0x680d54c3eca022280,0x43014a08d1010bbec2,0xa0faa141756a529c04,0xc94b1c0350]) (by decide+kernel)
def s19d6_17:=s19s 40 [0x5453099604f099084f,0x6548cb61324be5b099,0x12c264212c264614c2,0x49d013c49c113c2658,0x3bd1f9de822fc218bc,0x28fce02f47e044be5f,0xee30b7a3ba6a8c2bc2,0xe1245f08e2f18113e8,0xe65f09b951be12d513,0x47fb8984be3e63fdc3,0x7f742797f742697c98,0x2fee505d05b8ba0b71,0xbfb820cba33717466e,0x1377302784dc4f09b8,0x1b8bfb98]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_17:s19L6 s19d6_17:=s19g6 (s19h 442 644 [0xbc1b29633c071aa960,0x17a00e960f840e11c4,0x103406aa61f6035a70,0x5a30d5411a21a31df6,0x511ea4394bd035a303,0x3253d03252cb03252d,0xa5601f89031236580e,0x7ee3ec0aaeca02f401,0x75e11a202577d88a00,0x807e240c4b5a303420,0xfb180807180874693,0x382efb181b3961f670,0x47a51c98700388680c,0x5e94a3035a1044ab80,0xeb415c721fa35e80cd,0x9581e344f82ac9edc7,0x250d840d0d2b004f8,0x88680aa1541123286,0x4110e440742176ba44,0xaba4838cbb5d1d029,0xba5d1d13f81ef928e7,0x744108e10aa9874c32,0x6ab8010ba44839c2ed,0x50806101d74101855c,0x25a94af3ace153d02b,0x22474042f6a80ea8e,0xe3d862a9b3961d17a2,0x71a38347ce48cc6a3,0x23a581e502955c20e3,0xfbed6809551313e50d,0x1d0791c58eefed6929,0x292]) (by decide+kernel)
def s19d6_18:=s19s 40 [0x42c116f71a2b80dc57,0x832f8858c2f98c8fc,0xb10b005b10b084f10b,0x1065f181a25f041a25,0xc00344b6103449e1a2,0x6c47e36208be186a8b,0xc5e04a871f810f997c,0xa8dea8a17cb2a2faa1,0x4a8e60012a3d8404,0xb545f101545e8511f8,0x5f541b25e18f544f0a,0x18a8ee1062a37aa70,0xd513fb2a2f8bbaa2f0,0xbc82c7e0150419dc5a,0x4c9e416109e4161151,0x121]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_18:s19L6 s19d6_18:=s19g6 (s19h 585 652 [0x547c151734aeb5a32,0x741507110533c414a7,0xca085aa128185aa294,0xf0420a9384874150f1,0xe0132153f054dc4152,0x5080553c3080ce42a8,0x557d9c8555c3320a50,0xf54881054dc1567090,0xabf888055dc450156,0xf9cb0563c9280561d9,0x70e46721557642a8e2,0x2a6e1841b390072159,0x42b2e2855bc4155f34,0x888020240a10b14c8a,0x6bc15a709326b20acf,0x38a056a0b415b75505,0x71c4cfe4402b7e20ad,0x661a28575d415cf105,0xcc06800a3b98b976aa,0xa82b6e0aef8e5324b0,0x10a320a3f8865a0af3,0xef0569c24d12645634,0xb0a5282bce2856fc15,0xfb88a51941187400da,0x320b0aff80c888580a,0x6070ca0f1900afb821,0x24160f04a05280941,0xdc4161711748291e22,0x3e0a938295e0039057,0x186600582100b0f82b,0x52dcd8202400e8042,0xb502200810569c1537,0x1d415af054fc14bf3b,0x5b70551c149f0ed058,0x639be8583c16270141,0x8415ff0901f60800a,0xe2940bb580a678294e,0x9474162f0c83fc82c3,0xa82c4e0b1f82c6e662,0xa204875221819430f0,0xad4200a6b8110c330c,0x15420650c04a1b081a,0x204a156700cc206425,0x829ceab55022a8591c,0xf3655a80a6f8200b27,0x4452856fc156f0014e,0x190c0571c51d40593c,0x3f90597c450b2b8066,0x8020ae782aee0a7b83,0x90ac3923610290b338,0x59bc1120252100575c,0x599c441657113bfb0,0x28c5cb94053fc166f5,0xaa66294718250cbaca,0x12b28c5cbb3172f436,0xcee197662ec1288a5a,0x85c6982cfe1b17ce42,0x65172e2c3a1]) (by decide+kernel)
def s19d6_19:=s19s 40 [0x467001151bc22ae46f,0xd0aa3f08a8d19c0045,0x4c8bea826cbc67aa8b,0xe00b2a3b8054136765,0x9dc02a647709300a8e,0x15c7e24aa8ac015071,0x3942f960a72fc2c8fe,0xc29dc17c0020a73d85,0x4be14ec8be0060539d,0xc321d2f9568fc30cab,0x78fc30cabcbe43a3f0,0xcbe6363f0c331b2f95,0x186a0ba0830cba0830,0x8b60030cbe3030cbe,0x97c39c617cc3c7e1ce,0x3bf1f873841]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_19:s19L6 s19d6_19:=s19g6 (s19h 483 720 [0x298accfcd8b8aa2fda,0xa84708c9145267a632,0x4e92d986503b16184e,0xcd5a3b30e94a5d5747,0x9b39613a661a160312,0x343a8d08789c94e92d,0xccb1a2080d0b0da112,0xa4da4d690024100900,0xb87197586d185d6934,0x9025b29976a8a5a21c,0x43975bd21dc1d4d5f4,0x2536b48a36d748a4a6,0x2aa6b0e67daf1fa45d,0x8928410242583e141c,0xa40aa7895943488223,0x10329aa80aa02a8504,0x7ebc110aa00696c8aa,0x4239101d085ef5daad,0xb5463b04a09efd297a,0xf095d297a4839c207f,0xf529162ed03e5d07c1,0xa938c23f489c718564,0x898768561490ec3497,0x384248dbacc31263f4,0xd091ce157b8aa6154c,0x50fb94a00912eb12e8,0x89980162032af712ed,0x998021c21681f08420,0x92941dc72a1dadd1da,0x65625d12a6a1611fa0,0x7dc04cfbfb94a5d122,0x844dac874659f712ee,0xdc73ee1323f7e94bd2,0xd4a5aa4443f489c5e7,0x271ce13367a443a4cd,0xd32d12cc4386b547]) (by decide+kernel)
def s19d6_20:=s19s 40 [0x464be08464b663a3f,0x7c10b697c46420cbe3,0xb695c60b695c5b541,0xad2f9888fcc44117c0,0x5f1438bc0850e3f022,0xf000851ec5142f9614,0x7d35c7e15628bf0b63,0x1828ee29c17c61579,0xf2ef1ff6145f4591f8,0xc10e2f0a645f0063a5,0xcbc70106f9f810ae97,0xf037cbe5837cbe7037,0x97c37ca17c37c2bcbf,0xbe7b0df0f12f87586f,0x871f8106f9e3d80041,0x380]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_20:s19L6 s19d6_20:=s19g6 (s19h 441 735 [0x7cf2ca2942f8e03a32,0x24021044b305f5c41,0xee36120bef8482f9e2,0x2fce2285f5c55a80f5,0x3b642fee20bf788814,0x8071105f3c50bff8a0,0x81f14a0302e28603c1,0xe281280856a0c138a1,0x458305e0c0782142fa,0x78a24210ca1747112,0xf2289620c0b8306e0c,0x588bc6400ebdfdc5e2,0xe294307e095ee52887,0x2178bebdc250fdc2ff,0x808e42f1a11c82e4e2,0x10a4f0bef82eee0baf,0x383c3c210403a0c238,0x1c8309e2a4f22180c0,0xf830ae2cb020c07bb0,0x76736456fb7d5020bf,0x4418177617cf0617c1,0x181f14a18673c2a0cc,0x1f56a540f910c091c0,0x7ab5785cb00c13aa18,0x3061dc2916195220c3,0xa861fc450bab8a514b,0x60bd50bf382f4e6aa,0x85f5c188705d1c1877,0x7ef110623c70367252,0x2e214b0661808c9121,0x20bfb82f6e0bf78831,0xad0c4f8830be585cb0,0x448d8e52c4b30621c1,0xf36d54d0c5388a4528,0xfc02218120c1b9a176,0x84100317862dc1e1fa,0xf14cab2eca52ff0c5f,0x831ce0c6f831ae018c,0x18f710c4a2b0c7788,0x831fe181d0633c5282,0x20c6bbb57f2efb1afc,0x643d40811001907078,0x6e0c8ba8a18df07878,0x4d9b7c693d3f5fc31,0x732afb220c5fadf4fa,0x7f8647c0063fc18e77,0x410649d40091]) (by decide+kernel)
def s19d6_21:=s19s 40 [0xe70a17ce162f9c1c5e,0x23d907822f9c0808d,0x78e022c7e38109e00e,0x20af3f7c3808fc70b1,0x3f1c285e3808a1f8e0,0x789f8e075978e020eb,0x10208fc703c4bc7010,0xe3809d1f8e0c047e38,0x606e381011b8e04047,0x1e08fc7041411e8e02,0xe023f1c046f67e384,0xf47011a3f003808f40,0x4b8fd50e023f1c0478,0x10bc706178e022f1c0,0xe178e30271c084e38,0x1c3c5a0070b40]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_21:s19L6 s19d6_21:=s19g6 (s19h 581 805 [0xed0095d29404200820,0x205d0941e1fd580860,0x4401106fa8d2daf590,0x77bebba36b6c17daa0,0x8295b47164a3904140,0x94880241f47226c472,0xca08285022eb60072,0xed728c4b405ea98a24,0xfd71fb5ebd7af0febf,0x4bd7daf0fc3fafd56b,0x57ae56fd51cbc387d7,0x83fb19f6a817a50fed,0xfcc25910200ba23959,0x7cdf979db917481fc1,0x7ae0fe0ffdd7fa35dd,0xf555f87af5eba84bed,0xf42faad7eb105a7f45,0x57afebfd2975fad7c5,0xad7c75d095afe22bc4,0xfd2975f895afe2eb4f,0xd095afe30bc617afeb,0x6fedeadedc1156be35,0xe445eae9911994114a,0xe075db723328373237,0xebbafd30e5afd56b,0xadedebd5129a529a61,0xcc201d5b84aae2dede,0x15745bdb84a2b34a54,0x12dca515994aa66101,0xe56658130529bf2e80,0xe91bf070aca4abac00,0xca537eafc8b4ca1fda,0x4c213b9db959961f87,0x9c3f0f896dd5ce0ce9,0x4727329343312a99ab,0xc7b1f071db7e8b1eab,0xcdfdbdb9465750751d,0x91189943fb55c954ed,0x958cc8bfc64439108e,0xa53afa78d58e3a4f32,0xfd2e97a5d7e8c4cbaf,0x4a6fc2022ad7cd4ca1,0xf185251c0edca53999,0xe89476e51203a9911b,0xb7aa096e34aca297a5,0xfb55af8d0d23a289b7,0x91152dfa94ebfdaad7,0x2427cab7aaed2535c6,0xe3c3e45a388f306ffe,0x6632a4a2a4a88921ca,0x490e112e3961fec3ef,0x24210c4bc2589224fc,0x6ca11c2]) (by decide+kernel)
def s19d6_22:=s19s 40 [0xd8e3f64044f08d045f,0xbe58717c66c717810c,0xf941c5f1c15e5ff838,0x10e3d8788e2f8758e2,0xc5f08d1f821c78f600,0xb8bf50717c71a2f801,0xc410e3f04e821c7e1c,0x730438dc11a0871f8a,0x7ec80871bb2021c7e1,0xe405e043901f010e40,0x1c7e2c38bc08b0e3f0,0x4382bcfdf0717be02,0x71781141c7e1c15e5e,0xeb1c5e041d638fc50,0x3e0788e2f020f11c7e,0xc0438fcd810e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_22:s19L6 s19d6_22:=s19g6 (s19h 571 805 [0x80dfb837de2949b11d,0x7f718e88e006ffd526,0x60e03801fbd564988f,0xbbdfdc5015420381e6,0x200fb58291c383e0e0,0x741c27078790820207,0xbef148100e038de500,0x653c083c3c3248a501,0xd977d864870bd40880,0x6ea0440381e9786fdd,0x1293c5e4093d3ea838,0xa7c37feec020449e9e,0x18e65eac00ca38382e,0x6d6301e3041c1f550c,0x2a44d9c07a6203c06,0x9365280e1fa94db396,0x22669640836694cad,0xf8a1c4f502200a1c47,0x127a7e5929044d90e1,0x64110050e2b8278bc8,0x3f5f8717c1e5040113,0xed61c6f0719c5f2c3c,0x883f44f5f871dc0472,0x88258723c0390e0e3f,0x2a85e2068393e0e4b,0xe5f8396e0e578394e,0x78733c1cc708a0062f,0x9e2f17a7a78c5f42f1,0xc5e0390e039ae713a0,0x39c9e039be0e3b840b,0xf839ee0e77804f1787,0x1d170743c203a0e0e7,0x5e0e9383a3e01cdf00,0x20a0e9f84100e9b83a,0x6083a8e0039bea0088,0x860650753c1e1e4208,0x1e6fc343e20eab8608,0x1d77075bc1d670757c,0x9de0e538a1d87075fc,0xb4e0ecf83b2e0ec783,0xb5e4faa4f2130ebb83,0xf10987875bc50edb83,0x1e1e038fe0f2ff01db,0x78771c1cf7072bda26,0xeef83bae01e1e1dcf0,0xf20f0f01e043c3bce0,0xcbf83ea93c3c3bde10,0xc0e17877fc1df76bf0,0xbf0785c1e1e0f07943,0x61e1e27078787c1e19,0xf072dc1e2f278788bc,0x5c1e1e1e3f078dc1cf,0x5dc1e470bcbfc07867,0xe205f2c0793c1e0f07,0x20e838397e0e43838b,0x7ebf0ebb81100f2b80,0xcde4f0f33845e1e5f2,0xd1e0f4383cfe0f3b83,0xd5e0f5383d3e0f4b83,0x78bc693c5e1eb70e83,0x1c1e1e9e1ebf27d27a,0xf0f6b83d9e178a787b,0x2f218bd3ea93c5e9e2,0x83c3d3c45e045e9e9e,0x1eef07b9c2f14f0f6f,0x7bdc20250bd3c5e9e,0xb5f94603e0e120f7f8,0x1e0f3b83b8e20f0ee7,0x3e2e0eb383e]) (by decide+kernel)
def s19d6_23:=s19s 40 [0xc6e080871f810e747e,0x21c7e043981b82021,0xfac021c7e000871e80,0x8f1e810e3c7e0438d1,0x439a1f88021c7e043,0xc5e043971faa021c7e,0x1731c4e08d1c5e2b11,0xc30717b20e27641c5e,0x3820e27041c5e1ce8b,0x2f581c5e0038bc3981,0x85e2038bc38f17871a,0x84be39717aa0e2f0e6,0xe33650be5866cbe08c,0xf80043367b080866cd,0x51017cb202f84a822]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_23:s19L6 s19d6_23:=s19g6 (s19h 690 970 [0xc1e5b1c3e3ed7e5d0f,0xe9e9e22fa0f938079f,0x81787adc1f2f278bc5,0xcd3c5e1f37278c5bdb,0x5e1e8720e426566211,0xe08e6007d1c1f3f0bc,0xbc5e020bc00fab83e9,0x3c63f8e526055081d0,0xbf20fb383ebe14007a,0x4533f301e9770e03c6,0x2dc9944b0fbb83ede,0x4d14d2cd94dbcdf4c,0x8e1e1e4e603c07dfc1,0x8f00fc3807b9c1ecf0,0xf83e9e0f9383e2e01f,0xe1d7c3acbfc3eee0fa,0x3f3e2ff0fb7883f2e2,0x70bcb35e0e35f801e0,0xebc1f0707a7c1e41fa,0xf800fbb8883f6e1787,0xc59ac3eee003f8e0fd,0x44926c66241fd707f3,0x7d5c1eef07b5c1e1e,0x7f7d549f4045e41f67,0xe4f2d27907fbc1fe70,0xf0f53b474f0fff83fe,0x5c200f078801c1e9e2,0xf4f0f5783ca201f080,0xf078809cb00780f102,0xc407d5278041e1e202,0x3f080dc1007811fac3,0x3c0102388a9859c020,0x2f98040ae102793ea9,0x84a1033a840be8805e,0x38062f00406e154317,0x3b83c3d3c40de224f,0xf178bd3d3c5e2f14f1,0xc9f30080fc900bc604,0x78823c9e208727881f,0x82bc20a70827c20972,0x4c8b5f87879c020b70,0x82fc203c04faa4f00b,0x3d87220f01e3020c70,0x10678603c3c613ea84,0x1e9e1ebf1108bce00f,0x5e9e9e2f178415fe1e,0x17f409e2f17a7a78bc,0xc9e20e7278837c9e2f,0xc20ff1c020f727883b,0x5e500845c210f0841,0x50849d4211f7c0705e,0xea5971f2e985810978,0xf104f840be10278404,0x8417e4132cd60c4c6b,0x20f0f108f841fe1067,0x8426e20f0f24faa4f2,0x829d42147110aa109f,0x2210faa10838111198,0x1570853c1e1e3a0f0f,0xd5f87b8e007801e1e2,0xb83c42be4f0f1178c3,0x3c418e1057840ce102,0x3c3c83c3c424e10878,0xafc480700810859c28,0xa5564216f550bc5e34,0x1e3a108b88bfc416ea,0x4f4faa4f4fa4faa154,0xe328426e1a0f0f4f1a,0xf221178040842ee09,0xc68431e10c388842fe,0xcb852784a109fa93d3,0x9e219f04f4f17a7810,0xe9e2f210d3893c5e9e,0x1e03c435e029e21f49,0x887886fc441e21b700,0x878bd3c5e9e9e2f17,0xf14438e203bec46995,0x10871dd8efb237e21c,0xef89058875d54552c,0x33cbb93141a058b71,0xa199010ef84a21cf76,0x8a4db6d10f39a52b6d,0xdddc843ce1eddddea0,0x43ded7e5]) (by decide+kernel)
def s19d6_24:=s19s 40 [0x7b080901b4602407d,0x14407d045901f40024,0x80b612a3f000901e41,0xfdc0117b8022c7e00,0x45991f413c2f022cf,0x459c1ec1322e82645f,0x58a1dc1382d82705f0,0x8aff01163b82285f04,0xb17cb142b96285ff85,0x6c08b1f4b07897c3ac,0xc7b045981bc2022c6f,0xc78a5f0458f1ec0022,0x7f80fb8162f702c5f2,0xc65f783e2cf0bc59e1,0x16645f2c9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_24:s19L6 s19d6_24:=s19g6 (s19h 386 1086 [0x30b1ae7f3c45722efb,0xa012eb12ae6be401d1,0xf4bbef203b5bfc041d,0x5d6b5b6ebe72eeee83,0x8791ff6a74e3227562,0x84a28d6c49e6563630,0x55f5f9bfe8e947918d,0xe52ba52f5df77c1028,0xeb87ebf37e45d1aebb,0xb8787f4478e7011015,0xdb75c413981d17e2fe,0x7adae532d245c8e466,0xdb6fad2a16932c5b6b,0xb9d6592d2f58c68b75,0xcb4db6c5a83b5adb6d,0x5af6bd51caa5a4abe1,0xed4ab5a4cbf7cf6db7,0xa2d305a4a88a808a75,0x4b97df63521c6a8a65,0x7ef9cd6a43b8fd964b,0x5aad315f7bea94b499,0xd5ad2739ff77fdab5a,0x767d37f7dd766ef7da,0x13333433ae3dd5abfe,0x89d57b7dbe87b1fc72,0xc6a749ef6d9289beb9,0x8bc5a6cb09675ea0b2,0xed69aac530f63d4acd,0x66e6926a3d0f529362,0xb7e55ab6df8e1ad4cd,0xaacaeb91f9f6d6a64b,0x4eb821d2ceb82e80e3,0x74224e176bd57574d8,0x69d8fda1c74de493e5,0xf17fd5ff6b3af5eb93,0xb8787ee0b89f076b8b,0x1261e2fc5fd717e2fe,0xceb839999099589d71,0x15da]) (by decide+kernel)
def s19d6_25:=s19s 40 [0x16cb382fb21f96645d,0x58f1cbe507ee07e59c,0xc2c5f0458be58f24be,0x2cc09e10b13c2162f8,0xe40b17cb1e2f802c5f,0xf06023bd42c5f2cd0b,0x37fc0808de36a08bf,0x239fc0008eff013,0x397be5404770478b7f,0x117cb0fc142e978127,0xc3f4117c2841174284,0x579dc4ac113c3f4116,0x82bcde502bcae08a0,0xee6022f820af606f08,0x450f1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_25:s19L6 s19d6_25:=s19g6 (s19h 498 1142 [0xd39368927c241f745b,0x6368d3f38defb68220,0x121b8479e12538dedb,0x178478ead5b6ea5a6d,0x541101a979d4493e12,0x1019566a8e4255b6c2,0x5e092f6ddf8f611dc1,0xf4be5fdeff8ddd9849,0xc890fc23d70931c24b,0x9637dbdc7126b8499e,0x8237dbede244708f7d,0xb5a0aeffbab5bafcdf,0xffdb672cc26f155abb,0x89e023f708f9d40de7,0xd6ad8923cd1f1ed404,0x893bc24e71bcdeef63,0xa11f7a81bcded8437,0x7a1eb56c492ea02457,0x71bc35bbff5aeb8b27,0x9bc48ce2a8917c424f,0x237889ff72fb4bf2f8,0x95865e26f123b8b961,0x245eac855dfbecbe5,0x839dd884cbc5a449fe,0x79ddbc72ed69777712,0xdffefb2e9657777128,0x9114bf5953659489ad,0x5071093fcd6f652636,0xd44b3df625170943c2,0xaeeee36122ff084d90,0x84004264cbd2c5cac,0x77dd0947d52943eeb5,0x64a587d80d68c0440,0x9049304b2643bec434,0x595b6c66feddfd6ad6,0xe7deb512938a3becb3,0x70b4d162537094bd5a,0xe1eeb521f737aeff59,0xb12a784a8ea91544a7,0xb44aae28efb2c965ef,0xf6d68052dd654c9651,0xdb6b6db30957c3d81,0x5b2cf1595315955559,0xd6ad6cc6bbed652c56,0xa8fdc4adeec4ace09d,0x7e4e7df625777bd5ad,0x5944ace12af84a7e7,0x70f6466257f765aad3,0x4adeb78f6255776252,0xe98977d2c4b1e12c38,0x7e7b604a3e12cf84b2,0x84b2e62c1696c4a5ef,0x7ad2d894dcd8aa12bb,0x73ee048ac590967cc5,0x5625af64a5275adffe,75]) (by decide+kernel)
def s19d6_26:=s19s 40 [0x9f881143788782286f,0xf1285f0eb285fc408,0x4771808a1ddb02287d,0x14606f0808a1bc1147,0xcc002287b0008a1dc1,0x8a1dc11434770008a1,0xca19297c1145c77a80,0xca17ca1e797cf34a17,0x7f30a17ca04497cc9,0x85f2ff6285f2878bf3,0xa13f1142f887942794,0x3a2b8c28571850bf88,0x4604f08509e10a17ca,0x2868ae00a15c0142f9,0xa342f90285f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_26:s19L6 s19d6_26:=s19g6 (s19h 519 842 [0x38469e0f2fbbef92e9,0xe896bd8fe584b6e12c,0x12df84b1e11ab83cce,0x791c1c377507433533,0xe9badcf58875c1e6f0,0xc234763f8febfbfc7e,0xe3b1ff7f7cfb892bcc,0xa44b5e12e7b1feff12,0x75bede25df0975cd9c,0x2f7bb6cb30cbede25e,0x7fc25c76415bc4bee1,0xdf879ddd1df6260709,0xd6a255f3bfec45eeed,0x777f7130799dc3cfee,0x170965c235f07a1dd7,0x83d1eee6b5c8987c26,0xce47b131384b3e11b3,0x88b3ddbbf0f4b8354e,0x86abc25cf53e55a8ff,0xb71377fe5df644ee3d,0xb740e92625bf0d3e25,0x87bc3fe21df0793c1a,0x37097dc25e776262f0,0xfd8989c2617098fc26,0xc944c8e118b84a7e77,0x8ec944c0e0f4f8357e,0x6f978993d6f0f53835,0x6b3d928997c265777,0x3a5e1bf714bede1eaf,0xc267f099dc04cde133,0x268f3b81343a81099b,0xf109a5d2f4b3772a56,0xd5e134f8109a9d4269,0xf3ab5135fbb135b84,0x6d689b3d9c89b1d2f1,0xa5e26df76efc4daecf,0xca6599ffc7dbc21373,0x37ba5fbfe089dddfbe,0x9bfcf7fdd6ad9efb1,0x44e2eeddf89c3c2707,0x84cee697892bc25ef6,0xf7f9c97ca5391357aa,0xf97b4bc495e3788d3c,0xe9789cbc272709c7d2,0x2f97b6472f139f84e6,0xc26a709a1c267f0edf,0x136b9984d9e19789ad,0x11a3846ae137f99b1f,0x13a7adf6f13a384dbe,0xddddc4ece13af84eae,0xeefc6ee077dd6ac91e,0x6274f09c7c009b9c2e,0xdedf6f1183ab577fdf,0x12abbb77ec4ede6ddd,0x7713ab84e4e182df6f,0xdbe5e36fce59929277,0x6f8ba52277764550b7,0xf6c46be19c84776613,0x384efe7777b7dbe5f2,0x7092f613c7a5f2f13c,0x6ce19c8477154072f7,0x7713cf84f2e77776c4,0x21ec65df6d6b647b77,0x1c89cdc2717177dbbf,0xbe6bbf4516e0ac4ebe,0xc277f087bc23173445,0xaf09e9d6fb7f7d89e5,0xff625270f627b77627,0x273f0c213dfade3def,0x3c394a5bb6b13b3872,0xe9c36fcb367204f3e1,0x9c89f1dd97efb2b789,0xb789ebcd]) (by decide+kernel)
def s19d6_27:=s19s 40 [0xc51715ea142bd4285f,0x5c8be08adcbc53608b,0xeb3d8224b2f82e45b0,0x79cbe083acf1ec0020,0xf13c7b00083c4f608,0x34791111e821112e82,0xc48c116c604497db02,0x11cc00c047b003011d,0x808f1ec60234770030,0x1cc0027477323045b1,0x82d85f0f3045b0009d,0x237840478f6002023d,0x8de7821011bc4b420,0x723787984046b0f308,0xfc202378405c8d6101,0xac004046f080b61bc3,0x1011]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_27:s19L6 s19d6_27:=s19g6 (s19h 546 1273 [0xede397f7db1bcde32f,0xe5f6fedbedf2fb78cb,0x7f7bef7dec6df2fedb,0x97dbe5f6fb78e5f6fb,0x241602070081c08142,0xe8d7b8081c52a1cca5,0x8736624160551c03a2,0xa52ba01335c45003f7,0xbf4a171c81ee5f396c,0x97ce7dcba56b69d65c,0x797cbd29f72e5c7dcb,0x2f6249694ada65fb91,0xf794a56d32cc741fad,0x9769f47da34d807ecb,0x7a50b6996d94a57463,0xb699603f7d8d36613,0x9d754ffdf4fb469b25,0xcb49d610869c4bb964,0x7426634dad25160124,0x1ad49f2bad6f4e174,0x638c929590da622dad,0xad592df7d8ccc99b5a,0x9559108957719250b2,0x40c2b7f8221044792d,0x1115275b28b6a965ec,0x6ad46db7f967cfaa60,0x5beb6de72085befb6,0x624328db123c9656c6,0x21ec85dc723a84249d,0x7bad32913441e2b28c,0xa93acad5acb9cf7b6c,0xd16d980fb6b406e3fc,0xfefee5f78c926590b6,0xb97ca5b39f712e8c2,0x2e1193d64a4ffebfd2,0x59868b971a7c00fd97,0x6bd75cbf6ab9f54056,0xa2e5f25c73cfe7a54b,0x8e4b97f7cfdf9c9eab,0xfde3cfbfb8094adae5,0xa3e8f897e842fee10b,0x2fee5f25cf55b34be7,0x5b5ebea42e3ee01a2b,0x9a4bf7f72fefee5d2a,0x6ef34b741eab4fb8cb,0xec5db3dafee5facdcf,0x76f5362e7cad9f5972,0x336ad5b6cf95b3ebe9,0xb6d969ae6bacbc585,0xb34acbaa56025315b4,0xfd89b37a9d6a36cd95,0x5be8b643a8e5cbd3f4,0x7711c]) (by decide+kernel)
def s19d6_28:=s19s 40 [0xc6f0808d1bec04046f,0x2606f0808f1ac2023,0xac11a606f000981ac0,0x8f1eec000473047981,0x200011ec0023c73000,0xf600104f9ec002687b,0x3d80041367b0b50008,0x4799c0011ec0020d7,0x4c8f2001323d84980,0x10b39ec0094823d80,0x1f822b32fd40008f60,0xf0424a5e0419a5e2b3,0xbf68113c0022d80045,0xf798113c57c7e2be08,0x45b15f3c5b15f0478,0xa208f1ae6023c7b15f,0x660478d62]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_28:s19L6 s19d6_28:=s19g6 (s19h 563 1056 [0xc051ce771467b2efda,0xa96c4a5e1ee28ef0b6,0x3daf7147bab513c39b,0x41c5c51fead40146bb,0xae9b146b8014878b8a,0xe59b3966a71329d65e,0xbbc04f2e4d6adb7dac,0x4bd5d0e9f6c69f1c88,0x6a2d8e806f225d389a,0xa45c2d8989ccc250f5,0x70db6154291f6722d8,0x9270e44f3e6ed36253,0x131a6f235094ee1322,0x5e29421379893304a7,0xd914678849fe6b4852,0xa10a293f53f51c8a4d,0xe73df77fe429470935,0xce73e7126d31953f4f,0xecb3084dd59146b9ad,0x27e2a7fb09947d84f4,0x4f3652e5b9613d7984,0x5c4295f0814ab8a429,0x2fbec52ce2203690a5,0x62d57d60a296f53f28,0x8a57c56052ee6d955b,0x898bc51df6d66514bf,0x97f35a1a4cba597636,0xa298756adb6af2c5a2,0x6972e298f0da263735,0x85b2a16d906b7d558c,0x16b629170a37cd142b,0xb6b452be6732e56d68,0x3ebac5a263f35b6aba,0x6a7f2298f0a65cdb0d,0x7b0d34fb5929a7e9f6,0x4ca65ef9cd6b4fd3f7,0xa67c1323ede10a4bc4,0x5a84200a13bbb91330,0x703bee851cea94a1f7,0x4035530fb0088e0b7b,0xddff281ed5f977d840,0xd8c802435652d96242,0x11b68b6cc23170f607,0x4c9b594b5597c858f2,0xb9cc38bab16510af98,0xfdc4f7eec4c8e09dd6,0x32c8f625777bd739a8,0xd486a708528e0325f,0xde5d3084350991d421,0xc24f70f38fe3e10842,0x49f873ef8f8909bdcc,0xcc8535e14d38528e21,0x79c8ea30aa552ad496,0x95ff92ca8c805932d1,0xc8b9714d384b2290f0,0xdbb22c24ae612a9fa7,0xe1ce3f8f8a6bc25914,0x8a43ccc12954c48527,12]) (by decide+kernel)
def s19d6_29:=s19s 40 [0x115d37c117ea023c7b,0x45fd408afa8117c22c,0x456a5f047865f4e10,0x3e3f31f045f041ee5f,0xc117c74c7e0874cbe6,0x6c2b4117cbe4116c54,0x6cd178006d9782b411,0x97836d717aa06d9783,0x78bc802bc308fc011f,0xbda6c4f24f1f8b4802,0xf25f17938d2f8bc9a2,0x71795c57a82f257a82,0x8fc5e618cae2f271a5,0xf04089278433927c32,0x17cbcc6203bc33a02,0x285]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_29:s19L6 s19d6_29:=s19g6 (s19h 518 1019 [0xe84205cbfb91749869,0xb8fbad48bbec4842fe,0xbbec8bbef3ef52991f,0xf8e6627e5d99b10c38,0x84210c7ba30a9fa7c4,0x8be5322f8bfcfd989f,0x70a6fcc09ba9094ffb,0x7dd2264f27a9ef229c,0x610cf920538e2d7ebc,0xf83e3ef77b244f9e,0x913eb98434eaec537e,0x3dc14bfdfdfa472f2d,0x7ee3db6d8f63af2204,0xb05df72ff797fb8cbc,0xe20265777dd5ade91c,0xeeb56b480a75c08539,0x36e29bc27bf6265704,0xee2b54b09f9c521ec4,0xfb81cfbfb8ea10ba25,0x3d886fc5efb22efbc,0x17a523d651689fbc5,0xad0cc265f0f607de72,0xb5636708734fd3fee1,0x4254068421e5ad1991,0xa1e4e548853becb4e6,0xa3a6e722d39939778c,0x1b385908d1d7231a12,0xfa50db1904c9448dab,0x5a33236ac6ce10f236,0x22d19918cb1b3843cb,0xc6aca888bc552841a3,0x7429df5514cb334213,0x45a29e70c68ea39a94,0x1a1087294e72cd9c9,0x3952214f3b2d399095,0x778ca6e72c1322d299,0xae4634254742db9939,0x8b4e64e5de32b211a3,0x23475c8c684a8e9b9c,0xe45a332d8993951d64,0x328e25a062e5d86840,0x181e5b1cbbe59b231e,0x135a30110c0d046882,0x33afad7bedb20d9]) (by decide+kernel)
def s19d6_30:=s19s 40 [0x3bc34a02797984406f,0xcbe12a1101bc254620,0x54617c254b17c2561a,0x17c255d15c254615c2,0x255813c254213c2542,0x2fd40952f84ac3697c,0xd801880eee1016dc20,0x1a3b801880e6006203,0x87ea02d8c3c80f6310,0xc405fe480b60103a39,0xb86f0880de002203de,0xd6139203787984406,0x101bc3fc2203784e48,0x1101ac004406f09b,0x6b087901ac220346f,0x93c016c93d016c0206,0x27d01ec]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_30:s19L6 s19d6_30:=s19g6 (s19h 443 1341 [0xf6129b6f3dd7d06f39,0x645bdd7e6a3a1d7946,0x202596dbce59b22291,0x168bbb75ab5035d6bd,0xbce40956a4556b4022,0x8ce46d6da4451b6d6d,0xb672d9eb52d6b145b1,0x4e375cbb258250a19c,0x6b5264e37329b099ad,0xda08bd7e5b6f396099,0x12a910ea100ea822ea,0xb7f94b3914ad2956ff,0x39042db5a0113356ad,0x4ad9ca893606db5b6f,0x4886d216c618235b69,0xa030b5b694b9cb5adb,0x2fd2e728be4be46db5,0x63a52cc5afce75faf1,0x264076972e36e812ec,0xbc4be58725c79e7f3c,0x8fe7a10bebcb971d0e,0xf5faf2e8f974156532,0x1d74a1705cba0ab2e5,0x97a1d66ca8ecc9d797,0x4bb8ec962ecd9cd7d7,0x56cc94e7284af39af4,0x972e3a01b2d9ad5b42,0xdebfa29bce46d80e43,0x3a66cbbe58250bbe72,0x529b0996f390073d2e,0x5d4b391b6329b35ab6,0x2d123951201a063507,0x599234e5488ad26b72,0x88bdc8b]) (by decide+kernel)
def s19d6_31:=s19s 40 [0xf6004a501ec016407b,0xd2027892a02f540080,0x9a02fc388fd015a97e,0x25f1eb1f856a02d8a,0xfa82025f101345f002,0x58be1570e65f1015c5,0x2ae1d4be15678be156,0xd15c005595c005597c,0xc2ada17c805597c2ac,0xcf13c00c793ea05597,0x3d9000a0f6a1917463,0x42a0ba19aa0bc01434,0x5a82be6504fb4a09e1,0x3dcbfa9415f5282f84,0x617c2b5417e1dc7ea0,0xf5c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_31:s19L6 s19d6_31:=s19g6 (s19h 453 1358 [0xa7396eb5a88ac74ab5,0x44303411a208633964,0x1d0ebca37b094d68c0,0xfbebf5f916919ebf35,0x63af1d6beef4b0e97b,0xab27b1d78e75ed33df,0x675e00d046f635af15,0x1b396019fc8bdf3802,0x9fcbdf29476bcecb38,0x205e82c5964279596,0x4364c7664a4120e5ed,0xed6a0578b06394102f,0x97ad7b2fdb6eaeed68,0xff0088257bedadad4b,0x48ab5238db46de34b4,0x8d5b1a8c0d6bd6b9cd,0x908ed966ce58723512,0xd465f88f966ed4df5a,0x658dd5638bf1174280,0xff391770959661cac,0xb0e599dddc74d908c2,0xd921d99296db168db6,0xa30b2d911d9ab4fe72,0x7b29521ab35468654a,0x4657b1ab0e528d40d4,0x8f8c2c84ae46a20f8a,0x8f9118ecd8f883e333,0xc7232a551858fe3e43,0x7b30ad488752095107,0xd985f184d901d985f3,0x908be4420f8cc8be4f,0x9af47bfb83e0f8be2f,0x3e206547b09504432d,0xb107eb597e0f8ea0f8,0x7bb5222974135ad9ef,0x5019]) (by decide+kernel)
def s19d6_32:=s19s 40 [0xcbe2ea1de5e182e25f,0x84497c48c3bcbe583b,0x1b70ef2f877b82f877,0x700303bcee1de43e5f,0xc2f8ba962f8c0ef347,0xba8c3b8c4d32fc3c8,0x17d3bc617c5d4213c0,0xb86c978ca4613c8546,0xf0d90892f960d92f8c,0x3f0030364ee36e1b25,0xe1b278be00364be42a,0x630be1b2d0be40364b,0xbe5865cbe30f2cbe65,0x2e77083065cde32ee0,0xe030bdc06163f00183,0x224be31e178616787e,0xc2cc8fa58]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_32:s19L6 s19d6_32:=s19g6 (s19h 360 124 [0xe157f8473e2f4b522,0x1404a82215878a2056,0xc0a061708e7c2aef11,0x7c902ab81414a00ac5,0xc7e15939242aff10ac,0x2979fa482b279f1a40,0xcbc0560e157b8072f3,0x13652b62b37022940a,0xbcc96fbec02295b1a9,0x4a2b3f36352821a84b,0x12860bd530448e841,0xb62b471489bad4550c,0x1c02b4f3b8d488ad82,0x732ca8ad7d515ab8a3,0xadbc0a00ac3c50c2b6,0xacdc0a2b571bc80128,0xad7d915bf922b77140,0xf15a78568e0092c948,0xd4f0400d3f015b395,0x72cee44dbc00d4f040,0xae26c880ae1c125736,0x10ae3c0a0ad96c824,0x15c388572e48addc0a,0x42b9f0056cb6720ad9,0x75e15b789b22ba756a,0x815a82815dbaa44085,0xa5b810215df88490e2,0x542b170212438575e0,0xa6f80af3c14e70af1d,0xbbf0aedc0053bd5a80,0x57be02bd710af3c242,0x2112b8614478e15f38,0xde77ca25df77c479e2,0x1c2bff14a2bf70a457,0xc0242f0b05c2c0f0b0,0x2bff0b07c229707879,0xbc2fc5f8b09c0090dc,0x5161f8586e101e00b0,0x6dba8affc42c471beb,0x3e68b13d51603857ae,73]) (by decide+kernel)
def s19d6_33:=s19s 40 [0x858a1dc6322e8c645f,0xc5f1232c5b1232c5f1,0x20c2c6f2c43e5f1b72,0x1dc00c2c77185981bc,0x30ee24636e5f1858d,0x184278918018731230,0xc64c0893e891802d89,0x18112771930ba32617,0x1126f253181126f095,0x1125f13b184f13b18,0xbe36e1125f701125b7,0xde1060449bc87c224,0xa3b80181127718112c,0xddc17c354613c60449,0x7c00c70730031c1dc6,0xddc13cf6dc17d3d5c1,0x355c13c355c17d3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_33:s19L6 s19d6_33:=s19g6 (s19h 368 1418 [0x8c68b75db6eb516dad,0x9b6db5adb6da8b7315,0xf64724b57da90f4390,0xa98fdaf5adb1c8cdba,0xbeb26df6f4a5ac7494,0xcd36fb7d8e9c9ff9ec,0xeea3e426b57761f209,0xe8eb75ab5b43929d6a,0x522ad6ef97ead6d8e5,0x6af47568d46d2948bb,0x12a391952f9cb0ca6,0x6bd6b9c9c69ca8c875,0xbbbd6a961776dbe917,0x209de7eb59302ababb,0xf5dddea255ae5f2c7b,0x87a1cde5d2af5ac0fd,0xfe7d221d343999f498,0xdd2235316d1164ce64,0xc4dbb8f8b75b1fc7c6,0x4266675ed7ce48797c,0xd7495d6ac3b8f581ea,0x77b6c937f4992c9490,0x5bf1db4a8f5ab6426c,0x4c872241d5fad707ad,0x4b653ad634c993df4b,0xdd659541ea8b2ca369,0xa90eafd6a5d64e59ba,0x11d86b9f38ea52b0f5,0x7b547f47f61c6ad275,0x87aaaf6b5eb52ed01d,0xdb232ad2f84a9bc254,0xc25487aa0f5ed65f97,0x15af52551f5d65f97]) (by decide+kernel)
def s19d6_34:=s19s 40 [0xee1813c2382784705f,0x6dc1e2f80705b00e0b,0x2fb8685f20e0bee0f1,0xc614c97cc14617ea38,0x185f00306dcee33615,0x1843e77190fa5f87b,0x61dc6722f8798c2f8,0xc20c3789684186f001,0x7f841867083391bc3c,0x33800830de1066c338,0x61e37841868ce0020c,0xe00630338018c0de10,0x78ee30f30378c34c0c,0x3027cef5000c3b8018,0xc09b3b85a80187700,0x790030ee00606b9dc0,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_34:s19L6 s19d6_34:=s19g6 (s19h 472 1453 [0x8aa12ff6ad9cb36725,0xf1ab6d8ea2d5ae735a,0xb2fcbe3a8b6bd597e5,0xc2545556a125f16dba,0x7eab5ad96fbed255b6,0xe45d598e544b51945b,0xed1feb516df87568d6,0xd7b16df9b3916e3a5f,0x6145bae16e7aa2dbf0,0xbcde32f8d7545b30d4,0x97f9c86c8b77d537b1,0xf0b79d522491d9b4bf,0x35b31797e5fce4a2de,0x85c58016fb9a5f41d1,0x8b172e039ff8b17162,0x85bce2e2def252c5cb,0x2379beb5657eef16fb,0x1ae6b524a5b666f2c9,0xad72cc2def65aa4496,0xbecc5cb84cb64172e9,0xc2dff17ad51de94b32,0xb9617038bd7393bf2c,0x8d23601817612e77d6,0xc2e0f142ec948d5115,0x98bb242e2c0330b85c,0xb612e2daf220b16ad5,0xf01542c8e63577776d,0xb916d999ecfdb160d5,0xdb662e5d5f57eb9cd6,0x13986a004616c5c3e6,0xbba539c8daa9b09517,0xb6eb56ca4c30b8bcd8,0xf6c55f14a298d5dddd,0x739ad722d8d20550d5,0x45c7e1a45b171b9bad,0x8ece4696c25401d422,0x956ad939b6d8bba45c,0xbf110b93caf94a426d,0x8a2e573644c348f22d,0xe5f10b99c3ff58172f,0x97e058b9bc5281b4a2,0x6daddad6085cee57f3,0x388b7b2c0b9fcdf0cb,0x2b5168d5ddddb174]) (by decide+kernel)
def s19d6_35:=s19s 40 [0xea006323b849801875,0x39dc00948c3b8018c8,0xc39900030ee0060b,0xc00634398018d0ee40,0x30ae9e230ae30494a,0xe3261e3e8e38c3c7d0,0x13f30c3c6f1511878d,0xe30cb4be321fcbf986,0xf8e88fc60e897cc4c7,0x21ee93f50c2b8c0e92,0x2f87ec4097cc8c213c,0x7eb02787e842787e96,0x2b8074c0ce0023a338,0x9d1dc004fba3b95d80,0x8be005dcbe39a3f005,0x2eed0be405dcbe2ee7,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_35:s19L6 s19d6_35:=s19g6 (s19h 485 1488 [0xd28ded6a36f8d5b7ad,0x7f1da642c6dd6a11b,0x6dbc72dad61c6dcf9f,0xfb27ad8f2deb5a926d,0xbe34b04cb672cc4ff9,0x2390ec357c5ab9c8b2,0x4ffa2caf955f57dbac,0xa7a2ddab14aafb0e52,0x7d9ad157d988869664,0xaae9d63cca5e815f65,0x34c650192965819296,0xa42d8ca011003ab356,0x43608db5b6f39a9156,0x4bf12aef66440abf64,0x2c91cc995f11cc7379,0x644e6901c874f96442,0xc5b80596a990157c8a,0x4db1fc7c6c926449f2,0xe31b2dd16273c7c59c,0x2bbe2cab5103b36400,0x38cbe2c35221d44de9,0x202ff46d2f8b30ece,0x85f18dda89bc5b7c59,0x38ed960238c627e4fd,0x5f17ca3005ae64056f,0xabeafb028c926444fc,0x146094301182500362,0x9609918ee0ff2719a5,0x35365d6bd2b5a2518d,0xb98958c31b38c11228,0xcd96eb362d5471231,0x6ca25852cc36c6c348,0x9bd195986d9c4e5ba9,0x251a3184721da6c2c8,0xb5e944726b4a5eb367,0x1b39627f22f7d606b6,0x30b2f7c8876bf2ab38,0x1417463cb2943bf97,0x650726ce415472ea7a,0x1472e94141743]) (by decide+kernel)
def s19d6_36:=s19s 40 [0xec5e195ec5f393005b,0x47dd83b4bc32a3e195,0x4bfd8b17fb44197c3b,0xb01d8bfd8bdcbfd8bd,0xbfd8f16fb1e2f80ec5,0x93ea762ff6685f21d8,0x20d91745acf13c00b5,0x9810678fa0020cf1dc,0xf1510833c6f981065d,0xe3be608327e60833c6,0xea0832b9c78fea0419,0xe006ccbe48a3f25b1f,0xf9098fd497917c7dc7,0xb80e45f1131f889f22,0x1988fc06c2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_36:s19L6 s19d6_36:=s19g6 (s19h 516 1518 [0xdc202007938d38d8c2,0x5bf6aba872c8ba100e,0xf6e067c4dbfcb7ae0a,0x42eea24b0f0febc16,0xfee4f82b8c1d010b8,0x10bab8085c0217570f,0xfe38e8202dc3c042e0,0x72f43f8e3aefead6d0,0x3dfb50fe3f7bcb3df9,0xe5dedaddff21df6e39,0xd42379a2fb00a872f8,0xe11b68b6cc8f2c7ba,0x503975efea025f77d8,0xc88ccabb6238ea008e,0x2f7f2393bbbb3042c1,0x5cb48e5decbb73fe7e,0x614848ed865f9cb40e,0xa400e36eac658de6eb,0x94b10e31badd61bb84,0x6b6d1b6d1621d986ee,0x7f2dff01278049e6db,0x95704443e5c72287f8,0x79571bbf6ee369f9bb,0xee6472687f31cb9729,0x91c9263e3f8f925cb2,0xd8e4438fa199163ed9,0xc3c7d9b1f161ce3f8f,0xbdf84fbc11061a65e,0xe2c3fbd987f7b37423,0x617ca3209910beccf7,0xc22f8b0487f91c885f,0x4bd081650c550c0bec,0xc40c48c09182ba3ae9,0x241dad0dd1b01d2221,0x920cb184914c039487,0x4172e5932cd5661ad4,0x8085d98bb042e08836,0xd9697e5cb8c6385d8b,0x561212d2fdbaf59020,0x72e3697ec5cb99eb44,0x758d2fd9bacc125f9,0x908c42c42c3acb3658,0xc682d075f4ffda1fd2,0xad02d0fe2d0fe2d0fe,0x1984b8b146a46585c9]) (by decide+kernel)
def s19d6_37:=s19s 40 [0xb71f84645f004265f,0x6ec27896f22784985f,0x278421127920842789,0x4213c0096843798384,0xbc914213c96c213d41,0x4f0836678de0020d99,0xf3d84f0f3e44f08956,0x98fb843787980086f0,0x3784885278fb842787,0x791bc229393c2293f2,0x309c8de1084c9e1149,0x6f0ffe44f113084f11,0x10e4e09c8f1bc004e4,0x670839e4e0839e4f09,0x8425886842787f8008,0x384193258419327886,0x26c3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_37:s19L6 s19d6_37:=s19g6 (s19h 671 1555 [0xe59869ff3f662edd66,0x33118a177954ffad6c,0xb3961e46c3cb0f2cc1,0x5fa5d98172e1284be5,0x8912ecddc942e3a2e,0x42ffbac525cb8b1716,0x9f67c74083737469e8,0x55cf18cfc740d870e9,0xf88295da66e8d212b1,0x955f22c3cf3c0cb3ec,0xf72862d4767d87c971,0x1875feac624107e66c,0x69ce5076bd30949de3,0x1ebb483a8ec5d922a8,0x3773d380213ed28474,0x8006c782006c7860cb,0x18476bb374e0188fea,0xc718063252201b3e18,0x83c0ec38e86e81dce4,0x62e5f3d00da70e88ec,0xbc0a147e340daf28f9,0xa1a468109e2e3484a7,0xd865eaba5c6c25d29a,0xcc30ba522c32ec10b8,0xcbb6458072ecc25dba,0x968d2ce304a14322c5,0x943918dae6120ef39,0x2f9c842ecd9c842fd6,0xde327d29aa185c6817,0x1540bb097a18909403,0x9716197662ec5d8a17,0x85062f32ec25d98871,0x71b08fd6697ecde3ae,0xb4716120ef66e8d8c,0x1612edd2e5c6c5cb9d,0x17eb53318e32e23b17,0xecc5cc738dd6c8b746,0x32c071929c8058bb08,0xd410be28c129ef0296,0xb5a1b5533550c484aa,0x2c6318e1186242576,0xed4cc948dbac12b549,0xccad99071b746c9480,0xb75999ecf3b9690afa,0x88b920bff50a1d6c8,0xdebaa44b191cf38c29,0x3d4d6a0867546ef3a9,0x37a9d6bdaf4e31c4f5,0x28dcf0322c426c328e,0x292ad9a87c8c6194d9,0x916eb04a1b20ed9ae7,0xb5043786cc3846ed6b,0xc8b33d9ecd54b18e26,0xfff75836fcc9a6d916,0x5a258b1498b75a1fe1,0xcc7b2d285f]) (by decide+kernel)
def s19d6_38:=s19s 40 [0xc2d400437800813e6f,0xcde00204d9bc2d4213,0x42799880086f001035,0x10b1bc004213379988,0x8de11913c004646f00,0x8789e0021e3380087,0xa93c20ee93ec000867,0x82066938206693c20d,0x40a1278e48bc209293,0x164f0878d19c004278,0x5b9e2785b843c6f085,0x53c4f0b71785b84278,0xde12613c24c3c6f11,0x378009b606f0013ec,0xd930278064c0de00b3,0x66b02714a8bc6d5813,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_38:s19L6 s19d6_38:=s19g6 (s19h 584 1601 [0x252038375c3b494f5b,0xd23a77ddf3531a4a45,0xa5ba348e85574bd530,0x8dd17feafa01e4e664,0x1d8bb2407a08e7b895,0xc25d984bd172e32366,0xe426cc5cb4e231c2ec,0x65bad5b65b6ac2eb5a,0x61540845a58b6db65b,0xbbb6dd6adb6cb68f8f,0x3919d3fa7e0b5f36d8,0x8d046eb65eadb7ad6e,0x6ca62b661d046e8e6b,0xe98723771b1f9b0ca6,0x5325b14a61cbbbbb30,0x5740a18d9cf73d16ee,0x502d4291d0221c1182,0xc7661e425739031aab,0xe9c60955a8225c918,0x2890955af46c712128,0x4f40318256a93559c6,0x64d6a089f0d96038c9,0x48d8224223e48301c3,0x8c46aeb5419754d169,0x2909516c6246d55a8b,0x8c3a148a012ad62d99,0x18c7cb659872cc71b3,0x457b39195d1cf58741,0x242501d62e5d9291a0,0xe5c250dac766ce6a86,0x29b2c7563e8f908dd2,0x825172e18b97661e5b,0x1d63142e362f92e5c5,0x25172fda2e5c116e6c,0xbce4b978f2f4cdf82c,0x48acba14bce5365a70,0x7665332e6679162ecc,0xaa6c12b283b360fc39,0xb661d30e5fff1fc7f2,0x6c7ce5ffc470c3ca6a,0xfddc117ea1433977ce,0xc5bad5dddc6663d99f,0x49498f63bb97ab1e5d,0xd6bdaa4a464227a915,0x8cb4e735ab8cb6d665,0x9fb6129f924b4d96db,0xdb6eb56dc658aa14fe,0x9ab6dfb5b608cf645d,0xcb3642562556a132d9,0xeb5ce535584f896789,0x929f29865272b1248a,88]) (by decide+kernel)
def s19d6_39:=s19s 40 [0x22f0a1604f125604e,0xd4347ea163f98c09e6,0x448fce54016c019e97,0xf4be66e3f1e13372fc,0xd801e12f95e8fc784a,0x5292b8f09e2d801e12,0x1a3f0066e5f88b1f80,0x7c2d427cbc00ae4bf1,0x84f97c27d917cb04f9,0x13e7b09f1672f894,0xc2d4b17c004fb43d90,0x31f803332f85a87197,0x5e249004f006125f33,0x26cbe5826cbe1ae136,0x86cbe40004d9ec4a4,0x5835cbe0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_39:s19L6 s19d6_39:=s19g6 (s19h 433 1190 [0x6246cb12b00fc48189,0x3f94c93212bd09516c,0xce3e948b91c3c8a49c,0xeeee2ddca77cb3ffac,0xa5fff5833977166bb2,0xe7050cb7c00ca196b8,0x2ef0071200cb9c45ff,0xbbc5196f8bffdad0c3,0x21186d38d8c2a4a40c,0xcbdc2d332b1b18413,0x4de31865ee661b6408,0x880cbfcc32f736458,0x361cbd9865ee1608ee,0x8b3919838e30cc1cee,0x6d9865fe08c11baa00,0x4c3966c8d4686d9c8c,0xb1046d29008b21186,0x8c71b26b40c618d8b1,0x4c8d87908cf28660e9,0x294f069329114ad690,0xf14aefbbe320f0b95c,0x7c42957110cc5c4330,0xc04a190b8a2e5f10cc,0x1993ae45826936c9b6,0x60942e670a57cd01ad,0x534296aa2952349482,0x666e77ddf0332f10e8,0xb5b2294663e2199fa8,0x49df0842dc1565a906,0x4321f2c48c8651277c,0xdba8b975633470e317,0xd686b72cd6cacbb044,0xd68cd3ce9ada99852,0xa30b9dc335733452de,0x734662e26b35a11aa8,0xba8645e2890071a334,0x48219a78df6a2fb199,0xda00d367229a4b6729,0x35f179967f5942ebf7,0xdb0db6542e7f0a5dc3,0x66ce29d16f92cbc]) (by decide+kernel)
def s19d6_40:=s19s 40 [0xcbe1aec8be1261ae5f,0xe05e01c0b1f835c38,0x785e0059e1f803c2f8,0xe802c50ee00b383d80,0x258be00b1e3b849962,0xdd80058ee5859cbe25,0x832f802cd0f6400163,0xf8088f2f001832f001,0x2784990007b0931292,0x71b22e8052b2f98580,0x8be400323d894b22f8,0x126c8bea56c8bf122c,0x30d2fd4645f20c8bf,0x7c00719e3b801e5278,0x6770e31672f8948719,0xa1ec8000e33dd8001c,0x38d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_40:s19L6 s19d6_40:=s19g6 (s19h 392 1636 [0xb88a4a2d35590cdbdd,0xbe023aee9d6d68a19b,0xcd7c0670ea19bf8887,0xf0ce5c338f3be08d70,0xf7b56efc34b7b96339,0x4d127a65399650badd,0x590495c4d910094539,0xf81c3e19b387436790,0xf0ce9c0b905fd8b092,0xf3800e1e258cedc33a,0x3c77d8b19df81c3e04,0xe15884d633d70cf3c3,0xa6402cdf5a2eb83d61,0xce769633df0787e8e7,0xf19fb867de17e2fc67,0xfc680e19ff867be0f0,0x38671e1a079b6f1ff1,0x849fba4ba8d05cd19d,0xd07c341734675e19cb,0x26734676e19cfa0b58,0x179a342756bc7ac5a1,0xb08d1a1b8234683e1a,0x7cea2b9633df113f6d,0xee62db6cdbede24fc6,0xee2cdbede33ef513f2,0x33ff50d11c343f5467,0x9f93f1a1b9b2b8adb2,0xcb2e0b1a038bb1a278,0xde6b4114a44d6827ed,0x79ad1c6ada12773466,0xac6c68be68d15cd19b,0x8d1bc11a5cb8d19c36,0x51236ac6ce100a5cd6,0xd96a7e9a2e868ce094,0x43750d1bc023f008fc,0xfc023f33672cd24d63,0x6c127f3466ee6b4008,0x335a119ad18cb1be31,0xb1a179b1b48a5226b4,0x5c04ee013b9b6dadb5,0x68ee036924bcb310da,0x392b5b96b49a347f34,0x717be4432cc949645b,0x84a3c337f0e2d64128,0x1c7e19c380ccfc38a5,0x872c658df12b6094b8,0xf9ff3fdff1a4386c34,0x89f93f1e7e3487672c,0x6dcff9f9bf9f8d23c1,0x4316d91a4f9b234977,0x285aea34a773fe7ed9,0x1cfdb]) (by decide+kernel)
def s19d6_41:=s19s 40 [0xe02615f3002780985f,0x254be00944be0119cb,0xae006d4ae0225cbe02,0xc019696c4dc6e004dc,0x838fc007496c007497,0xd4bc66a3f1b58992fa,0x5112f866c4d978334c,0x14253a4f0a12c5f0a1,0x1a2b9488bc2853a49e,0xe4f1511c727a848fe6,0x151984f89d3c4fcc38,0x997e608a9e37e6984f,0xbf30b17e61da97e628,0xf649f304549f30454,0x3c4fa930bf3227cbf3,0x1f5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l6_41:s19L6 s19d6_41:=s19g6 (s19h 568 1174 [0x2cef0b72dd295b6c7b,0x9fb1f6b449ee385df6,0x8b4664a30b93d96214,0xc8d2bc257ff9f39c2c,0xf7de464be195ffb5a3,0xa7e5cbd2521b25139c,0x1a478499e4a7394d3f,0x69fb353f617538532e,0xebcff9f893f6b6a8a2,0xb46113f637b335a24f,0xc849fe6b426449fe6,0x468d2dcd2229723267,0x693e6b4688e184d1c9,0x321c8b6464de2149b8,0x4cf24c8d31cd1a5f9a,0x96b5868e6464eec943,0x4582646c2eaf0ca08d,0x4a49f93f6db4a5b6ce,0x7859153f4fb672cc2d,0x3e31869ae4a465982f,0xa9fa7c6c2ec735b4fd,0x8896256153e36a7d88,0x855a84202425aa193f,0xa312328714a2555891,0x8ca3c5289556246156,0x8cab566aa44942a8c4,0x469bead7c65894691a,0x4ef544a4e6b469ce2a,0xef0d8a26b51a6f8de3,0x8c12a254704aebea34,0x2a254f04ae726f1891,0x3eea895dc3f12c3121,0x961779c94ec6242545,0xe256164653e1991a7b,0x7678884b9c21a19539,0x9a5f8c212e34ff0971,0x21c7d6124c8c59c25d,0x30b1fc7c5daece471f,0x563ecc2ac704cb363e,0x9b231862ce6ce45dc2,0x6637bc261cb33bbb8e,0x470bb7c532ccfff2f,0xef086646a1ec8d41c3,0x26f733093dc132ccff,0x10c13c2ee70f2ffe44,0xd9c8d2bd9ce3e32af1,0x351702fe96259c8a43,0x86a4edd96406a3e094,0xf1a9b9dfd5ad1a978a,0x55d0d49d4351730f26,0x4dd8fe73ee733972f7,0x15c2cdf67226df330d,0x967ff1c8d3dc34af0c,0x7a526fb94350f0d41d,0x3ff8e460be1673b399,0x8b38b8cac8dbd296cb,0x8d3fc5f3961a9fb391,0x67b3c72350f0d41d9c,0x91e4536ec8d51c3a]) (by decide+kernel)
def s19d6_42:=s19s 29 [0xe2847e1d278b66062f,0xcbf14a3f4fb1fc518f,0xd12f874a5697c3a629,0xccbc7e1d265e5f0e91,0x5495f50e895f51db95,0x7a63f8ad1fc558ff54,0x5f8b11f9e88fe2bc7e,0xa97c54c74cbe2a7166,0xcbf1723f8b71f8a9c5,0xbd1f8568e997c2b62e,0x15b17e5f8]
set_option maxHeartbeats 0 in
theorem s19l6_42:s19L6 s19d6_42:=s19g6 (s19h 335 1444 [0x90f38fb37427ca6199,0x21336722d9c8d8e130,0x3219448040e1201038,0x9938165044abd5e712,0x8dae65985dde1b1ca9,0x2948852af589584d9c,0x9c41874af00809fe12,0xc6f177f9b22d0fc024,0x697b0bbfcd928d35c,0x397b30bbfc0880d811,0xc125e6697b30bbdc2c,0x24093f2ca1aa785f17,0xe20497a9986aae094c,0x3f17c5f161aab886ab,0x27e4fd85f28c2ddf09,0x3cfd845f1ab38885f6,0xfb308be2c139f8c09c,0xf13b052bce2464b0a2,0xe241fa93d9307c1f0d,0x8e25e12520fa41f07d,0x5e2997e5f01a227dc8,0x9d78d3af913db3148f,0x8214252bd5eb12b092,0xb5a356f155e2b50363,0x4f7dfb9beb54b150b2,0xbd84a8221afcebeb56,0xf71f6b0865441f1032,0x8ad6897bec73ee1323,0x41106b4a7596b51abb,0xe9febdad1d79c6f7db,0xd6b67be]) (by decide+kernel)
def s19_d_6:=(((((s19d6_0 ++ s19d6_1) ++ (s19d6_2 ++ (s19d6_3 ++ s19d6_4))) ++ ((s19d6_5 ++ s19d6_6) ++ (s19d6_7 ++ (s19d6_8 ++ s19d6_9)))) ++ (((s19d6_10 ++ s19d6_11) ++ (s19d6_12 ++ (s19d6_13 ++ s19d6_14))) ++ ((s19d6_15 ++ (s19d6_16 ++ s19d6_17)) ++ (s19d6_18 ++ (s19d6_19 ++ s19d6_20))))) ++ ((((s19d6_21 ++ s19d6_22) ++ (s19d6_23 ++ (s19d6_24 ++ s19d6_25))) ++ ((s19d6_26 ++ (s19d6_27 ++ s19d6_28)) ++ (s19d6_29 ++ (s19d6_30 ++ s19d6_31)))) ++ (((s19d6_32 ++ s19d6_33) ++ (s19d6_34 ++ (s19d6_35 ++ s19d6_36))) ++ ((s19d6_37 ++ (s19d6_38 ++ s19d6_39)) ++ (s19d6_40 ++ (s19d6_41 ++ s19d6_42))))))
theorem s19_l_6:s19L6 s19_d_6:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19l6_0 s19l6_1) (LevelN_append s19l6_2 (LevelN_append s19l6_3 s19l6_4))) (LevelN_append (LevelN_append s19l6_5 s19l6_6) (LevelN_append s19l6_7 (LevelN_append s19l6_8 s19l6_9)))) (LevelN_append (LevelN_append (LevelN_append s19l6_10 s19l6_11) (LevelN_append s19l6_12 (LevelN_append s19l6_13 s19l6_14))) (LevelN_append (LevelN_append s19l6_15 (LevelN_append s19l6_16 s19l6_17)) (LevelN_append s19l6_18 (LevelN_append s19l6_19 s19l6_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19l6_21 s19l6_22) (LevelN_append s19l6_23 (LevelN_append s19l6_24 s19l6_25))) (LevelN_append (LevelN_append s19l6_26 (LevelN_append s19l6_27 s19l6_28)) (LevelN_append s19l6_29 (LevelN_append s19l6_30 s19l6_31)))) (LevelN_append (LevelN_append (LevelN_append s19l6_32 s19l6_33) (LevelN_append s19l6_34 (LevelN_append s19l6_35 s19l6_36))) (LevelN_append (LevelN_append s19l6_37 (LevelN_append s19l6_38 s19l6_39)) (LevelN_append s19l6_40 (LevelN_append s19l6_41 s19l6_42))))))
def s19_x_6:=toC16 s19_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19_n_6:1709=s19_d_6.length:=by decide+kernel
abbrev s19L7:=LevelN true s19_T 7
theorem s19g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 6 83 83 1709 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_6 Wp hs=true):s19L7 Wp:=levelStep_fast (nl:=1709) (nx:=s19_x_6) hs s19_cfg s19_l_6 s19_n_6 rfl h
def s19d7_0:=s19s 40 [0x45f0df1fdc1f92b85d,0x517d4b47e1ba3f0dd2,0xa7c917c3bc7f287e4a,0x5d25f8bf487e4a917c,0x7cc122fa6245e09724,0x2fbe245e2490bc4921,0x45f24a8bc49517fa12,0x48be49017c1122f921,0x913c2122f92745f18,0xc122f80245f24c09e1,0x90245f2478be48d17e,0xe24b8bf50917c9342f,0x97445e3012e5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l7_0:s19L7 s19d7_0:=s19g7 (s19h 1529 83 [0x2b08a01fc4c4f80a27,0x20e88795303428c1d1,0x5a7c0c068474414474,0x811c036fdaae84ae97,0x90c090c032bad68f7c,0xe3209452f46bab010e,0x7421752174e1277856,0x5a67a733dc86b7a021,0x8c67ce108e09992897,0x1822680dc2663c266b,0x2fe3a3024f32b0242,0xc1140afaa57f4a5e94,0x718e851ce0ed50e8e8,0xed7115c019003202bd,0x8110c0dd1d376b97a5,0x55c7474748ab84a040,0x6aab8d76ba5d2ae3b5,0xf0301488e81d104907,0x5a100d3d4a6b94bd69,0xa206265fca0a30279b,0xa5e97a7074a3025004,0x66101bf8e8c094e248,0x7930815f54af03a44b,0x31d083a948c1442b98,0x80328032815eb8c18e,0x696e88ae5d2eaa9f6b,0xe844829414a0a10374,0x5ae3a94d71d296b8e8,0xc035d14f53d4a7b5ca,0x9d5141d2955fd22579,0xc7474e01abd04d984b,0xf3e0e8c0f7abdef578,0x5ffe01258138c3ca29,0xfb55d095d2efc1d080,0xbf890c0b13d203086d,0x1210097412c49c0528,0x7122404842c4890407,0x25e908e8c157ae5280,0x4184ca5186632052ba,0x76aab8297a08ba4275,0x48138c0d23ae914b5c,0xfc0ec40c5009460e53,0x100d3d4a6b94bdf80d,0x12004a20657480ca24,0x1025d043123086037f,0xc210b122410044842,0x932e8c176b91005120,0x1946f98c814a11d122,0xa5e822eb239d5308f3,0xd212ba52d71daaae0,0x4820089084204befc1,0x4880289103286af194,0x865900708855f46029,0xce45bff7d8d13d3300,0x4022a1c1e9bc15c0f7,0x11d008057d52bfa52f,0x1d221032f53032ed7a,0x64048601d74a521043,0x4810c032a44dad1c6,0x47ac1c2e7ce301746,0xc94877f913039c0e33,0xe529398c279a41da80,0xc414057d52bc0e9148,0x463a5288196b4c0cb5,0x5ed36b420189e91141,0x394012881899932808,0x47bc602f529080a518,0xc6264d98769e720250,0x616cd20e970357847b,0x74a557f4895f543066,0x7bdef7abd5ef7bde10,0x3088f1815ef7bdeaf5,0x3a6218478988261630,0xc5ef3730817cea0e81,0xd7383aafeabfaafeab,0xb034901c7bc5c7beb,0xc206d3782b4c0a4410,0xb6e929e849c0626114,0x5f49f5868eb7a3a089,0x34b229564562e9fc93,0x31cfd67ea641ac8459,0x9b6c9b396b33b53df,0xbc994b3a70e7d2043a,0x4229a79a8991389bb9,0x1e3fca4cc4cdccfcc7,0x5c8a5257d52bc88a57,0x4ba308101946156b55,0x9822ae320328954657,0xcb5c651892212d510,0x844f4bd00a04bd2944,0x2267f22ad7a94bdef7,0x5189cf32fd9842922b,0x4acca8e6ce610b6a65,0x25d221032ae321490a,0xbdef1a61c4ab908220,0x65915cb284eeefdaa7,0xc213b8cad932955fc9,0xa28e8d4c984ca54e6c,0x42af1942af2247d1fa,0x5cd9b5fc955d15ab09,0xd49994a47ea855e12b,0x3452abc695eafaa578,0x4420655c64af194466,0xc8ba519572104404ba,0xc59168b285f7fdf555,0xc4bef195ca6cc4a2c9,0x77d2bc25189d2bcbdf,0x8abc9b5e73cfe52ddf,0x9e334914b0891578c4,0xd2273ccb77a522af08,0xd2494abd2af578c4ab,0x29440cb5c6528957ab,0xd6a34f488bd00a04bd,0x39610a4faf39345652,0xaf12eb996a313d6652,0x452dda2525b844abd2,0x27e26a174e17a70ba,0x3f955ca0e97c170ba9,0]) (by decide+kernel)
def s19d7_1:=s19s 40 [0x1d8b28fc4147620a3f,0xd48dc6946e34a3f165,0xf243f0012e5f23b178,0xf178598fc2747e5123,0x20178c402fdc805d0c,0xa402fa4805f8088bc6,0x80805f1500beaa017f,0xf8078bf00d17ec402f,0xbf52017e0342f90805,0xe8fd4bc7e3363f80b8,0xa3047e32e3f2bf1fa8,0xf3eb85e4970bc9ae17,0x155c2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l7_1:s19L7 s19d7_1:=s19g7 (s19h 1113 300 [0x97f0908eb0ba108627,0x4328265c493e276840,0xc44313cca194133e69,0xd7a62748904bf80269,0x12389da10d2128a504,0xf1644eb3e5026dc425,0x14a429c214cc8ca09b,0x34ac4e512100f209c7,0x7c4f30a09873c28c4e,0x504e7a624640997146,0xe910ca3139c484a08,0x92204eba627094098f,0xe9627294105cce3a08,0xdf1c37989c65294100,0xa013ce2842d9114a09,0x640997027bd11b190c,0xdf848133e08409f734,0x9df0d67128273c2504,0x24802514e50959e340,0xc071ef97f02511ef81,0x452979ec06fe100bfb,0x4ff887e2779f086909,0x189e664a240a072420,0x92bf050b8005078880,0x28102050f800507880,0x1b8145e05138e7c4e1,0x5278148e2828fc505,0x299cc0a5f0e9814ae,0x8740a7f1029dc40a6f,0x2940189c151eaa0543,0x5282a7c0152e282940,0xe0553827c4e1120a50,0x8055baa40aaf154145,0x678158e6a8d2c0abf0,0x573815be056b8a505,0xf70137080690577929,0x31382c1ccc015fe00a,0x988058b998161e386f,0x99012081e50cf9f073,0x49403b7057ba8244ec,0xedc141e396eb127034,0xe0a9704b7d13058fad,0x294165e05938414f96,0x9815f8c3c48e8166e2,0x54f820050f87e0b7,0xd3c128168e2059f87e,0x85fc0db3200b575502,0x182dc8815fea091230,0x9512080a5004820389,0x8021448619804aad31,0xc237f02bcc80c48c21,0x242108120583982448,0x3def78220052108602,0x2421040387e9122410,0xf36ca5220062488602,0xc0b670db05af9a31b2,0x99cdb609ff136d828b,0x5639b1cedb60a6f02,0x82c3ccd8b3db6c159e,0xf005bb816de20d936d,0x9f8165e05938a500b7,0xd543f2229563644505,0xaa05c78170e2294a1f,0x8172ead46101952855,0x21290ca9c2ad59aa12,0x9440ca0b9f54651892,0xbf0896c254094174e2,0x11544b505d7929fbff,0xa1120ad756a10a0a77,0x90ca9102d1c25ad59a,0x21081902edcee3214,0xff7e34d8902efcee42,0xf89dce13b82f1d55f7,0x33b84a056f8a577053,0x722059b864eeee0b17,0x250d1f1a47ea8a2437,0x12815ce6647c7430fc,0x540bcf04a47d1f187e,0xc3452c3faa188f84a1,0x17aefbc650fc6502e1,0x205efbef21010840c8,0x5fb817de2205f38a3,0x940aef337de50befaa,0xefbfef197dff78c3f0,0x3778a6efa87e128171,0x48c3f0891dde0a8767,0x20b4f0a6efbbc61fa4,0x2530fc6ef4a425de31,0x2ffd5194a261fc3f49,0xa4180e221d46510328,0x1fa4482a3d9cd44b51,0x8987f5a82d5c25ad46,0xcf891845d2c8847120,0x42883624181e089193,0xc173c209f00c20813b,0x326e1339f38c0307c0,0x2246119ab0843331e1,0x61382246490ab0adf,0x5034a12804593e0d89,0x239f12b088f5842795,0x896cf8365030bc1123,0x6261241d10f1370444,0x938c9e55403086088,0x48c82156108e842fe3,0xa507c4ac1b120c3704,0x8dfc6127193c4dc070,0x8919042ac21131290,0x1b28187e]) (by decide+kernel)
def s19d7_2:=s19s 40 [0xe12e17c65c2f82b85f,0x7805c2fdc604f09709,0x9216c68c7e887e9911,0x2d9178fc27c7e907e9,0xc5b0498be613178c26,0xe8be31317d3202d824,0x9813c22627844c5f4c,0xa262fa6345f0098be9,0x18485e3088b699717e,0xf3008be615178c3e2f,0xf0811f980812f98505,0x80832f98185f305aa5,0x60213cc042f9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l7_2:s19L7 s19d7_2:=s19g7 (s19h 1330 392 [0xefb2024048604840c2,0x95d297a00902681250,0x5051812881852e882,0x28025381224467ce25,0x328bd1051207488871,0x7c78c304484a181a10,0x80691d2449c034104,0x86181a469485a90baa,0x10e38881c458e30478,0x5634c3840e3d41d186,0xa7a7075295297daa52,0x9181a25650112864a4,0x320d197a9890e8e028,0x367124251914484a3a,0x291c7450e410a90874,0x710128a728526395c7,0x3500c2182218c84702,0x84cd718cf9c21440f3,0xa01843044f01b84cc7,0xf3e5004402c2781e66,0x626e103849c49e52c0,0xc24896420610ca3f81,0xd89e8448fe10bfcc48,0x3e0ea40c0684091620,0x2e9086843484a297b1,0xf465d1fc237969282c,0x4a0689eac2d95da052,0x71d2856e32785a8262,0x720a5e8cba10ba909c,0x442048601f99e9ccf,0xe4302caefb01093a71,0xe88495d297a0110c20,0xa0d1f204e9c60095d2,0xeac1daaed7ae45d074,0x7f00c2282a10885daa,0xa20a1017460aa300e8,0x51821328192905a620,0xc33fce59f81d22d1ca,0x5051806522196b8828,0x688489105280627a44,0x610343017a3052840d,0xf8c47c78034cc28206,0x5141d2959fc4a18059,0x3033faa67e34cfd9fd,0x7262184229ac0c23a,0x67fdaa67f5490169bc,0x1e50a95daeac1d67fd,0x920594500d0a40aa48,0x8c867f9136dd3f910e,0x30901594a28967f9c2,0x6263a0ccc646a6241a,0x94539452d10f03d8e4,0x40282946420a108650,0x12ad59fc8ba949ca2f,0xe466650903594a085,0xeefe7fce4a50a4c72e,0x167e91234312cc3abb,0x9fa52cfe88cda5204b,0x50ca31212929194cfd,0xf394a4657401944142,0x61290259c48d56ab42,0x4a04eb08691a67f446,0x2b722785a81e1660e9,0x9ccf5227a1096153a4,0xbb50ab6622dc654fc4,0x80113d089e842f4a08,0x42285cfd0adc88a7c4,0x8473e27a5495d489e8,0x4a07192e9915b91570,0x88ea58299e94bd080,0x21b7099efbe9740e7a,0x1dc8099e94a3a40814,0xad7a39e9c042080904,0x9942b7195bdb842099,0xa52838471220643294,0xdb95abe9100b120667,0x902273302436e40110,0x7a2ca51098949cc169,0x74796ed7196b80324e,0x3d1cd7032f40c8fa5b,0x21b71a479e914b5c77,0x10edfb90912c3ac834,0xb123c881942022294a,0xe630b2662dca5ae10a,0x8c291996b911c98ca8,0xa0a500a5d1c6903a5a,0x844e712f465e97a027,0xe940428c74881428db,0x30528021420ea40c48,0x24655bd5749f094b12,0x69ee4b84c8c9f1e4e,0x23ca52207903392b30,0x29193f1f9cc7e72c31,0xa02b4c40db815d1da0,0xd314b098693c53a693,0xfee49f27fb9c93e395,0x3395b3ea524fd727c9,0x29f1c0f33c806e6966,0x72c96cf53dca535c61,7]) (by decide+kernel)
def s19d7_3:=s19s 40 [0xc002f9815b2f98604f,0xe28e3f3078b660016c,0x981f8a48fd30fd47c7,0xe544570e5445f8c31f,0xc244578488be1ca370,0x22799da227c21bc21f,0x4888bc91116f40bf42,0x609117d5222f3e445e,0x7c6222fa0445b0488b,0x2784444f0888be89d1,0x45f4468be01117d130,0x17cf85217d12e2fd44,0x478fc23d2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l7_3:s19L7 s19d7_3:=s19g7 (s19h 1333 515 [0x4c844bcab71f95d399,0x844a7c80993f3ca098,0x69ee404c8c2ca8891c,0x392802242011c9f27c,0x19942db36828164b12,0xd3226730d6b6992c2e,0xb452c394acdb223f35,0x339f38942645ad33d6,0x5773b85e894a058ca9,0x4989842a2997ad6f46,0x4f8922297a1132384,0x42946b084312459fe1,0x5699ced1323a44a29d,0x855d32b299137994f8,0xb9c22607089313280,0x49d394298939908501,0xc2370998f1890855c6,0x84a011441b3323844f,0x57e703caa8261140d2,0x8e881927383a1076a0,0x8608f8f1837371828,0x5b8cbb9cf4267a5d68,0x2240426c96109215e1,0xfa625102cf89399f1c,0x6a7c06e1331e1329ff,0x44ff9b5bd29c2281e6,0x8820121812840d9c8,0x994ff01c4a20d9978,0x3500c21822783a133d,0x9c11747433389040f3,0xa01b0f23ce3b9cf587,0xe8e7a332a39460214,0xd99780882012080882,0x67a1339dc702c4ca20,0x1e66a01843044f0742,0x11012804401488a508,0xeb40253e8e91571940,0xced1dce6b81d2815c0,0xcb75267a522eb46522,0xb54c820e9479ea59a3,0x8e8e8e915709408748,0x73d099c1cb471dce6b,0x4cf4c611cd210a20ee,0x6a01843044f01b8e4e,0xc6114d8623c79881e6,0x350110c0c2780dccec,0x70455c99ba0a5040f3,0x436266e8f219ba3a33,0xf12261109966028162,0x8cc2113eb121942019,0x720a5e9c2ea4211909,0x2402510578338c5ccf,0x23a1b47e012ec4103b,0x1de567ce309a4ce10d,0x52f465d08412108228,0xec4820e53e88d95da0,0x3cfe78e4bcd44c05f3,0xa5e8024096008563e7,0x7420099e974424cf4,0x2a87a82ba406e6b271,0x5dce7ab07739ed7ae5,0x842e1249b598fc09c6,0x31da8c03cac0108a07,0xe6d2607380508244fa,0x69017403536027780c,0xc0e9111994a5263062,0xd032d71051867f3967,0x1494682882229440cb,0x3300896f36b4614a0,0xe3035a3052805004a1,0x9b798161c840cc31d2,0x380742cf8c47c78c29,0x9fce4a0e94acfb4a19,0x8ae5033f9cb3e3967d,0x6244d862e4d6037371,0x610209d41d015cdccc,0xd67facff73967c7272,0x5998f1cf4667b9eac1,0xfe6313a69099282650,0x90f290550c553c0c66,0x6b73e7168c2d79b6d8,0xd64a679cb3d9e397d3,0x1ad413126b5210683f,0xa33236e4876e8e47a6,0x2829421619b5a3cb5,0x6275a8975291c8c6f4,0x164d9c844bf9b5a50b,0x31cbc391f990ca3240,0x3335e777dde3453229,0x112f669c8448b3e112,0xc9598d2728ff5d0b3e,0x2652919967d9f4a59f,0x505294a197b9194624,0x6942d89d6a3a28de80,0x1d200b28b3e112fa6d,0xb7221a472cfe4b4ca5,0x2218289127dd6080c2,0x44f680ca3202210bf8,0xf0d2ace24042010841,0xa7ab09a559c4b4217,0xfefbf4b22181200640,0x2200806e8e9bb5c65a,0x57052d70455d224110,0x1a475d2296b8ed5]) (by decide+kernel)
def s19d7_4:=s19s 40 [0xbe09217c2c47e1ae3f,0xfa40832f8c485f48a0,0x5f48c09e11213c2242,0x6c0242d80485f482b6,0x51f9768fe3147e90f1,0xba3e2baa1fbe54571c,0x4f8bef8517829df17,0xe31f15c63e2fbe405f,0x3c23e27847c5f7ce8a,0x2fbe3c5f00f8bef981,0x5fe808bef9a17c83e,0x3027f4084f1f11ff45,0x4d47fd0015fa]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l7_4:s19L7 s19d7_4:=s19g7 (s19h 1341 637 [0x84db2d6242174480c2,0xc2b6cb485b95d0891f,0x19012812909bc2c099,0xa113d089e97a45d889,0x214e4430274e30a627,0x5d2520fdf6423c7213,0x8295d297a01426f165,0x1d00a10c7be4305dae,0x42065da012ba52821,0x812103ac1eb5122f3,0xa19f465ed46146ba01,0xf0e52e7ce2500ccc02,0x291c65a13195c559c4,0x3052f4bd4f414481d2,0x123a4423a01428c74a,0x60a51071210097a903,0x5330eba5c6514a014,0xf1f551f54c11234866,0x3a1034d4a735634347,0xf92ab35174348e9290,0x1a5d23f47fdaae8fd1,0xa9927674211cd7cc61,0x8aac439eb1428199a5,0x523f289b7300d75d00,0x4e0e2a8acfa94a3fed,0x5ca429732bb494d709,0xf4a74d63123293ce84,0x232ba014a18ed0c2c4,0xe24201a43168fd1f8d,0x64a26db62429103420,0xca51ce3219fe32cf9c,0x90c2f5a309d458e8fc,0x494cbcc88dcc741d98,0xa6670a928a92852c39,0x5eac2baabe89cf9c4a,0x1134384496996bd768,0x4ad9a42189a84b1244,0x4af01ca91f225d95c4,0x806242099f12014a01,0x7a11202175e7c27890,0xa51025ceb0ab3e24e6,0x685d7358576d791223,0x533ec4f4227a5045d,0x5841054a281655c28c,0xb846feb12b0a115908,0xa32bc1b2ba11232289,0x7c4e718784d02c2b83,0x4e15e35c1119292802,0x38dd2822ebcf89e917,0xbd182f46038916289,0xbd03df390454388228,0x1120e077d8c1e6b280,0x2ae10100d54dd297a0,0x9484111488601914a3,0x9ad0048434a48075d2,0x882944094602e8c012,0x9c02840f120a04a9d3,0xd10912074894708909,0x273c813a718069e94b,0xe25d1ce03ed6f074a0,0x10bd4a7ab07529ed7a,0x5280a5280614a0a851,0x72103308148c034ac0,0x8908c311f1e0044e,0x18dd22602c30112024,0x8e8c011929664a420,0x80e4c03b310866d03,0xd64a440b040822ce06,0xe245c4f59bab00dbad,0x89184a4a01891a581,0xf94adb7212ca51a560,0x2085212e7f84219467,0x28968ca1a30aff2c69,0x8729199399698e82f3,0x821464349144910a4,0xb5431225d008110ca2,0xb4890845777757f297,0x525322f31a46432c00,0x47d1fd7f661891d18e,0xbfeb166942c3299929,0xa87154cc31212830c4,0x10448c98250d8a259,0xc6dd66289e8041122c,0x85efeb293f7fdf222,0xae10998742966b1c69,0x46174ba3ec0190f632,0xcbbdd574117414ae97,0x400ca91403a03a32e8,0x1081210cc02576b508,0x4011004400e8018430,0x3291fa528667002100,0x52271d9874cc733f6a,0xe879fb9c76abac3ce3,0x42cda631801a080e30,0x5804621c656aa47b8d,0x9f12c3284742374237,0x80a9402520e1123ac,0x94a3842d1cbad6f47f,0x3e10cf95d1ce129070,0xd879c65a3900844e67,0xb2b3e77945339ca41]) (by decide+kernel)
def s19d7_5:=s19s 40 [0x28fe31c7ef87e20e3f,0xc264761323f1451d8a,0xbe0bd17d57a2b8938b,0x13c27a278cf45741e8,0x3fdca8be70ea8bfe98,0x9d51783447e2163fdc,0xa505f04a8be2951782,0x1517d504197c62a2fa,0x15b2faa604f08a89e1,0x468ae01515c02a2faa,0xf9c58fce247f1923f5,0x1814e5f0414e5f8cb1,0x1863f0014e5f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l7_5:s19L7 s19d7_5:=s19g7 (s19h 1357 749 [0x8f099ce4f33f448342,0xcb47084133b4237099,0xc0b3239d66507c8f38,0x703448c14a504c4894,0x710423a70671fc0f13,0x9d608f8f18373700a6,0xcbe10464a5879c60cf,0xce021748042e842099,0xc94ce9325339ccf723,0xe7045d1d0cce24103c,0x1806c3c8f38ee73d61,0x128738ca014a048022,0x9c0e9015c0eb4071fa,0x998e6718ed575879fb,0x5080630d2cc733b30e,0x3f738e8e8d3d1ce250,0x464a5879c7529eb0f,0xc747466e13394a0a10,0x9894e1b8f38e8cdc79,0x2019f284c2c0e53054,0x990c06a7d18ae300c8,0xf703cf1f6426466019,0x30fb008bb480bd0147,0x218e90c77d84040355,0x61e814a2336b448e02,0xb46012101282344042,0x519f058e4671074206,0x64a596064a5abdaf4a,0x3733b3780dc23758a0,0x7180b4c051b4727318,0x20e263c53d0891b2c0,0x274727318373ca4131,0x10a715820708695836,0x1044ac237f04430112,0x8295d60328ca10529,0x46fe23558e80384021,0x52910a52146ab38968,0x15c655c480190032ba,0xdd1d3765fe78594a3,0x455c2502940084010,0xb5c76ba35dae0a5ed7,0xe842e9cf843484ae94,0x133d499ee7a52f4042,0xce10a664a324ff6597,0x6d28650308091798c2,0xbb5d297a32e97c2939,0x119a50d93f1332ba12,0xea4f89ce32b9471874,0x8410b528e30c8e3242,0x2ff214e44827d19571,0xae928081c4b8712353,0x1d762479ac214b0b2,0x1822af55d052ba52f4,0xae94a08474028431d2,0xa010924c1081975804,0xe30a44010820021003,0xa29a39945394a30274,0xacbb5489104a652f32,0x1d2291ce24fc594b30,0x8c4bf9460bd4f41448,0xbd603123a4423a0142,0x931329d99544c1440c,0x429e80510112014018,0xb04a5330299875d619,0x342c250c68faa8faa1,0x4a18c129987436195,0xc38aba66ed5748c328,0x2e90ce8cc5d2b9b998,0x26a586614c307274a4,0x252832c300baa70d62,0x551398dbb54c34c058,0x89e5e4aeb3570cc6fc,0x2ca5b35d31d274f92,0x180941123a4dca9b56,0x8163186574029431da,0x4118250011825081a2,0x9378b68c974db6c487,0x8c4a1989269890cff1,0x731628432f5a30a6e5,0xc3e0e5290991998e83,0x24be6708a514ab2852,0xbab0a6f5f4a4ff4a96,0x9476655ebaca621610,0xc2f5a156514a12a870,0xca9d17129a4d214650,0x94f112b29e039543d7,0x249f1352866eb004f8,0xe246644dc224042e84,0xea67c48caed08694f3,0x942c21a56c489b8448,0x1a183651c61d2cf894,0x4301caefb034105508,0x8c15d1052ba52f4029,0x512044484840948814,0xb672dd105180e9110e,0x48d24250b0d0b5536d,0x1d08384a1a5a567ce3,0xf0945394296611e8c7,0xb8cb5eb8cab890031e,0xb2c042008863de30de,0x8abbdef78cddc4c4a5,0x452f45ef186e065ae0,0x3def789b8bde26f5]) (by decide+kernel)
def s19d7_6:=s19s 40 [0x2f8b68fc4647e1ce3f,0x65f1828be29417c10a,0xf820df2f80145f1410,0x707c701178e0fce022,0x1f021c5e1c3f0438be,0x1741202f8219b2f8e,0x5f2c3f0458be807e09,0xfc1142f820af2ffc04,0x74107897c107597ca0,0x2f82745f1808bed811,0x45f04c09e10113c202,0x68bf60117c0022d800,0x23c5f04]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l7_6:s19L7 s19d7_6:=s19g7 (s19h 2008 691 [0x36fe0841b77242ef42,0xcdc371e294370e0108,0x99194372e5992a4c8,0xd8b92167226e132337,0x59f28650dcf8610120,0x1bb714a1baf0c8374e,0x86cdc90ad28a32866e,0xf9e7c48c8373e12812,0x38c1bcf14378e220dd,0x706f7c30a6306f5c29,0x9c88362e0df78641be,0x6ddc241b5706d3c42,0x8a506efddf641ba709,0xe00a5744837fe0dfb,0xee0a50fdc381e29438,0x1c1f10c57b890705d5,0xe128384e2941038430,0xead42106d7c0860183,0xd03e44010809420378,0x9b8386e194385ea8c2,0xbc50dc38a1b670050d,0xe24379e2973e71286e,0xc0070fc441c071c4f4,0x3029660e2392c0a246,0x1c57110385180e278a,0xb714371e2840361890,0x6db1214b06610f121b,0xc670c838be68c836de,0xa51ce245121286e7c1,0xde01c0704a7890deb8,0x852cc1c4710705c038,0x1dc050c4b0d1448d88,0xfbbec470b8e5606107,0xe478390e1ef9c80e3,0x94e0e4f8392e008860,0xe5faa8396e0e5783,0x8390e01ccf0731c208,0xf5890737c1cd700e47,0x2d5312435610adeddc,0x39c1014a0c27882b8e,0x113a0b1d073bc5287,0xcff00249c6839ee044,0x77396083a0e095df61,0x214aabe89d338843b,0x2709394a0e87822464,0x9be0e3b839ae1259f1,0x9c1d1f0745c36eafc3,0x74fc1d37143a5e2874,0xf83aae1d0753c1d470,0xdedc486dc883ace0ea,0xebfadc3aeeb70eb7a,0x3b2e2b70ec7aa83b0e,0x283b4e20ecf8b54c88,0x71076fc41db7076bc1,0x2c3baeaa0ee78741dc,0xde75b910777d6e446e,0xf55077dc1def5b94a1,0x489d3322605656e1df,0xa0f0b88a50f0783c0e,0xbec27104100c840d23,0x80f13bdc0f3c00f0fb,0x8dc1e2f00e6f839ae1,0xb5b8319883a565007,0x220dfb85e2f019a70,0x3cae0f2783c8e0f1f8,0x6f082003cceaa0f2f8,0x41442702530079dc1e,0x3737188f8f180f3f8,0x1016bf0861310742da,0xd3006ffc045e20335e,0xa83d2e0941e8f107a1,0x3bbe0e6f839ae0f4fa,0xc03d4e00e958c0c4ac,0xc03d7e1780f5b807ab,0xc1edf07b5c1ecf07b1,0xf7f83dee0f778407b9,0xf8f83e2e0f8783e0e0,0x18bc3e6e0f9783e4e0,0xdae0fa7800fa383e7e,0x1f5f00fab800f6f83,0xfbb85e2f0fb783ece,0x7e5c1f8f07e1c1f7f0,0xbc5e1faf07e9c1f9f0,0x7f1c2f1787efc1fb70,0x807f3c173583a16100,0xf07f9c03fbe1780feb,0x1ff700f738071dc1fe,0xc5e200f0801c03ffe0,0x5e10138403e020170b,0x8e178bc407e101b840,0x22102b85e2f1027840,0xfb2110670a64203bbe,0x41e37078bc92840bee,0x52840de29440ce006,0xbbec8142103fa840ee,0xa107b9c1ed724a1043,0x394c8825cd68823c20,0x8829d94e9dad104f85,0x7cf0822728420af04c,0x7e6b4416e4e9ee107b,0xd3ac27991063826441,0xe2779f28419e122890,0x20e70837c41e66bfc9,0x738392e2107b841de0,0x7783c7e0e8f83a2e0e,0xe89a18b103383dee0f,0x170843c2107083fc3d,0x37084bc21270847c21,0x8823c20b77be73ee21,0x12f76214776213f36d,0xf378857c21570853c2,0x3620b7085bcd8859c6,0x863c2187085fc2177,0x35e10d388433e02197,0xcf0871c21bf010db84,0xd115a5ab6db7356421,0x777d8573cbe7be673a,0x70701c6f3786b7c19b,0x7087bc21e70877c21d,0x81c21570853cdfe21f,0xfec22170cdec220f08,0xbcdf7d8ffb6208f37d,0xb6223f1bcde2237088,0xf378895c224f77dcff,0x7dd9bcde22670897c6,0x7bfc1e47143a4e2872,0x2efb19e685aca1f070,0x3ec428eec427ead5ad,0xb6ac94b0881dd884dc,0xf877d889ddd889bd56,0x114bbb11478450e113,0xed7ffb2efb4fda7efb,0x57887bce7dfb1153bb,0xedff7ff622b70efb11,0xbe116bbb11678458ee,0x3845cef7ec79e3ec45,0xf8783c9e2874bc50e5,0xb56b734d0a5943e2e0,0xc94b08bddd88bbc3ee,0x1df6230708bfd56b6a,0x18b885dddf8043d822,0x7defdfe212f275ff21,0xe1197bdc464e1e788c,0xe0e9f83a6e0e778395,0xb103783e4e0f8f83ca,0xbbb8825c20bf659a12,0xef7621570853c212f3,0xd2f9788cdc22f77622,0xf3b882fc23473b88cf,0xf08d9c235f08d5c234,0x708e1c237f08ddc236,0x808e7c239708e3c231,0xbf011db88475e211d3,0xddc479e11e386ee423,0x3c9c47be211ebbbedd,0x4bd847ceb7e2157085,0xc23f74be5f1f1e23ef,0x62dddddcc59b9b88ff,0x5d72e9ee99ccb44169,0x4be5e1ae7066fddf61,0xcee20973b884dc1c0f,0x3b8905ddf6240f0901,0x890bd2f978909c241f,0x244777d890fc24373b,0x24574be5e244f08f5c,0x1bddcbe5e24670917c,0x4247f7b8123bbdc809,0xe5f0753c1d475072dc,0xc93421741f3707cbc1,0x8f0921dee133efefcf,0x9cfbfb8925ddf7ee24,0x9e2337330857c8fa3f,0xfb9fee8fe728f8fb8f,0x10f7e7fbf3c494e124,0xefbf71e78e7f3c2641,0x3aaea0e5fbdfdc495e,0x3e8e0f9f83cce0eaf8,0x677dff7e738e683ae8,0xfde3cf1fb88cfccc21,0xdc497edffe7fbfdf9c,0x9fe107d3c32e7fbf3f,0xd6885bc24cf10931c2,0xa33f3224d734c88d1c,0xff707d5c03bce0eb78,0x75bf1ffeff182040a1,0x827c47fe43de7ce227,0x234f0e7113787fc538,0xff7db252c240f0901c,0x49c211f54849ce2af7,0x8827c9d3fbe73ee008,0xff093dc24ef0a7ec53,0xc7d8220250f0941c24,0x3f76ffbfc7d88f3cef,0xf845aeefb128b8bbed,0x143aee28f7ce47b116,0x309dcb5943ffe0faf8,0x120bbb11ab8276035a,0x47c34fdf61a29d9296,0xe0ebfa877d8949dd89,0x10214200707d9c03bd,0x132339e3f7e7f3c4,0x8ce78fb8907ccc222f,0xbfb894bc45f9fcf1fb,0x53777dfb8923c24877,0x253f0e7f3c69f234e2,0xf9fefefcfe7fb8951c,0x761c1d0f073dc07bf3,0x770803c1f6f001df70,0xac60f70254f04d1620,0xe19c700b7782d98072,0xefefcfe7c78955defe,0x446e10bb869c414e4f,0x4e11af9845fe6113f8,0xb8959c255f7b8f3c48,0xee257f7b895dc256f7,0x8f0c4e20a70d38961d,0x96bd7fe259f0965c25,0xa8059cf4f339e25b70,0xb83eee003bfe0ec7a,0x143390069dca58aa10,0x287088fc217f081d0a,0xe242f08d9c91183922,0xd912e384b7e189f234,0xed78a9fc4baec8973,0x100f83efe0f4383c0e,0x593db3391687ac8102,0xf79f3a7b7f3ffdfe32,0x8dbc39c451e9ff08d8,0x1dfed9cb090fc24370,0xc4db6210f34420e4ed,0x47c24ef3620c71082b,0xfb9177d896fc258f09,0x25e717625df765ef9c,0x97fd4fd3e25f7097bc,0xedb8a1d070731d9c8,0x103f83f0e0f3783c1e,0xe02607256b6db72565,0x8577c261f0130b84c1,0xbc19d70673dd85bddd,0x7082bc1c1753f4f86b,0x74e26270861d5fe20c,0x14bbb10c39b6fbef3e,0x6124f846fe11bb87b1,0x79b6c430e6dffa7e9f,0x736d898fc263727131,0xf36252777d893fc24f,0x625c753f4f8965c253,0xe26472ff897bc25e73,0xb1d3e26570993d4fd3,0xeb5484202707e3c10b,0xbaa732266710997c3e,0x977dde72259f022113,0x378bbec79efb5ff190,0xed3a71f626770efb13,0x8b1dd8a7efbb7fdfe3,0x7d89a1c267f7622cf0,0xbf133f89a3defd8f3c,0x2101783f2e0f478a1d,0x38704eeb5196c9a1cb,0x49ae2ab672c2447762,0xf625cf5fff62507548,0x269f09a5c10b3df65d,0x3f9e39133f849df804,0x6e0fcf82109a9d9cf,0xf5c528893ceeee5084,0x25e767225af3ba4c88,0xf3d91097bc]) (by decide+kernel)
def s19d7_7:=s19s 40 [0xe09a17c8022f823c5b,0x3e0db1f825c5fa808b,0x2f91f8f88fc7e1b6,0x8bc8dc5e47ed8d17db,0x5fa8d8be2d22f27b1b,0x87e37e3f3391fb65c,0x55017cbcd017c2247e,0x31017d4202e84a8fc2,0xc2202784405f40e8be,0xf80405b0080be81813,0x5fa880be79016d01a2,0xac7e2023f1df1fa05c,0xc78bc2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l7_7:s19L7 s19d7_7:=s19g7 (s19h 1478 1237 [0x73393e8ddcbb5c0902,0x591282bee73dce6073,0xd5911ccb43168c2d22,0x2b395df70f2c9dddfe,0x6873ce5a34fc4c7d95,0x4f3949365377efb733,0x516732c25779cf5dd0,0xb3122b088fa4e7b4a3,0x247d1f1991fb84cd29,0x3b31cf7dfb8e7dd1f2,0x879e0103fe842f7199,0x6bace9594aae45dec8,0xbd59b3128bfbfef084,0xb84ca09e7dfef2991f,0xd0b4356949965e7fcf,0x79021462f30594d659,0xa94f47deefbbf39f7e,0x84c588d592ab1f74a7,0x39bbc7dc273eaceb4f,0xba5efcff7f7e8f7bbf,0xf71ef3efefcf81cccc,0xf40eeb8fbae3ec1101,0xb3dee3dd7efbe977d,0x70acf35a30b2a62b28,0x613bad739a5d79daca,0xb9cd47cf1fbde9f7e6,0x30647be7fbf7df3fde,0x80184b02ca00880185,0x404820795502ca008,0x7739e84cf4bb71384a,0xc151230960989584f0,0xa5ecc4e51210861e54,0x2201c64839c21a4264,0x5fe733d1b46362411b,0xe39e8e738b7ad1c8db,0x4cf45a12a034210e59,0x995488a3281c8bb969,0x1cb0e4a2de9c69cadb,0x880220088012080729,0x8ad22ced49f138ca00,0xf2dd49901da4483b48,0x5020241075a3cd7668,0xe73d09941ca07b89c2,0x100f2b1394a082e67e,0x4cd238f33139330294,0x1cdde32923ae1ea86c,0x38f2948f2cc93272ef,0xa3948e5872cd9c98e8,0x8cc9423425474dce45,0xa39a9475c38d0b7ad6,0x523961c945a638c68e,0x39f17c203bb86591b,0x13d089196c4a758430,0x1140b2802200614c1b,0x7a4b50d64403ca582e,0xd8204430112bf5c160,0xd858fbb7fdfe20e577,0xf9bc4e434e739e5f2c,0xd611ce7aff977dae9a,0x84cc784c9cab08442a,0xb667b9776b4fffe11b,0x75a928e658b4e17610,0x10db9e86b7ade954a1,0xc2104cf72d499aff69,0xac9ba942d1228da7a2,0x42aff6e73d6f435a79,0x742136d81dfc932368,0xd6329a45252c883488,0xccc5b5b6edff5b223d,0xb5bee735dbeb5b5db6,0xd3996b49ad222b48b3,0x779a72268f3d668f2d,0x40a5013e52c4e49fe1,0xcff594a59f3f0e47fe,0xfe39ff8a73f576fc7f,0x81064a598771ec71c,0xebc0af512a9feb6b46,0xeb8a76844e7faf5f9c,0xad2b5a6dadad26b7b5,0x2deb5a442d4ed04409,0x94a2d14ed0528d7e72,0xa9d3b5a30c94b68ed6,0xc7c79ca6b7ad68d3b5,0x23afd1d9b229f2cc3c,0x725ee50f5f1f9cc7e7,0x4672113e72075add7f,0xf27a7406bf39d784cf,0xd7c7e63fbafd781cc2,0x3533d3c8d3a12b4faf,0x6723050a04265e6d96,0xfbafaf9ee75e3a1428,0x73dcd7489d0e5a7eeb,0x31ca47234ff293cccf,0x130843cf72313f4a31,0xc4a6b485a1099cdadb,0xdb687ac912586b5165,0x91694c8db941da5264,0xf343d6892c8a452229,0x872cd69488ad22aeda,0xb1641ad1d26db03c39,0xbcdb6dadb7d194d229,0xce5c7f1db2536b4b4c,0x3168f3d6e73d126d07,0xfed6ac980de8684279,0x42d085d842ee5a5335,0x46e68769999552535a,0xf4a2892ffbc24e32c8,0xeed6989ec2aff190bb,0x2948ccfb84a39991f2,0x27391ebcfcca5cb30f,0x99d7ebfa35f9bbda5,0xf5fdc94d78b4264c7,0x3285bd6b4267a03465,0x3afcd4743af149c6f6,0xa24612c0f0b3064a37,0x20a23df025303ca982,0x85841552da0603423a,0xa3076aba12ba5df81f,0x5a81572c6cab05d00a,0xf13b6ab97f2fc3f8b1,0x74437fd4ba55b7fd29,0x7fd41fb5ad76a8e5fb,0x9b841597f2febcbf9,0xc4f022d9856cb1b6ac,0xeb374e1bc]) (by decide+kernel)
def s19d7_8:=s19s 40 [0xea0d17ec282f80505f,0x7d4342f90505f5078b,0xf181de5f50b8bf5141,0x30364be2ea3f175185,0x30b17c60cb97c3647e,0x4497c48c7e24630be,0x306dcbee07e31c17c6,0x4184f0830be3087cbe,0x30ae00617c630278,0xe40617c61e2f8c3457,0x3e0bd1fd4185f18d0b,0xce1f8c58f862c7e17a,0x14a3b0a51fce1d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l7_8:s19L7 s19d7_8:=s19g7 (s19h 1679 1333 [0xf3fe36f3e718df489b,0xf3639db6f2cf34dbb7,0xf99b167b6d8a7dc29e,0x1b22aa17afac810150,0x22ad46d90db15179a1,0xf8546e2ad481fce41f,0x6714c654aa30b39151,0x886a432a4351933542,0x2d6adff5a8ad479ad4,0x1a815a8a91c5502b5,0xd441f8eadd4549ead4,0xa35ec6bd22a8a95c0f,0x13354535a8a7fd5a94,0x6a9bb966b5219521a9,0xc83f07e396c485dc21,0x95dd7fc9dc610a97d9,0x442a2765dc26453be2,0xf8cace6a24eeee42ee,0x40e6647f28f883e901,0xe72111f294307c2645,0x9ad41fce51f47c868f,0x2e7fde40f8cc8a8dc3,0x9bc442a6754643f784,0xe66fbcbef3942a770a,0xbc87ef22107c264541,0xb77e41f099151fbeff,0x777a523bbfdc6efe94,0x7c203f150b8a5bbd98,0x2efc8dde0f83f20430,0x7c1f07e42a7f103e3,0x307c550ea9407c6b9,0xbbc6a2a8f1104a8221,0x441f148caf635e94b5,0x851191a83f07eb5c8d,0xf8151c0553e02a9700,0x8a5180554ea864a43b,0x558e155f8556e1557,0xe1050055ae4a4559e0,0x5194554ea81573855b,0x80cacecb296e15896b,0x2af72ca8d235221577,0x1c3480254e25157f8a,0x167685a84078f028ac,0x9d3cca158782246402,0xc0562e103288895712,0x4e602778d40d440ac7,0x20d3d600acbd508056,0xd1c35159faa2b370d4,0x20a60a8ad3c52a948a,0x11f1e309c09440ad5c,0x3f2b3834e59c06e6e3,0x2b6f0ad9c528ad7db0,0x1d5940128d22b77252,0x440ae1c515bf8b0e2e,0xc442b8f0ca2b2f5522,0xba724573e051200ae5,0xaefc0576e15d78a0a2,0x9b855de15578a2bc70,0x579e8b173aac571e15,0x15f3857be15eb88ffc,0x4a58b75970b15f7ab5,0xaf3c2bff0afdd5efb6,0xf16039b6cfa59f6ba8,0x582e6fbedb16078de6,0x556e16178584e160f8,0xbf70eb3a2cb5a82ad4,0x756adfe3522a8affc2,0x4587ea9ffc4ae722c3,0x252c338d538ea2c475,0x5010b3842271633e13,0xda10b15c9322c4f647,0x15e7814a2664a324e9,0xc6f0b19c2c5f5bf1ff,0x1fccba6be62c7756a2,0xafc2c8f30b21c2778b,0xd6c56b9cd642b3f10a,0x2c9f0b25d522a8af3c,0xbb8b2bd9c8b29ceeee,0xb31c2cbf0b2dceed6,0x8ff84a956a0a502ccf,0x9ae6a89de35ce3515a,0xace4b15cbab5156385,0x9f0b25d5a9f4b3ed63,0xc92b2fcbe2cdf56a2c,0x2167b80d459dea8b39,0xbcf515152d40b3fc55,0xf52d4aa2b6fcfa59f6,0xfcbf1f1e2d074bed54,0x1e5c6e6e2d170b43d2,0x702f4d5f0cbeb575a8,0xbb4b7e175acf2baa17,0x7545168aadb15cbf2f,0xe2d270b47c12a9a69e,0x69f85a6ea8b4bd2fcb,0xf16ab85a9e16a3ab51,0x97e5f16b385abe97e5,0x5a4568e48ab3c50515,0x985ade6089663bda71,0xc2c070d85afe6616bb,0xddf778b37c2ca70b0d,0xb0b61c77b5de318677,0x16c786a1120a502c77,0x2d35a8ab5c3185b2e6,0x61d4595ea8b03c2d38,0x98ef6616cf86544ef1,0xf1b1de77882828a141,0xb47d9c9e6b08c30e,0xe616d39938d861de2c,0x1185afe66cf9c585b5,0x3bd985b6e0779de34e,0x573e00561ea80118ef,0x34a5840c05b7e1d9ac,0xdf1f56637e1980a9d6,0x27aa792c582e08c779,0x34e2d2755ccc596e16,0xcc2dcf30b71cc779de,0xc031c4e2ddf330b75c,0xdff0b7dccc2def0b79,0x901290161de9e61de2,0x83e1a4252129090812,0xd2f5722cbf66a78ac5,0xa45c1e1703804b44e2,0xaf8808ee170f85c2e4,0xd979f3cf0b12828215,0xf4ed4f6fe7fc7fca57,0xa42c571567fc5b223f,0xf6ce59b6c5a7e169ba,0x5815f39a2bdf27681f,0xc0e16f39b099d24c9a,0x333b252d9c5c4e2945,0xceafabe2e2f330b89c,0x5d38569e21583855be,0xb8ddd62db6c0f3e21,0x8558b93c05c8e171f8,0x2aea65dbebd217a4af,0x3873b60b57d5f76575,0x598e4f1a69c5cae161,0x16238587e16139b6c8,0xc3859de167388598e2,0x36d8b09c2d9f0d5f16,0xd6db62e6f0b99c2e5f,0xdb7368e6966d932b26,0x3b62e0f2beaf8b7bc2,0x4385cfe57d5f173b87,0x3e174b95f57c5d1e17,0xeaf67ce2ea70299c5d,0xe199c5d6e099c67ce2,0x2d6a07a714b529455c,0xaa2c2f1c4dbcb2f08b,0x9d4985b0d2d5216678,0x5985c2e4a45bee6aa2,0x9c53be23ff2052864a,0x8ffedf8ff9deb1774e,0x6f0b19c2ec70a7175f,0x7985d6ece2e2714a2c,0xfc5dbe6176b84ef176,0xf58e79dd62515b3895,0x77716a785a8ea8954e,0xe771ce8664badb3967,0xecc39c5c4e170f85bf,0xda6f5941410adbc5af,0xc5b391773b39a8c63b,0x877a3e8f8b55c44772,0x9dec8f8d85dde0360,0x13bd985d1e61743863,0xfc36177baa36052816,0xb2522f0f00c2f070bb,0x4048f330bc5ccd9f38,0xc4476ac5a6e590addc,0x78b0cef1b7dff78b57,0xf1b0ba7cc2e971dedf,0x59d9c9d8b989663bce,0x6246c11212ef48778b,0xa45c5e64a592d778d8,0x52ac1b12014b302464,0xa4482840f137064480,0xac278023252c3cf713,0x30f2a60a89184b04c4,0x1b0e879e627289084,0x9d6240294029402946,0xc733b30d2cc733bcf8,0xee2748905080630d2c,0xe67389da10464a5879,0x842799399f22759f28,0x6589ca24201e479c53,3]) (by decide+kernel)
def s19d7_9:=s19s 40 [0x1fc668fcf747e1822f,0x8e89e1fa3f3231f8c,0xfa348fc03a2bba604f,0x5ac5fd87e7263f1771,0x197c20cf17c004197c,0xea04197c20da17c804,0x87e1e63f1b31f8968f,0x7843c5f0010bfb07fc,0x98427841b327896842,0x613c3fc213c2722787,0x1a27d8084f00109e13,0xf00c09e105e10f13c2,0xd3027d8604]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l7_9:s19L7 s19d7_9:=s19g7 (s19h 1692 245 [0x1c371e7989d2241420,0x3bc218af3489b85d19,0xcc1b285e3e08979493,0x2c48c14a506c48052,0x28284052805280f133,0xff2adbf1ff2891e705,0xf39c4e70ef10dff523,0x70ef1e7175bb3944f9,0x8479e08425171cf84,0x39f3c4c8bc9d91e701,0x1998f099371ca4ce73,0x14a1a52817978adb7d,0x6fc5e6e589694a0daf,0xf845ae6db10f39adb7,0x9f9879db14639ad116,0x4b31cce3617a392917,0x5e3e48c94b30ccecc3,0xfc2c2f270b2758c058,0x2718c12909080a30bc,0xc2f4f3274e36089d63,0x8e14e4529fe25a6246,0x5c94e9c69089fa245e,0x38badc133914a348bd,0x1cf9199c8738bd7d9f,0x6dc50d6817b38adb7d,0x6d6db17b78625a5283,0x28cf35a25270947cdb,0x908c2f572522f4f336,0xc2581e1660664a4592,0xbddc20a60795305448,0xf340c052225fc09440,0xa2f7f7c01a1f04014a,0x8be5c948be3c2f8714,0x10be7c43f13bcf8434,0x2fa701332512106792,0x1c2fbf002fb70bebc4,0x7000f970c042fcf0bf,0xf7ef7e0344eefb014b,0x3eedf8bf5cd138715c,0xbdfb0bf7c220708f7c,0x7fb85fded89d85fce1,0xc601e180385ffeefb1,0xdefc603e180b9efdef,0x5f803e9c04dc20edef,0x38e1bcc4e1a2f3300a,0xc5efe226c605e66181,0xbb7f3fe36c419e68c6,0xfee17f79b6c5f3e26d,0x66c59edb62eb7676c5,0x8d868dd9c4a0a0604e,0xf14adb6518d8c0dcd0,0x30c0fc39d9296ce303,0x1cee23d70bbc3fc3fb,0x823b82940bb93b9088,0xc607e294609e771823,0xce6182f871f8c15cd9,0xee2437717c3889dc60,0x97777ceee30070bffc,0xee508ee528c0bccee3,0xe71837998738c0fcee,0x47f39188f8be3c448f,0xfb323e300f1123ecc3,0xc311f66c7e5051b0f1,0x77de51871f9c61c7ec,0xb2523fbc14a206c307,0xc45f7b30c1fccd9f38,0xcdf78c05c443f78be5,0xfc6df7b30fde2c3c7e,0x603ece6ef18966c7f8,0x9448d8626ef16498fc,0x64a592cc3bbd290977,0xd05c7f8fca32460de6,0x4dc224640214794f95,0x4c010b52866eb12d28,0xbf184780b08184380d,0xc0d3003ebc7009b9cf,0xf0cf8436094cc30974,0x6616d380428f084252,0x3236184fb6644dcb97,0xe817ce44dc26466e1,0x2bc5c5860fc79030a7,0xce03f185f8616e1b0c,0x69982cbe0945cbf44d,0x672248f0921c6e20fc,0x372e5d985b5e2e28d7,0xff3966186381f83f1,0x22c348637107e33708,0x3d4621618579878fc5,0x484bbc906df925cbf5,0xe28df17129b9871f94,0xcf363fc7e7185afe62,0x2184b89630e3f18c30,0x8db2cccf67b550a450,0xb0c2bc30df0d861ae6,0xcf3367ce2c30c70b10,0x53f018738088bccc30,0x22c119ec2db70a39c2,0xcf678b64630c678b67,0x3c8c3bcc72986cf18c,0x3f391b0e461ee032cc,0xc609916694368fce6,0x8c3c8d872c3322547,0x542c0c6f08e8660337,0x21b883890983803efd,0x8f2e31070437187f8,0x30b6fc2a84a9e023e8,0x188ba81faea1887a83,0xd2ba86c311f2429bea,0x979a037082998624e0,0x313f0161031370818,0xf7ff7e7003f1c7030c,0xc629e6618a38e0386f,0xc83f5d90328b97e8cd,0xc371d33059bc315750,0x821b8c57c6e6e315f0,0x7bb3912b384abe18b3,0x71c0bc7e4663cb9714,0x5dd96618b7858bb30b,0xf02e3187646c317f0c,0x633e0a6f8b8c65c318,0x82e0fc1f9b8c57c6e0,0x786c31a717168f2e0b,0x37187f8dcdc636e18d,0xfcf0373c0c77172fd1,0xf33059dc14e704c3c0,0x10dc62be137107e1a5,0xb895dc256f09b8c6fc,0xb30b73c5c520e147f8,0xb5e8d8639e6618e38b,0x730189098b920dd726,0x2918f39863be08c31d,0x12bf86c50dc637e08c,0xa3c230b75d5a8a43d5,0xf30c7dc11863de6011,0x36190798640e08c31f,0xe1602d1e31834ae160,0xc310714618c3858634,0xfde06ef818fe2e5fa2,0x66c7e31829de098f81,0x148b8b8961cb1862ce,0xc118642e08c2ddf317,0x6439b6fac31470c49,0xc8dc322f0c89c0643e,0xfee06f3827ee191f80,0x9fe0a7b8264e07ff81,0xe0d33982e7e60b3f82,0xc93c3247330b3c34d,0xc316f330c69c325733,0xc85ccc31ef330c71cc,0xc326736d888dc325f0,0xcd8965c258f36d8c9b,0xb7bc2de73629270a47,0x9fc32770b362f4f330,0x32770b0ca3cc32870c,0x601182556bd1b0c9fc,0x9c8967d71872329704,0x30ca3cc0230ca7c32b,0xcabc32a71c6194386,0xe118657e08c32b701b,0x51bffd98658e1602c6,0xa4265e4837bc9ad7a,0x97ab7feb18521a770b,0x2c32d724616fbab514,0x9ccc28202ec8cb7d43,0xb232ff0cbdc32ef0cb,0x7ff64dcdc660e618c3,0x3b858662e198786ee2,0xd618a7a9bffc64fe19,0xc1507550401c34eeef,0x18e79b39661d3305a1,0x293767225b7096bc36,0x9fc32773bb30b7fcee,0x3e08066ec32d70b0c,0x718f0ac3998032dc02,0x678ca1ccdffe7139c3,0x663ea6dbefc67fff8c,0x3429aa48e80cc9d540,0x33736d888fc332f525,0x8971c25bf36d8ccfc3,0x22e0f0b81cd8a4fd9c,0x7322909914b62f5725,0x264668e0891fcf94c,0x42c669e2891c8c4e72,0x9af822466aea896786,0x2259e948cd9c290291,0x52245c2ead73912e7b,78]) (by decide+kernel)
def s19d7_10:=s19s 40 [0x7e67a3f46b1f9e604f,0xb65f5291f8f08fce54,0xf0013e5f15b3c5f002,0x26cbe16a3f0b5005,0xb17c006b97c26c7e,0xf643f00c8be12600be,0xc01e2b803c5f001c65,0xc00b397c009497cf0f,0xf90005b2000bf60015,0x3fa800be01a16c0342,0xcd1f8da8fc7747e5a6,0xf8928f84947e19a3e0,0xb42f003f0a11]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l7_10:s19L7 s19d7_10:=s19g7 (s19h 1563 1645 [0x7f28ecce663c73d099,0xb68ba94cf099ee45dc,0x33024665dd292ad63c,0x303ca982a24612c131,0x5ac091efe81611d035,0xcdd98061be40b083ce,0x67a43f13bcf8436094,0x460aa02a809991b75a,0xb8dabb44e1299850ce,0x586fdcb357a89d273e,0x13a460948484041180,0x8dd6b89e2310b28ec5,0xd03f46dd68c6e8722a,0xd9f38b20ea3b358e4c,0x46ea85228249b310ec,0xf3d61e46d928d9c8b3,0x3e3f39661c8bb8e840,0xaa5d318c83e59650da,0xdb6082f35a2c3c8477,0x4b8109e6ce5848617a,0xb4206e694a1a3ad206,0x5e2d585b84b1d1d222,0xd57488a53f37f32596,0x76902dbc5555c8a52e,0x271d7d6b7a450a7098,0x1ad14c5994c25b645d,0x24acf9c22423465494,0x85d08490ad0816ee19,0x7fb7a26be545984480,0xb4659c5a50bd6db6e,0x4f3bacd167b5a1147,0x5b4ad6f5a441a016fe,0x62c35bdce96d26b7e8,0x5d1b554e44da632dae,0x3e7004aa0a6b7a11b5,0x7c78c27f8329c3010b,0xfaca0fb57101b9b8c4,0xd6db121a474368fc19,0x507c52ec4b2219fe5,0xc642541da30810ae1d,0x14ce994cc593a4baf5,0x2ed7ae4082f04a29ca,0xa2c207e81f07273333,0xeabe8b6d6e8cbec17f,0xb672d0aae165f4f459,0xcdab6e625b6635f5ad,0xb713a532c168cad725,0xfbeeb9bcdfd9557def,0x5b484dad04fc9fd731,0x7a8adbd6935bd6f7fc,0x6d08dbc2b6846e476b,0xcbf5ad9a96368db36d,0x58b7a36d7f8db9c5a5,0xcf67b5bd66b738b5b6,0x5b9ff6f489a023f35a,0x6e71690b6bfc5a56b4,0xaa39a5a6d6a89b672d,0xb6dcdeb6ce0bd516d0,0xa6fadad7916d7957d6,0xffa36c59df9b5a6f2d,0x974369fb5bd08da7f4,0xd95b6fe745ceab1d26,0xcb695adb64dced26b6,0x36d8217cdd1d3f66d2,0xf58549cd6837dc0c9f,0xba7f4ff505ebcb6b7d,0x5ad6db5b47ae905e46,0x516552db6b5345a6ab,0xf46d6e4ce9fd3fc732,0x226db4fe9ff5b4fe9f,0xb5596cb6edfcff8b7d,0xcd8b3db6d755aecb6c,0xaa78208e3f30b263a,0x8c6e476846f5d5f92b,0x731eb5ae5cbf5dfb5a,0xce46dd6db085cff9fd,0xed6ce6b585dce59ecf,0x32d579f39f0b28016e,0xb42199cf9ca646d9dd,0xad3f31f84cf1e4a67e,0x384cee984cc00b281d,0x21488b2177684b339f,0x5ffe846e1331e1339c,0x8e64596676cf23ce32,0xccfaa14af9d3b99749,0xae472733134136eb6c,0x452367b31e2b64d6fb,0x9ecfc8c61b3f391b0e,0xd6db6e913333d9e119,0xbd9b30d9e3c8d9e513,0xfc2e876b50cea852d6,0x8b3c582359ecc792da,0x984f84cf67846b3046,0x267a10a065948ed6a0,0xe564cf4ba39c2678cc,0x5b672c8f939a3f3d2e,0x633d98f45afcbce606,0x22c3967b3c6c532119,0xd4086736722c732c13,0x1c628d349d3f9d02e1,0xac72f339345361678d,0x459233ce31e8b66e8d,0xdb084c367dc628cfce,0x5bca167e7ce2c113d6,0xb5fd64503afef6b67b,0x722d1991608dcb31e8,0x7a318524591b0b3d98,0x171e204378a3671b0a,0xd4930942c296b60cc8,0x1267b3ce31e8b6d1da,0xae6259ecf18c367846,0x334b7f5777959ddf3d,0x32919e29664096c94b,0x11929c8d86246c1121,0x14171230a6066099f2,0xba240613ca980e24e1,0x8c8e26610221d312d0,0x854887662465769844,0x9ed6d1210ab5044788,0x6b661e598e67151927,0x19e73da6c3ce35194f,0x3864361e466771f3b6,0x4bb712d08174e12045,0xb13da611232a896840,0x11644fface242174bb,0x86676c53aaef361e76,0x1a2479ca144a601b0e,0x701c4ee8b68500a558,0xa77458e71282840f13,0x79cf85e70cf2c3fcb1,0xc94b0f38c334a7b4d8,0xad4115e29454a51d08,0xdff5e24267e2837fc5,0xfd6399dbfea4e62c56,0xae785b347c7f4526e6,0x9b0ccec3aeae72eb3b,0x8c94b0cced92694f8,0x641a4433fc9b6c116e,0x76fe7fc250e7129114,0x400b8056db74a2dadb,0x79b0f39f4bcedd7f91,0xc8cce719e443ce367f,0x714175e2822fcd19f9,0xb5bfeb48909a38a0e0,0xdba3371e76196d0add,0x2c37199]) (by decide+kernel)
def s19d7_11:=s19s 32 [0xbf19e3f28b1f9e3457,0xc4f983f9878be38e78,0x1e2de617e63c4f1513,0x2123fa878bed0f16c8,0x3f0c91f9968fc3e47e,0x8b1b8748fe3447e50e,0x4c7e8da3fd437d43f0,0xe1ee3f46f1f95a8fe3,0x23f1531fc6a8fce5c7,0x2b47e5f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19l7_11:s19L7 s19d7_11:=s19g7 (s19h 945 1732 [0x7342ce332f33f4b3e7,0xea98fe50079c532369,0xa7cb0ad0811ae191cc,0x4cc22465512d08090d,0xa509401859f3d41b2b,0x613caa80610c0c2381,0xd4e1cb62525addc9dd,0xab2217758436af0e46,0x2958958425ff21bb9d,0xb39a9cc8dadd97777,0x971e47184ee24eeee1,0xb16b086d8e1c8dafc3,0x494b2967b58425ff27,0xc64f62c26724f236cf,0xbb39ec79c732f16762,0x811be22036df1101b6,0xc96108177e77770473,0x9dddc649ddf9caefbf,0xea117262c7ddbf1b73,0xdbfc3937371b7b86dd,0x6ee3277ec370747c78,0x32cbb5bbf7da6eb4e1,0xdb8f23bbd69e738a65,0x779c8dc3c132369777,0x9e1086d7e121b539a1,0xb58c9eb5f42371cb3d,0xa56646e2ec974b4a4e,0x646d8e121b579a12cc,0xc265ea5f4281c8a3c6,0x9e64b95b31d4b1e724,0xe2b4940bc71023bc11,0xf866ebcac89f059337,0x71e4b85b31d2b61b8,0xf951f9c8b44c8d899a,0x71934619938d9c8b0c,0xf09a30dc9d9285a616,0xf5df7784a08c3938c,0x285862722c11233237,0x658b75b3252d97a56b,0xbcf0c9a30a4794a46,0x48084372f042689684,0x39998167c4b4c89b84,0xc553406eb323737016,0x8b34cb2ca799582250,0xe7594f949ce646e7ec,0x8dea67a3c8c3747d98,0x28dda324cb3672ccd2,0x50241c3266f9938c3f,0x8caa25a10121ba3abe,0x29802146524489b844,0xe52c1b28a06942c00c,0x21e22037571101ba79,0x10817befbfef048b81,0x7dff78ce79ca66fc56,0x76f0dd9c363956375f,0x8e45fde3219cf186e3,0x27133571e78c37fbd9,0x7dcfe789b8f3c66e37,0xf8e86670840be71024,0x1e70cdc79d7b5913f,0x7100f3866e3338079c,0x8c18817de20493826,0x1ceb609411bf25b042,0x8e55b2f4b227a56023,0xccf98c719e362e1611,0x2fdc4092f1c609908,0x39986efe494cc37771,0x678cdd795913d0b1bc,0x3c10a321fc48e46304,0x4c1d13d2866e0210de,0x300fc4e7d891bcb80d,0x712379f0a4852c3f13,0xef65d777bcab1f894f,0xe10d226ef1210dca26,0x2466e0210de9c112d3,0xb0debc290d3e252652,0x785e72f22fe273ec48,0x190c48cde6244dc225,0x8090dedc913308128e,0xb1284dc22465512d0,0xc48c14a507448d4c01,0xa5152940defcf13302,0x9ab8a0e0f16b504a78,0xbe78aaf02c6f8e7890,0xef186e7338df5d521,0x86e3ce356557577d61,0x4ce2778cdc79c4ef1,0x8437df042779673e1,0x9d2673e749919b8f38,0x28255c13384c943729,0x8e834a5037e714180e,0x9a1af02c6fde489aa2,0xcbb8b775606ffe1bfb,0xecf19b8f3aecb65179,0xf0dc26748cf699d9]) (by decide+kernel)
def s19_d_7:=(((s19d7_0 ++ (s19d7_1 ++ s19d7_2)) ++ (s19d7_3 ++ (s19d7_4 ++ s19d7_5))) ++ ((s19d7_6 ++ (s19d7_7 ++ s19d7_8)) ++ (s19d7_9 ++ (s19d7_10 ++ s19d7_11))))
theorem s19_l_7:s19L7 s19_d_7:=(LevelN_append (LevelN_append (LevelN_append s19l7_0 (LevelN_append s19l7_1 s19l7_2)) (LevelN_append s19l7_3 (LevelN_append s19l7_4 s19l7_5))) (LevelN_append (LevelN_append s19l7_6 (LevelN_append s19l7_7 s19l7_8)) (LevelN_append s19l7_9 (LevelN_append s19l7_10 s19l7_11))))
def s19_x_7:=toC16 s19_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19_n_7:472=s19_d_7.length:=by decide+kernel
def s19_d_8:=s19s 34 [0xf707f007e12e3f243f,0x87e907e887e607e987,0x29c7ea87fe87fd07ef,0xfd00fdb0fc10fc50fc,0x18fdd0fc40fc60fd40,0x5b1fb0178417841f84,0xf3c3f343fb03f003f1,0x5c3fa83f683f203]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19_l_8:LevelN true s19_T 8 s19_d_8:=levelStep_fast (nl:=472) (nx:=s19_x_7) (s19h 1962 83 [0x8cf5c76b8ed715c0a7,0xa7e837e8def3715f3,0xbdef15c5715c570afc,0x3af7bdf5c747474577,0xebdef7d77bdefed7ae,0x4f474893fbe3139898,0x9eb8d3d71a7afd13a4,0xc7c78d3f4dc69fb9c6,0x7ea74e3484a297a9d3,0x4fd14f9c53f453f462,0x4fd089fa6e34f1f1e3,0x7efdffdf8e8e8ae2b8,0xfbfaff7ff7fdaf5e62,0x74748a4d5f814fdfbf,0xe0dcba339671d2e8e9,0x4e56629d5f83711e51,0xd045d1d744bd1d12e8,0x3484a297a3b555c14b,0xd15cba1384e09fc570,0xe51e23c8dc74b38ce5,0xe4efe2b9109889d306,0xb8e8e8e91570940828,0x6e7daae84ae97476aa,0x583e8e44ca6ce71265,0x75d12f4a03929974ba,0xf53f554c93976b9174,0xd7e1d14cabe73dae52,0x7a59cb9cba51e7a452,0xefe0693728fcc791be,0x3a5665d09c271cfe3a,0xfb93715ebe71dcfdae,0x632cc0e9bf731e23e3,0x40ba2b921993bf814e,0xe735c7474748ab8eba,0x6c265dce7a133d2e8e,0xc699574e49fb5a646e,0xf46e5d2e72ce5e9209,0xbf9120b24566f51e51,0x994993599489954994,0xf55dae52d722e9c493,0xbf81ce348eba452d7a,0xfbf8e9694c742709c0,0x6e58f11e53715cbd2,0xa8a6224ca31cc413eb,0x3a2b8a7a08728e7e94,0x5ca5e8ea535c74a5ae,0x8422156456ac69ea53,0xe9174759fc7199f872,0x9dbb55d64e133f4267,0xb9cce3ae84cfd099fb,0xd1ce9c73f479e3c739,0xf1f1e533d71e7ae3cf,0x3f479ca505083a6e3c,0xa53d61e7ee71d1d1a7,0x8b590e708c94b0f38e,0x6e65d27132ae9c93f4,0x7947d1b9119aa997a5,0xd64afe462acc659bd4,0x9d54ca59532d932222,0x94b5c8ab8d76b3d0e3,0xe3484ae94b5ebd576b,0x4dfa26fd1374e26e31,0x341009bf44df389bf4,0x55d37191e426297130,0x1299bb1f1e3370cdd1,0x44dfa26e9c4dc63c6c,0xb137e89be7137e89bf,0xd312be994216bf91b8,0xfa52d722ec7c784372,0x63c4dea8a5ec7c78cd,0x7af5eb93ff63e3c4dc,0x5962b4e9cea5976bed,0xf3df3e13249650aca2,0xcf2b3493613813993b,0x3f73f6b8a7ed7e1f9f,0x7ea74e6fd1f3cdfb5f,0xf9f5d3f53f53a7a1ec,0xebf3f9fdaf5eba7ef3,0x844fd4fd19041de7f3,0x13939a74e12810ea7e,0xd74e9c267a5d4e727b,0xf8f1a7e9b8d3f738d3,0x5974b9fcbb9cf53a78,0xeb90a7ea79a89f48e1,0x6f98f28fc9b957ce59,0x71644672c893a745d6,0xac9ad984abb32f3322,0x5d3f739ae9fa9eb8d3,0x4fd14fdce7a3cf4ba5,0xfd14f9c53929844fd1,0x9eb083a6e34f1f1e34,0x7e0fc6198fb304e2c1,0xdaf5d627f1c6279730,0x8bfd707e0feb83f07f,0xe2d3a74d1681afb5eb,0x9654acb959b2b3ad67,0x827ba7ea79f392ab25,0xdaf227d1cf626779df,0x37e8cef37e8a7ae967,0xba74e39c53a49a78f3,0x7f6be7cf5d3f4ef3be,0x2828419cef3beb9de7,0x4e34f53f4227ea7e8c,0x9fa9fa1339c4e3338c,0xa6e733b3252dd4fd08,0x8e7e8e74e9e3e3c69f,0xe333f473f473f73e7e,0x852ca9d3aa6b371cf1,0x31a479cb4594a6c2ca,0xf5b3a7099d3bb9a7bd,0x38464a5879fb9dba94,0xe9fa29fa313f453f45,0x74dc69e3e3c69e474,0x955e7ce0d05840161,0x4627ceb13ff9e3fc7e,0x3fc7f5f1fe3faf9f3f,0xac2b3737e9bf44df3e,0x732d065a30b4a969d3,0x3c4dc9b5b3184b3596,0x26fd137e89bc789b8e,0x3cc9a7df314fd137ce,0xd66ea7191e29d994cd,0x737371c78cdc71e26f,0x5a3cbb7f4e9d6759bd,0xcbf5990b3716762d0c,0xdfa6fd3718f285657a,0xd84d3d39a7ed3e9bf4,0x723fa323ebd74e6669,0x28b49969c2d3a75bd6,0x7598eb3416722cf45a,0xb49a7af34fea654acb,0xf453f453d7ae9cecd3,0x7e8a7ce29fa29fa313,0x660762c238b0824713,0x7eb374de62719b962b,0xa84b5656b3ad7959c3,0xb4d967eafb5eba7abe,0xb3c961fe822d225a46,0xcb75970bce6baf39c0,0xf4985f4a65b3d9e57a,0xc81591cb23d69fb5d3,0xcf9e44e4cf14f5cf64,0xcd9ecf353453593653,0x7e8d9e6f5eb8e7c1ca,0x67b3eba0ea38e7ee73,0x4237f263979c6cfed7,0x91134b1d74267e8428,0xca79b27099fa133ee9,0x39ec7199e07cec8a79,0xf5c6678f1ce6e7338f,0xfdcf9fa39d38e7ae3c,0x2b2ebe9b8f3c7c794c,0xe712a3ab2a9eb2aeeb,0xffcc955942b1a4d058,0x9a52b66c3cf7279d3f,0xcf58b252d9fa133b28,0xb2e9276b2e97bf9145,0x333531cf5d3927e91c,0xb98f28f8fee4dc9c73,0x511624bfac99f5f4df,0x9584acf9d025a28b22,0x7c93fb321d644542ca,0x3613ce5acdfce4cf3e,0x7b9cf038e73933b353,0x54c0ae9a15e7ce6b8e,0x41963a3737ee7a6e6f,0xdcdfb94e33718f1a66,0x74d9b4cc825e7256ac,0xdfa26f9c4dc2478cde,0x7191ec3e598eccf4c4,0x389bf44dfa33718f13,0xe337ee719b8c7f44dd,0x3561098a59354b137a,0xb7cf3fc88b3584a664,0x219a29c7c78cdea4d9,0xf8f13718f086f63933,0x4b4ac8b4b12b4b52b8,0x49b9bf4dfa6e6e94a6,0x2556542cb459b8c78c,0x199b9bf4dd389b912b,0xfd1378f8f19bd69b37,0x848ff1d992ccdcdfa6,0xfa39c21b8f3c7c789b,0xe7e8e7e8e74e39fa39,0xcac92cad92cdc267e8,0x5eb2ed69129dacab6a,0x3e3c66e3ce482c9c59,0x6e1338c78cdc79e]) s19_cfg s19_l_7 s19_n_7 rfl (by decide+kernel)
def s19_x_8:=toC16 s19_d_8
set_option maxHeartbeats 0 in
theorem s19_n_8:34=s19_d_8.length:=rfl
def s19_d_9:=s19s 1 [31]
set_option maxHeartbeats 0 in
theorem s19_l_9:LevelN true s19_T 9 s19_d_9:=levelStep_fast (nl:=34) (nx:=s19_x_8) (s19h 27 83 [0xebc7c7f6bd7af5ebd7,0xdaf5ebc7c7f6bd7af5,0x1d8f8faf1f1f]) s19_cfg s19_l_8 s19_n_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 10 := lowSearch s19_B s19_l_9 (by decide +kernel)

def s20_T:Nat:=0x8088a0008088a0
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s20_B s8_B s8_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[5,7,11,15,23],[0,1,2,3,4,6,8,9,10,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[32,0x80,0x800,0x8000,0x800000]
def s20_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 1 0x7ffffff 5 27 0x8000000 (ofL [0x40000008000001,0x1000000200000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s20s:=Packed.states g_in5 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_6:=s20s 1 [31]
set_option maxHeartbeats 0 in
theorem s20_l_6:LevelN true s20_T 6 s20_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s20h 4 1 [0x77bc1]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T:Nat:=0x3cec3cec3cec3cec
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s21_B s13_B s13_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s21_B s14_B s14_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s21_B s17_B s17_L (by decide+kernel)
theorem s21_s_3:SliceProp true s21_R s21_T (0x5500550055005500,3,[1,2],false):=mkSlice (w:=8) s21_B s0_B s0_L (by decide+kernel)
def s21_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5500550055005500,3,[1,2],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
 · exact s21_s_3
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s21_QM:List Nat:=[1,2,16,0x100,0x200,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65540,3)) else (bif bt v 2 then (2,3) else (1,3))) else (bif bt v 1 then (65538,2) else (0,2)))
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_5:=s21s 1 [15]
set_option maxHeartbeats 0 in
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s21h 14 4 [0x4420ec8054a1d]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T:Nat:=0xa8a8a808a8a8a808
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,3,7),(3,5,13),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false):=mkSlice (w:=1) s22_B s11_B s11_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[3,11,13,15,19,21,23,27,29,31],[0,1,2,4,5,6,7,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[8,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def s22_QM:List Nat:=[1,2,4,16,32,64,0x80,0x100,0x200,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 1 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (_:Nat):Nat×Nat:=(65541,65541)
def s22s:=Packed.states g_in5 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_4:=s22s 1 [31]
set_option maxHeartbeats 0 in
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s22h 1 1 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T:Nat:=0xe888e888e888e888
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s23_B s4_B s4_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[3,7,11,13,14,15],[0,1,2,4,5,6,8,9,10,12])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[8,0x80,0x800,0x2000,0x4000,0x8000]
def s23_QM:List Nat:=[1,2,4,16,32,64,0x100,0x200,0x400,0x1000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s23h 2 1 [1]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T:Nat:=0x88a088a088a088a
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,4,[2,3,1],true):=mkSlice (w:=1) s24_B s6_B s6_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[2,3,1],true)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[1,3,7,11],[0,2,4,5,6,8,9,10,12,13,14,15])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,8,0x80,0x800]
def s24_QM:List Nat:=[1,4,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_4:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s24h 2 1 [65]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T:Nat:=0x88a088a088a088a0
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
def s25_Z:List SliceD:=[]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=fun _ h=>by cases h
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide+kernel)
def s25_PM:List Nat:=[32,0x80,0x800,0x8000]
def s25_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (_:Nat):Nat×Nat:=(65536,65536)
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 0 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T:Nat:=0x8a808a808a808a8
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
def s26_Z:List SliceD:=[]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=fun _ h=>by cases h
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide)) (by decide+kernel)
def s26_PM:List Nat:=[8,32,0x80,0x800]
def s26_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (_:Nat):Nat×Nat:=(65536,65536)
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [15]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 0 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T:Nat:=0xaea0aea0aea0aea
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
def s27_Z:List SliceD:=[]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=fun _ h=>by cases h
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide+kernel)
def s27_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s27_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (_:Nat):Nat×Nat:=(65536,65536)
def s27s:=Packed.states g_in4 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [15]
set_option maxHeartbeats 0 in
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 0 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def stop_T:Nat:=0x74c060c0fd00a800
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,8,24),(5,6,38)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xa0a0000000000000,3,[1,3],false):=mkSlice (w:=53) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x8080000080800000,3,[3,5],false):=mkSlice (w:=23) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,6,[4,5,3,0],false):=mkSlice (w:=6) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x5500550000000000,4,[1,2,4],false):=mkSlice (w:=40) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0x8888000088880000,4,[2,3,5],false):=mkSlice (w:=19) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xf00000000000,3,[0,1],false):=mkSlice (w:=44) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xf0f0f0f000000000,6,[4,1,3,0],false):=mkSlice (w:=36) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xc0000000c000,3,[0,5],false):=mkSlice (w:=14) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0x5555000055550000,6,[3,1,2,5],false):=mkSlice (w:=16) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0xf000f00,3,[1,4,0],false):=mkSlice (w:=8) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xa0a000000000,3,[1,3],false):=mkSlice (w:=37) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xff00ff0000000000,7,[2,4,1,0],false):=mkSlice (w:=40) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0x5555555500000000,5,[1,2,3,4],false):=mkSlice (w:=32) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0x808000008080,3,[3,5],false):=mkSlice (w:=7) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,7,[2,3,1,5],false):=mkSlice (w:=17) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xf000f000f000f00,6,[1,4,0,5],false):=mkSlice (w:=8) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0x5555000000000000,4,[1,2,3],false):=mkSlice (w:=48) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0x5500550055005500,6,[4,1,2,5],false):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0xc0c00000c0c0,4,[5,0,3],false):=mkSlice (w:=6) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0x33003300,3,[2,4,0],false):=mkSlice (w:=8) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[3,1,4,0,5],false):=mkSlice (w:=0) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0x33333333,4,[3,2,4,0],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xcc000000cc00,4,[2,0,5],false):=mkSlice (w:=10) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0x3300330033003300,4,[2,4,0,5],false):=mkSlice (w:=8) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xcccccccc00000000,4,[2,4,3,0],false):=mkSlice (w:=34) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xcccc000000000000,3,[2,3,0],false):=mkSlice (w:=50) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0x888800008888,4,[2,3,5],false):=mkSlice (w:=3) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xf0f0f0f,4,[3,1,4,0],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xaaaa0000aaaa,7,[2,3,1,5],false):=mkSlice (w:=1) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xff00ff00,4,[4,0,1,2],false):=mkSlice (w:=8) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xff000000ff00,7,[2,0,1,5],false):=mkSlice (w:=8) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xc000c000c000c00,3,[4,0,5],false):=mkSlice (w:=10) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xf0f000000000,4,[1,0,3],false):=mkSlice (w:=36) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xaaaa00000000,4,[2,1,3],false):=mkSlice (w:=33) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xffffffff,5,[3,4,0,1,2],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xffff0000ffff0000,10,[2,3,1,5,0],false):=mkSlice (w:=16) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xffff000000000000,6,[2,1,3,0],false):=mkSlice (w:=48) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,10,[2,4,1,0,5],false):=mkSlice (w:=8) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xf0f00000f0f0000,5,[3,1,0,5],false):=mkSlice (w:=16) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[3,4,0,5],false):=mkSlice (w:=2) stop_B s26_B s26_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xa0a0000000000000,3,[1,3],false),(0x8080000080800000,3,[3,5],false),(0xc0c0c0c0c0c0c0c0,6,[4,5,3,0],false),(0x5500550000000000,4,[1,2,4],false),(0x8888000088880000,4,[2,3,5],false),(0xf00000000000,3,[0,1],false),(0xf0f0f0f000000000,6,[4,1,3,0],false),(0xc0000000c000,3,[0,5],false),(0x5555000055550000,6,[3,1,2,5],false),(0xf000f00,3,[1,4,0],false),(0xa0a000000000,3,[1,3],false),(0xff00ff0000000000,7,[2,4,1,0],false),(0x5555555500000000,5,[1,2,3,4],false),(0x808000008080,3,[3,5],false),(0xaaaa0000aaaa0000,7,[2,3,1,5],false),(0xf000f000f000f00,6,[1,4,0,5],false),(0x5555000000000000,4,[1,2,3],false),(0x5500550055005500,6,[4,1,2,5],false),(0xc0c00000c0c0,4,[5,0,3],false),(0x33003300,3,[2,4,0],false),(0xf0f0f0f0f0f0f0f,7,[3,1,4,0,5],false),(0x33333333,4,[3,2,4,0],false),(0xcc000000cc00,4,[2,0,5],false),(0x3300330033003300,4,[2,4,0,5],false),(0xcccccccc00000000,4,[2,4,3,0],false),(0xcccc000000000000,3,[2,3,0],false),(0x888800008888,4,[2,3,5],false),(0xf0f0f0f,4,[3,1,4,0],false),(0xaaaa0000aaaa,7,[2,3,1,5],false),(0xff00ff00,4,[4,0,1,2],false),(0xff000000ff00,7,[2,0,1,5],false),(0xc000c000c000c00,3,[4,0,5],false),(0xf0f000000000,4,[1,0,3],false),(0xaaaa00000000,4,[2,1,3],false),(0xffffffff,5,[3,4,0,1,2],false),(0xffff0000ffff0000,10,[2,3,1,5,0],false),(0xffff000000000000,6,[2,1,3,0],false),(0xff00ff00ff00ff00,10,[2,4,1,0,5],false),(0xf0f00000f0f0000,5,[3,1,0,5],false),(0xc0c0c0c0c0c0c0c,4,[3,4,0,5],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[(0,2,3)]),(15,[]),(16,[]),(17,[]),(14,[]),(18,[]),(19,[]),(11,[(2,1,3)]),(20,[]),(21,[]),(11,[(2,0,2)]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[(0,2,3)]),(29,[]),(11,[(2,2,3)]),(30,[(0,2,3)]),(28,[]),(11,[(0,0,2)]),(11,[(1,2,3)]),(30,[]),(15,[(2,1,2)]),(20,[(2,2,3)]),(31,[]),(17,[(3,1,2)]),(32,[]),(33,[]),(11,[(2,0,3)]),(14,[(2,2,3)]),(34,[]),(17,[(3,1,2),(3,4,3)]),(35,[(2,0,2),(3,5,3)]),(17,[(0,1,2)]),(15,[(2,2,3)]),(15,[(0,0,2)]),(36,[]),(35,[(0,2,3),(0,5,0)]),(17,[(1,1,2)]),(8,[(3,1,2),(3,4,3)]),(17,[(2,1,2)]),(37,[(0,2,4),(0,2,3)]),(37,[(3,2,0),(3,5,4),(0,3,6)]),(37,[(0,3,4),(3,2,0),(3,6,4)]),(37,[(0,2,4),(3,2,3)]),(37,[(0,2,4),(3,0,2)]),(37,[(3,2,3),(3,5,4)]),(37,[(0,2,4),(1,0,2)]),(37,[(0,2,4),(2,5,0)]),(37,[(0,2,3),(3,2,4)]),(38,[]),(35,[(0,2,3),(0,2,4)]),(35,[(0,2,3),(3,2,4)]),(37,[(0,2,4),(1,5,0)]),(37,[(3,3,1),(3,2,0),(3,6,4)]),(15,[(2,0,2)]),(37,[(2,0,2),(3,5,4)]),(35,[(3,2,4),(3,5,3)]),(35,[(0,2,3),(3,5,0)]),(37,[(0,2,4),(0,5,3)]),(37,[(3,2,0),(3,5,4),(2,3,6)]),(35,[(2,0,2),(1,5,3)]),(37,[(1,3,0),(3,2,5),(3,6,4)]),(35,[(0,2,3),(1,0,2)]),(35,[(3,0,2),(0,2,3)]),(37,[(2,3,0),(0,2,4),(1,5,6)]),(37,[(0,0,2),(0,3,4)]),(37,[(1,3,0),(0,2,4),(3,6,5)]),(37,[(0,2,4),(0,5,0)]),(35,[(0,2,3),(0,5,4)]),(37,[(0,2,4),(3,5,3)]),(37,[(0,2,4),(0,0,3)]),(37,[(0,0,4),(0,2,3)]),(37,[(0,0,2),(0,2,4)]),(35,[(0,2,3),(3,5,4)]),(35,[(3,0,3),(0,2,3)]),(35,[(3,2,3),(0,2,3)]),(37,[(0,3,4),(2,0,2)]),(35,[(1,2,0),(0,2,3),(3,6,5)]),(37,[(0,2,4),(2,2,3)]),(37,[(0,2,4),(1,5,3)]),(35,[(0,2,3),(1,5,0)]),(37,[(0,2,4),(3,5,0)]),(35,[(0,2,3),(2,5,0)]),(37,[(0,2,4),(2,0,3)]),(37,[(0,0,2)]),(37,[(0,2,4),(2,5,3)]),(37,[(3,2,0),(3,5,4),(1,3,6)]),(35,[(2,0,3),(3,5,2)]),(37,[(0,2,4)]),(37,[(0,2,4),(2,1,3)]),(37,[(0,0,4),(2,1,3)]),(35,[(3,2,0),(3,5,3),(0,4,6)]),(37,[(0,0,4)]),(35,[(3,0,2)]),(35,[(1,0,2)]),(37,[(0,2,4),(1,2,3)]),(37,[(0,3,4),(3,5,2)]),(37,[(0,0,2),(2,2,3)]),(37,[(0,0,2),(2,1,3)]),(37,[(0,0,2),(0,2,3)]),(37,[(3,2,4)]),(37,[(0,0,3),(3,0,4)]),(37,[(0,2,3),(3,5,4)]),(37,[(0,2,4),(2,0,2)]),(37,[(0,2,4),(3,0,3)]),(37,[(0,0,4),(3,2,3)]),(37,[(0,0,4),(3,5,2)]),(37,[(3,2,4),(3,5,3)]),(35,[(3,0,3)]),(35,[(2,2,3),(3,5,0)]),(37,[(3,0,2),(3,5,4)]),(37,[(3,0,2)]),(35,[(2,0,3),(1,5,2)]),(37,[(3,0,4)]),(37,[(0,2,4),(1,0,3)]),(37,[(3,2,3)]),(37,[(3,0,3)]),(37,[(0,2,3)]),(35,[(2,2,3),(1,5,0)]),(37,[(0,3,4)]),(37,[(1,2,3),(0,5,4)]),(37,[(0,0,4),(2,2,3)]),(37,[(3,0,4),(3,5,2)]),(37,[(0,0,2),(3,3,4)]),(37,[(0,2,3),(3,0,4)]),(37,[(0,0,3),(3,5,2)]),(37,[(2,0,2)]),(37,[(2,3,0),(1,5,2),(0,6,4)]),(37,[(0,0,3),(3,5,4)]),(37,[(1,2,3),(0,0,4)]),(37,[(2,2,0),(3,5,4),(0,2,4)]),(37,[(1,0,2)]),(37,[(2,2,3)]),(35,[(3,2,0),(3,5,3),(2,4,6)]),(35,[(0,2,3),(0,3,4)]),(35,[(0,4,3),(3,2,0),(3,6,3)]),(37,[(2,3,0),(3,5,2),(0,6,4)]),(35,[(3,2,3)]),(37,[(3,3,4)]),(37,[(0,0,2),(3,5,4)]),(37,[(2,1,3),(2,0,2)]),(37,[(2,3,0),(1,5,2),(0,0,4)]),(37,[(2,3,2),(3,5,4),(0,6,0)]),(37,[(2,3,2),(3,5,4),(0,0,4)]),(37,[(1,2,3)]),(37,[(3,2,0),(3,5,4),(0,2,4)]),(37,[(1,3,0),(0,2,5),(0,6,4)]),(37,[(2,2,3),(3,5,4)]),(35,[(0,2,3),(0,0,3)]),(37,[(3,3,4),(3,5,2)]),(37,[(1,2,0),(0,2,4),(0,6,0)]),(37,[(3,2,4),(1,5,3)]),(37,[(0,0,3)]),(35,[(0,2,3),(0,0,4)]),(37,[(2,3,2),(3,5,4),(0,2,4)]),(37,[(0,3,2),(0,2,4),(3,6,0)]),(37,[(1,0,2),(0,5,4)]),(37,[(0,2,0),(1,2,0),(0,2,4)]),(35,[(0,0,2)]),(35,[(0,2,3),(2,4,5),(0,5,0)]),(37,[(3,0,3),(3,5,4)]),(37,[(1,3,0),(0,2,5),(0,2,4)]),(37,[(0,2,3),(3,0,2)]),(35,[(0,2,3),(3,0,4)]),(37,[(1,3,0),(3,2,5),(0,2,4)]),(35,[(2,2,3),(2,0,2)]),(35,[(2,2,3),(0,0,2)]),(37,[(0,2,3),(2,0,2)]),(37,[(3,2,3),(1,5,0)]),(37,[(3,0,3),(1,5,2)]),(37,[(0,0,3),(3,2,4)]),(37,[(2,0,3)]),(35,[(1,2,0),(0,2,3),(0,6,0),(3,7,5)]),(35,[(0,2,3),(1,2,3),(3,5,6)]),(37,[(2,3,0),(3,5,4),(0,2,4)]),(37,[(3,0,3),(3,5,2)]),(37,[(3,0,4),(1,5,2)]),(37,[(3,2,4),(1,5,0)]),(37,[(0,2,4),(0,5,0),(1,5,0)]),(37,[(1,0,3),(0,5,2)]),(35,[(3,2,3),(3,5,4)]),(35,[(2,0,2),(3,5,4)]),(37,[(0,0,4),(1,0,2)]),(35,[(0,3,4)]),(35,[(0,2,3)]),(35,[(0,2,4)]),(35,[(3,2,4)]),(37,[(0,3,2),(0,2,4),(1,3,6)]),(35,[(2,0,2),(0,2,3)]),(37,[(1,0,3)]),(35,[(0,0,2),(0,2,3)]),(35,[(3,0,4)]),(35,[(1,2,0),(0,2,3),(0,6,0)]),(17,[(2,1,2),(3,4,3)]),(37,[(2,2,3),(2,0,2)]),(37,[(3,3,0),(0,2,4),(1,5,6)]),(37,[(2,0,3),(3,2,4)]),(35,[(3,2,0),(3,5,4),(3,5,3)]),(37,[(3,3,4),(2,0,2)]),(37,[(2,2,3),(3,2,4)]),(11,[(0,0,2),(2,0,2)]),(35,[(0,0,4)]),(37,[(0,0,2),(1,0,2)]),(37,[(2,0,3),(3,5,2)]),(37,[(2,0,3),(3,5,4)]),(37,[(1,0,2),(0,2,3)]),(37,[(0,2,4),(3,0,4)]),(37,[(2,1,3),(3,0,2)]),(37,[(1,0,3),(2,5,2)]),(37,[(2,1,3),(3,0,4)]),(37,[(3,3,0),(1,5,2),(0,6,4)]),(37,[(0,2,3),(1,5,0)]),(37,[(3,0,2),(1,0,2)]),(37,[(1,2,3),(2,5,0)]),(35,[(0,0,3)]),(37,[(3,0,4),(1,5,3)]),(37,[(3,0,4),(3,5,3)]),(37,[(2,1,3)]),(37,[(1,0,2),(0,3,4)]),(37,[(1,0,3),(0,5,4)]),(35,[(2,0,2)]),(37,[]),(37,[(2,1,3),(3,2,4)]),(37,[(2,2,0),(0,2,4),(3,6,0)]),(37,[(0,0,4),(3,0,3)]),(37,[(0,3,4),(1,5,2)]),(35,[(1,0,2),(0,5,3)]),(35,[(3,0,3),(1,5,2)]),(35,[(0,0,3),(0,2,4)]),(35,[(3,0,3),(3,5,2)]),(37,[(0,3,4),(1,5,0)]),(37,[(3,0,4),(2,0,2)]),(35,[(3,2,4),(1,5,3)]),(35,[(0,0,2),(0,3,4)]),(37,[(2,2,3),(3,0,2)]),(37,[(3,3,0),(3,5,2),(0,6,4)]),(35,[(2,0,2),(0,3,4)]),(35,[(0,0,3),(3,2,4)]),(37,[(0,0,4),(1,5,2)]),(35,[(3,2,0),(1,5,3),(3,5,3)]),(35,[(2,2,3)]),(37,[(2,2,3),(3,0,4)]),(37,[(0,0,3),(1,5,2)]),(37,[(0,2,4),(3,5,0),(3,0,4)]),(37,[(1,0,2),(3,5,4)]),(37,[(0,3,0),(1,5,2),(0,2,4)]),(37,[(3,0,2),(1,5,3)]),(37,[(3,3,0),(1,5,2),(0,2,4)]),(37,[(1,2,0),(0,2,4),(0,6,0),(3,7,5)]),(37,[(2,2,3),(1,5,0)]),(35,[(3,2,3),(0,3,4)]),(37,[(0,2,4),(2,5,0),(3,5,0)]),(37,[(3,0,2),(3,5,3)]),(37,[(3,3,0),(3,5,2),(0,2,4)]),(35,[(0,3,4),(3,5,2)]),(35,[(2,4,3),(3,2,0),(3,6,3)]),(35,[(3,2,0),(3,5,3),(2,2,3)]),(37,[(3,3,4),(1,5,2)]),(37,[(3,3,4),(1,5,0)]),(37,[(0,3,4),(3,0,2)]),(37,[(2,0,3),(1,5,2)]),(37,[(1,0,2),(2,5,3)]),(35,[(3,3,4),(3,5,2)]),(37,[(0,2,4),(3,2,4)]),(37,[(1,2,3),(0,2,3)]),(37,[(0,3,2),(0,2,0),(1,2,0)]),(37,[(3,0,4),(1,0,2)]),(17,[(0,1,2),(1,1,2)]),(37,[(3,2,4),(3,0,2)]),(35,[(3,2,3),(0,0,3)]),(37,[(0,3,0),(1,5,2),(0,6,4)]),(37,[(1,2,0),(0,2,4),(3,0,4)]),(35,[(1,2,3)]),(37,[(1,0,2),(2,2,3)]),(37,[(3,3,4),(3,0,2)]),(35,[]),(35,[(3,2,3),(0,2,4)]),(37,[(1,0,2),(0,5,3)]),(37,[(1,0,2),(2,1,3)]),(37,[(3,2,4),(1,0,2)]),(37,[(1,0,2),(3,3,4)]),(37,[(0,2,4),(3,3,4)]),(35,[(1,0,3)]),(35,[(0,3,4),(3,5,0)]),(37,[(2,2,0),(3,5,4),(3,2,0)]),(35,[(2,4,0),(1,5,2),(0,6,3)]),(35,[(3,2,0),(3,5,3),(0,2,3)]),(35,[(0,0,2),(3,3,4)]),(37,[(0,3,4),(3,5,2),(3,2,0)]),(35,[(2,0,2),(3,3,4)]),(35,[(3,3,4)]),(37,[(0,2,4),(0,3,5),(1,3,5)]),(35,[(0,2,4),(3,5,0)]),(37,[(3,3,1),(0,2,4),(0,6,0)]),(37,[(0,2,4),(2,3,5),(0,5,0)]),(35,[(0,3,4),(1,5,2)]),(35,[(0,3,4),(1,5,0)]),(35,[(2,0,3)]),(35,[(0,2,4),(3,5,3)]),(37,[(0,3,2),(3,0,4),(1,6,5)]),(35,[(0,0,4),(3,5,2)]),(35,[(0,0,4),(3,5,3)]),(35,[(0,2,4),(1,5,0)]),(35,[(0,0,4),(1,5,2)]),(37,[(0,2,4),(1,3,5),(0,5,0)]),(37,[(3,2,4),(3,2,3)]),(37,[(0,3,2),(3,2,0),(3,6,4)]),(37,[(3,0,4),(3,0,3)]),(35,[(2,0,2),(0,0,3)]),(35,[(3,0,4),(1,5,2)]),(37,[(3,0,2),(2,0,2)]),(35,[(3,3,4),(3,5,0)]),(39,[]),(35,[(0,0,2),(3,5,3)]),(35,[(3,0,4),(3,5,2)]),(35,[(0,0,3),(3,5,2)]),(35,[(3,0,2),(3,5,3)]),(35,[(3,0,4),(3,5,3)]),(35,[(2,4,0),(3,5,3),(0,2,3)]),(37,[(2,3,2),(0,2,4),(0,6,0)]),(37,[(0,2,4),(2,3,5),(3,5,0)]),(35,[(0,2,3),(2,5,0),(3,6,2)]),(37,[(0,2,4),(2,3,5),(3,3,5)]),(37,[(3,3,0),(3,5,2),(3,2,4)]),(37,[(3,3,0),(3,5,2),(3,6,4)]),(37,[(3,3,0),(3,2,4),(1,6,5)]),(35,[(0,4,3),(3,5,0),(3,6,2)]),(37,[(0,3,4),(3,2,0),(1,6,5)]),(37,[(0,3,2),(1,2,0),(3,5,6)]),(35,[(2,2,0),(0,2,3),(3,6,0)]),(37,[(3,3,1),(0,2,4),(3,6,0)]),(35,[(0,4,2),(3,5,0),(3,6,3)]),(35,[(3,0,3),(0,0,4)]),(37,[(3,3,2),(3,5,4),(0,2,4)]),(37,[(3,3,0),(3,5,4),(0,2,4)]),(37,[(0,3,2),(0,2,4),(3,0,4)]),(37,[(0,2,0),(1,2,0),(3,5,6)]),(35,[(2,2,0),(3,5,3),(0,2,3)]),(37,[(0,2,4),(0,5,0),(1,5,0),(3,6,7)]),(37,[(0,3,2),(1,3,2),(3,5,6)]),(37,[(0,2,4),(1,3,5),(3,5,0)]),(37,[(0,2,4),(0,3,5),(1,3,5),(3,6,7)]),(37,[(0,3,0),(0,2,4),(3,0,4)]),(37,[(3,3,2),(3,2,0),(3,6,4)]),(37,[(3,2,0),(3,5,4),(3,3,6)]),(35,[(0,4,2),(0,2,3),(3,6,0)]),(37,[(0,3,4),(2,2,0),(3,6,4)]),(37,[(3,3,4),(3,2,0),(3,6,4)]),(37,[(3,3,2),(3,5,4),(0,0,4)]),(35,[(0,0,2),(1,0,2)]),(37,[(0,2,4),(2,3,5),(3,5,4)]),(35,[(1,0,2),(3,5,3)]),(35,[(3,2,3),(3,5,0)]),(35,[(2,0,2),(0,5,3)]),(37,[(0,3,4),(1,2,0),(3,5,6)]),(35,[(0,2,3),(1,2,3)]),(35,[(0,2,3),(1,0,3)]),(37,[(0,3,0),(3,5,2),(0,2,4)]),(35,[(0,2,0),(1,2,0),(3,5,6)]),(35,[(2,4,2),(0,2,3),(0,6,0)]),(35,[(3,0,2),(2,0,2)]),(35,[(3,2,4),(3,5,0)]),(35,[(2,4,0),(0,2,3),(1,5,6)]),(37,[(0,3,2),(1,2,0),(0,2,4)]),(35,[(3,2,4),(1,5,0)]),(35,[(3,2,3),(1,5,0)]),(35,[(3,3,4),(1,5,2)]),(35,[(2,4,3),(3,2,0),(1,5,6)]),(37,[(3,3,1),(0,2,4),(0,6,0),(1,5,7)]),(35,[(3,3,4),(1,5,0)]),(35,[(0,0,3),(1,5,2)]),(37,[(2,3,2),(0,2,4),(3,6,0)]),(35,[(1,2,3),(2,5,0)]),(37,[(0,2,4),(2,3,5),(3,0,4)]),(35,[(1,0,3),(0,5,2)]),(35,[(1,0,3),(2,5,2)]),(35,[(2,4,0),(3,5,2),(0,6,3)]),(37,[(3,3,4),(0,2,4),(2,3,6)]),(35,[(2,4,2),(3,5,3),(0,6,0)]),(37,[(0,2,4),(2,3,5),(2,5,0)]),(35,[(2,4,2),(3,5,3),(0,0,3)]),(37,[(3,3,4),(2,2,0),(0,2,4)]),(37,[(0,3,2),(3,2,0),(1,6,5)]),(35,[(3,2,0),(1,5,4),(3,5,3)]),(37,[(0,3,0),(3,2,4),(1,6,5)]),(37,[(0,3,2),(3,2,0),(0,2,4)]),(37,[(2,2,0),(0,2,4),(2,3,6)]),(37,[(2,2,3),(3,2,3)]),(37,[(0,3,4),(2,2,0),(1,6,5)]),(37,[(0,3,0),(3,5,2),(3,6,4)]),(37,[(0,3,0),(0,2,4),(1,5,6)]),(35,[(0,2,3),(0,5,0),(1,5,0),(3,6,7)]),(37,[(1,2,0),(0,2,4),(2,3,6)]),(37,[(0,3,4),(3,5,2),(0,2,0)]),(37,[(0,3,0),(3,5,4),(0,2,4)]),(35,[(2,2,3),(3,2,3)]),(35,[(2,2,3),(3,0,3)]),(35,[(0,2,0),(1,2,0),(0,2,3)]),(37,[(3,3,2),(3,0,4),(3,6,2)]),(37,[(0,3,2),(0,2,4),(1,6,0)]),(35,[(0,2,3),(1,0,3),(3,5,6)]),(35,[(0,2,3),(3,0,3),(1,6,2)]),(37,[(0,3,2),(3,5,4),(0,2,4)]),(37,[(0,3,2),(0,2,4),(3,2,4)]),(37,[(3,3,4),(1,2,0),(0,2,4)]),(35,[(1,2,3),(0,5,0)]),(35,[(2,2,3),(3,5,4)]),(35,[(0,0,4),(0,0,3)]),(37,[(3,3,0),(3,5,4),(3,6,2)]),(35,[(0,2,3),(3,5,0),(3,0,3)]),(37,[(0,2,4),(2,3,5),(1,5,0)]),(35,[(0,0,3),(3,0,4)]),(37,[(3,3,2),(3,0,4),(1,6,5)]),(37,[(0,2,4),(1,3,5),(0,5,0),(3,7,6)]),(37,[(1,2,0),(0,2,4),(2,3,6),(3,0,4)]),(37,[(0,2,4),(2,3,5),(3,0,4),(1,7,6)]),(35,[(3,2,0),(3,5,4),(1,5,3)]),(37,[(0,3,0),(3,5,2),(0,6,4)]),(35,[(2,0,3),(3,5,4)]),(35,[(0,2,3),(0,5,0),(1,5,0)]),(35,[(1,2,0),(0,2,3),(3,0,3)]),(35,[(2,0,2),(0,0,2)]),(35,[(1,2,0),(3,5,3),(3,6,1)]),(35,[(0,4,2),(0,2,3),(0,6,0)]),(35,[(3,0,3),(2,0,2)]),(35,[(2,0,3),(3,5,2),(3,0,3)]),(35,[(1,2,0),(0,2,3),(3,6,5),(3,0,3)]),(35,[(1,2,0),(3,2,0),(3,6,3)]),(37,[(1,2,0),(0,2,4),(2,3,6),(0,6,0)]),(35,[(0,0,3),(1,0,2)]),(35,[(2,2,0),(3,2,0),(3,6,3)]),(35,[(1,2,0),(3,5,3),(3,6,1),(0,4,7)]),(35,[(2,0,2),(1,5,4)]),(35,[(3,2,0),(1,5,4),(1,5,3)]),(35,[(3,2,3),(1,5,4)]),(35,[(0,2,3),(2,4,5),(3,6,0)]),(35,[(0,2,3),(0,4,5),(3,5,0)]),(35,[(2,4,3),(3,5,2),(0,6,0)]),(35,[(2,4,0),(0,2,3),(3,5,6)]),(35,[(0,2,3),(0,4,5),(3,6,0)]),(37,[(0,3,0),(3,5,2),(3,2,4)]),(37,[(1,2,0),(0,2,4),(2,3,6),(3,0,4),(1,8,7)]),(35,[(3,2,3),(3,2,4)]),(37,[(3,3,2),(3,0,4),(1,6,2)]),(37,[(3,3,4),(1,2,0),(0,6,4)]),(37,[(0,3,4),(3,5,2),(3,2,0),(3,7,4)]),(35,[(3,0,3),(3,0,4)]),(35,[(3,0,3),(1,0,2)]),(35,[(3,0,2),(3,2,3)]),(35,[(3,0,2),(0,0,2)]),(35,[(3,2,0),(3,5,4),(3,0,3)]),(35,[(2,0,3),(3,0,3)]),(35,[(2,2,0),(3,5,3),(3,2,0)]),(35,[(3,0,2),(1,0,2)]),(35,[(3,2,0),(3,5,4),(0,0,3)]),(35,[(3,2,3),(1,0,2)]),(35,[(2,0,2),(1,0,2)]),(35,[(0,2,3),(2,5,0),(3,5,0)]),(35,[(3,0,3),(0,0,3)]),(35,[(0,0,3),(1,0,3)]),(35,[(0,0,3),(1,0,3),(3,5,6)]),(35,[(2,2,3),(3,5,0),(3,0,3)]),(35,[(2,4,0),(1,5,2),(0,0,3)]),(35,[(3,2,0),(0,0,3),(2,2,6)]),(35,[(3,2,3),(3,5,4),(0,0,3)]),(35,[(3,2,0),(3,5,4),(0,2,3)]),(35,[(0,2,3),(1,2,3),(3,5,6),(3,7,4)]),(35,[(0,2,3),(3,5,0),(3,6,4)]),(35,[(0,2,3),(3,5,0),(3,6,4),(3,0,3)]),(35,[(0,2,0),(2,2,3),(3,6,4)]),(35,[(3,2,0),(3,5,3),(2,2,3),(3,7,4)]),(35,[(0,2,3),(3,5,3),(3,6,4)]),(35,[(3,2,0),(2,2,3),(3,6,4)]),(35,[(0,2,3),(0,4,5),(0,5,0)]),(35,[(1,2,0),(0,2,3),(0,6,0),(3,7,5),(3,8,3)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[11,13,15,24,26,27,28,29,30,31,38,39,45,46,54,55,58,60,61,62],[0,1,2,3,4,5,6,7,8,9,10,12,14,16,17,18,19,20,21,22,23,25,32,33,34,35,36,37,40,41,42,43,44,47,48,49,50,51,52,53,56,57,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[0x800,0x2000,0x8000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x4000000000,0x8000000000,0x200000000000,0x400000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x800000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 493 493 0xfffffffffff 20 44 0x100000000000 (ofL [0x100000000001,0x10000000,0x100000000001000,0x10000000000,0x1000000,0x10000000000100,0x1000000000,0x100000,0x1000000000010,0x100000000,0x10000,0x100000000001,0x10000000,0x100000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (861,12) else (554,12)) else (bif bt v 11 then (535,12) else (533,12))) else (bif bt v 10 then (bif bt v 11 then (531,12) else (493,12)) else (bif bt v 11 then (386,12) else (348,12)))) else (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (337,12) else (330,12)) else (bif bt v 11 then (311,12) else (177,12))) else (bif bt v 10 then (bif bt v 11 then (126,12) else (120,12)) else (bif bt v 11 then (119,12) else (114,12))))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (104,12) else (84,12)) else (bif bt v 11 then (83,12) else (82,12))) else (bif bt v 10 then (bif bt v 11 then (74,12) else (69,12)) else (bif bt v 11 then (68,12) else (65,12)))) else (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (62,12) else (60,12)) else (173,11)) else (bif bt v 10 then (112,11) else (111,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (77,11) else (76,11)) else (bif bt v 10 then (75,11) else (72,11))) else (bif bt v 9 then (bif bt v 10 then (66,11) else (63,11)) else (bif bt v 10 then (61,11) else (59,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (58,11) else (57,11)) else (bif bt v 10 then (55,11) else (45,11))) else (bif bt v 9 then (bif bt v 10 then (44,11) else (39,11)) else (67,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (56,10) else (54,10)) else (bif bt v 9 then (52,10) else (51,10))) else (bif bt v 8 then (bif bt v 9 then (50,10) else (49,10)) else (bif bt v 9 then (48,10) else (46,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (42,10) else (41,10)) else (bif bt v 9 then (38,10) else (37,10))) else (bif bt v 8 then (53,9) else (43,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (36,9) else (35,9)) else (bif bt v 8 then (34,9) else (33,9))) else (bif bt v 7 then (bif bt v 8 then (31,9) else (29,9)) else (65544,8))) else (bif bt v 6 then (bif bt v 7 then (47,8) else (40,8)) else (bif bt v 7 then (32,8) else (28,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (26,8) else (25,8)) else (bif bt v 7 then (24,8) else (21,8))) else (bif bt v 6 then (bif bt v 7 then (20,8) else (17,8)) else (65542,7))) else (bif bt v 5 then (bif bt v 6 then (65541,7) else (30,7)) else (bif bt v 6 then (27,7) else (23,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (16,7) else (15,7)) else (bif bt v 6 then (13,7) else (10,7))) else (bif bt v 5 then (bif bt v 6 then (7,7) else (5,7)) else (65537,6))) else (bif bt v 4 then (bif bt v 5 then (22,6) else (19,6)) else (bif bt v 5 then (18,6) else (14,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (11,6) else (9,6)) else (bif bt v 5 then (8,6) else (3,6))) else (bif bt v 4 then (65543,5) else (65536,5))) else (bif bt v 3 then (bif bt v 4 then (12,5) else (6,5)) else (bif bt v 4 then (4,5) else (1,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65540,4) else (65539,4)) else (bif bt v 3 then (2,4) else (0,4))) else (65538,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_5:=stops 9 [0xc5062a124ca18314e9,0x1218529885ca1218f8,0x499458cab58185062a,0x7c67ca6c862218d736,0x8ce9cc18316364c90c,0x3299]
set_option maxHeartbeats 0 in
theorem stop_l_5:LevelN true stop_T 5 stop_d_5:=levelStep_fast (nl:=0) (nx:=[]) (stoph 5 493 [0x656c6d3]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide+kernel)
def stop_x_5:=toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:9=stop_d_5.length:=rfl
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 493 493 9 0xfffffffffff 0x100000000000 (ofL [0x100000000001,0x10000000,0x100000000001000,0x10000000000,0x1000000,0x10000000000100,0x1000000000,0x100000,0x1000000000010,0x100000000,0x10000,0x100000000001,0x10000000,0x100000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=9) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x76c6d931974087e4b9,0x8c86244426e46e8688,0x47c6fac23c3123e78c,0x5ca5228314ab591c2,0x75860db1521080c085,0x94c41417275861418a,0xa20a0c54a5b1328688,0x505ca521850629d21,0x9084ac0c282e50d0d1,0x225e1854642c30a0b9,0xa8c81490c28316325,0xc71ac23d629a95eb03,0xb95f1cb10af58a6a47,0x2658875a9bc62be229,0x858ceb0c2858ceb131,0xaa2a32522858cab882,0xc290d142c718eb0c3,0xc85f80c2a348525678,0xa6e2c1f927430a3e78,0xa18244314d9581c21e,0x347385c9b]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 111 493 [0xbd1ee65f8d8906c4f7,0x522a7570dba909aea1,0xb013a0d63c264c856c,0x6088ad88b4d325ff4c,0x65644cacc22cc4d5ab,0x30757159aa619cb4d3,0x2b624c3397ca8b8852,0xe7631e7631e77932cb,0x677a3b7fb7f912fb47,0x1c4c6d9d22]) (by decide+kernel)
def stopd6_1:=stops 30 [0x8a7ca5d86539ac811c,0x430fcc836620fc9721,0x5b062213662062d63e,0x3ae18a74860c519d3e,0x8629f218314f94f90c,0xe6e863e30c53643474,0x8633f0b9908cac0c67,0x4ecfa4a60ca621726c,0xc33e18a7cac8eb275,0xc33e81195818314d9,0xd3b9629e93ca7a3f2c,0x9ce2c633a5d8653f19,0x65d8eb8b19561a2299,0x823f0cf8b19771da2c,0x788ef277c2a0978a]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 161 498 [0x8231d008074bbdd322,0x2ce489a39744c6c475,0x2e4e5e3c7224e5d397,0x5b1b6ff6ff4e9c3e1f,0xf26ff2e83e1f201d11,0x74899de6ff0ce9c3e1,0xf75d2d321d5cef9dd,0x3f91aaf507a61e1f9e,0xd997535a35546aab9c,0xe44c6c4770d742b665,0x9c3dd748ba83d387c3,0x897478787baea603a9,0xfc21220cf14c8b31d,0x1c8343d324c995b1b2,0x1c6b33e41a233e]) (by decide+kernel)
def stop_d_6:=(stopd6_0 ++ stopd6_1)
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append stopl6_0 stopl6_1)
def stop_x_6:=toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6:70=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 493 493 70 0xfffffffffff 0x100000000000 (ofL [0x100000000001,0x10000000,0x100000000001000,0x10000000000,0x1000000,0x10000000000100,0x1000000000,0x100000,0x1000000000010,0x100000000,0x10000,0x100000000001,0x10000000,0x100000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=70) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0xc4a3c4fd1fb0c48fc,0xd61888c91ba447f8af,0x1193e44628afa1fa51,0x25f28bb2230a327c31,0x15e1897e8c96c798fe,0x3d67e2bc4cff11f13f,0xfa31df43f283ad67e2,0x15627bf8abfd18af0d,0xf8fc578dcfe2b44fff,0x23fb60410e7cf8fc56,0x5810e4f89784393e3f,0xc2f758de0c4a3d4dd,0xd8f92632fa3dc98cbe,0xc485464b434424292,0xa2976a863fb68848f9,0xc3123743120b93f682,0x907a9bcb03123744b,11]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 460 493 [0x3478b3dae01bed770d,0xce5a2dae445821f0f9,0x2e8801f8221a26b981,0xb50de8f1ac1da80d7e,0xa844cd700d10221a61,0x806908fcc2ce7a269,0x78c63e3c8888ea91e,0xb6b8959e6007e890eb,0xd302ebb9419f00d13d,0x6cc3488c1ec4360231,0xc6b03df8222b10982c,0x1dc8891e2bef0de23,0xdfbc881e6b402dafd1,0xc1fb5986e4f35a1101,0xc3d06c00fc1f835d82,0xde0222b435b058d61,0xe2bef0de31f91e2bef,0xd602478afbc3788a1,0x1e2bef0de31fa1e2b8,0x4744098e97164f1e3a,0xfe10894fd48f53f908,0xb05b3f8991aac4836b,0x151de26f7c4f7511aa,0xe2170711d125f015ed,0x8816c0f700de2122da,0x2c1da269a23ac1a447,0xaf9c89100d12d97940,0x885ecb8a96c0d7503d,0xa0e1c4087b07244c1c,0xf1c08a1ae441c894d7,0xb8f8f015ed1123d428,0x5c8b606bb1186fe285,0x5c021021f0f934589b,0x1af54c1d8bdfde3163,0x63daf5420702246cd8,0xb26dae207b5da21c3c,0xbf4be647022af57b6b,0x22af57b6b842c6]) (by decide+kernel)
def stopd7_1:=stops 40 [0x3128fb3f0312bd591c,0x318848f90c4ab48470,0x625191d0c4cf18fd1,0x489a4dd0c4a3484656,0x583e091f81951cbd0c,0x6b0cf2ac5f433c319a,0xcf2ac5f49ac33ccb2,0x3585493619fe0ad13f,0xa431ba2fa4d66826d9,0x228cf1fb0a92747ec2,0x4f82744fc2a49ba015,0x15012d0a9341146785,0xf012d0c2a3404b4344,0x40c9f103ac5f06883a,0x8081a836d608193f10,0xd881c627c3081d637a,0x3277c08193e27e2064,0xb150c9f8fd584ff810,0xfc32a497eb2e07a9bc,0x5491]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 466 496 [0xbd7d760b65a3b7b819,0xc037a201bc5112df7,0x39790f9ed76b64076,0x8f76089af21a2058d2,0xe21e839121ae441c89,0x8edafc10e604ba0021,0x269b5406782d6ccd76,0x5c6d508684201bc920,0xe0076340b6a1a26b88,0x381581e1a06b906b33,0x9e78ad8f0da57e2b21,0x2b03c348f3c5607869,0xf0d33cf1581e1a679e,0x209b201a07b90dd290,0x6a999f6ae230d12b8d,0x79334d6a30b8d32ac3,0x6a0469a0786c4f3c3,0xd03dc86e95e786d89a,0x9c86d519ecc67e4f0,0xd4cc34c4d035008068,0x886a91327ed89c1700,0x400ee1a9842c6d34f8,0xc474c0c7c793072263,0x3d1e64448fe0b270e1,0x108ea04047b016212,0xd4d7109d74bb5d8b82,0x118121d335da3c7911,0xe9173a213ae9167e7b,0xee61006fc08037c05c,0x80f750bdfdcc2a0d81,0xc08037c85d8fc0f700,0x89122a0d81ee61006f,0x5e06b809035d40dbdb,0xd151d62103c78e2479,0xec1e3a0e811e8f215e,0xbb5c88cd78f1f5c08,0xf985d4fdc2e0f1c212,0x53fa7fc1fa9]) (by decide+kernel)
def stopd7_2:=stops 40 [0x561952c9ff1709b4fc,0x578654d906d89e87d9,0x28afa068628eb54f14,0x1851de68e18519e68a,0x1a28a3bcd24515e692,0x8688292d1ff1fd2f83,0x8a33c89430a8c96912,0x4579a5c7f8a33e81a5,0xc968688186292d9011,0x457aa88a2bc30618a8,0x228efa02954ceb9031,0x554af0c29554ef0caa,0xab0519eaae18519e29,0x5c838a3be414515e69,0x1628af3eb15212779f,0xc9c4515eb09bc519f2,0xc76556451deb300a33,0xf1469e578ec8a55b3b,0x55b68828eb58286ecc,0x14222]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 353 498 [0x63e3f898de3701ac59,0x7de1bc174780423aa0,0x3da11c0d20242723c5,0xc5681a4151ac035c25,0x60d40805746b60d40a,0xd40934c0c91af306b,0x9bc130dca79cd1e2b3,0x9b144424c8bdc50b66,0xb515fbc0247b135904,0x46bf7ed0091ec8d647,0xb881b3591ed08f6bf6,0x91ed93624d300bdbbb,0x1101591ad85647b115,0xacc2a3580adc253da,0xf126c5efdb0afbdf10,0x15f7be2415f0499269,0xb2235a0447b315f7b8,0xc88d9ac8213df02246,0xff15b86b20995f459d,0x90d6a12b6083f88041,0x84891efb3b91ef98ac,0x21288fc067e4171ad8,0x626881efb44be2e47e,0x5f97c8ba5f8812fb01,0x1315e841fc4020fd8a,0x1622c895ab6211589,0x69e9e4442b125f015a,0x22b135969a7f2be2e5,0x73bb91a1de0f02]) (by decide+kernel)
def stopd7_3:=stops 40 [0x58a1112b5b06042929,0x81836c51dc1810a8c9,0x41b62af1d81836c51d,0xa1b62a41d54036c51d,0xbdb0688292b6cb0519,0x4948a0b92bc30a0b93,0x21218505c9dad83441,0xa0eb2731453b60c2a4,0x80cd12f0c28cf12f14,0x901d6185464095ac14,0x60a33c30a8c8129151,0xf8a3bd57560a3bc4cd,0xf53bd60a08a3bd62a,0x818519eb030a3bd60a,0x5d5828cf582828ccf5,0x828228cf58abe28cf5,0x4414a12b58283d4cf5,0xa0b0ceba0185284ac3,0xd1518ef3ed8828ef14,0x90d0c28ef3e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 461 501 [0x449a60132be8b3b811,0x9b9e2b83c0b0ee5b26,0x35a04e7b62299107ec,0x582f3dd84daf89a39b,0x80b48886966109ac03,0xe119e2bef0db0a4f0d,0xfe450c867ca60786c9,0xd32c8bbc56823fa22e,0x4479d34c33c4024d32,0x1e77e8c1ac33f049a6,0xc89b5f134795801657,0xd932c8b62657c442b2,0x5619d42115a69b2b2,0xac73c595c62cac022c,0xac4f3c256acbe26880,0xec8b0ac33b8ae33904,0x40564486be223c0f1a,0x6590ac4256812b5660,0x90bbc5686b264c890d,0x30ce1fa719f056812b,0x215f04c56c9de74f01,0xd8222b622d056b9cb2,0xe05dddfa203b91156a,0x880ac04f635b2788ee,0x8b107c78ad023efc6d,0x1162e8fbf1c8112f31,0x5f129af89dddcc8bbb,0x89101dd3c88c4d0213,0x9dfbdf22322b68bbbb,0x908b3b91eff1ac8f7d,0xbf7fdf035b7be66b00,0x812ff04026881efb44,0x2fdff7e5f97c8ba5f8,0x1f7fdf68f4be805bdf,0x97e5f2297e5f60b7bf,0xc8174c9324d3624c02,0x4d8ad2159121ac3f0f,0x9cffcffa6987f110ad,0x9f107fc]) (by decide+kernel)
def stopd7_4:=stops 40 [0x887de28ef0d21e28ef,0xc58a28ef3ef1518ef,0x871518ef8810e28ef,0x7c41558ef2750c28ef,0x2bc9943443bc546ac7,0x8c9586892227793286,0xeb1310d1052561a20a,0xed0cac228ee1318828,0x8615185552b0c3aa28,0xe030a8c968a8c2aa75,0x30a8c95ac0c2a321f,0x546908586151a42574,0xc2876ccf151a41d618,0xc18513499e2876c8f0,0x44ee1851da1880451d,0xe8a5653a84f558c51d,0x14ace4789f8a906589,0xf820e1507cf81520cd,0x541ba3f2a0bd581c24,0x1607093ab038]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 394 517 [0xc41f9056a6441fc482,0xad2c2441fe42130a2,0x3f00b241f162cc43f2,0xb00821cc6d084b4f88,0xf2d362087390843f4c,0xa61f99ee7fd0f7f9c3,0xfe45efda69f4ff87e9,0x6dee7fe7fd36f73ff3,0x420fd34c8bdcffcffa,0x805639d883f4cb224c,0x29ed0253596997cac8,0x7c4cac82035e5cd681,0xcea6b2f93c81ad4265,0x99672d93dce19c3f3,0xc883f2d93657c13158,0xc49f674c3fc8e74d32,0xb4c023ce1fa699107e,0xbd610ebe0b6b1cf604,0x8d681009a7a7af5916,0xa2ee2448d66111ac88,0x35c9111dec0b9af8df,0xfd9d62040d66e804cf,0x5cd68129ed02335806,0xd0d662be8bb911035e,0x8af42f3c56c1b6100a,0x784de2b035c85c79e7,0xd02572109e2b33cd78,0xa241b71d5ff28e0a,0x35d42ed742206ba01,0xa5f275ff4e9f8a3caf,0x443a2106728c483623,0x8bf05cec63cec62e88,0x11ea1010cb88459850,0x22a0d8]) (by decide+kernel)
def stopd7_5:=stops 40 [0xc1c358fc0c1c378dd,0x5e862712f49c42ecaf,0x600bb33e44c7f271bc,0x8f5817657c40bb2bd6,0x315f402ed41d6b02ec,0x7e0506de01112ec2ee,0x3eb05049f587e24f89,0x7a9bc58eb301bcb301,0xc91527d610193ab300,0xf0cad24f8688ad26fa,0x13f10b249f0d10b24d,0x24f869172c937cb263,0x61a793e6a2b08f583b,0x2048a32d83048d6471,0x238182442e4dd6c1a,0x60918c81190c12359,0xca7358de581221ea6f,0x348c93e18244674de0,0xc51ec]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 516 530 [0x403624790168f10b39,0x8067e4165c75435a3c,0xe4426bc05ccfccd710,0x119f60e4120e885efe,0x2eba4100ec04d8fd9d,0x8b6c4c9892f811e778,0x35f88456205074097d,0xa04d1fc403b905c6b0,0xad05780efde2bc0f35,0xed0506bb110e985279,0xae94881115a1afadb8,0x3120debeb80af68a9,0x3a24498d98e80175d2,0xf11d20203ac058888f,0xf2e0e879e33ff79e0b,0x7a3da2d1ec446bc40c,0x82323a587125f023b4,0x5b035cc0816f8040b7,0x836f6e247ade40c634,0xe027a29b618e027adf,0x64843eff7f040f7c78,0xa55f1e489ef0b263c7,0xf83eff7b263f263c74,0xa5ad863c74a421f7fb,0xf1c44c764a0113de14,0x213d6e206dedc21b78,0x35d44c636f6e6463c7,0x8b643bc0af035c40f0,0xdbdb891eb7903679ae,0x8eb4777a3f147eb7e0,0x9d778aab93a53ceb10,0x964e5a53f133a4c9c8,0xde264f18f3ac11623a,0x8abd5e43b18f3bd175,0xa6cd93aeb116eb1099,0x75a390ea53bfe9d243,0xf1f1ed18e4c6d9d226,0xb06c6a7023f4547448,0x1ac1f39e34ffe3a06,0xc4750342111d20223b,0x44766572b15419f222,0x1d80942b9288b80ac5,0x1c97]) (by decide+kernel)
def stopd7_6:=stops 40 [0xf86041727cb60558f9,0x826e860db906cc4ac5,0xf25fb6581ea6eb6582,0x60c52ec21c2e4bf0c3,0xf4cfc2e4bf881725d8,0x8cb68810e7c861f92,0xe5b13a863e5b060879,0x9cb60d5a4232da2563,0x43440c53e5b068833a,0x5b06883ae94860c52e,0x633f0b93f43440b93e,0x60b9906cac0c1726e8,0x1399f496c4e67d25b8,0xf939a9d94e4e72365b,0x8db12fac4f89786ac6,0xdd5828280dd12f0d1,0xb58fe195acbf581ea8,0x4356408e862c5407ca,0xe3204e43062c63e42a,0x1867]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 707 501 [0xd7af44835ea0131af5,0x91aa909e35ea44c120,0xf46278c4b0f6f78f1d,0x5cf0882ff480ef26de,0x9a61be34b4e8348ac3,0x11d0844b14ec1478e6,0x4fcef078c79d015ed1,0xe0458df023b1be4127,0xe3c626f9bfd18f1d95,0x3c1e3c624171be451,0xe1e3c70e1d04f5b221,0x3c8f7084b0f6f7aa0,0x89035da929003c0f70,0x1c212c3dbdea991da9,0xc78a40d7a023b7bd08,0x841087b2bc8a31ce63,0xd3a7e2e74893b13ae9,0x8f1c80742182989eff,0x74893f128edff9327,0x18292762613973ac6c,0xaee729d3806d884742,0x47109d7739e7493913,0xa72e758dbaeb05893f,0xb915091dd17745f893,0x9b220864a213a2ee8,0xf899d17636e8bba2e1,0x2cf474e9cc20868b1,0x9cf1478ec6c02e905c,0xd20bc78e4520bc82e5,0x224210d959387c3ec5,0x8436524edfedffefee,0xa2a755f7f70864a9d3,0xe143e9d93aaa0ea41f,0x78a4410e95283ad410,0x9404f2755e3babc908,0x3aa887754a3c74e10f,0xf03df7fc0483f6501,0xcaf8844eaae1dd5aae,0x2610e143fc9d959b37,0xb23d502b95f3acad3b,0x884e907f0a1edef1e3,0x4405ce5203b4d1dbde,0x2212c43c3e21f0fb10,0xeebbd16750a0880b1c,0x9f5bf4721d6a07f4a1,0x2cc7b282222d53aea6,0xe9f83c4b76ac844252,0xd07f8a03c2e25b9478,0x2b222a6b02df9e1701,0xc856dcbb72e2458d64,0x5f372ecaf435c6202b,0xeea46077088cbe6bd1,0x95dec57a856fcf2d80,0x3085890776f3cb6111,0x80496a20783f470e1d,0x1e627925a843c92d58,0xcd707fca1eccf878fd,0x1d209d75020890ac1d,0x9cdf5098df3a01b621,0xf624ec6c02e37c424e,0xb851e38426131b37cd,0x93908cff33f503ccf,0x1b36c4d9221de211d3,0x4881e43a11294893d5,0x3dd779bfc2262a74e9,0x3942252a4c75210014,0x3d387c3e411]) (by decide+kernel)
def stopd7_7:=stops 40 [0x1df0f52f96068c8119,0xd60ef87a9bcb15b49f,0x91eb0d4caf13335323,0x64fac1010f537961a9,0x38a097cb0fd4af587e,0xcd543d4be3f7585796,0x1ea6f2c2cb27d65627,0x9bab15bc504dd58282,0xac1413f533d60a0870,0xe58eb0504de587ea47,0xf1fbac23cfdd607a99,0x85ec384dd586aa1ea6,0x62c5906d9628aa9761,0x97c6af18af886ae578,0xd647e0873592f831ac,0xed93e1a47c9f91d1fc,0x1c9a49f0d2424f8438,0x7f886b65f8635b2fc2,0xd6c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 538 550 [0xd2275d028b4fd45a7a,0x3a775d4c0753170f75,0x444036473ed16e7f89,0x7804047b0162223d1e,0x8fd137cdf1029d3f4,0xe2bef0d8f9130df8c4,0xb502eeefd101dd0891,0x3cd684407713c881e6,0x8c408fd1637cc8fd19,0xbbdf8dbb6c6ff07a5f,0x4be02bda223ac0589a,0xfe5780ee42bc477822,0xd72e200703cd681b68,0xb88af8abd5ed1e0448,0x3c33c63d1e6b50dbbb,0x92fc8160e247891e3e,0xf22e97e2def80af688,0x8892fb0162aaef7fa5,0xdb804d00b812fa0af6,0xd2c5c3912f891657db,0x7c057b4547789bdf71,0xe3a58bf4be00447449,0x2624be044c97c036c4,0xe2bcc755eaf31d00db,0x62e0f279ad05780efd,0x47b45a3d8246b971cf,0xa3812ff5b8901edeff,0x57f4be6cdcbf2ff2bd,0x1ed1c33c63c1e79af8,0x21d10d20200751de8f,0x36a6bb0593f3a01bd1,0x431f1f9ed720242726,0xd607bf1b11588426b8,0x3115a1afadb8ed06f8,0x3cc7583861c7c7e4b8,0x1c3f1ac51c8748d710,0x27ce48b8d6d7b0683a,0x861c63c1886155391,0x30aa61b01d203c0f7e,0x3cef05d748201db090,0xbc130d68b6bd570722,0x595ed110d002d9e8f1,0x108ea0684223a40443,0xe0072084754378bb20,0xa07bd17708d9472268,0x3bd170805e8bfa2e]) (by decide+kernel)
def stopd7_8:=stops 40 [0xc3491d63f46f467cbe,0x2624ea5d91393a863b,0x44e1a21de44f12b1de,0xc6f913c62bc89e215e,0xf58ef359ac5f054c4a,0x758bf0c3ab58fd883a,0xf934d627c76eb13e6b,0x49f0c44358df0c4425,0x4f233a5f1108fe1888,0xeb8ce9df24a1a21de,0x8a7e77898c419d3ec3,0x58cbb131883ae75868,0x8f91631ee20b197618,0xaa9f62c718bb0c3ab1,0xf37c3493c63f467e30,0x846c3494c63bd60619,0xba1867e41b61867e34,0x36fc068d211959e031,0x65711db37c31f3c6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 477 496 [0x806cd373ccc353a722,0x6e3c700de4884b7c46,0x532231d102ebb9ca6c,0x621b8f1d930c88d9bb,0xdf9ae3c764f8bfc05,0x3084456a6b22735c7a,0x621a9c89a3f14757c5,0xf35b5e21a18996d7b0,0x3f3c884b7c46e2d6c3,0xed110d202d9223d6cb,0x359226400886b47115,0x905c69171a1232c1e,0x5b0f673f3f2d1c00e1,0xf1760e72c122e8c7cf,0xfc12c21cfcf4d37c5d,0x345268f9c842fcbbf2,0x5c0b0698423f2e1084,0x118ef65a3f3c6f0443,0xf4cc36ef87c3f64fd9,0xff8845650e9b17077f,0x7e10910458577ddf7,0xb08b4a9b076d6dee01,0xe3e3e83878f1d04ea6,0x6b801e47b842104943,0xd070e115949a3fa92c,0xe5ccf70828b5cbc7c7,0x4893991e116953cf6a,0x2a653572e03bd41171,0x72b92105940ae5c423,0x3e3e3c8b9d612a1195,0x9023d9368f10210614,0x3c07484845e52264e,0x5d7420d287f3bc96a4,0x87202c41e98421179,0x3f9089ca1cd83eddbe,0x87c96530f87c3f4f8,0x8fc6f073d1cc087a61,0x3c78e9c835ab3806c7,0x4ca0838a1ecec78e1c,0xc909dd75331d303c07,0x7083ca1eebb1db5c4a,0x8143dd768b21d3284b,0x7abd5f12223cea5210,0x78]) (by decide+kernel)
def stopd7_9:=stops 15 [0xf5711db27c76e4ac9f,0x89ec979561a4b49a4d,0x2fbc2b995e37326256,0x3697caebe0af2c1267,0xe099cfcf0ae6569ae9,0xd7c15be099e41ba583,0x6d906ef835d26d3f15,0x782]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 147 560 [0x4834457b4443500b07,0xed110d202d98c7398c,0xe72c1635a59763595,0x23c57de1bc1643c3d3,0x6b18fc8f15f786f11,0xc560786964c1d0f15c,0xbc63f6f780d0ce59e3,0xae81a5930743c57de1,0x4036c421a0171a8101,0x33e19cb2679e2b83c3,0x8d208bc9108cf89ee6,0x38d667db2c6d89867f]) (by decide+kernel)
def stop_d_7:=(((stopd7_0 ++ stopd7_1) ++ (stopd7_2 ++ (stopd7_3 ++ stopd7_4))) ++ ((stopd7_5 ++ stopd7_6) ++ (stopd7_7 ++ (stopd7_8 ++ stopd7_9))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append stopl7_0 stopl7_1) (LevelN_append stopl7_2 (LevelN_append stopl7_3 stopl7_4))) (LevelN_append (LevelN_append stopl7_5 stopl7_6) (LevelN_append stopl7_7 (LevelN_append stopl7_8 stopl7_9))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:375=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 493 493 375 0xfffffffffff 0x100000000000 (ofL [0x100000000001,0x10000000,0x100000000001000,0x10000000000,0x1000000,0x10000000000100,0x1000000000,0x100000,0x1000000000010,0x100000000,0x10000,0x100000000001,0x10000000,0x100000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=375) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0x6f97f2663f862500fc,0x6e86247e86efe2bc30,0xf935245f86ed0247d8,0x4a2bc88c917e1ba28a,0xfa04a51f61894a3f7f,0xfe5202ee50a2bc88c7,0xca905dca0a32fc34a2,0xf1de2f7f8af3f9fc57,0x7ebc768625f8ed0c4b,0x15e0bf15f4097e3bc9,0x15ff9415ff9015edbf,0xfe0a32bc5fff15e1bf,0x43fc57d0fc57febc57,0x397ffa415ff8604af1,0x87405fb60872fc104,0x10ea0bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 1028 493 [0xbd81efd4e79e1a5819,0xb4434cf0207b80db2b,0x13044ca86b1e796fbc,0x294b66de10b0663a6,0x7243a26b90141d30d4,0x7e78ac0f228796a9e4,0xdb1086b444c805d95,0x6340a2ea983c868113,0x18c58de57a1ef8d6a,0x5036c421ad6f8059c8,0x136500a9aec6901d43,0xc43608986d88435a20,0x8e7b5c45781ae45181,0x7a45c5645bd1b2d23c,0x434c0804d1ecabf3c5,0x8916cc5b25c62c48d4,0xc38710d62206b9816c,0xb65a202bb1e06205b2,0x5d5fbc0f96c7c88e78,0xb07893440ae3782585,0x60b64088e7cc50f7c6,0xd6d8d60870ea1b140d,0x5be20503783d518b1b,0x3219c2160fc8d76cb,0xcfce7a39cb9afc6801,0x330261295b1d917443,0xe639c960129521de5b,0xd2f392f3da206b801c,0xf2060b48f23c5c3b11,0x4fd03e2b9678b64c47,0xe88968573b903c6848,0x223b23c5780ec08a0e,0x43a1c63d4c1f452972,0x2eba644b3a74ec9022,0xa8040740acd3a7ce7a,0x8f663cedbb663b54eb,0x806e645d4c9c48f64b,0xd5286967cc502636c0,0x780631637adb1ad59c,0x40b64876e044cc4ae7,0xb788f108ed0f2d80ec,0xf7818e31232279143c,0x50f0dd0367b33c8d06,0xfb450f664440fb2de0,0x8f6448b66241bc1231,0xb050d76091afc130d6,0xcebf5ec7b10dd3d9a6,0x843f06ebf5fa1ac6c4,0xf2221a140d8c4034b0,0x100b4f0d00321b47be,0x87c40806f3960fc680,0x358d740281ad9c210f,0x89accf0269bc6fb5c0,0xaf83e599ad8081aec0,0x9a8acc8c9accf23279,0x5e01a1589e078f15c8,0xbca0ee2781e15d81e3,0x5c9adc0f1af8897f44,0xdfc6bc8b7a9e6bccd6,0xf2fe4d33876c89af02,0x8816f777760f809996,0x61f0fa61f0f89adb31,0x4cb79133cd7c444b7a,0xb003f6fd3de72e79ac,0x2bf0df15e0696007c,0x7c8dbc87763c0e0ae3,0x5b0eec0407752223bc,0x9d457c1b01599e1b81,0xe78ad33b07d93003f1,0xbc561f3c099e6be02d,0x863fb1597f64b8f9ef,0xed0031c0153c57de1b,0xb915881535f86f5f9a,0x44200226be01bde6,0x26be85b6089ef9a74e,0xccf72c800ec103df82,0xb444a7e5c69f804d4f,0x885d11ce10894fd857,0x67fc5987e28a06fa9f,0x9f96459c885dee0044,0xc8b6c427be79871099,0x8f3a805884d7e088cf,0x2a3a44dcf969d3b640,0x47782273e02bda]) (by decide+kernel)
def stopd8_1:=stops 40 [0x82fe804397e10f78bf,0x2f66e9fc86246e843c,0x185ecbf17b14578624,0xbf17b0a327c30bd93e,0x2631f8913197d405ec,0x3b43121476862428ef,0x848bfa04851de4855e,0xfc302247eb60448f98,0x50247db60c48fd5451,0xfd12f245f9af922fdb,0x4cc913f26e3f862480,0x9283f561227d6122fc,0xbd0c48fea04941f618,0xfc3128c7f862558fe1,0x4af1ba1895e3f49462,0xd0c48fc2030c48fd0c,0x62558fc1b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 1275 520 [0x2a3a45d9e8f47b0162,0x658d60e23a21a42bda,0x9a74e0130402ce583b,0x423a80790d636c421b,0x3226cf1679e2cb0e80,0xe2136402e8f202d90c,0x35c4348b6c421b9a74,0x6c6361a007b24478d3,0xde2d97d103df82078,0x3d98c5cf70060c8114,0xb607bf074363180d00,0x28786e81b3d91e468,0x83b968b6583623d96f,0x4c3480a0ed06b448f6,0x6e47217ef0354e45c7,0xa0ee724440ca5dc89,0x88163318d96c0ca5d4,0xc0c62e796fcf70078c,0xec0183d906804d9009,0xc2bf8157e22a3a0110,0x796edb6316b59de046,0x81100a4aa01e888af2,0x18f46a14d543ca2e25,0x1bc1209a287b622aff,0xd8b65a3d93226e6e4,0x669a00483440f1bc11,0x213218707bb0357f6f,0x45b068619990c3d0d6,0xe44434281b18806964,0xd002a1ae46097ef7d,0x6a0487542137c3631b,0xa784244204026c843c,0x98688134d2ce500a06,0x7073cd8269a9806a69,0x2e108150b916f81441,0x1f7f700390fc100395,0x1ee5916da245bec1c2,0x600896fb6bd52f54b8,0x1e75a0359c888079d,0xe2bc03cea050676f02,0x983f07a800f4443cea,0xb07e0f7bb040a535da,0x9159cb076081efd59c,0x53ed76b7efeec9f7b,0xc44b8b131100b4a99e,0x5b54cb65e9e0402d6a,0x1712758c582aae888,0x49d493a8118e044c36,0x5ae2028baa2cf41fa2,0x8c5894aabd5ea17129,0x40db109ae39e800fc1,0xb885d479c983afafc1,0xd884d7688859240266,0x181f244075f5d88986,0xa880c7b5c45781ae45,0xd76088590e1ce17086,0x88120af3870ec6d884,0xb8945955001d00ebeb,0xfa9b5c43606bd56be,0xbdea983e72c1f2a043,0xc427b842e15506740b,0xfdda83885dee004c36,0x80415788a7daec6fd,0xbbc37256044105533c,0xc970231f8fb06d0150,0xb1ed0360aa0d522a64,0x35fa802e8e73c08c06,0x8de70e1cc178c595f1,0xc87222daf90ee4529e,0xd81ae85161ea9b5c4a,0xac052d1ccea444d752,0x11305c08abe044833e,0x8adff22201a151225b,0x46345b035d40806855,0x4d9122c40d5a8808b1,0x240d481af1011dff0f,0xf4481a90358c768a7a,0x5b0fd1206a40d5a83,0xeb7db20058a316206a,0x305c2160fd4d760f07,0x6bd76b801d7d7e0f07,0xefc10331335cc8f066,0xf78981e07bf0698881,0x478f4760e3dae05bf7,0x842c1ef3986f0721a0,0x3de3878e1c00f03de3,0x652459035c212cc0f0,0x1305c3c9294f59cd31,0xb67adf10aab83c78ec,0xe4ffa048b7f39b7c80,0x5294e5cb84201555,0x15554fe9fc40a7f4fe,0xe8058993fdbb6d6fd3,0x245298c483402523da,0x2444d732d81afd4c1a,0x702e605304781762b3,0xd4081c0b8913ff5220,0x621a6050cc6345b03d,0xd60fb2245b2d1ed7b0,0x647b03dd0081efc160,0xf0432e2c4c1e7b5c4b,0x7398c75faf0031149a,0x881e0f03de391076cc,0x88221729355031149a,0x343332206c2935b76c,0xf7b03de3878e1dcf3c,0x1ee034b43d8069ff]) (by decide+kernel)
def stopd8_2:=stops 40 [0xe89886247e868848fd,0x3f43128c7e86242aa7,0x41fa2861891bb40312,0x72723f862520dd0c4a,0x245d89f922fc4f4917,0x5e9fdde2f4fec7f13f,0x5865fd02578fd3fb24,0xe5e9fe922f64ec7f24,0xf8dc922f64f47f247f,0x7ea8e3ff8245ef8245,0xaf218bf5771fc32bb9,0xc17a27e12e5d8fd8fe,0xb17d5ec7f93f1fc25f,0x62fca08ee51228af57,0x17d0cf2bc274515f28,0x5f433c8f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 1029 524 [0x43874a4387e24b07aa,0xf722c87c861e2a6bb2,0x189ee9fc3f04ba45c0,0x70860b41dab5faf0ec,0x6d81af55efeed6c0f,0xe0eb2facbc7a983c40,0x3f16b2facb8051d829,0x5eb880a4ff5410c168,0x9a6dacbf5bce482ed6,0x20c322ce43870c360e,0x21091402ef7aa60f92,0x41c42ef722435c4200,0x92c7893ed7637efeed,0xf27f0e1eab318b6421,0x5bfe1c21a2e7ab8a1a,0x97286a9fd3fb132435,0xa7f4fe51e38429484a,0x3fa7fa0f41c212ca1a,0x7c9fc21b287aa0fd6d,0x35939cf1307e26cdbb,0xda10803500ec1bc1d4,0x7c3400f6480e44d700,0x70a0078dea03c34213,0x21d2b0700281b65b08,0x1006801db218644064,0xbb86b0788c34420022,0xadff1283703c4c1a46,0x595084ca2280256558,0x100aca981bff50201,0x6c02b2bc1035c21b2b,0xa0d42387b10d53c099,0x8fc7d83680a86d1e5b,0x360aa0d502a67b3801,0x5be0136400a86b96d0,0x2a43503601116f8942,0x6dbb681016fb0130d3,0xee1b6fdbec4d92032c,0xbc35a94cee703dc7e3,0x7b02df43d81ef4441d,0xe04037c7c8d06dbb66,0xa13786d4a6f08837a9,0xb00df81006f7084f02,0x786dcf0def02a111e1,0x36a98201019602a1b4,0xe2035c0344270d2090,0x9e2e0f922002d6f801,0x6213df3086aa4081ef,0xb7bb1bed7103dee81b,0xde3c0a1e7b10d33c0,0x60aa0d503e1a6058ae,0x89943c8a86b96d03,0x81a82301ac7b6f3c34,0x3da0681e450f3da86c,0x70231f8fb06d0180d6,0x80d63da06c154786e6,0x10b47c437a8c260899,0xfd441bd5d960899bce,0x8c81ae67b03dd8081e,0xb86dbf6fb5364024a4,0x843c563359c0f71f8f,0xe87b03dedfaa0e0786,0xa2781a0db76ccf605b,0xd0ad11ece68448342,0xa15b7e5b0874a07910,0x27b00d22b8880fa221,0xd4207f1bd461ad4a06,0xd8298ca69f1ad401a,0x1c06c1e5686b1547b6,0x7811e450851f1ea100,0x8198e801f9d6c81400,0x1004fc0425672990e8,0xf984fa9401694213f0,0x4ace402409fef0dc82,0x827cc2e2982009f208,0xc1004fc84e13f4786c,0xa3c36413f8118cfe72,0xa209f608027f82709f,0x86b84fe1e1b309f33c,0xd63c76a5a81b6795a7,0x48efade37ca03c5732,0xfc78ac0f02879691e1,0x8afc9515f84c14078a,0x64781015d056879407,0x6ca7a7d1e6bef15dcd,0x1410f9732561e1b66b,0x3282202e9e2b2284ca,0x99410f960a03c57e0d,0x71bd41109505622b]) (by decide+kernel)
def stopd8_3:=stops 40 [0xd0a90cf23c2a433caf,0x95e19e18af0cf0d00e,0x604afa019e57867851,0xd00dd17d0a927c33c,0x49ae01b64d700bb17d,0x5486806e8be8a23c5f,0x13e15218bf0a914578,0xd04bf0a90a327c2a43,0xa01524fd00a92fc2a4,0x4f8548a23c2a46049f,0x77854ca293e152682,0x7a01da185403b430a8,0xd1fb0c5fd01500ef15,0x17a3f700bd1fb0d00f,0x1a01fa1a2403f47ec3,0xf13f805dd00d00fd0d,0xbb9491ffc402f651c7,0x57e80]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 1084 543 [0x2294f786bd0f2b0f0d,0xafb280f15cc348ab0d,0x80f78fc0c98afd56c1,0x6f577b83c34b00d42,0x6bc4354a03d8869098,0x96f003e26bc0b789e,0x16f22830c8a32de65,0x9912de25516f213cf5,0x6844450f87faa00fd2,0x4f0da1e2b12b057a78,0x14e678f3c575e548ac,0xac0f0d6f1584465ac8,0x2939a93c3688ca1e78,0x5ca94a5a81ac5099af,0x8a203245b41a650448,0xcf0d0ce07b8fc7d035,0x35a80cb1407be37a9,0x1f70dce98ba80c81ee,0x44850329032581ee3f,0xa687b40d82bc3684c8,0x6844a5a62ea03341a9,0x890ad92c0f71f8fb8,0xac980481b05786d099,0x3733580afa5b60bf41,0x496c844e50898a067c,0x36a8cf7c68958786b1,0xe5a0781806a1ac00c8,0x988190c3335f1401b1,0x6a60642282e86f269f,0x80405001e047914878,0xd50f0361d03da8e906,0x198bad58a6c88180ba,0xbad54a0175aa159cb0,0xa53202eb543588188,0xe1a479ed8342292d66,0x15de1a86b03d906f94,0x3a27b20d229bd90ee,0x1e67b20d73cad0d6f7,0x4cf531191e41b40101,0xea23015eacb0739084,0xa9a689e79411414024,0x9849d4c602a47b0180,0xa732030150131180a,0x6b79ed83680cbffd64,0xafe0601a02721ba530,0xd4d308aca86bc861f0,0x90873908739eae5700,0x8aca012b51181af509,0x3095a98c0d73963ca0,0x8c0d7bd80c0d4d344a,0xfeb2053990181a8098,0x829835bcf6c1b4065f,0x2ff18806809c86d019,0x773dc81b1ba9af89b3,0xcbfb7b235e7cd7d967,0x1b67b3760d62ce480c,0xb4a9a611614837cf62,0xf44435303226b00d08,0x6de45036409f752231,0x8c0a5754d3b3c350f,0x392220d009b29e9f90,0xd335905c6a0411417,0x612ffd00469a4426b3,0x4207f13e450844f93e,0x27c0a403f89fea033d,0x5ffce534f89f22882e,0x898b9c998fd880340a,0xbe340a103f8dea90d0,0xa64820329a7c681487,0x481bc786d0f0d089cb,0x5c4f8855501004fb78,0x37c4f984013e415500,0xfeff308387009027f8,0xffeff62cc734c96aef,0xdff1e3f0422c29515e,0x456bf5e1171402a2bd,0xabbffbff93effeff8e,0x127f0292d1d34fbbfe,0x8e94f47272b5494d53,0x880fe272b4d1f318c7,0x116943c9ca93952202,0x840f272a4e569a3842,0xa00aa89b29a7c4e55a,0x1b551c0aa0d4a48340,0xca69b1a6cd806d0842,0x1ee3f1f70dce98ba80,0x684c84525032903258,0x341a9a687b40d82bc3,0x2a8f6c1a652539ea73,0x66c354a40d828df0d1,0x92c0f71f8fa06b1440,0x6633e4786bff819481,0xf080766781b0d9294f,0x8427815094f3cb603b,0x28521bc1de0101da]) (by decide+kernel)
def stopd8_4:=stops 40 [0x72fcafe417618afcbf,0x8197e20778bf10308,0x9f0c2065f881a82fc1,0x64f88185193e1840c,0xa25c2fc40c6049fa02,0x70bf133b84f8dfdc2f,0x7f50b8a0fb59709f59,0xae463fee562f835cac,0xc2ecb2ee17d72317e1,0xfe52c7f13fb85d89ed,0xbe2e17e37370bd94d1,0x201b85f4a78ffe2e17,0xb2bc756e17a4ef70bd,0x84317a34228af1a10f,0x195f40684bb9511fc6,0xafa3f87d8d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 1000 559 [0x814a78b39009d75c2,0x9c89829488403a0155,0xb13ae920101d02b34e,0x6e109e053e76ddb013,0x72a1696f8987780407,0x68b6bda310d109a25e,0x20458d235c8241dd0d,0x463e3c48861f45077b,0xa133a46b9040479046,0x1081d8840e79804eba,0xe61165c101d40203a0,0x25d3a7008c888e911a,0x7448969d3985ce8014,0xc02e750080e904645d,0x1c7c7b11e7cf40b9d2,0x23d8241de37f6448a0,0x2d80d89c744211d620,0xf0e1fa2c0601a95803,0xd4aa74ec1e28c4de6,0x8f2d939e7cf621030,0x3bd110d5ac5882160c,0xc22cc20d820c3235e0,0x379046f37a8401bfb,0xc7a89e1506c0f7708,0x973804018f580aa420,0x1b00c7ad0406b9e740,0x6fc0803791e117e846,0xf125261586f8de6100,0x125241106fea800e79,0xe2f7f7003687009f39,0x4437e26ba16da261bf,0xa850796e857e02af80,0x201bc48b78401bf00,0xbe7f4529323c1becf,0x6ce5d14a488f6b804a,0xae2035e826d7b43a11,0xd12dc889aea5b035c0,0xa8912f888068558096,0x280346a451129100d1,0x84a8b84318d16c0d73,0x4a442335f83c1f8df9,0xec6b801d7d7e0c6722,0xe06440fa3fb811f838,0x3c0f78e44c1df389a,0x1076db1c0d70848d71,0x6f3a01aba01a1e2bb,0x505740df2b901e07bf,0x4fe9d29084024979eb,0xfcb2e37fc1ca3c74e9,0x2098dff0120dfc05c6,0x88137e6ff8319c8929,0x2c804c6fc8366fcdf,0x86c0f7e203c57b095d,0xf102de1006fc02a177,0xc1668237e1b13c0806,0xa109f39171be0200de,0xf13c3607bc8401bc02,0x220de678100dfc1386,0x4d9e37b85e1bc0f2bc,0x37c8401bccf08037b0,0x9e1006fc02a111e1be,0x6f10b837d9e040379,0x67224a442ef70084c8,0x3dcc26f710ad0e013,0xe37904deea1b03dd82,0xce45c6f808037b04d9,0x607bc8401bc422c425,0x4011f533c0b86f13c3,0x2a119e796c023ea278,0xa141e5b6f15f4257c0,0xd81c0b911d0b817c02,0x510ba8026294213cf2,0x54f02013b5203a113b,0x50f2df3c270d804ed,0x72d23c8978463bc85c,0x463bc85a058d645bd1,0x1d12b3980804dabc78,0x6ad21e1009b550ae20,0x9e5404023b513c2713,0xc2311daa9e1b311dac,0x3603bc09c76c100efb,0xc2015d8f03c463b13c,0x11556f0381581f2d53,0xa1779e5b008aab7840,0]) (by decide+kernel)
def stopd8_5:=stops 40 [0x3465f8a1a32bd52c7f,0xbc68ef17a1868cbd0c,0x3bc8a43ecaf57f0fb2,0x2bd307dc83ac3260fb,0x83ecaf0fb4057b60fb,0x1f6146578bf87d95e1,0xaf1430fb2bc3eef15e,0xc8025fca98fe1f720,0x91457caa8fe80378bf,0x7c311493e188a4bf22,0x30a3bc8147e2290a32,0xa61520eba09851d619,0xd2b65fcac8ff2ae3f,0xa9a5fac08feb0218bf,0xba01931f6195f4bf0c,0xd1fc326906d864d20f,0x95]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 909 574 [0x582085b2c100535782,0xbc365f101af4110535,0xf9691e100aec78150,0x85dee011994a44f0ac,0x750bdfdcc20ce44948,0xfb5c4b64101ee8040f,0x7af78463d6824a5024,0xeba1baae203df4200c,0x5d0be842781108c31,0x3cb54f088f0d81d0bd,0x78561a4668101e7814,0xd903c0a1e1ba06cf66,0x12002d96243d804007,0x47443580b64241ac4c,0xa1bde78469a1013b66,0xaccf0bb20058f0d002,0xf03c78ae44d4566149,0xbf8576078d78150ac4,0x9af02dfc6bc8b799e6,0x9996fcd3f279a76c8,0x35b6534c0b7bbbbb10,0x3cd7c1096f4c893221,0xfa1672e79ac4cb7813,0x86f8af0373008b00ad,0xbc87763c0e0ad3815f,0x7760203ba8111df80d,0xc3e78133cd7c140ad8,0x2535f04a2b63c0f78a,0x63b62d00def35c8ac4,0xa111e1b51dd0ae6785,0x10d00aa98380162132,0xd6241d90d60dbc8983,0xe2ec805c1c90ef0711,0x21a0135019e0a0e819,0xac0b1a433fc6916da2,0x81a078143cf6a1a206,0xe036e1ec0f09435cb6,0xb1364c2ec81e058f0d,0x809cf683ad9aa60f9c,0xa402c4e3a61a40408f,0x4028ebde04a3af781a,0xa3aa81023c40e7240,0x339a524058c84365b0,0x6804d35cf2df9ee02d,0x548b92a3b43ca30807,0xc12002d96243da04c5,0xa011193026e6e41ac4,0x878a201bc1e34c20f1,0x4f2250db0892ab11a6,0x1188fd83542ef0d8c4,0x6b85bcbe851b0401ae,0x7b2006c348ac3400a8,0x4f0203b33c201d99e0,0xb33c080ed4f08df86c,0x4d950bbc3685378443,0x21ac1b7fbf6c198e80,0x42c90ef0711d6f683b,0x1de230283ad9109d75,0xdbe260a522120ef470,0x40f3c08053d7c2e76d,0x3884d950a8f0d9053d,0xb3c1b7fbf6c198ea5a,0x3891d9d103d0764369,0x483a06402c80e969d,0x1023d428f8f108b38,0x4f2722ec98443a26b9,0x88eb100ea8403b61a9,0x30d6aecf05901dea6c,0x588c74c34409be1ac9,0xd8a843d400433e1e0,0x203b9c90100d8ae010,0x621aa78132d806c578,0x1435bc36278143cf]) (by decide+kernel)
def stopd8_6:=stops 40 [0xd4c5dcaf8fe9900cbb,0xee5847f4d2028cdb13,0x680a3fcb18ff4135e3,0x63fa02a62ed016417,0x145f5851fc304097ab,0xbf0cb065f862d52f56,0x3431457ac38fe1961c,0x91457d03432ed53c7f,0x6f1f74062bcd147f14,0x8e28af9671de5947d5,0xd6185223bcd1c313e6,0xc5f8a9088eba02911,0x5e863452fcd247f349,0x8f3612fe5a47f3e10c,0x8f96b2fcd847f0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 943 575 [0xe07c344a13cf0da3c2,0x81e050f3da86b17243,0x51f8fb06d0150def0d,0x5437bc370551e1a580,0x34d30dd1e1b8785542,0x4415b533c08056d782,0x33c5d9a09037de578,0x807603400885c141d,0x10d33c0b1a01b019f1,0x5e1286e1e5ba0d23c2,0xc0f2bc221da9e04076,0x9fe01009fd9e1784f,0xe8541a879e1696d420,0x2e0603375c0350dd2d,0x75529b5e8066337561,0x57bc0dc66ea0794033,0x28508c65544e0180c6,0x195c2840c4632a4525,0x562b40c07c2bde06e3,0x78a30331f0af9403e1,0x8c0c07c2a1f81c8f85,0xbe0f9f0a99403e1542,0x4626a82440c07c2a86,0xa7030189ab81809228,0xdc626b8508188c4d44,0xc1891e42480e3e3ec0,0xb814c1811e225a9b5e,0x1fcefee2480d243a26,0x7f113c1bbfbbfb0190,0xd011ddfddfda840fe7,0x198eff65181a69f3bf,0xefe4538188effc518,0xb48f22206e3bf81e50,0x2412e9af283bd0143c,0xd59c99ac2422909f64,0x85446baa2167318e73,0x6bab82620242412808,0x442a635d5429294284,0xace44442ae35d5c28c,0xa05f2e23415e4f5640,0xa624ca11a0ac090908,0x3c971a0ac093284682,0xa66bb0246b03cb48f0,0x8b39835e74d7d9090c,0x2d6a234b532b2c1ce4,0x2d6a634b5a12121940,0xd2d6c4994034b5528c,0x489af02de279afe4b8,0x7d14224cb7c1565bd8,0xfc9515d0f280f15f4b,0x3c57e4a8ae8794078a,0x79681e172545743ca0,0x42e40d60642432b848,0xc870f9c9673e78ac24,0x500efa88bfd62024ca,0x78efa88bfd6b048488,0xa22ff5d2805feb5502,0x6594aa6980bfd483be,0x848e5ec848c50914a2,0xcb1ba1af2c9b642432,0xb20b95b9ed020910b9,0x324b5589b5f1472e6,0xe2b13c3642f1584845,0xc57204e1a909c7c989,0x28f1f286b03c350f0a,0x8a50f37f37f8c78ed9,0xe624c0fe37f5121084,0x880fe37feae8e6fe6f,0xcf56729a7c6ff5c902,0xc3a886fe21672459,0x4499421bfa7c4848c5,0xdfc0f126187530dfd,0xd070f92cfcfcc73c97,0xc84801091cbdcbc7c7,0xcb811e425a9bb97023,0xdab806921de0e23add,0xae0f01d12989c0c04,0x6e26d5b2b285009b55,0xdd58f2ac0c056ebde0,0x8840dc56eb8518198a,0x881ef4040f7e0b1745,0x7dae207dfdda2c1c4,0x33142ada9f8b39ec46,0x1efc17031142ab0130,0x9050aa61b01d60fc18,0x9910010c300830e1f8,0x7f70224101ef4101ef,0x2281bf]) (by decide+kernel)
def stopd8_7:=stops 40 [0x11e5e8608f2fe5b47f,0x847de2f423c28cbf0c,0xf8ffcb797e3fe6c25f,0x61ff27c30ff97f2e23,0xfc7fef17e3fe1464f8,0x31b097eb123fac4862,0x9ea42ee5d47f9731fc,0xa3bc7f5217d2ee3f8,0x5e3b489430a3b48943,0x52f657cbc8a2bc8945,0x23cd2c511e69628af1,0x1457d022514778a97d,0xe604515e43a28af97f,0x430618a3b430618a3b,0xe80618a3bc30c55e3b,0x28ef14aa6579878a2b,0xe7a028eb0e70c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 1013 584 [0xd50886a4403c6a6781,0xfa221e3533cf2d8078,0x60ed1e0c0f7ea30940,0x207bb5307e8fbfba11,0x8f6bf5b60e2440f740,0x31138ac5a821e2603,0x6027156038c58a310,0xeb530607be6c9f34ee,0x36138adbb64540100,0x2830c020c387405f1,0x44c203de8203df322,0x4f031ed702d985efee,0xa891c99100f2ac010c,0xc5d110f2a91e5b00f2,0xf1e213458808f109a3,0xc6c40c08f009839051,0x8f2021e7e79718885,0xf8f1221e7e7b63f68c,0x1a85152d811e411918,0xf544f08027aa615004,0xf6f084f0d81ef61004,0x8f20aa9838917038f8,0xe3a2244758808f6080,0xfd160300e8a89e06c4,0xe8aa74ec9e2689070,0xc08fcd93e79ec91030,0x77a221d158b242160,0xf0b33121b0418646bc,0x42009f9854a1004fc4,0x5d10cf1890541b035d,0x187d1e8f2021e7e780,0x41011e412118f8f322,0xa01706ebaa06ce91ae,0x41de8eeba215181e83,0xb9d700e380e801303,0x4e607f2e75e0f15818,0xb18c8198b9d729f8ad,0xb1101f120b9d4c3603,0x7e0e3e3c40da2c1a0e,0x4321de0e23ac198eb0,0xbc2209f99e04027fc4,0x41219482fa84de1b52,0xec2009f99e1004fc02,0x8027f8054223c37c4f,0x8df86fbc0804fccf0,0xe2c4c4403c6a67815,0x3c6a279e5b00f1aa11,0xbb010cec455f00f444,0x776f744445783cb742,0xdcd64de6b009a307be,0xd8b7e1ec0d66edec30,0x5bcb4d32d8880fdf9e,0xb81ec8b7bbbbb1009f,0xc6de444b7a607b0359,0xeee064f6a3bb9ed48,0x2879691e05c57efdb,0x56c781b35b1288fdcf,0x40f03e15d81f2db0a8,0xf618666be280363cb,0x11ac8b7b7be4d3fdc4,0x1e96f81996f4c0f659,0x6e65bfda699686bf6c,0xa05cd66f25b60be078,0xf4f6f6805cf666b6f6,0x39c80d6dec8844c424,0x571c7bcb48f22afc56,0xd705a4791e3c57a458,0x7c9fde064d65c589bc,0xc9689e6bb3d81e440d,0xdfdfb12287be7733c0,0x4dcddbd99acc250301,0xec8d65e6bef6eeeec4,0xf13db109ed80f4b7b9,0x7969a65901b79eedf6,0x13c8896f4c0f646beb,0x2c7b41ddc0a8eee7b,0x137b4d313dd01e778,0xa1ecc569e9a644226,0xd78050f2d23c0e8ac8,0xbb1e060d65a6be22cc,0x1ddc0f96e912e2c463,0xf742b23d99acb11324,0x65a658899e74cb40a0,0x6426be268901af898d,0x2111e7b2f09959bb11,0x61e2b4cf]) (by decide+kernel)
def stopd8_8:=stops 40 [0x5eaae28af0e71520eb,0x714578a9852be60c51,0x23228eb0c23228ef98,0xd0428ef1191520eba0,0x7d628af34d14a0ef34,0xa57cc58a2bc54c495e,0x54c895f31e28af1531,0x8ef1532a57cc98a2bc,0x8ef26f14a0ef044de2,0x8af26f1578ef0c4de2,0xb18a2bc507095e59a2,0x7782c028ef14456579,0xaf1de1b00a3bf00a50,0xc764515eb1628afc02,0xecef58f1457ac68a2b,0x80ed14a06ecef04286,0xe20a2bc10a50758214,0xa4072b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 863 592 [0xf03e7b6f0a3b138dc2,0x116e121e5a078582b6,0x791f3c5612b1480d60,0xf3c5702742b8e3c5a4,0xf15f1aec2a15b1e040,0x23cd625b1b9ec0f0a0,0xded9363df04a78192d,0x5b013737515b264026,0xf784daf8a24e6b2099,0xae8f7a2b8c44f2283d,0xc9ae0f6c7851c04c78,0x7c4e2bb400f150163d,0xe6b1093c93315a0165,0x2e884ae52898ae0089,0xba01515b4425829440,0x8f2d23c0d8d69fc423,0xb45e4d3c2592b6480d,0x6eeeeec49a761ba784,0x3e5ba4603763c0f78,0x3c4243cb48f0bbc377,0xf3c56023f6264f893d,0xf96f784de6b12d8e02,0x7c048f2d23c8d0afc0,0xe5b6111e2be2d6f3c5,0xe048f2d23c26f15c05,0x612d94993e084f15c9,0xb409cf15e96d84afc5,0x8844d3d3c899598402,0xc881ac82135d0ac04d,0x5c2945894d76db1009,0x2b122cafa202b0082,0x806c7b615a1ec884d7,0xae2e2bf7ec8bdfb122,0x101ed5ab64c85718a8,0xe7b3090d607b00ba24,0x2d23c880ada382b322,0x1716f0463bc85c050f,0x5caf0179691e100aec,0x278ae4f02879689e78,0xbc2911f84ba5260f04,0x9048fd7c2e5760bcb7,0x1af904005880091af,0x8905dafc620136be01,0xe7c0091cf804647b5f,0xa28ed48825e2944026,0x6e7e2073e413440e7d,0xc82023e45cff3fc162,0xd10b3922ce408b121e,0xd228c78de280d10310,0xcf17640232269ac100,0x35a2d1f628b1a0040,0x589a269a4521a41344,0xe1ad837a02879691e4,0x8ae186079691e07c1b,0x6e9e13017893c25f2c,0xb48f080f0de2c410d8,0x78ad8f35d8ac8b78ac,0xf127a7884879691e13,0xab522f3c56023f6260,0x22159814f4f2002212,0x2b8b0ac4080ac4d7c4,0x4aa4518f104c258f17,0x15a01515a791181625,0x56204856d10988a513,0x6e078d72150aed613e,0x78d7247077b584f85,0x3ed4f4fe0fe8d7c9ee,0x8fd04d3d3e34f4d3b5,0x223f50394f8b27f100,0x847e1319593811f904,0xbb3c0e08ff5eb2277d,0x19e6b803c6bb029e46]) (by decide+kernel)
def stopd8_9:=stops 40 [0x3bdb021476b60428eb,0x51dc0850519de1810a,0x23f3b836c515cd836c,0xc2941dad85203adb0a,0xb5b061476b60c28ef6,0x20eb6d4051d6d855e3,0x29644af35f1457b615,0x758978a2bc50aa95e,0x2901de294203b45284,0xc55e4076861480ed0c,0x678998a50778a4092b,0xa0ef13314478998a50,0xd60a2bd60a5067ac14,0x519de185283bd60a23,0x5120eba02941d62940,0x3ef14779f68614778a,0x30aac7786087147786,0x1a20a3bc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 1107 612 [0xcb50203bb91535b791,0xb6f0b4772e4d639c04,0x3e78acb013515b84a6,0xefbbec1d7ad40b6b80,0x4c9e59377c4d661726,0x35967335a7a7960264,0x9927a79009b8446b21,0x5884cacc2215a79108,0x914359121ad0560059,0x15c89b0ae38c64d607,0x9ac057c2d015dcb78f,0x1a5b11602b2e39c979,0xf8f15c89e9e2bb708f,0x56e45dfc7723c2b644,0x9e2bb2259311b644f8,0x61f4573a91677a2327,0xb2e25809de74cb6265,0xaf8804c9077e2bce66,0x215b78403b9b9bb101,0x2b2c822c8ac56f9d82,0x4dc0f13f1597213262,0xf3c5739e31515f0424,0x8ae33b0402b33c2376,0xc4f8f15a7a790440bd,0x2b7ce44a6b13c23723,0x560785de2b0ce46276,0x403b8041884a2bc088,0x231811b408d9e2b880,0x22c07757635da04630,0xbb4028f0223c0f1af8,0x3c2815f01e35e0566,0x24f22d42115e0442b,0x245d936f3c565901ac,0x1a1dd4889e3b8e7f13,0x203cf35902ec9f3bb9,0xf266e6ee139e2b708b,0xc10e722637535bbeef,0xd65a65984cacc2656,0x8acdcde82435921ac9,0x65904a2b4088572177,0xc4d857de07056dac45,0x57c87713c0c9e2b80a,0x3afcd6c078d76455f,0x587768abe512c94778,0xe6b013d93013d8d6e0,0x6bb22af86721dc4f02,0x9b47c0d7c9f26b703c,0xa1b99ad43730281ba0,0x3ba910ce4a6be2523,0x35f2788eee05dddfa2,0x33c63d9f8889ac04f6,0xf35a1101df48c1acdc,0xc6d2c48b2bea6b64fe,0x8b9462046d5013b4b8,0x25c6392fa284b94629,0x2e518a12e42471510b,0xab1269f1462197189d,0xa7c625946258672239,0xa08fcc8eea9e9fc9a7,0x95f323baa69a7a7a69,0xe8811ed404cb896045,0xcf15ce247f50025c4b,0x3c88febf9d3325d934,0x6b00908991fd53d34d,0x8b3ba115ced9e2c6e6,0x1ad3d3cb228c5dddc4,0x13408c178909acb897,0x3944c566058774f221,0x8f2b002cae3cee045b,0xec59313fda69b6be26,0x60fd3d3d8a047e6fc9,0xf1288ff83c4823f013,0x89e9910e7311f96027,0xf014f4f13c4c447e98,0x8d60068d7604dcdfb5,0xec8b781ed83f7ec80e,0x31eb7969a65804c1b9,0x34cb8b7bb7dbc42e0e,0xde87bb7dbd9362dfed,0x47ade5a69fb6220332,0xf5bcb4d32c898323db,0xdf6f64dbddbede4518,0xe40213da01c695f7ee,0x116c1ac1c6221a5a69,0xcd358201a4518f1a59,0x9a79e0c426cc795f7e,0x21b658333dc8190696,0xc78d2c88bce4310d0f,0xe2efbbe69ac100d228,0xd674fb3a7ec32e25fe,0x1ca69d7fd7fca2f3cb,0xf617232a499c9f3c73,0xabfedf96c4006bfebf,0xa7a79674cb4cb2264f,0xb92a2e4b4ba69f57f,0x5ff5fe991275ff5fe5,0x15ff5fe9a7]) (by decide+kernel)
def stopd8_10:=stops 40 [0xde26228af1310c28ef,0x8af0c2a31de1850aa9,0x30abc67861578ef151,0xf4030a3bc5fc30a33c,0xcf0c2a41de28618519,0xcaf5931457861520,0x789e8a2ac4f4515e29,0x5199e27e28ab13f145,0x4515e2a405199e2af0,0xe80abc77a058a2bd65,0x20cf1458657acb8a2b,0xd14578a1d01467d015,0xb46e4515e28ffcaf3f,0xf81456f814578dc8a2,0x2cc8a90770a9030267,0xaf20114571008a9077,0xbb2bc754515e4ee28,0x2cd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 1005 666 [0x32d32d8995a84cae02,0xaf89932535a7a76ff9,0xacdcdd880d7c4c9901,0x789a8acc293581e101,0x7d32c8830c8213c56a,0x681272e62b2d34ddf7,0x8cd65a65904cac4265,0x6398fbf71235901ac8,0xfddf7ce6e6e5c482cc,0x787a02e84b979e4f87,0xd22f5cb922e9962e98,0x2a599cbf3a698ff8ff,0x67220847fc7ffa1725,0x7c3fe59d33ce9a7a7c,0x8ffa72e4a4b93a2e9a,0xe3fe5e9a65a64498ff,0x4f6264f8b27dac9e3f,0xf62a11f9b9bf278059,0x8fd04d83f57d5f4f4,0xb2e027f1088fcc0f10,0x2c84f035915bf311fa,0x80ee6450d79522223f,0x6e6f66b6cf45dddc48,0xbbf91935806f244cd6,0xfc881e6b373711de88,0xd0d79cc62a3bc1121d,0x56e132ba09cf359712,0x7009931093d3ddf626,0x444277d34f95a7a7ae,0x315a662b4c0567cbf1,0xce421535d01235b781,0xb220c320a8f3596c6b,0x4ddf77f9357d497e4c,0x100ad42415ee764cb6,0x8cd6b9d37cec12b566,0xc350202b3359111ac8,0xadbc0f79ad5f525c84,0xe86b6ce2264426bc03,0x15c84a6b23c2b35b72,0xa856c781ef15c9e6b5,0xde2b213915884a6bb0,0xae320ad5094d68784,0x6e826d1f13cf15f89b,0x6e66b50dcb622c00a0,0xa7a8acbc2015a1e168,0x3c37011ff1727f127,0x17b2f64d1f11597e2b,0x449ea1b80592ca06e0,0x376cf130dc33e06e9e,0x922cee478100dc44d4,0xe420ce444270129e6b,0xcd62109aec2d7e6b17,0xcd722b30a4d60785af,0xbb0226b03c089e2b53,0xd6c49e9f86b3740206,0x4f4c0290206be4f33c,0x995b8406b4f4d3e26,0xb13591326444055ab3,0x88d8acc8c9ac0f23a2,0x566e61327e84de78ac,0xad217a15a0402b90b4,0x1afc2315f1be04a78,0xad0d7e138adbcd6c1,0x4d64781a159681689f,0xbd9ac837c35b86fa04,0x1df4887190dd8f0321,0x8791c0df4d681ba911,0x5906f86b70dfc888ee,0x281ba09b47cdfc37c3,0x34da3fa1b99ad43730,0x22f7ec8bdfb4d3f7ed,0x1ce48b3940dc04fdfb,0x34f4f80dc42ce48b2c,0xf4fe24f4fb0dd3d3f9,0x2f64d1f10dd313c374,0xea1b80592ca06e017b,0x73b1086e5e06e9e449,0x79ae4283c5619d3a08,0xd8233c57afcd76b046,0x82d7e6b8ec2ef35c8a,0x6806f79ae4562129af,0xb6733580af85a02bb9,0x4547723c898ac0d79c,0xef35ae721de4080ef2,0x6b23c0c9af3d157d5f,0x49f26b3770206bd022,0xe5aa785a6b245f0d7c,0x38231de42e2da1]) (by decide+kernel)
def stopd8_11:=stops 40 [0x5f85d87095e59a18bd,0x85417e08384bd041c2,0xbd0c1c25f870a82f43,0xde2f4386f17e18384,0xe65f017e6c61765787,0xc4bf99bc05fe09992f,0xe4e23f85d91595f809,0x905d915de2fc311597,0x76a0ef05802ecef22b,0x7778ef0d802ecefc01,0xdb05d95e082ecafc01,0xecaf0bb505785da02b,0xd00bb2bc2eef15e182,0x5f82c0a0fb0bb9057,0xb60580fbc080e5fc4c,0x12fc04fccf8ff33a3f,0x605080fb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 1062 688 [0x808f12b39608027f02,0x6b84fa1e1b009f42b8,0xf01796a9e100aec171,0x440040d7c0089e101a,0x3dcc0fbfbd0407be6,0x20bbdc8203dcb08542,0x456bc122b540a8c2aa,0x115aa8407b90678080,0xf5500957528a84e1b0,0x97fa801008b28a04cb,0xc439c40aff55feae47,0x459cc22ca2c1be5fea,0x260ab411645a0403a,0x5d92f098f0d80c156,0xad0e010645542177b8,0x13076203dd42f7f700,0xbb5d8d961c390407bb,0xbc422f4237c05c6f50,0xdfc1b1cfc4047e8401,0x221747b5d40f640240,0x1ae611bcdf2440d700,0x3d42033110d8e72e88,0x806fa08dfa10e7e202,0xc9e5b43cb7cf090f0d,0x82002c40044d7c4f15,0x7502035f42db04474,0xd202473e017479d408,0xd209abb9f0d3a730b9,0x53f61d039f015ed111,0x129f904045a9ff1357,0xffa9fc04053f615ed1,0x7108867e21333f8b18,0x130722e67ec13080d,0x33fe22c8995ea89ae,0xc2615c33935bf08c36,0x9fb3fd0b95d82f2d53,0x1cc57ebc3b67ecff89,0x7ea23b008212e0f106,0x3961f82a3be2b45c05,0x1061f155384de3b2d8,0x915508443a39c39351,0x223ac403aa13ae9841,0x84241704b2e0a54759,0x6ff6ff6a20b82c33f6,0xa033fc4ebac110e8e7,0x80768140ed83078403,0xc02002a1318fc0d750,0xc8748202db1016c8d7,0x8afe77ada0e881c4d7,0xa7ce44740b6473e011,0x18e904c989cf8112d3,0xec487be2103e77adf1,0x9af10d009839307015,0x118afe7783c8ec068,0x9310d022a3a0678bb2,0x3599e5be211d90d209,0xf88b335b16c0d765b1,0x6a2b30a4d66785279a,0xf02a1589e5be3c5722,0xd07713cb7c2bb2df1a,0xe5be35f0af2fe4cdcd,0xe45bccf35e66b2e4d6,0xf933cf9ed90d437e35,0xc1bbbbbb172681b969,0xbb1e5b10dd300dc0d6,0xea2bc477d15e6e6e43,0x8056678502bd35a06,0x58e76264c024cea2be,0xb5f9aed00a3809bcf1,0x1bde6b915884a6bf0,0x8170e1d4080eb2444e,0xa6bf45d74057b44474,0xe4155307003c59e6c4,0x7e73c824ce44c1f891,0x3ac1d8db5a63a6134,0x739f9e01705243bdae,0xb2783d1e807210f16,0x28f8f02db0448f2080,0x12f2a2074a59d335d0,0x985afae42bda226ba1,0x3f68b0466ba5839610,0x36a2784029b560a9fd,0xcf090f0df29b5f0805,0x95d582e0e6c10095d4,0x759084f0d81aede110,0xbde100aad48b932117,0xab54c2435cb6080556,0x19d40e39c2122b0d80,0x57b454d74a631d7222,0x8906f5f5c0]) (by decide+kernel)
def stopd8_12:=stops 40 [0x1505f9f88fe7e2a0bf,0x2678141bf81024bf14,0x809f5980bf598141be,0xb028907dd0c0a0fb59,0x7e1b0563f86f43603f,0xc120df0d82f1bf8231,0x1fdbc7f2cde0bc7f06,0xfd0c178df40bc05fe0,0xc117a3ab80bf277c05,0x17b3423f916ac27c80,0x4637c8b434437c80d4,0xc81a4e862c927c8b43,0xe901cd197a1903c9b0,0x5f8ecaac97e40734a5,0xa82fc764117e3b2ab6,0x66a2a0af35104578ec,0xd3d417e0940dd9f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 1273 707 [0xe9cc2e7400f3fcf811,0x8101d20908baef44b4,0xba3980805aab8108ec,0xe5aaa81540442d5560,0xdb20479d4030111e1b,0xed151d626aee7cb4e9,0xf00ba223bc1139f015,0x1e8f00398c78b39cfc,0xda2247904045292d3d,0xc02e8f479851f1e02b,0x90ce9e8f3a607394e9,0xae80af6888e9040452,0x3e7f44b39744474c0b,0x202294b44877922447,0x74057b4447580922f1,0xbfe2aa60e9488e881e,0x39132bea3a047885f8,0x49109a3f39e013463,0x3d92c503ac463a46b9,0x2e50b9146354445f57,0xe4e64046a88873e791,0x9d3ace84595319ff32,0x7f108bf7cb8c73fa2f,0xff2400fa4b81175446,0x3603ad1755077a2433,0x3a41274fc4c9c067fe,0x44c1f88e90554c1d26,0x276029a35c4211d8ce,0xac42053a702dc40f17,0x189ae213ae816d8223,0xe8198891ec5c1fa3c,0xd832e8f20da1ae607a,0x34897e0e18741a45d1,0xe91ae20798eb070c4,0x43aa16729d3b1081c9,0x4d49d3a52cfe9d3904,0x10b9d7ce44c1f88e90,0x86d9e951d6b74a53a7,0x1c3b914a62d1e22508,0xee58380af68a8e922e,0x8620436221d60f18fb,0x81628f8f402cfed9e1,0x6583816d8263b54213,0x4d121de4a74e217beb,0x9a243a217450740c80,0x7b2c5100d90e806f00,0x9c35296cf44c7783b4,0x36263583a0eb44475a,0x6c111d20800b1081cf,0x890754221d809d750b,0xc1d88c752900391307,0x4801f7d2084d7102c5,0x212398f10114a50740,0xd42b7b7615ed1135c8,0xfd9ffa206b9098c5b5,0xb1081c87628906d9,0xbdfef62db044d7208,0xf7bd8bb5d42035c218,0x91ef60909a0207bf00,0x3de8040f784322500,0x76f0205bd1153dee5b,0x8f5bf26888964440b,0x81e468b7a2139b892c,0xe8102dcc0a09a2205b,0x8064b74f89aa522c5b,0xe84473a62025c8816f,0x303c5be0102df80816,0x3def8f1d92207dfef,0xbf7fbe38092d25b5b0,0x4f7be821ef787925a4,0xdd31d92c0534fbdf49,0xfc1b7b7e0d478e807a,0x6e9e0971e3dbdba408,0xd4034d3eb7ae4d043d,0xc0f7bc0c4f4be4c743,0xa39e3a5259cf3b2440,0xef7a227b164843c1f7,0x600fd6292257be99af,0x1ea1af83ef7a840c0f,0x647a20607ac06de50,0x103df807df4cd789ef,0x644bbc00c60048f7e0,0x7bdcb607bd0081ef08,0xf9d31012e440b7c02a,0x2df00816fa040b7422,0xebe1c3ebe41c3e639e,0xc764801e05d08afbfb,0xf9e61d44b211503de3,0x631ca1ae625908a81e,0xc74a480feb70e1d84e,0x6f6fcff3e51e3a72e3,0x6fc9cf368e10f02e1f,0x7dfdd40996e94b01fd,0x87612c103de3191200,0x811435d2940207be79,0xf1e3a52407b5bb0404,0x4e79b47e8dbdb8910c,0x646bc2d996ee07adc0,0xc2d81e79ae04d9ae8b,0xbb2dd9acb4a6027077,0x8ec6f881023f16ede6,0x437d9245b6880fbd40,0x47b9f11f7af05298c4,0x4b8f1d29103c837d20,0x5b981b7b762241bf00,2]) (by decide+kernel)
def stopd8_13:=stops 40 [0xb27d6281bb37cd3c7f,0x18b3cbf59d0c5eac1b,0xe5f967de2f4316797a,0xd864112fe69c7fa059,0xd48ff10244bf411905,0x6be1224fb60c1226ec,0xa3f86091406ecd58fe,0xdac09127d604897f35,0xf06091ac7f50091507,0x489be12318bf091ac5,0x489be18246b1bd4030,0x4897c1824631be1a20,0xcd78fe4021225f0fe8,0xc1811f22223db6885d,0xb17e181563fc4447d6,0xe08b2cbf0c0a31f60a,0x1b4d895]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 1062 722 [0x532de44f73fd1e7f9f,0xa896e606a8b31262a1,0x25bf25820278970151,0x48678f260b7815981e,0xaf02241bec053a7aae,0xc40dbdb81120dfe4a0,0xe968b259fd296b7637,0x3480e0d50b7612d12c,0x25b8851e31f7fa239d,0x7a225ba89e05c0706a,0x3c340b7415f07f5bf2,0xa51be1a8577b41d22b,0x13d80698163200701a,0xee8040f7e0d06991aa,0x26580f3dae25b23d81,0xda0e89e1a186de1ac4,0x1b86dbb667b01d8c7b,0x96fcf0d002867bc880,0x21aa1020136480a86b,0x344230d40367b00dcc,0x3b33c201db781035c0,0xb1199508df86c4f020,0xd508401a01550016c,0x6c04e01a405074c358,0x4b7de786d1e1679db7,0x47a01cf3e2aa109436,0x6d131d309a3f39ea17,0xf6a1a278111d135d0b,0x45437bc368470223c,0x6d5c896a452cab7854,0xd0403a92c049641009,0x8809d031898af012fa,0x87810107af78483d44,0x43cf621a67818c5c37,0xc27db09435bc366781,0x16a128d590a90251aa,0x5788074b608051ea21,0xf621a67812230d80a4,0xa523c1a678173c369c,0x2cfe0120e8bf17fd1a,0xa46b909222d1f9cf02,0x97e8d5691123d4b663,0xd44897a4405aaac049,0x23cc080b5d78080b5,0xea0549d3e593c6345b,0x35c4275d208c744098,0x3783e72a0661ac4d99,0xc1b8ee48d7103d0748,0x3035f83a1bc1c1e1a,0x7ca74ec501a87b30d0,0xb9d0f8121d90a93a,0x62674436cef044275d,0x810e1f88c77926076a,0x83c9135d40f17bef10,0x9cf065e7bd6251d4a5,0xbc00c453aa9c21cf07,0x10b0683a47b53aade6,0x3bd1114eac4f3876ce,0x16a00355c10c3235e0,0x870fc12f3c40c7c798,0xdadb44c7593c18f8f0,0x96c9cc75b384203ac1,0x9816a10243befa9e80,0xa94842eba10a7e0bae,0xdef3df81e753384263,0x1779efc0a86c1e5b80,0xd93ca23cf0d43cb78,0x519b5aecec364a52d4,0xb3313e0b8104d44766,0xa120aa80ec0a7332e,0x503cae4b0ed00f80ec,0xa4d97f05c0592a22f5,0x3f572c95517aab9514,0xa245d50225c78e6c55,0x2c52098809f05c04fa,0xad40078917d68bea01,0x844feae45f552808be,0x627c170166a88ec0f2,0xed6c21224d11725477,0x89afc78ec122ce4be0,0xb6c1135f202c9d7c00,0xc867e0f6be0048d7ec,0x993f509af84259d839,0xff7f7a0e1e3c711d02,0x93a48acd3a7087c170,0x44d7d3635c00f23deb,0x4b6c1135f20b82c400,0x2ef7c624131f156d7f,0x599e47bdfc5eff7c58,0x71e2b91351599193]) (by decide+kernel)
def stopd8_14:=stops 40 [0x1b65e860db2fe6cc7f,0xee806d9761b778bd0c,0xc10e7fb6584e86dc82,0xfdb06887db6ac5fb60,0x30439fa1723f860b92,0xb60d10f96c1ab1fad8,0xa3f360d20d90c1725e,0x47f9b740579398ef36,0xd0c37e5e861bf2fe6e,0x8627c4bd417637f78b,0xfc356407fac404e897,0x1901761a3203eeb202,0x90d5901fa1821d01fb,0x97e2663be4f868c80f,0x6d505fac1df27d60ef,0x2c1012fc4cc4049f5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 1296 616 [0xe5be0bbcb443780b09,0x5673d16cb444ca86b1,0x22026df18b0621a217,0x41724b8806b1750193,0x6edf25a882e3540f1a,0x237c3402ec90518b1b,0x340231259386805d92,0x280d0b80b626a802e,0x5c5c3402e0d6088f28,0xc1a017648250d03c36,0x86f8d51259386984d5,0xd002de1b4784e1a27,0x8342e02e44a50d2d37,0x511da0417116217097,0xc58579d895d996015f,0xb8ca4403b01301db95,0xe1c2e42870f1d95f10,0xa9fe79c750ba9f8010,0xc57b444a7e1c78e047,0x16e9582453f0e3d4fe,0xf1c3c5037d4ff8848e,0x648012c3dbdea83878,0x5cc5e8f5c1c2e52d07,0x494801e07b901e07b8,0x9cc639481af55efeed,0xb90a05101fd6e1c3d8,0x1f6f6e55574bc63c70,0xd6e0505cc5a68f1896,0x1fd6e0242de2b5081f,0x31d34fadeb92d49488,0xf41731784e42e72f47,0x544b700aca3210a996,0xd40b73282101258108,0x108d60b7a213651908,0xc423a17414884f1e38,0xe9f89d773964fd1636,0xea2804c9c99385d254,0xe41274e5ce806dd742,0x1ad500b31e385d6528,0xe78a3c7a8f1cc36017,0x385a65108d6a9ad52c,0xa85da510848e17614a,0x4e44c6b540366b54d6,0x63c70ba4a9d385dc52,0x6033d511c8a8041761,0x152177979216a14049,0xd41789799fa81ee178,0x5400788e4d52179153,0x8cfd5c726aa244726b,0x791584e42f32916638,0x9385e85012207896e1,0x92c084aa25b8851c8,0x896e2242f22a42d528,0x82dc2f52d89ea1213a,0xda520ba8a079404275,0xca88a8d7a82e029105,0xb5e54ab417a968b00b,0xae02a550131152af17,0xb14cae4a8ae8794078,0x50be0b177770bdca17,0x5f254c8f28c4960177,0x8150ac4f026278bca8,0x688699e078576078d7,0xcb109950d63cf2df79,0xde44c18868859c9816,0xf1bd461ad5d9402026,0x49a6c6896c82e3540,0x9381ae172683402ec9,0x9401206e86ea802e37,0x35c37c1a01706b0447,0x88a357932528d5d294,0xf140242c22a4b009ea,0x14b797cfe4b8a3d584,0x4cac65c3870beca17d,0xa24b0112a88f0d6202,0x7913a88f1550a0bf0a,0x5628078ab549489462,0x4844ea03c5501203c5,0x2905fa5ea776500f15,0x3b2c02daa23b0082fe,0x59a0bfcb523be2dea6,0x5b1082fa2e42df2e72,0x600567fc410b47003b,0x3920999f801119ff10,0x8cfd02e67e17d948b,0x733f22002433f92db1,0x1440f9e7894172963d,0xf1e387aaf7f751217e,0xe47b842587b7bd5070,0x81aed494801e07b801,0x92334f9416e173aa4,0xc92c0476a23beab1d8,0x2b82b07e4b8ec04a15,0x2a74e6109afc4d9208,0x80f7e0b1b6213dc301,0xcb5e26c97648281d10,0x1b00b8e5a8849d3f11,0x2d4e5ab127aa0c08a6,0x5a84251c882d628847,0xa949131cb563672d4e,0x2912703c485e050c0c,0x959220788c455a8304,0x1ea88c454a3c74e182,0xb83c0f70b5ca024b01,0x1dd81111fab8c4d6a,0x95e110eec0984616f5,0x60c58e84542431fd7,0x2fc5fa91e3a6aeddb1,0x43072885cec824a7a2,0x2df3b329dbb40294f4,0x80ecc086105c2203b6,0xd22b442c42a9130e9a,0x3b328077c04876c042,0xe801ca74e01291b2df,0x2ebbd10c1ca9d3985c,0xdf0223a8040748242,0x2a643092c62019156,0xd13ca2320191530d6,0xa63b00ba22fc5f911e,0x885cf8861458c4068e,0x76ed8398ea4529e885,0xfa9b3ea76ee00f3475,0x1d101db5b033203ce]) (by decide+kernel)
def stopd8_15:=stops 40 [0xb1fcd4d415eb04049f,0xee808097618404bf9b,0x6a0bf133584f880c82,0xf52fc4ccfcd41be7e,0x501ea6fac141506fa8,0x7e58eb0bf582825fac,0xc0c5fac3552fd607a9,0x49f581464fac0c4fa,0xac0f527cb1d613eb05,0x8a0fb5158bf586aa4f,0x965a82fe806507d868,0xfd0c10f58fe505865d,0x3bc316297e1821c384,0xcdf0c6ae5786087357,0x86f430439fc1821c5e,0x97f1021cbf1bd0872f,0x317e10e2aa5f898843,0x21e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 1537 708 [0x1eda90ed80a5a25b91,0xc08618552218596314,0xc0a01dc8131eda80ec,0xb89e0631b2df3baa6c,0x2ca18517a218497283,0xc9f26b703c6b8f910c,0xf2df79688699e040d7,0x85364026889950d43c,0x32294b66df18b0621a,0x6f50196386ac6895d9,0x18b1bd6f39a00d303c,0x21ad5265476d96a033,0xa9999ecc7606403b2b,0x3c1a0044c91e5606,0xfa9437bcb601e1530d,0x1c3a88ec42cc78c729,0xbc2a202430d2a64970,0xcd870eb05b819c1403,0xb9f00ba243875b2df4,0xa9d3985ce8016e7f8b,0xed111d209abb9f0c34,0xe888ea52027039f515,0xd00398c78b394e9c02,0x48202294861a54f479,0x3bc1109d74057b4447,0xdf302dcf88494f73e2,0xf73e1831605781120,0xf18b7bfce440fe37c0,0xa74f1b76d8df002473,0x90ee53a70b84a24473,0xb8e912f14e0463c768,0x8ed111d103ce80af68,0x14e9da298f1c2d22c7,0x10c20a22bc08906fb0,0xcc78e17116310c30ad,0x88137cdf8c480f20df,0x8554c1e3c78dbb6c6f,0xf4430e2a79ecafa8e8,0xcaf568fce7e430f2e7,0xe0e03a007f7e39f18b,0xb45a57ac0eb4af531d,0xbc5effefe24430f2e7,0xffefe455d14b110b18,0x62ccc0f7bff16448fe,0x996d29e8d085deff1a,0x7559c408ec1fa207bf,0x310287878116d7bdfe,0xf90e1ea3c74c78e244,0xfeffdf86225cf8c739,0x63c70b1cb9fefc52e1,0xfeffdf9011c2d82e7c,0xdf103fbdfc7ce4dfe8,0x17e44783c4f7e18f1c,0xe78110c1ca0120e8bf,0xcc748d770a3e3c3112,0x83878f1f3da2247a96,0x94e7c42e1ed1f1e3e6,0x240a003c08f02800e,0x9ec1ec3a007a8e996e,0xbfed10c48b1e312f6b,0x544886a2063c639fd5,0x9910d4ca1130cb80ca,0xa0221a914c9ea3194a,0x86a86b1194a8910d54,0x829290c4ca968b2408,0xe40500d9558b7cd29,0x45c06caa25b8851e31,0x4b712846caa25bc098,0x285f7c0b741588d954,0x5418a9625ed73fdf86,0xa240b932e18b143c63,0x257a982ff34fc1cf3d,0x1928910c60a9862e54,0x7a882fc4086285f7c3,0x4385c258801df97025,0xa57aa0ef44817e17e9,0xc64a644017fd6c075,0x88885905a2207bfb91,0x7f003efc0881efe406,0xd91efed1a0039901ef,0x531c5f86285f7e31f2,0xf04df37da2168163f4,0xc68a845b533df9be6f,0x4555a25856218d9530,0xff0431c2f443142fbe,0x5087a3be2e045b513d,0xbfd123df85fc5085c4,0xad806ff07f7bf8e109,0x2b556022fe0881eff,0x8080ad540886385d22,0xc6345b023cc080ad57,0xe71cc0b73e21253dcf,0xb73e18702bda2273f9,0x9163c7ce480f6e7c00,0x1f9fe7c0091cfc6218,0xf1e380ea09e7f9f8f,0xec9002f4b87fbfbd07,0x7394d8d7003c8f7ae4,0x1eebb41c3c78e63aa2,0x303c0744ae0e10bc2e,0x9f00ba2901da335d29,0xa628135b8016e7f8bb,0x444e7c82aaee7c3132,0xf820131b556e7e457b,0x1216e169298906eded,0x11df530edca51203b1,0x760250ae4bb2e01c75,0xce1c3861a06881f25c,0x7103cc7583977510de,0x1f9d33341c3e48748d,0x5ce5b1fb138ef67c80,0xca0eb120ea06f1063a,0x8834e9e93a710b3559,0x82c7dd487733874e9f,0xabaef64b259346ac9f,0x27cd3a7ce421685cfb,0x7e4ec7dd447431e2b,0x431f2a0e85d7430129,0x31f89edb5e4076c07,0x3c8eb06b6bd5eaf51d,0x7f1af22de679afe778,0xf26190173db226bc0b,0xeec1f01332de190953,0x4e9c4d6d94d302deee,0x32c1e7225bd34e9d3,0xa18e9783977503d981,0xd00283ac1a42bda2a3,0x31123c3222c7cf10b8,0x811fc1435cc0f41d03,0x270c90a1864650d8a3,0x1003e8ebc00c063ea0,0x8063ea00640781efc,0x973f89063ea61b01d3,0x2740ab3f3f39f9e16f,0x9e7b07e247e69d3d53,0xf9cfc879f16cf0c80a,0x90eb07085997366ad1,0xe17494983ebf5f9ed6,0x54e9c428f1ed90e99e,0xb8175d42db108e864a,0x913678830c0230d90e,0x2faa01747801c91061,0xc4247863c54e9cc2cf,0xc72c5d1e2063e3c0b6,0x7f54877394e9c8b398,0xfa8eb1478e5ed444ec,0x5cfeaf3a1909534ec1,0xa0e842ce874e9c2164,45]) (by decide+kernel)
def stopd8_16:=stops 40 [0xfe1821cdf0c10f78df,0x43c837c50c30439be2,0xdec42fc6f43443fc30,0x1ff37a18bf1bd8c5f8,0x17e4ea1ab1ff37e1ab,0x862bc89c3563bc9d43,0x79ac7f05486ac6f913,0x868958ff279ac5f062,0x554ff131ac5fc4ac5f,0xf1ab17f58554bf0d58,0xd58dfbd58bf0d7ab1b,0x86ac6fd00d58ff17f0,0x1ab4837c356907f8a1,0x4e097f5a417f42b17e,0xff2798c5fc42792fc3,0xbf0d10674ff9c30d10,0x75cef0d1231f618674,0x1875caf0d10]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 1496 693 [0x78f1e203a06583cfcf,0x1f960e02bda2a3a5f0,0xde0f136487583c631f,0xb18864c5ce595ed110,0xed7220c9ca1c3842a1,0x6b6c151de2ecf6bb5b,0x49793b868421941739,0xc2ab67e79d22df3a19,0xc7a012baad9e186204,0xf953a7002c4c1cf0c7,0x1ed960e05b60891e18,0x31d0ba8ac10038431f,0x7ca56edc432a291707,0xceab9d5c095263c70b,0x63c70cb0a419594425,0xae75302922d805cb9d,0x55cea6172e7510973a,0xd2e63804cb9d58dae7,0x3d478e21663c720832,0x894faa9f5c03ca7d4a,0xcf894faa9f53029087,0x4ca7d6037ca7d73a62,0xa74e215274e213aeb8,0x788c080ee69d3f1679,0x26d7b0683ac4ce9130,0x173b6ed804ceb05296,0x96384392cb5b24f9cf,0x18f1c32e2c78e4416f,0x38432f29e15ce6b244,0x39347228e16f953e59,0xb94e9f34d92c96431e,0x4e9f390851173c2aeb,0x270cc0ac9c420d3a7a,0x8a93d32763c2a03b9b,0xf0aa8e879d0baca51f,0x3f6cdb41d60a52c9d8,0xd0cbca9a7960fb5e26,0x6b6bdb2dafec89af20,0xb1cd9b0cc4a27bd788,0x7ad9a6c700d36007f1,0x3e26bc0b789e6bcd3,0x3f26199943322896f0,0x9a7d6f01332de19a16,0x4db29a605bddddd83e,0xe987c3e987c3f45bc8,0x4f5593036cc62d912d,0xa3b6583ecf6bd8310d,0x6384219a963110d60d,0xf34d0b1a1811500fe3,0xc78fc4191173e39ada,0xeb0720abd1e267a3c7,0x6c50e390e91ae20798,0xc354e440470c90a186,0x5403c801b475e00622,0x1e07bf0486a881ac3,0x3ca90482c3530d80e9,0xf0c8800e90cc8a9e55,0xa6802cfcf8e18f1c3a,0x662500bff97dae7559,0x35419a952c10ccca98,0x5febed57da870f1cc7,0xdac78e459e10e7a12e,0x43afd7866e500bff97,0x7daafb58e417614a38,0xf2fb50857daafb5085,0x38660528e81274f6ed,0x1721350e3c710b31e,0x212135426a1f1664b6,0x6545240df213522302,0x6b7c417d14338297f8,0x10cb0a19c949a3f07,0x2098385f65109928aa,0x4a2a9455cb60172515,0x5478f98f1f928a8482,0x3ae79c76a123a74e21,0x9a143c3c3f0fd83f96,0x11db31d838f1e848e1,0x245503f963a97fc7c8,0x80b87ac7558eb1e386,0x8eb1d563a97470c78e,0xdf5a38787f2c758e1e,0xca2d500a7a3e7e7b47,0x560b65a386180af023,0xaa2d6313ffe8f07a8b,0x3d9e516bc1ce631516,0xaf68886a010322125,0x7b2207b1a0040c861c,0xcc5adb65945a91186c,0xc879c98af68886a016,0x8b1e38439c8661ad16,0xc518b1a05b34d220ce,0xe0070f87c893a7c842,0x2013642c4168e445f,0x60b643ce4cb6c110d3,0x2c78e10e7219868739,0xb410b1bd6c0348833b,0xc16397fc78e59a0cf0,0x968e00702d9672c419,0xc720219f1433d2842d,0xb3f3c214baa8043122,0xc975400f52e9f3c110,0xeaf06ffc00e7b5b003,0x2b0638439c84297552,0x20589b2225d50842ed,0x4836c421a01366abb2,0x2d1c88bfe434387ace,0x84c69b3601a2108684,0x131a4044cf1067e5c8,0x4b6c421a0136589b22,0x5d708d00d9a6f04c36,0xa0155081aae2ce4027,0x2cd3a72260d508403,0x76c04ec4eba4804074,0x55001cf3e2aa20b9db,0x73c02216a01011f991,0xda263bc51f1ec41a01,0x75820c94a9d3b8ea16,0x75d22206a0173bc048,0xab76e3922103b8e881,0x9d2eef9527322ff22,0x4a9e553caa525fec41,0xa10d08bec8880e90d0,0x766311321771730d0c,0xb0621a9eab296cf155,0x2e7899a6cf06dfefd,0x85b4530d4e9c3f6434,0xd22087bdf1b991679c,0xc721d413efdf1ac100,0x8e70b87c7c7c70e1e3,0xae00791ef5d9fc96cf,0xfa6cef9d2e1a2163b1,0xe78684557e7a6d1ece,0xe3c87a870e19b94de7,0x2a6c1d331d60f816e3,0x85e254e46be6c9c345,0x8d7916f33cd7f3aa6b,0x26efbbec1f135e05bf,0x777760f809996fcd3f,0x9a74e26b60fa69816f,0x12de9a74e]) (by decide+kernel)
def stopd8_17:=stops 40 [0x7e26310bb1310d10fb,0x3aa5e865612fc34e29,0x18554bb0d18554fb0c,0x1867e31fe1a71e31ff,0x1bfe03463f430cf97e,0x6907dd00d18fb581a3,0x7f1a41761a34836c34,0x3b62f861db27c30fe9,0xc5e862012fc313493e,0x5652ec4f558cbb2770,0xe726f15e27f209b13d,0xab38bf3963fd01fd2f,0x733a25ece78ff39a3f,0xff04ce5f8dcce997a3,0x5d2ffc13697e583e0b,0xa583e0bdf04ce5ef83,0x3c13697]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 1326 666 [0x4b0f8f8fa0e1e3c7cf,0x3d767868c54e9d9200,0x1d435d29203c08fcfa,0x441543870d0ca59e92,0x94c49601cb511d6a99,0xbc735408f0d20b41a3,0x75ea8500ebd54a0d14,0x5884cf25875ea807c0,0xbc898310d20aa800b6,0xe9840079d03260404d,0xcf3b6ed809c0348080,0x4c1886a159e0b65888,0x6ace78206782026de4,0x4c0f1a2243d92d300d,0x2cfeacd269b1bd6c03,0x60293513de21067052,0x94a1407beab0484049,0xa8452aa27bc3492994,0xd380a5560f7a9407bf,0x1a496ab3cfcf0d18a9,0x3c78e03a6242fc2a52,0x791ee10961f1f1f41c,0x348286945aa4b1ae00,0x8d4c486965224e9c28,0x18751191a99420788c,0x3a7e4a8c955cae4960,0x9852aa4e1e1e10f165,0x9224e9e2122cd3d506,0x78790d52aa4e1a6973,0x434b2e6c1e9e834e28,0xb221550990d3ca1821,0xfdfb60c4353d5678a9,0x2196963e72c1aa6cdb,0x645981962eaac6a723,0x39c840348821ef7c6e,0xac9167dfbe343502e4,0x6a254e9d29103c8744,0xc3dd76390d528f1d38,0xc077939e71e3a74e92,0xd0d48a02702dd29303,0x1e39941a696314e901,0x1e3a760f21d6a0d44b,0x8e587b3b1e390d54f,0x860a5a503c077ab3cc,0x1d7139cbaea6ced08e,0x2587c7c7c70e1e3c73,0xd29303c08f0139801d,0xacf3fab93a408fa335,0xfa8074c4e59386925e,0xf2c3e3e3e83878f1f3,0xcc8f32dc00f335d29c,0x1974e07941a996a983,0xa456283502869e5087,0xe1e3c7cfe0f119ea86,0x601f15119eaf511150,0x80988cfd583c08f649,0x3139133f2b3aa019fa,0x5b9601f3511da1503b,0xa6c804d113325ba94a,0xb2d1d7ebe3160c4350,0x232c5e558d12bb2245,0x8c58deb601a6078dea,0xa27a2529e86a85e887,0xe8b1e310c9ca1c479a,0x5324b01e6a89ea810c,0x6b03d228c79ea67a6,0x9941ab16310d54a07b,0x80f3d44f4cae79ebde,0xd5cbc14e07bafcd65,0x49538882d44f44a63d,0x5117508433b2c78e19,0x9e895c92c0416a27a6,0x2640f60d607a457078,0x2260c4350acf05b2c4,0x6b5673c1033c10136f,0xd6c034c0f1aa116980,0x32b2d18f18e7a69b1b,0xd44b781258083544b7,0xcb7b12a5016ea50883,0xd60a0147e3ec1b406,0x437bc37804b4dc37c2,0x61004fd0f08027f805,0x95ed89508df86f0096,0x6476e516019b551d9,0x4888efde46de43bb1e,0xb2406056c3bb0101dd,0x986d884340ac801009,0x3658cbab1b59cf048c,0xbb1a6cd80688421a25,0x2bc8932d315cc4e9e2,0xe9940789515f44f5a2,0x40f75f9acb00cfa89,0xdd1542b99e100aede,0x678402bb04c5aa11bf,0x150bbc3607bf150ae,0x4c86b250231f8fb06d,0x80d63da06c1541aa45,0x40378916f08037e01,0xdceab201367837d9e,0x50e06435a2fbf6d1f1,0xec0f7b7c883c8686b6,0x6b99ec0f7b7c88391,0xf20890a8810d6ca1f2,0x9f502633ed9e227c9,0x7d837c4fb84633ed92,0x47d067db3ec984d962,0xe0669b3c10d70befdb,0x19f10de25c3899fff0,0x588067d0f6633e67b3,0x782e45542177b80406,0x3dcc2f7f7e2fff0e01,0x92032deea1b03dd820,0x3dc7e3ee1b6fdbec4d,0x81e1a1af954c86bc50,0xd816fa1ec0f7b7c883,0x20d7cb9cd8686c0533,0xfc08c67f39608027dc,0x36480cb84fd1e1b209,0x84a07b8fc7dc373cb1,0xb1144cbff81948190d,0x9ec067d4f6633fe1a1,0x2c3436329]) (by decide+kernel)
def stopd8_18:=stops 4 [0x6415fe2413be0d74bd,0x9d71fe75]
set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 84 567 [0x9171be0200dec16402,0xf21006f00836228845,0xbd5ed94e1bc4f0d81e,0xc2e27a0106c6520d80,0x91df7c2e63b0abca07,0x15884a6be09456c781,0xf080576f0201bde6b9,0xa141e5ba15cc]) (by decide+kernel)
def stop_d_8:=((((stopd8_0 ++ stopd8_1) ++ (stopd8_2 ++ stopd8_3)) ++ ((stopd8_4 ++ stopd8_5) ++ (stopd8_6 ++ (stopd8_7 ++ stopd8_8)))) ++ (((stopd8_9 ++ stopd8_10) ++ (stopd8_11 ++ (stopd8_12 ++ stopd8_13))) ++ ((stopd8_14 ++ stopd8_15) ++ (stopd8_16 ++ (stopd8_17 ++ stopd8_18)))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_0 stopl8_1) (LevelN_append stopl8_2 stopl8_3)) (LevelN_append (LevelN_append stopl8_4 stopl8_5) (LevelN_append stopl8_6 (LevelN_append stopl8_7 stopl8_8)))) (LevelN_append (LevelN_append (LevelN_append stopl8_9 stopl8_10) (LevelN_append stopl8_11 (LevelN_append stopl8_12 stopl8_13))) (LevelN_append (LevelN_append stopl8_14 stopl8_15) (LevelN_append stopl8_16 (LevelN_append stopl8_17 stopl8_18)))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:724=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 493 493 724 0xfffffffffff 0x100000000000 (ofL [0x100000000001,0x10000000,0x100000000001000,0x10000000000,0x1000000,0x10000000000100,0x1000000000,0x100000,0x1000000000010,0x100000000,0x10000,0x100000000001,0x10000000,0x100000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=724) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 31 [0x6e922fc37c7f2500be,0x92945fa968fe1ba3f8,0x38fff86f25f8af943f,0xfe485ecbf3f9245f84,0xf2428af097245f0bd8,0xf2480bf6c48bf0448b,0xf0c48bd0c48bf24a0b,0x5e2fc905197e2fe48b,0x922fe8122fc95e2f49,0xbf2520bf243025f8a1,0x4b85197e12e18]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1572 493 [0x2e0ab15c0a03c57223,0xe3a1dabd542d515eca,0x3c572dad4b5aef02d8,0xad6f1dd6725f5a63b0,0x57d5c57cfa225a807,0xaa15c0f22c4d697188,0x7028b0295d5d8a2fbc,0xa222b88afec9684485,0x888757302ad02ad02b,0x7d5c4b794024b00b3a,0x61695210fab0943ea8,0x572280b792a21f5312,0x80f15cc4bbc0b638d0,0x2be8132b92a2be0982,0x7e0db6a012e2d96220,0x6c62d69718805fd605,0x7573025d11a15e88db,0x67d5d1115ccb658015,0xc2ac8ee38b53676b,0x90eed6cc0096d9a5b3,0x65b6610db1b4b00c3a,0xa8ecba1dd1745f4407,0xb5b1a96f0efe8f8c8a,0x796d696c2bc676b7b3,0x2e39c97f2bf07057e7,0xa7f877f1a1ce4be57,0xa7cbcbf9de053e83bc,0x2dea7cbcbfa9f2f2fe,0x755715f36b69ad0ff0,0x8f15d3fedb5df6da03,0xb979c80df5795cbcbc,0x80f5aa2b979c97d6f2,0x285a60b8118fc7d836,0x25e64889e1ae453ffb,0x6f0681e5bd7e446332,0xc01d7e046362296ca9,0x8806e5583540d16886,0x81aa45adec816982f1,0xcdb6a86dbf2d979923,0x18f351acc71b6d8f29,0x86ed4c4ffcf351ace7,0xa5806ed444ff203d69,0x25fd1e4ff0036e736d,0x6ede725f0793fe25e7,0xd5ea2e8be8fbda09ff,0x79518db1b5de046220,0x5bd1a88357ca0106af,0x585dad8d4b6c8d54ab,0x1b676b4dd8574c5dad,0x2fe57e0a0af1c665bd,0x81e3439c97cae5c739,0x73087a8c0e610a1568,0xcf97002ba540098d7d,0xeb0044a202960932e1,0xb51680486beb80406b,0xa2c8080d8d40a2c0ac,0xf022365572d80d9540,0x2e0463f8113149a961,0x40526ade4788b178a2,0x5d40a2eca2eca2cf00,0x2995115f96a2d0890a,0x6006db44a8e312ba22,0x5658080bbd50ab400c,0x62f15625c21ea6025b,0x16ff874a5c0087f002,0x5028b23c080bc5640f,0xb68f108bcd5cb602f3,0x2fea2f2e4405d6b804,0x97022af8112178ad01,0x80bc5648a5a274bc54,0x5b2e0a2c8880bc5740,0xbf77f9cb574445eaa6,0x85f240694e73efb18b,0x5d097f339fb72f1ea8,0x3efb18bbfcaa2f6f64,0x9718e725cb982f18a7,0xd7feb355c1da5e731,0x39285c097f139ff043,0xf2fea205c3b6639cc7,0xaecf440bf5192fe673,0x35464bf99cfd73d567,0x6f3541f83dcfcbea9b,0x997ebff9125fd8e7ed,0xa6497c861a73efb197,0x705c097f139fc32e9c,0x61e5097ca729445f39,0x89cfc3c8790c32f258,0x97879c879c9a2e04bf,0xebf7cf19fa5ffb9f97,0x73f2fc9792fa5ffb9f,0x118fc7d83680892fee,0xc95de1ae44b632e8b8,0xa7be0d03cb7afea84c,0xc0cdad9e17e36ca5b2,0x2ebb3cff9fe7368198,0x7cb5364a0f6c1a5fd9,0xcbd2e07b8fc7dc3659,0x3c35ab39565c0ca40,0xdb43d806d19ec0f7ea,0xd7ede04b6881edc36d,0x2475235fd01e7ea440,0x1914b44fff2f4bc628,0x4891aff8081afc48d5,0x26bfb2de7a8817225d,0x6d7e2063a8e312f022,0xa8216ae7e48b932fd1,0x39cc82e024b5135fc5,0x82e024b5135f8014e5,0xfeddbce4be0f6bfeca,0x421cf3ce589abbda1a,0xadfb7f3cc214a7394a,0xeb9e750b86a929b45e,0x7e5c3f20ba0ab54c7c,0x589a889717cf1362f9,0x8f9d4b355960e7210e,0xa4e5c3f654170156a8,0x40d7345ea9fffa8b2a,0x3e956c8e760f99c3b0,0x644088fa55a8c55ea6,0x7d83680f130fa55adb,0x3942ad632fcb8018fc,0x99599f3257786b812f,0xdf06896c4ca9459145,0x66d6ca5b25b652d953,0x6c1afdd7392fec974e,0x8fb86dbf6fb5364a0f,0x3786b52998a5c0f71f,0x6d19ec0b7d4f7c6f5,0xc6006db44a2e2256,0x2fe554080e3d64ab4,0xf002638f5ae5c21ea6,0xb6078afff314b801cf,0x25112e48b91e04071e,0xf89471eb9528071ea,0x4c4e0603c952031294,0xc4a30331e6a9945d17,0xd56288ca01e6a9152f,0x3cf5d292051680643c,0x59121459155284206e,0x1004f90425284c13e,0x5c4fc04413ec571615,0x1404fe1]) (by decide+kernel)
def stopd9_1:=stops 34 [0xfd5e47f1651fc4147f,0xc8fe12e3025fd00972,0x13a3fced8fe5123fce,0x7747f0cf1bc33e015e,0x45f17d804f8bec02fe,0xf0a9804f854c02fc5f,0xafb900be0a917c2a47,0xbf0d00bd0d00bf1500,0xf42017f7a017b0028c,0xcafc7f52f1fe00c097,0xf6d70bf0570bf1031f,0xb8a0bfb880b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 1410 600 [0x8d476c794a4603be23,0x6754a3baacf3aa6cc0,0x9180b8564a72351dd7,0xbc529180b85588cc49,0xf2545c2a22448c05c2,0x9faaf4b72301cdaf11,0xaa833f47ce7544a27c,0xb1198e75732eaccaa8,0x46e39d5a22a10b9cea,0xca6080716b81094442,0x240acc8a4a44acf363,0xae110e2d7c221c5ab5,0x2ac231c5ad06c0716,0x70a4445084f84b65a2,0x9f2084a508c27c4209,0xf6786c827ccf298200,0x5b1c682b91405ae13,0x978a12e97abdf7a9de,0xd515ebb313ca03c570,0x8cf57302ad02ad02ba,0x9d290484be500daa8,0xdaa90cf550a019eaa,0xe99405bc9519ea9893,0xc0b6302d0980a02bfb,0xf15c2612809f404bb,0xacf302b92a2bf09828,0x31140376a23baa033e,0x76aa3b53ca086d0da1,0x6bde3baacf3aa6cc03,0xc65415d8a02302de37,0x998a13297a8264284,0x82672c1482bb8ef12d,0xfd0efe34caeb445732,0xd04d05ea7fa8c77814,0xacb4135174a7e82692,0x38d0577280b7a9fa09,0x78aeafd5fd53bc0b6,0x35ca033d6a8ae8794,0xb95282632db680af55,0x1e1a0509957ed909b0,0xe54bfca94136973252,0xde5bde1a6504dc5c91,0x3216db4057aa82bb95,0xae05096abf09b0b541,0xd4137960a09b4b0558,0xa2fd55a2fd5016a8af,0xef577a13814057aa27,0xcf9ef2bd553de57abd,0x6d035fd0358a4e5a80,0x4a5a1361722504ca5b,0x38972de54bfcd49e1b,0xe5b41b65296a06d941,0x35fd05762bd09b0ad4,0xb5e2bd09684cc5b6d0,0x2ba1afade37ca09c4,0x90c3b6d0c3b6d0eab2,0xa139140d7f115f8755,0xbd09cca1876da1876d,0x9ccbdaffcafc4a4e6a,0x62d504ea5cd504e850,0x8cd7f315fe79eacc27,0x4f0509dcbdaffcafda,0xd7f915fd504f25cd50,0xc3aab43b43b43aab4c,0x4e8509e8a06bf88af,0xb2f6bff2bf0282752d,0xfed7fe57e13e16a827,0xc178ea8057e06bff2b,0xea8476db051875729,0xd6f46a187543ca3233,0xd684be56b6302d636a,0xf5a13814ddc570988a,0x246c5b64613d142722,0xe427e284fa5335a0ae,0x79c85005e5709fcb1c,0x94585025aae7f55c6a,0x82682dbe9057f025fc,0x3909d0a13997abdf7a,0x2b835ffacb47398c7,0x31ce427d280afe24bf,0x28c57f325f994d98e7,0x2ff4acf518afe44bf7,0xa08bcfd7ff222bfb9,0xfaa4d26a8284285065,0xda5ce4267280afe04b,0x2187909c4b94d7be84,0x5015fc497e1d56430f,0xa82852879c879c84fc,0x4bf6ae57fe97e14316,0x25fd566a82872f2bff,0xbf97ea64b3b64457f7,0x2a0f6c1a14416b2854,0x64269281ee3f1f40d7,0xa1a0509909d4a06520,0x51f501ee036caecc15,0x322928522d562b5f89,0x11b51116af54bfd2a,0x77b5116ab95d909fca,0x6acf31292942a00ad5,0x82b5501dea814902b3,0x772f5253d4135143f4,0x9c8439cd101413c142,0xa02b5511deaf56583,0x390282872f795d90a0,0x3bd5ea315aa98ef57,0x72057130ef5593c994,0xb205399ea4b642892e,0x5ca83db06d67214516,0x81909aca07b8fc7d03,0x558681426427928194,0x75788ec36a90f681b0,0x90a75444f1e529180a,0x3be23e4a8a754c4991,0x723b72ab9b5366a460,0xc2f6614595b34b6604,0x33a220a34bd180ec28,0x3695ef2351d851c58,0x5205379bed0a3cae46,0xb4ae6545459907f950,0x542922910522562331,0xa4414a142932f47cda,0xc500b9b4a852050a54,0x83695366c297291052,0xd4606d0850acc40f46,0x12b052c04c79ab9843,0x80f3560089400429,0xa95c414c150090f357,0x2d80f356a88ca01e6a,0x9b55597c03c423cd57,0x94f02026d5922de118,0x484a50bc36426d5ef0,0x64a014601471894e55,0x912945e100aed50a0a,0xb5102de118aed428c2,0xc3602bb51088f0202b,0x880c2d700b12ed1509,0x53850a6cbd414d149c,0x24568a58880c2d7008,0xc2d74080c2d5c885,0x185a996c29d2a94465,0x1d11]) (by decide+kernel)
def stopd9_2:=stops 30 [0x5197e2ff70bf0d70bf,0xc2fe85c2fee5e2fee0,0xeb920bfb83025f8a1d,0x8d08fe34298bf4c88b,0xfb2bc68c7f4c3465f,0xf4c5fa008fe1f637a6,0xc5f1148fe988a4bf57,0x5fb64c5fa61457984,0xbf17f4c5f864c5fa64,0xf4131769af17e9828c,0x13482fc50d317]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 1295 653 [0xc30ddfbbf103f7d403,0x6645b52c9a983e7fcf,0x614a142932f07efae0,0x1d181853e50a78a60,0x829828762703022da8,0x6645b50a84a15017a,0x531091122dad310146,0x16d6ddb22a10ba2dad,0x310bf0401bf00881b1,0xe4796c42a3c0806f72,0xf10de1fe421bd42e0d,0x328041910544522605,0x59809837854850082a,0xa54a45c6f808037b0,0x6101efa1006f00a842,0x64176880481bf8374,0x3afc4886a4406d2ade,0x48162c6f6220369560,0x403695c02036957221,0x9500ba223695b2d929,0x8059b125892c59b146,0x14024c0464055cc024,0x5608080ab41508414b,0xd70a74ac4d4010530,0x1b0202ab8444055608,0xf8200df80788c80ab4,0x806f70215294890a8,0x86f50b837b86ecf3c,0x72d3851c621bc2a629,0xbc420aa4a15417882a,0xe37c0401bd82cc0461,0x8037805421052e522,0x8a425386f33c37c6f9,0x56500a300a38c4a0aa,0x94156940a0ab0a0505,0xc5d4b2252ac2018aa8,0x5cf0203175302de118,0x15dcae8d42a0d80c5d,0x6f254570138509e3bc,0x6d014dad0edffaf139,0x21515a2bb1e1055c5b,0xb40ab6d50a8f0d90af,0x940536a23155ea8c0a,0x1558282b02e95c4157,0x292d4158968c536a43,0x4cae2518aaf5056456,0xb63be0b5a5e100afa0,0x2bb78415996db40542,0x5b1975285de1ba034,0x8a854c7feb9e7d59e6,0x6856a52492482b4291,0x2a1511ffa8056d55b,0xcffd736acf3e20ad8a,0x725a220ae0a15b9783,0xe8f8907fea61b01d85,0x56656b42ae2b16f0ef,0xef0aecad68574591d8,0x30e7215e14c7702b98,0xf029fe1dfc6857a543,0xca15f173e77814fa0e,0x42c1285805ea7f30af,0x30b10a03b0b0ca1611,0x18ad6d096f53e16297,0x56db5de05b1c743b0b,0x858e5eb4c76078aefe,0x3680f5ade3b0b20b9c,0xca168574502d8fc7d8,0x33c3c089e1ae13f95e,0x54b7bc363ff2467c91,0xcb58363fc8bb3a0262,0x5d96db4053eac1a806,0x1f3c0b0ec8b7b205a1,0xd0a56db1e79341a266,0xf939e616497345590a,0x407ad314fa98fe573c,0xdb42ca280a7d447f2a,0xb2cbc1e7f2a006dce6,0x807610b34b9c859850,0xf120fe54d9bcf39cf8,0x1dc1e578ec2ce2d219,0x8dbdab5bc911db8ef0,0x8c2b62b5a157958b6c,0x1816859456b4dd8576,0x9795f836db1c6c2b81,0x620b40a023f0e72167,0x71d85a45c03c685a25,0xda1e1057c500a3fc7f,0x643bef1345679c0101,0xe100ef0085a6580bc3,0xafca0107f0fec3b603,0xb51d88923c080efc20,0x48ad0b50b9cb5284c1,0x5a16b97390b58a16a9,0x444fd7215a142d8291,0xb82856e522aa0ac0b4,0x5e15078ea646d560c2,0xe84216397216016de1,0x72166142cb284294fb,0xda983cd565839c916,0xc859e501e3a891b543,0x5cd3f5669db21ce439,0xdab4c9028c78ea646d,0x6c9788076a9b220448,0xaa16d942da2d253541,0xfc7d8368088f1d5c8d,0x73942ad63216094028,0x8a133257786b8416e1,0x42ef0d0b74a4566625,0xa99b6d11216f172225,0xc1b98090b7ca02636a,0xa3f1f60d109aa4f6,0xae1059a5ce50485845,0x85c05c1348171bd581,0x6d1282e12909401406,0x203a5592ad0031801b,0xf042b92842e546d550,0xb0ca005f3a80121d2a,0x203a55b03c90b20b90,0x171150aca9403a55c0,0x45cf364f108e954cb6,0x2ce79b278771919856,0xb40a01cb561dc6c59,0x7390b64bc72d4c77d9,0x40789c771fea661711,0xb190b10a0147e3ec1b,0x989c3caef0d7082e32,0xb7810b90b017786c7f,0x1009855876c068201d,0xe4f0243baad082c529,0x508c379e66128e]) (by decide+kernel)
def stopd9_3:=stops 35 [0xf2d51fc2047f4d20bb,0x7f3431fe77c7f3018b,0xc23fe81bf4222bc524,0xa4457a4445f1a38ff3,0x8445dd0445d86445f8,0xe3fe3f8478fe7c23fc,0xe19217e91017ed9217,0xbc5fa40a32fc5fd217,0x8af4920bf143485fa4,0x738a2bc30c515e44a2,0x15e69a28af11914578,0xa1bb2bf00a2bc9bc5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 1334 741 [0x1347f8818ea3222f2,0x22a247f935042d59e6,0x123fc00b2739525c06,0xfc1e8ffec952e03115,0x423feddb6cf9cde7cc,0x1aa1504604435e23e2,0x88aa85724ba323222,0x5511a911d6ca2e848c,0xbfabdf7a8c8c081aac,0x822a4529181045588c,0x7d1a904d6ca2e848c0,0xe25c0c099eac189560,0x664d552e8b42973d16,0x126aa9e7229b3b9460,0xe4a019135578a4a4ca,0x4620664d55035fc9aa,0x97ce025c8c0806bc,0xd7bc4d009e8fa01ad,0x5b68919900d6877910,0x4f51233af546055a05,0x234aa1518a5369603,0xd18d45488d2aa524ca,0xaaaa91b57a8b62b925,0x461532adb6302adb79,0x5628214a6d2c0696a2,0xaa15c92e8c69aa4463,0x3d548cab0524ca0232,0xd012c2bc71a9425bcd,0x57012279482b98ef52,0xfd5cef029fa1de6244,0x4a7f92653f49496653,0x15fdf48a2c0a2e88b6,0xf15d92ef02d8c0b4b0,0xd10aab3c9515d0f280,0x696035151245ac6026,0x9af48d5a012b9d04db,0xaaa9123d4cf125a79a,0x597ceab92e48f56a31,0xa8efca03c77453b729,0x9dadace25b0f55ade4,0x6c8c73b5a6ec2bb46f,0xd79c9666b415e38e8b,0x255495aae34b622c80,0x1494f5009cce58945e,0x379edf4849550285a9,0xc1ce48b396ce027d01,0x7024aa8942d68342b2,0x24aa9942d5848404ae,0x12a5252650142d54a3,0x7aa6cc492aae50b5a2,0x92c555971306d584f6,0x31299c054aa241b58d,0x5c836b427952af41b5,0x96eaac547f8951f572,0x4bea23755eae131e0,0x88f92a375592bb279c,0xaab05174541180f4d7,0x1ebac9496a2e8c8c87,0x664495cf3eacf3a235,0xa2ac465c525a625e64,0x8f4515cdab3cd48c08,0xe759b4603b2e8ba2fe,0x8115d7bc8d08b2b6ed,0x9cf32ca8ba27ce5b91,0xcd29cd88cc8bab9e7c,0x201d97a525fd1f45d5,0xf4684655366f34a73e,0x40772784c3b7a5f00,0x2f0d90eea98cdc4a9e,0x6c05bc201de017c5e0,0xd88923c080ec4f08c7,0x40b962065e807c9ef1,0x18799f73f064cbd706,0xf07efae06655d5aeea,0x5c0c4abab5e06b9db3,0xc0ccabab9a7eacd3b2,0xa9922444abab4c9028,0xc55d5b76d29a008076,0x8a159f04013fc02206,0x6c44c1e44027ee1171,0x1125908950b827e479,0xff301258090d29505f,0x9f885d9e2d521304,0x84013f709f39172602,0x9027fc1ba40b89fd,0x8118c08e798945c44a,0x18b941a910242ac945,0xf164b110242a881fcf,0x242ae010242ac818c,0x7807a224855b2da54a,0xcf0203b709a17b08c7,0xe05a9780b827ee1bb3,0xc261dc7f981c08076d,0x4230db8edcf0203b13,0xcc8fbcb50a7d0b508d,0x2dad2d32e3efd9799a,0x4b37eb4bedb48a7dad,0xe5bd4fa7efd97daedb,0x53e5b5a5b5ac47453e,0x35811d1696d69bb5a6,0x3f7ecbed65c7dfb2f3,0xef2d429f02d823ea7d,0x445f6b2c0b4b013023,0xa653e5b1164253e9a6,0xa7ecb795db69bb5a5d,0xddad629f2dad2d8b58,0x644599ac08e8b4b6b4,0x453f647cacb622c80d,0x5a5a06e5911744785a,0x2da29f2c0b4b415960,0xd0b40a7f48dad329fa,0xb629f2dad2dad2dad2,0xd6b8acb222fa9f2c88,0x6b4b6b4b62db2383aa,0x8dc857523515cb6b4b,0x72f392f95cb222edb5,0xa5896d0356b78de2e5,0xd91b06e5b5a5b5a5b5,0x1b96445c6c2bc71c96,30]) (by decide+kernel)
def stopd9_4:=stops 32 [0x1480af6c28af0428af,0xfe28af0c28af14a0af,0xa2bc55e2bc505195e2,0xf14302578a18a2be80,0x9668fe59b80bf1520a,0x1e02fc3847fc01c25f,0xb1ff011597e6c63f9b,0x5f85d8df802ecaf22,0x5fe0405fb6c05f82c,0x5fe0bc5f86c05fe05,0xbf22d045fe0905fd0c,0x45aa0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 1940 821 [0x9da9c69da9c69b5095,0x4219f9532d302c0aa0,0x8960d4c0c61b538d3b,0x86a2508434f2843472,0x9960d697a86a454c3f,0xa153374f374c3532a7,0x512a61ab143552a61a,0x86ae512c1a86a454c3,0x9a78160d75eb0d60a9,0x8c6826d1ffac1aa69e,0xd403c4241b5b631c6d,0x1c6d8c710d68a1ac96,0x54a9f10906d630d6cb,0x3fff10d70a986ac50d,0xbe50d78bceffff4bd6,0x6b850fe986c0589106,0x6d43622b106c250158,0x8589b91bc436329190,0xe34ed4ed4e34f9586c,0xa86a254ed28d38cad4,0x9992a563f86b854ec1,0xe1b3148dd33720d94a,0x95303c404a9541360f,0x86b854c3512a7c424a,0x1b497b586d050d9ca9,0x4952a1b5953220da8a,0x6d8c71b636c63898ac,0x8a9c7ffff8db18e31c,0xdb0b13297ad8350d4,0xe21b794dc36e286da5,0x3286e450dc4a1b814d,0x12e2052f5413657c37,0x869051298a9810d00b,0x7fff10d48a1086a058,0xa144a62a1b4143672a,0x1bb153c0d61ba9621b,0xceff53150ddca9a7a6,0xa1bc9430ed0de0a186,0x902e44b8670b9d2e1d,0xdc30c4b2ea99c3bce1,0xc3b437a2868250cdc,0x1a295456a187686f65,0xbc2e1e72e197152e6a,0x866e1861a4944b2ea1,0x37d286a650df0ac6e1,0x80286ca50dfca1bf14,0xca1c114cb2ea1c0943,0xca1af143572d3750e0,0xa1ba1436a286d250d7,0xe08ac6e1c214dc4b2e,0xa6e1c297acba870650,0x5d43882870e5370e18,0x40378d43741368f896,0x7335c601bdac1b981b,0x95437a6ea21b870853,0xdedd0dc38a2806e1c4,0xea6e6f6e585f6378d8,0x78dc38c287165e37b2,0xd9347d8370e38a1c69,0x92cf1b8be21b805ecb,0xa948835828bec1b805,0x720550dc38f2a06e1b,0xb631c6d8db18e221b8,0x61b6162c6f6c638c71,0x872454c3642c43912a,0x65d43832870453246a,0x27f9e31365e316a6eb,0xc434229b9bc4091aa0,0x8923540096f58c513a,0x54c3602b04dcdc34a2,0x870450246abbbb86d6,0x5ed66e1c7958dc3832,0x267c2bc6e99b9b8726,0x56946569465d9c8a97,0x55e212caa9e722ace4,0xa32b4a32b488b6a922,0xf10965549d9722cc5c,0xe54a41ca1483532a7,0x53c8361292786d854f,0x3291070a5eb2aa1bb1,0xfc396291965558dc39,0x1498dc397290965573,0xa1ba09b47c4b2aa1cb,0xded60dcc0da01bc6,0x30500dc38629b99ae3,0xe5ca02b0e64a01b87,0x378d8dede0df3fc437,0x9b287345e37b58de36,0x37370e74a1ce178dc3,0x2f65ec9a3ec1bd955,0xc893d43700b25940dc,0xa71a641b873c5c0dd3,0xe30e7ca56a71a76a76,0x530e84b68740528d38,0x986c854c3a22a61b29,0xe58a464a756370e8ca,0xd34e73889b67fd9550,0x69e52e00788494ea59,0x11534f88494ea4e8ba,0x43872f6b0ddca9a61b,0x29d75eb0e40a441c41,0x6e1cf158dc3962901,0xfdab0ae8107ff13968,0x140aede107485b6d01,0xd90afa101ae216722,0xea8c0ab40ab6d50a0f,0x5c41a19407f6a24875,0x7f6a448758283a52e9,0x104a487592b89f8e8c,0xb135a5e100aec1316d,0x5b6d0226ab0ae21016,0x6bb04078afc2f874c,0x202de17edb54213c36,0x991354c0ffcca8a8b3,0xadb4adb632e378be2f,0x88344281135440ff00,0x20ea0a1d3945f2217c,0x135783fc3aa2875252,0x43ad291075850eacbd,0xe2403fd037c1fe1d71,0xb8af9f1096804c112d,0xaede1075e5b6d01fca,0x5c3b128090ec0aa140,0x5285e63f215c8f0b9,0xf95123eae6055a055a,0x5444b9e52090d14a03,0x9523ea98931fca911f,0x2b87665620ec8a4138,0x15b6f15b6915b6f84c,0x41da16db40826b02bf,0x5088f0df2ba0502bc8,0xb0ed4ad9d3676b67c9,0x95b1e6c96cc0826b23,0x628104d48776b66456,0x21db17a09a98ef8834,0x94761dc160cc3b72a5,0x6b43a42b16f0efe8f8,0xda15ad0ebcad6874c5,0xb6d637215d477a8ae1,0xdd9795c3ba29107725,0xefe378b95c3bc2e721,0x2f3bc0a7d077814ff0,0x878050efca1df143bd,0xf8784537370f04bd4f,0x4f8788537370f0cbd4,0xd7ea88b3cf5fd7d93d,0xa22496a9f3cc8aab5f,0x7320ea0a1d3948821a,0x7725423ba996ff9972,0xb5fd7c8b3c10ef4a98,0x68e5023ba896fe6048,0xa878a54e94b0592108,0x78c54e6477532dfed8,0xb243c82a43c72a7e48,0xbff07e0896fe1e2953,0xa29254c242dfd03625,0x49550f24a44826d80b,0xabe1077c500a3f8046,0x36c544487905908092,0x786c892aa8785d2555,0xadb444879452112a1,0x9f6020221a889b7f5,0x86ac17077ff883cb28,0x5c20efca0107f00888,0x101ae90f30ba10110d,0x5b6c62a1386c0886aa,0x53d14621e71483cd29,0xff3fc5cff3f6da1e79,0x65b15b7f0f14a9d93c,0x43d12a43d02c4c8e2a,0xa1e9943d22a74a7df,0x518d51124554ec90f5,0xccb9399075450ea4a4,0x2a61dd1508e2a65b15,0x2811c544b62ac043c0,0x5921e29582c98c4348,0xa94a7e8896c5521e61,0x150f58ac90f54bc423,0x489dfbbfce593c4a5b,0x113bfcf07559cc66f5,0xd6143ab2915643a52d,0x533d0ed8a5c9de5f21,0x830f04b6f0eeca853d,0x3d82e73187ae522ce7,0xf544f402ce4b3922b4,0x8b9ed90c4f43492814,0x9ea99e87b254fc90f1,0x4f53f253fa1ed17d32,0x201d0f68a27bd4f54,0x31029eac1e87b656f4,0xcc71c631c65354adb6,0xa38c3dc2c739b6d3ff,0x7a058b66db43dd2e48,0x991554cf43de2a7e48,0x8d5111ffe7bd0f68be,0x7717c875c50eb4a451,0xc2a11554cf43b72972,0x2cc639e8878454c3b,0x44f434a28115544f4,0x1e87b45f7a227b164b,0x12415e2d3d0f7ca012,0x991209cc8904da0153,0x107865009f0a80467b,0x4878c59080f4c2112e,0x406b87aa50121e8140,0x41b03d7098f43df298,0x56da22638c4480487b,0x95921f015936805180,0x2482e0dffd04c7a1f0,0x2cff008cf43b82917,0xf58ba101ec841e214,0xa836a7a1ed97880d7,0xf7a011126040f7e015,0x3410a09cc213128048,0xfa2021f1160081ef30,0x607bcf7d109cd8489e,0x54c404b9102df00a52,0x10f90b18a09a6887c6,0x102dd4088932205ba1,0x44273c1344443e52c1,0x4a4c8f796f]) (by decide+kernel)
def stopd9_5:=stops 35 [0x4063e9018fe45a189f,0xdacf8fe81a3ea068fe,0x8fe81e3da078feb3e3,0x1e3fac68fe3b23fac5,0xecbf043765f9a88deb,0x18fe59e3face8fea06,0x12fc104897e8223fcf,0x122a0bf091405fb609,0x64f8609127c304897e,0x912fc246f17e12214,0x9017a387f091905fd0,0x4071fe20fe0941760]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 1365 998 [0xe969496c940303dc03,0x627b164843e96007d,0xc1e97ed281f7a5fb4a,0xc9cc304607b1f91801,0xc98ce133d32333dce3,0x9ef46e7a64667ab9e3,0xf7a5a525a9181ea11e,0x7ac5311e9ef4667bd1,0x9181ec11fb487a6460,0x8f4f3fb5464647a852,0x3de8dbd02ba393d329,0xf47dea9181e8119e70,0xe4b66a4607b1f91e9e,0xf4c8e8f7a301df27b3,0xd48c0f508dbcf4c8ec,0x4f7a333de8fbdcd29c,0xc1198932303d928c8f,0xe7a64647bde529181e,0xf408f93d1b7a05746d,0x6e9e967f7a3ef548c0,0x6ca89ef546055a055b,0xe99407a4511e943502,0x329cf4c9b2a47a857b,0xb6d0c3b6d0c3b6d93d,0x6a544f434a6d0edb43,0xf93996c90c0f4a0a81,0xf92599e996b54cf732,0xf7ad8aa9ef5b1513d2,0xd44f7302ad02ad02b4,0x207a2794824a3a8136,0x695ade7a64db523d61,0xf513d4a40cf939e645,0x5b3e4e7980928aa054,0x32a7ad1ef54f501db2,0xbc8a7d077c9ea8993d,0xe7799e994f96949663,0xf311354226dfd29d3d,0x3543dec24f3a582c9c,0xfebe459e08e74d2058,0x47502c1a89ef30245a,0x585533de92c0484049,0x7d4f7f044f78679126,0x4a6a8449788983de80,0x9a012b9d2d164f2f5,0x44f3a6902c2ab96f98,0x96e92cfc9e7f9fe2cf,0x5b9812d25a0932c2a9,0x3a53101253d40b12a2,0xe4b7912607896e0253,0xb25172541181725788,0x9ea57eafea8c8c8b96,0x59a8e79a2352e5ac94,0x7359b7264666a35ce3,0x82a4606a356234ffca,0x54a971ce4bfa3da8d7,0x1a1aad6ddbce4be8fb,0x889e3ca52302e8af79,0xc952e8a98932322e8a,0x302391d96d9d366647,0x52301db11ed75cb25b,0x8ecb8330e725f4663b,0xe6c1a60d3073103d1a,0xab806dfd4081b95780,0x12372af0792e040dc,0xceac040dceaa07925a,0x1b781e21373ab96c0d,0xea878465af52e31413,0x62bde24b4f019080b5,0x9508457fa024b6088b,0x5c15c031c6224bc88,0xb82be1017056c0b784,0xc0b86a224b4b81d080,0xb469a25b469a2a1386,0xfd1f7d722065d5c031,0x8f555522066156f025,0x19854c0a5c88198550,0x1f444cc6a65b2f808,0xc1bbf77e206afd96aa,0xc960ff3902fc1912f5,0x197981faa0667b79f2,0x7e4de7cfe4c8181ec0,0x44f62c900260667a5a,0xdb03d2f88076227a24,0xa20357eccd600e4f6d,0xe065b81dc55303a103,0xd4b084b6f440c0b8ea,0x6b1bce1ece10f07d72,0xa18666bfae5af444b9,0xf518e1e87efa40bfef,0x3da05ff4417d9200b,0xe806fbde8f7bc1105f,0x31b469a29fed1a6881,0x86a440f64096046302,0x103d60258b811a3221,0x1e9014b9103d623ea9,0xc542129eb96c0f5488,0x44826d224139b1152e,0x9080f4c2113e119ee6,0x2035e33b2582024897,0xcf683607ae151ea67e,0x8c028e3113bfd72225,0x5c95038101ec812c02,0xe8407ade119e932e4,0x2bd9425aa1506c0f6c,0x945b525a9de05b1c68,0x1915d6a8ae879562bb,0x1540902a23bb29d995,0x22b93de3baaa330126,0x812e54477d543b32a3,0x9b1410a02f19c5cc1a,0x3e972aa3b32807755d,0x7bad53dd5cf3b738db,0xd299a5cc0a80efa8ed,0xdeefcc077e876c9265,0xc7749480efb0ecb029,0xef5e2ad6a8dab9df43,0x89bbd4ca6cccb26a06,0xa60a5334b981502c9a,0x55280ddeac501bbd48,0xeb26aa6ef]) (by decide+kernel)
def stopd9_6:=stops 34 [0xc08bf6c08bd6c08bb,0xb1fdb06d97e0828cbf,0x17ad90176d88fcbf0d,0x17ad8317ad8317ed94,0x8feda4176da8176daf,0x2fcce5017eb223f9af,0x3f8aa8fe37e3f8dfa0,0x17ea1017aa1017625e,0x17f79017a19017a190,0xe2023f880a82fc77d4,0x66a09f133505fa048f,0x2c505f8998be2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 1472 550 [0x500b7a88a554ca2c0a,0xa5028214a43c8286aa,0xa554ca1050a85082,0xa6500a5540a1058a05,0x11d894667c5bd5452a,0x5ca050090d58a016f5,0x1f01dd548ec0a83310,0xd38605372f5c941da0,0x6c11064a20c14212a5,0x357280abd44736a651,0x129df77ea82148429c,0xbf462af521cdaf5289,0x988345429290292053,0x16289462af531cdae7,0x9b56a4994039b50284,0x59222af571cdaa9403,0x39e6922844883654b0,0x402df563df9a52a525,0x6fa89ef0080a202b3d,0x47bc4a0840486b0501,0xb7d40f7b14824c5bea,0xd60f7a9407bfa80488,0xf022620158dbc080b7,0xac638538420e1408c7,0x4e9442435929910100,0xa84b542f0d908057bc,0xd8e3715f38b535b1c5,0xa311074b964b5aef02,0x9c86b45b64576a6b5a,0x7ca20f17a3cae00593,0x12805cae21016b3910,0xe07ad515c4222b2442,0xa815007c23110adad,0xc4e9442435b2991111,0x83552942f0d908857b,0x8140b88a0d4ca51202,0x80a0d444b1402435c2,0x68a8d4ae4a0a0d500f,0xfe04d2e23b3284232a,0x79283b403e03b6f13f,0x8884a58f18952e2121,0x2841e288405045256,0x486bc501d7a88f3d43,0x4284142d084c5e4c40,0x7a98f3d44282d084e5,0xcf56a21220b144a31d,0x6a884d14424c75ea43,0xae4d500931d7a90f3d,0x8a421494475eae3cf5,0x88f3d79220f944210a,0x2201140486be501d7a,0x3cf548858521221595,0xcf510b4ba27ab9d7af,0xf28475eae3cf571223,0x87f57a8420288952bd,0x3faade2436028138b8,0xffc940feaa69fac240,0x115faf24421288554f,0x220a140486c2503417,0x9f13da0bf2bf5cf321,0xe5725c57eaa24057ea,0x10baf50844502984fb,0xa97280486c4502b171,0x85d5c48085d44a10b4,0xc04da215504565e4a8,0x121b19404cea22f358,0x979ad009f404880650,0x2179af789a013c99d7,0x899d5c5e6ad462675,0xd54a10b8b6f5471f5,0x902daa2179521ad009,0x6d51121a994c977bbe,0x121a91e51890d90a01,0x2011faa156f1215c95,0x11fa99e04047eae07c,0xe1b011fa889628bc22,0x80466aa5710151c04,0x28041fc022119ad81f,0x47810119ab81408430,0xa12d509c3602335112,0x6e2be76b535acc56d6,0x218972c96b5de05b1c,0xab0576ab6d0a64a05a,0xce4433288645eb795f,0xeb505740df2b88685a,0x3875005fd0ab5aa36a,0x5280e1d4417f329926,0x7f403e00bfc9482436,0x26d10aa822c2f2501,0x90d98a01b3511a7ac6,0x139a44352a090f2ca,0x244362a78d9af34f5a,0x6cd4869eac24069eb0,0x1054ad5c971a7ab518,0xf5928dfab9421a97ca,0xf30a1b39402b6a21b,0xd5c56d5437eae54529,0x1b952c794edca105ca,0x762436828056d54762,0x44a10c8ad41b572547,0x5039fd0a77ddf12bdf,0x8710d8a027d01263ad,0x958221c944382916ff,0x1d6a89cfe01014116,0xb421d15c4840486d25,0x526518eb54ce7f10ec,0xfd4424c75aa473fb52,0x911d6ab9cfea501cf,0x279fdc4fbeb2443328,0x9cfe01087a5210f0ae,0x202940486d4501d6a8,0x73ad5ee7f4887c5112,0x8eb55ce7f512273fb5,0xa51284d4ca10d0a650,0xb5940aa5c4426a027c,0x82135403e021350121,0x4844c76855bd142b92,0x4441288805ea10fca,0x44876de04cca5c0776,0xc28076a052d11108a8,0xe8815191111d816fb3,0x17a84432e50898ed4a,0x2c1521df811114a222,0x4b443cf2c44462c628,0x403b80262c1501dd01,0x6a12de888ec0b7d9e1,0x160ab8af9e6d4d6c71,0x222395ad4b5aefb6d0,0xd0160aa0af9896b546,0xeb391120bd1e57ea02,0x945ace44492e6d680e,0x6855ad51b575aa2b88,0x6652beafd5005a54c7,0x21e81436c2805a5447,0x7169551df94a3b60a5,0xa01d9a98ed0acd3135,0x1d994afa6a844b2a54,0x90f44a90db4a03b351,0xd914108091130a9880,0xb7aa333ea33363ca01,0x56a10fca2550ecd7bc,0x2d500ecd4c76850886,0x501d9a88ecca57c44b,0x3b228214a444d286dc,0xbcbcecd54775d9e140,0xa89ee755985345aa08,0x9af7bd5de86de501d9,0xad5e7bcecd4cf79d,0xafc8ecc4888856a11,0x1e7953994225952250,0x2be23b102227163c62,0x8a98c43d22a70dc0a0,0x5099c1403bb2a310fd,0x23baacfcccc57cc760,0x62bf]) (by decide+kernel)
def stopd9_7:=stops 32 [0x82fd60beb07f58a09f,0x5dd0505da80a32fc32,0x37a18bf0c10e5fa890,0x862792feb0fe1ab17e,0x4c47f1310c5f86885f,0x8c3f868c5f861552fc,0xfe189f0d789f0d78bf,0x82fc50c313f40317e2,0x4c7f9e51fc34827c34,0x13d1fcb2c7f4031fd6,0x13f1fc4f47b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 1905 1089 [0xd51e2ed422295a8b6a,0x3cbd402bf23bf444b2,0x15f11d8011140b111,0xeea9b3028076e51a15,0x5a6ad5423591df2bfc,0x688a658c4522da2289,0xf89fc573aace31150b,0x78ba7697dc5ccfa80a,0xe88aa5725dd17945d3,0x795f23f8ab26ab9355,0xa115ca9aa1158a22a9,0x62be67f15cf3eacf3a,0x5aacf3aacf3657cc76,0xb4b5aa842a62bf27f1,0x8b651168a22c944582,0x9d5015f13f8ae75598,0xd1e2ed422b96845629,0x2b9d567caf91fc56b3,0xfe2bcaf80ef95fefe,0x15128c4889056a0da8,0xa97abdf7a8cdcea079,0x2c78c62daa71158a22,0xa2791532a0fab4445c,0x9318a6314e66d40dce,0x533c8a9959e622e969,0xc524ca03c8ab1466e7,0x1373ab9e4548a1178a,0x445f2a5a2c9325e929,0x40715562df34a54a4a,0x26715502dd0acd3109,0x44b70080a115ca9a41,0x6e45042024cca81c55,0xb7a212e5009138aa81,0x9b24449281981c5560,0x5aa83ab9e6c9c1dfbd,0x61732ea05f7551db49,0x4c76230140cdc174a7,0xee94ce9291178bd7dd,0x945eacf3ef2bafbab8,0x1532bdf48ad22a6508,0x94eb2e65540a1ea269,0x43d54d22aa509a4542,0x88a1f83faaa230973d,0x349d6dae495a92d511,0x50faea63bf118ca9eb,0xa23317223296de2321,0x34144672861c4b589a,0x90f390c3b44612e722,0xfaea23bf4f90f21f3,0x973db21e721e7263d4,0x9c46b2e788d454e234,0x973ccfaea63bf11b0a,0x387305ce974e7fe236,0x237173df5d4477e9d7,0x76faea03a236973db2,0xefc4702a74e237953a,0x68288ce50c313ebab8,0xc1580381ab06d4c0c4,0x5563b1101ea2e40607,0x63f108e4511c4b687f,0x87ef44c0ccf82a2399,0x82b1620865f874007e,0xd30623a1582c42444f,0x2006f4d500c8f82ac1,0x5b76c8822177c15e0d,0x8377e230972206c7c1,0x1e5fcbfce430d29ce7,0x762d6684752ad55cfb,0x2a1f354cfaaa23b944,0xa73c1d644792dbc478,0x12e72e6d5cea88f45c,0x3911f0a23d9783b446,0x68ea1e63c7816b0657,0xd503e6a89f5543c879,0x76e5c3ce430f497c98,0xe58e23f1447d2b6599,0x90458e24094480288f,0x890658e67cd533eaa8,0x679ce5cbc7525c4842,0xd91214a00789f5563a,0x8bdf357beaa890658e,0x1251220b9121cb9121,0x5b425a27cd573eaa89,0xf9aae2be6d6d35beb,0x55fabfeb53d6bbedb4,0xa82ed8bf78aed1540b,0x3e6af2b88b858ce70b,0x48a2f5bcae24217390,0xf801f5aa2b89165ce4,0xd3071cbc82e186efdd,0xbaaa0667b551230ac1,0x623e1447b2981b5b56,0x46973d89c0c0f6aac0,0x30333daa891c54fc42,0x316212227b558b1001,0x63daadbb6441008076,0x2050c48f2adb5cf103,0x288d25cf0f3c491289,0x88fc511f4a23914471,0xb795aa812a1c48d2e7,0x6a03be27d954f549c3,0x625917cf4db2e9cf31,0xef99f656df892454e,0x2f27a84942dbc4932a,0x892454f5424b168495,0x365c0a31df33ecae79,0x27d951174b494962e9,0x3be27d95aa64d573be,0x711df73ecad253494f,0xeac111fcb1c8846a2a,0x4feea181424b950a80,0x52f242024c4a81efd4,0x75ceadf91424b16849,0x113d4c9528cf7ea67f,0x884c149499407f75aa,0x4d500933dfa91fdd6a,0x2ad4284f7eae7f75ae,0x4987503dfa89fdd630,0x9efd48feea2274f280,0x15a836ae4a9fdd4c49,0xa1264ad4efbbf5424c,0x9f79d9267bb5005fc4,0x44812890052211acb,0xa81eed4417f32a02ab,0x365a1268aa242024c2,0x55c9228cf76a60bf89,0x9400bfd525265002ff,0x855aaa9c4f76ae0bfa,0x91278a24e9434e1893,0x2454fefa24f963d528,0x5225196fccf7aaef89,0x388ac51154a250153a,0x24116388e658e23615,0xeb5500d60ba891c54e,0xfc4f7aa9ea93b4356e,0x974e9b45d29cc1a816,0x68ad59e6249153b258,0x465bf33dea89365a12,0xdead1e74be764a72fd,0x5adf80ed5326800f13,0x3289445a4a6a84a12a,0xb38db312dfb9ef544a,0x16fe477efbd9809b5,0x56aa0aaabeaff6605,0x29d05cc0a816fd476d,0x205bf31db670336a5d,0xbadfb8ec4a42d19d25,0x40f58ae4894a56a0da,0x90858f189ffe799f25,0x40f92a27a654135688,0xa65726207b9cbfa5fd,0x4f54a03d228cf92a67,0xa05075447c95a3d728,0x46d289f25728ab1407,0xa2a6541158c44832c4,0x15ea6f4bea81f2544c,0xd60651522bbe4af65,0x44852c446e2819456,0x218145ed40b32a27a8,0x684a62d75995ef7a99,0x2b07b5e501e9142539,0x451218a4515d73c0b3,0x226eab550054391091,0x27bc95a2a90c04af55,0xf25a170125e540e6ea,0xc4a12a096a4139e6ef,0x25df4b519cdd4cf73c,0xb9ba89e88bc5112d48,0x44f7a8ce6eac7b4227,0x942237940e6eb07ac2,0x97513d329ffa842243,0xbde894c90c0a2eea05,0x79407a6509505aeb2e,0x5495a836a02cbac1ef,0xdf77c4a57c45528942,0x63d1264a0509545029,0x44148afff3d9267cb5,0xb3d40a7faac1122ca2,0xc5d25d540f96a27bd4,0x2521684a22b890809c,0x7b55c9228cf96a67a,0x2d6cf5ca03daa64a94,0xca57c45628941d511f,0x4942238144f96bb0d7,0xaf52cd5029fda84224,0x894c92e6a07cb51361,0x7eaef96bdb0d684a32,0x361a81406c35028a1,0xad8e2d425a06c35013,0xd77816c71b8af9c5a9,0x795fabbde15daa3133,0xab3cc0a83d40da9ef4,0x4b8a814d544f6a80cf,0xc9e814d55476a79402,0x3d92ad6a8daa4f544,0x7bd4b2540a31265775,0xcf58a4125bd40aeea2,0xd687fb5b425b27aa25,0xf6da05335715f3b592,0xaecfd40b45f17d0f5d,0x94c5edef7ad0299ac0,0x40da9ef5bcae22f952,0xb692ba814b1540a83d,0x92daa0773513d8c0a,0x35b3d33b9ad9e81e50,0x2b3d5aa7eeade7a677,0xee6a27a25616a84ab,0x3deee6bdef577a5ad4,0xcc8aa9faae9ef77355,0x503c2a90ef93d9f273,0xef93d9f273cc04969,0x4a1e99e1568f7bc2a8,0xd12b4aa240f0aaa3b6,0xb3]) (by decide+kernel)
def stopd9_8:=stops 28 [0x1464fde0a327c4fc7b,0xfc7f6f17eb3778bf90,0x8bf40b1fd6547f1fd1,0xc7f5971fe79c7fa17,0x23f8a1d027e84827cb,0xf58fe7fe3f9fe8ff3d,0x7df03f8dc8fa3723fc,0xfaccc82fe40c093fe0,0xf2771fc8047f201905,0x7547]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 1127 584 [0x39854850a20a12d14b,0x7a1c7140726a27b9a5,0xd4cf79c9af7b9a539f,0x4e5ad3d12b4a07bce4,0xb850bf5487a2509e89,0x28055d44f4ca10abaf,0xa524520913d6f2838f,0xaaafb850bea244ad2,0x2aaa27bd4170140a1,0x501e80981ed141c814,0x30d4880cfd64ab7a28,0x6261095119fa994a44,0x8cfd6cad7e4443dc2c,0x67ea8078de14815089,0x46444467eb65b25280,0x4a552203975a2ba205,0x5531cbad95afc4889,0x29689ffe44ae2c6283,0x6313182a88e5d4ca42,0x5bca94039756021ee9,0xb638b5096f44472eb6,0xedb4060aae2be716a6,0x4b5aa314ff6b52d6bb,0x512d0182aa0ae18c14,0x9c894a5e8f2bf50822,0xbb79c895e5eb4072eb,0x85ac6055a8575a82bd,0x9e52090e44a0193511,0x19352185ab090185a9,0xb3ea6cf92a30b53126,0x78a1c914035aa23b32,0xaaa3b42bdea085290f,0xed0a01db14c96cc035,0xf2d313571ad551dd48,0xcea904e79d1094284a,0x41261693546253533d,0x41711421012164153d,0xf9521c99404a6a27bd,0xf6ab92053248a0121e,0x207bd46253583d5280,0x912c0ac9a12db3d61,0x85a625de05b1c682bb,0x57b13d6f2b809c15d2,0x51148ac6055a857254,0x8f12c53090e50a0189,0x148a98930c4a90a454,0x2be989033b59319095,0x5412694c4987dd4c73,0xe54a01f7511cca805,0xc7dd79ccaa44602a89,0x12e399551203995213,0xc477546666508efbda,0x88f1dd7941cb140d85,0xcf28397281acbc8efa,0x425b87ae3b12c4b024,0xc57ced6a6b44b22dad,0xbb509699ebbc0b638d,0x80467bd6f2bf577b42,0x4ca093cb518156d71e,0x4288f439828060544f,0x501e91467a6181523d,0x55ad51b549e99427a6,0x5af690f4c2fea07b2,0x1cc9402fea27a6504a,0x7a0511ea9407a4577a,0x6c96b44b32b5b425bc,0x7aefb6d0094ab8af9e,0xd6b40252a82be685a6,0x8cf7ade57cd29cfb,0xda0a9ca0504a45ae3d,0x9a280e3544f7aa302a,0x67a638d523d4288f43,0xf40a73d31c6a91ea14,0xceab312d4b5425a178,0x7abbd0e6ca038d513d,0x7cf79c6a99ef38d5ef,0x6897058c4b72da25b1,0x5a0950a12996312e4b,0xaa4a1541428a2d04b6,0xe70a03bf513dceab30,0xbf533dcf3eacf323d0,0xd4cf73cf939e667a63,0xcf680f79dfab9e98ef,0xbd28978512eca25d16,0x74a03bf513dcd29cc4,0xbcefd7bdcd29cfbd0e,0xd9e897c503de77ea67,0xf1225f169848962564,0x1cf140e65c4f5caf4c,0xac956f121407bafcd6,0x8457eb54e0682015f,0xd4ca8ff50241073e53,0x41b015fad945e118af,0x8057ab45710151c05,0xf008c57aa6547fa81a,0x56a9c0a0425f9402cf,0xab653090e80a6108af,0x2dad425aa1506c057,0xb638dc57ced6a6b44c,0x940b5b6ae592d6bbc0,0xe84b6c8aed56da155,0xa4bd6f2bf50824502d,0x75a82ba06f95eb3912,0x357aa302ada0ab0a05,0x43e02874450153a88c,0x8454ea030d542a314a,0x2a752186ac9425516a,0x30d59293d4afabf546,0x5a502a302adae54eaa,0xe8ca02a3511bcaf505,0xa257a450429487c250,0x562b939d18a8d486f2,0x81424c9684546a0379,0x3951aa8de54ca01bca]) (by decide+kernel)
def stop_d_9:=(((stopd9_0 ++ stopd9_1) ++ (stopd9_2 ++ stopd9_3)) ++ ((stopd9_4 ++ stopd9_5) ++ (stopd9_6 ++ (stopd9_7 ++ stopd9_8))))
theorem stop_l_9:stopL9 stop_d_9:=(LevelN_append (LevelN_append (LevelN_append stopl9_0 stopl9_1) (LevelN_append stopl9_2 stopl9_3)) (LevelN_append (LevelN_append stopl9_4 stopl9_5) (LevelN_append stopl9_6 (LevelN_append stopl9_7 stopl9_8))))
def stop_x_9:=toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9:291=stop_d_9.length:=by decide+kernel
def stop_d_10:=stops 25 [0x707f803f84b8fe487f,0xe907f443f981fd30ff,0xdd8fe45a3fe01fc50d,0x3fb61fc10fe1223f8,0xc7f17f1fc30fea07f4,0xfc50c7fa03fde1fc28,0x1207f1811]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=291) (nx:=stop_x_9) (stoph 1477 493 [0x97da597dad1ad152ed,0xd2dde5a09454c5b2a5,0x5ffb4b8e32ff6df4be,0x4bea22e758ed8ed8e3,0xf2f152f2f8ed8ed2c0,0xeabcbf54bcbcbf934a,0xe3e4faaa30552f2fe4,0x956230167ab91fe78,0xea8ba2fa3e59ebd51b,0x65a1190b5d5a32da32,0x8ba2fa3e5b2b1c7eb4,0x8d89aaffdbd1a8b756,0x2a631f52e8ba2e8ba6,0xb45fa597d16ef2d052,0x1d55a5f46bff69797f,0x1db1da580a9d4466ab,0x745d17f2a95e66ebd5,0x86b45d17cac5799fa9,0x2da367ea047cad5546,0x96d1fac46632552da3,0x7a9180c9d408eb3891,0x33752f2fe8f997a979,0x2ede8d467ea5e5fd1f,0x97a72f697c82f6b615,0x2dde5a0afd4c642ad1,0xb68ed8ed2ff6df4bed,0x2cd51197ac71de7b4,0x799aae65f9c76c7696,0xe6cb6d40765e5fcb4d,0x247cb8d5468aa5f997,0x5814a4602fb5323bce,0xaa4a4be8f97fa96046,0x80af27a3e602b1b935,0x606a23bfd68cb42331,0x57cbd34d5345ede8c4,0x3531ccab465d6ffd17,0xd3ed7a92e8b7796830,0xa352fa3405ed8eaad2,0x57aa34a6d2c061aa23,0xf3a75a4a4be61ebce9,0xaaa3ab52d925a7988a,0xd9d638cb68cb123e62,0x75232da3f588cc682a,0x475ccbf352311a1abe,0x32f368c0765e5fd1f3,0xcb8d941af46a35352f,0x197188bfd4b8cb8cb8,0xbc6a8bc730bc7c4b97,0xf2f8cb8cb1181ac650,0xbcbf98ba9797f30f52,0xfed2f212b6b7bcc7d4,0x4bd597b4be097b4bef,0xb465bbcb41b9a98fcd,0x511fbac76c76c76c76,0x5f1c6dec71972e0377,0x97efa5f37f5e7fea5e,0xea5fbe97ce0d7a01a,0x7a64607a847ce1d548,0x97ef47de9694971c62,0x7de971960465c6581e,0xf4b8cb0232e32c04f4,0xde96dec1d5ef4c8fbc,0x167ab9e96de96de96,0xa536c76c76b465bbfd,0x6303d5c5c05a2a27b1,0xa99ef2d55ef4b4a4bf,0xda32da32c48f4f796a,0x3866aa46640d52da32,0xaa9797fae46040d542,0x1f41d52ff7d2fe8fa0,0x573e8d4842a5fbe97d,0xffaa2c6b1e65d4745f,0x5c07f6a248f5ceab37,0x97559c817405d4177c,0x3ff53249ac3f52e83f,0xcf45f45d7b9fb45e66,0x745f4075124daa67a5,0xad6759f40b5124fad1,0x4556a8b8af40b5524f,0xeffd4745f58bd5722e,0x8bc82e047f1223ac65,0x745d2e76cf450ba52c,0x7f47fe896a19e2aad1,0xfe8a2a99c3fd174949,0x91fcc8aaa5b24b4f47,0xfd48b2a5d7a9f68b49,0xc5e8be3a8cb342b5d1,0xfcc90eb1fef3d4bd52,0xa322a5a7daf525d181,0x48b5cc5ea882a9355a,0x974a5f97aa5c00fe2,0xffa47a97d6e7a305e9,0xc1fc492aa5d2525fc1,0x965d56b83fa9255793,0x4f97a8fe50bd17c751,0x597d18f054c8fab345,0x4d6a8d7a9797fb45fa,0xb80f454491ab9d5665,0xf4c0bb82f20bce2f90,0x246af67fcf470bd272,0x3d5501dd1745f3d151,0x3d95524aa9759d179b,0x9bf58cb2f8cb396a5f,0xb1a97b52faa6ad4dea,0xd6bf8b90d5242a4d54,0x2fed62fb0b810ad449,0xb02e5b7adcbb82fed0,0x4375327ba979e2e597,0xd597585d9979c6a5e6,0x76a24fb5205ce973c5,0xf4fd51ce59dbd2fde8,0xb94154bfd2fd2fa1ea,0x5354bdad51d551222a,0xf82e0395513d22ab54,0xe72ebdef54607a581e,0x397503d9dea27ab9fd,0xe6d7bcf4b03d2c04f,0xbda1abefa5b7b189e9,0xb7a03e5563d2fef4bf,0xada9895346a74d4f1a,0xf9701f2a89e92354a4,0xf4e174a5f97965c0f7,0xe7cea07a581ef3e55e,0x5dffd00fa560f4b03d,0xbd174a8bd37a5f1d46,0x52e64c153285a974e4,0x6a8f6a9ef5a46a50b9,0xd497ad5167532aa6bd,0xfbc4b90b50260a8942,0x5ad302f4f8bd5512fe,0xede942e54bf4c15128,0xbdf4be982bd42d7d6c,0x3b6a7b57a61aa94356,0x5a63497f5cccaa9af5,0xeb994754a4b4ae71e6,0x29e45c86a810ad44a3,0x17ccb49699a5f3a45d,0x52354c5f34c12e9cd8,0xab7a79d292c5fa17af,0x255cff2d2642f53291,0xea39d2de969e862a25,0x99d5aa3eabd0cd5ca4,0x40756a27a4e56a8b7a,0xaf7bd5181e9607a44d,0x4b03d2c0f4c17f79d6,0xee7f89e9e74f3b15ef,0xd2dbd8c4f48762a079,0xb1ed375f7d2fef4bfb,0xc753e6a80d5bd01cea,0x39d513dcd29ccd5a9,0xe757bdcd29cfbd242a,0x6b0f4b03de73aa67bc,0x17520bd17c751965ad,0x33fcca32ade97534bd,0x6d56a906ad435fce93,0xa54d4b4ad51875312a,0xa483a92b5033fc4a32,0x655a97aaa05eab1974,0x4ba528cba42fd9ffd4,0x6f7f3a7b3fc4a32b46,0x3b3fd4a32beae7]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
def stop_x_10:=toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:25=stop_d_10.length:=rfl
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=25) (nx:=stop_x_10) (stoph 29 493 [0x33ea220b52f2f2f2f,0xd8af21d52cbcbcbcbc,0xf2fe372bc8954bcbf8,0xe382aa22d52]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 8412830485922752512
def wit : Circuit := ⟨[⟨.and,[0,3]⟩,⟨.or,[6,5]⟩,⟨.or,[6,4]⟩,⟨.and,[5,1]⟩,⟨.and,[8,3]⟩,⟨.and,[9,2]⟩,⟨.and,[6,9]⟩,⟨.or,[10,11]⟩,⟨.not,[7]⟩,⟨.not,[12]⟩,⟨.or,[2,14]⟩,⟨.or,[16,1]⟩,⟨.and,[17,15]⟩,⟨.and,[18,13]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 24) (p1 := 25) (p2 := 27) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127457__k14

theorem PEqualNP.Outside.V_meta_127457__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8412830485922752512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8412830485922752512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127457__k14.upper, PEqualNP.Outside.V_meta_127457__k14.lower⟩
