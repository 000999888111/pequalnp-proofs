import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_90583
noncomputable section
def op (d:Bool) (a b:ℕ):ℕ:=bif d then a|||b else a&&&b
def Al (R:ℕ -> ℕ) (d:Bool) (a b:ℕ):Prop:=(R a&&&R b)≤(bif d then 1 else 0)
def Z0:ℕ -> ℕ:=λ _=>0
inductive Sol (R:ℕ -> ℕ) (m T:ℕ):ℕ -> Set ℕ -> Prop
 | done {q:ℕ} {S:Set ℕ}:T∈S -> Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a∈S -> Sol R m T q (insert (a^^^m) S) -> Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S -> b∈S -> Al R d a b →
  Sol R m T q (insert (op d a b) S) -> Sol R m T (q+1) S
inductive Stp (m T:ℕ):ℕ -> ℕ -> Set ℕ -> Prop
 | done {S}:T∈S -> Stp m T 0 0 S
 | un {q u S a}:a∈S -> Stp m T q u (insert (a^^^m) S) -> Stp m T (q+1) (u+1) S
 | bi {q u S d a b}:a∈S -> b∈S -> Stp m T q u (insert (op d a b) S) -> Stp m T (q+1) u S
inductive Live (R:ℕ -> ℕ) (m T:ℕ):ℕ -> ℕ -> Finset ℕ -> Prop
 | stop:Live R m T 0 0 {T}
 | un {k t:ℕ} {a:ℕ} {U:Finset ℕ}:Live R m T k t (insert (a^^^m) U) →
  Live R m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b -> Al R d a b -> Live R m T k t (insert (op d a b) U) →
  Live R m T (k+1) t (insert a (insert b U))
def C (m:ℕ) (S:Set ℕ):Set ℕ:=S∪{0,m}
def Un (m a:ℕ) (S S':Finset ℕ):Prop:=∃U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R:ℕ -> ℕ) (d:Bool) (a b:ℕ) (S S':Finset ℕ):Prop :=
 a≠b∧∃U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
def Im (n:ℕ) (S:Finset ℕ):Set ℕ:=(λ x=>x&&&n) '' (S:Set ℕ)
def Lg (N m T i:ℕ):Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
structure W where
 s:Nat
 a:Nat
 b:Nat
 c:Nat
 r:Nat
 p:Nat
 q:Nat
 sp0:Nat
 spN:Nat
structure X where
 w:W
 s:Nat
 p:Nat
 q:Nat
 u:Nat
structure Cm where
 a:List Nat
 b:List Nat
def NN:Nat:=0x1d4
def AA:Nat:=0x7ffefffdfffafffdfffadfffb6fffdbb7ff7ffedbbfff6edffdddb5bffedb7ffedfffbfff6fffd7ffd7ffefffbffedfffbfff0000000000000000
def HX:Nat:=0x2224a40012480012000400090002800280010004001200040000000000000000000
def HY:Nat:=0x800100020005000200052000490002448008001244000912000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def mkWC (l s a b c r:Nat):W :=
 (λ p=>(λ q=>(λ pq=>⟨s,a,b,c,r,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land (Nat.shiftRight s NN) l)) (Nat.land s l)
def spW (d:Bool) (w:W):Nat:=Bool.rec (motive:=λ _=>Nat) w.sp0 (Nat.lor w.sp0 w.spN) d
def tGW (d:Bool) (v:List W):Nat -> Nat -> Nat :=
 List.rec (motive:=λ _=>Nat -> Nat -> Nat) (λ _ b=>b)
  (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (spW d w)) v
def wW0 (d:Bool) (l:Nat) (v:List W):Nat:=Nat.xor l (tGW d v 0 0)
def st (n:Nat) (f:Nat -> Bool):Bool:=f n
def sp (d:Bool) (l s:Nat):Nat :=
 Bool.rec (motive:=λ _=>Nat) ((λ x=>Nat.xor x (Nat.land x (Nat.shiftRight s NN))) (Nat.land s l))
  (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d:Bool) (l:Nat) (v:List W):Nat :=
 List.rec (motive:=λ _=>Nat) 0 (λ w _ ih=>Nat.lor (sp d l w.s) ih) v
def tGo (d:Bool) (l:Nat) (v:List W):Nat -> Nat -> Nat :=
 List.rec (motive:=λ _=>Nat -> Nat -> Nat) (λ _ b=>b)
  (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (sp d l w.s)) v
def twice (d:Bool) (l:Nat) (v:List W):Nat:=tGo d l v 0 0
def hit (f e:Nat):Bool:=Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0)) false (Nat.beq (Nat.land (Nat.land f HX) e) 0)
def hits (f:Nat) (m:List Nat):Bool:=(List.rec (motive:=λ _=>Bool) (false) (λ e _ ih=>(Bool.rec (motive:=λ _=>Bool) (ih) (true) (hit f e))) (m))
def flag (d:Bool) (l o:Nat) (w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def flag2 (d:Bool) (l o:Nat) (w:W):Nat :=
 (λ u=>Bool.rec (motive:=λ _=>Nat) (Nat.add u AA)
  (Bool.rec (motive:=λ _=>Nat) (Nat.add u AA) (flag true l o w) (Nat.beq u 0)) d) (Nat.land (sp false l w.s) o)
def app (x y:List Nat):List Nat:=List.rec (motive:=λ _=>List Nat) y (λ e _ ih=>e :: ih) x
def anyE (m:List Nat):Bool:=List.rec (motive:=λ _=>Bool) false (λ f t ih=>Bool.rec (motive:=λ _=>Bool) ih true (hits f t)) m
def fhit (f:Nat) (m:List Nat):List Nat :=
 List.rec (motive:=λ _=>List Nat) [] (λ e _ ih=>Bool.rec (motive:=λ _=>List Nat) ih (e :: ih) (hit f e)) m
def clq3 (m:List Nat):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ f t ih =>
  List.rec (motive:=λ _=>Bool) false (λ _ t1 _ =>
   List.rec (motive:=λ _=>Bool) false (λ _ _ _=>Bool.rec (motive:=λ _=>Bool) ih true (anyE (fhit f t))) t1) t) m
def clq4 (m:List Nat):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ f t ih =>
  List.rec (motive:=λ _=>Bool) false (λ _ t1 _ =>
   List.rec (motive:=λ _=>Bool) false (λ _ t2 _ =>
    List.rec (motive:=λ _=>Bool) false (λ _ _ _=>Bool.rec (motive:=λ _=>Bool) ih true (clq3 (fhit f t))) t2) t1) t) m
def clq5 (m:List Nat):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ f t ih =>
  List.rec (motive:=λ _=>Bool) false (λ _ t1 _ =>
   List.rec (motive:=λ _=>Bool) false (λ _ t2 _ =>
    List.rec (motive:=λ _=>Bool) false (λ _ t3 _ =>
     List.rec (motive:=λ _=>Bool) false (λ _ _ _=>Bool.rec (motive:=λ _=>Bool) ih true (clq4 (fhit f t))) t3) t2) t1) t) m
def clq6 (m:List Nat):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ f t ih =>
  List.rec (motive:=λ _=>Bool) false (λ _ t1 _ =>
   List.rec (motive:=λ _=>Bool) false (λ _ t2 _ =>
    List.rec (motive:=λ _=>Bool) false (λ _ t3 _ =>
     List.rec (motive:=λ _=>Bool) false (λ _ t4 _ =>
      List.rec (motive:=λ _=>Bool) false (λ _ _ _=>Bool.rec (motive:=λ _=>Bool) ih true (clq5 (fhit f t))) t4) t3) t2) t1) t) m
def rmF (f:Nat) (m:List Nat):List Nat :=
 List.rec (motive:=λ _=>List Nat) [] (λ e t ih=>Bool.rec (motive:=λ _=>List Nat) (e :: ih) t (hit f e)) m
def iN0 (xs:List Nat):Bool:=List.rec (motive:=λ _=>Bool) true (λ _ _ _=>false) xs
def iL1 (xs:List Nat):Bool:=List.rec (motive:=λ _=>Bool) true (λ _ t _=>iN0 t) xs
def iL2 (xs:List Nat):Bool:=List.rec (motive:=λ _=>Bool) true (λ _ t _=>iL1 t) xs
def sNG (cs:List Cm):Bool -> Bool :=
 List.rec (motive:=λ _=>Bool -> Bool) (λ _=>true)
  (λ c _ ih s=>Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (ih true) (iL1 c.b)) (ih true) (iL1 c.a))
    false s)
   (ih s) (iN0 c.b)) cs
def jRN (k:List Cm -> Nat) (f:Nat) (cs:List Cm):List Nat -> List Nat -> List Cm -> Nat :=
 List.rec (motive:=λ _=>List Nat -> List Nat -> List Cm -> Nat) (λ S O R=>k (⟨S,O⟩ :: R))
  (λ c _ ih S O R=>Bool.rec (motive:=λ _=>Nat)
   (Bool.rec (motive:=λ _=>Nat) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
   (Bool.rec (motive:=λ _=>Nat) (ih (app c.b S) (app c.a O) R) 0 (hits f c.b)) (hits f c.a)) cs
def bRN (m:List Nat):List Cm -> Nat :=
 List.rec (motive:=λ _=>List Cm -> Nat) (λ cs=>Bool.rec (motive:=λ _=>Nat) 2 1 (sNG cs false))
  (λ f _ ih cs=>jRN ih f cs [f] [] []) m
def rUW (d:Bool) (o:Nat) (v:List W):List Nat -> Bool :=
 List.rec (motive:=λ _=>List Nat -> Bool) (λ _=>false)
  (λ w _ ih m=>(λ u=>Bool.rec (motive:=λ _=>Bool)
   ((λ f=>Bool.rec (motive:=λ _=>Bool) (ih (f :: m)) true (hits f m)) (Nat.add u AA))
   (ih m) (Nat.beq u 0)) (Nat.land (spW d w) o)) v
def fLW (d:Bool) (o:Nat) (v:List W):List Nat :=
 List.rec (motive:=λ _=>List Nat) []
  (λ w _ ih=>(λ u0 =>
   Bool.rec (motive:=λ _=>List Nat) (Nat.add u0 AA :: ih)
    (Bool.rec (motive:=λ _=>List Nat) ih
     ((λ u1=>Bool.rec (motive:=λ _=>List Nat) (Nat.add u1 AA :: ih) ih (Nat.beq u1 0)) (Nat.land w.spN o)) d)
    (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def mkX (d:Bool) (_l o:Nat) (v:List W):List X :=
 List.rec (motive:=λ _=>List X) [] (λ w _ ih=>⟨w,w.s,w.p,w.q,Nat.land (spW d w) o⟩ :: ih) v
def rm (x y:Nat) (v:List W):(List W -> Bool) -> Bool :=
 List.rec (motive:=λ _=>(List W -> Bool) -> Bool) (λ h=>h []) (λ w _ ih h=>Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (ih (λ r=>h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def rm1 (x:Nat) (v:List W):(List W -> Bool) -> Bool :=
 List.rec (motive:=λ _=>(List W -> Bool) -> Bool) (λ h=>h []) (λ w _ ih h=>Bool.rec (motive:=λ _=>Bool) (ih (λ r=>h (w :: r))) (ih h) (Nat.beq w.s x)) v
def ins (o:W) (v:List W):(List W -> Bool) -> Bool :=
 List.rec (motive:=λ _=>(List W -> Bool) -> Bool) (λ h=>h [o]) (λ w t ih h=>Bool.rec (motive:=λ _=>Bool) (ih (λ r=>h (w :: r))) (Bool.rec (motive:=λ _=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def chd (f:Nat -> List W -> Bool) (g:Nat) (mk:(List W -> Bool) -> Bool) (z:Nat):Bool :=
 Bool.rec (motive:=λ _=>Bool) false (st z (λ z=>mk (f z))) (Nat.beq (Nat.land z g) g)
def kids (f:Nat -> List W -> Bool) (g e n z x y a c':Nat) (oa oc:Bool) (r0:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (Bool.rec (motive:=λ _=>Bool) false
   ((λ za =>
    Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) false (chd f g (rm1 a r0) (Nat.sub z y)) oa)
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool)
       (Bool.rec (motive:=λ _=>Bool) false (chd f g (λ h=>h r0) (Nat.sub za y)) (Nat.ble (Nat.succ (Nat.succ n)) e))
       true
       (Bool.rec (motive:=λ _=>Bool) false (chd f g (rm1 a r0) (Nat.sub z y)) oa))
      true
      (Bool.rec (motive:=λ _=>Bool) false (rm1 c' r0 (f za)) oc))
     (Nat.beq (Nat.land za g) g))
    (Nat.sub z x))
   (Nat.ble (Nat.succ n) e))
  true
  (Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false (rm a c' r0 (f z)) oc) oa)
def mR_ (nr:Nat) (f:Nat -> List W -> Bool) (m g e n z:Nat) (v:List W) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool :=
 (λ w=>(λ z0=>(λ zb =>
  Bool.rec (motive:=λ _=>Bool) false
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     ((λ pq=>ins ⟨s,x,y,w,nr,p,q,Nat.xor p pq,Nat.xor q pq⟩ v (kids f g e n z0 a.c c.c a.s c.s oa oc)) (Nat.land p q))
     false (Nat.beq s m))
    false (Nat.beq s 0))
   (Nat.beq (Nat.land zb g) g))
  (Bool.rec (motive:=λ _=>Nat) (Bool.rec (motive:=λ _=>Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (Bool.rec (motive:=λ _=>Nat) (Nat.sub z0 c.c) z0 oc) oa))
  (Nat.sub (Nat.add z (Nat.land a.c c.c)) w))
  (Nat.lor x y)
def mid (f:Nat -> List W -> Bool) (m g e n z:Nat) (v:List W) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool :=
 mR_ 0 f m g e n z v a c oa oc s p q x y
def oaF (u s':Nat):Bool:=Bool.rec (motive:=λ _=>Bool) (Nat.beq (Nat.land u s') u) true (Nat.beq u 0)
def oaT (u q':Nat):Bool:=Bool.rec (motive:=λ _=>Bool) (Nat.beq (Nat.land u q') 0) true (Nat.beq u 0)
def f0 (h:W -> W -> Bool -> Bool -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool :=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false (h a c true true s p q x y) oc) oa
def f1 (h:W -> W -> Bool -> Bool -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool :=
 Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (h a c false true s p q x y) oc) (h a c true oc s p q x y) oa
def f2 (h:W -> W -> Bool -> Bool -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool:=h a c oa oc s p q x y
def pair (h:W -> W -> Bool -> Bool -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool) (a c:X):Bool :=
 X.rec (motive:=λ _=>Bool) (λ a s p q u=>X.rec (motive:=λ _=>Bool) (λ c s' p' q' u'=>(Bool.rec (motive:=λ _=>Bool) (h a c (oaT u q') (oaT u' q) (Nat.lor s s') (Nat.lor p p') (Nat.lor q q') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (oaF u p') (oaF u' p) (Nat.land s s') (Nat.land p p') (Nat.land q q') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p:X -> Bool) (xs:List X):Bool:=(List.rec (motive:=λ _=>Bool) (false) (λ c _ jh=>(Bool.rec (motive:=λ _=>Bool) (jh) (true) (p c))) (xs))
def pairs (h:X -> X -> Bool) (xs:List X):Bool :=
 (List.rec (motive:=λ _=>Bool) (false) (λ a r ih=>(Bool.rec (motive:=λ _=>Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q:Nat) (h:X -> X -> Bool) (xs:List X):Bool :=
 List.rec (motive:=λ _=>Bool) false
  (λ a _ ih=>Bool.rec (motive:=λ _=>Bool) ih (scan (λ c=>Bool.rec (motive:=λ _=>Bool) (h a c) false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
def pairsQ (q q':Nat) (h:X -> X -> Bool) (xs:List X):Bool :=
 List.rec (motive:=λ _=>Bool) false
  (λ a _ ih=>Bool.rec (motive:=λ _=>Bool) ih
   (List.rec (motive:=λ _=>Bool) false (λ c _ jh=>Bool.rec (motive:=λ _=>Bool) jh (h a c) (Nat.beq c.s q')) xs)
   (Nat.beq a.s q)) xs
def fs (xs:List X):List X:=List.rec (motive:=λ _=>List X) [] (λ a _ ih=>Bool.rec (motive:=λ _=>List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h:X -> X -> Bool) (xs:List X):Bool :=
 List.rec (motive:=λ _=>List X -> Bool) (λ _=>false)
  (λ a r ih zs=>Bool.rec (motive:=λ _=>Bool) (ih (a :: zs))
   (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (ih zs) true (scan (h a) zs)) true (scan (h a) r))
   (Nat.beq a.w.r 0)) xs []
def pairsS (h:X -> X -> Bool) (xs:List X):Bool:=pairs h (fs xs)
def nots (f:Nat -> Nat -> List W -> Bool) (l m g e n z q:Nat) (v r:List W):Bool :=
 (List.rec (motive:=λ _=>Bool) (false) (λ a _ ih=>(Bool.rec (motive:=λ _=>Bool) (ih) (true) ((Bool.rec (motive:=λ _=>Bool) ((st (Nat.xor a.s m) (λ s=>(st (Nat.sub z a.c) (λ z=>ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v=>(Bool.rec (motive:=λ _=>Bool) ((Bool.rec (motive:=λ _=>Bool) (false) (chd (f s) g (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=λ _=>Bool) (false) (chd (f s) g (rm1 a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def cGW (l:Nat) (v:List W):Nat -> Nat -> (Nat -> Nat -> Bool) -> Bool :=
 List.rec (motive:=λ _=>Nat -> Nat -> (Nat -> Nat -> Bool) -> Bool)
  (λ a b k=>k a (Nat.xor l b))
  (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def n0G (f:Nat -> Nat -> List W -> Bool) (l m g e n z q miss o0:Nat) (v r:List W):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ a _ ih=>Bool.rec (motive:=λ _=>Bool) ih true
  (Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool) false
    ((λ okRm=>(λ okKp =>
     Bool.rec (motive:=λ _=>Bool) false
      (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 =>
       ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' =>
        Bool.rec (motive:=λ _=>Bool)
         (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z1 a.c)) okKp)
         true
         (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 a.s v') z1) okRm)))))
      (Bool.rec (motive:=λ _=>Bool) okKp true okRm))
     (Nat.ble (Nat.succ n) e))
     (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
    (Nat.beq (Nat.land a.spN miss) miss))
   false (Nat.beq (Nat.succ a.s) q))) r
def nt0 (f:Nat -> Nat -> List W -> Bool) (l m g e n z q:Nat) (v:List W):Bool :=
 cGW l v 0 0 (λ c0 o0=>n0G f l m g e n z q (Nat.xor l c0) o0 v v)
def pos (t:Nat):Bool:=match t with|0=>false|_+1=>true
def wst (d:Bool) (l:Nat) (v:List W):Nat:=Nat.xor l (twice d l v)
def node (f:Nat -> List W -> Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X -> X -> Bool) -> List X -> Bool):Bool :=
 (λ h=>(λ xs=>Bool.rec (motive:=λ _=>Bool) (go (pair (f0 h)) xs)
  (Bool.rec (motive:=λ _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wW0 d l v) v))
 (mid f m g e (Nat.pred n) z v)
def frz (v:List W):List W :=
 List.rec (motive:=λ _=>List W) [] (λ w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ :: ih) v
def max0 (v:List W):Nat :=
 List.rec (motive:=λ _=>Nat) 0 (λ w _ ih=>Bool.rec (motive:=λ _=>Nat) ih (Bool.rec (motive:=λ _=>Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def midO (thr:Nat) (f:Nat -> List W -> Bool) (m g e n z:Nat) (v:List W) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool :=
 Bool.rec (motive:=λ _=>Bool) (mid f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def nodeO (thr:Nat) (f:Nat -> List W -> Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X -> X -> Bool) -> List X -> Bool):Bool :=
 (λ h=>(λ xs=>Bool.rec (motive:=λ _=>Bool) (go (pair (f0 h)) xs)
  (Bool.rec (motive:=λ _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wW0 d l v) v))
 (midO thr f m g e (Nat.pred n) z v)
def prd (t:Nat) (h:Nat -> Bool):Bool:=match t with|0=>false|n+1=>h n
def cv (d:Bool) (l:Nat) (v:List W) (b:Bool):Bool :=
 Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d:Bool) (l e:Nat) (v:List W) (F:Nat -> Bool):Bool :=
 (λ n=>Bool.rec (motive:=λ _=>Bool)
  (Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) (F 0)
      (Bool.rec (motive:=λ _=>Bool) (F 0) (Bool.rec (motive:=λ _=>Bool) (F 0) false (clq6 (fLW d (wW0 d l v) v))) (Nat.ble 6 n))
      (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e))
     (Bool.rec (motive:=λ _=>Bool) (F 0) (Bool.rec (motive:=λ _=>Bool) (F 0) false (clq5 (fLW d (wW0 d l v) v))) (Nat.ble 5 n))
     (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e))
    (Bool.rec (motive:=λ _=>Bool) (F 0) (Bool.rec (motive:=λ _=>Bool) (F 0) false (clq4 (fLW d (wW0 d l v) v))) (Nat.ble 4 n))
    (Nat.beq (Nat.succ (Nat.succ n)) e))
   ((λ m=>Bool.rec (motive:=λ _=>Bool)
    ((λ r=>Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (F 1) (F 0) (Nat.beq r 1)) false (Nat.beq r 0)) (bRN m []))
    (F 0) (iL2 m)) (fLW d (wW0 d l v) v))
   (Nat.beq (Nat.succ n) e))
  (Bool.rec (motive:=λ _=>Bool) (F 0) false (rUW d (wW0 d l v) v [])) (Nat.beq n e)) v.length
def ntC (d:Bool) (l:Nat) (f:Nat -> Nat -> List W -> Bool) (m g e n z q:Nat) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) (nt0 f l m g e n z q v) (nots (λ q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def mv (F:Nat -> Nat -> Nat -> List W -> Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool :=
 (λ n=>Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>ntC (pos s) l (λ q z v=>tst (pos s) l (Nat.sub k s) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC (pos s) l (λ q' z v=>tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (λ y =>
   node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q')))
   m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true
   (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q))))
  m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true
  (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g:Nat) (fuel:Nat):Nat -> Nat -> Nat -> List W -> Bool :=
 Nat.rec (motive:=λ _=>Nat -> Nat -> Nat -> List W -> Bool) (λ _ _ _ _=>true)
  (λ _ ih k t z v=>Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def lk1 (l m g K:Nat) (fuel:Nat):Nat -> Nat -> Nat -> List W -> Bool :=
 Nat.rec (motive:=λ _=>Nat -> Nat -> Nat -> List W -> Bool) (λ _ _ _ _=>true)
  (λ _ ih k t z v=>Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (mv (look l m g K) l m g k t z v y) true
    (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Rep (v:List W) (S:Finset ℕ):Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
def segsX:List (ℕ×ℕ):=[(63,78),(78,93),(93,96),(96,110),(110,124),(124,139),(139,141),(141,155),(155,157),(157,172),(172,175),(175,190),(190,205),(205,208),(208,223),(223,226),(226,229),(229,232),(232,246),(246,249),(249,251),(251,254),(254,257),(257,261),(261,265)]
def segsY:List (ℕ×ℕ):=[(265,277),(277,280),(280,284),(284,287),(287,302),(302,306),(306,309),(309,312),(312,327),(327,339),(339,342),(342,346),(346,349),(349,364),(364,367),(367,370),(370,385),(385,388),(388,390),(390,405),(405,420),(420,422),(422,437),(437,452),(452,467)]
def segOk (s:ℕ×ℕ):Bool:=decide (s.1 < s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) &&
 !AA.testBit s.1&&!AA.testBit s.2
def bitsOf (L:List (ℕ×ℕ)):ℕ:=L.foldr (λ s x=>2 ^ s.2|||x) 0
def Same (L:List (ℕ×ℕ)) (i j:ℕ):Prop:=∃s∈L,s.1 < i∧i < s.2∧s.1 < j∧j < s.2
def Good (l s:ℕ):Prop:=(∀i j,Same segsX i j -> l.testBit i=true -> l.testBit j=true -> s.testBit i=s.testBit j) ∧
 (∀i j,Same segsY i j -> l.testBit i=true -> l.testBit j=true -> s.testBit (NN+i)=s.testBit (NN+j))
def pk (n:ℕ) (f:ℕ -> ℕ):ℕ:=∑ j∈Finset.range n,f j*2 ^ (5*j)
def isPk (n x:ℕ):Prop:=∀i,x.testBit i=true -> i % 5=0∧i / 5 < n
def fl (w:W) (j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
def cnt (v:List W) (j:ℕ):ℕ:=(v.map (λ w=>fl w j)).sum
structure WOk (P:List ℕ) (w:W):Prop where
 pa:isPk P.length w.a
 pb:isPk P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀j < P.length,w.a.testBit (5*j)=true -> w.s&&&P.getD j 0=0
 cb:∀j < P.length,w.b.testBit (5*j)=true -> w.s&&&P.getD j 0=P.getD j 0
def Cl (P:List ℕ) (T k:ℕ) (b:ℕ -> ℕ) (S:Finset ℕ):Prop:=∀j < P.length,∀q,q+b j < k →
 ¬ Sol Z0 (P.getD j 0) (T&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l:ℕ) (w:W):Prop where
 ep:w.p=Nat.land w.s l
 eq:w.q=Nat.land (Nat.shiftRight w.s NN) l
 es0:w.sp0=sp false l w.s
 esN:w.spN=Nat.xor w.q (Nat.land w.p w.q)
structure StOk (P:List ℕ) (T l k z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 wok:∀w∈v,WOk P w
 good:∀w∈v,Good l w.s
 spok:∀w∈v,SpOk l w
 bud:∃b:ℕ -> ℕ,(∀j < P.length,b j≤15)∧Cl P T k b S∧z=pk P.length (λ j=>16+b j-cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀i,l.testBit i=true -> Lg NN m T i∧AA.testBit i=true
 hP:∀j < P.length,P.getD j 0&&&m=P.getD j 0∧T&&&P.getD j 0≠0∧T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (λ _=>16)
inductive Shp (o a c:W) (v:List W):Bool -> Bool -> List W -> Prop
 | ff {r}:(a :: c :: r).Perm (o :: v) -> Shp o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v) -> Shp o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v) -> Shp o a c v false true r
 | tt {r}:r.Perm (o :: v) -> Shp o a c v true true r
inductive LGt (R:ℕ -> ℕ) (thr m T:ℕ):ℕ -> ℕ -> Finset ℕ -> Prop
 | stop:LGt R thr m T 0 0 {T}
 | un {k t a:ℕ} {U:Finset ℕ}:LGt R thr m T k t (insert (a^^^m) U) -> LGt R thr m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b -> ((R a=0∨R b=0)∨thr < op d a b) →
  LGt R thr m T k t (insert (op d a b) U) -> LGt R thr m T (k+1) t (insert a (insert b U))
def rawP:List ℕ:=[0x1fff81fff860000007ff000003bfff0ec000008081d40b0524c14a02d600c48065906280cb032c41a7034e0000000000000000195e32bc657a52bde5785d578649bc894af44be4baadf0ed2bc0185bffe1b0000c0003fff000017ffd0000fffbffedfffbfffaaaaaaaaaaaaaaaa,0x1fff8000000001fffb0fffc030007ffe183fff60c0000c1188ac4111dcc47708ac626291329135c26609dcc4d209b60000000000000000262a4c55d8a82c5438aa978ab0b554133153a5a189c6d60cc541c318000c37ffedfff80006000100017ffe0003ffec0003fffcccccccccccccccc,0xfffc0000fffc0000c000000000380007ffec03fff6e0000c024120cd028144a87150e250b82829289c5171418ca1b1424000000000000000043b4e7688ed0b7684ed0c1ed121e693a1da2f6cc10f766e0769c0340000d80000dfffbfff6fffc00017ffefff8000dfff8000f0f0f0f0f0f0f0f0,0x7ffe00000000fffdfffa000000fffd800007ffedb800000000155802328da4e581314262869b314db04d109a42690935c26b8000000000000000074c6898d1318b98d731a0631a0a78da0263338edb918702498ddd800000db7ffe000000006fffd7ffc00000000000dfffbfffff00ff00ff00ff00,0x7ffefffdfffa00000000000000fffdbb7ff00000000000000019d353c300070601c1838304e3c171c071e0e3838e01c6038c0000000000000000078f8f1f1e3e2c1f183e0183e04c7f1bb47c43f08221f82491f1ddb5bffe000000000000006fffd7ffd7ffefffbffe00000000ffff0000ffff0000,0x7ffefffdfffafffdfffadfffb60000000000000000000000001d9b5bfc09b7f809fe03fc00fc007e007e00fc03f001f803f0000000000000000007f00fe01fc02fe01fc02dfc036f800007807c00103e00481e01ddb5bffedb7ffedfffbfff0000000000000000000000000000ffffffff00000000]
def xw (e:ℕ×ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def rawL (E:List (ℕ×ℕ)):List ℕ:=rawP ++ E.map xw
def six:List (ℕ×ℕ):=[]
def rawG:List ℕ:=rawL six
def FPM:ℕ:=2 ^ 64-1
def FULL:ℕ:=2 ^ NN-1
def TG:ℕ:=0x7ffefffdfffafffdfffadfffb6fffdbb7ff7ffedbbfff6edffdddb5bffedb7ffedfffbfff6fffd7ffd7ffefffbffedfffbffffeeaece0fae8a800
def kmG0:Array Nat:=#[0x0,0x195e32bc657a52bdfff85fff8649bc897ff44be4bbfff0ed2bc0185bffe1b0524c14a3fff00c497ffd0628fffbffedfffbfffaaaaaaaaaaaaaaaa,0x262a4c55fff82c5438aa9fffb0fffc133157ffe18bfff60cc541c3188acc37ffedfff88ac6262913297ffe2663ffec4d23fffcccccccccccccccc,0x0,0x43b4fffc8ed0fffc4ed0c1ed121e693a1da7ffec13fff6e0769c034120cd82814dfffbfff6fffc28297ffefff9418dfff9424f0f0f0f0f0f0f0f0,0x0,0xffffffffffffc7f38fe5fffffffffffffffcff1a67fffffffffffffffff25f1e7ffffffffffffffffffffffffffff7ce3f9c7ffff00ffffff00ff,0x0,0x7ffe898d1318fffdfffa0631a0fffda02637ffedb918702498ddd802328db7ffe131426286fffd7ffc4d109a42690dfffbfffff00ff00ff00ff00,0x0,0x7ffecdddfff8fffdfffa9fffb0fffdb33777ffedbbfff62cdddddb1abacdb7ffedfffaeac6fffd7ffd7ffebe63ffedfffbfffffccffccffccffcc,0xffffffffffffc9f7ffff3ffffffffffffffd3f3bff1f9b5ffffffffffff2fffffbd78faf1ffffffffffffffffffff3de4ffffffff0f0fffff0f0f,0xfffffffffffffffffffffffffff80e44f83ffffffffffffffffffffffffffffffffffffffbfc3efe3ffe1ffc7ff1fffffffffffffffff0000ffff,0x0,0xfffffffffffffffffffffffffffffe57f97ffffffffffffffffffffffffffffffffffffffffe3fff3ffffffe7ffffffffffffffffffffccccffff]
def kmG1:Array Nat:=#[0x0,0x7ffefffdfffac1f183e0183e04fffdbb7ff43f08221f82491f1ddb5bffe0070601c1838306fffd7ffd7ffefffbffe1c6038c0ffff0000ffff0000,0x0,0x0,0x0,0xffffffffffffffffffffffffffffffe4fe3fffffffffffffffffffffffffffffffffffffffffffffffff1ffe7ff9fffffffffffffffffff00ffff,0x0,0xfffffffffffffffffffffffffff8727fffffc71347fffffffffffffffffffffffffffffff9fccefe4ffffffffffff7fa3ff47ffffffff00ff00ff,0x0,0xfffffffffffffffffffffffffffffe7ffffffff3cffffffffffffffffffffffffffffffffffeefff6fffffffffffffff3ffffffffffffccffccff,0x0,0x0,0xffffffffffffffffffffffffffffffc7ffffc933ffe89d9ffffffffffffffffffffffffffdff47fffeff63fe8ffff3fe4ffffffffffff0f0f0f0f,0x0,0xffffffffffffffffffffffffffffffd7fffffff3ffffff9fffffffffffffffffffffffffffff6ffffffffffeefffffff6ffffffffffffcfcfcfcf]
def kmG2:Array Nat:=#[0x0,0x0,0x7ffefffdfffafffdfffadfffb6f800007807c00103e00481e01ddb5bffedb7ffedfffbfff0fc007e007e00fc03f001f803f00ffffffff00000000,0x0,0x7ffefffdfffafffdfffadfffb6fffc137957ffe18bfff68de55ddb5bffedb7ffedfffbfff6fe297f297ffefe63ffedfd23fffffffffffcccccccc,0x0,0x7ffefffdfffafffdfffadfffb6fe693a7da7ffed13fff6e1f69ddb5bffedb7ffedfffbfff6fffc7e297ffefffbf18dfffbf24fffffffff0f0f0f0,0xfffffffffffffffe1a87e2a879ffffffb50fffffc5520f13fffff7f7e2bf4ffff3ffffd29ffffff9a6fffff34fcd3be58fcb15555555555555555,0x0,0xfffffffffffffffe3aaffffff9ffffffb55fffffcfffff1ffffff7ffeaff7fffffffffdadffffffbaffffff76fffffedaffffdddddddddddddddd,0x7ffefffdfffafffdfffadfffb6fffda07e37ffedbbf874a5f8dddb5bffedb7ffedfffbfff6fffd7ffc7f10fe43f90dfffbfffffffffffff00ff00,0xfffffffffffffffe5ed7e3ed7bffffffbdafffffd7fffff3fffff7f7e2ffcffffffffffffffffff9afffffffffcdbfffffcb5f5f5f5f5f5f5f5f5,0x0,0x0,0x0]
def kmG3:Array Nat:=#[0xffffffffffffffffffffe6b9f9ffffffb73ffffffd5a7f37fffffff7f2bffffff3fffff29ffffffffefffffb4fed3ffffffffff55ff55ff55ff55,0x0,0xfffffffffffffffffffffffff9ffffffb77fffffffffff3ffffffffffafffffffffffffadfffffffffffffff6ffffffffffffffddffddffddffdd,0x0,0x0,0x0,0x0,0x0,0xffffffffffffffff9be7fabe7dffffffffffffffe75f8f5bffffffffffff4ffff3ffffd39ffffffffffffffffffffbe78fcf1ffff5555ffff5555,0x0,0x0,0x0,0x0,0x0,0x0]
def kmG4:Array Nat:=#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xfffffffffffffffffffffffffffffffffd0fffffc7f20f93ffffffffffffffffffffffffffffffffa6ffffff4ffd3bfd8ffb1ffffffff55555555,0x0,0xfffffffffffffffffffffffffffffffffd5fffffcfffff9fffffffffffffffffffffffffffffffffafffffff6ffffffdaffffffffffffdddddddd,0x0,0xfffffffffffffffffffffffffffffffffdafffffd7fffff3ffffffffffffffffffffffffffffffffaffffffffffdbffffffb5fffffffff5f5f5f5,0xfffffffe2757ffffffffe8754f4aabfcfffc5a5e7e3929f3ffff3ee7fffbeee233b88ffff9fffefffeeca3ffff6233ffff6493333333333333333]
def kmG5:Array Nat:=#[0xfffffffe677fffffffffffffcf4bbffdfffc5bfefffff9ffffff3efffffbfef27fbcaffff9ffffffffeeabfffffffffffffffbbbbbbbbbbbbbbbb,0x0,0x0,0xfffffffeafd7ffffffffe9fd5f5eebfefffffffe7ffffff3ffff3fe7ffffeee37ffffffffffffeffffffffffff63bfffff66df3f3f3f3f3f3f3f3,0x0,0x0,0x0,0xffffffff375fffffffffee75effffffcffffffffff3979f7fffffee7fffffffff3b9cffffffffffffeedb3ffff6b3ffffffffff33ff33ff33ff33,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def kmG6:Array Nat:=#[0xfffffffffffffffffffff87f4ffffffffffc7f5e7e3fabfbfffffffffffbefe633f98ffffffffffffffffffffffff3ffffec9ffff3333ffff3333,0x0,0x0,0x87ff0ffe1ffdffffffffffffffffffffffffffffffffffffffe66cac3ffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffff,0x9fff3ffe7fffffffffffffffffffffffffffffffffffffffffe67cfffffffffffffffffffffffffffffffffffffffffffffffaaaaffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x8bffffffffff47fe8ffdffffffffffffffffffffffffffffffeae7fffff65b1ffffffffffffffffffffffffffffffffffffff00ff00ffffffffff,0x0]
def kmG7:Array Nat:=#[0xafffffffffff6ffebfffffffffffffffffffffffffffffffffebe7fffffe7ffffffffffffffffffffffffffffffffffffffffccffccffffffffff,0xfffffffffffffffffffffffffffaabfcffffda5f7ff92df3fffffffffffffffffffffffff9fffefffefea3fffff233fffff49ffffffff33333333,0x0,0x0,0x0,0x0,0x0,0x0,0x80ff01fe03fd01fe03fd203fc9ffffffffffffffffffffffffe264a403f64807f601fc03fffffffffffffffffffffffffffff00000000ffffffff,0x99ff33fe67ff53fffffd7fffcfffffffffffffffffffffffffe27cfffff7f857fe15fffffffffffffffffffffffffffffffffaaaaaaaaffffffff,0xa6ff4dfffffd2dfe3bffbffff9ffffffffffffffffffffffffe3e7bc8bfe7ffffffffc8bfffffffffffffffffffffffffffffccccccccffffffff,0x0,0x0,0x0,0x0]
def kmG8:Array Nat:=#[0x0,0xffff89ff13fdffffffff263fe9fffffffffffffffffffffffffffca633fffffff731fe63fffffffffffffffffffffffffffffff00ff00ffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffffffffc1ff83fd383fcdfffffffffffffffffffffffffffffffff64f07f7c1ff83fffffffffffffffffffffffffffffffff0000ffffffff,0x0,0x0,0x0,0x87070e0e1c1dffffffffffffff380e44b83fffffffffffffffe62cac3cfffffffffffffffb1c3e8e3f8e1f1c7c71fffffffff0000ffff0000ffff,0x9f5f3ebe7d7fffffffffffffff79becdffffffffffffffffffe63cfffffffffffffffffffb1c7fffff8e3ffffffffffffffffaaaaffffaaaaffff]
def kmG9:Array Nat:=#[0xa72f4e5ffffdfffffffffffffffffe57b97fffffffffffffffe7efbcbeffffffffffffffff3e3f9f3fffff3e7ffffffffffffccccffffccccffff,0x0,0xc7b7fffe9eddffffffffffffff3e6f7ebdbffffffffffffffffe2fed3cfffffffffffffffffffeae3ffffffffd71ffffffffff0f0fffff0f0ffff,0x0,0x0,0x0,0xffff8f8f1f1dffffffffffffffffffe4be3ffffffffffffffffffcae3effffffffffffffffffffffffcf1f9e7e79fffffffffff00ffffff00ffff,0x0,0x8b39ffffffff46728ce5ffffff58727ffffcc71247ffffffffeaa7fffff25b1a7ffffffff964ceb24ffffffffffff6ca3d94700ff00ff00ff00ff,0x0,0x0,0x0,0xcbbdfffffffffffecef5ffffff5e7b7ffffffffe57fffffffffea7ffffffdb9b7ffffffffffffeba6ffffffffffffffffdd67f0fff0fff0fff0ff,0xffff1897ffff4897ffff3fffffffffc7fffd0933ff08991ffff3fdbffff2fffffb578eaf1daf47fffed763ae8ffff35e4ffff0f0f0f0f0f0f0f0f,0xffff3abfffff5abfffff7fffffffffcffffd4bf7fffff9fffff3fdfffff3ffffff57affffdaf4fffffd76bfffffffffffffffafafafafafafafaf]
def kmG10:Array Nat:=#[0xffff5cd7ffff6cd7ffffbfffffffffd7fffffff3ffffff1ffff3ffbffffefffffffffeafdfaf6fffffffffaeefffff5f6ffffcfcfcfcfcfcfcfcf,0x0,0x0]
def kmAll:Array (Array Nat):=#[kmG0,kmG1,kmG2,kmG3,kmG4,kmG5,kmG6,kmG7,kmG8,kmG9,kmG10]
def kz (Z:Nat):Nat:=let h:=(Z % 64+37*(Z / 64)) % 153;(kmAll[h/15]?.getD #[])[h%15]?.getD 0
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
def segGood (w o:ℕ) (s:ℕ×ℕ):Bool :=
 Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2-s.1-1)) 0||Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2-s.1-1)) (2 ^ (s.2-s.1-1)-1)
def pL (L:List ℕ):ℕ:=List.rec (motive:=λ _=>ℕ) 0 (λ d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
def bit01 (b:Bool):ℕ:=bif b then 1 else 0
def mkW (l:ℕ) (P:List ℕ) (s:ℕ):W:=mkWC l s (pL (P.map λ n=>bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>bit01 (Nat.beq (Nat.land s n) n)))
 (Nat.lor (pL (P.map λ n=>bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>bit01 (Nat.beq (Nat.land s n) n)))) 3
def addS (o:W) (v:List W):List W:=List.rec (motive:=λ _=>List W) [o]
 (λ w t ih=>Bool.rec (motive:=λ _=>List W) (w :: ih) (Bool.rec (motive:=λ _=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (l:ℕ) (P:List ℕ) (m:ℕ) (L:List ℕ):List W:=List.rec (motive:=λ _=>List W) []
 (λ w _ ih=>Bool.rec (motive:=λ _=>List W) (Bool.rec (motive:=λ _=>List W) (addS (mkW l P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v:List W):(List W -> Bool) -> Bool:=List.rec (motive:=λ _=>(List W -> Bool) -> Bool) (λ h=>h [])
 (λ w _ ih h=>st w.s λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>ih λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN⟩ :: r)) v
def anySub (d:Bool) (l:ℕ) (v:List W):ℕ -> (List W -> Bool) -> Bool:=List.rec (motive:=λ _=>ℕ -> (List W -> Bool) -> Bool) (λ _ h=>h [])
 (λ w t ih c h=>Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
  (st (Nat.lor c (sp d l w.s)) λ c=>ih c λ r=>h (w :: r))) v
def sumc (v:List W):ℕ:=List.rec (motive:=λ _=>ℕ) 0 (λ w _ ih=>Nat.add w.c ih) v
def MM:ℕ:=39
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H:ℕ) (h:X -> X -> Bool) (xs:List X):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ a r ih=>Bool.rec (motive:=λ _=>Bool) ih true
  (scan (λ x=>Bool.rec (motive:=λ _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
   (node (lk1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (λ h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p:ℕ) (v:List W):Bool:=Bool.rec (motive:=λ _=>Bool)
 (List.rec (motive:=λ _=>Bool) false (λ w _ ih=>Bool.rec (motive:=λ _=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def stV (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false
  (chd (λ z r=>topC l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
def mFl (M:List (ℕ×ℕ)):Bool:=(List.range MM).all (λ r=>M.any (λ p=>hb p.1 r))&&M.any (λ p=>Nat.beq p.2 1)
def PZ (Q:List (ℕ×ℕ)):List ℕ:=Q.map (λ e=>mz e.1)
def pOk (Z:ℕ) (Q:List (ℕ×ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (λ e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
 !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def pwr (E:List (ℕ×ℕ)) (Z:ℕ):ℕ:=(E.map λ e=>Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ):Bool :=
 (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p =>
  frc (avl l P m (rawL E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p =>
   anySub (pos t) l v 0 (λ r=>stV l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map λ e=>16+(K-e.2)))) (pL (Q.map λ _=>16))) (PZ Q)) (mz Z)) (lz Z)
def FF:ℕ:=2 ^ MM-1
noncomputable def okT (E Q:List (ℕ×ℕ)) (Z L:ℕ) (ts:List ℕ):Bool:=ts.all (λ t=>!chk E Q Z (L-1) t FF 1)
noncomputable def okE (E Q:List (ℕ×ℕ)) (e:ℕ×ℕ):Bool:=pOk e.1 Q&&Nat.ble e.2 15&&(Q.any (λ x=>Nat.ble e.2 x.2)||okT E Q e.1 e.2 (List.range e.2))
def pr (T:List (ℕ×ℕ)) (Z:ℕ):List (ℕ×ℕ):=T.filter (λ e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
noncomputable def okS (T:List (ℕ×ℕ)) (Z K:ℕ) (p:ℕ×ℕ×ℕ):Bool:=!chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M:List (ℕ×ℕ×ℕ)) (t:ℕ):List (ℕ×ℕ):=(M.filter (λ p=>Nat.beq p.1 t)).map Prod.snd
def okP (T:List (ℕ×ℕ)) (Z L:ℕ) (M:List (ℕ×ℕ×ℕ)):Bool:=pOk Z (pr T Z)&&Nat.ble L 15&&(List.range L).all (λ t=>mFl (selT M t))
namespace BS
noncomputable section core
def nots (f:Nat -> Nat -> List W -> Bool) (l m g e n z q:Nat) (v r:List W):Bool :=
 (List.rec (motive:=λ _=>Bool) (false) (λ a _ ih=>(Bool.rec (motive:=λ _=>Bool) (ih) (true) ((Bool.rec (motive:=λ _=>Bool) ((st (Nat.xor a.s m) (λ s=>(st z (λ z=>ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v=>(Bool.rec (motive:=λ _=>Bool) ((Bool.rec (motive:=λ _=>Bool) (false) (chd (f s) g (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=λ _=>Bool) (false) (chd (f s) g (rm1 a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def n0G (f:Nat -> Nat -> List W -> Bool) (l m g e n z q miss o0:Nat) (v r:List W):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ a _ ih=>Bool.rec (motive:=λ _=>Bool) ih true
  (Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool) false
    ((λ okRm=>(λ okKp =>
     Bool.rec (motive:=λ _=>Bool) false
      (st (Nat.xor a.s m) (λ s=>st z (λ z =>
       ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' =>
        Bool.rec (motive:=λ _=>Bool)
         (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z a.c)) okKp)
         true
         (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 a.s v') z) okRm)))))
      (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land (Nat.sub z a.c) g) g) okKp) true okRm))
     (Nat.ble (Nat.succ n) e))
     (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
    (Nat.beq (Nat.land a.spN miss) miss))
   false (Nat.beq (Nat.succ a.s) q))) r
def nt0 (f:Nat -> Nat -> List W -> Bool) (l m g e n z q:Nat) (v:List W):Bool :=
 cGW l v 0 0 (λ c0 o0=>n0G f l m g e n z q (Nat.xor l c0) o0 v v)
def ntC (d:Bool) (l:Nat) (f:Nat -> Nat -> List W -> Bool) (m g e n z q:Nat) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) (nt0 f l m g e n z q v) (nots (λ q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def d2W (w:W):W:=Bool.rec (motive:=λ _=>W) w ⟨w.s,w.a,w.b,w.c,0,w.p,w.q,w.sp0,w.spN⟩ (Nat.beq w.r 2)
def dem2 (v:List W):List W:=List.rec (motive:=λ _=>List W) [] (λ w _ ih=>d2W w :: ih) v
def ls2 (v:List W):Nat:=List.rec (motive:=λ _=>Nat) 0 (λ w _ ih=>Bool.rec (motive:=λ _=>Nat) ih w.s (Nat.beq w.r 2)) v
def mO2 (thr:Nat) (f:Nat -> List W -> Bool) (m g e n z:Nat) (v:List W) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool :=
 Bool.rec (motive:=λ _=>Bool) (mR_ 2 f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def n2_ (f:Nat -> List W -> Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(L_meta_90583.X -> L_meta_90583.X -> Bool) -> List L_meta_90583.X -> Bool):Bool :=
 (λ h=>(λ xs=>Bool.rec (motive:=λ _=>Bool) (go (pair (f0 h)) xs)
  (Bool.rec (motive:=λ _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wW0 d l v) v))
 (mR_ 2 f m g e (Nat.pred n) z v)
def pNP (hf ho:L_meta_90583.X -> L_meta_90583.X -> Bool) (xs:List L_meta_90583.X):Bool :=
 List.rec (motive:=λ _=>List L_meta_90583.X -> List L_meta_90583.X -> Bool) (λ _ _=>false)
  (λ a r ih z0 z3 =>
   Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) (ih z0 (a :: z3)) true (scan (ho a) z0))
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool) (ih (a :: z0) z3) true (scan (ho a) z3))
      true (scan (ho a) z0))
     (Nat.beq a.w.r 0))
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool) (ih z0 z3) true (scan (hf a) z3))
      true (scan (hf a) z0))
     true (scan (hf a) r))
    (Nat.beq a.w.r 2)) xs [] []
def nNP (f:Nat -> List W -> Bool) (d:Bool) (l m g e n z:Nat) (v:List W):Bool :=
 (λ v1=>(λ thr=>(λ hf=>(λ ho=>(λ xs =>
  Bool.rec (motive:=λ _=>Bool) (pNP (pair (f0 hf)) (pair (f0 ho)) xs)
   (Bool.rec (motive:=λ _=>Bool) (pNP (pair (f1 hf)) (pair (f1 ho)) xs) (pNP (pair (f2 hf)) (pair (f2 ho)) xs) (Nat.ble (Nat.succ n) e))
   (Nat.ble n e))
  (mkX d l (wW0 d l v) v))
  (mO2 thr f m g e (Nat.pred n) z v1))
  (mR_ 2 f m g e (Nat.pred n) z v1))
  (ls2 v))
  (dem2 v)
def mv (F:Nat -> Nat -> Nat -> List W -> Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool :=
 (λ n=>Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>ntC (pos s) l (λ q z v=>tst (pos s) l (Nat.sub k s) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC (pos s) l (λ q' z v=>tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (λ y =>
   node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q')))
   m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true
   (n2_ (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q))))
  m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true
  (nNP (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v)) v.length
def look (l m g:Nat) (fuel:Nat):Nat -> Nat -> Nat -> List W -> Bool :=
 Nat.rec (motive:=λ _=>Nat -> Nat -> Nat -> List W -> Bool) (λ _ _ _ _=>true)
  (λ _ ih k t z v=>Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def lk1 (l m g K:Nat) (fuel:Nat):Nat -> Nat -> Nat -> List W -> Bool :=
 Nat.rec (motive:=λ _=>Nat -> Nat -> Nat -> List W -> Bool) (λ _ _ _ _=>true)
  (λ _ ih k t z v=>Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (mv (look l m g K) l m g k t z v y) true
    (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P:List ℕ) (T k t:ℕ) (b:ℕ -> ℕ) (S:Finset ℕ):Prop :=
 ∀j < P.length,∀q u,u≤t -> q+b j+t < k+u →
  ¬ Stp (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 wok:∀w∈v,WOk P w
 good:∀w∈v,Good l w.s
 spok:∀w∈v,SpOk l w
 bud:∃b:ℕ -> ℕ,(∀j < P.length,b j≤15)∧Cl P T k t b S∧z=pk P.length (λ j=>16+b j-cnt v j)
inductive HR (R:ℕ -> ℕ) (m T:ℕ):ℕ -> ℕ -> Finset ℕ -> ℕ -> Prop
 | zero {k t:ℕ} {S:Finset ℕ}:Live R m T k t S -> HR R m T k t S 0
 | succ {k t r:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ} :
  Bi R d a b S S1 -> HR R m T k t S1 r -> HR R m T (k+1) t S (r+1)
inductive RP (R:ℕ -> ℕ) (m T:ℕ):ℕ -> ℕ -> ℕ -> Finset ℕ -> Prop
 | stop {last:ℕ}:RP R m T last 0 0 {T}
 | bi {last k t:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ} :
  Bi R d a b S S1 -> (last=0∨a=last∨b=last∨last < op d a b) →
  RP R m T (op d a b) k t S1 -> RP R m T last (k+1) t S
 | un {last k t:ℕ} {a:ℕ} {S S1:Finset ℕ} :
  Un m a S S1 →
  (∀k0 d x y S',k+1=k0+1 -> Bi R d x y S S' -> ¬ Live R m T k0 (t+1) S') →
  Live R m T k t S1 -> RP R m T last (k+1) (t+1) S
def topC (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
   (node (lk1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (λ h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def stV (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false
  (chd (λ z r=>topC l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def chk (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ):Bool :=
 (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p =>
  frc (avl l P m (rawL E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p =>
   anySub (pos t) l v 0 (λ r=>stV l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map λ e=>16+(K-t-e.2)))) (pL (Q.map λ _=>16))) (PZ Q)) (mz Z)) (lz Z)
end BS
def gR (t:ℕ) (e:ℕ×ℕ):ℕ×ℕ:=(e.1,e.2+1-t)
noncomputable def gTs (t:ℕ) (before:List (ℕ×ℕ)) (e:ℕ×ℕ):Bool :=
 let Q:=pr (before.map (gR t)) e.1
 pOk e.1 Q&&(e.2+1≤15) &&
  (e.2 < t||!BS.chk [] Q e.1 e.2 t FF 1)
noncomputable def gUT (t:ℕ) (cur:List (ℕ×ℕ)) (e:ℕ×ℕ):Bool :=
 let Q:=pr cur e.1
 pOk e.1 Q&&(e.2+t+1≤15)&&!BS.chk [] Q e.1 (e.2+t) t FF 1
abbrev Rn:=ℕ -> ℕ -> ℕ -> List W -> Bool
def eqW (u w:W):Bool :=
 Bool.rec (motive:=λ _=>Bool) false
  (Bool.rec (motive:=λ _=>Bool) false
   (Bool.rec (motive:=λ _=>Bool) false
    (Bool.rec (motive:=λ _=>Bool) false
     (Bool.rec (motive:=λ _=>Bool) false
      (Bool.rec (motive:=λ _=>Bool) false
       (Bool.rec (motive:=λ _=>Bool) false
        (Bool.rec (motive:=λ _=>Bool) false
         (Nat.beq u.spN w.spN) (Nat.beq u.sp0 w.sp0))
        (Nat.beq u.q w.q)) (Nat.beq u.p w.p))
      (Nat.beq u.r w.r)) (Nat.beq u.c w.c))
    (Nat.beq u.b w.b)) (Nat.beq u.a w.a)) (Nat.beq u.s w.s)
def eqL (v:List W):List W -> Bool :=
 List.rec (motive:=λ _=>List W -> Bool)
  (λ V=>List.rec (motive:=λ _=>Bool) true (λ _ _ _=>false) V)
  (λ u _ ih V=>List.rec (motive:=λ _=>Bool) false (λ w t _=>Bool.rec (motive:=λ _=>Bool) false (ih t) (eqW u w)) V) v
def cA (F:Rn) (K T Z:ℕ) (V:List W):Rn:=λ k t z v =>
 Bool.rec (motive:=λ _=>Bool) (F k t z v) false
  (Bool.rec (motive:=λ _=>Bool) false
   (Bool.rec (motive:=λ _=>Bool) false
    (Bool.rec (motive:=λ _=>Bool) false (eqL v V) (Nat.beq t T))
    (Nat.beq k K))
   (Nat.beq z Z))
noncomputable def tC0 (p q:Rn) (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv p l m g k t z v y) (Nat.beq ph 1)) true
   (node (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (λ h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
noncomputable def sC0 (p0 q0:Rn) (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false
  (chd (λ z r=>tC0 p0 q0 l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def rC0 (p0 q0:Rn) (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ):Bool :=
 (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p =>
  frc (avl l P m (rawL E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p =>
   anySub (pos t) l v 0 (λ r=>sC0 p0 q0 l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map λ e=>16+(K-e.2)))) (pL (Q.map λ _=>16))) (PZ Q)) (mz Z)) (lz Z)
namespace BS
noncomputable def tC0 (p q:Rn) (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv p l m g k t z v y) (Nat.beq ph 1)) true
   (node (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (λ h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
noncomputable def sC0 (p0 q0:Rn) (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false
  (chd (λ z r=>tC0 p0 q0 l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def rC0 (p0 q0:Rn) (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ):Bool :=
 (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p =>
  frc (avl l P m (rawL E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p =>
   anySub (pos t) l v 0 (λ r=>sC0 p0 q0 l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map λ e=>16+(K-t-e.2)))) (pL (Q.map λ _=>16))) (PZ Q)) (mz Z)) (lz Z)
end BS
def cut0:List (ℕ×ℕ):=[]
def f1p0:List (ℕ×ℕ):=[(74,4),(98,4),(100,4),(290,4),(546,4),(1058,4),(1064,4),(2562,4)]
def f1p1:List (ℕ×ℕ):=[(3073,4)]
def cut1:=(f1p0 ++ (f1p1)) ++ cut0
def f2p0:List (ℕ×ℕ):=[(34,7),(10,5),(36,5),(40,5),(66,5),(68,5),(72,5),(80,4)]
def f2p1:List (ℕ×ℕ):=[(96,5),(129,4),(132,4),(136,4),(144,4),(160,4),(257,4),(258,5)]
def f2p2:List (ℕ×ℕ):=[(272,4),(288,5),(516,4),(528,4),(544,5),(1025,5),(1026,5),(1028,6)]
def f2p3:List (ℕ×ℕ):=[(1032,5),(1056,5),(2049,5),(2050,5),(2056,4),(2064,4),(2560,5),(3072,5)]
def cut2:=(f2p0 ++ (f2p1 ++ (f2p2 ++ (f2p3)))) ++ cut1
def f3p0:List (ℕ×ℕ):=[(32,9),(8,8),(2048,8),(1024,8),(512,7),(16,7),(64,7),(128,7)]
def f3p1:List (ℕ×ℕ):=[(1,6),(2,8),(4,7),(256,6)]
def cut3:=(f3p0 ++ (f3p1)) ++ cut2
def cg0:ℕ:=0xfffc0000fffc0000c000000000387ff7ffec03fff6e0000c024121cd028344a8f151e250f8286928bc51f1438ca3b146400000000000000005bfcf7f8eff2f7f9cff0d9ff165ff9bb5fe6ffcc32ffe6e97f9c1b5bffed80000dfffbfff6fffd7ffd7ffefffbffedfff8000fafaf0f0fafaf0f0
def cg1:ℕ:=(rawP.getD 3 0&&&mz 0)|||(rawP.getD 5 0&&&mz 0)
def cg2:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg3:ℕ:=(rawP.getD 2 0&&&mz 0)|||(rawP.getD 5 0&&&mz 0)
def cg4:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 1 0&&&mz 0)
def cg5:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 5 0&&&mz 0)
def cg6:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 3 0&&&mz 0)
def cg7:ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 5 0&&&mz 0)
def cg8:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 1 0&&&mz 0)
def cg9:ℕ:=(rawP.getD 2 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg10:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 2 0&&&mz 0)
def cg11:ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 3 0&&&mz 0)
def cg12:ℕ:=(rawP.getD 1 0&&&mz 0)|||(rawP.getD 3 0&&&mz 0)
def cg13:ℕ:=(rawP.getD 2 0&&&mz 0)|||(rawP.getD 3 0&&&mz 0)
def cg14:ℕ:=(rawP.getD 2 0&&&mz 0)&&&(rawP.getD 3 0&&&mz 0)
def cg15:ℕ:=(rawP.getD 1 0&&&mz 0)|||(rawP.getD 2 0&&&mz 0)
def cg16:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg17:ℕ:=cg8&&&cg15
def cg18:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 2 0&&&mz 0)
def cg19:ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg20:ℕ:=(rawP.getD 4 0&&&mz 0)&&&cg0
def cg21:ℕ:=(rawP.getD 3 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg22:ℕ:=(rawP.getD 3 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg23:ℕ:=(rawP.getD 2 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg24:ℕ:=(rawP.getD 5 0&&&mz 0)|||cg6
def cg25:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 3 0&&&mz 0)
def cg26:ℕ:=(rawP.getD 5 0&&&mz 0)|||cg9
def cg27:ℕ:=(rawP.getD 0 0&&&mz 0)|||cg9
def cg28:ℕ:=(rawP.getD 3 0&&&mz 0)|||cg9
def cg29:ℕ:=(rawP.getD 1 0&&&mz 0)|||cg9
def cg30:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 5 0&&&mz 0)
def cg31:ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 2 0&&&mz 0)
def cg32:ℕ:=(rawP.getD 4 0&&&mz 0)&&&cg12
def cg33:ℕ:=0xfffc030007ffe183fff60c0000400002c40005c4017002c602290129015c02600dcc05200b60000000000000000002a005400a8005400a8000a80055413015025a08806d20c05400000000000000000000006000100017ffe0003ffec0003fff00000000cccccccc
def cg34:ℕ:=0x1fff860000007ff0000003fff0ec000000080d4010124c04a00d6004480249022804b012c40a3014600000000000000000918323064624230846059460648300948c4430002a580c92300005bffe000000c0003fff0000000010000fffbffe0000000000aa00aa00aa00aa
def cg35:ℕ:=0x7ffefffdfffa0001fffa1fffb6fffdbb7ff00001b800000dffd9db5bdf20b77ea9d78baf14efc577d477e2ef8bbe61de4bbdb00000000000000007cfaf9f5f3eac9f5b3ea1e3ea4e7f5bb67d53f29ab1f924d9f5ddb5bffe037ffe000000006fffd7ffd7ffefffbffe00003fffffff0f0fffff0f0f
def cg36:ℕ:=0xfffdfffadfffb60000007ff7ffedbbfff6edffc408083dedb0fbec3ef87df21c7c0e7d0e3e1cf873ec3bf877f00000000000000001f5e3ebc7d7a7ebdfd7adfd7b679bc897af7cbe5bbedf4edebc0185bffedb7ffedfffbfff000017ffd0000fffbffedfffbfffaaaaffffaaaaffff
def cg37:ℕ:=0x1fff81fff860000007ff000003800000c000008081d00b0520814802d000c40065006200c8032401a4034a0000000000000000184a1094612a4095a1281c128441948142540920aa08900d0940181bffe03000000000000000017ffc00000003ffe00003fff0a0a0a0a0a0a0a0a
def cg38:ℕ:=cg37^^^mz 0
def cg39:ℕ:=0xfffdfffa0000000000000000003b7ff000000000000000088351c100030200c081810060c0304030e061818600c201840000000000000000008387070e0e2407080e0180e0440701b41c40700020782490700035bffe000000000000000000000017ffefffbffe0000000000ff000000ff0000
def cg40:ℕ:=cg39^^^mz 0
def cg41:ℕ:=0x1fff8fffdfffadfffb6fffc030007ffedbbfff6edffc4c918beedb1fdec7f78fef63e3d1f3d1f5e3e78fdec7df8fbf0000000000000000272e4e5ddcb83e5c7cbad7cbb2bd5c133973e5e599e6f6ace5c1c318000db7ffedfffbfff6000100017ffe0003ffedfffbfffccccffffccccffff
def cg42:ℕ:=0xfffdfffa00000000dfffb6fffc3b7ff7ffe183fff6edffc8c359cfe4131feccff99ff666ed336d33fe67f99feccf399f700000000000000002f3a7e75fcea6e74bceadfceb6fd741b79d7e7a18be7d6cde741c35bffec37ffedfffbfff6000100017ffefffbffec0003fffccffccffccffccff
def cg43:ℕ:=cg42^^^mz 0
def cg44:ℕ:=0x1fff8000000001fffb00000030000000003fff60c00008118884011184c4630884024081209124c242094c44820906000000000000000002284450c8a0045008a0918a101050131140850000c6860845000318000000000dfff80000000000017ffe0003ffe0000000000cc00cc00cc00cc
def cg45:ℕ:=0xfffc000000000000c000000000380000000003fff6e00008024100400200448831106040882009208c4131008480310040000000000000000033066608cc006600cc0c1cc1218601a1980c60000e706c066000340000000000dfffbfff0000000017ffefff80000000000000f000f000f000f0
def cg46:ℕ:=0x1fff8000000001fffb0fffc03000000018000000c0000c1188a00111c8847008a0426011300134026009c404c009920000000000000000240a081550280814302a1602a0a11401205101218900900c8141c018000037ffe0000000000001000000000003ffe00003fff0c0c0c0c0c0c0c0c
def cg47:ℕ:=(rawP.getD 2 0&&&mz 0)&&&(rawP.getD 5 0&&&mz 0)
def kw0 (s a b r:Nat):W:=mkWC (lz 0) s a b (Nat.lor a b) r
def J0:=0x13ad6b59ce94ad6d6aceb59d675b56749d2d6b5694ad274ad2b39ce73a4e949ce72
def J1:=0x149ce93ad6b4a4e95ad6939d293a52b4adad4adad5a52b5a5693ad275a525294e52
def J2:=0x159ce93a5693ad2d4a56b3a52b4ad6b6a5a94a5295b4eb49d672ad255952939ce32
def J3:=0x108000000000842108400000000000000000000000000000000000000000000400
def J4:=0x13ad295ad294a5696ace949d275a5ab4ad2d4b5a94a5294ad6b3ad273a4e5494e72
def J5:=0x13ad6b5a4e94ad6d6aceb595675b5295a52d6b5294ad274aceb3a4a73a4e949ce72
def J6:=0x14ad6b59ce73ad6d6ad2b59d695b56749d2d6b56b3a4e73ad2b39ce74a4a949ce72
def J7:=0x139d6739d273ad6d69ceb5a4e75b5ab69d2b5ad694ad293ad671ad2339ce949ce72
def J8:=0x14a5694a4e73ad6d6a52b5a5295b5ab6a5694a5293a4e73ad692ad25494a949ce72
def J9:=0x13a4eb4ad293ad2d4aceb3a5674ad6b6ad2d6a5a94ace949d673ad273a4e939ce32
def J10:=0x14ad295a4eb5a5696ad69495295a5294a56d4b52d5a5675aceb3a4a75a525494e72
def J11:=0x159d6739ce73ad6d69d6b594eb5b52959d6b5ad2b5b5673ace71a4a359d2949ce72
def J12:=0x15a56949d294ad6d6a56b59d2b5b56749d294a5295b5694ad2929ce55952949ce72
def J13:=0x159ce739d673ad2d49d6b3a4eb4ad6b69dab5a56b5b4eb39d671ad2359d2939ce32
def J14:=0x159d293a5693aced5a56b4a52b3a52b6a5a94a5295b52b4a5672ad255952929ce52
def J15:=0x12a4e74a4e739d275a4a7394e549d693a4eb3ad6739ce73a5292a4e5294e338ca51
def J16:=0x12a52949ca73a52b5a4a948d254ace749ceb5ace73a4e53a4a929c65294e7394a51
def J17:=0x139d2739ca52a52b59ce949ce74ad6959d2739ce729ca52a5271a4e338c67394a51
def J18:=0x129ca93a4e72a4eb3a4a929d253a5295a4eb59d673a4a7395252a4e5294e7294a11
def J19:=0x13a4e749ca949d275a52738ce749ce739d2b3aceb49d254a4a929c6549ce338ca51
def J20:=0x2000000000000800100001000000800000000000000002000000
def J21:=0x8001000000040000000000010840000000000000000000000000000000100000
def J22:=0x80000000000000000000002108400000000000000000080000000000000
def J23:=0x8021080210000008000004000000008000000000000100021000200000000000
def J24:=0x100000000000000000400000200000000400000200000000000000010000000000
def J25:=0x4210000000000000000000000000000010842100000000000040000000
def J26:=0x400000000000000000000000000000000000000000008000000000000000000
def J27:=0x4000000000000000000000000000000000000000400000000000000000
def J28:=0x10000000000000000000000000000000000000020000000000000000
def J29:=0x100000080000000000400000200002108400000200000000000080010000000000
def J30:=0x4000000000000000000000000000000000002000000000000000000000
def J31:=0x8001000000042000000000010840100001000000800000000000000002100000
def J32:=0x400000000000000001000000000000000000000000000000000000000000000
def J33:=0x8001000000000000000000000000000000000000000000000000000000000000
def J34:=0x400000010000100001000000000000021084200040008020000000800000020
def J35:=0x4210000000000000000000000000000010842100000000000800000000
def J36:=0x13ad2959ce94a5696ace9495275a56739ced4b5694a5274ad2b39ce73a4e5494e72
def J37:=0x119ca73a4e7394e549c6739d27395294ad2b4ada93a4e949d292ad273a4e5294651
def J38:=0x119ce749ca7494e549c67495274a56729cab4b5693a5274a4eb29ce73a4e5494671
def J39:=0x119d2539ce52a56969c6949ca35a5ab49cab3ad6539ce72ad671ad2319ca5494e72
def J40:=0x11a4a539ca539d275a46549d233a5a74aca94b5a529ce739ceb1ad271a4a5494a70
def J41:=0x11a4a94ace72a5294ac6929d2349d6b4acad4a5a539ca739d673ad271a4a5394e32
def J42:=0x129ca539ca529d2759ca549ca73a5a749d293ad672a52929ce71ad2339ce5494a70
def J43:=0x12a5274a4a52a5696a4a949ce55a5ab4a4e92a525294a52ad692ad2529465494e72
def J44:=0x12ace75a4a949d656ace738ce5595292a4ed2b529495254aceb3a4a73a4e148ce72
def J45:=0x12ad2959ca52a5696aca9495255a56729cad4b567294a52ad2b39ce72a465494e72
def J46:=0x139ca539d252a52949ce929ca749d6b49d2b3a5674a4a929d671ad2339ce5394e32
def J47:=0x139ce73a5272a4e95a4e939ce73952b4a5292a5254a4e93a5672ad25394e5294e52
def J48:=0x139ce939ce93a4e95ace9395273952729cad4ad694a4e74a52939ce73a4e5294e52
def J49:=0x13a4a94a4a92a5294ace928d2749d293a4ed4a5294a4a549ce73a4a73a4e5394e32
def J50:=0x13a52749ce73a5696a4e9494e75a56729ca92a5254a5273ad2929ce5394e5494e72
def J51:=0x13ace75ace739d696ace7394e75a5ab4ad2d4b5a93a4e73ad6b3ad273a4a548ce72
def J52:=0x13ad295a4a94a5676ace94952759d293a4ed3b52949d254aceb3a4a73a4e3494e72
def J53:=0x13ad6b5a4e94ad6d6aceb595675b5295a52b5ad294ad274aceb3a4a739ce949ce72
def J54:=0x119d67394a52ad6d69c6b594e35b529594ab5ace53a4e52ace71a4a319ca949ce72
def J55:=0x11a4e7394653a52b5a467595633b5255a4a96b5252a4e539c6b1a4a71a4a949ca70
def J56:=0x11a4eb4a4a72ad2d4ac6b395634ace95a4ad6a5253a4a539ce73a4a71a4a939ce32
def J57:=0x11ad295a4a73a5696ac6948d235a5293a4ad4b52539ce53aceb3a4a71a4a5494e72
def J58:=0x129ce7394652a52b59ca7594e73b525595295ace72ad2729c671a4a339ce949ca70
def J59:=0x129d27394e52a56969ce948ce55a5293952b4ace749d272ace71a4a339ce5494e72
def J60:=0x12a56949c652ad6d6a4ab595255b52959ce94a4a529ca32ace92a4a52946949ce72
def J61:=0x12ad2959c694a5696ace9485255a4a739ced4b4a949d234ac6b39c273a4e5494e72
def J62:=0x12ad6b594652ad6d6acab58d655b4e5394ad6b4e729ca32acab394672a46949ce72
def J63:=0x139ce7394e52ad2d49ceb394e74ace95952b5a4e74aca729ce71a4a339ce939ce32
def J64:=0x139d2939ce72aced5a4eb495273a4a959d294a4a54ace73a4e72a4a5394e929ce52
def J65:=0x13ad6b59ce73ad6d6aceb595675b52749d2d6b5293a4e73aceb39ca73a4a949ce72
def J66:=0x14ad6b59ce73ad6b6ad2b59d695ad6749d2d5b56b3a4e73ad2b39ce74a4a749ce72
def J67:=0x129ce739ce729ceb5ad2738ce53a4e739d2d5ad6b39ca73a52939ce74a4a728ce52
def J68:=0x13a4e949ce71a5294ad29395274a52729d2d4a56b3946739d2739ce74a4a5394e32
def J69:=0x149d29394e51aced5a52b49d293a4e7495294a4e73a4a72a52729ce5494a929ce52
def J70:=0x14a56948ca52ad6d6a52b595295b52328ca94a4e73a4e52ace928ca5494a949ce72
def J71:=0x129d25394a73a56969ce9494a55a529494eb3ace949d253ace71a4a339ce5494e72
def J72:=0x139d6739ce73ad6d69ceb5a4e75b5ab69d294a5293a4e73ad671ad23394a949ce72
def J73:=0x1294e52a4e729ceb5a527394a53a52b5a56939d2939ca73a5672ad25494a728ce52
def J74:=0x12a4e5494a739d6b6a527394a55ad67494e93a4e939ce53ad2929ce5494a748ce72
def J75:=0x139ce73a4e71a5294a52939ce74a56b4a569295293946739d652ad25494a5394e32
def J76:=0x13a52749c673a5696a529494e75a52949d292a4a9394e33ace92a4a5494a5494e72
def J77:=0x149529294a72aced5a52b49d293a527494e949ce93a4a53a52729ce5494a929ce52
def J78:=0x14a56949ca73ad6d6a52b59d295b56749ce739ce73a4e53ad2929ce548ca949ce72
def J79:=0x139ceb4ad293a4eb4a4eb3a5674ad6b6ad2d6a5a94ace949d673ad273a4e939ca32
def J80:=0x11a46749ce939d2b4ace7194e34a52749cad5a5694a4e749d2739ce73a4e738ce32
def J81:=0x1294a729d251a52949ce929ce549d6b49d2b49d6749ce929d631ad2339ce5394e32
def J82:=0x129ce93a4a51ad2d4a4ab3a5254ad6b6a4e94952529c6529d652ad252946939ce32
def J83:=0x12a4a94a4a93a5294ace92952549ce94a4ed4a52949ce549ce73a4a73a4e5394e32
def J84:=0x12a4eb49ca51ad2d4acab39d654ad2749cad6a56729c6529d2739ce72a46939ce32
def J85:=0x139ce939ce72ad2d4a4eb39d274ad2749ca9495254ace739d2529ce5394e939ce32
def J86:=0x139ceb3ace73aced4aceb3a5673a52b6ad2d6a5a93a4e739d673ad273a4a929ce32
def J87:=0x13a5295a4ab59d275a52948d2959ce93a56d3b4ed59d655acab3a4675a523494a72
def J88:=0x13ad295a4673a5676ad2948d2759ce93a52d3b4eb394e33acab3a4674a4a3494e72
def J89:=0x149ce93a4ab4a4e75ad6938d29394a93a56d3aced59d255a4a93a4675a523294e52
def J90:=0x14a52749ca94a5676a56948ce959ce939d692a4a959d654aca92a46559523494e72
def J91:=0x129ca739ca9494e549ce739529394a74a56b4ad2d4a52759ca92a4a75a525294651
def J92:=0x129ce749c67394e549ce7495274a5274a52b4b52b394e33a4ab2a4a74a4a5494671
def J93:=0x139ce93a4673a4e95ad2939527394a94a52d4ad2b394e33a4e93a4a74a4a5294e52
def J94:=0x13a4a74a4eb39d254ad6728ce7494e92a56d2a52d594e759ce73a4a75a52138ce32
def J95:=0x13ace759ceb59d696ad67394e75a52749d2d4b52d5a5675aceb39ca75a52548ce72
def J96:=0x13ad29594673a5696ad2948d275a4e5294ed4b4eb394e33acab394674a4a5494e72
def J97:=0x149ce739ce93a4e95a569394e9394a949d692a4a95a5274a4e72a4a559525294e52
def J98:=0x149ce9394ab4a4e95ad6938d29394a5294ed4aced5a5255a4a9394675a525294e52
def J99:=0x14a527494a94a5696a56948ce95a4e5294e92a4a95a5654aca92946559525494e72
def J100:=0x1394e729ca51ad2d49ceb394e74ace959ceb59d274ace529ce31a4a339ce939ce32
def J101:=0x1394e7294e739ce9494e949d2b3a4e549d2749d294b52949ce719ce55952929c651
def J102:=0x13a4e548ce949d6b6a56738ca75ad2328ca93a4e95ad674ace928ca55952748ce72
def J103:=0x14952929ca52aced5a52b49d293a4e749ce949d273a4e52a52729ce5494a929ce52
def J104:=0x149ce739d292a5294a569394e94a52729d29295295a4e949d2529ce559525394e32
def J105:=0x15952928ce93aced5a56b4952b3a4e328ca949ce95b5274a4e728ca55952929ce52
def J106:=0x149ca5394e73a52949d69294a949ce94956b3a4eb5a4e739ce71a4a359d25394e32
def J107:=0x149ce73a5692a4e95a56939ce939d2b4a5a93a5295a52b4a5652ad2559525294e52
def J108:=0x138ce729ce519c69394e94a5292a5296a5674a5273a4a729d271ad25494a929c651
def J109:=0x139ca53952939ceb5a567294a739ce7495293a4e95ad294a52729ce55952728ce52
def J110:=0x159d2b39d2b4aced5ad6b49d6b3a52749d2d6ad6d5b5295a52939ce75a52929ce52
def J111:=0x15a4eb4a4eb3ad2d4ad6b3956b4ad295a56d6a52d5b4e759ce73a4a75a52939ce32
def J112:=0x13a4e739ce74a52b5a4e75a5673b5a76ad296b5a93ad2949ceb1ad273a4e949ca70
def J113:=0x14a4e94ad6b3a5294ad6939d294a56b4adad4a5ad5a4eb59d673ad275a525394e32
def J114:=0x149ce739ce73a52b59d275a4eb3b5a769da95ad6b3b56b39ce71ad2359d2949ca70
def J115:=0x149d2739d673a56969d6949ce95a5ab49dab4ad6b5a56b3ad671ad2359d25494e72
def J116:=0x139d2739d2739ce949ce95a4eb4b5a969da95ad6b4b56b3a5271ad2359d2949c671
def J117:=0x139d2b3ad293aced5aceb4a5673a52b6ad2d6ada94ace94a5693ad273a4e929ce52
def J118:=0x13ace75a4eb59d6b6ad67394e75ad294a56d5b52d5ad675aceb3a4a75a52748ce72
def J119:=0x13ad295ace73a5696ad2949d275a5ab4ad6d4b5ab3a4e73ad6b3ad274a4a5494e72
def J120:=0x14a5274a5694a5696a56949ce95a5ab4a5a94a5295a56b4ad692ad2559525494e72
def J121:=0x159d2739d673aced59d6b4a4eb3a52b69dab5a56b5b52b3a5671ad2359d2929ce52
def J122:=0x159d2b3a4eb4aced5ad6b4956b3a5295a56d6ad2d5b5275a4e93a4a75a52929ce52
def J123:=0x159d6739d273ad6d69d6b59ceb5b56749d2b5ad2b5b5693ad2719ce359d2949ce72
def J124:=0x139d2949ce959ce949ce959d6b4b56749d2b6b56d4b5695a4eb29ce75a52949c671
def J125:=0x14a4e739ce75a52b5a5275956b3b5275a5696b52d3b56759ceb1a4a75a52949ca70
def J126:=0x109c673a4a519ce73a427194e1395293a46b39d6329465295252a4e508ce328ca11
def J127:=0x1294a529ce519ca749ca7294a528ce939ce719ce339ca729d251a4e32946318ca31
def J128:=0x1294a7294a729ca74a4a728ce528ce51946b3a52739ca539ce7294a5294e318ca31
def J129:=0x129ce5394a529d2759ca738ca549d251946719ce339ce52a4e7194a32946338ca51
def J130:=0x12a4a54a4a5295275a4a528ca549d693a4eb3ad6729ca52a5292a4e528ce3384a51
def J131:=0x12a4e749c6739d255a4a738ce5494e729cab2ace7394e33a4a929c65294e138ca51
def J132:=0x12a529494a52a52b5a4a948d254ace5394eb5ace729ca52a4a92946528ce7394a51
def J133:=0x129525294e52a52b594a949ca54ad69594e94a5273a4e72a5250a4e1294a7394a51
def J134:=0x139d27394652a52b59ce9494e74ad25394a5294a529ca32a4e7194a338c27394a51
def J135:=0x119c6739c6729ce73a4a718ce3394a739cab39ce7394a3394a529c65294e328ca11
def J136:=0x12a4e749c2529d255a4e7384e5494a729ceb2aca928ca12a46929c2538ce138ca51
def J137:=0x12a4a5494a9495275a52528ca549ce5394eb3aceb49d254a4a92946549ce3384a51
def J138:=0x1394a5294a729ca749d2728ca728c673952719c6749ce539ca519c6349c6318ca31
def J139:=0x1494e9294e93a4ab4a5293952929ce5394eb5a52b4ace749ce7294a549ce7194a31
def J140:=0x149d27394e73a52b59d29494e94ad25394e739ce74ad273a4e7194a349c67394a51
def J141:=0x1494a5295252a4eb3952929ca93a5295956949d294aca9295250a4e149ca7294a11
def J142:=0x1494e729d272a4ab49d2939ce929ce959d6739ce74ace939d251a4e349c67194a31
def J143:=0x119467294e7294a539527194a328ce549ca72a4a9494a5294a739ce518ca128c611
def J144:=0x1194a5394a518c673a52529ce5294e949d25394a52946518c67394e528425284231
def J145:=0x1194a7294e519ce539527394a1294e5294a53a4a92a4e538ce719ca1394a128c611
def Q0:=0x21084200000000000000000800000000
def K48:W:=kw0 (rawP.getD 5 0&&&mz 0) 0x421084200000000020000010002000020000010000008401000000000000001 J3 0x3
def K49:W:=kw0 (rawP.getD 4 0&&&mz 0) J20 0x100420000000800000021084200000000000000000000000000000000000008000 0x3
def K50:W:=kw0 (rawP.getD 3 0&&&mz 0) 0x400000010000100001000000000000000080000040008020000000000000020 J21 0x3
def K51:W:=kw0 cg0 0x0 J22 0x2
def K52:W:=kw0 (rawP.getD 2 0&&&mz 0) 0x4000000000000080000040000000004000002000400004000000000000 J22 0x3
def K53:W:=kw0 (rawP.getD 1 0&&&mz 0) J23 Q0 0x3
def K54:W:=kw0 (rawP.getD 0 0&&&mz 0) J24 J25 0x3
def K55:W:=kw0 cg1 J26 0x108001000000842108400000010840000000000000000000000000000000100400 0x0
def K56:W:=kw0 cg2 0x100000000000002000400000200800100401000200800000000000010002000000 0x0 0x0
def K57:W:=kw0 cg3 J27 0x108000080000842108400000000002108400000000000000000080000000000400 0x0
def K58:W:=kw0 cg4 0x108021080210000008400004200000008400000200000100021000210000000000 0x0 0x0
def K59:W:=kw0 cg5 0x100421084200000000420000210002000420000210000008401000010000000001 0x0 0x0
def K60:W:=kw0 cg6 0x100400000010000100401000200000000400080200040008020000010000000020 0x0 0x0
def K61:W:=kw0 cg7 0x8421084210000008020004010002008020000010000108421000200000000001 0x0 0x0
def K62:W:=kw0 cg8 0x0 0x4210000000000000000000000021084210842100000000000840000000 0x0
def K63:W:=kw0 cg9 0x4000002000000080000840100001004000802000400004000002000000 0x0 0x0
def K64:W:=kw0 cg10 0x0 0x84210000000000000000002108400000010842100000080000040000000 0x0
def K65:W:=kw0 cg11 0x8421080210000108001004000000008000080000040108021000200000000020 0x0 0x0
def K66:W:=kw0 cg12 J28 0x8001000000040000000000010840000021084200000000000000000800100000 0x0
def K67:W:=kw0 cg13 0x0 0x8001080000040000000000010842108400000000000000000080000000100000 0x0
def K68:W:=kw0 cg14 0x400004010000100001080000040000000084000042008420004000000000020 0x0 0x0
def K69:W:=kw0 cg15 0x0 0x80000000000000000000002108421084200000000000080000800000000 0x0
def K70:W:=kw0 cg16 0x0 0x100420004210800000021084200000000000000010842100000000000040008000 0x0
def K71:W:=kw0 cg17 0x0 Q0 0x2
def K72:W:=kw0 cg18 0x100000004000000000400080200040000400004200002000400004010000000000 0x0 0x0
def K73:W:=kw0 cg19 0x8021080210002008000004000800108001000000800100021000200002000000 0x0 0x0
def K74:W:=kw0 cg20 J20 0x0 0x2
def K75:W:=kw0 cg21 0x0 0x108421000000840000021084210840000000000000000000000000000000108000 0x0
def K76:W:=kw0 cg22 0x400000010002100001000000800100001080000840008020000000002000020 0x0 0x0
def K77:W:=kw0 cg23 0x0 0x100420080000800000021084200002108400000000000000000080000000008000 0x0
def K78:W:=kw0 cg24 J26 J3 0x2
def K79:W:=kw0 cg25 0x0 0x8001004210040000000000010840000000000010842100000000000040100000 0x0
def K80:W:=kw0 cg26 J27 J3 0x2
def K81:W:=kw0 cg27 0x0 J25 0x2
def K82:W:=kw0 cg28 0x0 J21 0x2
def K83:W:=kw0 cg29 0x0 Q0 0x2
def K84:W:=kw0 cg30 0x0 0x108000004210842108400000000000000000000010842100000000000040000400 0x0
def K85:W:=kw0 cg31 0x8021084210000008000084000040008000004000002100421004200000000000 0x0 0x0
def K86:W:=kw0 cg32 0x10002000000000000800100001000000800000020000000002000000 0x0 0x2
def K87:W:=kw0 cg33 0x108021080210842108400004000000008000000000000100021000200000000400 0x20000000000000000000000000000000 0x2
def K88:W:=kw0 cg34 0x108001000000040000400000210840000400000200000000000000010000100000 0x10000000000000000000000000000000040000000000000000000000 0x2
def K89:W:=kw0 cg35 0x100000000000000000000000000000000000 0x100420004000800000021084200040000000004000002000400004000000008000 0x2
def K90:W:=kw0 cg36 0x100000000000000000000000200000000000000000000000000000000000000000 0x4210002000000000000800100001000010842100000000000042000000 0x2
def K91:W:=kw0 cg37 J29 J30 0x2
def K92:W:=kw0 cg38 J30 J29 0x2
def K93:W:=kw0 cg39 J31 J32 0x2
def K94:W:=kw0 cg40 J32 J31 0x2
def K95:W:=kw0 cg41 0x20000000000000000004000000000000000000000000000000000000000000 0x2000000000000800100021084200800000000000000802000000 0x2
def K96:W:=kw0 cg42 J33 J34 0x2
def K97:W:=kw0 cg43 J34 J33 0x2
def K98:W:=kw0 cg44 0x8021080210040008000004010840008000000000000100021000200000100000 0x80000000000000000000000000000 0x2
def K99:W:=kw0 cg45 0x8001004000040000000080010840000000004000002000400004000000100000 0x0 0x2
def K100:W:=kw0 cg46 0x8021080210000008000004000002108400000000000100021080200000000000 0x4000000000000000000000000000 0x2
def K101:W:=kw0 cg47 0x421084200000000020080010042000020004010002008401004000000000001 0x0 0x0
def K102:W:=kw0 (rawP.getD 1 0&&&mz 0) J23 0x21084200000000000000000040000000 0x3
def K103:W:=kw0 (rawP.getD 0 0&&&mz 0) J24 J35 0x3
def K104:W:=kw0 cg12 J28 0x8001000000040000000000010840000021084200000000000000000040100000 0x0
def K105:W:=kw0 cg15 0x0 0x80000000000000000000002108421084200000000000080000040000000 0x0
def K106:W:=kw0 cg16 0x0 0x100420004210800000021084200000000000000010842100000000000800008000 0x0
def K107:W:=kw0 cg10 0x0 0x84210000000000000000002108400000010842100000080000800000000 0x0
def K108:W:=kw0 cg27 0x0 J35 0x2
def K109:W:=kw0 (rawP.getD 5 0&&&mz 0) 0x100001084210800000000080000040008000080000040000021000000000008000 0x8420000000002108421000000000000000000000000000000000000000000000 0x3
def K110:W:=kw0 (rawP.getD 4 0&&&mz 0) 0x8000000000002000400004000002000000000000002000000 0x401080000002000000084210800000000000000000000000000000000000020 0x3
def K111:W:=kw0 (rawP.getD 3 0&&&mz 0) 0x1000000040000400004000000000000000200000100020080000000000001 0x20004000000100000000000042100000000000000000000000000000100000 0x3
def K112:W:=kw0 (rawP.getD 2 0&&&mz 0) 0x10000000000000200000100000000010000008001000200000000000 0x200000000000000000000008421000000000000000004000000000000 0x3
def K113:W:=kw0 (rawP.getD 1 0&&&mz 0) 0x20084200840000020000010000000020000000000000400080000000008400 0x84210800000000000000040000000 0x3
def K114:W:=kw0 (rawP.getD 0 0&&&mz 0) 0x400000000000000001000000800000001000000800000000000010000000000 0x10840000000000000000000000000000042108400000000800000000 0x3
def K115:W:=kw0 cg2 0x400000000000008001000000802000401004000802000000000010002000000 0x0 0x0
def K116:W:=kw0 cg8 0x0 0x10840000000000000000000000084210842108400000000840000000 0x0
def K117:W:=kw0 cg9 0x10000008000000200002100400004010002008001000200002000000 0x0 0x0
def V0:=[K48,K49,K50,K52,K53,K54,K56]
def V1:=[K48,K49,K50,K52,K53,K54,K72]
def V2:=[K48,K49,K50,K64,K52,K53,K54]
def V3:=[K48,K49,K50,K52,K53,K54,K58]
def V4:=[K48,K49,K50,K52,K62,K53,K54]
def V5:=[K48,K49,K50,K52,K53,K54,K60]
def V6:=[K48,K49,K50,K52,K63,K53,K54]
def V7:=[K48,K49,K50,K52,K53,K54,K85]
def V8:=[K48,K49,K50,K69,K52,K53,K54]
def V9:=[K48,K49,K50,K52,K53,K54,K65]
def V10:=[K48,K49,K66,K50,K52,K53,K54]
def V11:=[K48,K49,K50,K52,K102,K103,K56]
def V12:=[K48,K49,K50,K52,K102,K103,K72]
def V13:=[K48,K49,K50,K52,K62,K102,K103]
def V14:=[K48,K49,K50,K52,K102,K103,K60]
def V15:=[K48,K49,K50,K52,K63,K102,K103]
def V16:=[K48,K49,K50,K51,K52,K53,K54]
def V17:=[K55,K48,K49,K50,K52,K53,K54,K56]
def V18:=[K57,K48,K49,K50,K52,K53,K54,K56]
def V19:=[K48,K49,K50,K52,K53,K54,K58,K56]
def V20:=[K48,K49,K50,K52,K53,K54,K59,K56]
def V21:=[K48,K49,K50,K52,K53,K54,K60,K56]
def V22:=[K48,K49,K50,K52,K53,K61,K54,K56]
def V23:=[K48,K49,K50,K52,K62,K53,K54,K56]
def V24:=[K48,K49,K50,K52,K63,K53,K54,K56]
def V25:=[K48,K49,K50,K64,K52,K53,K54,K56]
def V26:=[K48,K49,K50,K52,K53,K54,K65,K56]
def V27:=[K48,K49,K66,K50,K52,K53,K54,K56]
def V28:=[K48,K49,K67,K50,K52,K53,K54,K56]
def V29:=[K48,K49,K50,K52,K53,K68,K54,K56]
def V30:=[K48,K49,K50,K69,K52,K53,K54,K56]
def V31:=[K48,K70,K50,K52,K53,K56]
def V32:=[K48,K50,K52,K63,K53,K54,K56]
def V33:=[K48,K49,K50,K52,K71,K54]
def V34:=[K48,K49,K50,K52,K53,K54,K58,K72]
def V35:=[K48,K49,K50,K52,K53,K54,K59,K72]
def V36:=[K48,K49,K50,K52,K53,K54,K60,K72]
def V37:=[K48,K49,K50,K52,K53,K54,K56,K72]
def V38:=[K48,K49,K50,K52,K53,K61,K54,K72]
def V39:=[K48,K49,K50,K52,K53,K73,K54,K72]
def V40:=[K48,K49,K50,K52,K62,K53,K54,K72]
def V41:=[K48,K49,K50,K52,K63,K53,K54,K72]
def V42:=[K48,K49,K50,K64,K52,K53,K54,K72]
def V43:=[K48,K49,K50,K52,K53,K54,K65,K72]
def V44:=[K48,K49,K66,K50,K52,K53,K54,K72]
def V45:=[K48,K49,K50,K64,K53,K72]
def V46:=[K48,K50,K52,K74,K53,K54]
def V47:=[K48,K75,K49,K50,K64,K52,K53,K54]
def V48:=[K48,K49,K50,K76,K64,K52,K53,K54]
def V49:=[K48,K49,K66,K50,K64,K52,K53,K54]
def V50:=[K48,K49,K50,K69,K64,K52,K53,K54]
def V51:=[K48,K49,K50,K52,K63,K53,K54,K58]
def V52:=[K48,K49,K50,K52,K62,K58]
def V53:=[K48,K75,K49,K50,K52,K62,K53,K54]
def V54:=[K48,K77,K49,K50,K52,K62,K53,K54]
def V55:=[K48,K49,K50,K76,K52,K62,K53,K54]
def V56:=[K48,K49,K50,K52,K63,K62,K53,K54]
def V57:=[K48,K49,K67,K50,K52,K62,K53,K54]
def V58:=[K48,K49,K50,K69,K52,K62,K54]
def V59:=[K78,K49,K50,K52,K53,K54]
def V60:=[K48,K77,K49,K50,K52,K53,K54,K60]
def V61:=[K48,K49,K50,K52,K53,K73,K54,K60]
def V62:=[K48,K49,K50,K52,K62,K53,K54,K60]
def V63:=[K48,K49,K50,K52,K63,K53,K54,K60]
def V64:=[K48,K49,K50,K64,K52,K53,K54,K60]
def V65:=[K48,K49,K50,K69,K52,K53,K54,K60]
def V66:=[K48,K49,K79,K52,K53,K60]
def V67:=[K80,K49,K50,K52,K63,K53,K54]
def V68:=[K48,K49,K50,K52,K81,K63,K53,K54]
def V69:=[K48,K49,K82,K50,K52,K63,K53,K54]
def V70:=[K48,K49,K50,K83,K52,K63,K53,K54]
def V71:=[K55,K48,K49,K50,K52,K63,K53,K54]
def V72:=[K84,K48,K49,K50,K52,K63,K53,K54]
def V73:=[K48,K49,K79,K50,K52,K63,K53,K54]
def V74:=[K48,K49,K50,K76,K52,K63,K53,K54]
def V75:=[K48,K77,K50,K63,K53,K54]
def V76:=[K48,K49,K50,K64,K52,K63,K53,K54]
def V77:=[K48,K49,K66,K50,K52,K63,K53,K54]
def V78:=[K48,K49,K67,K50,K52,K63,K53,K54]
def V79:=[K48,K49,K50,K69,K52,K63,K53,K54]
def V80:=[K48,K49,K50,K52,K53,K54,K60,K85]
def V81:=[K55,K48,K49,K50,K69,K52,K53,K54]
def V82:=[K48,K77,K49,K50,K69,K52,K53,K54]
def V83:=[K48,K49,K79,K50,K69,K52,K53,K54]
def V84:=[K48,K49,K50,K76,K69,K52,K53,K54]
def V85:=[K48,K49,K67,K50,K69,K52,K53,K54]
def V86:=[K48,K49,K50,K52,K63,K53,K54,K65]
def V87:=[K48,K49,K86,K50,K52,K53,K54]
def V88:=[K84,K48,K49,K66,K50,K52,K53,K54]
def V89:=[K48,K77,K49,K66,K50,K52,K53,K54]
def V90:=[K48,K49,K67,K50,K52,K53,K54]
def V91:=[K48,K49,K50,K52,K53,K68,K54]
def V92:=[K48,K49,K50,K52,K53,K54,K59]
def V93:=[K48,K49,K50,K76,K52,K53,K54]
def V94:=[K48,K49,K50,K52,K53,K61,K54]
def V95:=[K48,K49,K50,K52,K53,K73,K54]
def V96:=[K48,K49,K50,K52,K53,K54,K87]
def V97:=[K48,K49,K50,K52,K53,K54,K88]
def V98:=[K48,K89,K49,K50,K52,K53,K54]
def V99:=[K48,K49,K50,K52,K53,K90,K54]
def V100:=[K48,K49,K50,K52,K53,K54,K91]
def V101:=[K48,K92,K49,K50,K52,K53,K54]
def V102:=[K48,K49,K50,K93,K52,K53,K54]
def V103:=[K48,K49,K94,K50,K52,K53,K54]
def V104:=[K48,K49,K50,K52,K95,K53,K54]
def V105:=[K48,K49,K50,K96,K52,K53,K54]
def V106:=[K48,K49,K50,K97,K52,K53,K54]
def V107:=[K48,K49,K50,K52,K53,K98,K54]
def V108:=[K48,K49,K50,K52,K99,K53,K54]
def V109:=[K48,K49,K50,K52,K53,K100,K54]
def V110:=[K57,K48,K49,K50,K52,K53,K54]
def V111:=[K48,K49,K50,K52,K101,K53,K54]
def V112:=[K48,K49,K50,K52,K102,K103,K60,K56]
def V113:=[K48,K49,K104,K50,K52,K102,K103,K56]
def V114:=[K48,K49,K67,K50,K52,K102,K103,K56]
def V115:=[K48,K49,K50,K105,K52,K102,K103,K56]
def V116:=[K48,K106,K50,K52,K102,K56]
def V117:=[K48,K50,K52,K63,K102,K103,K56]
def V118:=[K48,K49,K50,K107,K102,K72]
def V119:=[K48,K49,K50,K52,K102,K103,K58]
def V120:=[K48,K49,K50,K105,K52,K62,K103]
def V121:=[K48,K49,K50,K52,K63,K102,K103,K60]
def V122:=[K48,K49,K50,K52,K108,K63,K102,K103]
def V123:=[K48,K77,K50,K63,K102,K103]
def V124:=[K48,K49,K104,K50,K52,K63,K102,K103]
def V125:=[K48,K49,K67,K50,K52,K102,K103]
def V126:=[K48,K49,K50,K105,K52,K102,K103]
def V127:=[K48,K49,K50,K52,K102,K103,K65]
def V128:=[K48,K49,K104,K50,K52,K102,K103]
def V129:=[K109,K110,K111,K112,K113,K114,K115]
def V130:=[K109,K110,K111,K112,K116,K113,K114]
def V131:=[K109,K110,K111,K112,K117,K113,K114]
def baseTab1:=cut3.map (gR 1)
def tb1:=pr baseTab1 0
def baseTab2:=cut3.map (gR 2)
def u213p0:List (ℕ×ℕ):=[(74,3),(98,3),(100,3),(290,3),(546,3),(1058,3),(1064,3),(2562,3),(3073,3)]
def u213All:List (ℕ×ℕ):=(u213p0.map (λ x=>(x.1,x.2+1)))
def tab2s1d3:List (ℕ×ℕ):=u213All ++ baseTab2.filter (λ x=>!u213All.any (λ y=>Nat.beq x.1 y.1))
def u212p0:List (ℕ×ℕ):=[(34,6),(10,4),(36,4),(40,4),(66,4),(68,4),(72,4),(80,3),(96,4),(129,3),(132,3),(136,3),(144,3),(160,3),(257,3),(258,4),(272,3),(288,4),(516,3),(528,3),(544,4),(1025,4),(1026,4),(1028,5),(1032,4),(1056,4),(2049,4),(2050,4),(2056,3),(2064,3),(2560,4),(3072,4)]
def u212All:List (ℕ×ℕ):=(u212p0.map (λ x=>(x.1,x.2+1)))
def tab2s1d2:List (ℕ×ℕ):=u212All ++ tab2s1d3.filter (λ x=>!u212All.any (λ y=>Nat.beq x.1 y.1))
def u211p0:List (ℕ×ℕ):=[(8,7),(2048,7),(1024,7),(512,6),(16,6),(128,6),(64,6),(1,5),(2,7),(4,6),(256,5)]
def u211All:List (ℕ×ℕ):=(u211p0.map (λ x=>(x.1,x.2+1)))
def tab2s1d1:List (ℕ×ℕ):=u211All ++ tab2s1d2.filter (λ x=>!u211All.any (λ y=>Nat.beq x.1 y.1))
def u221p0:List (ℕ×ℕ):=[(32,8)]
def u221All:List (ℕ×ℕ):=(u221p0.map (λ x=>(x.1,x.2+1)))
def tab2s2d1:List (ℕ×ℕ):=u221All ++ tab2s1d1.filter (λ x=>!u221All.any (λ y=>Nat.beq x.1 y.1))
def tb2:=pr tab2s2d1 0
def baseTab3:=cut3.map (gR 3)
def u313p0:List (ℕ×ℕ):=[(74,2),(98,2),(100,2),(290,2),(546,2),(1058,2),(1064,2),(2562,2),(3073,2)]
def u313All:List (ℕ×ℕ):=(u313p0.map (λ x=>(x.1,x.2+1)))
def tab3s1d3:List (ℕ×ℕ):=u313All ++ baseTab3.filter (λ x=>!u313All.any (λ y=>Nat.beq x.1 y.1))
def u312p0:List (ℕ×ℕ):=[(10,3),(34,5),(36,3),(40,3),(66,3),(68,3),(72,3),(80,2),(96,3),(129,2),(132,2),(136,2),(144,2),(160,2),(257,2),(258,3),(272,2),(288,3),(516,2),(528,2),(544,3),(1025,3),(1026,3),(1028,4),(1032,3),(1056,3),(2049,3),(2050,3),(2056,2),(2064,2),(2560,3),(3072,3)]
def u312All:List (ℕ×ℕ):=(u312p0.map (λ x=>(x.1,x.2+1)))
def tab3s1d2:List (ℕ×ℕ):=u312All ++ tab3s1d3.filter (λ x=>!u312All.any (λ y=>Nat.beq x.1 y.1))
def u311p0:List (ℕ×ℕ):=[(8,6),(2048,6),(1,4),(2,6),(4,5),(16,5),(32,7),(64,5),(128,5),(256,4),(512,5),(1024,6)]
def u311All:List (ℕ×ℕ):=(u311p0.map (λ x=>(x.1,x.2+1)))
def tab3s1d1:List (ℕ×ℕ):=u311All ++ tab3s1d2.filter (λ x=>!u311All.any (λ y=>Nat.beq x.1 y.1))
def u323p0:List (ℕ×ℕ):=[(74,3),(98,3),(100,3),(290,3),(546,3),(1058,3),(1064,3),(2562,3),(3073,3)]
def u323All:List (ℕ×ℕ):=(u323p0.map (λ x=>(x.1,x.2+1)))
def tab3s2d3:List (ℕ×ℕ):=u323All ++ tab3s1d1.filter (λ x=>!u323All.any (λ y=>Nat.beq x.1 y.1))
def u322p0:List (ℕ×ℕ):=[(10,4),(36,4),(40,4),(66,4),(68,4),(72,4),(80,3),(96,4),(129,3),(132,3),(136,3),(144,3),(160,3),(257,3),(258,4),(272,3),(288,4),(516,3),(528,3),(544,4),(1025,4),(1026,4),(1028,5),(1032,4),(1056,4),(2049,4),(2050,4),(2056,3),(2064,3),(2560,4),(3072,4)]
def u322All:List (ℕ×ℕ):=(u322p0.map (λ x=>(x.1,x.2+1)))
def tab3s2d2:List (ℕ×ℕ):=u322All ++ tab3s2d3.filter (λ x=>!u322All.any (λ y=>Nat.beq x.1 y.1))
def u321p0:List (ℕ×ℕ):=[(512,6),(16,6),(128,6),(64,6),(1,5),(4,6),(256,5)]
def u321All:List (ℕ×ℕ):=(u321p0.map (λ x=>(x.1,x.2+1)))
def tab3s2d1:List (ℕ×ℕ):=u321All ++ tab3s2d2.filter (λ x=>!u321All.any (λ y=>Nat.beq x.1 y.1))
def u332p0:List (ℕ×ℕ):=[(34,6)]
def u332All:List (ℕ×ℕ):=(u332p0.map (λ x=>(x.1,x.2+1)))
def tab3s3d2:List (ℕ×ℕ):=u332All ++ tab3s2d1.filter (λ x=>!u332All.any (λ y=>Nat.beq x.1 y.1))
def u331p0:List (ℕ×ℕ):=[(8,7),(1024,7),(2,7)]
def u331All:List (ℕ×ℕ):=(u331p0.map (λ x=>(x.1,x.2+1)))
def tab3s3d1:List (ℕ×ℕ):=u331All ++ tab3s3d2.filter (λ x=>!u331All.any (λ y=>Nat.beq x.1 y.1))
def tb3:=pr tab3s3d1 0
def f0P0:List (ℕ×ℕ×ℕ):=[(0,0x7fffffffff,1),(1,0x7fffffffff,1),(2,0x7fffffffff,1),(3,0x7fffffffff,1),(4,0x7fffffffff,1),(5,0x7fffffffff,1),(6,0x7fffffffff,1),(7,0x7fffffffff,1),(8,0x7fffffffff,1),(9,0x7fffffffff,1),(10,0x7fffffffff,1),(11,0x7fffffffff,1)]
def fl12All:=f0P0
def fl0M:List (ℕ×ℕ):=[(0x6df3bc5ea7,0),(0x10050,0),(0xa000,0),(0x1008020000,0),(0x204400108,1)]
def fl1M:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def fl2M:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def fl3M:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def fHP0:List (ℕ×ℕ×ℕ):=[(4,0x7fffffffff,1),(5,0x7fffffffff,1),(6,0x7fffffffff,1),(7,0x7fffffffff,1),(8,0x7fffffffff,1),(9,0x7fffffffff,1),(10,0x7fffffffff,1),(11,0x7fffffffff,1),(12,0x7fffffffff,1)]
def flHiAll:=fHP0
namespace BS
def rG1:ℕ:=pL (tb1.map λ _=>16)
noncomputable def nP1 (p:Rn) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y=>mv p (lz 0) (mz 0) rG1 k t z v y))
  true (Nat.ble v.length 1)
noncomputable def nF1 (p q:Rn) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (mv p (lz 0) (mz 0) rG1 k t z v y) true
    (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rG1 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
  true (Nat.ble v.length 1)
noncomputable def B1pb:Rn:=look (lz 0) (mz 0) rG1 13
noncomputable def B1fa:Rn:=lk1 (lz 0) (mz 0) rG1 13 12
noncomputable def B1fb:Rn:=lk1 (lz 0) (mz 0) rG1 13 13
noncomputable def u1_0:Rn:=(cA B1pb 11 1 J36 V16)
noncomputable def u1_1:Rn:=(cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA B1fa 11 1 J37 V17) 11 1 J46 V26) 11 1 J47 V27) 11 1 J48 V28) 11 1 J49 V29) 11 1 J50 V30) 11 1 J51 V31) 11 1 J52 V32) 11 1 J38 V18) 11 1 J39 V19) 11 1 J40 V20) 11 1 J41 V21) 11 1 J42 V22) 11 1 J43 V23) 11 1 J44 V24) 11 1 J45 V25)
noncomputable def u1_2:Rn:=(cA B1fb 12 1 J4 V0)
noncomputable def b1c0run (H ph:ℕ):Bool:=rC0 B1pb u1_2 [] tb1 0 13 1 H ph
noncomputable def u1_3:Rn:=(cA B1pb 11 1 J53 V33)
noncomputable def u1_4:Rn:=(cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA B1fa 11 1 J54 V34) 11 1 J55 V35) 11 1 J56 V36) 11 1 J57 V37) 11 1 J58 V38) 11 1 J59 V39) 11 1 J60 V40) 11 1 J61 V41) 11 1 J62 V42) 11 1 J63 V43) 11 1 J64 V44) 11 1 J65 V45)
noncomputable def u1_5:Rn:=(cA B1pb 11 1 J66 V46)
noncomputable def u1_6:Rn:=(cA (cA (cA (cA B1fa 11 1 J67 V47) 11 1 J68 V48) 11 1 J69 V49) 11 1 J70 V50)
noncomputable def u1_7:Rn:=(cA (cA B1fb 12 1 J5 V1) 12 1 J6 V2)
noncomputable def b1c1run (H ph:ℕ):Bool:=rC0 B1pb u1_7 [] tb1 0 13 1 H ph
noncomputable def u1_8:Rn:=(cA (cA B1fa 11 1 J71 V51) 11 1 J72 V52)
noncomputable def u1_9:Rn:=(cA (cA (cA (cA (cA (cA B1fa 11 1 J73 V53) 11 1 J74 V54) 11 1 J75 V55) 11 1 J76 V56) 11 1 J77 V57) 11 1 J78 V58)
noncomputable def u1_10:Rn:=(cA (cA B1fb 12 1 J7 V3) 12 1 J8 V4)
noncomputable def b1c2run (H ph:ℕ):Bool:=rC0 B1pb u1_10 [] tb1 0 13 1 H ph
noncomputable def u1_11:Rn:=(cA B1pb 11 1 J79 V59)
noncomputable def u1_12:Rn:=(cA (cA (cA (cA (cA (cA (cA B1fa 11 1 J80 V60) 11 1 J81 V61) 11 1 J82 V62) 11 1 J83 V63) 11 1 J84 V64) 11 1 J85 V65) 11 1 J86 V66)
noncomputable def u1_13:Rn:=(cA B1fb 12 1 J9 V5)
noncomputable def b1c3run (H ph:ℕ):Bool:=rC0 B1pb u1_13 [] tb1 0 13 1 H ph
noncomputable def u1_14:Rn:=(cA (cA (cA (cA B1pb 11 1 J87 V67) 11 1 J88 V68) 11 1 J89 V69) 11 1 J90 V70)
noncomputable def u1_15:Rn:=(cA (cA (cA (cA (cA (cA (cA (cA (cA B1fa 11 1 J91 V71) 11 1 J92 V72) 11 1 J93 V73) 11 1 J94 V74) 11 1 J95 V75) 11 1 J96 V76) 11 1 J97 V77) 11 1 J98 V78) 11 1 J99 V79)
noncomputable def u1_16:Rn:=(cA B1fb 12 1 J10 V6)
noncomputable def b1c4run (H ph:ℕ):Bool:=rC0 B1pb u1_16 [] tb1 0 13 1 H ph
noncomputable def u1_17:Rn:=(cA B1fa 11 1 J100 V80)
noncomputable def u1_18:Rn:=(cA (cA (cA (cA (cA B1fa 11 1 J101 V81) 11 1 J102 V82) 11 1 J103 V83) 11 1 J104 V84) 11 1 J105 V85)
noncomputable def u1_19:Rn:=(cA (cA B1fb 12 1 J11 V7) 12 1 J12 V8)
noncomputable def b1c5run (H ph:ℕ):Bool:=rC0 B1pb u1_19 [] tb1 0 13 1 H ph
noncomputable def u1_20:Rn:=(cA B1fa 11 1 J106 V86)
noncomputable def u1_21:Rn:=(cA B1pb 11 1 J107 V87)
noncomputable def u1_22:Rn:=(cA (cA B1fa 11 1 J108 V88) 11 1 J109 V89)
noncomputable def u1_23:Rn:=(cA (cA B1fb 12 1 J13 V9) 12 1 J14 V10)
noncomputable def b1c6run (H ph:ℕ):Bool:=rC0 B1pb u1_23 [] tb1 0 13 1 H ph
noncomputable def u1_24:Rn:=(cA (cA B1fb 12 1 J110 V90) 12 1 J111 V91)
noncomputable def b1c7run (H ph:ℕ):Bool:=rC0 B1pb u1_24 [] tb1 0 13 1 H ph
noncomputable def u1_25:Rn:=(cA (cA B1fb 12 1 J112 V92) 12 1 J113 V93)
noncomputable def b1c8run (H ph:ℕ):Bool:=rC0 B1pb u1_25 [] tb1 0 13 1 H ph
noncomputable def u1_26:Rn:=(cA (cA B1fb 12 1 J114 V94) 12 1 J115 V95)
noncomputable def b1c9run (H ph:ℕ):Bool:=rC0 B1pb u1_26 [] tb1 0 13 1 H ph
noncomputable def u1_27:Rn:=(cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA B1pb 11 0 J2 V105) 11 0 J2 V106) 11 0 J121 V107) 11 0 J122 V108) 11 0 J123 V109) 11 0 J116 V96) 11 0 J117 V97) 11 0 J118 V98) 11 0 J119 V99) 11 0 J0 V100) 11 0 J0 V101) 11 0 J1 V102) 11 0 J1 V103) 11 0 J120 V104)
noncomputable def u1_28:Rn:=(cA (cA B1fb 12 1 J124 V110) 12 1 J125 V111)
noncomputable def b1c10run (H ph:ℕ):Bool:=rC0 u1_27 u1_28 [] tb1 0 13 1 H ph
end BS
def gm1:List (ℕ×ℕ):=[(0x6df3ac5ea7,0),(0x40,0),(0x20000,0),(0x2000,0),(0x8000,0),(0x100000,0),(0x8000000,0),(0x10010,0),(0x200400000,0),(0x4000108,0),(0x1000000000,1)]
namespace BS
def rG2:ℕ:=pL (tb2.map λ _=>16)
noncomputable def nP2 (p:Rn) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y=>mv p (lz 0) (mz 0) rG2 k t z v y))
  true (Nat.ble v.length 1)
noncomputable def nF2 (p q:Rn) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (mv p (lz 0) (mz 0) rG2 k t z v y) true
    (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rG2 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
  true (Nat.ble v.length 1)
noncomputable def B2fa:Rn:=lk1 (lz 0) (mz 0) rG2 13 12
noncomputable def B2fb:Rn:=lk1 (lz 0) (mz 0) rG2 13 13
noncomputable def B2pb:Rn:=look (lz 0) (mz 0) rG2 13
noncomputable def Y0:Rn:=(cA (cA (cA (cA (cA (cA B2fa 11 2 J126 V112) 11 2 J127 V113) 11 2 J128 V114) 11 2 J129 V115) 11 2 J130 V116) 11 2 J131 V117)
noncomputable def Y1:Rn:=(cA B2fb 12 2 J15 V11)
noncomputable def b2c0run (H ph:ℕ):Bool:=rC0 B2pb Y1 [] tb2 0 13 2 H ph
noncomputable def Y2:Rn:=(cA B2fa 11 2 J132 V118)
noncomputable def Y3:Rn:=(cA B2fb 12 2 J16 V12)
noncomputable def b2c1run (H ph:ℕ):Bool:=rC0 B2pb Y3 [] tb2 0 13 2 H ph
noncomputable def Y4:Rn:=(cA B2fa 11 2 J134 V120)
noncomputable def Y5:Rn:=(cA (cA B2fb 12 2 J17 V13) 12 2 J133 V119)
noncomputable def b2c2run (H ph:ℕ):Bool:=rC0 B2pb Y5 [] tb2 0 13 2 H ph
noncomputable def Y6:Rn:=(cA B2fa 11 2 J135 V121)
noncomputable def Y7:Rn:=(cA B2fb 12 2 J18 V14)
noncomputable def b2c3run (H ph:ℕ):Bool:=rC0 B2pb Y7 [] tb2 0 13 2 H ph
noncomputable def Y8:Rn:=(cA B2pb 11 2 J136 V122)
noncomputable def Y9:Rn:=(cA (cA B2fa 11 2 J137 V123) 11 2 J138 V124)
noncomputable def Y10:Rn:=(cA B2fb 12 2 J19 V15)
noncomputable def b2c4run (H ph:ℕ):Bool:=rC0 B2pb Y10 [] tb2 0 13 2 H ph
noncomputable def Y11:Rn:=(cA (cA B2fb 12 2 J139 V125) 12 2 J140 V126)
noncomputable def b2c5run (H ph:ℕ):Bool:=rC0 B2pb Y11 [] tb2 0 13 2 H ph
noncomputable def Y12:Rn:=(cA (cA B2fb 12 2 J141 V127) 12 2 J142 V128)
noncomputable def b2c6run (H ph:ℕ):Bool:=rC0 B2pb Y12 [] tb2 0 13 2 H ph
end BS
def gm2:List (ℕ×ℕ):=[(0x6df3ac5ea7,0),(0x1000000040,0),(0x20010,0),(0x402000,0),(0x204008000,0),(0x110100,0),(0x8000008,1)]
namespace BS
def rG3:ℕ:=pL (tb3.map λ _=>16)
noncomputable def nP3 (p:Rn) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y=>mv p (lz 0) (mz 0) rG3 k t z v y))
  true (Nat.ble v.length 1)
noncomputable def nF3 (p q:Rn) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (mv p (lz 0) (mz 0) rG3 k t z v y) true
    (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rG3 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
  true (Nat.ble v.length 1)
noncomputable def B3fb:Rn:=lk1 (lz 0) (mz 0) rG3 13 13
noncomputable def B3pb:Rn:=look (lz 0) (mz 0) rG3 13
noncomputable def D0:Rn:=(cA (cA (cA B3fb 12 3 J143 V129) 12 3 J144 V130) 12 3 J145 V131)
noncomputable def b3c0run (H ph:ℕ):Bool:=rC0 B3pb D0 [] tb3 0 13 3 H ph
end BS
def gm3:List (ℕ×ℕ):=[(0x7fffffdfef,0),(0x2010,1)]
def gm4:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def gm5:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def gm6:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def gm7:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def gm8:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def gm9:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def gm10:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def gm11:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def gm12:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def gm13:List (ℕ×ℕ):=[(0x7fffffffff,1)]
def f (x:Fin 6 -> Bool):Bool:=((((((((((((x 0&&x 1)&&x 3)||((x 0&&x 2)&&x 3))||((x 0&&x 1)&&x 4))||((x 0&&x 2)&&x 4))||((x 1&&x 2)&&x 4))||((x 0&&x 3)&&x 4))||((x 2&&x 3)&&x 4))||((x 0&&x 2)&&x 5))||((x 1&&x 2)&&x 5))||((x 1&&x 3)&&x 5))||((x 0&&x 4)&&x 5))
def EF:ℕ:=((((((((((((rawP.getD 0 0&&&rawP.getD 1 0)&&&rawP.getD 3 0)|||((rawP.getD 0 0&&&rawP.getD 2 0)&&&rawP.getD 3 0))|||((rawP.getD 0 0&&&rawP.getD 1 0)&&&rawP.getD 4 0))|||((rawP.getD 0 0&&&rawP.getD 2 0)&&&rawP.getD 4 0))|||((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 4 0))|||((rawP.getD 0 0&&&rawP.getD 3 0)&&&rawP.getD 4 0))|||((rawP.getD 2 0&&&rawP.getD 3 0)&&&rawP.getD 4 0))|||((rawP.getD 0 0&&&rawP.getD 2 0)&&&rawP.getD 5 0))|||((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 5 0))|||((rawP.getD 1 0&&&rawP.getD 3 0)&&&rawP.getD 5 0))|||((rawP.getD 0 0&&&rawP.getD 4 0)&&&rawP.getD 5 0))
def target:(Fin 6 -> Bool) -> Bool:=λ x=>Nat.testBit (4276808928*2 ^ 32+4209551360) (∑ i:Fin 6,if x i then 2 ^ (i:ℕ) else 0)
def witness:PEqualNP.CircuitLowerBounds.Circuit :=
 ⟨[⟨.and,[0,1]⟩,⟨.or,[6,2]⟩,⟨.or,[0,1]⟩,⟨.and,[0,3]⟩,⟨.or,[9,5]⟩,⟨.and,[0,4]⟩,⟨.or,[11,2]⟩,⟨.and,[8,12]⟩,⟨.or,[13,1]⟩,⟨.or,[13,3]⟩,⟨.and,[14,10]⟩,⟨.and,[7,4]⟩,⟨.or,[16,17]⟩,⟨.and,[18,15]⟩],19⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem kall:((((((((BS.B1pb 11 1 J36 V16=false)∧(BS.B1fa 11 1 J37 V17=false))∧((BS.B1fa 11 1 J38 V18=false)∧(BS.B1fa 11 1 J39 V19=false)))∧(((BS.B1fa 11 1 J40 V20=false)∧(BS.B1fa 11 1 J41 V21=false))∧((BS.B1fa 11 1 J42 V22=false)∧(BS.B1fa 11 1 J43 V23=false))))∧((((BS.B1fa 11 1 J44 V24=false)∧(BS.B1fa 11 1 J45 V25=false))∧((BS.B1fa 11 1 J46 V26=false)∧(BS.B1fa 11 1 J47 V27=false)))∧(((BS.B1fa 11 1 J48 V28=false)∧(BS.B1fa 11 1 J49 V29=false))∧((BS.B1fa 11 1 J50 V30=false)∧(BS.B1fa 11 1 J51 V31=false)))))∧(((((BS.B1fa 11 1 J52 V32=false)∧(BS.nF1 BS.u1_0 BS.u1_1 12 1 J4 V0=false))∧((BS.B1pb 11 1 J53 V33=false)∧(BS.B1fa 11 1 J54 V34=false)))∧(((BS.B1fa 11 1 J55 V35=false)∧(BS.B1fa 11 1 J56 V36=false))∧((BS.B1fa 11 1 J57 V37=false)∧(BS.B1fa 11 1 J58 V38=false))))∧((((BS.B1fa 11 1 J59 V39=false)∧(BS.B1fa 11 1 J60 V40=false))∧((BS.B1fa 11 1 J61 V41=false)∧(BS.B1fa 11 1 J62 V42=false)))∧(((BS.B1fa 11 1 J63 V43=false)∧(BS.B1fa 11 1 J64 V44=false))∧((BS.B1fa 11 1 J65 V45=false)∧((BS.nF1 BS.u1_3 BS.u1_4 12 1 J5 V1=false)∧(BS.B1pb 11 1 J66 V46=false)))))))∧((((((BS.B1fa 11 1 J67 V47=false)∧(BS.B1fa 11 1 J68 V48=false))∧((BS.B1fa 11 1 J69 V49=false)∧(BS.B1fa 11 1 J70 V50=false)))∧(((BS.nF1 BS.u1_5 BS.u1_6 12 1 J6 V2=false)∧(BS.B1fa 11 1 J71 V51=false))∧((BS.B1fa 11 1 J72 V52=false)∧(BS.nF1 BS.B1pb BS.u1_8 12 1 J7 V3=false))))∧((((BS.B1fa 11 1 J73 V53=false)∧(BS.B1fa 11 1 J74 V54=false))∧((BS.B1fa 11 1 J75 V55=false)∧(BS.B1fa 11 1 J76 V56=false)))∧(((BS.B1fa 11 1 J77 V57=false)∧(BS.B1fa 11 1 J78 V58=false))∧((BS.nF1 BS.B1pb BS.u1_9 12 1 J8 V4=false)∧((BS.B1pb 11 1 J79 V59=false)∧(BS.B1fa 11 1 J80 V60=false))))))∧(((((BS.B1fa 11 1 J81 V61=false)∧(BS.B1fa 11 1 J82 V62=false))∧((BS.B1fa 11 1 J83 V63=false)∧(BS.B1fa 11 1 J84 V64=false)))∧(((BS.B1fa 11 1 J85 V65=false)∧(BS.B1fa 11 1 J86 V66=false))∧((BS.nF1 BS.u1_11 BS.u1_12 12 1 J9 V5=false)∧(BS.B1pb 11 1 J87 V67=false))))∧((((BS.B1pb 11 1 J88 V68=false)∧(BS.B1pb 11 1 J89 V69=false))∧((BS.B1pb 11 1 J90 V70=false)∧(BS.B1fa 11 1 J91 V71=false)))∧(((BS.B1fa 11 1 J92 V72=false)∧(BS.B1fa 11 1 J93 V73=false))∧((BS.B1fa 11 1 J94 V74=false)∧((BS.B1fa 11 1 J95 V75=false)∧(BS.B1fa 11 1 J96 V76=false))))))))∧(((((((BS.B1fa 11 1 J97 V77=false)∧(BS.B1fa 11 1 J98 V78=false))∧((BS.B1fa 11 1 J99 V79=false)∧(BS.nF1 BS.u1_14 BS.u1_15 12 1 J10 V6=false)))∧(((BS.B1fa 11 1 J100 V80=false)∧(BS.nF1 BS.B1pb BS.u1_17 12 1 J11 V7=false))∧((BS.B1fa 11 1 J101 V81=false)∧(BS.B1fa 11 1 J102 V82=false))))∧((((BS.B1fa 11 1 J103 V83=false)∧(BS.B1fa 11 1 J104 V84=false))∧((BS.B1fa 11 1 J105 V85=false)∧(BS.nF1 BS.B1pb BS.u1_18 12 1 J12 V8=false)))∧(((BS.B1fa 11 1 J106 V86=false)∧(BS.nF1 BS.B1pb BS.u1_20 12 1 J13 V9=false))∧((BS.B1pb 11 1 J107 V87=false)∧((BS.B1fa 11 1 J108 V88=false)∧(BS.B1fa 11 1 J109 V89=false))))))∧(((((BS.nF1 BS.u1_21 BS.u1_22 12 1 J14 V10=false)∧(BS.B1fb 12 1 J110 V90=false))∧((BS.B1fb 12 1 J111 V91=false)∧(BS.B1fb 12 1 J112 V92=false)))∧(((BS.B1fb 12 1 J113 V93=false)∧(BS.B1fb 12 1 J114 V94=false))∧((BS.B1fb 12 1 J115 V95=false)∧(BS.B1pb 11 0 J116 V96=false))))∧((((BS.B1pb 11 0 J117 V97=false)∧(BS.B1pb 11 0 J118 V98=false))∧((BS.B1pb 11 0 J119 V99=false)∧(BS.B1pb 11 0 J0 V100=false)))∧(((BS.B1pb 11 0 J0 V101=false)∧(BS.B1pb 11 0 J1 V102=false))∧((BS.B1pb 11 0 J1 V103=false)∧((BS.B1pb 11 0 J120 V104=false)∧(BS.B1pb 11 0 J2 V105=false)))))))∧((((((BS.B1pb 11 0 J2 V106=false)∧(BS.B1pb 11 0 J121 V107=false))∧((BS.B1pb 11 0 J122 V108=false)∧(BS.B1pb 11 0 J123 V109=false)))∧(((BS.B1fb 12 1 J124 V110=false)∧(BS.B1fb 12 1 J125 V111=false))∧((BS.b1c0run 0x6df3ac5ea7 0=false)∧(BS.b1c1run 0x40 0=false))))∧((((BS.b1c2run 0x20000 0=false)∧(BS.b1c3run 0x2000 0=false))∧((BS.b1c4run 0x8000 0=false)∧(BS.b1c5run 0x100000 0=false)))∧(((BS.b1c6run 0x8000000 0=false)∧(BS.b1c7run 0x10010 0=false))∧((BS.b1c8run 0x200400000 0=false)∧((BS.b1c9run 0x4000108 0=false)∧(BS.b1c10run 0x1000000000 1=false))))))∧(((((chk [] (pr cut3 0) 0 13 10 0x7fffffffff 1=false)∧(chk [] (pr cut3 0) 0 13 11 0x7fffffffff 1=false))∧((chk [] (pr cut3 0) 0 13 12 0x7fffffffff 1=false)∧(chk [] (pr cut3 0) 0 13 13 0x7fffffffff 1=false)))∧(((BS.B2fa 11 2 J126 V112=false)∧(BS.B2fa 11 2 J127 V113=false))∧((BS.B2fa 11 2 J128 V114=false)∧(BS.B2fa 11 2 J129 V115=false))))∧((((BS.B2fa 11 2 J130 V116=false)∧(BS.B2fa 11 2 J131 V117=false))∧((BS.nF2 BS.B2pb BS.Y0 12 2 J15 V11=false)∧(BS.B2fa 11 2 J132 V118=false)))∧(((BS.nF2 BS.B2pb BS.Y2 12 2 J16 V12=false)∧(BS.B2fb 12 2 J133 V119=false))∧((BS.B2fa 11 2 J134 V120=false)∧((BS.nF2 BS.B2pb BS.Y4 12 2 J17 V13=false)∧(BS.B2fa 11 2 J135 V121=false)))))))))∧((((((((BS.nF2 BS.B2pb BS.Y6 12 2 J18 V14=false)∧(BS.B2pb 11 2 J136 V122=false))∧((BS.B2fa 11 2 J137 V123=false)∧(BS.B2fa 11 2 J138 V124=false)))∧(((BS.nF2 BS.Y8 BS.Y9 12 2 J19 V15=false)∧(BS.B2fb 12 2 J139 V125=false))∧((BS.B2fb 12 2 J140 V126=false)∧(BS.B2fb 12 2 J141 V127=false))))∧((((BS.B2fb 12 2 J142 V128=false)∧(BS.b2c0run 0x6df3ac5ea7 0=false))∧((BS.b2c1run 0x1000000040 0=false)∧(BS.b2c2run 0x20010 0=false)))∧(((BS.b2c3run 0x402000 0=false)∧(BS.b2c4run 0x204008000 0=false))∧((BS.b2c5run 0x110100 0=false)∧(BS.b2c6run 0x8000008 1=false)))))∧(((((chk [] (pr cut3 0) 0 12 0 0x6df3bc5ea7 0=false)∧(chk [] (pr cut3 0) 0 12 0 0x10050 0=false))∧((chk [] (pr cut3 0) 0 12 0 0xa000 0=false)∧(chk [] (pr cut3 0) 0 12 0 0x1008020000 0=false)))∧(((chk [] (pr cut3 0) 0 12 0 0x204400108 1=false)∧(BS.b3c0run 0x7fffffdfef 0=false))∧((BS.chk [] tb3 0 13 3 0x2010 1=false)∧(f1p0.all (gTs 1 cut0)=true))))∧((((f1p1.all (gTs 1 cut0)=true)∧(f2p0.all (gTs 1 cut1)=true))∧((f2p1.all (gTs 1 cut1)=true)∧(f2p2.all (gTs 1 cut1)=true)))∧(((f2p3.all (gTs 1 cut1)=true)∧(f3p0.all (gTs 1 cut2)=true))∧((f3p1.all (gTs 1 cut2)=true)∧((f1p0.all (gTs 2 cut0)=true)∧(f1p1.all (gTs 2 cut0)=true)))))))∧((((((f2p0.all (gTs 2 cut1)=true)∧(f2p1.all (gTs 2 cut1)=true))∧((f2p2.all (gTs 2 cut1)=true)∧(f2p3.all (gTs 2 cut1)=true)))∧(((f3p0.all (gTs 2 cut2)=true)∧(f3p1.all (gTs 2 cut2)=true))∧((u213p0.all (λ e=>baseTab2.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true)∧(u213p0.all (λ e=>baseTab1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true))))∧((((u213p0.all (gUT 2 baseTab2)=true)∧(u212p0.all (λ e=>tab2s1d3.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true))∧((u212p0.all (λ e=>baseTab1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true)∧(u212p0.all (gUT 2 tab2s1d3)=true)))∧(((u211p0.all (λ e=>tab2s1d2.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true)∧(u211p0.all (λ e=>baseTab1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true))∧((u211p0.all (gUT 2 tab2s1d2)=true)∧((u221p0.all (λ e=>tab2s1d1.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true)∧(u221p0.all (λ e=>baseTab1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true))))))∧(((((u221p0.all (gUT 2 tab2s1d1)=true)∧(f1p0.all (gTs 3 cut0)=true))∧((f1p1.all (gTs 3 cut0)=true)∧(f2p0.all (gTs 3 cut1)=true)))∧(((f2p1.all (gTs 3 cut1)=true)∧(f2p2.all (gTs 3 cut1)=true))∧((f2p3.all (gTs 3 cut1)=true)∧(f3p0.all (gTs 3 cut2)=true))))∧((((f3p1.all (gTs 3 cut2)=true)∧(u313p0.all (λ e=>baseTab3.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true))∧((u313p0.all (λ e=>tab2s2d1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true)∧(u313p0.all (gUT 3 baseTab3)=true)))∧(((u312p0.all (λ e=>tab3s1d3.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true)∧(u312p0.all (λ e=>tab2s2d1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true))∧((u312p0.all (gUT 3 tab3s1d3)=true)∧((u311p0.all (λ e=>tab3s1d2.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true)∧(u311p0.all (λ e=>tab2s2d1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true))))))))∧(((((((u311p0.all (gUT 3 tab3s1d2)=true)∧(u323p0.all (λ e=>tab3s1d1.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true))∧((u323p0.all (λ e=>tab2s2d1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true)∧(u323p0.all (gUT 3 tab3s1d1)=true)))∧(((u322p0.all (λ e=>tab3s2d3.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true)∧(u322p0.all (λ e=>tab2s2d1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true))∧((u322p0.all (gUT 3 tab3s2d3)=true)∧(u321p0.all (λ e=>tab3s2d2.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true))))∧((((u321p0.all (λ e=>tab2s2d1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true)∧(u321p0.all (gUT 3 tab3s2d2)=true))∧((u332p0.all (λ e=>tab3s2d1.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true)∧(u332p0.all (λ e=>tab2s2d1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true)))∧(((u332p0.all (gUT 3 tab3s2d1)=true)∧(u331p0.all (λ e=>tab3s3d2.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true))∧((u331p0.all (λ e=>tab2s2d1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true)∧((u331p0.all (gUT 3 tab3s3d2)=true)∧(f0P0.all (okS cut3 0 11)=true))))))∧(((((BS.chk [] tb1 0 12 1 0x7fffffffff 1=false)∧(mFl fl1M=true))∧((BS.chk [] tb2 0 12 2 0x7fffffffff 1=false)∧(mFl fl2M=true)))∧(((BS.chk [] tb3 0 12 3 0x7fffffffff 1=false)∧(mFl fl3M=true))∧((segsX.all segOk=true)∧(segsY.all segOk=true))))∧((((HX=bitsOf segsX)∧(HY=bitsOf segsY))∧((AA&&&TG=AA)∧(TG < 2 ^ NN)))∧(((AA < 2 ^ NN)∧(rawG.all (λ w=>segsX.all (segGood w 0)&&segsY.all (segGood w NN))=true))∧((mFl [(FF,1)]=true)∧((f1p0.all (λ e=>okE [] (pr cut0 e.1) e)=true)∧(f1p1.all (λ e=>okE [] (pr cut0 e.1) e)=true)))))))∧((((((f2p0.all (λ e=>okE [] (pr cut1 e.1) e)=true)∧(f2p1.all (λ e=>okE [] (pr cut1 e.1) e)=true))∧((f2p2.all (λ e=>okE [] (pr cut1 e.1) e)=true)∧(f2p3.all (λ e=>okE [] (pr cut1 e.1) e)=true)))∧(((f3p0.all (λ e=>okE [] (pr cut2 e.1) e)=true)∧(f3p1.all (λ e=>okE [] (pr cut2 e.1) e)=true))∧((mFl fl0M=true)∧(fHP0.all (okS cut3 0 12)=true))))∧(((((List.range 9).all (λ d=>mFl (selT flHiAll (d+4)))=true)∧(mFl gm1=true))∧((mFl gm2=true)∧(BS.B3fb 12 3 J143 V129=false)))∧(((BS.B3fb 12 3 J144 V130=false)∧(BS.B3fb 12 3 J145 V131=false))∧((mFl gm3=true)∧((chk [] (pr cut3 0) 0 13 4 0x7fffffffff 1=false)∧(mFl gm4=true))))))∧(((((chk [] (pr cut3 0) 0 13 5 0x7fffffffff 1=false)∧(mFl gm5=true))∧((chk [] (pr cut3 0) 0 13 6 0x7fffffffff 1=false)∧(mFl gm6=true)))∧(((chk [] (pr cut3 0) 0 13 7 0x7fffffffff 1=false)∧(mFl gm7=true))∧((chk [] (pr cut3 0) 0 13 8 0x7fffffffff 1=false)∧(mFl gm8=true))))∧((((chk [] (pr cut3 0) 0 13 9 0x7fffffffff 1=false)∧(mFl gm9=true))∧((mFl gm10=true)∧(mFl gm11=true)))∧(((mFl gm12=true)∧(mFl gm13=true))∧((EF&&&mz 0=tz 0)∧((∀x:Fin 6 -> Bool,f x=target x)∧(∀x:Fin 6 -> Bool,witness.eval (List.ofFn x)=target x))))))))):= by
 refine ⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,⟨?_,?_⟩⟩⟩⟩⟩⟩⟩⟩⟩
 all_goals decide +kernel
abbrev gc1p0D:=kall.1.2.2.1.1.2.2.1
abbrev gc1p1D:=kall.1.2.2.1.1.2.2.2
abbrev gc1p2D:=kall.1.2.2.1.2.1.1.1
abbrev gc1p3D:=kall.1.2.2.1.2.1.1.2
abbrev gc1p4D:=kall.1.2.2.1.2.1.2.1
abbrev gc1p5D:=kall.1.2.2.1.2.1.2.2
abbrev gc1p6D:=kall.1.2.2.1.2.2.1.1
abbrev gc1p7D:=kall.1.2.2.1.2.2.1.2
abbrev gc1p8D:=kall.1.2.2.1.2.2.2.1
abbrev gc1p9D:=kall.1.2.2.1.2.2.2.2.1
abbrev gc1p10D:=kall.1.2.2.1.2.2.2.2.2
abbrev gc10p0:=kall.1.2.2.2.1.1.1.1
abbrev gc11p0:=kall.1.2.2.2.1.1.1.2
abbrev gc12p0:=kall.1.2.2.2.1.1.2.1
abbrev gc13p0:=kall.1.2.2.2.1.1.2.2
abbrev gc2p0D:=kall.2.1.1.1.2.1.1.2
abbrev gc2p1D:=kall.2.1.1.1.2.1.2.1
abbrev gc2p2D:=kall.2.1.1.1.2.1.2.2
abbrev gc2p3D:=kall.2.1.1.1.2.2.1.1
abbrev gc2p4D:=kall.2.1.1.1.2.2.1.2
abbrev gc2p5D:=kall.2.1.1.1.2.2.2.1
abbrev gc2p6D:=kall.2.1.1.1.2.2.2.2
abbrev fl0p0:=kall.2.1.1.2.1.1.1.1
abbrev fl0p1:=kall.2.1.1.2.1.1.1.2
abbrev fl0p2:=kall.2.1.1.2.1.1.2.1
abbrev fl0p3:=kall.2.1.1.2.1.1.2.2
abbrev fl0p4:=kall.2.1.1.2.1.2.1.1
abbrev gc3p0D:=kall.2.1.1.2.1.2.1.2
abbrev gc3p1:=kall.2.1.1.2.1.2.2.1
abbrev s1f1p0Ts:=kall.2.1.1.2.1.2.2.2
abbrev s1f1p1Ts:=kall.2.1.1.2.2.1.1.1
abbrev s1f2p0Ts:=kall.2.1.1.2.2.1.1.2
abbrev s1f2p1Ts:=kall.2.1.1.2.2.1.2.1
abbrev s1f2p2Ts:=kall.2.1.1.2.2.1.2.2
abbrev s1f2p3Ts:=kall.2.1.1.2.2.2.1.1
abbrev s1f3p0Ts:=kall.2.1.1.2.2.2.1.2
abbrev s1f3p1Ts:=kall.2.1.1.2.2.2.2.1
abbrev s2f1p0Ts:=kall.2.1.1.2.2.2.2.2.1
abbrev s2f1p1Ts:=kall.2.1.1.2.2.2.2.2.2
abbrev s2f2p0Ts:=kall.2.1.2.1.1.1.1.1
abbrev s2f2p1Ts:=kall.2.1.2.1.1.1.1.2
abbrev s2f2p2Ts:=kall.2.1.2.1.1.1.2.1
abbrev s2f2p3Ts:=kall.2.1.2.1.1.1.2.2
abbrev s2f3p0Ts:=kall.2.1.2.1.1.2.1.1
abbrev s2f3p1Ts:=kall.2.1.2.1.1.2.1.2
abbrev u213p0IB:=kall.2.1.2.1.1.2.2.1
abbrev u213p0IP:=kall.2.1.2.1.1.2.2.2
abbrev u213p0Ts:=kall.2.1.2.1.2.1.1.1
abbrev u212p0IB:=kall.2.1.2.1.2.1.1.2
abbrev u212p0IP:=kall.2.1.2.1.2.1.2.1
abbrev u212p0Ts:=kall.2.1.2.1.2.1.2.2
abbrev u211p0IB:=kall.2.1.2.1.2.2.1.1
abbrev u211p0IP:=kall.2.1.2.1.2.2.1.2
abbrev u211p0Ts:=kall.2.1.2.1.2.2.2.1
abbrev u221p0IB:=kall.2.1.2.1.2.2.2.2.1
abbrev u221p0IP:=kall.2.1.2.1.2.2.2.2.2
abbrev u221p0Ts:=kall.2.1.2.2.1.1.1.1
abbrev s3f1p0Ts:=kall.2.1.2.2.1.1.1.2
abbrev s3f1p1Ts:=kall.2.1.2.2.1.1.2.1
abbrev s3f2p0Ts:=kall.2.1.2.2.1.1.2.2
abbrev s3f2p1Ts:=kall.2.1.2.2.1.2.1.1
abbrev s3f2p2Ts:=kall.2.1.2.2.1.2.1.2
abbrev s3f2p3Ts:=kall.2.1.2.2.1.2.2.1
abbrev s3f3p0Ts:=kall.2.1.2.2.1.2.2.2
abbrev s3f3p1Ts:=kall.2.1.2.2.2.1.1.1
abbrev u313p0IB:=kall.2.1.2.2.2.1.1.2
abbrev u313p0IP:=kall.2.1.2.2.2.1.2.1
abbrev u313p0Ts:=kall.2.1.2.2.2.1.2.2
abbrev u312p0IB:=kall.2.1.2.2.2.2.1.1
abbrev u312p0IP:=kall.2.1.2.2.2.2.1.2
abbrev u312p0Ts:=kall.2.1.2.2.2.2.2.1
abbrev u311p0IB:=kall.2.1.2.2.2.2.2.2.1
abbrev u311p0IP:=kall.2.1.2.2.2.2.2.2.2
abbrev u311p0Ts:=kall.2.2.1.1.1.1.1.1
abbrev u323p0IB:=kall.2.2.1.1.1.1.1.2
abbrev u323p0IP:=kall.2.2.1.1.1.1.2.1
abbrev u323p0Ts:=kall.2.2.1.1.1.1.2.2
abbrev u322p0IB:=kall.2.2.1.1.1.2.1.1
abbrev u322p0IP:=kall.2.2.1.1.1.2.1.2
abbrev u322p0Ts:=kall.2.2.1.1.1.2.2.1
abbrev u321p0IB:=kall.2.2.1.1.1.2.2.2
abbrev u321p0IP:=kall.2.2.1.1.2.1.1.1
abbrev u321p0Ts:=kall.2.2.1.1.2.1.1.2
abbrev u332p0IB:=kall.2.2.1.1.2.1.2.1
abbrev u332p0IP:=kall.2.2.1.1.2.1.2.2
abbrev u332p0Ts:=kall.2.2.1.1.2.2.1.1
abbrev u331p0IB:=kall.2.2.1.1.2.2.1.2
abbrev u331p0IP:=kall.2.2.1.1.2.2.2.1
abbrev u331p0Ts:=kall.2.2.1.1.2.2.2.2.1
abbrev f0P0Ok:=kall.2.2.1.1.2.2.2.2.2
abbrev fl1p0:=kall.2.2.1.2.1.1.1.1
abbrev fl1cov:=kall.2.2.1.2.1.1.1.2
abbrev fl2p0:=kall.2.2.1.2.1.1.2.1
abbrev fl2cov:=kall.2.2.1.2.1.1.2.2
abbrev fl3p0:=kall.2.2.1.2.1.2.1.1
abbrev fl3cov:=kall.2.2.1.2.1.2.1.2
abbrev segX_ok:=kall.2.2.1.2.1.2.2.1
abbrev segY_ok:=kall.2.2.1.2.1.2.2.2
abbrev HX_eq:=kall.2.2.1.2.2.1.1.1
abbrev HY_eq:=kall.2.2.1.2.2.1.1.2
abbrev AA_TG:=kall.2.2.1.2.2.1.2.1
abbrev TG_lt:=kall.2.2.1.2.2.1.2.2
abbrev AA_lt:=kall.2.2.1.2.2.2.1.1
abbrev raw_good:=kall.2.2.1.2.2.2.1.2
abbrev ffull:=kall.2.2.1.2.2.2.2.1
abbrev f1p0Ts:=kall.2.2.1.2.2.2.2.2.1
abbrev f1p1Ts:=kall.2.2.1.2.2.2.2.2.2
abbrev f2p0Ts:=kall.2.2.2.1.1.1.1.1
abbrev f2p1Ts:=kall.2.2.2.1.1.1.1.2
abbrev f2p2Ts:=kall.2.2.2.1.1.1.2.1
abbrev f2p3Ts:=kall.2.2.2.1.1.1.2.2
abbrev f3p0Ts:=kall.2.2.2.1.1.2.1.1
abbrev f3p1Ts:=kall.2.2.2.1.1.2.1.2
abbrev fl0cov:=kall.2.2.2.1.1.2.2.1
abbrev fHP0Ok:=kall.2.2.2.1.1.2.2.2
abbrev flHiCov:=kall.2.2.2.1.2.1.1.1
abbrev gm1covers:=kall.2.2.2.1.2.1.1.2
abbrev gm2covers:=kall.2.2.2.1.2.1.2.1
abbrev gm3covers:=kall.2.2.2.1.2.2.2.1
abbrev gc4p0:=kall.2.2.2.1.2.2.2.2.1
abbrev gm4covers:=kall.2.2.2.1.2.2.2.2.2
abbrev gc5p0:=kall.2.2.2.2.1.1.1.1
abbrev gm5covers:=kall.2.2.2.2.1.1.1.2
abbrev gc6p0:=kall.2.2.2.2.1.1.2.1
abbrev gm6covers:=kall.2.2.2.2.1.1.2.2
abbrev gc7p0:=kall.2.2.2.2.1.2.1.1
abbrev gm7covers:=kall.2.2.2.2.1.2.1.2
abbrev gc8p0:=kall.2.2.2.2.1.2.2.1
abbrev gm8covers:=kall.2.2.2.2.1.2.2.2
abbrev gc9p0:=kall.2.2.2.2.2.1.1.1
abbrev gm9covers:=kall.2.2.2.2.2.1.1.2
abbrev gm10covers:=kall.2.2.2.2.2.1.2.1
abbrev gm11covers:=kall.2.2.2.2.2.1.2.2
abbrev gm12covers:=kall.2.2.2.2.2.2.1.1
abbrev gm13covers:=kall.2.2.2.2.2.2.1.2
abbrev EF_ok:=kall.2.2.2.2.2.2.2.1
abbrev f_target:=kall.2.2.2.2.2.2.2.2.1
abbrev witness_eval:=kall.2.2.2.2.2.2.2.2.2
namespace BS
abbrev M0:=kall.1.1.1.1.1.1.1.1
abbrev M1:=kall.1.1.1.1.1.1.1.2
abbrev M2:=kall.1.1.1.1.1.1.2.1
abbrev M3:=kall.1.1.1.1.1.1.2.2
abbrev M4:=kall.1.1.1.1.1.2.1.1
abbrev M5:=kall.1.1.1.1.1.2.1.2
abbrev M6:=kall.1.1.1.1.1.2.2.1
abbrev M7:=kall.1.1.1.1.1.2.2.2
abbrev M8:=kall.1.1.1.1.2.1.1.1
abbrev M9:=kall.1.1.1.1.2.1.1.2
abbrev M10:=kall.1.1.1.1.2.1.2.1
abbrev M11:=kall.1.1.1.1.2.1.2.2
abbrev M12:=kall.1.1.1.1.2.2.1.1
abbrev M13:=kall.1.1.1.1.2.2.1.2
abbrev M14:=kall.1.1.1.1.2.2.2.1
abbrev M15:=kall.1.1.1.1.2.2.2.2
abbrev M16:=kall.1.1.1.2.1.1.1.1
abbrev M17D:=kall.1.1.1.2.1.1.1.2
abbrev M18:=kall.1.1.1.2.1.1.2.1
abbrev M19:=kall.1.1.1.2.1.1.2.2
abbrev M20:=kall.1.1.1.2.1.2.1.1
abbrev M21:=kall.1.1.1.2.1.2.1.2
abbrev M22:=kall.1.1.1.2.1.2.2.1
abbrev M23:=kall.1.1.1.2.1.2.2.2
abbrev M24:=kall.1.1.1.2.2.1.1.1
abbrev M25:=kall.1.1.1.2.2.1.1.2
abbrev M26:=kall.1.1.1.2.2.1.2.1
abbrev M27:=kall.1.1.1.2.2.1.2.2
abbrev M28:=kall.1.1.1.2.2.2.1.1
abbrev M29:=kall.1.1.1.2.2.2.1.2
abbrev M30:=kall.1.1.1.2.2.2.2.1
abbrev M31D:=kall.1.1.1.2.2.2.2.2.1
abbrev M32:=kall.1.1.1.2.2.2.2.2.2
abbrev M33:=kall.1.1.2.1.1.1.1.1
abbrev M34:=kall.1.1.2.1.1.1.1.2
abbrev M35:=kall.1.1.2.1.1.1.2.1
abbrev M36:=kall.1.1.2.1.1.1.2.2
abbrev M37D:=kall.1.1.2.1.1.2.1.1
abbrev M38:=kall.1.1.2.1.1.2.1.2
abbrev M39:=kall.1.1.2.1.1.2.2.1
abbrev M40D:=kall.1.1.2.1.1.2.2.2
abbrev M41:=kall.1.1.2.1.2.1.1.1
abbrev M42:=kall.1.1.2.1.2.1.1.2
abbrev M43:=kall.1.1.2.1.2.1.2.1
abbrev M44:=kall.1.1.2.1.2.1.2.2
abbrev M45:=kall.1.1.2.1.2.2.1.1
abbrev M46:=kall.1.1.2.1.2.2.1.2
abbrev M47D:=kall.1.1.2.1.2.2.2.1
abbrev M48:=kall.1.1.2.1.2.2.2.2.1
abbrev M49:=kall.1.1.2.1.2.2.2.2.2
abbrev M50:=kall.1.1.2.2.1.1.1.1
abbrev M51:=kall.1.1.2.2.1.1.1.2
abbrev M52:=kall.1.1.2.2.1.1.2.1
abbrev M53:=kall.1.1.2.2.1.1.2.2
abbrev M54:=kall.1.1.2.2.1.2.1.1
abbrev M55:=kall.1.1.2.2.1.2.1.2
abbrev M56D:=kall.1.1.2.2.1.2.2.1
abbrev M57:=kall.1.1.2.2.1.2.2.2
abbrev M58:=kall.1.1.2.2.2.1.1.1
abbrev M59:=kall.1.1.2.2.2.1.1.2
abbrev M60:=kall.1.1.2.2.2.1.2.1
abbrev M61:=kall.1.1.2.2.2.1.2.2
abbrev M62:=kall.1.1.2.2.2.2.1.1
abbrev M63:=kall.1.1.2.2.2.2.1.2
abbrev M64:=kall.1.1.2.2.2.2.2.1
abbrev M65:=kall.1.1.2.2.2.2.2.2.1
abbrev M66:=kall.1.1.2.2.2.2.2.2.2
abbrev M67:=kall.1.2.1.1.1.1.1.1
abbrev M68:=kall.1.2.1.1.1.1.1.2
abbrev M69:=kall.1.2.1.1.1.1.2.1
abbrev M70D:=kall.1.2.1.1.1.1.2.2
abbrev M71:=kall.1.2.1.1.1.2.1.1
abbrev M72D:=kall.1.2.1.1.1.2.1.2
abbrev M73:=kall.1.2.1.1.1.2.2.1
abbrev M74:=kall.1.2.1.1.1.2.2.2
abbrev M75:=kall.1.2.1.1.2.1.1.1
abbrev M76:=kall.1.2.1.1.2.1.1.2
abbrev M77:=kall.1.2.1.1.2.1.2.1
abbrev M78D:=kall.1.2.1.1.2.1.2.2
abbrev M79:=kall.1.2.1.1.2.2.1.1
abbrev M80D:=kall.1.2.1.1.2.2.1.2
abbrev M81:=kall.1.2.1.1.2.2.2.1
abbrev M82:=kall.1.2.1.1.2.2.2.2.1
abbrev M83:=kall.1.2.1.1.2.2.2.2.2
abbrev M84D:=kall.1.2.1.2.1.1.1.1
abbrev M85:=kall.1.2.1.2.1.1.1.2
abbrev M86:=kall.1.2.1.2.1.1.2.1
abbrev M87:=kall.1.2.1.2.1.1.2.2
abbrev M88:=kall.1.2.1.2.1.2.1.1
abbrev M89:=kall.1.2.1.2.1.2.1.2
abbrev M90:=kall.1.2.1.2.1.2.2.1
abbrev M91:=kall.1.2.1.2.1.2.2.2
abbrev M92:=kall.1.2.1.2.2.1.1.1
abbrev M93:=kall.1.2.1.2.2.1.1.2
abbrev M94:=kall.1.2.1.2.2.1.2.1
abbrev M95:=kall.1.2.1.2.2.1.2.2
abbrev M96:=kall.1.2.1.2.2.2.1.1
abbrev M97:=kall.1.2.1.2.2.2.1.2
abbrev M98:=kall.1.2.1.2.2.2.2.1
abbrev M99:=kall.1.2.1.2.2.2.2.2.1
abbrev M100:=kall.1.2.1.2.2.2.2.2.2
abbrev M101:=kall.1.2.2.1.1.1.1.1
abbrev M102:=kall.1.2.2.1.1.1.1.2
abbrev M103:=kall.1.2.2.1.1.1.2.1
abbrev M104:=kall.1.2.2.1.1.1.2.2
abbrev M105:=kall.1.2.2.1.1.2.1.1
abbrev M106:=kall.1.2.2.1.1.2.1.2
abbrev O0:=kall.1.2.2.2.1.2.1.1
abbrev O1:=kall.1.2.2.2.1.2.1.2
abbrev O2:=kall.1.2.2.2.1.2.2.1
abbrev O3:=kall.1.2.2.2.1.2.2.2
abbrev O4:=kall.1.2.2.2.2.1.1.1
abbrev O5:=kall.1.2.2.2.2.1.1.2
abbrev O6D:=kall.1.2.2.2.2.1.2.1
abbrev O7:=kall.1.2.2.2.2.1.2.2
abbrev O8D:=kall.1.2.2.2.2.2.1.1
abbrev O9:=kall.1.2.2.2.2.2.1.2
abbrev O10:=kall.1.2.2.2.2.2.2.1
abbrev O11D:=kall.1.2.2.2.2.2.2.2.1
abbrev O12:=kall.1.2.2.2.2.2.2.2.2
abbrev O13D:=kall.2.1.1.1.1.1.1.1
abbrev O14:=kall.2.1.1.1.1.1.1.2
abbrev O15:=kall.2.1.1.1.1.1.2.1
abbrev O16:=kall.2.1.1.1.1.1.2.2
abbrev O17D:=kall.2.1.1.1.1.2.1.1
abbrev O18:=kall.2.1.1.1.1.2.1.2
abbrev O19:=kall.2.1.1.1.1.2.2.1
abbrev O20:=kall.2.1.1.1.1.2.2.2
abbrev O21:=kall.2.1.1.1.2.1.1.1
abbrev I0:=kall.2.2.2.1.2.1.2.2
abbrev I1:=kall.2.2.2.1.2.2.1.1
abbrev I2:=kall.2.2.2.1.2.2.1.2
end BS
end
variable {R : ℕ -> ℕ}
lemma opC (d:Bool) (a b:ℕ):op d a b=op d b a:= by
 cases d<;>simp [op,Nat.and_comm,Nat.or_comm]
lemma opB (d:Bool) (a b i:ℕ):(op d a b).testBit i =
 bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:= by
 cases d<;>simp [op]
lemma op_self (d:Bool) (a:ℕ):op d a a=a:= by cases d<;>simp [op]
lemma Al.symm {d:Bool} {a b:ℕ} (h:Al R d a b):Al R d b a:= by unfold Al at *;rwa [Nat.and_comm]
lemma al0 (d:Bool) (a b:ℕ):Al Z0 d a b:= by simp [Al,Z0]
lemma Sol.mono {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) :
 ∀{q':ℕ} {S':Set ℕ},q≤q' -> S⊆S' -> Sol R m T q' S':= by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>
  intro q' S' hq hs
  obtain ⟨r,rfl⟩:∃r,q'=r+1:=⟨q'-1,by omega⟩
  exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
 | bi h1 h2 ha _ ih =>
  intro q' S' hq hs
  obtain ⟨r,rfl⟩:∃r,q'=r+1:=⟨q'-1,by omega⟩
  exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R':ℕ -> ℕ} {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) (hR:∀d a b,Al R d a b -> Al R' d a b):Sol R' m T q S:= by
 induction h with
 | done h=>exact .done h
 | un h _ ih=>exact .un h ih
 | bi h1 h2 ha _ ih=>exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S):Sol Z0 m T q S:=h.rel λ d a b _=>al0 d a b
lemma Stp.widen {m T q u S} (h:Stp m T q u S) :
 ∀{S'},S⊆S' -> Stp m T q u S':= by
 induction h with
 | done h=>intro _ hs;exact .done (hs h)
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (Set.insert_subset_insert hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))
lemma Stp.sol {m T q u S} (h:Stp m T q u S):Sol Z0 m T q S:= by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (al0 _ _ _) ih
def NSh (m T k t:ℕ) (S:Set ℕ):Prop :=
 ∀q u,u≤t -> q < k -> q+t≤k+u -> ¬ Stp m T q u S
lemma NSh.of_sol {m T k t:ℕ} {S:Set ℕ} (h:∀q < k,¬ Sol Z0 m T q S):NSh m T k t S :=
 λ q _ _ hq _ hs=>h q hq hs.sol
lemma NSh.mono {m T k t:ℕ} {S S':Set ℕ} (h:NSh m T k t S') (hs:S⊆S'):NSh m T k t S :=
 λ q u hu hq hqt st=>h q u hu hq hqt (st.widen hs)
lemma Live.sol {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):Sol Z0 m T k (S:Set ℕ):= by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>
  refine .un (a:=a) (by simp) (ih.mono le_rfl ?_)
  intro x hx;simp at hx ⊢;exact hx.imp_right Or.inr
 | @bi k t d a b U _ _ _ ih =>
  refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
  intro x hx;simp at hx ⊢;exact hx.imp_right λ h=>Or.inr (Or.inr h)
lemma Live.steps {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):Stp m T k t (S:Set ℕ):= by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>
  refine .un (a:=a) (by simp) (ih.widen ?_)
  intro x hx;simp at hx ⊢;exact hx.imp_right Or.inr
 | @bi k t d a b U _ _ _ ih =>
  refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (ih.widen ?_)
  intro x hx;simp at hx ⊢;exact hx.imp_right λ h=>Or.inr (Or.inr h)
lemma Sol.live {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) :
 ∃k≤q,∃t,∃S0:Finset ℕ,(S0:Set ℕ)⊆S∧Live R m T k t S0:= by
 induction h with
 | @done q S h=>exact ⟨0,by omega,0,{T},by simpa using h,.stop⟩
 | @un q S a ha _ ih =>
  obtain ⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  . refine ⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    . exact ha
    . exact (hs h1).resolve_left h2
  . exact ⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e▸hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain ⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  . by_cases hab:a=b
    . subst hab;rw [op_self] at hs
      exact ⟨k,by omega,t,S1,λ x hx=>(hs hx).elim (λ e=>e▸ha) id,hl⟩
    refine ⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi hab hal (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    . exact ha
    . exact hb
    . exact (hs h1).resolve_left h2
  . exact ⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e▸hx)),hl⟩
lemma C_mono {m:ℕ} {S S':Set ℕ} (h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma sC (m:ℕ) (S:Set ℕ):S⊆C m S:=Set.subset_union_left
lemma Un.live {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S') :
 Live R m T (k+1) (t+1) S:= by obtain ⟨U,rfl,rfl⟩:=h;exact .un hl
lemma Bi.live {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S') :
 Live R m T (k+1) t S:= by obtain ⟨hab,U,rfl,rfl,hal⟩:=h;exact .bi hab hal hl
lemma Bi.symm {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S'):Bi R d b a S S':= by
 obtain ⟨hab,U,rfl,rfl,hal⟩:=h
 exact ⟨hab.symm,U,Finset.insert_comm _ _ _,by rw [opC],hal.symm⟩
lemma Un.sub {m a:ℕ} {S S':Finset ℕ} (h:Un m a S S'):a∈S∧S'⊆insert (a^^^m) S:= by
 obtain ⟨U,rfl,rfl⟩:=h
 exact ⟨by simp,Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') :
 a∈S∧b∈S∧S'⊆insert (op d a b) S:= by
 obtain ⟨_,U,rfl,rfl,_⟩:=h
 refine ⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩
 intro x hx;simp [hx]
def Min (R:ℕ -> ℕ) (m T k t:ℕ) (S:Finset ℕ):Prop:=Live R m T k t S∧NSh m T k t (C m S)
lemma Un.steps {m T a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Stp m T q u (C m S')) :
 Stp m T (q+1) (u+1) (C m S):= by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (a:=a) (sC _ _ (by simpa using ha)) (hs.widen ?_)
 intro x hx
 rcases hx with hx|hx
 . have:=hsub hx;simp at this
   rcases this with rfl|h'
   . exact Or.inl rfl
   . exact Or.inr (Or.inl h')
 . exact Or.inr (Or.inr hx)
lemma Bi.steps {m T a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Stp m T q u (C m S')) :
 Stp m T (q+1) u (C m S):= by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (a:=a) (b:=b) (sC _ _ (by simpa using ha)) (sC _ _ (by simpa using hb)) (hs.widen ?_)
 intro x hx
 rcases hx with hx|hx
 . have:=hsub hx;simp at this
   rcases this with rfl|h'
   . exact Or.inl rfl
   . exact Or.inr (Or.inl h')
 . exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S')
 (hm:NSh m T (k+1) (t+1) (C m S)):Min R m T k t S' :=
 ⟨hl,λ q u hu hq hqt hs=>hm (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S')
 (hm:NSh m T (k+1) t (C m S)):Min R m T k t S' :=
 ⟨hl,λ q u hu hq hqt hs=>hm (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S')
 (hm:NSh m T (k+1) (t+1) (C m S)):a^^^m∉C m S:= by
 intro hg
 apply hm k t (by omega) (by omega) (by omega)
 refine hl.steps.widen λ x hx=>?_
 have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 . exact hg
 . exact Or.inl h'
lemma Bi.fresh {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S')
 (hm:NSh m T (k+1) t (C m S)):op d a b∉C m S:= by
 intro hg
 apply hm k t le_rfl (by omega) (by omega)
 refine hl.steps.widen λ x hx=>?_
 have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 . exact hg
 . exact Or.inl h'
lemma Min.size {m T:ℕ}:∀{k t:ℕ} {S:Finset ℕ},Min R m T k t S -> S.card+t≤k+1∧t≤k:= by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have ih:=ih (hu.min hl hm).2
  have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:=Finset.card_insert_le a U
  rw [Finset.card_insert_of_notMem hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have ih:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:=Finset.card_insert_le a (insert b U)
  have h2:=Finset.card_insert_le b U
  rw [Finset.card_insert_of_notMem hf] at ih;omega
def phi (a n:ℕ) (X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma phi_un {m a n c:ℕ} {X X':Finset ℕ} (h:Un m c X X') (h1:c≠n) (h2:c^^^m≠n) :
 Un m c (phi a n X) (phi a n X'):= by
 obtain ⟨U,rfl,rfl⟩:=h
 refine ⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp [phi]<;>grind
lemma phi_bi {a n b c:ℕ} {d:Bool} {X X':Finset ℕ} (h:Bi R d b c X X') (h1:b≠n) (h2:c≠n)
 (h3:op d b c≠n):Bi R d b c (phi a n X) (phi a n X'):= by
 obtain ⟨hab,U,rfl,rfl,hal⟩:=h
 refine ⟨hab,insert a (U.erase n),?_,?_,hal⟩<;>ext x<;>simp [phi]<;>grind
lemma phi_back {m a:ℕ} {X:Finset ℕ} (h:a^^^m∈X):Un m a (phi a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw [Finset.insert_erase h]⟩
lemma phi_start {m a:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hn:a^^^m∉S):phi a (a^^^m) S'=S:= by
 obtain ⟨U,rfl,rfl⟩:=h
 simp at hn
 simp [phi,hn.2]
lemma un_keep {m c n:ℕ} {X X':Finset ℕ} (h:Un m c X X') (hn:n∈X) (h1:c≠n):n∈X':= by
 obtain ⟨U,rfl,rfl⟩:=h
 simp at hn ⊢;exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n:ℕ} {d:Bool} {X X':Finset ℕ} (h:Bi R d b c X X') (hn:n∈X) (h1:b≠n)
 (h2:c≠n):n∈X':= by
 obtain ⟨_,U,rfl,rfl,_⟩:=h
 simp at hn ⊢;rcases hn with h|h|h
 . exact absurd h.symm h1
 . exact absurd h.symm h2
 . exact Or.inr h
lemma fMv {m T:ℕ}:∀(k t:ℕ) (S:Finset ℕ),Min R m T k t S -> 2≤S.card →
 (∃k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨
 (∃k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨
 (∃k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧
  Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3):= by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc
 obtain ⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact Or.inl ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have hf:=hu.fresh hl hm
  have hn:a^^^m∉insert a U:=λ h=>hf (sC _ _ (by simpa using h))
  have hmin:=hu.min hl hm
  have hxx:∀c:ℕ,c^^^m^^^m=c:=λ c=>by simp
  have hc':2≤(insert (a^^^m) U).card:= by
   have h1:=Finset.card_insert_le a U
   rw [Finset.card_insert_of_notMem (λ h=>hn (by simp [h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have hnS1:a^^^m∈S1:= by rw [← hS1];simp
  have hst:=phi_start hu hn
  have dbl:∀{c k2 t2 S2},Un m c S1 S2 -> Live R m T k2 t2 S2 -> k=k2+1 -> t=t2+1 -> c≠a^^^m∧c^^^m≠a^^^m:= by
   intro c k2 t2 S2 h2 hl2 hk ht'
   constructor
   . rintro rfl
     have hsub:=h2.sub.2
     rw [hxx] at hsub
     apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega)
     refine .un (a:=a) (sC _ _ (by simp)) (hl2.steps.widen λ x hx=>?_)
     have h3:=hsub hx
     have h4:x∈insert a (insert (a^^^m) U):= by rw [hS1];exact h3
     simp at h4
     rcases h4 with rfl|rfl|h4
     . exact Or.inr (sC _ _ (by simp))
     . exact Or.inl rfl
     . exact Or.inr (sC _ _ (by simp [h4]))
   . intro e
     exact h2.fresh hl2 (by rw [← hk,← ht'];exact hmin.2) (sC _ _ (by rw [e];simpa using hnS1))
  rcases ih k (by omega) t S1 hmin hc' with
   ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
   ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  . by_cases hx:x=a^^^m
    . subst hx;exact Or.inr (Or.inl ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy:y=a^^^m
    . subst hy;exact Or.inr (Or.inl ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg:op d x y≠a^^^m:=λ e=>hb.fresh hl2 hmin.2 (sC _ _ (by rw [e];simpa using hnS1))
    refine Or.inl ⟨k0+1,d,x,y,phi a (a^^^m) S2,rfl,?_,?_⟩
    . rw [← hst];exact phi_bi hb hx hy hg
    . exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
  . have hb1:=hb.live hl2
    obtain ⟨n1,n2⟩:=dbl h1 hb1 rfl rfl
    have hm2:=h1.min hb1 hmin.2
    by_cases hy:y=a^^^m
    . subst hy
      exact Or.inr (Or.inr ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have hk2:=un_keep h1 hnS1 n1
    have hg:op d (c^^^m) y≠a^^^m:=λ e=>hb.fresh hl2 hm2.2 (sC _ _ (by rw [e];simpa using hk2))
    refine Or.inr (Or.inl ⟨k0+1,t0+1,c,d,y,phi a (a^^^m) S2,phi a (a^^^m) S3,rfl,rfl,?_,phi_bi hb n2 hy hg,?_⟩)
    . rw [← hst];exact phi_un h1 n1 n2
    . exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
  . have hb1:=hb.live hl2
    have hb2:=h2.live hb1
    obtain ⟨n1,n2⟩:=dbl h1 hb2 rfl rfl
    have hm2:=h1.min hb2 hmin.2
    have hk2:=un_keep h1 hnS1 n1
    have hm3:=h2.min hb1 hm2.2
    have n3:c'≠a^^^m:= by
     rintro rfl
     have hsub:=h2.sub.2
     rw [hxx] at hsub
     obtain ⟨hcS,hsub1⟩:=h1.sub
     have hcS':c∈insert a U:= by
      have:c∈insert (a^^^m) U:= by rw [hS1];exact hcS
      simp at this ⊢;exact Or.inr (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega)
     refine .un (a:=a) (sC _ _ (by simp)) (.un (a:=c) (Or.inr (sC _ _ (by simpa using hcS'))) (hb1.steps.widen λ x hx=>?_))
     have h3:x=a∨x=c^^^m∨x∈S1:= by
      have:=hsub hx;simp at this
      rcases this with h|h
      . exact Or.inl h
      . have:=hsub1 h;simp at this;exact Or.inr this
     rcases h3 with rfl|rfl|h3
     . exact Or.inr (Or.inr (sC _ _ (by simp)))
     . exact Or.inl rfl
     . rw [← hS1] at h3;simp at h3
       rcases h3 with rfl|h3
       . exact Or.inr (Or.inl rfl)
       . exact Or.inr (Or.inr (sC _ _ (by simp [h3])))
    have n4:c'^^^m≠a^^^m:=λ e=>h2.fresh hb1 hm2.2 (sC _ _ (by rw [e];simpa using hk2))
    have hk3:=un_keep h2 hk2 n3
    have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=λ e=>hb.fresh hl2 hm3.2 (sC _ _ (by rw [e];simpa using hk3))
    refine Or.inr (Or.inr ⟨k0+1,t0+1,c,c',d,phi a (a^^^m) S2,phi a (a^^^m) S3,phi a (a^^^m) S4,rfl,rfl,?_,hne,
     phi_un h2 n3 n4,phi_bi hb n2 n4 hg,?_⟩)
    . rw [← hst];exact phi_un h1 n1 n2
    . exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d:Bool) (a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):= by
 apply Nat.eq_of_testBit_eq;intro i
 cases d<;>simp [opB]<;>grind
lemma and_neg {m n:ℕ} (hn:n&&&m=n) (a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:= by
 apply Nat.eq_of_testBit_eq;intro i
 have:=congrArg (λ x=>x.testBit i) hn
 simp at this ⊢
 grind
abbrev Cst (n x:ℕ):Prop:=x&&&n=0∨x&&&n=n
lemma Im_mem {n x:ℕ} {S:Finset ℕ} (h:x∈S):x&&&n∈C n (Im n S):=Or.inl ⟨x,by simpa using h,rfl⟩
lemma Cst_mem {n x:ℕ} {S:Set ℕ} (h:Cst n x):x&&&n∈C n S:= by
 rcases h with h|h<;>simp [C,h]
lemma Cst_neg {m n a:ℕ} (hn:n&&&m=n):Cst n (a^^^m)↔Cst n a:= by
 unfold Cst;rw [and_neg hn]
 constructor
 . rintro (h|h)
   . right;have:=congrArg (·^^^n) h;simpa using this
   . left;have:=congrArg (·^^^n) h;simpa using this
 . rintro (h|h)<;>simp [h]
lemma op_cst {n a b:ℕ} (d:Bool) (ha:Cst n a) :
 op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:= by
 rw [and_op]
 rcases ha with h|h<;>rw [h]<;>cases d
 . left;simp [op]
 . right;right;simp [op]
 . right;right;apply Nat.eq_of_testBit_eq;intro i;simp [op]
 . right;left;apply Nat.eq_of_testBit_eq;intro i;simp [op]
lemma op_cst2 {n a b:ℕ} (d:Bool) (ha:Cst n a) (hb:Cst n b):Cst n (op d a b):= by
 rcases op_cst (b:=b) d ha with h|h|h
 . exact Or.inl h
 . exact Or.inr h
 . unfold Cst at hb ⊢;rw [h];exact hb
lemma op_cst_mem {n a b:ℕ} {S:Finset ℕ} (d:Bool) (h:Cst n a∨Cst n b) (ha:a∈S) (hb:b∈S) :
 op d a b&&&n∈C n (Im n S):= by
 rcases h with h|h
 . rcases op_cst (b:=b) d h with e|e|e<;>rw [e]
   . simp [C]
   . simp [C]
   . exact Im_mem hb
 . rw [opC]
   rcases op_cst (b:=a) d h with e|e|e<;>rw [e]
   . simp [C]
   . simp [C]
   . exact Im_mem ha
lemma CIs {n g:ℕ} {S S':Finset ℕ} {Q:Set ℕ} (h:S'⊆insert g S) (hg:g&&&n∈Q)
 (hQ:C n (Im n S)⊆Q):C n (Im n S')⊆Q:= by
 rintro x (⟨y,hy,rfl⟩|hx)
 . have:=h hy;simp at this
   rcases this with rfl|h'
   . exact hg
   . exact hQ (Im_mem h')
 . exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n&&&m=n)
include hn
lemma Un.im {a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))) :
 Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):= by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (Im_mem ha) (hs.mono le_rfl (CIs hsub ?_ (Set.subset_insert _ _)))
 rw [and_neg hn];exact Or.inl rfl
omit hn in
lemma Bi.im {a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))) :
 Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):= by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (CIs hsub ?_ (Set.subset_insert _ _)))
 rw [and_op];exact Or.inl rfl
lemma Un.kill {a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hc:Cst n a) (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))) :
 Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (CIs h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hc:Cst n a∨Cst n b)
 (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))):Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (CIs h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0:T&&&n≠0) (hT1:T&&&n≠n) {k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S) :
 ∃q,q+(S.filter (Cst n)).card≤k∧Sol Z0 n (T&&&n) q (C n (Im n S)):= by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine ⟨0,?_,.done (Im_mem (by simp))⟩
  rw [Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx
  rintro (h|h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  obtain ⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (Cst n)).card≤((insert (a^^^m) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  by_cases hc:Cst n a
  . refine ⟨q,?_,hu.kill hn hc hs⟩
    rw [Finset.filter_insert,ite_eq_left hc]
    have:=Finset.card_insert_le a (U.filter (Cst n));omega
  . refine ⟨q+1,?_,hu.im hn hs⟩
    rw [Finset.filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  obtain ⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card≤((insert (op d a b) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  have ca:=Finset.card_insert_le a (U.filter (Cst n))
  have cb:=Finset.card_insert_le b (U.filter (Cst n))
  by_cases hca:Cst n a
  . refine ⟨q,?_,hu.kill (Or.inl hca) hs⟩
    rw [Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    . rw [ite_eq_left hcb]
      rw [Finset.filter_insert,ite_eq_left (op_cst2 d hca hcb),Finset.card_insert_of_notMem (by simp [hf])] at hq
      have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
    . rw [ite_eq_right hcb];omega
  . rw [Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    . refine ⟨q,?_,hu.kill (Or.inr hcb) hs⟩
      rw [ite_eq_left hcb];omega
    . refine ⟨q+1,?_,hu.im hs⟩
      rw [ite_eq_right hcb];omega
end proj
section countProjection
variable {m T n : ℕ} (hn : n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S')
 (hs:Stp n (T&&&n) q u (C n (Im n S'))):Stp n (T&&&n) (q+1) (u+1) (C n (Im n S)):= by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (Im_mem ha) (hs.widen (CIs hsub ?_ (Set.subset_insert _ _)))
 rw [and_neg hn];exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S')
 (hs:Stp n (T&&&n) q u (C n (Im n S'))):Stp n (T&&&n) (q+1) u (C n (Im n S)):= by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (Im_mem ha) (Im_mem hb) (hs.widen (CIs hsub ?_ (Set.subset_insert _ _)))
 rw [and_op];exact Or.inl rfl
lemma Un.stepKill {a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hc:Cst n a)
 (hs:Stp n (T&&&n) q u (C n (Im n S'))):Stp n (T&&&n) q u (C n (Im n S)) :=
 hs.widen (CIs h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hc:Cst n a∨Cst n b)
 (hs:Stp n (T&&&n) q u (C n (Im n S'))):Stp n (T&&&n) q u (C n (Im n S)) :=
 hs.widen (CIs h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.projectCount (hT0:T&&&n≠0) (hT1:T&&&n≠n) {k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S) :
 ∃q u,u≤t∧q+(S.filter (Cst n)).card+t≤k+u∧Stp n (T&&&n) q u (C n (Im n S)):= by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine ⟨0,0,le_rfl,?_,.done (Im_mem (by simp))⟩
  rw [Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx
  rintro (h|h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  obtain ⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2
  have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card≤((insert (a^^^m) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  by_cases hc:Cst n a
  . refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
    rw [Finset.filter_insert,ite_eq_left ((Cst_neg hn).2 hc),Finset.card_insert_of_notMem (by simp [hf])] at hq
    rw [Finset.filter_insert,ite_eq_left hc]
    have:=Finset.card_insert_le a (U.filter (Cst n));omega
  . refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
    rw [Finset.filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  obtain ⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card≤((insert (op d a b) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  have ca:=Finset.card_insert_le a (U.filter (Cst n))
  have cb:=Finset.card_insert_le b (U.filter (Cst n))
  by_cases hca:Cst n a
  . refine ⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
    rw [Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    . rw [ite_eq_left hcb]
      rw [Finset.filter_insert,ite_eq_left (op_cst2 d hca hcb),Finset.card_insert_of_notMem (by simp [hf])] at hq
      have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
    . rw [ite_eq_right hcb];omega
  . rw [Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    . refine ⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
      rw [ite_eq_left hcb];omega
    . refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
      rw [ite_eq_right hcb];omega
end countProjection
lemma Min.proper {m T k t:ℕ} (hT:T&&&m=T) (hT0:T≠0) (hT1:T≠m) {S:Finset ℕ} (hS:∀x∈S,x&&&m=x)
 (h:Min R m T k t S):0∉S∧m∉S:= by
 obtain ⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa [hT]) (by rwa [hT])
 have hi:Im m S=(S:Set ℕ):= by
  ext x;constructor
  . rintro ⟨y,hy,rfl⟩;have:=hS y hy;simp only;rw [this];exact hy
  . intro hx;exact ⟨x,hx,hS x hx⟩
 rw [hi,hT] at hs
 have key:∀x∈S,¬ Cst m x:= by
  intro x hx hc
  have:0 < (S.filter (Cst m)).card:=Finset.card_pos.2 ⟨x,by simp [hx,hc]⟩
  exact h.2 q u hu (by omega) (by omega) hs
 exact ⟨λ h0=>key 0 h0 (Or.inl (by simp)),λ h1=>key m h1 (Or.inr (by simp))⟩
def sepb (N:ℕ) (d:Bool) (w i:ℕ):Bool :=
 bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i=true) (m2 : m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):∃w∈S,sepb N (pos' t) w i=true:= by
 induction h with
 | stop=>exact ⟨T,by simp,by simp [sepb,pos',t1,t2]⟩
 | @un k t a U _ ih =>
  obtain ⟨w,hw,hs⟩:=ih
  have weak:sepb N true w i=true:= by
   revert hs;cases pos' t<;>simp [sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl|hw
  . refine ⟨a,by simp,?_⟩
    revert weak;simp [sepb,pos',m1,m2]
  . exact ⟨w,by simp [hw],by simpa [pos'] using weak⟩
 | @bi k t d a b U _ _ _ ih =>
  obtain ⟨w,hw,hs⟩:=ih
  simp at hw
  rcases hw with rfl|hw
  . by_cases ha:sepb N (pos' t) a i=true
    . exact ⟨a,by simp,ha⟩
    . refine ⟨b,by simp,?_⟩
      revert hs ha
      unfold sepb;simp only [opB]
      cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
  . exact ⟨w,by simp [hw],hs⟩
end cov
def Uq (N:ℕ) (e:Bool) (S:Finset ℕ) (a i:ℕ):Prop :=
 sepb N e a i=true∧∀c∈S,c≠a -> sepb N e c i=false
lemma sepb_weak {N w i:ℕ} (e:Bool) (h:sepb N e w i=true):sepb N true w i=true:= by
 revert h;cases e<;>simp [sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T : ℕ}
lemma bi_uq {a b k t c i:ℕ} {d e:Bool} {U:Finset ℕ} (he:e=true∨e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
 (ha:a∉U) (hb:b∉U) (hi:Lg N m T i)
 (hc:c∈insert a (insert b U)) (h:Uq N e (insert a (insert b U)) c i) :
 Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:= by
 obtain ⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
 have hs:sepb N e w i=true:= by
  rcases he with rfl|rfl
  . exact sepb_weak _ hs
  . exact hs
 by_cases hcc:c=a∨c=b
 . rw [ite_eq_left hcc]
   have hU:∀x∈U,sepb N e x i=false:= by
    intro x hx
    refine h.2 x (by simp [hx]) ?_
    rintro rfl
    rcases hcc with rfl|rfl;exacts [ha hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   . refine ⟨hs,λ x hx hne=>?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   . rw [hU w hw] at hs;simp at hs
 . rw [ite_eq_right hcc]
   push Not at hcc
   refine ⟨h.1,λ x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   . have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold sepb;simp only [opB]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
      cases b.testBit (N+i)<;>simp
   . exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i:ℕ} {U:Finset ℕ} (hi:Lg N m T i) (ha:a∉U)
 (hc:c∈insert a U) (h:Uq N true (insert a U) c i) :
 Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:= by
 have hn:sepb N true (a^^^m) i=sepb N true a i:= by simp [sepb,hi.1,hi.2.1]
 by_cases hcc:c=a
 . rw [ite_eq_left hcc];subst hcc
   refine ⟨by rw [hn];exact h.1,λ x hx hne=>?_⟩
   simp at hx
   exact h.2 x (by simp [hx.resolve_left hne]) (λ e=>ha (e▸hx.resolve_left hne))
 . rw [ite_eq_right hcc]
   refine ⟨h.1,λ x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   . rw [hn];exact h.2 a (by simp) (Ne.symm hcc)
   . exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c:ℕ} {U:Finset ℕ} (hc:c∈insert x (insert y U)) :
 (if c=x∨c=y then g else c)∈insert g U:= by
 split_ifs with h
 . simp
 . exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 ((Finset.mem_insert.1 hc).resolve_left λ e=>h (Or.inl e))).resolve_left λ e=>h (Or.inr e))
lemma phi_ne {x y g a b:ℕ} {U:Finset ℕ} (hg:g∉U) (ha:a∈insert x (insert y U)) (hb:b∈insert x (insert y U))
 (hab:a≠b) (h:¬ ((a=x∨a=y)∧(b=x∨b=y))) :
 (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):= by
 simp only [Finset.mem_insert] at ha hb
 split_ifs with p q q
 . exact absurd ⟨p,q⟩ h
 . rintro rfl;exact hg ((hb.resolve_left (mt Or.inl q)).resolve_left (mt Or.inr q))
 . rintro rfl;exact hg ((ha.resolve_left (mt Or.inl p)).resolve_left (mt Or.inr p))
 . exact hab
lemma bi_tight {a b k t:ℕ} {d:Bool} {U:Finset ℕ} (hab:a≠b) (hal:Al R d a b) (hl:Live R m T k t (insert (op d a b) U))
 (hm:NSh m T (k+1) t (C m ((insert a (insert b U):Finset ℕ):Set ℕ)))
 (hc:(insert a (insert b U)).card+t=k+2) :
 a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):= by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
 have hf:op d a b∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
 have hmin:=hu.min hl hm
 have hs:=hmin.size.1
 rw [Finset.card_insert_of_notMem hf] at hs ⊢
 have h1:=Finset.card_insert_le a (insert b U)
 have h2:=Finset.card_insert_le b U
 have ha:a∉insert b U:=λ h=>by rw [Finset.insert_eq_of_mem h] at hc;omega
 have hb:b∉U:=λ h=>by rw [Finset.insert_eq_of_mem h] at hc h1;omega
 exact ⟨λ h=>ha (by simp [h]),hb,hf,by omega,hmin⟩
lemma un_tight {a k t:ℕ} {U:Finset ℕ} (hl:Live R m T k t (insert (a^^^m) U))
 (hm:NSh m T (k+1) (t+1) (C m ((insert a U:Finset ℕ):Set ℕ)))
 (hc:(insert a U).card+(t+1)=k+2) :
 a∉U∧a^^^m∉U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):= by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
 have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
 have hmin:=hu.min hl hm
 have hs:=hmin.size.1
 rw [Finset.card_insert_of_notMem hf] at hs ⊢
 have h1:=Finset.card_insert_le a U
 have ha:a∉U:=λ h=>by rw [Finset.insert_eq_of_mem h] at hc;omega
 exact ⟨ha,hf,by omega,hmin⟩
lemma rect0 {k:ℕ} {S:Finset ℕ} (hl:Live R m T k 0 S) (hm:NSh m T k 0 (C m (S:Set ℕ)))
 (hc:S.card=k+1) {i1 i2 j1 j2:ℕ} (h1:Lg N m T i1) (h2:Lg N m T i2) (h3:Lg N m T j1) (h4:Lg N m T j2) :
 ∀{a b:ℕ},a∈S -> b∈S -> a≠b →
 (∀w∈S,w.testBit i1=w.testBit i2) -> (∀w∈S,w.testBit (N+j1)=w.testBit (N+j2)) →
 Uq N false S a i1 -> Uq N false S b i2 -> Uq N false S a j1 -> Uq N false S b j2 -> False:= by
 generalize ht:0=t at hl
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal hl ih =>
  subst ht
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by simpa using hc)
  have tr:∀{c i},Lg N m T i -> c∈insert x (insert y U) -> Uq N false (insert x (insert y U)) c i →
   Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
  by_cases hab':(a=x∨a=y)∧(b=x∨b=y)
  . have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
    rw [ite_eq_left hab'.1] at v1 v3;rw [ite_eq_left hab'.2] at v2 v4
    have hop:op d x y=op d a b:= by
     rcases hab' with ⟨rfl|rfl,rfl|rfl⟩
     . exact absurd rfl hab
     . rfl
     . exact opC _ _ _
     . exact absurd rfl hab
    rw [hop] at v1 v2 v3 v4
    have e1:=r1 b hb;have e2:=r2 b hb
    have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab)
    have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1
    revert e1 e2 n1 n3 s1 s3 s2 s4
    unfold sepb;simp only [opB]
    cases d<;>simp<;>grind
  . refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    . exact phi_mem ha
    . exact phi_mem hb
    . exact phi_ne hg ha hb hab hab'
    . intro w hw;simp at hw
      rcases hw with rfl|hw
      . simp only [opB,r1 x (by simp),r1 y (by simp)]
      . exact r1 w (by simp [hw])
    . intro w hw;simp at hw
      rcases hw with rfl|hw
      . simp only [opB,r2 x (by simp),r2 y (by simp)]
      . exact r2 w (by simp [hw])
lemma polar {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:NSh m T k t (C m (S:Set ℕ)))
 (hc:S.card+t=k+1) {i j:ℕ} (h1:Lg N m T i) (h2:Lg N m T j) :
 ∀{a:ℕ},a∈S -> Uq N true S a i -> Uq N true S a j -> a.testBit i=a.testBit j:= by
 induction hl with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw [h1.2.2.1,h2.2.2.1]
 | @un k t x U hl ih =>
  intro a ha u1 u2
  obtain ⟨hx,hg,hc',hmin⟩:=un_tight hl hm (by omega)
  have:=ih hmin.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h;exact Finset.mem_insert_self _ _;exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 ha).resolve_left h))
   (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
  split_ifs at this with h
  . subst h;simpa [h1.1,h2.1] using this
  . exact this
 | @bi k t d x y U hxy hal hl ih =>
  intro a ha u1 u2
  obtain ⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by omega)
  have v1:=bi_uq (Or.inl rfl) hl hx hy h1 ha u1
  have v2:=bi_uq (Or.inl rfl) hl hx hy h2 ha u2
  have:=ih hmin.2 hc' (phi_mem ha) v1 v2
  split_ifs at this v1 v2 with h
  . obtain ⟨b,hb,hab,hop⟩:∃b∈insert x (insert y U),b≠a∧op d x y=op d a b:= by
     rcases h with rfl|rfl
     . exact ⟨y,by simp,Ne.symm hxy,rfl⟩
     . exact ⟨x,by simp,hxy,opC _ _ _⟩
    rw [hop] at this v1 v2
    have n1:=u1.2 b hb hab;have n2:=u2.2 b hb hab
    have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1
    revert this n1 n2 s1 s2 p1 p2
    unfold sepb;simp only [opB]
    cases d<;>simp<;>grind
  . exact this
lemma rect1 {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:NSh m T k t (C m (S:Set ℕ)))
 (hc:S.card+t=k+1) {i1 i2 j1 j2:ℕ} (h1:Lg N m T i1) (h2:Lg N m T i2) (h3:Lg N m T j1) (h4:Lg N m T j2) :
 ∀{a b:ℕ},a∈S -> b∈S -> a≠b →
 (∀w∈S,w.testBit i1=w.testBit i2) -> (∀w∈S,w.testBit (N+j1)=w.testBit (N+j2)) →
 Uq N true S a i1 -> Uq N true S b i2 -> Uq N true S a j1 -> Uq N true S b j2 -> False:= by
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U hl ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hg,hc',hmin⟩:=un_tight hl hm (by omega)
  refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
  . split_ifs with h;exact Finset.mem_insert_self _ _;exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 ha).resolve_left h)
  . split_ifs with h;exact Finset.mem_insert_self _ _;exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 hb).resolve_left h)
  . split_ifs with p q q
    . exact absurd (p.trans q.symm) hab
    . intro e;simp at hb;rw [← e] at hb;rcases hb with h|h
      . exact q (by rw [← e,h])
      . exact hg h
    . intro e;simp at ha;rw [e] at ha;rcases ha with h|h
      . exact p (by rw [e,h])
      . exact hg h
    . exact hab
  . intro w hw;simp at hw
    rcases hw with rfl|hw
    . simp [r1 x (by simp),h1.1,h2.1]
    . exact r1 w (by simp [hw])
  . intro w hw;simp at hw
    rcases hw with rfl|hw
    . simp [r2 x (by simp),h3.2.1,h4.2.1]
    . exact r2 w (by simp [hw])
 | @bi k t d x y U hxy hal hl ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by omega)
  have tr:∀{c i},Lg N m T i -> c∈insert x (insert y U) -> Uq N true (insert x (insert y U)) c i →
   Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>bi_uq (Or.inl rfl) hl hx hy hi hc h
  by_cases hab':(a=x∨a=y)∧(b=x∨b=y)
  . have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
    rw [ite_eq_left hab'.1] at v1 v3;rw [ite_eq_left hab'.2] at v2 v4
    have hpol:=polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
    have hop:op d x y=op d a b:= by
     rcases hab' with ⟨rfl|rfl,rfl|rfl⟩
     . exact absurd rfl hab
     . rfl
     . exact opC _ _ _
     . exact absurd rfl hab
    rw [hop] at v1 v2 v3 v4 hpol
    have e1:=r1 a ha;have e2:=r2 a ha;have e1b:=r1 b hb;have e2b:=r2 b hb
    have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab)
    have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab
    have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1
    have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1
    revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
    unfold sepb;simp only [opB]
    cases d<;>simp<;>grind
  . refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    . exact phi_mem ha
    . exact phi_mem hb
    . exact phi_ne hg ha hb hab hab'
    . intro w hw;simp at hw
      rcases hw with rfl|hw
      . simp only [opB,r1 x (by simp),r1 y (by simp)]
      . exact r1 w (by simp [hw])
    . intro w hw;simp at hw
      rcases hw with rfl|hw
      . simp only [opB,r2 x (by simp),r2 y (by simp)]
      . exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T:ℕ) (e:Bool) (S:Finset ℕ) (a b:ℕ):Prop:=∃i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧
 (∀w∈S,w.testBit i1=w.testBit i2)∧(∀w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧
 Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2∧a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
lemma Ht.symm {e:Bool} {S:Finset ℕ} {a b:ℕ} (h:Ht N m T e S a b):Ht N m T e S b a:= by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 exact ⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma bi_uq2 {a b k t c i:ℕ} {d e:Bool} {U:Finset ℕ} (he:e=true∨e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
 (hi:Lg N m T i) (hc:c∈insert a (insert b U)) (h1:c=a -> a∉U) (h2:c=b -> b∉U)
 (h:Uq N e (insert a (insert b U)) c i) :
 Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:= by
 obtain ⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
 have hs:sepb N e w i=true:= by
  rcases he with rfl|rfl
  . exact sepb_weak _ hs
  . exact hs
 by_cases hcc:c=a∨c=b
 . rw [ite_eq_left hcc]
   have hcU:c∉U:= by
    rcases hcc with rfl|rfl;exacts [h1 rfl,h2 rfl]
   have hU:∀x∈U,sepb N e x i=false:= by
    intro x hx
    refine h.2 x (by simp [hx]) ?_
    rintro rfl;exact hcU hx
   simp at hw
   rcases hw with rfl|hw
   . refine ⟨hs,λ x hx hne=>?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   . rw [hU w hw] at hs;simp at hs
 . rw [ite_eq_right hcc]
   push Not at hcc
   refine ⟨h.1,λ x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   . have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold sepb;simp only [opB]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
      cases b.testBit (N+i)<;>simp
   . exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i:ℕ} {d e:Bool} (ha:sepb N e a i=true) (hb:sepb N e b i=false) (ho:sepb N e (op d a b) i=true) :
 (op d a b).testBit i=a.testBit i:= by
 revert ha hb ho;unfold sepb;simp only [opB]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma pol_phi {a b c i:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (h:Uq N e (insert a (insert b U)) c i)
 (hu:Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) :
 (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:= by
 by_cases hcc:c=a∨c=b
 . rw [ite_eq_left hcc] at hu ⊢
   rcases hcc with rfl|rfl
   . exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
   . rw [opC] at hu ⊢
     exact pol_op h.1 (h.2 a (by simp) hab) hu.1
 . rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (he:e=true∨e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
 (hc1:c1∈insert a (insert b U)) (hc2:c2∈insert a (insert b U))
 (h1:c1=a -> a∉U) (h1':c1=b -> b∉U) (h2:c2=a -> a∉U) (h2':c2=b -> b∉U)
 (h:Ht N m T e (insert a (insert b U)) c1 c2) :
 Ht N m T e (insert (op d a b) U) (if c1=a∨c1=b then op d a b else c1) (if c2=a∨c2=b then op d a b else c2):= by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have v1:=bi_uq2 he hl l1 hc1 h1 h1' u1
 have v2:=bi_uq2 he hl l2 hc2 h2 h2' u2
 have v3:=bi_uq2 he hl l3 hc1 h1 h1' u3
 have v4:=bi_uq2 he hl l4 hc2 h2 h2' u4
 refine ⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 . intro w hw;simp at hw
   rcases hw with rfl|hw
   . simp only [opB,r1 a (by simp),r1 b (by simp)]
   . exact r1 w (by simp [hw])
 . intro w hw;simp at hw
   rcases hw with rfl|hw
   . simp only [opB,r2 a (by simp),r2 b (by simp)]
   . exact r2 w (by simp [hw])
 . rw [pol_phi hab u1 v1,pol_phi hab u3 v3,p1]
 . rw [pol_phi hab u2 v2,pol_phi hab u4 v4,p2]
lemma ht_merge {a b k t:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (he:e=true∨e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
 (ha:a∉U) (hb:b∉U) (h:Ht N m T e (insert a (insert b U)) a b):False:= by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have v1:=(bi_uq2 he hl l1 (by simp) (λ _=>ha) (λ _=>hb) u1).1
 have v2:=(bi_uq2 he hl l2 (by simp) (λ _=>ha) (λ _=>hb) u2).1
 have v3:=(bi_uq2 he hl l3 (by simp) (λ _=>ha) (λ _=>hb) u3).1
 have v4:=(bi_uq2 he hl l4 (by simp) (λ _=>ha) (λ _=>hb) u4).1
 simp only [true_or,or_true,if_true] at v1 v2 v3 v4
 have e1:=r1 a (by simp);have e2:=r2 a (by simp);have e1b:=r1 b (by simp);have e2b:=r2 b (by simp)
 have n1:=u1.2 b (by simp) (Ne.symm hab);have n3:=u3.2 b (by simp) (Ne.symm hab)
 have n2:=u2.2 a (by simp) hab;have n4:=u4.2 a (by simp) hab
 have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1
 revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
 unfold sepb;simp only [opB]
 cases e<;>cases d<;>simp<;>grind
lemma un_uq2 {a c i:ℕ} {U:Finset ℕ} (hi:Lg N m T i) (h1:c=a -> a∉U) (hc:c∈insert a U) (h:Uq N true (insert a U) c i) :
 Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:= by
 by_cases hca:c=a
 . exact un_uq hi (h1 hca) hc h
 . rw [ite_eq_right hca]
   have hn:sepb N true (a^^^m) i=sepb N true a i:= by simp [sepb,hi.1,hi.2.1]
   refine ⟨h.1,λ x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   . rw [hn];exact h.2 a (by simp) (Ne.symm hca)
   . exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2:ℕ} {U:Finset ℕ} (hc1:c1∈insert a U) (hc2:c2∈insert a U) (h1:c1=a -> a∉U) (h2:c2=a -> a∉U)
 (h:Ht N m T true (insert a U) c1 c2) :
 Ht N m T true (insert (a^^^m) U) (if c1=a then a^^^m else c1) (if c2=a then a^^^m else c2):= by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀{c i j:ℕ},m.testBit i=true -> m.testBit j=true -> c.testBit i=c.testBit j →
  (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:= by
  intro c i j m1 m2 p
  split_ifs with h
  . subst h;simp [m1,m2,p]
  . exact p
 refine ⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,un_uq2 l1 h1 hc1 u1,un_uq2 l2 h2 hc2 u2,un_uq2 l3 h1 hc1 u3,un_uq2 l4 h2 hc2 u4,
  pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 . intro w hw;simp at hw
   rcases hw with rfl|hw
   . simp [r1 a (by simp),l1.1,l2.1]
   . exact r1 w (by simp [hw])
 . intro w hw;simp at hw
   rcases hw with rfl|hw
   . simp [r2 a (by simp),l3.2.1,l4.2.1]
   . exact r2 w (by simp [hw])
lemma chrom {e:Bool} {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:NSh m T k t (C m (S:Set ℕ)))
 (he:e=true∨t=0) :
 ∃(x:ℕ) (f:ℕ -> ℕ),S.card+t+x=k+1∧(∀a∈S,f a≤x)∧∀a∈S,∀b∈S,a≠b -> Ht N m T e S a b -> f a≠f b:= by
 induction hl with
 | stop =>
  refine ⟨0,λ _=>0,by simp,by simp,?_⟩
  intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  have he1:e=true:=he.resolve_right (by omega)
  subst he1
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have hmin:=hu.min hl hm
  obtain ⟨x,f,hx,hfx,hc⟩:=ih hmin.2 (Or.inl rfl)
  rw [Finset.card_insert_of_notMem hf] at hx
  have sm:∀{i1 i2:ℕ},m.testBit i1=true -> m.testBit i2=true -> (∀w∈insert a U,w.testBit i1=w.testBit i2) →
   ∀w∈insert (a^^^m) U,w.testBit i1=w.testBit i2:= by
   intro i1 i2 m1 m2 r w hw
   simp at hw
   rcases hw with rfl|hw
   . simp [r a (by simp),m1,m2]
   . exact r w (by simp [hw])
  by_cases ha:a∈U
  . have eS:insert a U=U:=Finset.insert_eq_of_mem ha
    refine ⟨x+1,λ c=>if c=a then x+1 else f c,by rw [eS];omega,?_,?_⟩
    . intro c hcS
      rw [eS] at hcS
      by_cases hca:c=a
      . simp [hca]
      . simp only [hca,if_false]
        have:=hfx c (by simp [hcS]);omega
    . intro c1 h1 c2 h2 h12 hh
      rw [eS] at h1 h2
      by_cases q1:c1=a
      . have q2:c2≠a:=λ e=>h12 (q1.trans e.symm)
        have:=hfx c2 (by simp [h2])
        simp only [q1,q2,if_true,if_false];omega
      . by_cases q2:c2=a
        . have:=hfx c1 (by simp [h1])
          simp only [q1,q2,if_true,if_false];omega
        . simp only [q1,q2,if_false]
          refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
          obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
          have tr:∀{c i:ℕ},c≠a -> Lg N m T i -> Uq N true (insert a U) c i -> Uq N true (insert (a^^^m) U) c i:= by
           intro c i hca hi h
           refine ⟨h.1,λ y hy hne=>?_⟩
           simp at hy
           rcases hy with rfl|hy
           . have hn:sepb N true (a^^^m) i=sepb N true a i:= by simp [sepb,hi.1,hi.2.1]
             rw [hn];exact h.2 a (by simp) (Ne.symm hca)
           . exact h.2 y (by simp [hy]) hne
          exact ⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,tr q1 l1 u1,tr q2 l2 u2,tr q1 l3 u3,tr q2 l4 u4,p1,p2⟩
  . rw [Finset.card_insert_of_notMem ha]
    have mem:∀{c:ℕ},c∈insert a U -> (if c=a then a^^^m else c)∈insert (a^^^m) U:= by
     intro c hcS;split_ifs with h;exact Finset.mem_insert_self _ _;exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 hcS).resolve_left h)
    refine ⟨x,λ c=>f (if c=a then a^^^m else c),by omega,λ c hcS=>hfx _ (mem hcS),?_⟩
    intro c1 h1 c2 h2 h12 hh
    refine hc _ (mem h1) _ (mem h2) ?_ ?_
    . split_ifs with p q q
      . exact absurd (p.trans q.symm) h12
      . intro e;simp at h2;rw [← e] at h2;rcases h2 with h|h
        . exact q (by rw [← e,h])
        . exact hf h
      . intro e;simp at h1;rw [e] at h1;rcases h1 with h|h
        . exact p (by rw [e,h])
        . exact hf h
      . exact h12
    . obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
      have pp:∀{c i j:ℕ},m.testBit i=true -> m.testBit j=true -> c.testBit i=c.testBit j →
       (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:= by
       intro c i j m1 m2 p
       split_ifs with h
       . subst h;simp [m1,m2,p]
       . exact p
      exact ⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,un_uq l1 ha h1 u1,un_uq l2 ha h2 u2,un_uq l3 ha h1 u3,un_uq l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have hfS:op d a b∉insert a (insert b U):=λ h=>hu.fresh hl hm (sC _ _ (by simpa using h))
  have hf:op d a b∉U:=λ h=>hfS (by simp [h])
  have hmin:=hu.min hl hm
  have he2:e=true∨e=pos' t:= by
   rcases he with h|h
   . exact Or.inl h
   . subst h;cases e<;>simp [pos']
  obtain ⟨x,f,hx,hfx,hc⟩:=ih hmin.2 he
  rw [Finset.card_insert_of_notMem hf] at hx
  have mem:∀{c:ℕ},c∈insert a (insert b U) -> (if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>phi_mem h
  by_cases ha:a∈U
  . by_cases hb:b∈U
    . have eS:insert a (insert b U)=U:= by rw [Finset.insert_eq_of_mem hb,Finset.insert_eq_of_mem ha]
      refine ⟨x+2,λ c=>if c=a then x+2 else if c=b then x+1 else f c,by rw [eS];omega,?_,?_⟩
      . intro c hcS
        rw [eS] at hcS
        have:=hfx c (by simp [hcS])
        dsimp only;split_ifs<;>omega
      . intro c1 h1 c2 h2 h12 hh
        have k1:=h1;have k2:=h2
        rw [eS] at h1 h2
        have f1:=hfx c1 (by simp [h1]);have f2:=hfx c2 (by simp [h2])
        by_cases q1:c1=a
        . have q2:c2≠a:=λ e=>h12 (q1.trans e.symm)
          simp only [q1,q2,if_true,if_false];split_ifs<;>omega
        . by_cases q2:c2=a
          . simp only [q1,q2,if_true,if_false];split_ifs<;>omega
          . by_cases q3:c1=b
            . have q4:c2≠b:=λ e=>h12 (q3.trans e.symm)
              simp only [q1,q2,q3,q4,if_true,if_false];rw [if_neg (Ne.symm hab)];omega
            . by_cases q4:c2=b
              . simp only [q1,q2,q3,q4,if_true,if_false];rw [if_neg (Ne.symm hab)];omega
              . simp only [q1,q2,q3,q4,if_false]
                have:=ht_bi hab he2 hl k1 k2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh
                simp only [q1,q2,q3,q4,or_self,if_false] at this
                exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
    . have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp [ha])
      refine ⟨x+1,λ c=>if c=a then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      . rw [eS,Finset.card_insert_of_notMem hb];omega
      . intro c hcS
        have:=hfx _ (mem hcS)
        dsimp only;by_cases hca:c=a
        . simp [hca]
        . simp only [hca,if_false,false_or] at this ⊢;omega
      . intro c1 h1 c2 h2 h12 hh
        have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
        by_cases q1:c1=a
        . have q2:c2≠a:=λ e=>h12 (q1.trans e.symm)
          simp only [q1,q2,if_true,if_false,false_or] at f2 ⊢;omega
        . by_cases q2:c2=a
          . simp only [q1,q2,if_true,if_false,false_or] at f1 ⊢;omega
          . have:=ht_bi hab he2 hl h1 h2 (λ e=>absurd e q1) (λ _=>hb) (λ e=>absurd e q2) (λ _=>hb) hh
            simp only [q1,q2,if_false,false_or] at this f1 f2 ⊢
            refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
            have h1':c1=b∨c1∈U:=Finset.mem_insert.1 ((Finset.mem_insert.1 h1).resolve_left q1)
            have h2':c2=b∨c2∈U:=Finset.mem_insert.1 ((Finset.mem_insert.1 h2).resolve_left q2)
            split_ifs with p q q
            . exact absurd (p.trans q.symm) h12
            . intro e;exact hf (e▸h2'.resolve_left q)
            . intro e;exact hf (e▸h1'.resolve_left p)
            . exact h12
  . by_cases hb:b∈U
    . have eS:insert a (insert b U)=insert a U:= by rw [Finset.insert_eq_of_mem hb]
      refine ⟨x+1,λ c=>if c=b then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      . rw [eS,Finset.card_insert_of_notMem ha];omega
      . intro c hcS
        have:=hfx _ (mem hcS)
        dsimp only;by_cases hca:c=b
        . simp [hca]
        . simp only [hca,if_false,or_false] at this ⊢;omega
      . intro c1 h1 c2 h2 h12 hh
        have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
        by_cases q1:c1=b
        . have q2:c2≠b:=λ e=>h12 (q1.trans e.symm)
          simp only [q1,q2,if_true,if_false,or_false] at f2 ⊢;omega
        . by_cases q2:c2=b
          . simp only [q1,q2,if_true,if_false,or_false] at f1 ⊢;omega
          . have:=ht_bi hab he2 hl h1 h2 (λ _=>ha) (λ e=>absurd e q1) (λ _=>ha) (λ e=>absurd e q2) hh
            simp only [q1,q2,if_false,or_false] at this f1 f2 ⊢
            refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
            have h1':c1=a∨c1∈U:=(Finset.mem_insert.1 h1).imp_right λ h=>(Finset.mem_insert.1 h).resolve_left q1
            have h2':c2=a∨c2∈U:=(Finset.mem_insert.1 h2).imp_right λ h=>(Finset.mem_insert.1 h).resolve_left q2
            split_ifs with p q q
            . exact absurd (p.trans q.symm) h12
            . intro e;exact hf (e▸h2'.resolve_left q)
            . intro e;exact hf (e▸h1'.resolve_left p)
            . exact h12
    . refine ⟨x,λ c=>f (if c=a∨c=b then op d a b else c),?_,λ c hcS=>hfx _ (mem hcS),?_⟩
      . rw [Finset.card_insert_of_notMem (by simp [hab,ha]),Finset.card_insert_of_notMem hb];omega
      . intro c1 h1 c2 h2 h12 hh
        by_cases hab':(c1=a∨c1=b)∧(c2=a∨c2=b)
        . exfalso
          have:Ht N m T e (insert a (insert b U)) a b:= by
           rcases hab' with ⟨rfl|rfl,rfl|rfl⟩
           . exact absurd rfl h12
           . exact hh
           . exact hh.symm
           . exact absurd rfl h12
          exact ht_merge hab he2 hl ha hb this
        . exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
           (ht_bi hab he2 hl h1 h2 (λ _=>ha) (λ _=>hb) (λ _=>ha) (λ _=>hb) hh)
end chrom
lemma bR (c e t:Bool):(Bool.rec (motive:=λ _=>Bool) e t c:Bool)=bif c then t else e:= by cases c<;>rfl
lemma st_eq (n:ℕ) (f:ℕ -> Bool):st n f=f n:= by cases n<;>rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma nsr (a b:ℕ):Nat.shiftRight a b=a >>> b:=rfl
lemma spB (d:Bool) (l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&sepb NN d s i):= by
 cases d<;>simp [sp,sepb,nl,nx,nsr,Nat.testBit_shiftRight] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma cvB (d:Bool) (l i:ℕ) (v:List W):(cov d l v).testBit i=true↔∃w∈v,(sp d l w.s).testBit i=true:= by
 induction v with
 | nil=>simp [cov]
 | cons w v ih =>
  change (Nat.lor (sp d l w.s) (cov d l v)).testBit i=true↔_
  simp [no,ih]
lemma twiceGo_bit (d:Bool) (l i:ℕ) (v:List W) :
 ∀a b,(tGo d l v a b).testBit i=false →
  b.testBit i=false ∧
  (∀w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧
  v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):= by
 induction v with
 | nil=>intro a b h;exact ⟨h,by simp,by simp⟩
 | cons w v ih =>
  intro a b h
  change (tGo d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false at h
  obtain ⟨hb,ha,hp⟩:=ih _ _ h
  simp only [no,nl,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb
  refine ⟨hb.1,?_,List.pairwise_cons.2 ⟨λ w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  . intro x hx ⟨hax,hsx⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl|hx
    . rcases hb.2 with h1|h1<;>simp_all
    . exact ha x hx ⟨by simp [no,hax],hsx⟩
  . exact ha w' hw' ⟨by simp [no,h1],h2⟩
lemma twice_bit (d:Bool) (l i:ℕ) (v:List W) (h:(twice d l v).testBit i=false) :
 v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
 (twiceGo_bit d l i v 0 0 h).2.2
lemma Rep.mem {v:List W} {S:Finset ℕ} (h:Rep v S) {x:ℕ}:x∈S↔∃w∈v,w.s=x:= by
 rw [← h.2];simp
lemma Rep.inj {v:List W} {S:Finset ℕ} (h:Rep v S) {w w':W} (hw:w∈v) (hw':w'∈v) (e:w.s=w'.s):w=w' :=
 List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v:List W} {S:Finset ℕ} (h:Rep v S):S.card=v.length:= by
 rw [← h.2,List.toFinset_card_of_nodup h.1,List.length_map]
lemma uq_of {d:Bool} {l i:ℕ} {v:List W} {S:Finset ℕ} (h:Rep v S) {w:W} (hw:w∈v)
 (hu:(Nat.land (sp d l w.s) (wst d l v)).testBit i=true):l.testBit i=true∧Uq NN d S w.s i:= by
 simp only [nl,wst,nx,Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true,spB] at hu
 obtain ⟨⟨hl,hs⟩,ht⟩:=hu
 have ht:(twice d l v).testBit i=false:= by simpa [hl] using ht
 refine ⟨hl,hs,λ c hc hne=>?_⟩
 obtain ⟨w',hw',rfl⟩:=h.mem.1 hc
 have hp:=twice_bit d l i v ht
 haveI:Std.Symm (λ w w':W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
  ⟨λ a b h h'=>h h'.symm⟩
 have:=hp.forall hw hw' (λ e=>hne (by rw [e]))
 simp only [spB,hl,hs,Bool.true_and,true_and] at this
 simpa using this
lemma flag2_pol {r:List W} {S:Finset ℕ} {d:Bool} {l:ℕ} (hr:Rep r S) {w:W} (hw:w∈r) :
 ∃u p,flag2 d l (wst d l r) w=u+AA ∧
  (∀i,u.testBit i=true -> l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):= by
 cases d
 . refine ⟨Nat.land (sp false l w.s) (wst false l r),true,rfl,λ i hi=>?_⟩
   obtain ⟨q1,q2⟩:=uq_of hr hw (d:=false) hi
   refine ⟨q1,q2,?_⟩
   simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true] at hi
   have hs:=hi.1.2;revert hs;simp only [sepb,cond_false];cases w.s.testBit i<;>simp
 . change ∃u p,(Bool.rec (motive:=λ _=>ℕ) (flag false l (wst true l r) w) (flag true l (wst true l r) w)
    (Nat.beq (Nat.land (sp false l w.s) (wst true l r)) 0):ℕ)=u+AA∧_
   cases h0:Nat.beq (Nat.land (sp false l w.s) (wst true l r)) 0
   . refine ⟨Nat.land (sp false l w.s) (wst true l r),true,rfl,λ i hi=>?_⟩
     have hi2:=hi
     simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true] at hi2
     obtain ⟨q1,q2⟩:=uq_of hr hw (d:=true) (by
      simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true]
      exact ⟨⟨hi2.1.1,sepb_weak _ hi2.1.2⟩,hi2.2⟩)
     refine ⟨q1,q2,?_⟩
     have hs:=hi2.1.2;revert hs;simp only [sepb,cond_false];cases w.s.testBit i<;>simp
   . refine ⟨Nat.land (sp true l w.s) (wst true l r),false,rfl,λ i hi=>?_⟩
     obtain ⟨q1,q2⟩:=uq_of hr hw (d:=true) hi
     refine ⟨q1,q2,?_⟩
     have hz:Nat.land (sp false l w.s) (wst true l r)=0:=Nat.eq_of_beq_eq_true h0
     by_contra hwt
     have hwt':w.s.testBit i=true:= by cases h:w.s.testBit i<;>simp_all
     have hi2:=hi
     simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true] at hi2
     have hsp:(Nat.land (sp false l w.s) (wst true l r)).testBit i=true:= by
      simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true]
      refine ⟨⟨hi2.1.1,?_⟩,hi2.2⟩
      have hs:=hi2.1.2;revert hs;simp only [sepb,cond_true,cond_false,hwt'];cases w.s.testBit (NN+i)<;>simp
     rw [hz] at hsp;simp at hsp
lemma bitsOf_bit {L:List (ℕ×ℕ)} {h:ℕ} (hh:(bitsOf L).testBit h=true):∃s∈L,s.2=h:= by
 induction L with
 | nil=>simp [bitsOf] at hh
 | cons s L ih =>
  change (2 ^ s.2|||bitsOf L).testBit h=true at hh
  rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hh
  rcases hh with hh|hh
  . exact ⟨s,by simp,by simpa using hh⟩
  . obtain ⟨s',hs',e⟩:=ih hh;exact ⟨s',by simp [hs'],e⟩
lemma carry {u A p h:ℕ} (hp:p < h) (hA:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p) (hAh:A.testBit h=false)
 (huh:u.testBit h=false) (hup:u.testBit p=false) (hs:(u+A).testBit h=true) :
 ∃i,p < i∧i < h∧u.testBit i=true:= by
 by_contra hno
 push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:= by
  apply Nat.eq_of_testBit_eq;intro i
  simp only [Nat.testBit_mod_two_pow]
  by_cases h1:i < p
  . simp [h1,show i < h by omega]
  . by_cases h2:i < h
    . rcases Nat.lt_or_ge p i with h3|h3
      . simp [h1,hno i h3 h2]
      . obtain rfl:i=p:= by omega
        simp [hup]
    . simp [h1,h2]
 have l1:=Nat.mod_lt u (Nat.two_pow_pos p)
 have l2:=Nat.mod_lt A (Nat.two_pow_pos p)
 have hlt:u % 2 ^ h+A % 2 ^ h < 2 ^ h:= by rw [e1];have:=Nat.pow_succ 2 p;omega
 have e2:(u+A).testBit h=(u / 2 ^ h+A / 2 ^ h).testBit 0:= by
  have:u+A=2 ^ h*(u / 2 ^ h+A / 2 ^ h)+(u % 2 ^ h+A % 2 ^ h):= by
   have a1:=Nat.div_add_mod u (2 ^ h);have a2:=Nat.div_add_mod A (2 ^ h)
   rw [Nat.mul_add];omega
  rw [this,Nat.testBit_two_pow_mul_add _ hlt];simp
 have b1:(u / 2 ^ h).testBit 0=false:= by rw [← huh,Nat.testBit_div_two_pow];simp
 have b2:(A / 2 ^ h).testBit 0=false:= by rw [← hAh,Nat.testBit_div_two_pow];simp
 rw [e2] at hs
 simp [Nat.testBit_zero] at hs b1 b2
 omega
lemma flS {L:List (ℕ×ℕ)} (hL:L.all segOk=true) {u:ℕ} (hu:∀i,u.testBit i=true -> AA.testBit i=true)
 {s:ℕ×ℕ} (hs:s∈L) (hb:(u+AA).testBit s.2=true):∃i,s.1 < i∧i < s.2∧u.testBit i=true:= by
 have h:=List.all_eq_true.1 hL s hs
 simp only [segOk,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
 refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 . by_contra hc;have:=hu _ (by simpa using hc);rw [h.2] at this;simp at this
 . by_contra hc;have:=hu _ (by simpa using hc);rw [h.1.2] at this;simp at this
lemma hit_symm (a b:ℕ):hit a b=hit b a:= by
 have h1:Nat.land (Nat.land a HX) b=Nat.land (Nat.land b HX) a:= by
  apply Nat.eq_of_testBit_eq;intro i;simp only [nl,Nat.testBit_and];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2:Nat.land a b=Nat.land b a:=Nat.and_comm a b
 simp only [hit,h1,h2]
lemma hit_spec {f e:ℕ} (h:hit f e=true) :
 (∃s∈segsX,f.testBit s.2=true∧e.testBit s.2=true)∧(∃s∈segsY,f.testBit s.2=true∧e.testBit s.2=true):= by
 have aux:∀H,Nat.beq (Nat.land (Nat.land f e) H) 0=false -> ∃i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:= by
  intro H hH
  have hne:(f&&&e&&&H)≠0:=λ h0=>by rw [nl,nl,h0] at hH;simp at hH
  obtain ⟨i,hi⟩:=Nat.exists_testBit_of_ne_zero hne
  simp at hi;exact ⟨i,hi.1.1,hi.1.2,hi.2⟩
 have hfx:Nat.land (Nat.land f HX) e=Nat.land (Nat.land f e) HX:= by
  apply Nat.eq_of_testBit_eq;intro i;simp only [nl,Nat.testBit_and];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only [hit,hfx,bR] at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw [h1] at h;simp only [cond_true,Bool.false_eq_true] at h
 | false =>
  cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
  | true=>rw [h1,h2] at h;simp only [cond_true,cond_false,Bool.false_eq_true] at h
  | false =>
   obtain ⟨i,a1,a2,a3⟩:=aux _ h1
   obtain ⟨j,b1,b2,b3⟩:=aux _ h2
   rw [HX_eq] at a3;rw [HY_eq] at b3
   obtain ⟨s,hs,rfl⟩:=bitsOf_bit a3
   obtain ⟨s',hs',rfl⟩:=bitsOf_bit b3
   exact ⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma hits_false {f:ℕ} {m:List ℕ} (h:∀e∈m,hit f e=false):hits f m=false:= by
 induction m with
 | nil=>rfl
 | cons e m ih =>
  change (Bool.rec (motive:=λ _=>Bool) (hits f m) true (hit f e):Bool)=false
  rw [bR,h e (by simp),ih (λ x hx=>h x (by simp [hx]))];rfl
lemma Live.pos {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):0 < S.card:= by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
lemma pk_succ (n:ℕ) (f:ℕ -> ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:= by
 rw [pk,Finset.sum_range_succ,← pk];ring
lemma pk_lt {n:ℕ} {f:ℕ -> ℕ} (h:∀j < n,f j < 32):pk n f < 2 ^ (5*n):= by
 induction n with
 | zero=>simp [pk]
 | succ n ih =>
  have:=ih (λ j hj=>h j (by omega))
  have h2:=h n (by omega)
  rw [pk_succ,show 5*(n+1)=5*n+5 by ring,pow_add]
  have:2 ^ (5*n)*f n≤2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega)
  omega
lemma pk_add (n:ℕ) (f g:ℕ -> ℕ):pk n f+pk n g=pk n (λ j=>f j+g j):= by
 simp [pk,← Finset.sum_add_distrib,add_mul]
lemma pCg {n:ℕ} {f g:ℕ -> ℕ} (h:∀j < n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl λ j hj=>by rw [h j (by simpa using hj)]
lemma pSb {n:ℕ} {f g:ℕ -> ℕ} (h:∀j < n,g j≤f j):pk n f-pk n g=pk n (λ j=>f j-g j):= by
 have:pk n (λ j=>f j-g j)+pk n g=pk n f:= by
  rw [pk_add];exact pCg λ j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma pk_guard {n:ℕ} {f:ℕ -> ℕ} (h:∀j < n,16≤f j∧f j < 32) :
 pk n f&&&pk n (λ _=>16)=pk n (λ _=>16):= by
 induction n with
 | zero=>simp [pk]
 | succ n ih =>
  have ih:=ih (λ j hj=>h j (by omega))
  have h1:pk n f < 2 ^ (5*n):=pk_lt λ j hj=>(h j (by omega)).2
  have h2:pk n (λ _=>16) < 2 ^ (5*n):=pk_lt λ _ _=>by omega
  have h3:f n&&&16=16:= by
   obtain ⟨a,b⟩:=h n (by omega)
   generalize f n=x at *
   interval_cases x<;>rfl
  rw [pk_succ,pk_succ]
  apply Nat.eq_of_testBit_eq;intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ h1,Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hi
  . rw [← Nat.testBit_and,ih]
  . rw [← Nat.testBit_and,h3]
lemma pk_of {n:ℕ}:∀{x:ℕ},isPk n x -> x=pk n (λ j=>(x.testBit (5*j)).toNat):= by
 induction n with
 | zero =>
  intro x h
  simp only [pk,Finset.range_zero,Finset.sum_empty]
  apply Nat.eq_of_testBit_eq;intro i
  by_contra hc
  have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm:isPk n (x % 2 ^ (5*n)):= by
   intro i hi
   simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hi
   exact ⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:= by
   apply Nat.eq_of_testBit_eq;intro i
   rw [Nat.testBit_div_two_pow]
   cases i with
   | zero=>cases hb:x.testBit (5*n)<;>simp [hb]
   | succ i =>
    have e1:x.testBit (i+1+5*n)=false:= by
     by_contra hc
     have:=h _ (by simpa using hc);omega
    rw [e1]
    cases x.testBit (5*n)<;>simp [Nat.testBit_succ]
  rw [pk_succ,← hd]
  have e2:pk n (λ j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):= by
   conv_rhs=>rw [e]
   refine pCg λ j hj=>?_
   rw [Nat.testBit_mod_two_pow];simp [show 5*j < 5*n by omega]
  rw [e2];exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y:ℕ} (hx:isPk n x):isPk n (x&&&y):=λ i hi=>hx i (by simp at hi;exact hi.1)
lemma isPk_or {n x y:ℕ} (hx:isPk n x) (hy:isPk n y):isPk n (x|||y):=λ i hi=>by
 simp at hi;exact hi.elim (hx i) (hy i)
lemma flL (w:W) (j:ℕ):fl w j≤1:= by unfold fl;cases w.c.testBit (5*j)<;>simp
lemma cCs (w:W) (v:List W) (j:ℕ):cnt (w :: v) j=fl w j+cnt v j:= by simp [cnt]
lemma cPm {v v':List W} (h:v.Perm v') (j:ℕ):cnt v j=cnt v' j:=(h.map _).sum_eq
lemma WOk.pc {P:List ℕ} {w:W} (h:WOk P w):isPk P.length w.c:= by rw [h.ec];exact isPk_or h.pa h.pb
lemma WOk.cst {P:List ℕ} {w:W} (h:WOk P w) {j:ℕ} (hj:j < P.length) (hf:w.c.testBit (5*j)=true) :
 Cst (P.getD j 0) w.s:= by
 rw [h.ec,Nat.testBit_or,Bool.or_eq_true] at hf
 exact hf.elim (λ h1=>Or.inl (h.ca j hj h1)) (λ h1=>Or.inr (h.cb j hj h1))
lemma mWs (l s a b c r:ℕ):SpOk l (mkWC l s a b c r):= by
 refine ⟨rfl,rfl,?_,rfl⟩
 apply Nat.eq_of_testBit_eq;intro i
 simp only [mkWC,spB,nl,nx,nsr,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
 cases l.testBit i
 . simp
 . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma spW_eq {l:ℕ} {w:W} (h:SpOk l w) (d:Bool):spW d w=sp d l w.s:= by
 cases d
 . exact h.es0
 . apply Nat.eq_of_testBit_eq;intro i
   have he0:=congrArg (λ n=>n.testBit i) h.es0
   have heN:=congrArg (λ n=>n.testBit i) h.esN
   have hep:=congrArg (λ n=>n.testBit i) h.ep
   have heq:=congrArg (λ n=>n.testBit i) h.eq
   change (w.sp0|||w.spN).testBit i=(sp true l w.s).testBit i
   simp only [Nat.testBit_or,he0,heN,hep,heq,spB,nl,nx,nsr,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
   cases l.testBit i
   . simp
   . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false,Bool.cond_true]
     cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma spN_eq {l m:ℕ} {w:W} (hlm:∀i,l.testBit i=true -> m.testBit i=true∧m.testBit (NN+i)=true) (h:SpOk l w) :
 w.spN=sp false l (w.s^^^m):= by
 rw [h.esN,h.ep,h.eq]
 apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nx,nsr,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,spB]
 cases hli:l.testBit i
 . simp
 . obtain ⟨hm1,hm2⟩:=hlm i hli
   simp only [hli,Bool.true_and,Bool.and_true,sepb,Bool.cond_false,Nat.testBit_xor,hm1,hm2]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma tWe {d:Bool} {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) :
 ∀a b,tGW d v a b=tGo d l v a b:= by
 induction v with
 | nil=>intro a b;rfl
 | cons w v ih =>
  intro a b
  change tGW d v (Nat.lor a (spW d w)) (Nat.lor b (Nat.land a (spW d w)))=tGo d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))
  rw [spW_eq (hv w (by simp)),ih (λ u hu=>hv u (by simp [hu]))]
lemma wWe {d:Bool} {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w):wW0 d l v=wst d l v:= by
 unfold wW0 wst twice;rw [tWe hv]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cLe {k k' t:ℕ} {v:List W} {S:Finset ℕ} {b:ℕ -> ℕ} (hr:Rep v S) (hw:∀w∈v,WOk P w)
 (hc:Cl P T k b S) (hm:Min R m T k' t S) (hk:k'≤k):∀j < P.length,cnt v j≤b j:= by
 intro j hj
 obtain ⟨p1,p2,p3⟩:=X.hP j hj
 obtain ⟨q,hq,hs⟩:=hm.const p1 p2 p3
 have hqb:¬ q+b j < k:=λ h=>hc j hj q h hs
 have:cnt v j≤(S.filter (Cst (P.getD j 0))).card:= by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:= by
   clear hr hw
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw [cCs,ih,List.filter_cons,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw [e,← List.length_map W.s,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter] at hx
  obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma gOk {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hr:StOk P T l k z v S) (hm:Min R m T k' t S) (hk:k'≤k) :
 Nat.beq (Nat.land z g) g=true:= by
 obtain ⟨b,hb,hc,hz⟩:=hr.bud
 have hle:=cLe X hr.rep hr.wok hc hm hk
 rw [nl,hz,X.hg,pk_guard];· simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma chS {f:ℕ -> List W -> Bool} {z t k k':ℕ} {r:List W} {S:Finset ℕ}
 {mk:(List W -> Bool) -> Bool} (hmk:∀h,mk h=h r)
 (hr:StOk P T l k z r S) (hm:Min R m T k' t S) (hk:k'≤k) (h:chd f g mk z=false):f z r=false:= by
 simp only [chd,bR,st_eq,gOk X hr hm hk,cond_true,hmk] at h
 exact h
end sound
lemma rm_eq (x y:ℕ) (v:List W):∀h,rm x y v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y))):= by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (rm x y v (λ r=>h (w :: r)))
   (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x):Bool)=_
  rw [bR,bR,ih,ih,List.filter_cons]
  cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>simp
lemma rm1_eq (x:ℕ) (v:List W):∀h,rm1 x v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))):= by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change (Bool.rec (motive:=λ _=>Bool) (rm1 x v (λ r=>h (w :: r))) (rm1 x v h) (Nat.beq w.s x):Bool)=_
  rw [bR,ih,ih,List.filter_cons]
  cases Nat.beq w.s x<;>simp
lemma iSp (o:W) (v:List W) (hv:∀w∈v,w.s≠o.s):∃r:List W,r.Perm (o :: v)∧∀h,ins o v h=h r:= by
 induction v with
 | nil=>exact ⟨[o],List.Perm.refl _,λ h=>rfl⟩
 | cons w v ih =>
  obtain ⟨r,hp,hr⟩:=ih λ w' hw'=>hv w' (by simp [hw'])
  have e:∀h,ins o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (λ r=>h (w :: r)):= by
   intro h
   change (Bool.rec (motive:=λ _=>Bool) (ins o v (λ r=>h (w :: r)))
    (Bool.rec (motive:=λ _=>Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):Bool)=_
   rw [bR,bR]
  cases hb:Nat.ble w.s o.s with
  | true =>
   refine ⟨o :: w :: v,List.Perm.refl _,λ h=>?_⟩
   have:Nat.beq o.s w.s=false:=Bool.eq_false_iff.2 λ h=>hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
   rw [e,hb,this];rfl
  | false =>
   refine ⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),λ h=>?_⟩
   rw [e,hb,hr];rfl
lemma fPm {v:List W} (hv:(v.map W.s).Nodup) {a:W} (ha:a∈v) :
 (a :: v.filter (λ w=>!Nat.beq w.s a.s)).Perm v:= by
 induction v with
 | nil=>simp at ha
 | cons w v ih =>
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at hv
  have hne:∀x y:ℕ,x≠y -> Nat.beq x y=false:=λ x y h=>Bool.eq_false_iff.2 λ h'=>h (Nat.eq_of_beq_eq_true h')
  simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  . have:v.filter (λ w=>!Nat.beq w.s a.s)=v:= by
     rw [List.filter_eq_self]
     intro w' hw'
     rw [hne _ _ (hv.1 w' hw')];rfl
    rw [List.filter_cons,this];simp
  . rw [List.filter_cons,hne w.s a.s (λ e=>hv.1 a ha e.symm)]
    simp only [Bool.not_false,if_true]
    exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v:List W} {x y:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y)) =
 (v.filter (λ w=>!Nat.beq w.s x)).filter (λ w=>!Nat.beq w.s y):= by
 rw [List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma filter1 {v:List W} {x:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (λ w=>!Nat.beq w.s x):= by
 congr 1;funext w;cases Nat.beq w.s x<;>rfl
lemma Shp.cnt {o a c:W} {v r:List W} {ka kc:Bool} (h:Shp o a c v ka kc r) (j:ℕ) :
 cnt r j+(bif ka then 0 else fl a j)+(bif kc then 0 else fl c j)=fl o j+cnt v j:= by
 cases h with
 | ff h=>have:=cPm h j;simp only [cCs] at this;simp;omega
 | tf h=>have:=cPm h j;simp only [cCs] at this;simp;omega
 | ft h=>have:=cPm h j;simp only [cCs] at this;simp;omega
 | tt h=>have:=cPm h j;simp only [cCs] at this;simp;omega
lemma Shp.mem {o a c:W} {v r:List W} {ka kc:Bool} (h:Shp o a c v ka kc r) {w:W} (hw:w∈r):w=o∨w∈v:= by
 have:w∈o :: v:= by
  cases h with
  | ff h=>exact h.subset (by simp [hw])
  | tf h=>exact h.subset (by simp [hw])
  | ft h=>exact h.subset (by simp [hw])
  | tt h=>exact h.subset (by simp [hw])
 simpa using this
lemma Shp.len {o a c:W} {v r:List W} {ka kc:Bool} (h:Shp o a c v ka kc r) :
 r.length+(bif ka then 0 else 1)+(bif kc then 0 else 1)=v.length+1:= by
 cases h with
 | ff h=>have:=h.length_eq;simp at this ⊢;omega
 | tf h=>have:=h.length_eq;simp at this ⊢;omega
 | ft h=>have:=h.length_eq;simp at this ⊢;omega
 | tt h=>have:=h.length_eq;simp at this ⊢;omega
lemma Shp.rep {o a c:W} {v r:List W} {ka kc:Bool} (h:Shp o a c v ka kc r) {S S':Finset ℕ} (hr:Rep v S)
 (ha:a∈v) (hc:c∈v) (hac:a.s≠c.s) (ho:o.s∉S)
 (hS:∀x,x∈S'↔x=o.s∨(x∈S∧(x=a.s -> ka=true)∧(x=c.s -> kc=true))):Rep r S':= by
 have hov:((o :: v).map W.s).Nodup:= by
  simp only [List.map_cons,List.nodup_cons]
  refine ⟨λ hm=>ho ?_,hr.1⟩
  rw [← hr.2];simpa using hm
 have hvS:∀x,x∈v.map W.s↔x∈S:=λ x=>by rw [← hr.2];simp
 have hm:∀x,x∈(o :: v).map W.s↔x=o.s∨x∈S:=λ x=>by simp only [List.map_cons,List.mem_cons,hvS]
 have haS:=(hvS a.s).1 (List.mem_map_of_mem ha)
 have hcS:=(hvS c.s).1 (List.mem_map_of_mem hc)
 have hao:a.s≠o.s:=λ e=>ho (e▸haS)
 have hco:c.s≠o.s:=λ e=>ho (e▸hcS)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at hn
  refine ⟨hn.2.2,Finset.ext λ x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  . intro h1
    have n1:x≠a.s:=λ e=>hn.1.2 (e▸h1)
    have n2:x≠c.s:=λ e=>hn.2.1 (e▸h1)
    rcases hx.1 (Or.inr (Or.inr h1)) with e|e
    . exact Or.inl e
    . exact Or.inr ⟨e,λ e=>absurd e n1,λ e=>absurd e n2⟩
  . rintro (e|⟨e,f1,f2⟩)
    . rcases hx.2 (Or.inl e) with e'|e'|e'
      . exact absurd (e'.symm.trans e) hao
      . exact absurd (e'.symm.trans e) hco
      . exact e'
    . rcases hx.2 (Or.inr e) with e'|e'|e'
      . exact absurd (f1 e') (by simp)
      . exact absurd (f2 e') (by simp)
      . exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons] at hn
  refine ⟨hn.2,Finset.ext λ x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  . intro h1
    have n2:x≠c.s:=λ e=>hn.1 (e▸h1)
    rcases hx.1 (Or.inr h1) with e|e
    . exact Or.inl e
    . exact Or.inr ⟨e,λ _=>rfl,λ e=>absurd e n2⟩
  . rintro (e|⟨e,f1,f2⟩)
    . exact (hx.2 (Or.inl e)).resolve_left λ e'=>hco (e'.symm.trans e)
    . exact (hx.2 (Or.inr e)).resolve_left λ e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons] at hn
  refine ⟨hn.2,Finset.ext λ x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  . intro h1
    have n2:x≠a.s:=λ e=>hn.1 (e▸h1)
    rcases hx.1 (Or.inr h1) with e|e
    . exact Or.inl e
    . exact Or.inr ⟨e,λ e=>absurd e n2,λ _=>rfl⟩
  . rintro (e|⟨e,f1,f2⟩)
    . exact (hx.2 (Or.inl e)).resolve_left λ e'=>hao (e'.symm.trans e)
    . exact (hx.2 (Or.inr e)).resolve_left λ e'=>by simpa using f1 e'
 | tt h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  refine ⟨hn,Finset.ext λ x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx
  rw [List.mem_toFinset,hS,hx];simp
lemma shA {o a c:W} {v r:List W} (ho:∀w∈v,w.s≠o.s) (hp:r.Perm (o :: v)) (hv:(v.map W.s).Nodup)
 (ha:a∈v) (hc:c∈v) (hac:a.s≠c.s) :
 Shp o a c v false false (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) ∧
 Shp o a c v true false (r.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) ∧
 Shp o a c v false true (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))∧Shp o a c v true true r:= by
 have hnd:(r.map W.s).Nodup:= by
  refine (hp.map W.s).nodup_iff.2 ?_
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
  exact ⟨λ w hw=>ho w hw,hv⟩
 have har:a∈r:=hp.symm.subset (by simp [ha])
 have hcr:c∈r:=hp.symm.subset (by simp [hc])
 refine ⟨.ff ?_,.tf ?_,.ft ?_,.tt hp⟩
 . rw [filter2]
   have h1:=fPm hnd har
   have h2:c∈r.filter (λ w=>!Nat.beq w.s a.s):= by
    rw [List.mem_filter];refine ⟨hcr,?_⟩
    rw [Bool.eq_false_iff.2 λ h=>hac (Nat.eq_of_beq_eq_true h).symm];rfl
   exact ((fPm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
 . rw [filter1];exact (fPm hnd hcr).trans hp
 . rw [filter1];exact (fPm hnd har).trans hp
lemma cnt_two {v:List W} {a c:W} (ha:a∈v) (hc:c∈v) (hv:(v.map W.s).Nodup) (hac:a.s≠c.s) (j:ℕ) :
 fl a j+fl c j≤cnt v j:= by
 have h1:=cPm (fPm hv ha) j
 have h2:c∈v.filter (λ w=>!Nat.beq w.s a.s):= by
  rw [List.mem_filter];refine ⟨hc,?_⟩
  rw [Bool.eq_false_iff.2 λ h=>hac (Nat.eq_of_beq_eq_true h).symm];rfl
 have h3:=cPm (fPm (hv.sublist (List.filter_sublist.map _)) h2) j
 simp only [cCs] at h1 h3;omega
lemma cnt_one {v:List W} {a:W} (ha:a∈v) (hv:(v.map W.s).Nodup) (j:ℕ):fl a j≤cnt v j:= by
 have h1:=cPm (fPm hv ha) j
 simp only [cCs] at h1;omega
def oWR (nr:ℕ) (d:Bool) (a c:W):W :=
 bif d then
  (λ p q=>(λ pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.lor a.p c.p) (Nat.lor a.q c.q)
 else
  (λ p q=>(λ pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land a.p c.p) (Nat.land a.q c.q)
def opW (d:Bool) (a c:W):W:=oWR 0 d a c
lemma oWRs (nr:ℕ) (d:Bool) (a c:W):(oWR nr d a c).s=op d a.s c.s:= by cases d<;>rfl
lemma oWRr (nr:ℕ) (d:Bool) (a c:W):(oWR nr d a c).r=nr:= by cases d<;>rfl
lemma oWRc (nr:ℕ) (d:Bool) (a c:W):(oWR nr d a c).c=(opW d a c).c:= by cases d<;>rfl
lemma oWs {l:ℕ} {a c:W} (d:Bool) (ha:SpOk l a) (hc:SpOk l c):SpOk l (opW d a c):= by
 have ep:(opW d a c).p=Nat.land (opW d a c).s l:= by
  cases d<;>(apply Nat.eq_of_testBit_eq;intro i;simp only [opW,oWR,Bool.cond_false,Bool.cond_true,nl,no,Nat.testBit_and,Nat.testBit_or,ha.ep,hc.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq:(opW d a c).q=Nat.land (Nat.shiftRight (opW d a c).s NN) l:= by
  cases d<;>(apply Nat.eq_of_testBit_eq;intro i;simp only [opW,oWR,Bool.cond_false,Bool.cond_true,nl,no,nsr,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,ha.eq,hc.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine ⟨ep,eq,?_,by cases d<;>rfl⟩
 have hsp:(opW d a c).sp0=Nat.xor (opW d a c).p (Nat.land (opW d a c).p (opW d a c).q):= by cases d<;>rfl
 rw [hsp,ep,eq];apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nx,nsr,spB,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
 cases l.testBit i
 . simp
 . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false]
   cases (opW d a c).s.testBit i<;>cases (opW d a c).s.testBit (NN+i)<;>rfl
lemma oWRk {l:ℕ} {a c:W} (nr:ℕ) (d:Bool) (ha:SpOk l a) (hc:SpOk l c):SpOk l (oWR nr d a c):= by
 have h:=oWs d ha hc;cases d<;>exact ⟨h.ep,h.eq,h.es0,h.esN⟩
lemma oWs2 (d:Bool) (a c:W):(opW d a c).s=op d a.s c.s:=oWRs 0 d a c
lemma oWRo {P:List ℕ} {a c:W} (nr:ℕ) (d:Bool) (ha:WOk P a) (hc:WOk P c):WOk P (oWR nr d a c):= by
 cases d
 . refine ⟨isPk_or ha.pa hc.pa,isPk_and ha.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   . have h:(a.a|||c.a).testBit (5*j)=true:=h
     rw [Nat.testBit_or,Bool.or_eq_true] at h
     rw [oWRs nr,and_op]
     rcases h with h|h
     . rw [ha.ca j hj h];simp [op]
     . rw [hc.ca j hj h];simp [op]
   . have h:(a.b&&&c.b).testBit (5*j)=true:=h
     rw [Nat.testBit_and,Bool.and_eq_true] at h
     rw [oWRs nr,and_op,ha.cb j hj h.1,hc.cb j hj h.2,op_self]
 . refine ⟨isPk_and ha.pa,isPk_or ha.pb hc.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   . have h:(a.a&&&c.a).testBit (5*j)=true:=h
     rw [Nat.testBit_and,Bool.and_eq_true] at h
     rw [oWRs nr,and_op,ha.ca j hj h.1,hc.ca j hj h.2,op_self]
   . have h:(a.b|||c.b).testBit (5*j)=true:=h
     rw [Nat.testBit_or,Bool.or_eq_true] at h
     rw [oWRs nr,and_op]
     rcases h with h|h
     . rw [ha.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp [op]
     . rw [hc.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp [op]
lemma opW_ok {P:List ℕ} {a c:W} (d:Bool) (ha:WOk P a) (hc:WOk P c):WOk P (opW d a c):=oWRo 0 d ha hc
lemma op_good {l x y:ℕ} (d:Bool) (hx:Good l x) (hy:Good l y):Good l (op d x y):= by
 refine ⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
 . rw [opB,opB,hx.1 i j h h1 h2,hy.1 i j h h1 h2]
 . rw [opB,opB,hx.2 i j h h1 h2,hy.2 i j h h1 h2]
lemma fl_and {P:List ℕ} {a c:W} (ha:WOk P a):a.c&&&c.c=pk P.length (λ j=>fl a j*fl c j):= by
 rw [pk_of (isPk_and (y:=c.c) ha.pc)]
 refine pCg λ j _=>?_
 rw [Nat.testBit_and];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma fl_pk {P:List ℕ} {a:W} (ha:WOk P a):a.c=pk P.length (fl a):=pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hb:Bi R d' a.s c.s S S')
 (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v) (hka:ka=decide (a.s∈S')) (hkc:kc=decide (c.s∈S'))
 (hsh:Shp (opW d' a c) a c v ka kc r) :
 StOk P T l k (z+(a.c&&&c.c)-(opW d' a c).c-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' ∧
 (∀da dc:Bool,(da=false -> ka=true) -> (dc=false -> kc=true) →
  Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true):= by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hab:a.s≠c.s:=hb.1
 have hfr:=hb.fresh hl hm.2
 have hfS:(opW d' a c).s∉S:= by rw [oWs2];exact λ h=>hfr (sC _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc
 have wo:=opW_ok d' wa wc
 have hrep:Rep r S':= by
  refine hsh.rep hs.rep ha hc hab hfS λ x=>?_
  obtain ⟨_,U,e1,e2,_⟩:=hb
  rw [oWs2] at hfS ⊢
  rw [e2,Finset.mem_insert]
  constructor
  . rintro (h|h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_,?_⟩
      . rintro rfl;rw [hka,e2];simp [h]
      . rintro rfl;rw [hkc,e2];simp [h]
  . rintro (h|⟨h,f1,f2⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h|h|h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . have:=f2 h;rw [hkc,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hwok:∀w∈r,WOk P w:=λ w hw=>(hsh.mem hw).elim (λ e=>e▸wo) (hs.wok w)
 have hgood:∀w∈r,Good l w.s:=λ w hw=>by
  rcases hsh.mem hw with rfl|h
  . rw [oWs2];exact op_good _ (hs.good a ha) (hs.good c hc)
  . exact hs.good w h
 let b':ℕ -> ℕ:=λ j=>b j-max (fl a j) (fl c j)
 have hcl':Cl P T k b' S':= by
  intro j hj q hq hsol
  have hl1:=hle j hj
  have h2:=cnt_two ha hc hs.rep.1 hab j
  simp only [b'] at hq
  by_cases hkill:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  . refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤max (fl a j) (fl c j):= by
     rcases hkill with h|h<;>simp [fl,h]
    have:=flL a j;have:=flL c j;omega
  . push Not at hkill
    refine hcl j hj (q+1) ?_ (hb.im hsol)
    have e1:fl a j=0:= by simp [fl,hkill.1]
    have e2:fl c j=0:= by simp [fl,hkill.2]
    rw [e1,e2] at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2
 have hle':=cLe X hrep hwok hcl' hmin hk
 have num:∀j < P.length,1≤16+b j-cnt v j+fl a j*fl c j∧fl (opW d' a c) j≤1 ∧
  16≤16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j∧16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j < 32 ∧
  16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j-(bif ka then fl a j else 0)-(bif kc then fl c j else 0)=16+b' j-cnt r j:= by
  intro j hj
  have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_two ha hc hs.rep.1 hab j;have q4:=hb15 j hj
  have q5:=hsh.cnt j;have q6:=flL a j;have q7:=flL c j;have q8:=flL (opW d' a c) j
  simp only [b'] at q2 ⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1:z+(a.c&&&c.c)-(opW d' a c).c=pk P.length (λ j=>16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j):= by
  rw [hz,fl_and wa,fl_pk wo,pk_add,pSb]
  intro j hj;have:=num j hj;omega
 have hspok:∀w∈r,SpOk l w:=λ w hw=>by
  rcases hsh.mem hw with rfl|hw;exact oWs d' (hs.spok a ha) (hs.spok c hc);exact hs.spok w hw
 refine ⟨⟨hrep,hwok,hgood,hspok,b',λ j hj=>?_,hcl',?_⟩,?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . rw [e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):= by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):= by
    cases kc
    . simp [pk]
    . exact fl_pk wc
   have le1:∀j,(bif ka then fl a j else 0)≤1:=λ j=>by cases ka<;>simp [flL]
   have le2:∀j,(bif kc then fl c j else 0)≤1:=λ j=>by cases kc<;>simp [flL]
   rw [ea,ec,pSb,pSb]
   . exact pCg λ j hj=>(num j hj).2.2.2.2
   . intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   . intro j hj;have:=num j hj;have:=le1 j;omega
 . intro da dc hda hdc
   have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):= by cases da with|false=>exact fl_pk wa|true=>simp [pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):= by cases dc with|false=>exact fl_pk wc|true=>simp [pk]
   rw [e1,e2,e3,pSb,pSb,nl,X.hg,pk_guard];· simp
   . intro j hj;have q2:=hle' j hj;have q4:=hb15 j hj;have q6:=flL a j;have q7:=flL c j
     have hn:=num j hj;simp only [b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn ⊢<;>omega
   . intro j hj;have:=num j hj;have:=flL a j;have:=flL c j;cases da<;>cases dc<;>simp<;>omega
   . intro j hj;have:=num j hj;have:=flL a j;cases da<;>simp<;>omega
lemma drop_ok {k' t:ℕ} {v:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {i:ℕ} (hr:Rep v S)
 (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S')
 (ha:a∈v) (hk:a.s∉S')
 (hu:(Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i=true) :
 bif d' then c.s.testBit (NN+i)=false else c.s.testBit i=true:= by
 obtain ⟨hli,u1,u2⟩:=uq_of hr ha hu
 obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
 obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
 have hac:c.s≠a.s:=hb.1.symm
 have hsub:=hb.sub.2.2 hw
 rw [Finset.mem_insert] at hsub
 have hg:sepb NN (pos' t) (op d' a.s c.s) i=true:= by
  rcases hsub with rfl|h
  . exact hs
  . have:=u2 w h (λ e=>hk (e▸hw))
    rw [this] at hs;simp at hs
 have hcn:=u2 c.s hb.sub.2.1 hac
 revert hg hcn u1
 unfold sepb;simp only [opB]
 cases pos' t<;>cases d'<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
lemma tGs (d:Bool) (l:ℕ) (v:List W) (i:ℕ) (hl:l.testBit i=false) :
 ∀a b,a.testBit i=false -> b.testBit i=false -> (tGo d l v a b).testBit i=false:= by
 induction v with
 | nil=>intro a b _ hb;exact hb
 | cons w v ih =>
  intro a b ha hb
  change (tGo d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false
  have hsp:(sp d l w.s).testBit i=false:= by rw [spB,hl];rfl
  exact ih _ _ (by simp [no,ha,hsp]) (by simp [no,nl,hb,ha])
def mkx (d:Bool) (l o:ℕ) (w:W):X:=⟨w,w.s,w.p,w.q,Nat.land (sp d l w.s) o⟩
lemma mXo {d:Bool} {l o:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) :
 mkX d l o v=v.map (mkx d l o):= by
 induction v with
 | nil=>rfl
 | cons w t ih =>
  change ⟨w,w.s,w.p,w.q,Nat.land (spW d w) o⟩ :: mkX d l o t=mkx d l o w :: t.map (mkx d l o)
  rw [ih (λ u hu=>hv u (by simp [hu])),spW_eq (hv w (by simp))];rfl
lemma mkX_eq {d:Bool} {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) :
 mkX d l (wW0 d l v) v=v.map (mkx d l (wst d l v)):= by
 rw [wWe hv];exact mXo hv
lemma f2N {l o:ℕ} {w:W} (hw:SpOk l w) (h0:Nat.beq (Nat.land w.sp0 o) 0=true) :
 Nat.add (Nat.land w.spN o) AA=flag2 true l o w:= by
 have he0:Nat.land (sp false l w.s) o=0:= by rw [← hw.es0];exact Nat.eq_of_beq_eq_true h0
 unfold flag2;dsimp only;rw [he0,Nat.beq_refl];dsimp only;unfold flag
 congr 1;rw [← spW_eq hw true]
 apply Nat.eq_of_testBit_eq;intro i
 have b0:=congrArg (λ n=>n.testBit i) he0;rw [← hw.es0] at b0
 simp only [spW,nl,no,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] at b0 ⊢
 cases hb0:w.sp0.testBit i<;>cases hb1:w.spN.testBit i<;>cases ho:o.testBit i<;>simp_all
lemma fWe {d:Bool} {l o:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) :
 fLW d o v=(v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))).map (λ w=>flag2 d l o w):= by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=hv w (by simp)
  have ih':=ih (λ u hu=>hv u (by simp [hu]))
  change Bool.rec (motive:=λ _=>List Nat) (Nat.add (Nat.land w.sp0 o) AA :: fLW d o v)
   (Bool.rec (motive:=λ _=>List Nat) (fLW d o v)
    (Bool.rec (motive:=λ _=>List Nat) (Nat.add (Nat.land w.spN o) AA :: fLW d o v) (fLW d o v) (Nat.beq (Nat.land w.spN o) 0)) d)
   (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw [ih']
  cases h0:Nat.beq (Nat.land w.sp0 o) 0 with
  | false =>
   simp only [List.filter_cons,h0,Bool.not_false,Bool.true_or,Bool.cond_true,List.map_cons]
   congr 1;dsimp only;unfold flag2;dsimp only;rw [← hw.es0,h0];cases d<;>rfl
  | true =>
   cases d with
   | false=>simp only [List.filter_cons,h0,Bool.not_true,Bool.false_and,Bool.or_self,Bool.cond_false];rfl
   | true =>
    cases h1:Nat.beq (Nat.land w.spN o) 0 with
    | true=>simp only [List.filter_cons,h0,h1,Bool.not_true,Bool.and_false,Bool.or_self,Bool.cond_false];rfl
    | false =>
     simp only [List.filter_cons,h0,h1,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_or,Bool.cond_true,List.map_cons]
     congr 1;exact f2N hw h0
lemma rWf {d:Bool} {l o:ℕ} {v:List W} {m:List ℕ} (hv:∀w∈v,SpOk l w)
 (hr:v.Pairwise (λ a b=>hit (flag d l o b) (flag d l o a)=false))
 (hm:∀f∈m,∀w∈v,hit f (flag d l o w)=false) :
 rUW d o v m=false:= by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw [List.pairwise_cons] at hr
  have hw:=hv w (by simp)
  have hv':∀u∈v,SpOk l u:=λ u hu=>hv u (by simp [hu])
  change Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool) (rUW d o v (Nat.add (Nat.land (spW d w) o) AA :: m)) true (hits (Nat.add (Nat.land (spW d w) o) AA) m))
   (rUW d o v m) (Nat.beq (Nat.land (spW d w) o) 0)=false
  cases hu:Nat.beq (Nat.land (spW d w) o) 0 with
  | true=>exact ih hv' hr.2 (λ f hf u hu'=>hm f hf u (by simp [hu']))
  | false =>
   have ef:Nat.add (Nat.land (spW d w) o) AA=flag d l o w:= by rw [spW_eq hw];rfl
   rw [ef,hits_false (λ f hf=>by rw [hit_symm];exact hm f hf w (by simp))]
   exact ih hv' hr.2 (λ f hf u hu'=>by
    simp only [List.mem_cons] at hf
    rcases hf with rfl|hf
    . rw [hit_symm];exact hr.1 u hu'
    . exact hm f hf u (by simp [hu']))
lemma htK {f:ℕ} {m:List ℕ} (h:hits f m=true):∃e∈m,hit f e=true:= by
 induction m with
 | nil=>simp [hits] at h
 | cons e m ih =>
  change (Bool.rec (motive:=λ _=>Bool) (hits f m) true (hit f e):Bool)=true at h
  cases h1:hit f e with
  | true=>exact ⟨e,by simp,h1⟩
  | false=>rw [h1] at h;obtain ⟨x,hx,hh⟩:=ih h;exact ⟨x,by simp [hx],hh⟩
lemma iNf {xs:List ℕ} (h:iN0 xs=false):xs≠[]:= by cases xs<;>simp [iN0] at h ⊢
lemma i1f {xs:List ℕ} (h:iL1 xs=false):2≤xs.length:= by
 rcases xs with _|⟨_,_|_⟩<;>simp [iL1,iN0] at h ⊢
lemma app_eq (x y:List ℕ):app x y=x ++ y:= by
 induction x with|nil=>rfl|cons a r ih=>change a :: app r y=a :: (r ++ y);rw [ih]
def CWo (F0:W -> ℕ) (col:ℕ -> ℕ) (c:Cm) (A B:List W):Prop :=
 c.a=A.map F0∧c.b=B.map F0 ∧
 (∃κ:ℕ,κ≤1∧(∀u∈A,col u.s=κ)∧(∀u∈B,col u.s=1-κ)) ∧
 (B=[] -> A.length=1) ∧
 (B≠[] -> (∀u∈A,∃v∈B,hit (F0 u) (F0 v)=true)∧(∀v∈B,∃u∈A,hit (F0 u) (F0 v)=true))
def CLo (F0:W -> ℕ) (r:List W) (col:ℕ -> ℕ) (cs:List Cm):Prop :=
 ∃ws:List (List W×List W),
  List.Forall₂ (λ c p=>CWo F0 col c p.1 p.2) cs ws ∧
  (ws.flatMap (λ p=>p.1 ++ p.2)).Nodup ∧
  (∀w∈ws.flatMap (λ p=>p.1 ++ p.2),w∈r)
lemma jRs {F0:W -> ℕ} {r:List W} {col:ℕ -> ℕ} {w:W}
 (hwc:col w.s≤1) (hwr:∀w'∈r,hit (F0 w) (F0 w')=true -> col w.s≠col w'.s) :
 ∀(cs:List Cm) (S O:List ℕ) (Q:List Cm) (A0 B0:List W) (wsC wsQ:List (List W×List W)),
 List.Forall₂ (λ c p=>CWo F0 col c p.1 p.2) cs wsC →
 List.Forall₂ (λ c p=>CWo F0 col c p.1 p.2) Q wsQ →
 S=A0.map F0 -> O=B0.map F0 →
 (∀u∈A0,col u.s=col w.s) -> (∀u∈B0,col u.s=1-col w.s) →
 w∈A0 -> (B0=[] -> A0=[w]) →
 (B0≠[] -> (∀u∈A0,∃v∈B0,hit (F0 u) (F0 v)=true)∧(∀v∈B0,∃u∈A0,hit (F0 u) (F0 v)=true)) →
 (A0 ++ B0 ++ wsC.flatMap (λ p=>p.1 ++ p.2) ++ wsQ.flatMap (λ p=>p.1 ++ p.2)).Nodup →
 (∀u∈A0 ++ B0,u∈w :: r) →
 (∀u∈wsC.flatMap (λ p=>p.1 ++ p.2),u∈r) →
 (∀u∈wsQ.flatMap (λ p=>p.1 ++ p.2),u∈r) →
 ∃cs',CLo F0 (w :: r) col cs'∧∀k,jRN k (F0 w) cs S O Q=k cs':= by
 classical
 intro cs;induction cs with
 | nil =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine ⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,hwc,hAc,hBc⟩,λ h=>by rw [hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,λ k=>rfl⟩
  . simpa [List.flatMap_cons,List.append_assoc] using hnd
  . intro u hu;simp only [List.flatMap_cons,List.mem_append] at hu
    rcases hu with (h|h)|h
    . exact hABr u (by simp [h])
    . exact hABr u (by simp [h])
    . exact List.mem_cons_of_mem _ (hQr u h)
 | cons c cs ih =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW with
  | cons hc0 hcsW =>
   rename_i p0 wsC
   rcases p0 with ⟨Ca,Cb⟩
   obtain ⟨hca,hcb,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩:=hc0
   have hCar:∀u∈Ca,u∈r:=λ u hu=>hCr u (by simp [List.flatMap_cons,hu])
   have hCbr:∀u∈Cb,u∈r:=λ u hu=>hCr u (by simp [List.flatMap_cons,hu])
   have hA_col:hits (F0 w) c.a=true -> ∃(k1:ℕ),∃u0∈Ca,hit (F0 w) (F0 u0)=true:= by
    intro h;rw [hca] at h;obtain ⟨e,he,hhit⟩:=htK h
    obtain ⟨u0,hu0,rfl⟩:=List.mem_map.1 he
    exact ⟨col u0.s,u0,hu0,hhit⟩
   have hB_col:hits (F0 w) c.b=true -> ∃(k2:ℕ),∃u0∈Cb,hit (F0 w) (F0 u0)=true:= by
    intro h;rw [hcb] at h;obtain ⟨e,he,hhit⟩:=htK h
    obtain ⟨u0,hu0,rfl⟩:=List.mem_map.1 he
    exact ⟨col u0.s,u0,hu0,hhit⟩
   have hstep:∀k,jRN k (F0 w) (c :: cs) S O Q =
    Bool.rec (motive:=λ _=>Nat)
     (Bool.rec (motive:=λ _=>Nat) (jRN k (F0 w) cs S O (c :: Q)) (jRN k (F0 w) cs (app c.a S) (app c.b O) Q) (hits (F0 w) c.b))
     (Bool.rec (motive:=λ _=>Nat) (jRN k (F0 w) cs (app c.b S) (app c.a O) Q) 0 (hits (F0 w) c.b)) (hits (F0 w) c.a):=λ _=>rfl
   set rest:=wsC.flatMap (λ p=>p.1 ++ p.2) ++ wsQ.flatMap (λ p=>p.1 ++ p.2)
   have hnd0:(A0 ++ B0 ++ Ca ++ Cb ++ rest).Nodup:= by simpa [rest,List.flatMap_cons,List.append_assoc] using hnd
   cases h1:hits (F0 w) c.a with
   | true =>
    obtain ⟨k1,u0,hu0,hwu0⟩:=hA_col h1
    have hκne:col w.s≠κ:= by have:=hwr u0 (hCar u0 hu0) hwu0;rwa [hκa u0 hu0] at this
    cases h2:hits (F0 w) c.b with
    | true =>
     obtain ⟨k2,u1,hu1,hwu1⟩:=hB_col h2
     have:=hwr u1 (hCbr u1 hu1) hwu1;rw [hκb u1 hu1] at this;omega
    | false =>
     have hperm1:(A0 ++ B0 ++ Ca ++ Cb ++ rest).Perm ((Cb ++ A0) ++ (Ca ++ B0) ++ rest):= by
      have p1:(A0 ++ B0 ++ Ca ++ Cb).Perm ((Cb ++ A0) ++ (Ca ++ B0)):= by
       rw [List.perm_iff_count];intro x;simp [List.count_append];omega
      exact p1.append_right rest
     have hnd':((Cb ++ A0) ++ (Ca ++ B0) ++ wsC.flatMap (λ p=>p.1 ++ p.2) ++ wsQ.flatMap (λ p=>p.1 ++ p.2)).Nodup:= by
      have:=hperm1.nodup_iff.1 hnd0;simpa [rest,List.append_assoc] using this
     obtain ⟨cs',hok,heq⟩:=ih (app c.b S) (app c.a O) Q (Cb ++ A0) (Ca ++ B0) wsC wsQ hcsW hqW
      (by rw [app_eq,hcb,hS,List.map_append]) (by rw [app_eq,hca,hO,List.map_append])
      (λ u hu=>by simp only [List.mem_append] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only [List.mem_append] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp [hwA])
      (λ hnil=>absurd (List.mem_append_left B0 hu0) (by rw [hnil];simp))
      (λ _=>⟨λ u hu=>by
       simp only [List.mem_append] at hu
       rcases hu with hu|hu
       . obtain ⟨v,hv,hhv⟩:=(hCab (List.ne_nil_of_mem hu)).2 u hu
         exact ⟨v,by simp [hv],by rwa [hit_symm]⟩
       . by_cases hB0:B0=[]
         . have huw:u=w:= by rw [hB0eq hB0] at hu;simpa using hu
           exact ⟨u0,by simp [hu0],huw▸hwu0⟩
         . obtain ⟨v,hv,hhv⟩:=(hAB hB0).1 u hu;exact ⟨v,by simp [hv],hhv⟩,
       λ v hv=>by
        simp only [List.mem_append] at hv
        rcases hv with hv|hv
        . by_cases hCb:Cb=[]
          . have hCa1:=hCb0 hCb
            rcases Ca with _|⟨x,_|_⟩
            . simp at hCa1
            . have hvx:v=x:= by simpa using hv
              have hu0x:u0=x:= by simpa using hu0
              exact ⟨w,by simp [hwA],by rw [hvx,← hu0x];exact hwu0⟩
            . simp at hCa1
          . obtain ⟨u,hu,hhu⟩:=(hCab hCb).1 v hv
            exact ⟨u,by simp [hu],by rwa [hit_symm]⟩
        . obtain ⟨u,hu,hhu⟩:=(hAB (List.ne_nil_of_mem hv)).2 v hv
          exact ⟨u,by simp [hu],hhu⟩⟩)
      hnd'
      (λ u hu=>by simp only [List.mem_append] at hu;rcases hu with (h|h)|(h|h);exact List.mem_cons_of_mem _ (hCbr u h);exact hABr u (by simp [h]);exact List.mem_cons_of_mem _ (hCar u h);exact hABr u (by simp [h]))
      (λ u hu=>hCr u (by simp [List.flatMap_cons,hu])) hQr
     exact ⟨cs',hok,λ k=>by rw [hstep,h1,h2];exact heq k⟩
   | false =>
    cases h2:hits (F0 w) c.b with
    | true =>
     obtain ⟨k2,u0,hu0,hwu0⟩:=hB_col h2
     have hCbne:Cb≠[]:=List.ne_nil_of_mem hu0
     have hκeq:col w.s=κ:= by have:=hwr u0 (hCbr u0 hu0) hwu0;rw [hκb u0 hu0] at this;omega
     have hperm2:(A0 ++ B0 ++ Ca ++ Cb ++ rest).Perm ((Ca ++ A0) ++ (Cb ++ B0) ++ rest):= by
      have p2:(A0 ++ B0 ++ Ca ++ Cb).Perm ((Ca ++ A0) ++ (Cb ++ B0)):= by
       rw [List.perm_iff_count];intro x;simp [List.count_append];omega
      exact p2.append_right rest
     have hnd':((Ca ++ A0) ++ (Cb ++ B0) ++ wsC.flatMap (λ p=>p.1 ++ p.2) ++ wsQ.flatMap (λ p=>p.1 ++ p.2)).Nodup:= by
      have:=hperm2.nodup_iff.1 hnd0;simpa [rest,List.append_assoc] using this
     obtain ⟨cs',hok,heq⟩:=ih (app c.a S) (app c.b O) Q (Ca ++ A0) (Cb ++ B0) wsC wsQ hcsW hqW
      (by rw [app_eq,hca,hS,List.map_append]) (by rw [app_eq,hcb,hO,List.map_append])
      (λ u hu=>by simp only [List.mem_append] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only [List.mem_append] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hBc u hu)
      (by simp [hwA])
      (λ hnil=>absurd (List.mem_append_left B0 hu0) (by rw [hnil];simp))
      (λ _=>⟨λ u hu=>by
       simp only [List.mem_append] at hu
       rcases hu with hu|hu
       . obtain ⟨v,hv,hhv⟩:=(hCab hCbne).1 u hu;exact ⟨v,by simp [hv],hhv⟩
       . by_cases hB0:B0=[]
         . have huw:u=w:= by rw [hB0eq hB0] at hu;simpa using hu
           exact ⟨u0,by simp [hu0],huw▸hwu0⟩
         . obtain ⟨v,hv,hhv⟩:=(hAB hB0).1 u hu;exact ⟨v,by simp [hv],hhv⟩,
       λ v hv=>by
        simp only [List.mem_append] at hv
        rcases hv with hv|hv
        . obtain ⟨u,hu,hhu⟩:=(hCab hCbne).2 v hv;exact ⟨u,by simp [hu],hhu⟩
        . obtain ⟨u,hu,hhu⟩:=(hAB (List.ne_nil_of_mem hv)).2 v hv;exact ⟨u,by simp [hu],hhu⟩⟩)
      hnd'
      (λ u hu=>by simp only [List.mem_append] at hu;rcases hu with (h|h)|(h|h);exact List.mem_cons_of_mem _ (hCar u h);exact hABr u (by simp [h]);exact List.mem_cons_of_mem _ (hCbr u h);exact hABr u (by simp [h]))
      (λ u hu=>hCr u (by simp [List.flatMap_cons,hu])) hQr
     exact ⟨cs',hok,λ k=>by rw [hstep,h1,h2];exact heq k⟩
    | false =>
     have hperm3:(A0 ++ B0 ++ Ca ++ Cb ++ rest).Perm (A0 ++ B0 ++ wsC.flatMap (λ p=>p.1 ++ p.2) ++ (Ca ++ Cb) ++ wsQ.flatMap (λ p=>p.1 ++ p.2)):= by
      rw [List.perm_iff_count];intro x;simp [rest,List.count_append];omega
     have hnd':(A0 ++ B0 ++ wsC.flatMap (λ p=>p.1 ++ p.2) ++ ((Ca,Cb) :: wsQ).flatMap (λ p=>p.1 ++ p.2)).Nodup:= by
      have:=hperm3.nodup_iff.1 hnd0;simpa [List.flatMap_cons,List.append_assoc] using this
     obtain ⟨cs',hok,heq⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨hca,hcb,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB hnd' hABr
      (λ u hu=>hCr u (by simp [List.flatMap_cons,hu]))
      (λ u hu=>by simp only [List.flatMap_cons,List.mem_append] at hu;rcases hu with (h|h)|h;exact hCar u h;exact hCbr u h;exact hQr u h)
     exact ⟨cs',hok,λ k=>by rw [hstep,h1,h2];exact heq k⟩
lemma bRs {F0:W -> ℕ} {col:ℕ -> ℕ}:∀(v r:List W) (cs:List Cm),
 (∀w∈v,col w.s≤1) -> CLo F0 r col cs →
 (v ++ r).Nodup →
 (∀w∈v,∀w'∈r,hit (F0 w) (F0 w')=true -> col w.s≠col w'.s) →
 v.Pairwise (λ a b=>hit (F0 b) (F0 a)=true -> col b.s≠col a.s) →
 ∃cs',CLo F0 (v ++ r) col cs'∧bRN (v.map F0) cs=(bif sNG cs' false then 1 else 2):= by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact ⟨cs,hok,by simp only [List.map_nil,bRN];cases sNG cs false<;>rfl⟩
 | cons w v ih =>
  intro r cs h1 hok hnd h3 h4
  rw [List.pairwise_cons] at h4
  obtain ⟨ws,hcw,hwsnd,hwsr⟩:=hok
  have hnd_vr:w∉v∧w∉r∧(v ++ r).Nodup:= by
   have h1':=List.nodup_cons.1 hnd
   exact ⟨λ hv=>h1'.1 (List.mem_append_left r hv),λ hr=>h1'.1 (List.mem_append_right v hr),h1'.2⟩
  have hw_not_ws:w∉ws.flatMap (λ p:List W×List W=>p.1 ++ p.2):=λ h=>hnd_vr.2.1 (hwsr w h)
  have hnd_j:([w] ++ [] ++ ws.flatMap (λ p:List W×List W=>p.1 ++ p.2) ++ ([]:List (List W×List W)).flatMap (λ p:List W×List W=>p.1 ++ p.2)).Nodup:= by
   simpa using List.nodup_cons.2 ⟨hw_not_ws,hwsnd⟩
  obtain ⟨cs1,hok1,heq1⟩:=jRs (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
   cs [F0 w] [] [] [w] [] ws [] hcw List.Forall₂.nil rfl rfl
   (by simp) (by simp) (by simp) (λ _=>rfl) (by simp) hnd_j (by simp) hwsr (by simp)
  have hnd2:(v ++ (w :: r)).Nodup:=(List.perm_middle (l₁:=v) (l₂:=r) (a:=w)).symm.nodup_iff.1 hnd
  obtain ⟨cs2,hok2,heq2⟩:=ih (w :: r) cs1 (λ x hx=>h1 x (by simp [hx])) hok1 hnd2
   (λ x hx w' hw'=>by
    simp only [List.mem_cons] at hw';rcases hw' with rfl|hw'
    . exact h4.1 x hx
    . exact h3 x (by simp [hx]) w' hw') h4.2
  obtain ⟨ws2,hcw2,hndws2,hmem2⟩:=hok2
  refine ⟨cs2,⟨ws2,hcw2,hndws2,λ u hu=>by
   have:=hmem2 u hu;simp only [List.mem_append,List.mem_cons] at this ⊢
   rcases this with h|rfl|h;exact Or.inl (Or.inr h);exact Or.inl (Or.inl rfl);exact Or.inr h⟩,?_⟩
  change jRN (bRN (v.map F0)) (F0 w) cs [F0 w] [] []=_
  rw [heq1,heq2]
lemma sCEa {F0:W -> ℕ} {col:ℕ -> ℕ} {c:Cm} {A B:List W}
 (hok:CWo F0 col c A B) (hB:B≠[]) (wa:W) (hnot:wa∉A ++ B) :
 ∃p q:W,p∈A ++ B∧q∈A ++ B∧p≠q∧p≠wa∧q≠wa∧hit (F0 p) (F0 q)=true:= by
 obtain ⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=hok
 obtain ⟨y,hy⟩:=List.exists_mem_of_ne_nil B hB
 obtain ⟨x,hx,hxy⟩:=(hAB hB).2 y hy
 have hne:x≠y:=λ e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw [e] at h1;omega
 exact ⟨x,y,by simp [hx],by simp [hy],hne,λ e=>hnot (by simp [e▸hx]),λ e=>hnot (by simp [e▸hy]),hxy⟩
lemma sCE2 {F0:W -> ℕ} {col:ℕ -> ℕ} {c:Cm} {A B:List W}
 (hok:CWo F0 col c A B) (hnd:(A ++ B).Nodup) (hA2:2≤A.length) (hB2:2≤B.length) (wa:W) :
 ∃p q:W,p∈A ++ B∧q∈A ++ B∧p≠q∧p≠wa∧q≠wa∧hit (F0 p) (F0 q)=true:= by
 obtain ⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=hok
 have hBne:B≠[]:= by intro e;rw [e] at hB2;simp at hB2
 have hndA:A.Nodup:=(List.nodup_append.1 hnd).1
 have hndB:B.Nodup:=(List.nodup_append.1 hnd).2.1
 have hdisj:∀x∈A,x∉B:=λ x hx hB=>(List.nodup_append.1 hnd).2.2 x hx x hB rfl
 by_cases hwa:wa∈A
 . rcases A with _|⟨x1,_|⟨x2,At⟩⟩
   . simp at hA2
   . simp at hA2
   . have h12:x1≠x2:=λ e=>(List.nodup_cons.1 hndA).1 (by simp [e])
     obtain ⟨x,hx,hxw⟩:∃x∈x1 :: x2 :: At,x≠wa:= by
      by_cases h:x1=wa;exact ⟨x2,by simp,λ e=>h12 (h.trans e.symm)⟩;exact ⟨x1,by simp,h⟩
     obtain ⟨y,hy,hxy⟩:=(hAB hBne).1 x hx
     exact ⟨x,y,List.mem_append_left _ hx,List.mem_append_right _ hy,λ e=>hdisj x hx (e▸hy),hxw,λ e=>hdisj wa hwa (e▸hy),hxy⟩
 . rcases B with _|⟨y1,_|⟨y2,Bt⟩⟩
   . simp at hB2
   . simp at hB2
   . have h12:y1≠y2:=λ e=>(List.nodup_cons.1 hndB).1 (by simp [e])
     obtain ⟨y,hy,hyw⟩:∃y∈y1 :: y2 :: Bt,y≠wa:= by
      by_cases h:y1=wa;exact ⟨y2,by simp,λ e=>h12 (h.trans e.symm)⟩;exact ⟨y1,by simp,h⟩
     obtain ⟨x,hx,hxy⟩:=(hAB hBne).2 y hy
     exact ⟨x,y,List.mem_append_left _ hx,List.mem_append_right _ hy,λ e=>hdisj x hx (e▸hy),λ e=>hwa (e▸hx),hyw,hxy⟩
lemma sNGf {F0:W -> ℕ} {r:List W} {col:ℕ -> ℕ} :
 ∀(cs:List Cm) (ws:List (List W×List W)) (s:Bool) (wa:W),
 List.Forall₂ (λ c p=>CWo F0 col c p.1 p.2) cs ws →
 (ws.flatMap (λ p=>p.1 ++ p.2)).Nodup →
 (∀w∈ws.flatMap (λ p=>p.1 ++ p.2),w∈r) →
 (s=true -> ∃c0 A0 B0,CWo F0 col c0 A0 B0∧B0≠[]∧(∀u∈A0 ++ B0,u∈r)∧(∀u∈A0 ++ B0,u∉ws.flatMap (λ p=>p.1 ++ p.2))) →
 sNG cs s=false →
 ∃p q:W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧hit (F0 p) (F0 q)=true:= by
 intro cs;induction cs with
 | nil=>intro _ s _ _ _ _ _ h;simp [sNG] at h
 | cons c cs ih =>
  intro ws s wa hcw hnd hr hs hst
  cases hcw with
  | cons hc0 hcsW =>
   rename_i p ws
   rcases p with ⟨A,B⟩
   rw [List.flatMap_cons] at hnd
   have hnd_sp:=List.nodup_append.1 hnd
   have hABr:∀u∈A ++ B,u∈r:=λ u hu=>hr u (by rw [List.flatMap_cons];exact List.mem_append_left _ hu)
   have hwsr:∀u∈ws.flatMap (λ p=>p.1 ++ p.2),u∈r:=λ u hu=>hr u (by rw [List.flatMap_cons];exact List.mem_append_right _ hu)
   have hdisjAB:∀u∈A ++ B,u∉ws.flatMap (λ p=>p.1 ++ p.2) :=
    λ u hu hmem=>hnd_sp.2.2 u hu u hmem rfl
   change (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (sNG cs true) (iL1 c.b)) (sNG cs true) (iL1 c.a))
     false s)
    (sNG cs s) (iN0 c.b):Bool)=false at hst
   cases hnil:iN0 c.b with
   | true =>
    rw [hnil] at hst
    exact ih ws s wa hcsW hnd_sp.2.1 hwsr (λ hs1=>by
     obtain ⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact ⟨c0,A0,B0,h1,h2,h3,λ u hu hmem=>h4 u hu (by rw [List.flatMap_cons];exact List.mem_append_right _ hmem)⟩) hst
   | false =>
    have hBne:B≠[]:= by intro e;have:=iNf hnil;rw [hc0.2.1,e] at this;exact this rfl
    rw [hnil] at hst
    cases s with
    | true =>
     obtain ⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases hwa0:wa∈A0 ++ B0
     . have hwa1:wa∉A ++ B:=λ h=>h4 wa hwa0 (by rw [List.flatMap_cons];exact List.mem_append_left _ h)
       obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sCEa hc0 hBne wa hwa1
       exact ⟨p,q,hABr p hp,hABr q hq,hpq,hpw,hqw,hh⟩
     . obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sCEa h1 h2 wa hwa0
       exact ⟨p,q,h3 p hp,h3 q hq,hpq,hpw,hqw,hh⟩
    | false =>
     dsimp only at hst
     cases ha1:iL1 c.a with
     | true =>
      rw [ha1] at hst
      exact ih ws true wa hcsW hnd_sp.2.1 hwsr (λ _=>⟨c,A,B,hc0,hBne,hABr,hdisjAB⟩) hst
     | false =>
      rw [ha1] at hst;dsimp only at hst
      cases hb1:iL1 c.b with
      | true =>
       rw [hb1] at hst
       exact ih ws true wa hcsW hnd_sp.2.1 hwsr (λ _=>⟨c,A,B,hc0,hBne,hABr,hdisjAB⟩) hst
      | false =>
       have hA2:2≤A.length:= by have:=i1f ha1;rw [hc0.1,List.length_map] at this;exact this
       have hB2:2≤B.length:= by have:=i1f hb1;rw [hc0.2.1,List.length_map] at this;exact this
       obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sCE2 hc0 hnd_sp.1 hA2 hB2 wa
       exact ⟨p,q,hABr p hp,hABr q hq,hpq,hpw,hqw,hh⟩
lemma oFe (u s':ℕ):oaF u s'=Nat.beq (Nat.xor (Nat.land u s') u) 0:= by
 unfold oaF;rw [bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=Nat.eq_of_beq_eq_true hu;subst e;simp [nl,nx]
 | false =>
  simp only [Bool.cond_false]
  cases h:Nat.beq (Nat.land u s') u with
  | true =>
   have e:u&&&s'=u:=Nat.eq_of_beq_eq_true h
   symm;change Nat.beq ((u&&&s')^^^u) 0=true;rw [e,Nat.xor_self];rfl
  | false =>
   symm;apply Bool.eq_false_iff.2;intro h0
   have e0:(u&&&s')^^^u=0:=Nat.eq_of_beq_eq_true h0
   have eq1:u&&&s'=u:= by
    apply Nat.eq_of_testBit_eq;intro i
    have:=congrArg (λ n=>n.testBit i) e0
    simp only [Nat.testBit_xor,Nat.zero_testBit] at this
    cases h1:(u&&&s').testBit i<;>cases h2:u.testBit i<;>simp_all
   rw [show Nat.land u s'=u from eq1,Nat.beq_refl] at h;simp at h
lemma oTe (u q':ℕ):oaT u q'=Nat.beq (Nat.land u q') 0:= by
 unfold oaT;rw [bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=Nat.eq_of_beq_eq_true hu;subst e;simp [nl]
 | false=>rfl
def mF (n e:ℕ):(W -> W -> Bool -> Bool -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> Bool) -> W -> W -> Bool -> Bool -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> Bool :=
 bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f:ℕ -> List W -> Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) (go:(X -> X -> Bool) -> List X -> Bool) :
 node f d l m g e n z v go=go (pair (mF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):= by
 rw [← mkX_eq hv];unfold node mF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma mFf {n e:ℕ} {h:W -> W -> Bool -> Bool -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> Bool} {a c:W} {da dc:Bool} {s p q x y:ℕ}
 (hf:mF n e h a c da dc s p q x y=false) (h0:¬ n≤e -> da=true∧dc=true) (h1:¬ n+1≤e -> da=true∨dc=true) :
 h a c da dc s p q x y=false:= by
 unfold mF at hf
 cases b1:Nat.ble n e with
 | false =>
  have:=h0 (λ h=>by rw [Nat.ble_eq_true_of_le h] at b1;simp at b1)
  rw [b1,this.1,this.2] at hf;rw [this.1,this.2];exact hf
 | true =>
  cases b2:Nat.ble (Nat.succ n) e with
  | false =>
   have:=h1 (λ h=>by rw [Nat.ble_eq_true_of_le h] at b2;simp at b2)
   rw [b1,b2] at hf
   rcases this with rfl|rfl
   . exact hf
   . cases da<;>exact hf
  | true=>rw [b1,b2] at hf;exact hf
def dfc (d d':Bool) (l o:ℕ) (a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
 else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma lsp {d:Bool} {l o:ℕ} {a c:W} (hc:SpOk l c) :
 Nat.land (Nat.land (sp d l a.s) o) c.p=Nat.land (Nat.land (sp d l a.s) o) c.s:= by
 rw [hc.ep];apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,spB,Nat.testBit_and];cases l.testBit i<;>simp
lemma lsq {d:Bool} {l o:ℕ} {a c:W} (hc:SpOk l c) :
 Nat.land (Nat.land (sp d l a.s) o) c.q=Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):= by
 rw [hc.eq];apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nsr,spB,Nat.testBit_and];cases l.testBit i<;>simp
lemma oFp {d:Bool} {l o:ℕ} {a c:W} (hc:SpOk l c) :
 oaF (Nat.land (sp d l a.s) o) c.p=oaF (Nat.land (sp d l a.s) o) c.s:= by
 unfold oaF;rw [lsp hc]
lemma oTq {d:Bool} {l o:ℕ} {a c:W} (hc:SpOk l c) :
 oaT (Nat.land (sp d l a.s) o) c.q=oaT (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):= by
 unfold oaT;rw [lsq hc]
lemma pF0 {h:W -> W -> Bool -> Bool -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> Bool} {d:Bool} {l o:ℕ} {a c:W}
 (ha:SpOk l a) (hc:SpOk l c)
 (hp:pair h (mkx d l o a) (mkx d l o c)=false) (d':Bool) :
 h a c (Nat.beq (dfc d d' l o a c) 0) (Nat.beq (dfc d d' l o c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false:= by
 simp only [pair,mkx,bR] at hp
 rw [Bool.cond_eq_ite] at hp
 split_ifs at hp with h1
 . cases d'
   . rw [Bool.not_eq_true,oFp hc,oFp ha,oFe,oFe] at h1;exact h1
   . rw [oTq hc,oTq ha,oTe,oTe] at hp;exact hp
lemma mRf {nr:ℕ} {f:ℕ -> List W -> Bool} {m g e n z:ℕ} {v r0:List W} {a c:W} {da dc:Bool} {d':Bool}
 (h:mR_ nr f m g e n z v a c da dc (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false)
 (ho0:(opW d' a c).s≠0) (ho1:(opW d' a c).s≠m)
 (hgb:Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true)
 (hins:∀h',ins (oWR nr d' a c) v h'=h' r0) :
 kids f g e n (z+(a.c&&&c.c)-(opW d' a c).c) a.c c.c a.s c.s da dc r0=false:= by
 have hb0:Nat.beq (opW d' a c).s 0=false:=Bool.eq_false_iff.2 λ h0=>ho0 (Nat.eq_of_beq_eq_true h0)
 have hb1:Nat.beq (opW d' a c).s m=false:=Bool.eq_false_iff.2 λ h1=>ho1 (Nat.eq_of_beq_eq_true h1)
 have heq:(⟨(opW d' a c).s,(opW d' a c).a,(opW d' a c).b,(opW d' a c).c,nr,(opW d' a c).p,(opW d' a c).q,Nat.xor (opW d' a c).p (Nat.land (opW d' a c).p (opW d' a c).q),Nat.xor (opW d' a c).q (Nat.land (opW d' a c).p (opW d' a c).q)⟩:W)=oWR nr d' a c:= by
  cases d'<;>rfl
 have hoc:Nat.lor (opW d' a c).a (opW d' a c).b=(opW d' a c).c:= by cases d'<;>rfl
 have hzb:(Bool.rec (motive:=λ _=>Nat) (Bool.rec (motive:=λ _=>Nat) (Nat.sub (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) a.c) c.c) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) a.c) dc) (Bool.rec (motive:=λ _=>Nat) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) c.c) (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) dc) da) =
  z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c):= by
  cases da<;>cases dc<;>simp
 unfold mR_ at h;simp only [hoc,hzb,bR] at h
 have hgb':Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true:=hgb
 rw [hgb'] at h;simp only [Bool.cond_true,hb0,hb1,Bool.cond_false] at h
 rw [heq,hins] at h;exact h
lemma mF0 {f:ℕ -> List W -> Bool} {m g e n z:ℕ} {v r0:List W} {a c:W} {da dc:Bool} {d':Bool}
 (h:mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false)
 (ho0:(opW d' a c).s≠0) (ho1:(opW d' a c).s≠m)
 (hgb:Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true)
 (hins:∀h',ins (opW d' a c) v h'=h' r0) :
 kids f g e n (z+(a.c&&&c.c)-(opW d' a c).c) a.c c.c a.s c.s da dc r0=false :=
 mRf h ho0 ho1 hgb hins
lemma kF0 {f:ℕ -> List W -> Bool} {g e n z x y a c:ℕ} {oa oc:Bool} {r0:List W}
 (h:kids f g e n z x y a c oa oc r0=false) :
 (oa=true -> oc=true -> rm a c r0 (f z)=false) ∧
 (oc=true -> n+1≤e -> Nat.beq (Nat.land (z-x) g) g=true -> rm1 c r0 (f (z-x))=false) ∧
 (oa=true -> n+1≤e -> chd f g (rm1 a r0) (z-y)=false) ∧
 (n+2≤e -> Nat.beq (Nat.land (z-x) g) g=true -> chd f g (λ h=>h r0) (z-x-y)=false):= by
 simp only [kids,bR] at h
 have b1:n+1≤e -> Nat.ble (Nat.succ n) e=true:=λ h=>Nat.ble_eq_true_of_le h
 have b2:n+2≤e -> Nat.ble (Nat.succ (Nat.succ n)) e=true:=λ h=>Nat.ble_eq_true_of_le h
 refine ⟨?_,?_,?_,?_⟩
 . intro h1 h2;subst h1 h2
   revert h;simp only [Bool.cond_true];cases rm a c r0 (f z)<;>simp
 . intro h1 h2 hg;subst h1;rw [b1 h2] at h
   have hg':Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg
   rw [hg'] at h;revert h;simp only [Bool.cond_true]
   cases rm1 c r0 (f (Nat.sub z x))<;>simp
 . intro h1 h2;subst h1;rw [b1 h2] at h
   cases hg':Nat.beq (Nat.land (Nat.sub z x) g) g<;>rw [hg'] at h<;>revert h<;>simp only [Bool.cond_true,Bool.cond_false]
   . cases chd f g (rm1 a r0) (Nat.sub z y)<;>simp
   . cases chd f g (rm1 a r0) (Nat.sub z y)<;>simp
 . intro h2 hg;rw [b1 (by omega),b2 h2] at h
   have hg':Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg
   rw [hg'] at h;revert h;simp only [Bool.cond_true]
   cases chd f g (λ h=>h r0) (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ -> ℕ} {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S) (hR:∀d a b,Al R d a b -> Al R' d a b):Live R' m T k t S:= by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R':ℕ -> ℕ} {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hR:∀d a b,Al R d a b -> Al R' d a b):Bi R' d a b S S':= by
 obtain ⟨hab,U,e1,e2,hal⟩:=h;exact ⟨hab,U,e1,e2,hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z:ℕ} {r:List W} {S:Finset ℕ} (hr:StOk P T l k z r S) (hm:Min R m T k' t S) (hk:k'≤k)
 (hn:r.length+t=k+1):rUW (pos' t) (wst (pos' t) l r) r []=false:= by
 cases hrect:rUW (pos' t) (wst (pos' t) l r) r [] with
 | false=>rfl
 | true =>
  exfalso
  have hs:=hm.size
  have hcard:=hr.rep.card
  have hpos:0 < S.card:=hm.1.pos
  have htight:S.card+t=k'+1:= by omega
  rw [rWf hr.spok] at hrect;· simp at hrect
  . have hnd:r.Pairwise (λ a b=>a.s≠b.s):=List.pairwise_map.1 hr.rep.1
    refine hnd.imp_of_mem λ {a b} ha hb' hab=>?_
    by_contra hhit
    rw [Bool.not_eq_false] at hhit
    obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec hhit
    have hu:∀w,∀i,(Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i=true -> AA.testBit i=true:= by
     intro w i hi
     simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true] at hi
     exact (X.lg i hi.1.1).2
    obtain ⟨i2,b1,b2,b3⟩:=flS segX_ok (hu b.s) hs1 x1
    obtain ⟨i1,a1,a2,a3⟩:=flS segX_ok (hu a.s) hs1 x2
    obtain ⟨j2,d1,d2,d3⟩:=flS segY_ok (hu b.s) hs2 y1
    obtain ⟨j1,c1,c2,c3⟩:=flS segY_ok (hu a.s) hs2 y2
    obtain ⟨l1,u1⟩:=uq_of hr.rep ha a3
    obtain ⟨l2,u2⟩:=uq_of hr.rep hb' b3
    obtain ⟨l3,u3⟩:=uq_of hr.rep ha c3
    obtain ⟨l4,u4⟩:=uq_of hr.rep hb' d3
    have g1:∀w∈S,w.testBit i1=w.testBit i2:= by
     intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
     exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
    have g2:∀w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):= by
     intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
     exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
    have ma:=hr.rep.mem.2 ⟨a,ha,rfl⟩
    have mb:=hr.rep.mem.2 ⟨b,hb',rfl⟩
    rcases Nat.eq_zero_or_pos t with rfl|htp
    . have hd':pos' 0=false:= by simp [pos']
      rw [hd'] at u1 u2 u3 u4
      exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
       ma mb hab g1 g2 u1 u2 u3 u4
    . have hd':pos' t=true:= by simp [pos',htp]
      rw [hd'] at u1 u2 u3 u4
      exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
       ma mb hab g1 g2 u1 u2 u3 u4
  . simp
lemma hit_ht {k z:ℕ} {r:List W} {S:Finset ℕ} {d:Bool} (hr:StOk P T l k z r S) {a b:W} (ha:a∈r) (hb:b∈r)
 (h:hit (flag2 d l (wst d l r) a) (flag2 d l (wst d l r) b)=true):Ht NN m T d S a.s b.s:= by
 obtain ⟨ua,pa,efa,hua⟩:=flag2_pol hr.rep ha
 obtain ⟨ub,pb,efb,hub⟩:=flag2_pol hr.rep hb
 rw [efa,efb] at h
 obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec h
 have hAa:∀i,ua.testBit i=true -> AA.testBit i=true:=λ i hi=>(X.lg i (hua i hi).1).2
 have hAb:∀i,ub.testBit i=true -> AA.testBit i=true:=λ i hi=>(X.lg i (hub i hi).1).2
 obtain ⟨i1,a1,a2,a3⟩:=flS segX_ok hAa hs1 x1
 obtain ⟨i2,b1,b2,b3⟩:=flS segX_ok hAb hs1 x2
 obtain ⟨j1,c1,c2,c3⟩:=flS segY_ok hAa hs2 y1
 obtain ⟨j2,d1,d2,d3⟩:=flS segY_ok hAb hs2 y2
 obtain ⟨l1,u1,p1⟩:=hua i1 a3
 obtain ⟨l2,u2,p2⟩:=hub i2 b3
 obtain ⟨l3,u3,p3⟩:=hua j1 c3
 obtain ⟨l4,u4,p4⟩:=hub j2 d3
 refine ⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw [p1,p3],by rw [p2,p4]⟩
 . intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
 . intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
lemma anyE_false:∀{m:List ℕ},m.Pairwise (λ p q=>hit p q=false) -> anyE m=false:= by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>
  intro h
  rw [List.pairwise_cons] at h
  change (Bool.rec (motive:=λ _=>Bool) (anyE t) true (hits f t):Bool)=false
  rw [bR,hits_false h.1,ih h.2];rfl
lemma fhit_eq (F:W -> ℕ) (f:ℕ) (t:List W):fhit f (t.map F)=(t.filter (λ q=>hit f (F q))).map F:= by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change (Bool.rec (motive:=λ _=>List ℕ) (fhit f (t.map F)) (F x :: fhit f (t.map F)) (hit f (F x)):List ℕ)=_
  rw [List.filter_cons]
  cases hit f (F x)<;>simp [ih]
lemma anyE_col {F:W -> ℕ} {col:ℕ -> ℕ} {v:List W} (hc:∀w∈v,col w.s≤0)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s)):anyE (v.map F)=false:= by
 refine anyE_false ?_
 rw [List.pairwise_map]
 refine hp.imp_of_mem λ {a b} ha hb h=>?_
 cases hh:hit (F a) (F b)
 . rfl
 . exfalso;have:=h hh;have:=hc a ha;have:=hc b hb;omega
lemma clq_step {f_rec g:List ℕ -> Bool} {c:ℕ}
 (hf0:f_rec []=false)
 (hfc:∀a t,f_rec (a :: t)=false∨f_rec (a :: t)=Bool.rec (motive:=λ _=>Bool) (f_rec t) true (g (fhit a t)))
 (hg:∀{F:W -> ℕ} {col:ℕ -> ℕ} {v:List W},(∀w∈v,col w.s≤c) →
  v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s) -> g (v.map F)=false)
 {F:W -> ℕ} {col:ℕ -> ℕ}:∀{v:List W},(∀w∈v,col w.s≤c+1) →
 v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s) →
 f_rec (v.map F)=false:= by
 intro v
 induction v with
 | nil=>intros;exact hf0
 | cons w t ih =>
  intro hc hp
  rw [List.pairwise_cons] at hp
  rcases hfc (F w) (t.map F) with h0|h1
  . exact h0
  . rw [List.map_cons,h1,bR,fhit_eq]
    have hsub:g ((t.filter (λ q=>hit (F w) (F q))).map F)=false:= by
     let col':ℕ -> ℕ:=λ x=>if col x < col w.s then col x else col x-1
     refine hg (col:=col') ?_ ?_
     . intro u hu;rw [List.mem_filter] at hu
       have h0:=hc w (by simp);have h1:=hc u (by simp [hu.1]);have h2:=hp.1 u hu.1 hu.2
       dsimp only [col'];split_ifs<;>omega
     . refine (hp.2.sublist List.filter_sublist).imp_of_mem λ {a b} ha hb hab hh=>?_
       rw [List.mem_filter] at ha hb
       have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh
       dsimp only [col'];split_ifs<;>omega
    rw [hsub,Bool.cond_false]
    exact ih (λ u hu=>hc u (by simp [hu])) hp.2
lemma clq3_col {F:W -> ℕ} {col:ℕ -> ℕ} {v:List W} (hc:∀w∈v,col w.s≤1)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s)):clq3 (v.map F)=false :=
 clq_step (c:=0) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>anyE_col h1 h2) hc hp
lemma clq4_col {F:W -> ℕ} {col:ℕ -> ℕ} {v:List W} (hc:∀w∈v,col w.s≤2)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s)):clq4 (v.map F)=false :=
 clq_step (c:=1) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>clq3_col h1 h2) hc hp
lemma clq5_col {F:W -> ℕ} {col:ℕ -> ℕ} {v:List W} (hc:∀w∈v,col w.s≤3)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s)):clq5 (v.map F)=false :=
 clq_step (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (λ h1 h2=>clq4_col h1 h2) hc hp
lemma clq6_col {F:W -> ℕ} {col:ℕ -> ℕ} {v:List W} (hc:∀w∈v,col w.s≤4)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s)):clq6 (v.map F)=false :=
 clq_step (c:=3) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (λ h1 h2=>clq5_col h1 h2) hc hp
def NK (R:ℕ -> ℕ) (m T k' t:ℕ) (S:Finset ℕ):Prop :=
 (∀d a b S1 k0,k'=k0+1 -> Bi R d a b S S1 -> Live R m T k0 t S1 -> S1.card < S.card) ∧
 ∀a S1 k0 t0,k'=k0+1 -> t=t0+1 -> Un m a S S1 -> Live R m T k0 t0 S1 -> S1.card≤S.card
lemma Rep.nodup {v:List W} {S:Finset ℕ} (h:Rep v S):v.Nodup:=List.Nodup.of_map _ h.1
lemma nka {R:ℕ -> ℕ} {m T k' t:ℕ} {S:Finset ℕ} (hm:Min R m T k' t S)
 (hx:k'≤S.card+t)
 (av:∀a:ℕ,a∈S -> ∃p q:ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q):NK R m T k' t S:= by
 have he:∀t',pos' t=true∨t=t' -> pos' t=true∨t'=0:= by
  intro t' h;rcases h with h|h;exact Or.inl h;subst h
  rcases Nat.eq_zero_or_pos t with h|h;exact Or.inr h;exact Or.inl (by simp [pos',h])
 have kb:∀d a b S1 k0,k'=k0+1 -> Bi R d a b S S1 -> Live R m T k0 t S1 -> ∀U,S=insert a (insert b U) -> S1=insert (op d a b) U -> a∈U -> b∉U -> False:= by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
  have hab:=hb.1
  have hfS:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (sC _ _ (by simpa using h))
  have hf:op d a b∉U:=λ h=>hfS (by simp [h])
  have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp [ha])
  obtain ⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
  rw [Finset.card_insert_of_notMem hf] at h1
  rw [eS,Finset.card_insert_of_notMem hbU] at hx
  obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
  have:=ht_bi hab (Or.inr rfl) hl hp hq (λ e=>absurd e hpa) (λ _=>hbU) (λ e=>absurd e hqa) (λ _=>hbU) hh
  have m1:=phi_mem (g:=op d a b) hp;have m2:=phi_mem (g:=op d a b) hq
  have hne:(if p=a∨p=b then op d a b else p)≠(if q=a∨q=b then op d a b else q):= by
   simp only [hpa,hqa,false_or]
   have h1':p=b∨p∈U:=Finset.mem_insert.1 ((Finset.mem_insert.1 hp).resolve_left hpa)
   have h2':q=b∨q∈U:=Finset.mem_insert.1 ((Finset.mem_insert.1 hq).resolve_left hqa)
   split_ifs with r s s
   . exact absurd (r.trans s.symm) hpq
   . intro e;exact hf (e▸h2'.resolve_left s)
   . intro e;exact hf (e▸h1'.resolve_left r)
   . exact hpq
  have k1:=h3 _ m1 _ m2 hne this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 . intro d a b S1 k0 hk' hb hl;by_contra hc
   obtain ⟨hab,U,e1,e2,hal⟩:=id hb
   have hfS:op d a b∉S:=λ h=>hb.fresh hl (by rw [← hk'];exact hm.2) (sC _ _ (by simpa using h))
   have hf:op d a b∉U:=λ h=>hfS (by rw [e1];simp [h])
   have hs1:=(hb.min hl (by rw [← hk'];exact hm.2)).size.1
   have hcS1:S1.card=U.card+1:= by rw [e2,Finset.card_insert_of_notMem hf]
   by_cases ha:a∈U
   . by_cases hbU:b∈U
     . have:S=U:= by rw [e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem ha]
       rw [this] at hx;omega
     . exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
   . by_cases hbU:b∈U
     . exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1,Finset.insert_comm]) (by rw [e2,opC]) hbU ha
     . have:S.card=U.card+2:= by rw [e1,Finset.card_insert_of_notMem (by simp [hab,ha]),Finset.card_insert_of_notMem hbU]
       omega
 . rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc
   obtain ⟨U,rfl,rfl⟩:=id hu
   have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (sC _ _ (by simp [h]))
   have ha:a∈U:= by by_contra ha;rw [Finset.card_insert_of_notMem hf,Finset.card_insert_of_notMem ha] at hc;omega
   have eS:insert a U=U:=Finset.insert_eq_of_mem ha
   obtain ⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (Or.inl rfl)
   rw [Finset.card_insert_of_notMem hf] at h1;rw [eS] at hx
   obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
   have hpos:pos' (t0+1)=true:= by simp [pos']
   rw [hpos] at hh
   have:=ht_un hp hq (λ e=>absurd e hpa) (λ e=>absurd e hqa) hh
   simp only [hpa,hqa,if_false] at this
   have m1:p∈insert (a^^^m) U:= by rw [eS] at hp;simp [hp]
   have m2:q∈insert (a^^^m) U:= by rw [eS] at hq;simp [hq]
   have k1:=h3 _ m1 _ m2 hpq this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma tsS {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hm:Min R m T k' t S) (hk:k'≤k) :
 ∃y,(∀F:ℕ -> Bool,tst (pos' t) l (k+1-t) v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):= by
 have hsz:=hm.size;have hcard:=hs.rep.card
 let d:=pos' t;let o:=wst d l v
 let v':=v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))
 let F0:W -> ℕ:=λ w=>flag2 d l o w
 have hv'_sub:v'.Sublist v:=List.filter_sublist
 have hchr:∃(x:ℕ) (f:ℕ -> ℕ),S.card+t+x=k'+1∧(∀a∈S,f a≤x) ∧
  v'.Pairwise (λ a b=>hit (F0 a) (F0 b)=true -> f a.s≠f b.s):= by
  obtain ⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases Nat.eq_zero_or_pos t with h|h;exact Or.inr h;exact Or.inl (by simp [d,pos',h]))
  have hnd:v.Pairwise (λ a b=>a.s≠b.s):=List.pairwise_map.1 hs.rep.1
  refine ⟨x,f,q1,q2,(hnd.sublist hv'_sub).imp_of_mem λ {a b} ha hb hab hh=>?_⟩
  exact q3 a.s (hs.rep.mem.2 ⟨a,hv'_sub.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,hv'_sub.subset hb,rfl⟩) hab (hit_ht X hs (hv'_sub.subset ha) (hv'_sub.subset hb) hh)
 have e:∀F:ℕ -> Bool,tst (pos' t) l (k+1-t) v F =
  bif Nat.beq v.length (k+1-t) then (bif rUW (pos' t) o v [] then false else F 0) else
  (bif Nat.beq (v.length+1) (k+1-t) then
   (bif iL2 (v'.map F0) then F 0 else
    (λ r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then F 0 else F 1) (bRN (v'.map F0) [])) else
  (bif Nat.beq (v.length+2) (k+1-t) then (bif Nat.ble 4 v.length then (bif clq4 (v'.map F0) then false else F 0) else F 0) else
  (bif Nat.beq (v.length+3) (k+1-t) then (bif Nat.ble 5 v.length then (bif clq5 (v'.map F0) then false else F 0) else F 0) else
  (bif Nat.beq (v.length+4) (k+1-t) then (bif Nat.ble 6 v.length then (bif clq6 (v'.map F0) then false else F 0) else F 0) else F 0)))):= by
  intro F;unfold tst;simp only [wWe hs.spok,fWe hs.spok,bR];rfl
 cases h1:Nat.beq v.length (k+1-t) with
 | true =>
  have h1':=Nat.eq_of_beq_eq_true h1
  have hr:=rect_ok X hs hm hk (by omega)
  exact ⟨0,λ F=>by rw [e,h1,hr];rfl,Or.inl rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1-t) with
  | true =>
   have h2':=Nat.eq_of_beq_eq_true h2
   cases hle2:iL2 (v'.map F0) with
   | true=>exact ⟨0,λ F=>by rw [e,h1,h2,hle2];rfl,Or.inl rfl⟩
   | false =>
    obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hpw_rev:v'.Pairwise (λ a b=>hit (F0 b) (F0 a)=true -> f b.s≠f a.s) :=
     q3.imp λ h hh=>Ne.symm (h (by rwa [hit_symm]))
    have hnd':(v' ++ []).Nodup:= by simpa using hs.rep.nodup.sublist hv'_sub
    obtain ⟨cs,hcsOk,hbip⟩:=bRs (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega)
     ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ hnd' (by simp) hpw_rev
    cases hst:sNG cs false with
    | true=>exact ⟨0,λ F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inl rfl⟩
    | false =>
     refine ⟨1,λ F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inr ⟨rfl,by omega,nka hm (by omega) λ a ha=>?_⟩⟩
     obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha
     obtain ⟨ws,hcw,hndws,hrws⟩:=hcsOk
     obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sNGf cs ws false wa hcw hndws hrws (by simp) hst
     have hpv:p∈v:=hv'_sub.subset (by simpa using hp)
     have hqv:q∈v:=hv'_sub.subset (by simpa using hq)
     exact ⟨p.s,q.s,hs.rep.mem.2 ⟨p,hpv,rfl⟩,hs.rep.mem.2 ⟨q,hqv,rfl⟩,
      λ eq=>hpq (hs.rep.inj hpv hqv eq),λ eq=>hpw (hs.rep.inj hpv hwa eq),
      λ eq=>hqw (hs.rep.inj hqv hwa eq),hit_ht X hs hpv hqv hh⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1-t) with
   | true =>
    have h3':=Nat.eq_of_beq_eq_true h3;obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hcl:clq4 (v'.map F0)=false:=clq4_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
    exact ⟨0,λ F=>by rw [e,h1,h2,h3];cases Nat.ble 4 v.length<;>simp [hcl],Or.inl rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1-t) with
    | true =>
     have h4':=Nat.eq_of_beq_eq_true h4;obtain ⟨x,f,q1,q2,q3⟩:=hchr
     have hcl:clq5 (v'.map F0)=false:=clq5_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
     exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4];cases Nat.ble 5 v.length<;>simp [hcl],Or.inl rfl⟩
    | false =>
     cases h5:Nat.beq (v.length+4) (k+1-t) with
     | true =>
      have h5':=Nat.eq_of_beq_eq_true h5;obtain ⟨x,f,q1,q2,q3⟩:=hchr
      have hcl:clq6 (v'.map F0)=false:=clq6_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
      exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp [hcl],Or.inl rfl⟩
     | false=>exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4,h5];rfl,Or.inl rfl⟩
lemma cv_ok {t k k' z:ℕ} {v:List W} {S:Finset ℕ} {b:Bool} (hs:StOk P T l k z v S) (hl:Live R m T k' t S)
 (h:cv (pos' t) l v b=false):b=false:= by
 have hcov:Nat.beq (cov (pos' t) l v) l=true:= by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq;intro i
  cases hli:l.testBit i with
  | false =>
   by_contra hc
   obtain ⟨w,_,hw⟩:=(cvB _ _ _ _).1 (by simpa using hc)
   rw [spB,hli] at hw;simp at hw
  | true =>
   rw [cvB]
   obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
   obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
   obtain ⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
   exact ⟨w',hw',by rw [spB,hli,hs1];rfl⟩
 simp only [cv,bR,hcov,cond_true] at h
 cases hp:pos' t<;>rw [hp] at h<;>simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gSm {f:ℕ -> List W -> Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hp:mF n e (mid f m g e (Nat.pred n) z v) a c (Nat.beq (dfc d d' l (wst d l v) a c) 0) (Nat.beq (dfc d d' l (wst d l v) c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false) :
 ∃z' r,f z' r=false∧StOk P T l k z' r S'∧∀w∈r,w=opW d' a c∨w∈v:= by
 subst hd hn
 have hmin:=hb.min hl hm.2
 have hpos:=hl.pos
 have hfr:=hb.fresh hl hm.2
 have hosS:∀w∈v,w.s≠(opW d' a c).s:=λ w hw e=>hfr (by
  rw [← oWs2,← e];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0:(opW d' a c).s≠0:=λ e=>hfr (by rw [← oWs2,e];simp [C])
 have ho1:(opW d' a c).s≠m:=λ e=>hfr (by rw [← oWs2,e];simp [C])
 obtain ⟨r0,hr0,hins⟩:=iSp (opW d' a c) v hosS
 obtain ⟨s1,s2,s3,s4⟩:=shA hosS hr0 hs.rep.1 ha hc hb.1
 generalize hoa:Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) a c) 0=da at hp
 generalize hoc:Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) c a) 0=dc at hp
 have filt:∀{x y:W},(∀i,(Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i=true -> bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) →
  dfc (pos' t) d' l (wst (pos' t) l v) x y=0:= by
  intro x y hu
  unfold dfc
  generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)=u at *
  cases d'
  . simp only [Bool.cond_false,nl,nx] at hu ⊢
    apply Nat.eq_of_testBit_eq;intro i
    have:=hu i
    rw [Nat.testBit_xor,Nat.testBit_and];cases h1:u.testBit i<;>simp_all
  . simp only [Bool.cond_true,nl,nsr] at hu ⊢
    apply Nat.eq_of_testBit_eq;intro i
    have:=hu i
    rw [Nat.testBit_and,Nat.testBit_shiftRight];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S' -> da=true:=λ h=>by
  rw [← hoa,filt λ i hi=>drop_ok X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S' -> dc=true:=λ h=>by
  rw [← hoc,filt λ i hi=>drop_ok X hs.rep hb.symm hl hc h hi];rfl
 have hv2:2≤v.length:= by
  rw [← hs.rep.card]
  have:({a.s,c.s}:Finset ℕ)⊆S:= by
   intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=Finset.card_le_card this
  rwa [Finset.card_pair hb.1] at h2
 have hpr:Nat.pred v.length+1=v.length:= by simp [Nat.pred_eq_sub_one];omega
 have main:∀{ka kc:Bool} {r:List W},ka=decide (a.s∈S') -> kc=decide (c.s∈S') -> Shp (opW d' a c) a c v ka kc r →
  r.length=S'.card∧StOk P T l k (z+(a.c&&&c.c)-(opW d' a c).c-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' ∧
  ∀w∈r,w=opW d' a c∨w∈v:= by
  intro ka kc r h1 h2 h3
  have:=(bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
  exact ⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have fin:∀{z':ℕ} {r:List W} {mk:(List W -> Bool) -> Bool},(∀h,mk h=h r) -> StOk P T l k z' r S' -> (∀w∈r,w=opW d' a c∨w∈v) →
  chd f g mk z'=false -> ∃z' r,f z' r=false∧StOk P T l k z' r S'∧∀w∈r,w=opW d' a c∨w∈v :=
  λ {z' r mk} h1 h2 h3 h4=>⟨z',r,chS X h1 h2 hmin hk h4,h2,h3⟩
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s4;have hlen:=s4.len;simp at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
   have hza:Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-a.c) g) g=true:= by simpa using hg_ false true (λ _=>rfl) (λ h=>by simp at h)
   have hmid:=mF0 (mFf hp (λ h=>by omega) (λ h=>by omega)) ho0 ho1 (hg_ da dc (λ _=>rfl) (λ _=>rfl)) hins
   exact fin (λ _=>rfl) c3 c4 ((kF0 hmid).2.2.2 (by omega) hza)
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s2;have hlen:=s2.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
   have hza:Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-a.c) g) g=true:= by simpa using hg_ false true (λ _=>rfl) (λ h=>by simp at h)
   have hmid:=mF0 (mFf hp (λ h=>by omega) (λ h=>Or.inr (fc q2))) ho0 ho1 (hg_ da dc (λ _=>rfl) (λ h=>by rw [fc q2] at h;simp at h)) hins
   have hk1:=(kF0 hmid).2.1 (fc q2) (by omega) hza
   rw [rm1_eq] at hk1
   exact ⟨_,_,hk1,by simpa using c3,c4⟩
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s3;have hlen:=s3.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
   have hmid:=mF0 (mFf hp (λ h=>by omega) (λ h=>Or.inl (fa q1))) ho0 ho1 (hg_ da dc (λ h=>by rw [fa q1] at h;simp at h) (λ _=>rfl)) hins
   exact fin (λ h=>rm1_eq _ _ h) (by simpa using c3) c4 ((kF0 hmid).2.2.1 (fa q1) (by omega))
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s1;have hlen:=s1.len;simp only [Bool.cond_false] at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
   have hmid:=mF0 (mFf hp (λ h=>⟨fa q1,fc q2⟩) (λ h=>Or.inl (fa q1))) ho0 ho1 (hg_ da dc (λ h=>by rw [fa q1] at h;simp at h) (λ h=>by rw [fc q2] at h;simp at h)) hins
   have hk1:=(kF0 hmid).1 (fa q1) (fc q2)
   rw [rm_eq] at hk1
   exact ⟨_,_,hk1,by simpa using c3,c4⟩
lemma gSd {f:ℕ -> List W -> Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hp:pair (mF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
 ∃z' r,f z' r=false∧StOk P T l k z' r S'∧∀w∈r,w=opW d' a c∨w∈v:= by
 exact gSm X hs hm hk hd hn hSe hb hl ha hc (pF0 (hs.spok a ha) (hs.spok c hc) hp d')
end sound
def notW (l m:ℕ) (a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩
lemma nWs {l m:ℕ} {a:W} (hlm:∀i,l.testBit i=true -> m.testBit i=true∧m.testBit (NN+i)=true) (ha:SpOk l a) :
 SpOk l (notW l m a):= by
 have ep:(notW l m a).p=Nat.land (notW l m a).s l:= by
  change Nat.xor a.p l=Nat.land (a.s^^^m) l;rw [ha.ep]
  apply Nat.eq_of_testBit_eq;intro i;simp only [nl,nx,Nat.testBit_xor,Nat.testBit_and]
  cases hli:l.testBit i;· simp
  . simp [(hlm i hli).1]
 have eq:(notW l m a).q=Nat.land (Nat.shiftRight (notW l m a).s NN) l:= by
  change Nat.xor a.q l=Nat.land (Nat.shiftRight (a.s^^^m) NN) l;rw [ha.eq]
  apply Nat.eq_of_testBit_eq;intro i;simp only [nl,nx,nsr,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
  cases hli:l.testBit i;· simp
  . simp [(hlm i hli).2]
 refine ⟨ep,eq,spN_eq hlm ha,?_⟩
 change a.sp0=Nat.xor (Nat.xor a.q l) (Nat.land (Nat.xor a.p l) (Nat.xor a.q l))
 rw [ha.es0,ha.ep,ha.eq]
 apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nx,nsr,spB,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
 cases l.testBit i
 . simp
 . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {a:W} {ka:Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hb:Un m a.s S S')
 (hl:Live R m T k' t S') (ha:a∈v) (hka:ka=decide (a.s∈S'))
 (hsh:bif ka then r.Perm (notW l m a :: v) else (a :: r).Perm (notW l m a :: v)) :
 StOk P T l k (z-a.c-(bif ka then a.c else 0)) r S':= by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hfr:=hb.fresh hl hm.2
 have hfS:a.s^^^m∉S:=λ h=>hfr (sC _ _ (by simpa using h))
 have wa:=hs.wok a ha
 have haS:a.s∈S:=hb.sub.1
 have wo:WOk P (notW l m a):= by
  refine ⟨wa.pb,wa.pa,by rw [Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  . change (a.s^^^m)&&&_=_
    rw [and_neg (X.hP j hj).1,wa.cb j hj h];simp
  . change (a.s^^^m)&&&_=_
    rw [and_neg (X.hP j hj).1,wa.ca j hj h];simp
 have hov:((notW l m a :: v).map W.s).Nodup:= by
  simp only [List.map_cons,List.nodup_cons]
  refine ⟨λ hm=>hfS ?_,hs.rep.1⟩
  rw [← hs.rep.2];simpa [notW] using hm
 have hov2:∀x,x∈(notW l m a :: v).map W.s↔x=a.s^^^m∨x∈S:=λ x=>by
  rw [← hs.rep.2];simp [notW]
 have hS':∀x,x∈S'↔x=a.s^^^m∨(x∈S∧(x=a.s -> ka=true)):= by
  intro x
  obtain ⟨U,e1,e2⟩:=hb
  rw [e2,Finset.mem_insert]
  constructor
  . rintro (h|h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_⟩
      rintro rfl;rw [hka,e2];simp [h]
  . rintro (h|⟨h,f1⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h|h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hne:a.s≠a.s^^^m:=λ e=>hfS (e▸haS)
 have hrep:Rep r S':= by
  cases hkk:ka with
  | true =>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   refine ⟨hn,Finset.ext λ x=>?_⟩
   rw [List.mem_toFinset,(hsh.map W.s).mem_iff,hov2,hS'];simp
  | false =>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   simp only [List.map_cons,List.nodup_cons] at hn
   refine ⟨hn.2,Finset.ext λ x=>?_⟩
   have hx:=(hsh.map W.s).mem_iff (a:=x)
   rw [hov2] at hx;simp only [List.map_cons,List.mem_cons] at hx
   rw [List.mem_toFinset,hS']
   constructor
   . intro h1
     rcases hx.1 (Or.inr h1) with e|e
     . exact Or.inl e
     . exact Or.inr ⟨e,λ e=>absurd (e▸h1) hn.1⟩
   . rintro (e|⟨e,f1⟩)
     . exact (hx.2 (Or.inl e)).resolve_left λ e'=>hne (e'.symm.trans e)
     . exact (hx.2 (Or.inr e)).resolve_left λ e'=>by simpa using f1 e'
 have hmem:∀w∈r,w=notW l m a∨w∈v:= by
  intro w hw
  have:w∈notW l m a :: v:= by
   cases hkk:ka<;>rw [hkk] at hsh
   . exact List.Perm.subset hsh (by simp [hw])
   . exact List.Perm.subset hsh hw
  simpa using this
 have hcnt:∀j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:= by
  intro j
  have ef:fl (notW l m a) j=fl a j:=rfl
  cases hkk:ka<;>rw [hkk] at hsh
  . have:=cPm hsh j;simp only [cCs,ef] at this;simp;omega
  . have:=cPm hsh j;simp only [cCs,ef] at this;simp;omega
 have hwok:∀w∈r,WOk P w:=λ w hw=>(hmem w hw).elim (λ e=>e▸wo) (hs.wok w)
 have hgood:∀w∈r,Good l w.s:=λ w hw=>by
  rcases hmem w hw with rfl|h
  . have hg:=hs.good a ha
    refine ⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
    . change (a.s^^^m).testBit i=(a.s^^^m).testBit j
      rw [Nat.testBit_xor,Nat.testBit_xor,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    . change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
      rw [Nat.testBit_xor,Nat.testBit_xor,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  . exact hs.good w h
 let b':ℕ -> ℕ:=λ j=>b j-fl a j
 have hcl':Cl P T k b' S':= by
  intro j hj q hq hsol
  have hl1:=hle j hj
  have h2:=cnt_one ha hs.rep.1 j
  simp only [b'] at hq
  by_cases hkill:a.c.testBit (5*j)=true
  . refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    have:fl a j=1:= by simp [fl,hkill]
    omega
  . refine hcl j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol)
    have e1:fl a j=0:= by simp [fl,hkill]
    omega
 have hle':=cLe X hrep hwok hcl' (hb.min hl hm.2) hk
 have hspok:∀w∈r,SpOk l w:=λ w hw=>by
  rcases hmem w hw with rfl|hw;exact nWs (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (hs.spok a ha);exact hs.spok w hw
 refine ⟨hrep,hwok,hgood,hspok,b',λ j hj=>?_,hcl',?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):= by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have le1:∀j,(bif ka then fl a j else 0)≤1:=λ j=>by cases ka<;>simp [flL]
   rw [ea,hz]
   conv_lhs=>rw [fl_pk wa]
   rw [pSb,pSb]
   . refine pCg λ j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_one ha hs.rep.1 j;have q4:=hb15 j hj
     have q5:=hcnt j;have q6:=flL a j
     simp only [b'] at q2 ⊢
     cases ka<;>simp at q5 ⊢<;>omega
   . intro j hj;have:=hle j hj;have:=le1 j;have:=flL a j;omega
   . intro j hj;have:=hle j hj;have:=flL a j;omega
end sound
lemma nf0 {f:ℕ -> ℕ -> List W -> Bool} {l m g e n z q:ℕ} {v r:List W} (h:nots f l m g e n z q v r=false)
 {a:W} (ha:a∈r) (hq:a.s+1≠q):ins (notW l m a) v (λ v =>
  (bif (bif Nat.ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) (z-a.c) else false) then true else
  (bif Nat.ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c-a.c) else false)))=false:= by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (nots f l m g e n z q v r) true (Bool.rec (motive:=λ _=>Bool)
   (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z=>ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v =>
    Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false
     (chd (f s) g (λ h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
  rw [bR,bR] at h
  simp only [st_eq,bR] at h
  simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  . rw [Bool.eq_false_iff.2 λ h=>hq (Nat.eq_of_beq_eq_true h),Bool.cond_false] at h
    cases hh:ins (notW l m a) v (λ v =>
     (bif (bif Nat.ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) (z-a.c) else false) then true else
     (bif Nat.ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c-a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif ins (notW l m a) v (λ v =>
      (bif (bif Nat.ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) (z-a.c) else false) then true else
      (bif Nat.ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c-a.c) else false))) then true
      else nots f l m g e n z q v r)=false:=h
     rw [hh] at h;simp at h
  . refine ih ?_ ha
    revert h
    cases nots f l m g e n z q v r<;>simp
lemma cWe {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) :
 ∀a b k,cGW l v a b k=k (Nat.lor a (cov false l v)) (Nat.xor l (tGo false l v a b)):= by
 induction v with
 | nil=>intro a b k;change k a (Nat.xor l b)=k (Nat.lor a 0) (Nat.xor l b);simp [no]
 | cons w v ih =>
  intro a b k
  have hw:=(hv w (by simp)).es0
  change cGW l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_
  rw [hw,ih (λ u hu=>hv u (by simp [hu]))];congr 1
  change Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v))
  simp [no,Nat.or_assoc]
lemma cWz {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) (k:ℕ -> ℕ -> Bool) :
 cGW l v 0 0 k=k (cov false l v) (wst false l v):= by
 rw [cWe hv];simp [no,wst,twice]
lemma n0m {R:ℕ -> ℕ} {l m T k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hlg:∀i,l.testBit i=true -> Lg NN m T i) (hsp:SpOk l a)
 (hrep:Rep v S) (hb:Un m a.s S S') (hl:Live R m T k' 0 S') :
 Nat.beq (Nat.land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:= by
 have hlm:∀i,l.testBit i=true -> m.testBit i=true∧m.testBit (NN+i)=true:=λ i hi=>⟨(hlg i hi).1,(hlg i hi).2.1⟩
 rw [spN_eq hlm hsp,Nat.beq_eq]
 apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nx,Nat.testBit_and,Nat.testBit_xor]
 cases hli:l.testBit i
 . have hc0:(cov false l v).testBit i=false:= by
    cases hc:(cov false l v).testBit i;rfl
    obtain ⟨w,_,hw⟩:=(cvB false l i v).1 hc;rw [spB,hli] at hw;simp at hw
   simp [hc0]
 . cases hc:(cov false l v).testBit i
   . simp only [Bool.bne_false,Bool.and_true]
     obtain ⟨m1,m2,t1,t2⟩:=hlg i hli
     obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
     change sepb NN false w i=true at hs1
     have hw':=hb.sub.2 hw;simp only [Finset.mem_insert] at hw'
     rcases hw' with rfl|hwS
     . rw [spB,hli,hs1];rfl
     . obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hwS
       have hc1:(cov false l v).testBit i=true:=(cvB false l i v).2 ⟨w',hw',by rw [spB,hli,hs1];rfl⟩
       rw [hc1] at hc;simp at hc
   . simp
lemma n0r {R:ℕ -> ℕ} {l m T k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hlg:∀i,l.testBit i=true -> Lg NN m T i) (hsp:SpOk l a)
 (hrep:Rep v S) (hb:Un m a.s S S') (hl:Live R m T k' 0 S') (ha:a∈v) (hna:a.s∉S') :
 Nat.beq (Nat.land a.sp0 (wst false l v)) 0=true:= by
 rw [hsp.es0,Nat.beq_eq]
 apply Nat.eq_of_testBit_eq;intro i
 simp only [Nat.zero_testBit]
 cases hu:(Nat.land (sp false l a.s) (wst false l v)).testBit i
 . rfl
 . exfalso
   obtain ⟨hli,hsep_a,huq⟩:=uq_of hrep ha hu
   obtain ⟨m1,m2,t1,t2⟩:=hlg i hli
   obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
   change sepb NN false w i=true at hs1
   have hw':=hb.sub.2 hw;simp only [Finset.mem_insert] at hw'
   rcases hw' with rfl|hwS
   . simp only [sepb,Bool.cond_false,Nat.testBit_xor,m1,m2] at hsep_a hs1
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp [h1,h2] at hsep_a hs1
   . exact absurd hs1 (by rw [huq w hwS (λ e=>hna (e▸hw))];simp)
lemma iMn {o:W}:∀{u:List W} {P1 P2:List W -> Bool},
 (∀x,P1 x=true -> P2 x=true) -> ins o u P1=true -> ins o u P2=true:= by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu =>
  intro P1 P2 hi h
  change (Bool.rec (motive:=λ _=>Bool) (ins o t (λ r=>P1 (x :: r)))
   (Bool.rec (motive:=λ _=>Bool) (P1 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):Bool)=true at h
  change (Bool.rec (motive:=λ _=>Bool) (ins o t (λ r=>P2 (x :: r)))
   (Bool.rec (motive:=λ _=>Bool) (P2 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):Bool)=true
  cases hble:Nat.ble x.s o.s with
  | false=>rw [hble] at h;exact ihu (λ r hr=>hi _ hr) h
  | true =>
   rw [hble] at h
   cases hbeq:Nat.beq o.s x.s with
   | true=>rw [hbeq] at h;exact h
   | false=>rw [hbeq] at h;exact hi _ h
lemma n0Gf {f:ℕ -> ℕ -> List W -> Bool} {l m g e n z q miss o0:ℕ} {v r:List W}
 (h:n0G f l m g e n z q miss o0 v r=false) {a:W} (ha:a∈r) (hq:a.s+1≠q)
 (hmiss:Nat.beq (Nat.land a.spN miss) miss=true) :
 (Nat.ble n e=true -> Nat.beq (Nat.land a.sp0 o0) 0=true →
  ins (notW l m a) v (λ v'=>chd (f (a.s^^^m)) g (rm1 a.s v') (z-a.c))=false) ∧
 (Nat.ble (n+1) e=true →
  ins (notW l m a) v (λ v'=>chd (f (a.s^^^m)) g (λ h=>h v') (z-a.c-a.c))=false):= by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (n0G f l m g e n z q miss o0 v r) true
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool) false
     ((λ okRm=>(λ okKp =>
      Bool.rec (motive:=λ _=>Bool) false
       (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z1 =>
        ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v' =>
         Bool.rec (motive:=λ _=>Bool)
          (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z1 w.c)) okKp)
          true
          (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 w.s v') z1) okRm)))))
       (Bool.rec (motive:=λ _=>Bool) okKp true okRm))
      (Nat.ble (Nat.succ n) e))
      (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land w.sp0 o0) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN miss) miss))
    false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
  rw [bR] at h;simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  . have hq0:Nat.beq (Nat.succ a.s) q=false:=Bool.eq_false_iff.2 λ e=>hq (Nat.eq_of_beq_eq_true e)
    have h1:(Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) false
      ((λ okRm=>(λ okKp =>
       Bool.rec (motive:=λ _=>Bool) false
        (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 =>
         ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' =>
          Bool.rec (motive:=λ _=>Bool)
           (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z1 a.c)) okKp)
           true
           (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 a.s v') z1) okRm)))))
        (Bool.rec (motive:=λ _=>Bool) okKp true okRm))
       (Nat.ble (Nat.succ n) e))
       (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN miss) miss))
     false (Nat.beq (Nat.succ a.s) q):Bool)=false:= by revert h;cases n0G f l m g e n z q miss o0 v r<;>simp
    rw [hq0] at h1;dsimp only at h1;rw [hmiss] at h1;dsimp only at h1
    constructor
    . intro hne hrm
      rw [hne] at h1;dsimp only at h1;rw [hrm] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=λ v'=>Bool.rec (motive:=λ _=>Bool)
       (Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (λ h=>h v') (z-a.c-a.c)) (Nat.ble (Nat.succ n) e))
       true (chd (f (a.s^^^m)) g (rm1 a.s v') (z-a.c)))
       (λ v' hv'=>by rw [bR,hv',Bool.cond_true]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
    . intro hkp
      have hkp':Nat.ble (Nat.succ n) e=true:=hkp
      rw [hkp'] at h1;dsimp only at h1
      have hor:Bool.rec (motive:=λ _=>Bool) true true (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))=true:= by
       cases Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)<;>rfl
      rw [hor] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=λ v'=>Bool.rec (motive:=λ _=>Bool)
       (chd (f (a.s^^^m)) g (λ h=>h v') (z-a.c-a.c)) true
       (Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (rm1 a.s v') (z-a.c))
        (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))))
       (λ v' hv'=>by
        rw [hv']
        cases Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (rm1 a.s v') (z-a.c))
         (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
  . refine ih ?_ ha
    revert h;cases n0G f l m g e n z q miss o0 v r<;>simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma ns0 {f:ℕ -> ℕ -> List W -> Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q) {rr:List W} (har':a∈rr)
 (hp:nots f l m g e n z q v rr=false):∃z' r,f (a.s^^^m) z' r=false∧StOk P T l k z' r S'∧∀w∈r,w=notW l m a∨w∈v:= by
 subst hn
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 have hosS:∀w∈v,w.s≠(notW l m a).s:=λ w hw e=>hfr (by
  change a.s^^^m∈_
  have:w.s=a.s^^^m:=e
  rw [← this];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
 have h:=nf0 hp har' hq
 rw [hins] at h
 have hl0:r0.length=v.length+1:= by rw [hr0.length_eq];simp
 have hnd:(r0.map W.s).Nodup:= by
  refine (hr0.map W.s).nodup_iff.2 ?_
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
  exact ⟨λ w hw=>hosS w hw,hs.rep.1⟩
 have har:a∈r0:=hr0.symm.subset (by simp [ha])
 have hmem:∀w∈r0,w=notW l m a∨w∈v:=λ w hw=>by simpa using hr0.subset hw
 by_cases q1:a.s∈S'
 . have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
   have hc:=hst.rep.card
   have hb1:Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:chd (f (a.s^^^m)) g (λ h=>h r0) (z-a.c-a.c)=false:= by
    revert h;simp only [Bool.cond_true]
    cases chd (f (a.s^^^m)) g (λ h=>h r0) (z-a.c-a.c)<;>simp
   exact ⟨_,_,chS X (λ h=>rfl) hst hmin hk h,hst,hmem⟩
 . have hperm:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW l m a :: v):= by
    rw [filter1];exact (fPm hnd har).trans hr0
   have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
   simp only [Bool.cond_false,Nat.sub_zero] at hst
   have hc:=hst.rep.card
   have hlen:=hperm.length_eq
   simp only [List.length_cons] at hlen
   have hb1:Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:chd (f (a.s^^^m)) g (rm1 a.s r0) (z-a.c)=false:= by
    revert h;simp only [Bool.cond_true]
    cases chd (f (a.s^^^m)) g (rm1 a.s r0) (z-a.c)<;>simp
   exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,λ w hw=>hmem w (List.mem_of_mem_filter hw)⟩
lemma nCs {f:ℕ -> ℕ -> List W -> Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q)
 (hp:ntC (pos' t) l f m g e n z q v=false) :
 ∃z' r,f (a.s^^^m) z' r=false∧StOk P T l k z' r S'∧∀w∈r,w=notW l m a∨w∈v:= by
 cases t with
 | succ t0 =>
  obtain ⟨z',r,hf,hst,hmem⟩:=ns0 X hs hm hk hn hSe hb hl ha hq ha hp
  exact ⟨z',r,cv_ok X hst hl hf,hst,hmem⟩
 | zero =>
  subst hn
  change nt0 f l m g e v.length z q v=false at hp
  unfold nt0 at hp;rw [cWz hs.spok] at hp
  have hmin:=hb.min hl hm.2
  have hfr:=hb.fresh hl hm.2
  have hosS:∀w∈v,w.s≠(notW l m a).s:=λ w hw e=>hfr (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw [← this];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
  have hmiss:=n0m (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl
  obtain ⟨hRm,hKp⟩:=n0Gf hp ha hq hmiss
  have hl0:r0.length=v.length+1:= by rw [hr0.length_eq];simp
  have hnd:(r0.map W.s).Nodup:= by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
   exact ⟨λ w hw=>hosS w hw,hs.rep.1⟩
  have har:a∈r0:=hr0.symm.subset (by simp [ha])
  have hmem:∀w∈r0,w=notW l m a∨w∈v:=λ w hw=>by simpa using hr0.subset hw
  by_cases q1:a.s∈S'
  . have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
    have hc:=hst.rep.card
    have h:=hKp (Nat.ble_eq_true_of_le (by omega))
    rw [hins] at h
    exact ⟨_,_,chS X (λ h=>rfl) hst hmin hk h,hst,hmem⟩
  . have hperm:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW l m a :: v):= by
     rw [filter1];exact (fPm hnd har).trans hr0
    have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
    simp only [Bool.cond_false,Nat.sub_zero] at hst
    have hc:=hst.rep.card;have hlen:=hperm.length_eq;simp only [List.length_cons] at hlen
    have h:=hRm (Nat.ble_eq_true_of_le (by omega)) (n0r (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1)
    rw [hins] at h
    exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,λ w hw=>hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma sF0 {p:X -> Bool} {xs:List X} (h:scan p xs=false):∀c∈xs,p c=false:= by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (scan p r) true (p a):Bool)=false at h
  rw [bR] at h
  intro c hc
  simp only [List.mem_cons] at hc
  rcases hc with rfl|hc
  . revert h;cases p c<;>simp
  . refine ih ?_ c hc
    revert h;cases scan p r<;>simp
lemma pairs_false {h:X -> X -> Bool} {xs:List X} (hp:pairs h xs=false):xs.Pairwise (λ a c=>h a c=false):= by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (pairs h r) true (scan (h a) r):Bool)=false at hp
  rw [bR] at hp
  rw [List.pairwise_cons]
  constructor
  . apply sF0;revert hp;cases scan (h a) r<;>simp
  . apply ih;revert hp;cases pairs h r<;>simp
lemma beq_f {x y:ℕ} (h:x≠y):Nat.beq x y=false:=Bool.eq_false_iff.2 λ h'=>h (Nat.eq_of_beq_eq_true h')
lemma pPf {h:X -> X -> Bool} {xs:List X} {q:ℕ} {a c:X} (hnd:(xs.map X.s).Nodup) (hp:pairsP q h xs=false) (ha:a∈xs) (hq:a.s=q)
 (hc:c∈xs) (hcq:c.s≠q):h a c=false:= by
 have aux:∀ys,(ys.map X.s).Nodup -> a∈ys →
  List.rec (motive:=λ _=>Bool) false (λ u _ ih=>Bool.rec (motive:=λ _=>Bool) ih (scan (λ c=>Bool.rec (motive:=λ _=>Bool) (h u c) false (Nat.beq c.s q)) xs) (Nat.beq u.s q)) ys=false →
  scan (λ c=>Bool.rec (motive:=λ _=>Bool) (h a c) false (Nat.beq c.s q)) xs=false:= by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp'
   simp only [List.map_cons,List.nodup_cons,List.mem_map] at hnd'
   change Bool.rec (motive:=λ _=>Bool) _ _ (Nat.beq u.s q)=false at hp'
   simp only [List.mem_cons] at ha'
   rcases ha' with rfl|ha'
   . rw [hq,Nat.beq_refl] at hp';exact hp'
   . have hne:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩
     rw [beq_f hne] at hp';exact ih hnd'.2 ha' hp'
 have h2:=sF0 (aux xs hnd ha hp) c hc
 beta_reduce at h2;rw [bR,beq_f hcq,Bool.cond_false] at h2;exact h2
lemma pQf {h:X -> X -> Bool} {xs:List X} {q q':ℕ} {a c:X} (hnd:(xs.map X.s).Nodup) (hp:pairsQ q q' h xs=false) (ha:a∈xs) (hq:a.s=q)
 (hc:c∈xs) (hcq:c.s=q'):h a c=false:= by
 have aux1:∀ys,(ys.map X.s).Nodup -> a∈ys →
  List.rec (motive:=λ _=>Bool) false (λ u _ ih=>Bool.rec (motive:=λ _=>Bool) ih (List.rec (motive:=λ _=>Bool) false (λ c _ jh=>Bool.rec (motive:=λ _=>Bool) jh (h u c) (Nat.beq c.s q')) xs) (Nat.beq u.s q)) ys=false →
  List.rec (motive:=λ _=>Bool) false (λ c _ jh=>Bool.rec (motive:=λ _=>Bool) jh (h a c) (Nat.beq c.s q')) xs=false:= by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp'
   simp only [List.map_cons,List.nodup_cons,List.mem_map] at hnd'
   change Bool.rec (motive:=λ _=>Bool) _ _ (Nat.beq u.s q)=false at hp'
   simp only [List.mem_cons] at ha'
   rcases ha' with rfl|ha'
   . rw [hq,Nat.beq_refl] at hp';exact hp'
   . have hne:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩
     rw [beq_f hne] at hp';exact ih hnd'.2 ha' hp'
 have aux2:∀ys,(ys.map X.s).Nodup -> c∈ys →
  List.rec (motive:=λ _=>Bool) false (λ u _ jh=>Bool.rec (motive:=λ _=>Bool) jh (h a u) (Nat.beq u.s q')) ys=false -> h a c=false:= by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih =>
   intro hnd' hc' hp'
   simp only [List.map_cons,List.nodup_cons,List.mem_map] at hnd'
   change Bool.rec (motive:=λ _=>Bool) _ _ (Nat.beq u.s q')=false at hp'
   simp only [List.mem_cons] at hc'
   rcases hc' with rfl|hc'
   . rw [hcq,Nat.beq_refl] at hp';exact hp'
   . have hne:u.s≠q':=λ e=>hnd'.1 ⟨c,hc',hcq.trans e.symm⟩
     rw [beq_f hne] at hp';exact ih hnd'.2 hc' hp'
 exact aux2 xs hnd hc (aux1 xs hnd ha hp)
lemma pos_eq (t:ℕ):pos t=pos' t:= by cases t<;>simp [pos,pos']
lemma fs_mem {xs:List X} {a:X} (ha:a∈xs) (h:a.w.r≠0):a∈fs xs:= by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
  change a∈Bool.rec (motive:=λ _=>List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
  simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  . rw [beq_f h];simp
  . cases Nat.beq x.w.r 0
    . exact List.mem_cons_of_mem _ (ih ha)
    . exact ih ha
lemma pAny {h:X -> X -> Bool} {xs:List X} (hp:pairs h xs=false) {a c:X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c) :
 h a c=false∨h c a=false:= by
 have hpw:=pairs_false hp
 have:Std.Symm (λ a c:L_meta_90583.X=>h a c=false∨h c a=false):=⟨λ a b h=>h.symm⟩
 exact (hpw.imp (S:=λ a c=>h a c=false∨h c a=false) λ h=>Or.inl h).forall ha hc hne
lemma pNa {h:X -> X -> Bool}:∀(xs zs:List X),
 List.rec (motive:=λ _=>List X -> Bool) (λ _=>false)
  (λ a r ih zs=>Bool.rec (motive:=λ _=>Bool) (ih (a :: zs))
   (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (ih zs) true (scan (h a) zs)) true (scan (h a) r))
   (Nat.beq a.w.r 0)) xs zs=false →
 (∀a∈xs,a.w.r=0 -> ∀c∈zs,h a c=false) ∧
 (∀a∈xs,∀c∈xs,a≠c -> (a.w.r=0∨c.w.r=0) -> h a c=false∨h c a=false):= by
 intro xs;induction xs with
 | nil=>intro zs _;exact ⟨by simp,by simp⟩
 | cons u r ih =>
  intro zs hp
  change Bool.rec (motive:=λ _=>Bool) _ _ (Nat.beq u.w.r 0)=false at hp
  cases hu:Nat.beq u.w.r 0 with
  | false =>
   rw [hu] at hp;dsimp only at hp
   obtain ⟨h1,h2⟩:=ih (u :: zs) hp
   have hu0:u.w.r≠0:=λ e=>by rw [e,Nat.beq_refl] at hu;simp at hu
   refine ⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
   . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha0 hu0;exact h1 a ha ha0 c (by simp [hc])
   . simp only [List.mem_cons] at ha hc
     rcases ha with rfl|ha<;>rcases hc with rfl|hc
     . exact absurd rfl hne
     . exact Or.inr (h1 c hc (hr.resolve_left hu0) a (by simp))
     . exact Or.inl (h1 a ha (hr.resolve_right hu0) c (by simp))
     . exact h2 a ha c hc hne hr
  | true =>
   rw [hu] at hp;dsimp only at hp
   cases hsr:scan (h u) r with
   | true=>rw [hsr] at hp;simp at hp
   | false =>
    rw [hsr] at hp;dsimp only at hp
    cases hsz:scan (h u) zs with
    | true=>rw [hsz] at hp;simp at hp
    | false =>
     rw [hsz] at hp;dsimp only at hp
     obtain ⟨h1,h2⟩:=ih zs hp
     refine ⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
     . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hsz c hc;exact h1 a ha ha0 c hc
     . simp only [List.mem_cons] at ha hc
       rcases ha with rfl|ha<;>rcases hc with rfl|hc
       . exact absurd rfl hne
       . exact Or.inl (sF0 hsr c hc)
       . exact Or.inr (sF0 hsr a ha)
       . exact h2 a ha c hc hne hr
lemma pNf {h:X -> X -> Bool} {xs:List X} (hp:pairsN h xs=false) {a c:X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c)
 (hr:a.w.r=0∨c.w.r=0):h a c=false∨h c a=false :=
 (pNa xs [] hp).2 a ha c hc hne hr
def Cod (R:ℕ -> ℕ) (v:List W):Prop:=∀w∈v,w.r=0∨w.r=R w.s
def RR (R:ℕ -> ℕ):Prop:=∀d a b,R a≠0 -> R b≠0 -> ¬ Al R d a b
lemma opW_r (d:Bool) (a c:W):(opW d a c).r=0:= by cases d<;>rfl
lemma frz_map_s (v:List W):(frz v).map W.s=v.map W.s:= by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw [ih];rfl
lemma fLn (v:List W):(frz v).length=v.length:= by
 have:=congrArg List.length (frz_map_s v);simpa using this
lemma fMm {v:List W} {w:W} (hw:w∈frz v):∃w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN⟩:= by
 induction v with
 | nil=>simp [frz] at hw
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN⟩ :: frz v) at hw
  simp only [List.mem_cons] at hw
  rcases hw with rfl|hw
  . exact ⟨u,by simp,rfl⟩
  . obtain ⟨w0,h1,h2⟩:=ih hw;exact ⟨w0,by simp [h1],h2⟩
lemma frz_cnt (v:List W) (j:ℕ):cnt (frz v) j=cnt v j:= by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ j+cnt (frz v) j=_;rw [ih];rfl
lemma frz_rep {v:List W} {S:Finset ℕ} (h:Rep v S):Rep (frz v) S:= by
 refine ⟨?_,?_⟩<;>rw [frz_map_s];exact h.1;exact h.2
lemma frz_wok {P:List ℕ} {v:List W} (h:∀w∈v,WOk P w):∀w∈frz v,WOk P w:= by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw
 have h0:=h w0 hw0;exact ⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma frz_good {l:ℕ} {v:List W} (h:∀w∈v,Good l w.s):∀w∈frz v,Good l w.s:= by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw;exact h w0 hw0
lemma fWs {l:ℕ} {v:List W} (h:∀w∈v,SpOk l w):∀w∈frz v,SpOk l w:= by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw;have h0:=h w0 hw0;exact ⟨h0.ep,h0.eq,h0.es0,h0.esN⟩
lemma max0_le {v:List W} {thr:ℕ} (h:∀w∈v,w.r=0 -> w.s≤thr):max0 v≤thr:= by
 induction v with
 | nil=>simp [max0]
 | cons w v ih =>
  change (Bool.rec (motive:=λ _=>ℕ) (max0 v) (Bool.rec (motive:=λ _=>ℕ) w.s (max0 v) (Nat.ble w.s (max0 v))) (Nat.beq w.r 0):ℕ)≤thr
  have ih':=ih λ u hu=>h u (by simp [hu])
  cases hr:Nat.beq w.r 0 with
  | false=>exact ih'
  | true =>
   have hw:=h w (by simp) (Nat.eq_of_beq_eq_true hr)
   cases Nat.ble w.s (max0 v)<;>simpa using (by omega:_)
lemma max0_mem_le {v:List W} {w:W} (hw:w∈v) (hr:w.r=0):w.s≤max0 v:= by
 induction v with
 | nil=>simp at hw
 | cons u v ih =>
  change w.s≤Bool.rec (motive:=λ _=>ℕ) (max0 v) (Bool.rec (motive:=λ _=>ℕ) u.s (max0 v) (Nat.ble u.s (max0 v))) (Nat.beq u.r 0)
  simp only [List.mem_cons] at hw
  rcases hw with rfl|hw
  . rw [hr,Nat.beq_refl]
    cases hb:Nat.ble w.s (max0 v)
    . exact le_rfl
    . exact Nat.le_of_ble_eq_true hb
  . have ih':=ih hw
    cases Nat.beq u.r 0
    . exact ih'
    . cases hb:Nat.ble u.s (max0 v)
      . have:max0 v < u.s:= by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at hb;simp at hb
        change w.s≤u.s;omega
      . exact ih'
lemma max0_zero {v:List W} (h:∀w∈v,w.r≠0):max0 v=0 :=
 Nat.eq_zero_of_le_zero (max0_le λ w hw hr=>absurd hr (h w hw))
lemma nodeO_eq (thr:ℕ) (f:ℕ -> List W -> Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) (go:(X -> X -> Bool) -> List X -> Bool) :
 nodeO thr f d l m g e n z v go=go (pair (mF n e (midO thr f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):= by
 rw [← mkX_eq hv];unfold nodeO mF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma midO_eq {thr:ℕ} {f:ℕ -> List W -> Bool} {m g e n z:ℕ} {v:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ} (hlt:thr < s) :
 midO thr f m g e n z v a c da dc s p q x y=mid f m g e n z v a c da dc s p q x y:= by
 have hb:Nat.ble s thr=false:=Bool.eq_false_iff.2 λ h=>by have:=Nat.le_of_ble_eq_true h;omega
 unfold midO;rw [hb]
lemma mFmO {thr n e:ℕ} {f:ℕ -> List W -> Bool} {m g n' z:ℕ} {v:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ}
 (hlt:thr < s) (h:mF n e (midO thr f m g e n' z v) a c da dc s p q x y=false) :
 mF n e (mid f m g e n' z v) a c da dc s p q x y=false:= by
 unfold mF at h ⊢
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only [b1,b2,Bool.cond_false,Bool.cond_true,f0,f1,f2,bR,midO_eq hlt] at h ⊢<;>exact h
lemma fR0 {R0 R1:ℕ -> ℕ} {m T:ℕ} (hR1:∀d a b,(R1 a=0∨R1 b=0) -> Al R1 d a b) {k t:ℕ} {S:Finset ℕ}
 (hl:Live R0 m T k t S) (hm:NSh m T k t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) :
 Live R1 m T k t S∨∃k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:= by
 induction hl with
 | stop=>exact Or.inl .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have hfr:a^^^m∉C m (Q∪((insert a U:Finset ℕ):Set ℕ)):= by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.steps.widen λ x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl|hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:a^^^m∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R1 (a^^^m)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NSh m T k t (C m (Q∪((insert (a^^^m) U:Finset ℕ):Set ℕ))):= by
   intro q u hu hq hqt hs
   refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl|hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal⟩,hl1⟩
  . exact Or.inl (.un h)
  . have nx:x≠a^^^m:=λ e=>hx (e▸hfR)
    have ny:y≠a^^^m:=λ e=>hy (e▸hfR)
    have hmV:a^^^m∈V:= by
     have:a^^^m∈insert x (insert y V):= by rw [← e1];simp
     simp at this;rcases this with h|h|h
     . exact absurd h.symm nx
     . exact absurd h.symm ny
     . exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):= by
     ext z;by_cases hz:z=a^^^m
     . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
     . have:z∈insert (a^^^m) U↔z∈insert x (insert y V):= by rw [e1]
       simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
       exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal⟩,?_⟩
    . rw [eU,Finset.insert_comm a x,Finset.insert_comm a y]
    . exact Finset.insert_comm _ _ _
    . refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:= by
       rw [Finset.insert_comm,Finset.insert_erase hmV]
      rw [this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have hb0:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0∧R1 b≠0
  . exact Or.inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hb0,hl⟩
  have hal:Al R1 d0 a b:=hR1 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have hfr:op d0 a b∉C m (Q∪((insert a (insert b U):Finset ℕ):Set ℕ)):= by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.steps.widen λ x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl|hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:op d0 a b∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R1 (op d0 a b)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NSh m T k t (C m (Q∪((insert (op d0 a b) U:Finset ℕ):Set ℕ))):= by
   intro q u hu hq hqt hs
   refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl|hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  . exact Or.inl (.bi hab hal h)
  . set o:=op d0 a b with ho
    have nx:x≠o:=λ e=>hx (e▸hfR)
    have ny:y≠o:=λ e=>hy (e▸hfR)
    have hmV:o∈V:= by
     have:o∈insert x (insert y V):= by rw [← e1];simp
     simp at this;rcases this with h|h|h
     . exact absurd h.symm nx
     . exact absurd h.symm ny
     . exact h
    have eU:U=insert x (insert y (V.erase o)):= by
     ext z;by_cases hz:z=o
     . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
     . have:z∈insert o U↔z∈insert x (insert y V):= by rw [e1]
       simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
       exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
     ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    . rw [eU];ext z;simp only [Finset.mem_insert]
      constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
    . ext z;simp only [Finset.mem_insert]
      constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
    . refine .bi hab hal0 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:= by
       rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
      rw [this];exact hl1
lemma LGt.toZ0 {R:ℕ -> ℕ} {thr m T k t:ℕ} {S:Finset ℕ} (h:LGt R thr m T k t S):Live Z0 m T k t S:= by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab _ _ ih=>exact .bi hab (al0 _ _ _) ih
lemma LGt.mono {R:ℕ -> ℕ} {t1 t2 m T k t:ℕ} {S:Finset ℕ} (h:LGt R t2 m T k t S) (hle:t1≤t2):LGt R t1 m T k t S:= by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id λ hh=>by omega) ih
lemma Live.toGt {R:ℕ -> ℕ} (hR:RR R) {thr m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):LGt R thr m T k t S:= by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih =>
  refine .bi hab (Or.inl ?_) ih
  by_contra hc;push Not at hc;exact hR d a b hc.1 hc.2 hal
lemma Live.toGt0 {R:ℕ -> ℕ} {m T k t:ℕ} {S:Finset ℕ} (hl:Live Z0 m T k t S)
 (hm:NSh m T k t (C m S)):LGt R 0 m T k t S:= by
 induction hl with
 | stop=>exact .stop
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  exact .un (ih (hu.min hl hm).2)
 | @bi k t d a b U hab hal hl ih =>
  have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have h0:op d a b≠0:=λ e=>hb.fresh hl hm (by rw [e];simp [C])
  exact .bi hab (Or.inr (by omega)) (ih (hb.min hl hm).2)
lemma fGt {R:ℕ -> ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0) -> Al R d a b) {thr m T:ℕ}
 {k t:ℕ} {S:Finset ℕ} (hl:LGt R thr m T k t S)
 (hm:NSh m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))) :
 Live R m T k t S∨∃k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧thr < op d a b ∧
  Bi Z0 d a b S S1∧LGt R (op d a b) m T k0 t S1:= by
 induction hl with
 | stop=>exact Or.inl .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have hfr:a^^^m∉C m (Q∪((insert a U:Finset ℕ):Set ℕ)):= by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.toZ0.steps.widen λ x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl|hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:a^^^m∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R (a^^^m)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NSh m T k t (C m (Q∪((insert (a^^^m) U:Finset ℕ):Set ℕ))):= by
   intro q u hu hq hqt hs
   refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl|hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,hal⟩,hl1⟩
  . exact Or.inl (.un h)
  . have nx:x≠a^^^m:=λ e=>hx (e▸hfR)
    have ny:y≠a^^^m:=λ e=>hy (e▸hfR)
    have hmV:a^^^m∈V:= by
     have:a^^^m∈insert x (insert y V):= by rw [← e1];simp
     simp at this;rcases this with h|h|h
     . exact absurd h.symm nx
     . exact absurd h.symm ny
     . exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):= by
     ext z;by_cases hz:z=a^^^m
     . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
     . have:z∈insert (a^^^m) U↔z∈insert x (insert y V):= by rw [e1]
       simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
       exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal⟩,?_⟩
    . rw [eU,Finset.insert_comm a x,Finset.insert_comm a y]
    . exact Finset.insert_comm _ _ _
    . refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:= by
       rw [Finset.insert_comm,Finset.insert_erase hmV]
      rw [this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have hb0:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,al0 _ _ _⟩
  have hfr:op d0 a b∉C m (Q∪((insert a (insert b U):Finset ℕ):Set ℕ)):= by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.toZ0.steps.widen λ x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl|hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:op d0 a b∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R (op d0 a b)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NSh m T k t (C m (Q∪((insert (op d0 a b) U:Finset ℕ):Set ℕ))):= by
   intro q u hu hq hqt hs
   refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl|hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  by_cases hW:R a≠0∧R b≠0
  . have hlt0:thr < op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    . exact Or.inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hlt0,hb0,h.toGt hR⟩
    . have hne_o:op d x y≠op d0 a b:= by
       intro e
       have hb1:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩
       exact hb1.fresh hl1.toZ0 (hm'.mono (C_mono Set.subset_union_right)) (sC _ _ (by rw [e];simp))
      rcases lt_or_gt_of_ne hne_o with hlt|hgt
      . set o:=op d0 a b with ho
        have nx:x≠o:=λ e=>hx (e▸hfR)
        have ny:y≠o:=λ e=>hy (e▸hfR)
        have hmV:o∈V:= by
         have:o∈insert x (insert y V):= by rw [← e1];simp
         simp at this;rcases this with h|h|h
         . exact absurd h.symm nx
         . exact absurd h.symm ny
         . exact h
        have eU:U=insert x (insert y (V.erase o)):= by
         ext z;by_cases hz:z=o
         . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
         . have:z∈insert o U↔z∈insert x (insert y V):= by rw [e1]
           simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
           exact this
        refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        . rw [eU];ext z;simp only [Finset.mem_insert]
          constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
        . ext z;simp only [Finset.mem_insert]
          constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
        . refine .bi (d:=d0) hab (Or.inr hlt) ?_
          have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:= by
           rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
          rw [this];exact hl1
      . refine Or.inr ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,hlt0,hb0,?_⟩
        rw [e1]
        exact .bi (d:=d) hxy (Or.inr hgt) (hl1.mono (le_of_lt hgt))
  . have hW':R a=0∨R b=0:= by by_contra hc;push Not at hc;exact hW hc
    have hal:Al R d0 a b:=hR2 _ _ _ hW'
    rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    . exact Or.inl (.bi hab hal h)
    . set o:=op d0 a b with ho
      have nx:x≠o:=λ e=>hx (e▸hfR)
      have ny:y≠o:=λ e=>hy (e▸hfR)
      have hmV:o∈V:= by
       have:o∈insert x (insert y V):= by rw [← e1];simp
       simp at this;rcases this with h|h|h
       . exact absurd h.symm nx
       . exact absurd h.symm ny
       . exact h
      have eU:U=insert x (insert y (V.erase o)):= by
       ext z;by_cases hz:z=o
       . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
       . have:z∈insert o U↔z∈insert x (insert y V):= by rw [e1]
         simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
         exact this
      refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      . rw [eU];ext z;simp only [Finset.mem_insert]
        constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
      . ext z;simp only [Finset.mem_insert]
        constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
      . refine .bi (d:=d0) hab (Or.inl hW') ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:= by
         rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
        rw [this];exact hl1
lemma fRb {R0 R1:ℕ -> ℕ} {m T:ℕ} (hR1:∀d a b,(R1 a=0∨R1 b=0) -> Al R1 d a b)
 {k t:ℕ} {d0:Bool} {a b:ℕ} {S S1:Finset ℕ}
 (hba:R1 a=0∨R1 b=0) (hb:Bi R0 d0 a b S S1) (hl:Live R0 m T k t S1)
 (hm:NSh m T (k+1) t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) :
 Live R1 m T k t S1∨∃k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':= by
 obtain ⟨hab,U,rfl,rfl,hal0⟩:=hb
 set Q:Set ℕ:={x|R1 x≠0} with hQ
 have hfr:op d0 a b∉C m (Q∪((insert a (insert b U):Finset ℕ):Set ℕ)):= by
  intro hg;apply hm k t (by omega) (by omega) (by omega)
  refine hl.steps.widen λ x hx=>?_
  simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
  rcases hx with rfl|hx
  . exact hg
  . exact Or.inl (Or.inr (by simp [hx]))
 have hfU:op d0 a b∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
 have hfR:R1 (op d0 a b)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
 have hm':NSh m T k t (C m (Q∪((insert (op d0 a b) U:Finset ℕ):Set ℕ))):= by
  intro q u hu hq hqt hs
  refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
  rintro x ((hx|hx)|hx)
  . exact Or.inr (Or.inl (Or.inl hx))
  . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
    rcases hx with rfl|hx
    . exact Or.inl rfl
    . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
  . exact Or.inr (Or.inr hx)
 rcases fR0 hR1 hl hm' with h|⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 . exact Or.inl h
 . set o:=op d0 a b with ho
   have nx:x≠o:=λ e=>hx (e▸hfR)
   have ny:y≠o:=λ e=>hy (e▸hfR)
   have hmV:o∈V:= by
    have:o∈insert x (insert y V):= by rw [← e1];simp
    simp at this;rcases this with h|h|h
    . exact absurd h.symm nx
    . exact absurd h.symm ny
    . exact h
   have eU:U=insert x (insert y (V.erase o)):= by
    ext z;by_cases hz:z=o
    . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
    . have:z∈insert o U↔z∈insert x (insert y V):= by rw [e1]
      simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
      exact this
   refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   . rw [eU];ext z;simp only [Finset.mem_insert]
     constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
   . ext z;simp only [Finset.mem_insert]
     constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
   . refine .bi hab hal0 ?_
     have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:= by
      rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
     rw [this];exact hl1
lemma cUB {R0:ℕ -> ℕ} {m T a k t:ℕ} {d':Bool} {x y:ℕ} {S S1 S2:Finset ℕ}
 (hu:Un m a S S1) (hfS:a^^^m∉S) (nx:x≠a^^^m) (ny:y≠a^^^m)
 (hb:Bi R0 d' x y S1 S2) (hl:Live R0 m T k t S2) :
 ∃S',Bi R0 d' x y S S'∧Live R0 m T (k+1) (t+1) S':= by
 obtain ⟨U,eS,eS1⟩:=hu
 obtain ⟨hxy,V,e1,e2,hal'⟩:=hb
 have hfU:a^^^m∉U:=λ h=>hfS (by rw [eS];simp [h])
 have hmV:a^^^m∈V:= by
  have:a^^^m∈insert x (insert y V):= by rw [← e1,eS1];simp
  simp at this;rcases this with h|h|h
  . exact absurd h.symm nx
  . exact absurd h.symm ny
  . exact h
 have eU:U=insert x (insert y (V.erase (a^^^m))):= by
  ext z;by_cases hz:z=a^^^m
  . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
  . have:z∈insert (a^^^m) U↔z∈insert x (insert y V):= by rw [← eS1,e1]
    simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
    exact this
 refine ⟨insert a (insert (op d' x y) (V.erase (a^^^m))),
  ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 . rw [eS,eU,Finset.insert_comm a x,Finset.insert_comm a y]
 . exact Finset.insert_comm _ _ _
 . refine .un ?_
   have:insert (a^^^m) (insert (op d' x y) (V.erase (a^^^m)))=insert (op d' x y) V:= by
    rw [Finset.insert_comm,Finset.insert_erase hmV]
   rw [this,← e2];exact hl
lemma StOk.frz {k z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S):StOk P T l k z (frz v) S:= by
 obtain ⟨b,h1,h2,h3⟩:=hs.bud
 refine ⟨frz_rep hs.rep,frz_wok hs.wok,frz_good hs.good,fWs hs.spok,b,h1,h2,?_⟩
 rw [h3];exact pCg λ j _=>by rw [frz_cnt]
lemma mvf (F:ℕ -> ℕ -> ℕ -> List W -> Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) (h:mv F l m g k t z v y=false) :
 node (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v pairsN=false ∧
 ∀s,t=s+1 -> ntC (pos' s) l (λ q z v=>tst (pos' s) l (k-s) v (λ y =>
  bif node (F (k-2) s) (pos' s) l m g (k-1-s-y) v.length z v (pairsP q) then true
  else prd s (λ s=>ntC (pos' s) l (λ q' z v=>tst (pos' s) l (k-1-s) v (λ y =>
   node (F (k-3) s) (pos' s) l m g (k-2-s-y) v.length z v (pairsQ q q')))
   m g (k-1-s-y) v.length z (q+1) v))) m g (k-s-y) v.length z 0 (frz v)=false:= by
 change (Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>ntC (pos s) l (λ q z v=>tst (pos s) l (k-s) v (λ y =>
  (Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC (pos s) l (λ q' z v=>tst (pos s) l (k-1-s) v (λ y =>
   node (F (k-3) s) (pos s) l m g (k-2-s-y) v.length z v (pairsQ q q')))
   m g (k-1-s-y) v.length z (q+1) v)) true
   (node (F (k-2) s) (pos s) l m g (k-1-s-y) v.length z v (pairsP q)):Bool))) m g (k-s-y) v.length z 0 v')
  (frz v))) true
  (node (F (k-1) t) (pos t) l m g (k-t-y) v.length z v pairsN):Bool)=false at h
 simp only [bR,pos_eq] at h
 cases h1:node (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v pairsN with
 | true=>rw [h1] at h;simp at h
 | false =>
  rw [h1,Bool.cond_false] at h
  refine ⟨rfl,?_⟩
  rintro s rfl
  dsimp only [prd] at h
  cases hp:pos' s<;>simp only [hp,cond_true,cond_false] at h ⊢<;>exact h
lemma NK.sizeB {m T k k' t:ℕ} {S S1:Finset ℕ} {d:Bool} {a b n y:ℕ} (hn:S.card=n) (hm:Min R m T (k'+1) t S) (hk:k'+1≤k)
 (hb:Bi R d a b S S1) (hl:Live R m T k' t S1) (hy:y=0∨(y=1∧n+t=k∧NK R m T (k'+1) t S)):S1.card≤k-t-y:= by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl|⟨rfl,h1,h2⟩
 . omega
 . have:=h2.1 d a b S1 k' rfl hb hl;omega
lemma NK.sizeU {m T k k' t:ℕ} {S S1:Finset ℕ} {a n y:ℕ} (hn:S.card=n) (hm:Min R m T (k'+1) (t+1) S) (hk:k'+1≤k)
 (hb:Un m a S S1) (hl:Live R m T k' t S1) (hy:y=0∨(y=1∧n+(t+1)=k∧NK R m T (k'+1) (t+1) S)):S1.card≤k-t-y:= by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl|⟨rfl,h1,h2⟩
 . omega
 . have:=h2.2 a S1 k' t rfl rfl hb hl;omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nB {f:ℕ -> List W -> Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(L_meta_90583.X -> L_meta_90583.X -> Bool) -> List L_meta_90583.X -> Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hgo:∀h xs,go h xs=false -> ∀a c:W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:node f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk P T l k z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:= by
 rw [node_eq _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSd X hs hm hk hd hn hSe hb hl ha hc h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSd X hs hm hk hd hn hSe hb.symm hl hc ha h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2,opC],by rw [e,opW_r]⟩) id⟩
lemma gSO {thr:ℕ} {f:ℕ -> List W -> Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hlt:thr < (opW d' a c).s)
 (hp:pair (mF n e (midO thr f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
 ∃z' r,f z' r=false∧StOk P T l k z' r S'∧∀w∈r,w=opW d' a c∨w∈v:= by
 exact gSm X hs hm hk hd hn hSe hb hl ha hc (mFmO hlt (pF0 (hs.spok a ha) (hs.spok c hc) hp d'))
lemma nOb {thr:ℕ} {f:ℕ -> List W -> Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(L_meta_90583.X -> L_meta_90583.X -> Bool) -> List L_meta_90583.X -> Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S') (hlt:thr < op d' x y)
 (hgo:∀h xs,go h xs=false -> ∀a c:W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:nodeO thr f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk P T l k z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:= by
 rw [nodeO_eq _ _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb hl ha hc (by rw [oWs2];exact hlt) h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [oWs2,opC];exact hlt) h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2,opC],by rw [e,opW_r]⟩) id⟩
lemma mvs {R:ℕ -> ℕ} (hR:RR R) {F:ℕ -> ℕ -> ℕ -> List W -> Bool}
 (hF:∀{R':ℕ -> ℕ},RR R' -> ∀(k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false -> StOk P T l k z v S -> Cod R' v -> ∀k'≤k,¬ Min R' m T k' t S)
 {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hcod:Cod R v) (hlen:2≤v.length)
 (h:mv F l m g k t z v y=false):∀k'≤k,Min R m T k' t S -> (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)) -> False:= by
 intro k' hk hm hy
 obtain ⟨hA,hN⟩:=mvf F l m g k t z v y h
 have hcard:=hs.rep.card
 have codB:∀{R':ℕ -> ℕ} {v r:List W} {o:ℕ},Cod R' v -> (∀w∈r,(w.s=o∧w.r=0)∨w∈v) -> Cod R' r:= by
  intro R' v r o hv hr w hw
  rcases hr w hw with ⟨_,h⟩|h
  . exact Or.inl h
  . exact hv w h
 have codU:∀{R':ℕ -> ℕ} {v r:List W} {a:W},Cod R' v -> (∀w∈r,w=notW l m a∨w∈v) -> Cod R' r:= by
  intro R' v r o hv hr w hw
  rcases hr w hw with h|h
  . exact Or.inl (by rw [h];rfl)
  . exact hv w h
 have hnoBi:∀{k0:ℕ} {d:Bool} {a b:ℕ} {S1:Finset ℕ},k'=k0+1 -> Bi R d a b S S1 -> Live R m T k0 t S1 -> False:= by
  intro k0 d a b S1 hk' hb hl
  subst hk'
  obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
  obtain ⟨z',r,hf,hst,hmem⟩:=nB X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (λ h xs hp a c ha hc hax hcy hxs=>by
   subst hxs
   refine pNf hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
   . intro e
     have:a.s=c.s:=congrArg L_meta_90583.X.s e
     exact hb.1 (by rw [← hax,← hcy,this])
   . by_contra hc'
     push Not at hc'
     obtain ⟨_,U,_,_,hal⟩:=hb
     have h1:a.r=R a.s:=(hcod a ha).resolve_left hc'.1
     have h2:c.r=R c.s:=(hcod c hc).resolve_left hc'.2
     have g1:a.r≠0:=hc'.1
     have g2:c.r≠0:=hc'.2
     rw [← hax,← hcy] at hal
     exact hR _ _ _ (by rw [← h1];exact g1) (by rw [← h2];exact g2) hal) hA
  exact hF hR _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
 classical
 let R1:ℕ -> ℕ:=λ x=>if x∈S then 3 else 0
 have hR1:RR R1:= by
  intro d' x y hx hy hal
  have hx':x∈S:= by by_contra h';simp [R1,h'] at hx
  have hy':y∈S:= by by_contra h';simp [R1,h'] at hy
  simp only [Al,R1,if_pos hx',if_pos hy'] at hal
  cases d'<;>simp at hal
 have hR1_2:∀d' x y,(R1 x=0∨R1 y=0) -> Al R1 d' x y:= by
  intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw [h]<;>cases d'<;>simp
 have hcodF:Cod R1 (frz v):= by
  intro w hw;right;obtain ⟨w0,hw0,rfl⟩:=fMm hw
  have hws:w0.s∈S:=hs.rep.mem.2 ⟨w0,hw0,rfl⟩
  simp [R1,hws]
 rcases fMv k' t S hm (by omega) with
  ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
  ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 . exact hnoBi rfl hb hl
 . obtain ⟨k,rfl⟩:∃j,k=j+2:=⟨k-2,by omega⟩
   have hl1:=hb.live hl
   have hfS:a^^^m∉S:=λ h=>hu.fresh hl1 hm.2 (sC _ _ (by simpa using h))
   have hmW1:NSh m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):= by
    intro q u hu' hq hqt hsol
    refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (sC _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
    rintro x ((hx|hx)|hx)
    . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
      exact Or.inr (Or.inl hxS)
    . have hsub:=hu.sub.2 hx;simp only [Finset.mem_insert] at hsub
      rcases hsub with rfl|hsub
      . exact Or.inl rfl
      . exact Or.inr (Or.inl hsub)
    . exact Or.inr (Or.inr hx)
   have hba:R1 (a^^^m)=0∨R1 c=0:=Or.inl (by simp [R1,hfS])
   rcases fRb hR1_2 hba hb hl hmW1 with hl'|⟨k1,d',x,y,S1',hk1,hx,hy',hb1,hl1'⟩
   . have hb1:Bi R1 d (a^^^m) c S1 S2:= by
      obtain ⟨hab,U,e1,e2,_⟩:=hb
      exact ⟨hab,U,e1,e2,hR1_2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
     have hsF:=hs.frz
     obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
     have h2:=hN t0 rfl
     obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nCs X (k:=k+1) hsF hm (by omega) (fLn v).symm (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) h2
     have hm1:Min R1 m T (k0+1) t0 S1:=⟨hb1.live hl',(hu.min hl1 hm.2).2⟩
     obtain ⟨y1,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
     have hf1:=(hF1 _).symm.trans hf1
     beta_reduce at hf1
     rw [Bool.cond_eq_ite] at hf1
     split_ifs at hf1 with hf2
     rw [Bool.not_eq_true] at hf2
     obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1 hl' hy1) hb1 hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact Or.inl (pPf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst1.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (λ e=>hb1.1 (by rw [← hcy,← e];rfl)))) hf2
     exact hF hR1 _ _ _ _ _ hf hst (codB (codU hcodF hmem1) hmem) k0 (by simpa using hk) (hb1.min hl' hm1.2)
   . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
     have hyS:y∈S:= by by_contra h';simp [R1,h'] at hy'
     obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (λ e=>hfS (e▸hxS)) (λ e=>hfS (e▸hyS)) hb1 hl1'
     exact hnoBi (by omega) hbC hlC
 . obtain ⟨k,rfl⟩:∃j,k=j+3:=⟨k-3,by omega⟩
   have hl1:=hb.live hl
   have hl2:=hu'.live hl1
   have hfS:a^^^m∉S:=λ h=>hu.fresh hl2 hm.2 (sC _ _ (by simpa using h))
   have hfS1:a'^^^m∉S1:=λ h=>hu'.fresh hl1 (hu.min hl2 hm.2).2 (sC _ _ (by simpa using h))
   have hfS':a'^^^m∉S:= by
    intro hmem
    have hne_a:a'^^^m≠a:= by
     intro eq;apply hne
     have:=congrArg (·^^^m) eq
     rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this
     exact this
    obtain ⟨U,eS,eS1⟩:=hu
    rw [eS,Finset.mem_insert] at hmem
    rcases hmem with h1|h1
    . exact hne_a h1
    . exact hfS1 (by rw [eS1];simp [h1])
   have hmW2:NSh m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):= by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (sC _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only [Finset.mem_insert] at h1
       rcases h1 with rfl|h1
       . exact Or.inl rfl
       . exact Or.inr (sC _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx|hx)|hx)
    . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
      exact Or.inr (Or.inr (Or.inl hxS))
    . have hsub2:=hu'.sub.2 hx;simp only [Finset.mem_insert] at hsub2
      rcases hsub2 with rfl|hsub2
      . exact Or.inl rfl
      . have hsub1:=hu.sub.2 hsub2;simp only [Finset.mem_insert] at hsub1
        rcases hsub1 with rfl|hsub1
        . exact Or.inr (Or.inl rfl)
        . exact Or.inr (Or.inr (Or.inl hsub1))
    . exact Or.inr (Or.inr (Or.inr hx))
   have hba:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=Or.inl (by simp [R1,hfS])
   rcases fRb hR1_2 hba hb hl hmW2 with hl'|⟨k1,d',x,y,S2',hk1,hx,hy',hb2,hl2'⟩
   . have hb1:Bi R1 d (a^^^m) (a'^^^m) S2 S3:= by
      obtain ⟨hab,U,e1,e2,_⟩:=hb
      exact ⟨hab,U,e1,e2,hR1_2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
     have hsF:=hs.frz
     obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
     have h2:=hN (t0+1) rfl
     obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nCs X (k:=k+2) hsF hm (by omega) (fLn v).symm (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) h2
     have hm1:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (hb1.live hl'),(hu.min hl2 hm.2).2⟩
     obtain ⟨y1,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
     have hf1:=(hF1 _).symm.trans hf1
     beta_reduce at hf1
     rw [Bool.cond_eq_ite] at hf1
     split_ifs at hf1 with hf2
     obtain ⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1
     obtain ⟨z2,r2,hf3,hst2,hmem2⟩:=nCs X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' (hb1.live hl') hy1) hu' (hb1.live hl') hwa' (by omega) hf1
     have hm2:Min R1 m T (k0+1) t0 S2:=⟨hb1.live hl',(hu'.min (hb1.live hl') hm1.2).2⟩
     obtain ⟨y2,hF3,hy2⟩:=tsS X hst2 hm2 (by omega)
     have hf3:=(hF3 _).symm.trans hf3
     beta_reduce at hf3
     obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb1 hl' hy2) hb1 hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact Or.inl (pQf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst2.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
     exact hF hR1 _ _ _ _ _ hf hst (codB (codU (codU hcodF hmem1) hmem2) hmem) k0 (by simpa using hk) (hb1.min hl' hm2.2)
   . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
     have hyS:y∈S:= by by_contra h';simp [R1,h'] at hy'
     obtain ⟨S1',hb1',hl1'⟩:=cUB hu' hfS1 (λ e=>hfS' (e▸hxS)) (λ e=>hfS' (e▸hyS)) hb2 hl2'
     obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (λ e=>hfS (e▸hxS)) (λ e=>hfS (e▸hyS)) hb1' hl1'
     exact hnoBi (by omega) hbC hlC
theorem ls0:∀(fuel:ℕ) {R:ℕ -> ℕ},RR R -> ∀(k t z:ℕ) (v:List W) (S:Finset ℕ),look l m g fuel k t z v=false -> StOk P T l k z v S -> Cod R v →
 ∀k'≤k,¬ Min R m T k' t S:= by
 intro fuel
 induction fuel with
 | zero=>intro R _ k t z v S h;simp [look] at h
 | succ fuel ih =>
  intro R hR k t z v S h hs hcod k' hk hm
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,pos_eq] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:= by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hm hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   exact mvs X hR (λ hR'=>ih hR') hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t:ℕ} {S:Finset ℕ} {Q:Set ℕ} (hl:Live R m T k t S) (hQ:(S:Set ℕ)⊆Q):Sol Z0 m T k Q:=hl.sol.mono le_rfl hQ
lemma Min.Z {m T k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S):Min Z0 m T k t S:=⟨h.1.rel λ d a b _=>al0 d a b,h.2⟩
lemma NK.toR {m T k t:ℕ} {S:Finset ℕ} (h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨λ d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel λ d a b _=>al0 d a b) (hl.rel λ d a b _=>al0 d a b),
  λ a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel λ d a b _=>al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound {R:ℕ -> ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0) -> Al R d a b) {K:ℕ} {f:ℕ -> ℕ -> ℕ -> List W -> Bool}
 (hF:∀(k t z:ℕ) (v:List W) (S:Finset ℕ),f k t z v=false -> StOk P T l k z v S -> (∀w∈v,w.r=R w.s) →
  ∀k'≤k,LGt R (max0 v) m T k' t S -> NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))) -> False)
 {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hcod:∀w∈v,w.r=R w.s) (hlen:2≤v.length)
 {k':ℕ} (hk:k'≤k) (hl:LGt R (max0 v) m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))))
 (hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T k' t S))
 (h2:mv (look l m g K) l m g k t z v y=false)
 (h1:∀(k0:ℕ) (d:Bool) (a b:ℕ) (S1:Finset ℕ),k'=k0+1 -> R a≠0 -> R b≠0 -> max0 v < op d a b →
  Bi Z0 d a b S S1 -> Live Z0 m T k0 t S1 →
  ∃z' r,f (k-1) t z' r=false∧StOk P T l (k-1) z' r S1∧∀w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:= by
 have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (C_mono Set.subset_union_right)⟩
 rcases fGt hR hR2 hl hmW with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 . exact mvs X hR (λ hR'=>ls0 X K hR') hs (λ w hw=>Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR,hmin.2⟩ (hy.imp id λ ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 . obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   obtain ⟨z',r,hf,hst,hmem⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have hfr:R (op d a b)=0:= by
    by_contra hne
    refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_)
    have hx':=hb.sub.2.2 hx
    simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl|hx'
    . exact Or.inl (Or.inl hne)
    . exact Or.inl (Or.inr hx')
   have hmaxr:max0 r≤op d a b:=max0_le λ w hw hr0=>by
    rcases hmem w hw with ⟨e1,_⟩|hwv
    . omega
    . have hle:w.s≤max0 v:=max0_mem_le hwv hr0
      omega
   refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) (hl1.mono hmaxr) ?_
   . intro w hw
     rcases hmem w hw with ⟨e1,e2⟩|h
     . rw [e1,e2,hfr]
     . exact hcod w h
   . intro q u hu' hq hqt hs'
     refine hmW (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
     rintro x ((hx|hx)|hx)
     . exact Or.inr (Or.inl (Or.inl hx))
     . have hx':=hb.sub.2.2 hx
       simp only [Finset.mem_insert] at hx'
       rcases hx' with rfl|hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
lemma or_false' {a b:Bool} (h:(Bool.rec (motive:=λ _=>Bool) b true a:Bool)=false):a=false∧b=false:= by
 clear X
 cases a<;>simp_all
theorem l1s {R:ℕ -> ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0) -> Al R d a b) {K:ℕ}:∀(fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
 lk1 l m g K fuel k t z v=false -> StOk P T l k z v S -> (∀w∈v,w.r=R w.s) →
  ∀k'≤k,LGt R (max0 v) m T k' t S -> NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))) -> False:= by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp [lk1] at h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>Bool.rec (motive:=λ _=>Bool) (mv (look l m g K) l m g k t z v y) true
   (nodeO (max0 v) (lk1 l m g K fuel (k-1) t) (pos t) l m g (k-t-y) v.length z v pairsS))) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,pos_eq] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:= by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (C_mono Set.subset_union_right)⟩
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   obtain ⟨hy1,hy2⟩:=or_false' X hy
   refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_
   subst hk'
   obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   have hcard:=hs.rep.card
   exact nOb X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hyk) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har:wa.r≠0:= by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:= by rw [hcod wc hwc,hcy];exact hb'
    exact pAny hp (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr) (λ e=>hb.1 (by rw [← hax,← hcy];exact congrArg L_meta_90583.X.s e))) hy1
end sound
lemma lz_lg (Z i:ℕ) (h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:= by
 have hA:AA.testBit i=true:= by
  simp only [lz,nl,Nat.testBit_and,Bool.and_eq_true] at h;exact h.1
 have hT:TG.testBit i=true:= by
  have:=congrArg (λ x=>x.testBit i) AA_TG
  simp [hA] at this;exact this
 have m1:(mz Z).testBit i=true:= by simp [mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:= by
  simp only [mz,no,Nat.testBit_or,Nat.shiftLeft_eq,Bool.or_eq_true]
  right
  change (lz Z <<< NN).testBit (NN+i)=true
  rw [Nat.testBit_shiftLeft];simp [h]
 refine ⟨⟨m1,m2,?_,?_⟩,hA⟩
 . simp only [tz,nl,Nat.testBit_and,hT,m1];rfl
 . simp only [tz,nl,Nat.testBit_and]
   rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
lemma segGood_eq {w o:ℕ} {s:ℕ×ℕ} (h:segGood w o s=true) {i j:ℕ} (h1:s.1 < i) (h2:i < s.2) (h3:s.1 < j) (h4:j < s.2) :
 w.testBit (o+i)=w.testBit (o+j):= by
 have key:∀i,s.1 < i -> i < s.2 -> w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2-s.1-1)).testBit (i-s.1-1):= by
  intro i h1 h2
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show o+s.1+1+(i-s.1-1)=o+i by omega]
  simp [show i-s.1-1 < s.2-s.1-1 by omega]
 rw [key i h1 h2,key j h3 h4]
 simp only [segGood,Bool.or_eq_true,Nat.beq_eq] at h
 rcases h with h|h<;>rw [h]
 . simp
 . rw [Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
   simp [show i-s.1-1 < s.2-s.1-1 by omega,show j-s.1-1 < s.2-s.1-1 by omega]
lemma wGd {w:ℕ} (hw:w∈rawG) (Z:ℕ):Good (lz Z) (w&&&mz Z):= by
 have h:=List.all_eq_true.1 raw_good w hw
 simp only [Bool.and_eq_true,List.all_eq_true] at h
 refine ⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩<;>obtain ⟨s,hs,a1,a2,a3,a4⟩:=hij
 . have:=segGood_eq (h.1 s hs) a1 a2 a3 a4
   simp only [Nat.zero_add] at this
   rw [Nat.testBit_and,Nat.testBit_and,this,(lz_lg Z i h1).1.1,(lz_lg Z j h2).1.1]
 . have:=segGood_eq (h.2 s hs) a1 a2 a3 a4
   rw [Nat.testBit_and,Nat.testBit_and,this,(lz_lg Z i h1).1.2.1,(lz_lg Z j h2).1.2.1]
noncomputable section
end
lemma pL_cons (d:ℕ) (L:List ℕ):pL (d :: L)=2 ^ 5*pL L+d:= by
 change (pL L <<< 5)+d=_;rw [Nat.shiftLeft_eq];ring
lemma pL_pk (L:List ℕ):pL L=pk L.length (λ j=>L.getD j 0):= by
 induction L with
 | nil=>simp [pL,pk]
 | cons d L ih =>
  rw [pL_cons,ih,pk,pk,List.length_cons,Finset.sum_range_succ',Finset.mul_sum]
  simp only [Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ]
  congr 1
  refine Finset.sum_congr rfl λ j _=>?_
  rw [show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma pL_bit {L:List ℕ} (h:∀d∈L,d≤1):∀i,(pL L).testBit i=true↔(i % 5=0∧i / 5 < L.length∧L.getD (i / 5) 0=1):= by
 induction L with
 | nil=>intro i;simp [pL]
 | cons d L ih =>
  intro i
  have hd:=h d (by simp)
  have ih:=ih λ x hx=>h x (by simp [hx])
  rw [pL_cons,Nat.testBit_two_pow_mul_add _ (by omega)]
  split_ifs with hi
  . have:i / 5=0:= by omega
    rw [this]
    rcases Nat.eq_zero_or_pos i with rfl|hp
    . interval_cases d<;>simp
    . constructor
      . intro hb
        have:d.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
        rw [this] at hb;simp at hb
      . intro hb;omega
  . rw [ih,show i / 5=(i-5) / 5+1 by omega]
    simp only [List.length_cons,List.getD_cons_succ]
    constructor
    . rintro ⟨a,b,c⟩;exact ⟨by omega,by omega,c⟩
    . rintro ⟨a,b,c⟩;exact ⟨by omega,by omega,c⟩
lemma pL_isPk {L:List ℕ} (h:∀d∈L,d≤1):isPk L.length (pL L):=λ i hi=>by
 have:=(pL_bit h i).1 hi;exact ⟨this.1,this.2.1⟩
lemma kWs (l:ℕ) (P:List ℕ) (s:ℕ):SpOk l (mkW l P s):=mWs l _ _ _ _ _
lemma mkW_ok (l:ℕ) (P:List ℕ) (s:ℕ):WOk P (mkW l P s):= by
 have h01:∀f:ℕ -> Bool,∀d∈P.map (λ n=>bit01 (f n)),d≤1:= by
  intro f d hd;simp only [List.mem_map] at hd
  obtain ⟨n,_,rfl⟩:=hd;cases f n<;>simp [bit01]
 have bt:∀f:ℕ -> Bool,∀j < P.length,(pL (P.map λ n=>bit01 (f n))).testBit (5*j)=true -> f (P.getD j 0)=true:= by
  intro f j hj h
  have h:=((pL_bit (h01 f) _).1 h).2.2
  rw [show 5*j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  simp at h ⊢
  cases hf:f P[j]<;>simp [bit01,hf] at h ⊢
 refine ⟨?_,?_,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
 . have:=pL_isPk (h01 λ n=>Nat.beq (Nat.land s n) 0);rwa [List.length_map] at this
 . have:=pL_isPk (h01 λ n=>Nat.beq (Nat.land s n) n);rwa [List.length_map] at this
 . exact Nat.eq_of_beq_eq_true (bt (λ n=>Nat.beq (Nat.land s n) 0) j hj h)
 . exact Nat.eq_of_beq_eq_true (bt (λ n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
end
lemma frc_eq (v:List W):∀h,frc v h=h v:= by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change st w.s (λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>frc v λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN⟩ :: r))=_
  simp only [st_eq];rw [ih]
lemma aSf {d:Bool} {l:ℕ} {v:List W}:∀{c:ℕ} {h:List W -> Bool},(∀i,c.testBit i=true -> l.testBit i=true) -> anySub d l v c h=false →
 ∀r,r.Sublist v -> (∀i,l.testBit i=true -> c.testBit i=true∨(cov d l r).testBit i=true) -> h r=false:= by
 induction v with
 | nil=>intro c h _ hh r hr _;rw [List.sublist_nil.1 hr];exact hh
 | cons w v ih =>
  intro c h hcl hh r hr hcov
  change (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
   (st (Nat.lor c (sp d l w.s)) λ c=>anySub d l v c λ r=>h (w :: r)):Bool)=false at hh
  rw [bR,bR,st_eq] at hh
  cases h1:anySub d l v (Nat.lor c (sp d l w.s)) (λ r=>h (w :: r)) with
  | true=>rw [h1] at hh;simp at hh
  | false =>
   rw [h1,Bool.cond_false] at hh
   have hc2:∀i,(cov d l v).testBit i=true -> l.testBit i=true:= by
    intro i hi
    obtain ⟨w',_,hw'⟩:=(cvB _ _ _ _).1 hi
    rw [spB,Bool.and_eq_true] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have:Nat.beq (Nat.lor c (cov d l v)) l=true:= by
     rw [Nat.beq_eq]
     apply Nat.eq_of_testBit_eq;intro i
     rw [no,Nat.testBit_or]
     cases hli:l.testBit i with
     | false =>
      by_contra hc
      rw [Bool.not_eq_false,Bool.or_eq_true] at hc
      rcases hc with h|h
      . rw [hcl i h] at hli;simp at hli
      . rw [hc2 i h] at hli;simp at hli
     | true =>
      rcases hcov i hli with h|h
      . rw [h];rfl
      . obtain ⟨w',hw',h2⟩:=(cvB _ _ _ _).1 h
        rw [(cvB d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw [this,Bool.cond_true] at hh
    exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
    . intro i hi
      rw [no,Nat.testBit_or,Bool.or_eq_true] at hi
      rcases hi with h|h
      . exact hcl i h
      . rw [spB,Bool.and_eq_true] at h;exact h.1
    . intro i hi
      rw [no,Nat.testBit_or,Bool.or_eq_true]
      rcases hcov i hi with h|h
      . exact Or.inl (Or.inl h)
      . change (Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h
        rw [no,Nat.testBit_or,Bool.or_eq_true] at h
        rcases h with h|h
        . exact Or.inl (Or.inr h)
        . exact Or.inr h
lemma addS_cons (o w:W) (t:List W):addS o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t:= by
 change Bool.rec (motive:=λ _=>List W) (w :: addS o t) (Bool.rec (motive:=λ _=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (λ a b=>b.s < a.s)
lemma addS_spec {o:W} {v:List W} (hv:Srt v):Srt (addS o v)∧(∀w∈addS o v,w=o∨w∈v) ∧
 (∃w∈addS o v,w.s=o.s)∧∀w∈v,w∈addS o v:= by
 induction v with
 | nil=>exact ⟨List.pairwise_singleton _ _,by simp [addS],⟨o,by simp [addS],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=List.pairwise_cons.1 hv
  obtain ⟨i1,i2,i3,i4⟩:=ih hp.2
  rw [addS_cons]
  cases h1:Nat.ble x.s o.s with
  | true =>
   have hle:=Nat.le_of_ble_eq_true h1
   cases h2:Nat.beq o.s x.s with
   | true=>exact ⟨hv,λ w hw=>Or.inr hw,⟨x,by simp,(Nat.eq_of_beq_eq_true h2).symm⟩,λ w hw=>hw⟩
   | false =>
    have hne:o.s≠x.s:=λ e=>by rw [e,Nat.beq_refl] at h2;simp at h2
    refine ⟨List.pairwise_cons.2 ⟨λ w hw=>?_,hv⟩,λ w hw=>by simpa using hw,⟨o,by simp,rfl⟩,λ w hw=>List.mem_cons_of_mem _ hw⟩
    simp only [List.mem_cons] at hw
    rcases hw with rfl|hw
    . omega
    . have:=hp.1 w hw;omega
  | false =>
   have hlt:o.s < x.s:= by
    by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h1;simp at h1
   refine ⟨List.pairwise_cons.2 ⟨λ w hw=>?_,i1⟩,λ w hw=>?_,?_,λ w hw=>?_⟩
   . rcases i2 w hw with rfl|h
     . exact hlt
     . exact hp.1 w h
   . simp only [Bool.cond_false,List.mem_cons] at hw ⊢
     rcases hw with rfl|hw
     . simp
     . rcases i2 w hw with h|h<;>simp [h]
   . obtain ⟨w,hw,e⟩:=i3;exact ⟨w,by simp [hw],e⟩
   . simp only [Bool.cond_false,List.mem_cons] at hw ⊢
     rcases hw with rfl|hw
     . simp
     . exact Or.inr (i4 w hw)
lemma aSp (l:ℕ) (P:List ℕ) (m:ℕ) (L:List ℕ):Srt (avl l P m L)∧(∀w∈avl l P m L,∃x∈L,w=mkW l P (x&&&m)) ∧
 ∀x∈L,x&&&m≠0 -> x&&&m≠m -> ∃w∈avl l P m L,w.s=x&&&m:= by
 induction L with
 | nil=>exact ⟨List.Pairwise.nil,by simp [avl],by simp⟩
 | cons y L ih =>
  obtain ⟨i1,i2,i3⟩:=ih
  have e:avl l P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then avl l P m L else bif Nat.beq (Nat.land y m) m then avl l P m L else addS (mkW l P (Nat.land y m)) (avl l P m L):= by
   change Bool.rec (motive:=λ _=>List W) (Bool.rec (motive:=λ _=>List W) (addS (mkW l P (Nat.land y m)) (avl l P m L)) (avl l P m L) (Nat.beq (Nat.land y m) m)) (avl l P m L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
  have old:∀w∈avl l P m L,∃x∈y :: L,w=mkW l P (x&&&m):=λ w hw=>by
   obtain ⟨x,hx,e⟩:=i2 w hw;exact ⟨x,by simp [hx],e⟩
  rw [e]
  cases h1:Nat.beq (Nat.land y m) 0 with
  | true =>
   refine ⟨i1,old,λ x hx h2 h3=>?_⟩
   simp only [List.mem_cons] at hx
   rcases hx with rfl|hx
   . exact absurd (Nat.eq_of_beq_eq_true h1) h2
   . exact i3 x hx h2 h3
  | false =>
   cases h1':Nat.beq (Nat.land y m) m with
   | true =>
    refine ⟨i1,old,λ x hx h2 h3=>?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl|hx
    . exact absurd (Nat.eq_of_beq_eq_true h1') h3
    . exact i3 x hx h2 h3
   | false =>
    obtain ⟨j1,j2,j3,j4⟩:=addS_spec (o:=mkW l P (Nat.land y m)) i1
    refine ⟨j1,λ w hw=>?_,λ x hx h2 h3=>?_⟩
    . rcases j2 w hw with rfl|h
      . exact ⟨y,by simp,rfl⟩
      . exact old w h
    . simp only [List.mem_cons] at hx
      rcases hx with rfl|hx
      . exact j3
      . obtain ⟨w,hw,e⟩:=i3 x hx h2 h3;exact ⟨w,j4 w hw,e⟩
lemma pairsC_false {H:ℕ} {h:X -> X -> Bool} {xs:List X} (hp:pairsC H h xs=false) :
 xs.Pairwise (λ a b=>hb H (a.s+b.s)=true -> h a b=false):= by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (pairsC H h r) true
   (scan (λ x=>Bool.rec (motive:=λ _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r):Bool)=false at hp
  rw [bR] at hp
  rw [List.pairwise_cons]
  constructor
  . intro b hbm hi
    have h1:scan (λ x=>Bool.rec (motive:=λ _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r=false:= by
     revert hp
     cases scan (λ x=>Bool.rec (motive:=λ _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=sF0 h1 b hbm
    beta_reduce at h2
    rw [bR] at h2
    have h3:hb H (Nat.add a.s b.s)=true:=hi
    rwa [h3,Bool.cond_true] at h2
  . apply ih;revert hp;cases pairsC H h r<;>simp
lemma hb_mod (H x:ℕ):hb H x=hb H (x % MM):= by
 unfold hb
 change Nat.beq ((H >>> (x % MM))&&&1) 1=Nat.beq ((H >>> (x % MM % MM))&&&1) 1
 rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0) -> Al R d a b) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ×ℕ)}
 (hM:mFl M=true) (h:∀p∈M,topC l m g K p.1 p.2 k t z v=false) (hs:StOk P T l k z v S) (hcod:∀w∈v,w.r=R w.s)
 (hmax0:max0 v=0)
 {k':ℕ} (hk:k'≤k) (hl:Live Z0 m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:= by
 simp only [mFl,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.any_eq_true] at hM
 obtain ⟨hM1,p0,hp0,hp1⟩:=hM
 have un:∀p∈M,2≤v.length∧tst (pos' t) l (k+1-t) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
  (node (lk1 l m g K K (k-1) t) (pos' t) l m g (k-t-y) v.length z v (λ h xs=>pairsC p.1 h (fs xs))))=false:= by
  intro p hp
  have h:=h p hp
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (node (lk1 l m g K K (k-1) t) (pos t) l m g (k-t-y) v.length z v (λ h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,pos_eq] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   refine ⟨?_,h⟩
   by_contra hc
   rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,hmW.mono (C_mono Set.subset_union_right)⟩
 obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
 have un2:=λ p hp=>(hFy _).symm.trans (un p hp).2
 have hlgt:LGt R (max0 v) m T k' t S:= by rw [hmax0];exact hl.toGt0 hmin.2
 refine one_sound X hR hR2 (K:=K) (f:=lk1 l m g K K) (l1s X hR hR2 (K:=K) K) hs hcod (un p0 hp0).1 hk hlgt hmW hyk ?_ ?_
 . have:=(or_false' X (un2 p0 hp0)).2
   rw [bR,hp1,cond_true] at this;exact this
 . intro k0 d a b S1 hk' ha hb' _ hbi hl1
   subst hk'
   obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   have hcard:=hs.rep.card
   obtain ⟨p,hpM,hpb⟩:=hM1 ((a+b) % MM) (Nat.mod_lt _ (by decide))
   rw [← hb_mod] at hpb
   exact nB X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1 hyk) hbi hl1 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har:wa.r≠0:= by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:= by rw [hcod wc hwc,hcy];exact hb'
    have hpw:=pairsC_false hp
    have:Std.Symm (λ u w:L_meta_90583.X=>hb p.1 (u.s+w.s)=true -> (h u w=false∨h w u=false)) :=
     ⟨λ u w h e=>(h (by rw [Nat.add_comm];exact e)).symm⟩
    exact (hpw.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true -> (h u w=false∨h w u=false)) λ h e=>Or.inl (h e)).forall
     (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr)
     (λ e=>hbi.1 (by rw [← hax,← hcy];exact congrArg L_meta_90583.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw [hax,hcy];exact hpb)) (or_false' X (un2 p hpM)).1
end sound
def WZ (E:List (ℕ×ℕ)) (Z:ℕ):Set ℕ:={x|∃w∈rawL E,x=w&&&mz Z}
def Imp (E:List (ℕ×ℕ)) (Z L:ℕ):Prop:=∀q < L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
lemma tz_sub {Z Z':ℕ} (h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':= by
 simp only [tz,nl,Nat.and_assoc];rw [Nat.and_comm (mz Z),h]
lemma Im_WZ {E:List (ℕ×ℕ)} {Z Z':ℕ} (h:mz Z'&&&mz Z=mz Z') {S:Finset ℕ} (hS:(S:Set ℕ)⊆WZ E Z):Im (mz Z') S⊆WZ E Z':= by
 rintro x ⟨y,hy,rfl⟩
 obtain ⟨w,hw,rfl⟩:=hS hy
 exact ⟨w,hw,by simp only [Nat.and_assoc];rw [Nat.and_comm (mz Z),h]⟩
lemma sEq {P:List ℕ} {v:List W} (hw:∀w∈v,WOk P w):sumc v=pk P.length (cnt v):= by
 induction v with
 | nil=>simp [sumc,pk,cnt]
 | cons w v ih =>
  change w.c+sumc v=_
  rw [ih λ x hx=>hw x (by simp [hx]),fl_pk (hw w (by simp)),pk_add]
  exact pCg λ j _=>by rw [cCs]
lemma pk16 (Q:List (ℕ×ℕ)) (K:ℕ):pL (Q.map λ e=>16+(K-e.2))=pk (PZ Q).length (λ j=>16+(K-(Q.getD j (0,K)).2)):= by
 rw [pL_pk,PZ,List.length_map,List.length_map]
 refine pCg λ j hj=>?_
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ×ℕ)) (Z:ℕ):ℕ -> ℕ:=λ s=>if s∈WZ E Z then 3 else 0
lemma RZ_set (E:List (ℕ×ℕ)) (Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:= by
 ext x;simp only [RZ,Set.mem_setOf_eq];split_ifs with h<;>simp [h]
lemma RZ_R (E:List (ℕ×ℕ)) (Z:ℕ):RR (RZ E Z):= by
 intro d a b ha hb h
 have h3:∀x,RZ E Z x≠0 -> RZ E Z x=3:= by
  intro x hx;unfold RZ at hx ⊢;split_ifs at hx ⊢ with h
  . rfl
  . simp at hx
 unfold Al at h
 rw [h3 a ha,h3 b hb] at h
 cases d<;>simp at h
lemma RZ_R2 (E:List (ℕ×ℕ)) (Z:ℕ):∀d a b,(RZ E Z a=0∨RZ E Z b=0) -> Al (RZ E Z) d a b:= by
 intro d a b h
 unfold Al
 rcases h with h|h<;>rw [h]<;>simp
lemma hPk {p:ℕ} {v:List W} (h:p=0∨∃w∈v,w.s=p):hasP p v=true:= by
 unfold hasP
 rw [bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 . rfl
 . have:(List.rec (motive:=λ _=>Bool) false (λ w' _ ih=>Bool.rec (motive:=λ _=>Bool) ih true (Nat.beq w'.s w.s)) v:Bool)=true:= by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change (Bool.rec (motive:=λ _=>Bool) (List.rec (motive:=λ _=>Bool) false (λ w' _ ih=>Bool.rec (motive:=λ _=>Bool) ih true (Nat.beq w'.s w.s)) v:Bool) true (Nat.beq x.s w.s):Bool)=true
     rw [bR]
     simp only [List.mem_cons] at hw
     rcases hw with rfl|hw
     . rw [Nat.beq_refl];rfl
     . rw [ih hw];cases Nat.beq x.s w.s<;>rfl
   rw [this];cases Nat.beq w.s 0<;>rfl
lemma rLs {E:List (ℕ×ℕ)} (hE:∀e∈E,e∈six) {w:ℕ} (hw:w∈rawL E):w∈rawG:= by
 simp only [rawG,rawL,List.mem_append,List.mem_map] at hw ⊢
 rcases hw with h|⟨e,he,rfl⟩
 . exact Or.inl h
 . exact Or.inr ⟨e,hE e he,rfl⟩
theorem iOL {E Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hE:E=[]∨∃e∈six,E=[e]∧Imp [] Z L) (hp:pOk Z Q=true) (hL:L≤15)
 (hI:∀e∈Q,Imp E e.1 e.2)
 (hk:k < L) (hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z)) (hl:Live Z0 (mz Z) (tz Z) k t S)
 (hmin:∀q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
 (hb:(∃e∈Q,L≤e.2)∨∃M:List (ℕ×ℕ),mFl M=true∧∀p∈M,chk E Q Z (L-1) t p.1 p.2=false):False:= by
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb:∀{x y:ℕ},Nat.beq x y=false -> x≠y:=λ h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀e∈E,e∈six:= by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  . simp
  . intro e' he';simp only [List.mem_singleton] at he';rw [he'];exact he
 classical
 have hCS:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):= by
  rintro x (hx|hx)
  . exact hS hx
  . exact Or.inr hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(NSh.of_sol hmin).mono hCS⟩
 have hbd:∀x∈S,x&&&mz Z=x:= by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  . rw [Nat.and_assoc,Nat.and_self]
  . simp at h;rcases h with rfl|rfl<;>simp
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hSW:(S:Set ℕ)⊆WZ E Z:= by
  intro x hx
  rcases hS hx with h|h
  . exact h
  . simp at h;rcases h with rfl|rfl
    . exact absurd hx h0
    . exact absurd hx h1
 have hproj:∀e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:= by
  intro e he
  obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
  exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀e∈Q,∀q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):= by
  intro e he q hq hs
  have h3:=(hproj e he).1
  rw [tz_sub h3] at hs
  exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 rcases hb with ⟨e,he,hle⟩|hb
 . have h3:=hproj e he
   obtain ⟨q',hq',hs'⟩:=hm.const h3.1 (by rw [tz_sub h3.1];exact h3.2.1) (by rw [tz_sub h3.1];exact h3.2.2)
   exact hno e he q' (by omega) hs'
 have hpw:pwr E Z=0∨pwr E Z∈S:= by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  . exact Or.inl rfl
  . by_contra hc
    push Not at hc
    refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
    intro x hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    simp only [rawL,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton] at hw
    rcases hw with hw|rfl
    . exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
    . have hx:xw e&&&mz Z∈S:= by simpa using hx
      exact absurd (show pwr [e] Z∈S from hx) hc.2
 obtain ⟨M,hMf,hchk⟩:=hb
 obtain ⟨a1,a2,a3⟩:=aSp (lz Z) (PZ Q) (mz Z) (rawL E)
 set v:=(avl (lz Z) (PZ Q) (mz Z) (rawL E)).filter (λ w=>decide (w.s∈S)) with hv
 have hsub:v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL E)):=List.filter_sublist
 have hnd:(v.map W.s).Nodup:= by
  rw [List.Nodup,List.pairwise_map]
  exact (a1.sublist hsub).imp λ h=>Nat.ne_of_gt h
 have hrep:Rep v S:= by
  refine ⟨hnd,Finset.ext λ x=>?_⟩
  rw [List.mem_toFinset,List.mem_map]
  constructor
  . rintro ⟨w,hw,rfl⟩
    rw [hv,List.mem_filter] at hw;simpa using hw.2
  . intro hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e▸hx)) (λ e=>h1 (e▸hx))
    exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok:∀w∈v,WOk (PZ Q) w:= by
  intro w hw
  obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _ _
 have hcod:∀w∈v,w.r=RZ E Z w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
  have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩
  change 3=RZ E Z (x&&&mz Z)
  rw [RZ,if_pos this]
 have hgood:∀w∈v,Good (lz Z) w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wGd (rLs hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:= by simp [PZ]
 have hPget:∀j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L-1)).1∧Q.getD j (0,L-1)∈Q:= by
  intro j hj
  rw [hPlen] at hj
  simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ _=>16)) (tz Z):= by
  refine ⟨λ i hi=>lz_lg Z i hi,λ j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj
    have h3:=hproj _ e2
    rw [e1,tz_sub h3.1];exact h3
  . rw [pL_pk,List.length_map,hPlen]
    refine pCg λ j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L-1) (λ j=>L-1-(Q.getD j (0,L-1)).2) S:= by
  intro j hj q hq
  obtain ⟨e1,e2⟩:=hPget j hj
  have hq':q+(L-1-(Q.getD j (0,L-1)).2) < L-1:=hq
  rw [e1];exact hno _ e2 q (by omega)
 have hle:=cLe X hrep hwok hcl hm (by omega)
 have hst:StOk (PZ Q) (tz Z) (lz Z) (L-1) (pL (Q.map λ e=>16+(L-1-e.2))-sumc v) v S:= by
  have hspok:∀w∈v,SpOk (lz Z) w:=λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact kWs _ _ _
  refine ⟨hrep,hwok,hgood,hspok,_,λ j _=>by omega,hcl,?_⟩
  rw [sEq hwok,pk16,pSb]
  intro j hj;have:=hle j hj;omega
 have hcov:∀i,(lz Z).testBit i=true -> (0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:= by
  intro i hli
  right
  rw [cvB]
  obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
  obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
  exact ⟨w',hw',by rw [spB,hli,pos_eq,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble:Nat.ble v.length (Nat.sub (Nat.succ (L-1)) t)=true:=Nat.ble_eq_true_of_le (by
  change v.length≤L-1+1-t;omega)
 have hhas:hasP (pwr E Z) v=true:=hPk (hpw.imp id λ h=>hrep.mem.1 h)
 have all:∀p∈M,topC (lz Z) (mz Z) (pL (Q.map λ _=>16)) (L-1) p.1 p.2 (L-1) t (pL (Q.map λ e=>16+(L-1-e.2))-sumc v) v=false:= by
  intro p hpM
  have h2:=hchk p hpM
  simp only [chk,frc_eq,st_eq] at h2
  have h3:=aSf (by simp) h2 v hsub hcov
  simp only [stV,bR,hhas,hble,Bool.cond_true] at h3
  exact chS X (f:=λ z r=>topC (lz Z) (mz Z) _ (L-1) p.1 p.2 (L-1) t z r) (λ h=>rfl) hst hm (by omega) h3
 have hmax0:max0 v=0:=max0_zero λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);simp [mkW,mkWC]
 refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod hmax0 (by omega) hl ?_
 intro q u _ hq _ hs
 rw [RZ_set] at hs
 refine hmin q hq (hs.sol.mono le_rfl ?_)
 rintro x ((hx|hx)|hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
theorem imp_of {E Q:List (ℕ×ℕ)} {Z L:ℕ} (hE:E=[]∨∃e∈six,E=[e]∧Imp [] Z L) (hp:pOk Z Q=true) (hL:L≤15) (hI:∀e∈Q,Imp E e.1 e.2)
 (hb:(∃e∈Q,L≤e.2)∨∀t < L,∃M:List (ℕ×ℕ),mFl M=true∧∀p∈M,chk E Q Z (L-1) t p.1 p.2=false):Imp E Z L:= by
 intro q hq hsol
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb:∀{x y:ℕ},Nat.beq x y=false -> x≠y:=λ h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀e∈E,e∈six:= by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  . simp
  . intro e' he';simp only [List.mem_singleton] at he';rw [he'];exact he
 classical
 have hex:∃q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)):=⟨q,hsol⟩
 have hqL:Nat.find hex < L:=lt_of_le_of_lt (Nat.find_min' hex hsol) hq
 obtain ⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec hex).live
 have hCS:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):= by
  rintro x (hx|hx)
  . exact hS hx
  . exact Or.inr hx
 have hkeq:k=Nat.find hex:=le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(NSh.of_sol λ q' hq'=>Nat.find_min hex (by omega)).mono hCS⟩
 have hbd:∀x∈S,x&&&mz Z=x:= by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  . rw [Nat.and_assoc,Nat.and_self]
  . simp at h;rcases h with rfl|rfl<;>simp
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hSW:(S:Set ℕ)⊆WZ E Z:= by
  intro x hx
  rcases hS hx with h|h
  . exact h
  . simp at h;rcases h with rfl|rfl
    . exact absurd hx h0
    . exact absurd hx h1
 have hproj:∀e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:= by
  intro e he
  obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
  exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀e∈Q,∀q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):= by
  intro e he q hq hs
  have h3:=(hproj e he).1
  rw [tz_sub h3] at hs
  exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 rcases hb with ⟨e,he,hle⟩|hb
 . have h3:=hproj e he
   obtain ⟨q',hq',hs'⟩:=hm.const h3.1 (by rw [tz_sub h3.1];exact h3.2.1) (by rw [tz_sub h3.1];exact h3.2.2)
   exact hno e he q' (by omega) hs'
 have hpw:pwr E Z=0∨pwr E Z∈S:= by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  . exact Or.inl rfl
  . by_contra hc
    push Not at hc
    refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
    intro x hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    simp only [rawL,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton] at hw
    rcases hw with hw|rfl
    . exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
    . have hx:xw e&&&mz Z∈S:= by simpa using hx
      exact absurd (show pwr [e] Z∈S from hx) hc.2
 obtain ⟨M,hMf,hchk⟩:=hb t (by omega)
 obtain ⟨a1,a2,a3⟩:=aSp (lz Z) (PZ Q) (mz Z) (rawL E)
 set v:=(avl (lz Z) (PZ Q) (mz Z) (rawL E)).filter (λ w=>decide (w.s∈S)) with hv
 have hsub:v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL E)):=List.filter_sublist
 have hnd:(v.map W.s).Nodup:= by
  rw [List.Nodup,List.pairwise_map]
  exact (a1.sublist hsub).imp λ h=>Nat.ne_of_gt h
 have hrep:Rep v S:= by
  refine ⟨hnd,Finset.ext λ x=>?_⟩
  rw [List.mem_toFinset,List.mem_map]
  constructor
  . rintro ⟨w,hw,rfl⟩
    rw [hv,List.mem_filter] at hw;simpa using hw.2
  . intro hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e▸hx)) (λ e=>h1 (e▸hx))
    exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok:∀w∈v,WOk (PZ Q) w:= by
  intro w hw
  obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _ _
 have hcod:∀w∈v,w.r=RZ E Z w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
  have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩
  change 3=RZ E Z (x&&&mz Z)
  rw [RZ,if_pos this]
 have hgood:∀w∈v,Good (lz Z) w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wGd (rLs hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:= by simp [PZ]
 have hPget:∀j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L-1)).1∧Q.getD j (0,L-1)∈Q:= by
  intro j hj
  rw [hPlen] at hj
  simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ _=>16)) (tz Z):= by
  refine ⟨λ i hi=>lz_lg Z i hi,λ j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj
    have h3:=hproj _ e2
    rw [e1,tz_sub h3.1];exact h3
  . rw [pL_pk,List.length_map,hPlen]
    refine pCg λ j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L-1) (λ j=>L-1-(Q.getD j (0,L-1)).2) S:= by
  intro j hj q hq
  obtain ⟨e1,e2⟩:=hPget j hj
  have hq':q+(L-1-(Q.getD j (0,L-1)).2) < L-1:=hq
  rw [e1];exact hno _ e2 q (by omega)
 have hle:=cLe X hrep hwok hcl hm (by omega)
 have hst:StOk (PZ Q) (tz Z) (lz Z) (L-1) (pL (Q.map λ e=>16+(L-1-e.2))-sumc v) v S:= by
  have hspok:∀w∈v,SpOk (lz Z) w:=λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact kWs _ _ _
  refine ⟨hrep,hwok,hgood,hspok,_,λ j _=>by omega,hcl,?_⟩
  rw [sEq hwok,pk16,pSb]
  intro j hj;have:=hle j hj;omega
 have hcov:∀i,(lz Z).testBit i=true -> (0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:= by
  intro i hli
  right
  rw [cvB]
  obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
  obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
  exact ⟨w',hw',by rw [spB,hli,pos_eq,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble:Nat.ble v.length (Nat.sub (Nat.succ (L-1)) t)=true:=Nat.ble_eq_true_of_le (by
  change v.length≤L-1+1-t;omega)
 have hhas:hasP (pwr E Z) v=true:=hPk (hpw.imp id λ h=>hrep.mem.1 h)
 have all:∀p∈M,topC (lz Z) (mz Z) (pL (Q.map λ _=>16)) (L-1) p.1 p.2 (L-1) t (pL (Q.map λ e=>16+(L-1-e.2))-sumc v) v=false:= by
  intro p hpM
  have h2:=hchk p hpM
  simp only [chk,frc_eq,st_eq] at h2
  have h3:=aSf (by simp) h2 v hsub hcov
  simp only [stV,bR,hhas,hble,Bool.cond_true] at h3
  exact chS X (f:=λ z r=>topC (lz Z) (mz Z) _ (L-1) p.1 p.2 (L-1) t z r) (λ h=>rfl) hst hm (by omega) h3
 have hmax0:max0 v=0:=max0_zero λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);simp [mkW,mkWC]
 refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod hmax0 (by omega) hl ?_
 intro q u _ hq _ hs
 rw [RZ_set] at hs
 refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.sol.mono le_rfl ?_)
 rintro x ((hx|hx)|hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
lemma imp_okE {E Q:List (ℕ×ℕ)} {e:ℕ×ℕ} (hE:E=[]∨∃e'∈six,E=[e']∧Imp [] e.1 e.2) (h:okE E Q e=true) (hI:∀e'∈Q,Imp E e'.1 e'.2):Imp E e.1 e.2:= by
 simp only [okE,okT,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at h
 refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (λ ⟨x,hx,hx2⟩=>⟨x,hx,Nat.le_of_ble_eq_true hx2⟩) λ h t ht =>
  ⟨[(FF,1)],ffull,λ p hp=>?_⟩)
 simp only [List.mem_singleton] at hp;subst hp;exact h t ht
lemma okAll {T U:List (ℕ×ℕ)} (h:U.all (λ e=>okE [] (pr T e.1) e)=true)
 (hT:∀e∈T,Imp [] e.1 e.2):∀e∈U,Imp [] e.1 e.2:=λ e he=>imp_okE
 (Or.inl rfl) (List.all_eq_true.1 h e he) (λ e' h'=>hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B:List (ℕ×ℕ)} (ha:∀e∈A,Imp E e.1 e.2) (hb:∀e∈B,Imp E e.1 e.2):∀e∈A ++ B,Imp E e.1 e.2:=λ e he =>
 (List.mem_append.1 he).elim (ha e) (hb e)
lemma imp_run {T:List (ℕ×ℕ)} {Z L:ℕ} (M:List (ℕ×ℕ×ℕ)) (hT:∀e∈T,Imp [] e.1 e.2) (hp:okP T Z L M=true) (h:M.all (okS T Z (L-1))=true):Imp [] Z L:= by
 simp only [okP,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hp
 refine imp_of (Or.inl rfl) hp.1.1 (Nat.le_of_ble_eq_true hp.1.2) (λ e he=>hT e (List.mem_of_mem_filter he)) (Or.inr λ t ht=>⟨selT M t,hp.2 t ht,λ p hq=>?_⟩)
 simp only [selT,List.mem_map,List.mem_filter] at hq
 obtain ⟨q,⟨hq1,hq2⟩,rfl⟩:=hq
 have h1:=List.all_eq_true.1 h q hq1
 have h2:q.1=t:=Nat.eq_of_beq_eq_true hq2
 simp only [okS,Bool.not_eq_true'] at h1
 rw [← h2];exact h1
lemma bounds0:∀e∈cut0,Imp [] e.1 e.2:= by simp [cut0]
lemma f1p0Bd:∀e∈f1p0,Imp [] e.1 e.2:=okAll f1p0Ts bounds0
lemma f1p1Bd:∀e∈f1p1,Imp [] e.1 e.2:=okAll f1p1Ts bounds0
lemma bn1:∀e∈cut1,Imp [] e.1 e.2:=apI (apI f1p0Bd (f1p1Bd)) bounds0
lemma f2p0Bd:∀e∈f2p0,Imp [] e.1 e.2:=okAll f2p0Ts bn1
lemma f2p1Bd:∀e∈f2p1,Imp [] e.1 e.2:=okAll f2p1Ts bn1
lemma f2p2Bd:∀e∈f2p2,Imp [] e.1 e.2:=okAll f2p2Ts bn1
lemma f2p3Bd:∀e∈f2p3,Imp [] e.1 e.2:=okAll f2p3Ts bn1
lemma bn2:∀e∈cut2,Imp [] e.1 e.2:=apI (apI f2p0Bd (apI f2p1Bd (apI f2p2Bd (f2p3Bd)))) bn1
lemma f3p0Bd:∀e∈f3p0,Imp [] e.1 e.2:=okAll f3p0Ts bn2
lemma f3p1Bd:∀e∈f3p1,Imp [] e.1 e.2:=okAll f3p1Ts bn2
lemma bn3:∀e∈cut3,Imp [] e.1 e.2:=apI (apI f3p0Bd (f3p1Bd)) bn2
lemma Stp.lCt {m T q u S} (h:Stp m T q u S) :
 ∃k t,∃S0:Finset ℕ,k≤q∧t≤u∧u+k≤q+t ∧
  (S0:Set ℕ)⊆S∧Live Z0 m T k t S0:= by
 induction h with
 | @done S h=>exact ⟨0,0,{T},le_rfl,le_rfl,le_rfl,by simpa using h,.stop⟩
 | @un q u S a ha _ ih =>
  obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  . refine ⟨k+1,t+1,insert a (S1.erase (a^^^m)),by omega,by omega,by omega,?_,.un (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    . exact ha
    . exact (hs h1).resolve_left h2
  . exact ⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).resolve_left (λ e=>hg (e▸hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
  obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  . by_cases hab:a=b
    . subst hab;rw [op_self] at hs
      exact ⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).elim (λ e=>e▸ha) id,hl⟩
    refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    . exact ha
    . exact hb
    . exact (hs h1).resolve_left h2
  . exact ⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).resolve_left (λ e=>hg (e▸hx)),hl⟩
namespace BS
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cLe {k k' t:ℕ} {v:List W} {S:Finset ℕ} {b:ℕ -> ℕ} (hr:Rep v S) (hw:∀w∈v,WOk P w)
 (hc:Cl P T k t b S) (hm:Min R m T k' t S) (hk:k'≤k):∀j < P.length,cnt v j≤b j:= by
 intro j hj
 obtain ⟨p1,p2,p3⟩:=X.hP j hj
 obtain ⟨q,u,hu,hq,hs⟩:=hm.projectCount p1 p2 p3
 have hqb:¬ q+b j+t < k+u:=λ h=>hc j hj q u hu h hs
 have:cnt v j≤(S.filter (Cst (P.getD j 0))).card:= by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:= by
   clear hr hw
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw [cCs,ih,List.filter_cons,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw [e,← List.length_map W.s,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter] at hx
  obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma gOk {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hr:StOk P T l k t z v S) (hm:Min R m T k' t S) (hk:k'≤k) :
 Nat.beq (Nat.land z g) g=true:= by
 obtain ⟨b,hb,hc,hz⟩:=hr.bud
 have hle:=cLe X hr.rep hr.wok hc hm hk
 rw [nl,hz,X.hg,pk_guard];· simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma chS {f:ℕ -> List W -> Bool} {z t k k':ℕ} {r:List W} {S:Finset ℕ}
 {mk:(List W -> Bool) -> Bool} (hmk:∀h,mk h=h r)
 (hr:StOk P T l k t z r S) (hm:Min R m T k' t S) (hk:k'≤k) (h:chd f g mk z=false):f z r=false:= by
 simp only [chd,bR,st_eq,gOk X hr hm hk,cond_true,hmk] at h
 exact h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {nr k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hb:Bi R d' a.s c.s S S')
 (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v) (hka:ka=decide (a.s∈S')) (hkc:kc=decide (c.s∈S'))
 (hsh:Shp (oWR nr d' a c) a c v ka kc r) :
 StOk P T l k t (z+(a.c&&&c.c)-(opW d' a c).c-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' ∧
 (∀da dc:Bool,(da=false -> ka=true) -> (dc=false -> kc=true) →
  Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true):= by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hab:a.s≠c.s:=hb.1
 have hfr:=hb.fresh hl hm.2
 have hfS:(oWR nr d' a c).s∉S:= by rw [oWRs];exact λ h=>hfr (sC _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc
 have wo:=oWRo nr d' wa wc
 have hrep:Rep r S':= by
  refine hsh.rep hs.rep ha hc hab hfS λ x=>?_
  obtain ⟨_,U,e1,e2,_⟩:=hb
  rw [oWRs] at hfS ⊢
  rw [e2,Finset.mem_insert]
  constructor
  . rintro (h|h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_,?_⟩
      . rintro rfl;rw [hka,e2];simp [h]
      . rintro rfl;rw [hkc,e2];simp [h]
  . rintro (h|⟨h,f1,f2⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h|h|h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . have:=f2 h;rw [hkc,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hwok:∀w∈r,WOk P w:=λ w hw=>(hsh.mem hw).elim (λ e=>e▸wo) (hs.wok w)
 have hgood:∀w∈r,Good l w.s:=λ w hw=>by
  rcases hsh.mem hw with rfl|h
  . rw [oWRs];exact op_good _ (hs.good a ha) (hs.good c hc)
  . exact hs.good w h
 let b':ℕ -> ℕ:=λ j=>b j-max (fl a j) (fl c j)
 have hcl':Cl P T k t b' S':= by
  intro j hj q u hu hq hsol
  have hl1:=hle j hj
  have h2:=cnt_two ha hc hs.rep.1 hab j
  simp only [b'] at hq
  by_cases hkill:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  . refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤max (fl a j) (fl c j):= by
     rcases hkill with h|h<;>simp [fl,h]
    have:=flL a j;have:=flL c j;omega
  . push Not at hkill
    refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
    have e1:fl a j=0:= by simp [fl,hkill.1]
    have e2:fl c j=0:= by simp [fl,hkill.2]
    rw [e1,e2] at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2
 have hle':=cLe X hrep hwok hcl' hmin hk
 have num:∀j < P.length,1≤16+b j-cnt v j+fl a j*fl c j∧fl (opW d' a c) j≤1 ∧
  16≤16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j∧16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j < 32 ∧
  16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j-(bif ka then fl a j else 0)-(bif kc then fl c j else 0)=16+b' j-cnt r j:= by
  intro j hj
  have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_two ha hc hs.rep.1 hab j;have q4:=hb15 j hj
  have q5:=hsh.cnt j;have q6:=flL a j;have q7:=flL c j;have q8:fl (oWR nr d' a c) j≤1:=flL (oWR nr d' a c) j
  have eflO:fl (oWR nr d' a c) j=fl (opW d' a c) j:= by simp [fl,oWRc]
  rw [eflO] at q5 q8
  simp only [b'] at q2 ⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1:z+(a.c&&&c.c)-(opW d' a c).c=pk P.length (λ j=>16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j):= by
  rw [hz,fl_and wa,← oWRc nr,fl_pk wo,pk_add,pSb]
  . exact pCg λ j _=>by simp [fl,oWRc]
  . intro j hj;have:=num j hj;simp [fl,oWRc] at *;omega
 have hspok:∀w∈r,SpOk l w:=λ w hw=>by
  rcases hsh.mem hw with rfl|hw;exact oWRk nr d' (hs.spok a ha) (hs.spok c hc);exact hs.spok w hw
 refine ⟨⟨hrep,hwok,hgood,hspok,b',λ j hj=>?_,hcl',?_⟩,?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . rw [e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):= by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):= by
    cases kc
    . simp [pk]
    . exact fl_pk wc
   have le1:∀j,(bif ka then fl a j else 0)≤1:=λ j=>by cases ka<;>simp [flL]
   have le2:∀j,(bif kc then fl c j else 0)≤1:=λ j=>by cases kc<;>simp [flL]
   rw [ea,ec,pSb,pSb]
   . exact pCg λ j hj=>(num j hj).2.2.2.2
   . intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   . intro j hj;have:=num j hj;have:=le1 j;omega
 . intro da dc hda hdc
   have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):= by cases da with|false=>exact fl_pk wa|true=>simp [pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):= by cases dc with|false=>exact fl_pk wc|true=>simp [pk]
   rw [e1,e2,e3,pSb,pSb,nl,X.hg,pk_guard];· simp
   . intro j hj;have q2:=hle' j hj;have q4:=hb15 j hj;have q6:=flL a j;have q7:=flL c j
     have hn:=num j hj;simp only [b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn ⊢<;>omega
   . intro j hj;have:=num j hj;have:=flL a j;have:=flL c j;cases da<;>cases dc<;>simp<;>omega
   . intro j hj;have:=num j hj;have:=flL a j;cases da<;>simp<;>omega
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z:ℕ} {r:List W} {S:Finset ℕ} (hr:StOk P T l k t z r S) (hm:Min R m T k' t S) (hk:k'≤k)
 (hn:r.length+t=k+1):rUW (pos' t) (wst (pos' t) l r) r []=false:= by
 cases hrect:rUW (pos' t) (wst (pos' t) l r) r [] with
 | false=>rfl
 | true =>
  exfalso
  have hs:=hm.size
  have hcard:=hr.rep.card
  have hpos:0 < S.card:=hm.1.pos
  have htight:S.card+t=k'+1:= by omega
  rw [rWf hr.spok] at hrect;· simp at hrect
  . have hnd:r.Pairwise (λ a b=>a.s≠b.s):=List.pairwise_map.1 hr.rep.1
    refine hnd.imp_of_mem λ {a b} ha hb' hab=>?_
    by_contra hhit
    rw [Bool.not_eq_false] at hhit
    obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec hhit
    have hu:∀w,∀i,(Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i=true -> AA.testBit i=true:= by
     intro w i hi
     simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true] at hi
     exact (X.lg i hi.1.1).2
    obtain ⟨i2,b1,b2,b3⟩:=flS segX_ok (hu b.s) hs1 x1
    obtain ⟨i1,a1,a2,a3⟩:=flS segX_ok (hu a.s) hs1 x2
    obtain ⟨j2,d1,d2,d3⟩:=flS segY_ok (hu b.s) hs2 y1
    obtain ⟨j1,c1,c2,c3⟩:=flS segY_ok (hu a.s) hs2 y2
    obtain ⟨l1,u1⟩:=uq_of hr.rep ha a3
    obtain ⟨l2,u2⟩:=uq_of hr.rep hb' b3
    obtain ⟨l3,u3⟩:=uq_of hr.rep ha c3
    obtain ⟨l4,u4⟩:=uq_of hr.rep hb' d3
    have g1:∀w∈S,w.testBit i1=w.testBit i2:= by
     intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
     exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
    have g2:∀w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):= by
     intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
     exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
    have ma:=hr.rep.mem.2 ⟨a,ha,rfl⟩
    have mb:=hr.rep.mem.2 ⟨b,hb',rfl⟩
    rcases Nat.eq_zero_or_pos t with rfl|htp
    . have hd':pos' 0=false:= by simp [pos']
      rw [hd'] at u1 u2 u3 u4
      exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
       ma mb hab g1 g2 u1 u2 u3 u4
    . have hd':pos' t=true:= by simp [pos',htp]
      rw [hd'] at u1 u2 u3 u4
      exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
       ma mb hab g1 g2 u1 u2 u3 u4
  . simp
lemma hit_ht {k t z:ℕ} {r:List W} {S:Finset ℕ} {d:Bool} (hr:StOk P T l k t z r S) {a b:W} (ha:a∈r) (hb:b∈r)
 (h:hit (flag2 d l (wst d l r) a) (flag2 d l (wst d l r) b)=true):Ht NN m T d S a.s b.s:= by
 obtain ⟨ua,pa,efa,hua⟩:=flag2_pol hr.rep ha
 obtain ⟨ub,pb,efb,hub⟩:=flag2_pol hr.rep hb
 rw [efa,efb] at h
 obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec h
 have hAa:∀i,ua.testBit i=true -> AA.testBit i=true:=λ i hi=>(X.lg i (hua i hi).1).2
 have hAb:∀i,ub.testBit i=true -> AA.testBit i=true:=λ i hi=>(X.lg i (hub i hi).1).2
 obtain ⟨i1,a1,a2,a3⟩:=flS segX_ok hAa hs1 x1
 obtain ⟨i2,b1,b2,b3⟩:=flS segX_ok hAb hs1 x2
 obtain ⟨j1,c1,c2,c3⟩:=flS segY_ok hAa hs2 y1
 obtain ⟨j2,d1,d2,d3⟩:=flS segY_ok hAb hs2 y2
 obtain ⟨l1,u1,p1⟩:=hua i1 a3
 obtain ⟨l2,u2,p2⟩:=hub i2 b3
 obtain ⟨l3,u3,p3⟩:=hua j1 c3
 obtain ⟨l4,u4,p4⟩:=hub j2 d3
 refine ⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw [p1,p3],by rw [p2,p4]⟩
 . intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
 . intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma tsS {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hm:Min R m T k' t S) (hk:k'≤k) :
 ∃y,(∀F:ℕ -> Bool,tst (pos' t) l (k+1-t) v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):= by
 have hsz:=hm.size;have hcard:=hs.rep.card
 let d:=pos' t;let o:=wst d l v
 let v':=v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))
 let F0:W -> ℕ:=λ w=>flag2 d l o w
 have hv'_sub:v'.Sublist v:=List.filter_sublist
 have hchr:∃(x:ℕ) (f:ℕ -> ℕ),S.card+t+x=k'+1∧(∀a∈S,f a≤x) ∧
  v'.Pairwise (λ a b=>hit (F0 a) (F0 b)=true -> f a.s≠f b.s):= by
  obtain ⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases Nat.eq_zero_or_pos t with h|h;exact Or.inr h;exact Or.inl (by simp [d,pos',h]))
  have hnd:v.Pairwise (λ a b=>a.s≠b.s):=List.pairwise_map.1 hs.rep.1
  refine ⟨x,f,q1,q2,(hnd.sublist hv'_sub).imp_of_mem λ {a b} ha hb hab hh=>?_⟩
  exact q3 a.s (hs.rep.mem.2 ⟨a,hv'_sub.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,hv'_sub.subset hb,rfl⟩) hab (hit_ht X hs (hv'_sub.subset ha) (hv'_sub.subset hb) hh)
 have e:∀F:ℕ -> Bool,tst (pos' t) l (k+1-t) v F =
  bif Nat.beq v.length (k+1-t) then (bif rUW (pos' t) o v [] then false else F 0) else
  (bif Nat.beq (v.length+1) (k+1-t) then
   (bif iL2 (v'.map F0) then F 0 else
    (λ r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then F 0 else F 1) (bRN (v'.map F0) [])) else
  (bif Nat.beq (v.length+2) (k+1-t) then (bif Nat.ble 4 v.length then (bif clq4 (v'.map F0) then false else F 0) else F 0) else
  (bif Nat.beq (v.length+3) (k+1-t) then (bif Nat.ble 5 v.length then (bif clq5 (v'.map F0) then false else F 0) else F 0) else
  (bif Nat.beq (v.length+4) (k+1-t) then (bif Nat.ble 6 v.length then (bif clq6 (v'.map F0) then false else F 0) else F 0) else F 0)))):= by
  intro F;unfold tst;simp only [wWe hs.spok,fWe hs.spok,bR];rfl
 cases h1:Nat.beq v.length (k+1-t) with
 | true =>
  have h1':=Nat.eq_of_beq_eq_true h1
  have hr:=rect_ok X hs hm hk (by omega)
  exact ⟨0,λ F=>by rw [e,h1,hr];rfl,Or.inl rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1-t) with
  | true =>
   have h2':=Nat.eq_of_beq_eq_true h2
   cases hle2:iL2 (v'.map F0) with
   | true=>exact ⟨0,λ F=>by rw [e,h1,h2,hle2];rfl,Or.inl rfl⟩
   | false =>
    obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hpw_rev:v'.Pairwise (λ a b=>hit (F0 b) (F0 a)=true -> f b.s≠f a.s) :=
     q3.imp λ h hh=>Ne.symm (h (by rwa [hit_symm]))
    have hnd':(v' ++ []).Nodup:= by simpa using hs.rep.nodup.sublist hv'_sub
    obtain ⟨cs,hcsOk,hbip⟩:=bRs (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega)
     ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ hnd' (by simp) hpw_rev
    cases hst:sNG cs false with
    | true=>exact ⟨0,λ F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inl rfl⟩
    | false =>
     refine ⟨1,λ F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inr ⟨rfl,by omega,nka hm (by omega) λ a ha=>?_⟩⟩
     obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha
     obtain ⟨ws,hcw,hndws,hrws⟩:=hcsOk
     obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sNGf cs ws false wa hcw hndws hrws (by simp) hst
     have hpv:p∈v:=hv'_sub.subset (by simpa using hp)
     have hqv:q∈v:=hv'_sub.subset (by simpa using hq)
     exact ⟨p.s,q.s,hs.rep.mem.2 ⟨p,hpv,rfl⟩,hs.rep.mem.2 ⟨q,hqv,rfl⟩,
      λ eq=>hpq (hs.rep.inj hpv hqv eq),λ eq=>hpw (hs.rep.inj hpv hwa eq),
      λ eq=>hqw (hs.rep.inj hqv hwa eq),hit_ht X hs hpv hqv hh⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1-t) with
   | true =>
    have h3':=Nat.eq_of_beq_eq_true h3;obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hcl:clq4 (v'.map F0)=false:=clq4_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
    exact ⟨0,λ F=>by rw [e,h1,h2,h3];cases Nat.ble 4 v.length<;>simp [hcl],Or.inl rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1-t) with
    | true =>
     have h4':=Nat.eq_of_beq_eq_true h4;obtain ⟨x,f,q1,q2,q3⟩:=hchr
     have hcl:clq5 (v'.map F0)=false:=clq5_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
     exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4];cases Nat.ble 5 v.length<;>simp [hcl],Or.inl rfl⟩
    | false =>
     cases h5:Nat.beq (v.length+4) (k+1-t) with
     | true =>
      have h5':=Nat.eq_of_beq_eq_true h5;obtain ⟨x,f,q1,q2,q3⟩:=hchr
      have hcl:clq6 (v'.map F0)=false:=clq6_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
      exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp [hcl],Or.inl rfl⟩
     | false=>exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4,h5];rfl,Or.inl rfl⟩
lemma cv_ok {t k k' z:ℕ} {v:List W} {S:Finset ℕ} {b:Bool} (hs:StOk P T l k t z v S) (hl:Live R m T k' t S)
 (h:cv (pos' t) l v b=false):b=false:= by
 have hcov:Nat.beq (cov (pos' t) l v) l=true:= by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq;intro i
  cases hli:l.testBit i with
  | false =>
   by_contra hc
   obtain ⟨w,_,hw⟩:=(cvB _ _ _ _).1 (by simpa using hc)
   rw [spB,hli] at hw;simp at hw
  | true =>
   rw [cvB]
   obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
   obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
   obtain ⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
   exact ⟨w',hw',by rw [spB,hli,hs1];rfl⟩
 simp only [cv,bR,hcov,cond_true] at h
 cases hp:pos' t<;>rw [hp] at h<;>simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gSm {nr:ℕ} {f:ℕ -> List W -> Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hp:mF n e (mR_ nr f m g e (Nat.pred n) z v) a c (Nat.beq (dfc d d' l (wst d l v) a c) 0) (Nat.beq (dfc d d' l (wst d l v) c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false) :
 ∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,w=oWR nr d' a c∨w∈v:= by
 subst hd hn
 have hmin:=hb.min hl hm.2
 have hpos:=hl.pos
 have hfr:=hb.fresh hl hm.2
 have hosS:∀w∈v,w.s≠(oWR nr d' a c).s:=λ w hw e=>hfr (by rw [← oWRs nr,← e];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0:(opW d' a c).s≠0:=λ e=>hfr (by rw [← oWs2,e];simp [C])
 have ho1:(opW d' a c).s≠m:=λ e=>hfr (by rw [← oWs2,e];simp [C])
 obtain ⟨r0,hr0,hins⟩:=iSp (oWR nr d' a c) v hosS
 obtain ⟨s1,s2,s3,s4⟩:=shA hosS hr0 hs.rep.1 ha hc hb.1
 generalize hoa:Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) a c) 0=da at hp
 generalize hoc:Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) c a) 0=dc at hp
 have filt:∀{x y:W},(∀i,(Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i=true -> bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) →
  dfc (pos' t) d' l (wst (pos' t) l v) x y=0:= by
  intro x y hu;unfold dfc;generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)=u at *
  cases d'
  . simp only [Bool.cond_false,nl,nx] at hu ⊢;apply Nat.eq_of_testBit_eq;intro i;have:=hu i;rw [Nat.testBit_xor,Nat.testBit_and];cases h1:u.testBit i<;>simp_all
  . simp only [Bool.cond_true,nl,nsr] at hu ⊢;apply Nat.eq_of_testBit_eq;intro i;have:=hu i;rw [Nat.testBit_and,Nat.testBit_shiftRight];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S' -> da=true:=λ h=>by rw [← hoa,filt λ i hi=>drop_ok X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S' -> dc=true:=λ h=>by rw [← hoc,filt λ i hi=>drop_ok X hs.rep hb.symm hl hc h hi];rfl
 have hv2:2≤v.length:= by
  rw [← hs.rep.card];have:({a.s,c.s}:Finset ℕ)⊆S:= by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=Finset.card_le_card this;rwa [Finset.card_pair hb.1] at h2
 have hpr:Nat.pred v.length+1=v.length:= by simp [Nat.pred_eq_sub_one];omega
 have main:∀{ka kc:Bool} {r:List W},ka=decide (a.s∈S') -> kc=decide (c.s∈S') -> Shp (oWR nr d' a c) a c v ka kc r →
  r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c)-(opW d' a c).c-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' ∧
  ∀w∈r,w=oWR nr d' a c∨w∈v:= by
  intro ka kc r h1 h2 h3;have:=(bi_st X hs hm hk hb hl ha hc h1 h2 h3).1;exact ⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have fin:∀{z':ℕ} {r:List W} {mk:(List W -> Bool) -> Bool},(∀h,mk h=h r) -> StOk P T l k t z' r S' -> (∀w∈r,w=oWR nr d' a c∨w∈v) →
  chd f g mk z'=false -> ∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,w=oWR nr d' a c∨w∈v :=
  λ {z' r mk} h1 h2 h3 h4=>⟨z',r,chS X h1 h2 hmin hk h4,h2,h3⟩
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s4;have hlen:=s4.len;simp at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
   have hza:Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-a.c) g) g=true:= by simpa using hg_ false true (λ _=>rfl) (λ h=>by simp at h)
   have hmid:=mRf (mFf hp (λ h=>by omega) (λ h=>by omega)) ho0 ho1 (hg_ da dc (λ _=>rfl) (λ _=>rfl)) hins
   exact fin (λ _=>rfl) c3 c4 ((kF0 hmid).2.2.2 (by omega) hza)
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s2;have hlen:=s2.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
   have hza:Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-a.c) g) g=true:= by simpa using hg_ false true (λ _=>rfl) (λ h=>by simp at h)
   have hmid:=mRf (mFf hp (λ h=>by omega) (λ h=>Or.inr (fc q2))) ho0 ho1 (hg_ da dc (λ _=>rfl) (λ h=>by rw [fc q2] at h;simp at h)) hins
   have hk1:=(kF0 hmid).2.1 (fc q2) (by omega) hza;rw [rm1_eq] at hk1;exact ⟨_,_,hk1,by simpa using c3,c4⟩
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s3;have hlen:=s3.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
   have hmid:=mRf (mFf hp (λ h=>by omega) (λ h=>Or.inl (fa q1))) ho0 ho1 (hg_ da dc (λ h=>by rw [fa q1] at h;simp at h) (λ _=>rfl)) hins
   exact fin (λ h=>rm1_eq _ _ h) (by simpa using c3) c4 ((kF0 hmid).2.2.1 (fa q1) (by omega))
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s1;have hlen:=s1.len;simp only [Bool.cond_false] at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
   have hmid:=mRf (mFf hp (λ h=>⟨fa q1,fc q2⟩) (λ h=>Or.inl (fa q1))) ho0 ho1 (hg_ da dc (λ h=>by rw [fa q1] at h;simp at h) (λ h=>by rw [fc q2] at h;simp at h)) hins
   have hk1:=(kF0 hmid).1 (fa q1) (fc q2);rw [rm_eq] at hk1;exact ⟨_,_,hk1,by simpa using c3,c4⟩
lemma gSd {f:ℕ -> List W -> Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hp:pair (mF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
 ∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,w=opW d' a c∨w∈v :=
 gSm X (nr:=0) hs hm hk hd hn hSe hb hl ha hc (pF0 (hs.spok a ha) (hs.spok c hc) hp d')
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {a:W} {ka:Bool}
 (hs:StOk P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hb:Un m a.s S S')
 (hl:Live R m T k' t S') (ha:a∈v) (hka:ka=decide (a.s∈S'))
 (hsh:bif ka then r.Perm (notW l m a :: v) else (a :: r).Perm (notW l m a :: v)) :
 StOk P T l k t (z-(bif ka then a.c else 0)) r S':= by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hfr:=hb.fresh hl hm.2
 have hfS:a.s^^^m∉S:=λ h=>hfr (sC _ _ (by simpa using h))
 have wa:=hs.wok a ha
 have haS:a.s∈S:=hb.sub.1
 have wo:WOk P (notW l m a):= by
  refine ⟨wa.pb,wa.pa,by rw [Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  . change (a.s^^^m)&&&_=_
    rw [and_neg (X.hP j hj).1,wa.cb j hj h];simp
  . change (a.s^^^m)&&&_=_
    rw [and_neg (X.hP j hj).1,wa.ca j hj h];simp
 have hov:((notW l m a :: v).map W.s).Nodup:= by
  simp only [List.map_cons,List.nodup_cons]
  refine ⟨λ hm=>hfS ?_,hs.rep.1⟩
  rw [← hs.rep.2];simpa [notW] using hm
 have hov2:∀x,x∈(notW l m a :: v).map W.s↔x=a.s^^^m∨x∈S:=λ x=>by
  rw [← hs.rep.2];simp [notW]
 have hS':∀x,x∈S'↔x=a.s^^^m∨(x∈S∧(x=a.s -> ka=true)):= by
  intro x
  obtain ⟨U,e1,e2⟩:=hb
  rw [e2,Finset.mem_insert]
  constructor
  . rintro (h|h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_⟩
      rintro rfl;rw [hka,e2];simp [h]
  . rintro (h|⟨h,f1⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h|h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hne:a.s≠a.s^^^m:=λ e=>hfS (e▸haS)
 have hrep:Rep r S':= by
  cases hkk:ka with
  | true =>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   refine ⟨hn,Finset.ext λ x=>?_⟩
   rw [List.mem_toFinset,(hsh.map W.s).mem_iff,hov2,hS'];simp
  | false =>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   simp only [List.map_cons,List.nodup_cons] at hn
   refine ⟨hn.2,Finset.ext λ x=>?_⟩
   have hx:=(hsh.map W.s).mem_iff (a:=x)
   rw [hov2] at hx;simp only [List.map_cons,List.mem_cons] at hx
   rw [List.mem_toFinset,hS']
   constructor
   . intro h1
     rcases hx.1 (Or.inr h1) with e|e
     . exact Or.inl e
     . exact Or.inr ⟨e,λ e=>absurd (e▸h1) hn.1⟩
   . rintro (e|⟨e,f1⟩)
     . exact (hx.2 (Or.inl e)).resolve_left λ e'=>hne (e'.symm.trans e)
     . exact (hx.2 (Or.inr e)).resolve_left λ e'=>by simpa using f1 e'
 have hmem:∀w∈r,w=notW l m a∨w∈v:= by
  intro w hw
  have:w∈notW l m a :: v:= by
   cases hkk:ka<;>rw [hkk] at hsh
   . exact List.Perm.subset hsh (by simp [hw])
   . exact List.Perm.subset hsh hw
  simpa using this
 have hcnt:∀j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:= by
  intro j
  have ef:fl (notW l m a) j=fl a j:=rfl
  cases hkk:ka<;>rw [hkk] at hsh
  . have:=cPm hsh j;simp only [cCs,ef] at this;simp;omega
  . have:=cPm hsh j;simp only [cCs,ef] at this;simp;omega
 have hwok:∀w∈r,WOk P w:=λ w hw=>(hmem w hw).elim (λ e=>e▸wo) (hs.wok w)
 have hgood:∀w∈r,Good l w.s:=λ w hw=>by
  rcases hmem w hw with rfl|h
  . have hg:=hs.good a ha
    refine ⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
    . change (a.s^^^m).testBit i=(a.s^^^m).testBit j
      rw [Nat.testBit_xor,Nat.testBit_xor,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    . change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
      rw [Nat.testBit_xor,Nat.testBit_xor,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  . exact hs.good w h
 let b':ℕ -> ℕ:=b
 have hcl':Cl P T k t b' S':= by
  intro j hj q u hu hq hsol
  by_cases hkill:a.c.testBit (5*j)=true
  . exact hcl j hj q u (by omega) (by dsimp [b'] at hq;omega)
     (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
  . exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq;omega)
     (hb.stepIm (X.hP j hj).1 hsol)
 have hle':=cLe X hrep hwok hcl' (hb.min hl hm.2) hk
 have hspok:∀w∈r,SpOk l w:=λ w hw=>by
  rcases hmem w hw with rfl|hw;exact nWs (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (hs.spok a ha);exact hs.spok w hw
 refine ⟨hrep,hwok,hgood,hspok,b',λ j hj=>?_,hcl',?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):= by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have le1:∀j,(bif ka then fl a j else 0)≤1:=λ j=>by cases ka<;>simp [flL]
   rw [ea,hz]
   rw [pSb]
   . refine pCg λ j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_one ha hs.rep.1 j;have q4:=hb15 j hj
     have q5:=hcnt j;have q6:=flL a j
     simp only [b'] at q2 ⊢
     cases ka<;>simp at q5 ⊢<;>omega
   . intro j hj;have:=hle j hj;have:=le1 j;omega
end sound
lemma nf0 {f:ℕ -> ℕ -> List W -> Bool} {l m g e n z q:ℕ} {v r:List W} (h:nots f l m g e n z q v r=false)
 {a:W} (ha:a∈r) (hq:a.s+1≠q):ins (notW l m a) v (λ v =>
  (bif (bif Nat.ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) z else false) then true else
  (bif Nat.ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c) else false)))=false:= by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (nots f l m g e n z q v r) true (Bool.rec (motive:=λ _=>Bool)
   (st (Nat.xor w.s m) (λ s=>st z (λ z=>ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v =>
    Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false
     (chd (f s) g (λ h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
  rw [bR,bR] at h
  simp only [st_eq,bR] at h
  simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  . rw [Bool.eq_false_iff.2 λ h=>hq (Nat.eq_of_beq_eq_true h),Bool.cond_false] at h
    cases hh:ins (notW l m a) v (λ v =>
     (bif (bif Nat.ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) z else false) then true else
     (bif Nat.ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif ins (notW l m a) v (λ v =>
      (bif (bif Nat.ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) z else false) then true else
      (bif Nat.ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c) else false))) then true
      else nots f l m g e n z q v r)=false:=h
     rw [hh] at h;simp at h
  . refine ih ?_ ha
    revert h
    cases nots f l m g e n z q v r<;>simp
lemma n0Gf {f:ℕ -> ℕ -> List W -> Bool} {l m g e n z q miss o0:ℕ} {v r:List W}
 (h:n0G f l m g e n z q miss o0 v r=false) {a:W} (ha:a∈r) (hq:a.s+1≠q)
 (hmiss:Nat.beq (Nat.land a.spN miss) miss=true) :
 (Nat.ble n e=true -> Nat.beq (Nat.land a.sp0 o0) 0=true →
  ins (notW l m a) v (λ v'=>chd (f (a.s^^^m)) g (rm1 a.s v') z)=false) ∧
 (Nat.ble (n+1) e=true -> Nat.beq (Nat.land (z-a.c) g) g=true →
  ins (notW l m a) v (λ v'=>chd (f (a.s^^^m)) g (λ h=>h v') (z-a.c))=false):= by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (n0G f l m g e n z q miss o0 v r) true
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool) false
     ((λ okRm=>(λ okKp =>
      Bool.rec (motive:=λ _=>Bool) false
       (st (Nat.xor w.s m) (λ s=>st z (λ z =>
        ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v' =>
         Bool.rec (motive:=λ _=>Bool)
          (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z w.c)) okKp)
          true
          (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 w.s v') z) okRm)))))
       (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land (Nat.sub z w.c) g) g) okKp) true okRm))
      (Nat.ble (Nat.succ n) e))
      (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land w.sp0 o0) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN miss) miss))
    false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
  rw [bR] at h;simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  . have hq0:Nat.beq (Nat.succ a.s) q=false:=Bool.eq_false_iff.2 λ e=>hq (Nat.eq_of_beq_eq_true e)
    have h1:(Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) false
      ((λ okRm=>(λ okKp =>
       Bool.rec (motive:=λ _=>Bool) false
        (st (Nat.xor a.s m) (λ s=>st z (λ z =>
         ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' =>
          Bool.rec (motive:=λ _=>Bool)
           (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z a.c)) okKp)
           true
           (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 a.s v') z) okRm)))))
        (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land (Nat.sub z a.c) g) g) okKp) true okRm))
       (Nat.ble (Nat.succ n) e))
       (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN miss) miss))
     false (Nat.beq (Nat.succ a.s) q):Bool)=false:= by revert h;cases n0G f l m g e n z q miss o0 v r<;>simp
    rw [hq0] at h1;dsimp only at h1;rw [hmiss] at h1;dsimp only at h1
    constructor
    . intro hne hrm
      rw [hne] at h1;dsimp only at h1;rw [hrm] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=λ v'=>Bool.rec (motive:=λ _=>Bool)
       (Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (λ h=>h v') (z-a.c)) (Nat.ble (Nat.succ n) e))
       true (chd (f (a.s^^^m)) g (rm1 a.s v') z))
       (λ v' hv'=>by rw [bR,hv',Bool.cond_true]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
    . intro hkp hgd
      have hkp':Nat.ble (Nat.succ n) e=true:=hkp
      have hgd':Nat.beq (Nat.land (Nat.sub z a.c) g) g=true:=hgd
      rw [hkp'] at h1;dsimp only at h1;rw [hgd'] at h1
      have hor:Bool.rec (motive:=λ _=>Bool) true true (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))=true:= by
       cases Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)<;>rfl
      rw [hor] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=λ v'=>Bool.rec (motive:=λ _=>Bool)
       (chd (f (a.s^^^m)) g (λ h=>h v') (z-a.c)) true
       (Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (rm1 a.s v') z)
        (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))))
       (λ v' hv'=>by
        rw [hv']
        cases Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (rm1 a.s v') z)
         (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
  . refine ih ?_ ha
    revert h;cases n0G f l m g e n z q miss o0 v r<;>simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma ns0 {f:ℕ -> ℕ -> List W -> Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hs:StOk P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q) {rr:List W} (har':a∈rr)
 (hp:nots f l m g e n z q v rr=false):∃z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀w∈r,w=notW l m a∨w∈v:= by
 subst hn
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 have hosS:∀w∈v,w.s≠(notW l m a).s:=λ w hw e=>hfr (by
  change a.s^^^m∈_
  have:w.s=a.s^^^m:=e
  rw [← this];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
 have h:=nf0 hp har' hq
 rw [hins] at h
 have hl0:r0.length=v.length+1:= by rw [hr0.length_eq];simp
 have hnd:(r0.map W.s).Nodup:= by
  refine (hr0.map W.s).nodup_iff.2 ?_
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
  exact ⟨λ w hw=>hosS w hw,hs.rep.1⟩
 have har:a∈r0:=hr0.symm.subset (by simp [ha])
 have hmem:∀w∈r0,w=notW l m a∨w∈v:=λ w hw=>by simpa using hr0.subset hw
 by_cases q1:a.s∈S'
 . have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
   have hc:=hst.rep.card
   have hb1:Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:chd (f (a.s^^^m)) g (λ h=>h r0) (z-a.c)=false:= by
    revert h;simp only [Bool.cond_true]
    cases chd (f (a.s^^^m)) g (λ h=>h r0) (z-a.c)<;>simp
   exact ⟨_,_,chS X (λ h=>rfl) hst hmin hk h,hst,hmem⟩
 . have hperm:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW l m a :: v):= by
    rw [filter1];exact (fPm hnd har).trans hr0
   have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
   simp only [Bool.cond_false,Nat.sub_zero] at hst
   have hc:=hst.rep.card
   have hlen:=hperm.length_eq
   simp only [List.length_cons] at hlen
   have hb1:Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:chd (f (a.s^^^m)) g (rm1 a.s r0) z=false:= by
    revert h;simp only [Bool.cond_true]
    cases chd (f (a.s^^^m)) g (rm1 a.s r0) z<;>simp
   exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,λ w hw=>hmem w (List.mem_of_mem_filter hw)⟩
lemma nCs {f:ℕ -> ℕ -> List W -> Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hs:StOk P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q)
 (hp:ntC (pos' t) l f m g e n z q v=false) :
 ∃z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀w∈r,w=notW l m a∨w∈v:= by
 cases t with
 | succ t0 =>
  obtain ⟨z',r,hf,hst,hmem⟩:=ns0 X hs hm hk hn hSe hb hl ha hq ha hp
  exact ⟨z',r,cv_ok X hst hl hf,hst,hmem⟩
 | zero =>
  subst hn
  change nt0 f l m g e v.length z q v=false at hp
  unfold nt0 at hp;rw [cWz hs.spok] at hp
  have hmin:=hb.min hl hm.2
  have hfr:=hb.fresh hl hm.2
  have hosS:∀w∈v,w.s≠(notW l m a).s:=λ w hw e=>hfr (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw [← this];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
  have hmiss:=n0m (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl
  obtain ⟨hRm,hKp⟩:=n0Gf hp ha hq hmiss
  have hl0:r0.length=v.length+1:= by rw [hr0.length_eq];simp
  have hnd:(r0.map W.s).Nodup:= by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
   exact ⟨λ w hw=>hosS w hw,hs.rep.1⟩
  have har:a∈r0:=hr0.symm.subset (by simp [ha])
  have hmem:∀w∈r0,w=notW l m a∨w∈v:=λ w hw=>by simpa using hr0.subset hw
  by_cases q1:a.s∈S'
  . have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
    have hc:=hst.rep.card
    have hgd:Nat.beq (Nat.land (z-a.c) g) g=true:=gOk X hst hmin hk
    have h:=hKp (Nat.ble_eq_true_of_le (by omega)) hgd
    rw [hins] at h
    exact ⟨_,_,chS X (λ h=>rfl) hst hmin hk h,hst,hmem⟩
  . have hperm:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW l m a :: v):= by
     rw [filter1];exact (fPm hnd har).trans hr0
    have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
    simp only [Bool.cond_false,Nat.sub_zero] at hst
    have hc:=hst.rep.card;have hlen:=hperm.length_eq;simp only [List.length_cons] at hlen
    have h:=hRm (Nat.ble_eq_true_of_le (by omega)) (n0r (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1)
    rw [hins] at h
    exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,λ w hw=>hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma StOk.frz {k t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S):StOk P T l k t z (frz v) S:= by
 obtain ⟨b,h1,h2,h3⟩:=hs.bud
 refine ⟨frz_rep hs.rep,frz_wok hs.wok,frz_good hs.good,fWs hs.spok,b,h1,h2,?_⟩
 rw [h3];exact pCg λ j _=>by rw [frz_cnt]
lemma dws (w:W):(d2W w).s=w.s:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dwa (w:W):(d2W w).a=w.a:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dwb (w:W):(d2W w).b=w.b:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dwc (w:W):(d2W w).c=w.c:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dwp (w:W):(d2W w).p=w.p:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dwq (w:W):(d2W w).q=w.q:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dw0 (w:W):(d2W w).sp0=w.sp0:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dwN (w:W):(d2W w).spN=w.spN:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dw2 (w:W):(d2W w).r≠2:= by
 unfold d2W;cases h:Nat.beq w.r 2 with
 | true=>simp
 | false=>exact λ e=>by rw [e,Nat.beq_refl] at h;simp at h
lemma dwr (w:W):(d2W w).r=0∨(d2W w).r=w.r:= by
 unfold d2W;cases Nat.beq w.r 2<;>simp
lemma d2e (v:List W):dem2 v=v.map d2W:= by
 induction v with|nil=>rfl|cons w t ih=>change d2W w :: dem2 t=_;rw [ih];rfl
lemma d2m {v:List W} {w:W} (hw:w∈dem2 v):∃w0∈v,w=d2W w0:= by
 rw [d2e,List.mem_map] at hw;obtain ⟨w0,hw0,rfl⟩:=hw;exact ⟨w0,hw0,rfl⟩
lemma d2ms (v:List W):(dem2 v).map W.s=v.map W.s:= by
 rw [d2e,List.map_map];exact List.map_congr_left λ w _=>dws w
lemma d2l (v:List W):(dem2 v).length=v.length:= by
 have:=congrArg List.length (d2ms v);simpa using this
lemma d2c (v:List W) (j:ℕ):cnt (dem2 v) j=cnt v j:= by
 induction v with
 | nil=>rfl
 | cons w t ih=>change fl (d2W w) j+cnt (dem2 t) j=fl w j+cnt t j;simp only [fl,dwc,ih]
lemma d2w (d:Bool) (l:ℕ) (v:List W):wst d l (dem2 v)=wst d l v:= by
 have aux:∀a b,tGo d l (dem2 v) a b=tGo d l v a b:= by
  induction v with
  | nil=>intro a b;rfl
  | cons w t ih =>
   intro a b
   change tGo d l (dem2 t) (Nat.lor a (sp d l (d2W w).s)) (Nat.lor b (Nat.land a (sp d l (d2W w).s)))=_
   rw [dws,ih];rfl
 unfold wst twice;exact congrArg (Nat.xor l) (aux 0 0)
lemma StOk.d2o {P:List ℕ} {T l k t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) :
 StOk P T l k t z (dem2 v) S:= by
 have hrep:Rep (dem2 v) S:=⟨by rw [d2ms];exact hs.rep.1,by rw [d2ms];exact hs.rep.2⟩
 have hwok:∀w∈dem2 v,WOk P w:=λ w hw=>by
  obtain ⟨w0,hw0,rfl⟩:=d2m hw;have h0:=hs.wok w0 hw0
  exact ⟨by rw [dwa];exact h0.pa,by rw [dwb];exact h0.pb,by rw [dwc,dwa,dwb];exact h0.ec,
   λ j hj h=>by rw [dws];exact h0.ca j hj (by rwa [dwa] at h),
   λ j hj h=>by rw [dws];exact h0.cb j hj (by rwa [dwb] at h)⟩
 have hgood:∀w∈dem2 v,Good l w.s:=λ w hw=>by
  obtain ⟨w0,hw0,rfl⟩:=d2m hw;rw [dws];exact hs.good w0 hw0
 have hspok:∀w∈dem2 v,SpOk l w:=λ w hw=>by
  obtain ⟨w0,hw0,rfl⟩:=d2m hw;have h0:=hs.spok w0 hw0
  exact ⟨by rw [dwp,dws];exact h0.ep,by rw [dwq,dws];exact h0.eq,
   by rw [dw0,dws];exact h0.es0,by rw [dwN,dwq,dwp];exact h0.esN⟩
 obtain ⟨b,hb1,hb2,hb3⟩:=hs.bud
 refine ⟨hrep,hwok,hgood,hspok,b,hb1,hb2,?_⟩
 rw [hb3];exact pCg λ j _=>by rw [d2c]
lemma l2z {v:List W} (h:∀w∈v,w.r≠2):ls2 v=0:= by
 induction v with
 | nil=>rfl
 | cons w t ih =>
  change Bool.rec (motive:=λ _=>Nat) (ls2 t) w.s (Nat.beq w.r 2)=0
  have hne:Nat.beq w.r 2=false:=beq_f (h w (by simp))
  rw [hne];exact ih (λ u hu=>h u (by simp [hu]))
lemma l2l {v:List W} {last:ℕ} (h:∀w∈v,w.r=2 -> w.s=last):ls2 v≤last:= by
 induction v with
 | nil=>simp [ls2]
 | cons w t ih =>
  change Bool.rec (motive:=λ _=>Nat) (ls2 t) w.s (Nat.beq w.r 2)≤last
  cases h2:Nat.beq w.r 2 with
  | true=>simp only [h w (by simp) (Nat.eq_of_beq_eq_true h2),le_rfl]
  | false=>exact ih (λ u hu=>h u (by simp [hu]))
lemma mRd {nr:ℕ} {f:ℕ -> List W -> Bool} {m g e n z:ℕ} {v1:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ} :
 mR_ nr f m g e n z v1 (d2W a) (d2W c) da dc s p q x y=mR_ nr f m g e n z v1 a c da dc s p q x y:= by
 unfold mR_;simp only [dwc,dws]
lemma mFmd {nr n e:ℕ} {f:ℕ -> List W -> Bool} {m g n' z:ℕ} {v1:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ} :
 mF n e (mR_ nr f m g e n' z v1) (d2W a) (d2W c) da dc s p q x y =
 mF n e (mR_ nr f m g e n' z v1) a c da dc s p q x y:= by
 unfold mF
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only [b1,b2,Bool.cond_false,Bool.cond_true,f0,f1,f2,bR,mRd]
lemma mO2e {thr:ℕ} {f:ℕ -> List W -> Bool} {m g e n z:ℕ} {v:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ} (hlt:thr < s) :
 mO2 thr f m g e n z v a c da dc s p q x y=mR_ 2 f m g e n z v a c da dc s p q x y:= by
 have hb:Nat.ble s thr=false:=Bool.eq_false_iff.2 λ h=>by have:=Nat.le_of_ble_eq_true h;omega
 unfold mO2;rw [hb]
lemma mFm2 {thr n e:ℕ} {f:ℕ -> List W -> Bool} {m g n' z:ℕ} {v:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ}
 (hlt:thr < s) (h:mF n e (mO2 thr f m g e n' z v) a c da dc s p q x y=false) :
 mF n e (mR_ 2 f m g e n' z v) a c da dc s p q x y=false:= by
 unfold mF at h ⊢
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only [b1,b2,Bool.cond_false,Bool.cond_true,f0,f1,f2,bR,mO2e hlt] at h ⊢<;>exact h
lemma n2e (f:ℕ -> List W -> Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) (go:(L_meta_90583.X -> L_meta_90583.X -> Bool) -> List L_meta_90583.X -> Bool) :
 n2_ f d l m g e n z v go=go (pair (mF n e (mR_ 2 f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):= by
 rw [← mkX_eq hv];unfold n2_ mF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma nNPe (f:ℕ -> List W -> Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) :
 nNP f d l m g e n z v =
  pNP (pair (mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v))))
   (pair (mF n e (mO2 (ls2 v) f m g e (Nat.pred n) z (dem2 v))))
   (v.map (mkx d l (wst d l v))):= by
 rw [← mkX_eq hv];unfold nNP mF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma pNPa {hf ho:L_meta_90583.X -> L_meta_90583.X -> Bool}:∀(xs z0 z3:List L_meta_90583.X),
 List.rec (motive:=λ _=>List L_meta_90583.X -> List L_meta_90583.X -> Bool) (λ _ _=>false)
  (λ a r ih z0 z3 =>
   Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) (ih z0 (a :: z3)) true (scan (ho a) z0))
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool) (ih (a :: z0) z3) true (scan (ho a) z3))
      true (scan (ho a) z0))
     (Nat.beq a.w.r 0))
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool) (ih z0 z3) true (scan (hf a) z3))
      true (scan (hf a) z0))
     true (scan (hf a) r))
    (Nat.beq a.w.r 2)) xs z0 z3=false →
 (∀a∈xs,a.w.r=2 -> ∀c∈z0,hf a c=false) ∧
 (∀a∈xs,a.w.r=2 -> ∀c∈z3,hf a c=false) ∧
 (∀a∈xs,a.w.r=0 -> ∀c∈z0,ho a c=false) ∧
 (∀a∈xs,a.w.r=0 -> ∀c∈z3,ho a c=false) ∧
 (∀a∈xs,a.w.r≠2 -> a.w.r≠0 -> ∀c∈z0,ho a c=false) ∧
 (∀a∈xs,∀c∈xs,a≠c -> (a.w.r=2∨c.w.r=2) -> hf a c=false∨hf c a=false) ∧
 (∀a∈xs,∀c∈xs,a≠c -> a.w.r≠2 -> c.w.r≠2 -> (a.w.r=0∨c.w.r=0) -> ho a c=false∨ho c a=false):= by
 intro xs;induction xs with
 | nil=>intro z0 z3 _;exact ⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
 | cons u r ih =>
  intro z0 z3 hp
  change Bool.rec (motive:=λ _=>Bool) _ _ (Nat.beq u.w.r 2)=false at hp
  cases hu2:Nat.beq u.w.r 2 with
  | true =>
   have eu2:u.w.r=2:=Nat.eq_of_beq_eq_true hu2
   rw [hu2] at hp;dsimp only at hp
   cases hsr:scan (hf u) r with
   | true=>rw [hsr] at hp;simp at hp
   | false =>
    rw [hsr] at hp;dsimp only at hp
    cases hs0:scan (hf u) z0 with
    | true=>rw [hs0] at hp;simp at hp
    | false =>
     rw [hs0] at hp;dsimp only at hp
     cases hs3:scan (hf u) z3 with
     | true=>rw [hs3] at hp;simp at hp
     | false =>
      rw [hs3] at hp;dsimp only at hp
      obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih z0 z3 hp
      refine ⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha2 ha0 c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs0 c hc;exact q1 a ha ha2 c hc
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs3 c hc;exact q2 a ha ha2 c hc
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;omega;exact q3 a ha ha0 c hc
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;omega;exact q4 a ha ha0 c hc
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd eu2 ha2;exact q5 a ha ha2 ha0 c hc
      . simp only [List.mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        . exact absurd rfl hne
        . exact Or.inl (sF0 hsr c hc)
        . exact Or.inr (sF0 hsr a ha)
        . exact q6 a ha c hc hne hr
      . simp only [List.mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        . exact absurd rfl hne
        . exact absurd eu2 ha2
        . exact absurd eu2 hc2
        . exact q7 a ha c hc hne ha2 hc2 hr
  | false =>
   have hu2ne:u.w.r≠2:=λ e=>by rw [e,Nat.beq_refl] at hu2;simp at hu2
   rw [hu2] at hp;dsimp only at hp
   cases hu0:Nat.beq u.w.r 0 with
   | true =>
    have eu0:u.w.r=0:=Nat.eq_of_beq_eq_true hu0
    rw [hu0] at hp;dsimp only at hp
    cases hs0:scan (ho u) z0 with
    | true=>rw [hs0] at hp;simp at hp
    | false =>
     rw [hs0] at hp;dsimp only at hp
     cases hs3:scan (ho u) z3 with
     | true=>rw [hs3] at hp;simp at hp
     | false =>
      rw [hs3] at hp;dsimp only at hp
      obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih (u :: z0) z3 hp
      refine ⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha2 ha0 c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha2 hu2ne;exact q1 a ha ha2 c (by simp [hc])
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha2 hu2ne;exact q2 a ha ha2 c hc
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs0 c hc;exact q3 a ha ha0 c (by simp [hc])
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs3 c hc;exact q4 a ha ha0 c hc
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd eu0 ha0;exact q5 a ha ha2 ha0 c (by simp [hc])
      . simp only [List.mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        . exact absurd rfl hne
        . exact Or.inr (q1 c hc (hr.resolve_left hu2ne) a (by simp))
        . exact Or.inl (q1 a ha (hr.resolve_right hu2ne) c (by simp))
        . exact q6 a ha c hc hne hr
      . simp only [List.mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        . exact absurd rfl hne
        . by_cases hc0:c.w.r=0
          . exact Or.inr (q3 c hc hc0 a (by simp))
          . exact Or.inr (q5 c hc hc2 hc0 a (by simp))
        . by_cases ha0:a.w.r=0
          . exact Or.inl (q3 a ha ha0 c (by simp))
          . exact Or.inl (q5 a ha ha2 ha0 c (by simp))
        . exact q7 a ha c hc hne ha2 hc2 hr
   | false =>
    have hu0ne:u.w.r≠0:=λ e=>by rw [e,Nat.beq_refl] at hu0;simp at hu0
    rw [hu0] at hp;dsimp only at hp
    cases hs0:scan (ho u) z0 with
    | true=>rw [hs0] at hp;simp at hp
    | false =>
     rw [hs0] at hp;dsimp only at hp
     obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih z0 (u :: z3) hp
     refine ⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha2 ha0 c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
     . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha2 hu2ne;exact q1 a ha ha2 c hc
     . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha2 hu2ne;exact q2 a ha ha2 c (by simp [hc])
     . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha0 hu0ne;exact q3 a ha ha0 c hc
     . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha0 hu0ne;exact q4 a ha ha0 c (by simp [hc])
     . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs0 c hc;exact q5 a ha ha2 ha0 c hc
     . simp only [List.mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
       . exact absurd rfl hne
       . exact Or.inr (q2 c hc (hr.resolve_left hu2ne) a (by simp))
       . exact Or.inl (q2 a ha (hr.resolve_right hu2ne) c (by simp))
       . exact q6 a ha c hc hne hr
     . simp only [List.mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
       . exact absurd rfl hne
       . exact Or.inr (q4 c hc (hr.resolve_left hu0ne) a (by simp))
       . exact Or.inl (q4 a ha (hr.resolve_right hu0ne) c (by simp))
       . exact q7 a ha c hc hne ha2 hc2 hr
lemma pNPf {hf ho:L_meta_90583.X -> L_meta_90583.X -> Bool} {xs:List L_meta_90583.X} (hp:pNP hf ho xs=false)
 {a c:L_meta_90583.X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c) (hr:a.w.r=2∨c.w.r=2) :
 hf a c=false∨hf c a=false:=(pNPa xs [] [] hp).2.2.2.2.2.1 a ha c hc hne hr
lemma pNPo {hf ho:L_meta_90583.X -> L_meta_90583.X -> Bool} {xs:List L_meta_90583.X} (hp:pNP hf ho xs=false)
 {a c:L_meta_90583.X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c) (ha2:a.w.r≠2) (hc2:c.w.r≠2) (hr:a.w.r=0∨c.w.r=0) :
 ho a c=false∨ho c a=false:=(pNPa xs [] [] hp).2.2.2.2.2.2 a ha c hc hne ha2 hc2 hr
def CP (R:ℕ -> ℕ) (last:ℕ) (v:List W):Prop :=
 (∀w∈v,w.r=0∨w.r=2∨w.r=R w.s) ∧
 (∀w∈v,w.r=2 -> w.s=last∧last≠0) ∧
 (last≠0 -> ∀w∈v,w.s=last -> w.r=2)
lemma HR.live {R:ℕ -> ℕ} {m T k t r:ℕ} {S:Finset ℕ} (h:HR R m T k t S r):Live R m T k t S:= by
 induction h with
 | zero hl=>exact hl
 | succ hb _ ih=>exact hb.live ih
lemma HR.le {R:ℕ -> ℕ} {m T k t r:ℕ} {S:Finset ℕ} (h:HR R m T k t S r):r≤k:= by
 induction h with
 | zero _=>exact Nat.zero_le _
 | succ _ _ ih=>omega
lemma swB {R:ℕ -> ℕ} {d1 d2:Bool} {u1 v1 a c:ℕ} {S S1 S2:Finset ℕ}
 (hb1:Bi R d1 u1 v1 S S1) (hb2:Bi R d2 a c S1 S2)
 (hg1S:op d1 u1 v1∉S) (hag:a≠op d1 u1 v1) (hcg:c≠op d1 u1 v1) :
 ∃S1',Bi R d2 a c S S1'∧Bi R d1 u1 v1 S1' S2:= by
 classical
 obtain ⟨huv,U1,eS,eS1,hal1⟩:=hb1
 obtain ⟨hac,U2,eS1',eS2,hal2⟩:=hb2
 set g1:=op d1 u1 v1;set g2:=op d2 a c
 have haS:a∈S:= by
  have ha1:a∈S1:= by rw [eS1'];simp
  rw [eS1,Finset.mem_insert] at ha1;have:=ha1.resolve_left hag
  rw [eS];simp [this]
 have hcS:c∈S:= by
  have hc1:c∈S1:= by rw [eS1'];simp
  rw [eS1,Finset.mem_insert] at hc1;have:=hc1.resolve_left hcg
  rw [eS];simp [this]
 have hg1U2:g1∈U2:= by
  have:g1∈S1:= by rw [eS1];simp
  rw [eS1',Finset.mem_insert,Finset.mem_insert] at this
  exact (this.resolve_left hag.symm).resolve_left hcg.symm
 let U1':Finset ℕ:=S.filter (λ x=>(x≠a∧x≠c)∨x∈S2∨x=u1∨x=v1)
 let S1':Finset ℕ:=insert g2 U1'
 let U2':Finset ℕ:=insert g2 (U2.erase g1)
 refine ⟨S1',⟨hac,U1',?_,rfl,hal2⟩,⟨huv,U2',?_,?_,hal1⟩⟩
 . ext x;simp only [Finset.mem_insert,U1',Finset.mem_filter]
   constructor
   . intro hx;rcases eq_or_ne x a with rfl|hxa;exact Or.inl rfl
     rcases eq_or_ne x c with rfl|hxc;exact Or.inr (Or.inl rfl)
     exact Or.inr (Or.inr ⟨hx,Or.inl ⟨hxa,hxc⟩⟩)
   . rintro (rfl|rfl|⟨hx,_⟩);exact haS;exact hcS;exact hx
 . ext x;simp only [S1',U1',U2',Finset.mem_insert,Finset.mem_filter,Finset.mem_erase]
   rcases eq_or_ne x g2 with rfl|hxg2
   . simp
   . rcases eq_or_ne x u1 with rfl|hxu
     . have:x∈S:= by rw [eS];simp
       simp [this]
     . rcases eq_or_ne x v1 with rfl|hxv
       . have:x∈S:= by rw [eS];simp
         simp [this]
       . simp only [hxg2,hxu,hxv,false_or,or_false]
         have hSU1:x∈S↔x∈U1:= by rw [eS];simp [hxu,hxv]
         constructor
         . rintro ⟨hxS,hcond⟩
           have hne1:x≠g1:=λ e=>hg1S (e▸hxS)
           have hxS1:x∈S1:= by rw [eS1];exact Finset.mem_insert_of_mem (hSU1.1 hxS)
           refine ⟨hne1,?_⟩
           rw [eS1',Finset.mem_insert,Finset.mem_insert] at hxS1
           rcases hcond with ⟨hxa,hxc⟩|hxS2
           . exact (hxS1.resolve_left hxa).resolve_left hxc
           . rw [eS2,Finset.mem_insert] at hxS2;exact hxS2.resolve_left hxg2
         . rintro ⟨hne1,hxU2⟩
           have hxS1:x∈S1:= by rw [eS1'];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxU2)
           rw [eS1,Finset.mem_insert] at hxS1
           have hxS:x∈S:=hSU1.2 (hxS1.resolve_left hne1)
           exact ⟨hxS,Or.inr (by rw [eS2];exact Finset.mem_insert_of_mem hxU2)⟩
 . change S2=insert g1 U2'
   ext x;simp only [U2',Finset.mem_insert,Finset.mem_erase,eS2]
   rcases eq_or_ne x g1 with rfl|hne
   . simp [hg1U2]
   . simp [hne]
lemma RP.live {R:ℕ -> ℕ} {m T last k t:ℕ} {S:Finset ℕ} (h:RP R m T last k t S):Live R m T k t S:= by
 induction h with
 | stop=>exact .stop
 | bi hb _ _ ih=>exact hb.live ih
 | un hu _ hl=>exact hu.live hl
lemma h2rP {R:ℕ -> ℕ} {m T:ℕ} :
 ∀(r k t last:ℕ) (S:Finset ℕ),
 HR R m T k t S r -> ¬ HR R m T k t S (r+1) →
 NSh m T k t (C m (S:Set ℕ)) →
 (last=0∨∀d a b S1,a≠last -> b≠last -> k≥1 -> r≥1 -> Bi R d a b S S1 -> HR R m T (k-1) t S1 (r-1) -> last < op d a b) →
 RP R m T last k t S:= by
 classical
 intro r;induction r with
 | zero =>
  intro k t last S hr hmax _ _
  have hnoBi:∀k0 d x y S',k=k0+1 -> Bi R d x y S S' -> ¬ Live R m T k0 t S':= by
   rintro k0 d x y S' rfl hb hl;exact hmax (.succ hb (.zero hl))
  cases hl:hr.live with
  | stop=>exact .stop
  | bi hab hal hl1=>exact absurd hl1 (hnoBi _ _ _ _ _ rfl ⟨hab,_,rfl,rfl,hal⟩)
  | un hl1=>exact .un ⟨_,rfl,rfl⟩ hnoBi hl1
 | succ r ih =>
  intro k t last S hr hmax hns hmin
  have hex:∃g,∃d a b S1,op d a b=g∧Bi R d a b S S1∧HR R m T (k-1) t S1 r:= by
   cases hr with|succ hb hr1=>exact ⟨_,_,_,_,_,rfl,hb,hr1⟩
  let g1:=Nat.find hex
  obtain ⟨d1,u1,v1,S1,eg1,hb1,hr1⟩:=Nat.find_spec hex
  have hk1:k=(k-1)+1:= by cases hr;simp
  have hcond:last=0∨u1=last∨v1=last∨last < op d1 u1 v1:= by
   rcases hmin with rfl|hmin;· exact Or.inl rfl
   by_cases hu:u1=last;· exact Or.inr (Or.inl hu)
   by_cases hv:v1=last;· exact Or.inr (Or.inr (Or.inl hv))
   exact Or.inr (Or.inr (Or.inr (hmin d1 u1 v1 S1 hu hv (by omega) (by omega) hb1 hr1)))
  have hmax1:¬ HR R m T (k-1) t S1 (r+1):=λ h=>hmax (by rw [hk1];exact .succ hb1 h)
  have hns1:NSh m T (k-1) t (C m (S1:Set ℕ)):=(hb1.min hr1.live (by rw [← hk1];exact hns)).2
  have hg1S:op d1 u1 v1∉S:=λ h=>hb1.fresh hr1.live (by rw [← hk1];exact hns) (sC _ _ (by simpa using h))
  have hmin1:op d1 u1 v1=0∨∀d a b S2,a≠op d1 u1 v1 -> b≠op d1 u1 v1 -> k-1≥1 -> r≥1 -> Bi R d a b S1 S2 -> HR R m T (k-1-1) t S2 (r-1) -> op d1 u1 v1 < op d a b:= by
   right;intro d2 a c S2 ha hc hk2 hr2 hb2 hr2'
   obtain ⟨S1',hb2',hb1'⟩:=swB hb1 hb2 hg1S ha hc
   have hrun':HR R m T (k-1) t S1' r:= by
    have e1:k-1=(k-1-1)+1:= by omega
    have e2:r=(r-1)+1:= by omega
    rw [e1,e2];exact .succ hb1' hr2'
   have hle:g1≤op d2 a c:=Nat.find_min' hex ⟨d2,a,c,S1',rfl,hb2',hrun'⟩
   have hne:op d1 u1 v1≠op d2 a c:= by
    intro eq
    have hmem1:op d1 u1 v1∈S1:= by obtain ⟨_,U,_,e2,_⟩:=hb1;rw [e2];simp
    have e1:k-1=(k-1-1)+1:= by omega
    have hfr2:op d2 a c∉S1:=λ h=>hb2.fresh hr2'.live (e1▸hns1) (sC _ _ (by simpa using h))
    exact hfr2 (eq▸hmem1)
   omega
  rw [hk1]
  exact .bi hb1 hcond (ih (k-1) t (op d1 u1 v1) S1 hr1 hmax1 hns1 hmin1)
lemma l2rP {R:ℕ -> ℕ} {m T k t:ℕ} {S:Finset ℕ}
 (hl:Live R m T k t S) (hns:NSh m T k t (C m (S:Set ℕ))):RP R m T 0 k t S:= by
 classical
 have aux:∀n,HR R m T k t S (k-n) -> ∃r,HR R m T k t S r∧¬ HR R m T k t S (r+1):= by
  intro n;induction n with
  | zero=>intro h;exact ⟨k,by simpa using h,λ h1=>by have:=h1.le;omega⟩
  | succ n ih =>
   intro h
   by_cases h1:HR R m T k t S (k-n)
   . exact ih h1
   . by_cases hkn:k-(n+1)+1=k-n
     . exact ⟨k-(n+1),h,by rwa [hkn]⟩
     . exact ih (by have heq:k-(n+1)=k-n:=(by omega);rw [← heq];exact h)
 obtain ⟨r,hr,hmax⟩:=aux k (by simp;exact .zero hl)
 exact h2rP r k t 0 S hr hmax hns (Or.inl rfl)
lemma lb2r {R:ℕ -> ℕ} {m T k0 t:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ}
 (hb:Bi R d a b S S1) (hl:Live R m T k0 t S1) (hns:NSh m T (k0+1) t (C m (S:Set ℕ))) :
 ∃d1 x y S2,Bi R d1 x y S S2∧RP R m T (op d1 x y) k0 t S2:= by
 classical
 have aux:∀n,HR R m T (k0+1) t S (k0+1-n) -> ∃r,1≤r∧HR R m T (k0+1) t S r∧¬ HR R m T (k0+1) t S (r+1):= by
  intro n;induction n with
  | zero=>intro h;exact ⟨k0+1,by omega,by simpa using h,λ h1=>by have:=h1.le;omega⟩
  | succ n ih =>
   intro h
   by_cases h1:HR R m T (k0+1) t S (k0+1-n)
   . exact ih h1
   . by_cases hkn:k0+1-(n+1)+1=k0+1-n
     . have hge:1≤k0+1-(n+1):= by
        by_contra hc;have h0:k0+1-(n+1)=0:= by omega
        have h1':k0+1-n=1:= by omega
        exact h1 (by rw [h1'];exact .succ hb (.zero hl))
       exact ⟨k0+1-(n+1),hge,h,by rwa [hkn]⟩
     . exact ih (by have heq:k0+1-(n+1)=k0+1-n:=(by omega);rw [← heq];exact h)
 obtain ⟨r,hr1,hr,hmax⟩:=aux k0 (by simp;exact .succ hb (.zero hl))
 cases r with
 | zero=>omega
 | succ r =>
  have hp:=h2rP (r+1) (k0+1) t 0 S hr hmax hns (Or.inl rfl)
  cases hp with
  | bi hb' _ hr'=>exact ⟨_,_,_,_,hb',hr'⟩
  | un _ hnoBi _=>exact absurd hl (hnoBi k0 d a b S1 rfl hb)
lemma mvf (F:ℕ -> ℕ -> ℕ -> List W -> Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) (h:mv F l m g k t z v y=false) :
 nNP (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v=false ∧
 ∀s,t=s+1 -> ntC (pos' s) l (λ q z v=>tst (pos' s) l (k-s) v (λ y =>
  bif n2_ (F (k-2) s) (pos' s) l m g (k-1-s-y) v.length z v (pairsP q) then true
  else prd s (λ s=>ntC (pos' s) l (λ q' z v=>tst (pos' s) l (k-1-s) v (λ y =>
   node (F (k-3) s) (pos' s) l m g (k-2-s-y) v.length z v (pairsQ q q')))
   m g (k-1-s-y) v.length z (q+1) v))) m g (k-s-y) v.length z 0 (frz v)=false:= by
 change (Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>ntC (pos s) l (λ q z v=>tst (pos s) l (k-s) v (λ y =>
  (Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC (pos s) l (λ q' z v=>tst (pos s) l (k-1-s) v (λ y =>
   node (F (k-3) s) (pos s) l m g (k-2-s-y) v.length z v (pairsQ q q')))
   m g (k-1-s-y) v.length z (q+1) v)) true
   (n2_ (F (k-2) s) (pos s) l m g (k-1-s-y) v.length z v (pairsP q)):Bool))) m g (k-s-y) v.length z 0 v')
  (frz v))) true
  (nNP (F (k-1) t) (pos t) l m g (k-t-y) v.length z v):Bool)=false at h
 simp only [bR,pos_eq] at h
 cases h1:nNP (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v with
 | true=>rw [h1] at h;simp at h
 | false =>
  rw [h1,Bool.cond_false] at h
  refine ⟨rfl,?_⟩
  rintro s rfl
  dsimp only [prd] at h
  cases hp:pos' s<;>simp only [hp,cond_true,cond_false] at h ⊢<;>exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nB {f:ℕ -> List W -> Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(L_meta_90583.X -> L_meta_90583.X -> Bool) -> List L_meta_90583.X -> Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hgo:∀h xs,go h xs=false -> ∀a c:W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:node f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:= by
 rw [node_eq _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSd X hs hm hk hd hn hSe hb hl ha hc h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSd X hs hm hk hd hn hSe hb.symm hl hc ha h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2,opC],by rw [e,opW_r]⟩) id⟩
lemma gSO {thr:ℕ} {f:ℕ -> List W -> Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hlt:thr < (opW d' a c).s)
 (hp:pair (mF n e (midO thr f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
 ∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,w=opW d' a c∨w∈v :=
 gSm X (nr:=0) hs hm hk hd hn hSe hb hl ha hc (mFmO hlt (pF0 (hs.spok a ha) (hs.spok c hc) hp d'))
lemma nOb {thr:ℕ} {f:ℕ -> List W -> Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(L_meta_90583.X -> L_meta_90583.X -> Bool) -> List L_meta_90583.X -> Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S') (hlt:thr < op d' x y)
 (hgo:∀h xs,go h xs=false -> ∀a c:W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:nodeO thr f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:= by
 rw [nodeO_eq _ _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb hl ha hc (by rw [oWs2];exact hlt) h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [oWs2,opC];exact hlt) h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2,opC],by rw [e,opW_r]⟩) id⟩
lemma n2b {f:ℕ -> List W -> Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(L_meta_90583.X -> L_meta_90583.X -> Bool) -> List L_meta_90583.X -> Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hgo:∀h xs,go h xs=false -> ∀a c:W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:n2_ f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=2)∨w∈v:= by
 rw [n2e _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hs hm hk hd hn hSe hb hl ha hc (pF0 (hs.spok a ha) (hs.spok c hc) h d')
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs],by rw [e,oWRr]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hs hm hk hd hn hSe hb.symm hl hc ha (pF0 (hs.spok c hc) (hs.spok a ha) h d')
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,opC],by rw [e,oWRr]⟩) id⟩
lemma nNPb {f:ℕ -> List W -> Bool} {d:Bool} {e n z t k k' last:ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 (hR:RR R) (hs:StOk P T l (k+1) t z v S) (hcod:CP R last v)
 (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hpor:last=0∨x=last∨y=last∨last < op d' x y)
 (hp:nNP f d l m g e n z v=false) :
 ∃z' r,f z' r=false∧StOk P T l k t z' r S'∧CP R (op d' x y) r:= by
 rw [nNPe _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 have hneX:mkx d l (wst d l v) a≠mkx d l (wst d l v) c:=λ e=>hb.1 (congrArg L_meta_90583.X.s e)
 have hsD:=hs.d2o
 have haD:d2W a∈dem2 v:= by rw [d2e];exact List.mem_map_of_mem ha
 have hcD:d2W c∈dem2 v:= by rw [d2e];exact List.mem_map_of_mem hc
 have hnD:n=(dem2 v).length:= by rw [hn,d2l]
 have hfr:(opW d' a c).s≠0:=λ e=>hb.fresh hl hm.2 (by rw [← oWs2,e];simp [C])
 have hfr':op d' a.s c.s≠0:= by rwa [← oWs2]
 have hmem_cod:∀{r:List W},(∀w∈r,(w.s=op d' a.s c.s∧w.r=2)∨w∈dem2 v) →
  (∀w∈dem2 v,w.s≠op d' a.s c.s) -> CP R (op d' a.s c.s) r:= by
  intro r hr hosD
  refine ⟨λ w hw=>?_,λ w hw hw2=>?_,λ _ w hw hws=>?_⟩
  . rcases hr w hw with ⟨_,e2⟩|hwD
    . exact Or.inr (Or.inl e2)
    . obtain ⟨w0,hw0,rfl⟩:=d2m hwD
      rcases dwr w0 with h0|h0
      . exact Or.inl h0
      . rw [h0,dws];exact hcod.1 w0 hw0
  . rcases hr w hw with ⟨e1,_⟩|hwD
    . exact ⟨e1,hfr'⟩
    . obtain ⟨w0,_,rfl⟩:=d2m hwD;exact absurd hw2 (dw2 w0)
  . rcases hr w hw with ⟨_,e2⟩|hwD
    . exact e2
    . exact absurd hws (hosD w hwD)
 have hosD:∀w∈dem2 v,w.s≠op d' a.s c.s:=λ w hw e=>hb.fresh hl hm.2 (by
  rw [← e];exact sC _ _ (by simpa using hsD.rep.mem.2 ⟨w,hw,rfl⟩))
 have finish_free:pair (mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v))) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false ∨
  pair (mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v))) (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false →
  ∃z' r,f z' r=false∧StOk P T l k t z' r S'∧CP R (op d' a.s c.s) r:= by
  rintro (h|h)
  . have hp':=pF0 (hs.spok a ha) (hs.spok c hc) h d'
    have eop:opW d' (d2W a) (d2W c)=opW d' a c:= by cases d'<;>simp [opW,oWR,dws,dwa,dwb,dwp,dwq]
    rw [← mFmd,← d2w,← eop] at hp'
    have hbd':Bi R d' (d2W a).s (d2W c).s S S':= by simpa [dws] using hb
    have hhp':mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v)) (d2W a) (d2W c)
     (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W a) (d2W c)) 0)
     (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W c) (d2W a)) 0)
     (opW d' (d2W a) (d2W c)).s (opW d' (d2W a) (d2W c)).p (opW d' (d2W a) (d2W c)).q
     (opW d' (d2W a) (d2W c)).a (opW d' (d2W a) (d2W c)).b=false:= by
     simpa [dfc,dws,d2w] using hp'
    obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hsD hm hk hd hnD hSe hbd' hl haD hcD hhp'
    exact ⟨z',r,h1,h2,hmem_cod (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,dws,dws],by rw [e,oWRr]⟩) id) hosD⟩
  . have hp':=pF0 (hs.spok c hc) (hs.spok a ha) h d'
    have eop:opW d' (d2W c) (d2W a)=opW d' c a:= by cases d'<;>simp [opW,oWR,dws,dwa,dwb,dwp,dwq]
    rw [← mFmd,← d2w,← eop] at hp'
    have hbd':Bi R d' (d2W c).s (d2W a).s S S':= by simpa [dws] using hb.symm
    have hhp':mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v)) (d2W c) (d2W a)
     (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W c) (d2W a)) 0)
     (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W a) (d2W c)) 0)
     (opW d' (d2W c) (d2W a)).s (opW d' (d2W c) (d2W a)).p (opW d' (d2W c) (d2W a)).q
     (opW d' (d2W c) (d2W a)).a (opW d' (d2W c) (d2W a)).b=false:= by
     simpa [dfc,dws,d2w] using hp'
    obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hsD hm hk hd hnD hSe hbd' hl hcD haD hhp'
    exact ⟨z',r,h1,h2,hmem_cod (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,dws,dws,opC],by rw [e,oWRr]⟩) id) hosD⟩
 by_cases h2:a.r=2∨c.r=2
 . exact finish_free (pNPf hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) hneX h2)
 . push Not at h2
   have hr0:a.r=0∨c.r=0:= by
    by_contra h0;push Not at h0
    have h1:a.r=R a.s:=((hcod.1 a ha).resolve_left h0.1).resolve_left h2.1
    have h2':c.r=R c.s:=((hcod.1 c hc).resolve_left h0.2).resolve_left h2.2
    exact hR _ _ _ (by rw [← h1];exact h0.1) (by rw [← h2'];exact h0.2) hb.2.choose_spec.2.2
   have hlt:ls2 v < op d' a.s c.s:= by
    rcases hpor with rfl|rfl|rfl|hlt
    . rw [l2z (λ w hw hw2=>(hcod.2.1 w hw hw2).2 rfl)];omega
    . by_cases hl0:a.s=0
      . rw [l2z (λ w hw hw2=>(hcod.2.1 w hw hw2).2 hl0)];omega
      . exact absurd (hcod.2.2 hl0 a ha rfl) h2.1
    . by_cases hl0:c.s=0
      . rw [l2z (λ w hw hw2=>(hcod.2.1 w hw hw2).2 hl0)];omega
      . exact absurd (hcod.2.2 hl0 c hc rfl) h2.2
    . have:=l2l (λ w hw hw2=>(hcod.2.1 w hw hw2).1);omega
   rcases pNPo hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) hneX h2.1 h2.2 hr0 with h|h
   . have hp':=mFm2 (by simpa [oWs2] using hlt) (pF0 (hs.spok a ha) (hs.spok c hc) h d')
     have eop:opW d' (d2W a) (d2W c)=opW d' a c:= by cases d'<;>simp [opW,oWR,dws,dwa,dwb,dwp,dwq]
     rw [← mFmd,← d2w,← eop] at hp'
     have hbd':Bi R d' (d2W a).s (d2W c).s S S':= by simpa [dws] using hb
     have hhp':mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v)) (d2W a) (d2W c)
      (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W a) (d2W c)) 0)
      (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W c) (d2W a)) 0)
      (opW d' (d2W a) (d2W c)).s (opW d' (d2W a) (d2W c)).p (opW d' (d2W a) (d2W c)).q
      (opW d' (d2W a) (d2W c)).a (opW d' (d2W a) (d2W c)).b=false:= by
      simpa [dfc,dws,d2w] using hp'
     obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hsD hm hk hd hnD hSe hbd' hl haD hcD hhp'
     exact ⟨z',r,h1,h2,hmem_cod (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,dws,dws],by rw [e,oWRr]⟩) id) hosD⟩
   . have hp':=mFm2 (by simpa [oWs2,opC] using hlt) (pF0 (hs.spok c hc) (hs.spok a ha) h d')
     have eop:opW d' (d2W c) (d2W a)=opW d' c a:= by cases d'<;>simp [opW,oWR,dws,dwa,dwb,dwp,dwq]
     rw [← mFmd,← d2w,← eop] at hp'
     have hbd':Bi R d' (d2W c).s (d2W a).s S S':= by simpa [dws] using hb.symm
     have hhp':mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v)) (d2W c) (d2W a)
      (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W c) (d2W a)) 0)
      (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W a) (d2W c)) 0)
      (opW d' (d2W c) (d2W a)).s (opW d' (d2W c) (d2W a)).p (opW d' (d2W c) (d2W a)).q
      (opW d' (d2W c) (d2W a)).a (opW d' (d2W c) (d2W a)).b=false:= by
      simpa [dfc,dws,d2w] using hp'
     obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hsD hm hk hd hnD hSe hbd' hl hcD haD hhp'
     exact ⟨z',r,h1,h2,hmem_cod (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,dws,dws,opC],by rw [e,oWRr]⟩) id) hosD⟩
lemma mvs {R:ℕ -> ℕ} (hR:RR R) {F:ℕ -> ℕ -> ℕ -> List W -> Bool}
 (hF:∀{R':ℕ -> ℕ} {last':ℕ},RR R' -> ∀(k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false -> StOk P T l k t z v S -> CP R' last' v -> ∀k'≤k,RP R' m T last' k' t S -> NSh m T k' t (C m (S:Set ℕ)) -> False)
 {k t z y last:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hcod:CP R last v) (hlen:2≤v.length)
 (h:mv F l m g k t z v y=false):∀k'≤k,RP R m T last k' t S -> NSh m T k' t (C m (S:Set ℕ)) -> (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)) -> False:= by
 intro k' hk hpor hns hy
 obtain ⟨hA,hN⟩:=mvf F l m g k t z v y h
 have hcard:=hs.rep.card
 cases hpor with
 | stop =>
  have:=hs.rep.card;simp at this;omega
 | bi hb hcond hpor1 =>
  rename_i k0 d a b S1
  have hl:=hpor1.live
  have hm:Min R m T (k0+1) t S:=⟨hb.live hl,hns⟩
  obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
  obtain ⟨z',r,hf,hst,hcod'⟩:=nNPb X hR hs hcod hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl hcond hA
  exact hF hR _ _ _ _ _ hf hst hcod' k0 (by simpa using hk) hpor1 (hb.min hl hns).2
 | un hu0 hnoBi hl0 =>
  rename_i k0_u t0_u a0_u S1_u
  have hm:Min R m T (k0_u+1) (t0_u+1) S:=⟨hu0.live hl0,hns⟩
  classical
  let R1:ℕ -> ℕ:=λ x=>if x∈S then 3 else 0
  have hR1:RR R1:= by
   intro d' x y hx hy hal
   have hx':x∈S:= by by_contra h';simp [R1,h'] at hx
   have hy':y∈S:= by by_contra h';simp [R1,h'] at hy
   simp only [Al,R1,if_pos hx',if_pos hy'] at hal
   cases d'<;>simp at hal
  have hR1_2:∀d' x y,(R1 x=0∨R1 y=0) -> Al R1 d' x y:= by
   intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw [h]<;>cases d'<;>simp
  have hcodF:∀w∈frz v,w.r=R1 w.s∧w.r≠2:= by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw
   have hws:w0.s∈S:=hs.rep.mem.2 ⟨w0,hw0,rfl⟩
   exact ⟨by simp [R1,hws],by simp⟩
  rcases fMv (k0_u+1) (t0_u+1) S hm (by omega) with
   ⟨k0,d,a,b,S1,hk0,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,hk0,ht0,hu,hb,hl⟩ |
   ⟨k0,t0,a,a',d,S1,S2,S3,hk0,ht0,hu,hne,hu',hb,hl⟩
  . exact hnoBi k0 d a b S1 hk0 hb hl
  . have ek:k0_u=k0+1:= by omega
    have et:t0=t0_u:= by omega
    subst ek et
    obtain ⟨k,rfl⟩:∃j,k=j+2:=⟨k-2,by omega⟩
    have hl1:=hb.live hl
    have hfS:a^^^m∉S:=λ h=>hu.fresh hl1 hm.2 (sC _ _ (by simpa using h))
    have hmW1:NSh m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):= by
     intro q u hu' hq hqt hsol
     refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (sC _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
     rintro x ((hx|hx)|hx)
     . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
       exact Or.inr (Or.inl hxS)
     . have hsub:=hu.sub.2 hx;simp only [Finset.mem_insert] at hsub
       rcases hsub with rfl|hsub
       . exact Or.inl rfl
       . exact Or.inr (Or.inl hsub)
     . exact Or.inr (Or.inr hx)
    have hba:R1 (a^^^m)=0∨R1 c=0:=Or.inl (by simp [R1,hfS])
    rcases fRb hR1_2 hba hb hl hmW1 with hl'|⟨k1,d',x,y,S1',hk1,hx,hy',hb1,hl1'⟩
    . have hb1:Bi R1 d (a^^^m) c S1 S2:= by
       obtain ⟨hab,U,e1,e2,_⟩:=hb
       exact ⟨hab,U,e1,e2,hR1_2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
      obtain ⟨d1,x1,y1,S2',hb1',hpor2⟩:=lb2r hb1 hl' (hu.min hl1 hm.2).2
      have hhl2:=hpor2.live
      have hxy1:x1=a^^^m∨y1=a^^^m:= by
       by_contra hne'
       push Not at hne'
       have hxS:x1∈S:= by
        have:=hu.sub.2 hb1'.sub.1;simp only [Finset.mem_insert] at this;exact this.resolve_left hne'.1
       have hyS:y1∈S:= by
        have:=hu.sub.2 hb1'.sub.2.1;simp only [Finset.mem_insert] at this;exact this.resolve_left hne'.2
       exact hR1 d1 x1 y1 (by simp [R1,hxS]) (by simp [R1,hyS]) hb1'.2.choose_spec.2.2
      have hsF:=hs.frz
      obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
      have h2:=hN t0 rfl
      obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nCs X (k:=k+1) hsF hm (by omega) (fLn v).symm (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) h2
      have hm1:Min R1 m T (k0+1) t0 S1:=⟨hb1'.live hhl2,(hu.min hl1 hm.2).2⟩
      obtain ⟨y1_,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
      have hf1:=(hF1 _).symm.trans hf1
      beta_reduce at hf1
      rw [Bool.cond_eq_ite] at hf1
      split_ifs at hf1 with hf2
      rw [Bool.not_eq_true] at hf2
      have hstep:∃z' r,F k t0 z' r=false∧StOk P T l k t0 z' r S2'∧∀w∈r,(w.s=op d1 x1 y1∧w.r=2)∨w∈r1:= by
       rcases hxy1 with rfl|rfl
       . exact n2b X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1' hhl2 hy1) hb1' hhl2 (λ h xs hp a c ha hc hax hcy hxs=>by
          subst hxs
          exact Or.inl (pPf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst1.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (λ e=>hb1'.1 (by rw [← hcy,← e];rfl)))) hf2
       . obtain ⟨z',r,hf,hst,hmem⟩:=n2b X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1'.symm hhl2 hy1) hb1'.symm hhl2 (λ h xs hp a c ha hc hax hcy hxs=>by
          subst hxs
          exact Or.inl (pPf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst1.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (λ e=>hb1'.symm.1 (by rw [← hcy,← e];rfl)))) hf2
         exact ⟨z',r,hf,hst,λ w hw=>(hmem w hw).imp (λ ⟨e1,e2⟩=>⟨by rw [e1,opC],e2⟩) id⟩
      obtain ⟨z',r,hf,hst,hmem⟩:=hstep
      have hfr1:op d1 x1 y1≠0:=λ e=>hb1'.fresh hhl2 hm1.2 (by rw [e];simp [C])
      have hos1:∀w∈r1,w.s≠op d1 x1 y1:=λ w hw e=>hb1'.fresh hhl2 hm1.2 (by
       rw [← e];exact sC _ _ (by simpa using hst1.rep.mem.2 ⟨w,hw,rfl⟩))
      have hr1_ne2:∀w∈r1,w.r≠2:=λ w hw=>by
       rcases hmem1 w hw with rfl|hwF
       . simp [notW]
       . exact (hcodF w hwF).2
      have hcod2:CP R1 (op d1 x1 y1) r:= by
       refine ⟨λ w hw=>?_,λ w hw hw2=>?_,λ _ w hw hws=>?_⟩
       . rcases hmem w hw with ⟨_,e2⟩|hw1
         . exact Or.inr (Or.inl e2)
         . rcases hmem1 w hw1 with rfl|hwF
           . exact Or.inl rfl
           . exact Or.inr (Or.inr (hcodF w hwF).1)
       . rcases hmem w hw with ⟨e1,_⟩|hw1
         . exact ⟨e1,hfr1⟩
         . exact absurd hw2 (hr1_ne2 w hw1)
       . rcases hmem w hw with ⟨_,e2⟩|hw1
         . exact e2
         . exact absurd hws (hos1 w hw1)
      exact hF hR1 _ _ _ _ _ hf hst hcod2 k0 (by simpa using hk) hpor2 (hb1'.min hhl2 hm1.2).2
    . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
      have hyS:y∈S:= by by_contra h';simp [R1,h'] at hy'
      obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (λ e=>hfS (e▸hxS)) (λ e=>hfS (e▸hyS)) hb1 hl1'
      exact hnoBi (k1+1) d' x y S' (by omega) hbC hlC
  . have ek:k0_u=k0+2:= by omega
    have et:t0_u=t0+1:= by omega
    subst ek et
    obtain ⟨k,rfl⟩:∃j,k=j+3:=⟨k-3,by omega⟩
    have hl1:=hb.live hl
    have hl2:=hu'.live hl1
    have hfS:a^^^m∉S:=λ h=>hu.fresh hl2 hm.2 (sC _ _ (by simpa using h))
    have hfS1:a'^^^m∉S1:=λ h=>hu'.fresh hl1 (hu.min hl2 hm.2).2 (sC _ _ (by simpa using h))
    have hfS':a'^^^m∉S:= by
     intro hmem
     have hne_a:a'^^^m≠a:= by
      intro eq;apply hne
      have:=congrArg (·^^^m) eq
      rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this
      exact this
     obtain ⟨U,eS,eS1⟩:=hu
     rw [eS,Finset.mem_insert] at hmem
     rcases hmem with h1|h1
     . exact hne_a h1
     . exact hfS1 (by rw [eS1];simp [h1])
    have hmW2:NSh m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):= by
     intro q u hu1 hq hqt hsol
     refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
      (.un (a:=a) (sC _ _ (by simpa using hu.sub.1))
       (.un (a:=a') (by
        have h1:=hu.sub.2 hu'.sub.1;simp only [Finset.mem_insert] at h1
        rcases h1 with rfl|h1
        . exact Or.inl rfl
        . exact Or.inr (sC _ _ (by simpa using h1))) (hsol.widen ?_)))
     rintro x ((hx|hx)|hx)
     . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
       exact Or.inr (Or.inr (Or.inl hxS))
     . have hsub2:=hu'.sub.2 hx;simp only [Finset.mem_insert] at hsub2
       rcases hsub2 with rfl|hsub2
       . exact Or.inl rfl
       . have hsub1:=hu.sub.2 hsub2;simp only [Finset.mem_insert] at hsub1
         rcases hsub1 with rfl|hsub1
         . exact Or.inr (Or.inl rfl)
         . exact Or.inr (Or.inr (Or.inl hsub1))
     . exact Or.inr (Or.inr (Or.inr hx))
    have hba:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=Or.inl (by simp [R1,hfS])
    rcases fRb hR1_2 hba hb hl hmW2 with hl'|⟨k1,d',x,y,S2',hk1,hx,hy',hb2,hl2'⟩
    . have hb1:Bi R1 d (a^^^m) (a'^^^m) S2 S3:= by
       obtain ⟨hab,U,e1,e2,_⟩:=hb
       exact ⟨hab,U,e1,e2,hR1_2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
      have hsF:=hs.frz
      obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
      have h2:=hN (t0+1) rfl
      obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nCs X (k:=k+2) hsF hm (by omega) (fLn v).symm (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) h2
      have hm1:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (hb1.live hl'),(hu.min hl2 hm.2).2⟩
      obtain ⟨y1,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
      have hf1:=(hF1 _).symm.trans hf1
      beta_reduce at hf1
      rw [Bool.cond_eq_ite] at hf1
      split_ifs at hf1 with hf2
      obtain ⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1
      obtain ⟨z2,r2,hf3,hst2,hmem2⟩:=nCs X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' (hb1.live hl') hy1) hu' (hb1.live hl') hwa' (by omega) hf1
      have hm2:Min R1 m T (k0+1) t0 S2:=⟨hb1.live hl',(hu'.min (hb1.live hl') hm1.2).2⟩
      obtain ⟨y2,hF3,hy2⟩:=tsS X hst2 hm2 (by omega)
      have hf3:=(hF3 _).symm.trans hf3
      beta_reduce at hf3
      obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb1 hl' hy2) hb1 hl' (λ h xs hp a c ha hc hax hcy hxs=>by
       subst hxs
       exact Or.inl (pQf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst2.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
      have hcod3:CP R1 0 r:= by
       refine ⟨λ w hw=>?_,λ w hw hw2=>?_,λ h=>absurd rfl h⟩
       . rcases hmem w hw with ⟨_,e0⟩|hw2'
         . exact Or.inl e0
         . rcases hmem2 w hw2' with rfl|hw1
           . exact Or.inl rfl
           . rcases hmem1 w hw1 with rfl|hwF
             . exact Or.inl rfl
             . exact Or.inr (Or.inr (hcodF w hwF).1)
       . rcases hmem w hw with ⟨_,e0⟩|hw2'
         . omega
         . rcases hmem2 w hw2' with rfl|hw1
           . simp [notW] at hw2
           . rcases hmem1 w hw1 with rfl|hwF
             . simp [notW] at hw2
             . exact absurd hw2 (hcodF w hwF).2
      have hns3:=(hb1.min hl' hm2.2).2
      exact hF hR1 _ _ _ _ _ hf hst hcod3 k0 (by simpa using hk) (l2rP hl' hns3) hns3
    . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
      have hyS:y∈S:= by by_contra h';simp [R1,h'] at hy'
      obtain ⟨S1',hb1',hl1'⟩:=cUB hu' hfS1 (λ e=>hfS' (e▸hxS)) (λ e=>hfS' (e▸hyS)) hb2 hl2'
      obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (λ e=>hfS (e▸hxS)) (λ e=>hfS (e▸hyS)) hb1' hl1'
      exact hnoBi (k1+2) d' x y S' (by omega) hbC hlC
theorem ls0:∀(fuel:ℕ) {R:ℕ -> ℕ} {last:ℕ},RR R -> ∀(k t z:ℕ) (v:List W) (S:Finset ℕ),
 look l m g fuel k t z v=false -> StOk P T l k t z v S -> CP R last v →
 ∀k'≤k,RP R m T last k' t S -> NSh m T k' t (C m (S:Set ℕ)) -> False:= by
 intro fuel
 induction fuel with
 | zero=>intro R last _ k t z v S h;simp [look] at h
 | succ fuel ih =>
  intro R last hR k t z v S h hs hcod k' hk hpor hns
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,pos_eq] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:= by
    by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hm:Min R m T k' t S:=⟨hpor.live,hns⟩
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hm hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   exact mvs X hR (λ hR'=>ih hR') hs hcod hlen hy k' hk hpor hns hyk
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound {R:ℕ -> ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0) -> Al R d a b) (hRne2:∀x,R x≠2) {K:ℕ} {f:ℕ -> ℕ -> ℕ -> List W -> Bool}
 (hF:∀(k t z:ℕ) (v:List W) (S:Finset ℕ),f k t z v=false -> StOk P T l k t z v S -> (∀w∈v,w.r=R w.s) →
  ∀k'≤k,LGt R (max0 v) m T k' t S -> NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))) -> False)
 {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hcod:∀w∈v,w.r=R w.s) (hlen:2≤v.length)
 {k':ℕ} (hk:k'≤k) (hl:LGt R (max0 v) m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))))
 (hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T k' t S))
 (h2:mv (look l m g K) l m g k t z v y=false)
 (h1:∀(k0:ℕ) (d:Bool) (a b:ℕ) (S1:Finset ℕ),k'=k0+1 -> R a≠0 -> R b≠0 -> max0 v < op d a b →
  Bi Z0 d a b S S1 -> Live Z0 m T k0 t S1 →
  ∃z' r,f (k-1) t z' r=false∧StOk P T l (k-1) t z' r S1∧∀w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:= by
 have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (C_mono Set.subset_union_right)⟩
 rcases fGt hR hR2 hl hmW with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 . exact mvs X hR (λ hR'=>ls0 X K hR') hs ⟨λ w hw=>Or.inr (Or.inr (hcod w hw)),λ w hw h2=>absurd ((hcod w hw).symm.trans h2) (hRne2 w.s),λ h=>absurd rfl h⟩ hlen h2 k' hk (l2rP hlR hmin.2) hmin.2 (hy.imp id λ ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 . obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   obtain ⟨z',r,hf,hst,hmem⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have hfr:R (op d a b)=0:= by
    by_contra hne
    refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_)
    have hx':=hb.sub.2.2 hx
    simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl|hx'
    . exact Or.inl (Or.inl hne)
    . exact Or.inl (Or.inr hx')
   have hmaxr:max0 r≤op d a b:=max0_le λ w hw hr0=>by
    rcases hmem w hw with ⟨e1,_⟩|hwv
    . omega
    . have hle:w.s≤max0 v:=max0_mem_le hwv hr0
      omega
   refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) (hl1.mono hmaxr) ?_
   . intro w hw
     rcases hmem w hw with ⟨e1,e2⟩|h
     . rw [e1,e2,hfr]
     . exact hcod w h
   . intro q u hu' hq hqt hs'
     refine hmW (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
     rintro x ((hx|hx)|hx)
     . exact Or.inr (Or.inl (Or.inl hx))
     . have hx':=hb.sub.2.2 hx
       simp only [Finset.mem_insert] at hx'
       rcases hx' with rfl|hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
theorem l1s {R:ℕ -> ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0) -> Al R d a b) (hRne2:∀x,R x≠2) {K:ℕ}:∀(fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
 lk1 l m g K fuel k t z v=false -> StOk P T l k t z v S -> (∀w∈v,w.r=R w.s) →
  ∀k'≤k,LGt R (max0 v) m T k' t S -> NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))) -> False:= by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp [lk1] at h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>Bool.rec (motive:=λ _=>Bool) (mv (look l m g K) l m g k t z v y) true
   (nodeO (max0 v) (lk1 l m g K fuel (k-1) t) (pos t) l m g (k-t-y) v.length z v pairsS))) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,pos_eq] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:= by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (C_mono Set.subset_union_right)⟩
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   obtain ⟨hy1,hy2⟩:=or_false' X hy
   refine one_sound X hR hR2 hRne2 ih hs hcod hlen hk hl hmW hyk hy2 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_
   subst hk'
   obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   have hcard:=hs.rep.card
   exact nOb X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hyk) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har:wa.r≠0:= by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:= by rw [hcod wc hwc,hcy];exact hb'
    exact pAny hp (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr) (λ e=>hb.1 (by rw [← hax,← hcy];exact congrArg L_meta_90583.X.s e))) hy1
end sound
noncomputable section
end
noncomputable section
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0) -> Al R d a b) (hRne2:∀x,R x≠2) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ×ℕ)}
 (hM:mFl M=true) (h:∀p∈M,topC l m g K p.1 p.2 k t z v=false) (hs:StOk P T l k t z v S) (hcod:∀w∈v,w.r=R w.s)
 (hmax0:max0 v=0)
 {k':ℕ} (hk:k'≤k) (hl:Live Z0 m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:= by
 simp only [mFl,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.any_eq_true] at hM
 obtain ⟨hM1,p0,hp0,hp1⟩:=hM
 have un:∀p∈M,2≤v.length∧tst (pos' t) l (k+1-t) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
  (node (lk1 l m g K K (k-1) t) (pos' t) l m g (k-t-y) v.length z v (λ h xs=>pairsC p.1 h (fs xs))))=false:= by
  intro p hp
  have h:=h p hp
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (node (lk1 l m g K K (k-1) t) (pos t) l m g (k-t-y) v.length z v (λ h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,pos_eq] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   refine ⟨?_,h⟩
   by_contra hc
   rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,hmW.mono (C_mono Set.subset_union_right)⟩
 obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
 have un2:=λ p hp=>(hFy _).symm.trans (un p hp).2
 have hlgt:LGt R (max0 v) m T k' t S:= by rw [hmax0];exact hl.toGt0 hmin.2
 refine one_sound X hR hR2 hRne2 (K:=K) (f:=lk1 l m g K K) (l1s X hR hR2 hRne2 (K:=K) K) hs hcod (un p0 hp0).1 hk hlgt hmW hyk ?_ ?_
 . have:=(or_false' X (un2 p0 hp0)).2
   rw [bR,hp1,cond_true] at this;exact this
 . intro k0 d a b S1 hk' ha hb' _ hbi hl1
   subst hk'
   obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   have hcard:=hs.rep.card
   obtain ⟨p,hpM,hpb⟩:=hM1 ((a+b) % MM) (Nat.mod_lt _ (by decide))
   rw [← hb_mod] at hpb
   exact nB X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1 hyk) hbi hl1 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har:wa.r≠0:= by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:= by rw [hcod wc hwc,hcy];exact hb'
    have hpw:=pairsC_false hp
    have:Std.Symm (λ u w:L_meta_90583.X=>hb p.1 (u.s+w.s)=true -> (h u w=false∨h w u=false)) :=
     ⟨λ u w h e=>(h (by rw [Nat.add_comm];exact e)).symm⟩
    exact (hpw.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true -> (h u w=false∨h w u=false)) λ h e=>Or.inl (h e)).forall
     (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr)
     (λ e=>hbi.1 (by rw [← hax,← hcy];exact congrArg L_meta_90583.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw [hax,hcy];exact hpb)) (or_false' X (un2 p hpM)).1
end sound
lemma rMS {Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hp:pOk Z Q=true) (hL:L≤15) (hk:k < L)
 (hI:∀e∈Q,∀q u,u≤t -> q < e.2+u -> ¬ Stp (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ)⊆WZ [] Z)
 (hl:Live Z0 (mz Z) (tz Z) k t S)
 (lower:NSh (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))
 (M:List (ℕ×ℕ)) (hMf:mFl M=true)
 (hchk:∀p∈M,chk [] Q Z (L-1) t p.1 p.2=false):False:= by
 classical
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb:∀{x y:ℕ},Nat.beq x y=false -> x≠y:=λ h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀e∈([]:List (ℕ×ℕ)),e∈six:= by simp
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,lower.mono (C_mono hSW)⟩
 have hbd:∀x∈S,x&&&mz Z=x:= by
  intro x hx
  obtain ⟨w,_,rfl⟩:=hSW hx
  rw [Nat.and_assoc,Nat.and_self]
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hproj:∀e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:= by
  intro e he
  obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
  exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀e∈Q,∀q u,u≤t -> q < e.2+u →
  ¬ Stp (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S)):= by
  intro e he q u hu hq hs
  have h3:=(hproj e he).1
  rw [tz_sub h3] at hs
  exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 have hpw:pwr [] Z=0∨pwr [] Z∈S:=Or.inl rfl
 obtain ⟨a1,a2,a3⟩:=aSp (lz Z) (PZ Q) (mz Z) (rawL [])
 set v:=(avl (lz Z) (PZ Q) (mz Z) (rawL [])).filter (λ w=>decide (w.s∈S)) with hv
 have hsub:v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL [])):=List.filter_sublist
 have hnd:(v.map W.s).Nodup:= by
  rw [List.Nodup,List.pairwise_map]
  exact (a1.sublist hsub).imp λ h=>Nat.ne_of_gt h
 have hrep:Rep v S:= by
  refine ⟨hnd,Finset.ext λ x=>?_⟩
  rw [List.mem_toFinset,List.mem_map]
  constructor
  . rintro ⟨w,hw,rfl⟩
    rw [hv,List.mem_filter] at hw;simpa using hw.2
  . intro hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e▸hx)) (λ e=>h1 (e▸hx))
    exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok:∀w∈v,WOk (PZ Q) w:= by
  intro w hw
  obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _ _
 have hcod:∀w∈v,w.r=RZ [] Z w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
  have:x&&&mz Z∈WZ [] Z:=⟨x,hx,rfl⟩
  change 3=RZ [] Z (x&&&mz Z)
  rw [RZ,if_pos this]
 have hgood:∀w∈v,Good (lz Z) w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wGd (rLs hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:= by simp [PZ]
 have hPget:∀j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L-1)).1∧Q.getD j (0,L-1)∈Q:= by
  intro j hj
  rw [hPlen] at hj
  simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ _=>16)) (tz Z):= by
  refine ⟨λ i hi=>lz_lg Z i hi,λ j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj
    have h3:=hproj _ e2
    rw [e1,tz_sub h3.1];exact h3
  . rw [pL_pk,List.length_map,hPlen]
    refine pCg λ j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L-1) t (λ j=>L-1-t-(Q.getD j (0,L-1-t)).2) S:= by
  intro j hj q u hu hq
  obtain ⟨e1,e2⟩:=hPget j hj
  have memj:j < Q.length:= by simpa [PZ] using hj
  have eqj:Q.getD j (0,L-1-t)=Q.getD j (0,L-1):= by
   simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
  change q+(L-1-t-(Q.getD j (0,L-1-t)).2)+t < L-1+u at hq
  rw [eqj] at hq
  rw [e1]
  exact hno _ e2 q u hu (by omega)
 have hle:=cLe X hrep hwok hcl hm (by omega)
 have hst:StOk (PZ Q) (tz Z) (lz Z) (L-1) t (pL (Q.map λ e=>16+(L-1-t-e.2))-sumc v) v S:= by
  have hspok:∀w∈v,SpOk (lz Z) w:=λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact kWs _ _ _
  refine ⟨hrep,hwok,hgood,hspok,_,λ j _=>by omega,hcl,?_⟩
  rw [sEq hwok,pk16,pSb]
  intro j hj;have:=hle j hj;omega
 have hcov:∀i,(lz Z).testBit i=true -> (0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:= by
  intro i hli
  right
  rw [cvB]
  obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
  obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
  exact ⟨w',hw',by rw [spB,hli,pos_eq,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble:Nat.ble v.length (Nat.sub (Nat.succ (L-1)) t)=true:=Nat.ble_eq_true_of_le (by
  change v.length≤L-1+1-t;omega)
 have hhas:hasP (pwr [] Z) v=true:=hPk (hpw.imp id λ h=>hrep.mem.1 h)
 have all:∀p∈M,topC (lz Z) (mz Z) (pL (Q.map λ _=>16)) (L-1) p.1 p.2 (L-1) t (pL (Q.map λ e=>16+(L-1-t-e.2))-sumc v) v=false:= by
  intro p hpM
  have h2:=hchk p hpM
  simp only [chk,frc_eq,st_eq] at h2
  have h3:=aSf (by simp) h2 v hsub hcov
  simp only [stV,bR,hhas,hble,Bool.cond_true] at h3
  exact chS X (f:=λ z r=>topC (lz Z) (mz Z) _ (L-1) p.1 p.2 (L-1) t z r) (λ h=>rfl) hst hm (by omega) h3
 have hmax0:max0 v=0:=max0_zero λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);simp [mkW,mkWC]
 refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) (λ x=>by simp only [RZ];split_ifs<;>omega) hMf all hst hcod hmax0 (by omega) hl ?_
 intro q u hu hq hqt hs
 rw [RZ_set] at hs
 refine lower q u hu hq hqt (hs.widen ?_)
 rintro x ((hx|hx)|hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
lemma rMin {Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hp:pOk Z Q=true) (hL:L≤15) (hk:k < L)
 (hI:∀e∈Q,∀q u,u≤t -> q < e.2+u -> ¬ Stp (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ)⊆WZ [] Z)
 (hl:Live Z0 (mz Z) (tz Z) k t S)
 (lower:∀j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
 (M:List (ℕ×ℕ)) (hMf:mFl M=true)
 (hchk:∀p∈M,chk [] Q Z (L-1) t p.1 p.2=false):False :=
 rMS hp hL hk hI hSW hl (NSh.of_sol lower) M hMf hchk
end BS
lemma Stp.sCt {m T q u S} (h:Stp m T q u S):u≤q:= by
 induction h<;>omega
def HG (t:ℕ) (g:ℕ×ℕ):Prop :=
 ∀q u,u≤t -> q < g.2+u -> ¬ Stp (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))
lemma gFF {z h t:ℕ} (floor:Imp [] z h) (h0:tz z≠0) (h1:tz z≠mz z)
 (no:∀S:Finset ℕ,(S:Set ℕ)⊆WZ [] z -> Live Z0 (mz z) (tz z) h t S -> False) :
 HG t (gR t (z,h)):= by
 intro q u hu hq steps
 change q < h+1-t+u at hq
 change Stp (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
 have huq:=steps.sCt
 by_cases cap:t≤h+1
 . obtain ⟨k,v,S,hk,hv,count,hS,hl⟩:=steps.lCt
   have hlow:h≤k:= by
    by_contra short
    exact floor k (by omega) (hl.sol.mono le_rfl hS)
   have ek:k=h:= by omega
   have ev:v=t:= by omega
   subst k v
   have hm:Min Z0 (mz z) (tz z) h t S :=
    ⟨hl,(NSh.of_sol λ j hj=>floor j hj).mono (by rintro x (hx|hx);exact hS hx;exact Or.inr hx)⟩
   have hbd:∀x∈S,x&&&mz z=x:= by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩|c
    . rw [Nat.and_assoc,Nat.and_self]
    . simp at c;rcases c with rfl|rfl<;>simp
   obtain ⟨ha,hb⟩:=hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
   apply no S _ hl
   intro x hx
   rcases hS hx with h|c
   . exact h
   . simp at c;rcases c with rfl|rfl
     . exact absurd hx ha
     . exact absurd hx hb
 . omega
lemma checkedGrade {t:ℕ} {before:List (ℕ×ℕ)} {e:ℕ×ℕ}
 (floor:Imp [] e.1 e.2)
 (prior:∀x∈before,HG t (gR t x))
 (tested:gTs t before e=true):HG t (gR t e):= by
 rcases e with ⟨z,h⟩
 let Q:=pr (before.map (gR t)) z
 change pOk z Q&&decide (h+1≤15)&&(decide (h < t)||!BS.chk [] Q z h t FF 1)=true at tested
 simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at tested
 obtain ⟨⟨hp,hlim⟩,branch⟩:=tested
 have pn:=hp
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
 obtain ⟨⟨p0,p1⟩,_⟩:=pn
 have nb:∀{x y:ℕ},Nat.beq x y=false -> x≠y:=λ h e=>by rw [e,Nat.beq_refl] at h;simp at h
 apply gFF floor (nb p0) (nb p1)
 intro S sw hl
 have hm:Min Z0 (mz z) (tz z) h t S :=
  ⟨hl,(NSh.of_sol λ j hj=>floor j hj).mono (C_mono sw)⟩
 rcases branch with lt|chk
 . have:=hm.size.2;omega
 . refine BS.rMin (Q:=Q) (L:=h+1) hp hlim (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=List.mem_map.1 (List.mem_of_mem_filter hx)
     exact prior y hy
   . intro p hp
     simp only [List.mem_singleton] at hp
     subst p
     simpa using chk
lemma aG {t:ℕ} {before group:List (ℕ×ℕ)}
 (lower:∀e∈group,Imp [] e.1 e.2)
 (prior:∀e∈before,HG t (gR t e))
 (checks:group.all (gTs t before)=true) :
 ∀e∈group,HG t (gR t e) :=
 λ e he=>checkedGrade (lower e he) prior (List.all_eq_true.1 checks e he)
lemma jG {t:ℕ} {a b:List (ℕ×ℕ)}
 (h1:∀e∈a,HG t (gR t e))
 (h2:∀e∈b,HG t (gR t e)) :
 ∀e∈a ++ b,HG t (gR t e) :=
 λ e he=>(List.mem_append.1 he).elim (h1 e) (h2 e)
lemma gradeStep {z b t:ℕ} (ht:1≤t) (h0:tz z≠0) (h1:tz z≠mz z)
 (hb:HG t (z,b)) (hprev:HG (t-1) (z,b+1))
 (no:∀S:Finset ℕ,(S:Set ℕ)⊆WZ [] z -> Live Z0 (mz z) (tz z) (b+t) t S -> False) :
 HG t (z,b+1):= by
 intro q u hu hq steps
 change q < b+1+u at hq
 change Stp (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
 by_cases hu':u≤t-1
 . exact hprev q u hu' hq steps
 . have eu:u=t:= by omega
   subst u
   by_cases hqb:q < b+t
   . exact hb q t le_rfl hqb steps
   . have eq:q=b+t:= by omega
     subst q
     obtain ⟨k,v,S,hk,hv,hc,hS,hl⟩:=steps.lCt
     by_cases hv':v≤t-1
     . exact hprev k v hv' (by omega) (hl.steps.widen hS)
     . have ev:v=t:= by omega
       subst v
       by_cases hkb:k < b+t
       . exact hb k t le_rfl hkb (hl.steps.widen hS)
       . have ek:k=b+t:= by omega
         subst k
         have hns:NSh (mz z) (tz z) (b+t) t (C (mz z) (WZ [] z)):= by
          intro q' u' hu1 hq1 hqt hs'
          by_cases hlt:u'≤t-1
          . exact hprev q' u' hlt (by omega) hs'
          . have:u'=t:= by omega
            subst u'
            exact hb q' t le_rfl hq1 hs'
         have hm:Min Z0 (mz z) (tz z) (b+t) t S :=
          ⟨hl,hns.mono (by rintro x (hx|hx);exact hS hx;exact Or.inr hx)⟩
         have hbd:∀x∈S,x&&&mz z=x:= by
          intro x hx
          rcases hS hx with ⟨w,_,rfl⟩|c
          . rw [Nat.and_assoc,Nat.and_self]
          . simp at c;rcases c with rfl|rfl<;>simp
         obtain ⟨ha,hb0⟩:=hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
         refine no S (λ x hx=>?_) hl
         rcases hS hx with h|c
         . exact h
         . simp at c;rcases c with rfl|rfl
           . exact absurd hx ha
           . exact absurd hx hb0
lemma checkedGradeUp {t:ℕ} {cur:List (ℕ×ℕ)} {e:ℕ×ℕ} (ht:1≤t)
 (hb:HG t e) (hprev:HG (t-1) (e.1,e.2+1))
 (hcur:∀x∈cur,HG t x)
 (tested:gUT t cur e=true):HG t (e.1,e.2+1):= by
 rcases e with ⟨z,b⟩
 let Q:=pr cur z
 change pOk z Q&&decide (b+t+1≤15)&&!BS.chk [] Q z (b+t) t FF 1=true at tested
 simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at tested
 obtain ⟨⟨hp,hlim⟩,chk⟩:=tested
 have pn:=hp
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
 obtain ⟨⟨p0,p1⟩,_⟩:=pn
 have nb:∀{x y:ℕ},Nat.beq x y=false -> x≠y:=λ h e=>by rw [e,Nat.beq_refl] at h;simp at h
 apply gradeStep ht (nb p0) (nb p1) hb hprev
 intro S sw hl
 have hns:NSh (mz z) (tz z) (b+t) t (C (mz z) (WZ [] z)):= by
  intro q' u' hu1 hq1 hqt hs'
  by_cases hlt:u'≤t-1
  . exact hprev q' u' hlt (by omega) hs'
  . have:u'=t:= by omega
    subst u'
    exact hb q' t le_rfl hq1 hs'
 refine BS.rMS (Q:=Q) (L:=b+t+1) hp hlim (by omega) ?_ sw hl hns [(FF,1)] ffull ?_
 . intro x hx
   exact hcur x (List.mem_of_mem_filter hx)
 . intro p hp
   simp only [List.mem_singleton] at hp
   subst p
   simpa using chk
lemma aGU {t:ℕ} {cur group:List (ℕ×ℕ)} (ht:1≤t)
 (hb:∀e∈group,HG t e)
 (hprev:∀e∈group,HG (t-1) (e.1,e.2+1))
 (hcur:∀x∈cur,HG t x)
 (checks:group.all (gUT t cur)=true) :
 ∀e∈group.map (λ x=>(x.1,x.2+1)),HG t e:= by
 intro e he
 obtain ⟨x,hx,rfl⟩:=List.mem_map.1 he
 exact checkedGradeUp ht (hb x hx) (hprev x hx) hcur (List.all_eq_true.1 checks x hx)
lemma jGR {t:ℕ} {a b:List (ℕ×ℕ)}
 (h1:∀e∈a,HG t e) (h2:∀e∈b,HG t e) :
 ∀e∈a ++ b,HG t e :=
 λ e he=>(List.mem_append.1 he).elim (h1 e) (h2 e)
lemma sG {t:ℕ} {sub sup:List (ℕ×ℕ)}
 (hsup:∀e∈sup,HG t e)
 (hsub:sub.all (λ e=>sup.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true) :
 ∀e∈sub,HG t e:= by
 intro e he
 have h1:=List.all_eq_true.1 hsub e he
 rw [List.any_eq_true] at h1
 obtain ⟨x,hx,h2⟩:=h1
 simp only [Bool.and_eq_true] at h2
 have e1:x.1=e.1:=Nat.eq_of_beq_eq_true h2.1
 have e2:x.2=e.2:=Nat.eq_of_beq_eq_true h2.2
 have:x=e:=Prod.ext e1 e2
 exact this▸hsup x hx
lemma sGU {t:ℕ} {sub sup:List (ℕ×ℕ)}
 (hsup:∀e∈sup,HG t e)
 (hsub:sub.all (λ e=>sup.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true) :
 ∀e∈sub,HG t (e.1,e.2+1):= by
 intro e he
 have h1:=List.all_eq_true.1 hsub e he
 rw [List.any_eq_true] at h1
 obtain ⟨x,hx,h2⟩:=h1
 simp only [Bool.and_eq_true] at h2
 have e1:x.1=e.1:=Nat.eq_of_beq_eq_true h2.1
 have e2:e.2+1≤x.2:=Nat.le_of_ble_eq_true h2.2
 intro q u hu hq st
 exact hsup x hx q u hu (by change q < x.2+u;change q < e.2+1+u at hq;omega) (by rwa [e1])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp13_bs (h12:Imp [] 0 12)
 (h0:∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0 -> Live Z0 (mz 0) (tz 0) 12 0 S -> False)
 (h1:∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0 -> Live Z0 (mz 0) (tz 0) 12 1 S -> False)
 (h2:∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0 -> Live Z0 (mz 0) (tz 0) 12 2 S -> False)
 (h3:∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0 -> Live Z0 (mz 0) (tz 0) 12 3 S -> False)
 (hhi:∀{t:ℕ},4≤t -> t < 13 -> ∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0 -> Live Z0 (mz 0) (tz 0) 12 t S -> False) :
 Imp [] 0 13:= by
 intro q hq hsol
 by_cases hq12:q < 12
 . exact h12 q hq12 hsol
 . have hqeq:q=12:= by omega
   subst hqeq
   obtain ⟨k,hk,t,S,hS,hl⟩:=hsol.live
   by_cases hk12:k < 12
   . exact h12 k hk12 (hl.sol.mono le_rfl hS)
   . have hkeq:k=12:= by omega
     subst hkeq
     have hT:tz 0&&&mz 0=tz 0:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
     have h0ne:tz 0≠0:= by decide +kernel
     have h1ne:tz 0≠mz 0:= by decide +kernel
     have hCS:C (mz 0) (S:Set ℕ)⊆C (mz 0) (WZ [] 0):= by
      rintro x (hx|hx)
      . exact hS hx
      . exact Or.inr hx
     have hm:Min Z0 (mz 0) (tz 0) 12 t S:=⟨hl,(NSh.of_sol h12).mono hCS⟩
     have hbd:∀x∈S,x&&&mz 0=x:= by
      intro x hx
      rcases hS hx with ⟨w,_,rfl⟩|h
      . rw [Nat.and_assoc,Nat.and_self]
      . simp at h;rcases h with rfl|rfl<;>simp
     obtain ⟨hz0,hz1⟩:=hm.proper hT h0ne h1ne hbd
     have hSW:(S:Set ℕ)⊆WZ [] 0:= by
      intro x hx
      rcases hS hx with h|h
      . exact h
      . simp at h;rcases h with rfl|rfl
        . exact absurd hx hz0
        . exact absurd hx hz1
     have ht13:t < 13:= by have:=hm.size.2;omega
     match t with
     | 0=>exact h0 hSW hl
     | 1=>exact h1 hSW hl
     | 2=>exact h2 hSW hl
     | 3=>exact h3 hSW hl
     | t+4=>exact hhi (by omega) ht13 hSW hl
lemma eqW_eq {u w:W} (h:eqW u w=true):u=w:= by
 rcases u with ⟨s1,a1,b1,c1,r1,p1,q1,x1,y1⟩;rcases w with ⟨s2,a2,b2,c2,r2,p2,q2,x2,y2⟩
 unfold eqW at h;simp only [bR] at h
 cases h1:Nat.beq s1 s2;· rw [h1] at h;simp at h
 cases h2:Nat.beq a1 a2;· rw [h1,h2] at h;simp at h
 cases h3:Nat.beq b1 b2;· rw [h1,h2,h3] at h;simp at h
 cases h4:Nat.beq c1 c2;· rw [h1,h2,h3,h4] at h;simp at h
 cases h5:Nat.beq r1 r2;· rw [h1,h2,h3,h4,h5] at h;simp at h
 cases h6:Nat.beq p1 p2;· rw [h1,h2,h3,h4,h5,h6] at h;simp at h
 cases h7:Nat.beq q1 q2;· rw [h1,h2,h3,h4,h5,h6,h7] at h;simp at h
 cases h8:Nat.beq x1 x2;· rw [h1,h2,h3,h4,h5,h6,h7,h8] at h;simp at h
 rw [h1,h2,h3,h4,h5,h6,h7,h8] at h;simp only [Bool.cond_true] at h
 rw [Nat.eq_of_beq_eq_true h1,Nat.eq_of_beq_eq_true h2,Nat.eq_of_beq_eq_true h3,Nat.eq_of_beq_eq_true h4,
  Nat.eq_of_beq_eq_true h5,Nat.eq_of_beq_eq_true h6,Nat.eq_of_beq_eq_true h7,Nat.eq_of_beq_eq_true h8,Nat.eq_of_beq_eq_true h]
lemma eqL_eq:∀{v V:List W},eqL v V=true -> v=V:= by
 intro v;induction v with
 | nil=>intro V h;cases V;rfl;simp [eqL] at h
 | cons u r ih =>
  intro V h;cases V with
  | nil=>simp [eqL] at h
  | cons w t =>
   change Bool.rec (motive:=λ _=>Bool) false (eqL r t) (eqW u w)=true at h
   cases hw:eqW u w;· rw [hw] at h;simp at h
   rw [hw] at h;dsimp only at h;rw [eqW_eq hw,ih h]
lemma cAe {F:Rn} {K T Z:ℕ} {V:List W} (h:F K T Z V=false):cA F K T Z V=F:= by
 funext k t z v;unfold cA
 cases hz:Nat.beq z Z;· rfl
 cases hk:Nat.beq k K;· rfl
 cases ht:Nat.beq t T;· rfl
 cases hv:eqL v V;· rfl
 rw [Nat.eq_of_beq_eq_true hz,Nat.eq_of_beq_eq_true hk,Nat.eq_of_beq_eq_true ht,eqL_eq hv];exact h.symm
lemma rCs (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ) :
 rC0 (look (lz Z) (mz Z) (pL (Q.map λ _=>16)) K)
  (lk1 (lz Z) (mz Z) (pL (Q.map λ _=>16)) K K) E Q Z K t H ph =
  chk E Q Z K t H ph:= by
 unfold rC0 chk
 simp only [frc_eq,st_eq]<;>rfl
namespace BS
lemma rCs (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ) :
 rC0 (look (lz Z) (mz Z) (pL (Q.map λ _=>16)) K)
  (lk1 (lz Z) (mz Z) (pL (Q.map λ _=>16)) K K) E Q Z K t H ph =
  chk E Q Z K t H ph:= by
 unfold rC0 chk
 simp only [frc_eq,st_eq]<;>rfl
end BS
lemma s1c0:∀e∈cut0,HG 1 (gR 1 e):= by simp [cut0]
lemma s1f1p0:∀e∈f1p0,HG 1 (gR 1 e):=aG f1p0Bd s1c0 s1f1p0Ts
lemma s1f1p1:∀e∈f1p1,HG 1 (gR 1 e):=aG f1p1Bd s1c0 s1f1p1Ts
lemma s1c1:∀e∈cut1,HG 1 (gR 1 e):=jG (jG s1f1p0 (s1f1p1)) s1c0
lemma s1f2p0:∀e∈f2p0,HG 1 (gR 1 e):=aG f2p0Bd s1c1 s1f2p0Ts
lemma s1f2p1:∀e∈f2p1,HG 1 (gR 1 e):=aG f2p1Bd s1c1 s1f2p1Ts
lemma s1f2p2:∀e∈f2p2,HG 1 (gR 1 e):=aG f2p2Bd s1c1 s1f2p2Ts
lemma s1f2p3:∀e∈f2p3,HG 1 (gR 1 e):=aG f2p3Bd s1c1 s1f2p3Ts
lemma s1c2:∀e∈cut2,HG 1 (gR 1 e):=jG (jG s1f2p0 (jG s1f2p1 (jG s1f2p2 (s1f2p3)))) s1c1
lemma s1f3p0:∀e∈f3p0,HG 1 (gR 1 e):=aG f3p0Bd s1c2 s1f3p0Ts
lemma s1f3p1:∀e∈f3p1,HG 1 (gR 1 e):=aG f3p1Bd s1c2 s1f3p1Ts
lemma s1c3:∀e∈cut3,HG 1 (gR 1 e):=jG (jG s1f3p0 (s1f3p1)) s1c2
lemma baseGrd1:∀e∈baseTab1,HG 1 e:= by
 intro e he
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
 exact s1c3 v hv
lemma theGrades1:∀e∈tb1,HG 1 e:= by
 intro e he
 simp only [tb1,pr] at he
 exact baseGrd1 e (List.mem_of_mem_filter he)
lemma s2c0:∀e∈cut0,HG 2 (gR 2 e):= by simp [cut0]
lemma s2f1p0:∀e∈f1p0,HG 2 (gR 2 e):=aG f1p0Bd s2c0 s2f1p0Ts
lemma s2f1p1:∀e∈f1p1,HG 2 (gR 2 e):=aG f1p1Bd s2c0 s2f1p1Ts
lemma s2c1:∀e∈cut1,HG 2 (gR 2 e):=jG (jG s2f1p0 (s2f1p1)) s2c0
lemma s2f2p0:∀e∈f2p0,HG 2 (gR 2 e):=aG f2p0Bd s2c1 s2f2p0Ts
lemma s2f2p1:∀e∈f2p1,HG 2 (gR 2 e):=aG f2p1Bd s2c1 s2f2p1Ts
lemma s2f2p2:∀e∈f2p2,HG 2 (gR 2 e):=aG f2p2Bd s2c1 s2f2p2Ts
lemma s2f2p3:∀e∈f2p3,HG 2 (gR 2 e):=aG f2p3Bd s2c1 s2f2p3Ts
lemma s2c2:∀e∈cut2,HG 2 (gR 2 e):=jG (jG s2f2p0 (jG s2f2p1 (jG s2f2p2 (s2f2p3)))) s2c1
lemma s2f3p0:∀e∈f3p0,HG 2 (gR 2 e):=aG f3p0Bd s2c2 s2f3p0Ts
lemma s2f3p1:∀e∈f3p1,HG 2 (gR 2 e):=aG f3p1Bd s2c2 s2f3p1Ts
lemma s2c3:∀e∈cut3,HG 2 (gR 2 e):=jG (jG s2f3p0 (s2f3p1)) s2c2
lemma baseGrd2:∀e∈baseTab2,HG 2 e:= by
 intro e he
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
 exact s2c3 v hv
lemma u213p0Grade:∀e∈u213p0.map (λ x=>(x.1,x.2+1)),HG 2 e :=
 aGU (by decide) (sG baseGrd2 u213p0IB) (sGU baseGrd1 u213p0IP) baseGrd2 u213p0Ts
lemma u213AllGrade:∀e∈u213All,HG 2 e:=u213p0Grade
lemma g2_1d3:∀e∈tab2s1d3,HG 2 e :=
 jGR u213AllGrade (λ e he=>baseGrd2 e (List.mem_of_mem_filter he))
lemma u212p0Grade:∀e∈u212p0.map (λ x=>(x.1,x.2+1)),HG 2 e :=
 aGU (by decide) (sG g2_1d3 u212p0IB) (sGU baseGrd1 u212p0IP) g2_1d3 u212p0Ts
lemma u212AllGrade:∀e∈u212All,HG 2 e:=u212p0Grade
lemma g2_1d2:∀e∈tab2s1d2,HG 2 e :=
 jGR u212AllGrade (λ e he=>g2_1d3 e (List.mem_of_mem_filter he))
lemma u211p0Grade:∀e∈u211p0.map (λ x=>(x.1,x.2+1)),HG 2 e :=
 aGU (by decide) (sG g2_1d2 u211p0IB) (sGU baseGrd1 u211p0IP) g2_1d2 u211p0Ts
lemma u211AllGrade:∀e∈u211All,HG 2 e:=u211p0Grade
lemma g2_1d1:∀e∈tab2s1d1,HG 2 e :=
 jGR u211AllGrade (λ e he=>g2_1d2 e (List.mem_of_mem_filter he))
lemma u221p0Grade:∀e∈u221p0.map (λ x=>(x.1,x.2+1)),HG 2 e :=
 aGU (by decide) (sG g2_1d1 u221p0IB) (sGU baseGrd1 u221p0IP) g2_1d1 u221p0Ts
lemma u221AllGrade:∀e∈u221All,HG 2 e:=u221p0Grade
lemma g2_2d1:∀e∈tab2s2d1,HG 2 e :=
 jGR u221AllGrade (λ e he=>g2_1d1 e (List.mem_of_mem_filter he))
lemma theGrades2:∀e∈tb2,HG 2 e:= by
 intro e he
 simp only [tb2,pr] at he
 exact g2_2d1 e (List.mem_of_mem_filter he)
lemma s3c0:∀e∈cut0,HG 3 (gR 3 e):= by simp [cut0]
lemma s3f1p0:∀e∈f1p0,HG 3 (gR 3 e):=aG f1p0Bd s3c0 s3f1p0Ts
lemma s3f1p1:∀e∈f1p1,HG 3 (gR 3 e):=aG f1p1Bd s3c0 s3f1p1Ts
lemma s3c1:∀e∈cut1,HG 3 (gR 3 e):=jG (jG s3f1p0 (s3f1p1)) s3c0
lemma s3f2p0:∀e∈f2p0,HG 3 (gR 3 e):=aG f2p0Bd s3c1 s3f2p0Ts
lemma s3f2p1:∀e∈f2p1,HG 3 (gR 3 e):=aG f2p1Bd s3c1 s3f2p1Ts
lemma s3f2p2:∀e∈f2p2,HG 3 (gR 3 e):=aG f2p2Bd s3c1 s3f2p2Ts
lemma s3f2p3:∀e∈f2p3,HG 3 (gR 3 e):=aG f2p3Bd s3c1 s3f2p3Ts
lemma s3c2:∀e∈cut2,HG 3 (gR 3 e):=jG (jG s3f2p0 (jG s3f2p1 (jG s3f2p2 (s3f2p3)))) s3c1
lemma s3f3p0:∀e∈f3p0,HG 3 (gR 3 e):=aG f3p0Bd s3c2 s3f3p0Ts
lemma s3f3p1:∀e∈f3p1,HG 3 (gR 3 e):=aG f3p1Bd s3c2 s3f3p1Ts
lemma s3c3:∀e∈cut3,HG 3 (gR 3 e):=jG (jG s3f3p0 (s3f3p1)) s3c2
lemma baseGrd3:∀e∈baseTab3,HG 3 e:= by
 intro e he
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
 exact s3c3 v hv
lemma u313p0Grade:∀e∈u313p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG baseGrd3 u313p0IB) (sGU g2_2d1 u313p0IP) baseGrd3 u313p0Ts
lemma u313AllGrade:∀e∈u313All,HG 3 e:=u313p0Grade
lemma g3_1d3:∀e∈tab3s1d3,HG 3 e :=
 jGR u313AllGrade (λ e he=>baseGrd3 e (List.mem_of_mem_filter he))
lemma u312p0Grade:∀e∈u312p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_1d3 u312p0IB) (sGU g2_2d1 u312p0IP) g3_1d3 u312p0Ts
lemma u312AllGrade:∀e∈u312All,HG 3 e:=u312p0Grade
lemma g3_1d2:∀e∈tab3s1d2,HG 3 e :=
 jGR u312AllGrade (λ e he=>g3_1d3 e (List.mem_of_mem_filter he))
lemma u311p0Grade:∀e∈u311p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_1d2 u311p0IB) (sGU g2_2d1 u311p0IP) g3_1d2 u311p0Ts
lemma u311AllGrade:∀e∈u311All,HG 3 e:=u311p0Grade
lemma g3_1d1:∀e∈tab3s1d1,HG 3 e :=
 jGR u311AllGrade (λ e he=>g3_1d2 e (List.mem_of_mem_filter he))
lemma u323p0Grade:∀e∈u323p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_1d1 u323p0IB) (sGU g2_2d1 u323p0IP) g3_1d1 u323p0Ts
lemma u323AllGrade:∀e∈u323All,HG 3 e:=u323p0Grade
lemma g3_2d3:∀e∈tab3s2d3,HG 3 e :=
 jGR u323AllGrade (λ e he=>g3_1d1 e (List.mem_of_mem_filter he))
lemma u322p0Grade:∀e∈u322p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_2d3 u322p0IB) (sGU g2_2d1 u322p0IP) g3_2d3 u322p0Ts
lemma u322AllGrade:∀e∈u322All,HG 3 e:=u322p0Grade
lemma g3_2d2:∀e∈tab3s2d2,HG 3 e :=
 jGR u322AllGrade (λ e he=>g3_2d3 e (List.mem_of_mem_filter he))
lemma u321p0Grade:∀e∈u321p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_2d2 u321p0IB) (sGU g2_2d1 u321p0IP) g3_2d2 u321p0Ts
lemma u321AllGrade:∀e∈u321All,HG 3 e:=u321p0Grade
lemma g3_2d1:∀e∈tab3s2d1,HG 3 e :=
 jGR u321AllGrade (λ e he=>g3_2d2 e (List.mem_of_mem_filter he))
lemma u332p0Grade:∀e∈u332p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_2d1 u332p0IB) (sGU g2_2d1 u332p0IP) g3_2d1 u332p0Ts
lemma u332AllGrade:∀e∈u332All,HG 3 e:=u332p0Grade
lemma g3_3d2:∀e∈tab3s3d2,HG 3 e :=
 jGR u332AllGrade (λ e he=>g3_2d1 e (List.mem_of_mem_filter he))
lemma u331p0Grade:∀e∈u331p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_3d2 u331p0IB) (sGU g2_2d1 u331p0IP) g3_3d2 u331p0Ts
lemma u331AllGrade:∀e∈u331All,HG 3 e:=u331p0Grade
lemma g3_3d1:∀e∈tab3s3d1,HG 3 e :=
 jGR u331AllGrade (λ e he=>g3_3d2 e (List.mem_of_mem_filter he))
lemma theGrades3:∀e∈tb3,HG 3 e:= by
 intro e he
 simp only [tb3,pr] at he
 exact g3_3d1 e (List.mem_of_mem_filter he)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iroot12:Imp [] 0 12:=imp_run fl12All bn3 (by decide +kernel) (f0P0Ok)
lemma fl0chk:∀p∈fl0M,chk [] (pr cut3 0) 0 12 0 p.1 p.2=false:= by
 intro p hp
 simp only [fl0M,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 rcases hp with h|h|h|h|h
 . subst h;exact fl0p0
 . subst h;exact fl0p1
 . subst h;exact fl0p2
 . subst h;exact fl0p3
 . subst h;exact fl0p4
lemma fl0Inv {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 0 S):False :=
 iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=13) (Or.inl rfl) (by decide +kernel) (by decide)
  (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot12
  (Or.inr ⟨fl0M,fl0cov,fl0chk⟩)
lemma fl1chk:∀p∈fl1M,BS.chk [] tb1 0 12 1 p.1 p.2=false:= by
 intro p hp
 simp only [fl1M,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact fl1p0
lemma fl1Inv {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 1 S):False :=
 BS.rMin (Q:=tb1) (Z:=0) (L:=13) (by decide +kernel) (by decide) (by decide)
  theGrades1 sw hl iroot12 fl1M fl1cov fl1chk
lemma fl2chk:∀p∈fl2M,BS.chk [] tb2 0 12 2 p.1 p.2=false:= by
 intro p hp
 simp only [fl2M,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact fl2p0
lemma fl2Inv {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 2 S):False :=
 BS.rMin (Q:=tb2) (Z:=0) (L:=13) (by decide +kernel) (by decide) (by decide)
  theGrades2 sw hl iroot12 fl2M fl2cov fl2chk
lemma fl3chk:∀p∈fl3M,BS.chk [] tb3 0 12 3 p.1 p.2=false:= by
 intro p hp
 simp only [fl3M,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact fl3p0
lemma fl3Inv {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 3 S):False :=
 BS.rMin (Q:=tb3) (Z:=0) (L:=13) (by decide +kernel) (by decide) (by decide)
  theGrades3 sw hl iroot12 fl3M fl3cov fl3chk
lemma flHiOk:flHiAll.all (okS cut3 0 12)=true:=fHP0Ok
lemma flHiInv {t:ℕ} (ht4:4≤t) (ht13:t < 13) {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 t S):False:= by
 have hcov:mFl (selT flHiAll t)=true:= by
  have:=List.all_eq_true.1 flHiCov (t-4) (List.mem_range.2 (by omega))
  rwa [Nat.sub_add_cancel ht4] at this
 refine iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=13) (Or.inl rfl) (by decide +kernel) (by decide)
  (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot12
  (Or.inr ⟨selT flHiAll t,hcov,λ p hq=>?_⟩)
 simp only [selT,List.mem_map,List.mem_filter] at hq
 obtain ⟨q,⟨hq1,hq2⟩,rfl⟩:=hq
 have h1:=List.all_eq_true.1 flHiOk q hq1
 have h2:q.1=t:=Nat.eq_of_beq_eq_true hq2
 simp only [okS,Bool.not_eq_true'] at h1
 rw [← h2];exact h1
lemma iroot:Imp [] 0 13:=imp13_bs iroot12 fl0Inv fl1Inv fl2Inv fl3Inv flHiInv
namespace BS
lemma u1_0_eq:u1_0=B1pb:= by
 simp only [u1_0,cAe M0]
lemma u1_1_eq:u1_1=B1fa:= by
 simp only [u1_1,cAe M1,cAe M10,cAe M11,cAe M12,cAe M13,cAe M14,cAe M15,cAe M16,cAe M2,cAe M3,cAe M4,cAe M5,cAe M6,cAe M7,cAe M8,cAe M9]
lemma M17:B1fb 12 1 J4 V0=false:= by
 change nF1 B1pb B1fa 12 1 J4 V0=false
 rewrite [← u1_0_eq,← u1_1_eq]
 exact M17D
lemma u1_2_eq:u1_2=B1fb:= by
 simp only [u1_2,cAe M17]
lemma b1c0rq (H ph:ℕ):b1c0run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c0run
 rewrite [u1_2_eq]
 exact rCs [] tb1 0 13 1 H ph
lemma u1_3_eq:u1_3=B1pb:= by
 simp only [u1_3,cAe M18]
lemma u1_4_eq:u1_4=B1fa:= by
 simp only [u1_4,cAe M19,cAe M20,cAe M21,cAe M22,cAe M23,cAe M24,cAe M25,cAe M26,cAe M27,cAe M28,cAe M29,cAe M30]
lemma M31:B1fb 12 1 J5 V1=false:= by
 change nF1 B1pb B1fa 12 1 J5 V1=false
 rewrite [← u1_3_eq,← u1_4_eq]
 exact M31D
lemma u1_5_eq:u1_5=B1pb:= by
 simp only [u1_5,cAe M32]
lemma u1_6_eq:u1_6=B1fa:= by
 simp only [u1_6,cAe M33,cAe M34,cAe M35,cAe M36]
lemma M37:B1fb 12 1 J6 V2=false:= by
 change nF1 B1pb B1fa 12 1 J6 V2=false
 rewrite [← u1_5_eq,← u1_6_eq]
 exact M37D
lemma u1_7_eq:u1_7=B1fb:= by
 simp only [u1_7,cAe M31,cAe M37]
lemma b1c1rq (H ph:ℕ):b1c1run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c1run
 rewrite [u1_7_eq]
 exact rCs [] tb1 0 13 1 H ph
lemma u1_8_eq:u1_8=B1fa:= by
 simp only [u1_8,cAe M38,cAe M39]
lemma M40:B1fb 12 1 J7 V3=false:= by
 change nF1 B1pb B1fa 12 1 J7 V3=false
 rewrite [← u1_8_eq]
 exact M40D
lemma u1_9_eq:u1_9=B1fa:= by
 simp only [u1_9,cAe M41,cAe M42,cAe M43,cAe M44,cAe M45,cAe M46]
lemma M47:B1fb 12 1 J8 V4=false:= by
 change nF1 B1pb B1fa 12 1 J8 V4=false
 rewrite [← u1_9_eq]
 exact M47D
lemma u1_10_eq:u1_10=B1fb:= by
 simp only [u1_10,cAe M40,cAe M47]
lemma b1c2rq (H ph:ℕ):b1c2run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c2run
 rewrite [u1_10_eq]
 exact rCs [] tb1 0 13 1 H ph
lemma u1_11_eq:u1_11=B1pb:= by
 simp only [u1_11,cAe M48]
lemma u1_12_eq:u1_12=B1fa:= by
 simp only [u1_12,cAe M49,cAe M50,cAe M51,cAe M52,cAe M53,cAe M54,cAe M55]
lemma M56:B1fb 12 1 J9 V5=false:= by
 change nF1 B1pb B1fa 12 1 J9 V5=false
 rewrite [← u1_11_eq,← u1_12_eq]
 exact M56D
lemma u1_13_eq:u1_13=B1fb:= by
 simp only [u1_13,cAe M56]
lemma b1c3rq (H ph:ℕ):b1c3run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c3run
 rewrite [u1_13_eq]
 exact rCs [] tb1 0 13 1 H ph
lemma u1_14_eq:u1_14=B1pb:= by
 simp only [u1_14,cAe M57,cAe M58,cAe M59,cAe M60]
lemma u1_15_eq:u1_15=B1fa:= by
 simp only [u1_15,cAe M61,cAe M62,cAe M63,cAe M64,cAe M65,cAe M66,cAe M67,cAe M68,cAe M69]
lemma M70:B1fb 12 1 J10 V6=false:= by
 change nF1 B1pb B1fa 12 1 J10 V6=false
 rewrite [← u1_14_eq,← u1_15_eq]
 exact M70D
lemma u1_16_eq:u1_16=B1fb:= by
 simp only [u1_16,cAe M70]
lemma b1c4rq (H ph:ℕ):b1c4run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c4run
 rewrite [u1_16_eq]
 exact rCs [] tb1 0 13 1 H ph
lemma u1_17_eq:u1_17=B1fa:= by
 simp only [u1_17,cAe M71]
lemma M72:B1fb 12 1 J11 V7=false:= by
 change nF1 B1pb B1fa 12 1 J11 V7=false
 rewrite [← u1_17_eq]
 exact M72D
lemma u1_18_eq:u1_18=B1fa:= by
 simp only [u1_18,cAe M73,cAe M74,cAe M75,cAe M76,cAe M77]
lemma M78:B1fb 12 1 J12 V8=false:= by
 change nF1 B1pb B1fa 12 1 J12 V8=false
 rewrite [← u1_18_eq]
 exact M78D
lemma u1_19_eq:u1_19=B1fb:= by
 simp only [u1_19,cAe M72,cAe M78]
lemma b1c5rq (H ph:ℕ):b1c5run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c5run
 rewrite [u1_19_eq]
 exact rCs [] tb1 0 13 1 H ph
lemma u1_20_eq:u1_20=B1fa:= by
 simp only [u1_20,cAe M79]
lemma M80:B1fb 12 1 J13 V9=false:= by
 change nF1 B1pb B1fa 12 1 J13 V9=false
 rewrite [← u1_20_eq]
 exact M80D
lemma u1_21_eq:u1_21=B1pb:= by
 simp only [u1_21,cAe M81]
lemma u1_22_eq:u1_22=B1fa:= by
 simp only [u1_22,cAe M82,cAe M83]
lemma M84:B1fb 12 1 J14 V10=false:= by
 change nF1 B1pb B1fa 12 1 J14 V10=false
 rewrite [← u1_21_eq,← u1_22_eq]
 exact M84D
lemma u1_23_eq:u1_23=B1fb:= by
 simp only [u1_23,cAe M80,cAe M84]
lemma b1c6rq (H ph:ℕ):b1c6run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c6run
 rewrite [u1_23_eq]
 exact rCs [] tb1 0 13 1 H ph
lemma u1_24_eq:u1_24=B1fb:= by
 simp only [u1_24,cAe M85,cAe M86]
lemma b1c7rq (H ph:ℕ):b1c7run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c7run
 rewrite [u1_24_eq]
 exact rCs [] tb1 0 13 1 H ph
lemma u1_25_eq:u1_25=B1fb:= by
 simp only [u1_25,cAe M87,cAe M88]
lemma b1c8rq (H ph:ℕ):b1c8run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c8run
 rewrite [u1_25_eq]
 exact rCs [] tb1 0 13 1 H ph
lemma u1_26_eq:u1_26=B1fb:= by
 simp only [u1_26,cAe M89,cAe M90]
lemma b1c9rq (H ph:ℕ):b1c9run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c9run
 rewrite [u1_26_eq]
 exact rCs [] tb1 0 13 1 H ph
lemma u1_27_eq:u1_27=B1pb:= by
 simp only [u1_27,cAe M100,cAe M101,cAe M102,cAe M103,cAe M104,cAe M91,cAe M92,cAe M93,cAe M94,cAe M95,cAe M96,cAe M97,cAe M98,cAe M99]
lemma u1_28_eq:u1_28=B1fb:= by
 simp only [u1_28,cAe M105,cAe M106]
lemma b1c10rq (H ph:ℕ):b1c10run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c10run
 rewrite [u1_27_eq,u1_28_eq]
 exact rCs [] tb1 0 13 1 H ph
end BS
lemma gc1p0:BS.chk [] tb1 0 13 1 0x6df3ac5ea7 0=false:=(BS.b1c0rq 0x6df3ac5ea7 0).symm.trans gc1p0D
lemma gc1p1:BS.chk [] tb1 0 13 1 0x40 0=false:=(BS.b1c1rq 0x40 0).symm.trans gc1p1D
lemma gc1p2:BS.chk [] tb1 0 13 1 0x20000 0=false:=(BS.b1c2rq 0x20000 0).symm.trans gc1p2D
lemma gc1p3:BS.chk [] tb1 0 13 1 0x2000 0=false:=(BS.b1c3rq 0x2000 0).symm.trans gc1p3D
lemma gc1p4:BS.chk [] tb1 0 13 1 0x8000 0=false:=(BS.b1c4rq 0x8000 0).symm.trans gc1p4D
lemma gc1p5:BS.chk [] tb1 0 13 1 0x100000 0=false:=(BS.b1c5rq 0x100000 0).symm.trans gc1p5D
lemma gc1p6:BS.chk [] tb1 0 13 1 0x8000000 0=false:=(BS.b1c6rq 0x8000000 0).symm.trans gc1p6D
lemma gc1p7:BS.chk [] tb1 0 13 1 0x10010 0=false:=(BS.b1c7rq 0x10010 0).symm.trans gc1p7D
lemma gc1p8:BS.chk [] tb1 0 13 1 0x200400000 0=false:=(BS.b1c8rq 0x200400000 0).symm.trans gc1p8D
lemma gc1p9:BS.chk [] tb1 0 13 1 0x4000108 0=false:=(BS.b1c9rq 0x4000108 0).symm.trans gc1p9D
lemma gc1p10:BS.chk [] tb1 0 13 1 0x1000000000 1=false:=(BS.b1c10rq 0x1000000000 1).symm.trans gc1p10D
lemma ck1:∀p∈gm1,BS.chk [] tb1 0 13 1 p.1 p.2=false:= by
 intro p hp
 simp only [gm1,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 rcases hp with h|h|h|h|h|h|h|h|h|h|h
 . subst h;exact gc1p0
 . subst h;exact gc1p1
 . subst h;exact gc1p2
 . subst h;exact gc1p3
 . subst h;exact gc1p4
 . subst h;exact gc1p5
 . subst h;exact gc1p6
 . subst h;exact gc1p7
 . subst h;exact gc1p8
 . subst h;exact gc1p9
 . subst h;exact gc1p10
lemma iv1 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 1 S):False:= by
 exact BS.rMin (Q:=tb1) (Z:=0) (L:=14) (by decide +kernel) (by decide) (by decide) theGrades1 sw hl iroot gm1 gm1covers ck1
namespace BS
lemma Y0_eq:Y0=B2fa:= by
 simp only [Y0,cAe O0,cAe O1,cAe O2,cAe O3,cAe O4,cAe O5]
lemma O6:B2fb 12 2 J15 V11=false:= by
 change nF2 B2pb B2fa 12 2 J15 V11=false
 rewrite [← Y0_eq]
 exact O6D
lemma Y1_eq:Y1=B2fb:= by
 simp only [Y1,cAe O6]
lemma b2c0rq (H ph:ℕ):b2c0run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c0run
 rewrite [Y1_eq]
 exact rCs [] tb2 0 13 2 H ph
lemma Y2_eq:Y2=B2fa:= by
 simp only [Y2,cAe O7]
lemma O8:B2fb 12 2 J16 V12=false:= by
 change nF2 B2pb B2fa 12 2 J16 V12=false
 rewrite [← Y2_eq]
 exact O8D
lemma Y3_eq:Y3=B2fb:= by
 simp only [Y3,cAe O8]
lemma b2c1rq (H ph:ℕ):b2c1run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c1run
 rewrite [Y3_eq]
 exact rCs [] tb2 0 13 2 H ph
lemma Y4_eq:Y4=B2fa:= by
 simp only [Y4,cAe O10]
lemma O11:B2fb 12 2 J17 V13=false:= by
 change nF2 B2pb B2fa 12 2 J17 V13=false
 rewrite [← Y4_eq]
 exact O11D
lemma Y5_eq:Y5=B2fb:= by
 simp only [Y5,cAe O11,cAe O9]
lemma b2c2rq (H ph:ℕ):b2c2run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c2run
 rewrite [Y5_eq]
 exact rCs [] tb2 0 13 2 H ph
lemma Y6_eq:Y6=B2fa:= by
 simp only [Y6,cAe O12]
lemma O13:B2fb 12 2 J18 V14=false:= by
 change nF2 B2pb B2fa 12 2 J18 V14=false
 rewrite [← Y6_eq]
 exact O13D
lemma Y7_eq:Y7=B2fb:= by
 simp only [Y7,cAe O13]
lemma b2c3rq (H ph:ℕ):b2c3run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c3run
 rewrite [Y7_eq]
 exact rCs [] tb2 0 13 2 H ph
lemma Y8_eq:Y8=B2pb:= by
 simp only [Y8,cAe O14]
lemma Y9_eq:Y9=B2fa:= by
 simp only [Y9,cAe O15,cAe O16]
lemma O17:B2fb 12 2 J19 V15=false:= by
 change nF2 B2pb B2fa 12 2 J19 V15=false
 rewrite [← Y8_eq,← Y9_eq]
 exact O17D
lemma Y10_eq:Y10=B2fb:= by
 simp only [Y10,cAe O17]
lemma b2c4rq (H ph:ℕ):b2c4run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c4run
 rewrite [Y10_eq]
 exact rCs [] tb2 0 13 2 H ph
lemma Y11_eq:Y11=B2fb:= by
 simp only [Y11,cAe O18,cAe O19]
lemma b2c5rq (H ph:ℕ):b2c5run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c5run
 rewrite [Y11_eq]
 exact rCs [] tb2 0 13 2 H ph
lemma Y12_eq:Y12=B2fb:= by
 simp only [Y12,cAe O20,cAe O21]
lemma b2c6rq (H ph:ℕ):b2c6run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c6run
 rewrite [Y12_eq]
 exact rCs [] tb2 0 13 2 H ph
end BS
lemma gc2p0:BS.chk [] tb2 0 13 2 0x6df3ac5ea7 0=false:=(BS.b2c0rq 0x6df3ac5ea7 0).symm.trans gc2p0D
lemma gc2p1:BS.chk [] tb2 0 13 2 0x1000000040 0=false:=(BS.b2c1rq 0x1000000040 0).symm.trans gc2p1D
lemma gc2p2:BS.chk [] tb2 0 13 2 0x20010 0=false:=(BS.b2c2rq 0x20010 0).symm.trans gc2p2D
lemma gc2p3:BS.chk [] tb2 0 13 2 0x402000 0=false:=(BS.b2c3rq 0x402000 0).symm.trans gc2p3D
lemma gc2p4:BS.chk [] tb2 0 13 2 0x204008000 0=false:=(BS.b2c4rq 0x204008000 0).symm.trans gc2p4D
lemma gc2p5:BS.chk [] tb2 0 13 2 0x110100 0=false:=(BS.b2c5rq 0x110100 0).symm.trans gc2p5D
lemma gc2p6:BS.chk [] tb2 0 13 2 0x8000008 1=false:=(BS.b2c6rq 0x8000008 1).symm.trans gc2p6D
lemma ck2:∀p∈gm2,BS.chk [] tb2 0 13 2 p.1 p.2=false:= by
 intro p hp
 simp only [gm2,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 rcases hp with h|h|h|h|h|h|h
 . subst h;exact gc2p0
 . subst h;exact gc2p1
 . subst h;exact gc2p2
 . subst h;exact gc2p3
 . subst h;exact gc2p4
 . subst h;exact gc2p5
 . subst h;exact gc2p6
lemma iv2 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 2 S):False:= by
 exact BS.rMin (Q:=tb2) (Z:=0) (L:=14) (by decide +kernel) (by decide) (by decide) theGrades2 sw hl iroot gm2 gm2covers ck2
namespace BS
lemma D0_eq:D0=B3fb:= by
 simp only [D0,cAe I0,cAe I1,cAe I2]
lemma b3c0rq (H ph:ℕ):b3c0run H ph=chk [] tb3 0 13 3 H ph:= by
 unfold b3c0run
 rewrite [D0_eq]
 exact rCs [] tb3 0 13 3 H ph
end BS
lemma gc3p0:BS.chk [] tb3 0 13 3 0x7fffffdfef 0=false:=(BS.b3c0rq 0x7fffffdfef 0).symm.trans gc3p0D
lemma ck3:∀p∈gm3,BS.chk [] tb3 0 13 3 p.1 p.2=false:= by
 intro p hp
 simp only [gm3,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 rcases hp with h|h
 . subst h;exact gc3p0
 . subst h;exact gc3p1
lemma iv3 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 3 S):False:= by
 exact BS.rMin (Q:=tb3) (Z:=0) (L:=14) (by decide +kernel) (by decide) (by decide) theGrades3 sw hl iroot gm3 gm3covers ck3
lemma ck4:∀p∈gm4,chk [] (pr cut3 0) 0 13 4 p.1 p.2=false:= by
 intro p hp
 simp only [gm4,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gc4p0
lemma iv4 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 4 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm4,gm4covers,ck4⟩)
lemma ck5:∀p∈gm5,chk [] (pr cut3 0) 0 13 5 p.1 p.2=false:= by
 intro p hp
 simp only [gm5,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gc5p0
lemma iv5 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 5 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm5,gm5covers,ck5⟩)
lemma ck6:∀p∈gm6,chk [] (pr cut3 0) 0 13 6 p.1 p.2=false:= by
 intro p hp
 simp only [gm6,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gc6p0
lemma iv6 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 6 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm6,gm6covers,ck6⟩)
lemma ck7:∀p∈gm7,chk [] (pr cut3 0) 0 13 7 p.1 p.2=false:= by
 intro p hp
 simp only [gm7,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gc7p0
lemma iv7 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 7 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm7,gm7covers,ck7⟩)
lemma ck8:∀p∈gm8,chk [] (pr cut3 0) 0 13 8 p.1 p.2=false:= by
 intro p hp
 simp only [gm8,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gc8p0
lemma iv8 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 8 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm8,gm8covers,ck8⟩)
lemma ck9:∀p∈gm9,chk [] (pr cut3 0) 0 13 9 p.1 p.2=false:= by
 intro p hp
 simp only [gm9,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gc9p0
lemma iv9 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 9 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm9,gm9covers,ck9⟩)
lemma ck10:∀p∈gm10,chk [] (pr cut3 0) 0 13 10 p.1 p.2=false:= by
 intro p hp
 simp only [gm10,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gc10p0
lemma iv10 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 10 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm10,gm10covers,ck10⟩)
lemma ck11:∀p∈gm11,chk [] (pr cut3 0) 0 13 11 p.1 p.2=false:= by
 intro p hp
 simp only [gm11,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gc11p0
lemma iv11 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 11 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm11,gm11covers,ck11⟩)
lemma ck12:∀p∈gm12,chk [] (pr cut3 0) 0 13 12 p.1 p.2=false:= by
 intro p hp
 simp only [gm12,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gc12p0
lemma iv12 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 12 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm12,gm12covers,ck12⟩)
lemma ck13:∀p∈gm13,chk [] (pr cut3 0) 0 13 13 p.1 p.2=false:= by
 intro p hp
 simp only [gm13,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gc13p0
lemma iv13 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 13 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm13,gm13covers,ck13⟩)
lemma iroot_pos {t:ℕ} {S:Finset ℕ} (ht1:1≤t) (hS:(S:Set ℕ)⊆C (mz 0) (WZ [] 0))
 (hl:Live Z0 (mz 0) (tz 0) 13 t S):False:= by
 have hm:Min Z0 (mz 0) (tz 0) 13 t S:=⟨hl,(NSh.of_sol λ q hq=>iroot q hq).mono (by rintro x (hx|hx);exact hS hx;exact Or.inr hx)⟩
 have top:t≤13:=hm.size.2
 have hbd:∀x∈S,x&&&mz 0=x:= by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|hc
  . rw [Nat.and_assoc,Nat.and_self]
  . rcases hc with eq|eq
    . change x=0 at eq
      rw [eq,Nat.zero_and]
    . change x=mz 0 at eq
      rw [eq,Nat.and_self]
 have hT:tz 0&&&mz 0=tz 0:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 obtain ⟨ha,hb⟩:=hm.proper hT (by decide +kernel) (by decide +kernel) hbd
 have sw:(S:Set ℕ)⊆WZ [] 0:= by
  intro x hx
  rcases hS hx with h|hc
  . exact h
  . rcases hc with eq|eq
    . change x=0 at eq
      exact (ha (eq▸hx)).elim
    . change x=mz 0 at eq
      exact (hb (eq▸hx)).elim
 interval_cases t
 . exact iv1 sw hl
 . exact iv2 sw hl
 . exact iv3 sw hl
 . exact iv4 sw hl
 . exact iv5 sw hl
 . exact iv6 sw hl
 . exact iv7 sw hl
 . exact iv8 sw hl
 . exact iv9 sw hl
 . exact iv10 sw hl
 . exact iv11 sw hl
 . exact iv12 sw hl
 . exact iv13 sw hl
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w:List ℕ) (g:Gate):ℕ:=match g.op,g.inputs with
 | .and,[]=>m
 | .and,[i]=>w.getD i 0
 | .and,i :: j :: _=>w.getD i 0&&&w.getD j 0
 | .or,[]=>0
 | .or,[i]=>w.getD i 0
 | .or,i :: j :: _=>w.getD i 0|||w.getD j 0
 | .not,[]=>m
 | .not,i :: _=>w.getD i 0^^^m
 | _,_=>0
def ex (gs:List Gate) (w:List ℕ):List ℕ:=gs.foldl (λ w g=>w ++ [gv m w g]) w
lemma getD_mem {S:Set ℕ} {w:List ℕ} (hw:∀x∈w,x∈S) (h0:0∈S) (i:ℕ):w.getD i 0∈S:= by
 rw [List.getD_eq_getElem?_getD]
 by_cases h:i < w.length
 . rw [List.getElem?_eq_getElem h];exact hw _ (List.getElem_mem h)
 . rw [List.getElem?_eq_none (by omega)];exact h0
lemma ex_sol {T:ℕ} (gs:List Gate):∀(w:List ℕ) (S:Set ℕ),(∀x∈w,x∈S) -> 0∈S -> m∈S →
 (∀g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤2) →
 (∃i,(ex m gs w).getD i 0=T) -> Sol Z0 m T gs.length S:= by
 induction gs with
 | nil =>
  rintro w S hw h0 _ _ ⟨i,rfl⟩
  exact .done (getD_mem hw h0 i)
 | cons g gs ih =>
  intro w S hw h0 hm hg hT
  have hgs:=λ x hx=>hg x (List.mem_cons_of_mem _ hx)
  have rd:=λ i=>getD_mem hw h0 i
  have stay:gv m w g∈S -> Sol Z0 m T (g :: gs).length S:=λ h =>
   (ih (w ++ [gv m w g]) S (λ x hx=>by
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with hx|rfl
    . exact hw x hx
    . exact h) h0 hm hgs hT).mono (by simp) subset_rfl
  have go:Sol Z0 m T gs.length (insert (gv m w g) S):=ih (w ++ [gv m w g]) _ (λ x hx=>by
   simp only [List.mem_append,List.mem_singleton] at hx
   rcases hx with hx|rfl
   . exact Or.inr (hw x hx)
   . exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
  obtain ⟨hop,hlen⟩:=hg g List.mem_cons_self
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with rfl|rfl|rfl
  . match l with
    | []=>exact stay hm
    | [i]=>exact stay (rd i)
    | i :: j :: _=>exact .bi (d:=false) (rd i) (rd j) (al0 _ _ _) go
  . match l with
    | []=>exact stay h0
    | [i]=>exact stay (rd i)
    | i :: j :: _=>exact .bi (d:=true) (rd i) (rd j) (al0 _ _ _) go
  . match l with
    | []=>exact stay hm
    | i :: _=>exact .un (rd i) go
lemma gv_sub {w:List ℕ} (hw:∀x∈w,x&&&m=x) (g:Gate):gv m w g&&&m=gv m w g:= by
 have rd:∀i,w.getD i 0&&&m=w.getD i 0:=λ i=>getD_mem (S:={x|x&&&m=x}) hw (by simp) i
 unfold gv
 split
 . simp
 . exact rd _
 . rw [Nat.and_assoc,rd]
 . simp
 . exact rd _
 . rw [Nat.and_or_distrib_right,rd,rd]
 . simp
 . rw [and_neg (Nat.and_self m),rd]
 . simp
lemma ex_sub {gs:List Gate}:∀{w:List ℕ},(∀x∈w,x&&&m=x) -> ∀x∈ex m gs w,x&&&m=x:= by
 induction gs with
 | nil=>intro w hw;exact hw
 | cons g gs ih =>
  intro w hw
  refine ih (w:=w ++ [gv m w g]) λ x hx=>?_
  simp only [List.mem_append,List.mem_singleton] at hx
  rcases hx with hx|rfl
  . exact hw x hx
  . exact gv_sub m hw g
lemma getD_map (w:List ℕ) (b i:ℕ):(w.map (λ x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:= by
 rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]?<;>simp
lemma gv_bit {b:ℕ} (hb:m.testBit b=true) (w:List ℕ) (g:Gate)
 (hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤2) :
 (gv m w g).testBit b=g.op.eval (g.inputs.map λ i=>(w.map (λ x=>x.testBit b)).getD i false):= by
 have e1:∀l,GateOp.and.eval l=l.all id:=λ _=>rfl
 have e2:∀l,GateOp.or.eval l=l.any id:=λ _=>rfl
 have e3:∀l,GateOp.not.eval l=!(l.headD false):=λ _=>rfl
 obtain ⟨o,l⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [getD_map]
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 rcases hop with rfl|rfl|rfl
 . match l,hlen with
   | [],_=>simp [gv,e1,hb]
   | [i],_=>simp [gv,e1]
   | [i,j],_=>simp [gv,e1]
 . match l,hlen with
   | [],_=>simp [gv,e2]
   | [i],_=>simp [gv,e2]
   | [i,j],_=>simp [gv,e2]
 . match l,hlen with
   | [],_=>simp [gv,e3,hb]
   | [i],_=>simp [gv,e3,hb]
   | [i,j],_=>simp [gv,e3,hb]
lemma ex_bit {b:ℕ} (hb:m.testBit b=true) (gs:List Gate):∀(w:List ℕ),
 (∀g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤2) →
 (ex m gs w).map (λ x=>x.testBit b) =
  gs.foldl (λ w g=>w ++ [g.op.eval (g.inputs.map λ i=>w.getD i false)]) (w.map (λ x=>x.testBit b)):= by
 induction gs with
 | nil=>intro w _;rfl
 | cons g gs ih =>
  intro w hg
  rw [List.foldl_cons,← gv_bit m hb w g (hg g List.mem_cons_self)]
  have:=ih (w ++ [gv m w g]) (λ x hx=>hg x (List.mem_cons_of_mem _ hx))
  rw [List.map_append] at this
  exact this
end circuit
lemma rawP_len:rawP.length=6:=rfl
lemma row_list (b:ℕ):List.ofFn (λ v:Fin 6=>(rawP.getD v.val 0).testBit b)=rawP.map (λ x=>x.testBit b):= by
 apply List.ext_getElem
 . simp [rawP_len]
 . intro i h1 h2
   have:i < rawP.length:= by simpa using h2
   rw [List.getElem_ofFn,List.getElem_map,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem this];rfl
lemma f_bit (k:ℕ):EF.testBit k=f (λ v:Fin 6=>(rawP.getD v.val 0).testBit k):= by
 simp only [f,EF,Nat.testBit_or,Nat.testBit_and]
 rfl
theorem bridge (D:PEqualNP.CircuitLowerBounds.Circuit) (hD:PEqualNP.MetaComplexity.FanInTwo D)
 (hf:∀y:Fin 6 -> Bool,D.eval (List.ofFn y)=f y) :
 Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)):= by
 obtain ⟨gates,out⟩:=D
 let row:ℕ -> Fin 6 -> Bool:=λ k v=>(rawP.getD v.val 0).testBit k
 let init:List ℕ:=rawP.map (·&&&mz 0)
 have hinit_sub:∀x∈init,x&&&mz 0=x:= by
  intro x hx
  simp only [init,List.mem_map] at hx
  obtain ⟨w,_,rfl⟩:=hx
  rw [Nat.and_assoc,Nat.and_self]
 have hinit_mem:∀x∈init,x∈C (mz 0) (WZ [] 0):= by
  intro x hx
  simp only [init,List.mem_map] at hx
  obtain ⟨w,hw,rfl⟩:=hx
  exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
 have hinit_bits:∀k,(mz 0).testBit k=true -> init.map (λ x=>x.testBit k)=List.ofFn (row k):= by
  intro k hk
  simp only [init,List.map_map,Function.comp_def,Nat.testBit_and,hk,Bool.and_true]
  rw [row_list]
 have hout:(ex (mz 0) gates init).getD out 0=tz 0:= by
  rw [← EF_ok]
  have hsub:∀x∈ex (mz 0) gates init,x&&&mz 0=x:=ex_sub (mz 0) hinit_sub
  have hsub':=getD_mem (S:={x|x&&&mz 0=x}) hsub (by simp) out
  apply Nat.eq_of_testBit_eq;intro k
  have e1:=congrArg (λ x=>x.testBit k) hsub'
  simp only [Nat.testBit_and] at e1
  rw [← e1,Nat.testBit_and]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true =>
   simp only [Bool.and_true]
   rw [← getD_map,ex_bit (mz 0) hk gates init hD,hinit_bits k hk]
   have h:=hf (row k)
   change (gates.foldl (λ w g=>w ++ [g.op.eval (g.inputs.map λ i=>w.getD i false)])
    (List.ofFn (row k))).getD out false=f (row k) at h
   rw [h]
   exact (f_bit k).symm
 exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
  hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
  hD ⟨out,hout⟩
theorem fanInTwo_of {gates:List Gate} {o:ℕ}
 (h:∀g∈gates,(g.op=GateOp.and∨g.op=GateOp.or∨g.op=GateOp.not)∧g.inputs.length≤2) :
 FanInTwo ⟨gates,o⟩:= by
 intro g hg;obtain ⟨ho,hl⟩:=h g hg
 exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ho,hl⟩
lemma ex_sol_not {T:ℕ} (m:ℕ) (gs:List Gate):∀(w:List ℕ) (S:Set ℕ),
 (∀x∈w,x∈S) -> 0∈S -> m∈S →
 (∀g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤2) →
 (∃g∈gs,g.op=GateOp.not) →
 (∃i,(ex m gs w).getD i 0=T) →
 Sol Z0 m T (gs.length-1) S∨∃t,1≤t∧∃S0:Finset ℕ,(S0:Set ℕ)⊆S∧Live Z0 m T gs.length t S0:= by
 induction gs with
 | nil=>intro _ _ _ _ _ _ hnot;simp at hnot
 | cons g gs ih =>
  intro w S hw h0 hm hg hnot hT
  have hgs:=λ x hx=>hg x (List.mem_cons_of_mem _ hx)
  have rd:=λ i=>getD_mem hw h0 i
  have hwm_stay:gv m w g∈S -> ∀x∈w ++ [gv m w g],x∈S:=λ h x hx=>by
   simp only [List.mem_append,List.mem_singleton] at hx;rcases hx with hx|rfl;exact hw x hx;exact h
  have hwm_ins:∀x∈w ++ [gv m w g],x∈insert (gv m w g) S:=λ x hx=>by
   simp only [List.mem_append,List.mem_singleton] at hx;rcases hx with hx|rfl;exact Or.inr (hw x hx);exact Or.inl rfl
  obtain ⟨hop,hlen⟩:=hg g List.mem_cons_self
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with rfl|rfl|rfl
  . have hnot':∃g'∈gs,g'.op=GateOp.not:= by
     rcases hnot with ⟨g',hg',ho⟩;simp only [List.mem_cons] at hg';rcases hg' with rfl|hg';simp at ho;exact ⟨g',hg',ho⟩
    match l with
    | []=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and,[]⟩]) S (hwm_stay hm) h0 hm hgs hT)
    | [i]=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and,[i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
    | i :: j :: _ =>
     rcases ih (w ++ [gv m w ⟨.and,i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs|⟨t,ht,S1,hS1,hl1⟩
     . exact Or.inl ((Sol.bi (d:=false) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs<;>simp at hnot' ⊢) subset_rfl)
     . by_cases hz:op false (w.getD i 0) (w.getD j 0)∈S1
       . by_cases hab:w.getD i 0=w.getD j 0
         . have hsub:(S1:Set ℕ)⊆S:=λ x hx=>(hS1 hx).elim (λ e=>by subst e;rw [hab,op_self];exact rd j) id
           exact Or.inl (hl1.sol.mono le_rfl hsub)
         . refine Or.inr ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))),?_,Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
           intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact (hS1 h1).resolve_left h2
       . exact Or.inl (hl1.sol.mono le_rfl (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e▸hx))))
  . have hnot':∃g'∈gs,g'.op=GateOp.not:= by
     rcases hnot with ⟨g',hg',ho⟩;simp only [List.mem_cons] at hg';rcases hg' with rfl|hg';simp at ho;exact ⟨g',hg',ho⟩
    match l with
    | []=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or,[]⟩]) S (hwm_stay h0) h0 hm hgs hT)
    | [i]=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or,[i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
    | i :: j :: _ =>
     rcases ih (w ++ [gv m w ⟨.or,i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs|⟨t,ht,S1,hS1,hl1⟩
     . exact Or.inl ((Sol.bi (d:=true) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs<;>simp at hnot' ⊢) subset_rfl)
     . by_cases hz:op true (w.getD i 0) (w.getD j 0)∈S1
       . by_cases hab:w.getD i 0=w.getD j 0
         . have hsub:(S1:Set ℕ)⊆S:=λ x hx=>(hS1 hx).elim (λ e=>by subst e;rw [hab,op_self];exact rd j) id
           exact Or.inl (hl1.sol.mono le_rfl hsub)
         . refine Or.inr ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))),?_,Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
           intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact (hS1 h1).resolve_left h2
       . exact Or.inl (hl1.sol.mono le_rfl (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e▸hx))))
  . match l with
    | []=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.not,[]⟩]) S (hwm_stay hm) h0 hm hgs hT)
    | i :: _ =>
     have go:=ex_sol m gs (w ++ [gv m w ⟨.not,i :: _⟩]) (insert (w.getD i 0^^^m) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hT
     obtain ⟨k,hk,t,S1,hS1,hl1⟩:=go.live
     by_cases hz:w.getD i 0^^^m∈S1
     . have hsub:((insert (w.getD i 0) (S1.erase (w.getD i 0^^^m)):Finset ℕ):Set ℕ)⊆S:= by
        intro x hx;simp at hx;rcases hx with rfl|⟨h1,h2⟩;exact rd i;exact (hS1 h1).resolve_left h2
       have hlu:Live Z0 m T (k+1) (t+1) (insert (w.getD i 0) (S1.erase (w.getD i 0^^^m))):=Live.un (by rwa [Finset.insert_erase hz])
       by_cases hkeq:k=gs.length
       . subst hkeq;exact Or.inr ⟨t+1,by omega,_,hsub,hlu⟩
       . exact Or.inl (hlu.sol.mono (by simp;omega) hsub)
     . exact Or.inl (hl1.sol.mono (by simp;omega) (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e▸hx))))
theorem bridge_not (gates:List Gate) (o:ℕ) (hD:FanInTwo ⟨gates,o⟩) (hnot:∃g∈gates,g.op=GateOp.not)
 (hf:∀y:Fin 6 -> Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn y)=f y) :
 Sol Z0 (mz 0) (tz 0) (gates.length-1) (C (mz 0) (WZ [] 0)) ∨
 ∃t,1≤t∧∃S0:Finset ℕ,(S0:Set ℕ)⊆C (mz 0) (WZ [] 0)∧Live Z0 (mz 0) (tz 0) gates.length t S0:= by
 let row:ℕ -> Fin 6 -> Bool:=λ k v=>(rawP.getD v.val 0).testBit k
 let init:List ℕ:=rawP.map (·&&&mz 0)
 have hinit_sub:∀x∈init,x&&&mz 0=x:= by intro x hx;simp only [init,List.mem_map] at hx;obtain ⟨w,_,rfl⟩:=hx;rw [Nat.and_assoc,Nat.and_self]
 have hinit_mem:∀x∈init,x∈C (mz 0) (WZ [] 0):= by intro x hx;simp only [init,List.mem_map] at hx;obtain ⟨w,hw,rfl⟩:=hx;exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
 have hinit_bits:∀k,(mz 0).testBit k=true -> init.map (λ x=>x.testBit k)=List.ofFn (row k):= by intro k hk;simp only [init,List.map_map,Function.comp_def,Nat.testBit_and,hk,Bool.and_true];rw [row_list]
 have hout:(ex (mz 0) gates init).getD o 0=tz 0:= by
  rw [← EF_ok]
  have hsub:∀x∈ex (mz 0) gates init,x&&&mz 0=x:=ex_sub (mz 0) hinit_sub
  have hsub':=getD_mem (S:={x|x&&&mz 0=x}) hsub (by simp) o
  apply Nat.eq_of_testBit_eq;intro k
  have e1:=congrArg (λ x=>x.testBit k) hsub'
  simp only [Nat.testBit_and] at e1;rw [← e1,Nat.testBit_and]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true =>
   simp only [Bool.and_true];rw [← getD_map,ex_bit (mz 0) hk gates init hD,hinit_bits k hk]
   have h:=hf (row k)
   change (gates.foldl (λ w g=>w ++ [g.op.eval (g.inputs.map λ i=>w.getD i false)]) (List.ofFn (row k))).getD o false=f (row k) at h
   rw [h];exact (f_bit k).symm
 exact ex_sol_not (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) hD hnot ⟨o,hout⟩
section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem witness_mono:Monotone2 witness:= by
 simp [Monotone2,witness]
theorem solve (s:ℕ) (h:HasCircuitSize 6 target s) :
 ∃D:Circuit,Monotone2 D∧D.size≤s∧∀x:Fin 6 -> Bool,D.eval (List.ofFn x)=target x:= by
 obtain ⟨⟨gates,o⟩,fits,size,computes⟩:=h
 have hsz:Circuit.size ⟨gates,o⟩=gates.length:=rfl
 have hws:witness.size=14:=rfl
 have hf:∀y:Fin 6 -> Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn y)=f y:=λ y=>(computes y).trans (f_target y).symm
 by_cases hnot:∃g∈gates,g.op=GateOp.not
 . have hge:14≤gates.length:= by
    by_contra hlt
    by_cases hlt2:gates.length < 13
    . exact iroot gates.length hlt2 (bridge ⟨gates,o⟩ fits hf)
    . have heq:gates.length=13:= by omega
      rcases bridge_not gates o fits hnot hf with hsol|⟨t,ht1,S0,hS0,hl0⟩
      . exact iroot (gates.length-1) (by omega) hsol
      . rw [heq] at hl0;exact iroot_pos ht1 hS0 hl0
   exact ⟨witness,witness_mono,by omega,witness_eval⟩
 . refine ⟨⟨gates,o⟩,λ g hg=>?_,size,computes⟩
   obtain ⟨ho,hl⟩:=fits g hg
   change g.op=GateOp.and∨g.op=GateOp.or∨g.op=GateOp.not at ho
   have hmono:g.op=GateOp.and∨g.op=GateOp.or:= by
    rcases ho with h|h|h
    . exact Or.inl h
    . exact Or.inr h
    . exact (hnot ⟨g,hg,h⟩).elim
   exact ⟨hmono,hl⟩
end sixin
end PEqualNP.Outside.L_meta_90583
theorem PEqualNP.Outside.L_meta_90583 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808928 * 2 ^ 32 + 4209551360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808928 * 2 ^ 32 + 4209551360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
 exact PEqualNP.Outside.L_meta_90583.solve
